// Verso owns the document and its proof states. Enhance only the reading links.
(() => {
  const body = document.querySelector(".code-content");
  if (!body) return;

  const sources = [...body.querySelectorAll('a[href^="books/"]')];
  if (!sources.length) {
    body.classList.add("library");
    return;
  }
  for (const list of body.querySelectorAll(".mod-doc ul")) {
    if (!list.querySelector('a[href^="books/"]')) continue;
    const details = document.createElement("details");
    const summary = document.createElement("summary");
    summary.textContent = "Reading index · " + list.querySelectorAll("a").length + " entries";
    details.className = "readings";
    list.replaceWith(details);
    details.append(summary, list);
  }
  for (const link of sources) {
    if (!link.closest("li")) link.classList.add("open-pages");
  }
  const chapter = Number(new URLSearchParams(location.search).get("chapter"));
  const headings = [...body.querySelectorAll(".mod-doc h2")];
  const moduleName = sources[0].getAttribute("href").match(/^books\/(\w+)\.pdf/)?.[1];
  if (sources.some(a => a.textContent.trim() === "Check the declaration index")) {
    const figure = document.createElement("figure");
    const diagram = document.createElement("img");
    diagram.src = "books/" + moduleName + ".svg";
    diagram.width = 472;
    diagram.height = 210;
    diagram.alt = {
      AlgebraicTopology: "Two squares with the unit in opposite corners illustrate interchange.",
      ComplexAnalysis: "Two antipodal inputs have the same square.",
      MeasureIntegration: "Eight left rectangles lie beneath the graph of x squared.",
      SmoothManifolds: "The parabola and its tangent at (1, 1) have the same slope there.",
      StochasticProcesses: "A counting path has three arrivals in the interval (2, 6]."
    }[moduleName];
    figure.className = "course-plate";
    figure.append(diagram);
    const guide = document.createElement("details");
    guide.className = "readings";
    const summary = document.createElement("summary");
    summary.textContent = "Course index · " + headings.length + " chapters";
    const list = document.createElement("ol");
    for (const [i, h] of headings.entries()) {
      const item = document.createElement("li");
      const link = document.createElement("a");
      link.href = "MathBooks/" + moduleName + "/?chapter=" + (i + 1);
      link.textContent = h.textContent.trim().replace(/^\d+\.\s+/, "");
      item.append(link);
      list.append(item);
    }
    guide.append(summary, list);
    (sources[0].closest("p") || sources[0]).after(guide, figure);
    const audit = document.createElement("a");
    audit.href = "year4-axioms.json";
    audit.textContent = "Axiom report (JSON)";
    sources.at(-1).after(" · ", audit);
    for (const p of body.querySelectorAll(".mod-doc p")) {
      const node = p.firstChild;
      if (node?.nodeType !== Node.TEXT_NODE) continue;
      const label = node.data.match(/^(Lemma|Theorem|Proof|Example|Exercise|Workshop|Hint|Solution|Scope|Definition)\./);
      if (!label) continue;
      const strong = document.createElement("strong");
      strong.textContent = label[0];
      node.deleteData(0, label[0].length);
      p.prepend(strong);
      if (label[1] === "Scope") p.classList.add("scope-note");
      if (["Hint", "Solution"].includes(label[1])) {
        const reveal = document.createElement("details");
        const prompt = document.createElement("summary");
        prompt.textContent = label[1];
        strong.remove();
        reveal.className = "readings";
        p.replaceWith(reveal);
        reveal.append(prompt, p);
      }
    }
  }
  const target = headings.find(h => h.textContent.trim().startsWith(chapter + ". "));
  if (target && !location.hash) requestAnimationFrame(() => target.scrollIntoView());

  const modal = document.createElement("dialog");
  modal.className = "book-viewer";
  modal.setAttribute("aria-label", "Source book");
  modal.innerHTML = [
    '<div class="book-tools">',
    '<select aria-label="Jump to a section"></select>',
    '<button data-action="previous" aria-label="Previous page">←</button>',
    '<label><input aria-label="Page number" type="number" min="1"> / <span></span></label>',
    '<button data-action="next" aria-label="Next page">→</button>',
    '<button data-action="smaller" aria-label="Zoom out">−</button>',
    '<button data-action="larger" aria-label="Zoom in">+</button>',
    '<a target="_blank" rel="noopener">PDF ↗</a>',
    '<button data-action="close" aria-label="Close book">✕</button>',
    '</div><div class="sheet-area"><div role="status"></div><div class="sheet"></div></div>'
  ].join("");
  document.body.append(modal);
  const find = s => modal.querySelector(s);
  const control = a => find('[data-action="' + a + '"]');
  const pages = find("input");
  const section = find("select");
  const sheet = find(".sheet");
  const area = find(".sheet-area");
  const status = find("[role=status]");
  const source = sources[0].href.split("#")[0];
  const base = new URL("pdfjs/", document.baseURI).href;
  const pageOf = a => Number(a.hash.slice(6));

  for (const a of sources) {
    const option = document.createElement("option");
    option.value = pageOf(a);
    const heading = a.closest(".mod-doc")?.querySelector("h2");
    option.textContent = (!a.closest("li") && heading ? heading : a).textContent.trim();
    section.add(option);
  }
  const bookmarks = [...section.options].map(opt => Number(opt.value));
  let book, pdfjs, loading, current = 1, zoom = 1, generation = 0, render;

  async function load() {
    pdfjs = await import(base + "build/pdf.min.mjs");
    pdfjs.GlobalWorkerOptions.workerSrc = base + "build/pdf.worker.min.mjs";
    book = await pdfjs.getDocument({
      url: source, standardFontDataUrl: base + "standard_fonts/", wasmUrl: base + "wasm/"
    }).promise;
    pages.max = book.numPages;
    find("label span").textContent = book.numPages;
  }

  async function show(n, keepScroll = false) {
    const id = ++generation;
    render?.cancel();
    status.textContent = "Loading page…";
    find(".book-tools a").href = source + "#page=" + n;
    try {
      await (loading ??= load());
      if (id !== generation) return;
      current = Math.max(1, Math.min(book.numPages, Math.trunc(n) || 1));
      pages.value = current;
      section.selectedIndex = bookmarks.findLastIndex(pg => pg <= current);
      control("previous").disabled = current === 1;
      control("next").disabled = current === book.numPages;
      control("larger").disabled = zoom >= 2.5;
      control("smaller").disabled = zoom <= 0.75;
      find(".book-tools a").href = source + "#page=" + current;
      const page = await book.getPage(current);
      if (id !== generation) return;
      const w = Math.min(880, area.clientWidth - 24) * zoom;
      const viewport = page.getViewport({ scale: w / page.getViewport({ scale: 1 }).width });
      const dpr = Math.min(2, Math.max(1.5, window.devicePixelRatio || 1));
      const canvas = document.createElement("canvas");
      canvas.width = Math.ceil(viewport.width * dpr);
      canvas.height = Math.ceil(viewport.height * dpr);
      canvas.setAttribute("aria-hidden", "true");
      render = page.render({
        canvasContext: canvas.getContext("2d"), viewport, transform: [dpr, 0, 0, dpr, 0, 0]
      });
      await render.promise;
      if (id !== generation) return;
      render = null;
      const text = document.createElement("div");
      text.className = "page-text";
      sheet.style.width = w + "px";
      sheet.style.setProperty("--total-scale-factor", viewport.scale);
      sheet.replaceChildren(canvas, text);
      if (!keepScroll) area.scrollTo(0, 0);
      status.textContent = "";
      await new pdfjs.TextLayer({
        textContentSource: page.streamTextContent(), container: text, viewport
      }).render();
    } catch (error) {
      if (id !== generation) return;
      status.textContent = "Use the PDF link above to read this page in your browser.";
      console.error(error);
    }
  }

  for (const link of sources) link.addEventListener("click", event => {
    if (event.ctrlKey || event.metaKey || event.shiftKey || event.altKey) return;
    event.preventDefault();
    zoom = 1;
    modal.showModal();
    show(pageOf(link));
  });
  control("close").onclick = () => modal.close();
  modal.onclose = () => {
    ++generation;
    render?.cancel();
    sheet.replaceChildren();
  };
  control("previous").onclick = () => show(current - 1);
  control("next").onclick = () => show(current + 1);
  for (const [action, step] of [["larger", 0.25], ["smaller", -0.25]]) {
    control(action).onclick = () => { zoom += step; show(current, true); };
  }
  pages.onchange = () => show(Number(pages.value));
  pages.onkeydown = e => { if (e.key === "Enter") pages.blur(); };
  section.onchange = () => show(Number(section.value));
  modal.onkeydown = e => {
    if (e.target === pages || e.target === section) return;
    if (e.key === "ArrowRight") control("next").click();
    if (e.key === "ArrowLeft") control("previous").click();
  };
  let timer;
  window.addEventListener("resize", () => {
    clearTimeout(timer);
    timer = setTimeout(() => { if (modal.open) show(current, true); }, 180);
  });
})();
