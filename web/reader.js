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
      TopologySeminar: "Two squares with the unit in opposite corners illustrate interchange.",
      ComplexAnalysis: "Two antipodal inputs have the same square.",
      MeasureIntegration: "Eight left rectangles lie beneath the graph of x squared.",
      SmoothManifolds: "The parabola and its tangent at (1, 1) have the same slope there.",
      StochasticProcesses: "A counting path has three arrivals in the interval (2, 6]."
    }[moduleName];
    figure.className = "course-plate";
    figure.append(diagram);
    (sources[0].closest("p") || sources[0]).after(figure);
    const audit = document.createElement("a");
    if (moduleName === "TopologySeminar") {
      const index = document.createElement("a");
      index.href = "verification/TopologySeminar/";
      index.textContent = "Proof index";
      sources.at(-1).after(" · ", index);
      for (const h of headings) {
        const number = parseInt(h.textContent, 10);
        if (!number) continue;
        const plate = document.createElement("figure");
        const img = document.createElement("img");
        img.src = "books/TopologySeminar-" + number + ".svg";
        img.alt = ["Retraction after a section", "Cancel a common return journey",
          "Oriented edges and a normalized chain", "Commuting boundary maps",
          "Diagonal and off-diagonal uses of interchange"][number-1];
        img.width = 472;
        img.height = 210;
        plate.className = "course-plate";
        plate.append(img);
        h.after(plate);
      }
    }
    audit.href = "year4-axioms.json";
    audit.textContent = "Axiom report (JSON)";
    sources.at(-1).after(" · ", audit);
  }
  // Generate links from the headings so the chapter URLs also work when shared.
  const numbered = headings.filter(h => /^\d+\. /.test(h.textContent.trim()));
  if (numbered.length) {
    const index = document.createElement("details");
    index.className = "readings lesson-index";
    const summary = document.createElement("summary");
    summary.textContent = "Contents · " + numbered.length + " chapters";
    const list = document.createElement("ul");
    for (const h of numbered) {
      const row = document.createElement("li");
      const a = document.createElement("a");
      const url = new URL(location.pathname, location.origin);
      url.searchParams.set("chapter", parseInt(h.textContent, 10));
      a.href = url.href;
      a.textContent = h.textContent;
      row.append(a);
      list.append(row);
    }
    index.append(summary, list);
    (body.querySelector(".library-link") || body.querySelector("h1"))?.after(index);
  }

  for (const p of body.querySelectorAll(".mod-doc p")) {
    const match = /^(Exercise|Workshop|Example|Lemma|Theorem|Scope|Hint|Proof|Solution|Calculation)(?: \d+\.\d+)?\. /.exec(p.textContent);
    if (!match) continue;
    p.dataset.role = match[1];
    if (match[1] !== "Hint") continue;
    // Leave solutions and proof states searchable. A hint is optional on a first attempt.
    const tip = document.createElement("details");
    const prompt = document.createElement("summary");
    prompt.textContent = "Show hint";
    tip.className = "hint";
    p.replaceWith(tip);
    tip.append(prompt, p);
    tip.addEventListener("toggle", () => {
      prompt.textContent = tip.open ? "Hide hint" : "Show hint";
    });
  }
  const target = headings.find(h => h.textContent.trim().startsWith(chapter + ". "));
  if (target && !location.hash) requestAnimationFrame(() => target.scrollIntoView());
})();

// Verso sets a document base. Standalone chapters use relative links so they
// also work on mirrors, and supply the publication root on the body.
(() => {
  const chapter = document.querySelector("body.reading[data-root] article[data-book]");
  const article = chapter || document.querySelector(".code-content");
  if (!article || typeof HTMLDialogElement === "undefined") return;
  const root = new URL(document.body.dataset.root || ".", document.baseURI);
  const first = article.querySelector(chapter ? "a.pdf-link" : 'a[href^="books/"][href*=".pdf#page="]');
  if (!first) return;
  const source = first.href.split("#")[0];
  const sources = [...article.querySelectorAll('a[href*=".pdf#page="]')].filter(a =>
    a.href.split("#")[0] === source && /^#page=\d+$/.test(a.hash) && !a.hasAttribute("download")
  );
  if (!sources.length) return;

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
  const base = new URL("pdfjs/", root).href;
  const pageOf = a => Number(a.hash.slice(6));

  const titles = new Map();
  if (chapter) {
    titles.set(1, "Cover");
    for (const link of document.querySelectorAll(".chapters a[data-page]")) {
      const number = link.querySelector("span");
      const label = number ? link.textContent.slice(number.textContent.length).trim() : link.textContent.trim();
      titles.set(Number(link.dataset.page), number ? Number(number.textContent) + ". " + label : label);
    }
  }
  for (const a of sources) {
    if (titles.has(pageOf(a))) continue;
    const heading = a.closest(".mod-doc")?.querySelector("h2") || chapter?.querySelector("h1");
    titles.set(pageOf(a), (!a.closest("li") && heading ? heading : a).textContent.trim());
  }
  const bookmarks = [...titles.keys()].sort((a, b) => a - b);
  for (const page of bookmarks) {
    const option = document.createElement("option");
    option.value = page;
    option.textContent = titles.get(page);
    section.add(option);
  }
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
