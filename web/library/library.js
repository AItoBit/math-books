(() => {
  const one = selector => document.querySelector(selector);
  const get = key => { try { return localStorage.getItem("math-books:" + key); } catch { return null; } };
  const save = (key, value) => { try { localStorage.setItem("math-books:" + key, value); } catch {} };
  const theme = one("#theme");
  const preference = matchMedia("(prefers-color-scheme: dark)");
  function setTheme(mode) {
    const dark = mode === "dark" || (!mode && preference.matches);
    document.documentElement.dataset.theme = dark ? "dark" : "light";
    theme.setAttribute("aria-pressed", String(dark));
    theme.lastElementChild.textContent = dark ? "Light" : "Dark";
    theme.title = "Switch to " + (dark ? "light" : "dark") + " mode";
  }
  setTheme(get("theme"));
  theme.hidden = false;
  theme.onclick = () => {
    const next = document.documentElement.dataset.theme === "dark" ? "light" : "dark";
    save("theme", next);
    setTheme(next);
  };
  preference.addEventListener("change", () => setTheme(get("theme")));

  // All reading links remain ordinary anchors, even with no local storage.
  const article = one("article[data-book]");
  const guide = one(".book-info");
  if (article) {
    const {book, number} = article.dataset;
    save("last", book);
    save("chapter:" + book, number);
    const narrow = matchMedia("(max-width: 820px)");
    const toc = one(".toc");
    function fitContents() {
      toc.open = !narrow.matches;
      const item = toc.querySelector("[aria-current]");
      const side = toc.parentElement;
      if (toc.open && item) side.scrollTop = Math.max(0, item.offsetTop - side.clientHeight * .5);
    }
    fitContents();
    narrow.addEventListener("change", fitContents);
  }
  if (guide) {
    const openGuide = () => {
      if (location.hash !== "#foundations") return;
      const start = one("#foundations");
      if (start) {
        start.closest("details").open = true;
        start.scrollIntoView();
      }
    };
    openGuide();
    window.addEventListener("hashchange", openGuide);
    const number = Number(get("chapter:" + guide.dataset.book));
    const chapters = document.querySelectorAll(".chapters a[data-page]");
    if (number > 1 && chapters[number - 1]) {
      const start = one(".primary");
      start.textContent = "Resume chapter " + number + " →";
      start.href = chapters[number - 1].href;
    }
  }
  if (navigator.clipboard) {
    for (const block of document.querySelectorAll(".lean")) {
      const code = block.querySelector("code");
      const button = document.createElement("button");
      button.type = "button";
      button.className = "copy";
      button.textContent = "Copy";
      button.setAttribute("aria-live", "polite");
      button.onclick = async () => {
        try {
          await navigator.clipboard.writeText(code.textContent);
          button.textContent = "Copied";
        } catch {
          getSelection().selectAllChildren(code);
          button.textContent = "Selected";
        }
        setTimeout(() => { button.textContent = "Copy"; }, 2000);
      };
      block.append(button);
    }
  }
  const filters = one(".filters");
  if (!filters || !one(".shelf")) return;

  const input = filters.querySelector("input[type=search]");
  const tabs = Array.from(document.querySelectorAll(".tabs button"));
  const cards = Array.from(document.querySelectorAll(".volume"));
  const summary = one("#stats").textContent;
  const url = new URL(location.href);
  let year = url.searchParams.get("level") === "research" ? "research" : url.searchParams.get("year");
  if (!tabs.some(tab => tab.dataset.year === year)) year = "";
  input.value = url.searchParams.get("q") || "";
  const normal = s => s.normalize("NFD").replace(/\p{M}/gu,"").toLowerCase();
  const amount = (n, name) => n + " " + name + (n === 1 ? "" : "s");
  function filter(update = true) {
    const query = input.value.trim();
    const words = normal(query).split(/\s+/);
    let books = 0, chapters = 0;
    for (const tab of tabs) tab.setAttribute("aria-pressed", String(tab.dataset.year === year));
    for (const card of cards) {
      card.hidden = !!year && card.dataset.year !== year;
      if (card.hidden) continue;
      const title = normal(card.querySelector("h2").textContent + " " + (card.dataset.aliases || ""));
      const code = normal(card.dataset.code || card.dataset.book);
      const terms = words.filter(word => word !== code && !title.includes(word));
      const matches = card.querySelector(".matches");
      let hits = 0;
      for (const row of matches.querySelectorAll("li")) {
        const name = normal(row.textContent);
        row.hidden = !terms.every(word => name.includes(word));
        if (!row.hidden) hits++;
      }
      card.hidden = !hits;
      matches.hidden = !terms.length || !hits;
      matches.open = !matches.hidden && hits <= 4;
      matches.querySelector("summary").textContent = amount(hits, "matching chapter");
      if (hits) { books++; chapters += hits; }
    }
    one(".empty").hidden = !!books;
    one("#stats").textContent = year || query ?
      amount(books, year === "research" ? "research draft" : "book") +
      " · " + amount(chapters, "chapter") : summary;
    if (update) {
      const research = year === "research";
      for (const [key, val] of [["year", research ? "" : year], ["level", research ? "research" : ""], ["q", query]]) {
        if (val) url.searchParams.set(key, val);
        else url.searchParams.delete(key);
      }
      try { history.replaceState(null, "", url); } catch {}
    }
  }
  function resume() {
    const card = cards.find(c => c.dataset.book === get("last"));
    if (!card) return;
    const number = Number(get("chapter:" + card.dataset.book));
    const link = card.querySelectorAll(".matches a")[number - 1];
    if (!link) return;
    const resume = one("#resume");
    resume.textContent = "Continue " + card.querySelector("h2").textContent + " · Ch. " + number + " →";
    resume.href = link.href;
    resume.hidden = false;
  }
  for (const tab of tabs) tab.onclick = () => { year = tab.dataset.year; filter(); };
  input.oninput = () => filter();
  one(".empty button").onclick = () => {
    input.value = "";
    year = "";
    filter();
    input.focus();
  };
  filters.hidden = false;
  filter(false);
  resume();
  addEventListener("pageshow", resume);
})();
