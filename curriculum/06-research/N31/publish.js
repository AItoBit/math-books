// Rebuild the reading formats from the canonical N31 manuscript.
const fs = require("node:fs");
const path = require("node:path");
const crypto = require("node:crypto");
const cp = require("node:child_process");
function utf8(s){let out=[];for(let ch of s){let n=ch.codePointAt(0);if(n<128)out.push(n);else if(n<2048)out.push(192|(n>>6),128|(n&63));else if(n<65536)out.push(224|(n>>12),128|((n>>6)&63),128|(n&63));else out.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return Uint8Array.from(out)}
function renderBook(source,code,title,utf8){
  const esc=s=>s.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");
  const chunks=[];let re=/\/-!\s*([\s\S]*?)\s*-\//g,m;
  while((m=re.exec(source))){let c=chunks[chunks.length-1];if(c)c.code=source.slice(c.end,m.index).trim();chunks.push({doc:m[1],end:re.lastIndex});}
  chunks[chunks.length-1].code=source.slice(chunks[chunks.length-1].end).trim();
  const css="body{font-family:serif;line-height:1.55;max-width:48rem;margin:auto;padding:1.5rem;color:#17323c}h1{color:#175a60}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#edf4f3;padding:1em;font-size:.85em}a{color:#175a60}";
  function docHtml(c,i){let lines=c.doc.split(/\n\s*\n/);return lines.map((p,j)=>j===0?`<h1 id="chapter-${i}">${esc(p.replace(/^# /,""))}</h1>`:`<p>${esc(p).replace(/\n/g," ")}</p>`).join("\n")+"\n<pre><code>"+esc(c.code)+"</code></pre>";}
  let bodies=chunks.map(docHtml), names=chunks.map(c=>c.doc.split("\n")[0].replace(/^# /,""));
  let nav=names.map((n,i)=>`<li><a href="#chapter-${i}">${esc(n)}</a></li>`).join("");
  let html=`<!doctype html><html lang="en"><head><meta charset="utf-8"><title>${esc(title)}</title><style>${css}</style></head><body><nav><h2>Contents</h2><ol>${nav}</ol></nav>${bodies.map(b=>`<section>${b}</section>`).join("\n")}</body></html>`;
  let ascii=s=>s.normalize("NFKD").replace(/[\u0300-\u036f]/g,"").replace(/[·]/g,"-").replace(/[^\x20-\x7e\n]/g,"?");
  let lines=[];function add(s){for(let l of ascii(s).split("\n")){if(l.length<=82){lines.push(l);continue}while(l.length>92){let at=l.lastIndexOf(" ",82);if(at<35)at=82;lines.push(l.slice(0,at));l=l.slice(at).replace(/^ /,"");}lines.push(l);}}
  chunks.forEach((c,i)=>{if(i) add("");add(c.doc.replace(/^# /,""));add("");add(c.code);});
  let pages=[];for(let i=0;i<lines.length;i+=44)pages.push(lines.slice(i,i+44));
  const pdfesc=s=>s.replace(/\\/g,"\\\\").replace(/\(/g,"\\(").replace(/\)/g,"\\)");
  let objs=["<< /Type /Catalog /Pages 2 0 R >>", "", "<< /Type /Font /Subtype /Type1 /BaseFont /Courier >>"];
  let kids=[];pages.forEach((p,i)=>{let id=objs.length+1;kids.push(`${id} 0 R`);let stream=`BT /F1 9 Tf 11.6 TL 36 751 Td\n`+p.map((l,j)=>`${j?"T* ":""}(${pdfesc(l)}) Tj\n`).join("")+`ET\nBT /F1 8 Tf 36 24 Td (${code} - ${i+1}) Tj ET\n`;objs.push(`<< /Type /Page /Parent 2 0 R /MediaBox [0 0 612 792] /Resources << /Font << /F1 3 0 R >> >> /Contents ${id+1} 0 R >>`);objs.push(`<< /Length ${stream.length} >>\nstream\n${stream}endstream`);});
  objs[1]=`<< /Type /Pages /Kids [${kids.join(" ")}] /Count ${kids.length} >>`;
  let pdf="%PDF-1.4\n",offsets=[0];objs.forEach((o,i)=>{offsets.push(pdf.length);pdf+=`${i+1} 0 obj\n${o}\nendobj\n`;});let xref=pdf.length;pdf+=`xref\n0 ${offsets.length}\n0000000000 65535 f \n`+offsets.slice(1).map(x=>`${String(x).padStart(10,"0")} 00000 n \n`).join("")+`trailer\n<< /Size ${offsets.length} /Root 1 0 R >>\nstartxref\n${xref}\n%%EOF\n`;
  function crc(a){let c=0xffffffff;for(let x of a){c^=x;for(let i=0;i<8;i++)c=(c>>>1)^((c&1)?0xedb88320:0);}return (c^0xffffffff)>>>0;}
  function zip(files){let data=[],central=[];const u16=(a,n)=>a.push(n&255,(n>>>8)&255),u32=(a,n)=>{u16(a,n);u16(a,n>>>16)};for(let [name,body] of files){let n=utf8(name),b=utf8(body),c=crc(b),off=data.length;u32(data,0x04034b50);u16(data,20);u16(data,0x800);u16(data,0);u16(data,0);u16(data,0x5c21);u32(data,c);u32(data,b.length);u32(data,b.length);u16(data,n.length);u16(data,0);for(let x of n)data.push(x);for(let x of b)data.push(x);u32(central,0x02014b50);u16(central,20);u16(central,20);u16(central,0x800);u16(central,0);u16(central,0);u16(central,0x5c21);u32(central,c);u32(central,b.length);u32(central,b.length);u16(central,n.length);u16(central,0);u16(central,0);u16(central,0);u16(central,0);u32(central,0);u32(central,off);for(let x of n)central.push(x);}let off=data.length;for(let x of central)data.push(x);u32(data,0x06054b50);u16(data,0);u16(data,0);u16(data,files.length);u16(data,files.length);u32(data,central.length);u32(data,off);u16(data,0);return Uint8Array.from(data);}
  const xhtml=(t,b)=>`<?xml version="1.0" encoding="utf-8"?><html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops" lang="en"><head><title>${esc(t)}</title><link rel="stylesheet" type="text/css" href="style.css"/></head><body>${b}</body></html>`;
  let files=[["mimetype","application/epub+zip"],["META-INF/container.xml",`<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/></rootfiles></container>`],["OEBPS/content.opf",`<?xml version="1.0"?><package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="id"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="id">urn:ai-to-bit:${code}:2026</dc:identifier><dc:title>${esc(title)}</dc:title><dc:language>en</dc:language><meta property="dcterms:modified">2026-12-31T00:00:00Z</meta></metadata><manifest><item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/><item id="css" href="style.css" media-type="text/css"/>${names.map((_,i)=>`<item id="c${i}" href="c${i}.xhtml" media-type="application/xhtml+xml"/>`).join("")}</manifest><spine>${names.map((_,i)=>`<itemref idref="c${i}"/>`).join("")}</spine></package>`],["OEBPS/style.css",css],["OEBPS/nav.xhtml",xhtml("Contents",`<nav epub:type="toc" id="toc"><h1>Contents</h1><ol>${names.map((n,i)=>`<li><a href="c${i}.xhtml">${esc(n)}</a></li>`).join("")}</ol></nav>`)]];
  bodies.forEach((b,i)=>files.push([`OEBPS/c${i}.xhtml`,xhtml(names[i],b)]));
  return {html,pdf,epub:zip(files),pages:pages.length,chapters:chunks.length-1};
}
const root = __dirname;
const source = fs.readFileSync(path.join(root, "../../../MathBooks/Research/N31.lean"), "utf8");
const out = renderBook(source, "N31", "Kinetic Theory", utf8);
const files = {"N31.lean": source, "N31.html": out.html, "N31.pdf": out.pdf, "N31.epub": out.epub};
const sha256 = {};
for (const [name, data] of Object.entries(files)) {
  const bytes = typeof data === "string" ? Buffer.from(data, "utf8") : Buffer.from(data);
  fs.writeFileSync(path.join(root, name), bytes);
  sha256[name] = crypto.createHash("sha256").update(bytes).digest("hex");
}
const names = [];
const namespaces = [];
source.split("\n").forEach((line, i) => {
  let m;
  if ((m = line.match(/^namespace (\w+)/))) namespaces.push(m[1]);
  else if (/^end \w+/.test(line)) namespaces.pop();
  else if ((m = line.match(/^theorem (\w+)/))) names.push({name: [...namespaces, m[1]].join("."), line: i+1});
});
fs.writeFileSync(path.join(root, "proofs.md"), "# N31 · Proof index\n\n| Declaration | Source line |\n| --- | ---: |\n" + names.map(n => `| ${n.name} | [L${n.line}](N31.lean#L${n.line}) |\n`).join("")); 
fs.writeFileSync(path.join(root, "edition.json"), JSON.stringify({code:"N31",status:"draft",target_pdf_pages:400,pdf_pages:out.pages,chapters:out.chapters,checked_declarations:names.length,formal_declarations:names.length,sha256},null,2)+"\n");
cp.execFileSync("python3", [path.join(root, "check.py"), "--write"], {stdio:"inherit"});
