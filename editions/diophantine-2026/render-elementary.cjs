// Generate the elementary study edition from the literate Lean source.
// Usage: node editions/diophantine-2026/render-elementary.cjs /path/to/STIXTwoMath-Regular.ttf
// The font is distributed under the SIL OFL; see STIX-OFL.txt.
function renderBook(source,font) {
 const ascii=s=>Uint8Array.from(s,c=>c.charCodeAt(0)&255);
 const utf=s=>{let a=[];for(let c of s){let n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|n>>6,128|n&63);else if(n<65536)a.push(224|n>>12,128|n>>6&63,128|n&63);else a.push(240|n>>18,128|n>>12&63,128|n>>6&63,128|n&63)}return Uint8Array.from(a)};
 const cat=(...a)=>{let b=new Uint8Array(a.reduce((n,x)=>n+x.length,0)),p=0;for(let x of a){b.set(x,p);p+=x.length}return b};
 const view=new DataView(font.buffer,font.byteOffset,font.byteLength),u16=p=>view.getUint16(p),i16=p=>view.getInt16(p),u32=p=>view.getUint32(p);
 let tables={};for(let i=0;i<u16(4);i++){let p=12+16*i;tables[String.fromCharCode(...font.slice(p,p+4))]=u32(p+8)}
 let cm=tables.cmap, subt=[];for(let i=0;i<u16(cm+2);i++){let p=cm+4+8*i, off=cm+u32(p+4);subt.push([u16(off),off,u16(p),u16(p+2)])}
 let tab=subt.find(x=>x[0]===12&&x[2]===3)||subt.find(x=>x[0]===4&&x[2]===3);if(!tab)throw Error("No Unicode cmap");
 let glyph=n=>{let p=tab[1];if(tab[0]===12){let lo=0,hi=u32(p+12);while(lo<hi){let m=(lo+hi)>>1,q=p+16+12*m;if(n<u32(q))hi=m;else if(n>u32(q+4))lo=m+1;else return u32(q+8)+n-u32(q)}return 0}
 let count=u16(p+6)/2,ends=p+14,starts=ends+2*count+2,deltas=starts+2*count,ranges=deltas+2*count;for(let i=0;i<count;i++){if(n>u16(ends+2*i))continue;if(n<u16(starts+2*i))return 0;let d=i16(deltas+2*i),r=u16(ranges+2*i);if(!r)return (n+d)&65535;let g=u16(ranges+2*i+r+2*(n-u16(starts+2*i)));return g?(g+d)&65535:0}return 0};
 let units=u16(tables.head+18),hm=u16(tables.hhea+34),width=g=>Math.round(u16(tables.hmtx+4*Math.min(g,hm-1))*1000/units),scale=n=>Math.round(n*1000/units);
 let parts=[],last=0;for(let m of source.matchAll(/\/-!([\s\S]*?)-\//g)){if(m.index>last)parts.push({code:true,s:source.slice(last,m.index).trim()});parts.push({code:false,s:m[1].trim()});last=m.index+m[0].length}if(last<source.length)parts.push({code:true,s:source.slice(last).trim()});
 let esc=s=>s.replace(/&/g,"&amp;").replace(/</g,"&lt;").replace(/>/g,"&gt;").replace(/"/g,"&quot;");
 let clean=s=>s.replace(/^\*\*(#{1,6}) (.*?)\*\*$/gm,"$1 $2").replace(/\\_/g,"_").replace(/\\([\[\]])/g,"$1");
 let htmlbody="",lines=[];
 for(let part of parts){if(!part.s)continue;let s=part.code?part.s:clean(part.s);
 if(part.code){htmlbody+="<pre><code>"+esc(s)+"</code></pre>\n";for(let l of s.split("\n"))lines.push({s:l,sz:8,code:true});lines.push({s:"",sz:8});continue}
 for(let block of s.split(/\n\s*\n/)){let b=block.trim();if(!b)continue;let h=b.match(/^(#{1,6}) (.*)$/);if(h){let level=Math.min(3,h[1].length);htmlbody+=`<h${level}>${esc(h[2])}</h${level}>\n`;lines.push({s:h[2],sz:level===1?18:13});continue}
 b=b.replace(/^\*\*(.*?)\*\*$/gm,"$1");htmlbody+="<p>"+esc(b.replace(/\n/g," "))+"</p>\n";lines.push({s:b.replace(/\n/g," "),sz:10});lines.push({s:"",sz:5})}}
 let css="body{font-family:serif;line-height:1.55;max-width:48rem;margin:auto;padding:2rem;color:#172332}h1,h2,h3{color:#183c5b}pre{white-space:pre-wrap;overflow-wrap:anywhere;background:#f0f3f5;padding:1em;font-size:.85em}p{overflow-wrap:anywhere}";
 let xhtml=`<?xml version="1.0" encoding="utf-8"?>\n<html xmlns="http://www.w3.org/1999/xhtml" lang="en"><head><title>Elementary Number Theory</title><link rel="stylesheet" type="text/css" href="style.css"/></head><body>${htmlbody}<p>Source: Duc-Tam Nguyen, Math 3.0, T1, version 0.1.89 (2026). CC BY-NC-SA 4.0. Independent study edition.</p></body></html>`;
 let html=`<!DOCTYPE html><html lang="en"><head><meta charset="utf-8"><title>Elementary Number Theory</title><style>${css}</style></head><body>${htmlbody}<p>Source: Duc-Tam Nguyen, Math 3.0, T1, version 0.1.89 (2026). CC BY-NC-SA 4.0. Independent study edition.</p></body></html>`;
 let le=(n,k)=>Uint8Array.from({length:k},(_,i)=>(n>>>(8*i))&255);
 let crc=b=>{let c=0xffffffff;for(let x of b){c^=x;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0)}return(c^0xffffffff)>>>0};
 let entries=[["mimetype","application/epub+zip"],["META-INF/container.xml",'<?xml version="1.0"?><container version="1.0" xmlns="urn:oasis:names:tc:opendocument:xmlns:container"><rootfiles><rootfile full-path="OEBPS/content.opf" media-type="application/oebps-package+xml"/></rootfiles></container>'],["OEBPS/content.opf",'<?xml version="1.0" encoding="utf-8"?><package xmlns="http://www.idpf.org/2007/opf" version="3.0" unique-identifier="id"><metadata xmlns:dc="http://purl.org/dc/elements/1.1/"><dc:identifier id="id">urn:aitobit:elementary-number-study:2026</dc:identifier><dc:title>Elementary Number Theory</dc:title><dc:language>en</dc:language><dc:creator>AItoBit Mathematics</dc:creator><meta property="dcterms:modified">2027-01-01T00:00:00Z</meta></metadata><manifest><item id="book" href="book.xhtml" media-type="application/xhtml+xml"/><item id="nav" href="nav.xhtml" media-type="application/xhtml+xml" properties="nav"/><item id="css" href="style.css" media-type="text/css"/></manifest><spine><itemref idref="book"/></spine></package>'],["OEBPS/nav.xhtml",'<?xml version="1.0"?><html xmlns="http://www.w3.org/1999/xhtml" xmlns:epub="http://www.idpf.org/2007/ops"><head><title>Contents</title></head><body><nav epub:type="toc"><ol><li><a href="book.xhtml">Elementary Number Theory</a></li></ol></nav></body></html>'],["OEBPS/book.xhtml",xhtml],["OEBPS/style.css",css]];
 let locals=[],central=[],offset=0;for(let [name,s] of entries){let n=utf(name),b=utf(s),c=crc(b);let lh=cat(le(0x04034b50,4),le(20,2),le(0x800,2),le(0,2),le(0,4),le(c,4),le(b.length,4),le(b.length,4),le(n.length,2),le(0,2),n);locals.push(lh,b);central.push(cat(le(0x02014b50,4),le(20,2),le(20,2),le(0x800,2),le(0,2),le(0,4),le(c,4),le(b.length,4),le(b.length,4),le(n.length,2),le(0,2),le(0,2),le(0,2),le(0,2),le(0,4),le(offset,4),n));offset+=lh.length+b.length}
 let cent=cat(...central),epub=cat(...locals,cent,le(0x06054b50,4),le(0,2),le(0,2),le(entries.length,2),le(entries.length,2),le(cent.length,4),le(offset,4),le(0,2));
 let chars=new Map(),missing=new Set();for(let l of lines)for(let c of l.s){if(chars.has(c))continue;let g=glyph(c.codePointAt(0));if(!g)missing.add(c);chars.set(c,{id:chars.size+1,g,w:width(g)})}
 let hex=(n,k=4)=>n.toString(16).padStart(k,"0").toUpperCase(),encoded=s=>[...s].map(c=>hex(chars.get(c).id)).join("");
 let pages=[],ops=[],y=780;function page(){if(ops.length)pages.push(ops.join("\n"));ops=[];y=780}
 for(let l of lines){let sz=l.sz;if(!l.s){y-=sz;continue}let remaining=[...l.s];while(remaining.length){let n=0,w=0,limit=495*1000/sz;while(n<remaining.length&&w+chars.get(remaining[n]).w<=limit){w+=chars.get(remaining[n]).w;n++}if(!n)n=1;if(n<remaining.length&&!l.code){let j=remaining.slice(0,n).lastIndexOf(" ");if(j>n/2)n=j+1}let line=remaining.splice(0,n).join("");if(y<52)page();ops.push(`BT /F1 ${sz} Tf 50 ${y} Td <${encoded(line)}> Tj ET`);y-=sz*1.45} }page();
 let objs=[null],add=b=>{objs.push(typeof b==="string"?ascii(b):b);return objs.length-1},stream=(dict,b)=>cat(ascii(`<< ${dict} /Length ${b.length} >>\nstream\n`),b,ascii("\nendstream"));
 let catalog=add(""),pagesObj=add(""),fontObj=add(""),cidObj=add(""),desc=add(""),ff=add(stream(`/Length1 ${font.length}`,font));
 let gid=new Uint8Array(2*(chars.size+1));for(let v of chars.values()){gid[2*v.id]=v.g>>8;gid[2*v.id+1]=v.g&255}let gidObj=add(stream("",gid));
 let pairs=[...chars].map(([c,v])=>`<${hex(v.id)}> <${hex(c.codePointAt(0))}>`),cmap="/CIDInit /ProcSet findresource begin\n12 dict begin\nbegincmap\n/CIDSystemInfo << /Registry (Adobe) /Ordering (UCS) /Supplement 0 >> def\n/CMapName /Unicode def\n/CMapType 2 def\n1 begincodespacerange\n<0000> <FFFF>\nendcodespacerange\n";
 for(let i=0;i<pairs.length;i+=100){let a=pairs.slice(i,i+100);cmap+=`${a.length} beginbfchar\n${a.join("\n")}\nendbfchar\n`}cmap+="endcmap\nCMapName currentdict /CMap defineresource pop\nend\nend";let uni=add(stream("",ascii(cmap)));
 let head=tables.head,hhea=tables.hhea,bbox=[36,38,40,42].map(i=>scale(i16(head+i))).join(" ");
 objs[desc]=ascii(`<< /Type /FontDescriptor /FontName /STIXTwoMath-Regular /Flags 4 /FontBBox [${bbox}] /ItalicAngle 0 /Ascent ${scale(i16(hhea+4))} /Descent ${scale(i16(hhea+6))} /CapHeight 750 /StemV 80 /FontFile2 ${ff} 0 R >>`);
 objs[cidObj]=ascii(`<< /Type /Font /Subtype /CIDFontType2 /BaseFont /STIXTwoMath-Regular /CIDSystemInfo << /Registry (Adobe) /Ordering (Identity) /Supplement 0 >> /FontDescriptor ${desc} 0 R /CIDToGIDMap ${gidObj} 0 R /DW 1000 /W [1 [${[...chars.values()].map(v=>v.w).join(" ")}]] >>`);
 objs[fontObj]=ascii(`<< /Type /Font /Subtype /Type0 /BaseFont /STIXTwoMath-Regular /Encoding /Identity-H /DescendantFonts [${cidObj} 0 R] /ToUnicode ${uni} 0 R >>`);
 let ids=[];for(let p of pages){let st=add(stream("",ascii(p)));ids.push(add(`<< /Type /Page /Parent ${pagesObj} 0 R /MediaBox [0 0 595 842] /Resources << /Font << /F1 ${fontObj} 0 R >> >> /Contents ${st} 0 R >>`))}
 objs[pagesObj]=ascii(`<< /Type /Pages /Count ${ids.length} /Kids [${ids.map(i=>i+" 0 R").join(" ")}] >>`);objs[catalog]=ascii(`<< /Type /Catalog /Pages ${pagesObj} 0 R >>`);
 let chunks=[ascii("%PDF-1.7\n%\xE2\xE3\xCF\xD3\n")],offs=[0],pos=chunks[0].length;for(let i=1;i<objs.length;i++){offs.push(pos);let b=cat(ascii(`${i} 0 obj\n`),objs[i],ascii("\nendobj\n"));chunks.push(b);pos+=b.length}
 let xref=pos;chunks.push(ascii(`xref\n0 ${objs.length}\n0000000000 65535 f \n`+offs.slice(1).map(n=>String(n).padStart(10,"0")+" 00000 n \n").join("")+`trailer\n<< /Size ${objs.length} /Root ${catalog} 0 R >>\nstartxref\n${xref}\n%%EOF\n`));
 return {pdf:cat(...chunks),epub,html,missing:[...missing],pages:pages.length};
}
const fs = require("node:fs");
const path = require("node:path");
if (!process.argv[2]) throw Error("Pass the STIX Two Math regular TTF path");
const source = fs.readFileSync(path.resolve(__dirname, "../../MathBooks/ElementaryNumberStudy.lean"), "utf8");
const font = new Uint8Array(fs.readFileSync(process.argv[2]));
const result = renderBook(source, font);
if (result.missing.length) throw Error("Font lacks: " + result.missing.join(" "));
fs.writeFileSync(path.join(__dirname, "ElementaryNumberStudy.pdf"), result.pdf);
fs.writeFileSync(path.join(__dirname, "ElementaryNumberStudy.epub"), result.epub);
fs.writeFileSync(path.join(__dirname, "ElementaryNumberStudy.html"), result.html);
console.log("Rendered " + result.pages + " PDF pages and EPUB");
