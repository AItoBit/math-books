<!doctype html>
<html lang="en"><head>
<meta charset="utf-8"><meta name="viewport" content="width=device-width,initial-scale=1">
<title>Model Theory · Math Books</title>
<style>
@@CSS@@
*{box-sizing:border-box}
:root{color-scheme:light dark;--paper:#fff;--line:#cbdcd9;--tint:#eaf5f3;--steel:#516574}
body{margin:0;background:var(--paper);font-size:1.18rem;line-height:1.68}
header{background:#102f42;color:#fff;display:flex;justify-content:space-between;align-items:center;gap:.8rem;flex-wrap:wrap;padding:.95rem 4vw;font:600 .95rem system-ui}
header a{color:#b3f8e5;text-decoration:none}header span a{margin-right:1.15rem;display:inline-block;padding:.35rem 0}
header .home{font-family:Georgia,serif;font-size:1.45rem;font-weight:400;color:white}
header .home small{font:600 .85rem system-ui;letter-spacing:.1em;color:#9de6d5;margin-right:1.3rem}
main{display:grid;grid-template-columns:19rem minmax(0,1fr);max-width:86rem;margin:auto}
nav{height:100vh;position:sticky;top:0;overflow-y:auto;padding:1.4rem 1.45rem 3rem;border-right:1px solid var(--line);font-size:.94rem;line-height:1.4;scrollbar-width:thin}
nav h2{font-size:1rem;margin:1.3rem 0 .95rem}nav ol,nav ul{padding-left:1.75rem;margin:0}nav li{color:var(--steel);font-size:.89rem;margin-bottom:.28rem}
nav a{display:block;color:inherit;text-decoration:none;padding:.34rem .48rem;overflow-wrap:anywhere}
nav a[aria-current],nav a:hover{background:var(--tint);color:#00675d}
main>:last-child{min-width:0;padding:2.3rem 5vw 5rem}
article,.bar{max-width:44rem;margin:auto;outline:0}
article{padding-top:2rem}article[id^="proof-"]{max-width:60rem;font-size:1.08rem}
h1{font-size:clamp(2rem,4vw,3.1rem);margin:.48em 0 .85em;overflow-wrap:anywhere;line-height:1.1}
h2{font-size:1.32rem}pre{font-size:.91rem;margin-top:.6rem}details{margin:1.4rem 0}
summary{cursor:pointer;color:var(--steel);font:600 .94rem system-ui}
.bar{display:flex;align-items:center;justify-content:space-between;gap:.65rem;border-bottom:1px solid var(--line);padding-bottom:1rem;flex-wrap:wrap;font:.94rem system-ui}
button,input{color:inherit;background:var(--paper);border:1px solid var(--line);font:inherit;border-radius:5px;padding:.55rem .65rem}
button{cursor:pointer}button:hover{background:var(--tint)}input{width:100%;margin:.5rem 0}
a:focus-visible,input:focus-visible,button:focus-visible,summary:focus-visible{outline:3px solid #ca7837;outline-offset:3px}
#finder{font-size:1rem}#sections label{font-weight:600}#none{font-size:.95rem}
@media(prefers-color-scheme:dark){:root{--paper:#112431;--line:#375568;--steel:#c6d9e3;--tint:#183f47}nav a[aria-current],nav a:hover{color:#b6f6e7}}
@media(max-width:840px){main{display:block}nav{height:auto;position:static;border:0}main>:last-child{padding:1.3rem 5.7vw 3rem}body{font-size:1.1rem}header{padding:1.15rem 5.7vw}.on nav:not(.expanded){display:none}.on nav.expanded+div{display:none}.bar{font-size:.92rem}pre{font-size:.82rem}}
@media print{nav,header,.bar,summary{display:none}main{display:block}}
</style></head>
<body><header><a class="home" href="#c0"><small>F8</small>Model Theory</a><span>
<a href="ModelTheory.pdf" download>PDF · 450 pages</a><a href="ModelTheory.epub" download>EPUB</a><a href="ModelTheory.lean" download>Lean 4</a><a href="audit.json">Axiom report</a></span></header>
<main><nav id="toc" aria-label="Book contents"><div id="sections"><label for="finder">Find a chapter or proof</label><input id="finder" type="search" placeholder="Try compactness" autocomplete="off"></div>
<p id="none" hidden>No matches. Try a shorter phrase.</p>
@@NAV@@
</nav><div><div class="bar"><a href="#toc">Contents</a><button id="toggle" type="button">Show Lean proofs</button><a id="print" href="ModelTheory.pdf">Print page</a></div>
@@BOOK@@
</div></main>
<script>
const nav=document.getElementById('toc'),find=document.getElementById('finder'),toggle=document.getElementById('toggle'),chapters=[...document.querySelectorAll('article')],links=[...nav.querySelectorAll('a')];
let shown=false;
const searchText=links.map(a=>{
 const el=document.getElementById(a.hash.slice(1));
 return [a.textContent,...Array.from(el.querySelectorAll('h2,p,code'),x=>x.textContent)].join(' ').toLowerCase()
});
function filter(){
 const s=find.value.trim().toLowerCase();let hits=0;
 links.forEach((a,i)=>{const ok=searchText[i].includes(s);a.parentElement.hidden=!ok;if(ok)hits++})
 document.getElementById('none').hidden=hits>0
}
function route(){
 const id=location.hash.slice(1),toc=id==='toc';
 const current=chapters.find(a=>a.id===id)||chapters[0];
 nav.classList.toggle('expanded',toc);
 if(!toc){find.value='';filter()}
 for(const a of chapters)a.hidden=a!==current;
 for(const a of links){if(a.hash==='#'+current.id)a.setAttribute('aria-current','page');else a.removeAttribute('aria-current')}
 toggle.hidden=!current.querySelector('details');
 const n=current.querySelector('.meta')?.textContent.match(/\d+$/)?.[0]||446;
 const p=document.getElementById('print');p.href='ModelTheory.pdf#page='+n;p.textContent='Print page '+n;
 document.title=current.querySelector('h1').textContent+' · Model Theory';
 if(toc){nav.scrollTop=0;find.focus()}else{current.focus({preventScroll:true});nav.querySelector('[aria-current]')?.scrollIntoView({block:'nearest'})}
 window.scrollTo(0,0)
}
find.addEventListener('input',filter);
toggle.onclick=()=>{shown=!shown;for(const d of document.querySelectorAll('details'))d.open=shown;toggle.textContent=shown?'Hide Lean proofs':'Show Lean proofs'};
document.body.classList.add('on');window.addEventListener('hashchange',route);
nav.addEventListener('click',e=>{if(e.target.hash===location.hash)route()});route();
</script></body></html>
