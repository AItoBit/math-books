"""Build a selective, linked concordance for the reading and the labs."""
from pathlib import Path
import fitz,re,unicodedata as ud
def fold(x):
    return ''.join(c for c in ud.normalize('NFKD',x) if not ud.combining(c)).casefold()
terms="""Abel|absolute value|Academy of Sciences|addition|algebra|algebraic equations|algebraic functions|algorithms|analysis|analytic functions|analytic geometry|arithmetic|associativity|astronomy|axioms|Babbage|Barrow|bases|Bernoulli|Bessel|Bézout|binomial theorem|Bohr|Bolyai|boundary|Brouncker|Cantor|cardinal|Cartesian|Cataldi|Cauchy|Cayley|Ceres|chain|Chasles|circle|Clairaut|coefficients|Cohen|complex numbers|congruences|conic sections|consistency|construction|continued fractions|continuity|continuum|convergence|coordinates|Copernicus|cosine|Cotes|Cramer|cross-ratio|curvature|curves|d'Alembert|De Moivre|Dedekind|Descartes|descriptive geometry|determinants|diagonal|difference|differential calculus|differential equations|Diophantine|Dirichlet|discriminant|distance|duality|dynamics|electricity|elliptic functions|elliptic integrals|energy|equations|errors|Euclid|Euler|evidence|existence|experiment|factorial|Fermat|Fibonacci|figures|finite|fluxions|formal proof|Fourier|fractions|functional equations|functions|Galileo|Galois|gamma function|Gauss|geodesic|geometric series|geometry|Gödel|Goldbach|Grassmann|gravitation|groups|Halley|Hamilton|harmonic|heat|Hegel|Hermite|Hilbert|Hooke|Huygens|hypothesis|ideals|identity|imaginary|incommensurable|increment|induction|infinite series|infinitesimal|infinity|integers|integral calculus|integration|interpolation|intuition|invariants|inverse|irrational|Jacobi|Kepler|Klein|Kolmogorov|Kowalevski|Kronecker|Kummer|Lagrange|Lambert|Laplace|laws of motion|Lean|least squares|Legendre|Leibniz|letters|Lie|limit|lines|Lobachevsky|logarithms|logic|machines|Maclaurin|manuscripts|matrices|Maxwell|mean|mechanics|Mercator|method of fluxions|Monge|motion|multiplication|natural numbers|Newton|Noether|non-Euclidean|notation|number theory|observations|optics|order|parallel|Pascal|Peano|periodic|permutations|philosophy|physics|plane|Poincaré|polynomials|potential|power series|primes|probability|projection|proportion|Pythagoras|quadratic forms|quadrature|quantics|quaternions|quintic|rational|reasoning|remainder|residues|Riemann|roots|rotation|Royal Society|series|sine|solutions|space|sphere|squares|straight line|substitution|surfaces|Sylvester|symmetry|synthetic geometry|tangent|Taylor|theory of numbers|topology|transcendental|transformations|triangle|trigonometry|Turing|uniform|variables|variation|vectors|Wallis|Weierstrass|Wren|zero""".split('|')
def make(pdf,number=8):
    doc=fitz.open(pdf)
    pages={i+1:fold(' '.join(doc[i].get_text(clip=fitz.Rect(18,55,432,609)).replace('-\n','').split())) for i in range(6,390)}
    lines=[]
    for key in sorted(terms,key=fold):
        pattern=re.compile(r'\b'+re.escape(fold(key))+r'\b')
        hits=[(len(pattern.findall(v)),j) for j,v in pages.items() if pattern.search(v)]
        if not hits:continue
        selected=sorted(j for _,j in sorted(hits,key=lambda h:(-h[0],h[1]))[:7])
        lines.append((key,', '.join(r'\hyperlink{page.%s}{%s}'%(n,n) for n in selected)))
    print(len(lines),'entries')
    out=[]
    for i in range(number):
        part=lines[len(lines)*i//number:len(lines)*(i+1)//number]
        out.append(r'\clearpage\def\wherein{Index}\def\who{Names and subjects}\pdfbookmark[1]{Index %s to %s}{index%d}'%(part[0][0],part[-1][0],i))
        out.append(r'\kicker{SELECTED REFERENCES\qquad / \qquad %d OF %d}\bighead{%s to %s}'%(i+1,number,part[0][0],part[-1][0]))
        out.append(r'{\fontsize{10.5}{12}\selectfont\parindent=0pt\raggedright')
        if i==0: out.append(r'\textsf{Up to seven pages per entry, favouring pages with repeated mentions. Numbers link to the text.}\par\medskip')
        for key,nums in part:out.append(r'\noindent\textbf{%s}\enspace %s\par\vspace{3.2pt}'%(key,nums))
        out.append('}')
    Path('index.tex').write_text('\n'.join(out)+'\n',encoding='utf8')
if __name__=='__main__':make('content.pdf')
