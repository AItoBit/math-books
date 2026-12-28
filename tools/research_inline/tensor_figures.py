"""Labelled vector diagrams for F25. The source caption doubles as alt text."""
from html import escape
from math import hypot

# x runs to the right and y downwards in a 444 by 142 frame.
SQUARES = {
    6: ('((A B) C)', 'A (B C)', "((A′ B′) C′)", "A′ (B′ C′)",
        'associate', 'map', 'map', 'associate'),
    8: ('F(A) F(B)', 'F(AB)', 'F(C) F(D)', 'F(CD)',
        'compare', 'Ff, Fg', 'F(f ⊗ g)', 'compare'),
    16: ('v ⊗ w', 'gv ⊗ gw', 'w ⊗ v', 'gw ⊗ gv',
         'act', 'flip', 'flip', 'act'),
    46: ('V × R', 'M', 'V', 'M', 'extension', 'insert 1', 'id', 'f'),
    51: ('x', 'xw', 'yx', '(yx)w', 'append w', 'left y', 'left y', 'append w'),
    53: ('X ⊗ Z', 'Z ⊗ X', 'Y ⊗ Z', 'Z ⊗ Y', 'cross X', 'f ⊗ id', 'id ⊗ f', 'cross Y'),
    54: ('h', 'ghg⁻¹', 'hk', '(ghk)g⁻¹', 'conjugate', '× k', '× gkg⁻¹', 'conjugate'),
}

def drawing(text):
    if not text.startswith("**Figure "):
        return None
    chapter = int(text.split()[1])
    segments, labels = [], []
    def path(*pts):
        segments.extend((*a, *b) for a,b in zip(pts, pts[1:]))
    def arrow(x, y, u, v):
        path((x, y), (u, v))
        d = hypot(u-x, v-y)
        a,b = (u-x)/d, (v-y)/d
        for k in (-4, 4):
            path((u,v), (u-8*a-k*b, v-8*b+k*a))
    if chapter in SQUARES:
        coords = [(101,23),(343,23),(101,118),(343,118),
                  (222,45),(50,71),(394,71),(222,96)]
        labels = [(x,y,t) for (x,y),t in zip(coords,SQUARES[chapter])]
        arrow(164,23,280,23)
        if chapter == 46:
            arrow(101,99,101,42)
        else:
            arrow(101,42,101,99)
        arrow(343,42,343,99)
        arrow(164,118,280,118)
    elif chapter in (1, 30):
        values = ['((ab)c)d', '(ab)(cd)', 'a(b(cd))', '(a(bc))d', 'a((bc)d)']
        if chapter == 30:
            values = ['start', 'D', 'D P D', 'B', 'D B']
        labels = [(x,y,t) for (x,y),t in zip(
            [(56,71),(222,22),(388,71),(144,119),(300,119)], values)]
        for edge in [(91,60,176,26),(268,26,353,60),
                     (76,86,109,109),(184,119,260,119),(335,109,368,86)]:
            arrow(*edge)
    elif chapter == 12:
        # Read from bottom to top. The short middle strand turns twice.
        path((61,120),(61,37),(68,28),(88,28),(95,37),(95,104),
             (102,113),(122,113),(129,104),(129,19))
        segments = [(190-x,y,190-u,v) for x,y,u,v in segments]
        arrow(167,71,257,71)
        path((338,120),(338,19))
        labels = [(148,116,'U'),(42,22,'U'),(78,72,'U∨'),
                  (212,51,'contract'),(359,116,'U'),(359,22,'U')]
    elif chapter == 3:
        labels = [(34,71,'I'),(128,71,'X'),(222,27,'I'),(222,115,'X'),
                  (316,27,'I'),(316,115,'X'),(410,27,'I'),(410,115,'X')]
        for i,j in [(0,1),(1,2),(1,3),(2,5),(3,4),(3,5),(4,7),(5,6),(5,7)]:
            x,y,_ = labels[i]
            a,b,_ = labels[j]
            arrow(x+15,y+(b-y)*.16,a-15,b-(b-y)*.16)
    elif chapter == 40:
        for dx, word in [(51,[0,1,0]),(301,[1,0,1])]:
            for j,i in enumerate(word):
                y=17+36*j
                a=dx+46*i
                path((a,y),(a+46,y+36))
                path((a+46,y),(a+29,y+13))
                path((a+17,y+23),(a,y+36))
                b=dx+(2 if i==0 else 0)*46
                path((b,y),(b,y+36))
        labels = [(222,71,'=')]
    elif chapter == 49:
        labels = [(96,71,'even'),(348,71,'odd'),(222,19,'odd action'),
                  (222,123,'odd action')]
        arrow(122,57,322,57)
        arrow(322,85,122,85)
    elif chapter == 55:
        labels = [(44,71,'s'),(222,27,'gs'),(400,71,'hs'),
                  (119,27,'g'),(325,27,'h g⁻¹'),(222,120,'h')]
        arrow(67,64,197,32)
        arrow(247,32,377,64)
        arrow(67,91,377,91)
    else:
        raise ValueError(f"No F25 figure for {chapter}")
    return labels, segments


def svg(text):
    figure = drawing(text)
    if figure is None:
        return ""
    labels, segments = figure
    paths = " ".join(f"M{x:g} {y:g}L{a:g} {b:g}" for x,y,a,b in segments)
    title = escape(text.replace("**",""))
    items = "".join(f'<text x="{x}" y="{y+5}">{escape(t)}</text>' for x,y,t in labels)
    return (f'<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 444 142" '
            f'width="100%" role="img"><title>{title}</title>'
            f'<rect width="444" height="142" fill="#eaf5f3"/>'
            f'<path d="{paths}" stroke="#00695f" stroke-width="1.6" fill="none"/>'
            f'<g font-family="sans-serif" font-size="14" fill="#132e41" '
            f'text-anchor="middle">{items}</g></svg>')
