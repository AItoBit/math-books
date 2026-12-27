"""Cartesian diagrams shared by the Linear Algebra PDF, Verso and EPUB."""
from math import cos, sin, pi
import linear_apps
import linear_methods
from figures import Plate, CAPTIONS, LIGHT, TEAL, INK, RUST

# Each drawing uses equal scales on both axes. Coordinates are mathematical,
# including the endpoint labels and the unit square of the shear.
D = {
    2: ("For v = (1,−2), −v = (−1,2) and 2v = (2,−4) lie on opposite rays.",
        [[(0,0), (1,-2)], [(0,0), (-1,2)], [(0,0), (2,-4)]], [(1,-2), (-1,2), (2,-4)]),
    3: ("Translating the segment by (1,1) carries its midpoint from (2,1) to (3,2).",
        [[(0,2),(4,0)], [(1,3),(5,1)], [(2,1),(3,2)]], [(0,2),(4,0),(2,1),(3,2),(1,3),(5,1)]),
    4: ("The lines x+y=3 and 2x+3y=7 meet at (2,1). Row replacement gives the horizontal line y=1 through the same point.",
        [[(-1,4),(5,-2)], [(-1,3),(5,-1)], [(-1,1),(5,1)]], [(2,1)]),
    5: ("On x+2y=5 each unit increase in y moves x two units to the left.",
        [[(-1,3),(7,-1)]], [(1,2),(3,1),(5,0)]),
    11: ("Only the line y=x contains the origin. Translating up by one loses closure under scalar multiplication by zero.",
         [[(-2,-2),(3,3)],[(-2,-1),(3,4)]], [(0,0),(0,1)]),
    12: ("The points (1,1) and (2,2) generate the same line through zero.",
         [[(-2,-2),(3,3)],[(0,0),(1,1)]],[(1,1),(2,2)]),
    14: ("In the ordered basis (1,1), (1,−1), two steps in the first direction and one in the second give (3,1).",
         [[(0,0),(2,2)],[(2,2),(3,1)],[(0,0),(3,1)]],[(2,2),(3,1)]),
    16: ("The lines x+y=3 and x+y=0 are parallel. The points (1,2) and (3,0) differ by the kernel vector (2,−2).",
         [[(-1,4),(4,-1)],[(-3,3),(3,-3)]], [(1,2),(3,0),(2,-2)]),
    21: ("The sides (3,1) and (1,2) enclose five unit squares of area.",
         [[(0,0),(3,1),(4,3),(1,2),(0,0)]],[(3,1),(1,2),(4,3)]),
    25: ("Coordinate exchange fixes y=x pointwise and reverses the perpendicular line.",
         [[(-2,-2),(3,3)],[(-2,2),(2,-2)],[(1,3),(3,1)]], [(1,3),(3,1)]),
    32: ("The perpendicular displacements (3,0) and (0,4) add to a vector of length five.",
         [[(0,0),(3,0),(3,4)],[(0,0),(3,4)]],[(3,0),(3,4)]),
    33: ("The normal from (4,0) to y=x lands at (2,2). The residual is (2,−2).",
         [[(-1,-1),(4,4)],[(4,0),(2,2)],[(0,0),(4,0)]],[(4,0),(2,2)]),
    34: ("Removing the horizontal component from (3,4) leaves a vertical vector of length four.",
         [[(0,0),(3,4)],[(0,0),(3,0)],[(3,0),(3,4)]],[(3,0),(3,4)]),
    39: ("The image of the unit circle under diag(5,−2) has semiaxes five and two. The second axis reverses direction.",
         [[(a*cos(k*pi/60),b*sin(k*pi/60)) for k in range(121)] for a,b in [(1,1),(5,-2)]],[(5,0),(0,-2)]),
    40: ("The shortest vector on x+y=6 is (3,3). Its direction is perpendicular to the line.",
         [[(0,6),(6,0)],[(0,0),(3,3)]], [(3,3),(6,0),(0,6)]),
    45: ("The shear with t=2 sends the top of the unit square two units to the right. The base and height are unchanged.",
         [[(0,0),(1,0),(1,1),(0,1),(0,0)],[(0,0),(1,0),(3,1),(2,1),(0,0)]],[(0,1),(2,1),(3,1)]),
    63: ("I−2P for horizontal projection P reflects across the vertical axis. The midpoint lies on that axis.",
         [[(0,0),(3,4)],[ (0,0),(-3,4)], [(-3,4),(3,4)]],[(3,4),(-3,4),(0,4)]),
}


for collection in (linear_methods, linear_apps):
    for n, label in collection.CAP.items():
        D[n] = (label, [], [])


def draw(canvas, chapter, destination):
    caption, paths, dots = D[chapter]
    CAPTIONS[chapter] = caption
    plate = Plate(canvas, chapter)
    if not paths:
        collection = linear_methods if chapter in linear_methods.CAP else linear_apps
        collection.paint(plate, chapter)
        if destination:
            destination.write_text("\n".join(plate.svg+["</svg>"])+"\n", encoding="utf-8")
        return
    xs, ys = zip(*([p for path in paths for p in path]+[(0,0)]))
    x0,x1,y0,y1 = min(xs),max(xs),min(ys),max(ys)
    s = min(360/max(1,x1-x0), 148/max(1,y1-y0))
    def point(x,y):
        return 236+(x-(x0+x1)/2)*s, 102+(y-(y0+y1)/2)*s
    cx,cy = point(0,0)
    for k in range(-20,21):
        x,y = point(k,k)
        if 28<x<444:
            plate.line((x,15),(x,195),LIGHT,.5)
        if 16<y<194:
            plate.line((26,y),(446,y),LIGHT,.5)
    plate.line((26,cy),(446,cy),INK,.9)
    plate.line((cx,15),(cx,195),INK,.9)
    plate.label((457,cy-4),"x")
    plate.label((cx,198),"y")
    for path,color in zip(paths,[TEAL,RUST,"#33649D"]):
        for a,b in zip(path,path[1:]):
            plate.line(point(*a),point(*b),color,2.4)
    if chapter == 4:
        plate.label((73,point(0,1)[1]+6), "y = 1", "#33649D", 12)
    for i,(a,b) in enumerate(dots):
        x,y = point(a,b)
        plate.dot((x,y),INK,3)
        dx = 25 if a>=0 else -25
        if chapter in (11,12,14,34,32,2): dx=29
        plate.label((x+dx,y+(6 if i%2==0 else -12)),f"({a}, {b})",INK,12)
    if destination:
        destination.write_text("\n".join(plate.svg+["</svg>"])+"\n",encoding="utf-8")
