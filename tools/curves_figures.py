"""Additional illustrations for the geometry course. Coordinates are shared across editions."""
from math import sin, cos, pi, sinh

# The diagram for chapter 9 remains the original parameter cell.
PLATES = {
    3: ("A turn through a right angle",
        "In a principal frame with curvatures −1 and 2, the two perpendicular readings exchange places after a quarter turn. Their sum stays at one."),
    5: ("Comparing three Jacobi fields",
        "With initial value zero and initial slope one, the fields sin s, s and sinh s start together. Only the circular model returns to zero at π."),
    6: ("One arch of the cycloid",
        "The marked point starts and ends at rest. Halfway through the turn it is twice the radius above the ground. The wheel is shown at that instant."),
    11: ("Two sections of a saddle",
         "The traces of z = x² − y² in the two vertical coordinate planes share a horizontal tangent. Their second derivatives at the origin have opposite signs."),
    13: ("The tangent plane at the waist",
         "Looking down the vertical axis, the waist is a unit circle. The tangent plane at (1,0,0) appears as the line x = 1. Every height is allowed."),
    15: ("The sign of a turn",
         "Reverse the motion and the tangent reverses. A normal chosen by a positive quarter turn reverses with it, while the acceleration still points inward."),
    16: ("A forbidden pair of polar caps",
         "For momentum one half at unit speed, a point is admissible only if its distance from the axis is at least one half. The boundary parallels have colatitudes π/6 and 5π/6."),
    17: ("Where the curvature cancels",
         "The two shaded regions show the weighted integrand cos u, split at its zeros. The two outer pieces together have the same area as the central piece."),
}


def plate(n, line, dot, label, arc, ink, sea, rust, grid):
    def curve(f, a, b, color, size=2):
        line([f(a + (b-a)*j/100) for j in range(101)], color, size)

    def arrow(x, y, dx, dy, col):
        line([(x,y),(x+dx,y+dy)], col, 2)
        a,b = dx/(dx*dx+dy*dy)**.5, dy/(dx*dx+dy*dy)**.5
        line([(x+dx-7*a+4*b,y+dy-7*b-4*a), (x+dx,y+dy),
              (x+dx-7*a-4*b,y+dy-7*b+4*a)],col,1.8)

    if n == 3:
        line([(54,15),(54,121),(362,121)],grid)
        for t in [-1,0,1,2]:
            y=86-30*t
            line([(54,y),(365,y)],grid,.7)
            label(30,y+4,str(t))
        for sign,col in [(1,sea),(-1,rust)]:
            curve(lambda t:(54+300*t,71+45*sign*cos(pi*t)),0,1,col,2.4)
        dot(204,71,ink)
        label(49,138,"0")
        label(196,138,"π/4")
        label(347,138,"π/2")
        label(370,30,"k(θ)",sea)
        label(370,120,"k(θ + π/2)",rust)
    elif n == 5:
        line([(40,10),(40,120),(400,120)],grid)
        for t in (1,2,3):
            line([(40,120-30*t),(358,120-30*t)],grid,.65)
            label(20,124-30*t,str(t))
        curve(lambda s:(40+99*s,120-30*sin(s)),0,pi,sea,2.4)
        curve(lambda s:(40+99*s,120-30*s),0,pi,ink)
        curve(lambda s:(40+99*s,120-30*sinh(s)),0,1.95,rust)
        dot(40,120,ink)
        dot(40+99*pi,120,sea)
        label(35,137,"0")
        label(348,137,"π")
        label(360,28,"s")
        label(245,20,"sinh s",rust)
        label(181,83,"sin s",sea)
    elif n == 6:
        line([(28,122),(421,122)],ink,1)
        arc(225,74,48)
        line([(225,74),(225,26)],grid)
        dot(225,74,ink)
        curve(lambda t:(225+48*(t-sin(t)-pi),74+48*cos(t)),0,2*pi,rust,2.4)
        for t,lab in [(0,"0"),(pi,"π"),(2*pi,"2π")]:
            x=225+48*(t-pi)
            dot(x,74+48*cos(t),rust,3.8)
            label(x-4,139,lab)
        label(236,17,"height 2",rust)
        label(296,76,"radius 1",sea)
    elif n == 11:
        for x,s,c,lab in [(115,-1,sea,"y = 0"),(333,1,rust,"x = 0")]:
            line([(x-92,72),(x+92,72)],ink,1)
            line([(x,13),(x,131)],grid,1)
            curve(lambda t:(x+75*t,72+s*52*t*t),-1,1,c,2.4)
            dot(x,72,c,3.5)
            label(x-12,112 if s<0 else 35,lab,c)
            label(x+79,63,"x" if s<0 else "y")
    elif n == 13:
        arc(174,73,53)
        line([(99,73),(300,73)],grid)
        line([(174,10),(174,137)],grid)
        line([(227,8),(227,138)],rust,2.3)
        arrow(174,73,53,0,ink)
        dot(227,73,rust)
        label(236,22,"x = 1",rust)
        label(236,64,"(1,0)")
        label(35,38,"waist",sea)
        label(155,88,"O")
        label(306,76,"x")
        label(160,13,"y")
    elif n == 15:
        for x,d in [(106,-1),(320,1)]:
            arc(x,70,44)
            arrow(x+44,70,0,42*d,sea)
            arrow(x+44,70,42*d,0,rust)
            dot(x+44,70,ink)
            label(x+54,73+39*d,"T",sea)
            label(x+(6 if d<0 else 80),60,"N",rust)
            label(x-18,136,"κ = 1" if d<0 else "κ = −1")
    elif n == 16:
        arc(192,73,63)
        for s in [1,-1]:
            pts=[(192+63*sin(t*pi/180),73+s*63*cos(t*pi/180)) for t in range(-30,31)]
            line(pts+[pts[0]],rust,1.3,"#f8dbc9")
            y=73+s*63*cos(pi/6)
            line([(224,y),(289,y)],grid,1)
            label(298,y+4,"π/6" if s<0 else "5π/6",rust)
        line([(192,6),(192,140)],ink,.9)
        line([(129,73),(255,73)],grid,1)
        line([(192,73),(223.5,73-63*cos(pi/6))],sea,1.7)
        label(270,78,"equator",sea)
        label(25,77,"meridian",sea)
    elif n == 17:
        for a,b,col,fill in [(0,.25,sea,"#c9e8e3"),(.25,.75,rust,"#f8dbc9"),(.75,1,sea,"#c9e8e3")]:
            pts=[(49+348*t,72-46*cos(2*pi*t)) for t in [a+(b-a)*j/80 for j in range(81)]]
            line([(pts[0][0],72)]+pts+[(pts[-1][0],72)],col,1.5,fill)
        line([(30,72),(417,72)],ink,1)
        for i,s in enumerate(("0","π/2","π","3π/2","2π")):
            label(45+87*i-2*len(s),137,s)
        label(68,59,"+",sea)
        label(372,59,"+",sea)
        label(220,98,"−",rust)
        label(193,22,"K r = cos u")
    else:
        raise ValueError(n)


ROUTES = [
    ("From speed to shape", "Follow a particle from the speed measurement to the classification of constant turning.", (1, 6, 14, 15)),
    ("Finding the tangent plane", "Build the normal, test a defining equation and recover tangent velocities from a regular level.", (2, 7, 8, 13)),
    ("Distances on a surface", "Work from tangent columns to the metric of a sphere or quadric and then to moving coordinates.", (2, 9, 10, 12)),
    ("Curvature and geodesics", "Compare local bending, separation, the polar equations and signed curvature integrals.", (3, 4, 5, 11, 12, 16, 17)),
]

# Key restrictions are visible on every chapter page, even in a printed extract.
LIMITS = [
    "Differentiable fields on the real line",
    "Tangent columns at one point",
    "Angular formulas in a principal frame",
    "Projection via specified pairings",
    "Scalar separation model",
    "Signed lengths and coordinate speeds",
    "Intersection requires a common point",
    "Graph charts and level tests",
    "Parametric area counts multiplicity",
    "Local formulas for four profiles",
    "Curvatures require a regular metric",
    "Nonsingular coordinate systems",
    "Regular level near the base point",
    "Inverse clock on attained distances",
    "Unit tangent in an oriented plane",
    "Positive metric for the turning test",
    "Signed integrals in two metrics",
]
