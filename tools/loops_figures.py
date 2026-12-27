"""One diagram per chapter, in the coordinates used by the Year 3 renderer."""
from math import cos, sin, pi

# The opening lift and the torus drawing live in third_year_figures.
PANELS = {
    2: ("A forbidden radius", "The radial segment goes from the open disk to the exterior. At the marked crossing the norm is exactly r. Every continuous path between the two regions must meet the circle."),
    3: ("Two routes from H to K", "Follow a common element through either group. Unless the two values in K agree, no homomorphism on the glued group can give both maps."),
    4: ("Which points get sewn together?", "Match arrows of the same colour and direction. The two dots on each pair of edges represent one point after sewing. The four corners form a single class."),
    5: ("A pointed comparison", "The map F sends a to b. The two routes from E to X must agree at every point. The marked points specify which subgroups of the same fundamental group to compare."),
    6: ("A tree inside a graph", "The four solid edges reach all five vertices. The two dashed edges are chords. Adding either chord to the tree closes the unique tree path between its endpoints."),
    7: ("A homotopy with fixed endpoints", "Each trace joins x to y. The intermediate trace is halfway between the other two in the plane. The endpoints stay fixed during the entire deformation."),
    8: ("A journey to a new base point", "Start at y. Follow p backwards to x, travel around the loop there and return along p. This gives a loop at y."),
    9: ("One interval, two local sheets", "Each open strip maps homeomorphically to the same neighborhood U. Choosing a point above the start of a path determines which sheet to follow while the path stays in U."),
    10: ("A loop that switches sheets", "For z mapped to its square, lift a positive turn from 1. Its lift runs only halfway round, ending at −1. A second turn brings the lift home."),
    12: ("Erasing a generator", "After sending a to zero and b to one in the additive integers, the height records the signed exponent of b. Each horizontal step is invisible in the quotient."),
}


def draw(n, line, dot, label, ink, sea, rust, grid):
    def arrow(a, b, color=ink):
        x, y = b
        dx, dy = x-a[0], y-a[1]
        d = (dx*dx + dy*dy)**.5
        u, v = dx/d, dy/d
        line([a, b], color, 1.55)
        line([(x-7*u+3*v,y-7*v-3*u), b, (x-7*u-3*v,y-7*v+3*u)], color, 1.55)

    def ring(x, y, r, color, start=0, stop=2*pi):
        line([(x+r*cos(start+(stop-start)*i/88), y-r*sin(start+(stop-start)*i/88))
              for i in range(89)], color, 2)

    if n == 2:
        ring(147, 73, 56, sea)
        line([(147,73),(375,73)], ink)
        for x,t in [(147,"0"), (203,"r"), (375,"z")]:
            dot(x,73,rust if x==203 else ink)
            label(x-16 if x==203 else x-3,93,t)
        label(125,52,"Interior",sea)
        label(300,52,"Exterior",sea)
        label(221,117,"Boundary crossing",rust)
        arrow((220,108),(205,80),rust)
    elif n == 3:
        for x,y,t in [(57,77,"H"),(219,25,"G(i)"),(219,131,"G(j)"),(384,77,"K")]:
            label(x,y,t)
        for y,c in [(21,sea),(125,rust)]:
            arrow((77,73),(207,y),c)
            arrow((247,y),(374,73),c)
        label(111,42,"φ(i)",sea)
        label(111,113,"φ(j)",rust)
        label(313,42,"f(i)",sea)
        label(313,113,"f(j)",rust)
    elif n == 4:
        line([(165,17),(277,17),(277,129),(165,129),(165,17)],grid)
        for y in (17,129):
            arrow((165,y),(277,y),sea)
            dot(201,y,sea)
        for x in (165,277):
            arrow((x,129),(x,17),rust)
            dot(x,83,rust)
        label(117,87,"(0,t)",rust)
        label(291,87,"(1,t)",rust)
        label(183,38,"(s,1)",sea)
        label(183,116,"(s,0)",sea)
        label(306,30,"One corner class")
    elif n == 5:
        label(67,30,"(E,a)")
        label(346,30,"(D,b)")
        label(211,128,"(X,x)")
        arrow((107,26),(333,26),sea)
        arrow((89,40),(202,115))
        arrow((355,40),(246,115))
        label(208,17,"F",sea)
        label(116,88,"P")
        label(321,88,"Q")
        label(188,67,"Q ∘ F = P",rust)
    elif n == 6:
        pts=[(82,104),(130,28),(224,104),(313,28),(366,104)]
        line(pts,sea,2.4)
        for i,j in [(0,2),(1,3)]:
            a,b=pts[i][0],pts[j][0]
            y=pts[i][1]
            for k in range(15):
                line([(a+k*(b-a)/15,y),(a+(k+.6)*(b-a)/15,y)],rust,1.8)
        for i,(x,y) in enumerate(pts):
            dot(x,y,ink)
            label(x-3,y+19 if y>50 else y-9,chr(65+i))
    elif n == 7:
        for k,c,t in [(1,sea,"s = 0"),(0,ink,"s = 1/2"),(-1,rust,"s = 1")]:
            line([(60+290*i/90,73-52*k*sin(pi*i/90)) for i in range(91)],c,1.9)
            label(362,77-52*k,t,c)
        for x,t in [(60,"x"),(350,"y")]:
            dot(x,73,ink)
            label(x-3,95,t)
    elif n == 8:
        ring(109,73,48,sea)
        arrow((114,25),(104,25),sea)
        line([(157,73),(362,73)],ink)
        arrow((303,60),(227,60),rust)
        arrow((227,86),(303,86),sea)
        label(212,48,"1. Reverse p",rust)
        label(77,77,"2. Loop",sea)
        label(212,105,"3. Follow p",sea)
        for x,t in [(157,"x"),(362,"y")]:
            dot(x,73,ink)
            label(x+7 if x==157 else x-3,94,t)
    elif n == 9:
        for y,t,c in [(20,"Sheet A",sea),(60,"Sheet B",rust),(122,"U",ink)]:
            line([(121,y),(323,y)],c,2)
            for x in [121,323]:
                dot(x,y,c,3,"#ffffff")
            label(31,y+4,t,c)
        for x,y,c in [(180,20,sea),(268,60,rust)]:
            dot(x,y,c)
            arrow((x,y+6),(x,116),c)
            dot(x,122,c)
        label(342,125,"Base")
        label(342,24,"Cover")
    elif n == 10:
        ring(106,70,43,ink)
        ring(337,70,43,grid)
        ring(337,70,43,sea,0,pi)
        arrow((111,27),(101,27),ink)
        arrow((342,27),(332,27),sea)
        for x,t in [(149,"1"),(380,"1"),(294,"−1")]:
            dot(x,70,rust)
            label(x+8 if x!=294 else x-23,74,t)
        arrow((200,70),(248,70))
        label(208,58,"Lift")
        label(79,137,"Base loop")
        label(303,137,"Lifted path",sea)
    elif n == 12:
        for i in range(3):
            y=111-40*i
            line([(60,y),(391,y)],grid,.9)
            label(42,y+4,str(i))
        for i,(a,b,t) in enumerate([(0,0,"a"),(0,1,"b"),(1,1,"a"),(1,2,"b"),(2,1,"b⁻¹")]):
            x=60+66*i
            c=sea if a==b else rust
            arrow((x,111-40*a),(x+66,111-40*b),c)
            label(x+24,100-20*(a+b),t,c)
        label(160,137,"Letters read from left to right")
    else:
        raise ValueError(n)


# Each print folio links to the full chapter note directly below this reminder.
LIMITS = [
    "Winding uses based loops and a positive period. The lift takes values in the real line.",
    "The boundary is a round level set. At radius zero the interior disappears.",
    "The overlap data consist of group homomorphisms. Extension requires agreement.",
    "The two pairs of opposite edges are glued in matching coordinate directions.",
    "Pointed comparisons keep both the projection and the chosen point fixed.",
    "The edge counts use finite simple graphs and spanning trees.",
    "For paths keep endpoints fixed. For maps check whether a base point is prescribed.",
    "Transport depends on the chosen connecting path. Retractions use one inverse identity.",
    "Path lifting starts at a chosen point in the initial fiber. Check surjectivity separately.",
    "The lifting test uses the specified base points. Existence also requires hypotheses on the domain.",
    "Both models describe the torus. Integer pairs classify based loops up to homotopy.",
    "Freeness allows infinite index. The numerical generator bound assumes finite index.",
]
