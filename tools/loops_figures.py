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


# Anchor each reminder to a declaration or to a chapter opening without a listing.
# Repagination must never silently move a note onto an unrelated argument.
PAGE_NOTES = {
    # Chapter 1
    1: "A full turn ends at its starting point on the circle. Its lift can end a whole period away.",
    "turns_from_lift": "Divide the displacement of a continuous real lift by the positive period. Keep the base point fixed.",
    "turns_product": "In a group product travel along the right factor first. Reversing a loop negates its winding.",
    "three_then_back_two": "Compare affine loops at the same starting point and with the same positive period.",
    "unique_affine_representative": "The integer is unique. A loop class can contain many paths with different speeds.",
    # Chapter 2
    "radius_barrier": "The norm is continuous on the whole set. Preconnectedness suffices for the radius barrier.",
    "path_crosses_circle": "A path from inside to outside hits the boundary even if it crosses that boundary more than once.",
    "outside_paths": "Move radially to a common larger circle before changing direction. This keeps the path outside.",
    "outside_component": "A point with norm strictly greater than the radius belongs to the exterior component.",
    "exactly_two_components": "A positive radius gives two nonempty regions. The boundary itself has been removed.",
    "punctured_plane_paths": "At radius zero the deleted set is a single point. The complement is path connected.",
    # Chapter 3
    3: "Gluing groups requires a specified map from the common group into each factor.",
    "overlap_agrees": "An extension must give the same value to every image of the same common element.",
    "obstruct_gluing": "One conflicting element rules out an extension. Agreement must hold on the entire overlap.",
    "common_part_survives": "A left inverse for each structure map lets us recover the common group inside the glued group.",
    # Chapter 4
    "opposite_edges": "Pair opposite sides at equal parameter values. Reversing one side changes the identifications.",
    "corner_diagonal": "A continuous map descends precisely when it takes equal values on each pair of identified edges.",
    "first_coordinate_obstructed": "Projection onto the quotient preserves compactness and path connectedness by surjectivity.",
    "ends_determine_residue": "Two distinct numbers in the unit interval that agree modulo one must be the two endpoints.",
    "sewn_square_is_torus": "The continuous bijection goes from the compact quotient to the Hausdorff product of circles.",
    # Chapter 5
    5: "The chosen points must project to the same point of the base before comparing subgroups.",
    "agree_at_one_point": "Uniqueness propagates agreement from one point across a preconnected domain.",
    "subgroup_inclusion": "A map commuting with the projections yields subgroup inclusion when it preserves the marked point.",
    "map_of_inclusion": "To construct the lift from inclusion, the source is path connected and locally path connected.",
    "pointed_classification": "Equality of the two subgroups gives lifts in both directions. Uniqueness identifies their composites.",
    "deck_orbit_criterion": "The deck transformation must send the first marked point to the second within the same fiber.",
    # Chapter 6
    "extend_forest": "A spanning tree uses every vertex. Extending a forest requires a connected ambient graph.",
    "unique_tree_path": "In a finite tree the edge count is one less than the vertex count. Use the same vertex set throughout.",
    "choice_independent": "The chosen tree can change which edges are chords while leaving their number unchanged.",
    "no_chords_iff_tree": "With a spanning tree fixed, zero chords means that the tree already contains every edge.",
    "scaled_chords": "The scaling formula assumes both edge and vertex counts have the indicated common factor.",
    "doubled_four_vertex_count": "Doubling four vertices and five edges gives eight vertices and ten edges. A spanning tree uses seven.",
    # Chapter 7
    7: "For a homotopy of paths the two endpoints stay fixed throughout the deformation.",
    "deformation_relations": "Concatenation is associative on homotopy classes. The parametrized paths can have different speeds.",
    "path_unit_inverse": "To cancel a common final path, append its reverse and use the homotopies for units and inverses.",
    "simultaneous_deformation": "A contraction moves every point continuously at once. Its individual tracks give paths.",
    "into_contractible": "A contractible source lets each map deform to a constant. Join the two constants in the target.",
    "retract_has_contraction": "For maps out of the interval, path connectedness of the target lets the endpoint values move.",
    # Chapter 8
    "paths_in_simple_space": "Simple connectedness identifies classes of paths with the same pair of endpoints.",
    "plane_maps": "The crossed axes share a star center even though some segments between their points leave the set.",
    "star_simple": "Changing the base point uses a chosen connecting path. Another choice can give a different map.",
    "induced_identity": "The base point for the second induced map is the image of the first base point.",
    "retract_induced_injective": "On fundamental groups the section is injective and the retraction is surjective.",
    "graph_and_projection": "Projecting the graph of a continuous function to its first coordinate recovers the input.",
    # Chapter 9
    "covering_is_open_and_continuous": "The covering convention allows empty fibers. Openness and continuity alone do not imply surjectivity.",
    "covering_fiber_discrete": "Restrict the total space to the full preimage. Surjectivity of the original map passes to this restriction.",
    "power_cover": "For the power covering the natural exponent is nonzero. A chosen initial value specifies the lift.",
    "half_turn_lift": "The lift of one turn under squaring that starts at 1 ends at −1. It does not close.",
    "unique_homotopy_lift": "A lift of a homotopy requires a continuous lift of the whole initial map.",
    "concatenate_lifts": "Concatenating lifts requires matching endpoints upstairs as well as matching projections.",
    "covering_endpoint_bijection": "Reverse transport inverts forward transport. Both paths in the return test share their endpoints.",
    # Chapter 10
    10: "A loop at the base point permutes the fiber by taking each starting point to its lifted endpoint.",
    "covering_endpoint_surjective": "Endpoint transport reaches every target in a path connected total space. The target fiber can be empty.",
    "monodromy_fixed_iff_induced_range": "A loop class fixes the chosen point precisely when it belongs to the induced subgroup at that point.",
    "induced_range_le_of_lift": "A pointed lift sends loops to loops upstairs. This gives the necessary subgroup inclusion.",
    "lifting_criterion": "The converse lifting test uses a path connected and locally path connected domain.",
    "simple_base_homeomorphism": "Over a simply connected base a path connected total space gives a single sheet.",
    "covering_with_section": "A continuous square root on the whole circle would give a section of the squaring map.",
    "universal_pair": "Evaluating a deck transformation requires one marked point. Injectivity follows from lift uniqueness.",
    "universal_deck_evaluation_surjective": "For a simply connected, locally path connected total space every point of the fiber is attained.",
    # Chapter 11
    11: "Track the base point when comparing the fundamental groups of the circle, the disk and the torus.",
    "circle_not_retract_of_simply_connected": "A retraction would inject the nontrivial circle group into the trivial group of the ambient space.",
    "disk_no_retraction": "The disk includes its boundary. A retraction to the circle would fix every boundary point.",
    "torus_winding_classification": "Two integer windings classify based loop classes in the product of two circles.",
    "torus_three_turns": "A homeomorphism transports loops and their base point. Its inverse transports them back.",
    "sewn_square_fundamental_group": "The group calculation now applies to the sewn square at every chosen point of the quotient.",
    # Chapter 12
    12: "A subgroup of a free group can be free even when its index is infinite.",
    "subgroup_of_free_is_free": "The freeness theorem does not require a finite set of generators for the ambient group.",
    "subgroup_has_free_basis": "A finite generating set and finite index give finitely many Schreier generators.",
    "finite_index_subgroup_rank_bound": "Index three and two generators give an upper bound of six. A smaller set might suffice.",
    "erase_first_letter": "Erasing the first generator leaves the second generator and distinguishes all its integer powers.",
    "first_generator_has_infinite_index": "Distinct powers of the second generator give distinct cosets of the subgroup generated by the first.",
}


def scope_notes(starts, results, constructions, text_pages):
    by_anchor = {**starts, **results, **constructions}
    notes = {by_anchor[key]: text for key, text in PAGE_NOTES.items()}
    if set(notes) != text_pages or len(notes) != len(PAGE_NOTES):
        raise ValueError("Check Loops page notes after repagination")
    return notes
