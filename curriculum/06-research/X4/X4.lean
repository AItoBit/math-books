import Std

set_option doc.verso true
set_option doc.verso.suggestions false
set_option warningAsError true

/-!
# Geometric Langlands

From Hecke modifications to multiplicity one

AItoBit Mathematics Series · Research · X4 · Working edition

# Preface

The first calculation in this book concerns one coefficient of a Laurent series. The last concerns several legs of a correspondence moving on a curve. In between, a single question keeps returning. If we change a bundle at a point and watch what happens to a sheaf on the moduli of bundles, how much can we reconstruct from its response?

There is a good reason to begin with poles. A line bundle allows just one upper modification of length one at a specified point. For a rank-two bundle the choices already make a projective line. Two successive changes may leave a whole projective line of ways to get to the same answer. The cohomology of these choices is the first place where the tensor product of representations becomes visible. It also provides a concrete reason to keep the arrows, the stabilizers and the higher cohomology as long as possible.

The destination is the categorical unramified theorem for a smooth projective connected curve in characteristic zero. Its proof is a collaboration documented in a series of five papers. We give an account of the proof with named inputs, alongside arguments that can be worked out from the definitions. In particular, Chapters 22–24 explain why an equivalence of categories can turn on a count of independent constant sections. A reader who knows the theorem but has never seen that count may want to start there and work backwards.

This is an English working edition in the AItoBit Mathematics Series. The research catalogue places it after X2, Derived Algebraic Geometry, X3, The Langlands Program, and A12, Geometric Representation Theory. The text is an original exposition of established mathematics. The cited sources retain their respective rights. This volume accompanies the math-books repository under its GNU General Public License, version 3. The subject index uses print pages in the PDF and chapter references in reflowable editions.

## What to bring

We assume the language of schemes, coherent sheaves, line bundles, extensions, elementary algebraic groups and the cohomology of a smooth proper curve. Riemann–Roch, Serre duality, smooth descent and the basic six operations on sheaves are background theorems. Readers approaching from representation theory can begin with the lattice calculations before returning to the moduli problem.

From X2 we use complexes with quasi-isomorphisms inverted, derived pullback and tensor product, homotopy fibers, adjunction and compact generation. In particular, replacing a fiber product by the set of pairs of points discards both identifications and possible higher intersections. Chapters 13–16 introduce the specific derived geometry of the spectral side. They take the general theory of singular support as an input.

From X3 we use the idea of an unramified parameter and the role of simultaneous Hecke eigenvalues. Chapters 3–4 give the finite-field dictionary used in the book. A familiarity with ideles helps but no adelic classification theorem is required for the calculations. A12 supplies equivariance, intersection cohomology and the difference between convolution of correspondences and composition of functions. Chapters 7–12 reconstruct the local geometry in examples.

## Three diagnostic problems

*A missing automorphism.* At an algebraically closed point, what is the fiber of the stack of degree-zero line bundles over its coarse Picard variety? Fix a representative $`L`. Every object in that fiber is isomorphic to $`L` and its automorphisms are the nonzero constants. The fiber is equivalent to $`B\mathbb G_m`. If the answer looked like a point, work through Chapters 1–3 before using spectral stabilizers.

*A missing degree.* What is $`k\otimes^L_{k[t]} k` for two copies of the origin? Resolve one copy by multiplication by $`t` between two free modules in degrees $`-1,0`. Tensoring with the second copy kills the differential. There is a copy of $`k` in each of the two degrees. Chapter 15 asks what repeated operations on such classes can measure.

*A missing sign.* A one-dimensional smooth complex variety carries its shifted constant perverse sheaf. What happens when two copies of the shifted constant complex are exchanged? Each generator is odd, so the Koszul sign is negative. Chapter 11 explains the modification needed before reading an ordinary representation from the fiber functor.

## How to read the proofs

A displayed isomorphism between functors is expected to be natural. In the derived chapters the relevant categories carry their stable enhancements, and functorial comparisons include coherent data. A calculation on cohomology groups is labeled accordingly. It need not determine an isomorphism of complexes in families. In particular a pointwise agreement of dimensions will never serve here as a construction of a global kernel.

For each exercise first write down the category, the base and the variance of the maps. Try the smallest rank or the split extension before reading the hint. Work out the solution on paper, then compare with the printed one. Some chapters collect solutions at the end and others place them near the problem. Each exercise and solution shares a chapter and local number. A theorem number and an exercise number belong to separate sequences.

The proof laboratory at the end prints the Lean source for selected calculations. Its statements specify the universe in which the check is made. For example, integer pairs model the pole orders of a split lattice. A proof about those pairs begins after the geometric classification of relative positions. Similarly the ordinary categorical identities do not build a category of differential modules. The proof index supplied with the source lists exactly which declarations were checked.

# Routes through the book

*First seminar.* In twelve meetings pair Chapters 1 and 2, 3 and 4, 5 and 6, then take Chapters 7, 8, 10, 11 and 12 separately. Use the remaining four meetings for Chapters 13–14, 15–16, 17–18 and the dimension count in Chapter 23. Assign Chapter 9 before the Satake meeting. Each group should explain one calculation twice, first geometrically and then as a statement about maps.

*For a reader of the proof papers.* Begin at Theorem 18.1. Read Chapters 19–24 with the five papers open at the sections named there. At each comparison write down the source of the functor and its target. Trace the map from the structure sheaf to the multiplicity algebra through localization. Use the example of the punctured plane to audit the two degrees of local cohomology that the proof needs.

*For a reader of integrable systems.* Chapters 1, 2 and 6 prepare Chapters 25–28. The latter quartet runs from the characteristic polynomial to a singular fiber. It uses the geometry of coherent sheaves on a curve and can be read independently of the proof of the unramified theorem. Compare a horizontal endomorphism on the spectral side with a Higgs field on the automorphic side only after identifying their different base stacks.

*For a reader of arithmetic.* Read Chapters 3–5, 7–12 and 33–36. Keep a list of the passages requiring a finite field, an embedding in the complex numbers, an étale coefficient field or a choice of Frobenius. The final chapters compare precise formulations with different coefficients. Their order is intentional.

*For a second course.* Take one meeting for each of Chapters 19–36. Begin each block of four case studies by asking whether the base curve, the coefficient theory, the group or the allowed singularities have changed. Chapters 29–32 in particular require the geometry of the affine flag rather than the spherical Grassmannian alone.

## Conventions and symbols

*The curve.* The symbol $`X` denotes a smooth projective connected curve unless a chapter explicitly passes to a punctured open. Its genus is $`g`, its canonical bundle $`\omega_X` or $`\omega`. A chosen square root is written $`\kappa`. The symbol $`x` denotes a point. A parameter $`t` at a smooth rational point identifies its completed local ring with $`k[[t]]` and its fraction field with $`k((t))`.

*The group.* We write $`G` for the automorphic group and $`\check G` for its Langlands dual. In the spectral chapters $`H` often abbreviates $`\check G`. The letter $`T` can denote a maximal torus or, locally in Chapter 24, a central torsor. A Borel $`B` has unipotent radical $`N`. A parabolic $`P` has Levi quotient $`M`. When $`P` denotes the vacuum object, the ambient category makes the change explicit.

*Stacks.* A symbol such as $`\operatorname{Bun}_G` denotes the stack of principal bundles. A point includes its group of symmetries. The spectral stack $`\operatorname{LS}_{\check G}` in the main theorem is derived and de Rham. A local symbol such as $`Y` may instead denote a spectral curve in the Hitchin chapters. Subscripts on a support category constrain singular directions unless ordinary support is expressly indicated.

*Directions and shifts.* For complexes we use $`H^i(K[n])=H^{i+n}(K)`. The cohomological shift $`[1]` moves degree zero to degree minus one. At a positive elementary modification the initial bundle sits inside the enlarged bundle. A pullback of functions from the new bundle to the old one acts by evaluating at the new bundle. Conventions for integral transforms, shifts and Tate twists are specified in their own settings.

*References.* Bracketed keys lead to the source guide. Keys beginning with A cover curves and Hitchin geometry, B the local representation theory, C the spectral and arithmetic chapters, and D the five proof papers in their authors’ hosted versions. Separate keys for different versions of a paper retain the section numbering used by the respective chapters.

# 1. The cost of a pole

Pick a point $`x` of a curve and allow a function one extra pole there. Locally the change is worth one coefficient. Globally it may be worth nothing at all. On a compact Riemann surface of positive genus, for instance, a meromorphic function with exactly one simple pole would give a degree one map to the sphere, hence an isomorphism. Only constants survive. What became of the missing coefficient?

The answer will take us through the first example of a Hecke operation. It changes a sheaf everywhere that the sheaf is being studied in families, even when it leaves the vector space of global sections unchanged. We will calculate this operation first, then ask how many different points and poles give the same output. The latter question controls descent in Chapter 5.

## Keeping the rational trivialization

Let $`X` be a smooth projective connected curve over an algebraically closed field $`k`. It is integral, since distinct irreducible components of a regular curve cannot meet. Write $`K=k(X)` for its field of rational functions. Each closed point $`x` supplies a discrete valuation ring $`\mathcal O_{X,x}` with fraction field $`K`. A generator $`t` of its maximal ideal is a local parameter. Every $`f\in K^\times` is uniquely $`t^n u` for a unit $`u` once $`t` is fixed. The order $`v_x(f)=n` survives every change of parameter.

*Definition 1.1.* A divisor $`D` is a finite formal integer sum $`\sum_x n_x x`. Its degree is $`\sum_x n_x`. It is effective if every coefficient is nonnegative. Its associated sheaf is the subsheaf of the constant sheaf of rational functions given on each nonempty open $`U` by

$$`\mathcal O_X(D)(U)=\{0\}\cup \{f\in K^\times : v_x(f)\ge -n_x \text{ for }x\in U\}.`

At a point of coefficient $`n` the stalk is $`t^{-n}\mathcal O_{X,x}`. Shrink around that point to avoid all other terms of $`D` and all other zeros and poles of $`t`. The same generator then works on an open set, proving local freeness of rank one. Thus a positive coefficient permits a pole. The section $`1` of the rational fiber, expressed in this local frame, has coefficient $`t^n`. Its divisor as a rational section of the new bundle is $`D`.

For an abstract line bundle $`L`, any nonzero vector $`s` in its generic fiber supplies a rational frame. Writing $`s=f_i e_i` in regular local frames $`e_i` defines a divisor by $`v_x(f_i)`, independent of the local frames since they differ by units. The divisor has finite support because $`s` is a regular generator on a nonempty open and a proper closed subset of a noetherian irreducible curve is finite.

*Proposition 1.2.* The map $`D\mapsto\mathcal O_X(D)` induces an isomorphism

$$`\operatorname{Div}(X)/\operatorname{Prin}(X) \simeq \operatorname{Pic}(X),`

where $`\operatorname{Prin}(X)` consists of the divisors of nonzero rational functions and the right side denotes isomorphism classes of line bundles under tensor product.

*Proof.* Multiplication identifies the tensor product for $`D,E` with the sheaf for $`D+E`, as is seen on powers of a parameter. Given $`(L,s)` as above, the map $`f\mapsto fs` identifies $`\mathcal O_X(\operatorname{div}s)` with $`L` on every stalk. This proves surjectivity. If $`\mathcal O_X(D)` is trivial, transport its rational section $`1` to the trivial bundle. Its image is a rational function with divisor $`D`. Conversely a rational function with divisor $`D` is a rational frame of the trivial bundle, so the previous construction trivializes $`\mathcal O_X(D)`. This identifies the kernel.

Observe what has been discarded. Replacing $`s` by $`fs` changes its divisor by $`\operatorname{div} f`. Even if this change is zero, $`f` need only be an invertible constant. A divisor specifies a bundle with rational section up to an isomorphism respecting that section. A divisor class forgets the rational section and also loses the automorphisms of the bundle. The second loss will matter when we count.

## Finding the missing coefficient

Write $`L(x)=L\otimes\mathcal O_X(x)`. The inclusion of rational functions regular at $`x` into those allowed one simple pole there gives an exact sequence

$$`0\longrightarrow L\longrightarrow L(x) \longrightarrow i_{x*}(L|_x\otimes T_xX) \longrightarrow 0,`

with $`i_x` the inclusion of the point. To see the tangent line, multiply a principal part by an element of the maximal ideal and reduce modulo that ideal. This pairs $`t^{-1}\mathcal O_{X,x}/\mathcal O_{X,x}` perfectly with $`\mathfrak m_x/\mathfrak m_x^2`. Identifying the quotient with $`k` before making a coordinate choice would suppress the transformation law of the coefficient.

Let $`h^i` denote cohomology dimension and $`\chi=h^0-h^1`. We use the standard facts that coherent cohomology on this proper curve is finite dimensional, vanishes in degree above one, and for a sheaf of finite support is concentrated in degree zero. In the long exact sequence the connecting map

$$`\partial_x:L|_x\otimes T_xX\longrightarrow H^1(X,L)`

measures the failure of a specified principal part to come from a global section. Its kernel has dimension zero or one. When the kernel is zero, $`h^1` drops by one. When the kernel is the whole line, $`h^0` grows by one. In either case $`\chi` grows by one.

*Proposition 1.3.* Put $`g=h^1(X,\mathcal O_X)`. The Euler characteristic of the line defined by a divisor satisfies the formula

$$`\chi(\mathcal O_X(D))=1-g+\deg D.`

In particular degree passes to divisor classes.

*Proof.* Global regular functions are constant by properness and connectedness, so the formula holds at zero. Add or subtract points, using the change of Euler characteristic in either direction. The answer depends only on the isomorphism class of the resulting line bundle because its cohomology does.

For a vector bundle $`V` define $`\deg V=\deg\det V`. A nonzero rational section spans a line in the generic fiber. Intersect that line with $`V` inside the rational bundle. Locally this is the kernel of a matrix of rational linear forms after clearing denominators, so it is coherent. Its quotient in $`V` has no torsion and is locally free since each local ring at a closed point is a discrete valuation ring. This produces an exact sequence with a line subbundle and a quotient of rank one less. Induction using multiplicativity of determinants and additivity of $`\chi` gives

$$`\chi(V)=\deg V+(1-g)\operatorname{rk} V.`

Here and below, a line subbundle has locally free quotient. The inclusion $`\mathcal O_X\hookrightarrow\mathcal O_X(x)` fails this test. Its failure is precisely the feature wanted in a modification.

## Duality as a test for principal parts

We import Serre duality on a smooth proper curve in the form of a perfect pairing of $`H^1(X,V)` with $`H^0(X,V^\vee\otimes\omega_X)`, where $`\omega_X` is the line of differentials. We also use its residue description for principal parts. See \[A-Curves\] for curve duality and Riemann–Roch. Duality for $`V=\mathcal O_X` and $`V=\omega_X` gives $`h^0(\omega_X)=g` and $`h^1(\omega_X)=1`, whence $`\deg\omega_X=2g-2`.

A nonzero regular section of a line bundle has effective divisor. Consequently a bundle of negative degree has no such section, and one of degree zero with a nonzero section is trivial. Applied to the duality formula these observations yield

$$`\begin{aligned} \deg L>2g-2&\ \Longrightarrow\ H^1(X,L)=0,\\ &\phantom{\ \Longrightarrow\ } h^0(X,L)=\deg L+1-g. \end{aligned}`

To read the boundary map concretely, let $`e` frame $`L` near $`x`. A pole $`ae/t` and a dual differential $`b(t)e^\vee dt` pair by the residue $`ab(0)`. Thus the transpose of $`\partial_x` is evaluation of dual differentials, under the residue sign convention for the connecting map. Even without fixing the sign, the vanishing test is unambiguous. A pole can be prescribed exactly when every global dual differential vanishes there. For several prescribed poles one must sum their residue pairings against each global dual differential. Vanishing separately at every pole would impose too many conditions.

*Example 1.4.* On a genus one curve, a nonzero differential has no zero because its divisor has degree zero. For $`L=\mathcal O_X`, a single simple pole is obstructed by this differential. At two distinct points there is one relation between two coefficients. A coordinate that makes the differential $`dt` to first order at each point identifies the permitted pairs with $`(a,-a)`. This explains the dimension jump from one to two for functions allowed two simple poles.

## A fiber made of all presentations

For an integer $`d\ge 0`, write $`X^{(d)}` for the symmetric power, with $`X^{(0)}` a point. Its geometric points are effective divisors of degree $`d`. We use the representability of the Picard variety $`\operatorname{Pic}^d X` and of relative effective divisors on a smooth curve \[A-Pic\]. A base point $`p\in X(k)` permits a universal line bundle on $`X\times\operatorname{Pic}^d X` normalized at $`p`. Families differing by a line pulled back from the base give the same map to this variety.

*Proposition 1.5.* The Abel map

$$`a_d:X^{(d)}\longrightarrow\operatorname{Pic}^d X, \qquad D\longmapsto\mathcal O_X(D)`

has fiber over $`L` equal to $`\mathbb P H^0(X,L)`, with the convention of lines and empty projectivization of zero. For $`d\ge\max(0,2g-1)` it is a projective bundle of relative dimension $`d-g`.

*Proof.* An isomorphism from $`\mathcal O_X(D)` to $`L` takes the section $`1` to a section with zeros $`D`. Changing the isomorphism rescales this section. Conversely a nonzero section recovers its zeros and the isomorphism in Proposition 1.2. In a family over a scheme $`S` mapping to the fixed class $`L`, the bundle with its canonical section has the form $`L\boxtimes N` with a section nonzero on each fiber. Equivalently there is a line $`N^\vee` in $`H^0(X,L)\otimes\mathcal O_S`. Conversely such sections cut relative effective divisors by the fiberwise Cartier criterion.

In the stated range $`H^1` vanishes for every class. By cohomology and base change the direct image of the normalized universal line along projection to the Picard variety is locally free of rank $`d+1-g`, and its formation commutes with base change. The same family argument identifies the Abel map with its bundle of lines.

The bound is delicate. In genus $`g\ge 2`, at $`d=2g-2` the canonical bundle has $`g` sections. Twisting it by any nontrivial degree zero line bundle reduces that number to $`g-1` by duality. A family of projective spaces with this jump cannot be a projective bundle. Later we will pull local systems down from large symmetric powers where both the geometry and the topology of these fibers are controlled.

## Problems on pole data

*Exercise 1.1.* Compute the principal parts of order at most two modulo those of order at most one, intrinsically. Does this computation choose a splitting of the filtration of all principal parts of order at most two?

*Hint.* Change $`t` to $`t+ct^2` in characteristic zero.

*Solution 1.1.* Multiplication against $`\mathfrak m_x^2/\mathfrak m_x^3` gives the perfect pairing on the top quotient, identifying it with $`(T_xX)^{\otimes 2}` for functions, or its tensor product with $`L|_x` for sections. In characteristic zero the new inverse square is $`t^{-2}-2ct^{-1}` modulo regular terms. The change fixes both graded pieces while changing every lift of the leading generator by the same lower term. A splitting natural under all parameter changes is therefore impossible in general.

*Exercise 1.2.* Determine the least uniform bound $`d_0` such that every line bundle of degree at least $`d_0` is generated by global sections. Include genus zero.

*Hint.* Evaluate at a single point, then try $`\omega_X(x)`.

*Solution 1.2.* Suppose $`L` has degree at least $`2g`. The degree of $`L(-x)` still exceeds $`2g-2` for each $`x`. Thus $`H^1(X,L(-x))` vanishes and evaluation onto $`L|_x` is surjective. On the other hand $`\omega_X(x)` has $`g` sections by Proposition 1.3 and vanishing. All come from $`\omega_X` and vanish at $`x` when viewed in the enlarged bundle. Its degree is $`2g-1`. Hence $`d_0=2g`, including the case of degree $`-1` as the failing example on the sphere.

*Exercise 1.3.* Fix $`p`. Call a positive integer $`m` a gap when there is no function with sole pole at $`p` of exact order $`m`. Show there are $`g` gaps and every gap is at most $`2g-1` when $`g>0`.

*Hint.* Count jumps from $`0` to $`2g`.

*Solution 1.3.* Starting at $`h^0(\mathcal O_X)=1`, each step contributes zero at a gap and one otherwise. At $`2g` the dimension is $`g+1`, so exactly $`g` of the $`2g` steps fail. Starting with the step to $`2g`, the preceding and current bundles both have vanishing $`H^1`. Every such step succeeds. For $`g=0` the identical argument with each positive step gives no gaps.

*Exercise 1.4.* For $`d\ge \max(1,2g)` and $`p` fixed, identify the image in each fiber of $`a_d` of the operation of adding $`p` to effective divisors of degree $`d-1`. Calculate its complement.

*Hint.* The image is detected by a single value of a section.

*Solution 1.4.* Over $`L` one gets exactly $`\mathbb P H^0(X,L(-p))`, since sections vanishing at $`p` have divisors containing $`p`. Evaluation is surjective by Exercise 1.2. Thus the image is a hyperplane and its complement is affine space of dimension $`d-g`. More intrinsically, each line of sections in the complement maps isomorphically to $`L|_p`. Inverting this map supplies a splitting of evaluation. The splittings form a torsor under $`\operatorname{Hom}(L|_p,H^0(X,L(-p)))`, with no preferred origin.

*Figure 1. One place at a time.*

Take an elliptic curve, mark a point $`x` and increase the pole allowance $`n` in $`nx`. The dots show $`h^0(X,\mathcal O(nx))` for $`0\le n\le5`. At zero the constant function already gives one section. For positive $`n`, duality kills the first cohomology because the inverse line has negative degree. Riemann–Roch then gives $`n` sections. The horizontal step is the only failure of surjectivity onto the next principal part.

There is a numerical way to recognize the genus here. Compare the plotted sequence with the line $`n+1` for the projective line. Once both first cohomology groups vanish, the vertical distance between the two graphs is exactly the difference of their genera. The first missed coefficient has a permanent effect even though all subsequent steps have size one.

# 2. Bundles together with their symmetries

A family of line bundles on $`X` may be constant on all geometric fibers and still carry a nontrivial line bundle from its parameter space. An operator defined by varying bundles should see that line. The first task of this chapter is to make this objection to using isomorphism classes precise. The second is to calculate what the resulting parameter space looks like near a bundle. Two dimensions will appear there, and their difference will make sense even when it is negative.

## The test by families

For a $`k`-scheme $`S` write $`X_S=X\times_k S`. Let $`G` be a smooth connected reductive group over $`k`. We use the following description of the stack of bundles.

*Definition 2.1.* The groupoid $`\operatorname{Bun}_G(S)` has principal right $`G`-bundles on $`X_S` as objects and equivariant isomorphisms over $`X_S` as arrows. Here a principal bundle is locally isomorphic in the faithfully flat topology to the trivial torsor. A map $`S'\to S` acts by pullback, including on arrows.

These assignments satisfy descent. Bundles on members of a cover, equipped with isomorphisms on overlaps whose two possible composites agree on triple overlaps, glue to a bundle unique up to unique isomorphism respecting the gluing identifications. Arrows glue too. For vector bundles this is ordinary faithfully flat descent for locally free modules. A frame turns a rank $`n` vector bundle into a $`\operatorname{GL}_n`-torsor by taking the sheaf of its frames, and the associated bundle for the defining representation reverses this construction. Thus we may work directly with vector bundles whenever $`G=\operatorname{GL}_n`. Algebraicity of this stack and smoothness over the ground field for our curve are imported from \[A-Wang\]. We will see the infinitesimal reason for smoothness.

Take $`G=\mathbb G_m`, choose $`p\in X(k)`, and fix an integer $`d`. Let $`\mathcal P_d` be the universal line on $`X\times\operatorname{Pic}^d X` with a trivialization along $`p`. The classifying stack $`B\mathbb G_m` assigns to $`S` the groupoid of line bundles on $`S`. Then there is an equivalence

$$`\operatorname{Bun}_{\mathbb G_m}^d \simeq \operatorname{Pic}^d X\times B\mathbb G_m.`

*Proof.* For a family $`L` on $`X_S`, put $`N=L|_{p\times S}`. Divide $`L` by the pullback of $`N`. Evaluation gives the quotient a canonical trivialization at $`p`, so it comes from a map $`f:S\to\operatorname{Pic}^d X` by the rigidified Picard functor. The reconstruction is

$$`(\operatorname{id}_X\times f)^*\mathcal P_d \otimes\operatorname{pr}_S^*N.`

An automorphism of a line trivialized at $`p` that respects the trivialization is the identity, since $`\operatorname{pr}_{S*}\mathcal O_{X_S}=\mathcal O_S` by base change. Hence the only arrows between the reconstructed families with a fixed $`f` are precisely the isomorphisms of the $`N` factors. All constructions commute with pullback, as required.

For instance take $`S=\mathbb P^1` and tensor a constant family by $`\mathcal O_S(1)`. Restriction at $`p` detects the difference from the original family. No map to the set of isomorphism classes of individual fibers can do this. The product description depends on $`p`, whereas the stack itself does not.

## The groupoid of first variations

Let $`V` be a vector bundle and $`R=k[\epsilon]/(\epsilon^2)`. By a deformation we mean a bundle on $`X_R` equipped with an identification over the special fiber with $`V`. Arrows must respect that identification. The distinction between keeping the identification and merely knowing that one exists is essential. In the latter problem $`\operatorname{Aut}(V)` acts again.

Choose a finite affine cover trivializing $`V`, write $`g_{ij}` for the change of coordinates from frame $`j` to frame $`i`, and set $`\mathcal E=\operatorname{End}(V)`. Frames lift on affines across the square-zero thickening by exactness of sections there and Nakayama's lemma. A lifted transition function has the unique form

$$`\widetilde g_{ij}=(1+\epsilon a_{ij})g_{ij}.`

The triple product condition, written in frame $`i`, now gives

$$`a_{ik}=a_{ij}+g_{ij}a_{jk}g_{ij}^{-1}.`

Thus the $`a_{ij}` form an additive Čech cocycle with coefficients in $`\mathcal E`. Replacing the matrices by $`(1+\epsilon b_i)\widetilde g_{ij}(1-\epsilon b_j)` replaces $`a_{ij}` by

$$`a_{ij}+b_i-g_{ij}b_jg_{ij}^{-1}.`

This formula describes all arrows, since a change reducing to the identity has exactly that form. In particular a coboundary has many possible presentations whenever $`V` has global endomorphisms.

*Proposition 2.2.* Isomorphism classes of these deformations form $`H^1(X,\mathcal E)` and the automorphisms of each lifting reducing to the identity form the additive group $`H^0(X,\mathcal E)`. With the cohomological convention $`H^i(C[1])=H^{i+1}(C)`, the tangent complex is represented by

$$`T_V\operatorname{Bun}_{\operatorname{GL}_n} \simeq R\Gamma(X,\mathcal E)[1].`

*Proof.* The displayed cocycle relation is sufficient as well as necessary, since the square-zero term is the entire error of multiplication. The frame formula quotients cocycles by coboundaries, with stabilizer the kernel of the differential on zero-cochains. The cover computes sheaf cohomology because intersections are affine on a separated scheme. The complex of zero-cochains mapping to one-cocycles, in degrees $`-1,0`, therefore presents the deformation groupoid. There is no higher cohomology on $`X`, so the natural truncation of the shifted Čech complex to these degrees is a quasi-isomorphism. This is the indicated representative for the tangent complex of the smooth stack.

For a small extension of Artin local rings with kernel $`I` killed by the maximal ideal, lift the transition matrices arbitrarily, choosing inverse matrices on reversed overlaps. The failure of the cocycle condition is an endomorphism with coefficients in $`I` on each triple overlap. Associating four changes of frame in two ways gives the additive two-cocycle condition, since products of two errors vanish. Correcting pairwise lifts by a one-cochain changes this error by its coboundary. The obstruction lies in $`H^2(X,\mathcal E)\otimes I=0`. Lifts therefore exist, with choices governed by the same lower degrees. Formal smoothness here describes infinitesimal lifting and relies on the algebraicity and finiteness input above to yield geometric smoothness.

For a principal bundle $`P`, replace endomorphisms by $`\operatorname{ad} P=P\times^G\mathfrak g`, with $`\mathfrak g=\operatorname{Lie}G` and the conjugation action differentiated at the identity. Indeed the kernel of reduction on a smooth group over dual numbers is its additive Lie algebra. Conjugating the kernel elements along a transition function produces exactly the adjoint action. Computing on an étale trivializing cover and using descent for quasi-coherent cohomology gives $`R\Gamma(X,\operatorname{ad}P)[1]`.

## Dimension, cotangent vectors and unstable bundles

A smooth atlas presents tangent directions modulo tangent directions along its fibers. At a point of the atlas the map from these latter directions to atlas tangent vectors can have a kernel, namely infinitesimal stabilizers. Subtracting dimensions in this two-term complex shows that stack dimension is $`h^1-h^0` in Proposition 2.2. Since $`\det\mathcal E` is trivial, Chapter 1 gives

$$`\dim\operatorname{Bun}_{\operatorname{GL}_n} =(g-1)n^2.`

The general expression is $`(g-1)\dim G`. The determinant of the adjoint representation restricts to the product of the roots on a maximal torus, with zero weights contributing one. Opposite roots cancel. A character of a connected reductive group trivial on a maximal torus is trivial, since it kills the root subgroups as well and they generate with the torus.

At $`X=\mathbb P^1` and $`V=\mathcal O_X^n` one sees $`n^2` independent infinitesimal symmetries and no directions of deformation. The negative dimension records this excess. On a curve of large genus at a bundle with scalar endomorphisms, $`h^1` instead exceeds the stack dimension by one. Removing scalar automorphisms before doing the calculation would change the answer.

By Serre duality a linear functional on first-order deformation classes of $`V` is a section of $`\mathcal E^\vee\otimes\omega_X`. The trace pairing identifies $`\mathcal E^\vee` with $`\mathcal E` by pairing opposite matrix units. Thus an ordinary cotangent vector at an identified bundle is a Higgs field

$$`\phi:V\longrightarrow V\otimes\omega_X.`

The automorphism group still acts by conjugation on such fields. If $`V=L\oplus M` and $`u:M\to L\otimes\omega_X` is nonzero, the field with only upper right entry $`u` has square zero with the second application twisted by $`\omega_X`. Its characteristic coefficients all vanish. The zero field has those same coefficients and cannot be conjugate to it. A later appearance of nilpotent directions will likewise require care about which space carries them.

Even a fixed degree need not give a quasi-compact stack. On any $`X` take $`V_m=\mathcal O_X(mp)\oplus\mathcal O_X(-mp)` for $`m>0`. Then $`h^0(V_m)\ge m+1-g` is unbounded. In a finite type family, upper semicontinuity and quasi-compactness give a uniform bound on $`h^0`. A quasi-compact degree zero stack locally of finite type would admit a finite type smooth cover, contradicting these examples. This is one reason operations on sheaves on all bundles require attention to support.

## Modifications with a fixed endpoint

Fix $`x` and $`V` of rank $`n`. Ask for inclusions $`V\hookrightarrow V'` with length one quotient supported at $`x`, up to isomorphisms commuting with this inclusion. Away from $`x` the inclusion identifies the two bundles. Hence $`V'` is a subsheaf of the rational bundle of $`V`, and the quotient being killed by $`\mathfrak m_x` implies $`V'\subset V(x)`.

*Proposition 2.3.* Upper modifications of this type with the source fixed are parametrized by lines in $`V|_x\otimes T_xX`, canonically the same projective space as the lines in $`V|_x`. The determinant becomes $`(\det V)(x)`.

*Proof.* Pass to $`V(x)/V` and apply Chapter 1 componentwise. A submodule of length one is precisely a line in the resulting vector space. Its inverse image is locally free, as one sees in a basis lifting a basis adapted to the line. The first vector is replaced by its multiple by $`t^{-1}` and the others are unchanged. Taking their wedge proves the determinant formula. The same description holds for families of lines because locally on the parameter scheme they are direct summands and adapted frames exist. Any automorphism acting trivially on the source is trivial on the complement of $`x`, hence trivial.

The operation of tensoring all of $`V` by $`\mathcal O_X(x)` would increase degree by $`n`. Choosing a single line is the additional geometry that appears already at rank two.

## Problems on automorphisms and directions

*Exercise 2.1.* On $`\mathbb P^1` put $`V=\mathcal O(m)\oplus\mathcal O(-m)`, $`m\ge 1`. Compute the dimensions of infinitesimal automorphisms and deformations. Locate a nontrivial deformation in terms of an extension.

*Hint.* Distinguish the two off-diagonal summands.

*Solution 2.1.* The diagonal contributes two sections and no first cohomology. The upper right $`\mathcal O(2m)` contributes $`2m+1` sections. The lower left $`\mathcal O(-2m)` contributes $`2m-1` first cohomology classes by duality. Thus $`h^0=2m+3` and $`h^1=2m-1`, giving difference $`-4`. A nonzero lower left cocycle multiplied by $`\epsilon` glues an extension of $`\mathcal O(m)` by $`\mathcal O(-m)` over the dual numbers, split on the special fiber. Its class remains nonzero in the full endomorphism cohomology by the direct sum decomposition.

*Exercise 2.2.* Compute the differential of the determinant map at $`V`. Determine the complex for deformations with a specified determinant identification even if $`\operatorname{char} k` divides $`n`.

*Hint.* A trace-one matrix exists locally without dividing by $`n`.

*Solution 2.2.* Expanding by permutations gives $`\det(1+\epsilon a)=1+\epsilon\operatorname{tr}(a)`. Thus the differential is the shifted derived global sections of trace. The sheaf map is surjective since a diagonal matrix with a single one has trace one. Its kernel is the traceless sheaf $`\mathcal E_0`. Taking the homotopy fiber, which includes the chosen identification, gives $`R\Gamma(X,\mathcal E_0)[1]`. Equivalently choose frames compatible with that identification and repeat the cocycle argument. A decomposition by scalar matrices would fail in the indicated characteristic.

*Exercise 2.3.* Show that two upper length one modifications at distinct points with a fixed initial bundle commute canonically. Identify the parameter space.

*Hint.* Work in $`V(x+y)/V`.

*Solution 2.3.* The quotient splits canonically into its subsheaves supported at $`x` and $`y`. Each modification picks one line in the corresponding summand, and the final bundle is the inverse image of their direct sum. The intermediate bundle is uniquely recovered once an order is chosen. This identifies both parameter spaces with $`\mathbb P(V|_x)\times\mathbb P(V|_y)`. The identification does not require transporting one fiber to the other. When the points coincide the support splitting disappears.

*Exercise 2.4.* Keep $`x` fixed and consider flags $`V\subset V'\subset V(x)` for rank two, with both successive quotients of length one. Compare the space of flags to the space of possible final bundles in this problem. What happens if the final quotient instead has local module $`\mathcal O_{X,x}/(t^2)` and the final inclusion is fixed?

*Hint.* Classify length one submodules of each length two quotient.

*Solution 2.4.* With endpoint $`V(x)` there is a single specified final inclusion, but the quotient is a two-dimensional vector space killed by $`t`, so all lines give intermediate bundles. The flags form a projective line. A cyclic length two module has unique length one submodule, the image of $`(t)`. Its inverse image gives the sole intermediate bundle. Thus forgetting the intermediate bundle can have different fiber dimensions over different final modifications. This is the first calculation behind the geometry of convolution.

# 3. What the trace remembers

Over $`\mathbb F_q`, a projective line has $`q+1` rational points. A rank two bundle at a rational point therefore has $`q+1` possible upper modifications if the starting bundle is fixed. It can happen that all the resulting bundles are isomorphic. Should their common class then receive coefficient one or coefficient $`q+1`? We will derive the answer twice, first from finite groupoids and then from the trace of Frobenius.

Throughout this chapter $`X` is smooth, projective and geometrically connected over $`\mathbb F_q`. Bundles, arrows and divisors used for counting are defined over the stated field. A closed point $`x` now has degree $`d_x=[k(x):\mathbb F_q]`, and $`q_x=q^{d_x}`. The contribution of $`n_x x` to degree is $`n_xd_x`. After extension to an algebraic closure this is the number of geometric points counted with multiplicity.

## A double quotient with stabilizers

Put $`K=\mathbb F_q(X)`, let $`K_x` be its completed field at $`x`, and let $`\mathcal O_x` be the valuation ring in $`K_x`. The adèles $`\mathbb A` are the tuples in $`\prod_xK_x` integral except at finitely many points. Write $`\mathbb O=\prod_x\mathcal O_x`. An invertible matrix over $`\mathbb A` is a tuple of invertible matrices over $`K_x` lying in $`\operatorname{GL}_n(\mathcal O_x)` almost everywhere, since both it and its inverse are integral there.

*Proposition 3.1.* Isomorphism classes of rank $`n` bundles over $`X` are in bijection with

$$`\operatorname{GL}_n(K)\backslash \operatorname{GL}_n(\mathbb A)/ \operatorname{GL}_n(\mathbb O).`

A representative $`a` has automorphism group identified with $`\operatorname{GL}_n(K)\cap a\operatorname{GL}_n(\mathbb O)a^{-1}`.

*Proof.* Identify the generic fiber with $`K^n`. At $`x` the completed stalk is a lattice $`a_x\mathcal O_x^n` in $`K_x^n`, where a lattice means a free full-rank $`\mathcal O_x`-submodule spanning over $`K_x`. Right multiplication changes a local basis, while a rational change of generic identification acts on the left. A rational frame is regular and invertible on a dense open, so we get a tuple as stated.

Conversely choose an effective divisor $`D` bounding the lattices between the completed stalks of $`\mathcal O_X(-D)^n` and $`\mathcal O_X(D)^n`. This is possible by bounding all entries and inverse entries at the finitely many exceptional points. The quotient of these two sheaves has finite support. It agrees there with its completion since a power of each maximal ideal annihilates the local quotient. The prescribed intermediate submodules therefore define a subsheaf of that quotient. Pull it back inside $`\mathcal O_X(D)^n`. The result is coherent, torsion free and hence locally free, with the prescribed lattices. Enlarging $`D` gives the same result since equality of coherent submodules can be checked on completed stalks by faithful flatness. Finally an isomorphism is precisely a generic linear isomorphism preserving the system of lattices. Taking the same representative at both ends gives the claimed intersection.

Under these conventions the line lattice $`a_x\mathcal O_x` has divisor coefficient $`-v_x(a_x)`. In particular the idèle having a local parameter at $`x` and ones elsewhere moves the trivial line to $`\mathcal O_X(-x)`. Keeping track of this sign prevents an inversion of every eigenvalue in the next chapter.

## Integration on a finite groupoid

A groupoid is essentially finite when it has finitely many isomorphism classes and finite automorphism groups. For a function on classes define

$$`\int_{\mathcal C}f =\sum_{[c]}\frac{f(c)}{|\operatorname{Aut}(c)|}.`

For a finite group $`H` acting on a finite set $`S`, the action groupoid has objects $`S` and arrows from $`s` to $`t` given by elements carrying $`s` to $`t`. Its integral of one is $`|S|/|H|` by orbit-stabilizer. This identity explains the reciprocal. Each orbit contributes the fraction of the group needed to enumerate its elements once.

For a functor $`p:\mathcal C\to\mathcal D`, the fiber over an object $`d` has objects $`(c,\alpha)` with $`\alpha:p(c)\simeq d`. An arrow $`u:c\to c'` is allowed when $`\alpha'\circ p(u)=\alpha`. Write $`p_! f(d)` for the integral of $`f(c)` on this fiber. Pullback $`p^*` is ordinary composition.

*Proposition 3.2.* For essentially finite groupoids,

$$`\begin{aligned} p_! f(d)&=\sum_{[c]:\,p(c)\simeq d} \frac{|\operatorname{Aut}(d)|}{|\operatorname{Aut}(c)|} f(c),\\ \int_{\mathcal D}h\,p_! f&=\int_{\mathcal C}(p^*h)f. \end{aligned}`

*Proof.* For fixed $`c` in the sum, the possible $`\alpha` form a set of cardinality $`|\operatorname{Aut}(d)|`. Arrows act by the group $`\operatorname{Aut}(c)` through precomposition with the inverse of its image. Orbit-stabilizer gives the first formula, including when this action has a kernel. Multiplication by the weight for $`d` cancels the numerator. Summing then counts each class of $`c` once with its original weight.

This proof also works when the sums in question have finite support. We do not assign a finite cardinality to the full groupoid of all vector bundles. In degree $`d` the groupoid of lines has mass $`|\operatorname{Pic}^d X(\mathbb F_q)|/(q-1)` when a rational base point is fixed, by the product description in Chapter 2. Each rational line on the base has exactly $`q-1` symmetries. A fixed line with its identity identification, by contrast, has no symmetry preserving that identification.

## Adjacency and its reverse

Let $`\mathcal H_x` be the groupoid of inclusions $`V\hookrightarrow V'` of rank $`n` bundles with cokernel a one-dimensional $`k(x)`-space supported at $`x`. Its arrows are commutative squares with vertical isomorphisms. Write $`s,t` for the source and target functors. Define the unnormalized operator

$$`H_x=s_!t^*,\qquad H_x^- = t_!s^*.`

It evaluates a function of the enlarged bundle at the original bundle. Proposition 2.3 holds over $`k(x)` and the fiber with source identified is discrete up to equivalence. Thus

$$`(H_x f)(V)=\sum_{\lambda\in\mathbb P(V|_x)(k(x))} f(V'_\lambda).`

There is one summand for each line, even when several lead to the same class. With target fixed one instead takes the kernels of one-dimensional quotients of $`V'|_x`, parametrized by hyperplanes. Both fibers have size $`1+q_x+\cdots+q_x^{n-1}`, obtained by dividing the number of nonzero vectors by $`q_x-1`.

For fixed $`V,W`, let $`m(V,W)` count the lines giving a bundle isomorphic to $`W`, and let $`m^-(W,V)` count the reverse hyperplanes. Proposition 3.2 applied at both endpoints gives

$$`\frac{m(V,W)}{|\operatorname{Aut}(V)|} =\frac{m^-(W,V)}{|\operatorname{Aut}(W)|}.`

Indeed both sides are the mass of the subcategory of arrows with those endpoint classes, with neither endpoint identified. It follows by summation that $`H_x` and $`H_x^-` are adjoint for the bilinear mass pairing on finitely supported functions. Such functions stay finitely supported because each reverse fiber too is finite.

*Example 3.3.* On $`\mathbb P^1` take $`x` rational, $`V=\mathcal O^2` and $`W=\mathcal O(1)\oplus\mathcal O`. The constant matrices act transitively on lines in $`V|_x`. Modifying along the first coordinate gives $`W`, so $`m(V,W)=q+1`. In the reverse direction a quotient nonzero on the first summand can be changed by a triangular automorphism to projection of that summand on its fiber. This uses surjectivity of evaluation of $`H^0(\mathcal O(1))`. The kernel is $`\mathcal O(1)(-x)\oplus\mathcal O\simeq V`. There are $`q` such quotients up to scale. The remaining quotient has kernel $`\mathcal O(1)\oplus\mathcal O(-1)`, distinguished from $`V` by twisting down by one and taking sections. The symmetry orders are

$$`\begin{aligned} |\operatorname{Aut}(V)|&=(q^2-1)(q^2-q),\\ |\operatorname{Aut}(W)|&=(q-1)^2q^2. \end{aligned}`

The first counts ordered bases and the second counts two nonzero diagonal entries and a freely chosen section of $`\mathcal O(1)`. Both weighted multiplicities are $`1/(q(q-1)^2)`. Using a plain counting measure on classes would make the two directions disagree.

## From complexes to numbers

Choose a prime $`\ell` different from the characteristic of the field. For a bounded constructible $`\overline{\mathbb Q}_\ell`-complex $`K_0` with Weil structure on a finite type scheme, define its trace function on points rational over $`\mathbb F_{q^r}` by

$$`f_{K_0,r}(z)=\sum_i(-1)^i \operatorname{Tr}(F_z\mid H^i(K_{0,\bar z})).`

Here $`F_z` is geometric Frobenius for the specified field of definition of the point, the inverse of the arithmetic power map on the algebraic closure. Passing to the degree $`m` extension of that field replaces $`F_z` by $`F_z^m`. We use the same definition at an object of a stack by first pulling back along the map from the finite field point representing that object.

The long exact cohomology sequence of a triangle implies additivity of alternating trace, since trace adds across a preserved subspace and its quotient. Tensor products give products of traces by the Künneth formula for complexes of vector spaces. Pullback composes the function with the point map. The operation $`[1]` multiplies the function by $`-1`, while a Tate twist $`(1)` multiplies it by $`q^{-r}`. Both conventions become visible when comparing two normalizations of a Hecke operator.

The substantive imported result is the Grothendieck–Lefschetz trace formula with compact supports. For a separated morphism $`p:Y\to Z` of finite type schemes over $`\mathbb F_q` and bounded constructible Weil complexes, it gives

$$`f_{Rp_!K_0,r}(z)= \sum_{y\in Y_z(\mathbb F_{q^r})} f_{K_0,r}(y)`

by base change to the fiber. For the stack version and the requisite boundedness, stratifiability and convergence conditions see \[A-Sun\]. In that setting the sum carries the groupoid weights above. At a rational point the elementary Hecke fibers with an identified endpoint are projective spaces. For a closed point $`x` the same count uses projective space over $`k(x)`, or its Weil restriction over the ground field. The scheme formula suffices in both cases. No trace formula for a non-quasi-compact stack is needed.

With the constant sheaf on a projective line, the two nonzero cohomology groups are a trivial line in degree zero and a line with twist $`(-1)` in degree two. Their alternating trace is $`1+q^r`. For $`r=1` this recovers the entire coefficient of Example 3.3 geometrically. A shift by one and a chosen half twist would give $`-q^{-1/2}(1+q)` instead. Over a finite field the half twist here means a choice of square root for the Frobenius scalar. Our counts in this chapter are unshifted.

## Limits of the dictionary

Even the collection of functions over every finite extension discards information. On a point take a two-dimensional vector space with Frobenius a single unipotent Jordan block. Its $`m`th power has off-diagonal entry $`m` and both diagonal entries one. The trace is always two, as for the direct sum of two trivial representations. Their spaces of fixed vectors have dimensions one and two respectively, so the representations are different.

There is a second loss already for complexes of trivial representations. A vector space together with its shift by one has zero alternating trace in direct sum, yet nonzero cohomology. Turning an equality of functions into an isomorphism of sheaves or functors therefore demands additional input. In Chapter 5 the extra work will be visible in the comparison maps and their compatibility on diagonals, which no numerical identity alone specifies.

## Problems on the trace formula

*Exercise 3.1.* Let $`u:BH\to BJ` be induced by a homomorphism of finite groups, where each classifying groupoid has one object. Compute $`u_!1` by first separating kernel and image. Explain what goes wrong if the fiber is interpreted as a set of classes.

*Hint.* The group $`H` acts on the set $`J`.

*Solution 3.1.* There are $`[J:\operatorname{im}u]` orbits for right translation through the image. Every stabilizer has cardinality $`|\ker u|`. Thus the mass is $`[J:\operatorname{im}u]/|\ker u|=|J|/|H|`. Counting only orbits gives a factor $`|\ker u|` too large. In particular the unique map from $`BH` to a point detects every nontrivial kernel in this way.

*Exercise 3.2.* For $`x` rational calculate the coefficient of the two-step modification ending at the specified inclusion $`V\subset V(x)` in rank two. Repeat for a specified cyclic length two quotient. Compare the result over $`\mathbb F_{q^r}`.

*Hint.* Keep the composite inclusion fixed throughout.

*Solution 3.2.* The first inclusion has intermediate bundles parametrized by the projective line of subspaces of a two-dimensional quotient, giving $`q+1`. The cyclic quotient has a unique intermediate by Exercise 2.4, giving one. The same arguments over the extension give $`q^r+1` and one. If only the final isomorphism class were fixed, distinct composites could contribute and these numbers would no longer suffice.

*Exercise 3.3.* For rank $`n` and a scalar $`b\ne0`, compute $`H_x` on the function $`f_b(V)=b^{\deg V}`. Is it legitimate to pair $`f_b` with itself using the finite-support adjunction?

*Hint.* The determinant has an extra twist of degree $`d_x`.

*Solution 3.3.* Every term contributes $`b^{d_x} f_b(V)`, so the eigenvalue is $`b^{d_x}(q_x^n-1)/(q_x-1)`. Each evaluation is a finite sum. The function is supported in all degrees admitting bundles, infinitely many by twisting. The finite-support argument gives no self-pairing. In rank one with a rational point and complex coefficients of absolute value one, even the absolute mass over degrees diverges because each degree contains a line of mass $`1/(q-1)`.

*Exercise 3.4.* Let $`A` be an invertible endomorphism of a finite-dimensional vector space over a characteristic zero field. Show that its traces on positive powers determine its eigenvalues with multiplicity over an algebraic closure. Explain why this does not contradict the Jordan block example.

*Hint.* Use the formal derivative of $`\log\det(1-uA)`.

*Solution 3.4.* Triangularize over the algebraic closure. For diagonal entries $`\alpha_i`, the formal logarithm of the determinant is $`\sum_i\log(1-u\alpha_i)`. Expanding yields $`-\sum_{r\ge1}\operatorname{Tr}(A^r)u^r/r`. Exponentiation recovers a polynomial with constant term one. Its roots are the reciprocals of the eigenvalues and none is lost since $`A` is invertible. A triangular form with different upper entries gives the same product, so the polynomial carries no record of the nonsplit extension.

# 4. Characters, translations and the Lang map

There are two promising starting points for rank one. One can prescribe eigenvalues at every closed point and look for a function on bundles. Or one can start with a local system on a curve and search for a sheaf that transforms by that system as the point moves. This chapter solves the first problem and constructs a geometric lift of the answer using the arithmetic of a finite field. The next chapter tackles the second problem without Frobenius.

Keep the hypotheses of Chapter 3 and assume $`p\in X(\mathbb F_q)`. Put $`J=\operatorname{Pic}^0 X` and $`\Lambda=\overline{\mathbb Q}_\ell`. Use additive notation on $`J`, even though the operation on its line bundles is tensor product. Write $`\Gamma` for the group of isomorphism classes of lines on $`X` defined over $`\mathbb F_q`, with no restriction on degree. The point $`p` gives a splitting

$$`\begin{aligned} \Gamma&\simeq J(\mathbb F_q)\times\mathbb Z,\\ L&\longmapsto (L(-dp),d),\qquad d=\deg L. \end{aligned}`

We retain the degree coordinate. A character on it will detect the Frobenius structure even when the geometric monodromy is trivial.

## The relations among eigenvalues

For a closed point $`x` there is only one upper modification of a line with source fixed. Thus $`(H_x f)(L)=f(L(x))`. In particular $`H_x` is invertible on all functions, including functions of infinite support. Given scalars $`\alpha_x` for all closed points, ask for a nonzero simultaneous eigenfunction $`H_x f=\alpha_x f`.

*Proposition 4.1.* Such a function exists precisely when every $`\alpha_x` is nonzero and for every $`u\in K^\times` one has

$$`\prod_x\alpha_x^{v_x(u)}=1.`

In this case the space of solutions is one-dimensional. The unique one with $`f(\mathcal O_X)=1` is a character of $`\Gamma`.

*Proof.* Invertibility forces nonzero eigenvalues. Iterate each translation and its inverse to obtain

$$`f(L(D))=\left(\prod_x\alpha_x^{n_x}\right) f(L)`

for every signed divisor $`D=\sum_xn_xx`. Evaluate this identity on a principal divisor at a line with nonzero value to get the stated relation. Conversely the expression in parentheses defines a character on divisors killing principal divisors. The rational frame argument of Proposition 1.2 works over $`\mathbb F_q` using closed points, since the generic fiber has a basis over $`K`. Thus the character factors through $`\Gamma` and gives the required function. The same argument shows every line is reached by translating the trivial line, so every solution is determined by its value there.

For instance on $`\mathbb P^1` any degree zero divisor is principal, as can be seen by taking the product of powers of the monic irreducible polynomials for the finite points and checking the order at infinity. Thus $`\alpha_x=b^{d_x}` for a single $`b\in\Lambda^\times`. A demand that every point have the same eigenvalue $`b` includes closed points of degree two and already forces $`b=1`. Treating all points as rational would give a different answer.

In positive genus write the normalized solution as

$$`f(L)=b^d\chi(L(-dp))`

for a character $`\chi` of the finite group $`J(\mathbb F_q)` and $`b=f(\mathcal O_X(p))`. The eigenvalue at $`x` is then $`b^{d_x}\chi(\mathcal O_X(x-d_x p))`. A change of $`p` redistributes the scalar and the degree zero term while preserving their product.

## A finite cover that remembers the character

Let $`F:J\to J` denote the $`q`-power Frobenius morphism, acting on geometric points by raising coordinates to the $`q`th power. Distinguish this operation from geometric Frobenius in our trace convention. Set

$$`\mathcal L:J\longrightarrow J,\qquad y\longmapsto F(y)-y.`

*Lemma 4.2.* This map is a finite étale torsor under the constant group $`A=J(\mathbb F_q)` acting by translations.

*Proof.* The differential of $`F` is zero and the differential of the displayed difference at the origin is minus the identity. Translation gives an invertible differential everywhere since the map is a homomorphism. The two varieties are smooth of equal dimension, so the map is étale. It is proper by properness of $`J` and separatedness of the target, hence finite as it is quasi-finite. The image is open and closed and contains zero. Connectedness of $`J` gives surjectivity. Its kernel is étale and the geometric points of the kernel have coordinates fixed by $`F`, hence are all rational. Subtraction of two lifts in the same fiber gives the unique kernel element taking the first to the second, also in families. This proves the torsor statement.

There is no reason to apply this proof to all degrees. On the full Picard group the map $`F-1` has image in degree zero. A failed attempt at surjectivity would have lost exactly the extra degree character $`b`.

For a character $`\chi:A\to\Lambda^\times`, make a rank-one local system $`C_\chi` on $`J` by taking in the fiber at $`z` the functions $`\varphi` on $`\mathcal L^{-1}(z)` satisfying

$$`\varphi(y+a)=\chi(a)\varphi(y).`

One value determines the function. Local sections of the étale torsor identify these fibers with a constant line locally, with transition by the character. The construction is defined over $`\mathbb F_q` since the translations commute with Frobenius. It is a particular instance of the Lang construction of character sheaves. Compare \[A-CR\] for the descent interpretation and the inversion in conventions.

For $`z\in J(\mathbb F_{q^r})`, write

$$`N_r z=z+Fz+\cdots+F^{r-1}z.`

This sum lies in $`A`. For a lift $`y` one has $`F^r y=y+N_r z` by telescoping. Geometric Frobenius acts on points of the fiber by $`F^{-r}`. Its action on functions is by precomposition with the inverse permutation, so on our line the scalar is $`\chi(N_r z)`. This computation fixes the sign of the character without choosing a convention for associated bundles. In particular $`C_\chi` has trace $`\chi` on rational points.

## Multiplication before taking a trace

For two fibers over $`z,w`, add lifts to get a lift over $`z+w`. The rule

$$`(\varphi\star\psi)(y+y')=\varphi(y)\psi(y')`

is well-defined. A change of decomposition replaces the arguments by $`y+a` and $`y'-a`, whose character factors cancel. Every lift of the sum has such a decomposition, and translating that lift by $`a` multiplies the output by $`\chi(a)`. The resulting bilinear pairing of lines is nonzero since nonzero equivariant functions vanish nowhere. On local sections of the torsors the formula varies locally constantly and commutes with Frobenius. It therefore gives an isomorphism $`C_\chi\boxtimes C_\chi\simeq m^*C_\chi` for addition $`m`.

Associativity follows by evaluating both composites at a sum of three lifts. Both multiply the same three numbers. Interchanging the two lifts proves symmetry. At zero take the function on $`A` with value one at zero, so multiplication by it is the identity. These verifications specify a coherent multiplicative structure. The numerical character identity would only compare traces of the two sides.

Let $`B` be a one-dimensional Weil vector space with geometric Frobenius $`b`. Allow arbitrary nonzero $`b` by working with Weil structures, without imposing continuity for an action of the full profinite Galois group. Let $`B^{\otimes d}` for negative $`d` denote the corresponding power of the dual. Transfer $`C_\chi` to degree $`d` by $`\tau_d(L)=L(-dp)`, and set

$$`\mathcal A_d=\tau_d^*C_\chi\otimes B^{\otimes d}.`

The preceding multiplication and ordinary tensoring of powers give a multiplicative local system on the disjoint union of the degree components. The trace of $`\mathcal A_d` at $`L` rational over $`\mathbb F_q` is precisely the function of Proposition 4.1.

Pull degree one back by $`j_1:X\to\operatorname{Pic}^1 X`, $`x\mapsto\mathcal O_X(x)`, obtaining $`E=j_1^*\mathcal A_1`. Since the map $`h_d(x,L)=L(x)` is multiplication after $`j_1\times\operatorname{id}`, the inverse of the constructed multiplication gives

$$`h_d^*\mathcal A_{d+1} \simeq E\boxtimes\mathcal A_d.`

This is the moving-point Hecke eigen-isomorphism. At a closed point of degree $`r`, choose a geometric point $`\bar x` in its orbit. The norm of $`\mathcal O_X(\bar x-p)` under the Frobenius sum is $`\mathcal O_X(x-rp)`. Geometric Frobenius for the residue field acts on $`B` by $`b^r`, so its trace on $`E_{\bar x}` is exactly $`\alpha_x`. This checks compatibility between a modification at a closed point and the orbit of modifications after base change.

The construction has proceeded from functions to one explicit class of sheaves. It has not yet explained why a local system given on $`X` should be recoverable on a Picard variety. That reversal of direction is geometric class field theory.

## A polynomial extracted from the eigenvalues

The same geometry predicts cancellation in a formal Euler product. Write $`a_d` in this section for a scalar coefficient, distinct from the Abel map of Chapter 1. Define

$$`\begin{aligned} L(u,f)&=\prod_x(1-\alpha_x u^{d_x})^{-1}\\ &=\sum_{d\ge 0}a_d u^d. \end{aligned}`

Each coefficient makes sense since for every bound there are only finitely many closed points of bounded degree, as seen by taking rational points over the finitely many corresponding fields. Expanding gives a sum over effective divisors $`D` of degree $`d` of $`f(\mathcal O_X(D))`.

*Proposition 4.3.* If $`\chi` is nontrivial then $`g\ge 1` and the product is a polynomial of degree at most $`2g-2`. When $`g\ge 2` its coefficient of degree $`2g-2` is $`q^{g-1}f(\omega_X)`.

*Proof.* A genus zero Jacobian is trivial. For $`d>2g-2` every rational line of degree $`d` has $`d+1-g` independent sections over $`\mathbb F_q` by Chapter 1 and base change. The number of rational effective divisors in its class is the number of lines of sections,

$$`\frac{q^{d+1-g}-1}{q-1}.`

This number is independent of the class. The sum of $`f` over the classes of degree $`d` is $`b^d\sum_{a\in A}\chi(a)=0`, since translation by an element with nontrivial character multiplies the sum by a scalar different from one. This kills the tail.

At $`d=2g-2` the same uniform calculation with $`g-1` sections applies except for $`\omega_X`, which has one extra section by duality. A nontrivial rational degree zero line cannot become trivial geometrically, since formation of its global sections commutes with field extension. There is therefore just one exceptional class. Subtract the uniform count to leave $`(q^g-q^{g-1})/(q-1)` extra divisors there, proving the claim.

When $`g=1` every positive coefficient vanishes, so this product equals one although none of its local factors does. For $`g\ge 2` the last coefficient is nonzero and records the canonical class. The endpoint at which the Abel map ceased to be a projective bundle has become a measurable term of the global function.

## Problems on character sheaves

*Exercise 4.1.* Change the splitting point from $`p` to another rational point $`p'`. Compute $`b'` in terms of $`\chi` and $`b` and check the eigenvalue at an arbitrary closed point.

*Hint.* Evaluate the original function on $`\mathcal O_X(p')`.

*Solution 4.1.* The character on degree zero is intrinsic. One has $`b'=b\chi(\mathcal O_X(p'-p))`. In the formula at $`x`, the new factor $`(b')^{d_x}` inserts the character of $`d_x(p'-p)`. The change of the argument from $`x-d_xp` to $`x-d_xp'` contributes its inverse. This proves independence for closed points of all degrees.

*Exercise 4.2.* Show that the $`C_\chi` for all $`\chi` sum to the pushforward of the constant sheaf along $`\mathcal L`. Use the trace at rational points to determine the number of rational lifts of $`z\in A`.

*Hint.* The fiber is a torsor and becomes the regular representation after choosing a lift.

*Solution 4.2.* Functions on a finite abelian group over the algebraically closed characteristic zero field $`\Lambda` split into the distinct character lines. Indeed the translations are commuting finite-order operators, simultaneously diagonalizable since their minimal polynomials divide separable polynomials. Each eigenspace has dimension one by evaluation at the identity. The decomposition is intrinsic because translations commute with relabeling by a lift, hence glues over $`J`. The trace is $`\sum_\chi\chi(z)`, equal to $`|A|` at zero and zero otherwise, since the trace of a nonidentity translation in the regular representation vanishes. These are exactly the rational lift counts, also immediate from $`F(y)=y` for rational $`y`.

*Exercise 4.3.* For trivial $`\chi` find a polynomial of degree at most $`2g` multiplying the reciprocal of $`(1-bu)(1-qbu)` to give $`L(u,f)`.

*Hint.* Inspect the last two terms of the recurrence obeyed by a linear combination of $`b^d` and $`(qb)^d`.

*Solution 4.3.* For $`d>2g-2` the coefficient equals $`|A|b^d(q^{d+1-g}-1)/(q-1)`. Set $`a_{-1}=a_{-2}=0`. Multiplication by the proposed denominator gives coefficients $`a_d-(q+1)b a_{d-1}+qb^2a_{d-2}`. For $`d\ge 2g+1` all three terms are in the uniform range if $`g\ge 1`, and each geometric progression satisfies the recurrence. The polynomial is the sum of these coefficients times $`u^d` up to $`2g`. For $`g=0` the displayed uniform formula holds for $`d\ge 0` and extrapolates to zero at $`-1`, so the same recurrence starts at one and the numerator is one.

*Exercise 4.4.* Assume $`\chi` nontrivial and $`g\ge 2`. For $`0\le d\le 2g-2` prove a coefficient relation with the inverse character function $`f^{-1}`, where inversion is pointwise.

*Hint.* Pair $`L` with $`M=\omega_X\otimes L^{-1}` and subtract the constant part of the projective point count.

*Solution 4.4.* Write $`a_d(f)` for the coefficient. Since $`\sum_L f(L)=0` at fixed degree, the constant $`-1` in $`q^{h^0(L)}-1` may be omitted. Riemann–Roch gives $`q^{h^0(L)}=q^{d+1-g}q^{h^0(M)}`. The change of variables is a bijection onto degree $`2g-2-d`, and $`f(L)=f(\omega_X) f^{-1}(M)`. Reinstate the constant in the new sum, since the inverse character also sums to zero. The result is

$$`a_d(f)=q^{d+1-g}f(\omega_X) a_{2g-2-d}(f^{-1}).`

Applying it again reverses the degrees and cancels both multiplicative factors. At the upper endpoint it recovers Proposition 4.3.

# 5. Descent through the Abel map

Fix a smooth connected projective complex curve $`X`, and work in the classical topology. Suppose a line $`E_x` moves by parallel transport with a point $`x` of $`X`. The most direct candidate for its value on an effective divisor is

$$`D=\sum_i n_i x_i \quad\longmapsto\quad \bigotimes_i E_{x_i}^{\otimes n_i}.`

To turn this rule into a sheaf on line bundles we have to cross three distinct boundaries. Points may collide. A line bundle can have many divisors presenting it. Finally it may have no effective presentation at all. These difficulties are addressed by symmetry, simple connectedness and translation, respectively. We will prove the rank-one theorem including compatibility of its isomorphisms, following the geometric construction of Deligne as presented in §4.1 of \[A-Frenkel\].

## What is to be constructed

A local system means a locally constant sheaf of finite-dimensional complex vector spaces. It is equivalently a functor from the fundamental groupoid to vector spaces carrying paths modulo endpoint-preserving homotopy to isomorphisms. On the spaces used here this follows by trivializing on sufficiently small contractible opens and gluing by transport. We always use ordinary lines in degree zero in this chapter, so permutations act without cohomological signs.

Put $`P_d=\operatorname{Pic}^d X` and $`P=\coprod_{d\in\mathbb Z}P_d`. Write $`m` for the tensor product map on $`P`, $`e` for the trivial bundle, and $`j:X\to P_1` for $`x\mapsto\mathcal O_X(x)`.

*Definition 5.1.* A multiplicative line local system on $`P` consists of a rank-one local system $`\mathcal A`, an identification $`\mathcal A_e\simeq\mathbb C` and an isomorphism

$$`\mu:m^*\mathcal A\longrightarrow \mathcal A\boxtimes\mathcal A`

which is associative on triples, symmetric on pairs and agrees with the unit identification along both unit inclusions. Associativity means that, after identifying parenthesizations, the two composites splitting $`\mathcal A_{LMN}` into three factors agree as morphisms on $`P^3`. Morphisms of such objects here are isomorphisms respecting all the indicated data.

*Theorem 5.2.* Pullback along $`j` is an equivalence from the groupoid of multiplicative line local systems on $`P` to the groupoid of line local systems on $`X`. In particular, given $`E` on $`X` one obtains a multiplicative $`\mathcal A` and an isomorphism $`j^*\mathcal A\simeq E`, unique up to unique compatible isomorphism with this identification fixed.

To understand the conclusion, restrict $`\mu` along $`j\times\operatorname{id}_{P_d}`. For $`h_d(x,L)=L(x)` it gives

$$`h_d^*\mathcal A_{d+1} \simeq E\boxtimes\mathcal A_d,\qquad \mathcal A_d=\mathcal A|_{P_d}.`

On $`X^2\times P_d` applying the rule in either order gives the same isomorphism after swapping $`E` factors. It holds also on the diagonal where the same modification is applied twice. Pulling back from $`P` to the Picard stack gives the same relation there because passage to the rigidified class commutes with multiplication. This last observation constructs an eigenobject on the stack. It does not identify entire derived categories.

## First descent, across collisions

Let $`\pi_d:X^d\to X^{(d)}` be the quotient by permutations. The external product $`E^{\boxtimes d}` has a canonical permutation action over that of the symmetric group $`S_d`. Define

$$`E^{(d)}=(\pi_{d*} E^{\boxtimes d})^{S_d}, \qquad E^{(0)}=\mathbb C.`

A priori taking invariants produces a sheaf whose stalks could jump along a diagonal. To rule this out take $`D=\sum_i n_i x_i` with distinct $`x_i` and choose pairwise disjoint disks $`U_i` around those points. The product of $`U_i^{(n_i)}` is a neighborhood of $`D`. In its ordered preimage the components correspond to assignments of labels to disks. Trivialize $`E` once on each disk. Then sections constant on a chosen component determine invariant constant sections on all components precisely when their values are fixed by the subgroup $`\prod_i S_{n_i}`.

Each such subgroup permutes equal one-dimensional factors, acting as the identity. The trivializations therefore give a local generator of the invariant sheaf. On shrinking disks or changing the trivializations, the generator changes by the product of the scalar transitions with powers $`n_i`. This proves local constancy of rank one and the claimed tensor formula on stalks. Evaluation of invariant sections gives a canonical isomorphism $`\pi_d^* E^{(d)}\simeq E^{\boxtimes d}` even at a tuple with repetitions.

Write $`s_{a,b}` for addition of effective divisors of degrees $`a,b`. There are canonical isomorphisms

$$`s_{a,b}^*E^{(a+b)} \simeq E^{(a)}\boxtimes E^{(b)}.`

On stalks separate the factors belonging to each summand. If the same point occurs in both, all separations give the same map because the line factors have trivial permutation action. The disk trivializations make these maps constant locally. They obey associativity and symmetry since all orders of separating labeled factors induce the same maps on lines. We will use this verification repeatedly, including when several auxiliary points coincide.

*Failure in higher rank.* For a constant system of rank $`r` the same invariant pushforward in degree two has rank $`r^2` over distinct pairs but stalk dimension $`r(r+1)/2` at a double point, where one takes symmetric tensors. If $`r>1` this is a genuine drop. Even perfect control of the Abel map would not repair the first descent for such a system.

## Second descent, along a linear system

*Lemma 5.3.* If $`a:Y\to Z` is a locally trivial fiber bundle of connected manifolds with nonempty connected simply connected fiber, pullback gives an equivalence of categories of local systems. The same holds after taking a product with an identity map on another connected manifold.

*Proof.* Choose base points in $`Y` and $`Z` over one another. The homotopy exact sequence of the fibration gives surjectivity on fundamental groups by connectedness of the fiber and injectivity by its simple connectedness. Local systems correspond to representations at those base points. Restriction along an isomorphism of groups is an equivalence, and in particular gives bijections on spaces of intertwiners. Taking a product leaves the fiber and local triviality unchanged.

The full faithfulness clause is crucial. Descent of the sheaf alone will not prove descent of its multiplication. Also the lemma concerns ordinary local systems. Higher direct images of a constant system along a projective space can be nonzero, so the assertion about morphisms cannot simply be repeated for all derived sheaves.

Choose $`N=\max(1,2g-1)`. For $`d\ge N`, Proposition 1.5 makes $`a_d:X^{(d)}\to P_d` a projective bundle. Complex projective spaces are connected and simply connected, including a point. Thus there is a local system $`\mathcal A_d` equipped with $`a_d^*\mathcal A_d\simeq E^{(d)}`, unique up to unique isomorphism respecting this pullback. We can take the ordinary direct image $`a_{d*} E^{(d)}`, since sections of a pulled back system along the connected fibers recover the original system on a trivializing neighborhood.

For $`a,b\ge N` pull the proposed multiplication on $`P_a\times P_b` back by $`a_a\times a_b`. Addition of divisors commutes with tensor product of their line bundles. Thus the desired comparison becomes the already constructed separation for $`s_{a,b}`. The product of two projective bundles has simply connected fibers, so full faithfulness gives a unique comparison downstairs. The same argument on triple products proves associativity, and interchanging the factors proves symmetry.

We need one more map where only one degree is large. For $`d\ge N` and $`r\ge 0`, let

$$`u_{r,d}:X^{(r)}\times P_d\longrightarrow P_{r+d}`

add the class of an effective divisor to a line. Pull back by $`\operatorname{id}\times a_d` and descend the same separation to obtain

$$`u_{r,d}^*\mathcal A_{r+d} \simeq E^{(r)}\boxtimes\mathcal A_d.`

These comparisons commute with adding several effective divisors and with the large-degree multiplication. Indeed on replacing every large line by its projective bundle of presentations the required identities all become the equality of two separations proved on disks. Faithfulness lets us check them there. This provides the transition maps needed for negative degrees.

## Canceling auxiliary points

Choose $`p\in X` and abbreviate $`B=E_p`. For every $`d\in\mathbb Z` and integer $`r\ge 0` with $`d+r\ge N` define a system on $`P_d` by

$$`\mathcal A_d^{[r]}(L) =\mathcal A_{d+r}(L(rp))\otimes (B^\vee)^{\otimes r}.`

Square brackets here label a choice of offset, with no shift of complexes intended. For $`s\ge r` the comparison for adding $`(s-r)p` separates a factor $`B^{\otimes(s-r)}`. Pair it with the corresponding dual factors to get an isomorphism from the choice $`s` to the choice $`r`. For three ordered choices, making both separations in succession gives the direct comparison by the preceding compatibility. Thus all choices induce canonically the same system, denoted again by $`\mathcal A_d`. In the large range choice zero identifies it with the old system.

To split the value at $`LM` for $`L\in P_d`, $`M\in P_e`, choose offsets $`r,s` taking both degrees into the large range. Use $`r+s` on their product, and apply large-degree multiplication to

$$`(LM)((r+s)p)=L(rp)\otimes M(sp).`

Separate the dual factors as well. Increasing either offset by one commutes with this map by compatibility with addition of $`p`. Any two choices are dominated by their coordinatewise maximum, so the result is independent of the choices. For triples take three offsets simultaneously and split in the large range. Associativity there proves associativity everywhere. The same proof handles symmetry.

For the unit, $`\mathcal A_r(\mathcal O_X(rp))` is canonically $`B^{\otimes r}` by the large-degree identification. Hence $`\mathcal A_0(\mathcal O_X)` is canonically $`\mathbb C` by evaluation. Splitting a product with this factor is precisely separating the auxiliary $`rp` and canceling it, giving the unit axiom. For any effective $`D` of degree $`d` the same construction gives

$$`\mathcal A_d(\mathcal O_X(D)) \simeq E^{(d+r)}_{D+rp}\otimes (B^\vee)^{\otimes r} \simeq E^{(d)}_D.`

This is an isomorphism of local systems as $`D` varies, since addition of $`rp` is a map of symmetric powers. It respects every separation by construction. At $`d=1` it supplies the promised identification with $`E`.

## Uniqueness and the base point

Suppose $`\mathcal A'` is any multiplicative system and $`j^*\mathcal A'\simeq E`. On $`X^d` its repeated multiplication identifies the pullback along the sum of $`d` copies of $`j` with $`E^{\boxtimes d}`. This identification is equivariant for permutations because adjacent transpositions act by symmetry and all parenthesizations agree. Taking invariant direct images gives $`a_d^*\mathcal A'_d\simeq E^{(d)}`. Indeed for any local system $`T` downstairs the map from $`T` to $`(\pi_{d*}\pi_d^*T)^{S_d}` is an isomorphism by the disk description. This also proves compatibility of the new identifications with all separations.

In large degrees descent now gives a unique isomorphism to our constructed system respecting the given identifications. For any other degree multiply by $`\mathcal O_X(rp)` and use the specified value $`B^{\otimes r}` there. This forces the isomorphism to be the one obtained by cancellation, which is compatible with multiplication as just proved. Every isomorphism of the original systems on $`X` therefore extends uniquely to the multiplicative systems. This proves full faithfulness and completes Theorem 5.2. Running the construction with a different $`p` gives the same identified output up to that unique isomorphism.

The word “identified” matters. Multiplication by $`c\in\mathbb C^\times` on $`E` induces multiplication by $`c^d` in degree $`d`, as seen first on effective divisors and then by cancellation. Without the chosen identification on $`X` the answer has these automorphisms. Requiring compatibility with that identification removes them.

## Cohomology as a test

The construction also explains a vanishing related to Proposition 4.3. For a nontrivial line local system $`E`, one has $`H^0(X,E)=0` by monodromy and $`H^2(X,E)=0` by Poincaré duality with $`E^\vee`. A cellular complex for the compact surface with coefficients in a line has the same alternating dimension as for the trivial system, hence $`\dim H^1(X,E)=2g-2`.

*Proposition 5.4.* For this $`E` and each $`d\ge 0` the only possibly nonzero cohomology of $`X^{(d)}` with coefficients in $`E^{(d)}` is

$$`H^d(X^{(d)},E^{(d)}) \simeq\bigwedge^d H^1(X,E).`

*Proof.* The quotient $`\pi_d` has no higher direct images on $`E^{\boxtimes d}`, since over small products of symmetric disks its preimage is a disjoint union of products of disks with trivialized coefficients. Taking invariants is a direct summand by averaging over $`S_d`, so commutes with cohomology. The Künneth formula identifies the resulting space with invariants in the graded tensor power of $`H^*(X,E)`. All factors are in degree one. A transposition of adjacent factors acts by the negative of ordinary interchange, so invariants are alternating tensors, canonically identified with the exterior power by antisymmetrization.

Thus for $`d>2g-2` the entire cohomology vanishes. The signs come from cohomological degree after global sections. Introducing a sign when descending the original unshifted lines would instead have destroyed the diagonal stalks needed in the proof.

## Problems on coherence

*Exercise 5.1.* Replace the ordinary action on $`E\boxtimes E` by its product with the sign character of $`S_2`. Describe the invariant pushforward on the diagonal and around a small loop enclosing it.

*Hint.* In a local parameter the square of the difference of the ordered parameters is a transverse coordinate to the diagonal in the quotient.

*Solution 5.1.* At the repeated point the transposition acts by $`-1` on the line, giving zero invariants. Off the diagonal one has a line. A transverse loop once around the diagonal exchanges the two ordered lifts, producing monodromy $`-1` in the sign system. This monodromy cannot extend as a local system over the disk because the loop becomes null-homotopic there.

*Exercise 5.2.* Exhibit failure of full faithfulness of pullback on the derived category of sheaves for a projective bundle, even on two shifts of a constant line.

*Hint.* Use the map from $`\mathbb P^1` to a point and compute a degree two morphism.

*Solution 5.2.* On a point there are no morphisms from $`\mathbb C` to $`\mathbb C[2]` in the derived category of vector spaces. On $`\mathbb P^1` the corresponding morphism space is $`H^2(\mathbb P^1,\mathbb C)=\mathbb C`. This does not affect Lemma 5.3, which only uses ordinary local systems and their ordinary morphisms.

*Exercise 5.3.* Suppose $`E` is trivial with a chosen generator and the eigen-isomorphisms of a line system on all degrees are specified for adding one point, with commutation under swaps. Assuming an identification of its value at the unit with $`\mathbb C`, show that all components are canonically trivialized by those data.

*Hint.* Iterate from degree zero and descend the chosen section.

*Solution 5.3.* Iterating the inverse eigen-isomorphism on the unit gives a nowhere vanishing section over $`X^d` of the pullback along the sum map. Commutation under swaps makes it invariant, so the disk argument descends it to $`X^{(d)}`. In large degrees full faithfulness descends the section to $`P_d`, where it is nonzero by surjectivity. For every other degree transport it backward by repeated addition of $`p` using the chosen generator. Comparing two choices in large degree gives agreement by the iterated eigen-isomorphisms. This also proves compatibility with addition of any point and uniqueness.

*Exercise 5.4.* Calculate the generating series of the Euler characteristics of $`E^{(d)}` for nontrivial $`E`. Then find the series for the trivial line without assuming the same cohomological concentration.

*Hint.* Keep the even and odd factors of ordinary cohomology separate.

*Solution 5.4.* Proposition 5.4 gives the polynomial $`(1-u)^{2g-2}` by the binomial theorem. In the trivial case the same invariant calculation has two even generators, in degrees zero and two, and $`2g` odd generators. Each even generator allows every symmetric power and contributes $`1/(1-u)`. Each odd generator occurs at most once and contributes $`1-u` to the alternating sum. Their product is again $`(1-u)^{2g-2}` as a formal series. The agreement of Euler characteristics conceals very different cohomology groups.

*Figure 5. Two routes to an eigenvalue.*

A divisor of degree $`d` and a point $`x` determine both a divisor of degree $`d+1` and a line of degree $`d`. The two routes end at the same line because the tensor product of the invertible subsheaves of rational functions multiplies local generators. In the square, $`a_d` sends a divisor to its associated line and $`t_x` twists by $`\mathcal O(x)`.

Pull the desired eigenisomorphism around the square. Upstairs the operation simply appends the factor at $`x` to a symmetric product. Descending that operation requires control of the fibers of both vertical maps. Projective spaces in sufficiently high degree supply this control. A diagram that commutes on objects alone would provide no such descent.

# 6. Fourier transform of a flat line

A character of a finite abelian group is transformed into a function supported at one point of the dual group. Can this picture survive after a character is replaced by the multiplicative local system of Chapter 5? A calculation of the fiber of the proposed transform yields an apparent contradiction. At the one point where cohomology survives, it has total dimension $`2^{2g}`. We will see how a sheaf of length one can have that very fiber.

This chapter uses complex algebraic geometry. We first work with a single abelian variety, such as the Jacobian $`J` of $`X`. At the end we restore the degree and automorphism data lost in passing from the stack of all lines to $`J`.

## Three parameter spaces

Let $`A` be a complex abelian variety of dimension $`g`. Its dual $`\widehat A=\operatorname{Pic}^0 A` parametrizes algebraically trivial lines, with a rigidification at the identity understood for families. The normalized Poincaré bundle $`\mathcal P` on $`A\times\widehat A` presents the universal family. For the transform of a flat line we need a parameter carrying a connection as well.

A connection on a line $`L` is a $`\mathbb C`-linear operator $`\nabla:L\to L\otimes\Omega_A^1` satisfying

$$`\nabla(fs)=f\nabla s+s\otimes df.`

Its extension to forms uses the graded product rule. The resulting square is multiplication by a two-form called curvature. We require $`\nabla^2=0` and call such connections flat or integrable. In a frame $`e` write $`\nabla e=e\otimes\eta`. Changing to $`ue` adds $`du/u` to $`\eta`, and curvature is $`d\eta`. Unlike on a curve, a two-form on an abelian variety of dimension greater than one need not vanish by dimension alone.

Write $`A^\natural` for the algebraic moduli space of rigidified lines with integrable connection. We use the classical description reviewed in §10 of \[A-Schnell\]. It is a smooth commutative group with exact sequence

$$`0\longrightarrow H^0(A,\Omega_A^1) \longrightarrow A^\natural \longrightarrow\widehat A\longrightarrow 0.`

The left term is the additive vector group. In fact a flat line has trivial real first Chern class by curvature, and integral cohomology of a torus is torsion free. Thus its underlying line lies in $`\widehat A`. Two connections on that line differ by a global one-form. Every holomorphic one-form on $`A` is translation invariant, since its coefficients in an invariant frame are global functions, hence constant. It is therefore closed. Adding one to a flat connection preserves flatness, and an automorphism of the line is a constant so cannot change the one-form. The nontrivial existence and representability input here is the universal extension description, including the existence of a connection on each line in $`\widehat A`. Both outer groups have dimension $`g`, so $`A^\natural` has dimension $`2g`.

There is another parameter space

$$`\operatorname{Char}(A)= \operatorname{Hom}(H_1(A,\mathbb Z),\mathbb C^\times) \simeq(\mathbb C^\times)^{2g}.`

The last identification requires a basis. Taking horizontal sections identifies the complex analytic spaces underlying $`A^\natural` and $`\operatorname{Char}(A)` by rank-one Riemann–Hilbert. At the level of complex points the inverse tensors a local system with the holomorphic structure sheaf and uses the ordinary differential on that factor. Algebraization on the proper variety follows from GAGA, writing the connection as a splitting of the first jet sequence. We use the analytic comparison for these individual flat bundles. The algebraic transform below lives on $`A^\natural`.

*Example 6.1.* On $`A=\mathbb C/(\mathbb Z+\tau\mathbb Z)` with $`\operatorname{Im}\tau>0`, the connection $`d+c\,dz` on the trivial line has horizontal section $`\exp(-cz)` upstairs. Its monodromy pair is $`(e^{-c},e^{-c\tau})`. These two exponentials as functions on the affine $`c`-line already show why the analytic comparison is not an algebraic change of coordinates. A regular map from the affine line to the multiplicative group would be given by a unit in $`\mathbb C[c]`, necessarily constant.

## The kernel with its relative connection

Let $`\mathcal D_A` denote the sheaf of algebraic differential operators. A left $`\mathcal D_A`-module structure on a vector bundle amounts to a flat connection. Indeed vector fields act by covariant derivatives. Their commutation with functions gives the product rule, and the relation $`[\nabla_v,\nabla_w]=\nabla_{[v,w]}` is exactly zero curvature. These relations present the sheaf of differential operators in smooth local coordinates in characteristic zero. General coherent $`\mathcal D_A`-modules need not be vector bundles of finite rank over $`\mathcal O_A`.

On $`A\times A^\natural` use the projections $`p_1,p_2`. The pullback $`\mathcal P^\natural` of $`\mathcal P` carries a universal connection in the $`A` direction. For a left module $`M` form

$$`K_M=p_1^*M\otimes_{\mathcal O}\mathcal P^\natural`

with its relative connection. The relative de Rham complex $`\operatorname{DR}_{/A^\natural}(K_M)` has terms $`K_M\otimes\Omega^i_{/A^\natural}` in degrees $`i-g`, with differential induced by the connection. Relative differentials annihilate functions from the second factor. The complex therefore makes sense as a complex of $`p_2^{-1}\mathcal O_{A^\natural}`-modules, although its differentials need not be linear over functions of $`A`. Set

$$`\Phi_A(M)=Rp_{2*} \operatorname{DR}_{/A^\natural}(K_M).`

For a complex take the total complex with the usual differential signs. Our kernel uses the parameter itself, with no dual, and our de Rham convention places the structure sheaf in degree $`-g`. These choices will determine both inversion and shift in the answer.

*Theorem 6.2 (Laumon and Rothstein, imported).* The functor just described gives an equivalence

$$`D^b_{\mathrm{coh}}(\mathcal D_A) \xrightarrow{\ \sim\ } D^b_{\mathrm{coh}}(\mathcal O_{A^\natural}).`

Here the subscript requires coherent cohomology over the indicated sheaf of rings. See \[A-Laumon\], \[A-Rothstein\] and the formulation in Theorem 10.3 of \[A-Schnell\]. The theorem includes a substantial coherence assertion. A naive appeal to proper direct image of coherent structure modules would fail for general $`M` since coherence over $`\mathcal D_A` is a different condition.

If $`\xi` is a flat line, tensoring by $`\xi` translates the parameter. Indeed at $`z\in A^\natural` the new twisting line is $`\xi\otimes z`, and by the universal property with rigidification this identifies the entire kernel with its pullback under $`\operatorname{id}\times t_\xi`, where $`t_\xi(z)=\xi z`. Base change by this isomorphism gives

$$`\Phi_A(M\otimes \xi)\simeq t_\xi^*\Phi_A(M).`

It follows that support moves by $`\xi^{-1}`. The inverse appears because a pullback takes the inverse image of a support.

## Fiber calculation and a rigidity argument

For a flat line $`M` all terms in the relative complex are vector bundles. Derived restriction along the inclusion $`i_z` of a closed point gives

$$`Li_z^*\Phi_A(M)\simeq R\Gamma_{\mathrm{dR}}(A,M\otimes z)[g],`

where on the right the unshifted de Rham complex begins in degree zero. To justify base change, use a finite affine cover of $`A` and an affine neighborhood of $`z`. On the products of affine intersections with that neighborhood, each term has flat sections over the parameter ring because it is locally free on the product. The finite Čech total complex computes the relative pushforward there. Tensoring it with the residue field computes derived tensor and gives the analogous complex on the fiber. This proof needs linearity over the parameter ring alone.

*Lemma 6.3.* For a nontrivial rank-one complex local system on a real torus of dimension $`m` all cohomology vanishes. For the trivial system degree $`j` has dimension $`\binom mj`.

*Proof.* Choose circle factors with monodromies $`c_i`. A cellular cochain complex for each circle with those coefficients has two copies of $`\mathbb C` in degrees zero and one, with differential $`c_i-1` after a choice of orientation and frame. The character on the product is the external product of these characters. The tensor of the circle complexes computes cohomology by the product cell decomposition. If any $`c_i\ne1` the corresponding complex is contractible and so is the tensor product, using the contracting homotopy on that factor. Otherwise all differentials vanish and the basis in degree $`j` selects $`j` of the $`m` circles.

By de Rham comparison on the proper complex variety and the topology $`A^{\mathrm{an}}\simeq(S^1)^{2g}`, only $`z=M^{-1}` has a nonzero derived fiber. At that point the cohomological range is $`[-g,g]` with dimensions $`\binom{2g}{j+g}` in degree $`j`. To determine the object from this information we use full faithfulness as well.

*Lemma 6.4.* Suppose a nonzero bounded coherent complex $`C` on a complex variety is supported at a single closed point, has no negative self-extensions $`\operatorname{Hom}(C,C[i])` for $`i<0`, and has $`\operatorname{End}(C)=\mathbb C`. Then it is a shift of the residue field at that point.

*Proof.* If the lowest and highest cohomology degrees $`a,b` differ, there is a nonzero map $`H^b(C)\to H^a(C)`. Indeed a nonzero finite length module has a simple quotient and a nonzero socle, and both simple factors here are the same residue field. Compose the upper truncation projection, this map shifted by $`-b` and the lower truncation inclusion shifted as indicated,

$$`C\longrightarrow H^b(C)[-b] \longrightarrow H^a(C)[-b] \longrightarrow C[a-b].`

It acts nontrivially on degree $`b` cohomology, contradicting $`a-b<0`. Thus one finite length module remains. Every element of the maximal ideal acts nilpotently on it. These actions lie in the endomorphism field and must be zero. The module is therefore a vector space over the residue field. Its endomorphisms are all matrices, forcing dimension one.

*Proposition 6.5.* For a line $`M` with flat connection,

$$`\Phi_A(M)\simeq k_{M^{-1}}[-g],`

where $`k_z` denotes the one-dimensional skyscraper sheaf.

*Proof.* The derived fiber calculation detects the support of the bounded coherent transform. Locally at a point of nonzero cohomology, take the highest nonzero cohomology module. Its ordinary fiber survives in that same highest degree of the derived tensor by right exactness and Nakayama's lemma. Hence the support is precisely the indicated point. The module $`M` is in degree zero and has only scalar horizontal endomorphisms, so by Theorem 6.2 the other hypotheses of Lemma 6.4 hold. The residue field at a smooth point of dimension $`2g` has a Koszul resolution in degrees $`[-2g,0]` on local parameters. Restriction to that point kills every differential, leaving the top degree at zero. The computed top degree of our fiber is $`g`, giving shift $`[-g]`. This determines the isomorphism class without choosing a generator of the line.

Thus the multiplicity in the derived fiber measures exterior powers of conormal directions. Reading it as the length of the transformed sheaf would have produced $`2^{2g}` in place of one.

## How a Hecke translation acts on the kernel

Tensoring a flat line into the input translated the parameter. What operation on the parameter corresponds to translating the input on $`A` itself? Fix $`a\in A`, write $`t_a` for addition by $`a` and let $`P_a` denote the line on $`A^\natural` obtained by restricting $`\mathcal P^\natural` to $`\{a\}\times A^\natural`. Then

$$`\Phi_A(t_a^*M)\simeq\Phi_A(M)\otimes P_a^\vee.`

Here $`t_a^*` transports the differential operator action along the isomorphism. In the rank-one Hecke problem, identifying successive degree components with $`J` by subtracting multiples of $`p` turns the modification at $`x` into this translation with $`a=j_0(x)`.

*Proof.* First observe the relative connection identity

$$`(t_a\times\operatorname{id})^*\mathcal P^\natural \simeq\mathcal P^\natural\otimes p_2^*P_a.`

To see it, rigidify the translated family at zero by dividing by its restriction $`P_a` there. This family determines a morphism from $`A^\natural` to itself by representability. On complex points the morphism fixes every flat line class because translation on the connected torus is homotopic to the identity. Its action on characters is therefore trivial, and the extra constant line used in rigidification changes no monodromy. The parameter scheme is reduced and the target separated, so equality on closed points gives the identity morphism. The universal property yields the displayed isomorphism with connection, uniquely after the specified rigidification. In particular evaluating at $`-a` gives $`P_{-a}\simeq P_a^\vee`.

Change the variable of relative integration from $`y` to $`y+a`. The translated input becomes $`M` and the kernel becomes its translate by $`-a`. Apply the identity just proved and pull $`P_{-a}` out of the pushforward by the projection formula. This gives the asserted transformation rule. Repeating the argument for a sum $`a+b` gives the same isomorphism as performing both translations, because the normalized comparison of the universal families is unique. One may also let $`a` vary, using the identical representability argument over $`A\times A^\natural` and connections relative to the translation parameter.

As a sign check, take $`M` itself to be a rigidified flat line. Its translate is $`M` tensored with the constant line $`M_a` by the same rigidification argument. The transform formula tensors the skyscraper at $`M^{-1}` with the fiber of $`P_a^\vee` there. That fiber is $`(M^{-1}|_a)^\vee=M_a`, exactly as required. With the dual kernel both inversions in this calculation change together. Changing only one would already give the wrong line in the genus one example.

The equality is a comparison of functors with a fixed translating point. The moving-point eigen-isomorphism of Chapter 5 also compares transport as $`x` moves on the curve. For an individual rigidified flat line, multiplication of its horizontal local systems supplies that additional comparison directly. One should keep track of which directions carry connections in a family before inferring horizontality from a relative calculation.

## Returning to the curve and the stack

For $`A=J` choose $`p\in X` and put $`j_0(x)=\mathcal O_X(x-p)`. The period description of the Jacobian identifies the induced map $`H_1(X,\mathbb Z)\to H_1(J,\mathbb Z)` with the isomorphism onto the period lattice. In that description $`j_0` integrates differentials along paths from $`p`, and a closed path changes the integral by exactly its period vector. Equivalently on rank-one characters the correspondence follows from Chapter 5. A character of the lattice of $`J` gives a multiplicative line system by quotienting the trivial line on its universal cover by that character, with multiplication from addition of lifts and multiplication of fiber coordinates. Extend to all degrees by the splitting at $`p`. Conversely Theorem 5.2 restricts back to degree zero, giving the unique such character associated to a given line system on $`X`.

More precisely, for $`\mathcal A` of Chapter 5 we have

$$`j_0^*\mathcal A_0\simeq E\otimes E_p^\vee.`

The constant line corrects the rigidification. Proposition 6.5 transforms the connection of $`\mathcal A_0` to a shifted point on $`J^\natural`. Neither restricting to degree zero nor taking the rigidified variety is innocuous in a categorical statement. Chapter 2 gives, after choosing $`p`,

$$`\operatorname{Bun}_{\mathbb G_m} \simeq \mathbb Z\times J\times B\mathbb G_m.`

A sheaf on a disjoint union has a family of restrictions indexed by degrees. On the spectral side, quasi-coherent sheaves on $`B\mathbb G_m` are algebraic representations of $`\mathbb G_m`, or equivalently integer-graded vector spaces. This follows by expanding a coaction in powers of the coordinate $`t`. Coassociativity says that the coefficient at $`t^n` is itself of weight $`n`, and the counit says every vector is the sum of its finitely many such coefficients. Thus a spectral stabilizer is capable of seeing a full degree grading.

The spectral moduli problem has another feature invisible on the smooth variety $`J^\natural`. The tangent complex at a flat line of the derived stack of de Rham local systems is

$$`R\Gamma_{\mathrm{dR}}(X,\mathbb C)[1]`

by the adjoint formula in \[C-AG\], equation (10.9), since the torus acts trivially on its Lie algebra. Its cohomology in degrees $`-1,0,1` has dimensions $`1,2g,1`. The first records scalar automorphisms. The middle records ordinary deformation parameters. The last is a derived direction even though the classical space of rigidified connections is smooth. An obstruction space need not receive any nonzero obstruction classes for classical liftings.

One can see the last direction in the Betti model. The presentation of the surface group has $`2g` generators and one relation given by the product of commutators. In $`\mathbb G_m` this word is identically one. The ordinary fiber over one leaves the whole torus of parameters. In the derived fiber, resolve the point of the target by the two-term complex with differential multiplication by $`t-1`. Pullback makes that differential zero. An extra generator in degree $`-1` remains in the functions, dual to the positive tangent direction. This calculation explains why a redundant equation is not automatically disposable in a derived mapping problem.

The full torus statement uses the derived stack and the stack of all bundles, as discussed in \[C-AG\], §11.2.6. The nilpotent condition there reduces to the zero section because the nilpotent cone of a torus is zero. Theorem 6.2 is the abelian-variety component of that picture. Its proof alone would leave both the stabilizer factor on the automorphic side and the derived direction on the spectral side untreated. These corrections already appear in genus zero, when the Jacobian itself is a point.

## Problems on the transform

*Exercise 6.1.* In dimension one compute all the derived fiber dimensions of $`\Phi_A(M)` at $`M^{-1}` directly from local coordinates. Compare the ordinary fiber of its one nonzero cohomology sheaf.

*Hint.* Two parameters cut out a point of $`A^\natural`.

*Solution 6.1.* Write the parameters $`u,v` in the local ring $`R`. The Koszul resolution has terms $`R,R^2,R` in degrees $`-2,-1,0` with maps $`(-v,u)` and $`(u,v)`. Tensoring with the residue field makes both zero. Shifting by $`[-1]` gives dimensions $`1,2,1` in degrees $`-1,0,1`. The cohomology sheaf in degree one is already a residue field and its ordinary fiber has dimension one.

*Exercise 6.2.* For two distinct flat lines on $`A`, prove vanishing of all derived morphisms between them using Theorem 6.2. Compare with Lemma 6.3.

*Hint.* Compute the supports of the transforms and the monodromy of the internal Hom.

*Solution 6.2.* The inverse points are distinct, so the two transformed complexes have disjoint support. The derived sheaf Hom vanishes locally everywhere since at least one complex vanishes near any point. Taking derived global sections and using full faithfulness gives the asserted vanishing. In the local-system calculation the internal Hom is the nontrivial quotient character, whose cohomology vanishes in every degree by Lemma 6.3.

*Exercise 6.3.* Show that matching supports and ordinary dimensions of all derived fibers would not, on its own, suffice to prove Proposition 6.5.

*Hint.* Compare $`R/(u)` and $`R/(u^2)` on a smooth affine line with coordinate $`u`.

*Solution 6.3.* Both modules vanish away from zero. At zero their free resolutions have a single differential given by $`u` and $`u^2` respectively, both becoming zero after tensoring with the residue field. Both derived fibers have dimensions one in degrees $`-1` and zero. The modules have different lengths, and multiplication by $`u` gives a nonzero nilpotent endomorphism only on the second. Full faithfulness and the endomorphism calculation exclude such thickenings in our argument.

*Exercise 6.4.* On a genus zero curve compare the derived fiber of the constant relation map to $`\mathbb G_m` with the tangent calculation above. Identify what is lost if one works only with a set of isomorphism classes of flat lines.

*Hint.* There are no surface generators, but the two-cell of the sphere still occurs.

*Solution 6.4.* Take the derived intersection of two copies of the unit point over $`\mathbb G_m`. The pulled-back resolution has copies of $`\mathbb C` in degrees $`-1,0` and zero differential. Equivalently the functions have one exterior generator in degree $`-1`, contributing a tangent in degree one. Conjugation is trivial but quotienting by $`\mathbb G_m` retains an automorphism direction in degree $`-1` of the tangent. The ordinary set is one point and records neither. These dimensions agree with the shifted cohomology of the sphere, whose middle cohomology is zero.

*Figure 6. A transform in two directions.*

For a point $`a` of an abelian variety $`A`, translation by $`a` on $`A` acts on the Poincaré kernel by tensoring with its restriction over $`a`. The diagram displays the projections from the product with the space of line bundles with integrable connection. When changing variables to absorb the translation, record whether the point is $`a` or $`-a`. The sign comes from the inverse used in the change of variables.

# 7. Changing a bundle at one point

A line bundle $`L` has just one enlargement of the form $`L(x)` at a given point. If we enlarge a vector bundle of rank two by the same amount, the possible choices trace a projective line. Why should a local operation on bundles produce a space whose cohomology has the dimension of the standard representation? We will follow that projective line through six chapters. At first it records a choice of direction. Later it appears inside the fiber of a resolution, where its top cohomology detects a determinant.

Take $`X` smooth, connected and projective over $`\mathbb C`, with a closed point $`x`. Except in explicit counting examples, we work over this field throughout Part II. We use ordinary cohomology in the complex topology with complex coefficients. The sheaf calculations prepare the local geometry used also by the de Rham theory. No comparison between global categories of arbitrary sheaves and arbitrary differential modules is implicit.

## The direction of a pole

*Definition 7.1.* An upper elementary modification at $`x` is an injection $`E\hookrightarrow E'` of vector bundles whose cokernel is a skyscraper sheaf of length one at $`x`. The source $`E` is fixed. Two such injections agree as modifications if an isomorphism of their targets identifies the injections. We prescribe no basis of the cokernel.

This last choice matters. An automorphism of $`E'` fixing the injection is the identity on the complement of $`x`. Since the sheaf of endomorphisms is locally free on an integral curve, a section vanishing on a dense open vanishes globally. Thus a chosen source removes the automorphisms in this problem. If we subsequently let $`E` vary in a stack, its automorphisms will act on the space of choices.

Write $`E|_x` for the fiber, reserving the term stalk for the module over the local ring. Let $`T_xX` be the one-dimensional tangent space. We use $`\mathbb P(V)` for lines in $`V`.

*Proposition 7.2.* The space of upper elementary modifications of $`E` at $`x` is canonically $`\mathbb P(E|_x)`. Its universal quotient of length one has fiber over a line $`\ell` equal to $`\ell\otimes T_xX`.

*Proof.* Regard $`E'` as a subsheaf of the meromorphic sections of $`E`, using the given injection to identify generic fibers. The ideal of $`x` kills the quotient, so

$$`E\subset E'\subset E(x).`

The quotient $`E(x)/E` is supported at $`x`. In a coordinate $`t`, a principal part $`v/t` has coefficient $`v` in the fiber of $`E`. Replacing $`t` by $`u=at+O(t^2)` multiplies the coefficient by $`a` while $`\partial/\partial u` changes by $`a^{-1}`. The tensor $`v\otimes\partial/\partial t` is intrinsic. This identifies the quotient with the skyscraper having fiber $`E|_x\otimes T_xX`.

Take the inverse image of any line in this fiber. Locally choose a frame $`e_1,\dots,e_n` with $`e_1` spanning the indicated direction at $`x`. The inverse image has a free basis

$$`t^{-1}e_1,\ e_2,\ldots,e_n .`

It is a bundle. Conversely each modification gives such a line and taking the inverse image recovers the original injection. Tensoring by a fixed one-dimensional space induces a canonical bijection on lines.

To see the space rather than only its points, carry out the inverse image construction with the tautological subbundle on $`\mathbb P(E|_x)`. The frame argument works on charts where that subbundle is a direct summand. For a family whose quotient on the fixed graph is a line bundle, the induced map to the principal parts is injective on fibers, hence locally a split injection of vector bundles on the base. Its image classifies the family. This proves the assertion with its universal quotient.

The tangent factor disappears on projectivizing. It reappears whenever one asks for a vector in the quotient. Choosing a basis of the quotient would give a multiplicative torsor, changing even the compactness of the parameter space.

## From one direction to several

*Proposition 7.3.* Modifications satisfying $`E\subset E'\subset E(x)` with quotient of length $`r` form the ordinary Grassmannian $`\operatorname{Gr}(r,E|_x)` of $`r`-planes. It is empty for $`r>n`, has dimension $`r(n-r)` for $`0\leq r\leq n`, and

$$`\det E' \simeq (\det E)(rx).`

*Proof.* The preceding inverse image argument applies to an $`r`-plane, using $`t^{-1}e_i` for the first $`r` basis vectors. Wedge them all and compare the resulting line of meromorphic sections with the original determinant. The factor is $`t^{-r}`. A chart of the parameter space near a plane $`U` is the space of graphs of maps from $`U` to a chosen complement. This has dimension $`r(n-r)`, and a subspace of dimension $`r>n` cannot occur.

For $`r=n` there is just one modification, the twist by $`x`. By contrast, two consecutive elementary modifications of a rank-two bundle need not yield this twist. One can choose the same polar direction twice and reach a bundle generated locally by $`t^{-2}e_1,e_2`. Its quotient has length two but is not killed by $`t`. Length alone loses the distinction between the two procedures.

An elementary lower modification of $`E` is a subsheaf with a length-one quotient. The quotient map factors through $`E|_x`. Its kernel determines a hyperplane there, giving $`\mathbb P((E|_x)^*)`. Taking dual bundles interchanges the two operations. The local matrix of an upper injection is diagonal with one entry $`t` and the others $`1` in suitable frames. Dualizing transposes this matrix and reverses the arrow, exhibiting the lower injection into the dual source.

## A family with a jump

Set $`X=\mathbb P^1` and $`E=\mathcal O\oplus\mathcal O(1)`. Think of the fiber of the second summand as a distinguished line $`D`. As the polar direction varies, there are only two isomorphism types of targets.

For direction $`D`, the second summand grows and the target is $`\mathcal O\oplus\mathcal O(2)`. Every other direction is a graph from the first summand at $`x` to the second. Evaluation of global sections of $`\mathcal O(1)` at $`x` is surjective. Consequently a triangular automorphism of $`E` carries the first summand at $`x` onto any such graph. Functoriality of inverse images identifies all their targets up to isomorphism with $`\mathcal O(1)\oplus\mathcal O(1)`. The two types are distinct. After twisting by $`-2`, only the first type has a nonzero global section.

This example separates three questions. How many modifications are there? What are the possible targets up to isomorphism? Which locus of modifications gives each target? The answers are a projective line, two types, and a closed point with its affine complement. A function on isomorphism classes sees the first question only through multiplicities. A sheaf on the stack can also vary along families and carry equivariance.

Over $`\mathbb F_q` the same argument gives a numerical test at a rational $`x`. On functions $`f` on bundle classes, take an unnormalized operator summing over all upper elementary modifications of the specified source. Then

$$`\begin{aligned} (T_xf)(E) &= f(\mathcal O\oplus\mathcal O(2)) \\ &\quad +q f(\mathcal O(1)^{\oplus 2}). \end{aligned}`

Each of the $`q` graph directions is a distinct modification even though the targets are isomorphic. One should not divide the sum by the automorphism count of the target. The fiber being counted fixes the source and already quotients by isomorphisms of injections. A second division would change the correspondence.

## The global correspondence

Let $`\mathcal H_r` classify tuples $`(x,E,E',i)` as in Proposition 7.3, with quotient locally free of rank $`r` on the graph of $`x` in families. Write $`\operatorname{Bun}_n` for the stack of rank $`n` bundles. There are maps

$$`\begin{aligned} p:\mathcal H_r&\longrightarrow X\times\operatorname{Bun}_n,\\ (x,E,E',i)&\longmapsto(x,E),\\ q:\mathcal H_r&\longrightarrow\operatorname{Bun}_n,\\ (x,E,E',i)&\longmapsto E'. \end{aligned}`

Here $`q` denotes a morphism, unrelated to the previous field size. Pull the universal bundle on $`X\times\operatorname{Bun}_n` back to a test family with a section $`x`. The relative Grassmannian of the resulting rank $`n` bundle represents the base change of $`p`. Thus $`p` is representable, smooth and proper. The map remembering $`(x,E')` is also a relative Grassmannian, now of rank $`r` quotients. Both descriptions permit base change to any chosen source or target.

On constructible complexes in the classical topology, the convention for the elementary geometric operator is

$$`H_r(F)=Rp_! q^*F\,[r(n-r)] .`

For this formula one may work on finite type charts and use descent. We remove the shift from the moving curve coordinate, so local systems on that coordinate will appear in ordinary degree zero. The properness just established allows $`Rp_*` in place of $`Rp_!`. The normalization agrees with the relative dimension in \[B-FGV, §1\], where the smaller bundle is the output variable. Other directions for the correspondence change which translation evaluates the input.

The fiber at $`(x,E)` is the cohomology of the Grassmannian with coefficients pulled back from the varying target, shifted as indicated. For $`n=2`, $`r=1` and constant input in degree zero the fiber has a copy of $`\mathbb C` in each of degrees $`-1,1`. Indeed the two cells of the projective line give cohomology in degrees $`0,2`, and our convention is $`H^i(K[d])=H^{i+d}(K)`. The dimension is two, but erasing the degrees would erase an important sign in the symmetry of the tensor product.

## Changing two distinct points

*Lemma 7.4.* Fix $`x\ne y`. The two orders of a pair of elementary upper modifications, one at each point, are canonically interchangeable.

*Proof.* A final bundle together with the composite injection has quotient supported on the disjoint union of the two points. Its decomposition into the two skyscraper summands is canonical, by restriction to the respective open complements and extension by zero. The inverse image of the first summand reconstructs the intermediate bundle in one order. Taking the other summand gives the opposite order. These operations are inverse, preserve the injection and commute with base change while the graphs remain disjoint.

With three distinct points all orders give the same comparison, since each initial segment is reconstructed from the sum of the corresponding summands. At a repeated point there is no such splitting by support. This is where a simple permutation of modifications gives way to a much more interesting symmetry of sheaves.

## Exercises

*Exercise 7.1.* Determine the tangent space of the space of elementary modifications at a line $`\ell`. Give a description which does not use a complementary subspace.

*Hint.* Lift a vector in $`\ell` over the dual numbers and measure the ambiguity in its first derivative.

*Exercise 7.2.* Over the projective line, replace $`\mathcal O(1)` in the jumping example by $`\mathcal O(m)` with $`m\geq 0`. Determine precisely when the two target types become isomorphic.

*Hint.* Twist the targets until the largest degree is zero.

*Exercise 7.3.* Over $`\mathbb F_q`, show that the number of rank $`r` modifications of Proposition 7.3 satisfies a recurrence obtained by fixing a hyperplane. Find the number for $`n=4,r=2`.

*Hint.* For a plane not in the hyperplane, fix its intersection first.

*Exercise 7.4.* Write $`a_x(E)=E(x)`. At a fixed point show that the normalized operator for $`r=n` is invertible and commutes with all the $`H_{r,x}`. Decide whether a nonzero complex supported in only finitely many degrees of bundles can satisfy $`H_{n,x}F\simeq D\otimes F` for a one-dimensional vector space $`D`.

*Hint.* Keep cohomological degree separate from the degree of a determinant line bundle.

## Solutions

*Solution 7.1.* Put $`V=E|_x`. In a deformation of the line choose lifts $`v+\epsilon w` of $`v\in\ell` with $`\epsilon^2=0`. Two lifts differ by $`\epsilon` times an element of $`\ell`, so $`v\mapsto w\bmod\ell` defines a linear map $`\ell\to V/\ell`. Conversely lift such a map linearly into $`V` and form the span of the lifted vectors. Changing the lift adds a multiple of $`\epsilon v` to a generator, which preserves the span. The tangent space is $`\operatorname{Hom}(\ell,V/\ell)`. Tensoring both spaces by $`T_xX` leaves this Hom space canonically unchanged.

*Solution 7.2.* Evaluation of $`\mathcal O(m)` is surjective for all these $`m`, so the two displayed types become $`\mathcal O\oplus\mathcal O(m+1)` and $`\mathcal O(1)\oplus\mathcal O(m)`. For $`m>0`, twisting by $`-(m+1)` gives a section only in the first case. For $`m=0` interchanging the summands gives an isomorphism. In this last case the chosen line in the source no longer has intrinsic significance.

*Solution 7.3.* Denote the count by $`N(n,r)`, with value zero outside $`0\le r\le n` and $`N(n,0)=1`. For $`1\le r\le n` the planes in the hyperplane contribute $`N(n-1,r)`. Every remaining plane meets the hyperplane in an $`(r-1)`-plane $`W`. Modulo $`W` we need a line transverse to the quotient hyperplane. Fixing last coordinate $`1` gives $`q^{n-r}` choices. Hence

$$`N(n,r)=N(n-1,r)+q^{n-r}N(n-1,r-1).`

Lines and hyperplanes in dimension three both number $`1+q+q^2`. Thus the answer is $`(1+q^2)(1+q+q^2)`. Its value at $`q=1` formally counts coordinate two-planes, a useful check on the recurrence.

*Solution 7.4.* The correspondence for $`r=n` has one point over each fixed source with target $`a_x(E)` and relative dimension zero. Its operator is $`a_x^*`, with inverse pullback by twisting by $`-x`. Tensoring the entire injection with $`\mathcal O(x)` identifies modification spaces before and after translation, commuting with both projections. Base change gives the commutation of operators. If $`F` is nonzero in degree $`d` of bundles, the equation forces nonvanishing in degree $`d+n` and, by the inverse translation, in degree $`d-n`. Iteration contradicts finite support in bundle degrees for $`n>0`.

*Figure 7. The middle bundle is part of the data.*

Take $`E` of rank two and choose $`E''=E(x)`. Then $`E''/E` is a two-dimensional vector space supported at $`x`. A bundle $`E'` strictly between the endpoints and one step from each corresponds to a line in this quotient. Three choices are drawn. They exhaust the possibilities over the field of two elements, while over the complex numbers they belong to an entire projective line.

In a twofold convolution the map to the outer endpoints forgets the middle bundle. Over this particular pair it therefore has a positive-dimensional fiber. With quotient a cyclic module of length two the only intermediate submodule is its maximal ideal. The same map now has a one-point fiber. Dimension can change even at fixed total length.

# 8. The affine Grassmannian

If we allow a pole of arbitrary order, how much of the local problem remains finite dimensional? A rank-two bundle gives a reassuring answer. After a common twist, its possible local positions are indexed by a single nonnegative integer. Yet the space at one position of index two already has a singular closure. The first task is to build a space where that sentence has a meaning.

## A lattice with a remembered frame

Fix a parameter $`t` at $`x` and put $`O=\mathbb C[[t]]`, $`K=\mathbb C((t))` and $`L_0=O^n`. A lattice in $`K^n` is a finitely generated $`O`-submodule spanning $`K^n` over $`K`. It is free of rank $`n`, by the structure theorem over the discrete valuation ring $`O`. Bounds on denominators of a basis and its inverse give, for sufficiently large $`N`,

$$`t^N L_0\subset L\subset t^{-N}L_0.`

Conversely any $`O`-submodule between these bounds is a lattice. It spans by the lower bound and is finitely generated by Noetherianity.

*Definition 8.1.* The affine Grassmannian of $`\operatorname{GL}_n` parametrizes lattices, with their embeddings in the reference meromorphic vector space. At the level of complex points,

$$`\operatorname{Gr}_n(\mathbb C) =\operatorname{GL}_n(K)/\operatorname{GL}_n(O).`

Indeed a basis of a lattice gives the columns of an invertible matrix over $`K`, with the ambiguity of right multiplication by an integral change of basis. Left multiplication by an integral matrix changes the original frame. We have not divided out by that second action.

After a formal trivialization of $`E` at $`x`, a bundle $`E'` identified with $`E` off $`x` determines such a lattice. Conversely, for a chosen bound, view $`L/t^NL_0` as a submodule of the principal parts in $`E(Nx)/E(-Nx)`. This quotient depends on a finite jet at $`x`, so the formal frame suffices. Pull the submodule back to $`E(Nx)`. The result is torsion free and hence locally free on the smooth curve, agrees with $`E` away from $`x`, and has the given completion. Enlarging the bound gives the same subsheaf of meromorphic sections by taking inverse images twice.

For a general group $`G` one uses a torsor on the formal disc identified with the trivial torsor on the punctured disc. Beauville–Laszlo gluing identifies this description with bundles trivialized away from the point, including in families \[B-Z, Theorems 1.4.2–1.4.3\]. A trivialization of the initial bundle on the disc similarly allows a local change of any fixed bundle. The theorem supplies descent which an argument on closed points alone cannot supply.

## Finite projective models and their limit

Put $`W_N=t^{-N}L_0/t^NL_0` and let $`T` be the nilpotent linear endomorphism induced by $`t`. Subspaces $`U` of dimension $`b` in $`W_N` give lattices precisely when $`T(U)\subset U`. Indeed stability under $`t` implies stability under formal series since $`T^{2N}=0`. On the ordinary Grassmannian of $`b`-planes the condition says that the composite

$$`\mathcal U\longrightarrow W_N\otimes\mathcal O \xrightarrow{T} W_N\otimes\mathcal O \longrightarrow\mathcal Q`

vanishes, where $`\mathcal U` and $`\mathcal Q` are the universal subbundle and quotient. This is closed. Every fixed bound thus gives a finite union of projective schemes, often quite far from projective spaces themselves.

On passing to $`N+1`, require containment of the old lower bound and inclusion in the old upper bound. Both incidence conditions are closed. They identify the old stage with a closed subspace of the next stage, increasing $`b` by $`n`. This describes the ind-projective presentation used for constructible sheaves. The integer

$$`d=b-nN`

is unchanged and measures the gain of degree. It is locally constant, since rank is locally constant for a vector bundle. Each sheaf used in the ordinary Satake category below has support in one finite stage.

Retaining infinitesimal families can affect the answer. For $`n=1`, the lattices over $`\mathbb C` are just $`t^aO` for $`a\in\mathbb Z`. Over $`R=\mathbb C[\epsilon]/(\epsilon^2)` the unit $`1+\epsilon t^{-1}` of $`R((t))` has inverse $`1-\epsilon t^{-1}`. Its lattice reduces to $`O` but differs from $`R[[t]]`, since its generator has a genuine polar coefficient. This explains why the statement that the torus Grassmannian is discrete should refer to its reduction \[B-Z, Example 1.3.12\]. Ordinary constructible sheaves see that reduction.

## Relative position and its order

*Proposition 8.2.* Every lattice is carried by an element of $`\operatorname{GL}_n(O)` to exactly one lattice of the form

$$`L_\lambda=\bigoplus_{i=1}^n t^{-\lambda_i}Oe_i, \qquad \lambda_1\ge\cdots\ge\lambda_n,`

where uniqueness refers to the integer tuple. Moreover $`d=\sum_i\lambda_i`.

*Proof.* Multiply a matrix of generators by $`t^N` to make it integral. Move an entry of least valuation to the top left and absorb its unit. This entry divides all the others, so integral row and column operations clear its column and row. All entries of the remaining block are still divisible by the chosen power of $`t`. Iterating gives nondecreasing diagonal valuations. Subtract $`N` and change sign to obtain the displayed integers. The right operations preserve the lattice and the left ones change its frame.

For uniqueness observe that the fractional ideal generated by the $`j`-rowed minors is unchanged by both operations. The minors after multiplication are integral linear combinations of the original ones by Cauchy–Binet, and the reverse inclusion follows by applying the inverses. On this diagonal the valuation of the ideal is $`-\sum_{i\le j}\lambda_i`. Consecutive differences recover all entries. Finally the dimension of $`L_\lambda/t^NL_0` is $`\sum_i(N+\lambda_i)` for a valid bound, giving the degree formula.

Write $`\operatorname{Gr}^{\lambda}` for the orbit and $`\operatorname{Gr}^{\le\lambda}` for its reduced closure, the Schubert variety. If $`\mu,\lambda` have the same total, write $`\mu\le\lambda` when all initial sums of $`\mu` are at most the corresponding sums of $`\lambda`. This partial order is called dominance. The sign in $`t^{-\lambda_i}` is deliberate. The orbit $`(1,0,\ldots,0)` enlarges the reference bundle.

*Theorem 8.3.* The orbit of $`\mu` occurs in $`\operatorname{Gr}^{\le\lambda}` exactly when $`\mu\le\lambda`.

*Proof.* For the necessity, the total is locally constant. For each $`j` impose

$$`\bigwedge^j L\ \subset\ t^{-(\lambda_1+\cdots+\lambda_j)} \bigwedge^j L_0 .`

This condition is closed on a bounded stage. Locally lift a frame of the universal subspace to Laurent polynomials and include generators of $`t^NL_0`. Vanishing of the finitely many disallowed polar coefficients of their wedges is a system of polynomial equations. It holds throughout the orbit by the minors calculation. Testing it on $`L_\mu` gives the inequalities.

For sufficiency first consider two entries $`a,b` with $`a-b\ge2`. Use the two columns of

$$`\begin{pmatrix} t^{-(a-1)}&s t^{-a}\\ 0&t^{-(b+1)} \end{pmatrix}`

and leave the other directions unchanged. The determinant has valuation $`-a-b`. The least valuation of an entry is $`-a` for $`s\ne0`, and $`-(a-1)` at $`s=0`. This gives a specialization from $`(a,b)` to $`(a-1,b+1)`. It is a family of lattices, since the matrix and its inverse have uniform bounds and the quotient by a sufficiently deep lower bound has constant rank. More explicitly, the images of finitely many $`t`-multiples of the columns in $`W_N` have constant span dimension by the determinant calculation, so form a subbundle.

To reach a prescribed $`\mu<\lambda`, choose the first index $`i` where the tuples differ and the first later $`j` with $`\lambda_j<\mu_j`. Such a $`j` exists by equality of totals. Then

$$`\lambda_i>\mu_i\ge\mu_j>\lambda_j.`

Transfer one unit from $`i` to $`j`. The initial surpluses from $`i` through $`j-1` were all at least one, so dominance over $`\mu` persists. Sorting into decreasing order can only increase initial sums. The sum of squares drops by $`2(\lambda_i-\lambda_j-1)>0`. This nonnegative integer cannot drop indefinitely. Unless the target is reached another move is possible, proving termination. Each move is a specialization, and orbit closures are invariant under the integral group. Transitivity of closure finishes the proof.

## Counting the parameters of an orbit

Let $`g` be an integral invertible matrix. The condition $`g L_\lambda\subset L_\lambda` reads

$$`\operatorname{val}(g_{ij})\ge \max(0,\lambda_j-\lambda_i).`

Inclusion implies equality because the determinant is a unit. Work modulo $`t^m` for $`m>\lambda_1-\lambda_n`, so the principal congruence subgroup acts trivially on the orbit. The stabilizer inside this jet group is the open invertible locus in a linear subspace with the displayed coefficient restrictions. The jet group itself is open in a vector space of dimension $`mn^2`. The difference of dimensions gives

$$`\dim\operatorname{Gr}^{\lambda} = \sum_{i<j}(\lambda_i-\lambda_j).`

For $`\lambda` consisting of $`r` ones and $`n-r` zeros this recovers $`r(n-r)`, consistent with Chapter 7. Adding a constant to every entry does not change the dimension. It translates the lattice by a scalar and shifts its determinant component.

For rank two consider the closure of $`(2,0)`. Its boundary consists of the point $`(1,1)`. In the region $`L_0\subset L\subset t^{-2}L_0` our quotient plane lives in the space of principal parts of orders two and one. Near the point $`L=t^{-1}L_0`, write it as a graph $`(Av,v)` using the coefficients in this order. Stability under $`t` requires $`(0,Av)` to lie in the graph, hence $`A^2=0`. On the reduction this means trace and determinant zero by Cayley–Hamilton and nilpotence. Writing the trace-zero matrix with rows $`(z,u)` and $`(v,-z)` gives the surface

$$`z^2+uv=0 .`

The boundary is the vertex $`0`, where all first derivatives vanish. The orbit dimension two thus conceals a genuine singularity of its closure. When we count cohomology on Schubert varieties, the choice of coefficient complex will matter.

## Exercises

*Exercise 8.1.* A lattice in $`K^3` has basis matrix

$$`\begin{pmatrix} t^{-1}&t^{-3}&0\\ 0&1&0\\ 0&0&t^2 \end{pmatrix}.`

Compute its relative position, degree and orbit dimension. Check whether it contains $`L_0`.

*Hint.* A large pole in an off-diagonal entry affects more than one elementary divisor.

*Exercise 8.2.* Give two incomparable dominant tuples of length four, all entries nonnegative, with equal total. Prove that the two corresponding Schubert varieties nevertheless intersect.

*Hint.* Look for a tuple less concentrated than both.

*Exercise 8.3.* Prove that any two complex lattices of equal degree belong to the same connected component of the affine Grassmannian.

*Hint.* Redistribute until no entries differ by two. Explain why an orbit itself is connected.

*Exercise 8.4.* In the rank-two surface chart above, show that every nonzero matrix $`A` has a unique line $`\ell` satisfying

$$`\operatorname{im} A\subset \ell\subset \ker A.`

Describe the variety obtained by remembering $`\ell`, even at zero.

*Hint.* Fix the line before choosing the matrix.

## Solutions

*Solution 8.1.* The minimum valuations of the minors of sizes $`1,2,3` are $`-3,-1,1`. For the second size the upper left block has valuation $`-1` and the product $`t^{-3}t^2` has the same valuation. Taking negative consecutive differences gives $`(3,-2,-2)`. Its degree is $`-1`, and its orbit dimension is $`5+5+0=10`. It cannot contain $`L_0` because an enlargement has nonnegative degree. In fact each negative entry obstructs containment.

*Solution 8.2.* Take $`(4,1,1,0)` and $`(3,3,0,0)`. The first initial sums are $`4>3`, while the second are $`5<6`. Both dominate $`(2,2,1,1)`, so both closures contain its orbit by Theorem 8.3. The two initial inequalities also show that neither closure contains the other.

*Solution 8.3.* Whenever the largest and smallest entries differ by at least two, transfer one unit between them as in the proof of Theorem 8.3. The terminal tuple has entries $`a,a+1` with multiplicities uniquely determined by Euclidean division $`d=na+r`, $`0\le r<n`. Each orbit is connected because the acting jet group is a nonempty Zariski open in affine space and hence irreducible, and its image is the orbit. The two orbit closures are connected and intersect the same terminal orbit. Their union connects the two points. Since degree is locally constant, it classifies components here.

*Solution 8.4.* For nonzero square-zero $`A` in dimension two, the image has dimension one and equals the kernel. At zero every line qualifies. For a fixed line in $`V=\mathbb C^2`, the allowed matrices are precisely the composites through maps $`V/\ell\to\ell`. They form the total space of the line bundle $`\operatorname{Hom}(V/\ell,\ell)` over $`\mathbb P(V)`. This is the cotangent bundle by the dual of the tangent calculation in Exercise 7.1. The projection to matrices is proper, being a closed incidence condition in the product with a projective line. The source is smooth and the map is an isomorphism away from zero, with the zero section contracted. We will meet this resolution again through a chain of two modifications.

*Figure 8. A closure order with two branches.*

Fix total pole order six in rank four and take only nonnegative dominant tuples. An edge descends to a smaller tuple in dominance order. The diagram gives the full interval between $`(4,2,0,0)` and $`(3,2,1,0)`. To check completeness, the last coordinate must vanish by the third partial sum. The first coordinate is three or four and the first two sum to five or six. These four choices give the four vertices.

A total ordering by a numerical statistic could hide a pair of incomparable relative positions. The two middle tuples even have equal orbit dimension. Using $`\sum_{i<j}(\lambda_i-\lambda_j)` gives twelve for each, fourteen at the top and ten at the bottom. The partial sums, not just dimension, govern specialization.

# 9. Which group acts on the eigenvalue?

The groups $`\operatorname{SL}_2` and $`\operatorname{PGL}_2` have isomorphic complex Lie algebras. Only one of their affine Grassmannians has a one-dimensional orbit. The lost information is integral. To recover it we must know which maps from the multiplicative group actually land in a given torus, and which characters are trivial on a central subgroup.

## A perfect pairing and a reflection

Let $`G` be connected reductive over $`\mathbb C`. Choose a maximal torus $`T` and a Borel subgroup $`B` containing it. The two free abelian groups

$$`\begin{aligned} X^*(T)&=\operatorname{Hom}(T,\mathbb G_m),\\ X_*(T)&=\operatorname{Hom}(\mathbb G_m,T) \end{aligned}`

consist of algebraic group maps. Define $`\langle\chi,\lambda\rangle` by the equality $`\chi(\lambda(z))=z^{\langle\chi,\lambda\rangle}`. Splitting $`T` into multiplicative factors makes this the integer dot product. In particular the pairing is perfect before extending scalars. For a torus the exponents of Laurent monomials describe its characters. Indeed a unit in the Laurent polynomial ring is a scalar times a monomial, and a group homomorphism must take the identity to $`1`.

The nonzero weights of the adjoint action of $`T` on $`\mathfrak g` form the roots $`\Phi`. Each $`\alpha` has a corresponding coroot $`\alpha^\vee\in X_*(T)` from the rank-one root subgroup construction. We use the standard structure theorem that the resulting reflection on characters is

$$`s_\alpha(\chi)=\chi-\langle\chi,\alpha^\vee\rangle\alpha, \qquad \langle\alpha,\alpha^\vee\rangle=2.`

The positive roots are those in the Lie algebra of $`B`. A dominant coweight $`\lambda` pairs nonnegatively with each simple positive root. The dominant coweights form a monoid, usually with infinitely many elements.

*Definition 9.1.* The dual group $`\check G` is the connected complex reductive group with based root datum obtained by interchanging characters and cocharacters, roots and coroots, and their simple systems. The classification of connected reductive groups by root data supplies existence and uniqueness up to isomorphism. Once compatible pinnings are fixed, the based identification lifts uniquely to a pinned isomorphism. A pinning adds a chosen nonzero vector in each simple root space to the torus and Borel.

Why should this operation be relevant? The local modification of position $`\lambda` uses the loop $`\lambda(t^{-1})`. Highest weights of algebraic representations are characters, and we want one representation for each such dominant position. Duality supplies the character lattice and the dominant chamber. There is still a choice of roots along each reflection direction. It will be detected by the lower positions allowed when two modifications coalesce.

## Orbit labels for an arbitrary group

Write $`LG` and $`L^+G` for the loop and positive loop groups, with points over a complex algebra $`R` given by $`G(R((t)))` and $`G(R[[t]])`. The affine Grassmannian $`\operatorname{Gr}_G` is their quotient sheaf for faithfully flat descent, with $`L^+G` acting on the left after forming right cosets. A list of orbit facts used below comes from \[B-Z, §§1.3, 2.1\]. We import them for general $`G`.

*Theorem 9.2 (Cartan decomposition and closure).* The $`L^+G`-orbits of complex points are indexed by dominant coweights. Use $`t^{-\lambda}=\lambda(t^{-1})` as representative and write the orbit as $`\operatorname{Gr}^{\lambda}`. Its closure contains $`\operatorname{Gr}^{\mu}` precisely if $`\lambda-\mu` is a nonnegative integral sum of simple coroots. Moreover

$$`\begin{aligned} 2\rho &= \sum_{\alpha>0}\alpha,\\ d_\lambda&=\dim\operatorname{Gr}^{\lambda} =\langle 2\rho,\lambda\rangle ,\\ \pi_0(\operatorname{Gr}_G)&\simeq X_*(T)/\mathbb Z\Phi^\vee . \end{aligned}`

We identify the component of our orbit with the class of $`\lambda`. Sources using $`t^\lambda` relabel its dominant position by $`-w_0\lambda`, where $`w_0` is the longest Weyl element. This permutes simple coroots under $`-w_0`, preserves the dimension, and negates the conventional lattice class on components. We make the same change of labels on representations when comparing Satake functors.

The formula for dimension can be read off in the tangent space to the orbit. An infinitesimal element of the stabilizer lies in

$$`\mathfrak g[[t]]\cap \operatorname{Ad}(t^{-\lambda})\mathfrak g[[t]].`

The torus part incurs no restriction. A root direction $`\beta` in the second space starts at exponent $`-\langle\beta,\lambda\rangle`. A negative root $`-\alpha` therefore costs $`\langle\alpha,\lambda\rangle` coefficients, and a positive root costs none. Summing gives $`d_\lambda`. Passing to a sufficiently large jet quotient justifies this dimension count in characteristic zero. This argument computes the dimension once the orbit is specified. It does not classify the orbits or prove their closure relations.

For $`\operatorname{GL}_n` the simple coroots are $`e_i-e_{i+1}`, where $`e_i` now denotes a coordinate cocharacter. If $`v` has sum zero, its unique expansion in these coroots is

$$`v=\sum_{i=1}^{n-1}(v_1+\cdots+v_i)(e_i-e_{i+1}).`

Thus the inequalities of Chapter 8 already record the positive coroot monoid. The determinant component survives because the coroot differences have sum zero. The dual group is again $`\operatorname{GL}_n`. This convenient coincidence hides the distinction between the lattices.

## Two rank-one groups

For $`\operatorname{SL}_2` use the torus $`\operatorname{diag}(z,z^{-1})`. Put $`\chi(z)=z` in this coordinate and let $`\eta` be the parametrization. Conjugating the upper off-diagonal entry multiplies it by $`z^2`, so the positive root is $`2\chi` and the coroot is $`\eta`. The dominant positions $`m\eta` for $`m\ge0` have dimension $`2m` and form a single component. In particular a one-dimensional orbit is impossible.

In $`\operatorname{PGL}_2` parametrize the torus by the class of $`\operatorname{diag}(u,1)`. Write its coordinate as $`\xi` and the parametrization as $`\nu`. The image of the first torus has $`u=z^2`. The positive root here is $`\xi` and the coroot is $`2\nu`. Thus there are two components, parity of $`m` for $`m\nu`, and the smallest nonzero position has dimension one. Its orbit is a projective line. For instance, projectivizing lattices identifies the complex points with homothety classes of rank-two lattices. Among representatives of position difference one there is a unique scale giving the elementary modification of $`L_0`.

Exchanging the two root data gives

$$`\begin{aligned} (\operatorname{SL}_2)^\vee&=\operatorname{PGL}_2,\\ (\operatorname{PGL}_2)^\vee&=\operatorname{SL}_2 . \end{aligned}`

Here $`\vee` means the same dual group as the check accent. A representation $`\operatorname{Sym}^m\mathbb C^2` of $`\operatorname{SL}_2` descends to $`\operatorname{PGL}_2` precisely when $`m` is even, since $`-I` acts by $`(-1)^m`. Hence the smallest nontrivial representation expected for the $`\operatorname{SL}_2` Grassmannian has dimension three. For the $`\operatorname{PGL}_2` Grassmannian it has dimension two. The difference between these predictions will be verified geometrically in Chapter 10.

A related global check concerns a projective bundle obtained from a rank-two bundle $`E`. Tensoring by a line bundle $`M` does not affect the projectivization, but changes the degree by $`2\deg M`. The parity of the degree is independent of such a choice. An elementary modification interchanges the parities. This is the global shadow of the second component calculation.

## A parity that controls symmetry

*Lemma 9.3.* The formula $`\epsilon(\lambda)=d_\lambda\bmod 2` extends to a homomorphism from the component group of $`\operatorname{Gr}_G` to $`\mathbb Z/2`. If $`\mu<\lambda`, the codimension of the smaller orbit inside the larger closure is positive and even.

*Proof.* Reflection in a simple root $`\alpha_i` permutes the positive roots other than $`\alpha_i` and takes it to its negative. Indeed a positive root different from $`\alpha_i` has a positive coefficient at another simple root, unchanged under this reflection, so its image cannot be negative. Comparing $`s_i(2\rho)=2\rho-2\alpha_i` with the reflection formula gives

$$`\langle 2\rho,\alpha_i^\vee\rangle=2.`

Pairing with $`2\rho` thus kills the coroot lattice modulo two. For a strict drop $`\lambda-\mu=\sum_i a_i\alpha_i^\vee` the difference of dimensions is $`2\sum_i a_i>0`.

There is a useful dual interpretation. The character $`2\rho` of $`T` is a cocharacter of $`\check T`. Evaluating it at $`-1` gives an element $`z` of order dividing two. Every simple root of $`\check G` takes the value $`1` on $`z` by the computation just made. Because the torus and the root subgroups generate $`\check G`, this makes $`z` central. On a highest weight representation of label $`\lambda` it acts by $`(-1)^{d_\lambda}`. Thus a cohomological sign on the automorphic side is already visible as a central character on the spectral side.

## When a flag variety suffices

A nonzero dominant coweight is called minuscule if every positive root pairs with it by $`0` or $`1`. For such a coweight the orbit equals its closure and is a partial flag variety \[B-Z, Lemma 2.1.13\]. One can see the mechanism by comparing the orbit through $`t^{-\lambda}` under the constant subgroup $`G` with the full orbit. The constant stabilizer contains the positive Borel and is the parabolic generated by it and the negative simple root subgroups with zero pairing. The quotient is projective and hence has closed image. Its dimension counts positive roots with nonzero pairing. For a minuscule coweight, this equals the full sum of pairings. The full orbit is irreducible, so the closed subset of the same dimension exhausts it.

For $`\operatorname{GL}_n` a minuscule position is a common integer translation of a tuple of ones and zeros, excluding the zero tuple. The cases with all entries equal give points. For $`\operatorname{SL}_2` the smallest positive pairing is two. It is exactly at this threshold that a pole of order two can redistribute into two directions, producing the singularity from Chapter 8.

## Exercises

*Exercise 9.1.* For $`\operatorname{GL}_n` find $`z=(2\rho)(-1)` in the dual diagonal torus. Determine when every orbit has even dimension.

*Hint.* Count the occurrences of each coordinate with a plus and a minus sign.

*Exercise 9.2.* For $`\operatorname{SL}_3` compare $`\lambda=(1,0,-1)` with zero. Find its orbit dimension and all dominant positions below it. Which representation of the dual group has this highest weight?

*Hint.* Dominant cocharacters of the diagonal torus have total zero. Look at conjugation on traceless matrices.

*Exercise 9.3.* For the adjoint group $`\operatorname{PGL}_n` describe the component group using tuples modulo a common integer. Compute the class of the elementary modification and the smallest positive power of this class equal to the identity, in multiplicative notation.

*Hint.* Pass first to the quotient by all differences of coordinate vectors.

*Exercise 9.4.* Let $`G=\operatorname{Sp}_{2m}` with diagonal torus in the usual symplectic basis, $`m\ge2`. Use the positive roots $`e_i-e_j,e_i+e_j` for $`i<j` and $`2e_i`. Determine the simple coroots, the dual root system, and the parity of all orbit dimensions.

*Hint.* For the last simple root, pairing with the last coordinate cocharacter already gives two.

## Solutions

*Solution 9.1.* The coefficient of the $`i`th coordinate is $`(n-i)-(i-1)=n+1-2i`. Hence $`z=(-1)^{n-1}I`. If $`n` is odd this is the identity and all dimensions are even. If $`n` is even, the elementary orbit of dimension $`n-1` has odd dimension.

*Solution 9.2.* The simple coroot expansion has coefficients $`1,1` so the dimension is four. For a dominant triple below $`\lambda` the largest entry is at most one and the smallest at least minus one. Only $`\lambda` itself and zero have the required order and sum. The dual group is $`\operatorname{PGL}_3` with characters of the diagonal quotient given by triples of sum zero. On $`\mathfrak{sl}_3` the highest vector for conjugation is the matrix unit in position $`(1,3)`, of weight $`(1,0,-1)`. This action descends through scalars, and it is irreducible because an invariant subspace would be an ideal in the simple Lie algebra.

*Solution 9.3.* The diagonal torus modulo scalars has cocharacters $`\mathbb Z^n/\mathbb Z(1,\dots,1)`. Quotienting $`\mathbb Z^n` first by the differences gives $`\mathbb Z` through the sum. The scalar tuple then imposes the relation $`n=0` in the quotient. The class of $`(1,0,\dots,0)` generates $`\mathbb Z/n`, with order $`n`. In particular simultaneous enlargement in all directions is invisible on the projective bundle.

*Solution 9.4.* Write $`f_i` for the dual basis of cocharacters. The simple coroots are $`f_i-f_{i+1}` for $`i<m` and $`f_m`. They span all cocharacters by backward addition. The dual roots are of type $`B_m`, namely the signed pairs $`\pm f_i\pm f_j` and the singletons $`\pm f_i`. Since the character lattice of the dual equals its root lattice, the dual is the adjoint group $`\operatorname{SO}_{2m+1}`. Lemma 9.3 and the trivial component quotient imply even dimension throughout. Directly, $`2\rho` has coefficients $`2(m-i+1)`, giving the same check.

# 10. Convolution and the forgotten flag

Keep the initial and final bundles in a string of modifications, and forget the intermediate bundles. How large can the space of forgotten data be? In the first interesting example a whole projective line disappears at just one point of a surface. The fact that the dimension of this line is exactly half the codimension of the point accounts for an extra summand in a tensor product.

## Why the product is twisted

Let $`P=L^+G` and $`\operatorname{Gr}=\operatorname{Gr}_G`. A first position in $`\operatorname{Gr}` is represented by a loop $`g`, unique up to right multiplication by $`P`. To specify a second modification relative to the first, temporarily use the frame given by $`g`. In that frame the second position is a point $`y` of $`\operatorname{Gr}`. A change of frame $`g\mapsto gh` replaces $`y` by $`h^{-1}y`. Thus the space of pairs and its endpoint map are

$$`\begin{aligned} \operatorname{Gr}\,\widetilde{\times}\,\operatorname{Gr} &= LG\times^P\operatorname{Gr},\\ m([g,y])&=g y . \end{aligned}`

Multiplication of two right cosets would have required the subgroup $`P` to be normal. Instead the change of frame makes $`m` well defined. Restricting to positions bounded by $`\lambda,\mu` means imposing $`gP\in\operatorname{Gr}^{\le\lambda}` and $`y\in\operatorname{Gr}^{\le\mu}`. The resulting convolution variety is locally a family of copies of the second Schubert variety over the first in the topology that trivializes the frame bundle. The endpoint map is proper on these bounds and lands in $`\operatorname{Gr}^{\le\lambda+\mu}` \[B-Z, §§1–2, 5.1\].

For lattices, the properness amounts to forgetting part of a flag in a bounded product of projective varieties with closed relative position conditions. The position bound on the composite follows by applying each exterior power to a pair of matrices. The valuation of every minor of the product is at least the sum of the two corresponding minimum valuations, by the formula for minors of a product. The determinant valuations add exactly. Apply Theorem 8.3.

Suppose $`A,B` are equivariant complexes on the two factors. The pullback of their exterior product to $`LG\times\operatorname{Gr}` descends for the displayed change of frame, by the equivariance of $`B`. Write $`A\,\widetilde{\boxtimes}\, B` for this descended object, normalized to be the exterior product in local trivializations. Their convolution is

$$`A\star B=Rm_!(A\,\widetilde{\boxtimes}\, B).`

All the maps used on a given pair of supports can be handled with finite bounds and jet groups. Associativity compares two ways of forgetting intermediate positions in a triple. Proper base change identifies each with the single pushforward from the space of triples, with the same three coefficient factors. For four inputs the five parenthesizations are identified through the common space of chains. Functoriality of the base change identifications gives the pentagon. The skyscraper at the unmodified lattice is a unit, since a step of position zero forces equality.

## How dimensions control a pushforward

For a complex variety stratified into smooth pieces $`S`, a complex $`A` constructible with respect to this stratification is perverse in the middle convention if, for each inclusion $`i_S`, we have

$$`\begin{aligned} \mathcal H^j(i_S^* A)&=0 &&(j>-\dim S),\\ \mathcal H^j(i_S^! A)&=0 &&(j<-\dim S). \end{aligned}`

Here $`\dim` is complex dimension and $`\mathcal H^j` means the ordinary cohomology sheaf. On a smooth single stratum of dimension $`d` this gives a local system shifted by $`[d]`. Verdier duality interchanges the two conditions. For an irreducible variety with smooth dense open $`U` and local system $`\mathcal L` there, the intersection complex is the intermediate extension of $`\mathcal L[\dim U]`. It is the unique perverse extension without nonzero subobjects or quotients supported on the boundary. We write $`\operatorname{IC}_\lambda` for the intersection complex of the orbit closure with constant rank-one coefficients on the orbit, extended by zero to the Grassmannian.

*Definition 10.1.* A proper surjective map $`f:Y\to Z` with $`Y` smooth of pure dimension $`D` is semismall if it admits an adapted stratification of $`Z` such that

$$`2\dim f^{-1}(s)\le D-\dim S \qquad(s\in S).`

We take the stratification fine enough for local topological triviality over each piece. A stratum with equality is relevant. In the generically finite situation the map is small if the inequality is strict away from an open dense locus of finite fibers, with strata chosen accordingly.

*Proposition 10.2.* For this semismall map $`Rf_*\mathbb C_Y[D]` is perverse.

*Proof.* By proper base change the stalk cohomology in degree $`j` is $`H^{j+D}(f^{-1}(s),\mathbb C)`. It vanishes above twice the complex fiber dimension. If $`j>-\dim S`, then $`j+D>D-\dim S`, which is already at least twice that dimension. This proves the first condition. The shifted constant complex on the smooth source is Verdier self-dual by the complex orientation, and proper pushforward commutes with duality. Hence the second condition holds too.

The conclusion about summands is deeper. We import the semismall decomposition theorem in characteristic-zero coefficients \[B-DM, Theorem 4.2.7\]. For a projective semismall map from a smooth complex variety, the above direct image splits into intersection complexes on the closures of the relevant strata. The coefficient local system on a relevant stratum has fiber the top cohomology of the fiber of $`f`. It is a permutation representation on the duals of the fundamental classes of the top-dimensional irreducible components. In particular counting components gives the rank of that local system. Its monodromy still matters.

## The first collision

Take two consecutive elementary upper modifications of $`L_0=O^2` at the same point. The total space $`Y` is smooth of dimension two, a projective line bundle over a projective line. Indeed the first step chooses the pole direction and the second chooses a line in the fiber of the universal modified bundle. The final quotient $`Q=L_2/L_0` has length two. An intermediate lattice corresponds to a line in $`\ker(t:Q\to Q)`.

If $`Q\simeq O/t^2`, that line must be $`tQ`. If $`Q\simeq(O/t)^{\oplus2}`, every line works and the endpoint is $`t^{-1}L_0`. Thus the image is the closure for $`(2,0)`, with one-dimensional fiber exactly over the point $`(1,1)`. Over the open orbit the inverse map taking $`tQ` is regular by constant rank. Both strata are relevant. The two rank-one coefficient systems are constant, as their top classes have a single component. The theorem gives

$$`\begin{aligned} \operatorname{IC}_{(1,0)}\star\operatorname{IC}_{(1,0)} &\simeq\operatorname{IC}_{(2,0)}\\ &\quad\oplus\operatorname{IC}_{(1,1)}. \end{aligned}`

The left side uses constant coefficients shifted by two on the smooth total space. Near the exceptional endpoint we recover the incidence resolution of Exercise 8.4. In its graph coordinates, an intermediate line of principal parts must be killed by $`A` and contain the image of $`A`, because the second quotient must also be killed by $`t`.

The projective bundle formula computes the cohomology of $`Y` via the classes $`1` and the relative hyperplane class over the base. Its shifted dimensions in degrees $`-2,0,2` are $`1,2,1`. The point summand removes one dimension in degree zero. Therefore $`\operatorname{IC}_{(2,0)}` has total cohomology dimension three. Translating by the scalar $`t` gives the determinant-zero position $`(1,-1)` with the same cohomology. On reduced spaces the determinant-zero component of the rank-two Grassmannian here identifies with the $`\operatorname{SL}_2` Grassmannian. A lattice whose determinant lattice is $`O` admits a basis of determinant one by rescaling a vector by a unit, and two such bases differ by $`\operatorname{SL}_2(O)`. In families the same argument works locally with the determinant lattice fixed. This confirms the dimension predicted in Chapter 9.

## A flag calculation in all ranks

The preceding dimension bound has an elementary extension to arbitrarily many elementary steps. It also explains why the multiplicity of a representation in a tensor power can exceed one.

*Theorem 10.3.* Fix $`n\ge1` and $`m\ge1`. The space $`Y_m` of chains of $`m` elementary upper lattice modifications of $`O^n` is smooth projective of dimension $`m(n-1)`. The map forgetting all intermediate lattices is semismall onto the Schubert variety of $`(m,0,\ldots,0)`. Every orbit in the image is relevant.

*Proof.* Iterate the projective bundle construction. Any endpoint $`L` has $`L_0\subset L` and quotient $`Q=L/L_0` of length $`m`. Conversely such a module admits a composition series with successive one-dimensional quotients, and taking inverse images gives a chain. Its position is a partition $`\lambda` of $`m` with at most $`n` parts, padded by zeros. By dominance these are exactly the orbits in the indicated closure.

Let $`N` denote multiplication by $`t` on the vector space $`Q`. Its Jordan block sizes are the parts of $`\lambda`. The fiber is the variety of complete $`N`-stable flags. On a one-dimensional successive quotient the induced nilpotent acts as zero, so stability is equivalent to lowering the flag by one step. Put

$$`b_j=\#\{i:\lambda_i\ge j\}.`

We claim the fiber dimension is $`\sum_{j\ge1}\binom{b_j}{2}`. Start with the zero vector space, where there is one flag and the sum vanishes. For the first line choose $`\ell\subset\ker N`. Stratify these choices by the largest $`j` with $`\ell\subset\operatorname{im}N^{j-1}`. The dimension of $`\ker N\cap\operatorname{im}N^{j-1}` is $`b_j`, one final vector from each block of length at least $`j`. The stratum is a projective space of dimension $`b_j-1` minus a linear subspace and occurs when $`b_j>b_{j+1}`.

On $`Q/\ell`, the rank of the induced $`N^k` is one less than on $`Q` for $`0\le k<j`, and unchanged for $`k\ge j`. Since $`b_k` is the difference between the ranks of $`N^{k-1}` and $`N^k`, the new list has just $`b_j` decreased by one. The remaining flags are the stable flags in that quotient. By induction their dimension is

$$`\sum_{k\ge1}\binom{b_k}{2}-(b_j-1).`

Adding the dimension of the first-line stratum cancels the last term. We have used the dimension theorem for a surjective morphism with constant fiber dimension on an irreducible base, applied to each nonempty stratum. Taking the maximum proves the claim.

Finally, count pairs of boxes in the same column of the partition by their lower box. This gives

$$`\sum_j\binom{b_j}{2}=\sum_i(i-1)\lambda_i .`

On the other hand the orbit dimension formula gives

$$`\begin{aligned} m(n-1)-d_\lambda &=\sum_i(2i-2)\lambda_i\\ &=2\dim m_L^{-1}(L), \end{aligned}`

where $`m_L` denotes the endpoint map. Local triviality over orbits follows by equivariance and local sections in the complex topology of the finite jet group acting transitively on each orbit. This proves all assertions.

Take $`m=3` and $`\lambda=(2,1)` in rank two. Put $`D=\operatorname{im} N` and $`U=\ker N`. A flag is a line $`\ell` in a plane $`P` in $`Q`. We need $`\ell\subset U`, $`D\subset P` and $`NP\subset\ell`. If $`P=U`, the line varies over a projective line. If $`P\ne U`, then $`\ell=D` and the plane can vary among planes containing $`D` other than $`U`. Closing the second family adds the common flag $`(D,U)`. There are two irreducible components. The top cohomology thus has dimension two, although each component has dimension just one. The description by kernel and image labels them invariantly, so their monodromy is trivial.

## Beyond elementary steps

For singular Schubert varieties the constant sheaf on the source of convolution need not be its intersection complex. One needs the version of semismallness respecting the strata of the source. If the two relative positions are exactly $`\alpha,\beta` and the endpoint has position $`\nu`, the bound for the intersection of that fiber with this source stratum is

$$`2\dim\big(m^{-1}(y)\cap S_{\alpha,\beta}\big) \le d_\alpha+d_\beta-d_\nu .`

We use this theorem of Mirković and Vilonen \[B-MV, §4, Lemma 4.4\]. The right side uses the dimension of the particular source stratum. A bound using only the largest dimension could be too weak for the coefficients on smaller strata.

To see the implication, take the twisted exterior product of two equivariant perverse sheaves. It is perverse by its local product description and the exterior product rule. On the source stratum of dimension $`d_\alpha+d_\beta`, its cohomology sheaves vanish above $`-d_\alpha-d_\beta`. Compactly supported cohomology on the intersection with the fiber can increase the highest possible degree by at most twice the dimension of that intersection. Thus every piece is concentrated in degrees at most $`-d_\nu`. Filter the fiber by unions of strata and use the exact triangles for an open part and its closed complement. The same upper bound holds on the entire fiber. Duality gives the other perversity inequality by applying the argument to the dual inputs and using properness. In this way convolution preserves the abelian category needed in the next chapter.

## Exercises

*Exercise 10.1.* For two elementary steps in rank $`n\ge2`, identify the closed orbit and its top coefficient system. Determine the dimensions of the two orbit strata.

*Hint.* A quotient killed by $`t` corresponds to a plane.

*Exercise 10.2.* Let $`Y` be the blowup of a smooth complex threefold at a point. Test semismallness and exhibit a specific failed perversity inequality for the shifted direct image of the constant sheaf.

*Hint.* Use the top class of the exceptional divisor.

*Exercise 10.3.* For a quotient with block sizes $`(3,2,1)`, compute the fiber dimension in Theorem 10.3 in two ways. Determine the possible block sizes after dividing by a first invariant line.

*Hint.* The position of the first line in the image filtration determines the column that loses a box.

*Exercise 10.4.* Over $`\mathbb F_q`, count the flags in the $`(2,1)` example. Explain which two quantities in the resulting polynomial measure dimension and number of irreducible components in this example.

*Hint.* Use the intersection of the two projective lines.

## Solutions

*Solution 10.1.* The open orbit is $`(2,0,\dots,0)` of dimension $`2(n-1)`. The closed orbit $`(1,1,0,\dots,0)` is $`\operatorname{Gr}(2,n)` of dimension $`2(n-2)`. The fiber over a plane is its projective line of directions. It is a projective bundle with relative hyperplane class generating top cohomology, so the top coefficient system is constant of rank one. In particular the closed contribution is the intersection complex of a positive-dimensional variety for $`n>2`.

*Solution 10.2.* The exceptional fiber is $`\mathbb P^2`. Twice its dimension is $`4`, larger than the point codimension $`3`. Its degree-four class gives a nonzero stalk in degree $`4-3=1` after the shift, violating the upper bound zero at the point. Properness and a smooth source alone therefore do not imply perversity.

*Solution 10.3.* The column heights are $`3,2,1`, giving $`3+1+0=4` pairs. Counting by rows gives $`0\cdot3+1\cdot2+2\cdot1=4`. The strata of lines have dimensions $`2,1,0`, and the quotient partitions respectively are $`(3,2)`, $`(3,1,1)` and $`(2,2,1)`. Their flag dimensions $`2,3,4` give the same total upon adding the line parameters.

*Solution 10.4.* The two projective lines, defined by $`P=U` and $`\ell=D`, are both rational over the base field. Each contributes $`q+1` points and the common flag contributes once too many. The count is $`2q+1`. Its degree one is the dimension and its leading coefficient two counts the two rational components of maximal dimension here. The explicit decomposition is important. A general variety need not admit a polynomial count, and a component defined only over an extension can change how Frobenius acts on top cohomology.

# 11. Geometric Satake and the sign of a swap

Two steps supported at different points can be exchanged. The intermediate lattice of a chain supported at a single point cannot in general be exchanged with anything. Yet convolution of the sheaves from Chapter 10 is symmetric. Obtaining a symmetry requires a family in which the two points approach each other. Getting the correct symmetry also requires a sign. Without it the exterior square of a two-dimensional representation would have dimension three.

## The statement over the complex numbers

Let $`\operatorname{Sat}_G` denote the category of $`L^+G`-equivariant perverse sheaves on $`\operatorname{Gr}_G` with complex coefficients and support in a finite union of Schubert varieties. We work with the abelian category of equivariant perverse sheaves here. A derived category of equivariant objects has higher morphisms that the abelian category alone need not recover.

*Theorem 11.1 (geometric Satake, imported).* For connected complex reductive $`G`, convolution with the corrected fusion symmetry gives a symmetric monoidal equivalence

$$`\mathcal S:\operatorname{Rep}_{\mathrm{fd}}(\check G) \xrightarrow{\sim}\operatorname{Sat}_G .`

Here the representations are finite-dimensional and algebraic. With a compatible identification of the dual group and the pole convention of Chapter 9, the irreducible representation $`V_\lambda` of highest weight $`\lambda` maps to $`\operatorname{IC}_\lambda`. Under the equivalence the underlying vector space is the direct sum of the hypercohomology groups of the sheaf, with the grading forgotten. See \[B-MV, §§5–7\] and \[B-Z, Theorems 5.2.9 and 5.3.2\].

The theorem packages different problems. One has to show that convolution preserves perversity, exhibit a symmetry, make cohomology an exact faithful tensor functor, and identify the reconstructed group. The first problem was addressed in Chapter 10. We now isolate the geometry behind the next two and use it to explain the identification. We will mark the points where the full theorems on families and weight spaces enter.

## A Grassmannian over a square

For a pair of points $`(x_1,x_2)` of $`X` varying over a base, take a $`G`-bundle on the relative curve and a trivialization outside the union of their graphs. These objects define the two-point Beilinson–Drinfeld Grassmannian over $`X^2`. Its one-point analogue will be written $`\operatorname{Gr}_X`. Both remember the trivialization. The notation below uses $`U=X^2\setminus\Delta` for the disjoint locus and $`\Delta` for the diagonal.

Over $`U` the two-point space is the product of the two one-point spaces over the respective coordinates. Restrict a modification to the two discs to obtain the pair. For the inverse operation, glue each new bundle on its own disc to the common trivial bundle elsewhere. The disjointness of the discs in the formal gluing problem means there is no third transition to specify. On the diagonal the complement of the union of graphs is the complement of just one graph. The diagonal restriction is therefore the one-point Grassmannian. This last space remembers a single final position.

There is a second family which does remember the intermediate bundle. Start with the trivial bundle, change it along the first graph, then change the resulting bundle along the second graph. Forgetting the middle bundle gives a map $`m_X` to the first family. It is an isomorphism over $`U` by the uniqueness of independent gluing. On the diagonal, after choosing a point and formal parameter, it is precisely the convolution map $`m`. The distinction between these two families is essential. The diagonal fiber of the Grassmannian itself is not a space of chains.

Consider a bounded pair of positions. The semismall inequality on the diagonal gains one unit of codimension in the family, since the diagonal has codimension one in the base. Indeed the source stratum of steps $`\alpha,\beta` has total dimension $`d_\alpha+d_\beta+2` and the diagonal endpoint stratum dimension $`d_\nu+1`. The fiber over it satisfies

$$`2\dim\big(m_X^{-1}(y)\cap S_{\alpha,\beta}\big) \le d_\alpha+d_\beta-d_\nu .`

This is strictly less than the difference of the two total dimensions. The extra unit explains why a map that is merely semismall at a point has the smallness property needed for extension across the diagonal.

## How an isomorphism travels to the diagonal

For clarity, take a coordinate chart on the curve, so the one-point families are locally identified with products. A spherical perverse sheaf $`A` spreads to a perverse sheaf $`A_X` with a shift $`[1]` from the base. The global construction uses coordinate equivariance of the Satake sheaves. Write $`j` for the open inclusion above $`U` and $`i` for the diagonal inclusion in the two-point space. Form

$$`\mathcal K(A,B) =j_{!*}\big((A_X\boxtimes B_X)|_U\big).`

The fusion theorem \[B-MV, §5\] identifies this intermediate extension with the direct image of the corresponding coefficient object on the global chain space. It also identifies the normalized restriction

$$`i^*\mathcal K(A,B)[-1]\simeq (A\star B)_X.`

The shift removes one base dimension. Restricting further to a fixed curve point requires removing the remaining base shift. Forgetting either adjustment changes parity.

The exchange $`\tau` of coordinates identifies the disjoint data for $`(A,B)` with the pullback of those for $`(B,A)`. Use the symmetry on the fiber complexes with the shifts from the smooth base accounted for separately. This specifies the convention in which the raw symmetry on cohomology is the graded swap. The disjoint isomorphism extends by intermediate extension and then restricts on the diagonal, where $`\tau` acts trivially on the base. The result is an isomorphism $`c'_{A,B}:A\star B\to B\star A`. This is called fusion.

Here is why the method can control identities, even though ordinary restriction to an open subset is far from faithful. Two morphisms between intermediate extensions agreeing on the open have difference with image supported on the boundary. The target has no such subobject, so the difference is zero. In particular the square of exchange is the identity after extension, since it is so off the diagonal. The many-point version of the fusion theorem gives the same comparison on every partial diagonal. For three disjoint points the two sides of the hexagon move the first factor past the other two by the same permutation. Uniqueness of extension followed by restriction gives the hexagon at coincidence. This reasoning uses the many-point theorem to place the maps on a common intermediate extension.

## The corrected symmetry

Write $`\omega(A)=\bigoplus_i H^i(\operatorname{Gr},A)`. The tensor comparison for $`\omega` comes from the same family. Over distinct points, Künneth gives a tensor product of cohomologies. Over a coincident point proper base change gives the cohomology of the convolution. The geometric assertion needed to compare the two is the extension of this cohomology family without a jump. We use the cohomological comparison of \[B-MV, §6\]. A proper family by itself can have vanishing cycles, so proper base change alone would be insufficient.

The raw swap on homogeneous elements of degrees $`i,j` is

$$`v\otimes w\longmapsto (-1)^{ij}w\otimes v .`

For an object supported on components of parity $`p` from Lemma 9.3, cohomology occurs only in parity $`p`. This follows also from the weight-space theorem below. For objects with pure component parities $`p(A),p(B)`, set

$$`c_{A,B}=(-1)^{p(A)p(B)}c'_{A,B}.`

Decompose by the two parities and extend by direct sums for other objects. Because components add under convolution, this factor is multiplicative in either variable. Thus both hexagons persist and applying the swap twice still gives the identity. On total cohomology the two signs cancel, giving the ordinary symmetry of vector spaces.

*Example 11.2.* Put $`A=\operatorname{IC}_{(1,0)}` for $`\operatorname{GL}_2`. Its two cohomology vectors have degrees $`-1` and $`1`, both odd. Choose a basis $`a,b` of them. The raw swap sends $`a\otimes a` to its negative and exchanges $`a\otimes b` with $`-b\otimes a`. Its positive eigenspace is spanned by $`a\otimes b-b\otimes a`. With the corrected symmetry the positive eigenspace has dimension three, spanned by the two squares and $`a\otimes b+b\otimes a`.

By Chapter 10 the two distinct simple summands of $`A\star A` have cohomology dimensions three and one. Each is preserved by any endomorphism, since there are no morphisms between nonisomorphic simples. The corrected antisymmetrizer therefore picks out the point summand $`\operatorname{IC}_{(1,1)}`, as the determinant requires. This detects the choice of symmetry without resolving a single coordinate of the collision family.

## Weights from a second stratification

The loop-group orbits identify simple objects, but there are too few of them to record all the weights inside one such object. Instead let $`N^-` be the unipotent radical of the opposite Borel and put

$$`S_\nu=N^-(K)t^{-\nu}L^+G/L^+G \qquad(\nu\in X_*(T)).`

There is no dominance condition on $`\nu`. These semi-infinite orbits are used only through their intersections with finite supports. The choice of the opposite unipotent matches $`t^{-\nu}`, so a dominant extreme gives the open cell in the minuscule example. Relative to a convention using $`N(K)t^\eta`, conjugation by the longest Weyl element changes the label to $`\eta=-w_0\nu`.

*Theorem 11.3 (weight functors, imported).* Put $`h_\nu=\langle2\rho,\nu\rangle`, which can be negative. For $`A\in\operatorname{Sat}_G`,

$$`\begin{aligned} H_c^i(S_\nu,A)&=0\quad(i\ne h_\nu),\\ F_\nu(A)&=H_c^{h_\nu}(S_\nu,A),\\ \omega(A)&\simeq\bigoplus_\nu F_\nu(A). \end{aligned}`

The decomposition is compatible with tensor products, with weights adding, and $`F_\nu` is the weight space of weight $`\nu` on the representation side. For $`\operatorname{IC}_\lambda` its dimension counts irreducible components of $`S_\nu\cap\operatorname{Gr}^{\lambda}`, with zero for an empty intersection. See \[B-MV, Theorems 3.5–3.6 and Corollary 7.4\] and \[B-Z, §5.3\].

A short exact sequence in the perverse category gives a distinguished triangle of complexes. The long exact compactly supported cohomology sequence on $`S_\nu` breaks into a short exact sequence by concentration in one degree. This proves exactness of each $`F_\nu` and of their direct sum. A nonzero simple $`\operatorname{IC}_\lambda` has nonzero $`F_\lambda`, by the extremal component. Finite length and exactness then imply $`\omega(A)\ne0` whenever $`A\ne0`. Applying this fact to the image of a morphism proves faithfulness. Finally $`\nu` contributes only on its own component. The degree $`h_\nu` modulo two depends just on that component by Lemma 9.3, proving the parity assertion used earlier.

*Example 11.4.* In the elementary $`\operatorname{GL}_2` orbit, the lower unipotent group sends the line of $`e_1` to the affine family $`\langle e_1+ce_2\rangle`. The line of $`e_2` is the complementary point. These really are the intersections with the two semi-infinite orbits. For the label $`(1,0)` a lower unipotent parameter with a pole would produce a vector with a pole worse than one. For $`(0,1)` a parameter of order at worst one is absorbed into the lattice spanned by $`e_1,t^{-1}e_2`, and worse poles are excluded. Compact supports on the affine line give degree two, and on the point degree zero. Shifting by $`[1]` leaves degrees $`1` and $`-1`. They are precisely the pairings of $`(1,-1)` with $`(1,0)` and $`(0,1)`. Thus even the sign of our cocharacter convention can be tested on a chart.

## What reconstructs the group?

In a neutral Tannakian category the group is recovered as $`\operatorname{Aut}^{\otimes}(\omega)`. An element over a complex algebra $`R` is a family of invertible maps on $`\omega(A)\otimes R`, natural in every object, equal to the identity on the unit and compatible with tensor products. An arbitrary family of changes of bases would fail most of these tests. Tannakian reconstruction also requires duals. Rigidity in the Satake category and the reductivity and connectedness of the reconstructed group are parts of the argument in \[B-MV, §7\], used here as inputs.

The decomposition into weights makes $`\check T` act by such tensor automorphisms, since a scalar for a sum of characters is the product of the two scalars. Its weights on the simple labelled $`\lambda` have highest member $`\lambda` with multiplicity one. The geometric identification of this as a maximal torus and of the positive chamber is made in \[B-Z, §5.3\]. One can then test recovery of the simple roots as follows. Form the monoid generated by differences $`\lambda-\nu` between highest weights and weights occurring below them. The usual highest weight theorem puts all such differences in the positive root monoid of the reconstructed group. Conversely for each simple root choose a strictly dominant integral weight, for instance the sum of the positive roots. The corresponding lowering operator acts nontrivially on a highest vector by the rank-one representation theory. The simple root thus occurs as one of the differences.

Geometrically the weight occurrence criterion of \[B-MV, §3\] reads that $`t^{-\nu}` lies in the Schubert closure of $`\lambda`. This forces $`\lambda-\nu` to be a sum of positive coroots of $`G`, by dominance after moving $`\nu` to its dominant representative and then subtracting the Weyl orbit difference. Conversely take $`\lambda` sufficiently far inside the dominant cone that both $`\lambda` and $`\lambda-\alpha_i^\vee` are dominant. The closure theorem then realizes the simple coroot $`\alpha_i^\vee` as a difference. The indecomposable nonzero elements of the two monoids must coincide. These are exactly the simple roots on one side and simple coroots on the other. In this sense the collision order distinguishes the integral root lengths that a list of highest labels alone would miss.

## Exercises

*Exercise 11.1.* Compute $`\operatorname{Sat}_T` for a torus directly, including its symmetry. Identify its group of tensor automorphisms of total cohomology over a test algebra $`R`.

*Hint.* Work with the simple object at each lattice point.

*Exercise 11.2.* For $`\operatorname{GL}_n`, compute the weights and cohomological degrees of the elementary orbit using the last example as a model.

*Hint.* Classify a line by the first position in which a vector spanning it is nonzero.

*Exercise 11.3.* In characteristic zero give formulas for the two complementary idempotents in the convolution square of $`A` from Example 11.2. Show explicitly why the raw choice interchanges their images.

*Hint.* The two symmetries differ by the scalar $`-1` on this square.

*Exercise 11.4.* For $`\operatorname{PGL}_2`, write $`C_m` for the intersection complex labelled by $`m\nu` in Chapter 9. Compute $`C_1\star C_m` for all $`m\ge0` and deduce the total cohomology dimension of $`C_m`.

*Hint.* Multiply binary forms and describe the kernel using the area tensor.

## Solutions

*Solution 11.1.* The reduced Grassmannian is the discrete set $`X_*(T)` and the stabilizer is connected, so each point contributes a vector space in degree zero with no nontrivial equivariant local system. Objects are finite-support graded vector spaces. The convolution component at $`\eta` is the sum of $`V_\lambda\otimes W_\mu` over $`\lambda+\mu=\eta`. Fusion gives the ordinary swap since all degrees are even. A tensor automorphism acts by a unit $`a_\lambda\in R^\times` on the one-dimensional simple at $`\lambda`, with $`a_0=1` and $`a_{\lambda+\mu}=a_\lambda a_\mu`. Naturality for maps from simples forces these scalars on every graded piece. Thus the group is $`\operatorname{Hom}(X_*(T),R^\times)=\check T(R)`.

*Solution 11.2.* The cell of first nonzero position $`i` is an affine space of dimension $`n-i`. It is the intersection for the label $`e_i`. Indeed constant lower unipotents reach the entire cell, and the projection of a lattice to the first $`j` coordinates has degree gain zero for $`j<i` and one for $`j\ge i`. These numbers are preserved under lower unipotent loops because the induced lower triangular maps on each prefix have determinant one. Thus no other cell can occur. Shifting compactly supported cohomology by $`[n-1]` puts its generator in degree $`2(n-i)-(n-1)=n+1-2i`. The $`n` distinct labels each occur once.

*Solution 11.3.* Let $`c` be the corrected symmetry. Put $`P_+=(1+c)/2` and $`P_-=(1-c)/2`. From $`c^2=1` their squares equal themselves, the product vanishes and their sum is one. The perverse category is abelian, so the idempotents split. By the computation of Example 11.2 they give the $`(2,0)` and $`(1,1)` summands respectively. Replacing $`c` by $`c'=-c` interchanges the formulas for the two projections. The use of $`1/2` makes this argument inappropriate in characteristic two.

*Solution 11.4.* The dual standard representation is $`V=\mathbb C^2` of $`\operatorname{SL}_2` and $`C_m` corresponds to $`\operatorname{Sym}^m V`. For $`m\ge1` multiplication onto $`\operatorname{Sym}^{m+1}V` is surjective because monomials factor. The map $`f\mapsto x\otimes yf-y\otimes xf` from $`\operatorname{Sym}^{m-1}V` lands in the kernel. It is equivariant since $`x\otimes y-y\otimes x` is invariant, and injective by examining the coefficient of $`x` in the first factor. The kernel dimension is $`2(m+1)-(m+2)=m`, so this accounts for it. Complete reducibility gives $`C_1\star C_m\simeq C_{m+1}\oplus C_{m-1}`. At $`m=0` only $`C_1` remains. Total cohomology dimension is $`m+1`, also recovered recursively from these identities and the initial values $`1,2`.

# 12. The Hecke eigencondition

An eigenvector equation ordinarily puts a scalar on the right. The geometric equation will put a local system there. What becomes of multiplication of eigenvalues? At distinct points it is external tensor product on a configuration space. At coincidence it is tensor product in the representation category of the dual group. The requirement that these two descriptions fit together can be tested on the determinant in rank two, and then on the cohomology of many copies of the curve.

## An operator with a moving parameter

For a point $`x`, a modification of $`G`-bundles need no longer be an inclusion. It consists of a pair $`E,E'` together with an isomorphism between their restrictions to $`X\setminus\{x\}`. Let $`\mathcal H_G` denote the stack of such data with $`x` variable. Use projections

$$`p(x,E,E',\beta)=(x,E),\qquad q(x,E,E',\beta)=E'.`

A trivialization of $`E` on the formal disc and a coordinate identify the possible $`E'` with the affine Grassmannian. Changing the trivialization acts by $`L^+G`. For a representation $`V` of $`\check G` the Satake sheaf $`\mathcal S(V)` descends along these choices to a coefficient complex $`\mathcal K_V` on the correspondence, using its coordinate equivariance as in Chapter 11. We normalize $`\mathcal K_V` relatively, using the Satake shift on the fiber and no extra shift in the coordinates of $`p`.

For constructible complexes the working formula is

$$`H_V(F)=Rp_!\big(\mathcal K_V\otimes q^*F\big).`

It is interpreted on bounded supports and stack charts, with maps to $`X\times\operatorname{Bun}_G`. On each fiber over $`(x,E)` it integrates the values of $`F` on modified bundles against $`\mathcal S(V)`. Write $`H_{V,x}` for evaluation at a fixed $`x`. The formula gives the elementary operators of Chapter 7 when $`G=\operatorname{GL}_n` and $`V=\bigwedge^r\mathbb C^n`, since the highest weight is minuscule and the Schubert variety is a smooth Grassmannian. For the trivial representation it gives the identity at each point. For a non-minuscule weight, replacing the intersection complex by the constant sheaf on the open orbit would give a different operator.

At a fixed point the composite $`H_{V,x}(H_{W,x}(F))` first looks from $`E` to an intermediate bundle with coefficient $`V`, then from that intermediate bundle to the final bundle with coefficient $`W`. Proper base change and the projection formula put both integrations on the common chain space. Pushing to the final modification first convolves the two coefficients. By Theorem 11.1 this gives the functorial isomorphism

$$`H_{V,x}\circ H_{W,x}\simeq H_{V\otimes W,x}.`

Read the order from the source at which the function or sheaf is evaluated. The outermost operator describes the first change to that source.

*Example 12.1.* In rank two put $`V=\mathbb C^2`. There is a direct sum decomposition

$$`\begin{aligned} H_{V,x}H_{V,x}(F) &\simeq H_{\operatorname{Sym}^2 V,x}(F)\\ &\quad\oplus a_x^*F, \end{aligned}`

where $`a_x(E)=E(x)`. The second term comes from the point orbit in Chapter 10, its coefficient being the determinant representation. Although the fiber of the chain map at this orbit is a projective line, the entire cohomology of that line is not a separate summand. Only its top class contributed the extra point intersection complex. At the vertex the other class belongs to the larger intersection complex.

## A count that sees the intersection complex

The distinction in Example 12.1 survives in a count over a finite field. Work temporarily over $`\mathbb F_q` with no cohomological shifts or Tate normalizations in the counting operators. On the graph of lattices let $`T` sum over elementary upper steps from a source, let $`U` sum over endpoints of position exactly $`(2,0)`, and let $`Z` evaluate at the scalar enlargement $`t^{-1}L`. The intermediate lattice count of Chapter 10 gives

$$`T^2=U+(q+1)Z .`

The coefficient $`q+1` is the number of lines in a two-dimensional residue space. It is tempting to assign the entire term to the determinant. To test that proposal, weight the two single steps together by $`q^{-1}`, the product of the two half-dimension factors. Then

$$`q^{-1}T^2=q^{-1}(U+Z)+Z .`

The point term with coefficient one is what a normalized determinant operator should contribute. The extra $`q^{-1}Z` is grouped with the two-dimensional orbit. In the sheaf calculation the top class of the exceptional projective line carries the factor $`q` under geometric Frobenius, whereas the constant class carries $`1`. Thus their respective contributions after normalization are $`1` and $`q^{-1}`. Both occur at exactly the same endpoint. They belong to different summands.

For example on the constant function, $`T` has value $`q+1` and $`Z` has value one. Solving the first identity gives $`U` the value $`q(q+1)`. Consequently $`q^{-1}(U+Z)` has value $`q+1+q^{-1}`. These are the three terms expected from cohomological degrees $`-2,0,2` of the larger intersection complex. This count is a consistency check on the geometric decomposition. By itself a numerical identity could not determine the extension of a sheaf across the boundary.

## The eigenvalue as a tensor functor

A $`\check G`-local system $`\sigma` on $`X` assigns to each algebraic representation $`V` a local system $`V_\sigma`. In the complex topological description, choose a base point and a monodromy homomorphism into $`\check G`. Compose with the action on $`V` and form the associated local system. Conjugating the homomorphism gives a tensor isomorphism of the resulting assignments. In particular,

$$`(V\otimes W)_\sigma\simeq V_\sigma\otimes W_\sigma,\qquad \mathbf 1_\sigma\simeq\mathbb C_X .`

A morphism of representations gives a morphism of local systems. Evaluation and coevaluation in the representation category identify the associated system of the dual representation with the dual local system.

*Definition 12.2.* In the sheaf model, a nonzero Hecke eigensheaf with eigenvalue $`\sigma` is an object $`F` with isomorphisms

$$`\alpha_V:H_V(F)\xrightarrow{\sim}V_\sigma\boxtimes F`

natural in $`V`, preserving the unit and compatible with tensor products, permutations and fusion over all finite collections of points. In an enhanced category the compatibilities are coherent data. The following description specifies what they compare.

For an ordered list $`(V_1,\dots,V_r)` let $`H_{V_1,\dots,V_r}` be the iterated correspondence over $`X^r` remembering all point coordinates. On the disjoint locus its eigenisomorphism gives

$$`\big(V_{1,\sigma}\boxtimes\cdots\boxtimes V_{r,\sigma}\big) \boxtimes F`

as output. Applying the one-step isomorphisms in different orders must give the same map after the canonical permutations from disjoint gluing. On a partial diagonal, tensor all representations at coincident positions. The restricted eigenisomorphism must agree with the eigenisomorphism for the shorter list under this tensor identification. For the two-point diagonal the two paths at $`x` are

$$`\begin{aligned} H_{V,x}H_{W,x}F &\longrightarrow H_{V\otimes W,x}F\\ &\longrightarrow (V\otimes W)_{\sigma,x}\otimes F \end{aligned}`

and the path obtained by applying $`\alpha_W` and then $`\alpha_V`, placing the two vector factors in the indicated order. These must agree. Along a triple diagonal one may combine the first two labels or the last two before proceeding. The comparisons themselves must respect this further comparison. The many-point language keeps these requirements together.

For $`\operatorname{GL}_n`, \[B-FGV, §1\] gives a particularly economical starting definition in terms of the standard representation and a two-point symmetry, deriving exterior power identities in its setting. The all-representations convention here makes those identities immediate once the full eigenstructure is available. The difference matters if one starts from partial data and wants to construct that structure.

## Testing the determinant

Suppose $`G=\operatorname{GL}_2` and put $`M=V_\sigma` for the rank-two system of the standard representation. At a fixed point one obtains

$$`H_{V,x}H_{V,x}F\simeq M_x\otimes M_x\otimes F.`

The corrected fusion symmetry acts as the ordinary swap of the two vector factors by the permutation axiom. Apply the antisymmetrizer on both sides and use Example 12.1 to get

$$`a_x^*F\simeq(\det M)_x\otimes F .`

At the same time the symmetric projector gives the eigenvalue $`\operatorname{Sym}^2 M_x` for the other summand. With only a bare isomorphism of the two convolution squares, the transported involution on the right would have been unspecified. The requirement on the swap identifies the determinant map canonically.

The same calculation works for $`n` standard steps by applying the idempotent

$$`\frac{1}{n!}\sum_{\pi\in S_n}\operatorname{sgn}(\pi)\,\pi .`

The determinant weight $`(1,\dots,1)` corresponds to scalar translation by $`x`. The $`n`-fold exterior identity is therefore a test involving just one prescribed target and a rank-one system. Duals also give the inverse translation with eigenvalue $`(\det M)_x^*`. Composing the two identifications gives the identity under the evaluation isomorphism. This last assertion uses compatibility with the representation map $`(\det V)^*\otimes\det V\to\mathbf 1`.

There is a quick test for arbitrary scalar changes of the individual maps. Starting with a full eigenstructure, multiply the map for an irreducible $`V_\lambda` by $`b_\lambda\in\mathbb C^\times`, extending naturally on direct sums. Tensor compatibility requires

$$`b_\nu=b_\lambda b_\mu \quad\text{if }V_\nu\subset V_\lambda\otimes V_\mu .`

Indeed restrict the tensor comparison along a chosen nonzero inclusion. Naturality identifies the two maps on the summand, whose eigenvalue tensored with nonzero $`F` is nonzero. In rank two, multiplying the standard map by two and keeping the determinant map unchanged fails this test. A central element of $`\check G` always gives compatible scalars, since it acts on each simple by a scalar and acts diagonally on a tensor product. This is one way in which automorphisms of spectral data enter the equation.

## Averaging over the entire curve

A useful consequence of a full eigenstructure is a vanishing calculation that detects monodromy. Fix an auxiliary local system $`D` on $`X` and set $`M=V_\sigma`. Allow $`V` to be any finite-dimensional representation here. Define a weighted one-point operator by tensoring $`H_V(F)` with the pullback of $`D` and pushing forward along the projection $`\pi:X\times\operatorname{Bun}_G\to\operatorname{Bun}_G`. Since the curve is proper the projection formula gives

$$`\begin{aligned} \operatorname{Av}_{D,V}(F) &:= R\pi_*\big((D\boxtimes\mathbb C)\otimes H_V(F)\big)\\ &\simeq R\Gamma(X,D\otimes M)\otimes F . \end{aligned}`

Here $`\mathbb C` in the external product denotes the constant sheaf on the bundle stack.

Use the ordered $`r`-point operator with $`D^{\boxtimes r}`, integrate over all of $`X^r` including its diagonals, and take the invariant summand under the symmetric group. Denote this operation on the eigensheaf by $`\operatorname{Av}^{(r)}_{D,V}`. We use the permutation action of the coherent Hecke system, so on eigenvalues it is the geometric permutation of coordinates and factors. In characteristic zero the averaging idempotent computes invariants exactly. Künneth then identifies the result with the graded symmetric power

$$`\operatorname{Sym}^r\big(R\Gamma(X,D\otimes M)\big) \otimes F .`

The sign in this formula comes from permuting cohomology complexes of the curve. It remains present even after the correction to the Satake symmetry on representation factors.

*Proposition 12.3.* Let $`L=D\otimes M` have positive rank $`s`. Suppose neither $`L` nor its dual has a nonzero global horizontal section. For a curve of genus $`g` the above symmetric average vanishes on $`F` for

$$`r>(2g-2)s .`

At $`r=(2g-2)s` it is a one-dimensional factor in cohomological degree $`r` tensored with $`F`.

*Proof.* Connectedness identifies $`H^0(X,L)` with invariant vectors in a monodromy fiber. By hypothesis it vanishes. Poincaré duality on the compact oriented real surface identifies $`H^2(X,L)` with the dual of $`H^0(X,L^*)`, also zero. A cellular cochain model with one zero-cell, $`2g` one-cells and one two-cell has dimensions $`s,2gs,s`, regardless of the differentials. Euler characteristic gives

$$`h^1(X,L)=(2g-2)s .`

Consequently $`R\Gamma(X,L)\simeq H^1(X,L)[-1]` by truncation. Permuting $`r` copies of this odd complex introduces the sign character, so the graded symmetric power is

$$`\big(\bigwedge^r H^1(X,L)\big)[-r].`

It is zero above the asserted range and a shifted line at the endpoint, proving both claims. The hypotheses are impossible for $`g=0` with positive rank. For $`g=1` the threshold is zero, and the zeroth power is the unit.

Take $`D=N^*` for another local system $`N`. The two vanishing hypotheses become the absence of maps $`N\to M` and $`M\to N`. If both are irreducible of unequal rank, any nonzero morphism would be injective and surjective by invariance of its kernel and image, which is impossible. Equal ranks do not spoil the argument if the systems are irreducible and nonisomorphic. But at $`M=N` the identity is a global section, and its symmetric powers survive in degree zero for arbitrarily large $`r`.

The estimate is a calculation on a given eigensheaf under a specified many-point symmetry. The much stronger vanishing question for averaging functors on an entire automorphic category, and its use to construct eigensheaves, requires more. One cannot assume in advance that all objects are built out of the eigenobjects whose existence is at stake. For the geometric averaging kernels on the stack of torsion sheaves see \[B-FGV, §2\]. Identifying any proposed kernel with the particular invariant construction above also requires a comparison on the diagonals.

## From one eigenvalue to a spectral action

On the stack of $`\check G`-local systems, evaluation at a fixed $`x` gives a universal vector bundle $`\mathcal V_x` for each representation $`V`. Its fiber at $`\sigma` is $`V_{\sigma,x}`. Tensoring by $`\mathcal V_x` is an operator on quasicoherent sheaves. If $`i_\sigma` denotes the map from a point specifying the chosen local system, the projection formula, whenever the pushforward is taken in the quasicoherent setting with this formula, gives

$$`\mathcal V_x\otimes i_{\sigma,*}W \simeq i_{\sigma,*}(V_{\sigma,x}\otimes W).`

The algebra in the eigencondition is now visible as a fiber of a family. A point mapping to a stack has its own automorphisms in the target, so this description demands care about pushforward and the distinction between the point and its residual gerbe.

In the de Rham formulation set $`\mathcal A` equal to the category of half-twisted differential modules on $`\operatorname{Bun}_G`, and let $`\mathcal Q` be the monoidal category of quasicoherent sheaves on the derived stack of de Rham $`\check G`-local systems. The spectral action theorem \[C-I, Theorem 1.2.4\] says that the combined Hecke action factors through $`\mathcal Q`. This is an imported global theorem. The local symmetric monoidal equivalence alone would give no such factorization through a stack of flat objects on the entire curve.

One can therefore form the category at the parameter $`\sigma` by base change

$$`\mathcal A\otimes_{\mathcal Q}\operatorname{Vect}_\sigma ,`

where the action on complexes of vector spaces is by pullback at $`\sigma`. The balancing relation in this tensor product replaces the action of $`\mathcal V_x` by its value at $`\sigma`. It is a categorical version of specializing an algebra action. It does not assert that the resulting category consists of copies of one simple sheaf, or that the underlying automorphic objects have no extensions. In particular the definition of the Hecke category at a parameter in \[C-I, §6.1\] precedes the much more restrictive statements there about irreducible parameters. The next part develops the geometry required to understand these distinctions.

## Exercises

*Exercise 12.1.* For a torus $`T`, fix a basis of the cocharacter lattice. Suppose the operators for these basis elements have compatible commuting eigenisomorphisms at a fixed point. Explain how to obtain the eigenisomorphisms for every lattice element and what additional issue arises when the point moves.

*Hint.* The basis operators are invertible translations. Think of a word in generators and inverses.

*Exercise 12.2.* In rank two, let $`b` be the scalar used to rescale the map for the standard representation. Determine the forced scalars for all irreducibles if the new eigenstructure is tensor compatible. Check that they work.

*Hint.* Write the highest weight $`(u,v)` with $`u\ge v` as a symmetric power followed by a determinant twist.

*Exercise 12.3.* Let $`X` have genus three, let $`M` be an irreducible rank-two local system and $`N` an irreducible line system. Compute the cohomological degrees and dimensions of the coefficient of $`F` in the sixth, eighth and ninth symmetric averages with $`D=N^*`.

*Hint.* Count exterior monomials.

*Exercise 12.4.* Give a local system $`L` of rank two on a curve of genus at least two with $`H^0(X,L)=0` but $`H^0(X,L^*)\ne0`. Explain how this destroys eventual vanishing of the symmetric powers of cohomology.

*Hint.* Take a nonsplit extension with a trivial quotient and a nontrivial rank-one subobject. Use the Euler characteristic calculation to prove that an extension exists.

*Exercise 12.5.* A rank-two monodromy matrix has trace $`a` and determinant $`b`. Express the traces on the symmetric square, the exterior square and the tensor cube in terms of $`a,b`. Does knowing the trace of every power at this one loop decide whether its matrix is diagonalizable?

*Hint.* Triangularize over $`\mathbb C` and compare a unipotent Jordan block with the identity.

## Solutions

*Solution 12.1.* For a generator $`\lambda`, the isomorphism $`H_\lambda F\simeq L_\lambda\otimes F` has a one-dimensional factor. Apply the inverse translation and use evaluation of this line with its dual to obtain the isomorphism for $`-\lambda`. For an integral combination compose the indicated powers, using negative powers for inverse translations. The pairwise commutation comparisons allow adjacent letters to be swapped, and the inverse construction allows cancellation. Reducing a word to ordered powers now gives the same isomorphism independently of the reductions, since the commutation and cancellation maps respect the given comparisons. When $`x` moves, pointwise choices need to vary as isomorphisms of sheaves with the prescribed monodromy. One must also compare translations at different coordinates and on their partial diagonals.

*Solution 12.2.* The antisymmetrizer forces $`b^2` on the determinant and evaluation forces $`b^{-2}` on its inverse. The symmetric projector on $`k` factors forces $`b^k` on the $`k`th symmetric power. For the irreducible $`\operatorname{Sym}^{u-v}V\otimes(\det V)^v` the scalar is $`b^{u-v}b^{2v}=b^{u+v}`, valid also for negative $`v`. These are precisely the scalars of $`bI` on the representations. Since this matrix is central and acts tensorially, they meet every compatibility test.

*Solution 12.3.* The coefficient system $`N^*\otimes M` has rank two with neither invariants nor dual invariants by irreducibility and the different ranks. Its first cohomology dimension is $`4\cdot2=8`. The sixth average has a coefficient in degree six of dimension $`\binom86=28`. The eighth has a coefficient in degree eight of dimension one. The ninth vanishes. These degrees concern the coefficient before tensoring with $`F`.

*Solution 12.4.* Choose a nontrivial character of the surface group, for instance by mapping one free abelian generator of its abelianization to $`2` and the others to $`1`. Let $`P` be its line system. Neither it nor its dual has invariant vectors, so $`H^1(X,P)` has dimension $`2g-2>0`. Choose a nonzero class. The identification of degree-one cohomology with extensions of $`\mathbb C_X` by $`P` can be seen by gluing local splittings with the additive cocycle of their differences. It gives a nonsplit extension $`0\to P\to L\to\mathbb C_X\to0`. A nonzero global section would project to a nonzero constant, since $`P` has no sections. Rescaling would split the quotient. Thus $`H^0(X,L)=0`. Dualizing embeds the trivial system in $`L^*`, so $`H^2(X,L)` is nonzero by duality. A vector in this even degree has nonzero powers of every order in graded symmetric cohomology. Over a field the complex splits up to quasi-isomorphism into its cohomology, so no differential eliminates them.

*Solution 12.5.* With eigenvalues $`u,v`, counted with multiplicity, the traces are $`u^2+uv+v^2=a^2-b`, $`uv=b`, and $`(u+v)^3=a^3`. Upper triangular entries off the diagonal affect none of these traces. A nontrivial size-two unipotent Jordan block has every power of trace two, exactly as the identity does. It is not diagonalizable. This simple example shows what is lost if one replaces a local system by numerical eigenvalues on a single loop.

# 13. A parameter with automorphisms

A Hecke eigenvalue varies as its point of evaluation moves. What is the parameter space if the eigenvalue itself is allowed to vary? Even for a rank two system, the answer changes if we keep only the characteristic polynomials of monodromy. A family can approach a split system while all those polynomials stay constant. We will construct such a family and use it to test the proposed parameter space.

Throughout this part $`k` is algebraically closed of characteristic zero, $`X` is a smooth projective connected curve of genus $`g`, and $`G` is connected reductive. Write $`H=\check G` for the Langlands dual group over $`k` and $`\mathfrak h` for its Lie algebra. Where we use paths, take $`k=\mathbb C`. We use cohomological grading, so $`H^i(C[1])=H^{i+1}(C)`.

## Moving the connection

A connection on a vector bundle $`E` assigns to each section $`s` an $`E`-valued one-form $`\nabla s`, compatibly with restriction, additively and $`k`-linearly. Its defining product rule is

$$`\nabla(fs)=f\nabla s+s\otimes df.`

The difference of two such operators is $`\mathcal O_X`-linear. Consequently, when one connection exists the set of connections on this fixed bundle is a torsor for

$$`H^0(X,\operatorname{End}(E)\otimes\omega_X).`

Here $`\omega_X` denotes the line bundle of one-forms. Isomorphisms of bundles with connection are required to intertwine the operators. This last requirement changes the moduli problem even on a trivial bundle.

In a local frame write $`\nabla=d+A`, acting on columns. If the old coordinates of a column are $`u` times the new ones, differentiation of $`us` gives the new connection matrix

$$`A'=u^{-1}Au+u^{-1}du.`

The inhomogeneous term disappears when we subtract two matrices. The curvature $`dA+A\wedge A` transforms by conjugation and vanishes on a smooth curve since $`\Omega^2_X=0`. For families over $`S` all forms and derivatives here are relative to $`S`. A matrix varying with a parameter need satisfy no equation in that parameter.

*Definition 13.1.* An $`H`-local system in the de Rham sense is a principal $`H`-bundle $`P` with a flat connection. In local trivializations the preceding transformation law holds for $`\mathfrak h`-valued forms, with conjugation interpreted as the adjoint action and $`u^{-1}du` the pullback of the left Maurer–Cartan form. For a representation $`V` of $`H` we write $`\sigma(V)` for the associated bundle with induced connection, where $`\sigma=(P,\nabla)`.

For example, if $`H=\operatorname{SL}_n`, the data are a rank $`n` flat bundle and a horizontal trivialization of its determinant. Indeed a volume form cuts the frame bundle down to $`\operatorname{SL}_n`. In frames of volume one the induced connection on the determinant has matrix $`\operatorname{tr}(A)`, so horizontality puts $`A` in $`\mathfrak{sl}_n`. Merely requiring the underlying line bundle to be trivial would allow $`d+\alpha` on the determinant for a nonzero regular one-form $`\alpha`.

*Proposition 13.2.* If an algebraic vector bundle on $`X` carries a connection, its degree is zero.

*Proof.* Pass to the determinant, whose degree is the degree of the bundle. Choose a nonzero rational section $`s` of the resulting line. Write $`\nabla s=s\otimes\eta` with $`\eta` rational. At $`x`, choose a regular frame $`e`, a local parameter $`t` and a unit $`v` with $`s=t^mve`. If $`\nabla e=e\otimes\alpha` then

$$`\eta=m\,dt/t+dv/v+\alpha.`

Its residue is $`m`. Hence the residue theorem gives $`\sum_x\operatorname{ord}_x(s)=0` in $`k`, hence in $`\mathbb Z` by characteristic zero. This sum computes the degree.

The converse for an arbitrary vector bundle fails. If $`E=L\oplus L^{-1}` with $`\deg L>0`, composing a putative connection with inclusion and projection would give a connection on $`L`. The product rule survives the composition because projection after inclusion is the identity. A subbundle without a splitting offers no such projection, and a flat bundle can have unstable underlying bundle.

## Descent along infinitesimal neighborhoods

The stack we need must also assign a space to a derived affine test scheme $`S`. A terse definition uses the de Rham prestack. On such tests put

$$`X_{\mathrm{dR}}(S)=X(S_{\mathrm{red}}),`

where $`S_{\mathrm{red}}` is the reduced classical scheme obtained by first taking degree zero and then killing nilpotents. The map $`X\to X_{\mathrm{dR}}` forgets the difference between infinitesimally close maps.

*Definition 13.3.* The spectral stack in this part is

$$`Y=\operatorname{LocSys}_H(X) =\operatorname{Maps}(X_{\mathrm{dR}},BH).`

The value $`Y(S)` classifies $`H`-bundles on $`X_{\mathrm{dR}}\times S` in the derived sense. The classifying stack $`BH` sends a test scheme to its space of $`H`-torsors. All products and mapping spaces of derived objects retain homotopies. We import the representability and finiteness results of \[C-AG, §10\]. In particular $`Y` is a quasi-compact derived algebraic stack with affine diagonal.

Why does a prestack defined by *forgetting* infinitesimal differences remember a connection? Pull a bundle back to $`X`. The two projections from $`X\times_{X_{\mathrm{dR}}}X` have canonically identified pullbacks of it. On classical tests this fiber product sees pairs of maps agreeing after reduction. It describes the formal neighborhood of the diagonal. The identification restricts to the identity on the diagonal and satisfies the composition law on triples. Such compatible identifications are called a stratification.

Take a coordinate $`t` and transport the value of a section at $`t+h` back to $`t` with $`h^2=0`. In a frame the transport matrix has the form $`1+hA(t)`. Thus the transported section differs from $`s(t)` by

$$`h\bigl(\partial_t s+A(t)s\bigr).`

The product rule follows from the Taylor expansion of a scalar. Conversely, with $`D=\partial_t+A(t)`, the formal transported value is

$$`\sum_{j\geq 0}\frac{h^j}{j!}D^j s(t).`

Every nilpotent test uses only finitely many terms. The iterated product rule makes the map linear relative to Taylor expansion of scalars. Successive increments compose by the binomial formula for powers of $`D`. Differentiating the composition law in the second increment forces the same recursion for the coefficients, so the first-order operator determines the transport. This uniqueness makes the coordinate constructions agree. It also explains the role of characteristic zero.

This local calculation describes the classical connection data in the mapping stack. The comparison in families and its derived version use descent for crystals \[C-AG, §10\]. In particular, the reduction operation in the definition acts on the *source* $`X_{\mathrm{dR}}`. Replacing $`S` by $`S_{\mathrm{red}}` in the entire product would erase the very deformations we want to study.

## The universal object and its stabilizer

The identity of $`Y` supplies a tautological bundle $`\mathcal P` on $`X_{\mathrm{dR}}\times Y`. A point $`x\in X(k)` defines an evaluation map $`e_x:Y\to BH`. For each representation $`V` there is a vector bundle

$$`\mathcal V_x=e_x^* V`

on $`Y`, viewing representations as bundles on $`BH`. Its fiber at $`\sigma` is $`\sigma(V)_x`. If $`\gamma` is a horizontal automorphism of $`\sigma`, it acts on this fiber by the induced automorphism at $`x`. Thus even the most basic vector bundles on $`Y` carry information unavailable on an orbit set.

Over $`\mathbb C` we use the classical Riemann–Hilbert correspondence for nonsingular connections on a projective curve \[C-RH\]. A choice of frame at $`x` gives a monodromy representation $`\rho:\pi_1(X^{\mathrm{an}},x)\to H(\mathbb C)`. Conversely the quotient of the trivial bundle on the universal cover by the corresponding deck transformations has a flat connection. The algebraization assertion is part of the comparison. Changing frame conjugates $`\rho`.

*Proposition 13.4.* For a complex local system the group of horizontal automorphisms is identified, after framing, with the centralizer $`Z_H(\rho)` of the image.

*Proof.* A horizontal automorphism is determined by its value $`b` at one point by transport along paths. Consistency along a loop forces $`b` to commute with its monodromy. Conversely, transport such a $`b` to any other point by conjugating with parallel transport. Two choices of path differ by a loop, so the resulting value is independent of the path. The values glue to a horizontal automorphism. The constructions preserve compositions and are inverse.

For $`H=\mathbb G_m` every point has stabilizer $`\mathbb G_m`. The universal weight one line at $`x` has the defining character on this stabilizer. A bundle pulled back from any scheme has trivial stabilizer action, since an automorphism over a scheme point induces the identity there. Thus this universal line cannot descend to a scheme of isomorphism classes. Rigidifying by a frame removes the stabilizer at the cost of changing the problem.

## A constant character in a moving family

Let $`g\geq1`, choose $`0\ne\alpha\in H^0(X,\omega_X)`, and on $`\mathcal O_X^2` consider

$$`\nabla_c=d+cN\alpha,\qquad N=\begin{pmatrix}0&1\\0&0\end{pmatrix}.`

This is an algebraic family over the affine line with coordinate $`c`. All nonzero parameters are isomorphic by diagonal changes of frame. At zero there are two independent global horizontal sections. For $`c\ne0` a global section is a constant vector $`v`, and horizontality says $`Nv=0`, giving only one independent section. Hence the special fiber belongs to a different isomorphism class.

Over $`\mathbb C` parallel transport along a loop $`\ell` is

$$`I-cN\int_\ell\alpha,`

because $`N^2=0`. Every loop has characteristic polynomial $`(T-1)^2` at every parameter. At least one period is nonzero, since otherwise integrating from a base point would give a globally defined holomorphic function with derivative $`\alpha` on a compact curve. The centralizer for $`c\ne0` consists of invertible $`aI+bN`, whereas at zero every invertible matrix centralizes monodromy. This jump will reappear as a jump in the dimension of an obstruction space.

There is a separate reason to keep track of the word *de Rham*. In rank one the monodromy of $`d+c\alpha` on a loop of period $`p\ne0` is $`\exp(-cp)`. This expression is holomorphic and nonconstant on the affine line. A regular map $`\mathbb A^1\to\mathbb G_m` would give an invertible polynomial, hence a constant. The analytic identification with the Betti parameter space therefore cannot be used as an algebraic change of variables when discussing quasi-coherent sheaves.

## A tensor test for a proposed eigenvalue

Suppose someone hands us flat bundles indexed by the representations of $`\operatorname{SL}_2` and claims that they are the eigenvalues of a Hecke eigensheaf. There is a quick test that uses maps as well as isomorphism classes. The alternating tensor in $`V^{\otimes2}` for the defining representation $`V` gives a morphism from the unit. It must be sent to a horizontal bivector on the assigned rank two bundle $`E`. Evaluation against the dual tensor gives a nonzero constant, with value fixed by the chosen normalization in the representation category. Thus the section trivializes $`\det E` as a flat line. Checking only the ranks of the assigned bundles misses this condition entirely.

For a concrete failure, take $`E=\mathcal O_X^2` with connection $`d+\alpha I` for a nonzero regular form $`\alpha`. Every symmetric power has the expected rank. The wedge of two independent constant vectors is a nowhere vanishing section of the underlying determinant line, yet the determinant connection is $`d+2\alpha`. A global horizontal trivialization would be a nonzero constant $`a` with $`2a\alpha=0`, which is impossible. Even replacing the wedge by some other trivialization cannot fix the error.

One can reconstruct the candidate principal system in this example of a group directly from the tensor test, provided that the bivector really is horizontal and nowhere vanishing. Its volume frames form a principal $`\operatorname{SL}_2`-bundle preserved by the connection. The images of the symmetric power representations are then forced by compatibility with the symmetrizing idempotents in the tensor powers of $`V`. The conclusion concerns a *candidate parameter*. It produces no automorphic object. It explains why the stack of flat principal bundles, with its universal tensor relations, is the natural place on which to do the subsequent geometry.

## Problems on families and frames

*Exercise 13.1.* Let $`E` be a flat vector bundle and $`L\subset E` a line subbundle. Show that the composite of $`\nabla|_L` with projection to $`(E/L)\otimes\omega_X` is linear over functions. If $`E` has rank two and $`\deg L>0`, bound $`\deg L` in terms of $`g`.

*Hint.* A vanishing composite would induce a connection on the line.

*Solution 13.1.* The term $`s\otimes df` projects to zero since $`s` belongs to $`L`. If the composite vanishes, $`\nabla` preserves $`L` and the restricted operator satisfies the product rule there, contradicting Proposition 13.2. A nonzero map of line bundles gives a regular nonzero section of $`(E/L)\otimes\omega_X\otimes L^{-1}`. Its degree is nonnegative. Since $`\deg E=0`, this yields $`2g-2-2\deg L\geq0`, or $`\deg L\leq g-1`. Equality forces a nowhere vanishing section, so the composite is then an isomorphism.

*Exercise 13.2.* Suppose $`g\geq2`. Classify the connections $`d+N\alpha` for nonzero $`\alpha\in H^0(X,\omega_X)` up to isomorphism as flat bundles on the fixed curve.

*Hint.* The horizontal sections distinguish a line in the two-dimensional space of constant vectors.

*Solution 13.2.* Every bundle isomorphism is a constant matrix, since $`X` has only constant global functions. It preserves $`\ker N` by the description of horizontal sections, so it is upper triangular with nonzero diagonal entries $`a,d`. Conjugation multiplies $`N` by $`a/d`. Thus two forms give isomorphic systems exactly when they span the same line. All ratios occur by diagonal conjugation. The resulting set is a projective space of dimension $`g-1` despite complete agreement of the characteristic polynomials in the complex case.

*Exercise 13.3.* A representation of $`\operatorname{GL}_n` has scalar character $`z\mapsto z^m`. Show that its evaluation bundle on the local system stack cannot descend to a scheme for $`m\ne0` and nonzero representation space. Is $`m=0` sufficient?

*Hint.* Examine the trivial system as well as the scalars.

*Solution 13.3.* Scalars are horizontal in every system, and their action on an evaluation fiber has the specified character. A morphism to a scheme kills the action. For $`n\geq2` the adjoint action on trace-free matrices has scalar weight zero but acts nontrivially at the trivial system, whose stabilizer is all of $`\operatorname{GL}_n`. Thus weight zero alone is insufficient. For $`n=1` it does force a trivial representation and a constant evaluation bundle.

*Exercise 13.4.* Let $`\nabla` be a connection on a line bundle with simple poles in a finite set $`D`, with residue $`r_x` in a regular frame at $`x\in D`. Find the necessary relation between degree and residues. Check the sign using the connection with horizontal rational section $`s`.

*Hint.* Compute the connection form in the frame $`s` at the generic point.

*Solution 13.4.* The residue of this rational form is $`\operatorname{ord}_x(s)+r_x` at a pole and $`\operatorname{ord}_x(s)` elsewhere. Its total residue is zero, giving $`\deg L+\sum_{x\in D}r_x=0` in $`k`. If $`s=t^mve` is horizontal then the form in the regular frame $`e` equals $`-m\,dt/t-dv/v`, with residue $`-m`. This realizes the claimed sign with poles permitted on the support of the divisor of $`s`.

*Figure 13. The parameter that a trace forgets.*

On a complex curve of positive genus choose a nonzero additive character $`c` of its fundamental group with values in $`\mathbb C`. Form a two-dimensional representation with diagonal entries one, lower left entry zero and upper right entry $`t c(\gamma)` on a loop $`\gamma`. Conjugating by the diagonal matrix with entries $`s,1` replaces $`t` by $`st`.

The punctured parameter line lies in one orbit. The origin is a different orbit in its closure. Every trace is two, yet the invariant subspace jumps from one dimension to two. The diagram uses one real slice of the parameter line. It separates a statement about a regular function on a quotient from a statement about a family of objects on the stack.

# 14. Three degrees of deformation

In the family of Chapter 13 the dimension of the symmetry group jumps by two. By how much does the tangent dimension jump? There is a seductive answer. If the moduli stack has constant dimension and the number of infinitesimal automorphisms increases by two, perhaps the space of deformations increases by two as well. The actual increase is four. To find the missing contribution we must account for relations as carefully as for symmetries.

## A complex on the curve

Write $`\mathfrak h_\sigma` for the adjoint bundle of a local system $`\sigma` and $`\nabla_{\mathrm{ad}}` for its induced connection. For a vector bundle with connection this operator on an endomorphism $`a` is the commutator $`\nabla\circ a-(a\otimes1)\circ\nabla`. Let $`C_\sigma` denote the derived global sections of the two-term complex of sheaves of $`k`-vector spaces displayed below. Its terms lie in degrees zero and one.

$$`\mathfrak h_\sigma \xrightarrow{\nabla_{\mathrm{ad}}} \mathfrak h_\sigma\otimes\omega_X.`

The arrow differentiates functions. Applying ordinary coherent cohomology to the two terms still provides a spectral sequence for the hypercohomology of the complex. In particular $`H^i(C_\sigma)` can be nonzero only for $`0\leq i\leq2`.

*Theorem 14.1 (tangent formula, imported).* For the derived mapping stack of Definition 13.3 the tangent complex at $`\sigma` is

$$`T_\sigma Y\simeq C_\sigma[1].`

This is the mapping-stack tangent formula applied to the adjoint representation shifted by one on $`BH` \[C-AG, §10\]. Its three cohomology groups are infinitesimal automorphisms in degree $`-1`, isomorphism classes of first-order deformations with fixed special fiber in degree zero, and the natural obstruction space in degree one.

Here is the first-order calculation behind the formula. Work on an affine cover trivializing the bundle, using étale charts if required. In each chart write the new connection as $`\nabla+\epsilon b_i` over the dual numbers, where $`\epsilon^2=0`. Compare the local identifications on an overlap by the change of frame $`1+\epsilon a_{ij}`, expressing differences in the original adjoint bundle. The cocycle and connection conditions become

$$`\begin{aligned} a_{ij}+a_{jk}&=a_{ik},\\ b_j-b_i&=\nabla_{\mathrm{ad}}a_{ij}. \end{aligned}`

Indeed products of two perturbations vanish, and the coefficient of $`\epsilon` in the transformation law is $`b_i+da_{ij}+[A_i,a_{ij}]` in a common frame. A further change by $`1+\epsilon u_i` adds $`u_j-u_i` to $`a_{ij}` and $`\nabla_{\mathrm{ad}}u_i` to $`b_i`. These are precisely degree one cocycles and degree zero coboundaries for the total Čech complex with differential $`\delta+(-1)^p\nabla_{\mathrm{ad}}` in Čech degree $`p`. The kernel in degree zero consists of global horizontal infinitesimal gauges.

The same bookkeeping locates the obstruction to lifting across a small extension of local Artin rings with square-zero kernel $`I` annihilated by the maximal ideal. Lift the transition functions and connection forms locally, using smoothness of $`H` and freeness on charts. The failures of the two displayed equations in their multiplicative and connection versions have order $`I`. They give an adjoint-valued function on triples and a one-form on doubles. Associativity on quadruples makes the first a Čech cocycle. Applying the connection transformation successively on a triple says that the Čech difference of the second equals the covariant derivative of the first, up to the total-complex sign chosen for the defects. Changing the lifts adds a total coboundary. Consequently the obstruction lies in $`H^2(C_\sigma)\otimes I`, and its vanishing allows corrections of the lifts giving genuine descent.

An obstruction *space* can be large even if all specific lifting problems under consideration have zero obstruction. The commutative example below will separate these issues.

## Duality and the dimension count

*Lemma 14.2.* For a flat bundle $`F`, integration of the evaluation pairing gives perfect pairings between $`H^i_{\mathrm{dR}}(X,F)` and $`H^{2-i}_{\mathrm{dR}}(X,F^\vee)`.

*Proof.* Filter both two-term de Rham complexes by form degree. The first pages have entries $`H^q(X,F\otimes\Omega_X^p)`, with $`p,q\in\{0,1\}`, paired by Serre duality with the entries in bidegree $`(1-p,1-q)` for $`F^\vee`. The induced differentials are adjoint up to sign. Indeed the derivative of the evaluation pairing is the sum of the two covariant derivatives paired against the other argument. The trace of the derivative of a class in $`H^1(X,\mathcal O_X)` vanishes in $`H^1(X,\omega_X)`, as can be seen in the principal parts description of Serre duality by taking residues of exact differentials. Thus the pairing descends to a perfect pairing on the next page by elementary duality of finite complexes. Higher differentials vanish because there are just two columns. A filtered pairing perfect on complementary graded pieces is perfect on the original spaces, by induction on the length of the filtration.

Choose an invariant nondegenerate symmetric form on $`\mathfrak h`, using a nondegenerate form on the center and the Killing form on the semisimple summand. The choice identifies $`\mathfrak h_\sigma` with its dual as a flat bundle. Write $`d=\dim H` and $`a=\dim H^0(C_\sigma)`. Then

$$`\dim H^2(C_\sigma)=a.`

Riemann–Roch for the two terms gives

$$`\begin{aligned} \chi(C_\sigma)&=\chi(\mathfrak h_\sigma) -\chi(\mathfrak h_\sigma\otimes\omega_X)\\ &=(2-2g)d. \end{aligned}`

The degrees of the two copies of the adjoint bundle cancel. Subtracting the two end contributions from the Euler characteristic and changing sign yields the dimension formula

$$`\dim H^0(T_\sigma Y)=(2g-2)d+2a.`

The virtual dimension, the alternating sum for the tangent complex, is $`(2g-2)d`. It remains fixed as $`a` varies. In the rank two family $`d=4` while $`a` goes from two to four at the split point. This proves the jump asserted at the beginning.

On $`H^1(C_\sigma)` the same pairing is alternating, since two degree one classes anticommute under cup product and the coefficient pairing is symmetric. On the entire tangent complex this is the linear shadow of a zero-shifted symplectic structure. The construction of a *closed* shifted form, a stronger assertion than nondegeneracy at each point, is the mapping-stack theorem in \[C-PTVV, §2\]. The degree shift can be read directly. The two tangent arguments contribute shifts totaling two, and integration over the curve consumes de Rham degree two.

## A derived equation with zero derivative

Consider the topological presentation of a compact complex curve by one vertex, $`2g` loops and one two-cell with attaching word

$$`r=\prod_{i=1}^g [A_i,B_i], \qquad [A,B]=ABA^{-1}B^{-1}.`

Framed Betti systems are cut out in $`H^{2g}` by $`r=1`. The derived version takes the homotopy fiber of $`r:H^{2g}\to H` at $`1`, then divides by simultaneous conjugation to forget the framing. This follows by mapping the cell attachment pushout into $`BH`. Here the Betti presentation serves as an independent computation of tangent dimensions over $`\mathbb C`.

At the trivial representation the derivative of each commutator vanishes, and the infinitesimal conjugation map vanishes too. Thus the three-term tangent complex has zero differentials and terms

$$`\mathfrak h\longrightarrow \mathfrak h^{2g}\longrightarrow\mathfrak h.`

For a torus the relation is identically one. Every classical point of the framed representation scheme lifts through every small extension by smoothness of the torus. Even so, the derived fiber retains a final copy of its Lie algebra. For $`\mathbb G_m` use a parameter $`u=z-1` near the identity. The two-term resolution for $`u=0` pulls back along the constant word to the complex with differential multiplication by zero. Its degree $`-1` cohomology is the whole structure sheaf. This is the algebra of a redundant equation entered into the derived fiber.

For a noncommutative group the same derivative can hide an actual obstruction. Take $`g=1`, $`H=\operatorname{GL}_2`, and the first-order pair $`I+\epsilon U,I+\epsilon V` at the trivial system. Multiplication modulo $`\epsilon^3` gives

$$`[I+\epsilon U,I+\epsilon V] =I+\epsilon^2(UV-VU).`

Adding arbitrary second-order corrections to the two matrices leaves this coefficient unchanged. With $`U=E_{12}` and $`V=E_{21}` it is $`\operatorname{diag}(1,-1)`, so no second-order commuting lift exists. The trace of this obstruction vanishes. Its scalar component could never have been detected by this calculation.

## A local model for quasi-smoothness

*Definition 14.3.* A derived scheme locally of finite presentation is quasi-smooth if its cotangent complex is perfect of Tor-amplitude in $`[-1,0]`. For a derived Artin stack of level one we ask this on a smooth atlas. Equivalently its perfect cotangent complex has Tor-amplitude in $`[-1,1]` \[C-AG, Lemma 8.1.2\]. Tor-amplitude in $`[a,b]` means that derived tensor with each discrete module gives cohomology only in that interval.

Locally a quasi-smooth derived scheme is a derived zero locus of a section of a vector bundle on a smooth scheme \[C-AG, Corollary 2.1.11\]. In coordinates, if $`f_1,\ldots,f_r` are functions on a smooth affine scheme $`U`, take the free graded-commutative algebra over $`\mathcal O_U` on $`\eta_1,\ldots,\eta_r` of degree $`-1` with $`d\eta_i=f_i`. It represents the derived zero locus because it is the pullback of the Koszul resolution of the origin of affine $`r`-space. The tangent at a point $`u` of that locus has terms

$$`T_uU\xrightarrow{df(u)} k^r`

in degrees zero and one. Linearizing the equations produces the arrow. A smooth group quotient adds an infinitesimal action term on the left in degree $`-1`.

For $`Y` the perfectness of the tangent complex in families follows from the perfect de Rham pushforward on the proper smooth curve, as in \[C-AG, §10\]. Theorem 14.1 bounds its geometric fibers in degrees $`[-1,1]`, and perfect complexes have their Tor-amplitude detected on geometric fibers. Thus $`Y` is quasi-smooth. We can now ask what the final term measures for a *sheaf* on $`Y`. The next chapter turns that question into a computation with infinite resolutions.

## A transverse direction at a split system

Take $`E=L\oplus M` with distinct complex flat lines and $`g\geq2`. The endomorphism bundle with connection splits as two copies of the trivial system and the two systems $`F=L\otimes M^{-1}` and $`F^\vee`. There are $`4g` diagonal tangent dimensions and $`2g-2` dimensions in each off-diagonal block by the calculation in Exercise 14.2. A diagonal automorphism $`(s,t)` acts on the off-diagonal blocks with characters $`s/t` and $`t/s`. The central scalars therefore act trivially on these deformations even though they act nontrivially on an evaluation bundle.

Let $`u\in H^1_{\mathrm{dR}}(X,F)` and $`v\in H^1_{\mathrm{dR}}(X,F^\vee)`. Compose endomorphisms and take cup products in the cohomology of the endomorphism bundle. The square of the off-diagonal class with entries $`u,v` is the diagonal class

$$`\begin{pmatrix}u\smile v&0\\0&v\smile u\end{pmatrix}.`

Integration identifies the two entries with opposite numbers by graded commutativity of cup product with the coefficient factors interchanged. Perfect duality says that every nonzero $`u` admits some $`v` making the first number nonzero. The diagonal matrix then has zero trace and nonzero traceless part. In contrast, a single upper triangular class squares to zero by matrix multiplication.

This computation exhibits a pairing on the tangent directions that the dimension count alone cannot recover. It has the expected behavior under change of frame. Rescaling $`u` by $`s/t` and $`v` by $`t/s` leaves the pairing unchanged. It also has the same trace cancellation as the commutator of two matrices in the surface calculation. Establishing an entire formal local presentation from a quadratic term like this would require a theorem controlling the higher terms. We use only the cup product calculation.

## Problems on obstruction spaces

*Exercise 14.1.* Compute the three tangent dimensions at a rank $`n` irreducible complex system and at the corresponding projective system for $`\operatorname{PGL}_n`. Include the case $`n=1`.

*Hint.* Use the splitting of endomorphisms into scalars and trace-free matrices.

*Solution 14.1.* Schur's lemma gives a one-dimensional space of horizontal endomorphisms. In degrees $`-1,0,1` the dimensions are $`1,(2g-2)n^2+2,1`. The adjoint representation of the projective group identifies with the trace-free summand, with no horizontal vectors. Its dimensions are $`0,(2g-2)(n^2-1),0`. For $`n=1` these are the flat line dimensions $`1,2g,1` and the zero triple for the trivial group. The formula presupposes existence of the irreducible system under consideration.

*Exercise 14.2.* Let $`L,M` be distinct rank one complex local systems. Calculate the dimension of the space of extension classes of $`M` by $`L` in the category of flat bundles. What changes when the two become isomorphic?

*Hint.* Choose local splittings and read the upper right entries of the gluing and connection matrices.

*Solution 14.2.* The off-diagonal entries satisfy the additive cocycle equations at the start of this chapter with coefficients in $`F=L\otimes M^{-1}`. Indeed two strictly upper triangular entries multiply to zero, so the equations are exactly linear. Changing splittings adds coboundaries. The classes form $`H^1_{\mathrm{dR}}(X,F)`. A nonzero horizontal map of flat lines is an isomorphism, so $`F` and its dual have no horizontal sections when $`L` and $`M` differ. Duality and Euler characteristic give $`2g-2`. For $`L\simeq M` the two end groups both have dimension one and the answer is $`2g`.

*Exercise 14.3.* For the map $`r` of the surface presentation, prove that a tangent tuple $`(U_i,V_i)` at the trivial $`\operatorname{GL}_n`-representation lifts to order two exactly when $`\sum_i[U_i,V_i]=0`, using Lie brackets here. Find a liftable tuple with noncommuting first pair for $`g=2`.

*Hint.* The linear coefficient of every group commutator is zero.

*Solution 14.3.* Each factor contributes its Lie bracket to the quadratic coefficient independently of second-order corrections. The product adds these coefficients. Thus the stated condition is necessary, and if it holds we may take all second-order corrections zero modulo $`\epsilon^3`. For $`n\geq2` choose $`(E_{12},E_{21})` and $`(E_{21},E_{12})`. Their brackets cancel. This pair even lifts to all orders by swapping the two group elements, since the second commutator is the inverse of the first.

*Exercise 14.4.* Compare the derived zero loci on $`\mathbb A^1` defined by $`t^2` and by the pair $`(t^2,t^3)`. Find the tangent dimensions at the origin and compute their negative cohomology sheaves.

*Hint.* Perform an invertible change of the degree $`-1` generators.

*Solution 14.4.* Both Jacobians vanish at zero. The degree zero tangent dimension is one for each and the degree one dimensions are one and two respectively. The first Koszul complex has no negative cohomology since $`t^2` is a nonzero divisor. In the second replace $`\eta_2` by $`\eta_2-t\eta_1`. Its differential vanishes and the algebra splits as the first Koszul complex tensored with an exterior generator of degree $`-1`. Hence $`H^{-1}=k[t]/(t^2)` and all lower groups vanish. The two classical truncations agree. Their derived enhancements record different relations.

*Figure 14. Why a tangent dimension can jump.*

For a rank-two flat bundle on a genus-two curve let $`a` be the dimension of the horizontal endomorphisms. Duality gives the same dimension for the obstruction space, and the Euler characteristic gives $`8+2a` first-order directions before quotienting by symmetries. The bars compare an irreducible system, a sum of distinct characters and two copies of one character. Subtracting the two outside terms gives eight in all three rows.

# 15. What a resolution remembers

How many skyscraper sheaves can there be at a single point? Take $`R=k[t]/(t^2)` and put $`\kappa=R/(t)`. The standard procedure in homological algebra replaces $`\kappa` by a free resolution, cuts the resolution into longer and longer finite pieces and takes their colimit. On the spectral side this procedure can give a different object from the one we started with. Identifying the difference explains both the prefix in *ind-coherent* and the need for a condition on support.

## Two completions of finite objects

Work first with a quasi-smooth affine derived scheme $`Z` of finite type over $`k` and coordinate differential graded algebra $`R`. The category $`\operatorname{QCoh}(Z)` is the unbounded derived category of $`R`-modules, with its differential graded or stable infinity-categorical enhancement understood. A mapping complex records all the groups of maps into shifts as well as their compositions. Colimits and limits below are derived.

An object $`P` is compact if the mapping complex from $`P` commutes with filtered colimits. For instance $`R` is compact because mapping from it returns the underlying complex. Finite iterated cones, shifts and retracts of $`R` are compact too. These are called perfect objects. They exhaust the compact objects here. One way to see the converse is to resolve any module by successively adjoining free generators, killing the kernels that arise at the previous stages. Each generator has differential involving finitely many earlier generators. Finite closed collections of generators give a filtered system of finite cell submodules with colimit the resolution. If the module is compact its identity factors in the derived category through one of these finite pieces, which makes the module a retract.

*Definition 15.1.* Write $`\operatorname{Coh}(Z)` for the full subcategory of complexes with bounded cohomology finitely generated over $`H^0(R)`. In the affine setting under consideration define

$$`\operatorname{IndCoh}(Z) =\operatorname{Ind}(\operatorname{Coh}(Z)).`

Ind-completion formally adds filtered colimits and makes the original objects compact. For stacks the construction requires descent, using the ind-coherent pullback formalism \[C-IC\]. Our affine computations apply on smooth charts.

The affine hypothesis and quasi-smoothness ensure that perfect complexes are coherent. This inclusion gives two comparison functors running in opposite directions.

$$`\begin{aligned} \Xi &: \operatorname{QCoh}(Z)\to\operatorname{IndCoh}(Z),\\ \Psi &: \operatorname{IndCoh}(Z)\to\operatorname{QCoh}(Z). \end{aligned}`

The first extends the inclusion of perfect objects into coherent ones by filtered colimits. The second extends the inclusion of coherent objects into all modules. For a perfect $`P` and a coherent $`F` the two mapping complexes from $`P` to $`F` agree. Compactness of $`P` on both sides extends the agreement to a filtered colimit of $`F`'s. Mapping out of a filtered colimit of perfect objects takes a limit, giving $`\Xi\dashv\Psi`. Since $`\Psi\Xi` agrees with the identity on perfect objects and both functors are continuous, the adjunction unit is invertible. Thus $`\Xi` is fully faithful.

On a smooth finite type affine scheme bounded coherent complexes are perfect, by finite local free resolutions over regular local rings. The two completions agree there. This familiar case offers little guidance at a singular point.

## A counit with a nonzero cone

Return to $`R=k[t]/(t^2)`. The sequence of copies of $`R` with differential multiplication by $`t` in every negative degree, ending at $`R` in degree zero, resolves $`\kappa`. Indeed the image and kernel of multiplication by $`t` both equal $`(t)`. Write $`P_m` for the finite subcomplex in degrees $`-m,\ldots,0`. The inclusions $`P_m\to P_{m+1}` preserve the differential and the augmentations to $`\kappa`.

Denote by $`\kappa_c` the coherent object inserted directly into $`\operatorname{IndCoh}(Z)`. The colimit of the finite pieces there is $`\Xi(\kappa)`. Their augmentations induce the counit

$$`\Xi(\kappa)\longrightarrow\kappa_c.`

Under $`\Psi` it becomes an isomorphism because filtered colimits of modules are exact and the entire resolution has the required cohomology. Yet the counit itself fails to be invertible.

*Proposition 15.2.* The cone of this counit is a nonzero ind-coherent object killed by $`\Psi`.

*Proof.* If the counit were invertible, the compactness of $`\kappa_c` would make its inverse factor through some $`P_m`. Applying $`\Psi` exhibits $`\kappa` as a retract of a perfect complex. This would imply that $`\operatorname{Ext}_R^j(\kappa,\kappa)` vanishes for all sufficiently large $`j`, since the assertion holds for each $`P_m` in the first variable. But applying $`\operatorname{Hom}_R(-,\kappa)` to the entire free resolution makes every differential zero. Hence

$$`\operatorname{Ext}_R^j(\kappa,\kappa)=k \quad\text{for every }j\geq0.`

This contradiction proves the claim about the cone. The claim about $`\Psi` follows from exactness.

The proof locates the issue in a particular interchange of operations. Resolving the target of a map from a *perfect* source by increasingly long finite complexes causes no trouble. The source $`\kappa_c` is compact in the ind-coherent category, while $`\kappa` fails to be compact in the quasi-coherent one. The mapping complexes from these sources can therefore behave differently on that colimit.

## Which direction of singularity?

For a quasi-smooth $`Z` write $`Z^{\mathrm{cl}}` for its classical truncation and $`\mathcal H^1(T_Z)` for the degree one cohomology sheaf of its tangent complex. The space of singularities is the classical relative spectrum

$$`\operatorname{Sing}(Z)= \operatorname{Spec}_{Z^{\mathrm{cl}}} \operatorname{Sym}\bigl(\mathcal H^1(T_Z)\bigr).`

In particular its geometric points above $`z` form the *dual* of $`H^1(T_zZ)`. This dualization matters. The vectors in the obstruction space supply the linear functions on that fiber.

In the zero locus description of Chapter 14 a point over $`z` is a covector $`\xi\in(k^r)^*` annihilating the image of $`df(z)`. Thus in coordinates the equations for the classical space are

$$`f_i(z)=0,\qquad \sum_i\xi_i\,\partial_j f_i(z)=0`

for all relevant $`i` in the first set and all $`j` in the second. Scaling all the $`\xi_i` preserves these equations. A subset invariant under nonzero scaling is called conical. Smooth points have only the zero covector. For $`t^2=0` we obtain $`t^2=2t\xi=0`, giving a whole line over the reduced origin. A support condition can now distinguish the origin of this line from the entire line, although the underlying scheme has only one point.

*Definition 15.3 (singular support).* On an affine chart use the graded ring of functions on $`\operatorname{Sing}(Z)`, assigning degree two to functions linear in the covectors. Its action through even Hochschild cohomology supplies graded central operations on $`\operatorname{IndCoh}(Z)` \[C-AG, §4.1\]. For coherent $`F`, the singular support $`\operatorname{SS}(F)` is the support of its graded self-Ext module for this ring. For a closed conical subset $`W` we write $`\operatorname{IndCoh}_W(Z)` for the full category with singular support contained in $`W`.

Here is the operational meaning of the containment for arbitrary objects. For every homogeneous function $`u` of degree $`d` vanishing on $`W`, ask that the localization

$$`\operatorname*{colim}\bigl( F\xrightarrow{u} F[d]\xrightarrow{u} F[2d] \longrightarrow\cdots\bigr)`

vanish. Equivalently all maps from compact tests to shifts of $`F` must be killed by powers of $`u`, with the power allowed to depend on the map. This equivalence follows by commuting compact tests through the colimit and using that compact tests detect zero. For a compact $`F` the identity map itself can be used. The action, its compatibility on charts and descent to stacks are substantive theorems \[C-AG, §§3–4, 8\]. The support condition can be imposed chart by chart. A global supply of coordinate functions on the stack is unnecessary.

*Theorem 15.4 (zero section, imported).* For quasi-smooth stacks in our setting the image of $`\Xi` is exactly $`\operatorname{IndCoh}_{0}(Z)`, where $`0` means the entire zero section \[C-AG, Theorem 4.2.6 and Corollary 8.2.8\].

For the dual numbers, Proposition 15.2 excludes $`\kappa_c` from the image of $`\Xi`, since the counit is invertible on that image. Any closed conical subset of a line containing a nonzero point is the entire line. Hence $`\operatorname{SS}(\kappa_c)` is that full line. Meanwhile $`\Xi(\kappa)` has support in the zero section. This conclusion uses the imported theorem to identify the cohomological operator geometrically. The mere existence of Ext groups in large degrees would not identify a specific direction in a higher dimensional fiber.

## A purely derived point

An even smaller example keeps the derived equation and removes its ambient variable. Put

$$`Z=\operatorname{Spec}k \times_{\mathbb A^1}^{\mathbf R}\operatorname{Spec}k`

with both points at the origin. Its algebra is $`B=k[\eta]` with $`|\eta|=-1`, $`\eta^2=0`, $`d\eta=0`. The augmentation sends $`\eta` to zero. A semifree resolution of the augmentation module is obtained by adjoining $`B`-basis elements $`e_j` for $`j\geq0` with

$$`|e_j|=-2j,\quad de_j=\eta e_{j-1}\ (j>0),\quad de_0=0.`

Every $`\eta e_j` is the boundary of $`e_{j+1}`, and the only surviving class is $`e_0`. The augmentation sends $`e_0` to one and the rest to zero. Mapping this resolution into $`k` leaves one copy of $`k` in each nonnegative even degree and zero differential.

The degree two chain map carrying $`e_j` to $`e_{j-1}` for $`j>0` and killing $`e_0` commutes with the differential, including at $`e_1`. Its $`m`-th power followed by augmentation evaluates nontrivially on $`e_m`. We have proved the algebra identity

$$`\operatorname{Ext}_B^\bullet(k,k)=k[u], \qquad |u|=2.`

This is the one-dimensional calculation underlying the degree convention in Definition 15.3. It also gives a direct test for the geometry of a redundant relation. In the classical truncation, an ordinary point has no positive self-Ext of its residue field. The derived point has a polynomial family of operations on that same residue field.

## Boundedness and the apparent paradox

The comparison $`\Psi` is an equivalence on the bounded-below portions for the usual t-structures \[C-IC, §1\]. More generally, if $`W` contains the zero section, the restricted comparison

$$`\Psi_W:\operatorname{IndCoh}_W(Z) \longrightarrow \operatorname{QCoh}(Z)`

has this property with the support category's t-structure \[C-AG, Proposition 4.4.5, and C-I, §1.6 for the spectral case\]. Bounded below means vanishing in all degrees below some integer. The inverse on bounded-below objects need not be the colimit-preserving section $`\Xi` applied without any truncation.

For instance, if $`\Xi(\kappa)` were bounded below in the ambient ind-coherent category, then its counit to the bounded object $`\kappa_c` would be an isomorphism by the bounded-below comparison. Proposition 15.2 rules this out. The difference is essential in the construction of the Langlands functor. One first finds bounded-below lifts of the outputs *on compact inputs*, then extends the resulting functor by colimits. Interchanging these stages can give the wrong lift.

## A calculation in two independent directions

It is possible to see a proper nonzero linear support without classifying all the modules on a singular space. Take two degree $`-1` exterior algebras $`B_1,B_2` as in the derived point calculation and put $`D=B_1\otimes_k B_2`. The augmentation module $`k` has two polynomial operators $`u,v` of degree two on its self-Ext, as verified in Exercise 15.3. In this coordinate model the singular operators identify with the lowering operators of the two resolutions, up to nonzero scalar choices for each coordinate. This is the Koszul duality calculation of \[C-AG, §§5–6\], applied separately to the two derived intersections.

Consider the cone $`K` of the map $`u:k\to k[2]`. The covariant mapping complex from $`k` converts the defining triangle into a triangle of modules over the polynomial ring on $`u,v` at the level of graded cohomology and its long exact sequence. The map in the sequence is multiplication by $`u`, injective in every degree. Consequently

$$`\operatorname{Ext}^{\bullet}_D(k,K) \simeq \bigl(k[u,v]/(u)\bigr)[2]`

as graded modules, where the shift follows the cohomological convention. Localization at $`v` leaves a nonzero result, while localization at $`u` kills the entire module.

Why does this describe the support of the object itself? The augmentation module generates the coherent category under finite cones and shifts. Indeed its classical truncation is the only simple module, and the standard finite Postnikov filtration of a bounded coherent object has finite-dimensional vector spaces as its layers. It follows that the augmentation module compactly generates the ind-completion. Localizing the triangle at $`u` makes the map invertible, so $`K` is supported on the line $`u=0`. The calculation with the compact generator shows that the localization at $`v` of $`K` is nonzero. Closed conical support therefore equals that line. In this example the ordinary support consists of a single point throughout. The choice of a particular cohomology operation has selected a direction above it.

## Problems on resolutions and support

*Exercise 15.1.* Replace $`t^2` by $`t^m` for $`m\geq2`. Construct a free resolution of the residue field and determine its singular support as a coherent object.

*Hint.* Calculate the annihilators of $`t` and $`t^{m-1}`.

*Solution 15.1.* In $`k[t]/(t^m)` the annihilator of $`t` is $`(t^{m-1})` and that of $`t^{m-1}` is $`(t)`. Alternating multiplication by these elements, with last differential multiplication by $`t`, gives the resolution. Maps into the residue field again yield one copy of $`k` in every nonnegative Ext degree. The compactness argument of Proposition 15.2 rules out membership in the image of $`\Xi`. At the origin the derivative $`mt^{m-1}` vanishes, so the singular fiber is a line. Theorem 15.4 and conical closedness force full support on the line.

*Exercise 15.2.* Compute the reduced space of singularities of $`xy=0` in the plane. What changes if one instead takes the derived zero locus of $`(xy,x^2y)`?

*Hint.* The second equation is $`x` times the first. Compare their differentials on the zero locus.

*Solution 15.2.* The first equations are $`xy=x\xi=y\xi=0`. They give the three coordinate axes in affine three-space after reduction. For the pair one gets $`xy=0` and $`(\xi_1+x\xi_2)(y,x)=0`. The fiber is a line at every point away from the origin and a plane at the origin. In fact the change of coordinate $`\xi'_1=\xi_1+x\xi_2` exhibits the reduced space as the old one times an affine line.

*Exercise 15.3.* In the derived point calculation replace the single variable $`\eta` by two independent exterior variables of degree $`-1`. Compute the graded dimensions and multiplication of self-Ext for the augmentation.

*Hint.* Tensor the two semifree resolutions over the ground field.

*Solution 15.3.* The tensor product is semifree, filtering by total index, and resolves $`k` by the Künneth formula over a field. A pair $`(i,j)` contributes one generator in degree $`2(i+j)` after mapping to $`k`, with zero differential. The two lowering operations have even degree, so they commute. The monomial $`u^iv^j` followed by augmentation evaluates on the corresponding pair and vanishes on the others of that total degree. Hence the algebra is $`k[u,v]` with both degrees two. Degree $`2m` has dimension $`m+1` and odd degrees vanish.

*Exercise 15.4.* Let $`u` be a positive even central operation. Suppose $`u^a` kills the identity of $`F` and $`u^b` kills the identity of $`G`. If $`F\to E\to G` is a distinguished triangle, prove a bound on the power killing $`E`.

*Hint.* Factor the action on $`E` through the shifted first object.

*Solution 15.4.* Write $`d=|u|`. The composite of $`u^b_E:E\to E[bd]` with $`E[bd]\to G[bd]` is zero by naturality. Exactness of maps out of $`E` gives a factorization through $`F[bd]`. Following by $`u^a` on $`E[bd]` now gives zero by naturality on the first arrow. Thus $`u^{a+b}_E=0`. The exponent can increase in an extension even while the closed support bound is preserved.

*Figure 15. A class every two degrees.*

The two-periodic model can be seen on $`R=k[u]/(u^2)`. Resolve the residue field by free rank-one modules, with multiplication by $`u` at every step. The kernel and image of each internal differential equal $`(u)`. Applying $`\operatorname{Hom}_R(-,k)` turns all the arrows into zero. The displayed strip places the original complex above its cochain dual, with the augmentation suppressed.

The one-step repetition here is special to the dual numbers. Shifting by two is still a chain map and gives the even operator used in complete-intersection support. Iterating the shift carries the generator in degree zero to nonzero classes in every even degree. Keeping only the dimensions of the terms would fail to explain how those classes are related.

# 16. Nilpotent directions

Return to the nonsplit flat bundle with connection $`d+N\alpha`. The endomorphism $`N` commutes with monodromy. It is also nilpotent. These two elementary observations locate a nonzero point of the space used to restrict the spectral category. A scalar endomorphism commutes with the same monodromy, yet every nonzero scalar is excluded. This chapter derives both assertions, then follows the allowed directions through a parabolic reduction.

## From an obstruction to a horizontal section

For $`Y=\operatorname{LocSys}_H(X)`, the fiber of $`\operatorname{Sing}(Y)` at $`\sigma` has underlying vector space

$$`\begin{aligned} H^1(T_\sigma Y)^\vee &\simeq H^2(C_\sigma)^\vee\\ &\simeq H^0_{\mathrm{dR}}(X,\mathfrak h_\sigma^\vee). \end{aligned}`

The first isomorphism uses Theorem 14.1 and the second uses Lemma 14.2. The dual on the last line is intrinsic. No invariant form has entered this identification. In families it gives a description of the classical stack of singularities by pairs $`(\sigma,A)`, with $`A` a horizontal section of the coadjoint bundle \[C-AG, Corollary 10.4.7\]. Isomorphisms carry one section to the other.

In the terminology of \[C-AG\] these pairs are Arthur parameters. The terminology here refers to the indicated geometric data. In particular, choosing a homomorphism of $`\operatorname{SL}_2` into a centralizer is no part of this definition. At a nonsemisimple local system such a centralizer may even be solvable while it contains nonzero nilpotent elements in its Lie algebra.

*Definition 16.1.* The nilpotent cone in $`\mathfrak h^*` is the zero fiber of the invariant quotient

$$`\mathfrak h^*\longrightarrow \operatorname{Spec}\bigl((\operatorname{Sym}\mathfrak h)^H\bigr)`

over the image of zero, considered as a closed subset. The spectral global nilpotent cone $`\mathcal N` consists of pairs $`(\sigma,A)` for which the values of $`A` are nilpotent in this sense. It is closed and conical. We set

$$`\mathcal S_G=\operatorname{IndCoh}_{\mathcal N}(Y).`

To verify the one-point test for nilpotence, choose a homogeneous invariant polynomial $`p` of positive degree. It evaluates on $`A` to a globally defined function on $`X`, since changing the frame has no effect. On the projective connected curve every such function is constant. In families over an affine classical test $`S`, the same argument uses $`\Gamma(X\times S,\mathcal O)=\Gamma(S,\mathcal O)`. Hence vanishing at a fixed $`x` suffices, even for families. Taking all the polynomials proves the criterion \[C-AG, Lemma 11.1.4\]. Their homogeneity gives invariance under scaling.

It is easy to use the wrong test for reductive groups. After identifying $`\mathfrak h^*` with $`\mathfrak h` by an invariant form, the equation that $`\operatorname{ad}A` be nilpotent allows arbitrary central components. Invariant linear functions detect these components. For a torus every linear function is invariant, so the entire nilpotent cone is the origin. At the opposite extreme, the zero section of $`\operatorname{Sing}(Y)` is always allowed over every local system, regardless of the eigenvalues of its monodromy.

For $`H=\operatorname{GL}_n`, the trace pairing identifies coadjoint sections with horizontal endomorphisms of the standard flat bundle. If every positive-degree homogeneous invariant vanishes, the coefficients below the leading term of the characteristic polynomial vanish. Cayley–Hamilton gives $`A^n=0`. Conversely put a nilpotent $`A` in strictly upper triangular form. Conjugation by a diagonal one-parameter subgroup with strictly decreasing integer weights takes $`A` to zero in the limit at the origin. An invariant polynomial has the same value at $`A` and at zero. Thus in this case Definition 16.1 is exactly ordinary matrix nilpotence.

## Four rank two tests

Take complex rank two systems. A horizontal endomorphism is a matrix commuting with monodromy. We compute the allowed subsets of this vector space in a frame. The stabilizer still acts by conjugation, and this action must be retained when the frame is forgotten.

For an irreducible system the commutant consists of scalars by Schur's lemma. Its dimension is one and its nilpotent subset is zero. The spectral stack can therefore have a nonzero obstruction space at a point whose permitted singular directions are all zero.

For a sum $`L\oplus M` of distinct flat lines, the two off-diagonal spaces of horizontal maps vanish. The commutant consists of diagonal matrices. Again only zero is nilpotent. This point is reducible. Thus reducibility alone does not imply the presence of additional directions.

For $`L\oplus L` the commutant is the entire matrix algebra. Nilpotence requires trace and determinant to vanish. Writing the traceless matrix as

$$`A=\begin{pmatrix}a&b\\c&-a\end{pmatrix}`

gives the equation $`a^2+bc=0`. In the three-dimensional traceless space this is a quadratic cone of dimension two. Its gradient $`(2a,c,b)` vanishes precisely at the origin. Every nonzero point has a one-dimensional image equal to its kernel.

For the family $`d+cN\alpha` with $`c\ne0` of Chapter 13, the commutant is $`kI+kN`. Its nilpotent subset is the line $`kN`. The conjugation action of the invertible elements of this commutant on that line is trivial because the algebra is commutative. At $`c=0` the line sits in the two-dimensional cone just computed. Fixing a nonzero point of the line along the family gives a concrete specialization of allowed pairs.

The last calculation can be made scheme-theoretically for the horizontal condition. A global endomorphism of the trivial underlying bundle over an affine parameter base is a matrix with entries in the parameter ring. Writing it as $`\left(\begin{smallmatrix}a&b\\u&d\end{smallmatrix}\right)`, horizontality is the system

$$`cu=0,\qquad c(d-a)=0.`

It comes from $`c[N,A]=0` because $`\alpha` is a fixed nonzero form. The equations for nilpotence add $`a+d=0` and $`ad-bu=0`. Away from $`c=0` these imply $`a=d=u=0` in characteristic zero. At zero they give the quadratic cone again. Taking the closure of the punctured family alone would leave only the line there. Thus points visible over the generic parameter need not exhaust the allowed directions over a special parameter.

## Multiplicity spaces

*Proposition 16.2.* Suppose a semisimple complex local system has isotypic decomposition

$$`E=\bigoplus_{i=1}^s E_i\otimes V_i`

with pairwise nonisomorphic irreducible systems $`E_i` and nonzero multiplicity spaces $`V_i`. In these coordinates the allowed singular directions are the product of the ordinary nilpotent cones of the $`\operatorname{End}(V_i)`. In particular a nonzero direction occurs exactly when some multiplicity exceeds one.

*Proof.* The horizontal maps between different irreducible factors vanish. Each horizontal endomorphism of $`E_i` is scalar. Expanding in bases of the $`V_i` gives the full algebra of horizontal endomorphisms as the product of the $`\operatorname{End}(V_i)`. A power of the corresponding operator on $`E` acts by that power on each multiplicity space. It vanishes exactly when the same power vanishes in every factor. If the individual operators are nilpotent, the maximum of their indices works simultaneously. Finally a one-dimensional space supports only the zero nilpotent, while in any larger dimension a single elementary off-diagonal matrix provides a nonzero example.

The semisimplicity hypothesis has done real work. For a nonsplit self-extension of a line the semisimplification would predict a full two-dimensional nilpotent cone. The actual cone of the preceding family is a line. Replacing a stack by closed conjugacy classes can thus change both the parameter and its singular directions.

## Flags and the support of induction

Let $`P\subset H=\operatorname{GL}_n` stabilize a flag, with Lie algebra $`\mathfrak p` of block upper triangular matrices and Levi quotient $`M`. A flat $`P`-reduction is a monodromy-stable flag in the underlying local system. The two maps

$$`\operatorname{LocSys}_M \xleftarrow{q}\operatorname{LocSys}_P \xrightarrow{p}\operatorname{LocSys}_H`

take associated graded and forget the flag respectively. At a fixed reduction, the singular codifferential for $`p` restricts a coadjoint covector from $`\mathfrak h` to $`\mathfrak p`. The codifferential for $`q` pulls a covector back from $`\mathfrak m` along the quotient. These directions follow by dualizing the maps on degree one tangent cohomology and using de Rham duality.

*Lemma 16.3.* Suppose the restriction to $`\mathfrak p` of the trace covector of $`A` is the pullback of a nilpotent trace covector on the Levi quotient. Then $`A` preserves the flag and acts nilpotently on the full vector space.

*Proof.* For a two-step flag write the testing matrix and $`A` as

$$`B=\begin{pmatrix}R&S\\0&T\end{pmatrix}, \qquad A=\begin{pmatrix}a&b\\c&d\end{pmatrix}.`

Their trace pairing is $`\operatorname{tr}(aR)+\operatorname{tr}(cS)+\operatorname{tr}(dT)`. The pullback condition makes it independent of $`S`. Nondegeneracy of the rectangular trace pairing forces $`c=0`, and testing diagonal blocks fixes $`a,d` as the prescribed nilpotent matrices. The same test on each strictly upper block of a longer flag eliminates every lower block. Now $`A` is block upper triangular with nilpotent diagonal blocks. Its characteristic polynomial is the product of those of the diagonal blocks, hence a power of the variable. Cayley–Hamilton finishes the proof.

For zero Levi covector the calculation admits all strictly block upper triangular $`A`. This is a reason to expect nonzero singular directions when inducing from a category with zero singular support. The calculation gives an upper bound on support. Equality for a specific direct image does not follow, since a direct image could even vanish.

There is also a converse observation about pairs in type A. If a horizontal nilpotent $`A` is nonzero, the sequence of kernels

$$`0\subset\ker A\subset\ker A^2\subset\cdots\subset E`

defines a proper nontrivial flag after repeats are removed and the full space is included. Horizontality gives a flag of flat subbundles by transport. The operator takes each term to the preceding one and induces zero on the associated graded. Thus each such direction can be seen over a reduction with zero Levi covector. The flag depends on the direction. An arbitrary stable flag of the underlying system may fail this test.

For general reductive groups the support theorem for spectral Eisenstein series \[C-AG, Proposition 13.2.6\] asserts that the ind-coherent direct image along $`p` after exceptional pullback along $`q` preserves the respective nilpotent support conditions. Its proof uses support estimates for these functors, together with the analogue of the calculation above. Those estimates and the categorical generation statements of \[C-AG, §13.3\] are stronger than any assertion about the set of possible flags.

## Two cones on different stacks

On the automorphic side, a classical cotangent vector of $`\operatorname{Bun}_G` is a Higgs field, a section of the coadjoint bundle tensored with $`\omega_X`. The automorphic global nilpotent cone asks for nilpotent values of that field. A homogeneous invariant of degree $`m` evaluates to an $`m`-differential. It can vanish at one point without vanishing everywhere. On the spectral side we have used horizontal sections without the canonical line factor. Their invariants are functions constant along $`X`.

For example, on a curve of genus at least two a nonzero regular one-form has a zero because its divisor has degree $`2g-2`. As a Higgs field for $`\mathbb G_m` it is nilpotent at that point and fails to be nilpotent globally. The spectral one-point test would give a false answer here. Keeping the two cones separate will be crucial in stating the correspondence.

## A nilpotent that cannot come from a commuting triple

For the nonsplit two-dimensional family the centralizer algebra $`kI+kN` is abelian under the commutator bracket. If an $`\mathfrak{sl}_2`-triple $`(e,h,f)` in that centralizer had $`e=N`, its relation $`[h,e]=2e` would contradict $`[h,e]=0`. Thus one can have a perfectly good nonzero allowed section with no such commuting triple. In the full algebra of matrices the familiar choice

$$`e=E_{12},\qquad f=E_{21},\qquad h=\operatorname{diag}(1,-1)`

does form a triple, but $`f` and $`h` do not commute with the original monodromy. The difference lies in the ambient Lie algebra in which one asks the question.

For a semisimple local system of type A the calculation changes. Proposition 16.2 identifies a product of full matrix algebras as the horizontal endomorphisms. On each Jordan block of a nilpotent operator of size $`m`, take basis vectors $`v_0,\ldots,v_{m-1}` with $`ev_i=v_{i-1}` for $`i>0` and $`ev_0=0`. Define

$$`\begin{aligned} hv_i&=(m-1-2i)v_i,\\ fv_i&=(i+1)(m-1-i)v_{i+1}, \end{aligned}`

with $`fv_{m-1}=0`. The weight differences give $`[h,e]=2e` and $`[h,f]=-2f`. Subtracting the two consecutive coefficients of $`f` gives $`m-1-2i`, including at the endpoints with missing coefficients zero. Hence $`[e,f]=h`. Direct sums over the Jordan blocks in each multiplicity space give horizontal operators satisfying all three relations. This elementary construction shows exactly where semisimplicity helped.

## Problems on nilpotence

*Exercise 16.1.* Let $`E` be a nonsplit extension of two distinct complex flat lines $`M` by $`L`. Compute the horizontal endomorphism algebra and its nilpotent subset.

*Hint.* First show that every endomorphism preserves $`L`. Then compare the pushout and pullback of the extension class.

*Solution 16.1.* The composite $`L\to E\to E\to M` vanishes because $`L,M` are nonisomorphic simple systems. The endomorphism induces scalars $`a` on $`L` and $`b` on $`M`. In a splitting by local frames the extension cocycle changes by a coboundary under an off-diagonal entry, so $`(a-b)` times the extension class must vanish. The class is nonzero, hence $`a=b`. Subtracting that scalar leaves a map factoring through $`M\to L`, necessarily zero. The algebra is the scalars and its only nilpotent is zero.

*Exercise 16.2.* For a trivial three-dimensional local system let $`A` have Jordan type $`(2,1)`. Describe the variety of complete flags $`L\subset P` lowered by $`A`, meaning $`A(L)=0`, $`A(P)\subset L`, and $`\operatorname{im}A\subset P`.

*Hint.* Separate $`P=\ker A` from all other planes.

*Solution 16.2.* Put $`I=\operatorname{im}A` and $`K=\ker A`. Then $`I` is a line in the plane $`K`. If $`P=K`, any line of $`K` works, giving a projective line. Otherwise $`A(P)=I` and hence $`L=I`. Every plane through $`I` works with this $`L`, giving a second projective line including its limit $`P=K`. The two families meet in the single flag $`(I,K)`. Thus the reduced variety is the union of two projective lines meeting in a point.

*Exercise 16.3.* For a block upper triangular matrix with diagonal blocks of nilpotence indices $`m_1,\ldots,m_r`, prove that $`\sum_i m_i` is an upper bound for its index. Show that the bound can be sharp.

*Hint.* Apply powers to the largest term of the flag first.

*Solution 16.3.* The power $`A^{m_r}` maps the full space into the penultimate flag term because it kills the last quotient. On that term $`A^{m_{r-1}}` lowers by another step. Continuing kills the entire space. A single Jordan block of size $`\sum_i m_i` with the flag made from consecutive initial segments of its Jordan chain induces one block of size $`m_i` on each quotient. It attains the bound.

*Exercise 16.4.* Let $`H` be a torus of rank $`r`. Find the dimension of each singular fiber of $`Y`, its permitted subset and the spectral category. Explain why these conclusions do not justify taking the classical truncation of $`Y`.

*Hint.* The coadjoint action is trivial. Recall the redundant equation in the surface presentation.

*Solution 16.4.* All constant coadjoint sections are horizontal, giving dimension $`r`. Invariant linear functions force the permitted subset to be zero. Theorem 15.4 identifies the category with $`\operatorname{QCoh}(Y)`. This category still uses the derived structure sheaf. Already the redundant relation for a single torus coordinate contributes a degree $`-1` generator on the Betti side. In the de Rham case \[C-AG, Remark 11.2.7\] describes the corresponding derived point factor for $`\mathbb G_m`. Its residue module has the positive Ext groups calculated in Chapter 15, which disappear on truncating that factor.

# 17. The spectral action

Suppose a student offers to diagonalize all Hecke operators by finding enough eigensheaves. There are two difficulties. Even for a single endomorphism of a vector space, eigenspaces can miss the extension data in a Jordan block. And in the categorical problem one has natural transformations relating different operators, including maps coming from tensor products and from moving points together. What kind of decomposition could retain both extensions and the relations among operations?

Start with an ordinary module $`M` over $`k[z]`. The endomorphism given by $`z` acts on $`M` before any decomposition has been found. In the derived category one can go further. Every complex $`P` of $`k[z]`-modules acts by $`P\otimes_{k[z]}^{\mathbf L}M`. Taking $`P=k[z]/(z-a)` detects a kernel as well as a cokernel. Taking $`P=k[z,(z-a)^{-1}]` removes the part supported at $`a`. The spectral action puts constructions of this sort at the disposal of the automorphic category.

## Where the half twist enters

Write $`B=\operatorname{Bun}_G(X)` and let $`P_0` be the trivial bundle. Use the determinant line $`\mathcal D` on $`B` with fiber at $`P` given by

$$`\begin{aligned} \mathcal D_P&=\det R\Gamma(X,\mathfrak g_P)\\ &\quad\otimes\det R\Gamma(X,\mathfrak g_{P_0})^{-1}. \end{aligned}`

Here $`\mathfrak g_P` is the adjoint bundle, and determinant of a perfect complex uses the inverse determinant for odd degrees. The constant factor normalizes the value at $`P_0`. The tangent complex of $`B` at $`P` is $`R\Gamma(X,\mathfrak g_P)[1]`. Shifting by one inverts determinant, and taking the dual inverts it again. Thus $`\mathcal D` agrees with the determinant of the cotangent complex up to the constant normalization.

*Definition 17.1.* Write $`\mathcal A_G` for the category $`\operatorname{DMod}_{1/2}(B)` of half-twisted algebraic D-modules. Use the gerbe of square roots of $`\mathcal D` and the nontrivial character of its band $`\mu_2`. In local trivializations of the gerbe this is the ordinary category of D-modules, glued with the indicated twisting.

More explicitly, the objects of the gerbe over a map $`S\to B` are lines $`K` on $`S` equipped with an identification $`K^{\otimes2}\simeq\mathcal D|_S`. An automorphism of this data acts by a sign. On the indicated part of the D-module category the negative sign acts by minus the identity. A choice of theta characteristic on $`X`, a square root of $`\omega_X`, supplies a trivialization as recalled in \[C-I, §§1.1.1–1.1.6\]. This gives an equivalence with the ordinary D-module category. The twist is retained because it aligns the Hecke action with the usual representations of $`H`, avoiding an extra central gerbe in the representation data.

On a smooth affine variety, a left D-module is a module for the algebra generated by functions and vector fields, with the commutator of a vector field and a function given by differentiation. An $`\mathcal O`-locally free example of finite rank is a flat bundle. The category here includes complexes of arbitrary D-modules on the stack, defined by descent on smooth charts, with the half twist just described. Passing to the full category is essential for the colimits used below.

## Evaluation and collision

Write $`\mathcal Q=\operatorname{QCoh}(Y)`, a symmetric monoidal category under derived tensor product with unit $`\mathcal O_Y`. An action on a presentable stable category $`\mathcal C` assigns a functor

$$`\mathcal Q\times\mathcal C\longrightarrow\mathcal C, \qquad (P,F)\longmapsto P\star F`

preserving colimits separately, with coherent identifications for the unit and for $`(P\otimes Q)\star F\simeq P\star(Q\star F)`. Coherence includes the agreement of the two ways of reassociating four factors and all higher versions of this agreement.

There is a natural such action on $`\mathcal S_G`. On a chart, tensoring by a perfect complex preserves the singular support bound. Indeed a finite cell object is built from shifts of the unit by cones and retracts, and localization of central operations commutes with these constructions. Extension by colimits gives the quasi-coherent action. The assertion glues by the support formalism \[C-AG, §§4, 8\].

Now consider the automorphic side. Recall the evaluation bundle $`\mathcal V_x` from Chapter 13. The identities

$$`\begin{aligned} \mathcal V_x\otimes\mathcal W_x &\simeq (V\otimes W)_x^{\mathrm{univ}},\\ (\mathcal V_x)^\vee &\simeq (V^\vee)_x^{\mathrm{univ}} \end{aligned}`

follow by forming associated bundles for the same universal torsor. For a tuple of points $`(x_i)` labeled by representations $`(V_i)` we can form the tensor product of the evaluation bundles. On the diagonal $`x_i=x_j` the corresponding labels combine by tensor product. The variables also move horizontally because the universal torsor lives on $`X_{\mathrm{dR}}\times Y`.

On the automorphic side Hecke modifications at distinct points commute by independence of the local data. At coincident points one uses convolution and geometric Satake. This supplies the same tensor law for labels with the compatibility at collisions coming from fusion. The parallel between the two pictures is compelling. Still, tensor laws for labels alone do not prove that every relation among their spectral images holds on the automorphic side.

## From the Ran space to a localization

The Ran space of $`X` records finite nonempty subsets of $`X`. It is assembled from the powers $`X^I` for finite nonempty index sets $`I`, identifying tuples obtained by repeating entries along diagonals. Union gives a multiplication. For the spectral action use its de Rham version and the category $`\mathcal R=\operatorname{Rep}(H)_{\mathrm{Ran}}` of representation data spread over it. In the presentation by finite powers, one uses representations at each index together with D-module coefficients on $`X^I` and the identifications along diagonals that tensor the labels in each fiber of a surjection of index sets. We use the categorical construction in \[C-Outline, §§4.2–4.3\]. The nonempty convention can be used with the corresponding nonunital formulation of the Ran product.

There are two ways to use an object of $`\mathcal R`. On bundles it acts by Hecke operations, integrated against the given coefficients. On $`Y` one evaluates the universal local system with the given labels and integrates out the moving points by de Rham pushforward with the conventions of \[C-Outline\]. Denote the latter monoidal functor by

$$`\operatorname{Loc}^{\mathrm{spec}}: \mathcal R\longrightarrow \mathcal Q.`

For a normalized delta coefficient at a single point $`x`, the output is $`\mathcal V_x`. In a family it remembers the entire complex of the integration. Preserving only a numerical Euler characteristic would lose information about maps between such outputs.

*Theorem 17.2 (spectral action, imported).* The functor $`\operatorname{Loc}^{\mathrm{spec}}` is a localization with fully faithful right adjoint. The Hecke action of $`\mathcal R` on $`\mathcal A_G` factors through this localization. In particular $`\mathcal A_G` carries a canonical $`\mathcal Q`-action in which $`\mathcal V_x` acts by the corresponding normalized Hecke functor $`\mathsf H_{V,x}` \[C-Outline, Corollary 4.5.5 and C-I, Theorem 1.2.4\].

The crucial geometric assertion is the vanishing of the action of every object in the kernel of localization. Here is the category theory that explains why that suffices. Let $`L:\mathcal R\to\mathcal Q` be an exact localization of stable categories with fully faithful right adjoint $`J`. For an exact functor $`T` killing $`\ker L` the unit

$$`R\longrightarrow JLR`

becomes invertible after applying $`L`, by the triangle identities and the invertible counit. Its cone therefore belongs to the kernel. Applying $`T` gives a natural equivalence $`T\simeq TJL`. A proposed factor must agree with $`TJ` because $`LJ\simeq\operatorname{Id}`. This also proves uniqueness of the descended natural transformations by restriction along $`J`.

For an action, use this argument for the functor to endofunctors. The product $`JP\otimes JQ\to J(P\otimes Q)` supplied by the monoidal localization has invertible image under $`L`. Its cone is killed by $`T`, so after applying $`T` it supplies the required product compatibility. The coherence diagrams descend since they can be checked after precomposing with the localization in each variable. Colimit preservation follows as well. The comparison from a colimit of $`JQ_i` to $`J(\operatorname{colim}Q_i)` becomes invertible after $`L`. This argument explains the formal descent. It does not prove the geometric vanishing in Theorem 17.2.

## Consequences before any equivalence

*Proposition 17.3.* The endofunctor $`\mathsf H_{V,x}` has both left and right adjoint $`\mathsf H_{V^\vee,x}` in the normalization of Theorem 17.2. If $`V` is a character it is an autoequivalence.

*Proof.* The coevaluation and evaluation maps of the finite rank bundle $`\mathcal V_x` give the unit and counit for the two action functors. The triangle identities hold after applying the action because they hold for the dual bundle. Symmetry gives both adjunctions. If $`V` is one-dimensional, both tensor products with the dual are the unit, so the two functors are mutually inverse.

For $`H=\operatorname{GL}_2` and $`V` its defining representation, the two idempotents $`(1\pm\tau)/2` of $`V^{\otimes2}`, with $`\tau` interchanging factors, split it into the symmetric square and determinant. The action turns this into an actual direct sum of functors

$$`\mathsf H_{V,x}^2\simeq \mathsf H_{\operatorname{Sym}^2 V,x} \oplus\mathsf H_{\det V,x}.`

The determinant summand is invertible. Consequently if $`\mathsf H_{V,x}F` vanishes then $`F` vanishes. More generally for any nonzero finite-dimensional $`V`, the trace map composed with insertion of the identity in $`V^\vee\otimes V` multiplies by $`\dim V`, invertible in $`k`. Thus the identity functor is a retract of $`\mathsf H_{V^\vee,x}\mathsf H_{V,x}`. This proof applies to objects and to conservativity on morphisms by taking cones.

## A fiber with prescribed eigenvalue

Fix a point $`\sigma:\operatorname{Spec}k\to Y` and make the category of complexes of vector spaces a $`\mathcal Q`-module through $`\sigma^*`. Define the categorical base change

$$`\mathcal A_{G,\sigma} =\operatorname{Vect}_k \otimes_{\mathcal Q}\mathcal A_G.`

The relative tensor product is universal for separately continuous functors balanced over $`\mathcal Q`. Denote the base change functor by $`b_\sigma`. Its balancing constraint gives

$$`b_\sigma(\mathsf H_{V,x}F) \simeq \sigma(V)_x\otimes b_\sigma(F).`

The compatibility for tensor products and moving points comes from the full action. The equality lives in the base-changed category. Producing a distinguished eigensheaf in the original category and proving uniqueness there require further arguments.

An elementary module calculation shows the importance of this qualification. For $`R=k[z]`, the objects $`R/(z-a)` and $`R/(z-a)^2` have identical ordinary set-theoretic support. On the second object multiplication by $`z-a` is nonzero. Even derived restriction to the point gives isomorphic underlying complexes of vector spaces for these two modules. Their respective two-term free resolutions have differential $`(z-a)` and $`(z-a)^2`, and both differentials become zero at $`a`. The original objects can be distinguished by their module structures. The spectral action remembers the operations on the ambient category as well as the behavior of its fibers.

## Problems on spectral operators

*Exercise 17.1.* Let $`P` be a vector bundle of constant rank $`n>0` acting in a $`k`-linear $`\mathcal Q`-module category. Prove that acting by $`P` is injective on the groups of morphisms in every degree. Does this imply fullness?

*Hint.* Use the categorical trace to retract a map after tensoring.

*Solution 17.1.* Given a map $`P\star F\to P\star E[j]`, insert coevaluation into $`F`, act by $`P^\vee` on the map, then evaluate onto $`E[j]` and divide by $`n`. For a map induced by $`f:F\to E[j]` this procedure returns $`f` by naturality and the trace of the identity. It supplies a left inverse on morphisms. Fullness fails already for ordinary vector spaces. With $`P=k^2` and $`F=E=k`, scalar maps give only scalar matrices in the four-dimensional endomorphism space.

*Exercise 17.2.* Let $`R=k[z]`. Show that a colimit-preserving exact functor on the derived category of $`R`-modules with values in a stable presentable category factors through inversion of $`z` if it kills $`R/(z)`.

*Hint.* Show that multiplication by $`z` becomes invertible first on $`R`, then on arbitrary objects.

*Solution 17.2.* The cone of multiplication by $`z` on $`R` is $`R/(z)`, so the map becomes an isomorphism. The class of objects for which multiplication by $`z` becomes invertible is stable under shifts, cones and colimits. It contains the free rank one generator and therefore all modules, using a free resolution. Inverting $`z` on $`M` gives the colimit of repeated multiplication by $`z`. The functor identifies this colimit with the image of $`M`. Restricting the functor to localized modules yields the desired factor.

*Exercise 17.3.* For $`H=\operatorname{SL}_2`, let $`T_m` be the Hecke functor at $`x` labeled by $`\operatorname{Sym}^m(k^2)`. Establish the direct sum recursion for $`T_1T_m` for $`m\geq1`.

*Hint.* Multiply binary forms and identify the kernel using the invariant alternating tensor.

*Solution 17.3.* Write $`V=k^2` with basis $`s,t`. The multiplication map $`V\otimes\operatorname{Sym}^m V\to\operatorname{Sym}^{m+1}V` is onto on monomials. The map $`f\mapsto s\otimes tf-t\otimes sf` embeds $`\operatorname{Sym}^{m-1}V` in its kernel. It is equivariant because the alternating tensor is invariant. The dimensions of the domain of multiplication and its target differ by $`m`, which is the dimension of this embedded space. Polarization divided by $`m+1` splits multiplication equivariantly in characteristic zero. Applying the spectral action gives $`T_1T_m\simeq T_{m+1}\oplus T_{m-1}` with $`T_0` the identity.

*Exercise 17.4.* Let $`K=k[z]/(z-a)`. Compute the iterated derived tensor product of $`m\geq1` copies of $`K` over $`k[z]` as a complex of $`k`-vector spaces. What does the answer say about the effect of applying a point restriction twice?

*Hint.* Leave one factor unresolved and resolve all others.

*Solution 17.4.* The remaining $`m-1` factors each contribute a two-term complex with multiplication by $`z-a`. After tensoring with $`K` all differentials are zero. In degree $`-j` there are $`\binom{m-1}{j}` copies of $`k` for $`0\leq j\leq m-1`. In particular $`K\otimes^{\mathbf L}_{k[z]}K\simeq K\oplus K[1]`. The endofunctor given by derived restriction followed by forgetting back to the ambient ring is therefore not idempotent. Its higher terms record the self-intersection of the point.

*Figure 17. An action through localization.*

Consider the action on the automorphic category obtained by applying Hecke functors at moving points. The upper path shows the direct construction. The lower path first forms an object on the spectral stack and then acts by that object. The triangular comparison supplies the action of quasi-coherent sheaves with all its tensor compatibilities.

A useful test is to take a source object killed by spectral localization. Acting by it must give the zero endofunctor. Vanishing on that kernel is a necessary check, while the theorem provides the actual coherent descent. Following a single representation through evaluation at a point checks a smaller piece of the diagram. It leaves the action at collisions to be verified.

# 18. The global unramified theorem

There is a seemingly small choice to make before writing down the theorem. Which way should the arrow point? An equivalence can be inverted, but its construction has a preferred direction. Starting on the automorphic side we can test an object against Hecke translates of a single distinguished object. This yields spectral data, and the tests have a precise normalization. Starting with an individual local system would force us first to produce a compatible family of eigensheaves and then to understand its extension across every singular stratum.

## The functor being asserted to be invertible

Continue with $`k,X,G,H` as in Chapter 13, and fix a theta characteristic on $`X` for the constructions involving a square root. Use the notation

$$`\begin{aligned} Y&=\operatorname{LocSys}_{H}(X),\\ \mathcal Q&=\operatorname{QCoh}(Y),\\ \mathcal A_G&=\operatorname{DMod}_{1/2}(\operatorname{Bun}_G),\\ \mathcal S_G&=\operatorname{IndCoh}_{\mathcal N}(Y). \end{aligned}`

The two final categories carry the actions of $`\mathcal Q` from Chapter 17. Let $`W_G` be the vacuum Poincaré object of \[C-I, §1.3\], constructed from the global nondegenerate Whittaker character. Part IV describes the geometric construction. Here its role is to specify which object is used to take a coefficient. Write $`\operatorname{Map}` for the full complex of maps.

Consider the continuous functor $`\mathcal Q\to\mathcal A_G` sending $`P` to $`P\star W_G`. Its right adjoint $`L_{\mathrm c}` is characterized by

$$`\begin{aligned} &\operatorname{Map}_{\mathcal Q}(P,L_{\mathrm c}F)\\ &\qquad\simeq \operatorname{Map}_{\mathcal A_G}(P\star W_G,F). \end{aligned}`

The symbol $`\mathrm c` stands for coarse. Taking $`P=\mathcal O_Y` recovers the ordinary coefficient as derived global sections of $`L_{\mathrm c}F`. Varying $`P` retains the entire object. The right side has the correct variance in $`P` because it occurs in the source of a mapping complex.

There is a preferred continuous lift $`\mathbb L_G` of $`L_{\mathrm c}` through $`\Psi_{\mathcal N}:\mathcal S_G\to\mathcal Q`, specified by the requirement that compact automorphic inputs have bounded-below images. This construction is already a theorem \[C-I, Theorem 1.6.2 and Corollary 1.6.5\]. It uses the boundedness issue of Chapter 15. The compatibility with the spectral action is proved in \[C-I, §1.7\].

*Theorem 18.1 (global unramified de Rham geometric Langlands, imported).* Let $`X` be a smooth projective connected curve over an algebraically closed field of characteristic zero, and $`G` a connected reductive group with Langlands dual $`H`. With these conventions the functor

$$`\mathbb L_G:\mathcal A_G \xrightarrow{\ \sim\ }\mathcal S_G`

is an equivalence of presentable stable $`k`-linear categories, linear over $`\mathcal Q`. In particular the equivalences

$$`\mathbb L_G(P\star F) \simeq P\otimes\mathbb L_G(F)`

are compatible with units, tensor products and morphisms of spectral objects.

We use the result of the five-paper project by D. Arinkin, D. Beraldo, J. Campbell, L. Chen, J. Faergeman, D. Gaitsgory, K. Lin, S. Raskin and N. Rozenblyum. See the construction in \[C-I\] and the conclusion in \[C-V\]. The term *conjecture* survives in the papers' titles and in the labels of statements to be proved. Theorem 18.1 is the result in the specified setting. The present chapter derives consequences of it. The proof of the full result is imported.

The word *global* refers to the complete curve, and *unramified* specifies that no marked points with prescribed singularities or level structure have been inserted. On the automorphic side there is no global nilpotent restriction on all the D-modules in Theorem 18.1. On the spectral side the nilpotent bound is imposed on singular support in the derived stack. Omitting either the word *derived* or the support condition changes what the equation says.

## Recovering the distinguished object

*Proposition 18.2.* The image of $`W_G` under $`\mathbb L_G` is canonically identified with $`\Xi(\mathcal O_Y)`. For each $`P\in\mathcal Q` we have

$$`\mathbb L_G(P\star W_G)\simeq\Xi(P).`

*Proof.* For any $`F\in\mathcal A_G` take the chain of natural identifications

$$`\begin{aligned} &\operatorname{Map}_{\mathcal A_G}(P\star W_G,F)\\ &\simeq\operatorname{Map}_{\mathcal Q} (P,\Psi_{\mathcal N}\mathbb L_GF)\\ &\simeq\operatorname{Map}_{\mathcal S_G} (\Xi P,\mathbb L_GF). \end{aligned}`

The first uses the coarse adjunction and the defining lift. The second uses $`\Xi\dashv\Psi_{\mathcal N}`. Since $`\mathbb L_G` is an equivalence, both sides describe representable functors on the whole spectral category. Yoneda identifies their representing objects. Taking the unit gives the first assertion.

In particular $`P\mapsto P\star W_G` is fully faithful, since $`\Xi` is. Taking $`P=Q=\mathcal O_Y` in the corresponding comparison of mapping complexes gives

$$`\operatorname{End}_{\mathcal A_G}(W_G) \simeq R\Gamma(Y,\mathcal O_Y).`

This is an equality of derived endomorphism algebras. Even when degree zero functions are only constants, higher or lower cohomology of the right side requires a separate computation. A proof of the global theorem that first assumed this equality in order to establish full faithfulness would risk circularity. The proof strategy in Part IV isolates independently accessible endomorphism information.

The image $`\Xi(\mathcal Q)` is the portion with zero singular support. Under the equivalence it corresponds to the tempered automorphic category \[C-I, §5.1\]. For the consequences here one can specify this portion directly as the full subcategory formed by $`P\star W_G`. The intrinsic automorphic definition uses the local spherical category. Identifying the two descriptions is part of the cited theory.

## An idempotent that remembers its adjunction

Let $`i:\mathcal Q\to\mathcal A_G` denote the functor $`P\mapsto P\star W_G`. Its right adjoint is $`L_{\mathrm c}`. Proposition 18.2 makes the unit an isomorphism. Thus

$$`\Pi=iL_{\mathrm c}\quad\text{satisfies}\quad \Pi^2\simeq\Pi.`

The counit $`\Pi F\to F` has a cone $`K_F` with no maps from the image of $`i` in any degree. Indeed applying $`L_{\mathrm c}` to the counit makes it invertible by the triangle identity. Then adjunction gives

$$`\operatorname{Map}_{\mathcal A_G}(iP,K_F)=0.`

Conversely an object right orthogonal to every $`iP` is killed by $`L_{\mathrm c}`, since we can test against $`P=L_{\mathrm c}F` and examine the identity map. This describes exactly what the coarse coefficient forgets.

This is a decomposition by a triangle. A direct sum would require a splitting. The orientation of the orthogonality is essential. In a category of representations of the quiver $`1\to2`, the object $`P_2=(0\to k)` is projective, and there are no derived maps from it to $`S_1=(k\to0)`. There is nevertheless a nonsplit exact sequence

$$`0\to P_2\to(k\xrightarrow{1}k) \to S_1\to0.`

A section would have to be the identity at vertex one and zero at vertex two, contrary to compatibility with the arrow. This small example explains the logical gap between a projector with an adjunction and a product decomposition of categories.

## The torus and the sign

When $`G` is a torus, Chapter 16 gives $`\mathcal N=0` and Theorem 15.4 identifies $`\mathcal S_G` with $`\mathcal Q`. The projector is then the identity. The explicit torus transform in \[C-I, §1.5\] is the enhanced Fourier–Mukai transform composed with the inversion automorphism of the automorphic torus in the convention of that paper. The inversion is visible in the finite abelian calculation

$$`\widehat f(\chi)=\sum_b f(b)\chi(b).`

If $`T_a f(b)=f(b+a)` then the substitution $`u=b+a` gives $`\widehat{T_af}(\chi)=\chi(-a)\widehat f(\chi)`. Using $`\chi(-b)` in the kernel reverses this sign. The finite calculation explains why a choice of translation direction and a choice of Fourier kernel have to be matched. The identification of the geometric functor uses the cited kernel construction.

For $`\mathbb G_m` there is a second convention to watch. Degree components on one side correspond to weights of a stabilizer on the other. Passing to a connected Picard variety and discarding the stabilizer can yield a correct equivalence for the abelian variety while omitting whole families of objects of the stack equivalence. The pointwise calculation below illustrates why even irreducible parameters retain this phenomenon.

## The irreducible fiber

A local system is irreducible if it has no reduction as a local system to a proper parabolic. For $`\operatorname{GL}_n` this says its monodromy has no proper nonzero invariant subspace. For a general connected reductive group the classical automorphism group $`S_\sigma` of an irreducible system is a finite extension of the center in the sense that $`S_\sigma/Z(H)` is finite \[C-I, §6\]. Its Lie algebra is central, so the only allowed nilpotent direction is zero. For $`\operatorname{GL}_n` we saw the same assertion directly by Schur's lemma.

Write $`U\subset Y` for the irreducible open. On $`U` the support category is $`\operatorname{QCoh}(U)`. Using localization of singular support for an open immersion \[C-AG, §4.5 and §8\], base change of Theorem 18.1 along $`U\to Y` gives

$$`\operatorname{QCoh}(U) \otimes_{\mathcal Q}\mathcal A_G \simeq\operatorname{QCoh}(U).`

For a $`k`-point $`\sigma` of $`U`, the action on $`\operatorname{Vect}_k` factors through restriction to $`U`. Associativity of the relative tensor product now gives

$$`\mathcal A_{G,\sigma}\simeq \operatorname{Vect}_k.`

This is the categorical multiplicity one statement for an irreducible parameter. The point is equipped with its actual fiber functor. Replacing the point by its residual gerbe would retain a category of stabilizer representations in the base change.

There is a functor from the fiber back to the automorphic category induced by $`\sigma_*:\operatorname{Vect}_k\to\mathcal Q`. It forgets the Hecke eigenstructure. Its effect on simplicity deserves care. Let $`F_\sigma` denote the underlying D-module obtained by applying it to the generator with the cohomological normalization of \[C-I, §6.1.1\]. More precisely the generator corresponds to $`k` shifted by the dimension of the twisted unipotent bundle stack used for the Whittaker coefficient minus $`\dim\operatorname{Bun}_G`.

*Theorem 18.3 (structure of the underlying eigensheaf, imported).* For an irreducible $`\sigma`, $`F_\sigma` is a regular holonomic object of the D-module heart with characteristic variety contained in the automorphic nilpotent cone. Over the algebraically closed field it decomposes as

$$`F_\sigma\simeq \bigoplus_{\rho\in\operatorname{Irr}(S_\sigma)} F_{\sigma,\rho}^{\oplus\dim\rho},`

with pairwise nonisomorphic simple constituents. For $`g\geq2` and $`G` with connected center, the characteristic cycle is the cycle of the scheme-theoretic zero fiber of the Hitchin map \[C-I, Theorem 6.1.3\]. These conclusions use additional results on eigensheaves as well as the equivalence.

For rank $`n` irreducible systems of $`\operatorname{GL}_n`, $`S_\sigma=\mathbb G_m`. Its irreducible representations have dimension one and are indexed by all integers. The decomposition of the underlying object therefore has infinitely many distinct summands. The category in which eigenstructure is remembered is nevertheless equivalent to vector spaces. There is no conflict. An endomorphism preserving every eigenconstraint has fewer choices than an endomorphism of an underlying D-module after those constraints have been forgotten.

## How strong is the conclusion?

The equivalence identifies mapping complexes in all degrees and preserves compactness. It also transports functors and natural transformations respecting the spectral action. An equality of trace functions, even on a large set of test points, would make a much weaker assertion. In the other direction the categorical theorem by itself does not specify a Frobenius action over a finite field. Its hypotheses concern an algebraic curve in characteristic zero.

The map of the next part can now be read as a sequence of independent demands. Construct the object that fixes the normalization. Prove the boundedness needed to obtain the preferred lift. Control the functor on data induced from proper parabolics. Finally show that no extra multiplicity remains over the irreducible open. These demands have different geometric content. The adjacent calculations in this chapter used the final equivalence and should be read as consequences when following the proof in the other direction.

## Problems on equivalence and fibers

*Exercise 18.1.* Suppose an equivalence $`\Phi:\mathcal A_G\to\mathcal S_G` is $`\mathcal Q`-linear. For an invertible line $`L` on $`Y` and integer $`m`, show that $`F\mapsto L\otimes\Phi(F)[m]` has the same two properties. If $`\Phi(W_G)=\Xi(\mathcal O_Y)`, when does the new functor preserve this normalization?

*Hint.* Apply $`\Psi_{\mathcal N}` to the proposed normalized value.

*Solution 18.1.* Tensoring by the inverse line and shifting by $`-m` give the inverse correction. The symmetry of tensor product and compatibility of the action with shifts provide linearity. The corrected value on $`W_G` is $`\Xi(L[m])`. If it is isomorphic to $`\Xi(\mathcal O_Y)`, full faithfulness gives $`L[m]\simeq\mathcal O_Y`. Evaluating at the trivial system forces $`m=0`, since the two fibers are one-dimensional in a single degree. The remaining condition is $`L\simeq\mathcal O_Y`, with a chosen trivialization if the normalization includes a specified identification.

*Exercise 18.2.* Prove that an equivalence of presentable stable categories preserves compact objects, and deduce the compact form of Theorem 18.1.

*Hint.* Apply an inverse equivalence to a filtered diagram and its colimit.

*Solution 18.2.* If $`D` is compact and $`\Phi` an equivalence with inverse $`J`, maps from $`\Phi D` to a filtered colimit identify with maps from $`D` to the colimit of the images under $`J`, since equivalences preserve colimits. Compactness interchanges the mapping functor with that colimit. Transport back to see compactness of $`\Phi D`. Using $`J` proves essential surjectivity on compacts. By the compact description of the support category in \[C-AG, §11.2\], the resulting equivalence identifies compact automorphic D-modules with $`\operatorname{Coh}_{\mathcal N}(Y)`.

*Exercise 18.3.* Let $`\sigma` be the point $`\operatorname{Spec}k\to B\mathbb G_m` defined by the trivial torsor. Compute $`\sigma^*` and its right adjoint on rational representations. Explain the multiplicities in $`\sigma_*k`.

*Hint.* A rational representation is a direct sum of its integer weight spaces.

*Solution 18.3.* Pullback forgets the grading. Maps of vector spaces from $`\bigoplus_j V_j` into $`W` form the product of the spaces of maps $`V_j\to W`. This product is precisely the space of degree-preserving maps into the graded object with $`W` in every degree. That is the right adjoint. Thus $`\sigma_*k` contains each character exactly once. This calculation concerns the classifying stack alone and models the effect of the stabilizer in Theorem 18.3.

*Exercise 18.4.* In the quiver example calculate the right adjoint to the inclusion $`i` sending a complex $`V` to $`(0\to V)`. Write the counit triangle for $`F=(A\xrightarrow{f}B)`. When does it split?

*Hint.* Use the complex of maps from the projective at the second vertex.

*Solution 18.4.* A map from $`(0\to V)` amounts to a map $`V\to B` with no condition at vertex one. This gives evaluation at vertex two as right adjoint, also in the derived category since the corresponding representable is projective. The counit triangle begins $`(0\to B)\to(A\to B)\to(A\to0)`. A section of the second map would identify the composite $`A\to B` with zero up to homotopy. Conversely a nullhomotopy of $`f` identifies the arrow with the zero arrow in the derived diagram category, yielding a splitting. For ordinary vector spaces this occurs precisely for $`f=0`.

*Exercise 18.5.* Let $`\mathcal C` be a $`\mathcal Q`-module category and let $`E` be an object in it. The functor $`P\mapsto P\star E` has a right adjoint $`R_E`. For every dualizable $`P` prove an isomorphism

$$`R_E(P\star F)\simeq P\otimes R_E(F).`

Identify which step of your proof would need replacement for arbitrary $`P`.

*Hint.* Test against $`Q\in\mathcal Q` and move the dual from one side of the mapping complex to the other.

*Solution 18.5.* By adjunction the complex of maps from $`Q` to the left side is the complex of maps from $`Q\star E` to $`P\star F`. Duality turns it into maps from $`(P^\vee\otimes Q)\star E` to $`F`. Applying the adjunction again gives maps from $`P^\vee\otimes Q` to $`R_E(F)`. Duality in $`\mathcal Q` identifies this with maps from $`Q` to the right side. Every step is natural in $`Q`, so Yoneda proves the isomorphism. Without a dual we cannot move the factor between arguments. If dualizable objects generate under colimits and $`R_E` is continuous, one can instead extend the formula from those generators. Continuity of a right adjoint requires justification in this argument.

# 19. The Whittaker coefficient as a functor

Imagine that the spectral category is still unknown. Someone hands us the action of quasi-coherent sheaves and permission to ask just one scalar question of an automorphic object. How should we choose the question? In this chapter we make that choice and use adjunction to turn it into a family of questions. In the next five chapters we will see why the answers detect a whole object.

Throughout Part IV take $`X` smooth, projective and connected over an algebraically closed field $`k` of characteristic zero, and $`G` connected reductive. Use de Rham local systems. We write $`Y=\operatorname{LS}_{\check G}`, $`Q=\operatorname{QCoh}(Y)` and

$$`\begin{aligned} \mathcal D&=\operatorname{DMod}_{1/2}(\operatorname{Bun}_G),\\ \mathcal S&=\operatorname{IndCoh}_{\mathrm{Nilp}}(Y). \end{aligned}`

Both are modules for $`Q`. Mapping objects below are complexes, and scalar endomorphisms will mean degree-zero endomorphisms only when the degree is indicated. We keep the half twist even when a choice makes it invisible. In particular, formulas for pullbacks from a twisted category include the trivialization on the source specified by the construction.

## A linear functional with a symmetry

Take a finite field $`F` and a nontrivial additive character $`\psi:F\to\mathbb C^\times`. On the space of functions on $`F` consider

$$`c(f)=\sum_{u\in F} f(u)\psi(-u).`

If $`T_a f(u)=f(u+a)`, substitution gives $`c(T_a f)=\psi(a)c(f)`. Conversely any functional with this transformation law is determined by its value on the delta function at zero, because $`\delta_b=T_{-b}\delta_0`. Thus the kernel character and the eigencharacter have opposite signs. This small sign is a useful test when passing to sheaves and their duals.

*Lemma 19.1.* Let a finite group $`N` act on a complex vector space $`V` by $`\rho`, and let $`\chi` be a one-dimensional character. The operator

$$`e_\chi=|N|^{-1}\sum_{n\in N}\chi(n)^{-1}\rho(n)`

is the projection onto the subspace on which $`N` acts by $`\chi`.

*Proof.* Left multiplication permutes the sum, giving $`\rho(m)e_\chi=\chi(m)e_\chi`. Each term acts as the identity before averaging on a vector transforming by $`\chi`. Thus the image is contained in the indicated subspace and the restriction to that subspace is the identity. These two facts also prove idempotence.

The lemma supplies an analogy and a warning. Even for a nonzero representation the projection can vanish. The eventual conservativity assertion for geometric Langlands has substantial geometric content. It cannot be deduced by writing down a character.

## Where the additive group comes from

Fix a Borel $`B=TN` and pin the simple root groups. For an upper triangular group the coordinates immediately above the diagonal add under multiplication. All products of two strictly upper triangular entries land farther away. The quotient $`N/[N,N]` for a split reductive group has precisely the simple root coordinates, with the torus acting on them by their respective roots.

Let $`\omega` denote the canonical line. Choose a square root $`\kappa` and use the sum of the positive coroots $`2\check\rho` to make the torus bundle $`T_0=(2\check\rho)(\kappa)`. For a simple root $`\alpha` we have $`\langle\alpha,2\check\rho\rangle=2`. Indeed reflection in $`\alpha` permutes the other positive coroots and exchanges $`\alpha^\vee` with its negative. Comparing the change in their sum with the reflection formula proves the equality. Each simple root line of $`T_0` is consequently $`\omega`.

*Construction 19.2.* Write $`\mathcal N` for the fiber of $`\operatorname{Bun}_B\to\operatorname{Bun}_T` over the specified bundle $`T_0`, with the identification retained. Project an object along each simple coordinate. The resulting additive torsor has a class in $`H^1(X,\omega)`, which the Serre trace identifies with $`k`. Adding the classes defines a morphism

$$`\chi:\mathcal N\longrightarrow\mathbb G_a.`

To see the morphism in families, represent each torsor on a cover by a cocycle and apply the relative trace $`R\Gamma(X,\omega)[1]\to k`. Coboundaries map to zero on classes. Over an affine parameter scheme the class is a regular function by base change, and the trace commutes with restriction. The functions thus descend. Automorphisms of the torsors are still present in $`\mathcal N`.

For $`G=\operatorname{SL}_2` the extension is

$$`0\longrightarrow\kappa\longrightarrow E \longrightarrow\kappa^{-1}\longrightarrow0`

with a compatible determinant trivialization. Its class belongs to $`\operatorname{Ext}^1(\kappa^{-1},\kappa)=H^1(\omega)`. Automorphisms acting trivially on both marked terms form $`H^0(\omega)`. At genus $`g` the extension classes form an affine line while each object carries a $`g`-dimensional additive group of automorphisms. Losing this group before taking a direct image changes the problem.

## A kernel on the stack of bundles

Write $`p:\mathcal N\to\operatorname{Bun}_G` for extension of structure group. On the additive line the exponential connection is multiplicative. In coordinate $`z` the equality $`d(z+w)=dz+dw` identifies pullback under addition with the external tensor product. Use the shifted exponential and the convention for $`\chi` of \[D-I, §1.3\]. The vacuum Poincaré object is

$$`P=p_!\chi^*(\operatorname{exp})\in\mathcal D.`

Two inputs are concealed by this short formula. The pulled-back twisting admits the trivialization used in \[D-I, Corollary 1.3.4\], and the indicated shriek image exists on this holonomic input. One cannot replace the latter assertion by an unrestricted claim that left adjoints to all extraordinary inverse images exist on all objects. The compactness of $`P` is a further result used in the construction.

Mapping out of $`P` gives the vacuum coefficient. Adjunction rewrites this as mapping from the exponential into $`p^!M`. This operation tests a prescribed character of the unipotent coordinates. For a torus there are no such coordinates. The fixed torus bundle is then the neutral object, and $`P` is obtained from that point. Translation by the action provides the other tests.

## A relative mapping complex

For $`F\in Q` write $`F\star M` for the action. The colimit-preserving functor $`W:Q\to\mathcal D`, defined by $`W(F)=F\star P`, has a right adjoint $`L_{\mathrm{c}}`. This is the coarse Langlands functor. Its characterization reads

$$`\operatorname{Map}_Q(F,L_{\mathrm{c}}M) \simeq\operatorname{Map}_{\mathcal D}(F\star P,M).`

At $`F=\mathcal O_Y` the left side is derived global sections. Already on a projective line the line bundle $`\mathcal O(-1)` has zero derived global sections. Thus retaining only the coefficient at the unit can discard information which the relative mapping object retains.

*Proposition 19.3.* Suppose $`Q` is symmetric monoidal, stable, presentable and generated under colimits by compact dualizable objects. Suppose the action preserves colimits in both variables and $`P` is compact. Then $`L_{\mathrm{c}}` preserves colimits and the canonical map

$$`A\otimes L_{\mathrm{c}}M\longrightarrow L_{\mathrm{c}}(A\star M)`

is an equivalence for every $`A`.

*Proof.* A dualizable generator $`F` acts by a functor with continuous right adjoint given by $`F^\vee`. Therefore $`F\star P` is compact. Test preservation of filtered colimits by mapping out of $`F` and using the defining adjunction. These tests are jointly conservative. The right adjoint is exact by stability, so it also preserves finite sums. Arbitrary sums are filtered colimits of finite sums and an exact functor preserving sums preserves colimits.

The displayed map is adjoint to the action of $`A` on the counit. For dualizable $`A`, testing its target against $`F` gives successively

$$`\begin{aligned} &\operatorname{Map}_{\mathcal D}(F\star P,A\star M)\\ &\simeq\operatorname{Map}_{\mathcal D} ((A^\vee\otimes F)\star P,M)\\ &\simeq\operatorname{Map}_Q(A^\vee\otimes F,L_{\mathrm{c}}M)\\ &\simeq\operatorname{Map}_Q(F,A\otimes L_{\mathrm{c}}M). \end{aligned}`

Tracing evaluation and coevaluation identifies the inverse of this composite with the proposed map. Both sides preserve colimits in $`A`, so the assertion extends to the generated category.

## Why lift the answer?

The target $`\mathcal S` has a comparison $`\Psi:\mathcal S\to Q`. On bounded-below objects the comparison is an equivalence with the bounded-below part of $`Q` in the situation at hand. On unrestricted objects it need not recover the extra singular information. There is an apparently easy way to get a lift by sending every answer through the fully faithful zero-support embedding. That choice would confine the whole image to zero support. An equivalence must instead accommodate the nilpotent directions of Chapter 16.

*Imported theorem 19.4* \[D-I, Theorem 1.6.2 and Corollary 1.6.5\]. For every compact $`M` in $`\mathcal D`, the object $`L_{\mathrm{c}}M` is bounded below. There is a continuous lift $`L:\mathcal D\to\mathcal S` sending compacts to bounded-below objects and equipped with $`\Psi L\simeq L_{\mathrm{c}}`. These properties characterize it. Section 1.7 supplies its spectral linearity.

Here is the formal part of the construction. Lift the restriction to the compact subcategory through the bounded-below equivalence. The inverse there is functorial, so no separate choice of a lift for each arrow remains. Extend by ind-completion using compact generation of $`\mathcal D`. Both $`\Psi L` and $`L_{\mathrm{c}}` are continuous and agree on compacts. The universal property now gives the identification everywhere and the same argument gives uniqueness. The bound may depend on the compact input. There is no common lower degree asserted over all its shifts.

We have constructed the functor in one direction. Neither an inverse nor full faithfulness has been used. The rest of the argument will repeatedly distinguish what adjunction gives for free from what depends on geometry.

## Exercises

*Exercise 19.1.* Let $`N` be the group of upper unitriangular three-by-three matrices over a finite field. Determine every homomorphism from $`N` to the additive group which is linear on each root subgroup.

*Hint.* Compute the commutator of the two simple root groups.

*Exercise 19.2.* In the rank-two construction replace $`\kappa` by a line bundle $`D` of degree $`g-1`. For which $`D` does the trace construction retain a nonzero linear functional?

*Hint.* Dualize $`H^1(D^2)`.

*Exercise 19.3.* For a ring $`R` take $`Q=\mathcal D=D(R)` with its usual action, for $`R` commutative. Calculate the analogue of $`L_{\mathrm{c}}` for $`P=R\oplus R[1]` and decide whether it is an equivalence for a nonzero field.

*Hint.* Test the endomorphisms of the image of the unit.

*Exercise 19.4.* On $`\mathbb P^1` determine all integers $`a` for which $`\operatorname{Map}(\mathcal O(a),\mathcal O(-1))` is nonzero as a derived object. Explain the relevance of its positive cohomological degree.

*Hint.* Compute the two cohomology groups separately.

## Solutions

*Solution 19.1.* With coordinates $`(x,y,z)` on the first, second and highest positive roots the product adds $`xy'` to the sum of the last coordinates. The commutator of $`(x,0,0)` and $`(0,y,0)` is $`(0,0,xy)`. Every highest-root coordinate occurs. A map to an abelian group kills all of them and factors through the first two coordinates. Linearity on their subgroups gives exactly $`ax+by`. Nondegeneracy on both simple roots requires $`ab\ne0`.

*Solution 19.2.* The dual space is $`H^0(\omega D^{-2})`. This line bundle has degree zero, so a nonzero section has an effective zero divisor of degree zero and trivializes the bundle. Thus $`D^2\simeq\omega` is necessary and sufficient. Specifying the isomorphism fixes the scale of the functional.

*Solution 19.3.* The right adjoint is $`M\mapsto M\oplus M[-1]` by tensor-Hom adjunction. For a field, degree-zero endomorphisms of the two-summand image of the unit have dimension two. The original endomorphisms have dimension one and act diagonally. The functor detects zero objects but fails fullness.

*Solution 19.4.* The complex is $`R\Gamma(\mathcal O(-1-a))`. For $`a\le-1` its degree-zero group has dimension $`-a`. For $`a\ge1` its degree-one group has dimension $`a` by Serre duality. At $`a=0` both vanish. Degree-zero tests alone miss every positive $`a` even though there are nonzero derived maps.

# 20. A differential equation inside a local system

A connection can be regular at a point where a scalar differential equation describing it has a pole. To see the difference one must keep track of the section used to turn a system into an equation. This extra choice leads to opers and, after allowing finitely many exceptional points, to a geometric model for the multiplicity in the Langlands functor.

## Cyclic vectors

Let $`K=k(X)` with a nonzero $`k`-derivation $`\partial`. A differential module is a finite-dimensional $`K`-vector space $`V` with a $`k`-linear map $`D` satisfying $`D(fv)=\partial(f)v+fD(v)`. We call $`v` cyclic if $`v,Dv,\ldots,D^{n-1}v` form a basis, where $`n=\dim_K V`. There is a unique relation

$$`D^n v+a_1 D^{n-1}v+\cdots+a_nv=0.`

Applying a horizontal functional on the dual gives a scalar solution of the corresponding differential equation. Conversely the values of a horizontal functional on that basis must be the successive derivatives of its value on $`v`. The relation checks the final derivative, so every scalar solution over a differential extension determines such a functional. The dual enters because a section of the original module was chosen as cyclic vector.

*Proposition 20.1.* In a nonzero irreducible differential module every nonzero vector is cyclic.

*Proof.* Let $`r` be the first index for which $`D^rv` lies in the span of its predecessors. It exists and $`1\le r\le n`. The preceding span is preserved by $`D` by the Leibniz rule and the dependence relation. Irreducibility forces it to be all of $`V`, whence $`r=n` by independence.

This argument does not assert that a cyclic differential module is irreducible. In the trivial rank-two module over $`k(t)` take $`D=d/dt` and $`v=(1,t)`. Then $`v,Dv` form a basis while the two constant coordinate lines are preserved.

## Flags with maximal transversality

On an open curve with a connection $`\nabla` consider a full flag of subbundles $`0=F_0\subset F_1\subset\cdots\subset F_n=E`. The general linear oper condition is

$$`\nabla F_i\subset F_{i+1}\otimes\omega,\qquad \operatorname{gr}_i F\xrightarrow{\ \sim\ } \operatorname{gr}_{i+1}F\otimes\omega`

for $`1\le i<n`, with the second arrow induced by the connection. Though $`\nabla` differentiates functions, the derivative term lands in $`F_i\otimes\omega` and disappears in the quotient. The previous containment makes the map vanish on $`F_{i-1}`. These two verifications explain why the second condition is a statement about line bundles.

*Proposition 20.2.* Over the generic point a general linear oper flag is determined by its first line, and the admissible lines are precisely the lines spanned by cyclic vectors.

*Proof.* A generator $`v` of $`F_1` maps by $`D` to a generator of $`F_2/F_1`. Induction through the successive isomorphisms shows that $`D^{i-1}v` generates $`F_i/F_{i-1}`. This both proves cyclicity and determines the flag. In reverse, filter the cyclic basis by the initial spans. The Leibniz rule gives the containment and the leading coefficient is one in each successive map. Replacing $`v` by $`fv` replaces the basis by a triangular one with diagonal $`f`. Replacing the derivation by $`h\partial` has diagonal entries $`1,h,\ldots,h^{n-1}`. The resulting flag is independent of both choices.

A generic basis and its flag spread out to a nonempty open by clearing finitely many denominators and removing zeros of the determinant. On an irreducible general linear system Proposition 20.1 therefore makes generic oper structures very plentiful. The space of such structures in families has its own geometry. Its homology cannot be computed by counting the rational lines in one fiber.

## An apparent singularity

Keep the trivial connection and choose $`v=(1,t^m)`, for $`m\ge2`. The determinant of $`v` and $`Dv` is $`mt^{m-1}`. The line generated by $`v` extends across zero, but the map to the next graded line vanishes there. On the punctured disc we get

$$`D^2v-\frac{m-1}{t}Dv=0.`

The scalar solutions $`1,t^m` exhibit trivial monodromy over the complex punctured disc. The pole marks the loss of the oper condition. This is why meromorphic oper data with an extendible underlying local system occur in an unramified theory.

One can see a second coordinate issue in rank two. Suppose $`D^2v+aDv+bv=0`. Replacing $`v` by $`fv` gives a coefficient $`a-2\partial f/f` of the first derivative after eliminating $`Dv`. One can remove it locally after solving a first-order equation. The remaining scalar potential depends on the coordinate and on the normalization of the frame. Treating arbitrary scalar potentials as globally defined quadratic differentials without a choice of origin loses the affine nature of the parameter space.

For a connected reductive group $`H` an oper uses a Borel reduction. The derivative of the reduction is a section with values in the bundle associated to $`\mathfrak h/\mathfrak b`, tensored with $`\omega`. It must land in the subspace made from the negative simple root directions modulo $`\mathfrak b` and have nonzero projection in each such line everywhere. For general linear groups the vanishing of the farther subdiagonals and nonvanishing of the first subdiagonal give exactly the flag test above. In our spectral application $`H=\check G`.

## Critical localization

For orientation take $`G` simple and choose a formal parameter $`t`. The affine central extension of the loop Lie algebra has bracket with central term given, in one sign convention, by

$$`c(af,bg)=\kappa(a,b)\operatorname{Res}(g\,df),`

where $`a,b\in\mathfrak g`, $`f,g\in k((t))` and $`\kappa` is an invariant symmetric form. The residue of a derivative vanishes, giving skew symmetry. Invariance identifies the three Lie algebra factors in the cocycle identity. The remaining residue is that of $`d(fgh)` and vanishes. With this convention the critical form is minus half the Killing form. Localizing representations at this level produces critically twisted differential modules on the moduli of bundles.

The category $`\operatorname{KL}(G)_{\mathrm{crit}}` in \[D-II\] incorporates positive-loop equivariance and its specified derived and factorization structures. Write $`\operatorname{Op}^{\mathrm{mf}}_{\check G}` for the paper's monodromy-free oper space. A crucial feature is that a meromorphic oper can have a regular underlying local system. The preceding calculation illustrates how this can happen, without identifying a derived moduli problem by its points.

*Imported theorem 20.3* \[D-II, Theorems 6.1.4 and 0.1.2\]. The critical fundamental local equivalence identifies the factorization categories

$$`\operatorname{KL}(G)_{\mathrm{crit}} \simeq\operatorname{IndCoh}^{*} (\operatorname{Op}^{\mathrm{mf}}_{\check G}).`

Its Ran version intertwines two paths to $`\mathcal S`. One first localizes on the automorphic side, including the line normalization of \[D-II, (0.1) and Theorem 0.1.2\], and applies $`L`. The other applies the local equivalence and the spectral Poincaré functor. In symbols, with the normalizing line absorbed in $`\operatorname{Loc}^{\mathrm{norm}}`,

$$`L\circ\operatorname{Loc}^{\mathrm{norm}} \simeq\operatorname{Poinc}^{\mathrm{spec}}_{*} \circ\operatorname{FLE}_{\mathrm{Ran}}.`

This describes a natural equivalence of functors. A pointwise match of objects could fail to compare their endomorphisms. Even a match of endomorphisms at one point would leave the compatibility at collisions unresolved. The Ran construction encodes finite nonempty subsets of the curve, with the maps that identify coincident points. It is exactly the framework in which both kinds of compatibility can be required together.

## From a choice to a fiber

Forget the oper structure on the complement of a variable finite set, retaining the underlying global local system. The resulting map $`\pi` in \[D-IV, §4.1\] has fibers modeling spaces of generic choices. In that paper an integration of the dualizing object along $`\pi` describes a coefficient for the right-adjoint composite on the irreducible locus. The detour through right adjoints matters. The multiplicity algebra that we want arises from a left adjoint. Chapter 22 will identify the underlying objects by ambidexterity.

An existence theorem for generic oper structures would tell us about nonemptiness. It would not imply the homological statement needed for multiplicity one. For example, the punctured affine line has a point over every algebraically closed field and has a nonzero degree-one de Rham class $`dt/t`. A local choice, even one varying in a family, leaves room for nontrivial cohomology of the choices. The eventual argument will control that cohomology indirectly.

## Exercises

*Exercise 20.1.* In the trivial rank-two differential module over $`k(t)` characterize all cyclic vectors $`(p,q)`.

*Hint.* For $`p\ne0` differentiate a quotient.

*Exercise 20.2.* Let a rank-$`n` oper flag be defined on all of $`X`, with first line $`D`. Compute $`\det E` and deduce the necessary degree of $`D` when $`E` has a flat connection.

*Hint.* Express each successive quotient as a twist of the first.

*Exercise 20.3.* Show that for the rank-two equation the expression $`b-\frac12\partial a-\frac14 a^2` is invariant under changing the cyclic generator by a unit in its line, with fixed derivation.

*Hint.* Write $`u=\partial f/f` and expand twice.

*Exercise 20.4.* In the trivial rank-three module choose $`v=(1,t^a,t^b)` for $`0<a<b`. Find its cyclic determinant and the scalar equation in the Euler operator $`T=t\partial`. Decide when the ordinary derivative gives a cyclic frame at zero.

*Hint.* The Euler operator acts diagonally on powers of $`t`.

## Solutions

*Solution 20.1.* The determinant is $`p\partial q-q\partial p`. When $`p=0` this vanishes. Otherwise it equals $`p^2\partial(q/p)`. The constants of the rational derivative in characteristic zero are $`k`, as is seen by a partial fraction expansion. Thus the vector is cyclic exactly when $`p\ne0` and $`q/p` is nonconstant.

*Solution 20.2.* The $`i`th quotient is $`D\otimes\omega^{1-i}`. Multiplying gives $`D^n\otimes\omega^{-n(n-1)/2}`. A line bundle carrying a connection on a smooth projective curve in characteristic zero has degree zero, by summing the residues of its connection form in a rational frame. Apply this to the determinant connection. It follows that $`\deg D=(n-1)(g-1)`. The conclusion uses the oper condition everywhere.

*Solution 20.3.* For $`w=fv` one has $`Dw=fDv+uw` and $`D^2w=fD^2v+2ufDv+(\partial u+u^2)w`. The new coefficients are $`a'=a-2u` and $`b'=b-au+u^2-\partial u`. Substitution cancels the three corrections to $`b`, giving the claimed expression. This calculation makes no assertion about a change of coordinate.

*Solution 20.4.* Expansion down the constant row yields $`ab(b-a)t^{a+b-3}`. The equation is $`T(T-a)(T-b)v=0`. The determinant for ordinary differentiation is a unit at zero exactly when $`a+b=3`, hence at $`(1,2)`. The Euler basis degenerates even then because its derivation vanishes at zero. A local generator of the tangent line is required to test transversality.

# 21. Parabolic induction and the reducible locus

A reducible representation carries an invariant subspace. One can remember the subspace, pass to the associated graded representation, or forget that the subspace was ever chosen. The three resulting moduli problems form a correspondence. Its automorphic counterpart concerns reductions of bundles. Why should a comparison of these correspondences let us prove part of a categorical equivalence by induction on rank?

## Extensions with and without a connection

Let $`P` be a proper parabolic with Levi quotient $`M`. Think of the upper block triangular subgroup in $`\operatorname{GL}_{r+s}`. The correspondence of bundles is

$$`\operatorname{Bun}_M\xleftarrow{q}\operatorname{Bun}_P \xrightarrow{p}\operatorname{Bun}_G.`

In the block example a point in the middle records $`0\to A\to E\to B\to0` with ranks $`r,s` on the ends. Over fixed $`A,B` the classes of extensions form $`H^1(X,B^\vee\otimes A)` and the automorphism group of each extension fixing its ends is $`H^0(X,B^\vee\otimes A)`. The dimension difference is

$$`rs(g-1)-s\deg A+r\deg B.`

Indeed the degree of the tensor product is $`s\deg A-r\deg B` and Riemann–Roch gives the negative Euler characteristic. This calculation is one reason to expect a normalization depending on the component of the Levi stack.

Over a fixed $`E` one asks instead for a subbundle of rank $`r` with locally free quotient. A family may leave this space. For example take $`E=\mathcal O^2` on $`\mathbb P^1` with coordinates $`[u:v]`. The column $`(u,tv)` defines a map $`\mathcal O(-1)\to E` parametrized by $`t\in\mathbb A^1`. For $`t\ne0` it is a subbundle everywhere. At $`t=0` the quotient acquires torsion at $`u=0`. The map remains injective as a sheaf map, but it no longer describes a reduction. This family reveals the defect that compactifications of parabolic reductions must allow.

On the spectral side a reduction is horizontal. In rank two on a complex curve take characters $`\chi_1,\chi_2` of the fundamental group and a representation with matrices

$$`\begin{pmatrix} \chi_1(\gamma)& u(\gamma)\\ 0&\chi_2(\gamma) \end{pmatrix}.`

Set $`\lambda=\chi_1\chi_2^{-1}` and $`c(\gamma)=u(\gamma)/\chi_2(\gamma)`. Multiplication is equivalent to

$$`c(\gamma\eta)=c(\gamma)+\lambda(\gamma)c(\eta).`

Changing the splitting by adding a constant multiple of the first basis vector to the second adds a coboundary. Thus extensions with fixed ends are classified by $`H^1(\pi_1X,k_\lambda)` in the corresponding representation category. When the coefficients are complex and the characters equal, this space has dimension $`2g`. For trivial line bundles the analogous ordinary bundle extension space has dimension $`g`. The two correspondences are related through categories of sheaves. Their fibers need not match as varieties.

## A diagram with a necessary qualification

Let $`E_{\mathrm{aut}}` denote the normalized shriek Eisenstein functor for the opposite parabolic, and $`C_{\mathrm{aut}}` its corresponding constant term. Use $`E_{\mathrm{sp}},C_{\mathrm{sp}}` for the spectral versions. For precision we absorb into these names the twist by the indicated cocharacter of $`\omega_X` and the opposite degree shifts of \[D-III, (14.6) and (15.7)\]. The underlying automorphic operation pulls from the Levi by $`q^!` and pushes toward $`G` by $`p_!` with the specified modifications. An unqualified proper base change along $`p` would be wrong, as the column example shows.

*Imported theorem 21.1* \[D-III, Theorems 14.2.2, 15.1.13, 16.1.2 and 17.1.2\]. There is a compatibility $`L_G E_{\mathrm{aut}}\simeq E_{\mathrm{sp}} L_M`. With the theorem for $`M` in hand one has the compatible constant-term comparison $`L_M C_{\mathrm{aut}}\simeq C_{\mathrm{sp}}L_G`. The functor $`L_G` has a left adjoint. Assuming the theorem for proper Levi groups, $`L_G` induces an equivalence from the Eisenstein-generated subcategory to the spectral subcategory supported on reducibles.

The last assertion entails more than a match of generators. To see the logical issue take the free module $`R` and the quotient functor from perfect $`R`-complexes to perfect $`R/I`-complexes given by derived extension of scalars. It sends a generator to a generator. On degree-zero endomorphisms it kills $`I`. Knowing all the names of the target generators has not determined the maps between them.

## How a constant term tests maps

Suppose there are categories $`\mathcal A_i,\mathcal B_i` with equivalences $`F_i:\mathcal A_i\to\mathcal B_i` and functors $`E_i:\mathcal A_i\to\mathcal A`, $`E_i':\mathcal B_i\to\mathcal B` admitting right adjoints $`C_i,C_i'`. Let $`F:\mathcal A\to\mathcal B` be exact and continuous. Suppose $`F E_i\simeq E_i'F_i` and the induced mate $`F_iC_i\to C_i'F` is an equivalence. A mate here means the composite formed by inserting the unit of $`E_i'\dashv C_i'`, using the square and applying the counit of $`E_i\dashv C_i`.

*Proposition 21.2.* Under these assumptions $`F` is fully faithful on the localizing subcategory generated by the images of the $`E_i`, and its essential image there is the localizing subcategory generated by the images of $`E_i'`.

*Proof.* For $`A\in\mathcal A_i` and $`D\in\mathcal A` calculate

$$`\begin{aligned} \operatorname{Map}(FE_i A,FD) &\simeq\operatorname{Map}(F_iA,C_i'FD)\\ &\simeq\operatorname{Map}(F_iA,F_iC_iD)\\ &\simeq\operatorname{Map}(A,C_iD)\\ &\simeq\operatorname{Map}(E_iA,D). \end{aligned}`

The mate assumption and the triangle identities identify this equivalence with the inverse of the comparison induced by $`F`. For fixed $`D` the class of possible sources for which the comparison is an equivalence is stable and closed under colimits. Both mapping objects turn these into limits, since $`F` preserves colimits. This proves full faithfulness on the stated sources, even against arbitrary $`D`. The restricted image is stable and closed under colimits by full faithfulness and continuity. It contains the indicated generators by essential surjectivity of the $`F_i`. The reverse inclusion follows by pulling the target localizing subcategory back along $`F`.

This argument explains the need to compare both operations coherently. It is a model for the logic of \[D-III\], where enhanced functors and their compatibilities require separate constructions.

## Locating what remains

Write $`\mathcal D_{\mathrm{Eis}}` for the stable colimit-closed subcategory generated by the Eisenstein images for all proper parabolics. Its right orthogonal $`\mathcal D_{\mathrm{cusp}}` consists of $`D` with vanishing maps from every object in $`\mathcal D_{\mathrm{Eis}}`.

*Lemma 21.3.* An object is cuspidal precisely when every corresponding constant term vanishes.

*Proof.* By adjunction the vanishing of all maps from $`E_i A` is equivalent to the vanishing of all maps to $`C_iD` from arbitrary $`A`. Take $`A=C_iD` to test the identity. Passing from generators to their localizing closure preserves vanishing by the limit argument above.

Let $`j:U\hookrightarrow Y` be the irreducible open and $`Z` its complement. The word supported refers to the kernel of restriction to $`U`. It allows infinitesimal thickness along $`Z`. Even for a polynomial ring, the module $`k[t]/(t^m)` is supported at zero while multiplication by $`t` need not vanish. A proof which compares objects coming from the reduced closed substack alone needs an argument that generates the entire supported category.

On $`U` the nilpotent singular condition leaves zero directions. In the semisimple case the stabilizer Lie algebra of an irreducible local system is zero, which also explains smoothness there. For general reductive groups central directions require separate accounting. In the notation of \[D-IV, §§1.3–1.4\], the cuspidal comparison takes values in $`\operatorname{QCoh}(U)`. The separation of the two pieces is a localization statement. It supplies no general direct-sum decomposition of arbitrary sheaves into their open and closed restrictions.

## Exercises

*Exercise 21.1.* For the block parabolic of type $`(1,2)`, compare the extension stack dimension for degrees $`(2,-1)` with that for degrees $`(0,1)` at genus three.

*Hint.* Keep the automorphism contribution even if a general pair has no maps.

*Exercise 21.2.* Show that the family $`(u,tv)` admits no alternative specialization to a line subbundle of the same degree inside the fixed bundle, agreeing as subbundles away from $`t=0`.

*Hint.* Use the projective space of nonzero maps modulo scalars.

*Exercise 21.3.* Given two distinct complex characters on a compact curve of genus $`g\ge1`, calculate the dimension of the extension space in the category of local systems.

*Hint.* Compute degree zero and degree two of their quotient local system before using the Euler characteristic.

*Exercise 21.4.* On the affine line let $`j` be the inclusion of the complement of zero. Find an object whose restriction is the structure sheaf there and which is right orthogonal to all complexes supported at zero. Compare it with the structure sheaf of the line.

*Hint.* Use the right adjoint of localization.

## Solutions

*Solution 21.1.* The rank contribution is four. The degree correction for $`(2,-1)` is $`-4-1=-5`, giving dimension $`-1`. For $`(0,1)` it is $`1`, giving dimension five. The negative value records a stabilizer dimension exceeding the dimension of extension classes. It is perfectly consistent with the presence of the split extension.

*Solution 21.2.* Every injection of the given degree has domain isomorphic to $`\mathcal O(-1)` and defines a point in $`\mathbb P(H^0(\mathcal O(1))^{\oplus2})`. In a family over a discrete valuation ring a possible twist of the domain from the base is trivial, or one can use the projective class directly. Separatedness forces the special projective point to equal $`[(u,0)]`. It has a base point and cannot define a subbundle. This proves the failure of the valuative extension in that degree.

*Solution 21.3.* The quotient character is nontrivial. Its invariant vectors vanish, as do those of its dual. Poincaré duality therefore kills degree two. The Euler characteristic of a rank-one local system is $`2-2g`, computed on any finite cell decomposition with one copy of the fiber per cell. The remaining dimension is $`2g-2`. In degree one the comparison of group and topological cohomology follows by classifying extensions, or by asphericity for $`g\ge1`.

*Solution 21.4.* With $`R=k[t]` use $`j_*\mathcal O` represented by $`R[t^{-1}]`. Derived adjunction identifies maps into it from any complex $`M` with maps over $`R[t^{-1}]` from its localization. These vanish for supported $`M`. In contrast $`\operatorname{Ext}_R^1(R/(t),R)=k`, by the free resolution with differential $`t`. Thus the ordinary structure sheaf is a different extension of the very same open object.

# 22. Two adjoints and one algebra

We have compared the categories on the part built from smaller groups. The remaining question can be phrased without mentioning automorphic objects at all. Does a particular unital algebra on the space of spectral parameters have any room beyond its unit?

## Which composite?

Write $`F:\mathcal S\to\mathcal D` for the left adjoint to $`L`. Its unit goes from the identity to $`LF` on $`\mathcal S`. Its counit goes from $`FL` to the identity on $`\mathcal D`. A right adjoint $`R` to $`L` produces different arrows. These orientations will matter when we compare the two composites.

*Proposition 22.1.* Suppose $`F\dashv L` and $`L` is conservative, meaning it reflects equivalences. Then $`L` is an equivalence precisely when the unit $`\eta:\operatorname{Id}\to LF` is an equivalence.

*Proof.* If the unit is invertible, apply $`L` to the counit at $`D`. The triangle identity gives

$$`L(\epsilon_D)\circ\eta_{LD}=\operatorname{id}_{LD}.`

The first factor is inverse to the second, so conservativity makes $`\epsilon_D` invertible. This exhibits inverse functors. Conversely the left adjoint of an equivalence is its inverse, by uniqueness of adjoints, and the unit is invertible.

Why is conservativity necessary? For the projection $`\mathcal S\times\mathcal T\to\mathcal S` of stable categories the left adjoint is inclusion in the first factor. The unit is an equivalence even if the entire second factor is invisible.

*Imported comparison 22.2.* The Langlands functor is conservative \[D-IV, Theorem 1.5.5\]. Its monad $`LF` on $`\mathcal S` is the action of an associative algebra $`A\in Q`, with unit induced by $`u:\mathcal O_Y\to A` \[D-III, Theorem 16.4.2, and D-V, §1.2\].

A monad is an endofunctor $`T` with a unit and associative multiplication $`TT\to T` satisfying the unit laws and their coherent enhancements. Here the multiplication is $`L\epsilon F`. For a module endofunctor $`T` of the regular module $`Q` one always has $`T(B)\simeq B\otimes T(\mathcal O_Y)`. The category $`\mathcal S` is a different module. The assertion that its particular endofunctor comes from $`Q` is a theorem, and spectral linearity by itself cannot replace it.

For example, on a twofold product of vector-space categories, exchanging the factors is linear over vector spaces. Tensoring both factors with a single vector space never exchanges their supports. There are more module endofunctors than scalars.

## Localization of the unit

For the irreducible open $`j:U\hookrightarrow Y` write $`\Gamma_Z` for the endofunctor of sections with support in its complement. On quasi-coherent complexes in this setting the localization triangle is

$$`\Gamma_Z B\longrightarrow B\longrightarrow j_*j^*B.`

The left term is the right adjoint to inclusion of the supported category followed by that inclusion. It is a derived object. A sheaf may have no local sections supported in the closed locus and still have nonzero higher local cohomology.

*Proposition 22.3.* If $`\Gamma_Z(u)` and $`j^*u` are equivalences then $`L` is an equivalence, given Comparison 22.2.

*Proof.* Apply the triangle to the cofiber of $`u`. Exactness makes the two outer terms zero, hence the cofiber is zero. The algebra unit is therefore an equivalence on underlying objects. Acting by it identifies the monad unit with an equivalence, and Proposition 22.1 applies.

By \[D-V, §1.3.3\] the closed-support assertion is the form of the Eisenstein result needed here under induction on proper Levi subgroups. The open piece $`A_U=j^*A` is left to determine. The question has become one about a quasi-coherent complex on $`U`. It would be premature to speak of its rank until its cohomological amplitude has been controlled.

## The benefit of having both hands

Restrict to the cuspidal comparison $`L_U:\mathcal D_{\mathrm{cusp}}\to\operatorname{QCoh}(U)`. Let $`F_U` and $`R_U` be its left and right adjoints. For $`B,C` on $`U` the adjunctions give

$$`\begin{aligned} \operatorname{Map}(L_UF_U B,C) &\simeq\operatorname{Map}(F_U B,R_U C)\\ &\simeq\operatorname{Map}(B,L_UR_U C). \end{aligned}`

Thus the comonad on the right is right adjoint to the monad on the left. Think first of a finite-dimensional associative algebra $`H`. The forgetful functor on left modules has left adjoint $`V\mapsto H\otimes V` and right adjoint $`V\mapsto\operatorname{Hom}_k(H,V)`, with action $`(a f)(b)=f(ba)`. The two underlying coefficient spaces are dual. A perfect pairing $`(a,b)\mapsto\lambda(ba)` identifies the left regular module with its dual by sending $`a` to $`[b\mapsto\lambda(ba)]`. This identifies the two adjoints.

Take $`H=k[z]/z^2` and let $`\lambda` extract the coefficient of $`z`. In the basis $`1,z` the pairing matrix interchanges the two basis vectors. The adjoints agree, yet $`H` has dimension two and a nonzero nilpotent. Ambidexterity alone cannot show multiplicity one.

*Imported theorem 22.4* \[D-IV, Theorems 2.5.3 and 3.1.2, Main Theorem 3.1.4\]. After the common duality identifications, the left and right adjoints on the cuspidal comparison are isomorphic. The two proofs of the adjoint descriptions use different geometry. The left one uses the dual of the Langlands functor with its automorphic and spectral dualities. The right one draws on critical localization. The common comparison functor is what allows the results to be combined.

In particular one can transport information obtained from a geometric expression for the comonad to the underlying object of the monad. This step does not identify a multiplication with a comultiplication. It transfers a statement about objects.

## Concentration as a consequence of duality

Here is the linear algebra that makes support in cohomological degrees decisive.

*Lemma 22.5.* Let $`B` be a perfect complex on a scheme, with geometric fibers having cohomology only in degrees at most zero. If $`B\simeq B^\vee` without shift then $`B` is locally a finite free module in degree zero.

*Proof.* Base change for duals of perfect complexes gives self-duality on every geometric fiber. Over a field duality reverses cohomological degrees, so the same fiber has no cohomology below zero. At any point represent the perfect complex locally by bounded finite free modules. Whenever a differential matrix has an entry invertible at the point, shrink and use row and column operations to split off a two-term identity complex. The relations between consecutive differentials ensure that no other differential touches this summand. Each split lowers total rank. At termination all remaining differentials vanish modulo the maximal ideal of the local ring. The ranks of the remaining modules therefore equal the fiber cohomology dimensions. Only degree zero remains near the point, proving the claim.

The same proof works on smooth charts of a classical stack and the vector bundle property descends. It makes clear why a shift in the duality statement would move the central degree.

*Imported conclusion 22.6.* For semisimple $`G`, the restriction $`A_U` is a finite-rank vector bundle in degree zero carrying a flat connection of finite monodromy \[D-IV, §§3.1, 4.1–4.3 and D-V, §1.4\]. In particular it becomes trivial over a finite étale cover. The proof compares the object with the integral for generic opers discussed in Chapter 20. The geometric bounds, perfectness, and finiteness of monodromy are substantive inputs beyond Lemma 22.5.

The finite qualifier is essential in algebraic geometry. A connection on the affine line of the form $`d-dt` has horizontal analytic solution $`e^t` over $`\mathbb C`. Its analytic topological monodromy is trivial, but no nonzero rational solution exists because the logarithmic derivative of a rational function tends to zero at infinity. One needs the algebraic trivialization supplied in the theorem to count algebraic global sections.

## Exercises

*Exercise 22.1.* Prove the converse adjunction test with the roles reversed. If $`F` is conservative and the counit is invertible, what follows?

*Hint.* Use the other triangle identity.

*Exercise 22.2.* For $`H=k[x,y]/(x,y)^2` decide whether the induction and coinduction functors from vector spaces can be naturally isomorphic.

*Hint.* Compare the subspaces annihilated by the maximal ideal in $`H` and in its dual.

*Exercise 22.3.* For $`R=k[t]` calculate the cohomology of $`\Gamma_{(t)}R`. Repeat for $`R/(t^m)` with $`m>0`.

*Hint.* Take the fiber of the localization map.

*Exercise 22.4.* Give a perfect complex on an affine line which has a one-dimensional degree-zero fiber off zero and additional cohomology at zero. Identify precisely why the proof of Lemma 22.5 fails.

*Hint.* Add a free summand to the resolution of the residue field.

## Solutions

*Solution 22.1.* The identity $`\epsilon_{FB}\circ F(\eta_B)=\operatorname{id}_{FB}` forces $`F(\eta_B)` to be invertible. Conservativity of $`F` makes $`\eta_B` invertible. Both transformations are now equivalences and the two functors are inverse.

*Solution 22.2.* In $`H` the annihilator is $`(x,y)` of dimension two. In the dual a functional is killed by both variables precisely when it vanishes on $`(x,y)`, a one-dimensional space of functionals. The left modules cannot be isomorphic, so evaluating the functors on $`k` rules out a natural isomorphism.

*Solution 22.3.* The inclusion $`R\to R[t^{-1}]` has zero kernel and cokernel spanned by the negative powers of $`t`. Its fiber has just that cokernel in degree one. For the torsion quotient the localized object vanishes, so the fiber is the quotient in degree zero. The closed set is the same but the support functor sees different depths.

*Solution 22.4.* Use the complex $`R\to R^2` in degrees $`-1,0` with column $`(t,0)`. Away from zero the first coordinate splits off. At zero the differential is zero on the fiber, giving dimensions one and two. Self-duality without shift is impossible there, since the degree-one group is zero and the degree-minus-one group is nonzero. The nonpositive bound alone is insufficient.

# 23. Counting the vacuum

Suppose a vector bundle becomes trivial after a finite étale cover. Its rank can exceed its number of global sections. Even a nonzero flat line can have no nonzero global section. To prove multiplicity one we must understand the possible covers, extend sections past a closed set, and compute an endomorphism space on an entirely different stack. We first carry this out in a case without characters of the center.

## The case with a single component

Take $`G` simple of adjoint type, so that $`\check G` is simply connected. Assume $`g\ge2` and exclude type $`A_1` in genus two. Assume also the induction hypotheses for proper Levis of Chapter 21. The argument here follows the adjoint case in \[D-V, §0.2\]. The next chapter explains why that case is insufficient for the general theorem.

*Imported geometry 23.1.* In this range the irreducible locus $`U` is nonempty and connected with trivial étale fundamental group. The stack $`Y` is classical and Cohen–Macaulay, and the complement $`Z` has codimension at least two. These are the consequences used from \[D-V, §§4.1 and 4.3, Corollary 5.3.3 and Proposition 5.3.5\]. The vacuum object has

$$`H^0\operatorname{End}_{\mathcal D}(P)=k`

by \[D-V, Theorem 5.2.3\]. The compactness of $`P` in Chapter 19 would not alone imply this assertion.

Under these assumptions the finite-monodromy conclusion of Chapter 22 gives $`A_U\simeq\mathcal O_U^{\oplus n}` for some integer $`n\ge0`. Indeed a finite étale trivializing cover decomposes into copies of the base, so one can restrict the trivialization to a copy. A choice of basis is immaterial. The word nonempty will be essential when we form constant sections.

## Extension across codimension two

Consider first $`R=k[x,y]` and the punctured plane. A compatible pair of regular functions on $`D(x)` and $`D(y)` is an element of

$$`R[x^{-1}]\cap R[y^{-1}]\subset k(x,y).`

A reduced denominator in the intersection divides both a power of $`x` and a power of $`y`, hence is a unit. The ring of sections is exactly $`R`. Nevertheless $`1/(xy)` is a nontrivial Čech class in degree one on the open. Its Laurent monomial has two negative exponents, and every Laurent monomial in the sum of the two localizations has at least one nonnegative exponent. Extension of sections is weaker than extension of all cohomology.

*Lemma 23.2.* Let $`R` be noetherian and $`I` an ideal containing an $`R`-regular sequence $`x,y`. Then the local cohomology $`H^i_I(R)` vanishes for $`i<2`.

*Proof.* A section supported on the ideal is killed by some power of $`I`. Since $`x` acts injectively, $`H^0_I(R)=0`. Similarly $`H^0_I(R/x)=0` because $`y` acts injectively there. Apply local cohomology to the sequence

$$`0\to R\xrightarrow{x}R\to R/x\to0.`

The exact sequence makes $`x` injective on $`H^1_I(R)`. This module is $`I`-power torsion element by element. To see that property, take an injective resolution and apply the functor of sections annihilated by some power of $`I`. Every cocycle in the resulting complex already has that property, and so does its class. Injectivity therefore forces the group to vanish.

On a Cohen–Macaulay scheme an ideal of height at least two locally contains a regular sequence of length two, by the depth criterion. Smooth charts give the same lower bound for the local cohomology sheaves on the stack here. One way to see the role of smoothness is that the codimension bound survives smooth pullback and the chart remains Cohen–Macaulay. Local cohomology may be computed on affine opens by a finite localization complex, which commutes with flat base change. These chartwise vanishings thus imply

$$`\Gamma_Z(\mathcal O_Y)\in Q^{\ge2}.`

This argument uses the imported classical and depth assertions on $`Y`. It would be invalid to infer the same bound automatically for an arbitrary derived thickening whose underlying topological space had the same codimension.

## Transferring the depth bound

We do not yet know whether $`A` is locally free along $`Z`. Applying the preceding paragraph directly to $`A` would presuppose part of what is to be proved. Instead use the Eisenstein comparison

$$`\Gamma_Z\mathcal O_Y\xrightarrow{\sim}\Gamma_Z A.`

It puts $`\Gamma_Z A` in degrees at least two. Derived global sections preserve this lower bound, since on these objects one can compute them by descent as a limit of sections on affines. Equivalently use left exactness of global sections for the standard cohomological structure. Write $`\Gamma` for derived global sections. The triangle of Chapter 22 now gives

$$`H^0\Gamma(Y,A)\xrightarrow{\sim}H^0\Gamma(U,A_U).`

The kernel vanishes by the degree-zero bound and the cokernel by the degree-one bound. Both are needed. For the affine line punctured at zero, injectivity still holds for the structure sheaf but $`t^{-1}` does not extend. This one missing direction would reverse the usefulness of the inequality below.

## The vacuum identity

Let $`\Xi:Q\to\mathcal S` be the fully faithful zero-support functor left adjoint to $`\Psi`, in the normalization of Chapter 19. Set $`I=\Xi(\mathcal O_Y)`. The image $`F I` represents the same functor as $`P`, because

$$`\begin{aligned} \operatorname{Map}_{\mathcal D}(F I,M) &\simeq\operatorname{Map}_{\mathcal S}(I,LM)\\ &\simeq\Gamma(Y,\Psi LM)\\ &\simeq\Gamma(Y,L_{\mathrm c}M)\\ &\simeq\operatorname{Map}_{\mathcal D}(P,M). \end{aligned}`

Yoneda gives $`FI\simeq P`. Apply the same calculation to $`M=FI`. The equality $`LF(I)\simeq A\star I` and $`Q`-linearity of $`\Xi` identify $`\Psi LF(I)` with $`A`. Consequently

$$`\Gamma(Y,A)\simeq\operatorname{End}_{\mathcal D}(P).`

The argument uses an object $`I` in the support category and its image under a left adjoint. It does not say that the structure sheaf generates the whole support category. Only this one comparison of mapping objects is required.

## The last inequality

*Proposition 23.3.* Under the hypotheses and imported results of this chapter, $`u:\mathcal O_Y\to A` is an equivalence.

*Proof.* The previous two calculations give

$$`k\simeq H^0\Gamma(U,\mathcal O_U^{\oplus n}).`

In particular $`n` cannot vanish. Each copy contributes a constant section. Evaluating the $`n` constant sections at a geometric point proves their independence, so $`1\ge n`. Hence $`n=1`.

It remains to check the particular map $`u`. At any geometric point of $`U` the fiber is a one-dimensional unital algebra. Its unit cannot be zero because multiplying a nonzero element by the unit must return that element. The map between the two line bundles is therefore nowhere zero and is an isomorphism. Together with the supported comparison, the localization triangle proves the assertion on $`Y`.

Notice the economy of the count. We never needed to compute the ring of global functions on $`U`. We needed the lower bound provided by constants and the upper bound provided by the vacuum. We also needed a unit. A nonzero morphism between two isomorphic line bundles can still vanish along a divisor, as multiplication by $`x` on an affine line demonstrates.

## A fault line between realizations

A complex analytic identification of flat bundles with representations does not by itself identify their algebraic functions. For a single generator, the space of rank-one monodromies is $`\mathbb G_m`. Its Laurent monomials already give infinitely many independent functions. On a Betti character stack, traces along loops provide many such functions in higher rank. The one-dimensional computation in this chapter uses an algebraic de Rham endomorphism space. Repeating it after an analytic identification would require a new proof. This is why the transfer to the Betti formulation uses the comparison machinery of \[D-I\] instead.

## Exercises

*Exercise 23.1.* Replace $`k[x,y]` by $`k[x,y,z]/(xz,yz)` and remove the origin. Can all functions on the complement be extended?

*Hint.* Find its two disjoint open and closed pieces after the removal.

*Exercise 23.2.* Let $`B` be a complex on $`Y` with $`\Gamma_Z B` in degrees at least $`r`, for $`r\ge1`. State the largest range of isomorphisms and the next injection obtained from the long exact sequence.

*Hint.* Track two adjacent degrees of the supported term.

*Exercise 23.3.* Give a finite-monodromy bundle of rank two whose global sections have dimension one on a connected smooth projective curve.

*Hint.* Use a nontrivial étale double cover.

*Exercise 23.4.* Suppose $`E` is a line bundle with an associative bilinear multiplication and a unit. Construct the inverse to its unit map in local frames and verify independence of the frames.

*Hint.* The product of a frame with itself is a multiple of the frame.

## Solutions

*Solution 23.1.* The scheme is a plane and a line meeting at the origin. Off that point assign zero to the plane and one to the line. The function is regular there. Any extension would restrict to these constants on the entire reduced components by density. Their values at the origin disagree. Codimension on the line is only one, and the local ring at the intersection lacks the regular sequence used in Lemma 23.2.

*Solution 23.2.* In degree $`i` both supported terms vanish when $`i+1<r`. Hence restriction is an isomorphism for $`i\le r-2` and injective for $`i=r-1`. The punctured affine plane has the missing degree-one Čech class computed above when $`r=2`, so the latter assertion cannot generally be strengthened.

*Solution 23.3.* For a connected étale double cover $`f:C'\to C` take $`f_*\mathcal O_{C'}`. For instance use a degree-two isogeny of complex elliptic curves. Pullback to $`C'` splits the cover and trivializes the bundle, giving finite monodromy by descent of the trivial connection. Its sections are the regular functions on the connected projective curve $`C'`, hence just the constants. The nontrivial character summand has no sections.

*Solution 23.4.* If the local frame is $`e` and $`e^2=ae`, write the unit as $`be`. The identity $`(be)e=e` gives $`ab=1`. The map $`e\mapsto a` is an inverse to the unit. For a new frame $`e'=ce` its coefficient is $`ca`, exactly the value of the same map on $`e'`. The inverses agree on overlaps.

# 24. Central characters and multiplicity one

On an elliptic curve, two commuting projective transformations can have no simultaneous fixed line. In $`\operatorname{PGL}_2(\mathbb C)` take the images of

$$`A=\begin{pmatrix}1&0\\0&-1\end{pmatrix}, \qquad B=\begin{pmatrix}0&1\\1&0\end{pmatrix}.`

Their lifts satisfy $`AB=-BA`. They commute after passage to projective classes and so define a local system on the complex torus. Its only possible invariant lines for $`A` are exchanged by $`B`. A reduction to a proper parabolic is impossible. This example exposes two hazards in reducing the proof to simple adjoint groups. A finite center changes the available spectral components, and genus one requires its own argument.

## Resolving a bundle into characters

We now consider $`G` almost simple and simply connected. Its center $`Z_G` is finite and its dual group is adjoint. For the main argument assume $`g\ge2`, excluding type $`A_1` in genus two. Let $`\alpha` range over characters of $`Z_G`, and $`T` over isomorphism classes of $`Z_G`-torsors on $`X`. Use the indexing conventions of \[D-V, §§4–5\]. Keep $`Z` for the reducible closed locus, distinct from the center $`Z_G`.

*Imported comparison 24.1.* The components $`U_\alpha` of the irreducible open are indexed by $`\alpha`. The finite-monodromy lines on each component coming from characters of its étale fundamental group are indexed by $`T` and extend as lines $`\mathcal L_T` on $`Y` in the construction of \[D-V\]. Tensor product of such lines corresponds to multiplication of torsors. The relevant fundamental groups are abelian. These assertions use the comparison with the stack of bundles in \[D-V, Theorem 4.3.2 and Corollary 4.3.3\].

There are two distinct symmetry operations. A central element acts on every bundle by an automorphism, hence gives an automorphism of the identity on the automorphic side. Its simultaneous eigenspaces specify central character. A central torsor instead changes the bundle by twisting it. This gives an autoequivalence, denoted $`\tau_T`. The spectral action matches the first decomposition with components and the second operation with tensoring by $`\mathcal L_T^{-1}`, so $`\mathcal L_T\star P` is $`\tau_{T^{-1}}P` \[D-V, Theorems 5.1.5 and 5.1.7\].

One source of these matches is the categorical Fourier transform of \[D-V, §8\]. It compares sheaves of categories over the two moduli problems of gerbes banded by the relevant finite dual groups. The ordinary transform of functions supplies a useful check on the exchange of operators. For a finite abelian group $`K` write

$$`\widehat f(\lambda)=\sum_{x\in K}\lambda(x)^{-1} f(x).`

Translation $`f(x)\mapsto f(x+a)` becomes multiplication by $`\lambda(a)`. Multiplication by $`\mu(x)` becomes the translation $`\lambda\mapsto\lambda\mu^{-1}`. These formulas follow by substitution. The sheaves of categories in the actual comparison carry descent data at multiple categorical levels. No sum of functions by itself supplies those data.

*Lemma 24.2.* A vector bundle with finite monodromy on a connected component as above decomposes as a sum of the indicated character lines.

*Proof.* Choose a connected finite Galois étale cover trivializing the local system. The deck group is a finite quotient of the abelian fundamental group. On the constant fiber each element acts by a matrix of finite order. Its minimal polynomial divides a separable polynomial $`t^m-1` which splits over $`k`. The matrices commute, so one can diagonalize the first, restrict the others to its eigenspaces and continue. Each common eigenline carries a character and descends to the corresponding line. The direct sum descends as well.

Apply this to the underlying object of the multiplicity algebra. We obtain integers $`n_{T,\alpha}\ge0` with

$$`A_U|_{U_\alpha}\simeq \bigoplus_T(\mathcal L_T|_{U_\alpha})^{\oplus n_{T,\alpha}}.`

The decomposition is used only additively. In particular a character line need not be a subalgebra.

## Testing a single character

Tensor the localization calculation of Chapter 23 by $`\mathcal L_T^{-1}`. An invertible line preserves the degree bound and commutes with supported sections by the projection formula for an invertible object. Thus restriction induces an isomorphism

$$`\begin{aligned} &H^0\Gamma(Y,\mathcal L_T^{-1}\otimes A)\\ &\qquad\simeq H^0\Gamma(U,\mathcal L_T^{-1}\otimes A_U). \end{aligned}`

On any component the summands with the chosen index $`T` now contribute independent constants. A section on a single component extends by zero over the other components. Consequently the dimension of the displayed space is at least $`n_{T,\alpha}` for each $`\alpha`.

On the other hand the adjunction of Chapter 23 identifies the same space with the degree-zero maps from the corresponding translated vacuum to the vacuum. For example, using $`F\Xi(\mathcal L_T)=\mathcal L_T\star P`, one obtains

$$`\operatorname{Map}_{\mathcal D}(\mathcal L_T\star P,P) \simeq \Gamma(Y,\mathcal L_T^{-1}\otimes A).`

Transporting the translation to the second variable replaces $`T` by its inverse. For a nontrivial torsor the vacuum vanishing theorem \[D-V, Theorems 5.2.7–5.2.8\] kills this space in degree zero. Hence every multiplicity with nontrivial $`T` is zero. The inverse makes no difference to vanishing, but it does matter in identifying a specific character.

## One unit on each component

Write $`P_\alpha` for the central character summand of the vacuum. By the component comparison and the vacuum computation,

$$`H^0\Gamma(Y_\alpha,A) \simeq H^0\operatorname{End}(P_\alpha)\simeq k.`

The first identification is the component version of the preceding adjunction. The second is \[D-V, Theorem 5.2.3\]. Restricting gives the same dimension on $`U_\alpha`. What remains of the decomposition is a trivial bundle of rank $`n_{1,\alpha}`. A zero rank would give no sections and a rank above one would give too many independent constants. Thus $`n_{1,\alpha}=1` on every component.

This last argument is stronger than a bound on the sum of the ranks. If there were two components and only a total dimension of two, a hypothetical distribution $`(2,0)` would still meet the bound. The separate identity of each vacuum summand excludes that possibility. The unit is an isomorphism of lines component by component, as in Proposition 23.3. Proposition 22.3 then gives the equivalence in the stated range under the proper Levi hypotheses.

## Closing the induction

For clarity we list the remaining logical dependencies of the published argument. They are imported results, including the group-changing step, which is considerably subtler than factoring a root datum.

*Change of group.* In \[D-V, §2, in particular Corollary 2.3.10\] the comparison is reduced to almost simple simply connected groups by functoriality and change of group. The torus calculation enters the reduction. Induction can be organized by semisimple rank, since the derived groups of proper Levi factors have smaller rank and the reductions for them require only the corresponding smaller simple factors.

*Genus zero.* For a nontrivial semisimple group in the reduction, there is no irreducible spectral parameter on the projective line. Over the complex numbers this follows from the trivial fundamental group and the existence of a Borel reduction for the trivial system. The de Rham argument is recorded in \[D-V, §3.2\]. There is no open piece left.

*Type A.* The oper method of \[D-IV, §4.5\] as applied in \[D-V, §3.3\] handles $`\operatorname{SL}_n` in all genera. The geometry behind it is that a generic oper for an irreducible projective system can be studied using generically defined lines after a generic lift. Proposition 20.2 explains the flag once the line is given. The homological contractibility for the space of choices is a further theorem. This route includes the exception in genus two.

*Genus one outside type A.* The adjoint spectral group in the reduction has no irreducible parameters in this case \[D-V, Proposition 3.3.5\]. The matrices at the beginning of the chapter explain why simply saying that the fundamental group is abelian cannot justify a uniform version of this step.

Taken together these inputs establish the setting of Theorem 18.1. The argument in Chapters 19–24 explains the assembly of that proof. In particular it does not reproduce the proofs of the critical fundamental local equivalence, the enhanced parabolic comparison or the topology of the stack of local systems.

## What uniqueness means

At a specified irreducible parameter the categorical fiber of the comparison on $`U` is the category of complexes of vector spaces. Equivalently the normalized Hecke eigenobject generates the category with the eigenstructure retained, and other objects arise by tensoring with coefficient complexes. This is the multiplicity-one assertion. It does not say that only one underlying differential module is possible up to isomorphism. Taking two copies already contradicts such a reading. Forgetting the eigenstructure can also expose the action of the stabilizer, as in Chapter 18.

The next part varies the problem. It starts with the characteristic polynomial of a Higgs field, then introduces marked points and finally changes the realization of the sheaf theory. In each case ask which steps of the proof still have the same meaning. A spectral curve, a tame local monodromy and a Frobenius structure each introduce data absent from the count above.

## Exercises

*Exercise 24.1.* Show that the elliptic example has no lift to a representation of $`\mathbb Z^2` in $`\operatorname{GL}_2`. Is its projective image finite?

*Hint.* All possible lifts of each generator differ by scalars.

*Exercise 24.2.* Suppose a finite-dimensional representation of a finite abelian group has multiplicities $`m_\chi`. Compute the dimension of the invariant part after twisting by $`\psi^{-1}`. Where does characteristic zero enter?

*Hint.* Decompose into common eigenspaces.

*Exercise 24.3.* On a disjoint union of two connected proper reduced curves over $`k`, construct a sheaf of unital algebras with degree-zero sections of total dimension two and ranks $`(2,0)`, allowing the zero algebra with its unique unit map. Which geometric input excludes this distribution in the book?

*Hint.* Use a constant algebra on the first component.

*Exercise 24.4.* For a line $`\mathcal L` on $`Y`, derive the identification of maps from the translated vacuum without choosing a trivialization of $`\mathcal L`. Check the direction of the inverse.

*Hint.* Start with $`F\Xi(\mathcal L)` and move $`F` across the mapping sign.

## Solutions

*Solution 24.1.* Multiplying either matrix by a nonzero scalar leaves the commutator equal to $`-I`. A representation of the abelian group would have commutator $`I`. Projectively both squares are the identity, the generators are distinct and neither is trivial. They generate a group of order four isomorphic to the product of two cyclic groups of order two.

*Solution 24.2.* The $`\chi`-space acquires character $`\chi\psi^{-1}`. Its invariants are zero unless $`\chi=\psi`, in which case the entire space is invariant. The dimension is $`m_\psi`. In characteristic dividing the order a cyclic group of order $`p` can act by a two-by-two unipotent Jordan block. The block has just a one-dimensional invariant space although both composition factors are trivial. Semisimplicity was needed.

*Solution 24.3.* Use $`\mathcal O\oplus\mathcal O` with coordinatewise multiplication on the first component and the zero algebra on the other. A regular function on each proper connected reduced curve over $`k` is constant, giving the required count. The nonvanishing identity of each separate $`P_\alpha`, detected through the component comparison and extension theorem, rules out the zero component in geometric Langlands.

*Solution 24.4.* Linearity identifies the source with $`\mathcal L\star P`. Successive adjunctions give maps in $`Q` from $`\mathcal L` to $`\Psi LF\Xi(\mathcal O_Y)=A`. Dualizability rewrites these as maps from $`\mathcal O_Y` to $`\mathcal L^\vee\otimes A`, which are the indicated derived sections. The dual appears because the line started in the first argument.

# 25. Reading the coefficients of a Higgs field

Can one see a dual group before constructing a single eigensheaf? For the pair $`\operatorname{SL}_2,\operatorname{PGL}_2` there is a striking answer on the locus of smooth spectral curves. The two groups have identical infinitesimal invariant theory. Globally, however, one obtains two different abelian varieties over the same quadratic differential. They are dual to each other, and the difference between them is measured by a finite group of lines on the original curve.

We begin with coefficients and end this chapter with a section of the map they define. Then we will reconstruct the fibers, identify their duals and follow one fiber through the formation of a node. Throughout these four chapters $`X` is a smooth connected projective complex curve of genus $`g\ge 2`, and $`K=\omega_X` denotes its canonical line. Here $`K` is a bundle of differentials, revising the function field notation of Chapter 1.

## Three kinds of data on a bundle

A rank $`n` Higgs bundle is a vector bundle $`V` on $`X` together with an $`\mathcal O_X`-linear map $`\phi:V\to V\otimes K`. In higher dimension one imposes a commutation equation $`\phi\wedge\phi=0`, automatic on a curve. An invariant subbundle $`W` satisfies $`\phi(W)\subset W\otimes K`. The pair is stable when every nonzero proper invariant subbundle has strictly smaller slope $`\deg W/\operatorname{rk}W` than $`V`. Replacing strict inequality by weak gives semistability. Saturating an invariant subsheaf preserves invariance, because a local nonzero function carrying a section into that subsheaf also carries its image there after twisting by $`K`. Thus testing subbundles suffices.

For $`\operatorname{SL}_n` one specifies an isomorphism $`\det V\simeq\mathcal O_X` and imposes $`\operatorname{tr}\phi=0`. For a projective bundle the field is a section of its adjoint bundle tensored with $`K`. A lift to $`V` identifies the projective endomorphisms with endomorphisms modulo scalars, and over $`\mathbb C` taking the traceless representative is unique. Tensoring a lift with a line $`L` replaces $`V` by $`V\otimes L` and $`\phi` by $`\phi\otimes 1`. These transformations are invisible after projectivization.

The Higgs field is a cotangent vector of the kind computed in Chapter 2. A connection $`\nabla` behaves differently, as one can test just by multiplying a local section by a function. More generally a $`\lambda`-connection satisfies

$$`D(fs)=fD(s)+\lambda s\otimes df.`

The fiber at $`\lambda=0` is the Higgs or Dolbeault problem. For $`\lambda\ne 0` divide by $`\lambda` to obtain an ordinary connection, automatically flat on this curve. In a change of local frame the matrix at zero transforms by conjugation, so its characteristic polynomial glues in a way we will make precise. At nonzero $`\lambda` the derivative of the frame change adds a term that prevents this argument. In rank one a gauge change by a unit $`u` adds $`\lambda\,du/u` to the coefficient. Even the first characteristic coefficient of a local connection matrix is therefore unsuitable as a global coordinate.

This distinction is essential to the interpretation of the coming duality. It computes classical geometry of Higgs fibers. It provides no direct Fourier kernel between a category of differential modules on bundles and a category on derived de Rham local systems. The latter assertion involves the sheaf theories developed earlier and substantially more than duality of abelian varieties.

## The Hitchin map

Choose a local generator $`\kappa` of $`K` and write $`\phi=A\kappa`. Let $`a_i` be the coefficient of $`z^{n-i}` in $`\det(zI-A)` multiplied by $`\kappa^i`. The matrix coefficient is homogeneous of degree $`i` in $`A`. Changing $`\kappa` to $`u\kappa` multiplies $`A` by $`u^{-1}`, making $`a_i` unchanged as a section of $`K^i`. Conjugation invariance gives independence of the frame of $`V`. The construction commutes with base change and hence defines the Hitchin map \[A-Hitchin\]

$$`h:(V,\phi)\longmapsto(a_1,\ldots,a_n) \in\mathcal B_n=\bigoplus_{i=1}^n H^0(X,K^i).`

The same formulas work on the stack and on stable isomorphism classes. On semistable coarse moduli the coefficients are unchanged by passing to a graded object for a filtration by invariant subbundles of the same slope, because block triangular matrices have the product of the diagonal characteristic polynomials.

Since $`a_1=-\operatorname{tr}\phi`, the trace-free base $`\mathcal B_n^0` omits $`i=1`. For rank two set $`q=-a_2` and write the equation as $`z^2-q=0`, with $`z` understood intrinsically as a variable valued in $`K`. The sign convention makes $`\phi^2=q\,\operatorname{id}` as a map to $`V\otimes K^2`. A trace-free matrix $`\left(\begin{smallmatrix} a&b\\ c&-a\end{smallmatrix}\right)` gives $`q=a^2+bc` in the local frame. Under scaling of $`\phi` by $`s`, $`q` scales by $`s^2`, and more generally $`a_i` scales by $`s^i`.

*Proposition 25.1.* The dimensions of $`\mathcal B_n` and $`\mathcal B_n^0` are $`n^2(g-1)+1` and $`(n^2-1)(g-1)`, respectively.

*Proof.* Duality gives $`h^0(K)=g`. For each $`i\ge 2`, $`H^1(K^i)` is dual to the space of sections of $`K^{1-i}`, zero by negative degree. Hence $`h^0(K^i)=(2i-1)(g-1)`. Summing the odd integers through $`2n-1` gives $`n^2`. Weight one contributes one more than the extrapolation $`g-1`, yielding both formulas.

For comparison, if $`V` is stable as a vector bundle then $`H^0(\operatorname{End} V)` consists of scalars. Indeed a nonzero endomorphism of less than full generic rank has image of slope greater than that of $`V` as a proper torsion-free quotient, by stability applied to its kernel. After saturation the image would also have slope less than that of $`V` as a subbundle, a contradiction. Thus such an endomorphism cannot exist. The coefficients of the characteristic polynomial of an endomorphism are constant on the proper curve. Subtracting an eigenvalue times the identity gives a noninvertible generic map, necessarily zero. This proves the scalar claim.

It follows from Chapter 2 that the dimensions of deformations of the stable bundle and of its space of Higgs fields are each $`n^2(g-1)+1`. With determinant and trace fixed as above the endomorphism sheaf of trace zero has no sections and rank $`n^2-1`, giving the second dimension in Proposition 25.1 on both sides. The base has half the dimension of the cotangent chart in both cases. A dimension count alone gives neither generic smoothness nor isotropy of the fibers.

## A local calculation of the symplectic form

For perspective, the deformation complex of the Higgs pair is

$$`C^\bullet=\left[ \operatorname{End}V\xrightarrow{[\phi,-]} \operatorname{End}V\otimes K\right]`

in degrees zero and one. To see the differential, perturb the transition matrices by $`\epsilon a_{ij}` as in Chapter 2 and perturb the Higgs matrices by $`\epsilon b_i`. Expanding the new compatibility condition gives

$$`b_j-b_i=[\phi,a_{ij}],`

where all matrices have been transported to one frame and we use $`a_{ij}` from left multiplication of the transition matrix. A frame correction $`1+\epsilon c_i` changes $`a_{ij}` by $`c_i-c_j` in that frame and changes $`b_i` by $`-[\phi,c_i]`. These equations present the degree-one hypercohomology of $`C^\bullet` as first-order deformation classes. The trace pairing satisfies

$$`\operatorname{tr}([\phi,a]b) =-\operatorname{tr}(a[\phi,b]).`

It exchanges the two terms, after twisting the dual by $`K`, so Serre duality pairs degree-one hypercohomology with itself. The sign for the two degree-one arguments is alternating. On the cotangent chart this is the familiar pairing between a change of bundle and a change of field.

Here is one concrete consequence. Suppose two deformations can both be represented with $`b_i=0` and with transition changes commuting with $`\phi`. The pairing of these directions vanishes because the trace pairing to $`K` takes one entry from each term of the complex. In Chapter 26 precisely these representatives arise by deforming a line bundle on a fixed smooth spectral curve. This explains isotropy there without relying on the dimension coincidence alone.

## A section from a choice of square root

Fix a theta characteristic, a line $`S` with $`S^2\simeq K`. Such a line exists. Start with any degree $`g-1` line, then correct its square by taking a square root of a degree zero discrepancy in $`J`. On the complex torus $`J` multiplication by two is surjective. Its kernel $`J[2]` acts freely and transitively on the choices of isomorphism class of $`S`.

*Proposition 25.2.* Put $`V=S\oplus S^{-1}` with its displayed determinant trivialization. For every $`q\in H^0(X,K^2)` the pair with field

$$`\phi_q=\begin{pmatrix}0&q\\1&0\end{pmatrix}`

is stable as a Higgs pair, has trace zero and maps to $`q` under the signed rank two Hitchin map.

*Proof.* The lower left entry lies in $`S^{-2}K\simeq\mathcal O_X` and the upper right in $`S^2K\simeq K^2`. Thus the matrix is globally defined and squares to $`q` times the identity. If a line subbundle $`W` is invariant, its projection to $`S^{-1}` cannot vanish identically. Otherwise it lies generically in $`S`, which the lower left isomorphism carries to the other summand tensored with $`K`. A nonzero map $`W\to S^{-1}` forces $`\deg W\le 1-g<0`, proving stability. The proof also applies at $`q=0`.

The underlying $`V` is unstable because its first summand has positive degree. At zero the section produces a nonzero nilpotent field, while any stable degree zero rank two vector bundle with trivial determinant and zero field would have the same characteristic coefficients. The characteristic map forgets far more in the nilpotent fiber than its simple formula suggests.

## Problems on the Hitchin base

*Exercise 25.1.* Let $`\phi` have rank two and unrestricted trace. Find the signed quadratic coefficient of its traceless part and check invariance under adding $`\eta\,\operatorname{id}` with $`\eta\in H^0(X,K)`.

*Hint.* Complete the square in the characteristic polynomial.

*Solution 25.1.* Set $`t=\operatorname{tr}\phi` and $`d=\det\phi`. The traceless field is $`\phi-t\,\operatorname{id}/2`, with polynomial $`z^2-(t^2/4-d)`. Adding the scalar field changes $`t` to $`t+2\eta` and $`d` to $`d+\eta t+\eta^2`. Substitution leaves $`q=t^2/4-d` unchanged. This is why a projective field has a well-defined quadratic invariant independent of the scalar part of a lift.

*Exercise 25.2.* Calculate the differential of the signed Hitchin map at a trace-free field $`\phi` in the direction of another trace-free field $`b` on the same bundle. Use it to show surjectivity of the differential at the section of Proposition 25.2 and failure at a zero field.

*Hint.* Use $`q=\operatorname{tr}(\phi^2)/2`.

*Solution 25.2.* The linear term in the trace is $`\operatorname{tr}(\phi b+b\phi)/2=\operatorname{tr}(\phi b)`. At the section, taking $`b` with upper right entry an arbitrary quadratic differential and all other entries zero returns exactly that differential. At a zero field every such derivative vanishes. Allowing variation of the bundle still gives zero there, since every first-order local representative of a deformation has field $`\epsilon b_i` and square zero. In particular the two kinds of points over the nilpotent value have different infinitesimal behavior.

*Exercise 25.3.* Replace $`K` by a line $`D` of degree $`m>2g-2` as the twisting line in the definition of the Higgs field. Compute the resulting full base dimension. Compare it with Proposition 25.1.

*Hint.* In the new range the weight-one term has vanishing first cohomology.

*Solution 25.3.* For every $`i\ge 1` the dimension is $`im+1-g` by duality and Riemann–Roch. The sum is $`mn(n+1)/2+n(1-g)`. Substituting $`m=2g-2` would give $`n^2(g-1)`, missing one in the canonical case because $`H^1(K)` has dimension one. A line of the same degree as $`K` but not isomorphic to it still has vanishing first cohomology. Thus the missing term detects the actual line and cannot be recovered from degree alone.

*Exercise 25.4.* For the section at $`q=0`, describe all invariant line subbundles. Find the trace-free endomorphisms of $`V` commuting with the field.

*Hint.* Work first at the generic point with a single nilpotent Jordan block.

*Solution 25.4.* There is exactly one invariant generic line, its kernel, namely the second summand. The unique saturated extension is $`S^{-1}`. A commuting endomorphism is locally a linear combination of the identity and the nilpotent block. Its trace-free part has only a lower left entry. For an ordinary endomorphism that entry must be a section of $`S^{-2}=K^{-1}`, which has negative degree. Hence it vanishes. The section is stable and has no infinitesimal trace-free symmetry even at this nongeneric value.

*Figure 25. The curve on the cover.*

On the jacket the three roots of $`w^3-3w=z` are followed as $`z` travels around circles of radii just above two and larger. The drawing uses a tilted real coordinate grid in the $`w`-plane. The critical points $`w=\pm1` map to $`\mp2`. At $`w=1+h` the expansion is $`-2+3h^2+h^3`. Thus two roots exchange under a small circuit of the critical value. The same analysis at $`-1` exchanges a different pair.

The graph shows the real slice. Between the two critical values all three roots are real. Outside, just one is real. Over the complex line the degree remains three, counting multiplicity. On the jacket a single turn around both branch values transports labels by a three-cycle, as can also be seen by deforming to a large circle and comparing with $`w^3=z`.

# 26. Reconstructing a bundle from its eigenvalues

Over a point where a Higgs field has distinct eigenvalues, its eigenspaces split the fiber into lines. If these lines could be followed around the curve one at a time, much of the rank $`n` problem would reduce to rank one. In general the eigenvalues permute, and at a branch point even the number of distinct lines can change. The right object to follow is one line on a new curve whose functions already know the characteristic polynomial.

## A finite algebra on the original curve

Let $`\rho:\operatorname{Tot}(K)\to X` denote the total space of the line of differentials. At a pair $`(x,\xi)` the value of the tautological section $`z` of $`\rho^*K` is $`\xi`. Given $`a=(a_1,\ldots,a_n)` in the full Hitchin base, define the spectral curve $`Y=Y_a` by vanishing of the section

$$`P_a(z)=z^n+a_1z^{n-1}+\cdots+a_n`

of $`\rho^*K^n`, suppressing the pullbacks. Write $`\pi:Y\to X` for the restricted projection. We will allow this curve to be singular. The assumption of integrality will enter at a precise step.

On a trivializing open for $`K`, introduce a scalar coordinate $`w` by $`z=w\kappa`. The coordinate algebra of the spectral cover over an affine open with ring $`R` is the quotient of $`R[w]` by a monic polynomial of degree $`n`. Division by that polynomial gives a basis $`1,w,\ldots,w^{n-1}`, valid even where the polynomial acquires a repeated root. Changes of frame rescale the powers without mixing them. Thus $`\pi` is finite flat of degree $`n` and as an $`\mathcal O_X`-module

$$`\mathcal R=\pi_*\mathcal O_Y =\bigoplus_{i=0}^{n-1} K^{-i}.`

Multiplication in this module uses the coefficients $`a_i` to reduce higher powers. The module alone therefore says little about the singularities of $`Y`. It does give properness of $`Y` over the ground field via finiteness over $`X`.

*Proposition 26.1.* The arithmetic genus $`p_a(Y)=1-\chi(\mathcal O_Y)` equals $`1+n^2(g-1)`. If $`Y` is smooth then it is connected.

*Proof.* Since $`\pi` is finite, sheaf cohomology of $`\mathcal O_Y` equals that of $`\mathcal R`. For $`i\ge 0` one has $`\chi(K^{-i})=-(2i+1)(g-1)`. Summing gives $`-n^2(g-1)`. Further, all terms with $`i>0` have no global sections. Hence $`H^0(\mathcal O_Y)=\mathbb C`. A disconnection would give a nonconstant idempotent, impossible. This connectedness argument works for any $`Y` here. A smooth connected curve is integral.

A second calculation is useful when $`Y` is smooth. The canonical line of the total space of $`K` is trivial, since the vertical tangent is $`\rho^*K` and the horizontal quotient is $`\rho^*T_X`. By adjunction $`\omega_Y=\pi^*K^n`. Its degree $`n^2(2g-2)` agrees with Proposition 26.1. The calculation also shows how changing the twisting line would change the answer.

## The spectral correspondence for an integral curve

A coherent sheaf on an integral curve has rank one if its generic fiber has dimension one over the function field of that curve. It is torsion free if a section killed by any nonzero local function must vanish. Equivalently it has no nonzero subsheaf of finite support, as can be seen by taking the kernel of the map to the generic fiber. On a smooth curve such a sheaf is a line bundle. The implication fails at a node.

*Theorem 26.2 (Beauville–Narasimhan–Ramanan correspondence).* Suppose $`Y_a` is integral. The groupoid of rank $`n` Higgs bundles on $`X` with characteristic coefficients $`a` is equivalent to that of torsion-free rank one coherent sheaves $`F` on $`Y_a`. The field on $`V=\pi_*F` comes from multiplication by $`z`. Every resulting Higgs bundle is stable. This is the fixed-curve form of the correspondence in \[A-BNR\].

*Proof.* A coherent sheaf on $`Y` is equivalent to a coherent $`\mathcal R`-module on $`X` since $`\pi` is finite. On the local chart above an action of $`\mathcal R` on $`V` specifies an endomorphism representing $`w` which satisfies the monic polynomial. For a Higgs field the local matrix in frame $`\kappa` has precisely this property by Cayley–Hamilton. Rescaling $`\kappa` rescales both matrix and coordinate together. This gives an action globally and hence a sheaf $`F`.

Let $`k_X` and $`k_Y` be the function fields. Integrality makes the generic polynomial irreducible and $`\mathcal R\otimes k_X=k_Y` a field of degree $`n` over $`k_X`. The generic fiber of $`V` has dimension $`n` over $`k_X`, hence dimension one over $`k_Y`. A finite-support subsheaf of $`F` would push forward to a finite-support subsheaf of $`V`, which has none. Pushforward for a finite morphism is faithful by the module description, so $`F` is torsion free.

Conversely a rank one torsion-free $`F` pushes forward to a sheaf of generic rank $`n`. Multiplication by a nonzero local function of $`X` remains injective on $`F` because the function stays nonzero on the integral cover. Thus the direct image is torsion free, hence a vector bundle on the smooth base. Multiplication by $`z` and the projection formula give a Higgs field. Its generic characteristic polynomial is $`P_a` in a local frame, since multiplication by a generator of the field extension has minimal polynomial of degree $`n`. Equality of the coefficients extends from the generic point to the whole curve. Arrows intertwining these Higgs fields are precisely $`\mathcal R`-linear isomorphisms, proving equivalence.

Finally an invariant subbundle would give a generic $`k_X`-subspace preserved by the generator, hence by all of $`k_Y`. A one-dimensional vector space over $`k_Y` has no proper nonzero such subspace. Thus every pair is stable regardless of the slope of the underlying bundle.

For a smooth cover the constructions also describe families in the fiber of the Hitchin map. A Higgs bundle family supplies a coherent sheaf on the fixed spectral curve times the parameter scheme, flat over the parameter scheme since its underlying finite direct image is flat there. All its fibers are lines. Locally lift a generator of a fiber. Nakayama's lemma gives a surjection from the structure sheaf nearby, and flatness over the base shows its kernel has zero fiber. Applying Nakayama again to the kernel proves local freeness for families of finite presentation over noetherian bases. Conversely a line on the family pushes forward to a vector bundle by finite flatness. Locally as an invertible module over the finite algebra it has the same characteristic polynomial for multiplication as the algebra itself. This works over infinitesimal parameters as well as over points.

## Degrees, genus and the symplectic dimension

Use $`\deg F=\chi(F)-\chi(\mathcal O_Y)` for a rank one torsion-free sheaf on the integral curve. This agrees with line-bundle degree in the smooth case. For $`V` of degree $`d` the equality of cohomology under the finite map gives

$$`\begin{aligned} \deg F&=d+n(1-g)+n^2(g-1)\\ &=d+n(n-1)(g-1). \end{aligned}`

Put $`m=d+n(n-1)(g-1)`. For this degree on a smooth spectral curve, the space of line classes is $`\operatorname{Pic}^m Y`. This is a torsor under $`J_Y=\operatorname{Pic}^0Y`. Without a choice of origin identifying this fiber with a group is unwarranted. The groupoid has scalar automorphisms at each line, just as for the original stable Higgs pair.

Its tangent space as a variety of line classes has dimension $`p_a(Y)`, equal to the full Hitchin base dimension by Proposition 25.1. Represent a tangent vector by changing the transition functions of $`F` by units $`1+\epsilon f_{ij}`. On a sufficiently small open of $`X` the line over the finite preimage can be trivialized. Indeed the algebra over a local ring is semilocal and an invertible module there is free, so a generator extends after shrinking. In these frames the field is multiplication by $`z` and does not move as the transition functions change. The changed transitions commute with $`z`, giving the representatives with zero local field variation discussed in Chapter 25. Hence the tangent directions along the smooth spectral Picard fiber pair to zero.

To check half dimension in the full stable-pair tangent space even when the underlying bundle is unstable, take the Euler characteristic of $`C^\bullet` from Chapter 25. The two sheaves have Euler characteristics $`-n^2(g-1)` and $`n^2(g-1)` by Riemann–Roch. Degree zero hypercohomology is the space of commuting endomorphisms, equal by the module equivalence to $`H^0(Y,\mathcal O_Y)=\mathbb C`. Degree two has the same dimension by duality of the complex. Hence degree one has dimension $`2+2n^2(g-1)`. Our isotropic tangent has exactly half that dimension, making it a Lagrangian subspace. This is an infinitesimal calculation at the smooth spectral locus. The complete integrable-system theory is due to Hitchin \[A-Hitchin\].

## The branch point where diagonalization fails

In the trace-free rank two case the equation is $`z^2=q`. A zero of $`q` of order one has local analytic model $`w^2=t` after taking a square root of a unit. The spectral curve is smooth there, with local parameter $`w`. For the free rank one spectral module the basis $`1,w` over the base has multiplication matrix

$$`\begin{pmatrix}0&t\\1&0\end{pmatrix}.`

At $`t=0` the matrix is a single nilpotent Jordan block. It has just one eigenline. The fiber of the algebra is $`\mathbb C[w]/(w^2)`, of length two and supported at one point. Replacing it by the reduced point would discard the second basis vector and lose the original bundle rank. Thus the same example explains both the failure of a direct eigenline decomposition on $`X` and the success of the spectral line on $`Y`.

Quadratic differentials with only simple zeros exist. The canonical system has no base point for $`g\ge 2`. Indeed $`h^0(\mathcal O_X(x))=1` by the simple pole argument in Chapter 1, and Riemann–Roch gives $`h^0(K(-x))=g-1`. Squaring a section nonzero at a prescribed point proves base point freeness for $`K^2`. Bertini's theorem for a base point free linear system in characteristic zero gives a smooth general divisor on the curve, hence a reduced one. There are $`4g-4` simple branch points. Riemann–Hurwitz gives

$$`2g(Y)-2=2(2g-2)+(4g-4),`

recovering $`g(Y)=4g-3`.

## Moving a spectral line by one point

Suppose the cover is smooth and $`x` is unramified. For each $`y` over $`x`, the inclusion $`F\hookrightarrow F(y)` pushes down to an upper modification of length one intertwining both fields. Conversely a length one upper modification compatible with the field is a map of spectral lines with quotient of length one over $`x`, hence of this form for a unique $`y`. One way to see this directly is to look at the line of principal parts from Proposition 2.3. It must be invariant under the value of the field at $`x` in a local frame. The $`n` distinct eigenlines give exactly the $`n` choices.

At a simple branch point for the double cover the set of choices has just one point. The scheme of invariant lines retains more information. In the matrix above write a line near the special eigenline as the span of $`(u,1)`. Its image is $`(t,u)`, proportional to $`(u,1)` precisely when $`u^2=t`. Thus the scheme of choices is the spectral curve locally, with the nonreduced length two fiber just calculated. This is a local model of a Hecke operation restricted by a Higgs field. It does not assert that the unrestricted Hecke correspondence of Chapter 2 has finite fibers.

## Problems on spectral reconstruction

*Exercise 26.1.* Find the spectral line of the section in Proposition 25.2 when $`Y` is smooth and use it to check the degree shift.

*Hint.* Begin with $`\pi_*\mathcal O_Y=\mathcal O_X\oplus K^{-1}` and tensor by $`S`.

*Solution 26.1.* The choice $`F=\pi^*S` has direct image $`S\oplus SK^{-1}=S\oplus S^{-1}`. Multiplication by $`z` sends the first basis element to the second and the second back to $`q` times the first in a local frame. This is the specified matrix. The spectral degree is $`2(g-1)`, precisely the shift for $`n=2,d=0`.

*Exercise 26.2.* For a smooth degree $`n` spectral curve compute the degree of the ramification divisor and compare it with the weight of the polynomial discriminant.

*Hint.* Apply Riemann–Hurwitz and count pairs of roots.

*Solution 26.2.* The degree is $`2n^2(g-1)-n(2g-2)=2n(n-1)(g-1)`. The product of squared differences over unordered pairs of roots has weight $`2\binom n2=n(n-1)`, so the discriminant is a section of $`K^{n(n-1)}` of exactly that degree. The equality of degrees alone does not prove a scheme-level equality of the branch and discriminant divisors.

*Exercise 26.3.* Give a trace-free rank two field with characteristic polynomial $`z^2` which cannot arise from a line bundle on the double zero section.

*Hint.* Compare the generic action with multiplication by $`w` on $`k_X[w]/(w^2)`.

*Solution 26.3.* Take the zero field on any rank two bundle. Its generic module is killed by $`w`. A line bundle on the double section is generically free of rank one over the dual numbers of the function field. On a free generator multiplication by $`w` is nonzero, so the modules cannot agree. Integrality in Theorem 26.2 prevented precisely this choice of generic module.

*Exercise 26.4.* Let $`\gamma` circle once around a simple branch point of the double cover. Describe what happens to the two upper modifications compatible with the field. Does the induced permutation persist around a loop traversing $`\gamma` twice?

*Hint.* Use the invariant-line coordinate $`u`.

*Solution 26.4.* Along $`t=re^{i\theta}` the lifts are $`u=\pm\sqrt r e^{i\theta/2}`. A full turn exchanges them and a second turn brings both back. Thus the two modifications have transposition monodromy. No continuous labeling on a punctured disk is possible, even though either modification can be singled out on a simply connected sector.

# 27. The two Prym fibers

Fix a quadratic differential $`q` with only simple zeros and let $`\pi:Y\to X` be the smooth spectral double cover $`z^2=q`. Its involution $`\sigma` sends $`z` to $`-z`. Set $`J_X=\operatorname{Pic}^0 X` and $`J_Y=\operatorname{Pic}^0 Y`. The first group we will study preserves the determinant of a pushforward. The second records what remains when all tensorings from the base are forgotten. They have equal dimensions, but the map from the first to the second has degree $`2^{2g}`.

The geometry is part of the duality of Hitchin systems developed for this pair of groups in \[A-HT\]. We will prove the comparison on smooth complex fibers of isomorphism classes. Choosing origins, retaining stabilizers and constructing universal kernels in families are separate matters.

## The norm and its determinant correction

Define the norm of a line $`F` on $`Y` by

$$`\operatorname{Nm}(F)= \det(\pi_*F)\otimes\det(\pi_*\mathcal O_Y)^{-1}.`

The correction ensures that the trivial line has trivial norm. For the present double cover $`\det(\pi_*\mathcal O_Y)=K^{-1}`, which has negative degree. Forgetting it would impose the wrong degree and therefore select the wrong component on $`Y`.

*Lemma 27.1.* If $`D=\sum_y n_y y` is a divisor on $`Y`, then

$$`\operatorname{Nm}(\mathcal O_Y(D)) \simeq \mathcal O_X\left(\sum_y n_y\pi(y)\right).`

In particular the norm is multiplicative on classes, preserves degree and satisfies

$$`\begin{aligned} \operatorname{Nm}(\pi^*L)&\simeq L^2,\\ \pi^*\operatorname{Nm}(F)&\simeq F\otimes\sigma^*F. \end{aligned}`

*Proof.* Adding a point $`y` to a spectral line gives an inclusion with quotient of length one. Exact direct image under the finite map gives an inclusion of rank two bundles with length one quotient at $`\pi(y)`, also at a ramification point because both residue fields are $`\mathbb C`. The determinant grows by $`\mathcal O_X(\pi(y))` by Proposition 2.3. Starting with zero and reversing the argument to subtract points proves the formula. Every line has a divisor presentation. The sum formula yields multiplicativity and degree. Pulling a point up and then pushing down counts it twice. Pushing a point down and pulling back gives $`y+\sigma(y)`, with coefficient two if $`y` is ramified. Extending linearly proves the identities.

These operations are algebraic on Picard varieties. In families a finite flat projection takes a line to a locally free sheaf and commutes with base change, and a twist by a line from the parameter scheme changes the determinant by its square pulled back from that parameter scheme. Thus passage to the Picard class is well-defined in families. The identities on complex points give identities of morphisms on these reduced varieties.

Write $`N:J_Y\to J_X` for the degree zero norm and $`i:J_X\to J_Y` for pullback. The composite $`Ni` is multiplication by two, surjective on the complex torus $`J_X`. Hence $`N` is surjective. This proves that every required norm of the correct degree occurs, by starting with any spectral line of that degree and correcting its norm through $`J_Y`.

## Connectedness of the kernel

Define the Prym variety $`P` as the identity component of $`\ker N`. It is important to decide whether there are other components. Differentiation cannot answer that question. Instead we will use a loop near a branch point, where lifting a closed path need not produce a closed path.

*Lemma 27.2.* For this ramified double cover the map $`\pi_*:H_1(Y,\mathbb Z)\to H_1(X,\mathbb Z)` is surjective. The norm has connected kernel and $`i` is injective.

*Proof.* Choose a base point outside the branch set. Each homology class on $`X` is represented by a based loop avoiding the finite branch set, by perturbing the loop. If it has trivial sheet permutation, a lift starting on either sheet is closed. Otherwise append a based loop following a path to a small circle about one branch point, going around that circle once and returning along the path. This appended loop has zero homology on $`X` and its permutation exchanges the sheets by the equation $`w^2=t`. The concatenation now has a closed lift with the prescribed image in homology. This proves surjectivity.

For a surjection $`f:U/\Lambda\to W/\Delta` of complex tori induced by a surjective linear map $`F:U\to W`, the component group of its kernel is $`\Delta/F(\Lambda)`. Indeed a lift $`u` of a kernel point gives $`Fu\in\Delta`, well-defined modulo $`F(\Lambda)`. Every such class occurs. The zero class is the image of the vector space $`\ker F`, connected, while the lattice quotient is discrete. For the norm the lattice map is exactly $`\pi_*` under the period descriptions of the Jacobians. To verify it, compose the Abel map of $`Y` based at $`y_0` with $`N`. Lemma 27.1 gives the Abel map of $`X` based at $`\pi(y_0)` composed with $`\pi`. Abel maps induce the period-lattice identifications on first homology. The kernel is therefore connected.

For the last assertion, suppose $`L\in J_X` has trivial pullback. Projection formula gives

$$`H^0(Y,\pi^*L)\simeq H^0(X,L)\oplus H^0(X,LK^{-1}).`

The second term vanishes by degree. The left side contains a nonzero section, so the degree zero line $`L` is trivial. Over $`\mathbb C` this proves injectivity as an inclusion of abelian varieties, since the kernel is smooth, also seen by differentiating $`Ni=[2]`.

In particular $`\ker N=P` and $`\dim P=(4g-3)-g=3g-3`. For comparison, on a connected unramified double cover the sheet permutation is already a nonzero homomorphism from $`H_1(X,\mathbb Z)` to $`\mathbb Z/2`. The classes with closed lifts are its kernel, of index two. Thus that norm has two kernel components. Dropping ramification from the proof would change the answer.

## Fixed determinant and projective equivalence

Take a line $`D` of degree $`d` on $`X`. The spectral objects with determinant isomorphic to $`D` form the set

$$`\mathcal T_D= \{F\in\operatorname{Pic}^{d+2g-2}Y: \operatorname{Nm}(F)=DK\}.`

This set is a torsor under $`P` by Lemmas 27.1 and 27.2. For $`D=\mathcal O_X`, choosing a theta characteristic $`S` gives the origin $`\pi^*S` from Exercise 26.1. The scalar automorphisms of a stable pair act on a determinant identification through the square of the scalar. Over $`\mathbb C` every scalar has a square root, so specifying the identification leaves the set of isomorphism classes unchanged, and the stabilizer becomes $`\mu_2`.

A projective pair forgets the possibility of distinguishing $`V` from $`V\otimes L`. For completeness, two lifts of an identified projective bundle differ by a line. Choose local frames giving the same projective frames. Their changes of coordinates differ by scalar functions satisfying the cocycle condition, hence by a line bundle. Trace-free representatives of the fields then agree in the identified projective frames because their difference would be scalar of trace zero. On $`Y` this relation tensors $`F` by $`\pi^*L` by projection formula.

Over our complex curve every principal $`\operatorname{PGL}_2`-bundle lifts to a vector bundle. In the analytic topology local lifts of projective transition functions have a scalar cocycle obstruction in $`H^2(X,\mathcal O_X^\times)`. The exponential sequence places this group between $`H^2(X,\mathcal O_X)` and $`H^3(X,\mathbb Z)`, both zero on a compact complex curve. Correcting the lifts gives a holomorphic vector bundle, algebraic by GAGA. Thus describing the projective fiber through vector bundle lifts loses no classes here.

The degree of a lift is well-defined modulo two and either parity can occur. Fix one parity and choose $`D` of degree $`d` of that parity. By twisting by a line of integral degree any lift can first be made to have degree $`d`. The remaining determinant discrepancy is a degree zero line, which has a square root. Twisting by a suitable such root makes the determinant $`D`. Two such choices differ by $`J_X[2]`. Stability causes no further deletions on our spectral locus. A proper invariant projective line reduction for rank two would give an invariant line in the generic vector space after lifting, impossible by Theorem 26.2.

It follows that the projective fiber of that parity is the quotient $`\mathcal T_D/i(J_X[2])` on isomorphism classes. The action is free since $`i` is injective and tensoring in a Picard variety is translation. Equivalently one may quotient the entire spectral Picard component of degree $`d+2g-2` by $`i(J_X)`. To compare, every orbit meets $`\mathcal T_D` by surjectivity of multiplication by two, and two points of that intersection differ by $`i(J_X[2])`. The abelian variety acting on the projective torsor is therefore

$$`Q=J_Y/i(J_X).`

## Why the quotient is the dual

*Theorem 27.3.* Under the canonical principal polarizations of the Jacobians the dual of $`N` is $`i`. Consequently $`Q\simeq P^\vee`, and the natural map $`P\to Q` is an isogeny with kernel $`i(J_X[2])`.

*Proof.* We spell out the adjointness of norm and pullback on integral homology. The principal polarization of a complex Jacobian identifies its lattice with its dual by the oriented intersection form. In the period lattice model the norm is $`\pi_*` as proved above. The map $`i` on lattices is the transfer $`\pi^!`, obtained by pulling back the Poincaré dual cohomology class and taking Poincaré duality back to homology on $`Y`. To see this description, use the exponential sequence presenting the Jacobian as $`H^1(\mathcal O)/H^1(\mathbb Z)` with the usual $`2\pi i` convention. Pullback acts there by ordinary cohomological pullback, and identifying the lattice with homology uses Poincaré duality.

For $`u\in H_1(Y,\mathbb Z)` and $`v\in H_1(X,\mathbb Z)`, evaluation of the pulled back cohomology class gives

$$`(\pi_*u,v)_X=(u,\pi^!v)_Y.`

Geometrically choose transverse cycles away from branch points. Each intersection on the left, counted with its lifted branch, gives an intersection with the inverse image cycle on the right, preserving orientation signs. Thus the lattice maps are adjoints for the two principal polarizations, which gives the duality of the homomorphisms since homomorphisms of complex tori are determined by their lattice maps.

The exact sequence $`0\to P\to J_Y\to J_X\to 0` dualizes to

$$`0\longrightarrow J_X^\vee \xrightarrow{N^\vee}J_Y^\vee \longrightarrow P^\vee\longrightarrow 0.`

One can verify exactness on underlying real tori by writing degree zero line classes as unitary characters of the period lattices. Every such class has a unique unitary representative by the Hodge decomposition of degree one cohomology. The lattice sequence is exact with free quotient by Lemma 27.2, so every character of the sublattice extends and those trivial on it factor through the quotient. These maps come from the holomorphic pullback maps on the dual abelian varieties. Apply the principal polarizations and the adjointness just proved to identify the last quotient with $`Q`.

Finally $`P\cap i(J_X)=i(J_X[2])` by $`Ni=[2]`. The map $`P\to Q` is surjective since every $`y\in J_Y` can be corrected by subtracting $`i(x)` where $`2x=N(y)`. The kernel has $`2^{2g}` elements by the lattice rank of $`J_X`. This proves the isogeny assertion.

The map to the dual in this theorem is induced by restricting the polarization of $`J_Y` to $`P`. Its nontrivial kernel warns against equating a subvariety of a principally polarized Jacobian with its dual by restriction of the same polarization. A theta characteristic can choose an origin in the fixed-determinant torsor, but it cannot make this kernel disappear.

## Problems on the dual fibers

*Exercise 27.1.* Compute the kernel of the addition isogeny $`P\times J_X\to J_Y`, $`(u,v)\mapsto u+i(v)`. Determine how the deck involution acts on the two factors.

*Hint.* Apply $`N` and then use the second identity in Lemma 27.1.

*Solution 27.1.* The kernel consists of $`(-i(v),v)` with $`2v=0`. Every element of $`J_Y` is a sum as in the proof of Theorem 27.3, so the map is an isogeny. In additive notation $`y+\sigma^*y=iN(y)`, giving $`\sigma^*u=-u` on $`P`. On $`i(J_X)` it acts trivially because $`\pi\sigma=\pi`. These descriptions agree on their intersection since every element there has order dividing two.

*Exercise 27.2.* Determine the elementary divisors of the polarization of $`P` induced from $`J_Y`, using the description of its kernel.

*Hint.* A polarization of type $`(d_1,\ldots,d_m)` has kernel the product of two copies of each $`\mathbb Z/d_i`.

*Solution 27.2.* The kernel is elementary abelian of order $`2^{2g}`. Thus each $`d_i` divides two, and exactly $`g` of the $`d_i` equal two. Since $`\dim P=3g-3`, the remaining $`2g-3` entries equal one. For genus two the type is $`(1,2,2)` and the isogeny has degree sixteen.

*Exercise 27.3.* Show that a replacement $`S\mapsto S\otimes\eta` of a theta characteristic produces the same projective point of the signed Hitchin section. Does it preserve the fixed-determinant point on the smooth locus?

*Hint.* Express both spectral lines by pullback.

*Solution 27.3.* The ratio $`\eta` is two-torsion, so the spectral lines differ by $`i(\eta)`. This translation dies in $`Q`. In the fixed-determinant torsor $`i` is injective and translation by a nonzero element has no fixed point. Thus equality there holds precisely for trivial $`\eta`.

*Exercise 27.4.* Starting at a smooth spectral line $`F` with norm $`K`, make an upper modification at $`y` and a lower one at its conjugate $`\sigma(y)`. Describe the resulting point and its behavior at ramification.

*Hint.* Compare the two divisors after pushing down.

*Solution 27.4.* The new line is $`F(y-\sigma(y))`. Its ratio to $`F` has trivial norm, so this is translation by the Prym point $`\mathcal O_Y(y-\sigma(y))`. Switching sheets negates the translation. At a ramification point $`y=\sigma(y)` the translation becomes zero. This gives a geometric map from the spectral curve into $`P` independent of the choice of $`F`, even though the torsor itself has no chosen origin.

*Figure 27. The dual of a connected kernel.*

For the ramified double cover of this chapter put $`P=\ker(\operatorname{Nm})`. The top row describes an abelian subvariety and its quotient. Dualizing reverses the arrows. The lower row uses the principal polarizations of the Jacobians to identify the dual of the norm with pullback. The quotient on the lower right is the dual abelian variety of $`P`.

This is a useful place to resist canceling two equal dimensions. A polarization on the larger Jacobian restricts to an isogeny from $`P` to its dual. Its kernel is the intersection with the image of the pullback. The relation between norm and pullback puts that intersection over two-torsion. Equal dimensions alone cannot see this finite subgroup.

# 28. A node in the spectral curve

Let two branch points of the double cover collide. A cycle disappears from the normalization of the spectral curve. Nevertheless the expected dimension of the Hitchin fiber remains $`3g-3` for fixed determinant. What parameter takes the place of the missing direction, and what happens when that parameter tends to zero?

Take $`q\in H^0(X,K^2)` with exactly one double zero $`x` and all other zeros simple. Write $`C` for the spectral curve $`z^2=q` and $`\pi:C\to X` for its projection. The $`4g-6` simple zeros ensure that $`q` cannot be a square in the function field after a rational trivialization of $`K`, since the order of a square is even. Thus the generic polynomial is irreducible. The locally free algebra of Chapter 26 injects into its generic field over any affine trivialization, so $`C` is integral. We will focus on this one degeneration, keeping the distinction between an integral singular curve and a reducible one visible throughout.

## The lost genus

Near $`x` choose a local parameter $`t` and take a square root of a unit to write the equation analytically as $`w^2=t^2`. At the singular point $`c` over $`x` the completed local ring is

$$`R=\mathbb C[[u,v]]/(uv),\qquad u=w-t,\quad v=w+t.`

Its normalization and its embedding there are

$$`\begin{aligned} B&=\mathbb C[[u]]\oplus\mathbb C[[v]],\\ R&=\{(f,h)\in B:f(0)=h(0)\}. \end{aligned}`

Indeed every element of the power series quotient is a constant plus terms of positive degree in one variable or the other. The two projections give the two branches, and adjoining either branch idempotent makes their product algebra, finite over $`R` and normal. The completed ring has zero divisors although the global curve is integral. Two analytic branches at a point need not belong to two global irreducible components.

Write $`\nu:\widetilde C\to C` for normalization and $`a,b` for the points above $`c`. The difference of the two constant terms gives the quotient sequence

$$`0\to\mathcal O_C\to\nu_*\mathcal O_{\widetilde C} \to k_c\to0.`

The local computation proves exactness upon completion and hence exactness on stalks. Away from $`c` normalization is an isomorphism. Taking Euler characteristics shows $`g(\widetilde C)=p_a(C)-1=4g-4`. The map $`\widetilde\pi=\pi\nu` is a double cover branched at the remaining $`4g-6` simple points and unramified above $`x`. Riemann–Hurwitz gives the same genus.

Another description removes the square factor at the outset. Set $`D=K(-x)` and view $`q` as a section of $`D^2` using the prescribed double zero. In a frame at $`x` the new coordinate on the cover is $`w/t`. The equation for this coordinate now has a unit on the right and separates the two branches. Away from $`x` the old and new coordinates determine one another. The smooth resulting cover is the normalization, and the monic algebra calculation gives

$$`\widetilde\pi_*\mathcal O_{\widetilde C} =\mathcal O_X\oplus K^{-1}(x).`

The extra twist at $`x` will cancel a determinant correction below.

## A concrete collision in genus two

A one-parameter calculation shows how this singular fiber can be reached from the situation of Chapter 27. Take $`X` in affine form $`y^2=f_6(t)`, with $`f_6` a square-free polynomial of degree six, and use the smooth projective completion. Choose a root $`r` and a finite value $`s` different from every root. Consider

$$`q_\epsilon=(t-r-\epsilon)(t-s)(dt/y)^2.`

The two differentials whose product occurs here are holomorphic even at the two points at infinity, since in $`1/t` the differential $`dt/y` has a simple zero at each. For sufficiently small nonzero $`\epsilon`, the two fibers over $`r+\epsilon` and $`s` are distinct pairs of ordinary points, and each contributes two simple zeros. At $`\epsilon=0` the first fiber is twice one ramification point of the hyperelliptic map. In a local coordinate $`v` on $`X` there we have $`t-r=v^2`. Absorbing a unit in the spectral coordinate gives the family $`w^2=v^2-\epsilon`. With $`u_1=w-v` and $`u_2=w+v`, this becomes $`u_1u_2=-\epsilon`. Thus the total surface of this local family is smooth even though its middle curve is singular. For small nonzero $`\epsilon` the locus $`|u_1|=|u_2|=\sqrt{|\epsilon|}` is a circle, collapsing to the node as $`\epsilon` tends to zero.

This calculation separates two maps of degree two. The original map from $`X` to the sphere is fixed. Its ramification merely supplies an efficient way of writing colliding zeros on $`X`. The changing double cover is the spectral projection onto $`X`, whose smooth fibers and normalization carry the Jacobians of this chapter.

## A gluing parameter and its two limits

A line on $`C` determines a line $`M` on $`\widetilde C` and an isomorphism $`\gamma:M|_a\to M|_b`, by identifying the two fibers with the original fiber at $`c`. Conversely impose the equality $`s(b)=\gamma(s(a))` on sections of $`M` over the inverse image of a neighborhood. In compatible frames this is equality of constant terms, giving a free rank one module over $`R`. Thus the gluing constructs a line. Its isomorphism class for fixed $`M` remembers the entire $`\gamma`, since automorphisms of $`M` are constants and multiply both fibers by the same scalar.

In degree zero this proves an exact sequence of groups on complex points

$$`1\to\mathbb C^\times\to\operatorname{Pic}^0 C \xrightarrow{\nu^*}\operatorname{Pic}^0\widetilde C \to 1.`

For the trivial line upstairs both fibers have distinguished unit vectors and gluing is multiplication by a nonzero scalar. For general $`M` the set of possible gluings is a torsor for that group. The missing dimension has reappeared as a multiplicative group. A multiplicative group is not proper, so this description leaves a question about limits in the moduli of stable Higgs pairs.

Replace the graph of $`\gamma` in $`M|_a\oplus M|_b` by any line $`U` in that two-dimensional space. Define $`F(M,U)` by

$$`0\to F(M,U)\to\nu_*M \to (M|_a\oplus M|_b)/U\to0,`

where the last vector space is placed at $`c`. It is torsion free of rank one as a subsheaf of $`\nu_*M` equal to it away from $`c`. Its degree on $`C` equals $`\deg M` by subtracting this sequence and the normalization sequence in Euler characteristic. For fixed $`M` these kernels form a flat family over the projective line of choices of $`U`. Indeed the quotient in the family is the tautological quotient line at $`c`, flat over that projective line, and the middle sheaf is constant in the parameter. The exact sequence then gives flatness of the kernel by the Tor sequence.

When both coordinate projections of $`U` are nonzero, the line is the graph of an isomorphism and $`F(M,U)` is invertible. At the coordinate axes one obtains

$$`\begin{aligned} F(M,M|_a)&=\nu_*(M(-b)),\\ F(M,M|_b)&=\nu_*(M(-a)). \end{aligned}`

For instance the first condition requires precisely that the value at $`b` vanish. The completed modules at these limits are each isomorphic to $`B` as an $`R`-module. Multiplication by the branch parameter identifies the series on one branch with series having zero constant term there. Since $`B/\mathfrak m_R B` has dimension two, Nakayama's lemma rules out a single free generator. These limits are points in a moduli space of torsion-free sheaves which a moduli space of line bundles would omit.

## Why these are all the boundary points

*Proposition 28.1.* Every rank one torsion-free sheaf on this one-node integral curve is either invertible or the direct image $`\nu_*N` of a unique line class on $`\widetilde C`. In the latter case $`\deg_C(\nu_*N)=\deg N+1`.

*Proof.* For a sheaf $`F` take $`N=\nu^*F` modulo its torsion. This is a line since the normalization is smooth. The map $`F\to\nu_*N` is injective because its kernel is supported at the node and $`F` is torsion free. Its image generates $`N` on each branch by construction. After completing and choosing frames this gives a submodule $`I\subset B` whose extension to $`B` is $`B`. Thus the projection of $`I` to each branch contains a unit, though a single chosen element need not work for both.

The conductor $`\mathfrak c=\{b'\in B:b'B\subset R\}` consists of pairs with both constant terms zero. This follows by testing the two branch idempotents. As $`BI=B`, one has $`\mathfrak c=\mathfrak c BI\subset I` since $`\mathfrak c B\subset R`. Hence $`I` is determined by its image in $`B/\mathfrak c=\mathbb C^2`. Both projections of that image are nonzero. If the image is a line it is the graph of a nonzero scalar, giving a free module as in the previous construction. If the image has dimension two then $`I=B`, and the global map $`F\to\nu_*N` is an isomorphism. Local freeness and equality can be checked after completion. For a direct image the natural map $`\nu^*\nu_*N\to N` is surjective and is an isomorphism off $`a,b`, so quotienting by torsion recovers $`N`. This proves uniqueness. The degree formula follows by finite pushforward and the normalization sequence.

It follows that the projective lines of presentations do more than add two limit points independently for each $`M`. Both presentations

$$`\begin{aligned} M=N(b),&\qquad U=M|_a,\\ M'=N(a),&\qquad U'=M'|_b \end{aligned}`

map to $`\nu_*N`. Thus the two boundary sections are identified after translating the base line by $`\mathcal O_{\widetilde C}(a-b)`. This describes the closed points and their presentations. An assertion about the scheme structure of a pushout would require more than this set-theoretic argument. The presentation by parabolic modules and its behavior under normalization are developed in §3 of \[A-FHHO\].

## Restoring the determinant condition

Fix a line $`\Delta` on $`X` as determinant and let $`d=\deg\Delta`. The spectral degree needed is $`d+2g-2`. Apply $`\pi_*` to the presentation sequence. The last term becomes a length one quotient at $`x`, independent in length of $`U`. Consequently

$$`\begin{aligned} \det\pi_*F(M,U) &=\det\widetilde\pi_*M\otimes\mathcal O_X(-x)\\ &=\operatorname{Nm}_{\widetilde\pi}(M) \otimes K^{-1}. \end{aligned}`

In the second equality the determinant of the normalized cover algebra is $`K^{-1}(x)`, canceling the correction from the quotient. The condition on $`M` is precisely $`\operatorname{Nm}_{\widetilde\pi}(M)=\Delta K`, independent of the gluing line. In the boundary description through $`N` the condition becomes $`\operatorname{Nm}_{\widetilde\pi}(N)=\Delta K(-x)`, since $`\deg N` is one smaller.

The normalized cover is still ramified, so the loop argument of Lemma 27.2 shows that the kernel of its norm is connected. Its dimension is $`g(\widetilde C)-g=3g-4`. The allowed $`M` form a torsor of this dimension. For each such $`M` one has the multiplicative family of invertible gluings and its two axis limits. The entire family of presentations has dimension $`3g-3` and is a projective line bundle after choosing a normalized universal line upstairs. The translation identifying the two axes preserves the determinant equation because $`a` and $`b` lie over the same point.

By Theorem 26.2 every sheaf here gives a stable Higgs pair, including the limits. Conversely its classification and Proposition 28.1 give all pairs of the prescribed kind on isomorphism classes. The closed-point description alone would not prove a fine moduli statement. For the structure of the singular fixed-determinant fiber and its compactified Prym description see \[A-GO\], especially Theorem 6.1. The loss of one genus, gain of one gluing dimension and recovery of proper parameters can all be seen without resolving the full moduli space.

## The field distinguishes the two strata

The local difference between a free module and $`B` gives an observable difference on the original curve. As a module over $`\mathbb C[[t]]` a free rank one spectral module has basis $`1,w` and multiplication by $`w` given by

$$`A_{\mathrm{free}}= \begin{pmatrix}0&t^2\\1&0\end{pmatrix}.`

For a direct image from the normalization the two branches have eigenvalues $`t,-t` and multiplication is

$$`A_{\mathrm{bdry}}= \begin{pmatrix}t&0\\0&-t\end{pmatrix}.`

These matrices have the same characteristic polynomial and are conjugate over $`\mathbb C((t))`. At $`t=0` the first has rank one and the second rank zero. Thus no change of frame over the power series ring conjugates them. The field at the point $`x` detects whether the spectral sheaf is locally free at $`c`.

The distinction also changes the available upper modifications compatible with the field. In the first case there is one invariant line as a set, with a doubled structure as in Chapter 26. In the second every line is invariant. The fiber of choices has grown to a projective line. This calculation combines the length one modification of Chapter 2 with the boundary module of Proposition 28.1. An argument that assumes a finite set of eigenlines throughout the singular fiber would miss a positive-dimensional family.

## What becomes of the Fourier kernel

For an integral projective curve with planar singularities over $`\mathbb C`, write $`\overline J` for the degree zero compactified Jacobian of rank one torsion-free sheaves and $`J` for its open subset of invertible lines. On the open where at least one factor is invertible, determinant of cohomology gives a Poincaré line after normalization. For example, with the convention $`\mathcal D(F)=\det R\Gamma(C,F)`, one choice of it or its dual has fiber

$$`\frac{\mathcal D(F\otimes G)\otimes\mathcal D(\mathcal O_C)} {\mathcal D(F)\otimes\mathcal D(G)}.`

The fraction denotes tensoring by the dual of the denominator. If both factors fail to be invertible, the ordinary tensor product can acquire torsion. A formula using line-bundle multiplication then loses its justification.

*Theorem 28.2 (Arinkin, imported).* In this integral planar setting the Poincaré family extends to a sheaf $`\overline{\mathcal P}` on $`\overline J\times\overline J`, flat over the parameter with maximal Cohen–Macaulay fibers. With the normalization in \[A-Arinkin\], Theorems A and C, the resulting transform

$$`G\longmapsto Rp_{1*} \left(p_2^*G\otimes^{\mathbf L}\overline{\mathcal P}\right)`

is an autoequivalence of the bounded derived category of quasi-coherent sheaves on $`\overline J`, where $`p_i` denote the projections.

The theorem applies to our nodal curve, which lies locally in a smooth surface. It concerns the entire compactified Jacobian. A determinant fiber is a proper subspace of that Jacobian after a degree shift, and restricting an equivalence kernel to such a subspace need not preserve equivalence. Even in the smooth case Chapter 27 showed that the dual of the determinant fiber requires a quotient. In the singular case one must also control how the kernel behaves on the identified boundary sections.

There is a precise question one can now take to the literature. Given a line $`N` on the normalization with $`\deg N=-1`, the sheaf $`\nu_*N` is a degree zero boundary point. How does the restriction of $`\overline{\mathcal P}` there relate to the usual Poincaré bundle on the Jacobian of $`\widetilde C`? The parabolic presentation separates the two preimages of $`\nu_*N` while keeping their translation explicit. The comparison of transforms in \[A-FHHO\] studies exactly the role of such presentations. This is one reason a single node is a useful test for proposed extensions of a smooth-fiber calculation.

## Problems on the boundary

*Exercise 28.1.* Verify the loss of one genus and the determinant-fiber dimension for $`g=2` numerically. Verify the zero pattern of the hyperelliptic example independently using the canonical linear system.

*Hint.* On the double cover of the sphere use a fiber over a branch value and a fiber over an ordinary value.

*Solution 28.1.* Here $`p_a(C)=5`, $`g(\widetilde C)=4`, and the normalized Prym has dimension two. The gluing parameter gives dimension three. Write $`X` in an affine chart as $`y^2=f_6(t)` with six distinct roots. The forms $`dt/y` and $`t\,dt/y` are regular and independent, hence a basis by genus. Their regularity follows in a square-root coordinate at each branch point and in $`1/t` at infinity. For a finite value $`r`, the form $`(t-r)dt/y` has divisor the fiber above $`r`, since the indicated zeros already have total degree two. Choose one branch value $`r` and one ordinary value $`s`. The product of the two corresponding forms has a double zero above $`r` and two simple zeros above $`s`.

*Exercise 28.2.* In the completed nodal ring calculate $`B\otimes_R B` and exhibit torsion. Compare it with the generic rank one condition on the original integral curve.

*Hint.* Decompose $`B` as $`R/(u)\oplus R/(v)`.

*Solution 28.2.* The diagonal tensor factors give $`R/(u)` and $`R/(v)`, while each cross term gives $`R/(u,v)=\mathbb C`. Thus $`B\otimes_R B\simeq B\oplus\mathbb C^2` as modules. The two extra summands are killed by the nonzerodivisor $`u+v`. They disappear off the node. The tensor product is still generically a line on the integral curve, but here its completed stalk contains a finite-support submodule. This is the defect hidden by a generic computation.

*Exercise 28.3.* Let $`U_\lambda` be spanned in chosen frames by $`(1,\lambda)`. Produce a basis over $`\mathbb C[[t]]` for the completed kernel $`F(M,U_\lambda)` valid also at $`\lambda=0`. Compute the matrix of $`w` and see the change of rank directly.

*Hint.* Use the pair $`(1,\lambda)` and a second section with zero constant terms.

*Solution 28.3.* In the two branch coordinates every pair with second constant coefficient $`\lambda` times the first is uniquely $`f(t)(1,\lambda)+h(t)(0,t)`. For $`w=(t,-t)` the first basis vector goes to $`t(1,\lambda)-2\lambda(0,t)` and the second to $`-t(0,t)`. The matrix is therefore

$$`\begin{pmatrix}t&0\\-2\lambda&-t\end{pmatrix}.`

Its value at zero has rank one for $`\lambda\ne 0` and rank zero at $`\lambda=0`. Its square is $`t^2` times the identity throughout, so the characteristic coefficient is fixed in the entire family.

*Exercise 28.4.* Replace the double zero by a triple zero and write the local equation $`w^2=t^3`. Determine the group of local gluing corrections $`B^\times/R^\times` for its normalization. Which conclusion of the nodal calculation changes?

*Hint.* Use $`t=s^2,w=s^3` and read the coefficient of $`s` in a unit normalized to have constant term one.

*Solution 28.4.* The cusp ring is $`R=\mathbb C[[s^2,s^3]]` with normalization $`B=\mathbb C[[s]]`. Its elements have zero linear term. The map $`f\mapsto f'(0)/f(0)` on units is additive under multiplication by the product rule. It is onto via $`1+cs` and has kernel $`R^\times`. Thus the correction group is the additive group $`\mathbb C`. The quotient $`B/R` still has dimension one, so the genus loss is unchanged, but there are no two branch fibers to identify by an invertible scalar. Equal dimension has concealed a change in the algebraic group.

# 29. A puncture and its monodromy

Remove one point from the curve. A loop that used to be contractible can now carry holonomy, and the local problem changes on both sides of the correspondence. On the spectral side, how much of the change is detected by a residue matrix? On the automorphic side, what remains of spherical symmetry when the bundle remembers a flag? We will answer the first question by an explicit resonance calculation. The next three chapters follow the second question until the two viewpoints meet in the geometry of nearby cycles.

These chapters study local phenomena associated with tame ramification. The unramified global equivalence does not by itself identify the categories with prescribed singularities. In particular an explicit calculation with logarithmic connections and a theorem about central sheaves will play distinct roles.

## What the puncture remembers

Let $`X` be a smooth projective complex curve, $`D` a finite reduced divisor and $`U=X\setminus D`. Work initially in the complex analytic topology. On a disc about $`x\in D` choose a coordinate $`t` vanishing simply at $`x`. The punctured disc retracts onto a circle. A rank $`n` complex local system there is classified by a matrix $`M\in\operatorname{GL}_n(\mathbb C)` up to conjugation. Choose a base point and basis and continue once around the positive generator. Changing the basis conjugates $`M`. Conversely glue the constant system on the universal cover by the action specified by $`M`, with the deck convention chosen to give that continuation. The fiber and its monodromy recover the original system.

Keeping the automorphisms of this classification produces the quotient stack $`[\operatorname{GL}_n/\operatorname{GL}_n]` for conjugation. For a matrix $`M` its stabilizer is the centralizer of $`M`. A scalar matrix in dimension two has centralizer of dimension four. A diagonal matrix with two distinct eigenvalues has diagonal centralizer of dimension two. The nontrivial Jordan block with repeated eigenvalue has a two-dimensional centralizer consisting of invertible upper triangular matrices with equal diagonal entries, as follows by solving the commutation equations. Eigenvalues alone see no difference between the first and third cases at the same scalar.

*Definition 29.1.* A logarithmic extension of a flat vector bundle on $`U` consists of a bundle $`E` on $`X` extending it and a connection

$$`\nabla:E\longrightarrow E\otimes\Omega_X^1(D)`

restricting to the original connection. Locally in a holomorphic frame it has the form $`d+A(t)\,dt/t` with $`A(t)` holomorphic. The residue is the endomorphism of $`E|_x` represented by $`A(0)`. A meromorphic connection on a curve is regular singular at $`x` if it admits a logarithmic lattice there. We use this criterion and the framework of \[C-RH, Chapter II\].

A lattice here means a locally free module over the ring of regular germs, spanning the meromorphic bundle, on which $`t\partial_t` acts by the connection without creating poles. The definition allows a change of lattice inside the meromorphic bundle. A connection already written on an arbitrary extension might have a pole of order larger than one even when such a lattice exists.

For a change of frame $`e'=eP(t)`, where columns of coefficients are used, the matrix changes to

$$`A'(t)=P^{-1}A(t)P+P^{-1}tP'(t).`

If $`P` is holomorphic invertible at zero then the derivative term vanishes there. A coordinate change $`u=tv(t)` with $`v` a holomorphic unit adds only the regular form $`dv/v` to $`dt/t`. Thus the residue is intrinsic to the chosen extension. A meromorphic change of frame can alter it.

## Exponentiating in a constant frame

*Proposition 29.2.* For a constant matrix $`A` in a logarithmic frame the monodromy of $`d+A\,dt/t` is conjugate to $`\exp(-2\pi i A)`. Every invertible complex matrix occurs as the monodromy of such a connection.

*Proof.* Choose a branch of the logarithm on a slit disc. A fundamental matrix of horizontal sections is

$$`Y(t)=\exp(-A\log t).`

Differentiation is ordinary term-by-term differentiation of a matrix exponential with commuting arguments. It gives $`dY=-A Y\,dt/t`. Analytic continuation adds $`2\pi i` to $`\log t` and multiplies the fundamental matrix on the right by the claimed exponential.

For the converse choose a Jordan decomposition into blocks $`\lambda(I+N)` with $`N` nilpotent and $`\lambda\ne0`. On each block take a complex number $`a` with $`\exp(-2\pi i a)=\lambda`. If $`N^h=0`, set

$$`A=aI-\frac{1}{2\pi i} \sum_{j=1}^{h-1}\frac{(-1)^{j+1}}{j}N^j .`

The formal identity $`\exp(\log(1+z))=1+z` holds modulo $`z^h`, so the exponential has the desired value on this block. Take the direct sum and conjugate back.

The possible $`a` differ by integers. In rank one, replacing $`e` by $`t^k e` adds $`k` to the residue. For a constant diagonal matrix one can shift eigenvalues independently along the chosen eigenspaces. More generally the above logarithm construction can take the same lift for every block in a given generalized eigenspace. Choosing the representative with $`0\le\operatorname{Re}(a)<1` removes the integer ambiguity for each eigenvalue. The choice of such a range is important when asking for a distinguished extension.

## A resonance invisible to the residue

Suppose we try to remove the higher terms of $`A(t)=A_0+\sum_{r>0}A_rt^r` by a frame $`P(t)=I+\sum_{r>0}P_rt^r`. Requiring the transformed matrix to equal $`A_0` gives

$$`tP'=P A_0-A(t)P .`

Comparison of coefficients gives, with $`P_0=I`,

$$`(rI+\operatorname{ad}A_0)(P_r) =-\sum_{j=1}^r A_jP_{r-j},`

where $`\operatorname{ad}A_0(B)=A_0B-BA_0` and $`I` on the left denotes the identity operator. For diagonal $`A_0` of entries $`a_i`, the multiplier at position $`(i,j)` is $`r+a_i-a_j`. A positive integral difference $`a_j-a_i=r` can obstruct the equation. Without such differences the recursion gives a unique formal solution tangent to the identity. Formal power series alone would not justify an analytic gauge transformation.

Here one can prove convergence directly. Choose a submultiplicative matrix norm with $`\|I\|=1` and its induced operator norm. For $`r>2\|\operatorname{ad}A_0\|` the inverse on the left has norm at most $`2/r` by the geometric series. If all these operators are invertible, increasing the constant to include the finitely many smaller $`r` gives a bound $`C/r` for every $`r\ge1`. Choose $`R>0` smaller than the convergence radius of $`A` and $`B>0` so that $`\|A_j\|\le B R^{-j}`. For $`0<\delta<R` put $`p_r=\|P_r\|\delta^r`. Then

$$`p_r\le\frac{CB}{r} \sum_{j=1}^r(\delta/R)^j p_{r-j}.`

Choose $`\delta` so small that $`CB\delta/(R-\delta)\le1`. Induction gives $`p_r\le1` because $`p_0=1`. Hence $`P` converges for $`|t|<\delta` and is invertible near zero. The absence of resonance is sufficient. Its presence makes the right side of the recursion decisive.

*Example 29.3.* Take

$$`A(t)= \begin{pmatrix}0&ct\\0&1\end{pmatrix}`

for a complex number $`c`. Every member has the same diagonal residue with exponential the identity. The horizontal equations for a column $`(u,v)` are $`dv+v\,dt/t=0` and $`du+c v\,dt=0`. Their solutions are

$$`v=b/t,\qquad u=a-cb\log t.`

Continuation sends $`(a,b)` to $`(a-2\pi i c b,b)`. Thus the monodromy is a nontrivial unipotent matrix for $`c\ne0`. This directly disproves the rule that one may exponentiate an arbitrary residue to recover the whole monodromy conjugacy class.

Changing the second frame vector to $`t^{-1}e_2` transforms the logarithmic matrix to the constant nilpotent matrix with upper entry $`c` and diagonal zero. This gauge changes the lattice. Its new exponential gives exactly the continuation already found. The old residue recorded two distinct numbers differing by an integer. The new residue records the extension joining the two monodromy eigenlines.

## A global obstruction from the determinant

*Proposition 29.4.* For a logarithmic connection on a rank $`n` bundle over a smooth projective complex curve,

$$`\deg E+\sum_{x\in D}\operatorname{tr} (\operatorname{Res}_x\nabla)=0 .`

*Proof.* The connection on the determinant has local form with coefficient the trace of the matrix, by applying the Leibniz rule to a wedge of basis vectors. Let $`s` be a nonzero meromorphic section of the determinant line and write $`\nabla s=s\otimes\theta`. The coefficient $`\theta` is a global meromorphic differential. If $`s=f e` in a regular frame and the connection form is $`\alpha`, then $`\theta=df/f+\alpha`. Its residue at a point is the order of $`f` plus the residue of $`\alpha`. Summing and using the residue theorem gives zero on the left for $`\theta`. The sum of the orders of $`s` is $`\deg\det E=\deg E`, proving the identity.

For a rank-one local system the same obstruction modulo integers can be seen from loops. A presentation of the punctured surface group has relation

$$`\prod_{i=1}^g [a_i,b_i]\prod_{j=1}^{|D|} c_j=1`

with loops $`c_j` about the punctures and suitable choices of connecting paths. A character kills the commutators, so the product of its peripheral values is one. At one puncture a rank-one system has trivial local monodromy. For higher rank applying determinant gives only a restriction on the determinant of the local monodromy, leaving room for nontrivial matrices.

The two versions contain different amounts of information. The monodromy relation only sees residues modulo integers. Prescribing the bundle degree fixes the actual sum of the traces. A local lattice change adding one to a residue must therefore be accompanied by a decrease of one in degree. The next chapter realizes that compensation geometrically.

## Exercises

*Exercise 29.1.* In a logarithmic rank-one system let the residue be $`a`. Pull back by $`t=u^m` for a positive integer $`m`. Find the new residue and monodromy. When can such a cover make the local monodromy trivial?

*Hint.* Pull back the logarithmic differential before choosing a new extension.

*Exercise 29.2.* Replace $`ct` in Example 29.3 by $`ct^k` with $`k\ge2`. Determine the monodromy and find an explicit holomorphic change of frame eliminating the off-diagonal term.

*Hint.* Use $`P=I+f(t)E_{12}` and compute $`tf'-f`.

*Exercise 29.3.* Let $`J` be a single unipotent Jordan block of size $`h`. Show that the logarithm with scalar lift zero has nilpotency index exactly $`h`. Determine the dimension of horizontal single-valued solutions on the punctured disc.

*Hint.* Factor the logarithm as the nilpotent part times an invertible polynomial in that part.

*Exercise 29.4.* On $`\mathbb P^1` prescribe residues $`a,b,c` for a line bundle at $`0,1,\infty` and require degree $`d`. Prove that the numerical identity of Proposition 29.4 is sufficient as well as necessary.

*Hint.* Use the frame $`1` for the meromorphic realization of $`\mathcal O(d\infty)` on the affine line, then change to a regular frame near infinity.

*Exercise 29.5.* For $`\nabla=d+dt/t^2` in rank one, prove that local monodromy is trivial but no meromorphic change of frame gives a logarithmic lattice.

*Hint.* Compare the polar parts of the logarithmic derivative of a meromorphic function and of $`1/t^2`.

## Solutions

*Solution 29.1.* Since $`dt/t=m\,du/u`, the new residue is $`ma`. A positive circuit in the cover maps to $`m` circuits below, giving $`\exp(-2\pi i ma)`. This is one precisely when $`ma\in\mathbb Z`. A suitable $`m` exists exactly when $`a` is rational, viewed inside $`\mathbb C`. After such a cover one may shift the integral residue to zero by changing the lattice.

*Solution 29.2.* The second component still equals $`b/t`. The first satisfies $`du=-cb\,t^{k-2}dt`, with primitive $`-cb\,t^{k-1}/(k-1)`. There is no logarithm, hence the monodromy is trivial. Under the stated frame change the new upper entry is $`ct^k+tf'-f`. Taking $`f=-ct^k/(k-1)` eliminates it. This formula fails at $`k=1`, precisely the resonant coefficient.

*Solution 29.3.* Write $`J=I+N`. The logarithm is $`N` times a polynomial with constant coefficient $`1`, hence an invertible matrix commuting with $`N`. Its $`j`th power has the same kernel as $`N^j`, proving the index claim even for $`h=1`. Multiplication by the nonzero scalar $`-1/(2\pi i)` does not change this result. Single-valued horizontal solutions correspond to fixed vectors of $`J`, namely $`\ker N`, which has dimension one.

*Solution 29.4.* Use the connection form $`a\,dt/t+b\,dt/(t-1)` in the frame $`1`. At infinity put $`u=1/t`. In the old meromorphic frame the residue is $`-a-b`. The regular frame of $`\mathcal O(d\infty)` there is $`u^{-d}` times the old one, adding $`-d` to the residue. The result $`-a-b-d` is $`c` under the assumed equation. No other poles occur. On a curve the logarithmic line connection is flat on its regular locus.

*Solution 29.5.* The horizontal section $`\exp(1/t)` is nonzero and single-valued. Any new meromorphic frame in rank one is obtained by a nonzero meromorphic factor $`f=t^m v` with $`v` a holomorphic unit. Its contribution $`df/f=m\,dt/t+dv/v` has at most a simple pole, so the double pole persists. Knowledge of monodromy alone therefore cannot classify all meromorphic connections. The regular singular hypothesis singled out the range where a logarithmic lattice is available.

*Figure 29. An integer shift of residue.*

For a line with connection $`d+\lambda\,dt/t`, replacing the frame by $`t^m` times that frame changes the residue to $`\lambda+m`. The dots show the residues of four different logarithmic lattices in a common meromorphic line. Their images under $`\lambda\mapsto e^{-2\pi i\lambda}` agree. This elementary computation explains why monodromy alone cannot select the extension through a puncture.

# 30. A line in the fiber

A residue matrix with two distinct eigenvalues has two eigenlines. A nonzero nilpotent matrix in dimension two has just one. What happens to a family of choices of eigenline when the matrix becomes zero? The answer is a projective line of choices, and its geometry is seen on the automorphic side by remembering just a line in the fiber of a bundle. We now examine how this extra datum behaves under a change of lattice.

## Three levels of structure

Fix a smooth projective complex curve $`X`, a marked point $`x` and a rank-two bundle $`E`. A quasi-parabolic structure at $`x` is a line $`\ell\subset E|_x`. We call the pair a flagged bundle. For higher rank one can choose a filtration of the fiber, or for a reductive group $`G` a reduction of the fiber torsor to a parabolic subgroup $`P`. For a full flag the subgroup is a Borel. We reserve parabolic weights for the additional real numbers used to impose stability.

Let $`\operatorname{Bun}_{G,P,x}` be the stack of $`G`-bundles equipped with such a reduction. The forgetful map to $`\operatorname{Bun}_G` is representable, smooth and proper of relative dimension $`\dim G/P`. Indeed on a test family its pullback is the bundle associated to the fiber torsor via $`G/P`. After a local trivialization this is a product with the smooth projective homogeneous variety $`G/P`. Smoothness and properness descend. For flagged rank-two bundles the fiber over a specified bundle is $`\mathbb P(E|_x)`. If $`E` is allowed to vary up to isomorphism, its automorphisms also act on the flag.

A logarithmic connection on $`E` is compatible with the flag if its residue preserves $`\ell`. In a frame with first vector spanning that line the residue is upper triangular. One may further require given scalars on the line and the quotient. These are ordered data. For fixed distinct eigenvalues the two possible choices of eigenline exchange their order.

*Example 30.1.* For the trivial bundle on $`\mathbb P^1`, a tuple of flags at $`m` fixed distinct points is an ordered tuple in $`(\mathbb P^1)^m` modulo the diagonal action of $`\operatorname{GL}_2`. Global automorphisms are constant because every global function on the projective line is constant. The scalar subgroup fixes all flags. For three pairwise distinct lines the projective transformation carrying them to $`\infty,0,1` is unique. Indeed sending the first two to the coordinate lines leaves only diagonal rescaling, determined by the third. A fourth distinct line then gives a genuine parameter $`z\in\mathbb C\setminus\{0,1\}`. If two lines coincide, the normalization might fail. This is a concrete reason to keep the entire quotient stack before making any stability restriction.

## Changing the lattice twice

Given a flagged bundle define a negative elementary transform at $`x` by the kernel

$$`E^-=\ker\big(E\longrightarrow (E|_x)/\ell\big),`

where the target is a skyscraper at $`x`. Let $`\ell^-` be the kernel of the induced fiber map $`E^-|_x\to E|_x`. A frequent error is to treat this fiber map as injective because the sheaf map is injective. Tensoring the short exact sequence with the residue field need not be left exact.

In a local frame $`e_1,e_2` adapted to $`\ell`, the new lattice has basis $`f_1=e_1`, $`f_2=te_2`. The vector $`f_2` is nonzero modulo $`tE^-` and maps to zero in $`E|_x`. Thus $`\ell^-` is generated by the class of $`f_2`. The image of the fiber map is $`\ell`, and the determinant of $`E^-` is $`(\det E)(-x)`. Repeating the construction now retains the second new direction and multiplies the first by $`t`, giving the lattice spanned by $`te_1,te_2`.

*Proposition 30.2.* Write $`R(E,\ell)=(E^-,\ell^-)`. Then $`R^2` is tensor product by $`\mathcal O(-x)` with the induced flag, and $`R` is invertible with inverse $`R` followed by tensor product by $`\mathcal O(x)`.

*Proof.* The second kernel computation gives $`tE` locally and leaves the bundle unchanged elsewhere, so globally it gives $`E(-x)`. Its new flag is the kernel of the fiber map into $`E^-`, generated by the class of $`te_1`. This is the original line tensored with $`\mathcal O(-x)|_x`. All operations are intrinsic kernels, so the local calculation glues. Tensor product by a line bundle commutes with these kernels, proving the inverse formula.

In the projective bundle the common twist disappears. There the same operation is an involution. On vector bundles the degree changes by minus one at each step. Conflating these settings would mistakenly predict an involution on the stack of all vector bundles.

## What happens to a connection?

Write the local connection in the adapted frame as $`d+A(t)\,dt/t` with

$$`A(t)=\begin{pmatrix}a(t)&b(t)\\c(t)&d(t)\end{pmatrix}.`

Use the frame matrix $`P=\operatorname{diag}(1,t)` from the first transform. The transformation law in Chapter 29 gives

$$`A^-(t)= \begin{pmatrix} a(t)&t b(t)\\ t^{-1} c(t)&d(t)+1 \end{pmatrix}.`

Thus the transformed connection is logarithmic exactly when $`c(0)=0`, precisely compatibility of the original residue with the chosen flag. Its new residue then preserves $`\ell^-` and acts on it by $`d(0)+1`. On the quotient it acts by $`a(0)`. If the ordered scalar pair was $`(\alpha,\beta)`, the new pair is

$$`(\beta+1,\alpha).`

This agrees with the elementary transform for logarithmic connections in \[B-LR, pp. 6–8\]. Its trace has increased by one while the degree has decreased by one. The punctured flat bundle is unchanged, so the local monodromy conjugacy class remains the same.

An off-diagonal term deserves attention. Although $`c(0)` vanishes, the derivative $`c'(0)` can be nonzero and appears in the transformed residue. For instance take $`a=1`, $`d=0`, $`b=0`, $`c(t)=t`. The new residue has both eigenvalues equal to one and a nonzero lower entry. The old residue was diagonal. This is the resonance of Chapter 29 in a frame adapted to the other line. A lattice change can turn information carried by the first derivative of the connection into a visible nilpotent part of a residue.

## Stability is another choice

For a finite set $`D` of marked points give the chosen line $`\ell_x` at each point a weight $`\theta_x` with $`0<\theta_x<1`, giving the quotient weight zero. For this convention the parabolic degree of the rank-two object and of a line subbundle $`L\subset E` are

$$`\begin{aligned} \operatorname{pardeg} E &=\deg E+\sum_{x\in D}\theta_x,\\ \operatorname{pardeg} L &=\deg L+\sum_{x:\,L|_x=\ell_x}\theta_x . \end{aligned}`

The subbundle is required to have locally free quotient. Stability means $`2\operatorname{pardeg} L<\operatorname{pardeg} E` for every such $`L`. Semistability uses a weak inequality. This condition is independent of any connection, and it is a separate choice from remembering a flag on the full stack.

*Proposition 30.3.* Under $`R` at one point $`x`, replace $`\theta_x` by $`1-\theta_x` and keep the other weights fixed. The operation preserves the stability and semistability inequalities.

*Proof.* A saturated line subbundle is uniquely determined by its generic line in the rational vector space of $`E`. Indeed its stalk at each point is the intersection of that generic line with the bundle lattice. Any strictly smaller lattice on the same line would introduce torsion in the quotient. Conversely those intersections give a subbundle, since over a discrete valuation ring the quotient by the intersection is torsion free. Use the same generic line in $`E^-` to define $`L^-`. This identifies all tests on either side.

Put $`\theta=\theta_x`. If $`L|_x=\ell`, a primitive local generator can be written $`u e_1+t v e_2` with $`u` a unit. It stays primitive in $`E^-` and its fiber is distinct from $`\ell^-` because its first coefficient is still a unit. The degree is unchanged and the weight contribution drops by $`\theta`. If $`L|_x\ne\ell`, a generator $`u e_1+v e_2` has $`v` a unit. We have to multiply by $`t` to place it in $`E^-`. The resulting generator has coefficients $`(tu,v)` in the new frame, so the line now coincides with $`\ell^-`. Its degree drops by one and its weight contribution increases by $`1-\theta`. Again the net change of parabolic degree is $`-\theta`.

The bundle parabolic degree changes by $`-1+(1-\theta)-\theta=-2\theta`. The difference $`\operatorname{pardeg} E-2\operatorname{pardeg} L` is therefore unchanged for every corresponding pair of sublines.

*Worked example.* Return to the trivial bundle on $`\mathbb P^1` with four marked points and four pairwise distinct flags. Give all four weight $`\theta`. The bundle has parabolic slope $`2\theta`. A degree-zero line subbundle is constant and agrees with at most one flag. Its parabolic degree is at most $`\theta`. Every other line subbundle has degree at most $`-1`, so has parabolic degree at most $`-1+4\theta`. For $`\theta<1/2` these inequalities prove stability. For $`\theta=1/2` equality is possible only if a degree $`-1` subbundle hits every flag.

A degree $`-1` subbundle of $`\mathcal O^{\oplus2}` is given by two sections of $`\mathcal O(1)` without a common zero. They form a basis and define a projective isomorphism from the base to the projective line of fiber directions. Conversely such an isomorphism pulls the tautological line back to a degree $`-1` subbundle. Thus equality at the wall occurs exactly if the ordered marked points and the ordered flags are projectively equivalent. In the normalization of Example 30.1 this is equality of their fourth coordinates. For such a configuration $`\theta>1/2` makes that subbundle destabilizing. The geometry of the flags really affects stability.

## Cotangent vectors and a residue constraint

The stack of flagged bundles has an especially useful cotangent description. For one point let $`\mathcal P` be the subsheaf of endomorphisms of $`E` whose fiber preserves $`\ell` at $`x`. In the adapted basis its local sections are matrices

$$`\begin{pmatrix}a&b\\tc&d\end{pmatrix}`

with regular entries $`a,b,c,d`. Infinitesimal automorphisms are global sections of $`\mathcal P`. First-order deformations up to isomorphism are $`H^1(X,\mathcal P)`. To see this, choose local frames lifting the original ones over the dual numbers, with a frame adapted to the lifted line near $`x`. Infinitesimal transition changes satisfy the Čech cocycle condition and are taken modulo changes of those frames. Adaptation at $`x` imposes precisely the indicated endomorphism condition. One may use an affine cover with only one member containing $`x`.

By Serre duality, ordinary covectors dual to these first-order deformation classes form $`H^0(X,\mathcal P^\vee\otimes\Omega_X^1)`. Under the trace pairing the local dual lattice to $`\mathcal P` is

$$`\begin{pmatrix} O&t^{-1}O\\ O&O \end{pmatrix}.`

Indeed the lower entry of one factor pairs with the upper entry of the other. Thus a cotangent vector is a Higgs field allowed a simple pole whose residue kills the flag line and maps the whole fiber into it. In the adapted frame only the upper off-diagonal residue may be nonzero. This is the strongly parabolic condition. A logarithmic connection preserving the same flag could have arbitrary diagonal residues, and transforms with a derivative term. A Higgs field transforms by conjugation alone.

For a fixed two-dimensional fiber $`V` the possible pairs of a line and such a residue form

$$`\{(\ell,A):\operatorname{im}A\subset\ell\subset\ker A\}.`

Exercise 8.4 identified this space with the cotangent bundle of $`\mathbb P(V)`. Forgetting the line gives the nilpotent cone in $`\mathfrak{sl}(V)`, with a whole projective line above zero. Thus the local geometry of a marked cotangent problem repeats the resolution previously obtained by forgetting an intermediate lattice. The interpretations differ but the same incidence calculation governs both.

## Exercises

*Exercise 30.1.* For rank $`n` and a full flag $`0=F_0\subset F_1\subset\cdots\subset F_n=E|_x`, define the kernel transform retaining $`F_{n-1}`. Give a natural new flag and compute its $`n`th iterate.

*Hint.* Use the inverse images of the shorter flag under the fiber map.

*Exercise 30.2.* In the logarithmic rank-two calculation take a residue with two distinct eigenvalues. How many directions allow the transform to remain logarithmic? Repeat for a scalar residue and a single nontrivial Jordan block.

*Hint.* A direction is admissible precisely when its line is invariant.

*Exercise 30.3.* In the four-point example with pairwise distinct flags which are not projectively equivalent to the marked points, prove stability for all $`0<\theta<1`.

*Hint.* Improve the bound for sublines of degree $`-1` and treat lower degrees separately.

*Exercise 30.4.* Show that the trace pairing description for a full flag in rank $`n` requires the residue of the cotangent Higgs field to send $`F_i` into $`F_{i-1}`. Deduce a bound for the nilpotency index.

*Hint.* Decide which matrix units may have a pole in the dual lattice.

## Solutions

*Solution 30.1.* The fiber map $`E^-|_x\to F_{n-1}` has a one-dimensional kernel. Its inverse images of $`F_0,\dots,F_{n-1}` give the new flag in increasing dimensions $`1,\dots,n`. In an adapted ordered basis the new ordered frame is $`te_n,e_1,\dots,e_{n-1}`. Repeating this cyclic operation $`n` times multiplies every vector by $`t` and restores the order. The resulting flagged bundle is the original one tensored with $`\mathcal O(-x)`, since the construction leaves the other stalks unchanged.

*Solution 30.2.* Two distinct eigenvalues give exactly two eigenlines, since a mixed linear combination of eigenvectors cannot be a third eigenvector. A scalar residue preserves every line and a nontrivial Jordan block has just the one eigenline given by the kernel of its nilpotent part. These alternatives measure admissibility of this particular one-step transform, independent of any other polar terms.

*Solution 30.3.* Constant sublines still have parabolic degree at most $`\theta`. A subline of degree $`-1` agrees with at most three flags by the projective equivalence test, so its parabolic degree is bounded by $`-1+3\theta<2\theta`. For degree at most $`-2` the bound is $`-2+4\theta<2\theta`. A positive-degree line cannot map nontrivially to the trivial bundle, as both coordinate maps would be sections of a negative-degree line bundle. Thus all sublines satisfy the strict inequality.

*Solution 30.4.* In a frame with $`F_i` spanned by the first $`i` vectors, preserving the flag requires lower triangular entries strictly below the diagonal to vanish modulo $`t`. The trace dual therefore allows a simple pole only at entries strictly above the diagonal. Such a residue takes the $`i`th vector into the span of its predecessors. This is exactly the stated lowering condition. Iterating sends $`F_n` to $`F_0` in $`n` steps, so the nilpotency index is at most $`n`. A residue with ones on the first superdiagonal attains the bound.

# 31. The affine flag and an order of operations

At an unmarked point two spherical operators commute, although the intermediate bundle of a chain may be hard to describe. Mark a point with a flag and replace the group of allowed changes of frame by the subgroup respecting the flag. One can now exhibit an endpoint reachable in two steps in one order and unreachable in the other. We will calculate this failure, show how it changes the coefficient category, and find an explicit element commuting with both elementary operations.

## Reduction modulo the parameter

Let $`O=k[[t]]`, $`K=k((t))`, and let $`G` be split connected reductive with chosen Borel $`B` over $`k`. Use $`k=\mathbb C` for complex sheaves and $`k=\mathbb F_q` for counts. Set

$$`I=\{g\in G(O):g\bmod t\in B(k)\}.`

This subgroup is the Iwahori for the chosen Borel. Its group functor has the same description after replacing $`k` by an algebra. The affine flag variety and its projection are

$$`\pi:\operatorname{Fl}_G=LG/I\longrightarrow LG/L^+G =\operatorname{Gr}_G,`

where the quotients are understood as sheaves. The fiber is $`G/B`, since reduction onto $`G` is split by constant loops and its kernel lies in $`I`. An affine flag remembers a bundle on the disc, a trivialization on the punctured disc and a reduction of its fiber at the origin. Compare \[B-G, §1.1.3\].

In rank two for the upper triangular Borel, take $`L_0=Oe_1+Oe_2` and $`M_0=Oe_1+Ote_2`. An affine flag can be written as a pair $`(L,M)` of lattices with

$$`tL\subset M\subset L,\qquad \dim_k M/tL=\dim_k L/M=1.`

The chosen line in $`L/tL` is $`M/tL`. The pair repeats as a chain by multiplying both lattices by powers of $`t`. An adapted basis of $`L` carries $`(L_0,M_0)` to $`(L,M)`, and the stabilizer of $`(L_0,M_0)` is exactly $`I`. This proves the description on field-valued points. The flag is part of the target local object. Allowing the same choice on the source is what leads to $`I`-orbits on $`\operatorname{Fl}_G`.

For a fixed $`L`, the possible $`M` form a projective line. For a fixed $`M`, the possible $`L` also form a projective line, since $`L/M` is a line in $`t^{-1}M/M`. It is important here to retain the lattices themselves. Passing prematurely to homothety classes can suppress a central translation, as in Chapter 30.

## The two panels of a flag

Fix a determinant component in rank two and use a residue field of size $`q`. A step of type $`s` changes $`M` to another choice while keeping $`L` fixed. A step of type $`r` changes $`L` to another choice while keeping $`M` fixed. The set of all choices with one lattice fixed, including the original flag, is called a panel. Write $`S,R` for the operators on functions summing over the $`q` other flags in the respective panel. As in Chapter 12, the leftmost factor in a product specifies the first step when evaluating at a given flag.

*Proposition 31.1.* The two operators satisfy

$$`S^2=(q-1)S+q\,1,\qquad R^2=(q-1)R+q\,1 ,`

and $`SR\ne RS`.

*Proof.* Inside a panel there are $`q` two-step paths back to the starting flag. To reach a specified different flag, the intermediate choice must avoid the start and the end, leaving $`q-1` choices. This proves both relations. For the order question start at $`(L_0,M_0)`. Choose

$$`\begin{aligned} M_1&=Ote_1+Oe_2,\\ L_1&=Ote_1+Ot^{-1}e_2 . \end{aligned}`

The chain through $`(L_0,M_1)` to $`(L_1,M_1)` is valid, with $`s` followed by $`r`. An $`r`-step first would have to reach $`(L_1,M_0)` since the second step keeps $`L` fixed. But $`e_1` lies in $`M_0` and does not lie in $`L_1`. Thus the reversed path is impossible. Evaluating on the indicator of the endpoint gives one versus zero.

The eigenvalues in the quadratic relation are $`q` and $`-1`. The first occurs on functions constant along the panel. On functions summing to zero in a panel, the sum over all other positions is minus the current value. Over a coefficient field of characteristic zero the operator

$$`e_s=\frac{1+S}{q+1}`

projects onto functions independent of $`M`. This averaging operation is the simplest bridge from flags back to lattices.

Neither $`S` nor $`R` commutes with the other, yet a short combination does.

*Proposition 31.2.* In the algebra generated by $`S,R` the element

$$`C=SR+RS-(q-1)(S+R)`

is central.

*Proof.* Subtracting $`CS` from $`SC` cancels the two appearances of $`SRS` and the pure square terms. The remainder is

$$`S^2R-RS^2-(q-1)(SR-RS),`

which vanishes upon substituting the quadratic relation. Interchanging $`S` and $`R` fixes $`C`, so the second commutator vanishes as well. The Leibniz rule for commutators now proves the assertion for any word and hence for linear combinations.

The qualification on the algebra matters. There may also be elements moving between components or stabilizing an alcove in the extended affine Weyl group. Commuting with two generators of a subalgebra is a statement about that subalgebra. The general central construction in the next chapter uses geometry in place of a presentation.

## The affine Weyl group and the labels of cells

For this paragraph take an algebraically closed field and the split group with a chosen maximal torus $`T\subset B`. Let $`W` be its finite Weyl group. The Iwahori–Weyl group in the split case has the form

$$`\widetilde W=X_*(T)\rtimes W.`

The subgroup $`W_{\mathrm{aff}}=\mathbb Z\Phi^\vee\rtimes W` is the affine Weyl group. On the real vector space of cocharacters, remove all the hyperplanes where a root takes an integral value. The components are alcoves, with the central directions unrestricted. The base alcove corresponding to $`I` determines simple affine reflections across its walls. Their group is $`W_{\mathrm{aff}}`. Its length function counts the least number of these reflections in an expression. Extend the length to $`\widetilde W` by giving the base alcove stabilizer length zero.

We use the affine Bruhat decomposition and Schubert geometry of \[B-PR, §§8–9\] in this split situation. The $`I`-orbits on the affine flag are indexed by $`\widetilde W`, with cell $`IwI/I` an affine space of dimension $`\ell(w)`. A representative in the loop normalizer is understood. The closure order is Bruhat order. In one fixed length-zero coset this is the subword order on reduced expressions in the affine reflections. The notation for translations can use either $`t^\lambda` or $`t^{-\lambda}` if the action on the apartment is specified accordingly. The invariant data here are the double cosets and their dimensions.

In semisimple rank one the affine reflections act on a line as reflections in consecutive walls. In a rescaled coordinate take the walls at $`0,1`. The maps $`u\mapsto-u` and $`u\mapsto 2-u` multiply to translations by $`-2` or $`2` according to their order. Their product has infinite order. Every reduced word is alternating, and the two words of a fixed positive length give distinct elements. This explains why the failure of commutativity in Proposition 31.1 is already present in dimension one of the apartment, without any higher-rank combinatorics.

The projection to the spherical problem erases part of this indexing. Right quotient by the finite Weyl group forgets the flag on the target. Allowing the full positive loop group on the source as well gives the double quotient $`W\backslash\widetilde W/W`. Every class has a representative which is translation by a dominant coweight. Indeed kill the finite factor on the right and use the remaining conjugation action of $`W` on translations. This recovers the dominant labels of Chapter 9. The two forgetful operations are distinct, just as $`I`-equivariance and $`L^+G`-equivariance are distinct.

## Convolution does not preserve perversity

Use complex coefficients and the complex topology again. The affine Hecke category in this chapter is the bounded $`I`-equivariant constructible derived category of the affine flag with support in finite unions of Schubert varieties. The convolution diagram uses $`LG\times^I\operatorname{Fl}_G` and the same descent formula as Chapter 10. On the flag variety even the product of a simple perverse sheaf with itself can fail to be perverse.

*Proposition 31.3.* Let $`Y_s` be the panel $`\mathbb P^1` through the base flag obtained by varying $`M` at fixed $`L_0`. Let $`A_s` be $`\mathbb C_{Y_s}[1]` extended by zero. Then

$$`A_s\star A_s\simeq A_s[1]\oplus A_s[-1] .`

*Proof.* In the closed panel both steps allow equality. The two-step space parametrizes the intermediate line and the final line in the same fixed two-dimensional fiber. It is $`\mathbb P^1\times\mathbb P^1`. The coefficient is constant shifted by two and the endpoint map is projection onto the second factor. The derived pushforward is hence

$$`R\Gamma(\mathbb P^1,\mathbb C) \otimes\mathbb C_{\mathbb P^1}[2].`

The two classes of degrees zero and two give $`\mathbb C_{\mathbb P^1}[2]\oplus\mathbb C_{\mathbb P^1}`, as asserted. Equivariantly the same splitting follows from the unit and the relative hyperplane class of the projective bundle, since the tautological line is linearized by the acting group in this rank-two model.

The source has dimension two, and the fiber over the entire one-dimensional target has dimension one. The semismall inequality would require $`2\le1`. The two shifts are therefore consistent with the geometry. By contrast the two-step spherical example of Chapter 10 had a one-dimensional fiber only over a point of a surface. Remembering the flag along which the operators act changes the dimension calculation.

The notation $`A_s` refers to the closed panel and its intersection complex. The function $`S` of Proposition 31.1 was supported on the open relation that the two flags differ. In a finite field model the unshifted constant sheaf of the closed panel gives the function $`1+S`. Indeed its square is $`(q+1)(1+S)` by the quadratic relation. The projective line contributes the two Frobenius traces $`1` and $`q` before shifts or twists. This is exactly the cohomology responsible for the failure of perversity. Disregarding the distinction between the open cell and its closure would obscure the comparison.

## A spherical operator compressed from flags

There is a direct way to see a spherical neighbour sum in this model. Let $`f(L,M)=h(L)` be independent of the flag. For a fixed $`L`, average $`Rf` over all $`M` below $`L`. The result is

$$`(e_s R e_s f)(L,M) =\frac{1}{q+1}\sum_{L'} h(L'),`

where the sum runs over lattices of relative position $`(1,-1)` with respect to $`L`. To check it, an intermediate $`M_*` below $`L` has colength one. A distinct enlargement $`L'` of $`M_*` of length one satisfies $`L\cap L'=M_*`, since the intersection contains $`M_*` and cannot be $`L` by equality of degrees. The quotients on the two sides both have length one. By elementary divisors this means position $`(1,-1)`. Conversely in that position the intersection is such an $`M_*` and is unique. Each $`L'` is counted once. In particular there are $`q(q+1)` such lattices, the product of $`q+1` intermediate choices and $`q` nontrivial enlargements.

Compression by $`e_s` has lost the initial and final flag directions. It can turn an operator into a spherical one without making the original operator central. Proposition 31.1 is explicit evidence of this distinction. The challenge now is the other direction. Starting with a spherical sheaf, can one put it on the flag variety so that it commutes with every Iwahori operator while retaining its projection to the Grassmannian?

## Exercises

*Exercise 31.1.* Compute $`S^{-1}` in the function algebra over $`\mathbb C` without choosing eigenvectors. What happens to the formula on reducing integer coefficients modulo a prime dividing $`q`?

*Hint.* Factor the quadratic relation after moving the linear term to the left.

*Exercise 31.2.* In Proposition 31.2, find all scalars $`a,b` for which $`SR+RS+aS+bR` is central in the subalgebra. Explain exactly where noncommutativity is used.

*Hint.* Commute first with $`S`, then with $`R`.

*Exercise 31.3.* Compute $`e_sCe_s` on the range of $`e_s` in terms of the unnormalized spherical neighbour sum $`T` from the compression calculation.

*Hint.* Use $`Se_s=e_sS=q e_s`.

*Exercise 31.4.* For $`m\ge1` write the $`m`-fold convolution power of $`A_s` as a direct sum of shifts of $`A_s`. Verify the multiplicities independently from the geometry of chains.

*Hint.* There are $`m-1` intermediate lines.

## Solutions

*Solution 31.1.* From $`S(S-(q-1)1)=q\,1` we obtain the two-sided inverse $`q^{-1}(S-(q-1)1)`. In characteristic dividing $`q` the relation becomes $`S(S+1)=0`. In the panel representation a nonzero constant vector is killed by $`S`, which sums $`q` equal entries. Hence the inverse really disappears in this representation.

*Solution 31.2.* The first commutator is $`(q-1+b)(SR-RS)`. Evaluating on the endpoint of Proposition 31.1 proves that the second factor is nonzero, so $`b=1-q`. Interchanging the roles gives $`a=1-q`. These values suffice by Proposition 31.2. Without a witness that $`SR-RS\ne0` these would be sufficient conditions only.

*Solution 31.3.* The first two terms become $`2q e_s R e_s`. The last two contribute $`-(q-1)(q e_s+e_s R e_s)`. Summing gives $`(q+1)e_s R e_s-q(q-1)e_s`. On the range the answer is $`T-q(q-1)1`. For constant functions $`T` acts by $`q(q+1)`, so this operator acts by $`2q`, also obtained by substituting $`S=R=q` directly into $`C`.

*Solution 31.4.* Each further convolution replaces any shift by two shifts one unit above and below it. The answer is

$$`\bigoplus_{j=0}^{m-1} A_s[m-1-2j]^{\oplus\binom{m-1}{j}} .`

Indeed the total chain space is the product of $`m` projective lines, with the final projection forgetting $`m-1` of them. A cohomology monomial on the forgotten factors of degree $`2j` chooses $`j` distinct hyperplane classes, so there are $`\binom{m-1}{j}` of them. The initial shift $`[m]` and the final normalization $`[1]` give exactly the displayed shifts. For $`m=1` there is a single unshifted copy, as required.

*Figure 31. Panels and words.*

In the rank-one affine apartment let $`s_0` be reflection at zero and $`s_1` reflection at one. The interval $`(0,1)` is the base alcove. With the rightmost operation first, $`s_1s_0` acts by $`x\mapsto x+2` while $`s_0s_1` acts by $`x\mapsto x-2`. The final alcoves are indicated by the two dark intervals. Both words cross two walls and have length two.

The difference persists on the flag variety because the open cells of the two products have different labels. A length records how many walls were crossed and does not specify their order. When changing to the spherical problem, some information about the initial alcove is forgotten. It is essential to say at which stage this happens.

# 32. Central sheaves from a collision

In the spherical theory, bringing two moving points together produced a symmetric product. Now keep one point fixed and remember a flag there. Move a spherical modification toward that flag. Before the collision it is possible to exchange the two operations. After the collision the entire category of flag modifications is noncommutative. Which part of the old symmetry survives?

The answer is a special class of sheaves, each of which can be interchanged with any Iwahori-equivariant perverse sheaf under convolution. We will state the central sheaf theorem, derive its first consequences and calculate a local equation for the rank-two degeneration. The equation reveals why simply pulling the spherical sheaf back to the flag variety gives the wrong answer.

## The family and its coefficients

For the theorem use a split connected reductive group $`G` over a finite field $`\mathbb F_q`, a rational Borel $`B`, a smooth curve $`X` with a rational point $`x` and a chosen parameter there. Work with constructible $`\overline{\mathbb Q}_\ell`-complexes for a prime $`\ell` different from the characteristic. Perverse sheaves on our ind-schemes have support in finite-dimensional closed stages. We write $`\Lambda=\overline{\mathbb Q}_\ell` and use the middle perversity normalization. For Frobenius statements choose the descent data for nearby cycles as in \[B-G, §2.2\]. Our geometric calculations can be read after extension to an algebraic closure.

Let $`\operatorname{Fl}_X` classify a moving point $`y`, a $`G`-bundle on $`X`, its trivialization outside $`y` and a reduction of its fiber at the fixed point $`x` to $`B`. The definition extends to families by using the graph of the moving section. If $`y\ne x`, the trivialization identifies the fixed fiber with the trivial torsor, so that the requested reduction becomes an arbitrary element of $`G/B`. At $`y=x` the fiber is precisely the affine flag variety of Chapter 31. Thus over $`U=X\setminus\{x\}` and at $`x` we have

$$`\begin{aligned} \operatorname{Fl}_X|_U &\simeq \operatorname{Gr}_X|_U\times G/B,\\ (\operatorname{Fl}_X)_x&\simeq\operatorname{Fl}_G . \end{aligned}`

This argument identifies the moduli problems, including the missing trivialization at the collision point. The product decomposition over $`U` makes no canonical choice of a flag in an arbitrary modified bundle at $`x`.

Let $`A` be an $`L^+G`-equivariant perverse sheaf on the affine Grassmannian. Spread it over $`U` using formal coordinates, including the perverse shift for the smooth curve. Denote the resulting sheaf by $`A_U`. On the product over $`U` take $`A_U\boxtimes\delta_{B/B}`, imposing the distinguished flag, where $`\delta` denotes the skyscraper in degree zero. This choice is a single point of the flag variety. Taking the entire flag variety with constant coefficients would already change the operator on the unit object.

## What nearby cycles retain

For a family over a curve with a chosen special point, nearby cycles measure the cohomology present in a small neighbourhood of a special point of the total space on a nearby geometric fiber. More precisely after passing to a strictly henselian trait at the base point and choosing a geometric generic point $`\bar\eta`, the stalk of unshifted $`R\Psi K` at a geometric point $`\bar z` of the special fiber is

$$`R\Gamma\big(Y_{(\bar z)}\times_S\bar\eta,K\big).`

Here $`S` is the trait and $`Y_{(\bar z)}` is the strict localization of the total space at $`\bar z`. The choice of geometric generic point brings an inertia action. We write $`\Psi=R\Psi[-1]` on complexes perverse on the open total space over the punctured curve. The shift compensates for the base dimension. This is the perverse normalization of \[B-G, §2.2\]. For a smooth product and a coefficient pulled back from the fiber with a shift $`[1]`, this convention returns the original fiber coefficient.

Define

$$`Z(A)=\Psi_{\operatorname{Fl}_X} (A_U\boxtimes\delta_{B/B}).`

The construction involves an entire family on the punctured base. An arbitrary extension to the special fiber could be changed by adding an object supported there, with no change to $`Z(A)`. This independence is a first indication of the difference between specialization by nearby cycles and taking an ordinary restriction of an extension.

## The central sheaf theorem

*Theorem 32.1 (Gaitsgory, imported).* In the setting just specified $`Z(A)` is an $`I`-equivariant perverse sheaf on $`\operatorname{Fl}_G`. It has the following properties \[B-G, §1.2, Theorems 1–2\].

For any perverse sheaf $`T` on the affine flag the convolution $`T\star Z(A)` is perverse. If $`T` is $`I`-equivariant there is a canonical comparison

$$`Z(A)\star T\simeq T\star Z(A).`

The functor takes the spherical unit to the flag unit and admits canonical product and projection isomorphisms

$$`\begin{aligned} Z(A)\star Z(B')&\simeq Z(A\star B'),\\ R\pi_! Z(A)&\simeq A , \end{aligned}`

where $`B'` is another spherical perverse sheaf and $`\pi` forgets the flag. The two convolution products in the first line belong to the flag and spherical categories respectively. There is also a nilpotent monodromy map

$$`N_A:Z(A)\longrightarrow Z(A)(-1)`

whose value on a product is the sum of acting on each factor under the stated product comparison. The Tate twist $`(-1)` records the arithmetic normalization. On geometric Frobenius it contributes the factor $`q` over a rational point.

The first conclusion is stronger than the commutation of classes in a ring. The flag convolution of Chapter 31 produced two perverse degrees even on a simple input. This theorem selects right factors for which that failure disappears. The stated isomorphisms are sufficient for all calculations here. We do not require an assertion identifying the full categorical center of an enhanced affine Hecke category.

The proof of the commutation comparison uses two chain families. One first makes a modification at $`x` with the flag data and then a spherical modification at $`y`. The other reverses the order. Over $`U` the two operations are independent by disjoint gluing. After forgetting intermediates the two direct images there are identified. Taking nearby cycles of this common result and commuting them with proper pushforward on bounded supports gives one object viewed in two ways. To identify the special coefficients with the two twisted products one also needs smooth pullback comparisons on the frame torsors. These are among the geometric steps in \[B-G, §§3–4\]. The disjoint gluing argument alone would not establish the theorem.

The projection identity is particularly transparent. Forget the flag in the whole family. This is a proper $`G/B`-bundle, and on the disjoint locus the coefficient in its fiber is a skyscraper of rank one. Its direct image there is just $`A_U`. Nearby cycles commute with this proper direct image. On the Grassmannian family the spread spherical sheaf is locally constant in the curve direction in formal coordinates, so normalized nearby cycles give $`A` again. This explains why the flag delta sheaf was essential.

## A chart in which two lines appear

We now derive the local equation of the example \[B-G, §1.2.3\]. Take $`G=\operatorname{GL}_2`, the standard flag $`\ell_0=\langle e_1\rangle` at $`x=0` and coordinate $`t` on the affine line. In this example the moving modification is a lower modification, to agree with the lattice convention of that calculation. Its spherical support $`Y` consists of lattices $`L\subset L_0` of colength one, a projective line. With the pole labels of Chapter 8 this is the position $`(0,-1)`. Take $`A=\Lambda_Y[1]`.

Let the moving point have coordinate $`s`. A chart of the line retained in the original fiber at $`t=s` is $`\langle e_1+u e_2\rangle`. The modified bundle is the kernel of projection at $`s` onto the quotient by that line. It has frame

$$`f_1=e_1+u e_2,\qquad f_2=(t-s)e_2 .`

For $`s\ne0` the inclusion identifies its fiber at $`t=0` with the original fiber. Let $`[a:b]` describe a line in the new fiber in the displayed frame. Its image is spanned by $`a e_1+(au-bs)e_2`. The requirement that this image be the fixed line therefore reads

$$`au=bs .`

For $`s\ne0` there is exactly one solution $`[a:b]=[s:u]`. Take its graph closure. In the chart $`b\ne0` put $`v=a/b`. The equation is

$$`uv=s.`

This affine surface is smooth, and the locus $`s\ne0` is dense in it. In the chart $`a\ne0` the equation is $`u=s(b/a)`, again smooth with dense generic part. Thus the equation really gives the closure.

At $`s=0` two components appear. When $`u=0`, the lower lattice is the one retaining $`\ell_0`, and every line of its new fiber is allowed. Denote this projective line of flags by $`Y_1`. When $`a=0`, the chosen line is generated by $`f_2`. This is the kernel of the map from the modified fiber to the old fiber at $`t=0`. As the retained direction varies, this kernel defines a section over $`Y`, giving another projective line $`Y_2`. The section extends over the direction missing from our chart by its intrinsic kernel description. Away from the retained line $`\ell_0` the kernel is the only limit, since the image of the fiber map is then a different line from $`\ell_0`. The intersection $`Y_1\cap Y_2` is a single point $`p` with coordinates $`u=v=0` in the first chart.

The equation $`uv=s` gives a useful topological check over $`\mathbb C`. In a small bidisc of radius $`\delta`, at a fixed nonzero $`s` of modulus less than $`\delta^2`, the coordinate $`u` ranges in the annulus

$$`|s|/\delta<|u|<\delta ,`

and $`v=s/u`. The annulus retracts onto a circle. At a smooth point of either special component the nearby local fiber is instead a disc. The extra cohomology at the intersection has a visible source. This computation is a comparison model for the geometry. We use the following arithmetic filtration from the cited example for the actual sheaves.

## An extension that records monodromy

Write $`\delta_p` for the point sheaf. The example of \[B-G, §1.2.3\] gives a filtration in the perverse category

$$`0=F_0\subset F_1\subset F_2\subset F_3=Z(A)`

with successive factors

$$`\begin{aligned} F_1&\simeq\delta_p,\\ F_2/F_1&\simeq\Lambda_{Y_1}[1]\oplus\Lambda_{Y_2}[1],\\ F_3/F_2&\simeq\delta_p(-1). \end{aligned}`

Here sheaves on the two components are extended by zero. The monodromy map is the quotient onto $`F_3/F_2` followed by an identification with $`F_1(-1)` and its inclusion in $`Z(A)(-1)`. It is nonzero since a nonzero quotient followed by an isomorphism and a monomorphism cannot vanish. Its second iterate, with the appropriate additional twist, vanishes since $`F_1\subset F_2`.

This map is a morphism of perverse sheaves. It should not be inferred by just inspecting the action on the separate ordinary cohomology groups of each stalk. There can be a nonzero map involving the way the local cohomology groups are glued together. Even the simpler test of projecting to the Grassmannian detects the need for extensions.

*Proposition 32.2.* In this rank-two example $`Z(A)` is not the direct sum of its three associated graded pieces.

*Proof.* The projection $`\pi` sends $`Y_1` to a point $`y_0\in Y` and maps $`Y_2` isomorphically to $`Y`. The point $`p` maps to $`y_0`. If the displayed factors split as a direct sum, applying $`R\pi_!` would give a direct summand $`\Lambda_Y[1]` from $`Y_2` plus the two nonzero point terms and the shifted cohomology of $`Y_1` supported at $`y_0`. At $`y_0` the resulting complex has nonzero ordinary cohomology in degree zero from the point terms alone, since direct sums allow no cancellation in cohomology. But Theorem 32.1 gives exactly $`\Lambda_Y[1]`, whose degree-zero stalk cohomology vanishes. This contradiction proves the claim.

In a Grothendieck group the same terms do cancel. Write $`[\Lambda]` for the class of a point coefficient and suppress the support $`y_0`. The extra terms after projection are

$$`[\Lambda]+[\Lambda(-1)] -[\Lambda]-[\Lambda(-1)]=0,`

where the negatives come from the shift of the projective line cohomology. The equality is a correct check of the projection formula but supplies no splitting and no monodromy map.

We started with a spherical line of choices. The collision replaced it by two intersecting lines, a pair of point factors, and a nilpotent map linking them. Forgetting the extra flag recovers the original spherical object. This is a local mechanism that any broader treatment of ramification must respect. It supplies neither a classification of all singular spectral parameters nor a global equivalence for arbitrary ramified categories. It does give a way to move spherical information through a noncommutative category, with a precise account of what is retained and what is lost when one forgets the level structure.

## Exercises

*Exercise 32.1.* For a split torus, identify $`Z` and its monodromy by the family construction. Explain why a filtration like the rank-two one does not occur.

*Hint.* The flag variety of a torus has one point.

*Exercise 32.2.* Compute the geometric Frobenius trace function of the rank-two $`Z(A)` at a rational smooth point of its support and at the intersection. Check the trace sum in the exceptional fiber of $`\pi`.

*Hint.* Use additivity on the filtration, including the shift signs and the Tate twist.

*Exercise 32.3.* Suppose $`N_A^a=0` and $`N_B^b=0` with $`a,b\ge1`, using iterated twists. Give a bound for the nilpotency exponent of $`N_{A\star B}`. Why need this bound not be sharp?

*Hint.* The two operations act on separate factors.

*Exercise 32.4.* In the rank-two family, fix the lower modification over $`s=0` retaining $`\ell_0`. For any prescribed flag in the new fiber, construct an arc in the graph approaching it. Decide if an arc with $`s` itself as uniformizer always suffices.

*Hint.* The point $`[0:1]` requires $`s/u\to0` while both $`s` and $`u` tend to zero.

*Exercise 32.5.* Let $`A_s` be the perverse panel sheaf of Chapter 31, now with $`\ell`-adic coefficients. Prove that $`A_s` cannot be isomorphic to $`Z(B')` for any spherical perverse sheaf $`B'`.

*Hint.* Test the convolution with $`A_s` itself.

## Solutions

*Solution 32.1.* Here $`I=L^+T` and $`\operatorname{Fl}_T=\operatorname{Gr}_T`. In the reduced geometry the spherical sheaf is supported on finitely many cocharacters. Each label spreads along a separate section of the curve family, obtained by the corresponding integral modification at the moving point. The flag factor is a point. On each section the family is constant in the curve direction, so normalized nearby cycles return the given coefficient with trivial inertia and zero logarithm of monodromy. Thus $`Z` is the identity in these identifications. No two different labels intersect.

*Solution 32.2.* At a smooth rational point on one component only its shifted constant coefficient occurs, giving trace $`-1`. At $`p` the two components give $`-2`, and the two point terms give $`1+q`. The result is $`q-1`. The exceptional fiber is a rational projective line with $`q` points other than $`p`. Its trace sum is $`-q+(q-1)=-1`, which agrees with the trace of $`\Lambda_Y[1]` at $`y_0`. Outside the support the trace is zero.

*Solution 32.3.* The two summands of the monodromy formula commute after identifying the accumulated twists by the tensor structure. In a binomial expansion of exponent $`a+b-1`, every term contains at least $`a` copies of the first summand or at least $`b` of the second. Each term vanishes. Thus $`a+b-1` is a bound. The exponents supplied need not be minimal, and even with minimal exponents the convolution of the two highest nonzero powers must be checked before concluding sharpness.

*Solution 32.4.* For $`[1:c]` take $`s=w`, $`u=cw` in the parameter $`w` of the arc. The graph line is $`[w:cw]=[1:c]` off the origin. For $`[0:1]` take $`s=w^2` and $`u=w`, giving $`[w:1]`. If $`s` had order one and $`u` vanished at the origin, then $`u/s` would be regular and $`[s:u]` would have limit of the first type. Thus an arc requiring a ramified base change is essential for the intersection point.

*Solution 32.5.* The proof of Proposition 31.3 works with the $`\ell`-adic projective bundle formula. It gives $`A_s[1]\oplus A_s[-1](-1)` for the convolution square, which has two different perverse degrees. If $`A_s=Z(B')`, the first assertion of Theorem 32.1 applied with $`T=A_s` would make the same square perverse. Hence no such spherical input exists. This distinguishes the special role of a central sheaf even among the smallest supports on the flag variety.

*Figure 32. A singular fiber with a memory.*

In the model $`xy=t` the real picture for $`t>0` has two branches. At zero the axes intersect. The complex picture has a different topology. In the polydisc of radius $`\epsilon` the nearby fiber is parametrized by $`x` with $`|t|/\epsilon<|x|<\epsilon`, and $`y=t/x`. This annulus retracts to a circle. The special fiber in the polydisc contracts to the crossing.

A comparison that simply restricts the constant complex to the special fiber misses the degree-one class at the node. Nearby cycles remember it. The sketch concerns the local geometry of the degeneration. The central structure under convolution uses the global family and the comparison over moving points.

# 33. When the moving point meets a singularity

A skyscraper on a Jacobian supplies a simple test for a Betti version of geometric Langlands. Translate that skyscraper by the class of a moving point of the curve and follow its support. A point of the Jacobian which the moving support crosses sees a jump in the stalk. The jump is incompatible with the local constancy expected of a family of Hecke operations indexed by a topological surface. The remedy involves a restriction on the automorphic side that was absent from Theorem 18.1.

For this chapter take $`X` over $`\mathbb C` and write $`\Sigma=X^{\mathrm{an}}` for the associated compact oriented surface. Take complex coefficients. We again put $`H=\check G`. A Betti sheaf means a complex of sheaves on the analytic topology, with descent on smooth charts for stacks. We allow large sheaves. The additional finiteness condition of ind-constructibility will enter in Chapter 34.

## A rank one experiment

Fix $`x_0\in X` and write $`a(x)=\mathcal O_X(x-x_0)` for the Abel map into $`J=\operatorname{Pic}^0(X)`. Identify each degree component of the Picard variety with $`J` by tensoring with a power of $`\mathcal O_X(x_0)`. In these coordinates adding $`x` to the divisor of a line bundle gives the translation

$$`m:J\times X\longrightarrow J,\qquad (L,x)\longmapsto L+a(x).`

It suffices here to work with the rigidified Picard variety, or to pull the calculation back to the stack. The stabilizer factor has no effect on the variation along the curve.

Suppose $`g\geq1`. The map $`a` is injective on complex points. Indeed, $`a(x)=a(y)` with $`x\ne y` would give a rational function of divisor $`x-y`. Its single simple pole makes the resulting finite map to the projective line have degree one, so the smooth projective curve would have genus zero.

Take a skyscraper $`\delta_b` at $`b\in J`. Its ordinary inverse image by $`m` is supported on the graph $`L=b-a(x)`. Restricting to $`L=b-a(x_1)` leaves a skyscraper at $`x_1`, since this graph meets the slice only at that point and the stalk there is nonzero. Cohomological shifts in a choice of Hecke normalization have no effect on the jump. In contrast, pulling back a local system on $`J` gives a local system on the product. For fixed $`L` its monodromy on $`X` is obtained by composing with $`a_*`, since translations of the connected torus $`J` are homotopic to the identity.

The example does more than give a counterexample to local constancy on the whole sheaf category. It suggests a differential test. The tangent direction of the moving graph has one component on the Jacobian and another on the curve, so a covector normal to the graph can have a nonzero component along the curve.

## The microlocal test

For a sheaf $`F` on a real manifold $`M`, a covector $`(y,\xi)` is outside its microsupport if in a neighborhood of that covector the following local test always vanishes. For a real $`C^1` function $`\phi` near $`z` with $`(z,d\phi_z)` in the neighborhood, take the stalk at $`z` of local cohomology

$$`R\Gamma_{\{\phi\geq\phi(z)\}}F.`

Here local cohomology means sections with support in the indicated closed half-space, taken as a derived sheaf. This test records whether local data can be propagated across a level surface. On a complex manifold the real part of a complex-linear covector identifies the complex cotangent space with the real cotangent space as a real vector space. We use this identification and the smooth-chart formalism of \[C-NY\].

For a locally constant sheaf every nonzero covector is outside microsupport. In a small neighborhood where $`d\phi` is nonzero, the implicit function theorem reduces the pair to a ball and an open half-ball. Both are contractible, and restriction of constant coefficients is an isomorphism in cohomology. The local cohomology fiber therefore vanishes. For a skyscraper at $`z`, the complement of every testing half-space through $`z` misses the support. Local cohomology is the whole stalk, so the entire cotangent fiber occurs.

For a sheaf constant along a smooth closed submanifold and extended by zero, the same argument gives the conormal bundle on its support. A test function with nonzero derivative along the submanifold again yields the half-ball vanishing there. A nonzero conormal covector is realized by a function constant on the submanifold in suitable local coordinates and gives the full stalk. Applying this to the moving graph, a conormal covector $`(\lambda,\nu)` satisfies

$$`\nu=(da_x)^*\lambda,`

using translation to identify tangent spaces of $`J`. Indeed its evaluation on $`(-da_x(v),v)` must vanish for all $`v`. This is an explicit source of curve covectors.

The global nilpotent cone $`\mathcal N_{\mathrm{aut}}` in $`T^*\operatorname{Bun}_G` was described in Chapter 16 by Higgs fields. For a torus it is the zero section. The skyscraper example is therefore excluded by the condition that automorphic microsupport lie in this cone. For nonabelian groups this condition is less severe than asking for local constancy on the entire bundle stack. A nonzero strictly upper triangular Higgs field already gives a possible allowed covector.

## What Hecke functors preserve

*Theorem 33.1 (Nadler–Yun, imported).* In the Betti setting, for a Satake kernel in the class of \[C-NY, Theorem 1.2.1\] and an automorphic sheaf $`F` with microsupport in $`\mathcal N_{\mathrm{aut}}`, the Hecke transform with moving point satisfies

$$`\operatorname{SS}(\mathsf H_VF) \subset \mathcal N_{\mathrm{aut}}\times 0_\Sigma.`

Here $`0_\Sigma` denotes the zero section in the cotangent bundle of the curve. The resulting local constancy in the point gives the Betti spectral action of perfect complexes on the Betti local system stack \[C-NY, Theorem 1.3.1\]. We use the half-twisted version of the action as in \[C-I, §3\].

The inclusion has two parts. It controls the covector on the new bundle, and it eliminates motion of the singularity along the point parameter. Projecting the inclusion to the first factor would lose exactly the assertion that failed for a moving skyscraper. The proof for general groups uses the geometry of the Hecke correspondence and its cotangent maps. We can see one ingredient of this geometry in a rank two matrix calculation.

At a point choose a lattice $`L` and an upper modification $`L'` with quotient of length one. Write $`L'=L+\mathcal O\,t^{-1}v` for a lift of a line $`\ell` in $`L/tL`. A Higgs matrix $`\Phi(t)\,dt` regular for $`L` is regular for $`L'` precisely when $`\Phi(0)\ell\subset\ell`. Indeed only the generator $`t^{-1}v` can introduce a pole outside $`L'`. If $`\Phi(0)` is nilpotent, its induced action on this invariant line is zero. This kills the scalar obtained by restricting the matrix to the line, while a diagonal matrix with a nonzero eigenvalue on that line would contribute a nonzero scalar. The calculation concerns compatible Higgs fields in this local model. The passage to all sheaves, including singular strata of Hecke correspondences, is the deeper content of the cited theorem.

## A monodromy calculation on the Jacobian

For a more precise test of what remains after imposing zero microsupport, let $`\mathcal L` be a rank one topological local system on $`J`, equipped with a trivialization of its fiber at zero. Translation is homotopic to the identity, but choosing such a homotopy separately for each translation can obscure the variation in the translating point. Consider the addition map $`s:J\times J\to J`. Its induced map on fundamental groups is addition, since the two inclusions of the factors both compose with $`s` to the identity. If $`\chi` is the character of $`\mathcal L`, then

$$`\chi(s_*(\gamma,\delta))=\chi(\gamma)\chi(\delta).`

It follows that $`s^*\mathcal L` and $`\mathcal L\boxtimes\mathcal L` are isomorphic. There is a unique isomorphism taking the chosen unit vector at $`(0,0)` to the tensor of that vector with itself. On $`J^3` the two association maps agree at the origin by this normalization and hence everywhere by connectedness.

Pulling this isomorphism back by $`(L,x)\mapsto(L,a(x))` gives the family formula

$$`m^*\mathcal L\simeq\mathcal L\boxtimes a^*\mathcal L.`

The second factor records precisely what choosing one translation at a time could discard. A loop on the curve acts on it through the period class of that loop in the Jacobian. Thus local constancy in the moving point can coexist with nontrivial monodromy. Demanding a constant family would have excluded many legitimate eigenvalues.

## Which topological parameter space?

Use the derived stack

$$`Y_{\mathrm B}=\operatorname{Maps}(\Sigma,BH)`

in the Betti sense. It classifies $`H`-local systems on the homotopy type of $`\Sigma` in algebraic families. The surface presentation in Chapter 14 realizes it as the quotient by simultaneous conjugation of the derived fiber at the identity of the product of commutators. Its classical truncation is the representation stack. For genus zero the relation persists as a derived self-intersection of the identity in $`H`, even though the ordinary fundamental group is trivial. The surface itself is the source of the mapping stack.

The tangent complex at $`\sigma` is $`R\Gamma(\Sigma,\mathfrak h_\sigma)[1]` with local coefficients. Poincaré duality identifies the singular fiber with invariant coadjoint sections just as in Chapter 16. Write $`\mathcal N_{\mathrm B}` for their nilpotent locus. The operator algebra of Chapter 15 defines singular support on this side. On the automorphic side singular support was defined using local propagation. The same notation for the two constructions reflects their respective roles in the theorem.

*Theorem 33.2 (Betti correspondence, imported).* For a smooth projective connected complex curve and connected reductive $`G`, with complex coefficients and the indicated half twist, there is an equivalence

$$`\begin{aligned} &\operatorname{Shv}^{\mathrm B}_{1/2,\mathcal N_{\mathrm{aut}}} (\operatorname{Bun}_G)\\ &\qquad\simeq \operatorname{IndCoh}_{\mathcal N_{\mathrm B}}(Y_{\mathrm B}). \end{aligned}`

This is the Betti form proposed in \[C-BN\] with the normalization and comparison in \[C-I, §§3–5\], combined with the de Rham equivalence concluded in \[C-V\]. The next chapter examines the comparison that makes this deduction possible.

## The missing exponential

The automorphic construction in the de Rham setting uses the exponential D-module on $`\mathbb A^1`. Its analytic horizontal sections form a trivial rank one local system, since the complex plane is simply connected. This loses the distinction between the exponential and the trivial connection. Algebraically, a horizontal polynomial for $`d-dz` would satisfy $`f'=f`, impossible for nonzero $`f` by degree. Thus passing to the underlying analytic local system discards meaningful data at infinity.

The Betti construction in \[C-I, §3.3\] first uses scaling. On the quotient stack $`[\mathbb A^1/\mathbb G_m]` let $`j` be the inclusion of the nonzero orbit, which is a point after taking the quotient. The replacement for the averaged exponential is the star extension $`j_*k[-1]`. A local model of this extension on the affine line sees the cohomology of a punctured disk at the origin, with two nonzero groups before the shift. The zero orbit is consequently treated differently from the open orbit. This is enough to explain why using the constant sheaf everywhere would have lost a key feature of the construction. The descent through the Whittaker correspondence and projection to the required support category are additional steps in the cited paper.

## Problems on moving singularities

*Exercise 33.1.* Let $`f:M\to N` be smooth as a map of real manifolds, and let $`\Gamma_f\subset M\times N` be its graph. Compute its conormal bundle. When is every conormal covector zero in the $`M`-direction?

*Hint.* Test a covector on tangent vectors to the graph.

*Solution 33.1.* A covector $`(\xi,\eta)` along the graph annihilates every $`(v,df(v))` precisely when $`\xi=-df^*\eta`. The first component always vanishes exactly when $`df` vanishes everywhere, since linear duals detect a nonzero linear map. This says $`f` is locally constant, by taking coordinates on each small connected neighborhood. The result applies to a graph over the moving-point parameter even when its projection to that parameter is a diffeomorphism.

*Exercise 33.2.* In rank two take $`\Phi(0)=E_{12}`. Classify all upper length one modifications compatible with this value. Repeat for $`\Phi(0)=0` and a diagonal value with distinct eigenvalues.

*Hint.* Use invariant lines in the reduction of the lattice.

*Solution 33.2.* An invariant line is an eigenline. For $`E_{12}` the only such line is the span of the first basis vector. For zero, every line works, giving a projective line of modifications. For a diagonal matrix with distinct entries only the two coordinate lines work. The induced action on each line in the first two cases vanishes. In the last case its scalar is the corresponding diagonal entry. The number of compatible modifications alone does not test nilpotence.

*Exercise 33.3.* For $`H=\mathbb G_m` and genus zero compute the classical Betti stack and a derived algebra for the framed factor. Identify the tangent groups.

*Hint.* The surface presentation has no one-cells and one two-cell.

*Solution 33.3.* The framed classical stack is a point and the unframed one is $`B\mathbb G_m`. The framed derived fiber is the self-intersection of $`1` in $`\mathbb G_m`. Resolving by multiplication by $`z-1` and restricting to the identity gives the exterior algebra on one generator of degree $`-1` with zero differential. After dividing by conjugation the tangent dimensions in degrees $`-1,0,1` are $`1,0,1`. The last dimension would disappear if we used only the classical classifying stack.

*Exercise 33.4.* For a finite rank local system $`L` on a punctured disk with monodromy $`T` acting on $`V`, compute the stalk at the center of its derived star extension. Compare with extension by zero.

*Hint.* Use a cell decomposition of a circle with one vertex and one edge.

*Solution 33.4.* Each sufficiently small punctured disk retracts onto a circle. The local coefficient cochains are $`V\xrightarrow{T-1}V` in degrees zero and one, because the two ends of the lifted edge are related by the deck action. Thus the stalk has invariants in degree zero and coinvariants in degree one. Extension by zero has zero stalk there. If $`T-1` is invertible the natural map between the two extensions is an isomorphism since it is one on all stalks. For trivial monodromy and $`V\ne0` it fails in both degrees.

# 34. Restricting variation without losing extensions

Two algebraic families of local systems can agree under Riemann–Hilbert on every complex point while their parameters are related by a transcendental function. Chapter 13 supplied the simplest obstruction, the exponential of a varying period. Yet the Betti equivalence follows from the de Rham theorem. The intermediate problem asks which families of local systems can be built using a constructible sheaf theory with a fixed coefficient field. Its answer permits extensions and formal deformations while separating distinct semisimple parameters.

## The difference between two kinds of families

Start with the circle and a field $`E` of characteristic zero. A finite rank $`E`-local system is a finite-dimensional vector space with an invertible operator $`T`. Ind-completing this category allows filtered colimits of such systems. Every vector in the resulting representation belongs to a finite-dimensional $`T`-stable subspace. Conversely if every vector belongs to such a subspace, finite sums of the subspaces form a filtered system with the given representation as union. This is an elementary description in the ordinary abelian category.

Let $`A=E[z,z^{-1}]` and put the operator $`T(f)=zf` on the free rank one $`A`-module $`A`. As an algebraic family of rank one representations of the infinite cyclic group it is perfectly legitimate. As an $`E`-representation it is not locally finite. The orbit of $`1` contains every $`z^m`, and these are linearly independent. Thus the universal character family cannot be formed inside the ind-category of finite rank $`E`-local systems merely by equipping an object there with an $`A`-module structure.

Compare this with the operator

$$`T=\begin{pmatrix}1&z\\0&1\end{pmatrix}`

on $`E[z]^2`. If $`v=(f,g)`, its orbit consists of $`(f+mzg,g)`, contained in the span over $`E` of $`(f,g)` and $`(zg,0)`. The equation $`(T-1)^2=0` is uniform over the base. The representation splits at zero and is a nonsplit extension away from zero, although the semisimplification is fixed. This is the same mechanism that appeared in the algebraic family of connections in Chapter 13.

Infinitesimal characters offer a second test. Take $`A=E[\epsilon]/(\epsilon^r)` and let $`T` be multiplication by $`a+\epsilon` for $`a\in E^\times`. The operator is invertible by a finite geometric series. Its minimal polynomial divides $`(t-a)^r`, so no local finiteness problem occurs. Taking all $`r` displays a formal direction at the character $`a`. Replacing the allowed parameter space by a discrete set of characters would discard this entire tower.

## A precise definition

Choose a constructible sheaf theory on a connected scheme $`X` with characteristic zero coefficient field $`E`, as in \[C-R, §1\]. For the comparison over $`\mathbb C` one takes regular singular de Rham sheaves or constructible Betti sheaves. In positive characteristic one will use $`\ell`-adic sheaves. Let $`\operatorname{QLisse}(X)` be the full DG subcategory of $`\operatorname{Shv}(X)` whose ordinary cohomology sheaves are filtered colimits of finite-rank lisse sheaves \[C-R, Definition 1.2.6\]. The ind-completion of bounded constructible lisse complexes is the distinct construction $`\operatorname{IndLisse}(X)` of \[C-R, §1.3\]. The former is the left completion of the latter. They agree for smooth connected curves other than the projective line, where the distinction matters \[C-R, §§1.3.2–1.3.3\].

*Definition 34.1.* For the dual group $`H` over $`E`, the prestack $`Y^{\mathrm r}` of local systems with restricted variation assigns to a derived affine test $`S` over $`E` the space of right t-exact symmetric monoidal functors

$$`\begin{aligned} &\operatorname{Rep}_E(H)\\ &\qquad\longrightarrow \operatorname{QCoh}(S)\otimes_E\operatorname{QLisse}(X) \end{aligned}`

in the continuous categorical conventions of \[C-R, §1.4\]. Right t-exactness here means preservation of the nonpositive part. Equivalences of tensor functors supply the isomorphisms of parameters.

The tensor product on the second line is formed after fixing the sheaf category over $`E`. The circle experiment explains why that order matters. At a field-valued point the associated local systems for finite-dimensional representations are finite rank. In a family the target controls how the coefficients of monodromy may vary. The definition uses all representations to make sense for a general reductive group without choosing matrix coordinates.

*Theorem 34.2 (structure of restricted variation, imported).* In the setting of \[C-R, §§1.4, 3.7\] over algebraically closed coefficients, the connected components are indexed by isomorphism classes of semisimple local systems. The component containing a given system is determined by its semisimplification. The stack has formal charts of the kind described there, with a quotient by the change-of-frame group.

In type A semisimplification means taking the direct sum of the simple subquotients of a composition series. Jordan–Hölder makes that result independent of the series. For a general reductive target one uses a reduction to a parabolic with irreducible Levi system and extension back along a Levi embedding. Independence of choices in this formulation is part of \[C-R, §3.6\]. The theorem leaves room for positive-dimensional reduced families of extensions in a component. A completion at the single isomorphism class of a split representation would be too small for that reason.

## What restriction does to the two sides

Write $`Y_{\mathrm{dR}}` and $`Y_{\mathrm B}` for the full spectral stacks. The superscript $`\mathrm r` denotes their restricted variants in the respective sheaf theories. A second adjective, *tempered*, replaces nilpotent singular support on the spectral side by the zero section. It is important to keep these two operations independent. Restriction changes the permitted variation of the base local system, while tempering changes the permitted singular directions above the base.

On the de Rham automorphic side the restricted category is

$$`\operatorname{DMod}_{1/2,\mathcal N_{\mathrm{aut}}} (\operatorname{Bun}_G).`

On the Betti automorphic side the full correspondence already has the automorphic nilpotent condition. Restriction selects its ind-constructible part. One must use the actual functor from the ind-constructible category to large sheaves. Its full faithfulness on the indicated nilpotent subcategory is meaningful, since the forgetful functor on the entire ind-constructible category need not be fully faithful \[C-I, Remark 4.3.4\].

On the spectral side both restricted versions use ind-coherent sheaves with nilpotent singular support on the corresponding $`Y^{\mathrm r}`. The construction of support on formal charts is given in \[C-R, §21.1\]. To produce the restricted functor from a full one, write $`\mathcal Q^{\mathrm r}` for the subcategory of $`\operatorname{QCoh}(Y)` set-theoretically supported on the restricted locus in the sense of \[C-I, §0.3\]. Apply

$$`\mathcal C\longmapsto \mathcal C\otimes_{\operatorname{QCoh}(Y)} \mathcal Q^{\mathrm r}`

to the two module categories and to their comparison. The identification of these base changes with the desired categories is an input from the restricted theory. In particular the expression does not mean tensoring with the product of residue fields of individual closed points.

## Set-theoretic support and formal completion

A calculation with one variable makes the qualification on $`\mathcal Q^{\mathrm r}` concrete. Let $`R=E[t]` and consider the origin as a closed support condition. An ordinary module $`M` is set-theoretically supported there precisely when $`M[t^{-1}]=0`. For each element $`m` this means $`t^jm=0` for some $`j` depending on $`m`, by the equivalence relation defining localization. No uniform exponent is required. In particular

$$`M=\bigoplus_{r\geq1}R/(t^r)`

has that support but no power of $`t` kills it. The individual summands exhibit infinitesimal neighborhoods of unbounded thickness.

The completed ring $`E[[t]]` behaves differently as an ordinary $`R`-module. Inverting $`t` gives the nonzero field of formal Laurent series. Even though the formal spectrum has one closed point, its ring of functions regarded by naive restriction of scalars is not a module set-theoretically supported at the origin. For a further comparison, the quotient $`E((t))/E[[t]]` *is* supported there. Each element has a representative with a finite principal part and multiplication by a large enough power clears all negative terms. These examples distinguish a torsion condition from a completion condition. In using the formal spectral stacks one must keep track of the functors relating their categories, since simply treating complete modules as torsion modules fails even in this one-variable model.

## The logical comparison

Take complex coefficients and a complex curve. Over the restricted locus, the regular Riemann–Hilbert comparison identifies the two sheaf theories in the construction of $`\operatorname{QLisse}(X)` and hence the two restricted spectral prestacks. On the automorphic side a further theorem is necessary. The D-modules with nilpotent characteristic variety in the restricted category have the needed regularity \[C-R, §16.5\]. Holonomicity alone would allow the exponential on an affine line, whose behavior at infinity is irregular. The compatibility of the normalized functors, including the comparison of Whittaker coefficients, is addressed in \[C-I, §§3–4\].

Here is the direction of deduction used to reach Theorem 33.2. The de Rham equivalence gives its restricted version by the base change just described. Riemann–Hilbert transfers this to the restricted Betti equivalence. Finally one needs to pass from restricted Betti to full Betti. A general claim that a functor which is invertible after testing closed points must be invertible would be false in this generality. The proof in \[C-I, §5\] passes through tempered categories, studying the statements uniformly for Levi subgroups and with the coefficient extensions required in the detection step.

A counterexample explains the care about field extensions. Let $`E` be algebraically closed, $`R=E[t]`, and $`K=E(t)`. The module $`K` is nonzero. Yet for every $`a\in E` its derived tensor product with $`R/(t-a)` vanishes, because the two-term resolution becomes multiplication by an invertible element of $`K`. After extending coefficients to $`E(u)`, the point $`t=u` detects it. Every nonzero polynomial in $`E[t]` has nonzero value there. The parameters available to a test can therefore change its detecting power on unbounded or noncoherent categories.

## Recovering a large category from compact objects

One step of the comparison can be isolated without the deep geometry. Suppose $`\mathcal C,\mathcal D` are compactly generated stable categories with continuous $`L:\mathcal C\to\mathcal D`. Suppose there are functors $`p:\mathcal C\to\mathcal C_0`, $`q:\mathcal D\to\mathcal D_0` and an equivalence $`L_0:\mathcal C_0\to\mathcal D_0` satisfying $`qL\simeq L_0p`.

*Lemma 34.3.* Suppose $`p` and $`q` are fully faithful on the respective compact subcategories. Suppose $`L` sends compact objects into a full subcategory $`\mathcal D'` containing all compacts of $`\mathcal D` on which $`q` is fully faithful. If the essential images of $`L_0p` on $`\mathcal C^c` and of $`q` on $`\mathcal D^c` agree, then $`L` is an equivalence.

*Proof.* For compact $`C`, choose compact $`D` such that $`qLC\simeq qD`. Both inputs lie in $`\mathcal D'`, so the isomorphism lifts and $`LC\simeq D` is compact. Conversely every compact $`D` arises in this way. For two compact inputs, maps between their images under $`L` may now be computed after applying $`q`. The comparison with $`L_0p` and full faithfulness of $`p` on compact inputs identify these maps with the original mapping complex. Thus $`L` is an equivalence on compacts. Ind-completing yields the asserted equivalence, since $`L` preserves colimits.

In the de Rham instance $`p` is tempered projection and $`q` is $`\Psi_{\mathcal N}`. The bounded-below comparison of Chapter 15 provides the larger testing subcategory on the spectral side. The geometric inputs are full faithfulness of tempered projection on compact objects and identification of their coarse image with the required coherent objects, as in \[C-I, Propositions 5.2.3–5.2.4\]. The second input uses the tempered theorem for Levi subgroups. Simply recognizing the same list of images without a fully faithful comparison on a suitable range would leave the first line of the proof unjustified.

## Problems on restricted tests

*Exercise 34.1.* Let $`A` be a finitely generated integral algebra over an algebraically closed field $`E`. A unit $`a\in A` acts by multiplication on $`A`. Show that if the orbit of $`1` spans a finite-dimensional $`E`-space then $`a` is constant. What changes for a nonreduced algebra?

*Hint.* Factor a polynomial relation over $`E`.

*Solution 34.1.* A linear dependence of nonnegative powers gives a nonzero polynomial with $`a` as a root. It splits into linear factors over $`E`. In a domain some factor must vanish, giving $`a\in E^\times`. In a nonreduced algebra $`a=1+\epsilon` with $`\epsilon^2=0` has orbit in the span of $`1,\epsilon` and can be nonconstant. A polynomial relation then constrains the reduced value without ruling out nilpotent changes.

*Exercise 34.2.* Construct a family of representations of the fundamental group of a positive genus surface whose rank two fibers have constant semisimplification but two different isomorphism classes.

*Hint.* Choose one generator to carry all the variation.

*Solution 34.2.* Send the first $`A`-generator to $`I+zE_{12}` and all other generators to the identity. The commutator relation is satisfied identically. The invariant first coordinate line and the quotient are both trivial. At $`z=0` the invariant space has dimension two and elsewhere it has dimension one. A diagonal conjugation identifies all nonzero fibers. The square-zero formula from the circle example shows that the monodromy representation on the module over $`E[z]` is locally finite as an $`E`-representation.

*Exercise 34.3.* In the closed-point counterexample replace $`K` by a finitely generated nonzero $`R`-module $`M`. Prove that at least one ordinary closed fiber detects it.

*Hint.* Localize at a maximal ideal containing the annihilator of $`M`.

*Solution 34.3.* Choose such an ideal $`\mathfrak m`. If $`M_{\mathfrak m}=0`, each generator is killed by an element outside $`\mathfrak m`. Their product would lie outside $`\mathfrak m` and kill $`M`, a contradiction. Nakayama's lemma now gives a nonzero quotient by $`\mathfrak m` after localization. This is the ordinary fiber, and $`\mathfrak m=(t-a)` because $`E` is algebraically closed. The use of a finite set of generators is precisely what fails for $`K`.

*Exercise 34.4.* Show why Lemma 34.3 needs control of $`q` beyond the list of isomorphism classes in its image. Construct a functor $`q` and an object $`D'` with $`qD'\simeq qD` for a compact $`D` while $`D'` is not compact.

*Hint.* Project away an entire factor of a product category.

*Solution 34.4.* In $`\operatorname{Vect}_E\times\operatorname{Vect}_E` take projection to the first factor. Then $`D=(E,0)` is compact, whereas $`D'=(E,\bigoplus_{n\geq0}E)` is not. Its identity cannot factor through any finite partial sum in the second variable. Both project to $`E`. This example illustrates the failure of lifting an isomorphism through an uncontrolled functor. In the proof of the lemma the fully faithful restriction on $`\mathcal D'` supplies exactly that lift.

# 35. Frobenius and a trace with values in complexes

A Weil sheaf gives a function by taking traces on its stalks. Can one recover the *space* of functions in a single operation? The answer requires a trace whose value is itself a vector space, or more generally a complex. Before returning to bundles, we will compute that trace for a finite set and a finite group. The distinction between the two examples identifies the role of automorphisms in the geometric answer.

## Change of ground field

Let $`X_0` be a smooth projective geometrically connected curve over $`\mathbb F_q`, let $`p` be the characteristic and put $`X=X_0\times_{\mathbb F_q}\overline{\mathbb F}_q`. Take a split connected reductive group $`G` defined over $`\mathbb F_q`. Fix a prime $`\ell\ne p` and put $`E=\overline{\mathbb Q}_\ell`. The sheaves in this chapter are $`\ell`-adic, using ind-constructible complexes. We follow \[C-Tr\] for geometric Frobenius and the pushforward convention in the categorical trace.

Two ground fields now do different jobs. The group $`G`, its bundles and the modification correspondences live in characteristic $`p`. Representations of the dual group $`H` and the restricted spectral stack are defined over the characteristic zero coefficient field $`E`. A rank one character of the étale fundamental group with values in $`E^\times` can be continuous of infinite image. Replacing such characters by maps into a discrete coefficient group would change the problem.

We work in the range of the characteristic assumptions in \[C-R, §14.4.1 and Appendix D\] for the nilpotent theory. For the concrete matrix calculations one may take $`G=\operatorname{GL}_n` and $`p>n`. The four conditions used in the restricted comparison are an invariant nondegenerate symmetric form on the Lie algebra remaining nondegenerate on every Levi Lie center, Chevalley restriction for every Levi, Levi scheme-centralizers of semisimple Lie elements, and containment of each nilpotent Lie element over every field extension in the Lie algebra of a unipotent radical of a parabolic defined over that extension.

In the matrix case the trace form pairs opposite matrix units. On a block-scalar Levi center it has diagonal entries the block sizes, all invertible for $`p>n`. For a single block the invariant polynomial restriction to diagonal matrices is injective by density of matrices with distinct eigenvalues and surjective onto symmetric polynomials by the coefficients of the characteristic polynomial. Applying this independently to each block gives Levi restriction. A diagonal semisimple matrix has centralizer the product of general linear groups on its equal-eigenvalue spaces, including scheme-theoretically since the commutation equations are linear in the entries. Finally the kernel flag of a nilpotent operator is defined over the field of that operator and the operator strictly lowers it. This proves the last condition without an extension of scalars.

## A trace in a symmetric monoidal category

Suppose an object $`C` has a dual $`C^\vee`, a coevaluation from the unit to $`C\otimes C^\vee` and an evaluation from $`C^\vee\otimes C` to the unit, satisfying the two triangle identities. Given an endomorphism $`T` of $`C`, insert $`T` on the first factor after coevaluation, exchange the factors and evaluate. This composite endomorphism of the unit is the trace of $`T`.

For a finite-dimensional vector space with basis $`e_i` the coevaluation of one is $`\sum_i e_i\otimes e_i^\vee`. The composite returns $`\sum_i e_i^\vee(Te_i)`. In complexes the symmetry contributes the sign $`(-1)^{ij}` upon exchanging elements of degrees $`i,j`. A perfect complex over a field splits up to quasi-isomorphism into its cohomology, and the trace on it becomes the alternating sum of the traces on the cohomology groups.

Now use the symmetric monoidal category of presentable stable $`E`-linear categories with continuous functors. Its unit is $`\operatorname{Vect}_E`. A continuous $`E`-linear endofunctor of this unit is determined by its value on $`E`, because the unit category is generated by $`E` under shifts, cones and colimits. Concretely the endofunctor tensors with that value. Thus the trace of an endofunctor of a dualizable category takes values in complexes of vector spaces. Compactly generated categories are dualizable in this setting \[C-Tr, §0.2\].

*Proposition 35.1.* Let $`S` be a finite set and $`\mathcal C=\operatorname{Vect}_E^S`. A continuous linear endofunctor $`T` with matrix of complexes $`K_{ij}` given by

$$`(TV)_i=\bigoplus_{j\in S}K_{ij}\otimes V_j`

has categorical trace $`\bigoplus_i K_{ii}`.

*Proof.* Write $`e_i` for the object with $`E` at $`i` and zero elsewhere. The dual category has corresponding coordinate evaluators $`e_i^\vee`. The kernel $`\bigoplus_i e_i\otimes e_i^\vee` represents the identity, since evaluation on any input returns its coordinate decomposition. This is the coevaluation object. Applying $`T` on the first factor gives the sum of $`e_j\otimes e_i^\vee` with coefficients $`K_{ji}`. Evaluation kills the terms with $`j\ne i` and returns each diagonal coefficient once.

For a permutation $`s` acting by pushforward, the matrix has one copy of $`E` in entry $`(s(j),j)` and zeros elsewhere. The trace is the space of functions on the fixed set. More generally if $`T` first permutes by $`s` and then applies a kernel $`K`, the trace is

$$`\bigoplus_j K_{j,s(j)}.`

This is restriction of the kernel to a graph followed by summation. The corresponding geometric operation will impose a Frobenius relation on modified bundles.

## The trace of a shifted permutation

Modify the permutation example by attaching an integer $`d_j` to each index and sending $`e_j` to $`e_{s(j)}[d_j]`. On a cycle of length $`r` the $`r`-th power returns each coordinate to itself shifted by the same integer $`d`, the sum of the $`d_j` around that cycle. Hence this cycle contributes nothing to the trace of the $`m`-th power unless $`r` divides $`m`. For $`m=ar` its contribution is $`r` copies of $`E[ad]`. This follows by composing the matrix kernels along the unique path starting at each index.

Taking Euler characteristics now yields $`r(-1)^{ad}` in the divisible case. If the total shift changes from zero to two, all of these numerical traces agree for every power, while the trace complexes differ already at $`m=r`. The distinction is relevant when reading the shtuka comparison below. An identification in the derived category contains a concentration assertion which no list of Euler characteristics alone would imply.

## A single object with a finite group of symmetries

Let $`\Gamma` be a finite group. A sheaf on its classifying groupoid is a representation. Since $`E` is algebraically closed of characteristic zero, averaging a linear projection onto an invariant subspace over $`\Gamma` gives an equivariant projection. Every finite-dimensional representation splits as a direct sum of irreducibles. The group algebra is a finite product of matrix algebras, so the same decomposition with arbitrary multiplicity spaces applies in the large category and in complexes.

The functors of multiplicities identify the representation category with a product of copies of $`\operatorname{Vect}_E` indexed by the finite set of irreducibles. Proposition 35.1 computes the trace of the identity as one copy of $`E` per irreducible. The characters identify this vector space with the class functions on $`\Gamma`. To check the count, the center of $`E[\Gamma]` has a basis of conjugacy-class sums, while its matrix product decomposition contributes one central coordinate per irreducible. The characters are linearly independent by the averaging projector on $`\operatorname{Hom}(V,W)` and Schur's lemma.

There is a geometric reason for class functions to occur. A fixed object of the identity functor on a groupoid in the homotopical sense consists of an object and a specified automorphism. For the one-object groupoid the possible specifications form $`\Gamma` and a change of identification conjugates them. Thus the fixed-point groupoid has conjugacy classes as isomorphism classes. Replacing the original groupoid by its single isomorphism class before taking fixed points would predict only one coordinate.

This example also explains the appearance of inverse stabilizer factors in sums. The groupoid integral of a class function is

$$`\sum_{[h]}\frac{f(h)}{|Z_\Gamma(h)|} =\frac1{|\Gamma|}\sum_{h\in\Gamma}f(h)`

by the orbit-stabilizer formula. The trace space itself consists of functions. These denominators enter when integrating the functions, a separate operation.

## The trace theorem for bundles

Write $`\mathcal C_G` for the category of ind-constructible $`E`-sheaves on $`\operatorname{Bun}_G(X)` with singular support in the automorphic global nilpotent cone, as in \[C-Tr\]. Denote the geometric Frobenius endomorphism of the bundle stack by $`\mathrm{Fr}`.

*Theorem 35.2 (automorphic trace, imported).* In this setting there is a canonical isomorphism

$$`\begin{aligned} \operatorname{Tr}(\mathrm{Fr}_*,\mathcal C_G) &\simeq \operatorname{Fun}_c\bigl( \operatorname{Bun}_G(\mathbb F_q),E\bigr). \end{aligned}`

The right side is the vector space of finitely supported functions on the isomorphism classes in the groupoid of rational bundles, placed in degree zero \[C-Tr, Main Theorem 0.2.6 and Corollary 4.1.4\].

The left side could in principle have had many nonzero cohomology groups. Its concentration is part of the assertion. The support condition on functions matters as well. For line bundles the integer degree gives infinitely many components, and the direct sum of their function spaces differs from the direct product. The theorem concerns the whole space of compactly supported automorphic functions in this unramified setting. Cuspidality has yet to be imposed.

The finite matrix calculation predicts a fixed-point answer but supplies no proof for the bundle stack. A key difficulty is that the nilpotent category has its own duality and diagonal kernel. Replacing the kernel by the identity kernel of every sheaf on the stack without checking the support condition would already change the trace problem. The proof in \[C-Tr, §§1–4\] uses the spectral action and the projector controlling nilpotent support. The further identification with a particular local term map in §§5–6 of that paper is formulated under an additional compactness hypothesis. We use the trace theorem itself, which is stated separately.

## Inserting modifications

For a finite set $`I` of moving points and a representation $`V` of $`H^I`, the Hecke functor with these labels carries an additional sheaf variable on $`X^I`. In taking a categorical trace one evaluates only the bundle factors and retains the parameter factor. In the conventions of \[C-Tr, Corollary 4.1.10\] the resulting comparison is

$$`\operatorname{Sht}_I(V)\simeq \operatorname{Tr}\bigl( \mathsf H_V\circ\mathrm{Fr}_*,\mathcal C_G\bigr).`

The output is a complex in $`\operatorname{QLisse}(X^I)`. On the left is the shtuka cohomology functor with Satake coefficients, using the pushforward and normalization of that paper.

A shtuka in the unramified picture consists of a bundle, modifications at the marked legs and an identification relating the resulting bundle to the Frobenius twist of the starting bundle. The direction of the arrows is fixed together with the Hecke convention. For a test scheme $`S`, the twist of a bundle on $`X_0\times S` is taken in the parameter variable by $`\operatorname{id}_{X_0}\times\mathrm{Frob}_S`. It does not multiply the degree on the curve by $`q`. In rank one, if the modifications tensor by $`\mathcal O(\sum_i m_ix_i)` at geometric points of degree one, then

$$`\sum_i m_i=0`

is necessary. Indeed the twist preserves the degree of the geometric fiber, while a modification of weight $`m_i` changes it by $`m_i`. Pulling back by Frobenius in the curve direction would have led to a different and erroneous constraint.

With no legs the formula gives Theorem 35.2. With two opposite legs it gives the natural setting for creating a representation together with its dual, transporting them separately and contracting. This operation will yield an arithmetic test for simultaneous monodromy.

## Problems on traces

*Exercise 35.1.* Let $`S` have three elements permuted cyclically by $`s`. Compute the trace complexes of pushforward by $`s` and by $`s^3`. Why is composing three times different from taking a tensor cube of the trace?

*Hint.* Look at the diagonal after matrix multiplication.

*Solution 35.1.* No point is fixed by $`s`, so the first trace vanishes. The cube is the identity, giving $`E^3` in degree zero. The tensor cube of the zero trace is zero. A path moving through three different indices can contribute to the diagonal of the cube without any one step having a diagonal entry. Multiplicativity under tensor products of independent systems does not give multiplicativity under composition.

*Exercise 35.2.* Compute the identity trace of the representation category for the symmetric group on three letters. Compute the integral of the indicator of the transposition class.

*Hint.* The cycle types are identity, transposition and three-cycle.

*Solution 35.2.* The class-function space has dimension three. The three irreducible characters are the trivial, sign and two-dimensional standard characters. In the stated order their values are $`(1,1,1)`, $`(1,-1,1)` and $`(2,0,-1)`. The last is obtained by removing a constant line from the permutation representation, and the three rows are linearly independent. A transposition has centralizer of order two. The integral is $`1/2`, agreeing with three transpositions divided by six group elements.

*Exercise 35.3.* For a finite set $`S` let $`K` and $`L` be matrices of complexes. Prove cyclicity of the trace for their product without choosing bases in the coefficient complexes.

*Hint.* Exchange indices and use the symmetry of complexes.

*Solution 35.3.* Proposition 35.1 gives the sum over $`(i,j)` of $`K_{ij}\otimes L_{ji}`. Exchange the factors with the graded symmetry and rename $`i,j`. The result is the sum of $`L_{ij}\otimes K_{ji}`, the trace of the reverse product. For homogeneous factors of degrees $`a,b` the exchange sign is $`(-1)^{ab}`. Omitting it could fail to commute with the tensor product differential.

*Exercise 35.4.* Take $`X_0=\mathbb P^1` and $`G=\mathbb G_m`. At geometric legs with integral weights, prove that total weight zero is sufficient for existence of a geometric shtuka in each fixed degree. Describe the freedom in the closing isomorphism before and after dividing by change of frame.

*Hint.* Every line of a fixed degree on the projective line is isomorphic to $`\mathcal O(d)`.

*Solution 35.4.* The modified line and the parameter Frobenius twist both have degree $`d`, so an isomorphism exists. Its possible choices form a torsor for $`\overline{\mathbb F}_q^\times`. A change of frame by $`b` acts on the closing scalar by $`b^{q-1}` or its inverse according to direction. This power map is surjective over the algebraic closure, so all choices are isomorphic and the stabilizer is $`\mathbb F_q^\times`. The scalar still matters in the groupoid even when it gives only one isomorphism class.

# 36. Excursions and simultaneous monodromy

Fix two matrices $`A,B` in $`\operatorname{SL}_2`. If their conjugacy classes are known separately, is the conjugacy class of $`AB` determined? Take

$$`A=\begin{pmatrix}2&0\\0&1/2\end{pmatrix}, \qquad B=A\ \text{or}\ A^{-1}.`

The two choices of $`B` are conjugate by the determinant one matrix exchanging the basis vectors up to sign. Yet the two product traces are $`17/4` and $`2`. A simultaneous test can see a relative position that separate conjugacy classes miss. In the arithmetic setting an excursion operator is built by creating several legs of a shtuka, transporting them independently and contracting the result. Its eigenvalue tests a tuple of group elements modulo a common change of frame.

## The arithmetic input

Continue with a smooth projective geometrically connected curve $`X_0/\mathbb F_q`, its function field $`F` and a split connected reductive group $`G` over the function field, using a split model on the curve. Write $`\mathbb A` for the ring of adèles of $`F`, the restricted product of the completions $`F_v` with respect to their valuation rings $`\mathcal O_v`. Set $`\mathcal O=\prod_v\mathcal O_v`. Let $`N` be a finite subscheme of $`X_0`. The level subgroup is

$$`K_N=\ker\bigl(G(\mathcal O)\longrightarrow G(\mathcal O_N)\bigr).`

For empty level this means $`G(\mathcal O)`. Write $`Z` for the center and fix a lattice $`\Lambda` in $`Z(F)\backslash Z(\mathbb A)`, a discrete subgroup with compact quotient, in the conventions of \[C-LI\]. This controls the unbounded central degree directions. Choose $`\ell\nmid q` and coefficients $`E=\overline{\mathbb Q}_\ell`, with the normalizing square root of $`q` and finite fields of definition used in \[C-LI, §1.1\].

The relevant vector space is

$$`\mathcal H=C_c^{\mathrm{cusp}} \bigl(G(F)\backslash G(\mathbb A)/K_N\Lambda,E\bigr).`

Here compact support is on the indicated quotient. Cuspidality means that for every proper parabolic with unipotent radical $`U` the constant term

$$`\int_{U(F)\backslash U(\mathbb A)}f(ug)\,du`

vanishes for every $`g`. The vanishing is independent of a nonzero scalar normalization of Haar measure. We use the finite dimensionality of this space as recalled in \[C-LI, §1.1\]. Compared with Chapter 35 we have imposed a central lattice quotient and cuspidality and allowed level structure. Even at empty level this is a different space from the one on the right of Theorem 35.2.

## Functions on tuples

Let $`H` denote the split dual group over $`E`. For a finite nonempty index set $`I`, let $`f` be a regular function on $`H^I` invariant under simultaneous left and right multiplication. This means

$$`f((ag_ib^{-1})_i)=f((g_i)_i)`

for every $`a,b\in H`. Equivalently $`f` is a function on the affine double quotient. In the following argument invariance refers to identities of regular functions, which can be checked on geometric points because these groups are smooth over the algebraically closed field.

*Proposition 36.1.* Choosing an index $`0\in I` identifies the algebra of such functions with the algebra of simultaneous conjugation invariants on $`H^{I\setminus\{0\}}`.

*Proof.* Send a tuple to the relative elements $`(g_i g_0^{-1})_{i\ne0}`. Replacing $`g_i` by $`ag_i b^{-1}` conjugates every relative element by $`a`, so pullback takes conjugation invariants to double invariants. For the reverse operation set $`g_0=1`. Simultaneous conjugation preserves this slice and is included in the original action. Restriction followed by pullback gives the original function because simultaneous right multiplication by $`g_0^{-1}` takes any tuple to the slice. The reverse composite is visibly the identity.

A one-leg double invariant is constant. With two legs one gets characters of relative elements, among other class functions. With three one can take, for a representation $`V` of $`H`,

$$`\operatorname{tr}_V(g_1g_0^{-1}g_2g_0^{-1}).`

Setting $`g_0=1` gives precisely the kind of simultaneous test at the beginning. That example concerns two selected elements. It makes no claim about how much an entire dense set of Frobenius classes determines for a particular dual group.

There is a representation-theoretic realization of $`f`. One chooses a finite-dimensional representation $`W` of $`H^I`, an invariant vector $`x` for diagonal $`H`, and an invariant covector $`\xi` for the same subgroup with

$$`f((g_i))=\langle\xi,(g_i)x\rangle.`

For completeness, let $`W` be the span of the right translates of $`f` in the coordinate ring of $`H^I`, with action $`(g\cdot h)(u)=h(ug)`. This space is finite-dimensional since the coproduct of $`f` is a finite sum of simple tensors. The vector $`x=f` is fixed by diagonal right translation. Evaluation at the identity gives a covector $`\xi` fixed under diagonal action on $`W`, because each right translate of $`f` is invariant under diagonal left translation. The coefficient identity follows by evaluating $`(g\cdot f)(1)`.

## Creating and annihilating legs

In Vincent Lafforgue's construction the relevant cohomology spaces $`\mathcal H_{I,W}` arise from shtukas with legs indexed by $`I` and coefficient given by geometric Satake. One uses the Hecke-finite part in the construction of \[C-LI, §§3–4\]. They have three features needed here. They are functorial in $`W`, admit compatible coalescence isomorphisms for maps of index sets, and carry an action of the product of the absolute Galois groups, one for each leg. The latter comes from partial Frobenius operations and a form of Drinfeld's lemma. These assertions involve substantive geometry and continuity. Arbitrary cohomology of a product does not automatically carry the package.

When all legs coalesce, the representation $`W` restricts to the diagonal subgroup. The vector $`x` gives a morphism from the trivial representation into this restriction, and $`\xi` gives a morphism back. The no-leg cohomology with trivial label identifies with $`\mathcal H`. Functoriality and coalescence therefore give creation and annihilation maps

$$`\mathcal H\xrightarrow{\mathcal C_x} \mathcal H_{I,W} \xrightarrow{\mathcal A_\xi}\mathcal H.`

Write $`\Gamma_F=\operatorname{Gal}(\overline F/F)`. Insert the action of $`(\gamma_i)\in\Gamma_F^I` between these maps. The resulting operator is

$$`S_{I,f,(\gamma_i)} =\mathcal A_\xi\circ(\gamma_i)\circ\mathcal C_x.`

One must prove independence from the chosen coefficient presentation of $`f`. In this construction the independence and commutation of the operators follow from the functorial and coalescence identities proved in \[C-L, C-LI\]. The restriction of the independent transport to a common diagonal action is what makes the diagonal invariance of $`x,\xi` relevant.

Here is the two-leg calculation in pure representation theory. Put $`W=V\boxtimes V^\vee` and identify it with $`\operatorname{End}(V)`. Take the identity as $`x` and trace as $`\xi`. Acting on a matrix by $`(g_1,g_2)` gives

$$`M\longmapsto V(g_1)M V(g_2)^{-1}.`

The resulting function is the character of $`g_1g_2^{-1}` in $`V`. A common left multiplier conjugates this matrix, and a common right multiplier cancels. The geometric analogue with one Frobenius insertion and one identity recovers a normalized unramified Hecke operator. The required comparison uses the geometry of creation and annihilation, as in \[C-LI, §9\].

## Generalized eigenvalues

*Theorem 36.2 (V. Lafforgue, imported).* In the split function-field setting just specified, the excursion operators generate a commutative subalgebra $`\mathcal B` of the endomorphisms of $`\mathcal H` commuting with the level Hecke algebra. There is a canonical decomposition into Hecke modules

$$`\mathcal H=\bigoplus_\sigma\mathcal H_\sigma`

indexed by occurring $`H(E)`-conjugacy classes of continuous semisimple parameters $`\sigma:\Gamma_F\to H(E)` defined over a finite extension of $`\mathbb Q_\ell` and unramified outside $`N`. The character of $`\mathcal B` on the generalized eigenspace indexed by $`\sigma` is given by

$$`\nu_\sigma(S_{I,f,(\gamma_i)}) =f((\sigma(\gamma_i))_i).`

At a place $`v` outside $`N`, the Hecke operator attached by normalized Satake to $`V` acts there by the scalar $`\operatorname{tr}_V(\sigma(\operatorname{Frob}_v))`, with Frobenius and Satake normalized together as in \[C-LI, Theorem 1.1\]. See \[C-L\] for the full construction.

Semisimplicity for a reductive group here means complete reducibility of the image. Whenever the image lies in a parabolic, it lies in a Levi of that parabolic. For a general nonsplit group the parameter takes values in an L-group with an additional projection condition. The split hypothesis allowed us to omit it entirely.

The linear algebra of the decomposition is worth isolating. A finite-dimensional commutative $`E`-algebra $`\mathcal B` acting on a finite-dimensional space has finitely many maximal ideals $`\mathfrak m_i`, with residue fields $`E`. Its radical $`J` is nilpotent. Indeed the sequence of powers stabilizes and Nakayama applied to the stable finite module gives zero. Choose $`r` with $`J^r=0`. Distinct maximal ideals are comaximal, as are their $`r`-th powers by expanding $`(a+b)^{2r-1}` for $`a+b=1`. Hence

$$`\bigcap_i\mathfrak m_i^r =\prod_i\mathfrak m_i^r=J^r=0.`

The Chinese remainder theorem supplies orthogonal idempotents summing to one. Their images are precisely the subspaces killed by the corresponding ideal powers. Every operator commuting with $`\mathcal B` preserves them. This proves the generalized eigenspace decomposition indexed by algebra characters. It leaves the hard step of reconstructing an actual continuous semisimple Galois parameter from a character of these simultaneous invariants. That step is included in Theorem 36.2.

The adjective *generalized* cannot be dropped on the strength of commutativity alone. The algebra $`E[u]/(u^2)` acting on itself has one character. Its generalized eigenspace is two-dimensional and its eigenspace for the character is the line $`Eu`. In Theorem 36.2 the scalar assertion for unramified Hecke operators uses specific geometry and representation theory. It does not follow merely from commutativity of the larger excursion algebra.

## A research comparison in positive characteristic

We can now separate three assertions that have similar vocabulary. Theorem 35.2 computes a categorical trace and gives a space of functions. Theorem 36.2 assigns arithmetic parameters to generalized eigenspaces of a cuspidal space. A restricted geometric equivalence over $`\overline{\mathbb F}_q` compares entire sheaf categories before the arithmetic trace. The output of any one of these assertions is not the input required for an immediate formal proof of the other two.

For the last assertion, the precise component question is particularly instructive. In the setting of \[C-GR, Main Theorem 1.3.9\], Gaitsgory and Raskin obtain an equivalence with nilpotent ind-coherent sheaves on a union of connected components of the restricted stack. They obtain all components for $`\operatorname{GL}_n` under the hypotheses of that theorem. Their Conjecture 1.3.10 asks for equality of the union with the full restricted stack in general.

A subsequent preprint \[C-PC, §1\] reports full support under the four characteristic conditions stated in Chapter 35 for the finite-field descent setting used here. For an arbitrary algebraically closed base of positive characteristic it additionally assumes that $`p` is very good for $`G` and does not divide the order of its Weyl group. This is a report of the stated preprint result. Neither the trace theorem nor the excursion argument above is being used to certify that proof.

The test for a missing component is different from a test for a missing point. By Theorem 34.2 a component can contain a split system and an entire family of its extensions. Nonvanishing somewhere on such a component can suffice to detect its inclusion in a union of components. It says much less about the geometry of individual objects over its singular directions. This is why a support theorem formulated using components and a multiplicity theorem formulated using the fiber at an irreducible parameter address different questions.

## Problems on arithmetic parameters

*Exercise 36.1.* Let $`H=\mathbb G_m`. Describe a basis of the double-invariant functions on $`H^I`. Compare the resulting condition on exponents with the degree constraint for line shtukas.

*Hint.* Compute the scaling factor on a Laurent monomial.

*Solution 36.1.* The monomial $`\prod_i g_i^{m_i}` acquires the scalar $`(a/b)^{\sum_i m_i}` under simultaneous left and right multiplication. Laurent monomials form a basis and the character decomposition is direct, so the invariant basis consists of those with total exponent zero. These are exactly the weights for which modifications at geometric legs have total degree change zero. The two derivations use diagonal invariance on one side and the existence of a closing isomorphism on the other.

*Exercise 36.2.* For $`H=\operatorname{SL}_2` prove

$$`\operatorname{tr}(AB)+\operatorname{tr}(AB^{-1}) =\operatorname{tr}(A)\operatorname{tr}(B).`

Turn it into an identity of three-leg double invariants and check the opening example.

*Hint.* Use Cayley–Hamilton for $`B` and insert the relative elements of Proposition 36.1.

*Solution 36.2.* The equation $`B^2-\operatorname{tr}(B)B+I=0` gives $`B+B^{-1}=\operatorname{tr}(B)I`. Multiply by $`A` and take traces. Substitute $`A=g_1g_0^{-1}` and $`B=g_2g_0^{-1}` to obtain double-invariant functions on triples. In the opening example the two terms on the left are $`17/4` and $`2` in one order or the other. Their sum $`25/4` equals $`(5/2)^2`.

*Exercise 36.3.* Let a single endomorphism $`T` have minimal polynomial $`(x-1)^2(x+1)` over $`E`. Construct the idempotent on its generalized $`1`-space as a polynomial in $`T` and verify the formula.

*Hint.* First find the idempotent that is one modulo $`x+1` and zero modulo $`(x-1)^2`.

*Solution 36.3.* The polynomial $`(x-1)^2/4` has the required residues for the $`-1` summand. Subtract it from one to get $`e(x)=1-(x-1)^2/4`. The polynomial $`e^2-e` vanishes modulo each coprime factor and hence modulo their product, so $`e(T)` is idempotent. Its image is killed by $`(T-I)^2` since $`(x-1)^2e(x)` is divisible by the minimal polynomial. On every vector killed by $`(T-I)^2` it acts as the identity, proving the image claim.

*Exercise 36.4.* Suppose two continuous two-dimensional representations of a group have the same diagonal characters in upper triangular bases and different extension classes. Show that all tests by regular functions invariant under simultaneous conjugation of finitely many images agree. What is lost when one passes to semisimple parameters?

*Hint.* Use one diagonal conjugation for every matrix in the tuple and let its parameter tend algebraically to zero.

*Solution 36.4.* Conjugating by $`\operatorname{diag}(t,1)` multiplies all upper right entries by $`t` and fixes the diagonal entries. The tuple extends regularly to $`t=0` in the product of general linear groups, since all determinants remain nonzero. An invariant function is constant along the punctured parameter line and therefore has the same value on the limiting diagonal tuple. Both representations have that tuple as limit. Proposition 36.1 gives the same conclusion for double invariants after forming relative elements. The arithmetic parameter remembers the semisimple representation. The extension class, which the family in Chapter 13 and the restricted stack in Chapter 34 can retain, has disappeared.
-/

namespace X4.Curves

/-!
# 37. Divisor calculations

## A local coefficient and a list of moves

Chapters 1 and 4 use signed coefficients at points.
We allow every integer function on a type of points.
All the changes below have finite support because they
come from finite lists. The starting function itself
may have infinite support. No quotient by principal
divisors is built into this calculation.
-/

abbrev Coeff (X : Type) := X → Int

variable {X : Type}

section

variable [DecidableEq X]

def step (d : Coeff X) (x : X) : Coeff X :=
  fun z => if z = x then d z + 1 else d z

def back (d : Coeff X) (x : X) : Coeff X :=
  fun z => if z = x then d z - 1 else d z

theorem back_step (d : Coeff X) (x : X) :
    back (step d x) x = d := by
  funext z
  by_cases h : z = x <;> simp [back, step, h]

theorem step_back (d : Coeff X) (x : X) :
    step (back d x) x = d := by
  funext z
  by_cases h : z = x <;> simp [back, step, h]

theorem commute (d : Coeff X) (x y : X) :
    step (step d x) y = step (step d y) x := by
  funext z
  simp only [step]
  split <;> split <;> rfl

def moves (d : Coeff X) : List X → Coeff X
  | [] => d
  | x :: xs => step (moves d xs) x

theorem moves_append (d : Coeff X) (xs ys : List X) :
    moves d (xs ++ ys) = moves (moves d ys) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append,
      moves, ih]

theorem multiplicity (d : Coeff X) (z : X)
    (xs : List X) :
    moves d xs z = d z + (xs.count z : Int) := by
  induction xs with
  | nil => simp [moves]
  | cons x xs ih =>
    by_cases h : x = z
    · subst x
      simp [moves, step, ih,
        Int.add_assoc]
    · simp [moves, step, Ne.symm h,
        List.count_cons_of_ne h, ih]

theorem perm_moves (d : Coeff X) {xs ys : List X}
    (p : xs.Perm ys) : moves d xs = moves d ys := by
  funext z
  rw [multiplicity, multiplicity, p.count_eq z]

/-!
## Iterating an eigenrelation

Assume the one-point relation of Proposition 4.1
on coefficients. The proof of its finite-list version
only uses associativity and a left unit in the scalar
system. The list product is ordered like the nested
translations, with the first entry acting outermost.
Commuting moves then gives equality on the values of
the function even without assuming scalar commutativity.
-/

variable {R : Type} [Mul R] [One R]

def weight (c : X → R) : List X → R
  | [] => 1
  | x :: xs => c x * weight c xs

def Eigen (f : Coeff X → R) (c : X → R) : Prop :=
  ∀ d x, f (step d x) = c x * f d

theorem eigen_moves (f : Coeff X → R) (c : X → R)
    (unit : ∀ a : R, 1 * a = a)
    (assoc : ∀ a b c : R, a * b * c = a * (b * c))
    (h : Eigen f c) (d : Coeff X) (xs : List X) :
    f (moves d xs) = weight c xs * f d := by
  induction xs with
  | nil => exact (unit (f d)).symm
  | cons x xs ih =>
    rw [moves, h, ih, weight, assoc]

theorem perm_weight (f : Coeff X → R) (c : X → R)
    (unit : ∀ a : R, 1 * a = a)
    (assoc : ∀ a b c : R, a * b * c = a * (b * c))
    (h : Eigen f c) (d : Coeff X) {xs ys : List X}
    (p : xs.Perm ys) :
    weight c xs * f d = weight c ys * f d := by
  rw [← eigen_moves f c unit assoc h,
      ← eigen_moves f c unit assoc h, perm_moves d p]

end

/-!
## Norm on a pair of sheets

Model the part of Lemma 27.1 over a split unramified
fiber by two labels, false and true. Tensor product
of divisor lines is represented by adding coefficients.
The norm adds the two coefficients in each fiber.
This model has no branch points. It tests the identities
on divisors without claiming descent to Picard groups
or connectedness of the Prym variety.
-/

def combine (d e : Coeff X) : Coeff X :=
  fun x => d x + e x

def pull (d : Coeff X) : Coeff (X × Bool) :=
  fun y => d y.1

def deck (a : Coeff (X × Bool)) : Coeff (X × Bool) :=
  fun y => a (y.1, !y.2)

def norm (a : Coeff (X × Bool)) : Coeff X :=
  fun x => a (x, false) + a (x, true)

theorem deck_twice (a : Coeff (X × Bool)) :
    deck (deck a) = a := by
  funext y
  simp [deck]

theorem norm_combine (a b : Coeff (X × Bool)) :
    norm (combine a b) = combine (norm a) (norm b) := by
  funext x
  simp only [norm, combine]
  omega

theorem norm_deck (a : Coeff (X × Bool)) :
    norm (deck a) = norm a := by
  funext x
  exact Int.add_comm _ _

theorem norm_pull (d : Coeff X) :
    norm (pull d) = combine d d := by
  rfl

theorem pull_norm (a : Coeff (X × Bool)) :
    pull (norm a) = combine a (deck a) := by
  funext y
  obtain ⟨x, b⟩ := y
  cases b with
  | false => rfl
  | true => exact Int.add_comm _ _

theorem norm_kernel (a : Coeff (X × Bool)) :
    norm a = (fun _ => 0) ↔
      ∀ x, a (x, true) = -a (x, false) := by
  constructor
  · intro h x
    have hx := congrFun h x
    simp only [norm] at hx
    omega
  · intro h
    funext x
    simp only [norm, h x]
    omega

theorem norm_step [DecidableEq X]
    (a : Coeff (X × Bool)) (x : X) (b : Bool) :
    norm (step a (x, b)) = step (norm a) x := by
  funext z
  by_cases h : z = x
  · subst z
    cases b <;> simp [norm, step] <;> omega
  · simp [norm, step, h]

end X4.Curves

namespace X4.Hecke

/-!
# 38. Rank two positions and Gaussian coefficients

## Two elementary divisors

Use a pair of integers for pole orders. A dominant pair
lists the larger order first. Its sum gives the degree
change and its difference gives the orbit dimension
in Chapter 8. The definitions below also accept an
unsorted pair. Only assertions that require dominance
impose that hypothesis.

These calculations start with the elementary divisors.
The classification of lattices and the geometric
closure theorem remain inputs from the text.
-/

abbrev Position := Int × Int

def degree (p : Position) := p.1 + p.2

def gap (p : Position) := p.1 - p.2

def dominant (p : Position) := p.2 ≤ p.1

def twist (k : Int) (p : Position) : Position :=
  (p.1 + k, p.2 + k)

def below (u v : Position) : Prop :=
  degree u = degree v ∧ u.1 ≤ v.1

theorem twist_degree (k : Int) (p : Position) :
    degree (twist k p) = degree p + 2 * k := by
  simp only [degree, twist]
  omega

theorem twist_gap (k : Int) (p : Position) :
    gap (twist k p) = gap p := by
  simp only [gap, twist]
  omega

theorem twist_order (k : Int) (u v : Position) :
    below (twist k u) (twist k v) ↔ below u v := by
  simp only [below, degree, twist]
  omega

theorem gap_parity (p : Position) :
    gap p % 2 = degree p % 2 := by
  unfold gap degree
  omega

theorem position_unique (u v : Position)
    (hd : degree u = degree v) (hg : gap u = gap v) :
    u = v := by
  unfold degree at hd
  unfold gap at hg
  apply Prod.ext <;> omega

theorem order_by_gap (u v : Position) :
    below u v ↔ degree u = degree v ∧ gap u ≤ gap v := by
  unfold below degree gap
  omega

/-!
## A degeneration and all its iterates

A single transfer in Theorem 8.3 lowers the larger
entry and raises the smaller one. We package any
number of such transfers into one map and characterize
the entire rank two interval by its integer parameter.
The upper bound prevents a transfer from passing the
diagonal.
-/

def move (k : Int) (p : Position) : Position :=
  (p.1 - k, p.2 + k)

theorem move_degree (p : Position) (k : Int) :
    degree (move k p) = degree p := by
  simp only [degree, move]
  omega

theorem move_gap (p : Position) (k : Int) :
    gap (move k p) = gap p - 2 * k := by
  simp only [gap, move]
  omega

theorem move_dominant (p : Position) (k : Int) :
    dominant (move k p) ↔ 2 * k ≤ gap p := by
  simp only [dominant, move, gap]
  omega

theorem closure_interval (u v : Position) :
    dominant u ∧ below u v ↔
      ∃ k : Int, 0 ≤ k ∧ 2 * k ≤ gap v ∧
        u = move k v := by
  constructor
  · intro h
    refine ⟨v.1 - u.1, ?_, ?_, ?_⟩
    all_goals
      simp only [dominant, below, degree, gap, move] at *
    · omega
    · omega
    · apply Prod.ext <;> simp only <;> omega
  · rintro ⟨k, h, hk, rfl⟩
    refine ⟨(move_dominant v k).mpr hk, ?_⟩
    exact ⟨move_degree v k, by simp only [move]; omega⟩

theorem balanced_endpoint (p : Position)
    (hp : dominant p) :
    let u := move (gap p / 2) p
    dominant u ∧ below u p ∧ gap u ≤ 1 := by
  simp only [dominant, below, degree, gap, move] at *
  omega

/-!
## Counting planes by a hyperplane

The recurrence of Exercise 7.3 separates planes lying in
the hyperplane from those meeting it in codimension one.
The variable q is a natural number here, so the identities
can also be tested at one. Only the finite field
interpretation requires a prime power. Truncated
subtraction in the exponent is harmless outside the
triangle because both terms there vanish.
-/

def gaussian (q : Nat) : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 =>
    gaussian q n (r + 1) + q ^ (n - r) * gaussian q n r

theorem above_triangle (q n r : Nat) (h : n < r) :
    gaussian q n r = 0 := by
  induction n generalizing r with
  | zero =>
    cases r with
    | zero => omega
    | succ => rfl
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r =>
      rw [gaussian, ih (r + 1) (by omega),
          ih r (by omega), Nat.mul_zero, Nat.add_zero]

theorem whole_space (q n : Nat) :
    gaussian q n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [gaussian, above_triangle q n (n+1) (by omega)]
    simp [ih]

theorem count_lines (q : Nat) :
    gaussian q 3 1 = 1 + q + q^2 := by
  simp [gaussian]

theorem count_planes (q : Nat) :
    gaussian q 4 2 = (1 + q^2) * (1 + q + q^2) := by
  simp [gaussian]
  grind

end X4.Hecke

namespace X4.Adjunction

/-!
# 39. Adjunctions and their inverses

## A test for invertibility

We formalize the decisive implication of Proposition 22.1 for ordinary categories. We write composition in path order. The proof constructs an inverse for the image of the counit before applying conservativity. No fact about the Langlands functor itself is assumed here.
-/

structure Cat where
  Obj : Type
  Hom : Obj → Obj → Type
  id : (x : Obj) → Hom x x
  comp : {x y z : Obj} → Hom x y → Hom y z → Hom x z
  left : ∀ {x y} (f : Hom x y), comp (id x) f = f
  right : ∀ {x y} (f : Hom x y), comp f (id y) = f
  assoc : ∀ {x y z w} (f : Hom x y)
    (g : Hom y z) (h : Hom z w),
    comp (comp f g) h = comp f (comp g h)

def Iso (C : Cat) {x y : C.Obj} (f : C.Hom x y) :=
  ∃ g : C.Hom y x,
    C.comp f g = C.id x ∧ C.comp g f = C.id y

theorem inverse_unique (C : Cat) {x y : C.Obj}
    (f : C.Hom x y) (g h : C.Hom y x)
    (l : C.comp g f = C.id y)
    (r : C.comp f h = C.id x) : g = h := by
  calc
    g = C.comp g (C.id x) := (C.right g).symm
    _ = C.comp g (C.comp f h) := by rw [r]
    _ = C.comp (C.comp g f) h := (C.assoc g f h).symm
    _ = h := by rw [l, C.left]

theorem iso_partner (C : Cat) {x y : C.Obj}
    (f : C.Hom x y) (g : C.Hom y x)
    (hf : Iso C f) (h : C.comp f g = C.id x) :
    Iso C g := by
  obtain ⟨k, _, hk⟩ := hf
  have e := inverse_unique C f k g hk h
  subst k
  exact ⟨f, hk, h⟩

structure Fun (C D : Cat) where
  obj : C.Obj → D.Obj
  map : {x y : C.Obj} → C.Hom x y → D.Hom (obj x) (obj y)
  ids : ∀ x, map (C.id x) = D.id (obj x)
  mult : ∀ {x y z} (f : C.Hom x y) (g : C.Hom y z),
    map (C.comp f g) = D.comp (map f) (map g)

variable {C D : Cat}

def Reflects (L : Fun D C) :=
  ∀ {x y} (f : D.Hom x y), Iso C (L.map f) → Iso D f

theorem map_iso (F : Fun C D) {x y}
    (f : C.Hom x y) (h : Iso C f) :
    Iso D (F.map f) := by
  obtain ⟨g, l, r⟩ := h
  refine ⟨F.map g, ?_, ?_⟩
  · rw [← F.mult, l, F.ids]
  · rw [← F.mult, r, F.ids]

/-!
The structure records both naturality squares and both triangle identities. One can now test the direction of each map by its type. The unit is a morphism in the source of the left adjoint.
-/

structure Adj (F : Fun C D) (L : Fun D C) where
  unit : ∀ x, C.Hom x (L.obj (F.obj x))
  counit : ∀ y, D.Hom (F.obj (L.obj y)) y
  un : ∀ {x y} (f : C.Hom x y),
    C.comp f (unit y) =
    C.comp (unit x) (L.map (F.map f))
  cn : ∀ {x y} (f : D.Hom x y),
    D.comp (F.map (L.map f)) (counit y) =
    D.comp (counit x) f
  triL : ∀ y, C.comp (unit (L.obj y))
    (L.map (counit y)) = C.id (L.obj y)
  triF : ∀ x, D.comp (F.map (unit x))
    (counit (F.obj x)) = D.id (F.obj x)

variable {F : Fun C D} {L : Fun D C}

theorem counit_iso (adj : Adj F L)
    (faith : Reflects L)
    (h : ∀ x, Iso C (adj.unit x)) (y : D.Obj) :
    Iso D (adj.counit y) := by
  apply faith
  exact iso_partner C _ _ (h (L.obj y)) (adj.triL y)

theorem unit_iso (adj : Adj F L)
    (faith : Reflects F)
    (h : ∀ y, Iso D (adj.counit y)) (x : C.Obj) :
    Iso C (adj.unit x) := by
  apply faith
  obtain ⟨g, l, r⟩ := h (F.obj x)
  have e := inverse_unique D _ _ _ (adj.triF x) l
  rw [e]
  exact ⟨_, r, l⟩

/-!
The last proof is the dual test in Exercise 22.1. Naturality is part of the input while the componentwise calculation needs just one triangle. The difficult application is to produce a conservative functor and establish the unit comparison. Chapters 21–24 locate the geometric results used for those steps.

## Checking the two transposes

If we claim an adjunction we should be able to transport a morphism across it in either direction and recover the original morphism. These calculations use naturality in an essential way.
-/

def transpose (adj : Adj F L) {x y}
    (f : D.Hom (F.obj x) y) : C.Hom x (L.obj y) :=
  C.comp (adj.unit x) (L.map f)

def untranspose (adj : Adj F L) {x y}
    (g : C.Hom x (L.obj y)) : D.Hom (F.obj x) y :=
  D.comp (F.map g) (adj.counit y)

theorem recover_left (adj : Adj F L) {x y}
    (f : D.Hom (F.obj x) y) :
    untranspose adj (transpose adj f) = f := by
  unfold untranspose transpose
  rw [F.mult, D.assoc, adj.cn, ← D.assoc,
    adj.triF, D.left]

theorem recover_right (adj : Adj F L) {x y}
    (g : C.Hom x (L.obj y)) :
    transpose adj (untranspose adj g) = g := by
  unfold untranspose transpose
  rw [L.mult, ← C.assoc, ← adj.un, C.assoc,
    adj.triL, C.right]

end X4.Adjunction

/-!
# Source guide

\[A-Curves\] The Stacks Project Authors. Algebraic Curves. Sections on linear series, duality and Riemann–Roch, especially Lemma 0BS6. [Source](https://stacks.math.columbia.edu/download/curves.pdf)

\[A-Pic\] The Stacks Project Authors. Picard Schemes of Curves. Moduli of divisors and construction of the Picard scheme. [Source](https://stacks.math.columbia.edu/download/pic.pdf)

\[A-Wang\] Jonathan Wang. The moduli stack of G-bundles. Algebraicity and Proposition 6.0.18 on smoothness. [Source](https://arxiv.org/abs/1104.4828)

\[A-Sun\] Shenghao Sun. L-series of Artin stacks over finite fields. Theorem 4.2 and Example 7.1. [Source](https://arxiv.org/abs/1008.3689)

\[A-CR\] Clifton Cunningham and David Roe. From the function-sheaf dictionary to quasicharacters of p-adic tori. Section 1 on the Lang isogeny and descent. [Source](https://arxiv.org/abs/1310.2988)

\[A-Frenkel\] Edward Frenkel. Lectures on the Langlands Program and Conformal Field Theory. Sections 3 and 4, especially §4.1 on Deligne’s construction. [Source](https://arxiv.org/abs/hep-th/0512172)

\[A-Laumon\] Gérard Laumon. Transformation de Fourier généralisée. Théorème 3.2.1 and Corollaire 3.2.5. [Source](https://arxiv.org/abs/alg-geom/9603004)

\[A-Rothstein\] Mitchell Rothstein. Sheaves with connection on abelian varieties. Theorem 6.2. [Source](https://arxiv.org/abs/alg-geom/9602023)

\[A-Schnell\] Christian Schnell. Holonomic D-modules on abelian varieties. Section 10, especially formula (10.2) and Theorems 10.3 and 10.5. [Source](https://arxiv.org/abs/1307.1937)

\[A-Hitchin\] Nigel Hitchin. Stable bundles and integrable systems. Duke Mathematical Journal 54 (1987), 91–114. [Source](https://doi.org/10.1215/S0012-7094-87-05408-1)

\[A-BNR\] Arnaud Beauville, M. S. Narasimhan and S. Ramanan. Spectral curves and the generalised theta divisor. Journal für die reine und angewandte Mathematik 398 (1989), 169–179. [Source](https://doi.org/10.1515/crll.1989.398.169)

\[A-HT\] Tamás Hausel and Michael Thaddeus. Mirror symmetry, Langlands duality, and the Hitchin system. Duality of Hitchin fibers for special and projective linear groups. [Source](https://arxiv.org/abs/math/0205236)

\[A-GO\] Peter B. Gothen and André G. Oliveira. The singular fibre of the Hitchin map. Sections 4–6, especially Theorem 6.1. [Source](https://arxiv.org/abs/1012.5541)

\[A-FHHO\] Emilio Franco, Robert Hanson, Johannes Horn and André Oliveira. Fourier-Mukai transforms and normalisation of nodal curves. Section 3 on parabolic modules. [Source](https://arxiv.org/abs/2405.11860)

\[A-Arinkin\] Dima Arinkin. Autoduality of compactified Jacobians for curves with plane singularities. Theorems A and C. [Source](https://arxiv.org/abs/1001.3868)

\[B-FGV\] E. Frenkel, D. Gaitsgory and K. Vilonen. On the geometric Langlands conjecture. §1, especially (1.2)–(1.4) and Proposition 1.5. [Source](https://arxiv.org/abs/math/0012255)

\[B-Z\] X. Zhu. An introduction to affine Grassmannians and the geometric Satake equivalence. §§1–3, 5.1–5.3 and 5.5. [Source](https://arxiv.org/abs/1603.05593)

\[B-MV\] I. Mirković and K. Vilonen. Geometric Langlands duality and representations of algebraic groups over commutative rings. §§3–7, especially Theorems 3.5 and 7.3. [Source](https://arxiv.org/abs/math/0401222)

\[B-DM\] M. A. de Cataldo and L. Migliorini. The Decomposition Theorem and the topology of algebraic maps. §§2 and 4.2, especially Theorem 4.2.7. [Source](https://arxiv.org/abs/0712.0349)

\[B-LR\] F. Loray and V. Ramírez. A Map Between Moduli Spaces of Connections. SIGMA 16 (2020), 125, pp. 6–8. [Source](https://sigma-journal.com/2020/125/)

\[B-PR\] G. Pappas and M. Rapoport. Twisted loop groups and their affine flag varieties. §§8–9. [Source](https://arxiv.org/abs/math/0607130)

\[B-G\] D. Gaitsgory. Construction of central elements in the affine Hecke algebra via nearby cycles. §1.2, Theorems 1–2 and the example in §1.2.3, and §§2–5. [Source](https://arxiv.org/abs/math/9912074)

\[C-AG\] D. Arinkin and D. Gaitsgory. Singular support of coherent sheaves, and the geometric Langlands conjecture. §§2–4, 8, 10–13. [Source](https://arxiv.org/abs/1201.6343)

\[C-RH\] P. Deligne. Équations différentielles à points singuliers réguliers. Lecture Notes in Mathematics 163, Chapters I–II. [Source](https://doi.org/10.1007/BFb0061194)

\[C-PTVV\] T. Pantev, B. Toën, M. Vaquié and G. Vezzosi. Shifted symplectic structures. §2, especially Corollary 2.6. [Source](https://arxiv.org/abs/1111.3209)

\[C-IC\] D. Gaitsgory. Ind-coherent sheaves. §§1–2, 10–11. [Source](https://arxiv.org/abs/1105.4857)

\[C-I\] D. Gaitsgory and S. Raskin. Proof of the geometric Langlands conjecture I. Construction of the functor. §§0–2, 5–6. [Source](https://arxiv.org/abs/2405.03599)

\[C-V\] D. Gaitsgory and S. Raskin. Proof of the geometric Langlands conjecture V. The multiplicity one theorem. §§0–1, 8. [Source](https://arxiv.org/abs/2409.09856)

\[C-Outline\] D. Gaitsgory. Outline of the proof of the geometric Langlands conjecture for GL(2). §4, especially Corollary 4.5.5. [Source](https://arxiv.org/abs/1302.2506)

\[C-BN\] D. Ben-Zvi and D. Nadler. Betti geometric Langlands. Formulation and motivation. [Source](https://arxiv.org/abs/1606.08523)

\[C-NY\] D. Nadler and Z. Yun. Spectral action in Betti geometric Langlands. Theorems 1.2.1 and 1.3.1. [Source](https://arxiv.org/abs/1611.04078)

\[C-R\] D. Arinkin, D. Gaitsgory, D. Kazhdan, S. Raskin, N. Rozenblyum and Y. Varshavsky. The stack of local systems with restricted variation and geometric Langlands theory with nilpotent singular support. §§1, 3, 14, 16, 18, 21. [Source](https://arxiv.org/abs/2010.01906)

\[C-GR\] D. Gaitsgory and S. Raskin. Geometric Langlands in positive characteristic from characteristic zero. §1.3. [Source](https://arxiv.org/abs/2508.02237)

\[C-PC\] OpenAI. The Restricted Geometric Langlands Equivalence in Positive Characteristic. Preprint of 24 September 2026, §1. [Source](https://github.com/openai/math/tree/main/preprints/The-Restricted-Geometric-Langlands-Equivalence-in-Positive-Characteristic-September-24-2026)

\[C-Tr\] D. Arinkin, D. Gaitsgory, D. Kazhdan, S. Raskin, N. Rozenblyum and Y. Varshavsky. Automorphic functions as the trace of Frobenius. §§0.2–0.3, 4.1. [Source](https://arxiv.org/abs/2102.07906)

\[C-L\] V. Lafforgue. Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale. §§1–5, 12. [Source](https://arxiv.org/abs/1209.5352)

\[C-LI\] V. Lafforgue. Introduction to chtoucas for reductive groups and to the global Langlands parameterization. Theorem 1.1, §§3–6, 9. [Source](https://arxiv.org/abs/1404.6416)

\[D-I\] Dennis Gaitsgory and Sam Raskin. Proof of the geometric Langlands conjecture I. Construction of the functor. §§1–3. [Source](https://people.mpim-bonn.mpg.de/gaitsgde/GLC/functor.pdf)

\[D-II\] D. Arinkin, D. Beraldo, L. Chen, J. Færgeman, D. Gaitsgory, K. Lin, S. Raskin and N. Rozenblyum. Proof of the geometric Langlands conjecture II. Kac-Moody localization and the FLE. Introduction, §§6 and 15. [Source](https://people.mpim-bonn.mpg.de/gaitsgde/GLC/Loc.pdf)

\[D-III\] Justin Campbell, Lin Chen, Dennis Gaitsgory and Sam Raskin. Proof of the geometric Langlands conjecture III. Compatibility with parabolic induction. §§14–17. [Source](https://people.mpim-bonn.mpg.de/gaitsgde/GLC/Eis.pdf)

\[D-IV\] D. Arinkin, D. Beraldo, L. Chen, J. Færgeman, D. Gaitsgory, K. Lin, S. Raskin and N. Rozenblyum. Proof of the geometric Langlands conjecture IV. Ambidexterity. §§1–4. [Source](https://people.mpim-bonn.mpg.de/gaitsgde/GLC/ambidex.pdf)

\[D-V\] Dennis Gaitsgory and Sam Raskin. Proof of the geometric Langlands conjecture V. The multiplicity one theorem. §§1–8. [Source](https://people.mpim-bonn.mpg.de/gaitsgde/GLC/multone.pdf)

# Subject index

Entries give chapter and section in reading order. In the print edition, the links give page numbers.

Abel map · 1.4, 5.2

adjunction · 19.4, 22.1, 39.1

affine flag · 31.1, 32.1

affine Grassmannian · 8.1, 11.2

affine Weyl group · 31.3

algebra of the monad · 22.1, 23.4

ambidexterity · 22.3

apparent singularity · 20.3

arithmetic parameters · 36.1

automorphisms of bundles · 2.1, 3.2

averaging · 12.5, 19.1

Betti comparison · 33.5, 34.5

Borel reduction · 19.2, 20.2, 21.1

branch point · 26.4, 27.2

central character · 24.1

central extension · 20.4

central sheaf · 32.3

character sheaf · 4.2, 4.3

characteristic polynomial · 25.2, 26.1

closed support · 21.4, 22.2, 23.3

coarse Langlands functor · 19.4, 19.5

cocharacter · 9.1, 19.2

Cohen–Macaulay condition · 23.1, 23.2

collision of legs · 5.1, 11.3, 32.2

compact generation · 15.1, 19.5, 34.6

compactified Jacobian · 28.3, 28.7

component group · 8.3, 24.1

connection · 6.2, 13.1, 29.1

constant term · 21.2, 21.3

convolution · 10.1, 31.4

cotangent stack · 2.3, 25.1, 30.5

critical level · 20.4

cuspidal subcategory · 21.4, 22.3

cyclic vector · 20.1

deformation complex · 2.2, 14.1

degree of a bundle · 1.1, 13.1, 26.3

descent · 5.2, 13.2

determinant · 7.1, 12.4, 27.1

differential module · 20.1

dimension formula · 2.3, 8.4, 14.2

divisor · 1.1, 37.1

dominance order · 8.3, 38.2

double coset · 3.1

dual group · 9.1, 11.6

dual numbers · 2.2, 15.1

eigenobject, underlying · 18.5

Eisenstein series · 21.2, 21.4

elementary modification · 2.4, 7.1, 30.2

equivariance · 8.1, 11.1

étale cover · 4.2, 22.4, 24.1

Euler characteristic · 1.2, 14.2

excursion operator · 36.2, 36.3

extension of sections · 23.2, 23.3

factorization · 7.5, 11.2, 17.2

finite monodromy · 22.4, 24.1

flat line · 6.1, 6.3

Fourier transform · 6.2, 24.1, 28.7

Frobenius · 3.4, 4.2, 35.5

fundamental local equivalence · 20.4

fusion · 11.2, 11.3

Gaussian binomial · 7.7, 38.3

generic oper · 20.5, 24.4

geometric Satake · 11.1

global nilpotent cone · 16.5, 33.2

groupoid cardinality · 3.2

half twist · 17.1, 19.3

Hecke correspondence · 3.3, 7.4

Hecke eigenobject · 12.3, 17.5, 18.5

Higgs field · 25.1, 26.2

Hitchin base · 25.2, 25.4

horizontal endomorphism · 16.1

ind-coherent sheaves · 15.1, 18.1

intersection complex · 10.2, 12.2

irreducible locus · 18.5, 21.4, 23.1

Iwahori subgroup · 30.1, 31.1

Jacobian · 5.2, 27.4, 33.4

Kac–Moody localization · 20.4

Lang map · 4.2

lattice · 7.1, 8.1, 30.2

Levi quotient · 21.1, 24.4

lisse sheaf · 34.2

local cohomology · 22.2, 23.2

local system · 13.1, 33.5

logarithmic connection · 29.1, 30.3

microsupport · 33.2

monodromy · 29.2, 32.5, 36.2

multiplicity one · 23.5, 24.3, 24.5

nearby cycles · 32.2

nilpotent singular support · 16.2, 18.1

nodal curve · 28.1, 28.3

norm map · 27.1, 37.3

obstruction space · 14.2, 16.1

oper flag · 20.2

orthogonality · 21.4

parabolic bundle · 30.1, 30.4

parabolic induction · 16.4, 21.2

perverse sheaf · 10.2, 31.4

Picard stack · 2.1, 6.5

Poincaré kernel · 6.2, 28.7

pole order · 1.2, 8.3, 38.1

principal parts · 1.2, 1.3

Prym variety · 27.2, 27.4

quasi-coherent sheaves · 15.1, 17.3

quasi-smoothness · 14.4

ramification · 29.1, 32.1

Ran space · 17.3, 20.5

regular singularity · 29.1, 29.3

relative position · 8.3, 9.2, 31.3

residue · 1.3, 29.2, 30.5

resonance · 29.3

restricted variation · 34.1, 36.5

root datum · 9.1

Schubert variety · 8.3, 10.3

semismall map · 10.2

Serre duality · 1.3, 2.3, 19.2

shtuka · 35.6, 36.3

singular support · 15.3, 16.1, 33.2

spectral action · 12.6, 17.3

spectral curve · 26.1, 28.2

stabilizer · 2.1, 13.3, 18.5

symmetry constraint · 9.4, 11.4

tangent complex · 14.1

trace formula · 3.4, 35.5

translation · 4.1, 6.4, 37.1

unipotent radical · 19.2, 21.1

vacuum object · 19.3, 23.4

weight functor · 11.5

Whittaker coefficient · 19.1, 19.3, 33.6

zero section · 15.3, 19.5

-/
