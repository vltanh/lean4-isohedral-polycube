# Recognizing isohedral polycubes in polynomial time

**Research note · December 8, 2026.** This is a proposed proof of a positive answer to Andrew Winslow’s Open Problem 3. I found no previous proof of the three-dimensional complexity bound in the literature searched. Independent mathematical review is pending. The uncompiled Lean draft gives an exact equivalence between the implemented real sentence and a bounded crystallographic presentation. Unrestricted recognition reduces to qualitative finiteness of the crystallographic point group, bounded real decision on a binary tape, and a time-bounded tape writer for the explicit formula. [Formalization notes](../FORMALIZATION.md)

**Claim.** Given a face-connected list of $n$ unit lattice cubes forming a polycube $P$, one can decide in polynomial time whether congruent copies tile Euclidean three-space isohedrally. Isohedral means that for any two tiles, a symmetry of the entire tiling takes one to the other. The decision allows arbitrary Euclidean placements, reflections, and partial face contacts. [Winslow, problem statement, p. 2](https://andrewwinslow.com/papers/polyprobs-dlt18.pdf)

## 1. Bound the number of tiles to describe

Center $P$ at its centroid. Its volume is $n$, and its points are within distance $2n$ of the origin by face connectivity. Its orthogonal symmetry group $H$ is computable in polynomial time. A symmetry permutes the three unoriented boundary normal axes, so it suffices to test the 48 signed permutation matrices for equality of the transformed and original unions of cubes.

Suppose an isohedral tiling exists. Its symmetry group $G$ is discrete. Only finitely many tiles intersect a bounded region, since their interiors are disjoint, their volumes equal $n$ and their diameters are bounded. There are at most $|H|$ isometries taking one specified tile to another. The group is also cocompact, since the orbit of one compact tile covers space.

By the first Bieberbach theorem the translations in $G$ form a full lattice $\Lambda$. The quotient $G/\Lambda$ is a three-dimensional crystallographic point group of order at most 48. Its transitive action on the translation-orbits of tiles gives $q\le48$ such orbits. Choose one representative of each. Counting volume on the quotient torus gives $\operatorname{covol}(\Lambda)=qn$. Every nonzero lattice vector has length at least one, since a tile contains an open ball of radius $1/2$ and its distinct translates have disjoint interiors. [Bieberbach theorem](https://link.springer.com/article/10.1007/s00208-025-03156-z) · [International Tables for Crystallography, point-group bound](https://it.iucr.org/Ac/ch1o3v0001/sec1o3o3o1/)

## 2. Bound every integer in the search

The lattice has a basis matrix $B$ satisfying the Frobenius norm bounds
\[
\|B\|_F\le 1000n,\qquad \|B^{-1}\|_F\le 10.
\]
To see this, choose a shortest nonzero lattice vector, project orthogonally to its complement, and repeat in the projected lattice. Shortest vectors are primitive, so the projections are lattices and successive lifts give a basis. Reduce lift coefficients along earlier basis vectors to absolute value at most $1/2$, working backwards through those vectors.

If $r_i$ are the lengths of the Gram–Schmidt vectors, then $r_1\ge1$ and $r_{i+1}^2\ge 3r_i^2/4$. Indeed, a size-reduced lift of the next vector in the current projected lattice has squared length at most $r_{i+1}^2+r_i^2/4$ and at least $r_i^2$. Hence each $r_i\ge3/4$. Their product is $qn\le48n$, so each $r_i\le 86n$. Write $B=U\operatorname{diag}(r_i)R$ with $U$ orthogonal and $R$ unit upper triangular. The three off-diagonal entries of $R$ have absolute value at most $1/2$. For a $3\times3$ matrix of this form, both $R$ and $R^{-1}$ have Frobenius norm below 3. This yields the displayed, deliberately loose bounds.

Choose actual symmetries $g_i(x)=Q_ix+t_i$ carrying the reference tile to the representatives, with $g_1$ the identity. Compose with lattice translations so that each $t_i$ lies in the basis parallelepiped. Then $\|t_i\|\le2000n$. Use $M=100000n$. The entries of $B^{-1}Q_iB$ are bounded by $M$. So are the coordinates of $B^{-1}(Q_it_j+t_i-t_k)$. Finally, if $g_iP$ and $Bz+g_jP$ overlap, the centroid distance is at most $4n$, whence $\|z\|\le10(4000n+4n)<M$.

## 3. Decide a finite system and prove equivalence

Try $q=1,\ldots,48$. Use real variables for $B$, its inverse $E$, and $q$ orthogonal matrices $Q_i$ and translations $t_i$. Impose $EB=I$, the norm bounds above, $|\det B|=qn$, and $g_1=\mathrm{id}$. The remaining conditions are the following.

1. **Packing.** For all $i,j$ and integer triples $z\in[-M,M]^3$, the interiors of $g_iP$ and $Bz+g_jP$ are disjoint, omitting $(i,j,z)=(i,i,0)$. One can test this for component cubes: an open intersection of tile interiors contains a point outside all component faces. Thus one universally quantified point $x\in\mathbb R^3$ suffices for every test.
2. **Preservation of the lattice.** For each $i$, require $Q_iB=BA_i$ for an integer matrix $A_i$ with entries in $[-M,M]$. This is a finite disjunction. Taking determinants shows $|\det A_i|=1$.
3. **Preservation of the tiles.** For each $i$, choose a permutation $\pi_i$ of the $q$ representatives. For each $j$, with $k=\pi_i(j)$, require
   \[
   Q_iQ_j=Q_k h,\qquad Q_it_j+t_i=t_k+Bz
   \]
   for some $h\in H$ and integer $z\in[-M,M]^3$. The permutations contribute a constant independent of $n$. These equations state that $g_i$ permutes the representative tiles modulo the lattice.

Every actual isohedral tiling supplies witnesses by the previous two sections. Conversely, suppose the system is feasible. The lattice translates of the representatives pack all of space by condition 1 and the bounds on $B^{-1}$ and the tile diameters. In the torus their combined volume is $qn$, equal to its volume. The images are compact, so any uncovered point would lie in a nonempty open set of positive volume. This proves coverage. Conditions 2 and 3 make every $g_i$ a symmetry of the whole tiling. The maps $g_i$ and the lattice translations carry the reference tile to every tile.

The circuit of tests can be written as a polynomial-size Boolean formula: $q$ is constant and every integer tuple has fixed length with entries bounded by $M=O(n)$. All polynomial degrees and the total number of real variables are bounded independently of $n$. The rational coefficients have polynomial bit length; the centroid is computed from the input cubes. Renegar’s fixed-variable real decision theorem therefore gives polynomial bit complexity. [Renegar’s theorem as stated by Almagor, Ouaknine and Worrell, Theorem 2](https://shaull.github.io/pub/AOW17.pdf)

The same conclusion holds for an input listing the exposed unit-square faces. If there are $F$ such faces, each occupied coordinate slice has an exposed face in a perpendicular coordinate direction, so each coordinate extent is at most $F$. Consequently $n\le F^3$, and the cubes can be recovered in polynomial time. The complexity claim uses explicit unit cells or unit faces. A compressed description with binary edge lengths would require a separate analysis.

## The finite formula used in the Lean draft

The draft uses the same reduction with a larger search radius $M=200000n$ and two equivalent geometric checks. First, it also checks coverage directly on the half-open fundamental parallelepiped. If $y$ is in that cell, it has Euclidean norm at most $\sqrt{3}\,1000n$. If a representative translated by $Bz$ contains $y$, its unshifted point has norm at most $2002n$. The inverse norm bound puts $z$ in the enumerated box. Every point of space reduces into this parallelepiped by taking floors in basis coordinates, so this finite coverage condition is sufficient. Second, each proposed symmetry is tested on an entire representative tile by pointwise equivalence of membership in the two unions of closed cubes. This allows precisely the tile stabilizers in the proof without computing a table of their 48 possible linear parts. Separate packing tests use open cube interiors.

These changes make the order of quantifiers important. The choice of a representative permutation and an integer shift for a given tile precedes the universal test point for equality of two closed sets. An integer shift must work for the whole tile. For the running-time bound, first eliminate the three test-point coordinates in each local test, treating the at most 594 frame parameters as free variables. Combine the resulting quantifier-free formulas by their Boolean connectives, then decide the outer existential block. Each elimination has bounded dimension and the number of local tests is polynomial in the input length. This argument also justifies reuse of variable identifiers in different branches.


## Exact scope of the Lean reduction

A positive instance of the real sentence yields an actual isohedral tiling. In the reverse direction, every crystal with the stated bounds yields a satisfying assignment. These two directions now have draft proof terms throughout. In decoding, the integral column matrix M conjugate to each orthogonal Q has unit determinant over the integers. Packing of the closed shapes with nonempty interior fixes the base index and correction of each representative permutation. In encoding, the isometries and inverse basis determine all coefficient blocks, with the base relabelled to zero. Checking one point of each image tile bounds its correction vector throughout. The formalization proves the exact bounded-crystal equivalence and the positive direction for unrestricted tilings. One part of the first-minimum argument is also unconditional: any nonzero translation taking a base polycube to a member of an interior-disjoint packing has length at least one. The draft now derives tile stabilizer finiteness, properness, cocompactness, the representative action, covolume, and reduced basis bounds. The draft obtains a full lattice and the order bound of 48 from qualitative finiteness of the point group. That finiteness is its remaining geometric input. [Lean declaration](../IsohedralPolycube/CrystalDecision.lean) · [Geometric obligations](../FORMALIZATION.md)

### Size of the expanded search formula

Let $n$ be the number of listed voxels and let $L$ be the bit length of their input encoding. The search uses $S=(400000n+1)^3$ integer shifts. Count an occurrence of an atomic equality or inequality each time it appears in the formula tree. Each voxel membership test has $6n$ atomic occurrences. The coverage clause in the branch with one representative therefore already contains $6nS$ occurrences. For a branch with $q$ representatives, the upper bound is
$$
31+10q+6nqS+12nq^2S+9qS+24nq^2q!S.
$$
The last term allows a full search through the permutations for each representative, with one shift for each whole tile image. There are 48 branches. Consequently the expanded formula has $\Theta(n^4)$ atomic occurrences as $n$ grows. The bound concerns the concrete formula and counts repeated membership tests in full. [Lean statement](../IsohedralPolycube/FormulaSize.lean)

The Boolean and arithmetic templates around each occurrence have bounded size, since the dimension and the maximum number of representatives are fixed. Iterating a conjunction or disjunction adds one Boolean node per list entry. Each input coordinate has at most $L$ bits. A centroid coefficient minus a cell coordinate has a denominator at most $n$ and, before cancellation, a numerator of absolute value at most $2n$ times the largest input coordinate in absolute value. The remaining input-dependent integer constants have magnitude $O((n+1)^2)$. Thus the expanded prefix encoding has $O((n+1)^4(L+\log(n+1)))$ bits. The exact bit length of the voxel input is at least $6n+1$, so this gives $O((L+1)^5)$ output bits. The exponent 5 remains a manuscript estimate. A separate Lean draft proves the full prefix encoding has at most $C(L+1)^{153}$ bits. Its executable word compiler parses the voxel list and emits that exact encoding. The tape-composition proof still requires an implementation of the writer with a polynomial clock on the specified machine. [Input bit length](../IsohedralPolycube/InputSize.lean)

The degree and dimension parameters in the real decision assumption can also be fixed sharply for this syntax. Every generated sentence has maximum variable identifier 596, maximum atomic degree 3, and maximum quantifier depth 597. The determinant contains a cubic monomial in basis entries. For the 48-representative branch, the 594 existential coefficient binders surround a coverage test with three point binders, the last using identifier 596. These are syntactic maxima; the theorem does not assert 597 quantifier alternations. [Sharp bounds](../IsohedralPolycube/Bounds.lean)
