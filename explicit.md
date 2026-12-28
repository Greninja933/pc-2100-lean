# A local threshold iteration on the square torus

**Provenance.** This is a Lean formalization of a specialization of Jacob Damböck’s [accepted written solution #5918, §§2–7](https://github.com/JD-AI-Research-Labs/physics-commons-pc2100/blob/448c1554368a7fd0bf691da33a27f7afa1d35164/proof.md). The spin process comes from [Dalzell, Hunter-Jones and Brandão](https://arxiv.org/abs/2011.12277). The close parallel work for qubits by [Cho et al.](https://arxiv.org/abs/2612.39505) also uses backward separated edges and a generating function. No priority claim is made. The implementation uses a simultaneous row estimate, dyadic iteration on the sum of masses and an explicit conservative constant. An additional parity argument gives a dimension-dependent convergence rate after the threshold. See [the source notes](SOURCES.md).

**Statement.** Write $n=(2m)^2$, $Z_D$ for the specified collision probability and $Z_H=2/(q^n+1)$. Let $q,m\ge 2$ be integers. The prescribed cycle consists of the even and odd horizontal matchings followed by the even and odd vertical matchings. For every integer $k\ge0$, with the natural logarithm,
$$
D\ge 16384\log n+4k \quad\Longrightarrow\quad
1\le\frac{Z_D}{Z_H}\le 1+\frac12\left(\frac{2q}{q^2+1}\right)^{2k}.
$$
At $k=0$ this gives a factor of $3/2$, sufficient for the requested factor of two. The constants are explicit and uniform in $q$. The Lean names are `PC002100.prepared`, `PC002100.relative_error` and `torusBrickworkAnticoncentration`. The starting point is the exact finite rational formula in PC-2100. Deriving that formula from Haar integrals is outside the formalization. The argument gives a sufficient depth for this schedule. It makes no claim about optimal constants or randomized schedules.

## 1. Normalization and restriction

Write $a_t(x)$ for the weight of a word after $t$ matching layers, starting with $(q/(q+1))^n$ at every word. In the official sum at positive depth, $\sum_x a_t(x)=q^n Z_t$. Use the product Gram kernel $G(x,z)=q^{-H(x,z)}$ for Hamming distance $H$. The gate is self-adjoint in this kernel. It preserves each uniform word and has row sum at most one. Thus $\sum_x a_t(x)G(x,z)\le1$, with equality for either constant $z$. As in Damböck §2, this gives
$$
(q^n+1)Z_t-2=\sum_x a_t(x)(1-G(x,0))(1-G(x,1))\le U_t,
$$
where $U_t$ is the mass on nonconstant words. It is enough to get $U_t\le2$. Additional layers cannot increase $Z_t$.

Use Damböck’s cone over a final set $S$, with fixed exterior spins $b$ constant along edges off $S$. At each backward step mark both inputs active when at least one output is active. The active sets decrease in forward time. Store $b$ on inactive sites. A kernel $P_R$ leaves the bits in $R$ unchanged, resets each bit off $R$ to $b$ and multiplies by $1/q$ per mismatch. For successive regions $R,R'$ and layer $W$ one has
$$
W P_{R'}=P_R W P_{R'} .
$$
On each omitted pair this is preservation of the overlap with its common prescribed spin. Other pairs have both inputs active. The cut weights $a_tP_R$ therefore evolve by $W P_{R'}$. Each individual cut weight is at most one since $P_R(x,z)\le G(x,z)$. These kernels dominate the weight of each exact final word with that exterior assignment. See Lean modules 01–07.

## 2. A four-layer estimate

Let $M(x)$ count disagreeing edges among the four matchings, evaluated **all at the starting word**. Write $r=19/20$. For a four-layer restricted transition $K$,
$$
\sum_z K(x,z)\le r^{M(x)}.
$$
Here is a direct form of Damböck’s charging argument. For each layer the row sum after multiplying each entry of $W$ by $r^{-3H(x,y)}$ is at most $r^{m(x)}$, where $m(x)$ counts disagreements in that matching. Indeed each unequal pair changes exactly one bit and pays at most $4/5\le r^4$. For the reset kernel the analogous weighted row sum is at most one since $1/q\le r^3$. Hamming triangle inequality permits the same bound on the composite. For the $j\le3$ remaining matchings their initial total number of defects exceeds the count at the next cut by at most $jH(x,z)$. Multiplying the bounds and inducting over the matchings gives the displayed estimate (Lean 08–09). It holds for arbitrary masks.

## 3. A finite threshold iteration

For each round let $w_i\in[0,1]$ be current cut masses, total $u$, and $M_i$ the corresponding defect counts. Suppose next total $u'\le\sum_i w_i r^{M_i}$ and that for some positive integer $k$ and integer $s\ge0$ at every round,
$$
\sum_i (2^{-s})^{M_i} \le 4^k.
$$
Indices of zero weight may be discarded. For any integer $j\ge k$, the indices with $M_i\ge28j$ pay at most $2^{-2j}$ since $r^{14}\le1/2$. For the others, $1\le2^{28sj}(2^{-s})^{M_i}$. Consequently
$$
u'\le 2^{-2j}u+2^{(28s+2)j}.
$$
Put $w=28s+3$. If $u\le 2^{wj+j(l+1)}$, each term is at most half of $2^{wj+jl}$. Thus $w$ steps turn a bound $2^{2wj}$ into $2^{wj}$. Taking $j=k2^{s-1},\ldots,k$ gives $u_{ws}\le2^{wk}$ from $u_0\le 2^{wk2^s}$. The list is empty for $s=0$.

On the full torus take $k=1$, $2^s\ge4n$. A word is encoded by one reference bit and its differing edges, since the graph is connected. The moment is bounded by $2(1+2^{-s})^{2n}\le4$. Here $(1+p)^N(1-Np)\le1$ for $p\ge0$ follows by induction, so $Np\le1/2$ suffices. Use nonconstant words only, since constants never contribute to them. Their initial mass is at most $2^n$. Each later round costs at most $r$ on this subspace. Another $14w$ rounds reduce the mass to at most one. Thus $4(28s+3)(s+14)$ layers suffice (Lean 10–14). The extra log comes from applying the iteration at the size of the whole torus.

## 4. Localizing the same iteration

Let $T=2^b$ be a number of complete rounds with $b\ge17$, and put $D=4T$. Use the maximum of the two circular coordinate distances on the torus. A matching edge has length at most one. Give each edge a fixed representative endpoint. For each nonconstant final word take a maximal collection of disagreeing edges with representative distances greater than $2D+4$. Fix one such collection of size $k\ge1$ for now.

Following #5918 §3, let $S_0$ be the union of boxes of radius $d=2D+5$ around these representatives. Maximality puts both endpoints of every final disagreement in $S_0$. Fix the set $A$ of all sites outside the boxes of radius $d+D$. Call a word admissible if it agrees along every edge outside $S_0$. Enlarge $S_0$ to $S$ by adding each vertex at which two admissible words can differ despite agreeing everywhere on $A$. This is the function `fill`. In graph language it fills precisely the components of the exterior that have no anchor in $A$. No enumeration of the components is needed in Lean.

Every anchor stays inactive. To check this, take a vertex reached after $j\le D$ backward steps but outside all boxes of radius $d+j$. It must still allow the disagreement used to define the filling. For $j=0$ this is the definition. In the inductive step a site reached one step earlier is within distance one and hence outside the boxes of radius $d+j-1$. Both sites are outside $S_0$. Admissible words agree across a connecting gate, so the earlier disagreement transfers to the later site. Such a pair of words cannot differ at an anchor. Finally $S$ lies in boxes of radius $d+D$ and all intermediate active sites lie in boxes of radius $d+2D=4D+5$. These are the `ambiguity`, `permanent` and `localized` lemmas.

Sum the restricted masses **jointly** over the distinct restrictions of admissible words to the complement of $S$, using one fixed default bit on $S$ for every prescription. At each cut each positive entry is specified by its extended word alone. By construction, agreement of two labels on the anchors implies agreement everywhere. All anchors store their prescribed bits at every cut. This also handles an empty exterior. All defects touch the region, since inactive neighbors have identical prescribed bits. The union of possible defect edges is fixed independently of the spins. A radius $R$ box has at most $(2R+1)^2$ vertices by reducing integer displacements modulo the side length. The set of candidate edges therefore has size at most
$$
4k(8D+11)^2\le 4k(43T)^2 \le kL,\qquad L=2^{14}T^2.
$$
The coding in §3 is injective on this joint index set, by extending all other defect bits by zero. Thus with $s=16+2b$ and $p=2^{-s}=1/(4L)$, the moment at each cut is at most
$$
2(1+p)^{kL}\le 2\cdot 2^k\le4^k.
$$
The initial mass is at most $2^{1+kL}$ by the same coding and the pointwise bound one. This is at most $2^{wk2^s}$. Apply §3 to the **unfiltered** masses for $ws$ rounds. The result is at most $2^{wk}$.

During the rest of the evolution retain only cut words with a positive-weight continuation to the $k$ required final disagreements. Dropping the others does not change the target sum. Each retained word has at least $k$ defects. To see this, follow a positive path backwards as in #5918 §5. The two endpoints of a tracked edge are active and disagree. If neither changed, keep that edge. If an endpoint changed, its gate had unequal inputs and both were active. Track that input edge. Resets cannot change an active output. In either case the tracked endpoints move at most one unit farther from their representative per layer. At each cut the $k$ tracked edges thus lie in disjoint radius $D+1$ boxes. This argument gives a *cutwise* bound, without a separate choice of sparse cut for each path.

By §2 the mass that can reach the prescribed disagreements is at most $2^{wk}r^{k(T-ws)}$. It bounds the exact final mass assigned to this collection by maximality and the domination in §1. Let $a$ be the least integer with $4n\le2^a$. If $T\ge w(s+14)+14a$, then this expression is at most $2^{-ak}$ by $r^{14}\le1/2$. To combine these estimates, each final nonconstant word is covered by at least one separated set $W$ of witnesses with an admissible exterior. Its diagonal contribution to the corresponding restricted mass has coefficient one. Overcounting is harmless by positivity. Enlarge the sum over separated $W$ to all nonempty subsets of the $2n$ matching edges. With $p_0=2^{-a}$ the finite product gives
$$
U_D\le \sum_{\varnothing\ne W\subseteq E}p_0^{|W|}=(1+p_0)^{2n}-1\le 1,
$$
because $2np_0\le1/2$. In Lean this is `charge_cover` followed by `selected_mass`.

## 5. Uniform constant

For $b=17$ one has $s=50$, $w=1403$ and $w(s+14)=89792\le3\cdot 2^{17}/4$. Increasing $b$ by one raises $s$ by two. Each factor $28s+3$ and $s+14$ grows by a ratio at most $21/20$ for $s\ge50$. Their product grows by less than two. Hence $w(s+14)\le3T/4$ for every $b\ge17$.

Take $T$ the least power of two at least $\max(2^{17},56a)$. Then $14a\le T/4$. For $n\ge16$ one has $a\ge6$ and $\log n>(a-3)\log2\ge 2(a-3)/3$. Lean bounds $\log 2$ below by $2/3$ using Mathlib’s `Real.log_two_gt_d9`.

- If $a\le51$, use §3 globally with $s=a$. For $6\le a\le12$ one has $a/\log n\le3$, so $4(28a+3)(a+14)/\log n\le4\cdot29\cdot26\cdot3$. For $13\le a\le51$ the ratio $a/\log n$ is at most $39/20$, giving an upper bound $4\cdot29\cdot65\cdot39/20$. Both bounds are below $16384$. Equivalently, Lean bounds the quadratic at both endpoints, using $(51-a)(a-6)\ge0$.
- If $a\ge52$ and $T=2^{17}$, then $\log n>32$ and $4T\le16384\log n$. Otherwise $T<112a$, giving $4T<448a\le1344\log n$.

Consequently for each integer $D_0\ge16384\log n$ there is a positive multiple $4u\le D_0$ with $U_{4u}\le1$. Monotonicity of $Z_D$ covers every greater depth, including incomplete rounds.

## 6. An explicit relative-error estimate

Put $\alpha=2q/(q^2+1)$. A layer with $j$ unequal input pairs has exact row sum $\alpha^j$ by multiplication of the one-gate row sums. Every word of nonzero weight after a positive number of layers has equally colored endpoints on the preceding matching. Its number of ones is therefore even. In any perfect matching that number equals the number of unequal pairs plus twice the number of pairs of ones. It follows that $j$ is even.

Start a new period with such a word. A constant word cannot generate nonconstant words. On a nonconstant word at least one of the four matchings has an unequal pair, since their union is connected. Until the first such matching all gates act as the identity. At that matching $j\ge2$, costing at most $\alpha^2$. All subsequent layers have row sum at most one. Formally, `first_step` propagates backwards a test taking value zero on constants, one if none of the remaining matchings sees an initial defect, and $\alpha^2$ otherwise. This yields `paired_cycle`
$$
U_{4(u+1)}\le\alpha^2U_{4u}\qquad(u\ge1).
$$

Apply §5 with $D_0=D-4k$. Iteration gives $U_{4(u+k)}\le\alpha^{2k}$. Now §1, monotonicity and the Haar lower bound prove the statement. In particular the relative excess is at most $\tfrac12(16/25)^k$ uniformly. This is a refinement of the bound proved here for the formal target. The exponential convergence of the written torus argument was already established in #5918. No comparison of optimal rates is asserted.
