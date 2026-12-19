<h1 align="center"><img src="figures/cover.svg" width="100%" alt="The Third Intersection. One construction for every elliptic curve. The line through P and Q meets the cubic again at R. Reflection gives S."></h1>

<p align="center">
  <a href="third_intersection.pdf"><strong>Read the paper</strong></a> &nbsp; · &nbsp;
  <a href="third_intersection.tex">TeX source</a> &nbsp; · &nbsp;
  <a href="lean/ThirdIntersection.lean">Lean companion</a> &nbsp; · &nbsp;
  <a href="verification/">Theorem guide</a>
</p>

**A line through two points of a cubic finds a third. What gives the sum?**

On the cover, the line $y=2$ meets $y^2=x^3-2x+4$ at $P=(-\sqrt{2},2)$, $Q=(0,2)$ and $R=(\sqrt{2},2)$. Choose the point at infinity as zero. The vertical line through $R$ gives $S=(\sqrt{2},-2)$, the sum of $P$ and $Q$.

Now exchange $P$ and $Q$. Neither line moves. **Where did their order go?**

## One matrix, two answers

Write the conditions on the remaining point as three linear equations. The **right kernel** of their matrix gives the point satisfying the equations. The **left kernel** gives the relation among the equations.

$$
\begin{aligned}
  \ker M_F(P,Q) &\longleftrightarrow P\star Q \in C,\\
  \ker\left(M_F(P,Q)^{\mathsf T}\right) &\longleftrightarrow [(P)-(Q)] \in J_C .
\end{aligned}
$$

On the cover, the difference is $D=(8+\sqrt{2},6+16\sqrt{2})$. Exchange $P$ and $Q$ and the second coordinate changes sign. In general the left kernel sends the two orders to $D$ and $-D$. They coincide exactly when $2D=0$, which can happen even for distinct points.

[**Theorem 4.3**](verification/#elliptic-curves-and-higher-genus) gives this construction for every elliptic curve over every field. Embed the curve by $|3O|$. The third intersection is $-(P+Q)$, and the left kernel gives $P-Q$. The formulas include tangencies and characteristics two and three. Starting with a smooth plane cubic without a rational point, we can still form the difference on its Jacobian.

<p align="center"><img src="figures/plates.svg" width="100%" alt="Three figures from the paper. The matrix maps an ordered pair to a residual point and a difference. The cover above a bitangent splits into two components. Two slopes modulo 121 give different patterns of lattice points."></p>

## What survives in higher genus?

Replace a point by a divisor. Two cuts sharing a remainder give addition by cancellation. A single cut of class $H$ containing $n-1$ copies of $D$ leaves a remainder $R$ with

$$
[D-R]=n[D]-H .
$$

The right side makes sense even when no such cut is available. [**Theorem 9.8**](verification/#elliptic-curves-and-higher-genus) constructs a map of degree $n^{2g}$ on divisor classes. Take $H$ to be the line class and work over an algebraically closed field of characteristic zero. For a smooth cubic, the fibre over zero with $n=3$ gives nine flexes. For a smooth quartic, taking $n=2$ gives 64 square roots of the line class. The 28 effective roots give bitangent contacts. The remaining 36 enter the classification of symmetric determinantal representations.

## A route through the paper

| Sections | Question |
|:---|:---|
| **1–3** | How can a single bilinear matrix construct a point and a Jacobian? |
| **4–6** | Which operations survive a change of coordinates, embedding or representation? |
| **7–11** | What does the determinant forget, and what do the kernel lines recover? |
| **12–16** | When does a kernel modulo a prime lift through the next digit? |
| **17–22** | How can we count marks once the prime exceeds the side of the box? |
| **23–25** | Can two families have the same limiting law and different moment limits? |
| **26–28 · Epilogue** | Which square divisors of the discriminant actually record a lift? |
| **29 · Short matrices** | How far can we extend both prime ranges by counting pencils and nets of equations? |

The answer in Section 25 is **yes**. Count each prime once, testing line marks through $L^{7/3}$ and plane marks through $L^{8/5}$. Removing the singular determinant quartics leaves the limiting distribution unchanged. With them, the third moment diverges. Without them, every fixed moment converges.

[**Corollary 29.10**](verification/#short-matrices-and-long-prime-ranges) extends the cutoffs to $L^{46/15}$ for lines and $L^{12/5}$ for planes. The limiting law stays the same. In the full centred box **even the second moment diverges**. A fraction $L^{-6}$ of all nets carry the same line mark at every prime. Their contribution alone grows at least as fast as $L^{2/15}/(\log L)^2$. On smooth quartics every fixed moment still converges.

The line estimate holds in every translate. The plane estimate uses smooth quartics in the centred box. The unrestricted lifting density remains open.

## Reproduce the checks

The companion uses Lean 4.36.0 and its standard library. With [Elan](https://github.com/leanprover/elan) installed, run from the repository root

~~~sh
cd lean
lake build
lake env lean ThirdIntersection.lean
~~~

The entry point imports 34 modules directly and 60 in total. It prints the axioms of 219 selected declarations. The [theorem guide](verification/) separates the statements checked by Lean from the geometric and analytic arguments in the paper.

For independent exact calculations, run `python3 verify.py` from the repository root with [SymPy](https://www.sympy.org/) installed. To typeset the manuscript, run `tectonic third_intersection.tex`.

---

**Nulltakt** &emsp; Research edition · December 2026
