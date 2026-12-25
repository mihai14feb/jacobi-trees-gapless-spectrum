# Gapless periodic Jacobi operators on trees: the proof

This is an answer to Problem 16.4 of Y. Watanabe, [arXiv 2611.29381](https://arxiv.org/abs/2611.29381). It is the same proof as in the [paper](paper/jacobi-trees-gapless-spectrum.pdf), and the Lean 4 proof in [lean/JacobiGaps](lean/JacobiGaps) follows these steps. The names of the Lean theorems are given at each statement. An earlier proof, which uses more results from the literature, is in [EARLIER_PROOF.md](EARLIER_PROOF.md).

25 December 2026. Verified in Lean 4, not refereed.

## 1. The result

Let $`G = (V, E)`$ be a finite connected multigraph without loops, with $`n`$ vertices. Parallel edges are allowed, and two parallel edges form a cycle of length two. The parameters are $`\theta = (D, w)`$ with a real number $`D_v`$ for every vertex and a number $`w_e > 0`$ for every edge. They form an open set $`\Theta`$ in a finite dimensional real vector space. The universal cover of $`G`$ is a tree. The parameters lift to this tree and define a bounded self-adjoint operator $`H = H_\theta`$ on its square summable functions, the periodic Jacobi operator:

```math
(H \psi)(x) = D_x\, \psi(x) + \sum_{y \sim x} w_{xy}\, \psi(y).
```

A **gap** is a bounded component of the complement of the spectrum $`\sigma(H)`$. There are at most $`n - 1`$ gaps, see Lemma 3. Watanabe proved that for nonbipartite regular graphs of degree at least three the spectrum is an interval for a nonempty open set of parameters. Problem 16.4 asks whether this holds for every connected nonbipartite graph of minimum degree at least three.

> **Theorem 1.** Let $`G`$ be a finite connected multigraph without loops.
>
> (A) If some vertex lies on every cycle of $`G`$, then the set of all $`\theta \in \Theta`$ for which $`H_\theta`$ has exactly $`n - 1`$ gaps is open and dense in $`\Theta`$.
>
> (B) If $`G`$ is not bipartite, has minimum degree at least three, and no vertex lies on every cycle of $`G`$, then there is a nonempty open set of $`\theta \in \Theta`$ for which $`\sigma(H_\theta)`$ is an interval.
>
> Lean: `partA`, `partB`.

So for a connected nonbipartite graph of minimum degree at least three the spectrum is an interval for a nonempty open set of parameters if and only if no vertex lies on every cycle (Lean: `good_iff`).

- For **simple graphs** the answer to the question is yes: if one vertex is removed, the minimum degree is still at least two, so there is a cycle (Lean: `isGood_of_simple`).
- For **multigraphs** the answer is no. Take a triangle and double the two edges at one vertex $`h`$. This graph is connected and not bipartite, its degrees are 4, 3, 3, and $`h`$ lies on every cycle (Lean: `doubledTriangle_spec`).

Section 2 contains preparations. Part (A) is proved in Section 3, part (B) in Sections 4 to 9.

## 2. Green functions, phase and labels

An edge with a direction is called a **dart**. A dart $`\gamma`$ goes from $`s(\gamma)`$ to $`t(\gamma)`$, and $`\bar\gamma`$ is the same edge with the other direction. Let $`a_e = w_e^2`$, and let $`\mathbb{H}`$ be the open upper half plane. For $`z \in \mathbb{H}`$ consider the equations

```math
m_\gamma \Big( D_v - z - \sum_{s(\gamma') = v,\ \gamma' \neq \bar\gamma} a_{\gamma'} m_{\gamma'} \Big) = 1 \qquad (v = t(\gamma)) \qquad\qquad (1)
```

for one complex number $`m_\gamma`$ for every dart. Put

```math
\zeta_v = D_v - z - \sum_{s(\gamma) = v} a_\gamma m_\gamma, \qquad \kappa_e = 1 - a_e\, m_\gamma m_{\bar\gamma} \quad (\gamma \text{ on } e).
```

Then (1) says that $`m_\gamma \zeta_{t(\gamma)} = \kappa_e`$ for every dart $`\gamma`$ on $`e`$.

> **Lemma 2.** For $`z \in \mathbb{H}`$ the equations (1) have exactly one solution $`m(z)`$ with all $`m_\gamma \in \mathbb{H}`$. The linearized equations at this solution have only the zero solution. The diagonal entry of $`(H - z)^{-1}`$ at a point over $`v`$ is $`1/\zeta_v`$, and the entry for this point and its neighbour along $`\gamma`$ is $`- w_\gamma m_\gamma / \zeta_v`$, where $`s(\gamma) = v`$.
>
> Lean: `exists_isSol`, `IsSol.unique`, `IsSol.linearised`, `exists_green`.

*Proof.* The equations have the form $`m = F(m)`$ with $`F(m)_\gamma = 1/(P_\gamma - (Bm)_\gamma)`$, where the matrix $`B`$ has nonnegative entries and $`\mathrm{Im}\, P_\gamma = -\mathrm{Im}\, z`$. For $`m, m' \in \mathbb{H}^N`$ let $`U(m, m')`$ be the maximum of $`|m_\gamma - m'_\gamma|^2 / (\mathrm{Im}\, m_\gamma\, \mathrm{Im}\, m'_\gamma)`$. By the Cauchy–Schwarz inequality,

```math
|(Bm - Bm')_\gamma|^2 \le U(m, m')\ \mathrm{Im}\,(Bm)_\gamma\ \mathrm{Im}\,(Bm')_\gamma .
```

If the entries of $`m`$ and $`m'`$ are bounded by a constant, there is a number $`k < 1`$ with $`\mathrm{Im}\,(Bm)_\gamma \le k\, (\mathrm{Im}\, z + \mathrm{Im}\,(Bm)_\gamma)`$, and the same for $`m'`$. Since $`\mathrm{Im}\, F(m)_\gamma = |F(m)_\gamma|^2 (\mathrm{Im}\, z + \mathrm{Im}\,(Bm)_\gamma)`$, we get $`U(F(m), F(m')) \le k^2\, U(m, m')`$. This proves uniqueness. All entries of $`F(m)`$ are bounded by $`1 / \mathrm{Im}\, z`$, and the entries of $`F(F(m))`$ lie in a compact subset of $`\mathbb{H}`$, so the iteration converges to a solution. If $`d`$ solves the linearized equations $`d_\gamma = m_\gamma^2 (Bd)_\gamma`$ and $`q`$ is the maximum of $`|d_\gamma| / \mathrm{Im}\, m_\gamma`$, then $`|d_\gamma| \le |m_\gamma|^2\, q\, \mathrm{Im}\,(Bm)_\gamma \le k q\, \mathrm{Im}\, m_\gamma`$, so $`q = 0`$.

For the last claim let $`\psi(x)`$ be the product of $`1/\zeta_v`$ and the numbers $`-w_\gamma m_\gamma`$ along the path from the given point to $`x`$. By (1), $`(H - z)\psi`$ is the unit vector at the given point. Taking imaginary parts in (1) and summing over larger and larger balls, we get $`\mathrm{Im}\, z\ \lVert\psi\rVert^2 \le \mathrm{Im}\,(1/\zeta_v)`$. So $`\psi`$ is square summable. ∎

The **phase** is $`\Phi(z) = -\sum_v \arg \zeta_v + \sum_e \arg \kappa_e`$ with $`\arg \in (-\pi, \pi]`$. No argument is $`\pi`$, because $`\zeta_v`$ is in the lower half plane and $`\kappa_e = m_\gamma \zeta_{t(\gamma)}`$. Divided by $`\pi n`$, the phase tends to the integrated density of states when $`z`$ tends to the real line. We only need the following facts.

> **Lemma 3.** (a) For fixed $`y > 0`$ the function $`x \mapsto \Phi(x + iy)`$ has the derivative $`\sum_v \mathrm{Im}\,(1/\zeta_v) > 0`$, and it tends to $`0`$ and to $`n\pi`$ for $`x \to -\infty`$ and $`x \to \infty`$.
>
> (b) If $`\Phi(x_2 + iy) - \Phi(x_1 + iy) \to 0`$ for $`y \to 0`$, then $`\sigma(H)`$ has no point in $`(x_1, x_2)`$.
>
> (c) Every gap contains a point $`x`$ with $`\Phi(x + iy) \to k\pi`$ for $`y \to 0`$, where $`k \in \{1, \dots, n-1\}`$. Different gaps have different $`k`$. In particular there are at most $`n - 1`$ gaps.
>
> Lean: `hasDerivAt_physPhase`, `disjoint_of_phase`, `gap_label`, `encard_gaps_le`.

*Proof.* (a) Consider $`L = -\sum_v \log \zeta_v + \sum_e \log \kappa_e`$ as a function of $`z`$ and of independent variables $`m_\gamma`$. For $`s(\gamma) = u`$ we have $`\partial L / \partial m_\gamma = a_\gamma / \zeta_u - a_\gamma m_{\bar\gamma} / \kappa_e = 0`$ at the solution, because $`m_{\bar\gamma} \zeta_u = \kappa_e`$. So only the explicit dependence on $`z`$ counts, and $`dL/dz = \sum_v 1/\zeta_v`$. For $`|x| \to \infty`$ all $`m_\gamma`$ tend to $`0`$ and $`\zeta_v / x \to -1`$, which gives the limits.

(b) Let $`\delta`$ be a unit vector at a point over $`v`$. By Lemma 2, $`y\, \lVert (H - x - iy)^{-1} \delta \rVert^2 \le \mathrm{Im}\,(1/\zeta_v(x + iy))`$, and by (a) the integral of the right side over $`(x_1, x_2)`$ tends to $`0`$. So the spectral measure of $`\delta`$ vanishes on $`(x_1, x_2)`$, for all these $`\delta`$.

(c) In a gap the diagonal Green functions are real and strictly increasing, so each of the $`n`$ functions has at most one zero there. Let $`x`$ be a point of the gap that is not a zero. For $`y \to 0`$ the numbers $`\zeta_v(x + iy)`$ and $`m_\gamma(x + iy)`$ have real limits, and by (1) the limits of $`m_\gamma`$ and $`\zeta_v`$ are not $`0`$. So $`\arg \zeta_v`$ tends to $`0`$ or $`-\pi`$, and $`\arg \kappa_e = \arg m_\gamma + \arg \zeta_{t(\gamma)}`$ tends to a multiple of $`\pi`$. Hence $`\Phi(x + iy) \to k\pi`$ with an integer $`k`$. If two gaps had the same $`k`$, then by (b) there would be no spectrum between them. If $`k`$ were $`0`$ or $`n`$, then by (a) and (b) there would be no spectrum on one side of $`x`$. ∎

## 3. Proof of (A)

Let $`h`$ be a vertex on every cycle. We may assume $`n \ge 2`$. Then $`F = G - h`$ is a forest. Let $`P`$ be the set of edges at $`h`$; for $`\gamma \in P`$ let $`v(\gamma)`$ be its other end. Let $`A`$ be the symmetric matrix with rows and columns in $`V \setminus \{h\}`$, diagonal entries $`D_v`$, and the entry $`w_e`$ for every edge $`e`$ of $`F`$. For real $`x`$ that is not an eigenvalue of $`A`$ let

```math
g = (A - x)^{-1}, \qquad K_{\gamma\delta} = w_\gamma w_\delta\, g_{v(\gamma) v(\delta)} \quad (\gamma, \delta \in P).
```

**Certificates.** Let $`\sigma \in \{1, -1\}`$. A **certificate** at $`x`$ with sign $`\sigma`$ consists of real numbers $`B_\gamma \ge s_\gamma`$ for $`\gamma \in P`$ such that for all $`p \in P`$

```math
B_p + \sum_{\gamma \neq p} s_\gamma < \sigma (D_h - x), \qquad\qquad (2)
```

```math
\sigma \sum_{\gamma, \delta} K_{\gamma\delta}\, \xi_\gamma \xi_\delta \le s_p\, \xi_p^2 + \sum_{\gamma \neq p} B_\gamma\, \xi_\gamma^2 \qquad \text{for all } \xi \in \mathbb{R}^P. \qquad\qquad (3)
```

> **Lemma 4.** If there is a certificate at $`x`$ with sign $`\sigma`$, then $`x \notin \sigma(H)`$, and the diagonal Green function $`G_h(x)`$ at $`h`$ satisfies $`\big( \sigma (D_h - x) - \sum_\gamma s_\gamma \big)\, G_h(x)^2 \le \sigma\, G_h(x)`$.
>
> Lean: `apex_notMem`, `apex_green`.

*Proof.* Remove all points over $`h`$ from the cover. Since $`F`$ is a forest, every component is a copy of a tree of $`F`$. For every $`\gamma \in P`$ with $`v(\gamma)`$ in this tree, the component is joined by a lift of $`\gamma`$ to exactly one point over $`h`$. Let $`(H - x) \psi = \varphi`$. On a component $`\psi`$ is given by $`g`$, by $`\varphi`$ and by the values $`\xi_\gamma`$ of $`\psi`$ at these points over $`h`$. We insert this in the equations at the points $`i`$ over $`h`$. If $`\varphi = 0`$ on the components, the result is

```math
\sum_i \sigma (D_h - x)\, |\psi_i|^2 - \sum_C \sigma \sum_{\gamma, \delta} K_{\gamma\delta}\, \mathrm{Re}\,(\bar\xi_\gamma \xi_\delta) = \sum_i \sigma\, \mathrm{Re}\,(\bar\psi_i \varphi_i),
```

where $`C`$ runs over the components, and $`\gamma, \delta`$ over the edges in $`P`$ that belong to $`C`$. Choose a root of the cover. If the path from the root to a component enters it through a lift of $`p \in P`$, we use (3) with this $`p`$. If the component contains the root, we use (3) with any $`p`$ and $`s_p \le B_p`$. A point $`i`$ over $`h`$ that is not the root has exactly one neighbour that is closer to the root; let $`p`$ be the edge to this neighbour. In the sum over the components $`|\psi_i|^2`$ gets the coefficient $`B_p`$ from this edge and $`s_\gamma`$ from every other $`\gamma \in P`$. If the root is over $`h`$, its coefficient is $`\sum_\gamma s_\gamma`$. By (2) all these sums are smaller than $`\sigma(D_h - x)`$, and there are only finitely many of them. So for some $`\mu > 0`$

```math
\mu \sum_i |\psi_i|^2 \le \sum_i \sigma\, \mathrm{Re}\,(\bar\psi_i \varphi_i).
```

If $`\varphi`$ does not vanish on the components, there are additional terms that are bounded by $`\tfrac{\mu}{2} \sum_i |\psi_i|^2 + C \lVert\varphi\rVert^2`$. In all cases $`\lVert\psi\rVert \le C' \lVert\varphi\rVert`$ for all square summable $`\psi`$, and since $`H`$ is self-adjoint, $`x \notin \sigma(H)`$. For the second claim take a root over $`h`$ and let $`\varphi`$ be the unit vector at the root. Then $`\psi`$ has the value $`G_h(x)`$ at the root. We keep only the term of the root on the left side. ∎

The next lemma gives certificates near the eigenvalues of $`A`$.

> **Lemma 5.** Let $`\lambda`$ be a simple eigenvalue of $`A`$ with the unit eigenvector $`\chi`$, and let $`c_\gamma = w_\gamma\, \chi_{v(\gamma)}`$. Suppose that $`c \neq 0`$ and that $`2 c_q^2 \neq \sum_\gamma c_\gamma^2`$ for all $`q \in P`$. Then there is a number $`t`$ that does not depend on $`D_h`$ and has the following property. If $`D_h \neq t`$, there is a sign $`\sigma`$ such that for every $`L`$ and all sufficiently small $`\varepsilon > 0`$ there is a certificate at $`\lambda + \sigma \varepsilon`$ with sign $`\sigma`$ and $`\sum_\gamma s_\gamma \le -L`$.
>
> Lean: `near_one`, `near_two`, `near_pole`.

*Proof.* At $`x = \lambda + \sigma\varepsilon`$ we have $`\sigma K_{\gamma\delta} = \sigma K'_{\gamma\delta} - c_\gamma c_\delta / \varepsilon`$, where $`K'`$ is the contribution of the other eigenvalues. It has a limit $`K^0`$ for $`\varepsilon \to 0`$. Let $`d = D_h - \lambda`$. We take $`\sigma = 1`$; for $`\sigma = -1`$ one replaces $`K^0`$ and $`d`$ by $`-K^0`$ and $`-d`$. We write $`c \cdot \xi`$ for $`\sum_\gamma c_\gamma \xi_\gamma`$. So we need numbers $`B_\gamma \ge s_\gamma`$ with

```math
B_p + \sum_{\gamma \neq p} s_\gamma < d - \varepsilon, \qquad \sum_{\gamma,\delta} K'_{\gamma\delta} \xi_\gamma \xi_\delta \le \frac{(c \cdot \xi)^2}{\varepsilon} + s_p\, \xi_p^2 + \sum_{\gamma \neq p} B_\gamma \xi_\gamma^2 . \qquad\qquad (4)
```

*First case: $`u := c_q^2`$ is larger than $`U := \sum_{\gamma \neq q} c_\gamma^2`$ for some $`q`$.* We look for a certificate $`B = \beta/\varepsilon`$, $`s = \tau/\varepsilon`$ with fixed $`\beta \ge \tau`$. For small $`\varepsilon`$ the conditions (4) follow for every $`d`$ if

```math
\beta_p + \sum_{\gamma \neq p} \tau_\gamma < 0 \quad\text{and}\quad (c \cdot \xi)^2 + \tau_p\, \xi_p^2 + \sum_{\gamma \neq p} \beta_\gamma \xi_\gamma^2 > 0 \quad \text{for } \xi \neq 0. \qquad\qquad (5)
```

Moreover $`\sum_\gamma s_\gamma \le B_p + \sum_{\gamma \neq p} s_\gamma \to -\infty`$. Let $`g = (u - U)/2`$ and $`a = 2u/(u + U) > 1`$. With small numbers $`b > 0`$ and $`\nu > 0`$ we put

```math
\beta_q = -b, \quad \tau_q = -\tfrac{1 + a}{2}\, g, \quad \beta_\gamma = g, \quad \tau_\gamma = \tfrac{ab}{u}\, c_\gamma^2 + \nu \quad (\gamma \neq q).
```

Since $`aU < u`$, we can choose $`\nu`$ such that $`\sum_{\gamma \neq q} \tau_\gamma < b`$. If $`b`$ is small, this gives the first condition in (5). For the second condition note that the minimum of $`(c \cdot \xi)^2 + \sum_{\gamma \neq q} r_\gamma \xi_\gamma^2`$ with $`r_\gamma > 0`$ and $`\xi_q = 1`$ is $`u / (1 + \sum_{\gamma \neq q} c_\gamma^2 / r_\gamma)`$. For $`p = q`$ all $`r_\gamma`$ are $`g`$, and the minimum is $`u/(1 + U/g) = ag > -\tau_q`$. For $`p \neq q`$ we have $`r_p = \tau_p`$ and $`r_\gamma = g`$ for the others. Since $`c_p^2/\tau_p \le u/(ab)`$, the minimum is at least $`u / (1 + U/g + u/(ab))`$. This is larger than $`b`$ if $`b(1 + U/g) < (1 - 1/a)\, u`$, which holds for small $`b`$. In this case $`t`$ can be any number.

*Second case: $`2c_q^2 < \sum_\gamma c_\gamma^2`$ for all $`q`$.* We first show that there are $`\kappa > 0`$ and $`b_\gamma \in [0, 1)`$ with

```math
b_\gamma (1 - b_\gamma) = \kappa\, c_\gamma^2, \qquad \sum_\gamma b_\gamma = 1. \qquad\qquad (6)
```

Let $`c_q^2`$ be the largest of the $`c_\gamma^2`$. For $`0 < \kappa \le 1/(4 c_q^2)`$ take the smaller solution $`b_\gamma`$ of the quadratic equation for all $`\gamma`$. The sum is close to $`0`$ for small $`\kappa`$. If it is at least $`1`$ for $`\kappa = 1/(4 c_q^2)`$, it is $`1`$ for some $`\kappa`$. Otherwise take the larger solution for $`q`$ instead; at $`\kappa = 1/(4c_q^2)`$ this makes no difference, and for small $`\kappa`$ the sum is $`1 + \kappa \big( \sum_{\gamma \neq q} c_\gamma^2 - c_q^2 \big) + O(\kappa^2) > 1`$. So again it is $`1`$ for some $`\kappa`$.

At least three of the $`c_\gamma`$ are not $`0`$, so for all $`\gamma, \delta`$ there is $`p \neq \gamma, \delta`$ with $`b_p > 0`$. For $`p \in P`$ let $`\eta^p \in \mathbb{R}^P`$ be the vector with $`\eta^p_p = 1`$ and

```math
\eta^p_\gamma = - \frac{c_p\, b_\gamma}{c_\gamma (1 - b_p)} \quad (\gamma \neq p,\ c_\gamma \neq 0), \qquad \eta^p_\gamma = 0 \quad (\gamma \neq p,\ c_\gamma = 0).
```

By (6), $`c \cdot \eta^p = 0`$. Let $`k_p = \sum_{\gamma,\delta} K^0_{\gamma\delta} \eta^p_\gamma \eta^p_\delta`$ and $`t_0 = \sum_p (1 - b_p)\, k_p`$. We claim that for $`d > t_0`$ there is a certificate of the form

```math
B_\gamma = \frac{a (1 - b_\gamma)}{\sqrt\varepsilon} + y_\gamma, \qquad s_\gamma = - \frac{a\, b_\gamma}{\sqrt\varepsilon} + r_\gamma \qquad\qquad (7)
```

with a small number $`a > 0`$ and with $`y, r \in \mathbb{R}^P`$ that do not depend on $`\varepsilon`$. The sign $`\sigma = -1`$ then covers $`d < t_0`$, because $`t_0`$ changes its sign with $`K^0`$. So the lemma holds with $`t = \lambda + t_0`$.

By $`\sum b_\gamma = 1`$ the terms with $`1/\sqrt\varepsilon`$ cancel in the first condition in (4), so for small $`\varepsilon`$ it becomes

```math
y_p + \sum_{\gamma \neq p} r_\gamma < d . \qquad\qquad (8)
```

For the second condition put $`\theta_p = a \kappa c_p / (1 - b_p)`$. Expanding the squares and using (6) we get

```math
\frac{a}{\sqrt\varepsilon} \sum_{\gamma \neq p} (1 - b_\gamma)(\xi_\gamma - \eta^p_\gamma \xi_p)^2 + \Big( \frac{c \cdot \xi}{\sqrt\varepsilon} - \theta_p \xi_p \Big)^2 = \frac{(c \cdot \xi)^2}{\varepsilon} - \frac{a\, b_p}{\sqrt\varepsilon}\, \xi_p^2 + \frac{a}{\sqrt\varepsilon} \sum_{\gamma \neq p} (1 - b_\gamma)\, \xi_\gamma^2 + \theta_p^2\, \xi_p^2 .
```

So the second condition in (4) says that the left side of this identity plus the quadratic form

```math
(r_p - \theta_p^2)\, \xi_p^2 + \sum_{\gamma \neq p} y_\gamma \xi_\gamma^2 - \sum_{\gamma,\delta} K'_{\gamma\delta} \xi_\gamma \xi_\delta
```

is nonnegative. The first sum on the left side penalizes the distance of $`\xi`$ from the multiples of $`\eta^p`$. So for small $`\varepsilon`$ it suffices that the last form, with $`K^0`$ in place of $`K'`$, is positive at $`\xi = \eta^p`$. By (6), $`(\eta^p_\gamma)^2 = \frac{b_p}{1 - b_p} \cdot \frac{b_\gamma}{1 - b_\gamma}`$ for $`\gamma \neq p`$. Hence the second condition holds for small $`\varepsilon`$ if we define, with a small number $`\nu > 0`$,

```math
r_p = k_p + \theta_p^2 + \nu - \frac{b_p}{1 - b_p} \sum_{\gamma \neq p} \frac{b_\gamma}{1 - b_\gamma}\, y_\gamma .
```

Let $`e = d - t_0 > 0`$. We choose $`y`$ as a solution of

```math
y_\gamma - \sum_{p \neq \gamma} \frac{b_p}{1 - b_p} \sum_{\delta \neq p} \frac{b_\delta}{1 - b_\delta}\, y_\delta = d - e - \sum_{p \neq \gamma} k_p \qquad (\gamma \in P). \qquad\qquad (9)
```

Then the left side of (8) is $`d - e + \sum_{\gamma \neq p} (\theta_\gamma^2 + \nu)`$. This is less than $`d`$ if $`a`$ and $`\nu`$ are small. It remains to solve (9). With $`y_\gamma = (1 - b_\gamma) f_\gamma`$ the left side of (9) is

```math
\sum_{p \neq \gamma} \sum_{\delta \neq p} \frac{b_p\, b_\delta}{1 - b_p}\, (f_\gamma - f_\delta).
```

If $`b_\gamma = 0`$, the coefficient of $`f_\gamma`$ is $`1`$ and $`f_\gamma`$ does not occur in the other equations. After multiplication with $`b_\gamma`$ the other equations are a discrete Poisson equation with the symmetric weights $`b_\gamma b_\delta \sum_{p \neq \gamma, \delta} b_p / (1 - b_p)`$, which are positive for $`b_\gamma, b_\delta > 0`$. So (9) can be solved if and only if the sum of the right sides, multiplied by $`b_\gamma`$, is $`0`$. This sum is $`d - e - \sum_p (1 - b_p) k_p = d - e - t_0 = 0`$. Finally, $`\sum_\gamma s_\gamma = -a/\sqrt\varepsilon + \sum_\gamma r_\gamma \to -\infty`$. ∎

> **Lemma 6.** The set of all $`(D_v)_{v \neq h}`$ with the following property is dense: the eigenvalues of $`A`$ are simple, and every eigenvector is zero outside one tree of $`F`$ and has no zero on this tree.
>
> Lean: `good_insert`, `exists_good`.

*Proof.* We build $`F`$ by adding vertices one by one, such that each new vertex $`v`$ has at most one edge to the old vertices, and we show that only finitely many values of $`D_v`$ are bad if the old matrix has the property. Let $`\mu_i, \chi_i`$ be the eigenvalues and orthonormal eigenvectors of the old matrix, and let $`\beta_i = w\, \chi_i(u)`$ if there is an edge of weight $`w`$ from $`v`$ to an old vertex $`u`$, and $`\beta_i = 0`$ otherwise. Let $`f`$ be an eigenvector of the new matrix with eigenvalue $`\mu`$, and let $`\alpha_i`$ be the coefficients of its old part. Then $`(\mu - \mu_i)\, \alpha_i = f(v)\, \beta_i`$ and $`(\mu - D_v) f(v) = \sum_i \alpha_i \beta_i`$.

Let $`f(v) \neq 0`$. If $`\mu = \mu_j`$, then $`\beta_j = 0`$ and $`D_v = \mu_j - \sum_{i \neq j} \beta_i^2 / (\mu_j - \mu_i)`$. If $`\mu`$ is different from all $`\mu_i`$, then $`D_v = \mu - \sum_i \beta_i^2 / (\mu - \mu_i)`$ and $`f(x) = f(v) \sum_i \beta_i \chi_i(x) / (\mu - \mu_i)`$ for the old vertices $`x`$. If $`x`$ is in the tree of $`u`$, not all $`\beta_i \chi_i(x)`$ are zero, and $`f(x) = 0`$ for only finitely many $`\mu`$. So if $`D_v`$ avoids a finite set, then $`\mu \neq \mu_i`$ for all $`i`$, the vector $`f`$ is determined by $`\mu`$ and $`f(v)`$, and it has no zero on the new tree. The eigenvectors with $`f(v) = 0`$ are old eigenvectors that vanish at $`u`$, so they belong to other trees. ∎

> **Proposition 7.** The set of all $`\theta \in \Theta`$ for which $`H_\theta`$ has exactly $`n - 1`$ gaps is dense in $`\Theta`$.
>
> Lean: `card_le_encard_gaps`, `exists_exact`.

*Proof.* Let $`\theta \in \Theta`$. After a small change of $`(D_v)_{v \neq h}`$ the matrix $`A`$ has the property in Lemma 6. Let $`\lambda_1, \dots, \lambda_{n-1}`$ be its eigenvalues and $`\chi_i`$ the unit eigenvectors. Since $`G`$ is connected, every tree of $`F`$ contains some $`v(\gamma)`$. So for each $`i`$ the vector $`(w_\gamma\, \chi_i(v(\gamma)))_{\gamma \in P}`$ is not zero. The matrix $`A`$ does not depend on the weights $`w_\gamma`$, $`\gamma \in P`$. After a small change of these weights the inequalities $`2c_q^2 \neq \sum_\gamma c_\gamma^2`$ in Lemma 5 hold for all $`\lambda_i`$. Finally, after a small change of $`D_h`$ it is different from the $`n - 1`$ numbers $`t`$ in Lemma 5.

By Lemmas 4 and 5, for each $`i`$ there is an open interval $`J_i`$ outside $`\sigma(H)`$ with one end at $`\lambda_i`$, and $`G_h(x) \to 0`$ if $`x \in J_i`$ tends to $`\lambda_i`$. Let $`I_i`$ be the component of $`\mathbb{R} \setminus \sigma(H)`$ that contains $`J_i`$. On $`I_i`$ the function $`G_h`$ is strictly increasing. So it cannot tend to $`0`$ at two different points of the closure of $`I_i`$ in $`[-\infty, \infty]`$. Since $`G_h(x) \to 0`$ for $`x \to \pm\infty`$, the interval $`I_i`$ is bounded, and $`I_i \neq I_j`$ for $`i \neq j`$. So there are at least $`n - 1`$ gaps, and by Lemma 3 there are not more. ∎

*Proof of (A).* It remains to show that the set is open. If $`H'`$ is self-adjoint and $`\lVert H' - H \rVert < \varepsilon`$, then every point of $`\sigma(H)`$ has distance less than $`\varepsilon`$ from $`\sigma(H')`$, and conversely. So for small $`\varepsilon`$ the operator $`H'`$ has at least as many gaps as $`H`$, if this number is finite. Since $`H_\theta`$ depends continuously on $`\theta`$ and has at most $`n - 1`$ gaps, the set is open (Lean: `eventually_encard_gaps_le`, `partA`). ∎

In particular, if $`n \ge 2`$, there is no nonempty open set of parameters for which the spectrum is an interval (Lean: `not_isGood`).

## 4. Conducting energies

For part (B) we also use parts of the graph, and weights that are zero. Let $`S \subseteq V`$ be nonempty, $`D \in \mathbb{R}^V`$ and $`a \in [0, \infty)^E`$. We consider the equations (1) for the part of the graph spanned by $`S`$: there is one equation for every dart with $`t(\gamma) \in S`$, also if $`s(\gamma) \notin S`$, and we put $`m_\gamma = 0`$ if $`t(\gamma) \notin S`$. The numbers $`\zeta_v`$, $`v \in S`$, and $`\kappa_e`$ are defined as before.

A real number $`E_0`$ is a **conducting energy** for $`S`$ with the phase $`\phi`$ if the equations with $`z = E_0`$ have a solution $`m`$ such that

- the linearized equations at $`m`$ have only the zero solution;
- $`\mathrm{Im}\, \zeta_v < 0`$ for all $`v \in S`$;
- for every dart $`\gamma`$ with $`t(\gamma) \in S`$, either $`m_\gamma \in \mathbb{H}`$, or there are only finitely many walks without backtracking in $`S`$ that continue $`\gamma`$ (then $`m_\gamma`$ is real; walks may use edges of weight zero);
- $`\phi = -\sum_{v \in S} \arg \zeta_v + \sum_e \arg \kappa_e`$.

> **Lemma 8.** Let $`E_0`$ be a conducting energy for $`S`$ and the parameters $`(D, a)`$. Near $`E_0`$ and $`(D, a)`$ there is a unique solution near $`m`$, and it depends continuously on the energy and the parameters. The energies near $`E_0`$ are conducting, and their phase is strictly increasing. If $`S = V`$, then for energies in $`\mathbb{H}`$ this solution is the solution in Lemma 2.
>
> Lean: `Cond.exists_branch`, `Cond.window`.

*Proof.* The first part is the implicit function theorem. As in Lemma 3 (a), the derivative of the phase in the energy is $`\sum_{v \in S} \mathrm{Im}\,(1/\zeta_v) > 0`$. If the energy is in $`\mathbb{H}`$ and only finitely many walks continue $`\gamma`$, then $`m_\gamma \in \mathbb{H}`$ by induction over the length of these walks. So all $`m_\gamma`$ are in $`\mathbb{H}`$, and Lemma 2 applies. ∎

Let $`|S| \ge 2`$. A **certificate** for $`S`$ consists of parameters $`(D, a)`$ and conducting energies $`E_1, \dots, E_{|S| - 1}`$ for $`S`$ such that $`E_j`$ has the phase $`j\pi`$, and $`E_1 < E_j`$ for $`j \ge 2`$. By Lemma 8 and the intermediate value theorem there is also a certificate for all parameters near $`(D, a)`$. So we may assume that all weights are positive (Lean: `Cert`, `Cert.exists_pos`).

> **Lemma 9.** If $`V`$ has a certificate, then $`\sigma(H_\theta)`$ is an interval for a nonempty open set of $`\theta \in \Theta`$.
>
> Lean: `Cond.eventually_no_gap`.

*Proof.* Let the certificate have the positive weights $`a_e = w_e^2`$, let $`\delta > 0`$ be small, and let $`\theta`$ be close to $`(D, w)`$. For $`k = 1, \dots, n - 1`$ all energies in $`[E_k - \delta, E_k + \delta]`$ are conducting for $`\theta`$, and their phase is less than $`k\pi`$ at the left end and larger than $`k\pi`$ at the right end. By Lemma 8 this phase is the limit of $`\Phi(x + iy)`$ for $`y \to 0`$.

Suppose that $`H_\theta`$ has a gap. By Lemma 3 it contains a point $`x`$ with $`\Phi(x + iy) \to k\pi`$ and $`1 \le k \le n - 1`$. Since $`\Phi(\cdot + iy)`$ is increasing, $`x`$ is in $`(E_k - \delta, E_k + \delta)`$. So $`\mathrm{Im}\,(1/\zeta_v(x + iy))`$ has a positive limit. But $`x \notin \sigma(H_\theta)`$, so this limit is $`0`$. This is a contradiction. ∎

## 5. Adding a vertex

> **Lemma 10.** Let $`|S| \ge 2`$, and let $`v \notin S`$ be joined to a vertex of $`S`$ by an edge. If $`S`$ has a certificate, then $`S \cup \{v\}`$ has one. So if some $`S`$ with $`|S| \ge 2`$ has a certificate, then $`V`$ has one.
>
> Lean: `Cond.persist`, `Cond.split`, `Cert.insert`, `Cert.extend`.

*Proof.* Let $`(D, a)`$, $`E_1, \dots, E_{|S|-1}`$ be a certificate with positive weights. We give $`v`$ the potential $`y_0`$ and multiply the weights of the edges at $`v`$ by a small number $`c > 0`$.

*The parameter $`q`$.* For the darts with $`t(\gamma) = v`$ we use $`\hat m_\gamma = c\, m_\gamma`$ as unknowns. With $`q = c/(y_0 - E)`$ the equations for these darts are

```math
\hat m_\gamma \Big( 1 - q \sum_{s(\gamma') = v,\ \gamma' \neq \bar\gamma} a_{\gamma'} m_{\gamma'} \Big) = q,
```

and the other equations contain only $`\hat m_\gamma`$ and the old weights. So the equations depend only on $`E`$ and $`q`$. For $`q = 0`$ they say that $`\hat m_\gamma = 0`$, and the others are the equations for $`S`$. Let $`E_0`$ be one of the $`E_j`$. The linearized equations at $`(E_0, 0)`$ have only the zero solution, so by the implicit function theorem there is a solution for all $`(E, q)`$ near $`(E_0, 0)`$. Let

```math
\hat\phi(E, q) = -\sum_{u \in S} \arg \zeta_u - \arg(1 - q\Sigma) + \sum_e \arg \kappa_e, \qquad \Sigma = \sum_{s(\gamma) = v} a_\gamma m_\gamma .
```

As in Lemma 3 (a) one finds that $`\partial \hat\phi / \partial E > 0`$ and $`\partial \hat\phi / \partial q = \mathrm{Im}\, \Sigma > 0`$ at $`(E_0, 0)`$. Here $`\mathrm{Im}\, \Sigma > 0`$ because $`m_\gamma = 1/\zeta_{t(\gamma)}`$ for the darts from $`v`$ to $`S`$ at $`q = 0`$. For $`q \neq 0`$ we have $`\zeta_v = (y_0 - E)(1 - q\Sigma)`$. This is in the lower half plane, and its argument is $`\arg(1 - q\Sigma)`$ if $`E < y_0`$ and $`\arg(1 - q\Sigma) - \pi`$ if $`E > y_0`$. So $`E`$ is a conducting energy for $`S \cup \{v\}`$ with the phase

```math
\hat\phi(E, q) \quad (E < y_0), \qquad \hat\phi(E, q) + \pi \quad (E > y_0), \qquad q = \frac{c}{y_0 - E}. \qquad\qquad (10)
```

We also have to check the third condition in the definition for the darts $`\gamma`$ that have infinitely many continuations in $`S \cup \{v\}`$. If there are already infinitely many in $`S`$, then $`m_\gamma \in \mathbb{H}`$ for $`q = 0`$ and also for small $`q`$. If $`t(\gamma) = v`$, then there is another edge from $`v`$ to $`S`$, and $`\mathrm{Im}\, \hat m_\gamma > 0`$ for small $`q \neq 0`$ by the equation above. In the remaining case the walks in $`S`$ that continue $`\gamma`$ are finite in number, and one of them can be continued to $`v`$ and back to $`S`$. Induction over the length of these walks gives $`m_\gamma \in \mathbb{H}`$.

*Choice of the parameters.* Let $`y_0 = E_1 + d`$ with a small $`d > 0`$. In particular $`y_0 < E_j`$ for $`j \ge 2`$. We choose $`c`$ small compared with $`d`$. For $`j \ge 2`$ and $`E`$ near $`E_j`$ the number $`q`$ is close to $`0`$, so $`\hat\phi`$ takes the value $`j\pi`$ near $`E_j`$. This gives a conducting energy with the phase $`(j + 1)\pi`$.

Now let $`E`$ be near $`E_1`$. Fix small numbers $`\delta > 0`$ and $`Q > 0`$ such that $`\hat\phi(E_1 - \delta, q) < \pi < \hat\phi(E_1 + \delta, q)`$ for $`|q| \le Q`$ and $`\hat\phi(E_1, -Q) < \pi < \hat\phi(E_1, q)`$ for $`0 < q \le Q`$.

- For $`E \in [E_1 - \delta, E_1]`$ we have $`0 < q \le c/d \le Q`$. So $`\hat\phi`$ is less than $`\pi`$ at the left end and larger than $`\pi`$ at the right end. This gives a conducting energy $`E' < E_1`$ with the phase $`\pi`$.
- For $`E \in [y_0 + c/Q,\ E_1 + \delta]`$ we have $`-Q \le q < 0`$, and $`q = -Q`$ at the left end. If $`d`$ and $`c/Q`$ are small, the left end is close to $`E_1`$, and $`\hat\phi < \pi`$ there. At the right end $`\hat\phi > \pi`$. This gives a conducting energy $`E'' > E_1`$ with the phase $`2\pi`$.

So we have conducting energies with the phases $`\pi, 2\pi, 3\pi, \dots, |S|\pi`$, and the first of them is the smallest. The second claim follows by induction, since $`G`$ is connected. ∎

## 6. Two disjoint cycles

> **Lemma 11.** Let $`S`$ be the set of vertices of two disjoint cycles. Then $`S`$ has a certificate.
>
> Lean: `CycleIn.exists_cert_two`.

*Proof.* We give the edges of the two cycles the weight $`1`$ and all other edges the weight $`0`$. Let the first cycle have the length $`\ell`$ and the potential $`0`$. For $`E = -2\cos\vartheta`$ with $`0 < \vartheta < \pi`$ the numbers $`m_\gamma = e^{i\vartheta}`$ solve the equations on this cycle. Then $`\zeta_v = -2i \sin\vartheta`$ and $`\kappa_e = -2i \sin\vartheta\, e^{i\vartheta}`$, and the cycle contributes $`\ell\, \tfrac{\pi}{2} + \ell(\vartheta - \tfrac{\pi}{2}) = \ell\vartheta`$ to the phase. The linearized equations are $`d_\gamma = e^{2i\vartheta} d_{\gamma'}`$, where $`\gamma'`$ is the next dart. They have a nonzero solution only if $`\ell\vartheta \in \pi\mathbb{Z}`$.

Let the second cycle have the length $`\ell'`$ and the potential $`s`$, with a small $`s > 0`$ and $`E = s - 2\cos\vartheta'`$. For $`E \in (s - 2, 2)`$ the phase is $`\ell\vartheta + \ell'\vartheta'`$. It is increasing, it is less than $`\pi`$ near the left end and larger than $`(\ell + \ell' - 1)\pi`$ near the right end. So it takes the values $`\pi, \dots, (\ell + \ell' - 1)\pi`$. If at such an energy one of the numbers $`\ell\vartheta`$, $`\ell'\vartheta'`$ is in $`\pi\mathbb{Z}`$, then both are. This is only possible for finitely many $`s`$, which we avoid. ∎

## 7. A cycle with chords

Let $`\ell \ge 3`$, and let $`x \mapsto v_x`$, $`x \in \mathbb{Z}/\ell`$, be the vertices of a cycle in $`G`$. The **chords** are all other edges $`\{v_a, v_b\}`$ between vertices of the cycle. They can be parallel to edges of the cycle. Consider the condition

```math
\text{for all } j, r \in \mathbb{Z}/\ell \text{ with } j \neq 0 \text{ there is a chord } \{v_a, v_b\} \text{ with } ja \neq jr \text{ and } jb \neq jr. \qquad\qquad (11)
```

> **Proposition 12.** If (11) holds, then the set of vertices of the cycle has a certificate.
>
> Lean: `CycleIn.exists_cert_chords`.

*Proof.* We take $`D = 0`$, the weight $`1`$ for the edges of the cycle, the weight $`c`$ for the chords with a small $`c > 0`$, and the weight $`0`$ for all other edges. Let $`j \in \{1, \dots, \ell - 1\}`$, $`\vartheta = \pi j / \ell`$, $`s = \sin\vartheta > 0`$ and $`E_j = -2\cos\vartheta`$. We look for a conducting energy $`E = E_j + c\xi`$ with the phase $`j\pi`$, where $`\xi`$ is small. Since $`E_1 < E_2 < \dots`$, this gives a certificate.

*The equations.* Let $`R_x`$ and $`L_x`$ be the values $`m_\gamma`$ for the darts of the cycle from $`v_{x-1}`$ to $`v_x`$ and from $`v_{x+1}`$ to $`v_x`$. Let $`Q_\gamma`$ be the values for the darts of the chords, and let $`V_x`$ be the sum of $`Q_\gamma`$ over all chord darts that start at $`v_x`$. The equations are

```math
\begin{aligned}
\frac{1}{R_x} &= -E - R_{x+1} - cV_x, \qquad \frac{1}{L_x} = -E - L_{x-1} - cV_x, \\
\frac{1}{Q_\gamma} &= -E - R_{y+1} - L_{y-1} - c(V_y - Q_{\bar\gamma}) \quad (v_y = t(\gamma)).
\end{aligned} \qquad\qquad (12)
```

*Solutions for $`c = 0`$.* Let $`\alpha, \beta \in \mathbb{C}`$ with $`|\alpha|^2 - |\beta|^2 = 1`$ and $`f_x = \alpha e^{i\vartheta x} + \beta e^{-i\vartheta x}`$. Then $`f_{x+1} + f_{x-1} = 2\cos\vartheta\, f_x`$, $`f_{x+\ell} = (-1)^j f_x`$ and $`\mathrm{Im}\,(f_x \bar f_{x-1}) = s`$. So

```math
R_x = \frac{f_x}{f_{x-1}}, \qquad L_x = \frac{\bar f_x}{\bar f_{x+1}}, \qquad Q_\gamma = \frac{i}{2s}\, |f_y|^2 \quad (v_y = t(\gamma)) \qquad\qquad (13)
```

solve (12) for $`c = 0`$, and all these numbers are in $`\mathbb{H}`$. So there is a two parameter family of solutions, and we have to find the right one.

*The rescaled equations.* If we replace $`f_x`$ by $`f_x + \zeta \bar f_x`$ in the formula for $`R_x`$, and $`\bar f_x`$ by $`\bar f_x + \zeta' f_x`$ in the formula for $`L_x`$, with small complex numbers $`\zeta, \zeta'`$, the first two equations in (12) still hold for $`c = 0`$. We write the unknowns $`R_x`$, $`L_x`$ as a member of this family plus $`c\rho_x`$ and $`c\rho'_x`$, with $`\rho_0 = \rho'_0 = 0`$. Then the first two equations in (12) can be divided by $`c`$. The new equations for $`\zeta, \zeta', \rho, \rho', Q`$ are smooth in $`c`$ and $`\xi`$ also at $`c = 0`$. There the first one is

```math
\rho_x = R_x^2\, (\rho_{x+1} + \xi + V_x), \quad\text{that is,}\quad f_{x-1}^2\, \rho_x - f_x^2\, \rho_{x+1} = f_x^2\, (\xi + V_x).
```

It can be solved for $`\rho`$ if and only if $`\sum_x f_x^2 (\xi + V_x) = 0`$. In the same way the second one can be solved if and only if $`\sum_x \bar f_x^2 (\xi + V_x) = 0`$. For $`\xi = \zeta = \zeta' = 0`$ and $`Q`$ as in (13), both conditions say that

```math
\sum_{\{v_a, v_b\}} \big( f_a^2\, |f_b|^2 + f_b^2\, |f_a|^2 \big) = 0, \qquad\qquad (14)
```

where the sum runs over the chords.

*The function of the chords.* Let $`\Psi(\alpha, \beta) = \sum |f_a|^2 |f_b|^2`$, where the sum runs over the chords, and let $`\omega_x = e^{2i\vartheta x}`$. Then $`|f_x| = |\alpha\omega_x + \beta|`$, and $`\omega_x = \omega_y`$ if and only if $`jx = jy`$. On the compact set $`|\alpha| = 1`$, $`|\beta| \le 1`$ the function $`\Psi`$ has no zero: otherwise every chord would have an end $`v_x`$ with $`\omega_x = -\beta/\alpha`$, which contradicts (11). So $`\Psi \ge \text{const} \cdot |\alpha|^4`$ for $`|\beta| \le |\alpha|`$, and $`\Psi`$ has a minimum on the set $`|\alpha|^2 - |\beta|^2 = 1`$. Let $`(\alpha, \beta)`$ be a point where the minimum is attained. For $`z \in \mathbb{C}`$ and real $`t`$ we replace $`(\alpha, \beta)`$ by $`(\alpha + tz\bar\beta,\ \beta + tz\bar\alpha)`$. Then $`f_x`$ becomes $`f_x + tz\bar f_x`$, and $`|\alpha|^2 - |\beta|^2`$ is multiplied by $`1 - t^2|z|^2`$. So the derivative of $`\Psi`$ at $`t = 0`$ is zero, that is, $`2\, \mathrm{Re}\, \big( \bar z \sum (f_a^2 |f_b|^2 + f_b^2 |f_a|^2) \big) = 0`$ for all $`z`$. This is (14).

*The solution is not degenerate.* Consider the derivative of the rescaled equations in the unknowns at this point, for $`c = \xi = 0`$. By the conditions above it is injective if the derivative of

```math
\Big( \sum_x f_x^2\, V_x,\ \sum_x \bar f_x^2\, V_x \Big)
```

in $`(\zeta, \zeta')`$ is injective, where $`f_x`$ changes by $`\zeta\bar f_x`$, $`\bar f_x`$ changes by $`\zeta' f_x`$ and $`Q_\gamma = \frac{i}{2s} f_y \bar f_y`$ changes accordingly; the change of the factor $`1/(2s)`$ does not matter because of (14). With $`P_x = f_x^2`$ this derivative is, up to the factor $`\frac{i}{2s}`$, the matrix

```math
\begin{pmatrix} M & N \\ \bar N & M \end{pmatrix}, \qquad M = \sum \big( 4\, |P_a| |P_b| + 2\, \mathrm{Re}\,(P_a \bar P_b) \big), \qquad N = 2 \sum P_a P_b .
```

We show that $`|N| < M`$. Let $`|\nu| = 1`$ with $`\bar\nu^2 N = |N|`$, and let $`A_x = \bar\nu P_x`$. Then

```math
M - |N| = \sum \big( 4\, |A_a| |A_b| + 2\, \mathrm{Re}\,(A_a \bar A_b) - 2\, \mathrm{Re}\,(A_a A_b) \big) = 4 \sum \big( |A_a| |A_b| + \mathrm{Im}\, A_a\, \mathrm{Im}\, A_b \big) \ge 0 .
```

In the case of equality, for every chord one of the numbers $`A_a`$, $`A_b`$ is a positive multiple of $`i`$, and the other one is a negative multiple. But if $`A_x`$ and $`A_y`$ are both positive multiples of $`i`$, then $`P_x / |P_x| = P_y / |P_y|`$, and since

```math
\frac{P_x}{|P_x|} = \frac{f_x}{\bar f_x} = \frac{\alpha\omega_x + \beta}{\bar\beta\omega_x + \bar\alpha}
```

is an injective function of $`\omega_x`$, we get $`\omega_x = \omega_y`$. So all chords have an end with the same value of $`\omega`$, which contradicts (11).

*Conducting energies.* By the implicit function theorem the rescaled equations have a solution for small real $`c`$ and $`\xi`$ that depends continuously on $`(c, \xi)`$. For small $`c > 0`$ it gives a solution of (12) with all values in $`\mathbb{H}`$ and $`\mathrm{Im}\, \zeta_{v_x} < 0`$. For $`c > 0`$ the change from the old to the new unknowns is invertible, so the linearized equations have only the zero solution. Hence $`E_j + c\xi`$ is a conducting energy. Let $`\phi(c, \xi)`$ be its phase.

*The phase.* For $`c = \xi = 0`$ we have $`\zeta_{v_x} = -2is/|f_x|^2`$ and $`\kappa_e = 1 - R_{x+1}L_x = -2is/(f_x \bar f_{x+1})`$ for the edge $`e`$ from $`v_x`$ to $`v_{x+1}`$. Therefore

```math
\phi(0, 0) = \ell\, \frac{\pi}{2} + \sum_x \Big( \arg(f_{x+1} \bar f_x) - \frac{\pi}{2} \Big) = \sum_x \arg \frac{f_{x+1}}{f_x} = \ell\vartheta = j\pi .
```

Here all arguments are in $`(0, \pi)`$, and the sum does not depend on $`\alpha, \beta`$ as long as $`|\beta| < |\alpha|`$; so we may take $`\beta = 0`$. As in Lemma 3 (a), only the explicit derivatives contribute to the derivative of the phase. With $`g_x = 1/\zeta_{v_x} = \frac{i}{2s}|f_x|^2`$ we get at $`c = \xi = 0`$

```math
\frac{\partial \phi}{\partial c} = \mathrm{Im} \sum_{\{v_a, v_b\}} (2 g_a g_b - g_a g_b) = -\frac{1}{4s^2}\, \mathrm{Im} \sum_{\{v_a, v_b\}} |f_a|^2 |f_b|^2 = 0, \qquad \frac{1}{c} \cdot \frac{\partial \phi}{\partial \xi} \to \sum_x \mathrm{Im}\, g_x > 0 .
```

So $`\phi(c, 0) = j\pi + o(c)`$, and for a small fixed $`\xi_0 > 0`$ and small $`c > 0`$ we have $`\phi(c, -\xi_0) < j\pi < \phi(c, \xi_0)`$. By the intermediate value theorem some $`E_j + c\xi`$ with $`|\xi| < \xi_0`$ is a conducting energy with the phase $`j\pi`$. For small $`c`$ this holds for all $`j`$ at the same time (Lean: `exists_min`, `crit_nondeg`, `exists_cond`). ∎

## 8. Graphs without two disjoint cycles

> **Proposition 13.** Let $`G`$ be a multigraph without loops that is not bipartite and has minimum degree at least three. Suppose that $`G`$ has no two disjoint cycles, and that no vertex lies on every cycle. Then there are an edge $`ab`$ and a path $`Q`$ in $`G - \{a, b\}`$ such that both ends $`x, y`$ of $`Q`$ are joined to $`a`$ and to $`b`$, and one of the following holds.
>
> (i) There are two edges between $`a`$ and $`b`$. If $`Q`$ has only one vertex $`x`$, there are also two edges between $`a`$ and $`x`$ and two edges between $`b`$ and $`x`$.
>
> (ii) $`Q`$ has $`k \ge 2`$ vertices, and either $`k + 2`$ is not divisible by $`3`$, or $`a`$ is joined to the second vertex of $`Q`$.
>
> Lean: `Core.Theta`, `Core.Gr.hasTheta`.

The condition (11) holds for the cycle that consists of $`a`$, $`Q`$ and $`b`$. Indeed, let $`\ell = k + 2`$ and number the vertices such that $`a, x, \dots, y, b`$ are $`0, 1, \dots, -2, -1`$. Suppose that $`j \neq 0`$ and that every chord has an end $`v_z`$ with $`jz = r'`$, where $`r' = jr`$. If $`k = 1`$, then $`\ell = 3`$ and every pair of vertices is joined by a chord. Since $`z \mapsto jz`$ is injective, this is impossible. If $`k \ge 2`$, there are the chords $`\{0, -2\}`$ and $`\{-1, 1\}`$. So $`r' \in \{0, -2j\}`$ and $`r' \in \{-j, j\}`$. Since $`j \neq 0`$, this gives $`r' = -2j = j`$ and $`3j = 0`$. In case (i) there is also the chord $`\{0, -1\}`$, so $`j = 0`$ or $`2j = 0`$, and with $`3j = 0`$ we get $`j = 0`$. In case (ii) either $`3`$ is invertible modulo $`\ell`$, or there is the chord $`\{0, 2\}`$, so $`j = 0`$ or $`j = 2j`$. In all cases $`j = 0`$, a contradiction (Lean: `cert_of_theta`).

*Proof of Proposition 13.* We use the following facts. If $`Z`$ is a cycle, then $`G - Z`$ is a forest. The end of a longest path in a forest has at most one neighbour in this forest, and it is joined to it by only one edge. If $`x, z, t, \dots`$ is a longest path in a forest and $`w \neq x, t`$ is a neighbour of $`z`$ in the forest, then $`w, z, t, \dots`$ is also a longest path. If $`G`$ has no double edges, then for a vertex $`v`$ and two vertices $`p, q`$ there is a neighbour of $`v`$ different from $`p`$ and $`q`$.

*Double edges.* Suppose that there are two edges between $`a`$ and $`b`$. There are a cycle that avoids $`a`$ and a cycle that avoids $`b`$. They have a common vertex, so $`G - \{a, b\}`$ is not empty. Let $`Q`$ be a longest path in this forest, with the ends $`x, y`$.

Let $`Q`$ have at least two vertices. Then $`x`$ has exactly one neighbour outside $`\{a, b\}`$, by a simple edge. Suppose that $`x`$ is not joined to $`b`$. Then there are two edges between $`x`$ and $`a`$. A cycle that avoids $`a`$ has a common vertex with this cycle of length two, so it goes through $`x`$. But it can only use one edge at $`x`$, a contradiction. So $`x`$ is joined to $`b`$, and in the same way to $`a`$. The same holds for $`y`$, and we are in case (i).

Let $`Q`$ have only one vertex. Then there are no edges in $`G - \{a, b\}`$. Let $`x`$ be a common vertex of a cycle that avoids $`b`$ and a cycle that avoids $`a`$. The first cycle uses two edges between $`x`$ and $`a`$, the second one uses two edges between $`x`$ and $`b`$. This is again case (i), with the path $`x`$.

*Triangles.* Suppose that there are no double edges, and let $`abc`$ be a triangle. By the last fact $`G - \{a, b, c\}`$ is not empty. Let $`P`$ be a longest path in this forest, with the ends $`x, y`$. Each end has at least two neighbours in $`\{a, b, c\}`$.

If $`P`$ has only one vertex $`x`$, it is joined to $`a`$, $`b`$ and $`c`$. We take the edge $`ab`$ and the path $`x, c`$, and $`k + 2 = 4`$. Now let $`P`$ have at least two vertices.

If the ends of $`P`$ have neighbours in different pairs, say $`x`$ is joined to $`a, b`$ and $`y`$ to $`a, c`$, we take the edge $`ac`$ and the path that consists of $`b`$ and $`P`$. Its ends $`b`$ and $`y`$ are joined to $`a`$ and $`c`$, and $`a`$ is joined to its second vertex $`x`$. This is case (ii).

Otherwise both ends are joined to the same two vertices, say $`a`$ and $`b`$. If the number of vertices of $`P`$ plus $`2`$ is not divisible by $`3`$, we are in case (ii) with the edge $`ab`$ and the path $`P`$. If it is, then $`P`$ has at least four vertices. Let $`x, z, t`$ be the first three of them, and let $`w \neq x, t`$ be a neighbour of $`z`$.

- If $`w`$ is $`a`$ or $`b`$, we are in case (ii) with the path $`P`$, after an exchange of $`a`$ and $`b`$ if necessary.
- If $`w = c`$, we take the edge $`ab`$ and the path $`x, z, c`$, and $`k + 2 = 5`$.
- Otherwise $`w, z, t, \dots`$ is also a longest path in $`G - \{a, b, c\}`$, so $`w`$ is joined to two of the vertices $`a, b, c`$. If these can be chosen as $`a, b`$, we take the edge $`ab`$ and the path $`x, z, w`$, and $`k + 2 = 5`$. Otherwise $`w`$ is joined to $`c`$ and, say, to $`a`$. Then $`w, a, c`$ is a triangle, and $`b`$ and $`P`$ form a cycle. These cycles are disjoint, a contradiction.

*No double edges and no triangles.* In this case we show that $`G`$ is bipartite, which is a contradiction.

**Step 1.** *Let $`h, k`$ be vertices such that every cycle contains $`h`$ or $`k`$. Then $`G`$ is bipartite.* Let $`F`$ be the forest $`G - \{h, k\}`$. If it is empty, the claim is clear. Let $`P`$ be a longest path in $`F`$ with the ends $`x, y`$. Since the degree of $`x`$ is at least three, $`x`$ is joined to $`h`$, to $`k`$ and to the next vertex $`u`$ of $`P`$, and $`h \neq k`$. Since there are no triangles, $`u`$ is not joined to $`h`$ or $`k`$. So $`u`$ is not an end of $`P`$. Let $`t`$ be the next vertex and let $`w \neq x, t`$ be a neighbour of $`u`$. Then $`w \in F`$ and $`w, u, t, \dots`$ is also a longest path. So $`w`$ is joined to $`h`$ and $`k`$, and $`h, x, u, w`$ is a cycle.

If $`P`$ has more than three vertices, we find in the same way a cycle $`k, y, u', w'`$ at the other end of $`P`$. The two cycles are disjoint because $`F`$ is a forest, a contradiction. So $`P = x, u, y`$.

We claim that all vertices except $`h, k, u`$ are joined to $`u`$. Otherwise let $`R`$ be a longest path in the forest $`F'`$ of all vertices of $`F`$ that are different from $`u`$ and not joined to $`u`$. Let $`r`$ be an end of $`R`$. If $`r`$ had a neighbour $`v`$ in $`F`$ outside $`F'`$, then $`v`$ would be joined to $`u`$, and $`r, v, u, x`$ would be a path in $`F`$ that is longer than $`P`$. So $`r`$ has at most one neighbour in $`F`$. Hence it has exactly one, $`R`$ has at least two vertices, and $`r`$ is joined to $`k`$. The same holds for the other end of $`R`$. So $`k`$ and $`R`$ form a cycle that is disjoint from $`h, x, u, w`$, a contradiction.

Since there are no triangles, no two of the vertices that are joined to $`u`$ are joined to each other, and no two of the vertices $`h, k, u`$ are joined to each other. So $`G`$ is bipartite.

**Step 2.** We say that a vertex is a *leaf at* $`h, k`$ if it is joined to $`h`$, to $`k`$ and to at most one further vertex. *If there are two different leaves $`x, y`$ at the same two vertices $`h \neq k`$, then $`G`$ is bipartite.* Indeed, a cycle that contains neither $`h`$ nor $`k`$ cannot go through $`x`$ or $`y`$. So it is disjoint from the cycle $`h, x, k, y`$, a contradiction. Hence every cycle contains $`h`$ or $`k`$, and Step 1 applies.

**Step 3.** *A shortest cycle $`Z`$ has length four.* Suppose that it is longer. Then a vertex outside $`Z`$ has at most one neighbour on $`Z`$, because two neighbours would give a shorter cycle. And $`Z`$ has no chords, so there are vertices outside $`Z`$. The end of a longest path in the forest $`G - Z`$ has at most one neighbour outside $`Z`$ and at most one on $`Z`$. This contradicts the minimum degree.

**Step 4.** Let $`Z = a, b, c, d`$ be a cycle of length four, and let $`P`$ be a longest path in the forest $`G - Z`$, with the ends $`x, y`$. A vertex outside $`Z`$ with at most one neighbour outside $`Z`$ has at least two neighbours on $`Z`$. Since there are no triangles, these are either $`a, c`$ or $`b, d`$. So it is a leaf at $`a, c`$ or at $`b, d`$, and it has exactly one neighbour outside $`Z`$. In particular this holds for $`x`$ and $`y`$, and $`P`$ has at least two vertices. If a third vertex is an end of a longest path in $`G - Z`$, or if $`x`$ and $`y`$ are leaves at the same pair, then Step 2 applies. So let $`x`$ be a leaf at $`a, c`$ and $`y`$ a leaf at $`b, d`$.

Let $`P`$ have at least three vertices, let $`x, z, t`$ be the first three of them, and let $`w \neq x, t`$ be a neighbour of $`z`$. Since there are no triangles, $`w`$ is not $`a`$ or $`c`$. If $`w = b`$, then the part of $`P`$ from $`z`$ to $`y`$ forms a cycle with $`b`$, and it is disjoint from the cycle $`x, a, d, c`$. This is a contradiction. The case $`w = d`$ is similar. So $`w`$ is outside $`Z`$, and $`w, z, t, \dots`$ is a longest path in $`G - Z`$. So $`w`$ is a third end.

Let $`P = x, y`$. Suppose that there is another vertex $`w`$ outside $`Z`$. It must have a neighbour $`w'`$ outside $`Z`$, since otherwise it would have three neighbours on $`Z`$. Then $`w, w'`$ is also a longest path, and $`w`$ is a third end. If there is no other vertex, then $`G`$ is bipartite with the two classes $`\{x, b, d\}`$ and $`\{y, a, c\}`$. ∎

## 9. Proof of (B)

Let $`G`$ be as in (B). If $`G`$ has two disjoint cycles, their vertices have a certificate by Lemma 11. Otherwise Proposition 13 gives a cycle that satisfies (11), and its vertices have a certificate by Proposition 12. By Lemma 10 there is a certificate for $`V`$, and Lemma 9 proves the claim (Lean: `exists_base`, `partB`). ∎

## 10. Remarks

1. By (A), Conjecture 10.4 of N. Avni, J. Breuer and B. Simon, [arXiv 1911.02612](https://arxiv.org/abs/1911.02612), holds for every graph with a vertex on all cycles: all $`n - 1`$ gaps are open for a dense open set of parameters. For general graphs the conjecture is false.
2. The proof of (B) uses that $`G`$ is not bipartite only at the end of Section 8. The bipartite graphs that occur there are the graphs $`K_{3,m}`$ with $`m \ge 3`$. So a connected bipartite graph of minimum degree at least three without a vertex on all cycles also has the property in (B), except possibly $`K_{3,m}`$. We do not decide these cases. This remark is not part of the formal proof.
3. A theorem of L. Lovász (Mat. Lapok 16 (1965), 289–299) describes all multigraphs of minimum degree at least three without two disjoint cycles. The earlier proof uses it. Proposition 13 is a weaker statement with a direct proof.
4. Regular graphs: Theorem 12.8 of Watanabe's paper, and independently S. Kang, [Zenodo 23919706](https://doi.org/10.5281/zenodo.23919706). Graphs with two vertices: A. Figà-Talamanca and T. Steger; J. Garza-Vargas and A. Kulkarni, [arXiv 1912.10137](https://arxiv.org/abs/1912.10137). Problem 7.2 of the last paper asks more generally for which graphs and parameters the spectrum is connected.
5. The fact that the labels in Lemma 3 are integers is known as gap labelling (T. Sunada; Avni, Breuer and Simon). The formal proof does not use $`C^*`$-algebras.
