// The body of this file is generated from PROOF.md, so the formulas are in LaTeX notation (package mitex).
#import "@preview/mitex:0.2.7": mi, mitex
#set document(title: "Gapless periodic Jacobi operators on trees", author: "Constantin Mihai-Valentin", keywords: ("periodic Jacobi matrices", "universal cover", "spectral gaps", "gap labelling", "disjoint cycles", "formal verification in Lean 4"))
#set page(paper: "a4", margin: (x: 2.3cm, y: 1.9cm), numbering: "1")
#set text(font: "New Computer Modern", size: 10.5pt, lang: "en")
#set par(justify: true, leading: 0.62em)
#set heading(numbering: "1.")
#show heading: set block(above: 1.4em, below: 0.8em)
#show heading: set text(size: 12pt)
#show link: set text(fill: rgb("#1f4e8c"))
#set math.equation(numbering: none)
#let eq(tag, body) = grid(columns: (1fr, auto, 1fr), align: (left, center + horizon, right + horizon), [], body, [(#tag)])
#let stmt(name, body) = block(width: 100%, above: 1.1em, below: 1.1em)[*#name.* #emph(body)]
#let proof(head, body) = block(above: 1.1em, below: 1.1em)[_#head._ #body #h(1fr) $square$]

#align(center)[
  #text(size: 15.5pt, weight: "bold")[Gapless periodic Jacobi operators on trees]
  #v(0.3em)
  On Problem 16.4 of Watanabe, arXiv:2611.29381
  #v(0.3em)
  #text(size: 11.5pt)[Constantin Mihai-Valentin]
  #v(0.2em)
  #text(size: 9.5pt)[Draft of 25 December 2026 #sym.dot.c not refereed #sym.dot.c #link("https://github.com/mihai14feb/jacobi-trees-gapless-spectrum")[github.com/mihai14feb/jacobi-trees-gapless-spectrum]]
]
#v(0.6em)
#block(inset: (x: 1.1cm))[
  #set text(size: 9.8pt)
  *Abstract.* A potential on the vertices and positive weights on the edges of a finite connected graph define a periodic Jacobi operator on the universal cover of the graph. Watanabe asked whether every connected nonbipartite graph of minimum degree at least three has a nonempty open set of such parameters for which the spectrum is an interval. We show that this is true if and only if no vertex of the graph lies on every cycle. So the answer is yes for simple graphs. It is no for multigraphs, and a triangle with two doubled edges is a counterexample. If some vertex lies on every cycle, the maximal number of gaps occurs for an open and dense set of parameters. The results are verified in Lean 4.

  *Keywords.* Periodic Jacobi matrices, universal cover, spectral gaps, gap labelling, disjoint cycles, formal verification in Lean 4.
]

= The result

Let #mi(`G = (V, E)`) be a finite connected multigraph without loops, with #mi(`n`) vertices. Parallel edges are allowed, and two parallel edges form a cycle of length two. The parameters are #mi(`\theta = (D, w)`) with a real number #mi(`D_v`) for every vertex and a number #mi(`w_e > 0`) for every edge. They form an open set #mi(`\Theta`) in a finite dimensional real vector space. The universal cover of #mi(`G`) is a tree. The parameters lift to this tree and define a bounded self-adjoint operator #mi(`H = H_\theta`) on its square summable functions, the periodic Jacobi operator:

#mitex(`(H \psi)(x) = D_x\, \psi(x) + \sum_{y \sim x} w_{xy}\, \psi(y).`)

A *gap* is a bounded component of the complement of the spectrum #mi(`\sigma(H)`). There are at most #mi(`n - 1`) gaps, see Lemma 3. Watanabe proved @watanabe[Theorem 12.8] that for nonbipartite regular graphs of degree at least three the spectrum is an interval for a nonempty open set of parameters. Problem 16.4 of @watanabe asks whether this holds for every connected nonbipartite graph of minimum degree at least three.


#stmt("Theorem 1")[Let #mi(`G`) be a finite connected multigraph without loops.

(A) If some vertex lies on every cycle of #mi(`G`), then the set of all #mi(`\theta \in \Theta`) for which #mi(`H_\theta`) has exactly #mi(`n - 1`) gaps is open and dense in #mi(`\Theta`).

(B) If #mi(`G`) is not bipartite, has minimum degree at least three, and no vertex lies on every cycle of #mi(`G`), then there is a nonempty open set of #mi(`\theta \in \Theta`) for which #mi(`\sigma(H_\theta)`) is an interval.]

So for a connected nonbipartite graph of minimum degree at least three the spectrum is an interval for a nonempty open set of parameters if and only if no vertex lies on every cycle.

- For *simple graphs* the answer to the question is yes: if one vertex is removed, the minimum degree is still at least two, so there is a cycle.
- For *multigraphs* the answer is no. Take a triangle and double the two edges at one vertex #mi(`h`). This graph is connected and not bipartite, its degrees are 4, 3, 3, and #mi(`h`) lies on every cycle.

Section 2 contains preparations. Part (A) is proved in Section 3, part (B) in Sections 4 to 9.

= Green functions, phase and labels

An edge with a direction is called a *dart*. A dart #mi(`\gamma`) goes from #mi(`s(\gamma)`) to #mi(`t(\gamma)`), and #mi(`\bar\gamma`) is the same edge with the other direction. Let #mi(`a_e = w_e^2`), and let #mi(`\mathbb{H}`) be the open upper half plane. For #mi(`z \in \mathbb{H}`) consider the equations

#eq(1, mitex(`m_\gamma \Big( D_v - z - \sum_{s(\gamma') = v,\ \gamma' \neq \bar\gamma} a_{\gamma'} m_{\gamma'} \Big) = 1 \qquad (v = t(\gamma))`))

for one complex number #mi(`m_\gamma`) for every dart. Put

#mitex(`\zeta_v = D_v - z - \sum_{s(\gamma) = v} a_\gamma m_\gamma, \qquad \kappa_e = 1 - a_e\, m_\gamma m_{\bar\gamma} \quad (\gamma \text{ on } e).`)

Then (1) says that #mi(`m_\gamma \zeta_{t(\gamma)} = \kappa_e`) for every dart #mi(`\gamma`) on #mi(`e`).


#stmt("Lemma 2")[For #mi(`z \in \mathbb{H}`) the equations (1) have exactly one solution #mi(`m(z)`) with all #mi(`m_\gamma \in \mathbb{H}`). The linearized equations at this solution have only the zero solution. The diagonal entry of #mi(`(H - z)^{-1}`) at a point over #mi(`v`) is #mi(`1/\zeta_v`), and the entry for this point and its neighbour along #mi(`\gamma`) is #mi(`- w_\gamma m_\gamma / \zeta_v`), where #mi(`s(\gamma) = v`).]

#proof("Proof")[The equations have the form #mi(`m = F(m)`) with #mi(`F(m)_\gamma = 1/(P_\gamma - (Bm)_\gamma)`), where the matrix #mi(`B`) has nonnegative entries and #mi(`\mathrm{Im}\, P_\gamma = -\mathrm{Im}\, z`). For #mi(`m, m' \in \mathbb{H}^N`) let #mi(`U(m, m')`) be the maximum of #mi(`\lvert m_\gamma - m_\gamma^{\prime}\rvert ^2 / (\mathrm{Im}\, m_\gamma\, \mathrm{Im}\, m_\gamma^{\prime})`). By the Cauchy–Schwarz inequality,

#mitex(`\lvert (Bm - Bm')_\gamma\rvert ^2 \le U(m, m')\ \mathrm{Im}\,(Bm)_\gamma\ \mathrm{Im}\,(Bm')_\gamma .`)

If the entries of #mi(`m`) and #mi(`m'`) are bounded by a constant, there is a number #mi(`k < 1`) with #mi(`\mathrm{Im}\,(Bm)_\gamma \le k\, (\mathrm{Im}\, z + \mathrm{Im}\,(Bm)_\gamma)`), and the same for #mi(`m'`). Since #mi(`\mathrm{Im}\, F(m)_\gamma = \lvert F(m)_\gamma\rvert ^2 (\mathrm{Im}\, z + \mathrm{Im}\,(Bm)_\gamma)`), we get #mi(`U(F(m), F(m')) \le k^2\, U(m, m')`). This proves uniqueness. All entries of #mi(`F(m)`) are bounded by #mi(`1 / \mathrm{Im}\, z`), and the entries of #mi(`F(F(m))`) lie in a compact subset of #mi(`\mathbb{H}`), so the iteration converges to a solution. If #mi(`d`) solves the linearized equations #mi(`d_\gamma = m_\gamma^2 (Bd)_\gamma`) and #mi(`q`) is the maximum of #mi(`\lvert d_\gamma\rvert  / \mathrm{Im}\, m_\gamma`), then #mi(`\lvert d_\gamma\rvert  \le \lvert m_\gamma\rvert ^2\, q\, \mathrm{Im}\,(Bm)_\gamma \le k q\, \mathrm{Im}\, m_\gamma`), so #mi(`q = 0`).

For the last claim let #mi(`\psi(x)`) be the product of #mi(`1/\zeta_v`) and the numbers #mi(`-w_\gamma m_\gamma`) along the path from the given point to #mi(`x`). By (1), #mi(`(H - z)\psi`) is the unit vector at the given point. Taking imaginary parts in (1) and summing over larger and larger balls, we get #mi(`\mathrm{Im}\, z\ \lVert\psi\rVert^2 \le \mathrm{Im}\,(1/\zeta_v)`). So #mi(`\psi`) is square summable.]


The *phase* is #mi(`\Phi(z) = -\sum_v \arg \zeta_v + \sum_e \arg \kappa_e`) with #mi(`\arg \in (-\pi, \pi]`). No argument is #mi(`\pi`), because #mi(`\zeta_v`) is in the lower half plane and #mi(`\kappa_e = m_\gamma \zeta_{t(\gamma)}`). Divided by #mi(`\pi n`), the phase tends to the integrated density of states when #mi(`z`) tends to the real line. We only need the following facts.


#stmt("Lemma 3")[(a) For fixed #mi(`y > 0`) the function #mi(`x \mapsto \Phi(x + iy)`) has the derivative #mi(`\sum_v \mathrm{Im}\,(1/\zeta_v) > 0`), and it tends to #mi(`0`) and to #mi(`n\pi`) for #mi(`x \to -\infty`) and #mi(`x \to \infty`).

(b) If #mi(`\Phi(x_2 + iy) - \Phi(x_1 + iy) \to 0`) for #mi(`y \to 0`), then #mi(`\sigma(H)`) has no point in #mi(`(x_1, x_2)`).

(c) Every gap contains a point #mi(`x`) with #mi(`\Phi(x + iy) \to k\pi`) for #mi(`y \to 0`), where #mi(`k \in \{1, \dots, n-1\}`). Different gaps have different #mi(`k`). In particular there are at most #mi(`n - 1`) gaps.]

#proof("Proof")[(a) Consider #mi(`L = -\sum_v \log \zeta_v + \sum_e \log \kappa_e`) as a function of #mi(`z`) and of independent variables #mi(`m_\gamma`). For #mi(`s(\gamma) = u`) we have #mi(`\partial L / \partial m_\gamma = a_\gamma / \zeta_u - a_\gamma m_{\bar\gamma} / \kappa_e = 0`) at the solution, because #mi(`m_{\bar\gamma} \zeta_u = \kappa_e`). So only the explicit dependence on #mi(`z`) counts, and #mi(`dL/dz = \sum_v 1/\zeta_v`). For #mi(`\lvert x\rvert  \to \infty`) all #mi(`m_\gamma`) tend to #mi(`0`) and #mi(`\zeta_v / x \to -1`), which gives the limits.

(b) Let #mi(`\delta`) be a unit vector at a point over #mi(`v`). By Lemma 2, #mi(`y\, \lVert (H - x - iy)^{-1} \delta \rVert^2 \le \mathrm{Im}\,(1/\zeta_v(x + iy))`), and by (a) the integral of the right side over #mi(`(x_1, x_2)`) tends to #mi(`0`). So the spectral measure of #mi(`\delta`) vanishes on #mi(`(x_1, x_2)`), for all these #mi(`\delta`).

(c) In a gap the diagonal Green functions are real and strictly increasing, so each of the #mi(`n`) functions has at most one zero there. Let #mi(`x`) be a point of the gap that is not a zero. For #mi(`y \to 0`) the numbers #mi(`\zeta_v(x + iy)`) and #mi(`m_\gamma(x + iy)`) have real limits, and by (1) the limits of #mi(`m_\gamma`) and #mi(`\zeta_v`) are not #mi(`0`). So #mi(`\arg \zeta_v`) tends to #mi(`0`) or #mi(`-\pi`), and #mi(`\arg \kappa_e = \arg m_\gamma + \arg \zeta_{t(\gamma)}`) tends to a multiple of #mi(`\pi`). Hence #mi(`\Phi(x + iy) \to k\pi`) with an integer #mi(`k`). If two gaps had the same #mi(`k`), then by (b) there would be no spectrum between them. If #mi(`k`) were #mi(`0`) or #mi(`n`), then by (a) and (b) there would be no spectrum on one side of #mi(`x`).]


= Proof of (A)

Let #mi(`h`) be a vertex on every cycle. We may assume #mi(`n \ge 2`). Then #mi(`F = G - h`) is a forest. Let #mi(`P`) be the set of edges at #mi(`h`)\; for #mi(`\gamma \in P`) let #mi(`v(\gamma)`) be its other end. Let #mi(`A`) be the symmetric matrix with rows and columns in #mi(`V \setminus \{h\}`), diagonal entries #mi(`D_v`), and the entry #mi(`w_e`) for every edge #mi(`e`) of #mi(`F`). For real #mi(`x`) that is not an eigenvalue of #mi(`A`) let

#mitex(`g = (A - x)^{-1}, \qquad K_{\gamma\delta} = w_\gamma w_\delta\, g_{v(\gamma) v(\delta)} \quad (\gamma, \delta \in P).`)

*Certificates.* Let #mi(`\sigma \in \{1, -1\}`). A *certificate* at #mi(`x`) with sign #mi(`\sigma`) consists of real numbers #mi(`B_\gamma \ge s_\gamma`) for #mi(`\gamma \in P`) such that for all #mi(`p \in P`)

#eq(2, mitex(`B_p + \sum_{\gamma \neq p} s_\gamma < \sigma (D_h - x),`))

#eq(3, mitex(`\sigma \sum_{\gamma, \delta} K_{\gamma\delta}\, \xi_\gamma \xi_\delta \le s_p\, \xi_p^2 + \sum_{\gamma \neq p} B_\gamma\, \xi_\gamma^2 \qquad \text{for all } \xi \in \mathbb{R}^P.`))


#stmt("Lemma 4")[If there is a certificate at #mi(`x`) with sign #mi(`\sigma`), then #mi(`x \notin \sigma(H)`), and the diagonal Green function #mi(`G_h(x)`) at #mi(`h`) satisfies #mi(`\big( \sigma (D_h - x) - \sum_\gamma s_\gamma \big)\, G_h(x)^2 \le \sigma\, G_h(x)`).]

#proof("Proof")[Remove all points over #mi(`h`) from the cover. Since #mi(`F`) is a forest, every component is a copy of a tree of #mi(`F`). For every #mi(`\gamma \in P`) with #mi(`v(\gamma)`) in this tree, the component is joined by a lift of #mi(`\gamma`) to exactly one point over #mi(`h`). Let #mi(`(H - x) \psi = \varphi`). On a component #mi(`\psi`) is given by #mi(`g`), by #mi(`\varphi`) and by the values #mi(`\xi_\gamma`) of #mi(`\psi`) at these points over #mi(`h`). We insert this in the equations at the points #mi(`i`) over #mi(`h`). If #mi(`\varphi = 0`) on the components, the result is

#mitex(`\sum_i \sigma (D_h - x)\, \lvert \psi_i\rvert ^2 - \sum_C \sigma \sum_{\gamma, \delta} K_{\gamma\delta}\, \mathrm{Re}\,(\bar\xi_\gamma \xi_\delta) = \sum_i \sigma\, \mathrm{Re}\,(\bar\psi_i \varphi_i),`)

where #mi(`C`) runs over the components, and #mi(`\gamma, \delta`) over the edges in #mi(`P`) that belong to #mi(`C`). Choose a root of the cover. If the path from the root to a component enters it through a lift of #mi(`p \in P`), we use (3) with this #mi(`p`). If the component contains the root, we use (3) with any #mi(`p`) and #mi(`s_p \le B_p`). A point #mi(`i`) over #mi(`h`) that is not the root has exactly one neighbour that is closer to the root; let #mi(`p`) be the edge to this neighbour. In the sum over the components #mi(`\lvert \psi_i\rvert ^2`) gets the coefficient #mi(`B_p`) from this edge and #mi(`s_\gamma`) from every other #mi(`\gamma \in P`). If the root is over #mi(`h`), its coefficient is #mi(`\sum_\gamma s_\gamma`). By (2) all these sums are smaller than #mi(`\sigma(D_h - x)`), and there are only finitely many of them. So for some #mi(`\mu > 0`)

#mitex(`\mu \sum_i \lvert \psi_i\rvert ^2 \le \sum_i \sigma\, \mathrm{Re}\,(\bar\psi_i \varphi_i).`)

If #mi(`\varphi`) does not vanish on the components, there are additional terms that are bounded by #mi(`\tfrac{\mu}{2} \sum_i \lvert \psi_i\rvert ^2 + C \lVert\varphi\rVert^2`). In all cases #mi(`\lVert\psi\rVert \le C' \lVert\varphi\rVert`) for all square summable #mi(`\psi`), and since #mi(`H`) is self-adjoint, #mi(`x \notin \sigma(H)`). For the second claim take a root over #mi(`h`) and let #mi(`\varphi`) be the unit vector at the root. Then #mi(`\psi`) has the value #mi(`G_h(x)`) at the root. We keep only the term of the root on the left side.]


The next lemma gives certificates near the eigenvalues of #mi(`A`).


#stmt("Lemma 5")[Let #mi(`\lambda`) be a simple eigenvalue of #mi(`A`) with the unit eigenvector #mi(`\chi`), and let #mi(`c_\gamma = w_\gamma\, \chi_{v(\gamma)}`). Suppose that #mi(`c \neq 0`) and that #mi(`2 c_q^2 \neq \sum_\gamma c_\gamma^2`) for all #mi(`q \in P`). Then there is a number #mi(`t`) that does not depend on #mi(`D_h`) and has the following property. If #mi(`D_h \neq t`), there is a sign #mi(`\sigma`) such that for every #mi(`L`) and all sufficiently small #mi(`\varepsilon > 0`) there is a certificate at #mi(`\lambda + \sigma \varepsilon`) with sign #mi(`\sigma`) and #mi(`\sum_\gamma s_\gamma \le -L`).]

#proof("Proof")[At #mi(`x = \lambda + \sigma\varepsilon`) we have #mi(`\sigma K_{\gamma\delta} = \sigma K_{\gamma\delta}^{\prime} - c_\gamma c_\delta / \varepsilon`), where #mi(`K'`) is the contribution of the other eigenvalues. It has a limit #mi(`K^0`) for #mi(`\varepsilon \to 0`). Let #mi(`d = D_h - \lambda`). We take #mi(`\sigma = 1`)\; for #mi(`\sigma = -1`) one replaces #mi(`K^0`) and #mi(`d`) by #mi(`-K^0`) and #mi(`-d`). We write #mi(`c \cdot \xi`) for #mi(`\sum_\gamma c_\gamma \xi_\gamma`). So we need numbers #mi(`B_\gamma \ge s_\gamma`) with

#eq(4, mitex(`B_p + \sum_{\gamma \neq p} s_\gamma < d - \varepsilon, \qquad \sum_{\gamma,\delta} K_{\gamma\delta}^{\prime} \xi_\gamma \xi_\delta \le \frac{(c \cdot \xi)^2}{\varepsilon} + s_p\, \xi_p^2 + \sum_{\gamma \neq p} B_\gamma \xi_\gamma^2 .`))

_First case: #mi(`u := c_q^2`) is larger than #mi(`U := \sum_{\gamma \neq q} c_\gamma^2`) for some #mi(`q`)._ We look for a certificate #mi(`B = \beta/\varepsilon`), #mi(`s = \tau/\varepsilon`) with fixed #mi(`\beta \ge \tau`). For small #mi(`\varepsilon`) the conditions (4) follow for every #mi(`d`) if

#eq(5, mitex(`\beta_p + \sum_{\gamma \neq p} \tau_\gamma < 0 \quad\text{and}\quad (c \cdot \xi)^2 + \tau_p\, \xi_p^2 + \sum_{\gamma \neq p} \beta_\gamma \xi_\gamma^2 > 0 \quad \text{for } \xi \neq 0.`))

Moreover #mi(`\sum_\gamma s_\gamma \le B_p + \sum_{\gamma \neq p} s_\gamma \to -\infty`). Let #mi(`g = (u - U)/2`) and #mi(`a = 2u/(u + U) > 1`). With small numbers #mi(`b > 0`) and #mi(`\nu > 0`) we put

#mitex(`\beta_q = -b, \quad \tau_q = -\tfrac{1 + a}{2}\, g, \quad \beta_\gamma = g, \quad \tau_\gamma = \tfrac{ab}{u}\, c_\gamma^2 + \nu \quad (\gamma \neq q).`)

Since #mi(`aU < u`), we can choose #mi(`\nu`) such that #mi(`\sum_{\gamma \neq q} \tau_\gamma < b`). If #mi(`b`) is small, this gives the first condition in (5). For the second condition note that the minimum of #mi(`(c \cdot \xi)^2 + \sum_{\gamma \neq q} r_\gamma \xi_\gamma^2`) with #mi(`r_\gamma > 0`) and #mi(`\xi_q = 1`) is #mi(`u / (1 + \sum_{\gamma \neq q} c_\gamma^2 / r_\gamma)`). For #mi(`p = q`) all #mi(`r_\gamma`) are #mi(`g`), and the minimum is #mi(`u/(1 + U/g) = ag > -\tau_q`). For #mi(`p \neq q`) we have #mi(`r_p = \tau_p`) and #mi(`r_\gamma = g`) for the others. Since #mi(`c_p^2/\tau_p \le u/(ab)`), the minimum is at least #mi(`u / (1 + U/g + u/(ab))`). This is larger than #mi(`b`) if #mi(`b(1 + U/g) < (1 - 1/a)\, u`), which holds for small #mi(`b`). In this case #mi(`t`) can be any number.

_Second case: #mi(`2c_q^2 < \sum_\gamma c_\gamma^2`) for all #mi(`q`)._ We first show that there are #mi(`\kappa > 0`) and #mi(`b_\gamma \in [0, 1)`) with

#eq(6, mitex(`b_\gamma (1 - b_\gamma) = \kappa\, c_\gamma^2, \qquad \sum_\gamma b_\gamma = 1.`))

Let #mi(`c_q^2`) be the largest of the #mi(`c_\gamma^2`). For #mi(`0 < \kappa \le 1/(4 c_q^2)`) take the smaller solution #mi(`b_\gamma`) of the quadratic equation for all #mi(`\gamma`). The sum is close to #mi(`0`) for small #mi(`\kappa`). If it is at least #mi(`1`) for #mi(`\kappa = 1/(4 c_q^2)`), it is #mi(`1`) for some #mi(`\kappa`). Otherwise take the larger solution for #mi(`q`) instead; at #mi(`\kappa = 1/(4c_q^2)`) this makes no difference, and for small #mi(`\kappa`) the sum is #mi(`1 + \kappa \big( \sum_{\gamma \neq q} c_\gamma^2 - c_q^2 \big) + O(\kappa^2) > 1`). So again it is #mi(`1`) for some #mi(`\kappa`).

At least three of the #mi(`c_\gamma`) are not #mi(`0`), so for all #mi(`\gamma, \delta`) there is #mi(`p \neq \gamma, \delta`) with #mi(`b_p > 0`). For #mi(`p \in P`) let #mi(`\eta^p \in \mathbb{R}^P`) be the vector with #mi(`\eta^p_p = 1`) and

#mitex(`\eta^p_\gamma = - \frac{c_p\, b_\gamma}{c_\gamma (1 - b_p)} \quad (\gamma \neq p,\ c_\gamma \neq 0), \qquad \eta^p_\gamma = 0 \quad (\gamma \neq p,\ c_\gamma = 0).`)

By (6), #mi(`c \cdot \eta^p = 0`). Let #mi(`k_p = \sum_{\gamma,\delta} K^0_{\gamma\delta} \eta^p_\gamma \eta^p_\delta`) and #mi(`t_0 = \sum_p (1 - b_p)\, k_p`). We claim that for #mi(`d > t_0`) there is a certificate of the form

#eq(7, mitex(`B_\gamma = \frac{a (1 - b_\gamma)}{\sqrt\varepsilon} + y_\gamma, \qquad s_\gamma = - \frac{a\, b_\gamma}{\sqrt\varepsilon} + r_\gamma`))

with a small number #mi(`a > 0`) and with #mi(`y, r \in \mathbb{R}^P`) that do not depend on #mi(`\varepsilon`). The sign #mi(`\sigma = -1`) then covers #mi(`d < t_0`), because #mi(`t_0`) changes its sign with #mi(`K^0`). So the lemma holds with #mi(`t = \lambda + t_0`).

By #mi(`\sum b_\gamma = 1`) the terms with #mi(`1/\sqrt\varepsilon`) cancel in the first condition in (4), so for small #mi(`\varepsilon`) it becomes

#eq(8, mitex(`y_p + \sum_{\gamma \neq p} r_\gamma < d .`))

For the second condition put #mi(`\theta_p = a \kappa c_p / (1 - b_p)`). Expanding the squares and using (6) we get

#mitex(`\frac{a}{\sqrt\varepsilon} \sum_{\gamma \neq p} (1 - b_\gamma)(\xi_\gamma - \eta^p_\gamma \xi_p)^2 + \Big( \frac{c \cdot \xi}{\sqrt\varepsilon} - \theta_p \xi_p \Big)^2 = \frac{(c \cdot \xi)^2}{\varepsilon} - \frac{a\, b_p}{\sqrt\varepsilon}\, \xi_p^2 + \frac{a}{\sqrt\varepsilon} \sum_{\gamma \neq p} (1 - b_\gamma)\, \xi_\gamma^2 + \theta_p^2\, \xi_p^2 .`)

So the second condition in (4) says that the left side of this identity plus the quadratic form

#mitex(`(r_p - \theta_p^2)\, \xi_p^2 + \sum_{\gamma \neq p} y_\gamma \xi_\gamma^2 - \sum_{\gamma,\delta} K_{\gamma\delta}^{\prime} \xi_\gamma \xi_\delta`)

is nonnegative. The first sum on the left side penalizes the distance of #mi(`\xi`) from the multiples of #mi(`\eta^p`). So for small #mi(`\varepsilon`) it suffices that the last form, with #mi(`K^0`) in place of #mi(`K'`), is positive at #mi(`\xi = \eta^p`). By (6), #mi(`(\eta^p_\gamma)^2 = \frac{b_p}{1 - b_p} \cdot \frac{b_\gamma}{1 - b_\gamma}`) for #mi(`\gamma \neq p`). Hence the second condition holds for small #mi(`\varepsilon`) if we define, with a small number #mi(`\nu > 0`),

#mitex(`r_p = k_p + \theta_p^2 + \nu - \frac{b_p}{1 - b_p} \sum_{\gamma \neq p} \frac{b_\gamma}{1 - b_\gamma}\, y_\gamma .`)

Let #mi(`e = d - t_0 > 0`). We choose #mi(`y`) as a solution of

#eq(9, mitex(`y_\gamma - \sum_{p \neq \gamma} \frac{b_p}{1 - b_p} \sum_{\delta \neq p} \frac{b_\delta}{1 - b_\delta}\, y_\delta = d - e - \sum_{p \neq \gamma} k_p \qquad (\gamma \in P).`))

Then the left side of (8) is #mi(`d - e + \sum_{\gamma \neq p} (\theta_\gamma^2 + \nu)`). This is less than #mi(`d`) if #mi(`a`) and #mi(`\nu`) are small. It remains to solve (9). With #mi(`y_\gamma = (1 - b_\gamma) f_\gamma`) the left side of (9) is

#mitex(`\sum_{p \neq \gamma} \sum_{\delta \neq p} \frac{b_p\, b_\delta}{1 - b_p}\, (f_\gamma - f_\delta).`)

If #mi(`b_\gamma = 0`), the coefficient of #mi(`f_\gamma`) is #mi(`1`) and #mi(`f_\gamma`) does not occur in the other equations. After multiplication with #mi(`b_\gamma`) the other equations are a discrete Poisson equation with the symmetric weights #mi(`b_\gamma b_\delta \sum_{p \neq \gamma, \delta} b_p / (1 - b_p)`), which are positive for #mi(`b_\gamma, b_\delta > 0`). So (9) can be solved if and only if the sum of the right sides, multiplied by #mi(`b_\gamma`), is #mi(`0`). This sum is #mi(`d - e - \sum_p (1 - b_p) k_p = d - e - t_0 = 0`). Finally, #mi(`\sum_\gamma s_\gamma = -a/\sqrt\varepsilon + \sum_\gamma r_\gamma \to -\infty`).]



#stmt("Lemma 6")[The set of all #mi(`(D_v)_{v \neq h}`) with the following property is dense: the eigenvalues of #mi(`A`) are simple, and every eigenvector is zero outside one tree of #mi(`F`) and has no zero on this tree.]

#proof("Proof")[We build #mi(`F`) by adding vertices one by one, such that each new vertex #mi(`v`) has at most one edge to the old vertices, and we show that only finitely many values of #mi(`D_v`) are bad if the old matrix has the property. Let #mi(`\mu_i, \chi_i`) be the eigenvalues and orthonormal eigenvectors of the old matrix, and let #mi(`\beta_i = w\, \chi_i(u)`) if there is an edge of weight #mi(`w`) from #mi(`v`) to an old vertex #mi(`u`), and #mi(`\beta_i = 0`) otherwise. Let #mi(`f`) be an eigenvector of the new matrix with eigenvalue #mi(`\mu`), and let #mi(`\alpha_i`) be the coefficients of its old part. Then #mi(`(\mu - \mu_i)\, \alpha_i = f(v)\, \beta_i`) and #mi(`(\mu - D_v) f(v) = \sum_i \alpha_i \beta_i`).

Let #mi(`f(v) \neq 0`). If #mi(`\mu = \mu_j`), then #mi(`\beta_j = 0`) and #mi(`D_v = \mu_j - \sum_{i \neq j} \beta_i^2 / (\mu_j - \mu_i)`). If #mi(`\mu`) is different from all #mi(`\mu_i`), then #mi(`D_v = \mu - \sum_i \beta_i^2 / (\mu - \mu_i)`) and #mi(`f(x) = f(v) \sum_i \beta_i \chi_i(x) / (\mu - \mu_i)`) for the old vertices #mi(`x`). If #mi(`x`) is in the tree of #mi(`u`), not all #mi(`\beta_i \chi_i(x)`) are zero, and #mi(`f(x) = 0`) for only finitely many #mi(`\mu`). So if #mi(`D_v`) avoids a finite set, then #mi(`\mu \neq \mu_i`) for all #mi(`i`), the vector #mi(`f`) is determined by #mi(`\mu`) and #mi(`f(v)`), and it has no zero on the new tree. The eigenvectors with #mi(`f(v) = 0`) are old eigenvectors that vanish at #mi(`u`), so they belong to other trees.]



#stmt("Proposition 7")[The set of all #mi(`\theta \in \Theta`) for which #mi(`H_\theta`) has exactly #mi(`n - 1`) gaps is dense in #mi(`\Theta`).]

#proof("Proof")[Let #mi(`\theta \in \Theta`). After a small change of #mi(`(D_v)_{v \neq h}`) the matrix #mi(`A`) has the property in Lemma 6. Let #mi(`\lambda_1, \dots, \lambda_{n-1}`) be its eigenvalues and #mi(`\chi_i`) the unit eigenvectors. Since #mi(`G`) is connected, every tree of #mi(`F`) contains some #mi(`v(\gamma)`). So for each #mi(`i`) the vector #mi(`(w_\gamma\, \chi_i(v(\gamma)))_{\gamma \in P}`) is not zero. The matrix #mi(`A`) does not depend on the weights #mi(`w_\gamma`), #mi(`\gamma \in P`). After a small change of these weights the inequalities #mi(`2c_q^2 \neq \sum_\gamma c_\gamma^2`) in Lemma 5 hold for all #mi(`\lambda_i`). Finally, after a small change of #mi(`D_h`) it is different from the #mi(`n - 1`) numbers #mi(`t`) in Lemma 5.

By Lemmas 4 and 5, for each #mi(`i`) there is an open interval #mi(`J_i`) outside #mi(`\sigma(H)`) with one end at #mi(`\lambda_i`), and #mi(`G_h(x) \to 0`) if #mi(`x \in J_i`) tends to #mi(`\lambda_i`). Let #mi(`I_i`) be the component of #mi(`\mathbb{R} \setminus \sigma(H)`) that contains #mi(`J_i`). On #mi(`I_i`) the function #mi(`G_h`) is strictly increasing. So it cannot tend to #mi(`0`) at two different points of the closure of #mi(`I_i`) in #mi(`[-\infty, \infty]`). Since #mi(`G_h(x) \to 0`) for #mi(`x \to \pm\infty`), the interval #mi(`I_i`) is bounded, and #mi(`I_i \neq I_j`) for #mi(`i \neq j`). So there are at least #mi(`n - 1`) gaps, and by Lemma 3 there are not more.]


#proof("Proof of (A)")[It remains to show that the set is open. If #mi(`H'`) is self-adjoint and #mi(`\lVert H' - H \rVert < \varepsilon`), then every point of #mi(`\sigma(H)`) has distance less than #mi(`\varepsilon`) from #mi(`\sigma(H')`), and conversely. So for small #mi(`\varepsilon`) the operator #mi(`H'`) has at least as many gaps as #mi(`H`), if this number is finite. Since #mi(`H_\theta`) depends continuously on #mi(`\theta`) and has at most #mi(`n - 1`) gaps, the set is open.]


In particular, if #mi(`n \ge 2`), there is no nonempty open set of parameters for which the spectrum is an interval.

= Conducting energies

For part (B) we also use parts of the graph, and weights that are zero. Let #mi(`S \subseteq V`) be nonempty, #mi(`D \in \mathbb{R}^V`) and #mi(`a \in [0, \infty)^E`). We consider the equations (1) for the part of the graph spanned by #mi(`S`): there is one equation for every dart with #mi(`t(\gamma) \in S`), also if #mi(`s(\gamma) \notin S`), and we put #mi(`m_\gamma = 0`) if #mi(`t(\gamma) \notin S`). The numbers #mi(`\zeta_v`), #mi(`v \in S`), and #mi(`\kappa_e`) are defined as before.

A real number #mi(`E_0`) is a *conducting energy* for #mi(`S`) with the phase #mi(`\phi`) if the equations with #mi(`z = E_0`) have a solution #mi(`m`) such that

- the linearized equations at #mi(`m`) have only the zero solution;
- #mi(`\mathrm{Im}\, \zeta_v < 0`) for all #mi(`v \in S`)\;
- for every dart #mi(`\gamma`) with #mi(`t(\gamma) \in S`), either #mi(`m_\gamma \in \mathbb{H}`), or there are only finitely many walks without backtracking in #mi(`S`) that continue #mi(`\gamma`) (then #mi(`m_\gamma`) is real; walks may use edges of weight zero);
- #mi(`\phi = -\sum_{v \in S} \arg \zeta_v + \sum_e \arg \kappa_e`).


#stmt("Lemma 8")[Let #mi(`E_0`) be a conducting energy for #mi(`S`) and the parameters #mi(`(D, a)`). Near #mi(`E_0`) and #mi(`(D, a)`) there is a unique solution near #mi(`m`), and it depends continuously on the energy and the parameters. The energies near #mi(`E_0`) are conducting, and their phase is strictly increasing. If #mi(`S = V`), then for energies in #mi(`\mathbb{H}`) this solution is the solution in Lemma 2.]

#proof("Proof")[The first part is the implicit function theorem. As in Lemma 3 (a), the derivative of the phase in the energy is #mi(`\sum_{v \in S} \mathrm{Im}\,(1/\zeta_v) > 0`). If the energy is in #mi(`\mathbb{H}`) and only finitely many walks continue #mi(`\gamma`), then #mi(`m_\gamma \in \mathbb{H}`) by induction over the length of these walks. So all #mi(`m_\gamma`) are in #mi(`\mathbb{H}`), and Lemma 2 applies.]


Let #mi(`\lvert S\rvert  \ge 2`). A *certificate* for #mi(`S`) consists of parameters #mi(`(D, a)`) and conducting energies #mi(`E_1, \dots, E_{\lvert S\rvert  - 1}`) for #mi(`S`) such that #mi(`E_j`) has the phase #mi(`j\pi`), and #mi(`E_1 < E_j`) for #mi(`j \ge 2`). By Lemma 8 and the intermediate value theorem there is also a certificate for all parameters near #mi(`(D, a)`). So we may assume that all weights are positive.


#stmt("Lemma 9")[If #mi(`V`) has a certificate, then #mi(`\sigma(H_\theta)`) is an interval for a nonempty open set of #mi(`\theta \in \Theta`).]

#proof("Proof")[Let the certificate have the positive weights #mi(`a_e = w_e^2`), let #mi(`\delta > 0`) be small, and let #mi(`\theta`) be close to #mi(`(D, w)`). For #mi(`k = 1, \dots, n - 1`) all energies in #mi(`[E_k - \delta, E_k + \delta]`) are conducting for #mi(`\theta`), and their phase is less than #mi(`k\pi`) at the left end and larger than #mi(`k\pi`) at the right end. By Lemma 8 this phase is the limit of #mi(`\Phi(x + iy)`) for #mi(`y \to 0`).

Suppose that #mi(`H_\theta`) has a gap. By Lemma 3 it contains a point #mi(`x`) with #mi(`\Phi(x + iy) \to k\pi`) and #mi(`1 \le k \le n - 1`). Since #mi(`\Phi(\cdot + iy)`) is increasing, #mi(`x`) is in #mi(`(E_k - \delta, E_k + \delta)`). So #mi(`\mathrm{Im}\,(1/\zeta_v(x + iy))`) has a positive limit. But #mi(`x \notin \sigma(H_\theta)`), so this limit is #mi(`0`). This is a contradiction.]


= Adding a vertex


#stmt("Lemma 10")[Let #mi(`\lvert S\rvert  \ge 2`), and let #mi(`v \notin S`) be joined to a vertex of #mi(`S`) by an edge. If #mi(`S`) has a certificate, then #mi(`S \cup \{v\}`) has one. So if some #mi(`S`) with #mi(`\lvert S\rvert  \ge 2`) has a certificate, then #mi(`V`) has one.]

#proof("Proof")[Let #mi(`(D, a)`), #mi(`E_1, \dots, E_{\lvert S\rvert -1}`) be a certificate with positive weights. We give #mi(`v`) the potential #mi(`y_0`) and multiply the weights of the edges at #mi(`v`) by a small number #mi(`c > 0`).

_The parameter #mi(`q`)._ For the darts with #mi(`t(\gamma) = v`) we use #mi(`\hat m_\gamma = c\, m_\gamma`) as unknowns. With #mi(`q = c/(y_0 - E)`) the equations for these darts are

#mitex(`\hat m_\gamma \Big( 1 - q \sum_{s(\gamma') = v,\ \gamma' \neq \bar\gamma} a_{\gamma'} m_{\gamma'} \Big) = q,`)

and the other equations contain only #mi(`\hat m_\gamma`) and the old weights. So the equations depend only on #mi(`E`) and #mi(`q`). For #mi(`q = 0`) they say that #mi(`\hat m_\gamma = 0`), and the others are the equations for #mi(`S`). Let #mi(`E_0`) be one of the #mi(`E_j`). The linearized equations at #mi(`(E_0, 0)`) have only the zero solution, so by the implicit function theorem there is a solution for all #mi(`(E, q)`) near #mi(`(E_0, 0)`). Let

#mitex(`\hat\phi(E, q) = -\sum_{u \in S} \arg \zeta_u - \arg(1 - q\Sigma) + \sum_e \arg \kappa_e, \qquad \Sigma = \sum_{s(\gamma) = v} a_\gamma m_\gamma .`)

As in Lemma 3 (a) one finds that #mi(`\partial \hat\phi / \partial E > 0`) and #mi(`\partial \hat\phi / \partial q = \mathrm{Im}\, \Sigma > 0`) at #mi(`(E_0, 0)`). Here #mi(`\mathrm{Im}\, \Sigma > 0`) because #mi(`m_\gamma = 1/\zeta_{t(\gamma)}`) for the darts from #mi(`v`) to #mi(`S`) at #mi(`q = 0`). For #mi(`q \neq 0`) we have #mi(`\zeta_v = (y_0 - E)(1 - q\Sigma)`). This is in the lower half plane, and its argument is #mi(`\arg(1 - q\Sigma)`) if #mi(`E < y_0`) and #mi(`\arg(1 - q\Sigma) - \pi`) if #mi(`E > y_0`). So #mi(`E`) is a conducting energy for #mi(`S \cup \{v\}`) with the phase

#eq(10, mitex(`\hat\phi(E, q) \quad (E < y_0), \qquad \hat\phi(E, q) + \pi \quad (E > y_0), \qquad q = \frac{c}{y_0 - E}.`))

We also have to check the third condition in the definition for the darts #mi(`\gamma`) that have infinitely many continuations in #mi(`S \cup \{v\}`). If there are already infinitely many in #mi(`S`), then #mi(`m_\gamma \in \mathbb{H}`) for #mi(`q = 0`) and also for small #mi(`q`). If #mi(`t(\gamma) = v`), then there is another edge from #mi(`v`) to #mi(`S`), and #mi(`\mathrm{Im}\, \hat m_\gamma > 0`) for small #mi(`q \neq 0`) by the equation above. In the remaining case the walks in #mi(`S`) that continue #mi(`\gamma`) are finite in number, and one of them can be continued to #mi(`v`) and back to #mi(`S`). Induction over the length of these walks gives #mi(`m_\gamma \in \mathbb{H}`).

_Choice of the parameters._ Let #mi(`y_0 = E_1 + d`) with a small #mi(`d > 0`). In particular #mi(`y_0 < E_j`) for #mi(`j \ge 2`). We choose #mi(`c`) small compared with #mi(`d`). For #mi(`j \ge 2`) and #mi(`E`) near #mi(`E_j`) the number #mi(`q`) is close to #mi(`0`), so #mi(`\hat\phi`) takes the value #mi(`j\pi`) near #mi(`E_j`). This gives a conducting energy with the phase #mi(`(j + 1)\pi`).

Now let #mi(`E`) be near #mi(`E_1`). Fix small numbers #mi(`\delta > 0`) and #mi(`Q > 0`) such that #mi(`\hat\phi(E_1 - \delta, q) < \pi < \hat\phi(E_1 + \delta, q)`) for #mi(`\lvert q\rvert  \le Q`) and #mi(`\hat\phi(E_1, -Q) < \pi < \hat\phi(E_1, q)`) for #mi(`0 < q \le Q`).

- For #mi(`E \in [E_1 - \delta, E_1]`) we have #mi(`0 < q \le c/d \le Q`). So #mi(`\hat\phi`) is less than #mi(`\pi`) at the left end and larger than #mi(`\pi`) at the right end. This gives a conducting energy #mi(`E' < E_1`) with the phase #mi(`\pi`).
- For #mi(`E \in [y_0 + c/Q,\ E_1 + \delta]`) we have #mi(`-Q \le q < 0`), and #mi(`q = -Q`) at the left end. If #mi(`d`) and #mi(`c/Q`) are small, the left end is close to #mi(`E_1`), and #mi(`\hat\phi < \pi`) there. At the right end #mi(`\hat\phi > \pi`). This gives a conducting energy #mi(`E'' > E_1`) with the phase #mi(`2\pi`).

So we have conducting energies with the phases #mi(`\pi, 2\pi, 3\pi, \dots, \lvert S\rvert \pi`), and the first of them is the smallest. The second claim follows by induction, since #mi(`G`) is connected.]


= Two disjoint cycles


#stmt("Lemma 11")[Let #mi(`S`) be the set of vertices of two disjoint cycles. Then #mi(`S`) has a certificate.]

#proof("Proof")[We give the edges of the two cycles the weight #mi(`1`) and all other edges the weight #mi(`0`). Let the first cycle have the length #mi(`\ell`) and the potential #mi(`0`). For #mi(`E = -2\cos\vartheta`) with #mi(`0 < \vartheta < \pi`) the numbers #mi(`m_\gamma = e^{i\vartheta}`) solve the equations on this cycle. Then #mi(`\zeta_v = -2i \sin\vartheta`) and #mi(`\kappa_e = -2i \sin\vartheta\, e^{i\vartheta}`), and the cycle contributes #mi(`\ell\, \tfrac{\pi}{2} + \ell(\vartheta - \tfrac{\pi}{2}) = \ell\vartheta`) to the phase. The linearized equations are #mi(`d_\gamma = e^{2i\vartheta} d_{\gamma'}`), where #mi(`\gamma'`) is the next dart. They have a nonzero solution only if #mi(`\ell\vartheta \in \pi\mathbb{Z}`).

Let the second cycle have the length #mi(`\ell'`) and the potential #mi(`s`), with a small #mi(`s > 0`) and #mi(`E = s - 2\cos\vartheta'`). For #mi(`E \in (s - 2, 2)`) the phase is #mi(`\ell\vartheta + \ell'\vartheta'`). It is increasing, it is less than #mi(`\pi`) near the left end and larger than #mi(`(\ell + \ell' - 1)\pi`) near the right end. So it takes the values #mi(`\pi, \dots, (\ell + \ell' - 1)\pi`). If at such an energy one of the numbers #mi(`\ell\vartheta`), #mi(`\ell'\vartheta'`) is in #mi(`\pi\mathbb{Z}`), then both are. This is only possible for finitely many #mi(`s`), which we avoid.]


= A cycle with chords

Let #mi(`\ell \ge 3`), and let #mi(`x \mapsto v_x`), #mi(`x \in \mathbb{Z}/\ell`), be the vertices of a cycle in #mi(`G`). The *chords* are all other edges #mi(`\{v_a, v_b\}`) between vertices of the cycle. They can be parallel to edges of the cycle. Consider the condition

#eq(11, mitex(`\text{for all } j, r \in \mathbb{Z}/\ell \text{ with } j \neq 0 \text{ there is a chord } \{v_a, v_b\} \text{ with } ja \neq jr \text{ and } jb \neq jr.`))


#stmt("Proposition 12")[If (11) holds, then the set of vertices of the cycle has a certificate.]

#proof("Proof")[We take #mi(`D = 0`), the weight #mi(`1`) for the edges of the cycle, the weight #mi(`c`) for the chords with a small #mi(`c > 0`), and the weight #mi(`0`) for all other edges. Let #mi(`j \in \{1, \dots, \ell - 1\}`), #mi(`\vartheta = \pi j / \ell`), #mi(`s = \sin\vartheta > 0`) and #mi(`E_j = -2\cos\vartheta`). We look for a conducting energy #mi(`E = E_j + c\xi`) with the phase #mi(`j\pi`), where #mi(`\xi`) is small. Since #mi(`E_1 < E_2 < \dots`), this gives a certificate.

_The equations._ Let #mi(`R_x`) and #mi(`L_x`) be the values #mi(`m_\gamma`) for the darts of the cycle from #mi(`v_{x-1}`) to #mi(`v_x`) and from #mi(`v_{x+1}`) to #mi(`v_x`). Let #mi(`Q_\gamma`) be the values for the darts of the chords, and let #mi(`V_x`) be the sum of #mi(`Q_\gamma`) over all chord darts that start at #mi(`v_x`). The equations are

#eq(12, mitex(`\begin{aligned}
\frac{1}{R_x} &= -E - R_{x+1} - cV_x, \qquad \frac{1}{L_x} = -E - L_{x-1} - cV_x, \\
\frac{1}{Q_\gamma} &= -E - R_{y+1} - L_{y-1} - c(V_y - Q_{\bar\gamma}) \quad (v_y = t(\gamma)).
\end{aligned}`))

_Solutions for #mi(`c = 0`)._ Let #mi(`\alpha, \beta \in \mathbb{C}`) with #mi(`\lvert \alpha\rvert ^2 - \lvert \beta\rvert ^2 = 1`) and #mi(`f_x = \alpha e^{i\vartheta x} + \beta e^{-i\vartheta x}`). Then #mi(`f_{x+1} + f_{x-1} = 2\cos\vartheta\, f_x`), #mi(`f_{x+\ell} = (-1)^j f_x`) and #mi(`\mathrm{Im}\,(f_x \bar f_{x-1}) = s`). So

#eq(13, mitex(`R_x = \frac{f_x}{f_{x-1}}, \qquad L_x = \frac{\bar f_x}{\bar f_{x+1}}, \qquad Q_\gamma = \frac{i}{2s}\, \lvert f_y\rvert ^2 \quad (v_y = t(\gamma))`))

solve (12) for #mi(`c = 0`), and all these numbers are in #mi(`\mathbb{H}`). So there is a two parameter family of solutions, and we have to find the right one.

_The rescaled equations._ If we replace #mi(`f_x`) by #mi(`f_x + \zeta \bar f_x`) in the formula for #mi(`R_x`), and #mi(`\bar f_x`) by #mi(`\bar f_x + \zeta' f_x`) in the formula for #mi(`L_x`), with small complex numbers #mi(`\zeta, \zeta'`), the first two equations in (12) still hold for #mi(`c = 0`). We write the unknowns #mi(`R_x`), #mi(`L_x`) as a member of this family plus #mi(`c\rho_x`) and #mi(`c\rho_x^{\prime}`), with #mi(`\rho_0 = \rho_0^{\prime} = 0`). Then the first two equations in (12) can be divided by #mi(`c`). The new equations for #mi(`\zeta, \zeta', \rho, \rho', Q`) are smooth in #mi(`c`) and #mi(`\xi`) also at #mi(`c = 0`). There the first one is

#mitex(`\rho_x = R_x^2\, (\rho_{x+1} + \xi + V_x), \quad\text{that is,}\quad f_{x-1}^2\, \rho_x - f_x^2\, \rho_{x+1} = f_x^2\, (\xi + V_x).`)

It can be solved for #mi(`\rho`) if and only if #mi(`\sum_x f_x^2 (\xi + V_x) = 0`). In the same way the second one can be solved if and only if #mi(`\sum_x \bar f_x^2 (\xi + V_x) = 0`). For #mi(`\xi = \zeta = \zeta' = 0`) and #mi(`Q`) as in (13), both conditions say that

#eq(14, mitex(`\sum_{\{v_a, v_b\}} \big( f_a^2\, \lvert f_b\rvert ^2 + f_b^2\, \lvert f_a\rvert ^2 \big) = 0,`))

where the sum runs over the chords.

_The function of the chords._ Let #mi(`\Psi(\alpha, \beta) = \sum \lvert f_a\rvert ^2 \lvert f_b\rvert ^2`), where the sum runs over the chords, and let #mi(`\omega_x = e^{2i\vartheta x}`). Then #mi(`\lvert f_x\rvert  = \lvert \alpha\omega_x + \beta\rvert `), and #mi(`\omega_x = \omega_y`) if and only if #mi(`jx = jy`). On the compact set #mi(`\lvert \alpha\rvert  = 1`), #mi(`\lvert \beta\rvert  \le 1`) the function #mi(`\Psi`) has no zero: otherwise every chord would have an end #mi(`v_x`) with #mi(`\omega_x = -\beta/\alpha`), which contradicts (11). So #mi(`\Psi \ge \text{const} \cdot \lvert \alpha\rvert ^4`) for #mi(`\lvert \beta\rvert  \le \lvert \alpha\rvert `), and #mi(`\Psi`) has a minimum on the set #mi(`\lvert \alpha\rvert ^2 - \lvert \beta\rvert ^2 = 1`). Let #mi(`(\alpha, \beta)`) be a point where the minimum is attained. For #mi(`z \in \mathbb{C}`) and real #mi(`t`) we replace #mi(`(\alpha, \beta)`) by #mi(`(\alpha + tz\bar\beta,\ \beta + tz\bar\alpha)`). Then #mi(`f_x`) becomes #mi(`f_x + tz\bar f_x`), and #mi(`\lvert \alpha\rvert ^2 - \lvert \beta\rvert ^2`) is multiplied by #mi(`1 - t^2\lvert z\rvert ^2`). So the derivative of #mi(`\Psi`) at #mi(`t = 0`) is zero, that is, #mi(`2\, \mathrm{Re}\, \big( \bar z \sum (f_a^2 \lvert f_b\rvert ^2 + f_b^2 \lvert f_a\rvert ^2) \big) = 0`) for all #mi(`z`). This is (14).

_The solution is not degenerate._ Consider the derivative of the rescaled equations in the unknowns at this point, for #mi(`c = \xi = 0`). By the conditions above it is injective if the derivative of

#mitex(`\Big( \sum_x f_x^2\, V_x,\ \sum_x \bar f_x^2\, V_x \Big)`)

in #mi(`(\zeta, \zeta')`) is injective, where #mi(`f_x`) changes by #mi(`\zeta\bar f_x`), #mi(`\bar f_x`) changes by #mi(`\zeta' f_x`) and #mi(`Q_\gamma = \frac{i}{2s} f_y \bar f_y`) changes accordingly; the change of the factor #mi(`1/(2s)`) does not matter because of (14). With #mi(`P_x = f_x^2`) this derivative is, up to the factor #mi(`\frac{i}{2s}`), the matrix

#mitex(`\begin{pmatrix} M & N \\ \bar N & M \end{pmatrix}, \qquad M = \sum \big( 4\, \lvert P_a\rvert  \lvert P_b\rvert  + 2\, \mathrm{Re}\,(P_a \bar P_b) \big), \qquad N = 2 \sum P_a P_b .`)

We show that #mi(`\lvert N\rvert  < M`). Let #mi(`\lvert \nu\rvert  = 1`) with #mi(`\bar\nu^2 N = \lvert N\rvert `), and let #mi(`A_x = \bar\nu P_x`). Then

#mitex(`M - \lvert N\rvert  = \sum \big( 4\, \lvert A_a\rvert  \lvert A_b\rvert  + 2\, \mathrm{Re}\,(A_a \bar A_b) - 2\, \mathrm{Re}\,(A_a A_b) \big) = 4 \sum \big( \lvert A_a\rvert  \lvert A_b\rvert  + \mathrm{Im}\, A_a\, \mathrm{Im}\, A_b \big) \ge 0 .`)

In the case of equality, for every chord one of the numbers #mi(`A_a`), #mi(`A_b`) is a positive multiple of #mi(`i`), and the other one is a negative multiple. But if #mi(`A_x`) and #mi(`A_y`) are both positive multiples of #mi(`i`), then #mi(`P_x / \lvert P_x\rvert  = P_y / \lvert P_y\rvert `), and since

#mitex(`\frac{P_x}{\lvert P_x\rvert } = \frac{f_x}{\bar f_x} = \frac{\alpha\omega_x + \beta}{\bar\beta\omega_x + \bar\alpha}`)

is an injective function of #mi(`\omega_x`), we get #mi(`\omega_x = \omega_y`). So all chords have an end with the same value of #mi(`\omega`), which contradicts (11).

_Conducting energies._ By the implicit function theorem the rescaled equations have a solution for small real #mi(`c`) and #mi(`\xi`) that depends continuously on #mi(`(c, \xi)`). For small #mi(`c > 0`) it gives a solution of (12) with all values in #mi(`\mathbb{H}`) and #mi(`\mathrm{Im}\, \zeta_{v_x} < 0`). For #mi(`c > 0`) the change from the old to the new unknowns is invertible, so the linearized equations have only the zero solution. Hence #mi(`E_j + c\xi`) is a conducting energy. Let #mi(`\phi(c, \xi)`) be its phase.

_The phase._ For #mi(`c = \xi = 0`) we have #mi(`\zeta_{v_x} = -2is/\lvert f_x\rvert ^2`) and #mi(`\kappa_e = 1 - R_{x+1}L_x = -2is/(f_x \bar f_{x+1})`) for the edge #mi(`e`) from #mi(`v_x`) to #mi(`v_{x+1}`). Therefore

#mitex(`\phi(0, 0) = \ell\, \frac{\pi}{2} + \sum_x \Big( \arg(f_{x+1} \bar f_x) - \frac{\pi}{2} \Big) = \sum_x \arg \frac{f_{x+1}}{f_x} = \ell\vartheta = j\pi .`)

Here all arguments are in #mi(`(0, \pi)`), and the sum does not depend on #mi(`\alpha, \beta`) as long as #mi(`\lvert \beta\rvert  < \lvert \alpha\rvert `)\; so we may take #mi(`\beta = 0`). As in Lemma 3 (a), only the explicit derivatives contribute to the derivative of the phase. With #mi(`g_x = 1/\zeta_{v_x} = \frac{i}{2s}\lvert f_x\rvert ^2`) we get at #mi(`c = \xi = 0`)

#mitex(`\frac{\partial \phi}{\partial c} = \mathrm{Im} \sum_{\{v_a, v_b\}} (2 g_a g_b - g_a g_b) = -\frac{1}{4s^2}\, \mathrm{Im} \sum_{\{v_a, v_b\}} \lvert f_a\rvert ^2 \lvert f_b\rvert ^2 = 0, \qquad \frac{1}{c} \cdot \frac{\partial \phi}{\partial \xi} \to \sum_x \mathrm{Im}\, g_x > 0 .`)

So #mi(`\phi(c, 0) = j\pi + o(c)`), and for a small fixed #mi(`\xi_0 > 0`) and small #mi(`c > 0`) we have #mi(`\phi(c, -\xi_0) < j\pi < \phi(c, \xi_0)`). By the intermediate value theorem some #mi(`E_j + c\xi`) with #mi(`\lvert \xi\rvert  < \xi_0`) is a conducting energy with the phase #mi(`j\pi`). For small #mi(`c`) this holds for all #mi(`j`) at the same time.]


= Graphs without two disjoint cycles


#stmt("Proposition 13")[Let #mi(`G`) be a multigraph without loops that is not bipartite and has minimum degree at least three. Suppose that #mi(`G`) has no two disjoint cycles, and that no vertex lies on every cycle. Then there are an edge #mi(`ab`) and a path #mi(`Q`) in #mi(`G - \{a, b\}`) such that both ends #mi(`x, y`) of #mi(`Q`) are joined to #mi(`a`) and to #mi(`b`), and one of the following holds.

(i) There are two edges between #mi(`a`) and #mi(`b`). If #mi(`Q`) has only one vertex #mi(`x`), there are also two edges between #mi(`a`) and #mi(`x`) and two edges between #mi(`b`) and #mi(`x`).

(ii) #mi(`Q`) has #mi(`k \ge 2`) vertices, and either #mi(`k + 2`) is not divisible by #mi(`3`), or #mi(`a`) is joined to the second vertex of #mi(`Q`).]

The condition (11) holds for the cycle that consists of #mi(`a`), #mi(`Q`) and #mi(`b`). Indeed, let #mi(`\ell = k + 2`) and number the vertices such that #mi(`a, x, \dots, y, b`) are #mi(`0, 1, \dots, -2, -1`). Suppose that #mi(`j \neq 0`) and that every chord has an end #mi(`v_z`) with #mi(`jz = r'`), where #mi(`r' = jr`). If #mi(`k = 1`), then #mi(`\ell = 3`) and every pair of vertices is joined by a chord. Since #mi(`z \mapsto jz`) is injective, this is impossible. If #mi(`k \ge 2`), there are the chords #mi(`\{0, -2\}`) and #mi(`\{-1, 1\}`). So #mi(`r' \in \{0, -2j\}`) and #mi(`r' \in \{-j, j\}`). Since #mi(`j \neq 0`), this gives #mi(`r' = -2j = j`) and #mi(`3j = 0`). In case (i) there is also the chord #mi(`\{0, -1\}`), so #mi(`j = 0`) or #mi(`2j = 0`), and with #mi(`3j = 0`) we get #mi(`j = 0`). In case (ii) either #mi(`3`) is invertible modulo #mi(`\ell`), or there is the chord #mi(`\{0, 2\}`), so #mi(`j = 0`) or #mi(`j = 2j`). In all cases #mi(`j = 0`), a contradiction.

#proof("Proof of Proposition 13")[We use the following facts. If #mi(`Z`) is a cycle, then #mi(`G - Z`) is a forest. The end of a longest path in a forest has at most one neighbour in this forest, and it is joined to it by only one edge. If #mi(`x, z, t, \dots`) is a longest path in a forest and #mi(`w \neq x, t`) is a neighbour of #mi(`z`) in the forest, then #mi(`w, z, t, \dots`) is also a longest path. If #mi(`G`) has no double edges, then for a vertex #mi(`v`) and two vertices #mi(`p, q`) there is a neighbour of #mi(`v`) different from #mi(`p`) and #mi(`q`).

_Double edges._ Suppose that there are two edges between #mi(`a`) and #mi(`b`). There are a cycle that avoids #mi(`a`) and a cycle that avoids #mi(`b`). They have a common vertex, so #mi(`G - \{a, b\}`) is not empty. Let #mi(`Q`) be a longest path in this forest, with the ends #mi(`x, y`).

Let #mi(`Q`) have at least two vertices. Then #mi(`x`) has exactly one neighbour outside #mi(`\{a, b\}`), by a simple edge. Suppose that #mi(`x`) is not joined to #mi(`b`). Then there are two edges between #mi(`x`) and #mi(`a`). A cycle that avoids #mi(`a`) has a common vertex with this cycle of length two, so it goes through #mi(`x`). But it can only use one edge at #mi(`x`), a contradiction. So #mi(`x`) is joined to #mi(`b`), and in the same way to #mi(`a`). The same holds for #mi(`y`), and we are in case (i).

Let #mi(`Q`) have only one vertex. Then there are no edges in #mi(`G - \{a, b\}`). Let #mi(`x`) be a common vertex of a cycle that avoids #mi(`b`) and a cycle that avoids #mi(`a`). The first cycle uses two edges between #mi(`x`) and #mi(`a`), the second one uses two edges between #mi(`x`) and #mi(`b`). This is again case (i), with the path #mi(`x`).

_Triangles._ Suppose that there are no double edges, and let #mi(`abc`) be a triangle. By the last fact #mi(`G - \{a, b, c\}`) is not empty. Let #mi(`P`) be a longest path in this forest, with the ends #mi(`x, y`). Each end has at least two neighbours in #mi(`\{a, b, c\}`).

If #mi(`P`) has only one vertex #mi(`x`), it is joined to #mi(`a`), #mi(`b`) and #mi(`c`). We take the edge #mi(`ab`) and the path #mi(`x, c`), and #mi(`k + 2 = 4`). Now let #mi(`P`) have at least two vertices.

If the ends of #mi(`P`) have neighbours in different pairs, say #mi(`x`) is joined to #mi(`a, b`) and #mi(`y`) to #mi(`a, c`), we take the edge #mi(`ac`) and the path that consists of #mi(`b`) and #mi(`P`). Its ends #mi(`b`) and #mi(`y`) are joined to #mi(`a`) and #mi(`c`), and #mi(`a`) is joined to its second vertex #mi(`x`). This is case (ii).

Otherwise both ends are joined to the same two vertices, say #mi(`a`) and #mi(`b`). If the number of vertices of #mi(`P`) plus #mi(`2`) is not divisible by #mi(`3`), we are in case (ii) with the edge #mi(`ab`) and the path #mi(`P`). If it is, then #mi(`P`) has at least four vertices. Let #mi(`x, z, t`) be the first three of them, and let #mi(`w \neq x, t`) be a neighbour of #mi(`z`).

- If #mi(`w`) is #mi(`a`) or #mi(`b`), we are in case (ii) with the path #mi(`P`), after an exchange of #mi(`a`) and #mi(`b`) if necessary.
- If #mi(`w = c`), we take the edge #mi(`ab`) and the path #mi(`x, z, c`), and #mi(`k + 2 = 5`).
- Otherwise #mi(`w, z, t, \dots`) is also a longest path in #mi(`G - \{a, b, c\}`), so #mi(`w`) is joined to two of the vertices #mi(`a, b, c`). If these can be chosen as #mi(`a, b`), we take the edge #mi(`ab`) and the path #mi(`x, z, w`), and #mi(`k + 2 = 5`). Otherwise #mi(`w`) is joined to #mi(`c`) and, say, to #mi(`a`). Then #mi(`w, a, c`) is a triangle, and #mi(`b`) and #mi(`P`) form a cycle. These cycles are disjoint, a contradiction.

_No double edges and no triangles._ In this case we show that #mi(`G`) is bipartite, which is a contradiction.

*Step 1.* _Let #mi(`h, k`) be vertices such that every cycle contains #mi(`h`) or #mi(`k`). Then #mi(`G`) is bipartite._ Let #mi(`F`) be the forest #mi(`G - \{h, k\}`). If it is empty, the claim is clear. Let #mi(`P`) be a longest path in #mi(`F`) with the ends #mi(`x, y`). Since the degree of #mi(`x`) is at least three, #mi(`x`) is joined to #mi(`h`), to #mi(`k`) and to the next vertex #mi(`u`) of #mi(`P`), and #mi(`h \neq k`). Since there are no triangles, #mi(`u`) is not joined to #mi(`h`) or #mi(`k`). So #mi(`u`) is not an end of #mi(`P`). Let #mi(`t`) be the next vertex and let #mi(`w \neq x, t`) be a neighbour of #mi(`u`). Then #mi(`w \in F`) and #mi(`w, u, t, \dots`) is also a longest path. So #mi(`w`) is joined to #mi(`h`) and #mi(`k`), and #mi(`h, x, u, w`) is a cycle.

If #mi(`P`) has more than three vertices, we find in the same way a cycle #mi(`k, y, u', w'`) at the other end of #mi(`P`). The two cycles are disjoint because #mi(`F`) is a forest, a contradiction. So #mi(`P = x, u, y`).

We claim that all vertices except #mi(`h, k, u`) are joined to #mi(`u`). Otherwise let #mi(`R`) be a longest path in the forest #mi(`F'`) of all vertices of #mi(`F`) that are different from #mi(`u`) and not joined to #mi(`u`). Let #mi(`r`) be an end of #mi(`R`). If #mi(`r`) had a neighbour #mi(`v`) in #mi(`F`) outside #mi(`F'`), then #mi(`v`) would be joined to #mi(`u`), and #mi(`r, v, u, x`) would be a path in #mi(`F`) that is longer than #mi(`P`). So #mi(`r`) has at most one neighbour in #mi(`F`). Hence it has exactly one, #mi(`R`) has at least two vertices, and #mi(`r`) is joined to #mi(`k`). The same holds for the other end of #mi(`R`). So #mi(`k`) and #mi(`R`) form a cycle that is disjoint from #mi(`h, x, u, w`), a contradiction.

Since there are no triangles, no two of the vertices that are joined to #mi(`u`) are joined to each other, and no two of the vertices #mi(`h, k, u`) are joined to each other. So #mi(`G`) is bipartite.

*Step 2.* We say that a vertex is a _leaf at_ #mi(`h, k`) if it is joined to #mi(`h`), to #mi(`k`) and to at most one further vertex. _If there are two different leaves #mi(`x, y`) at the same two vertices #mi(`h \neq k`), then #mi(`G`) is bipartite._ Indeed, a cycle that contains neither #mi(`h`) nor #mi(`k`) cannot go through #mi(`x`) or #mi(`y`). So it is disjoint from the cycle #mi(`h, x, k, y`), a contradiction. Hence every cycle contains #mi(`h`) or #mi(`k`), and Step 1 applies.

*Step 3.* _A shortest cycle #mi(`Z`) has length four._ Suppose that it is longer. Then a vertex outside #mi(`Z`) has at most one neighbour on #mi(`Z`), because two neighbours would give a shorter cycle. And #mi(`Z`) has no chords, so there are vertices outside #mi(`Z`). The end of a longest path in the forest #mi(`G - Z`) has at most one neighbour outside #mi(`Z`) and at most one on #mi(`Z`). This contradicts the minimum degree.

*Step 4.* Let #mi(`Z = a, b, c, d`) be a cycle of length four, and let #mi(`P`) be a longest path in the forest #mi(`G - Z`), with the ends #mi(`x, y`). A vertex outside #mi(`Z`) with at most one neighbour outside #mi(`Z`) has at least two neighbours on #mi(`Z`). Since there are no triangles, these are either #mi(`a, c`) or #mi(`b, d`). So it is a leaf at #mi(`a, c`) or at #mi(`b, d`), and it has exactly one neighbour outside #mi(`Z`). In particular this holds for #mi(`x`) and #mi(`y`), and #mi(`P`) has at least two vertices. If a third vertex is an end of a longest path in #mi(`G - Z`), or if #mi(`x`) and #mi(`y`) are leaves at the same pair, then Step 2 applies. So let #mi(`x`) be a leaf at #mi(`a, c`) and #mi(`y`) a leaf at #mi(`b, d`).

Let #mi(`P`) have at least three vertices, let #mi(`x, z, t`) be the first three of them, and let #mi(`w \neq x, t`) be a neighbour of #mi(`z`). Since there are no triangles, #mi(`w`) is not #mi(`a`) or #mi(`c`). If #mi(`w = b`), then the part of #mi(`P`) from #mi(`z`) to #mi(`y`) forms a cycle with #mi(`b`), and it is disjoint from the cycle #mi(`x, a, d, c`). This is a contradiction. The case #mi(`w = d`) is similar. So #mi(`w`) is outside #mi(`Z`), and #mi(`w, z, t, \dots`) is a longest path in #mi(`G - Z`). So #mi(`w`) is a third end.

Let #mi(`P = x, y`). Suppose that there is another vertex #mi(`w`) outside #mi(`Z`). It must have a neighbour #mi(`w'`) outside #mi(`Z`), since otherwise it would have three neighbours on #mi(`Z`). Then #mi(`w, w'`) is also a longest path, and #mi(`w`) is a third end. If there is no other vertex, then #mi(`G`) is bipartite with the two classes #mi(`\{x, b, d\}`) and #mi(`\{y, a, c\}`).]


= Proof of (B)

Let #mi(`G`) be as in (B). If #mi(`G`) has two disjoint cycles, their vertices have a certificate by Lemma 11. Otherwise Proposition 13 gives a cycle that satisfies (11), and its vertices have a certificate by Proposition 12. By Lemma 10 there is a certificate for #mi(`V`), and Lemma 9 proves the claim.#h(1fr) $square$

= Formal verification

Theorem 1 and its consequences are verified in Lean 4 with Mathlib, both v4.35.0. The formal proof follows the steps above and uses only Mathlib. The main statement is:

#block(fill: luma(246), inset: 9pt, radius: 3pt, width: 100%, breakable: false)[
  #set text(size: 8.6pt)
  #set par(justify: false)
```lean
def IsGood (G : Multigraph V E) : Prop :=
  ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ U.Nonempty ∧ U ⊆ params V E ∧
    ∀ θ ∈ U, ∀ v₀, ∃ a b, a ≤ b ∧ spectrum ℝ (G.jacobi v₀ θ.1 θ.2) = Icc a b

theorem good_iff (hG : G.Loopless) (hconn : G.Connected)
    (hdeg : ∀ v, 3 ≤ (Finset.univ.filter fun e => G.Inc e v).card)
    (hbip : ¬ G.Bipartite) : G.IsGood ↔ ∀ h, G.HasCycleAvoiding h
```
]

Here `params V E` is the set of all $(D, w)$ with positive weights, `G.jacobi v₀ D w` is the operator $H$ on the square summable functions on the universal cover with the base vertex `v₀`, and `G.HasCycleAvoiding h` says that some cycle does not contain `h`; two parallel edges form a cycle.

The proofs use only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. They were also accepted by `nanoda`, a type checker that is independent of Lean.

#block(width: 100%)[#set par(justify: false)
#set text(size: 9.4pt)
#align(center, table(columns: 2, align: (left, left), stroke: none, inset: (x: 9pt, y: 3.1pt),
  table.hline(stroke: 0.7pt),
  [*In this note*], [*In Lean* (namespace `JacobiGaps`)],
  table.hline(stroke: 0.4pt),
  [Theorem 1], [`partA`, `partB`],
  [Answer to Problem 16.4], [`good_iff`, `isGood_of_simple`, `doubledTriangle_spec`],
  [Lemma 2], [`exists_isSol`, `IsSol.unique`, `IsSol.linearised`, `exists_green`],
  [Lemma 3], [`hasDerivAt_physPhase`, `disjoint_of_phase`, `gap_label`, `encard_gaps_le`],
  [Lemma 4], [`apex_notMem`, `apex_green`],
  [Lemma 5], [`near_one`, `near_two`, `near_pole`],
  [Lemma 6], [`good_insert`, `exists_good`],
  [Proposition 7], [`card_le_encard_gaps`, `exists_exact`],
  [Conducting energies, certificates], [`Cond`, `Cert`],
  [Lemma 8, Lemma 9], [`Cond.exists_branch`, `Cond.window`, `Cond.eventually_no_gap`],
  [Lemma 10], [`Cond.persist`, `Cond.split`, `Cert.insert`, `Cert.extend`],
  [Lemma 11], [`CycleIn.exists_cert_two`],
  [Proposition 12], [`exists_min`, `crit_nondeg`, `exists_cond`, `CycleIn.exists_cert_chords`],
  [Proposition 13], [`Core.Theta`, `Core.Gr.hasTheta`, `cert_of_theta`],
  table.hline(stroke: 0.7pt)))]

= Remarks

+ By (A), Conjecture 10.4 of N. Avni, J. Breuer and B. Simon @abs holds for every graph with a vertex on all cycles: all #mi(`n - 1`) gaps are open for a dense open set of parameters. For general graphs the conjecture is false @watanabe @kang.
+ The proof of (B) uses that #mi(`G`) is not bipartite only at the end of Section 8. The bipartite graphs that occur there are the graphs #mi(`K_{3,m}`) with #mi(`m \ge 3`). So a connected bipartite graph of minimum degree at least three without a vertex on all cycles also has the property in (B), except possibly #mi(`K_{3,m}`). We do not decide these cases. This remark is not part of the formal proof.
+ A theorem of L. Lovász @lovasz describes all multigraphs of minimum degree at least three without two disjoint cycles. The earlier proof uses it. Proposition 13 is a weaker statement with a direct proof.
+ Regular graphs: @watanabe[Theorem 12.8], and independently S. Kang @kang. Graphs with two vertices: A. Figà-Talamanca and T. Steger @fts; J. Garza-Vargas and A. Kulkarni @gvk. Problem 7.2 of the last paper asks more generally for which graphs and parameters the spectrum is connected.
+ The fact that the labels in Lemma 3 are integers is known as gap labelling @sunada @abs. The formal proof does not use #mi(`C^*`)-algebras.
+ The file `EARLIER_PROOF.md` in the repository contains an earlier proof. It uses the theorem of Lovász and gap labelling. That proof is not formalized.
+ On 25 December 2026 we searched arXiv, Zenodo, GitHub and the web for an earlier answer to the problem and found none. We may have missed one.
+ The mathematics and the code were developed with AI assistance.

#set text(size: 9.2pt)
#bibliography("refs.yml", title: "References", style: "ieee")
