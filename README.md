# Gapless periodic Jacobi operators on trees

An answer to Problem 16.4 of Yusuke Watanabe, *Gaussian Belief Propagation and Periodic Jacobi Matrices on Trees*
([arXiv 2611.29381](https://arxiv.org/abs/2611.29381)), verified in Lean 4.

**Paper:** [Gapless periodic Jacobi operators on trees](paper/jacobi-trees-gapless-spectrum.pdf) (12 pages, Typst source in
`paper/src/`). The same proof in Markdown, with the names of the Lean theorems: [PROOF.md](PROOF.md).
**Lean 4:** the statements and the final theorem are in [Statement.lean](lean/JacobiGaps/Statement.lean).

**Status (2026-12-25).** Both parts of the theorem are formalized in Lean 4 without `sorry` and without extra hypotheses. The proof uses
only the standard axioms `propext`, `Classical.choice` and `Quot.sound`. It was also accepted by `nanoda`, a type checker written
independently of Lean (58662 declarations, including the parts of Mathlib that are used). No human expert has reviewed it. A search of
arXiv, Zenodo, GitHub and the web on 2026-12-25 found no earlier answer to the problem.

## The statement

Let G be a finite connected multigraph without loops, with n vertices, a number D_v at each vertex and a positive weight w_e on each
edge. These parameters lift to the universal cover of G, which is a tree, and define a bounded self-adjoint operator

    (H psi)(x) = D_x psi(x) + sum of w_xy psi(y) over the neighbours y of x

on the square summable functions on this tree. Its spectrum has at most n - 1 bounded gaps.

Watanabe proved that for a nonbipartite regular graph of degree at least three there is a nonempty open set of parameters for which the
spectrum is an interval. Problem 16.4 asks whether this holds for every connected nonbipartite graph of minimum degree at least three.

**Theorem.**

- **(A)** If some vertex lies on every cycle of G, then the parameters for which the spectrum has exactly n - 1 gaps form an open and
  dense set.
- **(B)** If G is not bipartite, has minimum degree at least three, and no vertex lies on every cycle, then there is a nonempty open set
  of parameters for which the spectrum is an interval.

So the answer to the problem is yes exactly for the graphs in which no vertex lies on every cycle. This includes all **simple** graphs.
For **multigraphs** the answer is no in general: the triangle with two doubled edges is a counterexample.

```lean
def IsGood (G : Multigraph V E) : Prop :=
  ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ U.Nonempty ∧ U ⊆ params V E ∧
    ∀ θ ∈ U, ∀ v₀, ∃ a b, a ≤ b ∧ spectrum ℝ (G.jacobi v₀ θ.1 θ.2) = Icc a b

theorem good_iff (hG : G.Loopless) (hconn : G.Connected)
    (hdeg : ∀ v, 3 ≤ (Finset.univ.filter fun e => G.Inc e v).card)
    (hbip : ¬ G.Bipartite) : G.IsGood ↔ ∀ h, G.HasCycleAvoiding h
```

Here `params V E` is the set of all (D, w) with positive weights, `G.jacobi v₀ D w` is the operator H on the universal cover with base
vertex `v₀`, and `G.HasCycleAvoiding h` says that some cycle does not contain `h`. Two parallel edges form a cycle.

Part (A) also shows that Conjecture 10.4 of Avni, Breuer and Simon ([arXiv 1911.02612](https://arxiv.org/abs/1911.02612)), which is false
in general, is true for every graph with a vertex on all cycles.

## The idea

1. The diagonal Green functions satisfy a finite system of equations. The sum of the arguments of its solution, the phase, grows from 0 to
   nπ along the energy axis. It does not grow in a gap, and there it is one of the numbers π, 2π, …, (n − 1)π.
2. **(A)** If h lies on every cycle, G − h is a forest. Near every eigenvalue of its matrix there is a gap, for generic parameters. This is
   shown with explicit quadratic forms that bound H − x from below on the points over h.
3. **(B)** If at each phase π, 2π, …, (n − 1)π some Green function has a positive imaginary part, there is no gap, and this is stable under
   small changes of the parameters. It is enough to find such parameters for a part of the graph, because vertices can be added one by one.
4. Two disjoint cycles are such a part. A cycle with enough chords is also one. Here the chords are weak, and the right solution is found
   at the minimum of a function on the hyperbolic plane.
5. If a graph as in (B) has no two disjoint cycles, it contains a cycle with enough chords.

| Statement | Paper | Lean 4 |
| --- | --- | --- |
| Answer to Problem 16.4 | Theorem 1 | `good_iff`, `isGood_of_simple`, `doubledTriangle_spec` |
| Part (A) | Theorem 1, Section 3 | `partA`, `not_isGood` |
| Part (B) | Theorem 1, Section 9 | `partB` |
| Green functions | Lemma 2 | `exists_isSol`, `IsSol.unique`, `exists_green` |
| Phase and labels of the gaps | Lemma 3 | `disjoint_of_phase`, `gap_label`, `encard_gaps_le` |
| Certificates for gaps | Lemmas 4 and 5 | `apex_notMem`, `near_one`, `near_two`, `near_pole` |
| Exactly n − 1 gaps for a dense set | Proposition 7 | `card_le_encard_gaps`, `exists_exact` |
| No gaps, stable under small changes | Lemma 9 | `Cond.eventually_no_gap` |
| Adding a vertex | Lemma 10 | `Cert.insert`, `Cert.extend` |
| Two disjoint cycles | Lemma 11 | `CycleIn.exists_cert_two` |
| A cycle with chords | Proposition 12 | `CycleIn.exists_cert_chords` |
| Graphs without two disjoint cycles | Proposition 13 | `Core.Gr.hasTheta` |

[EARLIER_PROOF.md](EARLIER_PROOF.md) contains a first proof on paper, which uses more results from the literature. It is not formalized. An
AI review by Gemini found no gap in this first proof and asked for some clarifications, which are in the text. The scripts in
[numerics](numerics) are numerical checks for the first proof. They need NumPy, SciPy and, for `classify.py`, NetworkX.

## Earlier work

- The problem, and the case of regular graphs: Yusuke Watanabe, arXiv 2611.29381, Theorem 12.8. Regular graphs also independently:
  S. Kang, [Zenodo 23919706](https://doi.org/10.5281/zenodo.23919706).
- Graphs with two vertices: A. Figà-Talamanca and T. Steger; J. Garza-Vargas and A. Kulkarni, [arXiv 1912.10137](https://arxiv.org/abs/1912.10137).
- Gap labelling: T. Sunada; N. Avni, J. Breuer and B. Simon.
- Graphs without two disjoint cycles: L. Lovász, Mat. Lapok 16 (1965), 289–299. The Lean proof does not use this theorem. It proves a
  weaker statement directly.

## Checking the proof

```
cd lean
lake exe cache get
lake build
```

This needs [elan](https://github.com/leanprover/elan); the versions are Lean 4.35.0 and Mathlib v4.35.0. To see the axioms, add
`#print axioms JacobiGaps.Multigraph.good_iff` to a file that imports `JacobiGaps`.

The mathematics and the code were developed with AI assistance. The repository is licensed under the [Apache License 2.0](LICENSE).
Corrections are welcome as issues.
