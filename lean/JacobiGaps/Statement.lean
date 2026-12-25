import JacobiGaps.ApexGaps
import JacobiGaps.Stable

/-!
# The answer to Problem 16.4 of arXiv 2611.29381

`G` is a finite connected multigraph without loops, with `n` vertices. The parameters are a potential `D v` for every vertex and a weight
`w e > 0` for every edge. `G.jacobi v₀ D w` is the lifted Jacobi operator on the square summable functions on the universal cover of `G` with
base vertex `v₀`.

* `partA`: if some vertex `h` lies on every cycle, the parameters for which the spectrum has exactly `n - 1` bounded gaps form an open and
  dense set.
* `partB` (in `PartB.lean`): if `G` is not bipartite, has minimum degree at least three and no vertex lies on every cycle, then the spectrum
  is an interval for a nonempty open set of parameters.
* `good_iff`: for a connected nonbipartite graph of minimum degree at least three, there is a nonempty open set of parameters for which the
  spectrum is an interval if and only if no vertex lies on every cycle.
* `isGood_of_simple`: for simple graphs the answer to the question is yes.
* `doubledTriangle_spec`: for multigraphs it is no; the triangle with two doubled edges is a counterexample.
-/

open Filter Topology Set

namespace JacobiGaps.Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] [Fintype V] [Fintype E] {G : Multigraph V E}

/-- The parameters with positive weights. -/
def params (V E : Type*) : Set ((V → ℝ) × (E → ℝ)) := {θ | ∀ e, 0 < θ.2 e}

/-- The parameters with positive weights for which the spectrum has exactly `n - 1` bounded gaps, for every base vertex. -/
def maxGaps (G : Multigraph V E) : Set ((V → ℝ) × (E → ℝ)) :=
  {θ | (∀ e, 0 < θ.2 e) ∧ ∀ v₀, (gaps (spectrum ℝ (G.jacobi v₀ θ.1 θ.2))).encard = (Fintype.card V - 1 : ℕ)}

/-- There is a nonempty open set of parameters with positive weights for which the spectrum is an interval. -/
def IsGood (G : Multigraph V E) : Prop :=
  ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ U.Nonempty ∧ U ⊆ params V E ∧
    ∀ θ ∈ U, ∀ v₀, ∃ a b, a ≤ b ∧ spectrum ℝ (G.jacobi v₀ θ.1 θ.2) = Icc a b

/-- **Part (A).** If the vertex `h` lies on every cycle, then exactly `n - 1` bounded gaps occur for an open and dense set of parameters. -/
theorem partA (hG : G.Loopless) (hconn : G.Connected) {h : V} (hc : ¬ G.HasCycleAvoiding h) :
    IsOpen G.maxGaps ∧ params V E ⊆ closure G.maxGaps := by
  constructor
  · refine isOpen_iff_mem_nhds.2 fun θ hθ => ?_
    obtain ⟨D, w⟩ := θ
    obtain ⟨hw, hgap⟩ := hθ
    have h1 : ∀ᶠ θ : (V → ℝ) × (E → ℝ) in 𝓝 (D, w), ∀ e, 0 < θ.2 e := by
      refine eventually_all.2 fun e => ?_
      have : Continuous fun θ : (V → ℝ) × (E → ℝ) => θ.2 e := by fun_prop
      exact this.continuousAt.eventually (lt_mem_nhds (hw e))
    have hfin : (gaps (spectrum ℝ (G.jacobi h D w))).Finite := by
      rw [← encard_ne_top_iff, hgap h]; exact ENat.natCast_ne_top _
    have h2 := eventually_encard_gaps_le_family (continuous_jacobi (G := G) (v₀ := h)) (fun θ => jacobi_isSelfAdjoint θ.1 θ.2) (D, w) hfin
    filter_upwards [h1, h2] with θ h3 h4
    refine ⟨h3, fun v₀ => le_antisymm (encard_gaps_le hconn.cut' hG fun e => (h3 e).ne') ?_⟩
    rw [spectrum_base hconn.cut' v₀ h, ← hgap h]
    exact h4
  · rintro ⟨D₀, w₀⟩ hw₀
    refine Metric.mem_closure_iff.2 fun ε hε => ?_
    obtain ⟨D, w, h1, h2, h3, h4⟩ := exists_exact hconn.cut' hG hc D₀ hw₀ hε
    refine ⟨(D, w), ⟨h3, fun v₀ => ?_⟩, ?_⟩
    · rw [spectrum_base hconn.cut' v₀ h]; exact h4
    · rw [Prod.dist_eq, max_lt_iff, dist_pi_lt_iff hε, dist_pi_lt_iff hε]
      exact ⟨fun v => by rw [dist_comm, Real.dist_eq]; exact h1 v, fun e => by rw [dist_comm, Real.dist_eq]; exact h2 e⟩

theorem gaps_Icc (a b : ℝ) : gaps (Icc a b) = ∅ := by
  refine eq_empty_iff_forall_notMem.2 fun p hp => ?_
  obtain ⟨h1, h2, h3, h4⟩ := hp
  exact Set.disjoint_left.1 h4 (show (p.1 + p.2) / 2 ∈ Ioo p.1 p.2 from ⟨by linarith, by linarith⟩) ⟨by linarith [h2.1], by linarith [h3.2]⟩

/-- If some vertex lies on every cycle and there are at least two vertices, then `G` is not good. -/
theorem not_isGood (hG : G.Loopless) (hconn : G.Connected) (hV : 2 ≤ Fintype.card V) {h : V} (hc : ¬ G.HasCycleAvoiding h) : ¬ G.IsGood := by
  rintro ⟨U, hUo, ⟨θ, hθ⟩, hUp, hU⟩
  obtain ⟨θ', hθ', hm⟩ := mem_closure_iff.1 ((partA hG hconn hc).2 (hUp hθ)) U hUo hθ
  obtain ⟨a, b, -, h1⟩ := hU θ' hθ' h
  have h2 := hm.2 h
  rw [h1, gaps_Icc, encard_empty] at h2
  have h3 : Fintype.card V - 1 = 0 := by exact_mod_cast h2.symm
  omega

/-- **Answer to Problem 16.4.** Let `G` be connected, without loops, not bipartite and of minimum degree at least three. Then `G` is good if
and only if no vertex lies on every cycle. -/
theorem good_iff (hG : G.Loopless) (hconn : G.Connected) (hdeg : ∀ v, 3 ≤ (Finset.univ.filter fun e => G.Inc e v).card)
    (hbip : ¬ G.Bipartite) : G.IsGood ↔ ∀ h, G.HasCycleAvoiding h := by
  refine ⟨fun hgood h => ?_, fun hc => ?_⟩
  · by_contra hc
    refine not_isGood hG hconn ?_ hc hgood
    obtain ⟨e, -⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (hdeg h))
    exact Fintype.one_lt_card_iff.2 ⟨_, _, hG e⟩
  · obtain ⟨U, h1, h2, h3⟩ := partB hG hconn hdeg hbip hc
    exact ⟨U, h1, h2, fun θ hθ => (h3 θ hθ).1, fun θ hθ => (h3 θ hθ).2⟩

/-- **Simple graphs.** If moreover two vertices are joined by at most one edge, the answer to the question of Problem 16.4 is yes. -/
theorem isGood_of_simple (hG : G.Loopless) (hconn : G.Connected) (hdeg : ∀ v, 3 ≤ (Finset.univ.filter fun e => G.Inc e v).card)
    (hbip : ¬ G.Bipartite) (hsimple : ∀ e e' u v, G.Joins e u v → G.Joins e' u v → e = e') : G.IsGood := by
  refine (good_iff hG hconn hdeg hbip).2 fun h => ?_
  by_contra hc
  obtain ⟨e₀, he₀⟩ := Finset.card_pos.1 (lt_of_lt_of_le (by norm_num) (hdeg h))
  obtain ⟨v, hv, hl⟩ := exists_leaf hG hc (S := Finset.univ.erase h) ⟨G.other e₀ h, by simp [G.other_ne hG]⟩ (by simp)
  have hvh : v ≠ h := (Finset.mem_erase.1 hv).1
  -- at most one edge goes from `v` to `h`, and at most one to another vertex
  have h1 : (Finset.univ.filter fun e => G.Inc e v).card ≤ (Finset.univ : Finset Bool).card := by
    refine Finset.card_le_card_of_injOn (fun e => decide (G.other e v = h)) (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
    intro e he e' he' hee
    have hi : G.Inc e v := by simpa using he
    have hi' : G.Inc e' v := by simpa using he'
    simp only [decide_eq_decide] at hee
    by_cases h2 : G.other e v = h
    · exact hsimple e e' v h (h2 ▸ joins_other hi) (hee.1 h2 ▸ joins_other hi')
    · exact hl e e' _ _ (Finset.mem_erase.2 ⟨h2, Finset.mem_univ _⟩) (Finset.mem_erase.2 ⟨fun h3 => h2 (hee.2 h3), Finset.mem_univ _⟩)
        (joins_other hi) (joins_other hi')
  have h2 := (hdeg v).trans h1
  simp at h2

/-- The triangle in which the two edges at the vertex `0` are doubled. -/
def doubledTriangle : Multigraph (Fin 3) (Fin 5) where
  fst := ![0, 0, 0, 0, 1]
  snd := ![1, 1, 2, 2, 2]

/-- **Multigraphs.** With parallel edges the answer is no: the triangle with two doubled edges is connected, has no loops, is not bipartite and
has minimum degree three, but it is not good. -/
theorem doubledTriangle_spec : doubledTriangle.Loopless ∧ doubledTriangle.Connected ∧ ¬ doubledTriangle.Bipartite ∧
    (∀ v, 3 ≤ (Finset.univ.filter fun e => doubledTriangle.Inc e v).card) ∧ ¬ doubledTriangle.IsGood := by
  have hG : doubledTriangle.Loopless := by unfold Loopless; decide
  have hadj : ∀ u v : Fin 3, u ≠ v → ∃ e, doubledTriangle.Joins e u v := by unfold Joins; decide
  have hconn : doubledTriangle.Connected := fun u v => by
    by_cases huv : u = v
    · rw [huv]
    · exact Relation.ReflTransGen.single (hadj u v huv)
  refine ⟨hG, hconn, ?_, by decide, not_isGood hG hconn (by decide) (h := 0) ?_⟩
  · rintro ⟨col, hcol⟩
    have h1 : col 0 ≠ col 1 := hcol 0
    have h2 : col 0 ≠ col 2 := hcol 2
    have h3 : col 1 ≠ col 2 := hcol 4
    revert h1 h2 h3
    cases col 0 <;> cases col 1 <;> cases col 2 <;> simp
  · rintro ⟨n, c, e, -, he, hj, hne⟩
    have key : ∀ (e : Fin 5) (u v : Fin 3), doubledTriangle.Joins e u v → u ≠ 0 → v ≠ 0 → e = 4 := by unfold Joins; decide
    have h1 : e 0 = e 1 := (key _ _ _ (hj 0) (hne _) (hne _)).trans (key _ _ _ (hj 1) (hne _) (hne _)).symm
    have : Fact (1 < n + 2) := ⟨by omega⟩
    exact zero_ne_one (he h1)

end JacobiGaps.Multigraph
