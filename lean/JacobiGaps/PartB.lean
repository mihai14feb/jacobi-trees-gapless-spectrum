import JacobiGaps.Base
import JacobiGaps.NoGap
import Mathlib.Topology.Order.IntermediateValue

/-!
# Part (B): graphs for which the spectrum is an interval on an open set of parameters
-/

open Filter Topology Set

namespace JacobiGaps

theorem spectrum_facts {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) : (spectrum ℝ T).Nonempty ∧ IsCompact (spectrum ℝ T) :=
  ⟨ContinuousFunctionalCalculus.spectrum_nonempty (R := ℝ) (p := IsSelfAdjoint) T hT,
    ContinuousFunctionalCalculus.isCompact_spectrum (R := ℝ) (p := IsSelfAdjoint) T⟩

namespace Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [DecidableEq E] [Fintype E] [Fintype V]

omit [DecidableEq E] [Fintype E] in
theorem Connected.cut' (h : G.Connected) (S : Finset V) (hS : S.Nonempty) (hS' : S ≠ Finset.univ) : ∃ γ, G.src γ ∉ S ∧ G.tgt γ ∈ S :=
  h.cut S hS (by by_contra hc; push Not at hc; exact hS' (Finset.eq_univ_of_forall hc))

omit [Fintype E] [Fintype V] in
instance (v₀ : V) : Nontrivial (L2 (G.Cover v₀)) := by
  refine ⟨⟨unitVec (Cover.root G v₀), 0, fun h => ?_⟩⟩
  have := congrArg norm h
  rw [norm_unitVec, norm_zero] at this
  exact one_ne_zero this

/-- A spectrum without bounded gaps is an interval. -/
theorem spectrum_eq_Icc {v₀ : V} {D : V → ℝ} {w : E → ℝ} (h : gaps (spectrum ℝ (G.jacobi v₀ D w)) = ∅) :
    ∃ a b, a ≤ b ∧ spectrum ℝ (G.jacobi v₀ D w) = Icc a b := by
  obtain ⟨hne, hcp⟩ := spectrum_facts (jacobi_isSelfAdjoint (G := G) (v₀ := v₀) D w)
  have hc := ordConnected_of_gaps hcp.isClosed h
  have h1 := eq_Icc_of_connected_compact ⟨hne, hc.isPreconnected⟩ hcp
  exact ⟨_, _, by
    obtain ⟨x, hx⟩ := hne
    rw [h1] at hx; exact hx.1.trans hx.2, h1⟩

theorem partB (hG : G.Loopless) (hconn : G.Connected) (hdeg : ∀ v, 3 ≤ (Finset.univ.filter fun e => G.Inc e v).card) (hbip : ¬ G.Bipartite)
    (hc : ∀ h, G.HasCycleAvoiding h) :
    ∃ U : Set ((V → ℝ) × (E → ℝ)), IsOpen U ∧ U.Nonempty ∧ ∀ θ ∈ U, (∀ e, 0 < θ.2 e) ∧
      ∀ v₀, ∃ a b, a ≤ b ∧ spectrum ℝ (G.jacobi v₀ θ.1 θ.2) = Icc a b := by
  obtain ⟨S, hS, h⟩ := exists_base hG hdeg hbip hc
  obtain ⟨D, a, ha, En, h1, -⟩ := Cert.extend hG hconn.cut' hS h
  set w : E → ℝ := fun e => Real.sqrt (a e) with hw
  have hwa : (fun e => w e ^ 2) = a := funext fun e => Real.sq_sqrt (ha e).le
  have hw0 (e : E) : 0 < w e := Real.sqrt_pos.2 (ha e)
  have h2 (v₀ : V) := Cond.eventually_no_gap (v₀ := v₀) hconn.cut' hG hw0 (D := D) fun j hj hj' => by
    obtain ⟨m, hm⟩ := h1 j hj (by rwa [Finset.card_univ])
    rw [hwa]; exact ⟨_, m, hm⟩
  obtain ⟨U, hU, hUo, hU0⟩ := eventually_nhds_iff.1 (eventually_all.2 h2)
  have hV : Nonempty V := by
    by_contra hV
    rw [not_nonempty_iff] at hV
    exact hbip ⟨fun _ => true, fun e => isEmptyElim (G.fst e)⟩
  exact ⟨U, hUo, ⟨_, hU0⟩, fun θ hθ => ⟨(hU θ hθ hV.some).1, fun v₀ => spectrum_eq_Icc (hU θ hθ v₀).2⟩⟩

end Multigraph

end JacobiGaps
