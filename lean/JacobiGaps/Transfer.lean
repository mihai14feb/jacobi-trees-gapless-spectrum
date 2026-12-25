import JacobiGaps.Window
import JacobiGaps.Insert

/-!
# Certificates are stable

A certificate for some potentials and nonnegative weights gives a certificate for all nearby potentials and weights, so in particular one with
positive weights.
-/

open Complex Filter Topology Set

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype E] [Fintype V] [DecidableEq E]

theorem Cert.eventually {S : Finset V} (hS : S.Nonempty) {D : V → ℝ} {a : E → ℝ} (h : G.Cert S D a) :
    ∀ᶠ θ in 𝓝 (D, a), G.Cert S θ.1 θ.2 := by
  obtain ⟨En, h1, h2⟩ := h
  have h3 (j : ℕ) : ∃ r > 0, 1 ≤ j → j < S.card → ∀ δ, 0 < δ → δ < r → ∀ᶠ θ in 𝓝 (D, a),
      ∃ E' m', |E' - En j| ≤ δ ∧ G.Cond S θ.1 θ.2 E' m' ∧ G.phase (par S θ.1 θ.2 E') m' = j * Real.pi := by
    by_cases hj : 1 ≤ j ∧ j < S.card
    swap
    · exact ⟨1, one_pos, fun h4 h5 => absurd ⟨h4, h5⟩ hj⟩
    obtain ⟨m, hm, hp⟩ := h1 j hj.1 hj.2
    obtain ⟨N, r, hr, hN⟩ := hm.window hS
    refine ⟨r, hr, fun _ _ δ hδ0 hδ => ?_⟩
    filter_upwards [hN δ hδ0 hδ] with θ hθ
    obtain ⟨h4, h5, h6⟩ := hθ
    rw [hp] at h5 h6
    have hle : En j - δ ≤ En j + δ := by linarith
    have h7 (x : ℝ) (hx : x ∈ Icc (En j - δ) (En j + δ)) : |x - En j| ≤ δ := abs_le.2 ⟨by linarith [hx.1], by linarith [hx.2]⟩
    have h8 : ContinuousOn (fun x : ℝ => G.phase (parQ S (θ, (x : ℂ))) (N (θ, (x : ℂ)))) (Icc (En j - δ) (En j + δ)) := by
      intro x hx
      have h9 := (h4 x (h7 x hx)).self_of_nhds.2.1
      have h10 : ContinuousAt (fun x : ℝ => (θ, (x : ℂ))) x := by fun_prop
      exact (ContinuousAt.comp (g := fun q => G.phase (parQ S q) (N q)) (f := fun x : ℝ => (θ, (x : ℂ))) h9 h10).continuousWithinAt
    obtain ⟨E', hE, hE'⟩ := intermediate_value_Icc hle h8 ⟨h5.le, h6.le⟩
    have h9 := (h4 E' (h7 E' hE)).self_of_nhds.2.2
    exact ⟨E', N (θ, (E' : ℂ)), h7 E' hE, ⟨h9.sys, h9.nondeg, h9.dens, fun γ hγ => (hm.pos γ hγ).imp (h9.pos γ) id⟩, hE'⟩
  choose r hr h4 using h3
  have h5 : ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ ∧ ∀ j ∈ Finset.range S.card, δ < r j ∧ (2 ≤ j → 2 * δ < En j - En 1) := by
    refine (eventually_mem_nhdsWithin).and ((Filter.eventually_all_finset _).2 fun j hj => ?_)
    refine (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (hr j))).and ?_
    by_cases hj2 : 2 ≤ j
    · have h6 : 0 < En j - En 1 := sub_pos.2 (h2 j hj2 (Finset.mem_range.1 hj))
      filter_upwards [eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (half_pos h6))] with δ hδ _
      linarith
    · exact Eventually.of_forall fun _ h => absurd h hj2
  obtain ⟨δ, hδ0, hδ⟩ := h5.exists
  have h6 : ∀ᶠ θ in 𝓝 (D, a), ∀ j ∈ Finset.range S.card, 1 ≤ j →
      ∃ E' m', |E' - En j| ≤ δ ∧ G.Cond S θ.1 θ.2 E' m' ∧ G.phase (par S θ.1 θ.2 E') m' = j * Real.pi := by
    refine (Filter.eventually_all_finset _).2 fun j hj => ?_
    by_cases hj1 : 1 ≤ j
    · filter_upwards [h4 j hj1 (Finset.mem_range.1 hj) δ hδ0 (hδ j hj).1] with θ hθ _ using hθ
    · exact Eventually.of_forall fun _ h => absurd h hj1
  filter_upwards [h6] with θ hθ
  have h7 (j : ℕ) : ∃ E' : ℝ, 1 ≤ j → j < S.card →
      |E' - En j| ≤ δ ∧ ∃ m', G.Cond S θ.1 θ.2 E' m' ∧ G.phase (par S θ.1 θ.2 E') m' = j * Real.pi := by
    by_cases hj : 1 ≤ j ∧ j < S.card
    · obtain ⟨E', m', h8, h9, h10⟩ := hθ j (Finset.mem_range.2 hj.2) hj.1
      exact ⟨E', fun _ _ => ⟨h8, m', h9, h10⟩⟩
    · exact ⟨0, fun h8 h9 => absurd ⟨h8, h9⟩ hj⟩
  choose E' hE' using h7
  refine ⟨E', fun j hj1 hj2 => (hE' j hj1 hj2).2, fun j hj1 hj2 => ?_⟩
  have h8 := abs_le.1 (hE' j (by omega) hj2).1
  have h9 := abs_le.1 (hE' 1 le_rfl (by omega)).1
  have h10 := (hδ j (Finset.mem_range.2 hj2)).2 hj1
  linarith [h8.1, h9.2]

theorem Cert.exists_pos {S : Finset V} (hS : S.Nonempty) {D : V → ℝ} {a : E → ℝ} (ha : ∀ e, 0 ≤ a e) (h : G.Cert S D a) :
    ∃ D a, (∀ e, 0 < a e) ∧ G.Cert S D a := by
  have h1 : Tendsto (fun ε : ℝ => (D, fun e => a e + ε)) (𝓝[>] 0) (𝓝 (D, a)) := by
    have h2 : Continuous fun ε : ℝ => (D, fun e => a e + ε) := by fun_prop
    have h3 := h2.tendsto 0
    simp only [add_zero] at h3
    exact h3.mono_left nhdsWithin_le_nhds
  obtain ⟨ε, h2, h3⟩ := ((h1.eventually (h.eventually hS)).and self_mem_nhdsWithin).exists
  exact ⟨D, fun e => a e + ε, fun e => add_pos_of_nonneg_of_pos (ha e) h3, h2⟩

end JacobiGaps.Multigraph
