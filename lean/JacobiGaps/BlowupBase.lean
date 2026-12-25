import JacobiGaps.Blowup
import JacobiGaps.Phase

/-!
# The base point of the rescaled equations

At `c = 0` the critical point gives a zero of the rescaled equations, and the derivative in the unknowns is injective.
-/

open Complex Finset
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph.ChordData

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} [Fintype E] [Nonempty ι] {C : G.CycleIn ι} {x₀ : ι} (T : ChordData C x₀)

/-- The squares of the values on the cycle. -/
noncomputable def P (x : ι) : ℂ := T.ω x * T.p x ^ 2

theorem norm_ω (x : ι) : ‖T.ω x‖ = 1 := by
  have h2 := congrArg norm (T.hω x)
  rw [norm_mul, RCLike.norm_conj, norm_one, ← sq] at h2
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2

theorem norm_P (x : ι) : ‖T.P x‖ = normSq (T.p x) := by
  rw [P, norm_mul, T.norm_ω, one_mul, norm_pow, Complex.normSq_eq_norm_sq]

/-- The Green function of the cycle without chords. -/
noncomputable def g₀ (x : ι) : ℂ := I / (2 * T.s) * normSq (T.p x)

variable [DecidableEq V] [Fintype ι]

open Classical in
/-- The values on the other darts at the base point. -/
noncomputable def Q₀ (γ : E × Bool) : ℂ := if ¬ C.On γ.1 ∧ G.tgt γ ∈ C.supp then T.g₀ (C.idx (G.tgt γ)) else 0

theorem Q₀_eq {γ : E × Bool} (h : ¬ C.On γ.1) (h2 : G.tgt γ ∈ C.supp) : T.Q₀ γ = T.g₀ (C.idx (G.tgt γ)) := by
  rw [Q₀, ite_eq_left ⟨h, h2⟩]

variable [DecidableEq E]

omit [DecidableEq E] in
theorem b_tgt {γ : E × Bool} (h : T.b γ.1 ≠ 0) : ¬ C.On γ.1 ∧ G.tgt γ ∈ C.supp ∧ G.src γ ∈ C.supp := by
  refine ⟨fun h1 => h (T.hb1 _ h1), ?_⟩
  obtain ⟨⟨i, hi⟩, ⟨k, hk⟩⟩ := T.hb2 _ h
  obtain ⟨e, d⟩ := γ
  cases d
  · exact ⟨C.mem_supp.2 ⟨i, hi⟩, C.mem_supp.2 ⟨k, hk⟩⟩
  · exact ⟨C.mem_supp.2 ⟨k, hk⟩, C.mem_supp.2 ⟨i, hi⟩⟩

omit [DecidableEq E] in
/-- A sum over the cycle and the chords at each vertex is a sum over the chords. -/
theorem sum_W (f : ι → ℂ) (Q : Darts E) :
    ∑ x, f x * T.W Q x = ∑ e, (T.b e : ℂ) * (f (C.idx (G.fst e)) * Q (e, true) + f (C.idx (G.snd e)) * Q (e, false)) := by
  classical
  have h1 (x : ι) : f x * T.W Q x = ∑ γ : E × Bool, if G.src γ = C.c x then f x * (T.b γ.1 * Q γ) else 0 := by
    rw [W, outSum, mul_sum, sum_filter]
  simp only [h1]
  rw [sum_comm, sum_darts]
  refine sum_congr rfl fun e _ => ?_
  have h2 (γ : E × Bool) : (∑ x, if G.src γ = C.c x then f x * (T.b γ.1 * Q γ) else 0) = f (C.idx (G.src γ)) * (T.b γ.1 * Q γ) := by
    by_cases h : T.b γ.1 = 0
    · simp [h]
    · obtain ⟨i, hi⟩ := C.mem_supp.1 (T.b_tgt h).2.2
      rw [← hi, C.idx_c, sum_eq_single i]
      · simp
      · intro k _ hk
        rw [ite_eq_right fun h => hk (C.c_inj h).symm]
      · simp
  rw [h2, h2]
  simp only [src, ite_true]
  simp only [Bool.false_eq_true, ite_false]
  ring

omit [DecidableEq E] in
theorem crit' : ∑ x, T.ω x * T.p x ^ 2 * T.W T.Q₀ x = 0 := by
  rw [T.sum_W]
  have h2 : I / (2 * T.s) * ∑ e, (T.b e : ℂ) * (T.ω (C.idx (G.fst e)) * T.p (C.idx (G.fst e)) ^ 2 * normSq (T.p (C.idx (G.snd e))) +
      T.ω (C.idx (G.snd e)) * T.p (C.idx (G.snd e)) ^ 2 * normSq (T.p (C.idx (G.fst e)))) = 0 := by rw [T.crit, mul_zero]
  rw [mul_sum] at h2
  refine Eq.trans (sum_congr rfl fun e _ => ?_) h2
  by_cases h : T.b e = 0
  · simp [h]
  · have h3 := T.b_tgt (γ := (e, true)) h
    have h4 := T.b_tgt (γ := (e, false)) h
    rw [T.Q₀_eq h3.1 h3.2.1, T.Q₀_eq h4.1 h4.2.1]
    simp only [tgt, ite_true, Bool.false_eq_true, ite_false, g₀]
    ring

omit [DecidableEq E] in
theorem conj_W (x : ι) : conj (T.W T.Q₀ x) = -T.W T.Q₀ x := by
  rw [W, outSum, map_sum, ← sum_neg_distrib]
  refine sum_congr rfl fun γ _ => ?_
  have h1 : conj (T.Q₀ γ) = -T.Q₀ γ := by
    unfold Q₀; split
    · simp only [g₀, map_mul, map_div₀, conj_I, conj_ofReal, map_ofNat]; ring
    · simp
  rw [map_mul, h1, conj_ofReal]; ring

omit [DecidableEq E] in
theorem crit'' : ∑ x, conj (T.ω x) * T.A' x ^ 2 * T.W T.Q₀ x = 0 := by
  have h1 := congrArg conj T.crit'
  rw [map_sum, map_zero] at h1
  simp only [map_mul, map_pow, T.conj_W] at h1
  rw [← neg_eq_zero, ← sum_neg_distrib]
  refine Eq.trans (sum_congr rfl fun x _ => ?_) h1
  simp only [A']; ring

omit [DecidableEq V] [Fintype ι] [DecidableEq E] in
/-- The denominator at a vertex of the cycle. -/
theorem den {ζ ζ' : ℂ} (h : ∀ x, T.p x + ζ * T.B x ≠ 0) (h' : ∀ x, T.A' x + ζ' * T.B' x ≠ 0) (x : ι) :
    (T.u + T.v - rat C.σ T.u T.p T.B ζ (C.σ x) - rat C.σ.symm T.u T.A' T.B' ζ' (C.σ.symm x)) *
      ((T.p x + ζ * T.B x) * (T.A' x + ζ' * T.B' x)) = -(2 * I * T.s) * (1 - ζ * ζ') := by
  have h1 := h x
  have h2 := h' x
  have h3 := T.hp x
  have h4 := T.recB x
  have h5 : (T.u + T.v - rat C.σ T.u T.p T.B ζ (C.σ x) - rat C.σ.symm T.u T.A' T.B' ζ' (C.σ.symm x)) *
      ((T.p x + ζ * T.B x) * (T.A' x + ζ' * T.B' x)) =
      (T.u + T.v) * ((T.p x + ζ * T.B x) * (T.A' x + ζ' * T.B' x)) - T.u * (T.p (C.σ x) + ζ * T.B (C.σ x)) * (T.A' x + ζ' * T.B' x) -
        T.u * (T.A' (C.σ.symm x) + ζ' * T.B' (C.σ.symm x)) * (T.p x + ζ * T.B x) := by
    unfold rat
    rw [Equiv.symm_apply_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
    field_simp
  rw [h5]
  have h6 : (T.u + T.v) * (T.p x + ζ * T.B x) - T.u * (T.p (C.σ x) + ζ * T.B (C.σ x)) =
      T.v * (T.p (C.σ.symm x) + ζ * T.B (C.σ.symm x)) := by
    linear_combination T.v * h3 + ζ * T.v * h4 +
      (T.u * (T.p (C.σ x) + ζ * T.B (C.σ x)) - T.u * (T.p x + ζ * T.B x)) * T.huv
  have h7 := T.hw x
  have h8 := T.hωσs x
  have h9 := T.hωσs' x
  have h10 := T.hω x
  have h11 := T.hω (C.σ.symm x)
  have h12 : T.B (C.σ.symm x) = T.u ^ 2 * conj (T.ω x) * conj (T.p (C.σ.symm x)) := by rw [B, h9]
  have h13 : T.v ^ 2 * T.ω x = T.ω (C.σ.symm x) := by
    rw [h8]; linear_combination (T.u * T.v + 1) * T.ω (C.σ.symm x) * T.huv
  have h14 : T.B' (C.σ.symm x) = T.v ^ 2 * T.ω x * T.p (C.σ.symm x) := by rw [B', h13]
  have h15 : T.u * (T.A' (C.σ.symm x) + ζ' * T.B' (C.σ.symm x)) * (T.p x + ζ * T.B x) -
      T.v * (T.p (C.σ.symm x) + ζ * T.B (C.σ.symm x)) * (T.A' x + ζ' * T.B' x) = 2 * I * T.s * (1 - ζ * ζ') := by
    rw [h12, h14]
    simp only [A', B, B']
    have huv := T.huv
    have e1 : T.u * T.v ^ 2 = T.v := by linear_combination T.v * huv
    have e2 : T.v * T.u ^ 2 = T.u := by linear_combination T.u * huv
    linear_combination (1 - ζ * ζ' * (T.ω x * conj (T.ω x))) * h7 - 2 * I * T.s * ζ * ζ' * h10 +
      ζ' * T.ω x * T.p (C.σ.symm x) * (T.p x + ζ * (conj (T.ω x) * conj (T.p x))) * e1 -
      ζ * conj (T.ω x) * conj (T.p (C.σ.symm x)) * (conj (T.p x) + ζ' * (T.ω x * T.p x)) * e2
  linear_combination (T.A' x + ζ' * T.B' x) * h6 - h15

end JacobiGaps.Multigraph.ChordData
