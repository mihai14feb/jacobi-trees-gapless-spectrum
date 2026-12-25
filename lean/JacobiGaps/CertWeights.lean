import JacobiGaps.CertOne
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.BigOperators.Field

/-!
# The weights for the second case, and a discrete Poisson equation
-/

open Finset Set

namespace JacobiGaps

variable {P : Type*} [Fintype P] [DecidableEq P]

/-- If no weight dominates, there are numbers `b γ` in `[0, 1)` with sum `1` and `b (1 - b)` proportional to the weights. -/
theorem exists_weights {u : P → ℝ} (hu : ∀ γ, 0 ≤ u γ) {q : P} (hq : ∀ γ, u γ ≤ u q) (h : 2 * u q < ∑ γ, u γ) :
    ∃ x > 0, ∃ b : P → ℝ, (∀ γ, b γ * (1 - b γ) = u γ * x) ∧ (∀ γ, 0 ≤ b γ) ∧ (∀ γ, b γ < 1) ∧ ∑ γ, b γ = 1 := by
  have hq0 : 0 < u q := by
    by_contra h0
    have h1 (γ : P) : u γ = 0 := le_antisymm ((hq γ).trans (not_lt.1 h0)) (hu γ)
    simp [h1] at h
  set r : P → ℝ → ℝ := fun γ x => Real.sqrt (1 - 4 * u γ * x) with hr
  have hrc (γ : P) : Continuous (r γ) := by fun_prop
  set x₀ := 1 / (4 * u q) with hx₀
  have hx₀0 : 0 < x₀ := by positivity
  have h1 (γ : P) {x : ℝ} (hx : x ∈ Icc 0 x₀) : 4 * u γ * x ≤ 1 := by
    have h2 : 4 * u q * x₀ = 1 := by rw [hx₀]; field_simp
    have h3 := mul_le_mul (hq γ) hx.2 hx.1 hq0.le
    linarith
  have hr2 (γ : P) {x : ℝ} (hx : x ∈ Icc 0 x₀) : r γ x ^ 2 = 1 - 4 * u γ * x := Real.sq_sqrt (by linarith [h1 γ hx])
  have hr0 (γ : P) (x : ℝ) : 0 ≤ r γ x := Real.sqrt_nonneg _
  have hr1 (γ : P) {x : ℝ} (hx : x ∈ Icc 0 x₀) : r γ x ≤ 1 := by
    refine Real.sqrt_le_one.2 ?_ |> fun h => h
    have := mul_nonneg (hu γ) hx.1; linarith
  set φ : P → ℝ → ℝ := fun γ x => (1 - r γ x) / 2 with hφ
  have hφ1 (γ : P) {x : ℝ} (hx : x ∈ Icc 0 x₀) : φ γ x * (1 - φ γ x) = u γ * x := by
    have := hr2 γ hx; simp only [hφ]; nlinarith
  have hx₀m : x₀ ∈ Icc 0 x₀ := ⟨hx₀0.le, le_rfl⟩
  by_cases h2 : 1 ≤ ∑ γ, φ γ x₀
  · have h3 : ∑ γ, φ γ 0 = 0 := sum_eq_zero fun γ _ => by simp [hφ, hr]
    obtain ⟨x, hx, h4⟩ := intermediate_value_Icc (f := fun x => ∑ γ, φ γ x) hx₀0.le (by fun_prop) (show (1 : ℝ) ∈ Set.Icc _ _ from ⟨by simp only [h3]; exact zero_le_one, h2⟩)
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h5 => by
      simp only [← h5, h3] at h4; exact zero_ne_one h4
    exact ⟨x, hx0, fun γ => φ γ x, fun γ => hφ1 γ hx, fun γ => by have := hr1 γ hx; simp only [hφ]; linarith,
      fun γ => by have := hr0 γ x; simp only [hφ]; linarith, h4⟩
  · push Not at h2
    set ψ : P → ℝ → ℝ := fun γ x => 2 * u γ / (1 + r γ x) with hψ
    have hψc (γ : P) : Continuous (ψ γ) := continuous_const.div (continuous_const.add (hrc γ)) fun x => by have := hr0 γ x; positivity
    have hψφ (γ : P) {x : ℝ} (hx : x ∈ Icc 0 x₀) : x * ψ γ x = φ γ x := by
      have h3 := hr2 γ hx
      have h4 := hr0 γ x
      simp only [hψ, hφ]
      rw [← mul_div_assoc, div_eq_div_iff (by positivity) two_ne_zero]
      linear_combination h3
    set F : ℝ → ℝ := fun x => ψ q x - ∑ γ with γ ≠ q, ψ γ x with hF
    have hFc : Continuous F := (hψc q).sub (continuous_finsetSum _ fun γ _ => hψc γ)
    have h3 (f : P → ℝ) : ∑ γ, f γ = f q + ∑ γ with γ ≠ q, f γ := by
      rw [← add_sum_erase _ _ (mem_univ q)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
    have h4 : F 0 < 0 := by
      have h5 (γ : P) : ψ γ 0 = u γ := by simp only [hψ, hr]; simp; ring
      simp only [hF, h5]; rw [h3] at h; linarith
    have h5 : φ q x₀ = 1 / 2 := by
      have : 4 * u q * x₀ = 1 := by rw [hx₀]; field_simp
      simp only [hφ, hr, this]; simp
    have h6 : 0 ≤ F x₀ := by
      have h7 : x₀ * F x₀ = φ q x₀ - ∑ γ with γ ≠ q, φ γ x₀ := by
        simp only [hF, mul_sub, mul_sum, hψφ _ hx₀m]
      rw [h3, h5] at h2
      by_contra h8
      push Not at h8
      have := mul_neg_of_pos_of_neg hx₀0 h8
      rw [h7, h5] at this; linarith
    obtain ⟨x, hx, h7⟩ := intermediate_value_Icc hx₀0.le hFc.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨h4.le, h6⟩)
    have hx0 : 0 < x := lt_of_le_of_ne hx.1 fun h5 => by rw [← h5] at h7; exact h4.ne h7
    have h8 : φ q x = ∑ γ with γ ≠ q, φ γ x := by
      have h9 : x * F x = φ q x - ∑ γ with γ ≠ q, φ γ x := by simp only [hF, mul_sub, mul_sum, hψφ _ hx]
      rw [h7, mul_zero] at h9; linarith
    have h9 : 0 < φ q x := by
      rw [← hψφ q hx]; exact mul_pos hx0 (div_pos (by positivity) (by have := hr0 q x; positivity))
    refine ⟨x, hx0, fun γ => if γ = q then 1 - φ q x else φ γ x, fun γ => ?_, fun γ => ?_, fun γ => ?_, ?_⟩
    · by_cases hγ : γ = q
      · subst hγ; simp only [ite_true]; rw [← hφ1 γ hx]; ring
      · simp only [hγ, ite_false]; exact hφ1 γ hx
    · by_cases hγ : γ = q
      · subst hγ; simp only [ite_true]; have := hr0 γ x; simp only [hφ]; linarith
      · simp only [hγ, ite_false]; have := hr1 γ hx; simp only [hφ]; linarith
    · by_cases hγ : γ = q
      · subst hγ; simp only [ite_true]; linarith
      · simp only [hγ, ite_false]; have := hr0 γ x; simp only [hφ]; linarith
    · rw [h3, ite_eq_left rfl, sum_congr rfl fun γ hγ => ite_eq_right (mem_filter.1 hγ).2, ← h8]; ring

/-- The Laplace operator of the weights `b`. -/
noncomputable def lap (b f : P → ℝ) (γ : P) : ℝ := ∑ p, ∑ δ, if p ≠ γ ∧ δ ≠ p then b p / (1 - b p) * b δ * (f γ - f δ) else 0

theorem sum_lap (b f : P → ℝ) : ∑ γ, b γ * lap b f γ = 0 := by
  have h1 : ∑ γ, b γ * lap b f γ = ∑ p, ∑ γ, ∑ δ, if p ≠ γ ∧ δ ≠ p then b p / (1 - b p) * (b γ * b δ) * (f γ - f δ) else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun γ _ => ?_
    rw [lap, mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun δ _ => by split <;> ring
  have h2 : ∑ γ, b γ * lap b f γ = -∑ γ, b γ * lap b f γ := by
    conv_lhs => rw [h1]
    rw [h1, ← sum_neg_distrib]
    refine sum_congr rfl fun p _ => ?_
    conv_lhs => rw [sum_comm]
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun γ _ => ?_
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun δ _ => ?_
    by_cases h3 : p = γ <;> by_cases h4 : p = δ <;> simp [h3, h4, Ne.symm]
    ring
  linarith

theorem sum_ne (b : P → ℝ) (hb : ∑ γ, b γ = 1) (p : P) : ∑ δ with δ ≠ p, b δ = 1 - b p := by
  rw [← hb, ← add_sum_erase _ _ (mem_univ p), add_sub_cancel_left]; exact sum_congr (by ext; simp) fun _ _ => rfl

/-- The Laplace operator without differences. -/
theorem lap_eq {b : P → ℝ} (hb1 : ∀ γ, b γ < 1) (hb : ∑ γ, b γ = 1) (f : P → ℝ) (γ : P) :
    lap b f γ = (1 - b γ) * f γ - ∑ p with p ≠ γ, b p / (1 - b p) * ∑ δ with δ ≠ p, b δ * f δ := by
  have h1 : lap b f γ = ∑ p with p ≠ γ, (b p * f γ - b p / (1 - b p) * ∑ δ with δ ≠ p, b δ * f δ) := by
    rw [lap, sum_filter]
    refine sum_congr rfl fun p _ => ?_
    by_cases hp : p = γ
    · simp [hp]
    · have h2 : 1 - b p ≠ 0 := by have := hb1 p; linarith
      simp only [hp, ne_eq, not_false_eq_true, true_and, ite_true]
      rw [← sum_filter]
      have h3 : b p * f γ = b p / (1 - b p) * ((∑ δ with δ ≠ p, b δ) * f γ) := by rw [sum_ne b hb p]; field_simp
      rw [h3, ← mul_sub, sum_mul, ← sum_sub_distrib, mul_sum]
      exact sum_congr rfl fun δ _ => by ring
  rw [h1, sum_sub_distrib, ← sum_mul, sum_ne b hb γ]

/-- The Poisson equation. -/
theorem exists_poisson {b : P → ℝ} (hb0 : ∀ γ, 0 ≤ b γ) (hb1 : ∀ γ, b γ < 1) (hb : ∑ γ, b γ = 1)
    (h3 : ∀ γ δ, ∃ p, p ≠ γ ∧ p ≠ δ ∧ 0 < b p) {g : P → ℝ} (hg : ∑ γ, b γ * g γ = 0) :
    ∃ y : P → ℝ, ∀ γ, y γ - ∑ p with p ≠ γ, b p / (1 - b p) * ∑ δ with δ ≠ p, b δ / (1 - b δ) * y δ = g γ := by
  have hb1' (γ : P) : 0 < 1 - b γ := by linarith [hb1 γ]
  let T : (P → ℝ) →ₗ[ℝ] (P → ℝ) :=
    { toFun := fun f γ => lap b f γ + ∑ δ, b δ * f δ
      map_add' := fun f f' => by
        funext γ
        simp only [lap, Pi.add_apply, mul_add, sum_add_distrib]
        have : ∀ p δ, (if p ≠ γ ∧ δ ≠ p then b p / (1 - b p) * b δ * (f γ + f' γ - (f δ + f' δ)) else 0) =
            (if p ≠ γ ∧ δ ≠ p then b p / (1 - b p) * b δ * (f γ - f δ) else 0) + if p ≠ γ ∧ δ ≠ p then b p / (1 - b p) * b δ * (f' γ - f' δ) else 0 :=
          fun p δ => by split <;> ring
        simp only [this, sum_add_distrib]; ring
      map_smul' := fun a f => by
        funext γ
        simp only [lap, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_add, mul_sum]
        congr 1
        · exact sum_congr rfl fun p _ => sum_congr rfl fun δ _ => by split <;> ring
        · exact sum_congr rfl fun δ _ => by ring }
  have hT (f : P → ℝ) (γ : P) : T f γ = lap b f γ + ∑ δ, b δ * f δ := rfl
  have hTs (f : P → ℝ) : ∑ γ, b γ * T f γ = ∑ δ, b δ * f δ := by
    simp only [hT, mul_add, sum_add_distrib, sum_lap, ← sum_mul, hb]; ring
  have hinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro f hf
    have h4 : ∑ δ, b δ * f δ = 0 := by rw [← hTs, hf]; simp
    have h5 (γ : P) : lap b f γ = 0 := by have := congrFun hf γ; rw [hT, h4, add_zero] at this; exact this
    obtain ⟨p₀, -, -, hp₀⟩ := h3 (Classical.choice (by
      by_contra h6; rw [not_nonempty_iff] at h6; simp at hb)) (Classical.choice (by
      by_contra h6; rw [not_nonempty_iff] at h6; simp at hb))
    obtain ⟨m, hm, hmax⟩ := exists_max_image (univ.filter fun γ => 0 < b γ) f ⟨p₀, by simpa using hp₀⟩
    have hm0 : 0 < b m := (mem_filter.1 hm).2
    have h6 (δ : P) (hδ : 0 < b δ) : f δ = f m := by
      obtain ⟨p, hp1, hp2, hp3⟩ := h3 m δ
      have h7 (p δ : P) : 0 ≤ if p ≠ m ∧ δ ≠ p then b p / (1 - b p) * b δ * (f m - f δ) else 0 := by
        split
        · rcases (hb0 δ).lt_or_eq with h8 | h8
          · have := hmax δ (by simpa using h8)
            exact mul_nonneg (mul_nonneg (div_nonneg (hb0 p) (hb1' p).le) (hb0 δ)) (by linarith)
          · rw [← h8]; simp
        · exact le_rfl
      have h8 := (sum_eq_zero_iff_of_nonneg fun p _ => sum_nonneg fun δ _ => h7 p δ).1 (h5 m) p (mem_univ p)
      have h9 := (sum_eq_zero_iff_of_nonneg fun δ _ => h7 p δ).1 h8 δ (mem_univ δ)
      rw [ite_eq_left ⟨hp1, hp2.symm⟩] at h9
      have h10 : b p / (1 - b p) * b δ ≠ 0 := (mul_pos (div_pos hp3 (hb1' p)) hδ).ne'
      linarith [(mul_eq_zero.1 h9).resolve_left h10]
    have h7 (δ : P) : b δ * f δ = b δ * f m := by
      rcases (hb0 δ).lt_or_eq with h8 | h8
      · rw [h6 δ h8]
      · rw [← h8]; ring
    have h8 : f m = 0 := by
      rw [sum_congr rfl fun δ _ => h7 δ, ← sum_mul, hb, one_mul] at h4; exact h4
    funext γ
    have h9 := lap_eq hb1 hb f γ
    simp only [h5, h7, h8, mul_zero, sum_const_zero, sub_zero] at h9
    exact (mul_eq_zero.1 h9.symm).resolve_left (hb1' γ).ne'
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.1 hinj) g
  have h4 : ∑ δ, b δ * f δ = 0 := by rw [← hTs, hf, hg]
  refine ⟨fun γ => (1 - b γ) * f γ, fun γ => ?_⟩
  have h5 := congrFun hf γ
  rw [hT, h4, add_zero, lap_eq hb1 hb] at h5
  rw [← h5]
  congr 1
  refine sum_congr rfl fun p _ => ?_
  congr 1
  refine sum_congr rfl fun δ _ => ?_
  have := (hb1' δ).ne'
  field_simp

end JacobiGaps
