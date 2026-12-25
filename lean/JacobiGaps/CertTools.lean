import JacobiGaps.ApexForm
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Finite quadratic forms for the certificate
-/

open Finset Filter Topology

namespace JacobiGaps

variable {P R : Type*} [Fintype P] [DecidableEq P] [DecidableEq R]

/-- The quadratic form of a matrix. -/
def qf (K : P → P → ℝ) (ξ : P → ℝ) : ℝ := ∑ γ, ∑ δ, K γ δ * (ξ γ * ξ δ)

/-- It suffices to consider vectors that live on one tree. -/
theorem ACert.mk' {d : ℝ} {K : P → P → ℝ} {ρ : P → R} {B s : P → ℝ} (le : ∀ γ, s γ ≤ B γ) (c1 : ∀ γ, B γ + ∑ γ' with γ' ≠ γ, s γ' < d)
    (c2 : ∀ p, ∀ ξ : P → ℝ, (∀ γ, ρ γ ≠ ρ p → ξ γ = 0) → qf K ξ ≤ s p * ξ p ^ 2 + ∑ γ, if γ ≠ p then B γ * ξ γ ^ 2 else 0) :
    ACert d K ρ B s := by
  refine ⟨le, c1, fun p ξ => ?_⟩
  have h := c2 p (fun γ => if ρ γ = ρ p then ξ γ else 0) fun γ hγ => by simp [hγ]
  unfold qf at h
  convert h using 1
  · refine sum_congr rfl fun γ _ => sum_congr rfl fun δ _ => ?_
    by_cases h1 : ρ γ = ρ p <;> by_cases h2 : ρ δ = ρ p <;> simp [h1, h2]
  · simp only [ite_true]
    congr 1
    refine sum_congr rfl fun γ _ => ?_
    by_cases h1 : ρ γ = ρ p <;> by_cases h2 : γ = p <;> simp [h1, h2]

omit [DecidableEq P] in
theorem abs_qsum_le (K : P → P → ℝ) (y : P → P → ℝ) {Y : ℝ} (hY : ∀ γ δ, |y γ δ| ≤ Y) : |∑ γ, ∑ δ, K γ δ * y γ δ| ≤ (∑ γ, ∑ δ, |K γ δ|) * Y := by
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun γ _ => ?_)
  rw [sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun δ _ => ?_)
  rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hY γ δ) (abs_nonneg _)

omit [DecidableEq P] in
theorem abs_qf_le (K : P → P → ℝ) (ξ : P → ℝ) : |qf K ξ| ≤ (∑ γ, ∑ δ, |K γ δ|) * ∑ γ, ξ γ ^ 2 := by
  refine abs_qsum_le K (fun γ δ => ξ γ * ξ δ) fun γ δ => ?_
  have h1 (γ : P) : ξ γ ^ 2 ≤ ∑ γ, ξ γ ^ 2 := single_le_sum (f := fun γ => ξ γ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ γ)
  rw [abs_mul]
  nlinarith [sq_nonneg (|ξ γ| - |ξ δ|), sq_abs (ξ γ), sq_abs (ξ δ), h1 γ, h1 δ]

omit [DecidableEq P] in
theorem sum_abs_le_of_close {K K' : P → P → ℝ} {ω : ℝ} (h : ∀ γ δ, |K' γ δ - K γ δ| ≤ ω) :
    ∑ γ, ∑ δ, |K' γ δ| ≤ (∑ γ, ∑ δ, |K γ δ|) + Fintype.card P ^ 2 * ω := by
  have h1 : ∑ γ, ∑ δ, |K' γ δ| ≤ ∑ γ : P, ∑ δ : P, (|K γ δ| + ω) := sum_le_sum fun γ _ => sum_le_sum fun δ _ => by
    have := abs_sub_abs_le_abs_sub (K' γ δ) (K γ δ)
    linarith [h γ δ]
  refine h1.trans (le_of_eq ?_)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
  ring

omit [DecidableEq P] in
theorem qf_sub (K K' : P → P → ℝ) (ξ : P → ℝ) : qf (fun γ δ => K γ δ - K' γ δ) ξ = qf K ξ - qf K' ξ := by
  unfold qf
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun γ _ => ?_
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun δ _ => by ring

omit [DecidableEq P] in
theorem qf_rank_one (c : P → ℝ) (a : ℝ) (ξ : P → ℝ) : qf (fun γ δ => c γ * c δ * a) ξ = (∑ γ, c γ * ξ γ) ^ 2 * a := by
  unfold qf
  rw [sq, sum_mul_sum, sum_mul]
  refine sum_congr rfl fun γ _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun δ _ => by ring

/-- A form that is positive at `ζ` becomes positive everywhere after adding a large multiple of the distance to the line of `ζ`. -/
theorem penalty (N : P → P → ℝ) (p : P) (ζ : P → ℝ) (hζ : ζ p = 1) (hN : 0 < qf N ζ) :
    ∃ Λ : ℝ, 0 < Λ ∧ ∃ ω : ℝ, 0 < ω ∧ ∀ Λ' ≥ Λ, ∀ N' : P → P → ℝ, (∀ γ δ, |N' γ δ - N γ δ| ≤ ω) → ∀ ξ : P → ℝ,
      0 ≤ Λ' * (∑ γ, if γ ≠ p then (ξ γ - ζ γ * ξ p) ^ 2 else 0) + qf N' ξ := by
  set n : ℝ := Fintype.card P ^ 2 with hn
  set M : ℝ := (∑ γ, ∑ δ, |N γ δ|) + n with hM
  set Z : ℝ := ∑ γ, |ζ γ| with hZ
  have hn0 : 0 ≤ n := by positivity
  have hM0 : 0 ≤ M := add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) hn0
  have hZγ (γ : P) : |ζ γ| ≤ Z := single_le_sum (f := fun γ => |ζ γ|) (fun _ _ => abs_nonneg _) (mem_univ γ)
  have hZ0 : 0 ≤ Z := sum_nonneg fun _ _ => abs_nonneg _
  set ν := qf N ζ with hν
  refine ⟨M + (2 * M * Z) ^ 2 / ν + 1, by positivity, min 1 (ν / (2 * (n * Z ^ 2 + 1))), lt_min one_pos (by positivity), fun Λ' hΛ N' hN' ξ => ?_⟩
  set a := ξ p with ha
  set χ : P → ℝ := fun γ => ξ γ - ζ γ * a with hχ
  have hχp : χ p = 0 := by simp [hχ, hζ, ha]
  have h1 : (∑ γ, if γ ≠ p then (ξ γ - ζ γ * ξ p) ^ 2 else 0) = ∑ γ, χ γ ^ 2 := by
    refine sum_congr rfl fun γ _ => ?_
    by_cases h : γ = p
    · subst h; simp [hχp]
    · simp [h, hχ, ha]
  rw [h1]
  set X2 := ∑ γ, χ γ ^ 2 with hX2
  have hX20 : 0 ≤ X2 := sum_nonneg fun _ _ => sq_nonneg _
  set X := Real.sqrt X2 with hX
  have hXX : X ^ 2 = X2 := Real.sq_sqrt hX20
  have hX0 : 0 ≤ X := Real.sqrt_nonneg _
  have hχX (γ : P) : |χ γ| ≤ X := by
    rw [hX, ← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (single_le_sum (f := fun γ => χ γ ^ 2) (fun _ _ => sq_nonneg _) (mem_univ γ))
  have h2 : ∑ γ, ∑ δ, |N' γ δ| ≤ M := by
    refine (sum_abs_le_of_close hN').trans ?_
    have := mul_le_mul_of_nonneg_left (min_le_left 1 (ν / (2 * (n * Z ^ 2 + 1)))) hn0
    linarith
  have h3 : qf N' ξ = a ^ 2 * qf N' ζ + a * (∑ γ, ∑ δ, N' γ δ * (ζ γ * χ δ + χ γ * ζ δ)) + qf N' χ := by
    unfold qf
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun γ _ => ?_
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun δ _ => by simp only [hχ]; ring
  have h4 : |∑ γ, ∑ δ, N' γ δ * (ζ γ * χ δ + χ γ * ζ δ)| ≤ M * (2 * Z * X) := by
    refine (abs_qsum_le N' _ (Y := 2 * Z * X) fun γ δ => ?_).trans (mul_le_mul_of_nonneg_right h2 (by positivity))
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
    have h5 := mul_le_mul (hZγ γ) (hχX δ) (abs_nonneg _) hZ0
    have h6 := mul_le_mul (hχX γ) (hZγ δ) (abs_nonneg _) hX0
    linarith
  have h5 : -(M * X2) ≤ qf N' χ := by
    have := abs_qf_le N' χ
    have h6 := mul_le_mul_of_nonneg_right h2 hX20
    linarith [neg_abs_le (qf N' χ)]
  have h6 : ν / 2 ≤ qf N' ζ := by
    have h7 : |qf N' ζ - ν| ≤ n * (ν / (2 * (n * Z ^ 2 + 1))) * Z ^ 2 := by
      rw [hν, ← qf_sub]
      refine (abs_qsum_le _ (fun γ δ => ζ γ * ζ δ) (Y := Z ^ 2) fun γ δ => ?_).trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
      · rw [abs_mul, sq]; exact mul_le_mul (hZγ γ) (hZγ δ) (abs_nonneg _) hZ0
      · have h8 : ∑ γ, ∑ δ, |N' γ δ - N γ δ| ≤ ∑ γ : P, ∑ δ : P, (ν / (2 * (n * Z ^ 2 + 1))) :=
          sum_le_sum fun γ _ => sum_le_sum fun δ _ => (hN' γ δ).trans (min_le_right _ _)
        refine h8.trans (le_of_eq ?_)
        simp only [sum_const, card_univ, nsmul_eq_mul, hn]; ring
    have h8 : n * (ν / (2 * (n * Z ^ 2 + 1))) * Z ^ 2 = ν / 2 * (n * Z ^ 2 / (n * Z ^ 2 + 1)) := by field_simp
    have h9 : n * Z ^ 2 / (n * Z ^ 2 + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h10 : ν / 2 * (n * Z ^ 2 / (n * Z ^ 2 + 1)) ≤ ν / 2 := by nlinarith
    linarith [neg_abs_le (qf N' ζ - ν)]
  have h7 : -(|a| * (M * (2 * Z * X))) ≤ a * (∑ γ, ∑ δ, N' γ δ * (ζ γ * χ δ + χ γ * ζ δ)) := by
    have h8 := neg_abs_le (a * (∑ γ, ∑ δ, N' γ δ * (ζ γ * χ δ + χ γ * ζ δ)))
    rw [abs_mul] at h8
    have := mul_le_mul_of_nonneg_left h4 (abs_nonneg a)
    linarith
  have h8 : 0 ≤ ν / 2 * a ^ 2 - |a| * (M * (2 * Z * X)) + (2 * M * Z) ^ 2 / ν * X ^ 2 := by
    have h9 : ν / 2 * a ^ 2 - |a| * (M * (2 * Z * X)) + (2 * M * Z) ^ 2 / ν * X ^ 2 =
        ν / 2 * ((|a| - 2 * M * Z * X / ν) ^ 2 + (2 * M * Z * X / ν) ^ 2) := by
      rw [← sq_abs a]; field_simp; ring
    rw [h9]; positivity
  have h9 : ν / 2 * a ^ 2 ≤ a ^ 2 * qf N' ζ := by nlinarith [sq_nonneg a]
  have h10 : (M + (2 * M * Z) ^ 2 / ν + 1) * X2 ≤ Λ' * X2 := mul_le_mul_of_nonneg_right hΛ hX20
  rw [h3]
  rw [hXX] at h8
  nlinarith

end JacobiGaps
