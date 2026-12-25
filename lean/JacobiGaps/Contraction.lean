import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# The fixed point equation `m = 1 / (P - B m)` in the upper half plane

`B` is a matrix with nonnegative entries and `P` has negative imaginary part. The equation has exactly one solution with positive
imaginary parts. The proof uses the function `|a - b|² / (Im a Im b)` and the Cauchy–Schwarz inequality.
-/

open Complex Filter Topology

namespace JacobiGaps

variable {Γ : Type*} [Fintype Γ]

/-- The linear map with matrix `B`. -/
noncomputable def linB (B : Γ → Γ → ℝ) (m : Γ → ℂ) (γ : Γ) : ℂ := ∑ γ', (B γ γ' : ℂ) * m γ'

theorem linB_im (B : Γ → Γ → ℝ) (m : Γ → ℂ) (γ : Γ) : (linB B m γ).im = ∑ γ', B γ γ' * (m γ').im := by
  simp [linB, Complex.im_sum]

theorem linB_sub (B : Γ → Γ → ℝ) (m m' : Γ → ℂ) (γ : Γ) : linB B m γ - linB B m' γ = linB B (m - m') γ := by
  simp [linB, mul_sub]

theorem normSq_linB_sub_le {B : Γ → Γ → ℝ} (hB : ∀ γ γ', 0 ≤ B γ γ') {m m' : Γ → ℂ} (hm : ∀ γ, 0 ≤ (m γ).im)
    (hm' : ∀ γ, 0 ≤ (m' γ).im) {U : ℝ} (hU : 0 ≤ U)
    (h : ∀ γ, normSq (m γ - m' γ) ≤ U * ((m γ).im * (m' γ).im)) (γ : Γ) :
    normSq (linB B m γ - linB B m' γ) ≤ U * ((linB B m γ).im * (linB B m' γ).im) := by
  have h1 : ‖linB B m γ - linB B m' γ‖ ≤ √U * ∑ γ', √(B γ γ' * (m γ').im) * √(B γ γ' * (m' γ').im) := by
    rw [linB_sub, Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ' _ => ?_)
    have h2 : ‖m γ' - m' γ'‖ ≤ √U * (√(m γ').im * √(m' γ').im) := by
      rw [← Real.sqrt_mul (hm γ'), ← Real.sqrt_mul hU]
      refine Real.le_sqrt_of_sq_le ?_
      rw [Complex.sq_norm]; exact h γ'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB γ γ'), Pi.sub_apply, Real.sqrt_mul (hB γ γ'),
      Real.sqrt_mul (hB γ γ')]
    calc B γ γ' * ‖m γ' - m' γ'‖ ≤ B γ γ' * (√U * (√(m γ').im * √(m' γ').im)) :=
          mul_le_mul_of_nonneg_left h2 (hB γ γ')
      _ = √U * (√(B γ γ') * √(m γ').im * (√(B γ γ') * √(m' γ').im)) := by
          have := Real.mul_self_sqrt (hB γ γ')
          linear_combination (-(√U * √(m γ').im * √(m' γ').im)) * this
  have h3 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun γ' => √(B γ γ' * (m γ').im))
    (fun γ' => √(B γ γ' * (m' γ').im))
  have h4 (n : Γ → ℂ) (hn : ∀ γ, 0 ≤ (n γ).im) : ∑ γ', √(B γ γ' * (n γ').im) ^ 2 = (linB B n γ).im := by
    rw [linB_im]
    exact Finset.sum_congr rfl fun γ' _ => Real.sq_sqrt (mul_nonneg (hB γ γ') (hn γ'))
  rw [h4 m hm, h4 m' hm'] at h3
  rw [← Complex.sq_norm]
  calc ‖linB B m γ - linB B m' γ‖ ^ 2
      ≤ (√U * ∑ γ', √(B γ γ' * (m γ').im) * √(B γ γ' * (m' γ').im)) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
    _ = U * (∑ γ', √(B γ γ' * (m γ').im) * √(B γ γ' * (m' γ').im)) ^ 2 := by rw [mul_pow, Real.sq_sqrt hU]
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 hU

/-- `m` solves the equation `m = 1 / (P - B m)`. -/
def IsSol (P : Γ → ℂ) (B : Γ → Γ → ℝ) (m : Γ → ℂ) : Prop := ∀ γ, m γ * (P γ - linB B m γ) = 1

theorem im_of_mul_eq_one {a b : ℂ} (h : a * b = 1) : a.im = normSq a * -b.im := by
  have h1 : a ≠ 0 := left_ne_zero_of_mul_eq_one h
  have h2 : b = a⁻¹ := eq_inv_of_mul_eq_one_right h
  have h3 : normSq a ≠ 0 := fun h => h1 (normSq_eq_zero.1 h)
  rw [h2, Complex.inv_im]
  field_simp

theorem IsSol.im_eq {P : Γ → ℂ} {B : Γ → Γ → ℝ} {m : Γ → ℂ} (h : IsSol P B m) (γ : Γ) :
    (m γ).im = normSq (m γ) * (-(P γ).im + ∑ γ', B γ γ' * (m γ').im) := by
  rw [im_of_mul_eq_one (h γ), Complex.sub_im, linB_im]; ring

/-- One step of the contraction argument. -/
theorem step_le {B : Γ → Γ → ℝ} (hB : ∀ γ γ', 0 ≤ B γ γ') {P : Γ → ℂ} {m m' n n' : Γ → ℂ} (hm : ∀ γ, 0 ≤ (m γ).im)
    (hm' : ∀ γ, 0 ≤ (m' γ).im) {U κ : ℝ} (hU : 0 ≤ U) (γ : Γ)
    (h : ∀ γ, normSq (m γ - m' γ) ≤ U * ((m γ).im * (m' γ).im))
    (hn : n γ * (P γ - linB B m γ) = 1) (hn' : n' γ * (P γ - linB B m' γ) = 1)
    (h1 : (linB B m γ).im ≤ κ * (-(P γ).im + (linB B m γ).im))
    (h1' : (linB B m' γ).im ≤ κ * (-(P γ).im + (linB B m' γ).im)) :
    normSq (n γ - n' γ) ≤ κ ^ 2 * U * ((n γ).im * (n' γ).im) := by
  have h2 : n γ - n' γ = n γ * n' γ * (linB B m γ - linB B m' γ) := by
    linear_combination n' γ * hn - n γ * hn'
  have h3 : (n γ).im = normSq (n γ) * (-(P γ).im + (linB B m γ).im) := by
    rw [im_of_mul_eq_one hn, Complex.sub_im]; ring
  have h3' : (n' γ).im = normSq (n' γ) * (-(P γ).im + (linB B m' γ).im) := by
    rw [im_of_mul_eq_one hn', Complex.sub_im]; ring
  have h0 : 0 ≤ (linB B m γ).im := by
    rw [linB_im]; exact Finset.sum_nonneg fun γ' _ => mul_nonneg (hB γ γ') (hm γ')
  have h0' : 0 ≤ (linB B m' γ).im := by
    rw [linB_im]; exact Finset.sum_nonneg fun γ' _ => mul_nonneg (hB γ γ') (hm' γ')
  have h4 := normSq_linB_sub_le hB hm hm' hU h γ
  have h5 := mul_le_mul h1 h1' h0' (h0.trans h1)
  rw [h2, normSq_mul, normSq_mul, h3, h3']
  have hN := mul_nonneg (normSq_nonneg (n γ)) (normSq_nonneg (n' γ))
  calc normSq (n γ) * normSq (n' γ) * normSq (linB B m γ - linB B m' γ)
      ≤ normSq (n γ) * normSq (n' γ) * (U * (κ * (-(P γ).im + (linB B m γ).im) * (κ * (-(P γ).im + (linB B m' γ).im)))) :=
        mul_le_mul_of_nonneg_left (h4.trans (mul_le_mul_of_nonneg_left h5 hU)) hN
    _ = _ := by ring

theorem exists_kappa {B : Γ → Γ → ℝ} {P : Γ → ℂ} (hP : ∀ γ, (P γ).im < 0) (s : ℝ) (hs : 0 ≤ s) :
    ∃ κ : ℝ, 0 ≤ κ ∧ κ < 1 ∧ ∀ γ (m : Γ → ℂ), (linB B m γ).im ≤ s → (linB B m γ).im ≤ κ * (-(P γ).im + (linB B m γ).im) := by
  obtain ⟨y, hy, hyP⟩ : ∃ y : ℝ, 0 < y ∧ ∀ γ, y ≤ -(P γ).im := by
    rcases isEmpty_or_nonempty Γ with h | h
    · exact ⟨1, one_pos, fun γ => h.elim γ⟩
    · obtain ⟨γ₀, h0⟩ := Finite.exists_min fun γ => -(P γ).im
      exact ⟨_, neg_pos.2 (hP γ₀), h0⟩
  refine ⟨s / (y + s), by positivity, (div_lt_one (by positivity)).2 (by linarith), fun γ m h => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  nlinarith [hyP γ, mul_le_mul_of_nonneg_left (hyP γ) hs]

/-- The solution in the upper half plane is unique. -/
theorem IsSol.unique {B : Γ → Γ → ℝ} (hB : ∀ γ γ', 0 ≤ B γ γ') {P : Γ → ℂ} (hP : ∀ γ, (P γ).im < 0) {m m' : Γ → ℂ}
    (h : IsSol P B m) (h' : IsSol P B m') (hm : ∀ γ, 0 < (m γ).im) (hm' : ∀ γ, 0 < (m' γ).im) : m = m' := by
  rcases isEmpty_or_nonempty Γ with hΓ | hΓ
  · exact Subsingleton.elim _ _
  obtain ⟨γ₀, h0⟩ := Finite.exists_max fun γ => normSq (m γ - m' γ) / ((m γ).im * (m' γ).im)
  set U := normSq (m γ₀ - m' γ₀) / ((m γ₀).im * (m' γ₀).im) with hUdef
  have hpos (γ) : 0 < (m γ).im * (m' γ).im := mul_pos (hm γ) (hm' γ)
  have hU : 0 ≤ U := div_nonneg (normSq_nonneg _) (hpos _).le
  have hle (γ) : normSq (m γ - m' γ) ≤ U * ((m γ).im * (m' γ).im) := (div_le_iff₀ (hpos γ)).1 (h0 γ)
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_kappa (B := B) hP
    (∑ γ, (|(linB B m γ).im| + |(linB B m' γ).im|)) (Finset.sum_nonneg fun _ _ => by positivity)
  have hs (γ) := Finset.single_le_sum (f := fun γ => |(linB B m γ).im| + |(linB B m' γ).im|)
    (fun _ _ => by positivity) (Finset.mem_univ γ)
  have h1 := step_le hB (fun γ => (hm γ).le) (fun γ => (hm' γ).le) hU γ₀ hle (h γ₀) (h' γ₀)
    (hκ γ₀ m ((le_abs_self _).trans ((le_add_of_nonneg_right (abs_nonneg _)).trans (hs γ₀))))
    (hκ γ₀ m' ((le_abs_self _).trans ((le_add_of_nonneg_left (abs_nonneg _)).trans (hs γ₀))))
  have h2 : U ≤ κ ^ 2 * U := by rw [hUdef, div_le_iff₀ (hpos _)]; exact h1
  have h3 : U = 0 := by
    have : κ ^ 2 < 1 := by nlinarith
    nlinarith
  funext γ
  have h4 := hle γ
  rw [h3, zero_mul] at h4
  exact sub_eq_zero.1 (normSq_eq_zero.1 (le_antisymm h4 (normSq_nonneg _)))

/-- The linearised equation has only the zero solution. -/
theorem IsSol.linearised {B : Γ → Γ → ℝ} (hB : ∀ γ γ', 0 ≤ B γ γ') {P : Γ → ℂ} (hP : ∀ γ, (P γ).im < 0) {m : Γ → ℂ}
    (h : IsSol P B m) (hm : ∀ γ, 0 < (m γ).im) {d : Γ → ℂ} (hd : ∀ γ, d γ = m γ ^ 2 * linB B d γ) : d = 0 := by
  rcases isEmpty_or_nonempty Γ with hΓ | hΓ
  · exact Subsingleton.elim _ _
  obtain ⟨γ₀, h0⟩ := Finite.exists_max fun γ => ‖d γ‖ / (m γ).im
  set U := ‖d γ₀‖ / (m γ₀).im with hUdef
  have hU : 0 ≤ U := div_nonneg (norm_nonneg _) (hm _).le
  have hle (γ) : ‖d γ‖ ≤ U * (m γ).im := (div_le_iff₀ (hm γ)).1 (h0 γ)
  have h1 : ‖linB B d γ₀‖ ≤ U * ∑ γ', B γ₀ γ' * (m γ').im := by
    rw [Finset.mul_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun γ' _ => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hB _ _)]
    nlinarith [mul_le_mul_of_nonneg_left (hle γ') (hB γ₀ γ')]
  have h2 : ‖d γ₀‖ = normSq (m γ₀) * ‖linB B d γ₀‖ := by
    conv_lhs => rw [hd γ₀]
    rw [norm_mul, norm_pow, Complex.sq_norm]
  have h3 := h.im_eq γ₀
  have h4 : 0 < normSq (m γ₀) := normSq_pos.2 fun h => by have := hm γ₀; rw [h] at this; exact lt_irrefl _ this
  have h5 : ‖d γ₀‖ = U * (m γ₀).im := by rw [hUdef, div_mul_cancel₀ _ (hm γ₀).ne']
  have h6 : U = 0 := by
    have h7 : U * (m γ₀).im ≤ normSq (m γ₀) * (U * ∑ γ', B γ₀ γ' * (m γ').im) := by
      rw [← h5, h2]; exact mul_le_mul_of_nonneg_left h1 h4.le
    have h8 : U * (normSq (m γ₀) * -(P γ₀).im) ≤ 0 := by
      have : U * (m γ₀).im = U * (normSq (m γ₀) * -(P γ₀).im) + normSq (m γ₀) * (U * ∑ γ', B γ₀ γ' * (m γ').im) := by
        rw [h3]; ring
      linarith
    have h9 : 0 < normSq (m γ₀) * -(P γ₀).im := mul_pos h4 (neg_pos.2 (hP γ₀))
    nlinarith
  funext γ
  have h4 := hle γ
  rw [h6, zero_mul] at h4
  exact norm_le_zero_iff.1 h4

/-- There is a solution in the upper half plane. -/
theorem exists_isSol {B : Γ → Γ → ℝ} (hB : ∀ γ γ', 0 ≤ B γ γ') {P : Γ → ℂ} (hP : ∀ γ, (P γ).im < 0) :
    ∃ m, IsSol P B m ∧ ∀ γ, 0 < (m γ).im := by
  obtain ⟨y, hy, hyP⟩ : ∃ y : ℝ, 0 < y ∧ ∀ γ, y ≤ -(P γ).im := by
    rcases isEmpty_or_nonempty Γ with h | h
    · exact ⟨1, one_pos, fun γ => h.elim γ⟩
    · obtain ⟨γ₀, h0⟩ := Finite.exists_min fun γ => -(P γ).im
      exact ⟨_, neg_pos.2 (hP γ₀), h0⟩
  let F : (Γ → ℂ) → Γ → ℂ := fun m γ => (P γ - linB B m γ)⁻¹
  have him (m : Γ → ℂ) (hm : ∀ γ, 0 ≤ (m γ).im) (γ) : y ≤ -(P γ - linB B m γ).im := by
    have : 0 ≤ (linB B m γ).im := by
      rw [linB_im]; exact Finset.sum_nonneg fun γ' _ => mul_nonneg (hB γ γ') (hm γ')
    rw [Complex.sub_im]; linarith [hyP γ]
  have hne (m : Γ → ℂ) (hm : ∀ γ, 0 ≤ (m γ).im) (γ) : P γ - linB B m γ ≠ 0 := fun h => by
    have := him m hm γ; rw [h] at this; simp at this; linarith
  have hF1 (m : Γ → ℂ) (hm : ∀ γ, 0 ≤ (m γ).im) (γ) : F m γ * (P γ - linB B m γ) = 1 := inv_mul_cancel₀ (hne m hm γ)
  have hF2 (m : Γ → ℂ) (hm : ∀ γ, 0 ≤ (m γ).im) (γ) : 0 < (F m γ).im := by
    rw [im_of_mul_eq_one (hF1 m hm γ)]
    exact mul_pos (normSq_pos.2 (inv_ne_zero (hne m hm γ))) (hy.trans_le (him m hm γ))
  have hF3 (m : Γ → ℂ) (hm : ∀ γ, 0 ≤ (m γ).im) (γ) : ‖F m γ‖ ≤ 1 / y := by
    rw [norm_inv, ← one_div]
    refine one_div_le_one_div_of_le hy ((him m hm γ).trans ?_)
    rw [← Complex.neg_im, ← norm_neg]; exact (le_abs_self _).trans (Complex.abs_im_le_norm _)
  let s : ℕ → Γ → ℂ := fun k => F^[k] (F 0)
  have hs (k) : s (k + 1) = F (s k) := Function.iterate_succ_apply' F k _
  have hs0 (k) : ∀ γ, 0 < (s k γ).im := by
    induction k with
    | zero => exact hF2 0 fun _ => le_rfl
    | succ k ih => rw [hs]; exact hF2 _ fun γ => (ih γ).le
  have hs1 (k) : ∀ γ, ‖s k γ‖ ≤ 1 / y := by
    cases k with
    | zero => exact hF3 0 fun _ => le_rfl
    | succ k => rw [hs]; exact hF3 _ fun γ => (hs0 k γ).le
  obtain ⟨κ, hκ0, hκ1, hκ⟩ := exists_kappa (B := B) hP (∑ γ, ∑ γ', B γ γ' * (1 / y))
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hB _ _) (by positivity))
  have hκ' (k γ) : (linB B (s k) γ).im ≤ κ * (-(P γ).im + (linB B (s k) γ).im) := by
    refine hκ γ _ ?_
    rw [linB_im]
    refine (Finset.sum_le_sum fun γ' _ => mul_le_mul_of_nonneg_left
      (((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hs1 k γ')) (hB γ γ')).trans ?_
    exact Finset.single_le_sum (f := fun γ => ∑ γ', B γ γ' * (1 / y))
      (fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (hB _ _) (by positivity)) (Finset.mem_univ γ)
  obtain ⟨U, hU0, hU⟩ : ∃ U : ℝ, 0 ≤ U ∧ ∀ γ, normSq (s 0 γ - s 1 γ) ≤ U * ((s 0 γ).im * (s 1 γ).im) := by
    refine ⟨∑ γ, normSq (s 0 γ - s 1 γ) / ((s 0 γ).im * (s 1 γ).im), Finset.sum_nonneg fun γ _ =>
      div_nonneg (normSq_nonneg _) (mul_pos (hs0 0 γ) (hs0 1 γ)).le, fun γ => ?_⟩
    rw [← div_le_iff₀ (mul_pos (hs0 0 γ) (hs0 1 γ))]
    exact Finset.single_le_sum (f := fun γ => normSq (s 0 γ - s 1 γ) / ((s 0 γ).im * (s 1 γ).im))
      (fun γ _ => div_nonneg (normSq_nonneg _) (mul_pos (hs0 0 γ) (hs0 1 γ)).le) (Finset.mem_univ γ)
  have hstep (k) : ∀ γ, normSq (s k γ - s (k + 1) γ) ≤ (κ ^ 2) ^ k * U * ((s k γ).im * (s (k + 1) γ).im) := by
    induction k with
    | zero => simpa using hU
    | succ k ih =>
      intro γ
      have := step_le hB (P := P) (n := s (k + 1)) (n' := s (k + 1 + 1)) (fun γ => (hs0 k γ).le)
        (fun γ => (hs0 (k + 1) γ).le) (mul_nonneg (by positivity) hU0) γ ih
        (by rw [hs]; exact hF1 _ (fun γ => (hs0 k γ).le) γ) (by rw [hs]; exact hF1 _ (fun γ => (hs0 (k + 1) γ).le) γ)
        (hκ' k γ) (hκ' (k + 1) γ)
      calc _ ≤ _ := this
        _ = _ := by ring
  have hdist (k) : dist (s k) (s (k + 1)) ≤ √U * (1 / y) * κ ^ k := by
    refine (dist_pi_le_iff (by positivity)).2 fun γ => ?_
    rw [dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [Complex.sq_norm]
    refine (hstep k γ).trans ?_
    have h1 : (s k γ).im ≤ 1 / y := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hs1 k γ)
    have h2 : (s (k + 1) γ).im ≤ 1 / y := ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (hs1 (k + 1) γ)
    calc (κ ^ 2) ^ k * U * ((s k γ).im * (s (k + 1) γ).im) ≤ (κ ^ 2) ^ k * U * (1 / y * (1 / y)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (hs0 _ γ).le (by positivity)) (mul_nonneg (by positivity) hU0)
      _ = _ := by rw [mul_pow, mul_pow, Real.sq_sqrt hU0]; ring
  obtain ⟨m, hm⟩ := cauchySeq_tendsto_of_complete (cauchySeq_of_le_geometric κ _ hκ1 hdist)
  have hm0 (γ) : 0 ≤ (m γ).im := by
    have h1 : Tendsto (fun k => (s k γ).im) atTop (𝓝 (m γ).im) :=
      (Complex.continuous_im.tendsto _).comp ((tendsto_pi_nhds.1 hm) γ)
    exact ge_of_tendsto' h1 fun k => (hs0 k γ).le
  have hsol : IsSol P B m := fun γ => by
    have h1 : Tendsto (fun k => s (k + 1) γ) atTop (𝓝 (m γ)) :=
      (tendsto_add_atTop_iff_nat 1).2 ((tendsto_pi_nhds.1 hm) γ)
    have h2 : Tendsto (fun k => linB B (s k) γ) atTop (𝓝 (linB B m γ)) :=
      tendsto_finsetSum _ fun γ' _ => ((tendsto_pi_nhds.1 hm) γ').const_mul _
    have h3 := h1.mul (h2.const_sub (P γ))
    refine tendsto_nhds_unique h3 (tendsto_const_nhds.congr fun k => ?_)
    rw [hs]; exact (hF1 _ (fun γ => (hs0 k γ).le) γ).symm
  refine ⟨m, hsol, fun γ => ?_⟩
  rw [im_of_mul_eq_one (hsol γ)]
  exact mul_pos (normSq_pos.2 (left_ne_zero_of_mul_eq_one (hsol γ))) (hy.trans_le (him m hm0 γ))

end JacobiGaps
