import JacobiGaps.CertWeights

/-!
# The certificate near a pole, second case: no weight dominates

The leading terms of the certificate are forced. The next terms solve a Poisson equation; there is a solution for all energies on one side of a
threshold.
-/

open Finset

namespace JacobiGaps

variable {P R : Type*} [Fintype P] [DecidableEq P] [DecidableEq R]

/-- The direction in which the form for the entry `p` degenerates. -/
noncomputable def zet (c b : P → ℝ) (p γ : P) : ℝ := if γ = p then 1 else -(c p * b γ / (c γ * (1 - b p)))

/-- The threshold. -/
noncomputable def thr (c b : P → ℝ) (K : P → P → ℝ) : ℝ := ∑ p, (1 - b p) * qf K (zet c b p)

omit [DecidableEq P] in
theorem qf_neg (K : P → P → ℝ) (ξ : P → ℝ) : qf (fun γ δ => -K γ δ) ξ = -qf K ξ := by
  unfold qf; simp only [neg_mul, sum_neg_distrib]

theorem thr_neg (c b : P → ℝ) (K : P → P → ℝ) : thr c b (fun γ δ => -K γ δ) = -thr c b K := by
  unfold thr; simp only [qf_neg, mul_neg, sum_neg_distrib]

theorem qf_diag (e : P → ℝ) (K : P → P → ℝ) (ξ : P → ℝ) : qf (fun γ δ => (if γ = δ then e γ else 0) - K γ δ) ξ = (∑ γ, e γ * ξ γ ^ 2) - qf K ξ := by
  rw [qf_sub (fun γ δ => if γ = δ then e γ else 0)]
  congr 1
  unfold qf
  refine sum_congr rfl fun γ _ => ?_
  rw [sum_eq_single γ]
  · simp only [ite_true]; ring
  · intro δ _ h; simp [Ne.symm h]
  · simp

section
variable {c b : P → ℝ} {x : ℝ} (hbu : ∀ γ, b γ * (1 - b γ) = c γ ^ 2 * x) (hb1 : ∀ γ, b γ < 1)
include hbu hb1

omit [Fintype P] [DecidableEq P] in
theorem b_eq_zero {γ : P} (h : c γ = 0) : b γ = 0 := by
  have h1 := hbu γ
  rw [h] at h1
  exact (mul_eq_zero.1 (h1.trans (by ring))).resolve_right (by linarith [hb1 γ])

omit [Fintype P] in
theorem zet_lin {p γ : P} (h : γ ≠ p) : (1 - b γ) * zet c b p γ = -(x * c p / (1 - b p)) * c γ := by
  have h1 : 1 - b p ≠ 0 := by linarith [hb1 p]
  rw [zet, ite_eq_right h]
  by_cases hc : c γ = 0
  · rw [b_eq_zero hbu hb1 hc, hc]; simp
  · have h2 := hbu γ
    field_simp
    linear_combination (-c p) * h2

omit [Fintype P] in
theorem zet_sq {p γ : P} (h : γ ≠ p) : zet c b p γ ^ 2 = b p / (1 - b p) * (b γ / (1 - b γ)) := by
  have h1 : 1 - b p ≠ 0 := by linarith [hb1 p]
  have h1' : 1 - b γ ≠ 0 := by linarith [hb1 γ]
  rw [zet, ite_eq_right h]
  by_cases hc : c γ = 0
  · rw [b_eq_zero hbu hb1 hc, hc]; simp
  · have h2 := hbu γ
    have h3 := hbu p
    have h4 : c p ^ 2 * (b γ * (1 - b γ)) = c γ ^ 2 * (b p * (1 - b p)) := by rw [h2, h3]; ring
    field_simp
    linear_combination b γ * h4

/-- The square that is completed with the pole. -/
theorem square_id (hb : ∑ γ, b γ = 1) (p : P) (ξ : P → ℝ) (a H : ℝ) :
    a * H * (∑ γ, if γ ≠ p then (1 - b γ) * (ξ γ - zet c b p γ * ξ p) ^ 2 else 0) + ((∑ γ, c γ * ξ γ) * H - a * x * c p / (1 - b p) * ξ p) ^ 2 =
      a * H * (∑ γ, if γ ≠ p then (1 - b γ) * ξ γ ^ 2 else 0) - a * b p * H * ξ p ^ 2 + (∑ γ, c γ * ξ γ) ^ 2 * H ^ 2 +
        (a * x * c p / (1 - b p)) ^ 2 * ξ p ^ 2 := by
  have h1 : 1 - b p ≠ 0 := by linarith [hb1 p]
  have h2 : (∑ γ, if γ ≠ p then (1 - b γ) * (ξ γ - zet c b p γ * ξ p) ^ 2 else 0) =
      (∑ γ, if γ ≠ p then (1 - b γ) * ξ γ ^ 2 else 0) + 2 * ξ p * (x * c p / (1 - b p)) * (∑ γ with γ ≠ p, c γ * ξ γ) +
        ξ p ^ 2 * (b p / (1 - b p)) * ∑ γ with γ ≠ p, b γ := by
    rw [mul_sum, mul_sum, sum_filter, sum_filter, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun γ _ => ?_
    by_cases h : γ = p
    · simp [h]
    · have h3 := zet_lin hbu hb1 h
      have h4 := zet_sq hbu hb1 h
      have h5 : 1 - b γ ≠ 0 := by linarith [hb1 γ]
      have h6 : (1 - b γ) * zet c b p γ ^ 2 = b p / (1 - b p) * b γ := by rw [h4]; field_simp
      simp only [ne_eq, h, not_false_eq_true, ite_true]
      linear_combination (-2 * ξ γ * ξ p) * h3 + ξ p ^ 2 * h6
  have h3 : ∑ γ, c γ * ξ γ = c p * ξ p + ∑ γ with γ ≠ p, c γ * ξ γ := by
    rw [← add_sum_erase _ _ (mem_univ p)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
  have h4 := hbu p
  rw [h2, sum_ne b hb p, h3]
  field_simp
  linear_combination (2 * a * ξ p ^ 2 * H * (1 - b p)) * h4

end

theorem near_two {c b : P → ℝ} {x : ℝ} (K : P → P → ℝ) (ρ : P → R) {d₀ : ℝ} (hbu : ∀ γ, b γ * (1 - b γ) = c γ ^ 2 * x)
    (hb0 : ∀ γ, 0 ≤ b γ) (hb1 : ∀ γ, b γ < 1) (hb : ∑ γ, b γ = 1) (h3 : ∀ γ δ, ∃ p, p ≠ γ ∧ p ≠ δ ∧ 0 < b p) (hd : thr c b K < d₀) :
    Near c K ρ d₀ := by
  intro L
  have hb1' (γ : P) : 0 < 1 - b γ := by linarith [hb1 γ]
  set e := d₀ - thr c b K with he
  have he0 : 0 < e := by linarith
  set k : P → ℝ := fun p => qf K (zet c b p) with hk
  -- the Poisson equation
  obtain ⟨y, hy⟩ := exists_poisson hb0 hb1 hb h3 (g := fun γ => d₀ - (∑ p with p ≠ γ, k p) - e) (by
    have h4 : ∑ γ, b γ * ∑ p with p ≠ γ, k p = thr c b K := by
      simp only [sum_filter, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [← sum_ne b hb p, sum_filter, sum_mul]
      refine sum_congr rfl fun γ _ => ?_
      by_cases h : γ = p
      · simp [h]
      · simp [h, Ne.symm h, hk]
    have h5 : ∑ γ, b γ * (d₀ - (∑ p with p ≠ γ, k p) - e) = (∑ γ, b γ) * (d₀ - e) - ∑ γ, b γ * ∑ p with p ≠ γ, k p := by
      rw [sum_mul, ← sum_sub_distrib]; exact sum_congr rfl fun γ _ => by ring
    rw [h5, h4, hb, he]; ring)
  set n : ℝ := ((Fintype.card P : ℕ) : ℝ) with hn
  have hn0 : 0 ≤ n := by positivity
  set ν := e / (8 * (n + 1)) with hν
  have hν0 : 0 < ν := by positivity
  set W := ∑ p, (x * c p / (1 - b p)) ^ 2 with hW
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => sq_nonneg _
  set a := min 1 (e / (8 * (W + 1))) with ha
  have ha0 : 0 < a := lt_min one_pos (by positivity)
  set θ : P → ℝ := fun p => a * x * c p / (1 - b p) with hθ
  have hθW : ∑ p, θ p ^ 2 ≤ e / 8 := by
    have h4 : ∑ p, θ p ^ 2 = a ^ 2 * W := by rw [hW, mul_sum]; exact sum_congr rfl fun p _ => by simp only [hθ]; ring
    have h5 : a * W ≤ e / (8 * (W + 1)) * W := mul_le_mul_of_nonneg_right (min_le_right _ _) hW0
    have h6 : e / (8 * (W + 1)) * W = e / 8 * (W / (W + 1)) := by field_simp
    have h7 : W / (W + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    have h8 : a ^ 2 * W ≤ a * W := by
      have : a ≤ 1 := min_le_left _ _
      have := mul_nonneg ha0.le hW0
      nlinarith
    rw [h4]; nlinarith
  set r : P → ℝ := fun p => k p + θ p ^ 2 - (∑ γ, if γ ≠ p then y γ * zet c b p γ ^ 2 else 0) + ν with hr
  set diag : P → P → ℝ := fun p γ => if γ = p then r p - θ p ^ 2 else y γ with hdiag
  have hdiag' (p : P) (ξ : P → ℝ) : ∑ γ, diag p γ * ξ γ ^ 2 = (r p - θ p ^ 2) * ξ p ^ 2 + ∑ γ, if γ ≠ p then y γ * ξ γ ^ 2 else 0 := by
    rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase (a := p) (f := fun γ => if γ ≠ p then y γ * ξ γ ^ 2 else 0) _ (mem_univ p)]
    simp only [hdiag, ite_true, ne_eq, not_true_eq_false, ite_false, zero_add]
    congr 1
    exact sum_congr rfl fun γ hγ => by simp [(mem_erase.1 hγ).1]
  have hN (p : P) : 0 < qf (fun γ δ => (if γ = δ then diag p γ else 0) - K γ δ) (zet c b p) := by
    rw [qf_diag, hdiag']
    have : zet c b p p = 1 := by simp [zet]
    rw [this]; simp only [hr, hk]
    linarith
  choose Λ hΛ0 ω hω0 hpen using fun p => penalty _ p (zet c b p) (by simp [zet]) (hN p)
  obtain ⟨ω₁, hω₁, hω₁'⟩ := exists_pos_le ω hω0
  obtain ⟨m, hm, hm'⟩ := exists_pos_le (fun γ => 1 - b γ) hb1'
  set Λ₁ := ∑ p, Λ p with hΛ₁
  have hΛ₁' (p : P) : Λ p ≤ Λ₁ := single_le_sum (f := Λ) (fun p _ => (hΛ0 p).le) (mem_univ p)
  have hΛ₁0 : 0 ≤ Λ₁ := sum_nonneg fun p _ => (hΛ0 p).le
  set Q := ∑ p, (|r p| + |y p|) with hQ
  have hQ0 : 0 ≤ Q := sum_nonneg fun _ _ => by positivity
  set H₀ := Λ₁ / (a * m) + (Q + |L|) / a + 1 with hH₀
  have hH₀0 : 0 < H₀ := by positivity
  refine ⟨min (min ω₁ (e / 4)) (1 / H₀ ^ 2), lt_min (lt_min hω₁ (by linarith)) (by positivity), fun ε hε hεω K' hK' d' hd' => ?_⟩
  set H := (Real.sqrt ε)⁻¹ with hH
  have hs0 : 0 < Real.sqrt ε := Real.sqrt_pos.2 hε
  have hHH : H ^ 2 = ε⁻¹ := by rw [hH, inv_pow, Real.sq_sqrt hε.le]
  have hH0 : 0 < H := inv_pos.2 hs0
  have hHH₀ : H₀ ≤ H := by
    refine le_of_sq_le_sq ?_ hH0.le
    have h4 : ε < 1 / H₀ ^ 2 := hεω.trans_le (min_le_right _ _)
    rw [hHH, le_inv_comm₀ (by positivity) hε, ← one_div]; exact h4.le
  have hH1 : Λ₁ ≤ a * H * m := by
    have h4 : Λ₁ / (a * m) ≤ H := by have : 0 ≤ (Q + |L|) / a := by positivity
                                     linarith
    rw [div_le_iff₀ (by positivity)] at h4; linarith
  have hH2 : Q + |L| ≤ a * H := by
    have h4 : (Q + |L|) / a ≤ H := by have : 0 ≤ Λ₁ / (a * m) := by positivity
                                      linarith
    rw [div_le_iff₀ ha0] at h4; linarith
  have hryQ (p : P) : |r p| + |y p| ≤ Q := single_le_sum (f := fun p => |r p| + |y p|) (fun _ _ => by positivity) (mem_univ p)
  refine ⟨fun γ => a * (1 - b γ) * H + y γ, fun p => -(a * b p * H) + r p, ACert.mk' (fun p => ?_) (fun γ => ?_) fun p ξ _ => ?_, ?_⟩
  · have := hryQ p
    linarith [le_abs_self (r p), neg_abs_le (y p), abs_nonneg L]
  · rw [sum_add_distrib]
    have h4 : ∑ p with p ≠ γ, -(a * b p * H) = -(a * H * (1 - b γ)) := by
      rw [← sum_ne b hb γ, mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun p _ => by ring
    have h5 : ∑ p with p ≠ γ, r p = (∑ p with p ≠ γ, k p) + (∑ p with p ≠ γ, (θ p ^ 2 + ν)) -
        ∑ p with p ≠ γ, b p / (1 - b p) * ∑ δ with δ ≠ p, b δ / (1 - b δ) * y δ := by
      rw [← sum_add_distrib, ← sum_sub_distrib]
      refine sum_congr rfl fun p _ => ?_
      have h6 : (∑ γ, if γ ≠ p then y γ * zet c b p γ ^ 2 else 0) = b p / (1 - b p) * ∑ δ with δ ≠ p, b δ / (1 - b δ) * y δ := by
        rw [mul_sum, sum_filter]
        refine sum_congr rfl fun δ _ => ?_
        split
        · next h => rw [zet_sq hbu hb1 h]; ring
        · rfl
      simp only [hr, h6]; ring
    have h6 : ∑ p with p ≠ γ, (θ p ^ 2 + ν) ≤ e / 4 := by
      have h7 : ∑ p with p ≠ γ, (θ p ^ 2 + ν) ≤ ∑ p, (θ p ^ 2 + ν) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => by positivity
      have h8 : ∑ p, (θ p ^ 2 + ν) = (∑ p, θ p ^ 2) + n * ν := by rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul]
      have h9 : n * ν ≤ e / 8 := by
        have : n * ν = e / 8 * (n / (n + 1)) := by rw [hν]; field_simp
        rw [this]
        have : n / (n + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
        nlinarith
      linarith
    have h7 := hy γ
    have h8 := abs_le.1 (hd'.trans ((min_le_left _ _).trans (min_le_right _ _)))
    rw [h4, h5]
    linarith
  · have h4 := hpen p (Λ₁) (hΛ₁' p) (fun γ δ => (if γ = δ then diag p γ else 0) - K' γ δ) (fun γ δ => by
      rw [show (if γ = δ then diag p γ else 0) - K' γ δ - ((if γ = δ then diag p γ else 0) - K γ δ) = -(K' γ δ - K γ δ) by ring, abs_neg]
      exact (hK' γ δ).trans (((min_le_left _ _).trans (min_le_left _ _)).trans (hω₁' p))) ξ
    rw [qf_diag, hdiag'] at h4
    rw [qf_sub K' (fun γ δ => c γ * c δ * ε⁻¹), qf_rank_one, ← hHH]
    have h5 := square_id hbu hb1 hb p ξ a H
    have h6 : Λ₁ * (∑ γ, if γ ≠ p then (ξ γ - zet c b p γ * ξ p) ^ 2 else 0) ≤
        a * H * (∑ γ, if γ ≠ p then (1 - b γ) * (ξ γ - zet c b p γ * ξ p) ^ 2 else 0) := by
      rw [mul_sum, mul_sum]
      refine sum_le_sum fun γ _ => ?_
      split
      · have h7 := mul_le_mul_of_nonneg_left (hm' γ) (by positivity : 0 ≤ a * H)
        have h8 := mul_le_mul_of_nonneg_right (hH1.trans h7) (sq_nonneg (ξ γ - zet c b p γ * ξ p))
        linarith
      · simp
    have h7 : (∑ γ, if γ ≠ p then (a * (1 - b γ) * H + y γ) * ξ γ ^ 2 else 0) =
        a * H * (∑ γ, if γ ≠ p then (1 - b γ) * ξ γ ^ 2 else 0) + ∑ γ, if γ ≠ p then y γ * ξ γ ^ 2 else 0 := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun γ _ => by split <;> ring
    rw [h7]
    have h8 := sq_nonneg ((∑ γ, c γ * ξ γ) * H - a * x * c p / (1 - b p) * ξ p)
    have h9 : θ p ^ 2 = (a * x * c p / (1 - b p)) ^ 2 := rfl
    rw [h9] at h4
    linarith
  · have h4 : ∑ p, (-(a * b p * H) + r p) = -(a * H) + ∑ p, r p := by
      rw [sum_add_distrib]; congr 1
      have : ∑ p, -(a * b p * H) = -(a * H * ∑ p, b p) := by rw [mul_sum, ← sum_neg_distrib]; exact sum_congr rfl fun p _ => by ring
      rw [this, hb, mul_one]
    have h5 : ∑ p, r p ≤ Q := sum_le_sum fun p _ => by linarith [le_abs_self (r p), abs_nonneg (y p)]
    rw [h4]; linarith [le_abs_self L]

/-- On each side of the pole there is a certificate for the energies on one side of a threshold. -/
theorem exists_near {c : P → ℝ} (hc : ∃ γ, c γ ≠ 0) (hgen : ∀ q, 2 * c q ^ 2 ≠ ∑ γ, c γ ^ 2) (K : P → P → ℝ) (ρ : P → R) :
    ∃ t : ℝ, (∀ d₀, t < d₀ → Near c K ρ d₀) ∧ ∀ d₀, d₀ < t → Near c (fun γ δ => -K γ δ) ρ (-d₀) := by
  obtain ⟨γ₀, hγ₀⟩ := hc
  obtain ⟨q, -, hq⟩ := exists_max_image univ (fun γ => c γ ^ 2) ⟨γ₀, mem_univ _⟩
  have hq' (γ : P) : c γ ^ 2 ≤ c q ^ 2 := hq γ (mem_univ γ)
  have h1 : ∑ γ, c γ ^ 2 = c q ^ 2 + ∑ γ with γ ≠ q, c γ ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ q)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
  rcases lt_or_gt_of_ne (hgen q) with h | h
  · obtain ⟨x, hx, b, hbu, hb0, hb1, hb⟩ := exists_weights (fun γ => sq_nonneg (c γ)) hq' h
    have h3 (γ δ : P) : ∃ p, p ≠ γ ∧ p ≠ δ ∧ 0 < b p := by
      by_contra h4
      push Not at h4
      have h5 (p : P) (hp1 : p ≠ γ) (hp2 : p ≠ δ) : c p ^ 2 = 0 := by
        have h6 := le_antisymm (h4 p hp1 hp2) (hb0 p)
        have h7 := hbu p
        rw [h6, zero_mul] at h7
        exact (mul_eq_zero.1 h7.symm).resolve_right hx.ne'
      have h6 : ∑ p, c p ^ 2 ≤ ∑ p ∈ {γ, δ}, c p ^ 2 := by
        refine le_of_eq (sum_subset (subset_univ _) fun p _ hp => ?_).symm
        simp only [mem_insert, mem_singleton, not_or] at hp
        exact h5 p hp.1 hp.2
      have h7 : ∑ p ∈ ({γ, δ} : Finset P), c p ^ 2 ≤ 2 * c q ^ 2 := by
        by_cases h8 : γ = δ
        · subst h8; simp only [pair_eq_singleton, sum_singleton]; linarith [hq' γ, sq_nonneg (c q)]
        · rw [sum_pair h8]; linarith [hq' γ, hq' δ]
      linarith
    exact ⟨thr c b K, fun d₀ hd => near_two K ρ hbu hb0 hb1 hb h3 hd,
      fun d₀ hd => near_two _ ρ hbu hb0 hb1 hb h3 (by rw [thr_neg]; linarith)⟩
  · have h2 : ∑ γ with γ ≠ q, c γ ^ 2 < c q ^ 2 := by linarith
    exact ⟨0, fun d₀ _ => near_one K ρ d₀ h2, fun d₀ _ => near_one _ ρ _ h2⟩

end JacobiGaps
