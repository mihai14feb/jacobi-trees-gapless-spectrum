import JacobiGaps.CertTools

/-!
# The certificate near a pole, first case: one weight dominates
-/

open Finset

namespace JacobiGaps

variable {P R : Type*} [Fintype P] [DecidableEq P] [DecidableEq R]

/-- Near the pole there is a certificate, and the sum of its numbers `s` is as small as we like. -/
def Near (c : P → ℝ) (K : P → P → ℝ) (ρ : P → R) (d₀ : ℝ) : Prop :=
  ∀ L : ℝ, ∃ ω > 0, ∀ ε, 0 < ε → ε < ω → ∀ K' : P → P → ℝ, (∀ γ δ, |K' γ δ - K γ δ| ≤ ω) → ∀ d', |d' - d₀| ≤ ω →
    ∃ B s : P → ℝ, ACert d' (fun γ δ => K' γ δ - c γ * c δ * ε⁻¹) ρ B s ∧ ∑ γ, s γ ≤ -L

omit [DecidableEq P] in
theorem exists_pos_le (f : P → ℝ) (hf : ∀ p, 0 < f p) : ∃ δ > 0, ∀ p, δ ≤ f p := by
  rcases isEmpty_or_nonempty P with h | h
  · exact ⟨1, one_pos, fun p => h.elim p⟩
  · obtain ⟨p, -, hp⟩ := exists_min_image univ f univ_nonempty
    exact ⟨f p, hf p, fun q => hp q (mem_univ q)⟩

theorem near_of_strict [Nonempty P] {c β σ : P → ℝ} (K : P → P → ℝ) (ρ : P → R) (d₀ : ℝ) (le : ∀ γ, σ γ ≤ β γ) (c1 : ∀ γ, β γ + ∑ γ' with γ' ≠ γ, σ γ' < 0)
    (c2 : ∀ p, ∃ δ > 0, ∀ ξ : P → ℝ, δ * ∑ γ, ξ γ ^ 2 ≤ σ p * ξ p ^ 2 + (∑ γ, if γ ≠ p then β γ * ξ γ ^ 2 else 0) + (∑ γ, c γ * ξ γ) ^ 2) :
    Near c K ρ d₀ := by
  intro L
  choose δ₀ hδ₀ h2 using c2
  obtain ⟨δ, hδ, hδ'⟩ := exists_pos_le δ₀ hδ₀
  obtain ⟨m, hm, hm'⟩ := exists_pos_le (fun γ => -(β γ + ∑ γ' with γ' ≠ γ, σ γ')) fun γ => by linarith [c1 γ]
  set M : ℝ := (∑ γ, ∑ δ, |K γ δ|) + Fintype.card P ^ 2 with hM
  have hM0 : 0 ≤ M := add_nonneg (sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _) (by positivity)
  set ω : ℝ := min 1 (min (m / (|d₀| + |L| + 2)) (δ / (M + 1))) with hω
  have hω1 : ω ≤ 1 := min_le_left _ _
  refine ⟨ω, lt_min one_pos (lt_min (by positivity) (by positivity)), fun ε hε hεω K' hK' d' hd' => ?_⟩
  have h3 : (|d₀| + |L| + 2) < ε⁻¹ * m := by
    have h4 : ε < m / (|d₀| + |L| + 2) := lt_of_lt_of_le hεω ((min_le_right _ _).trans (min_le_left _ _))
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [inv_mul_eq_div, lt_div_iff₀ hε]; linarith
  have h5 : M ≤ ε⁻¹ * δ := by
    have h4 : ε < δ / (M + 1) := lt_of_lt_of_le hεω ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by positivity)] at h4
    rw [inv_mul_eq_div, le_div_iff₀ hε]; nlinarith
  have h6 (γ : P) : ε⁻¹ * β γ + ∑ γ' with γ' ≠ γ, ε⁻¹ * σ γ' ≤ -(|d₀| + |L| + 2) := by
    rw [← mul_sum, ← mul_add]
    have := mul_le_mul_of_nonneg_left (hm' γ) (inv_pos.2 hε).le
    linarith
  have hle (γ : P) : ε⁻¹ * σ γ ≤ ε⁻¹ * β γ := mul_le_mul_of_nonneg_left (le γ) (inv_pos.2 hε).le
  have hc : ACert d' (fun γ δ => K' γ δ - c γ * c δ * ε⁻¹) ρ (fun γ => ε⁻¹ * β γ) (fun γ => ε⁻¹ * σ γ) := by
    refine ACert.mk' hle (fun γ => ?_) fun p ξ _ => ?_
    · have h7 := abs_le.1 hd'
      linarith [h6 γ, neg_abs_le d₀, abs_nonneg L]
    · rw [qf_sub K' (fun γ δ => c γ * c δ * ε⁻¹), qf_rank_one]
      have h7 := h2 p ξ
      have h8 : 0 ≤ ∑ γ, ξ γ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
      have h9 : qf K' ξ ≤ M * ∑ γ, ξ γ ^ 2 := by
        refine (le_abs_self _).trans ((abs_qf_le K' ξ).trans (mul_le_mul_of_nonneg_right ?_ h8))
        refine (sum_abs_le_of_close hK').trans ?_
        have : (Fintype.card P : ℝ) ^ 2 * ω ≤ Fintype.card P ^ 2 * 1 := mul_le_mul_of_nonneg_left hω1 (by positivity)
        linarith
      have h10 : (∑ γ, if γ ≠ p then ε⁻¹ * β γ * ξ γ ^ 2 else 0) = ε⁻¹ * ∑ γ, if γ ≠ p then β γ * ξ γ ^ 2 else 0 := by
        rw [mul_sum]; exact sum_congr rfl fun γ _ => by split <;> ring
      rw [h10]
      have h11 := mul_le_mul_of_nonneg_left h7 (inv_pos.2 hε).le
      have h12 : M * ∑ γ, ξ γ ^ 2 ≤ ε⁻¹ * δ₀ p * ∑ γ, ξ γ ^ 2 :=
        mul_le_mul_of_nonneg_right (h5.trans (mul_le_mul_of_nonneg_left (hδ' p) (inv_pos.2 hε).le)) h8
      linarith
  refine ⟨_, _, hc, ?_⟩
  obtain ⟨γ⟩ := ‹Nonempty P›
  linarith [hc.sum_le γ, h6 γ, abs_nonneg d₀, le_abs_self L]

theorem two_mul_le_of_sq {x y s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (h : (x * y) ^ 2 ≤ s * t) : 2 * (x * y) ≤ s + t := by
  refine le_of_sq_le_sq ?_ (by positivity)
  nlinarith [sq_nonneg (s - t)]

theorem sq_sub_sub_le {x y z X Y Z A B : ℝ} (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hA : 0 ≤ A) (hB : 0 ≤ B) (hx : x ^ 2 ≤ X)
    (hy : y ^ 2 ≤ A * Y) (hz : z ^ 2 ≤ B * Z) : (x - y - z) ^ 2 ≤ (1 + A + B) * (X + Y + Z) := by
  have hX : 0 ≤ X := (sq_nonneg x).trans hx
  have h1 : 2 * (-x * y) ≤ A * X + Y := two_mul_le_of_sq (by positivity) hY (by
    have := mul_le_mul hx hy (sq_nonneg y) hX; nlinarith)
  have h2 : 2 * (-x * z) ≤ B * X + Z := two_mul_le_of_sq (by positivity) hZ (by
    have := mul_le_mul hx hz (sq_nonneg z) hX; nlinarith)
  have h3 : 2 * (y * z) ≤ B * Y + A * Z := two_mul_le_of_sq (by positivity) (by positivity) (by
    have := mul_le_mul hy hz (sq_nonneg z) (by positivity); nlinarith)
  nlinarith

theorem strict_q {c : P → ℝ} {p : P} {g ω₁ U b : ℝ} (μ : P → ℝ) (hg0 : 0 < g) (hU0 : 0 ≤ U) (hu0 : 0 < c p ^ 2) (hω0 : 0 ≤ ω₁)
    (hω2 : ω₁ * (1 + U / g) < c p ^ 2)
    (hcs : ∀ T : Finset P, (T ⊆ univ.filter fun γ => γ ≠ p) → ∀ ξ : P → ℝ, (∑ γ ∈ T, c γ * ξ γ) ^ 2 ≤ U / g * (g * ∑ γ ∈ T, ξ γ ^ 2)) :
    ∃ δ > 0, ∀ ξ : P → ℝ, δ * ∑ γ, ξ γ ^ 2 ≤ (if p = p then -ω₁ else μ p) * ξ p ^ 2 +
      (∑ γ, if γ ≠ p then (if γ = p then -b else g) * ξ γ ^ 2 else 0) + (∑ γ, c γ * ξ γ) ^ 2 := by
  set u := c p ^ 2 with hu
  set τ := ω₁ * (1 + U / g) / u with hτ
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one hu0]; exact hω2
  have h1g : 0 < 1 + U / g := by positivity
  refine ⟨min ((1 - τ) / 2 * g) ((1 - τ) / 2 * (u / (1 + U / g))), lt_min (by nlinarith) (mul_pos (by linarith) (by positivity)), fun ξ => ?_⟩
  set ℓ := ∑ γ, c γ * ξ γ with hℓ
  have h1 : ℓ = c p * ξ p + ∑ γ with γ ≠ p, c γ * ξ γ := by
    rw [hℓ, ← add_sum_erase _ _ (mem_univ p)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
  have h2 : ∑ γ, ξ γ ^ 2 = ξ p ^ 2 + ∑ γ with γ ≠ p, ξ γ ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ p)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
  have h3 : (∑ γ, if γ ≠ p then (if γ = p then -b else g) * ξ γ ^ 2 else 0) = g * ∑ γ with γ ≠ p, ξ γ ^ 2 := by
    rw [mul_sum, sum_filter]; exact sum_congr rfl fun γ _ => by by_cases h : γ = p <;> simp [h]
  rw [h2, h3]; simp only [ite_true]
  set S := ∑ γ with γ ≠ p, ξ γ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h4 := sq_sub_sub_le (x := ℓ) (y := 0) (z := ∑ γ with γ ≠ p, c γ * ξ γ) (Y := 0) (Z := g * S) (A := 0) le_rfl (by positivity) le_rfl
    (by positivity : 0 ≤ U / g) le_rfl (by simp) (hcs _ (Subset.refl _) ξ)
  have h5 : (ℓ - 0 - ∑ γ with γ ≠ p, c γ * ξ γ) ^ 2 = u * ξ p ^ 2 := by rw [h1, hu]; ring
  rw [h5, add_zero, add_zero] at h4
  set Q := ℓ ^ 2 + g * S
  have h6 : u / (1 + U / g) * ξ p ^ 2 ≤ Q := by rw [div_mul_eq_mul_div, div_le_iff₀ h1g]; linarith
  have h7 : ω₁ * ξ p ^ 2 ≤ τ * Q := by
    have h8 : ω₁ * ξ p ^ 2 = τ * (u / (1 + U / g) * ξ p ^ 2) := by rw [hτ]; field_simp
    rw [h8]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
  have h9 := mul_le_mul_of_nonneg_right (min_le_right ((1 - τ) / 2 * g) ((1 - τ) / 2 * (u / (1 + U / g)))) (sq_nonneg (ξ p))
  have h10 := mul_le_mul_of_nonneg_right (min_le_left ((1 - τ) / 2 * g) ((1 - τ) / 2 * (u / (1 + U / g)))) hS
  have h11 : (1 - τ) / 2 * (u / (1 + U / g) * ξ p ^ 2) ≤ (1 - τ) / 2 * Q := mul_le_mul_of_nonneg_left h6 (by linarith)
  have h12 : (1 - τ) / 2 * (g * S) ≤ (1 - τ) / 2 * Q := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (sq_nonneg _)) (by linarith)
  have h13 : -ω₁ * ξ p ^ 2 + g * S + ℓ ^ 2 = Q - ω₁ * ξ p ^ 2 := by ring
  rw [h13]; nlinarith

theorem strict_p {c μ : P → ℝ} {p q : P} (hp : p ≠ q) {g ω₁ U b a : ℝ} (hg0 : 0 < g) (hU0 : 0 ≤ U) (hu0 : 0 < c q ^ 2) (hb : 0 < b)
    (hμ0 : 0 < μ p) (hμg : μ p < g) (hA1 : b * (c p ^ 2 / μ p) ≤ a⁻¹ * c q ^ 2) (hb3 : b * (1 + U / g) < (1 - a⁻¹) * c q ^ 2)
    (hcs : ∀ T : Finset P, (T ⊆ univ.filter fun γ => γ ≠ q) → ∀ ξ : P → ℝ, (∑ γ ∈ T, c γ * ξ γ) ^ 2 ≤ U / g * (g * ∑ γ ∈ T, ξ γ ^ 2)) :
    ∃ δ > 0, ∀ ξ : P → ℝ, δ * ∑ γ, ξ γ ^ 2 ≤ (if p = q then -ω₁ else μ p) * ξ p ^ 2 +
      (∑ γ, if γ ≠ p then (if γ = q then -b else g) * ξ γ ^ 2 else 0) + (∑ γ, c γ * ξ γ) ^ 2 := by
  set u := c q ^ 2 with hu
  set A := c p ^ 2 / μ p with hA
  have hA0 : 0 ≤ A := div_nonneg (sq_nonneg _) hμ0.le
  have h1g : 0 < 1 + A + U / g := by positivity
  set τ := b * (1 + A + U / g) / u with hτ
  have hτ1 : τ < 1 := by rw [hτ, div_lt_one hu0]; nlinarith
  refine ⟨min ((1 - τ) / 2 * μ p) ((1 - τ) / 2 * (u / (1 + A + U / g))), lt_min (mul_pos (by linarith) hμ0) (mul_pos (by linarith) (by positivity)), fun ξ => ?_⟩
  set ℓ := ∑ γ, c γ * ξ γ with hℓ
  set T := (univ.erase p).erase q with hT
  have hqT : q ∈ univ.erase p := by simpa using Ne.symm hp
  have h1 : ℓ = c p * ξ p + (c q * ξ q + ∑ γ ∈ T, c γ * ξ γ) := by
    rw [hℓ, ← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ hqT]
  have h2 : ∑ γ, ξ γ ^ 2 = ξ p ^ 2 + (ξ q ^ 2 + ∑ γ ∈ T, ξ γ ^ 2) := by
    rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ hqT]
  have h3 : (∑ γ, if γ ≠ p then (if γ = q then -b else g) * ξ γ ^ 2 else 0) = -b * ξ q ^ 2 + g * ∑ γ ∈ T, ξ γ ^ 2 := by
    rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase _ _ hqT, mul_sum]
    have h4 : ∑ γ ∈ T, (if γ ≠ p then (if γ = q then -b else g) * ξ γ ^ 2 else 0) = ∑ γ ∈ T, g * ξ γ ^ 2 := sum_congr rfl fun γ hγ => by
      have h5 := mem_erase.1 hγ
      rw [ite_eq_left (mem_erase.1 h5.2).1, ite_eq_right h5.1]
    rw [← h4, ite_eq_right (not_not.2 rfl), zero_add, ite_eq_left (Ne.symm hp), ite_eq_left rfl]
  rw [h2, h3]; simp only [hp, ite_false]
  set S := ∑ γ ∈ T, ξ γ ^ 2
  have hS : 0 ≤ S := sum_nonneg fun _ _ => sq_nonneg _
  have h4 := sq_sub_sub_le (x := ℓ) (y := c p * ξ p) (z := ∑ γ ∈ T, c γ * ξ γ) (Y := μ p * ξ p ^ 2) (Z := g * S) (A := A)
    (mul_nonneg hμ0.le (sq_nonneg _)) (by positivity) hA0
    (by positivity : 0 ≤ U / g) le_rfl (le_of_eq (by have := hμ0.ne'; rw [hA]; field_simp)) (hcs T (fun x hx => by simpa using (mem_erase.1 hx).1) ξ)
  have h5 : (ℓ - c p * ξ p - ∑ γ ∈ T, c γ * ξ γ) ^ 2 = u * ξ q ^ 2 := by rw [h1, hu]; ring
  rw [h5] at h4
  set Q := ℓ ^ 2 + μ p * ξ p ^ 2 + g * S
  have h6 : u / (1 + A + U / g) * ξ q ^ 2 ≤ Q := by rw [div_mul_eq_mul_div, div_le_iff₀ h1g]; linarith
  have h7 : b * ξ q ^ 2 ≤ τ * Q := by
    have h8 : b * ξ q ^ 2 = τ * (u / (1 + A + U / g) * ξ q ^ 2) := by rw [hτ]; field_simp
    rw [h8]; exact mul_le_mul_of_nonneg_left h6 (by positivity)
  set m := min ((1 - τ) / 2 * μ p) ((1 - τ) / 2 * (u / (1 + A + U / g)))
  have h9 : m * ξ q ^ 2 ≤ _ := mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg (ξ q))
  have h10 : m * ξ p ^ 2 ≤ _ := mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg (ξ p))
  have h10' : m * S ≤ (1 - τ) / 2 * g * S := mul_le_mul_of_nonneg_right ((min_le_left _ _).trans (mul_le_mul_of_nonneg_left hμg.le (by linarith))) hS
  have h11 : (1 - τ) / 2 * (u / (1 + A + U / g) * ξ q ^ 2) ≤ (1 - τ) / 2 * Q := mul_le_mul_of_nonneg_left h6 (by linarith)
  have h12 : (1 - τ) / 2 * (μ p * ξ p ^ 2 + g * S) ≤ (1 - τ) / 2 * Q :=
    mul_le_mul_of_nonneg_left (by linarith [sq_nonneg ℓ]) (by linarith)
  have h13 : μ p * ξ p ^ 2 + (-b * ξ q ^ 2 + g * S) + ℓ ^ 2 = Q - b * ξ q ^ 2 := by ring
  rw [h13]; nlinarith

/-- If the square of one weight is larger than the sum of the squares of the other weights, there is a certificate for all parameters. -/
theorem near_one {c : P → ℝ} (K : P → P → ℝ) (ρ : P → R) (d₀ : ℝ) {q : P} (hq : ∑ γ with γ ≠ q, c γ ^ 2 < c q ^ 2) : Near c K ρ d₀ := by
  have : Nonempty P := ⟨q⟩
  set U := ∑ γ with γ ≠ q, c γ ^ 2 with hU
  set u := c q ^ 2 with hu
  have hU0 : 0 ≤ U := sum_nonneg fun _ _ => sq_nonneg _
  have hu0 : 0 < u := lt_of_le_of_lt hU0 hq
  set g := (u - U) / 2 with hg
  have hg0 : 0 < g := by rw [hg]; linarith
  set a := 2 * u / (u + U) with ha
  have ha1 : 1 < a := by rw [ha, one_lt_div (by linarith)]; linarith
  have haU : a * U < u := by rw [ha, div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]; nlinarith
  set ω₁ := g * ((1 + a) / 2) with hω
  have hω1 : g < ω₁ := by rw [hω]; nlinarith
  have hω2 : ω₁ * (1 + U / g) < u := by
    have h1 : ω₁ * (1 + U / g) = (1 + a) / 2 * (g + U) := by rw [hω]; field_simp
    have h2 : a * (g + U) = u := by rw [ha, hg]; field_simp; ring
    rw [h1]; nlinarith
  obtain ⟨b, hb, hb1, hb2, hb3⟩ : ∃ b > 0, b < ω₁ - g ∧ b < g ∧ b * (1 + U / g) < (1 - a⁻¹) * u := by
    have h1 : 0 < 1 - a⁻¹ := by have := inv_lt_one_of_one_lt₀ ha1; linarith
    have h2 : 0 < 1 + U / g := by positivity
    have h3 : 0 < min (ω₁ - g) (min g ((1 - a⁻¹) * u / (1 + U / g))) := lt_min (by linarith) (lt_min hg0 (by positivity))
    refine ⟨_, half_pos h3, ?_, ?_, ?_⟩
    · exact (half_lt_self h3).trans_le (min_le_left _ _)
    · exact (half_lt_self h3).trans_le ((min_le_right _ _).trans (min_le_left _ _))
    · rw [← lt_div_iff₀ h2]
      exact (half_lt_self h3).trans_le ((min_le_right _ _).trans (min_le_right _ _))
  set n : ℝ := ((Fintype.card P : ℕ) : ℝ) with hn
  have hn1 : 1 ≤ n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set ν := (b - a * b * U / u) / (2 * n) with hν
  have hbU : a * b * U / u < b := by rw [div_lt_iff₀ hu0]; nlinarith
  have hν0 : 0 < ν := by rw [hν]; exact div_pos (by linarith) (by positivity)
  have hnν : a * b * U / u + n * ν < b := by
    have : n * ν = (b - a * b * U / u) / 2 := by rw [hν]; field_simp
    rw [this]; linarith
  set μ : P → ℝ := fun γ => a * b * c γ ^ 2 / u + ν with hμ
  have hμ0 (γ : P) : 0 < μ γ := by positivity
  have hμsum (T : Finset P) (hT : T ⊆ univ.filter fun γ => γ ≠ q) : ∑ γ ∈ T, μ γ < b := by
    refine lt_of_le_of_lt ?_ hnν
    have h1 : ∑ γ ∈ T, μ γ ≤ ∑ γ with γ ≠ q, μ γ := sum_le_sum_of_subset_of_nonneg hT fun γ _ _ => (hμ0 γ).le
    refine h1.trans ?_
    simp only [hμ, sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_div, ← mul_sum]
    have h2 : ((univ.filter fun γ => γ ≠ q).card : ℝ) ≤ n := by rw [hn]; exact_mod_cast card_le_univ _
    nlinarith
  have hμg (γ : P) (hγ : γ ≠ q) : μ γ < g := by
    have := hμsum {γ} (by simpa using hγ)
    rw [sum_singleton] at this; linarith
  have hcs (T : Finset P) (hT : T ⊆ univ.filter fun γ => γ ≠ q) (ξ : P → ℝ) : (∑ γ ∈ T, c γ * ξ γ) ^ 2 ≤ U / g * (g * ∑ γ ∈ T, ξ γ ^ 2) := by
    refine (sum_mul_sq_le_sq_mul_sq _ _ _).trans ?_
    have h1 : ∑ γ ∈ T, c γ ^ 2 ≤ U := sum_le_sum_of_subset_of_nonneg hT fun γ _ _ => sq_nonneg _
    have h2 : U / g * (g * ∑ γ ∈ T, ξ γ ^ 2) = U * ∑ γ ∈ T, ξ γ ^ 2 := by field_simp
    rw [h2]; exact mul_le_mul_of_nonneg_right h1 (sum_nonneg fun _ _ => sq_nonneg _)
  refine near_of_strict (β := fun γ => if γ = q then -b else g) (σ := fun γ => if γ = q then -ω₁ else μ γ) K ρ d₀ (fun γ => ?_) (fun γ => ?_) fun p => ?_
  · split
    · linarith
    · next h => exact (hμg γ h).le
  · by_cases h : γ = q
    · subst h
      simp only [ite_true]
      have h1 : ∑ γ' with γ' ≠ γ, (if γ' = γ then -ω₁ else μ γ') = ∑ γ' with γ' ≠ γ, μ γ' :=
        sum_congr rfl fun γ' h => by rw [ite_eq_right (mem_filter.1 h).2]
      rw [h1]
      linarith [hμsum _ (Subset.refl _)]
    · simp only [h, ite_false]
      have h1 : ∑ γ' with γ' ≠ γ, (if γ' = q then -ω₁ else μ γ') = -ω₁ + ∑ γ' ∈ (univ.filter fun γ' => γ' ≠ γ).erase q, μ γ' := by
        rw [← add_sum_erase _ _ (show q ∈ univ.filter fun γ' => γ' ≠ γ by simpa using Ne.symm h), ite_eq_left rfl]
        congr 1
        exact sum_congr rfl fun γ' h => by rw [ite_eq_right (mem_erase.1 h).1]
      rw [h1]
      have := hμsum ((univ.filter fun γ' => γ' ≠ γ).erase q) fun x hx => by simpa using (mem_erase.1 hx).1
      linarith
  · by_cases hp : p = q
    · subst hp
      exact strict_q μ hg0 hU0 hu0 (hg0.trans hω1).le hω2 hcs
    · refine strict_p (a := a) hp hg0 hU0 hu0 hb (hμ0 p) (hμg p hp) ?_ hb3 hcs
      rw [← mul_div_assoc, div_le_iff₀ (hμ0 p)]
      have h1 : a⁻¹ * u * μ p = b * c p ^ 2 + a⁻¹ * u * ν := by simp only [hμ]; field_simp
      have h2 : 0 ≤ a⁻¹ * u * ν := by positivity
      linarith

end JacobiGaps
