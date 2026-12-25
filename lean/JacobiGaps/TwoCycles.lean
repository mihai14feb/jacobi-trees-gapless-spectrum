import JacobiGaps.CycleSol
import JacobiGaps.Transfer
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# Two disjoint cycles

On a cycle with weights one and a constant potential the values `m γ` are `exp (i ϑ)`. Two disjoint cycles with slightly different constant
potentials have a certificate.
-/

open Complex Filter Topology Set

namespace JacobiGaps

theorem im_exp_mul_I_pos {ϑ : ℝ} (h0 : 0 < ϑ) (hπ : ϑ < Real.pi) : 0 < (exp (ϑ * I)).im := by
  rw [Complex.exp_ofReal_mul_I_im]; exact Real.sin_pos_of_pos_of_lt_pi h0 hπ

theorem two_cos_eq (ϑ : ℝ) : (2 * Real.cos ϑ : ℂ) = exp (ϑ * I) + exp (-(ϑ * I)) := by
  rw [Complex.ofReal_cos, Complex.cos]; ring_nf

theorem two_cos_sub_two_exp (ϑ : ℝ) : (2 * Real.cos ϑ : ℂ) - exp (ϑ * I) - exp (ϑ * I) = ((2 * Real.sin ϑ : ℝ) : ℂ) * (-I) := by
  rw [Complex.exp_mul_I]; push_cast; ring

theorem one_sub_exp_sq (ϑ : ℝ) : 1 - exp (ϑ * I) * exp (ϑ * I) =
    ((2 * Real.sin ϑ : ℝ) : ℂ) * (Real.cos (ϑ - Real.pi / 2) + Real.sin (ϑ - Real.pi / 2) * I) := by
  rw [Complex.exp_mul_I, Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two]
  have h := Complex.cos_sq_add_sin_sq (ϑ : ℂ)
  push_cast
  linear_combination -h - (Complex.sin ϑ) ^ 2 * I_sq

namespace Multigraph.CycleIn

variable {V E : Type*} {G : Multigraph V E} {ι : Type*} (C : G.CycleIn ι) [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι]
  {D : V → ℝ} {x : ℝ} {ϑ : ι → ℝ}

omit [DecidableEq V] [Fintype E] [DecidableEq E] [Fintype ι] in
theorem isCyc_exp (hσ : ∀ i, ϑ (C.σ i) = ϑ i) (h0 : ∀ i, 0 < ϑ i) (hπ : ∀ i, ϑ i < Real.pi) :
    C.IsCyc (fun i => (2 * Real.cos (ϑ i) : ℂ)) (fun i => exp (ϑ i * I)) (fun i => exp (ϑ i * I))
      fun i => (((2 * Real.sin (ϑ i) : ℝ) : ℂ) * (-I))⁻¹ := by
  have hσ' (i : ι) : ϑ (C.σ.symm i) = ϑ i := by
    have := hσ (C.σ.symm i); rw [Equiv.apply_symm_apply] at this; exact this.symm
  have h1 (i : ι) : exp (ϑ i * I) * ((2 * Real.cos (ϑ i) : ℂ) - exp (ϑ i * I)) = 1 := by
    rw [two_cos_eq, add_sub_cancel_left, ← Complex.exp_add]; simp
  refine ⟨fun i => by simp only [hσ]; exact h1 i, fun i => by simp only [hσ']; exact h1 i, fun i => ?_⟩
  simp only [hσ, hσ', two_cos_sub_two_exp]
  refine inv_mul_cancel₀ (mul_ne_zero ?_ (neg_ne_zero.2 I_ne_zero))
  exact Complex.ofReal_ne_zero.2 (by have := Real.sin_pos_of_pos_of_lt_pi (h0 i) (hπ i); positivity)

theorem phase_exp [Fintype V] (hσ : ∀ i, ϑ (C.σ i) = ϑ i) (h0 : ∀ i, 0 < ϑ i) (hπ : ∀ i, ϑ i < Real.pi)
    (hD : ∀ i, (D (C.c i) : ℂ) - x = 2 * Real.cos (ϑ i)) (g : ι → ℂ) :
    G.phase (par C.supp D C.wt x) (C.sol (fun i => exp (ϑ i * I)) (fun i => exp (ϑ i * I)) g) = ∑ i, ϑ i := by
  have hσ' (i : ι) : ϑ (C.σ.symm i) = ϑ i := by
    have := hσ (C.σ.symm i); rw [Equiv.apply_symm_apply] at this; exact this.symm
  rw [phase_sol]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hs : 0 < 2 * Real.sin (ϑ i) := by have := Real.sin_pos_of_pos_of_lt_pi (h0 i) (hπ i); positivity
  simp only [hσ, hσ', hD, two_cos_sub_two_exp, one_sub_exp_sq]
  have h1 := h0 i
  have h2 := hπ i
  rw [Complex.arg_real_mul _ hs, Complex.arg_real_mul _ hs, Complex.arg_neg_I, Complex.ofReal_cos, Complex.ofReal_sin,
    Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]
  ring

theorem cond_exp (hσ : ∀ i, ϑ (C.σ i) = ϑ i) (h0 : ∀ i, 0 < ϑ i) (hπ : ∀ i, ϑ i < Real.pi)
    (hD : ∀ i, (D (C.c i) : ℂ) - x = 2 * Real.cos (ϑ i))
    (hn : ∀ i, ∀ n : ℕ, 1 ≤ n → n ≤ Fintype.card ι → ∀ p : ℤ, n * ϑ i ≠ p * Real.pi) :
    G.Cond C.supp D C.wt x (C.sol (fun i => exp (ϑ i * I)) (fun i => exp (ϑ i * I)) fun i => (((2 * Real.sin (ϑ i) : ℝ) : ℂ) * (-I))⁻¹) := by
  classical
  have hσ' (i : ι) : ϑ (C.σ.symm i) = ϑ i := by
    have := hσ (C.σ.symm i); rw [Equiv.apply_symm_apply] at this; exact this.symm
  have hs (i : ι) : 0 < 2 * Real.sin (ϑ i) := by have := Real.sin_pos_of_pos_of_lt_pi (h0 i) (hπ i); positivity
  have hsys := C.sys_sol (C.isCyc_exp hσ h0 hπ) hD
  set m := C.sol (fun i => exp (ϑ i * I)) (fun i => exp (ϑ i * I)) fun i => (((2 * Real.sin (ϑ i) : ℝ) : ℂ) * (-I))⁻¹ with hm
  have hz (i : ι) : G.zeta (par C.supp D C.wt x) m (C.c i) = ((2 * Real.sin (ϑ i) : ℝ) : ℂ) * (-I) := by
    rw [hm, zeta_sol, hD]; simp only [hσ, hσ']; exact two_cos_sub_two_exp _
  have hr (i : ι) : (par C.supp D C.wt x).2.1 (C.c i) = 1 := by simp [par, C.c_mem]
  have ha (e : E) : (par C.supp D C.wt x).2.2 e = C.wt e := rfl
  refine ⟨hsys, fun d hd => ?_, fun v hv => ?_, fun γ hγ => Or.inl ?_⟩
  · have hexp (i : ι) (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ Fintype.card ι) : exp (ϑ i * I) ^ (2 * n) ≠ 1 := by
      rw [← Complex.exp_nat_mul, Ne, Complex.exp_eq_one_iff]
      rintro ⟨p, hp⟩
      refine hn i n h1 h2 p ?_
      have h3 : ((n * ϑ i : ℝ) : ℂ) = ((p * Real.pi : ℝ) : ℂ) := by
        push_cast at hp ⊢
        have h4 : (2 * I : ℂ) ≠ 0 := by simp
        refine mul_left_cancel₀ h4 ?_
        linear_combination hp
      exact_mod_cast h3
    have hinv (i : ι) : exp (ϑ i * I) * (((2 * Real.sin (ϑ i) : ℝ) : ℂ) * (-I) + exp (ϑ i * I)) = 1 := by
      rw [← two_cos_sub_two_exp, sub_add_cancel]
      have := (C.isCyc_exp hσ h0 hπ).hR i
      simpa only [hσ] using this
    have hR (i : ι) : d (C.r i) = exp (ϑ i * I) ^ 2 * d (C.r (C.σ i)) := by
      have h1 := hd (C.r i)
      unfold lin at h1
      have h2 := C.outSum_wt d i
      rw [C.tgt_r, hz, hr, ha, C.rev_r, wt_r, hm, sol_l, sol_r] at h1
      simp only [par] at h1
      rw [h2] at h1
      simp only [hσ'] at h1
      push_cast at h1 hinv
      linear_combination (exp (ϑ i * I)) * h1 - d (C.r i) * hinv i
    have hL (i : ι) : d (C.l i) = exp (ϑ i * I) ^ 2 * d (C.l (C.σ.symm i)) := by
      have h1 := hd (C.l i)
      unfold lin at h1
      have h2 := C.outSum_wt d i
      rw [C.tgt_l, hz, hr, ha, C.rev_l, wt_l, hm, sol_l, sol_r] at h1
      simp only [par] at h1
      rw [h2] at h1
      simp only [hσ] at h1
      push_cast at h1 hinv
      linear_combination (exp (ϑ i * I)) * h1 - d (C.l i) * hinv i
    have hiter (τ : Equiv.Perm ι) (hτ : ∀ i, ϑ (τ i) = ϑ i) (f : ι → ℂ) (hf : ∀ i, f i = exp (ϑ i * I) ^ 2 * f (τ i)) (i : ι) : f i = 0 := by
      have h1 (n : ℕ) : ϑ ((τ ^ n) i) = ϑ i ∧ f i = exp (ϑ i * I) ^ (2 * n) * f ((τ ^ n) i) := by
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply, hτ]
          refine ⟨ih.1, ih.2.trans ?_⟩
          rw [hf ((τ ^ n) i), ih.1]; ring
      obtain ⟨a, b, hab, h2⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (Fintype.card ι + 1) => (τ ^ (k : ℕ)) i) (by simp)
      wlog hlt : a < b generalizing a b
      · exact this b a hab.symm h2.symm (lt_of_le_of_ne (not_lt.1 hlt) hab.symm)
      have h3 : (τ ^ ((b : ℕ) - a)) i = i := by
        have h4 : (b : ℕ) = a + ((b : ℕ) - a) := by have : (a : ℕ) < b := hlt; omega
        rw [h4, pow_add, Equiv.Perm.mul_apply] at h2
        exact ((τ ^ (a : ℕ)).injective h2).symm
      have h5 := (h1 ((b : ℕ) - a)).2
      rw [h3] at h5
      have h6 := hexp i ((b : ℕ) - a) (by have : (a : ℕ) < b := hlt; omega) (by have := b.2; omega)
      by_contra hne
      exact h6 (mul_right_cancel₀ hne (h5.symm.trans (one_mul _).symm))
    have hR0 := hiter C.σ hσ (fun i => d (C.r i)) hR
    have hL0 := hiter C.σ.symm hσ' (fun i => d (C.l i)) hL
    funext γ
    rcases C.dart_cases γ with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h1, i, h2⟩ | h1
    · exact hR0 i
    · exact hL0 i
    · have h3 := hd γ
      unfold lin at h3
      have h4 := C.outSum_wt d i
      rw [hR0, hL0, add_zero] at h4
      rw [h2, hz, hr, ha, C.wt_off h1] at h3
      simp only [par] at h3
      rw [h4] at h3
      have h5 : ((2 * Real.sin (ϑ i) : ℝ) : ℂ) * (-I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.2 (hs i).ne') (neg_ne_zero.2 I_ne_zero)
      refine (mul_eq_zero.1 ?_).resolve_right h5
      simpa using h3
    · have h2 : G.tgt γ ∉ C.supp := fun h => by
        obtain ⟨i, hi⟩ := C.mem_supp.1 h; exact h1 i hi.symm
      have h3 := hd γ
      simpa [lin, zeta, par, h2] using h3
  · obtain ⟨i, rfl⟩ := C.mem_supp.1 hv
    rw [hz, Complex.im_ofReal_mul]
    simpa using hs i
  · obtain ⟨i, hi⟩ := C.mem_supp.1 hγ
    rcases C.dart_cases γ with ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨h1, k, h2⟩ | h1
    · rw [hm, sol_r]; exact im_exp_mul_I_pos (h0 k) (hπ k)
    · rw [hm, sol_l]; exact im_exp_mul_I_pos (h0 k) (hπ k)
    · rw [hm, C.sol_other _ _ _ h1 h2, mul_inv, ← Complex.ofReal_inv, Complex.im_ofReal_mul]
      have := inv_pos.2 (hs k)
      simpa using this
    · exact absurd hi.symm (h1 i)

/-- The values `2 cos ϑ` for the angles that are excluded. -/
noncomputable def badCos (N : ℕ) : Finset ℝ :=
  (Finset.range (N + 1) ×ˢ Finset.range (N + 1)).image fun q => 2 * Real.cos (q.1 * Real.pi / q.2)

theorem mem_badCos {N n : ℕ} {p : ℤ} {θ : ℝ} (h1 : 1 ≤ n) (h2 : n ≤ N) (h3 : n * θ = p * Real.pi) (h0 : 0 ≤ θ) (hπ : θ ≤ Real.pi) :
    2 * Real.cos θ ∈ badCos N := by
  have hn : (0 : ℝ) < n := Nat.cast_pos.2 h1
  have h4 : (0 : ℝ) ≤ p := nonneg_of_mul_nonneg_left (h3 ▸ mul_nonneg hn.le h0) Real.pi_pos
  have h5 : (p : ℝ) ≤ n := le_of_mul_le_mul_right (h3 ▸ mul_le_mul_of_nonneg_left hπ hn.le) Real.pi_pos
  have h4' : 0 ≤ p := by exact_mod_cast h4
  lift p to ℕ using h4'
  have h5' : p ≤ n := by exact_mod_cast h5
  refine Finset.mem_image.2 ⟨(p, n), Finset.mem_product.2 ⟨Finset.mem_range.2 (by simp only; omega), Finset.mem_range.2 (by simp only; omega)⟩, ?_⟩
  simp only
  congr 2
  rw [div_eq_iff hn.ne']
  push_cast at h3
  linarith

theorem exists_shift (N : ℕ) : ∃ s : ℝ, 0 < s ∧ s < 4 ∧ N * Real.arccos (1 - s / 2) < Real.pi ∧
    ∀ y ∈ badCos (N * N), ∀ y' ∈ badCos (N * N), s ≠ y - y' := by
  have h1 : Continuous fun s : ℝ => N * Real.arccos (1 - s / 2) := by
    have := Real.continuous_arccos; fun_prop
  have h2 := h1.tendsto 0
  simp only [zero_div, sub_zero, Real.arccos_one, mul_zero] at h2
  have h3 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 4 ∧ N * Real.arccos (1 - s / 2) < Real.pi :=
    (eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (by norm_num))).and
      (eventually_nhdsWithin_of_eventually_nhds (h2.eventually (gt_mem_nhds Real.pi_pos)))
  obtain ⟨ε, hε, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  obtain ⟨s, hs, hs'⟩ := ((Ioo_infinite (show (0 : ℝ) < ε from hε)).sdiff
    (Finset.finite_toSet (Finset.image₂ (fun y y' => y - y') (badCos (N * N)) (badCos (N * N))))).nonempty
  have h5 := h4 hs
  exact ⟨s, hs.1, h5.1, h5.2, fun y hy y' hy' h => hs' (Finset.mem_coe.2 (Finset.mem_image₂.2 ⟨y, hy, y', hy', h.symm⟩))⟩

/-- Two disjoint cycles have a certificate. -/
theorem exists_cert_two [Fintype V] (κ : ι → Bool) (hκ : ∀ i, κ (C.σ i) = κ i) (hκ1 : ∃ i, κ i = true) (hκ2 : ∃ i, κ i = false) :
    ∃ D a, (∀ e, 0 < a e) ∧ G.Cert C.supp D a := by
  classical
  set ℓ₁ := (Finset.univ.filter fun i => ¬ κ i = true).card with hℓ₁
  set ℓ₂ := (Finset.univ.filter fun i => κ i = true).card with hℓ₂
  have hN : ℓ₂ + ℓ₁ = Fintype.card ι := by
    rw [hℓ₁, hℓ₂, Finset.card_filter_add_card_filter_not, Finset.card_univ]
  have h1 : 1 ≤ ℓ₁ := by
    obtain ⟨i, hi⟩ := hκ2; exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
  have h2 : 1 ≤ ℓ₂ := by
    obtain ⟨i, hi⟩ := hκ1; exact Finset.card_pos.2 ⟨i, by simp [hi]⟩
  obtain ⟨s, hs0, hs4, hsπ, hsb⟩ := exists_shift (Fintype.card ι)
  set A : ℝ → ℝ := fun x => Real.arccos (-x / 2) with hA
  set B : ℝ → ℝ := fun x => Real.arccos (-(x - s) / 2) with hB
  set f : ℝ → ℝ := fun x => ℓ₂ * B x + ℓ₁ * A x with hf
  have hAc : Continuous A := by have := Real.continuous_arccos; fun_prop
  have hBc : Continuous B := by have := Real.continuous_arccos; fun_prop
  have hfc : Continuous f := by fun_prop
  have hAm : Monotone A := fun x y h => Real.arccos_le_arccos (by linarith)
  have hBm : Monotone B := fun x y h => Real.arccos_le_arccos (by linarith)
  have hfm : Monotone f := fun x y h => add_le_add (mul_le_mul_of_nonneg_left (hBm h) (Nat.cast_nonneg _))
    (mul_le_mul_of_nonneg_left (hAm h) (Nat.cast_nonneg _))
  have hπ := Real.pi_pos
  have hac := Real.arccos_nonneg (1 - s / 2)
  have hNr : (ℓ₂ : ℝ) + ℓ₁ = Fintype.card ι := by exact_mod_cast hN
  have h1r : (1 : ℝ) ≤ ℓ₁ := by exact_mod_cast h1
  have h2r : (1 : ℝ) ≤ ℓ₂ := by exact_mod_cast h2
  have hf1 : f (-2 + s) < Real.pi := by
    have h3 : f (-2 + s) = ℓ₁ * Real.arccos (1 - s / 2) := by
      simp only [hf, hA, hB]
      rw [show -(-2 + s - s) / 2 = (1 : ℝ) by ring, show -(-2 + s) / 2 = 1 - s / 2 by ring, Real.arccos_one]; ring
    rw [h3]; nlinarith
  have hf2 : (Fintype.card ι - 1) * Real.pi < f 2 := by
    have h3 : f 2 = ℓ₂ * (Real.pi - Real.arccos (1 - s / 2)) + ℓ₁ * Real.pi := by
      simp only [hf, hA, hB]
      rw [show -(2 - s) / 2 = -(1 - s / 2) by ring, show -(2 : ℝ) / 2 = -1 by ring, Real.arccos_neg, Real.arccos_neg_one]
    rw [h3, ← hNr]; nlinarith
  have hE (j : ℕ) : ∃ x : ℝ, 1 ≤ j → j < Fintype.card ι → x ∈ Ioo (-2 + s) 2 ∧ f x = j * Real.pi := by
    by_cases hj : 1 ≤ j ∧ j < Fintype.card ι
    swap
    · exact ⟨0, fun h3 h4 => absurd ⟨h3, h4⟩ hj⟩
    have h3 : (1 : ℝ) ≤ j := by exact_mod_cast hj.1
    have h4 : (j : ℝ) ≤ Fintype.card ι - 1 := by
      have : (j : ℝ) + 1 ≤ Fintype.card ι := by exact_mod_cast hj.2
      linarith
    have h5 : f (-2 + s) < j * Real.pi := by nlinarith
    have h6 : j * Real.pi < f 2 := by nlinarith
    obtain ⟨x, hx, hx'⟩ := intermediate_value_Ioo (by linarith : -2 + s ≤ 2) hfc.continuousOn ⟨h5, h6⟩
    exact ⟨x, fun _ _ => ⟨hx, hx'⟩⟩
  choose En hEn using hE
  set D : V → ℝ := fun v => if ∃ i, κ i = true ∧ C.c i = v then s else 0 with hD
  have hDc (i : ι) : D (C.c i) = if κ i = true then s else 0 := by
    have h3 : (∃ k, κ k = true ∧ C.c k = C.c i) ↔ κ i = true :=
      ⟨fun ⟨k, hk, h⟩ => C.c_inj h ▸ hk, fun h => ⟨i, h, rfl⟩⟩
    simp only [hD, h3]
  have hcert : G.Cert C.supp D C.wt := by
    refine ⟨En, fun j hj1 hj2 => ?_, fun j hj1 hj2 => ?_⟩
    · rw [card_supp] at hj2
      obtain ⟨⟨hx1, hx2⟩, hfx⟩ := hEn j hj1 hj2
      set x := En j with hx
      set ϑ : ι → ℝ := fun i => if κ i = true then B x else A x with hϑ
      have hσ (i : ι) : ϑ (C.σ i) = ϑ i := by simp only [hϑ, hκ]
      have hA0 : 0 < A x := Real.arccos_pos.2 (by linarith)
      have hB0 : 0 < B x := Real.arccos_pos.2 (by linarith)
      have hAπ : A x < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by have := Real.arccos_eq_pi.1 h; linarith
      have hBπ : B x < Real.pi := lt_of_le_of_ne (Real.arccos_le_pi _) fun h => by have := Real.arccos_eq_pi.1 h; linarith
      have hcA : 2 * Real.cos (A x) = -x := by rw [hA, Real.cos_arccos (by linarith) (by linarith)]; ring
      have hcB : 2 * Real.cos (B x) = -(x - s) := by rw [hB, Real.cos_arccos (by linarith) (by linarith)]; ring
      have h0 (i : ι) : 0 < ϑ i := by simp only [hϑ]; split <;> assumption
      have hπ' (i : ι) : ϑ i < Real.pi := by simp only [hϑ]; split <;> assumption
      have hDx (i : ι) : (D (C.c i) : ℂ) - x = 2 * Real.cos (ϑ i) := by
        have h3 : D (C.c i) - x = 2 * Real.cos (ϑ i) := by
          rw [hDc]; simp only [hϑ]; split
          · rw [hcB]; ring
          · rw [hcA]; ring
        exact_mod_cast h3
      have hsum : ∑ i, ϑ i = j * Real.pi := by
        rw [← hfx, hf, hϑ, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
      have hbad : ¬ (2 * Real.cos (A x) ∈ badCos (Fintype.card ι * Fintype.card ι) ∧
          2 * Real.cos (B x) ∈ badCos (Fintype.card ι * Fintype.card ι)) := fun ⟨h3, h4⟩ =>
        hsb _ h4 _ h3 (by rw [hcA, hcB]; ring)
      have hfx' : (ℓ₂ : ℝ) * B x + ℓ₁ * A x = j * Real.pi := hfx
      refine ⟨_, C.cond_exp hσ h0 hπ' hDx fun i n hn1 hn2 p hp => hbad ?_, by rw [C.phase_exp hσ h0 hπ' hDx, hsum]⟩
      have hn3 : n ≤ Fintype.card ι * Fintype.card ι := hn2.trans (Nat.le_mul_of_pos_left _ (by omega))
      by_cases hk : κ i = true
      · rw [show ϑ i = B x from ite_eq_left hk] at hp
        refine ⟨mem_badCos (n := n * ℓ₁) (p := n * j - ℓ₂ * p) (Nat.mul_pos hn1 h1) (Nat.mul_le_mul hn2 (by omega)) ?_ hA0.le hAπ.le,
          mem_badCos hn1 hn3 hp hB0.le hBπ.le⟩
        push_cast; linear_combination (n : ℝ) * hfx' - (ℓ₂ : ℝ) * hp
      · rw [show ϑ i = A x from ite_eq_right hk] at hp
        refine ⟨mem_badCos hn1 hn3 hp hA0.le hAπ.le,
          mem_badCos (n := n * ℓ₂) (p := n * j - ℓ₁ * p) (Nat.mul_pos hn1 h2) (Nat.mul_le_mul hn2 (by omega)) ?_ hB0.le hBπ.le⟩
        push_cast; linear_combination (n : ℝ) * hfx' - (ℓ₁ : ℝ) * hp
    · rw [card_supp] at hj2
      obtain ⟨-, h3⟩ := hEn j (by omega) hj2
      obtain ⟨-, h4⟩ := hEn 1 le_rfl (by omega)
      by_contra h5
      have h6 := hfm (not_lt.1 h5)
      rw [h3, h4] at h6
      have h7 : (2 : ℝ) ≤ j := by exact_mod_cast hj1
      push_cast at h6
      nlinarith
  obtain ⟨i, -⟩ := hκ1
  exact hcert.exists_pos ⟨C.c i, C.c_mem i⟩ C.wt_nonneg

end Multigraph.CycleIn

end JacobiGaps
