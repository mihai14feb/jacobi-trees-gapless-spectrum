import JacobiGaps.ChordCond
import JacobiGaps.Chord
import JacobiGaps.Transfer
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar

/-!
# A cycle with chords has a certificate

The condition on the chords: for every `j ≠ 0` and every `x` some chord `(a, b)` has `j * a ≠ j * x` and `j * b ≠ j * x`.
-/

open Complex Finset
open scoped ComplexConjugate

namespace JacobiGaps.Multigraph.CycleIn

variable {V E : Type*} {G : Multigraph V E} {ℓ : ℕ} [NeZero ℓ] (C : G.CycleIn (ZMod ℓ))

/-- The condition on the chords. -/
def Star : Prop := ∀ j x : ZMod ℓ, j ≠ 0 → ∃ e a b, ¬ C.On e ∧ G.fst e = C.c a ∧ G.snd e = C.c b ∧ j * a ≠ j * x ∧ j * b ≠ j * x

open Classical in
/-- Weight one on all chords. -/
noncomputable def bw (e : E) : ℝ := if ¬ C.On e ∧ (∃ i, C.c i = G.fst e) ∧ ∃ i, C.c i = G.snd e then 1 else 0

/-- The roots of unity on the cycle. -/
noncomputable def om (j : ℕ) (x : ZMod ℓ) : ℂ := ZMod.stdAddChar ((j : ZMod ℓ) * x)

theorem om_conj (j : ℕ) (x : ZMod ℓ) : om j x * conj (om j x) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, om, AddChar.norm_apply]; simp

theorem om_succ (j : ℕ) (x : ZMod ℓ) : om j (x + 1) = exp ((Real.pi * j / ℓ : ℝ) * I) ^ 2 * om j x := by
  have h1 : (ZMod.stdAddChar (j : ZMod ℓ) : ℂ) = exp ((Real.pi * j / ℓ : ℝ) * I) ^ 2 := by
    have := ZMod.stdAddChar_coe (N := ℓ) (j : ℤ)
    rw [Int.cast_natCast] at this
    rw [this, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [om, mul_add, mul_one, AddChar.map_add_eq_mul, h1, om]; ring

variable [Fintype E]

omit [Fintype E] in
theorem single_succ (hσ : ∀ x, C.σ x = x + 1) : Single C.σ 0 := by
  intro x
  refine ⟨x.val, ?_⟩
  have h (n : ℕ) : (C.σ ^ n) 0 = n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ih, hσ]; push_cast; ring
  rw [h, ZMod.natCast_zmod_val]

/-- The data for the label `j`. -/
theorem exists_data (hσ : ∀ x, C.σ x = x + 1) (hs : C.Star) {j : ℕ} (hj : 1 ≤ j) (hjℓ : j < ℓ) :
    ∃ T : ChordData C 0, T.b = C.bw ∧ T.u = exp ((Real.pi * j / ℓ : ℝ) * I) ∧ ∃ α : ℂ, α ≠ 0 ∧ ∀ x, 0 < (T.p x / α).re := by
  classical
  have hℓ : (0 : ℝ) < ℓ := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne ℓ))
  have hj0 : (j : ZMod ℓ) ≠ 0 := fun h => by
    have := (ZMod.natCast_eq_zero_iff j ℓ).1 h
    exact absurd (Nat.le_of_dvd hj this) (by omega)
  have hinj : Function.Injective (ZMod.stdAddChar : AddChar (ZMod ℓ) ℂ) := ZMod.injective_stdAddChar
  set ϑ : ℝ := Real.pi * j / ℓ with hϑ
  have hj' : (0 : ℝ) < j := by exact_mod_cast hj
  have h0 : 0 < ϑ := by positivity
  have hπ : ϑ < Real.pi := by
    rw [hϑ, div_lt_iff₀ hℓ]
    exact mul_lt_mul_of_pos_left (by exact_mod_cast hjℓ) Real.pi_pos
  have hb0 (e : E) : 0 ≤ C.bw e := by unfold bw; split <;> norm_num
  have hch (x : ZMod ℓ) : ∃ e, 0 < C.bw e ∧ om j (C.idx (G.fst e)) ≠ om j x ∧ om j (C.idx (G.snd e)) ≠ om j x := by
    obtain ⟨e, a, b, h1, h2, h3, h4, h5⟩ := hs j x hj0
    refine ⟨e, ?_, ?_, ?_⟩
    · rw [bw, ite_eq_left ⟨h1, ⟨a, h2.symm⟩, ⟨b, h3.symm⟩⟩]; exact one_pos
    · rw [h2, C.idx_c]; exact fun h => h4 (hinj h)
    · rw [h3, C.idx_c]; exact fun h => h5 (hinj h)
  obtain ⟨α, β, h1, h2⟩ := exists_crit (om_conj j) hb0 hch
  have h1' : α * conj α - β * conj β = 1 := by rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h1
  have hα : α ≠ 0 := fun h => by
    rw [h, map_zero] at h1; linarith [Complex.normSq_nonneg β]
  have hβα : ‖β / α‖ < 1 := by
    rw [norm_div, div_lt_one (norm_pos_iff.2 hα)]
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]; linarith
  have hre (x : ZMod ℓ) : 0 < (circ (om j) α β x / α).re := by
    have h3 : circ (om j) α β x / α = 1 + β / α * conj (om j x) := by unfold circ; field_simp
    have h4 : ‖β / α * conj (om j x)‖ < 1 := by
      rw [norm_mul, RCLike.norm_conj, om, AddChar.norm_apply, mul_one]; exact hβα
    have h5 := (abs_le.1 (Complex.abs_re_le_norm (β / α * conj (om j x)))).1
    rw [h3, Complex.add_re, Complex.one_re]; linarith
  have hp0 (x : ZMod ℓ) : circ (om j) α β x ≠ 0 := fun h => by
    have := hre x; rw [h, zero_div, Complex.zero_re] at this; exact lt_irrefl _ this
  have hω0 (x : ZMod ℓ) : om j x ≠ 0 := left_ne_zero_of_mul_eq_one (om_conj j x)
  have huv : exp ((ϑ : ℂ) * I) * exp (-((ϑ : ℂ) * I)) = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hv : conj (exp ((ϑ : ℂ) * I)) = exp (-((ϑ : ℂ) * I)) := by rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  have hsub : exp ((ϑ : ℂ) * I) - exp (-((ϑ : ℂ) * I)) = 2 * I * Real.sin ϑ := by
    rw [← hv, Complex.sub_conj, Complex.exp_ofReal_mul_I_im]; push_cast; ring
  have hωσ (x : ZMod ℓ) : om j (C.σ x) = exp ((ϑ : ℂ) * I) ^ 2 * om j x := by rw [hσ]; exact om_succ j x
  set u := exp ((ϑ : ℂ) * I) with hu
  set v := exp (-((ϑ : ℂ) * I)) with hv'
  have hc1 (x : ZMod ℓ) : conj (om j (C.σ x)) = v ^ 2 * conj (om j x) := by rw [hωσ, map_mul, map_pow, hv]
  have hc2 (x : ZMod ℓ) : conj (om j (C.σ.symm x)) = u ^ 2 * conj (om j x) := by
    have h3 := hc1 (C.σ.symm x)
    rw [Equiv.apply_symm_apply] at h3
    rw [h3]; linear_combination -(u * v + 1) * conj (om j (C.σ.symm x)) * huv
  have hc3 (x : ZMod ℓ) : om j (C.σ.symm x) = v ^ 2 * om j x := by
    have := congrArg conj (hc2 x)
    rwa [conj_conj, map_mul, conj_conj, map_pow, hv] at this
  have hvc : conj v = u := by rw [← hv, conj_conj]
  refine ⟨{ u := u, v := v, ω := om j, p := circ (om j) α β, s := Real.sin ϑ, b := C.bw, huv := huv, hv := hv, hω := om_conj j, hωσ := hωσ,
            hs := Real.sin_pos_of_pos_of_lt_pi h0 hπ, hp := ?_, hw := ?_, hb0 := hb0, hb1 := ?_, hb2 := ?_, single := C.single_succ hσ,
            crit := h2, nondeg := ?_ }, rfl, rfl, α, hα, hre⟩
  · intro x
    simp only [circ, hc1, hc2]
    linear_combination -(u * v + 1) * β * conj (om j x) * huv
  · intro x
    simp only [circ, map_add, map_mul, map_pow, conj_conj, hc3, hvc, hv]
    have e1 : u * v ^ 2 = v := by linear_combination v * huv
    have e2 : v * u ^ 2 = u := by linear_combination u * huv
    linear_combination hsub + (u - v) * h1' + (α * conj β * om j x + β * conj β * om j x * conj (om j x)) * e1 -
      (β * conj α * conj (om j x) + β * conj β * om j x * conj (om j x)) * e2 - (u - v) * β * conj β * om_conj j x
  · intro e he
    rw [bw, ite_eq_right fun h => h.1 he]
  · intro e he
    by_contra h
    exact he (by rw [bw, ite_eq_right fun h3 => h h3.2])
  · refine crit_nondeg (ω := om j) (P := fun x => om j x * circ (om j) α β x ^ 2) hb0 (fun x => mul_ne_zero (hω0 x) (pow_ne_zero _ (hp0 x)))
      (fun x y r hr h => circ_ray (om_conj j) h1 hr h) hch

variable [Fintype V] [DecidableEq V] [DecidableEq E]

/-- A cycle with chords that satisfy the condition has a certificate. -/
theorem exists_cert_chords (hℓ : 2 ≤ ℓ) (hσ : ∀ x, C.σ x = x + 1) (hs : C.Star) :
    ∃ D a, (∀ e, 0 < a e) ∧ G.Cert C.supp D a := by
  classical
  have hℓ0 : (0 : ℝ) < ℓ := by exact_mod_cast (by omega : 0 < ℓ)
  have hcard : C.supp.card = ℓ := by rw [C.card_supp, ZMod.card]
  -- the distance between the first energy and the others
  set ε := (Real.cos (Real.pi * 1 / ℓ) - Real.cos (Real.pi * 2 / ℓ)) / 2 with hε
  have hε0 : 0 < ε := by
    have h1 : Real.pi * 1 / ℓ < Real.pi * 2 / ℓ := by
      refine div_lt_div_of_pos_right ?_ hℓ0; linarith [Real.pi_pos]
    have h2 : Real.pi * 2 / ℓ ≤ Real.pi := by
      rw [div_le_iff₀ hℓ0]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hℓ) Real.pi_pos.le
    have := Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) h2 h1
    rw [hε]; linarith
  have h1 (j : ℕ) : ∃ c₀ > 0, 1 ≤ j → j < ℓ → ∀ c, 0 < c → c < c₀ → ∃ E₀ m, |E₀ + 2 * Real.cos (Real.pi * j / ℓ)| ≤ ε / 2 ∧
      G.Cond C.supp 0 (fun e => C.wt e + c * C.bw e) E₀ m ∧ G.phase (par C.supp 0 (fun e => C.wt e + c * C.bw e) E₀) m = j * Real.pi := by
    by_cases hj : 1 ≤ j ∧ j < ℓ
    swap
    · exact ⟨1, one_pos, fun h h' => absurd ⟨h, h'⟩ hj⟩
    obtain ⟨T, hTb, hTu, α, hα, hre⟩ := C.exists_data hσ hs hj.1 hj.2
    have hj' : (0 : ℝ) < j := by exact_mod_cast hj.1
    have hπ : Real.pi * j / ℓ < Real.pi := by
      rw [div_lt_iff₀ hℓ0]
      exact mul_lt_mul_of_pos_left (by exact_mod_cast hj.2) Real.pi_pos
    obtain ⟨c₀, hc₀, h2⟩ := T.exists_cond (φ₀ := j * Real.pi) (fun m hm => by
      rw [hm.phase, T.sum_arg (by positivity) hπ hTu hα hre, ZMod.card]; field_simp) (half_pos hε0)
    refine ⟨c₀, hc₀, fun _ _ c hc hc' => ?_⟩
    obtain ⟨E₀, m, h3, h4, h5⟩ := h2 c hc hc'
    have h6 : T.aw c = fun e => C.wt e + c * C.bw e := by funext e; rw [ChordData.aw, hTb]
    rw [h6] at h4 h5
    rw [hTu, Complex.exp_ofReal_mul_I_re] at h3
    exact ⟨E₀, m, h3, h4, h5⟩
  choose c₀ hc₀ h2 using h1
  obtain ⟨c, hc, hc'⟩ : ∃ c > 0, ∀ j ∈ Finset.range ℓ, c < c₀ j := by
    refine ⟨(Finset.range ℓ).inf' ⟨0, Finset.mem_range.2 (by omega)⟩ c₀ / 2, half_pos ((Finset.lt_inf'_iff _).2 fun j _ => hc₀ j), fun j hj => ?_⟩
    have h3 := Finset.inf'_le c₀ hj
    have h4 : 0 < (Finset.range ℓ).inf' ⟨0, Finset.mem_range.2 (by omega)⟩ c₀ := (Finset.lt_inf'_iff _).2 fun j _ => hc₀ j
    linarith
  have h3 (j : ℕ) : ∃ E₀ : ℝ, 1 ≤ j → j < ℓ → |E₀ + 2 * Real.cos (Real.pi * j / ℓ)| ≤ ε / 2 ∧ ∃ m,
      G.Cond C.supp 0 (fun e => C.wt e + c * C.bw e) E₀ m ∧ G.phase (par C.supp 0 (fun e => C.wt e + c * C.bw e) E₀) m = j * Real.pi := by
    by_cases hj : 1 ≤ j ∧ j < ℓ
    · obtain ⟨E₀, m, h4, h5⟩ := h2 j hj.1 hj.2 c hc (hc' j (Finset.mem_range.2 hj.2))
      exact ⟨E₀, fun _ _ => ⟨h4, m, h5⟩⟩
    · exact ⟨0, fun h h' => absurd ⟨h, h'⟩ hj⟩
  choose En hEn using h3
  have hcert : G.Cert C.supp 0 fun e => C.wt e + c * C.bw e := by
    refine ⟨En, fun j hj1 hj2 => (hEn j hj1 (hcard ▸ hj2)).2, fun j hj1 hj2 => ?_⟩
    rw [hcard] at hj2
    have h4 := abs_le.1 (hEn j (by omega) hj2).1
    have h5 := abs_le.1 (hEn 1 le_rfl (by omega)).1
    have h6 : Real.cos (Real.pi * j / ℓ) ≤ Real.cos (Real.pi * 2 / ℓ) := by
      have h7 : (2 : ℝ) ≤ j := by exact_mod_cast hj1
      refine Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) ?_ ?_
      · rw [div_le_iff₀ hℓ0]
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast hj2.le) Real.pi_pos.le
      · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h7 Real.pi_pos.le) hℓ0.le
    push_cast at h5
    linarith [h4.1, h5.2]
  refine hcert.exists_pos ⟨C.c 0, C.c_mem 0⟩ fun e => add_nonneg (C.wt_nonneg e) (mul_nonneg hc.le ?_)
  unfold bw; split <;> norm_num

end JacobiGaps.Multigraph.CycleIn
