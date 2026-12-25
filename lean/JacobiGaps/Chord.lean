import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# The function of the chords

`ω x` are points on the unit circle. For `|α|² - |β|² = 1` we put `p x = α + β * conj (ω x)`. The function `∑ w * |p a|² * |p b|²` over the chords
`(a, b)` has a minimum if for every point `ω x` some chord has no end there. We prove that the minimum is a critical point and that it is not
degenerate.
-/

open Complex Filter Topology
open scoped ComplexConjugate

namespace JacobiGaps

variable {I K : Type*} [Fintype K]

/-- The values at the points of the circle. -/
noncomputable def circ (ω : I → ℂ) (α β : ℂ) (x : I) : ℂ := α + β * conj (ω x)

theorem circ_mul {ω : I → ℂ} (hω : ∀ x, ω x * conj (ω x) = 1) (α β : ℂ) (x : I) : ω x * circ ω α β x = α * ω x + β := by
  unfold circ; linear_combination β * hω x

theorem norm_circ {ω : I → ℂ} (hω : ∀ x, ω x * conj (ω x) = 1) (α β : ℂ) (x : I) : ‖circ ω α β x‖ = ‖α * ω x + β‖ := by
  have h1 : ‖ω x‖ = 1 := by
    have h2 := congrArg norm (hω x)
    rw [norm_mul, RCLike.norm_conj, norm_one, ← sq] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  rw [← circ_mul hω, norm_mul, h1, one_mul]

/-- The function of the chords. -/
noncomputable def chordSum (ω : I → ℂ) (w : K → ℝ) (a b : K → I) (α β : ℂ) : ℝ :=
  ∑ k, w k * (normSq (circ ω α β (a k)) * normSq (circ ω α β (b k)))

variable [Finite I] {ω : I → ℂ} {w : K → ℝ} {a b : K → I}

theorem chordSum_coercive (hω : ∀ x, ω x * conj (ω x) = 1) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ x, ∃ k, 0 < w k ∧ ω (a k) ≠ ω x ∧ ω (b k) ≠ ω x) [Nonempty I] :
    ∃ δ > 0, ∀ α β : ℂ, δ * ‖α‖ ^ 4 ≤ chordSum ω w a b α β := by
  classical
  cases nonempty_fintype I
  have h1 : ∃ η > 0, ∀ x y, ω x ≠ ω y → η ≤ ‖ω x - ω y‖ := by
    refine ⟨Finset.univ.inf' ⟨(Classical.arbitrary I, Classical.arbitrary I), Finset.mem_univ _⟩
      fun q : I × I => if ω q.1 = ω q.2 then 1 else ‖ω q.1 - ω q.2‖, ?_, fun x y hxy => ?_⟩
    · refine (Finset.lt_inf'_iff _).2 fun q _ => ?_
      split
      · exact one_pos
      · next h2 => exact norm_pos_iff.2 (sub_ne_zero.2 h2)
    · have := Finset.inf'_le (fun q : I × I => if ω q.1 = ω q.2 then 1 else ‖ω q.1 - ω q.2‖) (Finset.mem_univ (x, y))
      simpa only [ite_eq_right hxy] using this
  obtain ⟨η, hη, h1⟩ := h1
  choose k hk1 hk2 hk3 using h
  have h2 : ∃ w₀ > 0, ∀ x, w₀ ≤ w (k x) :=
    ⟨Finset.univ.inf' ⟨Classical.arbitrary I, Finset.mem_univ _⟩ fun x => w (k x), (Finset.lt_inf'_iff _).2 fun x _ => hk1 x,
      fun x => Finset.inf'_le _ (Finset.mem_univ x)⟩
  obtain ⟨w₀, hw₀, h2⟩ := h2
  refine ⟨w₀ * (η / 2) ^ 4, by positivity, fun α β => ?_⟩
  obtain ⟨x, -, hx⟩ := Finset.exists_min_image Finset.univ (fun x => ‖α * ω x + β‖) ⟨Classical.arbitrary I, Finset.mem_univ _⟩
  have h3 (y : I) (hy : ω y ≠ ω x) : (η / 2 * ‖α‖) ^ 2 ≤ normSq (circ ω α β y) := by
    rw [Complex.normSq_eq_norm_sq, norm_circ hω]
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have h4 : ‖α‖ * ‖ω y - ω x‖ ≤ ‖α * ω y + β‖ + ‖α * ω x + β‖ := by
      rw [← norm_mul, show α * (ω y - ω x) = (α * ω y + β) - (α * ω x + β) by ring]
      exact norm_sub_le _ _
    have h5 := hx y (Finset.mem_univ y)
    have h6 := mul_le_mul_of_nonneg_left (h1 y x hy) (norm_nonneg α)
    linarith
  have h4 := h3 _ (hk2 x)
  have h5 := h3 _ (hk3 x)
  calc w₀ * (η / 2) ^ 4 * ‖α‖ ^ 4 = w₀ * ((η / 2 * ‖α‖) ^ 2 * (η / 2 * ‖α‖) ^ 2) := by ring
    _ ≤ w (k x) * (normSq (circ ω α β (a (k x))) * normSq (circ ω α β (b (k x)))) :=
        mul_le_mul (h2 x) (mul_le_mul h4 h5 (by positivity) (normSq_nonneg _)) (by positivity) (hw _)
    _ ≤ _ := Finset.single_le_sum (f := fun k => w k * (normSq (circ ω α β (a k)) * normSq (circ ω α β (b k))))
        (fun k _ => mul_nonneg (hw k) (mul_nonneg (normSq_nonneg _) (normSq_nonneg _))) (Finset.mem_univ _)

theorem exists_min (hω : ∀ x, ω x * conj (ω x) = 1) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ x, ∃ k, 0 < w k ∧ ω (a k) ≠ ω x ∧ ω (b k) ≠ ω x) [Nonempty I] :
    ∃ α β : ℂ, normSq α - normSq β = 1 ∧ ∀ α' β' : ℂ, normSq α' - normSq β' = 1 → chordSum ω w a b α β ≤ chordSum ω w a b α' β' := by
  obtain ⟨δ, hδ, h1⟩ := chordSum_coercive hω hw h
  have hc : Continuous fun q : ℂ × ℂ => chordSum ω w a b q.1 q.2 := by
    unfold chordSum circ
    refine continuous_finsetSum _ fun k _ => ?_
    refine continuous_const.mul ((Complex.continuous_normSq.comp ?_).mul (Complex.continuous_normSq.comp ?_)) <;> fun_prop
  set c₀ := chordSum ω w a b 1 0 with hc₀
  have hcl : IsClosed {q : ℂ × ℂ | normSq q.1 - normSq q.2 = 1 ∧ δ * ‖q.1‖ ^ 4 ≤ c₀} := by
    refine IsClosed.inter (s₁ := {q : ℂ × ℂ | normSq q.1 - normSq q.2 = 1}) (s₂ := {q : ℂ × ℂ | δ * ‖q.1‖ ^ 4 ≤ c₀})
      (isClosed_eq ?_ continuous_const) (isClosed_le ?_ continuous_const)
    · exact (Complex.continuous_normSq.comp continuous_fst).sub (Complex.continuous_normSq.comp continuous_snd)
    · fun_prop
  have hbd : Bornology.IsBounded {q : ℂ × ℂ | normSq q.1 - normSq q.2 = 1 ∧ δ * ‖q.1‖ ^ 4 ≤ c₀} := by
    refine (Metric.isBounded_closedBall (x := (0 : ℂ × ℂ)) (r := 1 + c₀ / δ)).subset fun q hq => ?_
    obtain ⟨h2, h3⟩ := hq
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at h2
    have h4 : ‖q.1‖ ^ 4 ≤ c₀ / δ := (le_div_iff₀ hδ).2 (by linarith)
    have h5 : ‖q.1‖ ≤ 1 + c₀ / δ := by
      by_contra h6
      have h7 : 1 ≤ ‖q.1‖ := by nlinarith [norm_nonneg q.1, norm_nonneg q.2, sq_nonneg ‖q.2‖]
      have h8 : ‖q.1‖ ≤ ‖q.1‖ ^ 4 := le_self_pow₀ h7 (by norm_num)
      linarith
    have h6 : ‖q.2‖ ≤ ‖q.1‖ := by
      refine le_of_sq_le_sq ?_ (norm_nonneg _); linarith
    rw [mem_closedBall_zero_iff, Prod.norm_def]
    exact max_le h5 (h6.trans h5)
  have h2 := h1 1 0
  obtain ⟨q, hq, hq'⟩ := (Metric.isCompact_of_isClosed_isBounded hcl hbd).exists_isMinOn ⟨(1, 0), by simp, h2⟩ hc.continuousOn
  refine ⟨q.1, q.2, hq.1, fun α' β' h3 => ?_⟩
  have h4 : chordSum ω w a b q.1 q.2 ≤ c₀ := hq' (show ((1, 0) : ℂ × ℂ) ∈ _ from ⟨by simp, h2⟩)
  by_cases h5 : δ * ‖α'‖ ^ 4 ≤ c₀
  · exact hq' (show ((α', β') : ℂ × ℂ) ∈ _ from ⟨h3, h5⟩)
  · exact h4.trans ((not_le.1 h5).le.trans (h1 α' β'))

omit [Finite I] in
theorem normSq_circ_line (hω : ∀ x, ω x * conj (ω x) = 1) (α β z : ℂ) (t : ℝ) (x : I) :
    normSq (circ ω (α + t * (z * conj β)) (β + t * (z * conj α)) x) =
      normSq (circ ω α β x) + t * (2 * (conj z * (ω x * circ ω α β x ^ 2)).re) + t ^ 2 * (normSq z * normSq (circ ω α β x)) := by
  have h1 : circ ω (α + t * (z * conj β)) (β + t * (z * conj α)) x = circ ω α β x + t * (z * (conj (ω x) * conj (circ ω α β x))) := by
    simp only [circ, map_add, map_mul, conj_conj]
    linear_combination -(t * z * conj β) * hω x
  have h2 : ((normSq (circ ω (α + t * (z * conj β)) (β + t * (z * conj α)) x) : ℝ) : ℂ) =
      ((normSq (circ ω α β x) + t * (2 * (conj z * (ω x * circ ω α β x ^ 2)).re) + t ^ 2 * (normSq z * normSq (circ ω α β x)) : ℝ) : ℂ) := by
    rw [h1]
    have h3 := Complex.add_conj (conj z * (ω x * circ ω α β x ^ 2))
    push_cast at h3 ⊢
    rw [← h3]
    simp only [← Complex.mul_conj, map_add, map_mul, map_pow, conj_conj, conj_ofReal]
    linear_combination (t ^ 2 * z * conj z * circ ω α β x * conj (circ ω α β x)) * hω x
  exact_mod_cast h2

/-- There is a critical point. -/
theorem exists_crit (hω : ∀ x, ω x * conj (ω x) = 1) (hw : ∀ k, 0 ≤ w k)
    (h : ∀ x, ∃ k, 0 < w k ∧ ω (a k) ≠ ω x ∧ ω (b k) ≠ ω x) [Nonempty I] :
    ∃ α β : ℂ, normSq α - normSq β = 1 ∧
      ∑ k, (w k : ℂ) * (ω (a k) * circ ω α β (a k) ^ 2 * normSq (circ ω α β (b k)) +
        ω (b k) * circ ω α β (b k) ^ 2 * normSq (circ ω α β (a k))) = 0 := by
  obtain ⟨α, β, h1, h2⟩ := exists_min hω hw h
  refine ⟨α, β, h1, ?_⟩
  set S := ∑ k, (w k : ℂ) * (ω (a k) * circ ω α β (a k) ^ 2 * normSq (circ ω α β (b k)) +
        ω (b k) * circ ω α β (b k) ^ 2 * normSq (circ ω α β (a k))) with hS
  set f : ℝ → ℝ := fun t => chordSum ω w a b (α + t * (S * conj β)) (β + t * (S * conj α)) -
    chordSum ω w a b α β * (1 - t ^ 2 * normSq S) ^ 2 with hf
  have h3 : HasDerivAt f (2 * normSq S) 0 := by
    have h4 : f = fun t => ∑ k, w k * ((normSq (circ ω α β (a k)) + t * (2 * (conj S * (ω (a k) * circ ω α β (a k) ^ 2)).re) +
        t ^ 2 * (normSq S * normSq (circ ω α β (a k)))) * (normSq (circ ω α β (b k)) +
        t * (2 * (conj S * (ω (b k) * circ ω α β (b k) ^ 2)).re) + t ^ 2 * (normSq S * normSq (circ ω α β (b k))))) -
        chordSum ω w a b α β * (1 - t ^ 2 * normSq S) ^ 2 := by
      funext t
      simp only [hf, chordSum, normSq_circ_line hω]
    have hl (x y z : ℝ) : HasDerivAt (fun t : ℝ => x + t * y + t ^ 2 * z) y 0 := by
      have := (((hasDerivAt_id (0 : ℝ)).mul_const y).const_add x).add (((hasDerivAt_id (0 : ℝ)).pow 2).mul_const z)
      refine (this.congr_deriv (by simp)).congr_of_eventuallyEq (Eventually.of_forall fun t => ?_)
      simp
    have h5 : HasDerivAt (fun t : ℝ => chordSum ω w a b α β * (1 - t ^ 2 * normSq S) ^ 2) 0 0 := by
      have := ((((((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (normSq S)).const_sub 1).pow 2)).const_mul (chordSum ω w a b α β)
      simpa using this
    rw [h4]
    refine ((HasDerivAt.fun_sum fun k _ => ((hl _ _ _).mul (hl _ _ _)).const_mul (w k)).sub h5).congr_deriv ?_
    have h6 : (normSq S : ℂ) = conj S * S := by rw [mul_comm, Complex.mul_conj]
    have h7 : normSq S = (conj S * S).re := by rw [← h6, Complex.ofReal_re]
    rw [sub_zero, h7, hS, Finset.mul_sum, Complex.re_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← hS]
    have h8 : (conj S * ((w k : ℂ) * (ω (a k) * circ ω α β (a k) ^ 2 * normSq (circ ω α β (b k)) +
        ω (b k) * circ ω α β (b k) ^ 2 * normSq (circ ω α β (a k))))) =
        ((w k * normSq (circ ω α β (b k)) : ℝ) : ℂ) * (conj S * (ω (a k) * circ ω α β (a k) ^ 2)) +
        ((w k * normSq (circ ω α β (a k)) : ℝ) : ℂ) * (conj S * (ω (b k) * circ ω α β (b k) ^ 2)) := by push_cast; ring
    rw [h8, Complex.add_re, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    ring
  have h4 : IsLocalMin f 0 := by
    have h5 : ∀ᶠ t : ℝ in 𝓝 0, 0 < 1 - t ^ 2 * normSq S := by
      have h6 : Continuous fun t : ℝ => 1 - t ^ 2 * normSq S := by fun_prop
      exact h6.continuousAt.eventually (lt_mem_nhds (by simp))
    filter_upwards [h5] with t ht
    have h0 : f 0 = 0 := by simp [hf]
    rw [h0]
    set r := Real.sqrt (1 - t ^ 2 * normSq S) with hr
    have hr0 : 0 < r := Real.sqrt_pos.2 ht
    have hr2 : r ^ 2 = 1 - t ^ 2 * normSq S := Real.sq_sqrt ht.le
    have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
    have h6 : normSq (α + t * (S * conj β)) - normSq (β + t * (S * conj α)) = r ^ 2 := by
      have h7 : ((normSq (α + t * (S * conj β)) - normSq (β + t * (S * conj α)) : ℝ) : ℂ) =
          (((normSq α - normSq β) * (1 - t ^ 2 * normSq S) : ℝ) : ℂ) := by
        push_cast
        simp only [← Complex.mul_conj, map_add, map_mul, conj_conj, conj_ofReal]
        ring
      have h8 : normSq (α + t * (S * conj β)) - normSq (β + t * (S * conj α)) = (normSq α - normSq β) * (1 - t ^ 2 * normSq S) := by
        exact_mod_cast h7
      rw [h8, h1, hr2, one_mul]
    have h7 := h2 ((α + t * (S * conj β)) / r) ((β + t * (S * conj α)) / r) (by
      rw [map_div₀, map_div₀, Complex.normSq_ofReal, ← sub_div, h6]
      field_simp)
    have h8 : chordSum ω w a b ((α + t * (S * conj β)) / r) ((β + t * (S * conj α)) / r) * r ^ 4 =
        chordSum ω w a b (α + t * (S * conj β)) (β + t * (S * conj α)) := by
      have h9 (x : I) : normSq (circ ω ((α + t * (S * conj β)) / r) ((β + t * (S * conj α)) / r) x) =
          normSq (circ ω (α + t * (S * conj β)) (β + t * (S * conj α)) x) / r ^ 2 := by
        rw [show circ ω ((α + t * (S * conj β)) / r) ((β + t * (S * conj α)) / r) x =
          circ ω (α + t * (S * conj β)) (β + t * (S * conj α)) x / r by unfold circ; ring, map_div₀, Complex.normSq_ofReal, sq]
      simp only [chordSum, h9, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => ?_
      field_simp
    have h9 := mul_le_mul_of_nonneg_right h7 (by positivity : 0 ≤ r ^ 4)
    rw [h8] at h9
    simp only [hf]
    rw [← hr2]
    linarith [show (r ^ 2) ^ 2 = r ^ 4 by ring]
  have h5 := h4.hasDerivAt_eq_zero h3
  exact Complex.normSq_eq_zero.1 (by linarith)

omit [Fintype K] [Finite I] in
theorem exists_sqrt_unit (N : ℂ) : ∃ ν : ℂ, ν * conj ν = 1 ∧ N * conj ν ^ 2 = ‖N‖ := by
  have h1 (t : ℝ) : conj (exp (t * I)) = exp (-(t * I)) := by
    rw [← Complex.exp_conj, map_mul, conj_ofReal, conj_I, mul_neg]
  refine ⟨exp ((N.arg / 2 : ℝ) * I), ?_, ?_⟩
  · rw [h1, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  · have h2 := Complex.norm_mul_exp_arg_mul_I N
    rw [h1, ← Complex.exp_nat_mul]
    nth_rewrite 1 [← h2]
    rw [mul_assoc, ← Complex.exp_add, show (N.arg : ℂ) * I + ((2 : ℕ) : ℂ) * -(((N.arg / 2 : ℝ) : ℂ) * I) = 0 by push_cast; ring,
      Complex.exp_zero, mul_one]

omit [Finite I] in
/-- The critical point is not degenerate. -/
theorem crit_nondeg {P : I → ℂ} (hw : ∀ k, 0 ≤ w k) (hP : ∀ x, P x ≠ 0)
    (hPω : ∀ x y, ∀ r : ℝ, 0 < r → P x = r * P y → ω x = ω y)
    (h : ∀ x, ∃ k, 0 < w k ∧ ω (a k) ≠ ω x ∧ ω (b k) ≠ ω x) [Nonempty I] :
    ‖2 * ∑ k, (w k : ℂ) * (P (a k) * P (b k))‖ < ∑ k, w k * (4 * (‖P (a k)‖ * ‖P (b k)‖) + 2 * (P (a k) * conj (P (b k))).re) := by
  obtain ⟨ν, hν, hN⟩ := exists_sqrt_unit (∑ k, (w k : ℂ) * (P (a k) * P (b k)))
  have hν1 : ‖ν‖ = 1 := by
    have h2 := congrArg norm hν
    rw [norm_mul, RCLike.norm_conj, norm_one, ← sq] at h2
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  set p : I → ℂ := fun x => P x * conj ν with hp
  have hpn (x : I) : ‖P x‖ = ‖p x‖ := by rw [hp]; simp [hν1]
  have hp0 (x : I) : p x ≠ 0 := norm_ne_zero_iff.1 (by rw [← hpn]; exact norm_ne_zero_iff.2 (hP x))
  have hPp (x : I) : P x = p x * ν := by simp only [hp]; linear_combination -(P x) * hν
  have h1 : ‖2 * ∑ k, (w k : ℂ) * (P (a k) * P (b k))‖ = ∑ k, w k * (2 * (p (a k) * p (b k)).re) := by
    have h2 : ((‖∑ k, (w k : ℂ) * (P (a k) * P (b k))‖ : ℝ) : ℂ) = ∑ k, (w k : ℂ) * (p (a k) * p (b k)) := by
      rw [← hN, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => by simp only [hp]; ring
    have h3 := congrArg Complex.re h2
    rw [Complex.ofReal_re, Complex.re_sum] at h3
    rw [norm_mul, h3, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.re_ofReal_mul]; simp; ring
  have h2 (k : K) : w k * (4 * (‖P (a k)‖ * ‖P (b k)‖) + 2 * (P (a k) * conj (P (b k))).re) - w k * (2 * (p (a k) * p (b k)).re) =
      w k * (4 * (‖p (a k)‖ * ‖p (b k)‖ + (p (a k)).im * (p (b k)).im)) := by
    have h3 : P (a k) * conj (P (b k)) = p (a k) * conj (p (b k)) := by
      rw [hPp (a k), hPp (b k), map_mul]; linear_combination (p (a k) * conj (p (b k))) * hν
    rw [h3, hpn, hpn]
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  have h3 (x y : I) : 0 ≤ ‖p x‖ * ‖p y‖ + (p x).im * (p y).im := by
    have h4 := mul_le_mul (Complex.abs_im_le_norm (p x)) (Complex.abs_im_le_norm (p y)) (abs_nonneg _) (norm_nonneg _)
    rw [← abs_mul] at h4
    linarith [neg_abs_le ((p x).im * (p y).im)]
  rw [h1, ← sub_pos, ← Finset.sum_sub_distrib]
  simp only [h2]
  refine lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_nonneg (hw k) (mul_nonneg (by norm_num) (h3 _ _))) fun h4 => ?_
  have h5 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_nonneg (hw k) (mul_nonneg (by norm_num) (h3 _ _))).1 h4.symm
  -- one end of every chord is on the positive imaginary axis
  have h6 (k : K) (hk : 0 < w k) : ∃ x, (x = a k ∨ x = b k) ∧ (p x).re = 0 ∧ 0 < (p x).im := by
    have h7 := h5 k (Finset.mem_univ k)
    have h8 : ‖p (a k)‖ * ‖p (b k)‖ + (p (a k)).im * (p (b k)).im = 0 := by
      rcases mul_eq_zero.1 h7 with h9 | h9
      · exact absurd h9 hk.ne'
      · linarith
    have h9 := norm_pos_iff.2 (hp0 (a k))
    have h10 := norm_pos_iff.2 (hp0 (b k))
    have h11 := Complex.abs_im_le_norm (p (a k))
    have h12 := Complex.abs_im_le_norm (p (b k))
    have h13 : |(p (a k)).im| * |(p (b k)).im| = ‖p (a k)‖ * ‖p (b k)‖ := by
      rw [← abs_mul, show (p (a k)).im * (p (b k)).im = -(‖p (a k)‖ * ‖p (b k)‖) by linarith, abs_neg, abs_of_pos (mul_pos h9 h10)]
    have h14 : |(p (a k)).im| = ‖p (a k)‖ := by
      refine le_antisymm h11 (not_lt.1 fun h => ?_)
      linarith [mul_lt_mul_of_pos_right h h10, mul_le_mul_of_nonneg_left h12 (abs_nonneg (p (a k)).im)]
    have h15 : |(p (b k)).im| = ‖p (b k)‖ := by
      refine le_antisymm h12 (not_lt.1 fun h => ?_)
      linarith [mul_lt_mul_of_pos_left h h9, mul_le_mul_of_nonneg_right h11 (abs_nonneg (p (b k)).im)]
    have h16 (x : I) (hx : |(p x).im| = ‖p x‖) : (p x).re = 0 := by
      have := Complex.sq_norm (p x)
      rw [← hx, sq_abs, Complex.normSq_apply] at this
      nlinarith
    rcases lt_or_ge 0 (p (a k)).im with h17 | h17
    · exact ⟨a k, Or.inl rfl, h16 _ h14, h17⟩
    · refine ⟨b k, Or.inr rfl, h16 _ h15, not_le.1 fun h18 => ?_⟩
      nlinarith [mul_nonneg_of_nonpos_of_nonpos h17 h18, mul_pos h9 h10]
  obtain ⟨k₀, hk₀, -, -⟩ := h (Classical.arbitrary I)
  obtain ⟨x, -, hx1, hx2⟩ := h6 k₀ hk₀
  obtain ⟨k, hk, hka, hkb⟩ := h x
  obtain ⟨y, hy, hy1, hy2⟩ := h6 k hk
  have h7 : ω y = ω x := by
    refine hPω y x ((p y).im / (p x).im) (div_pos hy2 hx2) ?_
    have h8 (x : I) (h : (p x).re = 0) : p x = (p x).im * Complex.I := Complex.ext (by simp [h]) (by simp)
    have h9 : ((p x).im : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx2.ne'
    rw [hPp y, hPp x, h8 y hy1, h8 x hx1]
    push_cast
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.I_im, Complex.ofReal_im, Complex.I_re, mul_one, mul_zero, add_zero]
    field_simp
  rcases hy with rfl | rfl
  · exact hka h7
  · exact hkb h7

omit [Fintype K] [Finite I] in
/-- The squares `ω x * p x ^ 2` determine the points. -/
theorem circ_ray (hω : ∀ x, ω x * conj (ω x) = 1) {α β : ℂ} (h1 : normSq α - normSq β = 1) {x y : I} {r : ℝ} (hr : 0 < r)
    (h : ω x * circ ω α β x ^ 2 = r * (ω y * circ ω α β y ^ 2)) : ω x = ω y := by
  have h0 : α * conj α - β * conj β = 1 := by rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h1
  set p := circ ω α β x with hp
  set q := circ ω α β y with hq
  have hp' : ω x * conj p = conj α * ω x + conj β * ω x ^ 2 := by simp only [hp, circ, map_add, map_mul, conj_conj]; ring
  have hq' : ω y * conj q = conj α * ω y + conj β * ω y ^ 2 := by simp only [hq, circ, map_add, map_mul, conj_conj]; ring
  have hpx := circ_mul hω α β x
  have hqy := circ_mul hω α β y
  rw [← hp] at hpx
  rw [← hq] at hqy
  -- compare the norms
  have h2 : p * conj p = r * (q * conj q) := by
    have h3 := congrArg normSq h
    have hωn (x : I) : normSq (ω x) = 1 := by have := hω x; rw [Complex.mul_conj] at this; exact_mod_cast this
    simp only [map_mul, map_pow, hωn, one_mul, Complex.normSq_ofReal] at h3
    have h4 : normSq p = r * normSq q := by
      have h5 : normSq p ^ 2 = (r * normSq q) ^ 2 := by rw [h3]; ring
      exact (pow_left_inj₀ (normSq_nonneg _) (mul_nonneg hr.le (normSq_nonneg _)) two_ne_zero).1 h5
    rw [Complex.mul_conj, Complex.mul_conj]; exact_mod_cast h4
  have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr.ne'
  have hω0 (x : I) : ω x ≠ 0 := fun h => by simpa [h] using hω x
  have hne (x : I) : circ ω α β x ≠ 0 := by
    intro h3
    have h4 := circ_mul hω α β x
    rw [h3, mul_zero] at h4
    have h5 : β = -(α * ω x) := by linear_combination -h4
    rw [h5, map_neg, map_mul] at h0
    have : (0 : ℂ) = 1 := by linear_combination h0 + α * conj α * hω x
    exact zero_ne_one this
  have hp0 : p ≠ 0 := hne x
  have hq0 : q ≠ 0 := hne y
  -- divide the two equations
  have h3 : (ω x * p) * conj q = (ω y * q) * conj p := by
    have h4 : (ω x * p ^ 2) * (r * (q * conj q)) = (r * (ω y * q ^ 2)) * (p * conj p) := by rw [h, h2]
    refine mul_left_cancel₀ (mul_ne_zero (mul_ne_zero hrc hp0) hq0) ?_
    linear_combination h4
  have h4 : conj q = conj α + conj β * ω y := by simp only [hq, circ, map_add, map_mul, conj_conj]
  have h5 : conj p = conj α + conj β * ω x := by simp only [hp, circ, map_add, map_mul, conj_conj]
  rw [hpx, hqy, h4, h5] at h3
  linear_combination h3 - (ω x - ω y) * h0

end JacobiGaps
