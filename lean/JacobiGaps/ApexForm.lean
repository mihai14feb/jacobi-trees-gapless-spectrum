import JacobiGaps.ApexBlock
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# A certificate for energies outside the spectrum

Eliminate the forest `G - h`. The rest is a quadratic form on the fibre over `h`, a sum over the lifts of the trees. A certificate consists of
two real numbers for every edge at `h`; it shows that this form is definite.
-/

open Finset

namespace JacobiGaps

/-- The certificate. The edges at `h` are the elements of `P`; the edges to the same tree have the same value of `ρ`. -/
structure ACert {P R : Type*} [Fintype P] [DecidableEq P] [DecidableEq R] (d : ℝ) (K : P → P → ℝ) (ρ : P → R) (B s : P → ℝ) : Prop where
  le : ∀ γ, s γ ≤ B γ
  c1 : ∀ γ, B γ + ∑ γ' with γ' ≠ γ, s γ' < d
  c2 : ∀ p, ∀ ξ : P → ℝ, (∑ γ, ∑ δ, if ρ γ = ρ p ∧ ρ δ = ρ p then K γ δ * (ξ γ * ξ δ) else 0) ≤
    s p * ξ p ^ 2 + ∑ γ, if ρ γ = ρ p ∧ γ ≠ p then B γ * ξ γ ^ 2 else 0

namespace ACert

variable {P R : Type*} [Fintype P] [DecidableEq P] [DecidableEq R] {d : ℝ} {K : P → P → ℝ} {ρ : P → R} {B s : P → ℝ}

theorem block (c : ACert d K ρ B s) (r : R) (q : P → Prop) [DecidablePred q] (hq : ∀ γ δ, q γ → q δ → γ = δ) (ξ : P → ℝ) :
    (∑ γ, ∑ δ, if ρ γ = r ∧ ρ δ = r then K γ δ * (ξ γ * ξ δ) else 0) ≤ ∑ γ, if ρ γ = r then (if q γ then s γ else B γ) * ξ γ ^ 2 else 0 := by
  by_cases h0 : ∃ p, ρ p = r
  · obtain ⟨p, hp, h1⟩ : ∃ p, ρ p = r ∧ ∀ γ, ρ γ = r → γ ≠ p → ¬ q γ := by
      by_cases h1 : ∃ p, ρ p = r ∧ q p
      · obtain ⟨p, hp, h2⟩ := h1
        exact ⟨p, hp, fun γ _ h3 h4 => h3 (hq _ _ h4 h2)⟩
      · obtain ⟨p, hp⟩ := h0
        exact ⟨p, hp, fun γ h2 _ h3 => h1 ⟨γ, h2, h3⟩⟩
    subst hp
    refine (c.c2 p ξ).trans ?_
    rw [← add_sum_erase _ _ (mem_univ p), ← add_sum_erase (a := p) _ _ (mem_univ p)]
    simp only [ne_eq, not_true_eq_false, and_false, ite_false, zero_add, ite_true]
    refine add_le_add (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) (sum_le_sum fun γ hγ => ?_)
    · split
      · exact le_rfl
      · exact c.le p
    · have h2 := ne_of_mem_erase hγ
      by_cases h3 : ρ γ = ρ p
      · simp [h3, h2, h1 γ h3 h2]
      · simp [h3]
  · push Not at h0
    simp [h0]

/-- The same for complex vectors. -/
theorem block_complex (c : ACert d K ρ B s) (r : R) (q : P → Prop) [DecidablePred q] (hq : ∀ γ δ, q γ → q δ → γ = δ) (ξ : P → ℂ) :
    (∑ γ, ∑ δ, if ρ γ = r ∧ ρ δ = r then K γ δ * (starRingEnd ℂ (ξ γ) * ξ δ).re else 0) ≤
      ∑ γ, if ρ γ = r then (if q γ then s γ else B γ) * ‖ξ γ‖ ^ 2 else 0 := by
  have h1 := add_le_add (c.block r q hq fun γ => (ξ γ).re) (c.block r q hq fun γ => (ξ γ).im)
  rw [← sum_add_distrib, ← sum_add_distrib] at h1
  convert h1 using 1
  · refine sum_congr rfl fun γ _ => ?_
    rw [← sum_add_distrib]
    refine sum_congr rfl fun δ _ => ?_
    split
    · simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
    · simp
  · refine sum_congr rfl fun γ _ => ?_
    split
    · rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    · simp

theorem exists_margin [Nonempty P] (c : ACert d K ρ B s) : ∃ m > 0, ∀ γ, B γ + ∑ γ' with γ' ≠ γ, s γ' + m ≤ d := by
  obtain ⟨γ₀, -, h⟩ := exists_max_image univ (fun γ => B γ + ∑ γ' with γ' ≠ γ, s γ') univ_nonempty
  exact ⟨d - (B γ₀ + ∑ γ' with γ' ≠ γ₀, s γ'), by have := c.c1 γ₀; linarith, fun γ => by have := h γ (mem_univ _); linarith⟩

theorem sum_le (c : ACert d K ρ B s) (γ : P) : ∑ γ', s γ' ≤ B γ + ∑ γ' with γ' ≠ γ, s γ' := by
  have : ∑ γ', s γ' = s γ + ∑ γ' with γ' ≠ γ, s γ' := by
    rw [← add_sum_erase _ _ (mem_univ γ)]; congr 1; exact sum_congr (by ext; simp) fun _ _ => rfl
  rw [this]; have := c.le γ; linarith

end ACert

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {h v₀ : V} [Fintype E] [Fintype V]

omit [Fintype E] in
/-- Sums over the fibre over `h`, written as sums over the blocks. -/
theorem Unroll.tsum_port (hG : G.Loopless) (U : G.Unroll v₀ h (univ.erase h)) (γ : G.Port h) (f : G.Cover v₀ → ℝ) :
    ∑' x, (if x.proj = h then f x else 0) = ∑' y, if U.r γ.v = y.proj then f ((U.τ γ.v y).step γ.1) else 0 := by
  rw [← ((U.τ γ.v).trans (Cover.stepEquiv γ.1)).tsum_eq]
  refine tsum_congr fun y => ?_
  simp only [Equiv.trans_apply, Cover.stepEquiv_apply]
  have h1 : (((U.τ γ.v y).step γ.1).proj = h) ↔ U.r γ.v = y.proj := by
    rw [γ.joins.symm.inc_step, U.proj _ (by simp [γ.v_ne hG])]; exact eq_comm
  simp only [h1]

omit [Fintype E] in
/-- Sums over the fibre over a vertex of the forest. -/
theorem Unroll.tsum_fo (U : G.Unroll v₀ h (univ.erase h)) (u : Fo h) (f : G.Cover v₀ → ℝ) :
    ∑' x, (if x.proj = u.1 then f x else 0) = ∑' y, if U.r u = y.proj then f (U.τ u y) else 0 := by
  rw [← (U.τ u).tsum_eq fun x => if x.proj = u.1 then f x else 0]
  refine tsum_congr fun y => ?_
  have h1 : (U.τ u y).proj = u.1 ↔ U.r u = y.proj := by rw [U.proj _ (by simp [u.2])]; exact eq_comm
  simp only [h1]

/-- The first edge at `h` in the walk `x`, counted from the end, is `γ`. -/
def Entry (h : V) (x : G.Cover v₀) (γ : G.Port h) : Prop := x.1.find? (fun e => decide (G.Inc e h)) = some γ.1

instance (x : G.Cover v₀) (γ : G.Port h) : Decidable (Entry h x γ) := inferInstanceAs (Decidable (_ = _))

omit [DecidableEq E] [Fintype E] [Fintype V] in
theorem Entry.unique {x : G.Cover v₀} {γ δ : G.Port h} (h1 : Entry h x γ) (h2 : Entry h x δ) : γ = δ :=
  Subtype.ext (Option.some.inj (h1.symm.trans h2))

omit [Fintype E] [Fintype V] in
theorem entry_of_head {x : G.Cover v₀} (hx : x.proj = h) {γ : G.Port h} (h1 : x.1.head? ≠ some γ.1) : Entry h (x.step γ.1) γ := by
  change (stepList G v₀ γ.1 x.1).find? _ = _
  rw [stepList_of_inc h1 (by change G.Inc γ.1 x.proj; rw [hx]; exact γ.2), List.find?_cons_of_pos (by simpa using γ.2)]

omit [Fintype E] [Fintype V] in
theorem entry_or {x : G.Cover v₀} (hx : x.proj = h) {γ δ : G.Port h} (hγ : ¬ Entry h (x.step γ.1) γ) (hne : δ ≠ γ) : Entry h (x.step δ.1) δ := by
  refine entry_of_head hx fun h1 => hne ?_
  have h2 : x.1.head? = some γ.1 := by by_contra h2; exact hγ (entry_of_head hx h2)
  exact Subtype.ext (Option.some.inj (h1.symm.trans h2))

variable {D : V → ℝ} {w : E → ℝ} {x : ℝ}

/-- The quadratic form of the certificate. -/
def apexK (h : V) (w : E → ℝ) (hG : G.Loopless) (σ : ℝ) (g : Matrix (Fo h) (Fo h) ℝ) (γ δ : G.Port h) : ℝ :=
  σ * (w γ.1 * w δ.1 * g ⟨γ.v, γ.v_ne hG⟩ ⟨δ.v, δ.v_ne hG⟩)

omit [Fintype V] in
/-- The sum of the coefficients at a point over `h`. -/
theorem sum_coef {d : ℝ} {K : G.Port h → G.Port h → ℝ} {R : Type*} [DecidableEq R] {ρ : G.Port h → R} {B s : G.Port h → ℝ}
    (c : ACert d K ρ B s) {m : ℝ} [Nonempty (G.Port h)] (hm : ∀ γ, B γ + ∑ γ' with γ' ≠ γ, s γ' + m ≤ d) {i : G.Cover v₀} (hi : i.proj = h) :
    m ≤ d - ∑ γ : G.Port h, if Entry h (i.step γ.1) γ then s γ else B γ := by
  by_cases h1 : ∃ γ : G.Port h, ¬ Entry h (i.step γ.1) γ
  · obtain ⟨γ, hγ⟩ := h1
    have h2 := hm γ
    have h3 : ∑ γ : G.Port h, (if Entry h (i.step γ.1) γ then s γ else B γ) = B γ + ∑ γ' with γ' ≠ γ, s γ' := by
      rw [← add_sum_erase _ _ (mem_univ γ), ite_eq_right hγ]
      congr 1
      exact sum_congr (by ext; simp) fun δ hδ => by rw [ite_eq_left (entry_or hi hγ (mem_filter.1 hδ).2)]
    rw [h3]; linarith
  · push Not at h1
    obtain ⟨γ⟩ := ‹Nonempty (G.Port h)›
    have h2 := hm γ
    have h3 := c.sum_le γ
    simp only [h1, ite_true]; linarith

/-- The values of `ψ` over a tree in terms of `φ` and the values over `h`. -/
theorem Unroll.tau_eq (hG : G.Loopless) (U : G.Unroll v₀ h (univ.erase h)) {ψ φ : G.Cover v₀ → ℂ}
    (hφ : ∀ i, φ i = (D i.proj - x) * ψ i + ∑ e with G.Inc e i.proj, (w e : ℂ) * ψ (i.step e))
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) (y : G.Cover v₀) (v : Fo h) (hv : U.r v = y.proj) :
    ψ (U.τ v y) = (∑ u : Fo h, if U.r u = y.proj then (g v u : ℂ) * φ (U.τ u y) else 0) -
      ∑ δ : G.Port h, if U.r δ.v = y.proj then (g v ⟨δ.v, δ.v_ne hG⟩ * w δ.1 : ℂ) * U.xi ψ y δ else 0 := by
  have h3 := U.val_eq hφ hg y v
  rw [Unroll.val, ite_eq_left hv] at h3
  rw [h3, eq_sub_iff_add_eq]
  have h4 : (∑ δ : G.Port h, if U.r δ.v = y.proj then (g v ⟨δ.v, δ.v_ne hG⟩ * w δ.1 : ℂ) * U.xi ψ y δ else 0) =
      ∑ u : Fo h, ∑ δ : G.Port h, if U.r u = y.proj ∧ δ.v = u then (g v u * w δ.1 : ℂ) * U.xi ψ y δ else 0 := by
    rw [sum_comm]
    refine sum_congr rfl fun δ _ => ?_
    rw [sum_eq_single ⟨δ.v, δ.v_ne hG⟩]
    · simp
    · intro u _ hu
      rw [ite_eq_right fun h5 => hu (Subtype.ext h5.2.symm)]
    · simp
  rw [h4, ← sum_add_distrib]
  refine sum_congr rfl fun u _ => ?_
  by_cases h5 : U.r u = y.proj
  · simp only [h5, ite_true, true_and, mul_sub, mul_sum]
    rw [sub_add_eq_add_sub, sub_eq_iff_eq_add]
    congr 1
    refine sum_congr rfl fun δ _ => ?_
    split <;> ring
  · simp [h5]

/-- The inequality for one block. -/
theorem Unroll.block_le (hG : G.Loopless) (U : G.Unroll v₀ h (univ.erase h)) {ψ φ : G.Cover v₀ → ℂ}
    (hφ : ∀ i, φ i = (D i.proj - x) * ψ i + ∑ e with G.Inc e i.proj, (w e : ℂ) * ψ (i.step e))
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) {σ d : ℝ} {B s : G.Port h → ℝ}
    (c : ACert d (apexK h w hG σ g) (fun γ => U.r γ.v) B s) {t C : ℝ} (ht : 0 < t)
    (hC : ∀ (γ : G.Port h) (u : Fo h), |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u| ≤ C) (y : G.Cover v₀) :
    -(∑ γ : G.Port h, ∑ u : Fo h, ((if U.r γ.v = y.proj then t * ‖U.xi ψ y γ‖ ^ 2 else 0) +
        if U.r u = y.proj then C ^ 2 / t * ‖φ (U.τ u y)‖ ^ 2 else 0)) ≤
      ∑ γ : G.Port h, if U.r γ.v = y.proj then σ * w γ.1 * (starRingEnd ℂ (U.xi ψ y γ) * ψ (U.τ γ.v y)).re +
        (if Entry h y γ then s γ else B γ) * ‖U.xi ψ y γ‖ ^ 2 else 0 := by
  have h1 := c.block_complex y.proj (fun γ => Entry h y γ) (fun γ δ => Entry.unique) (U.xi ψ y)
  have h2 (γ : G.Port h) (hγ : U.r γ.v = y.proj) := U.tau_eq hG hφ hg y ⟨γ.v, γ.v_ne hG⟩ hγ
  have h6 (γ : G.Port h) : (if U.r γ.v = y.proj then σ * w γ.1 * (starRingEnd ℂ (U.xi ψ y γ) * ψ (U.τ γ.v y)).re else 0) =
      (∑ u : Fo h, if U.r γ.v = y.proj ∧ U.r u = y.proj then σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u * (starRingEnd ℂ (U.xi ψ y γ) * φ (U.τ u y)).re else 0) -
        ∑ δ, if U.r γ.v = y.proj ∧ U.r δ.v = y.proj then apexK h w hG σ g γ δ * (starRingEnd ℂ (U.xi ψ y γ) * U.xi ψ y δ).re else 0 := by
    by_cases hγ : U.r γ.v = y.proj
    · simp only [hγ, ite_true, true_and]
      rw [h2 γ hγ, mul_sub, Complex.sub_re, mul_sub, mul_sum, mul_sum, Complex.re_sum, Complex.re_sum, mul_sum, mul_sum]
      congr 1
      · refine sum_congr rfl fun u _ => ?_
        split
        · rw [show starRingEnd ℂ (U.xi ψ y γ) * ((g ⟨γ.v, γ.v_ne hG⟩ u : ℂ) * φ (U.τ u y)) =
            (g ⟨γ.v, γ.v_ne hG⟩ u : ℂ) * (starRingEnd ℂ (U.xi ψ y γ) * φ (U.τ u y)) by ring, Complex.re_ofReal_mul]; ring
        · simp
      · refine sum_congr rfl fun u _ => ?_
        split
        · rw [show starRingEnd ℂ (U.xi ψ y γ) * ((g ⟨γ.v, γ.v_ne hG⟩ ⟨u.v, u.v_ne hG⟩ * w u.1 : ℂ) * U.xi ψ y u) =
            ((g ⟨γ.v, γ.v_ne hG⟩ ⟨u.v, u.v_ne hG⟩ * w u.1 : ℝ) : ℂ) * (starRingEnd ℂ (U.xi ψ y γ) * U.xi ψ y u) by push_cast; ring,
            Complex.re_ofReal_mul, apexK]; ring
        · simp
    · simp [hγ]
  have h7 (γ : G.Port h) : (if U.r γ.v = y.proj then σ * w γ.1 * (starRingEnd ℂ (U.xi ψ y γ) * ψ (U.τ γ.v y)).re +
        (if Entry h y γ then s γ else B γ) * ‖U.xi ψ y γ‖ ^ 2 else 0) =
      (if U.r γ.v = y.proj then σ * w γ.1 * (starRingEnd ℂ (U.xi ψ y γ) * ψ (U.τ γ.v y)).re else 0) +
        if U.r γ.v = y.proj then (if Entry h y γ then s γ else B γ) * ‖U.xi ψ y γ‖ ^ 2 else 0 := by split <;> simp
  simp only [h7, h6, sum_add_distrib (s := (univ : Finset (G.Port h))), sum_sub_distrib]
  have h8 : -(∑ γ : G.Port h, ∑ u : Fo h, ((if U.r γ.v = y.proj then t * ‖U.xi ψ y γ‖ ^ 2 else 0) +
        if U.r u = y.proj then C ^ 2 / t * ‖φ (U.τ u y)‖ ^ 2 else 0)) ≤ ∑ γ : G.Port h, ∑ u : Fo h,
        if U.r γ.v = y.proj ∧ U.r u = y.proj then σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u * (starRingEnd ℂ (U.xi ψ y γ) * φ (U.τ u y)).re else 0 := by
    rw [← sum_neg_distrib]
    refine sum_le_sum fun γ _ => ?_
    rw [← sum_neg_distrib]
    refine sum_le_sum fun u _ => ?_
    have h9 : 0 ≤ C ^ 2 / t := by positivity
    by_cases h3 : U.r γ.v = y.proj <;> by_cases h4 : U.r u = y.proj
    · simp only [h3, h4, ite_true, and_self]
      set a := ‖U.xi ψ y γ‖
      set b := ‖φ (U.τ u y)‖
      have h10 : |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u * (starRingEnd ℂ (U.xi ψ y γ) * φ (U.τ u y)).re| ≤ C * (a * b) := by
        rw [abs_mul]
        refine mul_le_mul (hC γ u) ((Complex.abs_re_le_norm _).trans ?_) (abs_nonneg _) ((abs_nonneg _).trans (hC γ u))
        rw [norm_mul, RCLike.norm_conj]
      have h11 : C * (a * b) ≤ t * a ^ 2 + C ^ 2 / t * b ^ 2 := by
        have h12 : t * a ^ 2 + C ^ 2 / t * b ^ 2 - C * (a * b) = t * ((a - C * b / (2 * t)) ^ 2 + 3 * (C * b / (2 * t)) ^ 2) := by
          field_simp; ring
        have h13 : 0 ≤ t * ((a - C * b / (2 * t)) ^ 2 + 3 * (C * b / (2 * t)) ^ 2) := by positivity
        linarith
      linarith [neg_abs_le (σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u * (starRingEnd ℂ (U.xi ψ y γ) * φ (U.τ u y)).re)]
    · simp only [h3, h4, ite_true, ite_false, and_false, add_zero, neg_nonpos]; positivity
    · simp only [h3, h4, ite_true, ite_false, false_and, zero_add, neg_nonpos]; positivity
    · simp [h3, h4]
  linarith

end Multigraph

end JacobiGaps
