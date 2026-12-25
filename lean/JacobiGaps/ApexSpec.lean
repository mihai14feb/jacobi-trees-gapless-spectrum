import JacobiGaps.ApexForm
import JacobiGaps.Resolvent
import JacobiGaps.Label

/-!
# The certificate and the spectrum

A certificate at the energy `x` shows that `x` is not in the spectrum, and it bounds the diagonal Green function at `h`.
-/

open Finset

namespace JacobiGaps

/-- A selfadjoint operator that is bounded below is invertible. -/
theorem notMem_spectrum_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {T : H →L[ℂ] H}
    (hT : IsSelfAdjoint T) {x c : ℝ} (hc : 0 < c) (h : ∀ ψ, c * ‖ψ‖ ≤ ‖T ψ - (x : ℂ) • ψ‖) : x ∉ spectrum ℝ T := by
  rw [← mem_resolventSet_ofReal, spectrum.mem_resolventSet_iff, ← IsUnit.neg_iff]
  set S : H →L[ℂ] H := -(algebraMap ℂ (H →L[ℂ] H) x - T) with hS
  have h1 (ψ : H) : S ψ = T ψ - (x : ℂ) • ψ := by
    rw [hS, Algebra.algebraMap_eq_smul_one]; simp
  have hSa : S.adjoint = S := by
    have h2 : IsSelfAdjoint (algebraMap ℂ (H →L[ℂ] H) x) := by
      rw [Algebra.algebraMap_eq_smul_one]; exact isSelfAdjoint_real_smul x (IsSelfAdjoint.one _)
    exact (h2.sub hT).neg.adjoint_eq
  rw [ContinuousLinearMap.isUnit_iff_bijective, ContinuousLinearMap.bijective_iff_dense_range_and_antilipschitz]
  refine ⟨?_, Real.toNNReal c⁻¹, S.antilipschitz_of_bound fun ψ => ?_⟩
  · rw [Submodule.topologicalClosure_eq_top_iff, ContinuousLinearMap.orthogonal_range, hSa, Submodule.eq_bot_iff]
    intro ψ hψ
    have h2 : S ψ = 0 := hψ
    have h3 := h ψ
    rw [← h1, h2, norm_zero] at h3
    exact norm_eq_zero.1 (le_antisymm (by by_contra h4; push Not at h4; nlinarith) (norm_nonneg _))
  · rw [Real.coe_toNNReal _ (by positivity), h1, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]; exact h ψ

section summable
variable {I : Type*}

theorem summ_sq (ψ : L2 I) (e : I ≃ I) : Summable fun i => ‖ψ (e i)‖ ^ 2 := (e.summable_iff (f := fun i => ‖ψ i‖ ^ 2)).2 (L2.summable ψ)

theorem summ_ite {f : I → ℝ} (hf : Summable f) (p : I → Prop) [DecidablePred p] : Summable fun i => if p i then f i else 0 := by
  refine Summable.of_norm_bounded hf.norm fun i => ?_
  split
  · exact le_rfl
  · rw [norm_zero]; exact norm_nonneg _

theorem summ_mul (ψ φ : L2 I) (e : I ≃ I) : Summable fun i => (starRingEnd ℂ (ψ i) * φ (e i)).re := by
  refine Summable.of_norm_bounded ((L2.summable ψ).add (summ_sq φ e)) fun i => ?_
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, RCLike.norm_conj]
  nlinarith [sq_nonneg (‖ψ i‖ - ‖φ (e i)‖), sq_nonneg ‖ψ i‖, sq_nonneg ‖φ (e i)‖, norm_nonneg (ψ i), norm_nonneg (φ (e i))]

theorem summ_coef {f : I → ℝ} (hf : Summable f) {c : I → ℝ} {C : ℝ} (hc : ∀ i, |c i| ≤ C) : Summable fun i => c i * f i := by
  refine Summable.of_norm_bounded (hf.norm.mul_left C) fun i => ?_
  rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc i) (norm_nonneg _)

theorem norm_sum_ite_sq_le {ι : Type*} [Fintype ι] (a : ι → ℝ) (b : ι → ℂ) (q : ι → Prop) [DecidablePred q] :
    ‖∑ i, if q i then (a i : ℂ) * b i else 0‖ ^ 2 ≤ (∑ i, a i ^ 2) * ∑ i, if q i then ‖b i‖ ^ 2 else 0 := by
  have h6 : ‖∑ i, if q i then (a i : ℂ) * b i else 0‖ ≤ ∑ i, |a i| * if q i then ‖b i‖ else 0 := by
    refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
    split
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    · simp
  refine (pow_le_pow_left₀ (norm_nonneg _) h6 2).trans ((sum_mul_sq_le_sq_mul_sq _ _ _).trans (le_of_eq ?_))
  congr 1
  · exact sum_congr rfl fun i _ => sq_abs _
  · exact sum_congr rfl fun i _ => by split <;> simp

end summable

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {h v₀ : V} [Fintype E] [Fintype V]
  {D : V → ℝ} {w : E → ℝ} {x : ℝ}

/-- The sum over the fibre over `v`. -/
noncomputable def fsum (v : V) (f : G.Cover v₀ → ℝ) : ℝ := ∑' i, if i.proj = v then f i else 0

/-- The coefficient at the point `i` over `h` for the edge `γ`. -/
def coefX (B s : G.Port h → ℝ) (i : G.Cover v₀) (γ : G.Port h) : ℝ := if Entry h (i.step γ.1) γ then s γ else B γ

omit [Fintype E] [Fintype V] in
theorem coefX_le (B s : G.Port h → ℝ) (i : G.Cover v₀) (γ : G.Port h) : |coefX B s i γ| ≤ |s γ| + |B γ| := by
  unfold coefX; split
  · linarith [abs_nonneg (B γ)]
  · linarith [abs_nonneg (s γ)]

/-- The quadratic form, summed over all blocks. -/
theorem form_le (hG : G.Loopless) (U : G.Unroll v₀ h (univ.erase h)) {ψ φ : L2 (G.Cover v₀)} (hφ : G.jacobi v₀ D w ψ - (x : ℂ) • ψ = φ)
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) {σ : ℝ} {B s : G.Port h → ℝ}
    (c : ACert (σ * (D h - x)) (apexK h w hG σ g) (fun γ => U.r γ.v) B s) {t C : ℝ} (ht : 0 < t)
    (hC : ∀ (γ : G.Port h) (u : Fo h), |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u| ≤ C) :
    fsum h (fun i => (σ * (D h - x) - ∑ γ, coefX B s i γ) * ‖ψ i‖ ^ 2) -
        Fintype.card (G.Port h) * (Fintype.card (Fo h) * (t * fsum h (fun i => ‖ψ i‖ ^ 2)) + C ^ 2 / t * ∑ u : Fo h, fsum u.1 (fun i => ‖φ i‖ ^ 2)) ≤
      fsum h (fun i => σ * (starRingEnd ℂ (ψ i) * φ i).re) := by
  have hφ' (i : G.Cover v₀) : φ i = (D i.proj - x) * ψ i + ∑ e with G.Inc e i.proj, (w e : ℂ) * ψ (i.step e) := by
    rw [← hφ, L2.sub_apply, L2.smul_apply, jacobi_apply]; ring
  set F : G.Port h → G.Cover v₀ → ℝ := fun γ i => σ * w γ.1 * (starRingEnd ℂ (ψ i) * ψ (i.step γ.1)).re + coefX B s i γ * ‖ψ i‖ ^ 2 with hF
  have hFs (γ : G.Port h) : Summable (F γ) :=
    ((summ_mul ψ ψ (Cover.stepEquiv γ.1)).mul_left _).add (summ_coef (L2.summable ψ) fun i => coefX_le B s i γ)
  have h1 : fsum h (fun i => σ * (starRingEnd ℂ (ψ i) * φ i).re) =
      fsum h (fun i => (σ * (D h - x) - ∑ γ, coefX B s i γ) * ‖ψ i‖ ^ 2) + ∑ γ, fsum h (F γ) := by
    unfold fsum
    rw [← Summable.tsum_finsetSum fun γ _ => summ_ite (hFs γ) _, ← Summable.tsum_add]
    · refine tsum_congr fun i => ?_
      by_cases hi : i.proj = h
      · simp only [hi, ite_true, hF, sum_add_distrib, ← sum_mul]
        have h2 : ∑ e with G.Inc e h, (w e : ℂ) * ψ (i.step e) = ∑ γ : G.Port h, (w γ.1 : ℂ) * ψ (i.step γ.1) :=
          sum_subtype _ (by simp) _
        rw [hφ', hi, h2, mul_add, mul_sum, Complex.add_re, Complex.re_sum]
        have h3 : (starRingEnd ℂ (ψ i) * (((D h : ℂ) - x) * ψ i)).re = (D h - x) * ‖ψ i‖ ^ 2 := by
          rw [show starRingEnd ℂ (ψ i) * (((D h : ℂ) - x) * ψ i) = ((D h - x : ℝ) : ℂ) * (starRingEnd ℂ (ψ i) * ψ i) by push_cast; ring,
            Complex.re_ofReal_mul, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
        have h4 : ∑ γ : G.Port h, (starRingEnd ℂ (ψ i) * ((w γ.1 : ℂ) * ψ (i.step γ.1))).re = ∑ γ : G.Port h, w γ.1 * (starRingEnd ℂ (ψ i) * ψ (i.step γ.1)).re :=
          sum_congr rfl fun γ _ => by rw [mul_left_comm, Complex.re_ofReal_mul]
        rw [h3, h4, mul_add, mul_sum]
        simp only [mul_assoc]
        ring
      · simp [hi]
    · refine summ_ite (summ_coef (L2.summable ψ) (C := |σ * (D h - x)| + ∑ γ, (|s γ| + |B γ|)) fun i => ?_) _
      refine (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun γ _ => coefX_le B s i γ)))
    · exact summable_sum fun γ _ => summ_ite (hFs γ) _
  have hπ (γ : G.Port h) (y : G.Cover v₀) : F γ ((U.τ γ.v y).step γ.1) = σ * w γ.1 * (starRingEnd ℂ (U.xi ψ y γ) * ψ (U.τ γ.v y)).re +
      (if Entry h y γ then s γ else B γ) * ‖U.xi ψ y γ‖ ^ 2 := by
    simp only [hF, coefX, Cover.step_step, Unroll.xi]
    have h2 : Entry h (U.τ γ.v y) γ ↔ Entry h y γ := by
      unfold Entry; rw [U.first _ (by simp [γ.v_ne hG])]
    simp only [h2]
  have hE (γ : G.Port h) : ((U.τ γ.v).trans (Cover.stepEquiv γ.1) : G.Cover v₀ → G.Cover v₀) = fun y => (U.τ γ.v y).step γ.1 := rfl
  have h2 : -(∑ γ : G.Port h, ∑ u : Fo h, (t * fsum h (fun i => ‖ψ i‖ ^ 2) + C ^ 2 / t * fsum u.1 (fun i => ‖φ i‖ ^ 2))) ≤ ∑ γ, fsum h (F γ) := by
    have h3 (γ : G.Port h) : Summable fun y => if U.r γ.v = y.proj then t * ‖U.xi ψ y γ‖ ^ 2 else 0 :=
      summ_ite ((summ_sq ψ ((U.τ γ.v).trans (Cover.stepEquiv γ.1))).mul_left t) _
    have h4 (u : Fo h) : Summable fun y => if U.r u = y.proj then C ^ 2 / t * ‖φ (U.τ u y)‖ ^ 2 else 0 :=
      summ_ite ((summ_sq φ (U.τ u)).mul_left _) _
    have h5 (γ : G.Port h) : t * fsum h (fun i => ‖ψ i‖ ^ 2) = ∑' y, if U.r γ.v = y.proj then t * ‖U.xi ψ y γ‖ ^ 2 else 0 := by
      rw [fsum, U.tsum_port hG γ, ← tsum_mul_left]
      exact tsum_congr fun y => by rw [mul_ite, mul_zero]; rfl
    have h6 (u : Fo h) : C ^ 2 / t * fsum u.1 (fun i => ‖φ i‖ ^ 2) = ∑' y, if U.r u = y.proj then C ^ 2 / t * ‖φ (U.τ u y)‖ ^ 2 else 0 := by
      rw [fsum, U.tsum_fo u, ← tsum_mul_left]
      exact tsum_congr fun y => by rw [mul_ite, mul_zero]
    have h7 (γ : G.Port h) : ∑ u : Fo h, (t * fsum h (fun i => ‖ψ i‖ ^ 2) + C ^ 2 / t * fsum u.1 (fun i => ‖φ i‖ ^ 2)) =
        ∑' y, ∑ u : Fo h, ((if U.r γ.v = y.proj then t * ‖U.xi ψ y γ‖ ^ 2 else 0) + if U.r u = y.proj then C ^ 2 / t * ‖φ (U.τ u y)‖ ^ 2 else 0) := by
      rw [Summable.tsum_finsetSum fun u _ => (h3 γ).add (h4 u)]
      refine sum_congr rfl fun u _ => ?_
      rw [(h3 γ).tsum_add (h4 u), ← h5, ← h6]
    rw [sum_congr rfl fun γ _ => h7 γ, ← Summable.tsum_finsetSum fun γ _ => summable_sum fun u _ => (h3 γ).add (h4 u), ← tsum_neg]
    unfold fsum
    rw [sum_congr rfl fun γ _ => U.tsum_port hG γ (F γ)]
    simp only [hπ]
    have h8 (γ : G.Port h) : Summable fun y => if U.r γ.v = y.proj then σ * w γ.1 * (starRingEnd ℂ (U.xi ψ y γ) * ψ (U.τ γ.v y)).re +
        (if Entry h y γ then s γ else B γ) * ‖U.xi ψ y γ‖ ^ 2 else 0 := by
      refine summ_ite ?_ _
      have h9 := (((U.τ γ.v).trans (Cover.stepEquiv γ.1)).summable_iff (f := F γ)).2 (hFs γ)
      rw [hE] at h9
      exact h9.congr fun y => (hπ γ y)
    rw [← Summable.tsum_finsetSum fun γ _ => h8 γ]
    exact Summable.tsum_le_tsum (fun y => U.block_le hG hφ' hg c ht hC y)
      (summable_sum fun γ _ => summable_sum fun u _ => (h3 γ).add (h4 u)).neg (summable_sum fun γ _ => h8 γ)
  rw [h1]
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at h2
  linarith

omit [DecidableEq E] [Fintype E] [Fintype V] in
theorem fsum_nonneg {v : V} {f : G.Cover v₀ → ℝ} (hf : ∀ i, 0 ≤ f i) : 0 ≤ fsum v f :=
  tsum_nonneg fun i => by split <;> simp [hf]

omit [DecidableEq E] [Fintype E] [Fintype V] in
theorem fsum_le {v : V} {f g : G.Cover v₀ → ℝ} (hf : Summable f) (hg : Summable g) (hfg : ∀ i, i.proj = v → f i ≤ g i) : fsum v f ≤ fsum v g :=
  Summable.tsum_le_tsum (fun i => by split <;> simp_all) (summ_ite hf _) (summ_ite hg _)

omit [DecidableEq E] [Fintype E] [Fintype V] in
theorem fsum_add {v : V} {f g : G.Cover v₀ → ℝ} (hf : Summable f) (hg : Summable g) : fsum v (fun i => f i + g i) = fsum v f + fsum v g := by
  unfold fsum
  rw [← (summ_ite hf _).tsum_add (summ_ite hg _)]
  exact tsum_congr fun i => by split <;> simp

omit [DecidableEq E] [Fintype E] [Fintype V] in
theorem fsum_mul (v : V) (a : ℝ) (f : G.Cover v₀ → ℝ) : fsum v (fun i => a * f i) = a * fsum v f := by
  unfold fsum; rw [← tsum_mul_left]; exact tsum_congr fun i => by rw [mul_ite, mul_zero]

omit [DecidableEq E] [Fintype E] in
/-- The square of the norm is the sum over the fibres. -/
theorem norm_sq_eq (h : V) (ψ : L2 (G.Cover v₀)) : ‖ψ‖ ^ 2 = fsum h (fun i => ‖ψ i‖ ^ 2) + ∑ u : Fo h, fsum u.1 (fun i => ‖ψ i‖ ^ 2) := by
  rw [← Fintype.sum_eq_add_sum_subtype_ne (fun u => fsum u (fun i => ‖ψ i‖ ^ 2)) h, L2.norm_sq]
  unfold fsum
  rw [← Summable.tsum_finsetSum fun u _ => summ_ite (L2.summable ψ) _]
  exact tsum_congr fun i => by simp

omit [Fintype V] in
theorem coefX_bound (c₀ : ℝ) (B s : G.Port h → ℝ) (i : G.Cover v₀) : |c₀ - ∑ γ, coefX B s i γ| ≤ |c₀| + ∑ γ, (|s γ| + |B γ|) :=
  (abs_sub _ _).trans (add_le_add le_rfl ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun γ _ => coefX_le B s i γ)))

/-- With a certificate, the values over `h` are bounded by `(H - x) ψ`. -/
theorem apex_bound [Nonempty (G.Port h)] (hG : G.Loopless) (U : G.Unroll v₀ h (univ.erase h))
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) {σ : ℝ} (hσ : |σ| ≤ 1) {B s : G.Port h → ℝ}
    (c : ACert (σ * (D h - x)) (apexK h w hG σ g) (fun γ => U.r γ.v) B s) :
    ∃ C, 0 ≤ C ∧ ∀ ψ : L2 (G.Cover v₀), fsum h (fun i => ‖ψ i‖ ^ 2) ≤ C * ‖G.jacobi v₀ D w ψ - (x : ℂ) • ψ‖ ^ 2 := by
  obtain ⟨m, hm, hm'⟩ := c.exists_margin
  set N : ℝ := Fintype.card (G.Port h) * Fintype.card (Fo h) with hN
  have hN0 : 0 ≤ N := by positivity
  set C : ℝ := ∑ γ : G.Port h, ∑ u : Fo h, |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u| with hC
  have hC' (γ : G.Port h) (u : Fo h) : |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u| ≤ C :=
    (single_le_sum (f := fun u => |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u|) (fun u _ => abs_nonneg _) (mem_univ u)).trans
      (single_le_sum (f := fun γ : G.Port h => ∑ u : Fo h, |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u|) (fun γ _ => sum_nonneg fun u _ => abs_nonneg _) (mem_univ γ))
  set t : ℝ := m / (2 * (N + 1)) with ht
  have ht0 : 0 < t := by positivity
  refine ⟨2 / m * (t⁻¹ + Fintype.card (G.Port h) * (C ^ 2 / t)), by positivity, fun ψ => ?_⟩
  set φ := G.jacobi v₀ D w ψ - (x : ℂ) • ψ with hφ
  set A := fsum h (fun i => ‖ψ i‖ ^ 2) with hA
  have hA0 : 0 ≤ A := fsum_nonneg fun i => by positivity
  have h1 := form_le hG U hφ.symm hg c ht0 hC'
  have h2 : m * A ≤ fsum h (fun i => (σ * (D h - x) - ∑ γ, coefX B s i γ) * ‖ψ i‖ ^ 2) := by
    rw [hA, ← fsum_mul]
    refine fsum_le ((L2.summable ψ).mul_left _) (summ_coef (L2.summable ψ) fun i => coefX_bound _ B s i) fun i hi => ?_
    exact mul_le_mul_of_nonneg_right (sum_coef c hm' hi) (by positivity)
  have h3 : fsum h (fun i => σ * (starRingEnd ℂ (ψ i) * φ i).re) ≤ t * A + t⁻¹ * fsum h (fun i => ‖φ i‖ ^ 2) := by
    rw [hA, ← fsum_mul, ← fsum_mul, ← fsum_add ((L2.summable ψ).mul_left _) ((L2.summable φ).mul_left _)]
    refine fsum_le ((summ_mul ψ φ (Equiv.refl _)).mul_left _) (((L2.summable ψ).mul_left _).add ((L2.summable φ).mul_left _)) fun i _ => ?_
    have h4 : |σ * (starRingEnd ℂ (ψ i) * φ i).re| ≤ ‖ψ i‖ * ‖φ i‖ := by
      rw [abs_mul]
      have h5 := Complex.abs_re_le_norm (starRingEnd ℂ (ψ i) * φ i)
      rw [norm_mul, RCLike.norm_conj] at h5
      nlinarith [abs_nonneg σ, abs_nonneg (starRingEnd ℂ (ψ i) * φ i).re, norm_nonneg (ψ i), norm_nonneg (φ i)]
    have h5 : t * ‖ψ i‖ ^ 2 + t⁻¹ * ‖φ i‖ ^ 2 - ‖ψ i‖ * ‖φ i‖ = t * ((‖ψ i‖ - ‖φ i‖ / (2 * t)) ^ 2 + 3 * (‖φ i‖ / (2 * t)) ^ 2) := by
      field_simp; ring
    have h6 : 0 ≤ t * ((‖ψ i‖ - ‖φ i‖ / (2 * t)) ^ 2 + 3 * (‖φ i‖ / (2 * t)) ^ 2) := by positivity
    linarith [le_abs_self (σ * (starRingEnd ℂ (ψ i) * φ i).re)]
  have h4 := norm_sq_eq h φ
  set P1 := fsum h (fun i => ‖φ i‖ ^ 2)
  set P2 := ∑ u : Fo h, fsum u.1 (fun i => ‖φ i‖ ^ 2)
  have hP1 : 0 ≤ P1 := fsum_nonneg fun i => by positivity
  have hP2 : 0 ≤ P2 := sum_nonneg fun u _ => fsum_nonneg fun i => by positivity
  have h5 : t * (N + 1) = m / 2 := by rw [ht]; field_simp
  have h6 : m / 2 * A ≤ t⁻¹ * P1 + Fintype.card (G.Port h) * (C ^ 2 / t) * P2 := by
    have h7 : (Fintype.card (G.Port h) : ℝ) * (Fintype.card (Fo h) * (t * A) + C ^ 2 / t * P2) = t * N * A + Fintype.card (G.Port h) * (C ^ 2 / t) * P2 := by
      rw [hN]; ring
    have h8 : m / 2 * A = m * A - t * N * A - t * A := by
      have : t * N = m / 2 - t := by linarith
      rw [this]; ring
    linarith
  have h7 : t⁻¹ * P1 + Fintype.card (G.Port h) * (C ^ 2 / t) * P2 ≤ (t⁻¹ + Fintype.card (G.Port h) * (C ^ 2 / t)) * ‖φ‖ ^ 2 := by
    rw [h4]
    have h9 : 0 ≤ t⁻¹ * P2 := by positivity
    have h10 : 0 ≤ Fintype.card (G.Port h) * (C ^ 2 / t) * P1 := by positivity
    linarith
  rw [mul_assoc, div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-- With a certificate, `x` is not in the spectrum. -/
theorem apex_notMem [Nonempty (G.Port h)] (hG : G.Loopless) (U : G.Unroll v₀ h (univ.erase h))
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) {σ : ℝ} (hσ : |σ| ≤ 1) {B s : G.Port h → ℝ}
    (c : ACert (σ * (D h - x)) (apexK h w hG σ g) (fun γ => U.r γ.v) B s) : x ∉ spectrum ℝ (G.jacobi v₀ D w) := by
  obtain ⟨C, hC, hb⟩ := apex_bound hG U hg hσ c
  set P := Fintype.card (G.Port h)
  set F := Fintype.card (Fo h)
  set M : ℝ := ∑ v : Fo h, ∑ u : Fo h, g v u ^ 2 with hM
  set W : ℝ := ∑ v : Fo h, ∑ δ : G.Port h, (g v ⟨δ.v, δ.v_ne hG⟩ * w δ.1) ^ 2 with hW
  have hM0 : 0 ≤ M := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have hW0 : 0 ≤ W := sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  have key (ψ : L2 (G.Cover v₀)) (v : Fo h) : fsum v.1 (fun i => ‖ψ i‖ ^ 2) ≤
      2 * M * ∑ u : Fo h, fsum u.1 (fun i => ‖(G.jacobi v₀ D w ψ - (x : ℂ) • ψ) i‖ ^ 2) + 2 * W * (P * fsum h (fun i => ‖ψ i‖ ^ 2)) := by
    set φ := G.jacobi v₀ D w ψ - (x : ℂ) • ψ with hφ
    have hφ' (i : G.Cover v₀) : φ i = (D i.proj - x) * ψ i + ∑ e with G.Inc e i.proj, (w e : ℂ) * ψ (i.step e) := by
      rw [hφ, L2.sub_apply, L2.smul_apply, jacobi_apply]; ring
    have h1 (u : Fo h) : Summable fun y => if U.r u = y.proj then ‖φ (U.τ u y)‖ ^ 2 else 0 := summ_ite (summ_sq φ (U.τ u)) _
    have h2 (δ : G.Port h) : Summable fun y => if U.r δ.v = y.proj then ‖U.xi ψ y δ‖ ^ 2 else 0 :=
      summ_ite (summ_sq ψ ((U.τ δ.v).trans (Cover.stepEquiv δ.1))) _
    have h3 : ∑ u : Fo h, fsum u.1 (fun i => ‖φ i‖ ^ 2) = ∑' y, ∑ u : Fo h, if U.r u = y.proj then ‖φ (U.τ u y)‖ ^ 2 else 0 := by
      rw [Summable.tsum_finsetSum fun u _ => h1 u]
      exact sum_congr rfl fun u _ => U.tsum_fo u _
    have h4 : P * fsum h (fun i => ‖ψ i‖ ^ 2) = ∑' y, ∑ δ : G.Port h, if U.r δ.v = y.proj then ‖U.xi ψ y δ‖ ^ 2 else 0 := by
      rw [Summable.tsum_finsetSum fun δ _ => h2 δ, ← nsmul_eq_mul, show P = (univ : Finset (G.Port h)).card from rfl, ← sum_const]
      exact sum_congr rfl fun δ _ => U.tsum_port hG δ _
    have h5 : fsum v.1 (fun i => ‖ψ i‖ ^ 2) = ∑' y, if U.r v = y.proj then ‖ψ (U.τ v y)‖ ^ 2 else 0 := U.tsum_fo v _
    rw [h3, h4, h5, ← tsum_mul_left, ← tsum_mul_left,
      ← Summable.tsum_add ((summable_sum fun u _ => h1 u).mul_left _) ((summable_sum fun u _ => h2 u).mul_left _)]
    refine Summable.tsum_le_tsum (fun y => ?_) (summ_ite (summ_sq ψ (U.τ v)) _)
      (((summable_sum fun u _ => h1 u).mul_left _).add ((summable_sum fun u _ => h2 u).mul_left _))
    have h7 : 0 ≤ ∑ u : Fo h, if U.r u = y.proj then ‖φ (U.τ u y)‖ ^ 2 else 0 := sum_nonneg fun _ _ => by split <;> positivity
    have h8 : 0 ≤ ∑ δ : G.Port h, if U.r δ.v = y.proj then ‖U.xi ψ y δ‖ ^ 2 else 0 := sum_nonneg fun _ _ => by split <;> positivity
    split
    · next hv =>
      rw [U.tau_eq hG hφ' hg y v hv]
      have h9 := norm_sum_ite_sq_le (fun u => g v u) (fun u : Fo h => φ (U.τ u y)) fun u => U.r u = y.proj
      have h10 := norm_sum_ite_sq_le (fun δ : G.Port h => g v ⟨δ.v, δ.v_ne hG⟩ * w δ.1) (fun δ : G.Port h => U.xi ψ y δ) fun δ => U.r δ.v = y.proj
      push_cast at h10
      have h11 : ∑ u, g v u ^ 2 ≤ M := single_le_sum (f := fun v => ∑ u : Fo h, g v u ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ v)
      have h12 : ∑ δ : G.Port h, (g v ⟨δ.v, δ.v_ne hG⟩ * w δ.1) ^ 2 ≤ W :=
        single_le_sum (f := fun v => ∑ δ : G.Port h, (g v ⟨δ.v, δ.v_ne hG⟩ * w δ.1) ^ 2) (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ v)
      have h13 (a b : ℂ) : ‖a - b‖ ^ 2 ≤ 2 * ‖a‖ ^ 2 + 2 * ‖b‖ ^ 2 := by
        have := norm_sub_le a b
        nlinarith [sq_nonneg (‖a‖ - ‖b‖), norm_nonneg (a - b)]
      refine (h13 _ _).trans ?_
      have h14 := h9.trans (mul_le_mul_of_nonneg_right h11 h7)
      have h15 := h10.trans (mul_le_mul_of_nonneg_right h12 h8)
      linarith
    · positivity
  set K : ℝ := C + F * (2 * M + 2 * W * (P * C)) with hK
  have hK0 : 0 ≤ K := by positivity
  refine notMem_spectrum_of_le (jacobi_isSelfAdjoint D w) (c := (Real.sqrt (K + 1))⁻¹) (by positivity) fun ψ => ?_
  have h1 := hb ψ
  have h2 := norm_sq_eq h (G.jacobi v₀ D w ψ - (x : ℂ) • ψ)
  set φ := G.jacobi v₀ D w ψ - (x : ℂ) • ψ
  have h3 : ∑ u : Fo h, fsum u.1 (fun i => ‖φ i‖ ^ 2) ≤ ‖φ‖ ^ 2 := by
    rw [h2]; exact le_add_of_nonneg_left (fsum_nonneg fun i => by positivity)
  have h4 (v : Fo h) : fsum v.1 (fun i => ‖ψ i‖ ^ 2) ≤ (2 * M + 2 * W * (P * C)) * ‖φ‖ ^ 2 := by
    refine (key ψ v).trans ?_
    have h5 : 2 * W * (P * fsum h (fun i => ‖ψ i‖ ^ 2)) ≤ 2 * W * (P * (C * ‖φ‖ ^ 2)) := by gcongr
    have h6 : 2 * M * ∑ u : Fo h, fsum u.1 (fun i => ‖φ i‖ ^ 2) ≤ 2 * M * ‖φ‖ ^ 2 := by gcongr
    linarith
  have h5 : ‖ψ‖ ^ 2 ≤ K * ‖φ‖ ^ 2 := by
    rw [norm_sq_eq h ψ]
    have h6 := sum_le_sum fun (v : Fo h) (_ : v ∈ univ) => h4 v
    rw [sum_const, card_univ, nsmul_eq_mul] at h6
    rw [hK]; linarith
  rw [inv_mul_le_iff₀ (by positivity)]
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by positivity)]
  nlinarith [sq_nonneg ‖φ‖]

/-- With a certificate, the diagonal Green function at `h` has the sign `σ` and is small. -/
theorem apex_green [Nonempty (G.Port h)] (hG : G.Loopless) (U : G.Unroll h h (univ.erase h))
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) {σ : ℝ} {B s : G.Port h → ℝ}
    (c : ACert (σ * (D h - x)) (apexK h w hG σ g) (fun γ => U.r γ.v) B s) {ψ : L2 (G.Cover h)}
    (hψ : G.jacobi h D w ψ - (x : ℂ) • ψ = unitVec (Cover.root G h)) :
    (σ * (D h - x) - ∑ γ, s γ) * ‖ψ (Cover.root G h)‖ ^ 2 ≤ σ * (ψ (Cover.root G h)).re := by
  obtain ⟨m, hm, hm'⟩ := c.exists_margin
  set C : ℝ := ∑ γ : G.Port h, ∑ u : Fo h, |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u| with hC
  have hC' (γ : G.Port h) (u : Fo h) : |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u| ≤ C :=
    (single_le_sum (f := fun u => |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u|) (fun u _ => abs_nonneg _) (mem_univ u)).trans
      (single_le_sum (f := fun γ : G.Port h => ∑ u : Fo h, |σ * w γ.1 * g ⟨γ.v, γ.v_ne hG⟩ u|) (fun γ _ => sum_nonneg fun u _ => abs_nonneg _) (mem_univ γ))
  have h1 (u : Fo h) : fsum u.1 (fun i => ‖(unitVec (Cover.root G h) : L2 (G.Cover h)) i‖ ^ 2) = 0 := by
    unfold fsum
    refine (tsum_congr fun i => ?_).trans tsum_zero
    split
    · next hi =>
      have hne : i ≠ Cover.root G h := by
        rintro rfl; rw [Cover.proj_root] at hi; exact u.2 hi.symm
      simp [unitVec_apply, hne]
    · rfl
  have h2 : fsum h (fun i => σ * (starRingEnd ℂ (ψ i) * (unitVec (Cover.root G h) : L2 (G.Cover h)) i).re) = σ * (ψ (Cover.root G h)).re := by
    unfold fsum
    rw [tsum_eq_single (Cover.root G h)]
    · simp [unitVec_apply]
    · intro i hi; simp [unitVec_apply, hi]
  have h3 : (σ * (D h - x) - ∑ γ, s γ) * ‖ψ (Cover.root G h)‖ ^ 2 ≤ fsum h (fun i => (σ * (D h - x) - ∑ γ, coefX B s i γ) * ‖ψ i‖ ^ 2) := by
    have h4 : (σ * (D h - x) - ∑ γ, s γ) * ‖ψ (Cover.root G h)‖ ^ 2 = fsum h (fun i => if i = Cover.root G h then (σ * (D h - x) - ∑ γ, s γ) * ‖ψ i‖ ^ 2 else 0) := by
      unfold fsum
      rw [tsum_eq_single (Cover.root G h)]
      · simp
      · intro i hi; simp [hi]
    rw [h4]
    refine fsum_le ((hasSum_ite_eq (Cover.root G h) ((σ * (D h - x) - ∑ γ, s γ) * ‖ψ (Cover.root G h)‖ ^ 2)).summable.congr fun i => ?_)
      (summ_coef (L2.summable ψ) fun i => coefX_bound _ B s i) fun i hi => ?_
    · split
      · next h5 => rw [h5]
      · rfl
    · split
      · next h5 =>
        subst h5
        refine le_of_eq ?_
        have h6 (γ : G.Port h) : coefX B s (Cover.root G h) γ = s γ := by
          rw [coefX, ite_eq_left (entry_of_head Cover.proj_root (by simp [Cover.root]))]
        simp only [h6]
      · exact mul_nonneg (hm.le.trans (sum_coef c hm' hi)) (by positivity)
  set A := fsum h (fun i => ‖ψ i‖ ^ 2) with hA
  have hA0 : 0 ≤ A := fsum_nonneg fun i => by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  set N : ℝ := Fintype.card (G.Port h) * Fintype.card (Fo h) * A with hN
  have hN0 : 0 ≤ N := by positivity
  have ht0 : 0 < ε / (N + 1) := by positivity
  have h4 := form_le hG U hψ hg c ht0 hC'
  simp only [h1, sum_const_zero, mul_zero, add_zero] at h4
  rw [h2] at h4
  have h5 : (Fintype.card (G.Port h) : ℝ) * (Fintype.card (Fo h) * (ε / (N + 1) * A)) ≤ ε := by
    have h6 : (Fintype.card (G.Port h) : ℝ) * (Fintype.card (Fo h) * (ε / (N + 1) * A)) = ε * (N / (N + 1)) := by rw [hN]; ring
    rw [h6]
    have h7 : N / (N + 1) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
    nlinarith
  linarith

end Multigraph

end JacobiGaps
