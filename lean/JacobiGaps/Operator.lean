import JacobiGaps.Cover
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The periodic Jacobi operator on the universal cover

For potentials `D v` and weights `w e` the operator acts on square summable functions on the cover by
`(H ψ) x = D (proj x) * ψ x + ∑ (e incident to proj x), w e * ψ (step e x)`; see `jacobi_apply`.
-/

open scoped InnerProductSpace

namespace JacobiGaps

/-- Square summable complex functions. -/
noncomputable abbrev L2 (I : Type*) := lp (fun _ : I => ℂ) 2

section Pull

variable {I : Type*}

theorem memL2_iff {f : I → ℂ} : Memℓp f 2 ↔ Summable fun i => ‖f i‖ ^ 2 := by
  rw [memℓp_gen_iff (by norm_num)]
  simp

theorem L2.summable (x : L2 I) : Summable fun i => ‖x i‖ ^ 2 := memL2_iff.1 (lp.memℓp x)

theorem L2.norm_sq (x : L2 I) : ‖x‖ ^ 2 = ∑' i, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (p := 2) (by norm_num) x
  simpa using h

theorem L2.sum_apply {ι : Type*} (s : Finset ι) (f : ι → L2 I) (i : I) : (∑ k ∈ s, f k) i = ∑ k ∈ s, f k i := by
  rw [lp.coeFn_sum, Finset.sum_apply]

theorem L2.smul_apply (a : ℂ) (x : L2 I) (i : I) : (a • x) i = a * x i := rfl

theorem L2.add_apply (x y : L2 I) (i : I) : (x + y) i = x i + y i := rfl

theorem L2.sub_apply (x y : L2 I) (i : I) : (x - y) i = x i - y i := rfl

/-- The function `i ↦ x (f i)` for a permutation `f`, cut off outside the set `s`. -/
noncomputable def maskFun (s : I → Prop) [DecidablePred s] (f : I ≃ I) (x : L2 I) : L2 I :=
  ⟨fun i => if s i then x (f i) else 0, memL2_iff.2 <| by
    refine Summable.of_nonneg_of_le (fun i => by positivity) (fun i => ?_) ((f.summable_iff).2 (L2.summable x))
    by_cases h : s i <;> simp [h]⟩

theorem maskFun_apply (s : I → Prop) [DecidablePred s] (f : I ≃ I) (x : L2 I) (i : I) :
    maskFun s f x i = if s i then x (f i) else 0 := rfl

theorem norm_maskFun_le (s : I → Prop) [DecidablePred s] (f : I ≃ I) (x : L2 I) : ‖maskFun s f x‖ ≤ ‖x‖ := by
  refine le_of_sq_le_sq ?_ (norm_nonneg _)
  rw [L2.norm_sq, L2.norm_sq, ← f.tsum_eq fun i => ‖x i‖ ^ 2]
  refine Summable.tsum_le_tsum (fun i => ?_) (L2.summable _) ((f.summable_iff).2 (L2.summable x))
  rw [maskFun_apply]
  by_cases h : s i <;> simp [h]

/-- The operator `x ↦ (i ↦ x (f i))` for a permutation `f`, cut off outside the set `s`. -/
noncomputable def maskPull (s : I → Prop) [DecidablePred s] (f : I ≃ I) : L2 I →L[ℂ] L2 I :=
  LinearMap.mkContinuous
    { toFun := maskFun s f
      map_add' := fun x y => by
        ext i
        rw [lp.coeFn_add, Pi.add_apply, maskFun_apply, maskFun_apply, maskFun_apply, lp.coeFn_add, Pi.add_apply]
        by_cases h : s i <;> simp [h]
      map_smul' := fun a x => by
        ext i
        rw [RingHom.id_apply, lp.coeFn_smul, Pi.smul_apply, maskFun_apply, maskFun_apply, lp.coeFn_smul, Pi.smul_apply]
        by_cases h : s i <;> simp [h] }
    1 (fun x => by rw [one_mul]; exact norm_maskFun_le s f x)

@[simp] theorem maskPull_apply (s : I → Prop) [DecidablePred s] (f : I ≃ I) (x : L2 I) (i : I) :
    maskPull s f x i = if s i then x (f i) else 0 := rfl

theorem maskPull_isSelfAdjoint (s : I → Prop) [DecidablePred s] (f : I ≃ I) (hf : ∀ i, f (f i) = i)
    (hs : ∀ i, s (f i) ↔ s i) : IsSelfAdjoint (maskPull s f) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro x y
  change ⟪maskPull s f x, y⟫_ℂ = ⟪x, maskPull s f y⟫_ℂ
  rw [lp.inner_eq_tsum, lp.inner_eq_tsum, ← f.tsum_eq]
  refine tsum_congr fun i => ?_
  rw [maskPull_apply, maskPull_apply, hf]
  by_cases h : s i <;> simp [h, hs]

theorem isSelfAdjoint_real_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℝ)
    {T : H →L[ℂ] H} (hT : IsSelfAdjoint T) : IsSelfAdjoint ((r : ℂ) • T) :=
  IsSelfAdjoint.smul (Complex.conj_ofReal r) hT

theorem isSelfAdjoint_sum_smul {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Fintype ι]
    (r : ι → ℝ) (T : ι → H →L[ℂ] H) (hT : ∀ i, IsSelfAdjoint (T i)) : IsSelfAdjoint (∑ i, (r i : ℂ) • T i) :=
  isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_real_smul (r i) (hT i)

theorem isSelfAdjoint_add_clm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {S T : H →L[ℂ] H} (hS : IsSelfAdjoint S) (hT : IsSelfAdjoint T) : IsSelfAdjoint (S + T) := hS.add hT

theorem fibreProj_isSelfAdjoint_aux (s : I → Prop) [DecidablePred s] : IsSelfAdjoint (maskPull s (Equiv.refl I)) :=
  maskPull_isSelfAdjoint _ _ (fun _ => rfl) fun _ => Iff.rfl

end Pull

namespace Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {v₀ : V}

/-- The projection onto the functions that live on the fibre over `v`. -/
noncomputable def fibreProj (G : Multigraph V E) (v₀ v : V) : L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) :=
  maskPull (fun x => x.proj = v) (Equiv.refl _)

/-- The adjacency operator of the lifts of the edge `e`. -/
noncomputable def edgeOp (G : Multigraph V E) (v₀ : V) (e : E) : L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) :=
  maskPull (fun x => G.Inc e x.proj) (Cover.stepEquiv e)

variable [Fintype V] [Fintype E]

/-- The periodic Jacobi operator with potential `D` and weights `w` on the universal cover of `G`. -/
noncomputable def jacobi (G : Multigraph V E) (v₀ : V) (D : V → ℝ) (w : E → ℝ) :
    L2 (G.Cover v₀) →L[ℂ] L2 (G.Cover v₀) :=
  ∑ v, (D v : ℂ) • G.fibreProj v₀ v + ∑ e, (w e : ℂ) • G.edgeOp v₀ e

theorem jacobi_apply (D : V → ℝ) (w : E → ℝ) (ψ : L2 (G.Cover v₀)) (x : G.Cover v₀) :
    G.jacobi v₀ D w ψ x = D x.proj * ψ x + ∑ e with G.Inc e x.proj, (w e : ℂ) * ψ (x.step e) := by
  have h1 : (∑ v, (D v : ℂ) • G.fibreProj v₀ v) ψ x = D x.proj * ψ x := by
    rw [_root_.sum_apply, L2.sum_apply, Finset.sum_eq_single x.proj]
    · rw [_root_.smul_apply, L2.smul_apply, fibreProj, maskPull_apply, ite_eq_left rfl]; rfl
    · intro v _ hv
      rw [_root_.smul_apply, L2.smul_apply, fibreProj, maskPull_apply, ite_eq_right hv.symm, mul_zero]
    · exact fun h => absurd (Finset.mem_univ _) h
  have h2 : (∑ e, (w e : ℂ) • G.edgeOp v₀ e) ψ x = ∑ e with G.Inc e x.proj, (w e : ℂ) * ψ (x.step e) := by
    rw [_root_.sum_apply, L2.sum_apply, Finset.sum_filter]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [_root_.smul_apply, L2.smul_apply, edgeOp, maskPull_apply, mul_ite, mul_zero]; rfl
  rw [jacobi, _root_.add_apply, L2.add_apply, h1, h2]

theorem jacobi_isSelfAdjoint (D : V → ℝ) (w : E → ℝ) : IsSelfAdjoint (G.jacobi v₀ D w) := by
  have h1 : IsSelfAdjoint (∑ v, (D v : ℂ) • G.fibreProj v₀ v) :=
    isSelfAdjoint_sum_smul D _ fun v => fibreProj_isSelfAdjoint_aux _
  have h2 : IsSelfAdjoint (∑ e, (w e : ℂ) • G.edgeOp v₀ e) :=
    isSelfAdjoint_sum_smul w _ fun e => maskPull_isSelfAdjoint _ _ (Cover.step_step e) fun x => Cover.inc_proj_step
  rw [jacobi]
  exact isSelfAdjoint_add_clm h1 h2

theorem continuous_jacobi : Continuous fun θ : (V → ℝ) × (E → ℝ) => G.jacobi v₀ θ.1 θ.2 := by
  unfold jacobi
  fun_prop

end Multigraph

end JacobiGaps
