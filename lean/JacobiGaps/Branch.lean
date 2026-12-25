import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.Basic
import JacobiGaps.System

/-!
# A form of the implicit function theorem

The number of equations is the number of unknowns, and it suffices that the derivative in the unknowns is injective.
-/

open Filter Topology

namespace JacobiGaps

variable {P X : Type*} [NormedAddCommGroup P] [NormedSpace ℂ P] [FiniteDimensional ℂ P] [NormedAddCommGroup X] [NormedSpace ℂ X]
  [FiniteDimensional ℂ X]

omit [FiniteDimensional ℂ P] in
theorem isInvertible_of_injective {A : X →L[ℂ] X} (h : ∀ d, A d = 0 → d = 0) : A.IsInvertible := by
  have h1 : Function.Injective (A : X →ₗ[ℂ] X) := (injective_iff_map_eq_zero _).2 h
  exact ⟨(LinearEquiv.ofInjectiveEndo (A : X →ₗ[ℂ] X) h1).toContinuousLinearEquiv, by ext; rfl⟩

theorem exists_smooth_branch {F : P × X → X} {p₀ : P} {x₀ : X} (hF : ContDiffAt ℂ 1 F (p₀, x₀)) (h0 : F (p₀, x₀) = 0)
    (hi : ∀ d, fderiv ℂ F (p₀, x₀) (0, d) = 0 → d = 0) :
    ∃ N : P → X, N p₀ = x₀ ∧ ∀ᶠ p in 𝓝 p₀, DifferentiableAt ℂ N p ∧ F (p, N p) = 0 ∧ DifferentiableAt ℂ F (p, N p) ∧
      ∀ d, fderiv ℂ F (p, N p) (0, d) = 0 → d = 0 := by
  have : CompleteSpace P := FiniteDimensional.complete ℂ P
  have : CompleteSpace X := FiniteDimensional.complete ℂ X
  have hs : ∀ᶠ q in 𝓝 (p₀, x₀), HasStrictFDerivAt F (fderiv ℂ F q) q := by
    filter_upwards [hF.eventually (by simp)] with q hq using hq.hasStrictFDerivAt one_ne_zero
  have hf := hs.self_of_nhds
  have hinv : (fderiv ℂ F (p₀, x₀) ∘L .inr ℂ P X).IsInvertible := isInvertible_of_injective hi
  have hc := hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hinv
  set N := hf.implicitFunctionOfProdDomain hinv with hN
  have hN0 : N p₀ = x₀ := hc.self_of_nhds.1 rfl
  have hcont : ContinuousAt (fun q => fderiv ℂ F q ∘L .inr ℂ P X) (p₀, x₀) := by
    have h1 : ContinuousAt (fderiv ℂ F) (p₀, x₀) := hF.continuousAt_fderiv one_ne_zero
    exact h1.clm_comp continuousAt_const
  have hinv' : ∀ᶠ q in 𝓝 (p₀, x₀), (fderiv ℂ F q ∘L .inr ℂ P X).IsInvertible :=
    hcont.eventually (isOpen_isInvertible.mem_nhds hinv)
  have ht : Tendsto (fun p => (p, N p)) (𝓝 p₀) (𝓝 (p₀, x₀)) := tendsto_id.prodMk_nhds (hf.tendsto_implicitFunctionOfProdDomain hinv)
  have h1 := hf.eventually_apply_implicitFunctionOfProdDomain hinv
  refine ⟨N, hN0, ?_⟩
  filter_upwards [ht.eventually hs, ht.eventually hinv', h1, h1.eventually_nhds, ht.eventually hc.eventually_nhds] with p h2 h3 h4 h5 h6
  have h7 : F (p, N p) = 0 := by rw [h4, h0]
  -- near `p` the function `N` is the implicit function at the point `(p, N p)`
  have hc' := h2.eventually_apply_eq_iff_implicitFunctionOfProdDomain h3
  have hd := h2.hasStrictFDerivAt_implicitFunctionOfProdDomain h3
  have ht' : Tendsto (fun p' => (p', h2.implicitFunctionOfProdDomain h3 p')) (𝓝 p) (𝓝 (p, N p)) :=
    tendsto_id.prodMk_nhds (h2.tendsto_implicitFunctionOfProdDomain h3)
  have h8 : N =ᶠ[𝓝 p] h2.implicitFunctionOfProdDomain h3 := by
    filter_upwards [ht'.eventually h6, h2.eventually_apply_implicitFunctionOfProdDomain h3] with p' h9 h10
    exact h9.1 (by rw [h10, h7, h0])
  refine ⟨(hd.hasFDerivAt.congr_of_eventuallyEq h8).differentiableAt, h7, h2.hasFDerivAt.differentiableAt, fun d hd0 => ?_⟩
  obtain ⟨A, hA⟩ := h3
  have h9 : A d = 0 := by
    have := congrArg (fun B : X →L[ℂ] X => B d) hA
    exact this.trans hd0
  simpa using h9

omit [FiniteDimensional ℂ P] [FiniteDimensional ℂ X] in
/-- The derivative along a line in the unknowns. -/
theorem hasDerivAt_line {F : P × X → X} {p : P} {x d : X} (h : DifferentiableAt ℂ F (p, x)) :
    HasDerivAt (fun t : ℂ => F (p, x + t • d)) (fderiv ℂ F (p, x) (0, d)) 0 := by
  have h1 : HasDerivAt (fun t : ℂ => (p, x + t • d)) ((0 : P), d) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add x
  have h2 : HasFDerivAt F (fderiv ℂ F (p, x)) (p, x + (0 : ℂ) • d) := by simpa using h.hasFDerivAt
  exact h2.comp_hasDerivAt (0 : ℂ) h1

end JacobiGaps
