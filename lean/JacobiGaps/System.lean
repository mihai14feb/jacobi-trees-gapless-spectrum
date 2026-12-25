import JacobiGaps.Cover
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination

/-!
# The equations for the continued fractions on a graph

The unknowns are complex numbers `m γ`, one for every dart (directed edge) `γ`. The parameters are `P v`, `r v` and `a e`. With
`ζ v = P v - r v * ∑ (γ starts at v), a γ * m γ` the equations are `m γ * (ζ v + r v * a γ * m (rev γ)) = r v`, where `v` is
the vertex where `γ` ends. For `r = 1`, `P v = D v - z` and `a e = (w e)²` they describe the Green function of the periodic
Jacobi operator. If `r v = 0` and `P v = 1`, the vertex `v` is switched off.
-/

open Complex Filter Topology

namespace JacobiGaps

/-- The parameters `(P, r, a)`. -/
abbrev Par (V E : Type*) := (V → ℂ) × (V → ℂ) × (E → ℂ)

/-- One complex number for every dart. A dart is an edge together with a direction. -/
abbrev Darts (E : Type*) := E × Bool → ℂ

namespace Multigraph

variable {V E : Type*} (G : Multigraph V E)

/-- The vertex where a dart starts. -/
def src (γ : E × Bool) : V := if γ.2 then G.fst γ.1 else G.snd γ.1

/-- The vertex where a dart ends. -/
def tgt (γ : E × Bool) : V := if γ.2 then G.snd γ.1 else G.fst γ.1

/-- The dart with the opposite direction. -/
def _root_.JacobiGaps.rev (γ : E × Bool) : E × Bool := (γ.1, !γ.2)

@[simp] theorem _root_.JacobiGaps.rev_rev (γ : E × Bool) : rev (rev γ) = γ := by simp [rev]

@[simp] theorem _root_.JacobiGaps.rev_fst (γ : E × Bool) : (rev γ).1 = γ.1 := rfl

theorem _root_.JacobiGaps.rev_ne (γ : E × Bool) : rev γ ≠ γ := by
  obtain ⟨e, b⟩ := γ; cases b <;> simp [rev]

@[simp] theorem src_rev (γ : E × Bool) : G.src (rev γ) = G.tgt γ := by
  obtain ⟨e, b⟩ := γ; cases b <;> rfl

@[simp] theorem tgt_rev (γ : E × Bool) : G.tgt (rev γ) = G.src γ := by
  obtain ⟨e, b⟩ := γ; cases b <;> rfl

variable [DecidableEq V] [Fintype E]

/-- The sum of `a γ * m γ` over the darts that start at `v`. -/
noncomputable def outSum (a : E → ℂ) (m : Darts E) (v : V) : ℂ := ∑ γ with G.src γ = v, a γ.1 * m γ

/-- The denominators. For the Jacobi operator `1 / ζ v` is the diagonal Green function. -/
noncomputable def zeta (p : Par V E) (m : Darts E) (v : V) : ℂ := p.1 v - p.2.1 v * G.outSum p.2.2 m v

/-- The factor that belongs to an edge. -/
noncomputable def _root_.JacobiGaps.kap (p : Par V E) (m : Darts E) (e : E) : ℂ := 1 - p.2.2 e * m (e, true) * m (e, false)

/-- The left side minus the right side of the equations. -/
noncomputable def eqn (q : Par V E × Darts E) (γ : E × Bool) : ℂ :=
  q.2 γ * (G.zeta q.1 q.2 (G.tgt γ) + q.1.2.1 (G.tgt γ) * q.1.2.2 γ.1 * q.2 (rev γ)) - q.1.2.1 (G.tgt γ)

/-- `m` solves the equations with parameters `p`. -/
def Sys (p : Par V E) (m : Darts E) : Prop := ∀ γ, G.eqn (p, m) γ = 0

/-- The derivative of the equations with respect to `m`, in the direction `d`. -/
noncomputable def lin (p : Par V E) (m d : Darts E) (γ : E × Bool) : ℂ :=
  d γ * (G.zeta p m (G.tgt γ) + p.2.1 (G.tgt γ) * p.2.2 γ.1 * m (rev γ)) +
    m γ * (p.2.1 (G.tgt γ) * (p.2.2 γ.1 * d (rev γ) - G.outSum p.2.2 d (G.tgt γ)))

/-- The linearised equations have only the zero solution. -/
def Nondeg (p : Par V E) (m : Darts E) : Prop := ∀ d, (∀ γ, G.lin p m d γ = 0) → d = 0

variable {G}

theorem Sys.eq {p : Par V E} {m : Darts E} (h : G.Sys p m) (γ : E × Bool) :
    m γ * (G.zeta p m (G.tgt γ) + p.2.1 (G.tgt γ) * p.2.2 γ.1 * m (rev γ)) = p.2.1 (G.tgt γ) :=
  sub_eq_zero.1 (h γ)

omit [DecidableEq V] [Fintype E] in
theorem _root_.JacobiGaps.kap_eq (p : Par V E) (m : Darts E) (γ : E × Bool) :
    kap p m γ.1 = 1 - p.2.2 γ.1 * m γ * m (rev γ) := by
  obtain ⟨e, b⟩ := γ; cases b <;> simp [kap, rev, mul_right_comm]

theorem Sys.zeta_mul {p : Par V E} {m : Darts E} (h : G.Sys p m) (γ : E × Bool) :
    m γ * G.zeta p m (G.tgt γ) = p.2.1 (G.tgt γ) * kap p m γ.1 := by
  rw [kap_eq]; linear_combination h.eq γ

variable [Fintype V]

theorem _root_.JacobiGaps.isOpen_isInvertible {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] :
    IsOpen {A : X →L[ℂ] X | A.IsInvertible} := ContinuousLinearEquiv.isOpen

theorem contDiff_eqn {n : WithTop ℕ∞} : ContDiff ℂ n G.eqn := by
  refine contDiff_pi.2 fun γ => ?_
  unfold eqn zeta outSum
  fun_prop

omit [Fintype V] in
theorem hasDerivAt_eqn_line (p : Par V E) (m d : Darts E) (γ : E × Bool) :
    HasDerivAt (fun t : ℂ => G.eqn (p, m + t • d) γ) (G.lin p m d γ) 0 := by
  have h1 (γ : E × Bool) : HasDerivAt (fun t : ℂ => (m + t • d) γ) (d γ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (d γ)).const_add (m γ)
  have h2 (v : V) : HasDerivAt (fun t : ℂ => G.outSum p.2.2 (m + t • d) v) (G.outSum p.2.2 d v) 0 := by
    unfold outSum
    exact HasDerivAt.fun_sum fun γ _ => (h1 γ).const_mul _
  have h3 := ((h1 γ).mul ((((h2 (G.tgt γ)).const_mul (p.2.1 (G.tgt γ))).const_sub (p.1 (G.tgt γ))).add
    ((h1 (rev γ)).const_mul (p.2.1 (G.tgt γ) * p.2.2 γ.1)))).sub_const (p.2.1 (G.tgt γ))
  refine h3.congr_deriv ?_
  simp only [lin, zeta, zero_smul, add_zero, Pi.add_apply, Pi.zero_apply]
  ring

theorem fderiv_eqn_inr (p : Par V E) (m d : Darts E) : fderiv ℂ G.eqn (p, m) (0, d) = G.lin p m d := by
  have h0 : HasDerivAt (fun t : ℂ => ((p, m + t • d) : Par V E × Darts E)) (0, d) 0 := by
    refine (hasDerivAt_const _ _).prodMk ?_
    simpa using ((hasDerivAt_id (0 : ℂ)).smul_const d).const_add m
  have h1 : HasFDerivAt G.eqn (fderiv ℂ G.eqn (p, m)) ((fun t : ℂ => ((p, m + t • d) : Par V E × Darts E)) 0) := by
    simpa using ((contDiff_eqn (G := G) (n := 1)).differentiable one_ne_zero (p, m)).hasFDerivAt
  have h2 := h1.comp_hasDerivAt (0 : ℂ) h0
  funext γ
  exact ((hasDerivAt_pi.1 h2 γ).unique (hasDerivAt_eqn_line p m d γ))

variable (G) in
/-- The derivative of the equations with respect to `m`. -/
noncomputable def dm (q : Par V E × Darts E) : Darts E →L[ℂ] Darts E :=
  fderiv ℂ G.eqn q ∘L .inr ℂ (Par V E) (Darts E)

theorem dm_apply (p : Par V E) (m d : Darts E) : G.dm (p, m) d = G.lin p m d := by
  simp only [dm, ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  exact fderiv_eqn_inr p m d

theorem continuous_dm : Continuous G.dm :=
  ((contDiff_eqn (G := G) (n := 1)).continuous_fderiv one_ne_zero).clm_comp continuous_const

theorem nondeg_iff (p : Par V E) (m : Darts E) : G.Nondeg p m ↔ (G.dm (p, m)).IsInvertible := by
  constructor
  · intro h
    have h1 : Function.Injective (G.dm (p, m)).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro d hd
      refine h d fun γ => ?_
      rw [← dm_apply]; exact congrFun hd γ
    exact ⟨(LinearEquiv.ofInjectiveEndo _ h1).toContinuousLinearEquiv, by ext; rfl⟩
  · rintro ⟨e, he⟩ d hd
    have h1 : e d = 0 := by
      have : G.dm (p, m) d = 0 := by rw [dm_apply]; exact funext hd
      rw [← he] at this; exact this
    exact e.map_eq_zero_iff.1 h1

theorem eventually_nondeg {p : Par V E} {m : Darts E} (h : G.Nondeg p m) :
    ∀ᶠ q in 𝓝 (p, m), G.Nondeg q.1 q.2 := by
  have h1 : ∀ᶠ A in 𝓝 (G.dm (p, m)), A.IsInvertible := isOpen_isInvertible.mem_nhds ((nondeg_iff p m).1 h)
  exact (continuous_dm.continuousAt.eventually h1).mono fun q hq => (nondeg_iff q.1 q.2).2 hq

/-- Solutions with nondegenerate linearisation continue to nearby parameters. -/
theorem Sys.exists_branch {p₀ : Par V E} {m₀ : Darts E} (h : G.Sys p₀ m₀) (hn : G.Nondeg p₀ m₀) :
    ∃ M : Par V E → Darts E, M p₀ = m₀ ∧ DifferentiableAt ℂ M p₀ ∧ (∀ᶠ p in 𝓝 p₀, ContinuousAt M p) ∧
      (∀ᶠ p in 𝓝 p₀, G.Sys p (M p) ∧ G.Nondeg p (M p)) ∧ ∀ᶠ q in 𝓝 (p₀, m₀), G.Sys q.1 q.2 → M q.1 = q.2 := by
  have hf : HasStrictFDerivAt G.eqn (fderiv ℂ G.eqn (p₀, m₀)) (p₀, m₀) :=
    (contDiff_eqn (G := G) (n := 1)).contDiffAt.hasStrictFDerivAt one_ne_zero
  have hi := (nondeg_iff p₀ m₀).1 hn
  have h0 : G.eqn (p₀, m₀) = 0 := funext h
  have hd := hf.hasStrictFDerivAt_implicitFunctionOfProdDomain hi
  have hc := hf.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi
  have hM : hf.implicitFunctionOfProdDomain hi p₀ = m₀ := hc.self_of_nhds.1 rfl
  refine ⟨hf.implicitFunctionOfProdDomain hi, hM, hd.hasFDerivAt.differentiableAt, ?_, ?_, ?_⟩
  · obtain ⟨K, s, hs, hK⟩ := hd.exists_lipschitzOnWith
    filter_upwards [eventually_mem_nhds_iff.2 hs] with p hp using hK.continuousOn.continuousAt hp
  · have h1 := hf.eventually_apply_implicitFunctionOfProdDomain hi
    have h2 : Tendsto (fun p => (p, hf.implicitFunctionOfProdDomain hi p)) (𝓝 p₀) (𝓝 (p₀, m₀)) :=
      tendsto_id.prodMk_nhds (hf.tendsto_implicitFunctionOfProdDomain hi)
    filter_upwards [h1, h2.eventually (eventually_nondeg hn)] with p hp hp'
    exact ⟨fun γ => by rw [hp, h0]; rfl, hp'⟩
  · filter_upwards [hc] with q hq hs
    exact hq.1 (by rw [h0]; exact funext hs)

end Multigraph

end JacobiGaps
