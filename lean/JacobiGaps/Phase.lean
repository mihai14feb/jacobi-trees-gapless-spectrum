import JacobiGaps.System
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Algebra.BigOperators.Field

/-!
# The phase

`phase p m = -∑ v, arg (ζ v) + ∑ e, arg (κ e)`. Divided by `π` it is the integrated density of states times the number of
vertices. The logarithm behind it is critical in `m` at solutions of the equations, so its derivative along a curve of solutions
only sees the change of the parameters.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype E]

theorem outSum_add (a : E → ℂ) (m m' : Darts E) (v : V) :
    G.outSum a (m + m') v = G.outSum a m v + G.outSum a m' v := by
  simp [outSum, mul_add, Finset.sum_add_distrib]

theorem hasDerivAt_zeta {p : ℝ → Par V E} {m : ℝ → Darts E} {P' r' : V → ℂ} {m' : Darts E} {s : ℝ}
    (hP : ∀ v, HasDerivAt (fun s => (p s).1 v) (P' v) s) (hr : ∀ v, HasDerivAt (fun s => (p s).2.1 v) (r' v) s)
    (ha : ∀ s', (p s').2.2 = (p s).2.2) (hm : ∀ γ, HasDerivAt (fun s => m s γ) (m' γ) s) (v : V) :
    HasDerivAt (fun s => G.zeta (p s) (m s) v)
      (P' v - (r' v * G.outSum (p s).2.2 (m s) v + (p s).2.1 v * G.outSum (p s).2.2 m' v)) s := by
  have h1 : HasDerivAt (fun s' => G.outSum (p s').2.2 (m s') v) (G.outSum (p s).2.2 m' v) s := by
    simp only [ha]
    unfold outSum
    exact HasDerivAt.fun_sum fun γ _ => (hm γ).const_mul _
  exact (hP v).sub ((hr v).mul h1)

omit [DecidableEq V] [Fintype E] in
theorem hasDerivAt_kap {p : ℝ → Par V E} {m : ℝ → Darts E} {m' : Darts E} {s : ℝ}
    (ha : ∀ s', (p s').2.2 = (p s).2.2) (hm : ∀ γ, HasDerivAt (fun s => m s γ) (m' γ) s) (e : E) :
    HasDerivAt (fun s => kap (p s) (m s) e)
      (-((p s).2.2 e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false)))) s := by
  unfold kap
  simp only [ha]
  refine ((((hm (e, true)).const_mul ((p s).2.2 e)).mul (hm (e, false))).const_sub 1).congr_deriv ?_
  ring

variable [Fintype V]

/-- The phase of a solution. -/
noncomputable def phase (G : Multigraph V E) (p : Par V E) (m : Darts E) : ℝ :=
  -∑ v, (G.zeta p m v).arg + ∑ e, (kap p m e).arg

/-- All arguments in the definition of the phase are away from the cut of the logarithm. -/
def Slit (G : Multigraph V E) (p : Par V E) (m : Darts E) : Prop :=
  (∀ v, G.zeta p m v ∈ slitPlane) ∧ ∀ e, kap p m e ∈ slitPlane

omit [Fintype E] in
theorem sum_darts (f : E × Bool → ℂ) [Fintype E] : ∑ γ, f γ = ∑ e, (f (e, true) + f (e, false)) := by
  rw [Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun e _ => by rw [Fintype.sum_bool]

/-- The logarithm of the determinant is critical in `m` at solutions. -/
theorem Sys.critical {p : Par V E} {m : Darts E} (h : G.Sys p m) (hs : G.Slit p m) (d : Darts E) :
    ∑ v, p.2.1 v * G.outSum p.2.2 d v / G.zeta p m v =
      ∑ e, p.2.2 e * (d (e, true) * m (e, false) + m (e, true) * d (e, false)) / kap p m e := by
  have h1 (γ : E × Bool) : p.2.1 (G.src γ) * (p.2.2 γ.1 * d γ) / G.zeta p m (G.src γ) =
      p.2.2 γ.1 * d γ * m (rev γ) / kap p m γ.1 := by
    have h2 := h.zeta_mul (rev γ)
    rw [tgt_rev, rev_fst] at h2
    rw [div_eq_div_iff (slitPlane_ne_zero (hs.1 _)) (slitPlane_ne_zero (hs.2 _))]
    linear_combination (-(p.2.2 γ.1 * d γ)) * h2
  have h3 : ∑ v, p.2.1 v * G.outSum p.2.2 d v / G.zeta p m v =
      ∑ γ, p.2.1 (G.src γ) * (p.2.2 γ.1 * d γ) / G.zeta p m (G.src γ) := by
    rw [← Finset.sum_fiberwise Finset.univ G.src]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [outSum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun γ hγ => ?_
    rw [(Finset.mem_filter.1 hγ).2]
  rw [h3, Finset.sum_congr rfl fun γ _ => h1 γ, sum_darts]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [rev, Bool.not_true, Bool.not_false]
  ring

/-- The derivative of the phase along a curve of solutions with constant `a`. -/
theorem hasDerivAt_phase {p : ℝ → Par V E} {m : ℝ → Darts E} {P' r' : V → ℂ} {m' : Darts E} {s : ℝ}
    (hP : ∀ v, HasDerivAt (fun s => (p s).1 v) (P' v) s) (hr : ∀ v, HasDerivAt (fun s => (p s).2.1 v) (r' v) s)
    (ha : ∀ s', (p s').2.2 = (p s).2.2) (hm : ∀ γ, HasDerivAt (fun s => m s γ) (m' γ) s)
    (h : G.Sys (p s) (m s)) (hs : G.Slit (p s) (m s)) :
    HasDerivAt (fun s => G.phase (p s) (m s))
      (-(∑ v, (P' v - r' v * G.outSum (p s).2.2 (m s) v) / G.zeta (p s) (m s) v).im) s := by
  have h1 : HasDerivAt (fun s => -∑ v, log (G.zeta (p s) (m s) v) + ∑ e, log (kap (p s) (m s) e))
      (-∑ v, (P' v - (r' v * G.outSum (p s).2.2 (m s) v + (p s).2.1 v * G.outSum (p s).2.2 m' v)) / G.zeta (p s) (m s) v +
        ∑ e, -((p s).2.2 e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false))) / kap (p s) (m s) e) s :=
    (HasDerivAt.fun_sum fun v _ => (hasDerivAt_zeta hP hr ha hm v).clog_real (hs.1 v)).neg.add
      (HasDerivAt.fun_sum fun e _ => (hasDerivAt_kap ha hm e).clog_real (hs.2 e))
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [Complex.imCLM_apply, ← Complex.neg_im]
    congr 1
    have h3 := h.critical hs m'
    have h4 : ∑ e, -((p s).2.2 e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false))) / kap (p s) (m s) e =
        -∑ v, (p s).2.1 v * G.outSum (p s).2.2 m' v / G.zeta (p s) (m s) v := by
      rw [h3, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun e _ => by rw [neg_div]
    rw [h4, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  · simp [phase, Complex.im_sum, Complex.log_im]

theorem continuousAt_phase {q : Par V E × Darts E} (hs : G.Slit q.1 q.2) :
    ContinuousAt (fun q : Par V E × Darts E => G.phase q.1 q.2) q := by
  unfold phase
  refine ContinuousAt.add (ContinuousAt.neg (tendsto_finsetSum _ fun v _ => ?_)) (tendsto_finsetSum _ fun e _ => ?_)
  · exact (Complex.continuousAt_arg (hs.1 v)).comp (f := fun q : Par V E × Darts E => G.zeta q.1 q.2 v)
      (by unfold zeta outSum; fun_prop)
  · exact (Complex.continuousAt_arg (hs.2 e)).comp (f := fun q : Par V E × Darts E => kap q.1 q.2 e)
      (by unfold kap; fun_prop)

theorem eventually_slit {q : Par V E × Darts E} (hs : G.Slit q.1 q.2) : ∀ᶠ q' in 𝓝 q, G.Slit q'.1 q'.2 := by
  refine (eventually_all.2 fun v => ?_).and (eventually_all.2 fun e => ?_)
  · have : Continuous fun q : Par V E × Darts E => G.zeta q.1 q.2 v := by unfold zeta outSum; fun_prop
    exact this.continuousAt.eventually (isOpen_slitPlane.mem_nhds (hs.1 v))
  · have : Continuous fun q : Par V E × Darts E => kap q.1 q.2 e := by unfold kap; fun_prop
    exact this.continuousAt.eventually (isOpen_slitPlane.mem_nhds (hs.2 e))

end JacobiGaps.Multigraph
