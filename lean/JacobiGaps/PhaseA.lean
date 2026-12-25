import JacobiGaps.Phase

/-!
# The derivative of the phase in the weights
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [Fintype E] [Fintype V]

theorem hasDerivAt_phase_a {P r : V → ℂ} {a : ℝ → E → ℂ} {a' : E → ℂ} {m : ℝ → Darts E} {m' : Darts E} {s : ℝ}
    (ha : ∀ e, HasDerivAt (fun s => a s e) (a' e) s) (hm : ∀ γ, HasDerivAt (fun s => m s γ) (m' γ) s)
    (h : G.Sys (P, r, a s) (m s)) (hs : G.Slit (P, r, a s) (m s)) :
    HasDerivAt (fun s => G.phase (P, r, a s) (m s))
      (∑ v, r v * G.outSum a' (m s) v / G.zeta (P, r, a s) (m s) v -
        ∑ e, a' e * m s (e, true) * m s (e, false) / kap (P, r, a s) (m s) e).im s := by
  have hz (v : V) : HasDerivAt (fun s => G.zeta (P, r, a s) (m s) v)
      (-(r v * (G.outSum a' (m s) v + G.outSum (a s) m' v))) s := by
    have h1 : HasDerivAt (fun s => G.outSum (a s) (m s) v) (G.outSum a' (m s) v + G.outSum (a s) m' v) s := by
      unfold outSum
      rw [← Finset.sum_add_distrib]
      exact HasDerivAt.fun_sum fun γ _ => (ha γ.1).mul (hm γ)
    exact (h1.const_mul (r v)).const_sub (P v)
  have hk (e : E) : HasDerivAt (fun s => kap (P, r, a s) (m s) e)
      (-(a' e * m s (e, true) * m s (e, false) + a s e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false)))) s := by
    refine ((((ha e).mul (hm (e, true))).mul (hm (e, false))).const_sub 1).congr_deriv ?_
    simp only [Pi.mul_apply]; ring
  have h1 : HasDerivAt (fun s => -∑ v, log (G.zeta (P, r, a s) (m s) v) + ∑ e, log (kap (P, r, a s) (m s) e))
      (-∑ v, -(r v * (G.outSum a' (m s) v + G.outSum (a s) m' v)) / G.zeta (P, r, a s) (m s) v +
        ∑ e, -(a' e * m s (e, true) * m s (e, false) + a s e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false))) /
          kap (P, r, a s) (m s) e) s :=
    (HasDerivAt.fun_sum fun v _ => (hz v).clog_real (hs.1 v)).neg.add (HasDerivAt.fun_sum fun e _ => (hk e).clog_real (hs.2 e))
  have h2 := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h1
  refine (h2.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s => ?_)
  · rw [Complex.imCLM_apply]
    congr 1
    have h3 := h.critical hs m'
    simp only at h3
    have h4 (v : V) : -(r v * (G.outSum a' (m s) v + G.outSum (a s) m' v)) / G.zeta (P, r, a s) (m s) v =
        -(r v * G.outSum a' (m s) v / G.zeta (P, r, a s) (m s) v) - r v * G.outSum (a s) m' v / G.zeta (P, r, a s) (m s) v := by ring
    have h5 (e : E) : -(a' e * m s (e, true) * m s (e, false) + a s e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false))) /
        kap (P, r, a s) (m s) e = -(a' e * m s (e, true) * m s (e, false) / kap (P, r, a s) (m s) e) -
          a s e * (m' (e, true) * m s (e, false) + m s (e, true) * m' (e, false)) / kap (P, r, a s) (m s) e := by ring
    simp only [h4, h5]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_neg_distrib, Finset.sum_neg_distrib, h3]
    ring
  · simp [phase, Complex.im_sum, Complex.log_im]

end JacobiGaps.Multigraph
