import JacobiGaps.Cycle
import JacobiGaps.Phase

/-!
# Solutions on disjoint cycles

If only the edges of disjoint cycles have a weight, a solution is given by the values `R i` and `L i` on the darts `r i` and `l i`.
-/

open Complex

namespace JacobiGaps.Multigraph.CycleIn

variable {V E : Type*} {G : Multigraph V E} {I : Type*} (C : G.CycleIn I)

open Classical in
/-- The values `R i` on `r i`, `L i` on `l i`, `g i` on the other darts that end at `c i`, and `0` on all other darts. -/
noncomputable def sol (R L g : I → ℂ) (γ : E × Bool) : ℂ :=
  if h : ∃ i, γ = C.r i then R h.choose else if h : ∃ i, γ = C.l i then L h.choose else
    if h : ∃ i, G.tgt γ = C.c i then g h.choose else 0

theorem sol_r (R L g : I → ℂ) (i : I) : C.sol R L g (C.r i) = R i := by
  have h : ∃ k, C.r i = C.r k := ⟨i, rfl⟩
  rw [sol, dite_eq_left h, ← C.r_inj h.choose_spec]

theorem sol_l (R L g : I → ℂ) (i : I) : C.sol R L g (C.l i) = L i := by
  have h : ∃ k, C.l i = C.l k := ⟨i, rfl⟩
  have h' : ¬ ∃ k, C.l i = C.r k := fun ⟨k, hk⟩ => C.r_ne_l k i hk.symm
  rw [sol, dite_eq_right h', dite_eq_left h, ← C.l_inj h.choose_spec]

theorem sol_other (R L g : I → ℂ) {γ : E × Bool} (h1 : ¬ C.On γ.1) {i : I} (h2 : G.tgt γ = C.c i) : C.sol R L g γ = g i := by
  have h3 : ¬ ∃ k, γ = C.r k := fun ⟨k, hk⟩ => h1 (hk ▸ C.on_r k)
  have h4 : ¬ ∃ k, γ = C.l k := fun ⟨k, hk⟩ => h1 (hk ▸ C.on_l k)
  have h : ∃ k, G.tgt γ = C.c k := ⟨i, h2⟩
  rw [sol, dite_eq_right h3, dite_eq_right h4, dite_eq_left h, ← C.c_inj (h2.symm.trans h.choose_spec)]

theorem sol_off (R L g : I → ℂ) {γ : E × Bool} (h2 : ∀ i, G.tgt γ ≠ C.c i) : C.sol R L g γ = 0 := by
  have h3 : ¬ ∃ k, γ = C.r k := fun ⟨k, hk⟩ => h2 k (hk ▸ C.tgt_r k)
  have h4 : ¬ ∃ k, γ = C.l k := fun ⟨k, hk⟩ => h2 k (hk ▸ C.tgt_l k)
  have h : ¬ ∃ k, G.tgt γ = C.c k := fun ⟨k, hk⟩ => h2 k hk
  rw [sol, dite_eq_right h3, dite_eq_right h4, dite_eq_right h]

/-- The four kinds of darts. -/
theorem dart_cases (γ : E × Bool) : (∃ i, γ = C.r i) ∨ (∃ i, γ = C.l i) ∨ (¬ C.On γ.1 ∧ ∃ i, G.tgt γ = C.c i) ∨ ∀ i, G.tgt γ ≠ C.c i := by
  by_cases h : C.On γ.1
  · rcases C.on_cases h with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  · by_cases h2 : ∃ i, G.tgt γ = C.c i
    · exact Or.inr (Or.inr (Or.inl ⟨h, h2⟩))
    · exact Or.inr (Or.inr (Or.inr fun i hi => h2 ⟨i, hi⟩))

open Classical in
/-- Weight one on the cycles, weight zero elsewhere. -/
noncomputable def wt (e : E) : ℝ := if C.On e then 1 else 0

theorem wt_nonneg (e : E) : 0 ≤ C.wt e := by unfold wt; split <;> norm_num

theorem wt_r (i : I) : C.wt (C.r i).1 = 1 := by unfold wt; rw [ite_eq_left (C.on_r i)]

theorem wt_l (i : I) : C.wt (C.l i).1 = 1 := by unfold wt; rw [ite_eq_left (C.on_l i)]

theorem wt_off {e : E} (h : ¬ C.On e) : C.wt e = 0 := by unfold wt; rw [ite_eq_right h]

variable [DecidableEq V] [Fintype E] [DecidableEq E]

theorem outSum_wt (m : Darts E) (i : I) :
    G.outSum (fun e => (C.wt e : ℂ)) m (C.c i) = m (C.r (C.σ i)) + m (C.l (C.σ.symm i)) := by
  rw [← C.sum_on, outSum]
  refine Finset.sum_congr rfl fun γ _ => ?_
  unfold wt; split <;> simp

variable [Fintype I]

/-- The equations for the values on the cycles. -/
structure IsCyc (t R L g : I → ℂ) : Prop where
  hR : ∀ i, R i * (t i - R (C.σ i)) = 1
  hL : ∀ i, L i * (t i - L (C.σ.symm i)) = 1
  hg : ∀ i, g i * (t i - R (C.σ i) - L (C.σ.symm i)) = 1

theorem zeta_sol {D : V → ℝ} {z : ℂ} (R L g : I → ℂ) (i : I) :
    G.zeta (par C.supp D C.wt z) (C.sol R L g) (C.c i) = D (C.c i) - z - R (C.σ i) - L (C.σ.symm i) := by
  have h1 := C.outSum_wt (C.sol R L g) i
  rw [sol_r, sol_l] at h1
  simp only [zeta, par, C.c_mem, ite_true, one_mul, h1]
  ring

omit [DecidableEq E] in
theorem zeta_off {D : V → ℝ} {z : ℂ} {a : E → ℝ} (m : Darts E) {v : V} (hv : v ∉ C.supp) :
    G.zeta (par C.supp D a z) m v = 1 := by
  simp [zeta, par, hv]

theorem sys_sol {D : V → ℝ} {z : ℂ} {t R L g : I → ℂ} (h : C.IsCyc t R L g) (ht : ∀ i, D (C.c i) - z = t i) :
    G.Sys (par C.supp D C.wt z) (C.sol R L g) := by
  intro γ
  have h0 : ∀ i, (par C.supp D C.wt z).2.1 (C.c i) = 1 := fun i => by simp [par, C.c_mem]
  have h0' : ∀ e, (par C.supp D C.wt z).2.2 e = C.wt e := fun e => rfl
  unfold eqn
  simp only
  rcases C.dart_cases γ with ⟨i, rfl⟩ | ⟨i, rfl⟩ | ⟨h1, i, h2⟩ | h1
  · rw [C.tgt_r, h0, h0', C.zeta_sol, C.rev_r, sol_r, sol_l, wt_r, ht]
    push_cast; linear_combination h.hR i
  · rw [C.tgt_l, h0, h0', C.zeta_sol, C.rev_l, sol_l, sol_r, wt_l, ht]
    push_cast; linear_combination h.hL i
  · rw [h2, h0, h0', C.zeta_sol, C.sol_other _ _ _ h1 h2, C.wt_off h1, ht]
    push_cast; linear_combination h.hg i
  · have h2 : G.tgt γ ∉ C.supp := fun h => by
      obtain ⟨i, hi⟩ := C.mem_supp.1 h; exact h1 i hi.symm
    rw [C.sol_off _ _ _ h1]; simp [par, h2]

omit [Fintype E] [DecidableEq E] in
theorem kap_sol_r {D : V → ℝ} {z : ℂ} (R L g : I → ℂ) (i : I) :
    kap (par C.supp D C.wt z) (C.sol R L g) (C.r (C.σ i)).1 = 1 - R (C.σ i) * L i := by
  rw [kap_eq, C.rev_r, Equiv.symm_apply_apply, sol_r, sol_l]
  simp [par, C.wt_r]

omit [Fintype E] [DecidableEq E] in
theorem kap_off {S : Finset V} {D : V → ℝ} {z : ℂ} {a : E → ℝ} (m : Darts E) {e : E} (h : a e = 0) :
    kap (par S D a z) m e = 1 := by
  simp [kap, par, h]

theorem slit_sol {D : V → ℝ} {z : ℂ} {R L g : I → ℂ}
    (h1 : ∀ i, D (C.c i) - z - R (C.σ i) - L (C.σ.symm i) ∈ slitPlane) (h2 : ∀ i, 1 - R (C.σ i) * L i ∈ slitPlane) :
    G.Slit (par C.supp D C.wt z) (C.sol R L g) := by
  refine ⟨fun v => ?_, fun e => ?_⟩
  · by_cases hv : v ∈ C.supp
    · obtain ⟨i, rfl⟩ := C.mem_supp.1 hv
      rw [C.zeta_sol]; exact h1 i
    · rw [C.zeta_off _ hv]; exact one_mem_slitPlane
  · by_cases he : C.On e
    · obtain ⟨i, rfl⟩ := he
      have := C.kap_sol_r (D := D) (z := z) R L g (C.σ.symm i)
      rw [Equiv.apply_symm_apply] at this
      rw [this]
      have := h2 (C.σ.symm i)
      rwa [Equiv.apply_symm_apply] at this
    · rw [kap_off _ (C.wt_off he)]; exact one_mem_slitPlane

/-- The phase of a solution on cycles. -/
theorem phase_sol [Fintype V] {D : V → ℝ} {z : ℂ} (R L g : I → ℂ) :
    G.phase (par C.supp D C.wt z) (C.sol R L g) =
      ∑ i, ((1 - R (C.σ i) * L i).arg - (D (C.c i) - z - R (C.σ i) - L (C.σ.symm i)).arg) := by
  classical
  have h1 : ∑ v, (G.zeta (par C.supp D C.wt z) (C.sol R L g) v).arg = ∑ i, (D (C.c i) - z - R (C.σ i) - L (C.σ.symm i)).arg := by
    rw [← Finset.sum_subset (Finset.subset_univ C.supp) fun v _ hv => by rw [C.zeta_off _ hv, Complex.arg_one], supp,
      Finset.sum_image fun i _ k _ h => C.c_inj h]
    exact Finset.sum_congr rfl fun i _ => by rw [← C.zeta_sol R L g i]; rfl
  have h2 : ∑ e, (kap (par C.supp D C.wt z) (C.sol R L g) e).arg = ∑ i, (1 - R (C.σ i) * L i).arg := by
    have h3 : Function.Injective fun i => (C.r (C.σ i)).1 := C.e_inj.comp C.σ.injective
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image fun i => (C.r (C.σ i)).1)), Finset.sum_image fun i _ k _ h => h3 h]
    · exact Finset.sum_congr rfl fun i _ => by rw [C.kap_sol_r]
    · intro e _ he
      have h4 : ¬ C.On e := by
        rintro ⟨i, rfl⟩
        exact he (Finset.mem_image.2 ⟨C.σ.symm i, Finset.mem_univ _, by rw [Equiv.apply_symm_apply]⟩)
      rw [kap_off _ (C.wt_off h4), Complex.arg_one]
  rw [phase, h1, h2, Finset.sum_sub_distrib]
  ring

end JacobiGaps.Multigraph.CycleIn
