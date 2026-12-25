import JacobiGaps.Scaling

/-!
# Conducting energies

`par S D a z` are the parameters of the Jacobi operator on the part of the graph spanned by `S`. A real energy is conducting for a solution
`m` if the diagonal Green functions have positive imaginary parts and if `m` is a limit of solutions that belong to energies in the upper
half plane. The second condition is expressed by `Cond.pos`: either `m γ` is in the open half plane or only finitely many walks
continue the dart `γ` inside `S`.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} (G : Multigraph V E) [DecidableEq V]

/-- The parameters for the vertex set `S`, potentials `D`, squared weights `a` and energy `z`. -/
noncomputable def _root_.JacobiGaps.par (S : Finset V) (D : V → ℝ) (a : E → ℝ) (z : ℂ) : Par V E :=
  (fun v => if v ∈ S then D v - z else 1, fun v => if v ∈ S then 1 else 0, fun e => a e)

/-- The dart `γ'` can follow the dart `γ` in a walk inside `S`. -/
def Foll (S : Finset V) (γ' γ : E × Bool) : Prop := G.tgt γ' ∈ S ∧ G.src γ' = G.tgt γ ∧ γ' ≠ rev γ

variable [Fintype E]

/-- `E₀` is a conducting energy for the solution `m`. -/
structure Cond (S : Finset V) (D : V → ℝ) (a : E → ℝ) (E₀ : ℝ) (m : Darts E) : Prop where
  sys : G.Sys (par S D a E₀) m
  nondeg : G.Nondeg (par S D a E₀) m
  dens : ∀ v ∈ S, (G.zeta (par S D a E₀) m v).im < 0
  pos : ∀ γ, G.tgt γ ∈ S → 0 < (m γ).im ∨ Acc (G.Foll S) γ

variable {G} {S : Finset V} {D : V → ℝ} {a : E → ℝ} {z : ℂ} {m : Darts E}

theorem Sys.eq_zero {p : Par V E} (h : G.Sys p m) {γ : E × Bool} (h1 : p.1 (G.tgt γ) = 1) (h2 : p.2.1 (G.tgt γ) = 0) :
    m γ = 0 := by
  have := h.eq γ
  simpa [zeta, h1, h2] using this

theorem Sys.off (h : G.Sys (par S D a z) m) {γ : E × Bool} (hγ : G.tgt γ ∉ S) : m γ = 0 :=
  h.eq_zero (by simp [par, hγ]) (by simp [par, hγ])

variable [DecidableEq E]

theorem outSum_sub (a : E → ℂ) (m : Darts E) (γ : E × Bool) :
    G.outSum a m (G.tgt γ) - a γ.1 * m (rev γ) = ∑ γ' with G.src γ' = G.tgt γ ∧ γ' ≠ rev γ, a γ'.1 * m γ' := by
  have h : rev γ ∈ Finset.univ.filter fun γ' => G.src γ' = G.tgt γ := by simp
  rw [outSum, ← Finset.sum_erase_add _ _ h, rev_fst, add_sub_cancel_right]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext γ'; simp [and_comm]

theorem Sys.im (h : G.Sys (par S D a z) m) {γ : E × Bool} (hγ : G.tgt γ ∈ S) :
    (m γ).im = normSq (m γ) * (z.im + ∑ γ' with G.src γ' = G.tgt γ ∧ γ' ≠ rev γ, a γ'.1 * (m γ').im) := by
  have h1 := h.eq γ
  have h2 : m γ * ((D (G.tgt γ) - z) - ∑ γ' with G.src γ' = G.tgt γ ∧ γ' ≠ rev γ, (a γ'.1 : ℂ) * m γ') = 1 := by
    rw [← outSum_sub (fun e => (a e : ℂ))]
    simp only [zeta, par, hγ, ite_true] at h1
    linear_combination h1
  have h3 : m γ ≠ 0 := left_ne_zero_of_mul_eq_one h2
  have h4 : normSq (m γ) ≠ 0 := fun h => h3 (normSq_eq_zero.1 h)
  have h5 := eq_inv_of_mul_eq_one_right h2
  have h6 := congrArg Complex.im h5
  rw [Complex.inv_im] at h6
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.im_sum, Complex.im_ofReal_mul] at h6
  rw [eq_div_iff h4] at h6
  linarith

omit [DecidableEq E] in
theorem Sys.ne_zero (h : G.Sys (par S D a z) m) {γ : E × Bool} (hγ : G.tgt γ ∈ S) : m γ ≠ 0 := by
  intro h0
  have h1 := h.eq γ
  simp [par, hγ, h0] at h1

/-- Below a finite tree the solution is real. -/
theorem Sys.im_eq_zero_of_acc {E₀ : ℝ} (h : G.Sys (par S D a E₀) m) {γ : E × Bool} (hγ : Acc (G.Foll S) γ) :
    (m γ).im = 0 := by
  induction hγ with
  | intro γ _ ih =>
    by_cases hS : G.tgt γ ∈ S
    · rw [h.im hS, Complex.ofReal_im, zero_add, Finset.sum_eq_zero, mul_zero]
      intro γ' hγ'
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.1 hγ').2
      by_cases h3 : G.tgt γ' ∈ S
      · rw [ih γ' ⟨h3, h1, h2⟩, mul_zero]
      · rw [h.off h3]; simp
    · rw [h.off hS]; simp

theorem Sys.im_nonneg {E₀ : ℝ} (h : G.Sys (par S D a E₀) m) (hp : ∀ γ, G.tgt γ ∈ S → 0 < (m γ).im ∨ Acc (G.Foll S) γ)
    (γ : E × Bool) : 0 ≤ (m γ).im := by
  by_cases hS : G.tgt γ ∈ S
  · rcases hp γ hS with h1 | h1
    · exact h1.le
    · exact (h.im_eq_zero_of_acc h1).ge
  · rw [h.off hS]; simp

/-- Either all darts that follow `γ` lead into finite trees, or `m γ` is in the open half plane. -/
theorem Sys.pos_or_acc {E₀ : ℝ} (h : G.Sys (par S D a E₀) m) (ha : ∀ e, 0 < a e) {γ : E × Bool} (hγ : G.tgt γ ∈ S)
    (hf : ∀ γ', G.Foll S γ' γ → 0 < (m γ').im ∨ Acc (G.Foll S) γ') : 0 < (m γ).im ∨ Acc (G.Foll S) γ := by
  by_cases h0 : ∀ γ', G.Foll S γ' γ → Acc (G.Foll S) γ'
  · exact Or.inr ⟨_, h0⟩
  · push Not at h0
    obtain ⟨γ₁, h1, h2⟩ := h0
    refine Or.inl ?_
    rw [h.im hγ, Complex.ofReal_im, zero_add]
    refine mul_pos (normSq_pos.2 (h.ne_zero hγ)) (Finset.sum_pos' (fun γ' hγ' => ?_) ⟨γ₁, ?_, ?_⟩)
    · obtain ⟨h3, h4⟩ := (Finset.mem_filter.1 hγ').2
      refine mul_nonneg (ha _).le ?_
      by_cases h5 : G.tgt γ' ∈ S
      · rcases hf γ' ⟨h5, h3, h4⟩ with h6 | h6
        · exact h6.le
        · exact (h.im_eq_zero_of_acc h6).ge
      · rw [h.off h5]; simp
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h1.2⟩
    · exact mul_pos (ha _) ((hf γ₁ h1).resolve_right h2)

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem _root_.JacobiGaps.mul_mem_slitPlane {x y : ℂ} (hx : 0 ≤ x.im) (hx0 : x ≠ 0) (hy : y.im < 0) : x * y ∈ slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨h1, h2⟩ := hc
  have h3 : normSq x * y.im = (x * y).im * x.re - (x * y).re * x.im := by
    simp [normSq_apply]; ring
  rw [h2, zero_mul, zero_sub] at h3
  have h4 : normSq x * y.im < 0 := mul_neg_of_pos_of_neg (normSq_pos.2 hx0) hy
  nlinarith [mul_nonneg (neg_nonneg.2 h1) hx]

omit [DecidableEq V] [Fintype E] [DecidableEq E] in
theorem _root_.JacobiGaps.mem_slitPlane_of_im_neg {y : ℂ} (hy : y.im < 0) : y ∈ slitPlane :=
  Or.inr hy.ne

omit [DecidableEq E] in
theorem Sys.slit [Fintype V] (h : G.Sys (par S D a z) m) (h1 : ∀ v ∈ S, (G.zeta (par S D a z) m v).im < 0)
    (h2 : ∀ γ, 0 ≤ (m γ).im) : G.Slit (par S D a z) m := by
  constructor
  · intro v
    by_cases hv : v ∈ S
    · exact mem_slitPlane_of_im_neg (h1 v hv)
    · simp [zeta, par, hv]
  · intro e
    by_cases h3 : G.tgt (e, true) ∈ S
    · have h4 := h.zeta_mul (e, true)
      simp only [par, h3, ite_true, one_mul] at h4
      rw [par, ← h4]
      exact mul_mem_slitPlane (h2 _) (h.ne_zero h3) (h1 _ h3)
    · have h4 : m (e, true) = 0 := h.off h3
      simp [kap, h4]

theorem Cond.slit [Fintype V] {E₀ : ℝ} (h : G.Cond S D a E₀ m) : G.Slit (par S D a E₀) m :=
  h.sys.slit h.dens (h.sys.im_nonneg h.pos)

end JacobiGaps.Multigraph
