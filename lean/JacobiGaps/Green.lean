import JacobiGaps.Operator
import JacobiGaps.Phys
import JacobiGaps.TreeSum
import JacobiGaps.Reroot

/-!
# The Green function on the cover

For an energy `z` in the upper half plane the column of the resolvent that belongs to the base point is
`ψ x = G * ∏ (-w e * m γ)`, a product along the walk `x`. Its diagonal entry is `1 / ζ`.
-/

open Complex Filter Topology

namespace JacobiGaps.Multigraph

variable {V E : Type*} {G : Multigraph V E} [DecidableEq V] [DecidableEq E]

/-- The dart on the edge `e` that starts at `u`. -/
def dartAt (G : Multigraph V E) (e : E) (u : V) : E × Bool := (e, decide (G.fst e = u))

omit [DecidableEq E] in
theorem src_dartAt {e : E} {u : V} (h : G.Inc e u) : G.src (G.dartAt e u) = u := by
  unfold src dartAt
  by_cases h1 : G.fst e = u
  · simp [h1]
  · simpa [h1] using h.resolve_left h1

omit [DecidableEq E] in
theorem tgt_dartAt (e : E) (u : V) : G.tgt (G.dartAt e u) = G.other e u := by
  unfold tgt dartAt other
  by_cases h1 : G.fst e = u <;> simp [h1]

omit [DecidableEq E] in
theorem dartAt_src (hG : G.Loopless) (γ : E × Bool) : G.dartAt γ.1 (G.src γ) = γ := by
  obtain ⟨e, b⟩ := γ
  cases b
  · have := hG e
    simp [dartAt, src, this]
  · simp [dartAt, src]

variable [Fintype E]

omit [DecidableEq E] in
theorem sum_dartAt {M : Type*} [AddCommMonoid M] (hG : G.Loopless) (u : V) (f : E × Bool → M) :
    ∑ e with G.Inc e u, f (G.dartAt e u) = ∑ γ with G.src γ = u, f γ := by
  refine Finset.sum_nbij' (fun e => G.dartAt e u) Prod.fst (fun e he => ?_) (fun γ hγ => ?_) (fun e _ => rfl) (fun γ hγ => ?_)
    (fun e _ => rfl)
  · simpa using src_dartAt (Finset.mem_filter.1 he).2
  · simpa [inc_iff_src_or_tgt] using Or.inl (Finset.mem_filter.1 hγ).2
  · rw [← (Finset.mem_filter.1 hγ).2]; exact dartAt_src hG γ

theorem sum_dartAt_ne {M : Type*} [AddCommMonoid M] (hG : G.Loopless) (γ₀ : E × Bool) (f : E × Bool → M) :
    ∑ e with G.Inc e (G.tgt γ₀) ∧ e ≠ γ₀.1, f (G.dartAt e (G.tgt γ₀)) =
      ∑ γ with G.src γ = G.tgt γ₀ ∧ γ ≠ rev γ₀, f γ := by
  rw [← Finset.filter_filter, ← Finset.filter_filter, Finset.sum_filter, Finset.sum_filter (s := Finset.univ.filter _) (p := (· ≠ rev γ₀)),
    ← sum_dartAt hG]
  refine Finset.sum_congr rfl fun e he => ?_
  have h1 : G.dartAt e (G.tgt γ₀) = rev γ₀ ↔ e = γ₀.1 := by
    constructor
    · intro h; exact congrArg Prod.fst h
    · rintro rfl
      have := dartAt_src hG (rev γ₀)
      rwa [src_rev] at this
  simp only [ne_eq, h1]

/-- The column of the resolvent, up to the factor `g`. -/
noncomputable def psi (G : Multigraph V E) (v₀ : V) (w : E → ℝ) (m : Darts E) (g : ℂ) : List E → ℂ
  | [] => g
  | e :: x => -w e * m (G.dartAt e (G.endpt v₀ x)) * psi G v₀ w m g x

variable [Fintype V] {v₀ : V} {D : V → ℝ} {w : E → ℝ} {z : ℂ}

omit [DecidableEq E] in
theorem inv_im_eq (ζ : ℂ) : (ζ⁻¹).im = normSq ζ⁻¹ * -ζ.im := by
  rw [Complex.inv_im, map_inv₀]; ring

open Classical in
theorem psi_flux (hG : G.Loopless) (hz : 0 < z.im) :
    Summable (fun x => if G.IsWalk v₀ x then z.im * normSq (G.psi v₀ w (G.phys D (fun e => w e ^ 2) z)
      (G.physZ D (fun e => w e ^ 2) z v₀)⁻¹ x) else 0) ∧
    ∑' x, (if G.IsWalk v₀ x then z.im * normSq (G.psi v₀ w (G.phys D (fun e => w e ^ 2) z)
      (G.physZ D (fun e => w e ^ 2) z v₀)⁻¹ x) else 0) ≤ ((G.physZ D (fun e => w e ^ 2) z v₀)⁻¹).im := by
  have ha : ∀ e, 0 ≤ w e ^ 2 := fun e => sq_nonneg _
  set a : E → ℝ := fun e => w e ^ 2 with hadef
  set m := G.phys D a z with hm
  set g := (G.physZ D a z v₀)⁻¹ with hg
  have hms := phys_sys (G := G) (D := D) (a := a) ha hz
  have hmi := phys_im (G := G) (D := D) (a := a) ha hz
  let K : List E → ℝ := fun x => match x with
    | [] => g.im
    | e :: x => if G.IsWalk v₀ (e :: x) then normSq (G.psi v₀ w m g x) * (a e * (m (G.dartAt e (G.endpt v₀ x))).im) else 0
  have hgi : 0 < g.im := inv_physZ_im_pos ha hz v₀
  refine summable_of_flux (K := K) (fun x => ?_) (fun x => ?_) (fun x => ?_)
  · cases x with
    | nil => exact hgi.le
    | cons e x =>
      simp only [K]; split
      · exact mul_nonneg (normSq_nonneg _) (mul_nonneg (ha _) (hmi _).le)
      · exact le_rfl
  · split
    · exact mul_nonneg hz.le (normSq_nonneg _)
    · exact le_rfl
  · by_cases hx : G.IsWalk v₀ x
    swap
    · have h1 : ∀ e, K (e :: x) = 0 := fun e => by
        simp only [K]; rw [ite_eq_right fun h : G.IsWalk v₀ (e :: x) => hx h.1]
      simp only [hx, ite_false, h1, Finset.sum_const_zero, add_zero]
      cases x with
      | nil => exact hgi.le
      | cons e x => simp only [K, hx, ite_false]; exact le_rfl
    simp only [hx, ite_true]
    cases x with
    | nil =>
      have h1 : ∑ e, K [e] = normSq g * ∑ γ with G.src γ = v₀, a γ.1 * (m γ).im := by
        rw [← sum_dartAt hG, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        simp only [K, IsWalk, true_and, endpt, List.head?_nil, ne_eq, reduceCtorEq, not_false_eq_true, and_true, psi]
        by_cases h : G.Inc e v₀ <;> simp only [h, ite_true, ite_false]; rfl
      rw [h1]
      refine le_of_eq ?_
      change z.im * normSq g + _ = g.im
      rw [hg, inv_im_eq, physZ_im, neg_neg]; ring
    | cons e₀ x =>
      set u := G.endpt v₀ (e₀ :: x) with hu
      set γ₀ := G.dartAt e₀ (G.endpt v₀ x) with hγ₀
      have h0 : G.tgt γ₀ = u := tgt_dartAt _ _
      have h1 : ∑ e, K (e :: e₀ :: x) = normSq (G.psi v₀ w m g (e₀ :: x)) *
          ∑ γ with G.src γ = G.tgt γ₀ ∧ γ ≠ rev γ₀, a γ.1 * (m γ).im := by
        rw [← sum_dartAt_ne hG, Finset.mul_sum, Finset.sum_filter]
        refine Finset.sum_congr rfl fun e _ => ?_
        have h2 : G.IsWalk v₀ (e :: e₀ :: x) ↔ G.Inc e (G.tgt γ₀) ∧ e ≠ γ₀.1 := by
          rw [h0]
          simp only [IsWalk] at hx ⊢
          simp only [hx, true_and, List.head?_cons, ne_eq, Option.some.injEq, not_false_eq_true, and_self, hγ₀, dartAt, hu]
          rw [eq_comm (a := e₀)]
        simp only [K, h2, h0]
        rfl
      rw [h1]
      refine le_of_eq ?_
      have h3 := hms.im (Finset.mem_univ (G.tgt γ₀))
      simp only [K, hx, ite_true]
      rw [← hγ₀, h3]
      simp only [psi, normSq_mul, normSq_neg, normSq_ofReal, ← hγ₀, hadef]
      ring

/-- The column of the resolvent at the base point. -/
theorem exists_green_root (hG : G.Loopless) (hz : 0 < z.im) :
    ∃ ψ : L2 (G.Cover v₀), (∀ x, G.jacobi v₀ D w ψ x - z * ψ x = if x = Cover.root G v₀ then 1 else 0) ∧
      z.im * ‖ψ‖ ^ 2 ≤ ((G.physZ D (fun e => w e ^ 2) z v₀)⁻¹).im ∧
      ψ (Cover.root G v₀) = (G.physZ D (fun e => w e ^ 2) z v₀)⁻¹ ∧
      ∀ e, G.Inc e v₀ → ψ ((Cover.root G v₀).step e) =
        -w e * G.phys D (fun e => w e ^ 2) z (G.dartAt e v₀) * (G.physZ D (fun e => w e ^ 2) z v₀)⁻¹ := by
  classical
  have ha : ∀ e, 0 ≤ w e ^ 2 := fun e => sq_nonneg _
  obtain ⟨h1, h2⟩ := psi_flux (G := G) (v₀ := v₀) (D := D) (w := w) hG hz
  set a : E → ℝ := fun e => w e ^ 2 with hadef
  set m := G.phys D a z with hm
  set g := (G.physZ D a z v₀)⁻¹ with hg
  have hms := phys_sys (G := G) (D := D) (a := a) ha hz
  have h3 : Summable fun x : G.Cover v₀ => z.im * normSq (G.psi v₀ w m g x.1) := by
    have := h1.subtype {x | G.IsWalk v₀ x}
    refine this.congr fun x => ?_
    simp only [Function.comp_apply]; exact ite_eq_left x.2
  have h4 : ∑' x : G.Cover v₀, z.im * normSq (G.psi v₀ w m g x.1) ≤ g.im := by
    refine le_trans (le_of_eq ?_) h2
    rw [← tsum_subtype_eq_of_support_subset (s := {x | G.IsWalk v₀ x})]
    · refine tsum_congr fun x => ?_
      exact (ite_eq_left x.2).symm
    · intro x hx
      by_contra h
      exact hx (ite_eq_right h)
  let ψ : L2 (G.Cover v₀) := ⟨fun x => G.psi v₀ w m g x.1, memL2_iff.2 <| by
    have := h3.mul_left z.im⁻¹
    refine this.congr fun x => ?_
    rw [Complex.sq_norm]; field_simp⟩
  have hψ (x : G.Cover v₀) : ψ x = G.psi v₀ w m g x.1 := rfl
  have hinc (e : E) (he : G.Inc e v₀) : ψ ((Cover.root G v₀).step e) = -w e * m (G.dartAt e v₀) * g := by
    have h6 : G.IsWalk v₀ [e] := ⟨isWalk_nil, he, by simp⟩
    have h5 : (Cover.root G v₀).step e = ⟨[e], h6⟩ := (Cover.step_mk h6).symm
    rw [h5]; rfl
  refine ⟨ψ, fun x => ?_, ?_, rfl, hinc⟩
  · rw [jacobi_apply]
    obtain ⟨l, hl⟩ := x
    cases l with
    | nil =>
      have h5 : (⟨[], hl⟩ : G.Cover v₀) = Cover.root G v₀ := rfl
      rw [h5, ite_eq_left rfl, Cover.proj_root]
      have h6 : ∑ e with G.Inc e v₀, (w e : ℂ) * ψ ((Cover.root G v₀).step e) =
          -(G.outSum (fun e => (a e : ℂ)) m v₀ * g) := by
        rw [outSum, ← sum_dartAt hG, Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun e he => ?_
        rw [hinc e (Finset.mem_filter.1 he).2]
        simp only [dartAt, hadef]; push_cast; ring
      have h7 : ψ (Cover.root G v₀) = g := rfl
      rw [h6, h7]
      have h8 : G.physZ D a z v₀ * g = 1 := mul_inv_cancel₀ (physZ_ne_zero ha hz v₀)
      rw [physZ_eq] at h8
      linear_combination h8
    | cons e₀ l =>
      have h5 : (⟨e₀ :: l, hl⟩ : G.Cover v₀) ≠ Cover.root G v₀ := fun h => by
        have := congrArg Subtype.val h; simp [Cover.root] at this
      refine Eq.trans ?_ (ite_eq_right h5).symm
      set γ₀ := G.dartAt e₀ (G.endpt v₀ l) with hγ₀
      have h0 : G.tgt γ₀ = (Cover.proj (G := G) (v₀ := v₀) ⟨e₀ :: l, hl⟩) := tgt_dartAt _ _
      have h9 : G.Inc e₀ (G.tgt γ₀) := by rw [h0]; exact G.inc_other _ _
      have h6 : ∑ e with G.Inc e (Cover.proj (G := G) (v₀ := v₀) ⟨e₀ :: l, hl⟩), (w e : ℂ) * ψ (Cover.step e ⟨e₀ :: l, hl⟩) =
          w e₀ * ψ ⟨l, hl.1⟩ - (∑ γ with G.src γ = G.tgt γ₀ ∧ γ ≠ rev γ₀, (a γ.1 : ℂ) * m γ) * ψ ⟨e₀ :: l, hl⟩ := by
        rw [← h0, ← sum_dartAt_ne hG, ← Finset.filter_filter, Finset.filter_ne', ← Finset.add_sum_erase _ _ (Finset.mem_filter.2 ⟨Finset.mem_univ e₀, h9⟩),
          Cover.step_mk' hl, sub_eq_add_neg, Finset.sum_mul, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun e he => ?_
        rw [Finset.mem_erase, Finset.mem_filter] at he
        have h10 : G.IsWalk v₀ (e :: e₀ :: l) := ⟨hl, by have := he.2.2; rwa [h0] at this, by simpa using fun h => he.1 h.symm⟩
        rw [← Cover.step_mk h10]
        have h11 : ψ ⟨e :: e₀ :: l, h10⟩ = -w e * m (G.dartAt e (G.tgt γ₀)) * ψ ⟨e₀ :: l, hl⟩ := by rw [h0]; rfl
        rw [h11]
        simp only [dartAt, hadef]
        push_cast; ring
      rw [h6]
      have h10 : ψ ⟨e₀ :: l, hl⟩ = -w e₀ * m γ₀ * ψ ⟨l, hl.1⟩ := rfl
      have h11 := hms.eq γ₀
      have h12 := outSum_sub (G := G) (fun e => (a e : ℂ)) m γ₀
      simp only [zeta, par, Finset.mem_univ, ite_true, one_mul] at h11
      rw [← h12, h10, ← h0]
      linear_combination (-(w e₀ : ℂ) * ψ ⟨l, hl.1⟩) * h11
  · rw [L2.norm_sq, ← tsum_mul_left]
    refine le_trans (le_of_eq (tsum_congr fun x => ?_)) h4
    rw [Complex.sq_norm]

/-- Transport of square summable functions along a bijection. -/
noncomputable def _root_.JacobiGaps.L2.map {I J : Type*} (f : I ≃ J) (ψ : L2 I) : L2 J :=
  ⟨fun j => ψ (f.symm j), memL2_iff.2 ((f.symm.summable_iff).2 (L2.summable ψ))⟩

theorem _root_.JacobiGaps.L2.map_apply {I J : Type*} (f : I ≃ J) (ψ : L2 I) (j : J) : L2.map f ψ j = ψ (f.symm j) := rfl

theorem _root_.JacobiGaps.L2.norm_map {I J : Type*} (f : I ≃ J) (ψ : L2 I) : ‖L2.map f ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  rw [L2.norm_sq, L2.norm_sq]
  exact f.symm.tsum_eq fun i => ‖ψ i‖ ^ 2

/-- The column of the resolvent at an arbitrary point of the cover. -/
theorem exists_green (hG : G.Loopless) (hz : 0 < z.im) (x₀ : G.Cover v₀) :
    ∃ ψ : L2 (G.Cover v₀), (∀ x, G.jacobi v₀ D w ψ x - z * ψ x = if x = x₀ then 1 else 0) ∧
      z.im * ‖ψ‖ ^ 2 ≤ ((G.physZ D (fun e => w e ^ 2) z x₀.proj)⁻¹).im ∧
      ψ x₀ = (G.physZ D (fun e => w e ^ 2) z x₀.proj)⁻¹ ∧
      ∀ e, G.Inc e x₀.proj → ψ (x₀.step e) =
        -w e * G.phys D (fun e => w e ^ 2) z (G.dartAt e x₀.proj) * (G.physZ D (fun e => w e ^ 2) z x₀.proj)⁻¹ := by
  obtain ⟨ψ, h1, h2, h3, h4⟩ := exists_green_root (G := G) (v₀ := x₀.proj) (D := D) (w := w) hG hz
  have h0 : (Cover.reroot x₀).symm x₀ = Cover.root G x₀.proj := by rw [Equiv.symm_apply_eq]; rfl
  refine ⟨L2.map (Cover.reroot x₀) ψ, fun x => ?_, ?_, ?_, fun e he => ?_⟩
  · have h5 := h1 ((Cover.reroot x₀).symm x)
    rw [jacobi_apply] at h5 ⊢
    simp only [L2.map_apply, Cover.reroot_symm_step, Cover.proj_reroot_symm] at h5 ⊢
    rw [h5]
    refine if_congr ?_ rfl rfl
    rw [Equiv.symm_apply_eq]; rfl
  · rw [L2.norm_map]; exact h2
  · rw [L2.map_apply, h0]; exact h3
  · rw [L2.map_apply, Cover.reroot_symm_step, h0]; exact h4 e he

end JacobiGaps.Multigraph
