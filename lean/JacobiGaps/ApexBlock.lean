import JacobiGaps.Forest
import JacobiGaps.Operator
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The equations over one tree

Let `h` be a vertex that lies on every cycle. We write the equation `(H - x) ψ = φ` over a lift of a tree of `G - h` as a finite system.
-/

open Finset Matrix

namespace JacobiGaps.Multigraph

variable {V E : Type*} [DecidableEq V] [DecidableEq E] {G : Multigraph V E} {h : V}

instance (e : E) (u v : V) : Decidable (G.Joins e u v) := inferInstanceAs (Decidable (_ ∨ _))

/-- The edges at `h`. -/
abbrev Port (G : Multigraph V E) (h : V) := {e : E // G.Inc e h}

/-- The other end of an edge at `h`. -/
def Port.v (γ : G.Port h) : V := G.other γ.1 h

/-- The vertices different from `h`. -/
abbrev Fo (h : V) := {v : V // v ≠ h}

omit [DecidableEq E] in
theorem Port.joins (γ : G.Port h) : G.Joins γ.1 h γ.v := joins_other γ.2

omit [DecidableEq E] in
theorem Port.v_ne (hG : G.Loopless) (γ : G.Port h) : γ.v ≠ h := G.other_ne hG _ _

variable [Fintype E]

/-- The matrix of the operator on the forest `G - h`. -/
def forestMat (G : Multigraph V E) (h : V) (D : V → ℝ) (w : E → ℝ) : Matrix (Fo h) (Fo h) ℝ :=
  fun u v => (if u = v then D v else 0) + ∑ e, if G.Joins e u v then w e else 0

omit [DecidableEq E] in
theorem forestMat_symm (D : V → ℝ) (w : E → ℝ) (u v : Fo h) : G.forestMat h D w u v = G.forestMat h D w v u := by
  unfold forestMat
  congr 1
  · by_cases huv : u = v
    · rw [huv]
    · rw [ite_eq_right huv, ite_eq_right (Ne.symm huv)]
  · exact sum_congr rfl fun e _ => by simp only [show G.Joins e u v ↔ G.Joins e v u from ⟨Joins.symm, Joins.symm⟩]

omit [DecidableEq E] in
/-- The rows of the matrix. -/
theorem forestMat_row [Fintype V] {R : Type*} [CommRing R] [Algebra ℝ R] (D : V → ℝ) (w : E → ℝ) (v : Fo h) (f : V → R) :
    ∑ u : Fo h, algebraMap ℝ R (G.forestMat h D w v u) * f u =
      algebraMap ℝ R (D v) * f v + ∑ e, if G.Inc e v ∧ ¬ G.Inc e h then algebraMap ℝ R (w e) * f (G.other e v) else 0 := by
  simp only [forestMat, map_add, map_sum, add_mul, sum_add_distrib, sum_mul]
  congr 1
  · rw [sum_eq_single v]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  · rw [sum_comm]
    refine sum_congr rfl fun e _ => ?_
    split
    · next h1 =>
      have h2 : G.other e v ≠ h := fun h2 => h1.2 (h2 ▸ G.inc_other e v)
      rw [sum_eq_single ⟨G.other e v, h2⟩]
      · rw [ite_eq_left (joins_other h1.1)]
      · intro u _ hu
        rw [ite_eq_right fun h3 => hu (Subtype.ext h3.other_eq.symm), map_zero, zero_mul]
      · simp
    · next h1 =>
      refine sum_eq_zero fun u _ => ?_
      rw [ite_eq_right, map_zero, zero_mul]
      intro h3
      refine h1 ⟨h3.inc, fun h4 => ?_⟩
      rcases h3.pair (joins_other h4) with ⟨h5, -⟩ | ⟨-, h5⟩
      · exact v.2 h5
      · exact u.2 h5

omit [DecidableEq E] in
/-- The edges at `v` that go to `h`. -/
theorem sum_port (v : Fo h) {M : Type*} [AddCommMonoid M] (f : E → M) :
    ∑ e with G.Inc e v, f e = (∑ e, if G.Inc e v ∧ ¬ G.Inc e h then f e else 0) + ∑ γ : G.Port h, if γ.v = v then f γ.1 else 0 := by
  have h1 : ∑ γ : G.Port h, (if γ.v = v then f γ.1 else 0) = ∑ e with G.Inc e h, if G.other e h = v then f e else 0 :=
    (sum_subtype (univ.filter fun e => G.Inc e h) (by simp) fun e => if G.other e h = v then f e else 0).symm
  rw [h1, sum_filter, sum_filter, ← sum_add_distrib]
  refine sum_congr rfl fun e _ => ?_
  by_cases h2 : G.Inc e h
  · by_cases h3 : G.other e h = v
    · have h4 : G.Inc e v := h3 ▸ G.inc_other e h
      simp [h2, h3, h4]
    · have h4 : ¬ G.Inc e v := fun h4 => by
        rcases (joins_other h2).pair (joins_other h4) with ⟨h5, -⟩ | ⟨-, h5⟩
        · exact v.2 h5.symm
        · exact h3 h5
      simp [h2, h3, h4]
  · simp [h2]

variable [Fintype V] {v₀ : V}

/-- The values of `ψ` at the ends of the block of `y`. -/
def Unroll.xi {S : Finset V} (U : G.Unroll v₀ h S) (ψ : G.Cover v₀ → ℂ) (y : G.Cover v₀) (γ : G.Port h) : ℂ := ψ ((U.τ γ.v y).step γ.1)

/-- The values of `ψ` over the tree of `y`. -/
def Unroll.val {S : Finset V} (U : G.Unroll v₀ h S) (ψ : G.Cover v₀ → ℂ) (y : G.Cover v₀) (v : V) : ℂ := if U.r v = y.proj then ψ (U.τ v y) else 0

theorem Unroll.block_eq (U : G.Unroll v₀ h (univ.erase h)) {D : V → ℝ} {w : E → ℝ} {x : ℝ} {ψ φ : G.Cover v₀ → ℂ}
    (hφ : ∀ i, φ i = (D i.proj - x) * ψ i + ∑ e with G.Inc e i.proj, (w e : ℂ) * ψ (i.step e)) (y : G.Cover v₀) (v : Fo h) :
    ∑ u : Fo h, (G.forestMat h D w v u : ℂ) * U.val ψ y u - x * U.val ψ y v =
      if U.r v = y.proj then φ (U.τ v y) - ∑ γ : G.Port h, if γ.v = v then (w γ.1 : ℂ) * U.xi ψ y γ else 0 else 0 := by
  have hv : (v : V) ∈ univ.erase h := by simp [v.2]
  have h1 := forestMat_row (G := G) D w v (U.val ψ y)
  simp only [Complex.coe_algebraMap] at h1
  rw [h1]
  have h2 (e : E) (he : G.Inc e v ∧ ¬ G.Inc e h) : U.r (G.other e v) = U.r v :=
    (U.r_eq e v _ hv (by simp only [mem_erase, mem_univ, and_true]; exact fun h2 => he.2 (h2 ▸ G.inc_other e v)) (joins_other he.1)).symm
  by_cases hy : U.r v = y.proj
  · have h3 : (U.τ v y).proj = v := (U.proj v hv y).2 hy.symm
    rw [hφ, h3, sum_port, ite_eq_left hy, Unroll.val, ite_eq_left hy]
    have h4 : (∑ e, if G.Inc e v ∧ ¬ G.Inc e h then (w e : ℂ) * U.val ψ y (G.other e v) else 0) =
        ∑ e, if G.Inc e v ∧ ¬ G.Inc e h then (w e : ℂ) * ψ ((U.τ v y).step e) else 0 := by
      refine sum_congr rfl fun e _ => ?_
      split
      · next h5 =>
        rw [Unroll.val, ite_eq_left ((h2 e h5).trans hy), U.step e v _ hv
          (by simp only [mem_erase, mem_univ, and_true]; exact fun h2 => h5.2 (h2 ▸ G.inc_other e v)) (joins_other h5.1) y hy.symm]
      · rfl
    have h5 : (∑ γ : G.Port h, if γ.v = v then (w γ.1 : ℂ) * ψ ((U.τ v y).step γ.1) else 0) =
        ∑ γ : G.Port h, if γ.v = v then (w γ.1 : ℂ) * U.xi ψ y γ else 0 := by
      refine sum_congr rfl fun γ _ => ?_
      split
      · next h5 => rw [Unroll.xi, h5]
      · rfl
    rw [h4, h5]; ring
  · rw [ite_eq_right hy, Unroll.val, ite_eq_right hy, mul_zero, mul_zero, sub_zero, zero_add]
    refine sum_eq_zero fun e _ => ?_
    split
    · next h5 => rw [Unroll.val, ite_eq_right (by rw [h2 e h5]; exact hy), mul_zero]
    · rfl

/-- The solution of the finite system. -/
theorem Unroll.val_eq (U : G.Unroll v₀ h (univ.erase h)) {D : V → ℝ} {w : E → ℝ} {x : ℝ} {ψ φ : G.Cover v₀ → ℂ}
    (hφ : ∀ i, φ i = (D i.proj - x) * ψ i + ∑ e with G.Inc e i.proj, (w e : ℂ) * ψ (i.step e))
    {g : Matrix (Fo h) (Fo h) ℝ} (hg : g * (G.forestMat h D w - x • 1) = 1) (y : G.Cover v₀) (v : Fo h) :
    U.val ψ y v = ∑ u : Fo h, (g v u : ℂ) *
      if U.r u = y.proj then φ (U.τ u y) - ∑ γ : G.Port h, if γ.v = u then (w γ.1 : ℂ) * U.xi ψ y γ else 0 else 0 := by
  simp only [← U.block_eq hφ]
  have h1 (u : Fo h) : ∑ k, (g v k : ℂ) * ((G.forestMat h D w - x • 1 : Matrix (Fo h) (Fo h) ℝ) k u : ℂ) = if v = u then 1 else 0 := by
    have := congrFun (congrFun hg v) u
    rw [mul_apply, one_apply] at this
    have h2 := congrArg (fun t : ℝ => (t : ℂ)) this
    push_cast at h2
    rw [h2]; split <;> simp
  have h2 (k : Fo h) : ∑ u : Fo h, (G.forestMat h D w k u : ℂ) * U.val ψ y u - x * U.val ψ y k =
      ∑ u : Fo h, ((G.forestMat h D w - x • 1 : Matrix (Fo h) (Fo h) ℝ) k u : ℂ) * U.val ψ y u := by
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, Complex.ofReal_sub, sub_mul, sum_sub_distrib]
    congr 1
    rw [sum_eq_single k]
    · simp
    · intro u _ hu; simp [Ne.symm hu]
    · simp
  simp only [h2, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, h1]
  simp

end JacobiGaps.Multigraph
