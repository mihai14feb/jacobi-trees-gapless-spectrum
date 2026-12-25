import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Pi
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.GroupTheory.OrderOfElement

/-!
# The equations along one direction of a cycle

For a solution `q` of the linear recurrence on the cycle the quotients `u * q x / q (σ⁻¹ x)` solve the equations without chords. We study the
first order correction `ρ` of this solution.
-/

open Finset

namespace JacobiGaps

variable {I : Type*} (σ : Equiv.Perm I) (u : ℂ) (A B : I → ℂ)

/-- The linear recurrence. -/
def Rec : Prop := ∀ x, (u ^ 2 + 1) * A x = A (σ.symm x) + u ^ 2 * A (σ x)

/-- The solution of the equations that belongs to `A + ζ * B`. -/
noncomputable def rat (ζ : ℂ) (x : I) : ℂ := u * (A x + ζ * B x) / (A (σ.symm x) + ζ * B (σ.symm x))

/-- The rest of the equations after division by `c`. -/
noncomputable def half (c ξ ζ : ℂ) (ρ W : I → ℂ) (x : I) : ℂ :=
  ρ x / rat σ u A B ζ x - (rat σ u A B ζ x + c * ρ x) * (ξ + ρ (σ x) + W x)

variable {σ u A B}

theorem rat_mul (hA : Rec σ u A) (hB : Rec σ u B) {v : ℂ} (huv : u * v = 1) {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (x : I) :
    rat σ u A B ζ x * (u + v - rat σ u A B ζ (σ x)) = 1 := by
  have h1 := h x
  have h2 := h (σ.symm x)
  unfold rat
  rw [Equiv.symm_apply_apply]
  field_simp
  linear_combination hA x + ζ * hB x + (A x + ζ * B x) * huv

theorem rat_ne_zero (hu : u ≠ 0) {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (x : I) : rat σ u A B ζ x ≠ 0 :=
  div_ne_zero (mul_ne_zero hu (h x)) (h _)

theorem half_eq (hA : Rec σ u A) (hB : Rec σ u B) {v : ℂ} (huv : u * v = 1) {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (c ξ : ℂ)
    (ρ W : I → ℂ) (x : I) :
    (rat σ u A B ζ x + c * ρ x) * (u + v - c * ξ - (rat σ u A B ζ (σ x) + c * ρ (σ x)) - c * W x) - 1 =
      c * half σ u A B c ξ ζ ρ W x := by
  have h1 := rat_mul hA hB huv h x
  have h2 : rat σ u A B ζ x ≠ 0 := rat_ne_zero (left_ne_zero_of_mul_eq_one huv) h x
  have h3 : u + v - rat σ u A B ζ (σ x) = (rat σ u A B ζ x)⁻¹ := eq_inv_of_mul_eq_one_right h1
  unfold half
  rw [div_eq_mul_inv, ← h3]
  linear_combination h1

/-- The weighted sum of the rest at `c = 0`. -/
theorem sum_half [Fintype I] {ω : I → ℂ} (hω : ∀ x, ω (σ x) = u ^ 2 * ω x) (hu : u ≠ 0) {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (ξ : ℂ)
    (ρ W : I → ℂ) :
    ∑ x, u * ω (σ.symm x) * (A (σ.symm x) + ζ * B (σ.symm x)) * (A x + ζ * B x) * half σ u A B 0 ξ ζ ρ W x =
      -∑ x, ω x * (A x + ζ * B x) ^ 2 * (ξ + W x) := by
  have h1 (x : I) : u * ω (σ.symm x) * (A (σ.symm x) + ζ * B (σ.symm x)) * (A x + ζ * B x) * half σ u A B 0 ξ ζ ρ W x =
      ω (σ.symm x) * (A (σ.symm x) + ζ * B (σ.symm x)) ^ 2 * ρ x - ω x * (A x + ζ * B x) ^ 2 * ρ (σ x) -
        ω x * (A x + ζ * B x) ^ 2 * (ξ + W x) := by
    have h2 := hω (σ.symm x)
    rw [Equiv.apply_symm_apply] at h2
    have h3 := h x
    have h4 := h (σ.symm x)
    rw [h2]
    unfold half rat
    field_simp
    ring
  simp only [h1]
  rw [sum_sub_distrib, sum_sub_distrib]
  have h2 : ∑ x, ω (σ.symm x) * (A (σ.symm x) + ζ * B (σ.symm x)) ^ 2 * ρ x = ∑ x, ω x * (A x + ζ * B x) ^ 2 * ρ (σ x) := by
    rw [← Equiv.sum_comp σ]; simp
  rw [h2, sub_self, zero_sub]

/-- The derivative of `rat` in `ζ`. -/
noncomputable def rat' (σ : Equiv.Perm I) (u : ℂ) (A B : I → ℂ) (ζ : ℂ) (x : I) : ℂ :=
  u * (B x * (A (σ.symm x) + ζ * B (σ.symm x)) - (A x + ζ * B x) * B (σ.symm x)) / (A (σ.symm x) + ζ * B (σ.symm x)) ^ 2

theorem hasDerivAt_rat {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (d : ℂ) (x : I) :
    HasDerivAt (fun t : ℂ => rat σ u A B (ζ + t * d) x) (rat' σ u A B ζ x * d) 0 := by
  have hl (y : I) : HasDerivAt (fun t : ℂ => A y + (ζ + t * d) * B y) (d * B y) 0 := by
    have h1 : HasDerivAt (fun t : ℂ => ζ + t * d) d 0 := by
      have h2 : HasDerivAt (fun t : ℂ => t * d) (1 * d) 0 := (hasDerivAt_id (0 : ℂ)).mul_const d
      rw [one_mul] at h2
      exact h2.const_add ζ
    exact (HasDerivAt.mul_const h1 (B y)).const_add (A y)
  have h1 := ((hl x).const_mul u).div (hl (σ.symm x)) (by simpa using h (σ.symm x))
  refine h1.congr_deriv ?_
  simp only [zero_mul, add_zero, rat']
  ring

theorem contDiffAt_rat {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (x : I) : ContDiffAt ℂ 1 (fun ζ => rat σ u A B ζ x) ζ := by
  unfold rat
  exact ContDiffAt.div (by fun_prop) (by fun_prop) (h _)

theorem rat'_ne_zero (hu : u ≠ 0) {ζ : ℂ} (h : ∀ x, A x + ζ * B x ≠ 0) (hW : ∀ x, A x * B (σ.symm x) - A (σ.symm x) * B x ≠ 0) (x : I) :
    rat' σ u A B ζ x ≠ 0 := by
  refine div_ne_zero (mul_ne_zero hu fun h1 => hW x ?_) (pow_ne_zero _ (h _))
  linear_combination -h1

/-- Every point of the cycle is reached from `x₀`. -/
def Single (σ : Equiv.Perm I) (x₀ : I) : Prop := ∀ x, ∃ n : ℕ, (σ ^ n) x₀ = x

theorem Single.const {x₀ : I} (h : Single σ x₀) {f : I → ℂ} (hf : ∀ x, f x = f (σ x)) (x : I) : f x = f x₀ := by
  obtain ⟨n, rfl⟩ := h x
  induction n with
  | zero => rfl
  | succ n ih => rw [pow_succ', Equiv.Perm.mul_apply, ← hf, ih]

/-- A function with sum zero is a difference along the cycle. -/
theorem Single.exists_sub [Fintype I] {x₀ : I} (h : Single σ x₀) {f : I → ℂ} (hf : ∑ x, f x = 0) :
    ∃ y : I → ℂ, y x₀ = 0 ∧ ∀ x, y x - y (σ x) = f x := by
  classical
  let T : (I → ℂ) →ₗ[ℂ] (I → ℂ) := { toFun := fun y x => y x - y (σ x), map_add' := fun y y' => by ext; simp; ring,
                                      map_smul' := fun c y => by ext; simp; ring }
  let S : (I → ℂ) →ₗ[ℂ] ℂ := { toFun := fun y => ∑ x, y x, map_add' := fun y y' => by simp [sum_add_distrib],
                                map_smul' := fun c y => by simp [mul_sum] }
  have h1 : LinearMap.range T ≤ LinearMap.ker S := by
    rintro _ ⟨y, rfl⟩
    change ∑ x, (y x - y (σ x)) = 0
    rw [sum_sub_distrib, Equiv.sum_comp σ, sub_self]
  have h2 : Module.finrank ℂ (LinearMap.ker T) ≤ 1 := by
    refine finrank_le_one ⟨fun _ => 1, by ext x; change (1 : ℂ) - 1 = 0; simp⟩ fun y => ⟨y.1 x₀, ?_⟩
    ext x
    have h3 := h.const (f := y.1) (fun x => sub_eq_zero.1 (congrFun y.2 x)) x
    simp [h3]
  have h3 := LinearMap.finrank_range_add_finrank_ker T
  have h4 := LinearMap.finrank_range_add_finrank_ker S
  have h5 : LinearMap.range S = ⊤ := by
    refine LinearMap.range_eq_top.2 fun c => ⟨Pi.single x₀ c, ?_⟩
    change ∑ x, (Pi.single x₀ c : I → ℂ) x = c
    simp
  rw [h5, finrank_top, Module.finrank_self] at h4
  have h6 : LinearMap.range T = LinearMap.ker S := Submodule.eq_of_le_of_finrank_le h1 (by omega)
  have h7 : f ∈ LinearMap.range T := by rw [h6]; exact hf
  obtain ⟨y, hy⟩ := h7
  refine ⟨fun x => y x - y x₀, by simp, fun x => ?_⟩
  have := congrFun hy x
  change y x - y (σ x) = f x at this
  linear_combination this

/-- The first order correction exists if the weighted sum vanishes. -/
theorem exists_half_zero [Fintype I] {ω : I → ℂ} (hω : ∀ x, ω (σ x) = u ^ 2 * ω x) (hω0 : ∀ x, ω x ≠ 0) (hu : u ≠ 0) {ζ : ℂ}
    (h : ∀ x, A x + ζ * B x ≠ 0) {x₀ : I} (hσ : Single σ x₀) (ξ : ℂ) (W : I → ℂ)
    (hW : ∑ x, ω x * (A x + ζ * B x) ^ 2 * (ξ + W x) = 0) : ∃ ρ : I → ℂ, ρ x₀ = 0 ∧ ∀ x, half σ u A B 0 ξ ζ ρ W x = 0 := by
  obtain ⟨y, hy0, hy⟩ := hσ.exists_sub hW
  have hw (x : I) : ω (σ.symm x) * (A (σ.symm x) + ζ * B (σ.symm x)) ^ 2 ≠ 0 := mul_ne_zero (hω0 _) (pow_ne_zero _ (h _))
  refine ⟨fun x => y x / (ω (σ.symm x) * (A (σ.symm x) + ζ * B (σ.symm x)) ^ 2), by simp [hy0], fun x => ?_⟩
  have h2 := hω (σ.symm x)
  rw [Equiv.apply_symm_apply] at h2
  have h3 := h x
  have h4 := h (σ.symm x)
  have h5 := hω0 (σ.symm x)
  have h6 := hy x
  unfold half rat
  simp only [Equiv.symm_apply_apply]
  rw [h2] at h6 ⊢
  generalize A x + ζ * B x = q at *
  generalize A (σ.symm x) + ζ * B (σ.symm x) = q' at *
  generalize ω (σ.symm x) = w at *
  have h7 : y x / (w * q' ^ 2) / (u * q / q') - (u * q / q' + 0 * (y x / (w * q' ^ 2))) * (ξ + y (σ x) / (u ^ 2 * w * q ^ 2) + W x) =
      (y x - y (σ x) - u ^ 2 * w * q ^ 2 * (ξ + W x)) / (w * q' * u * q) := by
    field_simp
    ring
  rw [h7, h6, sub_self, zero_div]

theorem Single.symm [Finite I] {x₀ : I} (h : Single σ x₀) : Single σ.symm x₀ := by
  intro x
  obtain ⟨n, hn⟩ := h x
  have h0 : 0 < orderOf σ := orderOf_pos σ
  have h1 : (σ.symm : Equiv.Perm I) ^ (orderOf σ - 1) = σ := by
    have h2 : (σ⁻¹ : Equiv.Perm I) ^ (orderOf σ - 1) * σ⁻¹ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel h0, inv_pow, pow_orderOf_eq_one, inv_one]
    exact mul_inv_eq_one.1 h2
  exact ⟨(orderOf σ - 1) * n, by rw [pow_mul, h1, hn]⟩

/-- If the equations hold to first order along a line at `c = 0`, a weighted sum vanishes. -/
theorem sum_of_line [Fintype I] {ω : I → ℂ} (hω : ∀ x, ω (σ x) = u ^ 2 * ω x) (hu : u ≠ 0) (h : ∀ x, A x ≠ 0) {ρ ρ' W W' : I → ℂ} {z : ℂ}
    (h0 : ∀ x, half σ u A B 0 0 0 ρ W x = 0)
    (h1 : ∀ x, HasDerivAt (fun t : ℂ => half σ u A B 0 0 (t * z) (ρ + t • ρ') (W + t • W') x) 0 0) :
    ∑ x, (2 * (ω x * (A x * B x)) * z * W x + ω x * A x ^ 2 * W' x) = 0 := by
  have hl (y : I) : HasDerivAt (fun t : ℂ => A y + t * z * B y) (z * B y) 0 := by
    have h2 : HasDerivAt (fun t : ℂ => t * z) (1 * z) 0 := (hasDerivAt_id (0 : ℂ)).mul_const z
    rw [one_mul] at h2
    exact (HasDerivAt.mul_const h2 (B y)).const_add (A y)
  have h2 : HasDerivAt (fun t : ℂ => ∑ x, u * ω (σ.symm x) * (A (σ.symm x) + t * z * B (σ.symm x)) * (A x + t * z * B x) *
      half σ u A B 0 0 (t * z) (ρ + t • ρ') (W + t • W') x) 0 0 := by
    refine (HasDerivAt.fun_sum fun x _ => (((hl (σ.symm x)).const_mul (u * ω (σ.symm x))).mul (hl x)).mul (h1 x)).congr_deriv ?_
    refine sum_eq_zero fun x _ => ?_
    simp [h0]
  have h3 : HasDerivAt (fun t : ℂ => -∑ x, ω x * (A x + t * z * B x) ^ 2 * (0 + (W x + t * W' x)))
      (-∑ x, (2 * (ω x * (A x * B x)) * z * W x + ω x * A x ^ 2 * W' x)) 0 := by
    refine (HasDerivAt.fun_sum fun x _ => ?_).neg
    have h4 : HasDerivAt (fun t : ℂ => t * W' x) (1 * W' x) 0 := (hasDerivAt_id (0 : ℂ)).mul_const _
    refine ((((hl x).pow 2).const_mul (ω x)).mul ((h4.const_add (W x)).const_add 0)).congr_deriv ?_
    simp only [Pi.pow_apply, zero_mul, add_zero, zero_add, one_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    ring
  have h4 : ∀ᶠ t : ℂ in nhds 0, ∀ x, A x + t * z * B x ≠ 0 := by
    refine Filter.eventually_all.2 fun x => ?_
    have h5 : Continuous fun t : ℂ => A x + t * z * B x := by fun_prop
    exact h5.continuousAt.eventually (isOpen_ne.mem_nhds (by simpa using h x))
  have h5 := h2.congr_of_eventuallyEq (f₁ := fun t : ℂ => -∑ x, ω x * (A x + t * z * B x) ^ 2 * (0 + (W x + t * W' x))) (by
    filter_upwards [h4] with t ht
    rw [sum_half hω hu ht]
    rfl)
  exact neg_eq_zero.1 (h3.unique h5)

theorem rho_of_line [Fintype I] {ω : I → ℂ} (hω : ∀ x, ω (σ x) = u ^ 2 * ω x) (hω0 : ∀ x, ω x ≠ 0) (hu : u ≠ 0) (h : ∀ x, A x ≠ 0)
    {x₀ : I} (hσ : Single σ x₀) {ρ ρ' W : I → ℂ} (hρ : ρ' x₀ = 0)
    (h1 : ∀ x, HasDerivAt (fun t : ℂ => half σ u A B 0 0 (t * 0) (ρ + t • ρ') (W + t • 0) x) 0 0) : ρ' = 0 := by
  have h2 (x : I) : ρ' x / rat σ u A B 0 x - rat σ u A B 0 x * ρ' (σ x) = 0 := by
    have h4 (y : I) : HasDerivAt (fun t : ℂ => ρ y + t * ρ' y) (ρ' y) 0 := by
      have h5 : HasDerivAt (fun t : ℂ => t * ρ' y) (1 * ρ' y) 0 := (hasDerivAt_id (0 : ℂ)).mul_const _
      rw [one_mul] at h5
      exact h5.const_add _
    have h3 : HasDerivAt (fun t : ℂ => (ρ x + t * ρ' x) / rat σ u A B 0 x - rat σ u A B 0 x * (0 + (ρ (σ x) + t * ρ' (σ x)) + W x))
        (ρ' x / rat σ u A B 0 x - rat σ u A B 0 x * ρ' (σ x)) 0 := by
      have h5 : HasDerivAt (fun t : ℂ => 0 + (ρ (σ x) + t * ρ' (σ x)) + W x) (ρ' (σ x)) 0 := ((h4 (σ x)).const_add 0).add_const (W x)
      exact ((h4 x).div_const _).sub (h5.const_mul _)
    refine h3.unique ((h1 x).congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => ?_))
    simp [half]
  have h3 (x : I) : ω (σ.symm x) * A (σ.symm x) ^ 2 * ρ' x = ω (σ.symm (σ x)) * A (σ.symm (σ x)) ^ 2 * ρ' (σ x) := by
    have h4 := h2 x
    have h5 := hω (σ.symm x)
    rw [Equiv.apply_symm_apply] at h5
    rw [Equiv.symm_apply_apply, h5]
    have h6 := h x
    have h7 := h (σ.symm x)
    simp only [rat, zero_mul, add_zero] at h4
    generalize A (σ.symm x) = q' at *
    generalize A x = q at *
    have h8 : ρ' x / (u * q / q') - u * q / q' * ρ' (σ x) = (q' ^ 2 * ρ' x - u ^ 2 * q ^ 2 * ρ' (σ x)) / (u * q * q') := by
      field_simp
    rw [h8, div_eq_zero_iff] at h4
    rcases h4 with h4 | h4
    · linear_combination ω (σ.symm x) * h4
    · exact absurd h4 (mul_ne_zero (mul_ne_zero hu h6) h7)
  funext x
  have h4 := hσ.const (f := fun x => ω (σ.symm x) * A (σ.symm x) ^ 2 * ρ' x) h3 x
  simp only [hρ, mul_zero] at h4
  exact (mul_eq_zero.1 h4).resolve_left (mul_ne_zero (hω0 _) (pow_ne_zero _ (h _)))

end JacobiGaps
