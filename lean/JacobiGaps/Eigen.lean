import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Algebra.BigOperators.Field

/-!
# Eigenvectors of a part of a symmetric matrix
-/

open Finset

namespace JacobiGaps

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `f` lives on `S` and is an eigenvector of the part of `A` on `S`, or zero. -/
def Eig (A : V → V → ℝ) (S : Finset V) (lam : ℝ) (f : V → ℝ) : Prop := (∀ v, v ∉ S → f v = 0) ∧ ∀ v ∈ S, ∑ u, A v u * f u = lam * f v

theorem exists_eigen (A : V → V → ℝ) (hA : ∀ u v, A u v = A v u) (S : Finset V) :
    ∃ (χ : {v // v ∈ S} → V → ℝ) (μ : {v // v ∈ S} → ℝ), (∀ i, Eig A S (μ i) (χ i)) ∧
      (∀ i j, ∑ v, χ i v * χ j v = if i = j then 1 else 0) ∧ ∀ u ∈ S, ∀ v ∈ S, ∑ i, χ i u * χ i v = if u = v then 1 else 0 := by
  set B : Matrix {v // v ∈ S} {v // v ∈ S} ℝ := Matrix.of fun i j => A i j with hB
  have hBh : B.IsHermitian := by ext i j; simp [hB, hA]
  set U : Matrix {v // v ∈ S} {v // v ∈ S} ℝ := (hBh.eigenvectorUnitary : Matrix {v // v ∈ S} {v // v ∈ S} ℝ) with hU
  have h1 : U * star U = 1 := Matrix.mem_unitaryGroup_iff.1 hBh.eigenvectorUnitary.2
  have h2 : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.1 hBh.eigenvectorUnitary.2
  have h3 (i j : {v // v ∈ S}) : ∑ k, B i k * U k j = hBh.eigenvalues j * U i j := by
    have := congrFun (hBh.mulVec_eigenvectorBasis j) i
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, ← hBh.eigenvectorUnitary_apply] at this
    exact this
  set χ : {v // v ∈ S} → V → ℝ := fun i v => if h : v ∈ S then U ⟨v, h⟩ i else 0 with hχ
  have hsum (f : V → ℝ) (hf : ∀ v, v ∉ S → f v = 0) : ∑ v, f v = ∑ k : {v // v ∈ S}, f k := by
    rw [← sum_subtype S (fun _ => Iff.rfl) f]
    exact (sum_subset (subset_univ S) fun v _ hv => hf v hv).symm
  have hχ1 (i k : {v // v ∈ S}) : χ i k = U k i := by simp [hχ, k.2]
  have hχ0 (i : {v // v ∈ S}) (v : V) (hv : v ∉ S) : χ i v = 0 := by simp [hχ, hv]
  refine ⟨χ, hBh.eigenvalues, fun i => ⟨hχ0 i, fun v hv => ?_⟩, fun i j => ?_, fun u hu v hv => ?_⟩
  · rw [hsum _ fun u hu => by rw [hχ0 i u hu, mul_zero]]
    simp only [hχ1]
    have := h3 ⟨v, hv⟩ i
    rw [show χ i v = U ⟨v, hv⟩ i from hχ1 i ⟨v, hv⟩, ← this]; rfl
  · rw [hsum _ fun u hu => by rw [hχ0 i u hu, zero_mul]]
    simp only [hχ1]
    have := congrFun (congrFun h2 i) j
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simpa [Matrix.star_apply] using this
  · have := congrFun (congrFun h1 ⟨u, hu⟩) ⟨v, hv⟩
    rw [Matrix.mul_apply, Matrix.one_apply] at this
    simp only [Subtype.mk.injEq] at this
    rw [← this]
    refine sum_congr rfl fun i _ => ?_
    rw [show χ i u = U ⟨u, hu⟩ i from hχ1 i ⟨u, hu⟩, show χ i v = U ⟨v, hv⟩ i from hχ1 i ⟨v, hv⟩, Matrix.star_apply]; rfl

variable {A : V → V → ℝ} {S : Finset V} {ι : Type*} [Fintype ι]

/-- The inverse of `A - x` on `S`. -/
noncomputable def grn (χ : ι → V → ℝ) (μ : ι → ℝ) (x : ℝ) (v u : V) : ℝ := ∑ i, χ i v * χ i u / (μ i - x)

theorem grn_mul (hA : ∀ u v, A u v = A v u) {χ : ι → V → ℝ} {μ : ι → ℝ} (h1 : ∀ i, Eig A S (μ i) (χ i))
    (h3 : ∀ u ∈ S, ∀ v ∈ S, ∑ i, χ i u * χ i v = if u = v then 1 else 0) {x : ℝ} (hx : ∀ i, μ i ≠ x) {v k : V} (hv : v ∈ S) (hk : k ∈ S) :
    ∑ u, grn χ μ x v u * (A u k - if u = k then x else 0) = if v = k then 1 else 0 := by
  rw [← h3 v hv k hk]
  simp only [grn, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  have h4 := (h1 i).2 k hk
  have h5 : μ i - x ≠ 0 := sub_ne_zero.2 (hx i)
  have h6 : ∑ u, χ i u * (A u k - if u = k then x else 0) = (μ i - x) * χ i k := by
    simp only [mul_sub, sum_sub_distrib]
    rw [sub_mul, ← h4]
    congr 1
    · exact sum_congr rfl fun u _ => by rw [hA u k]; ring
    · simp; ring
  calc ∑ u, χ i v * χ i u / (μ i - x) * (A u k - if u = k then x else 0)
      = χ i v / (μ i - x) * ∑ u, χ i u * (A u k - if u = k then x else 0) := by rw [mul_sum]; exact sum_congr rfl fun u _ => by ring
    _ = χ i v * χ i k := by rw [h6]; field_simp

end JacobiGaps
