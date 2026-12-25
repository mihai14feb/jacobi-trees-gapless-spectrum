import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Algebra.BigOperators.Fin

/-!
# Summation over the lists with entries in a finite type

If `q x + ∑ e, K (e :: x) ≤ K x` for all lists `x`, with nonnegative `q` and `K`, then `∑ x, q x ≤ K []`.
-/

namespace JacobiGaps

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- The lists of length `n`. -/
def level (E : Type*) [Fintype E] [DecidableEq E] : ℕ → Finset (List E)
  | 0 => {[]}
  | n + 1 => (Finset.univ ×ˢ level E n).image fun p => p.1 :: p.2

theorem mem_level {n : ℕ} {x : List E} : x ∈ level E n ↔ x.length = n := by
  induction n generalizing x with
  | zero => simp [level, List.length_eq_zero_iff]
  | succ n ih =>
    cases x with
    | nil => simp [level]
    | cons e x => simp [level, ih]

theorem sum_level_succ (f : List E → ℝ) (n : ℕ) :
    ∑ x ∈ level E (n + 1), f x = ∑ x ∈ level E n, ∑ e, f (e :: x) := by
  rw [level, Finset.sum_image (by rintro ⟨e, x⟩ _ ⟨e', x'⟩ _ h; simpa using h), Finset.sum_product_right]

theorem summable_of_flux {K q : List E → ℝ} (hK : ∀ x, 0 ≤ K x) (hq : ∀ x, 0 ≤ q x)
    (h : ∀ x, q x + ∑ e, K (e :: x) ≤ K x) : Summable q ∧ ∑' x, q x ≤ K [] := by
  have h1 (n : ℕ) : ∑ k ∈ Finset.range n, ∑ x ∈ level E k, q x + ∑ x ∈ level E n, K x ≤ K [] := by
    induction n with
    | zero => simp [level]
    | succ n ih =>
      rw [Finset.sum_range_succ, sum_level_succ]
      have h2 : ∑ x ∈ level E n, q x + ∑ x ∈ level E n, ∑ e, K (e :: x) ≤ ∑ x ∈ level E n, K x := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun x _ => h x
      linarith
  have h2 (s : Finset (List E)) : ∑ x ∈ s, q x ≤ K [] := by
    have h3 : s ⊆ (Finset.range (s.sup List.length + 1)).biUnion (level E) := fun x hx =>
      Finset.mem_biUnion.2 ⟨x.length, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := List.length) hx)), mem_level.2 rfl⟩
    refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun x _ _ => hq x).trans ?_
    rw [Finset.sum_biUnion]
    · have := h1 (s.sup List.length + 1)
      have h4 : 0 ≤ ∑ x ∈ level E (s.sup List.length + 1), K x := Finset.sum_nonneg fun x _ => hK x
      linarith
    · intro i _ j _ hij
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      exact hij ((mem_level.1 hx).symm.trans (mem_level.1 hx'))
  exact ⟨summable_of_sum_le hq h2, Real.tsum_le_of_sum_le hq h2⟩

end JacobiGaps
