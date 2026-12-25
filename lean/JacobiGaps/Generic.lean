import JacobiGaps.Eigen
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.BigOperators.Field

/-!
# Eigenvectors of a generic forest

`EigGood A S`: the eigenvalues of the part of `A` on `S` are simple, and the zeros of an eigenvector are not next to its support. If one vertex
with at most one neighbour is added, this stays true for all but finitely many values of the new diagonal entry.
-/

open Finset

namespace JacobiGaps

/-- A nonzero sum of simple poles has finitely many zeros. -/
theorem finite_zeros {ι : Type*} [Fintype ι] {μ r : ι → ℝ} (hμ : Function.Injective μ) (hr : ∃ i, r i ≠ 0) :
    {x : ℝ | (∀ i, x ≠ μ i) ∧ ∑ i, r i / (x - μ i) = 0}.Finite := by
  classical
  obtain ⟨i₀, hi₀⟩ := hr
  set P : Polynomial ℝ := ∑ i, Polynomial.C (r i) * ∏ k ∈ univ.erase i, (Polynomial.X - Polynomial.C (μ k)) with hP
  have h1 (x : ℝ) : P.eval x = ∑ i, r i * ∏ k ∈ univ.erase i, (x - μ k) := by
    simp [hP, Polynomial.eval_finsetSum, Polynomial.eval_prod]
  have h2 : P ≠ 0 := fun h0 => by
    have h3 := h1 (μ i₀)
    rw [h0, Polynomial.eval_zero, sum_eq_single i₀] at h3
    · refine (mul_ne_zero hi₀ (prod_ne_zero_iff.2 fun k hk => ?_)) h3.symm
      exact sub_ne_zero.2 fun h => (mem_erase.1 hk).1 (hμ h.symm)
    · intro i _ hi
      rw [prod_eq_zero (mem_erase.2 ⟨hi.symm, mem_univ i₀⟩) (sub_self _), mul_zero]
    · simp
  refine (P.roots.toFinset.finite_toSet).subset fun x hx => ?_
  rw [mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots h2, Polynomial.IsRoot, h1]
  have h3 : ∑ i, r i * ∏ k ∈ univ.erase i, (x - μ k) = (∑ i, r i / (x - μ i)) * ∏ k, (x - μ k) := by
    rw [sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have h4 : x - μ i ≠ 0 := sub_ne_zero.2 (hx.1 i)
    rw [← mul_prod_erase univ (fun k => x - μ k) (mem_univ i)]
    field_simp
  rw [h3, hx.2, zero_mul]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Simple eigenvalues, and no zero of an eigenvector next to its support. -/
def EigGood (A : V → V → ℝ) (S : Finset V) : Prop :=
  ∀ lam f, Eig A S lam f → (∃ v, f v ≠ 0) →
    (∀ g, Eig A S lam g → ∃ c, ∀ v, g v = c * f v) ∧ ∀ x ∈ S, ∀ y ∈ S, A x y ≠ 0 → f x = 0 → f y = 0

omit [DecidableEq V] in
theorem good_empty (A : V → V → ℝ) : EigGood A ∅ := fun _ _ hf ⟨v, hv⟩ => absurd (hf.1 v (by simp)) hv

omit [DecidableEq V] in
theorem Eig.congr {A A' : V → V → ℝ} {S : Finset V} (h : ∀ x ∈ S, ∀ y ∈ S, A x y = A' x y) {lam : ℝ} {f : V → ℝ} (hf : Eig A S lam f) :
    Eig A' S lam f := by
  refine ⟨hf.1, fun v hv => ?_⟩
  rw [← hf.2 v hv]
  refine sum_congr rfl fun u _ => ?_
  by_cases hu : u ∈ S
  · rw [h v hv u hu]
  · rw [hf.1 u hu, mul_zero, mul_zero]

omit [DecidableEq V] in
theorem EigGood.congr {A A' : V → V → ℝ} {S : Finset V} (h : ∀ x ∈ S, ∀ y ∈ S, A x y = A' x y) (hA : EigGood A S) : EigGood A' S := by
  have h' : ∀ x ∈ S, ∀ y ∈ S, A' x y = A x y := fun x hx y hy => (h x hx y hy).symm
  intro lam f hf h0
  obtain ⟨h1, h2⟩ := hA lam f (hf.congr h') h0
  exact ⟨fun g hg => h1 g (hg.congr h'), fun x hx y hy hxy => h2 x hx y hy (by rwa [h x hx y hy])⟩

omit [DecidableEq V] in
theorem EigGood.injective {A : V → V → ℝ} {S : Finset V} (hS : EigGood A S) {ι : Type*} [DecidableEq ι] {χ : ι → V → ℝ} {μ : ι → ℝ}
    (h1 : ∀ i, Eig A S (μ i) (χ i)) (h2 : ∀ i j, ∑ v, χ i v * χ j v = if i = j then 1 else 0) : Function.Injective μ := by
  intro i j hij
  by_contra hne
  have h0 (i : ι) : ∃ v, χ i v ≠ 0 := by
    by_contra h; push Not at h
    have := h2 i i; simp [h] at this
  obtain ⟨c, hc⟩ := (hS _ _ (h1 i) (h0 i)).1 (χ j) (hij ▸ h1 j)
  have h3 := h2 i j
  have h4 := h2 i i
  rw [ite_eq_right hne] at h3
  rw [ite_eq_left rfl] at h4
  have h5 : ∑ v, χ i v * χ j v = c * ∑ v, χ i v * χ i v := by rw [mul_sum]; exact sum_congr rfl fun v _ => by rw [hc]; ring
  rw [h3, h4, mul_one] at h5
  obtain ⟨v, hv⟩ := h0 j
  exact hv (by rw [hc, ← h5, zero_mul])

/-- The equations for an eigenvector on `S` and one more vertex. -/
theorem eig_insert {A : V → V → ℝ} (hA : ∀ u v, A u v = A v u) {S : Finset V} {v : V} (hv : v ∉ S) {ι : Type*} [Fintype ι]
    {χ : ι → V → ℝ} {μ : ι → ℝ} (h1 : ∀ i, Eig A S (μ i) (χ i)) (h3 : ∀ u ∈ S, ∀ v ∈ S, ∑ i, χ i u * χ i v = if u = v then 1 else 0)
    {lam : ℝ} {f : V → ℝ} (hf : Eig A (insert v S) lam f) :
    ∃ a : ι → ℝ, (∀ x ∈ S, f x = ∑ i, a i * χ i x) ∧ (∀ i, (lam - μ i) * a i = f v * ∑ x, χ i x * A x v) ∧
      (lam - A v v) * f v = ∑ i, a i * ∑ x, χ i x * A x v := by
  have hvS (g : V → ℝ) : ∑ y ∈ insert v S, g y = g v + ∑ y ∈ S, g y := sum_insert hv
  have hall (g : V → ℝ) (hg : ∀ y, y ∉ insert v S → g y = 0) : ∑ y, g y = g v + ∑ y ∈ S, g y := by
    rw [← hvS]; exact (sum_subset (subset_univ _) fun y _ hy => hg y hy).symm
  have hS (g : V → ℝ) (hg : ∀ y, y ∉ S → g y = 0) : ∑ y, g y = ∑ y ∈ S, g y := (sum_subset (subset_univ _) fun y _ hy => hg y hy).symm
  set a : ι → ℝ := fun i => ∑ y ∈ S, f y * χ i y with ha
  have hexp : ∀ x ∈ S, f x = ∑ i, a i * χ i x := fun x hx => by
    simp only [ha, sum_mul]
    rw [sum_comm]
    have : ∀ y ∈ S, ∑ i, f y * χ i y * χ i x = if y = x then f y else 0 := fun y hy => by
      simp only [mul_assoc]; rw [← mul_sum, h3 y hy x hx]; split <;> simp
    rw [sum_congr rfl this, sum_ite_eq' S x, ite_eq_left hx]
  have hβ (i : ι) : ∑ x, χ i x * A x v = ∑ x ∈ S, χ i x * A x v := hS _ fun y hy => by rw [(h1 i).1 y hy, zero_mul]
  refine ⟨a, hexp, fun i => ?_, ?_⟩
  · have h4 : ∑ x ∈ S, χ i x * (∑ y ∈ S, A x y * f y + A x v * f v) = lam * a i := by
      rw [ha, mul_sum]
      refine sum_congr rfl fun x hx => ?_
      have h5 := hf.2 x (mem_insert_of_mem hx)
      rw [hall _ fun y hy => by rw [hf.1 y hy, mul_zero]] at h5
      rw [add_comm, h5]; ring
    have h5 : ∑ x ∈ S, χ i x * ∑ y ∈ S, A x y * f y = μ i * a i := by
      rw [ha, mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      have h6 := (h1 i).2 y hy
      rw [hS _ fun z hz => by rw [(h1 i).1 z hz, mul_zero]] at h6
      calc ∑ x ∈ S, χ i x * (A x y * f y) = (∑ x ∈ S, A y x * χ i x) * f y := by
            rw [sum_mul]; exact sum_congr rfl fun x _ => by rw [hA x y]; ring
        _ = μ i * (f y * χ i y) := by rw [h6]; ring
    have h6 : ∑ x ∈ S, χ i x * (∑ y ∈ S, A x y * f y + A x v * f v) = μ i * a i + f v * ∑ x ∈ S, χ i x * A x v := by
      rw [← h5, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun x _ => by ring
    rw [hβ]; linarith
  · have h4 := hf.2 v (mem_insert_self v S)
    rw [hall _ fun y hy => by rw [hf.1 y hy, mul_zero]] at h4
    have h5 : ∑ y ∈ S, A v y * f y = ∑ i, a i * ∑ x, χ i x * A x v := by
      simp only [hβ, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun y hy => ?_
      rw [hexp y hy, mul_sum]
      exact sum_congr rfl fun i _ => by rw [hA v y]; ring
    rw [← h5]; linarith

theorem good_insert {A : V → V → ℝ} (hA : ∀ u v, A u v = A v u) {S : Finset V} (hS : EigGood A S) {v : V} (hv : v ∉ S)
    (h1 : ∀ x ∈ S, ∀ y ∈ S, A v x ≠ 0 → A v y ≠ 0 → x = y) :
    ∃ Z : Set ℝ, Z.Finite ∧ ∀ A' : V → V → ℝ, (∀ x y, ¬ (x = v ∧ y = v) → A' x y = A x y) → A' v v ∉ Z → EigGood A' (insert v S) := by
  obtain ⟨χ, μ, he, ho, hc⟩ := exists_eigen A hA S
  have hinj := hS.injective he ho
  set β : {v // v ∈ S} → ℝ := fun i => ∑ x, χ i x * A x v with hβ
  set F : ℝ → ℝ := fun x => x - ∑ i, β i * β i / (x - μ i) with hF
  set Z₁ : Set ℝ := Set.range fun j => μ j - ∑ i, β i * β i / (μ j - μ i) with hZ₁
  set Z₂ : Set ℝ := ⋃ x : {x // ∃ i, β i * χ i x ≠ 0}, F '' {y | (∀ i, y ≠ μ i) ∧ ∑ i, β i * χ i x / (y - μ i) = 0} with hZ₂
  refine ⟨Z₁ ∪ Z₂, (Set.finite_range _).union (Set.finite_iUnion fun x => (finite_zeros hinj x.2).image F), fun A' hA' hd => ?_⟩
  have hSv {x : V} (hx : x ∈ S) : x ≠ v := fun h => hv (h ▸ hx)
  have hAS : ∀ x ∈ S, ∀ y, A' x y = A x y := fun x hx y => hA' x y fun h => hSv hx h.1
  have hAv : ∀ x ∈ S, A' v x = A v x := fun x hx => hA' v x fun h => hSv hx h.2
  have hsym : ∀ x y, A' x y = A' y x := fun x y => by
    by_cases h : x = v ∧ y = v
    · rw [h.1, h.2]
    · rw [hA' x y h, hA' y x fun h' => h h'.symm, hA]
  have he' (i : {v // v ∈ S}) : Eig A' S (μ i) (χ i) := (he i).congr fun x hx y _ => (hAS x hx y).symm
  have hβ' (i : {v // v ∈ S}) : ∑ x, χ i x * A' x v = β i := sum_congr rfl fun x _ => by
    by_cases hx : x ∈ S
    · rw [hAS x hx]
    · rw [(he i).1 x hx, zero_mul, zero_mul]
  -- the structure of an eigenvector that does not vanish at the new vertex
  have key : ∀ lam f, Eig A' (insert v S) lam f → f v ≠ 0 → (∀ i, lam ≠ μ i) ∧
      (∀ x ∈ S, f x = f v * ∑ i, β i * χ i x / (lam - μ i)) ∧ ∀ x ∈ S, f x = 0 → ∀ i, β i * χ i x = 0 := by
    intro lam f hf hfv
    obtain ⟨a, ha1, ha2, ha3⟩ := eig_insert hsym hv he' hc hf
    simp only [hβ'] at ha2 ha3
    have hlam : ∀ i, lam ≠ μ i := by
      intro j hj
      refine hd (Or.inl ⟨j, ?_⟩)
      have h2 : β j = 0 := by
        have := ha2 j; rw [hj, sub_self, zero_mul] at this
        exact (mul_eq_zero.1 this.symm).resolve_left hfv
      have h3 : ∑ i, a i * β i = f v * ∑ i, β i * β i / (μ j - μ i) := by
        rw [mul_sum]
        refine sum_congr rfl fun i _ => ?_
        by_cases hi : i = j
        · rw [hi, h2]; simp
        · have h4 : μ j - μ i ≠ 0 := sub_ne_zero.2 fun h => hi (hinj h.symm)
          have h5 := ha2 i
          rw [hj] at h5
          field_simp
          linear_combination β i * h5
      rw [h3, hj, mul_comm] at ha3
      have h6 := mul_left_cancel₀ hfv ha3
      change μ j - _ = _
      linarith
    have hai (i) : a i = f v * (β i / (lam - μ i)) := by
      have h4 : lam - μ i ≠ 0 := sub_ne_zero.2 (hlam i)
      field_simp; linear_combination ha2 i
    have hfx : ∀ x ∈ S, f x = f v * ∑ i, β i * χ i x / (lam - μ i) := fun x hx => by
      rw [ha1 x hx, mul_sum]; exact sum_congr rfl fun i _ => by rw [hai]; ring
    refine ⟨hlam, hfx, fun x hx hx0 => ?_⟩
    by_contra h2
    push Not at h2
    refine hd (Or.inr (Set.mem_iUnion.2 ⟨⟨x, h2⟩, lam, ⟨hlam, ?_⟩, ?_⟩))
    · have := hfx x hx
      rw [hx0] at this
      exact (mul_eq_zero.1 this.symm).resolve_left hfv
    · have h3 : ∑ i, a i * β i = f v * ∑ i, β i * β i / (lam - μ i) := by
        rw [mul_sum]; exact sum_congr rfl fun i _ => by rw [hai]; ring
      rw [h3, mul_comm] at ha3
      have h6 := mul_left_cancel₀ hfv ha3
      simp only [hF]; linarith
  -- an eigenvector that vanishes at the new vertex
  have key0 : ∀ lam f, Eig A' (insert v S) lam f → f v = 0 → Eig A S lam f := by
    intro lam f hf hfv
    refine ⟨fun x hx => ?_, fun x hx => ?_⟩
    · by_cases hxv : x = v
      · rw [hxv, hfv]
      · exact hf.1 x (by simp [hxv, hx])
    · rw [← hf.2 x (mem_insert_of_mem hx)]; exact sum_congr rfl fun y _ => by rw [hAS x hx]
  intro lam f hf hf0
  by_cases hfv : f v = 0
  · have hfS := key0 lam f hf hfv
    obtain ⟨g1, g2⟩ := hS lam f hfS hf0
    refine ⟨fun g hg => ?_, fun x hx y hy hxy hx0 => ?_⟩
    · by_cases hgv : g v = 0
      · exact g1 g (key0 lam g hg hgv)
      · exfalso
        obtain ⟨h2, -, -⟩ := key lam g hg hgv
        obtain ⟨a, ha1, ha2, -⟩ := eig_insert hsym hv he' hc hf
        have h3 (i) : a i = 0 := by
          have := ha2 i; rw [hfv, zero_mul] at this
          exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (h2 i))
        obtain ⟨x, hx⟩ := hf0
        by_cases hxS : x ∈ S
        · exact hx (by rw [ha1 x hxS]; simp [h3])
        · exact hx (hfS.1 x hxS)
    · rcases mem_insert.1 hy with rfl | hyS
      · exact hfv
      rcases mem_insert.1 hx with rfl | hxS
      · have h2 := hf.2 x (mem_insert_self x S)
        rw [hfv, mul_zero, sum_eq_single y] at h2
        · exact (mul_eq_zero.1 h2).resolve_left hxy
        · intro z _ hzy
          by_cases hzS : z ∈ S
          · by_cases hz : A x z = 0
            · rw [hAv z hzS, hz, zero_mul]
            · exact absurd (h1 z hzS y hyS hz (by rwa [← hAv y hyS])) hzy
          · rw [hfS.1 z hzS, mul_zero]
        · simp
      · exact g2 x hxS y hyS (by rwa [← hAS x hxS]) hx0
  · obtain ⟨h2, h3, h4⟩ := key lam f hf hfv
    refine ⟨fun g hg => ⟨g v / f v, fun x => ?_⟩, fun x hx y hy hxy hx0 => ?_⟩
    · by_cases hxS : x ∈ S
      · by_cases hgv : g v = 0
        · obtain ⟨a, ha1, ha2, -⟩ := eig_insert hsym hv he' hc hg
          have h5 (i) : a i = 0 := by
            have := ha2 i; rw [hgv, zero_mul] at this
            exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (h2 i))
          rw [ha1 x hxS, hgv]; simp [h5]
        · rw [(key lam g hg hgv).2.1 x hxS, h3 x hxS]; field_simp
      · by_cases hxv : x = v
        · rw [hxv]; field_simp
        · rw [hg.1 x (by simp [hxv, hxS]), hf.1 x (by simp [hxv, hxS]), mul_zero]
    · rcases mem_insert.1 hx with rfl | hxS
      · exact absurd hx0 hfv
      have h5 := h4 x hxS hx0
      rcases mem_insert.1 hy with rfl | hyS
      · exfalso
        have h6 : A x y ≠ 0 := by rwa [← hAS x hxS]
        have h7 (i) : β i = χ i x * A x y := by
          rw [hβ]
          refine sum_eq_single x (fun z _ hz => ?_) (by simp)
          by_cases hzS : z ∈ S
          · by_cases hz0 : A z y = 0
            · rw [hz0, mul_zero]
            · exact absurd (h1 z hzS x hxS (by rwa [hA]) (by rwa [hA])) hz
          · rw [(he i).1 z hzS, zero_mul]
        have h8 := hc x hxS x hxS
        rw [ite_eq_left rfl] at h8
        have h9 : ∑ i, χ i x * χ i x = 0 := sum_eq_zero fun i _ => by
          have := h5 i
          rw [h7, mul_right_comm] at this
          exact (mul_eq_zero.1 this).resolve_right h6
        rw [h9] at h8; exact zero_ne_one h8
      · rw [h3 y hyS]
        have h6 (i) : β i * χ i y = 0 := by
          rcases mul_eq_zero.1 (h5 i) with h7 | h7
          · rw [h7, zero_mul]
          · by_cases h8 : ∃ z, χ i z ≠ 0
            · rw [(hS _ _ (he i) h8).2 x hxS y hyS (by rwa [← hAS x hxS]) h7, mul_zero]
            · push Not at h8; rw [h8, mul_zero]
        simp [h6]

end JacobiGaps
