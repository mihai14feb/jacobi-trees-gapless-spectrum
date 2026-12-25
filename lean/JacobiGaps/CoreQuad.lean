import JacobiGaps.CoreTheta

/-!
# Graphs without a triangle are bipartite

A simple graph of minimal degree three without triangles and without two disjoint cycles is bipartite.
-/

open List

namespace JacobiGaps.Core

variable {V : Type*} {A D : V → V → Prop}

/-- The graph is bipartite. -/
def Bip (A : V → V → Prop) : Prop := ∃ col : V → Bool, ∀ u v, A u v → col u ≠ col v

theorem bip_of_set {A : V → V → Prop} (S : Set V) (h1 : ∀ u v, A u v → u ∈ S → v ∉ S) (h2 : ∀ u v, A u v → u ∉ S → v ∈ S) : Bip A := by
  classical
  refine ⟨fun v => decide (v ∈ S), fun u v h => ?_⟩
  by_cases hu : u ∈ S
  · simp [hu, h1 u v h hu]
  · simp [hu, h2 u v h hu]

namespace Gr

variable (H : Gr A D) (hD : ∀ u v, ¬ D u v) (hT : ∀ a b c, A a b → A b c → ¬ A a c)
include H

theorem quad_cyc {a b c d : V} (hab : A a b) (hbc : A b c) (hcd : A c d) (hda : A d a) (hac : a ≠ c) (hbd : b ≠ d) : Cyc A D [a, b, c, d] :=
  cyc_of_path (((Pth.single d).cons hcd (by simpa using H.ne hcd)).cons hbc (by simp [H.ne hbc, hbd]))
    (by simp [H.ne hab, hac, (H.ne hda).symm]) hab (H.symm hda) hbd

include hD hT

theorem bip_of_pair [Fintype V] {h k : V} (hF : Acy A D {v | v ≠ h ∧ v ≠ k}) : Bip A := by
  -- the ends of longest paths
  have leaf {P : List V} {x y z : V} (hP : Long A {v | v ≠ h ∧ v ≠ k} (x :: z :: P) x y) :
      (∀ w, A x w → w = z ∨ w = h ∨ w = k) ∧ A x h ∧ A x k := by
    have h1 (w : V) (hw : A x w) : w = z ∨ w = h ∨ w = k := by
      by_cases k1 : w = h
      · simp [k1]
      by_cases k2 : w = k
      · simp [k2]
      obtain ⟨-, R, hR⟩ := H.long_head hF hP hw ⟨k1, k2⟩
      exact Or.inl (List.cons.inj hR).1.symm
    refine ⟨h1, ?_, ?_⟩
    · obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x z k
      rcases h1 w hw with rfl | rfl | rfl
      exacts [absurd rfl hw1, hw, absurd rfl hw2]
    · obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x z h
      rcases h1 w hw with rfl | rfl | rfl
      exacts [absurd rfl hw1, absurd rfl hw2, hw]
  have nosing {F : Set V} {x y : V} (hFs : ∀ v, v ≠ h → v ≠ k → A x v → v ∈ F) (hP : Long A F [x] x y) (hF : Acy A D F) : False := by
    obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x h k
    obtain ⟨-, _, h3⟩ := H.long_head hF hP hw (hFs w hw1 hw2 hw)
    simp at h3
  by_cases hne : ∃ v, v ≠ h ∧ v ≠ k
  swap
  · push Not at hne
    refine bip_of_set {h} (fun u v huv hu hv => ?_) fun u v huv hu => ?_
    · rw [Set.mem_singleton_iff] at hu hv; exact H.ne huv (hu.trans hv.symm)
    · by_contra hv
      exact H.ne huv ((hne u hu).trans (hne v hv).symm)
  obtain ⟨v₀, hv₀⟩ := hne
  obtain ⟨P, x, y, hP⟩ := exists_long (A := A) (F := {v | v ≠ h ∧ v ≠ k}) hv₀
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  cases P' with
  | nil => exact (nosing (F := {v | v ≠ h ∧ v ≠ k}) (fun v h1 h2 _ => ⟨h1, h2⟩) hP hF).elim
  | cons u P' =>
  have hx := leaf hP
  have hxu := (isChain_cons_cons.1 hP.pth.chain).1
  have huF := hP.sub u (by simp)
  have huh : ¬ A u h := fun h' => hT _ _ _ hxu h' hx.2.1
  have huk : ¬ A u k := fun h' => hT _ _ _ hxu h' hx.2.2
  -- a further leaf at `u`
  have more {P : List V} {x y u : V} (hP : Long A {v | v ≠ h ∧ v ≠ k} (x :: u :: P) x y) :
      ∃ w, w ∉ x :: u :: P ∧ A u w ∧ (∀ v, A w v → v = u ∨ v = h ∨ v = k) ∧ A w h ∧ A w k := by
    have hx := leaf hP
    have hxu := (isChain_cons_cons.1 hP.pth.chain).1
    obtain ⟨w, hw, hw1, hw2⟩ := H.third hD u x (P.head?.getD x)
    have h1 : w ∈ {v | v ≠ h ∧ v ≠ k} :=
      ⟨fun h' => hT _ _ _ hxu (h' ▸ hw) hx.2.1, fun h' => hT _ _ _ hxu (h' ▸ hw) hx.2.2⟩
    obtain ⟨h2, h3⟩ := H.long_second hF hP hw h1 hw1 (fun h' => hw2 (by rw [h']; rfl))
    exact ⟨w, h2, hw, leaf h3⟩
  obtain ⟨w, hwP, huw, hw⟩ := more hP
  have hxw : x ≠ w := fun h => hwP (by simp [h])
  have hcyc : Cyc A D [h, x, u, w] := H.quad_cyc (H.symm hx.2.1) hxu huw hw.2.1 huF.1.symm hxw
  have hxF := hP.sub x (by simp)
  have hwF : w ≠ h ∧ w ≠ k := ⟨H.ne hw.2.1, H.ne hw.2.2⟩
  have hhk : h ≠ k := by
    rintro rfl
    obtain ⟨t, ht, ht1, ht2⟩ := H.third hD x u h
    rcases hx.1 t ht with rfl | rfl | rfl
    exacts [ht1 rfl, ht2 rfl, ht2 rfl]
  -- the longest path has three vertices
  cases P' with
  | nil =>
    have h1 := H.long_reverse hP
    have h2 : y = u := by simpa using hP.pth.last.symm
    subst h2
    have h3 : Long A {v | v ≠ h ∧ v ≠ k} [y, x] y x := h1
    exact absurd (leaf h3).2.1 huh
  | cons t P' =>
  have hP3 : P' = [] := by
    by_contra hP'
    have h1 := H.long_reverse hP
    obtain ⟨R, h2⟩ := h1.pth.eq_cons
    rw [h2] at h1
    cases R with
    | nil => have := congrArg List.length h2; simp at this
    | cons u' R =>
      obtain ⟨w', hwP', huw', hw'⟩ := more h1
      have hy := leaf h1
      have hyu := (isChain_cons_cons.1 h1.pth.chain).1
      have hyw : y ≠ w' := fun h => hwP' (by simp [h])
      have hrev : x :: u :: t :: P' = (y :: u' :: R).reverse := by rw [← h2, reverse_reverse]
      -- `u'` is not among the first two vertices
      have h3 : R.length ≠ 0 ∧ R.length ≠ 1 := by
        have h4 := congrArg List.length h2
        simp only [length_reverse, length_cons] at h4
        have h5 : P'.length ≠ 0 := fun h => hP' (List.length_eq_zero_iff.1 h)
        omega
      obtain ⟨r, r', R', rfl⟩ : ∃ r r' R', R = R' ++ [r, r'] := by
        rcases List.eq_nil_or_concat R with rfl | ⟨R1, r', rfl⟩
        · simp at h3
        · rcases List.eq_nil_or_concat R1 with rfl | ⟨R2, r, rfl⟩
          · simp at h3
          · exact ⟨r, r', R2, by simp⟩
      have h6 : x = r' ∧ u = r := by
        simp only [reverse_cons, reverse_append, cons_append, nil_append, append_assoc, reverse_nil] at hrev
        exact ⟨(List.cons.inj hrev).1, (List.cons.inj (List.cons.inj hrev).2).1⟩
      obtain ⟨rfl, rfl⟩ := h6
      have hnd := h1.pth.nodup
      have hu'F := h1.sub u' (by simp)
      have hyF := h1.sub y (by simp)
      have hcyc' : Cyc A D [k, y, u', w'] := H.quad_cyc (H.symm hy.2.2) hyu huw' hw'.2.2 hu'F.2.symm hyw
      simp only [nodup_cons, mem_cons, mem_append, not_mem_nil, or_false, not_or] at hnd hwP'
      have hmem (v : V) : v ∈ x :: u :: t :: P' ↔ v ∈ y :: u' :: (R' ++ [u, x]) := by rw [hrev, mem_reverse]
      have hwP2 : w ∉ y :: u' :: (R' ++ [u, x]) := fun h => hwP ((hmem w).2 h)
      simp only [mem_cons, mem_append, not_mem_nil, or_false, not_or] at hwP2
      have hww : w ≠ w' := by
        rintro rfl
        rcases hw.1 u' (H.symm huw') with h7 | h7 | h7
        · exact hnd.2.1.2.1 h7
        · exact hu'F.1 h7
        · exact hu'F.2 h7
      obtain ⟨v, hv, hv'⟩ := H.meet _ _ hcyc hcyc'
      simp only [mem_cons, not_mem_nil, or_false] at hv hv'
      rcases hv with rfl | rfl | rfl | rfl <;> rcases hv' with h8 | h8 | h8 | h8
      · exact hhk h8
      · exact hyF.1 h8.symm
      · exact hu'F.1 h8.symm
      · exact H.ne hw'.2.1 h8.symm
      · exact hxF.2 h8
      · exact hnd.1.2.2.2 h8.symm
      · exact hnd.2.1.2.2 h8.symm
      · exact hwP'.2.2.2.2 h8.symm
      · exact huF.2 h8
      · exact hnd.1.2.2.1 h8.symm
      · exact hnd.2.1.2.1 h8.symm
      · exact hwP'.2.2.2.1 h8.symm
      · exact hwF.2 h8
      · exact hwP2.1 h8
      · exact hwP2.2.1 h8
      · exact hww h8
  subst hP3
  -- all other vertices are joined to `u`
  have hall (z : V) (hz1 : z ≠ h) (hz2 : z ≠ k) (hz3 : z ≠ u) : A z u := by
    by_contra hz
    have hZ : Acy A D {v | (v ≠ h ∧ v ≠ k) ∧ v ≠ u ∧ ¬ A v u} := fun l hl => by
      obtain ⟨v, h1, h2⟩ := hF l hl
      exact ⟨v, h1, fun h3 => h2 h3.1⟩
    obtain ⟨R, r, s, hR⟩ := exists_long (A := A) (F := {v | (v ≠ h ∧ v ≠ k) ∧ v ≠ u ∧ ¬ A v u}) ⟨⟨hz1, hz2⟩, hz3, hz⟩
    have hrF := hR.sub r hR.pth.head_mem
    have nb {r : V} (hrF : r ∈ {v | (v ≠ h ∧ v ≠ k) ∧ v ≠ u ∧ ¬ A v u}) (v : V) (hv : A r v) (hv1 : v ≠ h) (hv2 : v ≠ k) :
        v ∈ {v | (v ≠ h ∧ v ≠ k) ∧ v ≠ u ∧ ¬ A v u} := by
      refine ⟨⟨hv1, hv2⟩, fun h1 => hrF.2.2 (h1 ▸ hv), fun h1 => ?_⟩
      have hvx : v ≠ x := by
        rintro rfl
        rcases hx.1 r (H.symm hv) with h2 | h2 | h2
        exacts [hrF.2.1 h2, hrF.1.1 h2, hrF.1.2 h2]
      have h3 : Pth A [r, v, u, x] r x := (((Pth.single x).cons (H.symm hxu) (by simpa using (H.ne hxu).symm)).cons h1
        (by simp [H.ne h1, hvx])).cons hv (by
          have : r ≠ x := by rintro rfl; exact hrF.2.2 hxu
          simp [H.ne hv, hrF.2.1, this])
      have := hP.max _ _ _ h3 (by
        intro a ha
        simp only [mem_cons, not_mem_nil, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        exacts [hrF.1, ⟨hv1, hv2⟩, huF, hxF])
      simp at this
    have ends {R : List V} {r s : V} (hR : Long A {v | (v ≠ h ∧ v ≠ k) ∧ v ≠ u ∧ ¬ A v u} R r s) : 2 ≤ R.length ∧ A k r := by
      have hrF := hR.sub r hR.pth.head_mem
      obtain ⟨R', rfl⟩ := hR.pth.eq_cons
      cases R' with
      | nil => exact (nosing (fun v h1 h2 h3 => nb hrF v h3 h1 h2) hR hZ).elim
      | cons r' R' =>
        refine ⟨by simp, ?_⟩
        obtain ⟨v, hv, hv1, hv2⟩ := H.third hD r r' h
        by_cases hvk : v = k
        · exact H.symm (hvk ▸ hv)
        · obtain ⟨-, _, h2⟩ := H.long_head hZ hR hv (nb hrF v hv hv2 hvk)
          exact absurd (List.cons.inj h2).1.symm hv1
    obtain ⟨h1, h2⟩ := ends hR
    obtain ⟨-, h3⟩ := ends (H.long_reverse hR)
    obtain ⟨v, hv, hv'⟩ := H.meet _ _ hcyc (cyc_of_path hR.pth (fun h => (hR.sub k h).1.2 rfl) h2 h3 (hR.pth.ne_of_length h1))
    simp only [mem_cons, not_mem_nil, or_false] at hv
    rcases mem_cons.1 hv' with rfl | hv'
    · rcases hv with h4 | h4 | h4 | h4
      exacts [hhk h4.symm, hxF.2 h4.symm, huF.2 h4.symm, hwF.2 h4.symm]
    · have h5 := hR.sub v hv'
      rcases hv with rfl | rfl | rfl | rfl
      exacts [h5.1.1 rfl, h5.2.2 hxu, h5.2.1 rfl, h5.2.2 (H.symm huw)]
  have hhk' : ¬ A h k := fun h' => hT _ _ _ hx.2.1 h' hx.2.2
  refine bip_of_set {h, k, u} (fun a b hab ha hb => ?_) fun a b hab ha => ?_
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    exacts [H.irr _ hab, hhk' hab, huh (H.symm hab), hhk' (H.symm hab), H.irr _ hab, huk (H.symm hab), huh hab, huk hab, H.irr _ hab]
  · by_contra hb
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha hb
    exact hT _ _ _ hab (hall b hb.1 hb.2.1 hb.2.2) (hall a ha.1 ha.2.1 ha.2.2)

/-- Two vertices with the same neighbours `h` and `k` and at most one further neighbour. -/
theorem bip_of_leaves [Fintype V] {h k x y z z' : V} (hxy : x ≠ y) (hx : ∀ w, A x w → w = z ∨ w = h ∨ w = k) (hy : ∀ w, A y w → w = z' ∨ w = h ∨ w = k)
    (hxh : A x h) (hxk : A x k) (hyh : A y h) (hyk : A y k) (hhk : h ≠ k) : Bip A := by
  refine H.bip_of_pair hD hT (h := h) (k := k) fun l hl => ?_
  by_contra hc
  push Not at hc
  have key {x z : V} (hx : ∀ w, A x w → w = z ∨ w = h ∨ w = k) : x ∉ l := fun hxl => by
    obtain ⟨p, hp, q, hq, h1, h2, h3⟩ := H.two hl hxl
    have h4 : p = z := (hx p h1).resolve_right fun h => h.elim (hc p hp).1 (hc p hp).2
    have h5 : q = z := (hx q h2).resolve_right fun h => h.elim (hc q hq).1 (hc q hq).2
    exact hD _ _ (h3 (h4.trans h5.symm))
  obtain ⟨v, hv, hv'⟩ := H.meet _ _ hl (H.quad_cyc hxh (H.symm hyh) hyk (H.symm hxk) hxy hhk)
  simp only [mem_cons, not_mem_nil, or_false] at hv'
  rcases hv' with rfl | rfl | rfl | rfl
  exacts [key hx hv, (hc _ hv).1 rfl, key hy hv, (hc _ hv).2 rfl]

end Gr

end JacobiGaps.Core
