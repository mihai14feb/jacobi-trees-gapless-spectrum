import JacobiGaps.CoreQuad

/-!
# The structure theorem

A graph that is not bipartite, has minimal degree three and has no vertex on all cycles contains two disjoint cycles or the configuration
`Theta`. The proof looks at a shortest cycle and a longest path in the complement.
-/

open List

namespace JacobiGaps.Core

variable {V : Type*} {A D : V → V → Prop}

namespace Gr

variable (H : Gr A D) (hD : ∀ u v, ¬ D u v) (hT : ∀ a b c, A a b → A b c → ¬ A a c)
include H hD hT

/-- `x` is joined to `h`, `k` and to at most one further vertex. -/
def Leaf (A : V → V → Prop) (h k x : V) : Prop := A x h ∧ A x k ∧ ∃ z, ∀ w, A x w → w = z ∨ w = h ∨ w = k

theorem leaf_or {a b c d x z : V} (hab : A a b) (hbc : A b c) (hcd : A c d) (hda : A d a)
    (hx : ∀ w, A x w → w = z ∨ w = a ∨ w = b ∨ w = c ∨ w = d) : Leaf A a c x ∨ Leaf A b d x := by
  by_cases h1 : A x a
  · have h2 : ¬ A x b := hT _ _ _ h1 hab
    have h3 : ¬ A x d := hT _ _ _ h1 (H.symm hda)
    have h4 (w : V) (hw : A x w) : w = z ∨ w = a ∨ w = c := by
      rcases hx w hw with h | h | rfl | h | rfl
      exacts [Or.inl h, Or.inr (Or.inl h), absurd hw h2, Or.inr (Or.inr h), absurd hw h3]
    obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x z a
    rcases h4 w hw with h | h | rfl
    exacts [absurd h hw1, absurd h hw2, Or.inl ⟨h1, hw, z, h4⟩]
  · by_cases h2 : A x c
    · have h3 : ¬ A x b := hT _ _ _ h2 (H.symm hbc)
      have h4 : ¬ A x d := hT _ _ _ h2 hcd
      obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x z c
      rcases hx w hw with rfl | rfl | rfl | rfl | rfl
      exacts [absurd rfl hw1, absurd hw h1, absurd hw h3, absurd rfl hw2, absurd hw h4]
    · have h4 (w : V) (hw : A x w) : w = z ∨ w = b ∨ w = d := by
        rcases hx w hw with h | rfl | h | rfl | h
        exacts [Or.inl h, absurd hw h1, Or.inr (Or.inl h), absurd hw h2, Or.inr (Or.inr h)]
      obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x z b
      obtain ⟨w', hw', hw1', hw2'⟩ := H.third hD x z d
      rcases h4 w hw with h | h | rfl
      · exact absurd h hw1
      · exact absurd h hw2
      · rcases h4 w' hw' with h | rfl | h
        exacts [absurd h hw1', Or.inr ⟨hw', hw, z, h4⟩, absurd h hw2']

theorem bip_of_leaf [Fintype V] {h k x y : V} (hxy : x ≠ y) (hx : Leaf A h k x) (hy : Leaf A h k y) (hhk : h ≠ k) : Bip A := by
  obtain ⟨h1, h2, z, h3⟩ := hx
  obtain ⟨h4, h5, z', h6⟩ := hy
  exact H.bip_of_leaves hD hT hxy h3 h6 h1 h2 h4 h5 hhk

theorem long_leaf {a b c d : V} (hab : A a b) (hbc : A b c) (hcd : A c d) (hda : A d a) (hac : a ≠ c) (hbd : b ≠ d) {P : List V} {x y : V}
    (hP : Long A {v | v ∉ [a, b, c, d]} P x y) : 2 ≤ P.length ∧ (Leaf A a c x ∨ Leaf A b d x) := by
  have hF : Acy A D {v | v ∉ [a, b, c, d]} := H.acy_compl (H.quad_cyc hab hbc hcd hda hac hbd)
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  have h1 (w : V) (hw : A x w) : (∃ P'', P' = w :: P'') ∨ w = a ∨ w = b ∨ w = c ∨ w = d := by
    by_cases h : w ∈ [a, b, c, d]
    · simp only [mem_cons, not_mem_nil, or_false] at h; exact Or.inr h
    · exact Or.inl (H.long_head hF hP hw h).2
  cases P' with
  | nil =>
    exfalso
    have h2 (w : V) (hw : A x w) : w = a ∨ w = b ∨ w = c ∨ w = d := (h1 w hw).resolve_left (by simp)
    rcases H.leaf_or hD hT hab hbc hcd hda (z := a) fun w hw => Or.inr (h2 w hw) with ⟨h3, h4, -⟩ | ⟨h3, h4, -⟩
    · obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x a c
      rcases h2 w hw with h | rfl | h | rfl
      exacts [hw1 h, hT _ _ _ h3 hab hw, hw2 h, hT _ _ _ h4 hcd hw]
    · obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x b d
      rcases h2 w hw with rfl | h | rfl | h
      exacts [hT _ _ _ h4 hda hw, hw1 h, hT _ _ _ h3 hbc hw, hw2 h]
  | cons z P' =>
    refine ⟨by simp, H.leaf_or hD hT hab hbc hcd hda (z := z) fun w hw => ?_⟩
    rcases h1 w hw with ⟨_, h⟩ | h
    exacts [Or.inl (List.cons.inj h).1.symm, Or.inr h]

theorem square_aux [Fintype V] {a b c d : V} (hab : A a b) (hbc : A b c) (hcd : A c d) (hda : A d a) (hac : a ≠ c) (hbd : b ≠ d) {P : List V}
    {x y : V} (hP : Long A {v | v ∉ [a, b, c, d]} P x y) (hx : Leaf A a c x) (hy : Leaf A b d y) : Bip A := by
  have hF : Acy A D {v | v ∉ [a, b, c, d]} := H.acy_compl (H.quad_cyc hab hbc hcd hda hac hbd)
  have hl := (H.long_leaf hD hT hab hbc hcd hda hac hbd hP).1
  have hxy := hP.pth.ne_of_length hl
  have three {w : V} (hw : Leaf A a c w ∨ Leaf A b d w) (hwx : w ≠ x) (hwy : w ≠ y) : Bip A := by
    rcases hw with hw | hw
    · exact H.bip_of_leaf hD hT hwx hw hx hac
    · exact H.bip_of_leaf hD hT hwy hw hy hbd
  have hxF := hP.sub x hP.pth.head_mem
  have hyF := hP.sub y hP.pth.last_mem
  simp only [Set.mem_ofPred_eq, mem_cons, not_mem_nil, or_false, not_or] at hxF hyF
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  cases P' with
  | nil => simp at hl
  | cons z P' =>
  have hxz := (isChain_cons_cons.1 hP.pth.chain).1
  cases P' with
  | nil =>
    have h2 : y = z := by simpa using hP.pth.last.symm
    subst h2
    by_cases hw : ∃ w, w ∉ [a, b, c, d] ∧ w ≠ x ∧ w ≠ y
    · obtain ⟨w, hw, hwx, hwy⟩ := hw
      by_cases h3 : ∃ w', w' ∉ [a, b, c, d] ∧ A w w'
      · obtain ⟨w', hw', hww⟩ := h3
        have h4 : Long A {v | v ∉ [a, b, c, d]} [w, w'] w w' := ⟨(Pth.single w').cons hww (by simpa using H.ne hww), fun v hv => by
          rcases mem_cons.1 hv with rfl | hv
          · exact hw
          · rw [mem_singleton.1 hv]; exact hw', fun Q x' y' h5 h6 => hP.max Q x' y' h5 h6⟩
        exact three (H.long_leaf hD hT hab hbc hcd hda hac hbd h4).2 hwx hwy
      · push Not at h3
        have h4 : Long A {v | v ∈ [w]} [w] w w := ⟨Pth.single w, fun v hv => hv, fun Q x' y' h5 h6 => by
          have : Q.Subperm [w] := h5.nodup.subperm fun v hv => h6 v hv
          exact this.length_le⟩
        have h2 (v : V) (hv : A w v) : v = a ∨ v = b ∨ v = c ∨ v = d := by
          by_contra h
          exact h3 v (by simpa using h) hv
        exfalso
        rcases H.leaf_or hD hT hab hbc hcd hda (z := a) fun v hv => Or.inr (h2 v hv) with ⟨k3, k4, -⟩ | ⟨k3, k4, -⟩
        · obtain ⟨v, hv, hw1, hw2⟩ := H.third hD w a c
          rcases h2 v hv with h | rfl | h | rfl
          exacts [hw1 h, hT _ _ _ k3 hab hv, hw2 h, hT _ _ _ k4 hcd hv]
        · obtain ⟨v, hv, hw1, hw2⟩ := H.third hD w b d
          rcases h2 v hv with rfl | h | rfl | h
          exacts [hT _ _ _ k4 hda hv, hw1 h, hT _ _ _ k3 hbc hv, hw2 h]
    · push Not at hw
      have hac' : ¬ A a c := hT _ _ _ hab hbc
      have hbd' : ¬ A b d := hT _ _ _ hbc hcd
      have hxb : ¬ A x b := hT _ _ _ hx.1 hab
      have hxd : ¬ A x d := hT _ _ _ hx.2.1 hcd
      have hya : ¬ A y a := hT _ _ _ hy.1 (H.symm hab)
      have hyc : ¬ A y c := hT _ _ _ hy.1 hbc
      refine bip_of_set {x, b, d} (fun u v huv hu hv => ?_) fun u v huv hu => ?_
      · simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        exacts [H.irr _ huv, hxb huv, hxd huv, hxb (H.symm huv), H.irr _ huv, hbd' huv, hxd (H.symm huv), hbd' (H.symm huv), H.irr _ huv]
      · have h4 (v : V) (hv : v ∉ ({x, b, d} : Set V)) : v = y ∨ v = a ∨ v = c := by
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv
          by_contra h
          push Not at h
          exact h.1 (hw v (by simp [h.2.1, h.2.2, hv.2.1, hv.2.2]) hv.1)
        by_contra hv
        rcases h4 u hu with rfl | rfl | rfl <;> rcases h4 v hv with rfl | rfl | rfl
        exacts [H.irr _ huv, hya huv, hyc huv, hya (H.symm huv), H.irr _ huv, hac' huv, hyc (H.symm huv), hac' (H.symm huv), H.irr _ huv]
  | cons t P' =>
    obtain ⟨w, hw, hwx, hwt⟩ := H.third hD z x t
    have hnd := nodup_cons.1 hP.pth.nodup
    have hz : Pth A (z :: t :: P') z y := by
      refine ⟨hP.pth.chain.tail, hnd.2, rfl, ?_⟩
      have := hP.pth.last; rwa [getLast?_cons_cons] at this
    -- two disjoint cycles
    have dis (e f : V) (hze : A z e) (hye : A y e) (hf : A a f) (hf' : A f c) (hef : e ≠ f) (hae : e ≠ a) (hce : e ≠ c) (heF : e ∈ [a, b, c, d])
        (hfF : f ∈ [a, b, c, d]) (hxf : x ≠ f) : False := by
      have h1 : e ∉ z :: t :: P' := fun h => hP.sub e (mem_cons_of_mem _ h) heF
      obtain ⟨v, hv, hv'⟩ := H.meet _ _ (cyc_of_path hz h1 (H.symm hze) (H.symm hye) (hz.ne_of_length (by simp)))
        (H.quad_cyc hx.1 hf hf' (H.symm hx.2.1) hxf hac)
      simp only [mem_cons, not_mem_nil, or_false] at hv'
      rcases mem_cons.1 hv with rfl | hv
      · rcases hv' with rfl | rfl | rfl | rfl
        exacts [hP.sub v (by simp) heF, hae rfl, hef rfl, hce rfl]
      · have h2 := hP.sub v (mem_cons_of_mem _ hv)
        rcases hv' with rfl | rfl | rfl | rfl
        exacts [hnd.1 hv, h2 (by simp), h2 hfF, h2 (by simp)]
    by_cases hwF : w ∈ [a, b, c, d]
    · exfalso
      simp only [mem_cons, not_mem_nil, or_false] at hwF
      rcases hwF with rfl | rfl | rfl | rfl
      · exact hT _ _ _ hxz hw hx.1
      · exact dis w d hw hy.1 (H.symm hda) (H.symm hcd) hbd (H.ne hab).symm (H.ne hbc) (by simp) (by simp) hxF.2.2.2
      · exact hT _ _ _ hxz hw hx.2.1
      · exact dis w b hw hy.2.1 hab hbc hbd.symm (H.ne hda) (H.ne hcd).symm (by simp) (by simp) hxF.2.1
    · obtain ⟨h1, h2⟩ := H.long_second hF hP hw hwF hwx (by simpa using hwt.symm)
      exact three (H.long_leaf hD hT hab hbc hcd hda hac hbd h2).2 hwx fun h => h1 (h ▸ hP.pth.last_mem)

theorem square [Fintype V] {a b c d : V} (hab : A a b) (hbc : A b c) (hcd : A c d) (hda : A d a) (hac : a ≠ c) (hbd : b ≠ d) : Bip A := by
  obtain ⟨v, hv, hvb, hvd⟩ := H.third hD a b d
  have hvF : v ∈ {v | v ∉ [a, b, c, d]} := by
    have h1 : v ≠ c := by rintro rfl; exact hT _ _ _ hab hbc hv
    simp [(H.ne hv).symm, hvb, hvd, h1]
  obtain ⟨P, x, y, hP⟩ := exists_long (A := A) hvF
  have h1 := H.long_leaf hD hT hab hbc hcd hda hac hbd hP
  have h2 := (H.long_leaf hD hT hab hbc hcd hda hac hbd (H.long_reverse hP)).2
  have hxy := hP.pth.ne_of_length h1.1
  rcases h1.2 with hx | hx <;> rcases h2 with hy | hy
  · exact H.bip_of_leaf hD hT hxy hx hy hac
  · exact H.square_aux hD hT hab hbc hcd hda hac hbd hP hx hy
  · refine H.square_aux hD hT hbc hcd hda hab hbd hac.symm (P := P) (x := x) (y := y) ?_ hx ⟨hy.2.1, hy.1, ?_⟩
    · have : {v | v ∉ [b, c, d, a]} = {v | v ∉ [a, b, c, d]} := by
        ext v; simp only [Set.mem_ofPred_eq, mem_cons, not_mem_nil, or_false]; tauto
      rwa [this]
    · obtain ⟨z, hz⟩ := hy.2.2
      exact ⟨z, fun w hw => (hz w hw).imp id Or.symm⟩
  · exact H.bip_of_leaf hD hT hxy hx hy hbd

omit hT in
/-- A shortest cycle has length at most four. -/
theorem girth_le [Fintype V] {l : List V} (hl : Cyc A D l) (hmin : ∀ l', Cyc A D l' → l.length ≤ l'.length) : l.length ≤ 4 := by
  by_contra h5
  push Not at h5
  -- a vertex outside has at most one neighbour on the cycle
  have out (v p q : V) (hv : v ∉ l) (hp : p ∈ l) (hq : q ∈ l) (hvp : A v p) (hvq : A v q) : p = q := by
    by_contra hpq
    obtain ⟨P, x, y, hc, h1, h2⟩ := H.rotate hl hp
    have hqP : q ∈ P := ((mem_cons.1 ((h1 q).2 hq)).resolve_left fun h => hpq h.symm)
    obtain ⟨L, M, rfl⟩ := List.append_of_mem hqP
    have hvP : v ∉ p :: (L ++ q :: M) := fun h => hv ((h1 v).1 h)
    obtain ⟨-, -, h3, h4⟩ := hc.pth.split
    have hpP := hc.notMem
    simp only [mem_cons, mem_append, not_or] at hvP hpP
    have h5 := hmin _ (cyc_of_path (h := v) (h3.cons hc.left (by simp [hpP.1, hpP.2.1])) (by simp [hvP.1, hvP.2.1, hvP.2.2.1]) hvp hvq hpq)
    have h6 := hmin _ (cyc_of_path (h := v) (h4.append (Pth.single p) (H.symm hc.right) (fun a ha ha' => by
      rw [mem_singleton.1 ha'] at ha
      rcases mem_cons.1 ha with h | h
      exacts [hpP.2.1 h, hpP.2.2 h])) (by simp [hvP.1, hvP.2.2.1, hvP.2.2.2]) hvq hvp fun h => hpq h.symm)
    simp only [length_cons, length_append, length_nil] at h2 h5 h6
    omega
  have hin (p : V) (hp : p ∈ l) : ∃ x y, ∀ w ∈ l, A p w → w = x ∨ w = y := by
    obtain ⟨P, x, y, hc, h1, h2⟩ := H.rotate hl hp
    refine ⟨x, y, fun w hw hpw => ?_⟩
    have hwP : w ∈ P := ((mem_cons.1 ((h1 w).2 hw)).resolve_left (H.ne hpw).symm)
    obtain ⟨L, M, rfl⟩ := List.append_of_mem hwP
    have hpP := hc.notMem
    simp only [mem_cons, mem_append, not_or] at hpP
    obtain ⟨h3, h4, h6, -⟩ := hc.pth.split
    rcases h3 with ⟨-, h⟩ | ⟨u, hu, -⟩
    · exact Or.inl h.symm
    rcases h4 with ⟨-, h⟩ | ⟨u', hu', -⟩
    · exact Or.inr h.symm
    exfalso
    have hL := List.length_pos_iff.2 hu.ne
    have hM := List.length_pos_iff.2 hu'.ne
    have h7 := hmin _ (cyc_of_path (h := p) h6 (by simp [hpP.1, hpP.2.1]) hc.left hpw (h6.ne_of_length (by simp; omega)))
    simp only [length_cons, length_append, length_nil] at h2 h7
    omega
  have hF := H.acy_compl hl
  obtain ⟨v, hv⟩ : ∃ v, v ∉ l := by
    by_contra h
    push Not at h
    obtain ⟨p, P, -, -, rfl, -⟩ := id hl
    obtain ⟨x, y, h1⟩ := hin p (by simp)
    obtain ⟨w, hw, hw1, hw2⟩ := H.third hD p x y
    rcases h1 w (h w) hw with h | h
    exacts [hw1 h, hw2 h]
  obtain ⟨P, x, y, hP⟩ := exists_long (A := A) (F := {v | v ∉ l}) hv
  have hxF := hP.sub x hP.pth.head_mem
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  have h1 : ∃ z, ∀ w ∉ l, A x w → w = z := by
    cases P' with
    | nil => exact ⟨x, fun w hw hxw => by obtain ⟨-, _, h⟩ := H.long_head hF hP hxw hw; simp at h⟩
    | cons z P' => exact ⟨z, fun w hw hxw => by obtain ⟨-, _, h⟩ := H.long_head hF hP hxw hw; exact (List.cons.inj h).1.symm⟩
  obtain ⟨z, hz⟩ := h1
  obtain ⟨p, hp, hpx, hpz⟩ := H.third hD x z z
  have hpl : p ∈ l := by by_contra h; exact hpx (hz p h hp)
  obtain ⟨q, hq, hqz, hqp⟩ := H.third hD x z p
  have hql : q ∈ l := by by_contra h; exact hqz (hz q h hq)
  exact hqp (out x q p hxF hql hpl hq hp)

omit hD hT in
/-- The structure theorem. -/
theorem hasTheta [Fintype V] (hc : ∀ h, ∃ l, Cyc A D l ∧ h ∉ l) (hb : ¬ Bip A) : HasTheta A D := by
  by_cases hD : ∃ a b, D a b
  · obtain ⟨a, b, h⟩ := hD
    exact H.double hc h
  push Not at hD
  by_cases hT : ∃ a b c, A a b ∧ A b c ∧ A a c
  · obtain ⟨a, b, c, h1, h2, h3⟩ := hT
    exact H.triangle hD h1 h3 h2
  push Not at hT
  refine absurd ?_ hb
  rcases isEmpty_or_nonempty V with hV | ⟨⟨v⟩⟩
  · exact ⟨fun _ => true, fun u => isEmptyElim u⟩
  have hex : ∃ n l, Cyc A D l ∧ l.length = n := by
    obtain ⟨l, hl, -⟩ := hc v; exact ⟨_, l, hl, rfl⟩
  classical
  obtain ⟨l, hl, hln⟩ := Nat.find_spec hex
  have hmin (l' : List V) (hl' : Cyc A D l') : l.length ≤ l'.length := hln ▸ Nat.find_min' hex ⟨l', hl', rfl⟩
  have h4 := H.girth_le hD hl hmin
  obtain ⟨h, P, x, y, rfl, hP⟩ := hl
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  match P', h4, hP with
  | [], _, hP => exact absurd (hP.two (by simpa using hP.pth.last)) (hD _ _)
  | [z], _, hP =>
    have h5 : z = y := by simpa using hP.pth.last
    subst h5
    exact absurd hP.right (hT _ _ _ hP.left (isChain_cons_cons.1 hP.pth.chain).1)
  | [z, t], _, hP =>
    have h5 : t = y := by simpa using hP.pth.last
    subst h5
    have h6 := hP.pth.chain
    have h7 := hP.notMem
    have h8 := hP.pth.nodup
    simp only [isChain_cons_cons, nodup_cons, mem_cons, not_mem_nil, or_false, not_or] at h6 h7 h8
    exact H.square hD hT hP.left h6.1 h6.2.1 (H.symm hP.right) h7.2.1 h8.1.2
  | _ :: _ :: _ :: _, h4, _ => simp at h4

end Gr

end JacobiGaps.Core
