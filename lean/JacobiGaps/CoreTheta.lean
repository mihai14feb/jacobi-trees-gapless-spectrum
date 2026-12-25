import JacobiGaps.Core

/-!
# Graphs with a double edge or a triangle
-/

open List

namespace JacobiGaps.Core

variable {V : Type*} {A D : V → V → Prop}

/-- An edge `a b` and a path `Q` whose ends are joined to both `a` and `b`, with a further edge if needed. -/
def Theta (A D : V → V → Prop) (a b : V) (Q : List V) (x y : V) : Prop :=
  Pth A Q x y ∧ a ∉ Q ∧ b ∉ Q ∧ A a b ∧ A a x ∧ A b x ∧ A a y ∧ A b y ∧
    ((D a b ∧ (x = y → D a x ∧ D b x)) ∨ (2 ≤ Q.length ∧ (¬ 3 ∣ Q.length + 2 ∨ ∃ z P, Q = x :: z :: P ∧ A a z)))

/-- The conclusion of this part. -/
def HasTheta (A D : V → V → Prop) : Prop := ∃ a b Q x y, Theta A D a b Q x y

namespace Gr

variable (H : Gr A D)
include H

theorem cyc_two {a b : V} (h : D a b) : Cyc A D [a, b] :=
  Clo.cyc (P := [b]) ⟨Pth.single b, by simpa using H.ne (H.adj h), H.adj h, H.adj h, fun _ => h⟩

theorem leaf_double {a b x u : V} (hxa : x ≠ a) (hx : ∀ w, A x w → w = u ∨ w = a ∨ w = b) (hu : ¬ D x u)
    (hc : ∃ l, Cyc A D l ∧ a ∉ l) : A x b := by
  by_contra hb
  have h1 (w : V) (hw : A x w) : w = u ∨ w = a := by
    rcases hx w hw with h | h | rfl
    · exact Or.inl h
    · exact Or.inr h
    · exact absurd hw hb
  have h2 : D x a := (H.deg x u a h1).resolve_left hu
  obtain ⟨l, hl, hal⟩ := hc
  obtain ⟨v, hv, hvl⟩ := H.meet _ _ (H.cyc_two (H.dsymm h2)) hl
  have hvx : v = x := by
    rcases mem_cons.1 hv with rfl | hv
    · exact absurd hvl hal
    · exact mem_singleton.1 hv
  subst hvx
  obtain ⟨p, hp, q, hq, h3, h4, h5⟩ := H.two hl hvl
  have h6 : p = u := (h1 p h3).resolve_right fun h => hal (h ▸ hp)
  have h7 : q = u := (h1 q h4).resolve_right fun h => hal (h ▸ hq)
  exact hu (h6 ▸ h5 (h6.trans h7.symm))

theorem double [Fintype V] (hc : ∀ h, ∃ l, Cyc A D l ∧ h ∉ l) {a b : V} (hab : D a b) : HasTheta A D := by
  have hF : Acy A D {v | v ∉ [a, b]} := H.acy_compl (H.cyc_two hab)
  have hFm {v : V} (h1 : v ≠ a) (h2 : v ≠ b) : v ∈ {v | v ∉ [a, b]} := by simp [h1, h2]
  obtain ⟨la, hla, hbla⟩ := hc b
  obtain ⟨lb, hlb, halb⟩ := hc a
  obtain ⟨w, hwa, hwb⟩ := H.meet _ _ hla hlb
  have hwa' : w ≠ a := fun h => halb (h ▸ hwb)
  have hwb' : w ≠ b := fun h => hbla (h ▸ hwa)
  obtain ⟨P, x, y, hP⟩ := exists_long (A := A) (hFm hwa' hwb')
  have hA := H.adj hab
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  cases P' with
  | nil =>
    have h1 {v v' : V} (hv : v ∈ {v | v ∉ [a, b]}) (hv' : v' ∈ {v | v ∉ [a, b]}) : ¬ A v v' := fun h => by
      have := hP.max _ _ _ ((Pth.single v').cons h (by simpa using H.ne h)) (fun u hu => by
        rcases mem_cons.1 hu with rfl | hu
        · exact hv
        · rw [mem_singleton.1 hu]; exact hv')
      simp at this
    have h2 : D w a := by
      obtain ⟨p, hp, q, hq, h3, h4, h5⟩ := H.two hla hwa
      have h6 : p = a := by
        by_contra h; exact h1 (hFm hwa' hwb') (hFm h fun h => hbla (h ▸ hp)) h3
      have h7 : q = a := by
        by_contra h; exact h1 (hFm hwa' hwb') (hFm h fun h => hbla (h ▸ hq)) h4
      exact h6 ▸ h5 (h6.trans h7.symm)
    have h2' : D w b := by
      obtain ⟨p, hp, q, hq, h3, h4, h5⟩ := H.two hlb hwb
      have h6 : p = b := by
        by_contra h; exact h1 (hFm hwa' hwb') (hFm (fun h => halb (h ▸ hp)) h) h3
      have h7 : q = b := by
        by_contra h; exact h1 (hFm hwa' hwb') (hFm (fun h => halb (h ▸ hq)) h) h4
      exact h6 ▸ h5 (h6.trans h7.symm)
    have h3 := H.symm (H.adj h2)
    have h4 := H.symm (H.adj h2')
    exact ⟨a, b, [w], w, w, Pth.single w, by simpa using hwa'.symm, by simpa using hwb'.symm, hA, h3, h4, h3, h4,
      Or.inl ⟨hab, fun _ => ⟨H.dsymm h2, H.dsymm h2'⟩⟩⟩
  | cons z P' =>
    have key {P : List V} {x y z : V} (h : Long A {v | v ∉ [a, b]} (x :: z :: P) x y) : A x a ∧ A x b := by
      have h1 := h.sub x (by simp)
      simp only [Set.mem_ofPred_eq, mem_cons, not_mem_nil, or_false, not_or] at h1
      have h2 (w : V) (hw : A x w) : w = z ∨ w = a ∨ w = b := by
        by_cases h3 : w = a
        · exact Or.inr (Or.inl h3)
        by_cases h4 : w = b
        · exact Or.inr (Or.inr h4)
        obtain ⟨-, P'', h5⟩ := H.long_head hF h hw (hFm h3 h4)
        exact Or.inl (List.cons.inj h5).1.symm
      have h3 : ¬ D x z := (H.long_head hF h (isChain_cons_cons.1 h.pth.chain).1 (h.sub z (by simp))).1
      exact ⟨H.leaf_double h1.2 (fun w hw => by have := h2 w hw; tauto) h3 (hc b), H.leaf_double h1.1 h2 h3 (hc a)⟩
    have h1 := key hP
    have h2 : A y a ∧ A y b := by
      have h3 := H.long_reverse hP
      obtain ⟨R, h4⟩ := h3.pth.eq_cons
      rw [h4] at h3
      cases R with
      | nil => have := congrArg List.length h4; simp at this
      | cons z' R => exact key h3
    have h3 := hP.sub
    exact ⟨a, b, _, x, y, hP.pth, fun h => by have := h3 a h; simp at this, fun h => by have := h3 b h; simp at this, hA, H.symm h1.1,
      H.symm h1.2, H.symm h2.1, H.symm h2.2, Or.inl ⟨hab, fun h => absurd h (hP.pth.ne_of_length (by simp))⟩⟩

section simple

variable (hD : ∀ u v, ¬ D u v)
include hD

/-- In a simple graph a vertex has a neighbour different from two given vertices. -/
theorem third (v p q : V) : ∃ w, A v w ∧ w ≠ p ∧ w ≠ q := by
  by_contra h
  push Not at h
  rcases H.deg v p q fun w hw => by by_cases h1 : w = p; exacts [Or.inl h1, Or.inr (h w hw h1)] with h1 | h1 <;> exact hD _ _ h1

omit hD in
/-- `K₄` -/
theorem theta_k4 {a b c x : V} (hab : A a b) (hac : A a c) (hbc : A b c) (hxa : A x a) (hxb : A x b) (hxc : A x c) : HasTheta A D :=
  ⟨a, b, [x, c], x, c, (Pth.single c).cons hxc (by simpa using H.ne hxc), by simp [(H.ne hxa).symm, H.ne hac], by simp [(H.ne hxb).symm, H.ne hbc],
    hab, H.symm hxa, H.symm hxb, hac, hbc, Or.inr ⟨by simp, Or.inl (by simp)⟩⟩

omit hD in
/-- Three vertices joined to `a` and `b`, the middle one joined to the others. -/
theorem theta_k32 {a b x z w : V} (hab : A a b) (hxz : A x z) (hzw : A z w) (hxw : x ≠ w) (hza : z ≠ a) (hzb : z ≠ b) (hxa : A x a) (hxb : A x b)
    (hwa : A w a) (hwb : A w b) : HasTheta A D :=
  ⟨a, b, [x, z, w], x, w, ((Pth.single w).cons hzw (by simpa using H.ne hzw)).cons hxz (by simp [H.ne hxz, hxw]),
    by simp [(H.ne hxa).symm, hza.symm, (H.ne hwa).symm], by simp [(H.ne hxb).symm, hzb.symm, (H.ne hwb).symm], hab, H.symm hxa, H.symm hxb,
    H.symm hwa, H.symm hwb, Or.inr ⟨by simp, Or.inl (by simp)⟩⟩

omit hD in
theorem triangle_cyc {a b c : V} (hab : A a b) (hac : A a c) (hbc : A b c) : Cyc A D [a, b, c] :=
  cyc_of_path ((Pth.single c).cons hbc (by simpa using H.ne hbc)) (by simp [H.ne hab, H.ne hac]) hab hac (H.ne hbc)

theorem same_pair {a b c : V} (hab : A a b) (hac : A a c) (hbc : A b c) {P : List V} {x y : V} (hP : Long A {v | v ∉ [a, b, c]} P x y)
    (hl : 2 ≤ P.length) (hxa : A x a) (hxb : A x b) (hya : A y a) (hyb : A y b) : HasTheta A D := by
  have hF : Acy A D {v | v ∉ [a, b, c]} := H.acy_compl (H.triangle_cyc hab hac hbc)
  have hFm {v : V} (h1 : v ≠ a) (h2 : v ≠ b) (h3 : v ≠ c) : v ∈ {v | v ∉ [a, b, c]} := by simp [h1, h2, h3]
  have haP : a ∉ P := fun h => by have := hP.sub a h; simp at this
  have hbP : b ∉ P := fun h => by have := hP.sub b h; simp at this
  have hcP : c ∉ P := fun h => by have := hP.sub c h; simp at this
  by_cases h3 : ¬ 3 ∣ P.length + 2
  · exact ⟨a, b, P, x, y, hP.pth, haP, hbP, hab, H.symm hxa, H.symm hxb, H.symm hya, H.symm hyb, Or.inr ⟨hl, Or.inl h3⟩⟩
  obtain ⟨P', rfl⟩ := hP.pth.eq_cons
  obtain ⟨z, P'', rfl⟩ : ∃ z P'', P' = z :: P'' := by
    cases P' with
    | nil => simp at hl
    | cons z P'' => exact ⟨z, P'', rfl⟩
  have hxz := (isChain_cons_cons.1 hP.pth.chain).1
  have hz := hP.sub z (by simp)
  simp only [Set.mem_ofPred_eq, mem_cons, not_mem_nil, or_false, not_or] at hz
  cases P'' with
  | nil => simp at h3
  | cons t P'' =>
    obtain ⟨w, hw, hwx, hwt⟩ := H.third hD z x t
    by_cases h4 : w = a
    · subst h4
      exact ⟨w, b, _, x, y, hP.pth, haP, hbP, hab, H.symm hxa, H.symm hxb, H.symm hya, H.symm hyb, Or.inr ⟨hl, Or.inr ⟨z, _, rfl, H.symm hw⟩⟩⟩
    by_cases h5 : w = b
    · subst h5
      exact ⟨w, a, _, x, y, hP.pth, hbP, haP, H.symm hab, H.symm hxb, H.symm hxa, H.symm hyb, H.symm hya,
        Or.inr ⟨hl, Or.inr ⟨z, _, rfl, H.symm hw⟩⟩⟩
    by_cases h6 : w = c
    · subst h6
      exact H.theta_k32 hab hxz hw hwx.symm hz.1 hz.2.1 hxa hxb (H.symm hac) (H.symm hbc)
    obtain ⟨h7, h8⟩ := H.long_second hF hP hw (hFm h4 h5 h6) hwx (by simpa using hwt.symm)
    have h9 (u : V) (hu : A w u) : u = z ∨ u = a ∨ u = b ∨ u = c := by
      by_cases k1 : u = a
      · simp [k1]
      by_cases k2 : u = b
      · simp [k2]
      by_cases k3 : u = c
      · simp [k3]
      obtain ⟨-, R, hR⟩ := H.long_head hF h8 hu (hFm k1 k2 k3)
      exact Or.inl (List.cons.inj hR).1.symm
    have hxy := hP.pth.ne_of_length hl
    by_cases k1 : A w a ∧ A w b
    · exact H.theta_k32 hab hxz hw hwx.symm hz.1 hz.2.1 hxa hxb k1.1 k1.2
    exfalso
    have dis (l : List V) (hl : Cyc A D l) (d : V) (hd : A d x) (hd' : A d y) (hdP : d ∉ x :: z :: t :: P'')
        (h : ∀ v ∈ l, v ≠ d ∧ v ∉ x :: z :: t :: P'') : False := by
      obtain ⟨v, h1, h2⟩ := H.meet _ _ hl (cyc_of_path hP.pth hdP hd hd' hxy)
      rcases mem_cons.1 h2 with h2 | h2
      · exact (h v h1).1 h2
      · exact (h v h1).2 h2
    by_cases k2 : A w a
    · have k3 : A w c := by
        obtain ⟨u, hu, hu1, hu2⟩ := H.third hD w z a
        rcases h9 u hu with rfl | rfl | rfl | rfl
        · exact absurd rfl hu1
        · exact absurd rfl hu2
        · exact absurd ⟨k2, hu⟩ k1
        · exact hu
      refine dis _ (H.triangle_cyc k2 k3 hac) b (H.symm hxb) (H.symm hyb) hbP fun v hv => ?_
      simp only [mem_cons, not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨h5, h7⟩
      · exact ⟨H.ne hab, haP⟩
      · exact ⟨(H.ne hbc).symm, hcP⟩
    · obtain ⟨u, hu, hu1, hu2⟩ := H.third hD w z c
      have k3 : A w b := by
        rcases h9 u hu with rfl | rfl | rfl | rfl
        · exact absurd rfl hu1
        · exact absurd hu k2
        · exact hu
        · exact absurd rfl hu2
      obtain ⟨u, hu, hu1, hu2⟩ := H.third hD w z b
      have k4 : A w c := by
        rcases h9 u hu with rfl | rfl | rfl | rfl
        · exact absurd rfl hu1
        · exact absurd hu k2
        · exact absurd rfl hu2
        · exact hu
      refine dis _ (H.triangle_cyc k3 k4 hbc) a (H.symm hxa) (H.symm hya) haP fun v hv => ?_
      simp only [mem_cons, not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact ⟨h4, h7⟩
      · exact ⟨(H.ne hab).symm, hbP⟩
      · exact ⟨(H.ne hac).symm, hcP⟩

omit hD in
/-- A wheel with hub `a`. -/
theorem diff_pair {a b c : V} (hab : A a b) (hac : A a c) (hbc : A b c) {P : List V} {x y : V} (hP : Long A {v | v ∉ [a, b, c]} P x y)
    (hxa : A x a) (hxb : A x b) (hya : A y a) (hyc : A y c) : HasTheta A D := by
  have haP : a ∉ P := fun h => by have := hP.sub a h; simp at this
  have hbP : b ∉ P := fun h => by have := hP.sub b h; simp at this
  have hcP : c ∉ P := fun h => by have := hP.sub c h; simp at this
  refine ⟨a, c, b :: P, b, y, hP.pth.cons (H.symm hxb) hbP, by simp [H.ne hab, haP], by simp [(H.ne hbc).symm, hcP], hac, hab, H.symm hbc,
    H.symm hya, H.symm hyc, Or.inr ⟨?_, Or.inr ?_⟩⟩
  · obtain ⟨P', rfl⟩ := hP.pth.eq_cons; simp
  · obtain ⟨P', rfl⟩ := hP.pth.eq_cons; exact ⟨x, P', rfl, H.symm hxa⟩

theorem triangle [Fintype V] {a b c : V} (hab : A a b) (hac : A a c) (hbc : A b c) : HasTheta A D := by
  have hF : Acy A D {v | v ∉ [a, b, c]} := H.acy_compl (H.triangle_cyc hab hac hbc)
  have hFm {v : V} (h1 : v ≠ a) (h2 : v ≠ b) (h3 : v ≠ c) : v ∈ {v | v ∉ [a, b, c]} := by simp [h1, h2, h3]
  obtain ⟨v, hv, hvb, hvc⟩ := H.third hD a b c
  obtain ⟨P, x, y, hP⟩ := exists_long (A := A) (hFm (H.ne hv).symm hvb hvc)
  have key {P : List V} {x y : V} (h : Long A {v | v ∉ [a, b, c]} P x y) : ∃ z, ∀ w, A x w → w = z ∨ w = a ∨ w = b ∨ w = c := by
    obtain ⟨P', rfl⟩ := h.pth.eq_cons
    have h1 (w : V) (hw : A x w) : (∃ P'', P' = w :: P'') ∨ w = a ∨ w = b ∨ w = c := by
      by_cases k1 : w = a
      · simp [k1]
      by_cases k2 : w = b
      · simp [k2]
      by_cases k3 : w = c
      · simp [k3]
      exact Or.inl (H.long_head hF h hw (hFm k1 k2 k3)).2
    cases P' with
    | nil => exact ⟨a, fun w hw => by rcases h1 w hw with ⟨_, h⟩ | h; exacts [absurd h (by simp), Or.inr h]⟩
    | cons z P' => exact ⟨z, fun w hw => by rcases h1 w hw with ⟨_, h⟩ | h; exacts [Or.inl (List.cons.inj h).1.symm, Or.inr h]⟩
  have pair {P : List V} {x y : V} (h : Long A {v | v ∉ [a, b, c]} P x y) : (A x a ∧ A x b) ∨ (A x a ∧ A x c) ∨ (A x b ∧ A x c) := by
    obtain ⟨z, hz⟩ := key h
    obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x z a
    obtain ⟨w', hw', hw1', hw2'⟩ := H.third hD x z b
    obtain ⟨w'', hw'', hw1'', hw2''⟩ := H.third hD x z c
    rcases hz w hw with rfl | rfl | rfl | rfl
    · exact absurd rfl hw1
    · exact absurd rfl hw2
    · rcases hz w' hw' with rfl | rfl | rfl | rfl
      · exact absurd rfl hw1'
      · exact Or.inl ⟨hw', hw⟩
      · exact absurd rfl hw2'
      · exact Or.inr (Or.inr ⟨hw, hw'⟩)
    · rcases hz w'' hw'' with rfl | rfl | rfl | rfl
      · exact absurd rfl hw1''
      · exact Or.inr (Or.inl ⟨hw'', hw⟩)
      · exact Or.inr (Or.inr ⟨hw'', hw⟩)
      · exact absurd rfl hw2''
  have hperm (P : List V) (x y : V) (a' b' c' : V) (h : ∀ v, v ∈ [a, b, c] ↔ v ∈ [a', b', c']) (hP : Long A {v | v ∉ [a, b, c]} P x y) :
      Long A {v | v ∉ [a', b', c']} P x y := by
    have : {v | v ∉ [a, b, c]} = {v | v ∉ [a', b', c']} := by ext v; simp only [Set.mem_ofPred_eq, h]
    rwa [this] at hP
  have p1 : ∀ v, v ∈ [a, b, c] ↔ v ∈ [a, c, b] := fun v => by simp only [mem_cons, not_mem_nil, or_false]; tauto
  have p2 : ∀ v, v ∈ [a, b, c] ↔ v ∈ [b, c, a] := fun v => by simp only [mem_cons, not_mem_nil, or_false]; tauto
  have p3 : ∀ v, v ∈ [a, b, c] ↔ v ∈ [b, a, c] := fun v => by simp only [mem_cons, not_mem_nil, or_false]; tauto
  have p4 : ∀ v, v ∈ [a, b, c] ↔ v ∈ [c, a, b] := fun v => by simp only [mem_cons, not_mem_nil, or_false]; tauto
  have p5 : ∀ v, v ∈ [a, b, c] ↔ v ∈ [c, b, a] := fun v => by simp only [mem_cons, not_mem_nil, or_false]; tauto
  have hba := H.symm hab
  have hca := H.symm hac
  have hcb := H.symm hbc
  have hx := pair hP
  have hy := pair (H.long_reverse hP)
  by_cases hl : 2 ≤ P.length
  · rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy
    · exact H.same_pair hD hab hac hbc hP hl hx.1 hx.2 hy.1 hy.2
    · exact H.diff_pair hab hac hbc hP hx.1 hx.2 hy.1 hy.2
    · exact H.diff_pair hba hbc hac (hperm _ _ _ _ _ _ p3 hP) hx.2 hx.1 hy.1 hy.2
    · exact H.diff_pair hac hab hcb (hperm _ _ _ _ _ _ p1 hP) hx.1 hx.2 hy.1 hy.2
    · exact H.same_pair hD hac hab hcb (hperm _ _ _ _ _ _ p1 hP) hl hx.1 hx.2 hy.1 hy.2
    · exact H.diff_pair hca hcb hab (hperm _ _ _ _ _ _ p4 hP) hx.2 hx.1 hy.2 hy.1
    · exact H.diff_pair hbc hba hca (hperm _ _ _ _ _ _ p2 hP) hx.1 hx.2 hy.2 hy.1
    · exact H.diff_pair hcb hca hba (hperm _ _ _ _ _ _ p5 hP) hx.2 hx.1 hy.2 hy.1
    · exact H.same_pair hD hbc hba hca (hperm _ _ _ _ _ _ p2 hP) hl hx.1 hx.2 hy.1 hy.2
  · obtain ⟨P', rfl⟩ := hP.pth.eq_cons
    have hP' : P' = [] := by
      cases P' with
      | nil => rfl
      | cons _ _ => simp at hl
    subst hP'
    have h1 (w : V) (hw : A x w) : w = a ∨ w = b ∨ w = c := by
      by_contra h2
      push Not at h2
      obtain ⟨-, _, h3⟩ := H.long_head hF hP hw (hFm h2.1 h2.2.1 h2.2.2)
      simp at h3
    have h2 : A x a := by
      obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x b c
      rcases h1 w hw with rfl | rfl | rfl
      exacts [hw, absurd rfl hw1, absurd rfl hw2]
    have h3 : A x b := by
      obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x a c
      rcases h1 w hw with rfl | rfl | rfl
      exacts [absurd rfl hw1, hw, absurd rfl hw2]
    have h4 : A x c := by
      obtain ⟨w, hw, hw1, hw2⟩ := H.third hD x a b
      rcases h1 w hw with rfl | rfl | rfl
      exacts [absurd rfl hw1, absurd rfl hw2, hw]
    exact H.theta_k4 hab hac hbc h2 h3 h4

end simple

end Gr

end JacobiGaps.Core
