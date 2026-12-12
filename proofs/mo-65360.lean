import OMAStatements.S_mo_65360

namespace OMA.P_mo_65360

open OMA.S_mo_65360

/-! ### Part 0: Basic group lemmas -/

private theorem g_mul_left_cancel {α : Type} (G : GroupData α) {x y z : α}
    (h : G.mul x y = G.mul x z) : y = z := by
  have h1 := congrArg (G.mul (G.inv x)) h
  rw [← G.mul_assoc, ← G.mul_assoc, G.mul_left_inv, G.one_mul, G.one_mul] at h1
  exact h1

private theorem g_mul_right_inv {α : Type} (G : GroupData α) (x : α) :
    G.mul x (G.inv x) = G.one := by
  apply g_mul_left_cancel G (x := G.inv x)
  rw [← G.mul_assoc, G.mul_left_inv, G.one_mul, G.mul_one]

private theorem g_inv_unique {α : Type} (G : GroupData α) {x y : α}
    (h : G.mul x y = G.one) : y = G.inv x := by
  apply g_mul_left_cancel G (x := x)
  rw [h, g_mul_right_inv]

private theorem g_inv_one {α : Type} (G : GroupData α) : G.inv G.one = G.one :=
  (g_inv_unique G (G.one_mul G.one)).symm

private theorem g_inv_inv {α : Type} (G : GroupData α) (x : α) : G.inv (G.inv x) = x :=
  (g_inv_unique G (G.mul_left_inv x)).symm

private theorem g_inv_mul {α : Type} (G : GroupData α) (x y : α) :
    G.inv (G.mul x y) = G.mul (G.inv y) (G.inv x) := by
  symm
  apply g_inv_unique G
  rw [G.mul_assoc, ← G.mul_assoc y, g_mul_right_inv, G.one_mul, g_mul_right_inv]

/-! ### Part 1: Topological closure dichotomy and open-subgroup sufficiency -/

private theorem isOpen_left_translate {α : Type} (G : TopGroupData α)
    (U : α → Prop) (hU : G.IsOpen U) (a : α) :
    G.IsOpen (fun x => U (G.mul a x)) := by
  let S : (α → Prop) → Prop :=
    fun V => G.IsOpen V ∧ ∀ y, V y → U (G.mul a y)
  have hS : G.IsOpen (fun x => ∃ V, S V ∧ V x) :=
    G.isOpen_sUnion S (fun V hV => hV.1)
  have heq : (fun x => U (G.mul a x)) = (fun x => ∃ V, S V ∧ V x) := by
    funext x
    apply propext
    constructor
    · intro hx
      obtain ⟨Vx, Vy, _, hVy, hxa, hyx, hmul⟩ := G.continuous_mul U hU a x hx
      exact ⟨Vy, ⟨hVy, fun y hy => hmul a y hxa hy⟩, hyx⟩
    · rintro ⟨V, ⟨_, hVU⟩, hVx⟩
      exact hVU x hVx
  rw [heq]
  exact hS

private theorem closure_isSubgroup {α : Type} (G : TopGroupData α)
    (K : α → Prop) (hK : IsSubgroup G.toGroupData K) :
    IsSubgroup G.toGroupData (Closure G K) := by
  refine ⟨?_, ?_, ?_⟩
  · intro U _ hU1
    exact ⟨G.one, hU1, hK.1⟩
  · intro x y hx hy U hU hUxy
    obtain ⟨Vx, Vy, hVx, hVy, hVxx, hVyy, hmul⟩ := G.continuous_mul U hU x y hUxy
    obtain ⟨x', hVx', hKx'⟩ := hx Vx hVx hVxx
    obtain ⟨y', hVy', hKy'⟩ := hy Vy hVy hVyy
    exact ⟨G.mul x' y', hmul x' y' hVx' hVy', hK.2.1 x' y' hKx' hKy'⟩
  · intro x hx U hU hUix
    have hV : G.IsOpen (fun z => U (G.inv z)) := G.continuous_inv U hU
    obtain ⟨x', hUx', hKx'⟩ := hx _ hV hUix
    exact ⟨G.inv x', hUx', hK.2.2 x' hKx'⟩

private theorem closure_isClosed {α : Type} (G : TopGroupData α) (A : α → Prop) :
    IsClosed G (Closure G A) := by
  intro x hx U hU hUx
  obtain ⟨y, hUy, hy⟩ := hx U hU hUx
  exact hy U hU hUy

theorem part1_top_dichotomy {α : Type} (G : TopGroupData α) (H : α → Prop)
    (hH : IsMaximalClosedSubgroup G H) :
    (IsMaximalSubgroup G.toGroupData H ↔
      ∀ D, IsSubgroup G.toGroupData D → (∀ x, H x → D x) →
        IsDense G D → ∀ x, D x) ∧
    (G.IsOpen H → IsMaximalSubgroup G.toGroupData H) := by
  rcases hH with ⟨hHsub, hHcl, ⟨x0, hx0⟩, hHmax⟩
  constructor
  · constructor
    · intro hmax D hDsub hHD hDdense
      have hex : ∃ y, D y ∧ ¬ H y := by
        apply Classical.byContradiction
        intro hno
        have hDH : ∀ y, D y → H y := by
          intro y hDy
          apply Classical.byContradiction
          intro hnHy
          exact hno ⟨y, hDy, hnHy⟩
        have hclH : Closure G H x0 := by
          intro U hU hUx0
          obtain ⟨y, hUy, hDy⟩ := hDdense x0 U hU hUx0
          exact ⟨y, hUy, hDH y hDy⟩
        exact hx0 (hHcl x0 hclH)
      exact hmax.2.2 D hDsub hHD hex
    · intro hdense
      refine ⟨hHsub, ⟨x0, hx0⟩, ?_⟩
      intro K hKsub hHK ⟨k0, hk0K, hk0H⟩
      have hKcl_sub : IsSubgroup G.toGroupData (Closure G K) :=
        closure_isSubgroup G K hKsub
      have hKcl_cl : IsClosed G (Closure G K) :=
        closure_isClosed G K
      have hHKcl : ∀ x, H x → Closure G K x :=
        fun x hx U _ hUx => ⟨x, hUx, hHK x hx⟩
      have hk0cl : Closure G K k0 :=
        fun U _ hUk0 => ⟨k0, hUk0, hk0K⟩
      have hKdense : IsDense G K :=
        hHmax (Closure G K) hKcl_sub hKcl_cl hHKcl ⟨k0, hk0cl, hk0H⟩
      exact hdense K hKsub hHK hKdense
  · intro hHopen
    refine ⟨hHsub, ⟨x0, hx0⟩, ?_⟩
    intro K hKsub hHK ⟨k0, hk0K, hk0H⟩
    have hKcl : IsClosed G K := by
      intro y hy
      have hUopen : G.IsOpen (fun z => H (G.mul (G.inv y) z)) :=
        isOpen_left_translate G H hHopen (G.inv y)
      have hUy : H (G.mul (G.inv y) y) := by
        rw [G.mul_left_inv]; exact hHsub.1
      obtain ⟨z, hHz, hKz⟩ := hy _ hUopen hUy
      have hKz' : K (G.mul (G.inv y) z) := hHK _ hHz
      have hinv : K (G.inv (G.mul (G.inv y) z)) := hKsub.2.2 _ hKz'
      have hy_eq : y = G.mul z (G.inv (G.mul (G.inv y) z)) := by
        rw [g_inv_mul, g_inv_inv, ← G.mul_assoc, g_mul_right_inv, G.one_mul]
      rw [hy_eq]
      exact hKsub.2.1 z _ hKz hinv
    exact hHmax K hKsub hKcl hHK ⟨k0, hk0K, hk0H⟩

/-! ### Part 2: Quotient correspondence -/

private theorem surjHom_map_one {α β : Type} {G : GroupData α} {Q : GroupData β}
    (π : SurjHom G Q) : π.toFun G.one = Q.one := by
  apply g_mul_left_cancel Q (x := π.toFun G.one)
  rw [← π.map_mul, G.one_mul, Q.mul_one]

private theorem surjHom_map_inv {α β : Type} {G : GroupData α} {Q : GroupData β}
    (π : SurjHom G Q) (x : α) : π.toFun (G.inv x) = Q.inv (π.toFun x) := by
  apply g_inv_unique Q
  rw [← π.map_mul, g_mul_right_inv, surjHom_map_one]

theorem part2_quotient_correspondence {α β : Type} (G : GroupData α) (Q : GroupData β)
    (π : SurjHom G Q) (H : α → Prop)
    (hHsub : IsSubgroup G H) (hker : ∀ x, π.toFun x = Q.one → H x) :
    IsMaximalSubgroup G H ↔
      IsMaximalSubgroup Q (fun q => ∃ x, H x ∧ π.toFun x = q) := by
  let imgH : β → Prop := fun q => ∃ x, H x ∧ π.toFun x = q
  have himgH_sub : IsSubgroup Q imgH := by
    refine ⟨⟨G.one, hHsub.1, surjHom_map_one π⟩, ?_, ?_⟩
    · rintro q1 q2 ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩
      exact ⟨G.mul x1 x2, hHsub.2.1 x1 x2 hx1 hx2, π.map_mul x1 x2⟩
    · rintro q ⟨x, hx, rfl⟩
      exact ⟨G.inv x, hHsub.2.2 x hx, surjHom_map_inv π x⟩
  have hmem_iff : ∀ x, imgH (π.toFun x) ↔ H x := by
    intro x
    constructor
    · rintro ⟨y, hyH, hyx⟩
      have hker_el : π.toFun (G.mul (G.inv y) x) = Q.one := by
        rw [π.map_mul, surjHom_map_inv, hyx, Q.mul_left_inv]
      have hdiff : H (G.mul (G.inv y) x) := hker _ hker_el
      have hx_eq : x = G.mul y (G.mul (G.inv y) x) := by
        rw [← G.mul_assoc, g_mul_right_inv, G.one_mul]
      rw [hx_eq]
      exact hHsub.2.1 y _ hyH hdiff
    · intro hx
      exact ⟨x, hx, rfl⟩
  constructor
  · rintro ⟨_, ⟨x0, hx0⟩, hmax⟩
    refine ⟨himgH_sub, ⟨π.toFun x0, fun h => hx0 ((hmem_iff x0).mp h)⟩, ?_⟩
    intro L hLsub hHL ⟨q0, hq0L, hq0H⟩
    let K : α → Prop := fun x => L (π.toFun x)
    have hKsub : IsSubgroup G K := by
      refine ⟨?_, ?_, ?_⟩
      · show L (π.toFun G.one); rw [surjHom_map_one]; exact hLsub.1
      · intro x y hx hy
        show L (π.toFun (G.mul x y)); rw [π.map_mul]; exact hLsub.2.1 _ _ hx hy
      · intro x hx
        show L (π.toFun (G.inv x)); rw [surjHom_map_inv]; exact hLsub.2.2 _ hx
    have hHK : ∀ x, H x → K x := fun x hx => hHL _ ⟨x, hx, rfl⟩
    obtain ⟨y0, hy0⟩ := π.surj q0
    have hy0K : K y0 := by show L (π.toFun y0); rw [hy0]; exact hq0L
    have hy0H : ¬ H y0 := fun h => hq0H ⟨y0, h, hy0⟩
    have hKall : ∀ x, K x := hmax K hKsub hHK ⟨y0, hy0K, hy0H⟩
    intro q
    obtain ⟨x, rfl⟩ := π.surj q
    exact hKall x
  · rintro ⟨_, ⟨q0, hq0⟩, hmax⟩
    obtain ⟨x0, hx0⟩ := π.surj q0
    refine ⟨hHsub, ⟨x0, fun h => hq0 ⟨x0, h, hx0⟩⟩, ?_⟩
    intro K hKsub hHK ⟨k0, hk0K, hk0H⟩
    let imgK : β → Prop := fun q => ∃ x, K x ∧ π.toFun x = q
    have himgK_sub : IsSubgroup Q imgK := by
      refine ⟨⟨G.one, hKsub.1, surjHom_map_one π⟩, ?_, ?_⟩
      · rintro q1 q2 ⟨x1, hx1, rfl⟩ ⟨x2, hx2, rfl⟩
        exact ⟨G.mul x1 x2, hKsub.2.1 x1 x2 hx1 hx2, π.map_mul x1 x2⟩
      · rintro q ⟨x, hx, rfl⟩
        exact ⟨G.inv x, hKsub.2.2 x hx, surjHom_map_inv π x⟩
    have hHL : ∀ q, imgH q → imgK q := by
      rintro q ⟨x, hx, rfl⟩
      exact ⟨x, hHK x hx, rfl⟩
    have hk0_in : imgK (π.toFun k0) := ⟨k0, hk0K, rfl⟩
    have hk0_not : ¬ imgH (π.toFun k0) := fun h => hk0H ((hmem_iff k0).mp h)
    have himgK_all : ∀ q, imgK q := hmax imgK himgK_sub hHL ⟨π.toFun k0, hk0_in, hk0_not⟩
    intro x
    obtain ⟨y, hyK, hyx⟩ := himgK_all (π.toFun x)
    have hker_el : π.toFun (G.mul (G.inv y) x) = Q.one := by
      rw [π.map_mul, surjHom_map_inv, hyx, Q.mul_left_inv]
    have hdiff : K (G.mul (G.inv y) x) := hHK _ (hker _ hker_el)
    have hx_eq : x = G.mul y (G.mul (G.inv y) x) := by
      rw [← G.mul_assoc, g_mul_right_inv, G.one_mul]
    rw [hx_eq]
    exact hKsub.2.1 y _ hyK hdiff

/-! ### Part 3: Primitivity equivalence and 2-transitive stabilizer theorem -/

theorem part3_primitivity {α : Type} (G : GroupData α) (H : α → Prop)
    (hHsub : IsSubgroup G H) (hHprop : ∃ x, ¬ H x) :
    IsMaximalSubgroup G H ↔ IsPrimitiveCosetAction G H := by
  constructor
  · rintro ⟨_, _, hmax⟩ R ⟨hrefl, hsymm, htrans, hleft, hcoset⟩ ⟨x0, y0, hRxy, hnH⟩
    let K : α → Prop := fun g => R G.one g
    have hKsub : IsSubgroup G K := by
      refine ⟨hrefl G.one, ?_, ?_⟩
      · intro a b ha hb
        have h1 : R a (G.mul a b) := by
          have h := hleft a G.one b hb
          rw [G.mul_one] at h
          exact h
        exact htrans G.one a (G.mul a b) ha h1
      · intro a ha
        have h1 : R (G.inv a) G.one := by
          have h := hleft (G.inv a) G.one a ha
          rw [G.mul_one, G.mul_left_inv] at h
          exact h
        exact hsymm _ _ h1
    have hHK : ∀ h, H h → K h := by
      intro h hh
      have h1 := hcoset G.one h hh
      rw [G.one_mul] at h1
      exact h1
    have hk0 : K (G.mul (G.inv x0) y0) := by
      have h1 := hleft (G.inv x0) x0 y0 hRxy
      rw [G.mul_left_inv] at h1
      exact h1
    have hKall : ∀ g, K g := hmax K hKsub hHK ⟨G.mul (G.inv x0) y0, hk0, hnH⟩
    intro x y
    have h1 := hleft x G.one (G.mul (G.inv x) y) (hKall (G.mul (G.inv x) y))
    rw [G.mul_one, ← G.mul_assoc, g_mul_right_inv, G.one_mul] at h1
    exact h1
  · intro hprim
    refine ⟨hHsub, hHprop, ?_⟩
    intro K hKsub hHK ⟨k0, hk0K, hk0H⟩
    let R : α → α → Prop := fun x y => K (G.mul (G.inv x) y)
    have hR : IsCosetCongruence G H R := by
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · intro x; show K (G.mul (G.inv x) x); rw [G.mul_left_inv]; exact hKsub.1
      · intro x y hxy
        show K (G.mul (G.inv y) x)
        have h := hKsub.2.2 _ hxy
        rw [g_inv_mul, g_inv_inv] at h
        exact h
      · intro x y z hxy hyz
        show K (G.mul (G.inv x) z)
        have h := hKsub.2.1 _ _ hxy hyz
        rw [G.mul_assoc, ← G.mul_assoc y, g_mul_right_inv, G.one_mul] at h
        exact h
      · intro g x y hxy
        show K (G.mul (G.inv (G.mul g x)) (G.mul g y))
        rw [g_inv_mul, G.mul_assoc, ← G.mul_assoc (G.inv g) g y, G.mul_left_inv, G.one_mul]
        exact hxy
      · intro x h hh
        show K (G.mul (G.inv x) (G.mul x h))
        rw [← G.mul_assoc, G.mul_left_inv, G.one_mul]
        exact hHK h hh
    have h1k0 : R G.one k0 := by
      show K (G.mul (G.inv G.one) k0)
      rw [g_inv_one, G.one_mul]
      exact hk0K
    have hn1k0 : ¬ H (G.mul (G.inv G.one) k0) := by
      rw [g_inv_one, G.one_mul]
      exact hk0H
    have hRall : ∀ x y, R x y := hprim R hR ⟨G.one, k0, h1k0, hn1k0⟩
    intro g
    have h : K (G.mul (G.inv G.one) g) := hRall G.one g
    rw [g_inv_one, G.one_mul] at h
    exact h

theorem part4_two_transitive {α : Type} (G : GroupData α) (X : Type)
    (αAct : GroupAction G X)
    (hdec : ∀ x y : X, x = y ∨ x ≠ y)
    (h2t : IsTwoTransitive G X αAct)
    (x0 x1 : X) (hne : x0 ≠ x1) :
    IsMaximalSubgroup G (fun g => αAct.act g x0 = x0) := by
  let H : α → Prop := fun g => αAct.act g x0 = x0
  have hHsub : IsSubgroup G H := by
    refine ⟨αAct.act_one x0, ?_, ?_⟩
    · intro g h hg hh
      show αAct.act (G.mul g h) x0 = x0
      rw [αAct.act_mul, hh, hg]
    · intro g hg
      show αAct.act (G.inv g) x0 = x0
      have h1 := congrArg (αAct.act (G.inv g)) hg
      rw [← αAct.act_mul, G.mul_left_inv, αAct.act_one] at h1
      exact h1.symm
  have hHprop : ∃ g, ¬ H g := by
    obtain ⟨g, hg1, _⟩ := h2t x0 x1 x1 x0 hne hne.symm
    exact ⟨g, fun h => hne (h.symm.trans hg1)⟩
  refine ⟨hHsub, hHprop, ?_⟩
  intro K hKsub hHK ⟨k0, hk0K, hk0H⟩ g
  cases hdec (αAct.act g x0) x0 with
  | inl heq => exact hHK g heq
  | inr hne_g =>
    obtain ⟨h, hh0, hhk⟩ := h2t x0 (αAct.act k0 x0) x0 (αAct.act g x0)
      (fun h => hk0H h.symm) (fun h => hne_g h.symm)
    have hhK : K h := hHK h hh0
    have hhk_g : H (G.mul (G.inv (G.mul h k0)) g) := by
      show αAct.act (G.mul (G.inv (G.mul h k0)) g) x0 = x0
      rw [αAct.act_mul, ← hhk, ← αAct.act_mul h k0, ← αAct.act_mul, G.mul_left_inv, αAct.act_one]
    have hremK : K (G.mul (G.inv (G.mul h k0)) g) := hHK _ hhk_g
    have hhkK : K (G.mul h k0) := hKsub.2.1 h k0 hhK hk0K
    have hg_eq : g = G.mul (G.mul h k0) (G.mul (G.inv (G.mul h k0)) g) := by
      rw [← G.mul_assoc, g_mul_right_inv, G.one_mul]
    rw [hg_eq]
    exact hKsub.2.1 _ _ hhkK hremK

/-! ### Part 5: Positive Lie-type class — Borel subgroup `B ⊂ SL_2(F)` -/

private theorem f_add_zero (F : FieldData) (x : F.Carrier) : F.add x F.zero = x := by
  rw [F.add_comm, F.zero_add]

private theorem f_add_right_neg (F : FieldData) (x : F.Carrier) : F.add x (F.neg x) = F.zero := by
  rw [F.add_comm, F.add_left_neg]

private theorem f_mul_one (F : FieldData) (x : F.Carrier) : F.mul x F.one = x := by
  rw [F.mul_comm, F.one_mul]

private theorem f_right_distrib (F : FieldData) (x y z : F.Carrier) :
    F.mul (F.add x y) z = F.add (F.mul x z) (F.mul y z) := by
  rw [F.mul_comm, F.left_distrib, F.mul_comm z x, F.mul_comm z y]

private theorem f_mul_zero (F : FieldData) (x : F.Carrier) : F.mul x F.zero = F.zero := by
  have h1 : F.add (F.mul x F.zero) (F.mul x F.zero) = F.mul x F.zero := by
    rw [← F.left_distrib, F.zero_add]
  have h2 := congrArg (F.add (F.neg (F.mul x F.zero))) h1
  rw [← F.add_assoc, F.add_left_neg, F.zero_add] at h2
  exact h2

private theorem f_zero_mul (F : FieldData) (x : F.Carrier) : F.mul F.zero x = F.zero := by
  rw [F.mul_comm, f_mul_zero]

private theorem f_neg_zero (F : FieldData) : F.neg F.zero = F.zero := by
  have h := F.add_left_neg F.zero
  rw [f_add_zero] at h
  exact h

private theorem f_neg_unique (F : FieldData) {x y : F.Carrier}
    (h : F.add x y = F.zero) : y = F.neg x := by
  have h1 := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, F.add_left_neg, F.zero_add, f_add_zero] at h1
  exact h1

private theorem f_neg_neg (F : FieldData) (x : F.Carrier) : F.neg (F.neg x) = x :=
  (f_neg_unique F (F.add_left_neg x)).symm

private theorem f_neg_add (F : FieldData) (x y : F.Carrier) :
    F.neg (F.add x y) = F.add (F.neg x) (F.neg y) := by
  symm
  apply f_neg_unique F
  rw [F.add_assoc, ← F.add_assoc y (F.neg x) (F.neg y), F.add_comm y (F.neg x),
    F.add_assoc (F.neg x) y (F.neg y), f_add_right_neg, f_add_zero, f_add_right_neg]

private theorem f_mul_neg (F : FieldData) (x y : F.Carrier) :
    F.mul x (F.neg y) = F.neg (F.mul x y) := by
  apply f_neg_unique F
  rw [← F.left_distrib, f_add_right_neg, f_mul_zero]

private theorem f_neg_mul (F : FieldData) (x y : F.Carrier) :
    F.mul (F.neg x) y = F.neg (F.mul x y) := by
  rw [F.mul_comm, f_mul_neg, F.mul_comm]

private theorem f_add_cancel_left (F : FieldData) {x y z : F.Carrier}
    (h : F.add x y = F.add x z) : y = z := by
  have h1 := congrArg (F.add (F.neg x)) h
  rw [← F.add_assoc, ← F.add_assoc, F.add_left_neg, F.zero_add, F.zero_add] at h1
  exact h1

private theorem f_inv_mul_cancel (F : FieldData) (x : F.Carrier) (hx : x ≠ F.zero) :
    F.mul (F.inv x) x = F.one := by
  rw [F.mul_comm, F.mul_inv_cancel x hx]

private def mkSL2Group (F : FieldData) : GroupData (SL2 F) where
  one :=
    { a := F.one
      b := F.zero
      c := F.zero
      d := F.one
      det_one := by
        rw [F.one_mul, f_zero_mul, f_neg_zero, f_add_zero] }
  mul := fun M N =>
    { a := F.add (F.mul M.a N.a) (F.mul M.b N.c)
      b := F.add (F.mul M.a N.b) (F.mul M.b N.d)
      c := F.add (F.mul M.c N.a) (F.mul M.d N.c)
      d := F.add (F.mul M.c N.b) (F.mul M.d N.d)
      det_one := by
        have hdet :
            F.add (F.mul (F.add (F.mul M.a N.a) (F.mul M.b N.c)) (F.add (F.mul M.c N.b) (F.mul M.d N.d)))
              (F.neg (F.mul (F.add (F.mul M.a N.b) (F.mul M.b N.d)) (F.add (F.mul M.c N.a) (F.mul M.d N.c)))) =
            F.mul (F.add (F.mul M.a M.d) (F.neg (F.mul M.b M.c)))
              (F.add (F.mul N.a N.d) (F.neg (F.mul N.b N.c))) := by
          rw [F.left_distrib, f_right_distrib, f_right_distrib,
            F.left_distrib, f_right_distrib, f_right_distrib,
            f_neg_add, f_neg_add, f_neg_add]
          rw [F.left_distrib, f_right_distrib, f_right_distrib,
            f_neg_mul, f_mul_neg, f_neg_mul, f_mul_neg, f_neg_neg]
          have ht1 : F.mul (F.mul M.a N.a) (F.mul M.c N.b) = F.mul (F.mul M.a N.b) (F.mul M.c N.a) := by
            rw [F.mul_assoc, F.mul_assoc, F.mul_comm N.a (F.mul M.c N.b),
              F.mul_assoc M.c N.b N.a, F.mul_comm N.b N.a, ← F.mul_assoc M.c N.a N.b,
              F.mul_comm (F.mul M.c N.a) N.b]
          have ht2 : F.mul (F.mul M.b N.c) (F.mul M.d N.d) = F.mul (F.mul M.b N.d) (F.mul M.d N.c) := by
            rw [F.mul_assoc, F.mul_assoc, F.mul_comm N.c (F.mul M.d N.d),
              F.mul_assoc M.d N.d N.c, F.mul_comm N.d N.c, ← F.mul_assoc M.d N.c N.d,
              F.mul_comm (F.mul M.d N.c) N.d]
          have hmul4 : ∀ w x y z, F.mul (F.mul w x) (F.mul y z) = F.mul (F.mul w y) (F.mul x z) :=
            fun w x y z => by
              rw [F.mul_assoc w x, ← F.mul_assoc x y z, F.mul_comm x y,
                F.mul_assoc y x z, ← F.mul_assoc w y]
          have hAD : F.mul (F.mul M.a N.a) (F.mul M.d N.d) = F.mul (F.mul M.a M.d) (F.mul N.a N.d) :=
            hmul4 M.a N.a M.d N.d
          have hBC : F.mul (F.mul M.b N.c) (F.mul M.c N.b) = F.mul (F.mul M.b M.c) (F.mul N.b N.c) := by
            rw [hmul4 M.b N.c M.c N.b, F.mul_comm N.c N.b]
          have hADBC : F.mul (F.mul M.a N.b) (F.mul M.d N.c) = F.mul (F.mul M.a M.d) (F.mul N.b N.c) :=
            hmul4 M.a N.b M.d N.c
          have hBCAD : F.mul (F.mul M.b N.d) (F.mul M.c N.a) = F.mul (F.mul M.b M.c) (F.mul N.a N.d) := by
            rw [hmul4 M.b N.d M.c N.a, F.mul_comm N.d N.a]
          rw [ht1, ht2, hAD, hBC, hADBC, hBCAD]
          let X := F.mul (F.mul M.a N.b) (F.mul M.c N.a)
          let Y := F.mul (F.mul M.b N.d) (F.mul M.d N.c)
          let P := F.mul (F.mul M.a M.d) (F.mul N.a N.d)
          let Q := F.mul (F.mul M.b M.c) (F.mul N.b N.c)
          let R := F.mul (F.mul M.a M.d) (F.mul N.b N.c)
          let S := F.mul (F.mul M.b M.c) (F.mul N.a N.d)
          have h1 : F.add (F.add X Q) (F.add P Y) = F.add (F.add X Y) (F.add P Q) := by
            rw [F.add_assoc X Q, F.add_comm Q (F.add P Y), F.add_assoc P Y Q,
              F.add_comm Y Q, ← F.add_assoc P Q Y, F.add_comm (F.add P Q) Y, ← F.add_assoc]
          have h2 : F.add (F.add (F.neg X) (F.neg S)) (F.add (F.neg R) (F.neg Y)) =
              F.add (F.add (F.neg X) (F.neg Y)) (F.add (F.neg S) (F.neg R)) := by
            rw [F.add_assoc (F.neg X), F.add_comm (F.neg S) (F.add (F.neg R) (F.neg Y)),
              F.add_assoc (F.neg R), F.add_comm (F.neg Y) (F.neg S),
              ← F.add_assoc (F.neg R), F.add_comm (F.add (F.neg R) (F.neg S)) (F.neg Y),
              ← F.add_assoc, F.add_comm (F.neg R) (F.neg S)]
          have h3 : F.add (F.add X Y) (F.add (F.neg X) (F.neg Y)) = F.zero := by
            rw [F.add_assoc, ← F.add_assoc Y (F.neg X) (F.neg Y),
              F.add_comm Y (F.neg X), F.add_assoc (F.neg X) Y (F.neg Y),
              f_add_right_neg, f_add_zero, f_add_right_neg]
          rw [h1, h2, F.add_assoc (F.add X Y),
            ← F.add_assoc (F.add P Q) (F.add (F.neg X) (F.neg Y)),
            F.add_comm (F.add P Q) (F.add (F.neg X) (F.neg Y)),
            F.add_assoc (F.add (F.neg X) (F.neg Y)) (F.add P Q),
            ← F.add_assoc (F.add X Y) (F.add (F.neg X) (F.neg Y)), h3, F.zero_add]
          rw [F.add_assoc P Q, F.add_comm Q (F.add (F.neg S) (F.neg R)),
            F.add_assoc (F.neg S) (F.neg R) Q, ← F.add_assoc P (F.neg S)]
        rw [hdet, M.det_one, N.det_one, F.one_mul] }
  inv := fun M =>
    { a := M.d
      b := F.neg M.b
      c := F.neg M.c
      d := M.a
      det_one := by
        rw [F.mul_comm M.d M.a, f_neg_mul, f_mul_neg, f_neg_neg]
        exact M.det_one }
  mul_assoc := fun A B C => by
    have h4 : ∀ w x y z, F.add (F.add w x) (F.add y z) = F.add (F.add w y) (F.add x z) := fun w x y z => by
      rw [F.add_assoc w x, ← F.add_assoc x y z, F.add_comm x y, F.add_assoc y x z, ← F.add_assoc w y]
    cases A with | mk a1 b1 c1 d1 hd1 =>
    cases B with | mk a2 b2 c2 d2 hd2 =>
    cases C with | mk a3 b3 c3 d3 hd3 =>
    congr 1 <;>
      (rw [f_right_distrib, f_right_distrib, F.left_distrib, F.left_distrib,
        F.mul_assoc, F.mul_assoc, F.mul_assoc, F.mul_assoc]; exact h4 _ _ _ _)
  one_mul := fun A => by
    cases A with | mk a b c d hd =>
    congr 1
    · rw [F.one_mul, f_zero_mul, f_add_zero]
    · rw [F.one_mul, f_zero_mul, f_add_zero]
    · rw [f_zero_mul, F.one_mul, F.zero_add]
    · rw [f_zero_mul, F.one_mul, F.zero_add]
  mul_one := fun A => by
    cases A with | mk a b c d hd =>
    congr 1
    · rw [f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_mul_one, F.zero_add]
    · rw [f_mul_one, f_mul_zero, f_add_zero]
    · rw [f_mul_zero, f_mul_one, F.zero_add]
  mul_left_inv := fun A => by
    cases A with | mk a b c d hd =>
    congr 1
    · change F.add (F.mul d a) (F.mul (F.neg b) c) = F.one
      rw [F.mul_comm d a, f_neg_mul]; exact hd
    · change F.add (F.mul d b) (F.mul (F.neg b) d) = F.zero
      rw [f_neg_mul, F.mul_comm d b, f_add_right_neg]
    · change F.add (F.mul (F.neg c) a) (F.mul a c) = F.zero
      rw [f_neg_mul, F.mul_comm c a, F.add_left_neg]
    · change F.add (F.mul (F.neg c) b) (F.mul a d) = F.one
      rw [f_neg_mul, F.mul_comm c b, F.add_comm]; exact hd

private theorem sl2_ext {F : FieldData} {M N : SL2 F}
    (ha : M.a = N.a) (hb : M.b = N.b) (hc : M.c = N.c) (hd : M.d = N.d) : M = N := by
  cases M; cases N
  subst ha; subst hb; subst hc; subst hd
  rfl

private def sl2W (F : FieldData) : SL2 F where
  a := F.zero
  b := F.neg F.one
  c := F.one
  d := F.zero
  det_one := by
    rw [f_zero_mul, F.zero_add, f_neg_mul, F.one_mul, f_neg_neg]

private def sl2Upper (F : FieldData) (u : F.Carrier) : SL2 F where
  a := F.one
  b := u
  c := F.zero
  d := F.one
  det_one := by
    rw [F.one_mul, f_mul_zero, f_neg_zero, f_add_zero]

private def sl2Diag (F : FieldData) (r : F.Carrier) (hr : r ≠ F.zero) : SL2 F where
  a := r
  b := F.zero
  c := F.zero
  d := F.inv r
  det_one := by
    rw [F.mul_inv_cancel r hr, f_zero_mul, f_neg_zero, f_add_zero]

private theorem sl2_bruhat_to_w (F : FieldData) (M : SL2 F) (hc : M.c ≠ F.zero) :
    let G := mkSL2Group F
    let U1 := sl2Upper F (F.neg (F.mul M.a (F.inv M.c)))
    let U2 := sl2Upper F (F.neg (F.mul M.d (F.inv M.c)))
    let D := sl2Diag F M.c hc
    G.mul D (G.mul (G.mul U1 M) U2) = sl2W F := by
  let G := mkSL2Group F
  let U1 := sl2Upper F (F.neg (F.mul M.a (F.inv M.c)))
  let U2 := sl2Upper F (F.neg (F.mul M.d (F.inv M.c)))
  let D := sl2Diag F M.c hc
  have h1 : G.mul U1 M =
      { a := F.zero
        b := F.neg (F.inv M.c)
        c := M.c
        d := M.d
        det_one := by
          rw [f_zero_mul, F.zero_add, f_neg_mul, f_inv_mul_cancel F M.c hc, f_neg_neg] } := by
    apply sl2_ext
    · change F.add (F.mul F.one M.a) (F.mul (F.neg (F.mul M.a (F.inv M.c))) M.c) = F.zero
      rw [F.one_mul, f_neg_mul, F.mul_assoc, f_inv_mul_cancel F M.c hc, f_mul_one, f_add_right_neg]
    · change F.add (F.mul F.one M.b) (F.mul (F.neg (F.mul M.a (F.inv M.c))) M.d) = F.neg (F.inv M.c)
      rw [F.one_mul, f_neg_mul, F.mul_assoc M.a (F.inv M.c) M.d,
        F.mul_comm (F.inv M.c) M.d, ← F.mul_assoc M.a M.d (F.inv M.c)]
      have hdet := congrArg (fun z => F.mul z (F.inv M.c)) M.det_one
      rw [f_right_distrib, f_neg_mul, F.mul_assoc M.b M.c (F.inv M.c),
        F.mul_inv_cancel M.c hc, f_mul_one, F.one_mul] at hdet
      have h2 := congrArg F.neg hdet
      rw [f_neg_add, f_neg_neg, F.add_comm] at h2
      exact h2
    · change F.add (F.mul F.zero M.a) (F.mul F.one M.c) = M.c
      rw [f_zero_mul, F.one_mul, F.zero_add]
    · change F.add (F.mul F.zero M.b) (F.mul F.one M.d) = M.d
      rw [f_zero_mul, F.one_mul, F.zero_add]
  have h2 : G.mul (G.mul U1 M) U2 =
      { a := F.zero
        b := F.neg (F.inv M.c)
        c := M.c
        d := F.zero
        det_one := by
          rw [f_zero_mul, F.zero_add, f_neg_mul, f_inv_mul_cancel F M.c hc, f_neg_neg] } := by
    rw [h1]
    apply sl2_ext
    · change F.add (F.mul F.zero F.one) (F.mul (F.neg (F.inv M.c)) F.zero) = F.zero
      rw [f_zero_mul, f_mul_zero, F.zero_add]
    · change F.add (F.mul F.zero (F.neg (F.mul M.d (F.inv M.c)))) (F.mul (F.neg (F.inv M.c)) F.one) =
        F.neg (F.inv M.c)
      rw [f_zero_mul, f_mul_one, F.zero_add]
    · change F.add (F.mul M.c F.one) (F.mul M.d F.zero) = M.c
      rw [f_mul_one, f_mul_zero, f_add_zero]
    · change F.add (F.mul M.c (F.neg (F.mul M.d (F.inv M.c)))) (F.mul M.d F.one) = F.zero
      rw [f_mul_neg, f_mul_one, F.mul_comm M.c (F.mul M.d (F.inv M.c)),
        F.mul_assoc M.d (F.inv M.c) M.c, f_inv_mul_cancel F M.c hc, f_mul_one, F.add_left_neg]
  dsimp only
  rw [h2]
  apply sl2_ext
  · change F.add (F.mul M.c F.zero) (F.mul F.zero M.c) = F.zero
    rw [f_mul_zero, f_zero_mul, F.zero_add]
  · change F.add (F.mul M.c (F.neg (F.inv M.c))) (F.mul F.zero F.zero) = F.neg F.one
    rw [f_mul_neg, F.mul_inv_cancel M.c hc, f_zero_mul, f_add_zero]
  · change F.add (F.mul F.zero F.zero) (F.mul (F.inv M.c) M.c) = F.one
    rw [f_zero_mul, f_inv_mul_cancel F M.c hc, F.zero_add]
  · change F.add (F.mul F.zero (F.neg (F.inv M.c))) (F.mul (F.inv M.c) F.zero) = F.zero
    rw [f_zero_mul, f_mul_zero, F.zero_add]

theorem part5_sl2_borel_maximal (F : FieldData) :
    ∃ (G : GroupData (SL2 F)),
      (G.one.a = F.one ∧ G.one.b = F.zero ∧ G.one.c = F.zero ∧ G.one.d = F.one) ∧
      (∀ M N : SL2 F,
        (G.mul M N).a = F.add (F.mul M.a N.a) (F.mul M.b N.c) ∧
        (G.mul M N).b = F.add (F.mul M.a N.b) (F.mul M.b N.d) ∧
        (G.mul M N).c = F.add (F.mul M.c N.a) (F.mul M.d N.c) ∧
        (G.mul M N).d = F.add (F.mul M.c N.b) (F.mul M.d N.d)) ∧
      IsMaximalSubgroup G (sl2Borel F) := by
  let G := mkSL2Group F
  refine ⟨G, ⟨rfl, rfl, rfl, rfl⟩, fun M N => ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  have hBsub : IsSubgroup G (sl2Borel F) := by
    refine ⟨rfl, ?_, ?_⟩
    · intro M N hM hN
      change F.add (F.mul M.c N.a) (F.mul M.d N.c) = F.zero
      rw [hM, hN, f_zero_mul, f_mul_zero, F.zero_add]
    · intro M hM
      change F.neg M.c = F.zero
      rw [hM, f_neg_zero]
  have hBprop : ∃ M : SL2 F, ¬ sl2Borel F M :=
    ⟨sl2W F, fun h => F.zero_ne_one h.symm⟩
  refine ⟨hBsub, hBprop, ?_⟩
  intro K hKsub hBK ⟨M0, hM0K, hM0B⟩
  have hwK : K (sl2W F) := by
    have hbruh := sl2_bruhat_to_w F M0 hM0B
    rw [← hbruh]
    exact hKsub.2.1 _ _ (hBK _ rfl)
      (hKsub.2.1 _ _ (hKsub.2.1 _ _ (hBK _ rfl) hM0K) (hBK _ rfl))
  intro N
  cases F.eq_or_ne N.c F.zero with
  | inl hc0 => exact hBK N hc0
  | inr hcne =>
    let U1 := sl2Upper F (F.neg (F.mul N.a (F.inv N.c)))
    let U2 := sl2Upper F (F.neg (F.mul N.d (F.inv N.c)))
    let D := sl2Diag F N.c hcne
    have hbruh : G.mul D (G.mul (G.mul U1 N) U2) = sl2W F :=
      sl2_bruhat_to_w F N hcne
    have hDU1 : K (G.inv (G.mul D U1)) :=
      hKsub.2.2 _ (hKsub.2.1 _ _ (hBK _ rfl) (hBK _ rfl))
    have hU2inv : K (G.inv U2) := hKsub.2.2 _ (hBK _ rfl)
    have hN_eq : N = G.mul (G.mul (G.inv (G.mul D U1)) (sl2W F)) (G.inv U2) := by
      rw [← hbruh]
      rw [← G.mul_assoc D (G.mul U1 N) U2, ← G.mul_assoc D U1 N,
        ← G.mul_assoc (G.inv (G.mul D U1)) (G.mul (G.mul D U1) N) U2,
        ← G.mul_assoc (G.inv (G.mul D U1)) (G.mul D U1) N,
        G.mul_left_inv, G.one_mul, G.mul_assoc, g_mul_right_inv, G.mul_one]
    rw [hN_eq]
    exact hKsub.2.1 _ _ (hKsub.2.1 _ _ hDU1 hwK) hU2inv

/-! ### Part 6: Explicit separation witness in `Q ⋊_2 Z` -/

private theorem rawQEq_refl (x : RawQ) : rawQEq x x := rfl

private theorem rawQEq_symm {x y : RawQ} (h : rawQEq x y) : rawQEq y x := h.symm

private theorem int_mul_right_cancel {a b c : Int} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  have h1 : (a - b) * c = 0 := by
    rw [Int.sub_mul, h, Int.sub_self]
  cases Int.mul_eq_zero.mp h1 with
  | inl hab => exact Int.sub_eq_zero.mp hab
  | inr hc0 => exact absurd hc0 hc

private theorem nat_succ_int_ne_zero (d : Nat) : ((d + 1 : Nat) : Int) ≠ 0 := by
  omega

private theorem rawQEq_trans {x y z : RawQ} (hxy : rawQEq x y) (hyz : rawQEq y z) :
    rawQEq x z := by
  unfold rawQEq at hxy hyz ⊢
  apply int_mul_right_cancel (nat_succ_int_ne_zero y.2)
  calc x.1 * ((z.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int)
      = (x.1 * ((y.2 + 1 : Nat) : Int)) * ((z.2 + 1 : Nat) : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((z.2 + 1 : Nat) : Int), ← Int.mul_assoc]
    _ = (y.1 * ((x.2 + 1 : Nat) : Int)) * ((z.2 + 1 : Nat) : Int) := by rw [hxy]
    _ = (y.1 * ((z.2 + 1 : Nat) : Int)) * ((x.2 + 1 : Nat) : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((x.2 + 1 : Nat) : Int), ← Int.mul_assoc]
    _ = (z.1 * ((y.2 + 1 : Nat) : Int)) * ((x.2 + 1 : Nat) : Int) := by rw [hyz]
    _ = z.1 * ((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) := by
        rw [Int.mul_assoc, Int.mul_comm ((y.2 + 1 : Nat) : Int), ← Int.mul_assoc]

private theorem rawQ_quot_eq_iff {x y : RawQ} :
    Quot.mk rawQEq x = Quot.mk rawQEq y ↔ rawQEq x y := by
  constructor
  · intro h
    let f : RatQ → Prop := Quot.lift (fun z => rawQEq x z) (fun a b hab =>
      propext ⟨fun hxa => rawQEq_trans hxa hab, fun hxb => rawQEq_trans hxb (rawQEq_symm hab)⟩)
    have hf : f (Quot.mk rawQEq x) = f (Quot.mk rawQEq y) := congrArg f h
    exact hf.mp (rawQEq_refl x)
  · exact Quot.sound

private theorem nat_mul_pos_sub_one (a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    a * b - 1 + 1 = a * b :=
  Nat.sub_add_cancel (Nat.mul_pos ha hb)

private theorem pow2_pos (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

private theorem rawQAdd_den (x y : RawQ) :
    ((rawQAdd x y).2 + 1 : Nat) = (x.2 + 1) * (y.2 + 1) :=
  nat_mul_pos_sub_one (x.2 + 1) (y.2 + 1) (Nat.succ_pos _) (Nat.succ_pos _)

private theorem rawQAdd_den_int (x y : RawQ) :
    (((rawQAdd x y).2 + 1 : Nat) : Int) =
      ((x.2 + 1 : Nat) : Int) * ((y.2 + 1 : Nat) : Int) := by
  rw [rawQAdd_den, Int.natCast_mul]

private theorem rawQAdd_compat {x1 x2 y1 y2 : RawQ}
    (hx : rawQEq x1 x2) (hy : rawQEq y1 y2) :
    rawQEq (rawQAdd x1 y1) (rawQAdd x2 y2) := by
  unfold rawQEq at hx hy ⊢
  rw [rawQAdd_den_int, rawQAdd_den_int]
  change (x1.1 * ((y1.2 + 1 : Nat) : Int) + y1.1 * ((x1.2 + 1 : Nat) : Int)) *
      (((x2.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int)) =
    (x2.1 * ((y2.2 + 1 : Nat) : Int) + y2.1 * ((x2.2 + 1 : Nat) : Int)) *
      (((x1.2 + 1 : Nat) : Int) * ((y1.2 + 1 : Nat) : Int))
  rw [Int.add_mul, Int.add_mul]
  have h1 : x1.1 * ((y1.2 + 1 : Nat) : Int) * (((x2.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int)) =
      x2.1 * ((y2.2 + 1 : Nat) : Int) * (((x1.2 + 1 : Nat) : Int) * ((y1.2 + 1 : Nat) : Int)) := by
    calc x1.1 * ((y1.2 + 1 : Nat) : Int) * (((x2.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int))
        = (x1.1 * ((x2.2 + 1 : Nat) : Int)) * (((y1.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int)) := by
          rw [Int.mul_assoc, ← Int.mul_assoc ((y1.2 + 1 : Nat) : Int),
            Int.mul_comm ((y1.2 + 1 : Nat) : Int) ((x2.2 + 1 : Nat) : Int),
            Int.mul_assoc ((x2.2 + 1 : Nat) : Int), ← Int.mul_assoc]
      _ = (x2.1 * ((x1.2 + 1 : Nat) : Int)) * (((y1.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int)) := by
          rw [hx]
      _ = x2.1 * ((y2.2 + 1 : Nat) : Int) * (((x1.2 + 1 : Nat) : Int) * ((y1.2 + 1 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm ((y1.2 + 1 : Nat) : Int) ((y2.2 + 1 : Nat) : Int),
            ← Int.mul_assoc ((x1.2 + 1 : Nat) : Int),
            Int.mul_comm ((x1.2 + 1 : Nat) : Int) ((y2.2 + 1 : Nat) : Int),
            Int.mul_assoc ((y2.2 + 1 : Nat) : Int), ← Int.mul_assoc]
  have h2 : y1.1 * ((x1.2 + 1 : Nat) : Int) * (((x2.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int)) =
      y2.1 * ((x2.2 + 1 : Nat) : Int) * (((x1.2 + 1 : Nat) : Int) * ((y1.2 + 1 : Nat) : Int)) := by
    calc y1.1 * ((x1.2 + 1 : Nat) : Int) * (((x2.2 + 1 : Nat) : Int) * ((y2.2 + 1 : Nat) : Int))
        = (y1.1 * ((y2.2 + 1 : Nat) : Int)) * (((x1.2 + 1 : Nat) : Int) * ((x2.2 + 1 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm ((x2.2 + 1 : Nat) : Int) ((y2.2 + 1 : Nat) : Int),
            ← Int.mul_assoc ((x1.2 + 1 : Nat) : Int),
            Int.mul_comm ((x1.2 + 1 : Nat) : Int) ((y2.2 + 1 : Nat) : Int),
            Int.mul_assoc ((y2.2 + 1 : Nat) : Int), ← Int.mul_assoc]
      _ = (y2.1 * ((y1.2 + 1 : Nat) : Int)) * (((x1.2 + 1 : Nat) : Int) * ((x2.2 + 1 : Nat) : Int)) := by
          rw [hy]
      _ = y2.1 * ((x2.2 + 1 : Nat) : Int) * (((x1.2 + 1 : Nat) : Int) * ((y1.2 + 1 : Nat) : Int)) := by
          rw [Int.mul_assoc, Int.mul_comm ((x1.2 + 1 : Nat) : Int) ((x2.2 + 1 : Nat) : Int),
            ← Int.mul_assoc ((y1.2 + 1 : Nat) : Int),
            Int.mul_comm ((y1.2 + 1 : Nat) : Int) ((x2.2 + 1 : Nat) : Int),
            Int.mul_assoc ((x2.2 + 1 : Nat) : Int),
            Int.mul_comm ((y1.2 + 1 : Nat) : Int) ((x1.2 + 1 : Nat) : Int), ← Int.mul_assoc]
  rw [h1, h2]

private theorem rawQNeg_compat {x y : RawQ} (h : rawQEq x y) :
    rawQEq (rawQNeg x) (rawQNeg y) := by
  unfold rawQEq at h ⊢
  unfold rawQNeg
  rw [Int.neg_mul, Int.neg_mul, h]

private theorem rawQScale2_compat (m : Int) {x y : RawQ} (h : rawQEq x y) :
    rawQEq (rawQScale2 m x) (rawQScale2 m y) := by
  unfold rawQEq at h ⊢
  cases m with
  | ofNat k =>
    change (x.1 * ((2 ^ k : Nat) : Int)) * ((y.2 + 1 : Nat) : Int) =
      (y.1 * ((2 ^ k : Nat) : Int)) * ((x.2 + 1 : Nat) : Int)
    rw [Int.mul_assoc, Int.mul_comm ((2 ^ k : Nat) : Int), ← Int.mul_assoc, h,
      Int.mul_assoc, Int.mul_comm ((x.2 + 1 : Nat) : Int), ← Int.mul_assoc]
  | negSucc k =>
    change x.1 * ((((y.2 + 1) * 2 ^ (k + 1) - 1 + 1 : Nat)) : Int) =
      y.1 * ((((x.2 + 1) * 2 ^ (k + 1) - 1 + 1 : Nat)) : Int)
    rw [nat_mul_pos_sub_one _ _ (Nat.succ_pos _) (pow2_pos _),
      nat_mul_pos_sub_one _ _ (Nat.succ_pos _) (pow2_pos _),
      Int.natCast_mul, Int.natCast_mul, ← Int.mul_assoc, h, Int.mul_assoc]

private def qAdd : RatQ → RatQ → RatQ :=
  Quot.lift
    (fun x => Quot.lift (fun y => Quot.mk rawQEq (rawQAdd x y))
      (fun _ _ hy => Quot.sound (rawQAdd_compat (rawQEq_refl x) hy)))
    (fun _ _ hx => funext (Quot.ind (fun y =>
      Quot.sound (rawQAdd_compat hx (rawQEq_refl y)))))

private def qNeg : RatQ → RatQ :=
  Quot.lift (fun x => Quot.mk rawQEq (rawQNeg x))
    (fun _ _ h => Quot.sound (rawQNeg_compat h))

private def qScale2 (m : Int) : RatQ → RatQ :=
  Quot.lift (fun x => Quot.mk rawQEq (rawQScale2 m x))
    (fun _ _ h => Quot.sound (rawQScale2_compat m h))

private theorem qAdd_assoc (x y z : RatQ) : qAdd (qAdd x y) z = qAdd x (qAdd y z) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  induction z using Quot.ind with | _ c =>
  apply Quot.sound
  unfold rawQEq
  rw [rawQAdd_den_int, rawQAdd_den_int, rawQAdd_den_int, rawQAdd_den_int]
  change ((a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) * ((c.2 + 1 : Nat) : Int) +
      c.1 * (((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int))) *
      (((a.2 + 1 : Nat) : Int) * (((b.2 + 1 : Nat) : Int) * ((c.2 + 1 : Nat) : Int))) =
    (a.1 * (((b.2 + 1 : Nat) : Int) * ((c.2 + 1 : Nat) : Int)) +
      (b.1 * ((c.2 + 1 : Nat) : Int) + c.1 * ((b.2 + 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int)) *
      ((((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) * ((c.2 + 1 : Nat) : Int))
  have h1 : (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) * ((c.2 + 1 : Nat) : Int) +
      c.1 * (((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) =
    a.1 * (((b.2 + 1 : Nat) : Int) * ((c.2 + 1 : Nat) : Int)) +
      (b.1 * ((c.2 + 1 : Nat) : Int) + c.1 * ((b.2 + 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) := by
    rw [Int.add_mul, Int.add_mul, Int.add_assoc, Int.mul_assoc a.1,
      Int.mul_assoc b.1, Int.mul_comm ((a.2 + 1 : Nat) : Int) ((c.2 + 1 : Nat) : Int),
      ← Int.mul_assoc b.1, Int.mul_comm ((a.2 + 1 : Nat) : Int) ((b.2 + 1 : Nat) : Int),
      ← Int.mul_assoc c.1]
  rw [h1, Int.mul_assoc ((a.2 + 1 : Nat) : Int)]

private theorem qAdd_comm (x y : RatQ) : qAdd x y = qAdd y x := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply Quot.sound
  unfold rawQEq
  rw [rawQAdd_den_int, rawQAdd_den_int]
  change (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) *
      (((b.2 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int)) =
    (b.1 * ((a.2 + 1 : Nat) : Int) + a.1 * ((b.2 + 1 : Nat) : Int)) *
      (((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int))
  rw [Int.add_comm (a.1 * _), Int.mul_comm ((b.2 + 1 : Nat) : Int)]

private theorem qZero_add (x : RatQ) : qAdd (mkQ 0 0) x = x := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  unfold rawQEq
  rw [rawQAdd_den_int (x := (0, 0)) (y := a)]
  change (0 * ((a.2 + 1 : Nat) : Int) + a.1 * ((0 + 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) =
    a.1 * (((0 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int))
  simp

private theorem qAdd_zero (x : RatQ) : qAdd x (mkQ 0 0) = x := by
  rw [qAdd_comm, qZero_add]

private theorem qAdd_left_neg (x : RatQ) : qAdd (qNeg x) x = mkQ 0 0 := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  unfold rawQEq rawQAdd rawQNeg
  simp
  rw [Int.neg_mul, Int.add_left_neg]

private theorem qAdd_right_neg (x : RatQ) : qAdd x (qNeg x) = mkQ 0 0 := by
  rw [qAdd_comm, qAdd_left_neg]

private theorem qScale2_zero_int (x : RatQ) : qScale2 0 x = x := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  unfold rawQEq rawQScale2
  simp

private theorem qScale2_zero_rat (m : Int) : qScale2 m (mkQ 0 0) = mkQ 0 0 := by
  apply Quot.sound
  unfold rawQEq
  cases m with
  | ofNat k =>
    change (0 * ((2 ^ k : Nat) : Int)) * ((0 + 1 : Nat) : Int) = 0 * ((0 + 1 : Nat) : Int)
    simp
  | negSucc k =>
    change 0 * ((0 + 1 : Nat) : Int) = 0 * (((0 + 1) * 2 ^ (k + 1) - 1 + 1 : Nat) : Int)
    simp

private theorem qScale2_neg (m : Int) (x : RatQ) : qScale2 m (qNeg x) = qNeg (qScale2 m x) := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  unfold rawQEq rawQNeg
  cases m with
  | ofNat k =>
    change ((-a.1) * ((2 ^ k : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) =
      (-(a.1 * ((2 ^ k : Nat) : Int))) * ((a.2 + 1 : Nat) : Int)
    rw [Int.neg_mul]
  | negSucc k =>
    rfl

private theorem qScale2_add_rat (m : Int) (x y : RatQ) :
    qScale2 m (qAdd x y) = qAdd (qScale2 m x) (qScale2 m y) := by
  induction x using Quot.ind with | _ a =>
  induction y using Quot.ind with | _ b =>
  apply Quot.sound
  unfold rawQEq
  cases m with
  | ofNat k =>
    rw [rawQAdd_den_int (x := rawQScale2 (Int.ofNat k) a) (y := rawQScale2 (Int.ofNat k) b)]
    change ((a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) * ((2 ^ k : Nat) : Int)) *
        (((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int)) =
      (a.1 * ((2 ^ k : Nat) : Int) * ((b.2 + 1 : Nat) : Int) +
        b.1 * ((2 ^ k : Nat) : Int) * ((a.2 + 1 : Nat) : Int)) *
        (((rawQAdd a b).2 + 1 : Nat) : Int)
    rw [rawQAdd_den_int a b]
    rw [Int.add_mul, Int.mul_assoc a.1, Int.mul_comm ((b.2 + 1 : Nat) : Int) ((2 ^ k : Nat) : Int),
      ← Int.mul_assoc a.1, Int.mul_assoc b.1,
      Int.mul_comm ((a.2 + 1 : Nat) : Int) ((2 ^ k : Nat) : Int), ← Int.mul_assoc b.1]
  | negSucc k =>
    have hpk : 0 < 2 ^ (k + 1) := pow2_pos (k + 1)
    have hd1 : ((rawQScale2 (Int.negSucc k) (rawQAdd a b)).2 + 1 : Nat) =
        (a.2 + 1) * (b.2 + 1) * 2 ^ (k + 1) := by
      change ((rawQAdd a b).2 + 1) * 2 ^ (k + 1) - 1 + 1 = _
      rw [nat_mul_pos_sub_one _ _ (Nat.succ_pos _) hpk]
      exact congrArg (· * 2 ^ (k + 1)) (rawQAdd_den a b)
    have hda : ((rawQScale2 (Int.negSucc k) a).2 + 1 : Nat) = (a.2 + 1) * 2 ^ (k + 1) :=
      nat_mul_pos_sub_one _ _ (Nat.succ_pos _) hpk
    have hdb : ((rawQScale2 (Int.negSucc k) b).2 + 1 : Nat) = (b.2 + 1) * 2 ^ (k + 1) :=
      nat_mul_pos_sub_one _ _ (Nat.succ_pos _) hpk
    rw [rawQAdd_den_int (x := rawQScale2 (Int.negSucc k) a) (y := rawQScale2 (Int.negSucc k) b)]
    change (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) *
        ((((rawQScale2 (Int.negSucc k) a).2 + 1 : Nat) : Int) *
          (((rawQScale2 (Int.negSucc k) b).2 + 1 : Nat) : Int)) =
      (a.1 * (((rawQScale2 (Int.negSucc k) b).2 + 1 : Nat) : Int) +
        b.1 * (((rawQScale2 (Int.negSucc k) a).2 + 1 : Nat) : Int)) *
        (((rawQScale2 (Int.negSucc k) (rawQAdd a b)).2 + 1 : Nat) : Int)
    rw [hd1, hda, hdb]
    rw [Int.natCast_mul, Int.natCast_mul, Int.natCast_mul, Int.natCast_mul,
      Int.add_mul, Int.add_mul]
    have hL1 : a.1 * ((b.2 + 1 : Nat) : Int) *
        (((a.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int) *
          (((b.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int))) =
      a.1 * (((b.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int)) *
        (((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int)) := by
      let A : Int := ((a.2 + 1 : Nat) : Int)
      let B : Int := ((b.2 + 1 : Nat) : Int)
      let P : Int := ((2 ^ (k + 1) : Nat) : Int)
      change a.1 * B * (A * P * (B * P)) = a.1 * (B * P) * (A * B * P)
      rw [Int.mul_assoc a.1 B (A * P * (B * P)),
        Int.mul_assoc a.1 (B * P) (A * B * P), Int.mul_assoc B P (A * B * P)]
      congr 1
      calc B * (A * P * (B * P))
          = B * (P * (A * (B * P))) := by
            rw [Int.mul_comm A P, Int.mul_assoc P A (B * P)]
        _ = B * (P * (A * B * P)) := by rw [← Int.mul_assoc A B P]
    have hL2 : b.1 * ((a.2 + 1 : Nat) : Int) *
        (((a.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int) *
          (((b.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int))) =
      b.1 * (((a.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int)) *
        (((a.2 + 1 : Nat) : Int) * ((b.2 + 1 : Nat) : Int) * ((2 ^ (k + 1) : Nat) : Int)) := by
      let A : Int := ((a.2 + 1 : Nat) : Int)
      let B : Int := ((b.2 + 1 : Nat) : Int)
      let P : Int := ((2 ^ (k + 1) : Nat) : Int)
      change b.1 * A * (A * P * (B * P)) = b.1 * (A * P) * (A * B * P)
      rw [Int.mul_assoc b.1 A (A * P * (B * P)),
        Int.mul_assoc b.1 (A * P) (A * B * P), Int.mul_assoc A P (A * B * P)]
      congr 1
      calc A * (A * P * (B * P))
          = A * (P * (A * (B * P))) := by
            rw [Int.mul_comm A P, Int.mul_assoc P A (B * P)]
        _ = A * (P * (A * B * P)) := by rw [← Int.mul_assoc A B P]
    rw [hL1, hL2]

private theorem qScale2_step_pos (x : RatQ) :
    qScale2 (Int.ofNat 1) (qScale2 (-(Int.ofNat 1)) x) = x ∧
    qScale2 (-(Int.ofNat 1)) (qScale2 (Int.ofNat 1) x) = x := by
  induction x using Quot.ind with | _ a =>
  constructor
  · apply Quot.sound
    unfold rawQEq
    have hd : ((rawQScale2 (-1) a).2 + 1 : Nat) = (a.2 + 1) * 2 :=
      nat_mul_pos_sub_one (a.2 + 1) 2 (Nat.succ_pos _) (by decide)
    change (a.1 * ((2 ^ 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) =
      a.1 * ((((a.2 + 1) * 2 ^ 1 - 1 + 1 : Nat)) : Int)
    rw [Nat.pow_one, nat_mul_pos_sub_one (a.2 + 1) 2 (Nat.succ_pos _) (by decide),
      Int.natCast_mul, Int.mul_assoc, Int.mul_comm ((2 : Nat) : Int)]
  · apply Quot.sound
    unfold rawQEq
    change (a.1 * ((2 ^ 1 : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) =
      a.1 * ((((a.2 + 1) * 2 ^ 1 - 1 + 1 : Nat)) : Int)
    rw [Nat.pow_one, nat_mul_pos_sub_one (a.2 + 1) 2 (Nat.succ_pos _) (by decide),
      Int.natCast_mul, Int.mul_assoc, Int.mul_comm ((2 : Nat) : Int)]

private theorem qScale2_ofNat_add (j k : Nat) (x : RatQ) :
    qScale2 (Int.ofNat (j + k)) x = qScale2 (Int.ofNat j) (qScale2 (Int.ofNat k) x) := by
  induction x using Quot.ind with | _ a =>
  apply Quot.sound
  unfold rawQEq rawQScale2
  change (a.1 * ((2 ^ (j + k) : Nat) : Int)) * ((a.2 + 1 : Nat) : Int) =
    ((a.1 * ((2 ^ k : Nat) : Int)) * ((2 ^ j : Nat) : Int)) * ((a.2 + 1 : Nat) : Int)
  rw [Nat.pow_add, Int.natCast_mul, Int.mul_comm ((2 ^ j : Nat) : Int) ((2 ^ k : Nat) : Int),
    ← Int.mul_assoc]

private theorem qScale2_neg_nat_add (j k : Nat) (x : RatQ) :
    qScale2 (-(Int.ofNat (j + k))) x =
      qScale2 (-(Int.ofNat j)) (qScale2 (-(Int.ofNat k)) x) := by
  cases j with
  | zero =>
    simp [qScale2_zero_int]
  | succ j' =>
    cases k with
    | zero =>
      simp [qScale2_zero_int]
    | succ k' =>
      induction x using Quot.ind with | _ a =>
      apply Quot.sound
      unfold rawQEq
      have h1 : -(Int.ofNat (j' + 1 + (k' + 1))) = Int.negSucc (j' + k' + 1) := by
        have hadd : j' + 1 + (k' + 1) = (j' + k' + 1) + 1 := by omega
        rw [hadd]; rfl
      have h2 : -(Int.ofNat (j' + 1)) = Int.negSucc j' := rfl
      have h3 : -(Int.ofNat (k' + 1)) = Int.negSucc k' := rfl
      rw [h1, h2, h3]
      change a.1 * (((((a.2 + 1) * 2 ^ (k' + 1) - 1 + 1) * 2 ^ (j' + 1) - 1 + 1 : Nat)) : Int) =
        a.1 * ((((a.2 + 1) * 2 ^ (j' + k' + 1 + 1) - 1 + 1 : Nat)) : Int)
      have ha1 : (a.2 + 1) * 2 ^ (k' + 1) - 1 + 1 = (a.2 + 1) * 2 ^ (k' + 1) :=
        nat_mul_pos_sub_one _ _ (Nat.succ_pos _) (pow2_pos _)
      have ha2 : ((a.2 + 1) * 2 ^ (k' + 1) - 1 + 1) * 2 ^ (j' + 1) - 1 + 1 =
          (a.2 + 1) * 2 ^ (k' + 1) * 2 ^ (j' + 1) := by
        rw [ha1]
        exact nat_mul_pos_sub_one _ _ (Nat.mul_pos (Nat.succ_pos _) (pow2_pos _)) (pow2_pos _)
      have ha3 : (a.2 + 1) * 2 ^ (j' + k' + 1 + 1) - 1 + 1 =
          (a.2 + 1) * 2 ^ (j' + k' + 1 + 1) :=
        nat_mul_pos_sub_one _ _ (Nat.succ_pos _) (pow2_pos _)
      rw [ha2, ha3]
      have hexp : (a.2 + 1) * 2 ^ (k' + 1) * 2 ^ (j' + 1) =
          (a.2 + 1) * 2 ^ (j' + k' + 1 + 1) := by
        rw [Nat.mul_assoc, ← Nat.pow_add]
        have hadd : k' + 1 + (j' + 1) = j' + k' + 1 + 1 := by omega
        rw [hadd]
      rw [hexp]

private theorem qScale2_cancel_ofNat_neg (k : Nat) (x : RatQ) :
    qScale2 (Int.ofNat k) (qScale2 (-(Int.ofNat k)) x) = x ∧
    qScale2 (-(Int.ofNat k)) (qScale2 (Int.ofNat k) x) = x := by
  induction k generalizing x with
  | zero =>
    simp [qScale2_zero_int]
  | succ k ih =>
    have h1 : k + 1 = 1 + k := by omega
    constructor
    · rw [qScale2_ofNat_add k 1]
      conv => lhs; arg 2; arg 2; rw [h1]
      rw [qScale2_neg_nat_add 1 k, (qScale2_step_pos _).1, (ih x).1]
    · rw [qScale2_neg_nat_add k 1]
      conv => lhs; arg 2; arg 2; rw [h1]
      rw [qScale2_ofNat_add 1 k, (qScale2_step_pos _).2, (ih x).2]

private theorem qScale2_add_int (m n : Int) (x : RatQ) :
    qScale2 (m + n) x = qScale2 m (qScale2 n x) := by
  cases m with
  | ofNat j =>
    cases n with
    | ofNat k =>
      have h : Int.ofNat j + Int.ofNat k = Int.ofNat (j + k) := rfl
      rw [h, qScale2_ofNat_add]
    | negSucc k =>
      have hn : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
      rw [hn]
      cases Decidable.em (k + 1 ≤ j) with
      | inl hle =>
        let r := j - (k + 1)
        have hj : j = r + (k + 1) := (Nat.sub_add_cancel hle).symm
        have hsum : (j : Int) + -((k + 1 : Nat) : Int) = (r : Int) := by omega
        change qScale2 ((j : Int) + -((k + 1 : Nat) : Int)) x = _
        rw [hsum, hj, qScale2_ofNat_add, (qScale2_cancel_ofNat_neg (k + 1) x).1]; rfl
      | inr hnle =>
        let r := (k + 1) - j
        have hk : k + 1 = j + r := by omega
        have hsum : (j : Int) + -((k + 1 : Nat) : Int) = -(r : Int) := by omega
        change qScale2 ((j : Int) + -((k + 1 : Nat) : Int)) x = _
        rw [hsum, hk, qScale2_neg_nat_add, (qScale2_cancel_ofNat_neg j _).1]; rfl
  | negSucc j =>
    have hm : Int.negSucc j = -(Int.ofNat (j + 1)) := rfl
    rw [hm]
    cases n with
    | ofNat k =>
      cases Decidable.em (j + 1 ≤ k) with
      | inl hle =>
        let r := k - (j + 1)
        have hk : k = (j + 1) + r := by omega
        have hsum : -((j + 1 : Nat) : Int) + (k : Int) = (r : Int) := by omega
        change qScale2 (-((j + 1 : Nat) : Int) + (k : Int)) x = _
        rw [hsum, hk, qScale2_ofNat_add, (qScale2_cancel_ofNat_neg (j + 1) _).2]; rfl
      | inr hnle =>
        let r := (j + 1) - k
        have hj : j + 1 = r + k := by omega
        have hsum : -((j + 1 : Nat) : Int) + (k : Int) = -(r : Int) := by omega
        change qScale2 (-((j + 1 : Nat) : Int) + (k : Int)) x = _
        rw [hsum, hj, qScale2_neg_nat_add, (qScale2_cancel_ofNat_neg k x).2]; rfl
    | negSucc k =>
      have hn : Int.negSucc k = -(Int.ofNat (k + 1)) := rfl
      rw [hn]
      have hsum : -((j + 1 : Nat) : Int) + -((k + 1 : Nat) : Int) = -(((j + 1) + (k + 1) : Nat) : Int) := by omega
      change qScale2 (-((j + 1 : Nat) : Int) + -((k + 1 : Nat) : Int)) x = _
      rw [hsum]; exact qScale2_neg_nat_add (j + 1) (k + 1) x

/-! #### Topology on `Q ⋊_2 Z` -/

private theorem rawQAbsLt_compat {x y : RawQ} (h : rawQEq x y) (n : Nat) :
    rawQAbsLt x n ↔ rawQAbsLt y n := by
  unfold rawQEq at h
  unfold rawQAbsLt
  have habs : Int.natAbs x.1 * (y.2 + 1) = Int.natAbs y.1 * (x.2 + 1) := by
    have h1 := congrArg Int.natAbs h
    rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at h1
    exact h1
  constructor
  · intro hx
    have hmul : Int.natAbs x.1 * (n + 1) * (y.2 + 1) < (x.2 + 1) * (y.2 + 1) :=
      Nat.mul_lt_mul_of_pos_right hx (Nat.succ_pos _)
    have hrew : Int.natAbs x.1 * (n + 1) * (y.2 + 1) =
        Int.natAbs y.1 * (n + 1) * (x.2 + 1) := by
      calc Int.natAbs x.1 * (n + 1) * (y.2 + 1)
          = Int.natAbs x.1 * (y.2 + 1) * (n + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (n + 1), ← Nat.mul_assoc]
        _ = Int.natAbs y.1 * (x.2 + 1) * (n + 1) := by rw [habs]
        _ = Int.natAbs y.1 * (n + 1) * (x.2 + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (x.2 + 1), ← Nat.mul_assoc]
    rw [hrew, Nat.mul_comm (x.2 + 1) (y.2 + 1)] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul
  · intro hy
    have hmul : Int.natAbs y.1 * (n + 1) * (x.2 + 1) < (y.2 + 1) * (x.2 + 1) :=
      Nat.mul_lt_mul_of_pos_right hy (Nat.succ_pos _)
    have hrew : Int.natAbs y.1 * (n + 1) * (x.2 + 1) =
        Int.natAbs x.1 * (n + 1) * (y.2 + 1) := by
      calc Int.natAbs y.1 * (n + 1) * (x.2 + 1)
          = Int.natAbs y.1 * (x.2 + 1) * (n + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (n + 1), ← Nat.mul_assoc]
        _ = Int.natAbs x.1 * (y.2 + 1) * (n + 1) := by rw [← habs]
        _ = Int.natAbs x.1 * (n + 1) * (y.2 + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (y.2 + 1), ← Nat.mul_assoc]
    rw [hrew, Nat.mul_comm (y.2 + 1) (x.2 + 1)] at hmul
    exact Nat.lt_of_mul_lt_mul_right hmul

private def qAbsLt (q : RatQ) (n : Nat) : Prop :=
  Quot.lift (fun x => rawQAbsLt x n)
    (fun _ _ h => propext (rawQAbsLt_compat h n)) q

private theorem qAbsLt_mono {q : RatQ} {m n : Nat} (hmn : m ≤ n) (h : qAbsLt q n) :
    qAbsLt q m := by
  induction q using Quot.ind with
  | _ x =>
    unfold qAbsLt rawQAbsLt at h ⊢
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.succ_le_succ hmn)) h

private theorem qAbsLt_zero (n : Nat) : qAbsLt (mkQ 0 0) n := by
  change Int.natAbs 0 * (n + 1) < 0 + 1
  simp

private theorem qAbsLt_neg (q : RatQ) (n : Nat) : qAbsLt (qNeg q) n ↔ qAbsLt q n := by
  induction q using Quot.ind with
  | _ x =>
    change Int.natAbs (-x.1) * (n + 1) < x.2 + 1 ↔ Int.natAbs x.1 * (n + 1) < x.2 + 1
    rw [Int.natAbs_neg]

private theorem qAbsLt_add_half {u v : RatQ} {n : Nat}
    (hu : qAbsLt u (2 * (n + 1) - 1)) (hv : qAbsLt v (2 * (n + 1) - 1)) :
    qAbsLt (qAdd u v) n := by
  induction u using Quot.ind with
  | _ a =>
  induction v using Quot.ind with
  | _ b =>
  have ha : Int.natAbs a.1 * (2 * (n + 1) - 1 + 1) < a.2 + 1 := hu
  have hb : Int.natAbs b.1 * (2 * (n + 1) - 1 + 1) < b.2 + 1 := hv
  have h2n : 2 * (n + 1) - 1 + 1 = 2 * (n + 1) := by omega
  rw [h2n] at ha hb
  change Int.natAbs (rawQAdd a b).1 * (n + 1) < (rawQAdd a b).2 + 1
  rw [rawQAdd_den]
  change Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) * (n + 1) <
    (a.2 + 1) * (b.2 + 1)
  have htri : Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) ≤
      Int.natAbs a.1 * (b.2 + 1) + Int.natAbs b.1 * (a.2 + 1) := by
    calc Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int))
        ≤ Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int)) +
          Int.natAbs (b.1 * ((a.2 + 1 : Nat) : Int)) := Int.natAbs_add_le _ _
      _ = Int.natAbs a.1 * (b.2 + 1) + Int.natAbs b.1 * (a.2 + 1) := by
          rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
  have hmul : (Int.natAbs a.1 * (b.2 + 1) + Int.natAbs b.1 * (a.2 + 1)) * (2 * (n + 1)) <
      2 * ((a.2 + 1) * (b.2 + 1)) := by
    rw [Nat.add_mul]
    have hA : Int.natAbs a.1 * (b.2 + 1) * (2 * (n + 1)) < (a.2 + 1) * (b.2 + 1) := by
      have h := Nat.mul_lt_mul_of_pos_right ha (Nat.succ_pos b.2)
      calc Int.natAbs a.1 * (b.2 + 1) * (2 * (n + 1))
          = Int.natAbs a.1 * (2 * (n + 1)) * (b.2 + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (b.2 + 1), ← Nat.mul_assoc]
        _ < (a.2 + 1) * (b.2 + 1) := h
    have hB : Int.natAbs b.1 * (a.2 + 1) * (2 * (n + 1)) < (a.2 + 1) * (b.2 + 1) := by
      have h := Nat.mul_lt_mul_of_pos_right hb (Nat.succ_pos a.2)
      calc Int.natAbs b.1 * (a.2 + 1) * (2 * (n + 1))
          = Int.natAbs b.1 * (2 * (n + 1)) * (a.2 + 1) := by
            rw [Nat.mul_assoc, Nat.mul_comm (a.2 + 1), ← Nat.mul_assoc]
        _ < (b.2 + 1) * (a.2 + 1) := h
        _ = (a.2 + 1) * (b.2 + 1) := Nat.mul_comm _ _
    omega
  have hle2 : Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) *
        (2 * (n + 1)) < 2 * ((a.2 + 1) * (b.2 + 1)) :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ htri) hmul
  have hle3 : 2 * (Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) *
        (n + 1)) < 2 * ((a.2 + 1) * (b.2 + 1)) := by
    have : 2 * (Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) * (n + 1)) =
        Int.natAbs (a.1 * ((b.2 + 1 : Nat) : Int) + b.1 * ((a.2 + 1 : Nat) : Int)) * (2 * (n + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 2, Nat.mul_assoc]
    rw [this]; exact hle2
  omega

private theorem qAbsLt_scale2 (m : Int) (n : Nat) :
    ∃ k : Nat, ∀ q : RatQ, qAbsLt q k → qAbsLt (qScale2 m q) n := by
  cases m with
  | ofNat j =>
    refine ⟨(n + 1) * 2 ^ j - 1, fun q hq => ?_⟩
    induction q using Quot.ind with
    | _ a =>
    have ha : Int.natAbs a.1 * ((n + 1) * 2 ^ j - 1 + 1) < a.2 + 1 := hq
    have hsub : (n + 1) * 2 ^ j - 1 + 1 = (n + 1) * 2 ^ j :=
      nat_mul_pos_sub_one (n + 1) (2 ^ j) (Nat.succ_pos _) (pow2_pos j)
    rw [hsub] at ha
    change Int.natAbs (a.1 * ((2 ^ j : Nat) : Int)) * (n + 1) < a.2 + 1
    rw [Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_assoc, Nat.mul_comm (2 ^ j) (n + 1)]
    exact ha
  | negSucc j =>
    refine ⟨n, fun q hq => ?_⟩
    induction q using Quot.ind with
    | _ a =>
    have ha := hq
    unfold qAbsLt rawQAbsLt at ha ⊢
    change Int.natAbs a.1 * (n + 1) < (a.2 + 1) * 2 ^ (j + 1) - 1 + 1
    rw [nat_mul_pos_sub_one _ _ (Nat.succ_pos _) (pow2_pos _)]
    have hle : a.2 + 1 ≤ (a.2 + 1) * 2 ^ (j + 1) :=
      Nat.le_mul_of_pos_right _ (pow2_pos _)
    exact Nat.lt_of_lt_of_le ha hle

private def affIsOpen (U : (RatQ × Int) → Prop) : Prop :=
  ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
    ∃ n : Nat, ∀ y : RawQ,
      rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m)

private theorem affIsOpen_iff_q (U : (RatQ × Int) → Prop) :
    affIsOpen U ↔
      ∀ q : RatQ, ∀ m : Int, U (q, m) →
        ∃ n : Nat, ∀ r : RatQ, qAbsLt (qAdd r (qNeg q)) n → U (r, m) := by
  constructor
  · intro hU q m hqm
    induction q using Quot.ind with
    | _ x =>
    obtain ⟨n, hn⟩ := hU x m hqm
    refine ⟨n, fun r hr => ?_⟩
    induction r using Quot.ind with
    | _ y =>
    exact hn y hr
  · intro hU x m hxm
    obtain ⟨n, hn⟩ := hU (Quot.mk rawQEq x) m hxm
    exact ⟨n, fun y hy => hn (Quot.mk rawQEq y) hy⟩

private theorem affIsOpen_ball (q0 : RatQ) (m0 : Int) (n : Nat) :
    affIsOpen (fun p => p.2 = m0 ∧ qAbsLt (qAdd p.1 (qNeg q0)) n) := by
  rw [affIsOpen_iff_q]
  intro q m ⟨hm, hq⟩
  subst hm

  have hball : ∃ k : Nat, ∀ r : RatQ, qAbsLt (qAdd r (qNeg q)) k →
      qAbsLt (qAdd r (qNeg q0)) n := by
    have hdiff : ∀ d : RawQ, rawQAbsLt d n →
        ∃ k : Nat, ∀ e : RawQ, rawQAbsLt e k → rawQAbsLt (rawQAdd e d) n := by
      intro d hd
      unfold rawQAbsLt at hd
      refine ⟨(d.2 + 1) * (n + 1) - 1, fun e he => ?_⟩
      unfold rawQAbsLt at he ⊢
      have hsub : (d.2 + 1) * (n + 1) - 1 + 1 = (d.2 + 1) * (n + 1) :=
        nat_mul_pos_sub_one (d.2 + 1) (n + 1) (Nat.succ_pos _) (Nat.succ_pos _)
      rw [hsub] at he
      rw [rawQAdd_den]
      change Int.natAbs (e.1 * ((d.2 + 1 : Nat) : Int) + d.1 * ((e.2 + 1 : Nat) : Int)) * (n + 1) <
        (e.2 + 1) * (d.2 + 1)
      have htri : Int.natAbs (e.1 * ((d.2 + 1 : Nat) : Int) + d.1 * ((e.2 + 1 : Nat) : Int)) ≤
          Int.natAbs e.1 * (d.2 + 1) + Int.natAbs d.1 * (e.2 + 1) := by
        calc Int.natAbs (e.1 * ((d.2 + 1 : Nat) : Int) + d.1 * ((e.2 + 1 : Nat) : Int))
            ≤ Int.natAbs (e.1 * ((d.2 + 1 : Nat) : Int)) +
              Int.natAbs (d.1 * ((e.2 + 1 : Nat) : Int)) := Int.natAbs_add_le _ _
          _ = Int.natAbs e.1 * (d.2 + 1) + Int.natAbs d.1 * (e.2 + 1) := by
              rw [Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast]
      have hstep : (Int.natAbs e.1 * (d.2 + 1) + Int.natAbs d.1 * (e.2 + 1)) * (n + 1) <
          (e.2 + 1) * (d.2 + 1) := by
        rw [Nat.add_mul, Nat.mul_assoc (Int.natAbs e.1)]
        have h2 : Int.natAbs d.1 * (e.2 + 1) * (n + 1) =
            Int.natAbs d.1 * (n + 1) * (e.2 + 1) := by
          rw [Nat.mul_assoc, Nat.mul_comm (e.2 + 1), ← Nat.mul_assoc]
        rw [h2]
        have hlt1 : Int.natAbs e.1 * ((d.2 + 1) * (n + 1)) + Int.natAbs d.1 * (n + 1) * (e.2 + 1) <
            (e.2 + 1) + Int.natAbs d.1 * (n + 1) * (e.2 + 1) :=
          Nat.add_lt_add_right he _
        have hle2 : (e.2 + 1) + Int.natAbs d.1 * (n + 1) * (e.2 + 1) ≤ (e.2 + 1) * (d.2 + 1) := by
          have h1 : (e.2 + 1) + Int.natAbs d.1 * (n + 1) * (e.2 + 1) =
              (Int.natAbs d.1 * (n + 1) + 1) * (e.2 + 1) := by
            rw [Nat.add_mul, Nat.one_mul, Nat.add_comm]
          rw [h1, Nat.mul_comm (e.2 + 1) (d.2 + 1)]
          exact Nat.mul_le_mul_right _ hd
        exact Nat.lt_of_lt_of_le hlt1 hle2
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_right _ htri) hstep
    obtain ⟨d, hd_eq⟩ := Quot.exists_rep (qAdd q (qNeg q0))
    have hd_lt : rawQAbsLt d n := by
      rw [← hd_eq] at hq
      exact hq
    obtain ⟨k, hk⟩ := hdiff d hd_lt
    refine ⟨k, fun r hr => ?_⟩
    have hsplit : qAdd r (qNeg q0) = qAdd (qAdd r (qNeg q)) (qAdd q (qNeg q0)) := by
      rw [qAdd_assoc, ← qAdd_assoc (qNeg q) q, qAdd_left_neg, qZero_add]
    rw [hsplit, ← hd_eq]
    obtain ⟨e, he_eq⟩ := Quot.exists_rep (qAdd r (qNeg q))
    rw [← he_eq] at hr ⊢
    exact hk e hr
  obtain ⟨k, hk⟩ := hball
  exact ⟨k, fun r hr => ⟨rfl, hk r hr⟩⟩

private def dyadicAffTopGroup : TopGroupData (RatQ × Int) where
  one := (mkQ 0 0, 0)
  mul := fun p q => (qAdd p.1 (qScale2 p.2 q.1), p.2 + q.2)
  inv := fun p => (qNeg (qScale2 (-p.2) p.1), -p.2)
  mul_assoc := fun p q r => by
    apply Prod.ext
    · change qAdd (qAdd p.1 (qScale2 p.2 q.1)) (qScale2 (p.2 + q.2) r.1) =
        qAdd p.1 (qScale2 p.2 (qAdd q.1 (qScale2 q.2 r.1)))
      rw [qScale2_add_rat, qScale2_add_int, qAdd_assoc]
    · exact Int.add_assoc p.2 q.2 r.2
  one_mul := fun p => by
    apply Prod.ext
    · change qAdd (mkQ 0 0) (qScale2 0 p.1) = p.1
      rw [qScale2_zero_int, qZero_add]
    · exact Int.zero_add p.2
  mul_one := fun p => by
    apply Prod.ext
    · change qAdd p.1 (qScale2 p.2 (mkQ 0 0)) = p.1
      rw [qScale2_zero_rat, qAdd_zero]
    · exact Int.add_zero p.2
  mul_left_inv := fun p => by
    apply Prod.ext
    · change qAdd (qNeg (qScale2 (-p.2) p.1)) (qScale2 (-p.2) p.1) = mkQ 0 0
      exact qAdd_left_neg _
    · exact Int.add_left_neg p.2
  IsOpen := affIsOpen
  isOpen_univ := fun _ _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := fun U V hU hV x m ⟨hUx, hVx⟩ => by
    obtain ⟨n1, hn1⟩ := hU x m hUx
    obtain ⟨n2, hn2⟩ := hV x m hVx
    refine ⟨n1 + n2, fun y hy => ?_⟩
    have hy1 : rawQAbsLt (rawQAdd y (rawQNeg x)) n1 :=
      qAbsLt_mono (Nat.le_add_right n1 n2) (q := Quot.mk rawQEq (rawQAdd y (rawQNeg x))) hy
    have hy2 : rawQAbsLt (rawQAdd y (rawQNeg x)) n2 :=
      qAbsLt_mono (Nat.le_add_left n2 n1) (q := Quot.mk rawQEq (rawQAdd y (rawQNeg x))) hy
    exact ⟨hn1 y hy1, hn2 y hy2⟩
  isOpen_sUnion := fun S hS x m ⟨U, hUS, hUx⟩ => by
    obtain ⟨n, hn⟩ := hS U hUS x m hUx
    exact ⟨n, fun y hy => ⟨U, hUS, hn y hy⟩⟩
  continuous_mul := fun U hU p q hUpq => by
    rw [affIsOpen_iff_q] at hU
    obtain ⟨n, hn⟩ := hU _ _ hUpq
    let n2 := 2 * (n + 1) - 1
    obtain ⟨k, hk⟩ := qAbsLt_scale2 p.2 n2
    let Vx : (RatQ × Int) → Prop := fun p' => p'.2 = p.2 ∧ qAbsLt (qAdd p'.1 (qNeg p.1)) n2
    let Vy : (RatQ × Int) → Prop := fun q' => q'.2 = q.2 ∧ qAbsLt (qAdd q'.1 (qNeg q.1)) k
    refine ⟨Vx, Vy, affIsOpen_ball p.1 p.2 n2, affIsOpen_ball q.1 q.2 k, ?_, ?_, ?_⟩
    · refine ⟨rfl, ?_⟩
      rw [qAdd_right_neg]; exact qAbsLt_zero n2
    · refine ⟨rfl, ?_⟩
      rw [qAdd_right_neg]; exact qAbsLt_zero k
    · rintro ⟨x', m'⟩ ⟨y', l'⟩ ⟨hm', hx'⟩ ⟨hl', hy'⟩
      subst hm'; subst hl'
      apply hn
      have hdiff : qAdd (qAdd x' (qScale2 p.2 y')) (qNeg (qAdd p.1 (qScale2 p.2 q.1))) =
          qAdd (qAdd x' (qNeg p.1)) (qScale2 p.2 (qAdd y' (qNeg q.1))) := by
        have hneg_add : ∀ a b : RatQ, qNeg (qAdd a b) = qAdd (qNeg a) (qNeg b) := by
          intro a b
          have h : qAdd (qAdd a b) (qAdd (qNeg a) (qNeg b)) = mkQ 0 0 := by
            rw [qAdd_assoc, ← qAdd_assoc b (qNeg a) (qNeg b), qAdd_comm b (qNeg a),
              qAdd_assoc (qNeg a) b (qNeg b), qAdd_right_neg, qAdd_zero, qAdd_right_neg]
          have h1 := congrArg (qAdd (qNeg (qAdd a b))) h
          rw [← qAdd_assoc, qAdd_left_neg, qZero_add, qAdd_zero] at h1
          exact h1.symm
        rw [hneg_add, qScale2_add_rat, qScale2_neg]
        rw [qAdd_assoc x', ← qAdd_assoc (qScale2 p.2 y') (qNeg p.1),
          qAdd_comm (qScale2 p.2 y') (qNeg p.1), qAdd_assoc (qNeg p.1), ← qAdd_assoc x']
      rw [hdiff]
      exact qAbsLt_add_half hx' (hk _ hy')
  continuous_inv := fun U hU => by
    rw [affIsOpen_iff_q] at hU ⊢
    intro q m hUinv
    obtain ⟨n, hn⟩ := hU _ _ hUinv
    obtain ⟨k, hk⟩ := qAbsLt_scale2 (-m) n
    refine ⟨k, fun r hr => ?_⟩
    apply hn
    have hdiff : qAdd (qNeg (qScale2 (-m) r)) (qNeg (qNeg (qScale2 (-m) q))) =
        qNeg (qScale2 (-m) (qAdd r (qNeg q))) := by
      have hnn : ∀ a : RatQ, qNeg (qNeg a) = a :=
        Quot.ind (fun x => Quot.sound (by unfold rawQEq rawQNeg; simp))
      have hneg_add : ∀ a b : RatQ, qNeg (qAdd a b) = qAdd (qNeg a) (qNeg b) := by
        intro a b
        have h : qAdd (qAdd a b) (qAdd (qNeg a) (qNeg b)) = mkQ 0 0 := by
          rw [qAdd_assoc, ← qAdd_assoc b (qNeg a) (qNeg b), qAdd_comm b (qNeg a),
            qAdd_assoc (qNeg a) b (qNeg b), qAdd_right_neg, qAdd_zero, qAdd_right_neg]
        have h1 := congrArg (qAdd (qNeg (qAdd a b))) h
        rw [← qAdd_assoc, qAdd_left_neg, qZero_add, qAdd_zero] at h1
        exact h1.symm
      rw [qScale2_add_rat, qScale2_neg, hneg_add, hnn]
    rw [hdiff, qAbsLt_neg]
    exact hk _ hr

private theorem qIntMul_mem {K : (RatQ × Int) → Prop}
    (hK : IsSubgroup dyadicAffTopGroup.toGroupData K)
    {w : RatQ} (hw : K (w, 0)) (z : Int) :
    ∀ a : RawQ, Quot.mk rawQEq a = w → K (mkQ (z * a.1) a.2, 0) := by
  intro a ha
  have hadd_nat : ∀ k : Nat, K (mkQ ((k : Int) * a.1) a.2, 0) := by
    intro k
    induction k with
    | zero =>
      have h0 : mkQ ((0 : Nat) * a.1) a.2 = mkQ 0 0 := by
        apply Quot.sound; unfold rawQEq; simp
      rw [h0]; exact hK.1
    | succ k ih =>
      have hstep : dyadicAffTopGroup.mul (mkQ ((k : Int) * a.1) a.2, 0) (w, 0) =
          (mkQ (((k + 1 : Nat) : Int) * a.1) a.2, 0) := by
        apply Prod.ext
        · change qAdd (mkQ ((k : Int) * a.1) a.2) (qScale2 0 w) = _
          rw [qScale2_zero_int, ← ha]
          apply Quot.sound
          unfold rawQEq
          rw [rawQAdd_den_int (x := ((k : Int) * a.1, a.2)) (y := a)]
          change (((k : Int) * a.1) * ((a.2 + 1 : Nat) : Int) + a.1 * ((a.2 + 1 : Nat) : Int)) *
              ((a.2 + 1 : Nat) : Int) =
            (((k + 1 : Nat) : Int) * a.1) * (((a.2 + 1 : Nat) : Int) * ((a.2 + 1 : Nat) : Int))
          have h1 : ((k : Int) * a.1) * ((a.2 + 1 : Nat) : Int) + a.1 * ((a.2 + 1 : Nat) : Int) =
              (((k + 1 : Nat) : Int) * a.1) * ((a.2 + 1 : Nat) : Int) := by
            have hkk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
            rw [hkk, Int.add_mul (k : Int) 1 a.1, Int.one_mul, Int.add_mul]
          rw [h1, Int.mul_assoc]
        · rfl
      rw [← hstep]
      exact hK.2.1 _ _ ih hw
  cases z with
  | ofNat k => exact hadd_nat k
  | negSucc k =>
    have hpos := hadd_nat (k + 1)
    have hinv := hK.2.2 _ hpos
    have heq : dyadicAffTopGroup.inv (mkQ (((k + 1 : Nat) : Int) * a.1) a.2, 0) =
        (mkQ (Int.negSucc k * a.1) a.2, 0) := by
      apply Prod.ext
      · change qNeg (qScale2 (-0) (mkQ (((k + 1 : Nat) : Int) * a.1) a.2)) = _
        have h0 : (-0 : Int) = 0 := rfl
        rw [h0, qScale2_zero_int]
        apply Quot.sound
        unfold rawQEq rawQNeg
        have hns : Int.negSucc k = -((k + 1 : Nat) : Int) := rfl
        change (-(((k + 1 : Nat) : Int) * a.1)) * ((a.2 + 1 : Nat) : Int) =
          (Int.negSucc k * a.1) * ((a.2 + 1 : Nat) : Int)
        rw [hns, ← Int.neg_mul ((k + 1 : Nat) : Int) a.1]
      · rfl
    rw [← heq]
    exact hinv

private theorem nat_lt_pow2 (n : Nat) : n < 2 ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem dense_of_nonzero_sub {K : (RatQ × Int) → Prop}
    (hK : IsSubgroup dyadicAffTopGroup.toGroupData K)
    (hH : ∀ m : Int, K (mkQ 0 0, m))
    {x0 : RatQ} (hx0K : K (x0, 0)) (hx0ne : x0 ≠ mkQ 0 0) :
    IsDense dyadicAffTopGroup K := by
  obtain ⟨a0, ha0⟩ := Quot.exists_rep x0
  have ha0ne : a0.1 ≠ 0 := by
    intro h0
    apply hx0ne
    rw [← ha0]
    apply Quot.sound
    unfold rawQEq
    rw [h0]; simp
  have hpos_witness : ∃ (c : Nat) (d0 : Nat), 0 < c ∧ K (mkQ (c : Int) d0, 0) := by
    cases Int.lt_or_gt_of_ne ha0ne with
    | inl hlt =>
      refine ⟨Int.natAbs a0.1, a0.2, Int.natAbs_pos.mpr ha0ne, ?_⟩
      have hneg : dyadicAffTopGroup.inv (x0, 0) = (mkQ (Int.natAbs a0.1 : Int) a0.2, 0) := by
        apply Prod.ext
        · change qNeg (qScale2 (-0) x0) = _
          have h0 : (-0 : Int) = 0 := rfl
          rw [h0, qScale2_zero_int, ← ha0]
          apply Quot.sound
          unfold rawQEq rawQNeg
          have habs : -a0.1 = (Int.natAbs a0.1 : Int) := by omega
          rw [habs]
        · rfl
      rw [← hneg]
      exact hK.2.2 _ hx0K
    | inr hgt =>
      refine ⟨Int.natAbs a0.1, a0.2, Int.natAbs_pos.mpr ha0ne, ?_⟩
      have heq : x0 = mkQ (Int.natAbs a0.1 : Int) a0.2 := by
        rw [← ha0]
        apply Quot.sound
        unfold rawQEq
        change a0.1 * ((a0.2 + 1 : Nat) : Int) = (Int.natAbs a0.1 : Int) * ((a0.2 + 1 : Nat) : Int)
        have habs : a0.1 = (Int.natAbs a0.1 : Int) := by omega
        rw [← habs]
      rw [← heq]
      exact hx0K
  obtain ⟨c, d0, hcpos, hcw⟩ := hpos_witness
  intro ⟨q, m⟩ U hU hUqm
  change affIsOpen U at hU
  rw [affIsOpen_iff_q] at hU
  obtain ⟨n, hn⟩ := hU q m hUqm
  obtain ⟨a, ha⟩ := Quot.exists_rep q
  let k : Nat := c * (n + 1)
  have hpow_gt : c * (n + 1) < (d0 + 1) * 2 ^ k := by
    have h1 : k < 2 ^ k := nat_lt_pow2 k
    have h2 : 2 ^ k ≤ (d0 + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (Nat.succ_pos d0)
    exact Nat.lt_of_lt_of_le h1 h2
  let d1 : Nat := (d0 + 1) * 2 ^ k - 1
  have hd1_succ : d1 + 1 = (d0 + 1) * 2 ^ k :=
    nat_mul_pos_sub_one (d0 + 1) (2 ^ k) (Nat.succ_pos d0) (pow2_pos k)
  have hscale_mem : K (mkQ (c : Int) d1, 0) := by
    have hconj : dyadicAffTopGroup.mul
        (dyadicAffTopGroup.mul (mkQ 0 0, -(k : Int)) (mkQ (c : Int) d0, 0))
        (mkQ 0 0, (k : Int)) = (mkQ (c : Int) d1, 0) := by
      apply Prod.ext
      · change qAdd (qAdd (mkQ 0 0) (qScale2 (-(k : Int)) (mkQ (c : Int) d0)))
            (qScale2 (-(k : Int) + 0) (mkQ 0 0)) = mkQ (c : Int) d1
        rw [qZero_add, qScale2_zero_rat, qAdd_zero]
        have hgen : ∀ t : Nat, qScale2 (-(t : Int)) (mkQ (c : Int) d0) =
            mkQ (c : Int) ((d0 + 1) * 2 ^ t - 1) := by
          intro t
          cases t with
          | zero =>
            have h0 : (-(0 : Nat) : Int) = 0 := rfl
            rw [h0, qScale2_zero_int]
            simp
          | succ t' =>
            have hneg : -((t' + 1 : Nat) : Int) = Int.negSucc t' := rfl
            rw [hneg]
            rfl
        exact hgen k
      · change -(k : Int) + 0 + (k : Int) = 0
        omega
    rw [← hconj]
    exact hK.2.1 _ _ (hK.2.1 _ _ (hH _) hcw) (hH _)
  let M : Nat := c * (a.2 + 1)
  have hMpos : 0 < M := Nat.mul_pos hcpos (Nat.succ_pos a.2)
  let N : Int := a.1 * ((d1 + 1 : Nat) : Int)
  let z : Int := N / (M : Int)
  let rem : Int := N % (M : Int)
  have hdiv : (M : Int) * z + rem = N := Int.mul_ediv_add_emod N (M : Int)
  have hrem_nn : 0 ≤ rem := Int.emod_nonneg N (by omega)
  have hrem_lt : rem < (M : Int) := Int.emod_lt_of_pos N (by omega)
  have hz_mem : K (mkQ (z * (c : Int)) d1, 0) :=
    qIntMul_mem hK hscale_mem z ((c : Int), d1) rfl
  have hzm_mem : K (mkQ (z * (c : Int)) d1, m) := by
    have hmul : dyadicAffTopGroup.mul (mkQ (z * (c : Int)) d1, 0) (mkQ 0 0, m) =
        (mkQ (z * (c : Int)) d1, m) := by
      apply Prod.ext
      · change qAdd (mkQ (z * (c : Int)) d1) (qScale2 0 (mkQ 0 0)) = _
        rw [qScale2_zero_rat, qAdd_zero]
      · exact Int.zero_add m
    rw [← hmul]
    exact hK.2.1 _ _ hz_mem (hH m)
  refine ⟨(mkQ (z * (c : Int)) d1, m), ?_, hzm_mem⟩
  apply hn
  rw [← ha]
  change rawQAbsLt (rawQAdd (z * (c : Int), d1) (rawQNeg a)) n
  unfold rawQAbsLt
  rw [rawQAdd_den (x := (z * (c : Int), d1)) (y := rawQNeg a)]
  change Int.natAbs ((z * (c : Int)) * ((a.2 + 1 : Nat) : Int) +
      (-a.1) * ((d1 + 1 : Nat) : Int)) * (n + 1) < (d1 + 1) * (a.2 + 1)
  have hnum : (z * (c : Int)) * ((a.2 + 1 : Nat) : Int) + (-a.1) * ((d1 + 1 : Nat) : Int) = -rem := by
    have h1 : (z * (c : Int)) * ((a.2 + 1 : Nat) : Int) = (M : Int) * z := by
      change (z * (c : Int)) * ((a.2 + 1 : Nat) : Int) = ((c * (a.2 + 1) : Nat) : Int) * z
      rw [Int.natCast_mul, Int.mul_assoc, Int.mul_comm z]
    rw [h1, Int.neg_mul]
    change (M : Int) * z + -N = -rem
    omega
  rw [hnum, Int.natAbs_neg]
  have hrem_nat : Int.natAbs rem < M := by omega
  calc Int.natAbs rem * (n + 1)
      < M * (n + 1) := Nat.mul_lt_mul_of_pos_right hrem_nat (Nat.succ_pos n)
    _ = c * (n + 1) * (a.2 + 1) := by
        change c * (a.2 + 1) * (n + 1) = c * (n + 1) * (a.2 + 1)
        rw [Nat.mul_assoc, Nat.mul_comm (a.2 + 1) (n + 1), ← Nat.mul_assoc]
    _ < (d1 + 1) * (a.2 + 1) := by
        rw [hd1_succ]
        exact Nat.mul_lt_mul_of_pos_right hpow_gt (Nat.succ_pos a.2)

private theorem pow2_mod3_ne_zero (k : Nat) : 2 ^ k % 3 ≠ 0 := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [Nat.pow_succ]
    omega

theorem part6_dyadic_separation :
    ∃ (G : TopGroupData (RatQ × Int)),
      G.one = (mkQ 0 0, 0) ∧
      (∀ x y : RawQ, ∀ m n : Int,
        G.mul (Quot.mk rawQEq x, m) (Quot.mk rawQEq y, n) =
          (Quot.mk rawQEq (rawQAdd x (rawQScale2 m y)), m + n)) ∧
      (∀ x : RawQ, ∀ m : Int,
        G.inv (Quot.mk rawQEq x, m) =
          (Quot.mk rawQEq (rawQNeg (rawQScale2 (-m) x)), -m)) ∧
      (∀ U : (RatQ × Int) → Prop,
        G.IsOpen U ↔
          ∀ x : RawQ, ∀ m : Int, U (Quot.mk rawQEq x, m) →
            ∃ n : Nat, ∀ y : RawQ,
              rawQAbsLt (rawQAdd y (rawQNeg x)) n → U (Quot.mk rawQEq y, m)) ∧
      IsMaximalClosedSubgroup G (fun p => p.1 = mkQ 0 0) ∧
      ¬ IsMaximalSubgroup G.toGroupData (fun p => p.1 = mkQ 0 0) ∧
      IsSubgroup G.toGroupData (fun p => IsDyadic p.1) ∧
      IsDense G (fun p => IsDyadic p.1) ∧
      (∀ p : RatQ × Int, p.1 = mkQ 0 0 → IsDyadic p.1) ∧
      (∃ p : RatQ × Int, IsDyadic p.1 ∧ p.1 ≠ mkQ 0 0) ∧
      (∃ p : RatQ × Int, ¬ IsDyadic p.1) := by
  let G := dyadicAffTopGroup
  let H : (RatQ × Int) → Prop := fun p => p.1 = mkQ 0 0
  let D : (RatQ × Int) → Prop := fun p => IsDyadic p.1
  have hHsub : IsSubgroup G.toGroupData H := by
    refine ⟨rfl, ?_, ?_⟩
    · intro p q hp hq
      change qAdd p.1 (qScale2 p.2 q.1) = mkQ 0 0
      rw [hp, hq, qScale2_zero_rat, qZero_add]
    · intro p hp
      change qNeg (qScale2 (-p.2) p.1) = mkQ 0 0
      rw [hp, qScale2_zero_rat]
      apply Quot.sound; unfold rawQEq rawQNeg; simp
  have hHcl : IsClosed G H := by
    intro ⟨q, m⟩ hcl
    obtain ⟨a, ha⟩ := Quot.exists_rep q
    change q = mkQ 0 0
    rw [← ha]
    apply Quot.sound
    unfold rawQEq
    simp
    cases Decidable.em (a.1 = 0) with
    | inl h0 => exact h0
    | inr hne =>
      exfalso
      let U : (RatQ × Int) → Prop := fun p => p.2 = m ∧ qAbsLt (qAdd p.1 (qNeg q)) a.2
      have hUopen : G.IsOpen U := affIsOpen_ball q m a.2
      have hUqm : U (q, m) := by
        refine ⟨rfl, ?_⟩
        rw [qAdd_right_neg]; exact qAbsLt_zero a.2
      obtain ⟨⟨y, my⟩, ⟨_, hyU⟩, hyH⟩ := hcl U hUopen hUqm
      change y = mkQ 0 0 at hyH
      rw [hyH, qZero_add, qAbsLt_neg, ← ha] at hyU
      unfold qAbsLt rawQAbsLt at hyU
      have h1 : 1 ≤ Int.natAbs a.1 := Int.natAbs_pos.mpr hne
      have h2 : a.2 + 1 ≤ Int.natAbs a.1 * (a.2 + 1) := by
        calc a.2 + 1 = 1 * (a.2 + 1) := (Nat.one_mul _).symm
          _ ≤ Int.natAbs a.1 * (a.2 + 1) := Nat.mul_le_mul_right _ h1
      exact Nat.not_lt.mpr h2 hyU
  have h1ne0 : mkQ 1 0 ≠ mkQ 0 0 := by
    intro h
    have h1 := rawQ_quot_eq_iff.mp h
    unfold rawQEq at h1
    omega
  have hHmax : IsMaximalClosedSubgroup G H := by
    refine ⟨hHsub, hHcl, ⟨(mkQ 1 0, 0), h1ne0⟩, ?_⟩
    intro K hKsub hKcl hHK ⟨⟨x0, m0⟩, hx0K, hx0H⟩
    have hx0_zero : K (x0, 0) := by
      have hmul : G.mul (x0, m0) (mkQ 0 0, -m0) = (x0, 0) := by
        apply Prod.ext
        · change qAdd x0 (qScale2 m0 (mkQ 0 0)) = x0
          rw [qScale2_zero_rat, qAdd_zero]
        · exact Int.add_right_neg m0
      rw [← hmul]
      exact hKsub.2.1 _ _ hx0K (hHK _ rfl)
    have hKdense : IsDense G K :=
      dense_of_nonzero_sub hKsub (fun m => hHK (mkQ 0 0, m) rfl) hx0_zero hx0H
    intro p
    exact hKcl p (hKdense p)
  have hDsub : IsSubgroup G.toGroupData D := by
    refine ⟨⟨0, 0, rfl⟩, ?_, ?_⟩
    · rintro ⟨x, m⟩ ⟨y, n⟩ ⟨a, j, rfl⟩ ⟨b, k, rfl⟩
      change IsDyadic (qAdd (mkQ a (2 ^ j - 1)) (qScale2 m (mkQ b (2 ^ k - 1))))
      have hscale : ∃ (b' : Int) (k' : Nat),
          qScale2 m (mkQ b (2 ^ k - 1)) = mkQ b' (2 ^ k' - 1) := by
        cases m with
        | ofNat r =>
          exact ⟨b * ((2 ^ r : Nat) : Int), k, rfl⟩
        | negSucc r =>
          refine ⟨b, k + (r + 1), ?_⟩
          apply Quot.sound
          unfold rawQEq
          have h1 : (2 ^ k - 1 + 1) * 2 ^ (r + 1) - 1 + 1 = 2 ^ (k + (r + 1)) := by
            rw [Nat.sub_add_cancel (pow2_pos k), ← Nat.pow_add,
              Nat.sub_add_cancel (pow2_pos (k + (r + 1)))]
          have h2 : 2 ^ (k + (r + 1)) - 1 + 1 = 2 ^ (k + (r + 1)) :=
            Nat.sub_add_cancel (pow2_pos _)
          change b * ((2 ^ (k + (r + 1)) - 1 + 1 : Nat) : Int) =
            b * (((2 ^ k - 1 + 1) * 2 ^ (r + 1) - 1 + 1 : Nat) : Int)
          rw [h1, h2]
      obtain ⟨b', k', hsc⟩ := hscale
      rw [hsc]
      refine ⟨a * ((2 ^ k' : Nat) : Int) + b' * ((2 ^ j : Nat) : Int), j + k', ?_⟩
      apply Quot.sound
      unfold rawQEq
      rw [rawQAdd_den_int (x := (a, 2 ^ j - 1)) (y := (b', 2 ^ k' - 1))]
      have hj : 2 ^ j - 1 + 1 = 2 ^ j := Nat.sub_add_cancel (pow2_pos j)
      have hk' : 2 ^ k' - 1 + 1 = 2 ^ k' := Nat.sub_add_cancel (pow2_pos k')
      have hjk : 2 ^ (j + k') - 1 + 1 = 2 ^ j * 2 ^ k' := by
        rw [Nat.sub_add_cancel (pow2_pos _), Nat.pow_add]
      change (a * ((2 ^ k' - 1 + 1 : Nat) : Int) + b' * ((2 ^ j - 1 + 1 : Nat) : Int)) *
          ((2 ^ (j + k') - 1 + 1 : Nat) : Int) =
        (a * ((2 ^ k' : Nat) : Int) + b' * ((2 ^ j : Nat) : Int)) *
          (((2 ^ j - 1 + 1 : Nat) : Int) * ((2 ^ k' - 1 + 1 : Nat) : Int))
      rw [hj, hk', hjk, Int.natCast_mul]
    · rintro ⟨x, m⟩ ⟨a, j, rfl⟩
      change IsDyadic (qNeg (qScale2 (-m) (mkQ a (2 ^ j - 1))))
      cases (-m) with
      | ofNat r =>
        exact ⟨-(a * ((2 ^ r : Nat) : Int)), j, rfl⟩
      | negSucc r =>
        refine ⟨-a, j + (r + 1), ?_⟩
        apply Quot.sound
        unfold rawQEq rawQNeg
        have h1 : (2 ^ j - 1 + 1) * 2 ^ (r + 1) - 1 + 1 = 2 ^ (j + (r + 1)) := by
          rw [Nat.sub_add_cancel (pow2_pos j), ← Nat.pow_add,
            Nat.sub_add_cancel (pow2_pos _)]
        have h2 : 2 ^ (j + (r + 1)) - 1 + 1 = 2 ^ (j + (r + 1)) :=
          Nat.sub_add_cancel (pow2_pos _)
        change (-a) * ((2 ^ (j + (r + 1)) - 1 + 1 : Nat) : Int) =
          (-a) * (((2 ^ j - 1 + 1) * 2 ^ (r + 1) - 1 + 1 : Nat) : Int)
        rw [h1, h2]
  have hHD : ∀ p : RatQ × Int, H p → D p := by
    intro p hp
    exact ⟨0, 0, hp⟩
  have hD1 : D (mkQ 1 0, 0) := ⟨1, 0, rfl⟩
  have hDdense : IsDense G D :=
    dense_of_nonzero_sub hDsub (fun m => hHD (mkQ 0 0, m) rfl) hD1 h1ne0
  have hnot_third : ¬ IsDyadic (mkQ 1 2) := by
    rintro ⟨a, k, heq⟩
    have h1 := rawQ_quot_eq_iff.mp heq
    unfold rawQEq at h1
    have hk : 2 ^ k - 1 + 1 = 2 ^ k := Nat.sub_add_cancel (pow2_pos k)
    change 1 * ((2 ^ k - 1 + 1 : Nat) : Int) = a * ((2 + 1 : Nat) : Int) at h1
    rw [hk, Int.one_mul] at h1
    have hmod : 2 ^ k % 3 = 0 := by omega
    exact pow2_mod3_ne_zero k hmod
  have hHnotmax : ¬ IsMaximalSubgroup G.toGroupData H := by
    intro hmax
    have hDall : ∀ p, D p := hmax.2.2 D hDsub hHD ⟨(mkQ 1 0, 0), hD1, h1ne0⟩
    exact hnot_third (hDall (mkQ 1 2, 0))
  exact ⟨G, rfl, fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ => Iff.rfl,
    hHmax, hHnotmax, hDsub, hDdense, hHD, ⟨(mkQ 1 0, 0), hD1, h1ne0⟩,
    ⟨(mkQ 1 2, 0), hnot_third⟩⟩

end OMA.P_mo_65360

theorem OMA.solution : type_of% @OMA.S_mo_65360.main :=
  ⟨OMA.P_mo_65360.part1_top_dichotomy,
   OMA.P_mo_65360.part2_quotient_correspondence,
   OMA.P_mo_65360.part3_primitivity,
   OMA.P_mo_65360.part4_two_transitive,
   OMA.P_mo_65360.part5_sl2_borel_maximal,
   OMA.P_mo_65360.part6_dyadic_separation⟩
