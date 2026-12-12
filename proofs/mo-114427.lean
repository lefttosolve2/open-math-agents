import OMAStatements.S_mo_114427

open OMA.S_mo_114427

namespace OMA.P_mo_114427

/-! ### Part A: CompleteBoolHom, CompleteBoolIso, and Cone helpers -/

lemma cb_top_ne_bot (B : ForcingAlgebra) : (⊤ : B.carrier) ≠ ⊥ :=
  top_ne_bot

lemma hom_map_sup {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) (x y : Q.carrier) :
    f.toFun (x ⊔ y) = f.toFun x ⊔ f.toFun y := by
  have h : x ⊔ y = sSup {x, y} := sSup_pair.symm
  rw [h, f.map_sSup', Set.image_pair, sSup_pair]

lemma hom_map_le {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) {x y : Q.carrier}
    (h : x ≤ y) : f.toFun x ≤ f.toFun y := by
  have h1 : f.toFun x ⊔ f.toFun y = f.toFun y := by
    rw [← hom_map_sup, sup_eq_right.mpr h]
  exact le_sup_left.trans_eq h1

lemma hom_map_inf {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P) (x y : Q.carrier) :
    f.toFun (x ⊓ y) = f.toFun x ⊓ f.toFun y := by
  have h : x ⊓ y = (xᶜ ⊔ yᶜ)ᶜ := by rw [compl_sup, compl_compl, compl_compl]
  rw [h, f.map_compl', hom_map_sup, f.map_compl', f.map_compl', compl_sup, compl_compl, compl_compl]

lemma hom_inj_of_ker_bot {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P)
    (hker : ∀ x : Q.carrier, f.toFun x = ⊥ → x = ⊥) : Function.Injective f.toFun := by
  intro x y hxy
  have hle : ∀ a b : Q.carrier, f.toFun a = f.toFun b → a ≤ b := by
    intro a b hab
    have h0 : f.toFun (a ⊓ bᶜ) = ⊥ := by
      rw [hom_map_inf, f.map_compl', hab, inf_compl_self]
    have hbot := hker (a ⊓ bᶜ) h0
    calc a = a ⊓ (b ⊔ bᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
      _ = (a ⊓ b) ⊔ (a ⊓ bᶜ) := inf_sup_left a b bᶜ
      _ = (a ⊓ b) ⊔ ⊥ := by rw [hbot]
      _ = a ⊓ b := sup_bot_eq _
      _ ≤ b := inf_le_right
  exact le_antisymm (hle x y hxy) (hle y x hxy.symm)

def homId (B : ForcingAlgebra) : CompleteBoolHom B B where
  toFun := id
  map_bot' := rfl
  map_top' := rfl
  map_compl' _ := rfl
  map_sSup' S := by simp

def homComp {A B C : ForcingAlgebra} (g : CompleteBoolHom B C) (f : CompleteBoolHom A B) :
    CompleteBoolHom A C where
  toFun x := g.toFun (f.toFun x)
  map_bot' := by rw [f.map_bot', g.map_bot']
  map_top' := by rw [f.map_top', g.map_top']
  map_compl' x := by rw [f.map_compl', g.map_compl']
  map_sSup' S := by
    rw [f.map_sSup', g.map_sSup', Set.image_image]

def isoId (B : ForcingAlgebra) : CompleteBoolIso B B where
  toHom := homId B
  invHom := homId B
  left_inv _ := rfl
  right_inv _ := rfl

def isoSymm {Q P : ForcingAlgebra} (e : CompleteBoolIso Q P) : CompleteBoolIso P Q where
  toHom := e.invHom
  invHom := e.toHom
  left_inv := e.right_inv
  right_inv := e.left_inv

def isoComp {A B C : ForcingAlgebra} (e2 : CompleteBoolIso B C) (e1 : CompleteBoolIso A B) :
    CompleteBoolIso A C where
  toHom := homComp e2.toHom e1.toHom
  invHom := homComp e1.invHom e2.invHom
  left_inv x := by dsimp [homComp]; rw [e2.left_inv, e1.left_inv]
  right_inv y := by dsimp [homComp]; rw [e1.right_inv, e2.right_inv]

lemma iso_toHom_inj {Q P : ForcingAlgebra} (e : CompleteBoolIso Q P) :
    Function.Injective e.toHom.toFun := by
  intro x y h
  have := congrArg e.invHom.toFun h
  simpa [e.left_inv] using this

lemma iso_invHom_inj {Q P : ForcingAlgebra} (e : CompleteBoolIso Q P) :
    Function.Injective e.invHom.toFun :=
  iso_toHom_inj (isoSymm e)

def coneProj (B : ForcingAlgebra) (b : B.carrier) (hb : b ≠ ⊥) :
    CompleteBoolHom B (Cone B b hb) where
  toFun x := ⟨x ⊓ b, inf_le_right⟩
  map_bot' := Subtype.ext (bot_inf_eq b)
  map_top' := Subtype.ext (top_inf_eq b)
  map_compl' x := by
    apply Subtype.ext
    show xᶜ ⊓ b = b ⊓ (x ⊓ b)ᶜ
    rw [compl_inf, inf_sup_left, inf_compl_self, sup_bot_eq, inf_comm]
  map_sSup' S := by
    apply Subtype.ext
    show sSup S ⊓ b = sSup (Subtype.val '' ((fun x => (⟨x ⊓ b, inf_le_right⟩ : (Cone B b hb).carrier)) '' S))
    rw [sSup_inf_eq, Set.image_image]
    simp only [sSup_image]

def coneSubProj (B : ForcingAlgebra) {a b : B.carrier} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hab : a ≤ b) :
    CompleteBoolHom (Cone B b hb) (Cone B a ha) where
  toFun x := ⟨x.1 ⊓ a, inf_le_right⟩
  map_bot' := Subtype.ext (bot_inf_eq a)
  map_top' := Subtype.ext (inf_of_le_right hab)
  map_compl' x := by
    apply Subtype.ext
    show (b ⊓ x.1ᶜ) ⊓ a = a ⊓ (x.1 ⊓ a)ᶜ
    rw [compl_inf, inf_sup_left, inf_compl_self, sup_bot_eq]
    rw [inf_assoc, inf_comm x.1ᶜ a, ← inf_assoc, inf_of_le_right hab, inf_comm]
  map_sSup' S := by
    apply Subtype.ext
    show sSup (Subtype.val '' S) ⊓ a =
      sSup (Subtype.val '' ((fun x : (Cone B b hb).carrier => (⟨x.1 ⊓ a, inf_le_right⟩ : (Cone B a ha).carrier)) '' S))
    rw [sSup_inf_eq, ← sSup_image]
    congr 1; ext z
    constructor
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact ⟨⟨x.1 ⊓ a, inf_le_right⟩, ⟨x, hxS, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hxS, rfl⟩, rfl⟩

def coneRestrictHom {Q P : ForcingAlgebra} (f : CompleteBoolHom Q P)
    (q : Q.carrier) (hq : q ≠ ⊥) (hfq : f.toFun q ≠ ⊥) :
    CompleteBoolHom (Cone Q q hq) (Cone P (f.toFun q) hfq) where
  toFun x := ⟨f.toFun x.1, hom_map_le f x.2⟩
  map_bot' := Subtype.ext f.map_bot'
  map_top' := Subtype.ext rfl
  map_compl' x := by
    apply Subtype.ext
    show f.toFun (q ⊓ x.1ᶜ) = f.toFun q ⊓ (f.toFun x.1)ᶜ
    rw [hom_map_inf, f.map_compl']
  map_sSup' S := by
    apply Subtype.ext
    show f.toFun (sSup (Subtype.val '' S)) =
      sSup (Subtype.val '' ((fun x : (Cone Q q hq).carrier => (⟨f.toFun x.1, hom_map_le f x.2⟩ : (Cone P (f.toFun q) hfq).carrier)) '' S))
    rw [f.map_sSup']
    congr 1; ext z
    constructor
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact ⟨⟨f.toFun x.1, hom_map_le f x.2⟩, ⟨x, hxS, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
      exact ⟨x.1, ⟨x, hxS, rfl⟩, rfl⟩

def coneRestrictIso {Q P : ForcingAlgebra} (e : CompleteBoolIso Q P)
    (q : Q.carrier) (hq : q ≠ ⊥) :
    CompleteBoolIso (Cone Q q hq) (Cone P (e.toHom.toFun q) (fun h => hq (by
      have := congrArg e.invHom.toFun h
      rwa [e.left_inv, e.invHom.map_bot'] at this))) where
  toHom := coneRestrictHom e.toHom q hq _
  invHom :=
    { toFun := fun y => ⟨e.invHom.toFun y.1, by simpa [e.left_inv] using hom_map_le e.invHom y.2⟩
      map_bot' := Subtype.ext e.invHom.map_bot'
      map_top' := Subtype.ext (e.left_inv q)
      map_compl' := fun y => by
        apply Subtype.ext
        show e.invHom.toFun (e.toHom.toFun q ⊓ y.1ᶜ) = q ⊓ (e.invHom.toFun y.1)ᶜ
        rw [hom_map_inf, e.invHom.map_compl', e.left_inv]
      map_sSup' := fun S => by
        apply Subtype.ext
        show e.invHom.toFun (sSup (Subtype.val '' S)) =
          sSup (Subtype.val '' ((fun y : (Cone P (e.toHom.toFun q) _).carrier =>
            (⟨e.invHom.toFun y.1, by simpa [e.left_inv] using hom_map_le e.invHom y.2⟩ : (Cone Q q hq).carrier)) '' S))
        rw [e.invHom.map_sSup']
        congr 1; ext z
        constructor
        · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
          exact ⟨⟨e.invHom.toFun y.1, by simpa [e.left_inv] using hom_map_le e.invHom y.2⟩, ⟨y, hyS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
          exact ⟨y.1, ⟨y, hyS, rfl⟩, rfl⟩ }
  left_inv x := Subtype.ext (e.left_inv x.1)
  right_inv y := Subtype.ext (e.right_inv y.1)

def coneOfConeIso (B : ForcingAlgebra) (b : B.carrier) (hb : b ≠ ⊥)
    (c : (Cone B b hb).carrier) (hc : c ≠ ⊥) :
    CompleteBoolIso (Cone (Cone B b hb) c hc) (Cone B c.1 (fun h => hc (Subtype.ext h))) where
  toHom :=
    { toFun := fun x => ⟨x.1.1, x.2⟩
      map_bot' := rfl
      map_top' := rfl
      map_compl' := fun x => by
        apply Subtype.ext
        show c.1 ⊓ (b ⊓ x.1.1ᶜ) = c.1 ⊓ x.1.1ᶜ
        rw [← inf_assoc, inf_of_le_left c.2]
      map_sSup' := fun S => by
        apply Subtype.ext
        show sSup (Subtype.val '' (Subtype.val '' S)) =
          sSup (Subtype.val '' ((fun x : (Cone (Cone B b hb) c hc).carrier => (⟨x.1.1, x.2⟩ : (Cone B c.1 _).carrier)) '' S))
        congr 1; ext z
        constructor
        · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
          exact ⟨⟨x.1.1, x.2⟩, ⟨x, hxS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
          exact ⟨x.1, ⟨x, hxS, rfl⟩, rfl⟩ }
  invHom :=
    { toFun := fun y => ⟨⟨y.1, le_trans y.2 c.2⟩, y.2⟩
      map_bot' := rfl
      map_top' := rfl
      map_compl' := fun y => by
        apply Subtype.ext; apply Subtype.ext
        show c.1 ⊓ y.1ᶜ = c.1 ⊓ (b ⊓ y.1ᶜ)
        rw [← inf_assoc, inf_of_le_left c.2]
      map_sSup' := fun S => by
        apply Subtype.ext; apply Subtype.ext
        show sSup (Subtype.val '' S) =
          sSup (Subtype.val '' (Subtype.val '' ((fun y : (Cone B c.1 _).carrier =>
            (⟨⟨y.1, le_trans y.2 c.2⟩, y.2⟩ : (Cone (Cone B b hb) c hc).carrier)) '' S)))
        congr 1; ext z
        constructor
        · rintro ⟨y, hyS, rfl⟩
          exact ⟨⟨y.1, le_trans y.2 c.2⟩, ⟨⟨⟨y.1, le_trans y.2 c.2⟩, y.2⟩, ⟨y, hyS, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨_, ⟨y, hyS, rfl⟩, rfl⟩, rfl⟩
          exact ⟨y, hyS, rfl⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

/-! ### Part B: Preorders, Rel2 properties, Antisymmetry positive parts, and Valid implications -/

lemma rel1_refl (P : ForcingAlgebra) : Rel1 P P := ⟨homId P⟩

lemma rel1_trans {A B C : ForcingAlgebra} (hAB : Rel1 A B) (hBC : Rel1 B C) : Rel1 A C := by
  rcases hAB with ⟨f⟩
  rcases hBC with ⟨g⟩
  exact ⟨homComp g f⟩

lemma rel4_refl (P : ForcingAlgebra) : Rel4 P P := ⟨homId P, Function.injective_id⟩

lemma rel4_trans {A B C : ForcingAlgebra} (hAB : Rel4 A B) (hBC : Rel4 B C) : Rel4 A C := by
  rcases hAB with ⟨f, hf⟩
  rcases hBC with ⟨g, hg⟩
  exact ⟨homComp g f, hg.comp hf⟩

lemma rel3_refl (P : ForcingAlgebra) : Rel3 P P := by
  intro q hq
  exact ⟨q, hq, le_rfl, q, hq, homId (Cone P q hq), Function.injective_id⟩

lemma rel3_trans {A B C : ForcingAlgebra} (hAB : Rel3 A B) (hBC : Rel3 B C) : Rel3 A C := by
  intro a ha
  rcases hAB a ha with ⟨a1, ha1, ha1_le, b1, hb1, f, hf_inj⟩
  rcases hBC b1 hb1 with ⟨b2, hb2, hb2_le, c2, hc2, g, hg_inj⟩
  let pi : CompleteBoolHom (Cone B b1 hb1) (Cone B b2 hb2) := coneSubProj B hb2 hb1 hb2_le
  let h : CompleteBoolHom (Cone A a1 ha1) (Cone B b2 hb2) := homComp pi f
  let k : (Cone A a1 ha1).carrier := sSup {x | h.toFun x = ⊥}
  have hk_bot : h.toFun k = ⊥ := by
    rw [h.map_sSup', sSup_eq_bot]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let a2sub : (Cone A a1 ha1).carrier := kᶜ
  have ha2sub : a2sub ≠ ⊥ := by
    intro hbot
    have hk_top : k = ⊤ := compl_eq_bot.mp hbot
    have htop_bot : h.toFun (⊤ : (Cone A a1 ha1).carrier) = ⊥ := by
      rw [← hk_top, hk_bot]
    rw [h.map_top'] at htop_bot
    exact cb_top_ne_bot (Cone B b2 hb2) htop_bot
  have ha2 : a2sub.1 ≠ ⊥ := fun h0 => ha2sub (Subtype.ext h0)
  have htop_a2 : h.toFun a2sub = ⊤ := by
    change h.toFun kᶜ = ⊤
    rw [h.map_compl', hk_bot, compl_bot]
  let f2 : CompleteBoolHom (Cone A a2sub.1 ha2) (Cone B b2 hb2) :=
    { toFun := fun x => h.toFun ⟨x.1, le_trans x.2 a2sub.2⟩
      map_bot' := h.map_bot'
      map_top' := htop_a2
      map_compl' := fun x => by
        let x1 : (Cone A a1 ha1).carrier := ⟨x.1, le_trans x.2 a2sub.2⟩
        have hcomp : (⟨a2sub.1 ⊓ x.1ᶜ, le_trans inf_le_left a2sub.2⟩ : (Cone A a1 ha1).carrier) =
            a2sub ⊓ x1ᶜ := by
          apply Subtype.ext
          change a2sub.1 ⊓ x.1ᶜ = a2sub.1 ⊓ (a1 ⊓ x.1ᶜ)
          rw [← inf_assoc, inf_of_le_left a2sub.2]
        change h.toFun ⟨a2sub.1 ⊓ x.1ᶜ, _⟩ = (h.toFun x1)ᶜ
        rw [hcomp, hom_map_inf, htop_a2, top_inf_eq, h.map_compl']
      map_sSup' := fun S => by
        let lift : (Cone A a2sub.1 ha2).carrier → (Cone A a1 ha1).carrier :=
          fun x => ⟨x.1, le_trans x.2 a2sub.2⟩
        have hsup : (⟨sSup (Subtype.val '' S), le_trans (sSup_le fun _ hx => by
            rcases hx with ⟨y, _, rfl⟩; exact y.2) a2sub.2⟩ : (Cone A a1 ha1).carrier) =
            sSup (lift '' S) := by
          apply Subtype.ext
          change sSup (Subtype.val '' S) = sSup (Subtype.val '' (lift '' S))
          rw [Set.image_image]
          rfl
        change h.toFun ⟨sSup (Subtype.val '' S), _⟩ = _
        rw [hsup, h.map_sSup', Set.image_image] }
  have hf2_inj : Function.Injective f2.toFun := by
    apply hom_inj_of_ker_bot
    intro x hx
    let x1 : (Cone A a1 ha1).carrier := ⟨x.1, le_trans x.2 a2sub.2⟩
    have hx_le_k : x1 ≤ k := le_sSup hx
    have hx_le_kc : x1 ≤ kᶜ := x.2
    have hx_bot : x1 = ⊥ :=
      le_bot_iff.mp (le_trans (le_inf hx_le_k hx_le_kc) (BooleanAlgebra.inf_compl_le_bot k))
    exact Subtype.ext (congrArg (fun z : (Cone A a1 ha1).carrier => z.1) hx_bot)
  exact ⟨a2sub.1, ha2, le_trans a2sub.2 ha1_le, c2, hc2, homComp g f2, hg_inj.comp hf2_inj⟩

lemma rel5_refl (P : ForcingAlgebra) : Rel5 P P := by
  intro q hq
  exact ⟨q, hq, le_rfl, q, hq, ⟨isoId (Cone P q hq)⟩⟩

def coneCastIso (B : ForcingAlgebra) {a b : B.carrier} (ha : a ≠ ⊥) (hb : b ≠ ⊥) (hab : a = b) :
    CompleteBoolIso (Cone B a ha) (Cone B b hb) where
  toHom :=
    { toFun := fun x => ⟨x.1, by rw [← hab]; exact x.2⟩
      map_bot' := rfl
      map_top' := Subtype.ext hab
      map_compl' := fun x => Subtype.ext (by
        change a ⊓ x.1ᶜ = b ⊓ x.1ᶜ
        exact congrArg (· ⊓ x.1ᶜ) hab)
      map_sSup' := fun S => by
        apply Subtype.ext
        change sSup (Subtype.val '' S) =
          sSup (Subtype.val '' ((fun x : (Cone B a ha).carrier =>
            (⟨x.1, by rw [← hab]; exact x.2⟩ : (Cone B b hb).carrier)) '' S))
        congr 1; ext z
        constructor
        · rintro ⟨x, hxS, rfl⟩; exact ⟨⟨x.1, by rw [← hab]; exact x.2⟩, ⟨x, hxS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨x, hxS, rfl⟩ }
  invHom :=
    { toFun := fun y => ⟨y.1, by rw [hab]; exact y.2⟩
      map_bot' := rfl
      map_top' := Subtype.ext hab.symm
      map_compl' := fun y => Subtype.ext (by
        change b ⊓ y.1ᶜ = a ⊓ y.1ᶜ
        exact congrArg (· ⊓ y.1ᶜ) hab.symm)
      map_sSup' := fun S => by
        apply Subtype.ext
        change sSup (Subtype.val '' S) =
          sSup (Subtype.val '' ((fun y : (Cone B b hb).carrier =>
            (⟨y.1, by rw [hab]; exact y.2⟩ : (Cone B a ha).carrier)) '' S))
        congr 1; ext z
        constructor
        · rintro ⟨y, hyS, rfl⟩; exact ⟨⟨y.1, by rw [hab]; exact y.2⟩, ⟨y, hyS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨y, hyS, rfl⟩, rfl⟩; exact ⟨y, hyS, rfl⟩ }
  left_inv _ := rfl
  right_inv _ := rfl

lemma rel5_trans {A B C : ForcingAlgebra} (hAB : Rel5 A B) (hBC : Rel5 B C) : Rel5 A C := by
  intro a ha
  rcases hAB a ha with ⟨a1, ha1, ha1_le, b1, hb1, ⟨e1⟩⟩
  rcases hBC b1 hb1 with ⟨b2, hb2, hb2_le, c2, hc2, ⟨e2⟩⟩
  let b2sub : (Cone B b1 hb1).carrier := ⟨b2, hb2_le⟩
  have hb2sub : b2sub ≠ ⊥ := fun h => hb2 (congrArg Subtype.val h)
  let a2sub : (Cone A a1 ha1).carrier := e1.invHom.toFun b2sub
  have ha2sub : a2sub ≠ ⊥ := by
    intro h0
    have h1 := congrArg e1.toHom.toFun h0
    rw [e1.right_inv, e1.toHom.map_bot'] at h1
    exact hb2sub h1
  have ha2 : a2sub.1 ≠ ⊥ := fun h0 => ha2sub (Subtype.ext h0)
  let isoA : CompleteBoolIso (Cone A a2sub.1 ha2) (Cone (Cone A a1 ha1) a2sub ha2sub) :=
    isoSymm (coneOfConeIso A a1 ha1 a2sub ha2sub)
  let isoMid := coneRestrictIso e1 a2sub ha2sub
  have hb2_alt : e1.toHom.toFun a2sub ≠ ⊥ := by rw [e1.right_inv b2sub]; exact hb2sub
  have heq : (e1.toHom.toFun a2sub).1 = b2 := congrArg Subtype.val (e1.right_inv b2sub)
  let isoMid2 :=
    isoComp (coneCastIso B (by rw [heq]; exact hb2) hb2 heq) (coneOfConeIso B b1 hb1 (e1.toHom.toFun a2sub) hb2_alt)
  let isoTotal := isoComp e2 (isoComp isoMid2 (isoComp isoMid isoA))
  exact ⟨a2sub.1, ha2, le_trans a2sub.2 ha1_le, c2, hc2, ⟨isoTotal⟩⟩

lemma rel2_trans {A B C : ForcingAlgebra} (hAB : Rel2 A B) (hBC : Rel2 B C) : Rel2 A C := by
  intro a ha
  rcases hAB a ha with ⟨f, hf⟩
  rcases hBC ⊤ (cb_top_ne_bot B) with ⟨g, hg⟩
  exact ⟨homComp g f, by change g.toFun (f.toFun a) = ⊤; rw [hf, hg]⟩

lemma rel2_of_homogeneous (P : ForcingAlgebra) (hP : IsHomogeneous P) : Rel2 P P := by
  intro q hq
  rcases hP q hq with ⟨e⟩
  exact ⟨homComp e.toHom (coneProj P q hq), by
    change e.toHom.toFun ⟨q ⊓ q, inf_le_right⟩ = ⊤
    have htop : (⟨q ⊓ q, inf_le_right⟩ : (Cone P q hq).carrier) = (⊤ : (Cone P q hq).carrier) :=
      Subtype.ext (inf_idem q)
    rw [htop, e.toHom.map_top']⟩

lemma rel5_antisymm (Q P : ForcingAlgebra) (h1 : Rel5 Q P) (h2 : Rel5 P Q) : ForcingEquiv Q P :=
  ⟨h1, h2⟩

lemma rel5_imp_rel3 {Q P : ForcingAlgebra} (h : Rel5 Q P) : Rel3 Q P := by
  intro q hq
  rcases h q hq with ⟨q', hq', hq'le, p, hp, ⟨e⟩⟩
  exact ⟨q', hq', hq'le, p, hp, e.toHom, iso_toHom_inj e⟩

lemma rel4_imp_rel1 {Q P : ForcingAlgebra} (h : Rel4 Q P) : Rel1 Q P := by
  rcases h with ⟨f, _⟩
  exact ⟨f⟩

lemma rel4_imp_rel3 {Q P : ForcingAlgebra} (h : Rel4 Q P) : Rel3 Q P := by
  rcases h with ⟨f, hf_inj⟩
  intro q hq
  have hfq : f.toFun q ≠ ⊥ := fun h0 => hq (hf_inj (h0.trans f.map_bot'.symm))
  refine ⟨q, hq, le_rfl, f.toFun q, hfq, coneRestrictHom f q hq hfq, ?_⟩
  intro x y hxy
  exact Subtype.ext (hf_inj (congrArg Subtype.val hxy))

lemma rel2_imp_rel1 {Q P : ForcingAlgebra} (h : Rel2 Q P) : Rel1 Q P := by
  rcases h ⊤ (cb_top_ne_bot Q) with ⟨f, _⟩
  exact ⟨f⟩

lemma rel2_imp_rel3 {Q P : ForcingAlgebra} (h : Rel2 Q P) : Rel3 Q P := by
  intro q hq
  rcases h q hq with ⟨f, hf⟩
  let k : Q.carrier := sSup {x | f.toFun x = ⊥}
  have hk_bot : f.toFun k = ⊥ := by
    rw [f.map_sSup', sSup_eq_bot]
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  let q' : Q.carrier := q ⊓ kᶜ
  have hq' : q' ≠ ⊥ := by
    intro h0
    have hq_le_k : q ≤ k := by
      calc q = q ⊓ (k ⊔ kᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
        _ = (q ⊓ k) ⊔ (q ⊓ kᶜ) := inf_sup_left q k kᶜ
        _ = (q ⊓ k) ⊔ ⊥ := by rw [show q ⊓ kᶜ = q' from rfl, h0]
        _ = q ⊓ k := sup_bot_eq _
        _ ≤ k := inf_le_right
    have hbot : (⊤ : P.carrier) = ⊥ := by
      rw [← hf]
      exact le_bot_iff.mp ((hom_map_le f hq_le_k).trans_eq hk_bot)
    exact cb_top_ne_bot P hbot
  have hfq' : f.toFun q' = ⊤ := by
    change f.toFun (q ⊓ kᶜ) = ⊤
    rw [hom_map_inf, hf, f.map_compl', hk_bot, compl_bot, top_inf_eq]
  let g : CompleteBoolHom (Cone Q q' hq') (Cone P ⊤ (cb_top_ne_bot P)) :=
    { toFun := fun x => ⟨f.toFun x.1, le_top⟩
      map_bot' := Subtype.ext f.map_bot'
      map_top' := Subtype.ext hfq'
      map_compl' := fun x => by
        apply Subtype.ext
        show f.toFun (q' ⊓ x.1ᶜ) = ⊤ ⊓ (f.toFun x.1)ᶜ
        rw [hom_map_inf, hfq', f.map_compl']
      map_sSup' := fun S => by
        apply Subtype.ext
        show f.toFun (sSup (Subtype.val '' S)) =
          sSup (Subtype.val '' ((fun x : (Cone Q q' hq').carrier => (⟨f.toFun x.1, le_top⟩ : (Cone P ⊤ (cb_top_ne_bot P)).carrier)) '' S))
        rw [f.map_sSup']
        congr 1
        ext z
        constructor
        · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
          exact ⟨⟨f.toFun x.1, le_top⟩, ⟨x, hxS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
          exact ⟨x.1, ⟨x, hxS, rfl⟩, rfl⟩ }
  have hg_inj : Function.Injective g.toFun := by
    apply hom_inj_of_ker_bot
    intro x hx
    have hx_bot : f.toFun x.1 = ⊥ := congrArg Subtype.val hx
    have hx_le_k : x.1 ≤ k := le_sSup hx_bot
    have hx_le_kc : x.1 ≤ kᶜ := le_trans x.2 inf_le_right
    exact Subtype.ext (le_bot_iff.mp (le_trans (le_inf hx_le_k hx_le_kc) (BooleanAlgebra.inf_compl_le_bot k)))
  exact ⟨q', hq', inf_le_left, ⊤, cb_top_ne_bot P, g, hg_inj⟩

/-! ### Part C: Products, Bool, Bool2, and Atomless properties -/

abbrev prodAlg (A B : ForcingAlgebra) : ForcingAlgebra where
  carrier := A.carrier × B.carrier
  cba := inferInstance
  nontrivial := ⟨⟨(⊥, ⊥), (⊤, ⊤), fun h => cb_top_ne_bot A (congrArg Prod.fst h).symm⟩⟩

def prodFst (A B : ForcingAlgebra) : CompleteBoolHom (prodAlg A B) A where
  toFun := Prod.fst
  map_bot' := rfl
  map_top' := rfl
  map_compl' _ := rfl
  map_sSup' S := by
    show (sSup S).1 = sSup (Prod.fst '' S)
    rw [Prod.fst_sSup]

def prodSnd (A B : ForcingAlgebra) : CompleteBoolHom (prodAlg A B) B where
  toFun := Prod.snd
  map_bot' := rfl
  map_top' := rfl
  map_compl' _ := rfl
  map_sSup' S := by
    show (sSup S).2 = sSup (Prod.snd '' S)
    rw [Prod.snd_sSup]

def prodMk {X A B : ForcingAlgebra} (f : CompleteBoolHom X A) (g : CompleteBoolHom X B) :
    CompleteBoolHom X (prodAlg A B) where
  toFun x := (f.toFun x, g.toFun x)
  map_bot' := Prod.ext f.map_bot' g.map_bot'
  map_top' := Prod.ext f.map_top' g.map_top'
  map_compl' x := Prod.ext (f.map_compl' x) (g.map_compl' x)
  map_sSup' S := by
    apply Prod.ext
    · change f.toFun (sSup S) = (sSup ((fun x => (f.toFun x, g.toFun x)) '' S)).1
      rw [f.map_sSup', Prod.fst_sSup, Set.image_image]
    · change g.toFun (sSup S) = (sSup ((fun x => (f.toFun x, g.toFun x)) '' S)).2
      rw [g.map_sSup', Prod.snd_sSup, Set.image_image]

def prodMap {A1 A2 B1 B2 : ForcingAlgebra} (f : CompleteBoolHom A1 A2) (g : CompleteBoolHom B1 B2) :
    CompleteBoolHom (prodAlg A1 B1) (prodAlg A2 B2) :=
  prodMk (homComp f (prodFst A1 B1)) (homComp g (prodSnd A1 B1))

lemma prodMap_inj {A1 A2 B1 B2 : ForcingAlgebra}
    (f : CompleteBoolHom A1 A2) (g : CompleteBoolHom B1 B2)
    (hf : Function.Injective f.toFun) (hg : Function.Injective g.toFun) :
    Function.Injective (prodMap f g).toFun := by
  intro x y hxy
  exact Prod.ext (hf (congrArg Prod.fst hxy)) (hg (congrArg Prod.snd hxy))

def splitIso (B : ForcingAlgebra) (b : B.carrier) (hb0 : b ≠ ⊥) (hb1 : bᶜ ≠ ⊥) :
    CompleteBoolIso B (prodAlg (Cone B b hb0) (Cone B bᶜ hb1)) where
  toHom := prodMk (coneProj B b hb0) (coneProj B bᶜ hb1)
  invHom :=
    { toFun := fun p => p.1.1 ⊔ p.2.1
      map_bot' := sup_bot_eq ⊥
      map_top' := sup_compl_eq_top
      map_compl' := fun p => by
        have h1 : (p.1.1 ⊔ p.2.1)ᶜ = p.1.1ᶜ ⊓ p.2.1ᶜ := compl_sup
        have h2 : (b ⊓ p.1.1ᶜ) ⊔ (bᶜ ⊓ p.2.1ᶜ) = p.1.1ᶜ ⊓ p.2.1ᶜ := by
          have hb_le : b ≤ p.2.1ᶜ := le_compl_of_le_compl p.2.2
          have hbc_le : bᶜ ≤ p.1.1ᶜ := compl_le_compl p.1.2
          have h2a : b ⊓ p.1.1ᶜ = b ⊓ (p.1.1ᶜ ⊓ p.2.1ᶜ) :=
            le_antisymm (le_inf inf_le_left (le_inf inf_le_right (le_trans inf_le_left hb_le)))
              (inf_le_inf_left b inf_le_left)
          have h2b : bᶜ ⊓ p.2.1ᶜ = bᶜ ⊓ (p.1.1ᶜ ⊓ p.2.1ᶜ) :=
            le_antisymm (le_inf inf_le_left (le_inf (le_trans inf_le_left hbc_le) inf_le_right))
              (inf_le_inf_left bᶜ inf_le_right)
          rw [h2a, h2b, ← inf_sup_right, sup_compl_eq_top, top_inf_eq]
        change (b ⊓ p.1.1ᶜ) ⊔ (bᶜ ⊓ p.2.1ᶜ) = (p.1.1 ⊔ p.2.1)ᶜ
        rw [h1, h2]
      map_sSup' := fun S => by
        show (sSup (Subtype.val '' (Prod.fst '' S))) ⊔ (sSup (Subtype.val '' (Prod.snd '' S))) =
          sSup ((fun p : (Cone B b hb0).carrier × (Cone B bᶜ hb1).carrier => p.1.1 ⊔ p.2.1) '' S)
        apply le_antisymm
        · apply sup_le
          · refine sSup_le ?_
            rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            exact le_trans le_sup_left (le_sSup ⟨p, hp, rfl⟩)
          · refine sSup_le ?_
            rintro _ ⟨_, ⟨p, hp, rfl⟩, rfl⟩
            exact le_trans le_sup_right (le_sSup ⟨p, hp, rfl⟩)
        · refine sSup_le ?_
          rintro _ ⟨p, hp, rfl⟩
          exact sup_le_sup (le_sSup ⟨p.1, ⟨p, hp, rfl⟩, rfl⟩) (le_sSup ⟨p.2, ⟨p, hp, rfl⟩, rfl⟩) }
  left_inv x := by
    change (x ⊓ b) ⊔ (x ⊓ bᶜ) = x
    rw [← inf_sup_left, sup_compl_eq_top, inf_top_eq]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext
    · change (p.1.1 ⊔ p.2.1) ⊓ b = p.1.1
      have hdisj : p.2.1 ⊓ b = ⊥ :=
        le_bot_iff.mp (le_trans (inf_le_inf_right b p.2.2) (by rw [inf_comm]; exact BooleanAlgebra.inf_compl_le_bot b))
      have hsub : (p.1.1 ⊔ p.2.1) ⊓ b = (p.1.1 ⊓ b) ⊔ (p.2.1 ⊓ b) := inf_sup_right _ _ _
      rw [hsub, hdisj, sup_bot_eq, inf_of_le_left p.1.2]
    · change (p.1.1 ⊔ p.2.1) ⊓ bᶜ = p.2.1
      have hdisj : p.1.1 ⊓ bᶜ = ⊥ :=
        le_bot_iff.mp (le_trans (inf_le_inf_right bᶜ p.1.2) (BooleanAlgebra.inf_compl_le_bot b))
      have hsub : (p.1.1 ⊔ p.2.1) ⊓ bᶜ = (p.1.1 ⊓ bᶜ) ⊔ (p.2.1 ⊓ bᶜ) := inf_sup_right _ _ _
      rw [hsub, hdisj, bot_sup_eq, inf_of_le_left p.2.2]

noncomputable instance instCompleteLatticeBool : CompleteLattice Bool where
  __ := Bool.instBoundedOrder
  __ := Bool.instBooleanAlgebra.toDistribLattice
  sSup S := @decide (true ∈ S) (Classical.propDecidable _)
  sInf S := @decide (false ∉ S) (Classical.propDecidable _)
  isLUB_sSup S := by
    constructor
    · intro b hb
      cases b
      · exact bot_le
      · simp [hb]
    · intro b hb
      by_cases h : true ∈ S
      · simp [h]; exact hb h
      · simp [h]
  isGLB_sInf S := by
    constructor
    · intro b hb
      cases b
      · simp [hb]
      · exact le_top
    · intro b hb
      cases b
      · exact bot_le
      · by_cases h : false ∈ S
        · have hle := hb h
          exact Bool.noConfusion (hle rfl)
        · simp [h]

noncomputable instance instCompleteBooleanAlgebraBool : CompleteBooleanAlgebra Bool where
  __ := instCompleteLatticeBool
  __ := Bool.instBooleanAlgebra

noncomputable abbrev boolAlg : ForcingAlgebra where
  carrier := Bool
  cba := instCompleteBooleanAlgebraBool
  nontrivial := inferInstance

noncomputable def bool2Alg : ForcingAlgebra :=
  prodAlg boolAlg boolAlg

def boolHom (P : ForcingAlgebra) : CompleteBoolHom boolAlg P where
  toFun b := if b then ⊤ else ⊥
  map_bot' := rfl
  map_top' := rfl
  map_compl' b := by cases b <;> simp
  map_sSup' S := by
    by_cases h : true ∈ S
    · have lhs : (if sSup S then (⊤ : P.carrier) else ⊥) = ⊤ := by
        have hs : sSup S = true := le_antisymm le_top (le_sSup h)
        rw [hs]; rfl
      rw [lhs]
      exact (le_antisymm le_top (le_sSup (⟨true, h, rfl⟩ : (⊤ : P.carrier) ∈ (fun b => if b then (⊤ : P.carrier) else ⊥) '' S))).symm
    · have hs : sSup S = false := by
        apply le_bot_iff.mp
        exact sSup_le fun b hb => by cases b with
          | false => exact le_rfl
          | true => exact False.elim (h hb)
      have lhs : (if sSup S then (⊤ : P.carrier) else ⊥) = ⊥ := by rw [hs]; rfl
      rw [lhs]
      apply (le_bot_iff.mp (sSup_le _)).symm
      rintro _ ⟨b, hb, rfl⟩
      cases b with
      | false => exact le_rfl
      | true => exact False.elim (h hb)

lemma boolHom_inj (P : ForcingAlgebra) : Function.Injective (boolHom P).toFun := by
  intro x y h
  cases x <;> cases y <;> simp [boolHom] at h
  rfl
  rfl

lemma rel4_bool (P : ForcingAlgebra) : Rel4 boolAlg P :=
  ⟨boolHom P, boolHom_inj P⟩

lemma rel2_bool (P : ForcingAlgebra) : Rel2 boolAlg P := by
  intro q hq
  cases q
  · exact False.elim (hq rfl)
  · exact ⟨boolHom P, rfl⟩

lemma rel2_bool2_bool : Rel2 bool2Alg boolAlg := by
  let fst := prodFst boolAlg boolAlg
  let snd := prodSnd boolAlg boolAlg
  intro q hq
  rcases q with ⟨q1, q2⟩
  cases q1 <;> cases q2
  · exact False.elim (hq rfl)
  · exact ⟨snd, rfl⟩
  · exact ⟨fst, rfl⟩
  · exact ⟨fst, rfl⟩

lemma not_rel4_bool2_bool : ¬ Rel4 bool2Alg boolAlg := by
  rintro ⟨f, hf⟩
  let a := f.toFun (false, false)
  let b := f.toFun (true, false)
  let c := f.toFun (false, true)
  have hab : a ≠ b := fun h => by have := hf h; cases this
  have hac : a ≠ c := fun h => by have := hf h; cases this
  have hbc : b ≠ c := fun h => by have := hf h; cases this
  cases ha : a <;> cases hb : b <;> cases hc : c
  all_goals simp_all

def IsAtomless (B : ForcingAlgebra) : Prop :=
  ∀ u : B.carrier, u ≠ ⊥ → ∃ v : B.carrier, v ≠ ⊥ ∧ v ≤ u ∧ v ≠ u

lemma no_hom_to_bool (B : ForcingAlgebra) (hB : IsAtomless B) :
    ¬ Rel1 B boolAlg := by
  rintro ⟨f⟩
  let k : B.carrier := sSup {x | f.toFun x = false}
  have hk : f.toFun k = false := by
    rw [f.map_sSup']
    apply le_bot_iff.mp
    exact sSup_le fun y hy => by
      rcases hy with ⟨x, hx, rfl⟩
      rw [hx]; rfl
  let u : B.carrier := kᶜ
  have hu : u ≠ ⊥ := by
    intro h0
    have htop : k = ⊤ := compl_eq_bot.mp h0
    rw [htop, f.map_top'] at hk
    cases hk
  rcases hB u hu with ⟨v, hv, hvu, hvne⟩
  cases hfv : f.toFun v
  · have hvk : v ≤ k := le_sSup hfv
    exact hv (le_bot_iff.mp (le_trans (le_inf hvk hvu) (BooleanAlgebra.inf_compl_le_bot k)))
  · have hcomp : f.toFun (u ⊓ vᶜ) = false := by
      have hfu : f.toFun u = true := by
        change f.toFun kᶜ = true
        rw [f.map_compl', hk]; rfl
      rw [hom_map_inf, hfu, f.map_compl', hfv]; rfl
    have huvk : u ⊓ vᶜ ≤ k := le_sSup hcomp
    have huvbot : u ⊓ vᶜ = ⊥ :=
      le_bot_iff.mp (le_trans (le_inf huvk (le_trans inf_le_left (le_refl u))) (BooleanAlgebra.inf_compl_le_bot k))
    have huv : u ≤ v := by
      calc u = u ⊓ (v ⊔ vᶜ) := by rw [sup_compl_eq_top, inf_top_eq]
        _ = (u ⊓ v) ⊔ (u ⊓ vᶜ) := inf_sup_left u v vᶜ
        _ = u ⊓ v := by rw [huvbot, sup_bot_eq]
        _ ≤ v := inf_le_right
    exact hvne (le_antisymm hvu huv)

lemma atomless_three_pts {B : ForcingAlgebra} (hB : IsAtomless B) (b : B.carrier) (hb : b ≠ ⊥) :
    ∃ v : (Cone B b hb).carrier, v ≠ ⊥ ∧ v ≠ ⊤ := by
  rcases hB b hb with ⟨v, hv0, hvb, hvne⟩
  exact ⟨⟨v, hvb⟩, fun h => hv0 (congrArg Subtype.val h), fun h => hvne (congrArg Subtype.val h)⟩

lemma not_inj_three_to_bool {T : Type} (a b c : T) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (g : T → Bool) : ¬ Function.Injective g := by
  intro hg
  cases ha : g a <;> cases hb : g b <;> cases hc : g c
  · exact hab (hg (ha.trans hb.symm))
  · exact hab (hg (ha.trans hb.symm))
  · exact hac (hg (ha.trans hc.symm))
  · exact hbc (hg (hb.trans hc.symm))
  · exact hbc (hg (hb.trans hc.symm))
  · exact hac (hg (ha.trans hc.symm))
  · exact hab (hg (ha.trans hb.symm))
  · exact hab (hg (ha.trans hb.symm))

lemma not_rel3_atomless_prod_bool (A : ForcingAlgebra) (hA : IsAtomless A) :
    ¬ Rel3 (prodAlg A boolAlg) boolAlg := by
  intro h
  rcases h (⊤, false) (fun h0 => cb_top_ne_bot A (congrArg Prod.fst h0)) with
    ⟨q', hq', hq'le, p, hp, f, hf_inj⟩
  have hq2 : q'.2 = false := by
    have hle := (Prod.le_def.mp hq'le).2
    cases h2 : q'.2
    · rfl
    · rw [h2] at hle; change true ≤ false at hle; exact Bool.noConfusion (hle rfl)
  have hq1 : q'.1 ≠ ⊥ := fun h1 => hq' (Prod.ext h1 hq2)
  rcases atomless_three_pts hA q'.1 hq1 with ⟨v, hv0, hvtop⟩
  let x0 : (Cone (prodAlg A boolAlg) q' hq').carrier := ⊥
  let x1 : (Cone (prodAlg A boolAlg) q' hq').carrier :=
    ⟨(v.1, false), Prod.le_def.mpr ⟨v.2, by rw [hq2]⟩⟩
  let x2 : (Cone (prodAlg A boolAlg) q' hq').carrier := ⊤
  have h01 : x0 ≠ x1 := fun h0 => hv0 (Subtype.ext (congrArg (fun z => z.1.1) h0).symm)
  have h02 : x0 ≠ x2 := fun h0 => hq1 (congrArg (fun z => z.1.1) h0).symm
  have h12 : x1 ≠ x2 := fun h0 => hvtop (Subtype.ext (congrArg (fun z => z.1.1) h0))
  exact not_inj_three_to_bool x0 x1 x2 h01 h02 h12 (fun x => (f.toFun x).1)
    (fun x y hxy => hf_inj (Subtype.ext hxy))

lemma not_rel5_bool_atomless (A : ForcingAlgebra) (hA : IsAtomless A) :
    ¬ Rel5 boolAlg A := by
  intro h
  rcases h true (by decide) with ⟨q', hq', _, a, ha, ⟨e⟩⟩
  rcases atomless_three_pts hA a ha with ⟨v, hv0, hvtop⟩
  exact not_inj_three_to_bool (⊥ : (Cone A a ha).carrier) v ⊤
    (fun h0 => hv0 h0.symm) (fun h0 => ha (congrArg Subtype.val h0).symm) hvtop
    (fun x => (e.invHom.toFun x).1) (fun x y hxy => iso_invHom_inj e (Subtype.ext hxy))

lemma rel5_atomless_prod_bool (A : ForcingAlgebra) : Rel5 A (prodAlg A boolAlg) := by
  intro a ha
  have haf : ((a, false) : (prodAlg A boolAlg).carrier) ≠ ⊥ :=
    fun h => ha (congrArg Prod.fst h)
  let f : (Cone A a ha).carrier → (Cone (prodAlg A boolAlg) (a, false) haf).carrier :=
    fun x => ⟨(x.1, false), Prod.le_def.mpr ⟨x.2, le_rfl⟩⟩
  let g : (Cone (prodAlg A boolAlg) (a, false) haf).carrier → (Cone A a ha).carrier :=
    fun y => ⟨y.1.1, (Prod.le_def.mp y.2).1⟩
  let e : CompleteBoolIso (Cone A a ha) (Cone (prodAlg A boolAlg) (a, false) haf) :=
    { toHom :=
        { toFun := f
          map_bot' := rfl
          map_top' := rfl
          map_compl' := fun x => by
            apply Subtype.ext; apply Prod.ext
            · rfl
            · change false = false ⊓ true; rfl
          map_sSup' := fun S => by
            apply Subtype.ext; apply Prod.ext
            · change sSup (Subtype.val '' S) = (sSup (Subtype.val '' (f '' S))).1
              rw [Prod.fst_sSup]
              apply le_antisymm
              · refine sSup_le ?_
                rintro _ ⟨x, hxS, rfl⟩
                exact le_sSup ⟨(x.1, false), ⟨f x, ⟨x, hxS, rfl⟩, rfl⟩, rfl⟩
              · refine sSup_le ?_
                rintro _ ⟨_, ⟨_, ⟨x, hxS, rfl⟩, rfl⟩, rfl⟩
                exact le_sSup ⟨x, hxS, rfl⟩
            · change false = (sSup (Subtype.val '' (f '' S))).2
              rw [Prod.snd_sSup]
              symm; apply le_bot_iff.mp
              refine sSup_le ?_
              rintro _ ⟨_, ⟨_, ⟨x, _, rfl⟩, rfl⟩, rfl⟩
              exact le_rfl }
      invHom :=
        { toFun := g
          map_bot' := rfl
          map_top' := rfl
          map_compl' := fun _ => rfl
          map_sSup' := fun S => by
            apply Subtype.ext
            change (sSup (Subtype.val '' S)).1 = sSup (Subtype.val '' (g '' S))
            rw [Prod.fst_sSup]
            apply le_antisymm
            · refine sSup_le ?_
              rintro _ ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
              exact le_sSup ⟨g y, ⟨y, hyS, rfl⟩, rfl⟩
            · refine sSup_le ?_
              rintro _ ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
              exact le_sSup ⟨y.1, ⟨y, hyS, rfl⟩, rfl⟩ }
      left_inv := fun _ => Subtype.ext rfl
      right_inv := fun y => by
        apply Subtype.ext; apply Prod.ext
        · rfl
        · have hy : y.1.2 ≤ false := (Prod.le_def.mp y.2).2
          cases h2 : y.1.2
          · rfl
          · rw [h2] at hy; exact Bool.noConfusion (hy rfl) }
  exact ⟨a, ha, le_rfl, (a, false), haf, ⟨e⟩⟩

lemma not_rel1_atomless_prod_bool (A : ForcingAlgebra) (hA : IsAtomless A) :
    ¬ Rel1 A (prodAlg A boolAlg) := by
  rintro ⟨f⟩
  exact no_hom_to_bool A hA ⟨homComp (prodSnd A boolAlg) f⟩

/-! ### Part D: Regular open algebra RO(P) and Cantor forcing algebras C and D -/

def roPerp {P : Type} [Preorder P] (U : Set P) : Set P :=
  {p | ∀ q ≤ p, q ∉ U}

def roReg {P : Type} [Preorder P] (U : Set P) : Set P :=
  roPerp (roPerp U)

lemma roPerp_antitone {P : Type} [Preorder P] {U V : Set P} (h : U ⊆ V) :
    roPerp V ⊆ roPerp U :=
  fun _ hp q hq hqU => hp q hq (h hqU)

lemma roPerp_isLower {P : Type} [Preorder P] (U : Set P) :
    ∀ p ∈ roPerp U, ∀ q ≤ p, q ∈ roPerp U :=
  fun _ hp q hqp r hrq => hp r (le_trans hrq hqp)

lemma subset_roReg_of_isLower {P : Type} [Preorder P] {U : Set P}
    (hU : ∀ p ∈ U, ∀ q ≤ p, q ∈ U) : U ⊆ roReg U :=
  fun p hp q hqp hq => hq q le_rfl (hU p hp q hqp)

lemma roReg_idem {P : Type} [Preorder P] (U : Set P) : roReg (roReg U) = roReg U := by
  apply Set.Subset.antisymm
  · exact roPerp_antitone (subset_roReg_of_isLower (roPerp_isLower U))
  · exact subset_roReg_of_isLower (roPerp_isLower (roPerp U))

lemma roReg_roPerp_of_isLower {P : Type} [Preorder P] {U : Set P}
    (hU : ∀ p ∈ U, ∀ q ≤ p, q ∈ U) : roReg (roPerp U) = roPerp U := by
  apply Set.Subset.antisymm
  · exact roPerp_antitone (subset_roReg_of_isLower hU)
  · exact subset_roReg_of_isLower (roPerp_isLower U)

lemma roReg_mono {P : Type} [Preorder P] {U V : Set P} (h : U ⊆ V) :
    roReg U ⊆ roReg V :=
  roPerp_antitone (roPerp_antitone h)

structure RegOpen (P : Type) [Preorder P] where
  val : Set P
  isReg : roReg val = val

lemma regOpen_ext {P : Type} [Preorder P] {U V : RegOpen P} (h : U.val = V.val) : U = V := by
  cases U; cases V; cases h; rfl

lemma regOpen_isLower {P : Type} [Preorder P] (U : RegOpen P) :
    ∀ p ∈ U.val, ∀ q ≤ p, q ∈ U.val := by
  intro p hp q hqp
  rw [← U.isReg] at hp ⊢
  exact roPerp_isLower (roPerp U.val) p hp q hqp

lemma roPerp_empty {P : Type} [Preorder P] : (roPerp (∅ : Set P)) = Set.univ := by
  ext p; simp [roPerp]

lemma roPerp_univ {P : Type} [Preorder P] : (roPerp (Set.univ : Set P)) = ∅ := by
  ext p
  simp only [roPerp, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨p, le_rfl, fun h => h (Set.mem_univ p)⟩

noncomputable instance instCompleteBooleanAlgebraRegOpen (P : Type) [Preorder P] :
    CompleteBooleanAlgebra (RegOpen P) where
  le U V := U.val ⊆ V.val
  lt U V := U.val ⊆ V.val ∧ ¬ V.val ⊆ U.val
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl _ := Set.Subset.rfl
  le_trans _ _ _ := Set.Subset.trans
  le_antisymm _ _ h1 h2 := regOpen_ext (Set.Subset.antisymm h1 h2)
  sup U V := ⟨roReg (U.val ∪ V.val), roReg_idem _⟩
  le_sup_left U V := by
    have hlow : ∀ p ∈ U.val ∪ V.val, ∀ q ≤ p, q ∈ U.val ∪ V.val := by
      rintro p (hp | hp) q hqp
      · exact Or.inl (regOpen_isLower U p hp q hqp)
      · exact Or.inr (regOpen_isLower V p hp q hqp)
    exact Set.Subset.trans Set.subset_union_left (subset_roReg_of_isLower hlow)
  le_sup_right U V := by
    have hlow : ∀ p ∈ U.val ∪ V.val, ∀ q ≤ p, q ∈ U.val ∪ V.val := by
      rintro p (hp | hp) q hqp
      · exact Or.inl (regOpen_isLower U p hp q hqp)
      · exact Or.inr (regOpen_isLower V p hp q hqp)
    exact Set.Subset.trans Set.subset_union_right (subset_roReg_of_isLower hlow)
  sup_le U V W hUW hVW := by
    change roReg (U.val ∪ V.val) ⊆ W.val
    rw [← W.isReg]
    exact roReg_mono (Set.union_subset hUW hVW)
  inf U V := ⟨U.val ∩ V.val, by
    apply Set.Subset.antisymm
    · intro p hp
      constructor
      · rw [← U.isReg]; exact roReg_mono Set.inter_subset_left hp
      · rw [← V.isReg]; exact roReg_mono Set.inter_subset_right hp
    · apply subset_roReg_of_isLower
      rintro p ⟨hpU, hpV⟩ q hqp
      exact ⟨regOpen_isLower U p hpU q hqp, regOpen_isLower V p hpV q hqp⟩⟩
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter
  sSup S := ⟨roReg (⋃ U ∈ S, U.val), roReg_idem _⟩
  isLUB_sSup S := by
    refine ⟨fun U hU => ?_, fun W hW => ?_⟩
    · have hlow : ∀ p ∈ ⋃ V ∈ S, V.val, ∀ q ≤ p, q ∈ ⋃ V ∈ S, V.val := by
        intro p hp q hqp
        simp only [Set.mem_iUnion, exists_prop] at hp ⊢
        rcases hp with ⟨V, hVS, hpV⟩
        exact ⟨V, hVS, regOpen_isLower V p hpV q hqp⟩
      refine Set.Subset.trans (fun x hx => ?_) (subset_roReg_of_isLower hlow)
      simp only [Set.mem_iUnion, exists_prop]
      exact ⟨U, hU, hx⟩
    · change roReg (⋃ U ∈ S, U.val) ⊆ W.val
      rw [← W.isReg]
      refine roReg_mono fun x hx => ?_
      simp only [Set.mem_iUnion, exists_prop] at hx
      rcases hx with ⟨U, hUS, hxU⟩
      exact hW hUS hxU
  sInf S := ⟨⋂ U ∈ S, U.val, by
    apply Set.Subset.antisymm
    · intro p hp
      simp only [Set.mem_iInter]
      intro U hU
      rw [← U.isReg]
      refine roReg_mono (fun x hx => ?_) hp
      simp only [Set.mem_iInter] at hx
      exact hx U hU
    · apply subset_roReg_of_isLower
      intro p hp q hqp
      simp only [Set.mem_iInter] at hp ⊢
      intro U hU
      exact regOpen_isLower U p (hp U hU) q hqp⟩
  isGLB_sInf S := by
    refine ⟨fun U hU x hx => ?_, fun W hW x hx => ?_⟩
    · simp only [Set.mem_iInter] at hx
      exact hx U hU
    · simp only [Set.mem_iInter]
      intro U hU
      exact hW hU hx
  top := ⟨Set.univ, by simp [roReg, roPerp_univ, roPerp_empty]⟩
  le_top _ := Set.subset_univ _
  bot := ⟨∅, by simp [roReg, roPerp_empty, roPerp_univ]⟩
  bot_le _ := Set.empty_subset _
  le_sup_inf X Y Z := by
    intro p ⟨hpXY, hpXZ⟩ q hqp hno
    obtain ⟨s1, hs1q, hs1XY⟩ : ∃ s1 ≤ q, s1 ∈ X.val ∪ Y.val := by
      by_contra hnone
      push_neg at hnone
      exact hpXY q hqp hnone
    rcases hs1XY with hs1X | hs1Y
    · exact hno s1 hs1q (Or.inl hs1X)
    · obtain ⟨s2, hs2s1, hs2XZ⟩ : ∃ s2 ≤ s1, s2 ∈ X.val ∪ Z.val := by
        by_contra hnone
        push_neg at hnone
        exact hpXZ s1 (le_trans hs1q hqp) hnone
      rcases hs2XZ with hs2X | hs2Z
      · exact hno s2 (le_trans hs2s1 hs1q) (Or.inl hs2X)
      · exact hno s2 (le_trans hs2s1 hs1q) (Or.inr ⟨regOpen_isLower Y s1 hs1Y s2 hs2s1, hs2Z⟩)
  compl U := ⟨roPerp U.val, roReg_roPerp_of_isLower (regOpen_isLower U)⟩
  inf_compl_le_bot U := by
    rintro p ⟨hpU, hperp⟩
    exact hperp p le_rfl hpU
  top_le_sup_compl U := by
    intro p _ q hqp hnone
    have hqperp : q ∈ roPerp U.val := fun r hrq hrU => hnone r hrq (Or.inl hrU)
    exact hnone q le_rfl (Or.inr hqperp)
  sdiff U V := ⟨U.val ∩ roPerp V.val, by
    apply Set.Subset.antisymm
    · intro p hp
      constructor
      · rw [← U.isReg]; exact roReg_mono Set.inter_subset_left hp
      · rw [← roReg_roPerp_of_isLower (regOpen_isLower V)]
        exact roReg_mono Set.inter_subset_right hp
    · apply subset_roReg_of_isLower
      rintro p ⟨hpU, hpV⟩ q hqp
      exact ⟨regOpen_isLower U p hpU q hqp, roPerp_isLower V.val p hpV q hqp⟩⟩
  sdiff_eq _ _ := rfl
  himp U V := ⟨roReg (V.val ∪ roPerp U.val), roReg_idem _⟩
  himp_eq U V := by
    apply regOpen_ext
    rfl

lemma ro_preimage_perp {P Q : Type} [Preorder P] [Preorder Q] (pi : P → Q)
    (hmono : ∀ {a b : P}, a ≤ b → pi a ≤ pi b)
    (hopen : ∀ (a : P) (t : Q), t ≤ pi a → ∃ a' ≤ a, pi a' ≤ t)
    {U : Set Q} (hU : ∀ q ∈ U, ∀ r ≤ q, r ∈ U) :
    pi ⁻¹' (roPerp U) = roPerp (pi ⁻¹' U) := by
  ext a
  constructor
  · intro ha a' ha' hmem
    exact ha (pi a') (hmono ha') hmem
  · intro ha t ht hmem
    rcases hopen a t ht with ⟨a', ha'a, hpa't⟩
    exact ha a' ha'a (hU t hmem (pi a') hpa't)

structure Cond (K : Type) where
  entries : List (K × Bool)
  consistent : ∀ x ∈ entries, ∀ y ∈ entries, x.1 = y.1 → x.2 = y.2

instance instPreorderCond (K : Type) : Preorder (Cond K) where
  le c1 c2 := ∀ x ∈ c2.entries, x ∈ c1.entries
  le_refl _ _ hx := hx
  le_trans _ _ _ h12 h23 _ hx := h12 _ (h23 _ hx)

instance instNonemptyCond (K : Type) : Nonempty (Cond K) :=
  ⟨⟨[], fun _ hx => by cases hx⟩⟩

noncomputable abbrev roCondAlg (K : Type) : ForcingAlgebra where
  carrier := RegOpen (Cond K)
  cba := instCompleteBooleanAlgebraRegOpen (Cond K)
  nontrivial := ⟨⟨⊥, ⊤, fun h => by
    have h0 : (⟨[], fun _ hx => by cases hx⟩ : Cond K) ∈ (⊥ : RegOpen (Cond K)).val := by
      rw [h]; trivial
    exact h0⟩⟩

lemma roCond_atomless (K : Type) (hK : ∀ s : List K, ∃ k : K, k ∉ s) :
    IsAtomless (roCondAlg K) := by
  intro U hU
  have hne : U.val.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hU (regOpen_ext hemp)
  rcases hne with ⟨c, hc⟩
  rcases hK (c.entries.map Prod.fst) with ⟨k, hk⟩
  have hk_not : ∀ b : Bool, (k, b) ∉ c.entries := by
    intro b hb
    exact hk (List.mem_map.mpr ⟨(k, b), hb, rfl⟩)
  let c0 : Cond K :=
    { entries := (k, false) :: c.entries
      consistent := by
        intro x hx y hy heq
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact False.elim (hk_not y.2 (by rw [show (k, y.2) = y from Prod.ext heq rfl]; exact hy))
        · exact False.elim (hk_not x.2 (by rw [show (k, x.2) = x from Prod.ext heq.symm rfl]; exact hx))
        · exact c.consistent x hx y hy heq }
  let c1 : Cond K :=
    { entries := (k, true) :: c.entries
      consistent := by
        intro x hx y hy heq
        rw [List.mem_cons] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · exact False.elim (hk_not y.2 (by rw [show (k, y.2) = y from Prod.ext heq rfl]; exact hy))
        · exact False.elim (hk_not x.2 (by rw [show (k, x.2) = x from Prod.ext heq.symm rfl]; exact hx))
        · exact c.consistent x hx y hy heq }
  have hc0_le : c0 ≤ c := fun _ hx => List.mem_cons_of_mem _ hx
  have hc1_le : c1 ≤ c := fun _ hx => List.mem_cons_of_mem _ hx
  have hc0_U : c0 ∈ U.val := regOpen_isLower U c hc c0 hc0_le
  have hc1_U : c1 ∈ U.val := regOpen_isLower U c hc c1 hc1_le
  let D0 : Set (Cond K) := {d | d ≤ c0}
  have hD0_low : ∀ p ∈ D0, ∀ q ≤ p, q ∈ D0 := fun _ hp _ hqp => le_trans hqp hp
  let V : (roCondAlg K).carrier := ⟨roReg D0, roReg_idem D0⟩
  have hc0_V : c0 ∈ V.val := subset_roReg_of_isLower hD0_low (le_refl c0)
  have hV_ne_bot : V ≠ ⊥ := fun h => by rw [h] at hc0_V; exact hc0_V
  have hV_le_U : V ≤ U := by
    change roReg D0 ⊆ U.val
    rw [← U.isReg]
    exact roReg_mono (fun d hd => regOpen_isLower U c0 hc0_U d hd)
  have hc1_not_V : c1 ∉ V.val := by
    intro hc1V
    have hnone : ¬ (∀ r ≤ c1, r ∉ D0) := fun h => hc1V c1 le_rfl h
    push_neg at hnone
    rcases hnone with ⟨r, hr1, hr0⟩
    have hf : (k, false) ∈ r.entries := hr0 _ (List.mem_cons_self)
    have ht : (k, true) ∈ r.entries := hr1 _ (List.mem_cons_self)
    have heq := r.consistent (k, false) hf (k, true) ht rfl
    cases heq
  have hV_ne_U : V ≠ U := fun h => hc1_not_V (by rw [h]; exact hc1_U)
  exact ⟨V, hV_ne_bot, hV_le_U, hV_ne_U⟩

abbrev XList : Type := List (ℕ × Bool)
abbrev BigIdx : Type := ℕ × Set (Set XList)

lemma list_nat_fresh (s : List ℕ) : ∃ k : ℕ, k ∉ s := by
  refine ⟨s.foldr max 0 + 1, ?_⟩
  have hle : ∀ n ∈ s, n ≤ s.foldr max 0 := by
    induction s with
    | nil => intro _ h; cases h
    | cons a t ih =>
      intro n hn
      rcases List.mem_cons.mp hn with rfl | ht
      · exact le_max_left n _
      · exact le_trans (ih n ht) (le_max_right a _)
  intro hmem
  have := hle _ hmem
  omega

lemma bigIdx_fresh (s : List BigIdx) : ∃ k : BigIdx, k ∉ s := by
  obtain ⟨n, hn⟩ := list_nat_fresh (s.map Prod.fst)
  refine ⟨(n, ∅), fun hmem => hn (List.mem_map.mpr ⟨(n, ∅), hmem, rfl⟩)⟩

noncomputable abbrev CAlg : ForcingAlgebra := roCondAlg ℕ
noncomputable abbrev DAlg : ForcingAlgebra := roCondAlg BigIdx

lemma CAlg_atomless : IsAtomless CAlg := roCond_atomless ℕ list_nat_fresh
lemma DAlg_atomless : IsAtomless DAlg := roCond_atomless BigIdx bigIdx_fresh

/-! ### Part E: Embedding CAlg into DAlg, and DAlg × DAlg into DAlg -/

noncomputable def piBigToNat (c : Cond BigIdx) : Cond ℕ where
  entries := @List.filterMap (BigIdx × Bool) (ℕ × Bool)
    (fun p => @ite (Option (ℕ × Bool)) (p.1.2 = ∅) (Classical.propDecidable _)
      (some (p.1.1, p.2)) none) c.entries
  consistent := by
    intro x hx y hy heq
    rw [List.mem_filterMap] at hx hy
    rcases hx with ⟨⟨⟨n1, S1⟩, b1⟩, h1mem, h1eq⟩
    rcases hy with ⟨⟨⟨n2, S2⟩, b2⟩, h2mem, h2eq⟩
    by_cases hS1 : S1 = ∅ <;> by_cases hS2 : S2 = ∅ <;> simp [hS1, hS2] at h1eq h2eq
    cases h1eq; cases h2eq
    have hpeq : ((n1, S1) : BigIdx) = (n2, S2) := Prod.ext heq (hS1.trans hS2.symm)
    exact c.consistent _ h1mem _ h2mem hpeq

lemma piBigToNat_mono {c1 c2 : Cond BigIdx} (h : c1 ≤ c2) :
    piBigToNat c1 ≤ piBigToNat c2 := by
  intro x hx
  dsimp [piBigToNat] at hx ⊢
  rw [List.mem_filterMap] at hx ⊢
  rcases hx with ⟨p, hp, hpeq⟩
  exact ⟨p, h p hp, hpeq⟩

lemma piBigToNat_surj : Function.Surjective piBigToNat := by
  intro t
  let pre : Cond BigIdx :=
    { entries := t.entries.map (fun p => ((p.1, ∅), p.2))
      consistent := by
        intro x hx y hy heq
        rw [List.mem_map] at hx hy
        rcases hx with ⟨⟨n1, b1⟩, h1, rfl⟩
        rcases hy with ⟨⟨n2, b2⟩, h2, rfl⟩
        exact t.consistent (n1, b1) h1 (n2, b2) h2 (congrArg (fun p : BigIdx => p.1) heq) }
  refine ⟨pre, ?_⟩
  have hent : (piBigToNat pre).entries = t.entries := by
    dsimp [piBigToNat, pre]
    induction t.entries with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.filterMap_cons, ite_true]
      congr 1
  cases hpi : piBigToNat pre with
  | mk e0 c0 =>
    cases t with
    | mk es cons =>
      dsimp at hent
      rw [hpi] at hent
      cases hent
      rfl

lemma piBigToNat_open (c : Cond BigIdx) (t : Cond ℕ) (ht : t ≤ piBigToNat c) :
    ∃ c' ≤ c, piBigToNat c' ≤ t := by
  let c' : Cond BigIdx :=
    { entries := c.entries ++ t.entries.map (fun p => ((p.1, ∅), p.2))
      consistent := by
        intro x hx y hy heq
        rw [List.mem_append] at hx hy
        rcases hx with hxc | hxt <;> rcases hy with hyc | hyt
        · exact c.consistent x hxc y hyc heq
        · rw [List.mem_map] at hyt
          rcases hyt with ⟨⟨n2, b2⟩, h2t, rfl⟩
          have hS : x.1.2 = ∅ := congrArg (fun p : BigIdx => p.2) heq
          have hxpi : (x.1.1, x.2) ∈ (piBigToNat c).entries := by
            dsimp [piBigToNat]
            rw [List.mem_filterMap]
            exact ⟨x, hxc, by simp [hS]⟩
          have hxt' := ht _ hxpi
          exact t.consistent (x.1.1, x.2) hxt' (n2, b2) h2t (congrArg (fun p : BigIdx => p.1) heq)
        · rw [List.mem_map] at hxt
          rcases hxt with ⟨⟨n1, b1⟩, h1t, rfl⟩
          have hS : y.1.2 = ∅ := (congrArg (fun p : BigIdx => p.2) heq).symm
          have hypi : (y.1.1, y.2) ∈ (piBigToNat c).entries := by
            dsimp [piBigToNat]
            rw [List.mem_filterMap]
            exact ⟨y, hyc, by simp [hS]⟩
          have hyt' := ht _ hypi
          exact t.consistent (n1, b1) h1t (y.1.1, y.2) hyt' (congrArg (fun p : BigIdx => p.1) heq)
        · rw [List.mem_map] at hxt hyt
          rcases hxt with ⟨⟨n1, b1⟩, h1t, rfl⟩
          rcases hyt with ⟨⟨n2, b2⟩, h2t, rfl⟩
          exact t.consistent (n1, b1) h1t (n2, b2) h2t (congrArg (fun p : BigIdx => p.1) heq) }
  refine ⟨c', fun x hx => List.mem_append_left _ hx, ?_⟩
  intro x hx
  dsimp [piBigToNat]
  rw [List.mem_filterMap]
  refine ⟨((x.1, ∅), x.2), List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩), ?_⟩
  simp

noncomputable def embCtoDFun (U : CAlg.carrier) : DAlg.carrier :=
  ⟨piBigToNat ⁻¹' U.val, by
    change roReg (piBigToNat ⁻¹' U.val) = piBigToNat ⁻¹' U.val
    unfold roReg
    rw [← ro_preimage_perp piBigToNat piBigToNat_mono piBigToNat_open (regOpen_isLower U)]
    rw [← ro_preimage_perp piBigToNat piBigToNat_mono piBigToNat_open (roPerp_isLower U.val)]
    have hreg : roPerp (roPerp U.val) = U.val := U.isReg
    rw [hreg]⟩

noncomputable def embCtoD : CompleteBoolHom CAlg DAlg where
  toFun := embCtoDFun
  map_bot' := regOpen_ext rfl
  map_top' := regOpen_ext rfl
  map_compl' U := regOpen_ext (ro_preimage_perp piBigToNat piBigToNat_mono piBigToNat_open (regOpen_isLower U))
  map_sSup' S := by
    apply regOpen_ext
    have hlow : ∀ q ∈ ⋃ U ∈ S, U.val, ∀ r ≤ q, r ∈ ⋃ U ∈ S, U.val := by
      intro q hq r hrq
      simp only [Set.mem_iUnion, exists_prop] at hq ⊢
      rcases hq with ⟨U, hUS, hqU⟩
      exact ⟨U, hUS, regOpen_isLower U q hqU r hrq⟩
    have h1 : (sSup S).val = roReg (⋃ U ∈ S, U.val) := rfl
    have h2 : (sSup (embCtoDFun '' S)).val = roReg (⋃ V ∈ embCtoDFun '' S, V.val) := rfl
    change piBigToNat ⁻¹' (sSup S).val = (sSup (embCtoDFun '' S)).val
    rw [h1, h2]
    unfold roReg
    rw [ro_preimage_perp piBigToNat piBigToNat_mono piBigToNat_open (roPerp_isLower _)]
    rw [ro_preimage_perp piBigToNat piBigToNat_mono piBigToNat_open hlow]
    congr 1; congr 1
    ext c
    simp [embCtoDFun]

lemma embCtoD_inj : Function.Injective embCtoD.toFun := by
  intro U V h
  apply regOpen_ext
  exact Set.preimage_injective.mpr piBigToNat_surj (congrArg RegOpen.val h)

noncomputable def fShift (p : BigIdx) : BigIdx :=
  @ite BigIdx (p.2 = ∅) (Classical.propDecidable _) (p.1 + 1, ∅) p

noncomputable def gUnshift (p : BigIdx) : Option BigIdx :=
  @ite (Option BigIdx) (p.2 = ∅) (Classical.propDecidable _)
    (match p.1 with | 0 => none | k + 1 => some (k, ∅)) (some p)

lemma gUnshift_fShift (p : BigIdx) : gUnshift (fShift p) = some p := by
  dsimp [fShift, gUnshift]
  by_cases h : p.2 = ∅
  · simp [h]; cases p; simp at h; subst h; rfl
  · simp [h]

lemma fShift_inj : Function.Injective fShift := by
  intro p1 p2 h
  have := congrArg gUnshift h
  rw [gUnshift_fShift, gUnshift_fShift] at this
  exact Option.some.inj this

lemma fShift_ne_zero (p : BigIdx) : fShift p ≠ (0, ∅) := by
  dsimp [fShift]
  by_cases h : p.2 = ∅
  · simp [h]
  · simp [h]; intro h0; exact h (congrArg Prod.snd h0)

lemma gUnshift_eq_some {p q : BigIdx} (h : gUnshift p = some q) : fShift q = p := by
  dsimp [gUnshift] at h
  by_cases hp : p.2 = ∅
  · simp [hp] at h
    rcases p with ⟨n, S⟩
    dsimp at hp h
    cases n with
    | zero => simp at h
    | succ k =>
      simp at h
      cases h
      dsimp [fShift]
      simp [hp]
  · simp [hp] at h
    cases h
    dsimp [fShift]
    simp [hp]

noncomputable def preimageShift (c : Cond BigIdx) : Cond BigIdx where
  entries := c.entries.filterMap (fun (p, b) => (gUnshift p).map (·, b))
  consistent := by
    intro x hx y hy heq
    rw [List.mem_filterMap] at hx hy
    rcases hx with ⟨⟨p1, b1⟩, h1, h1eq⟩
    rcases hy with ⟨⟨p2, b2⟩, h2, h2eq⟩
    dsimp only at h1eq h2eq
    cases hg1 : gUnshift p1 <;> rw [hg1] at h1eq <;> simp at h1eq
    cases hg2 : gUnshift p2 <;> rw [hg2] at h2eq <;> simp at h2eq
    cases h1eq; cases h2eq
    have hp : p1 = p2 := by
      rw [← gUnshift_eq_some hg1, ← gUnshift_eq_some hg2]
      exact congrArg fShift heq
    exact c.consistent (p1, b1) h1 (p2, b2) h2 hp

lemma preimageShift_mono {c1 c2 : Cond BigIdx} (h : c1 ≤ c2) :
    preimageShift c1 ≤ preimageShift c2 := by
  intro x hx
  dsimp [preimageShift] at hx ⊢
  rw [List.mem_filterMap] at hx ⊢
  rcases hx with ⟨p, hp, hpeq⟩
  exact ⟨p, h p hp, hpeq⟩

noncomputable def mapShift (c : Cond BigIdx) : Cond BigIdx where
  entries := c.entries.map (fun (p, b) => (fShift p, b))
  consistent := by
    intro x hx y hy heq
    rw [List.mem_map] at hx hy
    rcases hx with ⟨⟨p1, b1⟩, h1, rfl⟩
    rcases hy with ⟨⟨p2, b2⟩, h2, rfl⟩
    exact c.consistent (p1, b1) h1 (p2, b2) h2 (fShift_inj heq)

lemma preimageShift_mapShift (c : Cond BigIdx) :
    (preimageShift (mapShift c)).entries = c.entries := by
  cases c with
  | mk es cons =>
    dsimp [preimageShift, mapShift]
    induction es with
    | nil => rfl
    | cons a rest ih =>
      simp only [List.map_cons, List.filterMap_cons, gUnshift_fShift, Option.map_some]
      congr 1
      exact ih (fun x hx y hy => cons x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))

def bitSet (bit : Bool) : Set (Cond BigIdx) :=
  {c | ((0, ∅), bit) ∈ c.entries}

lemma bitSet_isLower (bit : Bool) : ∀ p ∈ bitSet bit, ∀ q ≤ p, q ∈ bitSet bit :=
  fun _ hp _ hqp => hqp _ hp

lemma bitSet_eq_roPerp_not (bit : Bool) :
    bitSet bit = roPerp (bitSet (!bit)) := by
  ext c
  constructor
  · intro hc d hdc hdnot
    have h1 : ((0, ∅), bit) ∈ d.entries := hdc _ hc
    have heq := d.consistent _ h1 _ hdnot rfl
    cases bit <;> cases heq
  · intro hc
    by_contra hnot
    change ((0, ∅), bit) ∉ c.entries at hnot
    by_cases hneg : ((0, ∅), !bit) ∈ c.entries
    · exact hc c le_rfl hneg
    · let c1 : Cond BigIdx :=
        { entries := ((0, ∅), !bit) :: c.entries
          consistent := by
            intro x hx y hy heq
            rw [List.mem_cons] at hx hy
            rcases hx with rfl | hx <;> rcases hy with rfl | hy
            · rfl
            · have : y.2 = !bit ∨ y.2 = bit := by cases y.2 <;> cases bit <;> simp
              rcases this with hyb | hyb
              · exact False.elim (hneg (by rw [← hyb, show ((0, ∅), y.2) = y from Prod.ext heq rfl]; exact hy))
              · exact False.elim (hnot (by rw [← hyb, show ((0, ∅), y.2) = y from Prod.ext heq rfl]; exact hy))
            · have : x.2 = !bit ∨ x.2 = bit := by cases x.2 <;> cases bit <;> simp
              rcases this with hxb | hxb
              · exact False.elim (hneg (by rw [← hxb, show ((0, ∅), x.2) = x from Prod.ext heq.symm rfl]; exact hx))
              · exact False.elim (hnot (by rw [← hxb, show ((0, ∅), x.2) = x from Prod.ext heq.symm rfl]; exact hx))
            · exact c.consistent x hx y hy heq }
      exact hc c1 (fun _ hx => List.mem_cons_of_mem _ hx) (List.mem_cons_self)

noncomputable def bitReg (bit : Bool) : DAlg.carrier :=
  ⟨bitSet bit, by
    change roReg (bitSet bit) = bitSet bit
    rw [bitSet_eq_roPerp_not bit, roReg_roPerp_of_isLower (bitSet_isLower (!bit))]⟩

lemma bitReg_ne_bot (bit : Bool) : bitReg bit ≠ ⊥ := by
  intro h
  let c : Cond BigIdx :=
    { entries := [((0, ∅), bit)]
      consistent := by
        rintro x hx y hy _
        simp only [List.mem_singleton] at hx hy
        rw [hx, hy] }
  have hc : c ∈ (bitReg bit).val := List.mem_singleton.mpr rfl
  rw [h] at hc
  exact hc

lemma bitReg_false_compl : (bitReg false)ᶜ = bitReg true := by
  apply regOpen_ext
  change roPerp (bitSet false) = bitSet true
  exact (bitSet_eq_roPerp_not true).symm

noncomputable def liftBitSet (bit : Bool) (X : Set (Cond BigIdx)) : Set (Cond BigIdx) :=
  {c | ((0, ∅), bit) ∈ c.entries ∧ preimageShift c ∈ X}

lemma liftBitSet_isLower (bit : Bool) {X : Set (Cond BigIdx)}
    (hX : ∀ t ∈ X, ∀ r ≤ t, r ∈ X) :
    ∀ c ∈ liftBitSet bit X, ∀ d ≤ c, d ∈ liftBitSet bit X := by
  rintro c ⟨hc1, hc2⟩ d hdc
  exact ⟨hdc _ hc1, hX _ hc2 _ (preimageShift_mono hdc)⟩

lemma liftBitSet_extend (bit : Bool) (c : Cond BigIdx) (hc : ((0, ∅), bit) ∈ c.entries)
    (t : Cond BigIdx) (ht : t ≤ preimageShift c) :
    ∃ c1 : Cond BigIdx, c1 ≤ c ∧ ((0, ∅), bit) ∈ c1.entries ∧
      preimageShift c1 ≤ t ∧ t ≤ preimageShift c1 := by
  let c1 : Cond BigIdx :=
    { entries := c.entries ++ (mapShift t).entries
      consistent := by
        intro x hx y hy heq
        rw [List.mem_append] at hx hy
        rcases hx with hxc | hxt <;> rcases hy with hyc | hyt
        · exact c.consistent x hxc y hyc heq
        · dsimp [mapShift] at hyt
          rw [List.mem_map] at hyt
          rcases hyt with ⟨⟨q, b2⟩, hq2, rfl⟩
          have hxpre : (q, x.2) ∈ (preimageShift c).entries := by
            dsimp [preimageShift]
            rw [List.mem_filterMap]
            refine ⟨x, hxc, ?_⟩
            have hgf : gUnshift x.1 = some q := by rw [heq, gUnshift_fShift]
            simp [hgf]
          exact t.consistent (q, x.2) (ht _ hxpre) (q, b2) hq2 rfl
        · dsimp [mapShift] at hxt
          rw [List.mem_map] at hxt
          rcases hxt with ⟨⟨q, b1⟩, hq1, rfl⟩
          have hypre : (q, y.2) ∈ (preimageShift c).entries := by
            dsimp [preimageShift]
            rw [List.mem_filterMap]
            refine ⟨y, hyc, ?_⟩
            have hgf : gUnshift y.1 = some q := by rw [← heq, gUnshift_fShift]
            simp [hgf]
          exact t.consistent (q, b1) hq1 (q, y.2) (ht _ hypre) rfl
        · dsimp [mapShift] at hxt hyt
          rw [List.mem_map] at hxt hyt
          rcases hxt with ⟨⟨q1, b1⟩, hq1, rfl⟩
          rcases hyt with ⟨⟨q2, b2⟩, hq2, rfl⟩
          exact t.consistent (q1, b1) hq1 (q2, b2) hq2 (fShift_inj heq) }
  refine ⟨c1, fun _ hx => List.mem_append_left _ hx, List.mem_append_left _ hc, ?_, ?_⟩
  · intro x hx
    dsimp [preimageShift]
    rw [List.mem_filterMap]
    exact ⟨(fShift x.1, x.2), List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, rfl⟩),
      by simp [gUnshift_fShift]⟩
  · intro x hx
    dsimp [preimageShift] at hx
    rw [List.mem_filterMap] at hx
    rcases hx with ⟨⟨p, b⟩, hp, hpeq⟩
    rw [List.mem_append] at hp
    rcases hp with hpc | hpt
    · exact ht x (List.mem_filterMap.mpr ⟨(p, b), hpc, hpeq⟩)
    · dsimp [mapShift] at hpt
      rw [List.mem_map] at hpt
      rcases hpt with ⟨⟨q, b'⟩, hqt, hpb⟩
      cases hpb
      rw [gUnshift_fShift] at hpeq
      simp at hpeq
      cases hpeq
      exact hqt

lemma roPerp_liftBitSet (bit : Bool) {X : Set (Cond BigIdx)}
    (hX : ∀ t ∈ X, ∀ r ≤ t, r ∈ X) :
    roPerp (liftBitSet bit X) ∩ bitSet bit = liftBitSet bit (roPerp X) := by
  ext c
  constructor
  · rintro ⟨hc_perp, hc_bit⟩
    refine ⟨hc_bit, fun t ht hmem => ?_⟩
    rcases liftBitSet_extend bit c hc_bit t ht with ⟨c1, hc1c, hc1bit, hc1t, htc1⟩
    exact hc_perp c1 hc1c ⟨hc1bit, hX t hmem (preimageShift c1) hc1t⟩
  · rintro ⟨hc_bit, hc_perp⟩
    refine ⟨?_, hc_bit⟩
    rintro d hdc ⟨_, hdX⟩
    exact hc_perp (preimageShift d) (preimageShift_mono hdc) hdX

lemma roReg_liftBitSet (bit : Bool) {X : Set (Cond BigIdx)}
    (hX : ∀ t ∈ X, ∀ r ≤ t, r ∈ X) :
    roReg (liftBitSet bit X) = liftBitSet bit (roReg X) := by
  ext c
  constructor
  · intro hc
    have hc_bit : ((0, ∅), bit) ∈ c.entries := by
      by_contra hnot
      by_cases hneg : ((0, ∅), !bit) ∈ c.entries
      · exact hc c le_rfl (fun d hdc hd => by
          have h1 : ((0, ∅), !bit) ∈ d.entries := hdc _ hneg
          have heq := d.consistent _ h1 _ hd.1 rfl
          cases bit <;> cases heq)
      · let c1 : Cond BigIdx :=
          { entries := ((0, ∅), !bit) :: c.entries
            consistent := by
              intro x hx y hy heq
              rw [List.mem_cons] at hx hy
              rcases hx with rfl | hx <;> rcases hy with rfl | hy
              · rfl
              · have : y.2 = !bit ∨ y.2 = bit := by cases y.2 <;> cases bit <;> simp
                rcases this with hyb | hyb
                · exact False.elim (hneg (by rw [← hyb, show ((0, ∅), y.2) = y from Prod.ext heq rfl]; exact hy))
                · exact False.elim (hnot (by rw [← hyb, show ((0, ∅), y.2) = y from Prod.ext heq rfl]; exact hy))
              · have : x.2 = !bit ∨ x.2 = bit := by cases x.2 <;> cases bit <;> simp
                rcases this with hxb | hxb
                · exact False.elim (hneg (by rw [← hxb, show ((0, ∅), x.2) = x from Prod.ext heq.symm rfl]; exact hx))
                · exact False.elim (hnot (by rw [← hxb, show ((0, ∅), x.2) = x from Prod.ext heq.symm rfl]; exact hx))
              · exact c.consistent x hx y hy heq }
        exact hc c1 (fun _ hx => List.mem_cons_of_mem _ hx) (fun d hdc hd => by
          have h1 : ((0, ∅), !bit) ∈ d.entries := hdc _ List.mem_cons_self
          have heq := d.consistent _ h1 _ hd.1 rfl
          cases bit <;> cases heq)
    refine ⟨hc_bit, fun t ht hnot => ?_⟩
    rcases liftBitSet_extend bit c hc_bit t ht with ⟨c1, hc1c, hc1bit, hc1t, htc1⟩
    apply hc c1 hc1c
    intro d hdc1 hd
    exact hnot (preimageShift d) (le_trans (preimageShift_mono hdc1) hc1t) hd.2
  · rintro ⟨hc_bit, hc_reg⟩ d hdc hperp
    have hd_bit : ((0, ∅), bit) ∈ d.entries := hdc _ hc_bit
    apply hc_reg (preimageShift d) (preimageShift_mono hdc)
    intro t ht hmem
    rcases liftBitSet_extend bit d hd_bit t ht with ⟨c1, hc1d, hc1bit, hc1t, _⟩
    exact hperp c1 hc1d ⟨hc1bit, hX t hmem (preimageShift c1) hc1t⟩

noncomputable def embDtoBitFun (bit : Bool) (U : DAlg.carrier) :
    (Cone DAlg (bitReg bit) (bitReg_ne_bot bit)).carrier :=
  ⟨⟨liftBitSet bit U.val, by
    change roReg (liftBitSet bit U.val) = liftBitSet bit U.val
    rw [roReg_liftBitSet bit (regOpen_isLower U), U.isReg]⟩, fun _ h => h.1⟩

noncomputable def embDtoBit (bit : Bool) :
    CompleteBoolHom DAlg (Cone DAlg (bitReg bit) (bitReg_ne_bot bit)) where
  toFun := embDtoBitFun bit
  map_bot' := Subtype.ext (regOpen_ext (by
    change liftBitSet bit ∅ = ∅
    ext c; simp [liftBitSet]))
  map_top' := Subtype.ext (regOpen_ext (by
    change liftBitSet bit Set.univ = bitSet bit
    ext c; simp [liftBitSet, bitSet]))
  map_compl' U := by
    apply Subtype.ext; apply regOpen_ext
    change liftBitSet bit (roPerp U.val) = bitSet bit ∩ roPerp (liftBitSet bit U.val)
    rw [Set.inter_comm, roPerp_liftBitSet bit (regOpen_isLower U)]
  map_sSup' S := by
    apply Subtype.ext; apply regOpen_ext
    have hlow : ∀ t ∈ ⋃ U ∈ S, U.val, ∀ r ≤ t, r ∈ ⋃ U ∈ S, U.val := by
      intro t ht r hrt
      simp only [Set.mem_iUnion, exists_prop] at ht ⊢
      rcases ht with ⟨U, hUS, htU⟩
      exact ⟨U, hUS, regOpen_isLower U t htU r hrt⟩
    have h1 : (sSup S).val = roReg (⋃ U ∈ S, U.val) := rfl
    have h2 : (sSup (embDtoBitFun bit '' S)).1.val =
        roReg (⋃ W ∈ Subtype.val '' (embDtoBitFun bit '' S), W.val) := rfl
    change liftBitSet bit (sSup S).val = (sSup (embDtoBitFun bit '' S)).1.val
    rw [h1, h2, ← roReg_liftBitSet bit hlow]
    congr 1
    ext c
    simp only [liftBitSet, Set.mem_setOf_eq, Set.mem_iUnion, exists_prop, Set.mem_image]
    constructor
    · rintro ⟨hc1, U, hUS, hc2⟩
      exact ⟨(embDtoBitFun bit U).1, ⟨embDtoBitFun bit U, ⟨U, hUS, rfl⟩, rfl⟩, hc1, hc2⟩
    · rintro ⟨_, ⟨_, ⟨U, hUS, rfl⟩, rfl⟩, hc1, hc2⟩
      exact ⟨hc1, U, hUS, hc2⟩

lemma embDtoBit_inj (bit : Bool) : Function.Injective (embDtoBit bit).toFun := by
  intro U V huv
  apply regOpen_ext
  have hval : liftBitSet bit U.val = liftBitSet bit V.val :=
    congrArg (fun z => z.1.val) huv
  have hsub : ∀ A B : DAlg.carrier, liftBitSet bit A.val = liftBitSet bit B.val → A.val ⊆ B.val := by
    intro A B heq t ht
    let c : Cond BigIdx :=
      { entries := ((0, ∅), bit) :: (mapShift t).entries
        consistent := by
          intro x hx y hy heqx
          rw [List.mem_cons] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · dsimp [mapShift] at hy
            rw [List.mem_map] at hy
            rcases hy with ⟨⟨q, _⟩, _, hqy⟩
            exact False.elim (fShift_ne_zero q ((congrArg Prod.fst hqy).trans heqx.symm))
          · dsimp [mapShift] at hx
            rw [List.mem_map] at hx
            rcases hx with ⟨⟨q, _⟩, _, hqx⟩
            exact False.elim (fShift_ne_zero q ((congrArg Prod.fst hqx).trans heqx))
          · exact (mapShift t).consistent x hx y hy heqx }
    have hpre : preimageShift c = t := by
      cases t with
      | mk es cons =>
        have hent : (preimageShift c).entries = es := by
          dsimp [preimageShift, c]
          rw [List.filterMap_cons]
          have h0 : gUnshift (0, ∅) = none := by dsimp [gUnshift]; simp
          simp only [h0, Option.map_none]
          exact preimageShift_mapShift ⟨es, cons⟩
        cases hpre_eq : preimageShift c with
        | mk e0 c0 =>
          rw [hpre_eq] at hent
          cases hent
          rfl
    have hcA : c ∈ liftBitSet bit A.val := ⟨List.mem_cons_self, by rw [hpre]; exact ht⟩
    rw [heq] at hcA
    rw [← hpre]
    exact hcA.2
  exact Set.Subset.antisymm (hsub U V hval) (hsub V U hval.symm)

lemma rel4_D_D_to_D : Rel4 (prodAlg DAlg DAlg) DAlg := by
  let split := splitIso DAlg (bitReg false) (bitReg_ne_bot false)
    (by rw [bitReg_false_compl]; exact bitReg_ne_bot true)
  let h0 : CompleteBoolHom DAlg (Cone DAlg (bitReg false) (bitReg_ne_bot false)) := embDtoBit false
  let castTrue : CompleteBoolHom
      (Cone DAlg (bitReg true) (bitReg_ne_bot true))
      (Cone DAlg (bitReg false)ᶜ (by rw [bitReg_false_compl]; exact bitReg_ne_bot true)) :=
    { toFun := fun x => ⟨x.1, by rw [bitReg_false_compl]; exact x.2⟩
      map_bot' := rfl
      map_top' := Subtype.ext bitReg_false_compl.symm
      map_compl' := fun x => by
        apply Subtype.ext
        show bitReg true ⊓ x.1ᶜ = (bitReg false)ᶜ ⊓ x.1ᶜ
        rw [bitReg_false_compl]
      map_sSup' := fun S => by
        apply Subtype.ext
        change sSup (Subtype.val '' S) =
          sSup (Subtype.val '' ((fun x : (Cone DAlg (bitReg true) (bitReg_ne_bot true)).carrier =>
            (⟨x.1, by rw [bitReg_false_compl]; exact x.2⟩ : (Cone DAlg (bitReg false)ᶜ _).carrier)) '' S))
        congr 1
        ext z
        constructor
        · rintro ⟨x, hxS, rfl⟩
          exact ⟨⟨x.1, by rw [bitReg_false_compl]; exact x.2⟩, ⟨x, hxS, rfl⟩, rfl⟩
        · rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩
          exact ⟨x, hxS, rfl⟩ }
  have hcast_inj : Function.Injective castTrue.toFun :=
    fun _ _ h => Subtype.ext (congrArg (fun z : (Cone DAlg (bitReg false)ᶜ _).carrier => z.1) h)
  let h1 : CompleteBoolHom DAlg
      (Cone DAlg (bitReg false)ᶜ (by rw [bitReg_false_compl]; exact bitReg_ne_bot true)) :=
    homComp castTrue (embDtoBit true)
  have h1_inj : Function.Injective h1.toFun := hcast_inj.comp (embDtoBit_inj true)
  let pm := prodMap h0 h1
  have hpm_inj : Function.Injective pm.toFun := prodMap_inj h0 h1 (embDtoBit_inj false) h1_inj
  exact ⟨homComp split.invHom pm, (iso_invHom_inj split).comp hpm_inj⟩

/-! ### Part F: Cardinality separation between CAlg and DAlg for (3.4) -/

lemma no_inj_set (X : Type) (f : Set X → X) (hf : Function.Injective f) : False := by
  let S : Set X := {x | ∃ A : Set X, f A = x ∧ x ∉ A}
  have h1 : f S ∈ S ↔ f S ∉ S := by
    constructor
    · rintro ⟨A, hA, hnot⟩
      have hAS : A = S := hf hA
      rwa [hAS] at hnot
    · intro hnot
      exact ⟨S, rfl, hnot⟩
  have hn : f S ∉ S := fun h => h1.mp h h
  exact hn (h1.mpr hn)

noncomputable def listLookup {α : Type} : (L : List α) → α → Option (Fin L.length)
  | [], _ => none
  | a :: L, x =>
    @ite (Option (Fin (a :: L).length)) (x = a) (Classical.propDecidable _)
      (some ⟨0, Nat.zero_lt_succ _⟩)
      ((listLookup L x).map Fin.succ)

lemma listLookup_none {α : Type} : ∀ (L : List α) (x : α), listLookup L x = none → x ∉ L
  | [], _, _ => fun h => by cases h
  | a :: L, x, h => by
    dsimp [listLookup] at h
    by_cases hxa : x = a
    · simp [hxa] at h
    · simp [hxa] at h
      intro hmem
      rcases List.mem_cons.mp hmem with rfl | hL
      · exact hxa rfl
      · exact listLookup_none L x h hL

lemma listLookup_some_inj {α : Type} : ∀ (L : List α) (x y : α) (i : Fin L.length),
    listLookup L x = some i → listLookup L y = some i → x = y
  | [], _, _, i, _, _ => Fin.elim0 i
  | a :: L, x, y, i, hx, hy => by
    dsimp [listLookup] at hx hy
    by_cases hxa : x = a <;> by_cases hya : y = a <;> simp [hxa, hya] at hx hy
    · exact hxa.trans hya.symm
    · rcases hy with ⟨j, _, hj⟩
      rw [← hx] at hj
      exact absurd (congrArg Fin.val hj) (Nat.succ_ne_zero _)
    · rcases hx with ⟨j, _, hj⟩
      rw [← hy] at hj
      exact absurd (congrArg Fin.val hj) (Nat.succ_ne_zero _)
    · rcases hx with ⟨jx, hx1, hx2⟩
      rcases hy with ⟨jy, hy1, hy2⟩
      have hj : jx = jy := Fin.ext (Nat.succ.inj (congrArg Fin.val (hx2.trans hy2.symm)))
      rw [hj] at hx1
      exact listLookup_some_inj L x y jy hx1 hy1

def shiftX (x : XList) : XList :=
  match x with
  | (k, b) :: [] => if b then [(k + 1, true)] else [(k, false)]
  | _ => x

def unshiftX (x : XList) : XList :=
  match x with
  | (k, b) :: [] => if b then (match k with | 0 => [(0, true)] | k + 1 => [(k, true)]) else [(k, false)]
  | _ => x

lemma unshiftX_shiftX (x : XList) : unshiftX (shiftX x) = x := by
  match x with
  | [] => rfl
  | [(_, false)] => rfl
  | [(_, true)] => rfl
  | _ :: _ :: _ => rfl

lemma shiftX_inj : Function.Injective shiftX := by
  intro x y h
  have := congrArg unshiftX h
  simpa [unshiftX_shiftX] using this

lemma shiftX_ne_zero (x : XList) : shiftX x ≠ [(0, true)] := by
  match x with
  | [] => simp [shiftX]
  | [(_, false)] => simp [shiftX]
  | [(_, true)] => simp [shiftX]
  | _ :: _ :: _ => intro h; have := congrArg List.length h; simp [shiftX] at this

def embedSetSumFin (n : ℕ) : Set XList ⊕ Fin n → Set XList
  | Sum.inl S => insert [(0, true)] (shiftX '' S)
  | Sum.inr j => {[(j.1 + 1, true)]}

lemma embedSetSumFin_inj (n : ℕ) : Function.Injective (embedSetSumFin n) := by
  rintro (S1 | j1) (S2 | j2) h
  · dsimp [embedSetSumFin] at h
    congr 1
    ext x
    have hmem : shiftX x ∈ insert [(0, true)] (shiftX '' S1) ↔
        shiftX x ∈ insert [(0, true)] (shiftX '' S2) := by rw [h]
    simp only [Set.mem_insert_iff, Set.mem_image, shiftX_ne_zero, false_or] at hmem
    constructor
    · rintro hx
      rcases hmem.mp ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
      rwa [← shiftX_inj hyx]
    · rintro hx
      rcases hmem.mpr ⟨x, hx, rfl⟩ with ⟨y, hy, hyx⟩
      rwa [← shiftX_inj hyx]
  · dsimp [embedSetSumFin] at h
    have hmem : [(0, true)] ∈ ({[(j2.1 + 1, true)]} : Set XList) := by
      rw [← h]; exact Set.mem_insert _ _
    simp only [Set.mem_singleton_iff] at hmem
    cases hmem
  · dsimp [embedSetSumFin] at h
    have hmem : [(0, true)] ∈ ({[(j1.1 + 1, true)]} : Set XList) := by
      rw [h]; exact Set.mem_insert _ _
    simp only [Set.mem_singleton_iff] at hmem
    cases hmem
  · dsimp [embedSetSumFin] at h
    have hmem : [(j1.1 + 1, true)] ∈ ({[(j2.1 + 1, true)]} : Set XList) := by
      rw [← h]; exact Set.mem_singleton _
    simp only [Set.mem_singleton_iff] at hmem
    have hj := congrArg (fun l => (l.head?.map Prod.fst).getD 0) hmem
    simp only [List.head?_cons, Option.map_some, Option.getD_some, Nat.add_right_cancel_iff] at hj
    exact congrArg Sum.inr (Fin.ext hj)

lemma dAlg_cone_large (d : DAlg.carrier) (hd : d ≠ ⊥) :
    ∃ (n : ℕ) (g : BigIdx → (Cone DAlg d hd).carrier ⊕ Fin n), Function.Injective g := by
  have hne : d.val.Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    exact hd (regOpen_ext hemp)
  rcases hne with ⟨s, hs⟩
  let L : List BigIdx := s.entries.map Prod.fst
  let mkCone : ∀ (i : BigIdx), i ∉ L → (Cone DAlg d hd).carrier := fun i hi =>
    let ei : Cond BigIdx :=
      { entries := (i, true) :: s.entries
        consistent := by
          intro x hx y hy heq
          rw [List.mem_cons] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · exact False.elim (hi (List.mem_map.mpr ⟨y, hy, heq.symm⟩))
          · exact False.elim (hi (List.mem_map.mpr ⟨x, hx, heq⟩))
          · exact s.consistent x hx y hy heq }
    let Vi : DAlg.carrier := ⟨roReg {c : Cond BigIdx | c ≤ ei}, roReg_idem _⟩
    have hVi_le : Vi ≤ d := by
      change roReg {c : Cond BigIdx | c ≤ ei} ⊆ d.val
      rw [← d.isReg]
      exact roReg_mono fun c hc => regOpen_isLower d s hs c (le_trans hc (fun _ hxs => List.mem_cons_of_mem _ hxs))
    ⟨Vi, hVi_le⟩
  refine ⟨L.length, fun i => match h : listLookup L i with
    | some idx => Sum.inr idx
    | none => Sum.inl (mkCone i (listLookup_none L i h)), ?_⟩
  intro i1 i2 h12
  dsimp only at h12
  split at h12 <;> split at h12
  · rename_i idx1 hl1 idx2 hl2
    exact listLookup_some_inj L i1 i2 idx1 hl1 (hl2.trans (congrArg some (Sum.inr.inj h12)).symm)
  · cases h12
  · cases h12
  · rename_i hl1 hl2
    have hni1 := listLookup_none L i1 hl1
    have hni2 := listLookup_none L i2 hl2
    by_contra hne_i
    let e1 : Cond BigIdx :=
      { entries := (i1, true) :: s.entries
        consistent := by
          intro x hx y hy heq
          rw [List.mem_cons] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · exact False.elim (hni1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩))
          · exact False.elim (hni1 (List.mem_map.mpr ⟨x, hx, heq⟩))
          · exact s.consistent x hx y hy heq }
    let e2 : Cond BigIdx :=
      { entries := (i2, true) :: s.entries
        consistent := by
          intro x hx y hy heq
          rw [List.mem_cons] at hx hy
          rcases hx with rfl | hx <;> rcases hy with rfl | hy
          · rfl
          · exact False.elim (hni2 (List.mem_map.mpr ⟨y, hy, heq.symm⟩))
          · exact False.elim (hni2 (List.mem_map.mpr ⟨x, hx, heq⟩))
          · exact s.consistent x hx y hy heq }
    let w : Cond BigIdx :=
      { entries := (i2, false) :: (i1, true) :: s.entries
        consistent := by
          intro x hx y hy heq
          simp only [List.mem_cons] at hx hy
          rcases hx with rfl | rfl | hx <;> rcases hy with rfl | rfl | hy
          · rfl
          · exact False.elim (hne_i heq.symm)
          · exact False.elim (hni2 (List.mem_map.mpr ⟨y, hy, heq.symm⟩))
          · exact False.elim (hne_i heq)
          · rfl
          · exact False.elim (hni1 (List.mem_map.mpr ⟨y, hy, heq.symm⟩))
          · exact False.elim (hni2 (List.mem_map.mpr ⟨x, hx, heq⟩))
          · exact False.elim (hni1 (List.mem_map.mpr ⟨x, hx, heq⟩))
          · exact s.consistent x hx y hy heq }
    have hw_in_1 : w ∈ (mkCone i1 hni1).1.val := by
      have hlow : ∀ p ∈ {c : Cond BigIdx | c ≤ e1}, ∀ q ≤ p, q ∈ {c : Cond BigIdx | c ≤ e1} :=
        fun _ hp _ hqp => le_trans hqp hp
      exact subset_roReg_of_isLower hlow (fun _ hx => List.mem_cons_of_mem _ hx)
    have hval_eq : (mkCone i1 hni1).1.val = (mkCone i2 hni2).1.val :=
      congrArg (fun z => z.1.val) (Sum.inl.inj h12)
    have hw_in_2 : w ∈ (mkCone i2 hni2).1.val := by rw [← hval_eq]; exact hw_in_1
    have hnone : ¬ (∀ r ≤ w, r ∉ {c : Cond BigIdx | c ≤ e2}) := fun h => hw_in_2 w le_rfl h
    push_neg at hnone
    rcases hnone with ⟨r, hrw, hre2⟩
    have hf : (i2, false) ∈ r.entries := hrw _ List.mem_cons_self
    have ht : (i2, true) ∈ r.entries := hre2 _ List.mem_cons_self
    have heq := r.consistent _ hf _ ht rfl
    cases heq

def cAlg_to_setXList (U : CAlg.carrier) : Set XList :=
  {x | ∃ c ∈ U.val, c.entries = x}

lemma cAlg_to_setXList_inj : Function.Injective cAlg_to_setXList := by
  intro U V h
  apply regOpen_ext
  ext c
  have hc : c.entries ∈ cAlg_to_setXList U ↔ c.entries ∈ cAlg_to_setXList V := by rw [h]
  simp only [cAlg_to_setXList, Set.mem_setOf_eq] at hc
  constructor
  · intro hU
    rcases hc.mp ⟨c, hU, rfl⟩ with ⟨c', hc'V, hc'eq⟩
    have : c = c' := by cases c; cases c'; cases hc'eq; rfl
    rwa [this]
  · intro hV
    rcases hc.mpr ⟨c, hV, rfl⟩ with ⟨c', hc'U, hc'eq⟩
    have : c = c' := by cases c; cases c'; cases hc'eq; rfl
    rwa [this]

lemma not_rel4_pair_forcing_equiv :
    ¬ ∀ Q P, Rel4 Q P → Rel4 P Q → ForcingEquiv Q P := by
  intro h
  let Q : ForcingAlgebra := prodAlg DAlg boolAlg
  let P : ForcingAlgebra := prodAlg DAlg (prodAlg CAlg boolAlg)
  have hQP : Rel4 Q P := by
    let f : CompleteBoolHom Q P :=
      prodMk (prodFst DAlg boolAlg)
        (prodMk (homComp (boolHom CAlg) (prodSnd DAlg boolAlg)) (prodSnd DAlg boolAlg))
    refine ⟨f, fun x y hxy => ?_⟩
    dsimp [f, prodMk, prodFst, prodSnd, homComp] at hxy
    have h1 : x.1 = y.1 := congrArg (fun z : P.carrier => z.1) hxy
    have h21 : (boolHom CAlg).toFun x.2 = (boolHom CAlg).toFun y.2 :=
      congrArg (fun z : P.carrier => z.2.1) hxy
    exact Prod.ext h1 (boolHom_inj CAlg h21)
  have hPQ : Rel4 P Q := by
    rcases rel4_D_D_to_D with ⟨gDD, hgDD⟩
    let gDC : CompleteBoolHom (prodAlg DAlg CAlg) DAlg :=
      homComp gDD (prodMap (homId DAlg) embCtoD)
    have hgDC : Function.Injective gDC.toFun :=
      hgDD.comp (prodMap_inj (homId DAlg) embCtoD Function.injective_id embCtoD_inj)
    let f : CompleteBoolHom P Q :=
      prodMk
        (homComp gDC (prodMk (prodFst DAlg (prodAlg CAlg boolAlg))
          (homComp (prodFst CAlg boolAlg) (prodSnd DAlg (prodAlg CAlg boolAlg)))))
        (homComp (prodSnd CAlg boolAlg) (prodSnd DAlg (prodAlg CAlg boolAlg)))
    refine ⟨f, fun x y hxy => ?_⟩
    dsimp [f, prodMk, prodFst, prodSnd, homComp] at hxy
    have hfst : gDC.toFun (x.1, x.2.1) = gDC.toFun (y.1, y.2.1) :=
      congrArg (fun z : Q.carrier => z.1) hxy
    have h12 : (x.1, x.2.1) = (y.1, y.2.1) := hgDC hfst
    have h1 : x.1 = y.1 := congrArg (fun z : DAlg.carrier × CAlg.carrier => z.1) h12
    have h21 : x.2.1 = y.2.1 := congrArg (fun z : DAlg.carrier × CAlg.carrier => z.2) h12
    have h22 : x.2.2 = y.2.2 := congrArg (fun z : Q.carrier => z.2) hxy
    exact Prod.ext h1 (Prod.ext h21 h22)
  have hfe : ForcingEquiv Q P := h Q P hQP hPQ
  have hrel5 : Rel5 P Q := hfe.2
  let p : P.carrier := (⊥, (⊤, false))
  have hp : p ≠ ⊥ := fun h0 => cb_top_ne_bot CAlg (congrArg (fun z => z.2.1) h0)
  rcases hrel5 p hp with ⟨p', hp', hp'le, q, hq, ⟨iso⟩⟩
  have hp'1 : p'.1 = ⊥ := le_bot_iff.mp (Prod.le_def.mp hp'le).1
  have hp'22 : p'.2.2 = false := by
    have hle : p'.2.2 ≤ false := (Prod.le_def.mp (Prod.le_def.mp hp'le).2).2
    cases h2 : p'.2.2
    · rfl
    · rw [h2] at hle; exact Bool.noConfusion (hle rfl)
  have hp'21 : p'.2.1 ≠ ⊥ := fun h0 => hp' (Prod.ext hp'1 (Prod.ext h0 hp'22))
  rcases q with ⟨d, b⟩
  by_cases hd : d = ⊥
  · have hb : b = true := by
      cases b
      · exact False.elim (hq (Prod.ext hd rfl))
      · rfl
    rcases atomless_three_pts CAlg_atomless p'.2.1 hp'21 with ⟨v, hv0, hvtop⟩
    let x0 : (Cone P p' hp').carrier := ⊥
    let x1 : (Cone P p' hp').carrier :=
      ⟨(⊥, (v.1, false)), Prod.le_def.mpr ⟨by rw [hp'1], Prod.le_def.mpr ⟨v.2, by rw [hp'22]⟩⟩⟩
    let x2 : (Cone P p' hp').carrier := ⊤
    have h01 : x0 ≠ x1 := fun h0 => hv0 (Subtype.ext (congrArg (fun z => z.1.2.1) h0).symm)
    have h02 : x0 ≠ x2 := fun h0 => hp'21 (congrArg (fun z => z.1.2.1) h0).symm
    have h12 : x1 ≠ x2 := fun h0 => hvtop (Subtype.ext (congrArg (fun z => z.1.2.1) h0))
    refine not_inj_three_to_bool x0 x1 x2 h01 h02 h12 (fun x => (iso.toHom.toFun x).1.2) ?_
    intro a1 a2 ha12
    apply iso_toHom_inj iso
    apply Subtype.ext
    apply Prod.ext
    · have ha1d := le_bot_iff.mp ((Prod.le_def.mp (iso.toHom.toFun a1).2).1.trans_eq hd)
      have ha2d := le_bot_iff.mp ((Prod.le_def.mp (iso.toHom.toFun a2).2).1.trans_eq hd)
      exact ha1d.trans ha2d.symm
    · exact ha12
  · rcases dAlg_cone_large d hd with ⟨n, g, hg⟩
    let toQ : (Cone DAlg d hd).carrier → (Cone Q (d, b) hq).carrier :=
      fun u => ⟨(u.1, false), Prod.le_def.mpr ⟨u.2, bot_le⟩⟩
    have htoQ : Function.Injective toQ := fun _ _ h0 =>
      Subtype.ext (congrArg (fun z => z.1.1) h0)
    let toC : (Cone P p' hp').carrier → CAlg.carrier := fun x => x.1.2.1
    have htoC : Function.Injective toC := by
      intro x1 x2 hx12
      apply Subtype.ext
      have hx1_1 : x1.1.1 = ⊥ := le_bot_iff.mp ((Prod.le_def.mp x1.2).1.trans_eq hp'1)
      have hx2_1 : x2.1.1 = ⊥ := le_bot_iff.mp ((Prod.le_def.mp x2.2).1.trans_eq hp'1)
      have hx1_22 : x1.1.2.2 = false := by
        have := (Prod.le_def.mp (Prod.le_def.mp x1.2).2).2
        rw [hp'22] at this
        cases h2 : x1.1.2.2 with
        | false => rfl
        | true => rw [h2] at this; exact Bool.noConfusion (this rfl)
      have hx2_22 : x2.1.2.2 = false := by
        have := (Prod.le_def.mp (Prod.le_def.mp x2.2).2).2
        rw [hp'22] at this
        cases h2 : x2.1.2.2 with
        | false => rfl
        | true => rw [h2] at this; exact Bool.noConfusion (this rfl)
      exact Prod.ext (hx1_1.trans hx2_1.symm) (Prod.ext hx12 (hx1_22.trans hx2_22.symm))
    let mapSum : (Cone DAlg d hd).carrier ⊕ Fin n → Set XList ⊕ Fin n :=
      Sum.map (cAlg_to_setXList ∘ toC ∘ iso.invHom.toFun ∘ toQ) id
    have hmapSum : Function.Injective mapSum := by
      rintro (u1 | j1) (u2 | j2) hu
      · simp only [mapSum, Sum.map_inl, Sum.inl.injEq] at hu
        exact congrArg Sum.inl (htoQ (iso_invHom_inj iso (htoC (cAlg_to_setXList_inj hu))))
      · simp [mapSum] at hu
      · simp [mapSum] at hu
      · simp only [mapSum, Sum.map_inr, Sum.inr.injEq] at hu
        exact congrArg Sum.inr hu
    let bigInj : Set (Set XList) → Set XList :=
      fun S => embedSetSumFin n (mapSum (g (0, S)))
    refine no_inj_set (Set XList) bigInj ?_
    intro S1 S2 hS
    have hg_eq := hg (hmapSum (embedSetSumFin_inj n hS))
    exact congrArg Prod.snd hg_eq

lemma not_rel2_C_prod_bool :
    ¬ Rel2 (prodAlg CAlg boolAlg) (prodAlg CAlg boolAlg) := by
  intro h2
  have hC := not_rel1_atomless_prod_bool CAlg CAlg_atomless
  rcases h2 (⊤, false) (fun h0 => cb_top_ne_bot _ (congrArg Prod.fst h0)) with ⟨f, hf⟩
  let g : CompleteBoolHom CAlg boolAlg :=
    { toFun := fun c => (f.toFun (c, false)).2
      map_bot' := by change (f.toFun ⊥).2 = false; rw [f.map_bot']; rfl
      map_top' := by change (f.toFun (⊤, false)).2 = true; rw [hf]; rfl
      map_compl' := fun c => by
        have hceq : ((cᶜ, false) : CAlg.carrier × Bool) = (⊤, false) ⊓ (c, false)ᶜ := by
          apply Prod.ext
          · exact (top_inf_eq cᶜ).symm
          · change false = false ⊓ true; rfl
        change (f.toFun (cᶜ, false)).2 = !((f.toFun (c, false)).2)
        rw [hceq, hom_map_inf, hf, top_inf_eq, f.map_compl']; rfl
      map_sSup' := fun S => by
        let p : CAlg.carrier → CAlg.carrier × Bool := fun c => (c, false)
        have hseq : p (sSup S) = sSup (p '' S) := by
          apply Prod.ext
          · change sSup S = (sSup (p '' S)).1
            rw [Prod.fst_sSup, Set.image_image]
            exact (congrArg sSup (Set.image_id S)).symm
          · change false = (sSup (p '' S)).2
            rw [Prod.snd_sSup, Set.image_image]
            symm; apply le_bot_iff.mp
            exact sSup_le fun _ h => by rcases h with ⟨_, _, rfl⟩; exact le_rfl
        change (f.toFun (p (sSup S))).2 = sSup ((fun c => (f.toFun (p c)).2) '' S)
        rw [hseq, f.map_sSup', Prod.snd_sSup, Set.image_image, Set.image_image] }
  exact hC ⟨prodMk (homId CAlg) g⟩

lemma rel3_prod_bool_to_left (A : ForcingAlgebra) : Rel3 (prodAlg A boolAlg) A := by
  rintro ⟨a, b⟩ hab
  by_cases ha : a = ⊥
  · have hb : b = true := by
      cases b
      · exact False.elim (hab (Prod.ext ha rfl))
      · rfl
    have hbt : ((⊥, true) : (prodAlg A boolAlg).carrier) ≠ ⊥ :=
      fun h0 => by cases congrArg Prod.snd h0
    let hom0 : CompleteBoolHom (prodAlg A boolAlg) A := homComp (boolHom A) (prodSnd A boolAlg)
    have htop0 : hom0.toFun (⊥, true) ≠ ⊥ := by
      change (boolHom A).toFun true ≠ ⊥
      exact cb_top_ne_bot A
    refine ⟨(⊥, true), hbt, by rw [ha, hb], hom0.toFun (⊥, true), htop0,
      coneRestrictHom hom0 (⊥, true) hbt htop0, ?_⟩
    intro x y hxy
    apply Subtype.ext; apply Prod.ext
    · have hx1 := le_bot_iff.mp (Prod.le_def.mp x.2).1
      have hy1 := le_bot_iff.mp (Prod.le_def.mp y.2).1
      exact hx1.trans hy1.symm
    · exact boolHom_inj A (congrArg Subtype.val hxy)
  · have haf : ((a, false) : (prodAlg A boolAlg).carrier) ≠ ⊥ :=
      fun h0 => ha (congrArg Prod.fst h0)
    have hfst : (prodFst A boolAlg).toFun (a, false) ≠ ⊥ := ha
    refine ⟨(a, false), haf, Prod.le_def.mpr ⟨le_rfl, bot_le⟩,
      (prodFst A boolAlg).toFun (a, false), hfst,
      coneRestrictHom (prodFst A boolAlg) (a, false) haf hfst, ?_⟩
    intro x y hxy
    apply Subtype.ext; apply Prod.ext
    · exact congrArg Subtype.val hxy
    · have hx2 : x.1.2 ≤ false := (Prod.le_def.mp x.2).2
      have hy2 : y.1.2 ≤ false := (Prod.le_def.mp y.2).2
      cases h2x : x.1.2 <;> cases h2y : y.1.2
      · rfl
      · rw [h2y] at hy2; exact Bool.noConfusion (hy2 rfl)
      · rw [h2x] at hx2; exact Bool.noConfusion (hx2 rfl)
      · rfl

lemma rel5_bool_to_prod_right (A : ForcingAlgebra) : Rel5 boolAlg (prodAlg A boolAlg) := by
  intro q hq
  cases q with
  | false => exact False.elim (hq rfl)
  | true =>
    have hbt : ((⊥, true) : (prodAlg A boolAlg).carrier) ≠ ⊥ :=
      fun h0 => by cases congrArg Prod.snd h0
    let f : (Cone boolAlg true hq).carrier → (Cone (prodAlg A boolAlg) (⊥, true) hbt).carrier :=
      fun x => ⟨(⊥, x.1), Prod.le_def.mpr ⟨le_rfl, x.2⟩⟩
    let g : (Cone (prodAlg A boolAlg) (⊥, true) hbt).carrier → (Cone boolAlg true hq).carrier :=
      fun y => ⟨y.1.2, (Prod.le_def.mp y.2).2⟩
    refine ⟨true, hq, le_rfl, (⊥, true), hbt, ⟨{
      toHom := {
        toFun := f
        map_bot' := rfl
        map_top' := rfl
        map_compl' := fun x => by
          apply Subtype.ext; apply Prod.ext
          · change (⊥ : A.carrier) = ⊥ ⊓ ⊥ᶜ
            rw [bot_inf_eq]
          · cases x.1 <;> rfl
        map_sSup' := fun S => by
          apply Subtype.ext; apply Prod.ext
          · change ⊥ = (sSup (Subtype.val '' (f '' S))).1
            rw [Prod.fst_sSup]
            symm; apply le_bot_iff.mp
            refine sSup_le ?_
            rintro _ ⟨_, ⟨_, ⟨x, _, rfl⟩, rfl⟩, rfl⟩
            exact (le_rfl : (⊥ : A.carrier) ≤ ⊥)
          · change sSup (Subtype.val '' S) = (sSup (Subtype.val '' (f '' S))).2
            rw [Prod.snd_sSup]
            apply le_antisymm
            · refine sSup_le ?_
              rintro b ⟨x, hxS, rfl⟩
              exact le_sSup ⟨(⊥, x.1), ⟨f x, ⟨x, hxS, rfl⟩, rfl⟩, rfl⟩
            · refine sSup_le ?_
              rintro b ⟨p, ⟨_, ⟨x, hxS, rfl⟩, rfl⟩, rfl⟩
              exact le_sSup ⟨x, hxS, rfl⟩ }
      invHom := {
        toFun := g
        map_bot' := rfl
        map_top' := rfl
        map_compl' := fun _ => rfl
        map_sSup' := fun S => by
          apply Subtype.ext
          change (sSup (Subtype.val '' S)).2 = sSup (Subtype.val '' (g '' S))
          rw [Prod.snd_sSup]
          apply le_antisymm
          · refine sSup_le ?_
            rintro b ⟨p, ⟨y, hyS, rfl⟩, rfl⟩
            exact le_sSup ⟨g y, ⟨y, hyS, rfl⟩, rfl⟩
          · refine sSup_le ?_
            rintro b ⟨_, ⟨y, hyS, rfl⟩, rfl⟩
            exact le_sSup ⟨y.1, ⟨y, hyS, rfl⟩, rfl⟩ }
      left_inv := fun _ => rfl
      right_inv := fun y => by
        apply Subtype.ext; apply Prod.ext
        · exact (le_bot_iff.mp (Prod.le_def.mp y.2).1).symm
        · rfl }⟩⟩

end OMA.P_mo_114427

theorem OMA.solution : type_of% @OMA.S_mo_114427.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- (1a) Rel1
    exact ⟨OMA.P_mo_114427.rel1_refl, fun _ _ _ => OMA.P_mo_114427.rel1_trans⟩
  · -- (1b) Rel3
    exact ⟨OMA.P_mo_114427.rel3_refl, fun _ _ _ => OMA.P_mo_114427.rel3_trans⟩
  · -- (1c) Rel4
    exact ⟨OMA.P_mo_114427.rel4_refl, fun _ _ _ => OMA.P_mo_114427.rel4_trans⟩
  · -- (1d) Rel5
    exact ⟨OMA.P_mo_114427.rel5_refl, fun _ _ _ => OMA.P_mo_114427.rel5_trans⟩
  · -- (2) Rel2 properties
    refine ⟨fun _ _ _ => OMA.P_mo_114427.rel2_trans, ?_, OMA.P_mo_114427.rel2_of_homogeneous⟩
    intro h
    exact OMA.P_mo_114427.not_rel2_C_prod_bool (h _)
  · -- (3) Antisymmetry up to ForcingEquiv
    refine ⟨OMA.P_mo_114427.rel5_antisymm, ?_, ?_, OMA.P_mo_114427.not_rel4_pair_forcing_equiv, ?_⟩
    · intro h
      have h1 : Rel1 OMA.P_mo_114427.boolAlg (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) :=
        ⟨OMA.P_mo_114427.boolHom _⟩
      have h2 : Rel1 (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) OMA.P_mo_114427.boolAlg :=
        ⟨OMA.P_mo_114427.prodSnd _ _⟩
      have hfe := h _ _ h1 h2
      exact OMA.P_mo_114427.not_rel3_atomless_prod_bool OMA.P_mo_114427.CAlg OMA.P_mo_114427.CAlg_atomless
        (OMA.P_mo_114427.rel5_imp_rel3 hfe.2)
    · intro h
      have h1 : Rel3 OMA.P_mo_114427.CAlg (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) :=
        OMA.P_mo_114427.rel5_imp_rel3 (OMA.P_mo_114427.rel5_atomless_prod_bool _)
      have h2 : Rel3 (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) OMA.P_mo_114427.CAlg :=
        OMA.P_mo_114427.rel3_prod_bool_to_left _
      have hfe := h _ _ h1 h2
      exact OMA.P_mo_114427.not_rel5_bool_atomless OMA.P_mo_114427.CAlg OMA.P_mo_114427.CAlg_atomless
        (OMA.P_mo_114427.rel5_trans (OMA.P_mo_114427.rel5_bool_to_prod_right _) hfe.2)
    · refine ⟨OMA.P_mo_114427.boolAlg, OMA.P_mo_114427.CAlg,
        OMA.P_mo_114427.rel4_bool _, OMA.P_mo_114427.not_rel5_bool_atomless _ OMA.P_mo_114427.CAlg_atomless,
        fun h5 => OMA.P_mo_114427.not_rel3_atomless_prod_bool OMA.P_mo_114427.CAlg OMA.P_mo_114427.CAlg_atomless
          (OMA.P_mo_114427.rel3_trans (OMA.P_mo_114427.rel3_prod_bool_to_left _)
            (OMA.P_mo_114427.rel5_imp_rel3 h5))⟩
  · -- (4) All 5 valid pairwise implications
    exact ⟨fun _ _ => OMA.P_mo_114427.rel5_imp_rel3,
      fun _ _ => OMA.P_mo_114427.rel4_imp_rel1,
      fun _ _ => OMA.P_mo_114427.rel4_imp_rel3,
      fun _ _ => OMA.P_mo_114427.rel2_imp_rel1,
      fun _ _ => OMA.P_mo_114427.rel2_imp_rel3⟩
  · -- (5) All 15 invalid pairwise implications
    have h_rel1_CB_B : Rel1 (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) OMA.P_mo_114427.boolAlg :=
      ⟨OMA.P_mo_114427.prodSnd _ _⟩
    have h_rel1_B2_B : Rel1 OMA.P_mo_114427.bool2Alg OMA.P_mo_114427.boolAlg :=
      ⟨OMA.P_mo_114427.prodFst _ _⟩
    have h_rel5_C_CB : Rel5 OMA.P_mo_114427.CAlg (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) :=
      OMA.P_mo_114427.rel5_atomless_prod_bool _
    have h_rel3_C_CB : Rel3 OMA.P_mo_114427.CAlg (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) :=
      OMA.P_mo_114427.rel5_imp_rel3 h_rel5_C_CB
    have h_not_rel1_C_CB : ¬ Rel1 OMA.P_mo_114427.CAlg (OMA.P_mo_114427.prodAlg OMA.P_mo_114427.CAlg OMA.P_mo_114427.boolAlg) :=
      OMA.P_mo_114427.not_rel1_atomless_prod_bool _ OMA.P_mo_114427.CAlg_atomless
    have h_not_rel5_B_C : ¬ Rel5 OMA.P_mo_114427.boolAlg OMA.P_mo_114427.CAlg :=
      OMA.P_mo_114427.not_rel5_bool_atomless _ OMA.P_mo_114427.CAlg_atomless
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · -- 1 -> 2
      exact fun h => OMA.P_mo_114427.not_rel2_C_prod_bool (h _ _ (OMA.P_mo_114427.rel1_refl _))
    · -- 1 -> 3
      exact fun h => OMA.P_mo_114427.not_rel3_atomless_prod_bool _ OMA.P_mo_114427.CAlg_atomless (h _ _ h_rel1_CB_B)
    · -- 1 -> 4
      exact fun h => OMA.P_mo_114427.not_rel4_bool2_bool (h _ _ h_rel1_B2_B)
    · -- 1 -> 5
      exact fun h => h_not_rel5_B_C (h _ _ (OMA.P_mo_114427.rel4_imp_rel1 (OMA.P_mo_114427.rel4_bool _)))
    · -- 2 -> 4
      exact fun h => OMA.P_mo_114427.not_rel4_bool2_bool (h _ _ OMA.P_mo_114427.rel2_bool2_bool)
    · -- 2 -> 5
      exact fun h => h_not_rel5_B_C (h _ _ (OMA.P_mo_114427.rel2_bool _))
    · -- 3 -> 1
      exact fun h => h_not_rel1_C_CB (h _ _ h_rel3_C_CB)
    · -- 3 -> 2
      exact fun h => h_not_rel1_C_CB (OMA.P_mo_114427.rel2_imp_rel1 (h _ _ h_rel3_C_CB))
    · -- 3 -> 4
      exact fun h => h_not_rel1_C_CB (OMA.P_mo_114427.rel4_imp_rel1 (h _ _ h_rel3_C_CB))
    · -- 3 -> 5
      exact fun h => h_not_rel5_B_C (h _ _ (OMA.P_mo_114427.rel4_imp_rel3 (OMA.P_mo_114427.rel4_bool _)))
    · -- 4 -> 2
      exact fun h => OMA.P_mo_114427.not_rel2_C_prod_bool (h _ _ (OMA.P_mo_114427.rel4_refl _))
    · -- 4 -> 5
      exact fun h => h_not_rel5_B_C (h _ _ (OMA.P_mo_114427.rel4_bool _))
    · -- 5 -> 1
      exact fun h => h_not_rel1_C_CB (h _ _ h_rel5_C_CB)
    · -- 5 -> 2
      exact fun h => h_not_rel1_C_CB (OMA.P_mo_114427.rel2_imp_rel1 (h _ _ h_rel5_C_CB))
    · -- 5 -> 4
      exact fun h => h_not_rel1_C_CB (OMA.P_mo_114427.rel4_imp_rel1 (h _ _ h_rel5_C_CB))
