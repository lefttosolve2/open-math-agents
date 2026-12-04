import OMAStatements.S_mo_350307

namespace OMA.X_mo_350307
open CategoryTheory CategoryTheory.Limits

abbrev G := Multiplicative (ZMod 2)
abbrev C := SingleObj G ⥤ Type

/-- the action of a group element -/
def act (F : C) (g : G) (x : F.obj (SingleObj.star G)) : F.obj (SingleObj.star G) :=
  F.map (X := SingleObj.star G) (Y := SingleObj.star G) g x

lemma act_mul (F : C) (g h : G) (x : F.obj (SingleObj.star G)) :
    act F (g * h) x = act F g (act F h x) := by
  unfold act
  rw [← SingleObj.comp_as_mul, F.map_comp]
  rfl

lemma act_one (F : C) (x : F.obj (SingleObj.star G)) : act F 1 x = x := by
  unfold act
  rw [← SingleObj.id_as_one, F.map_id]
  rfl

def Fixed (F : C) (x : F.obj (SingleObj.star G)) : Prop := ∀ g : G, act F g x = x

lemma fixed_act (F : C) (g : G) (x : F.obj (SingleObj.star G)) :
    Fixed F (act F g x) ↔ Fixed F x := by
  constructor
  · intro h k
    have e1 : x = act F g⁻¹ (act F g x) := by rw [← act_mul, inv_mul_cancel, act_one]
    rw [e1, ← act_mul, ← act_mul, show k * g⁻¹ = g⁻¹ * k by exact mul_comm _ _, act_mul, act_mul,
      h k]
  · intro h k
    rw [h g, h k]

lemma app_act {F F' : C} (φ : F ⟶ F') (g : G) (x : F.obj (SingleObj.star G)) :
    φ.app _ (act F g x) = act F' g (φ.app _ x) := by
  unfold act
  exact NatTrans.naturality_apply φ (X := SingleObj.star G) (Y := SingleObj.star G) g x

lemma fixed_app {F F' : C} (φ : F ⟶ F') (x : F.obj (SingleObj.star G)) (h : Fixed F x) :
    Fixed F' (φ.app _ x) := by
  intro g
  rw [← app_act, h g]

open Classical in
noncomputable def mark {F F' : C} (φ : F ⟶ F') (x : F.obj (SingleObj.star G)) (b : Bool) : Bool :=
  if ¬ Fixed F x ∧ Fixed F' (φ.app _ x) then false else b

def Tobj (F : C) : C where
  obj X := F.obj X × Bool
  map g := TypeCat.ofHom (fun (p : F.obj _ × Bool) => (F.map g p.1, p.2))
  map_id X := by ext p <;> simp
  map_comp f g := by ext p <;> simp

lemma Tobj_act (F : C) (g : G) (p : F.obj (SingleObj.star G) × Bool) :
    act (Tobj F) g p = (act F g p.1, p.2) := rfl

lemma fixed_T (F : C) (p : F.obj (SingleObj.star G) × Bool) : Fixed (Tobj F) p ↔ Fixed F p.1 := by
  unfold Fixed
  exact forall_congr' (fun g => by
    rw [Tobj_act]; exact ⟨fun h => congrArg Prod.fst h, fun h => Prod.ext h rfl⟩)

noncomputable def Tmap {F F' : C} (φ : F ⟶ F') : Tobj F ⟶ Tobj F' where
  app X := TypeCat.ofHom (fun (p : F.obj X × Bool) => (φ.app X p.1, mark φ p.1 p.2))
  naturality X Y g := by
    apply ConcreteCategory.hom_ext
    intro p
    change (φ.app _ (act F g p.1), mark φ (act F g p.1) p.2) = (act F' g (φ.app _ p.1), mark φ p.1 p.2)
    rw [app_act]
    unfold mark
    rw [fixed_act, app_act, fixed_act]


lemma nt_ext {F F' : C} {α β : F ⟶ F'}
    (h : ∀ p : F.obj (SingleObj.star G), α.app _ p = β.app _ p) : α = β :=
  NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ (fun p => h p))

lemma Tmap_apply {F F' : C} (φ : F ⟶ F') (p : F.obj (SingleObj.star G) × Bool) :
    (Tmap φ).app _ p = (φ.app _ p.1, mark φ p.1 p.2) := rfl

lemma mark_pos {F F' : C} (φ : F ⟶ F') (x : F.obj (SingleObj.star G)) (b : Bool)
    (h : ¬ Fixed F x ∧ Fixed F' (φ.app _ x)) : mark φ x b = false := by
  unfold mark; rw [if_pos h]

lemma mark_neg {F F' : C} (φ : F ⟶ F') (x : F.obj (SingleObj.star G)) (b : Bool)
    (h : ¬ (¬ Fixed F x ∧ Fixed F' (φ.app _ x))) : mark φ x b = b := by
  unfold mark; rw [if_neg h]

open Classical in
lemma mark_T {F F' : C} (φ : F ⟶ F') (p : F.obj (SingleObj.star G) × Bool) (b : Bool) :
    mark (Tmap φ) p b = mark φ p.1 b := by
  unfold mark
  change (if ¬Fixed (Tobj F) p ∧ Fixed (Tobj F') (φ.app _ p.1, mark φ p.1 p.2) then false else b) = _
  rw [fixed_T, fixed_T]

noncomputable def Tfun : C ⥤ C where
  obj := Tobj
  map := Tmap
  map_id F := by
    apply nt_ext
    intro p
    change (p.1, mark (𝟙 F) p.1 p.2) = p
    rw [mark_neg]
    · rfl
    · intro h; exact h.1 h.2
  map_comp {F F' F''} φ ψ := by
    apply nt_ext
    intro p
    obtain ⟨x, b⟩ := p
    change (ψ.app _ (φ.app _ x), mark (φ ≫ ψ) x b) =
      (ψ.app _ (φ.app _ x), mark ψ (φ.app _ x) (mark φ x b))
    by_cases h1 : Fixed F x
    · have h2 := fixed_app φ x h1
      rw [mark_neg (φ ≫ ψ) x b (fun h => h.1 h1), mark_neg φ x b (fun h => h.1 h1),
        mark_neg ψ _ b (fun h => h.1 h2)]
    · by_cases h2 : Fixed F' (φ.app _ x)
      · have h3 := fixed_app ψ _ h2
        rw [mark_pos (φ ≫ ψ) x b ⟨h1, h3⟩, mark_pos φ x b ⟨h1, h2⟩, mark_neg ψ _ false (fun h => h.1 h2)]
      · by_cases h3 : Fixed F'' (ψ.app _ (φ.app _ x))
        · rw [mark_pos (φ ≫ ψ) x b ⟨h1, h3⟩, mark_neg φ x b (fun h => h2 h.2), mark_pos ψ _ b ⟨h2, h3⟩]
        · rw [mark_neg (φ ≫ ψ) x b (fun h => h3 h.2), mark_neg φ x b (fun h => h2 h.2),
            mark_neg ψ _ b (fun h => h3 h.2)]

noncomputable def etaApp (F : C) : F ⟶ Tobj F where
  app X := TypeCat.ofHom (fun (x : F.obj X) => (x, false))
  naturality X Y g := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

noncomputable def eta : 𝟭 C ⟶ Tfun where
  app F := etaApp F
  naturality F F' φ := by
    apply nt_ext
    intro x
    change (φ.app _ x, false) = (φ.app _ x, mark φ x false)
    unfold mark
    split_ifs <;> rfl

noncomputable def muApp (F : C) : Tobj (Tobj F) ⟶ Tobj F where
  app X := TypeCat.ofHom (fun (q : (F.obj X × Bool) × Bool) => (q.1.1, q.1.2 || q.2))
  naturality X Y g := by
    apply ConcreteCategory.hom_ext
    intro p
    rfl

noncomputable def mu : Tfun ⋙ Tfun ⟶ Tfun where
  app F := muApp F
  naturality F F' φ := by
    apply nt_ext
    intro q
    obtain ⟨⟨x, s⟩, t⟩ := q
    change (φ.app _ x, mark φ x s || mark (Tmap φ) (x, s) t) = (φ.app _ x, mark φ x (s || t))
    rw [mark_T]
    unfold mark
    split_ifs <;> simp

noncomputable def TT : Monad C where
  toFunctor := Tfun
  η := eta
  μ := mu
  assoc F := by
    apply nt_ext
    intro q
    obtain ⟨⟨⟨x, s⟩, t⟩, u⟩ := q
    change (x, (s || t) || mark (muApp F) ((x, s), t) u) = (x, s || (t || u))
    have hm : mark (muApp F) ((x, s), t) u = u := by
      apply mark_neg
      intro h
      apply h.1
      have h2 := h.2
      erw [fixed_T] at h2 ⊢
      erw [fixed_T]
      exact h2
    rw [hm]
    simp [Bool.or_assoc]
  left_unit F := by
    apply nt_ext
    intro q
    obtain ⟨x, s⟩ := q
    change (x, s || false) = (x, s)
    simp
  right_unit F := by
    apply nt_ext
    intro q
    obtain ⟨x, s⟩ := q
    change (x, false || mark (etaApp F) x s) = (x, s)
    rw [mark_neg]
    · simp
    · intro h; exact h.1 ((fixed_T F (x, false)).1 h.2)


lemma inj_of_mono {F F' : C} (φ : F ⟶ F') [hφ : Mono φ] :
    Function.Injective (φ.app (SingleObj.star G)) := by
  rw [NatTrans.mono_iff_mono_app] at hφ
  exact (mono_iff_injective _).1 (hφ _)

lemma mono_of_inj {F F' : C} (φ : F ⟶ F') (h : Function.Injective (φ.app (SingleObj.star G))) :
    Mono φ := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  exact (mono_iff_injective _).2 h

lemma mark_inj {F F' : C} (φ : F ⟶ F') (h : Function.Injective (φ.app (SingleObj.star G)))
    (x : F.obj (SingleObj.star G)) (b : Bool) : mark φ x b = b := by
  apply mark_neg
  rintro ⟨h1, h2⟩
  apply h1
  intro g
  apply h
  rw [app_act, h2 g]

def toG {X Y : SingleObj G} (g : X ⟶ Y) : G := g

def regular : C where
  obj _ := G
  map g := TypeCat.ofHom (fun h : G => toG g * h)
  map_id X := by
    apply ConcreteCategory.hom_ext
    intro h
    change toG (𝟙 X) * h = h
    unfold toG
    rw [SingleObj.id_as_one, one_mul]
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro h
    change toG (f ≫ g) * h = toG g * (toG f * h)
    unfold toG
    rw [SingleObj.comp_as_mul, mul_assoc]

def one : C where
  obj _ := PUnit
  map _ := 𝟙 _

def toOne : regular ⟶ one where
  app _ := TypeCat.ofHom (fun _ => PUnit.unit)

lemma not_fixed_regular (x : G) : ¬ Fixed regular x := by
  intro h
  have h1 := h (Multiplicative.ofAdd (1 : ZMod 2))
  change Multiplicative.ofAdd (1 : ZMod 2) * x = x at h1
  have h2 : Multiplicative.ofAdd (1 : ZMod 2) = 1 := by
    have := congrArg (fun y => y * x⁻¹) h1
    simp at this
  exact absurd h2 (by decide)

lemma fixed_one (u : one.obj (SingleObj.star G)) : Fixed one u := fun _ => rfl

lemma mark_false {F F' : C} (φ : F ⟶ F') (x : F.obj (SingleObj.star G)) : mark φ x false = false := by
  unfold mark; split_ifs <;> rfl

theorem main' : ∃ (C' : Type 1) (category : Category.{0} C'),
      letI := category
      HasLimits C' ∧ HasColimits C' ∧
      ∃ T : CategoryTheory.Monad C',
        (∀ a : C', Mono (T.η.app a)) ∧
        T.toFunctor.PreservesMonomorphisms ∧
        T.toFunctor.ReflectsMonomorphisms ∧
        ∃ (a b : C') (f : a ⟶ b),
          (∃ h : T.obj a ⟶ b, h ≫ T.η.app b = T.map f) ∧
          ¬ ∃ c : C', IsIso (T.η.app c) ∧
            ∃ (g : a ⟶ c) (k : c ⟶ b), g ≫ k = f := by
  refine ⟨C, inferInstance, inferInstance, inferInstance, TT, ?_, ?_, ?_, regular, one, toOne, ?_, ?_⟩
  · intro F
    apply mono_of_inj
    intro x y hxy
    exact congrArg Prod.fst hxy
  · refine ⟨fun {F F'} φ hφ => ?_⟩
    have hi := inj_of_mono φ
    apply mono_of_inj
    rintro ⟨x, b⟩ ⟨y, b'⟩ hxy
    change (φ.app _ x, mark φ x b) = (φ.app _ y, mark φ y b') at hxy
    rw [mark_inj φ hi, mark_inj φ hi] at hxy
    have e1 : x = y := hi (congrArg Prod.fst hxy)
    have e2 : b = b' := congrArg Prod.snd hxy
    subst e1; subst e2; rfl
  · refine ⟨fun {F F'} φ hφ => ?_⟩
    have hi := inj_of_mono (TT.map φ)
    apply mono_of_inj
    intro x y hxy
    have : (TT.map φ).app _ (x, false) = (TT.map φ).app _ (y, false) := by
      change (φ.app _ x, mark φ x false) = (φ.app _ y, mark φ y false)
      rw [mark_false, mark_false, hxy]
    exact congrArg Prod.fst (hi this)
  · refine ⟨{ app := fun _ => TypeCat.ofHom (fun _ => PUnit.unit) }, ?_⟩
    apply nt_ext
    rintro ⟨x, b⟩
    change (PUnit.unit, false) = (PUnit.unit, mark toOne x b)
    rw [mark_pos toOne x b ⟨not_fixed_regular x, fixed_one _⟩]
  · rintro ⟨c, hiso, g, k, -⟩
    let y : (TT.obj c).obj (SingleObj.star G) := ((g.app _ (1 : G) : c.obj (SingleObj.star G)), true)
    have h1 : (TT.η.app c).app _ ((inv (TT.η.app c)).app _ y) = y := by
      simp
    have h2 : false = true := congrArg Prod.snd h1
    exact Bool.false_ne_true h2

end OMA.X_mo_350307

theorem OMA.solution : type_of% @OMA.S_mo_350307.main := by
  exact OMA.X_mo_350307.main'
