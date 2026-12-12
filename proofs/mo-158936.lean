import OMAStatements.S_mo_158936

/-!
Subtract by taking the quotient of X × X by the diagonal.
The first axis identifies the quotient with X. This construction
takes place in the source and so can be used even for functors
to pointed sets. At the end we construct the pointwise collapse
needed for the obstruction to quotient closure.
-/

noncomputable section
open CategoryTheory CategoryTheory.Limits OMA.S_mo_158936

namespace OMA.LexDetection

universe v u w

variable {C : Type u} [Category.{v} C]

section Source
variable [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C]
  (s : Strong C)

include s

omit [HasZeroObject C] in
theorem both_zero {X Y : C} (f : X ⟶ Y)
    (hk : kernel.ι f = 0) (hc : cokernel.π f = 0) : IsIso f := by
  have : IsIso (Abelian.coimage.π f) := coequalizer.π_of_eq hk
  have : IsIso (Abelian.image.ι f) := equalizer.ι_of_eq hc
  have := s f
  rw [← Abelian.coimage_image_factorisation f]
  infer_instance

theorem normal_mono {X Y W : C} (f : X ⟶ Y) [Mono f]
    (g : W ⟶ Y) (hg : g ≫ cokernel.π f = 0) : ∃ l, l ≫ f = g := by
  have := s f
  let e := Abelian.coimage.π f ≫ Abelian.coimageImageComparison f
  have he : e ≫ kernel.ι (cokernel.π f) = f :=
    (Category.assoc _ _ _).trans (Abelian.coimage_image_factorisation f)
  refine ⟨kernel.lift _ g hg ≫ inv e, ?_⟩
  have eq : inv e ≫ f = kernel.ι (cokernel.π f) :=
    (congrArg (inv e ≫ ·) he.symm).trans (IsIso.inv_hom_id_assoc e _)
  rw [Category.assoc, eq]
  exact kernel.lift_ι _ _ _

theorem normal_epi {X Y W : C} (f : X ⟶ Y) [Epi f]
    (g : X ⟶ W) (hg : kernel.ι f ≫ g = 0) : ∃ l, f ≫ l = g := by
  have := s f
  let e := Abelian.coimageImageComparison f ≫ Abelian.image.ι f
  have he : cokernel.π (kernel.ι f) ≫ e = f := Abelian.coimage_image_factorisation f
  refine ⟨inv e ≫ cokernel.desc _ g hg, ?_⟩
  have eq : f ≫ inv e = cokernel.π (kernel.ι f) :=
    (congrArg (· ≫ inv e) he.symm).trans (by rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id])
  rw [← Category.assoc, eq]
  exact cokernel.π_desc _ _ _

variable [HasBinaryProducts C]

abbrev diag (X : C) := prod.lift (𝟙 X) (𝟙 X)
abbrev axis (X : C) := prod.lift (𝟙 X) (0 : X ⟶ X)
abbrev q (X : C) := cokernel.π (diag X)
abbrev axisMap (X : C) := axis X ≫ q X

theorem axis_iso (X : C) : IsIso (axisMap X) := by
  apply both_zero s
  · let k := kernel.ι (axisMap X)
    obtain ⟨l, hl⟩ := normal_mono s (diag X) (k ≫ axis X)
      (by rw [Category.assoc]; exact kernel.condition _)
    have h1 := congrArg (· ≫ prod.fst) hl
    have h2 := congrArg (· ≫ prod.snd) hl
    simp only [diag, axis, Category.assoc, prod.lift_fst, prod.lift_snd,
      Category.comp_id, comp_zero] at h1 h2
    exact h1.symm.trans h2
  · let c := cokernel.π (axisMap X)
    let g := q X ≫ c
    let p : X ⨯ X ⟶ X := prod.snd
    have : Epi p := epi_of_epi_fac (prod.lift_snd (𝟙 X) (𝟙 X))
    have hk : kernel.ι p ≫ g = 0 := by
      have eq : kernel.ι p ≫ prod.fst ≫ axis X = kernel.ι p := by
        apply prod.hom_ext
        · simp only [axis, Category.assoc, prod.lift_fst, Category.comp_id]
        · simp only [axis, Category.assoc, prod.lift_snd, comp_zero]
          exact (kernel.condition p).symm
      have hz : axis X ≫ g = 0 := by
        rw [show g = q X ≫ c from rfl, ← Category.assoc]
        exact cokernel.condition _
      calc
        _ = (kernel.ι p ≫ prod.fst ≫ axis X) ≫ g := congrArg (· ≫ g) eq.symm
        _ = 0 := by rw [Category.assoc, Category.assoc, hz, comp_zero, comp_zero]
    obtain ⟨l, hl⟩ := normal_epi s p g hk
    have hl0 : l = 0 := by
      calc
        l = diag X ≫ p ≫ l := by rw [← Category.assoc, show diag X ≫ p = 𝟙 X from prod.lift_snd _ _, Category.id_comp]
        _ = 0 := by rw [hl]; simp [g, q]
    apply (cancel_epi (q X)).mp
    rw [comp_zero]
    exact hl.symm.trans (by rw [hl0, comp_zero])

def subMap (s : Strong C) (X : C) : X ⨯ X ⟶ X :=
  have := axis_iso s X
  q X ≫ inv (axisMap X)

theorem sub_axis (X : C) : subMap s X ≫ axisMap X = q X := by
  have := axis_iso s X
  simp [subMap]

theorem sub_natural {X Y : C} (f : X ⟶ Y) :
    prod.map f f ≫ subMap s Y = subMap s X ≫ f := by
  have d : diag X ≫ prod.map f f = f ≫ diag Y := by
    apply prod.hom_ext <;> simp only [diag, Category.assoc, prod.map_fst, prod.map_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, prod.lift_fst, prod.lift_snd, Category.id_comp, Category.comp_id]
  have a : axis X ≫ prod.map f f = f ≫ axis Y := by
    apply prod.hom_ext <;> simp only [axis, Category.assoc, prod.map_fst, prod.map_snd, prod.lift_fst_assoc, prod.lift_snd_assoc, prod.lift_fst, prod.lift_snd, Category.id_comp, Category.comp_id, zero_comp, comp_zero]
  let t := cokernel.desc (diag X) (prod.map f f ≫ q Y) (by
    rw [← Category.assoc, d, Category.assoc]
    simp [q])
  have ht : q X ≫ t = prod.map f f ≫ q Y := cokernel.π_desc _ _ _
  have ha : axisMap X ≫ t = f ≫ axisMap Y := by
    unfold axisMap
    rw [Category.assoc, ht, ← Category.assoc, a, Category.assoc]
  have := axis_iso s Y
  apply (cancel_mono (axisMap Y)).mp
  rw [Category.assoc, sub_axis, Category.assoc, ← ha, ← Category.assoc, sub_axis, ht]

end Source

def base (A B : Pointed.{w}) : A ⟶ B :=
  ⟨fun _ => B.point, rfl⟩

theorem base_left {A B D : Pointed.{w}} (k : B ⟶ D) : base A B ≫ k = base A D := by
  apply Pointed.Hom.ext
  funext
  exact k.map_point

theorem base_right {A B D : Pointed.{w}} (k : A ⟶ B) : k ≫ base B D = base A D := rfl

def zeroNat (F G : C ⥤ Pointed.{w}) : F ⟶ G where
  app X := base (F.obj X) (G.obj X)
  naturality _ _ f := (base_right (F.map f)).trans (base_left (G.map f)).symm

theorem null_iff {F G : C ⥤ Pointed.{w}} (a : F ⟶ G) :
    Null a ↔ a = zeroNat F G := by
  constructor
  · intro h
    apply NatTrans.ext
    funext X
    exact Pointed.Hom.ext (h X)
  · rintro rfl X
    rfl

open ZeroObject

section Difference
variable [HasZeroMorphisms C] [HasZeroObject C] [HasBinaryProducts C]
  [HasKernels C] [HasCokernels C]
  {G Z : C ⥤ Pointed.{w}} [PreservesFiniteLimits Z]

omit [HasBinaryProducts C] [HasKernels C] [HasCokernels C] in
theorem preserves_base (Z : C ⥤ Pointed.{w}) [PreservesFiniteLimits Z] (X Y : C) :
    Z.map (0 : X ⟶ Y) = base _ _ := by
  have h : IsTerminal (Z.obj 0) := IsTerminal.isTerminalObj Z 0 HasZeroObject.zeroIsTerminal
  have he := h.hom_ext (Z.map (0 : X ⟶ 0)) (base _ _)
  calc
    _ = Z.map (0 : X ⟶ 0) ≫ Z.map (0 : 0 ⟶ Y) := by rw [← Z.map_comp, comp_zero]
    _ = _ := by rw [he, base_left]

def link (b c : G ⟶ Z) (X : C) : G.obj X ⟶ Z.obj (X ⨯ X) :=
  BinaryFan.IsLimit.lift (isLimitOfHasBinaryProductOfPreservesLimit Z X X)
    (b.app X) (c.app X)

omit [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C] in
theorem link_fst (b c : G ⟶ Z) (X : C) :
    link b c X ≫ Z.map prod.fst = b.app X :=
  BinaryFan.IsLimit.lift_fst (isLimitOfHasBinaryProductOfPreservesLimit Z X X) _ _

omit [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C] in
theorem link_snd (b c : G ⟶ Z) (X : C) :
    link b c X ≫ Z.map prod.snd = c.app X :=
  BinaryFan.IsLimit.lift_snd (isLimitOfHasBinaryProductOfPreservesLimit Z X X) _ _

omit [HasZeroMorphisms C] [HasZeroObject C] [HasKernels C] [HasCokernels C] in
theorem link_nat (b c : G ⟶ Z) {X Y : C} (f : X ⟶ Y) :
    G.map f ≫ link b c Y = link b c X ≫ Z.map (prod.map f f) := by
  apply BinaryFan.IsLimit.hom_ext (isLimitOfHasBinaryProductOfPreservesLimit Z Y Y)
  · change (G.map f ≫ link b c Y) ≫ Z.map prod.fst =
      (link b c X ≫ Z.map (prod.map f f)) ≫ Z.map prod.fst
    rw [Category.assoc, Category.assoc, link_fst, ← Z.map_comp, prod.map_fst,
      Z.map_comp, ← Category.assoc, link_fst, b.naturality]
  · change (G.map f ≫ link b c Y) ≫ Z.map prod.snd =
      (link b c X ≫ Z.map (prod.map f f)) ≫ Z.map prod.snd
    rw [Category.assoc, Category.assoc, link_snd, ← Z.map_comp, prod.map_snd,
      Z.map_comp, ← Category.assoc, link_snd, c.naturality]

def diff (s : Strong C) (b c : G ⟶ Z) : G ⟶ Z where
  app X := link b c X ≫ Z.map (subMap s X)
  naturality X Y f := by
    rw [← Category.assoc, link_nat, Category.assoc, Category.assoc,
        ← Z.map_comp, ← Z.map_comp, sub_natural]

/-- No group structure on pointed sets is used. The kernel test comes
from the preserved equalizer of the quotient map and zero. -/
theorem vanishes (s : Strong C) {F : C ⥤ Pointed.{w}}
    (a : F ⟶ G) (b c : G ⟶ Z) :
    a ≫ b = a ≫ c ↔ Null (a ≫ diff s b c) := by
  rw [null_iff]
  constructor
  · intro ha
    apply NatTrans.ext
    funext X
    have h : a.app X ≫ link b c X = (a.app X ≫ b.app X) ≫ Z.map (diag X) := by
      apply BinaryFan.IsLimit.hom_ext (isLimitOfHasBinaryProductOfPreservesLimit Z X X)
      · change (a.app X ≫ link b c X) ≫ Z.map prod.fst =
          ((a.app X ≫ b.app X) ≫ Z.map (diag X)) ≫ Z.map prod.fst
        rw [Category.assoc, link_fst, Category.assoc, ← Z.map_comp,
            show diag X ≫ prod.fst = 𝟙 X from prod.lift_fst _ _, Z.map_id, Category.comp_id]
      · change (a.app X ≫ link b c X) ≫ Z.map prod.snd =
          ((a.app X ≫ b.app X) ≫ Z.map (diag X)) ≫ Z.map prod.snd
        rw [Category.assoc, link_snd, Category.assoc, ← Z.map_comp,
            show diag X ≫ prod.snd = 𝟙 X from prod.lift_snd _ _, Z.map_id, Category.comp_id]
        exact (congrArg (fun u : F ⟶ Z => u.app X) ha).symm
    have dz : diag X ≫ subMap s X = 0 := by
      have := axis_iso s X
      apply (cancel_mono (axisMap X)).mp
      rw [Category.assoc, sub_axis, zero_comp]
      exact cokernel.condition _
    change a.app X ≫ link b c X ≫ Z.map (subMap s X) = base _ _
    rw [← Category.assoc, h, Category.assoc, ← Z.map_comp, dz, preserves_base, base_right]
  · intro ha
    apply NatTrans.ext
    funext X
    let k := a.app X ≫ link b c X
    have hz : k ≫ Z.map (q X) = k ≫ Z.map (0 : X ⨯ X ⟶ cokernel (diag X)) := by
      have h : k ≫ Z.map (subMap s X) = base _ _ := by
        unfold k
        rw [Category.assoc]
        exact congrArg (fun u : F ⟶ Z => u.app X) ha
      rw [← sub_axis s X, Z.map_comp, ← Category.assoc, h, base_left,
        preserves_base, base_right]
    obtain ⟨l, hl⟩ := Fork.IsLimit.lift'
      (isLimitOfHasEqualizerOfPreservesLimit Z (q X) 0) k hz
    change _ ⟶ Z.obj (kernel (q X)) at l
    change l ≫ Z.map (kernel.ι (q X)) = k at hl
    obtain ⟨t, ht⟩ := normal_mono s (diag X) (kernel.ι (q X)) (kernel.condition _)
    have eq : kernel.ι (q X) ≫ prod.fst = kernel.ι (q X) ≫ prod.snd := by
      rw [← ht, Category.assoc, Category.assoc,
        show diag X ≫ prod.fst = 𝟙 X from prod.lift_fst _ _,
        show diag X ≫ prod.snd = 𝟙 X from prod.lift_snd _ _]
    change a.app X ≫ b.app X = a.app X ≫ c.app X
    rw [← link_fst b c X, ← link_snd b c X, ← Category.assoc, ← Category.assoc]
    change k ≫ Z.map prod.fst = k ≫ Z.map prod.snd
    rw [← hl, Category.assoc, Category.assoc, ← Z.map_comp, ← Z.map_comp, eq]

end Difference

theorem null_post {F G Z : C ⥤ Pointed.{w}} {a : F ⟶ G}
    (h : Null a) (b : G ⟶ Z) : Null (a ≫ b) := by
  rw [null_iff] at h ⊢
  rw [h]
  apply NatTrans.ext
  funext X
  exact base_left (b.app X)

theorem sep_lex (Z : C ⥤ Pointed.{w}) (h : PreservesFiniteLimits Z) : Separated Z :=
  fun _ _ k => k Z h (𝟙 Z)

theorem forward {F G : C ⥤ Pointed.{w}} {a : F ⟶ G} (ha : LexEpi a)
    (M : C ⥤ Pointed.{w}) (hm : Separated M) (b : G ⟶ M)
    (hb : Null (a ≫ b)) : Null b := by
  intro X
  funext x
  apply hm
  intro Z hz c
  have h := null_post hb c
  rw [Category.assoc, null_iff] at h
  have e : a ≫ (b ≫ c) = a ≫ zeroNat G Z := by
    rw [h]
    rfl
  exact congrFun ((null_iff _).mpr (ha Z hz _ _ e) X) x

theorem separate [HasZeroMorphisms C] [HasZeroObject C] [HasBinaryProducts C]
    [HasKernels C] [HasCokernels C] (s : Strong C) :
    Test (fun Z : C ⥤ Pointed.{w} => Separated Z) := by
  refine ⟨sep_lex, ?_⟩
  intro F G _ _ a
  refine ⟨fun h => forward h, ?_⟩
  intro h Z hz b c he
  have hd := h Z (sep_lex Z hz) (diff s b c) ((vanishes s a b c).mp he)
  have eq := (vanishes s (𝟙 G) b c).mpr (by rw [Category.id_comp]; exact hd)
  simpa only [Category.id_comp] using eq

section Collapse
variable {F G : C ⥤ Pointed.{w}} (a : F ⟶ G)

def rel (X : C) : Setoid (G.obj X) where
  r x y := x = y ∨ x ∈ Set.range (a.app X).toFun ∧ y ∈ Set.range (a.app X).toFun
  iseqv := by
    refine ⟨fun x => Or.inl rfl, ?_, ?_⟩
    · rintro x y (rfl | h)
      · exact Or.inl rfl
      · exact Or.inr h.symm
    · rintro x y z (rfl | h) i
      · exact i
      rcases i with rfl | i
      · exact Or.inr h
      · exact Or.inr ⟨h.1, i.2⟩

theorem carry {X Y : C} (f : X ⟶ Y) (x : G.obj X)
    (hx : x ∈ Set.range (a.app X).toFun) :
    (G.map f).toFun x ∈ Set.range (a.app Y).toFun := by
  obtain ⟨t, rfl⟩ := hx
  exact ⟨(F.map f).toFun t, congrArg (fun p : F.obj X ⟶ G.obj Y => p.toFun t) (a.naturality f)⟩

def moveQ {X Y : C} (f : X ⟶ Y) : Quotient (rel a X) → Quotient (rel a Y) :=
  Quotient.map (G.map f).toFun (by
    rintro x y (rfl | h)
    · exact Or.inl rfl
    · exact Or.inr ⟨carry a f x h.1, carry a f y h.2⟩)

def collapse : C ⥤ Pointed.{w} where
  obj X := Pointed.of (Quotient.mk (rel a X) (G.obj X).point)
  map f := ⟨moveQ a f, congrArg (Quotient.mk _) (G.map f).map_point⟩
  map_id X := by
    apply Pointed.Hom.ext
    funext x
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk (rel a X))
      (congrArg (fun p : G.obj X ⟶ G.obj X => p.toFun z) (G.map_id X))
  map_comp {X Y W} f g := by
    apply Pointed.Hom.ext
    funext x
    obtain ⟨z, rfl⟩ := Quotient.exists_rep x
    exact congrArg (Quotient.mk (rel a W))
      (congrArg (fun p : G.obj X ⟶ G.obj W => p.toFun z) (G.map_comp f g))

def out : G ⟶ collapse a where
  app X := ⟨Quotient.mk (rel a X), rfl⟩
  naturality _ _ _ := rfl

theorem out_onto : Onto (out a) := fun _ x => Quotient.exists_rep x

theorem has_point (X : C) : (G.obj X).point ∈ Set.range (a.app X).toFun :=
  ⟨(F.obj X).point, (a.app X).map_point⟩

theorem out_null : Null (a ≫ out a) := by
  intro X
  funext x
  apply Quotient.sound
  exact Or.inr ⟨⟨x, rfl⟩, has_point a X⟩

theorem out_detect (h : Null (out a)) : Onto a := by
  intro X x
  have hq : Quotient.mk (rel a X) x = Quotient.mk (rel a X) (G.obj X).point :=
    congrFun (h X) x
  rcases Quotient.exact hq with e | e
  · rw [e]
    exact has_point a X
  · exact e.1

end Collapse

theorem necessary {M : (C ⥤ Pointed.{w}) → Prop} (h : Test M) (hq : QuotClosed M)
    (F G : C ⥤ Pointed.{w}) (hf : PreservesFiniteLimits F) (hg : PreservesFiniteLimits G)
    (a : F ⟶ G) (ha : LexEpi a) : Onto a :=
  out_detect a ((h.2 F G hf hg a).mp ha _ (hq _ _ (h.1 G hg) _ (out_onto a)) _ (out_null a))

theorem sufficient (h : ∀ (F G : C ⥤ Pointed.{w}), PreservesFiniteLimits F →
    PreservesFiniteLimits G → ∀ a : F ⟶ G, LexEpi a → Onto a) :
    Test (fun _ : C ⥤ Pointed.{w} => True) := by
  refine ⟨fun _ _ => trivial, ?_⟩
  intro F G hf hg a
  constructor
  · intro ha Z _ b hb X
    funext x
    obtain ⟨y, rfl⟩ := h F G hf hg a ha X x
    exact congrFun (hb X) y
  · intro ha Z _ b c eq
    have ho := out_detect a (ha _ trivial _ (out_null a))
    apply NatTrans.ext
    funext X
    apply Pointed.Hom.ext
    funext x
    obtain ⟨y, rfl⟩ := ho X x
    exact congrArg (fun p : F ⟶ Z => (p.app X).toFun y) eq

end OMA.LexDetection
open OMA.LexDetection

theorem OMA.solution : type_of% @OMA.S_mo_158936.main := by
  refine ⟨fun _ _ _ _ _ _ _ s => separate s, ?_⟩
  intro A _
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · rintro ⟨M, h, hq⟩
    exact necessary h hq
  · intro h
    exact ⟨_, sufficient h, fun _ _ _ _ _ => trivial⟩
  · rintro ⟨M, h, hq⟩
    exact sufficient (necessary h hq)

end
