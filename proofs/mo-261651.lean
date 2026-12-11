import OMAStatements.S_mo_261651

namespace OMA.S_mo_261651

open CategoryTheory CategoryTheory.Limits

private structure B4 : Type where
  fst : Bool
  snd : Bool
  deriving DecidableEq

private abbrev oo : B4 := ⟨false, false⟩
private abbrev io : B4 := ⟨true, false⟩
private abbrev oi : B4 := ⟨false, true⟩
private abbrev ii : B4 := ⟨true, true⟩

private instance : PartialOrder B4 where
  le x y := (x.fst ≤ y.fst) ∧ (x.snd ≤ y.snd)
  le_refl x := ⟨le_rfl, le_rfl⟩
  le_trans _ _ _ h1 h2 := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
  le_antisymm x y h1 h2 := by
    cases x; cases y
    congr 1
    · exact le_antisymm h1.1 h2.1
    · exact le_antisymm h1.2 h2.2

private instance : DecidableRel (α := B4) (· ≤ ·) :=
  fun x y => inferInstanceAs (Decidable ((x.fst ≤ y.fst) ∧ (x.snd ≤ y.snd)))

private instance : SmallCategory B4 := Preorder.smallCategory B4

private def allB4 : List B4 := [oo, io, oi, ii]

private lemma b4_cases (x : B4) : x = oo ∨ x = io ∨ x = oi ∨ x = ii := by
  rcases x with ⟨_ | _, _ | _⟩ <;> simp

private lemma decidable_check1 (P : B4 → Bool)
    (h : allB4.all P = true) : ∀ x : B4, P x = true := by
  intro x
  have hx : x ∈ allB4 := by rcases b4_cases x with rfl | rfl | rfl | rfl <;> simp [allB4]
  exact List.all_eq_true.mp h x hx

private lemma decidable_check2 (P : B4 → B4 → Bool)
    (h : allB4.all (fun x => allB4.all (fun y => P x y)) = true) : ∀ x y : B4, P x y = true := by
  intro x y
  have hx : x ∈ allB4 := by rcases b4_cases x with rfl | rfl | rfl | rfl <;> simp [allB4]
  have hy : y ∈ allB4 := by rcases b4_cases y with rfl | rfl | rfl | rfl <;> simp [allB4]
  exact List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy

private lemma decidable_check3 (P : B4 → B4 → B4 → Bool)
    (h : allB4.all (fun x => allB4.all (fun y => allB4.all (fun z => P x y z))) = true) :
    ∀ x y z : B4, P x y z = true := by
  intro x y z
  have hx : x ∈ allB4 := by rcases b4_cases x with rfl | rfl | rfl | rfl <;> simp [allB4]
  have hy : y ∈ allB4 := by rcases b4_cases y with rfl | rfl | rfl | rfl <;> simp [allB4]
  have hz : z ∈ allB4 := by rcases b4_cases z with rfl | rfl | rfl | rfl <;> simp [allB4]
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy) z hz

private lemma decidable_check4 (P : B4 → B4 → B4 → B4 → Bool)
    (h : allB4.all (fun x => allB4.all (fun y => allB4.all (fun a => allB4.all (fun b => P x y a b)))) = true) :
    ∀ x y a b : B4, P x y a b = true := by
  intro x y a b
  have hx : x ∈ allB4 := by rcases b4_cases x with rfl | rfl | rfl | rfl <;> simp [allB4]
  have hy : y ∈ allB4 := by rcases b4_cases y with rfl | rfl | rfl | rfl <;> simp [allB4]
  have ha : a ∈ allB4 := by rcases b4_cases a with rfl | rfl | rfl | rfl <;> simp [allB4]
  have hb : b ∈ allB4 := by rcases b4_cases b with rfl | rfl | rfl | rfl <;> simp [allB4]
  exact List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp h x hx) y hy) a ha) b hb

private def infB4 (x y : B4) : B4 := ⟨x.fst && y.fst, x.snd && y.snd⟩
private def supB4 (x y : B4) : B4 := ⟨x.fst || y.fst, x.snd || y.snd⟩

private lemma infB4_le_left (x y : B4) : infB4 x y ≤ x := by
  simpa using decidable_check2 (fun a b => decide (infB4 a b ≤ a)) (by decide) x y

private lemma infB4_le_right (x y : B4) : infB4 x y ≤ y := by
  simpa using decidable_check2 (fun a b => decide (infB4 a b ≤ b)) (by decide) x y

private lemma le_infB4 {z x y : B4} (hx : z ≤ x) (hy : z ≤ y) : z ≤ infB4 x y := by
  have hk := decidable_check3
    (fun c a b => !(decide (c ≤ a) && decide (c ≤ b)) || decide (c ≤ infB4 a b)) (by decide) z x y
  simp_all

private lemma le_supB4_left (x y : B4) : x ≤ supB4 x y := by
  simpa using decidable_check2 (fun a b => decide (a ≤ supB4 a b)) (by decide) x y

private lemma le_supB4_right (x y : B4) : y ≤ supB4 x y := by
  simpa using decidable_check2 (fun a b => decide (b ≤ supB4 a b)) (by decide) x y

private lemma supB4_le {x y z : B4} (hx : x ≤ z) (hy : y ≤ z) : supB4 x y ≤ z := by
  have hk := decidable_check3
    (fun a b c => !(decide (a ≤ c) && decide (b ≤ c)) || decide (supB4 a b ≤ c)) (by decide) x y z
  simp_all

private lemma b4_le_ii (x : B4) : x ≤ ii := by
  simpa using decidable_check1 (fun a => decide (a ≤ ii)) (by decide) x

private lemma oo_le_b4 (x : B4) : oo ≤ x := by
  simpa using decidable_check1 (fun a => decide (oo ≤ a)) (by decide) x

private lemma eq_of_iso_B4 {x y : B4} (f : x ⟶ y) (g : y ⟶ x) : x = y :=
  le_antisymm (leOfHom f) (leOfHom g)

private def b4_isTerminal_ii : IsTerminal ii :=
  IsTerminal.ofUniqueHom (fun x => homOfLE (b4_le_ii x)) fun _ _ => Subsingleton.elim _ _

private def b4_isInitial_oo : IsInitial oo :=
  IsInitial.ofUniqueHom (fun x => homOfLE (oo_le_b4 x)) fun _ _ => Subsingleton.elim _ _

private lemma b4_isPullback_inf {x y z : B4} (f : x ⟶ z) (g : y ⟶ z) :
    IsPullback (homOfLE (infB4_le_left x y)) (homOfLE (infB4_le_right x y)) f g := by
  refine IsPullback.mk ⟨Subsingleton.elim _ _⟩ ⟨?_⟩
  exact IsLimit.mk
    (fun s => homOfLE (le_infB4 (leOfHom (PullbackCone.fst s)) (leOfHom (PullbackCone.snd s))))
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)

private lemma b4_isPushout_sup {x y z : B4} (f : x ⟶ y) (g : x ⟶ z) :
    IsPushout f g (homOfLE (le_supB4_left y z)) (homOfLE (le_supB4_right y z)) := by
  refine IsPushout.mk ⟨Subsingleton.elim _ _⟩ ⟨?_⟩
  exact IsColimit.mk
    (fun s => homOfLE (supB4_le (leOfHom (PushoutCocone.inl s)) (leOfHom (PushoutCocone.inr s))))
    (fun _ _ => Subsingleton.elim _ _) (fun _ _ _ => Subsingleton.elim _ _)

private lemma b4_hasFiniteLimits : HasFiniteLimits B4 := by
  have hT : HasTerminal B4 := b4_isTerminal_ii.hasTerminal
  have : ∀ {X Y Z : B4} {f : X ⟶ Z} {g : Y ⟶ Z}, HasLimit (cospan f g) := fun {X Y Z} {f g} =>
    ⟨⟨⟨PullbackCone.mk (homOfLE (infB4_le_left X Y)) (homOfLE (infB4_le_right X Y))
      (Subsingleton.elim _ _), (b4_isPullback_inf f g).isLimit⟩⟩⟩
  have hP : HasPullbacks B4 := hasPullbacks_of_hasLimit_cospan B4
  exact hasFiniteLimits_of_hasTerminal_and_pullbacks

private lemma b4_hasFiniteColimits : HasFiniteColimits B4 := by
  have hI : HasInitial B4 := b4_isInitial_oo.hasInitial
  have : ∀ {X Y Z : B4} {f : X ⟶ Y} {g : X ⟶ Z}, HasColimit (span f g) := fun {X Y Z} {f g} =>
    ⟨⟨⟨PushoutCocone.mk (homOfLE (le_supB4_left Y Z)) (homOfLE (le_supB4_right Y Z))
      (Subsingleton.elim _ _), (b4_isPushout_sup f g).isColimit⟩⟩⟩
  have hPo : HasPushouts B4 := hasPushouts_of_hasColimit_span B4
  exact hasFiniteColimits_of_hasInitial_and_pushouts

private def propFromRel (P : B4 → B4 → Prop) : MorphismProperty B4 :=
  fun X Y _ => P X Y

private lemma retract_stable_of_rel (P : B4 → B4 → Prop) :
    (propFromRel P).IsStableUnderRetracts where
  of_retract r h := by
    rcases r with ⟨f_l, f_r, _⟩
    have hx : _ = _ := eq_of_iso_B4 f_l.left f_r.left
    have hy : _ = _ := eq_of_iso_B4 f_l.right f_r.right
    dsimp at hx hy
    change P _ _ at h ⊢
    rw [hx, hy]
    exact h

private lemma llp_of_bool (P Q : B4 → B4 → Bool)
    (h : ∀ x y a b : B4, x ≤ y → a ≤ b → x ≤ a → y ≤ b → P x y = true → Q a b = true → y ≤ a)
    {X Y A B : B4} (i : X ⟶ Y) (p : A ⟶ B)
    (hi : propFromRel (fun x y => P x y = true) i)
    (hp : propFromRel (fun x y => Q x y = true) p) :
    HasLiftingProperty i p := by
  refine ⟨fun {f g} _ => ?_⟩
  exact ⟨⟨{ l := homOfLE (h X Y A B (leOfHom i) (leOfHom p) (leOfHom f) (leOfHom g) hi hp) }⟩⟩

private def relWA (x y : B4) : Bool :=
  (x == y) || (x == oo && y == io) || (x == oi && y == ii)

private def relCA (x y : B4) : Bool :=
  (x == y) || (x == oo && y == oi) || (x == io && y == ii)

private def relWB (x y : B4) : Bool :=
  (x == y) || (x == oo && y == io)

private def relCB (x y : B4) : Bool :=
  !(x == oo && y == io)

private lemma relCB_refl (x : B4) : relCB x x = true := by
  simpa using decidable_check1 (fun a => relCB a a) (by decide) x

private abbrev MA : ModelCategoryData B4 where
  weakEquiv := propFromRel fun x y => relWA x y = true
  cofib := propFromRel fun x y => relCA x y = true
  fib := propFromRel fun _ _ => True
  hasFiniteLimits := b4_hasFiniteLimits
  hasFiniteColimits := b4_hasFiniteColimits
  weakEquiv_mul :=
    { id_mem := fun _ => by simp [propFromRel, relWA]
      comp_mem := fun {X Y Z} f g hf hg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWA x y && relWA y z) || relWA x z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWA X Y = true at hf
        change relWA Y Z = true at hg
        change relWA X Z = true
        simp_all }
  cofib_mul :=
    { id_mem := fun _ => by simp [propFromRel, relCA]
      comp_mem := fun {X Y Z} f g hf hg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relCA x y && relCA y z) || relCA x z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relCA X Y = true at hf
        change relCA Y Z = true at hg
        change relCA X Z = true
        simp_all }
  fib_mul := { id_mem := fun _ => trivial, comp_mem := fun _ _ _ _ => trivial }
  twoOutOfThree :=
    { comp_mem := fun {X Y Z} f g hf hg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWA x y && relWA y z) || relWA x z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWA X Y = true at hf
        change relWA Y Z = true at hg
        change relWA X Z = true
        simp_all
      of_postcomp := fun {X Y Z} f g hg hfg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWA y z && relWA x z) || relWA x y)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWA Y Z = true at hg
        change relWA X Z = true at hfg
        change relWA X Y = true
        simp_all
      of_precomp := fun {X Y Z} f g hf hfg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWA x y && relWA x z) || relWA y z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWA X Y = true at hf
        change relWA X Z = true at hfg
        change relWA Y Z = true
        simp_all }
  weakEquiv_retract := retract_stable_of_rel _
  cofib_retract := retract_stable_of_rel _
  fib_retract := retract_stable_of_rel _
  llp_cofib_trivFib := fun i p hi _ hp =>
    llp_of_bool relCA relWA (fun x y a b hxy hab hxa hyb hc hw => by
      have hk := decidable_check4 (fun x y a b =>
        !(decide (x ≤ y) && decide (a ≤ b) && decide (x ≤ a) && decide (y ≤ b) &&
          relCA x y && relWA a b) || decide (y ≤ a)) (by decide) x y a b
      simp_all) i p hi hp
  llp_trivCof_fib := fun {X Y _ _} i _ hi hwi _ => by
    have hk := decidable_check2 (fun x y => !(relCA x y && relWA x y) || decide (x = y)) (by decide) X Y
    have hca : relCA X Y = true := hi
    have hwa : relWA X Y = true := hwi
    have hxy : X = Y := by simp_all
    subst hxy
    exact ⟨fun {f _} _ => ⟨⟨{ l := f }⟩⟩⟩
  factor_cofib_trivFib := by
    intro X Y f
    by_cases h : X = oo ∧ Y = ii
    · rcases h with ⟨rfl, rfl⟩
      exact ⟨oi, homOfLE (by decide), homOfLE (by decide),
        show relCA oo oi = true by decide, trivial,
        show relWA oi ii = true by decide, Subsingleton.elim _ _⟩
    · by_cases hca : relCA X Y = true
      · exact ⟨Y, f, 𝟙 Y, hca, trivial, by simp [propFromRel, relWA], Category.comp_id f⟩
      · have hwa : relWA X Y = true := by
          have hle := leOfHom f
          rcases b4_cases X with rfl | rfl | rfl | rfl <;>
            rcases b4_cases Y with rfl | rfl | rfl | rfl <;>
            simp_all [relCA, relWA] <;> exact absurd hle (by decide)
        exact ⟨X, 𝟙 X, f, by simp [propFromRel, relCA], trivial, hwa, Category.id_comp f⟩
  factor_trivCof_fib := fun f =>
    ⟨_, 𝟙 _, f, by simp [propFromRel, relCA], by simp [propFromRel, relWA], trivial, Category.id_comp f⟩

private abbrev MB : ModelCategoryData B4 where
  weakEquiv := propFromRel fun x y => relWB x y = true
  cofib := propFromRel fun x y => relCB x y = true
  fib := propFromRel fun _ _ => True
  hasFiniteLimits := b4_hasFiniteLimits
  hasFiniteColimits := b4_hasFiniteColimits
  weakEquiv_mul :=
    { id_mem := fun _ => by simp [propFromRel, relWB]
      comp_mem := fun {X Y Z} f g hf hg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWB x y && relWB y z) || relWB x z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWB X Y = true at hf
        change relWB Y Z = true at hg
        change relWB X Z = true
        simp_all }
  cofib_mul :=
    { id_mem := fun _ => relCB_refl _
      comp_mem := fun {X Y Z} f g hf hg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relCB x y && relCB y z) || relCB x z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relCB X Y = true at hf
        change relCB Y Z = true at hg
        change relCB X Z = true
        simp_all }
  fib_mul := { id_mem := fun _ => trivial, comp_mem := fun _ _ _ _ => trivial }
  twoOutOfThree :=
    { comp_mem := fun {X Y Z} f g hf hg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWB x y && relWB y z) || relWB x z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWB X Y = true at hf
        change relWB Y Z = true at hg
        change relWB X Z = true
        simp_all
      of_postcomp := fun {X Y Z} f g hg hfg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWB y z && relWB x z) || relWB x y)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWB Y Z = true at hg
        change relWB X Z = true at hfg
        change relWB X Y = true
        simp_all
      of_precomp := fun {X Y Z} f g hf hfg => by
        have hk := decidable_check3
          (fun x y z => !(decide (x ≤ y) && decide (y ≤ z) && relWB x y && relWB x z) || relWB y z)
          (by decide) X Y Z
        have h1 : X ≤ Y := leOfHom f
        have h2 : Y ≤ Z := leOfHom g
        change relWB X Y = true at hf
        change relWB X Z = true at hfg
        change relWB Y Z = true
        simp_all }
  weakEquiv_retract := retract_stable_of_rel _
  cofib_retract := retract_stable_of_rel _
  fib_retract := retract_stable_of_rel _
  llp_cofib_trivFib := fun i p hi _ hp =>
    llp_of_bool relCB relWB (fun x y a b hxy hab hxa hyb hc hw => by
      have hk := decidable_check4 (fun x y a b =>
        !(decide (x ≤ y) && decide (a ≤ b) && decide (x ≤ a) && decide (y ≤ b) &&
          relCB x y && relWB a b) || decide (y ≤ a)) (by decide) x y a b
      simp_all) i p hi hp
  llp_trivCof_fib := fun {X Y _ _} i _ hi hwi _ => by
    have hk := decidable_check2 (fun x y => !(relCB x y && relWB x y) || decide (x = y)) (by decide) X Y
    have hcb : relCB X Y = true := hi
    have hwb : relWB X Y = true := hwi
    have hxy : X = Y := by simp_all
    subst hxy
    exact ⟨fun {f _} _ => ⟨⟨{ l := f }⟩⟩⟩
  factor_cofib_trivFib := by
    intro X Y f
    by_cases hcb : relCB X Y = true
    · exact ⟨Y, f, 𝟙 Y, hcb, trivial, by simp [propFromRel, relWB], Category.comp_id f⟩
    · have hwb : relWB X Y = true := by
        rcases b4_cases X with rfl | rfl | rfl | rfl <;>
          rcases b4_cases Y with rfl | rfl | rfl | rfl <;>
          simp_all [relCB, relWB]
      exact ⟨X, 𝟙 X, f, relCB_refl X, trivial, hwb, Category.id_comp f⟩
  factor_trivCof_fib := fun f =>
    ⟨_, 𝟙 _, f, relCB_refl _, by simp [propFromRel, relWB], trivial, Category.id_comp f⟩

private lemma b4_pushout_eq_sup {x y z w : B4} {f : x ⟶ y} {g : x ⟶ z}
    {inl : y ⟶ w} {inr : z ⟶ w} (hsq : IsPushout f g inl inr) :
    w = supB4 y z := by
  have h1 : supB4 y z ≤ w := supB4_le (leOfHom inl) (leOfHom inr)
  have h2 : w ⟶ supB4 y z := hsq.isColimit.desc
    (PushoutCocone.mk (homOfLE (le_supB4_left y z)) (homOfLE (le_supB4_right y z))
      (Subsingleton.elim _ _))
  exact le_antisymm (leOfHom h2) h1

private lemma ma_leftProper : IsLeftProper MA := by
  intro a b c d f i inl inr hi hf hsq
  have hd : d = supB4 a c := b4_pushout_eq_sup hsq
  subst hd
  have hk := decidable_check3 (fun x y z =>
    !(decide (x ≤ y) && decide (x ≤ z) && relCA x z && relWA x y) || relWA z (supB4 y z))
    (by decide) b a c
  have hf1 : b ≤ a := leOfHom f
  have hi1 : b ≤ c := leOfHom i
  have hic : relCA b c = true := hi
  have hfa : relWA b a = true := hf
  change relWA c (supB4 a c) = true
  simp_all

private lemma id_quillen : IsQuillenAdjunction MA MB (𝟭 B4) (𝟭 B4) Adjunction.id := by
  refine ⟨?_, ?_⟩
  · intro X Y i hi
    have hk := decidable_check2 (fun x y => !relCA x y || relCB x y) (by decide) X Y
    have hca : relCA X Y = true := hi
    change relCB X Y = true
    simp_all
  · intro X Y i hi hwi
    have h1 := decidable_check2 (fun x y => !(relCA x y && relWA x y) || relCB x y) (by decide) X Y
    have h2 := decidable_check2 (fun x y => !(relCA x y && relWA x y) || relWB x y) (by decide) X Y
    have hca : relCA X Y = true := hi
    have hwa : relWA X Y = true := hwi
    change relCB X Y = true ∧ relWB X Y = true
    simp_all

end OMA.S_mo_261651

open OMA.S_mo_261651 CategoryTheory CategoryTheory.Limits

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_261651.main) := by
  intro hmain
  have hf : oo ⟶ io := homOfLE (by decide)
  have hi : oo ⟶ oi := homOfLE (by decide)
  have hinl : io ⟶ supB4 io oi := homOfLE (le_supB4_left io oi)
  have hinr : oi ⟶ supB4 io oi := homOfLE (le_supB4_right io oi)
  have hco : MA.cofib hi := by
    change relCA oo oi = true
    decide
  have hhp := hmain MA MB (𝟭 B4) (𝟭 B4) Adjunction.id ma_leftProper id_quillen
    hf hi hinl hinr hco (b4_isPushout_sup hf hi)
  rcases hhp with ⟨x', y', z', q, f', g', wx, wy, wz, inl', inr', φ,
    hcx', _, _, _, hwx, hwy, hwz, _, _, hsq', _, _, hφ⟩
  have hx'_cases : x' = oo ∨ x' = io := by
    have hwx' : relWB x' io = true := hwx
    rcases b4_cases x' with rfl | rfl | rfl | rfl <;> simp_all [relWB]
  have hx'_ne_io : x' ≠ io := by
    have hcof := hcx' b4_isInitial_oo
    intro hEq
    subst hEq
    have hcof' : relCB oo io = true := hcof
    exact absurd hcof' (by decide)
  have hx' : x' = oo := hx'_cases.resolve_right hx'_ne_io
  have hz' : z' = oi := by
    have hwz' : relWB z' oi = true := hwz
    rcases b4_cases z' with rfl | rfl | rfl | rfl <;> simp_all [relWB]
  have hq : q = supB4 x' z' := b4_pushout_eq_sup hsq'
  rw [hx', hz'] at hq
  have hqoi : q = oi := by simpa [supB4] using hq
  subst hqoi
  have hφ_wb : relWB oi (supB4 io oi) = true := hφ
  exact absurd hφ_wb (by decide)
