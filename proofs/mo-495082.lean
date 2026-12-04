import OMAStatements.S_mo_495082

open CategoryTheory CategoryTheory.Limits CategoryTheory.Preadditive
open scoped ZeroObject
namespace OMA.S_mo_495082

variable {C : Type*} [Category C] [Preadditive C]
variable {E : ObjectProperty (ShortComplex C)} {W : MorphismProperty C}

lemma oma_cok {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} {w : i ≫ p = 0}
    (hE : IsQuillenExactStructure E) (hi : inflations E i)
    (hp : IsColimit (CokernelCofork.ofπ p w)) : E (ShortComplex.mk i p w) := by
  rcases hi with ⟨Q,q,wq,hq⟩
  obtain ⟨hq'⟩ := (hE.2.1 _ hq).2
  let e := hq'.coconePointUniqueUpToIso hp
  have := hE.1
  apply E.prop_of_iso (hX := hq)
  refine ShortComplex.isoMk (Iso.refl _) (Iso.refl _) e (by simp) ?_
  change 𝟙 _ ≫ p = q ≫ e.hom
  simpa [e] using (IsColimit.comp_coconePointUniqueUpToIso_hom hq' hp WalkingParallelPair.one).symm

lemma oma_ker {X Y Z : C} {i : X ⟶ Y} {p : Y ⟶ Z} {w : i ≫ p = 0}
    (hE : IsQuillenExactStructure E) (hp : deflations E p)
    (hi : IsLimit (KernelFork.ofι i w)) : E (ShortComplex.mk i p w) := by
  rcases hp with ⟨Q,q,wq,hq⟩
  obtain ⟨hq'⟩ := (hE.2.1 _ hq).1
  let e := hq'.conePointUniqueUpToIso hi
  have := hE.1
  apply E.prop_of_iso (hX := hq)
  refine ShortComplex.isoMk e (Iso.refl _) (Iso.refl _) ?_ (by simp)
  change e.hom ≫ i = q ≫ 𝟙 _
  simpa [e] using (IsLimit.conePointUniqueUpToIso_hom_comp hq' hi WalkingParallelPair.zero)

lemma oma_cok_po {A B X Y Z : C} {i : A ⟶ B} {a : A ⟶ X} {b : B ⟶ Y} {j : X ⟶ Y}
    {p : B ⟶ Z} {r : Y ⟶ Z} {w : i ≫ p = 0} {v : j ≫ r = 0}
    (h : IsPushout i a b j) (hp : IsColimit (CokernelCofork.ofπ p w)) (hr : b ≫ r = p) :
    Nonempty (IsColimit (CokernelCofork.ofπ r v)) := by
  have hepi : Epi r := ⟨fun u v' huv => Cofork.IsColimit.hom_ext hp (by simpa [← hr, Category.assoc] using congrArg (fun z => b ≫ z) huv)⟩
  refine ⟨CokernelCofork.IsColimit.ofπ' r v (fun k hk => ?_)⟩
  have hw : i ≫ b ≫ k = 0 := by rw [← Category.assoc, h.w, Category.assoc, hk, comp_zero]
  obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hp (b ≫ k) hw
  change p ≫ l = b ≫ k at hl
  refine ⟨l, h.hom_ext ?_ ?_⟩
  · simpa [← Category.assoc, hr] using hl
  · simp [← Category.assoc, v, hk]

lemma oma_po_of_cok {A B B' X Y : C} {i : A ⟶ B} {j : A ⟶ B'}
    {p : B ⟶ X} {q : B' ⟶ Y} {b : B ⟶ B'} {c : X ⟶ Y}
    {w : i ≫ p = 0} {v : j ≫ q = 0}
    (hp : IsColimit (CokernelCofork.ofπ p w)) (hq : IsColimit (CokernelCofork.ofπ q v))
    (hb : i ≫ b = j) (hc : b ≫ q = p ≫ c) : IsPushout b p q c := by
  apply IsPushout.mk' hc
  · intro T u v' h₁ h₂
    exact Cofork.IsColimit.hom_ext hq h₁
  · intro T u t hut
    have hju : j ≫ u = 0 := by rw [← hb, Category.assoc, hut, ← Category.assoc, w, zero_comp]
    obtain ⟨l, hl⟩ := CokernelCofork.IsColimit.desc' hq u hju
    change q ≫ l = u at hl
    refine ⟨l, hl, Cofork.IsColimit.hom_ext hp ?_⟩
    calc
      p ≫ c ≫ l = b ≫ q ≫ l := by rw [← Category.assoc, ← Category.assoc, hc]
      _ = p ≫ t := by rw [hl, hut]

lemma oma_pb_ker {A B B' X Y : C} {i : A ⟶ B} {j : A ⟶ B'}
    {p : B ⟶ X} {q : B' ⟶ Y} {b : B ⟶ B'} {c : X ⟶ Y}
    {w : i ≫ p = 0} {v : j ≫ q = 0}
    (hE : IsQuillenExactStructure E) (hD : deflations E p)
    (hi : IsLimit (KernelFork.ofι i w)) (hj : IsLimit (KernelFork.ofι j v))
    (hb : i ≫ b = j) (hc : b ≫ q = p ≫ c) : IsPullback b p q c := by
  have hjm : Mono j := ⟨fun _ _ h => Fork.IsLimit.hom_ext hj h⟩
  have hzero : ∀ {T : C} (x : T ⟶ B), x ≫ b = 0 → x ≫ p = 0 → x = 0 := by
    intro T x hxb hxp
    obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hi x hxp
    change l ≫ i = x at hl
    have hlj : l ≫ j = 0 := by rw [← hb, ← Category.assoc, hl, hxb]
    have hz : l = 0 := (cancel_mono j).mp (by simpa using hlj)
    simp [← hl, hz]
  have huniq : ∀ {T : C} (x y : T ⟶ B), x ≫ b = y ≫ b → x ≫ p = y ≫ p → x = y := by
    intro T x y h₁ h₂
    apply sub_eq_zero.mp
    exact hzero _ (by simp [sub_comp, h₁]) (by simp [sub_comp, h₂])
  apply IsPullback.mk' hc (fun {_ _ _} => huniq _ _)
  intro T u t hut
  have := hE.2.2.2.2.2.2.2.2.1 p t hD
  let s : pullback p t ⟶ B := pullback.fst p t
  let r : pullback p t ⟶ T := pullback.snd p t
  have hs : IsPullback s r p t := IsPullback.of_hasPullback p t
  obtain ⟨K,k,wk,hK⟩ := hE.2.2.2.2.2.2.2.2.2.of_isPullback hs hD
  obtain ⟨_, ⟨hk⟩⟩ := (hE.2.1 _ hK)
  have hr : Epi r := ⟨fun _ _ h => Cofork.IsColimit.hom_ext hk h⟩
  have hz : (r ≫ u - s ≫ b) ≫ q = 0 := by
    simp only [sub_comp, Category.assoc, hc, hut, sub_eq_zero]
    simpa only [Category.assoc] using congrArg (fun x => x ≫ c) hs.w.symm
  obtain ⟨l, hl⟩ := KernelFork.IsLimit.lift' hj (r ≫ u - s ≫ b) hz
  change l ≫ j = r ≫ u - s ≫ b at hl
  let z := s + l ≫ i
  have hzb : z ≫ b = r ≫ u := by
    simp only [z, add_comp, Category.assoc, hb, hl]
    abel
  have hzp : z ≫ p = r ≫ t := by simp [z, add_comp, Category.assoc, w, hs.w]
  have hkill : k ≫ z = 0 := hzero _
    (by rw [Category.assoc, hzb, ← Category.assoc, wk, zero_comp])
    (by rw [Category.assoc, hzp, ← Category.assoc, wk, zero_comp])
  obtain ⟨l', hl'⟩ := CokernelCofork.IsColimit.desc' hk z hkill
  change r ≫ l' = z at hl'
  refine ⟨l', (cancel_epi r).mp ?_, (cancel_epi r).mp ?_⟩
  · rw [← Category.assoc, hl', hzb]
  · rw [← Category.assoc, hl', hzp]

section
variable [HasZeroObject C]

lemma oma_zero_inf (hE : IsQuillenExactStructure E) (X : C) : inflations E (0 : 0 ⟶ X) := by
  have := hE.2.2.2.1
  exact ⟨X, 𝟙 X, by simp, oma_ker hE ((deflations E).id_mem X)
    (zeroKernelOfCancelZero (𝟙 X) (fun _ _ h => by simpa using h))⟩

lemma oma_zero_def (hE : IsQuillenExactStructure E) (X : C) : deflations E (0 : X ⟶ 0) := by
  have := hE.2.2.1
  refine ⟨X, 𝟙 X, by simp, oma_cok hE ((inflations E).id_mem X) ?_⟩
  exact CokernelCofork.IsColimit.ofπ _ _ (fun _ _ => 0)
    (fun g hg => by simpa using hg.symm) (fun _ _ _ _ => (isZero_zero C).eq_of_src _ _)
end

variable [HasBinaryBiproducts C]

lemma oma_po_map {X Y : C} (f : X ⟶ Y) (T : C) :
    IsPushout f (biprod.inl : X ⟶ X ⊞ T) biprod.inl (biprod.map f (𝟙 T)) := by
  apply IsPushout.mk' (by simp)
  · intro U u v h₁ h₂
    apply biprod.hom_ext' _ _ h₁
    simpa using congrArg (fun n => (biprod.inr : T ⟶ X ⊞ T) ≫ n) h₂
  · intro U a b w
    refine ⟨biprod.desc a (biprod.inr ≫ b), by simp, ?_⟩
    apply biprod.hom_ext' <;> simp [w]

lemma oma_pb_fst {X Y : C} (f : X ⟶ Y) (T : C) :
    IsPullback (biprod.fst : X ⊞ T ⟶ X) (biprod.map f (𝟙 T)) f biprod.fst := by
  apply IsPullback.mk' (by simp)
  · intro U u v h₁ h₂
    apply biprod.hom_ext _ _ h₁
    simpa using congrArg (fun n => n ≫ (biprod.snd : Y ⊞ T ⟶ T)) h₂
  · intro U a b w
    refine ⟨biprod.lift a (b ≫ biprod.snd), by simp, ?_⟩
    apply biprod.hom_ext <;> simp [w]

lemma oma_po_map_right {X Y : C} (f : X ⟶ Y) (T : C) :
    IsPushout (biprod.inr : X ⟶ T ⊞ X) f (biprod.map (𝟙 T) f) biprod.inr := by
  apply IsPushout.mk' (by simp)
  · intro U u v h₁ h₂
    apply biprod.hom_ext' _ _ ?_ h₂
    simpa using congrArg (fun n => (biprod.inl : T ⟶ T ⊞ X) ≫ n) h₁
  · intro U a b w
    refine ⟨biprod.desc (biprod.inl ≫ a) b, ?_, by simp⟩
    apply biprod.hom_ext' <;> simp [w]

lemma oma_diag_po {B B' X Y : C} {b : B ⟶ B'} {p : B ⟶ X} {q : B' ⟶ Y} {c : X ⟶ Y}
    (h : IsPushout b p q c) :
    IsPushout (biprod.lift b p) b (biprod.map (𝟙 B') c) (biprod.lift (𝟙 B') q) := by
  apply IsPushout.mk'
  · apply biprod.hom_ext <;> simp [h.w]
  · intro T u v h₁ h₂
    have hl : (biprod.inl : B' ⟶ B' ⊞ Y) ≫ u = biprod.inl ≫ v := by
      simpa using congrArg (fun z => (biprod.inl : B' ⟶ B' ⊞ X) ≫ z) h₁
    apply biprod.hom_ext' _ _ hl
    apply h.hom_ext
    · simp only [biprod.lift_eq, add_comp, Category.id_comp, Category.assoc, hl, add_right_inj] at h₂
      exact h₂
    · simpa using congrArg (fun z => (biprod.inr : X ⟶ B' ⊞ X) ≫ z) h₁
  · intro T u v huv
    have w : b ≫ (v - biprod.inl ≫ u) = p ≫ biprod.inr ≫ u := by
      simp only [biprod.lift_eq, add_comp, Category.assoc] at huv
      rw [comp_sub, ← huv]
      abel
    obtain ⟨t, ht₁, ht₂⟩ := h.exists_desc _ _ w
    refine ⟨biprod.desc (biprod.inl ≫ u) t, ?_, by simp [ht₁]⟩
    apply biprod.hom_ext' <;> simp [ht₂]

lemma oma_po_cok_biprod {A B D P : C} {i : A ⟶ B} {f : A ⟶ D} {j : B ⟶ P} {k : D ⟶ P}
    (h : IsPushout i f j k) :
    Nonempty (IsColimit (CokernelCofork.ofπ (biprod.desc j k)
      (f := biprod.lift i (-f)) (by simp [h.w]))) := by
  refine ⟨CokernelCofork.IsColimit.ofπ _ _ (fun g hg => h.desc (biprod.inl ≫ g) (biprod.inr ≫ g) ?_) ?_ ?_⟩
  · simpa [biprod.lift_eq, add_comp, neg_comp, Category.assoc, sub_eq_add_neg, ← sub_eq_zero] using hg
  · intro T g hg
    apply biprod.hom_ext' <;> simp
  · intro T g hg l hl
    apply h.hom_ext
    · simpa using congrArg (fun n => (biprod.inl : B ⟶ B ⊞ D) ≫ n) hl
    · simpa using congrArg (fun n => (biprod.inr : D ⟶ B ⊞ D) ≫ n) hl

variable [HasZeroObject C]

lemma oma_lift_id_inf (hE : IsQuillenExactStructure E) {X T : C} (f : X ⟶ T) :
    inflations E (biprod.lift (𝟙 X) f) := by
  have hco := hE.2.2.2.2.2.2.2.1
  apply hco.of_isPushout (f := (0 : 0 ⟶ T)) (g := (0 : 0 ⟶ X)) (g' := biprod.inr) _ (oma_zero_inf hE T)
  apply IsPushout.mk' (by simp)
  · intro U u v h₁ h₂
    apply biprod.hom_ext' _ _ ?_ h₂
    simp only [biprod.lift_eq, add_comp, Category.id_comp, Category.assoc, h₂, add_left_inj] at h₁
    exact h₁
  · intro U a b w
    refine ⟨biprod.desc (a - f ≫ b) b, by simp, by simp⟩

lemma oma_inr_inf (hE : IsQuillenExactStructure E) (X T : C) :
    inflations E (biprod.inr : T ⟶ X ⊞ T) := by
  have hco := hE.2.2.2.2.2.2.2.1
  apply hco.of_isPushout (f := (0 : 0 ⟶ X)) (g := (0 : 0 ⟶ T)) (g' := biprod.inl) _ (oma_zero_inf hE X)
  apply IsPushout.mk' (by simp) (fun {_ _ _} h₁ h₂ => biprod.hom_ext' _ _ h₂ h₁)
  intro U a b w
  exact ⟨biprod.desc b a, by simp, by simp⟩

lemma oma_desc_id_def (hE : IsQuillenExactStructure E) {X T : C} (f : T ⟶ X) :
    deflations E (biprod.desc (𝟙 X) f) := by
  have hbase := hE.2.2.2.2.2.2.2.2.2
  apply hbase.of_isPullback (g := (0 : T ⟶ 0)) (f := (0 : X ⟶ 0)) (f' := biprod.snd) _ (oma_zero_def hE T)
  apply IsPullback.mk' (by simp)
  · intro U u v h₁ h₂
    apply biprod.hom_ext _ _ ?_ h₁
    simp only [biprod.desc_eq, comp_add, Category.comp_id, ← Category.assoc, h₁, add_left_inj] at h₂
    exact h₂
  · intro U a b w
    refine ⟨biprod.lift (b - a ≫ f) a, by simp, by simp⟩

lemma oma_lift_inf (hE : IsQuillenExactStructure E) {X Y T : C} {i : X ⟶ Y} (hi : inflations E i)
    (f : X ⟶ T) : inflations E (biprod.lift i f) := by
  have hco := hE.2.2.2.2.2.2.2.1
  have hmap := hco.of_isPushout (oma_po_map i T).flip hi
  have hc := hE.2.2.2.2.1.comp_mem _ _ (oma_lift_id_inf hE f) hmap
  convert hc using 1
  apply biprod.hom_ext <;> simp

lemma oma_desc_def (hE : IsQuillenExactStructure E) {X Y T : C} {p : X ⟶ Y} (hp : deflations E p)
    (f : T ⟶ Y) : deflations E (biprod.desc p f) := by
  have hbase := hE.2.2.2.2.2.2.2.2.2
  have hmap := hbase.of_isPullback (oma_pb_fst p T) hp
  have hc := hE.2.2.2.2.2.1.comp_mem _ _ hmap (oma_desc_id_def hE f)
  convert hc using 1
  apply biprod.hom_ext' <;> simp

lemma oma_sum_weak (hE : IsQuillenExactStructure E) (hW : SchlichtingWeakEquivalences (inflations E) (deflations E) W)
    {X Y T U : C} {b : X ⟶ Y} {d : T ⟶ U} (hb : W b) (hd : W d) : W (biprod.map b d) := by
  obtain ⟨_, _, _, hcomp, _, hpo, _⟩ := hW
  have h₁ := hpo _ _ _ _ (oma_po_map b T).flip
    (show inflations E (biprod.inl : X ⟶ X ⊞ T) by
      convert oma_lift_id_inf hE (0 : X ⟶ T) using 1
      apply biprod.hom_ext <;> simp) hb
  have h₂ := hpo _ _ _ _ (oma_po_map_right d Y) (oma_inr_inf hE Y T) hd
  convert hcomp.comp_mem _ _ h₁ h₂ using 1
  apply biprod.hom_ext <;> simp

lemma oma_descent (hE : IsQuillenExactStructure E) (hW : SchlichtingWeakEquivalences (inflations E) (deflations E) W)
    {B B' X Y : C} {b : B ⟶ B'} {p : B ⟶ X} {q : B' ⟶ Y} {c : X ⟶ Y}
    (hp : deflations E q) (h : IsPushout b p q c) (hb : IsPullback b p q c) (hw : W b) : W c := by
  have hw' : biprod.lift b p ≫ biprod.desc q (-c) = 0 := by simp [h.w]
  have hm : Mono (biprod.lift b p) := by
    constructor
    intro T u v huv
    exact hb.hom_ext
      (by simpa using congrArg (fun z => z ≫ (biprod.fst : B' ⊞ X ⟶ B')) huv)
      (by simpa using congrArg (fun z => z ≫ (biprod.snd : B' ⊞ X ⟶ X)) huv)
  have hI : inflations E (biprod.lift b p) := by
    refine ⟨Y, biprod.desc q (-c), hw', oma_ker hE (oma_desc_def hE hp (-c)) ?_⟩
    apply KernelFork.IsLimit.ofι'
    intro T u hu
    have heq : (u ≫ biprod.fst) ≫ q = (u ≫ biprod.snd) ≫ c := by
      simpa [biprod.desc_eq, comp_add, comp_neg, Category.assoc, ← sub_eq_add_neg, sub_eq_zero] using hu
    refine ⟨hb.lift _ _ heq, ?_⟩
    apply biprod.hom_ext <;> simp
  have hm' := hW.2.2.2.2.2.1 _ _ _ _ (oma_diag_po h) hI hw
  apply hW.2.2.1.of_retract _ hm'
  refine ⟨Arrow.homMk biprod.inr biprod.inr (by simp),
    Arrow.homMk biprod.snd biprod.snd (by simp), ?_⟩
  ext <;> simp

lemma oma_quot_weak (hE : IsQuillenExactStructure E) (hW : SchlichtingWeakEquivalences (inflations E) (deflations E) W)
    {A A' B B' X Y : C} {i : A ⟶ B} {j : A' ⟶ B'} {p : B ⟶ X} {q : B' ⟶ Y}
    {a : A ⟶ A'} {b : B ⟶ B'} {c : X ⟶ Y} {w : i ≫ p = 0} {v : j ≫ q = 0}
    (hS : E (ShortComplex.mk i p w)) (hT : E (ShortComplex.mk j q v))
    (hb : i ≫ b = a ≫ j) (hc : b ≫ q = p ≫ c) (ha : W a) (hw : W b) : W c := by
  have hI : inflations E i := ⟨X, p, w, hS⟩
  have := hE.2.2.2.2.2.2.1 i a hI
  have hs := IsPushout.of_hasPushout i a
  let l := hs.desc b j hb
  let r := hs.desc p (0 : A' ⟶ X) (by simp [w])
  have hl : pushout.inr i a ≫ l = j := by simp [l]
  have hp : pushout.inl i a ≫ r = p := by simp [r]
  have hr : pushout.inr i a ≫ r = 0 := by simp [r]
  have hlc : l ≫ q = r ≫ c := by
    apply hs.hom_ext <;> simp [l, r, hc, v]
  have hj := hE.2.2.2.2.2.2.2.1.of_isPushout hs.flip hI
  obtain ⟨_, ⟨hpc⟩⟩ := hE.2.1 _ hS
  obtain ⟨hrc⟩ := oma_cok_po (v := hr) hs hpc hp
  have hR := oma_cok hE hj hrc
  obtain ⟨hrk⟩ := (hE.2.1 _ hR).1
  obtain ⟨⟨hqk⟩, ⟨hqc⟩⟩ := hE.2.1 _ hT
  have hwl := hW.2.2.2.2.2.1 _ _ _ _ hs hI ha
  have := hW.2.2.2.2.1
  have hw'' : W l := W.of_precomp (pushout.inl i a) l hwl (by simpa [l] using hw)
  apply oma_descent hE hW ⟨A', j, v, hT⟩ (oma_po_of_cok hrc hqc hl hlc) _ hw''
  exact oma_pb_ker hE ⟨A', _, hr, hR⟩ hrk hqk hl hlc

end OMA.S_mo_495082

open OMA.S_mo_495082

theorem OMA.solution : type_of% @OMA.S_mo_495082.main := by
  intro C hC hP hB E W hE hW
  have := hasBinaryBiproducts_of_finite_biproducts C
  intro A B D A' B' D' P P' i f i' f' j k j' k' a b d m hi hi' h h' hab had ha hb hd hj hk
  obtain ⟨hS⟩ := oma_po_cok_biprod h
  obtain ⟨hT⟩ := oma_po_cok_biprod h'
  refine oma_quot_weak hE hW (oma_cok hE (oma_lift_inf hE hi (-f)) hS)
    (oma_cok hE (oma_lift_inf hE hi' (-f')) hT) ?_ ?_ ha (oma_sum_weak hE hW hb hd)
  · apply biprod.hom_ext <;> simp [hab, had, neg_comp, comp_neg]
  · apply biprod.hom_ext' <;> simp [hj, hk]
