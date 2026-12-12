import OMAStatements.S_mo_426012

namespace OMA.P_mo_426012

open OMA.S_mo_426012

/-! ## Part 1: General Abelian Category Theory & Jordan-Hölder Criteria -/

section AbelianTheory

variable {k : Type} [Field k]

private lemma zero_add_hom (C : PreAbCat k) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.zero_hom X Y) f = f := by
  rw [C.add_comm, C.add_zero]

private lemma neg_add_hom (C : PreAbCat k) {X Y : C.Obj} (f : C.Hom X Y) :
    C.add (C.neg f) f = C.zero_hom X Y := by
  rw [C.add_comm, C.add_neg_cancel]

private lemma add_right_cancel_hom (C : PreAbCat k) {X Y : C.Obj} {f g h : C.Hom X Y}
    (heq : C.add f h = C.add g h) : f = g := by
  calc f = C.add f (C.zero_hom X Y) := (C.add_zero f).symm
    _ = C.add f (C.add h (C.neg h)) := by rw [C.add_neg_cancel]
    _ = C.add (C.add f h) (C.neg h) := (C.add_assoc f h (C.neg h)).symm
    _ = C.add (C.add g h) (C.neg h) := by rw [heq]
    _ = C.add g (C.add h (C.neg h)) := C.add_assoc g h (C.neg h)
    _ = C.add g (C.zero_hom X Y) := by rw [C.add_neg_cancel]
    _ = g := C.add_zero g

private lemma eq_of_sub_eq_zero (C : PreAbCat k) {X Y : C.Obj} {f g : C.Hom X Y}
    (h : C.add f (C.neg g) = C.zero_hom X Y) : f = g := by
  apply add_right_cancel_hom C (h := C.neg g)
  rw [h, C.add_neg_cancel]

private lemma comp_neg_hom (C : PreAbCat k) {X Y Z : C.Obj} (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp h (C.neg f) = C.neg (C.comp h f) := by
  apply add_right_cancel_hom C (h := C.comp h f)
  rw [← C.comp_add, neg_add_hom, C.comp_zero, neg_add_hom]

private lemma neg_comp_hom (C : PreAbCat k) {X Y Z : C.Obj} (h : C.Hom Y Z) (f : C.Hom X Y) :
    C.comp (C.neg h) f = C.neg (C.comp h f) := by
  apply add_right_cancel_hom C (h := C.comp h f)
  rw [← C.add_comp, neg_add_hom, C.zero_comp, neg_add_hom]

private lemma neg_zero_hom (C : PreAbCat k) (X Y : C.Obj) :
    C.neg (C.zero_hom X Y) = C.zero_hom X Y := by
  apply add_right_cancel_hom C (h := C.zero_hom X Y)
  rw [neg_add_hom, C.add_zero]

private lemma zero_of_isZero_dom (C : PreAbCat k) {X Y : C.Obj} (hX : C.IsZero X)
    (f : C.Hom X Y) : f = C.zero_hom X Y := by
  calc f = C.comp f (C.id X) := (C.comp_id f).symm
    _ = C.comp f (C.zero_hom X X) := by rw [hX]
    _ = C.zero_hom X Y := C.comp_zero f

private lemma zero_of_isZero_cod (C : PreAbCat k) {X Y : C.Obj} (hY : C.IsZero Y)
    (f : C.Hom X Y) : f = C.zero_hom X Y := by
  calc f = C.comp (C.id Y) f := (C.id_comp f).symm
    _ = C.comp (C.zero_hom Y Y) f := by rw [hY]
    _ = C.zero_hom X Y := C.zero_comp f

private lemma isZero_zero_obj (C : PreAbCat k) : C.IsZero C.zero_obj :=
  C.zero_obj_to (C.id C.zero_obj)

private lemma iso_symm (C : PreAbCat k) {X Y : C.Obj} (h : C.Iso X Y) : C.Iso Y X := by
  rcases h with ⟨f, g, hgf, hfg⟩
  exact ⟨g, f, hfg, hgf⟩

private lemma iso_trans (C : PreAbCat k) {X Y Z : C.Obj}
    (h1 : C.Iso X Y) (h2 : C.Iso Y Z) : C.Iso X Z := by
  rcases h1 with ⟨f, f', hff', hf'f⟩
  rcases h2 with ⟨g, g', hgg', hg'g⟩
  refine ⟨C.comp g f, C.comp f' g', ?_, ?_⟩
  · rw [C.comp_assoc, ← C.comp_assoc g' g f, hgg', C.id_comp, hff']
  · rw [C.comp_assoc, ← C.comp_assoc f f' g', hf'f, C.id_comp, hg'g]

private lemma isZero_of_iso (C : PreAbCat k) {X Y : C.Obj}
    (h : C.Iso X Y) (hY : C.IsZero Y) : C.IsZero X := by
  rcases h with ⟨f, g, hgf, _⟩
  calc C.id X = C.comp g f := hgf.symm
    _ = C.comp g (C.zero_hom X Y) := by rw [zero_of_isZero_cod C hY f]
    _ = C.zero_hom X X := C.comp_zero g

private lemma isMono_of_isIso (C : PreAbCat k) {X Y : C.Obj} {f : C.Hom X Y}
    (hf : C.IsIso f) : C.IsMono f := by
  rcases hf with ⟨g, hgf, _⟩
  intro W a b hab
  calc a = C.comp (C.id X) a := (C.id_comp a).symm
    _ = C.comp (C.comp g f) a := by rw [hgf]
    _ = C.comp g (C.comp f a) := C.comp_assoc g f a
    _ = C.comp g (C.comp f b) := by rw [hab]
    _ = C.comp (C.comp g f) b := (C.comp_assoc g f b).symm
    _ = C.comp (C.id X) b := by rw [hgf]
    _ = b := C.id_comp b

private lemma isEpi_of_isIso (C : PreAbCat k) {X Y : C.Obj} {f : C.Hom X Y}
    (hf : C.IsIso f) : C.IsEpi f := by
  rcases hf with ⟨g, _, hfg⟩
  intro Z a b hab
  calc a = C.comp a (C.id Y) := (C.comp_id a).symm
    _ = C.comp a (C.comp f g) := by rw [hfg]
    _ = C.comp (C.comp a f) g := (C.comp_assoc a f g).symm
    _ = C.comp (C.comp b f) g := by rw [hab]
    _ = C.comp b (C.comp f g) := C.comp_assoc b f g
    _ = C.comp b (C.id Y) := by rw [hfg]
    _ = b := C.comp_id b

private lemma mono_comp (C : PreAbCat k) {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : C.IsMono g) (hf : C.IsMono f) : C.IsMono (C.comp g f) := by
  intro W a b hab
  apply hf
  apply hg
  rw [← C.comp_assoc, ← C.comp_assoc]
  exact hab

private lemma epi_comp (C : PreAbCat k) {X Y Z : C.Obj} {g : C.Hom Y Z} {f : C.Hom X Y}
    (hg : C.IsEpi g) (hf : C.IsEpi f) : C.IsEpi (C.comp g f) := by
  intro W a b hab
  apply hg
  apply hf
  rw [C.comp_assoc, C.comp_assoc]
  exact hab

private lemma mono_of_ker (C : PreAbCat k) {K X Y : C.Obj} {i : C.Hom K X} {f : C.Hom X Y}
    (hK : C.IsKernel i f) : C.IsMono i := by
  intro W a b hab
  have hfa : C.comp f (C.comp i a) = C.zero_hom W Y := by
    rw [← C.comp_assoc, hK.1, C.zero_comp]
  rcases hK.2 (C.comp i a) hfa with ⟨u, _, hu⟩
  have ha : a = u := hu a rfl
  have hb : b = u := hu b hab.symm
  rw [ha, hb]

private lemma epi_of_coker (C : PreAbCat k) {X Y Q : C.Obj} {f : C.Hom X Y} {p : C.Hom Y Q}
    (hQ : C.IsCokernel f p) : C.IsEpi p := by
  intro W a b hab
  have haf : C.comp (C.comp a p) f = C.zero_hom X W := by
    rw [C.comp_assoc, hQ.1, C.comp_zero]
  rcases hQ.2 (C.comp a p) haf with ⟨u, _, hu⟩
  have ha : a = u := hu a rfl
  have hb : b = u := hu b hab.symm
  rw [ha, hb]

private lemma nonzero_of_mono_of_not_isZero (C : PreAbCat k) {X Y : C.Obj} {f : C.Hom X Y}
    (hf : C.IsMono f) (hX : ¬ C.IsZero X) : f ≠ C.zero_hom X Y := by
  intro h0
  apply hX
  apply hf
  rw [C.comp_id, h0, C.zero_comp]

private lemma nonzero_of_epi_of_not_isZero (C : PreAbCat k) {X Y : C.Obj} {f : C.Hom X Y}
    (hf : C.IsEpi f) (hY : ¬ C.IsZero Y) : f ≠ C.zero_hom X Y := by
  intro h0
  apply hY
  apply hf
  rw [C.id_comp, h0, C.comp_zero]

private lemma isIso_of_ses_left_zero (C : AbCat k) {X Y Z : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} (hSES : C.toPreAbCat.IsSES f g)
    (hX : C.toPreAbCat.IsZero X) : C.toPreAbCat.IsIso g := by
  apply C.epi_mono_iso g _ hSES.2.1
  intro W a b hab
  have hsub : C.comp g (C.add a (C.neg b)) = C.zero_hom W Z := by
    rw [C.comp_add, comp_neg_hom, hab, C.add_neg_cancel]
  rcases hSES.2.2.1.2 (C.add a (C.neg b)) hsub with ⟨u, hu, _⟩
  have hu0 : u = C.zero_hom W X := zero_of_isZero_cod C.toPreAbCat hX u
  rw [hu0, C.comp_zero] at hu
  exact eq_of_sub_eq_zero C.toPreAbCat hu.symm

private lemma isIso_of_ses_right_zero (C : AbCat k) {X Y Z : C.Obj}
    {f : C.Hom X Y} {g : C.Hom Y Z} (hSES : C.toPreAbCat.IsSES f g)
    (hZ : C.toPreAbCat.IsZero Z) : C.toPreAbCat.IsIso f := by
  apply C.epi_mono_iso f hSES.1
  intro W a b hab
  have hsub : C.comp (C.add a (C.neg b)) f = C.zero_hom X W := by
    rw [C.add_comp, neg_comp_hom, hab, C.add_neg_cancel]
  rcases hSES.2.2.2.2 (C.add a (C.neg b)) hsub with ⟨u, hu, _⟩
  have hu0 : u = C.zero_hom Z W := zero_of_isZero_dom C.toPreAbCat hZ u
  rw [hu0, C.zero_comp] at hu
  exact eq_of_sub_eq_zero C.toPreAbCat hu.symm

private lemma isMono_of_simple_dom (C : AbCat k) {S E : C.Obj}
    (hS : C.toPreAbCat.IsSimple S) (f : C.Hom S E) (hf : f ≠ C.zero_hom S E) :
    C.toPreAbCat.IsMono f := by
  rcases C.has_ker f with ⟨K, i, hK⟩
  have hi_mono : C.toPreAbCat.IsMono i := mono_of_ker C.toPreAbCat hK
  rcases hS.2 i hi_mono with hK0 | ⟨j, _, hij⟩
  · intro W a b hab
    have hsub : C.comp f (C.add a (C.neg b)) = C.zero_hom W E := by
      rw [C.comp_add, comp_neg_hom, hab, C.add_neg_cancel]
    rcases hK.2 (C.add a (C.neg b)) hsub with ⟨u, hu, _⟩
    have hu0 : u = C.zero_hom W K := zero_of_isZero_cod C.toPreAbCat hK0 u
    rw [hu0, C.comp_zero] at hu
    exact eq_of_sub_eq_zero C.toPreAbCat hu.symm
  · exfalso
    apply hf
    calc f = C.comp f (C.id S) := (C.comp_id f).symm
      _ = C.comp f (C.comp i j) := by rw [hij]
      _ = C.comp (C.comp f i) j := (C.comp_assoc f i j).symm
      _ = C.comp (C.zero_hom K E) j := by rw [hK.1]
      _ = C.zero_hom S E := C.zero_comp j

private lemma isEpi_of_simple_cod (C : AbCat k) {E S : C.Obj}
    (hS : C.toPreAbCat.IsSimple S) (g : C.Hom E S) (hg : g ≠ C.zero_hom E S) :
    C.toPreAbCat.IsEpi g := by
  rcases C.has_coker g with ⟨Q, p, hQ⟩
  have hp_epi : C.toPreAbCat.IsEpi p := epi_of_coker C.toPreAbCat hQ
  rcases C.epi_is_coker p hp_epi with ⟨K, i, hSES⟩
  rcases hS.2 i hSES.1 with hK0 | ⟨j, _, hij⟩
  · exfalso
    rcases isIso_of_ses_left_zero C hSES hK0 with ⟨q, hqp, _⟩
    apply hg
    calc g = C.comp (C.id S) g := (C.id_comp g).symm
      _ = C.comp (C.comp q p) g := by rw [hqp]
      _ = C.comp q (C.comp p g) := C.comp_assoc q p g
      _ = C.comp q (C.zero_hom E Q) := by rw [hQ.1]
      _ = C.zero_hom E S := C.comp_zero q
  · have hp0 : p = C.zero_hom S Q := by
      calc p = C.comp p (C.id S) := (C.comp_id p).symm
        _ = C.comp p (C.comp i j) := by rw [hij]
        _ = C.comp (C.comp p i) j := (C.comp_assoc p i j).symm
        _ = C.comp (C.zero_hom K Q) j := by rw [hSES.2.2.1.1]
        _ = C.zero_hom S Q := C.zero_comp j
    have hQ0 : C.toPreAbCat.IsZero Q := by
      apply hp_epi
      rw [C.id_comp, hp0, C.comp_zero]
    intro W a b hab
    have hsub : C.comp (C.add a (C.neg b)) g = C.zero_hom E W := by
      rw [C.add_comp, neg_comp_hom, hab, C.add_neg_cancel]
    rcases hQ.2 (C.add a (C.neg b)) hsub with ⟨u, hu, _⟩
    have hu0 : u = C.zero_hom Q W := zero_of_isZero_dom C.toPreAbCat hQ0 u
    rw [hu0, C.zero_comp] at hu
    exact eq_of_sub_eq_zero C.toPreAbCat hu.symm

private lemma isIso_of_simple_nonzero (C : AbCat k) {S₁ S₂ : C.Obj}
    (hS₁ : C.toPreAbCat.IsSimple S₁) (hS₂ : C.toPreAbCat.IsSimple S₂)
    (f : C.Hom S₁ S₂) (hf : f ≠ C.zero_hom S₁ S₂) : C.toPreAbCat.IsIso f :=
  C.epi_mono_iso f (isMono_of_simple_dom C hS₁ f hf) (isEpi_of_simple_cod C hS₂ f hf)

/-- Third Isomorphism Theorem in any `AbCat k`: given `0 → A →f B →g C → 0` and
`0 → B →u E →v S → 0`, setting `Q = coker(u ∘ f)` yields `0 → C → Q → S → 0`. -/
private lemma third_iso (C : AbCat k) {A B C_obj E S : C.Obj}
    {f : C.Hom A B} {g : C.Hom B C_obj} {u : C.Hom B E} {v : C.Hom E S}
    (h1 : C.toPreAbCat.IsSES f g) (h2 : C.toPreAbCat.IsSES u v) :
    ∃ (Q : C.Obj) (q : C.Hom E Q) (α : C.Hom C_obj Q) (β : C.Hom Q S),
      C.toPreAbCat.IsSES (C.comp u f) q ∧ C.toPreAbCat.IsSES α β := by
  have huf_mono : C.toPreAbCat.IsMono (C.comp u f) := mono_comp C.toPreAbCat h2.1 h1.1
  rcases C.mono_is_ker (C.comp u f) huf_mono with ⟨Q, q, hSES_q⟩
  have hquf : C.comp (C.comp q u) f = C.zero_hom A Q := by
    rw [C.comp_assoc]; exact hSES_q.2.2.1.1
  rcases h1.2.2.2.2 (C.comp q u) hquf with ⟨α, hα, _⟩
  have hvuf : C.comp v (C.comp u f) = C.zero_hom A S := by
    rw [← C.comp_assoc, h2.2.2.1.1, C.zero_comp]
  rcases hSES_q.2.2.2.2 v hvuf with ⟨β, hβ, _⟩
  have hβα : C.comp β α = C.zero_hom C_obj S := by
    apply h1.2.1
    calc C.comp (C.comp β α) g = C.comp β (C.comp α g) := C.comp_assoc β α g
      _ = C.comp β (C.comp q u) := by rw [hα]
      _ = C.comp (C.comp β q) u := (C.comp_assoc β q u).symm
      _ = C.comp v u := by rw [hβ]
      _ = C.zero_hom B S := h2.2.2.1.1
      _ = C.comp (C.zero_hom C_obj S) g := (C.zero_comp g).symm
  have hβ_epi : C.toPreAbCat.IsEpi β := by
    intro W a b hab
    apply h2.2.1
    rw [← hβ, ← C.comp_assoc, ← C.comp_assoc, hab]
  have hβ_coker : C.toPreAbCat.IsCokernel α β := by
    refine ⟨hβα, fun {W} h hh => ?_⟩
    have hqu : C.comp (C.comp h q) u = C.zero_hom B W := by
      rw [C.comp_assoc, ← hα, ← C.comp_assoc, hh, C.zero_comp]
    rcases h2.2.2.2.2 (C.comp h q) hqu with ⟨t, ht, _⟩
    refine ⟨t, ?_, fun t' ht' => hβ_epi t' t ?_⟩
    · apply hSES_q.2.1
      rw [C.comp_assoc, hβ, ht]
    · rw [ht']
      apply hSES_q.2.1
      rw [C.comp_assoc, hβ, ht]
  have hα_mono : C.toPreAbCat.IsMono α := by
    intro W h₁ h₂ h12
    let h := C.add h₁ (C.neg h₂)
    have hαh : C.comp α h = C.zero_hom W Q := by
      dsimp only [h]
      rw [C.comp_add, comp_neg_hom, h12, C.add_neg_cancel]
    let BW := C.biprod B W
    let φ : C.Hom BW C_obj :=
      C.add (C.comp g (C.fst B W)) (C.neg (C.comp h (C.snd B W)))
    have hφ_epi : C.toPreAbCat.IsEpi φ := by
      intro Z d₁ d₂ hd
      apply h1.2.1
      have hd' := congrArg (fun m => C.comp m (C.inl B W)) hd
      have hφ_inl : C.comp φ (C.inl B W) = g := by
        dsimp only [φ]
        rw [C.add_comp, neg_comp_hom, C.comp_assoc, C.fst_inl, C.comp_id,
            C.comp_assoc, C.snd_inl, C.comp_zero, neg_zero_hom, C.add_zero]
      rw [C.comp_assoc, C.comp_assoc, hφ_inl] at hd'
      exact hd'
    rcases C.epi_is_coker φ hφ_epi with ⟨P, p, hSES_p⟩
    let p₁ : C.Hom P B := C.comp (C.fst B W) p
    let p₂ : C.Hom P W := C.comp (C.snd B W) p
    have hgp₁ : C.comp g p₁ = C.comp h p₂ := by
      have h0 : C.comp φ p = C.zero_hom P C_obj := hSES_p.2.2.1.1
      dsimp only [φ] at h0
      rw [C.add_comp, neg_comp_hom, C.comp_assoc, C.comp_assoc] at h0
      exact eq_of_sub_eq_zero C.toPreAbCat h0
    have hp₂_epi : C.toPreAbCat.IsEpi p₂ := by
      intro Z c₁ c₂ hc
      let c := C.add c₁ (C.neg c₂)
      have hcp₂ : C.comp c p₂ = C.zero_hom P Z := by
        dsimp only [c]
        rw [C.add_comp, neg_comp_hom, hc, C.add_neg_cancel]
      have hcπ₂p : C.comp (C.comp c (C.snd B W)) p = C.zero_hom P Z := by
        rw [C.comp_assoc]; exact hcp₂
      rcases hSES_p.2.2.2.2 (C.comp c (C.snd B W)) hcπ₂p with ⟨r, hr, _⟩
      have hrg : C.comp r g = C.zero_hom B Z := by
        have h1' := congrArg (fun m => C.comp m (C.inl B W)) hr
        have hφ_inl : C.comp φ (C.inl B W) = g := by
          dsimp only [φ]
          rw [C.add_comp, neg_comp_hom, C.comp_assoc, C.fst_inl, C.comp_id,
              C.comp_assoc, C.snd_inl, C.comp_zero, neg_zero_hom, C.add_zero]
        rw [C.comp_assoc, hφ_inl, C.comp_assoc, C.snd_inl, C.comp_zero] at h1'
        exact h1'
      have hr0 : r = C.zero_hom C_obj Z := by
        apply h1.2.1
        rw [hrg, C.zero_comp]
      have hc0 : c = C.zero_hom W Z := by
        have h2' := congrArg (fun m => C.comp m (C.inr B W)) hr
        rw [hr0, C.zero_comp, C.zero_comp, C.comp_assoc, C.snd_inr, C.comp_id] at h2'
        exact h2'.symm
      exact eq_of_sub_eq_zero C.toPreAbCat hc0
    have hqup₁ : C.comp q (C.comp u p₁) = C.zero_hom P Q := by
      calc C.comp q (C.comp u p₁) = C.comp (C.comp q u) p₁ := (C.comp_assoc q u p₁).symm
        _ = C.comp (C.comp α g) p₁ := by rw [hα]
        _ = C.comp α (C.comp g p₁) := C.comp_assoc α g p₁
        _ = C.comp α (C.comp h p₂) := by rw [hgp₁]
        _ = C.comp (C.comp α h) p₂ := (C.comp_assoc α h p₂).symm
        _ = C.comp (C.zero_hom W Q) p₂ := by rw [hαh]
        _ = C.zero_hom P Q := C.zero_comp p₂
    rcases hSES_q.2.2.1.2 (C.comp u p₁) hqup₁ with ⟨t, ht, _⟩
    have hft : C.comp f t = p₁ := by
      apply h2.1
      rw [← C.comp_assoc]; exact ht
    have hhp₂ : C.comp h p₂ = C.zero_hom P C_obj := by
      rw [← hgp₁, ← hft, ← C.comp_assoc, h1.2.2.1.1, C.zero_comp]
    have hh0 : h = C.zero_hom W C_obj := by
      apply hp₂_epi
      rw [hhp₂, C.zero_comp]
    exact eq_of_sub_eq_zero C.toPreAbCat hh0
  rcases C.mono_is_ker α hα_mono with ⟨S', β', hSES'⟩
  rcases hSES'.2.2.2.2 β hβα with ⟨e, he, _⟩
  rcases hβ_coker.2 β' hSES'.2.2.1.1 with ⟨e', he', _⟩
  have hee' : C.comp e' e = C.id S' := by
    apply hSES'.2.1
    rw [C.comp_assoc, he, he', C.id_comp]
  have hβ_ker : C.toPreAbCat.IsKernel α β := by
    refine ⟨hβα, fun {W} h hh => ?_⟩
    have hβ'h : C.comp β' h = C.zero_hom W S' := by
      calc C.comp β' h = C.comp (C.comp e' β) h := by rw [he']
        _ = C.comp e' (C.comp β h) := C.comp_assoc e' β h
        _ = C.comp e' (C.zero_hom W S) := by rw [hh]
        _ = C.zero_hom W S' := C.comp_zero e'
    exact hSES'.2.2.1.2 h hβ'h
  exact ⟨Q, q, α, β, hSES_q, hα_mono, hβ_epi, hβ_ker, hβ_coker⟩

private lemma jh_append_simple (C : AbCat k) :
    ∀ (init : List C.Obj) {K E S : C.Obj} {i : C.Hom K E} {p : C.Hom E S},
      C.toPreAbCat.IsSimple S →
      C.toPreAbCat.IsSES i p →
      C.toPreAbCat.JHFiltration K init →
      C.toPreAbCat.JHFiltration E (init ++ [S])
  | [], K, E, S, i, p, hS, hSES, hJH => by
    cases hJH with
    | nil hK0 =>
      rcases isIso_of_ses_left_zero C hSES hK0 with ⟨r, hrp, hpr⟩
      have hr_iso : C.toPreAbCat.IsIso r := ⟨p, hpr, hrp⟩
      have hSES_r : C.toPreAbCat.IsSES r (C.zero_hom E C.zero_obj) := by
        refine ⟨isMono_of_isIso C.toPreAbCat hr_iso, ?_, ?_, ?_⟩
        · intro Z a b _
          rw [C.zero_obj_from a, C.zero_obj_from b]
        · refine ⟨C.zero_comp r, fun {W} h _ => ⟨C.comp p h, ?_, fun u hu => ?_⟩⟩
          · rw [← C.comp_assoc, hrp, C.id_comp]
          · rw [← hu, ← C.comp_assoc, hpr, C.id_comp]
        · refine ⟨C.zero_comp r, fun {W} h hh => ⟨C.zero_hom C.zero_obj W, ?_, fun u _ => C.zero_obj_from u⟩⟩
          rw [C.zero_comp]
          calc C.zero_hom E W = C.comp (C.zero_hom S W) p := (C.zero_comp p).symm
            _ = C.comp (C.comp h r) p := by rw [hh]
            _ = C.comp h (C.comp r p) := C.comp_assoc h r p
            _ = C.comp h (C.id E) := by rw [hrp]
            _ = h := C.comp_id h
      exact PreAbCat.JHFiltration.cons r (C.zero_hom E C.zero_obj) hS hSES_r
        (PreAbCat.JHFiltration.nil (isZero_zero_obj C.toPreAbCat))
  | S₁ :: rest, K, E, S, i, p, hS, hSES, hJH => by
    cases hJH with
    | cons j q hS₁ hSES₁ hrest =>
      rcases third_iso C hSES₁ hSES with ⟨Q', q', α, β, hSES_q', hSES_αβ⟩
      have hQ' := jh_append_simple C rest hS hSES_αβ hrest
      exact PreAbCat.JHFiltration.cons (C.comp i j) q' hS₁ hSES_q' hQ'

private lemma exists_epi_of_jh_append (C : AbCat k) :
    ∀ (init : List C.Obj) {E S : C.Obj},
      C.toPreAbCat.JHFiltration E (init ++ [S]) →
      ∃ g : C.Hom E S, C.toPreAbCat.IsEpi g
  | [], E, S, hJH => by
    cases hJH with
    | cons i p _ hSES hrest =>
      cases hrest with
      | nil hQ0 =>
        rcases isIso_of_ses_right_zero C hSES hQ0 with ⟨g, hgi, hig⟩
        exact ⟨g, isEpi_of_isIso C.toPreAbCat ⟨i, hig, hgi⟩⟩
  | S₁ :: rest, E, S, hJH => by
    cases hJH with
    | cons i p _ hSES hrest =>
      rcases exists_epi_of_jh_append C rest hrest with ⟨g, hg⟩
      exact ⟨C.comp g p, epi_comp C.toPreAbCat hg hSES.2.1⟩

private theorem part1_criteria (C : AbCat k)
    (hFL : ∀ X : C.Obj, ∃ fs, C.toPreAbCat.JHFiltration X fs)
    (E S : C.Obj) (hS : C.toPreAbCat.IsSimple S) :
    ((∃ rest, C.toPreAbCat.JHFiltration E (S :: rest)) ↔
      ∃ f : C.Hom S E, f ≠ C.zero_hom S E) ∧
    ((∃ init, C.toPreAbCat.JHFiltration E (init ++ [S])) ↔
      ∃ g : C.Hom E S, g ≠ C.zero_hom E S) := by
  constructor
  · constructor
    · rintro ⟨rest, hJH⟩
      cases hJH with
      | cons i _ _ hSES _ =>
        exact ⟨i, nonzero_of_mono_of_not_isZero C.toPreAbCat hSES.1 hS.1⟩
    · rintro ⟨f, hf⟩
      have hf_mono : C.toPreAbCat.IsMono f := isMono_of_simple_dom C hS f hf
      rcases C.mono_is_ker f hf_mono with ⟨Q, p, hSES⟩
      rcases hFL Q with ⟨rest, hQ⟩
      exact ⟨rest, PreAbCat.JHFiltration.cons f p hS hSES hQ⟩
  · constructor
    · rintro ⟨init, hJH⟩
      rcases exists_epi_of_jh_append C init hJH with ⟨g, hg⟩
      exact ⟨g, nonzero_of_epi_of_not_isZero C.toPreAbCat hg hS.1⟩
    · rintro ⟨g, hg⟩
      have hg_epi : C.toPreAbCat.IsEpi g := isEpi_of_simple_cod C hS g hg
      rcases C.epi_is_coker g hg_epi with ⟨K, i, hSES⟩
      rcases hFL K with ⟨init, hK⟩
      exact ⟨init, jh_append_simple C init hS hSES hK⟩

/-! ## Part 2: Length-2 Rigidity Theorem -/

private lemma split_ses_iso (C : AbCat k) {A E B : C.Obj}
    {f : C.Hom A E} {g : C.Hom E B} (hSES : C.toPreAbCat.IsSES f g)
    (s : C.Hom B E) (hgs : C.comp g s = C.id B) :
    C.toPreAbCat.Iso E (C.biprod A B) := by
  have hg_sub : C.comp g (C.add (C.id E) (C.neg (C.comp s g))) = C.zero_hom E B := by
    rw [C.comp_add, comp_neg_hom, C.comp_id, ← C.comp_assoc, hgs, C.id_comp, C.add_neg_cancel]
  rcases hSES.2.2.1.2 (C.add (C.id E) (C.neg (C.comp s g))) hg_sub with ⟨r, hr, _⟩
  have hrf : C.comp r f = C.id A := by
    apply hSES.1
    rw [← C.comp_assoc, hr, C.add_comp, neg_comp_hom, C.id_comp, C.comp_assoc,
        hSES.2.2.1.1, C.comp_zero, neg_zero_hom, C.add_zero, C.comp_id]
  have hrs : C.comp r s = C.zero_hom B A := by
    apply hSES.1
    rw [← C.comp_assoc, hr, C.add_comp, neg_comp_hom, C.id_comp, C.comp_assoc,
        hgs, C.comp_id, C.add_neg_cancel, C.comp_zero]
  let Φ : C.Hom E (C.biprod A B) := C.add (C.comp (C.inl A B) r) (C.comp (C.inr A B) g)
  let Ψ : C.Hom (C.biprod A B) E := C.add (C.comp f (C.fst A B)) (C.comp s (C.snd A B))
  refine ⟨Φ, Ψ, ?_, ?_⟩
  · dsimp only [Φ, Ψ]
    rw [C.comp_add, C.add_comp, C.add_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.fst A B) (C.inl A B) r, C.fst_inl, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc (C.snd A B) (C.inl A B) r, C.snd_inl, C.zero_comp, C.comp_zero, C.add_zero]
    rw [C.comp_assoc, ← C.comp_assoc (C.fst A B) (C.inr A B) g, C.fst_inr, C.zero_comp, C.comp_zero, zero_add_hom]
    rw [C.comp_assoc, ← C.comp_assoc (C.snd A B) (C.inr A B) g, C.snd_inr, C.id_comp]
    rw [hr, C.add_assoc, neg_add_hom, C.add_zero]
  · dsimp only [Φ, Ψ]
    rw [C.comp_add, C.add_comp, C.add_comp]
    rw [C.comp_assoc, ← C.comp_assoc r f (C.fst A B), hrf, C.id_comp]
    rw [C.comp_assoc, ← C.comp_assoc g f (C.fst A B), hSES.2.2.1.1, C.zero_comp, C.comp_zero, C.add_zero]
    rw [C.comp_assoc, ← C.comp_assoc r s (C.snd A B), hrs, C.zero_comp, C.comp_zero, zero_add_hom]
    rw [C.comp_assoc, ← C.comp_assoc g s (C.snd A B), hgs, C.id_comp]
    exact C.inl_fst_add_inr_snd A B

private lemma iso_biprod_zero (C : PreAbCat k) (X : C.Obj) :
    C.Iso X (C.biprod X C.zero_obj) := by
  refine ⟨C.inl X C.zero_obj, C.fst X C.zero_obj, C.fst_inl X C.zero_obj, ?_⟩
  have h0 : C.comp (C.inr X C.zero_obj) (C.snd X C.zero_obj) =
      C.zero_hom (C.biprod X C.zero_obj) (C.biprod X C.zero_obj) := by
    rw [C.zero_obj_to (C.snd X C.zero_obj), C.comp_zero]
  calc C.comp (C.inl X C.zero_obj) (C.fst X C.zero_obj)
      = C.add (C.comp (C.inl X C.zero_obj) (C.fst X C.zero_obj))
          (C.zero_hom (C.biprod X C.zero_obj) (C.biprod X C.zero_obj)) := (C.add_zero _).symm
    _ = C.add (C.comp (C.inl X C.zero_obj) (C.fst X C.zero_obj))
          (C.comp (C.inr X C.zero_obj) (C.snd X C.zero_obj)) := by rw [h0]
    _ = C.id (C.biprod X C.zero_obj) := C.inl_fst_add_inr_snd X C.zero_obj

private lemma isDirectSum_of_simple (C : PreAbCat k) {S : C.Obj} (hS : C.IsSimple S) :
    C.IsDirectSumOfSimples S :=
  PreAbCat.IsDirectSumOfSimples.cons hS
    (PreAbCat.IsDirectSumOfSimples.zero (isZero_zero_obj C))
    (iso_biprod_zero C S)

private lemma ses_comp_iso_right (C : PreAbCat k) {A B Q Q' : C.Obj}
    {f : C.Hom A B} {g : C.Hom B Q} (hSES : C.IsSES f g)
    {e : C.Hom Q Q'} (he : C.IsIso e) :
    C.IsSES f (C.comp e g) := by
  rcases he with ⟨e', he'e, hee'⟩
  have he_epi : C.IsEpi e := isEpi_of_isIso C ⟨e', he'e, hee'⟩
  refine ⟨hSES.1, epi_comp C he_epi hSES.2.1, ?_, ?_⟩
  · refine ⟨by rw [C.comp_assoc, hSES.2.2.1.1, C.comp_zero], fun {W} h hh => ?_⟩
    have hgh : C.comp g h = C.zero_hom W Q := by
      calc C.comp g h = C.comp (C.id Q) (C.comp g h) := (C.id_comp _).symm
        _ = C.comp (C.comp e' e) (C.comp g h) := by rw [he'e]
        _ = C.comp e' (C.comp (C.comp e g) h) := by rw [C.comp_assoc, C.comp_assoc]
        _ = C.comp e' (C.zero_hom W Q') := by rw [hh]
        _ = C.zero_hom W Q := C.comp_zero e'
    exact hSES.2.2.1.2 h hgh
  · refine ⟨by rw [C.comp_assoc, hSES.2.2.1.1, C.comp_zero], fun {W} h hh => ?_⟩
    rcases hSES.2.2.2.2 h hh with ⟨u, hu, hu_uniq⟩
    refine ⟨C.comp u e', ?_, fun u' hu' => ?_⟩
    · rw [C.comp_assoc, ← C.comp_assoc e' e g, he'e, C.id_comp, hu]
    · have hu'e : C.comp u' e = u := hu_uniq (C.comp u' e) (by rw [C.comp_assoc]; exact hu')
      calc u' = C.comp u' (C.id Q') := (C.comp_id u').symm
        _ = C.comp u' (C.comp e e') := by rw [hee']
        _ = C.comp (C.comp u' e) e' := (C.comp_assoc u' e e').symm
        _ = C.comp u e' := by rw [hu'e]

private theorem part2_length2_rigidity (C : AbCat k) (E S₁ S₂ : C.Obj)
    (hne : ¬ C.toPreAbCat.Iso S₁ S₂)
    (h12 : C.toPreAbCat.JHFiltration E [S₁, S₂])
    (h21 : C.toPreAbCat.JHFiltration E [S₂, S₁]) :
    C.toPreAbCat.IsDirectSumOfSimples E := by
  cases h12 with
  | cons i₁ p₁ hS₁ hSES₁ hrest₁ =>
    cases hrest₁ with
    | cons j₂ q₂ hS₂ hSES₂ hnil₂ =>
      cases hnil₂ with
      | nil hZ₂ =>
        rcases isIso_of_ses_right_zero C hSES₂ hZ₂ with ⟨j₂', hj₂'j₂, hj₂j₂'⟩
        have hSES₁' : C.toPreAbCat.IsSES i₁ (C.comp j₂' p₁) :=
          ses_comp_iso_right C.toPreAbCat hSES₁ ⟨j₂, hj₂j₂', hj₂'j₂⟩
        cases h21 with
        | cons i₂ _ _ hSES₂' _ =>
          let φ := C.comp (C.comp j₂' p₁) i₂
          have hφ_ne : φ ≠ C.zero_hom S₂ S₂ := by
            intro hφ0
            rcases hSES₁'.2.2.1.2 i₂ hφ0 with ⟨u, hu, _⟩
            have hu_ne : u ≠ C.zero_hom S₂ S₁ := by
              intro hu0
              rw [hu0, C.comp_zero] at hu
              exact nonzero_of_mono_of_not_isZero C.toPreAbCat hSES₂'.1 hS₂.1 hu.symm
            exact hne (iso_symm C.toPreAbCat ⟨u, isIso_of_simple_nonzero C hS₂ hS₁ u hu_ne⟩)
          rcases isIso_of_simple_nonzero C hS₂ hS₂ φ hφ_ne with ⟨r, _, hφr⟩
          have hsec : C.comp (C.comp j₂' p₁) (C.comp i₂ r) = C.id S₂ := by
            rw [← C.comp_assoc]; exact hφr
          have hiso : C.toPreAbCat.Iso E (C.biprod S₁ S₂) :=
            split_ses_iso C hSES₁' (C.comp i₂ r) hsec
          exact PreAbCat.IsDirectSumOfSimples.cons hS₁
            (isDirectSum_of_simple C.toPreAbCat hS₂) hiso

private lemma indecomposable_of_idem (C : PreAbCat k) {E : C.Obj}
    (hE0 : ¬ C.IsZero E)
    (hidem : ∀ e : C.Hom E E, C.comp e e = e → e = C.zero_hom E E ∨ e = C.id E) :
    C.IsIndecomposable E := by
  refine ⟨hE0, fun A B ⟨φ, ψ, hψφ, hφψ⟩ => ?_⟩
  let e : C.Hom E E := C.comp ψ (C.comp (C.inl A B) (C.comp (C.fst A B) φ))
  have he_idem : C.comp e e = e := by
    dsimp only [e]
    rw [C.comp_assoc, C.comp_assoc, C.comp_assoc]
    rw [← C.comp_assoc φ ψ, hφψ, C.id_comp]
    rw [← C.comp_assoc (C.fst A B) (C.inl A B), C.fst_inl, C.id_comp]
  rcases hidem e he_idem with he0 | he1
  · left
    have h0 : C.comp (C.fst A B) (C.comp φ (C.comp e (C.comp ψ (C.inl A B)))) = C.zero_hom A A := by
      rw [he0, C.zero_comp, C.comp_zero, C.comp_zero]
    have h1 : C.comp (C.fst A B) (C.comp φ (C.comp e (C.comp ψ (C.inl A B)))) = C.id A := by
      dsimp only [e]
      simp only [C.comp_assoc]
      rw [← C.comp_assoc φ ψ, hφψ, C.id_comp]
      rw [← C.comp_assoc φ ψ, hφψ, C.id_comp]
      rw [← C.comp_assoc (C.fst A B) (C.inl A B), C.fst_inl, C.id_comp]
    exact h1.symm.trans h0
  · right
    calc C.id B = C.comp (C.snd A B) (C.inr A B) := (C.snd_inr A B).symm
      _ = C.comp (C.snd A B) (C.comp (C.comp φ ψ) (C.inr A B)) := by rw [hφψ, C.id_comp]
      _ = C.comp (C.snd A B) (C.comp φ (C.comp (C.id E) (C.comp ψ (C.inr A B)))) := by
            rw [C.id_comp, C.comp_assoc]
      _ = C.comp (C.snd A B) (C.comp φ (C.comp e (C.comp ψ (C.inr A B)))) := by rw [he1]
      _ = C.comp (C.comp (C.snd A B) (C.comp φ ψ))
            (C.comp (C.inl A B) (C.comp (C.fst A B) (C.comp (C.comp φ ψ) (C.inr A B)))) := by
            dsimp only [e]
            rw [C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc, C.comp_assoc]
      _ = C.comp (C.comp (C.snd A B) (C.inl A B))
            (C.comp (C.fst A B) (C.inr A B)) := by
            rw [hφψ, C.comp_id, C.id_comp, C.comp_assoc]
      _ = C.zero_hom B B := by rw [C.snd_inl, C.zero_comp]

private lemma iso_simple_of_indecomposable_directSum (C : PreAbCat k) {E : C.Obj}
    (hInd : C.IsIndecomposable E) (hDS : C.IsDirectSumOfSimples E) :
    ∃ S : C.Obj, C.IsSimple S ∧ C.Iso E S := by
  cases hDS with
  | zero h0 => exact False.elim (hInd.1 h0)
  | cons hS _hE' hiso =>
    rename_i S E'
    rcases hInd.2 S E' hiso with hS0 | hE'0
    · exact False.elim (hS.1 hS0)
    · rcases hiso with ⟨φ, ψ, hψφ, hφψ⟩
      refine ⟨S, hS, C.comp (C.fst S E') φ, C.comp ψ (C.inl S E'), ?_, ?_⟩
      · have h0 : C.comp (C.inr S E') (C.snd S E') = C.zero_hom (C.biprod S E') (C.biprod S E') := by
          rw [zero_of_isZero_cod C hE'0 (C.snd S E'), C.comp_zero]
        have h1 : C.comp (C.inl S E') (C.fst S E') = C.id (C.biprod S E') := by
          rw [← C.add_zero (C.comp (C.inl S E') (C.fst S E')), ← h0, C.inl_fst_add_inr_snd]
        rw [C.comp_assoc, ← C.comp_assoc (C.inl S E'), h1, C.id_comp, hψφ]
      · rw [C.comp_assoc, ← C.comp_assoc φ ψ, hφψ, C.id_comp, C.fst_inl]

end AbelianTheory

/-! ## Part 3: Concrete Indecomposable Length-3 Example in `Rep_k(1 → 2 ← 3)` -/

section ConcreteA3

variable (k : Type) [Field k]

private lemma k_one_ne_zero : (1 : k) ≠ 0 := by
  intro h
  rcases Nontrivial.exists_pair_ne (α := k) with ⟨x, y, hxy⟩
  have hx : x = 0 := by
    calc x = 1 * x := (one_mul x).symm
      _ = 0 * x := by rw [h]
      _ = 0 := zero_mul x
  have hy : y = 0 := by
    calc y = 1 * y := (one_mul y).symm
      _ = 0 * y := by rw [h]
      _ = 0 := zero_mul y
  exact hxy (hx.trans hy.symm)

private lemma k_inv_mul (a : k) (ha : a ≠ 0) : a⁻¹ * a = 1 := by
  rw [mul_comm]
  exact DivisionRing.mul_inv_cancel a ha

private structure KVec where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  smul : k → carrier → carrier
  add_assoc : ∀ x y z, add (add x y) z = add x (add y z)
  add_comm : ∀ x y, add x y = add y x
  add_zero : ∀ x, add x zero = x
  add_neg : ∀ x, add x (neg x) = zero
  one_smul : ∀ x, smul 1 x = x
  mul_smul : ∀ a b x, smul (a * b) x = smul a (smul b x)
  smul_add : ∀ a x y, smul a (add x y) = add (smul a x) (smul a y)
  add_smul : ∀ a b x, smul (a + b) x = add (smul a x) (smul b x)

private lemma kvec_zero_add {V : KVec k} (x : V.carrier) : V.add V.zero x = x := by
  rw [V.add_comm, V.add_zero]

private lemma kvec_neg_add {V : KVec k} (x : V.carrier) : V.add (V.neg x) x = V.zero := by
  rw [V.add_comm, V.add_neg]

private lemma kvec_add_right_cancel {V : KVec k} {x y z : V.carrier}
    (h : V.add x z = V.add y z) : x = y := by
  calc x = V.add x V.zero := (V.add_zero x).symm
    _ = V.add x (V.add z (V.neg z)) := by rw [V.add_neg]
    _ = V.add (V.add x z) (V.neg z) := (V.add_assoc x z (V.neg z)).symm
    _ = V.add (V.add y z) (V.neg z) := by rw [h]
    _ = V.add y (V.add z (V.neg z)) := V.add_assoc y z (V.neg z)
    _ = V.add y V.zero := by rw [V.add_neg]
    _ = y := V.add_zero y

private lemma kvec_eq_of_sub_zero {V : KVec k} {x y : V.carrier}
    (h : V.add x (V.neg y) = V.zero) : x = y := by
  apply kvec_add_right_cancel k (z := V.neg y)
  rw [h, V.add_neg]

private lemma kvec_zero_smul {V : KVec k} (x : V.carrier) : V.smul 0 x = V.zero := by
  apply kvec_add_right_cancel k (z := V.smul 0 x)
  rw [← V.add_smul, zero_add, kvec_zero_add]

private lemma kvec_smul_zero {V : KVec k} (a : k) : V.smul a V.zero = V.zero := by
  apply kvec_add_right_cancel k (z := V.smul a V.zero)
  rw [← V.smul_add, V.add_zero, kvec_zero_add]

private lemma kvec_neg_add_distrib {V : KVec k} (x y : V.carrier) :
    V.neg (V.add x y) = V.add (V.neg x) (V.neg y) := by
  apply kvec_add_right_cancel k (z := V.add x y)
  rw [kvec_neg_add]
  calc V.zero = V.add V.zero V.zero := (V.add_zero V.zero).symm
    _ = V.add (V.add (V.neg x) x) (V.add (V.neg y) y) := by rw [kvec_neg_add, kvec_neg_add]
    _ = V.add (V.neg x) (V.add x (V.add (V.neg y) y)) := V.add_assoc _ _ _
    _ = V.add (V.neg x) (V.add (V.add x (V.neg y)) y) := by rw [← V.add_assoc x]
    _ = V.add (V.neg x) (V.add (V.add (V.neg y) x) y) := by rw [V.add_comm x (V.neg y)]
    _ = V.add (V.neg x) (V.add (V.neg y) (V.add x y)) := by rw [V.add_assoc (V.neg y)]
    _ = V.add (V.add (V.neg x) (V.neg y)) (V.add x y) := (V.add_assoc _ _ _).symm

private lemma kvec_neg_zero {V : KVec k} : V.neg V.zero = V.zero := by
  apply kvec_add_right_cancel k (z := V.zero)
  rw [kvec_neg_add, V.add_zero]

private lemma kvec_neg_neg {V : KVec k} (x : V.carrier) : V.neg (V.neg x) = x := by
  apply kvec_add_right_cancel k (z := V.neg x)
  rw [kvec_neg_add, V.add_neg]

private lemma kvec_smul_neg {V : KVec k} (a : k) (x : V.carrier) :
    V.smul a (V.neg x) = V.neg (V.smul a x) := by
  apply kvec_add_right_cancel k (z := V.smul a x)
  rw [← V.smul_add, kvec_neg_add, kvec_smul_zero, kvec_neg_add]

private structure KLin (V W : KVec k) where
  toFun : V.carrier → W.carrier
  map_add : ∀ x y, toFun (V.add x y) = W.add (toFun x) (toFun y)
  map_smul : ∀ a x, toFun (V.smul a x) = W.smul a (toFun x)

private lemma klin_ext {V W : KVec k} {f g : KLin k V W} (h : ∀ x, f.toFun x = g.toFun x) :
    f = g := by
  cases f; cases g
  congr
  funext x
  exact h x

private lemma klin_map_zero {V W : KVec k} (f : KLin k V W) : f.toFun V.zero = W.zero := by
  apply kvec_add_right_cancel k (z := f.toFun V.zero)
  rw [← f.map_add, V.add_zero, kvec_zero_add]

private lemma klin_map_neg {V W : KVec k} (f : KLin k V W) (x : V.carrier) :
    f.toFun (V.neg x) = W.neg (f.toFun x) := by
  apply kvec_add_right_cancel k (z := f.toFun x)
  rw [← f.map_add, kvec_neg_add, klin_map_zero, kvec_neg_add]

private def klinId (V : KVec k) : KLin k V V :=
  ⟨fun x => x, fun _ _ => rfl, fun _ _ => rfl⟩

private def klinComp {U V W : KVec k} (g : KLin k V W) (f : KLin k U V) : KLin k U W :=
  ⟨fun x => g.toFun (f.toFun x),
   fun x y => by rw [f.map_add, g.map_add],
   fun a x => by rw [f.map_smul, g.map_smul]⟩

private def klinZero (V W : KVec k) : KLin k V W :=
  ⟨fun _ => W.zero,
   fun _ _ => (W.add_zero W.zero).symm,
   fun a _ => (kvec_smul_zero k a).symm⟩

private def klinAdd {V W : KVec k} (f g : KLin k V W) : KLin k V W :=
  ⟨fun x => W.add (f.toFun x) (g.toFun x),
   fun x y => by
     rw [f.map_add, g.map_add]
     calc W.add (W.add (f.toFun x) (f.toFun y)) (W.add (g.toFun x) (g.toFun y))
         = W.add (f.toFun x) (W.add (f.toFun y) (W.add (g.toFun x) (g.toFun y))) := W.add_assoc _ _ _
       _ = W.add (f.toFun x) (W.add (W.add (f.toFun y) (g.toFun x)) (g.toFun y)) := by rw [← W.add_assoc (f.toFun y)]
       _ = W.add (f.toFun x) (W.add (W.add (g.toFun x) (f.toFun y)) (g.toFun y)) := by rw [W.add_comm (f.toFun y)]
       _ = W.add (f.toFun x) (W.add (g.toFun x) (W.add (f.toFun y) (g.toFun y))) := by rw [W.add_assoc (g.toFun x)]
       _ = W.add (W.add (f.toFun x) (g.toFun x)) (W.add (f.toFun y) (g.toFun y)) := (W.add_assoc _ _ _).symm,
   fun a x => by rw [f.map_smul, g.map_smul, W.smul_add]⟩

private def klinNeg {V W : KVec k} (f : KLin k V W) : KLin k V W :=
  ⟨fun x => W.neg (f.toFun x),
   fun x y => by rw [f.map_add, kvec_neg_add_distrib],
   fun a x => by rw [f.map_smul, kvec_smul_neg]⟩

private def klinSmul {V W : KVec k} (c : k) (f : KLin k V W) : KLin k V W :=
  ⟨fun x => W.smul c (f.toFun x),
   fun x y => by rw [f.map_add, W.smul_add],
   fun a x => by rw [f.map_smul, ← W.mul_smul, mul_comm, W.mul_smul]⟩

private abbrev kvecZero : KVec k where
  carrier := PUnit
  zero := PUnit.unit
  add _ _ := PUnit.unit
  neg _ := PUnit.unit
  smul _ _ := PUnit.unit
  add_assoc _ _ _ := rfl
  add_comm _ _ := rfl
  add_zero _ := rfl
  add_neg _ := rfl
  one_smul _ := rfl
  mul_smul _ _ _ := rfl
  smul_add _ _ _ := rfl
  add_smul _ _ _ := rfl

private abbrev kvecBase : KVec k where
  carrier := k
  zero := 0
  add := (· + ·)
  neg := (- ·)
  smul := (· * ·)
  add_assoc := add_assoc
  add_comm := add_comm
  add_zero := add_zero
  add_neg := add_neg_cancel
  one_smul := one_mul
  mul_smul := mul_assoc
  smul_add := mul_add
  add_smul := add_mul

private def kvecProd (V W : KVec k) : KVec k where
  carrier := V.carrier × W.carrier
  zero := (V.zero, W.zero)
  add p q := (V.add p.1 q.1, W.add p.2 q.2)
  neg p := (V.neg p.1, W.neg p.2)
  smul a p := (V.smul a p.1, W.smul a p.2)
  add_assoc p q r := Prod.ext (V.add_assoc p.1 q.1 r.1) (W.add_assoc p.2 q.2 r.2)
  add_comm p q := Prod.ext (V.add_comm p.1 q.1) (W.add_comm p.2 q.2)
  add_zero p := Prod.ext (V.add_zero p.1) (W.add_zero p.2)
  add_neg p := Prod.ext (V.add_neg p.1) (W.add_neg p.2)
  one_smul p := Prod.ext (V.one_smul p.1) (W.one_smul p.2)
  mul_smul a b p := Prod.ext (V.mul_smul a b p.1) (W.mul_smul a b p.2)
  smul_add a p q := Prod.ext (V.smul_add a p.1 q.1) (W.smul_add a p.2 q.2)
  add_smul a b p := Prod.ext (V.add_smul a b p.1) (W.add_smul a b p.2)

private def kvecKer {V W : KVec k} (f : KLin k V W) : KVec k where
  carrier := { v : V.carrier // f.toFun v = W.zero }
  zero := ⟨V.zero, klin_map_zero k f⟩
  add p q := ⟨V.add p.1 q.1, by rw [f.map_add, p.2, q.2, W.add_zero]⟩
  neg p := ⟨V.neg p.1, by rw [klin_map_neg, p.2, kvec_neg_zero]⟩
  smul a p := ⟨V.smul a p.1, by rw [f.map_smul, p.2, kvec_smul_zero]⟩
  add_assoc p q r := Subtype.ext (V.add_assoc p.1 q.1 r.1)
  add_comm p q := Subtype.ext (V.add_comm p.1 q.1)
  add_zero p := Subtype.ext (V.add_zero p.1)
  add_neg p := Subtype.ext (V.add_neg p.1)
  one_smul p := Subtype.ext (V.one_smul p.1)
  mul_smul a b p := Subtype.ext (V.mul_smul a b p.1)
  smul_add a p q := Subtype.ext (V.smul_add a p.1 q.1)
  add_smul a b p := Subtype.ext (V.add_smul a b p.1)

private def kvecKerIncl {V W : KVec k} (f : KLin k V W) : KLin k (kvecKer k f) V :=
  ⟨fun p => p.1, fun _ _ => rfl, fun _ _ => rfl⟩

private abbrev cokerSetoid {V W : KVec k} (f : KLin k V W) : Setoid W.carrier where
  r x y := ∃ v : V.carrier, f.toFun v = W.add x (W.neg y)
  iseqv :=
    { refl := fun x => ⟨V.zero, by rw [klin_map_zero, W.add_neg]⟩
      symm := fun {x y} ⟨v, hv⟩ => ⟨V.neg v, by
        rw [klin_map_neg, hv, kvec_neg_add_distrib, kvec_neg_neg, W.add_comm]⟩
      trans := fun {x y z} ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ => ⟨V.add v₁ v₂, by
        rw [f.map_add, hv₁, hv₂]
        calc W.add (W.add x (W.neg y)) (W.add y (W.neg z))
            = W.add x (W.add (W.neg y) (W.add y (W.neg z))) := W.add_assoc _ _ _
          _ = W.add x (W.add (W.add (W.neg y) y) (W.neg z)) := by rw [← W.add_assoc (W.neg y)]
          _ = W.add x (W.add W.zero (W.neg z)) := by rw [kvec_neg_add]
          _ = W.add x (W.neg z) := by rw [kvec_zero_add]⟩ }

private abbrev kvecCoker {V W : KVec k} (f : KLin k V W) : KVec k where
  carrier := Quotient (cokerSetoid k f)
  zero := Quotient.mk (cokerSetoid k f) W.zero
  add := Quotient.lift₂ (s₁ := cokerSetoid k f) (s₂ := cokerSetoid k f)
    (fun x y => Quotient.mk (cokerSetoid k f) (W.add x y))
    (fun x₁ y₁ x₂ y₂ h₁ h₂ => by
      rcases h₁ with ⟨v₁, hv₁⟩
      rcases h₂ with ⟨v₂, hv₂⟩
      apply @Quot.sound _ (cokerSetoid k f).r
      refine ⟨V.add v₁ v₂, ?_⟩
      rw [f.map_add, hv₁, hv₂, kvec_neg_add_distrib]
      calc W.add (W.add x₁ (W.neg x₂)) (W.add y₁ (W.neg y₂))
          = W.add x₁ (W.add (W.neg x₂) (W.add y₁ (W.neg y₂))) := W.add_assoc _ _ _
        _ = W.add x₁ (W.add (W.add (W.neg x₂) y₁) (W.neg y₂)) := by rw [← W.add_assoc (W.neg x₂)]
        _ = W.add x₁ (W.add (W.add y₁ (W.neg x₂)) (W.neg y₂)) := by rw [W.add_comm (W.neg x₂)]
        _ = W.add x₁ (W.add y₁ (W.add (W.neg x₂) (W.neg y₂))) := by rw [W.add_assoc y₁]
        _ = W.add (W.add x₁ y₁) (W.add (W.neg x₂) (W.neg y₂)) := (W.add_assoc _ _ _).symm)
  neg := Quotient.lift (s := cokerSetoid k f)
    (fun x => Quotient.mk (cokerSetoid k f) (W.neg x))
    (fun x₁ x₂ h => by
      rcases h with ⟨v, hv⟩
      apply @Quot.sound _ (cokerSetoid k f).r
      exact ⟨V.neg v, by rw [klin_map_neg, hv, kvec_neg_add_distrib]⟩)
  smul a := Quotient.lift (s := cokerSetoid k f)
    (fun x => Quotient.mk (cokerSetoid k f) (W.smul a x))
    (fun x₁ x₂ h => by
      rcases h with ⟨v, hv⟩
      apply @Quot.sound _ (cokerSetoid k f).r
      exact ⟨V.smul a v, by rw [f.map_smul, hv, W.smul_add, kvec_smul_neg]⟩)
  add_assoc x y z := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    induction z using Quotient.ind with | _ c =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.add_assoc a b c)
  add_comm x y := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.add_comm a b)
  add_zero x := by
    induction x using Quotient.ind with | _ a =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.add_zero a)
  add_neg x := by
    induction x using Quotient.ind with | _ a =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.add_neg a)
  one_smul x := by
    induction x using Quotient.ind with | _ a =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.one_smul a)
  mul_smul r s x := by
    induction x using Quotient.ind with | _ a =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.mul_smul r s a)
  smul_add r x y := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.smul_add r a b)
  add_smul r s x := by
    induction x using Quotient.ind with | _ a =>
    exact congrArg (Quotient.mk (cokerSetoid k f)) (W.add_smul r s a)

private abbrev kvecCokerProj {V W : KVec k} (f : KLin k V W) : KLin k W (kvecCoker k f) :=
  ⟨Quotient.mk (cokerSetoid k f), fun _ _ => rfl, fun _ _ => rfl⟩

/-- Representations of the `A₃` quiver `1 → 2 ← 3` over `k`. -/
private structure A3Rep where
  V₁ : KVec k
  V₂ : KVec k
  V₃ : KVec k
  a : KLin k V₁ V₂
  b : KLin k V₃ V₂

private structure A3Hom (X Y : A3Rep k) where
  f₁ : KLin k X.V₁ Y.V₁
  f₂ : KLin k X.V₂ Y.V₂
  f₃ : KLin k X.V₃ Y.V₃
  comm_a : klinComp k f₂ X.a = klinComp k Y.a f₁
  comm_b : klinComp k f₂ X.b = klinComp k Y.b f₃

private lemma a3hom_ext {X Y : A3Rep k} {φ ψ : A3Hom k X Y}
    (h1 : φ.f₁ = ψ.f₁) (h2 : φ.f₂ = ψ.f₂) (h3 : φ.f₃ = ψ.f₃) : φ = ψ := by
  cases φ; cases ψ
  simp only at h1 h2 h3
  subst h1; subst h2; subst h3
  rfl

private def a3PreAbCat : PreAbCat k where
  Obj := A3Rep k
  Hom := A3Hom k
  zero_obj := ⟨kvecZero k, kvecZero k, kvecZero k, klinZero k _ _, klinZero k _ _⟩
  id X := ⟨klinId k X.V₁, klinId k X.V₂, klinId k X.V₃,
    klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩
  comp {X Y Z} ψ φ := ⟨klinComp k ψ.f₁ φ.f₁, klinComp k ψ.f₂ φ.f₂, klinComp k ψ.f₃ φ.f₃,
    klin_ext k fun x => by
      change ψ.f₂.toFun (φ.f₂.toFun (X.a.toFun x)) = Z.a.toFun (ψ.f₁.toFun (φ.f₁.toFun x))
      have h1 := congrArg (fun m => m.toFun x) φ.comm_a
      have h2 := congrArg (fun m => m.toFun (φ.f₁.toFun x)) ψ.comm_a
      dsimp only [klinComp] at h1 h2
      rw [h1, h2],
    klin_ext k fun x => by
      change ψ.f₂.toFun (φ.f₂.toFun (X.b.toFun x)) = Z.b.toFun (ψ.f₃.toFun (φ.f₃.toFun x))
      have h1 := congrArg (fun m => m.toFun x) φ.comm_b
      have h2 := congrArg (fun m => m.toFun (φ.f₃.toFun x)) ψ.comm_b
      dsimp only [klinComp] at h1 h2
      rw [h1, h2]⟩
  zero_hom X Y := ⟨klinZero k X.V₁ Y.V₁, klinZero k X.V₂ Y.V₂, klinZero k X.V₃ Y.V₃,
    klin_ext k fun _ => (klin_map_zero k Y.a).symm,
    klin_ext k fun _ => (klin_map_zero k Y.b).symm⟩
  add {X Y} φ ψ := ⟨klinAdd k φ.f₁ ψ.f₁, klinAdd k φ.f₂ ψ.f₂, klinAdd k φ.f₃ ψ.f₃,
    klin_ext k fun x => by
      have h1 := congrArg (fun m => m.toFun x) φ.comm_a
      have h2 := congrArg (fun m => m.toFun x) ψ.comm_a
      dsimp only [klinComp, klinAdd] at h1 h2 ⊢
      rw [h1, h2, ← Y.a.map_add],
    klin_ext k fun x => by
      have h1 := congrArg (fun m => m.toFun x) φ.comm_b
      have h2 := congrArg (fun m => m.toFun x) ψ.comm_b
      dsimp only [klinComp, klinAdd] at h1 h2 ⊢
      rw [h1, h2, ← Y.b.map_add]⟩
  neg φ := ⟨klinNeg k φ.f₁, klinNeg k φ.f₂, klinNeg k φ.f₃,
    klin_ext k fun x => by
      have h1 := congrArg (fun m => m.toFun x) φ.comm_a
      dsimp only [klinComp, klinNeg] at h1 ⊢
      rw [h1, ← klin_map_neg],
    klin_ext k fun x => by
      have h1 := congrArg (fun m => m.toFun x) φ.comm_b
      dsimp only [klinComp, klinNeg] at h1 ⊢
      rw [h1, ← klin_map_neg]⟩
  smul {X Y} c φ := ⟨klinSmul k c φ.f₁, klinSmul k c φ.f₂, klinSmul k c φ.f₃,
    klin_ext k fun x => by
      have h1 := congrArg (fun m => m.toFun x) φ.comm_a
      dsimp only [klinComp, klinSmul] at h1 ⊢
      rw [h1, ← Y.a.map_smul],
    klin_ext k fun x => by
      have h1 := congrArg (fun m => m.toFun x) φ.comm_b
      dsimp only [klinComp, klinSmul] at h1 ⊢
      rw [h1, ← Y.b.map_smul]⟩
  comp_id _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  id_comp _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  comp_assoc _ _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  add_assoc {_ Y} _ _ _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.add_assoc _ _ _)
    (klin_ext k fun _ => Y.V₂.add_assoc _ _ _)
    (klin_ext k fun _ => Y.V₃.add_assoc _ _ _)
  add_comm {_ Y} _ _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.add_comm _ _)
    (klin_ext k fun _ => Y.V₂.add_comm _ _)
    (klin_ext k fun _ => Y.V₃.add_comm _ _)
  add_zero {_ Y} _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.add_zero _)
    (klin_ext k fun _ => Y.V₂.add_zero _)
    (klin_ext k fun _ => Y.V₃.add_zero _)
  add_neg_cancel {_ Y} _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.add_neg _)
    (klin_ext k fun _ => Y.V₂.add_neg _)
    (klin_ext k fun _ => Y.V₃.add_neg _)
  comp_add h _ _ := a3hom_ext k
    (klin_ext k fun _ => h.f₁.map_add _ _)
    (klin_ext k fun _ => h.f₂.map_add _ _)
    (klin_ext k fun _ => h.f₃.map_add _ _)
  add_comp _ _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  comp_zero h := a3hom_ext k
    (klin_ext k fun _ => klin_map_zero k h.f₁)
    (klin_ext k fun _ => klin_map_zero k h.f₂)
    (klin_ext k fun _ => klin_map_zero k h.f₃)
  zero_comp _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  one_smul {_ Y} _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.one_smul _)
    (klin_ext k fun _ => Y.V₂.one_smul _)
    (klin_ext k fun _ => Y.V₃.one_smul _)
  mul_smul {_ Y} a b _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.mul_smul a b _)
    (klin_ext k fun _ => Y.V₂.mul_smul a b _)
    (klin_ext k fun _ => Y.V₃.mul_smul a b _)
  smul_add {_ Y} a _ _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.smul_add a _ _)
    (klin_ext k fun _ => Y.V₂.smul_add a _ _)
    (klin_ext k fun _ => Y.V₃.smul_add a _ _)
  add_smul {_ Y} a b _ := a3hom_ext k
    (klin_ext k fun _ => Y.V₁.add_smul a b _)
    (klin_ext k fun _ => Y.V₂.add_smul a b _)
    (klin_ext k fun _ => Y.V₃.add_smul a b _)
  comp_smul h a _ := a3hom_ext k
    (klin_ext k fun _ => h.f₁.map_smul a _)
    (klin_ext k fun _ => h.f₂.map_smul a _)
    (klin_ext k fun _ => h.f₃.map_smul a _)
  smul_comp _ _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  zero_obj_to _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  zero_obj_from φ := a3hom_ext k
    (klin_ext k fun x => by cases x; exact klin_map_zero k φ.f₁)
    (klin_ext k fun x => by cases x; exact klin_map_zero k φ.f₂)
    (klin_ext k fun x => by cases x; exact klin_map_zero k φ.f₃)
  biprod X Y :=
    { V₁ := kvecProd k X.V₁ Y.V₁
      V₂ := kvecProd k X.V₂ Y.V₂
      V₃ := kvecProd k X.V₃ Y.V₃
      a := ⟨fun p => (X.a.toFun p.1, Y.a.toFun p.2),
            fun p q => Prod.ext (X.a.map_add p.1 q.1) (Y.a.map_add p.2 q.2),
            fun c p => Prod.ext (X.a.map_smul c p.1) (Y.a.map_smul c p.2)⟩
      b := ⟨fun p => (X.b.toFun p.1, Y.b.toFun p.2),
            fun p q => Prod.ext (X.b.map_add p.1 q.1) (Y.b.map_add p.2 q.2),
            fun c p => Prod.ext (X.b.map_smul c p.1) (Y.b.map_smul c p.2)⟩ }
  inl X Y :=
    { f₁ := ⟨fun x => (x, Y.V₁.zero), fun _ _ => Prod.ext rfl (Y.V₁.add_zero _).symm,
             fun c _ => Prod.ext rfl (kvec_smul_zero k c).symm⟩
      f₂ := ⟨fun x => (x, Y.V₂.zero), fun _ _ => Prod.ext rfl (Y.V₂.add_zero _).symm,
             fun c _ => Prod.ext rfl (kvec_smul_zero k c).symm⟩
      f₃ := ⟨fun x => (x, Y.V₃.zero), fun _ _ => Prod.ext rfl (Y.V₃.add_zero _).symm,
             fun c _ => Prod.ext rfl (kvec_smul_zero k c).symm⟩
      comm_a := klin_ext k fun _ => Prod.ext rfl (klin_map_zero k Y.a).symm
      comm_b := klin_ext k fun _ => Prod.ext rfl (klin_map_zero k Y.b).symm }
  inr X Y :=
    { f₁ := ⟨fun y => (X.V₁.zero, y), fun _ _ => Prod.ext (X.V₁.add_zero _).symm rfl,
             fun c _ => Prod.ext (kvec_smul_zero k c).symm rfl⟩
      f₂ := ⟨fun y => (X.V₂.zero, y), fun _ _ => Prod.ext (X.V₂.add_zero _).symm rfl,
             fun c _ => Prod.ext (kvec_smul_zero k c).symm rfl⟩
      f₃ := ⟨fun y => (X.V₃.zero, y), fun _ _ => Prod.ext (X.V₃.add_zero _).symm rfl,
             fun c _ => Prod.ext (kvec_smul_zero k c).symm rfl⟩
      comm_a := klin_ext k fun _ => Prod.ext (klin_map_zero k X.a).symm rfl
      comm_b := klin_ext k fun _ => Prod.ext (klin_map_zero k X.b).symm rfl }
  fst X Y :=
    { f₁ := ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
      f₂ := ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
      f₃ := ⟨Prod.fst, fun _ _ => rfl, fun _ _ => rfl⟩
      comm_a := klin_ext k fun _ => rfl
      comm_b := klin_ext k fun _ => rfl }
  snd X Y :=
    { f₁ := ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩
      f₂ := ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩
      f₃ := ⟨Prod.snd, fun _ _ => rfl, fun _ _ => rfl⟩
      comm_a := klin_ext k fun _ => rfl
      comm_b := klin_ext k fun _ => rfl }
  fst_inl _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  snd_inr _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  fst_inr _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  snd_inl _ _ := a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
  inl_fst_add_inr_snd X Y := a3hom_ext k
    (klin_ext k fun p => Prod.ext (X.V₁.add_zero p.1) (kvec_zero_add k p.2))
    (klin_ext k fun p => Prod.ext (X.V₂.add_zero p.1) (kvec_zero_add k p.2))
    (klin_ext k fun p => Prod.ext (X.V₃.add_zero p.1) (kvec_zero_add k p.2))

private def a3KerObj {X Y : A3Rep k} (φ : A3Hom k X Y) : A3Rep k where
  V₁ := kvecKer k φ.f₁
  V₂ := kvecKer k φ.f₂
  V₃ := kvecKer k φ.f₃
  a := ⟨fun p => ⟨X.a.toFun p.1, by
          have h := congrArg (fun m => m.toFun p.1) φ.comm_a
          dsimp only [klinComp] at h
          rw [h, p.2, klin_map_zero]⟩,
        fun _ _ => Subtype.ext (X.a.map_add _ _),
        fun _ _ => Subtype.ext (X.a.map_smul _ _)⟩
  b := ⟨fun p => ⟨X.b.toFun p.1, by
          have h := congrArg (fun m => m.toFun p.1) φ.comm_b
          dsimp only [klinComp] at h
          rw [h, p.2, klin_map_zero]⟩,
        fun _ _ => Subtype.ext (X.b.map_add _ _),
        fun _ _ => Subtype.ext (X.b.map_smul _ _)⟩

private def a3KerIncl {X Y : A3Rep k} (φ : A3Hom k X Y) : A3Hom k (a3KerObj k φ) X :=
  ⟨kvecKerIncl k φ.f₁, kvecKerIncl k φ.f₂, kvecKerIncl k φ.f₃,
   klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩

private lemma a3Ker_isKernel {X Y : A3Rep k} (φ : A3Hom k X Y) :
    (a3PreAbCat k).IsKernel (a3KerIncl k φ) φ := by
  refine ⟨a3hom_ext k (klin_ext k fun p => p.2) (klin_ext k fun p => p.2) (klin_ext k fun p => p.2), ?_⟩
  intro W ψ hψ
  have h1 : ∀ x, φ.f₁.toFun (ψ.f₁.toFun x) = Y.V₁.zero :=
    fun x => congrArg (fun m : A3Hom k W Y => m.f₁.toFun x) hψ
  have h2 : ∀ x, φ.f₂.toFun (ψ.f₂.toFun x) = Y.V₂.zero :=
    fun x => congrArg (fun m : A3Hom k W Y => m.f₂.toFun x) hψ
  have h3 : ∀ x, φ.f₃.toFun (ψ.f₃.toFun x) = Y.V₃.zero :=
    fun x => congrArg (fun m : A3Hom k W Y => m.f₃.toFun x) hψ
  refine ⟨⟨⟨fun x => ⟨ψ.f₁.toFun x, h1 x⟩,
            fun _ _ => Subtype.ext (ψ.f₁.map_add _ _),
            fun _ _ => Subtype.ext (ψ.f₁.map_smul _ _)⟩,
           ⟨fun x => ⟨ψ.f₂.toFun x, h2 x⟩,
            fun _ _ => Subtype.ext (ψ.f₂.map_add _ _),
            fun _ _ => Subtype.ext (ψ.f₂.map_smul _ _)⟩,
           ⟨fun x => ⟨ψ.f₃.toFun x, h3 x⟩,
            fun _ _ => Subtype.ext (ψ.f₃.map_add _ _),
            fun _ _ => Subtype.ext (ψ.f₃.map_smul _ _)⟩,
           klin_ext k fun x => Subtype.ext (congrArg (fun m => m.toFun x) ψ.comm_a),
           klin_ext k fun x => Subtype.ext (congrArg (fun m => m.toFun x) ψ.comm_b)⟩,
    a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
    fun u hu => a3hom_ext k
      (klin_ext k fun x => Subtype.ext (congrArg (fun m : A3Hom k W X => m.f₁.toFun x) hu))
      (klin_ext k fun x => Subtype.ext (congrArg (fun m : A3Hom k W X => m.f₂.toFun x) hu))
      (klin_ext k fun x => Subtype.ext (congrArg (fun m : A3Hom k W X => m.f₃.toFun x) hu))⟩

private def kvecCokerMap {U V W Z : KVec k}
    (f : KLin k U W) (g : KLin k V Z) (h₁ : KLin k U V) (h₂ : KLin k W Z)
    (hcomm : klinComp k g h₁ = klinComp k h₂ f) :
    KLin k (kvecCoker k f) (kvecCoker k g) where
  toFun := Quotient.lift (s := cokerSetoid k f)
    (fun x => Quotient.mk (cokerSetoid k g) (h₂.toFun x))
    (fun x₁ x₂ h => by
      rcases h with ⟨v, hv⟩
      apply @Quot.sound _ (cokerSetoid k g).r
      refine ⟨h₁.toFun v, ?_⟩
      have hc := congrArg (fun m => m.toFun v) hcomm
      dsimp only [klinComp] at hc
      rw [hc, hv, h₂.map_add, klin_map_neg])
  map_add x y := by
    induction x using Quotient.ind with | _ a =>
    induction y using Quotient.ind with | _ b =>
    exact congrArg (Quotient.mk (cokerSetoid k g)) (h₂.map_add a b)
  map_smul c x := by
    induction x using Quotient.ind with | _ a =>
    exact congrArg (Quotient.mk (cokerSetoid k g)) (h₂.map_smul c a)

private abbrev a3CokerObj {X Y : A3Rep k} (φ : A3Hom k X Y) : A3Rep k where
  V₁ := kvecCoker k φ.f₁
  V₂ := kvecCoker k φ.f₂
  V₃ := kvecCoker k φ.f₃
  a := kvecCokerMap k φ.f₁ φ.f₂ X.a Y.a φ.comm_a
  b := kvecCokerMap k φ.f₃ φ.f₂ X.b Y.b φ.comm_b

private abbrev a3CokerProj {X Y : A3Rep k} (φ : A3Hom k X Y) : A3Hom k Y (a3CokerObj k φ) :=
  ⟨kvecCokerProj k φ.f₁, kvecCokerProj k φ.f₂, kvecCokerProj k φ.f₃,
   klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩

private lemma a3Coker_isCokernel {X Y : A3Rep k} (φ : A3Hom k X Y) :
    (a3PreAbCat k).IsCokernel φ (a3CokerProj k φ) := by
  refine ⟨a3hom_ext k
    (klin_ext k fun x => Quot.sound (r := (cokerSetoid k φ.f₁).r) ⟨x, by rw [kvec_neg_zero, Y.V₁.add_zero]⟩)
    (klin_ext k fun x => Quot.sound (r := (cokerSetoid k φ.f₂).r) ⟨x, by rw [kvec_neg_zero, Y.V₂.add_zero]⟩)
    (klin_ext k fun x => Quot.sound (r := (cokerSetoid k φ.f₃).r) ⟨x, by rw [kvec_neg_zero, Y.V₃.add_zero]⟩), ?_⟩
  intro W ψ hψ
  have h1 : ∀ x, ψ.f₁.toFun (φ.f₁.toFun x) = W.V₁.zero :=
    fun x => congrArg (fun m : A3Hom k X W => m.f₁.toFun x) hψ
  have h2 : ∀ x, ψ.f₂.toFun (φ.f₂.toFun x) = W.V₂.zero :=
    fun x => congrArg (fun m : A3Hom k X W => m.f₂.toFun x) hψ
  have h3 : ∀ x, ψ.f₃.toFun (φ.f₃.toFun x) = W.V₃.zero :=
    fun x => congrArg (fun m : A3Hom k X W => m.f₃.toFun x) hψ
  refine ⟨⟨⟨Quotient.lift (s := cokerSetoid k φ.f₁) ψ.f₁.toFun (fun x y h => by
              rcases h with ⟨v, hv⟩
              exact kvec_eq_of_sub_zero k (by rw [← klin_map_neg, ← ψ.f₁.map_add, ← hv, h1 v])),
            fun x y => by
              induction x using Quotient.ind with | _ a =>
              induction y using Quotient.ind with | _ b =>
              exact ψ.f₁.map_add a b,
            fun c x => by
              induction x using Quotient.ind with | _ a =>
              exact ψ.f₁.map_smul c a⟩,
           ⟨Quotient.lift (s := cokerSetoid k φ.f₂) ψ.f₂.toFun (fun x y h => by
              rcases h with ⟨v, hv⟩
              exact kvec_eq_of_sub_zero k (by rw [← klin_map_neg, ← ψ.f₂.map_add, ← hv, h2 v])),
            fun x y => by
              induction x using Quotient.ind with | _ a =>
              induction y using Quotient.ind with | _ b =>
              exact ψ.f₂.map_add a b,
            fun c x => by
              induction x using Quotient.ind with | _ a =>
              exact ψ.f₂.map_smul c a⟩,
           ⟨Quotient.lift (s := cokerSetoid k φ.f₃) ψ.f₃.toFun (fun x y h => by
              rcases h with ⟨v, hv⟩
              exact kvec_eq_of_sub_zero k (by rw [← klin_map_neg, ← ψ.f₃.map_add, ← hv, h3 v])),
            fun x y => by
              induction x using Quotient.ind with | _ a =>
              induction y using Quotient.ind with | _ b =>
              exact ψ.f₃.map_add a b,
            fun c x => by
              induction x using Quotient.ind with | _ a =>
              exact ψ.f₃.map_smul c a⟩,
           klin_ext k fun x => by
             induction x using Quotient.ind with | _ a =>
             exact congrArg (fun m => m.toFun a) ψ.comm_a,
           klin_ext k fun x => by
             induction x using Quotient.ind with | _ a =>
             exact congrArg (fun m => m.toFun a) ψ.comm_b⟩,
    a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
    fun u hu => a3hom_ext k
      (klin_ext k fun x => by
        induction x using Quotient.ind with | _ a =>
        exact congrArg (fun m : A3Hom k Y W => m.f₁.toFun a) hu)
      (klin_ext k fun x => by
        induction x using Quotient.ind with | _ a =>
        exact congrArg (fun m : A3Hom k Y W => m.f₂.toFun a) hu)
      (klin_ext k fun x => by
        induction x using Quotient.ind with | _ a =>
        exact congrArg (fun m : A3Hom k Y W => m.f₃.toFun a) hu)⟩

private lemma a3_inj_of_mono {X Y : A3Rep k} {φ : A3Hom k X Y}
    (hφ : (a3PreAbCat k).IsMono φ) :
    Function.Injective φ.f₁.toFun ∧ Function.Injective φ.f₂.toFun ∧ Function.Injective φ.f₃.toFun := by
  have hk0 : a3KerIncl k φ = (a3PreAbCat k).zero_hom (a3KerObj k φ) X := by
    apply hφ
    exact ((a3Ker_isKernel k φ).1).trans ((a3PreAbCat k).comp_zero φ).symm
  refine ⟨fun x y hxy => kvec_eq_of_sub_zero k ?_,
          fun x y hxy => kvec_eq_of_sub_zero k ?_,
          fun x y hxy => kvec_eq_of_sub_zero k ?_⟩
  · have hmem : φ.f₁.toFun (X.V₁.add x (X.V₁.neg y)) = Y.V₁.zero := by
      rw [φ.f₁.map_add, klin_map_neg, hxy, Y.V₁.add_neg]
    exact congrArg (fun m : A3Hom k (a3KerObj k φ) X => m.f₁.toFun ⟨X.V₁.add x (X.V₁.neg y), hmem⟩) hk0
  · have hmem : φ.f₂.toFun (X.V₂.add x (X.V₂.neg y)) = Y.V₂.zero := by
      rw [φ.f₂.map_add, klin_map_neg, hxy, Y.V₂.add_neg]
    exact congrArg (fun m : A3Hom k (a3KerObj k φ) X => m.f₂.toFun ⟨X.V₂.add x (X.V₂.neg y), hmem⟩) hk0
  · have hmem : φ.f₃.toFun (X.V₃.add x (X.V₃.neg y)) = Y.V₃.zero := by
      rw [φ.f₃.map_add, klin_map_neg, hxy, Y.V₃.add_neg]
    exact congrArg (fun m : A3Hom k (a3KerObj k φ) X => m.f₃.toFun ⟨X.V₃.add x (X.V₃.neg y), hmem⟩) hk0

private lemma a3_surj_of_epi {X Y : A3Rep k} {φ : A3Hom k X Y}
    (hφ : (a3PreAbCat k).IsEpi φ) :
    Function.Surjective φ.f₁.toFun ∧ Function.Surjective φ.f₂.toFun ∧ Function.Surjective φ.f₃.toFun := by
  have hc0 : a3CokerProj k φ = (a3PreAbCat k).zero_hom Y (a3CokerObj k φ) := by
    apply hφ
    exact ((a3Coker_isCokernel k φ).1).trans ((a3PreAbCat k).zero_comp φ).symm
  refine ⟨fun y => ?_, fun y => ?_, fun y => ?_⟩
  · have hq : Quotient.mk (cokerSetoid k φ.f₁) y = Quotient.mk (cokerSetoid k φ.f₁) Y.V₁.zero :=
      congrArg (fun m : A3Hom k Y (a3CokerObj k φ) => m.f₁.toFun y) hc0
    rcases Quotient.exact hq with ⟨x, hx⟩
    rw [kvec_neg_zero, Y.V₁.add_zero] at hx
    exact ⟨x, hx⟩
  · have hq : Quotient.mk (cokerSetoid k φ.f₂) y = Quotient.mk (cokerSetoid k φ.f₂) Y.V₂.zero :=
      congrArg (fun m : A3Hom k Y (a3CokerObj k φ) => m.f₂.toFun y) hc0
    rcases Quotient.exact hq with ⟨x, hx⟩
    rw [kvec_neg_zero, Y.V₂.add_zero] at hx
    exact ⟨x, hx⟩
  · have hq : Quotient.mk (cokerSetoid k φ.f₃) y = Quotient.mk (cokerSetoid k φ.f₃) Y.V₃.zero :=
      congrArg (fun m : A3Hom k Y (a3CokerObj k φ) => m.f₃.toFun y) hc0
    rcases Quotient.exact hq with ⟨x, hx⟩
    rw [kvec_neg_zero, Y.V₃.add_zero] at hx
    exact ⟨x, hx⟩

private noncomputable def klinInv {V W : KVec k} (f : KLin k V W)
    (hinj : Function.Injective f.toFun) (hsurj : Function.Surjective f.toFun) :
    KLin k W V :=
  let g : W.carrier → V.carrier := fun y => Classical.choose (hsurj y)
  have hfg : ∀ y, f.toFun (g y) = y := fun y => Classical.choose_spec (hsurj y)
  ⟨g,
   fun y₁ y₂ => hinj (by rw [f.map_add, hfg, hfg, hfg]),
   fun c y => hinj (by rw [f.map_smul, hfg, hfg])⟩

private lemma klinInv_left {V W : KVec k} (f : KLin k V W)
    (hinj : Function.Injective f.toFun) (hsurj : Function.Surjective f.toFun) (x : V.carrier) :
    (klinInv k f hinj hsurj).toFun (f.toFun x) = x :=
  hinj (Classical.choose_spec (hsurj (f.toFun x)))

private lemma klinInv_right {V W : KVec k} (f : KLin k V W)
    (hinj : Function.Injective f.toFun) (hsurj : Function.Surjective f.toFun) (y : W.carrier) :
    f.toFun ((klinInv k f hinj hsurj).toFun y) = y :=
  Classical.choose_spec (hsurj y)

private noncomputable def a3AbCat : AbCat k where
  toPreAbCat := a3PreAbCat k
  has_ker φ := ⟨a3KerObj k φ, a3KerIncl k φ, a3Ker_isKernel k φ⟩
  has_coker φ := ⟨a3CokerObj k φ, a3CokerProj k φ, a3Coker_isCokernel k φ⟩
  mono_is_ker {X Y} φ hφ := by
    rcases a3_inj_of_mono k hφ with ⟨hi1, hi2, hi3⟩
    refine ⟨a3CokerObj k φ, a3CokerProj k φ, hφ, epi_of_coker (a3PreAbCat k) (a3Coker_isCokernel k φ),
      ?_, a3Coker_isCokernel k φ⟩
    refine ⟨(a3Coker_isCokernel k φ).1, fun {W} ψ hψ => ?_⟩
    have ex1 : ∀ x, ∃ u, φ.f₁.toFun u = ψ.f₁.toFun x := fun x => by
      have hq : Quotient.mk (cokerSetoid k φ.f₁) (ψ.f₁.toFun x) =
          Quotient.mk (cokerSetoid k φ.f₁) Y.V₁.zero :=
        congrArg (fun m : A3Hom k W (a3CokerObj k φ) => m.f₁.toFun x) hψ
      rcases Quotient.exact hq with ⟨u, hu⟩
      rw [kvec_neg_zero, Y.V₁.add_zero] at hu
      exact ⟨u, hu⟩
    have ex2 : ∀ x, ∃ u, φ.f₂.toFun u = ψ.f₂.toFun x := fun x => by
      have hq : Quotient.mk (cokerSetoid k φ.f₂) (ψ.f₂.toFun x) =
          Quotient.mk (cokerSetoid k φ.f₂) Y.V₂.zero :=
        congrArg (fun m : A3Hom k W (a3CokerObj k φ) => m.f₂.toFun x) hψ
      rcases Quotient.exact hq with ⟨u, hu⟩
      rw [kvec_neg_zero, Y.V₂.add_zero] at hu
      exact ⟨u, hu⟩
    have ex3 : ∀ x, ∃ u, φ.f₃.toFun u = ψ.f₃.toFun x := fun x => by
      have hq : Quotient.mk (cokerSetoid k φ.f₃) (ψ.f₃.toFun x) =
          Quotient.mk (cokerSetoid k φ.f₃) Y.V₃.zero :=
        congrArg (fun m : A3Hom k W (a3CokerObj k φ) => m.f₃.toFun x) hψ
      rcases Quotient.exact hq with ⟨u, hu⟩
      rw [kvec_neg_zero, Y.V₃.add_zero] at hu
      exact ⟨u, hu⟩
    let u₁ : KLin k W.V₁ _ := ⟨fun x => Classical.choose (ex1 x),
      fun x y => hi1 (by rw [φ.f₁.map_add, Classical.choose_spec (ex1 _), Classical.choose_spec (ex1 _),
        Classical.choose_spec (ex1 _), ψ.f₁.map_add]),
      fun c x => hi1 (by rw [φ.f₁.map_smul, Classical.choose_spec (ex1 _), Classical.choose_spec (ex1 _),
        ψ.f₁.map_smul])⟩
    let u₂ : KLin k W.V₂ _ := ⟨fun x => Classical.choose (ex2 x),
      fun x y => hi2 (by rw [φ.f₂.map_add, Classical.choose_spec (ex2 _), Classical.choose_spec (ex2 _),
        Classical.choose_spec (ex2 _), ψ.f₂.map_add]),
      fun c x => hi2 (by rw [φ.f₂.map_smul, Classical.choose_spec (ex2 _), Classical.choose_spec (ex2 _),
        ψ.f₂.map_smul])⟩
    let u₃ : KLin k W.V₃ _ := ⟨fun x => Classical.choose (ex3 x),
      fun x y => hi3 (by rw [φ.f₃.map_add, Classical.choose_spec (ex3 _), Classical.choose_spec (ex3 _),
        Classical.choose_spec (ex3 _), ψ.f₃.map_add]),
      fun c x => hi3 (by rw [φ.f₃.map_smul, Classical.choose_spec (ex3 _), Classical.choose_spec (ex3 _),
        ψ.f₃.map_smul])⟩
    refine ⟨⟨u₁, u₂, u₃,
      klin_ext k fun x => hi2 (by
        have hφa := congrArg (fun m => m.toFun (u₁.toFun x)) φ.comm_a
        have hψa := congrArg (fun m => m.toFun x) ψ.comm_a
        dsimp only [klinComp, u₁, u₂] at hφa hψa ⊢
        rw [Classical.choose_spec (ex2 _), hφa, Classical.choose_spec (ex1 _), hψa]),
      klin_ext k fun x => hi2 (by
        have hφb := congrArg (fun m => m.toFun (u₃.toFun x)) φ.comm_b
        have hψb := congrArg (fun m => m.toFun x) ψ.comm_b
        dsimp only [klinComp, u₃, u₂] at hφb hψb ⊢
        rw [Classical.choose_spec (ex2 _), hφb, Classical.choose_spec (ex3 _), hψb])⟩,
      a3hom_ext k
        (klin_ext k fun x => Classical.choose_spec (ex1 x))
        (klin_ext k fun x => Classical.choose_spec (ex2 x))
        (klin_ext k fun x => Classical.choose_spec (ex3 x)),
      fun u' hu' => hφ u' _ (by
        rw [hu']
        exact (a3hom_ext k
          (klin_ext k fun x => Classical.choose_spec (ex1 x))
          (klin_ext k fun x => Classical.choose_spec (ex2 x))
          (klin_ext k fun x => Classical.choose_spec (ex3 x))).symm)⟩
  epi_is_coker {X Y} φ hφ := by
    rcases a3_surj_of_epi k hφ with ⟨hs1, hs2, hs3⟩
    refine ⟨a3KerObj k φ, a3KerIncl k φ, mono_of_ker (a3PreAbCat k) (a3Ker_isKernel k φ), hφ,
      a3Ker_isKernel k φ, ?_⟩
    refine ⟨(a3Ker_isKernel k φ).1, fun {W} ψ hψ => ?_⟩
    have hk1 : ∀ x, φ.f₁.toFun x = Y.V₁.zero → ψ.f₁.toFun x = W.V₁.zero :=
      fun x hx => congrArg (fun m : A3Hom k (a3KerObj k φ) W => m.f₁.toFun ⟨x, hx⟩) hψ
    have hk2 : ∀ x, φ.f₂.toFun x = Y.V₂.zero → ψ.f₂.toFun x = W.V₂.zero :=
      fun x hx => congrArg (fun m : A3Hom k (a3KerObj k φ) W => m.f₂.toFun ⟨x, hx⟩) hψ
    have hk3 : ∀ x, φ.f₃.toFun x = Y.V₃.zero → ψ.f₃.toFun x = W.V₃.zero :=
      fun x hx => congrArg (fun m : A3Hom k (a3KerObj k φ) W => m.f₃.toFun ⟨x, hx⟩) hψ
    have wd1 : ∀ x x', φ.f₁.toFun x = φ.f₁.toFun x' → ψ.f₁.toFun x = ψ.f₁.toFun x' :=
      fun x x' h => kvec_eq_of_sub_zero k (by
        rw [← klin_map_neg, ← ψ.f₁.map_add]
        exact hk1 _ (by rw [φ.f₁.map_add, klin_map_neg, h, Y.V₁.add_neg]))
    have wd2 : ∀ x x', φ.f₂.toFun x = φ.f₂.toFun x' → ψ.f₂.toFun x = ψ.f₂.toFun x' :=
      fun x x' h => kvec_eq_of_sub_zero k (by
        rw [← klin_map_neg, ← ψ.f₂.map_add]
        exact hk2 _ (by rw [φ.f₂.map_add, klin_map_neg, h, Y.V₂.add_neg]))
    have wd3 : ∀ x x', φ.f₃.toFun x = φ.f₃.toFun x' → ψ.f₃.toFun x = ψ.f₃.toFun x' :=
      fun x x' h => kvec_eq_of_sub_zero k (by
        rw [← klin_map_neg, ← ψ.f₃.map_add]
        exact hk3 _ (by rw [φ.f₃.map_add, klin_map_neg, h, Y.V₃.add_neg]))
    let u₁ : KLin k _ W.V₁ := ⟨fun y => ψ.f₁.toFun (Classical.choose (hs1 y)),
      fun y₁ y₂ => by
        rw [← ψ.f₁.map_add]
        exact wd1 _ _ (by rw [φ.f₁.map_add, Classical.choose_spec (hs1 _),
          Classical.choose_spec (hs1 _), Classical.choose_spec (hs1 _)]),
      fun c y => by
        rw [← ψ.f₁.map_smul]
        exact wd1 _ _ (by rw [φ.f₁.map_smul, Classical.choose_spec (hs1 _),
          Classical.choose_spec (hs1 _)])⟩
    let u₂ : KLin k _ W.V₂ := ⟨fun y => ψ.f₂.toFun (Classical.choose (hs2 y)),
      fun y₁ y₂ => by
        rw [← ψ.f₂.map_add]
        exact wd2 _ _ (by rw [φ.f₂.map_add, Classical.choose_spec (hs2 _),
          Classical.choose_spec (hs2 _), Classical.choose_spec (hs2 _)]),
      fun c y => by
        rw [← ψ.f₂.map_smul]
        exact wd2 _ _ (by rw [φ.f₂.map_smul, Classical.choose_spec (hs2 _),
          Classical.choose_spec (hs2 _)])⟩
    let u₃ : KLin k _ W.V₃ := ⟨fun y => ψ.f₃.toFun (Classical.choose (hs3 y)),
      fun y₁ y₂ => by
        rw [← ψ.f₃.map_add]
        exact wd3 _ _ (by rw [φ.f₃.map_add, Classical.choose_spec (hs3 _),
          Classical.choose_spec (hs3 _), Classical.choose_spec (hs3 _)]),
      fun c y => by
        rw [← ψ.f₃.map_smul]
        exact wd3 _ _ (by rw [φ.f₃.map_smul, Classical.choose_spec (hs3 _),
          Classical.choose_spec (hs3 _)])⟩
    refine ⟨⟨u₁, u₂, u₃,
      klin_ext k fun y => by
        have hψa := congrArg (fun m => m.toFun (Classical.choose (hs1 y))) ψ.comm_a
        have hφa := congrArg (fun m => m.toFun (Classical.choose (hs1 y))) φ.comm_a
        dsimp only [klinComp, u₁, u₂] at hψa hφa ⊢
        rw [← hψa]
        exact wd2 _ _ (by rw [Classical.choose_spec (hs2 _), hφa, Classical.choose_spec (hs1 y)]),
      klin_ext k fun y => by
        have hψb := congrArg (fun m => m.toFun (Classical.choose (hs3 y))) ψ.comm_b
        have hφb := congrArg (fun m => m.toFun (Classical.choose (hs3 y))) φ.comm_b
        dsimp only [klinComp, u₃, u₂] at hψb hφb ⊢
        rw [← hψb]
        exact wd2 _ _ (by rw [Classical.choose_spec (hs2 _), hφb, Classical.choose_spec (hs3 y)])⟩,
      a3hom_ext k
        (klin_ext k fun x => wd1 (Classical.choose (hs1 (φ.f₁.toFun x))) x (Classical.choose_spec (hs1 (φ.f₁.toFun x))))
        (klin_ext k fun x => wd2 (Classical.choose (hs2 (φ.f₂.toFun x))) x (Classical.choose_spec (hs2 (φ.f₂.toFun x))))
        (klin_ext k fun x => wd3 (Classical.choose (hs3 (φ.f₃.toFun x))) x (Classical.choose_spec (hs3 (φ.f₃.toFun x)))),
      fun u' hu' => hφ u' _ (by
        rw [hu']
        exact (a3hom_ext k
          (klin_ext k fun x => wd1 (Classical.choose (hs1 (φ.f₁.toFun x))) x (Classical.choose_spec (hs1 (φ.f₁.toFun x))))
          (klin_ext k fun x => wd2 (Classical.choose (hs2 (φ.f₂.toFun x))) x (Classical.choose_spec (hs2 (φ.f₂.toFun x))))
          (klin_ext k fun x => wd3 (Classical.choose (hs3 (φ.f₃.toFun x))) x (Classical.choose_spec (hs3 (φ.f₃.toFun x))))).symm)⟩
  epi_mono_iso φ hmono hepi := by
    rcases a3_inj_of_mono k hmono with ⟨hi1, hi2, hi3⟩
    rcases a3_surj_of_epi k hepi with ⟨hs1, hs2, hs3⟩
    let g₁ := klinInv k φ.f₁ hi1 hs1
    let g₂ := klinInv k φ.f₂ hi2 hs2
    let g₃ := klinInv k φ.f₃ hi3 hs3
    refine ⟨⟨g₁, g₂, g₃,
      klin_ext k fun y => hi2 (by
        have hφa := congrArg (fun m => m.toFun (g₁.toFun y)) φ.comm_a
        dsimp only [klinComp] at hφa ⊢
        rw [klinInv_right, hφa, klinInv_right]),
      klin_ext k fun y => hi2 (by
        have hφb := congrArg (fun m => m.toFun (g₃.toFun y)) φ.comm_b
        dsimp only [klinComp] at hφb ⊢
        rw [klinInv_right, hφb, klinInv_right])⟩,
      a3hom_ext k
        (klin_ext k fun x => klinInv_left k φ.f₁ hi1 hs1 x)
        (klin_ext k fun x => klinInv_left k φ.f₂ hi2 hs2 x)
        (klin_ext k fun x => klinInv_left k φ.f₃ hi3 hs3 x),
      a3hom_ext k
        (klin_ext k fun y => klinInv_right k φ.f₁ hi1 hs1 y)
        (klin_ext k fun y => klinInv_right k φ.f₂ hi2 hs2 y)
        (klin_ext k fun y => klinInv_right k φ.f₃ hi3 hs3 y)⟩

/-! ### Explicit Objects `S₁, S₂, S₃, Q₁₃, E` in `a3AbCat k` -/

private abbrev objS₁ : A3Rep k :=
  ⟨kvecBase k, kvecZero k, kvecZero k, klinZero k _ _, klinZero k _ _⟩

private abbrev objS₂ : A3Rep k :=
  ⟨kvecZero k, kvecBase k, kvecZero k, klinZero k _ _, klinZero k _ _⟩

private abbrev objS₃ : A3Rep k :=
  ⟨kvecZero k, kvecZero k, kvecBase k, klinZero k _ _, klinZero k _ _⟩

private abbrev objQ₁₃ : A3Rep k :=
  ⟨kvecBase k, kvecZero k, kvecBase k, klinZero k _ _, klinZero k _ _⟩

private abbrev objE : A3Rep k :=
  ⟨kvecBase k, kvecBase k, kvecBase k, klinId k (kvecBase k), klinId k (kvecBase k)⟩

private lemma k_surj_of_nonzero {V : KVec k} (f : KLin k V (kvecBase k))
    (h : ∃ v : V.carrier, f.toFun v ≠ 0) : Function.Surjective f.toFun := by
  rcases h with ⟨v, hv⟩
  intro y
  refine ⟨V.smul (y * (f.toFun v)⁻¹) v, ?_⟩
  rw [f.map_smul]
  change y * (f.toFun v)⁻¹ * f.toFun v = y
  rw [mul_assoc, k_inv_mul k _ hv, mul_one]

private lemma simple_S₁ : (a3PreAbCat k).IsSimple (objS₁ k) := by
  refine ⟨fun h0 => (k_one_ne_zero k) (congrArg (fun m : A3Hom k (objS₁ k) (objS₁ k) => m.f₁.toFun 1) h0),
    fun {K} i hi => ?_⟩
  rcases a3_inj_of_mono k hi with ⟨hi1, hi2, hi3⟩
  by_cases h : ∃ v : K.V₁.carrier, (i.f₁.toFun v : k) ≠ 0
  · right
    have hs1 : Function.Surjective i.f₁.toFun := k_surj_of_nonzero k i.f₁ h
    have hepi : (a3PreAbCat k).IsEpi i := fun {Z} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun y => by
        rcases hs1 y with ⟨v, rfl⟩
        exact congrArg (fun m : A3Hom k K Z => m.f₁.toFun v) h12)
      (klin_ext k fun y => by cases y; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun y => by cases y; rw [klin_map_zero, klin_map_zero])
    exact (a3AbCat k).epi_mono_iso i hi hepi
  · left
    refine a3hom_ext k (klin_ext k fun v => hi1 ?_) (klin_ext k fun v => hi2 rfl) (klin_ext k fun v => hi3 rfl)
    change (i.f₁.toFun v : k) = i.f₁.toFun K.V₁.zero
    rw [klin_map_zero]
    exact Classical.byContradiction fun hne => h ⟨v, hne⟩

private lemma simple_S₂ : (a3PreAbCat k).IsSimple (objS₂ k) := by
  refine ⟨fun h0 => (k_one_ne_zero k) (congrArg (fun m : A3Hom k (objS₂ k) (objS₂ k) => m.f₂.toFun 1) h0),
    fun {K} i hi => ?_⟩
  rcases a3_inj_of_mono k hi with ⟨hi1, hi2, hi3⟩
  by_cases h : ∃ v : K.V₂.carrier, (i.f₂.toFun v : k) ≠ 0
  · right
    have hs2 : Function.Surjective i.f₂.toFun := k_surj_of_nonzero k i.f₂ h
    have hepi : (a3PreAbCat k).IsEpi i := fun {Z} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun y => by cases y; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun y => by
        rcases hs2 y with ⟨v, rfl⟩
        exact congrArg (fun m : A3Hom k K Z => m.f₂.toFun v) h12)
      (klin_ext k fun y => by cases y; rw [klin_map_zero, klin_map_zero])
    exact (a3AbCat k).epi_mono_iso i hi hepi
  · left
    refine a3hom_ext k (klin_ext k fun v => hi1 rfl) (klin_ext k fun v => hi2 ?_) (klin_ext k fun v => hi3 rfl)
    change (i.f₂.toFun v : k) = i.f₂.toFun K.V₂.zero
    rw [klin_map_zero]
    exact Classical.byContradiction fun hne => h ⟨v, hne⟩

private lemma simple_S₃ : (a3PreAbCat k).IsSimple (objS₃ k) := by
  refine ⟨fun h0 => (k_one_ne_zero k) (congrArg (fun m : A3Hom k (objS₃ k) (objS₃ k) => m.f₃.toFun 1) h0),
    fun {K} i hi => ?_⟩
  rcases a3_inj_of_mono k hi with ⟨hi1, hi2, hi3⟩
  by_cases h : ∃ v : K.V₃.carrier, (i.f₃.toFun v : k) ≠ 0
  · right
    have hs3 : Function.Surjective i.f₃.toFun := k_surj_of_nonzero k i.f₃ h
    have hepi : (a3PreAbCat k).IsEpi i := fun {Z} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun y => by cases y; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun y => by cases y; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun y => by
        rcases hs3 y with ⟨v, rfl⟩
        exact congrArg (fun m : A3Hom k K Z => m.f₃.toFun v) h12)
    exact (a3AbCat k).epi_mono_iso i hi hepi
  · left
    refine a3hom_ext k (klin_ext k fun v => hi1 rfl) (klin_ext k fun v => hi2 rfl) (klin_ext k fun v => hi3 ?_)
    change (i.f₃.toFun v : k) = i.f₃.toFun K.V₃.zero
    rw [klin_map_zero]
    exact Classical.byContradiction fun hne => h ⟨v, hne⟩

private lemma not_iso_S₁_S₂ : ¬ (a3PreAbCat k).Iso (objS₁ k) (objS₂ k) := by
  rintro ⟨f, g, hgf, _⟩
  have h1 := congrArg (fun m : A3Hom k (objS₁ k) (objS₁ k) => m.f₁.toFun 1) hgf
  have h0 : g.f₁.toFun (f.f₁.toFun 1) = 0 := klin_map_zero k g.f₁
  exact (k_one_ne_zero k) (h1.symm.trans h0)

private lemma not_iso_S₁_S₃ : ¬ (a3PreAbCat k).Iso (objS₁ k) (objS₃ k) := by
  rintro ⟨f, g, hgf, _⟩
  have h1 := congrArg (fun m : A3Hom k (objS₁ k) (objS₁ k) => m.f₁.toFun 1) hgf
  have h0 : g.f₁.toFun (f.f₁.toFun 1) = 0 := klin_map_zero k g.f₁
  exact (k_one_ne_zero k) (h1.symm.trans h0)

private lemma not_iso_S₂_S₃ : ¬ (a3PreAbCat k).Iso (objS₂ k) (objS₃ k) := by
  rintro ⟨f, g, hgf, _⟩
  have h1 := congrArg (fun m : A3Hom k (objS₂ k) (objS₂ k) => m.f₂.toFun 1) hgf
  have h0 : g.f₂.toFun (f.f₂.toFun 1) = 0 := klin_map_zero k g.f₂
  exact (k_one_ne_zero k) (h1.symm.trans h0)

private lemma end_E_scalar (e : A3Hom k (objE k) (objE k)) :
    e = (a3PreAbCat k).smul (e.f₁.toFun 1) ((a3PreAbCat k).id (objE k)) := by
  have h12 : e.f₂.toFun 1 = e.f₁.toFun 1 := congrArg (fun m => m.toFun 1) e.comm_a
  have h32 : e.f₂.toFun 1 = e.f₃.toFun 1 := congrArg (fun m => m.toFun 1) e.comm_b
  have h13 : e.f₃.toFun 1 = e.f₁.toFun 1 := h32.symm.trans h12
  refine a3hom_ext k
    (klin_ext k fun x => by
      have hm := e.f₁.map_smul x 1
      change e.f₁.toFun (x * 1) = x * e.f₁.toFun 1 at hm
      rw [mul_one] at hm
      change e.f₁.toFun x = e.f₁.toFun 1 * x
      rw [hm, mul_comm])
    (klin_ext k fun x => by
      have hm := e.f₂.map_smul x 1
      change e.f₂.toFun (x * 1) = x * e.f₂.toFun 1 at hm
      rw [mul_one, h12] at hm
      change e.f₂.toFun x = e.f₁.toFun 1 * x
      rw [hm, mul_comm])
    (klin_ext k fun x => by
      have hm := e.f₃.map_smul x 1
      change e.f₃.toFun (x * 1) = x * e.f₃.toFun 1 at hm
      rw [mul_one, h13] at hm
      change e.f₃.toFun x = e.f₁.toFun 1 * x
      rw [hm, mul_comm])

private lemma indecomposable_E : (a3PreAbCat k).IsIndecomposable (objE k) := by
  apply indecomposable_of_idem (a3PreAbCat k)
  · intro h0
    exact (k_one_ne_zero k) (congrArg (fun m : A3Hom k (objE k) (objE k) => m.f₁.toFun 1) h0)
  · intro (e : A3Hom k (objE k) (objE k)) he_idem
    let c : k := e.f₁.toFun 1
    have he_sc : e = (a3PreAbCat k).smul c ((a3PreAbCat k).id (objE k)) := end_E_scalar k e
    have hc2 : c * c = c := by
      have h := congrArg (fun m : A3Hom k (objE k) (objE k) => m.f₁.toFun 1) he_idem
      rw [he_sc] at h
      change c * (c * 1) = c * 1 at h
      rw [mul_one] at h
      exact h
    by_cases hc : c = 0
    · left
      rw [he_sc, hc]
      exact a3hom_ext k
        (klin_ext k fun x => zero_mul x)
        (klin_ext k fun x => zero_mul x)
        (klin_ext k fun x => zero_mul x)
    · right
      have hc1 : c = 1 := by
        calc c = c⁻¹ * (c * c) := by rw [← mul_assoc, k_inv_mul k c hc, one_mul]
          _ = c⁻¹ * c := by rw [hc2]
          _ = 1 := k_inv_mul k c hc
      rw [he_sc, hc1]
      exact a3hom_ext k
        (klin_ext k fun x => one_mul x)
        (klin_ext k fun x => one_mul x)
        (klin_ext k fun x => one_mul x)

private def inclS₂E : A3Hom k (objS₂ k) (objE k) :=
  ⟨klinZero k _ _, klinId k (kvecBase k), klinZero k _ _,
   klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩

private def projEQ₁₃ : A3Hom k (objE k) (objQ₁₃ k) :=
  ⟨klinId k (kvecBase k), klinZero k _ _, klinId k (kvecBase k),
   klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩

private lemma ses_S₂_E_Q₁₃ :
    (a3PreAbCat k).IsSES (inclS₂E k) (projEQ₁₃ k) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W g₁ g₂ h12
    exact a3hom_ext k
      (klin_ext k fun _ => rfl)
      (klin_ext k fun x => congrArg (fun m : A3Hom k W (objE k) => m.f₂.toFun x) h12)
      (klin_ext k fun _ => rfl)
  · intro W g₁ g₂ h12
    exact a3hom_ext k
      (klin_ext k fun x => congrArg (fun m : A3Hom k (objE k) W => m.f₁.toFun x) h12)
      (klin_ext k fun x => by cases x; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun x => congrArg (fun m : A3Hom k (objE k) W => m.f₃.toFun x) h12)
  · refine ⟨a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
      fun {W} ψ hψ => ?_⟩
    have h1 : ∀ x, ψ.f₁.toFun x = 0 := fun x => congrArg (fun m : A3Hom k W (objQ₁₃ k) => m.f₁.toFun x) hψ
    have h3 : ∀ x, ψ.f₃.toFun x = 0 := fun x => congrArg (fun m : A3Hom k W (objQ₁₃ k) => m.f₃.toFun x) hψ
    refine ⟨⟨klinZero k _ _, ψ.f₂, klinZero k _ _,
        klin_ext k fun x => by
          have ha := congrArg (fun m => m.toFun x) ψ.comm_a
          dsimp only [klinComp] at ha ⊢
          rw [ha, h1 x]; rfl,
        klin_ext k fun x => by
          have hb := congrArg (fun m => m.toFun x) ψ.comm_b
          dsimp only [klinComp] at hb ⊢
          rw [hb, h3 x]; rfl⟩,
      a3hom_ext k (klin_ext k fun x => (h1 x).symm) (klin_ext k fun _ => rfl)
        (klin_ext k fun x => (h3 x).symm),
      fun u hu => a3hom_ext k (klin_ext k fun _ => rfl)
        (klin_ext k fun x => congrArg (fun m : A3Hom k W (objE k) => m.f₂.toFun x) hu)
        (klin_ext k fun _ => rfl)⟩
  · refine ⟨a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
      fun {W} ψ hψ => ?_⟩
    have h2 : ∀ x, ψ.f₂.toFun x = W.V₂.zero :=
      fun x => congrArg (fun m : A3Hom k (objS₂ k) W => m.f₂.toFun x) hψ
    refine ⟨⟨ψ.f₁, klinZero k _ _, ψ.f₃,
        klin_ext k fun x => by
          have ha := congrArg (fun m => m.toFun x) ψ.comm_a
          dsimp only [klinComp, klinId] at ha ⊢
          exact (h2 x).symm.trans ha,
        klin_ext k fun x => by
          have hb := congrArg (fun m => m.toFun x) ψ.comm_b
          dsimp only [klinComp, klinId] at hb ⊢
          exact (h2 x).symm.trans hb⟩,
      a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun x => (h2 x).symm)
        (klin_ext k fun _ => rfl),
      fun u hu => a3hom_ext k
        (klin_ext k fun x => congrArg (fun m : A3Hom k (objE k) W => m.f₁.toFun x) hu)
        (klin_ext k fun x => by cases x; exact klin_map_zero k u.f₂)
        (klin_ext k fun x => congrArg (fun m : A3Hom k (objE k) W => m.f₃.toFun x) hu)⟩

private lemma not_directSum_E : ¬ (a3PreAbCat k).IsDirectSumOfSimples (objE k) := by
  intro hDS
  rcases iso_simple_of_indecomposable_directSum (a3PreAbCat k) (indecomposable_E k) hDS with
    ⟨S, hS, f, g, hgf, hfg⟩
  have hmono : (a3PreAbCat k).IsMono ((a3PreAbCat k).comp f (inclS₂E k)) :=
    mono_comp (a3PreAbCat k) (isMono_of_isIso (a3PreAbCat k) ⟨g, hgf, hfg⟩) (ses_S₂_E_Q₁₃ k).1
  rcases hS.2 _ hmono with hS₂0 | hIsoS₂S
  · exact (simple_S₂ k).1 hS₂0
  · have hE_iso_S₂ : (a3PreAbCat k).Iso (objE k) (objS₂ k) :=
      iso_trans (a3PreAbCat k) ⟨f, g, hgf, hfg⟩
        (iso_symm (a3PreAbCat k) ⟨(a3PreAbCat k).comp f (inclS₂E k), hIsoS₂S⟩)
    rcases hE_iso_S₂ with ⟨a, b, hba, _⟩
    have h1 := congrArg (fun m : A3Hom k (objE k) (objE k) => m.f₁.toFun 1) hba
    have h0 : b.f₁.toFun (a.f₁.toFun 1) = 0 := klin_map_zero k b.f₁
    exact (k_one_ne_zero k) (h1.symm.trans h0)

private lemma jh_S_singleton (C : PreAbCat k) (S : C.Obj) (hS : C.IsSimple S) :
    C.JHFiltration S [S] := by
  have hSES : C.IsSES (C.id S) (C.zero_hom S C.zero_obj) := by
    refine ⟨isMono_of_isIso C ⟨C.id S, C.comp_id _, C.comp_id _⟩,
      fun {Z} a b _ => by rw [C.zero_obj_from a, C.zero_obj_from b],
      ⟨C.zero_comp _, fun {W} h _ => ⟨h, C.id_comp h, fun u hu => by rw [C.id_comp] at hu; exact hu⟩⟩,
      ⟨C.zero_comp _, fun {W} h hh => ⟨C.zero_hom C.zero_obj W, by
        rw [C.comp_id] at hh; rw [C.zero_comp, hh], fun u _ => C.zero_obj_from u⟩⟩⟩
  exact PreAbCat.JHFiltration.cons (C.id S) (C.zero_hom S C.zero_obj) hS hSES
    (PreAbCat.JHFiltration.nil (isZero_zero_obj C))

private lemma ses_S₁_Q₁₃_S₃ :
    (a3PreAbCat k).IsSES
      (⟨klinId k (kvecBase k), klinZero k _ _, klinZero k _ _,
        klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩ : A3Hom k (objS₁ k) (objQ₁₃ k))
      (⟨klinZero k _ _, klinZero k _ _, klinId k (kvecBase k),
        klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩ : A3Hom k (objQ₁₃ k) (objS₃ k)) := by
  refine ⟨fun {W} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun x => congrArg (fun m : A3Hom k W (objQ₁₃ k) => m.f₁.toFun x) h12)
      (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
    fun {W} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun x => by cases x; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun x => by cases x; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun x => congrArg (fun m : A3Hom k (objQ₁₃ k) W => m.f₃.toFun x) h12),
    ⟨a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
     fun {W} ψ hψ => by
       have h3 : ∀ x, ψ.f₃.toFun x = 0 := fun x => congrArg (fun m : A3Hom k W (objS₃ k) => m.f₃.toFun x) hψ
       exact ⟨⟨ψ.f₁, klinZero k _ _, klinZero k _ _, klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩,
         a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun x => (h3 x).symm),
         fun u hu => a3hom_ext k
           (klin_ext k fun x => congrArg (fun m : A3Hom k W (objQ₁₃ k) => m.f₁.toFun x) hu)
           (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)⟩⟩,
    ⟨a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
     fun {W} ψ hψ => by
       have h1 : ∀ x, ψ.f₁.toFun x = W.V₁.zero :=
         fun x => congrArg (fun m : A3Hom k (objS₁ k) W => m.f₁.toFun x) hψ
       exact ⟨⟨klinZero k _ _, klinZero k _ _, ψ.f₃,
           klin_ext k fun _ => (klin_map_zero k W.a).symm,
           klin_ext k fun x => by
             have hb := congrArg (fun m => m.toFun x) ψ.comm_b
             dsimp only [klinComp] at hb ⊢
             rw [← hb]; exact (klin_map_zero k ψ.f₂).symm⟩,
         a3hom_ext k (klin_ext k fun x => (h1 x).symm)
           (klin_ext k fun x => by cases x; exact (klin_map_zero k ψ.f₂).symm)
           (klin_ext k fun _ => rfl),
         fun u hu => a3hom_ext k
           (klin_ext k fun x => by cases x; exact klin_map_zero k u.f₁)
           (klin_ext k fun x => by cases x; exact klin_map_zero k u.f₂)
           (klin_ext k fun x => congrArg (fun m : A3Hom k (objQ₁₃ k) W => m.f₃.toFun x) hu)⟩⟩⟩

private lemma ses_S₃_Q₁₃_S₁ :
    (a3PreAbCat k).IsSES
      (⟨klinZero k _ _, klinZero k _ _, klinId k (kvecBase k),
        klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩ : A3Hom k (objS₃ k) (objQ₁₃ k))
      (⟨klinId k (kvecBase k), klinZero k _ _, klinZero k _ _,
        klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩ : A3Hom k (objQ₁₃ k) (objS₁ k)) := by
  refine ⟨fun {W} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
      (klin_ext k fun x => congrArg (fun m : A3Hom k W (objQ₁₃ k) => m.f₃.toFun x) h12),
    fun {W} g₁ g₂ h12 => a3hom_ext k
      (klin_ext k fun x => congrArg (fun m : A3Hom k (objQ₁₃ k) W => m.f₁.toFun x) h12)
      (klin_ext k fun x => by cases x; rw [klin_map_zero, klin_map_zero])
      (klin_ext k fun x => by cases x; rw [klin_map_zero, klin_map_zero]),
    ⟨a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
     fun {W} ψ hψ => by
       have h1 : ∀ x, ψ.f₁.toFun x = 0 := fun x => congrArg (fun m : A3Hom k W (objS₁ k) => m.f₁.toFun x) hψ
       exact ⟨⟨klinZero k _ _, klinZero k _ _, ψ.f₃, klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩,
         a3hom_ext k (klin_ext k fun x => (h1 x).symm) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
         fun u hu => a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl)
           (klin_ext k fun x => congrArg (fun m : A3Hom k W (objQ₁₃ k) => m.f₃.toFun x) hu)⟩⟩,
    ⟨a3hom_ext k (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl) (klin_ext k fun _ => rfl),
     fun {W} ψ hψ => by
       have h3 : ∀ x, ψ.f₃.toFun x = W.V₃.zero :=
         fun x => congrArg (fun m : A3Hom k (objS₃ k) W => m.f₃.toFun x) hψ
       exact ⟨⟨ψ.f₁, klinZero k _ _, klinZero k _ _,
           klin_ext k fun x => by
             have ha := congrArg (fun m => m.toFun x) ψ.comm_a
             dsimp only [klinComp] at ha ⊢
             rw [← ha]; exact (klin_map_zero k ψ.f₂).symm,
           klin_ext k fun _ => (klin_map_zero k W.b).symm⟩,
         a3hom_ext k (klin_ext k fun _ => rfl)
           (klin_ext k fun x => by cases x; exact (klin_map_zero k ψ.f₂).symm)
           (klin_ext k fun x => (h3 x).symm),
         fun u hu => a3hom_ext k
           (klin_ext k fun x => congrArg (fun m : A3Hom k (objQ₁₃ k) W => m.f₁.toFun x) hu)
           (klin_ext k fun x => by cases x; exact klin_map_zero k u.f₂)
           (klin_ext k fun x => by cases x; exact klin_map_zero k u.f₃)⟩⟩⟩

private theorem part3_example :
    ∃ (C : AbCat k) (S₁ S₂ S₃ E : C.Obj),
      C.toPreAbCat.IsSimple S₁ ∧
      C.toPreAbCat.IsSimple S₂ ∧
      C.toPreAbCat.IsSimple S₃ ∧
      ¬ C.toPreAbCat.Iso S₁ S₂ ∧
      ¬ C.toPreAbCat.Iso S₁ S₃ ∧
      ¬ C.toPreAbCat.Iso S₂ S₃ ∧
      C.toPreAbCat.IsIndecomposable E ∧
      ¬ C.toPreAbCat.IsDirectSumOfSimples E ∧
      C.toPreAbCat.JHFiltration E [S₂, S₁, S₃] ∧
      C.toPreAbCat.JHFiltration E [S₂, S₃, S₁] ∧
      (∃ f : C.Hom S₂ E, f ≠ C.zero_hom S₂ E) ∧
      (∀ f : C.Hom S₁ E, f = C.zero_hom S₁ E) ∧
      (∀ f : C.Hom S₃ E, f = C.zero_hom S₃ E) ∧
      (∃ g : C.Hom E S₁, g ≠ C.zero_hom E S₁) ∧
      (∃ g : C.Hom E S₃, g ≠ C.zero_hom E S₃) ∧
      (∀ g : C.Hom E S₂, g = C.zero_hom E S₂) := by
  refine ⟨a3AbCat k, objS₁ k, objS₂ k, objS₃ k, objE k,
    simple_S₁ k, simple_S₂ k, simple_S₃ k,
    not_iso_S₁_S₂ k, not_iso_S₁_S₃ k, not_iso_S₂_S₃ k,
    indecomposable_E k, not_directSum_E k, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact PreAbCat.JHFiltration.cons (inclS₂E k) (projEQ₁₃ k) (simple_S₂ k) (ses_S₂_E_Q₁₃ k)
      (PreAbCat.JHFiltration.cons _ _ (simple_S₁ k) (ses_S₁_Q₁₃_S₃ k)
        (jh_S_singleton k (a3PreAbCat k) (objS₃ k) (simple_S₃ k)))
  · exact PreAbCat.JHFiltration.cons (inclS₂E k) (projEQ₁₃ k) (simple_S₂ k) (ses_S₂_E_Q₁₃ k)
      (PreAbCat.JHFiltration.cons _ _ (simple_S₃ k) (ses_S₃_Q₁₃_S₁ k)
        (jh_S_singleton k (a3PreAbCat k) (objS₁ k) (simple_S₁ k)))
  · refine ⟨inclS₂E k, fun h0 => (k_one_ne_zero k) ?_⟩
    exact congrArg (fun m : A3Hom k (objS₂ k) (objE k) => m.f₂.toFun 1) h0
  · intro (f : A3Hom k (objS₁ k) (objE k))
    refine a3hom_ext k
      (klin_ext k fun x => ?_)
      (klin_ext k fun x => by cases x; exact klin_map_zero k f.f₂)
      (klin_ext k fun x => by cases x; exact klin_map_zero k f.f₃)
    have ha := congrArg (fun m => m.toFun x) f.comm_a
    dsimp only [klinComp, klinId] at ha
    rw [← ha]; exact klin_map_zero k f.f₂
  · intro (f : A3Hom k (objS₃ k) (objE k))
    refine a3hom_ext k
      (klin_ext k fun x => by cases x; exact klin_map_zero k f.f₁)
      (klin_ext k fun x => by cases x; exact klin_map_zero k f.f₂)
      (klin_ext k fun x => ?_)
    have hb := congrArg (fun m => m.toFun x) f.comm_b
    dsimp only [klinComp, klinId] at hb
    rw [← hb]; exact klin_map_zero k f.f₂
  · refine ⟨⟨klinId k (kvecBase k), klinZero k _ _, klinZero k _ _,
        klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩, fun h0 => (k_one_ne_zero k) ?_⟩
    exact congrArg (fun m : A3Hom k (objE k) (objS₁ k) => m.f₁.toFun 1) h0
  · refine ⟨⟨klinZero k _ _, klinZero k _ _, klinId k (kvecBase k),
        klin_ext k fun _ => rfl, klin_ext k fun _ => rfl⟩, fun h0 => (k_one_ne_zero k) ?_⟩
    exact congrArg (fun m : A3Hom k (objE k) (objS₃ k) => m.f₃.toFun 1) h0
  · intro g
    refine a3hom_ext k
      (klin_ext k fun _ => rfl)
      (klin_ext k fun x => ?_)
      (klin_ext k fun _ => rfl)
    have ha := congrArg (fun m => m.toFun x) g.comm_a
    dsimp only [klinComp] at ha
    exact ha

end ConcreteA3

end OMA.P_mo_426012

theorem OMA.solution : type_of% @OMA.S_mo_426012.main :=
  ⟨fun _ _ C hFL E S hS => OMA.P_mo_426012.part1_criteria C hFL E S hS,
   fun _ _ C E S₁ S₂ hne h12 h21 => OMA.P_mo_426012.part2_length2_rigidity C E S₁ S₂ hne h12 h21,
   fun k _ => OMA.P_mo_426012.part3_example k⟩
