import OMAStatements.S_mo_347477

open CategoryTheory

namespace M347477

abbrev F : Fin 3 → Type | 0 | 1 => Option Unit | 2 => Option (Bool × ℤ)
def inS (b : Bool) : Option (Bool × ℤ) → Prop | none => True | some (b', n) => b' = b ∧ 0 ≤ n
def shift (m : ℕ) : Option (Bool × ℤ) → Option (Bool × ℤ) | none => none | some (b, n) => some (b, n + m)

lemma shift_bij m : Function.Bijective (shift m) :=
  ⟨fun x y h => by cases x <;> cases y <;> simp [shift] at h ⊢; exact Prod.ext h.1 (by omega),
   fun y => by cases y with | none => exact ⟨none, rfl⟩ | some p => exact ⟨some (p.1, p.2 - m), by simp [shift]⟩⟩

lemma shift_inS m b x (hx : inS b x) : inS b (shift m x) := by
  cases x with | none => trivial | some p => simp only [inS, shift] at hx ⊢; exact ⟨hx.1, by omega⟩

lemma opt_dich (φ : Option Unit → Option Unit) (h0 : φ none = none) : φ = id ∨ φ = fun _ => none := by
  cases h1 : φ (some ()) with
  | none => right; funext x; cases x with | none => exact h0 | some u => cases u; exact h1
  | some u => cases u; left; funext x; cases x with | none => exact h0 | some v => cases v; exact h1

def All : (x y : Fin 3) → (F x → F y) → Prop
  | 0, 0, φ | 1, 1, φ => φ = id ∨ φ = fun _ => none
  | 0, 1, φ | 1, 0, φ => φ = fun _ => none
  | 0, 2, φ => φ none = none ∧ inS false (φ (some ()))
  | 1, 2, φ => φ none = none ∧ inS true (φ (some ()))
  | 2, 0, φ => φ none = none ∧ ∀ x, inS true x → φ x = none
  | 2, 1, φ => φ none = none ∧ ∀ x, inS false x → φ x = none
  | 2, 2, φ => (∃ m, φ = shift m) ∨ (φ none = none ∧ (Set.range φ).Finite ∧
      (∀ x, inS false x → inS false (φ x)) ∧ (∀ x, inS true x → inS true (φ x)))

lemma all_comp {x y z : Fin 3} {f : F x → F y} {g : F y → F z} (hf : All x y f) (hg : All y z g) : All x z (g ∘ f) := by
  fin_cases x <;> fin_cases y <;> fin_cases z
  · rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> [exact .inl rfl; exact .inr rfl; exact .inr rfl; exact .inr rfl]
  · rcases hf with rfl | rfl <;> subst hg <;> rfl
  · rcases hf with rfl | rfl; exact hg; exact ⟨hg.1, by simp [hg.1, inS]⟩
  · subst hf hg; exact .inr rfl
  · subst hf; rcases hg with rfl | rfl <;> rfl
  · subst hf; exact ⟨hg.1, by simp [hg.1, inS]⟩
  · exact opt_dich _ (by simp [hf.1, hg.1])
  · funext u; cases u with | none => simp [hf.1, hg.1] | some v => cases v; exact hg.2 _ hf.2
  · rcases hg with ⟨m, rfl⟩ | ⟨hg0, _, hgF, _⟩
    · exact ⟨by simp [hf.1, shift], shift_inS m false _ hf.2⟩
    · exact ⟨by simp [hf.1, hg0], hgF _ hf.2⟩
  · subst hf; rcases hg with rfl | rfl <;> rfl
  · subst hf hg; exact .inr rfl
  · subst hf; exact ⟨hg.1, by simp [hg.1, inS]⟩
  · rcases hf with rfl | rfl <;> subst hg <;> rfl
  · rcases hf with rfl | rfl <;> rcases hg with rfl | rfl <;> [exact .inl rfl; exact .inr rfl; exact .inr rfl; exact .inr rfl]
  · rcases hf with rfl | rfl; exact hg; exact ⟨hg.1, by simp [hg.1, inS]⟩
  · funext u; cases u with | none => simp [hf.1, hg.1] | some v => cases v; exact hg.2 _ hf.2
  · exact opt_dich _ (by simp [hf.1, hg.1])
  · rcases hg with ⟨m, rfl⟩ | ⟨hg0, _, _, hgT⟩
    · exact ⟨by simp [hf.1, shift], shift_inS m true _ hf.2⟩
    · exact ⟨by simp [hf.1, hg0], hgT _ hf.2⟩
  · rcases hg with rfl | rfl; exact hf; exact ⟨rfl, fun _ _ => rfl⟩
  · subst hg; exact ⟨rfl, fun _ _ => rfl⟩
  · refine .inr ⟨by simp [hf.1, hg.1], (Set.finite_range g).subset (Set.range_comp_subset_range f g),
      fun u _ => by cases hfu : f u with | none => simp [hfu, hg.1, inS] | some v => cases v; simp [hfu, hg.2],
      fun u hu => by simp [hf.2 u hu, hg.1, inS]⟩
  · subst hg; exact ⟨rfl, fun _ _ => rfl⟩
  · rcases hg with rfl | rfl; exact hf; exact ⟨rfl, fun _ _ => rfl⟩
  · refine .inr ⟨by simp [hf.1, hg.1], (Set.finite_range g).subset (Set.range_comp_subset_range f g),
      fun u hu => by simp [hf.2 u hu, hg.1, inS],
      fun u _ => by cases hfu : f u with | none => simp [hfu, hg.1, inS] | some v => cases v; simp [hfu, hg.2]⟩
  · rcases hf with ⟨m, rfl⟩ | ⟨hf0, _, _, hfT⟩
    · exact ⟨by simp [shift, hg.1], fun u hu => hg.2 _ (shift_inS m true u hu)⟩
    · exact ⟨by simp [hf0, hg.1], fun u hu => hg.2 _ (hfT u hu)⟩
  · rcases hf with ⟨m, rfl⟩ | ⟨hf0, _, hfF, _⟩
    · exact ⟨by simp [shift, hg.1], fun u hu => hg.2 _ (shift_inS m false u hu)⟩
    · exact ⟨by simp [hf0, hg.1], fun u hu => hg.2 _ (hfF u hu)⟩
  · rcases hf with ⟨m, rfl⟩ | ⟨hf0, hfinF, hfF, hfT⟩ <;> rcases hg with ⟨k, rfl⟩ | ⟨hg0, hfinG, hgF, hgT⟩
    · exact .inl ⟨k + m, funext fun x => by cases x with | none => rfl | some p => simp only [Function.comp, shift, Nat.cast_add]; congr 2; omega⟩
    · exact .inr ⟨by simp [shift, hg0], hfinG.subset (Set.range_comp_subset_range _ g), fun u hu => hgF _ (shift_inS m false u hu), fun u hu => hgT _ (shift_inS m true u hu)⟩
    · exact .inr ⟨by simp [hf0, shift], by rw [Set.range_comp]; exact hfinF.image _, fun u hu => shift_inS k false _ (hfF u hu), fun u hu => shift_inS k true _ (hfT u hu)⟩
    · exact .inr ⟨by simp [hf0, hg0], hfinG.subset (Set.range_comp_subset_range f g), fun u hu => hgF _ (hfF u hu), fun u hu => hgT _ (hfT u hu)⟩

abbrev C : Type := Fin 3
instance instC : SmallCategory C where
  Hom x y := {φ : F x → F y // All x y φ}
  id x := ⟨id, by fin_cases x; exact .inl rfl; exact .inl rfl; exact .inl ⟨0, funext fun u => by cases u <;> simp [shift]⟩⟩
  comp f g := ⟨g.1 ∘ f.1, all_comp f.2 g.2⟩
  id_comp _ := rfl; comp_id _ := rfl; assoc _ _ _ := rfl

def W : MorphismProperty C := fun _ _ f => Function.Bijective f.1
instance instMW : W.IsMultiplicative where id_mem _ := Function.bijective_id; comp_mem _ _ hf hg := hg.comp hf

lemma W_sat (x y : C) (f : x ⟶ y) : W f ↔ IsIso (W.Q.map f) := by
  let fg : C ⥤ Type := ⟨F, fun f => TypeCat.ofHom f.1, fun _ => rfl, fun _ _ => rfl⟩
  have hfg : W.IsInvertedBy fg := fun _ _ _ hf => (isIso_iff_bijective _).2 hf
  refine ⟨Localization.inverts W.Q W f, fun hf => ?_⟩
  let L := Localization.lift fg hfg W.Q; have e := Localization.fac fg hfg W.Q
  have : IsIso ((W.Q ⋙ L).map f) := show IsIso (L.map (W.Q.map f)) from inferInstance
  have hF : IsIso (fg.map f) := by
    rw [show fg.map f = e.inv.app x ≫ (W.Q ⋙ L).map f ≫ e.hom.app y by rw [← e.inv.naturality_assoc, Iso.inv_hom_id_app, Category.comp_id]]
    infer_instance
  exact (isIso_iff_bijective (fg.map f)).1 hF

lemma no_hom : IsEmpty ((⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨(0 : C)⟩ ⟶ (⊤ : MorphismProperty (WideSubcategory W)).Q.obj ⟨(1 : C)⟩) := by
  have weq {x y : C} {f : x ⟶ y} (hf : W f) : x = y := by
    fin_cases x <;> fin_cases y <;> try rfl
    · obtain ⟨u, hu⟩ := hf.2 (some ()); rw [f.2] at hu; simp at hu
    · have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf); exact (not_finite (Option (Bool × ℤ))).elim
    · obtain ⟨u, hu⟩ := hf.2 (some ()); rw [f.2] at hu; simp at hu
    · have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf); exact (not_finite (Option (Bool × ℤ))).elim
    · have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf).symm; exact (not_finite (Option (Bool × ℤ))).elim
    · have := Finite.of_equiv (Option Unit) (Equiv.ofBijective f.1 hf).symm; exact (not_finite (Option (Bool × ℤ))).elim
  let cF : WideSubcategory W ⥤ Discrete (Fin 3) := ⟨fun x => Discrete.mk x.obj, fun f => Discrete.eqToHom (weq f.2), fun _ => by simp, fun _ _ => by simp⟩
  have hcF : (⊤ : MorphismProperty (WideSubcategory W)).IsInvertedBy cF := fun _ _ _ _ => inferInstance
  refine ⟨fun φ => absurd (Discrete.eq_of_hom ((Localization.fac cF hcF _).inv.app ⟨(0 : C)⟩ ≫ (Localization.lift cF hcF _).map φ ≫ (Localization.fac cF hcF _).hom.app ⟨(1 : C)⟩)) (show (0 : Fin 3) ≠ 1 by decide)⟩

def w : (2 : C) ⟶ (2 : C) := ⟨shift 1, .inl ⟨1, rfl⟩⟩
def f1 : (0 : C) ⟶ (2 : C) := ⟨fun | none => none | some () => some (false, 0), ⟨rfl, ⟨rfl, le_rfl⟩⟩⟩
def g1 : (1 : C) ⟶ (2 : C) := ⟨fun | none => none | some () => some (true, 0), ⟨rfl, ⟨rfl, le_rfl⟩⟩⟩
def f2 : (2 : C) ⟶ (1 : C) := ⟨fun x => if x = some (false, -1) then some () else none, ⟨by simp, fun x hx => by
  cases x with
  | none => simp
  | some p => rcases p with ⟨_, n⟩; simp only [inS] at hx; rcases hx with ⟨rfl, hn⟩; simp [show n ≠ -1 by omega]⟩⟩
def g2 : (2 : C) ⟶ (0 : C) := ⟨fun x => if x = some (true, -1) then some () else none, ⟨by simp, fun x hx => by
  cases x with
  | none => simp
  | some p => rcases p with ⟨_, n⟩; simp only [inS] at hx; rcases hx with ⟨rfl, hn⟩; simp [show n ≠ -1 by omega]⟩⟩
def k0 : (2 : C) ⟶ (0 : C) := ⟨fun x => if x = some (false, 0) then some () else none, ⟨by simp, fun x hx => by
  cases x with
  | none => simp
  | some p => rcases p with ⟨_, _⟩; simp only [inS] at hx; rcases hx with ⟨rfl, _⟩; simp⟩⟩
def k1 : (2 : C) ⟶ (1 : C) := ⟨fun x => if x = some (true, 0) then some () else none, ⟨by simp, fun x hx => by
  cases x with
  | none => simp
  | some p => rcases p with ⟨_, _⟩; simp only [inS] at hx; rcases hx with ⟨rfl, _⟩; simp⟩⟩
def mkH (a b : Bool) : (2 : C) ⟶ (2 : C) :=
  ⟨fun x => if x = some (a, -1) then some (b, -1) else none,
   .inr ⟨by simp, ((Set.finite_singleton none).union (Set.finite_singleton (some (b, -1)))).subset fun _ ⟨x, e⟩ => by subst e; by_cases h : x = some (a, -1) <;> simp [h],
    fun x hx => by
      cases x with
      | none => simp [inS]
      | some p => rcases p with ⟨c, n⟩; simp only [inS] at hx; rcases hx with ⟨rfl, hn⟩; by_cases h : a = false <;> simp [h, show n ≠ -1 by omega, inS],
    fun x hx => by
      cases x with
      | none => simp [inS]
      | some p => rcases p with ⟨c, n⟩; simp only [inS] at hx; rcases hx with ⟨rfl, hn⟩; by_cases h : a = true <;> simp [h, show n ≠ -1 by omega, inS]⟩⟩

lemma iso_0_1 : Nonempty (W.Q.obj (0 : C) ≅ W.Q.obj (1 : C)) := by
  have : IsIso (W.Q.map w) := Localization.inverts W.Q W w (shift_bij 1)
  let iw := asIso (W.Q.map w)
  have h1 : f2 ≫ g1 = mkH false true ≫ w := Subtype.ext <| funext fun x => by by_cases h : x = some (false, -1) <;> simp [CategoryStruct.comp, f2, g1, mkH, w, shift, h]
  have h2 : mkH false true ≫ g2 = w ≫ k0 := Subtype.ext <| funext fun x => by
    cases x with
    | none => simp [CategoryStruct.comp, mkH, g2, w, k0, shift]
    | some p =>
      rcases p with ⟨b, n⟩; cases b with
      | true => simp [CategoryStruct.comp, mkH, g2, w, k0, shift]
      | false =>
        by_cases hn : n = -1
        · subst hn; simp [CategoryStruct.comp, mkH, g2, w, k0, shift]
        · simp [CategoryStruct.comp, mkH, g2, w, k0, shift, hn, show n + 1 ≠ 0 by omega]
  have h3 : f1 ≫ k0 = 𝟙 (0 : C) := Subtype.ext <| funext fun x => by cases x <;> simp [CategoryStruct.comp, CategoryStruct.id, f1, k0]
  have h4 : g2 ≫ f1 = mkH true false ≫ w := Subtype.ext <| funext fun x => by by_cases h : x = some (true, -1) <;> simp [CategoryStruct.comp, g2, f1, mkH, w, shift, h]
  have h5 : mkH true false ≫ f2 = w ≫ k1 := Subtype.ext <| funext fun x => by
    cases x with
    | none => simp [CategoryStruct.comp, mkH, f2, w, k1, shift]
    | some p =>
      rcases p with ⟨b, n⟩; cases b with
      | false => simp [CategoryStruct.comp, mkH, f2, w, k1, shift]
      | true =>
        by_cases hn : n = -1
        · subst hn; simp [CategoryStruct.comp, mkH, f2, w, k1, shift]
        · simp [CategoryStruct.comp, mkH, f2, w, k1, shift, hn, show n + 1 ≠ 0 by omega]
  have h6 : g1 ≫ k1 = 𝟙 (1 : C) := Subtype.ext <| funext fun x => by cases x <;> simp [CategoryStruct.comp, CategoryStruct.id, g1, k1]
  have red {x y : C} (a1 : x ⟶ 2) (a2 : 2 ⟶ y) (b1 : y ⟶ 2) (b2 : 2 ⟶ x) (hh : 2 ⟶ 2) (kk : 2 ⟶ x)
      (r1 : a2 ≫ b1 = hh ≫ w) (r2 : hh ≫ b2 = w ≫ kk) (r3 : a1 ≫ kk = 𝟙 x) :
      (W.Q.map a1 ≫ iw.inv ≫ W.Q.map a2) ≫ (W.Q.map b1 ≫ iw.inv ≫ W.Q.map b2) = 𝟙 (W.Q.obj x) := by
    calc _ = W.Q.map a1 ≫ iw.inv ≫ W.Q.map (a2 ≫ b1) ≫ iw.inv ≫ W.Q.map b2 := by simp only [W.Q.map_comp, Category.assoc]
      _ = W.Q.map a1 ≫ iw.inv ≫ W.Q.map hh ≫ (iw.hom ≫ iw.inv) ≫ W.Q.map b2 := by rw [r1]; simp only [W.Q.map_comp, iw, asIso_hom, Category.assoc]
      _ = W.Q.map a1 ≫ iw.inv ≫ W.Q.map (hh ≫ b2) := by simp only [Iso.hom_inv_id, Category.id_comp, W.Q.map_comp]
      _ = W.Q.map a1 ≫ (iw.inv ≫ iw.hom) ≫ W.Q.map kk := by rw [r2]; simp only [W.Q.map_comp, iw, asIso_hom, Category.assoc]
      _ = 𝟙 (W.Q.obj x) := by simp only [Iso.inv_hom_id, Category.id_comp, ← W.Q.map_comp, r3, W.Q.map_id]
  exact ⟨⟨W.Q.map f1 ≫ iw.inv ≫ W.Q.map f2, W.Q.map g1 ≫ iw.inv ≫ W.Q.map g2, red f1 f2 g1 g2 _ k0 h1 h2 h3, red g1 g2 f1 f2 _ k1 h4 h5 h6⟩⟩

end M347477

theorem OMA.solution : type_of% @OMA.S_mo_347477.main :=
  ⟨M347477.C, M347477.instC, M347477.W, M347477.instMW, 0, 1, M347477.W_sat, M347477.iso_0_1, M347477.no_hom⟩
