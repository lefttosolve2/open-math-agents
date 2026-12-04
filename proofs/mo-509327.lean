import OMAStatements.S_mo_509327
import Mathlib

namespace OMA.X_mo_509327
open OMA.S_mo_509327 Cardinal

abbrev T : Type := (Cardinal.aleph.{0} 1).ord.ToType

theorem T_up (a b : T) : ∃ c : T, a < c ∧ b < c := by
  haveI : NoMaxOrder T := Ordinal.toType_noMax_of_succ_lt (fun a ha =>
    (Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)).succ_lt ha)
  obtain ⟨c, hc⟩ := exists_gt (max a b)
  exact ⟨c, lt_of_le_of_lt (le_max_left _ _) hc, lt_of_le_of_lt (le_max_right _ _) hc⟩

theorem T_countable (g : T) : Countable (Set.Iio g) := by
  have h1 : Cardinal.mk (Set.Iio g) < Order.succ Cardinal.aleph0 := by
    rw [Cardinal.succ_aleph0]; exact Cardinal.mk_Iio_toType_ord_lt g
  exact Cardinal.mk_le_aleph0_iff.mp (Order.lt_succ_iff.mp h1)

def Cv {A : Type} [LinearOrder A] (ι : A → T) (x : T → ℝ) (e : ∀ g : T, {b // ι b < g} → ℝ) (b : A) :
    Set (ℝ × ℝ) := {p | ∃ g, ∃ h : ι b < g, p = (x g, e g ⟨b, h⟩)}

theorem cv_asymm (C C' : Set (ℝ × ℝ)) (h1 : CurveLt C C') (h2 : CurveLt C' C) : False := by
  obtain ⟨⟨u, ⟨p, hp, hpu⟩, ⟨q, hq, hqu⟩⟩, h⟩ := h1
  have a := h u p.2 q.2 (by rw [← hpu]; exact hp) (by rw [← hqu]; exact hq)
  have b := h2.2 u q.2 p.2 (by rw [← hqu]; exact hq) (by rw [← hpu]; exact hp)
  exact lt_asymm a b

section
variable {A : Type} [LinearOrder A] (ι : A → T) (x : T → ℝ) (hx : Function.Injective x)
  (e : ∀ g : T, {b // ι b < g} → ℝ) (he : ∀ g, StrictMono (e g))
include hx

theorem cv_curve (b : A) : IsCurve (Cv ι x e b) := by
  rintro u y₁ y₂ ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
  simp only [Prod.mk.injEq] at h1 h2
  have : g = g' := hx (h1.1.symm.trans h2.1)
  subst this
  rw [h1.2, h2.2]

theorem cv_fst (b : A) : Prod.fst '' Cv ι x e b = x '' {g | ι b < g} := by
  ext u; constructor
  · rintro ⟨p, ⟨g, hg, rfl⟩, rfl⟩; exact ⟨g, hg, rfl⟩
  · rintro ⟨g, hg, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩

include he in
theorem cv_lt (b b' : A) (hbb : b < b') : CurveLt (Cv ι x e b) (Cv ι x e b') := by
  constructor
  · obtain ⟨c, hc1, hc2⟩ := T_up (ι b) (ι b')
    refine ⟨x c, ?_, ?_⟩ <;> rw [cv_fst ι x hx]
    · exact ⟨c, hc1, rfl⟩
    · exact ⟨c, hc2, rfl⟩
  · rintro u y y' ⟨g, hg, h1⟩ ⟨g', hg', h2⟩
    simp only [Prod.mk.injEq] at h1 h2
    have : g = g' := hx (h1.1.symm.trans h2.1)
    subst this
    rw [h1.2, h2.2]
    exact he g (show (⟨b, hg⟩ : {b // ι b < g}) < ⟨b', hg'⟩ from hbb)

end

end OMA.X_mo_509327

open OMA.X_mo_509327 OMA.S_mo_509327 in
theorem OMA.solution : type_of% @OMA.S_mo_509327.main := by
  intro α hα
  -- injection of α into ω₁
  have hι : Nonempty (α.ToType ↪ T) := by
    rw [← Cardinal.le_def]
    have h1 : α.card < Cardinal.aleph.{0} 2 := Cardinal.lt_ord.mp hα
    rw [← Ordinal.succ_one, Cardinal.aleph_succ, Order.lt_succ_iff] at h1
    simpa using h1
  have hxr : Nonempty (T ↪ ℝ) := by
    rw [← Cardinal.le_def, Cardinal.mk_ord_toType, Cardinal.mk_real]
    exact Cardinal.aleph_one_le_continuum
  obtain ⟨ι⟩ := hι
  obtain ⟨x⟩ := hxr
  have hA : ∀ g : T, Countable {b : α.ToType // ι b < g} := fun g => by
    haveI := T_countable g
    exact Function.Injective.countable (f := fun b : {b : α.ToType // ι b < g} =>
      (⟨ι b.1, b.2⟩ : Set.Iio g)) (fun a b h => Subtype.ext (ι.injective (congrArg Subtype.val h)))
  have he : ∀ g : T, Nonempty ({b : α.ToType // ι b < g} ↪o ℝ) := fun g => by
    haveI := hA g
    exact Order.embedding_from_countable_to_dense _ _
  let e : ∀ g : T, {b : α.ToType // ι b < g} ↪o ℝ := fun g => Classical.choice (he g)
  let C := Cv ι x (fun g => e g)
  have hsm : ∀ g, StrictMono (fun b => e g b) := fun g => (e g).strictMono
  have hlt : ∀ b b' : α.ToType, b < b' → CurveLt (C b) (C b') := fun b b' h =>
    cv_lt ι x x.injective (fun g => e g) hsm b b' h
  have hinj : Function.Injective C := by
    intro b b' h
    by_contra hne
    rcases lt_or_gt_of_ne hne with h1 | h1
    · have := hlt b b' h1; rw [h] at this; exact cv_asymm _ _ this this
    · have := hlt b' b h1; rw [h] at this; exact cv_asymm _ _ this this
  let U : Set (Set (ℝ × ℝ)) := Set.range C
  refine ⟨U, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩; exact cv_curve ι x x.injective _ b
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩
    simp only [C]
    rw [cv_fst ι x x.injective, cv_fst ι x x.injective]
    rcases le_total (ι b) (ι b') with h | h
    · right; exact Set.image_mono (fun g hg => lt_of_le_of_lt h hg)
    · left; exact Set.image_mono (fun g hg => lt_of_le_of_lt h hg)
  · rintro _ ⟨b, rfl⟩ _ ⟨b', rfl⟩ hne
    rcases lt_trichotomy b b' with h | h | h
    · exact Or.inl (hlt b b' h)
    · exact absurd (congrArg C h) hne
    · exact Or.inr (hlt b' b h)
  · let f : α.ToType → U := fun b => ⟨C b, b, rfl⟩
    haveI : IsAsymm U (fun C C' => CurveLt C.1 C'.1) := ⟨fun a b h1 h2 => cv_asymm _ _ h1 h2⟩
    let emb : ((· < ·) : α.ToType → α.ToType → Prop) ↪r (fun C C' : U => CurveLt C.1 C'.1) :=
      RelEmbedding.ofMonotone f (fun a b h => hlt a b h)
    have hsurj : Function.Surjective emb := by
      rintro ⟨_, b, rfl⟩; exact ⟨b, rfl⟩
    let φ := RelIso.ofSurjective emb hsurj
    haveI hwo : IsWellOrder U (fun C C' => CurveLt C.1 C'.1) := φ.symm.toRelEmbedding.isWellOrder
    refine ⟨hwo, ?_⟩
    rw [← Ordinal.type_toType α]
    exact Ordinal.type_eq.mpr ⟨φ.symm⟩
