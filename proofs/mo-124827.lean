import OMAStatements.S_mo_124827
import Mathlib

/-!
Universal arrows give bijections `k ↦ F_a(k) ≫ e a c`; their inverses form the hom-set
equivalences, and naturality in each variable follows from the coherence equations.
Conversely the counit is `e a c := E⁻¹ (𝟙 _)`, and the universal property and coherences
follow from the naturality of `E` after applying the injective maps `E`.
-/

open CategoryTheory Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_124827.main := by
  intro A B C _ _ _ F R
  constructor
  · rintro ⟨e, hU, hnat, hdin⟩
    have hbij : ∀ a b c, Function.Bijective
        (fun k : b ⟶ (R.obj (op a)).obj c => (F.obj a).map k ≫ e a c) := fun a b c =>
      ⟨fun k k' hkk => (hU a c b ((F.obj a).map k' ≫ e a c)).unique hkk rfl,
        fun h => (hU a c b h).exists⟩
    obtain ⟨E, hΦ, hE⟩ : ∃ E : ∀ a b c, ((F.obj a).obj b ⟶ c) ≃ (b ⟶ (R.obj (op a)).obj c),
        (∀ a b c h, (F.obj a).map (E a b c h) ≫ e a c = h) ∧
        ∀ a b c h k, E a b c h = k ↔ h = (F.obj a).map k ≫ e a c :=
      ⟨fun a b c => (Equiv.ofBijective _ (hbij a b c)).symm,
        fun a b c h => (Equiv.ofBijective _ (hbij a b c)).apply_symm_apply h,
        fun _ _ _ _ _ => Equiv.symm_apply_eq _⟩
    refine ⟨E, fun _ _ _ _ _ _ => (hE _ _ _ _ _).mpr ?_, fun _ _ _ _ _ _ => (hE _ _ _ _ _).mpr ?_,
      fun _ _ _ _ _ _ => (hE _ _ _ _ _).mpr ?_⟩
    · rw [Functor.map_comp, Category.assoc, hΦ]
    · rw [Functor.map_comp, Category.assoc, hnat, ← Category.assoc, hΦ]
    · rw [Functor.map_comp, Category.assoc, ← hdin, NatTrans.naturality_assoc, hΦ]
  · rintro ⟨E, h1, h2, h3⟩
    obtain ⟨e, he⟩ : ∃ e : ∀ a c, (F.obj a).obj ((R.obj (op a)).obj c) ⟶ c,
        ∀ a c, E a _ c (e a c) = 𝟙 _ :=
      ⟨fun a c => (E a _ c).symm (𝟙 _), fun _ _ => Equiv.apply_symm_apply _ _⟩
    have hk : ∀ a b c (k : b ⟶ (R.obj (op a)).obj c), E a b c ((F.obj a).map k ≫ e a c) = k :=
      fun _ _ _ _ => by rw [h1, he, Category.comp_id]
    refine ⟨e, fun a c b h => ⟨E a b c h, (E a b c).injective (hk a b c (E a b c h)),
      fun k hk' => (hk a b c k).symm.trans (congrArg (E a b c) hk')⟩,
      fun a _ c' _ => (E a _ c').injective ?_, fun a _ _ c => (E a _ c).injective ?_⟩
    · rw [hk, h2, he, Category.id_comp]
    · rw [h3, he, Category.id_comp, hk]
