import OMAStatements.S_mo_124827
import Mathlib

open CategoryTheory Opposite

theorem OMA.solution : type_of% @OMA.S_mo_124827.main := by
  intro A B C _ _ _ F R
  constructor
  · rintro ⟨e, U1, U2, U3⟩
    have key : ∃ E : ∀ a b c, ((F.obj a).obj b ⟶ c) ≃ (b ⟶ (R.obj (op a)).obj c),
        (∀ a b c (h : (F.obj a).obj b ⟶ c), (F.obj a).map (E a b c h) ≫ e a c = h) ∧
        (∀ a b c (h : (F.obj a).obj b ⟶ c) (k : b ⟶ (R.obj (op a)).obj c),
          (F.obj a).map k ≫ e a c = h → E a b c h = k) :=
      ⟨fun a b c =>
          ⟨fun h => Classical.choose (U1 a c b h).exists,
           fun k => (F.obj a).map k ≫ e a c,
           fun h => Classical.choose_spec (U1 a c b h).exists,
           fun k => (U1 a c b _).unique (Classical.choose_spec (U1 a c b _).exists) rfl⟩,
        fun a b c h => Classical.choose_spec (U1 a c b h).exists,
        fun a b c h k hk => (U1 a c b h).unique (Classical.choose_spec (U1 a c b h).exists) hk⟩
    obtain ⟨E, hspec, hE⟩ := key
    refine ⟨E, ?_, ?_, ?_⟩
    · intro a b b' c k h
      apply hE
      rw [Functor.map_comp, Category.assoc, hspec]
    · intro a b c c' g h
      apply hE
      rw [Functor.map_comp, Category.assoc, U2, ← Category.assoc, hspec]
    · intro a a' f b c h
      apply hE
      rw [Functor.map_comp, Category.assoc, ← U3, ← Category.assoc, (F.map f).naturality,
        Category.assoc, hspec]
  · rintro ⟨E, H1, H2, H3⟩
    have key : ∃ e : ∀ a c, (F.obj a).obj ((R.obj (op a)).obj c) ⟶ c,
        (∀ a b c (k : b ⟶ (R.obj (op a)).obj c),
          (F.obj a).map k ≫ e a c = (E a b c).symm k) ∧
        (∀ a c, E a ((R.obj (op a)).obj c) c (e a c) = 𝟙 _) := by
      refine ⟨fun a c => (E a ((R.obj (op a)).obj c) c).symm (𝟙 _), ?_, ?_⟩
      · intro a b c k
        apply (E a b c).injective
        rw [H1, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Category.comp_id]
      · intro a c
        exact Equiv.apply_symm_apply _ _
    obtain ⟨e, K, He⟩ := key
    refine ⟨e, ?_, ?_, ?_⟩
    · intro a c b h
      refine ExistsUnique.intro (E a b c h) ?_ ?_
      · show (F.obj a).map (E a b c h) ≫ e a c = h
        rw [K, Equiv.symm_apply_apply]
      · intro k' hk'
        have hk2 : (F.obj a).map k' ≫ e a c = h := hk'
        rw [K] at hk2
        rw [← hk2, Equiv.apply_symm_apply]
    · intro a c c' g
      rw [K]
      apply (E a _ c').injective
      rw [Equiv.apply_symm_apply, H2, He, Category.id_comp]
    · intro a a' f c
      rw [K]
      apply (E a _ c).injective
      rw [Equiv.apply_symm_apply, H3, He, Category.id_comp]
