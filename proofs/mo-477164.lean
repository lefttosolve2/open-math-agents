import OMAStatements.S_mo_477164

/-!
# Integer traces and direct summands

Source: https://mathoverflow.net/questions/477164 (user267839, CC BY-SA)
Credit: @czm111111

For a retraction, factor the complementary idempotent through the cokernel.
For a triangle, apply Yoneda exactness to its rotation and lift back along
the shift equivalence. Finally projection away from the torsion summand of
ℤ × (ℤ/n) gives a sharp obstruction to dividing a trace by its degree.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OMA.IntegralTrace

open OMA.S_mo_477164

section Additive

variable {T : Type*} [Category T] [Preadditive T] {B C : T} {f : B ⟶ C}

lemma bezout (m n : ℤ) (h : IsCoprime m n) (hm : HasTrace f m) (hn : HasTrace f n) :
    HasTrace f 1 := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨r, hr⟩ := hm
  obtain ⟨s, hs⟩ := hn
  refine ⟨a • r + b • s, ?_⟩
  rw [Preadditive.comp_add, Preadditive.comp_zsmul, Preadditive.comp_zsmul,
    hr, hs, smul_smul, smul_smul, ← add_smul, hab]

variable [HasBinaryBiproducts T]

lemma necessary (h : Summand f) : HasCokernel f ∧ HasTrace f 1 := by
  obtain ⟨D, e, he⟩ := h
  refine ⟨?_, e.hom ≫ biprod.fst, by rw [← Category.assoc, he]; simp⟩
  have hl : (biprod.inl : B ⟶ B ⊞ D) ≫ e.inv = f := by rw [← he]; simp
  have hz : f ≫ e.hom ≫ biprod.snd = 0 := by rw [← Category.assoc, he]; simp
  refine HasColimit.mk ⟨_, CokernelCofork.IsColimit.ofπ (e.hom ≫ biprod.snd) hz
    (fun g _ => biprod.inr ≫ e.inv ≫ g) ?_ ?_⟩
  · intro Z g hg
    apply (cancel_epi e.inv).mp
    apply biprod.hom_ext'
    · simp only [Category.assoc, Iso.inv_hom_id_assoc, biprod.inl_snd_assoc, zero_comp]
      rw [← Category.assoc, hl, hg]
    · simp
  · intro Z g _ m hm
    rw [← hm]
    simp

lemma additive_criterion : Summand f ↔ HasCokernel f ∧ HasTrace f 1 := by
  refine ⟨necessary, ?_⟩
  rintro ⟨hc, r, hr⟩
  rw [one_smul] at hr
  have hz : f ≫ (𝟙 C - r ≫ f) = 0 := by
    rw [Preadditive.comp_sub, ← Category.assoc, hr]
    simp
  let i := cokernel.desc f (𝟙 C - r ≫ f) hz
  have hpi : cokernel.π f ≫ i = 𝟙 C - r ≫ f := cokernel.π_desc _ _ _
  have hip : i ≫ cokernel.π f = 𝟙 _ := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [← Category.assoc, hpi, Preadditive.sub_comp]
    simp
  have hir : i ≫ r = 0 := by
    apply (cancel_epi (cokernel.π f)).mp
    rw [← Category.assoc, hpi, Preadditive.sub_comp]
    simp [hr]
  have h₁ : biprod.lift r (cokernel.π f) ≫ biprod.desc f i = 𝟙 _ := by
    rw [biprod.lift_desc, hpi, add_sub_cancel]
  have h₂ : biprod.desc f i ≫ biprod.lift r (cokernel.π f) = 𝟙 _ := by
    apply biprod.hom_ext' <;> apply biprod.hom_ext <;> simp [hr, hir, hip]
  refine ⟨cokernel f, ⟨_, _, h₁, h₂⟩, ?_⟩
  change f ≫ biprod.lift r (cokernel.π f) = biprod.inl
  apply biprod.hom_ext <;> simp [hr]

end Additive

section TriangleCase

variable {T : Type*} [Category T] [Preadditive T] [HasZeroObject T]
  [HasShift T ℤ] [∀ n : ℤ, (shiftFunctor T n).Additive] [Pretriangulated T]
  (t : Triangle T) (ht : t ∈ distTriang T)

include ht

lemma trace_criterion (n : ℤ) : HasTrace t.mor₁ n ↔ n • t.mor₃ = 0 := by
  constructor
  · rintro ⟨r, hr⟩
    have hs := congrArg (shiftFunctor T (1 : ℤ)).map hr
    rw [Functor.map_comp, Functor.map_zsmul, CategoryTheory.Functor.map_id] at hs
    have hm := congrArg (fun a => t.mor₃ ≫ a) hs
    rw [← Category.assoc, comp_distTriang_mor_zero₃₁ t ht, zero_comp,
      Preadditive.comp_zsmul, Category.comp_id] at hm
    exact hm.symm
  · intro h
    obtain ⟨g, hg⟩ := Triangle.yoneda_exact₃ _ (rot_of_distTriang t ht)
      (n • 𝟙 (t.obj₁⟦(1 : ℤ)⟧)) (by
        change t.mor₃ ≫ (n • 𝟙 _) = 0
        rw [Preadditive.comp_zsmul, Category.comp_id, h])
    change t.obj₂⟦(1 : ℤ)⟧ ⟶ t.obj₁⟦(1 : ℤ)⟧ at g
    refine ⟨(shiftFunctor T (1 : ℤ)).preimage (-g), ?_⟩
    apply (shiftFunctor T (1 : ℤ)).map_injective
    rw [Functor.map_comp, Functor.map_preimage, Functor.map_zsmul, CategoryTheory.Functor.map_id,
      Preadditive.comp_neg, ← Preadditive.neg_comp]
    exact hg.symm

lemma split_from_one (h : HasTrace t.mor₁ 1) :
    ∃ e : t.obj₂ ≅ t.obj₁ ⊞ t.obj₃,
      t.mor₁ ≫ e.hom = biprod.inl ∧ t.mor₂ = e.hom ≫ biprod.snd := by
  have hz := (trace_criterion t ht 1).mp h
  rw [one_smul] at hz
  exact exists_iso_binaryBiproduct_of_distTriang t ht hz

lemma triangle_criterion : Summand t.mor₁ ↔ t.mor₃ = 0 := by
  constructor
  · intro h
    simpa only [one_smul] using (trace_criterion t ht 1).mp (necessary h).2
  · intro hz
    obtain ⟨e, he, _⟩ := exists_iso_binaryBiproduct_of_distTriang t ht hz
    exact ⟨_, e, he⟩

end TriangleCase

lemma torsion_example (n : ℕ) (hn : 2 ≤ n) :
    ∃ (B C : ModuleCat.{0} ℤ) (f : B ⟶ C),
      HasTrace f n ∧ (n : ℤ) • 𝟙 B ≠ 0 ∧ ∀ g : B ⟶ C, ¬Summand g := by
  have : Fact (1 < n) := ⟨hn⟩
  have : NeZero n := ⟨by omega⟩
  let B := ModuleCat.of ℤ (ℤ × ZMod n)
  let C := ModuleCat.of ℤ ℤ
  let f : B ⟶ C := ModuleCat.ofHom (LinearMap.fst ℤ ℤ (ZMod n))
  let s : C ⟶ B := ModuleCat.ofHom (LinearMap.inl ℤ ℤ (ZMod n))
  have kills (x : ZMod n) : (n : ℤ) • x = 0 := by simp [zsmul_eq_mul]
  refine ⟨B, C, f, ⟨(n : ℤ) • s, ?_⟩, ?_, ?_⟩
  · rw [Preadditive.comp_zsmul]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    rintro ⟨x, y⟩
    change (n : ℤ) • (x, (0 : ZMod n)) = (n : ℤ) • (x, y)
    exact Prod.ext rfl ((kills 0).trans (kills y).symm)
  · intro h
    have h' := congrArg (fun p : B ⟶ B => (p.hom ((1 : ℤ), (0 : ZMod n))).1) h
    change (n : ℤ) • (1 : ℤ) = 0 at h'
    rw [zsmul_eq_mul, mul_one] at h'
    exact (Int.ofNat_ne_zero.mpr (NeZero.ne n)) h'
  · intro g h
    obtain ⟨r, hr⟩ := (necessary h).2
    rw [one_smul] at hr
    let y : ℤ × ZMod n := (0, 1)
    have hy : (n : ℤ) • y = 0 := by
      exact Prod.ext (show (n : ℤ) • (0 : ℤ) = 0 from smul_zero _) (kills 1)
    have hz : g.hom y = (0 : ℤ) := by
      have h₀ : (n : ℤ) • (g.hom y : ℤ) = 0 := by
        rw [← map_zsmul, hy, map_zero]
      rw [zsmul_eq_mul] at h₀
      exact (mul_eq_zero.mp h₀).resolve_left (Int.ofNat_ne_zero.mpr (NeZero.ne n))
    have h' := congrArg (fun p : B ⟶ B => p.hom y) hr
    change r.hom (g.hom y) = y at h'
    rw [hz, map_zero] at h'
    have bad : (0 : ZMod n) = 1 := congrArg Prod.snd h'
    exact (zero_ne_one (α := ZMod n)) bad

end OMA.IntegralTrace

open OMA.S_mo_477164 OMA.IntegralTrace

theorem OMA.solution : type_of% @OMA.S_mo_477164.main := by
  refine ⟨?_, ?_, torsion_example⟩
  · intro T _ _ _ B C f
    refine ⟨additive_criterion, ?_⟩
    intro hc m n h hm hn
    exact additive_criterion.mpr ⟨hc, bezout m n h hm hn⟩
  · intro T _ _ _ _ _ _ t ht
    refine ⟨trace_criterion t ht, triangle_criterion t ht, ?_, ?_⟩
    · rintro n ⟨r, hr⟩ hi
      apply split_from_one t ht
      refine ⟨r ≫ inv (n • 𝟙 t.obj₁), ?_⟩
      rw [← Category.assoc, hr, IsIso.hom_inv_id, one_smul]
    · intro m n h hm hn
      obtain ⟨e, he, _⟩ := split_from_one t ht (bezout m n h hm hn)
      exact ⟨_, e, he⟩

end
