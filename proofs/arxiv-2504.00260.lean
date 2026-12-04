import OMAStatements.S_arxiv_2504_00260
import Mathlib

namespace OMA.P_arxiv_2504_00260

open OMA.S_arxiv_2504_00260

lemma precedes_refl {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ)) (x : J →₀ ℤ) :
    Precedes A x x := by
  refine ⟨0, fun i => ?_, ?_⟩
  · simp
  · simp

lemma precedes_trans {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ)) {x y z : J →₀ ℤ}
    (h₁ : Precedes A x y) (h₂ : Precedes A y z) : Precedes A x z := by
  obtain ⟨c₁, hc₁, e₁⟩ := h₁
  obtain ⟨c₂, hc₂, e₂⟩ := h₂
  refine ⟨c₁ + c₂, fun i => ?_, ?_⟩
  · rw [Finsupp.add_apply]
    exact add_nonpos (hc₁ i) (hc₂ i)
  · rw [map_add, ← e₁, ← e₂]
    abel

lemma precedes_antisymm {I J : Type*} (A : (I →₀ ℤ) →+ (J →₀ ℤ))
    (hA : Function.Injective A) {x y : J →₀ ℤ}
    (h₁ : Precedes A x y) (h₂ : Precedes A y x) : x = y := by
  obtain ⟨c₁, hc₁, e₁⟩ := h₁
  obtain ⟨c₂, hc₂, e₂⟩ := h₂
  have hsum : A (c₁ + c₂) = A 0 := by
    rw [map_add, ← e₁, ← e₂, map_zero]
    abel
  have h0 : c₁ + c₂ = 0 := hA hsum
  have hc : c₁ = 0 := by
    ext i
    have h := DFunLike.congr_fun h0 i
    rw [Finsupp.add_apply, Finsupp.zero_apply] at h
    have a := hc₁ i
    have b := hc₂ i
    rw [Finsupp.zero_apply]
    omega
  rw [hc, map_zero] at e₁
  exact (sub_eq_zero.mp e₁).symm

end OMA.P_arxiv_2504_00260

theorem OMA.solution : type_of% @OMA.S_arxiv_2504_00260.main := by
  intro I _ C q d independent T
  intro A
  have hinj : Function.Injective (T.toAddMonoidHom.comp A) := by
    rw [AddMonoidHom.coe_comp]
    exact T.injective.comp independent
  refine ⟨{ le := OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A)
            lt := fun a b =>
              OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) a b ∧
                ¬ OMA.S_arxiv_2504_00260.Precedes (T.toAddMonoidHom.comp A) b a
            le_refl := fun x => OMA.P_arxiv_2504_00260.precedes_refl _ x
            le_trans := fun _ _ _ h₁ h₂ => OMA.P_arxiv_2504_00260.precedes_trans _ h₁ h₂
            le_antisymm := fun _ _ h₁ h₂ =>
              OMA.P_arxiv_2504_00260.precedes_antisymm _ hinj h₁ h₂
            lt_iff_le_not_ge := fun _ _ => Iff.rfl }, ?_⟩
  intro x y
  refine ⟨Iff.rfl, ?_⟩
  constructor
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    have h : T.symm (y - x) = T.symm (T (A c)) := by
      rw [e]
      rfl
    rw [map_sub, AddEquiv.symm_apply_apply] at h
    exact h
  · rintro ⟨c, hc, e⟩
    refine ⟨c, hc, ?_⟩
    have h : T (T.symm y - T.symm x) = T (A c) := by rw [e]
    rw [map_sub, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply] at h
    rw [h]
    rfl
