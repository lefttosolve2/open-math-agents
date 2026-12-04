import OMAStatements.S_mo_233632
import Mathlib

namespace OMA.X_mo_233632
open OMA.S_mo_233632 Matrix

abbrev V (n : ℕ) := Fin n → ℤ

def lattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) : Submodule ℤ (V n) :=
  LinearMap.range A.mulVecLin

lemma mem_lattice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (x : V n) :
    x ∈ lattice A ↔ x ∈ Set.range A.mulVec := Iff.rfl

lemma quotient_card {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : A.det ≠ 0) :
    Nat.card (V n ⧸ lattice A) = A.det.natAbs := by
  let e : V n ≃ₗ[ℤ] lattice A :=
    LinearEquiv.ofInjective A.mulVecLin (Matrix.mulVec_injective_of_det_ne_zero hA)
  have h := (lattice A).natAbs_det_equiv e.toAddEquiv
  have he : (lattice A).subtype ∘ₗ AddMonoidHom.toIntLinearMap (e.toAddEquiv : V n →+ lattice A) =
      A.toLin' := by
    apply LinearMap.ext
    intro v
    rw [Matrix.toLin'_apply]
    rfl
  rw [he, LinearMap.det_toLin'] at h
  exact h.symm

noncomputable def quotientMap {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (V n)) :
    (↥T) → (V n ⧸ lattice A) := fun u => Submodule.Quotient.mk u.val

lemma quotientMap_eq {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (V n))
    (u v : ↥T) :
    quotientMap A T u = quotientMap A T v ↔ u.val - v.val ∈ Set.range A.mulVec :=
  (Submodule.Quotient.eq (lattice A)).trans (mem_lattice A _)

lemma injective_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (V n)) :
    Function.Injective (quotientMap A T) ↔
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → u - v ∉ Set.range A.mulVec := by
  constructor
  · intro h u hu v hv hne hmem
    exact hne (congrArg Subtype.val (h ((quotientMap_eq A T ⟨u, hu⟩ ⟨v, hv⟩).2 hmem)))
  · intro h u v he
    by_contra hne
    exact h u.val u.property v.val v.property (fun hval => hne (Subtype.ext hval))
      ((quotientMap_eq A T u v).1 he)

lemma tile_iff_bijective {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (T : Finset (V n)) :
    IsTile T (Set.range A.mulVec) ↔ Function.Bijective (quotientMap A T) := by
  constructor
  · rintro ⟨hd, hc⟩
    constructor
    · refine (injective_iff A T).2 fun u hu v hv hne hmem => ?_
      have hz : (0 : V n) ∈ Set.range A.mulVec := ⟨0, by simp⟩
      have hl : (0 : V n) ≠ u - v := by
        intro h
        exact hne (sub_eq_zero.mp h.symm)
      exact hd 0 hz (u - v) hmem hl u hu v hv (by abel)
    · intro w
      obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective (lattice A) w
      obtain ⟨u, hu, l, hl, hz⟩ := hc z
      refine ⟨⟨u, hu⟩, ?_⟩
      change (Submodule.Quotient.mk u : V n ⧸ lattice A) = Submodule.Quotient.mk z
      apply (Submodule.Quotient.eq (lattice A)).2
      rw [show u - z = -l by rw [hz]; abel]
      exact (lattice A).neg_mem ((mem_lattice A l).2 hl)
  · rintro ⟨hi, hs⟩
    constructor
    · intro l₁ hl₁ l₂ hl₂ hn u hu v hv he
      have hmem : u - v ∈ lattice A := by
        rw [show u - v = l₂ - l₁ by
          calc
            u - v = (u + l₁) - v - l₁ := by abel
            _ = l₂ - l₁ := by rw [he]; abel]
        exact (lattice A).sub_mem ((mem_lattice A l₂).2 hl₂) ((mem_lattice A l₁).2 hl₁)
      have huv : u = v := congrArg Subtype.val
        (hi ((quotientMap_eq A T ⟨u, hu⟩ ⟨v, hv⟩).2 ((mem_lattice A _).1 hmem)))
      exact hn (add_left_cancel (huv ▸ he))
    · intro z
      obtain ⟨u, hu⟩ := hs (Submodule.Quotient.mk z)
      change (Submodule.Quotient.mk u.val : V n ⧸ lattice A) = Submodule.Quotient.mk z at hu
      exact ⟨u.val, u.property, z - u.val,
        (mem_lattice A _).1 ((Submodule.Quotient.eq (lattice A)).1 hu.symm), by abel⟩

end OMA.X_mo_233632

theorem OMA.solution : type_of% @OMA.S_mo_233632.main := by
  classical
  intro n A T hA
  open OMA.X_mo_233632 in
  have hQ := quotient_card A hA
  letI : Finite (OMA.X_mo_233632.V n ⧸ OMA.X_mo_233632.lattice A) :=
    Nat.finite_of_card_ne_zero (hQ ▸ Int.natAbs_ne_zero.mpr hA)
  letI : Fintype (OMA.X_mo_233632.V n ⧸ OMA.X_mo_233632.lattice A) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card] at hQ
  rw [OMA.X_mo_233632.tile_iff_bijective, Fintype.bijective_iff_injective_and_card,
    Fintype.card_coe, hQ, OMA.X_mo_233632.injective_iff, and_comm]
