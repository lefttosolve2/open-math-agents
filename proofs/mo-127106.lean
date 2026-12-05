import OMAStatements.S_mo_127106
import Mathlib
open OMA.S_mo_127106
namespace OMAAux_S_mo_127106

theorem main_aux :
    c ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) ∧ c ≠ 1 ∧
      ¬ IsConj c w ∧ ¬ IsConj c w⁻¹  := by
  have mem : c ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) := by
    set N := Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) with hN
    rw [← QuotientGroup.eq_one_iff]
    have hw : (QuotientGroup.mk' N) w = 1 :=
      (QuotientGroup.eq_one_iff _).mpr (Subgroup.subset_normalClosure rfl)
    have hx : (QuotientGroup.mk' N) x = ((QuotientGroup.mk' N) y ^ 2013)⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← map_pow, ← map_mul]
      exact hw
    show (QuotientGroup.mk' N) c = 1
    have comm : Commute ((QuotientGroup.mk' N) x) ((QuotientGroup.mk' N) y) := by
      rw [hx]
      exact (Commute.pow_self _ _).inv_left
    unfold c
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, comm.eq, mul_inv_cancel_right, mul_inv_cancel]
  let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
    FreeGroup.lift ![Equiv.swap 0 1, Equiv.swap 1 2]
  let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift ![Multiplicative.ofAdd (1:ℤ), 1]
  have ψx : ψ x = Multiplicative.ofAdd (1:ℤ) := by simp [ψ, x]
  have ψy : ψ y = 1 := by simp [ψ, y]
  have ψc : ψ c = 1 := by
    unfold c
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, ψx, ψy, mul_one, inv_one, mul_one, mul_inv_cancel]
  have ψw : ψ w = Multiplicative.ofAdd (1:ℤ) := by
    unfold w
    rw [map_mul, map_pow, ψx, ψy, one_pow, mul_one]
  have notconj : ∀ z : FreeGroup (Fin 2), ψ z ≠ 1 → ¬ IsConj c z := by
    intro z hz h
    have h1 := isConj_iff_eq.mp (ψ.map_isConj h)
    rw [ψc] at h1
    exact hz h1.symm
  have one_ne : (Multiplicative.ofAdd (1:ℤ)) ≠ 1 := by decide
  refine ⟨mem, ?_, ?_, ?_⟩
  · intro h
    have h1 := congrArg φ h
    have φx : φ x = Equiv.swap 0 1 := by simp [φ, x]
    have φy : φ y = Equiv.swap 1 2 := by simp [φ, y]
    unfold c at h1
    rw [map_mul, map_mul, map_mul, map_inv, map_inv, map_one, φx, φy] at h1
    exact absurd h1 (by decide)
  · refine notconj w ?_
    rw [ψw]
    exact one_ne
  · refine notconj w⁻¹ ?_
    rw [map_inv, ψw]
    exact inv_ne_one.mpr one_ne
end OMAAux_S_mo_127106

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by exact @OMAAux_S_mo_127106.main_aux
