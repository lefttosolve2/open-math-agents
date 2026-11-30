import OMAStatements.S_mo_127106
import Mathlib

-- Modulo `w`, `x = y^(-2013)` commutes with `y`, so `[x, y]` dies. `[x, y] ≠ 1` in `S₃`
-- (`x ↦ (0 1)`, `y ↦ (1 2)`). The exponent sum of `x` is a class function to `ℤ`, `0` on
-- `[x, y]` and `±1` on `w^{±1}`.

namespace OMA.P127106

open OMA.S_mo_127106

noncomputable def ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1

def φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2

theorem ψc : ψ c = 1 := by
  simp only [c, map_mul, map_inv]
  rw [mul_comm (ψ x) (ψ y)]
  group

theorem ψw : ψ w = Multiplicative.ofAdd 1 := by
  simp [w, x, y, ψ]

theorem not_conj (a : FreeGroup (Fin 2)) (ha : ψ a ≠ 1) : ¬ IsConj c a := by
  intro h
  obtain ⟨u, hu⟩ := isConj_iff.1 h
  apply ha
  rw [← hu, map_mul, map_mul, ψc, map_inv, mul_one, mul_inv_cancel]

end OMA.P127106

open OMA.P127106 OMA.S_mo_127106 in
theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  refine ⟨?_, ?_, not_conj w ?_, not_conj w⁻¹ ?_⟩
  · set N := Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2)))
    have hw : w ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton _)
    let q := QuotientGroup.mk' N
    have h1 : q x * q y ^ 2013 = 1 := by
      rw [← map_pow, ← map_mul]
      exact (QuotientGroup.eq_one_iff _).2 hw
    have h2 : q x = (q y ^ 2013)⁻¹ := eq_inv_of_mul_eq_one_left h1
    have hc : Commute (q x) (q y) := by
      rw [h2]; exact ((Commute.refl (q y)).pow_left 2013).inv_left
    have : q c = 1 := by
      simp only [c, map_mul, map_inv]
      rw [hc.eq]
      group
    exact (QuotientGroup.eq_one_iff c).1 this
  · intro h
    have := congrArg φ h
    simp only [c, x, y, φ, map_mul, map_inv, FreeGroup.lift_apply_of, map_one] at this
    revert this
    decide
  · rw [ψw]; decide
  · rw [map_inv, ψw]; decide
