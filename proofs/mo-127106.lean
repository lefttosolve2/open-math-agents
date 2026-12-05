import OMAStatements.S_mo_127106
import Mathlib

/-!
# Proof for MathOverflow 127106

Proves all four conjuncts of `OMA.S_mo_127106.main` for `w = x * y ^ 2013` and `c = [x, y]` in
`FreeGroup (Fin 2)`:
1. `c = w * (y * w⁻¹ * y⁻¹)` lies in `Subgroup.normalClosure {w}`.
2. `c ≠ 1` via the homomorphism `x ↦ (0 1), y ↦ (1 2)` into `Equiv.Perm (Fin 3)`.
3. `¬ IsConj c w` and `¬ IsConj c w⁻¹` via the exponent-sum homomorphism into `Multiplicative ℤ`.
-/

namespace OMA.P_mo_127106

private lemma mul_conj_mem_normalClosure (u v : FreeGroup (Fin 2)) :
    u * (v * u⁻¹ * v⁻¹) ∈ Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2))) := by
  have hu : u ∈ Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2))) :=
    Subgroup.subset_normalClosure rfl
  have huinv : u⁻¹ ∈ Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2))) := inv_mem hu
  have hnorm : (Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2)))).Normal := inferInstance
  have hconj : v * u⁻¹ * v⁻¹ ∈ Subgroup.normalClosure ({u} : Set (FreeGroup (Fin 2))) :=
    hnorm.conj_mem u⁻¹ huinv v
  exact mul_mem hu hconj

private lemma pow_conj_eq (a b : FreeGroup (Fin 2)) (k : ℕ) :
    (a * b ^ k) * (b * (a * b ^ k)⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ := by
  have hcomm : b ^ k * b = b * b ^ k := by
    rw [← pow_succ, ← pow_succ']
  calc (a * b ^ k) * (b * (a * b ^ k)⁻¹ * b⁻¹)
      = a * (b ^ k * b) * (b ^ k)⁻¹ * a⁻¹ * b⁻¹ := by
        simp only [mul_inv_rev, mul_assoc]
    _ = a * (b * b ^ k) * (b ^ k)⁻¹ * a⁻¹ * b⁻¹ := by
        rw [hcomm]
    _ = a * b * (b ^ k * (b ^ k)⁻¹) * a⁻¹ * b⁻¹ := by
        simp only [mul_assoc]
    _ = a * b * a⁻¹ * b⁻¹ := by
        simp only [mul_inv_cancel, mul_one]

end OMA.P_mo_127106

open OMA.S_mo_127106

/-- Proves `OMA.S_mo_127106.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  have hc_mem : c ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) := by
    have hmem := OMA.P_mo_127106.mul_conj_mem_normalClosure w y
    have hc_eq : w * (y * w⁻¹ * y⁻¹) = c := by
      dsimp only [w, c]
      exact OMA.P_mo_127106.pow_conj_eq x y 2013
    rwa [hc_eq] at hmem
  have hc_ne1 : c ≠ 1 := by
    let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift fun i => if i = 0 then Equiv.swap 0 1 else Equiv.swap 1 2
    have hφc : φ c ≠ 1 := by
      simp only [c, x, y, φ, map_mul, map_inv]
      simp only [FreeGroup.lift_apply_of]
      decide
    exact fun h => hφc (by rw [h, map_one])
  let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift fun _ => Multiplicative.ofAdd (1 : ℤ)
  have hψc : ψ c = 1 := by
    simp [c, x, y, ψ]
  have hψw : ψ w = Multiplicative.ofAdd (2014 : ℤ) := by
    apply Multiplicative.toAdd.injective
    simp [w, x, y, ψ]
  have hψ_conj : ∀ u : FreeGroup (Fin 2), ψ (u * c * u⁻¹) = 1 := by
    intro u
    rw [map_mul, map_mul, map_inv, hψc, mul_one, mul_inv_cancel]
  have hnc1 : ¬ IsConj c w := by
    intro h
    obtain ⟨u, hu⟩ := isConj_iff.mp h
    have heq := (hψ_conj u).symm.trans (congr_arg ψ hu)
    rw [hψw] at heq
    have h0 : (0 : ℤ) = 2014 := congr_arg Multiplicative.toAdd heq
    omega
  have hnc2 : ¬ IsConj c w⁻¹ := by
    intro h
    obtain ⟨u, hu⟩ := isConj_iff.mp h
    have heq := (hψ_conj u).symm.trans (congr_arg ψ hu)
    have heq' : (1 : Multiplicative ℤ) * ψ w = 1 := by
      calc (1 : Multiplicative ℤ) * ψ w = ψ w⁻¹ * ψ w := by rw [heq]
        _ = ψ (w⁻¹ * w) := (map_mul ψ w⁻¹ w).symm
        _ = 1 := by rw [inv_mul_cancel, map_one]
    rw [one_mul, hψw] at heq'
    have h0 : (2014 : ℤ) = 0 := congr_arg Multiplicative.toAdd heq'
    omega
  exact ⟨hc_mem, hc_ne1, hnc1, hnc2⟩
