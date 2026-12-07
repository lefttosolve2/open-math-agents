import OMAStatements.S_mo_127106
import Mathlib

namespace OMA.S_mo_127106.Proof

private lemma pow_conj_self {G : Type*} [Group G] (y : G) (n : ℕ) :
    y ^ n * y * (y ^ n)⁻¹ = y := by
  rw [← pow_succ, pow_succ', mul_assoc, mul_inv_cancel, mul_one]

private lemma comm_mem_normalClosure {G : Type*} [Group G] (x y z : G)
    (hz : z * y * z⁻¹ = y) :
    x * y * x⁻¹ * y⁻¹ ∈ Subgroup.normalClosure ({x * z} : Set G) := by
  let w := x * z
  have hw : w ∈ Subgroup.normalClosure ({w} : Set G) :=
    Subgroup.subset_normalClosure (Set.mem_singleton w)
  have hwinv : w⁻¹ ∈ Subgroup.normalClosure ({w} : Set G) :=
    Subgroup.inv_mem _ hw
  have hconj : y * w⁻¹ * y⁻¹ ∈ Subgroup.normalClosure ({w} : Set G) :=
    Subgroup.Normal.conj_mem inferInstance _ hwinv y
  have hprod : w * (y * w⁻¹ * y⁻¹) ∈ Subgroup.normalClosure ({w} : Set G) :=
    Subgroup.mul_mem _ hw hconj
  have heq : x * y * x⁻¹ * y⁻¹ = w * (y * w⁻¹ * y⁻¹) := by
    dsimp only [w]
    rw [mul_inv_rev]
    calc x * y * x⁻¹ * y⁻¹
        = x * (z * y * z⁻¹) * x⁻¹ * y⁻¹ := by rw [hz]
      _ = x * z * (y * (z⁻¹ * x⁻¹) * y⁻¹) := by group
  rw [heq]
  exact hprod

private lemma not_isConj_of_ne {G H : Type*} [Group G] [CommGroup H]
    (ψ : G →* H) {u v : G} (hne : ψ u ≠ ψ v) : ¬ IsConj u v := by
  rintro ⟨g, hg⟩
  have h1 : ψ (g : G) * ψ u = ψ v * ψ (g : G) := by
    simpa [map_mul] using congrArg ψ hg.eq
  rw [mul_comm (ψ (g : G)) (ψ u)] at h1
  exact hne (mul_right_cancel h1)

private lemma not_conj_comm_mul_pow {G : Type*} [Group G] (x y : G)
    (ψ : G →* Multiplicative ℤ)
    (hx : ψ x = Multiplicative.ofAdd (1 : ℤ))
    (hy : ψ y = Multiplicative.ofAdd (0 : ℤ)) (n : ℕ) :
    ¬ IsConj (x * y * x⁻¹ * y⁻¹) (x * y ^ n) ∧
    ¬ IsConj (x * y * x⁻¹ * y⁻¹) (x * y ^ n)⁻¹ := by
  have hψc : ψ (x * y * x⁻¹ * y⁻¹) = Multiplicative.ofAdd (0 : ℤ) := by
    simp only [map_mul, map_inv, hx, hy]
    apply Multiplicative.toAdd.injective
    simp
  have hψw : ψ (x * y ^ n) = Multiplicative.ofAdd (1 : ℤ) := by
    rw [map_mul, map_pow, hx, hy]
    have h1 : Multiplicative.ofAdd (0 : ℤ) = (1 : Multiplicative ℤ) := rfl
    rw [h1, one_pow, mul_one]
  have hψwinv : ψ (x * y ^ n)⁻¹ = (Multiplicative.ofAdd (1 : ℤ))⁻¹ := by
    rw [map_inv, hψw]
  refine ⟨not_isConj_of_ne ψ ?_, not_isConj_of_ne ψ ?_⟩
  · rw [hψc, hψw]
    intro h
    exact absurd (congrArg Multiplicative.toAdd h) (by norm_num)
  · rw [hψc, hψwinv]
    intro h
    have hadd := congrArg Multiplicative.toAdd h
    simp at hadd

end OMA.S_mo_127106.Proof

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  have hmem : OMA.S_mo_127106.c ∈
      Subgroup.normalClosure ({OMA.S_mo_127106.w} : Set (FreeGroup (Fin 2))) :=
    OMA.S_mo_127106.Proof.comm_mem_normalClosure
      OMA.S_mo_127106.x OMA.S_mo_127106.y (OMA.S_mo_127106.y ^ 2013)
      (OMA.S_mo_127106.Proof.pow_conj_self OMA.S_mo_127106.y 2013)
  have hc_ne : OMA.S_mo_127106.c ≠ 1 := by
    let φ : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
      FreeGroup.lift ![Equiv.swap (0 : Fin 3) 1, Equiv.swap (1 : Fin 3) 2]
    intro hc1
    have h1 : φ OMA.S_mo_127106.c = 1 := by rw [hc1, map_one]
    have h2 : φ OMA.S_mo_127106.c ≠ 1 := by
      simp only [φ, OMA.S_mo_127106.c, OMA.S_mo_127106.x, OMA.S_mo_127106.y,
        map_mul, map_inv, FreeGroup.lift_apply_of]
      decide
    exact h2 h1
  let ψ : FreeGroup (Fin 2) →* Multiplicative ℤ :=
    FreeGroup.lift ![Multiplicative.ofAdd (1 : ℤ), Multiplicative.ofAdd (0 : ℤ)]
  have hψx : ψ OMA.S_mo_127106.x = Multiplicative.ofAdd (1 : ℤ) := by
    simp [ψ, OMA.S_mo_127106.x]
  have hψy : ψ OMA.S_mo_127106.y = Multiplicative.ofAdd (0 : ℤ) := by
    simp [ψ, OMA.S_mo_127106.y]
  have hnc := OMA.S_mo_127106.Proof.not_conj_comm_mul_pow
    OMA.S_mo_127106.x OMA.S_mo_127106.y ψ hψx hψy 2013
  exact ⟨hmem, hc_ne, hnc.1, hnc.2⟩
