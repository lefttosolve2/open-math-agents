import OMAReductions.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2

-- Credit: @Oceanswave

/-!
Proof of `OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1`.

Consider the `ℝ`-linear evaluation map `φ : restrictTotalDegree (Fin 2) ℝ d →ₗ[ℝ] (Fin t × Fin 4 → ℝ)`
sending `F` to `fun ik => MvPolynomial.eval (point ik.1 ik.2) F.val`. Its kernel is `W`. For each
`(i0, k0) : Fin t × Fin 4`, the polynomial
`L i0 k0 = (∏ j ∈ univ.erase i0, lineEq j) * (∏ m ∈ univ.erase k0, (X 0 - C (point i0 m 0)))`
has total degree at most `(t - 1) + 3 = t + 2 ≤ d`, vanishes at `point i k` for every `(i, k) ≠ (i0, k0)`,
and is nonzero at `point i0 k0`. Rescaling `L i0 k0` shows that `φ` is surjective, so rank-nullity
gives `finrank ℝ W + 4 * t = finrank ℝ (restrictTotalDegree (Fin 2) ℝ d)`.
-/

theorem OMA.solution :
    OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1 := by
  dsimp only [OMA.R_Erdos101_erdos_101_R3_H2_R1_H2_R2_H1_R1_H3_R1_H2_R2.H1]
  intro t d htd point lineEq hlineDeg honLine hoffLine hinj W hW
  let P := MvPolynomial.restrictTotalDegree (Fin 2) ℝ d
  let φ : P →ₗ[ℝ] (Fin t × Fin 4 → ℝ) :=
    { toFun := fun F ik => MvPolynomial.eval (point ik.1 ik.2) F.val
      map_add' := fun F G => by
        funext ik
        exact map_add (MvPolynomial.eval (point ik.1 ik.2)) F.val G.val
      map_smul' := fun c F => by
        funext ik
        simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C] }
  let L : Fin t → Fin 4 → MvPolynomial (Fin 2) ℝ := fun i0 k0 =>
    (∏ j ∈ Finset.univ.erase i0, lineEq j) *
      (∏ m ∈ Finset.univ.erase k0, (MvPolynomial.X 0 - MvPolynomial.C (point i0 m 0)))
  have hLmem : ∀ i0 k0, L i0 k0 ∈ P := by
    intro i0 k0
    rw [MvPolynomial.mem_restrictTotalDegree]
    have hdeg1 : (∏ j ∈ Finset.univ.erase i0, lineEq j).totalDegree ≤ t - 1 := by
      calc
        (∏ j ∈ Finset.univ.erase i0, lineEq j).totalDegree
            ≤ ∑ j ∈ Finset.univ.erase i0, (lineEq j).totalDegree :=
              MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _j ∈ Finset.univ.erase i0, 1 := Finset.sum_le_sum fun j _ => hlineDeg j
        _ = (Finset.univ.erase i0).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = t - 1 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_univ, Fintype.card_fin]
    have hdeg2 : (∏ m ∈ Finset.univ.erase k0,
        (MvPolynomial.X 0 - MvPolynomial.C (point i0 m 0) : MvPolynomial (Fin 2) ℝ)).totalDegree ≤ 3 := by
      calc
        (∏ m ∈ Finset.univ.erase k0,
            (MvPolynomial.X 0 - MvPolynomial.C (point i0 m 0) : MvPolynomial (Fin 2) ℝ)).totalDegree
            ≤ ∑ m ∈ Finset.univ.erase k0,
                (MvPolynomial.X 0 - MvPolynomial.C (point i0 m 0) : MvPolynomial (Fin 2) ℝ).totalDegree :=
              MvPolynomial.totalDegree_finsetProd _ _
        _ ≤ ∑ _m ∈ Finset.univ.erase k0, 1 := by
              refine Finset.sum_le_sum fun m _ => ?_
              exact (MvPolynomial.totalDegree_sub_C_le _ _).trans (MvPolynomial.totalDegree_X (0 : Fin 2)).le
        _ = (Finset.univ.erase k0).card := by rw [Finset.sum_const, smul_eq_mul, mul_one]
        _ = 3 := by
              rw [Finset.card_erase_of_mem (Finset.mem_univ k0), Finset.card_univ, Fintype.card_fin]
    have htpos : 0 < t := Nat.lt_of_le_of_lt (Nat.zero_le _) i0.isLt
    exact (MvPolynomial.totalDegree_mul _ _).trans (by omega)
  have hLeval_ne : ∀ i0 k0, MvPolynomial.eval (point i0 k0) (L i0 k0) ≠ 0 := by
    intro i0 k0
    dsimp only [L]
    rw [map_mul, map_prod, map_prod]
    refine mul_ne_zero ?_ ?_
    · rw [Finset.prod_ne_zero_iff]
      intro j hj
      exact hoffLine i0 j (Ne.symm (Finset.mem_erase.mp hj).1) k0
    · rw [Finset.prod_ne_zero_iff]
      intro m hm
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C]
      exact sub_ne_zero.mpr fun h => (Finset.mem_erase.mp hm).1 (hinj i0 h.symm)
  have hLeval_zero : ∀ i0 k0 i k, (i, k) ≠ (i0, k0) →
      MvPolynomial.eval (point i k) (L i0 k0) = 0 := by
    intro i0 k0 i k hne
    dsimp only [L]
    rw [map_mul, map_prod, map_prod]
    by_cases hi : i = i0
    · subst hi
      have hk : k ≠ k0 := fun h => hne (congrArg (Prod.mk i) h)
      refine mul_eq_zero_of_right _ (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩) ?_)
      rw [map_sub, MvPolynomial.eval_X, MvPolynomial.eval_C, sub_self]
    · refine mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩) ?_) _
      exact honLine i k
  have hsurj : Function.Surjective φ := by
    intro y
    let basis : Fin t × Fin 4 → P := fun ik =>
      (MvPolynomial.eval (point ik.1 ik.2) (L ik.1 ik.2))⁻¹ • ⟨L ik.1 ik.2, hLmem ik.1 ik.2⟩
    refine ⟨∑ ik : Fin t × Fin 4, y ik • basis ik, ?_⟩
    funext p
    rw [map_sum]
    simp only [Finset.sum_apply, map_smul, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single p]
    · change y p * MvPolynomial.eval (point p.1 p.2) (basis p).val = y p
      dsimp only [basis]
      simp only [Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      rw [inv_mul_cancel₀ (hLeval_ne p.1 p.2), mul_one]
    · intro ik _ hik
      change y ik * MvPolynomial.eval (point p.1 p.2) (basis ik).val = 0
      dsimp only [basis]
      simp only [Submodule.coe_smul_of_tower, MvPolynomial.smul_eq_C_mul, map_mul,
        MvPolynomial.eval_C]
      rw [hLeval_zero ik.1 ik.2 p.1 p.2 hik.symm, mul_zero, mul_zero]
    · intro hp
      exact absurd (Finset.mem_univ p) hp
  have hker : LinearMap.ker φ = W := by
    ext F
    rw [LinearMap.mem_ker, hW F]
    constructor
    · intro h i k
      exact congrFun h (i, k)
    · intro h
      funext ⟨i, k⟩
      exact h i k
  have hrk := LinearMap.finrank_range_add_finrank_ker φ
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fintype_fun_eq_card,
    Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, hker, add_comm, mul_comm] at hrk
  exact hrk
