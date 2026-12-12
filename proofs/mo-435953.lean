import OMAStatements.S_mo_435953

namespace OMA.P_mo_435953

open OMA.S_mo_435953

section FourDimIdentities

private lemma inner2_add_right (G : FourDimGaugeComplex) (α β γ : G.Omega2) :
    G.inner2 α (G.add2 β γ) = G.inner2 α β + G.inner2 α γ := by
  rw [G.inner2_comm, G.inner2_add_left, G.inner2_comm β, G.inner2_comm γ]

private lemma inner2_neg_right (G : FourDimGaugeComplex) (α β : G.Omega2) :
    G.inner2 α (G.neg2 β) = -G.inner2 α β := by
  rw [G.inner2_comm, G.inner2_neg_left, G.inner2_comm]

private lemma inner2_smul_right (G : FourDimGaugeComplex) (c : ℝ) (α β : G.Omega2) :
    G.inner2 α (G.smul2 c β) = c * G.inner2 α β := by
  rw [G.inner2_comm, G.inner2_smul_left, G.inner2_comm]

private lemma asd_hodge_identities (G : FourDimGaugeComplex) (Ψ : G.Omega2)
    (hasd : G.star2 Ψ = G.neg2 Ψ) :
    dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) ∧
    projMinus G (G.d1 (dStar2 G Ψ)) =
      G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ))) ∧
    projPlus G (G.d1 (dStar2 G Ψ)) =
      G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (G.neg2 (dStar3 G (G.d2 Ψ)))) ∧
    G.inner2 (projPlus G (G.d1 (dStar2 G Ψ))) (projPlus G (G.d1 (dStar2 G Ψ))) -
      G.inner2 (projMinus G (G.d1 (dStar2 G Ψ))) (projMinus G (G.d1 (dStar2 G Ψ))) =
      -G.inner2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ)) := by
  have hdstar2 : dStar2 G Ψ = G.star3 (G.d2 Ψ) := by
    unfold dStar2
    rw [hasd, G.d2_neg, G.star3_neg, G.neg1_neg1]
  have hkey : dStar3 G (G.d2 Ψ) = G.neg2 (G.star2 (G.d1 (dStar2 G Ψ))) := by
    unfold dStar3
    rw [← hdstar2]
  have hminus : projMinus G (G.d1 (dStar2 G Ψ)) =
      G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ))) := by
    unfold projMinus
    rw [hkey]
  have hplus : projPlus G (G.d1 (dStar2 G Ψ)) =
      G.smul2 (1 / 2 : ℝ) (G.add2 (G.d1 (dStar2 G Ψ)) (G.neg2 (dStar3 G (G.d2 Ψ)))) := by
    unfold projPlus
    rw [hkey, G.neg2_neg2]
  have henergy :
      G.inner2 (projPlus G (G.d1 (dStar2 G Ψ))) (projPlus G (G.d1 (dStar2 G Ψ))) -
        G.inner2 (projMinus G (G.d1 (dStar2 G Ψ))) (projMinus G (G.d1 (dStar2 G Ψ))) =
        -G.inner2 (G.d1 (dStar2 G Ψ)) (dStar3 G (G.d2 Ψ)) := by
    set α := G.d1 (dStar2 G Ψ)
    have hp : G.inner2 (projPlus G α) (projPlus G α) =
        (1 / 4 : ℝ) * (G.inner2 α α + 2 * G.inner2 α (G.star2 α) + G.inner2 α α) := by
      unfold projPlus
      rw [G.inner2_smul_left, inner2_smul_right, G.inner2_add_left, inner2_add_right,
        inner2_add_right, G.inner2_star2, G.inner2_comm (G.star2 α) α]
      ring
    have hm : G.inner2 (projMinus G α) (projMinus G α) =
        (1 / 4 : ℝ) * (G.inner2 α α - 2 * G.inner2 α (G.star2 α) + G.inner2 α α) := by
      unfold projMinus
      rw [G.inner2_smul_left, inner2_smul_right, G.inner2_add_left, inner2_add_right,
        inner2_add_right, inner2_neg_right, G.inner2_neg_left, inner2_neg_right, G.inner2_neg_left,
        G.inner2_star2, G.inner2_comm (G.star2 α) α]
      ring
    have hst : G.inner2 α (G.star2 α) = -G.inner2 α (dStar3 G (G.d2 Ψ)) := by
      rw [hkey, inner2_neg_right, neg_neg]
    rw [hp, hm, hst]
    ring
  exact ⟨hkey, hminus, hplus, henergy⟩

end FourDimIdentities

section PrincipalSymbols

private lemma fin3_forall {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ i : Fin 3, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | n + 3, h => exact absurd h (by omega)

private lemma fin4_forall {P : Fin 4 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) : ∀ i : Fin 4, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | n + 4, h => exact absurd h (by omega)

private lemma fin6_forall {P : Fin 6 → Prop}
    (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3) (h4 : P 4) (h5 : P 5) : ∀ i : Fin 6, P i := by
  intro ⟨n, hn⟩
  match n, hn with
  | 0, _ => exact h0
  | 1, _ => exact h1
  | 2, _ => exact h2
  | 3, _ => exact h3
  | 4, _ => exact h4
  | 5, _ => exact h5
  | n + 6, h => exact absurd h (by omega)

private lemma sum_fin3 (f : Fin 3 → ℝ) : ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have h : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma sum_fin4 (f : Fin 4 → ℝ) : ∑ i : Fin 4, f i = f 0 + f 1 + f 2 + f 3 := by
  have h : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma sum_fin6 (f : Fin 6 → ℝ) :
    ∑ i : Fin 6, f i = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 := by
  have h : (Finset.univ : Finset (Fin 6)) = {0, 1, 2, 3, 4, 5} := by decide
  rw [h]
  simp only [Finset.sum_insert, Finset.sum_singleton, Finset.mem_insert, Finset.mem_singleton,
    Fin.reduceEq, or_self, not_false_eq_true]
  ring

private lemma hodge_eigenbasis_properties :
    hodgeStar2Mat * sdBasisMat = sdBasisMat ∧
    hodgeStar2Mat * asdBasisMat = -asdBasisMat ∧
    sdBasisMat.transpose * sdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    asdBasisMat.transpose * asdBasisMat = (2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sdBasisMat.transpose * asdBasisMat = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · ext i j; revert i j
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin6, hodgeStar2Mat, sdBasisMat]
  · ext i j; revert i j
    refine fin6_forall ?_ ?_ ?_ ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin6, hodgeStar2Mat, asdBasisMat]
  · ext i j; revert i j
    refine fin3_forall ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin6, sdBasisMat] <;>
      ring
  · ext i j; revert i j
    refine fin3_forall ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin6, asdBasisMat] <;>
      ring
  · ext i j; revert i j
    refine fin3_forall ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [Matrix.mul_apply, sum_fin6, sdBasisMat, asdBasisMat]

private def extT_asd (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -ξ 1 | 0, 1 => -ξ 2 | 0, 2 => -ξ 3
    | 1, 0 => ξ 0  | 1, 1 => -ξ 3 | 1, 2 => ξ 2
    | 2, 0 => ξ 3  | 2, 1 => ξ 0  | 2, 2 => -ξ 1
    | 3, 0 => -ξ 2 | 3, 1 => ξ 1  | 3, 2 => ξ 0
    | _, _ => 0

private def extT_sd (ξ : Fin 4 → ℝ) : Matrix (Fin 4) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    match i.val, j.val with
    | 0, 0 => -ξ 1 | 0, 1 => -ξ 2 | 0, 2 => -ξ 3
    | 1, 0 => ξ 0  | 1, 1 => ξ 3  | 1, 2 => -ξ 2
    | 2, 0 => -ξ 3 | 2, 1 => ξ 0  | 2, 2 => ξ 1
    | 3, 0 => ξ 2  | 3, 1 => -ξ 1 | 3, 2 => ξ 0
    | _, _ => 0

private lemma extT_asd_eq (ξ : Fin 4 → ℝ) :
    (extSymbolMat ξ).transpose * asdBasisMat = extT_asd ξ := by
  ext i j; revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin3_forall ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, sum_fin6, extSymbolMat, asdBasisMat, extT_asd]

private lemma extT_sd_eq (ξ : Fin 4 → ℝ) :
    (extSymbolMat ξ).transpose * sdBasisMat = extT_sd ξ := by
  ext i j; revert i j
  refine fin4_forall ?_ ?_ ?_ ?_ <;>
    refine fin3_forall ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, sum_fin6, extSymbolMat, sdBasisMat, extT_sd]

private lemma sigmaMinusMinus_factored (ξ : Fin 4 → ℝ) :
    sigmaMinusMinus ξ = (1 / 2 : ℝ) • ((extT_asd ξ).transpose * extT_asd ξ) := by
  unfold sigmaMinusMinus
  rw [← Matrix.mul_assoc asdBasisMat.transpose, Matrix.mul_assoc (asdBasisMat.transpose * extSymbolMat ξ)]
  have hT : asdBasisMat.transpose * extSymbolMat ξ = ((extSymbolMat ξ).transpose * asdBasisMat).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hT, extT_asd_eq]

private lemma sigmaPlusMinus_factored (ξ : Fin 4 → ℝ) :
    sigmaPlusMinus ξ = (1 / 2 : ℝ) • ((extT_sd ξ).transpose * extT_asd ξ) := by
  unfold sigmaPlusMinus
  rw [← Matrix.mul_assoc sdBasisMat.transpose, Matrix.mul_assoc (sdBasisMat.transpose * extSymbolMat ξ)]
  have hT : sdBasisMat.transpose * extSymbolMat ξ = ((extSymbolMat ξ).transpose * sdBasisMat).transpose := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose]
  rw [hT, extT_sd_eq, extT_asd_eq]

private lemma sigmaPlusMinus_explicit (ξ : Fin 4 → ℝ) :
    sigmaPlusMinus ξ = Matrix.of fun i j =>
      match i.val, j.val with
      | 0, 0 => (ξ 0 ^ 2 + ξ 1 ^ 2 - ξ 2 ^ 2 - ξ 3 ^ 2) / 2
      | 0, 1 => -ξ 0 * ξ 3 + ξ 1 * ξ 2
      | 0, 2 => ξ 0 * ξ 2 + ξ 1 * ξ 3
      | 1, 0 => ξ 0 * ξ 3 + ξ 1 * ξ 2
      | 1, 1 => (ξ 0 ^ 2 - ξ 1 ^ 2 + ξ 2 ^ 2 - ξ 3 ^ 2) / 2
      | 1, 2 => -ξ 0 * ξ 1 + ξ 2 * ξ 3
      | 2, 0 => -ξ 0 * ξ 2 + ξ 1 * ξ 3
      | 2, 1 => ξ 0 * ξ 1 + ξ 2 * ξ 3
      | 2, 2 => (ξ 0 ^ 2 - ξ 1 ^ 2 - ξ 2 ^ 2 + ξ 3 ^ 2) / 2
      | _, _ => 0 := by
  rw [sigmaPlusMinus_factored]
  ext i j; revert i j
  refine fin3_forall ?_ ?_ ?_ <;>
    refine fin3_forall ?_ ?_ ?_ <;>
    simp [Matrix.mul_apply, sum_fin4, extT_sd, extT_asd] <;>
    ring

private lemma principal_symbol_dichotomy (ξ : Fin 4 → ℝ) :
    sigmaMinusMinus ξ = ((1 / 2 : ℝ) * normSq4 ξ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    (sigmaPlusMinus ξ).transpose * sigmaPlusMinus ξ =
      ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) ∧
    sigmaPlusMinus ξ * (sigmaPlusMinus ξ).transpose =
      ((1 / 4 : ℝ) * (normSq4 ξ) ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [sigmaMinusMinus_factored]
    ext i j; revert i j
    refine fin3_forall ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [normSq4, Matrix.mul_apply, sum_fin4, extT_asd] <;>
      ring
  · rw [sigmaPlusMinus_explicit]
    ext i j; revert i j
    refine fin3_forall ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [normSq4, Matrix.mul_apply, sum_fin3] <;>
      ring
  · rw [sigmaPlusMinus_explicit]
    ext i j; revert i j
    refine fin3_forall ?_ ?_ ?_ <;>
      refine fin3_forall ?_ ?_ ?_ <;>
      simp [normSq4, Matrix.mul_apply, sum_fin3] <;>
      ring

private lemma no_weitzenbock_for_dPlus_dStar :
    ¬ ∃ L : Matrix (Fin 3) (Fin 3) ℝ, ∀ ξ : Fin 4 → ℝ,
      sigmaPlusMinus ξ = normSq4 ξ • L := by
  rintro ⟨L, hL⟩
  let e0 : Fin 4 → ℝ := fun i => if i = 0 then 1 else 0
  let e2 : Fin 4 → ℝ := fun i => if i = 2 then 1 else 0
  have h0 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) (hL e0)
  have h2 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) (hL e2)
  rw [sigmaPlusMinus_explicit] at h0 h2
  simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, normSq4, e0, e2] at h0 h2
  have h0' : (1 / 2 : ℝ) = L 0 0 := by
    have h1 : ((1 : ℝ) ^ 2 + 0 ^ 2 - 0 ^ 2 - 0 ^ 2) / 2 =
        ((1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) * L 0 0 := by
      simpa using h0
    calc (1 / 2 : ℝ) = ((1 : ℝ) ^ 2 + 0 ^ 2 - 0 ^ 2 - 0 ^ 2) / 2 := by ring
      _ = ((1 : ℝ) ^ 2 + 0 ^ 2 + 0 ^ 2 + 0 ^ 2) * L 0 0 := h1
      _ = L 0 0 := by ring
  have h2' : -(1 / 2 : ℝ) = L 0 0 := by
    have h1 : ((0 : ℝ) ^ 2 + 0 ^ 2 - 1 ^ 2 - 0 ^ 2) / 2 =
        ((0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2) * L 0 0 := by
      simpa using h2
    calc -(1 / 2 : ℝ) = ((0 : ℝ) ^ 2 + 0 ^ 2 - 1 ^ 2 - 0 ^ 2) / 2 := by ring
      _ = ((0 : ℝ) ^ 2 + 0 ^ 2 + 1 ^ 2 + 0 ^ 2) * L 0 0 := h1
      _ = L 0 0 := by ring
  have h10 : (1 : ℝ) = 0 := by
    have hdiff : (1 / 2 : ℝ) - -(1 / 2 : ℝ) = L 0 0 - L 0 0 := congrArg₂ (· - ·) h0' h2'
    calc (1 : ℝ) = (1 / 2 : ℝ) - -(1 / 2 : ℝ) := by ring
      _ = L 0 0 - L 0 0 := hdiff
      _ = 0 := by ring
  exact one_ne_zero h10

end PrincipalSymbols

end OMA.P_mo_435953

theorem OMA.solution : type_of% @OMA.S_mo_435953.main :=
  ⟨OMA.P_mo_435953.asd_hodge_identities,
   OMA.P_mo_435953.hodge_eigenbasis_properties,
   OMA.P_mo_435953.principal_symbol_dichotomy,
   OMA.P_mo_435953.no_weitzenbock_for_dPlus_dStar⟩
