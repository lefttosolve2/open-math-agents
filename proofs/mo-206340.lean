import OMAStatements.S_mo_206340

open Polynomial

private lemma mem_degreeLT_sum {K : Type*} [Field K] (d : ℕ) (c : Fin (d + 1) → K) :
    (∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ)) ∈ Polynomial.degreeLT K (d + 1) := by
  rw [Polynomial.mem_degreeLT]
  refine (Polynomial.degree_sum_le _ _).trans_lt ?_
  rw [Finset.sup_lt_iff]
  · intro j _
    calc
      (C (c j) * X ^ (j : ℕ)).degree ≤ (C (c j)).degree + (X ^ (j : ℕ)).degree :=
        Polynomial.degree_mul_le _ _
      _ ≤ 0 + (j : ℕ) := by
        gcongr
        · exact Polynomial.degree_C_le
        · exact Polynomial.degree_X_pow_le _
      _ = ((j : ℕ) : WithBot ℕ) := by simp
      _ < ((d + 1 : ℕ) : WithBot ℕ) := WithBot.coe_lt_coe.mpr j.isLt
  · exact WithBot.bot_lt_coe _

private noncomputable def degLTEquiv (K : Type*) [Field K] (d : ℕ) :
    (Fin (d + 1) → K) ≃ₗ[K] Polynomial.degreeLT K (d + 1) where
  toFun c := ⟨∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ), mem_degreeLT_sum d c⟩
  invFun p j := p.val.coeff j.val
  map_add' c₁ c₂ := by
    ext k
    simp [Finset.sum_add_distrib, add_mul]
  map_smul' r c := by
    ext k
    simp [Finset.smul_sum, Polynomial.smul_eq_C_mul, mul_assoc]
  left_inv c := by
    ext i
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (j : ℕ) ≠ (i : ℕ) := fun h => hji (Fin.ext h)
      simp [hne.symm]
    · simp
  right_inv p := by
    ext k
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hk : k < d + 1
    · rw [Finset.sum_eq_single ⟨k, hk⟩]
      · simp
      · intro j _ hjk
        have hne : (j : ℕ) ≠ k := fun h => hjk (Fin.ext h)
        simp [hne.symm]
      · simp
    · have hmem : p.val ∈ Polynomial.degreeLT K (d + 1) := p.property
      rw [Polynomial.mem_degreeLT] at hmem
      have hcoeff0 : p.val.coeff k = 0 := Polynomial.coeff_eq_zero_of_degree_lt (by
        have hle : ((d + 1 : ℕ) : WithBot ℕ) ≤ (k : WithBot ℕ) :=
          WithBot.coe_le_coe.mpr (le_of_not_gt hk)
        exact lt_of_lt_of_le hmem hle)
      rw [hcoeff0]
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : (j : ℕ) ≠ k := by omega
      simp [hne.symm]

theorem OMA.solution : type_of% @OMA.S_mo_206340.main := by
  intro K _ d S T
  let e := degLTEquiv K d
  have hcomp : (OMA.S_mo_206340.conditions K d S T).comp (e : (Fin (d + 1) → K) →ₗ[K] _) =
      (OMA.S_mo_206340.rows K d S T).mulVecLin := by
    apply LinearMap.ext
    intro c
    funext i
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, OMA.S_mo_206340.conditions,
      LinearMap.pi_apply, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct,
      OMA.S_mo_206340.rows]
    have he : ((e c : Polynomial.degreeLT K (d + 1)) : K[X]) =
        ∑ j : Fin (d + 1), C (c j) * X ^ (j : ℕ) := rfl
    cases i with
    | inl s =>
      dsimp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      rw [he, Polynomial.leval_apply, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm]
    | inr t =>
      dsimp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype]
      rw [he, Polynomial.leval_apply, map_sum, Polynomial.eval_finsetSum]
      refine Finset.sum_congr rfl fun j _ => ?_
      cases hj : (j : ℕ) with
      | zero => simp
      | succ m =>
        simp
        ring
  have hker_eq : LinearMap.ker (OMA.S_mo_206340.conditions K d S T) =
      Submodule.map (e : (Fin (d + 1) → K) →ₗ[K] _)
        (LinearMap.ker (OMA.S_mo_206340.rows K d S T).mulVecLin) := by
    ext p
    simp only [LinearMap.mem_ker, Submodule.mem_map, LinearEquiv.coe_coe]
    constructor
    · intro hp
      refine ⟨e.symm p, ?_, e.apply_symm_apply p⟩
      have h1 := congr_fun (congr_arg DFunLike.coe hcomp) (e.symm p)
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, e.apply_symm_apply] at h1
      exact h1.symm.trans hp
    · rintro ⟨c, hc, rfl⟩
      have h1 := congr_fun (congr_arg DFunLike.coe hcomp) c
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe] at h1
      exact h1.trans hc
  have hfin_ker : Module.finrank K (LinearMap.ker (OMA.S_mo_206340.conditions K d S T)) =
      Module.finrank K (LinearMap.ker (OMA.S_mo_206340.rows K d S T).mulVecLin) := by
    rw [hker_eq]
    exact LinearEquiv.finrank_map_eq e _
  have hnullity : Module.finrank K (LinearMap.range (OMA.S_mo_206340.rows K d S T).mulVecLin) +
      Module.finrank K (LinearMap.ker (OMA.S_mo_206340.rows K d S T).mulVecLin) = d + 1 := by
    have h := LinearMap.finrank_range_add_finrank_ker (OMA.S_mo_206340.rows K d S T).mulVecLin
    simpa [Module.finrank_fin_fun] using h
  have hrank : (OMA.S_mo_206340.rows K d S T).rank =
      Module.finrank K (LinearMap.range (OMA.S_mo_206340.rows K d S T).mulVecLin) := rfl
  have hker_val : Module.finrank K (LinearMap.ker (OMA.S_mo_206340.conditions K d S T)) =
      d + 1 - (OMA.S_mo_206340.rows K d S T).rank := by
    rw [hfin_ker, hrank]
    omega
  refine ⟨hker_val, ?_⟩
  rw [hker_val]
  have hheight : (OMA.S_mo_206340.rows K d S T).rank ≤ S.card + T.card := by
    have h1 := (OMA.S_mo_206340.rows K d S T).rank_le_card_height
    simpa [Fintype.card_sum, Fintype.card_coe] using h1
  exact Nat.sub_le_sub_left hheight (d + 1)
