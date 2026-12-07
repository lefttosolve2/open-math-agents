import OMAStatements.S_mo_109175

namespace OMA.S_mo_109175.Proof

open Matrix Polynomial
open scoped BigOperators

private lemma charpoly_eval_eq_det {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℝ) (t : ℝ) :
    M.charpoly.eval t = (scalar α t - M).det :=
  Matrix.eval_charpoly M t

private lemma firstRow_neg {d : ℕ} (B : Block d) (n : ℕ) :
    -firstRow B n = firstRow (-B) n := by
  cases n with
  | zero => simp [firstRow]
  | succ m =>
    ext i j
    cases j <;> simp [firstRow]

private lemma scalar_sub_tridiag {d : ℕ} (A B : Block d) (t : ℝ) :
    ∀ (n : ℕ) (D : Block d),
      scalar (Blocks d n) t - tridiag A B n D =
        tridiag (scalar (Fin d) t - A) (-B) n (scalar (Fin d) t - D)
  | 0, _ => by
    ext ⟨_, h⟩ _
    exact absurd h (Nat.not_lt_zero _)
  | n + 1, D => by
    dsimp only [tridiag]
    have hih := scalar_sub_tridiag A B t n A
    ext i j
    cases i with
    | inl i =>
      cases j with
      | inl j => simp [Matrix.scalar_apply, Matrix.fromBlocks, Matrix.diagonal_apply]
      | inr j => simp [Matrix.scalar_apply, Matrix.fromBlocks, ← firstRow_neg]
    | inr i =>
      cases j with
      | inl j => simp [Matrix.scalar_apply, Matrix.fromBlocks, ← firstRow_neg]
      | inr j =>
        have h := congrFun (congrFun hih i) j
        simpa [Matrix.scalar_apply, Matrix.fromBlocks, Matrix.diagonal_apply] using h

private lemma tridiag_sub_rank_update {d : ℕ} (A B D : Block d) :
    ∀ n : ℕ,
      tridiag A B n A - (firstRow B n)ᵀ * D⁻¹ * firstRow B n =
        tridiag A B n (A - Bᵀ * D⁻¹ * B)
  | 0 => by
    ext ⟨_, h⟩ _
    exact absurd h (Nat.not_lt_zero _)
  | n + 1 => by
    dsimp only [tridiag, firstRow]
    have hprod : (fromCols B (0 : Matrix (Fin d) (Blocks d n) ℝ))ᵀ * D⁻¹ *
        fromCols B (0 : Matrix (Fin d) (Blocks d n) ℝ) =
        fromBlocks (Bᵀ * D⁻¹ * B) 0 0 0 := by
      ext i j
      cases i <;> cases j <;>
        simp [Matrix.mul_apply, Matrix.fromCols, Matrix.fromBlocks]
    rw [hprod]
    ext i j
    cases i <;> cases j <;> simp [Matrix.fromBlocks]

private lemma det_tridiag_succ {d n : ℕ} (A B D : Block d) (hD : D.det ≠ 0) :
    (tridiag A B (n + 1) D).det =
      D.det * (tridiag A B n (A - Bᵀ * D⁻¹ * B)).det := by
  have hunit : IsUnit D.det := isUnit_iff_ne_zero.mpr hD
  letI : Invertible D := Matrix.invertibleOfIsUnitDet D hunit
  dsimp only [tridiag]
  rw [Matrix.det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv, tridiag_sub_rank_update]

/-! ### Polynomial-matrix degree invariant -/

private def GoodPoly (d : ℕ) (P : Matrix (Fin d) (Fin d) ℝ[X]) (q : ℝ[X]) : Prop :=
  q.Monic ∧
  (∀ i : Fin d, (P i i).Monic ∧ (P i i).natDegree = q.natDegree + 1) ∧
  (∀ i j : Fin d, i ≠ j → (P i j).degree ≤ (q.natDegree : WithBot ℕ))

private lemma goodPoly_entry_degree_le {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ[X]} {q : ℝ[X]}
    (h : GoodPoly d P q) (i j : Fin d) :
    (P i j).degree ≤ ((q.natDegree + 1 : ℕ) : WithBot ℕ) := by
  by_cases hij : i = j
  · subst hij
    have hmon := (h.2.1 i).1
    have hdeg := (h.2.1 i).2
    rw [Polynomial.degree_eq_natDegree hmon.ne_zero, hdeg]
  · exact (h.2.2 i j hij).trans (WithBot.coe_le_coe.mpr (Nat.le_succ _))

private lemma goodPoly_det_monic {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ[X]} {q : ℝ[X]}
    (h : GoodPoly d P q) :
    P.det.Monic ∧ P.det.natDegree = d * (q.natDegree + 1) := by
  classical
  let r := q.natDegree
  rw [Matrix.det_apply]
  have h1_mem : (1 : Equiv.Perm (Fin d)) ∈ (Finset.univ : Finset (Equiv.Perm (Fin d))) :=
    Finset.mem_univ 1
  rw [← Finset.add_sum_erase _ _ h1_mem]
  have hdiag_monic : (∏ i : Fin d, P i i).Monic :=
    Polynomial.monic_prod_of_monic Finset.univ (fun i => P i i) fun i _ => (h.2.1 i).1
  have hdiag_deg : (∏ i : Fin d, P i i).natDegree = d * (r + 1) := by
    rw [Polynomial.natDegree_prod_of_monic _ _ (fun i _ => (h.2.1 i).1)]
    simp [r, (h.2.1 _).2]
  have hdiag_term : Equiv.Perm.sign (1 : Equiv.Perm (Fin d)) •
      (∏ i : Fin d, P ((1 : Equiv.Perm (Fin d)) i) i) = ∏ i : Fin d, P i i := by
    simp [Equiv.Perm.one_apply]
  rw [hdiag_term]
  have hrest_deg :
      (∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin d)),
        Equiv.Perm.sign σ • ∏ i : Fin d, P (σ i) i).degree <
        (∏ i : Fin d, P i i).degree := by
    rw [Polynomial.degree_eq_natDegree hdiag_monic.ne_zero, hdiag_deg]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    rw [Finset.sup_lt_iff (WithBot.bot_lt_coe _)]
    intro σ hσ
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hex : ∃ i₀ : Fin d, σ i₀ ≠ i₀ := by
      by_contra hall
      push_neg at hall
      exact hne1 (Equiv.ext hall)
    obtain ⟨i₀, hi₀⟩ := hex
    have hsign_le : (Equiv.Perm.sign σ • ∏ i : Fin d, P (σ i) i).degree ≤
        (∏ i : Fin d, P (σ i) i).degree := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
      · rw [hs]; simp
      · rw [hs]; simp
    refine hsign_le.trans_lt ?_
    refine (Polynomial.degree_prod_le _ _).trans_lt ?_
    have hsplit : (∑ i : Fin d, (P (σ i) i).degree) =
        (P (σ i₀) i₀).degree + ∑ i ∈ Finset.univ.erase i₀, (P (σ i) i).degree :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ i₀)).symm
    rw [hsplit]
    have hle_i0 : (P (σ i₀) i₀).degree ≤ (r : WithBot ℕ) := h.2.2 (σ i₀) i₀ hi₀
    have hle_rest : (∑ i ∈ Finset.univ.erase i₀, (P (σ i) i).degree) ≤
        ∑ _i ∈ Finset.univ.erase i₀, ((r + 1 : ℕ) : WithBot ℕ) :=
      Finset.sum_le_sum fun i _ => goodPoly_entry_degree_le h (σ i) i
    have hsum_rest : (∑ _i ∈ Finset.univ.erase i₀, ((r + 1 : ℕ) : WithBot ℕ)) =
        (((d - 1) * (r + 1) : ℕ) : WithBot ℕ) := by
      rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i₀),
        Finset.card_univ, Fintype.card_fin]
      norm_cast
    have hd_pos : 1 ≤ d := Fin.pos i₀
    have hadd_le : (P (σ i₀) i₀).degree + ∑ i ∈ Finset.univ.erase i₀, (P (σ i) i).degree ≤
        ((r + (d - 1) * (r + 1) : ℕ) : WithBot ℕ) := by
      calc (P (σ i₀) i₀).degree + ∑ i ∈ Finset.univ.erase i₀, (P (σ i) i).degree
          ≤ (r : WithBot ℕ) + (((d - 1) * (r + 1) : ℕ) : WithBot ℕ) := by
            rw [← hsum_rest]
            exact add_le_add hle_i0 hle_rest
        _ = ((r + (d - 1) * (r + 1) : ℕ) : WithBot ℕ) := by norm_cast
    refine hadd_le.trans_lt (WithBot.coe_lt_coe.mpr ?_)
    have hmul : (d - 1) * (r + 1) + (r + 1) = d * (r + 1) := by
      conv_rhs => rw [show d = (d - 1) + 1 by omega]
      rw [Nat.add_mul, one_mul]
    calc r + (d - 1) * (r + 1) < (d - 1) * (r + 1) + (r + 1) := by omega
      _ = d * (r + 1) := hmul
  refine ⟨hdiag_monic.add_of_left hrest_deg, ?_⟩
  rw [Polynomial.natDegree_add_eq_left_of_degree_lt hrest_deg, hdiag_deg]

private lemma goodPoly_adjugate_degree_le {d : ℕ} {P : Matrix (Fin d) (Fin d) ℝ[X]} {q : ℝ[X]}
    (h : GoodPoly d P q) (i j : Fin d) :
    (P.adjugate i j).degree ≤ (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
  classical
  rw [Matrix.adjugate_apply, Matrix.det_apply]
  refine (Polynomial.degree_sum_le _ _).trans ?_
  rw [Finset.sup_le_iff]
  intro σ _
  have hsign_le : ((Equiv.Perm.sign σ : ℤ) •
      ∏ k : Fin d, (P.updateRow j (Pi.single i 1)) (σ k) k).degree ≤
      (∏ k : Fin d, (P.updateRow j (Pi.single i 1)) (σ k) k).degree := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs
    · rw [hs]; simp
    · rw [hs]; simp
  refine hsign_le.trans ((Polynomial.degree_prod_le _ _).trans ?_)
  let k₀ : Fin d := σ.symm j
  have hsplit : (∑ k : Fin d, ((P.updateRow j (Pi.single i 1)) (σ k) k).degree) =
      ((P.updateRow j (Pi.single i 1)) (σ k₀) k₀).degree +
      ∑ k ∈ Finset.univ.erase k₀, ((P.updateRow j (Pi.single i 1)) (σ k) k).degree :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ k₀)).symm
  rw [hsplit]
  have hk0 : ((P.updateRow j (Pi.single i 1)) (σ k₀) k₀).degree ≤ (0 : WithBot ℕ) := by
    have hσk0 : σ k₀ = j := Equiv.apply_symm_apply σ j
    rw [hσk0, Matrix.updateRow_self]
    by_cases hki : k₀ = i
    · subst hki; simp
    · simp [Pi.single_eq_of_ne hki]
  have hrest : (∑ k ∈ Finset.univ.erase k₀, ((P.updateRow j (Pi.single i 1)) (σ k) k).degree) ≤
      ∑ _k ∈ Finset.univ.erase k₀, ((q.natDegree + 1 : ℕ) : WithBot ℕ) := by
    refine Finset.sum_le_sum fun k hk => ?_
    have hne : σ k ≠ j := by
      intro heq
      have : k = k₀ := by simpa [k₀] using congrArg σ.symm heq
      exact (Finset.mem_erase.mp hk).1 this
    rw [Matrix.updateRow_ne hne]
    exact goodPoly_entry_degree_le h (σ k) k
  have hsum_rest : (∑ _k ∈ Finset.univ.erase k₀, ((q.natDegree + 1 : ℕ) : WithBot ℕ)) =
      (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k₀),
      Finset.card_univ, Fintype.card_fin]
    norm_cast
  calc ((P.updateRow j (Pi.single i 1)) (σ k₀) k₀).degree +
        ∑ k ∈ Finset.univ.erase k₀, ((P.updateRow j (Pi.single i 1)) (σ k) k).degree
      ≤ (0 : WithBot ℕ) + (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
        rw [← hsum_rest]
        exact add_le_add hk0 hrest
    _ = (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := zero_add _

private lemma goodPoly_step {d : ℕ} (hd : 1 ≤ d) (A B : Block d)
    {P : Matrix (Fin d) (Fin d) ℝ[X]} {q : ℝ[X]} (h : GoodPoly d P q) :
    GoodPoly d
      ((scalar (Fin d) Polynomial.X - A.map Polynomial.C) * (scalar (Fin d) P.det) -
        q • (Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C))
      P.det := by
  classical
  obtain ⟨hdet_monic, hdet_deg⟩ := goodPoly_det_monic h
  set E : Matrix (Fin d) (Fin d) ℝ[X] :=
    q • (Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C)
  have hE_deg : ∀ i j : Fin d, (E i j).degree < (P.det.natDegree : WithBot ℕ) := by
    intro i j
    have hmul1 : ∀ u v : Fin d,
        ((Bᵀ.map Polynomial.C * P.adjugate) u v).degree ≤
          (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
      intro u v
      rw [Matrix.mul_apply]
      refine (Polynomial.degree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro k _
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hC : (Polynomial.C (Bᵀ u k)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      calc (Polynomial.C (Bᵀ u k)).degree + (P.adjugate k v).degree
          ≤ (0 : WithBot ℕ) + (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) :=
            add_le_add hC (goodPoly_adjugate_degree_le h k v)
        _ = (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := zero_add _
    have hmul2 : ((Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C) i j).degree ≤
        (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
      rw [Matrix.mul_apply]
      refine (Polynomial.degree_sum_le _ _).trans ?_
      rw [Finset.sup_le_iff]
      intro k _
      refine (Polynomial.degree_mul_le _ _).trans ?_
      have hC : (Polynomial.C (B k j)).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
      calc ((Bᵀ.map Polynomial.C * P.adjugate) i k).degree + (Polynomial.C (B k j)).degree
          ≤ (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) + (0 : WithBot ℕ) :=
            add_le_add (hmul1 i k) hC
        _ = (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := add_zero _
    have hq_deg : q.degree = (q.natDegree : WithBot ℕ) :=
      Polynomial.degree_eq_natDegree h.1.ne_zero
    have hEij : E i j = q * (Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C) i j := rfl
    rw [hEij, hdet_deg]
    refine (Polynomial.degree_mul_le _ _).trans_lt ?_
    calc q.degree + ((Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C) i j).degree
        ≤ (q.natDegree : WithBot ℕ) + (((d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
          rw [hq_deg]; exact add_le_add le_rfl hmul2
      _ = ((q.natDegree + (d - 1) * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by norm_cast
      _ < ((d * (q.natDegree + 1) : ℕ) : WithBot ℕ) := by
          exact WithBot.coe_lt_coe.mpr (by
            have hmul : (d - 1) * (q.natDegree + 1) + (q.natDegree + 1) = d * (q.natDegree + 1) := by
              conv_rhs => rw [show d = (d - 1) + 1 by omega]
              rw [Nat.add_mul, one_mul]
            calc q.natDegree + (d - 1) * (q.natDegree + 1)
                < (d - 1) * (q.natDegree + 1) + (q.natDegree + 1) := by omega
              _ = d * (q.natDegree + 1) := hmul)
  let M₀ : Matrix (Fin d) (Fin d) ℝ[X] :=
    (scalar (Fin d) (Polynomial.X : ℝ[X]) - A.map Polynomial.C) * (scalar (Fin d) P.det)
  have hmain_entry : ∀ i j : Fin d,
      M₀ i j =
        (if i = j then Polynomial.X - Polynomial.C (A i i) else -Polynomial.C (A i j)) * P.det := by
    intro i j
    dsimp only [M₀]
    rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · by_cases hij : i = j <;> simp [Matrix.scalar_apply, hij]
    · intro k _ hkj; simp [Matrix.scalar_apply, hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  refine ⟨hdet_monic, ?_, ?_⟩
  · intro i
    have h1 : (M₀ - E) i i =
        (Polynomial.X - Polynomial.C (A i i)) * P.det + (-E i i) := by
      simp [hmain_entry i i, sub_eq_add_neg]
    change ((M₀ - E) i i).Monic ∧ ((M₀ - E) i i).natDegree = P.det.natDegree + 1
    rw [h1]
    have hlin_monic : (Polynomial.X - Polynomial.C (A i i)).Monic :=
      Polynomial.monic_X_sub_C (A i i)
    have hprod_monic : ((Polynomial.X - Polynomial.C (A i i)) * P.det).Monic :=
      hlin_monic.mul hdet_monic
    have hprod_deg : ((Polynomial.X - Polynomial.C (A i i)) * P.det).natDegree =
        P.det.natDegree + 1 := by
      rw [hlin_monic.natDegree_mul hdet_monic, Polynomial.natDegree_X_sub_C, add_comm]
    have hlt : (-E i i).degree < ((Polynomial.X - Polynomial.C (A i i)) * P.det).degree := by
      rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hprod_monic.ne_zero, hprod_deg]
      exact (hE_deg i i).trans (WithBot.coe_lt_coe.mpr (Nat.lt_succ_self _))
    refine ⟨hprod_monic.add_of_left hlt, ?_⟩
    rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, hprod_deg]
  · intro i j hij
    have h1 : (M₀ - E) i j = (-Polynomial.C (A i j)) * P.det - E i j := by
      simp [hmain_entry i j, hij]
    change ((M₀ - E) i j).degree ≤ (P.det.natDegree : WithBot ℕ)
    rw [h1]
    refine (Polynomial.degree_sub_le _ _).trans (max_le ?_ (le_of_lt (hE_deg i j)))
    refine (Polynomial.degree_mul_le _ _).trans ?_
    rw [Polynomial.degree_neg, Polynomial.degree_eq_natDegree hdet_monic.ne_zero]
    calc (Polynomial.C (A i j)).degree + (P.det.natDegree : WithBot ℕ)
        ≤ (0 : WithBot ℕ) + (P.det.natDegree : WithBot ℕ) :=
          add_le_add Polynomial.degree_C_le le_rfl
      _ = (P.det.natDegree : WithBot ℕ) := zero_add _

private lemma eval_step_eq {d : ℕ} (A B : Block d)
    (P : Matrix (Fin d) (Fin d) ℝ[X]) (q : ℝ[X]) (t : ℝ)
    (hq : q.eval t ≠ 0) (hdet : P.det.eval t ≠ 0) :
    let D : Block d := (q.eval t)⁻¹ • P.map (Polynomial.eval t)
    (scalar (Fin d) t - A) - (-B)ᵀ * D⁻¹ * (-B) =
      (P.det.eval t)⁻¹ •
        ((scalar (Fin d) Polynomial.X - A.map Polynomial.C) * (scalar (Fin d) P.det) -
          q • (Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C)).map (Polynomial.eval t) := by
  intro D
  have hP_det : (P.map (Polynomial.eval t)).det = P.det.eval t := by
    simpa using (RingHom.map_det (Polynomial.evalRingHom t) P).symm
  have hP_adj : (P.map (Polynomial.eval t)).adjugate = P.adjugate.map (Polynomial.eval t) := by
    simpa using (RingHom.map_adjugate (Polynomial.evalRingHom t) P).symm
  have hD_inv : D⁻¹ = (q.eval t) • ((P.det.eval t)⁻¹ • P.adjugate.map (Polynomial.eval t)) := by
    apply Matrix.inv_eq_right_inv
    dsimp only [D]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, ← hP_adj,
      Matrix.mul_adjugate, hP_det, smul_smul, smul_smul, smul_smul]
    have hscalar : (q.eval t)⁻¹ * q.eval t * (P.det.eval t)⁻¹ * P.det.eval t = 1 := by
      field_simp [hq, hdet]
    rw [hscalar, one_smul]
  rw [transpose_neg, Matrix.neg_mul, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hD_inv]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.mul_apply,
    Matrix.scalar_apply, Matrix.diagonal_apply, smul_eq_mul, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_finsetSum, Polynomial.eval_C,
    Matrix.transpose_apply]
  have hev_ite : ∀ x : Fin d,
      Polynomial.eval t (if i = x then (Polynomial.X : ℝ[X]) else 0) = if i = x then t else 0 := by
    intro x; split_ifs <;> simp
  have hev_det : ∀ x : Fin d,
      Polynomial.eval t (if x = j then P.det else 0) = if x = j then P.det.eval t else 0 := by
    intro x; split_ifs <;> simp
  simp_rw [hev_ite, hev_det]
  have hleft :
      (∑ x : Fin d, ((if i = x then t else 0) - A i x) * (if x = j then P.det.eval t else 0)) =
      ((if i = j then t else 0) - A i j) * P.det.eval t := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [hkj]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hleft]
  have hright :
      (∑ x : Fin d, (∑ k : Fin d, B k i * (q.eval t * ((P.det.eval t)⁻¹ * (P.adjugate k x).eval t))) * B x j) =
      (P.det.eval t)⁻¹ * (q.eval t *
        ∑ x : Fin d, (∑ k : Fin d, B k i * (P.adjugate k x).eval t) * B x j) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hright]
  field_simp [hdet]

private lemma sweep_ind {d : ℕ} (hd : 1 ≤ d) (A B : Block d) :
    ∀ (n : ℕ) (P : Matrix (Fin d) (Fin d) ℝ[X]) (q : ℝ[X]),
      GoodPoly d P q →
      ∃ S : Finset ℝ, ∀ t ∉ S,
        (tridiag (scalar (Fin d) t - A) (-B) n ((q.eval t)⁻¹ • P.map (Polynomial.eval t))).det =
          sweep (scalar (Fin d) t - A) (-B) n ((q.eval t)⁻¹ • P.map (Polynomial.eval t))
  | 0, _, _, _ => ⟨∅, fun _ _ => by simp [sweep]⟩
  | n + 1, P, q, hgood => by
    classical
    obtain ⟨hdet_monic, _⟩ := goodPoly_det_monic hgood
    let P' : Matrix (Fin d) (Fin d) ℝ[X] :=
      (scalar (Fin d) Polynomial.X - A.map Polynomial.C) * (scalar (Fin d) P.det) -
        q • (Bᵀ.map Polynomial.C * P.adjugate * B.map Polynomial.C)
    have hgood' : GoodPoly d P' P.det := goodPoly_step hd A B hgood
    obtain ⟨S', hS'⟩ := sweep_ind hd A B n P' P.det hgood'
    let S : Finset ℝ := S' ∪ q.roots.toFinset ∪ P.det.roots.toFinset
    refine ⟨S, fun t ht => ?_⟩
    have htS' : t ∉ S' := fun h => ht (Finset.mem_union_left _ (Finset.mem_union_left _ h))
    have htq : t ∉ q.roots.toFinset := fun h => ht (Finset.mem_union_left _ (Finset.mem_union_right _ h))
    have htdet : t ∉ P.det.roots.toFinset := fun h => ht (Finset.mem_union_right _ h)
    have hq_ne : q.eval t ≠ 0 := by
      intro h0
      exact htq (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hgood.1.ne_zero).mpr h0))
    have hdet_ne : P.det.eval t ≠ 0 := by
      intro h0
      exact htdet (Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hdet_monic.ne_zero).mpr h0))
    let D : Block d := (q.eval t)⁻¹ • P.map (Polynomial.eval t)
    have hD_det_ne : D.det ≠ 0 := by
      dsimp only [D]
      rw [Matrix.det_smul, Fintype.card_fin]
      have hP_det : (P.map (Polynomial.eval t)).det = P.det.eval t := by
        simpa using (RingHom.map_det (Polynomial.evalRingHom t) P).symm
      rw [hP_det]
      exact mul_ne_zero (pow_ne_zero d (inv_ne_zero hq_ne)) hdet_ne
    rw [det_tridiag_succ _ _ D hD_det_ne, sweep]
    congr 1
    have hstep := eval_step_eq A B P q t hq_ne hdet_ne
    dsimp only at hstep
    rw [hstep]
    exact hS' t htS'

end OMA.S_mo_109175.Proof

theorem OMA.solution : type_of% @OMA.S_mo_109175.main := by
  intro d n A B
  by_cases hd0 : d = 0
  · subst hd0
    refine ⟨∅, fun t _ => ?_⟩
    rw [OMA.S_mo_109175.Proof.charpoly_eval_eq_det]
    have hdet1 : ∀ m : ℕ, ∀ M : Matrix (OMA.S_mo_109175.Blocks 0 m) (OMA.S_mo_109175.Blocks 0 m) ℝ,
        M.det = 1 := by
      intro m
      induction m with
      | zero => intro M; simp
      | succ m ih =>
        intro M
        haveI : IsEmpty (OMA.S_mo_109175.Blocks 0 (m + 1)) := by
          have hcard : Fintype.card (OMA.S_mo_109175.Blocks 0 m) = 0 := by
            clear ih M
            induction m with
            | zero => simp
            | succ k ihk => simp [OMA.S_mo_109175.Blocks, ihk]
          haveI : IsEmpty (OMA.S_mo_109175.Blocks 0 m) := Fintype.card_eq_zero_iff.mp hcard
          exact instIsEmptySum
        exact Matrix.det_isEmpty
    have hsweep1 : ∀ m : ℕ, ∀ A' B' D' : OMA.S_mo_109175.Block 0,
        OMA.S_mo_109175.sweep A' B' m D' = 1 := by
      intro m
      induction m with
      | zero => intros; rfl
      | succ m ih =>
        intro A' B' D'
        simp [OMA.S_mo_109175.sweep, ih]
    rw [hdet1 n, hsweep1 n]
  · have hd : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
    let P₀ : Matrix (Fin d) (Fin d) (Polynomial ℝ) :=
      Matrix.scalar (Fin d) Polynomial.X - A.map Polynomial.C
    have hgood0 : OMA.S_mo_109175.Proof.GoodPoly d P₀ 1 := by
      refine ⟨Polynomial.monic_one, ?_, ?_⟩
      · intro i
        have hEq : P₀ i i = Polynomial.X - Polynomial.C (A i i) := by
          simp [P₀, Matrix.scalar_apply]
        rw [hEq, Polynomial.natDegree_one]
        exact ⟨Polynomial.monic_X_sub_C _, Polynomial.natDegree_X_sub_C _⟩
      · intro i j hij
        have hEq : P₀ i j = -Polynomial.C (A i j) := by
          simp [P₀, Matrix.scalar_apply, hij]
        rw [hEq, Polynomial.degree_neg, Polynomial.natDegree_one]
        exact Polynomial.degree_C_le
    obtain ⟨S, hS⟩ := OMA.S_mo_109175.Proof.sweep_ind hd A B n P₀ 1 hgood0
    refine ⟨S, fun t ht => ?_⟩
    rw [OMA.S_mo_109175.Proof.charpoly_eval_eq_det,
      OMA.S_mo_109175.Proof.scalar_sub_tridiag]
    have hP0_eval : ((1 : Polynomial ℝ).eval t)⁻¹ • P₀.map (Polynomial.eval t) =
        Matrix.scalar (Fin d) t - A := by
      ext i j
      by_cases hij : i = j <;> simp [P₀, Matrix.scalar_apply, hij]
    have h := hS t ht
    rw [hP0_eval] at h
    exact h
