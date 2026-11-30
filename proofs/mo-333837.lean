import OMAStatements.S_mo_333837

-- Problem: The number of non-singular $n\times n$ matrices over $\mathbb{F}_2$ with exactly $k$ non-zero entries
-- Upstream: formal-conjectures statements/mo-333837.lean:0 (declaration OMA.S_mo_333837.main)
-- Credit: @thijsmissiaen (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA

open Matrix Polynomial OMA.S_mo_333837

private lemma rowPoly_pow_eq {n : ℕ} (S : Finset (Row n)) :
    (rowPoly S) ^ n =
      ∑ A : Mat n, if ∀ v ∈ S, A.mulVec v = 0 then (X : Polynomial ℤ) ^ ones A else 0 := by
  have hpow : (rowPoly S) ^ n = ∏ _i : Fin n, rowPoly S := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hpow]
  unfold rowPoly
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun (A : Mat n) _ ↦ ?_
  by_cases hA : ∀ v ∈ S, A.mulVec v = 0
  · rw [if_pos hA]
    have hrow : ∀ i : Fin n, ∀ v ∈ S, A i ⬝ᵥ v = 0 := fun i v hv ↦ by
      have := congrFun (hA v hv) i
      simpa [Matrix.mulVec] using this
    calc
      (∏ i : Fin n, if ∀ v ∈ S, A i ⬝ᵥ v = 0 then (X : Polynomial ℤ) ^ weight (A i) else 0)
          = ∏ i : Fin n, (X : Polynomial ℤ) ^ weight (A i) :=
        Finset.prod_congr rfl fun i _ ↦ if_pos (hrow i)
      _ = (X : Polynomial ℤ) ^ (∑ i : Fin n, weight (A i)) :=
        Finset.prod_pow_eq_pow_sum Finset.univ (fun i ↦ weight (A i)) (X : Polynomial ℤ)
      _ = (X : Polynomial ℤ) ^ ones A := rfl
  · rw [if_neg hA]
    push_neg at hA
    rcases hA with ⟨v, hv, hne⟩
    have hex : ∃ i : Fin n, A i ⬝ᵥ v ≠ 0 := by
      by_contra hall
      push_neg at hall
      apply hne
      ext i
      simpa [Matrix.mulVec] using hall i
    rcases hex with ⟨i, hi⟩
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    rw [if_neg]
    intro h
    exact hi (h v hv)

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] (K : Finset α) :
    (∑ S ∈ K.powerset, (-1 : Polynomial ℤ) ^ S.card) = if K = ∅ then 1 else 0 := by
  have hprod : ∏ _x ∈ K, ((-1 : Polynomial ℤ) + 1) =
      ∑ S ∈ K.powerset, (∏ _x ∈ S, (-1 : Polynomial ℤ)) * (∏ _x ∈ K \ S, (1 : Polynomial ℤ)) :=
    Finset.prod_add (fun _ ↦ (-1 : Polynomial ℤ)) (fun _ ↦ (1 : Polynomial ℤ)) K
  have hlhs : (∏ _x ∈ K, ((-1 : Polynomial ℤ) + 1)) = if K = ∅ then 1 else 0 := by
    by_cases hK : K = ∅
    · subst hK
      simp
    · rw [if_neg hK]
      rcases Finset.nonempty_iff_ne_empty.mpr hK with ⟨x, hx⟩
      exact Finset.prod_eq_zero hx (by simp)
  rw [← hlhs, hprod]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp

private lemma filter_mulVec_eq_zero_empty_iff {n : ℕ} (A : Mat n) :
    (Finset.univ.erase (0 : Row n)).filter (fun v ↦ A.mulVec v = 0) = ∅ ↔ A.det ≠ 0 := by
  rw [Finset.filter_eq_empty_iff]
  have hiff : (∀ v ∈ Finset.univ.erase (0 : Row n), A.mulVec v ≠ 0) ↔
      ¬ (∃ v : Row n, v ≠ 0 ∧ A.mulVec v = 0) := by
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_exists, not_and]
  rw [hiff, Matrix.exists_mulVec_eq_zero_iff]

private lemma inclusion_exclusion_poly (n : ℕ) :
    (∑ S ∈ (Finset.univ.erase (0 : Row n)).powerset,
        (-1 : Polynomial ℤ) ^ S.card * (rowPoly S) ^ n) =
      ∑ A : Mat n, if A.det ≠ 0 then (X : Polynomial ℤ) ^ ones A else 0 := by
  let U : Finset (Row n) := Finset.univ.erase (0 : Row n)
  calc
    (∑ S ∈ U.powerset, (-1 : Polynomial ℤ) ^ S.card * (rowPoly S) ^ n)
        = ∑ S ∈ U.powerset, (-1 : Polynomial ℤ) ^ S.card *
            ∑ A : Mat n, if ∀ v ∈ S, A.mulVec v = 0 then (X : Polynomial ℤ) ^ ones A else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [rowPoly_pow_eq]
    _ = ∑ S ∈ U.powerset, ∑ A : Mat n,
          if ∀ v ∈ S, A.mulVec v = 0
          then (-1 : Polynomial ℤ) ^ S.card * (X : Polynomial ℤ) ^ ones A else 0 := by
          refine Finset.sum_congr rfl fun S _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          split_ifs <;> simp
    _ = ∑ A : Mat n, ∑ S ∈ U.powerset,
          if ∀ v ∈ S, A.mulVec v = 0
          then (-1 : Polynomial ℤ) ^ S.card * (X : Polynomial ℤ) ^ ones A else 0 :=
          Finset.sum_comm
    _ = ∑ A : Mat n, if A.det ≠ 0 then (X : Polynomial ℤ) ^ ones A else 0 := by
          refine Finset.sum_congr rfl fun A _ ↦ ?_
          let K : Finset (Row n) := U.filter (fun v ↦ A.mulVec v = 0)
          have hpow : U.powerset.filter (fun S ↦ ∀ v ∈ S, A.mulVec v = 0) = K.powerset := by
            ext S
            simp only [Finset.mem_filter, Finset.mem_powerset, K]
            constructor
            · rintro ⟨hSU, hA⟩ v hv
              exact Finset.mem_filter.mpr ⟨hSU hv, hA v hv⟩
            · intro hSK
              refine ⟨fun v hv ↦ (Finset.mem_filter.mp (hSK hv)).1,
                fun v hv ↦ (Finset.mem_filter.mp (hSK hv)).2⟩
          rw [← Finset.sum_filter, hpow, ← Finset.sum_mul, sum_powerset_neg_one_pow]
          have hK : K = ∅ ↔ A.det ≠ 0 := filter_mulVec_eq_zero_empty_iff A
          by_cases hdet : A.det ≠ 0
          · rw [if_pos (hK.mpr hdet), if_pos hdet, one_mul]
          · rw [if_neg (mt hK.mp hdet), if_neg hdet, zero_mul]

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_333837.main := by
  intro n k
  rw [OMA.inclusion_exclusion_poly n, Polynomial.finsetSum_coeff]
  have hterm : ∀ A : OMA.S_mo_333837.Mat n,
      (if A.det ≠ 0 then (Polynomial.X : Polynomial ℤ) ^ OMA.S_mo_333837.ones A else 0).coeff k =
        if A.det ≠ 0 ∧ OMA.S_mo_333837.ones A = k then (1 : ℤ) else 0 := by
    intro A
    by_cases hdet : A.det ≠ 0
    · rw [if_pos hdet, Polynomial.coeff_X_pow]
      by_cases hone : OMA.S_mo_333837.ones A = k
      · rw [if_pos hone.symm, if_pos ⟨hdet, hone⟩]
      · rw [if_neg (Ne.symm hone), if_neg (fun h ↦ hone h.2)]
    · rw [if_neg hdet, Polynomial.coeff_zero, if_neg (fun h ↦ hdet h.1)]
  simp_rw [hterm]
  rw [Finset.sum_boole]
