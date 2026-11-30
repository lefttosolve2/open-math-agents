import OMAStatements.S_mo_269891

open Polynomial OMA.S_mo_269891

theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj
  let f : ℂ[X] := X ^ n - X ^ s - 1
  let g : ℂ[X] := X ^ i - X ^ j - 1
  change f.resultant g n i = _
  have hsmall (a b : ℕ) (h : b < a) : natDegree (X ^ b + 1 : ℂ[X]) < a := by
    calc
      _ ≤ max (natDegree (X ^ b : ℂ[X])) (natDegree (1 : ℂ[X])) := natDegree_add_le ..
      _ < a := by simpa using h
  have hd (a b : ℕ) (h : b < a) : natDegree (X ^ a - X ^ b - 1 : ℂ[X]) = a := by
    rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
    simpa using hsmall a b h
  have hm : f.leadingCoeff = 1 := by
    have hdeg : degree (X ^ s + 1 : ℂ[X]) < degree (X ^ n : ℂ[X]) := by
      rw [degree_X_pow]
      exact lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr (hsmall n s hs))
    change leadingCoeff (X ^ n - X ^ s - 1 : ℂ[X]) = 1
    rw [sub_sub, leadingCoeff_sub_of_degree_lt hdeg]
    simp
  have hex := resultant_eq_prod_eval f g i (le_of_eq (hd i j hj)) (IsAlgClosed.splits f)
  have hdn : f.natDegree = n := hd n s hs
  rw [hdn] at hex
  rw [hex]
  simp only [hm, one_pow, one_mul]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have hr : eval a f = 0 := isRoot_of_mem_roots ha
  have hrel : a ^ n = a ^ s + 1 := by
    change eval a (X ^ n - X ^ s - 1 : ℂ[X]) = 0 at hr
    simpa only [sub_sub, eval_sub, eval_pow, eval_X, eval_one, eval_add, sub_eq_zero] using hr
  have hp (k : ℕ) : trinomialPower n s hs a k = a ^ k := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [trinomialPower]
      split_ifs with hk
      · rw [ih _ (by omega), ih _ (by omega), pow_add]
        calc
          _ = a ^ (k - n) * (a ^ s + 1) := by ring
          _ = a ^ k := by rw [← hrel, ← pow_add, Nat.sub_add_cancel hk]
      · rfl
  simp [g, hp]
