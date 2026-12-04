import OMAStatements.S_mo_269891

namespace OMA.P_mo_269891

open OMA.S_mo_269891 Polynomial

theorem solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj
  dsimp only
  set f : ℂ[X] := X ^ n - X ^ s - 1
  set g : ℂ[X] := X ^ i - X ^ j - 1
  have hdeg_f : f.natDegree = n := by
    have h1 : (X ^ n - X ^ s : ℂ[X]).natDegree = n := by
      rw [natDegree_sub_eq_left_of_natDegree_lt]
      · exact natDegree_X_pow n
      · rw [natDegree_X_pow, natDegree_X_pow]; exact hs
    rw [natDegree_sub_eq_left_of_natDegree_lt]
    · exact h1
    · rw [natDegree_one, h1]; omega
  have hlc_f : f.leadingCoeff = 1 := by
    have h1 : (X ^ n - X ^ s : ℂ[X]).Monic :=
      (monic_X_pow n).sub_of_left (by
        rw [degree_X_pow, degree_X_pow]
        exact_mod_cast hs)
    have h2 : f.Monic := h1.sub_of_left (by
      have hd1 : (X ^ n - X ^ s : ℂ[X]).natDegree = n := by
        rw [natDegree_sub_eq_left_of_natDegree_lt]
        · exact natDegree_X_pow n
        · rw [natDegree_X_pow, natDegree_X_pow]; exact hs
      rw [degree_one, degree_eq_natDegree h1.ne_zero, hd1]
      exact_mod_cast (show 0 < n by omega))
    exact h2.leadingCoeff
  have hdeg_g : g.natDegree ≤ i := by
    have h1 : (X ^ i - X ^ j : ℂ[X]).natDegree ≤ i := by
      refine le_trans (natDegree_sub_le _ _) ?_
      rw [natDegree_X_pow, natDegree_X_pow]
      exact max_le le_rfl hj.le
    refine le_trans (natDegree_sub_le _ _) ?_
    rw [natDegree_one]
    exact max_le h1 (Nat.zero_le i)
  have hsplits : f.Splits := IsAlgClosed.splits f
  have hres : f.resultant g n i = (f.roots.map g.eval).prod := by
    rw [← hdeg_f, Polynomial.resultant_eq_prod_eval f g i hdeg_g hsplits, hlc_f, one_pow, one_mul]
  rw [hres]
  -- For any root a of f, a^n = a^s + 1, so trinomialPower n s hs a k = a^k for all k!
  have hpow : ∀ a : ℂ, a ∈ f.roots → ∀ k : ℕ, trinomialPower n s hs a k = a ^ k := by
    intro a ha
    have hf_ne : f ≠ 0 := fun h => by
      rw [h, leadingCoeff_zero] at hlc_f
      exact zero_ne_one hlc_f
    have hroot : a ^ n = a ^ s + 1 := by
      have h0 : f.eval a = 0 := (mem_roots hf_ne).mp ha
      simp only [f, eval_sub, eval_pow, eval_X, eval_one] at h0
      linear_combination h0
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      unfold trinomialPower
      split_ifs with hk
      · rw [ih (k - n + s) (by omega), ih (k - n) (by omega)]
        calc a ^ (k - n + s) + a ^ (k - n)
            = a ^ (k - n) * (a ^ s + 1) := by rw [pow_add]; ring
          _ = a ^ (k - n) * a ^ n := by rw [hroot]
          _ = a ^ ((k - n) + n) := (pow_add a (k - n) n).symm
          _ = a ^ k := by congr 1; omega
      · rfl
  congr 1
  refine Multiset.map_congr rfl fun a ha => ?_
  rw [hpow a ha i, hpow a ha j]
  simp [g]

end OMA.P_mo_269891

theorem OMA.solution : type_of% @OMA.S_mo_269891.main :=
  OMA.P_mo_269891.solution
