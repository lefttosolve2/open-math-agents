import OMAStatements.S_mo_269891

namespace OMA.X_mo_269891

open Polynomial OMA.S_mo_269891

theorem tp_eq (n s : ℕ) (hs : s < n) (a : ℂ) (ha : a ^ n = a ^ s + 1) :
    ∀ k, trinomialPower n s hs a k = a ^ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [trinomialPower]
    split_ifs with hk
    · rw [ih _ (by omega), ih _ (by omega)]
      have h1 : a ^ k = a ^ (k - n) * a ^ n := by rw [← pow_add]; congr 1; omega
      rw [h1, ha, mul_add, mul_one, ← pow_add, add_comm (k - n) s]
    · rfl

theorem fdeg (n s : ℕ) (hs : s < n) : ((X : ℂ[X]) ^ n - X ^ s - 1).natDegree = n := by
  rw [sub_sub, natDegree_sub_eq_left_of_natDegree_lt, natDegree_X_pow]
  rw [natDegree_X_pow]
  calc ((X : ℂ[X]) ^ s + 1).natDegree ≤ max (X ^ s : ℂ[X]).natDegree (1 : ℂ[X]).natDegree :=
        natDegree_add_le _ _
    _ < n := by rw [natDegree_X_pow, natDegree_one]; omega

theorem fmonic (n s : ℕ) (hs : s < n) : ((X : ℂ[X]) ^ n - X ^ s - 1).Monic := by
  rw [sub_sub]
  apply monic_X_pow_sub
  calc ((X : ℂ[X]) ^ s + 1).degree ≤ max (X ^ s : ℂ[X]).degree (1 : ℂ[X]).degree :=
        degree_add_le _ _
    _ < n := by
      rw [degree_X_pow, degree_one]
      exact max_lt (by exact_mod_cast hs) (by exact_mod_cast (show 0 < n by omega))

theorem gdeg (i j : ℕ) (hj : j < i) : ((X : ℂ[X]) ^ i - X ^ j - 1).natDegree ≤ i := by
  refine (natDegree_sub_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · rw [natDegree_X_pow]
  · rw [natDegree_X_pow]; omega
  · rw [natDegree_one]; omega

end OMA.X_mo_269891

open OMA.X_mo_269891 in
theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj f g
  have hfm : f.Monic := fmonic n s hs
  have key := Polynomial.resultant_eq_prod_eval f g i (gdeg i j hj) (IsAlgClosed.splits f)
  rw [fdeg n s hs, hfm.leadingCoeff, one_pow, one_mul] at key
  rw [key]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  rw [Polynomial.mem_roots hfm.ne_zero, Polynomial.IsRoot.def] at ha
  have ha' : a ^ n = a ^ s + 1 := by
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one] at ha
    linear_combination ha
  rw [tp_eq n s hs a ha', tp_eq n s hs a ha']
  simp [g]
