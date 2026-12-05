import OMAStatements.S_mo_269891
import Mathlib

open Polynomial OMA.S_mo_269891 in
theorem OMA.tp_eq (n s : ℕ) (hs : s < n) (a : ℂ) (ha : a ^ n = a ^ s + 1) (k : ℕ) :
    trinomialPower n s hs a k = a ^ k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rw [trinomialPower]
    split_ifs with hk
    · rw [ih (k - n + s) (by omega), ih (k - n) (by omega), pow_add]
      have h1 : a ^ k = a ^ (k - n) * a ^ n := by
        rw [← pow_add]
        congr 1
        omega
      rw [h1, ha]
      ring
    · rfl

open Polynomial OMA.S_mo_269891 in
theorem OMA.solution : type_of% @OMA.S_mo_269891.main := by
  intro n s i j hs hj f g
  have hq : (X ^ s + 1 : ℂ[X]).natDegree < (X ^ n : ℂ[X]).natDegree := by
    rw [natDegree_X_pow]
    have h0 : (X ^ s + 1 : ℂ[X]).natDegree ≤ s := by compute_degree
    omega
  have hfe : f = X ^ n - (X ^ s + 1) := by simp only [f]; ring
  have hfm : f.Monic := by
    rw [hfe]
    exact (monic_X_pow n).sub_of_left (degree_lt_degree hq)
  have hfdeg : f.natDegree = n := by
    rw [hfe, natDegree_sub_eq_left_of_natDegree_lt hq, natDegree_X_pow]
  have hgdeg : g.natDegree ≤ i := by
    simp only [g]
    compute_degree
    all_goals omega
  have hsplit : f.Splits := IsAlgClosed.splits f
  have key := resultant_eq_prod_eval f g i hgdeg hsplit
  rw [hfdeg, hfm.leadingCoeff, one_pow, one_mul] at key
  rw [key]
  congr 1
  apply Multiset.map_congr rfl
  intro a ha
  have hroot : f.IsRoot a := (mem_roots hfm.ne_zero).1 ha
  have ha' : a ^ n = a ^ s + 1 := by
    have h2 : eval a f = 0 := hroot
    simp only [f, eval_sub, eval_pow, eval_X, eval_one] at h2
    linear_combination h2
  rw [OMA.tp_eq n s hs a ha' i, OMA.tp_eq n s hs a ha' j]
  simp [g]
