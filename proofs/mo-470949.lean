import OMAStatements.S_mo_470949
import Mathlib.Tactic.NormNum

open OMA.S_mo_470949 Matrix
namespace RandomClock
variable {n : ℕ} {α : ℝ} {b c : Fin n → Bool}

lemma bounds (b : Fin n → Bool) (k : ℕ) : k ≤ arrival b k ∧ arrival b k ≤ 2*k := by
  induction k with
  | zero => simp [arrival]
  | succ k ih => rw [arrival]; split_ifs <;> omega

lemma increasing (b : Fin n → Bool) : StrictMono (arrival b) := by
  apply strictMono_nat_of_lt_succ
  intro k
  conv_rhs => rw [arrival]
  split_ifs <;> omega

lemma positive_time (b : Fin n → Bool) (k : ℕ) : 0 < (arrival b (k+1) : ℝ) := by
  exact_mod_cast Nat.lt_of_lt_of_le (Nat.succ_pos k) (bounds b (k+1)).1

lemma ordered (ha : 0 < α) (b : Fin n → Bool) : StrictAnti (variance α b) := by
  intro i j hij
  apply Real.rpow_lt_rpow_of_neg (positive_time b i.val) _ (neg_lt_zero.mpr ha)
  exact_mod_cast increasing b (Nat.succ_lt_succ hij)

lemma recover (ha : 0 < α) (h : variance α b = variance α c) : b = c := by
  have eq (i : Fin n) : arrival b (i.val + 1) = arrival c (i.val + 1) := by
    have he := congrFun h i
    rcases lt_trichotomy (arrival b (i.val+1)) (arrival c (i.val+1)) with hlt | hh | hgt
    · exact False.elim ((Real.rpow_lt_rpow_of_neg (positive_time b i.val)
        (Nat.cast_lt.mpr hlt) (neg_lt_zero.mpr ha)).ne he.symm)
    · exact hh
    · exact False.elim ((Real.rpow_lt_rpow_of_neg (positive_time c i.val)
        (Nat.cast_lt.mpr hgt) (neg_lt_zero.mpr ha)).ne he)
  funext i
  have prev : arrival b i.val = arrival c i.val := by
    rcases i with ⟨_|j,hj⟩
    · rfl
    · exact eq ⟨j,by omega⟩
  have hi := eq i
  rw [arrival, arrival, prev, dif_pos i.isLt, dif_pos i.isLt] at hi
  cases hb : b i <;> cases hc : c i <;> simp_all


lemma power_bounds (ha : 0 < α) (b : Fin n → Bool) (i : Fin n) :
    (2 : ℝ)^(-α) * ((i.val : ℝ) + 1)^(-α) ≤ variance α b i ∧
    variance α b i ≤ ((i.val : ℝ) + 1)^(-α) := by
  have hpos : 0 < (i.val : ℝ) + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) one_pos
  rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hpos.le]
  obtain ⟨hl,hu⟩ := bounds b (i.val+1)
  constructor
  · apply Real.rpow_le_rpow_of_nonpos (positive_time b _) _ (neg_nonpos.mpr ha.le)
    exact_mod_cast hu
  · apply Real.rpow_le_rpow_of_nonpos hpos _ (neg_nonpos.mpr ha.le)
    exact_mod_cast hl

end RandomClock
open RandomClock

theorem OMA.solution : type_of% @OMA.S_mo_470949.main := by
  intro α ha n Q hQ
  constructor
  · intro b c he
    apply recover ha
    have h := congrArg (fun A => Q.transpose * A * Q) he
    simp only [sample, ← Matrix.mul_assoc, hQ, Matrix.one_mul] at h
    rw [Matrix.mul_assoc, Matrix.mul_assoc (diagonal (variance α c)), hQ, Matrix.mul_one,
      Matrix.mul_one] at h
    funext i
    simpa using congrArg (fun A => A i i) h
  · intro b
    refine ⟨?_, ordered ha b, ?_, power_bounds ha b⟩
    · have hd : (diagonal (variance α b)).PosSemidef :=
        posSemidef_diagonal_iff.mpr fun i => (Real.rpow_pos_of_pos (positive_time b _) _).le
      simpa [sample, Matrix.conjTranspose_eq_transpose_of_trivial] using
        hd.mul_mul_conjTranspose_same Q
    · rw [sample, charpoly_mul_comm, ← Matrix.mul_assoc, hQ, Matrix.one_mul, charpoly_diagonal]

