import OMAStatements.S_mo_86224
import Mathlib

namespace OMA.P86224

open OMA.S_mo_86224

def M (n : ℕ) : ℕ := n ^ 2 * 1000000 / 3141592

def cnt (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
    (fun p : ℕ × ℕ => ((p.1 : ℤ) - n) * ((p.1 : ℤ) - n) + ((p.2 : ℤ) - n) * ((p.2 : ℤ) - n) ≤ (M n : ℤ))).card

lemma Mpin : (List.range 41).all (fun n => n ^ 2 * 1000000 / 3141592 == n ^ 2 * 1000000 / 3141593) = true := by
  decide +kernel

lemma key (n : ℕ) (hn : n ≤ 40) (z : ℤ) :
    Real.pi * (z : ℝ) ≤ (n : ℝ) ^ 2 ↔ z ≤ (M n : ℤ) := by
  have hpin := List.all_eq_true.mp Mpin n (List.mem_range.mpr (by omega))
  have heq : n ^ 2 * 1000000 / 3141592 = n ^ 2 * 1000000 / 3141593 := by
    simpa using hpin
  have h1 : (3.141592 : ℝ) < Real.pi := Real.pi_gt_d6
  have h2 : Real.pi < (3.141593 : ℝ) := Real.pi_lt_d6
  have hM : M n = n ^ 2 * 1000000 / 3141592 := rfl
  generalize hN : n ^ 2 * 1000000 = N at heq hM
  have hN' : ((n : ℝ) ^ 2) * 1000000 = (N : ℝ) := by
    rw [← hN]; push_cast; ring
  have d1 := Nat.div_add_mod N 3141592
  have d2 := Nat.div_add_mod N 3141593
  have m1 := Nat.mod_lt N (show 3141592 > 0 by norm_num)
  have m2 := Nat.mod_lt N (show 3141593 > 0 by norm_num)
  rw [← hM] at d1
  rw [← hM] at heq
  have a1 : M n * 3141593 ≤ N := by
    have : N / 3141593 = M n := heq.symm
    rw [this] at d2; omega
  have a2 : N < (M n + 1) * 3141592 := by omega
  have r1 : ((M n : ℝ)) * 3141593 ≤ (N : ℝ) := by exact_mod_cast a1
  have r2 : (N : ℝ) < ((M n : ℝ) + 1) * 3141592 := by exact_mod_cast a2
  constructor
  · intro h
    by_contra hz
    push_neg at hz
    have hz' : (M n : ℤ) + 1 ≤ z := hz
    have hz'' : (M n : ℝ) + 1 ≤ (z : ℝ) := by exact_mod_cast hz'
    have hpos : (0 : ℝ) < (M n : ℝ) + 1 := by positivity
    nlinarith
  · intro h
    have hz : (z : ℝ) ≤ (M n : ℝ) := by exact_mod_cast h
    rcases le_or_gt z 0 with h0 | h0
    · have : (z : ℝ) ≤ 0 := by exact_mod_cast h0
      nlinarith [Real.pi_pos, sq_nonneg (n : ℝ)]
    · nlinarith

lemma pts_eq (n : ℕ) (hn : n ≤ 40) : pts n = cnt n := by
  unfold pts cnt
  congr 1
  apply Finset.filter_congr
  intro p _
  have := key n hn ((((p.1 : ℤ) - n) ^ 2 + ((p.2 : ℤ) - n) ^ 2 : ℤ))
  simp only [sq] at this ⊢
  exact this

set_option maxHeartbeats 0 in
lemma fin0 : (List.range' 0 11).all (fun n => n < 1 || (decide (cnt n = n ^ 2) == decide (n ∈ [1, 3, 9, 11, 35]))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma fin1 : (List.range' 11 10).all (fun n => n < 1 || (decide (cnt n = n ^ 2) == decide (n ∈ [1, 3, 9, 11, 35]))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma fin2 : (List.range' 21 10).all (fun n => n < 1 || (decide (cnt n = n ^ 2) == decide (n ∈ [1, 3, 9, 11, 35]))) = true := by
  decide +kernel

set_option maxHeartbeats 0 in
lemma fin3 : (List.range' 31 10).all (fun n => n < 1 || (decide (cnt n = n ^ 2) == decide (n ∈ [1, 3, 9, 11, 35]))) = true := by
  decide +kernel

end OMA.P86224

open OMA.P86224 in
theorem OMA.solution : type_of% @OMA.S_mo_86224.main := by
  intro n h1 h2
  rw [pts_eq n h2]
  have t : (n < 1 || (decide (cnt n = n ^ 2) == decide (n ∈ [1, 3, 9, 11, 35]))) = true := by
    by_cases a : n < 11
    · exact List.all_eq_true.mp fin0 n (List.mem_range'_1.mpr (by omega))
    by_cases b : n < 21
    · exact List.all_eq_true.mp fin1 n (List.mem_range'_1.mpr (by omega))
    by_cases c : n < 31
    · exact List.all_eq_true.mp fin2 n (List.mem_range'_1.mpr (by omega))
    · exact List.all_eq_true.mp fin3 n (List.mem_range'_1.mpr (by omega))
  simp only [Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at t
  rcases t with t | t
  · omega
  · exact decide_eq_decide.mp t
