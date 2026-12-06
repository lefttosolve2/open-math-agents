import OMAReductions.R_oeis_a144247_R1_H2_R1_H2_R1
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.IntervalCases

private def check (k : ℕ) : Bool :=
  decide (k % 6 ≠ 0 ∧ k % 6 ≠ 2) ||
    decide ((Nat.digits 10 (11 ^ k + 10)).reverse ≠ Nat.digits 10 (11 ^ k + 10))

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block0 : (List.range' 41 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block1 : (List.range' 61 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block2 : (List.range' 81 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block3 : (List.range' 101 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block4 : (List.range' 121 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block5 : (List.range' 141 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block6 : (List.range' 161 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block7 : (List.range' 181 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block8 : (List.range' 201 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block9 : (List.range' 221 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block10 : (List.range' 241 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block11 : (List.range' 261 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block12 : (List.range' 281 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block13 : (List.range' 301 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block14 : (List.range' 321 20).all check = true := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
private theorem block15 : (List.range' 341 20).all check = true := by
  decide +kernel

private theorem checked (i : ℕ) (hi : i < 16) :
    (List.range' (41 + 20 * i) 20).all check = true := by
  interval_cases i
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15

theorem OMA.solution : OMA.R_oeis_a144247_R1_H2_R1_H2_R1.H1 := by
  intro k hk hb ho
  have h := checked ((k - 41) / 20) (by omega)
  have hm : k ∈ List.range' (41 + 20 * ((k - 41) / 20)) 20 :=
    List.mem_range'_1.mpr (by omega)
  have hc := List.all_eq_true.mp h k hm
  rcases Bool.or_eq_true_iff.mp hc with he | hp
  · have hn := of_decide_eq_true he
    exact (ho.elim hn.1 hn.2).elim
  · exact of_decide_eq_true hp
