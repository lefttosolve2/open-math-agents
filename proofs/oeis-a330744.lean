import OMAStatements.S_oeis_a330744

open OMA.S_oeis_a330744

private theorem tau_pos (es : List Nat) : 0 < tau es := by
  induction es with
  | nil => decide
  | cons a as ih => exact Nat.mul_pos (Nat.succ_pos _) ih

private theorem double_increases (es : List Nat) : tau es < tau (doubleShape es) := by
  cases es with
  | nil => decide
  | cons a as => exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (tau_pos as)

private theorem next_rank (x : Entry) : tau (next x).2 = tau (doubleShape x.2) := by
  let seed : Entry := (2*x.1, doubleShape x.2)
  let f := fun (best v : Entry) =>
    if v.1 < best.1 && tau v.2 == tau seed.2 then v else best
  suffices ∀ (l : List Entry) (b : Entry), tau b.2 = tau seed.2 →
      tau (l.foldl f b).2 = tau seed.2 from this _ seed rfl
  intro l
  induction l with
  | nil => simp
  | cons v l ih =>
    intro b hb
    apply ih
    dsimp [f]
    split
    next h => exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2
    next => exact hb

private theorem increasing : StrictMono (fun i => tau (right i).2) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [right, next_rank]
  exact double_increases _

private def witness : List Nat := [7,4,2,1,1,1,1,1,1]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem in_left : witness ∈ leftPrefix 1927522396800 := by decide +kernel
private theorem step0 : right 0 = (1, []) := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step1 : right 1 = (2, [1]) := by
  change next (right 0) = _
  rw [step0]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step2 : right 2 = (4, [2]) := by
  change next (right 1) = _
  rw [step1]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step3 : right 3 = (6, [1, 1]) := by
  change next (right 2) = _
  rw [step2]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step4 : right 4 = (12, [2, 1]) := by
  change next (right 3) = _
  rw [step3]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step5 : right 5 = (24, [3, 1]) := by
  change next (right 4) = _
  rw [step4]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step6 : right 6 = (48, [4, 1]) := by
  change next (right 5) = _
  rw [step5]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step7 : right 7 = (60, [2, 1, 1]) := by
  change next (right 6) = _
  rw [step6]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step8 : right 8 = (120, [3, 1, 1]) := by
  change next (right 7) = _
  rw [step7]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step9 : right 9 = (240, [4, 1, 1]) := by
  change next (right 8) = _
  rw [step8]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step10 : right 10 = (360, [3, 2, 1]) := by
  change next (right 9) = _
  rw [step9]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step11 : right 11 = (720, [4, 2, 1]) := by
  change next (right 10) = _
  rw [step10]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step12 : right 12 = (1260, [2, 2, 1, 1]) := by
  change next (right 11) = _
  rw [step11]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step13 : right 13 = (2520, [3, 2, 1, 1]) := by
  change next (right 12) = _
  rw [step12]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step14 : right 14 = (5040, [4, 2, 1, 1]) := by
  change next (right 13) = _
  rw [step13]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step15 : right 15 = (10080, [5, 2, 1, 1]) := by
  change next (right 14) = _
  rw [step14]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step16 : right 16 = (20160, [6, 2, 1, 1]) := by
  change next (right 15) = _
  rw [step15]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step17 : right 17 = (27720, [3, 2, 1, 1, 1]) := by
  change next (right 16) = _
  rw [step16]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step18 : right 18 = (55440, [4, 2, 1, 1, 1]) := by
  change next (right 17) = _
  rw [step17]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step19 : right 19 = (110880, [5, 2, 1, 1, 1]) := by
  change next (right 18) = _
  rw [step18]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step20 : right 20 = (221760, [6, 2, 1, 1, 1]) := by
  change next (right 19) = _
  rw [step19]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step21 : right 21 = (332640, [5, 3, 1, 1, 1]) := by
  change next (right 20) = _
  rw [step20]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step22 : right 22 = (665280, [6, 3, 1, 1, 1]) := by
  change next (right 21) = _
  rw [step21]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step23 : right 23 = (1081080, [3, 3, 1, 1, 1, 1]) := by
  change next (right 22) = _
  rw [step22]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step24 : right 24 = (2162160, [4, 3, 1, 1, 1, 1]) := by
  change next (right 23) = _
  rw [step23]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step25 : right 25 = (4324320, [5, 3, 1, 1, 1, 1]) := by
  change next (right 24) = _
  rw [step24]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step26 : right 26 = (8648640, [6, 3, 1, 1, 1, 1]) := by
  change next (right 25) = _
  rw [step25]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step27 : right 27 = (17297280, [7, 3, 1, 1, 1, 1]) := by
  change next (right 26) = _
  rw [step26]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step28 : right 28 = (21621600, [5, 3, 2, 1, 1, 1]) := by
  change next (right 27) = _
  rw [step27]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step29 : right 29 = (43243200, [6, 3, 2, 1, 1, 1]) := by
  change next (right 28) = _
  rw [step28]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step30 : right 30 = (73513440, [5, 3, 1, 1, 1, 1, 1]) := by
  change next (right 29) = _
  rw [step29]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step31 : right 31 = (147026880, [6, 3, 1, 1, 1, 1, 1]) := by
  change next (right 30) = _
  rw [step30]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step32 : right 32 = (294053760, [7, 3, 1, 1, 1, 1, 1]) := by
  change next (right 31) = _
  rw [step31]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step33 : right 33 = (367567200, [5, 3, 2, 1, 1, 1, 1]) := by
  change next (right 32) = _
  rw [step32]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step34 : right 34 = (735134400, [6, 3, 2, 1, 1, 1, 1]) := by
  change next (right 33) = _
  rw [step33]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step35 : right 35 = (1396755360, [5, 3, 1, 1, 1, 1, 1, 1]) := by
  change next (right 34) = _
  rw [step34]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step36 : right 36 = (2793510720, [6, 3, 1, 1, 1, 1, 1, 1]) := by
  change next (right 35) = _
  rw [step35]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step37 : right 37 = (5587021440, [7, 3, 1, 1, 1, 1, 1, 1]) := by
  change next (right 36) = _
  rw [step36]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step38 : right 38 = (6983776800, [5, 3, 2, 1, 1, 1, 1, 1]) := by
  change next (right 37) = _
  rw [step37]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step39 : right 39 = (13967553600, [6, 3, 2, 1, 1, 1, 1, 1]) := by
  change next (right 38) = _
  rw [step38]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step40 : right 40 = (27935107200, [7, 3, 2, 1, 1, 1, 1, 1]) := by
  change next (right 39) = _
  rw [step39]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step41 : right 41 = (48886437600, [5, 3, 2, 2, 1, 1, 1, 1]) := by
  change next (right 40) = _
  rw [step40]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step42 : right 42 = (97772875200, [6, 3, 2, 2, 1, 1, 1, 1]) := by
  change next (right 41) = _
  rw [step41]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step43 : right 43 = (160626866400, [5, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (right 42) = _
  rw [step42]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step44 : right 44 = (321253732800, [6, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (right 43) = _
  rw [step43]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step45 : right 45 = (642507465600, [7, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  change next (right 44) = _
  rw [step44]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step46 : right 46 = (1124388064800, [5, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (right 45) = _
  rw [step45]
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem step47 : right 47 = (2248776129600, [6, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  change next (right 46) = _
  rw [step46]
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330744.main) := by
  intro h
  obtain ⟨len, hsub⟩ := h 1927522396800
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (hsub.subset in_left)
  have hr : tau (right i).2 = 7680 := by rw [hi]; decide
  by_cases hle : i ≤ 46
  · have h' := increasing.monotone hle
    rw [hr, step46] at h'
    revert h'
    decide
  · have h' := increasing.monotone (show 47 ≤ i by omega)
    rw [hr, step47] at h'
    revert h'
    decide
