import OMAStatements.S_oeis_a330744

namespace A330744

open OMA.S_oeis_a330744

private theorem next_tau (x : Entry) : tau (next x).2 = tau (doubleShape x.2) := by
  let seed : Entry := (2 * x.1, doubleShape x.2)
  let step (best v : Entry) := if v.1 < best.1 && tau v.2 == tau seed.2 then v else best
  have invariant (ys : List Entry) (best : Entry) (h : tau best.2 = tau seed.2) :
      tau (ys.foldl step best).2 = tau seed.2 := by
    induction ys generalizing best with
    | nil => exact h
    | cons y ys ih =>
      rw [List.foldl_cons]
      apply ih
      unfold step
      split <;> simp_all
  exact invariant _ seed rfl

private theorem tau_double_gt (es : List Nat) : tau es < tau (doubleShape es) := by
  have positive (xs : List Nat) : 0 < tau xs := by
    induction xs with
    | nil => decide
    | cons x xs ih =>
      exact Nat.mul_pos (Nat.succ_pos x) ih
  cases es with
  | nil => decide
  | cons e es =>
    change (e + 1) * tau es < (e + 1 + 1) * tau es
    exact Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (positive es)

private theorem right_tau_strict : StrictMono (fun i => tau (right i).2) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  change tau (right i).2 < tau (next (right i)).2
  rw [next_tau]
  exact tau_double_gt _

private theorem excluded
    (hleft : [7,4,2,1,1,1,1,1,1] ∈ leftPrefix 1927522396800)
    (h46 : tau (right 46).2 = 6912) (h47 : tau (right 47).2 = 8064) :
    ¬ (type_of% @OMA.S_oeis_a330744.main) := by
  intro h
  obtain ⟨len, hsub⟩ := h 1927522396800
  obtain ⟨i, _, hi⟩ := List.mem_map.mp (hsub.subset hleft)
  have htau : tau (right i).2 = 7680 := by
    rw [hi]
    decide
  by_cases hil : i ≤ 46
  · have hle := right_tau_strict.monotone hil
    change tau (right i).2 ≤ tau (right 46).2 at hle
    omega
  · have hle := right_tau_strict.monotone (show 47 ≤ i by omega)
    change tau (right 47).2 ≤ tau (right i).2 at hle
    omega

end A330744

namespace A330744

open OMA.S_oeis_a330744

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem leftRecord : [7, 4, 2, 1, 1, 1, 1, 1, 1] ∈ leftPrefix 1927522396800 := by
  decide +kernel

end A330744
open OMA.S_oeis_a330744
set_option maxRecDepth 100000 in
private theorem stage0 : right 0 = (1, []) := by
  rfl

set_option maxRecDepth 100000 in
private theorem stage1 : right 1 = (2, [1]) := by
  rw [right, stage0]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage2 : right 2 = (4, [2]) := by
  rw [right, stage1]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage3 : right 3 = (6, [1, 1]) := by
  rw [right, stage2]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage4 : right 4 = (12, [2, 1]) := by
  rw [right, stage3]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage5 : right 5 = (24, [3, 1]) := by
  rw [right, stage4]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage6 : right 6 = (48, [4, 1]) := by
  rw [right, stage5]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage7 : right 7 = (60, [2, 1, 1]) := by
  rw [right, stage6]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage8 : right 8 = (120, [3, 1, 1]) := by
  rw [right, stage7]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage9 : right 9 = (240, [4, 1, 1]) := by
  rw [right, stage8]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage10 : right 10 = (360, [3, 2, 1]) := by
  rw [right, stage9]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage11 : right 11 = (720, [4, 2, 1]) := by
  rw [right, stage10]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage12 : right 12 = (1260, [2, 2, 1, 1]) := by
  rw [right, stage11]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage13 : right 13 = (2520, [3, 2, 1, 1]) := by
  rw [right, stage12]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage14 : right 14 = (5040, [4, 2, 1, 1]) := by
  rw [right, stage13]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage15 : right 15 = (10080, [5, 2, 1, 1]) := by
  rw [right, stage14]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage16 : right 16 = (20160, [6, 2, 1, 1]) := by
  rw [right, stage15]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage17 : right 17 = (27720, [3, 2, 1, 1, 1]) := by
  rw [right, stage16]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage18 : right 18 = (55440, [4, 2, 1, 1, 1]) := by
  rw [right, stage17]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage19 : right 19 = (110880, [5, 2, 1, 1, 1]) := by
  rw [right, stage18]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage20 : right 20 = (221760, [6, 2, 1, 1, 1]) := by
  rw [right, stage19]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage21 : right 21 = (332640, [5, 3, 1, 1, 1]) := by
  rw [right, stage20]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage22 : right 22 = (665280, [6, 3, 1, 1, 1]) := by
  rw [right, stage21]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage23 : right 23 = (1081080, [3, 3, 1, 1, 1, 1]) := by
  rw [right, stage22]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage24 : right 24 = (2162160, [4, 3, 1, 1, 1, 1]) := by
  rw [right, stage23]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage25 : right 25 = (4324320, [5, 3, 1, 1, 1, 1]) := by
  rw [right, stage24]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage26 : right 26 = (8648640, [6, 3, 1, 1, 1, 1]) := by
  rw [right, stage25]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage27 : right 27 = (17297280, [7, 3, 1, 1, 1, 1]) := by
  rw [right, stage26]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage28 : right 28 = (21621600, [5, 3, 2, 1, 1, 1]) := by
  rw [right, stage27]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage29 : right 29 = (43243200, [6, 3, 2, 1, 1, 1]) := by
  rw [right, stage28]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage30 : right 30 = (73513440, [5, 3, 1, 1, 1, 1, 1]) := by
  rw [right, stage29]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage31 : right 31 = (147026880, [6, 3, 1, 1, 1, 1, 1]) := by
  rw [right, stage30]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage32 : right 32 = (294053760, [7, 3, 1, 1, 1, 1, 1]) := by
  rw [right, stage31]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage33 : right 33 = (367567200, [5, 3, 2, 1, 1, 1, 1]) := by
  rw [right, stage32]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage34 : right 34 = (735134400, [6, 3, 2, 1, 1, 1, 1]) := by
  rw [right, stage33]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage35 : right 35 = (1396755360, [5, 3, 1, 1, 1, 1, 1, 1]) := by
  rw [right, stage34]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage36 : right 36 = (2793510720, [6, 3, 1, 1, 1, 1, 1, 1]) := by
  rw [right, stage35]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage37 : right 37 = (5587021440, [7, 3, 1, 1, 1, 1, 1, 1]) := by
  rw [right, stage36]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage38 : right 38 = (6983776800, [5, 3, 2, 1, 1, 1, 1, 1]) := by
  rw [right, stage37]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage39 : right 39 = (13967553600, [6, 3, 2, 1, 1, 1, 1, 1]) := by
  rw [right, stage38]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage40 : right 40 = (27935107200, [7, 3, 2, 1, 1, 1, 1, 1]) := by
  rw [right, stage39]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage41 : right 41 = (48886437600, [5, 3, 2, 2, 1, 1, 1, 1]) := by
  rw [right, stage40]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage42 : right 42 = (97772875200, [6, 3, 2, 2, 1, 1, 1, 1]) := by
  rw [right, stage41]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage43 : right 43 = (160626866400, [5, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  rw [right, stage42]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage44 : right 44 = (321253732800, [6, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  rw [right, stage43]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage45 : right 45 = (642507465600, [7, 3, 2, 1, 1, 1, 1, 1, 1]) := by
  rw [right, stage44]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage46 : right 46 = (1124388064800, [5, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  rw [right, stage45]
  decide +kernel

set_option maxRecDepth 100000 in
private theorem stage47 : right 47 = (2248776129600, [6, 3, 2, 2, 1, 1, 1, 1, 1]) := by
  rw [right, stage46]
  decide +kernel


theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a330744.main) :=
  A330744.excluded A330744.leftRecord (by rw [stage46]; decide) (by rw [stage47]; decide)
