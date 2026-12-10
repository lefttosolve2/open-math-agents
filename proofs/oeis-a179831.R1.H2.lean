import OMAReductions.R_oeis_a179831_R1

-- Step oeis-a179831.R1.H2: hypothesis H2 of reduction oeis-a179831.R1
-- Credit: @jacenre
-- H2 := ((Finset.range 164).filter fun i => entry (i + 1) = false).card = 119

namespace OMA.BFS179831

open OMA.S_oeis_a179831

def bfsF : ℕ → ℕ → List Word → List Word
  | 0, _, s => s
  | fuel + 1, n, s =>
      if n ≤ 2 then s else bfsF fuel (n / 4) (baseFourStep (n % 4) s)

theorem bfsF_of_gt (fuel n : ℕ) (s : List Word) (h : ¬ n ≤ 2) :
    bfsF (fuel + 1) n s = bfsF fuel (n / 4) (baseFourStep (n % 4) s) := by
  rw [bfsF]
  simp [h]

theorem bfsF_extra (fuel n : ℕ) (s : List Word) (h : n ≤ fuel) :
    bfsF (fuel + 1) n s = bfsF fuel n s := by
  induction fuel generalizing n s with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero h
      subst n
      rfl
  | succ fuel ih =>
      by_cases hn : n ≤ 2
      · simp [bfsF, hn]
      · rw [show fuel + 1 + 1 = (fuel + 1) + 1 by rfl, bfsF_of_gt _ _ _ hn,
          show fuel + 1 = (fuel + 1) by rfl, bfsF_of_gt _ _ _ hn]
        apply ih
        omega

theorem bfsF_eq_self {fuel n : ℕ} (s : List Word) (h : n ≤ fuel) :
    bfsF fuel n s = bfsF n n s := by
  induction fuel, h using Nat.le_induction with
  | base => rfl
  | succ fuel h ih => rw [bfsF_extra fuel n s h, ih]

theorem baseFourScan_eq (n : ℕ) (s : List Word) :
    baseFourScan n s = bfsF n n s := by
  induction n, s using baseFourScan.induct with
  | case1 n s h =>
      rw [baseFourScan.eq_1, if_pos h]
      have hn : n = 0 ∨ n = 1 ∨ n = 2 := by omega
      rcases hn with rfl | rfl | rfl <;> rfl
  | case2 n s h ih =>
      rw [baseFourScan.eq_1, if_neg h]
      calc
        baseFourScan (n / 4) (baseFourStep (n % 4) s)
            = bfsF (n / 4) (n / 4) (baseFourStep (n % 4) s) := ih
        _ = bfsF (n - 1) (n / 4) (baseFourStep (n % 4) s) :=
              (bfsF_eq_self _ (by omega)).symm
        _ = bfsF ((n - 1) + 1) n s := (bfsF_of_gt (n - 1) n s h).symm
        _ = bfsF n n s := by rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]

def reflectionBit (stack : List Word) (b : Bool) : List Word :=
  match b, stack with
  | false, rest => leaf :: rest
  | true, left :: right :: rest => fork right left :: rest
  | true, rest => rest

theorem reflectionStep_cond (stack : List Word) (b : Bool) :
    reflectionStep stack (cond b 1 0) = reflectionBit stack b := by
  cases b
  · rfl
  · cases stack with
    | nil => rfl
    | cons left rest =>
      cases rest with
      | nil => rfl
      | cons right rest => rfl

def rowStepD (n : ℕ) : ℕ :=
  let remapped := ((bfsF (n / 2) (n / 2) [fork leaf leaf]).headD leaf).bits / 2
  let reflected := (((Nat.bits remapped).foldl reflectionBit [leaf]).headD leaf).bits / 2
  2 * (2 ^ (Nat.bits reflected).length + reflected)

theorem rowStep_eq_D (n : ℕ) : rowStep n = rowStepD n := by
  unfold rowStep rowStepD
  rw [baseFourScan_eq]
  simp only [Nat.digits_two_eq_bits, List.foldl_map, List.length_map, reflectionStep_cond]

def entryD (n : ℕ) : Bool :=
  (rowStepD^[4 * n]) 56 |>.testBit (4 * n + 5)

theorem entry_eq_D (n : ℕ) : entry n = entryD n := by
  unfold entry entryD
  rw [show rowStep = rowStepD from funext rowStep_eq_D]



def falseIndicator (state bit : ℕ) : ℕ :=
  if state.testBit bit = false then 1 else 0

def countScan : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n + 1, i, state =>
      falseIndicator state (4 * i + 5) +
        countScan n (i + 1) ((rowStepD^[4]) state)

theorem countScan_eq_sum (n i state : ℕ) :
    countScan n i state =
      ∑ j ∈ Finset.range n,
        falseIndicator ((rowStepD^[4])^[j] state) (4 * (i + j) + 5) := by
  induction n generalizing i state with
  | zero => simp [countScan]
  | succ n ih =>
      simp only [countScan, Finset.sum_range_succ', Function.iterate_zero_apply,
        Nat.add_zero]
      rw [ih]
      have hsum :
          (∑ j ∈ Finset.range n,
              falseIndicator ((rowStepD^[4])^[j] ((rowStepD^[4]) state))
                (4 * (i + 1 + j) + 5)) =
            ∑ j ∈ Finset.range n,
              falseIndicator ((rowStepD^[4])^[j + 1] state)
                (4 * (i + (j + 1)) + 5) := by
        apply Finset.sum_congr rfl
        intro j hj
        have hstate :
            ((rowStepD^[4])^[j]) ((rowStepD^[4]) state) =
              ((rowStepD^[4])^[j + 1]) state := by
          rw [← Function.iterate_succ_apply]
        have hbit : 4 * (i + 1 + j) + 5 = 4 * (i + (j + 1)) + 5 := by omega
        rw [hstate, hbit]
      rw [hsum]
      exact Nat.add_comm _ _

theorem state_after_first (j : ℕ) :
    ((rowStepD^[4])^[j]) ((rowStepD^[4]) 56) =
      (rowStepD^[4 * (j + 1)]) 56 := by
  rw [← Function.iterate_succ_apply, ← Function.iterate_mul]

theorem sample_term (j : ℕ) :
    falseIndicator ((rowStepD^[4])^[j] ((rowStepD^[4]) 56)) (4 * (1 + j) + 5) =
      if entry (j + 1) = false then 1 else 0 := by
  rw [state_after_first, entry_eq_D]
  unfold entryD falseIndicator
  have hindex : 4 * (1 + j) + 5 = 4 * (j + 1) + 5 := by omega
  rw [hindex]

theorem count_matches_card :
    countScan 164 1 ((rowStepD^[4]) 56) =
      ((Finset.range 164).filter fun i => entry (i + 1) = false).card := by
  rw [countScan_eq_sum, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro j hj
  exact sample_term j

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem countScan_value :
    countScan 164 1 ((rowStepD^[4]) 56) = 119 := by decide +kernel

end OMA.BFS179831

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem OMA.solution : OMA.R_oeis_a179831_R1.H2 := by
  unfold OMA.R_oeis_a179831_R1.H2
  rw [← OMA.BFS179831.count_matches_card]
  exact OMA.BFS179831.countScan_value
