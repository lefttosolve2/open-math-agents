import OMAStatements.S_mo_311181

namespace OMA.P_mo_311181

open OMA.S_mo_311181

private theorem sumList_sub {α : Type} (g1 g2 : α → Int) :
    ∀ xs : List α, sumList g1 xs - sumList g2 xs = sumList (fun x => g1 x - g2 x) xs
  | [] => by simp only [sumList]; omega
  | x :: xs => by
      simp only [sumList]
      have ih := sumList_sub g1 g2 xs
      omega

private theorem sumList_congr {α : Type} {g1 g2 : α → Int} :
    ∀ xs : List α, (∀ x, g1 x = g2 x) → sumList g1 xs = sumList g2 xs
  | [], _ => rfl
  | x :: xs, h => by
      simp only [sumList, h x, sumList_congr xs h]

private theorem sumRange_sub (h1 h2 : Nat → Int) :
    ∀ m : Nat, sumRange m h1 - sumRange m h2 = sumRange m (fun i => h1 i - h2 i)
  | 0 => by simp only [sumRange]; omega
  | k + 1 => by
      simp only [sumRange]
      have ih := sumRange_sub h1 h2 k
      omega

private theorem sumRange_congr {h1 h2 : Nat → Int} :
    ∀ m : Nat, (∀ i, h1 i = h2 i) → sumRange m h1 = sumRange m h2
  | 0, _ => rfl
  | k + 1, h => by
      simp only [sumRange, h k, sumRange_congr k h]

private theorem sumRange_zero_of (h : Nat → Int) :
    ∀ m : Nat, (∀ i, i < m → h i = 0) → sumRange m h = 0
  | 0, _ => rfl
  | k + 1, hz => by
      simp only [sumRange]
      have ih := sumRange_zero_of h k (fun i hi => hz i (Nat.lt_succ_of_lt hi))
      have hk := hz k (Nat.lt_succ_self k)
      omega

private theorem sumRange_split (h : Nat → Int) (a : Nat) :
    ∀ b : Nat, sumRange (a + b) h = sumRange a h + sumRange b (fun i => h (a + i))
  | 0 => by simp only [sumRange, Nat.add_zero]; omega
  | k + 1 => by
      have ih := sumRange_split h a k
      change sumRange (a + k) h + h (a + k) =
        sumRange a h + (sumRange k (fun i => h (a + i)) + h (a + k))
      omega

private theorem sumRange_sumList {α : Type} (F : Nat → α → Int) (xs : List α) :
    ∀ m : Nat, sumRange m (fun r => sumList (F r) xs) =
      sumList (fun x => sumRange m (fun r => F r x)) xs
  | 0 => by
      simp only [sumRange]
      induction xs with
      | nil => rfl
      | cons x xs ih =>
          simp only [sumList]
          rw [← ih]
          omega
  | k + 1 => by
      simp only [sumRange]
      rw [sumRange_sumList F xs k]
      induction xs with
      | nil => simp only [sumList]; omega
      | cons x xs ih => simp only [sumList]; omega

private theorem sumRange_eq_indicator (x base v : Int) :
    ∀ m : Nat, sumRange m (fun r => if x = base + (r : Int) then v else 0) =
      if base ≤ x ∧ x < base + (m : Int) then v else 0
  | 0 => by
      simp only [sumRange]
      split
      · omega
      · rfl
  | k + 1 => by
      simp only [sumRange]
      rw [sumRange_eq_indicator x base v k]
      split <;> split <;> split <;> omega

private theorem step_diff_indicator (x n v : Int) (Q : Nat) :
    (if x < (n + 1) * (Q : Int) then v else 0) - (if x < n * (Q : Int) then v else 0) =
      if n * (Q : Int) ≤ x ∧ x < n * (Q : Int) + (Q : Int) then v else 0 := by
  have hmul : (n + 1) * (Q : Int) = n * (Q : Int) + (Q : Int) := by
    rw [Int.add_mul, Int.one_mul]
  rw [hmul]
  split <;> split <;> split <;> omega

private theorem first_diff_blockSum (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) (_hQ : 0 < Q) :
    stepConv c0 f g (Q : Int) (n + 1) - stepConv c0 f g (Q : Int) n = blockSum f g Q n := by
  unfold stepConv blockSum convEval
  have hcancel :
      (c0 * sumList (fun q => q.2) g +
        sumList (fun p => sumList (fun q => if p.1 + q.1 < (n + 1) * (Q : Int) then p.2 * q.2 else 0) g) f) -
      (c0 * sumList (fun q => q.2) g +
        sumList (fun p => sumList (fun q => if p.1 + q.1 < n * (Q : Int) then p.2 * q.2 else 0) g) f) =
      sumList (fun p => sumList (fun q => if p.1 + q.1 < (n + 1) * (Q : Int) then p.2 * q.2 else 0) g) f -
      sumList (fun p => sumList (fun q => if p.1 + q.1 < n * (Q : Int) then p.2 * q.2 else 0) g) f := by
    omega
  rw [hcancel, sumList_sub]
  rw [sumRange_sumList]
  apply sumList_congr
  intro p
  rw [sumList_sub, sumRange_sumList]
  apply sumList_congr
  intro q
  rw [step_diff_indicator (p.1 + q.1) n (p.2 * q.2) Q]
  rw [sumRange_eq_indicator (p.1 + q.1) (n * (Q : Int)) (p.2 * q.2) Q]

private theorem prefix_reconstruct (c0 : Int) (f g : Sparse) (Q : Nat) :
    ∀ (l : Nat) (n0 : Int), 0 < Q →
      stepConv c0 f g (Q : Int) (n0 + (l : Int)) =
        stepConv c0 f g (Q : Int) n0 +
          sumRange l (fun t => blockSum f g Q (n0 + (t : Int)))
  | 0, n0, _ => by
      simp only [sumRange]
      have h0 : n0 + ((0 : Nat) : Int) = n0 := by omega
      rw [h0]
      omega
  | k + 1, n0, hQ => by
      simp only [sumRange]
      have ih := prefix_reconstruct c0 f g Q k n0 hQ
      have hdiff := first_diff_blockSum c0 f g Q (n0 + (k : Int)) hQ
      have hstep : n0 + ((k + 1 : Nat) : Int) = (n0 + (k : Int)) + 1 := by omega
      rw [hstep]
      omega

private theorem ediv_emod_lt_indicator (a b Q n v : Int) (hQ : 0 < Q) :
    (if a + b < n * Q then v else 0) =
      (if Int.ediv a Q + Int.ediv b Q < n then v else 0) -
      (if Int.ediv a Q + Int.ediv b Q = n - 1 then
         if Q ≤ Int.emod a Q + Int.emod b Q then v else 0
       else 0) := by
  have ha_eq : Q * Int.ediv a Q + Int.emod a Q = a := Int.mul_ediv_add_emod a Q
  have hb_eq : Q * Int.ediv b Q + Int.emod b Q = b := Int.mul_ediv_add_emod b Q
  have ha_ge : 0 ≤ Int.emod a Q := Int.emod_nonneg a (by omega)
  have hb_ge : 0 ≤ Int.emod b Q := Int.emod_nonneg b (by omega)
  have ha_lt : Int.emod a Q < Q := Int.emod_lt_of_pos a hQ
  have hb_lt : Int.emod b Q < Q := Int.emod_lt_of_pos b hQ
  have hsum : a + b = (Int.ediv a Q + Int.ediv b Q) * Q + (Int.emod a Q + Int.emod b Q) := by
    have h1 : Q * Int.ediv a Q + Q * Int.ediv b Q = (Int.ediv a Q + Int.ediv b Q) * Q := by
      rw [Int.add_mul, Int.mul_comm (Int.ediv a Q) Q, Int.mul_comm (Int.ediv b Q) Q]
    omega
  rw [hsum]
  by_cases hlt : Int.ediv a Q + Int.ediv b Q ≤ n - 2
  · have hmul : (Int.ediv a Q + Int.ediv b Q) * Q ≤ (n - 2) * Q :=
      Int.mul_le_mul_of_nonneg_right hlt (by omega)
    have h2 : (n - 2) * Q = n * Q - 2 * Q := by rw [Int.sub_mul]
    split <;> split <;> split <;> (try split) <;> omega
  · by_cases heq : Int.ediv a Q + Int.ediv b Q = n - 1
    · have h1 : (Int.ediv a Q + Int.ediv b Q) * Q = n * Q - Q := by
        rw [heq, Int.sub_mul, Int.one_mul]
      split <;> split <;> split <;> omega
    · have hge : n ≤ Int.ediv a Q + Int.ediv b Q := by omega
      have hmul : n * Q ≤ (Int.ediv a Q + Int.ediv b Q) * Q :=
        Int.mul_le_mul_of_nonneg_right hge (by omega)
      split <;> split <;> omega

private theorem step_quotient_carry (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    stepConv c0 f g (Q : Int) n =
      quotientStepConv c0 f g (Q : Int) n - carryDefect f g (Q : Int) (n - 1) := by
  unfold stepConv quotientStepConv carryDefect
  have hsub :
      (c0 * sumList (fun q => q.2) g +
        sumList (fun p => sumList (fun q =>
          if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) < n then p.2 * q.2 else 0) g) f) -
      sumList (fun p => sumList (fun q =>
        if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) = n - 1 then
          if (Q : Int) ≤ Int.emod p.1 (Q : Int) + Int.emod q.1 (Q : Int) then p.2 * q.2 else 0
        else 0) g) f =
      c0 * sumList (fun q => q.2) g +
        (sumList (fun p => sumList (fun q =>
          if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) < n then p.2 * q.2 else 0) g) f -
         sumList (fun p => sumList (fun q =>
          if Int.ediv p.1 (Q : Int) + Int.ediv q.1 (Q : Int) = n - 1 then
            if (Q : Int) ≤ Int.emod p.1 (Q : Int) + Int.emod q.1 (Q : Int) then p.2 * q.2 else 0
          else 0) g) f) := by omega
  rw [hsub, sumList_sub]
  congr 1
  apply sumList_congr
  intro p
  rw [sumList_sub]
  apply sumList_congr
  intro q
  exact ediv_emod_lt_indicator p.1 q.1 (Q : Int) n (p.2 * q.2) (by omega)

private theorem quotientStep_diff (c0 : Int) (f g : Sparse) (Q n : Int) :
    quotientStepConv c0 f g Q (n + 1) - quotientStepConv c0 f g Q n = quotientConv f g Q n := by
  unfold quotientStepConv quotientConv
  have hcancel :
      (c0 * sumList (fun q => q.2) g +
        sumList (fun p => sumList (fun q => if Int.ediv p.1 Q + Int.ediv q.1 Q < n + 1 then p.2 * q.2 else 0) g) f) -
      (c0 * sumList (fun q => q.2) g +
        sumList (fun p => sumList (fun q => if Int.ediv p.1 Q + Int.ediv q.1 Q < n then p.2 * q.2 else 0) g) f) =
      sumList (fun p => sumList (fun q => if Int.ediv p.1 Q + Int.ediv q.1 Q < n + 1 then p.2 * q.2 else 0) g) f -
      sumList (fun p => sumList (fun q => if Int.ediv p.1 Q + Int.ediv q.1 Q < n then p.2 * q.2 else 0) g) f := by
    omega
  rw [hcancel, sumList_sub]
  apply sumList_congr
  intro p
  rw [sumList_sub]
  apply sumList_congr
  intro q
  split <;> split <;> split <;> omega

private theorem quotient_carry_decomp (c0 : Int) (f g : Sparse) (Q : Nat) (n : Int) (hQ : 0 < Q) :
    stepConv c0 f g (Q : Int) n =
      quotientStepConv c0 f g (Q : Int) n - carryDefect f g (Q : Int) (n - 1) ∧
    blockSum f g Q n =
      quotientConv f g (Q : Int) n +
        carryDefect f g (Q : Int) (n - 1) -
        carryDefect f g (Q : Int) n := by
  have hs0 := step_quotient_carry c0 f g Q n hQ
  have hs1 := step_quotient_carry c0 f g Q (n + 1) hQ
  have hdiff := first_diff_blockSum c0 f g Q n hQ
  have hqdiff := quotientStep_diff c0 f g (Q : Int) n
  have hn1 : (n + 1) - 1 = n := by omega
  rw [hn1] at hs1
  refine ⟨hs0, ?_⟩
  omega

private theorem window_error_loc (f g : Sparse) (Q M : Nat) (w : Nat → Int) (n : Int)
    (hMQ : 2 * M ≤ Q) (hw : ∀ r : Nat, M ≤ r → r < Q - M → w r = 1) :
    blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n ∧
    ((∀ r : Nat, r < M → convEval f g (n * (Q : Int) + (r : Int)) = 0) →
     (∀ r : Nat, r < M → convEval f g (n * (Q : Int) + ((Q - M + r : Nat) : Int)) = 0) →
     weightedBlockSum f g Q w n = blockSum f g Q n) := by
  have herr : blockSum f g Q n - weightedBlockSum f g Q w n = boundaryError f g Q M w n := by
    unfold blockSum weightedBlockSum boundaryError
    rw [sumRange_sub]
    let errFn : Nat → Int := fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))
    have hcongr :
        sumRange Q (fun r => convEval f g (n * (Q : Int) + (r : Int)) -
          w r * convEval f g (n * (Q : Int) + (r : Int))) = sumRange Q errFn := by
      apply sumRange_congr
      intro r
      dsimp only [errFn]
      rw [Int.sub_mul, Int.one_mul]
    rw [hcongr]
    have hsp1 : sumRange ((Q - M) + M) errFn =
        sumRange (Q - M) errFn + sumRange M (fun r => errFn (Q - M + r)) :=
      sumRange_split errFn (Q - M) M
    have hq1 : (Q - M) + M = Q := by omega
    rw [hq1] at hsp1
    have hsp2 : sumRange (M + (Q - 2 * M)) errFn =
        sumRange M errFn + sumRange (Q - 2 * M) (fun i => errFn (M + i)) :=
      sumRange_split errFn M (Q - 2 * M)
    have hq2 : M + (Q - 2 * M) = Q - M := by omega
    rw [hq2] at hsp2
    have hmid : sumRange (Q - 2 * M) (fun i => errFn (M + i)) = 0 := by
      apply sumRange_zero_of
      intro i hi
      dsimp only [errFn]
      have hw1 : w (M + i) = 1 := hw (M + i) (by omega) (by omega)
      rw [hw1]
      simp only [Int.sub_self, Int.zero_mul]
    rw [hsp1, hsp2, hmid]
    dsimp only [errFn]
    omega
  refine ⟨herr, ?_⟩
  intro hL hR
  have hbL : sumRange M (fun r => (1 - w r) * convEval f g (n * (Q : Int) + (r : Int))) = 0 := by
    apply sumRange_zero_of
    intro r hr
    rw [hL r hr, Int.mul_zero]
  have hbR : sumRange M (fun r => (1 - w (Q - M + r)) *
      convEval f g (n * (Q : Int) + ((Q - M + r : Nat) : Int))) = 0 := by
    apply sumRange_zero_of
    intro r hr
    rw [hR r hr, Int.mul_zero]
  unfold boundaryError at herr
  omega

private theorem concrete_example :
    let f : Sparse := [(-3, 2), (7, -1), (16, 3)]
    let g : Sparse := [(5, 5), (12, -2)]
    let w : Nat → Int := fun r => if r < 2 then 0 else if r < 8 then 1 else 0
    stepConv 4 f g 10 1 = 18 ∧
    stepConv 4 f g 10 2 = 15 ∧
    blockSum f g 10 1 = -3 ∧
    quotientConv f g 10 1 = 17 ∧
    carryDefect f g 10 0 = -5 ∧
    carryDefect f g 10 1 = 15 ∧
    weightedBlockSum f g 10 w 1 = -5 ∧
    boundaryError f g 10 2 w 1 = 2 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end OMA.P_mo_311181

theorem OMA.solution : type_of% @OMA.S_mo_311181.main :=
  ⟨OMA.P_mo_311181.first_diff_blockSum,
   fun c0 f g Q l n0 hQ => OMA.P_mo_311181.prefix_reconstruct c0 f g Q l n0 hQ,
   OMA.P_mo_311181.quotient_carry_decomp,
   OMA.P_mo_311181.window_error_loc,
   OMA.P_mo_311181.concrete_example⟩
