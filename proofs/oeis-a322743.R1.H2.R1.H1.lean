import OMAReductions.R_oeis_a322743_R1_H2_R1

/-!
# A short sieve for the first four records

For an upper bound, retain *all* complements up to 61. Above 61 a
prime must be coprime to the product of the first eighteen primes.
The resulting overcount is small enough to certify every record.
-/

open OMA.S_oeis_a322743 Finset

namespace FlipBound

private def keep (y : ℕ) : Bool :=
  decide (y ≤ 61) || decide (y.gcd 117288381359406970983270 = 1)

private lemma keep_prime {y : ℕ} (hp : y.Prime) : keep y = true := by
  by_cases h : y ≤ 61
  · simp [keep,h]
  have hd : 117288381359406970983270 ∣ Nat.factorial 61 := by decide +kernel
  have hc : y.Coprime 117288381359406970983270 :=
    hp.coprime_iff_not_dvd.mpr (fun he => h (hp.dvd_factorial.mp (he.trans hd)))
  simp [keep,h,hc.gcd_eq_one]

private def count (x : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => count x i + if keep (x ^^^ 2^i) then 1 else 0

private theorem upper (x n : ℕ) :
    ((range n).filter fun i => (x ^^^ 2 ^ i).Prime).card ≤ count x n := by
  induction n with
  | zero => simp [count]
  | succ i ih =>
    rw [range_add_one, filter_insert, count]
    by_cases h : (x ^^^ 2 ^ i).Prime
    · rw [if_pos h, keep_prime h, if_pos rfl, card_insert_of_notMem (by simp)]
      exact Nat.add_le_add_right ih 1
    · rw [if_neg h]
      exact le_trans ih (Nat.le_add_right _ _)

private def bound (x : ℕ) : ℕ :=
  if x < 1605 then 7 else if x < 1995 then 8 else if x < 4935 then 9 else 10

private def check (x : ℕ) : Bool :=
  decide (8295 ≤ x) || decide (count x (x.log2+1) ≤ bound x)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment0 : ∀ i : Fin 500, check (0+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment1 : ∀ i : Fin 500, check (500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment2 : ∀ i : Fin 500, check (1000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment3 : ∀ i : Fin 500, check (1500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment4 : ∀ i : Fin 500, check (2000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment5 : ∀ i : Fin 500, check (2500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment6 : ∀ i : Fin 500, check (3000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment7 : ∀ i : Fin 500, check (3500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment8 : ∀ i : Fin 500, check (4000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment9 : ∀ i : Fin 500, check (4500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment10 : ∀ i : Fin 500, check (5000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment11 : ∀ i : Fin 500, check (5500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment12 : ∀ i : Fin 500, check (6000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment13 : ∀ i : Fin 500, check (6500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment14 : ∀ i : Fin 500, check (7000+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment15 : ∀ i : Fin 500, check (7500+i.val) = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem segment16 : ∀ i : Fin 500, check (8000+i.val) = true := by decide +kernel

private theorem checked (x : Fin 8295) : check x.val = true := by
  have := x.isLt
  by_cases h0 : x.val < 500
  · have h := segment0 ⟨x.val,h0⟩
    exact (Nat.zero_add x.val) ▸ h
  by_cases h1 : x.val < 1000
  · have h := segment1 ⟨x.val-500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 500 ≤ x.val)] at h
    exact h
  by_cases h2 : x.val < 1500
  · have h := segment2 ⟨x.val-1000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 1000 ≤ x.val)] at h
    exact h
  by_cases h3 : x.val < 2000
  · have h := segment3 ⟨x.val-1500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 1500 ≤ x.val)] at h
    exact h
  by_cases h4 : x.val < 2500
  · have h := segment4 ⟨x.val-2000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 2000 ≤ x.val)] at h
    exact h
  by_cases h5 : x.val < 3000
  · have h := segment5 ⟨x.val-2500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 2500 ≤ x.val)] at h
    exact h
  by_cases h6 : x.val < 3500
  · have h := segment6 ⟨x.val-3000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 3000 ≤ x.val)] at h
    exact h
  by_cases h7 : x.val < 4000
  · have h := segment7 ⟨x.val-3500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 3500 ≤ x.val)] at h
    exact h
  by_cases h8 : x.val < 4500
  · have h := segment8 ⟨x.val-4000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 4000 ≤ x.val)] at h
    exact h
  by_cases h9 : x.val < 5000
  · have h := segment9 ⟨x.val-4500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 4500 ≤ x.val)] at h
    exact h
  by_cases h10 : x.val < 5500
  · have h := segment10 ⟨x.val-5000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 5000 ≤ x.val)] at h
    exact h
  by_cases h11 : x.val < 6000
  · have h := segment11 ⟨x.val-5500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 5500 ≤ x.val)] at h
    exact h
  by_cases h12 : x.val < 6500
  · have h := segment12 ⟨x.val-6000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 6000 ≤ x.val)] at h
    exact h
  by_cases h13 : x.val < 7000
  · have h := segment13 ⟨x.val-6500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 6500 ≤ x.val)] at h
    exact h
  by_cases h14 : x.val < 7500
  · have h := segment14 ⟨x.val-7000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 7000 ≤ x.val)] at h
    exact h
  by_cases h15 : x.val < 8000
  · have h := segment15 ⟨x.val-7500,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 7500 ≤ x.val)] at h
    exact h
  by_cases h16 : x.val < 8500
  · have h := segment16 ⟨x.val-8000,by omega⟩
    dsimp only at h
    rw [Nat.add_sub_of_le (by omega : 8000 ≤ x.val)] at h
    exact h
  omega

theorem solve : OMA.R_oeis_a322743_R1_H2_R1.H1 := by
  intro x hx hx'
  have h : check x = true := checked ⟨x, hx'⟩
  simp only [check, decide_eq_false (not_le_of_gt hx'), Bool.false_or, decide_eq_true_eq] at h
  unfold flipPrimes
  rw [Nat.length_digits _ _ (by decide) (by omega),← Nat.log2_eq_log_two]
  exact (upper x _).trans h

end FlipBound

theorem OMA.solution : OMA.R_oeis_a322743_R1_H2_R1.H1 := FlipBound.solve
