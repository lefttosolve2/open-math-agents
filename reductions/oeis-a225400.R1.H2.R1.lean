import OMAReductions.R_oeis_a225400_R1
import Mathlib.Data.Finset.NatDivisors

/-!
# Triangular divisor counts beyond 100

The certificate uses factorizations of `m * (m + 1)`. It enumerates just
the divisors of the odd part. For each odd divisor `d`, test `k = d - 1`
and `k = d` for `1 < k < m` and `k * (k + 1) ∣ m * (m + 1)`.
-/

namespace OMA.R_oeis_a225400_R1_H2_R1

open OMA.S_oeis_a225400
open scoped Pointwise

-- The factorization check uses the same divisor induction as the earlier 1–100 attempt.
private theorem twice_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  exact Nat.mul_div_cancel' (even_iff_two_dvd.mp (Nat.even_mul_succ_self n))

private theorem certified_witness (m v k : ℕ) (fs : List (ℕ × ℕ)) (hm : 0 < m)
    (hfactor : 2 ^ v * fs.foldr (fun f r => f.1 ^ f.2 * r) 1 = m * (m + 1))
    (hprime : ∀ f ∈ fs, f.1.Prime)
    (hcount :
      let ds := fs.foldr (fun f ds =>
        (List.range (f.2 + 1)).flatMap (fun j => ds.map (f.1 ^ j * ·))) [1]
      let candidates := ds.flatMap (fun d => [d - 1, d])
      (candidates.filter (fun d => ((1 : ℕ).blt d) && d.blt m &&
        (m * (m + 1) % (d * (d + 1))).beq 0)).toFinset.card = k) :
    ∃ x : ℕ, A225399 x = k := by
  refine ⟨m, ?_⟩
  let product := fun (fs : List (ℕ × ℕ)) => fs.foldr (fun f r => f.1 ^ f.2 * r) 1
  let divisors := fun (fs : List (ℕ × ℕ)) => fs.foldr (fun f ds =>
    (List.range (f.2 + 1)).flatMap (fun j => ds.map (f.1 ^ j * ·))) [1]
  have certified_divisors (fs : List (ℕ × ℕ)) (hp : ∀ f ∈ fs, f.1.Prime) (d : ℕ) :
      d ∈ divisors fs ↔ d ∈ (product fs).divisors := by
    induction fs generalizing d with
    | nil => simp [divisors, product, Nat.divisors_one]
    | cons f rest ih =>
      obtain ⟨p, e⟩ := f
      have hprime : p.Prime := hp (p, e) (List.mem_cons_self ..)
      have hrest : ∀ f ∈ rest, f.1.Prime := fun f hf => hp f (List.mem_cons_of_mem _ hf)
      change d ∈ (List.range (e + 1)).flatMap (fun j => (divisors rest).map (p ^ j * ·)) ↔
        d ∈ (p ^ e * product rest).divisors
      rw [Nat.divisors_mul, Finset.mem_mul, Nat.divisors_prime_pow hprime]
      constructor
      · intro hd
        obtain ⟨j, hj, h⟩ := List.mem_flatMap.mp hd
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp h
        have hj' : j ∈ Finset.range (e + 1) := Finset.mem_range.mpr (List.mem_range.mp hj)
        exact ⟨p ^ j, Finset.mem_map.mpr ⟨j, hj', rfl⟩, b, (ih hrest b).mp hb, rfl⟩
      · rintro ⟨_, ha, b, hb, rfl⟩
        obtain ⟨j, hj, rfl⟩ := Finset.mem_map.mp ha
        exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr (Finset.mem_range.mp hj),
          List.mem_map.mpr ⟨b, (ih hrest b).mpr hb, rfl⟩⟩
  let candidates := fun fs => (divisors fs).flatMap (fun d => [d - 1, d])
  change 2 ^ v * product fs = m * (m + 1) at hfactor
  rw [← hcount]
  unfold A225399
  congr 1
  ext d
  simp only [Finset.mem_Ioo, Finset.mem_filter, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
    Nat.blt_eq, Nat.beq_eq, ← Nat.dvd_iff_mod_eq_zero]
  have hdvd : tri d ∣ tri m ↔ d * (d + 1) ∣ m * (m + 1) := by
    rw [← twice_tri d, ← twice_tri m, mul_dvd_mul_iff_left (by decide : (2 : ℕ) ≠ 0)]
  rw [hdvd]
  have hproduct : product fs ≠ 0 := by
    intro hz
    rw [hz, Nat.mul_zero] at hfactor
    exact (by positivity : 0 < m * (m + 1)).ne' hfactor.symm
  have has_odd (r : ℕ) (ho : Odd r) (hr : r ∣ m * (m + 1)) : r ∈ divisors fs := by
    apply (certified_divisors fs hprime r).mpr
    have cop := (Nat.coprime_two_right.mpr ho).pow_right v
    exact Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_left (by simpa only [hfactor] using hr), hproduct⟩
  constructor
  · rintro ⟨⟨hlo, hhi⟩, hd⟩
    refine ⟨List.mem_flatMap.mpr ?_, ⟨hlo, hhi⟩, hd⟩
    rcases Nat.even_or_odd d with he | ho
    · refine ⟨d + 1, has_odd _ (he.add_odd odd_one) ((dvd_mul_left (d + 1) d).trans hd), ?_⟩
      simp
    · exact ⟨d, has_odd _ ho ((dvd_mul_right d (d + 1)).trans hd), by simp⟩
  · rintro ⟨_, ⟨hlo, hhi⟩, hd⟩
    exact ⟨⟨hlo, hhi⟩, hd⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_101 : ∃ m : ℕ, A225399 m = 101 := by
  refine certified_witness 3082519440 4 101 [(3, 2), (5, 1), (7, 2), (11, 1), (13, 2), (17, 1), (31, 1), (41, 1), (47, 1), (179, 1), (797, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_102 : ∃ m : ℕ, A225399 m = 102 := by
  refine certified_witness 698377680 4 102 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (1047043, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_103 : ∃ m : ℕ, A225399 m = 103 := by
  refine certified_witness 2267745480 3 103 [(3, 2), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (29, 1), (31, 1), (43, 1), (79, 1), (107, 1), (367, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_104 : ∃ m : ℕ, A225399 m = 104 := by
  refine certified_witness 68468400 4 104 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (41, 1), (4271, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_105 : ∃ m : ℕ, A225399 m = 105 := by
  refine certified_witness 3491888400 4 105 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (43, 1), (79, 1), (521, 1), (1973, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

/-- Every count from 101 through 105 is realized. -/
theorem checked_counts (n : ℕ) (lower : 100 < n) (upper : n ≤ 105) :
    ∃ m : ℕ, A225399 m = n := by
  interval_cases n
  · exact witness_101
  · exact witness_102
  · exact witness_103
  · exact witness_104
  · exact witness_105

/-- The remaining even divisor counts. -/
def H1 : Prop := ∀ n : ℕ, 105 < n → Even n → ∃ m : ℕ, A225399 m = n

/-- The remaining odd divisor counts. -/
def H2 : Prop := ∀ n : ℕ, 105 < n → Odd n → ∃ m : ℕ, A225399 m = n

theorem main : H1 → H2 → OMA.R_oeis_a225400_R1.H2 := by
  intro evenTail oddTail n lower
  by_cases upper : n ≤ 105
  · exact checked_counts n lower upper
  · rcases Nat.even_or_odd n with he | ho
    · exact evenTail n (by omega) he
    · exact oddTail n (by omega) ho

end OMA.R_oeis_a225400_R1_H2_R1
