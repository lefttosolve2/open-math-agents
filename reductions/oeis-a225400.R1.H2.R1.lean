import OMAReductions.R_oeis_a225400_R1
import Mathlib.Data.Finset.NatDivisors

/-!
# Triangular divisor counts beyond 100

The witness indices below use independently found examples and 43 smaller examples
from the OEIS A368855 table (https://oeis.org/A368855/b368855.txt). The table
counts 1 and the triangular number itself, so its index is two higher.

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
  refine certified_witness 33593615 4 101 [(3, 4), (5, 1), (7, 2), (11, 1), (17, 1), (19, 1), (23, 2), (31, 1), (61, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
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
  refine certified_witness 33286175 5 103 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (61, 1), (73, 1), (79, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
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
  refine certified_witness 23014719 6 105 [(3, 3), (5, 1), (7, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (53, 1), (59, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_106 : ∃ m : ℕ, A225399 m = 106 := by
  refine certified_witness 208832624 4 106 [(3, 2), (5, 3), (7, 1), (11, 1), (13, 2), (17, 1), (29, 1), (37, 1), (59, 1), (173, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_107 : ∃ m : ℕ, A225399 m = 107 := by
  refine certified_witness 41133455 4 107 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (37, 1), (41, 1), (43, 1), (73, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_108 : ∃ m : ℕ, A225399 m = 108 := by
  refine certified_witness 11688636960 5 108 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (53, 1), (26747453, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_109 : ∃ m : ℕ, A225399 m = 109 := by
  refine certified_witness 74160800 5 109 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (41, 1), (1987, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_110 : ∃ m : ℕ, A225399 m = 110 := by
  refine certified_witness 234748800 7 110 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (61, 1), (73, 1), (443, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_111 : ∃ m : ℕ, A225399 m = 111 := by
  refine certified_witness 61579440 4 111 [(3, 4), (5, 1), (7, 1), (11, 2), (13, 1), (17, 1), (23, 1), (29, 1), (43, 1), (109, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_112 : ∃ m : ℕ, A225399 m = 112 := by
  refine certified_witness 109001024 6 112 [(3, 3), (5, 2), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (29, 1), (59, 1), (281, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_113 : ∃ m : ℕ, A225399 m = 113 := by
  refine certified_witness 201740175 4 113 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (43, 1), (59, 1), (61, 1), (167, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_114 : ∃ m : ℕ, A225399 m = 114 := by
  refine certified_witness 199051775 9 114 [(3, 3), (5, 2), (7, 1), (11, 2), (13, 1), (17, 1), (23, 1), (31, 1), (859, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_115 : ∃ m : ℕ, A225399 m = 115 := by
  refine certified_witness 212129280 9 115 [(3, 5), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1), (1031, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_116 : ∃ m : ℕ, A225399 m = 116 := by
  refine certified_witness 205466624 10 116 [(3, 4), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (29, 1), (37, 1), (223, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_117 : ∃ m : ℕ, A225399 m = 117 := by
  refine certified_witness 10291881600 7 117 [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (18678551, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_118 : ∃ m : ℕ, A225399 m = 118 := by
  refine certified_witness 433070495 5 118 [(3, 3), (5, 1), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (41, 1), (79, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_119 : ∃ m : ℕ, A225399 m = 119 := by
  refine certified_witness 95393375 5 119 [(3, 4), (5, 3), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1), (53, 1), (149, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_120 : ∃ m : ℕ, A225399 m = 120 := by
  refine certified_witness 402026624 7 120 [(3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (53, 1), (3119, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_121 : ∃ m : ℕ, A225399 m = 121 := by
  refine certified_witness 37425024 7 121 [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1), (61, 1), (97, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_122 : ∃ m : ℕ, A225399 m = 122 := by
  refine certified_witness 38177979840 6 122 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (41, 1), (44862491, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_123 : ∃ m : ℕ, A225399 m = 123 := by
  refine certified_witness 304165224 3 123 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (41, 1), (5813, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_124 : ∃ m : ℕ, A225399 m = 124 := by
  refine certified_witness 16092999 3 124 [(3, 4), (5, 3), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1), (29, 1), (31, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_125 : ∃ m : ℕ, A225399 m = 125 := by
  refine certified_witness 462960575 6 125 [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (37, 1), (43, 1), (47, 1), (557, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_126 : ∃ m : ℕ, A225399 m = 126 := by
  refine certified_witness 142629200 4 126 [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (41, 1), (53, 1), (383, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_127 : ∃ m : ℕ, A225399 m = 127 := by
  refine certified_witness 14753024 8 127 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 2), (17, 1), (19, 1), (29, 1), (31, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_128 : ∃ m : ℕ, A225399 m = 128 := by
  refine certified_witness 25491866400 5 128 [(3, 5), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1), (131, 1), (293, 1), (8689, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_129 : ∃ m : ℕ, A225399 m = 129 := by
  refine certified_witness 20951330400 5 129 [(3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (37, 1), (19525937, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_130 : ∃ m : ℕ, A225399 m = 130 := by
  refine certified_witness 114369615360 9 130 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (31, 1), (1759, 1), (123377, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_131 : ∃ m : ℕ, A225399 m = 131 := by
  refine certified_witness 22569624 3 131 [(3, 3), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (43, 1), (59, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_132 : ∃ m : ℕ, A225399 m = 132 := by
  refine certified_witness 423648224 5 132 [(3, 4), (5, 2), (7, 1), (11, 2), (13, 1), (19, 1), (23, 1), (37, 1), (47, 1), (331, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_133 : ∃ m : ℕ, A225399 m = 133 := by
  refine certified_witness 1051139375 4 133 [(3, 3), (5, 4), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (127, 1), (619, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_134 : ∃ m : ℕ, A225399 m = 134 := by
  refine certified_witness 5636030400 6 134 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (59, 1), (61, 1), (82421, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_135 : ∃ m : ℕ, A225399 m = 135 := by
  refine certified_witness 1479967775 5 135 [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1), (31, 1), (41, 1), (199, 1), (439, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_136 : ∃ m : ℕ, A225399 m = 136 := by
  refine certified_witness 436282560 6 136 [(3, 2), (5, 1), (7, 1), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (67, 1), (389, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_137 : ∃ m : ℕ, A225399 m = 137 := by
  refine certified_witness 83338199 3 137 [(3, 3), (5, 2), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (41, 1), (61, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_138 : ∃ m : ℕ, A225399 m = 138 := by
  refine certified_witness 26456189760 6 138 [(3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (19, 1), (23, 1), (41, 1), (43, 1), (71, 1), (241, 1), (877, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_139 : ∃ m : ℕ, A225399 m = 139 := by
  refine certified_witness 1026984959 10 139 [(3, 3), (5, 1), (7, 1), (11, 3), (13, 1), (17, 1), (19, 1), (23, 1), (61, 1), (139, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_140 : ∃ m : ℕ, A225399 m = 140 := by
  refine certified_witness 90666575 4 140 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (43, 1), (193, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_141 : ∃ m : ℕ, A225399 m = 141 := by
  refine certified_witness 982670975 7 141 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (233, 1), (523, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_142 : ∃ m : ℕ, A225399 m = 142 := by
  refine certified_witness 850326399 7 142 [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (16631, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_143 : ∃ m : ℕ, A225399 m = 143 := by
  refine certified_witness 828742095 4 143 [(3, 2), (5, 1), (7, 2), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (43, 1), (61, 1), (67, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_144 : ∃ m : ℕ, A225399 m = 144 := by
  refine certified_witness 1718679599 4 144 [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (43, 1), (23117, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_145 : ∃ m : ℕ, A225399 m = 145 := by
  refine certified_witness 906984000 6 145 [(3, 3), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (41, 1), (12491, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_146 : ∃ m : ℕ, A225399 m = 146 := by
  refine certified_witness 2791696599 3 146 [(3, 2), (5, 2), (7, 2), (11, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (47, 1), (157, 1), (163, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_147 : ∃ m : ℕ, A225399 m = 147 := by
  refine certified_witness 1249884999 3 147 [(3, 4), (5, 4), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (41, 1), (43, 1), (67, 1), (101, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_148 : ∃ m : ℕ, A225399 m = 148 := by
  refine certified_witness 1766749599 5 148 [(3, 2), (5, 2), (7, 1), (11, 1), (17, 1), (19, 1), (23, 1), (29, 1), (43, 1), (47, 1), (67, 1), (193, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_149 : ∃ m : ℕ, A225399 m = 149 := by
  refine certified_witness 1388685375 6 149 [(3, 2), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (41, 1), (107, 1), (821, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_150 : ∃ m : ℕ, A225399 m = 150 := by
  refine certified_witness 855556415 6 150 [(3, 2), (5, 1), (7, 2), (11, 1), (13, 2), (17, 1), (19, 1), (23, 1), (47, 1), (61, 1), (131, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_151 : ∃ m : ℕ, A225399 m = 151 := by
  refine certified_witness 2410943535 4 151 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (97, 1), (137, 1), (313, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_152 : ∃ m : ℕ, A225399 m = 152 := by
  refine certified_witness 59181759 6 152 [(3, 4), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1), (31, 1), (37, 1), (43, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_153 : ∃ m : ℕ, A225399 m = 153 := by
  refine certified_witness 1191309119 6 153 [(3, 4), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (41, 1), (59, 1), (73, 1), (137, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_154 : ∃ m : ℕ, A225399 m = 154 := by
  refine certified_witness 160558397999 4 154 [(3, 2), (5, 3), (7, 2), (11, 1), (13, 1), (17, 2), (19, 1), (23, 1), (67, 1), (151, 1), (347, 1), (461, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_155 : ∃ m : ℕ, A225399 m = 155 := by
  refine certified_witness 116977180319 5 155 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (41, 1), (47, 1), (71, 1), (127, 1), (163, 1), (1153, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_156 : ∃ m : ℕ, A225399 m = 156 := by
  refine certified_witness 39457257839 4 156 [(3, 4), (5, 1), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (31, 1), (53, 1), (79, 1), (149, 1), (499, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_157 : ∃ m : ℕ, A225399 m = 157 := by
  refine certified_witness 8031343320 3 157 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (103, 1), (157, 1), (433, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_158 : ∃ m : ℕ, A225399 m = 158 := by
  refine certified_witness 208464656399 4 158 [(3, 3), (5, 2), (7, 1), (11, 2), (13, 1), (17, 2), (19, 1), (23, 1), (59, 1), (101, 1), (277, 1), (1753, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_159 : ∃ m : ℕ, A225399 m = 159 := by
  refine certified_witness 151731740159 9 159 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (43, 1), (47, 1), (313, 1), (18719, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_160 : ∃ m : ℕ, A225399 m = 160 := by
  refine certified_witness 520524164160 6 160 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 2), (17, 1), (19, 1), (29, 1), (37, 1), (41, 1), (43, 1), (11831977, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_161 : ∃ m : ℕ, A225399 m = 161 := by
  refine certified_witness 236284448400 4 161 [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (37, 1), (397, 1), (699383, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_162 : ∃ m : ℕ, A225399 m = 162 := by
  refine certified_witness 107153046000 4 162 [(3, 2), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (71, 1), (89, 1), (313, 1), (1399, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_163 : ∃ m : ℕ, A225399 m = 163 := by
  refine certified_witness 47488601159 3 163 [(3, 3), (5, 1), (7, 1), (11, 1), (13, 2), (17, 1), (19, 1), (29, 1), (31, 1), (37, 1), (73, 1), (109, 1), (1877, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_164 : ∃ m : ℕ, A225399 m = 164 := by
  refine certified_witness 1261620360000 6 164 [(3, 4), (5, 4), (7, 1), (11, 1), (13, 1), (17, 1), (19, 2), (47, 1), (131, 1), (173, 1), (193, 1), (389, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_165 : ∃ m : ℕ, A225399 m = 165 := by
  refine certified_witness 482860778400 5 165 [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (47, 1), (563, 1), (810671, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_166 : ∃ m : ℕ, A225399 m = 166 := by
  refine certified_witness 401848967520 5 166 [(3, 2), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 2), (29, 1), (31, 1), (73, 1), (179, 1), (55813, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_167 : ∃ m : ℕ, A225399 m = 167 := by
  refine certified_witness 326889763200 7 167 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 2), (17902939, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_168 : ∃ m : ℕ, A225399 m = 168 := by
  refine certified_witness 227088061199 4 168 [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (31, 1), (41, 1), (53, 1), (223, 1), (101701, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_169 : ∃ m : ℕ, A225399 m = 169 := by
  refine certified_witness 243035432639 6 169 [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (41, 1), (59, 1), (67, 1), (359, 1), (4177, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_170 : ∃ m : ℕ, A225399 m = 170 := by
  refine certified_witness 101448547199 7 170 [(3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (83, 1), (1738651, 1)] (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_171 : ∃ m : ℕ, A225399 m = 171 := by
  refine certified_witness 1016323307999 5 171
    [(3, 3), (5, 3), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (67, 1), (79, 1), (34711681, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_172 : ∃ m : ℕ, A225399 m = 172 := by
  refine certified_witness 911199088800 5 172
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (67, 1), (89, 1), (23428357, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_173 : ∃ m : ℕ, A225399 m = 173 := by
  refine certified_witness 586637251199 7 173
    [(3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (41, 1), (197, 1), (2504503, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_174 : ∃ m : ℕ, A225399 m = 174 := by
  refine certified_witness 112090698720 5 174
    [(3, 3), (5, 1), (7, 3), (11, 1), (13, 1), (17, 2), (19, 1), (23, 2), (31, 1), (41, 1), (16061, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_175 : ∃ m : ℕ, A225399 m = 175 := by
  refine certified_witness 695069575199 5 175
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (61, 1), (139, 1), (11442793, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_176 : ∃ m : ℕ, A225399 m = 176 := by
  refine certified_witness 1986700716000 5 176
    [(3, 3), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (47, 1), (2473, 1), (1363933, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_177 : ∃ m : ℕ, A225399 m = 177 := by
  refine certified_witness 500266166400 7 177
    [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1), (31, 1), (37, 1), (67, 1), (79, 1), (522439, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_178 : ∃ m : ℕ, A225399 m = 178 := by
  refine certified_witness 155971015200 5 178
    [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (67, 1), (7543213, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_179 : ∃ m : ℕ, A225399 m = 179 := by
  refine certified_witness 133189056000 9 179
    [(3, 3), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (29, 1), (41, 1), (43, 1), (293, 1), (523, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_180 : ∃ m : ℕ, A225399 m = 180 := by
  refine certified_witness 4284363283200 8 180
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (47, 1), (2579, 1), (3801487, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_181 : ∃ m : ℕ, A225399 m = 181 := by
  refine certified_witness 1107977270400 7 181
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (53, 1), (557, 1), (2087809, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_182 : ∃ m : ℕ, A225399 m = 182 := by
  refine certified_witness 1069750281600 7 182
    [(3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1), (37, 1), (151, 1), (11263019, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_183 : ∃ m : ℕ, A225399 m = 183 := by
  refine certified_witness 59876696880 4 183
    [(3, 5), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (41, 1), (67, 1), (181, 1), (1609, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_184 : ∃ m : ℕ, A225399 m = 184 := by
  refine certified_witness 598693455359 9 184
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (41, 1), (43, 1), (59, 1), (509, 1), (13171, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_185 : ∃ m : ℕ, A225399 m = 185 := by
  refine certified_witness 1617607031039 8 185
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (107, 1), (307, 1), (270223, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_186 : ∃ m : ℕ, A225399 m = 186 := by
  refine certified_witness 553279446719 6 186
    [(3, 3), (5, 1), (7, 2), (11, 1), (13, 2), (17, 1), (19, 1), (29, 1), (37, 1), (59, 1), (73, 1), (260569, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_187 : ∃ m : ℕ, A225399 m = 187 := by
  refine certified_witness 86017932000 5 187
    [(3, 2), (5, 3), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (312937, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_188 : ∃ m : ℕ, A225399 m = 188 := by
  refine certified_witness 1396755359999 8 188
    [(3, 3), (5, 4), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (59, 1), (35492983, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_189 : ∃ m : ℕ, A225399 m = 189 := by
  refine certified_witness 1755206893439 7 189
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (47, 1), (61, 1), (127, 1), (1779571, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_190 : ∃ m : ℕ, A225399 m = 190 := by
  refine certified_witness 5799328254720 8 190
    [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (43, 1), (173, 1), (293, 1), (645583, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_191 : ∃ m : ℕ, A225399 m = 191 := by
  refine certified_witness 1000958999039 9 191
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (101, 1), (263, 1), (63977, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_192 : ∃ m : ℕ, A225399 m = 192 := by
  refine certified_witness 1004487644159 10 192
    [(3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (23, 1), (29, 1), (37, 1), (61, 1), (83, 1), (269, 1), (1823, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_193 : ∃ m : ℕ, A225399 m = 193 := by
  refine certified_witness 1793598206399 6 193
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (59, 1), (71, 1), (5417, 1), (11927, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_194 : ∃ m : ℕ, A225399 m = 194 := by
  refine certified_witness 2992732142399 6 194
    [(3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (59, 1), (227, 1), (22383433, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_195 : ∃ m : ℕ, A225399 m = 195 := by
  refine certified_witness 6056331240960 9 195
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (41, 1), (73, 1), (271, 1), (3033731, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_196 : ∃ m : ℕ, A225399 m = 196 := by
  refine certified_witness 30515284799 6 196
    [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (29, 1), (37, 1), (41, 1), (73, 1), (191, 1), (241, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_197 : ∃ m : ℕ, A225399 m = 197 := by
  refine certified_witness 706407942239 5 197
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (37, 1), (43, 1), (131, 1), (2569943, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_198 : ∃ m : ℕ, A225399 m = 198 := by
  refine certified_witness 2898245750399 7 198
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (19, 1), (23, 1), (31, 1), (37, 1), (47, 1), (53, 1), (269, 1), (289169, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_199 : ∃ m : ℕ, A225399 m = 199 := by
  refine certified_witness 9219982131360 5 199
    [(3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (41, 1), (33457, 1), (240259, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_200 : ∃ m : ℕ, A225399 m = 200 := by
  refine certified_witness 2203197796800 6 200
    [(3, 7), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (31, 1), (37, 1), (59, 1), (73, 1), (868487, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_201 : ∃ m : ℕ, A225399 m = 201 := by
  refine certified_witness 24635088878400 6 201
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (47, 1), (73, 1), (14747, 1), (1204409, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_202 : ∃ m : ℕ, A225399 m = 202 := by
  refine certified_witness 288778089599 7 202
    [(3, 5), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (41, 1), (53, 1), (948091, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_203 : ∃ m : ℕ, A225399 m = 203 := by
  refine certified_witness 4823346528000 8 203
    [(3, 4), (5, 3), (7, 1), (11, 2), (13, 3), (17, 1), (19, 1), (29, 1), (37, 1), (89, 1), (156371, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_204 : ∃ m : ℕ, A225399 m = 204 := by
  refine certified_witness 3163650890399 5 204
    [(3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (41, 1), (151, 1), (108221903, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_205 : ∃ m : ℕ, A225399 m = 205 := by
  refine certified_witness 2248776129600 6 205
    [(3, 3), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (18803, 1), (133033, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_206 : ∃ m : ℕ, A225399 m = 206 := by
  refine certified_witness 2577588773760 7 206
    [(3, 3), (5, 1), (7, 1), (11, 2), (13, 1), (19, 1), (23, 1), (29, 1), (31, 1), (37, 1), (73, 1), (109, 1), (301901, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_207 : ∃ m : ℕ, A225399 m = 207 := by
  refine certified_witness 2794557205439 6 207
    [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (41, 1), (71, 1), (79, 1), (4761629, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_208 : ∃ m : ℕ, A225399 m = 208 := by
  refine certified_witness 79965325440 7 208
    [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (47, 1), (59, 1), (67, 1), (73, 1), (1223, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_209 : ∃ m : ℕ, A225399 m = 209 := by
  refine certified_witness 12887347112639 6 209
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (47, 1), (73, 1), (89, 1), (103, 1), (2221259, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_210 : ∃ m : ℕ, A225399 m = 210 := by
  refine certified_witness 1199133936000 7 210
    [(3, 3), (5, 3), (7, 1), (11, 1), (13, 1), (17, 1), (23, 1), (29, 1), (31, 1), (47, 1), (59, 1), (3411389, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_211 : ∃ m : ℕ, A225399 m = 211 := by
  refine certified_witness 24340905388799 8 211
    [(3, 4), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (41, 1), (47, 1), (6701, 1), (1348511, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_212 : ∃ m : ℕ, A225399 m = 212 := by
  refine certified_witness 4890555109440 6 212
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (29, 1), (31, 1), (37, 1), (61, 1), (79, 1), (257, 1), (207833, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_213 : ∃ m : ℕ, A225399 m = 213 := by
  refine certified_witness 4208774169600 10 213
    [(3, 3), (5, 2), (7, 2), (11, 2), (13, 1), (17, 1), (19, 1), (23, 1), (71, 1), (79, 1), (163, 1), (48953, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_214 : ∃ m : ℕ, A225399 m = 214 := by
  refine certified_witness 7607660860799 7 214
    [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 2), (23, 1), (29, 1), (43, 1), (71, 1), (131, 1), (1226297, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_215 : ∃ m : ℕ, A225399 m = 215 := by
  refine certified_witness 4823461843199 8 215
    [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (103, 1), (4733, 1), (13877, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_216 : ∃ m : ℕ, A225399 m = 216 := by
  refine certified_witness 15923126419199 8 216
    [(3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (89, 1), (107, 1), (69141101, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_217 : ∃ m : ℕ, A225399 m = 217 := by
  refine certified_witness 3923951391359 7 217
    [(3, 2), (5, 1), (7, 3), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (43, 1), (59, 1), (67, 1), (1166453, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_218 : ∃ m : ℕ, A225399 m = 218 := by
  refine certified_witness 11014628985360 4 218
    [(3, 3), (5, 1), (7, 2), (11, 1), (13, 2), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (79, 1), (89, 1), (10291997, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_219 : ∃ m : ℕ, A225399 m = 219 := by
  refine certified_witness 14365114283519 9 219
    [(3, 5), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (37, 1), (59, 1), (61, 1), (71, 1), (4718083, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_220 : ∃ m : ℕ, A225399 m = 220 := by
  refine certified_witness 1765915351199 5 220
    [(3, 2), (5, 2), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (71, 1), (311, 1), (419147, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_221 : ∃ m : ℕ, A225399 m = 221 := by
  refine certified_witness 5097176884799 6 221
    [(3, 2), (5, 2), (7, 1), (11, 2), (13, 1), (17, 1), (19, 2), (31, 1), (37, 1), (47, 1), (61, 1), (89, 1), (91229, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_222 : ∃ m : ℕ, A225399 m = 222 := by
  refine certified_witness 22005530426879 9 222
    [(3, 3), (5, 1), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (47, 1), (59, 1), (67, 1), (83, 1), (101, 1), (604883, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_223 : ∃ m : ℕ, A225399 m = 223 := by
  refine certified_witness 35589326572800 8 223
    [(3, 3), (5, 2), (7, 3), (11, 1), (13, 2), (17, 1), (19, 1), (31, 1), (43, 1), (79, 1), (163, 1), (2073361, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_224 : ∃ m : ℕ, A225399 m = 224 := by
  refine certified_witness 2301688509120 6 224
    [(3, 4), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (43, 1), (73, 1), (131, 1), (329257, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_225 : ∃ m : ℕ, A225399 m = 225 := by
  refine certified_witness 3724796275199 9 225
    [(3, 4), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (37, 1), (41, 1), (71, 1), (97, 1), (103, 1), (38461, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_226 : ∃ m : ℕ, A225399 m = 226 := by
  refine certified_witness 19917731433600 7 226
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (31, 1), (37, 1), (89, 1), (401, 1), (15083557, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_227 : ∃ m : ℕ, A225399 m = 227 := by
  refine certified_witness 15789026373120 9 227
    [(3, 4), (5, 1), (7, 1), (11, 1), (13, 1), (19, 2), (23, 1), (29, 1), (31, 1), (43, 1), (47, 1), (61, 1), (1305151, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_228 : ∃ m : ℕ, A225399 m = 228 := by
  refine certified_witness 1690956146879 6 228
    [(3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (23, 1), (29, 1), (31, 1), (53, 1), (367, 1), (363569, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_229 : ∃ m : ℕ, A225399 m = 229 := by
  refine certified_witness 25499165852160 9 229
    [(3, 3), (5, 1), (7, 2), (11, 1), (13, 1), (17, 1), (19, 1), (29, 2), (37, 1), (43, 1), (47, 1), (163, 1), (405473, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem witness_230 : ∃ m : ℕ, A225399 m = 230 := by
  refine certified_witness 303848344799 5 230
    [(3, 3), (5, 2), (7, 1), (11, 1), (13, 2), (17, 1), (23, 1), (29, 1), (37, 1), (41, 1), (47, 1), (107, 1), (3797, 1)]
    (by decide +kernel) (by decide +kernel) ?_ ?_
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  · decide +kernel

/-- Every count from 101 through 230 is realized. -/
theorem checked_counts (n : ℕ) (lower : 100 < n) (upper : n ≤ 230) :
    ∃ m : ℕ, A225399 m = n := by
  interval_cases n
  · exact witness_101
  · exact witness_102
  · exact witness_103
  · exact witness_104
  · exact witness_105
  · exact witness_106
  · exact witness_107
  · exact witness_108
  · exact witness_109
  · exact witness_110
  · exact witness_111
  · exact witness_112
  · exact witness_113
  · exact witness_114
  · exact witness_115
  · exact witness_116
  · exact witness_117
  · exact witness_118
  · exact witness_119
  · exact witness_120
  · exact witness_121
  · exact witness_122
  · exact witness_123
  · exact witness_124
  · exact witness_125
  · exact witness_126
  · exact witness_127
  · exact witness_128
  · exact witness_129
  · exact witness_130
  · exact witness_131
  · exact witness_132
  · exact witness_133
  · exact witness_134
  · exact witness_135
  · exact witness_136
  · exact witness_137
  · exact witness_138
  · exact witness_139
  · exact witness_140
  · exact witness_141
  · exact witness_142
  · exact witness_143
  · exact witness_144
  · exact witness_145
  · exact witness_146
  · exact witness_147
  · exact witness_148
  · exact witness_149
  · exact witness_150
  · exact witness_151
  · exact witness_152
  · exact witness_153
  · exact witness_154
  · exact witness_155
  · exact witness_156
  · exact witness_157
  · exact witness_158
  · exact witness_159
  · exact witness_160
  · exact witness_161
  · exact witness_162
  · exact witness_163
  · exact witness_164
  · exact witness_165
  · exact witness_166
  · exact witness_167
  · exact witness_168
  · exact witness_169
  · exact witness_170
  · exact witness_171
  · exact witness_172
  · exact witness_173
  · exact witness_174
  · exact witness_175
  · exact witness_176
  · exact witness_177
  · exact witness_178
  · exact witness_179
  · exact witness_180
  · exact witness_181
  · exact witness_182
  · exact witness_183
  · exact witness_184
  · exact witness_185
  · exact witness_186
  · exact witness_187
  · exact witness_188
  · exact witness_189
  · exact witness_190
  · exact witness_191
  · exact witness_192
  · exact witness_193
  · exact witness_194
  · exact witness_195
  · exact witness_196
  · exact witness_197
  · exact witness_198
  · exact witness_199
  · exact witness_200
  · exact witness_201
  · exact witness_202
  · exact witness_203
  · exact witness_204
  · exact witness_205
  · exact witness_206
  · exact witness_207
  · exact witness_208
  · exact witness_209
  · exact witness_210
  · exact witness_211
  · exact witness_212
  · exact witness_213
  · exact witness_214
  · exact witness_215
  · exact witness_216
  · exact witness_217
  · exact witness_218
  · exact witness_219
  · exact witness_220
  · exact witness_221
  · exact witness_222
  · exact witness_223
  · exact witness_224
  · exact witness_225
  · exact witness_226
  · exact witness_227
  · exact witness_228
  · exact witness_229
  · exact witness_230

/-- The remaining even divisor counts. -/
def H1 : Prop := ∀ n : ℕ, 230 < n → Even n → ∃ m : ℕ, A225399 m = n

/-- The remaining odd divisor counts. -/
def H2 : Prop := ∀ n : ℕ, 230 < n → Odd n → ∃ m : ℕ, A225399 m = n

theorem main : H1 → H2 → OMA.R_oeis_a225400_R1.H2 := by
  intro evenTail oddTail n lower
  by_cases upper : n ≤ 230
  · exact checked_counts n lower upper
  · rcases Nat.even_or_odd n with he | ho
    · exact evenTail n (by omega) he
    · exact oddTail n (by omega) ho

end OMA.R_oeis_a225400_R1_H2_R1
