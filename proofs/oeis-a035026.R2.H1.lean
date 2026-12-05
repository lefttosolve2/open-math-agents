import OMAReductions.R_oeis_a035026_R2
import Mathlib.Data.Nat.Bitwise

/-! Exact ordered prime-pair counts for the finite initial interval. -/

open OMA.S_oeis_a035026


private def primeMask : ℕ := 1360396709629698212581594767974700056400491703929229463506337903156318350359851358603629722219335255553890917179062524696240929870330986382455983385020642768587347051845355496420307685719391598740463239251581515774735157478399074962378414221254602604809196179277244169127525629985231081713895503177900


set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_0 : ∀ i : Fin 50, primeMask.testBit (50*0+i.val) =
    decide (50*0+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_1 : ∀ i : Fin 50, primeMask.testBit (50*1+i.val) =
    decide (50*1+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_2 : ∀ i : Fin 50, primeMask.testBit (50*2+i.val) =
    decide (50*2+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_3 : ∀ i : Fin 50, primeMask.testBit (50*3+i.val) =
    decide (50*3+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_4 : ∀ i : Fin 50, primeMask.testBit (50*4+i.val) =
    decide (50*4+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_5 : ∀ i : Fin 50, primeMask.testBit (50*5+i.val) =
    decide (50*5+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_6 : ∀ i : Fin 50, primeMask.testBit (50*6+i.val) =
    decide (50*6+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_7 : ∀ i : Fin 50, primeMask.testBit (50*7+i.val) =
    decide (50*7+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_8 : ∀ i : Fin 50, primeMask.testBit (50*8+i.val) =
    decide (50*8+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_9 : ∀ i : Fin 50, primeMask.testBit (50*9+i.val) =
    decide (50*9+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_10 : ∀ i : Fin 50, primeMask.testBit (50*10+i.val) =
    decide (50*10+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_11 : ∀ i : Fin 50, primeMask.testBit (50*11+i.val) =
    decide (50*11+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_12 : ∀ i : Fin 50, primeMask.testBit (50*12+i.val) =
    decide (50*12+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_13 : ∀ i : Fin 50, primeMask.testBit (50*13+i.val) =
    decide (50*13+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_14 : ∀ i : Fin 50, primeMask.testBit (50*14+i.val) =
    decide (50*14+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_15 : ∀ i : Fin 50, primeMask.testBit (50*15+i.val) =
    decide (50*15+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_16 : ∀ i : Fin 50, primeMask.testBit (50*16+i.val) =
    decide (50*16+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_17 : ∀ i : Fin 50, primeMask.testBit (50*17+i.val) =
    decide (50*17+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_18 : ∀ i : Fin 50, primeMask.testBit (50*18+i.val) =
    decide (50*18+i.val).Prime := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem prime_chunk_19 : ∀ i : Fin 50, primeMask.testBit (50*19+i.val) =
    decide (50*19+i.val).Prime := by
  decide +kernel

private theorem prime_mask_block (k : ℕ) (hk : k < 20) (i : Fin 50) :
    primeMask.testBit (50*k+i.val) = decide (50*k+i.val).Prime := by
  interval_cases k
  · exact prime_chunk_0 i
  · exact prime_chunk_1 i
  · exact prime_chunk_2 i
  · exact prime_chunk_3 i
  · exact prime_chunk_4 i
  · exact prime_chunk_5 i
  · exact prime_chunk_6 i
  · exact prime_chunk_7 i
  · exact prime_chunk_8 i
  · exact prime_chunk_9 i
  · exact prime_chunk_10 i
  · exact prime_chunk_11 i
  · exact prime_chunk_12 i
  · exact prime_chunk_13 i
  · exact prime_chunk_14 i
  · exact prime_chunk_15 i
  · exact prime_chunk_16 i
  · exact prime_chunk_17 i
  · exact prime_chunk_18 i
  · exact prime_chunk_19 i

private theorem prime_mask_correct (n : ℕ) (hn : n < 1000) :
    primeMask.testBit n = decide n.Prime := by
  have h := prime_mask_block (n/50) (by omega) ⟨n%50,by omega⟩
  exact (Nat.div_add_mod n 50) ▸ h

private def primes : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71,
    73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173,
    179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281,
    283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409,
    419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541,
    547, 557, 563, 569, 571, 577, 587, 593, 599, 601, 607, 613, 617, 619, 631, 641, 643, 647, 653, 659,
    661, 673, 677, 683, 691, 701, 709, 719, 727, 733, 739, 743, 751, 757, 761, 769, 773, 787, 797, 809,
    811, 821, 823, 827, 829, 839, 853, 857, 859, 863, 877, 881, 883, 887, 907, 911, 919, 929, 937, 941,
    947, 953, 967, 971, 977, 983, 991, 997]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem complete_sieve :
    (List.range 1000).filter primeMask.testBit = primes := by
  decide +kernel

private theorem primes_nodup : primes.Nodup := by
  rw [← complete_sieve]
  exact List.nodup_range.filter _

private def filterTerm (n i : ℕ) : Bool :=
  decide (i < 2*n) && primeMask.testBit (2*n-i)

private def countFast (n : ℕ) : ℕ := primes.countP (filterTerm n)

private theorem count_eq {n : ℕ} (hn : n < 500) : a n = countFast n := by
  have hlist : ((Finset.Ico 1 (2*n)).filter fun i => i.Prime ∧ (2 * n - i).Prime) =
      (primes.filter (filterTerm n)).toFinset := by
    ext i
    rw [Finset.mem_filter, Finset.mem_Ico, List.mem_toFinset, List.mem_filter, ← complete_sieve,
      List.mem_filter, List.mem_range]
    simp only [filterTerm, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨hi1,hi2⟩, hpi,hpq⟩
      have hh1 : i < 1000 := by omega
      have hh2 : 2*n-i < 1000 := by omega
      exact ⟨⟨hh1, by rw [prime_mask_correct i hh1]; simp [hpi]⟩,
        hi2, by rw [prime_mask_correct (2*n-i) hh2]; simp [hpq]⟩
    · rintro ⟨⟨hh1, hpi⟩, hi, hpq⟩
      have hh2 : 2*n-i < 1000 := by omega
      rw [prime_mask_correct i hh1, decide_eq_true_eq] at hpi
      rw [prime_mask_correct (2*n-i) hh2, decide_eq_true_eq] at hpq
      exact ⟨⟨hpi.pos, hi⟩, hpi, hpq⟩
  rw [a, hlist, countFast, List.countP_eq_length_filter,
    List.toFinset_card_of_nodup (primes_nodup.filter _)]

private def entries : Array ℕ :=
  #[0, 0, 1, 1, 2, 3, 2, 3, 4, 4, 4, 5, 6, 5, 4, 6, 4, 7, 8, 3,
    6, 8, 6, 7, 10, 8, 6, 10, 6, 7, 12, 5, 10, 12, 4, 10, 12, 9, 10, 14,
    8, 9, 16, 9, 8, 18, 8, 9, 14, 6, 12, 16, 10, 11, 16, 12, 14, 20, 12, 11,
    24, 7, 10, 20, 6, 14, 18, 11, 10, 16, 14, 15, 22, 11, 10, 24, 8, 16, 22, 9,
    16, 20, 10, 11, 26, 18, 12, 22, 14, 13, 28, 12, 16, 26, 10, 16, 22, 13, 18, 26,
    16, 17, 28, 13, 14, 38, 12, 15, 26, 13, 18, 22, 14, 13, 24, 18, 14, 30, 18, 18,
    36, 16, 18, 32, 12, 18, 32, 17, 16, 28, 20, 17, 32, 16, 18, 38, 14, 21, 32, 13,
    28, 32, 16, 24, 34, 20, 16, 38, 16, 21, 42, 17, 20, 30, 16, 24, 34, 17, 20, 30,
    22, 22, 40, 13, 20, 48, 12, 21, 38, 18, 26, 34, 20, 17, 32, 26, 20, 40, 18, 19,
    44, 15, 28, 36, 16, 28, 36, 20, 22, 44, 26, 19, 38, 23, 18, 54, 22, 21, 42, 13,
    28, 34, 22, 26, 40, 26, 22, 42, 20, 22, 60, 21, 24, 42, 18, 28, 38, 26, 22, 42,
    28, 26, 42, 23, 26, 54, 24, 23, 48, 17, 32, 56, 24, 25, 48, 30, 26, 46, 28, 21,
    58, 21, 28, 46, 18, 38, 44, 26, 26, 46, 26, 29, 54, 30, 28, 64, 22, 27, 46, 22,
    34, 48, 22, 29, 50, 28, 34, 44, 26, 27, 60, 19, 26, 60, 22, 38, 46, 21, 22, 46,
    36, 27, 48, 25, 26, 62, 22, 32, 52, 24, 38, 50, 24, 25, 58, 32, 30, 54, 24, 30,
    64, 24, 28, 54, 26, 40, 52, 29, 38, 52, 36, 33, 62, 23, 32, 82, 20, 27, 56, 30,
    36, 50, 34, 32, 54, 42, 30, 58, 26, 38, 82, 27, 32, 62, 22, 42, 66, 29, 34, 56,
    42, 32, 60, 32, 32, 78, 22, 37, 60, 27, 48, 62, 36, 37, 48, 32, 34, 74, 28, 29,
    78, 28, 30, 62, 30, 42, 62, 29, 38, 58, 36, 38, 62, 35, 38, 78, 28, 34, 70, 29,
    42, 60, 34, 33, 62, 52, 36, 64, 32, 29, 88, 28, 36, 60, 30, 44, 68, 33, 28, 76,
    42, 31, 64, 32, 28, 78, 36, 40, 68, 33, 40, 58, 32, 42, 68, 44, 44, 66, 36, 33,
    102, 35, 34, 64, 30, 50, 62, 40, 38, 78, 36, 33, 66, 33, 42, 92, 36, 38, 72, 27,
    50, 78, 42, 35, 74, 46, 38, 68, 40, 37, 96, 30, 34, 68, 30, 62, 62, 39, 36, 70,
    46, 39, 94, 35, 36, 86, 34, 39, 72, 36, 48, 68, 36, 40, 66, 50, 46, 74, 38, 43,
    90, 32, 36, 90, 34, 54, 64, 33, 38, 70, 52, 33, 78, 40, 46, 104, 26, 50, 74, 33]

private def tabulated (n : ℕ) : ℕ := entries[n]?.getD 0

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_0 :
    ∀ i : Fin 20, countFast (20*0+i.val) = tabulated (20*0+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_1 :
    ∀ i : Fin 20, countFast (20*1+i.val) = tabulated (20*1+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_2 :
    ∀ i : Fin 20, countFast (20*2+i.val) = tabulated (20*2+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_3 :
    ∀ i : Fin 20, countFast (20*3+i.val) = tabulated (20*3+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_4 :
    ∀ i : Fin 20, countFast (20*4+i.val) = tabulated (20*4+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_5 :
    ∀ i : Fin 20, countFast (20*5+i.val) = tabulated (20*5+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_6 :
    ∀ i : Fin 20, countFast (20*6+i.val) = tabulated (20*6+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_7 :
    ∀ i : Fin 20, countFast (20*7+i.val) = tabulated (20*7+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_8 :
    ∀ i : Fin 20, countFast (20*8+i.val) = tabulated (20*8+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_9 :
    ∀ i : Fin 20, countFast (20*9+i.val) = tabulated (20*9+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_10 :
    ∀ i : Fin 20, countFast (20*10+i.val) = tabulated (20*10+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_11 :
    ∀ i : Fin 20, countFast (20*11+i.val) = tabulated (20*11+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_12 :
    ∀ i : Fin 20, countFast (20*12+i.val) = tabulated (20*12+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_13 :
    ∀ i : Fin 20, countFast (20*13+i.val) = tabulated (20*13+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_14 :
    ∀ i : Fin 20, countFast (20*14+i.val) = tabulated (20*14+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_15 :
    ∀ i : Fin 20, countFast (20*15+i.val) = tabulated (20*15+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_16 :
    ∀ i : Fin 20, countFast (20*16+i.val) = tabulated (20*16+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_17 :
    ∀ i : Fin 20, countFast (20*17+i.val) = tabulated (20*17+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_18 :
    ∀ i : Fin 20, countFast (20*18+i.val) = tabulated (20*18+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_19 :
    ∀ i : Fin 20, countFast (20*19+i.val) = tabulated (20*19+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_20 :
    ∀ i : Fin 20, countFast (20*20+i.val) = tabulated (20*20+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_21 :
    ∀ i : Fin 20, countFast (20*21+i.val) = tabulated (20*21+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_22 :
    ∀ i : Fin 20, countFast (20*22+i.val) = tabulated (20*22+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_23 :
    ∀ i : Fin 20, countFast (20*23+i.val) = tabulated (20*23+i.val) := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 0 in
private theorem count_chunk_24 :
    ∀ i : Fin 20, countFast (20*24+i.val) = tabulated (20*24+i.val) := by
  decide +kernel

private theorem count_block (k : ℕ) (hk : k < 25) (i : Fin 20) :
    countFast (20*k+i.val) = tabulated (20*k+i.val) := by
  interval_cases k
  · exact count_chunk_0 i
  · exact count_chunk_1 i
  · exact count_chunk_2 i
  · exact count_chunk_3 i
  · exact count_chunk_4 i
  · exact count_chunk_5 i
  · exact count_chunk_6 i
  · exact count_chunk_7 i
  · exact count_chunk_8 i
  · exact count_chunk_9 i
  · exact count_chunk_10 i
  · exact count_chunk_11 i
  · exact count_chunk_12 i
  · exact count_chunk_13 i
  · exact count_chunk_14 i
  · exact count_chunk_15 i
  · exact count_chunk_16 i
  · exact count_chunk_17 i
  · exact count_chunk_18 i
  · exact count_chunk_19 i
  · exact count_chunk_20 i
  · exact count_chunk_21 i
  · exact count_chunk_22 i
  · exact count_chunk_23 i
  · exact count_chunk_24 i

private theorem count_tabulated (n : ℕ) (hn : n < 497) : a n = tabulated n := by
  have h := count_block (n/20) (by omega) ⟨n%20,by omega⟩
  exact (count_eq (by omega)).trans ((Nat.div_add_mod n 20) ▸ h)

private def fiber (i : ℕ) (f : ℕ → ℕ) : Finset ℕ :=
  (Finset.Ico 1 497).filter (fun n => f n = i)

private theorem fibers (i : ℕ) : fiber i a = fiber i tabulated := by
  ext n
  simp only [fiber, Finset.mem_filter]
  constructor <;> rintro ⟨h, h'⟩ <;> refine ⟨h, ?_⟩
  · exact (count_tabulated n (Finset.mem_Ico.mp h).2).symm.trans h'
  · exact (count_tabulated n (Finset.mem_Ico.mp h).2).trans h'

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tabulated_last :
    ∀ i : Fin lastIndices.length,
      lastIndices[i] ∈ fiber i.val tabulated ∧
      ∀ n ∈ fiber i.val tabulated, n ≤ lastIndices[i] := by
  decide +kernel

set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
private theorem tabulated_counts :
    ∀ i : Fin counts.length, (fiber i.val tabulated).card = counts[i] := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a035026_R2.H1 := by
  constructor
  · intro i
    change lastIndices[i] ∈ fiber i.val a ∧ ∀ n ∈ fiber i.val a, n ≤ lastIndices[i]
    rw [fibers]
    exact tabulated_last i
  · intro i
    change (fiber i.val a).card = counts[i]
    rw [fibers]
    exact tabulated_counts i
