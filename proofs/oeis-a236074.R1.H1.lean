import OMAReductions.R_oeis_a236074_R1

-- Credit: @Lootheo
-- Explicit witnesses for the finite range 117,...,1000.
-- All arithmetic and table checks use Lean kernel evaluation.

namespace TotientCertificate
open OMA.S_oeis_a236074

private def good (q : ℕ) : Prop := q.Prime ∧
  (pr (2*q) - 2*pr q).Prime ∧ (pr q - 2*pr ((q-1)/2)).Prime

private theorem count_fast (n : ℕ) : Nat.count Nat.Prime n =
    Nat.count (fun t => 2 ≤ t ∧ t.minFac = t) n := by
  have he : Nat.Prime = (fun t => 2 ≤ t ∧ t.minFac = t) :=
    funext fun t => propext Nat.prime_def_minFac
  simp only [he]

private theorem index_14 : pr 14 = 43 := by
  change Nat.nth Nat.Prime (14-1) = 43
  have hc : Nat.count Nat.Prime 43 = 14-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_29 : pr 29 = 109 := by
  change Nat.nth Nat.Prime (29-1) = 109
  have hc : Nat.count Nat.Prime 109 = 29-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_39 : pr 39 = 167 := by
  change Nat.nth Nat.Prime (39-1) = 167
  have hc : Nat.count Nat.Prime 167 = 39-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_50 : pr 50 = 229 := by
  change Nat.nth Nat.Prime (50-1) = 229
  have hc : Nat.count Nat.Prime 229 = 50-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_51 : pr 51 = 233 := by
  change Nat.nth Nat.Prime (51-1) = 233
  have hc : Nat.count Nat.Prime 233 = 51-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_54 : pr 54 = 251 := by
  change Nat.nth Nat.Prime (54-1) = 251
  have hc : Nat.count Nat.Prime 251 = 54-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_58 : pr 58 = 271 := by
  change Nat.nth Nat.Prime (58-1) = 271
  have hc : Nat.count Nat.Prime 271 = 58-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_79 : pr 79 = 401 := by
  change Nat.nth Nat.Prime (79-1) = 401
  have hc : Nat.count Nat.Prime 401 = 79-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_101 : pr 101 = 547 := by
  change Nat.nth Nat.Prime (101-1) = 547
  have hc : Nat.count Nat.Prime 547 = 101-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_103 : pr 103 = 563 := by
  change Nat.nth Nat.Prime (103-1) = 563
  have hc : Nat.count Nat.Prime 563 = 103-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_109 : pr 109 = 599 := by
  change Nat.nth Nat.Prime (109-1) = 599
  have hc : Nat.count Nat.Prime 599 = 109-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_158 : pr 158 = 929 := by
  change Nat.nth Nat.Prime (158-1) = 929
  have hc : Nat.count Nat.Prime 929 = 158-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_202 : pr 202 = 1231 := by
  change Nat.nth Nat.Prime (202-1) = 1231
  have hc : Nat.count Nat.Prime 1231 = 202-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_206 : pr 206 = 1277 := by
  change Nat.nth Nat.Prime (206-1) = 1277
  have hc : Nat.count Nat.Prime 1277 = 206-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem index_218 : pr 218 = 1361 := by
  change Nat.nth Nat.Prime (218-1) = 1361
  have hc : Nat.count Nat.Prime 1361 = 218-1 := by
    rw [count_fast]
    decide +kernel
  rw [← hc]
  exact Nat.nth_count (by norm_num)

private theorem good_29 : good 29 := by
  unfold good
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  rw [index_29, index_58, index_14]
  norm_num

private theorem good_79 : good 79 := by
  unfold good
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  rw [index_79, index_158, index_39]
  norm_num

private theorem good_101 : good 101 := by
  unfold good
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  rw [index_101, index_202, index_50]
  norm_num

private theorem good_103 : good 103 := by
  unfold good
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  rw [index_103, index_206, index_51]
  norm_num

private theorem good_109 : good 109 := by
  unfold good
  norm_num only [Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv]
  rw [index_109, index_218, index_54]
  norm_num

private theorem good_mem {q : ℕ} (hq : q ∈ ([29,79,101,103,109] : List ℕ)) : good q := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl | rfl
  · exact good_29
  · exact good_79
  · exact good_101
  · exact good_103
  · exact good_109

private theorem positive_of_witness (n k : ℕ) (hk : 0 < k) (hkn : k < n)
    (hdiv : 6 ∣ Nat.totient (n-k)) (hq : p n k ∈ ([29,79,101,103,109] : List ℕ)) :
    0 < a n := by
  have hfinite : Set.Finite {t : ℕ | P n t} :=
    (Set.finite_Iio n).subset (fun t ht => ht.2.1)
  apply Set.ncard_pos hfinite |>.mpr
  exact ⟨k, hk, hkn, hdiv, good_mem hq⟩

private def witnesses : List ℕ :=
  [39, 19, 35, 11, 48, 46, 26, 52, 28, 27, 32, 17, 25, 25, 22, 13, 36, 17, 40, 52, 23, 33, 42, 21, 19, 52, 19, 11, 26, 56, 28, 44, 23, 72, 27, 17, 54, 46, 22, 44, 40, 15, 16, 3, 4, 38, 6, 1, 2, 13, 24, 7, 17, 9, 16, 3, 4, 21, 6, 54, 33, 32, 18, 32, 25, 11, 48, 32, 30, 34, 73, 40, 33, 5, 16, 38, 8, 48, 10, 48, 12, 15, 16, 11, 33, 59, 20, 159, 19, 50, 13, 7, 95, 9, 22, 44, 27, 7, 14, 9, 19, 50, 18, 26, 13, 28, 28, 5, 18, 93, 8, 152, 10, 36, 12, 61, 17, 26, 25, 28, 13, 48, 17, 3, 4, 60, 6, 1, 2, 15, 16, 32, 24, 26, 13, 28, 190, 32, 24, 34, 67, 182, 15, 16, 30, 34, 15, 16, 136, 28, 115, 20, 17, 48, 234, 24, 13, 30, 7, 48, 9, 5, 61, 42, 8, 14, 10, 32, 12, 18, 17, 22, 67, 5, 228, 40, 8, 60, 10, 36, 5, 142, 170, 8, 5, 10, 59, 8, 89, 10, 59, 12, 5, 24, 82, 8, 104, 10, 94, 12, 3, 4, 3, 4, 104, 6, 8, 16, 10, 16, 1, 2, 7, 20, 9, 24, 21, 24, 11, 14, 67, 26, 110, 18, 3, 4, 77, 6, 59, 22, 130, 36, 13, 134, 204, 142, 11, 42, 87, 134, 21, 57, 93, 23, 132, 26, 122, 22, 15, 16, 53, 134, 5, 20, 123, 8, 13, 10, 5, 12, 76, 8, 85, 10, 15, 12, 46, 105, 5, 20, 15, 8, 11, 10, 53, 12, 44, 43, 136, 24, 68, 49, 50, 22, 77, 30, 13, 47, 32, 69, 34, 164, 7, 13, 9, 16, 40, 336, 66, 14, 93, 28, 77, 18, 7, 19, 9, 37, 28, 30, 62, 14, 92, 27, 22, 18, 13, 27, 47, 15, 5, 25, 42, 8, 21, 10, 5, 12, 24, 8, 14, 10, 5, 12, 18, 8, 156, 10, 59, 12, 44, 21, 180, 3, 5, 42, 6, 8, 15, 10, 105, 12, 92, 20, 93, 164, 5, 24, 104, 8, 3, 4, 42, 6, 54, 20, 65, 118, 49, 24, 1, 2, 16, 9, 68, 30, 20, 19, 14, 154, 24, 57, 18, 122, 87, 27, 30, 63, 36, 144, 126, 53, 5, 94, 42, 8, 16, 10, 74, 12, 20, 7, 81, 9, 24, 86, 47, 35, 14, 11, 30, 39, 18, 112, 165, 154, 75, 45, 62, 94, 22, 104, 105, 82, 52, 94, 49, 152, 5, 88, 90, 8, 81, 10, 5, 12, 124, 8, 16, 10, 61, 12, 14, 33, 43, 19, 18, 33, 52, 33, 47, 19, 30, 27, 63, 210, 84, 140, 5, 27, 44, 8, 90, 10, 38, 12, 70, 76, 72, 31, 38, 174, 12, 132, 78, 98, 34, 162, 73, 160, 54, 180, 40, 162, 62, 35, 54, 86, 51, 39, 47, 150, 204, 13, 22, 45, 91, 94, 31, 13, 62, 21, 52, 64, 81, 68, 26, 21, 28, 15, 81, 210, 26, 98, 28, 23, 29, 13, 5, 80, 70, 8, 31, 10, 12, 12, 100, 210, 42, 19, 26, 15, 16, 96, 81, 96, 20, 15, 16, 102, 24, 102, 20, 128, 53, 58, 24, 7, 38, 9, 32, 23, 30, 19, 14, 7, 99, 5, 18, 74, 8, 27, 10, 190, 12, 55, 18, 5, 48, 29, 35, 130, 38, 3, 4, 41, 6, 19, 60, 122, 23, 104, 105, 37, 62, 27, 49, 52, 54, 94, 68, 56, 43, 92, 23, 19, 38, 156, 49, 114, 210, 94, 47, 27, 126, 64, 25, 72, 30, 68, 43, 126, 54, 78, 33, 162, 49, 46, 47, 84, 74, 80, 52, 58, 43, 44, 19, 112, 43, 98, 54, 7, 99, 9, 27, 86, 120, 96, 14, 138, 46, 23, 18, 102, 31, 38, 17, 66, 41, 94, 47, 210, 85, 86, 31, 122, 50, 180, 82, 128, 23, 32, 55, 34, 46, 98, 53, 7, 38, 9, 85, 86, 66, 62, 14, 62, 53, 48, 18, 98, 50, 57, 37, 46, 54, 62, 110, 210, 49, 60, 13, 94, 13, 222, 37, 88, 37, 94, 21, 140, 21, 13, 57, 26, 59, 26, 40, 28, 19, 7, 47, 9, 11, 36, 57, 36, 14, 106, 11, 42, 18, 42, 63, 22, 27, 86, 42, 38, 44, 22, 49, 74, 36, 76, 25, 38, 43, 98, 19, 7, 15, 16, 15, 16, 30, 7, 27, 9, 16, 24, 18, 24, 14, 44, 40, 30, 7, 30, 9, 50, 41, 5, 7, 14, 9, 108, 23, 18, 51, 14, 13, 114, 57, 18, 55, 38, 51, 33, 21, 86, 5, 64, 24, 8, 29, 10, 31, 12, 44, 38, 31, 54, 41, 36, 50, 86, 22, 68, 81, 42, 3, 4, 3, 4, 37, 6, 26, 58, 28, 62, 1, 2, 53, 96, 57, 134, 36, 94, 29, 102, 34, 62, 57, 25, 31, 96, 31, 116, 63, 110, 63, 102, 31, 62, 13, 7, 39, 9, 39, 74, 99, 76, 14, 76, 15, 16, 18, 26, 50, 20, 31, 52, 7, 24, 9, 62, 58, 36, 37, 14, 27, 110, 10, 18, 12, 106, 14, 70, 61, 70, 18, 38, 25, 108, 29, 78, 93, 78, 7, 114, 9, 62, 99, 25]

private def rowValid (i : ℕ) : Prop :=
    let n := i + 117
    let k := witnesses[i]!
    0 < k ∧ k < n ∧ 6 ∣ Nat.totient (n-k) ∧
      p n k ∈ ([29,79,101,103,109] : List ℕ)

private theorem block_0 : ∀ i : Fin 32, rowValid (i.val + 0) := by
  unfold rowValid
  decide +kernel

private theorem block_1 : ∀ i : Fin 32, rowValid (i.val + 32) := by
  unfold rowValid
  decide +kernel

private theorem block_2 : ∀ i : Fin 32, rowValid (i.val + 64) := by
  unfold rowValid
  decide +kernel

private theorem block_3 : ∀ i : Fin 32, rowValid (i.val + 96) := by
  unfold rowValid
  decide +kernel

private theorem block_4 : ∀ i : Fin 32, rowValid (i.val + 128) := by
  unfold rowValid
  decide +kernel

private theorem block_5 : ∀ i : Fin 32, rowValid (i.val + 160) := by
  unfold rowValid
  decide +kernel

private theorem block_6 : ∀ i : Fin 32, rowValid (i.val + 192) := by
  unfold rowValid
  decide +kernel

private theorem block_7 : ∀ i : Fin 32, rowValid (i.val + 224) := by
  unfold rowValid
  decide +kernel

private theorem block_8 : ∀ i : Fin 32, rowValid (i.val + 256) := by
  unfold rowValid
  decide +kernel

private theorem block_9 : ∀ i : Fin 32, rowValid (i.val + 288) := by
  unfold rowValid
  decide +kernel

private theorem block_10 : ∀ i : Fin 32, rowValid (i.val + 320) := by
  unfold rowValid
  decide +kernel

private theorem block_11 : ∀ i : Fin 32, rowValid (i.val + 352) := by
  unfold rowValid
  decide +kernel

private theorem block_12 : ∀ i : Fin 32, rowValid (i.val + 384) := by
  unfold rowValid
  decide +kernel

private theorem block_13 : ∀ i : Fin 32, rowValid (i.val + 416) := by
  unfold rowValid
  decide +kernel

private theorem block_14 : ∀ i : Fin 32, rowValid (i.val + 448) := by
  unfold rowValid
  decide +kernel

private theorem block_15 : ∀ i : Fin 32, rowValid (i.val + 480) := by
  unfold rowValid
  decide +kernel

private theorem block_16 : ∀ i : Fin 32, rowValid (i.val + 512) := by
  unfold rowValid
  decide +kernel

private theorem block_17 : ∀ i : Fin 32, rowValid (i.val + 544) := by
  unfold rowValid
  decide +kernel

private theorem block_18 : ∀ i : Fin 32, rowValid (i.val + 576) := by
  unfold rowValid
  decide +kernel

private theorem block_19 : ∀ i : Fin 32, rowValid (i.val + 608) := by
  unfold rowValid
  decide +kernel

private theorem block_20 : ∀ i : Fin 32, rowValid (i.val + 640) := by
  unfold rowValid
  decide +kernel

private theorem block_21 : ∀ i : Fin 32, rowValid (i.val + 672) := by
  unfold rowValid
  decide +kernel

private theorem block_22 : ∀ i : Fin 32, rowValid (i.val + 704) := by
  unfold rowValid
  decide +kernel

private theorem block_23 : ∀ i : Fin 32, rowValid (i.val + 736) := by
  unfold rowValid
  decide +kernel

private theorem block_24 : ∀ i : Fin 32, rowValid (i.val + 768) := by
  unfold rowValid
  decide +kernel

private theorem block_25 : ∀ i : Fin 32, rowValid (i.val + 800) := by
  unfold rowValid
  decide +kernel

private theorem block_26 : ∀ i : Fin 32, rowValid (i.val + 832) := by
  unfold rowValid
  decide +kernel

private theorem block_27 : ∀ i : Fin 20, rowValid (i.val + 864) := by
  unfold rowValid
  decide +kernel

private theorem checked (i : Fin 884) : rowValid i.val := by
  have hi := i.isLt
  have hb : i.val / 32 ≤ 27 := by omega
  interval_cases he : i.val / 32
  · have h := block_0 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 0 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_1 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 32 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_2 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 64 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_3 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 96 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_4 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 128 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_5 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 160 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_6 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 192 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_7 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 224 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_8 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 256 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_9 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 288 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_10 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 320 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_11 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 352 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_12 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 384 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_13 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 416 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_14 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 448 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_15 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 480 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_16 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 512 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_17 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 544 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_18 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 576 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_19 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 608 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_20 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 640 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_21 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 672 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_22 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 704 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_23 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 736 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_24 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 768 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_25 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 800 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_26 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 832 = i.val := by omega
    simpa only [hidx] using h
  · have h := block_27 ⟨i.val % 32, by omega⟩
    have hidx : i.val % 32 + 864 = i.val := by omega
    simpa only [hidx] using h


end TotientCertificate

theorem OMA.solution : OMA.R_oeis_a236074_R1.H1 := by
  intro n hn hn1000
  let i : Fin 884 := ⟨n-117, by omega⟩
  have h := TotientCertificate.checked i
  have he : i.val + 117 = n := by dsimp [i]; omega
  dsimp only [TotientCertificate.rowValid] at h
  rw [he] at h
  exact TotientCertificate.positive_of_witness n _ h.1 h.2.1 h.2.2.1 h.2.2.2
