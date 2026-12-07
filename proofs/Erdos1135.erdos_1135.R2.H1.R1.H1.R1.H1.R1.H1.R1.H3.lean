import OMAReductions.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step Erdos1135.erdos_1135.R2.H1.R1.H1.R1.H1.R1.H1.R1.H3: each listed class mod 16384 descends; the iterates are linear in n / 16384.

theorem OMA.E1135o6H3x314923.c539 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 539) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 539 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 539) = 16384 * q + 539 := rfl
  have e1 : T^[1] (16384 * q + 539) = 24576 * q + 809 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 539) = 36864 * q + 1214 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 539) = 18432 * q + 607 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 539) = 27648 * q + 911 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 539) = 41472 * q + 1367 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 539) = 62208 * q + 2051 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 539) = 93312 * q + 3077 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 539) = 139968 * q + 4616 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 539) = 69984 * q + 2308 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 539) = 34992 * q + 1154 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 539) = 17496 * q + 577 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 539) = 26244 * q + 866 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 539) = 13122 * q + 433 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.E1135o6H3x314923.c1563 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 1563) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 1563 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 1563) = 16384 * q + 1563 := rfl
  have e1 : T^[1] (16384 * q + 1563) = 24576 * q + 2345 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 1563) = 36864 * q + 3518 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 1563) = 18432 * q + 1759 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 1563) = 27648 * q + 2639 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 1563) = 41472 * q + 3959 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 1563) = 62208 * q + 5939 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 1563) = 93312 * q + 8909 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 1563) = 139968 * q + 13364 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 1563) = 69984 * q + 6682 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 1563) = 34992 * q + 3341 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 1563) = 52488 * q + 5012 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 1563) = 26244 * q + 2506 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 1563) = 13122 * q + 1253 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.E1135o6H3x314923.c2587 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 2587) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 2587 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 2587) = 16384 * q + 2587 := rfl
  have e1 : T^[1] (16384 * q + 2587) = 24576 * q + 3881 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 2587) = 36864 * q + 5822 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 2587) = 18432 * q + 2911 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 2587) = 27648 * q + 4367 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 2587) = 41472 * q + 6551 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 2587) = 62208 * q + 9827 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 2587) = 93312 * q + 14741 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 2587) = 139968 * q + 22112 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 2587) = 69984 * q + 11056 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 2587) = 34992 * q + 5528 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 2587) = 17496 * q + 2764 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 2587) = 8748 * q + 1382 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  exact ⟨12, by rw [e12]; omega⟩

theorem OMA.E1135o6H3x314923.c6683 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 6683) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 6683 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 6683) = 16384 * q + 6683 := rfl
  have e1 : T^[1] (16384 * q + 6683) = 24576 * q + 10025 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 6683) = 36864 * q + 15038 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 6683) = 18432 * q + 7519 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 6683) = 27648 * q + 11279 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 6683) = 41472 * q + 16919 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 6683) = 62208 * q + 25379 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 6683) = 93312 * q + 38069 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 6683) = 139968 * q + 57104 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 6683) = 69984 * q + 28552 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 6683) = 34992 * q + 14276 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 6683) = 17496 * q + 7138 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 6683) = 8748 * q + 3569 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  exact ⟨12, by rw [e12]; omega⟩

theorem OMA.E1135o6H3x314923.c8731 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 8731) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 8731 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 8731) = 16384 * q + 8731 := rfl
  have e1 : T^[1] (16384 * q + 8731) = 24576 * q + 13097 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 8731) = 36864 * q + 19646 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 8731) = 18432 * q + 9823 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 8731) = 27648 * q + 14735 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 8731) = 41472 * q + 22103 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 8731) = 62208 * q + 33155 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 8731) = 93312 * q + 49733 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 8731) = 139968 * q + 74600 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 8731) = 69984 * q + 37300 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 8731) = 34992 * q + 18650 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 8731) = 17496 * q + 9325 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 8731) = 26244 * q + 13988 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 8731) = 13122 * q + 6994 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.E1135o6H3x314923.c9755 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 9755) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 9755 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 9755) = 16384 * q + 9755 := rfl
  have e1 : T^[1] (16384 * q + 9755) = 24576 * q + 14633 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 9755) = 36864 * q + 21950 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 9755) = 18432 * q + 10975 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 9755) = 27648 * q + 16463 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 9755) = 41472 * q + 24695 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 9755) = 62208 * q + 37043 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 9755) = 93312 * q + 55565 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 9755) = 139968 * q + 83348 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 9755) = 69984 * q + 41674 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 9755) = 34992 * q + 20837 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 9755) = 52488 * q + 31256 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 9755) = 26244 * q + 15628 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  have e13 : T^[13] (16384 * q + 9755) = 13122 * q + 7814 := by
    rw [Function.iterate_succ_apply', e12, hT]; split_ifs <;> omega
  exact ⟨13, by rw [e13]; omega⟩

theorem OMA.E1135o6H3x314923.c10779 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 10779) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 10779 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 10779) = 16384 * q + 10779 := rfl
  have e1 : T^[1] (16384 * q + 10779) = 24576 * q + 16169 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 10779) = 36864 * q + 24254 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 10779) = 18432 * q + 12127 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 10779) = 27648 * q + 18191 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 10779) = 41472 * q + 27287 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 10779) = 62208 * q + 40931 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 10779) = 93312 * q + 61397 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 10779) = 139968 * q + 92096 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 10779) = 69984 * q + 46048 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 10779) = 34992 * q + 23024 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 10779) = 17496 * q + 11512 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 10779) = 8748 * q + 5756 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  exact ⟨12, by rw [e12]; omega⟩

theorem OMA.E1135o6H3x314923.c14875 (T : ℕ → ℕ) (hT : ∀ v, T v = if v % 2 = 0 then v / 2 else (3 * v + 1) / 2)
    (n : ℕ) (hn : 2048 < n) (h : n % 16384 = 14875) : ∃ k : ℕ, T^[k] n < n := by
  obtain ⟨q, rfl⟩ : ∃ q, n = 16384 * q + 14875 := ⟨n / 16384, by omega⟩
  have e0 : T^[0] (16384 * q + 14875) = 16384 * q + 14875 := rfl
  have e1 : T^[1] (16384 * q + 14875) = 24576 * q + 22313 := by
    rw [Function.iterate_succ_apply', e0, hT]; split_ifs <;> omega
  have e2 : T^[2] (16384 * q + 14875) = 36864 * q + 33470 := by
    rw [Function.iterate_succ_apply', e1, hT]; split_ifs <;> omega
  have e3 : T^[3] (16384 * q + 14875) = 18432 * q + 16735 := by
    rw [Function.iterate_succ_apply', e2, hT]; split_ifs <;> omega
  have e4 : T^[4] (16384 * q + 14875) = 27648 * q + 25103 := by
    rw [Function.iterate_succ_apply', e3, hT]; split_ifs <;> omega
  have e5 : T^[5] (16384 * q + 14875) = 41472 * q + 37655 := by
    rw [Function.iterate_succ_apply', e4, hT]; split_ifs <;> omega
  have e6 : T^[6] (16384 * q + 14875) = 62208 * q + 56483 := by
    rw [Function.iterate_succ_apply', e5, hT]; split_ifs <;> omega
  have e7 : T^[7] (16384 * q + 14875) = 93312 * q + 84725 := by
    rw [Function.iterate_succ_apply', e6, hT]; split_ifs <;> omega
  have e8 : T^[8] (16384 * q + 14875) = 139968 * q + 127088 := by
    rw [Function.iterate_succ_apply', e7, hT]; split_ifs <;> omega
  have e9 : T^[9] (16384 * q + 14875) = 69984 * q + 63544 := by
    rw [Function.iterate_succ_apply', e8, hT]; split_ifs <;> omega
  have e10 : T^[10] (16384 * q + 14875) = 34992 * q + 31772 := by
    rw [Function.iterate_succ_apply', e9, hT]; split_ifs <;> omega
  have e11 : T^[11] (16384 * q + 14875) = 17496 * q + 15886 := by
    rw [Function.iterate_succ_apply', e10, hT]; split_ifs <;> omega
  have e12 : T^[12] (16384 * q + 14875) = 8748 * q + 7943 := by
    rw [Function.iterate_succ_apply', e11, hT]; split_ifs <;> omega
  exact ⟨12, by rw [e12]; omega⟩

theorem OMA.solution : OMA.R_Erdos1135_erdos_1135_R2_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n hn hr
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with hr | hr | hr | hr | hr | hr | hr | hr
  · exact OMA.E1135o6H3x314923.c539 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c1563 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c2587 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c6683 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c8731 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c9755 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c10779 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
  · exact OMA.E1135o6H3x314923.c14875 (fun n : ℕ => if n % 2 = 0 then n / 2 else (3 * n + 1) / 2) (fun v => rfl) n hn hr
