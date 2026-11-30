import OMAReductions.R_oeis_a141406_R1
import Mathlib

/-! Finite record check for OEIS A141406 and A141037 (J. Lowell).
    At 3600 the strict and weak sums are 427 and 487. The preceding record is 479.
    Author: AndrewG179 (AI-assisted). -/
open OMA.S_oeis_a141406
namespace A141406Check
private def w (n d : ℕ) : ℕ := if d ∣ n ∧ d*d ≤ n then d else 0
private def fast (n : ℕ) : ℕ := ((List.range 61).map (w n)).sum
private lemma eq_fast (n : ℕ) (hp : 0 < n) (hb : n ≤ 3600) : S2 n = fast n := by
  have he : n.divisors.filter (fun d => d*d ≤ n) = (Finset.range 61).filter (fun d => d ∣ n ∧ d*d ≤ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_range]
    constructor
    · rintro ⟨⟨hd, _⟩, h2⟩
      refine ⟨?_, hd, h2⟩
      by_contra! h
      nlinarith [Nat.mul_self_le_mul_self h]
    · rintro ⟨_, hd, h2⟩
      exact ⟨⟨hd, Nat.ne_of_gt hp⟩, h2⟩
  unfold S2 fast
  rw [he, Finset.sum_filter]
  change (Finset.range 61).sum (w n) = _
  rw [← List.toFinset_range]
  exact List.sum_toFinset _ List.nodup_range
private def straight (n : ℕ) : ℕ := (if n % 1 = 0 then (if 1 ≤ n then 1 else 0) else 0) + ((if n % 2 = 0 then (if 4 ≤ n then 2 else 0) else 0) + ((if n % 3 = 0 then (if 9 ≤ n then 3 else 0) else 0) + ((if n % 4 = 0 then (if 16 ≤ n then 4 else 0) else 0) + ((if n % 5 = 0 then (if 25 ≤ n then 5 else 0) else 0) + ((if n % 6 = 0 then (if 36 ≤ n then 6 else 0) else 0) + ((if n % 7 = 0 then (if 49 ≤ n then 7 else 0) else 0) + ((if n % 8 = 0 then (if 64 ≤ n then 8 else 0) else 0) + ((if n % 9 = 0 then (if 81 ≤ n then 9 else 0) else 0) + ((if n % 10 = 0 then (if 100 ≤ n then 10 else 0) else 0) + ((if n % 11 = 0 then (if 121 ≤ n then 11 else 0) else 0) + ((if n % 12 = 0 then (if 144 ≤ n then 12 else 0) else 0) + ((if n % 13 = 0 then (if 169 ≤ n then 13 else 0) else 0) + ((if n % 14 = 0 then (if 196 ≤ n then 14 else 0) else 0) + ((if n % 15 = 0 then (if 225 ≤ n then 15 else 0) else 0) + ((if n % 16 = 0 then (if 256 ≤ n then 16 else 0) else 0) + ((if n % 17 = 0 then (if 289 ≤ n then 17 else 0) else 0) + ((if n % 18 = 0 then (if 324 ≤ n then 18 else 0) else 0) + ((if n % 19 = 0 then (if 361 ≤ n then 19 else 0) else 0) + ((if n % 20 = 0 then (if 400 ≤ n then 20 else 0) else 0) + ((if n % 21 = 0 then (if 441 ≤ n then 21 else 0) else 0) + ((if n % 22 = 0 then (if 484 ≤ n then 22 else 0) else 0) + ((if n % 23 = 0 then (if 529 ≤ n then 23 else 0) else 0) + ((if n % 24 = 0 then (if 576 ≤ n then 24 else 0) else 0) + ((if n % 25 = 0 then (if 625 ≤ n then 25 else 0) else 0) + ((if n % 26 = 0 then (if 676 ≤ n then 26 else 0) else 0) + ((if n % 27 = 0 then (if 729 ≤ n then 27 else 0) else 0) + ((if n % 28 = 0 then (if 784 ≤ n then 28 else 0) else 0) + ((if n % 29 = 0 then (if 841 ≤ n then 29 else 0) else 0) + ((if n % 30 = 0 then (if 900 ≤ n then 30 else 0) else 0) + ((if n % 31 = 0 then (if 961 ≤ n then 31 else 0) else 0) + ((if n % 32 = 0 then (if 1024 ≤ n then 32 else 0) else 0) + ((if n % 33 = 0 then (if 1089 ≤ n then 33 else 0) else 0) + ((if n % 34 = 0 then (if 1156 ≤ n then 34 else 0) else 0) + ((if n % 35 = 0 then (if 1225 ≤ n then 35 else 0) else 0) + ((if n % 36 = 0 then (if 1296 ≤ n then 36 else 0) else 0) + ((if n % 37 = 0 then (if 1369 ≤ n then 37 else 0) else 0) + ((if n % 38 = 0 then (if 1444 ≤ n then 38 else 0) else 0) + ((if n % 39 = 0 then (if 1521 ≤ n then 39 else 0) else 0) + ((if n % 40 = 0 then (if 1600 ≤ n then 40 else 0) else 0) + ((if n % 41 = 0 then (if 1681 ≤ n then 41 else 0) else 0) + ((if n % 42 = 0 then (if 1764 ≤ n then 42 else 0) else 0) + ((if n % 43 = 0 then (if 1849 ≤ n then 43 else 0) else 0) + ((if n % 44 = 0 then (if 1936 ≤ n then 44 else 0) else 0) + ((if n % 45 = 0 then (if 2025 ≤ n then 45 else 0) else 0) + ((if n % 46 = 0 then (if 2116 ≤ n then 46 else 0) else 0) + ((if n % 47 = 0 then (if 2209 ≤ n then 47 else 0) else 0) + ((if n % 48 = 0 then (if 2304 ≤ n then 48 else 0) else 0) + ((if n % 49 = 0 then (if 2401 ≤ n then 49 else 0) else 0) + ((if n % 50 = 0 then (if 2500 ≤ n then 50 else 0) else 0) + ((if n % 51 = 0 then (if 2601 ≤ n then 51 else 0) else 0) + ((if n % 52 = 0 then (if 2704 ≤ n then 52 else 0) else 0) + ((if n % 53 = 0 then (if 2809 ≤ n then 53 else 0) else 0) + ((if n % 54 = 0 then (if 2916 ≤ n then 54 else 0) else 0) + ((if n % 55 = 0 then (if 3025 ≤ n then 55 else 0) else 0) + ((if n % 56 = 0 then (if 3136 ≤ n then 56 else 0) else 0) + ((if n % 57 = 0 then (if 3249 ≤ n then 57 else 0) else 0) + ((if n % 58 = 0 then (if 3364 ≤ n then 58 else 0) else 0) + ((if n % 59 = 0 then (if 3481 ≤ n then 59 else 0) else 0) + ((if n % 60 = 0 then (if 3600 ≤ n then 60 else 0) else 0) + 0)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
private lemma zeroWeight (n : ℕ) : w n 0 = 0 := by simp [w]
private lemma unfoldW (n d : ℕ) : w n d = (if n % d = 0 then (if d*d ≤ n then d else 0) else 0) := by
  unfold w
  by_cases h : d ∣ n
  · simp [h, Nat.mod_eq_zero_of_dvd h]
  · have hm : n % d ≠ 0 := fun h0 => h (Nat.dvd_of_mod_eq_zero h0)
    simp [h, hm]
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 2000 in
private lemma straight_eq (n : ℕ) : fast n = straight n := by
  unfold fast
  rw [show List.range 61 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 49, 50, 51, 52, 53, 54, 55, 56, 57, 58, 59, 60] from rfl]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  rw [zeroWeight, zero_add]
  simp only [unfoldW]
  rfl
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 5000 in
private lemma rowOK : ((List.range 60).all fun k => (List.range 60).all fun j => decide (straight (60*k+j) < 487)) = true := by decide +kernel
private lemma record (n : ℕ) (hn : n < 3600) : fast n < 487 := by
  rw [straight_eq]
  have h := List.all_eq_true.mp (List.all_eq_true.mp rowOK (n/60) (List.mem_range.mpr (by omega))) (n%60) (List.mem_range.mpr (Nat.mod_lt _ (by decide)))
  have ha : 60 * (n/60) + n%60 = n := by omega
  have hf := of_decide_eq_true h
  rwa [ha] at hf
end A141406Check

theorem OMA.solution : OMA.R_oeis_a141406_R1.H1 := by
  have hn : ¬ P 3600 := by
    intro h
    have bad := h 3360 (by decide) (by decide)
    exact (by decide +kernel : ¬ S1 3360 < S1 3600) bad
  have hy : Q 3600 := by
    intro m hp hb
    rw [A141406Check.eq_fast m (by omega) (by omega), A141406Check.eq_fast 3600 (by decide) (by decide)]
    have h : A141406Check.fast 3600 = 487 := by decide +kernel
    rw [h]
    exact A141406Check.record m hb
  change 1 ≤ 3600 ∧ Xor' (P 3600) (Q 3600)
  simp [Xor', Xor, hn, hy]
