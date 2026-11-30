import OMAReductions.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Write `n = 1024 * q + r` with `r` one of `327`, `359`, `487`. The parity of each of the first
17 or 18 iterates is forced by the residue, so the iterates are the explicit affine forms listed
below, ending at `6561 * q + 2105`, `6561 * q + 2308` and `2187 * q + 1043`. Continuing with the
iterates supplied by the hypothesis gives a value below `n`.
-/

namespace StrangeSeriesAccel

open OMA.S_opg_strange_series

theorem f_odd (n : ℕ) (h : n % 2 = 1) (h1 : n ≠ 1) : f n = 3 * n + 1 := by
  unfold f
  rw [if_neg h1, if_pos h]

theorem f_even (n : ℕ) (h : n % 2 = 0) : f n = n / 2 := by
  unfold f
  rw [if_neg (by omega), if_neg (by omega)]

theorem iter_step {x y z : ℕ} {n : ℕ} (h : f x = y) (hn : f^[n] y = z) : f^[n + 1] x = z := by
  rw [Function.iterate_succ_apply, h]
  exact hn

theorem iter327 (q : ℕ) : f^[18] (1024 * q + 327) = 6561 * q + 2105 := by
  have h0 : f (1024 * q + 327) = 3072 * q + 982 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h1 : f (3072 * q + 982) = 1536 * q + 491 := by
    rw [f_even _ (by omega)]
    omega
  have h2 : f (1536 * q + 491) = 4608 * q + 1474 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h3 : f (4608 * q + 1474) = 2304 * q + 737 := by
    rw [f_even _ (by omega)]
    omega
  have h4 : f (2304 * q + 737) = 6912 * q + 2212 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h5 : f (6912 * q + 2212) = 3456 * q + 1106 := by
    rw [f_even _ (by omega)]
    omega
  have h6 : f (3456 * q + 1106) = 1728 * q + 553 := by
    rw [f_even _ (by omega)]
    omega
  have h7 : f (1728 * q + 553) = 5184 * q + 1660 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h8 : f (5184 * q + 1660) = 2592 * q + 830 := by
    rw [f_even _ (by omega)]
    omega
  have h9 : f (2592 * q + 830) = 1296 * q + 415 := by
    rw [f_even _ (by omega)]
    omega
  have h10 : f (1296 * q + 415) = 3888 * q + 1246 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h11 : f (3888 * q + 1246) = 1944 * q + 623 := by
    rw [f_even _ (by omega)]
    omega
  have h12 : f (1944 * q + 623) = 5832 * q + 1870 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h13 : f (5832 * q + 1870) = 2916 * q + 935 := by
    rw [f_even _ (by omega)]
    omega
  have h14 : f (2916 * q + 935) = 8748 * q + 2806 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h15 : f (8748 * q + 2806) = 4374 * q + 1403 := by
    rw [f_even _ (by omega)]
    omega
  have h16 : f (4374 * q + 1403) = 13122 * q + 4210 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h17 : f (13122 * q + 4210) = 6561 * q + 2105 := by
    rw [f_even _ (by omega)]
    omega
  exact iter_step h0 (iter_step h1 (iter_step h2 (iter_step h3 (iter_step h4 (iter_step h5
    (iter_step h6 (iter_step h7 (iter_step h8 (iter_step h9 (iter_step h10 (iter_step h11
    (iter_step h12 (iter_step h13 (iter_step h14 (iter_step h15 (iter_step h16 (iter_step h17
    (rfl))))))))))))))))))

theorem iter359 (q : ℕ) : f^[18] (1024 * q + 359) = 6561 * q + 2308 := by
  have h0 : f (1024 * q + 359) = 3072 * q + 1078 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h1 : f (3072 * q + 1078) = 1536 * q + 539 := by
    rw [f_even _ (by omega)]
    omega
  have h2 : f (1536 * q + 539) = 4608 * q + 1618 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h3 : f (4608 * q + 1618) = 2304 * q + 809 := by
    rw [f_even _ (by omega)]
    omega
  have h4 : f (2304 * q + 809) = 6912 * q + 2428 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h5 : f (6912 * q + 2428) = 3456 * q + 1214 := by
    rw [f_even _ (by omega)]
    omega
  have h6 : f (3456 * q + 1214) = 1728 * q + 607 := by
    rw [f_even _ (by omega)]
    omega
  have h7 : f (1728 * q + 607) = 5184 * q + 1822 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h8 : f (5184 * q + 1822) = 2592 * q + 911 := by
    rw [f_even _ (by omega)]
    omega
  have h9 : f (2592 * q + 911) = 7776 * q + 2734 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h10 : f (7776 * q + 2734) = 3888 * q + 1367 := by
    rw [f_even _ (by omega)]
    omega
  have h11 : f (3888 * q + 1367) = 11664 * q + 4102 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h12 : f (11664 * q + 4102) = 5832 * q + 2051 := by
    rw [f_even _ (by omega)]
    omega
  have h13 : f (5832 * q + 2051) = 17496 * q + 6154 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h14 : f (17496 * q + 6154) = 8748 * q + 3077 := by
    rw [f_even _ (by omega)]
    omega
  have h15 : f (8748 * q + 3077) = 26244 * q + 9232 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h16 : f (26244 * q + 9232) = 13122 * q + 4616 := by
    rw [f_even _ (by omega)]
    omega
  have h17 : f (13122 * q + 4616) = 6561 * q + 2308 := by
    rw [f_even _ (by omega)]
    omega
  exact iter_step h0 (iter_step h1 (iter_step h2 (iter_step h3 (iter_step h4 (iter_step h5
    (iter_step h6 (iter_step h7 (iter_step h8 (iter_step h9 (iter_step h10 (iter_step h11
    (iter_step h12 (iter_step h13 (iter_step h14 (iter_step h15 (iter_step h16 (iter_step h17
    (rfl))))))))))))))))))

theorem iter487 (q : ℕ) : f^[17] (1024 * q + 487) = 2187 * q + 1043 := by
  have h0 : f (1024 * q + 487) = 3072 * q + 1462 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h1 : f (3072 * q + 1462) = 1536 * q + 731 := by
    rw [f_even _ (by omega)]
    omega
  have h2 : f (1536 * q + 731) = 4608 * q + 2194 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h3 : f (4608 * q + 2194) = 2304 * q + 1097 := by
    rw [f_even _ (by omega)]
    omega
  have h4 : f (2304 * q + 1097) = 6912 * q + 3292 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h5 : f (6912 * q + 3292) = 3456 * q + 1646 := by
    rw [f_even _ (by omega)]
    omega
  have h6 : f (3456 * q + 1646) = 1728 * q + 823 := by
    rw [f_even _ (by omega)]
    omega
  have h7 : f (1728 * q + 823) = 5184 * q + 2470 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h8 : f (5184 * q + 2470) = 2592 * q + 1235 := by
    rw [f_even _ (by omega)]
    omega
  have h9 : f (2592 * q + 1235) = 7776 * q + 3706 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h10 : f (7776 * q + 3706) = 3888 * q + 1853 := by
    rw [f_even _ (by omega)]
    omega
  have h11 : f (3888 * q + 1853) = 11664 * q + 5560 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h12 : f (11664 * q + 5560) = 5832 * q + 2780 := by
    rw [f_even _ (by omega)]
    omega
  have h13 : f (5832 * q + 2780) = 2916 * q + 1390 := by
    rw [f_even _ (by omega)]
    omega
  have h14 : f (2916 * q + 1390) = 1458 * q + 695 := by
    rw [f_even _ (by omega)]
    omega
  have h15 : f (1458 * q + 695) = 4374 * q + 2086 := by
    rw [f_odd _ (by omega) (by omega)]
    omega
  have h16 : f (4374 * q + 2086) = 2187 * q + 1043 := by
    rw [f_even _ (by omega)]
    omega
  exact iter_step h0 (iter_step h1 (iter_step h2 (iter_step h3 (iter_step h4 (iter_step h5
    (iter_step h6 (iter_step h7 (iter_step h8 (iter_step h9 (iter_step h10 (iter_step h11
    (iter_step h12 (iter_step h13 (iter_step h14 (iter_step h15 (iter_step h16
    (rfl)))))))))))))))))

end StrangeSeriesAccel

open OMA.S_opg_strange_series in
theorem OMA.solution : OMA.R_opg_strange_series_R1_H2_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨h1, h2, h3⟩ n _ _ hmem
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hmem
  rcases hmem with hr | hr | hr
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 1024 * q + 327 := ⟨n / 1024, by omega⟩
    obtain ⟨k, hk⟩ := h1 q
    refine ⟨k + 18, ?_⟩
    rw [Function.iterate_add_apply, StrangeSeriesAccel.iter327 q]
    exact hk
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 1024 * q + 359 := ⟨n / 1024, by omega⟩
    obtain ⟨k, hk⟩ := h2 q
    refine ⟨k + 18, ?_⟩
    rw [Function.iterate_add_apply, StrangeSeriesAccel.iter359 q]
    exact hk
  · obtain ⟨q, rfl⟩ : ∃ q : ℕ, n = 1024 * q + 487 := ⟨n / 1024, by omega⟩
    obtain ⟨k, hk⟩ := h3 q
    refine ⟨k + 17, ?_⟩
    rw [Function.iterate_add_apply, StrangeSeriesAccel.iter487 q]
    exact hk
