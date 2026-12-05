import OMAReductions.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2

theorem adv_sol (n lo p : ℕ) (hp : p.Prime) (h1 : p ≤ lo + 29) (hl : lo ≤ n)
    (hc : ∀ i < 30, ¬ (n + i).Prime) : p + 1 ≤ n := by
  by_contra h
  have e : n + (p - n) = p := by omega
  exact hc (p - n) (by omega) (e.symm ▸ hp)

theorem gen_sol (L : ℕ) (l : List ℕ) (hd : l.Nodup)
    (h : ∀ j : Fin l.length, (l.get j).Prime ∧ l.get j ∣ L + j.val)
    (n k : ℕ) (h1 : L ≤ n) (h2 : n + k ≤ L + l.length) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have b : ∀ i : Fin k, n - L + i.val < l.length := fun i => by omega
  refine ⟨⟨fun i => l.get ⟨n - L + i.val, b i⟩, ?_⟩, ?_⟩
  · intro x y hxy
    have := congrArg Fin.val (List.nodup_iff_injective_get.1 hd hxy)
    simp only at this
    exact Fin.ext (by omega)
  · intro i
    have := h ⟨n - L + i.val, b i⟩
    refine ⟨this.1, ?_⟩
    have e : L + (n - L + i.val) = n + i.val := by omega
    exact e ▸ this.2

def l0_sol : List ℕ := [83, 443, 19, 11, 37, 31, 23, 89, 167, 191, 223, 103, 67, 149, 61, 17, 7, 269, 673, 449, 337, 71, 5, 193, 13, 41, 677, 271, 3, 59, 97, 151, 2]

theorem p0_sol : ∀ q ∈ l0_sol, q.Prime := by
  unfold l0_sol
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

set_option maxRecDepth 10000 in
theorem run0_sol (n k : ℕ) (h1 : 1328 ≤ n) (h2 : n + k ≤ 1361) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hd : ∀ j : Fin l0_sol.length, l0_sol.get j ∣ 1328 + j.val := by decide +kernel
  have hn : l0_sol.Nodup := by decide +kernel
  have hlen : l0_sol.length = 33 := by decide +kernel
  exact gen_sol 1328 l0_sol hn (fun j => ⟨p0_sol _ (List.get_mem _ _), hd j⟩) n k h1 (by omega)

def l1_sol : List ℕ := [233, 47, 2797, 373, 1399, 29, 311, 509, 5, 1867, 2801, 13, 467, 19, 2803, 7, 701, 71, 17, 31, 23, 1871, 401, 1123, 3, 41, 53, 1873, 281, 11, 2]

theorem p1_sol : ∀ q ∈ l1_sol, q.Prime := by
  unfold l1_sol
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

set_option maxRecDepth 10000 in
theorem run1_sol (n k : ℕ) (h1 : 5592 ≤ n) (h2 : n + k ≤ 5623) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hd : ∀ j : Fin l1_sol.length, l1_sol.get j ∣ 5592 + j.val := by decide +kernel
  have hn : l1_sol.Nodup := by decide +kernel
  have hlen : l1_sol.length = 31 := by decide +kernel
  exact gen_sol 5592 l1_sol hn (fun j => ⟨p1_sol _ (List.get_mem _ _), hd j⟩) n k h1 (by omega)

def l2_sol : List ℕ := [29, 941, 5, 43, 353, 37, 223, 113, 13, 173, 157, 61, 53, 257, 4241, 17, 101, 1697, 4243, 23, 1061, 653, 283, 1213, 11, 19, 31, 1699, 3, 293, 7, 2833, 2]

theorem p2_sol : ∀ q ∈ l2_sol, q.Prime := by
  unfold l2_sol
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

set_option maxRecDepth 10000 in
theorem run2_sol (n k : ℕ) (h1 : 8468 ≤ n) (h2 : n + k ≤ 8501) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hd : ∀ j : Fin l2_sol.length, l2_sol.get j ∣ 8468 + j.val := by decide +kernel
  have hn : l2_sol.Nodup := by decide +kernel
  have hlen : l2_sol.length = 33 := by decide +kernel
  exact gen_sol 8468 l2_sol hn (fun j => ⟨p2_sol _ (List.get_mem _ _), hd j⟩) n k h1 (by omega)

def l3_sol : List ℕ := [199, 41, 17, 7, 2389, 19, 59, 79, 239, 3187, 683, 73, 797, 1913, 4783, 1063, 23, 1367, 11, 563, 2393, 3191, 4787, 383, 3, 61, 4789, 31, 479, 13, 1597, 37, 599, 5, 2]

theorem p3_sol : ∀ q ∈ l3_sol, q.Prime := by
  unfold l3_sol
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

set_option maxRecDepth 10000 in
theorem run3_sol (n k : ℕ) (h1 : 9552 ≤ n) (h2 : n + k ≤ 9587) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hd : ∀ j : Fin l3_sol.length, l3_sol.get j ∣ 9552 + j.val := by decide +kernel
  have hn : l3_sol.Nodup := by decide +kernel
  have hlen : l3_sol.length = 35 := by decide +kernel
  exact gen_sol 9552 l3_sol hn (fun j => ⟨p3_sol _ (List.get_mem _ _), hd j⟩) n k h1 (by omega)

def l4_sol : List ℕ := [4987, 19, 29, 907, 1663, 17, 499, 1109, 7, 67, 13, 1997, 4993, 3329, 227, 1427, 37, 97, 1249, 3331, 263, 1999, 3, 769, 4999, 11, 5, 73, 1667, 1429, 41, 23, 2]

theorem p4_sol : ∀ q ∈ l4_sol, q.Prime := by
  unfold l4_sol
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  norm_num

set_option maxRecDepth 10000 in
theorem run4_sol (n k : ℕ) (h1 : 9974 ≤ n) (h2 : n + k ≤ 10007) :
    ∃ ps : Fin k ↪ ℕ, ∀ i : Fin k, (ps i).Prime ∧ ps i ∣ n + i := by
  have hd : ∀ j : Fin l4_sol.length, l4_sol.get j ∣ 9974 + j.val := by decide +kernel
  have hn : l4_sol.Nodup := by decide +kernel
  have hlen : l4_sol.length = 33 := by decide +kernel
  exact gen_sol 9974 l4_sol hn (fun j => ⟨p4_sol _ (List.get_mem _ _), hd j⟩) n k h1 (by omega)

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_Grimm_grimm_conjecture_R1_H2_R1_H2_R2.H3 := by
  intro n k hn1 hn2 hk h
  have hc : ∀ i < 30, ¬ (n + i).Prime := fun i hi => (h ⟨i, by omega⟩).2
  have hend : ∀ lo p : ℕ, p.Prime → n ≤ p → p < n + k → False := by
    intro _ p hp a b
    have e : n + (p - n) = p := by omega
    exact (h ⟨p - n, by omega⟩).2 (by simpa [e] using hp)
  have hl : 1 ≤ n := hn1
  replace hl : 30 ≤ n := adv_sol n 1 29 (by norm_num) (by omega) hl hc
  replace hl : 60 ≤ n := adv_sol n 30 59 (by norm_num) (by omega) hl hc
  replace hl : 90 ≤ n := adv_sol n 60 89 (by norm_num) (by omega) hl hc
  replace hl : 114 ≤ n := adv_sol n 90 113 (by norm_num) (by omega) hl hc
  replace hl : 140 ≤ n := adv_sol n 114 139 (by norm_num) (by omega) hl hc
  replace hl : 168 ≤ n := adv_sol n 140 167 (by norm_num) (by omega) hl hc
  replace hl : 198 ≤ n := adv_sol n 168 197 (by norm_num) (by omega) hl hc
  replace hl : 228 ≤ n := adv_sol n 198 227 (by norm_num) (by omega) hl hc
  replace hl : 258 ≤ n := adv_sol n 228 257 (by norm_num) (by omega) hl hc
  replace hl : 284 ≤ n := adv_sol n 258 283 (by norm_num) (by omega) hl hc
  replace hl : 314 ≤ n := adv_sol n 284 313 (by norm_num) (by omega) hl hc
  replace hl : 338 ≤ n := adv_sol n 314 337 (by norm_num) (by omega) hl hc
  replace hl : 368 ≤ n := adv_sol n 338 367 (by norm_num) (by omega) hl hc
  replace hl : 398 ≤ n := adv_sol n 368 397 (by norm_num) (by omega) hl hc
  replace hl : 422 ≤ n := adv_sol n 398 421 (by norm_num) (by omega) hl hc
  replace hl : 450 ≤ n := adv_sol n 422 449 (by norm_num) (by omega) hl hc
  replace hl : 480 ≤ n := adv_sol n 450 479 (by norm_num) (by omega) hl hc
  replace hl : 510 ≤ n := adv_sol n 480 509 (by norm_num) (by omega) hl hc
  replace hl : 524 ≤ n := adv_sol n 510 523 (by norm_num) (by omega) hl hc
  replace hl : 548 ≤ n := adv_sol n 524 547 (by norm_num) (by omega) hl hc
  replace hl : 578 ≤ n := adv_sol n 548 577 (by norm_num) (by omega) hl hc
  replace hl : 608 ≤ n := adv_sol n 578 607 (by norm_num) (by omega) hl hc
  replace hl : 632 ≤ n := adv_sol n 608 631 (by norm_num) (by omega) hl hc
  replace hl : 662 ≤ n := adv_sol n 632 661 (by norm_num) (by omega) hl hc
  replace hl : 692 ≤ n := adv_sol n 662 691 (by norm_num) (by omega) hl hc
  replace hl : 720 ≤ n := adv_sol n 692 719 (by norm_num) (by omega) hl hc
  replace hl : 744 ≤ n := adv_sol n 720 743 (by norm_num) (by omega) hl hc
  replace hl : 774 ≤ n := adv_sol n 744 773 (by norm_num) (by omega) hl hc
  replace hl : 798 ≤ n := adv_sol n 774 797 (by norm_num) (by omega) hl hc
  replace hl : 828 ≤ n := adv_sol n 798 827 (by norm_num) (by omega) hl hc
  replace hl : 858 ≤ n := adv_sol n 828 857 (by norm_num) (by omega) hl hc
  replace hl : 888 ≤ n := adv_sol n 858 887 (by norm_num) (by omega) hl hc
  replace hl : 912 ≤ n := adv_sol n 888 911 (by norm_num) (by omega) hl hc
  replace hl : 942 ≤ n := adv_sol n 912 941 (by norm_num) (by omega) hl hc
  replace hl : 972 ≤ n := adv_sol n 942 971 (by norm_num) (by omega) hl hc
  replace hl : 998 ≤ n := adv_sol n 972 997 (by norm_num) (by omega) hl hc
  replace hl : 1022 ≤ n := adv_sol n 998 1021 (by norm_num) (by omega) hl hc
  replace hl : 1052 ≤ n := adv_sol n 1022 1051 (by norm_num) (by omega) hl hc
  replace hl : 1070 ≤ n := adv_sol n 1052 1069 (by norm_num) (by omega) hl hc
  replace hl : 1098 ≤ n := adv_sol n 1070 1097 (by norm_num) (by omega) hl hc
  replace hl : 1124 ≤ n := adv_sol n 1098 1123 (by norm_num) (by omega) hl hc
  replace hl : 1154 ≤ n := adv_sol n 1124 1153 (by norm_num) (by omega) hl hc
  replace hl : 1182 ≤ n := adv_sol n 1154 1181 (by norm_num) (by omega) hl hc
  replace hl : 1202 ≤ n := adv_sol n 1182 1201 (by norm_num) (by omega) hl hc
  replace hl : 1232 ≤ n := adv_sol n 1202 1231 (by norm_num) (by omega) hl hc
  replace hl : 1260 ≤ n := adv_sol n 1232 1259 (by norm_num) (by omega) hl hc
  replace hl : 1290 ≤ n := adv_sol n 1260 1289 (by norm_num) (by omega) hl hc
  replace hl : 1320 ≤ n := adv_sol n 1290 1319 (by norm_num) (by omega) hl hc
  replace hl : 1328 ≤ n := adv_sol n 1320 1327 (by norm_num) (by omega) hl hc
  by_cases h0 : n ≤ 1331
  · refine run0_sol n k (by omega) ?_
    by_contra hh
    exact hend 0 1361 (by norm_num) (by omega) (by omega)
  replace hl : 1332 ≤ n := by omega
  replace hl : 1362 ≤ n := adv_sol n 1332 1361 (by norm_num) (by omega) hl hc
  replace hl : 1382 ≤ n := adv_sol n 1362 1381 (by norm_num) (by omega) hl hc
  replace hl : 1410 ≤ n := adv_sol n 1382 1409 (by norm_num) (by omega) hl hc
  replace hl : 1440 ≤ n := adv_sol n 1410 1439 (by norm_num) (by omega) hl hc
  replace hl : 1460 ≤ n := adv_sol n 1440 1459 (by norm_num) (by omega) hl hc
  replace hl : 1490 ≤ n := adv_sol n 1460 1489 (by norm_num) (by omega) hl hc
  replace hl : 1512 ≤ n := adv_sol n 1490 1511 (by norm_num) (by omega) hl hc
  replace hl : 1532 ≤ n := adv_sol n 1512 1531 (by norm_num) (by omega) hl hc
  replace hl : 1560 ≤ n := adv_sol n 1532 1559 (by norm_num) (by omega) hl hc
  replace hl : 1584 ≤ n := adv_sol n 1560 1583 (by norm_num) (by omega) hl hc
  replace hl : 1614 ≤ n := adv_sol n 1584 1613 (by norm_num) (by omega) hl hc
  replace hl : 1638 ≤ n := adv_sol n 1614 1637 (by norm_num) (by omega) hl hc
  replace hl : 1668 ≤ n := adv_sol n 1638 1667 (by norm_num) (by omega) hl hc
  replace hl : 1698 ≤ n := adv_sol n 1668 1697 (by norm_num) (by omega) hl hc
  replace hl : 1724 ≤ n := adv_sol n 1698 1723 (by norm_num) (by omega) hl hc
  replace hl : 1754 ≤ n := adv_sol n 1724 1753 (by norm_num) (by omega) hl hc
  replace hl : 1784 ≤ n := adv_sol n 1754 1783 (by norm_num) (by omega) hl hc
  replace hl : 1812 ≤ n := adv_sol n 1784 1811 (by norm_num) (by omega) hl hc
  replace hl : 1832 ≤ n := adv_sol n 1812 1831 (by norm_num) (by omega) hl hc
  replace hl : 1862 ≤ n := adv_sol n 1832 1861 (by norm_num) (by omega) hl hc
  replace hl : 1890 ≤ n := adv_sol n 1862 1889 (by norm_num) (by omega) hl hc
  replace hl : 1914 ≤ n := adv_sol n 1890 1913 (by norm_num) (by omega) hl hc
  replace hl : 1934 ≤ n := adv_sol n 1914 1933 (by norm_num) (by omega) hl hc
  replace hl : 1952 ≤ n := adv_sol n 1934 1951 (by norm_num) (by omega) hl hc
  replace hl : 1980 ≤ n := adv_sol n 1952 1979 (by norm_num) (by omega) hl hc
  replace hl : 2004 ≤ n := adv_sol n 1980 2003 (by norm_num) (by omega) hl hc
  replace hl : 2030 ≤ n := adv_sol n 2004 2029 (by norm_num) (by omega) hl hc
  replace hl : 2054 ≤ n := adv_sol n 2030 2053 (by norm_num) (by omega) hl hc
  replace hl : 2084 ≤ n := adv_sol n 2054 2083 (by norm_num) (by omega) hl hc
  replace hl : 2114 ≤ n := adv_sol n 2084 2113 (by norm_num) (by omega) hl hc
  replace hl : 2144 ≤ n := adv_sol n 2114 2143 (by norm_num) (by omega) hl hc
  replace hl : 2162 ≤ n := adv_sol n 2144 2161 (by norm_num) (by omega) hl hc
  replace hl : 2180 ≤ n := adv_sol n 2162 2179 (by norm_num) (by omega) hl hc
  replace hl : 2208 ≤ n := adv_sol n 2180 2207 (by norm_num) (by omega) hl hc
  replace hl : 2238 ≤ n := adv_sol n 2208 2237 (by norm_num) (by omega) hl hc
  replace hl : 2268 ≤ n := adv_sol n 2238 2267 (by norm_num) (by omega) hl hc
  replace hl : 2298 ≤ n := adv_sol n 2268 2297 (by norm_num) (by omega) hl hc
  replace hl : 2312 ≤ n := adv_sol n 2298 2311 (by norm_num) (by omega) hl hc
  replace hl : 2342 ≤ n := adv_sol n 2312 2341 (by norm_num) (by omega) hl hc
  replace hl : 2372 ≤ n := adv_sol n 2342 2371 (by norm_num) (by omega) hl hc
  replace hl : 2400 ≤ n := adv_sol n 2372 2399 (by norm_num) (by omega) hl hc
  replace hl : 2424 ≤ n := adv_sol n 2400 2423 (by norm_num) (by omega) hl hc
  replace hl : 2448 ≤ n := adv_sol n 2424 2447 (by norm_num) (by omega) hl hc
  replace hl : 2478 ≤ n := adv_sol n 2448 2477 (by norm_num) (by omega) hl hc
  replace hl : 2504 ≤ n := adv_sol n 2478 2503 (by norm_num) (by omega) hl hc
  replace hl : 2532 ≤ n := adv_sol n 2504 2531 (by norm_num) (by omega) hl hc
  replace hl : 2558 ≤ n := adv_sol n 2532 2557 (by norm_num) (by omega) hl hc
  replace hl : 2580 ≤ n := adv_sol n 2558 2579 (by norm_num) (by omega) hl hc
  replace hl : 2610 ≤ n := adv_sol n 2580 2609 (by norm_num) (by omega) hl hc
  replace hl : 2634 ≤ n := adv_sol n 2610 2633 (by norm_num) (by omega) hl hc
  replace hl : 2664 ≤ n := adv_sol n 2634 2663 (by norm_num) (by omega) hl hc
  replace hl : 2694 ≤ n := adv_sol n 2664 2693 (by norm_num) (by omega) hl hc
  replace hl : 2720 ≤ n := adv_sol n 2694 2719 (by norm_num) (by omega) hl hc
  replace hl : 2750 ≤ n := adv_sol n 2720 2749 (by norm_num) (by omega) hl hc
  replace hl : 2778 ≤ n := adv_sol n 2750 2777 (by norm_num) (by omega) hl hc
  replace hl : 2804 ≤ n := adv_sol n 2778 2803 (by norm_num) (by omega) hl hc
  replace hl : 2834 ≤ n := adv_sol n 2804 2833 (by norm_num) (by omega) hl hc
  replace hl : 2862 ≤ n := adv_sol n 2834 2861 (by norm_num) (by omega) hl hc
  replace hl : 2888 ≤ n := adv_sol n 2862 2887 (by norm_num) (by omega) hl hc
  replace hl : 2918 ≤ n := adv_sol n 2888 2917 (by norm_num) (by omega) hl hc
  replace hl : 2940 ≤ n := adv_sol n 2918 2939 (by norm_num) (by omega) hl hc
  replace hl : 2970 ≤ n := adv_sol n 2940 2969 (by norm_num) (by omega) hl hc
  replace hl : 3000 ≤ n := adv_sol n 2970 2999 (by norm_num) (by omega) hl hc
  replace hl : 3024 ≤ n := adv_sol n 3000 3023 (by norm_num) (by omega) hl hc
  replace hl : 3050 ≤ n := adv_sol n 3024 3049 (by norm_num) (by omega) hl hc
  replace hl : 3080 ≤ n := adv_sol n 3050 3079 (by norm_num) (by omega) hl hc
  replace hl : 3110 ≤ n := adv_sol n 3080 3109 (by norm_num) (by omega) hl hc
  replace hl : 3138 ≤ n := adv_sol n 3110 3137 (by norm_num) (by omega) hl hc
  replace hl : 3168 ≤ n := adv_sol n 3138 3167 (by norm_num) (by omega) hl hc
  replace hl : 3192 ≤ n := adv_sol n 3168 3191 (by norm_num) (by omega) hl hc
  replace hl : 3222 ≤ n := adv_sol n 3192 3221 (by norm_num) (by omega) hl hc
  replace hl : 3252 ≤ n := adv_sol n 3222 3251 (by norm_num) (by omega) hl hc
  replace hl : 3272 ≤ n := adv_sol n 3252 3271 (by norm_num) (by omega) hl hc
  replace hl : 3302 ≤ n := adv_sol n 3272 3301 (by norm_num) (by omega) hl hc
  replace hl : 3332 ≤ n := adv_sol n 3302 3331 (by norm_num) (by omega) hl hc
  replace hl : 3362 ≤ n := adv_sol n 3332 3361 (by norm_num) (by omega) hl hc
  replace hl : 3392 ≤ n := adv_sol n 3362 3391 (by norm_num) (by omega) hl hc
  replace hl : 3414 ≤ n := adv_sol n 3392 3413 (by norm_num) (by omega) hl hc
  replace hl : 3434 ≤ n := adv_sol n 3414 3433 (by norm_num) (by omega) hl hc
  replace hl : 3464 ≤ n := adv_sol n 3434 3463 (by norm_num) (by omega) hl hc
  replace hl : 3492 ≤ n := adv_sol n 3464 3491 (by norm_num) (by omega) hl hc
  replace hl : 3518 ≤ n := adv_sol n 3492 3517 (by norm_num) (by omega) hl hc
  replace hl : 3548 ≤ n := adv_sol n 3518 3547 (by norm_num) (by omega) hl hc
  replace hl : 3572 ≤ n := adv_sol n 3548 3571 (by norm_num) (by omega) hl hc
  replace hl : 3594 ≤ n := adv_sol n 3572 3593 (by norm_num) (by omega) hl hc
  replace hl : 3624 ≤ n := adv_sol n 3594 3623 (by norm_num) (by omega) hl hc
  replace hl : 3644 ≤ n := adv_sol n 3624 3643 (by norm_num) (by omega) hl hc
  replace hl : 3674 ≤ n := adv_sol n 3644 3673 (by norm_num) (by omega) hl hc
  replace hl : 3702 ≤ n := adv_sol n 3674 3701 (by norm_num) (by omega) hl hc
  replace hl : 3728 ≤ n := adv_sol n 3702 3727 (by norm_num) (by omega) hl hc
  replace hl : 3740 ≤ n := adv_sol n 3728 3739 (by norm_num) (by omega) hl hc
  replace hl : 3770 ≤ n := adv_sol n 3740 3769 (by norm_num) (by omega) hl hc
  replace hl : 3798 ≤ n := adv_sol n 3770 3797 (by norm_num) (by omega) hl hc
  replace hl : 3824 ≤ n := adv_sol n 3798 3823 (by norm_num) (by omega) hl hc
  replace hl : 3854 ≤ n := adv_sol n 3824 3853 (by norm_num) (by omega) hl hc
  replace hl : 3882 ≤ n := adv_sol n 3854 3881 (by norm_num) (by omega) hl hc
  replace hl : 3912 ≤ n := adv_sol n 3882 3911 (by norm_num) (by omega) hl hc
  replace hl : 3932 ≤ n := adv_sol n 3912 3931 (by norm_num) (by omega) hl hc
  replace hl : 3948 ≤ n := adv_sol n 3932 3947 (by norm_num) (by omega) hl hc
  replace hl : 3968 ≤ n := adv_sol n 3948 3967 (by norm_num) (by omega) hl hc
  replace hl : 3990 ≤ n := adv_sol n 3968 3989 (by norm_num) (by omega) hl hc
  replace hl : 4020 ≤ n := adv_sol n 3990 4019 (by norm_num) (by omega) hl hc
  replace hl : 4050 ≤ n := adv_sol n 4020 4049 (by norm_num) (by omega) hl hc
  replace hl : 4080 ≤ n := adv_sol n 4050 4079 (by norm_num) (by omega) hl hc
  replace hl : 4100 ≤ n := adv_sol n 4080 4099 (by norm_num) (by omega) hl hc
  replace hl : 4130 ≤ n := adv_sol n 4100 4129 (by norm_num) (by omega) hl hc
  replace hl : 4160 ≤ n := adv_sol n 4130 4159 (by norm_num) (by omega) hl hc
  replace hl : 4178 ≤ n := adv_sol n 4160 4177 (by norm_num) (by omega) hl hc
  replace hl : 4202 ≤ n := adv_sol n 4178 4201 (by norm_num) (by omega) hl hc
  replace hl : 4232 ≤ n := adv_sol n 4202 4231 (by norm_num) (by omega) hl hc
  replace hl : 4262 ≤ n := adv_sol n 4232 4261 (by norm_num) (by omega) hl hc
  replace hl : 4290 ≤ n := adv_sol n 4262 4289 (by norm_num) (by omega) hl hc
  replace hl : 4298 ≤ n := adv_sol n 4290 4297 (by norm_num) (by omega) hl hc
  replace hl : 4328 ≤ n := adv_sol n 4298 4327 (by norm_num) (by omega) hl hc
  replace hl : 4358 ≤ n := adv_sol n 4328 4357 (by norm_num) (by omega) hl hc
  replace hl : 4374 ≤ n := adv_sol n 4358 4373 (by norm_num) (by omega) hl hc
  replace hl : 4398 ≤ n := adv_sol n 4374 4397 (by norm_num) (by omega) hl hc
  replace hl : 4424 ≤ n := adv_sol n 4398 4423 (by norm_num) (by omega) hl hc
  replace hl : 4452 ≤ n := adv_sol n 4424 4451 (by norm_num) (by omega) hl hc
  replace hl : 4482 ≤ n := adv_sol n 4452 4481 (by norm_num) (by omega) hl hc
  replace hl : 4508 ≤ n := adv_sol n 4482 4507 (by norm_num) (by omega) hl hc
  replace hl : 4524 ≤ n := adv_sol n 4508 4523 (by norm_num) (by omega) hl hc
  replace hl : 4550 ≤ n := adv_sol n 4524 4549 (by norm_num) (by omega) hl hc
  replace hl : 4568 ≤ n := adv_sol n 4550 4567 (by norm_num) (by omega) hl hc
  replace hl : 4598 ≤ n := adv_sol n 4568 4597 (by norm_num) (by omega) hl hc
  replace hl : 4622 ≤ n := adv_sol n 4598 4621 (by norm_num) (by omega) hl hc
  replace hl : 4652 ≤ n := adv_sol n 4622 4651 (by norm_num) (by omega) hl hc
  replace hl : 4680 ≤ n := adv_sol n 4652 4679 (by norm_num) (by omega) hl hc
  replace hl : 4704 ≤ n := adv_sol n 4680 4703 (by norm_num) (by omega) hl hc
  replace hl : 4734 ≤ n := adv_sol n 4704 4733 (by norm_num) (by omega) hl hc
  replace hl : 4760 ≤ n := adv_sol n 4734 4759 (by norm_num) (by omega) hl hc
  replace hl : 4790 ≤ n := adv_sol n 4760 4789 (by norm_num) (by omega) hl hc
  replace hl : 4818 ≤ n := adv_sol n 4790 4817 (by norm_num) (by omega) hl hc
  replace hl : 4832 ≤ n := adv_sol n 4818 4831 (by norm_num) (by omega) hl hc
  replace hl : 4862 ≤ n := adv_sol n 4832 4861 (by norm_num) (by omega) hl hc
  replace hl : 4890 ≤ n := adv_sol n 4862 4889 (by norm_num) (by omega) hl hc
  replace hl : 4920 ≤ n := adv_sol n 4890 4919 (by norm_num) (by omega) hl hc
  replace hl : 4944 ≤ n := adv_sol n 4920 4943 (by norm_num) (by omega) hl hc
  replace hl : 4974 ≤ n := adv_sol n 4944 4973 (by norm_num) (by omega) hl hc
  replace hl : 5004 ≤ n := adv_sol n 4974 5003 (by norm_num) (by omega) hl hc
  replace hl : 5024 ≤ n := adv_sol n 5004 5023 (by norm_num) (by omega) hl hc
  replace hl : 5052 ≤ n := adv_sol n 5024 5051 (by norm_num) (by omega) hl hc
  replace hl : 5082 ≤ n := adv_sol n 5052 5081 (by norm_num) (by omega) hl hc
  replace hl : 5108 ≤ n := adv_sol n 5082 5107 (by norm_num) (by omega) hl hc
  replace hl : 5120 ≤ n := adv_sol n 5108 5119 (by norm_num) (by omega) hl hc
  replace hl : 5148 ≤ n := adv_sol n 5120 5147 (by norm_num) (by omega) hl hc
  replace hl : 5172 ≤ n := adv_sol n 5148 5171 (by norm_num) (by omega) hl hc
  replace hl : 5198 ≤ n := adv_sol n 5172 5197 (by norm_num) (by omega) hl hc
  replace hl : 5228 ≤ n := adv_sol n 5198 5227 (by norm_num) (by omega) hl hc
  replace hl : 5238 ≤ n := adv_sol n 5228 5237 (by norm_num) (by omega) hl hc
  replace hl : 5262 ≤ n := adv_sol n 5238 5261 (by norm_num) (by omega) hl hc
  replace hl : 5282 ≤ n := adv_sol n 5262 5281 (by norm_num) (by omega) hl hc
  replace hl : 5310 ≤ n := adv_sol n 5282 5309 (by norm_num) (by omega) hl hc
  replace hl : 5334 ≤ n := adv_sol n 5310 5333 (by norm_num) (by omega) hl hc
  replace hl : 5352 ≤ n := adv_sol n 5334 5351 (by norm_num) (by omega) hl hc
  replace hl : 5382 ≤ n := adv_sol n 5352 5381 (by norm_num) (by omega) hl hc
  replace hl : 5408 ≤ n := adv_sol n 5382 5407 (by norm_num) (by omega) hl hc
  replace hl : 5438 ≤ n := adv_sol n 5408 5437 (by norm_num) (by omega) hl hc
  replace hl : 5450 ≤ n := adv_sol n 5438 5449 (by norm_num) (by omega) hl hc
  replace hl : 5480 ≤ n := adv_sol n 5450 5479 (by norm_num) (by omega) hl hc
  replace hl : 5508 ≤ n := adv_sol n 5480 5507 (by norm_num) (by omega) hl hc
  replace hl : 5532 ≤ n := adv_sol n 5508 5531 (by norm_num) (by omega) hl hc
  replace hl : 5558 ≤ n := adv_sol n 5532 5557 (by norm_num) (by omega) hl hc
  replace hl : 5582 ≤ n := adv_sol n 5558 5581 (by norm_num) (by omega) hl hc
  replace hl : 5592 ≤ n := adv_sol n 5582 5591 (by norm_num) (by omega) hl hc
  by_cases h1 : n ≤ 5593
  · refine run1_sol n k (by omega) ?_
    by_contra hh
    exact hend 0 5623 (by norm_num) (by omega) (by omega)
  replace hl : 5594 ≤ n := by omega
  replace hl : 5624 ≤ n := adv_sol n 5594 5623 (by norm_num) (by omega) hl hc
  replace hl : 5654 ≤ n := adv_sol n 5624 5653 (by norm_num) (by omega) hl hc
  replace hl : 5684 ≤ n := adv_sol n 5654 5683 (by norm_num) (by omega) hl hc
  replace hl : 5712 ≤ n := adv_sol n 5684 5711 (by norm_num) (by omega) hl hc
  replace hl : 5742 ≤ n := adv_sol n 5712 5741 (by norm_num) (by omega) hl hc
  replace hl : 5750 ≤ n := adv_sol n 5742 5749 (by norm_num) (by omega) hl hc
  replace hl : 5780 ≤ n := adv_sol n 5750 5779 (by norm_num) (by omega) hl hc
  replace hl : 5808 ≤ n := adv_sol n 5780 5807 (by norm_num) (by omega) hl hc
  replace hl : 5828 ≤ n := adv_sol n 5808 5827 (by norm_num) (by omega) hl hc
  replace hl : 5858 ≤ n := adv_sol n 5828 5857 (by norm_num) (by omega) hl hc
  replace hl : 5882 ≤ n := adv_sol n 5858 5881 (by norm_num) (by omega) hl hc
  replace hl : 5904 ≤ n := adv_sol n 5882 5903 (by norm_num) (by omega) hl hc
  replace hl : 5928 ≤ n := adv_sol n 5904 5927 (by norm_num) (by omega) hl hc
  replace hl : 5954 ≤ n := adv_sol n 5928 5953 (by norm_num) (by omega) hl hc
  replace hl : 5982 ≤ n := adv_sol n 5954 5981 (by norm_num) (by omega) hl hc
  replace hl : 6012 ≤ n := adv_sol n 5982 6011 (by norm_num) (by omega) hl hc
  replace hl : 6038 ≤ n := adv_sol n 6012 6037 (by norm_num) (by omega) hl hc
  replace hl : 6068 ≤ n := adv_sol n 6038 6067 (by norm_num) (by omega) hl hc
  replace hl : 6092 ≤ n := adv_sol n 6068 6091 (by norm_num) (by omega) hl hc
  replace hl : 6122 ≤ n := adv_sol n 6092 6121 (by norm_num) (by omega) hl hc
  replace hl : 6152 ≤ n := adv_sol n 6122 6151 (by norm_num) (by omega) hl hc
  replace hl : 6174 ≤ n := adv_sol n 6152 6173 (by norm_num) (by omega) hl hc
  replace hl : 6204 ≤ n := adv_sol n 6174 6203 (by norm_num) (by omega) hl hc
  replace hl : 6230 ≤ n := adv_sol n 6204 6229 (by norm_num) (by omega) hl hc
  replace hl : 6258 ≤ n := adv_sol n 6230 6257 (by norm_num) (by omega) hl hc
  replace hl : 6288 ≤ n := adv_sol n 6258 6287 (by norm_num) (by omega) hl hc
  replace hl : 6318 ≤ n := adv_sol n 6288 6317 (by norm_num) (by omega) hl hc
  replace hl : 6344 ≤ n := adv_sol n 6318 6343 (by norm_num) (by omega) hl hc
  replace hl : 6374 ≤ n := adv_sol n 6344 6373 (by norm_num) (by omega) hl hc
  replace hl : 6398 ≤ n := adv_sol n 6374 6397 (by norm_num) (by omega) hl hc
  replace hl : 6428 ≤ n := adv_sol n 6398 6427 (by norm_num) (by omega) hl hc
  replace hl : 6452 ≤ n := adv_sol n 6428 6451 (by norm_num) (by omega) hl hc
  replace hl : 6482 ≤ n := adv_sol n 6452 6481 (by norm_num) (by omega) hl hc
  replace hl : 6492 ≤ n := adv_sol n 6482 6491 (by norm_num) (by omega) hl hc
  replace hl : 6522 ≤ n := adv_sol n 6492 6521 (by norm_num) (by omega) hl hc
  replace hl : 6552 ≤ n := adv_sol n 6522 6551 (by norm_num) (by omega) hl hc
  replace hl : 6582 ≤ n := adv_sol n 6552 6581 (by norm_num) (by omega) hl hc
  replace hl : 6608 ≤ n := adv_sol n 6582 6607 (by norm_num) (by omega) hl hc
  replace hl : 6638 ≤ n := adv_sol n 6608 6637 (by norm_num) (by omega) hl hc
  replace hl : 6662 ≤ n := adv_sol n 6638 6661 (by norm_num) (by omega) hl hc
  replace hl : 6692 ≤ n := adv_sol n 6662 6691 (by norm_num) (by omega) hl hc
  replace hl : 6720 ≤ n := adv_sol n 6692 6719 (by norm_num) (by omega) hl hc
  replace hl : 6738 ≤ n := adv_sol n 6720 6737 (by norm_num) (by omega) hl hc
  replace hl : 6764 ≤ n := adv_sol n 6738 6763 (by norm_num) (by omega) hl hc
  replace hl : 6794 ≤ n := adv_sol n 6764 6793 (by norm_num) (by omega) hl hc
  replace hl : 6824 ≤ n := adv_sol n 6794 6823 (by norm_num) (by omega) hl hc
  replace hl : 6842 ≤ n := adv_sol n 6824 6841 (by norm_num) (by omega) hl hc
  replace hl : 6872 ≤ n := adv_sol n 6842 6871 (by norm_num) (by omega) hl hc
  replace hl : 6900 ≤ n := adv_sol n 6872 6899 (by norm_num) (by omega) hl hc
  replace hl : 6918 ≤ n := adv_sol n 6900 6917 (by norm_num) (by omega) hl hc
  replace hl : 6948 ≤ n := adv_sol n 6918 6947 (by norm_num) (by omega) hl hc
  replace hl : 6978 ≤ n := adv_sol n 6948 6977 (by norm_num) (by omega) hl hc
  replace hl : 7002 ≤ n := adv_sol n 6978 7001 (by norm_num) (by omega) hl hc
  replace hl : 7028 ≤ n := adv_sol n 7002 7027 (by norm_num) (by omega) hl hc
  replace hl : 7058 ≤ n := adv_sol n 7028 7057 (by norm_num) (by omega) hl hc
  replace hl : 7080 ≤ n := adv_sol n 7058 7079 (by norm_num) (by omega) hl hc
  replace hl : 7110 ≤ n := adv_sol n 7080 7109 (by norm_num) (by omega) hl hc
  replace hl : 7130 ≤ n := adv_sol n 7110 7129 (by norm_num) (by omega) hl hc
  replace hl : 7160 ≤ n := adv_sol n 7130 7159 (by norm_num) (by omega) hl hc
  replace hl : 7188 ≤ n := adv_sol n 7160 7187 (by norm_num) (by omega) hl hc
  replace hl : 7214 ≤ n := adv_sol n 7188 7213 (by norm_num) (by omega) hl hc
  replace hl : 7244 ≤ n := adv_sol n 7214 7243 (by norm_num) (by omega) hl hc
  replace hl : 7254 ≤ n := adv_sol n 7244 7253 (by norm_num) (by omega) hl hc
  replace hl : 7284 ≤ n := adv_sol n 7254 7283 (by norm_num) (by omega) hl hc
  replace hl : 7310 ≤ n := adv_sol n 7284 7309 (by norm_num) (by omega) hl hc
  replace hl : 7334 ≤ n := adv_sol n 7310 7333 (by norm_num) (by omega) hl hc
  replace hl : 7352 ≤ n := adv_sol n 7334 7351 (by norm_num) (by omega) hl hc
  replace hl : 7370 ≤ n := adv_sol n 7352 7369 (by norm_num) (by omega) hl hc
  replace hl : 7394 ≤ n := adv_sol n 7370 7393 (by norm_num) (by omega) hl hc
  replace hl : 7418 ≤ n := adv_sol n 7394 7417 (by norm_num) (by omega) hl hc
  replace hl : 7434 ≤ n := adv_sol n 7418 7433 (by norm_num) (by omega) hl hc
  replace hl : 7460 ≤ n := adv_sol n 7434 7459 (by norm_num) (by omega) hl hc
  replace hl : 7490 ≤ n := adv_sol n 7460 7489 (by norm_num) (by omega) hl hc
  replace hl : 7518 ≤ n := adv_sol n 7490 7517 (by norm_num) (by omega) hl hc
  replace hl : 7548 ≤ n := adv_sol n 7518 7547 (by norm_num) (by omega) hl hc
  replace hl : 7578 ≤ n := adv_sol n 7548 7577 (by norm_num) (by omega) hl hc
  replace hl : 7608 ≤ n := adv_sol n 7578 7607 (by norm_num) (by omega) hl hc
  replace hl : 7622 ≤ n := adv_sol n 7608 7621 (by norm_num) (by omega) hl hc
  replace hl : 7650 ≤ n := adv_sol n 7622 7649 (by norm_num) (by omega) hl hc
  replace hl : 7674 ≤ n := adv_sol n 7650 7673 (by norm_num) (by omega) hl hc
  replace hl : 7704 ≤ n := adv_sol n 7674 7703 (by norm_num) (by omega) hl hc
  replace hl : 7728 ≤ n := adv_sol n 7704 7727 (by norm_num) (by omega) hl hc
  replace hl : 7758 ≤ n := adv_sol n 7728 7757 (by norm_num) (by omega) hl hc
  replace hl : 7760 ≤ n := adv_sol n 7758 7759 (by norm_num) (by omega) hl hc
  replace hl : 7790 ≤ n := adv_sol n 7760 7789 (by norm_num) (by omega) hl hc
  replace hl : 7818 ≤ n := adv_sol n 7790 7817 (by norm_num) (by omega) hl hc
  replace hl : 7842 ≤ n := adv_sol n 7818 7841 (by norm_num) (by omega) hl hc
  replace hl : 7868 ≤ n := adv_sol n 7842 7867 (by norm_num) (by omega) hl hc
  replace hl : 7884 ≤ n := adv_sol n 7868 7883 (by norm_num) (by omega) hl hc
  replace hl : 7908 ≤ n := adv_sol n 7884 7907 (by norm_num) (by omega) hl hc
  replace hl : 7938 ≤ n := adv_sol n 7908 7937 (by norm_num) (by omega) hl hc
  replace hl : 7964 ≤ n := adv_sol n 7938 7963 (by norm_num) (by omega) hl hc
  replace hl : 7994 ≤ n := adv_sol n 7964 7993 (by norm_num) (by omega) hl hc
  replace hl : 8018 ≤ n := adv_sol n 7994 8017 (by norm_num) (by omega) hl hc
  replace hl : 8040 ≤ n := adv_sol n 8018 8039 (by norm_num) (by omega) hl hc
  replace hl : 8070 ≤ n := adv_sol n 8040 8069 (by norm_num) (by omega) hl hc
  replace hl : 8094 ≤ n := adv_sol n 8070 8093 (by norm_num) (by omega) hl hc
  replace hl : 8124 ≤ n := adv_sol n 8094 8123 (by norm_num) (by omega) hl hc
  replace hl : 8148 ≤ n := adv_sol n 8124 8147 (by norm_num) (by omega) hl hc
  replace hl : 8172 ≤ n := adv_sol n 8148 8171 (by norm_num) (by omega) hl hc
  replace hl : 8192 ≤ n := adv_sol n 8172 8191 (by norm_num) (by omega) hl hc
  replace hl : 8222 ≤ n := adv_sol n 8192 8221 (by norm_num) (by omega) hl hc
  replace hl : 8244 ≤ n := adv_sol n 8222 8243 (by norm_num) (by omega) hl hc
  replace hl : 8274 ≤ n := adv_sol n 8244 8273 (by norm_num) (by omega) hl hc
  replace hl : 8298 ≤ n := adv_sol n 8274 8297 (by norm_num) (by omega) hl hc
  replace hl : 8318 ≤ n := adv_sol n 8298 8317 (by norm_num) (by omega) hl hc
  replace hl : 8330 ≤ n := adv_sol n 8318 8329 (by norm_num) (by omega) hl hc
  replace hl : 8354 ≤ n := adv_sol n 8330 8353 (by norm_num) (by omega) hl hc
  replace hl : 8378 ≤ n := adv_sol n 8354 8377 (by norm_num) (by omega) hl hc
  replace hl : 8390 ≤ n := adv_sol n 8378 8389 (by norm_num) (by omega) hl hc
  replace hl : 8420 ≤ n := adv_sol n 8390 8419 (by norm_num) (by omega) hl hc
  replace hl : 8448 ≤ n := adv_sol n 8420 8447 (by norm_num) (by omega) hl hc
  replace hl : 8468 ≤ n := adv_sol n 8448 8467 (by norm_num) (by omega) hl hc
  by_cases h2 : n ≤ 8471
  · refine run2_sol n k (by omega) ?_
    by_contra hh
    exact hend 0 8501 (by norm_num) (by omega) (by omega)
  replace hl : 8472 ≤ n := by omega
  replace hl : 8502 ≤ n := adv_sol n 8472 8501 (by norm_num) (by omega) hl hc
  replace hl : 8528 ≤ n := adv_sol n 8502 8527 (by norm_num) (by omega) hl hc
  replace hl : 8544 ≤ n := adv_sol n 8528 8543 (by norm_num) (by omega) hl hc
  replace hl : 8574 ≤ n := adv_sol n 8544 8573 (by norm_num) (by omega) hl hc
  replace hl : 8600 ≤ n := adv_sol n 8574 8599 (by norm_num) (by omega) hl hc
  replace hl : 8630 ≤ n := adv_sol n 8600 8629 (by norm_num) (by omega) hl hc
  replace hl : 8648 ≤ n := adv_sol n 8630 8647 (by norm_num) (by omega) hl hc
  replace hl : 8678 ≤ n := adv_sol n 8648 8677 (by norm_num) (by omega) hl hc
  replace hl : 8708 ≤ n := adv_sol n 8678 8707 (by norm_num) (by omega) hl hc
  replace hl : 8738 ≤ n := adv_sol n 8708 8737 (by norm_num) (by omega) hl hc
  replace hl : 8762 ≤ n := adv_sol n 8738 8761 (by norm_num) (by omega) hl hc
  replace hl : 8784 ≤ n := adv_sol n 8762 8783 (by norm_num) (by omega) hl hc
  replace hl : 8808 ≤ n := adv_sol n 8784 8807 (by norm_num) (by omega) hl hc
  replace hl : 8838 ≤ n := adv_sol n 8808 8837 (by norm_num) (by omega) hl hc
  replace hl : 8868 ≤ n := adv_sol n 8838 8867 (by norm_num) (by omega) hl hc
  replace hl : 8894 ≤ n := adv_sol n 8868 8893 (by norm_num) (by omega) hl hc
  replace hl : 8924 ≤ n := adv_sol n 8894 8923 (by norm_num) (by omega) hl hc
  replace hl : 8952 ≤ n := adv_sol n 8924 8951 (by norm_num) (by omega) hl hc
  replace hl : 8972 ≤ n := adv_sol n 8952 8971 (by norm_num) (by omega) hl hc
  replace hl : 9002 ≤ n := adv_sol n 8972 9001 (by norm_num) (by omega) hl hc
  replace hl : 9030 ≤ n := adv_sol n 9002 9029 (by norm_num) (by omega) hl hc
  replace hl : 9060 ≤ n := adv_sol n 9030 9059 (by norm_num) (by omega) hl hc
  replace hl : 9068 ≤ n := adv_sol n 9060 9067 (by norm_num) (by omega) hl hc
  replace hl : 9092 ≤ n := adv_sol n 9068 9091 (by norm_num) (by omega) hl hc
  replace hl : 9110 ≤ n := adv_sol n 9092 9109 (by norm_num) (by omega) hl hc
  replace hl : 9138 ≤ n := adv_sol n 9110 9137 (by norm_num) (by omega) hl hc
  replace hl : 9162 ≤ n := adv_sol n 9138 9161 (by norm_num) (by omega) hl hc
  replace hl : 9188 ≤ n := adv_sol n 9162 9187 (by norm_num) (by omega) hl hc
  replace hl : 9210 ≤ n := adv_sol n 9188 9209 (by norm_num) (by omega) hl hc
  replace hl : 9240 ≤ n := adv_sol n 9210 9239 (by norm_num) (by omega) hl hc
  replace hl : 9258 ≤ n := adv_sol n 9240 9257 (by norm_num) (by omega) hl hc
  replace hl : 9284 ≤ n := adv_sol n 9258 9283 (by norm_num) (by omega) hl hc
  replace hl : 9312 ≤ n := adv_sol n 9284 9311 (by norm_num) (by omega) hl hc
  replace hl : 9342 ≤ n := adv_sol n 9312 9341 (by norm_num) (by omega) hl hc
  replace hl : 9372 ≤ n := adv_sol n 9342 9371 (by norm_num) (by omega) hl hc
  replace hl : 9398 ≤ n := adv_sol n 9372 9397 (by norm_num) (by omega) hl hc
  replace hl : 9422 ≤ n := adv_sol n 9398 9421 (by norm_num) (by omega) hl hc
  replace hl : 9440 ≤ n := adv_sol n 9422 9439 (by norm_num) (by omega) hl hc
  replace hl : 9468 ≤ n := adv_sol n 9440 9467 (by norm_num) (by omega) hl hc
  replace hl : 9498 ≤ n := adv_sol n 9468 9497 (by norm_num) (by omega) hl hc
  replace hl : 9522 ≤ n := adv_sol n 9498 9521 (by norm_num) (by omega) hl hc
  replace hl : 9552 ≤ n := adv_sol n 9522 9551 (by norm_num) (by omega) hl hc
  by_cases h3 : n ≤ 9557
  · refine run3_sol n k (by omega) ?_
    by_contra hh
    exact hend 0 9587 (by norm_num) (by omega) (by omega)
  replace hl : 9558 ≤ n := by omega
  replace hl : 9588 ≤ n := adv_sol n 9558 9587 (by norm_num) (by omega) hl hc
  replace hl : 9614 ≤ n := adv_sol n 9588 9613 (by norm_num) (by omega) hl hc
  replace hl : 9644 ≤ n := adv_sol n 9614 9643 (by norm_num) (by omega) hl hc
  replace hl : 9662 ≤ n := adv_sol n 9644 9661 (by norm_num) (by omega) hl hc
  replace hl : 9690 ≤ n := adv_sol n 9662 9689 (by norm_num) (by omega) hl hc
  replace hl : 9720 ≤ n := adv_sol n 9690 9719 (by norm_num) (by omega) hl hc
  replace hl : 9750 ≤ n := adv_sol n 9720 9749 (by norm_num) (by omega) hl hc
  replace hl : 9770 ≤ n := adv_sol n 9750 9769 (by norm_num) (by omega) hl hc
  replace hl : 9792 ≤ n := adv_sol n 9770 9791 (by norm_num) (by omega) hl hc
  replace hl : 9818 ≤ n := adv_sol n 9792 9817 (by norm_num) (by omega) hl hc
  replace hl : 9840 ≤ n := adv_sol n 9818 9839 (by norm_num) (by omega) hl hc
  replace hl : 9860 ≤ n := adv_sol n 9840 9859 (by norm_num) (by omega) hl hc
  replace hl : 9888 ≤ n := adv_sol n 9860 9887 (by norm_num) (by omega) hl hc
  replace hl : 9908 ≤ n := adv_sol n 9888 9907 (by norm_num) (by omega) hl hc
  replace hl : 9932 ≤ n := adv_sol n 9908 9931 (by norm_num) (by omega) hl hc
  replace hl : 9950 ≤ n := adv_sol n 9932 9949 (by norm_num) (by omega) hl hc
  replace hl : 9974 ≤ n := adv_sol n 9950 9973 (by norm_num) (by omega) hl hc
  by_cases h4 : n ≤ 9977
  · refine run4_sol n k (by omega) ?_
    by_contra hh
    exact hend 0 10007 (by norm_num) (by omega) (by omega)
  replace hl : 9978 ≤ n := by omega
  replace hl : 10008 ≤ n := adv_sol n 9978 10007 (by norm_num) (by omega) hl hc
  omega
