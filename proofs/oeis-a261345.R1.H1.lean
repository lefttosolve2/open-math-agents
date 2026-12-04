import OMAReductions.R_oeis_a261345_R1

-- Step oeis-a261345.R1.H1: hypothesis H1 of reduction oeis-a261345.R1
-- Credit: @walterreade

open OMA.S_oeis_a261345

namespace OeisA261345H1

private def pairs : List (ℕ × ℕ) :=
  [(2, 1), (5, 2), (17, 4), (13, 5), (37, 6), (41, 9), (101, 10), (61, 11), (29, 12), (197, 14), (113, 15), (257, 16), (181, 19), (401, 20), (97, 22), (53, 23), (577, 24), (313, 25), (677, 26), (73, 27), (157, 28), (421, 29), (109, 33), (89, 34), (613, 35), (1297, 36), (137, 37), (761, 39), (1601, 40), (353, 42), (149, 44), (1013, 45), (461, 48), (1201, 49), (1301, 51), (541, 52), (281, 53), (2917, 54), (3137, 56), (673, 58), (1741, 59), (277, 60), (1861, 61), (769, 62), (397, 63), (241, 64), (2113, 65), (4357, 66), (449, 67), (2381, 69), (2521, 71), (5477, 74), (593, 77), (1217, 78), (3121, 79), (173, 80), (193, 81), (269, 82), (7057, 84), (3613, 85), (569, 86), (757, 87), (1549, 88), (233, 89), (8101, 90), (1693, 92), (8837, 94), (4513, 95), (709, 96), (941, 97), (5101, 101), (2081, 102), (1061, 103), (373, 104), (661, 106), (229, 107), (2333, 108), (457, 109), (12101, 110), (1277, 113), (317, 114), (389, 115), (13457, 116), (557, 118), (14401, 120), (7321, 121), (15377, 124), (601, 125), (15877, 126), (1613, 127), (16901, 130), (8581, 131), (17957, 134), (701, 135), (349, 136), (1877, 137), (293, 138), (9661, 139), (1153, 140), (9941, 141), (409, 143), (10513, 145), (21317, 146), (2161, 147), (337, 148), (653, 149), (22501, 150), (877, 151), (4621, 152), (2341, 153), (641, 154), (24337, 156), (4993, 158), (12641, 159), (25601, 160), (997, 161), (2657, 163), (2069, 164), (13613, 165), (1621, 166), (2789, 167), (1129, 168), (14281, 169), (28901, 170), (14621, 171), (15313, 175), (30977, 176), (6337, 178), (433, 179), (32401, 180), (16381, 181), (33857, 184), (1193, 186), (7069, 188), (2777, 190), (617, 194), (19013, 195), (937, 196), (3881, 197), (7841, 198), (19801, 199)]

private def certPrimes : List ℕ :=
  [2, 5, 13, 17, 29, 37, 41, 53, 61, 73, 89, 97, 101, 109, 113, 137, 149, 157, 173, 181, 193, 197, 229, 233, 241, 257, 269, 277, 281, 293, 313, 317, 337, 349, 353, 373, 389, 397, 401, 409, 421, 433, 449, 457, 461, 541, 557, 569, 577, 593, 601, 613, 617, 641, 653, 661, 673, 677, 701, 709, 757, 761, 769, 877, 937, 941, 997, 1013, 1061, 1129, 1153, 1193, 1201, 1217, 1277, 1297, 1301, 1549, 1601, 1613, 1621, 1693, 1741, 1861, 1877, 2069, 2081, 2113, 2161, 2333, 2341, 2381, 2521, 2657, 2777, 2789, 2917, 3121, 3137, 3613, 3881, 4357, 4513, 4621, 4993, 5101, 5477, 6337, 7057, 7069, 7321, 7841, 8101, 8581, 8837, 9661, 9941, 10513, 12101, 12641, 13457, 13613, 14281, 14401, 14621, 15313, 15377, 15877, 16381, 16901, 17957, 19013, 19801, 21317, 22501, 24337, 25601, 28901, 30977, 32401, 33857]

private lemma all_prime_cons {p : ℕ} {ps : List ℕ} (hp : p.Prime) (hps : ∀ x ∈ ps, x.Prime) :
    ∀ x ∈ p :: ps, x.Prime := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact hp
  · exact hps x hx

private lemma certPrimes_prime : ∀ x ∈ certPrimes, x.Prime := by
  unfold certPrimes
  repeat refine all_prime_cons (by norm_num) ?_
  intro x hx
  cases hx

private lemma pairs_nodup : (pairs.map Prod.fst).Nodup := by decide +kernel

private lemma pairs_ok :
    pairs.all (fun pk =>
      certPrimes.contains pk.1 && 1 ≤ pk.2 && (pk.2 ^ 2 + 1) % pk.1 == 0) = true := by decide +kernel

private def countUpTo (n : ℕ) : ℕ :=
  (pairs.filter (fun pk => pk.2 ≤ n)).length

private lemma counts_ok :
    (List.range 200).all (fun i =>
      let n := i + 1
      0 < countUpTo n && 5 * n ≤ 8 * countUpTo n) = true := by decide +kernel

private lemma list_len_le_card {α : Type*} [DecidableEq α] (S : Finset α) :
    ∀ l : List α, l.Nodup → (∀ x ∈ l, x ∈ S) → l.length ≤ S.card := by
  intro l hnd hsub
  have h1 : l.toFinset ⊆ S := fun x hx => hsub x (List.mem_toFinset.mp hx)
  rw [← List.toFinset_card_of_nodup hnd]
  exact Finset.card_le_card h1

private lemma countUpTo_le_a_aux (L : List (ℕ × ℕ)) (C : List ℕ)
    (hC : ∀ x ∈ C, x.Prime)
    (hndL : (L.map Prod.fst).Nodup)
    (hokL : L.all (fun pk => C.contains pk.1 && 1 ≤ pk.2 && (pk.2 ^ 2 + 1) % pk.1 == 0) = true)
    (n : ℕ) : (L.filter (fun pk => pk.2 ≤ n)).length ≤ a n := by
  unfold a
  set fl := L.filter (fun pk => pk.2 ≤ n)
  have hnd : (fl.map Prod.fst).Nodup := hndL.sublist (List.filter_sublist.map Prod.fst)
  have hsub : ∀ p ∈ fl.map Prod.fst, p ∈ (Finset.Icc 1 n).biUnion (fun k => (k ^ 2 + 1).primeFactors) := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨pk, hpk, rfl⟩
    rcases List.mem_filter.mp hpk with ⟨hmem, hle⟩
    have hok := List.all_eq_true.mp hokL pk hmem
    simp only [Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq, beq_iff_eq] at hok
    rcases hok with ⟨⟨hp_cert, hk1⟩, hmod⟩
    rw [Finset.mem_biUnion]
    refine ⟨pk.2, Finset.mem_Icc.mpr ⟨hk1, of_decide_eq_true hle⟩, ?_⟩
    exact Nat.mem_primeFactors.mpr ⟨hC _ hp_cert, Nat.dvd_of_mod_eq_zero hmod, Nat.succ_ne_zero _⟩
  rw [← List.length_map (f := Prod.fst)]
  exact list_len_le_card _ (fl.map Prod.fst) hnd hsub

private lemma countUpTo_le_a (n : ℕ) : countUpTo n ≤ a n :=
  countUpTo_le_a_aux pairs certPrimes certPrimes_prime pairs_nodup pairs_ok n

end OeisA261345H1

theorem OMA.solution : OMA.R_oeis_a261345_R1.H1 := by
  intro n h1 h200
  have h := List.all_eq_true.mp OeisA261345H1.counts_ok (n - 1) (List.mem_range.mpr (by omega))
  dsimp only at h
  have hneq : n - 1 + 1 = n := by omega
  rw [hneq] at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have hle := OeisA261345H1.countUpTo_le_a n
  have ha_pos : (0 : ℚ) < (a n : ℚ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_div_iff₀ ha_pos (by norm_num : (0 : ℚ) < 5)]
  have hnat : n * 5 ≤ 8 * a n := by omega
  exact_mod_cast hnat
