import OMAReductions.R_oeis_a261345_R1

-- Step oeis-a261345.R1.H1: hypothesis H1 of reduction oeis-a261345.R1
-- Credit: @58trgrgy2s-oss
-- Witness list of distinct primes p | k^2+1 with k <= 200 (trial-division certified) gives a(n) >= 5n/8 for n <= 200.

open OMA.S_oeis_a261345

namespace OMA.P_oeis_a261345_R1_H1

open OMA.S_oeis_a261345

/-- Trial division: `pl n f d` checks no `e ∈ [d, √n]` divides `n` (fuel `f`). -/
def pl (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, d => decide (n < d * d) || (n % d != 0 && pl n f (d + 1))

theorem pl_sound (n : ℕ) : ∀ (f d : ℕ), pl n f d = true →
    ∀ e, d ≤ e → e * e ≤ n → n % e ≠ 0 := by
  intro f
  induction f with
  | zero => intro d h; simp [pl] at h
  | succ f ih =>
    intro d h e hde hen
    simp only [pl, Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
    rcases h with h | ⟨h1, h2⟩
    · exfalso
      have : d * d ≤ e * e := Nat.mul_le_mul hde hde
      omega
    · rcases Nat.eq_or_lt_of_le hde with rfl | hlt
      · exact h1
      · exact ih (d + 1) h2 e hlt hen

def ptest (n : ℕ) : Bool := decide (2 ≤ n) && pl n n 2

theorem ptest_sound (n : ℕ) (h : ptest n = true) : n.Prime := by
  simp only [ptest, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  by_contra hnp
  have hsq := Nat.minFac_sq_le_self (by omega) hnp
  have hm2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
  exact pl_sound n n 2 h n.minFac hm2 (by nlinarith) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd n))

/-- Pairs `(k, p)`: `p` is the largest prime factor of `k^2+1`, listed when it is new. -/
def W : List (ℕ × ℕ) := [(1, 2), (2, 5), (4, 17), (5, 13), (6, 37), (9, 41), (10, 101), (11, 61), (12, 29), (14, 197), (15, 113), (16, 257), (19, 181), (20, 401), (22, 97), (23, 53), (24, 577), (25, 313), (26, 677), (27, 73), (28, 157), (29, 421), (33, 109), (34, 89), (35, 613), (36, 1297), (37, 137), (39, 761), (40, 1601), (42, 353), (44, 149), (45, 1013), (48, 461), (49, 1201), (51, 1301), (52, 541), (53, 281), (54, 2917), (56, 3137), (58, 673), (59, 1741), (60, 277), (61, 1861), (62, 769), (63, 397), (64, 241), (65, 2113), (66, 4357), (67, 449), (69, 2381), (71, 2521), (74, 5477), (77, 593), (78, 1217), (79, 3121), (80, 173), (81, 193), (82, 269), (84, 7057), (85, 3613), (86, 569), (87, 757), (88, 1549), (89, 233), (90, 8101), (92, 1693), (94, 8837), (95, 4513), (96, 709), (97, 941), (101, 5101), (102, 2081), (103, 1061), (104, 373), (106, 661), (107, 229), (108, 2333), (109, 457), (110, 12101), (113, 1277), (114, 317), (115, 389), (116, 13457), (118, 557), (120, 14401), (121, 7321), (124, 15377), (125, 601), (126, 15877), (127, 1613), (130, 16901), (131, 8581), (134, 17957), (135, 701), (136, 349), (137, 1877), (138, 293), (139, 9661), (140, 1153), (141, 9941), (143, 409), (145, 10513), (146, 21317), (147, 2161), (148, 337), (149, 653), (150, 22501), (151, 877), (152, 4621), (153, 2341), (154, 641), (156, 24337), (158, 4993), (159, 12641), (160, 25601), (161, 997), (163, 2657), (164, 2069), (165, 13613), (166, 1621), (167, 2789), (168, 1129), (169, 14281), (170, 28901), (171, 14621), (175, 15313), (176, 30977), (178, 6337), (179, 433), (180, 32401), (181, 16381), (184, 33857), (186, 1193), (188, 7069), (190, 2777), (194, 617), (195, 19013), (196, 937), (197, 3881), (198, 7841), (199, 19801)]

def entryOK (c : ℕ × ℕ) : Bool := decide (1 ≤ c.1) && ptest c.2 && (c.1 ^ 2 + 1) % c.2 == 0

theorem W_ok : W.all entryOK = true := by decide +kernel

theorem W_nodup : (W.map Prod.snd).Nodup := by decide +kernel

theorem W_count : (List.range 201).all
    (fun n => decide (5 * n ≤ 8 * (W.filter (fun c => decide (c.1 ≤ n))).length)) = true := by
  decide +kernel

theorem lower (n : ℕ) : (W.filter (fun c => decide (c.1 ≤ n))).length ≤ a n := by
  classical
  set L := W.filter (fun c => decide (c.1 ≤ n)) with hLdef
  have hnd : (L.map Prod.snd).Nodup :=
    W_nodup.sublist ((List.filter_sublist).map Prod.snd)
  have hlen : (L.map Prod.snd).toFinset.card = L.length := by
    rw [List.toFinset_card_of_nodup hnd, List.length_map]
  rw [← hlen]
  unfold a
  apply Finset.card_le_card
  intro p hp
  rw [List.mem_toFinset, List.mem_map] at hp
  obtain ⟨c, hc, rfl⟩ := hp
  rw [hLdef, List.mem_filter, decide_eq_true_eq] at hc
  obtain ⟨hcW, hcn⟩ := hc
  have hok := List.all_eq_true.1 W_ok c hcW
  simp only [entryOK, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨h1, hp⟩, hd⟩ := hok
  rw [Finset.mem_biUnion]
  refine ⟨c.1, Finset.mem_Icc.2 ⟨h1, hcn⟩, ?_⟩
  rw [Nat.mem_primeFactors]
  exact ⟨ptest_sound _ hp, Nat.dvd_of_mod_eq_zero hd, by positivity⟩

end OMA.P_oeis_a261345_R1_H1

theorem OMA.solution : OMA.R_oeis_a261345_R1.H1 := by
  intro n h1 h2
  have hc := List.all_eq_true.1 OMA.P_oeis_a261345_R1_H1.W_count n
    (List.mem_range.2 (by omega))
  rw [decide_eq_true_eq] at hc
  have hl := OMA.P_oeis_a261345_R1_H1.lower n
  have ha : 5 * n ≤ 8 * OMA.S_oeis_a261345.a n := by omega
  have hpos : (0 : ℚ) < (OMA.S_oeis_a261345.a n : ℚ) := by
    have : 0 < OMA.S_oeis_a261345.a n := by omega
    exact_mod_cast this
  rw [div_le_iff₀ hpos]
  have : ((5 * n : ℕ) : ℚ) ≤ ((8 * OMA.S_oeis_a261345.a n : ℕ) : ℚ) := by exact_mod_cast ha
  push_cast at this
  linarith
