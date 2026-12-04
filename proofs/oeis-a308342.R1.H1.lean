import OMAReductions.R_oeis_a308342_R1

-- Source of the target: merged reduction oeis-a308342.R1 (Apache-2.0).
open OMA.S_oeis_a308342

private theorem phi_square (x : ℕ) (hx : 0 < x) :
    (x ^ 2).totient = x * x.totient := by
  have h := Nat.totient_gcd_mul_totient_mul x x
  rw [Nat.gcd_self, ← sq] at h
  have hp := Nat.totient_pos.mpr hx
  nlinarith only [h, hp]

private theorem positive_of_witness {n x y z : ℕ} (h : P n x y z) : 0 < a n := by
  apply (Set.ncard_pos _).2
  · exact ⟨(x, y, z), h⟩
  · apply ((Set.finite_Iic (2 * n)).prod
        ((Set.finite_Iic (2 * n)).prod (Set.finite_Iic (2 * n)))).subset
    rintro ⟨i, j, k⟩ ⟨hi, hij, hjk, he⟩
    dsimp only at hi hij hjk he
    have hk : 0 < k := by omega
    rw [phi_square k hk] at he
    have hle : k ≤ k * k.totient :=
      Nat.le_mul_of_pos_right _ (Nat.totient_pos.mpr hk)
    change i ≤ 2 * n ∧ j ≤ 2 * n ∧ k ≤ 2 * n
    omega

-- Each entry gives a root and half the totient of its square.
private def entries : List (ℕ × ℕ) :=
  [(2, 1), (3, 3), (4, 4), (5, 10), (6, 6), (7, 21), (8, 16),
   (9, 27), (10, 20), (11, 55), (12, 24), (13, 78), (14, 42), (15, 60),
   (16, 64), (17, 136), (18, 54), (19, 171), (20, 80), (21, 126), (22, 110),
   (24, 96), (25, 250), (27, 243), (28, 168), (30, 120), (31, 465), (33, 330),
   (34, 272), (35, 420), (37, 666), (39, 468), (40, 320), (42, 252), (43, 903),
   (45, 540), (46, 506), (47, 1081), (48, 384), (49, 1029), (50, 500), (51, 816),
   (52, 624), (53, 1378), (57, 1026), (58, 812), (59, 1711), (61, 1830), (65, 1560),
   (66, 660), (67, 2211), (68, 1088), (69, 1518), (70, 840), (71, 2485), (72, 864),
   (73, 2628), (74, 1332), (77, 2310), (78, 936), (79, 3081), (80, 1280), (82, 1640),
   (83, 3403), (84, 1008), (85, 2720), (86, 1806), (88, 1760), (89, 3916), (91, 3276),
   (92, 2024), (93, 2790), (94, 2162), (95, 3420), (97, 4656), (98, 2058), (99, 2970),
   (103, 5253), (104, 2496), (105, 2520), (106, 2756), (107, 5671), (108, 1944), (113, 6328),
   (115, 5060), (116, 3248), (117, 4212), (119, 5712), (121, 6655)]

set_option maxRecDepth 4096 in
private theorem entries_valid :
    entries.all (fun p ↦ decide (0 < p.1 ∧ p.1 * p.1.totient = 2 * p.2)) = true := by
  decide +kernel

private def values := entries.map Prod.snd

private theorem realize {v : ℕ} (hv : v ∈ values) :
    ∃ x : ℕ, 0 < x ∧ (x ^ 2).totient = 2 * v := by
  obtain ⟨⟨x, u⟩, hp, rfl⟩ := List.mem_map.mp hv
  have he := List.all_eq_true.mp entries_valid (x, u) hp
  change decide (0 < x ∧ x * x.totient = 2 * u) = true at he
  obtain ⟨hx, hu⟩ := of_decide_eq_true he
  exact ⟨x, hx, (phi_square x hx).trans hu⟩

-- Bit i records that i is representable. Adding one summand shifts the bitset.
private def addSummand (bits : ℕ) : List ℕ → ℕ
  | [] => 0
  | v :: vs => (bits <<< v) ||| addSummand bits vs

private theorem split_bit {bits n : ℕ} {vs : List ℕ}
    (h : (addSummand bits vs).testBit n = true) :
    ∃ v ∈ vs, v ≤ n ∧ bits.testBit (n - v) = true := by
  induction vs with
  | nil => simp [addSummand] at h
  | cons v vs ih =>
    simp only [addSummand, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hv | ht
    · exact ⟨v, List.mem_cons_self, hv⟩
    · obtain ⟨w, hw, hle, hb⟩ := ih ht
      exact ⟨w, List.mem_cons_of_mem _ hw, hle, hb⟩

private def singles := addSummand 1 values
private def pairs := addSummand singles values
private def triples := addSummand pairs values

set_option maxRecDepth 4096 in
private theorem coverage :
    (triples >>> 5) % 2 ^ 9996 = 2 ^ 9996 - 1 := by decide +kernel

private theorem covered {n : ℕ} (hl : 5 ≤ n) (hu : n ≤ 10000) : triples.testBit n = true := by
  have h := congrArg (fun b : ℕ ↦ b.testBit (n - 5)) coverage
  have hlt : n - 5 < 9996 := by omega
  simpa only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    decide_eq_true hlt, Bool.true_and, show 5 + (n - 5) = n by omega] using h

private theorem positive_unsorted {n x y z : ℕ} (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (he : (x ^ 2).totient + (y ^ 2).totient + (z ^ 2).totient = 2 * n) : 0 < a n := by
  rcases le_total x y with hxy | hyx
  · rcases le_total y z with hyz | hzy
    · exact positive_of_witness (x := x) (y := y) (z := z) ⟨hx, hxy, hyz, he⟩
    · rcases le_total x z with hxz | hzx
      · exact positive_of_witness (x := x) (y := z) (z := y) ⟨hx, hxz, hzy, by omega⟩
      · exact positive_of_witness (x := z) (y := x) (z := y) ⟨hz, hzx, hxy, by omega⟩
  · rcases le_total x z with hxz | hzx
    · exact positive_of_witness (x := y) (y := x) (z := z) ⟨hy, hyx, hxz, by omega⟩
    · rcases le_total y z with hyz | hzy
      · exact positive_of_witness (x := y) (y := z) (z := x) ⟨hy, hyz, hzx, by omega⟩
      · exact positive_of_witness (x := z) (y := y) (z := x) ⟨hz, hzy, hyx, by omega⟩

theorem OMA.solution : OMA.R_oeis_a308342_R1.H1 := by
  intro n hn hu
  by_cases hl : 5 ≤ n
  · obtain ⟨u, hu', hun, hb⟩ := split_bit (covered hl hu)
    obtain ⟨v, hv, hvn, hc⟩ := split_bit hb
    obtain ⟨w, hw, hwn, hd⟩ := split_bit hc
    have hzero := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hd
    obtain ⟨x, hx, hxe⟩ := realize hu'
    obtain ⟨y, hy, hye⟩ := realize hv
    obtain ⟨z, hz, hze⟩ := realize hw
    apply positive_unsorted hx hy hz
    omega
  · have : n ≤ 4 := by omega
    interval_cases n
    · exact positive_of_witness (x := 1) (y := 1) (z := 2)
        ⟨by decide, by decide, by decide, by decide⟩
    · exact positive_of_witness (x := 2) (y := 2) (z := 2)
        ⟨by decide, by decide, by decide, by decide⟩
    · exact positive_of_witness (x := 1) (y := 1) (z := 3)
        ⟨by decide, by decide, by decide, by decide⟩
