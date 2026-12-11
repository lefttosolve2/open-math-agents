import OMAReductions.R_oeis_a000926_R1_H2_R1

namespace OeisA000926H3

private lemma not_idoneal_prog {a b n : ℕ} (ha : 0 < a) (hab : a < b)
    (hge : a * b + (a + b) * (b + 1) ≤ n)
    (hmod : (n - a * b) % (a + b) = 0) : ¬ OMA.S_oeis_a000926.IsIdoneal n := by
  intro ⟨_, hno⟩
  set c := (n - a * b) / (a + b)
  have hab_pos : 0 < a + b := by omega
  have hsub : (b + 1) * (a + b) ≤ n - a * b := by
    have hcomm : (b + 1) * (a + b) = (a + b) * (b + 1) := mul_comm _ _
    omega
  have hbc : b < c := by
    have hle : b + 1 ≤ c := (Nat.le_div_iff_mul_le hab_pos).mpr hsub
    omega
  have hmul : (a + b) * c = n - a * b :=
    Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hmod)
  have hne : n = a * b + b * c + c * a := by
    have h1 : n = a * b + (a + b) * c := by omega
    rw [h1]
    ring
  exact hno ⟨a, b, c, ha, hab, hbc, hne⟩

private def hitsPair (n : ℕ) (p : ℕ × ℕ) : Bool :=
  decide (p.1 * p.2 + (p.1 + p.2) * (p.2 + 1) ≤ n) &&
  ((n - p.1 * p.2) % (p.1 + p.2) == 0)

private def knownSub : List ℕ :=
  [1320, 1365, 1848]

private def knownAllList : List ℕ :=
  [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 12, 13, 15, 16, 18, 21, 22, 24, 25, 28, 30, 33, 37, 40, 42, 45, 48, 57, 58, 60, 70, 72, 78, 85, 88, 93, 102, 105, 112, 120, 130, 133, 165, 168, 177, 190, 210, 232, 240, 253, 273, 280, 312, 330, 345, 357, 385, 408, 462, 520, 760, 840, 1320, 1365, 1848]

private lemma mem_knownIdoneal_of_mem_list {n : ℕ} (h : n ∈ knownAllList) :
    n ∈ OMA.S_oeis_a000926.knownIdoneal := by
  have hiff : n ∈ OMA.S_oeis_a000926.knownIdoneal ↔ n ∈ knownAllList := by
    simp [OMA.S_oeis_a000926.knownIdoneal, knownAllList]
  exact hiff.mpr h

private lemma knownSub_subset :
    knownSub.all (fun x => knownAllList.any (· == x)) = true := by
  decide

private lemma mem_knownIdoneal_of_mem_knownSub {n : ℕ} (h : n ∈ knownSub) :
    n ∈ OMA.S_oeis_a000926.knownIdoneal := by
  have h1 := List.all_eq_true.mp knownSub_subset n h
  rw [List.any_eq_true] at h1
  rcases h1 with ⟨y, hy, hye⟩
  rw [beq_iff_eq.mp hye] at hy
  exact mem_knownIdoneal_of_mem_list hy

private def pairs : List (ℕ × ℕ) :=
  [
  (2, 11), (1, 12), (6, 7), (4, 9), (3, 10), (5, 8), (5, 20), (6, 11), (4, 13), (8, 9),
  (1, 16), (3, 14), (7, 10), (2, 15), (5, 12), (4, 15), (1, 18), (3, 16), (6, 13), (7, 12),
  (5, 14), (8, 11), (9, 10), (12, 17), (1, 22), (2, 17), (2, 21), (2, 27), (2, 39), (5, 18),
  (1, 30), (2, 35), (5, 26), (9, 20), (9, 28), (9, 32), (13, 24), (6, 41), (16, 27), (2, 29),
  (2, 65), (3, 40), (3, 50), (6, 23), (6, 61), (7, 30), (7, 42)
]

private lemma pairs_valid :
    pairs.all (fun p => decide (0 < p.1) && decide (p.1 < p.2)) = true := by
  decide

private lemma pairs_sound {n : ℕ} (h : pairs.any (hitsPair n) = true) :
    ¬ OMA.S_oeis_a000926.IsIdoneal n := by
  rw [List.any_eq_true] at h
  rcases h with ⟨p, hp_mem, hp_hit⟩
  have hval := List.all_eq_true.mp pairs_valid p hp_mem
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq] at hval
  unfold hitsPair at hp_hit
  rw [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp_hit
  exact not_idoneal_prog hval.1 hval.2 hp_hit.1 hp_hit.2

private def fastHit (n : ℕ) : Bool :=
  (n % 8 == 4) || (n % 9 == 0) || (n % 16 == 0) ||
  (n % 7 == 6) || (n % 7 == 3) || (n % 7 == 5) ||
  (n % 11 == 10) || (n % 11 == 7) || (n % 11 == 2) || (n % 11 == 6) || (n % 11 == 8)

private lemma fastHit_sound {n : ℕ} (hn : 1000 < n) (hf : fastHit n = true) :
    ¬ OMA.S_oeis_a000926.IsIdoneal n := by
  unfold fastHit at hf
  simp only [Bool.or_eq_true, beq_iff_eq] at hf
  rcases hf with (((((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9) | h10) | h11
  · exact not_idoneal_prog (a := 2) (b := 6) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 3) (b := 6) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 4) (b := 12) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 1) (b := 6) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 2) (b := 5) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 3) (b := 4) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 1) (b := 10) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 2) (b := 9) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 3) (b := 8) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 4) (b := 7) (by decide) (by decide) (by omega) (by omega)
  · exact not_idoneal_prog (a := 5) (b := 6) (by decide) (by decide) (by omega) (by omega)

private def checkOne (n : ℕ) : Bool :=
  (n % 3 == 2) || (n % 4 == 3) || (n % 5 == 4) || (n % 5 == 1) ||
  fastHit n || knownSub.any (· == n) || pairs.any (hitsPair n)

private def checkRange (f : ℕ → Bool) : ℕ → ℕ → Bool
  | _, 0 => true
  | lo, len + 1 => f lo && checkRange f (lo + 1) len

private lemma checkRange_sound (f : ℕ → Bool) :
    ∀ (len lo : ℕ), checkRange f lo len = true →
      ∀ n, lo ≤ n → n < lo + len → f n = true := by
  intro len
  induction len with
  | zero => intro lo _ n h1 h2; omega
  | succ len ih =>
    intro lo hchk n h1 h2
    simp only [checkRange, Bool.and_eq_true] at hchk
    by_cases heq : n = lo
    · subst heq; exact hchk.1
    · exact ih (lo + 1) hchk.2 n (by omega) (by omega)

private lemma chk0 : checkRange checkOne 1001 100 = true := by decide
private lemma chk1 : checkRange checkOne 1101 100 = true := by decide
private lemma chk2 : checkRange checkOne 1201 100 = true := by decide
private lemma chk3 : checkRange checkOne 1301 100 = true := by decide
private lemma chk4 : checkRange checkOne 1401 100 = true := by decide
private lemma chk5 : checkRange checkOne 1501 100 = true := by decide
private lemma chk6 : checkRange checkOne 1601 100 = true := by decide
private lemma chk7 : checkRange checkOne 1701 100 = true := by decide
private lemma chk8 : checkRange checkOne 1801 100 = true := by decide
private lemma chk9 : checkRange checkOne 1901 100 = true := by decide
private lemma chk10 : checkRange checkOne 2001 100 = true := by decide
private lemma chk11 : checkRange checkOne 2101 100 = true := by decide
private lemma chk12 : checkRange checkOne 2201 100 = true := by decide
private lemma chk13 : checkRange checkOne 2301 100 = true := by decide
private lemma chk14 : checkRange checkOne 2401 100 = true := by decide
private lemma chk15 : checkRange checkOne 2501 100 = true := by decide
private lemma chk16 : checkRange checkOne 2601 100 = true := by decide
private lemma chk17 : checkRange checkOne 2701 100 = true := by decide
private lemma chk18 : checkRange checkOne 2801 100 = true := by decide
private lemma chk19 : checkRange checkOne 2901 100 = true := by decide
private lemma chk20 : checkRange checkOne 3001 100 = true := by decide
private lemma chk21 : checkRange checkOne 3101 100 = true := by decide
private lemma chk22 : checkRange checkOne 3201 100 = true := by decide
private lemma chk23 : checkRange checkOne 3301 100 = true := by decide
private lemma chk24 : checkRange checkOne 3401 100 = true := by decide
private lemma chk25 : checkRange checkOne 3501 100 = true := by decide
private lemma chk26 : checkRange checkOne 3601 100 = true := by decide
private lemma chk27 : checkRange checkOne 3701 100 = true := by decide
private lemma chk28 : checkRange checkOne 3801 100 = true := by decide
private lemma chk29 : checkRange checkOne 3901 100 = true := by decide
private lemma chk30 : checkRange checkOne 4001 100 = true := by decide
private lemma chk31 : checkRange checkOne 4101 100 = true := by decide
private lemma chk32 : checkRange checkOne 4201 100 = true := by decide
private lemma chk33 : checkRange checkOne 4301 100 = true := by decide
private lemma chk34 : checkRange checkOne 4401 100 = true := by decide
private lemma chk35 : checkRange checkOne 4501 100 = true := by decide
private lemma chk36 : checkRange checkOne 4601 100 = true := by decide
private lemma chk37 : checkRange checkOne 4701 100 = true := by decide
private lemma chk38 : checkRange checkOne 4801 100 = true := by decide
private lemma chk39 : checkRange checkOne 4901 100 = true := by decide
private lemma chk40 : checkRange checkOne 5001 100 = true := by decide
private lemma chk41 : checkRange checkOne 5101 100 = true := by decide
private lemma chk42 : checkRange checkOne 5201 100 = true := by decide
private lemma chk43 : checkRange checkOne 5301 100 = true := by decide
private lemma chk44 : checkRange checkOne 5401 100 = true := by decide
private lemma chk45 : checkRange checkOne 5501 100 = true := by decide
private lemma chk46 : checkRange checkOne 5601 100 = true := by decide
private lemma chk47 : checkRange checkOne 5701 100 = true := by decide
private lemma chk48 : checkRange checkOne 5801 100 = true := by decide
private lemma chk49 : checkRange checkOne 5901 100 = true := by decide
private lemma chk50 : checkRange checkOne 6001 100 = true := by decide
private lemma chk51 : checkRange checkOne 6101 100 = true := by decide
private lemma chk52 : checkRange checkOne 6201 100 = true := by decide
private lemma chk53 : checkRange checkOne 6301 100 = true := by decide
private lemma chk54 : checkRange checkOne 6401 100 = true := by decide
private lemma chk55 : checkRange checkOne 6501 100 = true := by decide
private lemma chk56 : checkRange checkOne 6601 100 = true := by decide
private lemma chk57 : checkRange checkOne 6701 100 = true := by decide
private lemma chk58 : checkRange checkOne 6801 100 = true := by decide
private lemma chk59 : checkRange checkOne 6901 100 = true := by decide
private lemma chk60 : checkRange checkOne 7001 100 = true := by decide
private lemma chk61 : checkRange checkOne 7101 100 = true := by decide
private lemma chk62 : checkRange checkOne 7201 100 = true := by decide
private lemma chk63 : checkRange checkOne 7301 100 = true := by decide
private lemma chk64 : checkRange checkOne 7401 100 = true := by decide
private lemma chk65 : checkRange checkOne 7501 100 = true := by decide
private lemma chk66 : checkRange checkOne 7601 100 = true := by decide
private lemma chk67 : checkRange checkOne 7701 100 = true := by decide
private lemma chk68 : checkRange checkOne 7801 100 = true := by decide
private lemma chk69 : checkRange checkOne 7901 100 = true := by decide
private lemma chk70 : checkRange checkOne 8001 100 = true := by decide
private lemma chk71 : checkRange checkOne 8101 100 = true := by decide
private lemma chk72 : checkRange checkOne 8201 100 = true := by decide
private lemma chk73 : checkRange checkOne 8301 100 = true := by decide
private lemma chk74 : checkRange checkOne 8401 100 = true := by decide
private lemma chk75 : checkRange checkOne 8501 100 = true := by decide
private lemma chk76 : checkRange checkOne 8601 100 = true := by decide
private lemma chk77 : checkRange checkOne 8701 100 = true := by decide
private lemma chk78 : checkRange checkOne 8801 100 = true := by decide
private lemma chk79 : checkRange checkOne 8901 100 = true := by decide
private lemma chk80 : checkRange checkOne 9001 100 = true := by decide
private lemma chk81 : checkRange checkOne 9101 100 = true := by decide
private lemma chk82 : checkRange checkOne 9201 100 = true := by decide
private lemma chk83 : checkRange checkOne 9301 100 = true := by decide
private lemma chk84 : checkRange checkOne 9401 100 = true := by decide
private lemma chk85 : checkRange checkOne 9501 100 = true := by decide
private lemma chk86 : checkRange checkOne 9601 100 = true := by decide
private lemma chk87 : checkRange checkOne 9701 100 = true := by decide
private lemma chk88 : checkRange checkOne 9801 100 = true := by decide
private lemma chk89 : checkRange checkOne 9901 100 = true := by decide

private lemma all_checked (n : ℕ) (hlo : 1000 < n) (hhi : n ≤ 10000) : checkOne n = true := by
  by_cases h_5501 : n < 5501
  ·
    by_cases h_3201 : n < 3201
    ·
      by_cases h_2101 : n < 2101
      ·
        by_cases h_1501 : n < 1501
        ·
          by_cases h_1201 : n < 1201
          ·
            by_cases h_1101 : n < 1101
            ·
              exact checkRange_sound checkOne 100 1001 chk0 n (by omega) (by omega)
            ·
              exact checkRange_sound checkOne 100 1101 chk1 n (by omega) (by omega)
          ·
            by_cases h_1301 : n < 1301
            ·
              exact checkRange_sound checkOne 100 1201 chk2 n (by omega) (by omega)
            ·
              by_cases h_1401 : n < 1401
              ·
                exact checkRange_sound checkOne 100 1301 chk3 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 1401 chk4 n (by omega) (by omega)
        ·
          by_cases h_1801 : n < 1801
          ·
            by_cases h_1601 : n < 1601
            ·
              exact checkRange_sound checkOne 100 1501 chk5 n (by omega) (by omega)
            ·
              by_cases h_1701 : n < 1701
              ·
                exact checkRange_sound checkOne 100 1601 chk6 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 1701 chk7 n (by omega) (by omega)
          ·
            by_cases h_1901 : n < 1901
            ·
              exact checkRange_sound checkOne 100 1801 chk8 n (by omega) (by omega)
            ·
              by_cases h_2001 : n < 2001
              ·
                exact checkRange_sound checkOne 100 1901 chk9 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 2001 chk10 n (by omega) (by omega)
      ·
        by_cases h_2601 : n < 2601
        ·
          by_cases h_2301 : n < 2301
          ·
            by_cases h_2201 : n < 2201
            ·
              exact checkRange_sound checkOne 100 2101 chk11 n (by omega) (by omega)
            ·
              exact checkRange_sound checkOne 100 2201 chk12 n (by omega) (by omega)
          ·
            by_cases h_2401 : n < 2401
            ·
              exact checkRange_sound checkOne 100 2301 chk13 n (by omega) (by omega)
            ·
              by_cases h_2501 : n < 2501
              ·
                exact checkRange_sound checkOne 100 2401 chk14 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 2501 chk15 n (by omega) (by omega)
        ·
          by_cases h_2901 : n < 2901
          ·
            by_cases h_2701 : n < 2701
            ·
              exact checkRange_sound checkOne 100 2601 chk16 n (by omega) (by omega)
            ·
              by_cases h_2801 : n < 2801
              ·
                exact checkRange_sound checkOne 100 2701 chk17 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 2801 chk18 n (by omega) (by omega)
          ·
            by_cases h_3001 : n < 3001
            ·
              exact checkRange_sound checkOne 100 2901 chk19 n (by omega) (by omega)
            ·
              by_cases h_3101 : n < 3101
              ·
                exact checkRange_sound checkOne 100 3001 chk20 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 3101 chk21 n (by omega) (by omega)
    ·
      by_cases h_4301 : n < 4301
      ·
        by_cases h_3701 : n < 3701
        ·
          by_cases h_3401 : n < 3401
          ·
            by_cases h_3301 : n < 3301
            ·
              exact checkRange_sound checkOne 100 3201 chk22 n (by omega) (by omega)
            ·
              exact checkRange_sound checkOne 100 3301 chk23 n (by omega) (by omega)
          ·
            by_cases h_3501 : n < 3501
            ·
              exact checkRange_sound checkOne 100 3401 chk24 n (by omega) (by omega)
            ·
              by_cases h_3601 : n < 3601
              ·
                exact checkRange_sound checkOne 100 3501 chk25 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 3601 chk26 n (by omega) (by omega)
        ·
          by_cases h_4001 : n < 4001
          ·
            by_cases h_3801 : n < 3801
            ·
              exact checkRange_sound checkOne 100 3701 chk27 n (by omega) (by omega)
            ·
              by_cases h_3901 : n < 3901
              ·
                exact checkRange_sound checkOne 100 3801 chk28 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 3901 chk29 n (by omega) (by omega)
          ·
            by_cases h_4101 : n < 4101
            ·
              exact checkRange_sound checkOne 100 4001 chk30 n (by omega) (by omega)
            ·
              by_cases h_4201 : n < 4201
              ·
                exact checkRange_sound checkOne 100 4101 chk31 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 4201 chk32 n (by omega) (by omega)
      ·
        by_cases h_4901 : n < 4901
        ·
          by_cases h_4601 : n < 4601
          ·
            by_cases h_4401 : n < 4401
            ·
              exact checkRange_sound checkOne 100 4301 chk33 n (by omega) (by omega)
            ·
              by_cases h_4501 : n < 4501
              ·
                exact checkRange_sound checkOne 100 4401 chk34 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 4501 chk35 n (by omega) (by omega)
          ·
            by_cases h_4701 : n < 4701
            ·
              exact checkRange_sound checkOne 100 4601 chk36 n (by omega) (by omega)
            ·
              by_cases h_4801 : n < 4801
              ·
                exact checkRange_sound checkOne 100 4701 chk37 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 4801 chk38 n (by omega) (by omega)
        ·
          by_cases h_5201 : n < 5201
          ·
            by_cases h_5001 : n < 5001
            ·
              exact checkRange_sound checkOne 100 4901 chk39 n (by omega) (by omega)
            ·
              by_cases h_5101 : n < 5101
              ·
                exact checkRange_sound checkOne 100 5001 chk40 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 5101 chk41 n (by omega) (by omega)
          ·
            by_cases h_5301 : n < 5301
            ·
              exact checkRange_sound checkOne 100 5201 chk42 n (by omega) (by omega)
            ·
              by_cases h_5401 : n < 5401
              ·
                exact checkRange_sound checkOne 100 5301 chk43 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 5401 chk44 n (by omega) (by omega)
  ·
    by_cases h_7701 : n < 7701
    ·
      by_cases h_6601 : n < 6601
      ·
        by_cases h_6001 : n < 6001
        ·
          by_cases h_5701 : n < 5701
          ·
            by_cases h_5601 : n < 5601
            ·
              exact checkRange_sound checkOne 100 5501 chk45 n (by omega) (by omega)
            ·
              exact checkRange_sound checkOne 100 5601 chk46 n (by omega) (by omega)
          ·
            by_cases h_5801 : n < 5801
            ·
              exact checkRange_sound checkOne 100 5701 chk47 n (by omega) (by omega)
            ·
              by_cases h_5901 : n < 5901
              ·
                exact checkRange_sound checkOne 100 5801 chk48 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 5901 chk49 n (by omega) (by omega)
        ·
          by_cases h_6301 : n < 6301
          ·
            by_cases h_6101 : n < 6101
            ·
              exact checkRange_sound checkOne 100 6001 chk50 n (by omega) (by omega)
            ·
              by_cases h_6201 : n < 6201
              ·
                exact checkRange_sound checkOne 100 6101 chk51 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 6201 chk52 n (by omega) (by omega)
          ·
            by_cases h_6401 : n < 6401
            ·
              exact checkRange_sound checkOne 100 6301 chk53 n (by omega) (by omega)
            ·
              by_cases h_6501 : n < 6501
              ·
                exact checkRange_sound checkOne 100 6401 chk54 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 6501 chk55 n (by omega) (by omega)
      ·
        by_cases h_7101 : n < 7101
        ·
          by_cases h_6801 : n < 6801
          ·
            by_cases h_6701 : n < 6701
            ·
              exact checkRange_sound checkOne 100 6601 chk56 n (by omega) (by omega)
            ·
              exact checkRange_sound checkOne 100 6701 chk57 n (by omega) (by omega)
          ·
            by_cases h_6901 : n < 6901
            ·
              exact checkRange_sound checkOne 100 6801 chk58 n (by omega) (by omega)
            ·
              by_cases h_7001 : n < 7001
              ·
                exact checkRange_sound checkOne 100 6901 chk59 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 7001 chk60 n (by omega) (by omega)
        ·
          by_cases h_7401 : n < 7401
          ·
            by_cases h_7201 : n < 7201
            ·
              exact checkRange_sound checkOne 100 7101 chk61 n (by omega) (by omega)
            ·
              by_cases h_7301 : n < 7301
              ·
                exact checkRange_sound checkOne 100 7201 chk62 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 7301 chk63 n (by omega) (by omega)
          ·
            by_cases h_7501 : n < 7501
            ·
              exact checkRange_sound checkOne 100 7401 chk64 n (by omega) (by omega)
            ·
              by_cases h_7601 : n < 7601
              ·
                exact checkRange_sound checkOne 100 7501 chk65 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 7601 chk66 n (by omega) (by omega)
    ·
      by_cases h_8801 : n < 8801
      ·
        by_cases h_8201 : n < 8201
        ·
          by_cases h_7901 : n < 7901
          ·
            by_cases h_7801 : n < 7801
            ·
              exact checkRange_sound checkOne 100 7701 chk67 n (by omega) (by omega)
            ·
              exact checkRange_sound checkOne 100 7801 chk68 n (by omega) (by omega)
          ·
            by_cases h_8001 : n < 8001
            ·
              exact checkRange_sound checkOne 100 7901 chk69 n (by omega) (by omega)
            ·
              by_cases h_8101 : n < 8101
              ·
                exact checkRange_sound checkOne 100 8001 chk70 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 8101 chk71 n (by omega) (by omega)
        ·
          by_cases h_8501 : n < 8501
          ·
            by_cases h_8301 : n < 8301
            ·
              exact checkRange_sound checkOne 100 8201 chk72 n (by omega) (by omega)
            ·
              by_cases h_8401 : n < 8401
              ·
                exact checkRange_sound checkOne 100 8301 chk73 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 8401 chk74 n (by omega) (by omega)
          ·
            by_cases h_8601 : n < 8601
            ·
              exact checkRange_sound checkOne 100 8501 chk75 n (by omega) (by omega)
            ·
              by_cases h_8701 : n < 8701
              ·
                exact checkRange_sound checkOne 100 8601 chk76 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 8701 chk77 n (by omega) (by omega)
      ·
        by_cases h_9401 : n < 9401
        ·
          by_cases h_9101 : n < 9101
          ·
            by_cases h_8901 : n < 8901
            ·
              exact checkRange_sound checkOne 100 8801 chk78 n (by omega) (by omega)
            ·
              by_cases h_9001 : n < 9001
              ·
                exact checkRange_sound checkOne 100 8901 chk79 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 9001 chk80 n (by omega) (by omega)
          ·
            by_cases h_9201 : n < 9201
            ·
              exact checkRange_sound checkOne 100 9101 chk81 n (by omega) (by omega)
            ·
              by_cases h_9301 : n < 9301
              ·
                exact checkRange_sound checkOne 100 9201 chk82 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 9301 chk83 n (by omega) (by omega)
        ·
          by_cases h_9701 : n < 9701
          ·
            by_cases h_9501 : n < 9501
            ·
              exact checkRange_sound checkOne 100 9401 chk84 n (by omega) (by omega)
            ·
              by_cases h_9601 : n < 9601
              ·
                exact checkRange_sound checkOne 100 9501 chk85 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 9601 chk86 n (by omega) (by omega)
          ·
            by_cases h_9801 : n < 9801
            ·
              exact checkRange_sound checkOne 100 9701 chk87 n (by omega) (by omega)
            ·
              by_cases h_9901 : n < 9901
              ·
                exact checkRange_sound checkOne 100 9801 chk88 n (by omega) (by omega)
              ·
                exact checkRange_sound checkOne 100 9901 chk89 n (by omega) (by omega)

end OeisA000926H3

theorem OMA.solution : OMA.R_oeis_a000926_R1_H2_R1.H3 := by
  intro n hlo hhi hkn h3 h4 h54 h51
  have hchk := OeisA000926H3.all_checked n hlo hhi
  unfold OeisA000926H3.checkOne at hchk
  simp only [Bool.or_eq_true] at hchk
  rcases hchk with (((((hm3 | hm4) | hm54) | hm51) | hfast) | hmem) | hpair
  · exact absurd ⟨beq_iff_eq.mp hm3, by omega⟩ h3
  · exact absurd ⟨beq_iff_eq.mp hm4, by omega⟩ h4
  · exact absurd ⟨beq_iff_eq.mp hm54, by omega⟩ h54
  · exact absurd ⟨beq_iff_eq.mp hm51, by omega⟩ h51
  · exact OeisA000926H3.fastHit_sound hlo hfast
  · rw [List.any_eq_true] at hmem
    rcases hmem with ⟨x, hx, hxe⟩
    rw [beq_iff_eq.mp hxe] at hx
    exact absurd (OeisA000926H3.mem_knownIdoneal_of_mem_knownSub hx) hkn
  · exact OeisA000926H3.pairs_sound hpair
