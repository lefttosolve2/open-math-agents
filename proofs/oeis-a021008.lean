import OMAStatements.S_oeis_a021008

namespace P1A021008

def bt : ℕ → ℤ × ℤ × ℤ × ℤ
  | 0 => (5, 11, 24, 52)
  | n + 1 => ((bt n).2.1, (bt n).2.2.1, (bt n).2.2.2, 3 * (bt n).2.2.2 - 2 * (bt n).2.2.1 + (bt n).1)

def b (n : ℕ) : ℤ := (bt n).1
lemma b_rec (n : ℕ) : b (n + 4) = 3 * b (n + 3) - 2 * b (n + 2) + b n := rfl
lemma bq_rec (n : ℕ) : (b (n + 4) : ℚ) = 3 * b (n + 3) - 2 * b (n + 2) + b n := by exact_mod_cast b_rec n
def Dq (n : ℕ) : ℚ := (b (n + 1) : ℚ) ^ 2 - b n * b (n + 2)

lemma Dq_rec (n : ℕ) : Dq (n + 6) = Dq n + 2 * Dq (n + 1) + Dq (n + 2) - 5 * Dq (n + 3) - Dq (n + 4) + 2 * Dq (n + 5) := by
  have h8 := bq_rec (n + 4); have h7 := bq_rec (n + 3); have h6 := bq_rec (n + 2)
  have h5 := bq_rec (n + 1); have h4 := bq_rec n
  simp only [Dq, Nat.add_assoc]; rw [h8, h7, h6, h5, h4]; ring

def V (y0 y1 y2 y3 y4 y5 : ℚ) : ℚ :=
  1624 * y0 ^ 2 + 2292 * y0 * y1 - 4934 * y0 * y2 - 1196 * y0 * y3 + 2142 * y0 * y4 - 948 * y0 * y5
  + 4568 * y1 ^ 2 - 6366 * y1 * y2 - 4796 * y1 * y3 + 4882 * y1 * y4 - 1646 * y1 * y5 + 10000 * y2 ^ 2
  + 5010 * y2 * y3 - 8390 * y2 * y4 + 4058 * y2 * y5 + 2364 * y3 ^ 2 - 4426 * y3 * y4 + 1634 * y3 * y5
  + 2572 * y4 ^ 2 - 2134 * y4 * y5 + 480 * y5 ^ 2

lemma lyap (y0 y1 y2 y3 y4 y5 y6 : ℚ) (h : y6 = y0 + 2 * y1 + y2 - 5 * y3 - y4 + 2 * y5) :
    V y1 y2 y3 y4 y5 y6 ≤ 169 / 36 * V y0 y1 y2 y3 y4 y5 := by
  subst h; rw [← sub_nonneg, show 169 / 36 * V y0 y1 y2 y3 y4 y5 - V y1 y2 y3 y4 y5 (y0 + 2 * y1 + y2 - 5 * y3 - y4 + 2 * y5) =
    64294 / 9 * (y0 + 88089 / 128588 * y1 - 404575 / 257176 * y2 - 43853 / 128588 * y3 + 168867 / 257176 * y4 - 38127 / 128588 * y5) ^ 2 +
    38060347295 / 2314584 * (y1 - 33467541549 / 76120694590 * y2 - 4050202427 / 7612069459 * y3 + 35624911489 / 76120694590 * y4 - 5373263131 / 38060347295 * y5) ^ 2 +
    10360557896621303 / 456724167540 * (y2 + 4821922754102725 / 31081673689863909 * y3 - 10539945577028879 / 31081673689863909 * y4 + 12288182584540969 / 62163347379727818 * y5) ^ 2 +
    3754659651224530478425 / 1118940252835100724 * (y3 - 2564599213679604524888 / 3754659651224530478425 * y4 + 1754778056320608390637 / 7509319302449060956850 * y5) ^ 2 +
    564174485571665879976317 / 67583873722041548611650 * (y4 - 470056796283426178983883 / 1128348971143331759952634 * y5) ^ 2 +
    99523780903753824724208791 / 40620562961159943358294824 * y5 ^ 2 by unfold V; ring]; positivity

lemma dbound (y0 y1 y2 y3 y4 y5 : ℚ) : y0 ^ 2 ≤ 61 / 50000 * V y0 y1 y2 y3 y4 y5 := by
  rw [← sub_nonneg, show 61 / 50000 * V y0 y1 y2 y3 y4 y5 - y0 ^ 2 =
    6133 / 6250 * (y0 + 34953 / 24532 * y1 - 150487 / 49064 * y2 - 18239 / 24532 * y3 + 65331 / 49064 * y4 - 14457 / 24532 * y5) ^ 2 +
    2196184159 / 613300000 * (y1 + 8143695 / 72006038 * y2 - 18962921 / 36003019 * y3 + 22447949 / 72006038 * y4 - 1811057 / 36003019 * y5) ^ 2 +
    5261572283801 / 1800150950000 * (y2 + 30447237109 / 86255283341 * y3 - 36491369683 / 86255283341 * y4 + 42617937221 / 172510566682 * y5) ^ 2 +
    169761785271681 / 172510566682000 * (y3 - 9953832182888 / 13914900432105 * y4 + 10229975435067 / 46383001440350 * y5) ^ 2 +
    1621048632210821 / 69574502160525000 * (y4 - 169225898033361 / 265745677411610 * y5) ^ 2 +
    3225961144279271 / 66436419352902500000 * y5 ^ 2 by unfold V; ring]; positivity

set_option maxRecDepth 20000 in
lemma early : ∀ n < 22, 0 < b n ∧ -b n < 2 * (b (n + 1) ^ 2 - b n * b (n + 2)) ∧ 2 * (b (n + 1) ^ 2 - b n * b (n + 2)) ≤ b n := by decide

set_option maxRecDepth 20000 in
lemma base_vals : b 22 = 138205538 ∧ b 23 = 301111747 ∧ b 24 = 656039443 ∧ b 25 = 1429328995 ∧
    b 26 = 3114113637 ∧ b 27 = 6784794668 ∧ b 28 = 14782196173 ∧ b 29 = 32206328178 := by decide

lemma invar (n : ℕ) (hn : 22 ≤ n) : 0 < (b n : ℚ) ∧ 13 / 6 * (b n : ℚ) + 1 ≤ b (n + 1) ∧
    V (Dq n) (Dq (n + 1)) (Dq (n + 2)) (Dq (n + 3)) (Dq (n + 4)) (Dq (n + 5)) ≤ 204 * (b n : ℚ) ^ 2 := by
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨v0, v1, v2, v3, v4, v5, v6, v7⟩ := base_vals
    simp only [Dq, V, v0, v1, v2, v3, v4, v5, v6, v7]; norm_num
  | succ k _ ih =>
    obtain ⟨hp, hg, hV⟩ := ih
    have hd := dbound (Dq k) (Dq (k + 1)) (Dq (k + 2)) (Dq (k + 3)) (Dq (k + 4)) (Dq (k + 5))
    have hsq : (2 * Dq k) ^ 2 < (b k : ℚ) ^ 2 := by nlinarith [pow_pos hp 2]
    have hw2 : 2 * Dq k < b k := by nlinarith
    have hp1 : 0 < (b (k + 1) : ℚ) := by linarith
    have eD : Dq k = (b (k + 1) : ℚ) ^ 2 - b k * b (k + 2) := rfl
    have hkey : 0 < (b k : ℚ) * ((b (k + 2) : ℚ) - (13 / 6 * b (k + 1) + 1)) := by
      have : (b k : ℚ) * ((b (k + 2) : ℚ) - (13 / 6 * b (k + 1) + 1)) =
          ((b (k + 1) : ℚ) - 13 / 6 * b k - 1) * b (k + 1) + ((b (k + 1) : ℚ) - b k) - Dq k := by rw [eD]; ring
      nlinarith [mul_nonneg (show (0 : ℚ) ≤ b (k + 1) - 13 / 6 * b k - 1 by linarith) hp1.le]
    have hL := lyap (Dq k) (Dq (k + 1)) (Dq (k + 2)) (Dq (k + 3)) (Dq (k + 4)) (Dq (k + 5)) (Dq (k + 6)) (Dq_rec k)
    exact ⟨hp1, by nlinarith, by nlinarith⟩

lemma window (n : ℕ) : 0 < b n ∧ -b n < 2 * (b (n + 1) ^ 2 - b n * b (n + 2)) ∧
    2 * (b (n + 1) ^ 2 - b n * b (n + 2)) ≤ b n := by
  rcases Nat.lt_or_ge n 22 with hn | hn
  · exact early n hn
  · obtain ⟨hp, -, hV⟩ := invar n hn
    have hd := dbound (Dq n) (Dq (n + 1)) (Dq (n + 2)) (Dq (n + 3)) (Dq (n + 4)) (Dq (n + 5))
    have hsq : (2 * Dq n) ^ 2 < (b n : ℚ) ^ 2 := by nlinarith [pow_pos hp 2]
    have hw1 : -(b n : ℚ) < 2 * ((b (n + 1) : ℚ) ^ 2 - b n * b (n + 2)) := by change -(b n : ℚ) < 2 * Dq n; nlinarith
    have hw2 : 2 * ((b (n + 1) : ℚ) ^ 2 - b n * b (n + 2)) ≤ b n := by change 2 * Dq n ≤ b n; nlinarith
    exact ⟨by exact_mod_cast hp, by exact_mod_cast hw1, by exact_mod_cast hw2⟩

lemma ceil_lem (x y m : ℤ) (hy : 0 < y) (h1 : -y < 2 * (x - y * m)) (h2 : 2 * (x - y * m) ≤ y) :
    ⌈(x : ℚ) / (y : ℚ) - 1 / 2⌉ = m := by
  have hy' : (0 : ℚ) < y := by exact_mod_cast hy
  have h1' : -(y : ℚ) < 2 * ((x : ℚ) - (y : ℚ) * (m : ℚ)) := by exact_mod_cast h1
  have h2' : 2 * ((x : ℚ) - (y : ℚ) * (m : ℚ)) ≤ (y : ℚ) := by exact_mod_cast h2
  rw [Int.ceil_eq_iff]
  exact ⟨by have : (m : ℚ) - 1 / 2 < x / y := by rw [lt_div_iff₀ hy']; linarith
            linarith,
         by have : (x : ℚ) / y ≤ m + 1 / 2 := by rw [div_le_iff₀ hy']; linarith
            linarith⟩

end P1A021008

open OMA.S_oeis_a021008 P1A021008 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a021008.main := by
  have ha : ∀ n, a n = b n ∧ a (n + 1) = b (n + 1) := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      obtain ⟨hp, h1, h2⟩ := window k
      show ⌈((a (k + 1) : ℚ) ^ 2 / (a k : ℚ)) - 1 / 2⌉ = b (k + 2)
      rw [ih.1, ih.2]; simpa using ceil_lem (b (k + 1) ^ 2) (b k) (b (k + 2)) hp h1 h2
  refine ⟨fun n hn => ?_, ?_⟩
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 4 := ⟨n - 4, by omega⟩
    rw [show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega, show m + 4 - 4 = m by omega,
      (ha (m + 4)).1, (ha (m + 3)).1, (ha (m + 2)).1, (ha m).1]; exact b_rec m
  · have hrec (m : ℕ) : (a (m + 4) : ℚ) = 3 * a (m + 3) - 2 * a (m + 2) + a m := by
      rw [(ha (m + 4)).1, (ha (m + 3)).1, (ha (m + 2)).1, (ha m).1]; exact bq_rec m
    have ha0 : (a 0 : ℚ) = 5 := by exact_mod_cast (ha 0).1
    have ha1 : (a 1 : ℚ) = 11 := by exact_mod_cast (ha 1).1
    have ha2 : (a 2 : ℚ) = 24 := by exact_mod_cast (ha 2).1
    have ha3 : (a 3 : ℚ) = 52 := by exact_mod_cast (ha 3).1
    let F : ℚ⟦X⟧ := mk fun n => (a n : ℚ)
    have e : F * (-X ^ 4 + 2 * X ^ 2 - 3 * X + 1) =
        F - C (3 : ℚ) * (F * X ^ 1) + C (2 : ℚ) * (F * X ^ 2) - F * X ^ 4 := by
      rw [map_ofNat C 2, map_ofNat C 3]; ring
    have e2 : (2 * X ^ 3 + X ^ 2 - 4 * X + 5 : ℚ⟦X⟧) =
        C 2 * X ^ 3 + X ^ 2 - C 4 * X ^ 1 + C 5 := by
      rw [map_ofNat C 2, map_ofNat C 4, map_ofNat C 5]; ring
    change F * _ = _; rw [e, e2]; ext m
    simp only [F, map_add, map_sub, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C, coeff_X_pow]
    rcases Nat.lt_or_ge m 4 with hm | hm
    · interval_cases m <;> norm_num [ha0, ha1, ha2, ha3]
    · obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
      simp (disch := omega) only [if_pos, if_neg]
      simp only [show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
        show k + 4 - 4 = k by omega, hrec k]; ring
