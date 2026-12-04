import OMAStatements.S_oeis_a087847
import Mathlib

/-!
The values a(0), ..., a(109) are computed one after the other from the defining recursion: a
general step lemma unfolds the definition once and reads the six earlier values it needs. The
values of A002024 are certified by the two inequalities (2c-1)^2 <= 8m < (2c+1)^2 that pin down
floor((isqrt(8m)+1)/2) = c. The two sequences agree for 4 <= n <= 108, and a(109) = 16 while
A002024(106) = 15.
-/

private lemma oeis_a087847_small (n : ℕ) (hn : n < 5) : OMA.S_oeis_a087847.a n = 1 := by
  rw [OMA.S_oeis_a087847.a, dif_pos hn]

private lemma oeis_a087847_step (n p q r s t v : ℕ) (hn : 5 ≤ n)
    (h1 : OMA.S_oeis_a087847.a (n - 1) = p) (hp0 : 0 < p) (hpn : p ≤ n)
    (h2 : OMA.S_oeis_a087847.a (n - p) = q)
    (h4 : OMA.S_oeis_a087847.a (n - 4) = r) (hr0 : 0 < r) (hrn : r ≤ n)
    (h5 : OMA.S_oeis_a087847.a (n - r) = s) (hs : s < n)
    (h6 : OMA.S_oeis_a087847.a s = t) (ht : t < n)
    (h7 : OMA.S_oeis_a087847.a t = v) :
    OMA.S_oeis_a087847.a n = q + v := by
  have e1 : Int.natAbs ((n : ℤ) - (p : ℤ)) = n - p := by omega
  have e2 : Int.natAbs ((n : ℤ) - (r : ℤ)) = n - r := by omega
  rw [OMA.S_oeis_a087847.a, dif_neg (by omega)]
  simp only [h1, h4, e1, e2, h2, h5, h6, h7]
  split_ifs <;> omega

private lemma oeis_a087847_A (m c : ℕ) (h1 : 4 * c * c + 1 ≤ 8 * m + 4 * c)
    (h2 : 8 * m < 4 * c * c + 4 * c + 1) : OMA.S_oeis_a087847.A002024 m = c := by
  unfold OMA.S_oeis_a087847.A002024
  have hs1 := Nat.sqrt_le (8 * m)
  have hs2 := Nat.lt_succ_sqrt (8 * m)
  generalize Nat.sqrt (8 * m) = s at hs1 hs2 ⊢
  have hs3 : 8 * m < (s + 1) * (s + 1) := hs2
  have h3 : s ≤ 2 * c := by
    by_contra hcon
    have h : 2 * c + 1 ≤ s := by omega
    nlinarith [Nat.mul_le_mul h h]
  have h4 : 2 * c ≤ s + 1 := by
    by_contra hcon
    obtain ⟨d, hd⟩ : ∃ d, 2 * c = d + 1 := ⟨2 * c - 1, by omega⟩
    have h : s + 1 ≤ d := by omega
    have hd2 : (2 * c) * (2 * c) = (d + 1) * (d + 1) := by rw [hd]
    nlinarith [Nat.mul_le_mul h h]
  omega

theorem OMA.solution : type_of% @OMA.S_oeis_a087847.main := by
  have h1 : OMA.S_oeis_a087847.a 1 = 1 := oeis_a087847_small 1 (by norm_num)
  have h2 : OMA.S_oeis_a087847.a 2 = 1 := oeis_a087847_small 2 (by norm_num)
  have h3 : OMA.S_oeis_a087847.a 3 = 1 := oeis_a087847_small 3 (by norm_num)
  have h4 : OMA.S_oeis_a087847.a 4 = 1 := oeis_a087847_small 4 (by norm_num)
  have h5 : OMA.S_oeis_a087847.a 5 = 2 :=
    oeis_a087847_step 5 1 1 1 1 1 1 (by norm_num) h4 (by norm_num) (by norm_num)
      h4 h1 (by norm_num) (by norm_num) h4 (by norm_num) h1 (by norm_num) h1
  have h6 : OMA.S_oeis_a087847.a 6 = 2 :=
    oeis_a087847_step 6 2 1 1 2 1 1 (by norm_num) h5 (by norm_num) (by norm_num)
      h4 h2 (by norm_num) (by norm_num) h5 (by norm_num) h2 (by norm_num) h1
  have h7 : OMA.S_oeis_a087847.a 7 = 3 :=
    oeis_a087847_step 7 2 2 1 2 1 1 (by norm_num) h6 (by norm_num) (by norm_num)
      h5 h3 (by norm_num) (by norm_num) h6 (by norm_num) h2 (by norm_num) h1
  have h8 : OMA.S_oeis_a087847.a 8 = 3 :=
    oeis_a087847_step 8 3 2 1 3 1 1 (by norm_num) h7 (by norm_num) (by norm_num)
      h5 h4 (by norm_num) (by norm_num) h7 (by norm_num) h3 (by norm_num) h1
  have h9 : OMA.S_oeis_a087847.a 9 = 3 :=
    oeis_a087847_step 9 3 2 2 3 1 1 (by norm_num) h8 (by norm_num) (by norm_num)
      h6 h5 (by norm_num) (by norm_num) h7 (by norm_num) h3 (by norm_num) h1
  have h10 : OMA.S_oeis_a087847.a 10 = 4 :=
    oeis_a087847_step 10 3 3 2 3 1 1 (by norm_num) h9 (by norm_num) (by norm_num)
      h7 h6 (by norm_num) (by norm_num) h8 (by norm_num) h3 (by norm_num) h1
  have h11 : OMA.S_oeis_a087847.a 11 = 4 :=
    oeis_a087847_step 11 4 3 3 3 1 1 (by norm_num) h10 (by norm_num) (by norm_num)
      h7 h7 (by norm_num) (by norm_num) h8 (by norm_num) h3 (by norm_num) h1
  have h12 : OMA.S_oeis_a087847.a 12 = 4 :=
    oeis_a087847_step 12 4 3 3 3 1 1 (by norm_num) h11 (by norm_num) (by norm_num)
      h8 h8 (by norm_num) (by norm_num) h9 (by norm_num) h3 (by norm_num) h1
  have h13 : OMA.S_oeis_a087847.a 13 = 4 :=
    oeis_a087847_step 13 4 3 3 4 1 1 (by norm_num) h12 (by norm_num) (by norm_num)
      h9 h9 (by norm_num) (by norm_num) h10 (by norm_num) h4 (by norm_num) h1
  have h14 : OMA.S_oeis_a087847.a 14 = 5 :=
    oeis_a087847_step 14 4 4 4 4 1 1 (by norm_num) h13 (by norm_num) (by norm_num)
      h10 h10 (by norm_num) (by norm_num) h10 (by norm_num) h4 (by norm_num) h1
  have h15 : OMA.S_oeis_a087847.a 15 = 5 :=
    oeis_a087847_step 15 5 4 4 4 1 1 (by norm_num) h14 (by norm_num) (by norm_num)
      h10 h11 (by norm_num) (by norm_num) h11 (by norm_num) h4 (by norm_num) h1
  have h16 : OMA.S_oeis_a087847.a 16 = 5 :=
    oeis_a087847_step 16 5 4 4 4 1 1 (by norm_num) h15 (by norm_num) (by norm_num)
      h11 h12 (by norm_num) (by norm_num) h12 (by norm_num) h4 (by norm_num) h1
  have h17 : OMA.S_oeis_a087847.a 17 = 5 :=
    oeis_a087847_step 17 5 4 4 4 1 1 (by norm_num) h16 (by norm_num) (by norm_num)
      h12 h13 (by norm_num) (by norm_num) h13 (by norm_num) h4 (by norm_num) h1
  have h18 : OMA.S_oeis_a087847.a 18 = 5 :=
    oeis_a087847_step 18 5 4 5 4 1 1 (by norm_num) h17 (by norm_num) (by norm_num)
      h13 h14 (by norm_num) (by norm_num) h13 (by norm_num) h4 (by norm_num) h1
  have h19 : OMA.S_oeis_a087847.a 19 = 6 :=
    oeis_a087847_step 19 5 5 5 5 2 1 (by norm_num) h18 (by norm_num) (by norm_num)
      h14 h15 (by norm_num) (by norm_num) h14 (by norm_num) h5 (by norm_num) h2
  have h20 : OMA.S_oeis_a087847.a 20 = 6 :=
    oeis_a087847_step 20 6 5 5 5 2 1 (by norm_num) h19 (by norm_num) (by norm_num)
      h14 h16 (by norm_num) (by norm_num) h15 (by norm_num) h5 (by norm_num) h2
  have h21 : OMA.S_oeis_a087847.a 21 = 6 :=
    oeis_a087847_step 21 6 5 5 5 2 1 (by norm_num) h20 (by norm_num) (by norm_num)
      h15 h17 (by norm_num) (by norm_num) h16 (by norm_num) h5 (by norm_num) h2
  have h22 : OMA.S_oeis_a087847.a 22 = 6 :=
    oeis_a087847_step 22 6 5 5 5 2 1 (by norm_num) h21 (by norm_num) (by norm_num)
      h16 h18 (by norm_num) (by norm_num) h17 (by norm_num) h5 (by norm_num) h2
  have h23 : OMA.S_oeis_a087847.a 23 = 6 :=
    oeis_a087847_step 23 6 5 6 5 2 1 (by norm_num) h22 (by norm_num) (by norm_num)
      h17 h19 (by norm_num) (by norm_num) h17 (by norm_num) h5 (by norm_num) h2
  have h24 : OMA.S_oeis_a087847.a 24 = 6 :=
    oeis_a087847_step 24 6 5 6 5 2 1 (by norm_num) h23 (by norm_num) (by norm_num)
      h18 h20 (by norm_num) (by norm_num) h18 (by norm_num) h5 (by norm_num) h2
  have h25 : OMA.S_oeis_a087847.a 25 = 7 :=
    oeis_a087847_step 25 6 6 6 6 2 1 (by norm_num) h24 (by norm_num) (by norm_num)
      h19 h21 (by norm_num) (by norm_num) h19 (by norm_num) h6 (by norm_num) h2
  have h26 : OMA.S_oeis_a087847.a 26 = 7 :=
    oeis_a087847_step 26 7 6 6 6 2 1 (by norm_num) h25 (by norm_num) (by norm_num)
      h19 h22 (by norm_num) (by norm_num) h20 (by norm_num) h6 (by norm_num) h2
  have h27 : OMA.S_oeis_a087847.a 27 = 7 :=
    oeis_a087847_step 27 7 6 6 6 2 1 (by norm_num) h26 (by norm_num) (by norm_num)
      h20 h23 (by norm_num) (by norm_num) h21 (by norm_num) h6 (by norm_num) h2
  have h28 : OMA.S_oeis_a087847.a 28 = 7 :=
    oeis_a087847_step 28 7 6 6 6 2 1 (by norm_num) h27 (by norm_num) (by norm_num)
      h21 h24 (by norm_num) (by norm_num) h22 (by norm_num) h6 (by norm_num) h2
  have h29 : OMA.S_oeis_a087847.a 29 = 7 :=
    oeis_a087847_step 29 7 6 7 6 2 1 (by norm_num) h28 (by norm_num) (by norm_num)
      h22 h25 (by norm_num) (by norm_num) h22 (by norm_num) h6 (by norm_num) h2
  have h30 : OMA.S_oeis_a087847.a 30 = 7 :=
    oeis_a087847_step 30 7 6 7 6 2 1 (by norm_num) h29 (by norm_num) (by norm_num)
      h23 h26 (by norm_num) (by norm_num) h23 (by norm_num) h6 (by norm_num) h2
  have h31 : OMA.S_oeis_a087847.a 31 = 7 :=
    oeis_a087847_step 31 7 6 7 6 2 1 (by norm_num) h30 (by norm_num) (by norm_num)
      h24 h27 (by norm_num) (by norm_num) h24 (by norm_num) h6 (by norm_num) h2
  have h32 : OMA.S_oeis_a087847.a 32 = 8 :=
    oeis_a087847_step 32 7 7 7 7 3 1 (by norm_num) h31 (by norm_num) (by norm_num)
      h25 h28 (by norm_num) (by norm_num) h25 (by norm_num) h7 (by norm_num) h3
  have h33 : OMA.S_oeis_a087847.a 33 = 8 :=
    oeis_a087847_step 33 8 7 7 7 3 1 (by norm_num) h32 (by norm_num) (by norm_num)
      h25 h29 (by norm_num) (by norm_num) h26 (by norm_num) h7 (by norm_num) h3
  have h34 : OMA.S_oeis_a087847.a 34 = 8 :=
    oeis_a087847_step 34 8 7 7 7 3 1 (by norm_num) h33 (by norm_num) (by norm_num)
      h26 h30 (by norm_num) (by norm_num) h27 (by norm_num) h7 (by norm_num) h3
  have h35 : OMA.S_oeis_a087847.a 35 = 8 :=
    oeis_a087847_step 35 8 7 7 7 3 1 (by norm_num) h34 (by norm_num) (by norm_num)
      h27 h31 (by norm_num) (by norm_num) h28 (by norm_num) h7 (by norm_num) h3
  have h36 : OMA.S_oeis_a087847.a 36 = 8 :=
    oeis_a087847_step 36 8 7 8 7 3 1 (by norm_num) h35 (by norm_num) (by norm_num)
      h28 h32 (by norm_num) (by norm_num) h28 (by norm_num) h7 (by norm_num) h3
  have h37 : OMA.S_oeis_a087847.a 37 = 8 :=
    oeis_a087847_step 37 8 7 8 7 3 1 (by norm_num) h36 (by norm_num) (by norm_num)
      h29 h33 (by norm_num) (by norm_num) h29 (by norm_num) h7 (by norm_num) h3
  have h38 : OMA.S_oeis_a087847.a 38 = 8 :=
    oeis_a087847_step 38 8 7 8 7 3 1 (by norm_num) h37 (by norm_num) (by norm_num)
      h30 h34 (by norm_num) (by norm_num) h30 (by norm_num) h7 (by norm_num) h3
  have h39 : OMA.S_oeis_a087847.a 39 = 8 :=
    oeis_a087847_step 39 8 7 8 7 3 1 (by norm_num) h38 (by norm_num) (by norm_num)
      h31 h35 (by norm_num) (by norm_num) h31 (by norm_num) h7 (by norm_num) h3
  have h40 : OMA.S_oeis_a087847.a 40 = 9 :=
    oeis_a087847_step 40 8 8 8 8 3 1 (by norm_num) h39 (by norm_num) (by norm_num)
      h32 h36 (by norm_num) (by norm_num) h32 (by norm_num) h8 (by norm_num) h3
  have h41 : OMA.S_oeis_a087847.a 41 = 9 :=
    oeis_a087847_step 41 9 8 8 8 3 1 (by norm_num) h40 (by norm_num) (by norm_num)
      h32 h37 (by norm_num) (by norm_num) h33 (by norm_num) h8 (by norm_num) h3
  have h42 : OMA.S_oeis_a087847.a 42 = 9 :=
    oeis_a087847_step 42 9 8 8 8 3 1 (by norm_num) h41 (by norm_num) (by norm_num)
      h33 h38 (by norm_num) (by norm_num) h34 (by norm_num) h8 (by norm_num) h3
  have h43 : OMA.S_oeis_a087847.a 43 = 9 :=
    oeis_a087847_step 43 9 8 8 8 3 1 (by norm_num) h42 (by norm_num) (by norm_num)
      h34 h39 (by norm_num) (by norm_num) h35 (by norm_num) h8 (by norm_num) h3
  have h44 : OMA.S_oeis_a087847.a 44 = 9 :=
    oeis_a087847_step 44 9 8 9 8 3 1 (by norm_num) h43 (by norm_num) (by norm_num)
      h35 h40 (by norm_num) (by norm_num) h35 (by norm_num) h8 (by norm_num) h3
  have h45 : OMA.S_oeis_a087847.a 45 = 9 :=
    oeis_a087847_step 45 9 8 9 8 3 1 (by norm_num) h44 (by norm_num) (by norm_num)
      h36 h41 (by norm_num) (by norm_num) h36 (by norm_num) h8 (by norm_num) h3
  have h46 : OMA.S_oeis_a087847.a 46 = 9 :=
    oeis_a087847_step 46 9 8 9 8 3 1 (by norm_num) h45 (by norm_num) (by norm_num)
      h37 h42 (by norm_num) (by norm_num) h37 (by norm_num) h8 (by norm_num) h3
  have h47 : OMA.S_oeis_a087847.a 47 = 9 :=
    oeis_a087847_step 47 9 8 9 8 3 1 (by norm_num) h46 (by norm_num) (by norm_num)
      h38 h43 (by norm_num) (by norm_num) h38 (by norm_num) h8 (by norm_num) h3
  have h48 : OMA.S_oeis_a087847.a 48 = 9 :=
    oeis_a087847_step 48 9 8 9 8 3 1 (by norm_num) h47 (by norm_num) (by norm_num)
      h39 h44 (by norm_num) (by norm_num) h39 (by norm_num) h8 (by norm_num) h3
  have h49 : OMA.S_oeis_a087847.a 49 = 10 :=
    oeis_a087847_step 49 9 9 9 9 3 1 (by norm_num) h48 (by norm_num) (by norm_num)
      h40 h45 (by norm_num) (by norm_num) h40 (by norm_num) h9 (by norm_num) h3
  have h50 : OMA.S_oeis_a087847.a 50 = 10 :=
    oeis_a087847_step 50 10 9 9 9 3 1 (by norm_num) h49 (by norm_num) (by norm_num)
      h40 h46 (by norm_num) (by norm_num) h41 (by norm_num) h9 (by norm_num) h3
  have h51 : OMA.S_oeis_a087847.a 51 = 10 :=
    oeis_a087847_step 51 10 9 9 9 3 1 (by norm_num) h50 (by norm_num) (by norm_num)
      h41 h47 (by norm_num) (by norm_num) h42 (by norm_num) h9 (by norm_num) h3
  have h52 : OMA.S_oeis_a087847.a 52 = 10 :=
    oeis_a087847_step 52 10 9 9 9 3 1 (by norm_num) h51 (by norm_num) (by norm_num)
      h42 h48 (by norm_num) (by norm_num) h43 (by norm_num) h9 (by norm_num) h3
  have h53 : OMA.S_oeis_a087847.a 53 = 10 :=
    oeis_a087847_step 53 10 9 10 9 3 1 (by norm_num) h52 (by norm_num) (by norm_num)
      h43 h49 (by norm_num) (by norm_num) h43 (by norm_num) h9 (by norm_num) h3
  have h54 : OMA.S_oeis_a087847.a 54 = 10 :=
    oeis_a087847_step 54 10 9 10 9 3 1 (by norm_num) h53 (by norm_num) (by norm_num)
      h44 h50 (by norm_num) (by norm_num) h44 (by norm_num) h9 (by norm_num) h3
  have h55 : OMA.S_oeis_a087847.a 55 = 10 :=
    oeis_a087847_step 55 10 9 10 9 3 1 (by norm_num) h54 (by norm_num) (by norm_num)
      h45 h51 (by norm_num) (by norm_num) h45 (by norm_num) h9 (by norm_num) h3
  have h56 : OMA.S_oeis_a087847.a 56 = 10 :=
    oeis_a087847_step 56 10 9 10 9 3 1 (by norm_num) h55 (by norm_num) (by norm_num)
      h46 h52 (by norm_num) (by norm_num) h46 (by norm_num) h9 (by norm_num) h3
  have h57 : OMA.S_oeis_a087847.a 57 = 10 :=
    oeis_a087847_step 57 10 9 10 9 3 1 (by norm_num) h56 (by norm_num) (by norm_num)
      h47 h53 (by norm_num) (by norm_num) h47 (by norm_num) h9 (by norm_num) h3
  have h58 : OMA.S_oeis_a087847.a 58 = 10 :=
    oeis_a087847_step 58 10 9 10 9 3 1 (by norm_num) h57 (by norm_num) (by norm_num)
      h48 h54 (by norm_num) (by norm_num) h48 (by norm_num) h9 (by norm_num) h3
  have h59 : OMA.S_oeis_a087847.a 59 = 11 :=
    oeis_a087847_step 59 10 10 10 10 4 1 (by norm_num) h58 (by norm_num) (by norm_num)
      h49 h55 (by norm_num) (by norm_num) h49 (by norm_num) h10 (by norm_num) h4
  have h60 : OMA.S_oeis_a087847.a 60 = 11 :=
    oeis_a087847_step 60 11 10 10 10 4 1 (by norm_num) h59 (by norm_num) (by norm_num)
      h49 h56 (by norm_num) (by norm_num) h50 (by norm_num) h10 (by norm_num) h4
  have h61 : OMA.S_oeis_a087847.a 61 = 11 :=
    oeis_a087847_step 61 11 10 10 10 4 1 (by norm_num) h60 (by norm_num) (by norm_num)
      h50 h57 (by norm_num) (by norm_num) h51 (by norm_num) h10 (by norm_num) h4
  have h62 : OMA.S_oeis_a087847.a 62 = 11 :=
    oeis_a087847_step 62 11 10 10 10 4 1 (by norm_num) h61 (by norm_num) (by norm_num)
      h51 h58 (by norm_num) (by norm_num) h52 (by norm_num) h10 (by norm_num) h4
  have h63 : OMA.S_oeis_a087847.a 63 = 11 :=
    oeis_a087847_step 63 11 10 11 10 4 1 (by norm_num) h62 (by norm_num) (by norm_num)
      h52 h59 (by norm_num) (by norm_num) h52 (by norm_num) h10 (by norm_num) h4
  have h64 : OMA.S_oeis_a087847.a 64 = 11 :=
    oeis_a087847_step 64 11 10 11 10 4 1 (by norm_num) h63 (by norm_num) (by norm_num)
      h53 h60 (by norm_num) (by norm_num) h53 (by norm_num) h10 (by norm_num) h4
  have h65 : OMA.S_oeis_a087847.a 65 = 11 :=
    oeis_a087847_step 65 11 10 11 10 4 1 (by norm_num) h64 (by norm_num) (by norm_num)
      h54 h61 (by norm_num) (by norm_num) h54 (by norm_num) h10 (by norm_num) h4
  have h66 : OMA.S_oeis_a087847.a 66 = 11 :=
    oeis_a087847_step 66 11 10 11 10 4 1 (by norm_num) h65 (by norm_num) (by norm_num)
      h55 h62 (by norm_num) (by norm_num) h55 (by norm_num) h10 (by norm_num) h4
  have h67 : OMA.S_oeis_a087847.a 67 = 11 :=
    oeis_a087847_step 67 11 10 11 10 4 1 (by norm_num) h66 (by norm_num) (by norm_num)
      h56 h63 (by norm_num) (by norm_num) h56 (by norm_num) h10 (by norm_num) h4
  have h68 : OMA.S_oeis_a087847.a 68 = 11 :=
    oeis_a087847_step 68 11 10 11 10 4 1 (by norm_num) h67 (by norm_num) (by norm_num)
      h57 h64 (by norm_num) (by norm_num) h57 (by norm_num) h10 (by norm_num) h4
  have h69 : OMA.S_oeis_a087847.a 69 = 11 :=
    oeis_a087847_step 69 11 10 11 10 4 1 (by norm_num) h68 (by norm_num) (by norm_num)
      h58 h65 (by norm_num) (by norm_num) h58 (by norm_num) h10 (by norm_num) h4
  have h70 : OMA.S_oeis_a087847.a 70 = 12 :=
    oeis_a087847_step 70 11 11 11 11 4 1 (by norm_num) h69 (by norm_num) (by norm_num)
      h59 h66 (by norm_num) (by norm_num) h59 (by norm_num) h11 (by norm_num) h4
  have h71 : OMA.S_oeis_a087847.a 71 = 12 :=
    oeis_a087847_step 71 12 11 11 11 4 1 (by norm_num) h70 (by norm_num) (by norm_num)
      h59 h67 (by norm_num) (by norm_num) h60 (by norm_num) h11 (by norm_num) h4
  have h72 : OMA.S_oeis_a087847.a 72 = 12 :=
    oeis_a087847_step 72 12 11 11 11 4 1 (by norm_num) h71 (by norm_num) (by norm_num)
      h60 h68 (by norm_num) (by norm_num) h61 (by norm_num) h11 (by norm_num) h4
  have h73 : OMA.S_oeis_a087847.a 73 = 12 :=
    oeis_a087847_step 73 12 11 11 11 4 1 (by norm_num) h72 (by norm_num) (by norm_num)
      h61 h69 (by norm_num) (by norm_num) h62 (by norm_num) h11 (by norm_num) h4
  have h74 : OMA.S_oeis_a087847.a 74 = 12 :=
    oeis_a087847_step 74 12 11 12 11 4 1 (by norm_num) h73 (by norm_num) (by norm_num)
      h62 h70 (by norm_num) (by norm_num) h62 (by norm_num) h11 (by norm_num) h4
  have h75 : OMA.S_oeis_a087847.a 75 = 12 :=
    oeis_a087847_step 75 12 11 12 11 4 1 (by norm_num) h74 (by norm_num) (by norm_num)
      h63 h71 (by norm_num) (by norm_num) h63 (by norm_num) h11 (by norm_num) h4
  have h76 : OMA.S_oeis_a087847.a 76 = 12 :=
    oeis_a087847_step 76 12 11 12 11 4 1 (by norm_num) h75 (by norm_num) (by norm_num)
      h64 h72 (by norm_num) (by norm_num) h64 (by norm_num) h11 (by norm_num) h4
  have h77 : OMA.S_oeis_a087847.a 77 = 12 :=
    oeis_a087847_step 77 12 11 12 11 4 1 (by norm_num) h76 (by norm_num) (by norm_num)
      h65 h73 (by norm_num) (by norm_num) h65 (by norm_num) h11 (by norm_num) h4
  have h78 : OMA.S_oeis_a087847.a 78 = 12 :=
    oeis_a087847_step 78 12 11 12 11 4 1 (by norm_num) h77 (by norm_num) (by norm_num)
      h66 h74 (by norm_num) (by norm_num) h66 (by norm_num) h11 (by norm_num) h4
  have h79 : OMA.S_oeis_a087847.a 79 = 12 :=
    oeis_a087847_step 79 12 11 12 11 4 1 (by norm_num) h78 (by norm_num) (by norm_num)
      h67 h75 (by norm_num) (by norm_num) h67 (by norm_num) h11 (by norm_num) h4
  have h80 : OMA.S_oeis_a087847.a 80 = 12 :=
    oeis_a087847_step 80 12 11 12 11 4 1 (by norm_num) h79 (by norm_num) (by norm_num)
      h68 h76 (by norm_num) (by norm_num) h68 (by norm_num) h11 (by norm_num) h4
  have h81 : OMA.S_oeis_a087847.a 81 = 12 :=
    oeis_a087847_step 81 12 11 12 11 4 1 (by norm_num) h80 (by norm_num) (by norm_num)
      h69 h77 (by norm_num) (by norm_num) h69 (by norm_num) h11 (by norm_num) h4
  have h82 : OMA.S_oeis_a087847.a 82 = 13 :=
    oeis_a087847_step 82 12 12 12 12 4 1 (by norm_num) h81 (by norm_num) (by norm_num)
      h70 h78 (by norm_num) (by norm_num) h70 (by norm_num) h12 (by norm_num) h4
  have h83 : OMA.S_oeis_a087847.a 83 = 13 :=
    oeis_a087847_step 83 13 12 12 12 4 1 (by norm_num) h82 (by norm_num) (by norm_num)
      h70 h79 (by norm_num) (by norm_num) h71 (by norm_num) h12 (by norm_num) h4
  have h84 : OMA.S_oeis_a087847.a 84 = 13 :=
    oeis_a087847_step 84 13 12 12 12 4 1 (by norm_num) h83 (by norm_num) (by norm_num)
      h71 h80 (by norm_num) (by norm_num) h72 (by norm_num) h12 (by norm_num) h4
  have h85 : OMA.S_oeis_a087847.a 85 = 13 :=
    oeis_a087847_step 85 13 12 12 12 4 1 (by norm_num) h84 (by norm_num) (by norm_num)
      h72 h81 (by norm_num) (by norm_num) h73 (by norm_num) h12 (by norm_num) h4
  have h86 : OMA.S_oeis_a087847.a 86 = 13 :=
    oeis_a087847_step 86 13 12 13 12 4 1 (by norm_num) h85 (by norm_num) (by norm_num)
      h73 h82 (by norm_num) (by norm_num) h73 (by norm_num) h12 (by norm_num) h4
  have h87 : OMA.S_oeis_a087847.a 87 = 13 :=
    oeis_a087847_step 87 13 12 13 12 4 1 (by norm_num) h86 (by norm_num) (by norm_num)
      h74 h83 (by norm_num) (by norm_num) h74 (by norm_num) h12 (by norm_num) h4
  have h88 : OMA.S_oeis_a087847.a 88 = 13 :=
    oeis_a087847_step 88 13 12 13 12 4 1 (by norm_num) h87 (by norm_num) (by norm_num)
      h75 h84 (by norm_num) (by norm_num) h75 (by norm_num) h12 (by norm_num) h4
  have h89 : OMA.S_oeis_a087847.a 89 = 13 :=
    oeis_a087847_step 89 13 12 13 12 4 1 (by norm_num) h88 (by norm_num) (by norm_num)
      h76 h85 (by norm_num) (by norm_num) h76 (by norm_num) h12 (by norm_num) h4
  have h90 : OMA.S_oeis_a087847.a 90 = 13 :=
    oeis_a087847_step 90 13 12 13 12 4 1 (by norm_num) h89 (by norm_num) (by norm_num)
      h77 h86 (by norm_num) (by norm_num) h77 (by norm_num) h12 (by norm_num) h4
  have h91 : OMA.S_oeis_a087847.a 91 = 13 :=
    oeis_a087847_step 91 13 12 13 12 4 1 (by norm_num) h90 (by norm_num) (by norm_num)
      h78 h87 (by norm_num) (by norm_num) h78 (by norm_num) h12 (by norm_num) h4
  have h92 : OMA.S_oeis_a087847.a 92 = 13 :=
    oeis_a087847_step 92 13 12 13 12 4 1 (by norm_num) h91 (by norm_num) (by norm_num)
      h79 h88 (by norm_num) (by norm_num) h79 (by norm_num) h12 (by norm_num) h4
  have h93 : OMA.S_oeis_a087847.a 93 = 13 :=
    oeis_a087847_step 93 13 12 13 12 4 1 (by norm_num) h92 (by norm_num) (by norm_num)
      h80 h89 (by norm_num) (by norm_num) h80 (by norm_num) h12 (by norm_num) h4
  have h94 : OMA.S_oeis_a087847.a 94 = 13 :=
    oeis_a087847_step 94 13 12 13 12 4 1 (by norm_num) h93 (by norm_num) (by norm_num)
      h81 h90 (by norm_num) (by norm_num) h81 (by norm_num) h12 (by norm_num) h4
  have h95 : OMA.S_oeis_a087847.a 95 = 14 :=
    oeis_a087847_step 95 13 13 13 13 4 1 (by norm_num) h94 (by norm_num) (by norm_num)
      h82 h91 (by norm_num) (by norm_num) h82 (by norm_num) h13 (by norm_num) h4
  have h96 : OMA.S_oeis_a087847.a 96 = 14 :=
    oeis_a087847_step 96 14 13 13 13 4 1 (by norm_num) h95 (by norm_num) (by norm_num)
      h82 h92 (by norm_num) (by norm_num) h83 (by norm_num) h13 (by norm_num) h4
  have h97 : OMA.S_oeis_a087847.a 97 = 14 :=
    oeis_a087847_step 97 14 13 13 13 4 1 (by norm_num) h96 (by norm_num) (by norm_num)
      h83 h93 (by norm_num) (by norm_num) h84 (by norm_num) h13 (by norm_num) h4
  have h98 : OMA.S_oeis_a087847.a 98 = 14 :=
    oeis_a087847_step 98 14 13 13 13 4 1 (by norm_num) h97 (by norm_num) (by norm_num)
      h84 h94 (by norm_num) (by norm_num) h85 (by norm_num) h13 (by norm_num) h4
  have h99 : OMA.S_oeis_a087847.a 99 = 14 :=
    oeis_a087847_step 99 14 13 14 13 4 1 (by norm_num) h98 (by norm_num) (by norm_num)
      h85 h95 (by norm_num) (by norm_num) h85 (by norm_num) h13 (by norm_num) h4
  have h100 : OMA.S_oeis_a087847.a 100 = 14 :=
    oeis_a087847_step 100 14 13 14 13 4 1 (by norm_num) h99 (by norm_num) (by norm_num)
      h86 h96 (by norm_num) (by norm_num) h86 (by norm_num) h13 (by norm_num) h4
  have h101 : OMA.S_oeis_a087847.a 101 = 14 :=
    oeis_a087847_step 101 14 13 14 13 4 1 (by norm_num) h100 (by norm_num) (by norm_num)
      h87 h97 (by norm_num) (by norm_num) h87 (by norm_num) h13 (by norm_num) h4
  have h102 : OMA.S_oeis_a087847.a 102 = 14 :=
    oeis_a087847_step 102 14 13 14 13 4 1 (by norm_num) h101 (by norm_num) (by norm_num)
      h88 h98 (by norm_num) (by norm_num) h88 (by norm_num) h13 (by norm_num) h4
  have h103 : OMA.S_oeis_a087847.a 103 = 14 :=
    oeis_a087847_step 103 14 13 14 13 4 1 (by norm_num) h102 (by norm_num) (by norm_num)
      h89 h99 (by norm_num) (by norm_num) h89 (by norm_num) h13 (by norm_num) h4
  have h104 : OMA.S_oeis_a087847.a 104 = 14 :=
    oeis_a087847_step 104 14 13 14 13 4 1 (by norm_num) h103 (by norm_num) (by norm_num)
      h90 h100 (by norm_num) (by norm_num) h90 (by norm_num) h13 (by norm_num) h4
  have h105 : OMA.S_oeis_a087847.a 105 = 14 :=
    oeis_a087847_step 105 14 13 14 13 4 1 (by norm_num) h104 (by norm_num) (by norm_num)
      h91 h101 (by norm_num) (by norm_num) h91 (by norm_num) h13 (by norm_num) h4
  have h106 : OMA.S_oeis_a087847.a 106 = 14 :=
    oeis_a087847_step 106 14 13 14 13 4 1 (by norm_num) h105 (by norm_num) (by norm_num)
      h92 h102 (by norm_num) (by norm_num) h92 (by norm_num) h13 (by norm_num) h4
  have h107 : OMA.S_oeis_a087847.a 107 = 14 :=
    oeis_a087847_step 107 14 13 14 13 4 1 (by norm_num) h106 (by norm_num) (by norm_num)
      h93 h103 (by norm_num) (by norm_num) h93 (by norm_num) h13 (by norm_num) h4
  have h108 : OMA.S_oeis_a087847.a 108 = 14 :=
    oeis_a087847_step 108 14 13 14 13 4 1 (by norm_num) h107 (by norm_num) (by norm_num)
      h94 h104 (by norm_num) (by norm_num) h94 (by norm_num) h13 (by norm_num) h4
  have h109 : OMA.S_oeis_a087847.a 109 = 16 :=
    oeis_a087847_step 109 14 14 14 14 5 2 (by norm_num) h108 (by norm_num) (by norm_num)
      h95 h105 (by norm_num) (by norm_num) h95 (by norm_num) h14 (by norm_num) h5
  constructor
  · refine ⟨by norm_num, ?_⟩
    rw [h109, oeis_a087847_A 106 15 (by norm_num) (by norm_num)]
    norm_num
  · rintro n ⟨hn3, hne⟩
    by_contra hlt
    have hlt' : n < 109 := by omega
    apply hne
    interval_cases n
    · rw [h4]
      exact (oeis_a087847_A 1 1 (by norm_num) (by norm_num)).symm
    · rw [h5]
      exact (oeis_a087847_A 2 2 (by norm_num) (by norm_num)).symm
    · rw [h6]
      exact (oeis_a087847_A 3 2 (by norm_num) (by norm_num)).symm
    · rw [h7]
      exact (oeis_a087847_A 4 3 (by norm_num) (by norm_num)).symm
    · rw [h8]
      exact (oeis_a087847_A 5 3 (by norm_num) (by norm_num)).symm
    · rw [h9]
      exact (oeis_a087847_A 6 3 (by norm_num) (by norm_num)).symm
    · rw [h10]
      exact (oeis_a087847_A 7 4 (by norm_num) (by norm_num)).symm
    · rw [h11]
      exact (oeis_a087847_A 8 4 (by norm_num) (by norm_num)).symm
    · rw [h12]
      exact (oeis_a087847_A 9 4 (by norm_num) (by norm_num)).symm
    · rw [h13]
      exact (oeis_a087847_A 10 4 (by norm_num) (by norm_num)).symm
    · rw [h14]
      exact (oeis_a087847_A 11 5 (by norm_num) (by norm_num)).symm
    · rw [h15]
      exact (oeis_a087847_A 12 5 (by norm_num) (by norm_num)).symm
    · rw [h16]
      exact (oeis_a087847_A 13 5 (by norm_num) (by norm_num)).symm
    · rw [h17]
      exact (oeis_a087847_A 14 5 (by norm_num) (by norm_num)).symm
    · rw [h18]
      exact (oeis_a087847_A 15 5 (by norm_num) (by norm_num)).symm
    · rw [h19]
      exact (oeis_a087847_A 16 6 (by norm_num) (by norm_num)).symm
    · rw [h20]
      exact (oeis_a087847_A 17 6 (by norm_num) (by norm_num)).symm
    · rw [h21]
      exact (oeis_a087847_A 18 6 (by norm_num) (by norm_num)).symm
    · rw [h22]
      exact (oeis_a087847_A 19 6 (by norm_num) (by norm_num)).symm
    · rw [h23]
      exact (oeis_a087847_A 20 6 (by norm_num) (by norm_num)).symm
    · rw [h24]
      exact (oeis_a087847_A 21 6 (by norm_num) (by norm_num)).symm
    · rw [h25]
      exact (oeis_a087847_A 22 7 (by norm_num) (by norm_num)).symm
    · rw [h26]
      exact (oeis_a087847_A 23 7 (by norm_num) (by norm_num)).symm
    · rw [h27]
      exact (oeis_a087847_A 24 7 (by norm_num) (by norm_num)).symm
    · rw [h28]
      exact (oeis_a087847_A 25 7 (by norm_num) (by norm_num)).symm
    · rw [h29]
      exact (oeis_a087847_A 26 7 (by norm_num) (by norm_num)).symm
    · rw [h30]
      exact (oeis_a087847_A 27 7 (by norm_num) (by norm_num)).symm
    · rw [h31]
      exact (oeis_a087847_A 28 7 (by norm_num) (by norm_num)).symm
    · rw [h32]
      exact (oeis_a087847_A 29 8 (by norm_num) (by norm_num)).symm
    · rw [h33]
      exact (oeis_a087847_A 30 8 (by norm_num) (by norm_num)).symm
    · rw [h34]
      exact (oeis_a087847_A 31 8 (by norm_num) (by norm_num)).symm
    · rw [h35]
      exact (oeis_a087847_A 32 8 (by norm_num) (by norm_num)).symm
    · rw [h36]
      exact (oeis_a087847_A 33 8 (by norm_num) (by norm_num)).symm
    · rw [h37]
      exact (oeis_a087847_A 34 8 (by norm_num) (by norm_num)).symm
    · rw [h38]
      exact (oeis_a087847_A 35 8 (by norm_num) (by norm_num)).symm
    · rw [h39]
      exact (oeis_a087847_A 36 8 (by norm_num) (by norm_num)).symm
    · rw [h40]
      exact (oeis_a087847_A 37 9 (by norm_num) (by norm_num)).symm
    · rw [h41]
      exact (oeis_a087847_A 38 9 (by norm_num) (by norm_num)).symm
    · rw [h42]
      exact (oeis_a087847_A 39 9 (by norm_num) (by norm_num)).symm
    · rw [h43]
      exact (oeis_a087847_A 40 9 (by norm_num) (by norm_num)).symm
    · rw [h44]
      exact (oeis_a087847_A 41 9 (by norm_num) (by norm_num)).symm
    · rw [h45]
      exact (oeis_a087847_A 42 9 (by norm_num) (by norm_num)).symm
    · rw [h46]
      exact (oeis_a087847_A 43 9 (by norm_num) (by norm_num)).symm
    · rw [h47]
      exact (oeis_a087847_A 44 9 (by norm_num) (by norm_num)).symm
    · rw [h48]
      exact (oeis_a087847_A 45 9 (by norm_num) (by norm_num)).symm
    · rw [h49]
      exact (oeis_a087847_A 46 10 (by norm_num) (by norm_num)).symm
    · rw [h50]
      exact (oeis_a087847_A 47 10 (by norm_num) (by norm_num)).symm
    · rw [h51]
      exact (oeis_a087847_A 48 10 (by norm_num) (by norm_num)).symm
    · rw [h52]
      exact (oeis_a087847_A 49 10 (by norm_num) (by norm_num)).symm
    · rw [h53]
      exact (oeis_a087847_A 50 10 (by norm_num) (by norm_num)).symm
    · rw [h54]
      exact (oeis_a087847_A 51 10 (by norm_num) (by norm_num)).symm
    · rw [h55]
      exact (oeis_a087847_A 52 10 (by norm_num) (by norm_num)).symm
    · rw [h56]
      exact (oeis_a087847_A 53 10 (by norm_num) (by norm_num)).symm
    · rw [h57]
      exact (oeis_a087847_A 54 10 (by norm_num) (by norm_num)).symm
    · rw [h58]
      exact (oeis_a087847_A 55 10 (by norm_num) (by norm_num)).symm
    · rw [h59]
      exact (oeis_a087847_A 56 11 (by norm_num) (by norm_num)).symm
    · rw [h60]
      exact (oeis_a087847_A 57 11 (by norm_num) (by norm_num)).symm
    · rw [h61]
      exact (oeis_a087847_A 58 11 (by norm_num) (by norm_num)).symm
    · rw [h62]
      exact (oeis_a087847_A 59 11 (by norm_num) (by norm_num)).symm
    · rw [h63]
      exact (oeis_a087847_A 60 11 (by norm_num) (by norm_num)).symm
    · rw [h64]
      exact (oeis_a087847_A 61 11 (by norm_num) (by norm_num)).symm
    · rw [h65]
      exact (oeis_a087847_A 62 11 (by norm_num) (by norm_num)).symm
    · rw [h66]
      exact (oeis_a087847_A 63 11 (by norm_num) (by norm_num)).symm
    · rw [h67]
      exact (oeis_a087847_A 64 11 (by norm_num) (by norm_num)).symm
    · rw [h68]
      exact (oeis_a087847_A 65 11 (by norm_num) (by norm_num)).symm
    · rw [h69]
      exact (oeis_a087847_A 66 11 (by norm_num) (by norm_num)).symm
    · rw [h70]
      exact (oeis_a087847_A 67 12 (by norm_num) (by norm_num)).symm
    · rw [h71]
      exact (oeis_a087847_A 68 12 (by norm_num) (by norm_num)).symm
    · rw [h72]
      exact (oeis_a087847_A 69 12 (by norm_num) (by norm_num)).symm
    · rw [h73]
      exact (oeis_a087847_A 70 12 (by norm_num) (by norm_num)).symm
    · rw [h74]
      exact (oeis_a087847_A 71 12 (by norm_num) (by norm_num)).symm
    · rw [h75]
      exact (oeis_a087847_A 72 12 (by norm_num) (by norm_num)).symm
    · rw [h76]
      exact (oeis_a087847_A 73 12 (by norm_num) (by norm_num)).symm
    · rw [h77]
      exact (oeis_a087847_A 74 12 (by norm_num) (by norm_num)).symm
    · rw [h78]
      exact (oeis_a087847_A 75 12 (by norm_num) (by norm_num)).symm
    · rw [h79]
      exact (oeis_a087847_A 76 12 (by norm_num) (by norm_num)).symm
    · rw [h80]
      exact (oeis_a087847_A 77 12 (by norm_num) (by norm_num)).symm
    · rw [h81]
      exact (oeis_a087847_A 78 12 (by norm_num) (by norm_num)).symm
    · rw [h82]
      exact (oeis_a087847_A 79 13 (by norm_num) (by norm_num)).symm
    · rw [h83]
      exact (oeis_a087847_A 80 13 (by norm_num) (by norm_num)).symm
    · rw [h84]
      exact (oeis_a087847_A 81 13 (by norm_num) (by norm_num)).symm
    · rw [h85]
      exact (oeis_a087847_A 82 13 (by norm_num) (by norm_num)).symm
    · rw [h86]
      exact (oeis_a087847_A 83 13 (by norm_num) (by norm_num)).symm
    · rw [h87]
      exact (oeis_a087847_A 84 13 (by norm_num) (by norm_num)).symm
    · rw [h88]
      exact (oeis_a087847_A 85 13 (by norm_num) (by norm_num)).symm
    · rw [h89]
      exact (oeis_a087847_A 86 13 (by norm_num) (by norm_num)).symm
    · rw [h90]
      exact (oeis_a087847_A 87 13 (by norm_num) (by norm_num)).symm
    · rw [h91]
      exact (oeis_a087847_A 88 13 (by norm_num) (by norm_num)).symm
    · rw [h92]
      exact (oeis_a087847_A 89 13 (by norm_num) (by norm_num)).symm
    · rw [h93]
      exact (oeis_a087847_A 90 13 (by norm_num) (by norm_num)).symm
    · rw [h94]
      exact (oeis_a087847_A 91 13 (by norm_num) (by norm_num)).symm
    · rw [h95]
      exact (oeis_a087847_A 92 14 (by norm_num) (by norm_num)).symm
    · rw [h96]
      exact (oeis_a087847_A 93 14 (by norm_num) (by norm_num)).symm
    · rw [h97]
      exact (oeis_a087847_A 94 14 (by norm_num) (by norm_num)).symm
    · rw [h98]
      exact (oeis_a087847_A 95 14 (by norm_num) (by norm_num)).symm
    · rw [h99]
      exact (oeis_a087847_A 96 14 (by norm_num) (by norm_num)).symm
    · rw [h100]
      exact (oeis_a087847_A 97 14 (by norm_num) (by norm_num)).symm
    · rw [h101]
      exact (oeis_a087847_A 98 14 (by norm_num) (by norm_num)).symm
    · rw [h102]
      exact (oeis_a087847_A 99 14 (by norm_num) (by norm_num)).symm
    · rw [h103]
      exact (oeis_a087847_A 100 14 (by norm_num) (by norm_num)).symm
    · rw [h104]
      exact (oeis_a087847_A 101 14 (by norm_num) (by norm_num)).symm
    · rw [h105]
      exact (oeis_a087847_A 102 14 (by norm_num) (by norm_num)).symm
    · rw [h106]
      exact (oeis_a087847_A 103 14 (by norm_num) (by norm_num)).symm
    · rw [h107]
      exact (oeis_a087847_A 104 14 (by norm_num) (by norm_num)).symm
    · rw [h108]
      exact (oeis_a087847_A 105 14 (by norm_num) (by norm_num)).symm
