import OMAReductions.R_oeis_a113576_R1

-- Credit: @joy13975

namespace OMA.PalindromicPrimes

-- Process a hexadecimal digit per step and reduce before reading the next one.
private def residue (a m : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1 % m
  | k + 1, e => ((residue a m k (e / 16)) ^ 16 * a ^ (e % 16)) % m

private def modPower (a e m : ℕ) : ℕ :=
  residue a m (Nat.log 16 e + 1) e

private theorem cast_residue (a m k e : ℕ) (h : e < 16 ^ k) :
    (residue a m k e : ZMod m) = (a : ZMod m) ^ e := by
  induction k generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this, residue, ZMod.natCast_mod]
  | succ k ih =>
    have hd : e / 16 < 16 ^ k :=
      (Nat.div_lt_iff_lt_mul (by decide : 0 < 16)).2 (by simpa [pow_succ] using h)
    simp only [residue, ZMod.natCast_mod, Nat.cast_mul, Nat.cast_pow, ih _ hd]
    rw [← pow_mul, ← pow_add]
    congr 1
    omega

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n :=
  cast_residue _ _ _ _ (Nat.lt_pow_succ_log_self (by decide) n)

private def factored (factors : List (ℕ × ℕ)) : ℕ :=
  (factors.map fun t => t.1 ^ t.2).prod

private theorem factor_mem {q : ℕ} (hq : q.Prime) (fs : List (ℕ × ℕ))
    (hp : ∀ t ∈ fs, Nat.Prime t.1) (hd : q ∣ factored fs) :
    ∃ t ∈ fs, q = t.1 := by
  induction fs with
  | nil => exact (hq.not_dvd_one hd).elim
  | cons t ts ih =>
    rcases hq.dvd_mul.mp (show q ∣ t.1 ^ t.2 * factored ts from hd) with h | h
    · exact ⟨t, List.mem_cons_self, (Nat.prime_dvd_prime_iff_eq hq (hp t (by simp))).mp
        (hq.dvd_of_dvd_pow h)⟩
    · obtain ⟨u, hu, eq⟩ := ih (fun s hs => hp s (by simp [hs])) h
      exact ⟨u, List.mem_cons_of_mem _ hu, eq⟩

-- The certified element has order F modulo every prime divisor of N.
private theorem certifiedPrime (N b : ℕ) (fs : List (ℕ × ℕ))
    (hn : 1 < N) (hf : 0 < factored fs) (size : N < (factored fs + 1)^2)
    (first : modPower b (factored fs) N = 1)
    (tests : ∀ t ∈ fs, Nat.Prime t.1 ∧
      Nat.Coprime (modPower b (factored fs / t.1) N + N - 1) N) : N.Prime := by
  by_contra h
  let r := N.minFac
  have hr : r.Prime := Nat.minFac_prime (by omega : N ≠ 1)
  let : Fact r.Prime := ⟨hr⟩
  let f : ZMod N →+* ZMod r := ZMod.castHom (Nat.minFac_dvd N) (ZMod r)
  let z := f (b : ZMod N)
  have pow_one : z ^ factored fs = 1 := by
    change f (b : ZMod N) ^ _ = 1
    rw [← map_pow, ← cast_modPower, first, Nat.cast_one, map_one]
  have primitive (q : ℕ) (hq : q.Prime) (hd : q ∣ factored fs) :
      z ^ (factored fs / q) ≠ 1 := by
    obtain ⟨t, ht, rfl⟩ := factor_mem hq fs (fun t ht => (tests t ht).1) hd
    let v := modPower b (factored fs / t.1) N
    have hu := (ZMod.isUnit_iff_coprime (v + N - 1) N).2 (tests t ht).2
    have hev : ((v + N - 1 : ℕ) : ZMod N) = (b : ZMod N) ^ (factored fs / t.1) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ v + N), Nat.cast_add, ZMod.natCast_self, add_zero,
        Nat.cast_one, cast_modPower]
    rw [hev] at hu
    have nonzero := (hu.map f).ne_zero
    rw [map_sub, map_pow, map_one] at nonzero
    exact sub_ne_zero.mp nonzero
  have hz : z ≠ 0 := by
    intro hzero
    rw [hzero, zero_pow (by omega : factored fs ≠ 0)] at pow_one
    exact zero_ne_one pow_one
  have order := orderOf_eq_of_pow_and_pow_div_prime hf pow_one primitive
  have dvd := ZMod.orderOf_dvd_card_sub_one hz
  rw [order] at dvd
  have small := Nat.le_of_dvd (by have := hr.two_le; omega : 0 < r - 1) dvd
  have lower : factored fs + 1 ≤ r := by omega
  exact (Nat.not_lt_of_ge ((Nat.pow_le_pow_left lower 2).trans
    (Nat.minFac_sq_le_self (by omega) h))) size

private structure Certificate where
  middle : ℕ
  zeros : ℕ
  generator : ℕ
  factors : List (ℕ × ℕ)

-- Each witness has a 1 at both ends and a centered block padded with zeros.
private def candidate (n : ℕ) (c : Certificate) : ℕ :=
  10^(2*n-2) + c.middle * 10^c.zeros + 1

private def base (n : ℕ) (c : Certificate) : ℕ :=
  let p := candidate n c
  modPower c.generator ((p - 1) / factored c.factors) p

private def decimalDigits : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k+1, p => if p = 0 then [] else p % 10 :: decimalDigits k (p / 10)

private theorem decimalDigits_eq (k p : ℕ) (h : p < 10^k) :
    decimalDigits k p = Nat.digits 10 p := by
  induction k generalizing p with
  | zero =>
    have : p = 0 := by simpa using h
    simp [this, decimalDigits]
  | succ k ih =>
    by_cases hz : p = 0
    · simp [hz, decimalDigits]
    · rw [decimalDigits, if_neg hz, Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hz,
        ih _ ((Nat.div_lt_iff_lt_mul (by decide : 0 < 10)).2 (by simpa [pow_succ] using h))]

private def checks (n : ℕ) (c : Certificate) : Bool :=
  let p := candidate n c
  let b := base n c
  let F := factored c.factors
  let ds := decimalDigits (2*n-1) p
  decide (1 < p ∧ 0 < F ∧ p < (F + 1)^2 ∧ modPower b F p = 1 ∧
    (∀ t ∈ c.factors, Nat.Prime t.1 ∧
      Nat.Coprime (modPower b (F / t.1) p + p - 1) p) ∧
    p < 10^(2*n-1) ∧ ds.length = 2*n-1 ∧ ds.reverse = ds ∧ 2*n-1 ∣ p-1)

private theorem witness {n : ℕ} {c : Certificate} (hc : checks n c = true) :
    ∃ x, OMA.S_oeis_a113576.IsOddPalindromicPrime n x := by
  obtain ⟨hn, hf, hsize, hpow, htests, hlen, digits⟩ := of_decide_eq_true hc
  rw [decimalDigits_eq _ _ hlen] at digits
  exact ⟨candidate n c, certifiedPrime _ (base n c) c.factors hn hf hsize hpow htests, digits⟩

-- One entry per odd digit length from 3 through 249. The factors specify F.
private def certificates : Array Certificate := #[
  ⟨5, 1, 6, [(2, 1), (3, 1), (5, 2)]⟩,
  ⟨3, 2, 2, [(2, 2), (5, 2), (103, 1)]⟩,
  ⟨8, 3, 13, [(2, 7), (3, 2)]⟩,
  ⟨161, 3, 7, [(2, 3), (3, 2), (5, 3), (31, 1)]⟩,
  ⟨39293, 3, 14, [(2, 3), (3, 2), (5, 3), (11, 1), (23, 1)]⟩,
  ⟨86168, 4, 22, [(2, 7), (3, 1), (5, 4), (7, 1)]⟩,
  ⟨80408, 5, 29, [(2, 8), (3, 1), (5, 5), (383, 1)]⟩,
  ⟨66366, 6, 3, [(2, 7), (5, 6), (17, 1), (31, 1)]⟩,
  ⟨48284, 7, 11, [(2, 9), (3, 3), (5, 7)]⟩,
  ⟨212, 9, 13, [(2, 11), (3, 1), (5, 9)]⟩,
  ⟨80508, 9, 3, [(2, 11), (5, 9), (23, 1), (41, 1)]⟩,
  ⟨93339, 10, 3, [(2, 10), (5, 10), (17, 1), (83, 1)]⟩,
  ⟨656, 12, 19, [(2, 16), (3, 3), (5, 12)]⟩,
  ⟨57375, 12, 3, [(2, 12), (5, 15)]⟩,
  ⟨831323138, 11, 14, [(2, 12), (3, 1), (5, 11), (31, 1), (41, 1), (131, 1)]⟩,
  ⟨848, 15, 19, [(2, 19), (3, 1), (5, 15)]⟩,
  ⟨63536, 15, 11, [(2, 19), (3, 1), (5, 15), (7, 1)]⟩,
  ⟨24542, 16, 23, [(2, 17), (3, 2), (5, 16), (37, 1)]⟩,
  ⟨32423, 17, 11, [(2, 17), (3, 1), (5, 17), (13, 1), (23, 1)]⟩,
  ⟨554484455, 16, 21, [(2, 16), (3, 2), (5, 17), (41, 1), (271, 1)]⟩,
  ⟨49694, 19, 11, [(2, 20), (3, 1), (5, 19), (43, 1)]⟩,
  ⟨75257, 20, 7, [(2, 20), (3, 2), (5, 20), (37, 1)]⟩,
  ⟨311868113, 19, 7, [(2, 19), (3, 1), (5, 19), (23, 1), (47, 1), (101, 1)]⟩,
  ⟨6251526, 21, 3, [(2, 22), (5, 21), (7, 3), (17, 1)]⟩,
  ⟨49994, 23, 7, [(2, 24), (3, 2), (5, 23), (17, 1)]⟩,
  ⟨671404176, 22, 3, [(2, 26), (5, 22), (23, 1), (53, 1)]⟩,
  ⟨57575, 25, 31, [(2, 25), (3, 1), (5, 27), (11, 1)]⟩,
  ⟨636737636, 24, 21, [(2, 26), (3, 1), (5, 24), (19, 1), (37, 1), (1847, 1)]⟩,
  ⟨822959228, 25, 17, [(2, 27), (3, 1), (5, 25), (19, 1), (59, 1)]⟩,
  ⟨799010997, 26, 3, [(2, 26), (5, 26), (41, 1), (61, 1), (251, 1)]⟩,
  ⟨989919989, 27, 17, [(2, 27), (3, 3), (5, 27), (7, 1), (37, 1), (41, 1)]⟩,
  ⟨25152, 30, 3, [(2, 36), (5, 30), (13, 1)]⟩,
  ⟨733828337, 29, 11, [(2, 29), (3, 2), (5, 29), (7, 1), (43, 1), (67, 1)]⟩,
  ⟨22022, 32, 11, [(2, 33), (3, 2), (5, 32), (23, 2)]⟩,
  ⟨994747499, 31, 13, [(2, 31), (3, 3), (5, 31), (23, 1), (71, 1)]⟩,
  ⟨761464167, 32, 3, [(2, 32), (5, 32), (73, 1), (541, 1)]⟩,
  ⟨65156, 35, 7, [(2, 37), (3, 1), (5, 35), (17, 1)]⟩,
  ⟨221575122, 34, 15, [(2, 35), (5, 34), (7, 1), (11, 1), (139, 1)]⟩,
  ⟨464, 38, 7, [(2, 42), (3, 1), (5, 38)]⟩,
  ⟨527808725, 36, 14, [(2, 36), (3, 4), (5, 38), (127, 2)]⟩,
  ⟨737, 40, 11, [(2, 40), (3, 2), (5, 40), (83, 1)]⟩,
  ⟨355606553, 38, 11, [(2, 38), (3, 1), (5, 38), (17, 1), (457, 1)]⟩,
  ⟨350787053, 39, 31, [(2, 39), (3, 1), (5, 39), (11, 1), (29, 1), (113, 1)]⟩,
  ⟨609101906, 40, 11, [(2, 41), (3, 1), (5, 40), (89, 1), (1231, 1)]⟩,
  ⟨229979922, 41, 3, [(2, 42), (5, 41), (7, 1), (13, 1), (283, 1)]⟩,
  ⟨956838659, 42, 13, [(2, 42), (3, 1), (5, 42), (31, 1), (37, 1), (109, 1)]⟩,
  ⟨641272146, 43, 3, [(2, 44), (5, 43), (19, 1), (29, 1), (61, 1)]⟩,
  ⟨75857, 46, 13, [(2, 46), (3, 1), (5, 46), (7, 1), (97, 2)]⟩,
  ⟨478636874, 45, 29, [(2, 46), (3, 2), (5, 45), (7, 3), (11, 1)]⟩,
  ⟨214151412, 46, 3, [(2, 48), (5, 46), (7, 1), (19, 1), (101, 1)]⟩,
  ⟨663404366, 47, 14, [(2, 48), (3, 1), (5, 47), (31, 1), (37, 1), (103, 1)]⟩,
  ⟨742333247, 48, 19, [(2, 48), (3, 2), (5, 48), (7, 1), (139, 1), (263, 1)]⟩,
  ⟨366797663, 49, 31, [(2, 49), (3, 2), (5, 49), (7, 1), (11, 1), (107, 1)]⟩,
  ⟨352474253, 50, 7, [(2, 50), (3, 2), (5, 50), (11, 1), (109, 1)]⟩,
  ⟨701646107, 51, 17, [(2, 51), (3, 1), (5, 51), (37, 1), (1721, 1)]⟩,
  ⟨882989288, 52, 22, [(2, 55), (3, 7), (5, 52)]⟩,
  ⟨78287, 55, 14, [(2, 55), (3, 1), (5, 55), (23, 1), (2593, 1)]⟩,
  ⟨867929768, 54, 17, [(2, 57), (3, 2), (5, 54), (13, 1), (19, 1)]⟩,
  ⟨569616965, 55, 11, [(2, 55), (3, 2), (5, 56), (7, 2), (17, 1)]⟩,
  ⟨30429090809092403, 52, 7, [(2, 52), (3, 2), (5, 52), (11, 2), (449, 1), (829, 1)]⟩,
  ⟨922747229, 57, 14, [(2, 57), (3, 3), (5, 57), (37, 1), (41, 1)]⟩,
  ⟨11511, 60, 6, [(2, 60), (5, 60), (7, 1), (373, 1)]⟩,
  ⟨782848287, 59, 3, [(2, 59), (5, 59), (7, 1), (11, 1), (127, 1), (877, 1)]⟩,
  ⟨336767633, 60, 33, [(2, 60), (3, 3), (5, 60), (17, 1), (43, 1)]⟩,
  ⟨3957593, 62, 17, [(2, 62), (3, 1), (5, 62), (131, 1), (419, 1)]⟩,
  ⟨577999775, 62, 34, [(2, 62), (3, 1), (5, 64), (7, 1), (19, 1), (487, 1)]⟩,
  ⟨599979995, 63, 23, [(2, 63), (3, 3), (5, 64), (29, 1), (31, 1)]⟩,
  ⟨435393534, 64, 3, [(2, 65), (5, 64), (73, 1), (137, 1)]⟩,
  ⟨459555954, 65, 6, [(2, 66), (5, 65), (7, 1), (19, 1), (139, 1)]⟩,
  ⟨105515501, 66, 7, [(2, 66), (3, 1), (5, 66), (37, 1), (47, 1), (2207, 1)]⟩,
  ⟨773434377, 67, 3, [(2, 67), (5, 67), (11, 1), (13, 1), (17, 1), (103, 1)]⟩,
  ⟨218181812, 68, 41, [(2, 70), (3, 1), (5, 68), (17, 1), (29, 1), (37, 1)]⟩,
  ⟨432797234, 69, 26, [(2, 70), (3, 1), (5, 69), (7, 2), (11, 1), (23, 2)]⟩,
  ⟨5073705, 71, 3, [(2, 71), (5, 72), (149, 1), (1613, 1)]⟩,
  ⟨601303106, 71, 7, [(2, 72), (3, 1), (5, 71), (59, 1), (101, 1)]⟩,
  ⟨33533, 74, 19, [(2, 74), (3, 3), (5, 74), (17, 1)]⟩,
  ⟨566616665, 73, 13, [(2, 73), (3, 1), (5, 74), (31, 1), (547, 1)]⟩,
  ⟨911040119, 74, 13, [(2, 74), (3, 4), (5, 74), (7, 2), (73, 1)]⟩,
  ⟨158484851, 75, 21, [(2, 75), (3, 3), (5, 75), (31, 1), (53, 1)]⟩,
  ⟨860929068, 76, 15, [(2, 78), (5, 76), (7, 2), (11, 1), (13, 2)]⟩,
  ⟨1906532356091, 75, 7, [(2, 75), (3, 1), (5, 75), (31, 1), (37, 1), (101, 1), (139, 1)]⟩,
  ⟨703252307, 78, 14, [(2, 78), (3, 1), (5, 78), (11, 1), (13, 1), (29, 1)]⟩,
  ⟨164151461, 79, 7, [(2, 79), (3, 1), (5, 79), (11, 1), (19, 1), (37, 1)]⟩,
  ⟨286282682, 80, 11, [(2, 81), (3, 2), (5, 80), (13, 3)]⟩,
  ⟨985666589, 81, 7, [(2, 81), (3, 2), (5, 81), (17, 1), (19, 1), (83, 1)]⟩,
  ⟨731515137, 82, 3, [(2, 82), (5, 82), (173, 1), (983, 1)]⟩,
  ⟨129444921, 83, 3, [(2, 83), (5, 83), (7, 1), (11, 2), (269, 1)]⟩,
  ⟨485727584, 84, 19, [(2, 89), (3, 1), (5, 84), (13, 1), (59, 1)]⟩,
  ⟨714707417, 85, 7, [(2, 85), (3, 1), (5, 85), (47, 1), (179, 1)]⟩,
  ⟨160282061, 86, 7, [(2, 86), (3, 3), (5, 86), (17, 1), (113, 1)]⟩,
  ⟨784222487, 87, 41, [(2, 87), (3, 3), (5, 87), (13, 1), (61, 1)]⟩,
  ⟨132080231, 88, 19, [(2, 88), (3, 1), (5, 88), (37, 1), (617, 1)]⟩,
  ⟨6014106, 90, 3, [(2, 91), (5, 90), (11, 1), (17, 1), (263, 1)]⟩,
  ⟨506868605, 90, 26, [(2, 90), (3, 5), (5, 91), (7, 1), (47, 1)]⟩,
  ⟨718777817, 91, 13, [(2, 91), (3, 2), (5, 91), (47, 1), (191, 1)]⟩,
  ⟨1565651, 93, 7, [(2, 93), (3, 1), (5, 93), (83, 1), (193, 1)]⟩,
  ⟨349555943, 93, 11, [(2, 93), (3, 1), (5, 93), (7, 2), (13, 1), (61, 1)]⟩,
  ⟨717101717, 94, 7, [(2, 94), (3, 1), (5, 94), (19, 1), (197, 1)]⟩,
  ⟨446656644, 95, 6, [(2, 97), (5, 95), (199, 1), (227, 1)]⟩,
  ⟨493474394, 96, 19, [(2, 97), (3, 1), (5, 96), (43, 1), (67, 1)]⟩,
  ⟨251787152, 97, 47, [(2, 101), (3, 1), (5, 97), (7, 1), (11, 1), (29, 1)]⟩,
  ⟨725505527, 98, 17, [(2, 98), (3, 1), (5, 98), (11, 1), (41, 1), (1663, 1)]⟩,
  ⟨21212, 101, 7, [(2, 103), (3, 2), (5, 101), (23, 1)]⟩,
  ⟨870575078, 100, 13, [(2, 101), (3, 1), (5, 100), (11, 1), (19, 1), (127, 1)]⟩,
  ⟨683212386, 101, 3, [(2, 102), (5, 101), (211, 1), (479, 1)]⟩,
  ⟨7146122216417, 100, 11, [(2, 100), (3, 3), (5, 100), (71, 1), (197, 1), (1987, 1)]⟩,
  ⟨946919649, 103, 3, [(2, 103), (5, 103), (43, 1), (239, 1)]⟩,
  ⟨4052504, 105, 22, [(2, 108), (3, 1), (5, 105), (7, 2)]⟩,
  ⟨2780438340872, 103, 13, [(2, 106), (3, 1), (5, 103), (23, 1), (37, 1), (43, 1), (53, 1)]⟩,
  ⟨924353429, 106, 31, [(2, 106), (3, 1), (5, 106), (7, 1), (11, 1), (13, 1), (17, 1)]⟩,
  ⟨945878549, 107, 19, [(2, 107), (3, 1), (5, 107), (79, 1), (223, 1)]⟩,
  ⟨851565158, 108, 17, [(2, 109), (3, 5), (5, 108), (97, 1)]⟩,
  ⟨1012101, 110, 3, [(2, 110), (5, 110), (197, 1), (227, 1)]⟩,
  ⟨472919274, 110, 3, [(2, 111), (5, 110), (131, 1), (229, 1)]⟩,
  ⟨532282235, 111, 23, [(2, 111), (3, 1), (5, 112), (7, 1), (11, 1), (17, 1)]⟩,
  ⟨864858468, 112, 3, [(2, 114), (5, 112), (41, 1), (43, 1), (233, 1)]⟩,
  ⟨56765, 115, 13, [(2, 115), (3, 1), (5, 116), (7, 1)]⟩,
  ⟨848, 117, 13, [(2, 121), (3, 1), (5, 117)]⟩,
  ⟨113383311, 115, 3, [(2, 115), (5, 115), (41, 1), (83, 1), (239, 1)]⟩,
  ⟨417101714, 116, 41, [(2, 117), (3, 3), (5, 116), (19, 1), (241, 1)]⟩,
  ⟨628525826, 117, 7, [(2, 118), (3, 7), (5, 117), (107, 1)]⟩,
  ⟨66566, 120, 22, [(2, 121), (3, 1), (5, 120), (7, 2)]⟩,
  ⟨4797974, 120, 11, [(2, 121), (3, 1), (5, 120), (7, 1), (13, 1), (19, 1)]⟩,
  ⟨601333106, 120, 7, [(2, 121), (3, 1), (5, 120), (83, 1), (97, 1)]⟩]

private def entry (i : Fin 124) : Certificate := certificates[i.val]'(i.isLt)

private def valid (i : Fin 124) : Bool := checks (i.val + 2) (entry i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem checked (i : Fin 124) : valid i = true := by
  fin_cases i <;> decide +kernel

/-- Every odd digit length through 249 has a palindromic prime congruent to one modulo its length. -/
theorem exists_prime_through_125 (n : ℕ) (hn : 1 ≤ n) (hl : n ≤ 125) :
    ∃ p, OMA.S_oeis_a113576.IsOddPalindromicPrime n p := by
  by_cases one : n = 1
  · subst n
    refine ⟨2, ?_⟩
    unfold OMA.S_oeis_a113576.IsOddPalindromicPrime
    decide
  · let i : Fin 124 := ⟨n - 2, by omega⟩
    have hi : i.val + 2 = n := by dsimp [i]; omega
    exact hi ▸ witness (checked i)

end OMA.PalindromicPrimes

theorem OMA.solution : OMA.R_oeis_a113576_R1.H1 := by
  intro n hn hl
  exact OMA.PalindromicPrimes.exists_prime_through_125 n hn (by omega)
