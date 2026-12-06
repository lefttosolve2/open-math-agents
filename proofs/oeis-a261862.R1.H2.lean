import OMAReductions.R_oeis_a261862_R1

open Polynomial OMA.S_oeis_a261862

private abbrev P := Polynomial (ZMod 2)

-- For q a power of two, a root x of X^(q+1) + X + 1 satisfies
-- x^((q+1)*q+1) = (1+x)^q * x = x + x^(q+1) = 1.
private theorem trinomial_hit (k : ℕ) (n : ℕ)
    (hn : n = (2 ^ k + 1) * 2 ^ k + 1) (hodd : Odd n) : HasCommonFactor n := by
  let q : ℕ := 2 ^ k
  let f : P := X ^ (q + 1) + (X + 1)
  have hq : 0 < q := pow_pos (by decide) _
  have hlin : (X + 1 : P).natDegree = 1 := by
    simpa using (natDegree_X_pow_add_C (R := ZMod 2) (n := 1) (r := 1))
  have hf : 0 < f.natDegree := by
    dsimp [f]
    rw [natDegree_add_eq_left_of_natDegree_lt (by rw [hlin, natDegree_X_pow]; omega),
      natDegree_X_pow]
    omega
  let x := AdjoinRoot.root f
  have htwo : (1 : AdjoinRoot f) + 1 = 0 := by
    have h : (1 : P) + 1 = 0 := by
      simpa only [one_add_one_eq_two, Nat.cast_ofNat] using (CharP.cast_eq_zero P 2)
    simpa using congrArg (AdjoinRoot.mk f) h
  have hsum (a : AdjoinRoot f) : a + a = 0 := by
    linear_combination a * htwo
  have hx : x ^ (q + 1) + (x + 1) = 0 := by
    simpa only [f, x, map_pow, map_add, map_one, AdjoinRoot.mk_X] using
      (AdjoinRoot.mk_self (f := f))
  have hxq : x ^ (q + 1) = 1 + x := by
    linear_combination hx - hsum x - htwo
  have hF : (1 + x) ^ q = 1 + x ^ q := by
    have h : (1 + X : P) ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
      rw [add_pow_char_pow, one_pow]
    simpa only [map_add, map_one, map_pow, AdjoinRoot.mk_X, q, x] using
      congrArg (AdjoinRoot.mk f) h
  have hxn : x ^ n = 1 := by
    change n = (q + 1) * q + 1 at hn
    rw [hn, pow_succ, pow_mul, hxq, hF, add_mul, one_mul, ← pow_succ, hxq]
    linear_combination hsum x
  have hyn : (1 + x) ^ n = 1 := by
    rw [← hxq, ← pow_mul, Nat.mul_comm, pow_mul, hxn, one_pow]
  refine ⟨hodd, f, hf, AdjoinRoot.mk_eq_zero.mp ?_, AdjoinRoot.mk_eq_zero.mp ?_⟩
  · simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X]
    change 1 + x ^ n = 0
    rwa [hxn]
  · simp only [map_add, map_one, map_pow, AdjoinRoot.mk_X]
    change 1 + (1 + x) ^ n = 0
    rwa [hyn]

-- An explicit Bezout identity for the two polynomials at index 19.
private theorem no_hit_nineteen : ¬ HasCommonFactor 19 := by
  rintro ⟨_, f, hf, ha, hb⟩
  let s : P := 1 + X + X^2 + X^7 + X^9 + X^14 + X^17
  let t : P := 1 + X^2 + X^3 + X^5 + X^7 + X^9 + X^10 + X^12 + X^14 + X^16 + X^17
  have h16 : (1 + X : P)^16 = 1 + X^16 := by
    simpa using (add_pow_char_pow (1 : P) X 2 4)
  have hbz : (1 + X^19) * s + (1 + (1 + X)^19) * t = 1 := by
    rw [show (19 : ℕ) = 16 + 3 by decide, pow_add (1 + X : P), h16]
    dsimp [s, t]
    ring_nf
    reduce_mod_char
  have hd : f ∣ 1 := hbz ▸ dvd_add (dvd_mul_of_dvd_left ha s) (dvd_mul_of_dvd_left hb t)
  have := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one hd)
  omega

private theorem exclude_divisor {n m e : ℕ} (ht : IsTerm n) (ho : HasOrder n 18)
    (hm : HasCommonFactor m) (he : 0 < e) (hlt : e < 18)
    (hmod : Nat.ModEq m (2 ^ e) 1) : ¬ m ∣ n := by
  intro hdiv
  rcases (Nat.le_of_dvd ht.1.1.pos hdiv).lt_or_eq with h | rfl
  · exact ht.2 m h hdiv hm
  · exact (not_le_of_gt hlt) (ho.2 ⟨he, hmod⟩)

theorem OMA.disproof : ¬ (OMA.R_oeis_a261862_R1.H2) := by
  intro hall
  have hM (p : ℕ) (hp : Nat.Prime (2 ^ p - 1)) : 18 ≠ 2 * p := by
    intro h
    obtain rfl : p = 9 := by omega
    rcases (Nat.dvd_prime hp).mp (by decide : 7 ∣ 2 ^ 9 - 1) with h | h <;> norm_num at h
  obtain ⟨n, ht, ho⟩ := hall 18 (by decide) (by decide) hM
  have h3 := exclude_divisor ht ho (trinomial_hit 0 3 (by decide) (by decide))
    (e := 2) (by decide) (by decide) (by decide)
  have h7 := exclude_divisor ht ho (trinomial_hit 1 7 (by decide) (by decide))
    (e := 3) (by decide) (by decide) (by decide)
  have h73 := exclude_divisor ht ho (trinomial_hit 3 73 (by decide) (by decide))
    (e := 9) (by decide) (by decide) (by decide)
  have hd : n ∣ 2 ^ 18 - 1 := (Nat.modEq_iff_dvd' (by decide : 1 ≤ 2 ^ 18)).mp ho.1.2.symm
  have hc (p : ℕ) (hp : Nat.Prime p) (h : ¬ p ∣ n) : Nat.Coprime n p :=
    ((Nat.coprime_or_dvd_of_prime hp n).resolve_right h).symm
  have hc' : Nat.Coprime n (3 ^ 3 * 7 * 73) := by
    rw [Nat.coprime_mul_iff_right, Nat.coprime_mul_iff_right,
      Nat.coprime_pow_right_iff (by decide : 0 < 3)]
    exact ⟨⟨hc 3 (by decide) h3, hc 7 (by decide) h7⟩, hc 73 (by decide) h73⟩
  have h19 : n ∣ 19 := hc'.dvd_of_dvd_mul_left
    (show n ∣ (3 ^ 3 * 7 * 73) * 19 from hd)
  rcases (Nat.dvd_prime (by decide : Nat.Prime 19)).mp h19 with rfl | rfl
  · exact (by decide : ¬ 18 ≤ 1) (ho.2 ⟨by decide, by decide⟩)
  · exact no_hit_nineteen ht.1
