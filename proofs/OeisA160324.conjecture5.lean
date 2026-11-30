import FormalConjectures.OEIS.«160324»

/-!
Disproof of `OeisA160324.conjecture5` (Zhi-Wei Sun): for `m = 33`,
`w = (1019^(160k+2) - 392089) / 35904` cannot equal `p_34(x) + p_35(y) + p_36(z)`,
as clearing denominators yields `A * B = 17 * (v² + 2u²)` with `A + 2B = 1019^(80k+1)`
and `A ≡ 5 (mod 8)`, forcing a prime `q ≡ 5, 7 (mod 8)` to divide `v² + 2u²` to an odd power.
-/

section
open scoped BigOperators
open Filter OeisA160324

private lemma norm_even {q : ℕ} (hq : q.Prime) (hq8 : q % 8 = 5 ∨ q % 8 = 7)
    {u v : ℕ} (hn : 0 < v ^ 2 + 2 * u ^ 2) : Even ((v ^ 2 + 2 * u ^ 2).factorization q) := by
  generalize hN : v ^ 2 + 2 * u ^ 2 = N at hn ⊢
  induction N using Nat.strong_induction_on generalizing u v with | h N ih =>
    by_cases hd : q ∣ N
    · have : Fact q.Prime := ⟨hq⟩
      have hz := (ZMod.natCast_eq_zero_iff (v ^ 2 + 2 * u ^ 2) q).2 (hN.symm ▸ hd)
      push_cast at hz
      have hu : (u : ZMod q) = 0 := by_contra fun h =>
        (by rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]; omega : ¬ IsSquare (-2 : ZMod q))
          ⟨(v : ZMod q) / u, by rw [← pow_two, div_pow]; symm; rw [div_eq_iff (pow_ne_zero 2 h)]; linear_combination hz⟩
      obtain ⟨a, ha⟩ := (ZMod.natCast_eq_zero_iff u q).1 hu
      obtain ⟨b, hb⟩ := (ZMod.natCast_eq_zero_iff v q).1 (show (v : ZMod q) = 0 by grind)
      have hEq : N = q ^ 2 * (b ^ 2 + 2 * a ^ 2) := by grind
      have hpos : 0 < b ^ 2 + 2 * a ^ 2 := by aesop
      have hLt : b ^ 2 + 2 * a ^ 2 < N := by
        rw [hEq]; exact lt_mul_of_one_lt_left hpos (by have := hq.two_le; nlinarith)
      rw [hEq, Nat.factorization_mul (pow_ne_zero 2 hq.ne_zero) hpos.ne', Finsupp.add_apply,
        Nat.factorization_pow_self hq]
      exact (by decide : Even (2 : ℕ)).add (ih _ hLt rfl hpos)
    · rw [Nat.factorization_eq_zero_of_not_dvd hd]; decide

private def rv (k : ℕ) := 1019 ^ (80 * k + 1)

theorem OMA.disproof : ¬ (type_of% @OeisA160324.conjecture5) := by
  intro h
  obtain ⟨N, hN⟩ := eventually_atTop.1 (h 33 (by decide))
  let k := 392089 + 35904 * N + 1
  have hkN : 392089 + 35904 * N < k := by dsimp [k]; omega
  clear_value k
  let w := (rv k ^ 2 - 392089) / 35904
  have hcong : rv k ≡ 1019 [MOD 35904] := by
    rw [rv, pow_succ, pow_mul]
    simpa only [one_pow, one_mul] using ((by decide : 1019 ^ 80 ≡ 1 [MOD 35904]).pow k).mul (Nat.ModEq.refl 1019)
  have hge : 1019 ≤ rv k := by rw [rv, pow_succ]; exact Nat.le_mul_of_pos_left _ (Nat.pow_pos (by decide))
  have hweq : rv k ^ 2 = 392089 + 35904 * w := by
    have hb : 392089 ≤ rv k ^ 2 := by nlinarith
    have hd := (Nat.modEq_iff_dvd' hb).1 <| (by decide : 392089 ≡ 1019 ^ 2 [MOD 35904]).trans (hcong.pow 2).symm
    have := Nat.mul_div_cancel' hd; dsimp [w]; omega
  obtain ⟨x, y, z, hr⟩ := hN w (by
    have : 80 * k + 1 < rv k := Nat.lt_pow_self (by decide)
    have : rv k ≤ rv k ^ 2 := by nlinarith
    omega)
  have tp (m t : ℕ) (hm : 2 ≤ m) : 2 * (polygonalNumber m t : ℤ) = ((m : ℤ) - 2) * t * (t - 1) + 2 * t := by
    cases t with
    | zero => simp [polygonalNumber]
    | succ t =>
      have hf : (2 * ((t + 1) * t / 2) : ℤ) = (t + 1 : ℤ) * t := by
        exact_mod_cast Nat.mul_div_cancel' (t + 1).even_mul_pred_self.two_dvd
      unfold polygonalNumber; push_cast [Nat.cast_sub hm]; linear_combination ((m : ℤ) - 2) * hf
  let s : ℤ := rv k
  let t : ℤ := 544 * ((x : ℤ) + z) - 511
  let u : ℤ := 32 * (x : ℤ) - 34 * z + 1
  let v : ℤ := 66 * (y : ℤ) - 31
  have hsum : 2 * (w : ℤ) = 32 * x * (x - 1) + 2 * x + (33 * y * (y - 1) + 2 * y) + (34 * z * (z - 1) + 2 * z) := by
    have hn : (w : ℤ) = polygonalNumber 34 x + polygonalNumber 35 y + polygonalNumber 36 z := by exact_mod_cast hr
    have hx := tp 34 x (by decide); have hy := tp 35 y (by decide); have hz := tp 36 z (by decide)
    norm_num at hx hy hz; linear_combination 2 * hn + hx + hy + hz
  have hsq : s ^ 2 = 392089 + 35904 * (w : ℤ) := by dsimp [s]; exact_mod_cast hweq
  have hnorm : (s - t) * (s + t) = 136 * (v ^ 2 + 2 * u ^ 2) := by dsimp [t, u, v]; linear_combination hsq + 17952 * hsum
  have hNpos : 0 < v ^ 2 + 2 * u ^ 2 := by nlinarith [sq_pos_of_ne_zero (show v ≠ 0 by dsimp [v]; omega), sq_nonneg u]
  have hs0 : 0 < s := by dsimp [s]; exact_mod_cast lt_of_lt_of_le (by decide : 0 < 1019) hge
  have hpos : 0 < s - t ∧ 0 < s + t := (mul_pos_iff.1 (by rw [hnorm]; positivity)).resolve_right (by omega)
  have hsm : s % 16 = 11 := by dsimp [s]; exact_mod_cast (hcong.of_dvd (by decide : 16 ∣ 35904) : rv k % 16 = 11)
  have htm : t % 16 = 1 := by dsimp [t]; omega
  let A := ((s - t) / 2).toNat; let B := ((s + t) / 4).toNat
  have hA : 2 * (A : ℤ) = s - t := by dsimp [A]; rw [Int.toNat_of_nonneg (by omega)]; omega
  have hB : 4 * (B : ℤ) = s + t := by dsimp [B]; rw [Int.toNat_of_nonneg (by omega)]; omega
  have ha : A % 8 = 5 := by omega
  have hb : 0 < B := by omega
  have hn : 0 < v.natAbs ^ 2 + 2 * u.natAbs ^ 2 := by
    have : ((v.natAbs ^ 2 + 2 * u.natAbs ^ 2 : ℕ) : ℤ) = v ^ 2 + 2 * u ^ 2 := by push_cast; rw [sq_abs, sq_abs]
    omega
  have hsumAB : A + 2 * B = 1019 ^ (80 * k + 1) := by
    exact_mod_cast (show (A : ℤ) + 2 * B = (1019 ^ (80 * k + 1) : ℕ) by change (A : ℤ) + 2 * B = s; omega)
  have hprod : A * B = 17 * (v.natAbs ^ 2 + 2 * u.natAbs ^ 2) := by
    have h1 : ((v.natAbs ^ 2 + 2 * u.natAbs ^ 2 : ℕ) : ℤ) = v ^ 2 + 2 * u ^ 2 := by push_cast; rw [sq_abs, sq_abs]
    exact_mod_cast (show (A : ℤ) * B = 17 * ((v.natAbs ^ 2 + 2 * u.natAbs ^ 2 : ℕ) : ℤ) by rw [h1]; grind)
  have hex : ∃ q, q.Prime ∧ q ∣ A ∧ (q % 8 = 5 ∨ q % 8 = 7) ∧ ¬ Even (A.factorization q) := by
    by_contra! h
    have ha0 : A ≠ 0 := by omega
    have hc : ZMod.χ₈' A = (-1 : ℤ) := by rw [ZMod.χ₈'_nat_eq_if_mod_eight, ha, show A % 2 = 1 by omega]; decide
    have hprod' : ZMod.χ₈' A = ∏ q ∈ A.primeFactors, ZMod.χ₈' (q : ZMod 8) ^ A.factorization q := by
      nth_rw 1 [Nat.prod_primeFactors_pow_factorization ha0]
      simp only [Nat.cast_prod, Nat.cast_pow, map_prod, map_pow]
    have hOne : (∏ q ∈ A.primeFactors, ZMod.χ₈' (q : ZMod 8) ^ A.factorization q) = 1 :=
      Finset.prod_eq_one fun q hq => by
        obtain ⟨hqp, hd, _⟩ := Nat.mem_primeFactors.1 hq
        have hq₁ : q % 2 = 1 := by_contra fun he => by have := (show 2 ∣ q by omega).trans hd; omega
        rw [ZMod.χ₈'_nat_eq_if_mod_eight, hq₁, if_neg (by decide)]
        split_ifs with hg
        · simp
        · obtain ⟨r, hr⟩ := h q hqp hd (by omega)
          rw [hr, ← two_mul, pow_mul, neg_one_sq, one_pow]
    rw [hprod', hOne] at hc; omega
  obtain ⟨q, hq, hqa, hq8, ho⟩ := hex
  have h17 : ¬ q ∣ 17 := fun h => by have := ((by decide : Nat.Prime 17).dvd_iff_eq hq.ne_one).1 h; omega
  have hqb : ¬ q ∣ B := fun h => by
    have := ((by norm_num : Nat.Prime 1019).dvd_iff_eq hq.ne_one).1
      (hq.dvd_of_dvd_pow (hsumAB ▸ dvd_add hqa (h.trans (dvd_mul_left _ _))))
    omega
  have hfact := congrArg (fun x : ℕ => x.factorization q) hprod
  rw [Nat.factorization_mul (by omega) hb.ne', Nat.factorization_mul (by decide) hn.ne',
    Finsupp.add_apply, Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd hqb,
    Nat.factorization_eq_zero_of_not_dvd h17, add_zero, zero_add] at hfact
  exact ho (hfact.symm ▸ norm_even hq hq8 hn)

end
