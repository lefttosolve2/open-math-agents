import OMAReductions.R_oeis_a350072_R2

/-!
# Proof of step `oeis-a350072.R2.H1`

Claim: for a prime `p` and an odd `r > 1` some prime `q` divides `∑ j < r, p ^ j` with
`orderOf (p : ZMod q) = r` and `r ∣ q - 1` (the odd-length case of Bang–Zsigmondy).

Write `F` for the absolute value of `Φ_r(p)`, the `r`-th cyclotomic polynomial over `ℤ` at `p`.
* `cyc_dvd_geom`: for a proper divisor `d` of `r = d * e`, `Φ_r(p) ∣ ∑ j < e, (p ^ d) ^ j`
  (from `(X ^ d - 1) * Φ_r ∣ X ^ r - 1`); with `d = 1` this gives `F ∣ ∑ j < r, p ^ j`.
* `order_eq`: a prime `q ∣ F` with `q ∤ r` makes `p` a primitive `r`-th root of unity mod `q`
  (`isRoot_cyclotomic_iff`), so `orderOf (p : ZMod q) = r`, and `r ∣ q - 1` by Fermat.
* `not_sq_dvd_geom`: if an odd prime `q` divides `∑ j < q, y ^ j`, then `y ≡ 1 mod q` and
  `q ^ 2` does not divide the sum (`odd_sq_dvd_geom_sum₂_sub`).
* `prime_lt`: a prime `P` dividing both `F` and `r` is larger than every other prime factor `l`
  of `r` (otherwise the order of `p` mod `P` divides `r / l`, while
  `Φ_r(p) ∣ ∑ j < l, (p ^ (r / l)) ^ j ≡ l mod P`). So if every prime factor of `F` divided `r`,
  `F` would be a power of one prime `P ∣ r`, and `not_sq_dvd_geom` (with `y = p ^ (r / P)`)
  gives `F ≤ P` (`natAbs_le`).
* `lower_bound`: `P < F` for every prime `P ∣ r`: for `p ≥ 3` from `(p - 1) ^ φ(r) < F` and
  `φ(r) ≥ P - 1`; for `p = 2` by writing `r = s * P`, expanding with
  `cyclotomic_expand_eq_cyclotomic(_mul)`, and bounding `Φ_s(2) ≤ 3 ^ φ(s)`.
Hence some prime factor `q` of `F` does not divide `r`, and it has the required properties.
-/

open Polynomial Finset

namespace OMA.Q13Zsig

theorem cyc_dvd_geom (p r d e : ℕ) (hp : 2 ≤ p) (hr : r = d * e) (hd : d ∈ r.properDivisors) :
    (cyclotomic r ℤ).eval (p : ℤ) ∣ ∑ j ∈ range e, ((p : ℤ) ^ d) ^ j := by
  have h1 := Polynomial.eval_dvd (x := (p : ℤ))
    (X_pow_sub_one_mul_cyclotomic_dvd_X_pow_sub_one_of_dvd ℤ hd)
  simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one] at h1
  have hd0 : 0 < d := Nat.pos_of_mem_properDivisors hd
  have hp1 : (1 : ℤ) < (p : ℤ) := by
    have h2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    linarith
  have hne : (p : ℤ) ^ d - 1 ≠ 0 := by
    have h2 : (1 : ℤ) < (p : ℤ) ^ d := one_lt_pow₀ hp1 hd0.ne'
    exact sub_ne_zero.mpr (ne_of_gt h2)
  have h3 : (p : ℤ) ^ r - 1 = ((p : ℤ) ^ d - 1) * ∑ j ∈ range e, ((p : ℤ) ^ d) ^ j := by
    rw [mul_geom_sum, ← pow_mul, hr]
  rw [h3] at h1
  exact (mul_dvd_mul_iff_left hne).mp h1

theorem cyc_dvd_sum (p r : ℕ) (hp : 2 ≤ p) (hr : 1 < r) :
    (cyclotomic r ℤ).eval (p : ℤ) ∣ ((∑ j ∈ range r, p ^ j : ℕ) : ℤ) := by
  have h := cyc_dvd_geom p r 1 r hp (by rw [one_mul])
    (Nat.mem_properDivisors.mpr ⟨one_dvd r, hr⟩)
  simpa using h

theorem order_eq (p r q : ℕ) (hq : q.Prime) (hdvd : (q : ℤ) ∣ (cyclotomic r ℤ).eval (p : ℤ))
    (hqr : ¬ q ∣ r) : orderOf (p : ZMod q) = r := by
  have : Fact q.Prime := ⟨hq⟩
  have hroot : IsRoot (cyclotomic r (ZMod q)) (p : ZMod q) := by
    have h1 := cyclotomic.eval_apply (p : ℤ) r (Int.castRingHom (ZMod q))
    simp only [eq_intCast, Int.cast_natCast] at h1
    rw [IsRoot.def, h1]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
  have : NeZero (r : ZMod q) := ⟨fun h => hqr ((ZMod.natCast_eq_zero_iff r q).mp h)⟩
  exact ((isRoot_cyclotomic_iff.mp hroot).eq_orderOf).symm

theorem not_sq_dvd_geom (q y : ℕ) (hq : q.Prime) (hodd : Odd q)
    (h : q ∣ ∑ j ∈ range q, y ^ j) : ¬ q ^ 2 ∣ ∑ j ∈ range q, y ^ j := by
  have : Fact q.Prime := ⟨hq⟩
  have hq1 : 1 < q := hq.one_lt
  have hy : (y : ZMod q) = 1 := by
    have h1 : ((∑ j ∈ range q, y ^ j : ℕ) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr h
    push_cast at h1
    have h2 := mul_geom_sum (y : ZMod q) q
    rw [h1, mul_zero, ZMod.pow_card] at h2
    exact (sub_eq_zero.mp h2.symm)
  have hmod : y % q = 1 := by
    have h3 := (ZMod.natCast_eq_natCast_iff' y 1 q).mp (by rw [hy, Nat.cast_one])
    rw [h3, Nat.one_mod_eq_one.mpr hq.ne_one]
  obtain ⟨t, rfl⟩ : ∃ t, y = 1 + q * t :=
    ⟨y / q, (Nat.mod_add_div y q).symm.trans (by rw [hmod])⟩
  have key := odd_sq_dvd_geom_sum₂_sub (R := ℤ) (1 : ℤ) (t : ℤ) hodd
  simp only [one_pow, mul_one] at key
  intro hsq
  have h3 : ((q : ℤ)) ^ 2 ∣ ∑ i ∈ range q, ((1 : ℤ) + q * t) ^ i := by
    have h4 : ((q ^ 2 : ℕ) : ℤ) ∣ ((∑ j ∈ range q, (1 + q * t) ^ j : ℕ) : ℤ) :=
      Int.natCast_dvd_natCast.mpr hsq
    push_cast at h4
    exact h4
  have h5 : (q : ℤ) ^ 2 ∣ (q : ℤ) := by
    have h6 := dvd_sub h3 key
    rwa [sub_sub_cancel] at h6
  have h7 : q ^ 2 ∣ q := by exact_mod_cast h5
  have h8 := Nat.le_of_dvd hq.pos h7
  nlinarith

theorem prime_lt (p r P l : ℕ) (hp : p.Prime) (hr : 1 < r) (hP : P.Prime)
    (hPdvd : (P : ℤ) ∣ (cyclotomic r ℤ).eval (p : ℤ)) (hl : l.Prime) (hlr : l ∣ r)
    (hne : l ≠ P) : l < P := by
  have : Fact P.Prime := ⟨hP⟩
  have hPsum : (P : ℤ) ∣ ((∑ j ∈ range r, p ^ j : ℕ) : ℤ) :=
    hPdvd.trans (cyc_dvd_sum p r hp.two_le hr)
  have hpow : (p : ZMod P) ^ r = 1 := by
    have h1 : ((((∑ j ∈ range r, p ^ j : ℕ) : ℤ)) : ZMod P) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hPsum
    push_cast at h1
    have h2 := mul_geom_sum (p : ZMod P) r
    rw [h1, mul_zero] at h2
    exact (sub_eq_zero.mp h2.symm)
  have hp0 : (p : ZMod P) ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega)] at hpow
    exact zero_ne_one hpow
  have hdr : orderOf (p : ZMod P) ∣ r := orderOf_dvd_of_pow_eq_one hpow
  have hdP : orderOf (p : ZMod P) ∣ P - 1 := ZMod.orderOf_dvd_card_sub_one hp0
  have hdpos : 0 < orderOf (p : ZMod P) := Nat.pos_of_dvd_of_pos hdr (by omega)
  have hP2 := hP.two_le
  have hdle : orderOf (p : ZMod P) ≤ P - 1 := Nat.le_of_dvd (by omega) hdP
  by_contra hlt
  have hlP : P < l := lt_of_le_of_ne (Nat.not_lt.mp hlt) (Ne.symm hne)
  have hld : ¬ l ∣ orderOf (p : ZMod P) := fun h => by
    have := Nat.le_of_dvd hdpos h
    omega
  obtain ⟨e, he⟩ := hlr
  have hde : orderOf (p : ZMod P) ∣ e := by
    have h3 : orderOf (p : ZMod P) ∣ l * e := by rw [← he]; exact hdr
    exact (Nat.Coprime.symm ((Nat.Prime.coprime_iff_not_dvd hl).mpr hld)).dvd_of_dvd_mul_left h3
  have hpe : (p : ZMod P) ^ e = 1 := orderOf_dvd_iff_pow_eq_one.mp hde
  have hepos : 0 < e := by
    rcases Nat.eq_zero_or_pos e with h | h
    · rw [h, mul_zero] at he
      omega
    · exact h
  have he_mem : e ∈ r.properDivisors := by
    rw [Nat.mem_properDivisors]
    refine ⟨⟨l, by rw [he, mul_comm]⟩, ?_⟩
    have := hl.two_le
    rw [he]
    nlinarith
  have hgeom := cyc_dvd_geom p r e l hp.two_le (by rw [he, mul_comm]) he_mem
  have h4 : ((∑ j ∈ range l, ((p : ℤ) ^ e) ^ j : ℤ) : ZMod P) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hPdvd.trans hgeom)
  push_cast at h4
  rw [hpe] at h4
  simp only [one_pow, sum_const, card_range, nsmul_eq_mul, mul_one] at h4
  have h5 : P ∣ l := (ZMod.natCast_eq_zero_iff _ _).mp h4
  exact hne ((Nat.prime_dvd_prime_iff_eq hP hl).mp h5).symm

theorem natAbs_le (p r : ℕ) (hp : p.Prime) (hr : 1 < r) (hodd : Odd r)
    (hF1 : 1 < ((cyclotomic r ℤ).eval (p : ℤ)).natAbs)
    (hall : ∀ q, q.Prime → q ∣ ((cyclotomic r ℤ).eval (p : ℤ)).natAbs → q ∣ r) :
    ∃ P, P.Prime ∧ P ∣ r ∧ ((cyclotomic r ℤ).eval (p : ℤ)).natAbs ≤ P := by
  obtain ⟨P, hP, hPF⟩ := Nat.exists_prime_and_dvd (ne_of_gt hF1)
  have hPr := hall P hP hPF
  have hPZ : (P : ℤ) ∣ (cyclotomic r ℤ).eval (p : ℤ) := Int.natCast_dvd.mpr hPF
  refine ⟨P, hP, hPr, ?_⟩
  have huniq : ∀ {Q : ℕ}, Q.Prime → Q ∣ ((cyclotomic r ℤ).eval (p : ℤ)).natAbs → Q = P := by
    intro Q hQ hQF
    by_contra hQP
    have hQr := hall Q hQ hQF
    have hQZ : (Q : ℤ) ∣ (cyclotomic r ℤ).eval (p : ℤ) := Int.natCast_dvd.mpr hQF
    have h1 := prime_lt p r P Q hp hr hP hPZ hQ hQr hQP
    have h2 := prime_lt p r Q P hp hr hQ hQZ hP hPr (Ne.symm hQP)
    omega
  have hF0 : ((cyclotomic r ℤ).eval (p : ℤ)).natAbs ≠ 0 := by omega
  have hFpow := Nat.eq_prime_pow_of_unique_prime_dvd hF0 huniq
  have hsq : ¬ P ^ 2 ∣ ((cyclotomic r ℤ).eval (p : ℤ)).natAbs := by
    obtain ⟨s, hs⟩ := hPr
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs
        omega
      · exact h
    have hs_mem : s ∈ r.properDivisors := by
      rw [Nat.mem_properDivisors]
      refine ⟨⟨P, by rw [hs, mul_comm]⟩, ?_⟩
      have := hP.two_le
      rw [hs]
      nlinarith
    have hgeom := cyc_dvd_geom p r s P hp.two_le (by rw [hs, mul_comm]) hs_mem
    have hFM : ((cyclotomic r ℤ).eval (p : ℤ)).natAbs ∣ ∑ j ∈ range P, (p ^ s) ^ j := by
      have h5 : (∑ j ∈ range P, ((p : ℤ) ^ s) ^ j) = ((∑ j ∈ range P, (p ^ s) ^ j : ℕ) : ℤ) := by
        norm_cast
      rw [h5] at hgeom
      exact Int.natCast_dvd_natCast.mp (Int.natAbs_dvd.mpr hgeom)
    have hPM : P ∣ ∑ j ∈ range P, (p ^ s) ^ j := hPF.trans hFM
    have hPodd : Odd P := hodd.of_dvd_nat ⟨s, hs⟩
    have h6 := not_sq_dvd_geom P (p ^ s) hP hPodd hPM
    exact fun h => h6 (h.trans hFM)
  obtain ⟨k, hk⟩ : ∃ k, ((cyclotomic r ℤ).eval (p : ℤ)).natAbs = P ^ k := ⟨_, hFpow⟩
  have hk1 : k ≤ 1 := by
    by_contra hk1
    apply hsq
    rw [hk]
    exact pow_dvd_pow P (by omega)
  rw [hk]
  calc P ^ k ≤ P ^ 1 := Nat.pow_le_pow_right hP.pos hk1
    _ = P := pow_one P

theorem lower_bound_ge3 (p r P : ℕ) (hp : p.Prime) (hp3 : 3 ≤ p) (hr : 1 < r) (hP : P.Prime)
    (hPr : P ∣ r) : P < ((cyclotomic r ℤ).eval (p : ℤ)).natAbs := by
  have h1 := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hr hp.ne_one
  have h2 : Nat.totient P ≤ Nat.totient r :=
    Nat.le_of_dvd (Nat.totient_pos.mpr (by omega)) (Nat.totient_dvd_of_dvd hPr)
  rw [Nat.totient_prime hP] at h2
  have h3 : 2 ^ (P - 1) ≤ (p - 1) ^ Nat.totient r :=
    calc 2 ^ (P - 1) ≤ 2 ^ Nat.totient r := Nat.pow_le_pow_right (by norm_num) h2
      _ ≤ (p - 1) ^ Nat.totient r := Nat.pow_le_pow_left (by omega) _
  have h4 : P - 1 < 2 ^ (P - 1) := Nat.lt_two_pow_self
  have h5 := hP.two_le
  omega

theorem two_mul_le_two_pow (P : ℕ) (hP : 1 ≤ P) : 2 * P ≤ 2 ^ P := by
  have h2 : P - 1 < 2 ^ (P - 1) := Nat.lt_two_pow_self
  have h3 : 2 ^ P = 2 * 2 ^ (P - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  omega

theorem ineq_aux (P k : ℕ) (hP : 3 ≤ P) (hk : 2 ≤ k) : P * 3 ^ k ≤ (2 ^ P - 1) ^ k := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  have h1 : 8 ≤ 2 ^ P :=
    calc (8 : ℕ) = 2 ^ 3 := by norm_num
      _ ≤ 2 ^ P := Nat.pow_le_pow_right (by norm_num) hP
  have h2 := two_mul_le_two_pow P (by omega)
  have h4 : 9 * P ≤ (2 ^ P - 1) ^ 2 := by
    have h5 : 7 ≤ 2 ^ P - 1 := by omega
    have h6 : 2 * P - 1 ≤ 2 ^ P - 1 := by omega
    calc 9 * P ≤ 7 * (2 * P - 1) := by omega
      _ ≤ (2 ^ P - 1) * (2 ^ P - 1) := Nat.mul_le_mul h5 h6
      _ = (2 ^ P - 1) ^ 2 := (pow_two _).symm
  have h7 : 3 ^ j ≤ (2 ^ P - 1) ^ j := Nat.pow_le_pow_left (by omega) j
  calc P * 3 ^ (j + 2) = 3 ^ j * (9 * P) := by ring
    _ ≤ (2 ^ P - 1) ^ j * (2 ^ P - 1) ^ 2 := Nat.mul_le_mul h7 h4
    _ = (2 ^ P - 1) ^ (j + 2) := (pow_add _ _ _).symm

theorem cyc_two_le (s : ℕ) (hs3 : 2 < s) :
    ((cyclotomic s ℤ).eval (2 : ℤ)).natAbs ≤ 3 ^ Nat.totient s := by
  have h7 := cyclotomic_eval_le_add_one_pow_totient (q := (2 : ℝ)) (by norm_num) s
  have h8 := cyclotomic.eval_apply (2 : ℤ) s (Int.castRingHom ℝ)
  simp only [eq_intCast, Int.cast_ofNat] at h8
  have h23 : (2 : ℝ) + 1 = 3 := by norm_num
  rw [h8, h23] at h7
  have hpos : 0 < (cyclotomic s ℤ).eval (2 : ℤ) := cyclotomic_pos hs3 2
  have h9 : (cyclotomic s ℤ).eval (2 : ℤ) ≤ 3 ^ Nat.totient s := by exact_mod_cast h7
  have h10 : (((cyclotomic s ℤ).eval (2 : ℤ)).natAbs : ℤ) ≤ (3 : ℤ) ^ Nat.totient s := by
    rw [Int.natCast_natAbs, abs_of_pos hpos]
    exact h9
  exact_mod_cast h10

theorem lower_bound_two (P s : ℕ) (hP : P.Prime) (hP3 : 3 ≤ P) (hs : 0 < s) (hsodd : Odd s) :
    P < ((cyclotomic (s * P) ℤ).eval (2 : ℤ)).natAbs := by
  have hpow1 : 2 ^ P ≠ 1 := by
    have := two_mul_le_two_pow P (by omega)
    omega
  have hP1 : P < 2 ^ P - 1 := by
    have := two_mul_le_two_pow P (by omega)
    omega
  by_cases hPs : P ∣ s
  · have hexp := cyclotomic_expand_eq_cyclotomic hP hPs ℤ
    have h1 : (cyclotomic (s * P) ℤ).eval (2 : ℤ) =
        (cyclotomic s ℤ).eval ((2 ^ P : ℕ) : ℤ) := by
      rw [← hexp, expand_eval, Nat.cast_pow, Nat.cast_ofNat]
    have hs1 : 1 < s := by
      have := Nat.le_of_dvd hs hPs
      omega
    have h2 := sub_one_lt_natAbs_cyclotomic_eval hs1 hpow1
    rw [h1]
    omega
  · have hexp := cyclotomic_expand_eq_cyclotomic_mul hP hPs ℤ
    have h1 : (cyclotomic s ℤ).eval ((2 ^ P : ℕ) : ℤ) =
        (cyclotomic (s * P) ℤ).eval (2 : ℤ) * (cyclotomic s ℤ).eval (2 : ℤ) := by
      rw [← eval_mul, ← hexp, expand_eval, Nat.cast_pow, Nat.cast_ofNat]
    rcases Nat.lt_or_ge 1 s with hs1 | hs1
    · have hs3 : 2 < s := by
        obtain ⟨k, hk⟩ := hsodd
        omega
      have hk2 : 2 ≤ Nat.totient s := by
        have he := Nat.totient_even hs3
        have hpos : 0 < Nat.totient s := Nat.totient_pos.mpr (by omega)
        obtain ⟨m, hm⟩ := he
        omega
      have hA := sub_one_pow_totient_lt_natAbs_cyclotomic_eval hs1 hpow1
      have hB := cyc_two_le s hs3
      rw [h1, Int.natAbs_mul] at hA
      by_contra hcon
      rw [not_lt] at hcon
      have h5 := ineq_aux P (Nat.totient s) hP3 hk2
      have h6 := Nat.mul_le_mul hcon hB
      exact absurd (lt_of_lt_of_le hA (h6.trans h5)) (lt_irrefl _)
    · have hs' : s = 1 := by omega
      subst hs'
      rw [one_mul] at h1 ⊢
      simp only [cyclotomic_one, eval_sub, eval_X, eval_one] at h1
      have h2 : (cyclotomic P ℤ).eval (2 : ℤ) = ((2 ^ P - 1 : ℕ) : ℤ) := by
        have h3 : 1 ≤ 2 ^ P := Nat.one_le_two_pow
        rw [Nat.cast_sub h3]
        push_cast at h1 ⊢
        linarith
      rw [h2, Int.natAbs_natCast]
      exact hP1

theorem lower_bound (p r P : ℕ) (hp : p.Prime) (hr : 1 < r) (hodd : Odd r) (hP : P.Prime)
    (hPr : P ∣ r) : P < ((cyclotomic r ℤ).eval (p : ℤ)).natAbs := by
  rcases Nat.lt_or_ge p 3 with hp3 | hp3
  · have hp2 : p = 2 := by
      have := hp.two_le
      omega
    subst hp2
    obtain ⟨s, hs⟩ := hPr
    have hsr : r = s * P := by rw [hs, mul_comm]
    have hs0 : 0 < s := by
      rcases Nat.eq_zero_or_pos s with h | h
      · rw [h, mul_zero] at hs
        omega
      · exact h
    have hsodd : Odd s := hodd.of_dvd_nat ⟨P, hsr⟩
    have hPodd : Odd P := hodd.of_dvd_nat ⟨s, hs⟩
    have hP3 : 3 ≤ P := by
      have := hP.two_le
      obtain ⟨k, hk⟩ := hPodd
      omega
    rw [hsr]
    have h := lower_bound_two P s hP hP3 hs0 hsodd
    exact_mod_cast h
  · exact lower_bound_ge3 p r P hp hp3 hr hP hPr

end OMA.Q13Zsig

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a350072_R2.H1 := by
  intro p r hp hr hodd
  have hex : ∃ q, q.Prime ∧ q ∣ ((cyclotomic r ℤ).eval (p : ℤ)).natAbs ∧ ¬ q ∣ r := by
    by_contra hcon
    push Not at hcon
    have hF1 : 1 < ((cyclotomic r ℤ).eval (p : ℤ)).natAbs := by
      have h := sub_one_lt_natAbs_cyclotomic_eval hr hp.ne_one
      have := hp.two_le
      omega
    obtain ⟨P, hP, hPr, hle⟩ := OMA.Q13Zsig.natAbs_le p r hp hr hodd hF1 hcon
    have := OMA.Q13Zsig.lower_bound p r P hp hr hodd hP hPr
    omega
  obtain ⟨q, hq, hqF, hqr⟩ := hex
  have hqZ : (q : ℤ) ∣ (cyclotomic r ℤ).eval (p : ℤ) := Int.natCast_dvd.mpr hqF
  have hord := OMA.Q13Zsig.order_eq p r q hq hqZ hqr
  refine ⟨q, hq, ?_, hord, ?_⟩
  · have h1 := hqZ.trans (OMA.Q13Zsig.cyc_dvd_sum p r hp.two_le hr)
    exact Int.natCast_dvd_natCast.mp h1
  · have : Fact q.Prime := ⟨hq⟩
    rw [← hord]
    apply ZMod.orderOf_dvd_card_sub_one
    intro h0
    have h1 := pow_orderOf_eq_one (p : ZMod q)
    rw [hord, h0, zero_pow (by omega)] at h1
    exact zero_ne_one h1
