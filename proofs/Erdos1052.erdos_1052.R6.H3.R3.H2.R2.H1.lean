import OMAReductions.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R2

/-!
# Proof of `Erdos1052.erdos_1052.R6.H3.R3.H2.R2.H1` (Lucas's 1878 Fermat-Divisor Theorem)

We prove that for every `k ≥ 2`, the Fermat number `F_k = 2 ^ (2 ^ k) + 1` has a prime divisor `q`
satisfying `2 ^ (k + 2) ∣ q - 1` and `q % 48 = 17`:
1. Since `2 ^ k` is even, `F_k % 3 = 2`, so some prime factor `q ∣ F_k` satisfies `q % 3 = 2`
   (and `q` is odd since `F_k` is odd).
2. In `(ZMod q)ˣ`, the unit `2` satisfies `2 ^ (2 ^ k) = -1 ≠ 1` and `2 ^ (2 ^ (k + 1)) = 1`,
   so `orderOf (2 : (ZMod q)ˣ) = 2 ^ (k + 1)` and Lagrange's theorem gives `2 ^ (k + 1) ∣ q - 1`.
3. Since `k ≥ 2`, `8 ∣ q - 1`, so `q % 8 = 1`. By quadratic reciprocity for `2`
   (`ZMod.exists_sq_eq_two_iff`), `2 = r ^ 2` for a unit `v : (ZMod q)ˣ`, which satisfies
   `v ^ (2 ^ (k + 1)) = -1 ≠ 1` and `v ^ (2 ^ (k + 2)) = 1`. Hence `orderOf v = 2 ^ (k + 2)`
   and `2 ^ (k + 2) ∣ q - 1`, which together with `q % 3 = 2` yields `q % 48 = 17`.
-/

section LucasFermat

private lemma exists_prime_dvd_mod3_eq_two {m : ℕ} (hm : m % 3 = 2) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q % 3 = 2 := by
  induction m using Nat.strongRecOn with
  | ind n ih =>
    have hn1 : n ≠ 1 := by omega
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    have hp3 : p ≠ 3 := by
      rintro rfl
      omega
    rcases Nat.mod_lt p (by decide : 0 < 3) with hlt
    have hp_cases : p % 3 = 1 ∨ p % 3 = 2 := by
      have : p % 3 ≠ 0 := by
        intro h0
        have h3p : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
        exact hp3 ((Nat.prime_dvd_prime_iff_eq (by norm_num) hp).mp h3p).symm
      omega
    rcases hp_cases with hp1 | hp2
    · rcases hpn with ⟨d, rfl⟩
      have hd_lt : d < p * d := by
        have hd_pos : 0 < d := by
          rcases Nat.eq_zero_or_pos d with rfl | hd
          · simp at hm
          · exact hd
        have hp_gt1 : 1 < p := hp.one_lt
        nlinarith
      have hd_mod : d % 3 = 2 := by
        have hmul := Nat.mul_mod p d 3
        rw [hp1, one_mul, Nat.mod_mod] at hmul
        omega
      obtain ⟨q, hq, hqd, hq2⟩ := ih d hd_lt hd_mod
      exact ⟨q, hq, dvd_mul_of_dvd_right hqd p, hq2⟩
    · exact ⟨p, hp, hpn, hp2⟩

private lemma fermat_mod_three {k : ℕ} (hk : 1 ≤ k) : (2 ^ (2 ^ k) + 1) % 3 = 2 := by
  have heven : 2 ∣ 2 ^ k := dvd_pow_self 2 (by omega)
  rcases heven with ⟨t, ht⟩
  have h4 : ∀ n : ℕ, 4 ^ n % 3 = 1 := by
    intro n
    induction n with
    | zero => decide
    | succ n ihn =>
      rw [pow_succ, Nat.mul_mod, ihn]
  have hpow : 2 ^ (2 ^ k) % 3 = 1 := by
    rw [ht, pow_mul]
    simpa using h4 t
  omega

private lemma lucas_order_dvd {k q : ℕ} (hk : 2 ≤ k) (hq : q.Prime)
    (hdvd : q ∣ 2 ^ (2 ^ k) + 1) : 2 ^ (k + 2) ∣ q - 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hq_ne2 : q ≠ 2 := by
    rintro rfl
    have h2 : 2 ∣ 2 ^ (2 ^ k) := dvd_pow_self 2 (by positivity)
    have : 2 ∣ 1 := (Nat.dvd_add_right h2).mp hdvd
    omega
  have h2_ne0 : (2 : ZMod q) ≠ 0 := by
    intro h0
    have hq2 : q ∣ 2 := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using h0)
    exact hq_ne2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq2)
  have hneg1_ne1 : (-1 : ZMod q) ≠ (1 : ZMod q) := by
    intro heq
    have hsum : (2 : ZMod q) = 0 := by
      calc
        (2 : ZMod q) = (1 : ZMod q) + 1 := by ring
        _ = (-1 : ZMod q) + 1 := congrArg (· + (1 : ZMod q)) heq.symm
        _ = 0 := by ring
    exact h2_ne0 hsum
  have hpow_neg1 : (2 : ZMod q) ^ (2 ^ k) = -1 := by
    have hz : ((2 ^ (2 ^ k) + 1 : ℕ) : ZMod q) = 0 :=
      (ZMod.natCast_eq_zero_iff _ q).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  let u : (ZMod q)ˣ := Units.mk0 (2 : ZMod q) h2_ne0
  have hu_pow : u ^ (2 ^ k) = (-1 : (ZMod q)ˣ) := by
    ext
    simpa [u] using hpow_neg1
  have hu_ne1 : u ^ (2 ^ k) ≠ 1 := by
    intro heq
    have hval : ((u ^ (2 ^ k) : (ZMod q)ˣ) : ZMod q) = 1 := by rw [heq]; rfl
    rw [hu_pow] at hval
    exact hneg1_ne1 hval
  have hu_one : u ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hu_pow]
    ext
    simp
  have hord_u : orderOf u = 2 ^ (k + 1) :=
    orderOf_eq_prime_pow (p := 2) hu_ne1 hu_one
  have hcard : Fintype.card (ZMod q)ˣ = q - 1 := by
    rw [Fintype.card_units, ZMod.card]
  have hdvd_k1 : 2 ^ (k + 1) ∣ q - 1 := by
    rw [← hord_u, ← hcard]
    exact orderOf_dvd_card
  have h8 : 8 ∣ q - 1 :=
    dvd_trans (dvd_trans (by decide : 8 ∣ 2 ^ 3) (pow_dvd_pow 2 (by omega : 3 ≤ k + 1))) hdvd_k1
  have hq_mod8 : q % 8 = 1 := by
    have hq_ge : 1 ≤ q := hq.pos
    omega
  have hsq2 : ∃ r : ZMod q, r ^ 2 = (2 : ZMod q) := by
    have hiff := (ZMod.exists_sq_eq_two_iff hq_ne2).mpr (Or.inl hq_mod8)
    rcases hiff with ⟨r, hr⟩
    exact ⟨r, by simpa [sq] using hr.symm⟩
  rcases hsq2 with ⟨r, hr⟩
  have hr_ne0 : r ≠ 0 := by
    rintro rfl
    simp at hr
    exact h2_ne0 hr.symm
  let v : (ZMod q)ˣ := Units.mk0 r hr_ne0
  have hv_sq : v ^ 2 = u := by
    ext
    simpa [v, u] using hr
  have hv_pow : v ^ (2 ^ (k + 1)) = (-1 : (ZMod q)ˣ) := by
    rw [pow_succ', pow_mul, hv_sq, hu_pow]
  have hv_ne1 : v ^ (2 ^ (k + 1)) ≠ 1 := by
    intro heq
    have hval : ((v ^ (2 ^ (k + 1)) : (ZMod q)ˣ) : ZMod q) = 1 := by rw [heq]; rfl
    rw [hv_pow] at hval
    exact hneg1_ne1 hval
  have hv_one : v ^ (2 ^ (k + 2)) = 1 := by
    rw [pow_succ, pow_mul, hv_pow]
    ext
    simp
  have hord_v : orderOf v = 2 ^ (k + 2) :=
    orderOf_eq_prime_pow (p := 2) hv_ne1 hv_one
  rw [← hord_v, ← hcard]
  exact orderOf_dvd_card

end LucasFermat

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R6_H3_R3_H2_R2.H1 := by
  intro k hk
  obtain ⟨q, hq_pr, hq_dvd, hq_mod3⟩ :=
    exists_prime_dvd_mod3_eq_two (fermat_mod_three (k := k) (by omega))
  have hord : 2 ^ (k + 2) ∣ q - 1 := lucas_order_dvd hk hq_pr hq_dvd
  have h16 : 16 ∣ q - 1 :=
    dvd_trans (dvd_trans (by decide : 16 ∣ 2 ^ 4) (pow_dvd_pow 2 (by omega : 4 ≤ k + 2))) hord
  have hq_ge : 1 ≤ q := hq_pr.pos
  have hq_mod48 : q % 48 = 17 := by omega
  exact ⟨q, hq_pr, hq_dvd, hord, hq_mod48⟩
