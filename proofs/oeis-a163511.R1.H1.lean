import OMAReductions.R_oeis_a163511_R1

-- Proof of oeis-a163511.R1.H1
-- Credit: @walterreade

namespace OMA.P_oeis_a163511_R1_H1

open OMA.S_oeis_a163511 Relation

private lemma nextP_spec {q : ℕ} (hq : q.Prime) : q < nextP q ∧ (nextP q).Prime := by
  have hq0 : q ≠ 0 := hq.ne_zero
  obtain ⟨r, hrp, hqr, hr2q⟩ := Nat.exists_prime_lt_and_le_two_mul q hq0
  have hex : ∃ x ∈ List.range (2 * q + 2), decide (q < x ∧ Nat.Prime x) = true :=
    ⟨r, List.mem_range.mpr (by omega), decide_eq_true ⟨hqr, hrp⟩⟩
  have hsome : ((List.range (2 * q + 2)).find? (fun x => decide (q < x ∧ Nat.Prime x))).isSome :=
    List.find?_isSome.mpr hex
  rcases Option.isSome_iff_exists.mp hsome with ⟨y, hy⟩
  have hpred := List.find?_some hy
  have hval : nextP q = y := by
    unfold nextP
    rw [hy]
    rfl
  rw [hval]
  exact of_decide_eq_true hpred

private lemma foldl_step_scale (l : List ℕ) (q c t : ℕ) :
    l.foldl step (q, c * t) =
      ((l.foldl step (q, t)).1, c * (l.foldl step (q, t)).2) := by
  induction l generalizing q t with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.foldl_cons, step]
    split_ifs
    · rw [mul_assoc]
      exact ih q (t * q)
    · exact ih (nextP q) t

private def aFrom (q m : ℕ) : ℕ :=
  let s := ((Nat.digits 2 m).dropLast).foldl step (q, 1)
  s.2 * s.1

private lemma a_eq_aFrom {m : ℕ} (hm : 0 < m) : a m = aFrom 2 m := by
  unfold a aFrom
  rw [if_neg (by omega)]

private lemma foldl_val_ge (l : List ℕ) (q : ℕ) (hq : q.Prime) :
    0 < (l.foldl step (q, 1)).2 * (l.foldl step (q, 1)).1 ∧
    ∀ r : ℕ, r.Prime → r ∣ (l.foldl step (q, 1)).2 * (l.foldl step (q, 1)).1 → q ≤ r := by
  induction l generalizing q with
  | nil =>
    simp only [List.foldl_nil, one_mul]
    exact ⟨hq.pos, fun r hr hd => le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp hd).symm⟩
  | cons b bs ih =>
    simp only [List.foldl_cons, step]
    split_ifs
    · have hsc := foldl_step_scale bs q q 1
      simp only [mul_one] at hsc
      rw [one_mul, hsc]
      have hres := ih q hq
      refine ⟨by rw [mul_assoc]; exact Nat.mul_pos hq.pos hres.1, fun r hr hd => ?_⟩
      rw [mul_assoc] at hd
      rcases hr.dvd_mul.mp hd with h1 | h2
      · exact le_of_eq ((Nat.prime_dvd_prime_iff_eq hr hq).mp h1).symm
      · exact hres.2 r hr h2
    · have hnq := nextP_spec hq
      have hres := ih (nextP q) hnq.2
      exact ⟨hres.1, fun r hr hd => le_of_lt (lt_of_lt_of_le hnq.1 (hres.2 r hr hd))⟩

private lemma aFrom_pos_and_ge {q m : ℕ} (hq : q.Prime) :
    0 < aFrom q m ∧ ∀ r : ℕ, r.Prime → r ∣ aFrom q m → q ≤ r :=
  foldl_val_ge ((Nat.digits 2 m).dropLast) q hq

private lemma aFrom_one (q : ℕ) : aFrom q 1 = q := by
  unfold aFrom
  simp

private lemma dropLast_digits_two_mul_add {u b : ℕ} (hu : 0 < u) (hb : b < 2) :
    (Nat.digits 2 (2 * u + b)).dropLast = b :: (Nat.digits 2 u).dropLast := by
  have hd : Nat.digits 2 (2 * u + b) = b :: Nat.digits 2 u := by
    rw [Nat.digits_def' (by omega) (by omega)]
    congr 1
    · omega
    · congr 1; omega
  have hne : Nat.digits 2 u ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr (by omega)
  rw [hd, List.dropLast_cons_of_ne_nil hne]

private lemma aFrom_two_mul {q u : ℕ} (hu : 0 < u) :
    aFrom q (2 * u) = q * aFrom q u := by
  unfold aFrom
  have hdl := dropLast_digits_two_mul_add hu (b := 0) (by omega)
  rw [add_zero] at hdl
  rw [hdl, List.foldl_cons]
  simp only [step, ↓reduceIte, one_mul]
  have hsc := foldl_step_scale ((Nat.digits 2 u).dropLast) q q 1
  simp only [mul_one] at hsc
  rw [hsc]
  ring

private lemma aFrom_two_mul_add_one {q u : ℕ} (hu : 0 < u) :
    aFrom q (2 * u + 1) = aFrom (nextP q) u := by
  unfold aFrom
  rw [dropLast_digits_two_mul_add hu (b := 1) (by omega), List.foldl_cons]
  simp [step]

private lemma aFrom_pow_two_mul {q u z : ℕ} (hu : 0 < u) :
    aFrom q (2 ^ z * u) = q ^ z * aFrom q u := by
  induction z with
  | zero => simp
  | succ z ih =>
    rw [pow_succ', mul_assoc, aFrom_two_mul (Nat.mul_pos (by positivity) hu), ih, pow_succ', mul_assoc]

private lemma rt_mul_two_pow_p {p : ℕ} (u c : ℕ) :
    ReflTransGen (fun a b : ℕ => b = 2 * a + 1 ∨ b = 2 ^ p * a) u ((2 ^ p) ^ c * u) := by
  induction c with
  | zero => simpa using ReflTransGen.refl
  | succ c ih =>
    rw [pow_succ', mul_assoc]
    exact ih.tail (Or.inr rfl)

private lemma main_gen {p : ℕ} (hp : p.Prime) :
    ∀ m : ℕ, 0 < m → ∀ q x : ℕ, q.Prime → 0 < x → aFrom q m = x ^ p →
      ReflTransGen (fun u v : ℕ => v = 2 * u + 1 ∨ v = 2 ^ p * u) (2 ^ (p - 1)) m := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm q x hq hx hpow
    have hp2 : 2 ≤ p := hp.two_le
    by_cases hm1 : m = 1
    · subst hm1
      rw [aFrom_one] at hpow
      have hxp : x ^ p ≠ q := by
        intro heq
        have hxd : x ∣ q := heq ▸ dvd_pow_self x hp.ne_zero
        rcases hq.eq_one_or_self_of_dvd x hxd with rfl | hxq
        · simp at heq; exact hq.ne_one heq.symm
        · rw [hxq] at heq
          have hlt : q < q ^ p := lt_self_pow₀ hq.one_lt (by omega)
          omega
      exact absurd hpow.symm hxp
    · by_cases hodd : m % 2 = 1
      · let u := m / 2
        have hu : 0 < u := by omega
        have hm_eq : m = 2 * u + 1 := by omega
        rw [hm_eq, aFrom_two_mul_add_one hu] at hpow
        have hnq := nextP_spec hq
        have hrec := ih u (by omega) hu (nextP q) x hnq.2 hx hpow
        rw [hm_eq]
        exact hrec.tail (Or.inl rfl)
      · obtain ⟨z, k, hk_odd, hmk⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m ≠ 0)
        have hz_pos : 0 < z := by
          by_contra hz0
          have hz' : z = 0 := by omega
          subst hz'
          rcases hk_odd with ⟨t, ht⟩
          omega
        have hk_pos : 0 < k := by
          rcases hk_odd with ⟨t, ht⟩; omega
        rw [hmk, aFrom_pow_two_mul hk_pos] at hpow
        by_cases hk1 : k = 1
        · subst hk1
          rw [aFrom_one, ← pow_succ] at hpow
          have hfac := congrArg (fun n => n.factorization q) hpow
          rw [Nat.Prime.factorization_pow hq, Finsupp.single_eq_same, Nat.factorization_pow,
            Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
          have hpdvd : p ∣ z + 1 := ⟨x.factorization q, hfac⟩
          obtain ⟨c, hc⟩ := hpdvd
          have hc_pos : 1 ≤ c := by
            rcases Nat.eq_zero_or_pos c with rfl | hpos
            · omega
            · omega
          have hz_eq : z = p * (c - 1) + (p - 1) := by
            have h1 : p * c = p * (c - 1) + p := by
              conv_lhs => rw [show c = (c - 1) + 1 by omega, mul_add, mul_one]
            omega
          have hm_pow : m = (2 ^ p) ^ (c - 1) * 2 ^ (p - 1) := by
            rw [hmk, mul_one, hz_eq, pow_add, pow_mul]
          rw [hm_pow]
          exact rt_mul_two_pow_p (2 ^ (p - 1)) (c - 1)
        · let u' := k / 2
          have hu' : 0 < u' := by rcases hk_odd with ⟨t, ht⟩; omega
          have hk_eq : k = 2 * u' + 1 := by rcases hk_odd with ⟨t, ht⟩; omega
          have hnq := nextP_spec hq
          have hndvd : ¬ q ∣ aFrom q k := by
            rw [hk_eq, aFrom_two_mul_add_one hu']
            intro hd
            have hge := (aFrom_pos_and_ge (m := u') hnq.2).2 q hq hd
            omega
          have hfac := congrArg (fun n => n.factorization q) hpow
          have hne_a : aFrom q k ≠ 0 := (aFrom_pos_and_ge hq).1.ne'
          rw [Nat.factorization_mul (pow_ne_zero z hq.ne_zero) hne_a, Finsupp.coe_add, Pi.add_apply,
            Nat.Prime.factorization_pow hq, Finsupp.single_eq_same,
            Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero,
            Nat.factorization_pow, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul] at hfac
          have hpdvd : p ∣ z := ⟨x.factorization q, hfac⟩
          have hp_le_z : p ≤ z := Nat.le_of_dvd hz_pos hpdvd
          let m' := 2 ^ (z - p) * k
          have hm'_pos : 0 < m' := Nat.mul_pos (by positivity) hk_pos
          have hm_eq : m = 2 ^ p * m' := by
            dsimp [m']
            rw [hmk, ← mul_assoc, ← pow_add, Nat.add_sub_of_le hp_le_z]
          have hm'_lt : m' < m := by
            rw [hm_eq]
            have h2p : 2 ≤ 2 ^ p := le_trans hp2 (Nat.lt_two_pow_self.le)
            nlinarith
          have hq_dvd_x : q ∣ x := by
            have h1 : q ∣ q ^ z := dvd_pow_self q hz_pos.ne'
            have h2 : q ∣ x ^ p := hpow ▸ dvd_mul_of_dvd_left h1 _
            exact hq.dvd_of_dvd_pow h2
          obtain ⟨y, hy⟩ := hq_dvd_x
          have hy_pos : 0 < y := by
            rcases Nat.eq_zero_or_pos y with rfl | hpos
            · simp at hy; omega
            · exact hpos
          have ha_m' : aFrom q m' = y ^ p := by
            have h1 : q ^ p * aFrom q m' = q ^ p * y ^ p := by
              rw [← aFrom_pow_two_mul hm'_pos, ← hm_eq, hmk, aFrom_pow_two_mul hk_pos,
                hpow, hy, mul_pow]
            exact Nat.eq_of_mul_eq_mul_left (pow_pos hq.pos p) h1
          have hrec := ih m' hm'_lt hm'_pos q y hq hy_pos ha_m'
          rw [hm_eq]
          exact hrec.tail (Or.inr rfl)

end OMA.P_oeis_a163511_R1_H1

theorem OMA.solution : OMA.R_oeis_a163511_R1.H1 := by
  intro m p x hm hp hx ha
  rw [OMA.P_oeis_a163511_R1_H1.a_eq_aFrom hm] at ha
  exact OMA.P_oeis_a163511_R1_H1.main_gen hp m hm 2 x Nat.prime_two hx ha
