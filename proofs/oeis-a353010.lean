import OMAStatements.S_oeis_a353010

open Finset Nat OMA.S_oeis_a353010

namespace A353010Proof

variable {p : ℕ}

private abbrev q2 (p n : ℕ) := padicValNat p n.factorial
private abbrev q1 (p n : ℕ) := padicValNat p (binomProd n)
private abbrev q0 (p n : ℕ) := (p.digits n).sum
private abbrev q6 (p n : ℕ) := ∑ k ∈ range n, q2 p k

private lemma qc (n : ℕ) : binomProd n ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun k hk => Nat.choose_ne_zero (by simpa using hk)

variable [hp : Fact p.Prime]

private lemma q5 (a b : ℕ) (hb : b < p) :
    q2 p (p * a + b) = q2 p a + a := by
  unfold q2
  rw [padicValNat_factorial_mul_add a hb, padicValNat_factorial_mul]

private lemma q8 (n : ℕ) :
    q1 p n + 2 * q6 p (n + 1) = (n + 1) * q2 p n := by
  have h (k : ℕ) (hk : k ∈ range (n + 1)) :
      padicValNat p (n.choose k) + (q2 p k + q2 p (n - k)) = q2 p n := by
    have hkn : k ≤ n := by simpa using hk
    have he := congrArg (padicValNat p) (Nat.choose_mul_factorial_mul_factorial hkn)
    rw [padicValNat.mul (mul_ne_zero (Nat.choose_ne_zero hkn) (Nat.factorial_ne_zero _))
      (Nat.factorial_ne_zero _), padicValNat.mul (Nat.choose_ne_zero hkn)
      (Nat.factorial_ne_zero _)] at he
    simpa only [add_assoc] using he
  have hs := Finset.sum_congr rfl h
  rw [sum_add_distrib, sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at hs
  have href : (∑ k ∈ range (n + 1), q2 p (n - k)) = q6 p (n + 1) := by
    simpa only [Nat.add_sub_cancel] using Finset.sum_range_reflect (q2 p : ℕ → ℕ) (n + 1)
  change (∑ k ∈ range (n + 1), padicValNat p (n.choose k)) +
    (q6 p (n + 1) + (∑ k ∈ range (n + 1), q2 p (n - k))) = (n + 1) * q2 p n at hs
  rw [href] at hs
  have hv : q1 p n = ∑ k ∈ range (n + 1), padicValNat p (n.choose k) := by
    change padicValNat p (∏ k ∈ range (n + 1), n.choose k) = _
    rw [← Nat.factorization_def _ hp.out, Nat.factorization_prod]
    · simp [Nat.factorization_def, hp.out, Finset.sum_apply']
    · exact fun k hk => Nat.choose_ne_zero (by simpa using hk)
  omega

omit hp in
private lemma q7 (a : ℕ) : q6 p (a + 1) = q6 p a + q2 p a :=
  Finset.sum_range_succ _ _

private lemma qj (a b : ℕ) (hb : b ≤ p) :
    q6 p (p * a + b) = q6 p (p * a) + b * (q2 p a + a) := by
  induction b with
  | zero => simp [q6]
  | succ b ih =>
    rw [show p * a + (b + 1) = (p * a + b) + 1 by omega,
      q7, ih (by omega), q5 a b (by omega)]
    ring

private lemma ql (a : ℕ) :
    q6 p (p * a) = p * (q6 p a + ∑ k ∈ range a, k) := by
  induction a with
  | zero => simp [q6]
  | succ a ih =>
    rw [Nat.mul_succ, qj a p le_rfl, ih, q7, sum_range_succ]
    ring

private lemma q4 (a b : ℕ) (hb : b < p) :
    q1 p (p * a + b) = p * q1 p a + (p - 1 - b) * (q2 p a + a) := by
  have h := q8 (p := p) (p * a + b)
  have ha := q8 (p := p) a
  rw [q5 a b hb, Nat.add_assoc, qj a (b + 1) (by omega),
    ql a] at h
  rw [q7] at ha
  have ht : (∑ k ∈ range a, k) * 2 + a = a * a := by
    rw [Finset.sum_range_id_mul_two]
    cases a <;> simp [Nat.mul_add]
  have hc : p - 1 - b + (b + 1) = p := by omega
  nlinarith [congrArg (p * ·) ha, congrArg (p * ·) ht,
    congrArg (· * (q2 p a + a)) hc]

private lemma q3 (n : ℕ) : (p - 1) * q2 p n + q0 p n = n := by
  have h := sub_one_mul_padicValNat_factorial (p := p) n
  have hd : q0 p n ≤ n := Nat.digit_sum_le p n
  change (p - 1) * q2 p n = n - q0 p n at h
  omega

private lemma qd {n : ℕ} (hn : n ≠ 0) : 0 < q0 p n := by
  have h := sub_one_mul_padicValNat_factorial_lt_of_ne_zero p hn
  change (p - 1) * q2 p n < n at h
  have := q3 (p := p) n
  omega

private lemma qa (a b : ℕ) (hb : b < p) :
    q0 p (p * a + b) = q0 p a + b := by
  have h := q3 (p := p) (p * a + b)
  rw [q5 a b hb] at h
  have ha := q3 (p := p) a
  have hp1 := hp.out.one_lt
  have hh : (p - 1) + 1 = p := by omega
  nlinarith [congrArg (· * a) hh]

private lemma qh (n : ℕ) : 0 < q1 p n → q0 p n ≤ (p - 1) * q1 p n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hv
    let a := n / p
    let b := n % p
    have hab : p * a + b = n := Nat.div_add_mod n p
    have hb : b < p := Nat.mod_lt _ hp.out.pos
    have hp1 := hp.out.one_lt
    have ha0 : a ≠ 0 := by
      intro ha
      rw [← hab, q4 a b hb, ha] at hv
      simp [q1, q2, binomProd] at hv
    have hn : n ≠ 0 := by
      intro hn
      simp [a, hn] at ha0
    have ha : a < n := Nat.div_lt_self (Nat.pos_of_ne_zero hn) hp1
    rw [← hab, qa a b hb, q4 a b hb]
    by_cases h : q1 p a = 0
    · have hc : 1 ≤ p - 1 - b := by
        rw [← hab, q4 a b hb, h, mul_zero, zero_add] at hv
        exact Nat.one_le_iff_ne_zero.mpr (left_ne_zero_of_mul (Nat.ne_of_gt hv))
      have hd : q0 p a ≤ a := Nat.digit_sum_le p a
      have hb' : b ≤ p - 2 := by omega
      have hx : a + b ≤ (p - 1) * a := by
        have hz : p - 2 + 1 = p - 1 := by omega
        nlinarith [congrArg (· * a) hz, Nat.le_mul_of_pos_right (p - 2) (Nat.pos_of_ne_zero ha0)]
      simp only [h, mul_zero, zero_add]
      exact (Nat.add_le_add_right hd b).trans (hx.trans
        (Nat.mul_le_mul_left _ (by simpa using Nat.mul_le_mul hc (Nat.le_add_left a (q2 p a)))))
    · have hi := ih a ha (Nat.pos_of_ne_zero h)
      have hd := qd (p := p) ha0
      have hx : q0 p a + b ≤ p * q0 p a := by
        have hz : p - 1 + 1 = p := by omega
        nlinarith [congrArg (· * q0 p a) hz,
          Nat.le_mul_of_pos_right (p - 1) hd]
      calc
        _ ≤ p * q0 p a := hx
        _ ≤ p * ((p - 1) * q1 p a) := Nat.mul_le_mul_left _ hi
        _ = (p - 1) * (p * q1 p a) := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ (Nat.le_add_right ..)

private lemma qg (a : ℕ) : q1 p (p * a) + q0 p a = p * (q1 p a + a) := by
  have h := q4 (p := p) a 0 hp.out.pos
  rw [add_zero, Nat.sub_zero] at h
  have hd := q3 (p := p) a
  have hc : p - 1 + 1 = p := by have := hp.out.one_lt; omega
  nlinarith [congrArg (· * a) hc]

private lemma qk (e t : ℕ) : q0 p (p ^ e * t) = q0 p t := by
  induction e with
  | zero => simp
  | succ i hi =>
    rw [_root_.pow_succ', mul_assoc, ← Nat.add_zero (p * (p ^ i * t)),
      qa _ 0 hp.out.pos, add_zero, hi]

private lemma qf (e t : ℕ) :
    (p - 1) * q1 p (p ^ e * t) + p ^ e * q0 p t =
      (p - 1) * (e * (p ^ e * t) + p ^ e * q1 p t) + q0 p t := by
  induction e with
  | zero => simp
  | succ e ih =>
    have hp1 := hp.out.one_lt
    have hc : p - 1 + 1 = p := by omega
    have hd := qk (p := p) e t
    have h := qg (p := p) (p ^ e * t)
    rw [hd] at h
    rw [_root_.pow_succ', mul_assoc]
    nlinarith [congrArg ((p - 1) * ·) h, congrArg (p * ·) ih,
      congrArg (· * q0 p t) hc]

private lemma qe (e : ℕ) : (p - 1) * e + 1 ≤ p ^ e := by
  have hp1 := hp.out.one_lt
  have hc : p - 1 + 1 = p := by omega
  induction e with
  | zero => simp
  | succ e ih =>
    rw [_root_.pow_succ']
    have h := Nat.mul_le_mul_left p ih
    have he := Nat.mul_le_mul_right ((p - 1) * e) (show 1 ≤ p by omega)
    nlinarith

private lemma q9 {e : ℕ} (he : 1 < e) : (p - 1) * e + 1 < p ^ e := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show e ≠ 0 by omega)
  have hp1 := hp.out.one_lt
  have hc : p - 1 + 1 = p := by omega
  have hb := Nat.mul_le_mul_left p (qe (p := p) i)
  have hi := Nat.mul_pos (show 0 < p - 1 by omega) (show 0 < i by omega)
  have hh := Nat.mul_lt_mul_of_pos_right hp1 hi
  rw [_root_.pow_succ']
  nlinarith

private lemma qi {t : ℕ} (ht : 1 < t) (hnd : ¬ p ∣ t) : 1 < q0 p t := by
  have hb0 : t % p ≠ 0 := fun h => hnd (Nat.dvd_of_mod_eq_zero h)
  have hb := Nat.mod_lt t hp.out.pos
  have h := qa (t / p) (t % p) hb
  rw [Nat.div_add_mod] at h
  by_cases ha : t / p = 0
  · have hh := Nat.div_add_mod t p
    rw [ha, mul_zero, zero_add] at hh
    rw [ha] at h
    simp [q0] at h
    change q0 p t = t % p at h
    omega
  · have hh := qd (p := p) ha
    omega

private lemma qb {n : ℕ} (hn : n ≠ 0) (hnp : ¬ n.Prime)
    (h : (n - 1) * padicValNat p n ≤ q1 p n) : n * padicValNat p n ≤ q1 p n := by
  let e := padicValNat p n
  change (n - 1) * e ≤ q1 p n at h
  change n * e ≤ q1 p n
  by_cases he : e = 0
  · simp [he]
  obtain ⟨t, ht⟩ : p ^ e ∣ n := pow_padicValNat_dvd
  have ht0 : t ≠ 0 := by
    intro ht0
    simp [ht0] at ht
    exact hn ht
  have hnd : ¬ p ∣ t := by
    have hv := congrArg (padicValNat p) ht
    rw [padicValNat.mul (pow_ne_zero _ hp.out.ne_zero) ht0, padicValNat.prime_pow] at hv
    change e = e + padicValNat p t at hv
    intro hd
    have := one_le_padicValNat_of_dvd ht0 hd
    omega
  have hb := qf (p := p) e t
  rw [← ht] at hb
  have hp0 : 0 < p - 1 := by have := hp.out.one_lt; omega
  by_cases hv : q1 p t = 0
  · rw [hv, mul_zero, add_zero] at hb
    have hd := qd (p := p) ht0
    have hgap : ((p - 1) * e + 1) * q0 p t ≤ p ^ e * q0 p t :=
      Nat.mul_le_mul_right _ (qe (p := p) e)
    have hgap' : (p - 1) * e + q0 p t < p ^ e * q0 p t := by
      by_cases he1 : e = 1
      · have ht1 : t ≠ 1 := by
          intro ht1
          apply hnp
          rw [ht, he1, ht1, pow_one, mul_one]
          exact hp.out
        have hd' := qi (p := p) (show 1 < t by omega) hnd
        have hh := Nat.mul_lt_mul_of_pos_left hd' (Nat.mul_pos hp0 (Nat.pos_of_ne_zero he))
        nlinarith
      · have hh := Nat.mul_lt_mul_of_pos_right
          (q9 (p := p) (show 1 < e by omega)) hd
        have hle := Nat.mul_le_mul_left ((p - 1) * e) (show 1 ≤ q0 p t by omega)
        nlinarith
    have hh := Nat.mul_le_mul_left (p - 1) h
    have hn' : n - 1 + 1 = n := by omega
    exfalso
    nlinarith [congrArg (fun x => (p - 1) * e * x) hn']
  · have hd := qh (p := p) t (Nat.pos_of_ne_zero hv)
    have hh := Nat.mul_le_mul_left (p ^ e) hd
    apply Nat.le_of_mul_le_mul_left (c := p - 1) ?_ hp0
    have hb' : (p - 1) * q1 p n + p ^ e * q0 p t =
        (p - 1) * (n * e) + p ^ e * ((p - 1) * q1 p t) + q0 p t := by
      rw [hb]
      ring
    omega

private lemma qm (n : ℕ) (h : InA276710 n) : n ^ n ∣ binomProd n := by
  obtain ⟨hn, hnp, hd⟩ := h
  have hn0 : n ≠ 0 := by omega
  have hlo := (Nat.factorization_le_iff_dvd (pow_ne_zero _ hn0) (qc n)).mpr hd
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hn0) (qc n)).mp
  intro p
  have hp' := hlo p
  rw [Nat.factorization_pow] at hp' ⊢
  change (n - 1) * n.factorization p ≤ (binomProd n).factorization p at hp'
  change n * n.factorization p ≤ (binomProd n).factorization p
  by_cases hp : p.Prime
  · let _ : Fact p.Prime := ⟨hp⟩
    rw [Nat.factorization_def _ hp, Nat.factorization_def _ hp] at hp' ⊢
    exact qb hn0 hnp hp'
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

end A353010Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a353010.main := A353010Proof.qm
