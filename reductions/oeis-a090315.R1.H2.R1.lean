import OMAReductions.R_oeis_a090315_R1

-- Reduction oeis-a090315.R1.H2.R1 of step oeis-a090315.R1.H2
-- Credit: @para1lel

/-!
A090315: reversal of prime powers with a common exponent.

A prime divisor count forces a prime power, as observed for count 7 in the
OEIS entry. Consider counts e+1 prime with e divisible by φ(10^(s+1)). Two
distinct prime bases p < q giving mutually reversed powers have p > e/9 by
length alone. For e ≥ 100 both bases are therefore units modulo ten. The
common suffix 00…01 forces the two powers into the same leading interval of
relative width 10^(-s). Consequently p > 10^s e (q-p).

The two open conditions below concern individual prime powers and separation
of distinct bases, respectively. Their progressions can be chosen independently.
For H1 compare the stronger conjecture on palindromic powers in OEIS A083753.
-/

namespace OMA.R_oeis_a090315_R1_H2_R1
open OMA.S_oeis_a090315

/-- Exclude palindromic prime powers on multiples of some fixed exponent. -/
def H1 : Prop :=
  ∃ D : ℕ, 0 < D ∧ ∀ e p : ℕ, 100 ≤ e → D ∣ e → (e+1).Prime → p.Prime →
    revNum (p^e) ≠ p^e

/-- A uniform lower bound on the relative separation of distinct roots, scaled by
    the exponent, on multiples of a possibly different fixed exponent. -/
def H2 : Prop :=
  ∃ F C : ℕ, 0 < F ∧ ∀ e p q : ℕ, 100 ≤ e → F ∣ e → (e+1).Prime →
    p.Prime → q.Prime → p < q → revNum (p^e) = q^e → p ≤ C * e * (q-p)

lemma prime_count_form (x n : ℕ) (hn : n.Prime) (hx : x.divisors.card = n) :
    ∃ p : ℕ, p.Prime ∧ x = p ^ (n - 1) := by
  induction x using Nat.recOnPrimeCoprime with
  | zero =>
    rw [Nat.divisors_zero, Finset.card_empty] at hx
    exact (hn.ne_zero hx.symm).elim
  | prime_pow p k hp =>
    rw [Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range] at hx
    exact ⟨p, hp, by rw [← hx, Nat.add_sub_cancel]⟩
  | coprime a b ha hb hab _ _ =>
    rw [hab.card_divisors_mul] at hx
    exact (Nat.not_prime_of_mul_eq hx (mt (Nat.divisors_card_eq_one_iff a).mp ha.ne')
      (mt (Nat.divisors_card_eq_one_iff b).mp hb.ne') hn).elim


lemma rev_window (x s : ℕ) (hx : 1 < x) (hm : x % (10^(s+1)) = 1) :
    let y := Nat.ofDigits 10 (Nat.digits 10 x).reverse
    let L := (Nat.digits 10 x).length - 1
    10^L ≤ y ∧ y * 10^s < 10^L * (10^s + 1) := by
  let q := x / 10^(s+1)
  have hq : 1 + 10^(s+1) * q = x := by
    simpa only [hm] using Nat.mod_add_div x (10^(s+1))
  have hpos : 0 < q := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, mul_zero, add_zero] at hq
    exact hx.ne hq
  have hd : Nat.digits 10 x = 1 :: (List.replicate s 0 ++ Nat.digits 10 q) := by
    rw [← hq, pow_succ', mul_assoc, Nat.digits_add 10 (by decide) 1 _ (by decide)
      (.inl one_ne_zero), Nat.digits_base_pow_mul (by decide) hpos]
  have hb : Nat.ofDigits 10 (Nat.digits 10 q).reverse < 10 ^ (Nat.digits 10 q).length := by
    simpa only [List.length_reverse] using
      Nat.ofDigits_lt_base_pow_length (b := 10) (l := (Nat.digits 10 q).reverse)
        (by decide) (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h))
  simp only [hd, List.length_cons, Nat.add_sub_cancel, Nat.ofDigits_reverse_cons, mul_one,
    List.reverse_append, List.reverse_replicate, Nat.ofDigits_append_replicate_zero,
    List.length_append, List.length_replicate]
  refine ⟨Nat.le_add_left _ _, ?_⟩
  have hsmall := Nat.mul_lt_mul_of_pos_right hb (show 0 < 10^s by positivity)
  rw [add_mul, mul_add, mul_one, add_comm s, pow_add]
  omega


lemma reverse_back {p e : ℕ} (hp : p.Prime) : revNum (revNum (p^e)) = p^e := by
  have hn : p^e % 10 ≠ 0 := by
    intro h
    have h10 := Nat.dvd_of_mod_eq_zero h
    have h2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) h10)
    have h5 := (show Nat.Prime 5 by decide).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) h10)
    rcases (Nat.dvd_prime hp).mp h2 with h|h <;> rcases (Nat.dvd_prime hp).mp h5 with h'|h' <;> omega
  have hd : Nat.digits 10 (revNum (p^e)) = (Nat.digits 10 (p^e)).reverse := by
    apply Nat.digits_ofDigits _ (by decide)
    · exact fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h)
    · intro h
      rw [List.getLast_reverse]
      simp only [Nat.digits_def' (by decide : 1 < 10) (pow_pos hp.pos e), List.head_cons]
      exact hn
  exact (show Nat.ofDigits 10 (Nat.digits 10 (revNum (p^e))).reverse = p^e by
    rw [hd, List.reverse_reverse, Nat.ofDigits_digits])

lemma root_growth (p q e : ℕ) (h : p ≤ q) :
    (p + e*(q-p)) * p^e ≤ p * q^e := by
  induction e with
  | zero => simp
  | succ e ih =>
    have he : p + (q-p) = q := by omega
    have hstep : (p + (e+1)*(q-p)) * p ≤ (p + e*(q-p)) * q := by
      calc
        _ = p*q + e*(q-p)*p := by nlinarith only [congrArg (p * ·) he]
        _ ≤ p*q + e*(q-p)*q := Nat.add_le_add_left (Nat.mul_le_mul_left _ h) _
        _ = _ := by ring
    rw [pow_succ, pow_succ, ← mul_assoc, mul_right_comm, ← mul_assoc]
    exact (Nat.mul_le_mul_right _ hstep).trans (by rw [mul_right_comm]; exact Nat.mul_le_mul_right q ih)

lemma suffix_one (s p e : ℕ) (hp : p.Prime) (h : 10 < p)
    (hd : (10^(s+1) : ℕ).totient ∣ e) : p^e % (10^(s+1)) = 1 := by
  have hc : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by decide) h)
  obtain ⟨k,rfl⟩ := hd
  rw [pow_mul]
  apply Nat.mod_eq_of_modEq _ (Nat.one_lt_pow (by omega) (by decide))
  simpa using (Nat.ModEq.pow_totient (hc.pow_right (s+1))).pow k

/-- Reversal forces arbitrarily close relative root spacing on the indicated
    progressions, even without assuming e+1 prime. -/
lemma amplification (s p q e : ℕ) (hp : p.Prime) (hpq : p < q)
    (he : 100 ≤ e) (hd : (10^(s+1) : ℕ).totient ∣ e)
    (hr : revNum (p^e) = q^e) : 10^s * e * (q-p) < p := by
  have hpos : 0 < p^e := pow_pos hp.pos _
  have hg := root_growth p q e hpq.le
  have h10 : 10 < p := by
    have hlength : q^e < 10 * p^e := by
      have hlt := Nat.ofDigits_lt_base_pow_length (b := 10)
        (l := (Nat.digits 10 (p^e)).reverse) (by decide)
        (fun _ h => Nat.digits_lt_base (by decide) (List.mem_reverse.mp h))
      rw [List.length_reverse] at hlt
      rw [← hr]
      exact hlt.trans_le (Nat.base_pow_length_digits_le 10 _ (by decide) hpos.ne')
    have hcomp := hg.trans_lt (Nat.mul_lt_mul_of_pos_left hlength hp.pos)
    rw [← mul_assoc] at hcomp
    have hsmall := Nat.lt_of_mul_lt_mul_right hcomp
    have := Nat.mul_le_mul_left e (show 1 ≤ q-p by omega)
    omega
  have hqclose := rev_window (p^e) s (Nat.one_lt_pow (by omega) hp.one_lt) (suffix_one s p e hp h10 hd)
  have hbound : q^e * 10^s < p^e * (10^s + 1) := by
    have hl : 10 ^ ((Nat.digits 10 (p^e)).length - 1) ≤ p^e := by
      rw [Nat.length_digits _ _ (by decide) hpos.ne', Nat.add_sub_cancel]
      exact Nat.pow_log_le_self _ hpos.ne'
    rw [← hr]
    exact hqclose.2.trans_le (Nat.mul_le_mul_right _ hl)
  have ht := Nat.mul_lt_mul_of_pos_left hbound hp.pos
  rw [← mul_assoc] at ht
  have ht' := (Nat.mul_le_mul_right (10^s) hg).trans_lt ht
  have hs : (p + e*(q-p))*10^s < p*(10^s+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a := p^e)
    nlinarith only [ht']
  nlinarith only [hs]


/-- For every prescribed progression in e one can impose any fixed amount of
    amplification simultaneously, at arbitrarily large prime divisor counts. -/
lemma exclusion (h1 : H1) (h2 : H2) (R N : ℕ) (hR : 0 < R) :
    ∃ n > N, n.Prime ∧ R ∣ n-1 ∧ ¬ hasReversibleDivisorCount n := by
  obtain ⟨D,hD,hpal⟩ := h1
  obtain ⟨F,C,hF,hsep⟩ := h2
  let T := (10^(C+1) : ℕ).totient
  have hT : 0 < T := Nat.totient_pos.mpr (by positivity)
  obtain ⟨n,hn,hpr,he⟩ := Nat.forall_exists_prime_gt_and_modEq (N+100)
    (show R * D * F * T ≠ 0 by positivity) (Nat.coprime_one_left _)
  let e := n-1
  have hmul : R * D * F * T ∣ e := (Nat.modEq_iff_dvd' (by omega)).mp he.symm
  have h1' := dvd_trans (dvd_mul_right (R*D*F) T) hmul
  have h2' := dvd_trans (dvd_mul_right (R*D) F) h1'
  have hdivD := dvd_trans (dvd_mul_left D R) h2'
  have hdivF := dvd_trans (dvd_mul_left F (R*D)) h1'
  have hdivT := dvd_trans (dvd_mul_left T (R*D*F)) hmul
  have he100 : 100 ≤ e := by omega
  have hpe : (e+1).Prime := by rwa [show e+1 = n by omega]
  refine ⟨n, by omega, hpr, dvd_trans (dvd_mul_right R D) h2', ?_⟩
  rintro ⟨x,_,hx,hy⟩
  obtain ⟨p,hp,rfl⟩ := prime_count_form x n hpr hx
  obtain ⟨q,hq,hrev⟩ := prime_count_form _ n hpr hy
  have hdiff : ∀ a b : ℕ, a.Prime → b.Prime → a < b → revNum (a^e) ≠ b^e := by
    intro a b ha hb hab hr
    have hupper := hsep e a b he100 hdivF hpe ha hb hab hr
    have hlower := amplification C a b e ha hab he100 hdivT hr
    have hc : C ≤ 10^C := (Nat.lt_pow_self (by decide : 1 < 10)).le
    exact hlower.not_ge (hupper.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)))
  rcases lt_trichotomy p q with h|rfl|h
  · exact hdiff p q hp hq h hrev
  · exact hpal e p he100 hdivD hpe hp hrev
  · apply hdiff q p hq hp h
    change revNum (q^(n-1)) = p^(n-1)
    rw [← hrev, reverse_back hp]

theorem main : H1 → H2 → OMA.R_oeis_a090315_R1.H2 := by
  intro h1 h2 hfin
  obtain ⟨N,hN⟩ := Set.Finite.bddAbove hfin
  obtain ⟨n,hn,hpr,_,hno⟩ := exclusion h1 h2 1 N (by decide)
  exact hn.not_ge (hN (show n ∈ {n : ℕ | 0 < n ∧ ¬ hasReversibleDivisorCount n} from ⟨hpr.pos,hno⟩))

end OMA.R_oeis_a090315_R1_H2_R1

