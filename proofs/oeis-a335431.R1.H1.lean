import OMAReductions.R_oeis_a335431_R1

/-!
The prime fixed points of A332214.  If a prime `p` is fixed, then the binary
encoding `A163511 p` must itself be prime: a composite encoding would factor
through the multiplicative prime relabelling into a composite image.  The
encoding of a prime is prime exactly when every binary digit is one, i.e. when
the input is `2 ^ e - 1`.
-/

namespace OMA.R_oeis_a335431_R1

open OMA.S_oeis_a335431

lemma a003961_pos {n : ℕ} (hn : 0 < n) : 0 < A003961 n := by
  rw [A003961, Finsupp.prod]
  exact Finset.prod_pos fun p _ => pow_pos (Nat.prime_nth_prime _).pos _

lemma a003961_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a * b) = A003961 a * A003961 b := by
  simp only [A003961, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

lemma one_lt_a003961 {n : ℕ} (hn : 1 < n) : 1 < A003961 n := by
  obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
  have hp0 : p ≠ 0 := hp.ne_zero
  let r := n / p
  have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
  have hr0 : r ≠ 0 := by omega
  have hn_eq : p * r = n := Nat.mul_div_cancel' hpn
  rw [← hn_eq, a003961_mul hp0 hr0]
  have hpgt : 1 < A003961 p := by
    rw [shift_prime hp]
    exact (Nat.prime_nth_prime _).one_lt
  have hrpos : 0 < A003961 r := a003961_pos (Nat.pos_of_ne_zero hr0)
  nlinarith

lemma a003961_prime_iff {n : ℕ} (hn : 0 < n) :
    (A003961 n).Prime ↔ n.Prime := by
  constructor
  · intro hprime
    by_contra hnprime
    have hn1 : n ≠ 1 := by
      rintro rfl
      norm_num [A003961] at hprime
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn1
    let r := n / p
    have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hpn) hp.pos
    have hr0 : r ≠ 0 := by omega
    have hr1 : 1 < r := by
      by_contra h
      have hrone : r = 1 := by omega
      have hmul : p * r = n := Nat.mul_div_cancel' hpn
      rw [hrone, mul_one] at hmul
      exact hnprime (hmul ▸ hp)
    have hn_eq : p * r = n := Nat.mul_div_cancel' hpn
    have hprod : A003961 n = A003961 p * A003961 r := by
      rw [← hn_eq, a003961_mul hp.ne_zero (by omega : r ≠ 0)]
    have hpg : 1 < A003961 p := by
      rw [shift_prime hp]
      exact (Nat.prime_nth_prime _).one_lt
    have hrg : 1 < A003961 r := one_lt_a003961 hr1
    rw [hprod] at hprime
    have hdvd : A003961 p ∣ A003961 p * A003961 r := dvd_mul_right _ _
    have hone_or := hprime.eq_one_or_self_of_dvd (A003961 p) hdvd
    rcases hone_or with h | h
    · omega
    · nlinarith [h, hpg, hrg]
  · intro hp
    rw [shift_prime hp]
    exact Nat.prime_nth_prime _

lemma a163511_pos (n : ℕ) : 0 < A163511 n :=
  Nat.pos_of_ne_zero (encode_ne_zero n)

lemma one_lt_a163511 {n : ℕ} (hn : 0 < n) : 1 < A163511 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · omega
    · norm_num [A163511]
    · rw [A163511]
      split_ifs with h
      · have hpos : 0 < (n + 2) / 2 := by omega
        have hgt := ih ((n + 2) / 2) (by omega) hpos
        omega
      · have hpos : 0 < (n + 2) / 2 := by omega
        have hgt := ih ((n + 2) / 2) (by omega) hpos
        exact one_lt_a003961 hgt

lemma a163511_prime_iff {n : ℕ} (hn : 0 < n) :
    (A163511 n).Prime ↔ ∃ e : ℕ, n = 2 ^ e - 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | n
    · omega
    · constructor
      · intro _
        exact ⟨1, by norm_num⟩
      · intro _
        norm_num [A163511]
    · have hnpos : 0 < n + 2 := by omega
      rcases Nat.even_or_odd (n + 2) with heven | hodd
      · obtain ⟨m, hm⟩ := heven
        have hmpos : 0 < m := by omega
        have hmne : m ≠ 0 := by omega
        have henc : A163511 (n + 2) = 2 * A163511 m := by
          rw [show n + 2 = 2 * m by omega, encode_double hmne]
        constructor
        · intro hprime
          have hgt := one_lt_a163511 hmpos
          have hdiv2 : 2 ∣ A163511 (n + 2) := by
            rw [henc]
            exact dvd_mul_right 2 _
          have hge : 2 < A163511 (n + 2) := by rw [henc]; nlinarith
          rcases hprime.eq_two_or_odd with h2eq | hmod1
          · rw [h2eq] at hge
            omega
          · have hmod0 : A163511 (n + 2) % 2 = 0 := Nat.dvd_iff_mod_eq_zero.mp hdiv2
            have hmod1' : A163511 (n + 2) % 2 = 1 := by simpa using hmod1
            omega
        · rintro ⟨e, he⟩
          have hodd_pow : Odd (2 ^ e - 1) := by
            cases e with
            | zero => norm_num at he
            | succ e =>
              have hsub : 2 ^ (e + 1) - 1 = 2 * (2 ^ e - 1) + 1 := by
                rw [pow_succ]
                have : 0 < 2 ^ e := by positivity
                omega
              rw [hsub]
              exact ⟨2 ^ e - 1, by ring⟩
          have heven_n : Even (n + 2) := ⟨m, hm⟩
          have hmod0 : (n + 2) % 2 = 0 := Nat.even_iff.mp heven_n
          have hmod1 : (2 ^ e - 1) % 2 = 1 := Nat.odd_iff.mp hodd_pow
          rw [he] at hmod0
          omega
      · obtain ⟨m, hm⟩ := hodd
        have hmpos : 0 < m := by omega
        have hmne : m ≠ 0 := by omega
        have henc : A163511 (n + 2) = A003961 (A163511 m) := by
          rw [show n + 2 = 2 * m + 1 by omega, encode_double_add_one hmne]
        have hrec : (A163511 (n + 2)).Prime ↔ (A163511 m).Prime := by
          rw [henc, a003961_prime_iff (a163511_pos m)]
        have hih := ih m (by omega) hmpos
        constructor
        · intro hp
          have hpm : (A163511 m).Prime := hrec.mp hp
          obtain ⟨e, he⟩ := hih.mp hpm
          refine ⟨e + 1, ?_⟩
          rw [hm, he, pow_succ]
          have : 0 < 2 ^ e := by positivity
          omega
        · rintro ⟨e, he⟩
          cases e with
          | zero => norm_num at he
          | succ e =>
            have hm_eq : m = 2 ^ e - 1 := by
              rw [hm] at he
              rw [pow_succ] at he
              have : 0 < 2 ^ e := by positivity
              omega
            exact hrec.mpr (hih.mpr ⟨e, hm_eq⟩)

lemma a332212_prime_or_zero {q : ℕ} (hq : q.Prime) :
    A332212 q = 0 ∨ (A332212 q).Prime := by
  rw [relabel_prime hq]
  exact (perm_prime_or_zero (Nat.primeCounting q)).symm

lemma a332212_zero_or_one_lt : ∀ n : ℕ, 1 < n →
    A332212 n = 0 ∨ 1 < A332212 n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hp : n.Prime
    · rcases a332212_prime_or_zero hp with hz | hprime
      · exact Or.inl hz
      · exact Or.inr hprime.one_lt
    · obtain ⟨q, hq, hqn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
      have hq2 : 2 ≤ q := hq.two_le
      let r := n / q
      have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hqn) hq.pos
      have hr0 : r ≠ 0 := by omega
      have hr1 : 1 < r := by
        by_contra h
        have hrone : r = 1 := by omega
        have hmul : q * r = n := Nat.mul_div_cancel' hqn
        rw [hrone, mul_one] at hmul
        exact hp (hmul ▸ hq)
      have hn_eq : q * r = n := Nat.mul_div_cancel' hqn
      have hrn : r < n := by
        have : 1 * r < q * r := Nat.mul_lt_mul_of_pos_right (by omega : 1 < q) hrpos
        rw [one_mul, hn_eq] at this
        exact this
      have hqcase := a332212_prime_or_zero hq
      have hrcase := ih r hrn hr1
      rw [← hn_eq, relabel_mul hq.ne_zero hr0]
      rcases hqcase with hqz | hqgt
      · exact Or.inl (by rw [hqz]; ring)
      · rcases hrcase with hrz | hrgt
        · exact Or.inl (by rw [hrz]; ring)
        · exact Or.inr (by
            have hqpos : 0 < A332212 q := hqgt.pos
            have hrpos' : 0 < A332212 r := by omega
            nlinarith [mul_pos hqpos hrpos'])

end OMA.R_oeis_a335431_R1

open OMA.S_oeis_a335431
open OMA.R_oeis_a335431_R1

theorem OMA.solution : OMA.R_oeis_a335431_R1.H1 := by
  intro p hp hodd hfixed
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_odd_iff_even.mpr ⟨1, by norm_num⟩) hodd
  have hp1 : 1 < p := hp.one_lt
  let m := A163511 p
  have hm0 : m ≠ 0 := encode_ne_zero p
  have hmpos : 0 < m := Nat.pos_of_ne_zero hm0
  have hm1 : 1 < m := one_lt_a163511 (by omega)
  have hmprime : m.Prime := by
    by_contra hmp
    obtain ⟨q, hq, hqm⟩ := Nat.exists_prime_and_dvd (by omega : m ≠ 1)
    let r := m / q
    have hrpos : 0 < r := Nat.div_pos (Nat.le_of_dvd (by omega) hqm) hq.pos
    have hr0 : r ≠ 0 := by omega
    have hr1 : 1 < r := by
      by_contra h
      have hrone : r = 1 := by omega
      have hmul : q * r = m := Nat.mul_div_cancel' hqm
      rw [hrone, mul_one] at hmul
      exact hmp (hmul ▸ hq)
    have hm_eq : q * r = m := Nat.mul_div_cancel' hqm
    have hfixm : A332212 m = p := by
      simpa only [A332214, m] using hfixed
    rw [← hm_eq, relabel_mul hq.ne_zero hr0] at hfixm
    have hqcase := a332212_zero_or_one_lt q hq.one_lt
    have hrcase := a332212_zero_or_one_lt r hr1
    rcases hqcase with hqz | hqgt
    · rw [hqz] at hfixm
      simp at hfixm
      omega
    · rcases hrcase with hrz | hrgt
      · rw [hrz] at hfixm
        simp at hfixm
        omega
      · have hprodprime : (A332212 q * A332212 r).Prime := by
          rw [hfixm]
          exact hp
        have hdvd : A332212 q ∣ A332212 q * A332212 r := dvd_mul_right _ _
        have hone_or := hprodprime.eq_one_or_self_of_dvd (A332212 q) hdvd
        rcases hone_or with h | h
        · omega
        · nlinarith [h, hqgt, hrgt]
  have hA : (A163511 p).Prime := by
    simpa only [m] using hmprime
  obtain ⟨e, he⟩ := (a163511_prime_iff (by omega : 0 < p)).mp hA
  exact ⟨hp, e, he⟩
