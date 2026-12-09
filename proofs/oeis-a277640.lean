import OMAStatements.S_oeis_a277640
import Mathlib

namespace OMA.Aux277640


def T (n : ℕ) : ℕ := ∑ j ∈ Finset.range (n / 2 + 1), Nat.choose n (2 * j) * Nat.choose (2 * j) j
def IsPInt (x : ℚ) (p : ℕ) : Prop := ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x = u / v
def QCong (x y : ℚ) (p e : ℕ) : Prop :=
  ∃ u v : ℤ, ¬ (p : ℤ) ∣ v ∧ x - y = (p : ℚ) ^ e * u / v

lemma pint_int (p : ℕ) (hp : p.Prime) (z : ℤ) : IsPInt (z : ℚ) p :=
  ⟨z, 1, by
    intro h
    have := Int.eq_one_of_dvd_one (by positivity) h
    exact hp.one_lt.ne' (by exact_mod_cast this), by simp⟩

lemma pint_add (p : ℕ) (hp : p.Prime) {x y : ℚ} (hx : IsPInt x p) (hy : IsPInt y p) :
    IsPInt (x + y) p := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  have hb0 : (b : ℚ) ≠ 0 := by rintro h; exact hb (by simp [Int.cast_eq_zero.1 h])
  have hd0 : (d : ℚ) ≠ 0 := by rintro h; exact hd (by simp [Int.cast_eq_zero.1 h])
  refine ⟨a * d + c * b, b * d, ?_, ?_⟩
  · intro h
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
    · exact hb h
    · exact hd h
  · push_cast; field_simp

lemma pint_mul (p : ℕ) (hp : p.Prime) {x y : ℚ} (hx : IsPInt x p) (hy : IsPInt y p) :
    IsPInt (x * y) p := by
  obtain ⟨a, b, hb, rfl⟩ := hx
  obtain ⟨c, d, hd, rfl⟩ := hy
  refine ⟨a * c, b * d, ?_, ?_⟩
  · intro h
    rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
    · exact hb h
    · exact hd h
  · push_cast; rw [div_mul_div_comm]

lemma qcong_iff (x y : ℚ) (p : ℕ) : QCong x y p 1 ↔ ∃ w, IsPInt w p ∧ x - y = p * w := by
  constructor
  · rintro ⟨u, v, hv, h⟩
    exact ⟨u / v, ⟨u, v, hv, rfl⟩, by rw [h]; ring⟩
  · rintro ⟨w, ⟨u, v, hv, rfl⟩, h⟩
    exact ⟨u, v, hv, by rw [h]; ring⟩

lemma qcong_trans (p : ℕ) (hp : p.Prime) {x y z : ℚ} (h1 : QCong x y p 1) (h2 : QCong y z p 1) :
    QCong x z p 1 := by
  rw [qcong_iff] at *
  obtain ⟨w1, hw1, e1⟩ := h1
  obtain ⟨w2, hw2, e2⟩ := h2
  exact ⟨w1 + w2, pint_add p hp hw1 hw2, by linear_combination e1 + e2⟩

noncomputable def cp (p : ℕ) : ℚ :=
  1 / 6 * (jacobiSym (p : ℤ) 3 : ℚ) * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)


theorem reduction
    (H1 : ∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      QCong (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) ((T (n - 1) : ℚ) * cp p) p 1)
    (H2 : ∀ p : ℕ, p.Prime → 3 < p → IsPInt (cp p) p)
    (H3 : ∀ p : ℕ, p.Prime → 3 < p → ∀ a : ℕ,
      (p : ℤ) ∣ (T (p ^ a - 1) : ℤ) - (jacobiSym (p : ℤ) 3) ^ a) :
    (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      IsPInt (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) p) ∧
    (∀ p : ℕ, p.Prime → 3 < p → ∀ k : ℕ, 1 ≤ k →
      QCong (((T (p ^ k) : ℚ) - T (p ^ (k - 1))) / (p : ℚ) ^ (2 * k))
        (1 / 6 * (jacobiSym ((p : ℤ) ^ k) 3 : ℚ) * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ))
        p 1) := by
  constructor
  · intro p hp hp3 n hn
    obtain ⟨w, hw, e⟩ := (qcong_iff _ _ p).1 (H1 p hp hp3 n hn)
    have : ((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2 = ((p : ℤ) : ℚ) * w + (T (n - 1) : ℤ) * cp p := by
      push_cast; linear_combination e
    rw [this]
    exact pint_add p hp (pint_mul p hp (pint_int p hp _) hw)
      (pint_mul p hp (pint_int p hp _) (H2 p hp hp3))
  · intro p hp hp3 k hk
    have h1 := H1 p hp hp3 (p ^ (k - 1)) (Nat.one_le_pow _ _ hp.pos)
    have e1 : p * p ^ (k - 1) = p ^ k := by
      rw [← pow_succ']; congr 1; omega
    have e2 : ((p : ℚ) * ((p ^ (k - 1) : ℕ) : ℚ)) ^ 2 = (p : ℚ) ^ (2 * k) := by
      push_cast
      rw [← pow_succ', ← pow_mul, mul_comm 2 k]
      congr 1; omega
    rw [e1, e2] at h1
    refine qcong_trans p hp h1 ?_
    rw [qcong_iff]
    obtain ⟨m, hm⟩ := H3 p hp hp3 (k - 1)
    refine ⟨(m : ℚ) * cp p, pint_mul p hp (pint_int p hp m) (H2 p hp hp3), ?_⟩
    have hJ : (jacobiSym ((p : ℤ) ^ k) 3 : ℚ) = (jacobiSym (p : ℤ) 3 : ℚ) ^ (k - 1) * jacobiSym (p : ℤ) 3 := by
      rw [jacobiSym.pow_left, ← pow_succ]; push_cast; congr 1; omega
    have hm' : ((T (p ^ (k - 1) - 1) : ℤ) : ℚ) = (jacobiSym (p : ℤ) 3 : ℚ) ^ (k - 1) + p * m := by
      have := congrArg (fun z : ℤ => (z : ℚ)) hm
      push_cast at this ⊢
      linear_combination this
    have hm'' : (T (p ^ (k - 1) - 1) : ℚ) = (jacobiSym (p : ℤ) 3 : ℚ) ^ (k - 1) + p * m := by
      exact_mod_cast hm'
    rw [hJ, hm'', cp]
    ring


lemma pint_frac (p : ℕ) (hp : p.Prime) (a b : ℤ) (hb : ¬ (p : ℤ) ∣ b) : IsPInt ((a : ℚ) / b) p :=
  ⟨a, b, hb, rfl⟩

lemma pint_sum (p : ℕ) (hp : p.Prime) {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, IsPInt (f i) p) : IsPInt (∑ i ∈ s, f i) p := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using pint_int p hp 0
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact pint_add p hp (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

lemma pint_pow (p : ℕ) (hp : p.Prime) {x : ℚ} (hx : IsPInt x p) (n : ℕ) : IsPInt (x ^ n) p := by
  induction n with
  | zero => simpa using pint_int p hp 1
  | succ n ih => rw [pow_succ]; exact pint_mul p hp ih hx

lemma pint_neg (p : ℕ) (hp : p.Prime) {x : ℚ} (hx : IsPInt x p) : IsPInt (-x) p := by
  have := pint_mul p hp (pint_int p hp (-1)) hx
  simpa using this

lemma not_dvd_small (p : ℕ) (hp3 : 3 < p) (m : ℕ) (hm0 : 0 < m) (hm : m < p) : ¬ (p : ℤ) ∣ (m : ℤ) := by
  intro h
  have := Int.le_of_dvd (by exact_mod_cast hm0) h
  omega

lemma bern_pint (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (i : ℕ) (hi : i ≤ p - 2) :
    IsPInt (bernoulli i) p := by
  rcases Nat.even_or_odd i with ⟨k, rfl⟩ | hodd
  · rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa using pint_int p hp 1
    obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
    have e : bernoulli (k + k) = (z : ℚ) - ∑ q ∈ Finset.range (2 * k + 2) with q.Prime ∧ (q - 1) ∣ 2 * k,
        (1 : ℚ) / q := by
      rw [hz, two_mul]; ring
    rw [e, sub_eq_add_neg]
    refine pint_add p hp (pint_int p hp z) (pint_neg p hp (pint_sum p hp _ _ (fun q hq => ?_)))
    rw [Finset.mem_filter] at hq
    obtain ⟨_, hqp, hqd⟩ := hq
    have hq1 : q - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hqd
    have hqne : q ≠ p := by
      rintro rfl; omega
    have : ¬ (p : ℤ) ∣ (q : ℤ) := by
      intro h
      have h' : p ∣ q := by exact_mod_cast h
      exact hqne ((Nat.prime_dvd_prime_iff_eq hp hqp).1 h').symm
    have := pint_frac p hp 1 q this
    simpa using this
  · rcases Nat.lt_or_ge 1 i with h1 | h1
    · rw [bernoulli_eq_zero_of_odd hodd h1]; simpa using pint_int p hp 0
    · have : i = 1 := by obtain ⟨j, rfl⟩ := hodd; omega
      subst this
      rw [bernoulli_one]
      have := pint_frac p hp (-1) 2 (not_dvd_small p hp3 2 (by norm_num) (by omega))
      simpa using this

lemma not_dvd_six (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : ¬ (p : ℤ) ∣ 6 := by
  intro h
  have h' : p ∣ 6 := by exact_mod_cast h
  have := Nat.le_of_dvd (by norm_num) h'
  interval_cases p <;> first | omega | (norm_num at hp)

lemma not_dvd_three (p : ℕ) (hp3 : 3 < p) : ¬ (p : ℤ) ∣ 3 :=
  not_dvd_small p hp3 3 (by norm_num) hp3

theorem H2_proof (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : IsPInt (cp p) p := by
  unfold cp
  have h6 : IsPInt (1 / 6) p := by
    have := pint_frac p hp 1 6 (not_dvd_six p hp hp3); simpa using this
  have h3 : IsPInt (1 / 3) p := by
    have := pint_frac p hp 1 3 (not_dvd_three p hp3); simpa using this
  refine pint_mul p hp (pint_mul p hp h6 (pint_int p hp _)) ?_
  rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
  refine pint_sum p hp _ _ (fun i hi => ?_)
  rw [Polynomial.eval_monomial]
  have hi' : i ≤ p - 2 := by rw [Finset.mem_range] at hi; omega
  refine pint_mul p hp (pint_mul p hp (bern_pint p hp hp3 i hi') ?_) (pint_pow p hp h3 _)
  have := pint_int p hp ((p - 2).choose i : ℤ)
  simpa using this

section H3sec
open Polynomial

lemma T_eq_coeff (R : Type*) [CommRing R] (n : ℕ) :
    ((T n : ℕ) : R) = ((1 + X + X ^ 2 : R[X]) ^ n).coeff n := by
  have e : (1 + X + X ^ 2 : R[X]) = X ^ 2 + (1 + X) := by ring
  rw [e, add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1), ((X ^ 2 : R[X]) ^ i * (1 + X) ^ (n - i) *
      (n.choose i : R[X])).coeff n =
      if 2 * i ≤ n then ((n.choose i * (n - i).choose (n - 2 * i) : ℕ) : R) else 0 := by
    intro i _
    rw [← pow_mul, mul_comm (((X : R[X]) ^ (2 * i)) * _), ← Polynomial.C_eq_natCast,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · rw [Polynomial.coeff_one_add_X_pow]; push_cast; ring_nf
    · simp
  rw [Finset.sum_congr rfl hterm]
  unfold T
  push_cast
  rw [← Finset.sum_subset (s₁ := Finset.range (n / 2 + 1)) (s₂ := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have h2 : 2 * i ≤ n := by omega
    rw [if_pos h2]
    have hc := Nat.choose_mul (n := n) (k := 2 * i) (s := i) (by omega)
    have hs : (n - i).choose (n - 2 * i) = (n - i).choose i := by
      rw [show n - 2 * i = (n - i) - i by omega, Nat.choose_symm (by omega)]
    rw [show 2 * i - i = i by omega] at hc
    rw [hs]
    have := congrArg (Nat.cast : ℕ → R) hc
    push_cast at this
    exact this
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i _ hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]


lemma natDeg_P (R : Type*) [CommRing R] (a : ℕ) : ((1 + X + X ^ 2 : R[X]) ^ a).natDegree ≤ 2 * a := by
  refine natDegree_pow_le.trans ?_
  have : (1 + X + X ^ 2 : R[X]).natDegree ≤ 2 := by compute_degree
  rw [mul_comm a]
  exact Nat.mul_le_mul_right a this

lemma lucas_T (p : ℕ) [hp : Fact p.Prime] (a b : ℕ) (ha : a < p) :
    ((T (a + p * b) : ℕ) : ZMod p) = (T a : ZMod p) * (T b : ZMod p) := by
  rw [T_eq_coeff, T_eq_coeff, T_eq_coeff]
  set P : (ZMod p)[X] := 1 + X + X ^ 2 with hP
  have hpow : P ^ (a + p * b) = P ^ a * expand (ZMod p) p (P ^ b) := by
    rw [pow_add, pow_mul, map_pow, ZMod.expand_card]
  rw [hpow, coeff_mul]
  have hp0 : 0 < p := hp.out.pos
  rw [Finset.sum_eq_single (a, p * b)]
  · simp only
    rw [coeff_expand hp0, if_pos (dvd_mul_right p b), Nat.mul_div_cancel_left b hp0]
  · rintro ⟨x1, x2⟩ hx hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    simp only at hx ⊢
    rw [coeff_expand hp0]
    split_ifs with hd
    · obtain ⟨c, rfl⟩ := hd
      by_cases h1 : x1 ≤ 2 * a
      · exfalso
        apply hne
        rcases lt_trichotomy c b with hc | hc | hc
        · have : p * c + p ≤ p * b := by
            have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hc); simpa [Nat.mul_succ] using this
          omega
        · subst hc
          have : x1 = a := by omega
          subst this; rfl
        · have : p * b + p ≤ p * c := by
            have := Nat.mul_le_mul_left p (Nat.succ_le_of_lt hc); simpa [Nat.mul_succ] using this
          omega
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDeg_P _ a) (by omega)), zero_mul]
    · rw [mul_zero]
  · intro h
    exact absurd (Finset.HasAntidiagonal.mem_antidiagonal.2 (rfl : a + p * b = a + p * b)) h


lemma coeff_Q (p : ℕ) (m : ℕ) (hm : m < p) :
    (∑ k ∈ Finset.range p, (X : (ZMod p)[X]) ^ (3 * k)).coeff m = if 3 ∣ m then 1 else 0 := by
  rw [finsetSum_coeff]
  simp_rw [coeff_X_pow]
  split_ifs with h
  · obtain ⟨t, rfl⟩ := h
    rw [Finset.sum_eq_single t]
    · simp
    · intro k _ hk; rw [if_neg (by omega)]
    · intro ht; exact absurd (Finset.mem_range.2 (by omega)) ht
  · refine Finset.sum_eq_zero (fun k _ => ?_)
    rw [if_neg (by rintro rfl; exact h (dvd_mul_right 3 k))]

lemma poly_id (p : ℕ) [hp : Fact p.Prime] :
    (1 + X + X ^ 2 : (ZMod p)[X]) ^ (p - 1) * (1 - X ^ p) =
      (∑ k ∈ Finset.range p, (X : (ZMod p)[X]) ^ (3 * k)) * (1 - X) := by
  set Q := ∑ k ∈ Finset.range p, (X : (ZMod p)[X]) ^ (3 * k)
  have hp1 : 1 ≤ p := hp.out.one_lt.le
  have hQ : (1 - X ^ 3 : (ZMod p)[X]) * Q = (1 - X ^ 3) ^ p := by
    have := mul_neg_geom_sum (X ^ 3 : (ZMod p)[X]) p
    simp only [← pow_mul] at this
    rw [this, sub_pow_char, one_pow, ← pow_mul, mul_comm 3 p]
  have hQ' : (1 - X ^ 3 : (ZMod p)[X]) ^ (p - 1) = Q := by
    have hne : (1 - X ^ 3 : (ZMod p)[X]) ≠ 0 := by
      intro h
      have := congrArg (fun f => f.coeff 0) h
      simp at this
    apply mul_left_cancel₀ hne
    rw [hQ, ← pow_succ']
    congr 1; omega
  have hX : (1 - X : (ZMod p)[X]) ^ p = 1 - X ^ p := by rw [sub_pow_char, one_pow]
  have hPX : (1 + X + X ^ 2 : (ZMod p)[X]) * (1 - X) = 1 - X ^ 3 := by ring
  rw [← hX, ← hQ', ← hPX, mul_pow]
  have e : (1 - X : (ZMod p)[X]) ^ p = (1 - X) ^ (p - 1) * (1 - X) := by
    rw [← pow_succ]; congr 1; omega
  rw [e]
  ring

lemma T_pred (p : ℕ) [hp : Fact p.Prime] (hp3 : 3 < p) :
    ((T (p - 1) : ℕ) : ZMod p) = ((jacobiSym (p : ℤ) 3 : ℤ) : ZMod p) := by
  rw [T_eq_coeff]
  have h := congrArg (fun f => f.coeff (p - 1)) (poly_id p)
  rw [mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', if_neg (by omega), sub_zero] at h
  rw [h, mul_sub, mul_one, coeff_sub, show p - 1 = (p - 2) + 1 by omega, coeff_mul_X,
    coeff_Q p _ (by omega), coeff_Q p _ (by omega)]
  rw [jacobiSym.mod_left]
  have hmod : p % 3 = 1 ∨ p % 3 = 2 := by
    have : p % 3 ≠ 0 := by
      intro h0
      have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
      rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hp.out).1 h3 with h
      omega
    omega
  rcases hmod with h1 | h1
  · have e : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by push_cast; omega
    rw [e, if_pos (by omega), if_neg (by omega)]
    norm_num
  · have e : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by push_cast; omega
    rw [e, if_neg (by omega), if_pos (by omega)]
    norm_num


theorem H3_proof (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (a : ℕ) :
    (p : ℤ) ∣ (T (p ^ a - 1) : ℤ) - (jacobiSym (p : ℤ) 3) ^ a := by
  have := Fact.mk hp
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  push_cast
  induction a with
  | zero => simp [T]
  | succ a ih =>
    have hpa : 1 ≤ p ^ a := Nat.one_le_pow _ _ hp.pos
    have e : p ^ (a + 1) - 1 = (p - 1) + p * (p ^ a - 1) := by
      rw [pow_succ, Nat.mul_sub, mul_one, mul_comm]
      have : p ≤ p * p ^ a := Nat.le_mul_of_pos_right p hpa
      have h1 := hp.one_lt
      omega
    rw [e, lucas_T p _ _ (by have := hp.one_lt; omega), ih, T_pred p hp3, pow_succ]
    push_cast
    ring


end H3sec


theorem main_of_thm11
    (H1 : ∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      QCong (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) ((T (n - 1) : ℚ) * cp p) p 1) :
    (∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      IsPInt (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) p) ∧
    (∀ p : ℕ, p.Prime → 3 < p → ∀ k : ℕ, 1 ≤ k →
      QCong (((T (p ^ k) : ℚ) - T (p ^ (k - 1))) / (p : ℚ) ^ (2 * k))
        (1 / 6 * (jacobiSym ((p : ℤ) ^ k) 3 : ℚ) * (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ))
        p 1) :=
  reduction H1 H2_proof H3_proof


def w (m : ℤ) : ℤ := if (3:ℤ) ∣ m then 2 else -1

def C3 (p n : ℕ) (x y : ℤ) : Prop := ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧ v * (x - y) = (p:ℤ)^3 * (n:ℤ)^2 * u

section L1sec

open Polynomial

def T_eq_coeff1 (R : Type*) [CommRing R] (n : ℕ) :
    ((T n : ℕ) : R) = ((1 + X + X ^ 2 : R[X]) ^ n).coeff n := by
  have e : (1 + X + X ^ 2 : R[X]) = X ^ 2 + (1 + X) := by ring
  rw [e, add_pow, finsetSum_coeff]
  have hterm : ∀ i ∈ Finset.range (n + 1), ((X ^ 2 : R[X]) ^ i * (1 + X) ^ (n - i) *
      (n.choose i : R[X])).coeff n =
      if 2 * i ≤ n then ((n.choose i * (n - i).choose (n - 2 * i) : ℕ) : R) else 0 := by
    intro i _
    rw [← pow_mul, mul_comm (((X : R[X]) ^ (2 * i)) * _), ← Polynomial.C_eq_natCast,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h
    · rw [Polynomial.coeff_one_add_X_pow]; push_cast; ring_nf
    · simp
  rw [Finset.sum_congr rfl hterm]
  unfold T
  push_cast
  rw [← Finset.sum_subset (s₁ := Finset.range (n / 2 + 1)) (s₂ := Finset.range (n + 1))]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [Finset.mem_range] at hi
    have h2 : 2 * i ≤ n := by omega
    rw [if_pos h2]
    have hc := Nat.choose_mul (n := n) (k := 2 * i) (s := i) (by omega)
    have hs : (n - i).choose (n - 2 * i) = (n - i).choose i := by
      rw [show n - 2 * i = (n - i) - i by omega, Nat.choose_symm (by omega)]
    rw [show 2 * i - i = i by omega] at hc
    rw [hs]
    have := congrArg (Nat.cast : ℕ → R) hc
    push_cast at this
    exact this
  · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
  · intro i _ hi
    rw [Finset.mem_range] at hi
    rw [if_neg (by omega)]


def L1_A (ζ : ℂ) (hz : ζ ^ 2 + ζ + 1 = 0) (n : ℕ) :
    ((-1) ^ n * (T n : ℂ)) = ∑ k ∈ Finset.range (n + 1), ((n.choose k : ℕ) : ℂ) ^ 2 * ζ ^ (n + k) := by
  have h3 : ζ ^ 3 = 1 := by linear_combination (ζ - 1) * hz
  have hfac : (1 + X + X ^ 2 : ℂ[X]) = (X + C (-ζ)) * (X + C (-ζ ^ 2)) := by
    have : (X + C (-ζ)) * (X + C (-ζ ^ 2)) =
        X ^ 2 - C (ζ + ζ ^ 2) * X + C (ζ ^ 3) := by
      simp only [map_neg, map_add, map_pow]; ring
    rw [this, h3, show ζ + ζ ^ 2 = -1 by linear_combination hz]
    simp only [map_neg, map_one]; ring
  rw [T_eq_coeff1, hfac, mul_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  obtain ⟨j, rfl⟩ : ∃ j, n = k + j := ⟨n - k, by omega⟩
  dsimp only
  rw [coeff_X_add_C_pow, coeff_X_add_C_pow, show k + j - k = j by omega,
    show k + j - j = k by omega]
  rw [show (k + j).choose j = (k + j).choose k from (Nat.choose_symm_add).symm]
  rw [neg_pow ζ, neg_pow (ζ ^ 2), ← pow_mul]
  have hs : (-1 : ℂ) ^ (k + j) * (-1) ^ j * (-1) ^ k = 1 := by
    rw [← pow_add, ← pow_add]; exact Even.neg_one_pow ⟨k + j, by ring⟩
  linear_combination (((k + j).choose k : ℕ) : ℂ) ^ 2 * ζ ^ (j + 2 * k) * hs

def L1_B (η : ℂ) (hz : η ^ 2 + η + 1 = 0) (n : ℕ) :
    ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℂ) ^ 2 * η ^ (2 * (i : ℤ) - n) =
      (-1) ^ n * (T n : ℂ) := by
  have h3 : η ^ 3 = 1 := by linear_combination (η - 1) * hz
  have h0 : η ≠ 0 := by rintro rfl; norm_num at hz
  have hz' : η⁻¹ ^ 2 + η⁻¹ + 1 = 0 := by
    field_simp; linear_combination hz
  rw [L1_A η⁻¹ hz' n]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  congr 1
  rw [inv_pow]
  apply eq_inv_of_mul_eq_one_left
  rw [← zpow_natCast, ← zpow_add₀ h0]
  rw [show 2 * (i : ℤ) - n + ((n + i : ℕ) : ℤ) = ((3 * i : ℕ) : ℤ) by push_cast; ring,
    zpow_natCast, pow_mul, h3, one_pow]

def L1_C (ω : ℂ) (hz : ω ^ 2 + ω + 1 = 0) (m : ℤ) :
    ((w m : ℤ) : ℂ) = ω ^ m + ω ^ (-m) := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hz
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at hz
  have key : ∀ m : ℤ, ω ^ m = ω ^ (m % 3) := by
    intro m
    have hm : m = m % 3 + 3 * (m / 3) := by omega
    conv_lhs => rw [hm]
    rw [zpow_add₀ h0, zpow_mul, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, h3,
      one_zpow, mul_one]
  rw [key m, key (-m)]
  have hr := Int.emod_nonneg m (by norm_num : (3 : ℤ) ≠ 0)
  have hr' := Int.emod_lt_of_pos m (by norm_num : (0 : ℤ) < 3)
  have hinv : ω⁻¹ = ω ^ 2 := by
    apply inv_eq_of_mul_eq_one_right
    rw [← pow_succ', h3]
  unfold w
  have hd : (3 : ℤ) ∣ m ↔ m % 3 = 0 := Int.dvd_iff_emod_eq_zero
  rcases (by omega : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2) with h | h | h <;> rw [h]
  · have h' : (-m) % 3 = 0 := by omega
    rw [h', if_pos (hd.2 h)]; simp; norm_num
  · have h' : (-m) % 3 = 2 := by omega
    rw [h', if_neg (by rw [hd]; omega)]
    push_cast
    rw [zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    linear_combination -hz
  · have h' : (-m) % 3 = 1 := by omega
    rw [h', if_neg (by rw [hd]; omega)]
    push_cast
    rw [zpow_one, show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    linear_combination -hz

def L1_D (ω : ℂ) (hz : ω ^ 2 + ω + 1 = 0) (q : ℤ) (hq : ¬ (3 : ℤ) ∣ q) :
    (ω ^ q) ^ 2 + ω ^ q + 1 = 0 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hz
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at hz
  have key : ω ^ q = ω ^ (q % 3) := by
    have hm : q = q % 3 + 3 * (q / 3) := by omega
    conv_lhs => rw [hm]
    rw [zpow_add₀ h0, zpow_mul, show ((3 : ℤ)) = ((3 : ℕ) : ℤ) by rfl, zpow_natCast, h3,
      one_zpow, mul_one]
  rw [key]
  have hr := Int.emod_nonneg q (by norm_num : (3 : ℤ) ≠ 0)
  have hr' := Int.emod_lt_of_pos q (by norm_num : (0 : ℤ) < 3)
  have hd : (3 : ℤ) ∣ q ↔ q % 3 = 0 := Int.dvd_iff_emod_eq_zero
  rcases (by omega : q % 3 = 0 ∨ q % 3 = 1 ∨ q % 3 = 2) with h | h | h <;> rw [h]
  · exact absurd (hd.2 h) hq
  · rw [zpow_one]; exact hz
  · rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
    linear_combination hz + ω * h3

theorem L1 (n : ℕ) (q s : ℤ) (hq : ¬ (3:ℤ) ∣ q) :
    ∑ i ∈ Finset.range (n+1), ((n.choose i : ℕ) : ℤ)^2 * w (q * (2 * (i:ℤ) - n) + s) =
      (-1)^n * (T n : ℤ) * w s := by
  obtain ⟨ω, hω⟩ := (⟨_, Complex.isPrimitiveRoot_exp 3 (by norm_num)⟩ :
    ∃ ω : ℂ, IsPrimitiveRoot ω 3)
  have hz : ω ^ 2 + ω + 1 = 0 := by
    have := hω.geom_sum_eq_zero (by norm_num)
    simp [Finset.sum_range_succ] at this
    linear_combination this
  have h0 : ω ≠ 0 := by rintro rfl; norm_num at hz
  apply Int.cast_injective (α := ℂ)
  push_cast
  simp_rw [L1_C ω hz]
  have e : ∀ i : ℕ, ω ^ (q * (2 * (i : ℤ) - n) + s) + ω ^ (-(q * (2 * (i : ℤ) - n) + s)) =
      (ω ^ q) ^ (2 * (i : ℤ) - n) * ω ^ s + (ω ^ (-q)) ^ (2 * (i : ℤ) - n) * ω ^ (-s) := by
    intro i
    rw [← zpow_mul, ← zpow_mul, ← zpow_add₀ h0, ← zpow_add₀ h0]
    congr 2; ring
  simp_rw [e, mul_add, Finset.sum_add_distrib, ← mul_assoc, ← Finset.sum_mul]
  rw [L1_B _ (L1_D ω hz q hq) n, L1_B _ (L1_D ω hz (-q) (by rwa [Int.dvd_neg])) n]


end L1sec

section L3sec

theorem choose_pred_zmod (p : ℕ) [hp : Fact p.Prime] (r : ℕ) (hr : r < p) :
    (((p - 1).choose r : ℕ) : ZMod p) = (-1) ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    have h1 := Nat.choose_succ_right_eq (p - 1) r
    have h2 : (((p - 1).choose (r + 1) : ℕ) : ZMod p) * ((r + 1 : ℕ) : ZMod p)
        = (((p - 1).choose r : ℕ) : ZMod p) * ((p - 1 - r : ℕ) : ZMod p) := by
      exact_mod_cast congrArg (fun x : ℕ => (x : ZMod p)) h1
    rw [ih (by lia)] at h2
    have h3 : ((p - 1 - r : ℕ) : ZMod p) = -((r + 1 : ℕ) : ZMod p) := by
      have : (p - 1 - r : ℕ) + (r + 1) = p := by lia
      have h4 : (((p - 1 - r : ℕ) + (r + 1) : ℕ) : ZMod p) = 0 := by rw [this]; simp
      push_cast at h4 ⊢
      linear_combination h4
    have hne : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; exact absurd (Nat.le_of_dvd (by lia) h) (by lia)
    rw [h3] at h2
    exact mul_right_cancel₀ hne (h2.trans (by ring))

theorem L3 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n k : ℕ) (hn : 1 ≤ n) (hk1 : 1 ≤ k)
    (hk : k ≤ p * n) (hpk : ¬ p ∣ k) :
    C3 p n ((((p * n).choose k : ℕ) : ℤ) ^ 2)
      ((p : ℤ) ^ 2 * (n : ℤ) ^ 2 * ((((n - 1).choose ((k - 1) / p)) : ℕ) : ℤ) ^ 2 * (k : ℤ) ^ (p - 3)) := by
  have := Fact.mk hp
  set A := (p * n).choose k
  set B := (p * n - 1).choose (k - 1)
  set c := (n - 1).choose ((k - 1) / p)
  have hpn : p * n - 1 + 1 = p * n := by have := hp.pos; nlinarith [Nat.sub_add_cancel (show 1 ≤ p * n by nlinarith)]
  have hk' : k - 1 + 1 = k := by lia
  have hAB : (k : ℤ) * A = (p : ℤ) * n * B := by
    have := Nat.add_one_mul_choose_eq (p * n - 1) (k - 1)
    rw [hpn, hk'] at this
    have h2 : (p * n) * B = A * k := this
    have h3 : ((p * n * B : ℕ) : ℤ) = ((A * k : ℕ) : ℤ) := by rw [h2]
    push_cast at h3; linarith
  have hmod : (p * n - 1) % p = p - 1 := by
    have : p * n - 1 = (p - 1) + p * (n - 1) := by
      have := hp.pos
      zify [show 1 ≤ p * n by nlinarith, show 1 ≤ p from hp.pos, hn]; push_cast; ring
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by lia)]
  have hdiv : (p * n - 1) / p = n - 1 := by
    have : p * n - 1 = (p - 1) + p * (n - 1) := by
      zify [show 1 ≤ p * n by nlinarith, show 1 ≤ p from hp.pos, hn]; push_cast; ring
    rw [this, Nat.add_mul_div_left _ _ hp.pos, Nat.div_eq_of_lt (by lia)]; simp
  have hluc := @Choose.choose_modEq_choose_mod_mul_choose_div (p * n - 1) (k - 1) p _
  rw [hmod, hdiv] at hluc
  have hBz : ((B : ℕ) : ZMod p) = (-1) ^ ((k - 1) % p) * (c : ZMod p) := by
    have := (ZMod.intCast_eq_intCast_iff _ _ p).2 hluc
    push_cast at this
    rw [this, choose_pred_zmod p _ (Nat.mod_lt _ hp.pos)]
  have hkz : ((k : ℕ) : ZMod p) ≠ 0 := by rw [Ne, ZMod.natCast_eq_zero_iff]; exact hpk
  have hferm : ((k : ℕ) : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hkz
  have hdvd : (p : ℤ) ∣ (B : ℤ) ^ 2 - (c : ℤ) ^ 2 * (k : ℤ) ^ (p - 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hBz, hferm, mul_pow, ← pow_mul, mul_comm ((k - 1) % p) 2, pow_mul]
    simp
  obtain ⟨u, hu⟩ := hdvd
  refine ⟨u, (k : ℤ) ^ 2, ?_, ?_⟩
  · intro h
    exact hpk (by exact_mod_cast Int.Prime.dvd_pow' (p := p) hp h)
  · have hp1 : p - 1 = (p - 3) + 2 := by lia
    rw [hp1] at hu
    have e : (k : ℤ) ^ 2 * (A : ℤ) ^ 2 = (p : ℤ) ^ 2 * n ^ 2 * (B : ℤ) ^ 2 := by
      linear_combination ((k : ℤ) * A + (p : ℤ) * n * B) * hAB
    linear_combination e + (p : ℤ) ^ 2 * n ^ 2 * hu

end L3sec

section L4sec
open Finset in
theorem bern_tele (d N : ℕ) (x : ℚ) :
    (d : ℚ) * ∑ i ∈ range N, (x + i) ^ (d - 1) =
      (Polynomial.bernoulli d).eval (x + N) - (Polynomial.bernoulli d).eval x := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [sum_range_succ, mul_add, ih]
    have h := Polynomial.bernoulli_eval_one_add d (x + N)
    rw [show (1 : ℚ) + (x + N) = x + ((N + 1 : ℕ) : ℚ) by push_cast; ring] at h
    rw [h]; ring

open Finset in
theorem bern_shift (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (y c : ℚ) (hy : IsPInt y p)
    (hc : IsPInt c p) : ∃ e, IsPInt e p ∧
      (Polynomial.bernoulli (p - 2)).eval (y + p * c) =
        (Polynomial.bernoulli (p - 2)).eval y + p * e := by
  set d := p - 2 with hd
  refine ⟨∑ i ∈ range (d + 1), (_root_.bernoulli i * (d.choose i : ℚ)) *
      (c * ∑ k ∈ range (d - i), (y + p * c) ^ k * y ^ (d - i - 1 - k)), ?_, ?_⟩
  · refine pint_sum p hp _ _ (fun i hi => ?_)
    have hi' : i ≤ p - 2 := by rw [mem_range] at hi; omega
    have hyc : IsPInt (y + p * c) p :=
      pint_add p hp hy (pint_mul p hp (by simpa using pint_int p hp (p : ℤ)) hc)
    refine pint_mul p hp (pint_mul p hp (bern_pint p hp hp3 i hi')
      (by simpa using pint_int p hp (d.choose i : ℤ))) (pint_mul p hp hc ?_)
    exact pint_sum p hp _ _ (fun k _ => pint_mul p hp (pint_pow p hp hyc _) (pint_pow p hp hy _))
  · rw [Polynomial.bernoulli, Polynomial.eval_finsetSum, Polynomial.eval_finsetSum, mul_sum,
      ← sum_add_distrib]
    refine sum_congr rfl (fun i _ => ?_)
    rw [Polynomial.eval_monomial, Polynomial.eval_monomial]
    have h := geom_sum₂_mul (y + p * c) y (d - i)
    linear_combination (-(_root_.bernoulli i * (d.choose i : ℚ))) * h


theorem class_sum (p r m : ℕ) (f : ℕ → ℚ)
    (hmem : ∀ j, 1 ≤ j → j < p → 3 ∣ j + p → j % 3 = r ∧ j / 3 < m)
    (hback : ∀ i, i < m → 1 ≤ 3 * i + r ∧ 3 * i + r < p ∧ 3 ∣ 3 * i + r + p) (hr : r < 3) :
    ∑ j ∈ (Finset.Ico 1 p).filter (fun j => 3 ∣ j + p), f j =
      ∑ i ∈ Finset.range m, f (3 * i + r) := by
  refine Finset.sum_nbij' (fun j => j / 3) (fun i => 3 * i + r) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    simp only [Finset.mem_range]
    exact (hmem j hj.1.1 hj.1.2 hj.2).2
  · intro i hi
    simp only [Finset.mem_range] at hi
    simp only [Finset.mem_filter, Finset.mem_Ico]
    obtain ⟨h1, h2, h3⟩ := hback i hi
    exact ⟨⟨h1, h2⟩, h3⟩
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    have := (hmem j hj.1.1 hj.1.2 hj.2).1
    omega
  · intro i _
    omega
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj
    have := (hmem j hj.1.1 hj.1.2 hj.2).1
    congr 1
    omega

theorem jac_one (p : ℕ) (h : p % 3 = 1) : (jacobiSym (p : ℤ) 3 : ℚ) = 1 := by
  rw [jacobiSym.mod_left]
  have e : (p : ℤ) % ((3 : ℕ) : ℤ) = 1 := by push_cast; omega
  rw [e]; norm_num

theorem jac_two (p : ℕ) (h : p % 3 = 2) : (jacobiSym (p : ℤ) 3 : ℚ) = -1 := by
  rw [jacobiSym.mod_left]
  have e : (p : ℤ) % ((3 : ℕ) : ℤ) = 2 := by push_cast; omega
  rw [e]; norm_num

theorem p_mod3 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : p % 3 = 1 ∨ p % 3 = 2 := by
  have : p % 3 ≠ 0 := by
    intro h0
    have h3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
    rcases (Nat.prime_dvd_prime_iff_eq (by norm_num) hp).1 h3 with h
    omega
  omega

theorem pint_third (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (a : ℤ) : IsPInt ((a : ℚ) / 3) p := by
  have := pint_frac p hp a 3 (not_dvd_three p hp3); simpa using this


theorem class_part (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∃ G e : ℚ, IsPInt e p ∧
      ∑ j ∈ (Finset.Ico 1 p).filter (fun j => 3 ∣ j + p), ((j : ℕ) : ℚ) ^ (p - 3) =
        (3 : ℚ) ^ (p - 3) * G ∧
      ((p : ℚ) - 2) * G = 2 * (jacobiSym (p : ℤ) 3 : ℚ) *
        (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) + p * e := by
  have hd1 : p - 2 - 1 = p - 3 := by omega
  have hdc : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  have hodd : Odd (p - 2) := by
    rcases hp.eq_two_or_odd' with h | h
    · omega
    · obtain ⟨k, hk⟩ := h; exact ⟨k - 1, by omega⟩
  have hrefl : (Polynomial.bernoulli (p - 2)).eval (2 / 3 : ℚ) =
      -(Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ) := by
    have := Polynomial.bernoulli_eval_one_sub (p - 2) (1 / 3)
    rw [hodd.neg_one_pow] at this
    norm_num at this
    linarith
  have h13 : IsPInt (1 / 3 : ℚ) p := by simpa using pint_third p hp hp3 1
  have h23 : IsPInt (2 / 3 : ℚ) p := by simpa using pint_third p hp hp3 2
  rcases p_mod3 p hp hp3 with h | h
  · -- p = 3m+1, class j = 3i+2
    set m := (p - 1) / 3 with hm
    have hm3 : 3 * m + 1 = p := by omega
    obtain ⟨e, he, hshift⟩ := bern_shift p hp hp3 (1 / 3) (1 / 3) h13 h13
    refine ⟨∑ i ∈ Finset.range m, ((2 : ℚ) / 3 + i) ^ (p - 3), e, he, ?_, ?_⟩
    · rw [class_sum p 2 m _ (fun j h1 h2 h3 => by omega) (fun i hi => by omega) (by norm_num),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_pow]; push_cast; ring_nf
    · have ht := bern_tele (p - 2) m (2 / 3)
      rw [hd1, hdc] at ht
      rw [ht, jac_one p h]
      have hx : (2 / 3 : ℚ) + m = 1 / 3 + p * (1 / 3) := by
        have : ((3 * m + 1 : ℕ) : ℚ) = p := by rw [hm3]
        push_cast at this; linarith
      rw [hx, hshift, hrefl]; ring
  · -- p = 3m-1, class j = 3i+1
    set m := (p + 1) / 3 with hm
    have hm3 : 3 * m = p + 1 := by omega
    obtain ⟨e, he, hshift⟩ := bern_shift p hp hp3 (2 / 3) (1 / 3) h23 h13
    refine ⟨∑ i ∈ Finset.range m, ((1 : ℚ) / 3 + i) ^ (p - 3), e, he, ?_, ?_⟩
    · rw [class_sum p 1 m _ (fun j h1 h2 h3 => by omega) (fun i hi => by omega) (by norm_num),
        Finset.mul_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [← mul_pow]; push_cast; ring_nf
    · have ht := bern_tele (p - 2) m (1 / 3)
      rw [hd1, hdc] at ht
      rw [ht, jac_two p h]
      have hx : (1 / 3 : ℚ) + m = 2 / 3 + p * (1 / 3) := by
        have : ((3 * m : ℕ) : ℚ) = ((p + 1 : ℕ) : ℚ) := by rw [hm3]
        push_cast at this; linarith
      rw [hx, hshift, hrefl]; ring


theorem full_part (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∃ u : ℚ, IsPInt u p ∧ ∑ j ∈ Finset.Ico 1 p, ((j : ℕ) : ℚ) ^ (p - 3) = p * u := by
  have hd1 : p - 2 - 1 = p - 3 := by omega
  have hdc : ((p - 2 : ℕ) : ℚ) = (p : ℚ) - 2 := by
    rw [Nat.cast_sub (by omega)]; norm_num
  obtain ⟨e, he, hshift⟩ := bern_shift p hp hp3 0 1 (by simpa using pint_int p hp 0)
    (by simpa using pint_int p hp 1)
  have ht := bern_tele (p - 2) p 0
  rw [hd1, hdc] at ht
  simp only [zero_add] at ht
  rw [show (p : ℚ) = 0 + p * 1 by ring, hshift] at ht
  simp only [zero_add] at ht
  have hrange : ∑ i ∈ Finset.range p, ((i : ℕ) : ℚ) ^ (p - 3) =
      ∑ j ∈ Finset.Ico 1 p, ((j : ℕ) : ℚ) ^ (p - 3) := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega)]
    simp [zero_pow (show p - 3 ≠ 0 by omega)]
  rw [hrange] at ht
  have hne : ((p : ℚ) - 2) ≠ 0 := by
    intro h0
    have : (p : ℚ) = 2 := by linarith
    have : p = 2 := by exact_mod_cast this
    omega
  have hinv : IsPInt (1 / ((p : ℚ) - 2)) p := by
    have := pint_frac p hp 1 ((p : ℤ) - 2) (by
      intro h2
      have : (p : ℤ) ∣ 2 := by
        have := dvd_sub (dvd_refl (p : ℤ)) h2; simpa using this
      have := Int.le_of_dvd (by norm_num) this
      omega)
    simpa using this
  refine ⟨1 / ((p : ℚ) - 2) * e, pint_mul p hp hinv he, ?_⟩
  field_simp
  linarith [ht]

theorem fermat3 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    ∃ f : ℤ, (9 : ℚ) * 3 ^ (p - 3) = 1 + p * f := by
  have := Fact.mk hp
  have h3 : (3 : ZMod p) ≠ 0 := by
    intro h
    have : ((3 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := Nat.le_of_dvd (by norm_num) this
    omega
  have hz : (((3 : ℤ) ^ (p - 1) - 1 : ℤ) : ZMod p) = 0 := by
    push_cast; rw [ZMod.pow_card_sub_one_eq_one h3]; simp
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
  obtain ⟨f, hf⟩ := hz
  refine ⟨f, ?_⟩
  have e : (9 : ℚ) * 3 ^ (p - 3) = ((3 : ℤ) ^ (p - 1) : ℤ) := by
    push_cast
    rw [show p - 1 = 2 + (p - 3) by omega, pow_add]; norm_num
  rw [e, show ((3 : ℤ) ^ (p - 1) : ℤ) = 1 + p * f by linarith]
  push_cast; ring

theorem L4 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) :
    QCong (((∑ j ∈ Finset.Ico 1 p, w (2 * (j:ℤ) - p) * (j:ℤ)^(p-3) : ℤ)) : ℚ) (-2 * cp p) p 1 := by
  rw [qcong_iff]
  have hsplit : (((∑ j ∈ Finset.Ico 1 p, w (2 * (j:ℤ) - p) * (j:ℤ)^(p-3) : ℤ)) : ℚ) =
      3 * ∑ j ∈ (Finset.Ico 1 p).filter (fun j => 3 ∣ j + p), ((j : ℕ) : ℚ) ^ (p - 3) -
        ∑ j ∈ Finset.Ico 1 p, ((j : ℕ) : ℚ) ^ (p - 3) := by
    push_cast
    rw [Finset.sum_filter, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [Finset.mem_Ico] at hj
    unfold w
    by_cases h1 : 3 ∣ j + p
    · have h2 : (3 : ℤ) ∣ 2 * (j : ℤ) - p := by omega
      rw [if_pos h2, if_pos h1]; push_cast; ring
    · have h2 : ¬ (3 : ℤ) ∣ 2 * (j : ℤ) - p := by omega
      rw [if_neg h2, if_neg h1]; push_cast; ring
  obtain ⟨G, e, he, hA, hG⟩ := class_part p hp hp3
  obtain ⟨u, hu, hU⟩ := full_part p hp hp3
  obtain ⟨f, hf⟩ := fermat3 p hp hp3
  set J : ℚ := (jacobiSym (p : ℤ) 3 : ℚ)
  set B : ℚ := (Polynomial.bernoulli (p - 2)).eval (1 / 3 : ℚ)
  have hJ : IsPInt J p := by simpa [J] using pint_int p hp (jacobiSym (p : ℤ) 3)
  have hB : IsPInt B p := by
    have h3 : IsPInt (1 / 3) p := by
      have := pint_frac p hp 1 3 (not_dvd_three p hp3); simpa using this
    simp only [B]
    rw [Polynomial.bernoulli, Polynomial.eval_finsetSum]
    refine pint_sum p hp _ _ (fun i hi => ?_)
    rw [Polynomial.eval_monomial]
    have hi' : i ≤ p - 2 := by rw [Finset.mem_range] at hi; omega
    refine pint_mul p hp (pint_mul p hp (bern_pint p hp hp3 i hi') ?_) (pint_pow p hp h3 _)
    have := pint_int p hp ((p - 2).choose i : ℤ)
    simpa using this
  have hne : ((p : ℚ) - 2) ≠ 0 := by
    intro h0
    have : (p : ℚ) = 2 := by linarith
    have : p = 2 := by exact_mod_cast this
    omega
  have hinv : IsPInt (1 / (3 * ((p : ℚ) - 2))) p := by
    have := pint_frac p hp 1 (3 * ((p : ℤ) - 2)) (by
      intro h2
      rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h2 with h | h
      · exact not_dvd_three p hp3 h
      · have : (p : ℤ) ∣ 2 := by
          have := dvd_sub (dvd_refl (p : ℤ)) h; simpa using this
        have := Int.le_of_dvd (by norm_num) this
        omega)
    simpa using this
  refine ⟨1 / (3 * ((p : ℚ) - 2)) * (e + f * (2 * J * B + p * e) + J * B) - u, ?_, ?_⟩
  · rw [sub_eq_add_neg]
    refine pint_add p hp (pint_mul p hp hinv ?_) (pint_neg p hp hu)
    refine pint_add p hp (pint_add p hp he (pint_mul p hp (pint_int p hp f) ?_))
      (pint_mul p hp hJ hB)
    exact pint_add p hp (pint_mul p hp (pint_mul p hp (by simpa using pint_int p hp 2) hJ) hB)
      (pint_mul p hp (by simpa using pint_int p hp (p : ℤ)) he)
  · rw [hsplit, hA, hU]
    have hcp : cp p = 1 / 6 * J * B := rfl
    rw [hcp]
    have hG' : G = (2 * J * B + p * e) / ((p : ℚ) - 2) := by
      field_simp; linarith [hG]
    have hz : (3 : ℚ) ^ (p - 3) = (1 + p * f) / 9 := by
      field_simp; linarith [hf]
    rw [hG', hz]
    field_simp
    ring

end L4sec

section L5sec

theorem ndvd_mul (p : ℕ) (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ a * b := by
  intro h
  rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
  · exact ha h
  · exact hb h

theorem ndvd_one (p : ℕ) (hp : p.Prime) : ¬ (p : ℤ) ∣ 1 := by
  intro h
  have := Int.eq_one_of_dvd_one (by positivity) h
  exact hp.one_lt.ne' (by exact_mod_cast this)

theorem c3_of_eq (p n : ℕ) (hp : p.Prime) {x y : ℤ} (h : x = y) : C3 p n x y :=
  ⟨0, 1, ndvd_one p hp, by rw [h]; ring⟩

theorem c3_add (p n : ℕ) (hp : p.Prime) {x y x' y' : ℤ} (h : C3 p n x y) (h' : C3 p n x' y') :
    C3 p n (x + x') (y + y') := by
  obtain ⟨u, v, hv, e⟩ := h
  obtain ⟨u', v', hv', e'⟩ := h'
  exact ⟨u * v' + u' * v, v * v', ndvd_mul p hp hv hv', by linear_combination v' * e + v * e'⟩

theorem c3_mul (p n : ℕ) (a : ℤ) {x y : ℤ} (h : C3 p n x y) : C3 p n (a * x) (a * y) := by
  obtain ⟨u, v, hv, e⟩ := h
  exact ⟨a * u, v, hv, by linear_combination a * e⟩

theorem c3_trans (p n : ℕ) (hp : p.Prime) {x y z : ℤ} (h : C3 p n x y) (h' : C3 p n y z) :
    C3 p n x z := by
  have := c3_add p n hp h h'
  obtain ⟨u, v, hv, e⟩ := this
  exact ⟨u, v, hv, by linear_combination e⟩

theorem c3_sq (p n : ℕ) {x y : ℤ} (h : C3 p n x y) : C3 p n (x ^ 2) (y ^ 2) := by
  obtain ⟨u, v, hv, e⟩ := h
  exact ⟨(x + y) * u, v, hv, by linear_combination (x + y) * e⟩

theorem c3_sum (p n : ℕ) (hp : p.Prime) {ι : Type*} (s : Finset ι) (f g : ι → ℤ)
    (h : ∀ i ∈ s, C3 p n (f i) (g i)) : C3 p n (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact c3_of_eq p n hp (by simp)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact c3_add p n hp (h a (Finset.mem_insert_self a s))
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

theorem split_sum (f : ℕ → ℤ) (p : ℕ) (hp : 0 < p) (n : ℕ) :
    ∑ k ∈ Finset.range (p * n + 1), f k =
      ∑ i ∈ Finset.range (n + 1), f (p * i) +
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico 1 p, f (p * i + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have e1 : p * (n + 1) + 1 = (p * n + 1) + p := by ring
    rw [e1, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => f (p * i)) (n + 1),
      Finset.sum_range_succ (fun i => ∑ j ∈ Finset.Ico 1 p, f (p * i + j)) n]
    have e2 : ∑ x ∈ Finset.range p, f (p * n + 1 + x) =
        ∑ j ∈ Finset.Ico 1 p, f (p * n + j) + f (p * (n + 1)) := by
      obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
      rw [Finset.sum_range_succ, Finset.sum_Ico_eq_sum_range]
      have h4 : (q + 1) * n + 1 + q = (q + 1) * (n + 1) := by ring
      rw [h4, show q + 1 - 1 = q by lia]
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      congr 1; ring
    rw [e2]; ring


theorem three_ndvd (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) : ¬ (3 : ℤ) ∣ (p : ℤ) := by
  intro h
  have h' : (3 : ℕ) ∣ p := by exact_mod_cast h
  rcases (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).1 h' with h''
  lia

theorem neg_one_pow_pn (p n : ℕ) (hp : p.Prime) (hp3 : 3 < p) : ((-1 : ℤ)) ^ (p * n) = (-1) ^ n := by
  have hodd : Odd p := hp.odd_of_ne_two (by lia)
  rw [pow_mul, hodd.neg_one_pow]

theorem H1_of
    (hL1 : ∀ n : ℕ, ∀ q s : ℤ, ¬ (3:ℤ) ∣ q →
      ∑ i ∈ Finset.range (n + 1), ((n.choose i : ℕ) : ℤ) ^ 2 * w (q * (2 * (i:ℤ) - n) + s)
        = (-1) ^ n * (T n : ℤ) * w s)
    (hL2 : ∀ p : ℕ, p.Prime → 3 < p → ∀ n i : ℕ, 1 ≤ n → i ≤ n →
      C3 p n (((p * n).choose (p * i) : ℕ) : ℤ) ((n.choose i : ℕ) : ℤ))
    (hL3 : ∀ p : ℕ, p.Prime → 3 < p → ∀ n k : ℕ, 1 ≤ n → 1 ≤ k → k ≤ p * n → ¬ p ∣ k →
      C3 p n ((((p * n).choose k : ℕ) : ℤ) ^ 2)
        ((p : ℤ) ^ 2 * (n : ℤ) ^ 2 * ((((n - 1).choose ((k - 1) / p)) : ℕ) : ℤ) ^ 2 * (k : ℤ) ^ (p - 3)))
    (hL4 : ∀ p : ℕ, p.Prime → 3 < p →
      QCong (((∑ j ∈ Finset.Ico 1 p, w (2 * (j:ℤ) - p) * (j:ℤ) ^ (p - 3) : ℤ)) : ℚ) (-2 * cp p) p 1) :
    ∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      QCong (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) ((T (n - 1) : ℚ) * cp p) p 1 := by
  intro p hp hp3 n hn
  set S : ℤ := ∑ j ∈ Finset.Ico 1 p, w (2 * (j:ℤ) - p) * (j:ℤ) ^ (p - 3) with hS
  have h3p := three_ndvd p hp hp3
  have hw0 : w 0 = 2 := by simp [w]
  have hA := hL1 (p * n) 1 0 (by norm_num)
  rw [split_sum _ p hp.pos n] at hA
  have hfirst : C3 p n (∑ i ∈ Finset.range (n + 1), (((p * n).choose (p * i) : ℕ) : ℤ) ^ 2 *
        w (1 * (2 * ((p * i : ℕ) : ℤ) - ((p * n : ℕ) : ℤ)) + 0))
      ((-1) ^ n * (T n : ℤ) * 2) := by
    rw [show ((-1:ℤ)^n * T n * 2) = (-1)^n * T n * w 0 by rw [hw0], ← hL1 n p 0 h3p]
    apply c3_sum p n hp
    intro i hi
    have e : (1 * (2 * ((p * i : ℕ) : ℤ) - ((p * n : ℕ) : ℤ)) + 0) = (p : ℤ) * (2 * (i : ℤ) - n) + 0 := by
      push_cast; ring
    rw [e, mul_comm _ (w _), mul_comm _ (w _)]
    exact c3_mul p n _ (c3_sq p n (hL2 p hp hp3 n i hn (by simpa [Nat.lt_succ_iff] using hi)))
  have hsecond : C3 p n (∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico 1 p,
        (((p * n).choose (p * i + j) : ℕ) : ℤ) ^ 2 *
          w (1 * (2 * ((p * i + j : ℕ) : ℤ) - ((p * n : ℕ) : ℤ)) + 0))
      ((p : ℤ) ^ 2 * (n : ℤ) ^ 2 * ((-1) ^ (n - 1) * (T (n - 1) : ℤ)) * S) := by
    have target : (p : ℤ) ^ 2 * (n : ℤ) ^ 2 * ((-1) ^ (n - 1) * (T (n - 1) : ℤ)) * S =
        ∑ i ∈ Finset.range n, ∑ j ∈ Finset.Ico 1 p,
          (p : ℤ) ^ 2 * (n : ℤ) ^ 2 * (((n - 1).choose i : ℕ) : ℤ) ^ 2 * (j : ℤ) ^ (p - 3) *
            w ((p : ℤ) * (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - p)) := by
      rw [Finset.sum_comm, hS, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have := hL1 (n - 1) p (2 * (j : ℤ) - p) h3p
      rw [show n - 1 + 1 = n by lia] at this
      have h2 : ∑ i ∈ Finset.range n,
          (p : ℤ) ^ 2 * (n : ℤ) ^ 2 * (((n - 1).choose i : ℕ) : ℤ) ^ 2 * (j : ℤ) ^ (p - 3) *
            w ((p : ℤ) * (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - p)) =
          ((p : ℤ) ^ 2 * (n : ℤ) ^ 2 * (j : ℤ) ^ (p - 3)) *
          ∑ i ∈ Finset.range n, (((n - 1).choose i : ℕ) : ℤ) ^ 2 *
            w ((p : ℤ) * (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - p)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        ring
      rw [h2, this]
      ring
    rw [target]
    apply c3_sum p n hp
    intro i hi
    apply c3_sum p n hp
    intro j hj
    rw [Finset.mem_range] at hi
    rw [Finset.mem_Ico] at hj
    have hk3 := hL3 p hp hp3 n (p * i + j) hn (by lia) (by nlinarith) (by
      intro h
      have : p ∣ j := (Nat.dvd_add_right (dvd_mul_right p i)).1 h
      exact absurd (Nat.le_of_dvd (by lia) this) (by lia))
    have hq : (p * i + j - 1) / p = i := by
      rw [show p * i + j - 1 = (j - 1) + p * i by lia, Nat.add_mul_div_left _ _ hp.pos,
        Nat.div_eq_of_lt (by lia)]; simp
    rw [hq] at hk3
    have ew : (1 * (2 * ((p * i + j : ℕ) : ℤ) - ((p * n : ℕ) : ℤ)) + 0) =
        (p : ℤ) * (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - p) := by
      push_cast [show 1 ≤ n from hn]; ring
    rw [ew, mul_comm _ (w _)]
    have hk4 := c3_mul p n (w ((p : ℤ) * (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - p))) hk3
    refine c3_trans p n hp hk4 ?_
    obtain ⟨t, ht⟩ : ((p * i : ℕ) : ℤ) ∣ ((p * i + j : ℕ) : ℤ) ^ (p - 3) - (j : ℤ) ^ (p - 3) := by
      have := sub_dvd_pow_sub_pow ((p * i + j : ℕ) : ℤ) (j : ℤ) (p - 3)
      push_cast at this ⊢
      simpa using this
    generalize w ((p : ℤ) * (2 * (i : ℤ) - ((n - 1 : ℕ) : ℤ)) + (2 * (j : ℤ) - p)) = W
    generalize (((n - 1).choose i : ℕ) : ℤ) = Cc
    refine ⟨W * Cc ^ 2 * i * t, 1, ndvd_one p hp, ?_⟩
    push_cast at ht ⊢
    linear_combination (W * (p : ℤ) ^ 2 * (n : ℤ) ^ 2 * Cc ^ 2) * ht
  have htot := c3_add p n hp hfirst hsecond
  rw [hA, neg_one_pow_pn p n hp hp3, hw0] at htot
  obtain ⟨u, v, hv, e⟩ := htot
  obtain ⟨u', v', hv', e'⟩ := hL4 p hp hp3
  rw [← hS] at e'
  have hsgn : ((-1 : ℤ)) ^ n * (-1) ^ (n - 1) = -1 := by
    rw [← pow_add, show n + (n - 1) = 2 * (n - 1) + 1 by lia, pow_succ, pow_mul]; simp
  have hsq : ((-1 : ℤ)) ^ n * (-1) ^ n = 1 := by rw [← mul_pow]; simp
  have e2 : v * (2 * (T (p * n) : ℤ) - 2 * T n + (p : ℤ) ^ 2 * n ^ 2 * T (n - 1) * S) =
      (p : ℤ) ^ 3 * n ^ 2 * ((-1) ^ n * u) := by
    linear_combination (-1 : ℤ) ^ n * e - (v * 2 * (T (p * n) : ℤ) - v * 2 * T n) * hsq
      + v * (p : ℤ) ^ 2 * n ^ 2 * T (n - 1) * S * hsgn
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by lia)
  have hvq : (v : ℚ) ≠ 0 := by
    rintro h; exact hv (by simp [Int.cast_eq_zero.1 h])
  have hvq' : (v' : ℚ) ≠ 0 := by
    rintro h; exact hv' (by simp [Int.cast_eq_zero.1 h])
  have hp2 : ¬ (p : ℤ) ∣ 2 := by
    intro h
    have := Int.le_of_dvd (by norm_num) h
    lia
  refine ⟨(-1) ^ n * u * v' - (T (n - 1) : ℤ) * u' * v, 2 * v * v',
    ndvd_mul p hp (ndvd_mul p hp hp2 hv) hv', ?_⟩
  have e2q : (v : ℚ) * (2 * (T (p * n) : ℚ) - 2 * T n + (p : ℚ) ^ 2 * n ^ 2 * T (n - 1) * S) =
      (p : ℚ) ^ 3 * n ^ 2 * ((-1) ^ n * u) := by exact_mod_cast e2
  rw [pow_one] at e'
  have e'm : (S : ℚ) * v' + 2 * cp p * v' = p * u' := by
    field_simp at e'; linear_combination e'
  have key : (((T (p * n) : ℚ) - T n)) * (2 * v * v') =
      ((T (n - 1) : ℚ) * cp p * (2 * v * v') + p * (((-1) ^ n * u * v' - (T (n - 1) : ℤ) * u' * v : ℤ) : ℚ)) *
        ((p : ℚ) * n) ^ 2 := by
    push_cast
    linear_combination (v' : ℚ) * e2q - (v : ℚ) * (p : ℚ) ^ 2 * n ^ 2 * (T (n - 1) : ℚ) * e'm
  have h2 : (2 : ℚ) * v * v' ≠ 0 := by positivity
  have hpn : ((p : ℚ) * n) ^ 2 ≠ 0 := by positivity
  have hU : (((T (p * n) : ℚ) - T n)) = ((T (n - 1) : ℚ) * cp p + p *
      (((-1) ^ n * u * v' - (T (n - 1) : ℤ) * u' * v : ℤ) : ℚ) / (2 * v * v')) * ((p : ℚ) * n) ^ 2 := by
    rw [← mul_div_cancel_right₀ ((T (p * n) : ℚ) - T n) h2, key]
    field_simp
  rw [hU, mul_div_cancel_right₀ _ hpn, pow_one]
  push_cast
  ring
  

end L5sec

section L2sec

open Finset


def G (p : ℕ) (x : ℤ) : ℤ := ∏ r ∈ Ico 1 p, ((p : ℤ) * x + r)


def F (p m : ℕ) : ℤ := ∏ t ∈ range m, G p t

def fact_add (a q : ℕ) : ((a + q).factorial : ℤ) = a.factorial * ∏ i ∈ range q, ((a : ℤ) + i + 1) := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← add_assoc, Nat.factorial_succ, prod_range_succ]
    push_cast
    rw [ih]; ring

def block (p m : ℕ) (hp : 1 ≤ p) :
    ∏ i ∈ range p, (((p * m : ℕ) : ℤ) + i + 1) = G p m * ((p : ℤ) * (m + 1)) := by
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 1 := ⟨p - 1, by lia⟩
  rw [prod_range_succ, G, prod_Ico_eq_prod_range]
  simp only [Nat.add_sub_cancel]
  congr 1
  · apply prod_congr rfl; intro i _; push_cast; ring

def fact_eq (p m : ℕ) (hp : 1 ≤ p) :
    (((p * m).factorial : ℕ) : ℤ) = (p : ℤ) ^ m * m.factorial * F p m := by
  induction m with
  | zero => simp [F]
  | succ m ih =>
    have : p * (m + 1) = p * m + p := by ring
    rw [this, fact_add, ih, block p m hp, F, F, prod_range_succ, Nat.factorial_succ]
    push_cast; ring

def choose_F (p n k : ℕ) (hp : 1 ≤ p) (hk : k ≤ n) :
    (((p * n).choose (p * k) : ℕ) : ℤ) * F p k * F p (n - k) = ((n.choose k : ℕ) : ℤ) * F p n := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show p * k ≤ p * n from Nat.mul_le_mul_left p hk)
  have h2 := Nat.choose_mul_factorial_mul_factorial hk
  have e : p * n - p * k = p * (n - k) := by rw [Nat.mul_sub]
  rw [e] at h1
  have h1z : ((((p * n).choose (p * k) * (p * k).factorial * (p * (n - k)).factorial : ℕ)) : ℤ)
      = (((p * n).factorial : ℕ) : ℤ) := by rw [h1]
  have h2z : (((n.choose k * k.factorial * (n - k).factorial : ℕ)) : ℤ) = ((n.factorial : ℕ) : ℤ) := by
    rw [h2]
  push_cast at h1z h2z
  rw [fact_eq p _ hp, fact_eq p _ hp, fact_eq p _ hp] at h1z
  rw [← h2z] at h1z
  have hpk : (p : ℤ) ^ n = (p : ℤ) ^ k * (p : ℤ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk]
  rw [hpk] at h1z
  have hne : ((p : ℤ) ^ k * (p : ℤ) ^ (n - k) * (k.factorial : ℤ) * ((n - k).factorial : ℤ)) ≠ 0 := by
    have : (p : ℤ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by lia)
    positivity
  apply mul_left_cancel₀ hne
  linear_combination h1z

def G_symm (p : ℕ) (hp : Odd p) (x : ℤ) : G p (-1 - x) = G p x := by
  unfold G
  rw [show ∏ r ∈ Ico 1 p, ((p:ℤ) * (-1 - x) + r)
      = ∏ r ∈ Ico 1 p, ((-1) * ((p:ℤ) * x + ((p - r : ℕ) : ℤ))) from
      prod_congr rfl (fun r hr => by
        simp only [mem_Ico] at hr
        push_cast [Nat.cast_sub hr.2.le]; ring)]
  rw [prod_mul_distrib, prod_const, Nat.card_Ico]
  obtain ⟨c, hc⟩ := hp
  rw [show p - 1 = 2 * c by lia, pow_mul]
  norm_num
  apply prod_nbij' (fun r => p - r) (fun r => p - r)
  · intro r hr; simp only [mem_Ico] at hr ⊢; lia
  · intro r hr; simp only [mem_Ico] at hr ⊢; lia
  · intro r hr; simp only [mem_Ico] at hr; lia
  · intro r hr; simp only [mem_Ico] at hr; lia
  · intro r hr; rfl


def prod_sub_prod (f g : ℕ → ℤ) (k : ℕ) :
    ∏ t ∈ range k, f t - ∏ t ∈ range k, g t =
      ∑ t ∈ range k, (∏ s ∈ range t, f s) * (f t - g t) * ∏ s ∈ Ico (t + 1) k, g s := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [prod_range_succ, prod_range_succ, sum_range_succ]
    have hI : ∀ t ∈ range k, ∏ s ∈ Ico (t + 1) (k + 1), g s = (∏ s ∈ Ico (t + 1) k, g s) * g k := by
      intro t ht
      rw [prod_Ico_succ_top (by simp at ht; lia)]
    rw [sum_congr rfl (fun t ht => by rw [hI t ht]), Ico_self, prod_empty]
    have : ∑ t ∈ range k, (∏ s ∈ range t, f s) * (f t - g t) * ((∏ s ∈ Ico (t + 1) k, g s) * g k)
        = (∑ t ∈ range k, (∏ s ∈ range t, f s) * (f t - g t) * ∏ s ∈ Ico (t + 1) k, g s) * g k := by
      rw [sum_mul]; apply sum_congr rfl; intro t _; ring
    rw [this, ← ih]; ring



section KBsec
open Polynomial
def D (p : ℕ) (y : ℤ) : ℤ := ∑ r ∈ Finset.Ico 1 p, ∏ r' ∈ (Finset.Ico 1 p).erase r, ((p:ℤ) * y + r')

noncomputable def PP (p : ℕ) : ℤ[X] := ∏ r ∈ Ico 1 p, (X + C (r : ℤ))

def G_eval (p : ℕ) (x : ℤ) : G p x = (PP p).eval ((p : ℤ) * x) := by
  simp [G, PP, eval_prod]

def D_eval (p : ℕ) (y : ℤ) : D p y = (derivative (PP p)).eval ((p : ℤ) * y) := by
  classical
  rw [PP, derivative_prod_finset]
  simp [D, eval_finsetSum, eval_prod]

def PP_map (p : ℕ) [hp : Fact p.Prime] :
    (PP p).map (Int.castRingHom (ZMod p)) = X ^ (p - 1) - 1 := by
  classical
  have hp1 := hp.out.one_lt
  have hmon : ((PP p).map (Int.castRingHom (ZMod p))).Monic := by
    rw [PP, Polynomial.map_prod]
    exact monic_prod_of_monic _ _ (fun r _ => by simpa using monic_X_add_C ((r : ℤ) : ZMod p))
  have hdeg : ((PP p).map (Int.castRingHom (ZMod p))).natDegree = p - 1 := by
    rw [PP, Polynomial.map_prod, natDegree_prod_of_monic]
    · rw [sum_congr rfl (fun r _ => show ((X + C ((r:ℤ))).map (Int.castRingHom (ZMod p))).natDegree = 1 by
        rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C]; exact natDegree_X_add_C _)]
      simp
    · intro r _; simpa using monic_X_add_C ((r : ℤ) : ZMod p)
  have hg : (X ^ (p - 1) - 1 : (ZMod p)[X]).Monic := by
    simpa using monic_X_pow_sub_C (1 : ZMod p) (show p - 1 ≠ 0 by lia)
  have hgdeg : (X ^ (p - 1) - 1 : (ZMod p)[X]).natDegree = p - 1 := by
    simpa using natDegree_X_pow_sub_C (n := p - 1) (r := (1 : ZMod p))
  apply eq_of_degree_sub_lt_of_eval_finset_eq (univ.erase 0)
  · have h1 : ((PP p).map (Int.castRingHom (ZMod p)) - (X ^ (p - 1) - 1)).degree <
        ((PP p).map (Int.castRingHom (ZMod p))).degree := by
      apply degree_sub_lt_left
      · rw [degree_eq_natDegree hmon.ne_zero, degree_eq_natDegree hg.ne_zero, hdeg, hgdeg]
      · exact hmon.ne_zero
      · rw [hmon.leadingCoeff, hg.leadingCoeff]
    rw [degree_eq_natDegree hmon.ne_zero, hdeg] at h1
    rw [card_erase_of_mem (mem_univ _), card_univ, ZMod.card]
    exact h1
  · intro a ha
    have ha0 : a ≠ 0 := by simpa using ha
    rw [eval_sub, eval_pow, eval_X, eval_one, ZMod.pow_card_sub_one_eq_one ha0, sub_self]
    rw [PP, Polynomial.map_prod, eval_prod]
    have hv : 0 < a.val := by
      rcases Nat.eq_zero_or_pos a.val with h | h
      · exact absurd ((ZMod.val_eq_zero a).1 h) ha0
      · exact h
    have hvl : a.val < p := ZMod.val_lt a
    apply prod_eq_zero (i := p - a.val)
    · simp only [mem_Ico]; lia
    · rw [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, eval_add, eval_X, eval_C]
      simp only [eq_intCast, Int.cast_natCast]
      rw [Nat.cast_sub hvl.le, ZMod.natCast_self, ZMod.natCast_zmod_val]; ring

def PP_coeff_dvd (p : ℕ) [hp : Fact p.Prime] (i : ℕ) (hi0 : i ≠ 0) (hi : i < p - 1) :
    (p : ℤ) ∣ (PP p).coeff i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  have := congrArg (fun f => Polynomial.coeff f i) (PP_map p)
  simp only [coeff_map, eq_intCast] at this
  rw [this]
  simp [coeff_X_pow, coeff_one, hi0, show i ≠ p - 1 by lia]

theorem KB2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (y : ℤ) : (p:ℤ) ∣ D p y := by
  have := Fact.mk hp
  rw [D_eval]
  have h1 := sub_dvd_eval_sub ((p : ℤ) * y) 0 (derivative (PP p))
  rw [sub_zero] at h1
  have h2 : (p : ℤ) ∣ (derivative (PP p)).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative]
    exact Dvd.dvd.mul_right (PP_coeff_dvd p 1 (by lia) (by lia)) _
  have := dvd_add (dvd_trans (dvd_mul_right (p : ℤ) y) h1) h2
  simpa using this

theorem KB (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) (y : ℤ) :
    ∃ Z : ℤ, G p (n + y) - G p y = p * n * D p y + (p:ℤ)^3 * (n:ℤ)^2 * Z := by
  have := Fact.mk hp
  set Q : ℤ[X] := (PP p).comp (C (p : ℤ) * X) with hQ
  have hQc : ∀ i, Q.coeff i = (PP p).coeff i * (p : ℤ) ^ i := fun i => by
    rw [hQ, comp_C_mul_X_coeff]
  have hdiv : C ((p : ℤ) ^ 3) ∣ Q - C (Q.coeff 0) - C (Q.coeff 1) * X := by
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i by lia) with h | h | h | h
    · subst h; simp only [coeff_sub, coeff_C, coeff_C_mul_X]; simp
    · subst h; simp only [coeff_sub, coeff_C, coeff_C_mul_X]; simp
    · subst h
      simp only [coeff_sub, coeff_C, coeff_C_mul_X, if_neg (show (2:ℕ) ≠ 0 by lia),
        if_neg (show (2:ℕ) ≠ 1 by lia), sub_zero, hQc]
      obtain ⟨e, he⟩ := PP_coeff_dvd p 2 (by lia) (by lia)
      rw [he]; exact ⟨e, by ring⟩
    · simp only [coeff_sub, coeff_C, coeff_C_mul_X, if_neg (show i ≠ 0 by lia),
        if_neg (show i ≠ 1 by lia), sub_zero, hQc]
      exact Dvd.dvd.mul_left (pow_dvd_pow _ h) _
  obtain ⟨U, hU⟩ := hdiv
  have hQU : Q = C (Q.coeff 0) + C (Q.coeff 1) * X + C ((p : ℤ) ^ 3) * U := by
    rw [← hU]; ring
  obtain ⟨k, hk⟩ := binomExpansion U y (n : ℤ)
  refine ⟨k, ?_⟩
  have hG : ∀ x, G p x = Q.eval x := fun x => by
    rw [G_eval, hQ, eval_comp]; simp
  have hD : (p : ℤ) * D p y = (derivative Q).eval y := by
    rw [D_eval, hQ, derivative_comp]; simp
  have hDQ : (derivative Q).eval y = Q.coeff 1 + (p : ℤ) ^ 3 * (derivative U).eval y := by
    conv_lhs => rw [hQU]
    simp only [derivative_add, derivative_mul, derivative_C, derivative_X, eval_add, eval_mul,
      eval_C, eval_X, eval_zero, zero_mul, zero_add, mul_one]
  rw [hG, hG, show (n : ℤ) + y = y + n by ring, mul_assoc, mul_comm (n : ℤ), ← mul_assoc, hD, hDQ]
  conv_lhs => rw [hQU]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  rw [hk]; ring

end KBsec

section KAsec
theorem nd_lin (p : ℕ) (hp : p.Prime) (m : ℤ) (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) :
    ¬ (p : ℤ) ∣ (p : ℤ) * m + r := by
  intro h
  have : (p : ℤ) ∣ (r : ℤ) := by
    have := dvd_sub h (dvd_mul_right (p : ℤ) m); simpa using this
  have := Int.le_of_dvd (by omega) this
  omega


theorem term (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (m c : ℤ) (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) :
    ∃ w : ℚ, IsPInt w p ∧
      1 / (((p : ℚ) * m + r) * ((p : ℚ) * c + r)) = (r : ℚ) ^ (p - 3) + p * w := by
  haveI := Fact.mk hp
  have ha := nd_lin p hp m r hr1 hrp
  have hb := nd_lin p hp c r hr1 hrp
  have hab : ¬ (p : ℤ) ∣ ((p : ℤ) * m + r) * ((p : ℤ) * c + r) := by
    intro h
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd h with h | h
    · exact ha h
    · exact hb h
  have hd : (p : ℤ) ∣ 1 - ((p : ℤ) * m + r) * ((p : ℤ) * c + r) * (r : ℤ) ^ (p - 3) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [ZMod.natCast_self, zero_mul, zero_add]
    have hr0 : (r : ZMod p) ≠ 0 := by
      intro h0
      rw [ZMod.natCast_eq_zero_iff] at h0
      have := Nat.le_of_dvd (by omega) h0
      omega
    have hf := ZMod.pow_card_sub_one_eq_one hr0
    have : (r : ZMod p) * r * r ^ (p - 3) = r ^ (p - 1) := by
      rw [← pow_two, ← pow_add]; congr 1; omega
    rw [this, hf]; ring
  obtain ⟨q, hq⟩ := hd
  refine ⟨(q : ℚ) / (((p : ℤ) * m + r) * ((p : ℤ) * c + r) : ℤ), pint_frac p hp q _ hab, ?_⟩
  have hne : ((((p : ℤ) * m + r) * ((p : ℤ) * c + r) : ℤ) : ℚ) ≠ 0 := by
    intro h0
    apply hab
    have : ((p : ℤ) * m + r) * ((p : ℤ) * c + r) = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have hq' : ((1 - ((p : ℤ) * m + r) * ((p : ℤ) * c + r) * (r : ℤ) ^ (p - 3) : ℤ) : ℚ) = ((p * q : ℤ) : ℚ) := by
    rw [hq]
  push_cast at hq' hne ⊢
  set X : ℚ := ((p : ℚ) * m + r) * ((p : ℚ) * c + r) with hX
  rw [show (r : ℚ) ^ (p - 3) + p * (q / X) = ((r : ℚ) ^ (p - 3) * X + p * q) / X by
    rw [add_div, mul_div_assoc, div_self hne, mul_one, mul_div_assoc]]
  congr 1
  linear_combination hq'


theorem paired_sum (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (k : ℕ) :
    ∃ W : ℚ, IsPInt W p ∧
      ∑ t ∈ range k, ∑ r ∈ Ico 1 p,
        1 / (((p : ℚ) * (-1 - t) + r) * ((p : ℚ) * ((k : ℚ) - 1 - t) + r)) = p * W := by
  have hterm : ∀ t ∈ range k, ∀ r ∈ Ico 1 p, ∃ w : ℚ, IsPInt w p ∧
      1 / (((p : ℚ) * (-1 - t) + r) * ((p : ℚ) * ((k : ℚ) - 1 - t) + r)) = (r : ℚ) ^ (p - 3) + p * w := by
    intro t _ r hr
    simp only [mem_Ico] at hr
    obtain ⟨w, hw, e⟩ := term p hp hp3 (-1 - t) ((k : ℤ) - 1 - t) r hr.1 hr.2
    exact ⟨w, hw, by push_cast at e; exact e⟩
  choose! wf hwf ewf using hterm
  obtain ⟨u, hu, eu⟩ := full_part p hp hp3
  refine ⟨k * u + ∑ t ∈ range k, ∑ r ∈ Ico 1 p, wf t r, ?_, ?_⟩
  · apply pint_add p hp (pint_mul p hp (by simpa using pint_int p hp k) hu)
    apply pint_sum p hp; intro t ht
    apply pint_sum p hp; intro r hr
    exact hwf t ht r hr
  · rw [sum_congr rfl (fun t ht => sum_congr rfl (fun r hr => ewf t ht r hr))]
    simp only [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, eu]
    rw [mul_add, mul_sum]
    congr 1
    · ring
    · apply sum_congr rfl; intro t _; rw [mul_sum]

theorem nz_a (p : ℕ) (hp : p.Prime) (m : ℤ) (r : ℕ) (hr1 : 1 ≤ r) (hrp : r < p) :
    ((p : ℚ) * m + r) ≠ 0 := by
  intro h
  apply nd_lin p hp m r hr1 hrp
  have : (p : ℤ) * m + r = 0 := by exact_mod_cast h
  rw [this]; exact dvd_zero _


theorem gen_wolst (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (k : ℕ) :
    ∃ W : ℚ, IsPInt W p ∧
      ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * (-1 - t) + r) = (p : ℚ) ^ 2 * k * W := by
  obtain ⟨W, hW, eW⟩ := paired_sum p hp hp3 k
  have H1 : ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * (-1 - t) + r)
      = - ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * t + r) := by
    rw [← sum_neg_distrib]
    apply sum_congr rfl; intro t _
    rw [← sum_neg_distrib]
    apply sum_nbij' (fun r => p - r) (fun r => p - r)
    · intro r hr; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hr ⊢; omega
    · intro r hr; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hr ⊢; omega
    · intro r hr; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hr; omega
    · intro r hr; simp only [mem_Ico, coe_Ico, Set.mem_Ico] at hr; omega
    · intro r hr
      simp only [mem_Ico] at hr
      rw [Nat.cast_sub hr.2.le,
        show (p : ℚ) * t + ((p : ℚ) - r) = -((p : ℚ) * (-1 - t) + r) by ring]
      rw [one_div_neg_eq_neg_one_div, neg_neg]
  have H2 : ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * ((k : ℚ) - 1 - t) + r)
      = ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * t + r) := by
    rw [← sum_range_reflect]
    apply sum_congr rfl; intro t ht
    simp only [mem_range] at ht
    apply sum_congr rfl; intro r _
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
    push_cast; ring_nf
  have Hpair : ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * (-1 - t) + r)
      - ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * ((k : ℚ) - 1 - t) + r)
      = (p : ℚ) * k * ∑ t ∈ range k, ∑ r ∈ Ico 1 p,
        1 / (((p : ℚ) * (-1 - t) + r) * ((p : ℚ) * ((k : ℚ) - 1 - t) + r)) := by
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl; intro t ht
    simp only [mem_range] at ht
    rw [← sum_sub_distrib, mul_sum]
    apply sum_congr rfl; intro r hr
    simp only [mem_Ico] at hr
    have h1 := nz_a p hp (-1 - t) r hr.1 hr.2
    have h2 := nz_a p hp ((k : ℤ) - 1 - t) r hr.1 hr.2
    push_cast at h1 h2
    field_simp
    ring
  have H1' : ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * t + r)
      = - ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * (-1 - t) + r) := by rw [H1]; ring
  rw [H2, H1', eW] at Hpair
  have hhalf : IsPInt (1 / 2 : ℚ) p := by
    have := pint_frac p hp 1 2 (by
      intro h2
      have := Int.le_of_dvd (by norm_num) h2
      have := hp.two_le
      omega)
    simpa using this
  refine ⟨W * (1 / 2), pint_mul p hp hW hhalf, ?_⟩
  linear_combination (1 / 2 : ℚ) * Hpair

theorem nd_G (p : ℕ) (hp : p.Prime) (s : ℤ) : ¬ (p : ℤ) ∣ G p s := by
  unfold G
  intro h
  obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff (Nat.prime_iff_prime_int.mp hp) _).1 h
  simp only [mem_Ico] at hr
  exact nd_lin p hp s r hr.1 hr.2 hd

theorem G_ne (p : ℕ) (hp : p.Prime) (s : ℤ) : (G p s : ℚ) ≠ 0 := by
  intro h
  apply nd_G p hp s
  have : G p s = 0 := by exact_mod_cast h
  rw [this]; exact dvd_zero _


theorem D_eq (p : ℕ) (hp : p.Prime) (y : ℤ) :
    (D p y : ℚ) = (G p y : ℚ) * ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * y + r) := by
  unfold D G
  push_cast
  rw [mul_sum]
  apply sum_congr rfl; intro r hr
  have hr' := hr
  simp only [mem_Ico] at hr'
  have hne := nz_a p hp y r hr'.1 hr'.2
  rw [← mul_prod_erase _ _ hr]
  field_simp

theorem KA (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (k : ℕ) : ∃ u v : ℤ, ¬ (p:ℤ) ∣ v ∧
    v * (∑ t ∈ Finset.range k, D p (-1 - t) * ∏ s ∈ (Finset.range k).erase t, G p s)
      = (p:ℤ)^2 * k * u := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨W, ⟨U, V, hV, hWe⟩, eW⟩ := gen_wolst p hp hp3 k
  set B : ℤ := ∏ s ∈ range k, G p s with hB
  refine ⟨B * U, V, hV, ?_⟩
  have key : ((∑ t ∈ Finset.range k, D p (-1 - t) * ∏ s ∈ (Finset.range k).erase t, G p s : ℤ) : ℚ)
      = (B : ℚ) * ∑ t ∈ range k, ∑ r ∈ Ico 1 p, 1 / ((p : ℚ) * (-1 - t) + r) := by
    push_cast
    rw [mul_sum]
    apply sum_congr rfl; intro t ht
    have hDt := D_eq p hp (-1 - t)
    rw [G_symm p hodd] at hDt
    push_cast at hDt
    rw [hDt, hB]
    push_cast
    rw [← mul_prod_erase _ _ ht]
    ring
  have hVne : (V : ℚ) ≠ 0 := by
    intro h0; apply hV
    have : V = 0 := by exact_mod_cast h0
    rw [this]; exact dvd_zero _
  have : ((V * (∑ t ∈ Finset.range k, D p (-1 - t) * ∏ s ∈ (Finset.range k).erase t, G p s) : ℤ) : ℚ)
      = (((p:ℤ)^2 * k * (B * U) : ℤ) : ℚ) := by
    rw [Int.cast_mul, key, eW, hWe]
    push_cast
    field_simp
  exact_mod_cast this

end KAsec

def ndvd_mul' (p : ℕ) (hp : p.Prime) {a b : ℤ} (ha : ¬ (p : ℤ) ∣ a) (hb : ¬ (p : ℤ) ∣ b) :
    ¬ (p : ℤ) ∣ a * b := by
  intro h
  rcases (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).dvd_or_dvd h with h | h
  · exact ha h
  · exact hb h

def G_unit (p : ℕ) (hp : p.Prime) (s : ℤ) : ¬ (p : ℤ) ∣ G p s := by
  intro h
  have hpz : Prime (p : ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hp)
  obtain ⟨r, hr, hd⟩ := (Prime.dvd_finsetProd_iff hpz _).1 h
  simp only [mem_Ico] at hr
  have : (p : ℤ) ∣ (r : ℤ) := by
    have := dvd_sub hd (dvd_mul_right (p : ℤ) s)
    simpa using this
  have := Int.le_of_dvd (by exact_mod_cast (show 0 < r by lia)) this
  have : p ≤ r := by exact_mod_cast this
  lia

def F_unit (p : ℕ) (hp : p.Prime) (m : ℕ) : ¬ (p : ℤ) ∣ F p m := by
  induction m with
  | zero =>
    simp only [F, prod_range_zero]
    exact fun h => hp.one_lt.ne' (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h)
  | succ m ih =>
    rw [F, prod_range_succ]
    exact ndvd_mul' p hp ih (G_unit p hp _)

def F_split (p n k : ℕ) (hk : k ≤ n) :
    F p n = F p (n - k) * ∏ t ∈ range k, G p ((n : ℤ) + (-1 - t)) := by
  have : n = (n - k) + k := by lia
  conv_lhs => rw [this, F, prod_range_add]
  rw [F]
  congr 1
  rw [← prod_range_reflect]
  apply prod_congr rfl
  intro t ht
  simp only [mem_range] at ht
  congr 1
  have h1 : ((k - 1 - t : ℕ) : ℤ) = (k : ℤ) - 1 - t := by lia
  have h2 : ((n - k : ℕ) : ℤ) = (n : ℤ) - k := by lia
  push_cast [h1, h2]
  ring


def G_diff2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) (y : ℤ) :
    ∃ Z : ℤ, G p (n + y) - G p y = (p:ℤ)^2 * n * Z := by
  obtain ⟨Z, hZ⟩ := KB p hp hp3 n y
  obtain ⟨c, hc⟩ := KB2 p hp hp3 y
  exact ⟨c + p * n * Z, by rw [hZ, hc]; ring⟩

def prod_diff2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n : ℕ) (t : ℕ) :
    ∃ Z : ℤ, ∏ s ∈ range t, G p ((n : ℤ) + (-1 - s)) = ∏ s ∈ range t, G p s + (p:ℤ)^2 * n * Z := by
  have h := prod_sub_prod (fun s => G p ((n : ℤ) + (-1 - s))) (fun s => G p s) t
  have : ∀ s ∈ range t, ∃ Z : ℤ, G p ((n : ℤ) + (-1 - s)) - G p s = (p:ℤ)^2 * n * Z := by
    intro s _
    obtain ⟨Z, hZ⟩ := G_diff2 p hp hp3 n (-1 - s)
    exact ⟨Z, by rw [← hZ, G_symm p (hp.odd_of_ne_two (by lia)) (s : ℤ)]⟩
  choose Z hZ using this
  refine ⟨∑ s ∈ (range t).attach, (∏ s' ∈ range s.1, G p ((n : ℤ) + (-1 - s'))) * Z s.1 s.2 *
      ∏ s' ∈ Ico (s.1 + 1) t, G p s', ?_⟩
  rw [← sub_eq_iff_eq_add', h, mul_sum, ← sum_attach (range t)]
  apply sum_congr rfl
  intro s _
  rw [hZ s.1 s.2]; ring

theorem L2 (p : ℕ) (hp : p.Prime) (hp3 : 3 < p) (n k : ℕ) (hn : 1 ≤ n) (hk : k ≤ n) :
    C3 p n (((p * n).choose (p * k) : ℕ) : ℤ) ((n.choose k : ℕ) : ℤ) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk0
  · exact ⟨0, 1, by simpa using (show ¬ (p:ℤ) ∣ 1 from by
      intro h; have := Int.eq_one_of_dvd_one (by positivity) h; exact hp.one_lt.ne' (by exact_mod_cast this)),
      by simp⟩
  have hodd : Odd p := hp.odd_of_ne_two (by lia)
  have hcF := choose_F p n k (by lia) hk
  rw [F_split p n k hk] at hcF
  set A := ∏ t ∈ range k, G p ((n : ℤ) + (-1 - t)) with hA
  have hAB := prod_sub_prod (fun t => G p ((n : ℤ) + (-1 - t))) (fun t => G p t) k
  have hterm : ∀ t ∈ range k, ∃ W : ℤ,
      (∏ s ∈ range t, G p ((n : ℤ) + (-1 - s))) * (G p ((n : ℤ) + (-1 - t)) - G p t) *
        ∏ s ∈ Ico (t + 1) k, G p s
      = p * n * (D p (-1 - t) * ∏ s ∈ (range k).erase t, G p s) + (p:ℤ)^3 * n^2 * W := by
    intro t ht
    obtain ⟨Z1, hZ1⟩ := prod_diff2 p hp hp3 n t
    obtain ⟨Z2, hZ2⟩ := KB p hp hp3 n (-1 - t)
    obtain ⟨c, hc⟩ := KB2 p hp hp3 (-1 - t)
    rw [G_symm p hodd (t : ℤ)] at hZ2
    have hsplit : ∏ s ∈ (range k).erase t, G p s = (∏ s ∈ range t, G p s) * ∏ s ∈ Ico (t + 1) k, G p s := by
      simp only [mem_range] at ht
      rw [← prod_union]
      · congr 1; ext x; simp only [mem_erase, mem_range, mem_union, mem_Ico]; lia
      · rw [disjoint_left]; intro x hx hx'; simp only [mem_range, mem_Ico] at hx hx'; lia
    refine ⟨p * Z1 * c * ∏ s ∈ Ico (t + 1) k, G p s +
      (∏ s ∈ range t, G p s + (p:ℤ)^2 * n * Z1) * Z2 * ∏ s ∈ Ico (t + 1) k, G p s, ?_⟩
    rw [hZ1, hZ2, hsplit, hc]; ring
  choose W hW using hterm
  obtain ⟨u, v, hv, huv⟩ := KA p hp hp3 k
  have hAB' : A - F p k = p * n * (∑ t ∈ range k, D p (-1 - t) * ∏ s ∈ (range k).erase t, G p s)
      + (p:ℤ)^3 * n^2 * ∑ t ∈ (range k).attach, W t.1 t.2 := by
    rw [hA, F, hAB, ← sum_attach (range k)]
    rw [sum_congr rfl (fun t _ => hW t.1 t.2), sum_add_distrib, ← mul_sum, ← mul_sum,
      sum_attach (range k) (fun t => D p (-1 - t) * ∏ s ∈ (range k).erase t, G p s)]
  have hkc : (k : ℤ) * (n.choose k : ℕ) = n * ((n - 1).choose (k - 1) : ℕ) := by
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by lia⟩
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by lia⟩
    have := Nat.add_one_mul_choose_eq n' k'
    simp only [Nat.add_sub_cancel]
    exact_mod_cast (by rw [this]; ring : (k' + 1) * (n' + 1).choose (k' + 1) = (n' + 1) * n'.choose k')
  refine ⟨F p (n - k) * (((n - 1).choose (k - 1) : ℕ) * u + v * (n.choose k : ℕ) * ∑ t ∈ (range k).attach, W t.1 t.2),
    v * (F p k * F p (n - k)), ndvd_mul' p hp hv (ndvd_mul' p hp (F_unit p hp k) (F_unit p hp _)), ?_⟩
  have e1 : (F p k * F p (n - k)) * (((p * n).choose (p * k) : ℕ) - (n.choose k : ℕ) : ℤ)
      = (n.choose k : ℕ) * F p (n - k) * (A - F p k) := by
    linear_combination hcF
  calc v * (F p k * F p (n - k)) * ((((p * n).choose (p * k) : ℕ) : ℤ) - ((n.choose k : ℕ) : ℤ))
      = v * ((n.choose k : ℕ) * F p (n - k) * (A - F p k)) := by rw [← e1]; ring
    _ = _ := by
      rw [hAB']
      linear_combination (p : ℤ) * n * F p (n - k) * (n.choose k : ℕ) * huv
        + (p:ℤ)^3 * n * F p (n - k) * u * hkc

end L2sec


theorem H1_full : ∀ p : ℕ, p.Prime → 3 < p → ∀ n : ℕ, 1 ≤ n →
      QCong (((T (p * n) : ℚ) - T n) / ((p : ℚ) * n) ^ 2) ((T (n - 1) : ℚ) * cp p) p 1 :=
  H1_of (fun n q s hq => L1 n q s hq) (fun p hp hp3 n i hn hi => L2 p hp hp3 n i hn hi)
    (fun p hp hp3 n k hn hk1 hk hpk => L3 p hp hp3 n k hn hk1 hk hpk) (fun p hp hp3 => L4 p hp hp3)

end OMA.Aux277640

theorem OMA.solution : type_of% @OMA.S_oeis_a277640.main := by
  exact OMA.Aux277640.main_of_thm11 OMA.Aux277640.H1_full
