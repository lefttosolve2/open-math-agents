import OMAStatements.S_oeis_a266883
import Mathlib

open OMA.S_oeis_a266883

namespace OMA.A266883Proof

noncomputable def euler (q : Polynomial ℤ) (n : ℕ) : Polynomial ℤ :=
  ∏ i ∈ Finset.range n, (1 - q ^ (i + 1))

lemma q0 (q : Polynomial ℤ) : euler q 0 = 1 := by
  simp [euler]

lemma q1 (q : Polynomial ℤ) (n : ℕ) :
    euler q (n + 1) = euler q n * (1 - q ^ (n + 1)) := by
  simp [euler, Finset.prod_range_succ]

noncomputable def q2 (q : Polynomial ℤ) : ℕ → ℕ → Polynomial ℤ
  | 0, r => if r = 0 then 1 else 0
  | _n + 1, 0 => 1
  | n + 1, r + 1 => q2 q n (r + 1) + q ^ (n - r) * q2 q n r

lemma q3 (q : Polynomial ℤ) (n : ℕ) : q2 q n 0 = 1 := by
  cases n <;> simp [q2]

lemma q4 (q : Polynomial ℤ) {n r : ℕ} (h : n < r) :
    q2 q n r = 0 := by
  induction n generalizing r with
  | zero => simp [q2, Nat.ne_of_gt h]
  | succ n ih =>
    cases r with
    | zero => omega
    | succ r => simp [q2, ih (by omega : n < r + 1), ih (by omega : n < r)]

lemma q5 (q : Polynomial ℤ) (n : ℕ) : q2 q n n = 1 := by
  induction n with
  | zero => simp [q2]
  | succ n ih => simp [q2, q4 q (Nat.lt_succ_self n), ih]

lemma q6 (q : Polynomial ℤ) {n r : ℕ} (h : r ≤ n) :
    q2 q n r * euler q r * euler q (n - r) = euler q n := by
  induction n generalizing r with
  | zero =>
    obtain rfl : r = 0 := by omega
    simp [q2, euler]
  | succ n ih =>
    cases r with
    | zero => simp [q3, q0]
    | succ r =>
      by_cases hr : r = n
      · subst r; simp [q5, q0]
      have hrn : r + 1 ≤ n := by omega
      have hnr : n + 1 - (r + 1) = n - (r + 1) + 1 := by omega
      have hpow : n - (r + 1) + 1 = n - r := by omega
      have hsum : n - r + (r + 1) = n + 1 := by omega
      have h1 := ih hrn
      have h2 := ih (show r ≤ n by omega)
      rw [q2, hnr, q1, hpow]
      calc
        _ = (q2 q n (r + 1) * euler q (r + 1) * euler q (n - (r + 1))) *
            (1 - q ^ (n - r)) + q ^ (n - r) *
            (q2 q n r * euler q r * euler q (n - r)) * (1 - q ^ (r + 1)) := by
          rw [show n - r = n - (r + 1) + 1 by omega, q1, q1]
          ring
        _ = euler q n * (1 - q ^ (n - r)) +
            q ^ (n - r) * euler q n * (1 - q ^ (r + 1)) := by rw [h1, h2]
        _ = euler q (n + 1) := by
          rw [q1, ← hsum, pow_add]
          ring

noncomputable def q7 (q a b : Polynomial ℤ) (n r : ℕ) : Polynomial ℤ :=
  a ^ (n - r) * b ^ r * q ^ (r.choose 2) * q2 q n r

lemma q8 (q a b : Polynomial ℤ) (n : ℕ) :
    q7 q a b n 0 = a ^ n := by
  simp [q7, q3]

lemma q9 (q a b : Polynomial ℤ) {n r : ℕ} (h : n < r) :
    q7 q a b n r = 0 := by
  simp [q7, q4 q h]

lemma qa (r : ℕ) : (r + 1).choose 2 = r.choose 2 + r := by
  simp [Nat.choose_succ_succ, add_comm]

lemma qb (q a b : Polynomial ℤ) {n r : ℕ} (h : r ≤ n) :
    q7 q a b (n + 1) (r + 1) =
      a * q7 q a b n (r + 1) + b * q ^ n * q7 q a b n r := by
  have hsub : n + 1 - (r + 1) = n - r := by omega
  have hpow : q ^ r * q ^ (n - r) = q ^ n := by
    rw [← pow_add, Nat.add_sub_of_le h]
  by_cases hr : r = n
  · subst r
    simp [q7, q5, q4 q (Nat.lt_succ_self n),
      qa, pow_add, pow_succ]
    ring
  have hsub' : n - r = n - (r + 1) + 1 := by omega
  unfold q7
  rw [q2, hsub, qa, pow_add, pow_succ b]
  calc
    _ = a ^ (n - r) * b ^ r * b * q ^ (r.choose 2) * q ^ r * q2 q n (r + 1) +
        a ^ (n - r) * b ^ r * b * q ^ (r.choose 2) * (q ^ r * q ^ (n - r)) * q2 q n r := by
      ring
    _ = a * (a ^ (n - (r + 1)) * (b ^ r * b) *
          (q ^ (r.choose 2) * q ^ r) * q2 q n (r + 1)) +
        b * q ^ n * (a ^ (n - r) * b ^ r * q ^ (r.choose 2) * q2 q n r) := by
      rw [hpow, hsub', pow_succ]
      ring
    _ = _ := by simp only [pow_add, pow_zero, one_mul]

lemma qc (q a b : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (a + b * q ^ j)) =
      ∑ r ∈ Finset.range (n + 1), q7 q a b n r := by
  induction n with
  | zero => simp [q7, q2]
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    have hs : (∑ r ∈ Finset.range (n + 1), q7 q a b (n + 1) (r + 1)) =
        ∑ r ∈ Finset.range (n + 1),
          (a * q7 q a b n (r + 1) + b * q ^ n * q7 q a b n r) := by
      apply Finset.sum_congr rfl
      intro r hr
      exact qb q a b (by simpa using hr)
    rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, q8]
    have ht : (∑ r ∈ Finset.range (n + 1), q7 q a b n (r + 1)) + a ^ n =
        ∑ r ∈ Finset.range (n + 1), q7 q a b n r := by
      rw [← q8 q a b n, ← Finset.sum_range_succ', Finset.sum_range_succ,
        q9 q a b (Nat.lt_succ_self n), add_zero]
    rw [pow_succ]
    calc
      _ = a * ((∑ r ∈ Finset.range (n + 1), q7 q a b n (r + 1)) + a ^ n) +
          b * q ^ n * (∑ r ∈ Finset.range (n + 1), q7 q a b n r) := by
        rw [ht]
        ring
      _ = _ := by ring

noncomputable def tail (a n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc a n, (1 - (Polynomial.X : Polynomial ℤ) ^ k)

lemma qd (a n : ℕ) (h : a ≤ n + 1) :
    tail a (n + 1) = tail a n * (1 - (Polynomial.X : Polynomial ℤ) ^ (n + 1)) := by
  exact Finset.prod_Icc_succ_top h _

lemma qe (a n : ℕ) (h : n < a) : tail a n = 1 := by
  simp [tail, Finset.Icc_eq_empty_of_lt h]

lemma qf (p : Polynomial ℤ) {d k : ℕ} (h : d < k) :
    (p * (1 - (Polynomial.X : Polynomial ℤ) ^ k)).coeff d = p.coeff d := by
  simp [mul_sub, Polynomial.coeff_mul_X_pow', Nat.not_le.mpr h]

lemma qg (p : Polynomial ℤ) (d a n : ℕ) (h : d ≤ n) :
    (p * tail a n).coeff d = (p * tail a d).coeff d := by
  induction n, h using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    by_cases ha : a ≤ n + 1
    · rw [qd a n ha, ← mul_assoc, qf _ (by omega), ih]
    · rw [qe a (n + 1) (by omega), qe a d (by omega)]

lemma qh (d n : ℕ) (h : d ≤ n) :
    (∑ r ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ r *
      tail (2 * r - 1) n).coeff d = expansionCoeff d := by
  unfold expansionCoeff
  change (∑ r ∈ Finset.Icc 1 n, (Polynomial.X : Polynomial ℤ) ^ r *
      tail (2 * r - 1) n).coeff d =
    (∑ r ∈ Finset.Icc 1 d, (Polynomial.X : Polynomial ℤ) ^ r * tail (2 * r - 1) d).coeff d
  simp only [Polynomial.finsetSum_coeff]
  calc
    _ = ∑ r ∈ Finset.Icc 1 d, ((Polynomial.X : Polynomial ℤ) ^ r * tail (2 * r - 1) n).coeff d := by
      symm
      apply Finset.sum_subset (Finset.Icc_subset_Icc (by rfl) h)
      intro r hr hrd
      have hd : d < r := by
        simp only [Finset.mem_Icc] at hr hrd
        omega
      simp [Polynomial.coeff_X_pow_mul', Nat.not_le.mpr hd]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r hr
      exact qg _ d _ n h

def qi (m : ℤ) : ℕ := (m * (4 * m + 1) + 1).toNat

lemma qj (m : ℤ) : 0 < m * (4 * m + 1) + 1 := by
  nlinarith [sq_nonneg (8 * m + 1)]

lemma qk (m : ℤ) : (qi m : ℤ) = m * (4 * m + 1) + 1 := by
  exact Int.toNat_of_nonneg (le_of_lt (qj m))

lemma ql : Function.Injective qi := by
  intro m k h
  have he : m * (4 * m + 1) + 1 = k * (4 * k + 1) + 1 := by
    simpa only [qk] using congrArg (fun n : ℕ => (n : ℤ)) h
  have hf : (m - k) * (4 * (m + k) + 1) = 0 := by nlinarith [he]
  rcases mul_eq_zero.mp hf with hmk | hmk
  · omega
  · omega

lemma qm {d : ℕ} {m : ℤ} (h : qi m = d) :
    -(d : ℤ) ≤ m ∧ m ≤ (d : ℤ) := by
  have he := qk m
  rw [h] at he
  constructor
  · nlinarith [sq_nonneg (4 * m + 1)]
  · nlinarith [sq_nonneg m]

lemma support_iff (d : ℕ) :
    (∃ m : ℤ, (d : ℤ) = m * (4 * m + 1) + 1) ↔ ∃ m : ℤ, qi m = d := by
  constructor
  · rintro ⟨m, hm⟩
    refine ⟨m, ?_⟩
    exact_mod_cast (qk m).trans hm.symm
  · rintro ⟨m, hm⟩
    exact ⟨m, by rw [← hm, qk]⟩

noncomputable def qn (d : ℕ) : ℤ :=
  ∑ m ∈ Finset.Icc (-(d : ℤ)) (d : ℤ), if qi m = d then 1 else 0

lemma supportCoeff_of_mem (d : ℕ) (h : ∃ m : ℤ, qi m = d) : qn d = 1 := by
  obtain ⟨m, hm⟩ := h
  have hb := qm hm
  unfold qn
  rw [Finset.sum_eq_single m]
  · simp [hm]
  · intro k hk hkm
    have : qi k ≠ d := fun hk => hkm (ql (hk.trans hm.symm))
    simp [this]
  · intro hnot
    exact (hnot (Finset.mem_Icc.mpr hb)).elim

lemma supportCoeff_of_not_mem (d : ℕ) (h : ¬ ∃ m : ℤ, qi m = d) : qn d = 0 := by
  apply Finset.sum_eq_zero
  intro m hm
  simp only [if_neg (show qi m ≠ d from fun he => h ⟨m, he⟩)]

lemma qo (n : ℕ) : 2 * n.choose 2 + n = n * n := by
  induction n with
  | zero => simp
  | succ n ih => rw [qa]; nlinarith

def qp (n : ℕ) : ℕ := n + 4 * n.choose 2 + 4 * n * n

def qq (n r : ℕ) : ℕ :=
  (((r : ℤ) - n) * (2 * ((r : ℤ) - n) - 1)).toNat

lemma qr (n r : ℕ) :
    (qq n r : ℤ) = ((r : ℤ) - n) * (2 * ((r : ℤ) - n) - 1) := by
  apply Int.toNat_of_nonneg
  have h : (r : ℤ) - n ≤ 0 ∨ 1 ≤ (r : ℤ) - n := by omega
  rcases h with h | h <;> nlinarith

lemma qs (n r : ℕ) (h : r ≤ 2 * n) :
    4 * n * (2 * n - r) + r + 4 * r.choose 2 = qp n + qq n r := by
  have hn : (2 : ℤ) * (n.choose 2 : ℤ) + n = (n : ℤ) * n := by
    exact_mod_cast qo n
  have hr : (2 : ℤ) * (r.choose 2 : ℤ) + r = (r : ℤ) * r := by
    exact_mod_cast qo r
  apply Int.ofNat_injective
  change ((4 * n * (2 * n - r) + r + 4 * r.choose 2 : ℕ) : ℤ) =
    ((qp n + qq n r : ℕ) : ℤ)
  simp only [qp, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
    Nat.cast_sub h, qr]
  nlinarith

lemma qt (x : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * j + 1))) =
      x ^ (n + 4 * n.choose 2) * ∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 3)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    conv_lhs => rw [Finset.prod_range_succ']
    have ht (j : ℕ) : x ^ (4 * (n + 1)) + x ^ (4 * (j + 1) + 1) =
        x ^ 4 * (x ^ (4 * n) + x ^ (4 * j + 1)) := by ring_nf
    simp_rw [ht]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ih,
      Finset.prod_range_succ, qa]
    ring_nf

lemma qu (x : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * (n + j) + 1))) =
      x ^ (4 * n * n) * ∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 1)) := by
  have ht (j : ℕ) : x ^ (4 * n) + x ^ (4 * (n + j) + 1) =
      x ^ (4 * n) * (1 + x ^ (4 * j + 1)) := by ring_nf
  simp_rw [ht]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, ← pow_mul]

lemma qv (x : Polynomial ℤ) (n : ℕ) :
    (∏ j ∈ Finset.range (2 * n), (x ^ (4 * n) + x ^ (4 * j + 1))) =
      x ^ qp n *
        ((∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 1))) *
          ∏ j ∈ Finset.range n, (1 + x ^ (4 * j + 3))) := by
  have hsplit : (∏ j ∈ Finset.range (2 * n), (x ^ (4 * n) + x ^ (4 * j + 1))) =
      (∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * j + 1))) *
        ∏ j ∈ Finset.range n, (x ^ (4 * n) + x ^ (4 * (n + j) + 1)) := by
    simpa [two_mul, add_comm] using
      (Finset.prod_range_add (fun j => x ^ (4 * n) + x ^ (4 * j + 1)) n n)
  rw [hsplit, qt, qu]
  simp only [qp, pow_add]
  ring

lemma qw (n : ℕ) :
    ((∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 1))) *
      ∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 3))) =
    ∑ r ∈ Finset.range (2 * n + 1),
      (Polynomial.X : Polynomial ℤ) ^ qq n r *
        q2 ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r := by
  apply mul_left_cancel₀ (pow_ne_zero (qp n) Polynomial.X_ne_zero)
  rw [← qv]
  have ht : (∏ j ∈ Finset.range (2 * n),
      ((Polynomial.X : Polynomial ℤ) ^ (4 * n) + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 1))) =
    ∏ j ∈ Finset.range (2 * n),
      ((Polynomial.X : Polynomial ℤ) ^ (4 * n) + Polynomial.X * (Polynomial.X ^ 4) ^ j) := by
    apply Finset.prod_congr rfl
    intro j hj
    ring_nf
  rw [ht, qc, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r hr
  have h : r ≤ 2 * n := by simpa using hr
  unfold q7
  rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, qs n r h, pow_add]
  ring

def qx (d : ℕ) (p q : Polynomial ℤ) : Prop :=
  ∀ k ≤ d, p.coeff k = q.coeff k

lemma qx.refl (d : ℕ) (p : Polynomial ℤ) : qx d p p := fun _ _ => rfl

lemma qx.symm {d : ℕ} {p q : Polynomial ℤ} (h : qx d p q) : qx d q p :=
  fun k hk => (h k hk).symm

lemma qx.trans {d : ℕ} {p q r : Polynomial ℤ}
    (h : qx d p q) (h' : qx d q r) : qx d p r :=
  fun k hk => (h k hk).trans (h' k hk)

lemma qx.add {d : ℕ} {p q r s : Polynomial ℤ}
    (h : qx d p q) (h' : qx d r s) : qx d (p + r) (q + s) := by
  intro k hk
  simp only [Polynomial.coeff_add, h k hk, h' k hk]

lemma qx.mul {d : ℕ} {p q r s : Polynomial ℤ}
    (h : qx d p q) (h' : qx d r s) : qx d (p * r) (q * s) := by
  intro k hk
  simp only [Polynomial.coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨i, j⟩ hij
  have hij' : i + j = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
  rw [h i (by omega), h' j (by omega)]

lemma qx.sum {ι : Type*} {d : ℕ} (s : Finset ι) (p q : ι → Polynomial ℤ)
    (h : ∀ i ∈ s, qx d (p i) (q i)) : qx d (∑ i ∈ s, p i) (∑ i ∈ s, q i) := by
  intro k hk
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro i hi
  exact h i hi k hk

lemma qy (p q : Polynomial ℤ) (k : ℕ) :
    (p * q).coeff k = ∑ i ∈ Finset.range (k + 1), p.coeff i * q.coeff (k - i) := by
  rw [Polynomial.coeff_mul, Finset.Nat.antidiagonal_eq_map]
  simp only [Finset.sum_map]
  rfl

lemma qx.cancel {d : ℕ} {p q f : Polynomial ℤ}
    (hf : f.coeff 0 = 1) (h : qx d (p * f) (q * f)) : qx d p q := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have he := h k hk
    rw [qy, qy, Finset.sum_range_succ, Finset.sum_range_succ] at he
    have hs : (∑ i ∈ Finset.range k, p.coeff i * f.coeff (k - i)) =
        ∑ i ∈ Finset.range k, q.coeff i * f.coeff (k - i) := by
      apply Finset.sum_congr rfl
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      rw [ih i hik (by omega)]
    simpa only [hs, Nat.sub_self, hf, mul_one, add_left_cancel_iff] using he

lemma qA (d k : ℕ) (h : d < k) (p : Polynomial ℤ) :
    qx d ((Polynomial.X : Polynomial ℤ) ^ k * p) 0 := by
  intro i hi
  simp [Polynomial.coeff_X_pow_mul', show ¬ k ≤ i by omega]

lemma qB (s n : ℕ) (hs : 0 < s) :
    (euler ((Polynomial.X : Polynomial ℤ) ^ s) n).coeff 0 = 1 := by
  induction n with
  | zero => simp [q0]
  | succ n ih =>
    rw [q1, Polynomial.mul_coeff_zero, ih]
    simp [← pow_mul, Polynomial.coeff_X_pow, Nat.ne_of_gt hs]

lemma qC (s d m n : ℕ) (hs : 0 < s) (hd : d ≤ m) (hm : m ≤ n) :
    qx d (euler ((Polynomial.X : Polynomial ℤ) ^ s) n)
      (euler ((Polynomial.X : Polynomial ℤ) ^ s) m) := by
  induction n, hm using Nat.le_induction with
  | base => exact qx.refl _ _
  | succ n hn ih =>
    intro k hk
    rw [q1, ← pow_mul, qf _ (by nlinarith)]
    exact ih k hk

noncomputable def qD (s d m : ℕ) : Polynomial ℤ :=
  q2 ((Polynomial.X : Polynomial ℤ) ^ s) (d + m) m

lemma qE (s d m : ℕ) (hs : 0 < s) :
    qx d (qD s d m * euler ((Polynomial.X : Polynomial ℤ) ^ s) m) 1 := by
  apply qx.cancel (f := euler ((Polynomial.X : Polynomial ℤ) ^ s) d)
    (qB s d hs)
  have he := q6 ((Polynomial.X : Polynomial ℤ) ^ s) (show m ≤ d + m by omega)
  rw [show d + m - m = d by omega] at he
  intro k hk
  change (q2 ((Polynomial.X : Polynomial ℤ) ^ s) (d + m) m *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) m *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) d).coeff k = _
  rw [he, one_mul]
  exact qC s d d (d + m) hs le_rfl (by omega) k hk

lemma qF (s d : ℕ) : qD s d 0 = 1 := by
  simp [qD, q3]

lemma qG (s d m : ℕ) (hs : 0 < s) :
    qx d (qD s d (m + 1) *
      (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1)))) (qD s d m) := by
  apply qx.cancel (f := euler ((Polynomial.X : Polynomial ℤ) ^ s) m)
    (qB s m hs)
  have h1 := qE s d (m + 1) hs
  have h2 := qE s d m hs
  have he : qD s d (m + 1) * (1 - (Polynomial.X : Polynomial ℤ) ^ (s * (m + 1))) *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) m =
    qD s d (m + 1) * euler ((Polynomial.X : Polynomial ℤ) ^ s) (m + 1) := by
    rw [q1, ← pow_mul]
    ring
  rw [he]
  exact h1.trans h2.symm

lemma qH (s d n r : ℕ) (hs : 0 < s) (hr : r ≤ n)
    (hdr : d ≤ r) (hdnr : d ≤ n - r) :
    qx d (q2 ((Polynomial.X : Polynomial ℤ) ^ s) n r *
      euler ((Polynomial.X : Polynomial ℤ) ^ s) d) 1 := by
  apply qx.cancel (f := euler ((Polynomial.X : Polynomial ℤ) ^ s) d)
    (qB s d hs)
  have hl := ((qx.refl d (q2 ((Polynomial.X : Polynomial ℤ) ^ s) n r)).mul
    (qC s d d r hs le_rfl hdr)).mul (qC s d d (n - r) hs le_rfl hdnr)
  intro k hk
  rw [← hl k hk, q6 _ hr, one_mul]
  exact qC s d d n hs le_rfl (by omega) k hk

noncomputable def qI (d j m : ℕ) : Polynomial ℤ :=
  (Polynomial.X : Polynomial ℤ) ^ ((2 * j + 1) * m) * qD 2 d m

noncomputable def qJ (d l j : ℕ) : Polynomial ℤ :=
  ∑ m ∈ Finset.range l, qI d j m

lemma qK (d j : ℕ) : qI d j 0 = 1 := by
  simp [qI, qF]

lemma qL (d j m : ℕ) :
    qx d (qI d j (m + 1) - qI d (j + 1) (m + 1))
      ((Polynomial.X : Polynomial ℤ) ^ (2 * j + 1) * qI d j m) := by
  have h := (qx.refl d ((Polynomial.X : Polynomial ℤ) ^ ((2 * j + 1) * (m + 1)))).mul
    (qG 2 d m (by omega))
  convert h using 1 <;> unfold qI <;> ring_nf

lemma qM (d l j : ℕ) (hl : d < l) :
    qx d ((∑ m ∈ Finset.range l, qI d j (m + 1)) + 1) (qJ d l j) := by
  have he : (∑ m ∈ Finset.range l, qI d j (m + 1)) + 1 =
      qJ d l j + qI d j l := by
    rw [← qK d j, ← Finset.sum_range_succ', Finset.sum_range_succ]
    rfl
  rw [he]
  have hz : qx d (qI d j l) 0 :=
    qA d ((2 * j + 1) * l) (by nlinarith) _
  simpa using (qx.refl d (qJ d l j)).add hz

lemma qN (d l j : ℕ) (hl : d < l) :
    qx d ((1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1)) * qJ d l j)
      (qJ d l (j + 1)) := by
  have ht : qx d
      ((∑ m ∈ Finset.range l, qI d j (m + 1)) -
        ∑ m ∈ Finset.range l, qI d (j + 1) (m + 1))
      ((Polynomial.X : Polynomial ℤ) ^ (2 * j + 1) * qJ d l j) := by
    simpa only [Finset.sum_sub_distrib, ← Finset.mul_sum, qJ] using
      qx.sum (Finset.range l) _ _ (fun m _ => qL d j m)
  intro k hk
  have ha := qM d l j hl k hk
  have hb := qM d l (j + 1) hl k hk
  have hc := ht k hk
  simp only [Polynomial.coeff_add, Polynomial.coeff_sub] at ha hb hc
  rw [sub_mul, one_mul, Polynomial.coeff_sub]
  omega

noncomputable def qO (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1))

noncomputable def qP (n : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * j + 1))

lemma qQ (n : ℕ) : qO (n + 1) =
    qO n * (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * n + 1)) := by
  exact Finset.prod_range_succ _ _

lemma qR (n : ℕ) : qP (n + 1) =
    qP n * (1 + (Polynomial.X : Polynomial ℤ) ^ (2 * n + 1)) := by
  exact Finset.prod_range_succ _ _

lemma qS (d l n : ℕ) (hl : d < l) :
    qx d (qO n * qJ d l 0) (qJ d l n) := by
  induction n with
  | zero => simpa [qO] using qx.refl d (qJ d l 0)
  | succ n ih =>
    have h := (qx.refl d (1 - (Polynomial.X : Polynomial ℤ) ^ (2 * n + 1))).mul ih
    have ht := h.trans (qN d l n hl)
    convert ht using 1
    rw [qQ]
    ring

lemma qT (d l j : ℕ) (hl : 0 < l) (hj : d < 2 * j + 1) :
    qx d (qJ d l j) 1 := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : l ≠ 0)
  unfold qJ
  rw [Finset.sum_range_succ', qK]
  have hz : qx d (∑ m ∈ Finset.range l, qI d j (m + 1)) 0 := by
    intro k hk
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero]
    apply Finset.sum_eq_zero
    intro m hm
    exact qA d ((2 * j + 1) * (m + 1)) (by nlinarith) _ k hk
  simpa using hz.add (qx.refl d 1)

lemma qU (n : ℕ) :
    euler ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * n) =
      euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * qO n * qP n := by
  induction n with
  | zero => simp [q0, qO, qP]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, q1, q1, ih,
      q1, qQ, qR]
    ring_nf

lemma qV (d l n : ℕ) (hl : d < l) (hn : d < 2 * n + 1) :
    qx d (euler ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * n) * qJ d l 0)
      (euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * qP n) := by
  have h := (qS d l n hl).trans (qT d l n (by omega) hn)
  have ht := (qx.refl d (euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * qP n)).mul h
  convert ht using 1
  · rw [qU]
    ring
  · ring

lemma qW (n : ℕ) : qP (2 * n) =
    (∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 1))) *
      ∏ j ∈ Finset.range n, (1 + (Polynomial.X : Polynomial ℤ) ^ (4 * j + 3)) := by
  induction n with
  | zero => simp [qP]
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega, qR, qR, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    ring_nf

lemma qX (n r d : ℕ) (h : qq n r ≤ d) :
    (r : ℤ) - n ≤ d ∧ -(d : ℤ) ≤ (r : ℤ) - n := by
  have he := qr n r
  have hd : (qq n r : ℤ) ≤ d := by exact_mod_cast h
  constructor
  · by_cases hr : (r : ℤ) - n ≤ 0
    · omega
    have hr' : 1 ≤ (r : ℤ) - n := by omega
    nlinarith
  · nlinarith [sq_nonneg ((r : ℤ) - n)]

lemma qY (n : ℕ) : Function.Injective (qq n) := by
  intro r s h
  have he : ((r : ℤ) - n) * (2 * ((r : ℤ) - n) - 1) =
      ((s : ℤ) - n) * (2 * ((s : ℤ) - n) - 1) := by
    simpa only [qr] using congrArg (fun k : ℕ => (k : ℤ)) h
  have hf : ((r : ℤ) - s) * (2 * ((r : ℤ) + s - 2 * n) - 1) = 0 := by nlinarith
  rcases mul_eq_zero.mp hf with h' | h' <;> omega

lemma qZ (d n b : ℕ) (hn : 2 * d ≤ n) (hb : d ≤ b) :
    qx d (euler ((Polynomial.X : Polynomial ℤ) ^ 4) b * qP (2 * n))
      (∑ r ∈ Finset.range (2 * n + 1), (Polynomial.X : Polynomial ℤ) ^ qq n r) := by
  intro k hk
  rw [qW, qw, Finset.mul_sum,
    Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  have hrn : r ≤ 2 * n := by simpa using hr
  have he : euler ((Polynomial.X : Polynomial ℤ) ^ 4) b *
      ((Polynomial.X : Polynomial ℤ) ^ qq n r *
        q2 ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r) =
      (Polynomial.X : Polynomial ℤ) ^ qq n r *
        (q2 ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r *
          euler ((Polynomial.X : Polynomial ℤ) ^ 4) b) := by ring
  rw [he]
  by_cases heq : qq n r ≤ k
  · have hbounds := qX n r d (heq.trans hk)
    have hdr : d ≤ r := by omega
    have hdnr : d ≤ 2 * n - r := by omega
    have hg := ((qx.refl d (q2 ((Polynomial.X : Polynomial ℤ) ^ 4) (2 * n) r)).mul
      (qC 4 d d b (by omega) le_rfl hb)).trans
      (qH 4 d (2 * n) r (by omega) hrn hdr hdnr)
    have ht := (qx.refl d ((Polynomial.X : Polynomial ℤ) ^ qq n r)).mul hg
    simpa using ht k hk
  · simp [Polynomial.coeff_X_pow_mul', heq, Polynomial.coeff_X_pow,
      show k ≠ qq n r by omega]

lemma z0 (d n : ℕ) (hn : 2 * d ≤ n)
    (h : ∃ m : ℤ, qi m = d) :
    ∃ r ∈ Finset.range (2 * n + 1), 2 + qq n r = 2 * d := by
  obtain ⟨m, hm⟩ := h
  have hb := qm hm
  let r : ℕ := ((n : ℤ) - 2 * m).toNat
  have hr : (r : ℤ) = (n : ℤ) - 2 * m := Int.toNat_of_nonneg (by omega)
  refine ⟨r, Finset.mem_range.mpr (by omega), ?_⟩
  have he := qr n r
  have hm' := qk m
  rw [hm] at hm'
  have hr' : (r : ℤ) - n = -2 * m := by omega
  rw [hr'] at he
  have hh : (2 : ℤ) + (qq n r : ℤ) = 2 * d := by nlinarith
  exact_mod_cast hh

lemma z1 (d n r : ℕ) (h : 2 + qq n r = 2 * d) :
    ∃ m : ℤ, qi m = d := by
  have he := qr n r
  have hh : (2 : ℤ) + (qq n r : ℤ) = 2 * d := by exact_mod_cast h
  let k : ℤ := (r : ℤ) - n
  let m : ℤ := (d : ℤ) - k * k - 1
  have hk : k = -2 * m := by
    dsimp [k, m]
    nlinarith
  have he' : (qq n r : ℤ) = k * (2 * k - 1) := he
  rw [hk] at he'
  apply (support_iff d).mp
  exact ⟨m, by nlinarith⟩

lemma z2 (d n : ℕ) (hn : 2 * d ≤ n) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 *
      ∑ r ∈ Finset.range (2 * n + 1), (Polynomial.X : Polynomial ℤ) ^ qq n r).coeff
        (2 * d) = qn d := by
  rw [Finset.mul_sum, Polynomial.finsetSum_coeff]
  simp only [← pow_add]
  by_cases hs : ∃ m : ℤ, qi m = d
  · rw [supportCoeff_of_mem d hs]
    obtain ⟨r, hr, he⟩ := z0 d n hn hs
    rw [Finset.sum_eq_single r]
    · simp [he]
    · intro s hs hsr
      have hne : 2 * d ≠ 2 + qq n s := by
        intro hbad
        apply hsr
        apply qY n
        omega
      simp [Polynomial.coeff_X_pow, hne]
    · exact fun hnot => (hnot hr).elim
  · rw [supportCoeff_of_not_mem d hs]
    apply Finset.sum_eq_zero
    intro r hr
    have hne : 2 * d ≠ 2 + qq n r := fun he => hs (z1 d n r he.symm)
    simp [Polynomial.coeff_X_pow, hne]

noncomputable def qtail (q : Polynomial ℤ) (a n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc a n, (1 - q ^ k)

lemma z3 (q : Polynomial ℤ) (a n : ℕ) (h : n < a) : qtail q a n = 1 := by
  simp [qtail, Finset.Icc_eq_empty_of_lt h]

lemma z4 (q : Polynomial ℤ) (a n : ℕ) (h : a ≤ n + 1) :
    qtail q a (n + 1) = qtail q a n * (1 - q ^ (n + 1)) := by
  exact Finset.prod_Icc_succ_top h _

lemma z5 (q : Polynomial ℤ) (m n : ℕ) (h : m ≤ n) :
    euler q n = euler q m * qtail q (m + 1) n := by
  induction n, h using Nat.le_induction with
  | base => rw [z3 q (m + 1) m (by omega), mul_one]
  | succ n hn ih =>
    rw [q1, ih, z4 q (m + 1) n (by omega), mul_assoc]

lemma z6 (a n : ℕ) : Polynomial.expand ℤ 2 (tail a n) =
    qtail ((Polynomial.X : Polynomial ℤ) ^ 2) a n := by
  simp [tail, qtail, map_prod, map_sub, map_pow]

lemma z7 (s d m n : ℕ) (hs : 0 < s) (hm : m ≤ n) :
    qx d (euler ((Polynomial.X : Polynomial ℤ) ^ s) n * qD s d m)
      (qtail ((Polynomial.X : Polynomial ℤ) ^ s) (m + 1) n) := by
  have h := (qE s d m hs).mul
    (qx.refl d (qtail ((Polynomial.X : Polynomial ℤ) ^ s) (m + 1) n))
  convert h using 1
  · rw [z5 _ m n hm]
    ring
  · ring

lemma z8 (d l : ℕ) :
    qx d (euler ((Polynomial.X : Polynomial ℤ) ^ 2) l * qJ d l 0)
      (∑ m ∈ Finset.range l, (Polynomial.X : Polynomial ℤ) ^ m *
        qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (m + 1) l) := by
  unfold qJ
  rw [Finset.mul_sum]
  apply qx.sum
  intro m hm
  have h := (qx.refl d ((Polynomial.X : Polynomial ℤ) ^ m)).mul
    (z7 2 d m l (by omega) (by simpa using (Finset.mem_range.mp hm).le))
  convert h using 1
  unfold qI
  simp only [mul_zero, zero_add, one_mul]
  ring

lemma z9 (d m n : ℕ) (hd : d ≤ m) (hm : m ≤ n) :
    (∑ r ∈ Finset.Icc 1 m, (Polynomial.X : Polynomial ℤ) ^ r *
      tail (2 * r - 1) n).coeff d = expansionCoeff d := by
  rw [← qh d n (hd.trans hm)]
  simp only [Polynomial.finsetSum_coeff]
  apply Finset.sum_subset (Finset.Icc_subset_Icc (by rfl) hm)
  intro r hr hrm
  have hdr : d < r := by
    simp only [Finset.mem_Icc] at hr hrm
    omega
  simp [Polynomial.coeff_X_pow_mul', Nat.not_le.mpr hdr]

lemma za (f : ℕ → Polynomial ℤ) (n : ℕ) :
    (∑ m ∈ Finset.range (2 * n), f m) =
      ∑ r ∈ Finset.range n, (f (2 * r) + f (2 * r + 1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
      Finset.sum_range_succ, Finset.sum_range_succ, ih, Finset.sum_range_succ]
    ring

lemma zb (f : ℕ → Polynomial ℤ) (n : ℕ) :
    (∑ r ∈ Finset.range n, f (r + 1)) = ∑ r ∈ Finset.Icc 1 n, f r := by
  induction n with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_Icc_succ_top (by omega), ih]

lemma zc (d n r : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 1) (2 * n))).coeff (2 * d) =
    ((Polynomial.X : Polynomial ℤ) ^ (r + 1) * tail (2 * r + 1) (2 * n)).coeff d := by
  have he : (Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 1) (2 * n)) =
    Polynomial.expand ℤ 2 ((Polynomial.X : Polynomial ℤ) ^ (r + 1) * tail (2 * r + 1) (2 * n)) := by
    rw [map_mul, map_pow, Polynomial.expand_X, z6]
    ring_nf
  rw [he, Polynomial.coeff_expand_mul' (by omega)]

lemma zd (d n r : ℕ) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r + 1) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 2) (2 * n))).coeff (2 * d) = 0 := by
  have he : (Polynomial.X : Polynomial ℤ) ^ 2 * ((Polynomial.X : Polynomial ℤ) ^ (2 * r + 1) *
      qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (2 * r + 2) (2 * n)) =
    (Polynomial.X : Polynomial ℤ) ^ 1 * Polynomial.expand ℤ 2
      ((Polynomial.X : Polynomial ℤ) ^ (r + 1) * tail (2 * r + 2) (2 * n)) := by
    rw [map_mul, map_pow, Polynomial.expand_X, z6]
    ring_nf
  rw [he, Polynomial.coeff_X_pow_mul']
  split_ifs with hd
  · rw [Polynomial.coeff_expand (by omega)]
    simp [show ¬ 2 ∣ 2 * d - 1 by omega]
  · rfl

lemma ze (d n : ℕ) (hd : d ≤ n) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 *
      ∑ m ∈ Finset.range (2 * n), (Polynomial.X : Polynomial ℤ) ^ m *
        qtail ((Polynomial.X : Polynomial ℤ) ^ 2) (m + 1) (2 * n)).coeff (2 * d) =
    expansionCoeff d := by
  rw [za, Finset.mul_sum, Polynomial.finsetSum_coeff]
  simp only [mul_add, Polynomial.coeff_add]
  simp_rw [show ∀ r : ℕ, 2 * r + 1 + 1 = 2 * r + 2 by omega]
  simp_rw [zc, zd, add_zero]
  rw [← z9 d n (2 * n) hd (by omega)]
  rw [← zb, Polynomial.finsetSum_coeff]
  apply Finset.sum_congr rfl
  intro r hr
  rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega]

lemma zf (d n : ℕ) (hd : d < n) :
    ((Polynomial.X : Polynomial ℤ) ^ 2 *
      (euler ((Polynomial.X : Polynomial ℤ) ^ 4) n * qP n)).coeff (2 * d) = expansionCoeff d := by
  have hp := qV (2 * d) (2 * n) n (by omega) (by omega)
  have ht := z8 (2 * d) (2 * n)
  have he := (qx.refl (2 * d) ((Polynomial.X : Polynomial ℤ) ^ 2)).mul (hp.symm.trans ht)
  rw [he (2 * d) le_rfl]
  exact ze d n (by omega)

lemma expansion_eq_support (d : ℕ) : expansionCoeff d = qn d := by
  let n := 4 * d + 1
  have hp := zf d (2 * n) (by dsimp [n]; omega)
  have hs := qZ (2 * d) n (2 * n) (by dsimp [n]; omega) (by dsimp [n]; omega)
  have he := (qx.refl (2 * d) ((Polynomial.X : Polynomial ℤ) ^ 2)).mul hs
  rw [← hp, he (2 * d) le_rfl]
  exact z2 d n (by dsimp [n]; omega)

end OMA.A266883Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a266883.main := by
  intro d
  rw [OMA.A266883Proof.expansion_eq_support]
  constructor
  · intro h
    exact OMA.A266883Proof.supportCoeff_of_mem d ((OMA.A266883Proof.support_iff d).mp h)
  · intro h
    exact OMA.A266883Proof.supportCoeff_of_not_mem d
      (fun hm => h ((OMA.A266883Proof.support_iff d).mpr hm))
