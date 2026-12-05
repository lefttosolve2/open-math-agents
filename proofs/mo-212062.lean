import OMAStatements.S_mo_212062
import Mathlib

namespace OMA212062

/-- Coefficients: divisible by every prime `p ≤ j`, at least `2 ^ (j * j)`. -/
def c (j : ℕ) : ℕ := j.factorial * 2 ^ (j * j)

/-- Truncated sum. -/
def S (M n : ℕ) : ℕ := ∑ j ∈ Finset.range M, c j * (n / 2 ^ j)

/-- The sequence `a n = ∑_j c j * ⌊n / 2 ^ j⌋`. -/
def a (n : ℕ) : ℕ := S (n + 1) n

lemma S_eq {M M' n : ℕ} (h : n < 2 ^ M) (hM : M ≤ M') : S M' n = S M n := by
  unfold S
  symm
  apply Finset.sum_subset (Finset.range_mono hM)
  intro j _ hj
  have hj' : M ≤ j := by simpa using hj
  have h0 : n / 2 ^ j = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le h (Nat.pow_le_pow_right (by norm_num) hj'))
  rw [h0, mul_zero]

lemma a_eq {M n : ℕ} (h : n < 2 ^ M) : a n = S M n := by
  unfold a
  rcases le_total M (n + 1) with h1 | h1
  · exact S_eq h h1
  · exact (S_eq ((Nat.lt_succ_self n).trans Nat.lt_two_pow_self) h1).symm

lemma a_strictMono : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h2 : n + 1 < 2 ^ (n + 2) := (Nat.lt_succ_self (n + 1)).trans Nat.lt_two_pow_self
  have h1 : n < 2 ^ (n + 2) := (Nat.lt_succ_self n).trans h2
  rw [a_eq h1, a_eq h2]
  unfold S
  apply Finset.sum_lt_sum
  · intro j _
    exact Nat.mul_le_mul_left _ (Nat.div_le_div_right (Nat.le_succ n))
  · refine ⟨0, by simp, ?_⟩
    simp [c]

lemma a_periodic (p : ℕ) (hp : p.Prime) (n : ℕ) : a (n + p * 2 ^ p) ≡ a n [MOD p] := by
  have h2 : n + p * 2 ^ p < 2 ^ (n + p * 2 ^ p + 1) :=
    (Nat.lt_succ_self _).trans Nat.lt_two_pow_self
  have h1 : n < 2 ^ (n + p * 2 ^ p + 1) := lt_of_le_of_lt (Nat.le_add_right n _) h2
  rw [a_eq h1, a_eq h2]
  unfold S
  apply Nat.ModEq.sum
  intro j _
  rcases lt_or_ge j p with hj | hj
  · have ht : p * 2 ^ p = (p * 2 ^ (p - j)) * 2 ^ j := by
      rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hj.le]
    have hdiv : (n + p * 2 ^ p) / 2 ^ j = n / 2 ^ j + p * 2 ^ (p - j) := by
      rw [ht, Nat.add_mul_div_right _ _ (by positivity)]
    rw [hdiv]
    unfold Nat.ModEq
    rw [mul_add, show c j * (p * 2 ^ (p - j)) = p * (c j * 2 ^ (p - j)) by ring,
      Nat.add_mul_mod_self_left]
  · have hd : p ∣ c j := Dvd.dvd.mul_right ((Nat.Prime.dvd_factorial hp).2 hj) _
    exact (Nat.modEq_zero_iff_dvd.2 (hd.mul_right _)).trans
      (Nat.modEq_zero_iff_dvd.2 (hd.mul_right _)).symm

lemma a_superpoly (k : ℕ) : ∀ᶠ n : ℕ in Filter.atTop, n ^ k < a n := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (k + 1), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (k + 1) := by positivity
    omega
  have hLk : k + 1 ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  generalize Nat.log 2 n = L at hLk h1 h2
  rw [a_eq h1]
  have h3 : n ^ k ≤ 2 ^ ((L + 1) * k) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left h1.le k
  have h4 : (L + 1) * k < L * L := by nlinarith [Nat.mul_le_mul_right L hLk]
  have h5 : 2 ^ ((L + 1) * k) < 2 ^ (L * L) := Nat.pow_lt_pow_right (by norm_num) h4
  have h6 : 2 ^ (L * L) ≤ c L := by
    unfold c
    exact Nat.le_mul_of_pos_left _ (Nat.factorial_pos L)
  have h7 : c L ≤ c L * (n / 2 ^ L) :=
    Nat.le_mul_of_pos_right _ (Nat.div_pos h2 (by positivity))
  have h8 : c L * (n / 2 ^ L) ≤ S (L + 1) n := by
    unfold S
    exact Finset.single_le_sum (f := fun j => c j * (n / 2 ^ j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 (Nat.lt_succ_self L))
  omega

lemma cube_le_two_pow (L : ℕ) (hL : 10 ≤ L) : L ^ 3 ≤ 2 ^ L := by
  induction L, hL using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    rw [pow_succ 2 m]
    have e1 : 10 * (m * m) ≤ m * (m * m) := Nat.mul_le_mul_right (m * m) hm
    have e2 : 10 * m ≤ m * m := Nat.mul_le_mul_right m hm
    nlinarith

lemma c_le (j L : ℕ) (h : j ≤ L) : c j ≤ 2 ^ (2 * (L * L)) := by
  unfold c
  have h1 : j.factorial ≤ 2 ^ (j * j) := by
    calc j.factorial ≤ j ^ j := Nat.factorial_le_pow j
      _ ≤ (2 ^ j) ^ j := Nat.pow_le_pow_left Nat.lt_two_pow_self.le j
      _ = 2 ^ (j * j) := (pow_mul 2 j j).symm
  have h2 : j * j ≤ L * L := Nat.mul_le_mul h h
  calc j.factorial * 2 ^ (j * j) ≤ 2 ^ (j * j) * 2 ^ (j * j) := Nat.mul_le_mul_right _ h1
    _ = 2 ^ (j * j + j * j) := (pow_add 2 _ _).symm
    _ ≤ 2 ^ (2 * (L * L)) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma a_le (n L : ℕ) (h1 : n < 2 ^ (L + 1)) : a n ≤ 2 ^ (2 * (L * L) + 2 * L + 2) := by
  rw [a_eq h1]
  unfold S
  have hterm : ∀ j ∈ Finset.range (L + 1),
      c j * (n / 2 ^ j) ≤ 2 ^ (2 * (L * L)) * 2 ^ (L + 1) := by
    intro j hj
    have hj' : j ≤ L := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    exact Nat.mul_le_mul (c_le j L hj') ((Nat.div_le_self _ _).trans h1.le)
  have hs := Finset.sum_le_card_nsmul _ _ _ hterm
  rw [Finset.card_range, smul_eq_mul] at hs
  have h2 : L + 1 ≤ 2 ^ (L + 1) := Nat.lt_two_pow_self.le
  calc _ ≤ (L + 1) * (2 ^ (2 * (L * L)) * 2 ^ (L + 1)) := hs
    _ ≤ 2 ^ (L + 1) * (2 ^ (2 * (L * L)) * 2 ^ (L + 1)) := Nat.mul_le_mul_right _ h2
    _ = 2 ^ (2 * (L * L) + 2 * L + 2) := by
      rw [← pow_add, ← pow_add]
      congr 1
      ring

lemma a_subexp_nat (q : ℕ) (hq : 0 < q) : ∀ᶠ n : ℕ in Filter.atTop, a n < 2 ^ (n / q) := by
  rw [Filter.eventually_atTop]
  refine ⟨2 ^ (10 + 3 * q), fun n hn => ?_⟩
  have hn0 : n ≠ 0 := by
    have : 0 < 2 ^ (10 + 3 * q) := by positivity
    omega
  have hL1 : 10 + 3 * q ≤ Nat.log 2 n := Nat.le_log_of_pow_le (by norm_num) hn
  have h1 : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 hn0
  generalize Nat.log 2 n = L at hL1 h1 h2
  have h3 : L ^ 3 ≤ 2 ^ L := cube_le_two_pow L (by omega)
  have e1 : 2 * (L * L) + 2 * L + 3 ≤ 3 * (L * L) := by
    have : 10 * L ≤ L * L := Nat.mul_le_mul_right L (by omega)
    omega
  have h4 : (2 * (L * L) + 2 * L + 3) * q ≤ L ^ 3 := by
    calc (2 * (L * L) + 2 * L + 3) * q ≤ (3 * (L * L)) * q := Nat.mul_le_mul_right q e1
      _ = (L * L) * (3 * q) := by ring
      _ ≤ (L * L) * L := Nat.mul_le_mul_left _ (by omega)
      _ = L ^ 3 := by ring
  have h5 : 2 * (L * L) + 2 * L + 3 ≤ n / q :=
    (Nat.le_div_iff_mul_le hq).2 (h4.trans (h3.trans h2))
  calc a n ≤ 2 ^ (2 * (L * L) + 2 * L + 2) := a_le n L h1
    _ < 2 ^ (n / q) := Nat.pow_lt_pow_right (by norm_num) (by omega)

lemma a_subexp (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in Filter.atTop, (a n : ℝ) < (1 + ε) ^ n := by
  obtain ⟨q, hq⟩ := pow_unbounded_of_one_lt (2 : ℝ) (show (1 : ℝ) < 1 + ε by linarith)
  have hq0 : 0 < q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h
      norm_num at hq
    · exact h
  filter_upwards [a_subexp_nat q hq0] with n hn
  have h1 : (a n : ℝ) < (2 : ℝ) ^ (n / q) := by exact_mod_cast hn
  have h2 : (2 : ℝ) ^ (n / q) ≤ ((1 + ε) ^ q) ^ (n / q) :=
    pow_le_pow_left₀ (by norm_num) hq.le _
  have h3 : ((1 + ε) ^ q) ^ (n / q) = (1 + ε) ^ (q * (n / q)) := (pow_mul _ _ _).symm
  have h4 : (1 + ε) ^ (q * (n / q)) ≤ (1 + ε) ^ n :=
    pow_le_pow_right₀ (by linarith) (Nat.mul_div_le n q)
  rw [h3] at h2
  linarith

end OMA212062

theorem OMA.solution : type_of% @OMA.S_mo_212062.main := by
  refine ⟨OMA212062.a, OMA212062.a_strictMono, OMA212062.a_superpoly, OMA212062.a_subexp, 0, ?_⟩
  intro p _ hp
  exact ⟨p * 2 ^ p, Nat.mul_pos hp.pos (by positivity), OMA212062.a_periodic p hp⟩
