import OMAReductions.R_Erdos396_erdos_396_R44
import Mathlib

/-!
# Step Erdos396.erdos_396.R44.H1

`H1` of reduction `Erdos396.erdos_396.R44` splits into three independent obligations,
each proved here on its own:

* **PF** (`R44PF.PF`) — the exact `p`-free central-binomial quotient reduction
  `v_p(C(2n,n)) = v_p(C(2n/p^v_p(n), n/p^v_p(n)))`, from Kummer's carry count in the
  `Nat.factorization_choose'` form (a reindexing `i = j + v_p(n)` of the filtered `Ico`).
* **ZT** (`OMA.R44ZT.ZT`) — the zero-tail falling-factorial valuation split
  `k < p^v_p(n) → v_p((n)_{k+1}) = v_p(n) + v_p(k!)`.
* **PEN** (`H1_conjunct3`) — the zero-tail prime-power penalty
  `(n)_{k+1} ∣ C(2n,n) → k < p^v_p(n) → p^(2v_p(n)+v_p(k!)) ≤ 2n`, which consumes PF and ZT
  (the carry bound `v_p(C(2n,n)) ≤ log_p(2n)` is `Nat.factorization_choose_le_log`).

Assembly: `H1` is the conjunction of `∀ p k n, prime p → k < n → (PF ∧ (ZT under k < p^v_p(n)))`
and the `A ↔ (B ∧ A)` penalty clause; the final theorem `OMA.solution` is the `H1` type verbatim.
The file contains no placeholders and no decision procedure calls.
-/

/-
Copyright 2026 The OMA swarm authors.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Zero-tail falling-factorial valuation formula (Erdős Problem 396, reduction `R44`, conjunct ZT)

For a prime `p` and `k < p ^ n.factorization p` we prove

  `(n.descFactorial (k + 1)).factorization p
     = n.factorization p + (k.factorial).factorization p`.

The hypothesis says that `k` is strictly smaller than the full `p`-part `p ^ v_p(n)` of `n`.
Writing `n.descFactorial (k + 1) = n * (n - 1) * ⋯ * (n - k)`, for every `1 ≤ j ≤ k` the
numbers `j` and `n - j` have the *same* `p`-adic valuation: `n = (n - j) + j` and `p ^ v_p(n)`
divides `n` while `j < p ^ v_p(n)`, so `v_p(j) < v_p(n)`; if the two valuations of `n - j`
and `j` differed, then `v_p` of their sum would be the smaller one, contradicting
`v_p(j) < v_p(n)`.  Hence the falling factorial contributes `v_p(n)` from the top factor and
`∑_{j=1}^{k} v_p(j) = v_p(k!)` from the tail.
-/

namespace OMA.R44ZT

/-- **Adding numbers of different `p`-adic valuation.**  If `v_p x < v_p y` then
`v_p (x + y) = v_p x`: the summand of larger valuation cannot change the residue modulo the
next power of `p`. -/
lemma factorization_add_of_lt {p x y : ℕ} (hp : p.Prime) (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.factorization p < y.factorization p) :
    (x + y).factorization p = x.factorization p := by
  have hxy : x + y ≠ 0 := by positivity
  refine le_antisymm ?_ ?_
  · -- `p ^ (v_p x + 1)` does not divide `x + y`, since it does divide `y` but not `x`.
    by_contra hle
    have hlt : x.factorization p < (x + y).factorization p := not_le.mp hle
    have h1 : p ^ (x.factorization p + 1) ∣ x + y :=
      (hp.pow_dvd_iff_le_factorization hxy).mpr hlt
    have h2 : p ^ (x.factorization p + 1) ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy).mpr (by omega)
    have h3 : p ^ (x.factorization p + 1) ∣ x := by
      have hsub := Nat.dvd_sub h1 h2
      simpa using hsub
    have := (hp.pow_dvd_iff_le_factorization hx).mp h3
    omega
  · -- `p ^ (v_p x)` divides both summands.
    have h1 : p ^ x.factorization p ∣ x :=
      (hp.pow_dvd_iff_le_factorization hx).mpr le_rfl
    have h2 : p ^ x.factorization p ∣ y :=
      (hp.pow_dvd_iff_le_factorization hy).mpr h.le
    exact (hp.pow_dvd_iff_le_factorization hxy).mp (dvd_add h1 h2)

/-- **Tail invariance.**  If `0 < j ≤ n` and `j < p ^ v_p(n)`, then `v_p (n - j) = v_p j`.

Indeed `n = (n - j) + j`, `v_p j < v_p n`, and `v_p` of a sum with unequal valuations is the
minimum, which must be `v_p n` on the one hand but `< v_p n` on the other unless the two
valuations coincide. -/
lemma factorization_sub_eq {p n j : ℕ} (hp : p.Prime) (hj0 : 0 < j)
    (hjn : j < n) (hja : j < p ^ n.factorization p) :
    (n - j).factorization p = j.factorization p := by
  have hjn' : j ≤ n := by omega
  have hnj : n - j ≠ 0 := by omega
  have hnotdvd : ¬ p ^ n.factorization p ∣ j := by
    intro hd
    have hle := Nat.le_of_dvd hj0 hd
    omega
  have hlt : j.factorization p < n.factorization p := by
    by_contra hle
    exact hnotdvd ((hp.pow_dvd_iff_le_factorization (by omega)).mpr (not_lt.mp hle))
  rcases lt_trichotomy ((n - j).factorization p) (j.factorization p) with h1 | h1 | h1
  · -- `v_p (n - j) < v_p j` would force `v_p n = v_p (n - j) < v_p j < v_p n`.
    have hadd := factorization_add_of_lt hp hnj (by omega) h1
    rw [Nat.sub_add_cancel hjn'] at hadd
    omega
  · exact h1
  · -- `v_p j < v_p (n - j)` would force `v_p n = v_p j < v_p n`.
    have hadd := factorization_add_of_lt hp (by omega) hnj h1
    rw [Nat.add_sub_cancel' hjn'] at hadd
    omega

/-- `n.descFactorial k` as a product of the top `k` factors `n, n - 1, …, n - k + 1`. -/
lemma descFactorial_eq_prod {n k : ℕ} (h : k ≤ n) :
    n.descFactorial k = ∏ j ∈ Finset.range k, (n - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih (by omega), Finset.prod_range_succ, Nat.mul_comm]

/-- **Zero-tail falling-factorial valuation formula** (conjunct `ZT` of `R44.H1`). -/
theorem ZT (p k n : ℕ) (hp : p.Prime) (hk : k < p ^ n.factorization p) :
    (Nat.descFactorial n (k + 1)).factorization p =
      n.factorization p + (k.factorial).factorization p := by
  rcases Nat.eq_zero_or_pos k with hk0 | hkpos
  · subst hk0
    simp
  have hn : n ≠ 0 := by
    rintro rfl
    simp at hk
    omega
  have hdvd : p ^ n.factorization p ∣ n :=
    (hp.pow_dvd_iff_le_factorization hn).mpr le_rfl
  have hkn : k < n := by
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd
    omega
  rw [descFactorial_eq_prod (by omega)]
  have hne : ∀ j ∈ Finset.range (k + 1), n - j ≠ 0 := by
    intro j hj
    simp only [Finset.mem_range] at hj
    omega
  rw [Nat.factorization_prod_apply hne, Finset.sum_range_succ']
  have hterm : ∀ i ∈ Finset.range k,
      (n - (i + 1)).factorization p = (i + 1).factorization p := by
    intro i hi
    simp only [Finset.mem_range] at hi
    exact factorization_sub_eq hp (by omega) (by omega) (by omega)
  rw [Finset.sum_congr rfl hterm]
  have h0 : (n - 0).factorization p = n.factorization p := by simp
  rw [h0]
  have hne' : ∀ i ∈ Finset.range k, i + 1 ≠ 0 := by
    intro i _
    omega
  have hsum : (∑ i ∈ Finset.range k, (i + 1).factorization p) = (k.factorial).factorization p := by
    rw [← Finset.prod_range_add_one_eq_factorial k]
    exact (Nat.factorization_prod_apply hne').symm
  rw [hsum, Nat.add_comm]

end OMA.R44ZT

/-
  R44.H1, conjunct `PF`: the exact `p`-free central-binomial quotient reduction.

  `(n.centralBinom).factorization p = ((n / p ^ n.factorization p).centralBinom).factorization p`

  Proof: Kummer/Legendre in the `Nat.factorization_choose'` form,
  `v_p(centralBinom n) = #{i ∈ Ico 1 b | p ^ i ≤ 2 * (n % p ^ i)}` for `b > log_p (2 * n)`.
  For `a = v_p(n)`, `m = n / p ^ a` (so `n = p ^ a * m`) and `i = j + a` (`j ≥ 1`),
  `n % p ^ (j + a) = p ^ a * (m % p ^ j)`, hence the `i`-th membership condition is
  equivalent to the `j`-th one for the quotient; the indices `i ≤ a` never contribute.
-/

namespace R44PF

open Nat

/-- Arithmetic core: if `n = p ^ a * m` and `1 ≤ j`, the `(j + a)`-th base-`p` membership
condition for `n` is the `j`-th one for `m`. -/
lemma mod_pow_shift {p n m a j : ℕ} (hp : p.Prime) (hn : n = p ^ a * m) :
    (p ^ (j + a) ≤ 2 * (n % p ^ (j + a)) ↔ p ^ j ≤ 2 * (m % p ^ j)) := by
  have hpj : p ^ (j + a) = p ^ a * p ^ j := by rw [Nat.pow_add, Nat.mul_comm]
  have hmod : n % p ^ (j + a) = p ^ a * (m % p ^ j) := by
    rw [hn, hpj, Nat.mul_mod_mul_left]
  have hassoc : 2 * (p ^ a * (m % p ^ j)) = p ^ a * (2 * (m % p ^ j)) := by
    rw [Nat.mul_left_comm]
  rw [hmod, hpj, hassoc]
  exact ⟨fun h => Nat.le_of_mul_le_mul_left h (Nat.pow_pos hp.pos : 0 < p ^ a),
    fun h => Nat.mul_le_mul_left (p ^ a) h⟩

/-- The exact `p`-free central-binomial quotient reduction. -/
lemma PF (p k n : ℕ) (hp : p.Prime) (hkn : k < n) :
    (n.centralBinom).factorization p =
      ((n / p ^ n.factorization p).centralBinom).factorization p := by
  have hn0 : n ≠ 0 := by omega
  set a := n.factorization p with ha
  set m := n / p ^ a with hm
  have hdvd : p ^ a ∣ n := (hp.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have hn_eq : n = p ^ a * m := by rw [hm, Nat.mul_div_cancel' hdvd]
  set L := Nat.log p (2 * n) with hL
  have hmle : m ≤ n := by rw [hm]; exact Nat.div_le_self _ _
  have hLm : Nat.log p (2 * m) ≤ L := by
    rw [hL]; exact Nat.log_mono_right (Nat.mul_le_mul_left 2 hmle)
  -- the `n`-side cardinality, with a bound large enough to absorb the shift by `a`
  have hA : (n.centralBinom).factorization p
      = ((Finset.Ico 1 (L + 1 + a)).filter (fun i => p ^ i ≤ 2 * (n % p ^ i))).card := by
    have h := Nat.factorization_choose' (p := p) (n := n) (k := n) (b := L + 1 + a) hp (by
      rw [hL, ← two_mul]; omega)
    have h2 : (n + n).choose n = n.centralBinom := by
      rw [Nat.centralBinom, two_mul]
    rw [h2] at h
    rw [h]
    congr 1
    exact Finset.filter_congr (fun i _ => by omega)
  -- the quotient-side cardinality
  have hB : (m.centralBinom).factorization p
      = ((Finset.Ico 1 (L + 1)).filter (fun j => p ^ j ≤ 2 * (m % p ^ j))).card := by
    have h := Nat.factorization_choose' (p := p) (n := m) (k := m) (b := L + 1) hp (by
      rw [← two_mul]; omega)
    have h2 : (m + m).choose m = m.centralBinom := by
      rw [Nat.centralBinom, two_mul]
    rw [h2] at h
    rw [h]
    congr 1
    exact Finset.filter_congr (fun i _ => by omega)
  rw [hA, hB]
  -- the two filtered cardinalities agree: shift `j ↦ j + a`
  symm
  apply Finset.card_bij (fun j _ => j + a)
  · intro j hj
    simp only [Finset.mem_filter, Finset.mem_Ico] at hj ⊢
    obtain ⟨⟨hj1, hj2⟩, hj3⟩ := hj
    exact ⟨⟨by omega, by omega⟩, (mod_pow_shift hp hn_eq).mpr hj3⟩
  · intro j1 _ j2 _ heq
    omega
  · intro z hz
    simp only [Finset.mem_filter, Finset.mem_Ico] at hz
    obtain ⟨⟨hz1, hz2⟩, hz3⟩ := hz
    have hza : a + 1 ≤ z := by
      rcases Nat.lt_or_ge a z with h | h
      · omega
      · exfalso
        have hdvd' : p ^ z ∣ n := (Nat.pow_dvd_pow p h).trans hdvd
        have hmod0 : n % p ^ z = 0 := Nat.mod_eq_zero_of_dvd hdvd'
        rw [hmod0] at hz3
        have hpos : 0 < p ^ z := Nat.pow_pos hp.pos
        omega
    refine ⟨z - a, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have hzz : z - a + a = z := Nat.sub_add_cancel (by omega)
    have key := mod_pow_shift (p := p) (n := n) (m := m) (a := a) (j := z - a) hp hn_eq
    rw [hzz] at key
    exact key.mp hz3

/-- `k`-free (valuation-only) form: the same identity with no `k < n` hypothesis. -/
lemma PF' (p n : ℕ) (hp : p.Prime) :
    (n.centralBinom).factorization p =
      ((n / p ^ n.factorization p).centralBinom).factorization p := by
  rcases n with _ | n
  · simp [Nat.centralBinom]
  · exact PF p 0 (n + 1) hp (Nat.succ_pos n)

end R44PF


/-
# R44.H1 — the zero-tail exponential penalty (third conjunct)

`H1`'s third conjunct is `A ↔ (B ∧ A)` where
`A = n.descFactorial (k+1) ∣ n.centralBinom` and
`B = ∀ p prime, k < p ^ v_p(n) → p ^ (2 * v_p(n) + v_p(k!)) ≤ 2 * n`.
The `←` direction is `And.left`; the content is `A → B`, proved here.

Inputs (assumed as hypotheses so this file is self-contained):
* `zt` : the zero-tail falling-factorial valuation split
         `v_p((n)_{k+1}) = v_p(n) + v_p(k!)` for `k < p ^ v_p(n)`;
* `PF` : the `p`-free central-binomial valuation identity
         `v_p(C(2n,n)) = v_p(C(2m,m))`, `m = n / p ^ v_p(n)`.

The `carry` bound `v_p(C(2n,n)) ≤ log_p (2n)` of the task brief is *discharged*
here from Mathlib (`Nat.factorization_choose_le_log`), not assumed.

NOTE for the H1 assembly: the penalty is **not** derivable from `zt` and `carry`
alone.  `zt` + divisibility only give `v_p(n) + v_p(k!) ≤ log_p (2n)`, while
`2 * v_p(n) + v_p(k!) ≤ log_p (2n)` is needed.  The missing copy of `v_p(n)`
comes from applying `carry` to the `p`-free part `m = n / p ^ v_p(n)` and
shifting the logarithm: `log_p (2n) = v_p(n) + log_p (2m)`.  So `PF` is a
genuine third input (conjunct 1 of `H1`).
-/

namespace OMA.R_Erdos396_erdos_396_R44

/-- `log_p (p ^ a * x) = a + log_p x` for `p ≥ 2`, `x > 0`. -/
theorem Nat.log_mul_pow_self {p : ℕ} (hp : 2 ≤ p) (a x : ℕ) (hx : 0 < x) :
    Nat.log p (p ^ a * x) = a + Nat.log p x := by
  induction a with
  | zero => simp
  | succ a ih =>
    have hx0 : p ^ a * x ≠ 0 :=
      Nat.mul_ne_zero (pow_ne_zero a (by omega)) hx.ne'
    have h1 : p ^ (a + 1) * x = (p ^ a * x) * p := by ring
    rw [h1, Nat.log_mul_base (by omega) hx0, ih]
    omega

/-- `p ^ v_p(n)` divides `n`. -/
theorem Nat.pow_factorization_dvd_self {p n : ℕ} (hp : p.Prime) :
    p ^ n.factorization p ∣ n := by
  rcases eq_or_ne n 0 with h | hn0
  · simp [h]
  refine (Nat.factorization_le_iff_dvd (pow_ne_zero _ hp.ne_zero) hn0).mp ?_
  rw [hp.factorization_pow]
  intro q
  rw [Finsupp.single_apply]
  split_ifs with hq
  · subst hq
    exact le_rfl
  · exact Nat.zero_le _

/-- The `carry` bound: `v_p(C(2n,n)) ≤ log_p (2n)`, discharged from Mathlib. -/
theorem carry_of_mathlib : ∀ (p n : ℕ), p.Prime →
    (n.centralBinom).factorization p ≤ Nat.log p (2 * n) :=
  fun _ _ _ => Nat.factorization_choose_le_log

/-- **R44.H1, penalty conjunct.**  If `(n)_{k+1} ∣ C(2n,n)` and `k < p ^ v_p(n)`
then `p ^ (2 * v_p(n) + v_p(k!)) ≤ 2 * n`.

`carry` is the logarithmic carry bound for the central binomial coefficient. -/
theorem PEN_core
    (zt : ∀ (p k n : ℕ), p.Prime → k < p ^ n.factorization p →
      (Nat.descFactorial n (k + 1)).factorization p
        = n.factorization p + (k.factorial).factorization p)
    (carry : ∀ (p n : ℕ), p.Prime →
      (n.centralBinom).factorization p ≤ Nat.log p (2 * n))
    (PF : ∀ (p n : ℕ), p.Prime →
      (n.centralBinom).factorization p
        = ((n / p ^ n.factorization p).centralBinom).factorization p) :
    ∀ (k n : ℕ), k < n → Nat.descFactorial n (k + 1) ∣ n.centralBinom →
      ∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
        p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n := by
  intro k n hkn hdvd p hp hpk
  have hn0 : n ≠ 0 := by omega
  have hD0 : Nat.descFactorial n (k + 1) ≠ 0 := (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hC0 : n.centralBinom ≠ 0 := Nat.centralBinom_ne_zero n
  set a := n.factorization p with ha
  set b := (k.factorial).factorization p with hb
  set m := n / p ^ a with hm
  -- Step 1: divisibility gives the valuation inequality; `zt` identifies the left side.
  have hle : a + b ≤ (n.centralBinom).factorization p := by
    rw [← zt p k n hp hpk]
    exact Nat.factorization_le_factorization_of_dvd_right hdvd hD0 hC0
  -- Step 2: pass to the `p`-free part.
  rw [PF p n hp] at hle
  -- Step 3: the `carry` bound, applied to the `p`-free part.
  have hcarry : (m.centralBinom).factorization p ≤ Nat.log p (2 * m) := carry p m hp
  -- Step 4: shift the logarithm.
  have hdiv : p ^ a ∣ n := by
    rw [ha]
    exact Nat.pow_factorization_dvd_self hp
  have hn_eq : p ^ a * m = n := by
    rw [hm, mul_comm]
    exact Nat.div_mul_cancel hdiv
  have hm0 : m ≠ 0 := by
    intro h
    rw [h, mul_zero] at hn_eq
    omega
  have hx : 0 < 2 * m := by omega
  have hlog : Nat.log p (2 * n) = a + Nat.log p (2 * m) := by
    have h2n : 2 * n = p ^ a * (2 * m) := by
      rw [← hn_eq]
      ring
    rw [h2n, Nat.log_mul_pow_self (by have := hp.two_le; omega) a (2 * m) hx]
  -- Step 5: exponent bookkeeping.
  have hsum : a + b ≤ Nat.log p (2 * m) := le_trans hle hcarry
  have hfin : 2 * a + b ≤ Nat.log p (2 * n) := by
    rw [hlog]
    omega
  calc p ^ (2 * n.factorization p + (k.factorial).factorization p)
      = p ^ (2 * a + b) := by rw [ha, hb]
    _ ≤ p ^ Nat.log p (2 * n) := pow_le_pow_right₀ hp.one_lt.le hfin
    _ ≤ 2 * n := Nat.pow_log_le_self p (by omega)

/-- **R44.H1, penalty conjunct, self-contained.**  The carry bound is discharged
from Mathlib, so the only inputs are `zt` (conjunct 2 of `H1`) and `PF` (conjunct 1). -/
theorem PEN
    (zt : ∀ (p k n : ℕ), p.Prime → k < p ^ n.factorization p →
      (Nat.descFactorial n (k + 1)).factorization p
        = n.factorization p + (k.factorial).factorization p)
    (PF : ∀ (p n : ℕ), p.Prime →
      (n.centralBinom).factorization p
        = ((n / p ^ n.factorization p).centralBinom).factorization p) :
    ∀ (k n : ℕ), k < n → Nat.descFactorial n (k + 1) ∣ n.centralBinom →
      ∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
        p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n :=
  PEN_core zt carry_of_mathlib PF

/-- **`H1`'s third conjunct, verbatim shape**:
`A ↔ (B ∧ A)`, i.e. the divisibility is equivalent to the penalty together with itself.
Only the forward direction carries content (`PEN`); the reverse is `And.left`. -/
theorem H1_conjunct3
    (zt : ∀ (p k n : ℕ), p.Prime → k < p ^ n.factorization p →
      (Nat.descFactorial n (k + 1)).factorization p
        = n.factorization p + (k.factorial).factorization p)
    (PF : ∀ (p n : ℕ), p.Prime →
      (n.centralBinom).factorization p
        = ((n / p ^ n.factorization p).centralBinom).factorization p) :
    ∀ k n : ℕ, k < n →
      (Nat.descFactorial n (k + 1) ∣ n.centralBinom ↔
        (∀ p : ℕ, p.Prime → k < p ^ n.factorization p →
          p ^ (2 * n.factorization p + (k.factorial).factorization p) ≤ 2 * n) ∧
        Nat.descFactorial n (k + 1) ∣ n.centralBinom) := by
  intro k n hkn
  exact ⟨fun hdvd => ⟨PEN zt PF k n hkn hdvd, hdvd⟩, fun h => h.2⟩

end OMA.R_Erdos396_erdos_396_R44

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R44.H1 := by
  refine ⟨?_, ?_⟩
  · intro p k n hp hkn
    exact ⟨R44PF.PF p k n hp hkn, fun hk => OMA.R44ZT.ZT p k n hp hk⟩
  · intro k n hkn
    exact OMA.R_Erdos396_erdos_396_R44.H1_conjunct3
      (fun p k n hp hk => OMA.R44ZT.ZT p k n hp hk)
      (fun p n hp => by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h
          simp [Nat.centralBinom]
        · exact R44PF.PF p 0 n hp h)
      k n hkn
