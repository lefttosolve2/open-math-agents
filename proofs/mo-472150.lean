import OMAStatements.S_mo_472150
import Mathlib

/-!
# Divisor sums of the Jordan totient function (MathOverflow 472150)

Proves `∑ d ∈ n.divisors, jordan k d = (n : ℚ) ^ k` for all `k` and `n > 0`:
- `k = 0`: `jordan 0 1 = 1` and `jordan 0 d = 0` for `d > 1` (since `d.primeFactors` is nonempty).
- `k ≥ 1`: proves multiplicativity `jordan_mul` on coprime factors, evaluates prime powers
  `∑ i ≤ e, jordan k (p^i) = (p^k)^e` by telescoping, and inducts on `n` by splitting off
  `p^e ‖ n` (`p = n.minFac`) via a direct divisor bijection `prod_divisors_sum`.
-/

private lemma jordan_one (k : ℕ) : OMA.S_mo_472150.jordan k 1 = 1 := by
  simp [OMA.S_mo_472150.jordan]

private lemma jordan_mul {k a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b) :
    OMA.S_mo_472150.jordan k (a * b) =
      OMA.S_mo_472150.jordan k a * OMA.S_mo_472150.jordan k b := by
  unfold OMA.S_mo_472150.jordan
  rw [Nat.primeFactors_mul ha.ne' hb.ne',
    Finset.prod_union (Nat.Coprime.disjoint_primeFactors hcop)]
  push_cast
  rw [mul_pow]
  ring

private lemma jordan_prime_pow_sum {k p : ℕ} (hp : p.Prime) (e : ℕ) :
    (∑ i ∈ Finset.range (e + 1), OMA.S_mo_472150.jordan k (p ^ i)) = ((p : ℚ) ^ k) ^ e := by
  induction e with
  | zero => simp [jordan_one]
  | succ e ih =>
    rw [Finset.sum_range_succ, ih]
    unfold OMA.S_mo_472150.jordan
    rw [Nat.primeFactors_pow p (by omega : e + 1 ≠ 0), hp.primeFactors, Finset.prod_singleton]
    have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    push_cast
    rw [pow_add, pow_one, mul_pow]
    field_simp [hp0]
    ring

private lemma prod_divisors_sum {a b : ℕ} (ha : 0 < a) (hb : 0 < b) (hcop : Nat.Coprime a b)
    (f : ℕ → ℚ) :
    (∑ d ∈ (a * b).divisors, f d) = ∑ x ∈ a.divisors, ∑ y ∈ b.divisors, f (x * y) := by
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => xy.1 * xy.2) ?_ ?_ ?_ (fun _ _ => rfl)
  · rintro ⟨x, y⟩ hxy
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at hxy
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul hxy.1.1 hxy.2.1, (mul_pos ha hb).ne'⟩
  · rintro ⟨x₁, y₁⟩ h1 ⟨x₂, y₂⟩ h2 heq
    rw [Finset.mem_product, Nat.mem_divisors, Nat.mem_divisors] at h1 h2
    have hcop12 : Nat.Coprime x₁ y₂ := hcop.coprime_dvd_left h1.1.1 |>.coprime_dvd_right h2.2.1
    have hcop21 : Nat.Coprime x₂ y₁ := hcop.coprime_dvd_left h2.1.1 |>.coprime_dvd_right h1.2.1
    have hx12 : x₁ ∣ x₂ := hcop12.dvd_of_dvd_mul_right ⟨y₁, heq.symm⟩
    have hx21 : x₂ ∣ x₁ := hcop21.dvd_of_dvd_mul_right ⟨y₂, heq⟩
    have hxeq : x₁ = x₂ := Nat.dvd_antisymm hx12 hx21
    have hxpos : 0 < x₁ := Nat.pos_of_dvd_of_pos h1.1.1 ha
    have hyeq : y₁ = y₂ := mul_left_cancel₀ hxpos.ne' (hxeq ▸ heq)
    exact Prod.ext hxeq hyeq
  · intro d hd
    rw [Nat.mem_divisors] at hd
    let x := Nat.gcd d a
    have hxd : x ∣ d := Nat.gcd_dvd_left d a
    have hxa : x ∣ a := Nat.gcd_dvd_right d a
    let y := d / x
    have hxy : x * y = d := Nat.mul_div_cancel' hxd
    have hyb : y ∣ b := by
      have hcop_ya : Nat.Coprime y (a / x) := by
        have hxpos : 0 < x := Nat.gcd_pos_of_pos_right d ha
        have hcd : Nat.Coprime (d / x) (a / x) := Nat.coprime_div_gcd_div_gcd hxpos
        exact hcd
      have hmul_dvd : y * x ∣ (a / x * x) * b := by
        calc y * x = d := by rw [mul_comm]; exact hxy
          _ ∣ a * b := hd.1
          _ = (a / x * x) * b := by rw [Nat.div_mul_cancel hxa]
      have h1 : y * x ∣ (a / x * b) * x := by
        simpa [mul_assoc, mul_comm, mul_left_comm] using hmul_dvd
      have hxpos : 0 < x := Nat.gcd_pos_of_pos_right d ha
      have hy_dvd : y ∣ (a / x) * b := Nat.dvd_of_mul_dvd_mul_right hxpos h1
      exact hcop_ya.dvd_of_dvd_mul_left hy_dvd
    refine ⟨(x, y), Finset.mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hxa, ha.ne'⟩,
      Nat.mem_divisors.mpr ⟨hyb, hb.ne'⟩⟩, hxy⟩

private lemma prime_pow_divisors_sum {p e : ℕ} (hp : p.Prime) (f : ℕ → ℚ) :
    (∑ x ∈ (p ^ e).divisors, f x) = ∑ i ∈ Finset.range (e + 1), f (p ^ i) := by
  symm
  refine Finset.sum_bij (fun i _ => p ^ i) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro i hi
    rw [Finset.mem_range] at hi
    exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_pow p (by omega), (pow_pos hp.pos e).ne'⟩
  · intro i _ j _ hij
    exact Nat.pow_right_injective hp.one_lt hij
  · intro x hx
    rw [Nat.mem_divisors] at hx
    obtain ⟨i, hi, rfl⟩ := (Nat.dvd_prime_pow hp).mp hx.1
    exact ⟨i, Finset.mem_range.mpr (by omega), rfl⟩

theorem OMA.solution : type_of% @OMA.S_mo_472150.main := by
  intro k n hn
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have h1 : (1 : ℕ) ∈ n.divisors := Nat.one_mem_divisors.mpr hn.ne'
    rw [← Finset.add_sum_erase _ _ h1, jordan_one]
    have hrest : ∑ d ∈ n.divisors.erase 1, OMA.S_mo_472150.jordan 0 d = 0 := by
      refine Finset.sum_eq_zero fun d hd => ?_
      obtain ⟨hd1, hdmem⟩ := Finset.mem_erase.mp hd
      have hdpos : 0 < d := Nat.pos_of_mem_divisors hdmem
      have hne : d.primeFactors.Nonempty :=
        Nat.nonempty_primeFactors.mpr (by omega)
      obtain ⟨p, hp⟩ := hne
      unfold OMA.S_mo_472150.jordan
      rw [← Finset.mul_prod_erase _ _ hp]
      simp
    linarith [show ((n : ℚ) ^ 0) = 1 by simp]
  · induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hn) with h1 | hn1
      · rw [← h1]; simp [jordan_one]
      · let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpdvd : p ∣ n := Nat.minFac_dvd n
        let e := n.factorization p
        have he : 0 < e := hp.factorization_pos_of_dvd (by omega) hpdvd
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        let m := n / p ^ e
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) (pow_pos hp.pos e)
        have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
        have hndvd : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn.ne'
        have hcop : Nat.Coprime (p ^ e) m :=
          (hp.coprime_iff_not_dvd.mpr hndvd).pow_left e
        have hm_lt : m < n := by
          have h1 : 1 < p ^ e := one_lt_pow₀ hp.one_lt he.ne'
          calc m = 1 * m := (one_mul m).symm
            _ < p ^ e * m := Nat.mul_lt_mul_of_pos_right h1 hm_pos
            _ = n := hnm
        rw [← hnm, prod_divisors_sum (pow_pos hp.pos e) hm_pos hcop]
        have hmul_sum : (∑ x ∈ (p ^ e).divisors, ∑ y ∈ m.divisors,
              OMA.S_mo_472150.jordan k (x * y)) =
            (∑ x ∈ (p ^ e).divisors, OMA.S_mo_472150.jordan k x) *
              (∑ y ∈ m.divisors, OMA.S_mo_472150.jordan k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x hx => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y hy => ?_
          have hxpos : 0 < x := Nat.pos_of_mem_divisors hx
          have hypos : 0 < y := Nat.pos_of_mem_divisors hy
          have hxycop : Nat.Coprime x y :=
            hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors hx) |>.coprime_dvd_right
              (Nat.dvd_of_mem_divisors hy)
          exact jordan_mul hxpos hypos hxycop
        rw [hmul_sum, prime_pow_divisors_sum hp, jordan_prime_pow_sum hp e, ih m hm_lt hm_pos]
        push_cast
        rw [← pow_mul, mul_comm k e, pow_mul, ← mul_pow]
