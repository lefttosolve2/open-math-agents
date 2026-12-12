import OMAReductions.R_oeis_a228947_R1_H3_R1_H1_R1

-- Reduction oeis-a228947.R1.H3.R1.H1.R1.H2.R1 of step oeis-a228947.R1.H3.R1.H1.R1.H2
-- Credit: @para1lel

namespace OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H2_R1

private def contributors (m : ℕ) : Finset ℕ :=
  m.primeFactors.filter fun p => p % 3 = 1 ∧ m.factorization p % 3 = 1

private theorem prime_three : Nat.Prime 3 := by decide

private theorem positive_geometric_sum (p k : ℕ) : 0 < ∑ i ∈ Finset.range (k + 1), p ^ i := by
  have h := Finset.single_le_sum (f := fun i => p ^ i) (fun _ _ => Nat.zero_le _)
    (Finset.mem_range.mpr (Nat.succ_pos k) : 0 ∈ Finset.range (k + 1))
  exact Nat.lt_of_lt_of_le Nat.zero_lt_one (by simpa only [pow_zero] using h)

private theorem geometric_valuation (p k : ℕ) (hp : 1 < p) :
    (∑ i ∈ Finset.range (2 * k + 1), p ^ i).factorization 3 =
      if p % 3 = 1 then (2 * k + 1).factorization 3 else 0 := by
  let S := ∑ i ∈ Finset.range (2 * k + 1), p ^ i
  change S.factorization 3 = _
  by_cases h : p % 3 = 1
  · rw [if_pos h]
    let _ : Fact (Nat.Prime 3) := ⟨prime_three⟩
    have hdiv : 3 ∣ p - 1 := by omega
    have hnot : ¬ 3 ∣ p := by omega
    have hpow := padicValNat.pow_sub_pow (p := 3) (x := p) (y := 1)
      (by decide : Odd 3) hp hdiv hnot (n := 2 * k + 1) (by omega)
    have hprod : S * (p - 1) = p ^ (2 * k + 1) - 1 :=
      geom_sum_mul_of_one_le (Nat.le_of_lt hp) _
    rw [← Nat.factorization_def _ prime_three, ← Nat.factorization_def _ prime_three,
      ← Nat.factorization_def _ prime_three, one_pow, ← hprod,
      Nat.factorization_mul (positive_geometric_sum p (2 * k)).ne' (by omega),
      Finsupp.add_apply] at hpow
    exact Nat.add_right_cancel (hpow.trans (Nat.add_comm _ _))
  · rw [if_neg h]
    have hm : S % 3 = 1 :=
      OMA.R_oeis_a228947_R1_H3_R1_H1_R1.AuxW4.geom_even_mod_three (by omega) k
    exact Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 3 ∣ S)

private theorem sigma_valuation_here {m p : ℕ} (hm : m ≠ 0)
    (hp : p ∈ m.primeFactors) (hp1 : p % 3 = 1) (honly : contributors m = {p}) :
    (ArithmeticFunction.sigma 1 (m ^ 2)).factorization 3 = (2 * m.factorization p + 1).factorization 3 := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
    (pow_ne_zero 2 hm), Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0)]
  simp only [Nat.mul_one, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  rw [Nat.factorization_prod_apply
    (fun q _ => (positive_geometric_sum q (2 * m.factorization q)).ne')]
  calc
    _ = ∑ q ∈ m.primeFactors, if q % 3 = 1 then (2 * m.factorization q + 1).factorization 3 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      exact geometric_valuation q _ (Nat.prime_of_mem_primeFactors hq).one_lt
    _ = ∑ q ∈ m.primeFactors, if q = p then (2 * m.factorization q + 1).factorization 3 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      by_cases he : q = p
      · subst q
        simp [hp1]
      · rw [if_neg he]
        split_ifs with hq1
        · apply Nat.factorization_eq_zero_of_not_dvd
          intro hd
          have hmem : q ∈ contributors m := Finset.mem_filter.mpr ⟨hq, hq1, by omega⟩
          exact he (by simpa only [honly, Finset.mem_singleton] using hmem)
        · rfl
    _ = _ := by simp [hp]

-- The prime three contributes v₃(m)-1 to φ(m); other terms give this lower bound.
private theorem totient_square_bound {m : ℕ} (hm : m ≠ 0) (h3 : 3 ∣ m)
    {s : Finset ℕ} (hsub : s ⊆ m.primeFactors) (hnot : 3 ∉ s) :
    2 * m.factorization 3 + (∑ p ∈ s, (p - 1).factorization 3) ≤
      (Nat.totient (m ^ 2)).factorization 3 + 1 := by
  have hm3 : 3 ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_three, h3, hm⟩
  let K (q : ℕ) := q ^ (m.factorization q - 1) * (q - 1)
  have hK (q : ℕ) (hq : q ∈ m.primeFactors) : K q ≠ 0 := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    exact mul_ne_zero (pow_ne_zero _ hqp.ne_zero) (by have := hqp.one_lt; omega)
  have hK3 : (K 3).factorization 3 = m.factorization 3 - 1 := by
    have hTwo : (2 : ℕ).factorization 3 = 0 := Nat.factorization_eq_zero_of_not_dvd (by decide)
    change (3 ^ (m.factorization 3 - 1) * 2).factorization 3 = m.factorization 3 - 1
    rw [Nat.factorization_mul (pow_ne_zero _ (by decide : (3 : ℕ) ≠ 0))
      (by decide : (2 : ℕ) ≠ 0), Finsupp.add_apply, Nat.factorization_pow_self prime_three,
      hTwo, Nat.add_zero]
  have hset : insert 3 s ⊆ m.primeFactors := by
    intro q hq
    rcases Finset.mem_insert.mp hq with rfl | hq
    · exact hm3
    · exact hsub hq
  have hsum := Finset.sum_le_sum_of_subset (f := fun q => (K q).factorization 3) hset
  rw [Finset.sum_insert hnot, hK3] at hsum
  have hterms : (∑ p ∈ s, (p - 1).factorization 3) ≤ ∑ p ∈ s, (K p).factorization 3 := by
    apply Finset.sum_le_sum
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors (hsub hp)
    have hpne : p - 1 ≠ 0 := by have := hpr.one_lt; omega
    change (p - 1).factorization 3 ≤ (p ^ (m.factorization p - 1) * (p - 1)).factorization 3
    rw [Nat.factorization_mul (pow_ne_zero _ hpr.ne_zero) hpne, Finsupp.add_apply]
    omega
  have hphi : (Nat.totient m).factorization 3 = ∑ r ∈ m.primeFactors, (K r).factorization 3 := by
    rw [Nat.totient_eq_prod_factorization hm, Nat.prod_factorization_eq_prod_primeFactors]
    exact Nat.factorization_prod_apply hK
  have hv := (prime_three.dvd_iff_one_le_factorization hm).mp h3
  rw [OMA.R_oeis_a228947_R1_H3_R1_H1_R1.AuxW7.totient_sq,
    Nat.factorization_mul hm (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm)).ne',
    Finsupp.add_apply, hphi]
  omega

def H1 : Prop := ∀ m p : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    p ∈ m.primeFactors → p % 3 = 1 → m.factorization p % 9 = 4 → contributors m = {p} →
    (2 * m.factorization p + 1).factorization 3 = 2 * m.factorization 3 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

def H2 : Prop := ∀ m p : ℕ, Odd m → 4 ≤ m.primeFactors.card → 3 ∣ m →
    p ∈ m.primeFactors → (p % 9 = 4 ∨ p % 9 = 7) → m.factorization p % 9 = 4 →
    (∀ q ∈ m.primeFactors, q % 3 = 1 → q = p) →
    2 * m.factorization 3 < (2 * m.factorization p + 1).factorization 3 →
    (Nat.totient (m ^ 2)).factorization 3 = 2 * m.factorization 3 →
    ArithmeticFunction.sigma 1 (m ^ 2) ≠ m ^ 2 + Nat.totient (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a228947_R1_H3_R1_H1_R1.H2 := by
  intro h1 h2 m hOdd hcard h3 hcount ⟨p, hp, hp1, he⟩ hEq
  have hm := hOdd.pos.ne'
  have hp3 : p ≠ 3 := by omega
  have hmem : p ∈ contributors m := Finset.mem_filter.mpr ⟨hp, hp1, by omega⟩
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp (show (contributors m).card = 1 from hcount)
  have hpr : p = r := by simpa only [hr, Finset.mem_singleton] using hmem
  have honly : contributors m = {p} := by simpa only [hpr] using hr
  have hVal := sigma_valuation_here hm hp hp1 honly
  rw [hEq] at hVal
  have hPnz (q : ℕ) (hq : q ∈ m.primeFactors) : q - 1 ≠ 0 := by
    have := (Nat.prime_of_mem_primeFactors hq).one_lt
    omega
  have hP (q : ℕ) (hq : q ∈ m.primeFactors) (hq1 : q % 3 = 1) : 1 ≤ (q - 1).factorization 3 :=
    (prime_three.dvd_iff_one_le_factorization (hPnz q hq)).mp (by omega)
  have hL := totient_square_bound hm h3 (s := {p}) (by simp [hp]) (by simp [Ne.symm hp3])
  rw [Finset.sum_singleton] at hL
  have hS : (m ^ 2).factorization 3 = 2 * m.factorization 3 := by
    simp only [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  have hφ := (Nat.totient_pos.mpr (pow_pos hOdd.pos 2)).ne'
  have hM := pow_ne_zero 2 hm
  have hR : m ^ 2 + Nat.totient (m ^ 2) ≠ 0 := by positivity
  have hφge : 2 * m.factorization 3 ≤ (Nat.totient (m ^ 2)).factorization 3 := by have := hP p hp hp1; omega
  have hValge : 2 * m.factorization 3 ≤ (2 * m.factorization p + 1).factorization 3 := by
    rw [← hVal]
    exact (prime_three.pow_dvd_iff_le_factorization hR).mp <| dvd_add
      ((prime_three.pow_dvd_iff_le_factorization hM).mpr hS.ge)
      ((prime_three.pow_dvd_iff_le_factorization hφ).mpr hφge)
  by_cases hsame : (2 * m.factorization p + 1).factorization 3 = 2 * m.factorization 3
  · exact h1 m p hOdd hcard h3 hp hp1 he honly hsame hEq
  have hGt : 2 * m.factorization 3 < (2 * m.factorization p + 1).factorization 3 := by omega
  have hφlt : (Nat.totient (m ^ 2)).factorization 3 < 2 * m.factorization 3 + 1 := by
    by_contra! hlarge
    have hdiv := (prime_three.pow_dvd_iff_le_factorization hφ).mpr hlarge
    have hdivR := (prime_three.pow_dvd_iff_le_factorization hR).mpr
      (show 2 * m.factorization 3 + 1 ≤ (m ^ 2 + Nat.totient (m ^ 2)).factorization 3 by omega)
    have hbad := (prime_three.pow_dvd_iff_le_factorization hM).mp
      ((Nat.dvd_add_iff_left hdiv).mpr hdivR)
    omega
  have hUnique : ∀ q ∈ m.primeFactors, q % 3 = 1 → q = p := by
    intro q hq hq1
    by_contra hne
    have hq3 : q ≠ 3 := by omega
    have hSub : ({p, q} : Finset ℕ) ⊆ m.primeFactors := by
      intro r hr
      rcases (by simpa only [Finset.mem_insert, Finset.mem_singleton] using hr :
        r = p ∨ r = q) with rfl | rfl
      · exact hp
      · exact hq
    have hb := totient_square_bound hm h3 hSub (by simp [Ne.symm hp3, Ne.symm hq3])
    simp only [Finset.sum_insert (show p ∉ ({q} : Finset ℕ) by simpa using Ne.symm hne),
      Finset.sum_singleton] at hb
    have := hP p hp hp1
    have := hP q hq hq1
    omega
  have hNotNine : p % 9 ≠ 1 := by
    intro h9
    have hdiv : 3 ^ 2 ∣ p - 1 := by norm_num; omega
    have hpow := (prime_three.pow_dvd_iff_le_factorization (hPnz p hp)).mp hdiv
    omega
  exact h2 m p hOdd hcard h3 hp (by omega) he hUnique hGt (by omega) hEq

end OMA.R_oeis_a228947_R1_H3_R1_H1_R1_H2_R1
