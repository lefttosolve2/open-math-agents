import OMAReductions.R_oeis_a117223_R1
import Mathlib

-- Credit: @sunidhiashtekar. Binary inverse coefficients give the signed interval test.
open Polynomial Finset
namespace TernaryBlock

def pulse (p q n : ℕ) : ℤ :=
  (if n < p then 1 else 0) - (if q ≤ n ∧ n < q+p then 1 else 0)

noncomputable def K (p q : ℕ) : ℤ[X] := (∑ i ∈ range p, X^i) * (1-X^q)

theorem geom_coeff (p n : ℕ) :
    ((∑ i ∈ range p, X^i : ℤ[X])).coeff n = if n < p then 1 else 0 := by
  simp [Polynomial.finsetSum_coeff, Polynomial.coeff_X_pow]

theorem kernel_coeff (p q n : ℕ) : (K p q).coeff n = pulse p q n := by
  rw [K, mul_sub, mul_one, coeff_sub, coeff_mul_X_pow', geom_coeff, geom_coeff]
  unfold pulse
  split_ifs <;> omega

theorem inverse_poly (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    cyclotomic (p*q) ℤ * K p q = 1-X^(p*q) := by
  have : Fact p.Prime := ⟨hp⟩
  have h := congrArg (expand ℤ q) (cyclotomic_prime_mul_X_sub_one ℤ p)
  rw [map_mul, map_sub, map_sub, map_pow, map_one, expand_X,
    cyclotomic_expand_eq_cyclotomic_mul hq (Nat.not_dvd_of_pos_of_lt hp.pos lt)] at h
  rw [K, ← cyclotomic_prime ℤ p]
  rw [← mul_assoc, show (1-X^q : ℤ[X]) = -(X^q-1) by ring, mul_neg, h, ← pow_mul, mul_comm q p]
  ring

def inverseSeries (p q : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk fun n => pulse p q (n%(p*q))

theorem period_identity (p q : ℕ) (hsize : p+q ≤ p*q) :
    inverseSeries p q * (1-PowerSeries.X^(p*q)) =
      ((K p q : ℤ[X]) : PowerSeries ℤ) := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_mul_X_pow', Polynomial.coeff_coe,
    kernel_coeff]
  simp only [inverseSeries, PowerSeries.coeff_mk]
  by_cases hn : p*q ≤ n
  · rw [if_pos hn, ← Nat.mod_eq_sub_mod hn]
    simp [pulse, show ¬n<p by omega, show ¬n<q+p by omega]
  · simp [hn, Nat.mod_eq_of_lt (by omega : n<p*q)]

theorem inverse_correct (p q : ℕ) (hp : p.Prime) (hq : q.Prime) (lt : p < q) :
    (cyclotomic (p*q) ℤ : PowerSeries ℤ) * inverseSeries p q = 1 := by
  have hz : 0 < p*q := Nat.mul_pos hp.pos hq.pos
  have hsize : p+q ≤ p*q := by nlinarith only [Nat.mul_le_mul_right q hp.two_le, lt]
  have hne : (1-PowerSeries.X^(p*q) : PowerSeries ℤ) ≠ 0 := by
    intro h
    have hc := congrArg (PowerSeries.constantCoeff (R:=ℤ)) h
    simp [hz.ne'] at hc
  apply mul_right_cancel₀ hne
  rw [one_mul, mul_assoc, period_identity p q hsize, ← Polynomial.coe_mul, inverse_poly p q hp hq lt]
  simp

theorem quotient_coeff {p q s : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p < q)
    (hs : 0 < s) (Q : ℤ[X])
    (he : Q * cyclotomic (p*q) ℤ = expand ℤ s (cyclotomic (p*q) ℤ)) (n : ℕ) :
    Q.coeff n = ∑ j ∈ range (n+1),
      (if s ∣ j then (cyclotomic (p*q) ℤ).coeff (j/s) else 0) *
        pulse p q ((n-j)%(p*q)) := by
  have eq : (Q : PowerSeries ℤ) = ((expand ℤ s (cyclotomic (p*q) ℤ) : ℤ[X]) : PowerSeries ℤ) *
      inverseSeries p q := by
    rw [← he, Polynomial.coe_mul, mul_assoc, inverse_correct p q hp hq lt, mul_one]
  have hc := congrArg (PowerSeries.coeff (R:=ℤ) n) eq
  simpa only [Polynomial.coeff_coe, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    inverseSeries, PowerSeries.coeff_mk, coeff_expand hs] using hc

theorem divides_expand (N s : ℕ) (hs : 0 < s) (hc : s.Coprime N) :
    cyclotomic N ℤ ∣ expand ℤ s (cyclotomic N ℤ) := by
  induction s using induction_on_primes with
  | zero => omega
  | one => simp [expand_one]
  | prime_mul t a ht ih =>
    obtain ⟨ct,ca⟩ := Nat.coprime_mul_iff_left.mp hc
    have ha : 0 < a := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at hs
    have h₁ : cyclotomic N ℤ ∣ expand ℤ t (cyclotomic N ℤ) := by
      rw [cyclotomic_expand_eq_cyclotomic_mul ht (ht.coprime_iff_not_dvd.mp ct)]
      exact dvd_mul_left _ _
    rw [expand_mul]
    obtain ⟨V,hV⟩ := ih ha ca
    rw [hV, map_mul]
    exact dvd_mul_of_dvd_left h₁ _

theorem quotient_degree {N s : ℕ} (hs : 0<s) (Q : ℤ[X])
    (he : Q * cyclotomic N ℤ = expand ℤ s (cyclotomic N ℤ)) :
    Q.natDegree ≤ s*N := by
  have h := natDegree_le_of_dvd (show Q ∣ expand ℤ s (cyclotomic N ℤ) from
    ⟨cyclotomic N ℤ, he.symm⟩) ((expand_ne_zero hs).mpr (cyclotomic_ne_zero N ℤ))
  rw [natDegree_expand, natDegree_cyclotomic] at h
  exact h.trans (by simpa [mul_comm] using Nat.mul_le_mul_right s (Nat.totient_le N))
theorem binary_one {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (lt : p<q) :
    (cyclotomic (p*q) ℤ).coeff 1 = -1 := by
  have hN : 1<p*q := by nlinarith [Nat.mul_le_mul_right q hp.two_le, hq.two_le]
  have h := congrArg (PowerSeries.coeff (R:=ℤ) 1) (inverse_correct p q hp hq lt)
  rw [PowerSeries.coeff_one_mul, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, Polynomial.coeff_coe, Polynomial.coeff_coe,
    cyclotomic_coeff_zero ℤ hN] at h
  simp [inverseSeries, pulse, Nat.mod_eq_of_lt hN, hp.one_lt, hp.pos,
    hq.ne_zero, hq.pos, show ¬q≤1 by have := hq.one_lt; omega] at h
  omega

theorem coeff_at_prime {p q r : ℕ} (hp : p.Prime) (hq : q.Prime) (hr : r.Prime)
    (pq : p<q) (qr : q<r) :
    (cyclotomic (p*q*r) ℤ).coeff r = pulse p q (r%(p*q)) - 1 := by
  have hN : 1<p*q := by nlinarith [Nat.mul_le_mul_right q hp.two_le, hq.two_le]
  have hnd : ¬r ∣ p*q := fun h => (hr.dvd_mul.mp h).elim
    (Nat.not_dvd_of_pos_of_lt hp.pos (pq.trans qr)) (Nat.not_dvd_of_pos_of_lt hq.pos qr)
  rw [quotient_coeff hp hq pq hr.pos _ (cyclotomic_expand_eq_cyclotomic_mul hr hnd ℤ).symm]
  let u := pulse p q (r%(p*q))
  trans ∑ j ∈ range (r+1), ((if j=0 then u else 0) + (if j=r then (-1:ℤ) else 0))
  · apply sum_congr rfl
    intro j hj
    have hjr := mem_range.mp hj
    by_cases h0 : j=0
    · subst j
      simp [u,cyclotomic_coeff_zero ℤ hN,hr.ne_zero.symm]
    by_cases h1 : j=r
    · subst j
      simp [hr.ne_zero, Nat.div_self hr.pos, binary_one hp hq pq,
        pulse,hp.pos,hq.ne_zero]
    have hn : ¬r ∣ j := fun h => by have := Nat.le_of_dvd (by omega : 0<j) h; omega
    simp [hn,h0,h1]
  · simp [sum_add_distrib,u]; ring
end TernaryBlock

/-- A residue in this interval gives a coefficient exactly equal to -2 at degree r. -/
theorem TernaryBlock.nonflat_strip {p q r : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hr : r.Prime) (pq : p<q) (qr : q<r)
    (lower : q ≤ r%(p*q)) (upper : r%(p*q)<q+p) :
    ¬ OMA.S_oeis_a117223.Flat (cyclotomic (p*q*r) ℤ) := by
  intro flat
  have hb := flat r
  rw [coeff_at_prime hp hq hr pq qr] at hb
  simp [pulse,show ¬r%(p*q)<p by omega,lower,upper] at hb

theorem OMA.solution : OMA.R_oeis_a117223_R1.H1 := by
  intro p q s hp hq pq hs cop
  obtain ⟨Q,hQ⟩ := TernaryBlock.divides_expand (p*q) s hs cop
  have he : Q * cyclotomic (p*q) ℤ = expand ℤ s (cyclotomic (p*q) ℤ) := by
    rw [hQ, mul_comm]
  refine ⟨Q,he,?_,?_⟩
  · intro flat n _
    exact (TernaryBlock.quotient_coeff hp hq pq hs Q he n) ▸ flat n
  · intro test n
    by_cases small : n ≤ s*(p*q)
    · rw [TernaryBlock.quotient_coeff hp hq pq hs Q he n]
      exact test n small
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (TernaryBlock.quotient_degree hs Q he)
        (by omega))]
      decide
