import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

open scoped BigOperators

private theorem splitCore {a c : ℕ} (ha : 0 < a) (hc : Odd c) :
    (∏ q ∈ (2 ^ a * c).primeFactors, (1 + q ^ (2 ^ a * c).factorization q)) =
      (2 ^ a + 1) * (∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)) := by
  have hb : (2 : ℕ) ^ a ≠ 0 := pow_ne_zero _ (by decide)
  have hc0 : c ≠ 0 := hc.pos.ne'
  have h2c : ¬ 2 ∣ c := by obtain ⟨i, hi⟩ := hc; omega
  have h2 : 2 ∉ c.primeFactors := fun h => h2c (Nat.dvd_of_mem_primeFactors h)
  have hfac (p : ℕ) : (2 ^ a * c).factorization p =
      (if 2 = p then a else 0) + c.factorization p := by
    rw [Nat.factorization_mul hb hc0, Nat.prime_two.factorization_pow]
    simp only [Finsupp.add_apply, Finsupp.single_apply, eq_comm]
  have h2val : c.factorization 2 = 0 := Nat.factorization_eq_zero_of_not_dvd h2c
  rw [Nat.primeFactors_mul hb hc0, Nat.primeFactors_prime_pow ha.ne' Nat.prime_two,
    Finset.singleton_union, Finset.prod_insert h2, hfac]
  simp only [if_true, h2val, add_zero, Nat.add_comm 1 (2 ^ a)]
  congr 1
  apply Finset.prod_congr rfl
  intro p hp
  have he : 2 ≠ p := fun e => h2 (e ▸ hp)
  rw [hfac, if_neg he, zero_add]

private theorem seedAvoidsSeven {p a : ℕ} (hp : p.Prime) (h8 : p % 8 = 7) :
    ¬ p ∣ 2 ^ a + 1 := by
  intro hd
  letI : Fact p.Prime := ⟨hp⟩
  have hs : legendreSym p 2 = 1 := by
    rw [legendreSym.at_two (by omega), ZMod.χ₈_nat_eq_if_mod_eight]
    simp [h8, show p % 2 = 1 by omega]
  have hpw : (2 : ZMod p) ^ (p / 2) = 1 := by
    simpa [hs] using (legendreSym.eq_pow p 2).symm
  have hz := (ZMod.natCast_eq_zero_iff (2 ^ a + 1) p).2 hd
  push_cast at hz
  have hn : (2 : ZMod p) ^ a = -1 := eq_neg_of_add_eq_zero_left hz
  have ho : Odd (p / 2) := Nat.odd_iff.mpr (by omega)
  have h : (1 : ZMod p) = -1 := calc
    1 = ((2 : ZMod p) ^ (p / 2)) ^ a := by simp [hpw]
    _ = ((2 : ZMod p) ^ a) ^ (p / 2) := by rw [← pow_mul, ← pow_mul, Nat.mul_comm a]
    _ = -1 := by rw [hn, ho.neg_one_pow]
  have hzero : (2 : ZMod p) = 0 := by linear_combination h
  have htwo : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).1 (by simpa using hzero)
  exact (show ¬ p ≤ 2 by omega) (Nat.le_of_dvd (by decide) htwo)

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R2_H2_R2_H1_R2_H1_R1.H2 := by
  intro c hc _
  let D := ∏ q ∈ c.primeFactors, (1 + q ^ c.factorization q)
  refine ⟨max D (4 * c), ?_⟩
  intro a S b u ha _ _ support balance p hp _ _ source smooth
  have prime := (support p hp).1
  have lhs : p ∣ u * ∏ q ∈ S, (1 + q) := by
    rw [balance]
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem (fun q : ℕ => q) hp) _
  have hu : p ∣ u := (prime.dvd_mul.mp lhs).resolve_right fun h => by
    obtain ⟨q, hq, hd⟩ := (prime.prime.dvd_finsetProd_iff (fun q : ℕ => 1+q)).mp h
    exact source q hq hd
  change p ∣ ∏ q ∈ (2^a*c).primeFactors, (1+q^(2^a*c).factorization q) at hu
  rw [splitCore (by omega : 0 < a) hc] at hu
  change p ∣ (2^a+1)*D at hu
  rcases prime.dvd_mul.mp hu with hs | hD
  · have hfac : 2 ^ (1+p).factorization 2 * ordCompl[2] (1+p) = 1+p :=
      Nat.ordProj_mul_ordCompl_eq_self (1+p) 2
    have hlt : (1+p).factorization 2 < 3 := by
      by_contra! ht
      have h8 : 8 ∣ 1+p := (pow_dvd_pow (2 : ℕ) ht).trans
        (Nat.ordProj_dvd (1+p) 2)
      exact seedAvoidsSeven prime (by omega) hs
    have hv : 2 ^ (1+p).factorization 2 ≤ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega : (1+p).factorization 2 ≤ 2)
    have hc' := Nat.le_of_dvd hc.pos smooth
    have hh := Nat.mul_le_mul hv hc'
    rw [hfac] at hh
    exact (show p ≤ 4 * c by omega).trans (Nat.le_max_right _ _)
  · have hpos : 0 < D := Finset.prod_pos (fun _ _ => by positivity)
    exact (Nat.le_of_dvd hpos hD).trans (Nat.le_max_left _ _)
