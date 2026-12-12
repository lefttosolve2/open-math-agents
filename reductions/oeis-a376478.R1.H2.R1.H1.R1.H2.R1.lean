import OMAReductions.R_oeis_a376478_R1_H2_R1_H1_R1

/-!
For exactly four prime divisors, put the support in increasing order and
write each corresponding exponent using unique factorization. In the remaining
case, every squarefree solution needs at least twelve different prime factors.
Credit: @Tina-Sprant
-/

namespace GrahamSquarefree

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

private theorem prime_factors_sum {m : ℕ} (hf : Squarefree m) :
    ∏ p ∈ m.primeFactors, (p+1) = σ 1 m := by
  rw [← isMultiplicative_sigma.prod_primeFactors hf]
  apply Finset.prod_congr rfl
  intro p hp
  simpa [Finset.sum_range_succ,add_comm] using
    (sigma_one_apply_prime_pow (i := 1) (Nat.prime_of_mem_primeFactors hp)).symm

/-- A squarefree cofactor coprime to 3 must be a product of an even number
of distinct primes, all 1 modulo 3. The parameter B may be any integer 2
modulo 3, in particular 3^(a+1)-1 for Graham's equation. -/
theorem necessary {B m : ℕ} (hb : B % 3 = 2) (hf : Squarefree m) (hm : ¬ 3 ∣ m)
    (eqn : B * σ 1 m + 1 = (B+1)*m) :
    (∀ p ∈ m.primeFactors, p % 3 = 1) ∧ Even m.primeFactors.card := by
  have modEq := congrArg (fun n : ℕ => (n : ZMod 3)) eqn
  push_cast at modEq
  have bcast : (B : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff B 2 3).mpr hb
  rw [bcast] at modEq
  have select : ∀ s t : ZMod 3, 2*s+1=(2+1)*t → s=1 := by decide
  have sigmaOne := select _ _ modEq
  have factors := prime_factors_sum hf
  have prodEq := congrArg (fun n : ℕ => (n : ZMod 3)) factors
  push_cast at prodEq
  rw [sigmaOne] at prodEq
  have allp (p : ℕ) (hp : p ∈ m.primeFactors) : (p : ZMod 3)=1 := by
    have nonzero : (p : ZMod 3) ≠ 0 := by
      intro hz
      exact hm (((ZMod.natCast_eq_zero_iff p 3).mp hz).trans (Nat.dvd_of_mem_primeFactors hp))
    have notTwo : (p : ZMod 3) ≠ 2 := by
      intro htwo
      have hz : ∏ q ∈ m.primeFactors, ((q : ZMod 3)+1) = 0 :=
        Finset.prod_eq_zero hp (by rw [htwo]; decide)
      rw [prodEq] at hz
      exact one_ne_zero hz
    exact (by decide : ∀ r : ZMod 3, r≠0 → r≠2 → r=1) _ nonzero notTwo
  refine ⟨fun p hp => (ZMod.natCast_eq_natCast_iff p 1 3).mp (allp p hp), ?_⟩
  apply (neg_one_pow_eq_one_iff_even (by decide : (-1 : ZMod 3) ≠ 1)).mp
  calc
    (-1 : ZMod 3)^m.primeFactors.card = ∏ _p ∈ m.primeFactors, (-1 : ZMod 3) := by simp
    _ = ∏ p ∈ m.primeFactors, ((p : ZMod 3)+1) := by
      apply Finset.prod_congr rfl
      intro p hp
      rw [allp p hp]
      decide
    _ = 1 := prodEq

/-- Any squarefree Graham counterexample coprime to 3 must have at least twelve
distinct prime factors. This inequality has no size cutoff on the integer. -/
theorem twelve_prime_factors {m : ℕ} (hm : 1 < m) (hf : Squarefree m) (h3 : ¬3 ∣ m)
    (eqn : 2*σ 1 m + 1 = 3*m) : 12 ≤ m.primeFactors.card := by
  let smallPrimes : Finset ℕ := {7,13,19,31,37,43,61,67,73}

  let ratio (p : ℕ) : ℚ := ((p:ℚ)+1)/p

  let gain (p : ℕ) : ℚ := if p ∈ smallPrimes then ratio p / ratio 79 else 1

  have gain_one (p : ℕ) : 1 ≤ gain p := by
    by_cases h : p ∈ smallPrimes
    · simp only [smallPrimes,mem_insert,mem_singleton] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num [gain,smallPrimes,ratio]
    · simp [gain,h]

  have prime_ratio {p : ℕ} (hp : p.Prime) (h3 : p%3=1) :
      ratio p ≤ ratio 79 * gain p := by
    by_cases h : p ∈ smallPrimes
    · simp only [gain,if_pos h]
      apply le_of_eq
      field_simp [show ratio 79 ≠ 0 by norm_num [ratio]]
    · have classify : ∀ t : Fin 79, t.val.Prime → t.val%3=1 → t.val∈smallPrimes := by decide
      have bound : 79 ≤ p := by
        by_contra! less
        exact h (classify ⟨p,less⟩ hp h3)
      have pos : (0:ℚ) < p := by exact_mod_cast hp.pos
      have lo : (79:ℚ) ≤ p := by exact_mod_cast bound
      simp only [gain,if_neg h,mul_one,ratio]
      apply (div_le_div_iff₀ pos (by norm_num)).mpr
      norm_num <;> linarith

  have small_support_bound (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime ∧ p%3=1)
      (hc : s.card ≤ 10) : ∏ p ∈ s, ratio p ≤ (ratio 79)^10 * ∏ p ∈ smallPrimes, gain p := by
    have each := Finset.prod_le_prod (s := s) (f := ratio) (g := fun p => ratio 79 * gain p)
      (fun p _ => by unfold ratio; positivity)
      (fun p hp => prime_ratio (hs p hp).1 (hs p hp).2)
    rw [prod_mul_distrib,prod_const] at each
    have pf : ∏ p ∈ s, gain p ≤ ∏ p ∈ s ∪ smallPrimes, gain p :=
      Finset.prod_le_prod_of_subset_of_one_le Finset.subset_union_left
        (fun p _ => zero_le_one.trans (gain_one p)) (fun p _ _ => gain_one p)
    have remove : ∏ p ∈ smallPrimes, gain p = ∏ p ∈ s ∪ smallPrimes, gain p :=
      Finset.prod_subset Finset.subset_union_right (fun p _ hp => by simp [gain,hp])
    rw [← remove] at pf
    exact each.trans (mul_le_mul (pow_le_pow_right₀ (by norm_num [ratio] : 1 ≤ ratio 79) hc) pf
      (Finset.prod_nonneg fun p _ => zero_le_one.trans (gain_one p))
      (pow_nonneg (by norm_num [ratio] : 0 ≤ ratio 79) 10))
  obtain ⟨residues,evenCard⟩ := necessary (B := 2) (by decide) hf h3 eqn
  obtain ⟨p,hp,pdvd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have nonempty : m.primeFactors.Nonempty := ⟨p,Nat.mem_primeFactors.mpr ⟨hp,pdvd,by omega⟩⟩
  have posCard := Finset.card_pos.mpr nonempty
  obtain ⟨k,hk⟩ := evenCard
  have atLeastTwo : 2 ≤ m.primeFactors.card := by omega
  by_contra! short
  have ten : m.primeFactors.card ≤ 10 := by omega
  have seven (p : ℕ) (hp : p ∈ m.primeFactors) : 7 ≤ p := by
    have prime := Nat.prime_of_mem_primeFactors hp
    have neFour : p ≠ 4 := by rintro rfl; exact (by decide : ¬Nat.Prime 4) prime
    have := prime.two_le
    have := residues p hp
    omega
  have m49 : 49 ≤ m := by
    calc 49 = 7^2 := by decide
         _ ≤ 7^m.primeFactors.card := Nat.pow_le_pow_right (by decide) atLeastTwo
         _ = ∏ _p ∈ m.primeFactors, 7 := by simp
         _ ≤ ∏ p ∈ m.primeFactors, p := Finset.prod_le_prod (fun _ _ => by omega) seven
         _ = m := Nat.prod_primeFactors_of_squarefree hf
  have upper := small_support_bound m.primeFactors
    (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp,residues p hp⟩) ten
  have den := congrArg (fun n : ℕ => (n:ℚ)) (Nat.prod_primeFactors_of_squarefree hf)
  push_cast at den
  have num : ∏ p ∈ m.primeFactors, ((p:ℚ)+1) = σ 1 m := by exact_mod_cast prime_factors_sum hf
  simp only [ratio,prod_div_distrib,num,den] at upper
  have pos : (0:ℚ) < m := by exact_mod_cast (show 0 < m by omega)
  have inv : (1:ℚ)/m ≤ 1/49 := one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast m49)
  have bound : 2*(ratio 79)^10*(∏ p ∈ smallPrimes, gain p)+1/49 < 3 := by
    norm_num [smallPrimes,gain,ratio,prod_insert]
  have eqCast : (2:ℚ)*(σ 1 m)+1=3*m := by exact_mod_cast eqn
  have score : (2:ℚ)*((σ 1 m)/m)+1/m=3 := by field_simp [pos.ne']; linarith
  change (σ 1 m:ℚ)/m ≤ (ratio 79)^10*(∏ p ∈ smallPrimes, gain p) at upper
  linarith only [upper,inv,bound,score]

end GrahamSquarefree

namespace OMA.R_oeis_a376478_R1_H2_R1_H1_R1_H2_R1
open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

def H1 : Prop := ∀ p q r s a b c d : ℕ, p.Prime → q.Prime → r.Prime → s.Prime →
    5 ≤ p → p < q → q < r → r < s → 0 < a → 0 < b → 0 < c → 0 < d →
    2*σ 1 (p^a*q^b*r^c*s^d)+1 ≠ 3*(p^a*q^b*r^c*s^d)

def H2 : Prop := ∀ m : ℕ, 1 < m → Odd m → ¬3 ∣ m → 5 ≤ m.primeFactors.card →
    (Squarefree m → 12 ≤ m.primeFactors.card) → 2*σ 1 m+1 ≠ 3*m

private theorem ordered_four {t : Finset ℕ} (size : t.card=4) :
    ∃ p q r s : ℕ, p < q ∧ q < r ∧ r < s ∧ t={p,q,r,s} := by
  let f := t.orderEmbOfFin size
  refine ⟨f 0,f 1,f 2,f 3,f.strictMono (by decide),f.strictMono (by decide),
    f.strictMono (by decide),?_⟩
  calc t = Finset.image f Finset.univ := (t.image_orderEmbOfFin_univ size).symm
       _ = {f 0,f 1,f 2,f 3} := by
         rw [show (Finset.univ : Finset (Fin 4)) = {0,1,2,3} by decide]
         simp

theorem main : H1 → H2 → OMA.R_oeis_a376478_R1_H2_R1_H1_R1.H2 := by
  intro four rest m hm odd h3 hc eqn
  by_cases many : 5 ≤ m.primeFactors.card
  · exact rest m hm odd h3 many (fun hs => GrahamSquarefree.twelve_prime_factors hm hs h3 eqn) eqn
  obtain ⟨p,q,r,s,pq,qr,rs,support⟩ := ordered_four (show m.primeFactors.card=4 by omega)
  have pm : p ∈ m.primeFactors := by simp [support]
  have qm : q ∈ m.primeFactors := by simp [support]
  have rm : r ∈ m.primeFactors := by simp [support]
  have sm : s ∈ m.primeFactors := by simp [support]
  have pp := Nat.prime_of_mem_primeFactors pm
  have qp := Nat.prime_of_mem_primeFactors qm
  have rp := Nat.prime_of_mem_primeFactors rm
  have sp := Nat.prime_of_mem_primeFactors sm
  have lo : 5 ≤ p := by
    have divides := Nat.dvd_of_mem_primeFactors pm
    have h2 : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat divides
    have h3p : p ≠ 3 := by rintro rfl; exact h3 divides
    have := pp.two_le
    have := pp.eq_two_or_odd
    omega
  have nz : m ≠ 0 := by omega
  have factors := Nat.prod_primeFactors_pow_factorization nz
  rw [support,Finset.prod_insert (by simp [pq.ne,(pq.trans qr).ne,(pq.trans (qr.trans rs)).ne]),
    Finset.prod_insert (by simp [qr.ne,(qr.trans rs).ne]),Finset.prod_insert (by simpa using rs.ne),
    Finset.prod_singleton] at factors
  have exactProduct : p^(m.factorization p)*q^(m.factorization q)*r^(m.factorization r)*
      s^(m.factorization s) = m := by simpa only [mul_assoc] using factors.symm
  have A := pp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors pm)
  have B := qp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors qm)
  have C := rp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors rm)
  have D := sp.factorization_pos_of_dvd nz (Nat.dvd_of_mem_primeFactors sm)
  have excluded := four p q r s _ _ _ _ pp qp rp sp lo pq qr rs A B C D
  rw [exactProduct] at excluded
  exact excluded eqn

end OMA.R_oeis_a376478_R1_H2_R1_H1_R1_H2_R1
