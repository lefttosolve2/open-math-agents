import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2

/-!
# Proof of `Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H2`

No odd abundant number `n` with `ω(n) = 8`, `v_3(n) = 1`, `5 ∤ n`, `7 ∤ n` exists,
since `σ(n) / n < (4/3) * (11/10) * (13/12) * (17/16) * (19/18) * (23/22) * (29/28)^2 < 2`.
-/

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H2
-- Credit: @josephabickel

namespace Erdos470H3R2H2Proof

open ArithmeticFunction

private lemma sigma_prime_pow_div_le (p e : ℕ) (hp : p.Prime) :
    ((sigma 1 (p ^ e) : ℕ) : ℚ) / ((p ^ e : ℕ) : ℚ) ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hp1 : (1 : ℚ) < (p : ℚ) := by exact_mod_cast hp.one_lt
  have hpe_pos : (0 : ℚ) < ((p ^ e : ℕ) : ℚ) := by exact_mod_cast pow_pos hp.pos e
  have hpm1 : (0 : ℚ) < (p : ℚ) - 1 := by linarith
  rw [sigma_one_apply_prime_pow hp]
  rw [div_le_div_iff₀ hpe_pos hpm1]
  have hgeom : ((∑ i ∈ Finset.range (e + 1), p ^ i : ℕ) : ℚ) * ((p : ℚ) - 1) =
      (p : ℚ) ^ (e + 1) - 1 := by
    push_cast
    rw [mul_comm]
    exact mul_geom_sum (p : ℚ) (e + 1)
  rw [hgeom]
  push_cast
  rw [pow_succ']
  linarith

private lemma sigma_div_eq_prod (n : ℕ) (hn : n ≠ 0) :
    ((sigma 1 n : ℕ) : ℚ) / (n : ℚ) =
      ∏ p ∈ n.primeFactors,
        ((sigma 1 (p ^ n.factorization p) : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) := by
  have hfac : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
    (Nat.prod_factorization_pow_eq_self hn).symm
  have hcop : Set.Pairwise (n.primeFactors : Set ℕ)
      (fun p q => Nat.Coprime (p ^ n.factorization p) (q ^ n.factorization q)) := by
    intro p hp q hq hpq
    exact ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq).pow _ _
  have hsig : sigma 1 n = ∏ p ∈ n.primeFactors, sigma 1 (p ^ n.factorization p) := by
    conv_lhs => rw [hfac]
    exact isMultiplicative_sigma.map_prod (fun p => p ^ n.factorization p) n.primeFactors hcop
  rw [hsig]
  conv_lhs => arg 2; rw [hfac]
  push_cast
  rw [Finset.prod_div_distrib]

theorem h2_proof :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H2 := by
  intro n _ hodd hab _ h3 hcard hv3 h5 h7
  exfalso
  have hn0 : n ≠ 0 := hodd.pos.ne'
  have h3mem : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by decide, h3, hn0⟩
  let P := n.primeFactors.erase 3
  have hPcard : P.card = 7 := by
    rw [Finset.card_erase_of_mem h3mem, hcard]
  have hP_ge : ∀ p ∈ P, 2 ≤ p ∧ (p ∈ ({11, 13, 17, 19, 23} : Finset ℕ) ∨ 29 ≤ p) := by
    intro p hp
    have hp_mem := Finset.mem_of_mem_erase hp
    have hp_ne3 : p ≠ 3 := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ n := Nat.dvd_of_mem_primeFactors hp_mem
    have hp_ne2 : p ≠ 2 := by
      intro h; subst h
      obtain ⟨k, hk⟩ := hp_dvd
      obtain ⟨m, hm⟩ := hodd
      omega
    have hp_ne5 : p ≠ 5 := fun h => h5 (h ▸ hp_dvd)
    have hp_ne7 : p ≠ 7 := fun h => h7 (h ▸ hp_dvd)
    refine ⟨hp_prime.two_le, ?_⟩
    by_cases hlt : p < 29
    · left
      have : p ∈ (Finset.range 29).filter Nat.Prime :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hp_prime⟩
      have hlist : (Finset.range 29).filter Nat.Prime = {2, 3, 5, 7, 11, 13, 17, 19, 23} := by decide
      rw [hlist] at this
      simp only [Finset.mem_insert, Finset.mem_singleton] at this ⊢
      rcases this with rfl | rfl | rfl | rfl | h | h | h | h | h
      · exact absurd rfl hp_ne2
      · exact absurd rfl hp_ne3
      · exact absurd rfl hp_ne5
      · exact absurd rfl hp_ne7
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h)))
    · right; omega
  let S0 : Finset ℕ := {11, 13, 17, 19, 23}
  let Psmall := P ∩ S0
  let Pbig := P \ S0
  have hP_union : P = Psmall ∪ Pbig := by
    ext p; simp only [Psmall, Pbig, Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
  have hP_disj : Disjoint Psmall Pbig := Finset.disjoint_left.mpr fun p h1 h2 =>
    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
  have hcard_split : Psmall.card + Pbig.card = 7 := by
    rw [← Finset.card_union_of_disjoint hP_disj, ← hP_union, hPcard]
  have hS0_card : S0.card = 5 := by decide
  have hPsmall_sub : Psmall ⊆ S0 := Finset.inter_subset_right
  have hPsmall_le : Psmall.card ≤ 5 := hS0_card ▸ Finset.card_le_card hPsmall_sub
  have hS0diff_card : (S0 \ Psmall).card = 5 - Psmall.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hPsmall_sub, hS0_card]
  have hratio_mono : ∀ a b : ℕ, 2 ≤ a → a ≤ b →
      (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
    intro a b ha hab
    have ha1 : (0 : ℚ) < (a : ℚ) - 1 := by
      have : (2 : ℚ) ≤ a := by exact_mod_cast ha
      linarith
    have hb1 : (0 : ℚ) < (b : ℚ) - 1 := by
      have : (2 : ℚ) ≤ b := by exact_mod_cast (le_trans ha hab)
      linarith
    rw [div_le_div_iff₀ hb1 ha1]
    have habq : (a : ℚ) ≤ (b : ℚ) := by exact_mod_cast hab
    nlinarith
  have hPbig_prod : ∏ p ∈ Pbig, ((p : ℚ) / ((p : ℚ) - 1)) ≤ ((29 : ℚ) / 28) ^ Pbig.card := by
    calc
      ∏ p ∈ Pbig, ((p : ℚ) / ((p : ℚ) - 1))
          ≤ ∏ _p ∈ Pbig, ((29 : ℚ) / 28) := by
            apply Finset.prod_le_prod
            · intro p hp
              have hp2 := (hP_ge p (Finset.mem_sdiff.mp hp).1).1
              have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
              exact div_nonneg (by linarith) (by linarith)
            · intro p hp
              have hpm := Finset.mem_sdiff.mp hp
              have h29 : 29 ≤ p := (hP_ge p hpm.1).2.resolve_left hpm.2
              simpa [show (29 : ℚ) - 1 = 28 by norm_num] using hratio_mono 29 p (by omega) h29
      _ = ((29 : ℚ) / 28) ^ Pbig.card := by rw [Finset.prod_const]
  have hS0diff_prod : ((29 : ℚ) / 28) ^ (S0 \ Psmall).card ≤
      ∏ q ∈ S0 \ Psmall, ((q : ℚ) / ((q : ℚ) - 1)) := by
    rw [← Finset.prod_const]
    apply Finset.prod_le_prod
    · intro _ _; positivity
    · intro q hq
      have hqS0 := (Finset.mem_sdiff.mp hq).1
      have hq_bounds : 2 ≤ q ∧ q ≤ 29 := by
        simp only [S0, Finset.mem_insert, Finset.mem_singleton] at hqS0
        rcases hqS0 with rfl | rfl | rfl | rfl | rfl <;> omega
      simpa [show (29 : ℚ) - 1 = 28 by norm_num] using hratio_mono q 29 hq_bounds.1 hq_bounds.2
  have hP_prod_le : ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) ≤
      (∏ q ∈ S0, ((q : ℚ) / ((q : ℚ) - 1))) * ((29 : ℚ) / 28) ^ 2 := by
    have hPbig_exp : Pbig.card = (S0 \ Psmall).card + 2 := by omega
    have hS0_union : S0 = Psmall ∪ (S0 \ Psmall) := (Finset.union_sdiff_of_subset hPsmall_sub).symm
    have hS0_disj : Disjoint Psmall (S0 \ Psmall) := Finset.disjoint_sdiff
    have hPsmall_nn : (0 : ℚ) ≤ ∏ p ∈ Psmall, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_nonneg
      intro p hp
      have hp2 := (hP_ge p (Finset.mem_inter.mp hp).1).1
      have : (2 : ℚ) ≤ p := by exact_mod_cast hp2
      exact div_nonneg (by linarith) (by linarith)
    calc
      ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1))
          = (∏ p ∈ Psmall, ((p : ℚ) / ((p : ℚ) - 1))) *
            (∏ p ∈ Pbig, ((p : ℚ) / ((p : ℚ) - 1))) := by
              rw [hP_union, Finset.prod_union hP_disj]
      _ ≤ (∏ p ∈ Psmall, ((p : ℚ) / ((p : ℚ) - 1))) * ((29 : ℚ) / 28) ^ Pbig.card :=
            mul_le_mul_of_nonneg_left hPbig_prod hPsmall_nn
      _ = (∏ p ∈ Psmall, ((p : ℚ) / ((p : ℚ) - 1))) *
            (((29 : ℚ) / 28) ^ (S0 \ Psmall).card * ((29 : ℚ) / 28) ^ 2) := by
            rw [hPbig_exp, pow_add]
      _ ≤ (∏ p ∈ Psmall, ((p : ℚ) / ((p : ℚ) - 1))) *
            ((∏ q ∈ S0 \ Psmall, ((q : ℚ) / ((q : ℚ) - 1))) * ((29 : ℚ) / 28) ^ 2) := by
            apply mul_le_mul_of_nonneg_left _ hPsmall_nn
            exact mul_le_mul_of_nonneg_right hS0diff_prod (by positivity)
      _ = ((∏ p ∈ Psmall, ((p : ℚ) / ((p : ℚ) - 1))) *
            (∏ q ∈ S0 \ Psmall, ((q : ℚ) / ((q : ℚ) - 1)))) * ((29 : ℚ) / 28) ^ 2 := by ring
      _ = (∏ q ∈ S0, ((q : ℚ) / ((q : ℚ) - 1))) * ((29 : ℚ) / 28) ^ 2 := by
            rw [← Finset.prod_union hS0_disj, ← hS0_union]
  have hsig_le : ((sigma 1 n : ℕ) : ℚ) / (n : ℚ) < 2 := by
    rw [sigma_div_eq_prod n hn0]
    have hsplit : n.primeFactors = insert 3 P := (Finset.insert_erase h3mem).symm
    rw [hsplit, Finset.prod_insert (Finset.notMem_erase 3 n.primeFactors)]
    have h3term : ((sigma 1 (3 ^ n.factorization 3) : ℕ) : ℚ) / ((3 ^ n.factorization 3 : ℕ) : ℚ) =
        4 / 3 := by
      rw [hv3, pow_one]
      have hs3 : sigma 1 3 = 4 := by decide
      rw [hs3]; norm_num
    rw [h3term]
    have hP_bound :
        ∏ p ∈ P, ((sigma 1 (p ^ n.factorization p) : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ) ≤
          ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) := by
      apply Finset.prod_le_prod
      · intro p _; positivity
      · intro p hp
        exact sigma_prime_pow_div_le p _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp))
    have hnum : (4 : ℚ) / 3 * ((∏ q ∈ S0, ((q : ℚ) / ((q : ℚ) - 1))) * ((29 : ℚ) / 28) ^ 2) < 2 := by
      norm_num [S0]
    calc
      (4 : ℚ) / 3 *
          ∏ p ∈ P, ((sigma 1 (p ^ n.factorization p) : ℕ) : ℚ) / ((p ^ n.factorization p : ℕ) : ℚ)
          ≤ (4 : ℚ) / 3 * ∏ p ∈ P, ((p : ℚ) / ((p : ℚ) - 1)) :=
            mul_le_mul_of_nonneg_left hP_bound (by norm_num)
      _ ≤ (4 : ℚ) / 3 * ((∏ q ∈ S0, ((q : ℚ) / ((q : ℚ) - 1))) * ((29 : ℚ) / 28) ^ 2) :=
            mul_le_mul_of_nonneg_left hP_prod_le (by norm_num)
      _ < 2 := hnum
  have hab' : 2 * n < sigma 1 n := by
    rw [Nat.Abundant] at hab
    rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self]
    omega
  have hnq : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hodd.pos
  have habq : (2 : ℚ) < ((sigma 1 n : ℕ) : ℚ) / (n : ℚ) := by
    rw [lt_div_iff₀ hnq]
    exact_mod_cast hab'
  linarith

end Erdos470H3R2H2Proof

theorem OMA.solution :
    OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2.H2 :=
  Erdos470H3R2H2Proof.h2_proof
