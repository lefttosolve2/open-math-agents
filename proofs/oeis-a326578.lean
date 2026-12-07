import OMAStatements.S_oeis_a326578
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a326578

open OMA.S_oeis_a326578

private lemma prime_dvd_bernoulli_den {k p : ℕ} (hk : 1 ≤ k) (hp : p.Prime) (hp1 : (p - 1) ∣ 2 * k) :
    p ∣ (bernoulli (2 * k)).den := by
  set S := (Finset.range (2 * k + 2)).filter (fun q => q.Prime ∧ (q - 1) ∣ 2 * k)
  have hpS : p ∈ S := by
    have hle : p - 1 ≤ 2 * k := Nat.le_of_dvd (by omega) hp1
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by have := hp.two_le; omega), hp, hp1⟩
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  set d := (bernoulli (2 * k)).den
  set P' := ∏ q ∈ S.erase p, q
  have hSp' : ∀ q ∈ S.erase p, q.Prime := fun q hq => (Finset.mem_filter.mp (Finset.mem_of_mem_erase hq)).2.1
  have hnot : ¬ p ∣ P' := fun hdvd => by
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp hdvd
    exact (Finset.mem_erase.mp hq).1 ((Nat.prime_dvd_prime_iff_eq hp (hSp' q hq)).mp hpq).symm
  have hr_ex : ∃ r : ℤ, (P' : ℚ) * ∑ q ∈ S.erase p, (1 : ℚ) / q = r := by
    refine ⟨∑ q ∈ S.erase p, ((P' / q : ℕ) : ℤ), ?_⟩
    rw [Finset.mul_sum]; simp only [Int.cast_sum, Int.cast_natCast]
    refine Finset.sum_congr rfl fun q hq => ?_
    have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast (hSp' q hq).ne_zero
    have hQm : (q : ℚ) * ((P' / q : ℕ) : ℚ) = P' := by exact_mod_cast Nat.mul_div_cancel' (Finset.dvd_prod_of_mem id hq)
    field_simp; linarith
  obtain ⟨r, hr⟩ := hr_ex
  have hb : (d : ℚ) * bernoulli (2 * k) = (bernoulli (2 * k)).num := by
    have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (bernoulli (2 * k)).den_nz
    conv_lhs => rhs; rw [← Rat.num_div_den (bernoulli (2 * k))]
    field_simp; ring
  have hw : ((d * P' : ℕ) : ℚ) * ((1 : ℚ) / p) = ((d : ℤ) * P' * z - P' * (bernoulli (2 * k)).num - d * r : ℤ) := by
    have hm : ((d * P' : ℕ) : ℚ) * (bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / q) = ((d * P' : ℕ) : ℚ) * z := by rw [hz]
    rw [← Finset.add_sum_erase S (fun q => (1 : ℚ) / q) hpS] at hm
    push_cast at hm ⊢
    linear_combination hm - (P' : ℚ) * hb - (d : ℚ) * hr
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hq : ((d * P' : ℕ) : ℚ) = p * ((d : ℤ) * P' * z - P' * (bernoulli (2 * k)).num - d * r : ℤ) := by
    have := congrArg (· * (p : ℚ)) hw; field_simp at this; linarith
  have hdvd : p ∣ d * P' := Int.ofNat_dvd.mp ⟨_, by exact_mod_cast hq⟩
  exact (hp.dvd_mul.mp hdvd).resolve_right hnot

private theorem prove_main : type_of% @OMA.S_oeis_a326578.main := by
  rintro n ⟨hn2, hcomp, hferm⟩
  have hsf : Squarefree n := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => by
    have hle : p ≤ p ^ n := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ n)
    have h1 : p * p ∣ p ^ n - p := (Nat.modEq_iff_dvd' hle).mp ((hferm p).of_dvd hpp).symm
    have h2 : p * p ∣ p ^ n := by rw [← sq]; exact Nat.pow_dvd_pow p hn2
    have h3 : p * p ≤ p := Nat.le_of_dvd hp.pos (by have := Nat.dvd_sub h2 h1; rwa [Nat.sub_sub_self hle] at this)
    have := hp.two_le; nlinarith
  have hkor : ∀ p, p.Prime → p ∣ n → (p - 1) ∣ (n - 1) := fun p hp hpn => by
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hz : ((g : ZMod p)) ^ n = (g : ZMod p) := by
      have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((hferm ((g : ZMod p)).val).of_dvd hpn)
      simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using this
    have hg1 : g ^ (n - 1) = 1 := mul_right_cancel (b := g) <| by
      rw [← pow_succ, show n - 1 + 1 = n by omega, one_mul]; exact Units.ext (by simpa using hz)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    exact hord ▸ orderOf_dvd_of_pow_eq_one hg1
  have hodd : n % 2 = 1 := by
    by_contra hev
    have h2n : 2 ∣ n := Nat.dvd_of_mod_eq_zero (by omega)
    have hne2 : n ≠ 2 := fun h => hcomp (h ▸ Nat.prime_two)
    set q := (n / 2).minFac
    have hq : q.Prime := Nat.minFac_prime (by omega)
    have hqn2 : q ∣ n / 2 := Nat.minFac_dvd _
    have hqn : q ∣ n := hqn2.trans (Nat.div_dvd_of_dvd h2n)
    have hq2 : q ≠ 2 := by
      intro hq2; rw [hq2] at hqn2; obtain ⟨c, hc⟩ := hqn2
      exact Nat.squarefree_iff_prime_squarefree.mp hsf 2 Nat.prime_two ⟨c, by omega⟩
    have h2sub : 2 ∣ n - 1 :=
      (by rcases hq.eq_two_or_odd with h | h; exact absurd h hq2; omega : 2 ∣ q - 1).trans (hkor q hq hqn)
    omega
  have hdvd : n ∣ (bernoulli (n - 1)).den := by
    rw [show n - 1 = 2 * ((n - 1) / 2) by omega]
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq =>
      Nat.coprime_iff_isRelPrime.mp ((Nat.prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mpr fun h =>
        hpq ((Nat.prime_dvd_prime_iff_eq (Nat.prime_of_mem_primeFactors hp) (Nat.prime_of_mem_primeFactors hq)).mp h)))
      fun p hp => prime_dvd_bernoulli_den (by omega) (Nat.prime_of_mem_primeFactors hp)
        (by rw [show 2 * ((n - 1) / 2) = n - 1 by omega]; exact hkor p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp))
  obtain ⟨d, hd⟩ := hdvd
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ (bernoulli (n - 1)).den_pos)
  have hmul : (n : ℚ) * bernoulli (n - 1) = (bernoulli (n - 1)).num / d := by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    conv_lhs => rhs; rw [← Rat.num_div_den (bernoulli (n - 1)), hd]
    push_cast; field_simp
  have hden : ((n : ℚ) * bernoulli (n - 1)).den = d := by
    rw [hmul]
    exact_mod_cast Rat.den_div_eq_of_coprime (a := (bernoulli (n - 1)).num) (b := (d : ℤ))
      (by exact_mod_cast hd_pos) (by simpa using (bernoulli (n - 1)).reduced.coprime_dvd_right (hd.symm ▸ dvd_mul_left d n))
  unfold A326578
  rw [hd, hden, show n ^ 2 * d = n * (n * d) by ring, Nat.mul_div_cancel _ (Nat.mul_pos (by omega) hd_pos)]

end OMA.P_oeis_a326578

theorem OMA.solution : type_of% @OMA.S_oeis_a326578.main := OMA.P_oeis_a326578.prove_main
