import OMAStatements.S_oeis_a326579
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic

namespace OMA.P_oeis_a326579

open OMA.S_oeis_a326579

private lemma rat_den_dvd_iff {q : ℚ} {m : ℕ} :
    q.den ∣ m ↔ ∃ z : ℤ, (m : ℚ) * q = z := by
  have hd : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.den_nz
  constructor
  · rintro ⟨c, rfl⟩
    refine ⟨c * q.num, ?_⟩
    have h1 : (q.den : ℚ) * q = q.num := by rw [mul_comm]; nth_rw 1 [← Rat.num_div_den q]; exact div_mul_cancel₀ _ hd
    push_cast; linear_combination (c : ℚ) * h1
  · rintro ⟨z, hz⟩
    rw [← Rat.num_div_den q] at hz
    have hq : (m : ℚ) * q.num = z * q.den := by
      have := congrArg (· * (q.den : ℚ)) hz; field_simp at this; linarith
    have hz0 : (m : ℤ) * q.num = z * q.den := by exact_mod_cast hq
    have hz' : (q.den : ℤ) ∣ m * q.num := ⟨z, by linarith⟩
    exact q.reduced.symm.dvd_of_dvd_mul_right (by simpa [Int.natAbs_mul] using Int.natAbs_dvd_natAbs.mpr hz')

private lemma prod_mul_sum_inv (T : Finset ℕ) (hT : ∀ p ∈ T, p ≠ 0) :
    ∃ s : ℤ, ((∏ p ∈ T, p : ℕ) : ℚ) * ∑ p ∈ T, (1 : ℚ) / p = s := by
  refine ⟨∑ p ∈ T, (((∏ q ∈ T, q) / p : ℕ) : ℤ), ?_⟩
  rw [Finset.mul_sum]; simp only [Int.cast_sum, Int.cast_natCast]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hT p hp
  have hm : (p : ℚ) * (((∏ q ∈ T, q) / p : ℕ) : ℚ) = ((∏ q ∈ T, q : ℕ) : ℚ) := by
    exact_mod_cast Nat.mul_div_cancel' (Finset.dvd_prod_of_mem id hp)
  field_simp; linarith

private lemma prime_dvd_prod_mem {T : Finset ℕ} {p : ℕ} (hp : p.Prime)
    (hT : ∀ q ∈ T, q.Prime) (h : p ∣ ∏ q ∈ T, q) : p ∈ T := by
  obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
  rwa [(Nat.prime_dvd_prime_iff_eq hp (hT q hq)).mp hpq]

private lemma prod_primes_dvd (T : Finset ℕ) {n : ℕ} (hT : ∀ p ∈ T, p.Prime ∧ p ∣ n) :
    (∏ p ∈ T, p) ∣ n :=
  Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq =>
    Nat.coprime_iff_isRelPrime.mp ((hT p hp).1.coprime_iff_not_dvd.mpr fun h =>
      hpq ((Nat.prime_dvd_prime_iff_eq (hT p hp).1 (hT q hq).1).mp h)))
    (fun p hp => (hT p hp).2)

private lemma den_bernoulli_even (k : ℕ) :
    (bernoulli (2 * k)).den =
      ∏ p ∈ (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k), p := by
  set S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
  set P := ∏ p ∈ S, p
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
  obtain ⟨z, hz⟩ := Bernoulli.vonStaudt_clausen k
  have hdvd1 : (bernoulli (2 * k)).den ∣ P := by
    rw [rat_den_dvd_iff]
    obtain ⟨s, hs⟩ := prod_mul_sum_inv S fun p hp => (hSp p hp).ne_zero
    refine ⟨P * z - s, ?_⟩
    have hm : (P : ℚ) * (bernoulli (2 * k) + ∑ p ∈ S, (1 : ℚ) / p) = P * z := by rw [hz]
    rw [mul_add, hs] at hm; push_cast; linarith
  have hp_dvd : ∀ p ∈ S, p ∣ (bernoulli (2 * k)).den := by
    intro p hp
    have hpp := hSp p hp
    set d := (bernoulli (2 * k)).den
    set P' := ∏ q ∈ S.erase p, q
    have hSp' : ∀ q ∈ S.erase p, q.Prime := fun q hq => hSp q (Finset.mem_of_mem_erase hq)
    have hnot : ¬ p ∣ P' := fun h => (Finset.mem_erase.mp (prime_dvd_prod_mem hpp hSp' h)).1 rfl
    obtain ⟨r, hr⟩ := prod_mul_sum_inv (S.erase p) fun q hq => (hSp' q hq).ne_zero
    have hb : (d : ℚ) * bernoulli (2 * k) = (bernoulli (2 * k)).num := by
      have hd0 : (d : ℚ) ≠ 0 := by exact_mod_cast (bernoulli (2 * k)).den_nz
      conv_lhs => rhs; rw [← Rat.num_div_den (bernoulli (2 * k))]
      field_simp; ring
    have hw : ((d * P' : ℕ) : ℚ) * ((1 : ℚ) / p) = ((d : ℤ) * P' * z - P' * (bernoulli (2 * k)).num - d * r : ℤ) := by
      have hm : ((d * P' : ℕ) : ℚ) * (bernoulli (2 * k) + ∑ q ∈ S, (1 : ℚ) / q) = ((d * P' : ℕ) : ℚ) * z := by rw [hz]
      rw [← Finset.add_sum_erase S (fun q => (1 : ℚ) / q) hp] at hm
      push_cast at hm ⊢
      have h1 : (d : ℚ) * P' * bernoulli (2 * k) = P' * (bernoulli (2 * k)).num := by
        linear_combination (P' : ℚ) * hb
      have h2 : (d : ℚ) * P' * ∑ q ∈ S.erase p, (1 : ℚ) / q = d * r := by
        linear_combination (d : ℚ) * hr
      linarith
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hpp.ne_zero
    have hq : ((d * P' : ℕ) : ℚ) = p * ((d : ℤ) * P' * z - P' * (bernoulli (2 * k)).num - d * r : ℤ) := by
      have := congrArg (· * (p : ℚ)) hw; field_simp at this; linarith
    have hdvd : p ∣ d * P' := Int.ofNat_dvd.mp ⟨_, by exact_mod_cast hq⟩
    exact (hpp.dvd_mul.mp hdvd).resolve_right hnot
  exact Nat.dvd_antisymm hdvd1 (prod_primes_dvd S fun p hp => ⟨hSp p hp, hp_dvd p hp⟩)

private lemma korselt_iff {m : ℕ} (hm2 : 2 ≤ m) (hcomp : ¬ m.Prime) :
    IsCarmichael m ↔ Squarefree m ∧ ∀ p, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) := by
  constructor
  · rintro ⟨_, _, hf⟩
    refine ⟨Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => ?_, fun p hp hpm => ?_⟩
    · have hle : p ≤ p ^ m := by simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ m)
      have h1 : p * p ∣ p ^ m - p := (Nat.modEq_iff_dvd' hle).mp ((hf p).of_dvd hpp).symm
      have h2 : p * p ∣ p ^ m := by rw [← sq]; exact Nat.pow_dvd_pow p hm2
      have h3 : p * p ≤ p := Nat.le_of_dvd hp.pos (by have := Nat.dvd_sub h2 h1; rwa [Nat.sub_sub_self hle] at this)
      have := hp.two_le; nlinarith
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
      have hz : ((g : ZMod p)) ^ m = (g : ZMod p) := by
        have := (ZMod.natCast_eq_natCast_iff _ _ p).mpr ((hf ((g : ZMod p)).val).of_dvd hpm)
        simpa [Nat.cast_pow, ZMod.natCast_zmod_val] using this
      have hg1 : g ^ (m - 1) = 1 := mul_right_cancel (b := g) <| by
        rw [← pow_succ, show m - 1 + 1 = m by omega, one_mul]; exact Units.ext (by simpa using hz)
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
      exact hord ▸ orderOf_dvd_of_pow_eq_one hg1
  · rintro ⟨hsf, hkor⟩
    refine ⟨hm2, hcomp, fun a => ?_⟩
    have ha_le : a ≤ a ^ m := by
      rcases Nat.eq_zero_or_pos a with rfl | h
      · simp [zero_pow (by omega : m ≠ 0)]
      · simpa using Nat.pow_le_pow_right h (by omega : 1 ≤ m)
    refine ((Nat.modEq_iff_dvd' ha_le).mpr ?_).symm
    conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
    refine prod_primes_dvd m.primeFactors fun p hp => ?_
    have hpp := Nat.prime_of_mem_primeFactors hp
    refine ⟨hpp, ?_⟩
    rw [← Nat.modEq_iff_dvd' ha_le]
    by_cases hpa : p ∣ a
    · have h1 := Nat.modEq_zero_iff_dvd.mpr hpa
      have h2 : a ^ m ≡ 0 [MOD p] := by simpa [zero_pow (by omega : m ≠ 0)] using h1.pow m
      exact h1.trans h2.symm
    · have : Fact p.Prime := ⟨hpp⟩
      have ha0 : (a : ZMod p) ≠ 0 := fun h => hpa ((ZMod.natCast_eq_zero_iff a p).mp h)
      obtain ⟨q, hq⟩ := hkor p hpp (Nat.dvd_of_mem_primeFactors hp)
      have hm1 : (a : ZMod p) ^ (m - 1) = 1 := by
        rw [hq, pow_mul, ZMod.pow_card_sub_one_eq_one ha0, one_pow]
      have hme : (a : ZMod p) ^ m = a := by
        rw [show m = (m - 1) + 1 by omega, pow_succ, hm1, one_mul]
      exact (ZMod.natCast_eq_natCast_iff a (a ^ m) p).mp (by simpa [Nat.cast_pow] using hme.symm)

private lemma den_eq_mul_den_iff {q : ℚ} {n : ℕ} (hn : 1 ≤ n) :
    q.den = n * ((n : ℚ) * q).den ↔ n ∣ q.den := by
  refine ⟨fun h => ⟨_, h⟩, fun ⟨d, hd⟩ => ?_⟩
  have hd_pos : 0 < d := Nat.pos_of_mul_pos_left (hd ▸ q.den_pos)
  have hmul : (n : ℚ) * q = q.num / d := by
    have : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
    have : (d : ℚ) ≠ 0 := by exact_mod_cast hd_pos.ne'
    conv_lhs => rhs; rw [← Rat.num_div_den q, hd]
    push_cast; field_simp
  have hden : ((n : ℚ) * q).den = d := by
    rw [hmul]
    exact_mod_cast Rat.den_div_eq_of_coprime (a := q.num) (b := (d : ℤ))
      (by exact_mod_cast hd_pos) (by simpa using q.reduced.coprime_dvd_right (hd.symm ▸ dvd_mul_left d n))
  rw [hden, hd]

private lemma dvd_den_bernoulli_iff {m : ℕ} (hm2 : 2 ≤ m) :
    m ∣ (bernoulli (m - 1)).den ↔
      Squarefree m ∧ ∀ p, p.Prime → p ∣ m → (p - 1) ∣ (m - 1) := by
  by_cases h2 : m = 2
  · subst h2
    have hd : (bernoulli 1).den = 2 := by rw [bernoulli_one]; norm_num
    simp only [show 2 - 1 = 1 by decide, hd, dvd_refl, true_iff]
    exact ⟨(by decide : Nat.Prime 2).squarefree, fun p hp hp2 => by
      rw [(Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hp2]⟩
  · by_cases hev : m % 2 = 0
    · have hb0 : bernoulli (m - 1) = 0 := bernoulli_eq_zero_of_odd ⟨m / 2 - 1, by omega⟩ (by omega)
      rw [hb0]; change m ∣ 1 ↔ _
      refine ⟨fun h => by have := Nat.le_of_dvd (by decide) h; omega, fun ⟨hsf, hkor⟩ => ?_⟩
      set q := (m / 2).minFac
      have hq : q.Prime := Nat.minFac_prime (by omega)
      have hqm2 : q ∣ m / 2 := Nat.minFac_dvd _
      have hqm : q ∣ m := hqm2.trans (Nat.div_dvd_of_dvd (Nat.dvd_of_mod_eq_zero hev))
      have hq2 : q ≠ 2 := by
        intro hq2; rw [hq2] at hqm2; obtain ⟨c, hc⟩ := hqm2
        exact Nat.squarefree_iff_prime_squarefree.mp hsf 2 (by decide) ⟨c, by omega⟩
      have h2sub : 2 ∣ m - 1 := (by rcases hq.eq_two_or_odd with h | h; exact absurd h hq2; omega : 2 ∣ q - 1).trans (hkor q hq hqm)
      omega
    · set k := (m - 1) / 2
      have hmeq : m - 1 = 2 * k := by omega
      rw [hmeq, den_bernoulli_even k]
      set S := (Finset.range (2 * k + 2)).filter (fun p => p.Prime ∧ (p - 1) ∣ 2 * k)
      have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.mp hp).2.1
      have hPsf : Squarefree (∏ p ∈ S, p) := Nat.squarefree_iff_prime_squarefree.mpr fun p hp hpp => by
        have hpS := prime_dvd_prod_mem hp hSp ((dvd_mul_left p p).trans hpp)
        rw [← Finset.mul_prod_erase S (fun x => x) hpS] at hpp
        exact (Finset.mem_erase.mp (prime_dvd_prod_mem hp
          (fun q hq => hSp q (Finset.mem_of_mem_erase hq)) ((mul_dvd_mul_iff_left hp.ne_zero).mp hpp))).1 rfl
      refine ⟨fun h => ⟨hPsf.squarefree_of_dvd h, fun p hp hpm =>
        (Finset.mem_filter.mp (prime_dvd_prod_mem hp hSp (hpm.trans h))).2.2⟩,
        fun ⟨hsf, hkor⟩ => ?_⟩
      conv_lhs => rw [← Nat.prod_primeFactors_of_squarefree hsf]
      refine Finset.prod_dvd_prod_of_subset _ _ id fun p hp => ?_
      have hpp := Nat.prime_of_mem_primeFactors hp
      have hpm := Nat.dvd_of_mem_primeFactors hp
      have := Nat.le_of_dvd (by omega) hpm
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hpp, hkor p hpp hpm⟩

private theorem prove_main : type_of% @OMA.S_oeis_a326579.main := by
  intro n hn1
  refine ⟨?_, ?_⟩
  · rw [den_eq_mul_den_iff (by omega), dvd_den_bernoulli_iff (by omega)]
    exact ⟨fun h => ⟨hn1, h⟩, fun h => h.2⟩
  · unfold IsKorselt
    by_cases hp : n.Prime
    · exact ⟨fun _ => Or.inl hp, fun _ => ⟨hn1, hp.squarefree, fun p hpp hpn => by
        rw [(Nat.prime_dvd_prime_iff_eq hpp hp).mp hpn]⟩⟩
    · rw [← korselt_iff (by omega) hp]
      exact ⟨fun h => Or.inr h.2, fun h => ⟨hn1, h.resolve_left hp⟩⟩

end OMA.P_oeis_a326579

theorem OMA.solution : type_of% @OMA.S_oeis_a326579.main := OMA.P_oeis_a326579.prove_main
