import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2
import Mathlib

open Finset

namespace OMA

def part (n : ℕ) (T : Finset ℕ) : ℕ := ∏ p ∈ T, p ^ n.factorization p

lemma part_pos (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) : 0 < part n T :=
  prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (hT hp)).pos _

lemma part_primeFactors (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (part n T).primeFactors = T := by
  ext q
  constructor
  · intro hq
    have hq' := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    obtain ⟨p, hp, h⟩ := (hq'.prime.dvd_finsetProd_iff _).mp hd
    have := (Nat.prime_dvd_prime_iff_eq hq' (Nat.prime_of_mem_primeFactors (hT hp))).mp
      (hq'.dvd_of_dvd_pow h)
    rwa [this]
  · intro hq
    have hq' := Nat.prime_of_mem_primeFactors (hT hq)
    have hn := Nat.mem_primeFactors.mp (hT hq)
    refine Nat.mem_primeFactors.mpr ⟨hq', ?_, (part_pos n T hT).ne'⟩
    refine dvd_trans (dvd_pow_self q ?_) (dvd_prod_of_mem _ hq)
    exact (hq'.factorization_pos_of_dvd hn.2.2 hn.2.1).ne'

lemma part_compl (n : ℕ) (hn : n ≠ 0) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    part n T * part n (n.primeFactors \ T) = n := by
  unfold part
  rw [mul_comm, prod_sdiff hT]
  exact (Nat.prod_factorization_pow_eq_self hn)

lemma part_coprime (n : ℕ) (T : Finset ℕ) (hT : T ⊆ n.primeFactors) :
    (part n T).Coprime (part n (n.primeFactors \ T)) := by
  have h2 : n.primeFactors \ T ⊆ n.primeFactors := sdiff_subset
  rw [← Nat.disjoint_primeFactors (part_pos n T hT).ne' (part_pos n _ h2).ne',
    part_primeFactors n T hT, part_primeFactors n _ h2]
  exact disjoint_sdiff

lemma unitary_eq (n d : ℕ) (hn : n ≠ 0) (hd : d ∣ n) (hc : d.Coprime (n / d)) :
    part n d.primeFactors = d := by
  have hd0 : d ≠ 0 := fun h => hn (by simpa [h] using hd)
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hd0]
  unfold part Finsupp.prod
  rw [Nat.support_factorization]
  refine prod_congr rfl fun p hp => ?_
  congr 1
  have hp' := Nat.prime_of_mem_primeFactors hp
  have hnd : n = d * (n / d) := (Nat.mul_div_cancel' hd).symm
  have he0 : n / d ≠ 0 := fun h => hn (by rw [hnd, h, mul_zero])
  have : (n / d).factorization p = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    intro h
    exact hp'.not_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp) h)
  conv_lhs => rw [hnd]
  rw [Nat.factorization_mul hd0 he0, Finsupp.add_apply, this, add_zero]

lemma sum_unitary (n : ℕ) (hn : n ≠ 0) :
    ∑ d ∈ n.divisors.filter (fun d => d.Coprime (n / d)), d
      = ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) := by
  rw [prod_one_add]
  symm
  refine sum_bij (fun T _ => part n T) ?_ ?_ ?_ ?_
  · intro T hT
    rw [mem_powerset] at hT
    have h := part_compl n hn T hT
    have hdiv : n / part n T = part n (n.primeFactors \ T) :=
      Nat.div_eq_of_eq_mul_right (part_pos n T hT) h.symm
    rw [mem_filter, Nat.mem_divisors, hdiv]
    exact ⟨⟨Dvd.intro _ h, hn⟩, part_coprime n T hT⟩
  · intro A hA B hB h
    rw [mem_powerset] at hA hB
    rw [← part_primeFactors n A hA, ← part_primeFactors n B hB, h]
  · intro d hd
    rw [mem_filter, Nat.mem_divisors] at hd
    refine ⟨d.primeFactors, mem_powerset.mpr (Nat.primeFactors_mono hd.1.1 hn), ?_⟩
    exact unitary_eq n d hn hd.1.1 hd.2
  · intro T _
    rfl


lemma key (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n := by
  obtain ⟨hs, hpos⟩ := h
  have hn : n ≠ 0 := hpos.ne'
  have hset : n.divisors.filter (fun d => d.Coprime (n / d))
      = insert n (Erdos1052.properUnitaryDivisors n) := by
    ext d
    simp only [Erdos1052.properUnitaryDivisors, mem_filter, mem_insert, Nat.mem_divisors, mem_Ico]
    constructor
    · rintro ⟨⟨hd, _⟩, hc⟩
      rcases eq_or_lt_of_le (Nat.le_of_dvd hpos hd) with h | h
      · exact Or.inl h
      · exact Or.inr ⟨⟨Nat.pos_of_dvd_of_pos hd hpos, h⟩, hd, hc⟩
    · rintro (rfl | ⟨_, hd, hc⟩)
      · exact ⟨⟨dvd_rfl, hn⟩, by rw [Nat.div_self hpos]; exact Nat.coprime_one_right _⟩
      · exact ⟨⟨hd, hn⟩, hc⟩
  have hnot : n ∉ Erdos1052.properUnitaryDivisors n := by
    simp [Erdos1052.properUnitaryDivisors]
  rw [← sum_unitary n hn, hset, sum_insert hnot, hs, two_mul]

lemma dv (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) :
    2 ^ (n.primeFactors.erase 2).card ∣ 2 * n := by
  rw [← key n h, ← prod_const]
  refine dvd_trans (prod_dvd_prod_of_dvd _ _ fun p hp => ?_)
    (prod_dvd_prod_of_subset _ _ _ (erase_subset 2 _))
  rw [mem_erase] at hp
  have hodd : Odd p := (Nat.prime_of_mem_primeFactors hp.2).odd_of_ne_two hp.1
  exact (odd_one.add_odd hodd.pow).two_dvd

lemma ev (n : ℕ) (h : Erdos1052.IsUnitaryPerfect n) : Even n := by
  have hn : n ≠ 0 := h.2.ne'
  by_contra hodd
  rw [Nat.not_even_iff_odd] at hodd
  have hk := key n h
  have h2 : n.primeFactors.erase 2 = n.primeFactors := by
    apply erase_eq_of_notMem
    intro hm
    exact (Nat.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (Nat.dvd_of_mem_primeFactors hm))
  have hd := dv n h
  rw [h2] at hd
  have hcop : Nat.Coprime (2 ^ n.primeFactors.card) n :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr hodd)
  have hd2 : 2 ^ n.primeFactors.card ∣ 2 := hcop.dvd_of_dvd_mul_right hd
  have hc : n.primeFactors.card ≤ 1 := by
    have := Nat.le_of_dvd (by norm_num) hd2
    by_contra hlt
    push_neg at hlt
    have : 2 ^ 2 ≤ 2 ^ n.primeFactors.card := Nat.pow_le_pow_right (by norm_num) hlt
    omega
  rcases Nat.lt_or_ge n.primeFactors.card 1 with h0 | h1
  · have : n.primeFactors = ∅ := Finset.card_eq_zero.mp (by omega)
    have hn1 : n = 1 := by
      rw [Nat.primeFactors_eq_empty] at this
      rcases this with h | h
      · exact absurd h hn
      · exact h
    subst hn1
    simp at hk
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (le_antisymm hc h1)
    have hpm : p ∈ n.primeFactors := by rw [hp]; exact mem_singleton_self p
    have hpp := Nat.prime_of_mem_primeFactors hpm
    have hnp : n = p ^ n.factorization p := by
      have := Nat.factorization_prod_pow_eq_self hn
      rw [Finsupp.prod, Nat.support_factorization, hp, prod_singleton] at this
      exact this.symm
    rw [hp, prod_singleton] at hk
    have hpos : 0 < n.factorization p := hpp.factorization_pos_of_dvd hn (Nat.dvd_of_mem_primeFactors hpm)
    have : p ≤ p ^ n.factorization p := Nat.le_self_pow hpos.ne' p
    have := hpp.two_le
    omega

lemma main (n z a e : ℕ) (h : Erdos1052.IsUnitaryPerfect n) (S : Finset ℕ)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) (hz : z ∈ S)
    (ha : n.factorization 2 = a) (he : n.factorization z = e) :
    1 ≤ a ∧ 2 ≤ e ∧ (2 ^ a + 1) * (z ^ e + 1) ∣ 2 * n ∧
    insert z (((2 ^ a + 1) * (z ^ e + 1)).primeFactors.filter
      fun q => q ≠ 2 ∧ q ^ 2 ∣ (2 ^ a + 1) * (z ^ e + 1)) ⊆ S := by
  have hn : n ≠ 0 := h.2.ne'
  have hev := even_iff_two_dvd.mp (ev n h)
  obtain ⟨hzp, hz2, hzd⟩ := (hS z).mp hz
  have h2 : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hev, hn⟩
  have hzm : z ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hzp, dvd_trans (dvd_pow_self z two_ne_zero) hzd, hn⟩
  have hzne : z ∈ n.primeFactors.erase 2 := mem_erase.mpr ⟨hz2, hzm⟩
  have ha1 : 1 ≤ a := by
    rw [← ha]; exact (Nat.prime_two.factorization_pos_of_dvd hn hev)
  have he2 : 2 ≤ e := by
    rw [← he]
    exact (hzp.pow_dvd_iff_le_factorization hn).mp hzd
  have hw : (2 ^ a + 1) * (z ^ e + 1) ∣ 2 * n := by
    rw [← key n h, ← mul_prod_erase _ _ h2, ← mul_prod_erase _ _ hzne, ← mul_assoc]
    refine Dvd.dvd.mul_right ?_ _
    rw [ha, he, add_comm 1 (2 ^ a), add_comm 1 (z ^ e)]
  refine ⟨ha1, he2, hw, ?_⟩
  intro q hq
  rw [mem_insert] at hq
  rcases hq with rfl | hq
  · exact hz
  · rw [mem_filter] at hq
    obtain ⟨hqm, hq2, hqd⟩ := hq
    have hqp := Nat.prime_of_mem_primeFactors hqm
    rw [hS]
    refine ⟨hqp, hq2, ?_⟩
    have hc : Nat.Coprime (q ^ 2) 2 :=
      Nat.Coprime.pow_left _ ((Nat.coprime_primes hqp Nat.prime_two).mpr hq2)
    exact hc.dvd_of_dvd_mul_left (dvd_trans hqd hw)

end OMA


theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R2_H2_R4_H2_R2.H2 :=
  fun n z a e h S hS hz ha he => OMA.main n z a e h S hS hz ha he
