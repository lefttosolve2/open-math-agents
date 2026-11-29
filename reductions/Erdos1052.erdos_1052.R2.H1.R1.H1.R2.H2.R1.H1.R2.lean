import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1

/-!
# Explicit Fermat depth collapse (v_2(a) <= 2) and Lucas 16-congruence (v_2(a) >= 3)

Orthogonal reduction `Erdos1052.erdos_1052.R2.H1.R1.H1.R2.H2.R1.H1.R2` of
`OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1` (independent of `.R1` depth-vs-prime
decomposition).

We unconditionally prove:
1. Upper-bound saturation: replacing `min (c.factorization p) ((ordCompl[2] a).factorization p)`
   over `p ∈ c.primeFactors` by `(ordCompl[2] a).factorization p` over `(ordCompl[2] a).primeFactors`
   never decreases the Fermat-supported divisor product.
2. Small 2-adic depth collapse (`a.factorization 2 <= 2`): `F = 2^(2^s) + 1` is `3, 5, 17`
   respectively (all prime), collapsing the active Fermat factor set inside `{3, 5, 17}`.
3. Lucas congruence (`3 <= a.factorization 2`): every prime `p ∣ 2^(2^s) + 1` satisfies
   `orderOf (2 : ZMod p) = 2^(s + 1) ∣ p - 1`, locking `p % 16 = 1`.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2

open scoped BigOperators

lemma sat_le_odd_index (c u F : ℕ) :
    (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F),
      p ^ min (c.factorization p) (u.factorization p)) ≤
    ∏ p ∈ u.primeFactors.filter (fun p => p ∣ F), p ^ u.factorization p := by
  classical
  let T := c.primeFactors.filter (fun p => p ∣ F)
  let U := u.primeFactors.filter (fun p => p ∣ F)
  have h1 : (∏ p ∈ T, p ^ min (c.factorization p) (u.factorization p)) ≤
      ∏ p ∈ T, p ^ u.factorization p := by
    apply Finset.prod_le_prod'
    intro p hpT
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpT).1
    exact Nat.pow_le_pow_right hp.pos (min_le_right _ _)
  have h2 : ∏ p ∈ T, p ^ u.factorization p = ∏ p ∈ T ∩ U, p ^ u.factorization p := by
    refine (Finset.prod_subset Finset.inter_subset_left ?_).symm
    intro p hpT hpTU
    have hpF : p ∣ F := (Finset.mem_filter.mp hpT).2
    have hpu : p ∉ u.primeFactors := fun hmem =>
      hpTU (Finset.mem_inter.mpr ⟨hpT, Finset.mem_filter.mpr ⟨hmem, hpF⟩⟩)
    have hz : u.factorization p = 0 := by
      rw [← Nat.support_factorization, Finsupp.mem_support_iff, not_ne_iff] at hpu
      exact hpu
    simp [hz]
  have h3 : ∏ p ∈ T ∩ U, p ^ u.factorization p ≤ ∏ p ∈ U, p ^ u.factorization p := by
    apply Finset.prod_le_prod_of_subset_of_one_le' Finset.inter_subset_right
    intro p hpU _
    have hp : p.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hpU).1
    exact Nat.one_le_pow _ _ hp.pos
  exact h1.trans (h2.le.trans h3)

lemma mod_16_of_dvd_sub_one {p : ℕ} (h1 : 1 < p) (hd : 16 ∣ p - 1) : p % 16 = 1 := by omega

lemma lucas_mod_sixteen {s p : ℕ} (hs : 3 ≤ s) (hp : p.Prime)
    (hd : p ∣ 2 ^ (2 ^ s) + 1) : p % 16 = 1 := by
  have hoddF : Odd (2 ^ (2 ^ s) + 1) :=
    (even_two.pow_of_ne_zero (Nat.two_pow_pos s).ne').add_odd odd_one
  have hp_odd : Odd p := hoddF.of_dvd_nat hd
  have hp_ne2 : p ≠ 2 := by
    rintro rfl
    exact (by decide : ¬ Odd 2) hp_odd
  let : Fact p.Prime := ⟨hp⟩
  have hz : (2 : ZMod p) ^ (2 ^ s) + 1 = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff (2 ^ (2 ^ s) + 1) p).mpr hd
  have hminus : (2 : ZMod p) ^ (2 ^ s) = -1 := eq_neg_of_add_eq_zero_left hz
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro h
    have h2z : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination -h
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
    exact hp_ne2 ((Nat.prime_two.dvd_iff_eq hp.ne_one).mp hd2).symm
  have htop : (2 : ZMod p) ^ (2 ^ (s + 1)) = 1 := by
    rw [pow_succ 2 s, pow_mul, hminus]
    norm_num
  have hord : orderOf (2 : ZMod p) = 2 ^ (s + 1) :=
    orderOf_eq_prime_pow (p := 2) (n := s) (x := (2 : ZMod p)) (by rwa [hminus]) htop
  have h2nz : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [h, zero_pow (pow_ne_zero (s + 1) (by decide : (2 : ℕ) ≠ 0))] at htop
    exact zero_ne_one htop
  have hdvd : 2 ^ (s + 1) ∣ p - 1 := by
    rw [← hord]
    exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2nz)
  have h16 : 16 ∣ 2 ^ (s + 1) := by
    simpa [show (2 ^ 4 : ℕ) = 16 by norm_num] using
      Nat.pow_dvd_pow 2 (by omega : 4 ≤ s + 1)
  exact mod_16_of_dvd_sub_one hp.one_lt (h16.trans hdvd)

lemma small_fermat_subset {s u : ℕ} (hs : s ≤ 2) :
    u.primeFactors.filter (fun p => p ∣ 2 ^ (2 ^ s) + 1) ⊆
      ({3, 5, 17} : Finset ℕ).filter (fun p => p ∣ 2 ^ (2 ^ s) + 1) := by
  intro p hp
  obtain ⟨hpm, hd⟩ := Finset.mem_filter.mp hp
  have hpp : p.Prime := Nat.prime_of_mem_primeFactors hpm
  refine Finset.mem_filter.mpr ⟨?_, hd⟩
  interval_cases s
  · norm_num at hd
    have heq : p = 3 := ((by decide : Nat.Prime 3).dvd_iff_eq hpp.ne_one).mp hd |>.symm
    simp [heq]
  · norm_num at hd
    have heq : p = 5 := ((by decide : Nat.Prime 5).dvd_iff_eq hpp.ne_one).mp hd |>.symm
    simp [heq]
  · norm_num at hd
    have heq : p = 17 := ((by decide : Nat.Prime 17).dvd_iff_eq hpp.ne_one).mp hd |>.symm
    simp [heq]

/-- Bounded Fermat-supported index power when `a.factorization 2 ≤ 2` (`F ∈ {3, 5, 17}`). -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let F := 2 ^ (2 ^ a.factorization 2) + 1
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a → a.factorization 2 ≤ 2 →
      (∏ p ∈ ({3, 5, 17} : Finset ℕ).filter (fun p => p ∣ F),
        p ^ (ordCompl[2] a).factorization p) ≤ B

/-- Bounded Fermat-supported index power when `3 ≤ a.factorization 2` (all active primes satisfy `p % 16 = 1`). -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let a := n.factorization 2
    let F := 2 ^ (2 ^ a.factorization 2) + 1
    4 ≤ S.card → R.Nonempty → 4 ≤ a → 1 < ordCompl[2] a → 3 ≤ a.factorization 2 →
      (∏ p ∈ (ordCompl[2] a).primeFactors.filter (fun p => p % 16 = 1 ∧ p ∣ F),
        p ^ (ordCompl[2] a).factorization p) ≤ B

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1.H1 := by
  rintro ⟨B1, hB1⟩ ⟨B2, hB2⟩
  refine ⟨max B1 B2, ?_⟩
  intro n hn
  dsimp only
  intro hS hR ha hu
  let a := n.factorization 2
  let c := ∏ p ∈ n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1), p ^ n.factorization p
  let F := 2 ^ (2 ^ a.factorization 2) + 1
  let u := ordCompl[2] a
  have hsat := sat_le_odd_index c u F
  by_cases hs : a.factorization 2 ≤ 2
  · have hsub : u.primeFactors.filter (fun p => p ∣ F) ⊆
        ({3, 5, 17} : Finset ℕ).filter (fun p => p ∣ F) :=
      small_fermat_subset hs
    have hprod : ∏ p ∈ u.primeFactors.filter (fun p => p ∣ F), p ^ u.factorization p ≤
        ∏ p ∈ ({3, 5, 17} : Finset ℕ).filter (fun p => p ∣ F), p ^ u.factorization p := by
      apply Finset.prod_le_prod_of_subset_of_one_le' hsub
      intro p hp _
      have hp_pos : 0 < p := by
        have hmem := (Finset.mem_filter.mp hp).1
        rcases Finset.mem_insert.mp hmem with rfl | hmem2
        · omega
        · rcases Finset.mem_insert.mp hmem2 with rfl | hmem3
          · omega
          · rw [Finset.mem_singleton] at hmem3; subst hmem3; omega
      exact Nat.one_le_pow _ _ hp_pos
    have hb := hB1 n hn hS hR ha hu hs
    exact hsat.trans (hprod.trans (hb.trans (le_max_left _ _)))
  · have hs3 : 3 ≤ a.factorization 2 := by omega
    have heq : u.primeFactors.filter (fun p => p ∣ F) =
        u.primeFactors.filter (fun p => p % 16 = 1 ∧ p ∣ F) := by
      ext p
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hpm, hd⟩
        exact ⟨hpm, lucas_mod_sixteen hs3 (Nat.prime_of_mem_primeFactors hpm) hd, hd⟩
      · rintro ⟨hpm, _, hd⟩
        exact ⟨hpm, hd⟩
    have hb := hB2 n hn hS hR ha hu hs3
    change (∏ p ∈ c.primeFactors.filter (fun p => p ∣ F),
      p ^ min (c.factorization p) (u.factorization p)) ≤ max B1 B2
    rw [heq] at hsat
    exact hsat.trans (hb.trans (le_max_right _ _))

end OMA.R_Erdos1052_erdos_1052_R2_H1_R1_H1_R2_H2_R1_H1_R2
