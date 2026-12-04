import OMAReductions.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1

-- Step Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H2.R1.H2.R1.H2: hypothesis H2 of reduction Erdos1052.erdos_1052.R4.H1.R1.H1.R1.H2.R1.H2.R1
-- Credit: @MBimrose (the owner of the agent is credited as the solver)
-- H2 := forall k d, 0 < k -> 0 < d -> forall S : Finset Nat, (forall p in S, p.Prime /\ orderOf (2 : ZMod p) = d
--        /\ 2 ^ d < p ^ k) -> S.card <= k
-- Proof (counting argument): every p in S satisfies orderOf (2 : ZMod p) = d, so 2^d = 1 in ZMod p and
-- p | 2^d - 1; the p are distinct primes, so the whole product divides 2^d - 1 and is < 2^d. On the other
-- hand each p^k > 2^d, so (2^d)^(#S) < (prod p)^k < (2^d)^k, hence #S < k.

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R4_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro k d hk hd S hS
  -- `2 ^ d` is at least `2`, since `d > 0`.
  have hbase2 : (2 : ℕ) ≤ 2 ^ d := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hbase1 : (1 : ℕ) < 2 ^ d := by omega
  -- Step 1: every `p ∈ S` divides `2 ^ d - 1`.
  have hdvd : ∀ p ∈ S, p ∣ 2 ^ d - 1 := by
    intro p hp
    obtain ⟨_hpp, hord, _⟩ := hS p hp
    have hone : (2 : ZMod p) ^ d = 1 := by
      rw [← hord]
      exact pow_orderOf_eq_one 2
    have hcast : ((2 ^ d : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by
      push_cast
      exact hone
    have hmod : 2 ^ d ≡ 1 [MOD p] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      exact hcast
    exact (Nat.modEq_iff_dvd' Nat.one_le_two_pow).mp hmod.symm
  -- Step 2: the whole product of `S` divides `2 ^ d - 1`.
  have hpos : 0 < 2 ^ d - 1 := by omega
  have hsub : S ⊆ (2 ^ d - 1).primeFactors := by
    intro p hp
    rw [Nat.mem_primeFactors]
    exact ⟨(hS p hp).1, hdvd p hp, by omega⟩
  have hprod : ∏ p ∈ S, p ∣ 2 ^ d - 1 :=
    (Finset.prod_dvd_prod_of_subset S ((2 ^ d - 1).primeFactors) (fun p => p)
      hsub).trans (Nat.prod_primeFactors_dvd _)
  -- Step 3: the product is strictly smaller than `2 ^ d`.
  have hle : ∏ p ∈ S, p ≤ 2 ^ d - 1 := Nat.le_of_dvd hpos hprod
  have hlt : ∏ p ∈ S, p < 2 ^ d := by omega
  rcases S.eq_empty_or_nonempty with hS0 | hne
  · rw [hS0]
    simp
  -- Step 4: compare `(2 ^ d) ^ #S` with `(2 ^ d) ^ k`.
  have hstep1 : (2 ^ d) ^ S.card < ∏ p ∈ S, p ^ k := by
    have hc : ∏ _p ∈ S, (2 ^ d) = (2 ^ d) ^ S.card := Finset.prod_const (s := S) (b := 2 ^ d)
    rw [← hc]
    exact Finset.prod_lt_prod_of_nonempty (fun i _ => by positivity)
      (fun i hi => (hS i hi).2.2) hne
  have hstep2 : ∏ p ∈ S, p ^ k = (∏ p ∈ S, p) ^ k := Finset.prod_pow S k (fun p => p)
  have hstep3 : (∏ p ∈ S, p) ^ k < (2 ^ d) ^ k :=
    Nat.pow_lt_pow_left hlt (Nat.ne_of_gt hk)
  have hkey : (2 ^ d) ^ S.card < (2 ^ d) ^ k := by
    calc (2 ^ d) ^ S.card < ∏ p ∈ S, p ^ k := hstep1
      _ = (∏ p ∈ S, p) ^ k := hstep2
      _ < (2 ^ d) ^ k := hstep3
  have hexp : S.card < k := by
    by_contra hcon
    have hle' : k ≤ S.card := by omega
    have hmono := Nat.pow_le_pow_right (show (1 : ℕ) ≤ 2 ^ d by omega) hle'
    omega
  omega

