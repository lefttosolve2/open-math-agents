import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2
import Mathlib

/-!
# Coprime root lifting and Schur-Zassenhaus subgroup lifting

For a finite group `G` and a normal subgroup `K` of order coprime to `n > 0`:
1. Every `n`-th root of unity in `G ⧸ K` lifts to an `n`-th root of unity in `G` via
   Bezout's identity for `Nat.card K` and `n`, yielding the root-count inequality.
2. Every subgroup `J ≤ G ⧸ K` of order `n` lifts to a subgroup `H ≤ G` of order `n`
   by applying the Schur-Zassenhaus theorem to `K.subgroupOf (J.comap (QuotientGroup.mk' K))`.
-/

open OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2

theorem OMA.solution : OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H1 := by
  classical
  intro G _ _ K _ n _ hcop
  let π := QuotientGroup.mk' K
  constructor
  · have hlift : ∀ y : G ⧸ K, y ^ n = 1 → ∃ x : G, x ^ n = 1 ∧ π x = y := by
      intro y hy
      obtain ⟨g, hg⟩ := QuotientGroup.mk'_surjective K y
      have hgnK : g ^ n ∈ K := (QuotientGroup.eq_one_iff _).mp (by
        change π (g ^ n) = 1
        rw [map_pow, hg, hy])
      have hgnm : (g ^ n) ^ Nat.card K = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard hgnK)
      let m := Nat.card K
      let a := Nat.gcdA m n
      let b := Nat.gcdB m n
      have hbez : (1 : ℤ) = (m : ℤ) * a + (n : ℤ) * b := by
        have h := Nat.gcd_eq_gcd_ab m n
        rw [hcop.gcd_eq_one, Nat.cast_one] at h
        exact h
      refine ⟨g ^ ((m : ℤ) * a), ?_, ?_⟩
      · rw [← zpow_natCast, ← zpow_mul]
        have heq : (m : ℤ) * a * (n : ℤ) = ((n * m : ℕ) : ℤ) * a := by
          push_cast
          ring
        rw [heq, zpow_mul, zpow_natCast, pow_mul, hgnm, one_zpow]
      · rw [map_zpow, hg]
        have hyz : y ^ (n : ℤ) = 1 := by rw [zpow_natCast, hy]
        calc y ^ ((m : ℤ) * a)
            = y ^ ((m : ℤ) * a) * (y ^ (n : ℤ)) ^ b := by rw [hyz, one_zpow, mul_one]
          _ = y ^ ((m : ℤ) * a + (n : ℤ) * b) := by rw [← zpow_mul, ← zpow_add]
          _ = y ^ (1 : ℤ) := by rw [← hbez]
          _ = y := zpow_one y
    choose f hf_pow hf_pi using hlift
    refine Set.ncard_le_ncard_of_injOn (fun y => if hy : y ^ n = 1 then f y hy else 1) ?_ ?_
    · intro y hy
      change y ^ n = 1 at hy
      change (if hy' : y ^ n = 1 then f y hy' else 1) ^ n = 1
      rw [dif_pos hy]
      exact hf_pow y hy
    · intro y₁ hy₁ y₂ hy₂ hEq
      change y₁ ^ n = 1 at hy₁
      change y₂ ^ n = 1 at hy₂
      dsimp only at hEq
      rw [dif_pos hy₁, dif_pos hy₂] at hEq
      have hπ := congrArg π hEq
      rwa [hf_pi y₁ hy₁, hf_pi y₂ hy₂] at hπ
  · intro J hJ
    let M : Subgroup G := J.comap π
    have hKM : K ≤ M := fun k hk => by
      change π k ∈ J
      have h1 : π k = 1 := (QuotientGroup.eq_one_iff k).mpr hk
      rw [h1]
      exact J.one_mem
    let N : Subgroup M := K.subgroupOf M
    have hN_card : Nat.card N = Nat.card K :=
      Nat.card_congr (Subgroup.subgroupOfEquivOfLe hKM).toEquiv
    have hM_card : Nat.card M = Nat.card K * n := by
      calc Nat.card M
          = Nat.card K * Nat.card J := card_preimage K (J : Set (G ⧸ K))
        _ = Nat.card K * n := congrArg (Nat.card K * ·) hJ
    have hN_idx : N.index = n := by
      have hmul := N.card_mul_index
      rw [hN_card, hM_card] at hmul
      exact Nat.eq_of_mul_eq_mul_left Nat.card_pos hmul
    have hcopN : (Nat.card N).Coprime N.index := by
      rw [hN_card, hN_idx]
      exact hcop
    obtain ⟨H', hcomp⟩ := Subgroup.exists_right_complement'_of_coprime hcopN
    have hH'_card : Nat.card H' = n := (Subgroup.IsComplement.card_right hcomp).trans hN_idx
    exact ⟨H'.map M.subtype, (M.card_subtype H').trans hH'_card⟩
