import OMAReductions.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2
import Mathlib

/-!
Proof of step `opg-subgroup-formed-by-elements-of-order-dividing-n.R1.H2.R2.H1`:
coprime normal kernel root lifting and Schur-Zassenhaus subgroup lifting.
-/

theorem OMA.solution :
    OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.H1 := by
  intro G _ _ K _ n hn hcop
  let k : ℕ := Nat.card K
  refine ⟨?_, ?_⟩
  · have hsurj : ∀ y : G ⧸ K, ∃ g : G, QuotientGroup.mk' K g = y :=
      fun y => Quotient.inductionOn' y fun g => ⟨g, rfl⟩
    let lift : G ⧸ K → G := fun y => Classical.choose (hsurj y)
    have hlift : ∀ y : G ⧸ K, QuotientGroup.mk' K (lift y) = y :=
      fun y => Classical.choose_spec (hsurj y)
    let f : G ⧸ K → G := fun y => (lift y) ^ k
    have hab : (1 : ℤ) = (k : ℤ) * k.gcdA n + (n : ℤ) * k.gcdB n := by
      have hgcd := Nat.gcd_eq_gcd_ab k n
      rw [hcop.gcd_eq_one] at hgcd
      exact_mod_cast hgcd
    have hy_recover : ∀ y : G ⧸ K, y ^ n = 1 → (y ^ k) ^ (k.gcdA n) = y := by
      intro y hy
      calc
        (y ^ k) ^ (k.gcdA n)
          = y ^ ((k : ℤ) * k.gcdA n) := by rw [← zpow_natCast, ← zpow_mul]
        _ = y ^ ((k : ℤ) * k.gcdA n) * 1 := (mul_one _).symm
        _ = y ^ ((k : ℤ) * k.gcdA n) * (y ^ n) ^ (k.gcdB n) := by rw [hy, one_zpow]
        _ = y ^ ((k : ℤ) * k.gcdA n) * y ^ ((n : ℤ) * k.gcdB n) := by
              rw [← zpow_natCast y n, ← zpow_mul]
        _ = y ^ ((k : ℤ) * k.gcdA n + (n : ℤ) * k.gcdB n) := (zpow_add y _ _).symm
        _ = y ^ (1 : ℤ) := by rw [← hab]
        _ = y := zpow_one y
    refine Set.ncard_le_ncard_of_injOn f ?_ ?_
    · intro y hy
      change ((lift y) ^ k) ^ n = 1
      have hmk : QuotientGroup.mk' K ((lift y) ^ n) = 1 := by
        rw [map_pow, hlift y, hy]
      have hmemK : (lift y) ^ n ∈ K := (QuotientGroup.eq_one_iff _).mp hmk
      have hpow_nk : ((lift y) ^ n) ^ k = 1 :=
        orderOf_dvd_iff_pow_eq_one.mp (K.orderOf_dvd_natCard hmemK)
      rw [← pow_mul, mul_comm, pow_mul]
      exact hpow_nk
    · intro y₁ hy₁ y₂ hy₂ hfy
      have hyk : y₁ ^ k = y₂ ^ k := by
        have hmk := congrArg (QuotientGroup.mk' K) hfy
        simpa only [f, map_pow, hlift] using hmk
      rw [← hy_recover y₁ hy₁, ← hy_recover y₂ hy₂, hyk]
  · intro J hJ
    let P : Subgroup G := J.comap (QuotientGroup.mk' K)
    let := Fintype.ofFinite P
    have hP_card : Nat.card P = k * n :=
      (OMA.R_opg_subgroup_formed_by_elements_of_order_dividing_n_R1_H2_R2.card_preimage
        K (J : Set (G ⧸ K))).trans (congrArg (k * ·) hJ)
    have hKP : K ≤ P := by
      intro x hx
      change QuotientGroup.mk' K x ∈ J
      have h1 : QuotientGroup.mk' K x = 1 := (QuotientGroup.eq_one_iff x).mpr hx
      rw [h1]
      exact J.one_mem
    let N : Subgroup P := K.subgroupOf P
    let eNK : N ≃ K :=
      { toFun := fun x => ⟨x.1.1, x.2⟩
        invFun := fun y => ⟨⟨y.1, hKP y.2⟩, y.2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    have hN_card : Nat.card N = k := Nat.card_congr eNK
    have hN_index : N.index = n := by
      apply Nat.mul_left_cancel (Nat.card_pos (α := K))
      calc
        k * N.index = Nat.card N * N.index := by rw [hN_card]
        _ = Nat.card P := N.card_mul_index
        _ = k * n := hP_card
    have hN_cop : (Nat.card N).Coprime N.index := by
      rwa [hN_card, hN_index]
    obtain ⟨H₀, hcomp⟩ := Subgroup.exists_left_complement'_of_coprime hN_cop
    have hH₀_card : Nat.card H₀ = n := hcomp.index_eq_card.symm.trans hN_index
    exact ⟨H₀.map P.subtype, (P.card_subtype H₀).trans hH₀_card⟩
