import OMAReductions.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1

-- Credit: @gvisniuc
-- A nonabelian finite simple group of even order has order divisible by 4: an involution acts on
-- the group by left multiplication as an odd permutation, so the sign map has a proper kernel.

open Equiv


theorem four_dvd_card_of_simple (S : Type) [Group S] [Finite S] [IsSimpleGroup S]
    (hnc : ¬ IsMulCommutative S) (he : Even (Nat.card S)) : 4 ∣ Nat.card S := by
  classical
  letI := Fintype.ofFinite S
  by_contra h4
  have hcard : Nat.card S = Fintype.card S := Nat.card_eq_fintype_card
  -- an element of order 2
  obtain ⟨t, ht⟩ := exists_prime_orderOf_dvd_card 2 (by rw [← hcard]; exact even_iff_two_dvd.mp he)
  -- left multiplication as a permutation
  let φ : S →* Perm S := MulAction.toPermHom S S
  have hφ : ∀ a x, φ a x = a * x := fun a x => rfl
  have hinj : Function.Injective φ := by
    intro a b hab
    have := congrArg (fun f : Perm S => f 1) hab
    simpa [hφ] using this
  set σ := φ t with hσdef
  have hord : orderOf σ = 2 := by rw [hσdef, orderOf_injective φ hinj t, ht]
  -- σ has no fixed point
  have hsupp : σ.support = Finset.univ := by
    ext x
    simp only [Perm.mem_support, Finset.mem_univ, iff_true]
    intro hx
    have h1 : t * x = x := by rw [← hφ]; exact hx
    have : t = 1 := by simpa using h1
    rw [this, orderOf_one] at ht
    exact absurd ht (by norm_num)
  obtain ⟨k, hk⟩ := Perm.cycleType_prime_order (σ := σ) (by rw [hord]; exact Nat.prime_two)
  rw [hord] at hk
  have hsum : 2 * (k + 1) = Fintype.card S := by
    have := Perm.sum_cycleType σ
    rw [hk, hsupp, Finset.card_univ, Multiset.sum_replicate, smul_eq_mul] at this
    linarith
  have hodd : Odd (k + 1) := by
    rcases Nat.even_or_odd (k + 1) with ⟨m, hm⟩ | h
    · exact absurd ⟨m, by rw [hcard, ← hsum, hm]; ring⟩ h4
    · exact h
  have hsign : Perm.sign σ = -1 := by
    rw [Perm.sign_of_cycleType, hk, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul]
    have : Odd ((k + 1) * 2 + (k + 1)) := by
      obtain ⟨m, hm⟩ := hodd
      exact ⟨3 * m + 1, by omega⟩
    exact Odd.neg_one_pow (α := ℤˣ) this
  -- the sign homomorphism
  let ψ : S →* ℤˣ := Perm.sign.comp φ
  have hψt : ψ t = -1 := hsign
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal ψ.ker ψ.normal_ker with hbot | htop
  · apply hnc
    have hψinj : Function.Injective ψ := (MonoidHom.ker_eq_bot_iff ψ).mp hbot
    exact ⟨⟨fun a b => hψinj (by rw [map_mul, map_mul, mul_comm])⟩⟩
  · have : t ∈ ψ.ker := by rw [htop]; exact Subgroup.mem_top t
    rw [MonoidHom.mem_ker, hψt] at this
    exact absurd this (by decide)

theorem OMA.solution : OMA.R_Erdos1160_erdos_1160_variants_sum_R3_H1_R2_H2_R1_H1_R1_H4_R1.H1 :=
  fun S _ _ _ hnc he => four_dvd_card_of_simple S hnc he
