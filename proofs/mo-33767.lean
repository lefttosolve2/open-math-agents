import OMAStatements.S_mo_33767
import Mathlib

open Equiv Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · intro G _ _ k h
    let P : Sylow 3 G := Classical.choice inferInstance
    have hf : Nat.factorization (Nat.card G) 3 = k := by
      rw [h, Nat.factorization_mul (pow_ne_zero _ (by decide)) (by decide),
        Finsupp.add_apply, Nat.prime_three.factorization_pow, Nat.prime_two.factorization,
        Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by decide)]
      omega
    have hp : Nat.card P = 3^k := by rw [P.card_eq_multiplicity, hf]
    have he := (P : Subgroup G).card_mul_index
    change Nat.card P * (P : Subgroup G).index = Nat.card G at he
    rw [hp, h, Nat.mul_left_cancel_iff (by positivity : 0 < 3^k)] at he
    exact ⟨P, normal_of_index_eq_two he, hp⟩
  · let G := Perm (Fin 4)
    have hc : Nat.card (Perm (Fin 4)) = 24 := by
      rw [Nat.card_perm, Nat.card_fin]
      decide
    let s : Perm (Fin 4) := swap 0 1
    let t : Perm (Fin 4) := swap 1 2
    let u : Perm (Fin 4) := swap 1 3
    let p : Perm (Fin 4) := s*t
    let q : Perm (Fin 4) := s*u
    have hp : orderOf p = 3 := orderOf_eq_prime (by decide) (by decide)
    have hq : orderOf q = 3 := orderOf_eq_prime (by decide) (by decide)
    have hpq : orderOf (p*q) = 2 := orderOf_eq_prime (by decide) (by decide)
    rintro ⟨N, hN, hcard | hcard⟩
    · letI := hN
      have he : Nat.card (G ⧸ N) = 3 := by
        have hi : 8 * Nat.card (G ⧸ N) = 24 := by
          simpa only [Subgroup.index_eq_card, hcard, hc] using N.card_mul_index
        omega
      have hswap (w : G) (hw : w^2=1) : w ∈ N := by
        let f := QuotientGroup.mk' N
        apply (QuotientGroup.eq_one_iff w).mp
        change f w = 1
        have hh : (f w)^2=1 := by rw [← map_pow, hw, map_one]
        have h₂ : orderOf (f w) ∣ 2 := orderOf_dvd_of_pow_eq_one hh
        have h₃ : orderOf (f w) ∣ 3 := he ▸ orderOf_dvd_natCard (f w)
        have h₁ := Nat.dvd_gcd h₂ h₃
        exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one h₁)
      have hm : p ∈ N := N.mul_mem (hswap s (by decide)) (hswap t (by decide))
      have hd := N.orderOf_dvd_natCard hm
      rw [hp, hcard] at hd
      omega
    · have hd : 3 ∣ Nat.card N := by rw [hcard]
      obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' 3 hd
      have hz' : orderOf (z : G) = 3 := (Subgroup.orderOf_coe z).trans hz
      have hcyc (v : G) (hv : orderOf v = 3) : v.cycleType = {3} := by
        have hv' : v.IsCycle := Equiv.Perm.isCycle_of_prime_order'
          (by rw [hv]; exact Nat.prime_three) (by rw [hv]; decide)
        rw [hv'.cycleType, ← hv'.orderOf, hv]
      have hmem (v : G) (hv : orderOf v = 3) : v ∈ N := by
        have hh : IsConj (z : G) v :=
          Equiv.Perm.isConj_iff_cycleType_eq.mpr ((hcyc _ hz').trans (hcyc _ hv).symm)
        obtain ⟨c, rfl⟩ := isConj_iff.mp hh
        exact hN.conj_mem _ z.property c
      have hnot := N.orderOf_dvd_natCard (N.mul_mem (hmem p hp) (hmem q hq))
      rw [hpq, hcard] at hnot
      omega
