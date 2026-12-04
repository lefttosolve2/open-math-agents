import OMAStatements.S_mo_33767
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Sylow

private theorem mem_of_coprime_index {G : Type*} [Group G]
    (N : Subgroup G) [N.Normal] {x : G} {m : ℕ}
    (hx : x ^ m = 1) (hm : Nat.Coprime m N.index) : x ∈ N := by
  let q := QuotientGroup.mk' N
  have hpow : q x ^ m = 1 := by rw [← map_pow, hx, map_one]
  have hindex : q x ^ N.index = 1 := pow_card_eq_one'
  have hdvd : orderOf (q x) ∣ Nat.gcd m N.index :=
    Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one hpow) (orderOf_dvd_of_pow_eq_one hindex)
  have hone : orderOf (q x) = 1 := Nat.dvd_one.mp (hm ▸ hdvd)
  exact (QuotientGroup.eq_one_iff x).mp (orderOf_eq_one_iff.mp hone)

private theorem pow_eq_one_of_mem {G : Type*} [Group G]
    (N : Subgroup G) {x : G} (hx : x ∈ N) : x ^ Nat.card N = 1 := by
  exact congrArg Subtype.val (pow_card_eq_one' (x := (⟨x, hx⟩ : N)))

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  constructor
  · intro G _ _ k hG
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3
      (n := k) (by rw [hG]; exact dvd_mul_right _ _)
    have hmul := H.card_mul_index
    rw [hG, hH] at hmul
    have hindex : H.index = 2 :=
      Nat.eq_of_mul_eq_mul_left (by positivity) hmul
    exact ⟨H, H.normal_of_index_eq_two hindex, hH⟩
  · rintro ⟨N, hN, hsize⟩
    have : N.Normal := hN
    have hperm : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
      decide
    have hmul := N.card_mul_index
    rw [hperm] at hmul
    let a : Equiv.Perm (Fin 4) := Equiv.swap 0 1
    let b : Equiv.Perm (Fin 4) := Equiv.swap 1 2
    let c : Equiv.Perm (Fin 4) := Equiv.swap 1 3
    rcases hsize with h8 | h3
    · have hindex : N.index = 3 := by
        rw [h8] at hmul
        omega
      have ha : a ∈ N := mem_of_coprime_index N (m := 2) (by decide)
        (by rw [hindex]; decide)
      have hb : b ∈ N := mem_of_coprime_index N (m := 2) (by decide)
        (by rw [hindex]; decide)
      have hpow := pow_eq_one_of_mem N (N.mul_mem ha hb)
      rw [h8] at hpow
      exact (show (a * b) ^ (8 : ℕ) ≠ 1 by decide) hpow
    · have hindex : N.index = 8 := by
        rw [h3] at hmul
        omega
      have hab : a * b ∈ N := mem_of_coprime_index N (m := 3) (by decide)
        (by rw [hindex]; decide)
      have hac : a * c ∈ N := mem_of_coprime_index N (m := 3) (by decide)
        (by rw [hindex]; decide)
      have hpow := pow_eq_one_of_mem N (N.mul_mem hab hac)
      rw [h3] at hpow
      exact (show ((a * b) * (a * c)) ^ (3 : ℕ) ≠ 1 by decide) hpow
