import OMAStatements.S_mo_33767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ k hG
    have : Fact (Nat.Prime 3) := ⟨by norm_num⟩
    obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := k)
      (by rw [hG]; exact Dvd.intro _ rfl)
    refine ⟨H, ?_, hH⟩
    apply Subgroup.normal_of_index_eq_two
    have h := Subgroup.card_mul_index H
    rw [hH, hG] at h
    exact Nat.eq_of_mul_eq_mul_left (by positivity) h
  · rintro ⟨N, hN, hcard⟩
    have hS : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
    -- for a normal subgroup, every product of index-th powers lies in N, hence is killed by |N|
    have key : ∀ g h : Equiv.Perm (Fin 4),
        (g ^ N.index * h ^ N.index) ^ Nat.card N = 1 := by
      intro g h
      have hm : g ^ N.index * h ^ N.index ∈ N :=
        N.mul_mem (N.pow_index_mem g) (N.pow_index_mem h)
      have h1 := pow_card_eq_one' (G := N) (x := ⟨_, hm⟩)
      exact congrArg Subtype.val h1
    have hidx := Subgroup.card_mul_index N
    rw [hS] at hidx
    rcases hcard with h8 | h3
    · have hi : N.index = 3 := by rw [h8] at hidx; omega
      have h2 := key (Equiv.swap 0 1) (Equiv.swap 1 2)
      rw [hi, h8] at h2
      revert h2
      decide +kernel
    · have hi : N.index = 8 := by rw [h3] at hidx; omega
      have h2 := key (Equiv.swap 0 1 * Equiv.swap 1 2) (Equiv.swap 1 2 * Equiv.swap 2 3)
      rw [hi, h3] at h2
      revert h2
      decide +kernel
