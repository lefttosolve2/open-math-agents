import OMAStatements.S_mo_33767
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.IndexNormal

-- (1) A Sylow 3-subgroup has index 2, hence is normal. (2) A normal N of order 8 (index 3) or 3
-- (index 8) contains every g with g^|N| = 1, since the image of g in G/N has order dividing both
-- |N| and the coprime index; but S₄ has 16 such elements for 8 and 9 for 3.

namespace OMA.P33767

theorem mem_of_pow {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hcop : Nat.Coprime (Nat.card N) N.index) (g : G) (hg : g ^ Nat.card N = 1) : g ∈ N := by
  have h1 : orderOf (QuotientGroup.mk g : G ⧸ N) ∣ Nat.card N :=
    orderOf_dvd_of_pow_eq_one (by rw [← QuotientGroup.mk_pow, hg, QuotientGroup.mk_one])
  have h2 : orderOf (QuotientGroup.mk g : G ⧸ N) ∣ N.index := orderOf_dvd_natCard _
  have h3 : orderOf (QuotientGroup.mk g : G ⧸ N) = 1 :=
    Nat.dvd_one.1 (hcop ▸ Nat.dvd_gcd h1 h2)
  rw [orderOf_eq_one_iff, QuotientGroup.eq_one_iff] at h3
  exact h3

set_option maxRecDepth 100000 in
theorem count8 :
    (Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ^ 8 = 1)).card = 16 := by decide

theorem count3 :
    (Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ^ 3 = 1)).card = 9 := by decide

theorem bound (N : Subgroup (Equiv.Perm (Fin 4))) [N.Normal] (m : ℕ) (hm : Nat.card N = m)
    (hcop : Nat.Coprime (Nat.card N) N.index) :
    (Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ^ m = 1)).card ≤ m := by
  have hsub : ((Finset.univ.filter (fun g : Equiv.Perm (Fin 4) => g ^ m = 1) : Finset _) :
      Set (Equiv.Perm (Fin 4))) ⊆ (N : Set (Equiv.Perm (Fin 4))) := by
    intro g hg
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hg
    exact mem_of_pow N hcop g (hm ▸ hg)
  have := Set.ncard_le_ncard hsub (Set.toFinite _)
  rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq] at this
  simpa [hm] using this

end OMA.P33767

open OMA.P33767 in
theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  refine ⟨fun G _ _ k hG => ?_, ?_⟩
  · obtain ⟨H, hH⟩ := Sylow.exists_subgroup_card_pow_prime (G := G) 3 (n := k)
      ⟨2, hG⟩
    refine ⟨H, Subgroup.normal_of_index_eq_two ?_, hH⟩
    have h := H.card_mul_index
    rw [hH, hG] at h
    have hpos : 0 < 3 ^ k := by positivity
    exact (Nat.eq_of_mul_eq_mul_left hpos h)
  · rintro ⟨N, hN, h8 | h3⟩
    · have hG : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
      have hi := N.card_mul_index
      rw [h8, hG] at hi
      have hidx : N.index = 3 := by omega
      have := bound N 8 h8 (by rw [h8, hidx]; norm_num)
      rw [count8] at this
      omega
    · have hG : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
        rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; rfl
      have hi := N.card_mul_index
      rw [h3, hG] at hi
      have hidx : N.index = 8 := by omega
      have := bound N 3 h3 (by rw [h3, hidx]; norm_num)
      rw [count3] at this
      omega
