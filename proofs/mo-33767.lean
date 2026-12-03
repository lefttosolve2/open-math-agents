import OMAStatements.S_mo_33767
import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Perm.Cycle.Concrete

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  refine ⟨?_, ?_⟩
  · intro G _ _ k hG
    classical
    haveI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    haveI : Fintype G := Fintype.ofFinite G
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow 3 G))
    haveI : Fintype (G ⧸ (P : Subgroup G)) := Fintype.ofFinite _
    have hPcard : Nat.card P = 3 ^ k := by
      have h1 := P.card_eq_multiplicity
      rw [hG] at h1
      have hfac : Nat.factorization (3 ^ k * 2) 3 = k := by
        rw [Nat.factorization_mul (by positivity) (by norm_num), Finsupp.add_apply,
          Nat.Prime.factorization_pow Nat.prime_three, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd (by norm_num : ¬ 3 ∣ 2), add_zero]
      rw [hfac] at h1
      exact h1
    have hidx : (P : Subgroup G).index = 2 := by
      have hmul := Subgroup.card_mul_index (P : Subgroup G)
      rw [hPcard, hG] at hmul
      exact Nat.eq_of_mul_eq_mul_left (by positivity : 0 < 3 ^ k) hmul
    have hPnorm : (P : Subgroup G).Normal := Subgroup.normal_of_index_eq_two hidx
    exact ⟨(P : Subgroup G), hPnorm, hPcard⟩
  · rintro ⟨N, hNnorm, hNcard⟩
    classical
    have hconj : ∀ g ∈ N, ∀ x : Equiv.Perm (Fin 4), x * g * x⁻¹ ∈ N :=
      fun g hg x => hNnorm.conj_mem g hg x
    have hnot_in_N_of_3cycle : ∀ c : Equiv.Perm (Fin 4), c ^ 3 = 1 → c ≠ 1 →
        c ∈ N → Nat.card N ≠ 8 := by
      intro c hc3 hc1 hcN h8
      have hord : orderOf c = 3 := by
        have hdvd : orderOf c ∣ 3 := orderOf_dvd_of_pow_eq_one hc3
        have hne1 : orderOf c ≠ 1 := fun h => hc1 (orderOf_eq_one_iff.mp h)
        rcases (Nat.dvd_prime Nat.prime_three).mp hdvd with h1 | h3
        · exact absurd h1 hne1
        · exact h3
      have hord_sub : orderOf (⟨c, hcN⟩ : N) = 3 := by
        rw [Subgroup.orderOf_mk, hord]
      have hdvdN : orderOf (⟨c, hcN⟩ : N) ∣ Nat.card N := orderOf_dvd_natCard _
      rw [hord_sub, h8] at hdvdN
      norm_num at hdvdN
    rcases hNcard with h8 | h3
    · -- Case |N| = 8: N contains some element outside V₄
      let V4 : Finset (Equiv.Perm (Fin 4)) :=
        {1, Equiv.swap 0 1 * Equiv.swap 2 3,
         Equiv.swap 0 2 * Equiv.swap 1 3, Equiv.swap 0 3 * Equiv.swap 1 2}
      have hV4_card : V4.card ≤ 4 := by decide
      have hex_out : ∃ g ∈ N, g ∉ V4 := by
        by_contra hall
        push_neg at hall
        have hsub : (Finset.univ.filter (· ∈ N)) ⊆ V4 := fun g hg => hall g (Finset.mem_filter.mp hg).2
        have hle : (Finset.univ.filter (· ∈ N)).card ≤ 4 := le_trans (Finset.card_le_card hsub) hV4_card
        have heq8 : (Finset.univ.filter (· ∈ N)).card = 8 := by
          rw [← h8, Nat.card_eq_fintype_card, Fintype.card_subtype]
        omega
      -- Since |S₄ / N| = 24 / 8 = 3, every element x has x^3 ∈ N!
      -- In particular, every transposition τ has τ^2 = 1, so τ = τ^3 ∈ N.
      -- Hence (0 1) * (1 2) ∈ N has order 3, contradicting |N| = 8!
      have hcardQ : Nat.card (Equiv.Perm (Fin 4) ⧸ N) = 3 := by
        have hlag := Subgroup.card_mul_index N
        have hS4 : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
          rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
          decide
        rw [h8, hS4] at hlag
        have hidx : N.index = 3 := by omega
        rw [Subgroup.index_eq_card] at hidx
        exact hidx
      have hpow3 : ∀ x : Equiv.Perm (Fin 4), x ^ 3 ∈ N := by
        intro x
        rw [← QuotientGroup.eq_one_iff]
        have hq := pow_card_eq_one (x := (QuotientGroup.mk x : Equiv.Perm (Fin 4) ⧸ N))
        rw [← Nat.card_eq_fintype_card, hcardQ, ← QuotientGroup.mk_pow] at hq
        exact hq
      have hs01 : Equiv.swap (0 : Fin 4) 1 ∈ N := by
        have h := hpow3 (Equiv.swap 0 1)
        have hsq : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 0 1 = 1 := Equiv.swap_mul_self 0 1
        have hcube : Equiv.swap (0 : Fin 4) 1 ^ 3 = Equiv.swap 0 1 := by
          rw [pow_succ, pow_two, hsq, one_mul]
        rwa [hcube] at h
      have hs12 : Equiv.swap (1 : Fin 4) 2 ∈ N := by
        have h := hpow3 (Equiv.swap 1 2)
        have hsq : Equiv.swap (1 : Fin 4) 2 * Equiv.swap 1 2 = 1 := Equiv.swap_mul_self 1 2
        have hcube : Equiv.swap (1 : Fin 4) 2 ^ 3 = Equiv.swap 1 2 := by
          rw [pow_succ, pow_two, hsq, one_mul]
        rwa [hcube] at h
      let c : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hcN : c ∈ N := N.mul_mem hs01 hs12
      have hc3 : c ^ 3 = 1 := by decide
      have hc1 : c ≠ 1 := by decide
      exact hnot_in_N_of_3cycle c hc3 hc1 hcN h8
    · -- Case |N| = 3: N contains some g ≠ 1; its conjugates by {1} ∪ swaps already give ≥ 4 elements!
      have hex_ne1 : ∃ g ∈ N, g ≠ 1 := by
        by_contra hall
        push_neg at hall
        have hsub : (Finset.univ.filter (· ∈ N)) ⊆ {1} := fun g hg =>
          Finset.mem_singleton.mpr (hall g (Finset.mem_filter.mp hg).2)
        have hle : (Finset.univ.filter (· ∈ N)).card ≤ 1 := le_trans (Finset.card_le_card hsub) (by simp)
        have heq3 : (Finset.univ.filter (· ∈ N)).card = 3 := by
          rw [← h3, Nat.card_eq_fintype_card, Fintype.card_subtype]
        omega
      obtain ⟨g, hgN, hg1⟩ := hex_ne1
      let swaps : List (Equiv.Perm (Fin 4)) :=
        [Equiv.swap 0 1, Equiv.swap 0 2, Equiv.swap 0 3,
         Equiv.swap 1 2, Equiv.swap 1 3, Equiv.swap 2 3]
      let conjSet (a : Equiv.Perm (Fin 4)) : Finset (Equiv.Perm (Fin 4)) :=
        insert 1 ((1 :: swaps).map fun x => x * a * x⁻¹).toFinset
      have hconj_big : ∀ a : Equiv.Perm (Fin 4), a ≠ 1 → 4 ≤ (conjSet a).card := by decide
      have hsub : conjSet g ⊆ Finset.univ.filter (· ∈ N) := by
        intro u hu
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ u, ?_⟩
        rcases Finset.mem_insert.mp hu with rfl | him
        · exact N.one_mem
        · rw [List.mem_toFinset, List.mem_map] at him
          rcases him with ⟨x, _, rfl⟩
          exact hconj g hgN x
      have hle := Finset.card_le_card hsub
      have hge4 := hconj_big g hg1
      have heq3 : (Finset.univ.filter (· ∈ N)).card = 3 := by
        rw [← h3, Nat.card_eq_fintype_card, Fintype.card_subtype]
      omega
