import OMAStatements.S_mse_213358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_213358.main := by
  intro G _ M hN hM
  haveI := hN
  rw [Subgroup.index_eq_card]
  have hsub : ∀ H : Subgroup (G ⧸ M), H = ⊥ ∨ H = ⊤ := by
    intro H
    have hle : M ≤ H.comap (QuotientGroup.mk' M) := by
      intro x hx
      rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff x).mpr hx]
      exact H.one_mem
    rcases hM.le_iff.mp hle with h | h
    · right
      have := congrArg (Subgroup.map (QuotientGroup.mk' M)) h
      rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M), Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective M)] at this
    · left
      have := congrArg (Subgroup.map (QuotientGroup.mk' M)) h
      rwa [Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective M), QuotientGroup.map_mk'_self] at this
  have hne : ∃ g : G, g ∉ M := by
    by_contra hc
    push_neg at hc
    exact hM.1 (eq_top_iff.mpr fun x _ => hc x)
  obtain ⟨g, hg⟩ := hne
  have hq : (g : G ⧸ M) ≠ 1 := fun h => hg ((QuotientGroup.eq_one_iff g).mp h)
  have hgen : ∀ y : G ⧸ M, y ∈ Subgroup.zpowers (g : G ⧸ M) := by
    have htop := (hsub (Subgroup.zpowers (g : G ⧸ M))).resolve_left (Subgroup.zpowers_ne_bot.2 hq)
    intro y
    rw [htop]
    exact Subgroup.mem_top y
  have hα : Nat.card (G ⧸ M) ≠ 1 := by
    intro h1
    have := (Nat.card_eq_one_iff_unique.mp h1).1
    exact hq (Subsingleton.elim _ _)
  rw [← orderOf_eq_card_of_forall_mem_zpowers hgen] at hα ⊢
  have h (n : ℕ) : orderOf (g : G ⧸ M) ∣ n ∨ n.Coprime (orderOf (g : G ⧸ M)) := by
    refine (hsub (Subgroup.zpowers ((g : G ⧸ M) ^ n))).imp ?_ fun h => ?_
    · simp [orderOf_dvd_iff_pow_eq_one]
    · simp only [Nat.coprime_iff_gcd_eq_one]
      have hgn : (g : G ⧸ M) ∈ Subgroup.zpowers ((g : G ⧸ M) ^ n) := by
        rw [h]
        exact Subgroup.mem_top _
      exact mem_zpowers_pow_iff.mp hgn
  apply Nat.prime_of_coprime
  · refine Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨?_, hα⟩
    contrapose! h
    exact ⟨37, by simp [h]⟩
  · intro n hn hn0
    exact ((h n).resolve_left (Nat.not_dvd_of_pos_of_lt (Nat.pos_iff_ne_zero.mpr hn0) hn)).symm
