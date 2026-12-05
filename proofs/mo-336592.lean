import OMAStatements.S_mo_336592
import Mathlib

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B hA hB hAB hH
  -- the reversed factorization
  have hBA : ∀ g : G, ∃ b ∈ B, ∃ a ∈ A, b * a = g := by
    intro g
    obtain ⟨a, ha, b, hb, hab⟩ := hAB g⁻¹
    refine ⟨b⁻¹, B.inv_mem hb, a⁻¹, A.inv_mem ha, ?_⟩
    rw [← mul_inv_rev, hab, inv_inv]
  -- the normal cores of A and B are trivial
  have hcoreA : A.normalCore = ⊥ := by
    rcases (Subgroup.normalCore_normal A).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hA.1
      rw [eq_top_iff, ← h]
      exact Subgroup.normalCore_le A
  have hcoreB : B.normalCore = ⊥ := by
    rcases (Subgroup.normalCore_normal B).eq_bot_or_eq_top with h | h
    · exact h
    · exfalso
      apply hB.1
      rw [eq_top_iff, ← h]
      exact Subgroup.normalCore_le B
  -- if A normalizes the intersection then the intersection is trivial
  have key1 : A ≤ normalizer ((A ⊓ B : Subgroup G) : Set G) → A ⊓ B = ⊥ := by
    intro hAN
    rw [eq_bot_iff, ← hcoreB]
    intro x hx
    change ∀ c : G, c * x * c⁻¹ ∈ B
    intro c
    obtain ⟨b, hb, a, ha, rfl⟩ := hBA c
    have h1 : a * x * a⁻¹ ∈ A ⊓ B := (mem_normalizer_iff.mp (hAN ha) x).mp hx
    have h2 : b * a * x * (b * a)⁻¹ = b * (a * x * a⁻¹) * b⁻¹ := by group
    rw [h2]
    exact B.mul_mem (B.mul_mem hb h1.2) (B.inv_mem hb)
  have key2 : B ≤ normalizer ((A ⊓ B : Subgroup G) : Set G) → A ⊓ B = ⊥ := by
    intro hBN
    rw [eq_bot_iff, ← hcoreA]
    intro x hx
    change ∀ c : G, c * x * c⁻¹ ∈ A
    intro c
    obtain ⟨a, ha, b, hb, rfl⟩ := hAB c
    have h1 : b * x * b⁻¹ ∈ A ⊓ B := (mem_normalizer_iff.mp (hBN hb) x).mp hx
    have h2 : a * b * x * (a * b)⁻¹ = a * (b * x * b⁻¹) * a⁻¹ := by group
    rw [h2]
    exact A.mul_mem (A.mul_mem ha h1.1) (A.inv_mem ha)
  -- the intersection is not trivial
  have hD : A ⊓ B ≠ ⊥ := by
    intro hD
    have hAbot : A ≠ ⊥ := by
      intro h
      apply hB.1
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
      rw [h, Subgroup.mem_bot] at ha
      rw [ha, one_mul]
      exact hb
    have hBbot : B ≠ ⊥ := by
      intro h
      apply hA.1
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
      rw [h, Subgroup.mem_bot] at hb
      rw [hb, mul_one]
      exact ha
    obtain ⟨a, ha, ha1⟩ : ∃ a ∈ A, a ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hAbot ((Subgroup.eq_bot_iff_forall A).mpr hcon)
    obtain ⟨b, hb, hb1⟩ : ∃ b ∈ B, b ≠ 1 := by
      by_contra hcon
      push Not at hcon
      exact hBbot ((Subgroup.eq_bot_iff_forall B).mpr hcon)
    have hbA : b ∉ A := by
      intro hbA
      have : b ∈ A ⊓ B := ⟨hbA, hb⟩
      rw [hD, Subgroup.mem_bot] at this
      exact hb1 this
    have haB : a ∉ B := by
      intro haB
      have : a ∈ A ⊓ B := ⟨ha, haB⟩
      rw [hD, Subgroup.mem_bot] at this
      exact ha1 this
    have hxA : a * b ∉ A := fun h => hbA ((A.mul_mem_cancel_left ha).mp h)
    have hxB : a * b ∉ B := fun h => haB ((B.mul_mem_cancel_right hb).mp h)
    have hZtop : Subgroup.zpowers (a * b) = ⊤ := by
      by_contra hne
      have hlt : Subgroup.zpowers (a * b) < ⊤ := lt_top_iff_ne_top.mpr hne
      have hbot : A ⊓ B < Subgroup.zpowers (a * b) := by
        rw [hD, bot_lt_iff_ne_bot]
        intro h0
        have : a * b ∈ Subgroup.zpowers (a * b) := Subgroup.mem_zpowers _
        rw [h0, Subgroup.mem_bot] at this
        apply hxA
        rw [this]
        exact A.one_mem
      rcases hH _ hbot hlt with h | h
      · exact hxA (h ▸ Subgroup.mem_zpowers (a * b))
      · exact hxB (h ▸ Subgroup.mem_zpowers (a * b))
    have hAn : A.Normal := by
      constructor
      intro n hn g
      have hg : g ∈ Subgroup.zpowers (a * b) := by rw [hZtop]; exact Subgroup.mem_top g
      have hn' : n ∈ Subgroup.zpowers (a * b) := by rw [hZtop]; exact Subgroup.mem_top n
      obtain ⟨i, rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
      obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp hn'
      rw [(Commute.zpow_zpow_self (a * b) i j).eq, mul_inv_cancel_right]
      exact hn
    rcases hAn.eq_bot_or_eq_top with h | h
    · exact hAbot h
    · exact hA.1 h
  have hN : normalizer ((A ⊓ B : Subgroup G) : Set G) = A ⊓ B := by
    by_contra hne
    have hlt : A ⊓ B < normalizer ((A ⊓ B : Subgroup G) : Set G) :=
      lt_of_le_of_ne le_normalizer (Ne.symm hne)
    by_cases htop : normalizer ((A ⊓ B : Subgroup G) : Set G) = ⊤
    · exact hD (key1 (by rw [htop]; exact le_top))
    · rcases hH _ hlt (lt_top_iff_ne_top.mpr htop) with h | h
      · exact hD (key1 (by rw [h]))
      · exact hD (key2 (by rw [h]))
  refine ⟨hN, ?_⟩
  intro p hp hpg
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.mp hpg
  have hG0 : Nat.card G ≠ 0 := Nat.card_pos.ne'
  have h1 : n ≤ (Nat.card G).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hG0, ← hn]
    exact Subgroup.card_subgroup_dvd_card _
  have h2 : ¬ n + 1 ≤ (Nat.card G).factorization p := by
    rw [← hp.pow_dvd_iff_le_factorization hG0]
    intro hdvd
    have h3 : p ∣ (A ⊓ B).relIndex (normalizer ((A ⊓ B : Subgroup G) : Set G)) :=
      Sylow.prime_dvd_card_quotient_normalizer hdvd hn
    rw [hN, Subgroup.relIndex_self] at h3
    exact hp.not_dvd_one h3
  have h4 : Nat.card (A ⊓ B : Subgroup G) = p ^ (Nat.card G).factorization p := by
    rw [hn]
    congr 1
    omega
  exact ⟨Sylow.ofCard (A ⊓ B) h4, Sylow.coe_ofCard _ h4⟩
