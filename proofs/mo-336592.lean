import OMAStatements.S_mo_336592
import Mathlib

open Subgroup

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B hA hB hfac hint
  have hAne : A ≠ ⊤ := hA.1
  have hBne : B ≠ ⊤ := hB.1
  -- a cyclic simple group admits no such factorization
  have hnocyc : ∀ g : G, zpowers g ≠ ⊤ := by
    intro g hg
    have hcomm : ∀ x y : G, x * y = y * x := by
      intro x y
      have hx : x ∈ zpowers g := hg ▸ mem_top x
      have hy : y ∈ zpowers g := hg ▸ mem_top y
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hx
      obtain ⟨n, rfl⟩ := mem_zpowers_iff.1 hy
      exact (Commute.zpow_zpow_self g m n)
    have hnorm : ∀ H : Subgroup G, H.Normal := fun H =>
      ⟨fun n hn x => by rw [hcomm x n, mul_inv_cancel_right]; exact hn⟩
    have hA0 : A = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal A (hnorm A)).resolve_right hAne
    have hB0 : B = ⊥ := (IsSimpleGroup.eq_bot_or_eq_top_of_normal B (hnorm B)).resolve_right hBne
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨a, ha, b, hb, hab⟩ := hfac x
    rw [hA0, mem_bot] at ha
    rw [hB0, mem_bot] at hb
    apply hx
    rw [← hab, ha, hb, mul_one]
  have hDbot : A ⊓ B ≠ ⊥ := by
    intro h0
    have key : ∀ g : G, g ∈ A ∨ g ∈ B := by
      intro g
      by_cases hg : g = 1
      · left; rw [hg]; exact one_mem _
      have h1 : A ⊓ B < zpowers g := by
        rw [h0, bot_lt_iff_ne_bot]
        intro h
        exact hg (zpowers_eq_bot.1 h)
      rcases hint _ h1 (lt_top_iff_ne_top.2 (hnocyc g)) with h | h
      · left; rw [← h]; exact mem_zpowers g
      · right; rw [← h]; exact mem_zpowers g
    obtain ⟨a, ha⟩ : ∃ a, a ∉ A := by
      by_contra h
      push Not at h
      exact hAne (eq_top_iff.2 fun x _ => h x)
    obtain ⟨b, hb⟩ : ∃ b, b ∉ B := by
      by_contra h
      push Not at h
      exact hBne (eq_top_iff.2 fun x _ => h x)
    have haB : a ∈ B := (key a).resolve_left ha
    have hbA : b ∈ A := (key b).resolve_right hb
    rcases key (a * b) with h | h
    · apply ha
      have := A.mul_mem h (A.inv_mem hbA)
      simpa using this
    · apply hb
      have := B.mul_mem (B.inv_mem haB) h
      simpa using this
  have hDA : A ⊓ B ≤ A := inf_le_left
  have hDB : A ⊓ B ≤ B := inf_le_right
  -- the normalizer is self
  have hN : normalizer (A ⊓ B : Subgroup G) = A ⊓ B := by
    set D := A ⊓ B with hD
    have hle : D ≤ normalizer (D : Set G) := le_normalizer
    by_contra hne
    have hlt : D < normalizer (D : Set G) := lt_of_le_of_ne hle (Ne.symm hne)
    by_cases htop : normalizer (D : Set G) = ⊤
    · have hDn : D.Normal := normalizer_eq_top_iff.1 htop
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal D hDn with h | h
      · exact hDbot h
      · exact hAne (eq_top_iff.2 (h ▸ hDA))
    rcases hint _ hlt (lt_top_iff_ne_top.2 htop) with hNA | hNB
    · -- D ≤ core of B
      have hcore : D ≤ B.normalCore := by
        intro d hd g
        obtain ⟨a, ha, b, hb, hab⟩ := hfac g⁻¹
        have hg : g = b⁻¹ * a⁻¹ := by
          rw [← mul_inv_rev, hab, inv_inv]
        have ha' : a⁻¹ ∈ normalizer (D : Set G) := by
          rw [hNA]; exact A.inv_mem ha
        have h1 : a⁻¹ * d * a⁻¹⁻¹ ∈ D := (mem_normalizer_iff.1 ha' d).1 hd
        have h2 : a⁻¹ * d * a⁻¹⁻¹ ∈ B := hDB h1
        have h3 := B.mul_mem (B.mul_mem (B.inv_mem hb) h2) hb
        rw [hg]
        convert h3 using 1
        group
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (normalCore_normal B) with h | h
      · exact hDbot (le_bot_iff.1 (h ▸ hcore))
      · exact hBne (eq_top_iff.2 (h ▸ normalCore_le B))
    · have hcore : D ≤ A.normalCore := by
        intro d hd g
        obtain ⟨a, ha, b, hb, hab⟩ := hfac g
        have hb' : b ∈ normalizer (D : Set G) := by rw [hNB]; exact hb
        have h1 : b * d * b⁻¹ ∈ D := (mem_normalizer_iff.1 hb' d).1 hd
        have h2 : b * d * b⁻¹ ∈ A := hDA h1
        have h3 := A.mul_mem (A.mul_mem ha h2) (A.inv_mem ha)
        rw [← hab]
        convert h3 using 1
        group
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (normalCore_normal A) with h | h
      · exact hDbot (le_bot_iff.1 (h ▸ hcore))
      · exact hAne (eq_top_iff.2 (h ▸ normalCore_le A))
  refine ⟨hN, ?_⟩
  intro p hp hpg
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := hpg.exists_le_sylow
  refine ⟨P, ?_⟩
  have hPnil : Group.IsNilpotent (P : Subgroup G) := P.2.isNilpotent
  have hnc := Group.normalizerCondition_of_isNilpotent (G := (P : Subgroup G))
  rw [normalizerCondition_iff_only_full_group_self_normalizing] at hnc
  have hself : normalizer ((A ⊓ B).subgroupOf (P : Subgroup G)) = (A ⊓ B).subgroupOf P := by
    rw [← subgroupOf_normalizer_eq hP, hN]
  have htop := hnc _ hself
  rw [subgroupOf_eq_top] at htop
  exact le_antisymm htop hP
