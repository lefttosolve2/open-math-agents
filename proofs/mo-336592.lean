import OMAStatements.S_mo_336592
import Mathlib

theorem OMA.aux336592 {G : Type} [Group G] [IsSimpleGroup G] (D X Y : Subgroup G)
    (hDX : D ≤ X) (hX : X ≠ ⊤) (hY : Y ≤ Subgroup.normalizer (D : Set G))
    (hfac : ∀ c : G, ∃ x ∈ X, ∃ y ∈ Y, c = x * y) : D = ⊥ := by
  have hle : Subgroup.normalClosure (D : Set G) ≤ X := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro z hz
    rw [Group.mem_conjugatesOfSet_iff] at hz
    obtain ⟨d, hd, hc⟩ := hz
    rw [isConj_iff] at hc
    obtain ⟨c, rfl⟩ := hc
    obtain ⟨x, hx, y, hy, rfl⟩ := hfac c
    have h1 : y * d * y⁻¹ ∈ D := ((Subgroup.mem_normalizer_iff.mp (hY hy)) d).mp hd
    have h2 : x * (y * d * y⁻¹) * x⁻¹ ∈ X :=
      X.mul_mem (X.mul_mem hx (hDX h1)) (X.inv_mem hx)
    simpa [mul_assoc, mul_inv_rev] using h2
  rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ (Subgroup.normalClosure_normal (s := (D : Set G))) with h | h
  · rw [eq_bot_iff]
    intro d hd
    have := Subgroup.subset_normalClosure (s := (D : Set G)) hd
    rw [h] at this
    exact this
  · exact absurd (top_le_iff.mp (h ▸ hle)) hX

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ _ A B hA hB hAB hint
  have hAtop : A ≠ ⊤ := hA.1
  have hBtop : B ≠ ⊤ := hB.1
  have exA : ∃ a ∈ A, a ∉ B := by
    by_contra hcon
    push Not at hcon
    have hle : A ≤ B := fun a ha => hcon a ha
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hBtop (hA.2 B hlt ▸ rfl)
    · apply hAtop
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
      exact A.mul_mem ha (heq ▸ hb)
  have exB : ∃ b ∈ B, b ∉ A := by
    by_contra hcon
    push Not at hcon
    have hle : B ≤ A := fun b hb => hcon b hb
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact hAtop (hB.2 A hlt ▸ rfl)
    · apply hBtop
      rw [eq_top_iff]
      intro g _
      obtain ⟨a, ha, b, hb, rfl⟩ := hAB g
      exact B.mul_mem (heq ▸ ha) hb
  obtain ⟨a, haA, haB⟩ := exA
  obtain ⟨b, hbB, hbA⟩ := exB
  have hDne : A ⊓ B ≠ ⊥ := by
    intro hD
    have hgA : a * b ∉ A := by
      intro h
      apply hbA
      have := A.mul_mem (A.inv_mem haA) h
      simpa using this
    have hgB : a * b ∉ B := by
      intro h
      apply haB
      have := B.mul_mem h (B.inv_mem hbB)
      simpa using this
    by_cases hz : Subgroup.zpowers (a * b) = ⊤
    · have hcomm : ∀ x y : G, x * y = y * x := by
        intro x y
        have hx : x ∈ Subgroup.zpowers (a * b) := hz ▸ Subgroup.mem_top x
        have hy : y ∈ Subgroup.zpowers (a * b) := hz ▸ Subgroup.mem_top y
        obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hx
        obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp hy
        rw [← zpow_add, ← zpow_add, add_comm]
      have hAn : A.Normal := ⟨fun n hn g => by rw [hcomm g n, mul_assoc, mul_inv_cancel, mul_one]; exact hn⟩
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal A hAn with h | h
      · rw [h] at haA
        rw [Subgroup.mem_bot] at haA
        exact haB (haA ▸ B.one_mem)
      · exact hAtop h
    · have hlt : A ⊓ B < Subgroup.zpowers (a * b) := by
        rw [hD, bot_lt_iff_ne_bot]
        intro h
        have : a * b ∈ Subgroup.zpowers (a * b) := Subgroup.mem_zpowers _
        rw [h, Subgroup.mem_bot] at this
        exact hgA (this ▸ A.one_mem)
      rcases hint _ hlt (lt_top_iff_ne_top.mpr hz) with h | h
      · exact hgA (h ▸ Subgroup.mem_zpowers _)
      · exact hgB (h ▸ Subgroup.mem_zpowers _)
  have hnorm : Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) = A ⊓ B := by
    set N := Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) with hN
    have hDN : A ⊓ B ≤ N := Subgroup.le_normalizer
    have hNtop : N ≠ ⊤ := by
      intro h
      rw [hN, Subgroup.normalizer_eq_top_iff] at h
      rcases IsSimpleGroup.eq_bot_or_eq_top_of_normal _ h with h' | h'
      · exact hDne h'
      · exact hAtop (top_le_iff.mp (h' ▸ inf_le_left))
    by_contra hne
    have hlt : A ⊓ B < N := lt_of_le_of_ne hDN (Ne.symm hne)
    rcases hint N hlt (lt_top_iff_ne_top.mpr hNtop) with h | h
    · apply hDne
      refine OMA.aux336592 (A ⊓ B) B A inf_le_right hBtop (le_of_eq h.symm) ?_
      intro c
      obtain ⟨x, hx, y, hy, hxy⟩ := hAB c⁻¹
      refine ⟨y⁻¹, B.inv_mem hy, x⁻¹, A.inv_mem hx, ?_⟩
      rw [← mul_inv_rev, hxy, inv_inv]
    · apply hDne
      refine OMA.aux336592 (A ⊓ B) A B inf_le_left hAtop (le_of_eq h.symm) ?_
      intro c
      obtain ⟨x, hx, y, hy, hxy⟩ := hAB c
      exact ⟨x, hx, y, hy, hxy.symm⟩
  refine ⟨hnorm, ?_⟩
  intro p hp hDp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hP⟩ := hDp.exists_le_sylow
  refine ⟨P, le_antisymm ?_ hP⟩
  by_contra hPD
  have : Group.IsNilpotent (P : Subgroup G) := P.isPGroup'.isNilpotent
  have hNC := Group.normalizerCondition_of_isNilpotent (G := (P : Subgroup G))
  set D' := (A ⊓ B).subgroupOf (P : Subgroup G) with hD'
  have hD'top : D' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro h
    apply hPD
    intro x hx
    have : (⟨x, hx⟩ : (P : Subgroup G)) ∈ D' := h ▸ Subgroup.mem_top _
    exact this
  obtain ⟨x, hxN, hxD⟩ := SetLike.exists_of_lt (hNC D' hD'top)
  have hxG : (x : G) ∈ Subgroup.normalizer ((A ⊓ B : Subgroup G) : Set G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro h
    have hx := Subgroup.mem_normalizer_iff.mp hxN
    constructor
    · intro hh
      have hhP : h ∈ (P : Subgroup G) := hP hh
      have := (hx ⟨h, hhP⟩).mp hh
      exact this
    · intro hh
      have hhP' : (x : G) * h * (x : G)⁻¹ ∈ (P : Subgroup G) := hP hh
      have hhP : h ∈ (P : Subgroup G) := by
        have := (P : Subgroup G).mul_mem ((P : Subgroup G).mul_mem
          ((P : Subgroup G).inv_mem x.2) hhP') x.2
        simpa [mul_assoc] using this
      exact (hx ⟨h, hhP⟩).mpr hh
  rw [hnorm] at hxG
  exact hxD hxG
