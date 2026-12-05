import OMAStatements.S_arxiv_1909_05456
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ htrans P hP g
  have hcard : ∀ B ∈ P.parts, ∀ B' ∈ P.parts, B.card = B'.card := by
    intro B hB B' hB'
    obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB'
    obtain ⟨h, hh⟩ := htrans.exists_smul_eq x y
    have h1 : B.image (fun x => h • x) = B' :=
      P.eq_of_mem_parts (hP h B hB) hB' (Finset.mem_image.mpr ⟨x, hx, hh⟩) hy
    rw [← h1, Finset.card_image_of_injective _ (MulAction.injective h)]
  set F := Finset.univ.filter (fun x : Ω => g • x = x) with hFdef
  set FB := P.parts.filter (fun B => B.image (fun x => g • x) = B) with hFBdef
  rcases Finset.eq_empty_or_nonempty P.parts with hemp | ⟨B0, hB0⟩
  · have hΩ : Fintype.card Ω = 0 := by
      have h := P.sum_card_parts
      rw [hemp, Finset.sum_empty] at h
      rw [← Finset.card_univ]
      exact h.symm
    rw [hΩ, Nat.cast_zero, div_zero]
    positivity
  · have hbpos : 0 < B0.card := Finset.card_pos.mpr (P.nonempty_of_mem_parts hB0)
    have hΩ : Fintype.card Ω = P.parts.card * B0.card := by
      rw [← Finset.card_univ, ← P.sum_card_parts,
        Finset.sum_const_nat (fun B hB => hcard B hB B0 hB0)]
    have hF : F.card ≤ FB.card * B0.card := by
      have hsub : F ⊆ FB.biUnion id := by
        intro x hx
        rw [hFdef, Finset.mem_filter] at hx
        obtain ⟨B, hB, hxB⟩ := P.exists_mem (Finset.mem_univ x)
        rw [Finset.mem_biUnion]
        refine ⟨B, Finset.mem_filter.mpr ⟨hB, ?_⟩, hxB⟩
        exact P.eq_of_mem_parts (hP g B hB) hB (Finset.mem_image.mpr ⟨x, hxB, hx.2⟩) hxB
      calc F.card ≤ (FB.biUnion id).card := Finset.card_le_card hsub
        _ ≤ ∑ B ∈ FB, (id B).card := Finset.card_biUnion_le
        _ = FB.card * B0.card :=
          Finset.sum_const_nat (fun B hB => hcard B (Finset.mem_filter.mp hB).1 B0 hB0)
    have hnp : 0 < P.parts.card := Finset.card_pos.mpr ⟨B0, hB0⟩
    have hF' : (F.card : ℚ) ≤ (FB.card : ℚ) * (B0.card : ℚ) := by exact_mod_cast hF
    have hnp' : (0 : ℚ) < (P.parts.card : ℚ) := by exact_mod_cast hnp
    have hb' : (0 : ℚ) < (B0.card : ℚ) := by exact_mod_cast hbpos
    rw [hΩ, Nat.cast_mul, div_le_div_iff₀ (mul_pos hnp' hb') hnp']
    nlinarith [mul_le_mul_of_nonneg_right hF' hnp'.le]
