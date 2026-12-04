import OMAStatements.S_arxiv_1909_05456

-- Credit: @Oceanswave

/-!
Because `G` acts transitively on `Ω` and preserves the partition `P`, every block `B ∈ P.parts`
is a `G`-translate of a fixed block `B₀`, so all blocks share the same positive cardinality
`b = B₀.card` and `Fintype.card Ω = P.parts.card * b`. Every fixed point of `g` lies in a block
fixed by `g`, giving `|Fix_Ω(g)| ≤ |Fix_P(g)| * b`, and dividing by `P.parts.card * b` yields
the fixed-point ratio inequality.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ hTrans P hInv g
  by_cases hΩ : (Finset.univ : Finset Ω).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hΩ
    obtain ⟨B₀, hB₀, hx₀B₀⟩ := P.exists_mem hx₀
    have hcard : ∀ B ∈ P.parts, B.card = B₀.card := by
      intro B hB
      obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
      obtain ⟨h, hh⟩ := hTrans.exists_smul_eq x₀ x
      have hImgMem : B₀.image (fun y => h • y) ∈ P.parts := hInv h B₀ hB₀
      have hxImg : x ∈ B₀.image (fun y => h • y) :=
        Finset.mem_image.mpr ⟨x₀, hx₀B₀, hh⟩
      have hEq : B = B₀.image (fun y => h • y) :=
        P.eq_of_mem_parts hB hImgMem hxB hxImg
      rw [hEq]
      refine Finset.card_image_of_injective B₀ fun y₁ y₂ hy => ?_
      have := congrArg (fun z : Ω => h⁻¹ • z) hy
      simpa only [inv_smul_smul] using this
    have hΩcard : Fintype.card Ω = P.parts.card * B₀.card := by
      rw [← Finset.card_univ, ← P.sum_card_parts]
      exact Finset.sum_const_nat hcard
    have hbpos : 0 < B₀.card := (P.nonempty_of_mem_parts hB₀).card_pos
    have hsub : Finset.univ.filter (fun x : Ω => g • x = x) ⊆
        (P.parts.filter (fun B => B.image (fun x => g • x) = B)).biUnion id := by
      intro x hx
      have hgx : g • x = x := (Finset.mem_filter.mp hx).2
      obtain ⟨B, hB, hxB⟩ := P.exists_mem (Finset.mem_univ x)
      have hImgMem : B.image (fun y => g • y) ∈ P.parts := hInv g B hB
      have hxImg : x ∈ B.image (fun y => g • y) :=
        Finset.mem_image.mpr ⟨x, hxB, hgx⟩
      have hFixB : B.image (fun y => g • y) = B :=
        P.eq_of_mem_parts hImgMem hB hxImg hxB
      exact Finset.mem_biUnion.mpr ⟨B, Finset.mem_filter.mpr ⟨hB, hFixB⟩, hxB⟩
    have hfix : (Finset.univ.filter (fun x : Ω => g • x = x)).card ≤
        (P.parts.filter (fun B => B.image (fun x => g • x) = B)).card * B₀.card := by
      calc (Finset.univ.filter (fun x : Ω => g • x = x)).card
          ≤ ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).biUnion id).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ B ∈ P.parts.filter (fun B => B.image (fun x => g • x) = B), B.card :=
            Finset.card_biUnion_le
        _ = (P.parts.filter (fun B => B.image (fun x => g • x) = B)).card * B₀.card :=
            Finset.sum_const_nat fun B hB => hcard B (Finset.mem_filter.mp hB).1
    have hfixQ : ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) ≤
        ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) * (B₀.card : ℚ) := by
      exact_mod_cast hfix
    rw [hΩcard, Nat.cast_mul]
    calc ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) /
            ((P.parts.card : ℚ) * (B₀.card : ℚ))
        ≤ ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) * (B₀.card : ℚ) /
            ((P.parts.card : ℚ) * (B₀.card : ℚ)) :=
          div_le_div_of_nonneg_right hfixQ (by positivity)
      _ = ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) /
            (P.parts.card : ℚ) :=
          mul_div_mul_right _ _ (Nat.cast_ne_zero.mpr hbpos.ne')
  · rw [Finset.not_nonempty_iff_eq_empty] at hΩ
    have hcard0 : Fintype.card Ω = 0 := by
      rw [← Finset.card_univ, hΩ, Finset.card_empty]
    rw [hcard0, Nat.cast_zero, div_zero]
    exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
