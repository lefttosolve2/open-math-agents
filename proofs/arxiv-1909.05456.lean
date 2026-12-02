import OMAStatements.S_arxiv_1909_05456
import Mathlib

namespace OMA.S_arxiv_1909_05456

private theorem w_main :
    ∀ (G Ω : Type) [Group G] [MulAction G Ω] [Fintype Ω] [DecidableEq Ω],
      MulAction.IsPretransitive G Ω →
      ∀ (P : Finpartition (Finset.univ : Finset Ω)),
        (∀ g : G, ∀ B ∈ P.parts, B.image (fun x => g • x) ∈ P.parts) →
        ∀ g : G,
          ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) / Fintype.card Ω ≤
            ((P.parts.filter (fun B => B.image (fun x => g • x) = B)).card : ℚ) /
              P.parts.card := by
  intro G Ω _ _ _ _ htrans P hinv g
  by_cases hΩ : IsEmpty Ω
  · simp
    positivity
  · rw [not_isEmpty_iff] at hΩ
    obtain ⟨x₀⟩ := hΩ
    let B₀ := P.part x₀
    have hB₀ : B₀ ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x₀)
    have hm_pos : 0 < B₀.card := Finset.card_pos.mpr ⟨x₀, P.mem_part (Finset.mem_univ x₀)⟩
    have hsame_card : ∀ B ∈ P.parts, B.card = B₀.card := by
      intro B hB
      obtain ⟨x, hxB⟩ := P.nonempty_of_mem_parts hB
      obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x₀ x
      have himg_mem : B₀.image (fun y => h • y) ∈ P.parts := hinv h B₀ hB₀
      have hx_img : x ∈ B₀.image (fun y => h • y) :=
        Finset.mem_image.mpr ⟨x₀, P.mem_part (Finset.mem_univ x₀), hh⟩
      have hBeq : B₀.image (fun y => h • y) = B := by
        by_contra hne
        have hdisj := P.supIndep.pairwiseDisjoint himg_mem hB hne
        exact Finset.disjoint_left.mp hdisj hx_img hxB
      rw [← hBeq, Finset.card_image_of_injective _ (MulAction.injective h)]
    have htotal : Fintype.card Ω = P.parts.card * B₀.card := by
      have hcard := P.sum_card_parts
      rw [Finset.card_univ] at hcard
      rw [← hcard]
      calc ∑ B ∈ P.parts, B.card = ∑ _B ∈ P.parts, B₀.card :=
            Finset.sum_congr rfl hsame_card
        _ = P.parts.card * B₀.card := by rw [Finset.sum_const, smul_eq_mul]
    have hPpos : 0 < P.parts.card := Finset.card_pos.mpr ⟨B₀, hB₀⟩
    let Fix := Finset.univ.filter (fun x : Ω => g • x = x)
    let FixB := P.parts.filter (fun B => B.image (fun x => g • x) = B)
    have hFix_sub : Fix ⊆ FixB.biUnion id := by
      intro x hx
      simp only [Fix, Finset.mem_filter, Finset.mem_univ, true_and] at hx
      rw [Finset.mem_biUnion]
      refine ⟨P.part x, ?_, P.mem_part (Finset.mem_univ x)⟩
      simp only [FixB, Finset.mem_filter]
      have hBx : P.part x ∈ P.parts := P.part_mem.mpr (Finset.mem_univ x)
      refine ⟨hBx, ?_⟩
      have himg : (P.part x).image (fun y => g • y) ∈ P.parts := hinv g (P.part x) hBx
      have hx_img : x ∈ (P.part x).image (fun y => g • y) :=
        Finset.mem_image.mpr ⟨x, P.mem_part (Finset.mem_univ x), hx⟩
      by_contra hne
      have hdisj := P.supIndep.pairwiseDisjoint himg hBx hne
      exact Finset.disjoint_left.mp hdisj hx_img (P.mem_part (Finset.mem_univ x))
    have hFix_le : Fix.card ≤ FixB.card * B₀.card := by
      calc Fix.card ≤ (FixB.biUnion id).card := Finset.card_le_card hFix_sub
        _ ≤ ∑ B ∈ FixB, B.card := Finset.card_biUnion_le
        _ = ∑ _B ∈ FixB, B₀.card :=
            Finset.sum_congr rfl fun B hB => hsame_card B (Finset.mem_filter.mp hB).1
        _ = FixB.card * B₀.card := by rw [Finset.sum_const, smul_eq_mul]
    show (Fix.card : ℚ) / (Fintype.card Ω : ℚ) ≤ (FixB.card : ℚ) / (P.parts.card : ℚ)
    rw [htotal]
    push_cast
    have hm_pos' : (0 : ℚ) < (B₀.card : ℚ) := Nat.cast_pos.mpr hm_pos
    have hPpos' : (0 : ℚ) < (P.parts.card : ℚ) := Nat.cast_pos.mpr hPpos
    have hle' : (Fix.card : ℚ) ≤ (FixB.card : ℚ) * (B₀.card : ℚ) := by exact_mod_cast hFix_le
    rw [div_le_div_iff₀ (mul_pos hPpos' hm_pos') hPpos']
    nlinarith

end OMA.S_arxiv_1909_05456

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := OMA.S_arxiv_1909_05456.w_main
