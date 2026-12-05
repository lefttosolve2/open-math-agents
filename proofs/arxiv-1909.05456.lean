import OMAStatements.S_arxiv_1909_05456
import Mathlib

open OMA.S_arxiv_1909_05456

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ htr P hinv g
  rcases isEmpty_or_nonempty Ω with hΩ | ⟨⟨x0⟩⟩
  · simp only [Fintype.card_eq_zero, Nat.cast_zero, div_zero]
    positivity
  -- all parts have the size of the part of x0
  set b := (P.part x0).card with hb
  have hx0 : P.part x0 ∈ P.parts := P.part_mem.2 (Finset.mem_univ x0)
  have hsize : ∀ B ∈ P.parts, B.card = b := by
    intro B hB
    obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hB
    obtain ⟨h, hh⟩ := MulAction.exists_smul_eq G x0 y
    have himg := hinv h _ hx0
    have hyimg : y ∈ (P.part x0).image (fun x => h • x) :=
      Finset.mem_image.2 ⟨x0, P.mem_part_self.2 (Finset.mem_univ x0), hh⟩
    have := P.eq_of_mem_parts himg hB hyimg hy
    rw [← this, Finset.card_image_of_injective _ (MulAction.injective h)]
  have hcardΩ : Fintype.card Ω = P.parts.card * b := by
    rw [← Finset.card_univ, ← P.sum_card_parts, Finset.sum_congr rfl hsize, Finset.sum_const,
      smul_eq_mul]
  -- fixed points lie in fixed parts
  set FP := P.parts.filter (fun B => B.image (fun x => g • x) = B)
  have hsub : Finset.univ.filter (fun x : Ω => g • x = x) ⊆ FP.biUnion id := by
    intro x hx
    rw [Finset.mem_filter] at hx
    have hxp : P.part x ∈ P.parts := P.part_mem.2 (Finset.mem_univ x)
    have hxx : x ∈ P.part x := P.mem_part_self.2 (Finset.mem_univ x)
    rw [Finset.mem_biUnion]
    refine ⟨P.part x, Finset.mem_filter.2 ⟨hxp, ?_⟩, hxx⟩
    have hxi : x ∈ (P.part x).image (fun y => g • y) := Finset.mem_image.2 ⟨x, hxx, hx.2⟩
    exact P.eq_of_mem_parts (hinv g _ hxp) hxp hxi hxx
  have hfix : (Finset.univ.filter (fun x : Ω => g • x = x)).card ≤ FP.card * b := by
    refine (Finset.card_le_card hsub).trans ((Finset.card_biUnion_le).trans ?_)
    rw [Finset.sum_congr rfl (fun B hB => (hsize B (Finset.mem_filter.1 hB).1 : (id B).card = b)),
      Finset.sum_const, smul_eq_mul]
  have hbpos : 0 < b := Finset.card_pos.2 ⟨x0, P.mem_part_self.2 (Finset.mem_univ x0)⟩
  have hPpos : 0 < P.parts.card := Finset.card_pos.2 ⟨_, hx0⟩
  rw [hcardΩ, div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ((Finset.univ.filter (fun x : Ω => g • x = x)).card : ℚ) ≤ FP.card * b := by
    exact_mod_cast hfix
  push_cast
  have : (0 : ℚ) ≤ P.parts.card := by positivity
  nlinarith
