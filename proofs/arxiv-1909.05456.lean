import OMAStatements.S_arxiv_1909_05456

open Finset

theorem OMA.solution : type_of% @OMA.S_arxiv_1909_05456.main := by
  intro G Ω _ _ _ _ htrans P hstable g
  classical
  letI : MulAction.IsPretransitive G Ω := htrans
  let A := (univ : Finset Ω).filter (fun x => g • x = x)
  let B := P.parts.filter (fun C => C.image (fun x => g • x) = C)
  by_cases hP : P.parts.Nonempty
  · have hPpos : (0 : ℚ) < P.parts.card := by exact_mod_cast hP.card_pos
    obtain ⟨C, hC⟩ := hP
    have hcards (D : Finset Ω) (hD : D ∈ P.parts) : D.card = C.card := by
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hC
      obtain ⟨y, hy⟩ := P.nonempty_of_mem_parts hD
      obtain ⟨k, hk⟩ := MulAction.exists_smul_eq G x y
      have hy' : y ∈ C.image (fun z => k • z) := mem_image.mpr ⟨x, hx, hk⟩
      rw [← P.eq_of_mem_parts (hstable k C hC) hD hy' hy]
      exact card_image_of_injective C (MulAction.injective k)
    have htot : Fintype.card Ω = P.parts.card * C.card := by
      calc
        Fintype.card Ω = ∑ D ∈ P.parts, D.card := by simpa using P.sum_card_parts.symm
        _ = ∑ _ ∈ P.parts, C.card := sum_congr rfl hcards
        _ = _ := by simp
    have hsub : A ⊆ B.biUnion id := by
      intro z hz
      have hz' : g • z = z := (mem_filter.mp hz).2
      have hm : z ∈ P.parts.biUnion id := by rw [P.biUnion_parts]; exact mem_univ _
      obtain ⟨D, hD, hD'⟩ := mem_biUnion.mp hm
      have hzD : z ∈ D.image (fun x => g • x) := mem_image.mpr ⟨z, hD', hz'⟩
      have hfix : D.image (fun x => g • x) = D :=
        P.eq_of_mem_parts (hstable g D hD) hD hzD hD'
      exact mem_biUnion.mpr ⟨D, mem_filter.mpr ⟨hD, hfix⟩, hD'⟩
    have hbound : A.card ≤ B.card * C.card := by
      apply (card_le_card hsub).trans
      have hsum : ∑ D ∈ B, D.card = B.card * C.card := by
        calc
          _ = ∑ _ ∈ B, C.card := sum_congr rfl fun D hD => hcards D (mem_filter.mp hD).1
          _ = _ := by simp
      simpa [hsum] using (Finset.card_biUnion_le (s := B) (t := id))
    have hCpos : (0 : ℚ) < C.card := by exact_mod_cast (P.nonempty_of_mem_parts hC).card_pos
    have hboundQ : (A.card : ℚ) ≤ (B.card : ℚ) * (C.card : ℚ) := by exact_mod_cast hbound
    change (A.card : ℚ) / (Fintype.card Ω : ℚ) ≤ (B.card : ℚ) / (P.parts.card : ℚ)
    rw [htot, Nat.cast_mul]
    exact (div_le_div_iff₀ (mul_pos hPpos hCpos) hPpos).2
      (by simpa [mul_assoc, mul_left_comm, mul_comm] using
        mul_le_mul_of_nonneg_right hboundQ hPpos.le)
  · have hnil : P.parts = ∅ := not_nonempty_iff_eq_empty.mp hP
    have hzero : Fintype.card Ω = 0 := by simpa [hnil] using P.sum_card_parts.symm
    simp [hzero, hnil]
