import OMAStatements.S_mo_252461

namespace OMA.P_mo_252461

open OMA.S_mo_252461 Set

theorem solution : type_of% @OMA.S_mo_252461.main := by
  dsimp only
  let S : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1
  let T : Set (ℝ × ℝ) := Icc (-1) 1 ×ˢ Icc (-1) 1
  let f1 : ℝ × ℝ → ℝ × ℝ := fun p => (p.1, 4 * p.2 - p.1)
  let f2 : ℝ × ℝ → ℝ × ℝ := fun p => (3 * p.1 - 4 * p.2, p.1)
  let f3 : ℝ × ℝ → ℝ × ℝ := fun p => (-p.2, 4 * p.1 - 3 * p.2)
  let f4 : ℝ × ℝ → ℝ × ℝ := fun p => (p.2 - 4 * p.1, -p.2)
  let S1 : Set (ℝ × ℝ) := S ∩ {p | 2 * p.2 ≤ p.1}
  let S2 : Set (ℝ × ℝ) := S ∩ {p | p.2 ≤ p.1 ∧ p.1 ≤ 2 * p.2}
  let S3 : Set (ℝ × ℝ) := S ∩ {p | p.1 ≤ p.2 ∧ p.2 ≤ 2 * p.1}
  let S4 : Set (ℝ × ℝ) := S ∩ {p | 2 * p.1 ≤ p.2}
  have hS_closed : IsClosed S := isClosed_Icc.prod isClosed_Icc
  have hS1_closed : IsClosed S1 :=
    hS_closed.inter (isClosed_le (continuous_const.mul continuous_snd) continuous_fst)
  have hS2_closed : IsClosed S2 :=
    hS_closed.inter ((isClosed_le continuous_snd continuous_fst).inter
      (isClosed_le continuous_fst (continuous_const.mul continuous_snd)))
  have hS3_closed : IsClosed S3 :=
    hS_closed.inter ((isClosed_le continuous_fst continuous_snd).inter
      (isClosed_le continuous_snd (continuous_const.mul continuous_fst)))
  have hS4_closed : IsClosed S4 :=
    hS_closed.inter (isClosed_le (continuous_const.mul continuous_fst) continuous_snd)
  have heq1 : ∀ p ∈ S1, squarePower p = f1 p := by
    rintro ⟨x, y⟩ ⟨⟨⟨_, _⟩, ⟨hy0, _⟩⟩, hxy⟩
    change 0 ≤ y at hy0; change 2 * y ≤ x at hxy
    unfold squarePower f1
    simp only [if_pos (by linarith : y ≤ x), if_pos hxy]
  have heq2 : ∀ p ∈ S2, squarePower p = f2 p := by
    rintro ⟨x, y⟩ ⟨⟨⟨_, _⟩, ⟨_, _⟩⟩, h1, h2⟩
    change y ≤ x at h1; change x ≤ 2 * y at h2
    unfold squarePower f2
    dsimp only
    simp only [if_pos h1]
    split_ifs with h
    · ext <;> dsimp only <;> linarith
    · rfl
  have heq3 : ∀ p ∈ S3, squarePower p = f3 p := by
    rintro ⟨x, y⟩ ⟨⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩, h1, h2⟩
    change 0 ≤ x at hx0; change 0 ≤ y at hy0; change x ≤ y at h1; change y ≤ 2 * x at h2
    unfold squarePower f3
    dsimp only
    split_ifs with h h'
    · ext <;> dsimp only <;> linarith
    · ext <;> dsimp only <;> linarith
    · rfl
  have heq4 : ∀ p ∈ S4, squarePower p = f4 p := by
    rintro ⟨x, y⟩ ⟨⟨⟨hx0, _⟩, ⟨hy0, _⟩⟩, hxy⟩
    change 0 ≤ x at hx0; change 0 ≤ y at hy0; change 2 * x ≤ y at hxy
    unfold squarePower f4
    dsimp only
    split_ifs with h h'
    · ext <;> dsimp only <;> linarith
    · ext <;> dsimp only <;> linarith
    · ext <;> dsimp only <;> linarith
    · rfl
  have hcover : S = S1 ∪ S2 ∪ S3 ∪ S4 := by
    ext ⟨x, y⟩
    constructor
    · intro h
      by_cases h1 : y ≤ x
      · by_cases h2 : 2 * y ≤ x
        · exact Or.inl (Or.inl (Or.inl ⟨h, h2⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨h, h1, le_of_not_ge h2⟩))
      · by_cases h2 : y ≤ 2 * x
        · exact Or.inl (Or.inr ⟨h, le_of_not_ge h1, h2⟩)
        · exact Or.inr ⟨h, le_of_not_ge h2⟩
    · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
  have hf1_cont : Continuous f1 := by unfold f1; fun_prop
  have hf2_cont : Continuous f2 := by unfold f2; fun_prop
  have hf3_cont : Continuous f3 := by unfold f3; fun_prop
  have hf4_cont : Continuous f4 := by unfold f4; fun_prop
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- ContinuousOn squarePower S via closed preimages on S = S1 ∪ S2 ∪ S3 ∪ S4
    rw [continuousOn_iff_isClosed]
    intro F hF
    refine ⟨(S1 ∩ f1 ⁻¹' F) ∪ (S2 ∩ f2 ⁻¹' F) ∪ (S3 ∩ f3 ⁻¹' F) ∪ (S4 ∩ f4 ⁻¹' F), ?_, ?_⟩
    · exact (((hS1_closed.inter (hF.preimage hf1_cont)).union
        (hS2_closed.inter (hF.preimage hf2_cont))).union
        (hS3_closed.inter (hF.preimage hf3_cont))).union
        (hS4_closed.inter (hF.preimage hf4_cont))
    · ext p
      constructor
      · rintro ⟨hpF, hpS⟩
        have hmem : p ∈ S := hpS
        rw [hcover] at hmem
        refine ⟨?_, hpS⟩
        rcases hmem with ((h1 | h2) | h3) | h4
        · exact Or.inl (Or.inl (Or.inl ⟨h1, by rwa [Set.mem_preimage, ← heq1 p h1]⟩))
        · exact Or.inl (Or.inl (Or.inr ⟨h2, by rwa [Set.mem_preimage, ← heq2 p h2]⟩))
        · exact Or.inl (Or.inr ⟨h3, by rwa [Set.mem_preimage, ← heq3 p h3]⟩)
        · exact Or.inr ⟨h4, by rwa [Set.mem_preimage, ← heq4 p h4]⟩
      · rintro ⟨(((⟨h1, hF1⟩ | ⟨h2, hF2⟩) | ⟨h3, hF3⟩) | ⟨h4, hF4⟩), hpS⟩
        · exact ⟨by rwa [Set.mem_preimage, heq1 p h1], hpS⟩
        · exact ⟨by rwa [Set.mem_preimage, heq2 p h2], hpS⟩
        · exact ⟨by rwa [Set.mem_preimage, heq3 p h3], hpS⟩
        · exact ⟨by rwa [Set.mem_preimage, heq4 p h4], hpS⟩
  · -- squarePower '' S = T
    ext ⟨u, v⟩
    constructor
    · rintro ⟨⟨x, y⟩, ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩⟩, hEq⟩
      unfold squarePower at hEq
      dsimp only at hEq
      split_ifs at hEq with h1 h2 h3
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
      · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
    · rintro ⟨⟨hu0, hu1⟩, ⟨hv0, hv1⟩⟩
      by_cases h1 : |v| ≤ u
      · rw [abs_le] at h1
        refine ⟨(u, (u + v) / 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
        rw [heq1 _ ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by change 2 * ((u + v) / 4) ≤ u; linarith⟩]
        exact Prod.ext rfl (by dsimp only [f1]; ring)
      · by_cases h2 : |u| ≤ v
        · rw [abs_le] at h2
          refine ⟨(v, (3 * v - u) / 4), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
          rw [heq2 _ ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
            by change (3 * v - u) / 4 ≤ v ∧ v ≤ 2 * ((3 * v - u) / 4); constructor <;> linarith⟩]
          exact Prod.ext (by dsimp only [f2]; ring) rfl
        · by_cases h3 : |v| ≤ -u
          · rw [abs_le] at h3
            refine ⟨((v - 3 * u) / 4, -u), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            rw [heq3 _ ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩,
              by change (v - 3 * u) / 4 ≤ -u ∧ -u ≤ 2 * ((v - 3 * u) / 4); constructor <;> linarith⟩]
            ext <;> dsimp only [f3] <;> ring
          · have h4 : |u| ≤ -v := by
              rcases le_or_gt 0 u with hu | hu <;> rcases le_or_gt 0 v with hv | hv
              · rw [abs_of_nonneg hv] at h1; rw [abs_of_nonneg hu] at h2; exfalso; linarith
              · rw [abs_of_neg hv] at h1; rw [abs_of_nonneg hu]; linarith
              · rw [abs_of_nonneg hv] at h3; rw [abs_of_neg hu] at h2; exfalso; linarith
              · rw [abs_of_neg hv] at h3; rw [abs_of_neg hu]; linarith
            rw [abs_le] at h4
            refine ⟨((-v - u) / 4, -v), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
            rw [heq4 _ ⟨⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, by change 2 * ((-v - u) / 4) ≤ -v; linarith⟩]
            ext <;> dsimp only [f4] <;> ring
  · unfold squarePower; simp
  · intro t ⟨ht0, _⟩
    unfold squarePower
    dsimp only
    split_ifs <;> ext <;> dsimp only <;> linarith

end OMA.P_mo_252461

theorem OMA.solution : type_of% @OMA.S_mo_252461.main :=
  OMA.P_mo_252461.solution
