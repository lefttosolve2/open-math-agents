import OMAStatements.S_arxiv_2309_09918
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u hyp
  have hw1 : 1 ≤ w := by rcases hyp with ⟨rfl, -, -⟩ | ⟨hw, -, -⟩ <;> omega
  have hw2 : u ≠ -1 → 2 ≤ w := by
    intro h
    rcases hyp with ⟨-, hu, -⟩ | ⟨hw, -, -⟩
    · exact absurd hu h
    · exact hw
  have hu1 : u = -1 → w = 1 := by
    intro h
    rcases hyp with ⟨hw, -, -⟩ | ⟨-, hu, -⟩
    · exact hw
    · subst h; norm_num at hu
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- case 1
    intro hv hu
    refine ⟨rfl, ?_⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl <;> omega
  · -- case 2: v = 1, u ≤ -2
    rintro rfl hu
    have hu' : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h2 : 2 * (u : ℚ) + 1 ≠ 0 := by intro h; linarith
      have h3 : -(2 * (u : ℚ)) - 1 ≠ 0 := by intro h; linarith
      have h4 : (1 : ℚ) + 2 * (u : ℚ) ≠ 0 := by intro h; linarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · -- case 3: v ≥ 2, u = -1
    rintro hv rfl
    have hw : w = 1 := hu1 rfl
    subst hw
    have hv' : (2 : ℚ) ≤ v := by exact_mod_cast hv
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (v : ℚ) * 2 - 1 ≠ 0 := by intro h; linarith
      have h2 : 2 * (v : ℚ) - 1 ≠ 0 := by intro h; linarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · -- case 4: v ≥ 2, u ≤ -2
    intro hv hu
    have hv' : (2 : ℚ) ≤ v := by exact_mod_cast hv
    have hu' : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h3 : -(2 * (u : ℚ)) - 1 ≠ 0 := by intro h; linarith
      have h7 : 2 * (v : ℚ) * u + 1 ≠ 0 := by intro h; nlinarith
      have h8 : ((v : ℚ) - 1) * (-(2 * u) - 1 + 1) + (-(2 * u) - 1) ≠ 0 := by intro h; nlinarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · -- case 5: v = -1, u ≥ 2
    rintro rfl hu
    have hw := hw2 (by omega)
    have hu' : (2 : ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h4 : (u : ℚ) - 1 ≠ 0 := by intro h; linarith
      have h6 : -(2 * (u : ℚ)) + 1 ≠ 0 := by intro h; linarith
      have h7 : 2 * ((u : ℚ) - 1) + 1 ≠ 0 := by intro h; linarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · -- case 6: v = -2, u ≥ 2
    rintro rfl hu
    have hw := hw2 (by omega)
    have hu' : (2 : ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h2 : 2 * (u : ℚ) - 1 ≠ 0 := by intro h; linarith
      have h6 : -(2 ^ 2 * (u : ℚ)) + 1 ≠ 0 := by intro h; linarith
      have h7 : 2 * (2 * (u : ℚ) - 1) + 1 ≠ 0 := by intro h; linarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl <;> omega
  · -- case 7: v ≤ -3, u ≥ 2
    intro hv hu
    have hw := hw2 (by omega)
    have hv' : (v : ℚ) ≤ -3 := by exact_mod_cast hv
    have hu' : (2 : ℚ) ≤ u := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h2 : 2 * (u : ℚ) - 1 ≠ 0 := by intro h; linarith
      have h3 : 2 * (v : ℚ) * u + 1 ≠ 0 := by intro h; nlinarith
      have h4 : 2 * (u : ℚ) - 1 + 1 ≠ 0 := by intro h; linarith
      have h5 : (-(v : ℚ) - 2) * (2 * u - 1 + 1) + (2 * u - 1) ≠ 0 := by intro h; nlinarith
      have h6 : (-(v : ℚ) - 2) * (2 * u - 1 + 1) + (2 * u - 1) + (2 * u - 1 + 1) ≠ 0 := by
        intro h; nlinarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> omega
  · -- case 8: v = -1, u ≤ -2
    rintro rfl hu
    have hw := hw2 (by omega)
    have hu' : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h6 : -(2 * (u : ℚ)) + 1 ≠ 0 := by intro h; linarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  · -- case 9: v ≤ -2, u = -1
    rintro hv rfl
    have hw : w = 1 := hu1 rfl
    subst hw
    have hv' : (v : ℚ) ≤ -2 := by exact_mod_cast hv
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (v : ℚ) * 2 - 1 ≠ 0 := by intro h; linarith
      have h2 : 2 * (v : ℚ) + -1 ≠ 0 := by intro h; linarith
      have h3 : 2 * (-(v : ℚ) - 1) + 1 ≠ 0 := by intro h; linarith
      have h4 : 2 * (-(v : ℚ) - 1) + 1 + 2 ≠ 0 := by intro h; linarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
  · -- case 10: v ≤ -2, u ≤ -2
    intro hv hu
    have hw := hw2 (by omega)
    have hv' : (v : ℚ) ≤ -2 := by exact_mod_cast hv
    have hu' : (u : ℚ) ≤ -2 := by exact_mod_cast hu
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_arxiv_2309_09918.cf]
      push_cast
      have h1 : (u : ℚ) ≠ 0 := by intro h; linarith
      have h3 : 2 * (v : ℚ) * u + 1 ≠ 0 := by intro h; nlinarith
      have h4 : 2 * (u : ℚ) * (-v - 1) + -1 ≠ 0 := by intro h; nlinarith
      have h5 : 2 * (u : ℚ) * (-v - 1) + -1 + 2 * u ≠ 0 := by intro h; nlinarith
      field_simp
      ring
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> omega
