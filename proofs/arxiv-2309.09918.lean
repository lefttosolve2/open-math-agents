import OMAStatements.S_arxiv_2309_09918

namespace OMA.P_arxiv_2309_09918

open OMA.S_arxiv_2309_09918

private lemma add_one_div_eq (a b : ℚ) (hb : b ≠ 0) : a + 1 / b = (a * b + 1) / b := by
  rw [eq_div_iff hb, add_mul, one_div_mul_cancel hb]

private lemma one_div_div_eq (a b : ℚ) : 1 / (a / b) = b / a := by
  rw [one_div, inv_div]

theorem solution : type_of% @OMA.S_arxiv_2309_09918.main := by
  intro w v u h
  have hw1 : 1 ≤ w := by
    rcases h with ⟨rfl, _, _⟩ | ⟨hw, _, _⟩ <;> omega
  have hu_eq : u = -1 → w = 1 := by
    intro hu1
    rcases h with ⟨hw, _, _⟩ | ⟨_, hu2, _⟩
    · exact hw
    · subst hu1; simp at hu2
  have hu2_imp : 2 ≤ u → 2 ≤ w := by
    intro hu2
    rcases h with ⟨_, hu1, _⟩ | ⟨hw, _, _⟩ <;> omega
  have hu_neg2_imp : u ≤ -2 → 2 ≤ w := by
    intro hu2
    rcases h with ⟨_, hu1, _⟩ | ⟨hw, _, _⟩ <;> omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hv hu
    refine ⟨rfl, ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro x (rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu_neg2_imp hu
    refine ⟨?_, ?_⟩
    · subst hv
      simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h2 : 1 * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by omega : 1 * (2 * u) + 1 ≠ 0)
      have h3 : -2 * (u : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : -2 * u - 1 ≠ 0)
      rw [add_one_div_eq 1 (2 * (u : ℚ)) h1, one_div_div_eq]
      rw [add_one_div_eq (2 * (w : ℚ) + 1) (-2 * (u : ℚ) - 1) h3]
      rw [add_div' _ _ _ h2, div_eq_div_iff h2 h3]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> omega
  · intro hv hu
    have hw : w = 1 := hu_eq hu
    refine ⟨?_, ?_⟩
    · subst hw; subst hu
      simp only [cf]; push_cast
      rw [show (v : ℚ) + 1 / (-2 : ℚ) = (v : ℚ) - 1 + 1 / (2 : ℚ) by ring]
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu_neg2_imp hu
    refine ⟨?_, ?_⟩
    · simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h3 : -2 * (u : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : -2 * u - 1 ≠ 0)
      have h4 : 1 * (-2 * (u : ℚ) - 1) + 1 ≠ 0 := by exact_mod_cast (by omega : 1 * (-2 * u - 1) + 1 ≠ 0)
      rw [add_one_div_eq (v : ℚ) (2 * (u : ℚ)) h1, one_div_div_eq,
          add_one_div_eq 1 (-2 * (u : ℚ) - 1) h3, one_div_div_eq,
          add_div' _ _ _ h4, one_div_div_eq]
      congr 1
      have h2 : (v : ℚ) * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by nlinarith : v * (2 * u) + 1 ≠ 0)
      have h5 : ((v : ℚ) - 1) * (1 * (-2 * (u : ℚ) - 1) + 1) + (-2 * (u : ℚ) - 1) ≠ 0 := by
        exact_mod_cast (by nlinarith : (v - 1) * (1 * (-2 * u - 1) + 1) + (-2 * u - 1) ≠ 0)
      rw [div_eq_div_iff h2 h5]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu2_imp hu
    refine ⟨?_, ?_⟩
    · subst hv
      simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h2 : (-1 : ℚ) * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by omega : (-1) * (2 * u) + 1 ≠ 0)
      have h3 : 2 * (u : ℚ) - 2 ≠ 0 := by exact_mod_cast (by omega : 2 * u - 2 ≠ 0)
      have h4 : 1 * (2 * (u : ℚ) - 2) + 1 ≠ 0 := by exact_mod_cast (by omega : 1 * (2 * u - 2) + 1 ≠ 0)
      rw [add_one_div_eq (-1) (2 * (u : ℚ)) h1, one_div_div_eq,
          add_one_div_eq 1 (2 * (u : ℚ) - 2) h3, one_div_div_eq,
          add_div' _ _ _ h2, add_div' _ _ _ h4, div_eq_div_iff h2 h4]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu2_imp hu
    refine ⟨?_, ?_⟩
    · subst hv
      simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h2 : (-2 : ℚ) * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by omega : (-2) * (2 * u) + 1 ≠ 0)
      have h3 : 2 * (u : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * u - 1 ≠ 0)
      have h4 : 2 * (2 * (u : ℚ) - 1) + 1 ≠ 0 := by exact_mod_cast (by omega : 2 * (2 * u - 1) + 1 ≠ 0)
      rw [add_one_div_eq (-2) (2 * (u : ℚ)) h1, one_div_div_eq,
          add_one_div_eq 2 (2 * (u : ℚ) - 1) h3, one_div_div_eq,
          add_div' _ _ _ h2, add_div' _ _ _ h4, div_eq_div_iff h2 h4]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu2_imp hu
    refine ⟨?_, ?_⟩
    · simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h2 : (v : ℚ) * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by nlinarith : v * (2 * u) + 1 ≠ 0)
      have h3 : 2 * (u : ℚ) - 1 ≠ 0 := by exact_mod_cast (by omega : 2 * u - 1 ≠ 0)
      have h4 : 1 * (2 * (u : ℚ) - 1) + 1 ≠ 0 := by exact_mod_cast (by omega : 1 * (2 * u - 1) + 1 ≠ 0)
      have h5 : (-(v : ℚ) - 2) * (1 * (2 * (u : ℚ) - 1) + 1) + (2 * (u : ℚ) - 1) ≠ 0 := by
        exact_mod_cast (by nlinarith : (-v - 2) * (1 * (2 * u - 1) + 1) + (2 * u - 1) ≠ 0)
      have h6 : 1 * ((-(v : ℚ) - 2) * (1 * (2 * (u : ℚ) - 1) + 1) + (2 * (u : ℚ) - 1)) +
          (1 * (2 * (u : ℚ) - 1) + 1) ≠ 0 := by
        exact_mod_cast (by nlinarith : 1 * ((-v - 2) * (1 * (2 * u - 1) + 1) + (2 * u - 1)) +
          (1 * (2 * u - 1) + 1) ≠ 0)
      rw [add_one_div_eq (v : ℚ) (2 * (u : ℚ)) h1, one_div_div_eq,
          add_one_div_eq 1 (2 * (u : ℚ) - 1) h3, one_div_div_eq,
          add_div' _ _ _ h4, one_div_div_eq,
          add_div' _ _ _ h5, one_div_div_eq,
          add_div' _ _ _ h2, add_div' _ _ _ h6, div_eq_div_iff h2 h6]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu_neg2_imp hu
    refine ⟨?_, ?_⟩
    · subst hv
      simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h2 : (-1 : ℚ) * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by omega : (-1) * (2 * u) + 1 ≠ 0)
      have h3 : -2 * (u : ℚ) + 1 ≠ 0 := by exact_mod_cast (by omega : -2 * u + 1 ≠ 0)
      rw [add_one_div_eq (-1) (2 * (u : ℚ)) h1, one_div_div_eq,
          add_one_div_eq (2 * (w : ℚ) - 1) (-2 * (u : ℚ) + 1) h3,
          add_div' _ _ _ h2, div_eq_div_iff h2 h3]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl) <;> omega
  · intro hv hu
    have hw : w = 1 := hu_eq hu
    refine ⟨?_, ?_⟩
    · subst hw; subst hu
      simp only [cf]; push_cast
      have h1 : (-2 : ℚ) ≠ 0 := by norm_num
      have h2 : (v : ℚ) * (-2 : ℚ) + 1 ≠ 0 := by exact_mod_cast (by omega : v * (-2) + 1 ≠ 0)
      have h3 : (2 : ℚ) ≠ 0 := by norm_num
      have h4 : (-(v : ℚ) - 1) * 2 + 1 ≠ 0 := by exact_mod_cast (by omega : (-v - 1) * 2 + 1 ≠ 0)
      have h5 : 1 * ((-(v : ℚ) - 1) * 2 + 1) + 2 ≠ 0 := by exact_mod_cast (by omega : 1 * ((-v - 1) * 2 + 1) + 2 ≠ 0)
      rw [add_one_div_eq (v : ℚ) (-2 : ℚ) h1, one_div_div_eq,
          add_one_div_eq (-(v : ℚ) - 1) 2 h3, one_div_div_eq,
          add_div' _ _ _ h4, one_div_div_eq,
          add_div' _ _ _ h2, add_div' _ _ _ h5, div_eq_div_iff h2 h5]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;> omega
  · intro hv hu
    have hw2 : 2 ≤ w := hu_neg2_imp hu
    refine ⟨?_, ?_⟩
    · simp only [cf]; push_cast
      have h1 : 2 * (u : ℚ) ≠ 0 := by exact_mod_cast (by omega : 2 * u ≠ 0)
      have h2 : (v : ℚ) * (2 * (u : ℚ)) + 1 ≠ 0 := by exact_mod_cast (by nlinarith : v * (2 * u) + 1 ≠ 0)
      have h3 : -(2 * (u : ℚ)) ≠ 0 := by exact_mod_cast (by omega : -(2 * u) ≠ 0)
      have h4 : (-(v : ℚ) - 1) * (-(2 * (u : ℚ))) + 1 ≠ 0 := by
        exact_mod_cast (by nlinarith : (-v - 1) * (-(2 * u)) + 1 ≠ 0)
      have h5 : 1 * ((-(v : ℚ) - 1) * (-(2 * (u : ℚ))) + 1) + (-(2 * (u : ℚ))) ≠ 0 := by
        exact_mod_cast (by nlinarith : 1 * ((-v - 1) * (-(2 * u)) + 1) + (-(2 * u)) ≠ 0)
      rw [add_one_div_eq (v : ℚ) (2 * (u : ℚ)) h1, one_div_div_eq,
          show -2 * (u : ℚ) = -(2 * (u : ℚ)) by ring,
          add_one_div_eq (-(v : ℚ) - 1) (-(2 * (u : ℚ))) h3, one_div_div_eq,
          add_div' _ _ _ h4, one_div_div_eq,
          add_div' _ _ _ h2, add_div' _ _ _ h5, div_eq_div_iff h2 h5]
      ring
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      rintro x (rfl | rfl | rfl | rfl) <;> omega

end OMA.P_arxiv_2309_09918

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_09918.main :=
  OMA.P_arxiv_2309_09918.solution
