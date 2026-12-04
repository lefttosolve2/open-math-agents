import OMAStatements.S_arxiv_2609_19692

open OMA.S_arxiv_2609_19692

namespace OMA.X_arxiv_2609_19692

theorem img_sub (m n : ℕ) (hm : 0 < m) (hmn : m < n) :
    normalizedTangents m n ⊆ {p : ℂ × ℂ | p.2 ^ (n - m) = p.1 ^ n} := by
  rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
  simp only [Set.mem_ofPred_eq] at hxy ⊢
  have hy : y ≠ 0 := by
    intro h; rw [h, zero_pow (by omega : m ≠ 0)] at hxy; exact hx (pow_eq_zero_iff (by omega) |>.mp hxy.symm)
  rw [div_pow, ← hxy, eq_div_iff (pow_ne_zero _ hy), ← pow_add, Nat.sub_add_cancel hmn.le]

theorem mem_img (m n : ℕ) (hmn : m < n) (a b : ℂ) (hb : b ≠ 0) (h : b ^ (n - m) = a ^ n) :
    (a, b) ∈ normalizedTangents m n := by
  have ha : a ≠ 0 := by
    intro h0; rw [h0, zero_pow (by omega)] at h; exact hb (pow_eq_zero_iff (by omega) |>.mp h)
  refine ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
  · simp only
    rw [div_pow, ← h, eq_div_iff (pow_ne_zero _ hb), ← pow_add, Nat.add_sub_cancel' hmn.le]
  · simp only [Prod.mk.injEq, and_true]
    field_simp

end OMA.X_arxiv_2609_19692

open OMA.X_arxiv_2609_19692 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  apply Set.Subset.antisymm
  · apply closure_minimal (img_sub m n hm hmn)
    exact isClosed_eq (by fun_prop) (by fun_prop)
  · rintro ⟨a, b⟩ h
    simp only [Set.mem_ofPred_eq] at h
    by_cases hb : b = 0
    · have ha : a = 0 := by
        rw [hb, zero_pow (by omega)] at h; exact pow_eq_zero_iff (by omega) |>.mp h.symm
      subst ha hb
      have ht : Filter.Tendsto (fun t : ℂ => (t ^ (n - m), t ^ n)) (nhdsWithin 0 {0}ᶜ) (nhds (0, 0)) := by
        have hc : Continuous (fun t : ℂ => (t ^ (n - m), t ^ n)) := by fun_prop
        have := hc.tendsto 0
        simp only [zero_pow (show n - m ≠ 0 by omega), zero_pow (show n ≠ 0 by omega)] at this
        exact this.mono_left nhdsWithin_le_nhds
      apply mem_closure_of_tendsto ht
      filter_upwards [self_mem_nhdsWithin] with t ht0
      apply mem_img m n hmn _ _ (pow_ne_zero _ ht0)
      rw [← pow_mul, ← pow_mul, mul_comm]
    · exact subset_closure (mem_img m n hmn a b hb h)
