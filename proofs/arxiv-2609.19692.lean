import OMAStatements.S_arxiv_2609_19692

open OMA.S_arxiv_2609_19692

theorem OMA.solution : type_of% @OMA.S_arxiv_2609_19692.main := by
  intro m n hm hmn
  have hn : 0 < n := hm.trans hmn
  have hsub : 0 < n - m := Nat.sub_pos_of_lt hmn
  have tangent_equation {x y : ℂ} (hx : x ≠ 0) (hy : y ≠ 0) :
      y ^ m = x ^ n ↔ y ^ (n - m) = (y / x) ^ n := by
    rw [div_pow, eq_div_iff (pow_ne_zero _ hx), ← pow_sub_mul_pow y hmn.le,
      mul_right_inj' (pow_ne_zero _ hy)]
    exact eq_comm
  have horigin : ((0 : ℂ), (0 : ℂ)) ∈ closure (normalizedTangents m n) := by
    let path : ℂ → ℂ × ℂ := fun u => (u ^ (n - m), u ^ n)
    have hcont : Continuous path := (continuous_id.pow _).prodMk (continuous_id.pow _)
    have hmaps : Set.MapsTo path ({(0 : ℂ)}ᶜ) (normalizedTangents m n) := by
      intro u hu
      have hu0 : u ≠ 0 := by simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using hu
      refine ⟨(u ^ m, u ^ n), ⟨pow_ne_zero _ hu0, ?_⟩, ?_⟩
      · exact pow_right_comm u n m
      · change (u ^ n / u ^ m, u ^ n) = (u ^ (n - m), u ^ n)
        rw [(div_eq_iff (pow_ne_zero _ hu0)).2 (pow_sub_mul_pow u hmn.le).symm]
    have hzero : (0 : ℂ) ∈ closure ({(0 : ℂ)}ᶜ) := by
      simp only [closure_compl_singleton, Set.mem_univ]
    simpa only [path, zero_pow hsub.ne', zero_pow hn.ne'] using hmaps.closure hcont hzero
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (isClosed_eq (continuous_snd.pow _) (continuous_fst.pow _))
    rintro _ ⟨⟨x, y⟩, ⟨hx, hxy⟩, rfl⟩
    have hy : y ≠ 0 := by
      intro hy
      exact (pow_ne_zero n hx) (by simpa only [hy, zero_pow hm.ne'] using hxy.symm)
    exact (tangent_equation hx hy).1 hxy
  · rintro ⟨a, b⟩ hab
    change b ^ (n - m) = a ^ n at hab
    by_cases hb : b = 0
    · have ha : a = 0 := by
        apply eq_zero_of_pow_eq_zero (n := n)
        simpa only [hb, zero_pow hsub.ne'] using hab.symm
      simpa only [ha, hb] using horigin
    · have ha : a ≠ 0 := by
        intro ha
        apply hb
        apply eq_zero_of_pow_eq_zero (n := n - m)
        simpa only [ha, zero_pow hn.ne'] using hab
      refine subset_closure ⟨(b / a, b), ⟨div_ne_zero hb ha, ?_⟩, ?_⟩
      · apply (tangent_equation (div_ne_zero hb ha) hb).2
        simpa only [div_div_cancel₀ hb] using hab
      · change (b / (b / a), b) = (a, b)
        rw [div_div_cancel₀ hb]
