import OMAStatements.S_mo_384717

open Set Filter OMA.S_mo_384717

theorem OMA.solution : type_of% @OMA.S_mo_384717.main := by
  intro n f p d c hd hc hf hs hlead htail
  refine isProperMap_iff_tendsto_cocompact.mpr
    ⟨hf.continuous, Filter.tendsto_cocompact_cocompact_of_norm ?_⟩
  intro ε
  let C : ℝ := ∑ k ∈ Finset.range d, ‖p k‖
  refine ⟨max 1 ((C + max 0 ε) / c), fun x hx => ?_⟩
  have h1 : 1 ≤ ‖x‖ := le_of_lt (lt_of_le_of_lt (le_max_left ..) hx)
  have hlarge : C + max 0 ε < c * ‖x‖ := by
    have hh := (div_lt_iff₀ hc).mp (lt_of_le_of_lt (le_max_right ..) hx)
    rwa [mul_comm] at hh
  have hpartial : (∑ k ∈ Finset.range (d + 1), p k (fun _ => x)) ≤ f x := by
    rw [← (hs x).tsum_eq]
    exact (hs x).summable.sum_le_tsum _ (fun k hk => htail k (by simpa using hk) x)
  have hlow : -C * ‖x‖ ^ (d - 1) ≤ ∑ k ∈ Finset.range d, p k (fun _ => x) := by
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_le_sum
    intro k hk
    have hk' : k ≤ d - 1 := by have := Finset.mem_range.mp hk; omega
    have hop : ‖p k (fun _ => x)‖ ≤ ‖p k‖ * ‖x‖ ^ (d - 1) := by
      calc
        _ ≤ ‖p k‖ * ‖x‖ ^ k := by simpa using (p k).le_opNorm (fun _ => x)
        _ ≤ _ := by gcongr
    rw [Real.norm_eq_abs] at hop
    linarith [neg_abs_le (p k (fun _ => x))]
  have hbound : (c * ‖x‖ - C) * ‖x‖ ^ (d - 1) ≤ f x := by
    rw [Finset.sum_range_succ] at hpartial
    have he : ‖x‖ ^ d = ‖x‖ ^ (d - 1) * ‖x‖ := by
      conv_lhs => rw [show d = d - 1 + 1 by omega, pow_succ]
    have hl := hlead x
    rw [he] at hl
    nlinarith [hpartial, hlow, hl]
  have hε : ε < c * ‖x‖ - C := by linarith [le_max_right 0 ε]
  have hpos : 0 ≤ c * ‖x‖ - C := by linarith [le_max_left 0 ε]
  have hp : 1 ≤ ‖x‖ ^ (d - 1) := one_le_pow₀ h1
  calc
    ε < c * ‖x‖ - C := hε
    _ ≤ (c * ‖x‖ - C) * ‖x‖ ^ (d - 1) := by nlinarith
    _ ≤ f x := hbound
    _ ≤ ‖f x‖ := by simp [Real.norm_eq_abs, le_abs_self]
