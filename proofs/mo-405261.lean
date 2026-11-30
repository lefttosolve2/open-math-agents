import OMAStatements.S_mo_405261

open Filter Finset

theorem OMA.solution : type_of% @OMA.S_mo_405261.main := by
  change Tendsto (fun n : ℕ => (1 / (n.totient : ℝ)) *
    ∑ k ∈ (Icc 1 n).filter (fun k => k.Coprime n), (k : ℝ) / n)
    atTop (nhds (∫ x in (0 : ℝ)..1, x))
  rw [integral_id]
  norm_num
  refine tendsto_const_nhds.congr' (eventually_atTop.2 ⟨2, ?_⟩)
  intro n hn
  let s := (Icc 1 n).filter (fun k => k.Coprime n)
  have hs : s.card = n.totient := by
    have hI : Icc 1 n = Ico 1 (1 + n) := by
      ext k
      simp only [mem_Icc, mem_Ico]
      omega
    simpa [s, hI, Nat.coprime_comm] using Nat.filter_coprime_Ico_eq_totient n 1
  have hmem (k : ℕ) (hk : k ∈ s) : 1 ≤ k ∧ k < n ∧ k.Coprime n := by
    obtain ⟨hkI, hkC⟩ := mem_filter.mp hk
    obtain ⟨hk1, hkn⟩ := mem_Icc.mp hkI
    refine ⟨hk1, lt_of_le_of_ne hkn ?_, hkC⟩
    intro hkn'
    exact (show n ≠ 1 by omega) (by simpa [hkn'] using hkC)
  have hreflect (k : ℕ) (hk : k ∈ s) : n - k ∈ s := by
    obtain ⟨hk1, hkn, hkC⟩ := hmem k hk
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, by omega⟩,
      (Nat.coprime_self_sub_left hkn.le).2 hkC⟩
  have hreindex : (∑ k ∈ s, ((n - k : ℕ) : ℝ) / n) = ∑ k ∈ s, (k : ℝ) / n := by
    refine sum_nbij' (fun k => n - k) (fun k => n - k) hreflect hreflect ?_ ?_ ?_
    · intro k hk
      have := (hmem k hk).2.1
      omega
    · intro k hk
      have := (hmem k hk).2.1
      omega
    · intros
      rfl
  have hsum : (∑ k ∈ s, (k : ℝ) / n) + (∑ k ∈ s, (k : ℝ) / n) =
      (n.totient : ℝ) := by
    nth_rewrite 1 [← hreindex]
    rw [← sum_add_distrib]
    calc
      (∑ k ∈ s, (((n - k : ℕ) : ℝ) / n + (k : ℝ) / n)) =
          (∑ _k ∈ s, (1 : ℝ)) := by
        apply sum_congr rfl
        intro k hk
        have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
        rw [← add_div, Nat.cast_sub (hmem k hk).2.1.le, sub_add_cancel, div_self hn0]
      _ = (n.totient : ℝ) := by simp [hs]
  have hφ : (n.totient : ℝ) ≠ 0 := by
    exact_mod_cast (Nat.totient_pos.mpr (show 0 < n by omega)).ne'
  change (1 / 2 : ℝ) = (n.totient : ℝ)⁻¹ * ∑ k ∈ s, (k : ℝ) / n
  field_simp [hφ]
  linarith
