import OMAReductions.R_Erdos288_erdos_288_R1

-- Credit: @Oceanswave
/-! Cleared-denominator harmonic divisibility, interval-swap symmetry, and finite-box embedding
bridge (`Erdos288.erdos_288.R1.H1`). -/

private lemma sum_pnat_Icc_eq_nat_Icc (a b : ℕ+) :
    (∑ m ∈ Set.Icc a b, ((m : ℕ) : ℚ)⁻¹) = ∑ m ∈ Finset.Icc (a : ℕ) (b : ℕ), (m : ℚ)⁻¹ := by
  refine Finset.sum_nbij (fun x : ℕ+ => (x : ℕ)) ?_ ?_ ?_ ?_
  · intro x hx
    rw [Set.mem_toFinset, Set.mem_Icc] at hx
    rw [Finset.mem_Icc]
    exact ⟨hx.1, hx.2⟩
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro n hn
    rw [Finset.mem_coe, Finset.mem_Icc] at hn
    have hn_pos : 0 < n := lt_of_lt_of_le a.2 hn.1
    let m : ℕ+ := ⟨n, hn_pos⟩
    refine ⟨m, ?_, rfl⟩
    rw [Finset.mem_coe, Set.mem_toFinset, Set.mem_Icc]
    exact ⟨hn.1, hn.2⟩
  · intro _ _; rfl

private lemma cleared_denom_dvd_of_rat_eq {a₁ b₁ a₂ b₂ n : ℕ}
    (ha₁ : 1 ≤ a₁) (ha₂ : 1 ≤ a₂)
    (heq : (∑ m ∈ Finset.Icc a₁ b₁, (m : ℚ)⁻¹) + (∑ m ∈ Finset.Icc a₂ b₂, (m : ℚ)⁻¹) = (n : ℚ)) :
    let P := (∏ m ∈ Finset.Icc a₁ b₁, m) * (∏ m ∈ Finset.Icc a₂ b₂, m)
    P ∣ (∑ m ∈ Finset.Icc a₁ b₁, P / m) + (∑ m ∈ Finset.Icc a₂ b₂, P / m) := by
  intro P
  have hmul : ((P : ℕ) : ℚ) * ((∑ m ∈ Finset.Icc a₁ b₁, (m : ℚ)⁻¹) +
      (∑ m ∈ Finset.Icc a₂ b₂, (m : ℚ)⁻¹)) = ((n * P : ℕ) : ℚ) := by
    rw [heq]
    push_cast
    ring
  have hterm1 : ((P : ℕ) : ℚ) * (∑ m ∈ Finset.Icc a₁ b₁, (m : ℚ)⁻¹) =
      ((∑ m ∈ Finset.Icc a₁ b₁, P / m : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 0 < m := lt_of_lt_of_le ha₁ (Finset.mem_Icc.mp hm).1
    have hm_dvd : m ∣ P := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hm) _
    rw [Nat.cast_div hm_dvd (by exact_mod_cast hm_pos.ne'), div_eq_mul_inv]
  have hterm2 : ((P : ℕ) : ℚ) * (∑ m ∈ Finset.Icc a₂ b₂, (m : ℚ)⁻¹) =
      ((∑ m ∈ Finset.Icc a₂ b₂, P / m : ℕ) : ℚ) := by
    rw [Finset.mul_sum, Nat.cast_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hm_pos : 0 < m := lt_of_lt_of_le ha₂ (Finset.mem_Icc.mp hm).1
    have hm_dvd : m ∣ P := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem _ hm) _
    rw [Nat.cast_div hm_dvd (by exact_mod_cast hm_pos.ne'), div_eq_mul_inv]
  rw [mul_add, hterm1, hterm2, ← Nat.cast_add] at hmul
  have hnat : (∑ m ∈ Finset.Icc a₁ b₁, P / m) + (∑ m ∈ Finset.Icc a₂ b₂, P / m) = n * P := by
    exact_mod_cast hmul
  exact ⟨n, by rw [hnat, mul_comm]⟩

theorem OMA.solution : OMA.R_Erdos288_erdos_288_R1.H1 := by
  rintro ⟨B, hB⟩
  let S : Set (Fin 2 → ℕ+ × ℕ+) :=
    { I : Fin 2 → ℕ+ × ℕ+ |
      ∀ j, (I j).1 ≤ (I j).2 ∧
        ∃ n : ℕ+, (∑ j : Fin 2, ∑ nⱼ ∈ Set.Icc (I j).1 (I j).2, (nⱼ⁻¹ : ℚ)) = n }
  let Box : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (Finset.Iic B ×ˢ Finset.Iic B) ×ˢ (Finset.Iic B ×ˢ Finset.Iic B)
  let emb : (Fin 2 → ℕ+ × ℕ+) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun I => ((((I 0).1 : ℕ), ((I 0).2 : ℕ)), (((I 1).1 : ℕ), ((I 1).2 : ℕ)))
  have hinj : Function.Injective emb := by
    intro I J hIJ
    funext j
    fin_cases j
    · exact Prod.ext (Subtype.ext (congrArg (fun p => p.1.1) hIJ))
        (Subtype.ext (congrArg (fun p => p.1.2) hIJ))
    · exact Prod.ext (Subtype.ext (congrArg (fun p => p.2.1) hIJ))
        (Subtype.ext (congrArg (fun p => p.2.2) hIJ))
  have hmaps : Set.MapsTo emb S (Box : Set ((ℕ × ℕ) × (ℕ × ℕ))) := by
    intro I hI
    obtain ⟨hle0, n, hn⟩ := hI 0
    obtain ⟨hle1, _⟩ := hI 1
    set a₁ : ℕ := ((I 0).1 : ℕ)
    set b₁ : ℕ := ((I 0).2 : ℕ)
    set a₂ : ℕ := ((I 1).1 : ℕ)
    set b₂ : ℕ := ((I 1).2 : ℕ)
    have ha₁ : 1 ≤ a₁ := (I 0).1.2
    have ha₂ : 1 ≤ a₂ := (I 1).1.2
    have hab₁ : a₁ ≤ b₁ := hle0
    have hab₂ : a₂ ≤ b₂ := hle1
    rw [Fin.sum_univ_two] at hn
    have hq_eq : (∑ m ∈ Finset.Icc a₁ b₁, (m : ℚ)⁻¹) + (∑ m ∈ Finset.Icc a₂ b₂, (m : ℚ)⁻¹) = ((n : ℕ) : ℚ) := by
      rw [sum_pnat_Icc_eq_nat_Icc, sum_pnat_Icc_eq_nat_Icc] at hn
      exact hn
    have hb_bounds : b₁ ≤ B ∧ b₂ ≤ B := by
      rcases le_total a₁ a₂ with hle | hle
      · exact hB a₁ b₁ a₂ b₂ ha₁ hab₁ ha₂ hab₂ hle (cleared_denom_dvd_of_rat_eq ha₁ ha₂ hq_eq)
      · have hq_swap : (∑ m ∈ Finset.Icc a₂ b₂, (m : ℚ)⁻¹) + (∑ m ∈ Finset.Icc a₁ b₁, (m : ℚ)⁻¹) = ((n : ℕ) : ℚ) := by
          linarith
        have hsw := hB a₂ b₂ a₁ b₁ ha₂ hab₂ ha₁ hab₁ hle (cleared_denom_dvd_of_rat_eq ha₂ ha₁ hq_swap)
        exact ⟨hsw.2, hsw.1⟩
    rw [Finset.mem_coe]
    simp only [Box, Finset.mem_product, Finset.mem_Iic, emb]
    exact ⟨⟨hab₁.trans hb_bounds.1, hb_bounds.1⟩, ⟨hab₂.trans hb_bounds.2, hb_bounds.2⟩⟩
  exact ((Box.finite_toSet).preimage hinj.injOn).subset hmaps
