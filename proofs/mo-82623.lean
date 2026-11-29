import OMAStatements.S_mo_82623

open OMA.S_mo_82623 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_82623.main) := by
  intro H
  let S : ℕ → Set ℝ := fun i => {x | ∀ k, i < k → x ≠ (1/2:ℝ)^k}
  let f : (i : ℕ) → S i → Prop := fun i x => ¬ ∃ k : ℕ, (x : ℝ) = (1/2:ℝ)^k
  have hchain : ∀ i j, S i ⊆ S j ∨ S j ⊆ S i := by
    intro i j
    rcases le_total i j with h | h
    · left; intro x hx k hk; exact hx k (lt_of_le_of_lt h hk)
    · right; intro x hx k hk; exact hx k (lt_of_le_of_lt h hk)
  have hunion : (⋃ i, S i) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    simp only [Set.mem_iUnion]
    by_cases hx : ∃ k : ℕ, x = (1/2:ℝ)^k
    · obtain ⟨k, hk⟩ := hx
      refine ⟨k, fun m hm hxm => ?_⟩
      have : (1/2:ℝ)^k = (1/2)^m := hk.symm.trans hxm
      have := pow_right_injective₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) this
      omega
    · push_neg at hx
      exact ⟨0, fun k _ => hx k⟩
  have hdense : ∀ i, Dense (S i) := by
    intro i
    have h1 : Dense (Set.range (fun k : ℕ => (1/2:ℝ)^k))ᶜ :=
      (Set.countable_range _).dense_compl ℝ
    refine h1.mono ?_
    intro x hx k _ hk
    exact hx ⟨k, hk.symm⟩
  have hcont : ∀ i, Continuous (f i) := by
    intro i
    rw [continuous_Prop]
    have hopen : IsOpen ((((Finset.range (i+1)).image (fun k : ℕ => (1/2:ℝ)^k) : Finset ℝ) : Set ℝ)ᶜ) :=
      (Finset.finite_toSet _).isClosed.isOpen_compl
    have : {x : S i | f i x} = (Subtype.val : S i → ℝ) ⁻¹' ((((Finset.range (i+1)).image (fun k : ℕ => (1/2:ℝ)^k) : Finset ℝ) : Set ℝ)ᶜ) := by
      ext ⟨x, hx⟩
      simp only [Set.mem_setOf_eq, f, Set.mem_preimage, Set.mem_compl_iff, Finset.coe_image,
        Finset.coe_range, Set.mem_image, Set.mem_Iio]
      constructor
      · rintro h ⟨k, _, hk⟩; exact h ⟨k, hk.symm⟩
      · rintro h ⟨k, hk⟩
        by_cases hki : k < i + 1
        · exact h ⟨k, hki, hk.symm⟩
        · exact hx k (by omega) hk
    rw [this]
    exact hopen.preimage continuous_subtype_val
  have hcompat : ∀ i j (h : S i ⊆ S j) (x : S i), f j ⟨x, h x.2⟩ = f i x := fun _ _ _ _ => rfl
  obtain ⟨g, hg, hgf⟩ := H ℝ Prop ℕ S f hchain hunion hdense hcont hcompat
  have h0 : g 0 := by
    have := hgf 0 ⟨0, fun k _ => ?_⟩
    · rw [this]
      show ¬ ∃ k : ℕ, (0:ℝ) = (1/2:ℝ)^k
      rintro ⟨k, hk⟩
      have : (1/2:ℝ)^k ≠ 0 := by positivity
      exact this hk.symm
    · have : (1/2:ℝ)^k ≠ 0 := by positivity
      exact fun h => this h.symm
  have hopen : IsOpen {x | g x} := continuous_Prop.1 hg
  have hnhds : {x | g x} ∈ nhds (0:ℝ) := hopen.mem_nhds h0
  have ht : Filter.Tendsto (fun k : ℕ => (1/2:ℝ)^k) Filter.atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  obtain ⟨k, hk⟩ := (ht.eventually hnhds).exists
  have hmem : (1/2:ℝ)^k ∈ S k := fun m hm hxm => by
    have := pow_right_injective₀ (by norm_num : (0:ℝ) < 1/2) (by norm_num) hxm
    omega
  have := hgf k ⟨(1/2:ℝ)^k, hmem⟩
  have hk' : g ((1/2:ℝ)^k) := hk
  rw [this] at hk'
  exact hk' ⟨k, rfl⟩
