import OMAStatements.S_mo_308954

open scoped InnerProductSpace

noncomputable section

namespace OMA.S_mo_308954.Aux

abbrev H := lp (fun _ : ℕ => ℝ) 2

def d (i : ℕ) : H := lp.single 2 i (1 : ℝ)

lemma inner_d (i : ℕ) (x : H) : ⟪d i, x⟫_ℝ = x i := by
  simp [d, lp.inner_single_left]

lemma d_apply (i j : ℕ) : (d i) j = if j = i then 1 else 0 := by
  simp [d, lp.single_apply, Pi.single_apply]

lemma inner_d_d (i j : ℕ) : ⟪d i, d j⟫_ℝ = if i = j then 1 else 0 := by
  rw [inner_d, d_apply]

def ee (n : ℕ) : H := d (n + 1)

def ff (n : ℕ) : H →L[ℝ] ℝ := innerSL ℝ (d (n + 1) + (n : ℝ) • d 0)

lemma ff_apply (n : ℕ) (x : H) : ff n x = x (n + 1) + n * x 0 := by
  simp [ff, inner_d]

lemma biorth (m n : ℕ) : ff m (ee n) = if m = n then 1 else 0 := by
  rw [ff_apply, ee, d_apply, d_apply]
  by_cases h : m = n
  · subst h; simp
  · simp [h]

lemma basic : OMA.S_mo_308954.IsBasicSequence ee := by
  intro x hx
  have hx0 : x 0 = 0 := by
    have hcl : IsClosed {y : H | ⟪d 0, y⟫_ℝ = 0} :=
      isClosed_eq (continuous_const.inner continuous_id) continuous_const
    have hsub : (Submodule.span ℝ (Set.range ee) : Set H) ⊆ {y : H | ⟪d 0, y⟫_ℝ = 0} := by
      intro y hy
      have : Submodule.span ℝ (Set.range ee) ≤ LinearMap.ker (innerSL ℝ (d 0)).toLinearMap := by
        rw [Submodule.span_le]
        rintro _ ⟨n, rfl⟩
        simp [ee, inner_d_d]
      simpa using this hy
    have := closure_minimal hsub hcl hx
    simpa [inner_d] using this
  refine ⟨fun n => x (n + 1), ?_, ?_⟩
  · have h1 := lp.hasSum_single (p := 2) (by simp) x
    have h2 : HasSum (fun i : ℕ => x i • d i) x := by
      convert h1 using 2 with i
      rw [d, ← lp.single_smul]; simp
    have h3 := (hasSum_nat_add_iff' 1).mpr h2
    simp [hx0] at h3
    have h4 := h3.tendsto_sum_nat
    simpa [ee] using h4
  · intro c hc
    funext n
    have hlim : Filter.Tendsto (fun N => ⟪d (n + 1), ∑ k ∈ Finset.range N, c k • ee k⟫_ℝ)
        Filter.atTop (nhds ⟪d (n + 1), x⟫_ℝ) :=
      (continuous_const.inner continuous_id).continuousAt.tendsto.comp hc
    have hev : ∀ᶠ N in Filter.atTop, ⟪d (n + 1), ∑ k ∈ Finset.range N, c k • ee k⟫_ℝ = c n := by
      filter_upwards [Filter.eventually_gt_atTop n] with N hN
      rw [inner_sum]
      simp only [inner_smul_right, ee, inner_d_d]
      rw [Finset.sum_eq_single n]
      · simp
      · intro b _ hb; simp [hb, Ne.symm hb]
      · intro h; exact absurd (Finset.mem_range.mpr hN) h
    have := tendsto_nhds_unique (hlim.congr' hev) (tendsto_const_nhds)
    rw [inner_d] at this
    simpa using this.symm

lemma unbounded (N : ℕ) : ((N : ℝ) - 1) ≤ ‖OMA.S_mo_308954.S ee ff N‖ := by
  rcases Nat.eq_zero_or_pos N with h | h
  · subst h
    have := norm_nonneg (OMA.S_mo_308954.S ee ff 0)
    simp; linarith
  have hd0 : ‖d 0‖ = 1 := by simp [d]
  have hff : ∀ n : ℕ, ff n (d 0) = n := by
    intro n; rw [ff_apply]; simp [d_apply]
  have key : (OMA.S_mo_308954.S ee ff N (d 0)) N = (N : ℝ) - 1 := by
    simp only [OMA.S_mo_308954.S, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smulRight_apply, hff]
    rw [lp.coeFn_sum]
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single (N - 1)]
    · have : N = N - 1 + 1 := by omega
      simp [ee, d_apply, lp.coeFn_smul]
      rw [if_pos this, Nat.cast_sub h]; simp
    · intro b hb hne
      have : N ≠ b + 1 := by
        have := Finset.mem_range.mp hb
        omega
      simp [ee, d_apply, this]
    · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh
  have h1 : ‖(OMA.S_mo_308954.S ee ff N (d 0)) N‖ ≤ ‖OMA.S_mo_308954.S ee ff N (d 0)‖ :=
    lp.norm_apply_le_norm (by simp) _ _
  have h2 := (OMA.S_mo_308954.S ee ff N).le_opNorm (d 0)
  rw [key] at h1
  rw [hd0, mul_one] at h2
  have h3 : (N : ℝ) - 1 ≤ ‖(N : ℝ) - 1‖ := le_abs_self _
  linarith

end OMA.S_mo_308954.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_308954.main) := by
  intro h
  have h' := h OMA.S_mo_308954.Aux.H OMA.S_mo_308954.Aux.ee OMA.S_mo_308954.Aux.ff
    OMA.S_mo_308954.Aux.biorth
  obtain ⟨C, hC⟩ := h'.mp OMA.S_mo_308954.Aux.basic
  have h1 := OMA.S_mo_308954.Aux.unbounded (⌈C⌉₊ + 2)
  have h2 := hC (⌈C⌉₊ + 2)
  have h3 := Nat.le_ceil C
  push_cast at h1
  linarith
