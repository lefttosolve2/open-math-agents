import OMAStatements.S_mo_129288

open Filter
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_129288.main := by
  rintro Γ _ ⟨v, hv⟩
  let f : ℕ → ℝ := fun n => (2 : ℝ) + (-1 : ℝ) ^ n
  let g : ℕ → ℝ := fun _ => 1
  have hf_pos : ∀ n, 0 < f n := by
    intro n
    rcases neg_one_pow_eq_or ℝ n with h | h <;> dsimp [f] <;> linarith
  have hg_pos : ∀ n, 0 < g n := fun _ => one_pos
  have hspec := (hv f g hf_pos hg_pos)
  have hspec_rev := (hv g f hg_pos hf_pos)
  have hno_lim : ¬ ∃ c : ℝ, Tendsto (fun n => f n / g n) atTop (𝓝 c) := by
    rintro ⟨c, hc⟩
    have h2n : Tendsto (fun n => f (2 * n) / g (2 * n)) atTop (𝓝 3) := by
      have heq : (fun n => f (2 * n) / g (2 * n)) = fun _ => (3 : ℝ) := by
        ext n
        simp [f, g, pow_mul]
        norm_num
      rw [heq]
      exact tendsto_const_nhds
    have h2n1 : Tendsto (fun n => f (2 * n + 1) / g (2 * n + 1)) atTop (𝓝 1) := by
      have heq : (fun n => f (2 * n + 1) / g (2 * n + 1)) = fun _ => (1 : ℝ) := by
        ext n
        simp [f, g, pow_succ, pow_mul]
        norm_num
      rw [heq]
      exact tendsto_const_nhds
    have hmul2 : Tendsto (fun n : ℕ => 2 * n) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hmul21 : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop :=
      tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
    have hc3 := tendsto_nhds_unique (hc.comp hmul2) h2n
    have hc1 := tendsto_nhds_unique (hc.comp hmul21) h2n1
    linarith
  have hno_inv : ¬ Tendsto (fun n => g n / f n) atTop (𝓝 0) := by
    intro h0
    have hle : ∀ n, (1 / 3 : ℝ) ≤ g n / f n := by
      intro n
      have hfn_le : f n ≤ 3 := by
        rcases neg_one_pow_eq_or ℝ n with h | h <;> dsimp [f] <;> linarith
      dsimp [g]
      rw [one_div, one_div]
      exact inv_anti₀ (hf_pos n) hfn_le
    have hlim := ge_of_tendsto h0 (Eventually.of_forall hle)
    norm_num at hlim
  rcases lt_trichotomy (v f) (v g) with hlt | heq | hgt
  · exact hno_lim ⟨0, hspec.2.mp hlt⟩
  · rcases hspec.1.mp heq with ⟨c, _, hc⟩
    exact hno_lim ⟨c, hc⟩
  · exact hno_inv (hspec_rev.2.mp hgt)
