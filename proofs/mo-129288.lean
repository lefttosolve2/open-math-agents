import OMAStatements.S_mo_129288

open Filter
open scoped Topology

private lemma tendsto_two_mul_atTop : Tendsto (fun n : ℕ => 2 * n) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun n hn => ?_⟩
  omega

private lemma tendsto_two_mul_add_one_atTop : Tendsto (fun n : ℕ => 2 * n + 1) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨b, fun n hn => ?_⟩
  omega

private lemma not_tendsto_alt {a b : ℝ} (hab : a ≠ b) :
    ¬ ∃ L : ℝ, Tendsto (fun n : ℕ => if Even n then a else b) atTop (𝓝 L) := by
  rintro ⟨L, hL⟩
  let u : ℕ → ℝ := fun n => if Even n then a else b
  have hL' : Tendsto u atTop (𝓝 L) := by
    simpa [u] using hL
  have h_even_eq : ∀ n, u (2 * n) = a := by
    intro n
    have hn : Even (2 * n) := ⟨n, by omega⟩
    dsimp [u]
    rw [if_pos hn]
  have h_odd_eq : ∀ n, u (2 * n + 1) = b := by
    intro n
    have hnot : ¬ Even (2 * n + 1) := by
      intro h
      rcases h with ⟨k, hk⟩
      omega
    dsimp [u]
    rw [if_neg hnot]
  have h_even : Tendsto (fun n : ℕ => u (2 * n)) atTop (𝓝 L) :=
    hL'.comp tendsto_two_mul_atTop
  have h_even_const : Tendsto (fun n : ℕ => a) atTop (𝓝 L) := by
    simpa [h_even_eq] using h_even
  have h_odd : Tendsto (fun n : ℕ => u (2 * n + 1)) atTop (𝓝 L) :=
    hL'.comp tendsto_two_mul_add_one_atTop
  have h_odd_const : Tendsto (fun n : ℕ => b) atTop (𝓝 L) := by
    simpa [h_odd_eq] using h_odd
  have hLa : L = a := tendsto_nhds_unique h_even_const tendsto_const_nhds
  have hLb : L = b := tendsto_nhds_unique h_odd_const tendsto_const_nhds
  exact hab (hLa.symm.trans hLb)

theorem OMA.solution : type_of% @OMA.S_mo_129288.main := by
  intro Γ _
  rintro ⟨v, hv⟩
  let f : ℕ → ℝ := fun _ => 1
  let g : ℕ → ℝ := fun n => if Even n then 1 else 2
  have hf : ∀ n, 0 < f n := by
    intro n
    simp [f]
  have hg : ∀ n, 0 < g n := by
    intro n
    by_cases hn : Even n
    · simp [g, hn]
    · simp [g, hn]
  have hratio : (fun n => f n / g n) = (fun n => if Even n then (1 : ℝ) else 1 / 2) := by
    funext n
    by_cases hn : Even n
    · simp [f, g, hn]
    · simp [f, g, hn]
  have hratio' : (fun n => g n / f n) = (fun n => if Even n then (1 : ℝ) else 2) := by
    funext n
    by_cases hn : Even n
    · simp [f, g, hn]
    · simp [f, g, hn]
  have hno_fg : ¬ ∃ c : ℝ, Tendsto (fun n => f n / g n) atTop (𝓝 c) := by
    rw [hratio]
    exact not_tendsto_alt (by norm_num : (1 : ℝ) ≠ 1 / 2)
  have hno_gf : ¬ ∃ c : ℝ, Tendsto (fun n => g n / f n) atTop (𝓝 c) := by
    rw [hratio']
    exact not_tendsto_alt (by norm_num : (1 : ℝ) ≠ 2)
  have hfg := hv f g hf hg
  rcases lt_trichotomy (v f) (v g) with hlt | heq | hgt
  · have ht : Tendsto (fun n => f n / g n) atTop (𝓝 0) := hfg.2.mp hlt
    exact hno_fg ⟨0, ht⟩
  · rcases hfg.1.mp heq with ⟨c, hcne, hc⟩
    exact hno_fg ⟨c, hc⟩
  · have hgf := hv g f hg hf
    have ht : Tendsto (fun n => g n / f n) atTop (𝓝 0) := hgf.2.mp hgt
    exact hno_gf ⟨0, ht⟩
