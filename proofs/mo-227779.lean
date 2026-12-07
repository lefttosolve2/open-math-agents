import OMAStatements.S_mo_227779

open Set Filter Topology
open OMA.S_mo_227779

private lemma realization_insert (p : ℝ × ℝ) (s : Finset (ℝ × ℝ)) :
    realization (insert p s) = Icc p.1 p.2 ∪ realization s := by
  ext x
  simp only [realization, Set.mem_iUnion, Set.mem_union, Set.mem_Icc,
    Finset.mem_coe, Finset.mem_insert, exists_prop]
  constructor
  · rintro ⟨q, hqmem, hx⟩
    rcases hqmem with rfl | hq
    · exact Or.inl hx
    · exact Or.inr ⟨q, hq, hx⟩
  · rintro (hx | ⟨q, hq, hx⟩)
    · exact ⟨p, Or.inl rfl, hx⟩
    · exact ⟨q, Or.inr hq, hx⟩

private lemma realization_isClosed (cells : Finset (ℝ × ℝ)) :
    IsClosed (realization cells) := by
  induction cells using Finset.induction_on with
  | empty => simp [realization]
  | insert p s _h ih =>
      rw [realization_insert p s]
      exact isClosed_Icc.union ih

theorem OMA.solution : type_of% @OMA.S_mo_227779.main := by
  refine ⟨Ioo (0 : ℝ) 1, isOpen_Ioo, ?_, ?_, ?_⟩
  · exact ⟨(1 / 2 : ℝ), by constructor <;> norm_num⟩
  · intro x hx
    exact ⟨le_of_lt hx.1, le_of_lt hx.2⟩
  · intro _subdivision subcomplex _hreal _hsub
    rintro ⟨r, hcont, hrange, hUsub, hfix⟩
    have hclosed : IsClosed (realization subcomplex) := realization_isClosed subcomplex
    have hclosure : closure (Ioo (0 : ℝ) 1) ⊆ realization subcomplex :=
      closure_minimal hUsub hclosed
    have h0closure : (0 : ℝ) ∈ closure (Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num)]
      exact ⟨le_rfl, by norm_num⟩
    have h0 : (0 : ℝ) ∈ realization subcomplex := hclosure h0closure
    let p : realization subcomplex := ⟨0, h0⟩
    let s : ℕ → ℝ := fun n => (1 : ℝ) / (n + 2)
    have hs_tendsto : Tendsto s atTop (𝓝 0) := by
      have hbase : Tendsto (fun n : ℕ => (((n + 2 : ℕ) : ℝ))) atTop atTop :=
        tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      have hinv : Tendsto (fun y : ℝ => y⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
      have hs : Tendsto (fun n : ℕ => ((((n + 2 : ℕ) : ℝ)))⁻¹) atTop (𝓝 0) :=
        hinv.comp hbase
      have heq : s = fun n : ℕ => ((((n + 2 : ℕ) : ℝ)))⁻¹ := by
        funext n; simp [s, one_div]
      rw [heq]; exact hs
    have hsU : ∀ n, s n ∈ Ioo (0 : ℝ) 1 := by
      intro n
      dsimp [s]
      constructor
      · positivity
      · rw [div_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 2)]
        have hn : (0 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.zero_le n
        linarith
    have hmem : ∀ n, s n ∈ realization subcomplex := fun n => hUsub (hsU n)
    let x : ℕ → realization subcomplex := fun n => ⟨s n, hmem n⟩
    have hx_tendsto : Tendsto x atTop (𝓝 p) := by
      rw [tendsto_subtype_rng]
      simpa [x, p] using hs_tendsto
    have hct : ContinuousAt r p := hcont.continuousAt
    have hr_tendsto1 : Tendsto (fun n => r (x n)) atTop (𝓝 (r p)) :=
      hct.tendsto.comp hx_tendsto
    have hr_tendsto2 : Tendsto (fun n => r (x n)) atTop (𝓝 0) := by
      have heq : (fun n => r (x n)) = s := by
        funext n
        have h := hfix (x n) (by simpa [x] using hsU n)
        simpa [x] using h
      rw [heq]; exact hs_tendsto
    have hrp0 : r p = 0 := tendsto_nhds_unique hr_tendsto1 hr_tendsto2
    have hrpU : r p ∈ Ioo (0 : ℝ) 1 := hrange (mem_range_self p)
    rw [hrp0] at hrpU
    exact (lt_irrefl (0 : ℝ)) hrpU.1
