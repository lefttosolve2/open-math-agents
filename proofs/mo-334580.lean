import OMAStatements.S_mo_334580
import Mathlib

open OMA.S_mo_334580

private def f1Normal : Fin 4 → Fin 2 → ℤ :=
  ![![0, 1], ![1, 0], ![-1, -1], ![1, 1]]

private def f1Rhs : Fin 4 → ℝ :=
  ![0, 0, -2, 1]

private def f1Polytope : Set (Fin 2 → ℝ) :=
  halfSpacePolytope f1Normal f1Rhs

private lemma mem_f1Polytope (x : Fin 2 → ℝ) :
    x ∈ f1Polytope ↔ 0 ≤ x 1 ∧ 0 ≤ x 0 ∧ x 0 + x 1 ≤ 2 ∧ 1 ≤ x 0 + x 1 := by
  constructor
  · intro hx
    have h0 := hx 0
    have h1 := hx 1
    have h2 := hx 2
    have h3 := hx 3
    simp [Fin.sum_univ_two, f1Normal, f1Rhs] at h0 h1 h2 h3
    exact ⟨h0, h1, by linarith, h3⟩
  · intro ⟨h0, h1, h2, h3⟩ i
    fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs] <;> linarith

private lemma f1Compact : IsCompact f1Polytope := by
  have hclosed : IsClosed f1Polytope := by
    have heq : f1Polytope =
        ⋂ i : Fin 4, { x : Fin 2 → ℝ | f1Rhs i ≤ ∑ j : Fin 2, (f1Normal i j : ℝ) * x j } := by
      ext x
      simp [f1Polytope, halfSpacePolytope]
    rw [heq]
    refine isClosed_iInter fun i => isClosed_le continuous_const ?_
    fun_prop
  have hsub : f1Polytope ⊆ Set.Icc (fun _ : Fin 2 => (0 : ℝ)) (fun _ : Fin 2 => 2) := by
    intro x hx
    rw [mem_f1Polytope] at hx
    constructor <;> intro j <;> fin_cases j <;> dsimp <;> linarith
  exact isCompact_Icc.of_isClosed_subset hclosed hsub

private lemma f1NonemptyInterior :
    ∃ x : Fin 2 → ℝ, ∀ i : Fin 4, f1Rhs i < ∑ j : Fin 2, (f1Normal i j : ℝ) * x j := by
  refine ⟨![(3 : ℝ) / 4, 3 / 4], fun i => ?_⟩
  fin_cases i <;>
    simp [Fin.sum_univ_two, f1Normal, f1Rhs] <;>
    norm_num

private lemma f1Irredundant :
    ∀ i : Fin 4, ∃ x : Fin 2 → ℝ,
      (∑ j : Fin 2, (f1Normal i j : ℝ) * x j = f1Rhs i) ∧
      (∀ k : Fin 4, k ≠ i → f1Rhs k < ∑ j : Fin 2, (f1Normal k j : ℝ) * x j) := by
  intro i
  fin_cases i
  · refine ⟨![(3 : ℝ) / 2, 0], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · fin_cases k
      · exact absurd rfl hk
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
  · refine ⟨![0, (3 : ℝ) / 2], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · fin_cases k
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · exact absurd rfl hk
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
  · refine ⟨![(1 : ℝ), 1], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
    · fin_cases k
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · exact absurd rfl hk
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
  · refine ⟨![(1 : ℝ) / 2, 1 / 2], ?_, fun k hk => ?_⟩
    · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
    · fin_cases k
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]
      · simp [Fin.sum_univ_two, f1Normal, f1Rhs]; norm_num
      · exact absurd rfl hk

private lemma f1Extreme_cases {p : Fin 2 → ℝ} (hp : p ∈ f1Polytope.extremePoints ℝ) :
    p = ![1, 0] ∨ p = ![2, 0] ∨ p = ![0, 2] ∨ p = ![0, 1] := by
  obtain ⟨hmem, hext⟩ := mem_extremePoints_iff_left.mp hp
  obtain ⟨hy0, hx0, hsum2, hsum1⟩ := (mem_f1Polytope p).mp hmem
  have key : p 0 + p 1 = 1 ∨ p 0 + p 1 = 2 := by
    by_contra hc
    rw [not_or] at hc
    have h1 : 1 < p 0 + p 1 := lt_of_le_of_ne hsum1 (Ne.symm hc.1)
    have h2 : p 0 + p 1 < 2 := lt_of_le_of_ne hsum2 hc.2
    set s := p 0 + p 1 with hs
    have hsp : 0 < s := by linarith
    have e1 : 2 * p 0 / s + 2 * p 1 / s = 2 := by
      field_simp
      linarith
    have e2 : p 0 / s + p 1 / s = 1 := by
      field_simp
      linarith
    have memu : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 1 ≤ x + y → x + y ≤ 2 →
        (![x, y] : Fin 2 → ℝ) ∈ f1Polytope := by
      intro x y hx hy hl hu
      rw [mem_f1Polytope]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hy, hx, hu, hl⟩
    have hu : (![2 * p 0 / s, 2 * p 1 / s] : Fin 2 → ℝ) ∈ f1Polytope := by
      refine memu _ _ (by apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith) ?_ ?_ <;> linarith
    have hv : (![p 0 / s, p 1 / s] : Fin 2 → ℝ) ∈ f1Polytope := by
      refine memu _ _ (by apply div_nonneg <;> linarith) (by apply div_nonneg <;> linarith) ?_ ?_ <;> linarith
    have hseg : p ∈ openSegment ℝ ![2 * p 0 / s, 2 * p 1 / s] ![p 0 / s, p 1 / s] := by
      refine ⟨s - 1, 2 - s, by linarith, by linarith, by ring, ?_⟩
      ext j
      fin_cases j <;> simp <;> field_simp <;> ring
    have huv := hext _ hu _ hv hseg
    have h0 : p 0 = 0 := by
      have h := congrFun huv 0
      simp at h
      field_simp at h
      nlinarith
    have h1' : p 1 = 0 := by
      have h := congrFun huv 1
      simp at h
      field_simp at h
      nlinarith
    linarith
  have h10 : (![1, 0] : Fin 2 → ℝ) ∈ f1Polytope := by
    rw [mem_f1Polytope]; norm_num
  have h01 : (![0, 1] : Fin 2 → ℝ) ∈ f1Polytope := by
    rw [mem_f1Polytope]; norm_num
  have h20 : (![2, 0] : Fin 2 → ℝ) ∈ f1Polytope := by
    rw [mem_f1Polytope]; norm_num
  have h02 : (![0, 2] : Fin 2 → ℝ) ∈ f1Polytope := by
    rw [mem_f1Polytope]; norm_num
  rcases key with hs | hs
  · by_cases hx : p 0 = 0
    · right; right; right
      ext j; fin_cases j <;> simp [hx] <;> linarith
    · by_cases hy : p 1 = 0
      · left
        ext j; fin_cases j <;> simp [hy] <;> linarith
      · exfalso
        have hp0 : 0 < p 0 := lt_of_le_of_ne hx0 (Ne.symm hx)
        have hp1 : 0 < p 1 := lt_of_le_of_ne hy0 (Ne.symm hy)
        have hseg : p ∈ openSegment ℝ ![1, 0] ![0, 1] := by
          refine ⟨p 0, p 1, hp0, hp1, by linarith, ?_⟩
          ext j; fin_cases j <;> simp <;> ring
        have h := congrFun (hext _ h10 _ h01 hseg) 0
        simp at h
        linarith
  · by_cases hx : p 0 = 0
    · right; right; left
      ext j; fin_cases j <;> simp [hx] <;> linarith
    · by_cases hy : p 1 = 0
      · right; left
        ext j; fin_cases j <;> simp [hy] <;> linarith
      · exfalso
        have hp0 : 0 < p 0 := lt_of_le_of_ne hx0 (Ne.symm hx)
        have hp1 : 0 < p 1 := lt_of_le_of_ne hy0 (Ne.symm hy)
        have hseg : p ∈ openSegment ℝ ![2, 0] ![0, 2] := by
          refine ⟨p 0 / 2, p 1 / 2, by linarith, by linarith, by linarith, ?_⟩
          ext j; fin_cases j <;> simp <;> field_simp <;> ring
        have h := congrFun (hext _ h20 _ h02 hseg) 0
        simp at h
        linarith
private lemma f1DelzantCond :
    ∀ p ∈ f1Polytope.extremePoints ℝ,
      ∃ idx : Fin 2 ↪ Fin 4,
        (∀ i : Fin 4,
          (∑ j : Fin 2, (f1Normal i j : ℝ) * p j = f1Rhs i) ↔ i ∈ Set.range idx) ∧
        IsUnit (Matrix.of (fun k j : Fin 2 => f1Normal (idx k) j)).det := by
  intro p hp
  rcases f1Extreme_cases hp with rfl | rfl | rfl | rfl
  · refine ⟨⟨![0, 3], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]
  · refine ⟨⟨![0, 2], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]
  · refine ⟨⟨![1, 2], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]
  · refine ⟨⟨![1, 3], by decide⟩, fun i => ?_, ?_⟩
    · fin_cases i <;> simp [Fin.sum_univ_two, f1Normal, f1Rhs]
    · simp [Matrix.det_fin_two, f1Normal]

private def f1Delzant : DelzantPolytope 2 4 where
  dim_pos := by norm_num
  normal := f1Normal
  rhs := f1Rhs
  compact := f1Compact
  nonempty_interior := f1NonemptyInterior
  irredundant := f1Irredundant
  delzant := f1DelzantCond

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_334580.main) := by
  intro h
  have h2 := h 2 4 f1Delzant
  have h1 : 1 ∈ positiveChernValues f1Delzant := by
    refine ⟨by norm_num, ![1, 1, 0, -1], ?_, ?_⟩
    · intro j
      fin_cases j <;> decide
    · decide
  have hle : minimalChernNumber f1Delzant ≤ 1 := Nat.sInf_le h1
  omega
