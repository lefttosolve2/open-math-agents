import OMAStatements.S_mo_478074
import Mathlib

open MeasureTheory Filter
open OMA.S_mo_478074

lemma OMA.total_tendsto (x : Path) (h : ∀ m, ∃ i, m ≤ i ∧ x i = true) :
    Tendsto (total x) atTop atTop := by
  have hmono : Monotone (total x) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset (Finset.range_mono hab)
  refine tendsto_atTop_atTop_of_monotone hmono ?_
  intro b
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨a, ha⟩ := ih
    obtain ⟨i, hi, hxi⟩ := h a
    refine ⟨i + 1, ?_⟩
    have h1 : total x (i + 1) = total x i + 1 := by
      unfold total
      rw [Finset.sum_range_succ, if_pos hxi]
    have h2 := hmono hi
    omega

lemma OMA.pt_null (σ : ℝ → ℝ) (hmono : Monotone σ) (h01 : ∀ t, 0 < σ t ∧ σ t < 1)
    (μ : Measure Path) [IsProbabilityMeasure μ]
    (hyp : ∀ x n, μ.real (cylinder x (n+1)) = μ.real (cylinder x n) *
      (if x n then σ (theta σ x n) else 1 - σ (theta σ x n)))
    (x : Path) (m : ℕ) (hm : ∀ i, m ≤ i → x i = false) : μ {x} = 0 := by
  have hc := h01 (theta σ x m)
  have hθ : ∀ j, theta σ x m ≤ theta σ x (m + j) := by
    intro j
    induction j with
    | zero => exact le_rfl
    | succ j ih =>
      have e : theta σ x (m + (j + 1)) = theta σ x (m + j) +
          2 * (σ (theta σ x (m + j)) - (if x (m + j) then 1 else 0)) := rfl
      rw [e, hm (m + j) (by omega)]
      simp only [Bool.false_eq_true, ↓reduceIte]
      linarith [(h01 (theta σ x (m + j))).1]
  have hσc : ∀ j, σ (theta σ x m) ≤ σ (theta σ x (m + j)) := fun j => hmono (hθ j)
  have hcyl : ∀ j, μ.real (cylinder x (m + j)) ≤ (1 - σ (theta σ x m)) ^ j := by
    intro j
    induction j with
    | zero => simpa using measureReal_le_one
    | succ j ih =>
      have e := hyp x (m + j)
      rw [hm (m + j) (by omega)] at e
      simp only [Bool.false_eq_true, ↓reduceIte] at e
      have e' : μ.real (cylinder x (m + (j + 1))) =
          μ.real (cylinder x (m + j)) * (1 - σ (theta σ x (m + j))) := e
      rw [e', pow_succ]
      exact mul_le_mul ih (by linarith [hσc j]) (by linarith [(h01 (theta σ x (m + j))).2])
        (pow_nonneg (by linarith) _)
  have hpt : ∀ j, μ.real {x} ≤ (1 - σ (theta σ x m)) ^ j := by
    intro j
    refine le_trans (measureReal_mono ?_) (hcyl j)
    intro y hy
    rw [Set.mem_singleton_iff] at hy
    subst hy
    intro i _
    rfl
  have hlim : Tendsto (fun j : ℕ => (1 - σ (theta σ x m)) ^ j) atTop (nhds 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  have h0 : μ.real {x} ≤ 0 := ge_of_tendsto' hlim hpt
  have h1 : μ.real {x} = 0 := le_antisymm h0 measureReal_nonneg
  exact (measureReal_eq_zero_iff).1 h1

theorem OMA.solution : type_of% @OMA.S_mo_478074.main := by
  intro σ hmono h01 μ _ hyp
  rw [ae_iff]
  have hsub : {x : Path | ¬ Tendsto (total x) atTop atTop} ⊆
      ⋃ s : Finset ℕ, {(fun i => decide (i ∈ s) : Path)} := by
    intro x hx
    by_contra hnot
    apply hx
    apply OMA.total_tendsto
    by_contra hcon
    push Not at hcon
    obtain ⟨m, hm⟩ := hcon
    apply hnot
    simp only [Set.mem_iUnion, Set.mem_singleton_iff]
    refine ⟨(Finset.range m).filter (fun i => x i = true), ?_⟩
    funext i
    by_cases hi : i < m
    · simp [hi]
    · have := hm i (not_lt.1 hi)
      simp [hi, this]
  refine measure_mono_null hsub ?_
  rw [measure_iUnion_null_iff]
  intro s
  apply OMA.pt_null σ hmono h01 μ hyp _ (s.sup id + 1)
  intro i hi
  have : i ∉ s := by
    intro his
    have := Finset.le_sup (f := id) his
    simp only [id] at this
    omega
  simp [this]
