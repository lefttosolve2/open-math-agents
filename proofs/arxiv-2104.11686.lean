import OMAStatements.S_arxiv_2104_11686
import Mathlib

open OMA.S_arxiv_2104_11686 MeasureTheory intervalIntegral

theorem hI (p z : ℝ) (hp : 0 < p) (a b : ℝ) :
    IntervalIntegrable (fun t => (z - t) ^ (p - 1)) volume a b := by
  have h := (intervalIntegrable_rpow' (a := z - a) (b := z - b) (r := p - 1) (by linarith)).comp_sub_left z
  simpa using h

theorem piece (p z σ : ℝ) (hp : 0 < p) (hσ : 0 ≤ σ) (hσz : σ ≤ z) :
    IntervalIntegrable (fun t => (z - t) ^ (p - 1) * (if σ < t then (1 : ℝ) else 0)) volume 0 z ∧
    (∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * (if σ < t then (1 : ℝ) else 0)) = (z - σ) ^ p / p := by
  set g := fun t => (z - t) ^ (p - 1) * (if σ < t then (1 : ℝ) else 0) with hg
  have e1 : Set.EqOn g (fun _ => (0 : ℝ)) (Set.uIoc 0 σ) := by
    intro t ht
    rw [Set.uIoc_of_le hσ] at ht
    have : ¬ σ < t := not_lt.mpr ht.2
    simp [hg, this]
  have e2 : Set.EqOn g (fun t => (z - t) ^ (p - 1)) (Set.uIoc σ z) := by
    intro t ht
    rw [Set.uIoc_of_le hσz] at ht
    simp [hg, ht.1]
  have i1 : IntervalIntegrable g volume 0 σ :=
    (intervalIntegrable_congr e1).mpr intervalIntegrable_const
  have i2 : IntervalIntegrable g volume σ z :=
    (intervalIntegrable_congr e2).mpr (hI p z hp σ z)
  refine ⟨i1.trans i2, ?_⟩
  rw [← integral_add_adjacent_intervals i1 i2]
  have v1 : (∫ t in (0 : ℝ)..σ, g t) = 0 := by
    rw [intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => e1 ht))]
    simp
  have v2 : (∫ t in σ..z, g t) = ∫ t in σ..z, (z - t) ^ (p - 1) :=
    intervalIntegral.integral_congr_ae (Filter.Eventually.of_forall (fun t ht => e2 ht))
  rw [v1, v2, zero_add, integral_comp_sub_left (fun u => u ^ (p - 1)) z, sub_self,
    integral_rpow (Or.inl (by linarith))]
  have hp1 : p - 1 + 1 = p := by ring
  rw [hp1, Real.zero_rpow hp.ne', sub_zero]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  intro σ hσ hfin p z hp hz
  set S := (hfin z).toFinset with hS
  have hmem : ∀ j, j ∈ S ↔ σ j < z := by intro j; simp [hS]
  have hL : (∑' j, (max (z - σ j) 0) ^ p) = ∑ j ∈ S, (z - σ j) ^ p := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl (fun j hj => ?_)
      rw [max_eq_left (by linarith [(hmem j).mp hj])]
    · intro j hj
      have : ¬ σ j < z := fun h => hj ((hmem j).mpr h)
      rw [max_eq_right (by linarith [not_lt.mp this]), Real.zero_rpow hp.ne']
  have hcount : ∀ t, t ≤ z → spectralCount σ t = ∑ j ∈ S, (if σ j < t then (1 : ℝ) else 0) := by
    intro t ht
    unfold spectralCount
    rw [tsum_eq_sum (s := S)]
    intro j hj
    have : ¬ σ j < z := fun h => hj ((hmem j).mpr h)
    have : ¬ σ j < t := fun h => this (lt_of_lt_of_le h ht)
    simp [this]
  have hR : (∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * spectralCount σ t)
      = ∫ t in (0 : ℝ)..z, ∑ j ∈ S, (z - t) ^ (p - 1) * (if σ j < t then (1 : ℝ) else 0) := by
    apply intervalIntegral.integral_congr_ae
    refine Filter.Eventually.of_forall (fun t ht => ?_)
    rw [Set.uIoc_of_le hz.le] at ht
    rw [hcount t ht.2, Finset.mul_sum]
  rw [hL, hR, integral_finsetSum (fun j hj => (piece p z (σ j) hp (hσ j)
    ((hmem j).mp hj).le).1), Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [(piece p z (σ j) hp (hσ j) ((hmem j).mp hj).le).2]
  field_simp
