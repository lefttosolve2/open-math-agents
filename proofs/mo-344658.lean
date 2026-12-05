import OMAStatements.S_mo_344658
import Mathlib

open Finset Set OMA.S_mo_344658

-- Gibbs variational principle: upper bound on the simplex, via log x <= x - 1 termwise.
theorem OMA.aux344658_upper {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε)
    (y p : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι) :
    entropyValue ε y p ≤ ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  obtain ⟨hp0, hp1⟩ := hp
  have hZpos : 0 < ∑ i, Real.exp (y i / ε) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  generalize hZ : ∑ i, Real.exp (y i / ε) = Z at hZpos ⊢
  have key : ∀ i, p i * y i - ε * (p i * Real.log (p i)) ≤
      ε * (p i * Real.log Z) + ε * (Real.exp (y i / ε) / Z - p i) := by
    intro i
    rcases (hp0 i).eq_or_lt with h | h
    · rw [← h]
      have : 0 ≤ ε * (Real.exp (y i / ε) / Z) := by positivity
      simpa using this
    · have hx : 0 < Real.exp (y i / ε) / (p i * Z) := by positivity
      have h1 := Real.log_le_sub_one_of_pos hx
      rw [Real.log_div (Real.exp_pos _).ne' (mul_pos h hZpos).ne', Real.log_exp,
        Real.log_mul h.ne' hZpos.ne'] at h1
      have h2 : p i * (y i / ε - (Real.log (p i) + Real.log Z)) ≤
          p i * (Real.exp (y i / ε) / (p i * Z) - 1) := mul_le_mul_of_nonneg_left h1 h.le
      have h3 : p i * (Real.exp (y i / ε) / (p i * Z) - 1) = Real.exp (y i / ε) / Z - p i := by
        field_simp
      have h4 : ε * (p i * (y i / ε - (Real.log (p i) + Real.log Z))) =
          p i * y i - ε * (p i * Real.log (p i)) - ε * (p i * Real.log Z) := by
        field_simp
        ring
      have h5 := mul_le_mul_of_nonneg_left (h2.trans_eq h3) hε.le
      rw [h4] at h5
      linarith
  unfold entropyValue
  calc ∑ i, (p i * y i - ε * (p i * Real.log (p i)))
      ≤ ∑ i, (ε * (p i * Real.log Z) + ε * (Real.exp (y i / ε) / Z - p i)) :=
        Finset.sum_le_sum (fun i _ => key i)
    _ = ε * Real.log Z := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul,
        Finset.sum_sub_distrib, ← Finset.sum_div, hp1, hZ, div_self hZpos.ne']
      ring

-- The softmax point attains the bound.
theorem OMA.aux344658_attain {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε)
    (y : ι → ℝ) :
    ∃ q ∈ stdSimplex ℝ ι, entropyValue ε y q = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  have hZpos : 0 < ∑ i, Real.exp (y i / ε) :=
    Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  generalize hZ : ∑ i, Real.exp (y i / ε) = Z at hZpos ⊢
  refine ⟨fun i => Real.exp (y i / ε) / Z, ⟨fun i => by positivity, ?_⟩, ?_⟩
  · rw [← Finset.sum_div, hZ, div_self hZpos.ne']
  · unfold entropyValue
    have key : ∀ i, Real.exp (y i / ε) / Z * y i -
        ε * (Real.exp (y i / ε) / Z * Real.log (Real.exp (y i / ε) / Z)) =
        ε * Real.log Z * (Real.exp (y i / ε) / Z) := by
      intro i
      rw [Real.log_div (Real.exp_pos _).ne' hZpos.ne', Real.log_exp]
      field_simp
      ring
    rw [Finset.sum_congr rfl (fun i _ => key i), ← Finset.mul_sum, ← Finset.sum_div, hZ,
      div_self hZpos.ne', mul_one]

theorem OMA.aux344658_eq {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε)
    (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  unfold entropyConjugate
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨q, hq, hqe⟩ := OMA.aux344658_attain ε hε y
    exact ⟨q, hq, hqe⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact OMA.aux344658_upper ε hε y p hp

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  refine ⟨fun y => OMA.aux344658_eq ε hε y, ?_⟩
  have h : entropyConjugate (ι := ι) ε =
      fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext (fun y => OMA.aux344658_eq ε hε y)
  rw [h]
  apply ContDiff.mul contDiff_const
  apply ContDiff.log
  · apply ContDiff.sum
    intro i _
    exact ((contDiff_apply ℝ ℝ i).div_const ε).exp
  · intro y
    exact (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
