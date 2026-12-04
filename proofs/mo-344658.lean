import OMAStatements.S_mo_344658

-- Credit: @Oceanswave

/-!
# Log-sum-exp formula and smoothness of the entropic conjugate (MathOverflow 344658)

For a finite nonempty index type `ι`, `ε > 0`, and `y : ι → ℝ`, let
`Z = ∑ i, Real.exp (y i / ε)` and `q i = Real.exp (y i / ε) / Z`.
Then `q ∈ stdSimplex ℝ ι` and `entropyValue ε y q = ε * Real.log Z`.
For any `p ∈ stdSimplex ℝ ι`, applying `Real.log (q i / p i) ≤ q i / p i - 1`
coordinatewise (when `p i > 0`, and `0 ≤ ε * q i` when `p i = 0`) and summing
over `i` shows `entropyValue ε y p ≤ ε * Real.log Z`. Hence
`entropyConjugate ε y = ε * Real.log Z`, which is `ContDiff ℝ ⊤` as a finite
composition of smooth maps with strictly positive log argument.
-/

namespace OMA.P_mo_344658

open Finset Set OMA.S_mo_344658

private lemma sum_exp_pos {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (y : ι → ℝ) :
    0 < ∑ i : ι, Real.exp (y i / ε) :=
  Finset.sum_pos (fun i _ => Real.exp_pos (y i / ε)) Finset.univ_nonempty

private lemma conjugate_eq {ι : Type} [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 < ε)
    (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i : ι, Real.exp (y i / ε)) := by
  set Z : ℝ := ∑ i : ι, Real.exp (y i / ε) with hZ_def
  have hZ : 0 < Z := sum_exp_pos ε y
  let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ
  have hq_sum : ∑ i : ι, q i = 1 := by
    simp only [q, ← Finset.sum_div, ← hZ_def]
    exact div_self hZ.ne'
  have hq_mem : q ∈ stdSimplex ℝ ι := ⟨fun i => (hq_pos i).le, hq_sum⟩
  have hq_log : ∀ i, Real.log (q i) = y i / ε - Real.log Z := fun i => by
    simp only [q]
    rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
  have hq_val : entropyValue ε y q = ε * Real.log Z := by
    unfold entropyValue
    have hterm : ∀ i : ι, q i * y i - ε * (q i * Real.log (q i)) = (ε * Real.log Z) * q i := by
      intro i
      rw [hq_log i]
      have hmul : y i / ε * ε = y i := div_mul_cancel₀ _ hε.ne'
      calc
        q i * y i - ε * (q i * (y i / ε - Real.log Z))
            = q i * y i - q i * (y i / ε * ε) + (ε * Real.log Z) * q i := by ring
        _ = (ε * Real.log Z) * q i := by rw [hmul]; ring
    simp_rw [hterm]
    rw [← Finset.mul_sum, hq_sum, mul_one]
  have hle : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
    rintro p ⟨hp_nonneg, hp_sum⟩
    have hcoord : ∀ i : ι,
        p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z) ≤
          ε * (q i - p i) := by
      intro i
      rcases (hp_nonneg i).eq_or_lt with hpi0 | hpi_pos
      · rw [← hpi0]
        have : 0 ≤ ε * q i := mul_nonneg hε.le (hq_pos i).le
        simp only [zero_mul, sub_zero]
        linarith
      · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpi_pos)
        rw [Real.log_div (hq_pos i).ne' hpi_pos.ne', hq_log i] at hlog
        have hmul := mul_le_mul_of_nonneg_left hlog (mul_pos hε hpi_pos).le
        have h1 : ε * p i * (y i / ε - Real.log Z - Real.log (p i)) =
            p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z) := by
          have hm : y i / ε * ε = y i := div_mul_cancel₀ _ hε.ne'
          calc
            ε * p i * (y i / ε - Real.log Z - Real.log (p i))
                = p i * (y i / ε * ε) - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z) := by
                  ring
            _ = p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z) := by rw [hm]
        have h2 : ε * p i * (q i / p i - 1) = ε * (q i - p i) := by
          have hm : q i / p i * p i = q i := div_mul_cancel₀ _ hpi_pos.ne'
          calc
            ε * p i * (q i / p i - 1) = ε * (q i / p i * p i) - ε * p i := by ring
            _ = ε * (q i - p i) := by rw [hm]; ring
        linarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hcoord i
    have hlhs : ∑ i : ι, (p i * y i - ε * (p i * Real.log (p i)) - p i * (ε * Real.log Z)) =
        entropyValue ε y p - ε * Real.log Z := by
      unfold entropyValue
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hp_sum, one_mul]
    have hrhs : ∑ i : ι, ε * (q i - p i) = 0 := by
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, hq_sum, hp_sum, sub_self, mul_zero]
    linarith
  unfold entropyConjugate
  apply le_antisymm
  · refine csSup_le ⟨entropyValue ε y q, ⟨q, hq_mem, rfl⟩⟩ ?_
    rintro _ ⟨p, hp, rfl⟩
    exact hle p hp
  · refine le_csSup ?_ ⟨q, hq_mem, hq_val⟩
    refine ⟨ε * Real.log Z, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hle p hp

private lemma conjugate_smooth {ι : Type} [Fintype ι] [Nonempty ι] {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ⊤ (entropyConjugate (ι := ι) ε) := by
  have heq : entropyConjugate (ι := ι) ε =
      fun y : ι → ℝ => ε * Real.log (∑ i : ι, Real.exp (y i / ε)) :=
    funext (conjugate_eq hε)
  rw [heq]
  refine contDiff_const.mul (ContDiff.log ?_ fun y => (sum_exp_pos ε y).ne')
  exact ContDiff.sum fun i _ => ((contDiff_apply ℝ ℝ i).div_const ε).exp

end OMA.P_mo_344658

theorem OMA.solution : type_of% @OMA.S_mo_344658.main :=
  fun _ _ _ _ hε => ⟨OMA.P_mo_344658.conjugate_eq hε, OMA.P_mo_344658.conjugate_smooth hε⟩
