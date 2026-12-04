import OMAStatements.S_mo_344658
import Mathlib

namespace Mo344658Proof

open OMA.S_mo_344658

lemma entropyConjugate_eq {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε) (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  let Z : ℝ := ∑ i, Real.exp (y i / ε)
  have hZ : 0 < Z := Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
  have hq_pos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) hZ
  have hq_mem : q ∈ stdSimplex ℝ ι := by
    refine ⟨fun i => (hq_pos i).le, ?_⟩
    simp only [q, ← Finset.sum_div]
    exact div_self hZ.ne'
  have hq_val : entropyValue ε y q = ε * Real.log Z := by
    unfold entropyValue
    have hterm : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = q i * (ε * Real.log Z) := by
      intro i
      dsimp only [q]
      rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
      field_simp [hε.ne']
      ring
    simp_rw [hterm]
    rw [← Finset.sum_mul, hq_mem.2, one_mul]
  have hle : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
    intro p hp
    have hdiff : entropyValue ε y p - ε * Real.log Z =
        ε * ∑ i, (p i * Real.log (q i) - p i * Real.log (p i)) := by
      unfold entropyValue
      have hsum_q : ∑ i, p i * Real.log (q i) = (∑ i, p i * (y i / ε)) - Real.log Z := by
        have ht : ∀ i, p i * Real.log (q i) = p i * (y i / ε) - p i * Real.log Z := by
          intro i
          dsimp only [q]
          rw [Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp]
          ring
        simp_rw [ht, Finset.sum_sub_distrib, ← Finset.sum_mul, hp.2, one_mul]
      have hrhs_eq : ∑ i, (p i * Real.log (q i) - p i * Real.log (p i)) =
          (∑ i, p i * (y i / ε)) - Real.log Z - ∑ i, p i * Real.log (p i) := by
        rw [Finset.sum_sub_distrib, hsum_q]
      rw [hrhs_eq]
      have hsum_y : ∑ i, (p i * y i - ε * (p i * Real.log (p i))) =
          (∑ i, p i * y i) - ε * ∑ i, p i * Real.log (p i) := by
        rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hsum_y]
      have hmul : ε * ∑ i, p i * (y i / ε) = ∑ i, p i * y i := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        field_simp [hε.ne']
      linarith
    have hsum_le : ∑ i, (p i * Real.log (q i) - p i * Real.log (p i)) ≤ 0 := by
      have hpt : ∀ i, p i * Real.log (q i) - p i * Real.log (p i) ≤ q i - p i := by
        intro i
        rcases eq_or_lt_of_le (hp.1 i) with hp0 | hp_pos
        · rw [← hp0]
          simp only [zero_mul, sub_zero]
          exact (hq_pos i).le
        · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hp_pos)
          rw [Real.log_div (hq_pos i).ne' hp_pos.ne'] at hlog
          have hmul := mul_le_mul_of_nonneg_left hlog hp_pos.le
          have hrhs : p i * (q i / p i - 1) = q i - p i := by
            field_simp [hp_pos.ne']
          linarith
      calc ∑ i, (p i * Real.log (q i) - p i * Real.log (p i))
          ≤ ∑ i, (q i - p i) := Finset.sum_le_sum fun i _ => hpt i
        _ = (∑ i, q i) - (∑ i, p i) := Finset.sum_sub_distrib _ _
        _ = 1 - 1 := by rw [hq_mem.2, hp.2]
        _ = 0 := sub_self 1
    have hprod : ε * ∑ i, (p i * Real.log (q i) - p i * Real.log (p i)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hε.le hsum_le
    linarith
  have hgreatest : IsGreatest (entropyValue ε y '' stdSimplex ℝ ι) (ε * Real.log Z) := by
    refine ⟨⟨q, hq_mem, hq_val⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact hle p hp
  exact hgreatest.csSup_eq

lemma proof_main (ι : Type) [Fintype ι] [Nonempty ι] (ε : ℝ) (hε : 0 < ε) :
    (∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε))) ∧
      ContDiff ℝ ⊤ (entropyConjugate (ι := ι) ε) := by
  have heq : entropyConjugate (ι := ι) ε = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext (entropyConjugate_eq ε hε)
  refine ⟨entropyConjugate_eq ε hε, ?_⟩
  rw [heq]
  have hsum : ContDiff ℝ ⊤ (fun y : ι → ℝ => ∑ i, Real.exp (y i / ε)) :=
    ContDiff.sum fun i _ =>
      Real.contDiff_exp.comp ((contDiff_apply ℝ ℝ i).div_const ε)
  have hne : ∀ y : ι → ℝ, (∑ i, Real.exp (y i / ε)) ≠ 0 :=
    fun y => (Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty).ne'
  exact contDiff_const.mul (hsum.log hne)

end Mo344658Proof

theorem OMA.solution : type_of% @OMA.S_mo_344658.main :=
  fun ι _ _ ε hε => Mo344658Proof.proof_main ι ε hε
