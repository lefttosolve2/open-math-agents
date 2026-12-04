import OMAStatements.S_mo_344658
open Finset Set
open OMA.S_mo_344658
namespace OMAAux_S_mo_344658

theorem main_aux : ∀ (ι : Type) [Fintype ι] [Nonempty ι] (ε : ℝ), 0 < ε →
    (∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε))) ∧
      ContDiff ℝ ⊤ (entropyConjugate (ι := ι) ε)  := by
  intro ι _ _ ε hε
  have Zpos : ∀ y : ι → ℝ, 0 < ∑ i, Real.exp (y i / ε) :=
    fun y => Finset.sum_pos (fun i _ => Real.exp_pos _) Finset.univ_nonempty
  have formula : ∀ y : ι → ℝ, entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
    intro y
    have Z0 := Zpos y
    generalize hZ : ∑ i, Real.exp (y i / ε) = Z at Z0 ⊢
    let q : ι → ℝ := fun i => Real.exp (y i / ε) / Z
    have qpos : ∀ i, 0 < q i := fun i => div_pos (Real.exp_pos _) Z0
    have qsum : ∑ i, q i = 1 := by
      simp only [q]
      rw [← Finset.sum_div, hZ, div_self Z0.ne']
    have qmem : q ∈ stdSimplex ℝ ι := ⟨fun i => (qpos i).le, qsum⟩
    have logq : ∀ i, Real.log (q i) = y i / ε - Real.log Z := by
      intro i
      simp only [q]
      rw [Real.log_div (Real.exp_pos _).ne' Z0.ne', Real.log_exp]
    have bound : ∀ p ∈ stdSimplex ℝ ι, entropyValue ε y p ≤ ε * Real.log Z := by
      intro p hp
      have term : ∀ i, p i * y i - ε * (p i * Real.log (p i)) ≤ ε * (p i * Real.log Z + q i - p i) := by
        intro i
        rcases eq_or_lt_of_le (hp.1 i) with h0 | h0
        · rw [← h0]
          simp only [zero_mul, mul_zero, sub_zero, zero_add]
          exact mul_nonneg hε.le (qpos i).le
        · have h1 := Real.log_le_sub_one_of_pos (div_pos (qpos i) h0)
          rw [Real.log_div (qpos i).ne' h0.ne', logq] at h1
          have h2 := mul_le_mul_of_nonneg_left h1 (mul_pos hε h0).le
          have e1 : ε * p i * (y i / ε - Real.log Z - Real.log (p i))
              = p i * y i - ε * (p i * Real.log (p i)) - ε * (p i * Real.log Z) := by
            field_simp
            ring
          have e2 : ε * p i * (q i / p i - 1) = ε * (q i - p i) := by
            field_simp
          rw [e1, e2] at h2
          linarith
      unfold entropyValue
      refine (Finset.sum_le_sum (fun i _ => term i)).trans (le_of_eq ?_)
      rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        hp.2, qsum]
      ring
    have attain : entropyValue ε y q = ε * Real.log Z := by
      unfold entropyValue
      have term : ∀ i, q i * y i - ε * (q i * Real.log (q i)) = q i * (ε * Real.log Z) := by
        intro i
        rw [logq]
        field_simp
        ring
      rw [Finset.sum_congr rfl (fun i _ => term i), ← Finset.sum_mul, qsum, one_mul]
    unfold entropyConjugate
    refine IsGreatest.csSup_eq ⟨⟨q, qmem, attain⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    exact bound p hp
  refine ⟨formula, ?_⟩
  have e : entropyConjugate (ι := ι) ε = fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext formula
  rw [e]
  refine contDiff_const.mul (ContDiff.log ?_ (fun y => (Zpos y).ne'))
  refine ContDiff.sum (fun i _ => ?_)
  exact ((contDiff_apply ℝ ℝ i).div_const ε).exp
end OMAAux_S_mo_344658

theorem OMA.solution : type_of% @OMA.S_mo_344658.main := by exact @OMAAux_S_mo_344658.main_aux
