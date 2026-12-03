import OMAStatements.S_mo_344658

namespace OMA.X_mo_344658

open OMA.S_mo_344658

private theorem sumExp_pos {ι : Type} [Fintype ι] [Nonempty ι] (ε : ℝ) (y : ι → ℝ) :
    0 < ∑ i, Real.exp (y i / ε) :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

private theorem log_weight_le {p q : ℝ} (hp : 0 ≤ p) (hq : 0 < q) :
    p * (Real.log q - Real.log p) ≤ q - p := by
  rcases hp.eq_or_lt with h | h
  · subst p
    simpa using hq.le
  · have hlog := Real.log_le_sub_one_of_pos (div_pos hq h)
    rw [Real.log_div hq.ne' h.ne'] at hlog
    calc
      _ ≤ p * (q / p - 1) := mul_le_mul_of_nonneg_left hlog hp
      _ = _ := by field_simp

private theorem entropy_formula {ι : Type} [Fintype ι] [Nonempty ι]
    (ε : ℝ) (hε : 0 < ε) (y : ι → ℝ) :
    entropyConjugate ε y = ε * Real.log (∑ i, Real.exp (y i / ε)) := by
  let Z := ∑ i, Real.exp (y i / ε)
  have hZ : 0 < Z := sumExp_pos ε y
  let q (i : ι) := Real.exp (y i / ε) / Z
  have hq (i : ι) : 0 < q i := div_pos (Real.exp_pos _) hZ
  have hqsum : ∑ i, q i = 1 := by
    simp only [q]
    rw [← Finset.sum_div, div_self hZ.ne']
  have hqmem : q ∈ stdSimplex ℝ ι := ⟨fun i => (hq i).le, hqsum⟩
  have hlog (i : ι) : y i = ε * (Real.log (q i) + Real.log Z) := by
    simp only [q, Real.log_div (Real.exp_pos _).ne' hZ.ne', Real.log_exp, sub_add_cancel]
    field_simp
  have hsplit (p : ι → ℝ) :
      entropyValue ε y p =
        ∑ i, ((ε * Real.log Z) * p i + ε * (p i * (Real.log (q i) - Real.log (p i)))) := by
    unfold entropyValue
    apply Finset.sum_congr rfl
    intro i _
    rw [hlog i]
    ring
  have htest : entropyValue ε y q = ε * Real.log Z := by
    rw [hsplit]
    simp only [sub_self, mul_zero, add_zero, ← Finset.mul_sum, hqsum, mul_one]
  have hb (p : ι → ℝ) (hp : p ∈ stdSimplex ℝ ι) : entropyValue ε y p ≤ ε * Real.log Z := by
    rw [hsplit]
    calc
      _ ≤ ∑ i, ((ε * Real.log Z) * p i + ε * (q i - p i)) :=
        Finset.sum_le_sum fun i _ =>
          add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (log_weight_le (hp.1 i) (hq i)) hε.le)
      _ = _ := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib,
          hqsum, hp.2]
        ring
  change sSup (entropyValue ε y '' stdSimplex ℝ ι) = ε * Real.log Z
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · exact ⟨entropyValue ε y q, ⟨q, hqmem, rfl⟩⟩
    · rintro _ ⟨p, hp, rfl⟩
      exact hb p hp
  · change ε * Real.log Z ≤ sSup _
    rw [← htest]
    exact le_csSup ⟨ε * Real.log Z, by rintro _ ⟨p, hp, rfl⟩; exact hb p hp⟩
      ⟨q, hqmem, rfl⟩

theorem solve : type_of% @OMA.S_mo_344658.main := by
  intro ι _ _ ε hε
  refine ⟨entropy_formula ε hε, ?_⟩
  have heq : entropyConjugate (ι := ι) ε =
      fun y => ε * Real.log (∑ i, Real.exp (y i / ε)) :=
    funext (entropy_formula ε hε)
  rw [heq]
  apply contDiff_const.mul
  apply ContDiff.log
  · fun_prop
  · exact fun y => (sumExp_pos ε y).ne'

end OMA.X_mo_344658

theorem OMA.solution : type_of% @OMA.S_mo_344658.main :=
  OMA.X_mo_344658.solve
