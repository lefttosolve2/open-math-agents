import OMAStatements.S_mo_111865

/-! Certified brackets for the one-sided finite Prokhorov distance.
Source: https://mathoverflow.net/questions/111865. Credit: @thomasharvey94. -/

open OMA.S_mo_111865

namespace ProkhorovBracket

variable {n : ℕ} {d : Fin n → Fin n → ℚ} {u v : Fin n → ℚ}

private theorem mass_nonneg (hw : ∀ i, 0 ≤ v i) (A : Finset (Fin n)) : 0 ≤ mass v A :=
  Finset.sum_nonneg (fun i _ => hw i)

private theorem mass_mono (hw : ∀ i, 0 ≤ v i) {A B : Finset (Fin n)} (h : A ⊆ B) :
    mass v A ≤ mass v B :=
  Finset.sum_le_sum_of_subset_of_nonneg h (fun i _ _ => hw i)

private theorem at_rat (q : ℚ) : ok d u v q ↔ admissible d u v q := by
  unfold ok admissible
  simp only [Rat.cast_lt]
  constructor <;> rintro ⟨hq, h⟩ <;> constructor
  · exact_mod_cast hq
  · intro A
    exact_mod_cast h A
  · exact_mod_cast hq
  · intro A
    exact_mod_cast h A

private theorem upwards (hv : ∀ i, 0 ≤ v i) {r s : ℝ} (hrs : r ≤ s)
    (hr : admissible d u v r) : admissible d u v s := by
  refine ⟨lt_of_lt_of_le hr.1 hrs, fun A => (hr.2 A).trans (add_le_add ?_ hrs)⟩
  apply Rat.cast_le.mpr
  apply mass_mono hv
  intro j hj
  obtain ⟨hj', i, hi, hij⟩ := Finset.mem_filter.mp hj
  exact Finset.mem_filter.mpr ⟨hj', i, hi, lt_of_lt_of_le hij hrs⟩

private theorem start_ok (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i) :
    ok d u v (mass u Finset.univ + 1) := by
  constructor
  · linarith [mass_nonneg hu Finset.univ]
  · intro A
    have h := mass_mono hu (Finset.subset_univ A)
    have g := mass_nonneg hv (Finset.univ.filter fun j => ∃ i ∈ A, d i j < mass u Finset.univ + 1)
    linarith

end ProkhorovBracket

open ProkhorovBracket in
theorem OMA.solution : type_of% @OMA.S_mo_111865.main := by
  intro n _ d _ _ _ _ u v hu hv k
  let S := {r : ℝ | admissible d u v r}
  have start := (at_rat (d := d) _).mp (start_ok hu hv)
  have hne : S.Nonempty := ⟨_, start⟩
  have lower : ∀ r ∈ S, 0 ≤ r := fun _ hr => le_of_lt hr.1
  have hbd : BddBelow S := ⟨0, lower⟩
  have lower_of_fail (q : ℚ) (h : ¬ ok d u v q) : (q : ℝ) ≤ sInf S := by
    refine le_csInf hne (fun r hr => le_of_not_gt fun hqr => ?_)
    exact h ((at_rat q).mpr (upwards hv hqr.le hr))
  change ((bisect d u v k).1 : ℝ) ≤ sInf S ∧ sInf S ≤ ((bisect d u v k).2 : ℝ) ∧ _
  induction k with
  | zero =>
    simpa [bisect] using And.intro (le_csInf hne lower)
      (And.intro (csInf_le hbd start) (show mass u Finset.univ + 1 - 0 =
        (mass u Finset.univ + 1) / 2 ^ 0 by ring))
  | succ k ih =>
    obtain ⟨lo, hi, width⟩ := ih
    rcases hab : bisect d u v k with ⟨a, b⟩
    rw [hab] at lo hi width
    simp only [Prod.fst, Prod.snd] at lo hi width
    simp only [bisect, hab]
    split_ifs with h
    · refine ⟨lo, csInf_le hbd ((at_rat _).mp h), ?_⟩
      change (a + b) / 2 - a = _
      rw [pow_succ, ← div_div, ← width]
      ring
    · refine ⟨lower_of_fail _ h, hi, ?_⟩
      change b - (a + b) / 2 = _
      rw [pow_succ, ← div_div, ← width]
      ring
