import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2

-- Reduction opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H1.R1 of step opg-caccetta-haggkvist-conjecture.R1.H2.R2.H1.R2.H1
-- Credit: @para1lel

namespace OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R1

open scoped BigOperators Matrix

/-- Scaling by `|I| + 1` leaves a positive margin after taking ceilings:
each coefficient is at least `-1`, so each summand loses at most one. -/
private theorem round_positive_rows {I : Type} [Fintype I] (M : Matrix I I ℝ)
    (x : I → ℝ) (hlower : ∀ i j, -1 ≤ M i j) (hx : ∀ i, 0 < x i)
    (hMx : M *ᵥ x = fun _ => 1) :
    ∃ w : I → ℕ, (∀ i, 0 < w i) ∧ ∀ i, 0 < ∑ j, M i j * (w j : ℝ) := by
  let scale : ℝ := Fintype.card I + 1
  have hscale_pos : 0 < scale := by dsimp [scale]; positivity
  let w : I → ℕ := fun j => ⌈scale * x j⌉₊
  refine ⟨w, fun j => Nat.ceil_pos.mpr (mul_pos hscale_pos (hx j)), fun i => ?_⟩
  have hround (j : I) : M i j * (scale * x j) - 1 ≤ M i j * (w j : ℝ) := by
    have hle : scale * x j ≤ (w j : ℝ) := Nat.le_ceil _
    have hlt : (w j : ℝ) < scale * x j + 1 :=
      Nat.ceil_lt_add_one (mul_nonneg hscale_pos.le (hx j).le)
    have hmul := mul_le_mul_of_nonneg_right (hlower i j) (sub_nonneg.mpr hle)
    nlinarith only [hmul, hlt]
  have hsum := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hround j)
  have hrow : ∑ j, M i j * x j = 1 := congrFun hMx i
  have hscaled : (∑ j, M i j * (scale * x j)) = scale := by
    calc
      _ = ∑ j, scale * (M i j * x j) := Finset.sum_congr rfl (fun j _ => by ring)
      _ = scale := by rw [← Finset.mul_sum, hrow, mul_one]
  rw [Finset.sum_sub_distrib, hscaled] at hsum
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hsum
  dsimp [scale] at hsum
  linarith

private theorem positive_out_of_rows {I : Type} [Fintype I] [DecidableEq I]
    (M : Matrix I I ℝ) (A : I → I → Prop) [DecidableRel A]
    (hdiag : ∀ i, M i i = 0) (hoff : ∀ i j, i ≠ j → M i j = -1 ∨ M i j = 2)
    (hA : ∀ i j, A i j ↔ 0 < M i j)
    (w : I → ℕ) (hrows : ∀ i, 0 < ∑ j, M i j * (w j : ℝ)) :
    ∀ i, (∑ j, w j) < 3 * (∑ j, if A i j then w j else 0) + w i := by
  intro i
  have hentry (j : I) : M i j * (w j : ℝ) =
      3 * (if A i j then (w j : ℝ) else 0) + (if j = i then (w i : ℝ) else 0) - w j := by
    by_cases hij : j = i
    · subst j
      have hn : ¬ A i i := fun ha => by simpa [hdiag i] using (hA i i).mp ha
      simp [hdiag i, hn]
    · rcases hoff i j (Ne.symm hij) with hneg | hpos
      · have hn : ¬ A i j := by
          intro ha
          have hp := (hA i j).mp ha
          norm_num [hneg] at hp
        simp [hneg, hn, hij]
      · have ha : A i j := (hA i j).mpr (by norm_num [hpos])
        simp [hpos, ha, hij] <;> ring
  have hrow := hrows i
  simp_rw [hentry] at hrow
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum] at hrow
  simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true] at hrow
  have hlt : (∑ j, (w j : ℝ)) < 3 * (∑ j, if A i j then (w j : ℝ) else 0) + w i :=
    sub_pos.mp hrow
  exact_mod_cast hlt

/-- Integer-weighted triangle implication in the strongly connected case.
The vertex weight term compensates for the zero matrix diagonal. -/
def H1 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (A : I → I → Prop) [DecidableRel A]
    (x y : I → ℕ), (∀ i j, A i j → ¬ A j i) →
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    (∀ i, (∑ j, x j) < 3 * (∑ j, if A i j then x j else 0) + x i) →
    (∀ i, (∑ j, y j) < 3 * (∑ j, if A j i then y j else 0) + y i) →
    (∀ i j, Relation.ReflTransGen A i j) →
    ∃ a b c, A a b ∧ A b c ∧ A c a

/-- Integer-weighted triangle implication when a directed path is missing. -/
def H2 : Prop :=
  ∀ (I : Type) [Fintype I] [Nonempty I] (A : I → I → Prop) [DecidableRel A]
    (x y : I → ℕ), (∀ i j, A i j → ¬ A j i) →
    (∀ i, 0 < x i) → (∀ i, 0 < y i) →
    (∀ i, (∑ j, x j) < 3 * (∑ j, if A i j then x j else 0) + x i) →
    (∀ i, (∑ j, y j) < 3 * (∑ j, if A j i then y j else 0) + y i) →
    (∃ i j, ¬ Relation.ReflTransGen A i j) →
    ∃ a b c, A a b ∧ A b c ∧ A c a

theorem main : H1 → H2 → OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2.H1 := by
  classical
  intro hstrong hother I _ _ _ M x y hdiag hoff hori hx hy hMx hMy
  let A : I → I → Prop := fun i j => 0 < M i j
  have hlower (i j : I) : -1 ≤ M i j := by
    by_cases hij : i = j
    · subst j; simp [hdiag i]
    · rcases hoff i j hij with h | h <;> norm_num [h]
  obtain ⟨u, hu, hMu⟩ := round_positive_rows M x hlower hx hMx
  obtain ⟨v, hv, hMv⟩ := round_positive_rows M.transpose y (fun i j => hlower j i) hy hMy
  have hout := positive_out_of_rows M A hdiag hoff (fun _ _ => Iff.rfl) u hMu
  have hin := positive_out_of_rows M.transpose (fun i j => A j i) hdiag
    (fun i j hij => hoff j i (Ne.symm hij)) (fun _ _ => Iff.rfl) v hMv
  have hasym (i j : I) (h : A i j) : ¬ A j i := not_lt_of_ge (hori i j h)
  by_cases hs : ∀ i j, Relation.ReflTransGen A i j
  · exact hstrong I A u v hasym hu hv hout hin hs
  · push Not at hs
    exact hother I A u v hasym hu hv hout hin hs

end OMA.R_opg_caccetta_haggkvist_conjecture_R1_H2_R2_H1_R2_H1_R1
