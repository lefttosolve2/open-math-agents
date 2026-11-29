import OMAStatements.S_oeis_a334279
import Mathlib

/-!
# Disproof of `oeis-a334279`

We disprove `OMA.S_oeis_a334279.main` at `n = 2`.
The graph `crossGraph 2` is the complete bipartite graph `K_{2,2}` (the 4-cycle `C_4`),
whose chromatic polynomial is `P(X) = X^4 - 4 X^3 + 6 X^2 - 3 X`.
Its `X^3` coefficient is `-4`, whereas `a046092 (2 - 1) = 4`.
-/

namespace OMA.Disproof_oeis_a334279

open OMA.S_oeis_a334279
open Polynomial

private abbrev ValidQuad (q : ℕ) :=
  {t : Fin q × Fin q × Fin q × Fin q //
    t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2}

private def coloringEquivValidQuad (q : ℕ) :
    (crossGraph 2).Coloring (Fin q) ≃ ValidQuad q where
  toFun c :=
    ⟨(c (0, false), c (0, true), c (1, false), c (1, true)),
      ⟨c.valid (by simp [crossGraph]), c.valid (by simp [crossGraph]),
       c.valid (by simp [crossGraph]), c.valid (by simp [crossGraph])⟩⟩
  invFun t :=
    SimpleGraph.Coloring.mk
      (fun p =>
        match p with
        | (⟨0, _⟩, false) => t.1.1
        | (⟨0, _⟩, true) => t.1.2.1
        | (⟨1, _⟩, false) => t.1.2.2.1
        | (⟨1, _⟩, true) => t.1.2.2.2)
      (by
        rintro ⟨i, b₁⟩ ⟨j, b₂⟩ h
        fin_cases i <;> fin_cases b₁ <;> fin_cases j <;> fin_cases b₂
        all_goals
          first
          | exact absurd rfl h
          | exact t.2.1
          | exact t.2.2.1
          | exact t.2.2.2.1
          | exact t.2.2.2.2
          | exact t.2.1.symm
          | exact t.2.2.1.symm
          | exact t.2.2.2.1.symm
          | exact t.2.2.2.2.symm)
  left_inv c := by
    ext ⟨i, b⟩
    fin_cases i <;> cases b <;> rfl
  right_inv t := by
    rcases t with ⟨⟨a, b, c, d⟩, h⟩
    rfl

private theorem card_validQuad (q : ℕ) :
    Fintype.card (ValidQuad q) = q * ((q - 1) ^ 2 + (q - 1) * (q - 2) ^ 2) := by
  classical
  have h1 : Fintype.card (ValidQuad q) =
      (Finset.univ.filter fun t : Fin q × Fin q × Fin q × Fin q =>
        t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2).card := by
    simp [Fintype.card_subtype]
  rw [h1]
  have h2 : (Finset.univ.filter fun t : Fin q × Fin q × Fin q × Fin q =>
        t.1 ≠ t.2.2.1 ∧ t.1 ≠ t.2.2.2 ∧ t.2.1 ≠ t.2.2.1 ∧ t.2.1 ≠ t.2.2.2).card =
      ∑ a : Fin q, ∑ b : Fin q,
        ((Finset.univ.erase a).erase b).card * ((Finset.univ.erase a).erase b).card := by
    rw [Finset.card_eq_sum_ones]
    simp only [Finset.sum_filter]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Fintype.sum_prod_type]
    have hsum : ∀ c : Fin q,
        (∑ d : Fin q, if a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d then 1 else 0) =
          if c ∈ (Finset.univ.erase a).erase b then ((Finset.univ.erase a).erase b).card else 0 := by
      intro c
      by_cases hc : c ∈ (Finset.univ.erase a).erase b
      · have hca : a ≠ c := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
          exact hc.2.symm
        have hcb : b ≠ c := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hc
          exact hc.1.symm
        rw [if_pos hc]
        trans (∑ d : Fin q, if d ∈ (Finset.univ.erase a).erase b then 1 else 0)
        · refine Finset.sum_congr rfl fun d _ => ?_
          simp only [Finset.mem_erase, Finset.mem_univ, and_true]
          by_cases hda : d = a <;> by_cases hdb : d = b <;>
            simp [hda, hdb, hca, hcb, Ne.symm]
        · rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
            Finset.sum_const, smul_eq_mul, mul_one]
      · rw [if_neg hc]
        refine Finset.sum_eq_zero fun d _ => ?_
        simp only [Finset.mem_erase, Finset.mem_univ, and_true, not_and_or, not_not] at hc
        rcases hc with rfl | rfl <;> simp
    simp_rw [hsum]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, smul_eq_mul]
  rw [h2]
  have hinner : ∀ a : Fin q,
      (∑ b : Fin q, ((Finset.univ.erase a).erase b).card * ((Finset.univ.erase a).erase b).card) =
        (q - 1) ^ 2 + (q - 1) * (q - 2) ^ 2 := by
    intro a
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hself : ((Finset.univ.erase a).erase a).card = q - 1 := by
      rw [Finset.erase_idem, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
        Fintype.card_fin]
    have hother : ∀ b ∈ Finset.univ.erase a, ((Finset.univ.erase a).erase b).card = q - 2 := by
      intro b hb
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    rw [hself, Finset.sum_congr rfl fun b hb => by rw [hother b hb]]
    rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    ring
  simp_rw [hinner]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

private theorem card_coloring_crossGraph_two (q : ℕ) :
    (Nat.card ((crossGraph 2).Coloring (Fin q)) : ℤ) =
      (q : ℤ) ^ 4 - 4 * (q : ℤ) ^ 3 + 6 * (q : ℤ) ^ 2 - 3 * (q : ℤ) := by
  have hcard : Nat.card ((crossGraph 2).Coloring (Fin q)) = Fintype.card (ValidQuad q) := by
    rw [Nat.card_congr (coloringEquivValidQuad q), Nat.card_eq_fintype_card]
  rw [hcard, card_validQuad]
  rcases q with _ | _ | k
  · norm_num
  · norm_num
  · have h1 : k + 2 - 1 = k + 1 := by omega
    have h2 : k + 2 - 2 = k := by omega
    rw [h1, h2]
    push_cast
    ring

private noncomputable def P2 : Polynomial ℤ :=
  X ^ 4 - 4 * X ^ 3 + 6 * X ^ 2 - 3 * X

private theorem isChromatic_P2 : IsChromatic 2 P2 := by
  intro q
  rw [card_coloring_crossGraph_two]
  simp [P2]

end OMA.Disproof_oeis_a334279

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a334279.main) := by
  intro h
  have h2 := h 2 (by norm_num) OMA.Disproof_oeis_a334279.P2 OMA.Disproof_oeis_a334279.isChromatic_P2
  have hcoeff : OMA.Disproof_oeis_a334279.P2.coeff 3 = -4 := by
    simp [OMA.Disproof_oeis_a334279.P2, Polynomial.coeff_X_pow, Polynomial.coeff_X]
  have ha : (OMA.S_oeis_a334279.a046092 (2 - 1) : ℤ) = 4 := by
    norm_num [OMA.S_oeis_a334279.a046092]
  have h3 := h2.2.2
  norm_num at h3
  linarith
