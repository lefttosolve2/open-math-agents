import OMAReductions.R_opg_the_permanent_conjecture_R2
import Mathlib

/-!
Reduction of `opg-the-permanent-conjecture.R2.H2` (cubic-ideal non-membership for products of
linearly independent linear forms with no column of support `1`, `2`, or `3`) by unconditionally
discharging `|E| ≤ 3` and proving `4 ≤ |E| ≤ |J|`, then splitting characteristic zero (`H1`)
from positive characteristic (`H2`).

We prove unconditionally:
1. Linear independence of `A : E → (J → F)` forces `Fintype.card E ≤ Fintype.card J`.
2. If `Fintype.card E = 0`, the empty product equals `1`, which lies outside the ideal generated
   by `{X_j ^ 3}` (evaluating at `0` annihilates the ideal while mapping `1 ↦ 1 ≠ 0`).
3. If `1 ≤ Fintype.card E ≤ 3`, every column has support size `≤ |E| < 4`, so the hypothesis
   `n = 0 ∨ 4 ≤ n` forces every column to vanish identically, contradicting linear independence
   of `A` on the nonempty index type `E`. Thus `4 ≤ Fintype.card E ≤ Fintype.card J`.
-/

namespace OMA.R_opg_the_permanent_conjecture_R2_H2_R1

open scoped BigOperators
open MvPolynomial

private lemma one_notMem_cubeIdeal (F J : Type) [Field F] :
    (1 : MvPolynomial J F) ∉
      Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F) ^ 3) := by
  intro hmem
  have hle :
      Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F) ^ 3) ≤
        RingHom.ker (MvPolynomial.eval (fun _ : J => (0 : F))) := by
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    simp [RingHom.mem_ker]
  have h0 : MvPolynomial.eval (fun _ : J => (0 : F)) (1 : MvPolynomial J F) = 0 := hle hmem
  simp at h0

private lemma card_ge_four_of_nonempty {F E J : Type} [Field F] [Fintype E] [Fintype J]
    (A : E → J → F) (hlin : LinearIndependent F A)
    (hcol : ∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n)
    (hne : Nonempty E) :
    4 ≤ Fintype.card E := by
  classical
  by_contra hlt
  have hzero : ∀ i : E, ∀ j : J, A i j = 0 := by
    intro i j
    have hle : Nat.card {k : E // A k j ≠ 0} ≤ Fintype.card E := by
      rw [Nat.card_eq_fintype_card]
      exact Fintype.card_subtype_le _
    rcases hcol j with h0 | h4
    · rw [Nat.card_eq_fintype_card] at h0
      have hemp : IsEmpty {k : E // A k j ≠ 0} := Fintype.card_eq_zero_iff.mp h0
      by_contra hne_ij
      exact hemp.false ⟨i, hne_ij⟩
    · omega
  obtain ⟨i₀⟩ := hne
  have hAi₀ : A i₀ = 0 := funext (hzero i₀)
  exact hlin.ne_zero i₀ hAi₀

/-- Characteristic-zero case (`CharZero F`) with `4 ≤ |E| ≤ |J|`. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F], CharZero F →
    ∀ (E J : Type) [Fintype E] [Fintype J] (A : E → J → F),
      4 ≤ Fintype.card E → Fintype.card E ≤ Fintype.card J →
      LinearIndependent F A →
      (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
      (∏ i : E, ∑ j : J, A i j • (MvPolynomial.X j : MvPolynomial J F)) ∉
        Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F) ^ 3)

/-- Positive-characteristic case (`¬ CharZero F`) with `4 ≤ |E| ≤ |J|`. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [IsAlgClosed F], ¬ CharZero F →
    ∀ (E J : Type) [Fintype E] [Fintype J] (A : E → J → F),
      4 ≤ Fintype.card E → Fintype.card E ≤ Fintype.card J →
      LinearIndependent F A →
      (∀ j : J, let n := Nat.card {i // A i j ≠ 0}; n = 0 ∨ 4 ≤ n) →
      (∏ i : E, ∑ j : J, A i j • (MvPolynomial.X j : MvPolynomial J F)) ∉
        Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F) ^ 3)

theorem main : H1 → H2 → OMA.R_opg_the_permanent_conjecture_R2.H2 := by
  intro h1 h2 F _ _ E J _ _ A hlin hcol
  have hEJ : Fintype.card E ≤ Fintype.card J := by
    have hfin := hlin.fintype_card_le_finrank
    rwa [Module.finrank_fintype_fun_eq_card] at hfin
  by_cases hne : Nonempty E
  · have hE4 : 4 ≤ Fintype.card E := card_ge_four_of_nonempty A hlin hcol hne
    by_cases hch : CharZero F
    · exact h1 F hch E J A hE4 hEJ hlin hcol
    · exact h2 F hch E J A hE4 hEJ hlin hcol
  · rw [not_nonempty_iff] at hne
    have hprod : (∏ i : E, ∑ j : J, A i j • (MvPolynomial.X j : MvPolynomial J F)) = 1 :=
      Finset.prod_eq_one (fun i _ => isEmptyElim i)
    change (∏ i : E, ∑ j : J, A i j • (MvPolynomial.X j : MvPolynomial J F)) ∉
      Ideal.span (Set.range fun j : J => (MvPolynomial.X j : MvPolynomial J F) ^ 3)
    rw [hprod]
    exact one_notMem_cubeIdeal F J

end OMA.R_opg_the_permanent_conjecture_R2_H2_R1
