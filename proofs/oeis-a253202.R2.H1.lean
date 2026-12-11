import OMAReductions.R_oeis_a253202_R2

namespace SemiprimeCirclePrefix
open ArithmeticFunction
private theorem certify {N : ℕ} [NeZero N] (q : Fin N → Fin N)
    (inj : Function.Injective q)
    (h : ∀ i : Fin N, let z := ((q i).val+1)+((q (i+1)).val+1)
      z.minFac.Prime ∧ (z / z.minFac).Prime) :
    ∃ f : Equiv.Perm (Fin N), ∀ i : Fin N,
      cardFactors (((f i).val+1)+((f (finRotate N i)).val+1))=2 := by
  refine ⟨Equiv.ofBijective q ⟨inj,Finite.surjective_of_injective inj⟩, ?_⟩
  intro i
  rw [finRotate_apply]
  let z := ((q i).val+1)+((q (i+1)).val+1)
  change cardFactors z=2
  obtain ⟨hp,hq⟩ := h i
  have fac := Nat.div_mul_cancel (Nat.minFac_dvd z)
  calc
    cardFactors z = cardFactors (z / z.minFac * z.minFac) := congrArg _ fac.symm
    _ = 2 := by rw [cardFactors_mul hq.ne_zero hp.ne_zero, cardFactors_apply_prime hq, cardFactors_apply_prime hp]


theorem case4 : ∃ f : Equiv.Perm (Fin 8), ∀ i : Fin 8,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 8 → Fin 8 := ![5, 2, 0, 4, 3, 1, 6, 7]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case5 : ∃ f : Equiv.Perm (Fin 10), ∀ i : Fin 10,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 10 → Fin 10 := ![0, 8, 5, 2, 6, 7, 1, 3, 9, 4]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case6 : ∃ f : Equiv.Perm (Fin 12), ∀ i : Fin 12,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 12 → Fin 12 := ![9, 4, 0, 8, 11, 1, 6, 7, 5, 2, 10, 3]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case7 : ∃ f : Equiv.Perm (Fin 14), ∀ i : Fin 14,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 14 → Fin 14 := ![4, 3, 10, 9, 11, 12, 1, 6, 2, 5, 7, 13, 0, 8]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case8 : ∃ f : Equiv.Perm (Fin 16), ∀ i : Fin 16,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 16 → Fin 16 := ![9, 14, 10, 3, 1, 12, 11, 2, 6, 13, 7, 5, 15, 8, 0, 4]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case9 : ∃ f : Equiv.Perm (Fin 18), ∀ i : Fin 18,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 18 → Fin 18 := ![3, 10, 9, 14, 17, 15, 16, 4, 8, 5, 2, 6, 7, 12, 0, 13, 11, 1]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case10 : ∃ f : Equiv.Perm (Fin 20), ∀ i : Fin 20,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 20 → Fin 20 := ![13, 7, 16, 17, 15, 4, 3, 9, 14, 10, 2, 6, 1, 11, 12, 19, 0, 8, 5, 18]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case11 : ∃ f : Equiv.Perm (Fin 22), ∀ i : Fin 22,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 22 → Fin 22 := ![7, 12, 1, 18, 6, 2, 21, 11, 9, 3, 16, 17, 20, 13, 10, 14, 5, 15, 8, 4, 19, 0]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case12 : ∃ f : Equiv.Perm (Fin 24), ∀ i : Fin 24,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 24 → Fin 24 := ![2, 0, 7, 1, 22, 10, 9, 4, 20, 11, 21, 12, 19, 17, 3, 16, 15, 8, 23, 13, 6, 14, 18, 5]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case13 : ∃ f : Equiv.Perm (Fin 26), ∀ i : Fin 26,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 26 → Fin 26 := ![11, 2, 10, 22, 25, 6, 13, 20, 24, 0, 4, 19, 17, 14, 9, 23, 8, 12, 1, 3, 16, 7, 5, 18, 15, 21]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case14 : ∃ f : Equiv.Perm (Fin 28), ∀ i : Fin 28,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 28 → Fin 28 := ![7, 1, 3, 16, 17, 15, 5, 19, 13, 20, 0, 12, 25, 11, 2, 18, 26, 21, 10, 22, 27, 4, 8, 24, 23, 9, 14, 6]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case15 : ∃ f : Equiv.Perm (Fin 30), ∀ i : Fin 30,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 30 → Fin 30 := ![5, 8, 24, 20, 12, 19, 4, 28, 25, 11, 26, 27, 10, 23, 0, 13, 18, 1, 22, 9, 15, 21, 2, 6, 14, 17, 16, 3, 29, 7]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case16 : ∃ f : Equiv.Perm (Fin 32), ∀ i : Fin 32,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 32 → Fin 32 := ![9, 15, 22, 25, 30, 17, 6, 7, 24, 31, 13, 0, 23, 26, 11, 8, 29, 4, 20, 16, 28, 21, 3, 1, 12, 19, 18, 14, 10, 2, 5, 27]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case17 : ∃ f : Equiv.Perm (Fin 34), ∀ i : Fin 34,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 34 → Fin 34 := ![11, 1, 18, 6, 26, 5, 7, 12, 21, 16, 33, 0, 2, 17, 15, 22, 9, 14, 10, 13, 31, 32, 28, 19, 30, 23, 24, 20, 27, 4, 3, 29, 8, 25]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case18 : ∃ f : Equiv.Perm (Fin 36), ∀ i : Fin 36,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 36 → Fin 36 := ![25, 30, 1, 6, 27, 4, 8, 15, 5, 2, 22, 9, 10, 13, 31, 18, 35, 28, 19, 0, 20, 11, 12, 21, 32, 24, 23, 14, 17, 16, 3, 33, 34, 29, 26, 7]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case19 : ∃ f : Equiv.Perm (Fin 38), ∀ i : Fin 38,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 38 → Fin 38 := ![35, 9, 10, 22, 25, 24, 7, 12, 21, 11, 26, 34, 3, 33, 30, 1, 31, 29, 15, 18, 13, 36, 8, 23, 0, 2, 6, 17, 14, 5, 32, 4, 19, 37, 16, 20, 27, 28]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case20 : ∃ f : Equiv.Perm (Fin 40), ∀ i : Fin 40,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 40 → Fin 40 := ![23, 10, 39, 8, 15, 38, 18, 1, 30, 3, 4, 29, 2, 0, 24, 25, 12, 20, 13, 11, 22, 34, 21, 32, 31, 6, 26, 7, 37, 16, 17, 36, 19, 14, 5, 28, 35, 9, 27, 33]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case21 : ∃ f : Equiv.Perm (Fin 42), ∀ i : Fin 42,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 42 → Fin 42 := ![39, 17, 7, 37, 0, 36, 11, 9, 40, 32, 4, 33, 14, 6, 1, 18, 13, 10, 2, 30, 23, 26, 29, 34, 3, 5, 19, 25, 38, 15, 16, 21, 12, 24, 31, 22, 27, 20, 35, 28, 8, 41]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

theorem case22 : ∃ f : Equiv.Perm (Fin 44), ∀ i : Fin 44,
    cardFactors (((f i).val+1)+((f (finRotate _ i)).val+1))=2 := by
  let q : Fin 44 → Fin 44 := ![3, 33, 16, 21, 12, 1, 18, 15, 9, 38, 6, 7, 29, 26, 5, 32, 4, 0, 8, 36, 20, 43, 40, 27, 28, 39, 24, 31, 41, 34, 2, 22, 14, 35, 37, 10, 23, 13, 42, 11, 25, 19, 30, 17]
  exact certify q (by decide +revert +kernel) (by decide +revert +kernel)

end SemiprimeCirclePrefix

theorem OMA.solution : OMA.R_oeis_a253202_R2.H1 := by
  intro n h1 h2
  interval_cases n
  · exact SemiprimeCirclePrefix.case4
  · exact SemiprimeCirclePrefix.case5
  · exact SemiprimeCirclePrefix.case6
  · exact SemiprimeCirclePrefix.case7
  · exact SemiprimeCirclePrefix.case8
  · exact SemiprimeCirclePrefix.case9
  · exact SemiprimeCirclePrefix.case10
  · exact SemiprimeCirclePrefix.case11
  · exact SemiprimeCirclePrefix.case12
  · exact SemiprimeCirclePrefix.case13
  · exact SemiprimeCirclePrefix.case14
  · exact SemiprimeCirclePrefix.case15
  · exact SemiprimeCirclePrefix.case16
  · exact SemiprimeCirclePrefix.case17
  · exact SemiprimeCirclePrefix.case18
  · exact SemiprimeCirclePrefix.case19
  · exact SemiprimeCirclePrefix.case20
  · exact SemiprimeCirclePrefix.case21
  · exact SemiprimeCirclePrefix.case22
