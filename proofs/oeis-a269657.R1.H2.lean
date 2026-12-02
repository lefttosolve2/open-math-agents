import OMAReductions.R_oeis_a269657_R1

-- Step oeis-a269657.R1.H2: hypothesis H2 of reduction oeis-a269657.R1
-- Credit: @jeroenwollaars

namespace OMA.Proof_oeis_a269657_R1_H2

open OMA.S_oeis_a269657

private def badArr {n : ℕ} (x : Fin n) : Fin 4 → Fin (n + 1) :=
  fun k => if k.val % 2 = 0 then x.castSucc else x.succ

private lemma badArr_inj {n : ℕ} : Function.Injective (@badArr n) := by
  intro x y h
  have h0 := congrFun h 0
  simp only [badArr, Fin.val_zero, Nat.zero_mod, ↓reduceIte] at h0
  exact Fin.castSucc_injective n h0

private lemma a_eq_int (n : ℕ) : (a n : ℤ) = ((n : ℤ) + 1) ^ 4 - (n : ℤ) := by
  have hbad : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) =>
      repeated (fun i => (v i : ℕ))) = Finset.univ.image (@badArr n) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, j, hij, h0, h1, hstep⟩
      fin_cases i <;> fin_cases j <;> dsimp [Fin.castSucc, Fin.succ] at hij h0 h1 hstep
      · exact (lt_irrefl _ hij).elim
      · omega
      · have hv0 : (v 0).val < n := by have := (v 1).isLt; omega
        refine ⟨⟨(v 0).val, hv0⟩, ?_⟩
        funext k
        fin_cases k <;> apply Fin.ext <;> dsimp [badArr, Fin.castSucc, Fin.succ] <;> omega
      · exact ((by decide : ¬ ((1 : Fin 3) < 0)) hij).elim
      · exact (lt_irrefl _ hij).elim
      · omega
      · exact ((by decide : ¬ ((2 : Fin 3) < 0)) hij).elim
      · exact ((by decide : ¬ ((2 : Fin 3) < 1)) hij).elim
      · exact (lt_irrefl _ hij).elim
    · rintro ⟨x, rfl⟩
      refine ⟨0, 2, by decide, ?_, ?_, ?_⟩ <;>
        simp [badArr, Fin.castSucc, Fin.succ]
  have hcard_bad : (Finset.univ.filter fun v : Fin 4 → Fin (n + 1) =>
      repeated (fun i => (v i : ℕ))).card = n := by
    rw [hbad, Finset.card_image_of_injective _ badArr_inj, Finset.card_fin]
  have htotal : a n + n = (n + 1) ^ 4 := by
    unfold a
    have hsum := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin 4 → Fin (n + 1))))
      (p := fun v => repeated (fun i => (v i : ℕ)))
    have huniv : (Finset.univ : Finset (Fin 4 → Fin (n + 1))).card = (n + 1) ^ 4 := by
      simp [Fintype.card_pi]
    omega
  have htotal_z : (a n : ℤ) + (n : ℤ) = ((n : ℤ) + 1) ^ 4 := by exact_mod_cast htotal
  omega

end OMA.Proof_oeis_a269657_R1_H2

theorem OMA.solution : OMA.R_oeis_a269657_R1.H2 := by
  intro n hn
  rw [OMA.Proof_oeis_a269657_R1_H2.a_eq_int n,
      OMA.Proof_oeis_a269657_R1_H2.a_eq_int (n - 1),
      OMA.Proof_oeis_a269657_R1_H2.a_eq_int (n - 2),
      OMA.Proof_oeis_a269657_R1_H2.a_eq_int (n - 3),
      OMA.Proof_oeis_a269657_R1_H2.a_eq_int (n - 4),
      OMA.Proof_oeis_a269657_R1_H2.a_eq_int (n - 5)]
  have e1 : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := by omega
  have e2 : ((n - 2 : ℕ) : ℤ) = (n : ℤ) - 2 := by omega
  have e3 : ((n - 3 : ℕ) : ℤ) = (n : ℤ) - 3 := by omega
  have e4 : ((n - 4 : ℕ) : ℤ) = (n : ℤ) - 4 := by omega
  have e5 : ((n - 5 : ℕ) : ℤ) = (n : ℤ) - 5 := by omega
  rw [e1, e2, e3, e4, e5]
  ring
