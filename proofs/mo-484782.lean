import OMAStatements.S_mo_484782

open OMA.S_mo_484782

theorem OMA.solution : type_of% @OMA.S_mo_484782.main := by
  classical
  intro n g
  have hne (i : Fin n) : i.castSucc ≠ Fin.last n :=
    ne_of_lt (Fin.castSucc_lt_last i)
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hs : Equiv.swap i.castSucc (Fin.last n) =
        Equiv.swap j.castSucc (Fin.last n) := by
      apply mul_right_cancel
      simpa only [neighbor] using hij
    have hc : (i.castSucc : Fin (n + 1)) = j.castSucc := by
      simpa using congrArg (fun e : Perm n => e (Fin.last n)) hs
    apply Fin.ext
    simpa using congrArg Fin.val hc
  · intro i
    constructor
    · intro h
      have hs : Equiv.swap i.castSucc (Fin.last n) = 1 := by
        apply mul_right_cancel
        simpa only [neighbor, one_mul] using h
      have hc : (i.castSucc : Fin (n + 1)) = Fin.last n := by
        simpa using congrArg (fun e : Perm n => e (Fin.last n)) hs
      exact hne i hc
    · simp [neighbor, ← mul_assoc]
  · have hpar (i : Fin n) : parity n (neighbor n i g) = -parity n g := by
      simp [parity, neighbor, Equiv.Perm.sign_swap (hne i)]
    calc
      lap n (parity n) g = ∑ _i : Fin n, (2 * parity n g) := by
        unfold lap
        apply Finset.sum_congr rfl
        intro i _
        rw [hpar]
        ring
      _ = 2 * (n : ℤ) * parity n g := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
