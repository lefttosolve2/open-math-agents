import OMAStatements.S_mo_379144

open OMA.S_mo_379144

theorem OMA.solution : type_of% @OMA.S_mo_379144.main := by
  intro K _ S b w x
  classical
  dsimp only
  have hsign (n : ℤ) : sign ((-n) * n) = sign n := by
    have h : Even ((-n) * n) ↔ Even n := by
      rw [Int.even_mul]
      constructor
      · rintro (hn | hn)
        · simpa using hn.neg
        · exact hn
      · intro hn
        exact Or.inr hn
    simp only [sign, h]
  have hsum :
      (∑ i : (n : ↥S) × Fin (b n), sign i.1.val * w i.1.val) =
        ∑ n ∈ S, sign n * w n * (b n : ℤ) := by
    calc
      (∑ i : (n : ↥S) × Fin (b n), sign i.1.val * w i.1.val)
          = ∑ n : ↥S, ∑ k : Fin (b n), sign n.val * w n.val := by
              simp only [Fintype.sum_sigma]
      _ = ∑ n : ↥S, (sign n.val * w n.val) * (b n : ℤ) := by
              apply Finset.sum_congr rfl
              intro n _
              rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
              ring
      _ = ∑ n ∈ S, sign n * w n * (b n : ℤ) := by
              exact Finset.sum_coe_sort S
                (fun n : ℤ => sign n * w n * (b n : ℤ))
  have hfinal :
      (∑ i : (n : ↥S) × Fin (b n),
          (sign i.1.val : K) * ((w i.1.val : K) * x)) =
        ((∑ n ∈ S, sign n * w n * (b n : ℤ) : ℤ) : K) * x := by
    calc
      (∑ i : (n : ↥S) × Fin (b n),
          (sign i.1.val : K) * ((w i.1.val : K) * x))
          = (∑ i : (n : ↥S) × Fin (b n),
              ((sign i.1.val * w i.1.val : ℤ) : K)) * x := by
                rw [Finset.sum_mul]
                apply Finset.sum_congr rfl
                intro i _
                rw [Int.cast_mul]
                ring
      _ = ((∑ i : (n : ↥S) × Fin (b n),
              sign i.1.val * w i.1.val : ℤ) : K) * x := by
                rw [Int.cast_sum]
      _ = ((∑ n ∈ S, sign n * w n * (b n : ℤ) : ℤ) : K) * x := by
                rw [hsum]
  simpa only [cap, braid, weighted, cup, hsign, if_true] using hfinal
