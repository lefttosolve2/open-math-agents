import OMAStatements.S_mo_209580

open OMA.S_mo_209580

namespace OMA.P_mo_209580

private lemma binomInt_ofNat (n k : ℕ) :
    binomInt n (k : ℤ) = (Nat.choose n k : ℤ) := by
  simp [binomInt]

private lemma part1 (t : ℕ) (a : Fin t → ℕ) : (binomMat a 0).det = 1 := by
  have htri : (binomMat a 0).IsLowerTriangular := by
    intro i j hij
    have hij' : i.val < j.val := hij
    simp only [binomMat, Matrix.of_apply, add_zero, binomInt]
    have hnonneg : (0 : ℤ) ≤ (a i : ℤ) - (i.val : ℤ) + (j.val : ℤ) := by omega
    rw [if_pos hnonneg]
    have hgt : a i < ((a i : ℤ) - (i.val : ℤ) + (j.val : ℤ)).toNat := by omega
    simp [Nat.choose_eq_zero_of_lt hgt]
  rw [Matrix.det_of_isLowerTriangular (binomMat a 0) htri]
  apply Finset.prod_eq_one
  intro i _
  simp [binomMat, binomInt]

private lemma choose_right_id (a c : ℕ) :
    ((a + 1 : ℤ)) * (Nat.choose (a + c) (a + 1) : ℤ) =
      (c : ℤ) * (Nat.choose (a + c) a : ℤ) := by
  have h := Nat.choose_succ_right_eq (a + c) a
  have hsub : a + c - a = c := by omega
  rw [hsub] at h
  have hz : ((Nat.choose (a + c) (a + 1) * (a + 1) : ℕ) : ℤ) =
      ((Nat.choose (a + c) a * c : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hz
  linarith

private lemma choose_left_id (a c : ℕ) (ha : 1 ≤ a) :
    ((c + 1 : ℤ)) * (Nat.choose (a + c) (a - 1) : ℤ) =
      (a : ℤ) * (Nat.choose (a + c) a : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  simp only [Nat.succ_eq_add_one]
  have h := Nat.choose_succ_right_eq (k + 1 + c) k
  have hsub : k + 1 + c - k = c + 1 := by omega
  rw [hsub] at h
  have hsub2 : k + 1 - 1 = k := by omega
  rw [hsub2]
  have hz : ((Nat.choose (k + 1 + c) (k + 1) * (k + 1) : ℕ) : ℤ) =
      ((Nat.choose (k + 1 + c) k * (c + 1) : ℕ) : ℤ) := by exact_mod_cast h
  push_cast at hz ⊢
  linarith

private lemma part2 (a₁ a₂ c : ℕ) (ha₂ : 1 ≤ a₂) :
    ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a₁, a₂] c).det =
      ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
        ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ)) := by
  rw [Matrix.det_fin_two]
  have h00 : binomMat ![a₁, a₂] c 0 0 = (Nat.choose (a₁ + c) a₁ : ℤ) := by
    simp [binomMat, binomInt]
  have h11 : binomMat ![a₁, a₂] c 1 1 = (Nat.choose (a₂ + c) a₂ : ℤ) := by
    simp [binomMat, binomInt]
  have h01 : binomMat ![a₁, a₂] c 0 1 = (Nat.choose (a₁ + c) (a₁ + 1) : ℤ) := by
    simp only [binomMat, Matrix.of_apply, Matrix.cons_val_zero, Fin.val_zero, Fin.val_one,
      Nat.cast_zero, sub_zero, Nat.cast_one]
    have hcast : ((a₁ : ℤ) + 1) = ((a₁ + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [hcast, binomInt_ofNat]
  have h10 : binomMat ![a₁, a₂] c 1 0 = (Nat.choose (a₂ + c) (a₂ - 1) : ℤ) := by
    simp only [binomMat, Matrix.of_apply, Matrix.cons_val_one, Matrix.cons_val_zero,
      Fin.val_one, Fin.val_zero, Nat.cast_one, Nat.cast_zero, add_zero]
    have hcast : ((a₂ : ℤ) - 1) = ((a₂ - 1 : ℕ) : ℤ) := by omega
    rw [hcast, binomInt_ofNat]
  rw [h00, h11, h01, h10]
  have hr := choose_right_id a₁ c
  have hl := choose_left_id a₂ c ha₂
  calc
    ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) *
        ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ) -
          (Nat.choose (a₁ + c) (a₁ + 1) : ℤ) * (Nat.choose (a₂ + c) (a₂ - 1) : ℤ))
      = (Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ) *
          ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) -
        ((a₁ + 1 : ℤ) * (Nat.choose (a₁ + c) (a₁ + 1) : ℤ)) *
          ((c + 1 : ℤ) * (Nat.choose (a₂ + c) (a₂ - 1) : ℤ)) := by ring
    _ = (Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ) *
          ((a₁ + 1 : ℤ) * (c + 1 : ℤ)) -
        ((c : ℤ) * (Nat.choose (a₁ + c) a₁ : ℤ)) *
          ((a₂ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) := by rw [hr, hl]
    _ = ((Nat.choose (a₁ + c) a₁ : ℤ) * (Nat.choose (a₂ + c) a₂ : ℤ)) *
          ((a₁ + 1 : ℤ) * (c + 1 : ℤ) - (c : ℤ) * (a₂ : ℤ)) := by ring

private lemma part3 (a c : ℕ) (ha : 1 ≤ a) :
    ((a + 1 : ℤ) * (c + 1 : ℤ)) * (binomMat ![a, a] c).det =
      ((Nat.choose (a + c) a : ℤ) ^ 2) * ((a + c + 1 : ℤ)) := by
  rw [part2 a a c ha]
  ring

end OMA.P_mo_209580

theorem OMA.solution : type_of% @OMA.S_mo_209580.main :=
  ⟨OMA.P_mo_209580.part1, OMA.P_mo_209580.part2, OMA.P_mo_209580.part3⟩
