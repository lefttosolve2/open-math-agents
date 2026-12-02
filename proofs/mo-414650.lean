import OMAStatements.S_mo_414650
import Mathlib

open OMA.S_mo_414650

/-- Every matrix is equivalent to one whose first row is nonnegative. -/
theorem OMA.norm414650 (n : ℕ) (A : OrthogonalTernary (n + 1)) :
    ∃ B : OrthogonalTernary (n + 1),
      Quot.mk SignedPermutation A = Quot.mk SignedPermutation B ∧
      ∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1 := by
  obtain ⟨hent, hdet, horth⟩ := A.property
  obtain ⟨t, htd⟩ : ∃ t : Fin (n + 1) → ℚ, ∀ j, t j = if A.val 0 j = -1 then -1 else 1 :=
    ⟨_, fun _ => rfl⟩
  have ht : ∀ j, t j = 1 ∨ t j = -1 := fun j => by
    rw [htd j]
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have htt : ∀ j, t j * t j = 1 := fun j => by
    rcases ht j with h | h <;> rw [h] <;> norm_num
  have hM : (Matrix.of fun i j => A.val i j * t j) = A.val * Matrix.diagonal t := by
    ext i j
    rw [Matrix.mul_diagonal, Matrix.of_apply]
  obtain ⟨B, hB⟩ : ∃ B : OrthogonalTernary (n + 1),
      B.val = Matrix.of fun i j => A.val i j * t j := by
    refine ⟨Subtype.mk (Matrix.of fun i j => A.val i j * t j) ⟨?_, ?_, ?_⟩, rfl⟩
    · intro i j
      rw [Matrix.of_apply]
      rcases hent i j with h | h | h <;> rcases ht j with h' | h' <;> rw [h, h'] <;> norm_num
    · rw [hM, Matrix.det_mul, Matrix.det_diagonal]
      refine mul_ne_zero hdet (Finset.prod_ne_zero_iff.2 fun j _ => ?_)
      rcases ht j with h | h <;> rw [h] <;> norm_num
    · intro i j hij
      refine (Finset.sum_congr rfl fun k _ => ?_).trans (horth i j hij)
      rw [Matrix.of_apply, Matrix.of_apply]
      linear_combination (A.val i k * A.val j k) * htt k
  have hs : SignedPermutation A B := by
    unfold OMA.S_mo_414650.SignedPermutation
    refine ⟨1, 1, fun _ => 1, t, fun _ => Or.inl rfl, ht, fun i j => ?_⟩
    rw [hB, Matrix.of_apply]
    simp
  refine ⟨B, Quot.sound hs, fun j => ?_⟩
  rw [hB, Matrix.of_apply, htd j]
  rcases hent 0 j with h | h | h <;> rw [h] <;> norm_num

theorem OMA.rep414650 (n : ℕ) (c : Quot (@SignedPermutation (n + 1))) :
    ∃ B : OrthogonalTernary (n + 1),
      Quot.mk SignedPermutation B = c ∧ ∀ j, B.val 0 j = 0 ∨ B.val 0 j = 1 := by
  induction c using Quot.inductionOn with
  | _ A =>
    obtain ⟨B, h1, h2⟩ := OMA.norm414650 n A
    exact ⟨B, h1.symm, h2⟩

theorem OMA.enc2_414650 (x y : ℚ) (hx : x = 0 ∨ x = 1) (hy : y = 0 ∨ y = 1)
    (h : (if x = 0 then (0 : Fin 2) else 1) = (if y = 0 then 0 else 1)) : x = y := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;>
    first | rfl | (exfalso; norm_num at h)

theorem OMA.enc3_414650 (x y : ℚ) (hx : x = -1 ∨ x = 0 ∨ x = 1) (hy : y = -1 ∨ y = 0 ∨ y = 1)
    (h : (if x = 0 then (0 : Fin 3) else if x = 1 then 1 else 2)
      = (if y = 0 then 0 else if y = 1 then 1 else 2)) : x = y := by
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | rfl | (exfalso; norm_num at h; done) | (exfalso; norm_num at h; revert h; decide)

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  choose rep hrep hrow using OMA.rep414650 n
  have hf : Function.Injective
      (fun c : Quot (@SignedPermutation (n + 1)) =>
        ((fun j => if (rep c).val 0 j = 0 then (0 : Fin 2) else 1,
          fun i j => if (rep c).val (Fin.succ i) j = 0 then (0 : Fin 3)
            else if (rep c).val (Fin.succ i) j = 1 then 1 else 2) :
          (Fin (n + 1) → Fin 2) × (Fin n → Fin (n + 1) → Fin 3))) := by
    intro c1 c2 h
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    have hval : (rep c1).val = (rep c2).val := by
      ext i j
      induction i using Fin.cases with
      | zero => exact OMA.enc2_414650 _ _ (hrow c1 j) (hrow c2 j) (congrFun h1 j)
      | succ i =>
        exact OMA.enc3_414650 _ _ ((rep c1).property.1 _ j) ((rep c2).property.1 _ j)
          (congrFun (congrFun h2 i) j)
    have hrr : rep c1 = rep c2 := Subtype.ext hval
    rw [← hrep c1, ← hrep c2, hrr]
  refine (Nat.card_le_card_of_injective _ hf).trans (le_of_eq ?_)
  simp only [Nat.card_prod, Nat.card_fun, Nat.card_fin]
  rw [← pow_mul, mul_comm (n + 1) n]
