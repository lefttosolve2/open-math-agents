import OMAStatements.S_mo_361395
import Mathlib

namespace OMA.X_mo_361395

open OMA.S_mo_361395
open scoped BigOperators

private abbrev Sol {k : ℕ} (a : Fin k → ℕ) (c : ℤ) :=
  {x : Fin k → ℕ // ((∑ i, a i * x i : ℕ) : ℤ) = c}

private theorem bounded_coordinate {k c : ℕ} (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i)
    (x : Sol a c) (i : Fin k) : x.val i ≤ c := by
  have hsum : ∑ j, a j * x.val j = c := by exact_mod_cast x.prop
  calc
    x.val i = 1 * x.val i := (one_mul _).symm
    _ ≤ a i * x.val i := Nat.mul_le_mul_right _ (ha i)
    _ ≤ ∑ j, a j * x.val j :=
      Finset.single_le_sum (f := fun j => a j * x.val j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    _ = c := hsum

private def shift {k : ℕ} (d : ℕ) (A : Finset (Fin k)) (i : Fin k) : ℕ :=
  if i ∈ A then d+1 else 0

private theorem shift_sum {k : ℕ} (a x y : Fin k → ℕ) (d : ℕ) (A : Finset (Fin k))
    (h : ∀ i, x i = y i + shift d A i) :
    ((∑ i, a i * x i : ℕ) : ℤ) =
      ((∑ i, a i * y i : ℕ) : ℤ) + (d+1) * ∑ i ∈ A, (a i : ℤ) := by
  have haux :
      ∑ i : Fin k, (a i : ℤ) * (shift d A i : ℤ) = (d+1) * ∑ i ∈ A, (a i : ℤ) := by
    rw [Finset.mul_sum, ← show Finset.univ.filter (· ∈ A) = A by ext; simp,
      Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hmem : i ∈ A <;> simp [shift, hmem, mul_comm]
  push_cast
  simp_rw [h, Nat.cast_add, mul_add, Finset.sum_add_distrib, haux]

private def translate {k : ℕ} (a : Fin k → ℕ) (c d : ℕ) (A : Finset (Fin k)) :
    {x : Sol a c // ∀ i ∈ A, d < x.val i} ≃
      Sol a ((c : ℤ) - (d+1) * ∑ i ∈ A, (a i : ℤ)) where
  toFun x := ⟨fun i => x.val.val i - shift d A i, by
    have hle (i : Fin k) : shift d A i ≤ x.val.val i := by
      by_cases hi : i ∈ A
      · simpa [shift, hi] using x.prop i hi
      · simp [shift, hi]
    have h := shift_sum a x.val.val (fun i => x.val.val i - shift d A i) d A
      (fun i => (Nat.sub_add_cancel (hle i)).symm)
    rw [x.val.prop] at h
    exact eq_sub_of_add_eq h.symm⟩
  invFun y := ⟨⟨fun i => y.val i + shift d A i, by
    have h := shift_sum a (fun i => y.val i + shift d A i) y.val d A (fun _ => rfl)
    rw [h, y.prop]
    ring⟩, by
    intro i hi
    change d < y.val i + shift d A i
    rw [shift, if_pos hi]
    omega⟩
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    funext i
    change x.val.val i - shift d A i + shift d A i = x.val.val i
    apply Nat.sub_add_cancel
    by_cases hi : i ∈ A
    · simpa [shift, hi] using x.prop i hi
    · simp [shift, hi]
  right_inv y := by
    apply Subtype.ext
    funext i
    exact Nat.add_sub_cancel _ _

private theorem count_box (k d c : ℕ) (a : Fin k → ℕ) (ha : ∀ i, 1 ≤ a i) :
    (({x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard : ℕ) : ℤ) =
        ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (-1) ^ A.card * (f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) : ℤ) := by
  classical
  let emb : Sol a c → Fin k → Fin (c+1) :=
    fun x i => ⟨x.val i, Nat.lt_succ_of_le (bounded_coordinate a ha x i)⟩
  have hemb : Function.Injective emb := by
    intro x y h
    apply Subtype.ext
    funext i
    exact congrArg Fin.val (congrFun h i)
  letI : Finite (Sol a c) := Finite.of_injective emb hemb
  letI : Fintype (Sol a c) := Fintype.ofFinite _
  let bad (i : Fin k) : Finset (Sol a c) := Finset.univ.filter fun x => d < x.val i
  let good := (Finset.univ : Finset (Fin k)).inf fun i => (bad i)ᶜ
  have hgood (x : Sol a c) : x ∈ good ↔ ∀ i, x.val i ≤ d := by
    simp [good, Finset.mem_inf, bad, not_lt]
  have hcard : good.card = {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← Nat.card_coe_set_eq]
    apply Nat.card_congr
    exact
      { toFun := fun x => ⟨x.val.val, (hgood _).mp x.prop, by exact_mod_cast x.val.prop⟩
        invFun := fun x => ⟨⟨x.val, by exact_mod_cast x.prop.2⟩, (hgood _).mpr x.prop.1⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  have himp (A : Finset (Fin k)) (x : Sol a c) :
      x ∈ A.inf bad ↔ ∀ i ∈ A, d < x.val i := by
    simp [Finset.mem_inf, bad]
  have hterm (A : Finset (Fin k)) :
      (A.inf bad).card = f a ((c : ℤ) - (d+1) * ∑ i ∈ A, (a i : ℤ)) := by
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_congr ((Equiv.subtypeEquivRight (himp A)).trans (translate a c d A))
  rw [← hcard]
  have he := Finset.inclusion_exclusion_card_inf_compl (Finset.univ : Finset (Fin k)) bad
  change (good.card : ℤ) = _ at he
  rw [he]
  simp only [hterm]

end OMA.X_mo_361395

open OMA.X_mo_361395 in
theorem OMA.solution : type_of% @OMA.S_mo_361395.main := by
  exact count_box
