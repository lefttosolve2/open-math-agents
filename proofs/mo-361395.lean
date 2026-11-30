import OMAStatements.S_mo_361395
import Mathlib

namespace OMA.P361395

open OMA.S_mo_361395

variable {k : ℕ}

def shift (d : ℕ) (A : Finset (Fin k)) (y : Fin k → ℕ) : Fin k → ℕ :=
  fun i => y i + if i ∈ A then d + 1 else 0

theorem shift_inj (d : ℕ) (A : Finset (Fin k)) : Function.Injective (shift d A) := by
  intro y z h
  funext i
  have := congrFun h i
  simp only [shift] at this
  omega

theorem sum_shift (a : Fin k → ℕ) (d : ℕ) (A : Finset (Fin k)) (y : Fin k → ℕ) :
    ∑ i, a i * shift d A y i = ∑ i, a i * y i + (d + 1) * ∑ i ∈ A, a i := by
  simp only [shift, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero]
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => by ring)

theorem f_eq (a : Fin k → ℕ) (d c : ℕ) (A : Finset (Fin k)) :
    f a ((c : ℤ) - (d + 1) * ∑ i ∈ A, (a i : ℤ)) =
      {x : Fin k → ℕ | ∑ i, a i * x i = c ∧ ∀ i ∈ A, d + 1 ≤ x i}.ncard := by
  unfold f
  rw [← Set.ncard_image_of_injective _ (shift_inj d A)]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, fun i hi => by simp [shift, hi]⟩
    rw [sum_shift]
    have : ((∑ i, a i * y i + (d + 1) * ∑ i ∈ A, a i : ℕ) : ℤ) = c := by
      push_cast at hy ⊢; linarith
    exact_mod_cast this
  · rintro ⟨hx, hA⟩
    refine ⟨fun i => x i - if i ∈ A then d + 1 else 0, ?_, ?_⟩
    · have e : shift d A (fun i => x i - if i ∈ A then d + 1 else 0) = x := by
        funext i
        simp only [shift]
        by_cases hi : i ∈ A
        · have := hA i hi; simp only [hi, if_true]; omega
        · simp [hi]
      have := sum_shift a d A (fun i => x i - if i ∈ A then d + 1 else 0)
      rw [e, hx] at this
      have h2 : ((c : ℕ) : ℤ) = ((∑ i, a i * (x i - if i ∈ A then d + 1 else 0) +
          (d + 1) * ∑ i ∈ A, a i : ℕ) : ℤ) := by rw [this]
      push_cast at h2 ⊢
      linarith
    · funext i
      simp only [shift]
      by_cases hi : i ∈ A
      · have := hA i hi; simp only [hi, if_true]; omega
      · simp [hi]

end OMA.P361395

open OMA.S_mo_361395 OMA.P361395 in
theorem OMA.solution : type_of% @OMA.S_mo_361395.main := by
  intro k d c a ha
  set U : Finset (Fin k → ℕ) := Fintype.piFinset (fun _ : Fin k => Finset.range (c + 1))
  have memU : ∀ x : Fin k → ℕ, ∑ i, a i * x i = c → x ∈ U := by
    intro x hx
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_range]
    have h1 : a i * x i ≤ ∑ j, a j * x j :=
      Finset.single_le_sum (f := fun j => a j * x j) (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
    have h2 : x i ≤ a i * x i := Nat.le_mul_of_pos_left _ (ha i)
    omega
  set S := U.filter (fun x => ∑ i, a i * x i = c)
  have hT : ∀ A : Finset (Fin k),
      {x : Fin k → ℕ | ∑ i, a i * x i = c ∧ ∀ i ∈ A, d + 1 ≤ x i}.ncard =
        (S.filter (fun x => ∀ i ∈ A, d + 1 ≤ x i)).card := by
    intro A
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, S, Finset.mem_filter]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨memU x h1, h1⟩, h2⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
  have hB : {x : Fin k → ℕ | (∀ i, x i ≤ d) ∧ ∑ i, a i * x i = c}.ncard =
      (S.filter (fun x => (Finset.univ.filter (fun i => d < x i)) = ∅)).card := by
    rw [← Set.ncard_coe_finset]
    congr 1
    ext x
    simp only [Set.mem_ofPred_eq, Finset.coe_filter, S, Finset.mem_filter, Finset.filter_eq_empty_iff,
      Finset.mem_univ, true_implies, not_lt]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨⟨memU x h2, h2⟩, h1⟩
    · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h2, h1⟩
  simp_rw [f_eq, hT]
  rw [hB]
  have hfilt : ∀ x : Fin k → ℕ, (Finset.univ : Finset (Fin k)).powerset.filter
      (fun A => ∀ i ∈ A, d + 1 ≤ x i) = (Finset.univ.filter (fun i => d < x i)).powerset := by
    intro x
    ext A
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and]
    constructor
    · intro h i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have := h i hi; omega
    · intro h i hi
      have := h hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      omega
  have hx : ∀ x : Fin k → ℕ, ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
      (if (∀ i ∈ A, d + 1 ≤ x i) then (-1 : ℤ) ^ A.card else 0) =
        if Finset.univ.filter (fun i => d < x i) = ∅ then 1 else 0 := by
    intro x
    rw [← Finset.sum_filter, hfilt x, Finset.sum_powerset_neg_one_pow_card]
  calc (((S.filter (fun x => Finset.univ.filter (fun i => d < x i) = ∅)).card : ℕ) : ℤ)
      = ∑ x ∈ S, (if Finset.univ.filter (fun i => d < x i) = ∅ then (1 : ℤ) else 0) := by
        rw [Finset.card_filter]; push_cast; rfl
    _ = ∑ x ∈ S, ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset,
          (if (∀ i ∈ A, d + 1 ≤ x i) then (-1 : ℤ) ^ A.card else 0) :=
        Finset.sum_congr rfl (fun x _ => (hx x).symm)
    _ = ∑ A ∈ (Finset.univ : Finset (Fin k)).powerset, ∑ x ∈ S,
          (if (∀ i ∈ A, d + 1 ≤ x i) then (-1 : ℤ) ^ A.card else 0) := Finset.sum_comm
    _ = _ := by
        apply Finset.sum_congr rfl
        intro A _
        rw [Finset.card_filter]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
