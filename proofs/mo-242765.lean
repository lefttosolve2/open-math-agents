import OMAStatements.S_mo_242765

open Finset Polynomial OMA.S_mo_242765

namespace OMA.X_mo_242765

private def shift : ℕ ↪ ℕ := ⟨Nat.succ, fun _ _ h => Nat.succ.inj h⟩

private noncomputable def weight (A : Finset ℕ) : ℤ[X] := X ^ (∑ i ∈ A, i)

private lemma zero_not_mem_shift (n : ℕ) : 0 ∉ (range n).map shift := by
  simp [mem_map, shift]

private lemma shifted_sum (n k : ℕ) :
    (∑ A ∈ ((range n).map shift).powersetCard k, weight A) =
      X ^ k * ∑ A ∈ (range n).powersetCard k, weight A := by
  rw [powersetCard_map, sum_map, mul_sum]
  apply sum_congr rfl
  intro A hA
  change X ^ (∑ i ∈ A.map shift, i) = X ^ k * X ^ (∑ i ∈ A, i)
  have hc := (mem_powersetCard.mp hA).2
  rw [sum_map]
  have hs (i : ℕ) : shift i = i + 1 := rfl
  simp_rw [hs]
  rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hc, pow_add, mul_comm]
  rfl

private lemma add_vertex (n k : ℕ) :
    (∑ A ∈ (range (n + 1)).powersetCard (k + 1), weight A) =
      X ^ (k + 1) * (∑ A ∈ (range n).powersetCard (k + 1), weight A) +
      X ^ k * (∑ A ∈ (range n).powersetCard k, weight A) := by
  let s := (range n).map shift
  have h0 : 0 ∉ s := zero_not_mem_shift n
  have hr : range (n + 1) = insert 0 s := by
    ext i
    cases i with
    | zero => simp
    | succ i =>
      simp only [s, mem_range, mem_insert, Nat.succ_ne_zero, false_or, Nat.succ_lt_succ_iff, mem_map]
      change i < n ↔ ∃ a < n, a.succ = i.succ
      simp
  have hn (A : Finset ℕ) (hA : A ∈ s.powersetCard k) : 0 ∉ A :=
    fun h => h0 ((mem_powersetCard.mp hA).1 h)
  have hdis : Disjoint (s.powersetCard (k + 1)) ((s.powersetCard k).image (insert 0)) := by
    refine disjoint_left.mpr fun A hA hA' => ?_
    obtain ⟨B, _, rfl⟩ := mem_image.mp hA'
    exact h0 ((mem_powersetCard.mp hA).1 (mem_insert_self _ _))
  have hinj : Set.InjOn (fun A : Finset ℕ => insert 0 A) (↑(s.powersetCard k) : Set (Finset ℕ)) := by
    intro A hA B hB he
    simpa [erase_insert (hn A hA), erase_insert (hn B hB)] using congrArg (fun t => t.erase 0) he
  rw [hr, powersetCard_succ_insert h0, sum_union hdis, sum_image hinj, shifted_sum]
  congr 1
  rw [← shifted_sum]
  refine sum_congr rfl fun A hA => ?_
  simp [weight, sum_insert (hn A hA)]

end OMA.X_mo_242765

open OMA.X_mo_242765

theorem OMA.solution : type_of% @OMA.S_mo_242765.main := by
  intro n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp [gauss]
    | succ k =>
      have he : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ := powersetCard_eq_empty.mpr (by simp)
      simp [gauss, he]
  | succ n ih =>
    intro k
    cases k with
    | zero => simp [gauss]
    | succ k =>
      change (∑ A ∈ (range (n + 1)).powersetCard (k + 1), weight A) = _
      rw [add_vertex, show (∑ A ∈ (range n).powersetCard (k + 1), weight A) =
        X ^ ((k + 1).choose 2) * gauss n (k + 1) from ih (k + 1),
        show (∑ A ∈ (range n).powersetCard k, weight A) = X ^ (k.choose 2) * gauss n k from ih k,
        gauss]
      have he : (X : ℤ[X]) ^ k * X ^ (k.choose 2) = X ^ ((k + 1).choose 2) := by
        rw [← pow_add, Nat.choose_succ_succ']
        simp
      rw [← mul_assoc (X ^ k) (X ^ (k.choose 2)), he]
      ring
