import OMAStatements.S_arxiv_2406_10201
import Mathlib

namespace OMA.S_arxiv_2406_10201

section alg
variable {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (hcomm : ∀ a b, a * b = b * a + d a * d b)
include hcomm

lemma dsq (a : A) : d a * d a = 0 := by
  have := hcomm a a
  simpa using this

lemma sq_add' (x y : A) : (x + y) ^ 2 = x ^ 2 + y ^ 2 + d x * d y := by
  have h := hcomm x y
  have h2 : y * x + y * x = 0 := CharTwo.add_self_eq_zero _
  rw [sq, sq, sq, add_mul, mul_add, mul_add, h]
  rw [show x * x + (y * x + d x * d y) + (y * x + y * y) =
    x * x + y * y + d x * d y + (y * x + y * x) by abel, h2, add_zero]

lemma sq_sum_closed {ι : Type*} (s : Finset ι) (a : ι → A) (ha : ∀ k ∈ s, d (a k) = 0) :
    (∑ k ∈ s, a k) ^ 2 = ∑ k ∈ s, a k ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk, sq_add' d hcomm,
      ih (fun l hl => ha l (Finset.mem_insert_of_mem hl)), ha k (Finset.mem_insert_self k s)]
    simp

lemma mul_sq_closed (x y : A) (hx : d x = 0) : (x * y) ^ 2 = x ^ 2 * y ^ 2 := by
  have h : y * x = x * y := by rw [hcomm y x, hx, mul_zero, add_zero]
  rw [sq, sq, sq, mul_assoc, ← mul_assoc y x y, h, mul_assoc, mul_assoc]

omit hcomm in
include hprod in
lemma d_sq (hdd : ∀ a, d (d a) = 0) (hcomm : ∀ a b, a * b = b * a + d a * d b) (a : A) :
    d (a ^ 2) = 0 := by
  have h : a * d a = d a * a := by
    rw [hcomm a (d a), hdd, mul_zero, add_zero]
  rw [sq, hprod, h]
  exact CharTwo.add_self_eq_zero _

end alg

end OMA.S_arxiv_2406_10201

open OMA.S_arxiv_2406_10201 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  have hmul : ∀ g h : G, ∀ i j : Fin m, ((g * h).val.val (Sum.inl i) (Sum.inl j)) ^ 2 =
      ∑ k, (g.val.val (Sum.inl i) (Sum.inl k)) ^ 2 * (h.val.val (Sum.inl k) (Sum.inl j)) ^ 2 := by
    intro g h i j
    obtain ⟨F, C, B, D, E, hF, hg⟩ := (hG g.val).1 g.prop
    obtain ⟨F', C', B', D', E', hF', hh⟩ := (hG h.val).1 h.prop
    have e : (g * h).val.val = g.val.val * h.val.val := rfl
    rw [e, hg, hh]
    simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl,
      Sum.elim_inr]
    have hQ : ∑ k, C i k * d (B' k j) + ∑ k, d (C i k) * B' k j =
        d (∑ k, C i k * B' k j) := by
      rw [map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hprod]; abel
    rw [hQ, sq_add' d hcomm, hdd, mul_zero, add_zero, sq (d _), dsq d hcomm, add_zero,
      sq_sum_closed d hcomm]
    · exact Finset.sum_congr rfl fun k _ => mul_sq_closed d hcomm _ _ (hF i k)
    · intro k _; rw [hprod, hF, hF', zero_mul, mul_zero, add_zero]
  let Φ : G → Matrix (Fin m) (Fin m) (fixedRing d h1 hprod) := fun g i j =>
    ⟨(g.val.val (Sum.inl i) (Sum.inl j)) ^ 2, d_sq d hprod hdd hcomm _⟩
  let φ : G →* Matrix (Fin m) (Fin m) (fixedRing d h1 hprod) :=
    { toFun := Φ
      map_one' := by
        ext i j
        show ((1 : G).val.val (Sum.inl i) (Sum.inl j)) ^ 2 =
          (((1 : Matrix (Fin m) (Fin m) (fixedRing d h1 hprod)) i j : fixedRing d h1 hprod) : A)
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      map_mul' := by
        intro g h
        ext i j
        show ((g * h).val.val (Sum.inl i) (Sum.inl j)) ^ 2 = ((Φ g * Φ h) i j : A)
        rw [hmul, Matrix.mul_apply]
        push_cast
        rfl }
  exact ⟨φ.toHomUnits, fun g i j => rfl⟩
