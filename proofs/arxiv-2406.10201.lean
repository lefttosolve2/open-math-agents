import OMAStatements.S_arxiv_2406_10201
import Mathlib

open OMA.S_arxiv_2406_10201

/- Serina Hu, arXiv:2406.10201, Proposition 4.29.
The two cross terms in the top-left block form one derivative.
Its square vanishes; the other terms lie in the fixed subring. -/
theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  classical
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  let R := fixedRing d h1 hprod
  have central {x : A} (hx : d x = 0) (y : A) : Commute x y := by
    simpa [Commute, SemiconjBy, hx] using hcomm x y
  have add_sq_fixed {x : A} (hx : d x = 0) (y : A) :
      (x+y)^2 = x^2 + y^2 := by
    have hc := (central hx y).eq
    simp only [pow_two, add_mul, mul_add]
    rw [← hc]
    have hz := CharTwo.add_self_eq_zero (x*y)
    calc
      _ = x*x + (x*y + x*y) + y*y := by abel
      _ = _ := by rw [hz, add_zero]
  have dsquare (x : A) : (d x)^2 = 0 := by
    have hx := hcomm x x
    rw [pow_two]
    exact add_left_cancel (show x*x + d x * d x = x*x + 0 by rw [← hx, add_zero])
  have sqsum {ι : Type} (s : Finset ι) (v : ι → A)
      (he : ∀ k, d (v k) = 0) : (∑ k ∈ s, v k)^2 = ∑ k ∈ s, (v k)^2 := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq_fixed (he i), ih]
  have evenEntry (g : G) (i j : Fin m) : d (g.val.val (Sum.inl i) (Sum.inl j)) = 0 := by
    obtain ⟨F,C,B,D,E,hF,heq⟩ := (hG g.val).mp g.property
    rw [heq]
    exact hF i j
  let entry (g : G) (i j : Fin m) : R := ⟨g.val.val (Sum.inl i) (Sum.inl j) ^ 2, by
    change d (_ ^ 2) = 0
    simp [pow_two, hprod, evenEntry]⟩
  let h : G →* Matrix (Fin m) (Fin m) R :=
    {toFun := fun g => Matrix.of (entry g)
     map_one' := by
       ext i j
       by_cases he : i=j <;> simp [entry, Matrix.one_apply, he]
     map_mul' := by
       intro g h
       ext i j
       change ((g.val.val * h.val.val) (Sum.inl i) (Sum.inl j))^2 =
         ((R.subtype) (∑ l, entry g i l * entry h l j))
       rw [map_sum]
       change _ = ∑ l : Fin m, (g.val.val (Sum.inl i) (Sum.inl l))^2 *
         (h.val.val (Sum.inl l) (Sum.inl j))^2
       obtain ⟨F,C,B,D,E,hF,eg⟩ := (hG g.val).mp g.property
       obtain ⟨F',C',B',D',E',hF',eh⟩ := (hG h.val).mp h.property
       rw [eg,eh,Matrix.mul_apply]
       simp only [Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
         Matrix.fromBlocks_apply₂₁, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
       have cross : (∑ k, C i k * d (B' k j)) + (∑ k, d (C i k) * B' k j) =
           d (∑ k, C i k * B' k j) := by
         simp [map_sum, hprod, Finset.sum_add_distrib, add_comm]
       rw [cross]
       have heven (k : Fin m) : d (F i k * F' k j) = 0 := by simp [hprod,hF,hF']
       rw [add_sq_fixed (by simp [map_sum, heven]), dsquare, add_zero,
         sqsum Finset.univ _ heven]
       exact Finset.sum_congr rfl fun k _ => (central (hF i k) (F' k j)).mul_pow 2 }
  exact ⟨h.toHomUnits, fun _ _ _ => rfl⟩
