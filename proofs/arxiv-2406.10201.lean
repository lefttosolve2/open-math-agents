import OMAStatements.S_arxiv_2406_10201
import Mathlib

/-!
From `a * b = b * a + d a * d b` with `a = b` we get `d a * d a = 0`, and in characteristic 2,
`(a + b) ^ 2 = a ^ 2 + b ^ 2 + d a * d b`. The upper-left entry of a product of two block
matrices is `P + X` with `P = sum F F'` (killed by `d`) and `X = sum (C dB' + dC B')`, each summand
killed by `d` and squaring to zero. Hence its square is `sum F^2 F'^2`, so entrywise squaring of
the upper-left block is multiplicative; it lands in the kernel of `d`, and `toHomUnits` finishes.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  classical
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  have hsq0 : ∀ a : A, d a * d a = 0 := fun a =>
    add_left_cancel ((hcomm a a).symm.trans (add_zero (a * a)).symm)
  have dsq : ∀ a : A, d (a * a) = 0 := fun a => by
    rw [hprod, hcomm a (d a), hdd, mul_zero, add_zero, CharTwo.add_self_eq_zero]
  have sqsum : ∀ a b : A, (a + b) * (a + b) = a * a + b * b + d a * d b := fun a b => by
    calc (a + b) * (a + b) = a * a + (b * a + d a * d b) + (b * a + b * b) := by
          rw [add_mul, mul_add, mul_add, hcomm a b]
      _ = a * a + b * b + d a * d b + (b * a + b * a) := by abel
      _ = a * a + b * b + d a * d b := by rw [CharTwo.add_self_eq_zero, add_zero]
  have hss : ∀ {ι : Type} (s : Finset ι) (t : ι → A), (∀ i ∈ s, d (t i) = 0) →
      (∑ i ∈ s, t i) * (∑ i ∈ s, t i) = ∑ i ∈ s, t i * t i := by
    intro ι s t ht
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, sqsum, ht a (Finset.mem_insert_self a s),
        zero_mul, add_zero, ih (fun i hi => ht i (Finset.mem_insert_of_mem hi))]
  have hx0 : ∀ c b : A, (c * d b + d c * b) * (c * d b + d c * b) = 0 := fun c b => by
    have e1 : d b * c = c * d b := by rw [hcomm (d b) c, hdd, zero_mul, add_zero]
    have e2 : b * d c = d c * b := by rw [hcomm b (d c), hdd, mul_zero, add_zero]
    have e3 : d b * d c = d c * d b := by rw [hcomm (d b) (d c), hdd, zero_mul, add_zero]
    have t1 : c * d b * (c * d b) = 0 := by
      rw [mul_assoc, ← mul_assoc (d b) c, e1, mul_assoc c (d b) (d b), hsq0 b, mul_zero, mul_zero]
    have t2 : d c * b * (d c * b) = 0 := by
      rw [mul_assoc, ← mul_assoc b (d c), e2, ← mul_assoc (d c) (d c * b) b,
        ← mul_assoc (d c) (d c) b, hsq0 c, zero_mul, zero_mul]
    have t3 : d c * d b * (d c * d b) = 0 := by
      rw [mul_assoc, ← mul_assoc (d b) (d c), e3, mul_assoc (d c) (d b) (d b), hsq0 b, mul_zero,
        mul_zero]
    rw [sqsum, hprod, hprod, hdd, hdd, mul_zero, add_zero, zero_mul, zero_add, t1, t2, t3,
      add_zero, add_zero]
  have hkey : ∀ (F F' : Fin m → A) (C B : Fin n → A), (∀ k, d (F k) = 0) → (∀ k, d (F' k) = 0) →
      (∑ k, F k * F' k + (∑ l, C l * d (B l) + ∑ l, d (C l) * B l)) ^ 2 =
        ∑ k, F k ^ 2 * F' k ^ 2 := by
    intro F F' C B hF hF'
    have hP : ∀ k, d (F k * F' k) = 0 := fun k => by
      rw [hprod, hF, hF', zero_mul, mul_zero, add_zero]
    have hX : ∀ l, d (C l * d (B l) + d (C l) * B l) = 0 := fun l => by
      rw [map_add, hprod, hprod, hdd, hdd, mul_zero, zero_mul, add_zero, zero_add,
        CharTwo.add_self_eq_zero]
    have hdP : d (∑ k, F k * F' k) = 0 := by
      rw [map_sum]
      exact Finset.sum_eq_zero (fun k _ => hP k)
    have hX0 : ∑ l, (C l * d (B l) + d (C l) * B l) * (C l * d (B l) + d (C l) * B l) = 0 :=
      Finset.sum_eq_zero (fun l _ => hx0 (C l) (B l))
    rw [← Finset.sum_add_distrib, pow_two, sqsum, hdP, zero_mul, add_zero,
      hss Finset.univ (fun k => F k * F' k) (fun k _ => hP k),
      hss Finset.univ (fun l => C l * d (B l) + d (C l) * B l) (fun l _ => hX l), hX0, add_zero]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [pow_two, pow_two, mul_assoc, ← mul_assoc (F' k) (F k), hcomm (F' k) (F k), hF', zero_mul,
      add_zero]
    simp only [mul_assoc]
  have hentry : ∀ g h : G, ∀ i j, ((g * h).val.val (Sum.inl i) (Sum.inl j)) ^ 2 =
      ∑ k, (g.val.val (Sum.inl i) (Sum.inl k)) ^ 2 * (h.val.val (Sum.inl k) (Sum.inl j)) ^ 2 := by
    intro g h i j
    obtain ⟨F, C, B, D, E, hF, hg⟩ := (hG g.1).1 g.2
    obtain ⟨F', C', B', D', E', hF', hh⟩ := (hG h.1).1 h.2
    simp only [Subgroup.coe_mul, Units.val_mul, hg, hh, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
    exact hkey (fun k => F i k) (fun k => F' k j) (fun l => C i l) (fun l => B' l j)
      (fun k => hF i k) (fun k => hF' k j)
  have hfix : ∀ a : A, a ^ 2 ∈ OMA.S_arxiv_2406_10201.fixedRing d h1 hprod := fun a =>
    show d (a ^ 2) = 0 by rw [pow_two]; exact dsq a
  let φ : G →* Matrix (Fin m) (Fin m) (OMA.S_arxiv_2406_10201.fixedRing d h1 hprod) :=
    { toFun := fun g => Matrix.of fun i j => ⟨(g.val.val (Sum.inl i) (Sum.inl j)) ^ 2, hfix _⟩
      map_one' := by
        refine Matrix.ext fun i j => Subtype.ext ?_
        by_cases hij : i = j
        · subst hij
          simp
        · simp [hij]
      map_mul' := by
        intro g h
        refine Matrix.ext fun i j => Subtype.ext ?_
        simp only [Matrix.mul_apply, Matrix.of_apply, AddSubmonoidClass.coe_finsetSum,
          MulMemClass.coe_mul]
        exact hentry g h i j }
  exact ⟨φ.toHomUnits, fun g i j => rfl⟩
