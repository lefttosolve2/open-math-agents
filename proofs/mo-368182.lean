import OMAStatements.S_mo_368182

open Finset OMA.S_mo_368182

private lemma product_by_color {R : Type} [CommMonoid R] {d : ℕ}
    {J : Type} [Fintype J] (c : J → Option (Fin d)) (w : Fin d → R) :
    (∏ j, (c j).elim 1 w) = ∏ k, w k ^ (univ.filter fun j => c j = some k).card := by
  classical
  rw [← Finset.prod_fiberwise_of_maps_to
    (s := (univ : Finset J)) (t := (univ : Finset (Option (Fin d))))
    (g := c) (f := fun j => (c j).elim 1 w) (fun _ _ => mem_univ _)]
  rw [Fintype.prod_option]
  have emptyWeight : (∏ j ∈ univ.filter (fun j => c j = none), (c j).elim 1 w) = 1 := by
    apply prod_eq_one
    intro j hj
    rw [(mem_filter.mp hj).2]
    rfl
  rw [emptyWeight, one_mul]
  refine prod_congr rfl fun k _ => ?_
  rw [← prod_const]
  apply prod_congr rfl
  intro j hj
  rw [(mem_filter.mp hj).2]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  let weight (ij : Fin m × Fin n) (o : Option (Fin d)) :=
    o.elim 1 (fun k => x ij.1 k * y ij.2 k)
  have expanded : (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ c : Fin m × Fin n → Option (Fin d), ∏ ij, weight ij (c ij) := by
    rw [← Fintype.prod_sum]
    rw [Fintype.prod_prod_type]
    simp [weight, Fintype.sum_option]
  rw [expanded, ← sum_fiberwise_of_maps_to
    (s := (univ : Finset (Fin m × Fin n → Option (Fin d))))
    (t := univ.image degrees) (g := degrees)
    (f := fun c => ∏ ij, weight ij (c ij)) (fun c hc => mem_image.mpr ⟨c, hc, rfl⟩)]
  refine sum_congr rfl fun e _ => ?_
  rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
  refine sum_congr rfl fun c hc => ?_
  rw [← (mem_filter.mp hc).2]
  have factor (ij : Fin m × Fin n) :
      weight ij (c ij) = (c ij).elim 1 (x ij.1) * (c ij).elim 1 (y ij.2) := by
    cases c ij <;> simp [weight]
  simp_rw [factor, prod_mul_distrib]
  congr 1
  · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
    simp_rw [product_by_color, degrees]
  · rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
    simp_rw [product_by_color, degrees]
