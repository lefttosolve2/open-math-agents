import OMAStatements.S_mo_368182

namespace OMA.X_mo_368182

open OMA.S_mo_368182 Finset
open scoped BigOperators

private theorem option_weights {R A D : Type} [CommMonoid R] [Fintype A]
    [Fintype D] [DecidableEq D] (c : A → Option D) (w : D → R) :
    (∏ i, (c i).elim 1 w) = ∏ d, w d ^ (univ.filter fun i => c i = some d).card := by
  rw [← Finset.prod_fiberwise' (univ : Finset A) c (fun o => o.elim 1 w)]
  rw [Fintype.prod_option]
  simp

private theorem expand {R : Type} [CommSemiring R] (m n d : ℕ)
    (x : Fin m → Fin d → R) (y : Fin n → Fin d → R) :
    (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ e ∈ (univ.image (degrees (m := m) (n := n) (d := d))),
        ((univ.filter fun c => degrees c = e).card : R) *
          (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk) := by
  classical
  let W (ij : Fin m × Fin n) (o : Option (Fin d)) := o.elim 1 (fun k => x ij.1 k * y ij.2 k)
  let M (e : (Fin m × Fin d → ℕ) × (Fin n × Fin d → ℕ)) :=
    (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk)
  have cell (ij : Fin m × Fin n) : ∑ o, W ij o = 1 + ∑ k, x ij.1 k * y ij.2 k := by
    rw [Fintype.sum_option]
    rfl
  have hmono (c : Fin m × Fin n → Option (Fin d)) :
      (∏ ij, W ij (c ij)) = M (degrees c) := by
    have hsplit (ij : Fin m × Fin n) :
        W ij (c ij) = (c ij).elim 1 (x ij.1) * (c ij).elim 1 (y ij.2) := by
      cases hc : c ij <;> simp [W, hc]
    simp_rw [hsplit]
    rw [Finset.prod_mul_distrib]
    unfold M
    congr 1
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      exact prod_congr rfl (fun i _ => option_weights (fun j => c (i,j)) (x i))
    · rw [Fintype.prod_prod_type_right, Fintype.prod_prod_type]
      exact prod_congr rfl (fun j _ => option_weights (fun i => c (i,j)) (y j))
  calc
    _ = ∏ ij, ∑ o, W ij o := by rw [Fintype.prod_prod_type]; simp_rw [cell]
    _ = ∑ c, ∏ ij, W ij (c ij) := Fintype.prod_sum W
    _ = ∑ c, M (degrees c) := sum_congr rfl (fun c _ => hmono c)
    _ = ∑ e ∈ (univ.image (degrees (m := m) (n := n) (d := d))),
          ∑ c ∈ (univ.filter fun c => degrees c = e), M e :=
      (sum_fiberwise_of_maps_to' (fun c hc => mem_image_of_mem degrees hc) M).symm
    _ = _ := by simp [M, nsmul_eq_mul, mul_assoc]

end OMA.X_mo_368182

open OMA.X_mo_368182 in
theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by
  exact expand
