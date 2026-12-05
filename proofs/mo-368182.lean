import OMAStatements.S_mo_368182
open OMA.S_mo_368182
open Finset
namespace OMAAux_S_mo_368182

theorem main_aux :
    ∀ {R : Type} [CommSemiring R] (m n d : ℕ)
      (x : Fin m → Fin d → R) (y : Fin n → Fin d → R),
      (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ e ∈ (univ.image (degrees (m := m) (n := n) (d := d))),
        ((univ.filter fun c => degrees c = e).card : R) *
          (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk)  := by
  intro R _ m n d x y
  let w : Option (Fin d) → Fin m → Fin n → R := fun o i j => o.elim 1 (fun k => x i k * y j k)
  have h1 : (∏ i, ∏ j, (1 + ∑ k, x i k * y j k)) =
      ∑ c : Fin m × Fin n → Option (Fin d), ∏ p : Fin m × Fin n, w (c p) p.1 p.2 := by
    rw [← Fintype.prod_sum (fun (p : Fin m × Fin n) (o : Option (Fin d)) => w o p.1 p.2),
      Fintype.prod_prod_type]
    refine Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl (fun j _ => ?_))
    rw [Fintype.sum_option]
    rfl
  have h2 : ∀ c : Fin m × Fin n → Option (Fin d), (∏ p : Fin m × Fin n, w (c p) p.1 p.2) =
      (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) *
      (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) := by
    intro c
    have hw : ∀ p : Fin m × Fin n, w (c p) p.1 p.2 =
        (∏ k : Fin d, if c p = some k then x p.1 k else 1) *
        (∏ k : Fin d, if c p = some k then y p.2 k else 1) := by
      intro p
      cases hc : c p with
      | none => simp [w]
      | some k => simp [w, Finset.prod_ite_eq]
    have hx : (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) =
        ∏ p : Fin m × Fin n, ∏ k : Fin d, if c p = some k then x p.1 k else 1 := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl (fun i _ => ?_)
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      show x i k ^ (univ.filter fun j => c (i, j) = some k).card =
        ∏ _j ∈ univ.filter (fun j => c (i, j) = some k), x i k
      rw [Finset.prod_const]
    have hy : (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) =
        ∏ p : Fin m × Fin n, ∏ k : Fin d, if c p = some k then y p.2 k else 1 := by
      rw [Fintype.prod_prod_type, Fintype.prod_prod_type_right]
      refine Finset.prod_congr rfl (fun j _ => ?_)
      rw [Finset.prod_comm]
      refine Finset.prod_congr rfl (fun k _ => ?_)
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
      show y j k ^ (univ.filter fun i => c (i, j) = some k).card =
        ∏ _i ∈ univ.filter (fun i => c (i, j) = some k), y j k
      rw [Finset.prod_const]
    rw [hx, hy, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun p _ => hw p)
  rw [h1, ← Finset.sum_fiberwise_of_maps_to (g := degrees (m := m) (n := n) (d := d))
    (t := univ.image (degrees (m := m) (n := n) (d := d)))
    (fun c _ => Finset.mem_image_of_mem _ (Finset.mem_univ c))]
  refine Finset.sum_congr rfl (fun e _ => ?_)
  rw [Finset.sum_congr rfl (g := fun _ => (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ e.1 ik) *
      (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ e.2 jk)), Finset.sum_const, nsmul_eq_mul, mul_assoc]
  intro c hc
  rw [h2 c, (Finset.mem_filter.mp hc).2]
end OMAAux_S_mo_368182

theorem OMA.solution : type_of% @OMA.S_mo_368182.main := by exact @OMAAux_S_mo_368182.main_aux
