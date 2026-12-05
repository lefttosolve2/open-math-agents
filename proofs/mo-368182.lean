import OMAStatements.S_mo_368182

namespace OMA.P_mo_368182

open OMA.S_mo_368182 Finset

theorem solution : type_of% @OMA.S_mo_368182.main := by
  intro R _ m n d x y
  let term : Fin m × Fin n → Option (Fin d) → R := fun p o =>
    match o with
    | none => 1
    | some k => x p.1 k * y p.2 k
  have h1 : (∏ i : Fin m, ∏ j : Fin n, (1 + ∑ k : Fin d, x i k * y j k)) =
      ∏ p : Fin m × Fin n, ∑ o : Option (Fin d), term p o := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
    rw [Fintype.sum_option]
  rw [h1, Fintype.prod_sum]
  have hmon : ∀ c : Fin m × Fin n → Option (Fin d),
      (∏ p : Fin m × Fin n, term p (c p)) =
        (∏ ik : Fin m × Fin d, x ik.1 ik.2 ^ (degrees c).1 ik) *
          (∏ jk : Fin n × Fin d, y jk.1 jk.2 ^ (degrees c).2 jk) := by
    intro c
    have hsplit : (∏ p : Fin m × Fin n, term p (c p)) =
        (∏ p : Fin m × Fin n, match c p with | none => (1 : R) | some k => x p.1 k) *
        (∏ p : Fin m × Fin n, match c p with | none => (1 : R) | some k => y p.2 k) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun p _ => ?_
      cases c p <;> simp [term]
    rw [hsplit]
    congr 1
    · rw [Fintype.prod_prod_type, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun i _ => ?_
      have hgroup : (∏ j : Fin n, match c (i, j) with | none => (1 : R) | some k => x i k) =
          ∏ k : Fin d, ∏ j ∈ Finset.univ.filter (fun j : Fin n => c (i, j) = some k), x i k := by
        have hstep : (∏ j : Fin n, match c (i, j) with | none => (1 : R) | some k => x i k) =
            ∏ o : Option (Fin d), ∏ j ∈ Finset.univ.filter (fun j : Fin n => c (i, j) = o),
              match o with | none => (1 : R) | some k => x i k := by
          rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin n)) (fun j => c (i, j))]
          refine Finset.prod_congr rfl fun o _ => Finset.prod_congr rfl fun j hj => ?_
          rw [(Finset.mem_filter.mp hj).2]
        rw [hstep, Fintype.prod_option, Finset.prod_const_one, one_mul]
      rw [hgroup]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.prod_const]
      rfl
    · rw [Fintype.prod_prod_type, Finset.prod_comm, Fintype.prod_prod_type]
      refine Finset.prod_congr rfl fun j _ => ?_
      have hgroup : (∏ i : Fin m, match c (i, j) with | none => (1 : R) | some k => y j k) =
          ∏ k : Fin d, ∏ i ∈ Finset.univ.filter (fun i : Fin m => c (i, j) = some k), y j k := by
        have hstep : (∏ i : Fin m, match c (i, j) with | none => (1 : R) | some k => y j k) =
            ∏ o : Option (Fin d), ∏ i ∈ Finset.univ.filter (fun i : Fin m => c (i, j) = o),
              match o with | none => (1 : R) | some k => y j k := by
          rw [← Finset.prod_fiberwise (Finset.univ : Finset (Fin m)) (fun i => c (i, j))]
          refine Finset.prod_congr rfl fun o _ => Finset.prod_congr rfl fun i hi => ?_
          rw [(Finset.mem_filter.mp hi).2]
        rw [hstep, Fintype.prod_option, Finset.prod_const_one, one_mul]
      rw [hgroup]
      refine Finset.prod_congr rfl fun k _ => ?_
      rw [Finset.prod_const]
      rfl
  simp_rw [hmon]
  rw [← Finset.sum_fiberwise_of_maps_to (g := degrees)
    (fun c _ => Finset.mem_image.mpr ⟨c, Finset.mem_univ c, rfl⟩)]
  refine Finset.sum_congr rfl fun e _ => ?_
  have hcongr : (∑ c ∈ Finset.univ.filter (fun c => degrees c = e),
      (∏ ik, x ik.1 ik.2 ^ (degrees c).1 ik) * (∏ jk, y jk.1 jk.2 ^ (degrees c).2 jk)) =
      ∑ _c ∈ Finset.univ.filter (fun c => degrees c = e),
        (∏ ik, x ik.1 ik.2 ^ e.1 ik) * (∏ jk, y jk.1 jk.2 ^ e.2 jk) :=
    Finset.sum_congr rfl fun c hc => by rw [(Finset.mem_filter.mp hc).2]
  rw [hcongr, Finset.sum_const, nsmul_eq_mul, mul_assoc]

end OMA.P_mo_368182

theorem OMA.solution : type_of% @OMA.S_mo_368182.main :=
  OMA.P_mo_368182.solution
