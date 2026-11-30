import OMAStatements.S_mo_248147

open Finset OMA.S_mo_248147

private noncomputable theorem oneC {k : ℕ} (a : Mask k) : factor a = ∑ b : Mask k, AddMonoidAlgebra.single (atom a b) 1 := by
  classical
  have hs (j : Fin k) : 1 + AddMonoidAlgebra.single (column a j) 1 =
      ∑ b : Bool, (AddMonoidAlgebra.single (if b then column a j else 0) 1 : Count k) := by
    simp [AddMonoidAlgebra.one_def, add_comm]
  have hb (b : Mask k) : (∑ j, if b j then column a j else 0) = atom a b := by
    ext i l; simp only [Finset.sum_apply]
    have h (j : Fin k) : (if b j then column a j else 0) i l = if j = l then (a i && b l).toNat else 0 := by
      by_cases e : j = l
      · subst e; cases b j <;> simp [column]
      · cases b j <;> simp [column, e, Ne.symm e]
    simp [h, atom]
  simp only [factor, hs, Fintype.prod_sum, AddMonoidAlgebra.prod_single, prod_const_one, hb]

private theorem tal {k : ℕ} {T : Type*} [Fintype T] (v : T → Overlaps k) (f : ℕ → ℝ) (s : ℝ) :
    countAt (fun t => score f (v t)) s = push f (∑ t, AddMonoidAlgebra.single (v t) 1) s := by
  classical
  let L : Count k →+ AddMonoidAlgebra ℕ ℝ := ⟨⟨AddMonoidAlgebra.mapDomain (score f), AddMonoidAlgebra.mapDomain_zero _⟩, AddMonoidAlgebra.mapDomain_add _⟩
  change _ = (L (∑ t, AddMonoidAlgebra.single (v t) 1)).coeff s
  rw [map_sum]; simp [L, countAt, AddMonoidAlgebra.coeff_sum, Finsupp.single_apply, sum_boole]

theorem OMA.solution : type_of% @OMA.S_mo_248147.main := by
  classical
  refine fun d k f s => ⟨fun a => ?_, ?_⟩
  · simp only [oneC, Fintype.prod_sum, AddMonoidAlgebra.prod_single, prod_const_one]
    exact tal (overlaps a) f s
  · rw [show (∑ a : Mask k, factor a) = ∑ z : Mask k × Mask k, (AddMonoidAlgebra.single (atom z.1 z.2) 1 : Count k) by
      simp [Fintype.sum_prod_type, oneC], Fintype.sum_pow]
    simp only [AddMonoidAlgebra.prod_single, prod_const_one]
    exact tal (fun z : Fin d → Mask k × Mask k => overlaps (fun t => (z t).1) (fun t => (z t).2)) f s
