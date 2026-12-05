import OMAStatements.S_mo_385948
open OMA.S_mo_385948
namespace OMAAux_S_mo_385948

theorem main_aux : ∀ (p n : ℕ) [Fact p.Prime], 5 ≤ p →
    ∀ (A B : Matrix (Fin n) (Fin n) (ZMod p)),
      IsUnit A.det → IsUnit B.det →
      ((∀ l m : Fin n → ZMod p, (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent = 0) ↔
      (∀ s : Finset (Fin n), (mixedColumns A B s).permanent = 0))  := by
  intro p n _ _ A B _ _
  have hentry : ∀ (l m : Fin n → ZMod p) (i j : Fin n),
      (A * Matrix.diagonal l + B * Matrix.diagonal m) i j = A i j * l j + B i j * m j := by
    intro l m i j
    rw [Matrix.add_apply, Matrix.mul_diagonal, Matrix.mul_diagonal]
  have hexp : ∀ (l m : Fin n → ZMod p),
      (A * Matrix.diagonal l + B * Matrix.diagonal m).permanent
        = ∑ s ∈ (Finset.univ : Finset (Fin n)).powerset,
            ((∏ j ∈ s, l j) * ∏ j ∈ Finset.univ \ s, m j)
              * (OMA.S_mo_385948.mixedColumns A B s).permanent := by
    intro l m
    unfold Matrix.permanent
    simp only [hentry, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun s hs => ?_
    have hmix : ∏ j, OMA.S_mo_385948.mixedColumns A B s (σ j) j
        = (∏ j ∈ s, A (σ j) j) * ∏ j ∈ Finset.univ \ s, B (σ j) j := by
      rw [← Finset.prod_sdiff (Finset.mem_powerset.1 hs), mul_comm]
      congr 1
      · exact Finset.prod_congr rfl fun j hj => if_pos hj
      · exact Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_sdiff.1 hj).2
    rw [hmix, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    ring
  constructor
  · intro h s
    have := h (fun j => if j ∈ s then 1 else 0) (fun j => if j ∈ s then 0 else 1)
    have e : (A * Matrix.diagonal (fun j => if j ∈ s then (1 : ZMod p) else 0)
          + B * Matrix.diagonal (fun j => if j ∈ s then (0 : ZMod p) else 1))
        = OMA.S_mo_385948.mixedColumns A B s := by
      ext i j
      rw [hentry]
      unfold OMA.S_mo_385948.mixedColumns
      by_cases hj : j ∈ s <;> simp [hj]
    rwa [e] at this
  · intro h l m
    rw [hexp]
    exact Finset.sum_eq_zero fun s _ => by rw [h s, mul_zero]
end OMAAux_S_mo_385948

theorem OMA.solution : type_of% @OMA.S_mo_385948.main := by exact @OMAAux_S_mo_385948.main_aux
