import OMAStatements.S_mo_480102

open Finset

namespace OMA.X_mo_480102

theorem X1 (k N M : ℕ) (label : Fin N → Fin M) (w : Fin k → Fin N → ℝ) (P : (Fin k → Fin M) → Prop) [DecidablePred P] :
   (∑ b : Fin k → Fin M, if P b then ∏ i, ∑ a : Fin N, (if label a = b i then w i a else 0) else 0)
   = ∑ a : Fin k → Fin N, if P (fun i => label (a i)) then ∏ i, w i (a i) else 0 := by
  have h1 : ∀ b : Fin k → Fin M, (∏ i, ∑ a : Fin N, (if label a = b i then w i a else 0)) =
      ∑ a : Fin k → Fin N, if (fun i => label (a i)) = b then ∏ i, w i (a i) else 0 := by
    intro b
    rw [Finset.prod_univ_sum]
    simp only [Fintype.piFinset_univ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.prod_ite_zero]
    simp [funext_iff]
  simp_rw [h1]
  have h2 : ∀ a : Fin k → Fin N, (if P (fun i => label (a i)) then ∏ i, w i (a i) else 0) =
      ∑ b : Fin k → Fin M, if (fun i => label (a i)) = b then (if P b then ∏ i, w i (a i) else 0) else 0 := by
    intro a
    rw [Finset.sum_ite_eq]
    simp
  rw [Finset.sum_congr rfl (fun a _ => h2 a), Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs with hb
  · rfl
  · simp

end OMA.X_mo_480102

theorem OMA.solution : type_of% @OMA.S_mo_480102.main := by
  intro k N M c X label upper w
  intro hc hu x approx
  have happ : approx = ∑ a : Fin k → Fin N,
      if (∏ i, upper (label (a i))) ≤ X then ∏ i, w i (a i) else 0 :=
    OMA.X_mo_480102.X1 k N M label w (fun b => (∏ i, upper (b i)) ≤ X)
  rw [happ, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  have hlo : x a ≤ ∏ i, upper (label (a i)) :=
    Finset.prod_le_prod (fun i _ => by positivity) (fun i _ => (hu (a i)).1)
  have hhi : (∏ i, upper (label (a i))) ≤ c ^ k * x a := by
    have : c ^ k * x a = ∏ i, (c * ((a i).val + 1 : ℝ)) := by
      simp [x, Finset.prod_mul_distrib, Finset.prod_const]
    rw [this]
    exact Finset.prod_le_prod (fun i _ => le_trans (by positivity) (hu (a i)).1) (fun i _ => (hu (a i)).2)
  by_cases h1 : x a ≤ X <;> by_cases h2 : (∏ i, upper (label (a i))) ≤ X
  · simp only [h1, h2, if_true, sub_self, abs_zero]
    split_ifs <;> positivity
  · have : X < c ^ k * x a := lt_of_lt_of_le (not_le.1 h2) hhi
    simp [h1, h2, this]
  · exact absurd (hlo.trans h2) h1
  · simp [h1, h2]
