import OMAStatements.S_mo_309609
import Mathlib

noncomputable def OMA.P309609.sq {k : Type} [Field k] (w : ℕ → k) : ℕ → k
  | 0 => 1
  | n + 1 => (w (n + 1) - ∑ i : Fin n, sq w (i.1 + 1) * sq w (n - i.1)) / 2
decreasing_by all_goals omega

theorem OMA.P309609.sq_succ {k : Type} [Field k] (w : ℕ → k) (n : ℕ) :
    OMA.P309609.sq w (n + 1) = (w (n + 1) -
      ∑ i ∈ Finset.range n, OMA.P309609.sq w (i + 1) * OMA.P309609.sq w (n - i)) / 2 := by
  rw [OMA.P309609.sq,
    Fin.sum_univ_eq_sum_range (fun i => OMA.P309609.sq w (i + 1) * OMA.P309609.sq w (n - i)) n]

theorem OMA.P309609.anti {k : Type} [Field k] (v : ℕ → k) (n : ℕ) :
    ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (n + 1), v p.1 * v p.2 =
      v 0 * v (n + 1) + v (n + 1) * v 0 + ∑ i ∈ Finset.range n, v (i + 1) * v (n - i) := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => v i * v j), Finset.sum_range_succ,
    Finset.sum_range_succ']
  simp only [Nat.sub_self, Nat.sub_zero, Nat.add_sub_add_right]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_309609.main := by
  intro k _ h2 u hu
  let w : ℕ → k := fun n => PowerSeries.coeff n u / PowerSeries.constantCoeff u
  have hw0 : w 0 = 1 := by
    simp only [w, PowerSeries.coeff_zero_eq_constantCoeff_apply]
    exact div_self hu
  refine ⟨PowerSeries.mk (OMA.P309609.sq w), by simp [OMA.P309609.sq], ?_⟩
  ext n
  have key : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, OMA.P309609.sq w p.1 * OMA.P309609.sq w p.2 = w n := by
    cases n with
    | zero => simp [OMA.P309609.sq, hw0]
    | succ n =>
      rw [OMA.P309609.anti, OMA.P309609.sq_succ w n, OMA.P309609.sq]
      field_simp
      ring
  rw [PowerSeries.coeff_C_mul, pow_two, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk]
  rw [key]
  simp only [w]
  field_simp
