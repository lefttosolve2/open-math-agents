import OMAStatements.S_mo_118589
import Mathlib

-- Problem: mo-118589
-- Upstream: https://mathoverflow.net/questions/118589
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_118589

open OMA.S_mo_118589

private theorem trace_zero (n : ℕ) (x : Fin n → ℂ) : symTrace n x 0 = 1 := by
  simp [symTrace, List.Nat.antidiagonalTuple_zero_right]

private theorem trace_succ (n d : ℕ) (x : Fin (n + 1) → ℂ) :
    symTrace (n + 1) x (d + 1) =
      symTrace n (fun i => x i.succ) (d + 1) + x 0 * symTrace (n + 1) x d := by
  have expand (k : ℕ) :
      symTrace (n + 1) x k =
        ((List.Nat.antidiagonal k).map
          (fun p => x 0 ^ p.1 * symTrace n (fun i => x i.succ) p.2)).sum := by
    unfold symTrace
    rw [List.Nat.antidiagonalTuple, List.map_flatMap]
    change ((List.map _ _).flatten).sum = _
    rw [List.sum_flatten, List.map_map]
    congr 1
    apply List.map_congr_left
    intro p _
    simp only [Function.comp_def, List.map_map, Fin.prod_univ_succ, Fin.cons_zero,
      Fin.cons_succ, List.sum_map_mul_left]
  rw [expand (d + 1), expand d, List.Nat.antidiagonal_succ]
  simp only [List.map_cons, List.sum_cons, pow_zero, one_mul, List.map_map, Function.comp_def]
  change symTrace n (fun i => x i.succ) (d + 1) +
    ((List.Nat.antidiagonal d).map
      (fun p => x 0 ^ (p.1 + 1) * symTrace n (fun i => x i.succ) p.2)).sum = _
  simp only [pow_succ', mul_assoc]
  rw [List.sum_map_mul_left]

private theorem trace_star (n d : ℕ) (x : Fin n → ℂ) :
    star (symTrace n x d) = symTrace n (fun i => star (x i)) d := by
  unfold symTrace
  change (starRingEnd ℂ) _ = _
  rw [← List.sum_map_hom _ _ (starRingEnd ℂ)]
  simp only [Function.comp_def, starRingEnd_apply, star_prod, star_pow]

private theorem hasSum_of_recurrence {a b : ℕ → ℂ} {r B : ℂ}
    (hr : ‖r‖ < 1) (hb : HasSum b B) (h0 : a 0 = b 0)
    (hs : ∀ d, a (d + 1) = b (d + 1) + r * a d) :
    HasSum a (B / (1 - r)) := by
  let c (d : ℕ) : ℂ := ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, r ^ p.1 * b p.2
  have hseq : a = c := by
    funext d
    induction d with
    | zero => simpa [c] using h0
    | succ d ih =>
      rw [hs, ih]
      change _ = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal (d + 1), r ^ p.1 * b p.2
      rw [Finset.Nat.antidiagonal_succ, Finset.sum_cons, Finset.sum_map]
      change b (d + 1) + r * c d =
        r ^ 0 * b (d + 1) +
          ∑ p ∈ Finset.HasAntidiagonal.antidiagonal d, r ^ (p.1 + 1) * b p.2
      simp only [pow_zero, one_mul, pow_succ', mul_assoc]
      rw [← Finset.mul_sum]
  have hg := hasSum_geometric_of_norm_lt_one hr
  have hp := summable_mul_of_summable_norm hg.summable.norm hb.summable.norm
  have hc : Summable c := summable_sum_mul_antidiagonal_of_summable_mul hp
  have hsum := hg.summable.tsum_mul_tsum_eq_tsum_sum_antidiagonal hb.summable hp
  rw [hg.tsum_eq, hb.tsum_eq] at hsum
  rw [hseq, div_eq_mul_inv, mul_comm B]
  exact hsum.symm ▸ hc.hasSum

private noncomputable def term (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ) (d : ℕ) : ℂ :=
  symTrace n x d * symTrace m y d * t ^ d

private theorem hasSum_term (n m : ℕ) (x : Fin n → ℂ) (y : Fin m → ℂ) (t : ℂ)
    (h : ∀ i j, ‖t * x i * y j‖ < 1) :
    HasSum (term n m x y t) (evaluation n m x y t) := by
  cases n with
  | zero =>
    rw [evaluation]
    convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
    funext d
    cases d with
    | zero => simp [term, trace_zero]
    | succ d => simp [term, symTrace]
  | succ n =>
    cases m with
    | zero =>
      rw [evaluation]
      convert hasSum_ite_eq (0 : ℕ) (1 : ℂ) using 1
      funext d
      cases d with
      | zero => simp [term, trace_zero]
      | succ d => simp [term, symTrace]
    | succ m =>
      let xs : Fin n → ℂ := fun i => x i.succ
      let ys : Fin m → ℂ := fun j => y j.succ
      have hx := hasSum_term n (m + 1) xs y t (fun i j => h i.succ j)
      have hy := hasSum_term (n + 1) m x ys t (fun i j => h i j.succ)
      have hxy := hasSum_term n m xs ys t (fun i j => h i.succ j.succ)
      rw [evaluation]
      refine hasSum_of_recurrence (h 0 0) ((hx.add hy).sub hxy) ?_ ?_
      · simp [term, trace_zero]
      · intro d
        have ex : symTrace (n + 1) x (d + 1) =
            symTrace n xs (d + 1) + x 0 * symTrace (n + 1) x d := trace_succ n d x
        have ey : symTrace (m + 1) y (d + 1) =
            symTrace m ys (d + 1) + y 0 * symTrace (m + 1) y d := trace_succ m d y
        unfold term
        rw [ex, ey, pow_succ]
        ring
termination_by n + m

end OMA.Aux_mo_118589

theorem OMA.solution : type_of% @OMA.S_mo_118589.main := by
  intro n _ α t h
  open OMA.S_mo_118589 OMA.Aux_mo_118589 in
  have hsum := hasSum_term n n (wedgeEigenvalues n α) (fun j => star (wedgeEigenvalues n α j)) t h
  unfold term at hsum
  simpa only [rectangularTrace, trace_star] using hsum
