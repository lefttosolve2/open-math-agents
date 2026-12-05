import OMAStatements.S_mo_248252

open Set Polynomial
open scoped BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_248252.main := by
  intro S hS
  let P : ℝ[X] := ∏ s ∈ S, (X - C s)
  let f (x : ℝ) := (1 - x)⁻¹
  let g (x : ℝ) := (P.eval x + (f x - 1)) / x
  let a : ℕ → ℝ := fun _ => 1
  let b (n : ℕ) := P.coeff n + (1 - if n = 0 then 1 else 0)
  refine ⟨f, g, a, b, one_ne_zero, ?_, ?_, ?_⟩
  · have h : P.eval 0 ≠ 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C, zero_sub]
      exact Finset.prod_ne_zero_iff.2 fun s hs => neg_ne_zero.mpr (hS hs).1.ne'
    simpa [b, coeff_zero_eq_eval_zero] using h
  · intro x hx
    have hgeom : HasSum (fun n : ℕ => x ^ n) (f x) :=
      hasSum_geometric_of_lt_one hx.1.le hx.2
    have hP : HasSum (fun n => P.coeff n * x ^ n) (P.eval x) := by
      rw [eval_eq_sum_range]
      apply hasSum_sum_of_ne_finset_zero
      intro n hn
      rw [coeff_eq_zero_of_natDegree_lt (by
        simpa [Finset.mem_range, not_lt, Nat.succ_le_iff] using hn), zero_mul]
    have hconst : HasSum (fun n : ℕ => if n = 0 then (1 : ℝ) else 0) 1 :=
      hasSum_ite_eq 0 1
    have hex : HasSum (fun n : ℕ => (if n = 0 then (1 : ℝ) else 0) * x ^ n) 1 := by
      convert hconst using 1
      ext n
      split_ifs with hn
      · simp [hn]
      · simp
    refine ⟨by simpa [a, Real.rpow_natCast] using hgeom, ?_⟩
    have e : (fun n : ℕ => b n * x ^ ((n : ℝ) - 1)) =
        (fun n : ℕ => (P.coeff n * x ^ n +
          (x ^ n - (if n = 0 then (1 : ℝ) else 0) * x ^ n)) / x) := by
      funext n
      rw [Real.rpow_sub hx.1, Real.rpow_one, Real.rpow_natCast]
      dsimp [b]
      ring
    rw [e]
    exact (hP.add (hgeom.sub hex)).div_const x
  · intro x hx
    have hu := hS hx
    have hP : P.eval x = 0 := by
      simp only [P, eval_prod, eval_sub, eval_X, eval_C]
      exact Finset.prod_eq_zero hx (sub_self x)
    dsimp [f, g]
    rw [hP, zero_add]
    field_simp [hu.1.ne', (sub_pos.2 hu.2).ne']
    ring
