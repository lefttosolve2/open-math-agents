import OMAStatements.S_mo_293034

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_293034.main := by
  intro a b c n u v hn
  dsimp only
  let d := (-a)^u
  let e := b * (-a)^v + c
  let P : ℂ[X] := X^n + C a
  let Q : ℂ[X] := X^(n*u+1) + C b * X^(n*v) + C c
  change P.resultant Q = e^n + (-1)^n * a * d^n
  have hm : P.Monic := monic_X_pow_add_C a hn.ne'
  have hdeg : P.natDegree = n := natDegree_X_pow_add_C
  have hs : P.Splits := IsAlgClosed.splits _
  have hcard : P.roots.card = n := hs.natDegree_eq_card_roots.symm.trans hdeg
  have hev (x : ℂ) (hx : x ∈ P.roots) : Q.eval x = d*x+e := by
    have h : x^n = -a := by
      have hz := (mem_roots hm.ne_zero).mp hx
      exact eq_neg_iff_add_eq_zero.mpr (by simpa [P, IsRoot] using hz)
    simp only [Q, d, e, eval_add, eval_mul, eval_C, eval_pow, eval_X, pow_add, pow_one, pow_mul, h]
    ring
  rw [resultant_eq_prod_eval _ _ _ le_rfl hs, hm.leadingCoeff, one_pow, one_mul]
  have he : P.roots.map Q.eval = P.roots.map (fun x => d*x+e) :=
    Multiset.map_congr rfl hev
  rw [he]
  by_cases hd : d = 0
  · simp [hd, hn.ne', Multiset.map_const', hcard]
  · have hf : (fun x : ℂ => d*x+e) = fun x => (-d) * ((-e/d)-x) := by
      funext x
      field_simp
      ring
    rw [hf, Multiset.prod_map_mul, Multiset.map_const', Multiset.prod_replicate, hcard,
      ← hs.eval_eq_prod_roots_of_monic hm]
    simp only [P, eval_add, eval_pow, eval_X, eval_C, div_pow]
    have hneg (z : ℂ) : (-z)^n = (-1)^n * z^n := by rw [← mul_pow, neg_one_mul]
    rw [hneg d, hneg e, mul_add, ← mul_div_assoc]
    have hsg : ((-1 : ℂ)^n)^2 = 1 := by
      rw [pow_right_comm, neg_one_sq, one_pow]
    have hh : ((-1 : ℂ)^n * d^n) * ((-1)^n * e^n) = e^n * d^n := by
      linear_combination (e^n*d^n) * hsg
    rw [hh, mul_div_cancel_right₀ _ (pow_ne_zero n hd)]
    ring
