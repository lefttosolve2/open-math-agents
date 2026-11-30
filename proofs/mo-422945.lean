import OMAStatements.S_mo_422945

-- Credit: @marcusbuffett

open OMA.S_mo_422945

private lemma pbound (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) :
    s.prod ≤ Real.exp (s.sum - s.card) ∧ (s.prod = Real.exp (s.sum - s.card) → ∀ x ∈ s, x = 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    have ha := hs a (Multiset.mem_cons_self _ _)
    obtain ⟨hle, heq⟩ := ih fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have he : Real.exp ((a ::ₘ s).sum - (a ::ₘ s).card) = Real.exp (a - 1) * Real.exp (s.sum - s.card) := by
      rw [← Real.exp_add]; congr 1; simp; ring
    rw [he, Multiset.prod_cons]
    refine ⟨(mul_le_mul_of_nonneg_left hle ha).trans
      (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (a - 1)]) (Real.exp_pos _).le), fun hp => ?_⟩
    obtain rfl : a = 1 := by
      by_contra h
      exact (ne_of_lt ((mul_le_mul_of_nonneg_left hle ha).trans_lt
        (mul_lt_mul_of_pos_right (by linarith [Real.add_one_lt_exp (sub_ne_zero.mpr h)]) (Real.exp_pos _)))) hp
    intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx; · rfl
    · exact heq (by simpa using hp) x hx

theorem OMA.solution : type_of% @OMA.S_mo_422945.main := by
  intro n A htr hsp hnn
  let B := shifted A; let r := B.charpoly.roots
  have hcard : r.card = n := by rw [← hsp.natDegree_eq_card_roots]; simp
  have hsum : r.sum = n := by
    rw [← Matrix.trace_eq_sum_roots_charpoly_of_splits hsp]
    change ((A + 1).map (algebraMap ℚ ℝ)).trace = _
    rw [← AddMonoidHom.map_trace, Matrix.trace_add, htr]; simp
  have hd : B.det = (A + 1).det := ((algebraMap ℚ ℝ).map_det _).symm
  obtain ⟨hb, hall⟩ := pbound r hnn
  rw [hcard, hsum, sub_self, Real.exp_zero, ← Matrix.det_eq_prod_roots_charpoly_of_splits hsp, hd] at hb hall
  refine ⟨by exact_mod_cast hb, ⟨fun hEq => ?_, fun hA => ?_⟩⟩
  · have hr : r = Multiset.replicate n 1 := Multiset.eq_replicate.mpr ⟨hcard, hall (by exact_mod_cast hEq)⟩
    have hpoly : B.charpoly = (Polynomial.X - 1) ^ n := by
      rw [hsp.eq_prod_roots_of_monic B.charpoly_monic]
      change (r.map fun x => Polynomial.X - Polynomial.C x).prod = _; simp [hr]
    let M := (algebraMap ℚ ℝ).mapMatrix (m := Fin n)
    have hM : B - 1 = M A := by change M (A + 1) - 1 = M A; rw [map_add, map_one, add_sub_cancel_right]
    have hh : M (A ^ n) = M 0 := by simpa [hpoly, hM, map_pow] using B.aeval_self_charpoly
    exact ⟨n, Matrix.ext fun i j => (algebraMap ℚ ℝ).injective (congrArg (fun X => X i j) hh)⟩
  · have h := congrArg (Polynomial.eval 1)
      (sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent hA.neg).eq_zero)
    rw [Matrix.eval_charpoly] at h; simpa [sub_neg_eq_add, add_comm] using h
