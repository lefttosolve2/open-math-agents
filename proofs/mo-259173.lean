import OMAStatements.S_mo_259173

open MvPolynomial Finset in
theorem OMA.solution : type_of% @OMA.S_mo_259173.main := by
  intro p hp n k f hd ⟨x, hx, hu⟩
  have := Fact.mk hp
  have H (a b : ℕ) : (p : ZMod (p ^ 2)) * a = p * b ↔ (a : ZMod p) = b := by
    simp only [← Nat.cast_mul, ZMod.natCast_eq_natCast_iff', sq, Nat.mul_mod_mul_left, Nat.mul_right_inj hp.ne_zero]
  have T := (H p 0).2 (by simp)
  have K g : ∃ c : Fin n → _, ∀ a, eval (x + p • a) g = eval x g + p * ∑ j, c j * a j := by
    induction g using induction_on with
    | C => exact ⟨0, by simp⟩
    | add g h hg hh =>
      obtain ⟨c, hc⟩ := hg
      obtain ⟨d, hd⟩ := hh
      exact ⟨c + d, fun a => by rw [map_add, map_add, hc, hd]; simp [add_mul, sum_add_distrib]; ring⟩
    | mul_X g j hg =>
      obtain ⟨c, hc⟩ := hg
      exact ⟨fun i => x j * c i + if i = j then eval x g else 0, fun a => by
        rw [map_mul, hc]
        simp [add_mul, sum_add_distrib, ite_mul, mul_assoc, ← mul_sum]
        linear_combination (∑ i, c i * a i) * a j * T⟩
  choose c E using fun i => K (f i)
  obtain ⟨z, w, hzw, he⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun (z : Fin n → ZMod p) i (_ : Fin (f i).totalDegree) => ((∑ j, (c i j).val * (z j).val : ℕ) : ZMod p))
    (by simpa [prod_pow_eq_pow_sum] using Nat.pow_lt_pow_right hp.one_lt hd)
  have := hu (x + p • fun l => ((z l).val - (w l).val : ZMod (p ^ 2))) fun i => ?_
  · apply hzw
    ext j
    have := congrFun this j
    rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul] at this
    simpa using (H (z j).val (w j).val).1 (by linear_combination this)
  rcases Nat.eq_zero_or_pos (f i).totalDegree with h | h
  · have := hx i
    rw [totalDegree_eq_zero_iff_eq_C.1 h, eval_C] at this ⊢
    exact this
  rw [E, hx]
  simpa [mul_sub, mul_sum, sub_eq_zero] using (H _ _).2 (congrFun (congrFun he i) ⟨0, h⟩)
