import OMAStatements.S_mo_311790

theorem OMA.solution : type_of% @OMA.S_mo_311790.main := by
  intro n hn
  have hn0 : n ≠ 0 := by omega
  let : NeZero n := ⟨hn0⟩
  constructor
  · intro hp k hk v hv i
    let : Fact n.Prime := ⟨hp⟩
    have hmul (m : ℕ) : v ((m : ZMod n) * k) = v 0 := by
      induction m with
      | zero => simp
      | succ m ih => simp [Nat.cast_succ, add_mul, hv, ih]
    have h : ((i / k).val : ZMod n) * k = i := by
      rw [ZMod.natCast_zmod_val, div_mul_cancel₀ _ hk]
    rw [← h]
    exact hmul _
  · intro h
    rw [Nat.prime_def_lt]
    refine ⟨hn, ?_⟩
    intro d hd hdn
    by_contra hd1
    have hdpos : 0 < d := by
      by_contra h'
      have hz : d = 0 := by omega
      subst d
      exact hn0 (by simpa using hdn)
    let : NeZero d := ⟨by omega⟩
    let g : ZMod n →+* ZMod d := ZMod.castHom hdn (ZMod d)
    let v : ZMod n → ℝ := fun i => if g i = 0 then 0 else 1
    have hd0 : (d : ZMod n) ≠ 0 := by
      simpa [ZMod.natCast_eq_zero_iff] using (Nat.not_dvd_of_pos_of_lt hdpos hd)
    have hg : g (d : ZMod n) = 0 := by simp [g]
    have he := h d hd0 v (fun i => by simp [v, map_add, hg]) 1
    have hdgt : 1 < d := by omega
    let : Fact (1 < d) := ⟨hdgt⟩
    simp [v] at he
