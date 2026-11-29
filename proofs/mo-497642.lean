import OMAStatements.S_mo_497642

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_497642.main) := by
  intro hmain
  let e : ℕ ≃ ℚ := (Denumerable.eqv ℚ).symm
  let ψ : (ℕ →₀ ℤ) →+ ℚ :=
    { toFun := fun f => f.sum fun n k => (k : ℚ) * e n
      map_zero' := by simp
      map_add' := fun f g =>
        Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by push_cast; ring) }
  let A : AddSubgroup (ℚ ×ₗ Lex (ℕ →₀ ℤ)) :=
    { carrier := {p | (ofLex p).1 = ψ (ofLex (ofLex p).2)}
      zero_mem' := by change (0 : ℚ) = ψ 0; simp
      add_mem' := fun {a b} ha hb => by
        have ha' : (ofLex a).1 = ψ (ofLex (ofLex a).2) := ha
        have hb' : (ofLex b).1 = ψ (ofLex (ofLex b).2) := hb
        change (ofLex a).1 + (ofLex b).1 = ψ (ofLex (ofLex a).2 + ofLex (ofLex b).2)
        rw [map_add, ha', hb']
      neg_mem' := fun {a} ha => by
        have ha' : (ofLex a).1 = ψ (ofLex (ofLex a).2) := ha
        change -(ofLex a).1 = ψ (-(ofLex (ofLex a).2))
        rw [map_neg, ha'] }
  let φ : A →+ ℚ :=
    { toFun := fun p => (ofLex p.1).1
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hmono : Monotone φ := fun _ _ hab => Prod.Lex.monotone_fst_ofLex hab
  have hsurj : Function.Surjective φ := fun q => by
    let f : ℕ →₀ ℤ := Finsupp.single (e.symm q) 1
    have hψ : q = ψ f := by
      change q = f.sum fun n k => (k : ℚ) * e n
      dsimp only [f]
      rw [Finsupp.sum_single_index (by simp), Int.cast_one, one_mul, Equiv.apply_symm_apply]
    exact ⟨⟨toLex (q, toLex f), hψ⟩, rfl⟩
  obtain ⟨s, hs⟩ := hmain A φ hmono hsurj
  let π : A →+ (ℕ →₀ ℤ) :=
    { toFun := fun p => ofLex (ofLex p.1).2
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hx_ne : π (s 1) ≠ 0 := by
    intro h0
    have h1 : (1 : ℚ) = 0 := by
      calc (1 : ℚ) = φ (s 1) := (hs 1).symm
        _ = ψ (π (s 1)) := (s 1).2
        _ = ψ 0 := by rw [h0]
        _ = 0 := map_zero ψ
    exact one_ne_zero h1
  have hex : ∃ n : ℕ, π (s 1) n ≠ 0 := by
    by_contra h
    push Not at h
    exact hx_ne (Finsupp.ext h)
  obtain ⟨n, hxn⟩ := hex
  let m : ℕ := (π (s 1) n).natAbs + 1
  have hm_ne : (m : ℚ) ≠ 0 := by
    have : 0 < m := Nat.succ_pos _
    exact_mod_cast this.ne'
  have hms : m • s (m : ℚ)⁻¹ = s 1 := by
    rw [← map_nsmul, nsmul_eq_mul, mul_inv_cancel₀ hm_ne]
  have hxy : m • π (s (m : ℚ)⁻¹) = π (s 1) := by
    rw [← map_nsmul, hms]
  have hval : (m : ℤ) * π (s (m : ℚ)⁻¹) n = π (s 1) n := by
    have h := congrArg (fun f : ℕ →₀ ℤ => f n) hxy
    simpa [Finsupp.coe_smul, Pi.smul_apply, nsmul_eq_mul] using h
  have habs : m * (π (s (m : ℚ)⁻¹) n).natAbs = (π (s 1) n).natAbs := by
    have h := congrArg Int.natAbs hval
    simpa [Int.natAbs_mul, Int.natAbs_natCast] using h
  have hpos : 0 < (π (s 1) n).natAbs := Int.natAbs_pos.mpr hxn
  by_cases hy0 : (π (s (m : ℚ)⁻¹) n).natAbs = 0
  · rw [hy0, mul_zero] at habs
    omega
  · have hy1 : 1 ≤ (π (s (m : ℚ)⁻¹) n).natAbs := Nat.pos_of_ne_zero hy0
    have hle : m ≤ m * (π (s (m : ℚ)⁻¹) n).natAbs := Nat.le_mul_of_pos_right m hy1
    dsimp only [m] at hle habs
    omega
