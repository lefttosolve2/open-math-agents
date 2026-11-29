import OMAStatements.S_mo_275274

open OMA.S_mo_275274 Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_275274.main := by
  intro A _ _ _ q
  classical
  let F := OMA.S_mo_275274.fourier q
  let s : ℂ := Real.sqrt (Fintype.card A)
  have hn : 0 < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hs : s ≠ 0 := by dsimp [s]; exact_mod_cast (Real.sqrt_pos.2 hn).ne'
  have hs2 : s * s = (Fintype.card A : ℂ) := by
    dsimp [s]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
    norm_cast
  let col : A → AddChar A ℂ := fun b =>
    (AddChar.doubleDualEmb b : AddChar (AddChar A ℂ) ℂ).compAddMonoidHom q.toAddMonoidHom
  have hc : Function.Injective col :=
    (AddChar.compAddMonoidHom_injective_left _ q.surjective).comp AddChar.doubleDualEmb_injective
  let c := Equiv.ofBijective col ((Fintype.bijective_iff_injective_and_card _).2
    ⟨hc, AddChar.card_eq.symm⟩)
  let negDual : Equiv.Perm (AddChar A ℂ) := ⟨Neg.neg, Neg.neg, neg_neg, neg_neg⟩
  let p : Equiv.Perm A := (q.toEquiv.trans negDual).trans c.symm
  have hsq : F ^ 2 = p.permMatrix ℂ := by
    ext a b
    have key : (q a + col b) = 0 ↔ p a = b := by
      change q a + col b = 0 ↔ c.symm (-q a) = b
      rw [Equiv.symm_apply_eq]
      change q a + col b = 0 ↔ -q a = col b
      constructor
      · intro h
        calc -q a = -q a + (q a + col b) := by rw [h, add_zero]
             _ = col b := by abel
      · intro h
        rw [← h, add_neg_cancel]
    calc
      (F ^ 2) a b = (∑ x, (q a + col b) x) / (s * s) := by
        simp only [pow_two, Matrix.mul_apply, F, OMA.S_mo_275274.fourier, s, AddChar.add_apply,
          col, AddChar.compAddMonoidHom_apply, AddEquiv.coe_toAddMonoidHom,
          AddChar.doubleDualEmb_apply, ← Finset.sum_div, div_mul_div_comm]
      _ = (if p a = b then 1 else 0) := by
        rw [AddChar.sum_eq_ite, hs2]
        by_cases h : p a = b
        · simp [key.mpr h, h, Fintype.card_ne_zero]
        · rw [if_neg (fun v => h (key.mp v)), if_neg h, zero_div]
      _ = p.permMatrix ℂ a b := by simp [Equiv.Perm.permMatrix, Equiv.toPEquiv_apply, eq_comm]
  let N := 2 * (Fintype.card A).factorial
  have hpow : F ^ N = 1 := by
    rw [show N = 2 * Fintype.card (Equiv.Perm A) by simp [N, Fintype.card_perm], pow_mul, hsq]
    change (Matrix.permMatrixHom (R := ℂ)) p.symm ^ _ = 1
    rw [← map_pow, pow_card_eq_one, map_one]
  have hsub : F.charpoly.roots.toFinset ⊆ nthRootsFinset N (1 : ℂ) := by
    intro z hz
    have hz' := Matrix.mem_spectrum_of_isRoot_charpoly
      ((mem_roots F.charpoly_monic.ne_zero).mp (Multiset.mem_toFinset.mp hz))
    have h := spectrum.pow_mem_pow F N hz'
    rw [hpow, spectrum.one_eq] at h
    exact (mem_nthRootsFinset (by dsimp [N]; positivity) _).2 h
  calc
    ∑ a : A, q a a = s * F.trace := by
      simp [F, OMA.S_mo_275274.fourier, Matrix.trace, Matrix.diag, s, ← Finset.sum_div, hs, mul_div_cancel₀]
    _ = s * F.charpoly.roots.sum := by rw [Matrix.trace_eq_sum_roots_charpoly]
    _ = _ := by
      congr 1
      calc
        F.charpoly.roots.sum =
            ∑ z ∈ F.charpoly.roots.toFinset, (rootMultiplicity z F.charpoly : ℂ) * z := by
          simpa [nsmul_eq_mul, count_roots] using
            (Finset.sum_multiset_map_count F.charpoly.roots (fun z => z))
        _ = _ := by
          apply Finset.sum_subset hsub
          intro z _ hz
          have : F.charpoly.roots.count z = 0 := Multiset.count_eq_zero.mpr (by simpa using hz)
          rw [← count_roots, this]
          simp
