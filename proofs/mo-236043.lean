import OMAStatements.S_mo_236043

open OMA.S_mo_236043

private def coordinates (q : Fin 2 × (ℕ × ℕ)) : Lattice :=
  ⟨(q.2.1 + q.2.2 + q.1.val, 2 * q.2.2 + q.1.val), by omega⟩

private lemma coordinates_bijective : Function.Bijective coordinates := by
  constructor
  · rintro ⟨i, a, b⟩ ⟨j, c, d⟩ h
    have h₁ := congrArg (fun p : Lattice => p.val.1) h
    have h₂ := congrArg (fun p : Lattice => p.val.2) h
    change a + b + i.val = c + d + j.val at h₁
    change 2 * b + i.val = 2 * d + j.val at h₂
    have hij : i = j := Fin.ext (by omega)
    have hac : a = c := by omega
    have hbd : b = d := by omega
    subst j
    subst c
    subst d
    rfl
  · rintro ⟨⟨u, v⟩, h⟩
    have h' : v ≤ 2 * u := h
    refine ⟨⟨⟨v % 2, by omega⟩, u - v / 2 - v % 2, v / 2⟩, Subtype.ext ?_⟩
    apply Prod.ext
    · change u - v / 2 - v % 2 + v / 2 + v % 2 = u
      omega
    · change 2 * (v / 2) + v % 2 = v
      omega

private lemma term_coordinates (x y : ℂ) (q : Fin 2 × (ℕ × ℕ)) :
    term x y (coordinates q) =
      (x * y) ^ q.1.val * (x ^ q.2.1 * (x * y ^ 2) ^ q.2.2) := by
  simp only [term, coordinates, pow_add, mul_pow, ← pow_mul]
  ring

theorem OMA.solution : type_of% @OMA.S_mo_236043.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro x y hx hy
    let A (i : Fin 2) : ℂ := (x * y) ^ i.val
    let B (p : ℕ × ℕ) : ℂ := x ^ p.1 * (x * y ^ 2) ^ p.2
    have hx' : Summable fun n : ℕ => ‖x ^ n‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg x) hx
    have hy' : Summable fun n : ℕ => ‖(x * y ^ 2) ^ n‖ := by
      simpa only [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hy
    have hb : Summable fun p => ‖B p‖ := by
      exact hx'.mul_norm hy'
    have ha : Summable fun i => ‖A i‖ := (hasSum_fintype _).summable
    let e := Equiv.ofBijective coordinates coordinates_bijective
    have hf : ∀ q : Fin 2 × (ℕ × ℕ), term x y (e q) = A q.1 * B q.2 :=
      term_coordinates x y
    have hnorm : Summable fun p : Lattice => ‖term x y p‖ := by
      apply e.summable_iff.mp
      change Summable (fun q : Fin 2 × (ℕ × ℕ) => ‖term x y (e q)‖)
      simpa only [hf] using ha.mul_norm hb
    have hsum : (∑' p : Lattice, term x y p) = rationalValue x y := by
      rw [← e.tsum_eq (term x y)]
      simp only [hf, ← tsum_mul_tsum_of_summable_norm ha hb,
        B, ← tsum_mul_tsum_of_summable_norm hx' hy',
        (hasSum_geometric_of_norm_lt_one hx).tsum_eq,
        (hasSum_geometric_of_norm_lt_one hy).tsum_eq,
        tsum_fintype, A, Fin.sum_univ_two]
      simp [rationalValue, div_eq_mul_inv, mul_inv_rev, mul_comm]
    exact ⟨hnorm, hsum ▸ hnorm.of_norm.hasSum⟩
  · intro x y _ _ hx hy
    have hd : (1 - x) * (1 - x * y ^ 2) ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hx.symm) (sub_ne_zero.mpr hy.symm)
    rw [rationalValue, div_eq_zero_iff, or_iff_left hd]
    constructor <;> intro h <;> linear_combination h
  · norm_num [rationalValue]