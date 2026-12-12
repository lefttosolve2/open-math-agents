import OMAReductions.R_oeis_a302920_R1

theorem OMA.solution : OMA.R_oeis_a302920_R1.H1 := by
  intro q hq h8
  let : Fact q.Prime := ⟨hq⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_two_iff (p := q) (by omega)).mpr h8
  have hr2 : r ^ 2 = -2 := by rw [sq, ← hr]
  -- There are more grid points than residues. Take a difference of two
  -- points with the same residue and bound each coordinate by floor √q.
  let I := Fin (q.sqrt + 1)
  let f : I × I → ZMod q := fun u => (u.1.val : ZMod q) - r * u.2.val
  have hcard : Fintype.card (ZMod q) < Fintype.card (I × I) := by
    simp only [I, ZMod.card, Fintype.card_prod, Fintype.card_fin]
    exact Nat.lt_succ_sqrt q
  obtain ⟨u, v, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  let a : ℤ := (u.1.val : ℤ) - v.1.val
  let b : ℤ := (u.2.val : ℤ) - v.2.val
  have hbound (i j : I) : ((i.val : ℤ) - j.val) ^ 2 < (q : ℤ) := by
    have hi : i.val < q.sqrt + 1 := i.isLt
    have hj : j.val < q.sqrt + 1 := j.isLt
    have hs : q.sqrt ^ 2 < q := (Nat.sqrt_le' q).lt_of_ne (by
      intro h
      exact hq.prime.not_isSquare ⟨q.sqrt, by rw [← sq]; exact h.symm⟩)
    have hab : |(i.val : ℤ) - j.val| ≤ (q.sqrt : ℤ) := abs_le.mpr ⟨by omega, by omega⟩
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hab 2
    rw [sq_abs] at hsq
    exact lt_of_le_of_lt hsq (by exact_mod_cast hs)
  refine ⟨a, b, ?_, ?_, ?_⟩
  · by_contra! h
    have ha : a = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    have hb : b = 0 := sq_eq_zero_iff.mp (by nlinarith [sq_nonneg a, sq_nonneg b])
    dsimp only [a, b] at ha hb
    exact hne (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
  · have ha : a ^ 2 < (q : ℤ) := hbound u.1 v.1
    have hb : b ^ 2 < (q : ℤ) := hbound u.2 v.2
    linarith
  · have hmod : (a : ZMod q) = r * (b : ZMod q) := by
      dsimp only [a, b]
      push_cast
      dsimp only [f] at heq
      linear_combination heq
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ q).mp
    push_cast
    rw [hmod, mul_pow, hr2]
    ring
