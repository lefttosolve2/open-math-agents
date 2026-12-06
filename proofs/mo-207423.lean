import OMAStatements.S_mo_207423

/-!
# Minimal directions and minimal lines in `ℂ × ℂ` (MO 207423)

Proves `OMA.S_mo_207423.main`:
1. Over `ℂ`, `u ^ 2 + v ^ 2 = (v - I * u) * (v + I * u)`, so `(u, v) ≠ (0, 0)` is isotropic iff
   `v = I * u` or `v = -I * u`.
2. Consequently, the affine lines `z = p + t * d` with nonzero isotropic direction `d` are
   precisely the level sets `{z | z.1 + I * z.2 = c}` (when `d.2 = I * d.1`) and
   `{z | z.1 - I * z.2 = c}` (when `d.2 = -I * d.1`).
-/

theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  have hdir : ∀ u v : ℂ, (u, v) ≠ (0, 0) →
      (u ^ 2 + v ^ 2 = 0 ↔ v = Complex.I * u ∨ v = -Complex.I * u) := by
    intro u v _
    have hfac : u ^ 2 + v ^ 2 = (v - Complex.I * u) * (v + Complex.I * u) := by
      calc u ^ 2 + v ^ 2 = v ^ 2 - (Complex.I ^ 2) * u ^ 2 := by rw [Complex.I_sq]; ring
        _ = (v - Complex.I * u) * (v + Complex.I * u) := by ring
    rw [hfac, mul_eq_zero, sub_eq_zero, add_eq_zero_iff_eq_neg, neg_mul]
  refine ⟨hdir, fun L => ⟨?_, ?_⟩⟩
  · rintro ⟨p, d, hd0, hd, rfl⟩
    rcases (hdir d.1 d.2 hd0).mp hd with hd2 | hd2
    · have hd1 : d.1 ≠ 0 := by
        intro h1
        apply hd0
        exact Prod.ext h1 (by simp [hd2, h1])
      left
      refine ⟨p.1 + Complex.I * p.2, Set.ext fun z => ?_⟩
      constructor
      · rintro ⟨t, rfl⟩
        change (p.1 + t * d.1) + Complex.I * (p.2 + t * d.2) = p.1 + Complex.I * p.2
        rw [hd2]
        calc p.1 + t * d.1 + Complex.I * (p.2 + t * (Complex.I * d.1))
            = p.1 + Complex.I * p.2 + t * d.1 * (1 + Complex.I ^ 2) := by ring
          _ = p.1 + Complex.I * p.2 := by rw [Complex.I_sq]; ring
      · intro hz
        change z.1 + Complex.I * z.2 = p.1 + Complex.I * p.2 at hz
        refine ⟨(z.1 - p.1) / d.1, Prod.ext ?_ ?_⟩
        · dsimp
          field_simp [hd1]
          ring
        · dsimp
          have hIz : Complex.I * (z.2 - p.2) = -(z.1 - p.1) := by linear_combination hz
          have hdiff : z.2 - p.2 = Complex.I * (z.1 - p.1) := by
            calc z.2 - p.2 = -(Complex.I ^ 2) * (z.2 - p.2) := by rw [Complex.I_sq]; ring
              _ = -Complex.I * (Complex.I * (z.2 - p.2)) := by ring
              _ = -Complex.I * (-(z.1 - p.1)) := by rw [hIz]
              _ = Complex.I * (z.1 - p.1) := by ring
          rw [hd2]
          field_simp [hd1]
          linear_combination hdiff
    · have hd1 : d.1 ≠ 0 := by
        intro h1
        apply hd0
        exact Prod.ext h1 (by simp [hd2, h1])
      right
      refine ⟨p.1 - Complex.I * p.2, Set.ext fun z => ?_⟩
      constructor
      · rintro ⟨t, rfl⟩
        change (p.1 + t * d.1) - Complex.I * (p.2 + t * d.2) = p.1 - Complex.I * p.2
        rw [hd2]
        calc p.1 + t * d.1 - Complex.I * (p.2 + t * (-Complex.I * d.1))
            = p.1 - Complex.I * p.2 + t * d.1 * (1 + Complex.I ^ 2) := by ring
          _ = p.1 - Complex.I * p.2 := by rw [Complex.I_sq]; ring
      · intro hz
        change z.1 - Complex.I * z.2 = p.1 - Complex.I * p.2 at hz
        refine ⟨(z.1 - p.1) / d.1, Prod.ext ?_ ?_⟩
        · dsimp
          field_simp [hd1]
          ring
        · dsimp
          have hIz : Complex.I * (z.2 - p.2) = z.1 - p.1 := by linear_combination -hz
          have hdiff : z.2 - p.2 = -Complex.I * (z.1 - p.1) := by
            calc z.2 - p.2 = -(Complex.I ^ 2) * (z.2 - p.2) := by rw [Complex.I_sq]; ring
              _ = -Complex.I * (Complex.I * (z.2 - p.2)) := by ring
              _ = -Complex.I * (z.1 - p.1) := by rw [hIz]
          rw [hd2]
          field_simp [hd1]
          linear_combination hdiff
  · rintro (⟨c, rfl⟩ | ⟨c, rfl⟩)
    · refine ⟨(c, 0), (1, Complex.I), ?_, ?_, Set.ext fun z => ?_⟩
      · intro h
        have h0 : (1 : ℂ) = 0 := congrArg Prod.fst h
        exact one_ne_zero h0
      · dsimp
        rw [one_pow, Complex.I_sq]
        ring
      · constructor
        · intro hz
          change z.1 + Complex.I * z.2 = c at hz
          refine ⟨z.1 - c, Prod.ext ?_ ?_⟩
          · dsimp; ring
          · dsimp
            have hIz : Complex.I * z.2 = c - z.1 := by linear_combination hz
            calc z.2 = -(Complex.I ^ 2) * z.2 := by rw [Complex.I_sq]; ring
              _ = -Complex.I * (Complex.I * z.2) := by ring
              _ = -Complex.I * (c - z.1) := by rw [hIz]
              _ = 0 + (z.1 - c) * Complex.I := by ring
        · rintro ⟨t, rfl⟩
          change (c + t * 1) + Complex.I * (0 + t * Complex.I) = c
          calc c + t * 1 + Complex.I * (0 + t * Complex.I)
              = c + t * (1 + Complex.I ^ 2) := by ring
            _ = c := by rw [Complex.I_sq]; ring
    · refine ⟨(c, 0), (1, -Complex.I), ?_, ?_, Set.ext fun z => ?_⟩
      · intro h
        have h0 : (1 : ℂ) = 0 := congrArg Prod.fst h
        exact one_ne_zero h0
      · dsimp
        rw [one_pow, neg_sq, Complex.I_sq]
        ring
      · constructor
        · intro hz
          change z.1 - Complex.I * z.2 = c at hz
          refine ⟨z.1 - c, Prod.ext ?_ ?_⟩
          · dsimp; ring
          · dsimp
            have hIz : Complex.I * z.2 = z.1 - c := by linear_combination -hz
            calc z.2 = -(Complex.I ^ 2) * z.2 := by rw [Complex.I_sq]; ring
              _ = -Complex.I * (Complex.I * z.2) := by ring
              _ = -Complex.I * (z.1 - c) := by rw [hIz]
              _ = 0 + (z.1 - c) * -Complex.I := by ring
        · rintro ⟨t, rfl⟩
          change (c + t * 1) - Complex.I * (0 + t * -Complex.I) = c
          calc c + t * 1 - Complex.I * (0 + t * -Complex.I)
              = c + t * (1 + Complex.I ^ 2) := by ring
            _ = c := by rw [Complex.I_sq]; ring
