import OMAStatements.S_mo_207423

private lemma I_sq : (Complex.I : ℂ)^2 = -1 := by
  rw [pow_two]; exact Complex.I_mul_I

private lemma neg_I_sq : (-Complex.I : ℂ)^2 = -1 := by
  rw [show (-Complex.I : ℂ)^2 = Complex.I^2 by ring, I_sq]

private lemma minimal_dir (u v : ℂ) (h : (u, v) ≠ (0, 0)) :
    u ^ 2 + v ^ 2 = 0 ↔ v = Complex.I * u ∨ v = -Complex.I * u := by
  constructor
  · intro hzero
    have expand : (u + Complex.I * v) * (u - Complex.I * v) = u^2 + v^2 := by
      have hsq : (Complex.I * v)^2 = -v^2 := by rw [mul_pow, I_sq]; ring
      calc (u + Complex.I * v) * (u - Complex.I * v)
            = u^2 - (Complex.I * v)^2 := by ring
        _ = u^2 - (-v^2) := by rw [hsq]
        _ = u^2 + v^2 := by ring
    have hfac : (u + Complex.I * v) * (u - Complex.I * v) = 0 := by rw [expand, hzero]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · left
      have hu : u = -(Complex.I * v) := by linear_combination h1
      have hvu : Complex.I * u = v := by
        rw [hu]
        calc Complex.I * -(Complex.I * v) = -(Complex.I * Complex.I) * v := by ring
          _ = -(-1) * v := by rw [Complex.I_mul_I]
          _ = v := by ring
      exact hvu.symm
    · right
      have hu : u = Complex.I * v := by linear_combination h2
      have hvu : -Complex.I * u = v := by
        rw [hu]
        calc -Complex.I * (Complex.I * v) = -(Complex.I * Complex.I) * v := by ring
          _ = -(-1) * v := by rw [Complex.I_mul_I]
          _ = v := by ring
      exact hvu.symm
  · rintro (h | h)
    · rw [h]
      have hsq : (Complex.I * u)^2 = -u^2 := by rw [mul_pow, I_sq]; ring
      rw [hsq]; ring
    · rw [h]
      have hsq : (-Complex.I * u)^2 = -u^2 := by
        rw [mul_pow, neg_I_sq]; ring
      rw [hsq]; ring

private lemma line_left (p d : ℂ × ℂ) (hd1 : d.1 ≠ 0)
    (hd2 : d.2 = Complex.I * d.1) :
    {z : ℂ × ℂ | ∃ t : ℂ, z = (p.1 + t * d.1, p.2 + t * d.2)}
      = {z : ℂ × ℂ | z.1 + Complex.I * z.2 = p.1 + Complex.I * p.2} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    dsimp
    rw [hd2]
    have hcoef : d.1 + Complex.I * (Complex.I * d.1) = 0 := by
      rw [show Complex.I * (Complex.I * d.1) = (Complex.I * Complex.I) * d.1 by ring]
      rw [Complex.I_mul_I]; ring
    calc p.1 + t * d.1 + Complex.I * (p.2 + t * (Complex.I * d.1))
        = p.1 + Complex.I * p.2 + t * (d.1 + Complex.I * (Complex.I * d.1)) := by ring
      _ = p.1 + Complex.I * p.2 + t * 0 := by rw [hcoef]
      _ = p.1 + Complex.I * p.2 := by ring
  · intro hz
    let t : ℂ := (z.1 - p.1) / d.1
    have ht : p.1 + t * d.1 = z.1 := by
      dsimp [t]
      rw [div_mul_cancel₀ (z.1 - p.1) hd1]
      ring
    have ht' : t * d.1 = z.1 - p.1 := by linear_combination ht
    have key : z.2 - p.2 = Complex.I * (z.1 - p.1) := by
      have h1 : Complex.I * (z.1 + Complex.I * z.2) = Complex.I * (p.1 + Complex.I * p.2) := by rw [hz]
      have h2 : Complex.I * (z.1 + Complex.I * z.2) = Complex.I * z.1 - z.2 := by
        rw [mul_add, show Complex.I * (Complex.I * z.2) = (Complex.I * Complex.I) * z.2 by ring]
        rw [Complex.I_mul_I]; ring
      have h3 : Complex.I * (p.1 + Complex.I * p.2) = Complex.I * p.1 - p.2 := by
        rw [mul_add, show Complex.I * (Complex.I * p.2) = (Complex.I * Complex.I) * p.2 by ring]
        rw [Complex.I_mul_I]; ring
      rw [h2, h3] at h1
      linear_combination -h1
    have hz2 : z.2 = p.2 + t * (Complex.I * d.1) := by
      rw [show t * (Complex.I * d.1) = Complex.I * (t * d.1) by ring]
      rw [ht']
      linear_combination key
    refine ⟨t, ?_⟩
    ext <;> dsimp
    · exact ht.symm
    · rw [hd2]; exact hz2

private lemma line_right (p d : ℂ × ℂ) (hd1 : d.1 ≠ 0)
    (hd2 : d.2 = -Complex.I * d.1) :
    {z : ℂ × ℂ | ∃ t : ℂ, z = (p.1 + t * d.1, p.2 + t * d.2)}
      = {z : ℂ × ℂ | z.1 - Complex.I * z.2 = p.1 - Complex.I * p.2} := by
  ext z
  constructor
  · rintro ⟨t, rfl⟩
    dsimp
    rw [hd2]
    have hcoef : d.1 - Complex.I * (-Complex.I * d.1) = 0 := by
      have h1 : Complex.I * (-Complex.I * d.1) = d.1 := by
        rw [show Complex.I * (-Complex.I * d.1) = (Complex.I * -Complex.I) * d.1 by ring]
        rw [show Complex.I * -Complex.I = -(Complex.I * Complex.I) by ring]
        rw [Complex.I_mul_I]; ring
      rw [h1]; ring
    calc p.1 + t * d.1 - Complex.I * (p.2 + t * (-Complex.I * d.1))
        = p.1 - Complex.I * p.2 + t * (d.1 - Complex.I * (-Complex.I * d.1)) := by ring
      _ = p.1 - Complex.I * p.2 + t * 0 := by rw [hcoef]
      _ = p.1 - Complex.I * p.2 := by ring
  · intro hz
    let t : ℂ := (z.1 - p.1) / d.1
    have ht : p.1 + t * d.1 = z.1 := by
      dsimp [t]
      rw [div_mul_cancel₀ (z.1 - p.1) hd1]
      ring
    have ht' : t * d.1 = z.1 - p.1 := by linear_combination ht
    have key : z.2 - p.2 = -Complex.I * (z.1 - p.1) := by
      have h1 : Complex.I * (z.1 - Complex.I * z.2) = Complex.I * (p.1 - Complex.I * p.2) := by rw [hz]
      have h2 : Complex.I * (z.1 - Complex.I * z.2) = Complex.I * z.1 + z.2 := by
        rw [mul_sub, show Complex.I * (Complex.I * z.2) = (Complex.I * Complex.I) * z.2 by ring]
        rw [Complex.I_mul_I]; ring
      have h3 : Complex.I * (p.1 - Complex.I * p.2) = Complex.I * p.1 + p.2 := by
        rw [mul_sub, show Complex.I * (Complex.I * p.2) = (Complex.I * Complex.I) * p.2 by ring]
        rw [Complex.I_mul_I]; ring
      rw [h2, h3] at h1
      linear_combination h1
    have hz2 : z.2 = p.2 + t * (-Complex.I * d.1) := by
      rw [show t * (-Complex.I * d.1) = -Complex.I * (t * d.1) by ring]
      rw [ht']
      linear_combination key
    refine ⟨t, ?_⟩
    ext <;> dsimp
    · exact ht.symm
    · rw [hd2]; exact hz2

theorem OMA.solution : type_of% @OMA.S_mo_207423.main := by
  constructor
  · intro u v hne
    exact minimal_dir u v hne
  · intro L
    constructor
    · rintro ⟨p, d, hdne, hdmin, hL⟩
      have hdir := (minimal_dir d.1 d.2 (by simpa using hdne)).mp hdmin
      have hd1 : d.1 ≠ 0 := by
        intro h0
        apply hdne
        have hd2sq : d.2 ^ 2 = 0 := by
          have h := hdmin
          rw [h0] at h
          simpa using h
        have hd2 : d.2 = 0 := by
          have hsq : d.2 * d.2 = 0 := by simpa [pow_two] using hd2sq
          rcases mul_eq_zero.mp hsq with h | h <;> exact h
        rw [Prod.ext_iff]
        exact ⟨h0, hd2⟩
      rcases hdir with hdir | hdir
      · left
        refine ⟨p.1 + Complex.I * p.2, ?_⟩
        exact hL.trans (line_left p d hd1 hdir)
      · right
        refine ⟨p.1 - Complex.I * p.2, ?_⟩
        exact hL.trans (line_right p d hd1 hdir)
    · rintro (⟨c, hL⟩ | ⟨c, hL⟩)
      · refine ⟨(c, 0), (1, Complex.I), ?_, ?_, ?_⟩
        · intro h
          have h1 : (1 : ℂ) = 0 := by simpa using congrArg Prod.fst h
          exact absurd h1 (by norm_num)
        · rw [show (1:ℂ)^2 = 1 by ring]
          rw [I_sq]
          ring
        · have hline := line_left (c, 0) (1, Complex.I) one_ne_zero (by simp)
          exact hL.trans (by simpa using hline.symm)
      · refine ⟨(c, 0), (1, -Complex.I), ?_, ?_, ?_⟩
        · intro h
          have h1 : (1 : ℂ) = 0 := by simpa using congrArg Prod.fst h
          exact absurd h1 (by norm_num)
        · rw [show (1:ℂ)^2 = 1 by ring]
          rw [neg_I_sq]
          ring
        · have hline := line_right (c, 0) (1, -Complex.I) one_ne_zero (by simp)
          exact hL.trans (by simpa using hline.symm)
