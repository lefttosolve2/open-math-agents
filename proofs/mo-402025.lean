import OMAStatements.S_mo_402025

private theorem shifted_square {A : Type*} [Ring A] {q x : A}
    (hx : x * x = (q - 1) * x + q) :
    (x + 1) * (x + 1) = (q + 1) * (x + 1) := by
  linear_combination (norm := noncomm_ring) hx

private theorem shifted_braid {A : Type*} [Ring A] {q k x y : A}
    (hx : x * x = (q - 1) * x + q) (hy : y * y = (q - 1) * y + q)
    (hxy : x * y * x - y * x * y = k * (x - y)) :
    (x + 1) * (y + 1) * (x + 1) - (y + 1) * (x + 1) * (y + 1) =
      (k + q) * (x - y) := by
  linear_combination (norm := noncomm_ring) hxy + hx - hy

private theorem mixed_word_relation {A : Type*} [Ring A] [Algebra ℝ A]
    {d : ℝ} {a b c : A} (hc : c * c = d • c) (hac : a * c = c * a)
    (hab : a * b * a - b * a * b = a - b) (hbc : b * c * b = c * b * c) :
    a * c * b * a + a * c * b * c + d • (b * a * c) =
      a * b * a * c + c * b * a * c + d • (a * c * b) := by
  -- The two sequences of braid moves start and end at the same reduced words.
  have firstRoute :
      a * b * a * c * b * a - c * b * a * c * b * c =
        (a - b) * c * b * a + b * c * (a - b) * c := by
    linear_combination (norm := noncomm_ring)
      hab * c * b * a + b * a * hbc * a + b * hac * b * c * a -
      b * c * a * b * hac + b * c * hab * c + hbc * a * b * c - c * b * hac * b * c
  have secondRoute :
      a * b * a * c * b * a - c * b * a * c * b * c =
        a * b * c * (a - b) + c * (a - b) * c * b := by
    linear_combination (norm := noncomm_ring)
      a * b * hac * b * a + a * b * c * hab + a * hbc * a * b +
      hac * b * c * a * b - c * a * b * hac * b + c * hab * c * b + c * b * a * hbc
  have hbcb : b * c * b * a = c * b * a * c := calc
    b * c * b * a = c * b * c * a := congrArg (fun t => t * a) hbc
    _ = c * b * a * c := by simp only [mul_assoc, ← hac]
  have hbcac : b * c * a * c = d • (b * a * c) := calc
    b * c * a * c = b * (c * a) * c := by noncomm_ring
    _ = b * a * (c * c) := by rw [← hac]; noncomm_ring
    _ = d • (b * a * c) := by rw [hc, mul_smul_comm]
  have hbc4 : b * c * b * c = d • (c * b * c) := calc
    b * c * b * c = c * b * c * c := congrArg (fun t => t * c) hbc
    _ = (c * b) * (c * c) := by noncomm_ring
    _ = d • (c * b * c) := by rw [hc, mul_smul_comm]
  have habca : a * b * c * a = a * b * a * c := by simp only [mul_assoc, ← hac]
  have habcb : a * b * c * b = a * c * b * c := by
    simpa only [mul_assoc] using congrArg (fun t => a * t) hbc
  have hcacb : c * a * c * b = d • (a * c * b) := calc
    c * a * c * b = a * c * c * b := by rw [← hac]
    _ = a * (c * c) * b := by noncomm_ring
    _ = d • (a * c * b) := by rw [hc, mul_smul_comm, smul_mul_assoc]
  have hcbc4 : c * b * c * b = d • (c * b * c) := calc
    c * b * c * b = c * (b * c * b) := by noncomm_ring
    _ = c * (c * b * c) := congrArg (fun t => c * t) hbc
    _ = (c * c) * b * c := by noncomm_ring
    _ = d • (c * b * c) := by rw [hc, smul_mul_assoc, smul_mul_assoc]
  have expanded :
      a * c * b * a - b * c * b * a + (b * c * a * c - b * c * b * c) =
        a * b * c * a - a * b * c * b + (c * a * c * b - c * b * c * b) := by
    calc
      _ = (a - b) * c * b * a + b * c * (a - b) * c := by noncomm_ring
      _ = a * b * c * (a - b) + c * (a - b) * c * b := firstRoute.symm.trans secondRoute
      _ = _ := by noncomm_ring
  rw [hbcb, hbcac, hbc4, habca, habcb, hcacb, hcbc4] at expanded
  linear_combination (norm := abel) expanded

theorem OMA.solution : type_of% @OMA.S_mo_402025.main := by
  intro A _ _ q x y z hx hy hz hxz hxy hyz
  let a := x + 1
  let b := y + 1
  let c := z + 1
  have hc : c * c = (q + 1) • c := by
    simpa only [c, Algebra.smul_def, map_add, map_one] using shifted_square hz
  have hac : a * c = c * a := by
    dsimp only [a, c]
    linear_combination (norm := noncomm_ring) hxz
  have hab : a * b * a - b * a * b = a - b := by
    dsimp only [a, b]
    linear_combination (norm := noncomm_ring) shifted_braid hx hy hxy
  have hbc : b * c * b = c * b * c := by
    dsimp only [b, c]
    linear_combination (norm := noncomm_ring) shifted_braid hy hz hyz
  have relation := mixed_word_relation hc hac hab hbc
  refine ⟨relation, ?_⟩
  intro independent
  let coeff : Fin 6 → ℝ := ![1, 1, q + 1, -1, -1, -(q + 1)]
  have sumZero : (∑ i, coeff i • OMA.S_mo_402025.mixedWords a b c i) = 0 := by
    rw [Fin.sum_univ_six]
    change (1 : ℝ) • (a * c * b * a) + (1 : ℝ) • (a * c * b * c) + (q + 1) • (b * a * c) +
      (-1 : ℝ) • (a * b * a * c) + (-1 : ℝ) • (c * b * a * c) + (-(q + 1)) • (a * c * b) = 0
    rw [one_smul, one_smul, neg_one_smul, neg_one_smul, neg_smul]
    linear_combination (norm := abel) relation
  have h := Fintype.linearIndependent_iff.mp independent coeff sumZero (0 : Fin 6)
  simp [coeff] at h

