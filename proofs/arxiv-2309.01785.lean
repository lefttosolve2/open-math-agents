import OMAStatements.S_arxiv_2309_01785

private lemma scaledInverse {K R : Type} [Field K] [Ring R] [Algebra K R]
    (a : Rˣ) (p c : K) (h : (a : R) ^ 2 + p • (a : R) + c • 1 = 0) :
    c • (↑a⁻¹ : R) = -((a : R) + p • 1) := by
  apply eq_neg_of_add_eq_zero_left
  have h' := congrArg (fun x : R => x * (↑a⁻¹ : R)) h
  have hinv : (a : R) * (↑a⁻¹ : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  simp only [pow_two, add_mul, smul_mul_assoc, mul_assoc, hinv, mul_one, one_mul,
    zero_mul] at h'
  simpa only [add_comm] using h'

private lemma commuteExpanded {K R : Type} [Field K] [Ring R] [Algebra K R]
    (a b : R) (p q c e : K) (h : a ^ 2 + p • a + c • 1 = 0) :
    Commute a (a * b + b * a + p • b + q • a + e • 1) := by
  have hquad : a * a + p • a = -(c • (1 : R)) := by
    apply eq_neg_of_add_eq_zero_left
    simpa only [pow_two] using h
  have hcentral : (a * a + p • a) * b = b * (a * a + p • a) := by
    rw [hquad]
    simp only [neg_mul, mul_neg, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
  show a * _ = _ * a
  calc
    _ = (a * a + p • a) * b + a * (b * a) + q • (a * a) + e • a := by
      noncomm_ring
    _ = b * (a * a + p • a) + a * (b * a) + q • (a * a) + e • a := by
      rw [hcentral]
    _ = _ := by noncomm_ring

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01785.main := by
  intro K V _ _ _ a b p q c d _ ha hb
  let A : Module.End K V := a
  let B : Module.End K V := b
  change Commute A (A * B + (c * d) • (↑(a * b)⁻¹ : Module.End K V)) ∧
    Commute B (A * B + (c * d) • (↑(a * b)⁻¹ : Module.End K V))
  have hscaled : (c * d) • (↑(a * b)⁻¹ : Module.End K V) =
      (d • (↑b⁻¹ : Module.End K V)) * (c • (↑a⁻¹ : Module.End K V)) := by
    rw [mul_inv_rev, Units.val_mul, smul_mul_assoc, mul_smul_comm, smul_smul, mul_comm d c]
  rw [hscaled, scaledInverse a p c ha, scaledInverse b q d hb]
  change Commute A (A * B + (-(B + q • 1)) * (-(A + p • 1))) ∧
    Commute B (A * B + (-(B + q • 1)) * (-(A + p • 1)))
  have hexpand : A * B + (-(B + q • 1)) * (-(A + p • 1)) =
      A * B + B * A + p • B + q • A + (p * q) • 1 := by
    rw [neg_mul_neg]
    noncomm_ring [smul_add, smul_smul, mul_comm q p]
  rw [hexpand]
  refine ⟨commuteExpanded A B p q c (p * q) ha, ?_⟩
  have hswap : A * B + B * A + p • B + q • A + (p * q) • 1 =
      B * A + A * B + q • A + p • B + (p * q) • 1 := by abel
  rw [hswap]
  exact commuteExpanded B A q p d (p * q) hb
