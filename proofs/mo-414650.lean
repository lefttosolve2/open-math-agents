import OMAStatements.S_mo_414650

open OMA.S_mo_414650

private def Dom (n : ℕ) :=
  (Fin (n + 1) → Fin 2) × (Fin n × Fin (n + 1) → Fin 3)

private instance (n : ℕ) : Fintype (Dom n) :=
  inferInstanceAs (Fintype ((Fin (n + 1) → Fin 2) × (Fin n × Fin (n + 1) → Fin 3)))

private def decode {n : ℕ} (d : Dom n) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
  Matrix.of fun i j =>
    Fin.cases
      (if d.1 j = 0 then 0 else 1)
      (fun i' => if d.2 (i', j) = 0 then -1 else if d.2 (i', j) = 1 then 0 else 1)
      i

private noncomputable def normMat {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    OrthogonalTernary (n + 1) := by
  let t : Fin (n + 1) → ℚ := fun j => if A.val 0 j = -1 then -1 else 1
  have ht : ∀ j, t j = 1 ∨ t j = -1 := by
    intro j
    dsimp [t]
    split_ifs <;> simp
  have ht_sq : ∀ j, t j * t j = 1 := by
    intro j
    rcases ht j with h | h <;> rw [h] <;> norm_num
  let B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℚ :=
    Matrix.of fun i j => A.val i j * t j
  refine ⟨B, ?_, ?_, ?_⟩
  · intro i j
    simp only [B, Matrix.of_apply]
    rcases A.2.1 i j with h | h | h <;> rcases ht j with h' | h' <;>
      rw [h, h'] <;> norm_num
  · have hB_eq : B = A.val * Matrix.diagonal t := by
      ext i j
      simp [B, Matrix.mul_diagonal]
    rw [hB_eq, Matrix.det_mul, Matrix.det_diagonal]
    refine mul_ne_zero A.2.2.1 ?_
    rw [Finset.prod_ne_zero_iff]
    intro j _
    rcases ht j with h | h <;> rw [h] <;> norm_num
  · intro i j hij
    simp only [B, Matrix.of_apply]
    have hsum : ∑ k : Fin (n + 1), A.val i k * t k * (A.val j k * t k) =
        ∑ k : Fin (n + 1), A.val i k * A.val j k := by
      refine Finset.sum_congr rfl fun k _ => ?_
      calc
        A.val i k * t k * (A.val j k * t k) = A.val i k * A.val j k * (t k * t k) := by ring
        _ = A.val i k * A.val j k := by rw [ht_sq k, mul_one]
    rw [hsum]
    exact A.2.2.2 i j hij

private lemma signedPerm_normMat {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    SignedPermutation A (normMat A) := by
  let t : Fin (n + 1) → ℚ := fun j => if A.val 0 j = -1 then -1 else 1
  refine ⟨1, 1, fun _ => 1, t, fun _ => Or.inl rfl, ?_, ?_⟩
  · intro j
    dsimp [t]
    split_ifs <;> simp
  · intro i j
    change A.val i j * t j = 1 * A.val i j * t j
    ring

private noncomputable def enc {n : ℕ} (A : OrthogonalTernary (n + 1)) : Dom n :=
  let B := (normMat A).val
  (fun j => if B 0 j = 0 then 0 else 1,
   fun p => if B p.1.succ p.2 = -1 then 0 else if B p.1.succ p.2 = 0 then 1 else 2)

private lemma decode_enc {n : ℕ} (A : OrthogonalTernary (n + 1)) :
    decode (enc A) = (normMat A).val := by
  ext i j
  simp only [decode, Matrix.of_apply, enc]
  refine Fin.cases ?_ ?_ i
  · simp only [Fin.cases_zero]
    have h0 : (normMat A).val 0 j = 0 ∨ (normMat A).val 0 j = 1 := by
      change A.val 0 j * (if A.val 0 j = -1 then -1 else 1) = 0 ∨
        A.val 0 j * (if A.val 0 j = -1 then -1 else 1) = 1
      rcases A.2.1 0 j with h | h | h <;> rw [h] <;> norm_num
    rcases h0 with h | h <;> simp [h]
  · intro i'
    simp only [Fin.cases_succ]
    rcases (normMat A).2.1 i'.succ j with h | h | h
    · rw [h]; norm_num
    · rw [h]; norm_num
    · rw [h]
      have h1 : (1 : ℚ) ≠ -1 := by norm_num
      have h2 : (1 : ℚ) ≠ 0 := by norm_num
      simp [h1, h2]

theorem OMA.solution : type_of% @OMA.S_mo_414650.main := by
  intro n
  let f : Quot (@SignedPermutation (n + 1)) → Dom n := fun q => enc (Quot.out q)
  have hf : Function.Injective f := by
    intro q₁ q₂ h
    change enc (Quot.out q₁) = enc (Quot.out q₂) at h
    have hval : (normMat (Quot.out q₁)).val = (normMat (Quot.out q₂)).val := by
      rw [← decode_enc, ← decode_enc, h]
    have hnorm : normMat (Quot.out q₁) = normMat (Quot.out q₂) :=
      Subtype.ext hval
    have hq1 : Quot.mk (@SignedPermutation (n + 1)) (normMat (Quot.out q₁)) = q₁ := by
      rw [← Quot.sound (signedPerm_normMat (Quot.out q₁)), Quot.out_eq]
    have hq2 : Quot.mk (@SignedPermutation (n + 1)) (normMat (Quot.out q₂)) = q₂ := by
      rw [← Quot.sound (signedPerm_normMat (Quot.out q₂)), Quot.out_eq]
    rw [← hq1, ← hq2, hnorm]
  calc
    Nat.card (Quot (@SignedPermutation (n + 1))) ≤ Nat.card (Dom n) :=
      Nat.card_le_card_of_injective f hf
    _ = Fintype.card (Dom n) := Nat.card_eq_fintype_card
    _ = 2 ^ (n + 1) * 3 ^ (n * (n + 1)) := by
      change Fintype.card ((Fin (n + 1) → Fin 2) × (Fin n × Fin (n + 1) → Fin 3)) = _
      simp
