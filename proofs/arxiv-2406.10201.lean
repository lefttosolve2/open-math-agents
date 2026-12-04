import OMAStatements.S_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

private lemma add_self_eq_zero_char2 {A : Type*} [Ring A] [CharP A 2] (a : A) : a + a = 0 := by
  have h2 : (2 : A) = 0 := by
    simpa using (CharP.cast_eq_zero A 2)
  calc a + a = (1 + 1) * a := by rw [add_mul, one_mul]
    _ = (2 : A) * a := by norm_num
    _ = 0 := by rw [h2, zero_mul]

private lemma der_sq_zero {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (a : A) :
    d a * d a = 0 := by
  have h := hcomm a a
  exact add_left_cancel (h.symm.trans (add_zero (a * a)).symm)

private lemma comm_of_der_zero_left {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {a b : A} (ha : d a = 0) :
    a * b = b * a := by
  rw [hcomm a b, ha, zero_mul, add_zero]

private lemma der_sq_eq_zero {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b)
    (hdd : ∀ a, d (d a) = 0)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) (a : A) :
    d (a ^ 2) = 0 := by
  rw [sq, hprod a a, comm_of_der_zero_left d hcomm (hdd a)]
  exact add_self_eq_zero_char2 (a * d a)

private lemma sq_add_of_der_zero {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {a b : A} (ha : d a = 0) :
    (a + b) ^ 2 = a ^ 2 + b ^ 2 := by
  have hab : b * a = a * b := (comm_of_der_zero_left d hcomm ha).symm
  rw [sq, sq, sq, add_mul, mul_add, mul_add, hab,
    add_assoc (a * a), ← add_assoc (a * b), add_self_eq_zero_char2 (a * b), zero_add]

private lemma sq_sum_of_der_zero {A : Type*} [Ring A] [CharP A 2] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {ι : Type*} (s : Finset ι) (f : ι → A)
    (hf : ∀ x ∈ s, d (f x) = 0) :
    (∑ x ∈ s, f x) ^ 2 = ∑ x ∈ s, (f x) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      sq_add_of_der_zero d hcomm (hf a (Finset.mem_insert_self a s)),
      ih (fun x hx => hf x (Finset.mem_insert_of_mem hx))]

private lemma sq_mul_of_der_zero {A : Type*} [Ring A] (d : A →+ A)
    (hcomm : ∀ a b, a * b = b * a + d a * d b) {a b : A} (ha : d a = 0) :
    (a * b) ^ 2 = a ^ 2 * b ^ 2 := by
  have hab : b * a = a * b := (comm_of_der_zero_left d hcomm ha).symm
  rw [sq, sq, sq, mul_assoc a b (a * b), ← mul_assoc b a b,
    hab, mul_assoc a b b, ← mul_assoc a a (b * b)]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  let R := fixedRing d h1 hprod
  let sqMat : Matrix (Indices m n) (Indices m n) A → Matrix (Fin m) (Fin m) R :=
    fun M i j => ⟨(M (Sum.inl i) (Sum.inl j)) ^ 2, der_sq_eq_zero d hprod hdd hcomm _⟩
  have hsq_one : sqMat (1 : Matrix (Indices m n) (Indices m n) A) = 1 := by
    ext i j
    show ((1 : Matrix (Indices m n) (Indices m n) A) (Sum.inl i) (Sum.inl j)) ^ 2 =
      ((1 : Matrix (Fin m) (Fin m) R) i j : A)
    by_cases hij : i = j
    · subst hij
      rw [Matrix.one_apply_eq, Matrix.one_apply_eq]
      show (1 : A) ^ 2 = 1
      simp
    · rw [Matrix.one_apply_ne (fun h => hij (Sum.inl.inj h)), Matrix.one_apply_ne hij]
      show (0 : A) ^ 2 = 0
      simp
  have hsq_mul : ∀ M₁ M₂ : Matrix (Indices m n) (Indices m n) A,
      blockForm d M₁ → blockForm d M₂ → sqMat (M₁ * M₂) = sqMat M₁ * sqMat M₂ := by
    rintro M₁ M₂ ⟨F₁, C₁, B₁, D₁, E₁, hF₁, rfl⟩ ⟨F₂, C₂, B₂, D₂, E₂, hF₂, rfl⟩
    ext i j
    show ((Matrix.fromBlocks F₁
        (Matrix.of fun i j => Sum.elim (C₁ i) (fun k => d (C₁ i k)) j)
        (Matrix.of fun i j => Sum.elim (fun k => d (B₁ k j)) (fun k => B₁ k j) i)
        (Matrix.fromBlocks D₁ (D₁.map d) E₁ (D₁ + E₁.map d)) *
      Matrix.fromBlocks F₂
        (Matrix.of fun i j => Sum.elim (C₂ i) (fun k => d (C₂ i k)) j)
        (Matrix.of fun i j => Sum.elim (fun k => d (B₂ k j)) (fun k => B₂ k j) i)
        (Matrix.fromBlocks D₂ (D₂.map d) E₂ (D₂ + E₂.map d))) (Sum.inl i) (Sum.inl j)) ^ 2 =
      ((sqMat _ * sqMat _) i j : A)
    have hmul_entry : (Matrix.fromBlocks F₁
        (Matrix.of fun i j => Sum.elim (C₁ i) (fun k => d (C₁ i k)) j)
        (Matrix.of fun i j => Sum.elim (fun k => d (B₁ k j)) (fun k => B₁ k j) i)
        (Matrix.fromBlocks D₁ (D₁.map d) E₁ (D₁ + E₁.map d)) *
      Matrix.fromBlocks F₂
        (Matrix.of fun i j => Sum.elim (C₂ i) (fun k => d (C₂ i k)) j)
        (Matrix.of fun i j => Sum.elim (fun k => d (B₂ k j)) (fun k => B₂ k j) i)
        (Matrix.fromBlocks D₂ (D₂.map d) E₂ (D₂ + E₂.map d))) (Sum.inl i) (Sum.inl j) =
      (∑ k : Fin m, F₁ i k * F₂ k j) + ∑ l : Fin n, d (C₁ i l * B₂ l j) := by
      rw [Matrix.mul_apply, Fintype.sum_sum_type]
      simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.of_apply, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
      congr 1
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [hprod (C₁ i l) (B₂ l j), add_comm]
    rw [hmul_entry]
    have hd_F : d (∑ k : Fin m, F₁ i k * F₂ k j) = 0 := by
      rw [map_sum]
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [hprod, hF₁ i k, hF₂ k j, zero_mul, mul_zero, add_zero]
    rw [sq_add_of_der_zero d hcomm hd_F]
    have hsq1 : (∑ k : Fin m, F₁ i k * F₂ k j) ^ 2 = ∑ k : Fin m, (F₁ i k) ^ 2 * (F₂ k j) ^ 2 := by
      rw [sq_sum_of_der_zero d hcomm _ _ (fun k _ => by
        rw [hprod, hF₁ i k, hF₂ k j, zero_mul, mul_zero, add_zero])]
      refine Finset.sum_congr rfl fun k _ => sq_mul_of_der_zero d hcomm (hF₁ i k)
    have hsq2 : (∑ l : Fin n, d (C₁ i l * B₂ l j)) ^ 2 = 0 := by
      rw [sq_sum_of_der_zero d hcomm _ _ (fun l _ => hdd _)]
      refine Finset.sum_eq_zero fun l _ => by
        rw [sq]
        exact der_sq_zero d hcomm _
    rw [hsq1, hsq2, add_zero, Matrix.mul_apply, AddSubmonoidClass.coe_finset_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    change F₁ i k ^ 2 * F₂ k j ^ 2 = ((sqMat _ i k : A) * (sqMat _ k j : A))
    simp [sqMat]
  let φ : G →* Matrix (Fin m) (Fin m) R :=
    { toFun := fun g => sqMat g.val.val
      map_one' := hsq_one
      map_mul' := fun g₁ g₂ => hsq_mul g₁.val.val g₂.val.val ((hG g₁.val).mp g₁.2) ((hG g₂.val).mp g₂.2) }
  refine ⟨MonoidHom.toHomUnits φ, fun g i j => rfl⟩
