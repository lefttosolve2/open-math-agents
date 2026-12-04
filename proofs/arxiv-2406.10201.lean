import OMAStatements.S_arxiv_2406_10201

open OMA.S_arxiv_2406_10201

theorem OMA.S_arxiv_2406_10201.block_mul_entry {A : Type*} [Ring A] (d : A →+ A)
    (hprod : ∀ a b, d (a * b) = d a * b + a * d b) {m n : ℕ}
    {M N : Matrix (Indices m n) (Indices m n) A}
    (hM : blockForm d M) (hN : blockForm d N) (i j : Fin m) :
    ∃ a : A, (M * N) (Sum.inl i) (Sum.inl j) =
      (∑ k : Fin m, M (Sum.inl i) (Sum.inl k) * N (Sum.inl k) (Sum.inl j)) + d a := by
  obtain ⟨F, C, B, D, E, _, rfl⟩ := hM
  obtain ⟨F', C', B', D', E', _, rfl⟩ := hN
  refine ⟨(C * B') i j, ?_⟩
  simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
    Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.of_apply,
    Sum.elim_inl, Sum.elim_inr, map_sum, hprod, Finset.sum_add_distrib]
  rw [add_comm (∑ k, C i k * d (B' k j))]

theorem OMA.solution : type_of% @OMA.S_arxiv_2406_10201.main := by
  intro A _ _ d h1 hprod hdd hcomm m n G hG
  let R := fixedRing d h1 hprod
  let _ : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := by
        intro a b
        apply Subtype.ext
        change (a : A) * (b : A) = (b : A) * (a : A)
        have ha : d a = 0 := a.property
        simpa only [ha, zero_mul, add_zero] using hcomm (a : A) (b : A) }
  let sq : R →+* R := frobenius R 2
  let deriv (a : A) : R := ⟨d a, hdd a⟩
  have sq_deriv (a : A) : sq (deriv a) = 0 := by
    apply Subtype.ext
    change d a ^ 2 = (0 : A)
    have hz : a * a + d a * d a = a * a + 0 :=
      (hcomm a a).symm.trans (add_zero _).symm
    rw [pow_two]
    exact add_left_cancel hz
  have form (g : G) : blockForm d g.val.val := (hG g.val).mp g.property
  have closed (g : G) (i j : Fin m) : d (g.val.val (Sum.inl i) (Sum.inl j)) = 0 := by
    obtain ⟨F, C, B, D, E, hF, h⟩ := form g
    rw [h, Matrix.fromBlocks_apply₁₁]
    exact hF i j
  let block (g : G) : Matrix (Fin m) (Fin m) R :=
    Matrix.of fun i j => ⟨g.val.val (Sum.inl i) (Sum.inl j), closed g i j⟩
  have block_one : block 1 = 1 := by
    apply Matrix.ext
    intro i j
    apply Subtype.ext
    change (1 : Matrix (Indices m n) (Indices m n) A) (Sum.inl i) (Sum.inl j) =
      ((1 : Matrix (Fin m) (Fin m) R) i j : A)
    by_cases hij : i = j
    · subst j
      simp
    · simp [hij]
  have block_mul (g h : G) (i j : Fin m) :
      ∃ a : A, block (g * h) i j = (block g * block h) i j + deriv a := by
    obtain ⟨a, ha⟩ := block_mul_entry d hprod (form g) (form h) i j
    refine ⟨a, Subtype.ext ?_⟩
    change (g.val.val * h.val.val) (Sum.inl i) (Sum.inl j) =
      R.subtype (∑ k, block g i k * block h k j) + d a
    simpa only [map_sum, map_mul, Subring.subtype_apply, block, Matrix.of_apply] using ha
  let matrixSq : Matrix (Fin m) (Fin m) R →+* Matrix (Fin m) (Fin m) R := sq.mapMatrix
  let f : G →* Matrix (Fin m) (Fin m) R :=
    { toFun := fun g => matrixSq (block g)
      map_one' := by rw [block_one, map_one]
      map_mul' := by
        intro g h
        rw [← map_mul]
        apply Matrix.ext
        intro i j
        change sq (block (g * h) i j) = sq ((block g * block h) i j)
        obtain ⟨a, ha⟩ := block_mul g h i j
        rw [ha, map_add, sq_deriv, add_zero] }
  exact ⟨f.toHomUnits, fun _ _ _ => rfl⟩
