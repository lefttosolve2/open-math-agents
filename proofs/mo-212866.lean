import OMAStatements.S_mo_212866

open OMA.S_mo_212866

private lemma assocDefect_eq {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z : S) :
    assocDefect μ x y z = gerstComp μ μ x y z - hochDiff2 μ x y z := by
  simp only [assocDefect, gerstComp, hochDiff2, add_mul, mul_add, map_add,
    LinearMap.add_apply, mul_assoc]
  abel

private lemma assocDefect_add_left {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x₁ x₂ y z : S) :
    assocDefect μ (x₁ + x₂) y z = assocDefect μ x₁ y z + assocDefect μ x₂ y z := by
  simp only [assocDefect_eq, gerstComp, hochDiff2, add_mul, map_add, LinearMap.add_apply]
  abel

private lemma assocDefect_add_mid {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y₁ y₂ z : S) :
    assocDefect μ x (y₁ + y₂) z = assocDefect μ x y₁ z + assocDefect μ x y₂ z := by
  simp only [assocDefect_eq, gerstComp, hochDiff2, add_mul, mul_add, map_add, LinearMap.add_apply]
  abel

private lemma assocDefect_add_right {R S : Type*} [CommRing R] [Ring S] [Algebra R S]
    (μ : S →ₗ[R] S →ₗ[R] S) (x y z₁ z₂ : S) :
    assocDefect μ x y (z₁ + z₂) = assocDefect μ x y z₁ + assocDefect μ x y z₂ := by
  simp only [assocDefect_eq, gerstComp, hochDiff2, mul_add, map_add]
  abel

private lemma one_add_mul_geom_sum {A : Type*} [Ring A] (φ : A) (N : ℕ) (hN : φ ^ N = 0) :
    (1 + φ) * (∑ r ∈ Finset.range N, (-φ) ^ r) = 1 ∧
    (∑ r ∈ Finset.range N, (-φ) ^ r) * (1 + φ) = 1 := by
  have hneg : (-φ) ^ N = 0 := by
    rw [neg_pow, hN, mul_zero]
  have h1 : ∀ m : ℕ, (1 - (-φ)) * (∑ r ∈ Finset.range m, (-φ) ^ r) = 1 - (-φ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, ← pow_succ']
      abel
  have h2 : ∀ m : ℕ, (∑ r ∈ Finset.range m, (-φ) ^ r) * (1 - (-φ)) = 1 - (-φ) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_mul, ih, mul_sub, mul_one, ← pow_succ]
      abel
  have h1N := h1 N
  have h2N := h2 N
  rw [sub_neg_eq_add, hneg, sub_zero] at h1N h2N
  exact ⟨h1N, h2N⟩

theorem OMA.solution : type_of% @OMA.S_mo_212866.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Maurer–Cartan characterization
    intro R S _ _ _ μ
    constructor
    · intro h x y z
      have h0 := h x y z
      rw [assocDefect_eq, sub_eq_zero] at h0
      exact h0.symm
    · intro h x y z
      rw [assocDefect_eq, sub_eq_zero]
      exact (h x y z).symm
  · -- Part 2: First-order deformations over dual numbers ≃ HH²(S, S)
    intro R S _ _ _ μ μ'
    refine ⟨?_, ?_⟩
    · constructor
      · intro hassoc x y z
        have h := congr_arg Prod.snd (hassoc x 0 y 0 z 0)
        simp only [mul_zero, zero_mul, add_zero, zero_add] at h
        rw [hochDiff2]
        have h' : μ x y * z + μ (x * y) z - (x * μ y z + μ x (y * z)) = 0 :=
          sub_eq_zero.mpr h
        calc x * μ y z - μ (x * y) z + μ x (y * z) - μ x y * z
            = -(μ x y * z + μ (x * y) z - (x * μ y z + μ x (y * z))) := by abel
          _ = 0 := by rw [h', neg_zero]
      · intro hcoc a₀ a₁ b₀ b₁ c₀ c₁
        apply Prod.ext
        · exact mul_assoc a₀ b₀ c₀
        · dsimp only
          have hc := hcoc a₀ b₀ c₀
          rw [hochDiff2] at hc
          apply sub_eq_zero.mp
          simp only [add_mul, mul_add, mul_assoc]
          calc a₀ * (b₀ * c₁) + (a₀ * (b₁ * c₀) + a₁ * (b₀ * c₀) + μ a₀ b₀ * c₀) + μ (a₀ * b₀) c₀ -
                (a₀ * (b₀ * c₁) + a₀ * (b₁ * c₀) + a₀ * μ b₀ c₀ + a₁ * (b₀ * c₀) + μ a₀ (b₀ * c₀))
              = -(a₀ * μ b₀ c₀ - μ (a₀ * b₀) c₀ + μ a₀ (b₀ * c₀) - μ a₀ b₀ * c₀) := by abel
            _ = 0 := by rw [hc, neg_zero]
    · intro φ
      constructor
      · intro hiso x y
        have h := congr_arg Prod.snd (hiso x 0 y 0)
        simp only [mul_zero, zero_mul, add_zero, zero_add] at h
        rw [hochDiff1]
        have h' : μ x y + φ (x * y) - (x * φ y + φ x * y + μ' x y) = 0 :=
          sub_eq_zero.mpr h
        apply sub_eq_zero.mp
        calc μ x y - μ' x y - (x * φ y - φ (x * y) + φ x * y)
            = μ x y + φ (x * y) - (x * φ y + φ x * y + μ' x y) := by abel
          _ = 0 := h'
      · intro hcob a₀ a₁ b₀ b₁
        apply Prod.ext
        · rfl
        · dsimp only
          have hc := hcob a₀ b₀
          rw [hochDiff1] at hc
          apply sub_eq_zero.mp
          simp only [mul_add, add_mul]
          calc a₀ * b₁ + a₁ * b₀ + μ a₀ b₀ + φ (a₀ * b₀) -
                (a₀ * b₁ + a₀ * φ b₀ + (a₁ * b₀ + φ a₀ * b₀) + μ' a₀ b₀)
              = (μ a₀ b₀ - μ' a₀ b₀) - (a₀ * φ b₀ - φ (a₀ * b₀) + φ a₀ * b₀) := by abel
            _ = 0 := by rw [hc, sub_self]
  · -- Part 3: Small-extension obstruction theory
    intro R S _ _ _ J M hJM μ hμM hdefJ hμJ hdefM
    have hshift : ∀ η : S →ₗ[R] S →ₗ[R] S,
        (∀ x y : S, η x y ∈ J) →
        (∀ x : S, ∀ m ∈ M, η x m = 0 ∧ η m x = 0) →
        ∀ x y z : S, assocDefect (μ + η) x y z = assocDefect μ x y z - hochDiff2 η x y z := by
      intro η hηJ hηM x y z
      rw [assocDefect_eq, assocDefect_eq]
      have h1 : μ (η x y) z = 0 := (hμJ z (η x y) (hηJ x y)).2
      have h2 : μ x (η y z) = 0 := (hμJ x (η y z) (hηJ y z)).1
      have h3 : η (μ x y) z = 0 := (hηM z (μ x y) (hμM x y)).2
      have h4 : η x (μ y z) = 0 := (hηM x (μ y z) (hμM y z)).1
      have h5 : η (η x y) z = 0 := (hηM z (η x y) (hJM (hηJ x y))).2
      have h6 : η x (η y z) = 0 := (hηM x (η y z) (hJM (hηJ y z))).1
      simp only [gerstComp, hochDiff2, LinearMap.add_apply, map_add, mul_add, add_mul,
        h1, h2, h3, h4, h5, h6, add_zero]
      abel
    refine ⟨?_, hshift, ?_⟩
    · -- 3a: assocDefect μ is a Hochschild 3-cocycle via the Pentagon identity
      intro x y z w
      let mul : S → S → S := fun a b => a * b + μ a b
      have hmul_sub_r : ∀ a b c : S, mul a (b - c) = mul a b - mul a c := by
        intro a b c
        simp only [mul, mul_sub, map_sub]
        abel
      have hmul_sub_l : ∀ a b c : S, mul (a - b) c = mul a c - mul b c := by
        intro a b c
        simp only [mul, sub_mul, map_sub, LinearMap.sub_apply]
        abel
      have hdef_mul : ∀ a b c : S, assocDefect μ a b c = mul (mul a b) c - mul a (mul b c) :=
        fun _ _ _ => rfl
      have hpent :
          mul x (assocDefect μ y z w) - assocDefect μ (mul x y) z w +
            assocDefect μ x (mul y z) w - assocDefect μ x y (mul z w) +
            mul (assocDefect μ x y z) w = 0 := by
        simp only [hdef_mul, hmul_sub_r, hmul_sub_l]
        abel
      have t1 : mul x (assocDefect μ y z w) = x * assocDefect μ y z w := by
        simp only [mul, (hμJ x _ (hdefJ y z w)).1, add_zero]
      have t5 : mul (assocDefect μ x y z) w = assocDefect μ x y z * w := by
        simp only [mul, (hμJ w _ (hdefJ x y z)).2, add_zero]
      have t2 : assocDefect μ (mul x y) z w = assocDefect μ (x * y) z w := by
        simp only [mul, assocDefect_add_left, (hdefM (μ x y) (hμM x y) z w).1, add_zero]
      have t3 : assocDefect μ x (mul y z) w = assocDefect μ x (y * z) w := by
        simp only [mul, assocDefect_add_mid, (hdefM (μ y z) (hμM y z) x w).2.1, add_zero]
      have t4 : assocDefect μ x y (mul z w) = assocDefect μ x y (z * w) := by
        simp only [mul, assocDefect_add_right, (hdefM (μ z w) (hμM z w) x y).2.2, add_zero]
      rw [t1, t2, t3, t4, t5] at hpent
      exact hpent
    · -- 3b: Liftability iff assocDefect μ is a J-valued 2-coboundary
      constructor
      · rintro ⟨η, hηJ, hηM, hassoc⟩
        refine ⟨η, hηJ, hηM, ?_⟩
        intro x y z
        have h := hassoc x y z
        rw [hshift η hηJ hηM x y z, sub_eq_zero] at h
        exact h
      · rintro ⟨η, hηJ, hηM, hcob⟩
        refine ⟨η, hηJ, hηM, ?_⟩
        intro x y z
        rw [hshift η hηJ hηM x y z, hcob x y z, sub_self]
  · -- Part 4: Nilpotent gauge inverse, gauge transport of MC solutions, and dg-Lie MC functoriality
    refine ⟨?_, ?_, ?_⟩
    · intro R S _ _ _ φ N hN
      exact one_add_mul_geom_sum φ N hN
    · intro R S _ _ _ g μ hassoc
      let μ' : S →ₗ[R] S →ₗ[R] S :=
        LinearMap.mk₂ R (fun x y => g (g.symm x * g.symm y + μ (g.symm x) (g.symm y)) - x * y)
          (fun x₁ x₂ y => by simp [add_mul, map_add]; abel)
          (fun r x y => by simp [map_smul, smul_sub])
          (fun x y₁ y₂ => by simp [mul_add, map_add]; abel)
          (fun r x y => by simp [map_smul, smul_sub])
      refine ⟨μ', fun x y => rfl, ?_⟩
      intro x y z
      have hdef' : assocDefect μ' x y z = 0 := by
        have hmul' : ∀ a b : S, a * b + μ' a b = g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) := by
          intro a b
          change a * b + (g (g.symm a * g.symm b + μ (g.symm a) (g.symm b)) - a * b) = _
          abel
        simp only [assocDefect, hmul', LinearEquiv.symm_apply_apply]
        rw [← map_sub]
        have h0 := hassoc (g.symm x) (g.symm y) (g.symm z)
        rw [assocDefect] at h0
        rw [h0, map_zero]
      rw [assocDefect_eq, sub_eq_zero] at hdef'
      exact hdef'.symm
    · intro R L₁ L₂ M₁ M₂ _ _ _ _ _ _ _ _ _ dL brL dM brM f₁ f₂ hd hbr x hx
      change (2 : R) • dM (f₁ x) + brM (f₁ x) (f₁ x) = 0
      rw [← hd x, ← hbr x x, ← map_smul, ← map_add]
      have hx' : (2 : R) • dL x + brL x x = 0 := hx
      rw [hx', map_zero]
