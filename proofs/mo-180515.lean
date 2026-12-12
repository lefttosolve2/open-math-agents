import OMAStatements.S_mo_180515

namespace OMA.S_mo_180515

universe u

private lemma dualFst_dualMatrix {R : Type u} [CommRing R] {n : ℕ}
    (A V : Matrix (Fin n) (Fin n) R) :
    dualFst (dualMatrix A V) = A := by
  ext i j
  simp [dualFst, dualMatrix]

private lemma dualSnd_dualMatrix {R : Type u} [CommRing R] {n : ℕ}
    (A V : Matrix (Fin n) (Fin n) R) :
    dualSnd (dualMatrix A V) = V := by
  ext i j
  simp [dualSnd, dualMatrix]

private lemma dualMatrix_fst_snd {R : Type u} [CommRing R] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) (DualNumber R)) :
    dualMatrix (dualFst M) (dualSnd M) = M := by
  ext i j <;> simp [dualMatrix, dualFst, dualSnd]

private lemma dualMatrix_inj {R : Type u} [CommRing R] {n : ℕ}
    {A B U V : Matrix (Fin n) (Fin n) R}
    (h : dualMatrix A U = dualMatrix B V) : A = B ∧ U = V := by
  constructor
  · simpa [dualFst_dualMatrix] using congrArg dualFst h
  · simpa [dualSnd_dualMatrix] using congrArg dualSnd h

private lemma dualMatrix_one_zero {R : Type u} [CommRing R] {n : ℕ} :
    dualMatrix (1 : Matrix (Fin n) (Fin n) R) 0 = 1 := by
  ext i j
  · by_cases hij : i = j
    · subst hij; simp [dualMatrix]
    · simp [dualMatrix, hij]
  · by_cases hij : i = j
    · subst hij; simp [dualMatrix]
    · simp [dualMatrix, hij]

private lemma dualMatrix_mul {R : Type u} [CommRing R] {n : ℕ}
    (A B U V : Matrix (Fin n) (Fin n) R) :
    dualMatrix A U * dualMatrix B V = dualMatrix (A * B) (A * V + U * B) := by
  ext i j
  · simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.fst_sum]
  · simp [dualMatrix, Matrix.mul_apply, TrivSqZeroExt.snd_sum, Finset.sum_add_distrib,
      mul_comm]

private lemma orbitTangentSet_iff {R : Type u} [CommRing R] {n : ℕ}
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (A V : Matrix (Fin n) (Fin n) R) :
    V ∈ orbitTangentSet G_D A ↔ ∃ X ∈ lieTangentSet G_D, V = X * A := by
  constructor
  · rintro ⟨g, hg, hfst, hmul⟩
    refine ⟨dualSnd (g : Matrix (Fin n) (Fin n) (DualNumber R)), ?_, ?_⟩
    · refine ⟨g, hg, ?_⟩
      have hdecomp := dualMatrix_fst_snd (g : Matrix (Fin n) (Fin n) (DualNumber R))
      rw [hfst] at hdecomp
      exact hdecomp.symm
    · have hdecomp : (g : Matrix (Fin n) (Fin n) (DualNumber R)) =
          dualMatrix 1 (dualSnd (g : Matrix (Fin n) (Fin n) (DualNumber R))) := by
        have h := dualMatrix_fst_snd (g : Matrix (Fin n) (Fin n) (DualNumber R))
        rw [hfst] at h
        exact h.symm
      rw [hdecomp, dualMatrix_mul] at hmul
      simp only [one_mul, mul_zero, zero_add] at hmul
      exact (dualMatrix_inj hmul).2.symm
  · rintro ⟨X, ⟨g, hg, hgeq⟩, rfl⟩
    refine ⟨g, hg, ?_, ?_⟩
    · rw [hgeq, dualFst_dualMatrix]
    · rw [hgeq, dualMatrix_mul]
      simp

private lemma part1 (k : Type u) [Field k]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
    (X Y A : Matrix (Fin n) (Fin n) R) :
    dualMatrix 1 X * dualMatrix 1 (-X) = 1 ∧
    dualMatrix 1 (-X) * dualMatrix 1 X = 1 ∧
    dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) ∧
    dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [dualMatrix_mul]
    simp [dualMatrix_one_zero]
  · rw [dualMatrix_mul]
    simp [dualMatrix_one_zero]
  · rw [dualMatrix_mul]
    simp [add_comm]
  · rw [dualMatrix_mul]
    simp

private lemma part2 (k : Type u) [Field k]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (hG : IsDualFunctorial k G_D) (A : Matrix (Fin n) (Fin n) R) :
    ∃ (L T : Submodule k (Matrix (Fin n) (Fin n) R)),
      (L : Set (Matrix (Fin n) (Fin n) R)) = lieTangentSet G_D ∧
      (T : Set (Matrix (Fin n) (Fin n) R)) = orbitTangentSet G_D A ∧
      ∀ V : Matrix (Fin n) (Fin n) R, V ∈ T ↔ ∃ X ∈ L, V = X * A := by
  let L : Submodule k (Matrix (Fin n) (Fin n) R) :=
    { carrier := lieTangentSet G_D
      zero_mem' := ⟨1, G_D.one_mem, dualMatrix_one_zero.symm⟩
      add_mem' := by
        rintro X Y ⟨g₁, hg₁, h₁⟩ ⟨g₂, hg₂, h₂⟩
        refine ⟨g₁ * g₂, G_D.mul_mem hg₁ hg₂, ?_⟩
        change (g₁ : Matrix (Fin n) (Fin n) (DualNumber R)) *
          (g₂ : Matrix (Fin n) (Fin n) (DualNumber R)) = dualMatrix 1 (X + Y)
        rw [h₁, h₂, dualMatrix_mul]
        simp [add_comm]
      smul_mem' := by
        rintro c X ⟨g, hg, hgeq⟩
        obtain ⟨h, hh, hheq⟩ := hG c g hg
        refine ⟨h, hh, ?_⟩
        rw [hheq, hgeq]
        simp [scaleDual, dualFst_dualMatrix, dualSnd_dualMatrix] }
  let T : Submodule k (Matrix (Fin n) (Fin n) R) :=
    { carrier := orbitTangentSet G_D A
      zero_mem' := by
        rw [orbitTangentSet_iff]
        exact ⟨0, L.zero_mem, by simp⟩
      add_mem' := by
        intro V₁ V₂ h₁ h₂
        rw [orbitTangentSet_iff] at h₁ h₂ ⊢
        rcases h₁ with ⟨X₁, hX₁, rfl⟩
        rcases h₂ with ⟨X₂, hX₂, rfl⟩
        exact ⟨X₁ + X₂, L.add_mem hX₁ hX₂, by rw [add_mul]⟩
      smul_mem' := by
        intro c V hV
        rw [orbitTangentSet_iff] at hV ⊢
        rcases hV with ⟨X, hX, rfl⟩
        exact ⟨c • X, L.smul_mem c hX, by rw [Matrix.smul_mul]⟩ }
  refine ⟨L, T, rfl, rfl, ?_⟩
  intro V
  exact orbitTangentSet_iff G_D A V

private lemma part3 (k : Type u) [Field k]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
    (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
    (A V : Matrix (Fin n) (Fin n) R)
    (hV : V ∈ orbitTangentSet G_D A) (p : ℕ) :
    (∃ X ∈ lieTangentSet G_D, jetMatrix p V = jetMatrix p X * jetMatrix p A) ∧
    (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (p + 1)))).mapMatrix
      (jetMatrix (p + 1) V) = jetMatrix p V := by
  constructor
  · obtain ⟨X, hX, rfl⟩ := (orbitTangentSet_iff G_D A V).mp hV
    exact ⟨X, hX, map_mul (jetMatrix p) X A⟩
  · ext i j
    simp [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply]

private lemma part4 (k : Type u) [Field k]
    (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
    (hn : 0 < n) :
    flatMatrixKernel (R := R) n = {0} ↔
      ∀ r : R, (∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal R ^ (p + 1)) → r = 0 := by
  constructor
  · intro hker r hr
    let M : Matrix (Fin n) (Fin n) R := Matrix.of fun _ _ => r
    have hM : M ∈ flatMatrixKernel (R := R) n := by
      intro p
      ext i j
      simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, M,
        Matrix.of_apply]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hr p)
    rw [hker, Set.mem_singleton_iff] at hM
    have h0 := congrFun (congrFun hM ⟨0, hn⟩) ⟨0, hn⟩
    simpa [M] using h0
  · intro hsep
    ext V
    simp only [Set.mem_singleton_iff, flatMatrixKernel, Set.mem_ofPred_eq]
    constructor
    · intro hV
      ext i j
      apply hsep
      intro p
      have hp := congrFun (congrFun (hV p) i) j
      simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply] at hp
      exact (Ideal.Quotient.eq_zero_iff_mem).mp hp
    · rintro rfl p
      exact map_zero (jetMatrix p)

/-- Non-negative rationals as an additive commutative monoid for constructing a
concrete non-separated local `k`-algebra `k[ℚ_{≥ 0}]_{m₀}`. -/
private structure NNRatMonoid where
  val : ℚ
  nonneg : 0 ≤ val

private lemma NNRatMonoid.ext {a b : NNRatMonoid} (h : a.val = b.val) : a = b := by
  cases a; cases b; simp only at h; subst h; rfl

private instance : DecidableEq NNRatMonoid :=
  fun a b => decidable_of_iff (a.val = b.val) ⟨NNRatMonoid.ext, congrArg NNRatMonoid.val⟩

private instance : AddCommMonoid NNRatMonoid where
  zero := ⟨0, le_refl 0⟩
  add a b := ⟨a.val + b.val, add_nonneg a.nonneg b.nonneg⟩
  add_assoc a b c := NNRatMonoid.ext (add_assoc a.val b.val c.val)
  zero_add a := NNRatMonoid.ext (zero_add a.val)
  add_zero a := NNRatMonoid.ext (add_zero a.val)
  add_comm a b := NNRatMonoid.ext (add_comm a.val b.val)
  nsmul n a := ⟨(n : ℚ) * a.val, mul_nonneg (Nat.cast_nonneg n) a.nonneg⟩
  nsmul_zero a := NNRatMonoid.ext (by
    change ((0 : ℕ) : ℚ) * a.val = 0
    simp)
  nsmul_succ n a := NNRatMonoid.ext (by
    change ((n + 1 : ℕ) : ℚ) * a.val = (n : ℚ) * a.val + a.val
    push_cast
    ring)

private lemma NNRatMonoid.add_eq_zero_iff (a b : NNRatMonoid) :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hv : a.val + b.val = 0 := congrArg NNRatMonoid.val h
    have ha : a.val = 0 := le_antisymm (by linarith [b.nonneg]) a.nonneg
    have hb : b.val = 0 := by linarith
    exact ⟨NNRatMonoid.ext ha, NNRatMonoid.ext hb⟩
  · rintro ⟨rfl, rfl⟩
    exact zero_add 0

private lemma NNRatMonoid.add_right_cancel {a b c : NNRatMonoid} (h : a + c = b + c) : a = b := by
  apply NNRatMonoid.ext
  have hv : a.val + c.val = b.val + c.val := congrArg NNRatMonoid.val h
  linarith

/-- Augmentation homomorphism `k[ℚ_{≥ 0}] →+* k` extracting the constant term. -/
private def augHom (k : Type u) [CommRing k] : AddMonoidAlgebra k NNRatMonoid →+* k where
  toFun f := f.coeff 0
  map_one' := by
    rw [AddMonoidAlgebra.one_def]
    simp
  map_mul' f g := by
    rw [AddMonoidAlgebra.coeff_mul]
    rw [Finsupp.sum_eq_single (0 : NNRatMonoid)]
    · rw [Finsupp.sum_eq_single (0 : NNRatMonoid)]
      · simp
      · intro b _ hb
        simp [hb]
      · intro _
        simp
    · intro a _ ha
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b _
      have hne : a + b ≠ 0 := by
        intro hab
        exact ha ((NNRatMonoid.add_eq_zero_iff a b).mp hab).1
      simp [hne]
    · intro _
      rw [Finsupp.sum]
      apply Finset.sum_eq_zero
      intro b _
      simp
  map_zero' := by simp
  map_add' f g := by simp

private lemma single_pow_nnrat (k : Type u) [CommRing k] (a : NNRatMonoid) (m : ℕ) :
    (AddMonoidAlgebra.single a (1 : k)) ^ m = AddMonoidAlgebra.single (m • a) (1 : k) := by
  induction m with
  | zero =>
    rw [pow_zero, zero_nsmul, AddMonoidAlgebra.one_def]
  | succ m ih =>
    rw [pow_succ, ih, AddMonoidAlgebra.single_mul_single, one_mul, succ_nsmul]

private lemma part5 (k : Type u) [Field k] (n : ℕ) (hn : 0 < n) :
    ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
      (A : Matrix (Fin n) (Fin n) R) (g : (Matrix (Fin n) (Fin n) R)ˣ)
      (V : Matrix (Fin n) (Fin n) R),
      V ∈ orbitTangentSet (⊤ : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) A ∧
      V ≠ 0 ∧
      V ∈ flatMatrixKernel (R := R) n ∧
      (g : Matrix (Fin n) (Fin n) R) * A ≠ A ∧
      ∀ p : ℕ, jetMatrix p ((g : Matrix (Fin n) (Fin n) R) * A) = jetMatrix p A := by
  let A_ring := AddMonoidAlgebra k NNRatMonoid
  let P : Ideal A_ring := RingHom.ker (augHom k)
  have hP : P.IsPrime := RingHom.ker_isPrime (augHom k)
  let R : Type u := Localization.AtPrime P
  let _ : CommRing R := inferInstance
  let _ : IsLocalRing R := inferInstance
  let _ : Algebra k R := RingHom.toAlgebra ((algebraMap A_ring R).comp (algebraMap k A_ring))
  let oneQ : NNRatMonoid := ⟨1, zero_le_one⟩
  let t1 : A_ring := AddMonoidAlgebra.single oneQ (1 : k)
  let x : R := algebraMap A_ring R t1
  have hx_ne : x ≠ 0 := by
    intro hx0
    rw [IsLocalization.map_eq_zero_iff P.primeCompl R] at hx0
    rcases hx0 with ⟨⟨s, hs⟩, hst⟩
    have hcoeff : (s * t1).coeff oneQ = 0 := by simp [hst]
    rw [AddMonoidAlgebra.coeff_mul] at hcoeff
    have hsum : (s.coeff.sum fun m₁ r₁ =>
        t1.coeff.sum fun m₂ r₂ => if m₁ + m₂ = oneQ then r₁ * r₂ else 0) = s.coeff 0 := by
      rw [Finsupp.sum_eq_single (0 : NNRatMonoid)]
      · rw [Finsupp.sum_eq_single oneQ]
        · simp [t1]
        · intro b hb hbn
          exfalso
          have h0 : t1.coeff b = 0 := by simp [t1, AddMonoidAlgebra.coeff_single, hbn]
          exact hb h0
        · intro h0
          exfalso
          have : t1.coeff oneQ = 1 := by simp [t1]
          exact one_ne_zero (this.symm.trans h0)
      · intro a _ ha
        rw [Finsupp.sum]
        apply Finset.sum_eq_zero
        intro b hb
        have hb_eq : b = oneQ := by
          by_contra hbn
          have h0 : t1.coeff b = 0 := by simp [t1, AddMonoidAlgebra.coeff_single, hbn]
          exact Finsupp.mem_support_iff.mp hb h0
        subst hb_eq
        have hsum_ne : a + oneQ ≠ oneQ := by
          intro hadd
          have := NNRatMonoid.add_right_cancel (by simpa using hadd : a + oneQ = 0 + oneQ)
          exact ha this
        simp [hsum_ne]
      · intro hs0
        exfalso
        exact hs hs0
    rw [hsum] at hcoeff
    exact hs hcoeff
  have hx_mem : ∀ p : ℕ, x ∈ IsLocalRing.maximalIdeal R ^ (p + 1) := by
    intro p
    have hp_pos : (0 : ℚ) < (p + 1 : ℚ) := by
      have : (0 : ℚ) ≤ (p : ℚ) := Nat.cast_nonneg p
      linarith
    have hqp_nonneg : (0 : ℚ) ≤ 1 / (p + 1 : ℚ) := div_nonneg zero_le_one (le_of_lt hp_pos)
    let qp : NNRatMonoid := ⟨1 / (p + 1 : ℚ), hqp_nonneg⟩
    let yp : A_ring := AddMonoidAlgebra.single qp (1 : k)
    have hyp_P : yp ∈ P := by
      change (AddMonoidAlgebra.single qp (1 : k)).coeff 0 = 0
      rw [AddMonoidAlgebra.coeff_single]
      have hqp_ne : qp ≠ 0 := by
        intro h0
        have : (1 : ℚ) / (p + 1 : ℚ) = 0 := congrArg NNRatMonoid.val h0
        have hne : (1 : ℚ) / (p + 1 : ℚ) ≠ 0 := div_ne_zero one_ne_zero (ne_of_gt hp_pos)
        exact hne this
      simp [hqp_ne]
    have hyp_m : algebraMap A_ring R yp ∈ IsLocalRing.maximalIdeal R := by
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
      intro hu
      rcases hu with ⟨u, hu⟩
      obtain ⟨⟨a, ⟨s, hs⟩⟩, has⟩ := IsLocalization.surj P.primeCompl (u⁻¹ : Rˣ).val
      have hprod : algebraMap A_ring R (yp * a) = algebraMap A_ring R s := by
        calc algebraMap A_ring R (yp * a)
            = algebraMap A_ring R yp * algebraMap A_ring R a := map_mul _ _ _
          _ = (u : R) * ((u⁻¹ : Rˣ).val * algebraMap A_ring R s) := by rw [hu, ← has]
          _ = ((u : R) * (u⁻¹ : Rˣ).val) * algebraMap A_ring R s := by rw [mul_assoc]
          _ = algebraMap A_ring R s := by simp
      have hzero : algebraMap A_ring R (yp * a - s) = 0 := by
        rw [map_sub, hprod, sub_self]
      rw [IsLocalization.map_eq_zero_iff P.primeCompl R] at hzero
      rcases hzero with ⟨⟨t, ht⟩, hts⟩
      have hts_eq : t * s = t * (yp * a) := by
        have h1 : t * (yp * a) - t * s = 0 := by
          calc t * (yp * a) - t * s = t * (yp * a - s) := by ring
            _ = 0 := hts
        exact (sub_eq_zero.mp h1).symm
      have hmemP : t * s ∈ P := by
        rw [hts_eq]
        exact P.mul_mem_left t (P.mul_mem_right a hyp_P)
      rcases hP.mem_or_mem hmemP with htP | hsP
      · exact ht htP
      · exact hs hsP
    have hpow_qp : (p + 1) • qp = oneQ := by
      apply NNRatMonoid.ext
      change ((p + 1 : ℕ) : ℚ) * (1 / (p + 1 : ℚ)) = 1
      have hne : (p : ℚ) + 1 ≠ 0 := ne_of_gt hp_pos
      push_cast
      rw [mul_one_div_cancel hne]
    have hpow_yp : yp ^ (p + 1) = t1 := by
      rw [single_pow_nnrat, hpow_qp]
    have hx_eq : x = (algebraMap A_ring R yp) ^ (p + 1) := by
      rw [← map_pow, hpow_yp]
    rw [hx_eq]
    exact Ideal.pow_mem_pow hyp_m (p + 1)
  have hx_max : x ∈ IsLocalRing.maximalIdeal R := by
    simpa [pow_one] using hx_mem 0
  have h1x_unit : IsUnit (1 + x) := by
    have hnot : (1 + x) ∉ IsLocalRing.maximalIdeal R := by
      intro hmem
      have := (IsLocalRing.maximalIdeal R).sub_mem hmem hx_max
      simp at this
    exact IsLocalRing.notMem_maximalIdeal.mp hnot
  obtain ⟨u, hu⟩ := h1x_unit
  let A : Matrix (Fin n) (Fin n) R := 1
  let V : Matrix (Fin n) (Fin n) R := x • (1 : Matrix (Fin n) (Fin n) R)
  let gMat : Matrix (Fin n) (Fin n) R := (1 + x) • (1 : Matrix (Fin n) (Fin n) R)
  let gInv : Matrix (Fin n) (Fin n) R := (u⁻¹ : Rˣ).val • (1 : Matrix (Fin n) (Fin n) R)
  let g : (Matrix (Fin n) (Fin n) R)ˣ :=
    { val := gMat
      inv := gInv
      val_inv := by
        simp [gMat, gInv, ← hu, smul_smul]
      inv_val := by
        simp [gMat, gInv, ← hu, smul_smul] }
  refine ⟨R, inferInstance, inferInstance, inferInstance, A, g, V, ?_, ?_, ?_, ?_, ?_⟩
  · rw [orbitTangentSet_iff]
    refine ⟨V, ?_, by simp [A]⟩
    let gV : (Matrix (Fin n) (Fin n) (DualNumber R))ˣ :=
      { val := dualMatrix 1 V
        inv := dualMatrix 1 (-V)
        val_inv := (part1 k R n V 0 0).1
        inv_val := (part1 k R n V 0 0).2.1 }
    exact ⟨gV, trivial, rfl⟩
  · intro hV0
    have h0 := congrFun (congrFun hV0 ⟨0, hn⟩) ⟨0, hn⟩
    simp [V] at h0
    exact hx_ne h0
  · intro p
    ext i j
    simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, Matrix.zero_apply, V,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, mul_one]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr (hx_mem p)
    · simp [Matrix.one_apply_ne hij]
  · intro hgA
    have h0 := congrFun (congrFun hgA ⟨0, hn⟩) ⟨0, hn⟩
    simp [g, gMat, A] at h0
    exact hx_ne h0
  · intro p
    ext i j
    simp only [jetMatrix, RingHom.mapMatrix_apply, Matrix.map_apply, g, gMat, A, mul_one,
      Matrix.smul_apply, smul_eq_mul]
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.one_apply_eq, mul_one, map_add, map_one]
      have hx0 : Ideal.Quotient.mk (IsLocalRing.maximalIdeal R ^ (p + 1)) x = 0 :=
        (Ideal.Quotient.eq_zero_iff_mem).mpr (hx_mem p)
      rw [hx0, add_zero]
    · simp [Matrix.one_apply_ne hij]

private theorem solution :
    ∀ (k : Type u) [Field k] [CharZero k],
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (X Y A : Matrix (Fin n) (Fin n) R),
      dualMatrix 1 X * dualMatrix 1 (-X) = 1 ∧
      dualMatrix 1 (-X) * dualMatrix 1 X = 1 ∧
      dualMatrix 1 X * dualMatrix 1 Y = dualMatrix 1 (X + Y) ∧
      dualMatrix 1 X * dualMatrix A 0 = dualMatrix A (X * A)) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
        (_hG : IsDualFunctorial k G_D) (A : Matrix (Fin n) (Fin n) R),
      ∃ (L T : Submodule k (Matrix (Fin n) (Fin n) R)),
        (L : Set (Matrix (Fin n) (Fin n) R)) = lieTangentSet G_D ∧
        (T : Set (Matrix (Fin n) (Fin n) R)) = orbitTangentSet G_D A ∧
        ∀ V : Matrix (Fin n) (Fin n) R, V ∈ T ↔ ∃ X ∈ L, V = X * A) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ)
        (G_D : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ)
        (A V : Matrix (Fin n) (Fin n) R),
      V ∈ orbitTangentSet G_D A →
        ∀ p : ℕ,
          (∃ X ∈ lieTangentSet G_D, jetMatrix p V = jetMatrix p X * jetMatrix p A) ∧
          (Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ (p + 1)))).mapMatrix
            (jetMatrix (p + 1) V) = jetMatrix p V) ∧
    (∀ (R : Type u) [CommRing R] [IsLocalRing R] [Algebra k R] (n : ℕ),
      0 < n →
        (flatMatrixKernel (R := R) n = {0} ↔
          ∀ r : R, (∀ p : ℕ, r ∈ IsLocalRing.maximalIdeal R ^ (p + 1)) → r = 0)) ∧
    (∀ n : ℕ, 0 < n →
      ∃ (R : Type u) (_ : CommRing R) (_ : IsLocalRing R) (_ : Algebra k R)
        (A : Matrix (Fin n) (Fin n) R) (g : (Matrix (Fin n) (Fin n) R)ˣ)
        (V : Matrix (Fin n) (Fin n) R),
        V ∈ orbitTangentSet (⊤ : Subgroup (Matrix (Fin n) (Fin n) (DualNumber R))ˣ) A ∧
        V ≠ 0 ∧
        V ∈ flatMatrixKernel (R := R) n ∧
        (g : Matrix (Fin n) (Fin n) R) * A ≠ A ∧
        ∀ p : ℕ, jetMatrix p ((g : Matrix (Fin n) (Fin n) R) * A) = jetMatrix p A) :=
  fun k _ _ =>
  ⟨fun R _ _ _ n X Y A => part1 k R n X Y A,
   fun R _ _ _ n G_D hG A => part2 k R n G_D hG A,
   fun R _ _ _ n G_D A V hV p => part3 k R n G_D A V hV p,
   fun R _ _ _ n hn => part4 k R n hn,
   fun n hn => part5 k n hn⟩

end OMA.S_mo_180515

theorem OMA.solution : type_of% @OMA.S_mo_180515.main :=
  OMA.S_mo_180515.solution
