import OMAStatements.S_mo_501818

open OMA.S_mo_501818

private lemma op_sum {R ι : Type*} [AddCommMonoid R] (s : Finset ι) (f : ι → R) :
    MulOpposite.op (∑ i ∈ s, f i) = ∑ i ∈ s, MulOpposite.op (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma sum_smul_vec {A M ι : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    (s : Finset ι) (f : ι → A) (m : M) :
    (∑ i ∈ s, f i) • m = ∑ i ∈ s, f i • m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, add_smul, ih]

private lemma matrix_eq_sum_single {R : Type*} [CommRing R] {n : ℕ}
    (A : Matrix (Fin n) (Fin n) R) :
    A = ∑ p : Fin n, ∑ q : Fin n, Matrix.single p q (A p q) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro q _ hq
      simp [hq]
    · intro h
      exact absurd (Finset.mem_univ j) h
  · intro p _ hp
    rw [Finset.sum_eq_zero]
    intro q _
    simp [hp]
  · intro h
    exact absurd (Finset.mem_univ i) h

private lemma sum_single_diag_eq_one {R : Type*} [CommRing R] {n : ℕ} :
    (∑ k : Fin n, Matrix.single k k (1 : R)) = (1 : Matrix (Fin n) (Fin n) R) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [hk]
    · intro h
      exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij]
    rw [Finset.sum_eq_zero]
    intro k _
    have : ¬ (k = i ∧ k = j) := by
      rintro ⟨rfl, h⟩
      exact hij h
    simp [this]

private lemma single_eq_smul_one_mul {R : Type*} [CommRing R] {n : ℕ}
    (p q : Fin n) (c : R) :
    Matrix.single p q c = (c • (1 : Matrix (Fin n) (Fin n) R)) * Matrix.single p q (1 : R) := by
  ext i j
  simp [Matrix.single_apply]

private lemma single_eq_mul_smul_one {R : Type*} [CommRing R] {n : ℕ}
    (p q : Fin n) (c : R) :
    Matrix.single p q c = Matrix.single p q (1 : R) * (c • (1 : Matrix (Fin n) (Fin n) R)) := by
  ext i j
  simp [Matrix.single_apply]

theorem OMA.solution : type_of% @OMA.S_mo_501818.main := by
  refine ⟨?_, ?_, ?_⟩
  · -- Part 1: Twisted bimodules, Inn(A) ◁ Aut(A), and center action
    intro A _
    have htw : ∀ α β : A ≃+* A, twistedBimoduleIso α β ↔ isInnerAut (α.symm.trans β) := by
      intro α β
      constructor
      · rintro ⟨f, hleft, hright⟩
        let u : A := f 1
        have hfx : ∀ x : A, f x = x * u := by
          intro x
          have h := hleft x 1
          simpa [u] using h
        obtain ⟨v, hv⟩ := f.surjective 1
        have hvu : v * u = 1 := by
          rw [← hfx v, hv]
        have huv : u * v = 1 := by
          apply f.injective
          rw [hfx (u * v), hfx 1, mul_assoc, hvu, mul_one, one_mul]
        let uu : Aˣ := ⟨u, v, huv, hvu⟩
        refine ⟨uu, ?_⟩
        intro a
        have hr := hright 1 (α.symm a)
        simp only [one_mul, RingEquiv.apply_symm_apply, hfx 1] at hr
        change β (α.symm a) = v * a * u
        calc β (α.symm a) = v * (u * β (α.symm a)) := by rw [← mul_assoc, hvu, one_mul]
          _ = v * f (α (α.symm a)) := by rw [← hr]; simp
          _ = v * (a * u) := by rw [RingEquiv.apply_symm_apply, hfx a]
          _ = v * a * u := (mul_assoc v a u).symm
      · rintro ⟨u, hu⟩
        let f : A ≃+ A :=
          { toFun := fun x => x * (u : A)
            invFun := fun y => y * (u⁻¹ : Aˣ)
            left_inv := fun x => by simp [mul_assoc]
            right_inv := fun y => by simp [mul_assoc]
            map_add' := fun x y => add_mul x y (u : A) }
        refine ⟨f, ?_, ?_⟩
        · intro a x
          change (a * x) * (u : A) = a * (x * (u : A))
          exact mul_assoc a x (u : A)
        · intro x b
          change (x * α b) * (u : A) = (x * (u : A)) * β b
          have hb := hu (α b)
          simp only [RingEquiv.trans_apply, RingEquiv.symm_apply_apply] at hb
          rw [hb]
          calc (x * α b) * (u : A)
              = x * (1 * α b * (u : A)) := by simp [mul_assoc]
            _ = x * (((u : A) * (u⁻¹ : Aˣ)) * α b * (u : A)) := by simp
            _ = (x * (u : A)) * ((u⁻¹ : Aˣ) * α b * (u : A)) := by simp only [mul_assoc]
    refine ⟨htw, ?_, ?_, ?_, ?_⟩
    · intro α
      have heq : (RingEquiv.refl A).symm.trans α = α := by
        ext a
        rfl
      have h := htw (RingEquiv.refl A) α
      rwa [heq] at h
    · refine ⟨?_, ?_, ?_, ?_⟩
      · refine ⟨1, ?_⟩
        intro a
        simp
      · rintro α β ⟨u, hu⟩ ⟨v, hv⟩
        refine ⟨u * v, ?_⟩
        intro a
        simp only [RingEquiv.trans_apply, hv, hu, mul_inv_rev, Units.val_mul]
        simp only [mul_assoc]
      · rintro α ⟨u, hu⟩
        refine ⟨u⁻¹, ?_⟩
        intro a
        apply α.injective
        rw [RingEquiv.apply_symm_apply, hu, inv_inv]
        calc a = ((u⁻¹ : Aˣ) * (u : A)) * a * ((u⁻¹ : Aˣ) * (u : A)) := by simp
          _ = (u⁻¹ : Aˣ) * ((u : A) * a * (u⁻¹ : Aˣ)) * (u : A) := by simp only [mul_assoc]
      · rintro α γ ⟨u, hu⟩
        let au : Aˣ := Units.map α.toMonoidHom u
        refine ⟨au, ?_⟩
        intro a
        simp only [RingEquiv.trans_apply, hu, map_mul]
        have h1 : α (u⁻¹ : Aˣ) = (au⁻¹ : Aˣ) := by
          have : (au⁻¹ : Aˣ) = Units.map α.toMonoidHom u⁻¹ := by
            rw [map_inv]
          rw [this]
          rfl
        have h2 : α (u : Aˣ) = (au : Aˣ) := rfl
        rw [h1, h2, RingEquiv.apply_symm_apply]
    · intro α z hz a
      have h := congr_arg α (hz (α.symm a))
      simpa [map_mul] using h
    · rintro γ ⟨u, hu⟩ z hz
      rw [hu z, mul_assoc, hz (u : A), ← mul_assoc, Units.inv_mul, one_mul]
  · -- Part 2: Center of M_n(R) equals scalar matrices
    intro R _ n hn A
    constructor
    · intro hcomm
      let i0 : Fin n := ⟨0, by omega⟩
      refine ⟨A i0 i0, ?_, ?_⟩
      · ext i j
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        by_cases hij : i = j
        · subst hij
          rw [if_pos rfl, mul_one]
          have h := congr_fun (congr_fun (hcomm (Matrix.single i i0 1)) i) i0
          simpa [Matrix.mul_apply, Matrix.single_apply] using h
        · rw [if_neg hij, mul_zero]
          have h := congr_fun (congr_fun (hcomm (Matrix.single j j 1)) i) j
          simpa [Matrix.mul_apply, Matrix.single_apply, Ne.symm hij] using h
      · intro c hc
        have h0 := congr_fun (congr_fun hc i0) i0
        simpa [Matrix.smul_apply, Matrix.one_apply] using h0.symm
    · rintro ⟨c, rfl, _⟩ B
      simp
  · -- Part 3: Exact Morita equivalence for R-central (M_n(R), M_n(R))-bimodules
    intro R M _ _ n _ _ _ hcentral
    have hextract_single :
        ∀ (x : M) (i j p q : Fin n) (c : R),
          Matrix.single p q c • moritaExtract (R := R) x i j =
            MulOpposite.op (Matrix.single p q c) • moritaExtract (R := R) x i j := by
      intro x i j p q c
      simp only [moritaExtract, Finset.smul_sum]
      have hL :
          (∑ k : Fin n,
            Matrix.single p q c • (Matrix.single k i (1 : R) •
              (MulOpposite.op (Matrix.single j k (1 : R)) • x))) =
          Matrix.single p i c • (MulOpposite.op (Matrix.single j q (1 : R)) • x) := by
        rw [Finset.sum_eq_single q]
        · rw [smul_smul, Matrix.single_mul_single_same, mul_one]
        · intro k _ hk
          rw [smul_smul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hk) _, zero_smul]
        · intro h
          exact absurd (Finset.mem_univ q) h
      have hR :
          (∑ k : Fin n,
            MulOpposite.op (Matrix.single p q c) • (Matrix.single k i (1 : R) •
              (MulOpposite.op (Matrix.single j k (1 : R)) • x))) =
          Matrix.single p i (1 : R) • (MulOpposite.op (Matrix.single j q c) • x) := by
        rw [Finset.sum_eq_single p]
        · rw [← smul_comm (Matrix.single p i (1 : R)), smul_smul, ← MulOpposite.op_mul,
            Matrix.single_mul_single_same, one_mul]
        · intro k _ hk
          rw [← smul_comm (Matrix.single k i (1 : R)), smul_smul, ← MulOpposite.op_mul,
            Matrix.single_mul_single_of_ne _ _ _ _ hk _, MulOpposite.op_zero, zero_smul, smul_zero]
        · intro h
          exact absurd (Finset.mem_univ p) h
      rw [hL, hR]
      rw [single_eq_smul_one_mul p i c, single_eq_mul_smul_one j q c]
      rw [mul_smul, hcentral c, MulOpposite.op_mul, mul_smul, ← smul_comm]
    have hcent_extract :
        ∀ (x : M) (i j : Fin n) (A : Matrix (Fin n) (Fin n) R),
          A • moritaExtract (R := R) x i j =
            MulOpposite.op A • moritaExtract (R := R) x i j := by
      intro x i j A
      conv_lhs => rw [matrix_eq_sum_single A]
      conv_rhs => rw [matrix_eq_sum_single A]
      simp only [sum_smul_vec, op_sum]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
      exact hextract_single x i j p q (A p q)
    refine ⟨hcent_extract, ?_, ?_⟩
    · -- Roundtrip 1: moritaBuild (moritaExtract x) = x
      intro x
      simp only [moritaBuild, moritaExtract, Finset.smul_sum]
      have hinner : ∀ i j : Fin n,
          (∑ k : Fin n,
            Matrix.single i j (1 : R) • (Matrix.single k i (1 : R) •
              (MulOpposite.op (Matrix.single j k (1 : R)) • x))) =
          Matrix.single i i (1 : R) • (MulOpposite.op (Matrix.single j j (1 : R)) • x) := by
        intro i j
        rw [Finset.sum_eq_single j]
        · rw [smul_smul, Matrix.single_mul_single_same, mul_one]
        · intro k _ hk
          rw [smul_smul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hk) _, zero_smul]
        · intro h
          exact absurd (Finset.mem_univ j) h
      simp_rw [hinner, ← Finset.smul_sum, ← sum_smul_vec, ← op_sum, sum_single_diag_eq_one,
        MulOpposite.op_one, one_smul]
    · -- Roundtrip 2 and bimodule equivariance for centralizer-valued matrices Y
      intro Y hY
      refine ⟨?_, ?_, ?_⟩
      · ext p q
        simp only [moritaExtract, moritaBuild, Finset.smul_sum]
        have hstep : ∀ k : Fin n,
            (∑ i : Fin n, ∑ j : Fin n,
              Matrix.single k p (1 : R) • (MulOpposite.op (Matrix.single q k (1 : R)) •
                (Matrix.single i j (1 : R) • Y i j))) =
            Matrix.single k k (1 : R) • Y p q := by
          intro k
          rw [Finset.sum_eq_single p]
          · rw [Finset.sum_eq_single q]
            · rw [← smul_comm (Matrix.single p q (1 : R)), ← hY p q (Matrix.single q k (1 : R)),
                smul_smul, smul_smul, Matrix.single_mul_single_same,
                Matrix.single_mul_single_same, mul_one, mul_one]
            · intro j _ hne
              rw [← smul_comm (Matrix.single p j (1 : R)), ← hY p j (Matrix.single q k (1 : R)),
                smul_smul, Matrix.single_mul_single_same, smul_smul,
                Matrix.single_mul_single_of_ne _ _ _ _ hne _, zero_smul]
            · intro h
              exact absurd (Finset.mem_univ q) h
          · intro i _ hne
            rw [Finset.sum_eq_zero]
            intro j _
            rw [← smul_comm (Matrix.single i j (1 : R)), ← hY i j (Matrix.single q k (1 : R)),
              smul_smul, smul_smul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hne) _,
              zero_mul, zero_smul]
          · intro h
            exact absurd (Finset.mem_univ p) h
        simp_rw [hstep, ← sum_smul_vec, sum_single_diag_eq_one, one_smul]
      · -- Left A-linearity of moritaBuild
        intro A
        conv_lhs => rw [matrix_eq_sum_single A]
        simp only [moritaBuild, sum_smul_vec, Finset.smul_sum]
        have hL : ∀ i j p : Fin n,
            (∑ q : Fin n,
              Matrix.single p q (A p q) • (Matrix.single i j (1 : R) • Y i j)) =
            Matrix.single p j (1 : R) •
              ((A p i • (1 : Matrix (Fin n) (Fin n) R)) • Y i j) := by
          intro i j p
          rw [Finset.sum_eq_single i]
          · rw [smul_smul, Matrix.single_mul_single_same, mul_one,
              single_eq_mul_smul_one p j (A p i), mul_smul]
          · intro q _ hne
            rw [smul_smul, Matrix.single_mul_single_of_ne _ _ _ _ hne _, zero_smul]
          · intro h
            exact absurd (Finset.mem_univ i) h
        have hL' :
            (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              Matrix.single p q (A p q) • (Matrix.single i j (1 : R) • Y i j)) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n,
              Matrix.single p j (1 : R) •
                ((A p i • (1 : Matrix (Fin n) (Fin n) R)) • Y i j) :=
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ =>
              Finset.sum_congr rfl fun p _ => hL i j p
        rw [hL']
        conv_lhs =>
          arg 2
          ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.sum_comm]
      · -- Right A-linearity of moritaBuild
        intro A
        conv_lhs => rw [matrix_eq_sum_single A]
        simp only [moritaBuild, op_sum, sum_smul_vec, Finset.smul_sum]
        have hR : ∀ i j : Fin n,
            (∑ p : Fin n, ∑ q : Fin n,
              MulOpposite.op (Matrix.single p q (A p q)) • (Matrix.single i j (1 : R) • Y i j)) =
            ∑ q : Fin n,
              Matrix.single i q (1 : R) •
                ((A j q • (1 : Matrix (Fin n) (Fin n) R)) • Y i j) := by
          intro i j
          rw [Finset.sum_eq_single j]
          · refine Finset.sum_congr rfl fun q _ => ?_
            rw [← smul_comm (Matrix.single i j (1 : R)), ← hY i j (Matrix.single j q (A j q)),
              smul_smul, Matrix.single_mul_single_same, one_mul,
              single_eq_mul_smul_one i q (A j q), mul_smul]
          · intro p _ hne
            rw [Finset.sum_eq_zero]
            intro q _
            rw [← smul_comm (Matrix.single i j (1 : R)), ← hY i j (Matrix.single p q (A p q)),
              smul_smul, Matrix.single_mul_single_of_ne _ _ _ _ (Ne.symm hne) _, zero_smul]
          · intro h
            exact absurd (Finset.mem_univ j) h
        have hR' :
            (∑ i : Fin n, ∑ j : Fin n, ∑ p : Fin n, ∑ q : Fin n,
              MulOpposite.op (Matrix.single p q (A p q)) • (Matrix.single i j (1 : R) • Y i j)) =
            ∑ i : Fin n, ∑ j : Fin n, ∑ q : Fin n,
              Matrix.single i q (1 : R) •
                ((A j q • (1 : Matrix (Fin n) (Fin n) R)) • Y i j) :=
          Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun j _ => hR i j
        rw [hR']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]
