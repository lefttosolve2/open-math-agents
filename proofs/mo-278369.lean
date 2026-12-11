import OMAStatements.S_mo_278369

namespace OMA.P_mo_278369

open OMA.S_mo_278369

/-! ### Section 1: Discrete valuation and valuation ring arithmetic -/

private lemma v_one {F : Type*} [Field F] (D : DiscreteValField F) : D.v 1 = 0 := by
  have h := D.v_mul 1 1 one_ne_zero one_ne_zero
  rw [mul_one] at h
  omega

private lemma v_inv {F : Type*} [Field F] (D : DiscreteValField F) {x : F} (hx : x ≠ 0) :
    D.v x⁻¹ = -D.v x := by
  have h := D.v_mul x x⁻¹ hx (inv_ne_zero hx)
  rw [mul_inv_cancel₀ hx, v_one] at h
  omega

private lemma v_div {F : Type*} [Field F] (D : DiscreteValField F) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) : D.v (x / y) = D.v x - D.v y := by
  rw [div_eq_mul_inv, D.v_mul x y⁻¹ hx (inv_ne_zero hy), v_inv D hy]
  omega

private lemma v_pow {F : Type*} [Field F] (D : DiscreteValField F) {x : F} (hx : x ≠ 0) :
    ∀ k : ℕ, D.v (x ^ k) = (k : ℤ) * D.v x := by
  intro k
  induction k with
  | zero => simp [v_one]
  | succ k ih =>
    rw [pow_succ, D.v_mul (x ^ k) x (pow_ne_zero k hx) hx, ih]
    push_cast
    ring

private lemma v_t_pow {F : Type*} [Field F] (D : DiscreteValField F) (k : ℕ) :
    D.v (D.t ^ k) = (k : ℤ) := by
  rw [v_pow D D.t_ne_zero k, D.v_t, mul_one]

private lemma v_add_eq_min_of_ne {F : Type*} [Field F] (D : DiscreteValField F) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : D.v x ≠ D.v y) :
    x + y ≠ 0 ∧ D.v (x + y) = min (D.v x) (D.v y) := by
  have hsum : x + y ≠ 0 := by
    intro h0
    have hxy : x = -y := eq_neg_of_add_eq_zero_left h0
    rw [hxy, D.v_neg y hy] at hne
    exact hne rfl
  refine ⟨hsum, ?_⟩
  have hge : min (D.v x) (D.v y) ≤ D.v (x + y) := D.v_add_ge x y hx hy hsum
  have hle : D.v (x + y) ≤ min (D.v x) (D.v y) := by
    by_cases hlt : D.v x < D.v y
    · have h1 : min (D.v (x + y)) (D.v (-y)) ≤ D.v ((x + y) + (-y)) :=
        D.v_add_ge (x + y) (-y) hsum (neg_ne_zero.mpr hy) (by simpa using hx)
      rw [D.v_neg y hy, add_neg_cancel_right] at h1
      omega
    · have h1 : min (D.v (x + y)) (D.v (-x)) ≤ D.v ((x + y) + (-x)) :=
        D.v_add_ge (x + y) (-x) hsum (neg_ne_zero.mpr hx) (by simpa [add_comm] using hy)
      have hxy : (x + y) + (-x) = y := by ring
      rw [D.v_neg x hx, hxy] at h1
      omega
  omega

private lemma v_sub_eq_min_of_ne {F : Type*} [Field F] (D : DiscreteValField F) {x y : F}
    (hx : x ≠ 0) (hy : y ≠ 0) (hne : D.v x ≠ D.v y) :
    x - y ≠ 0 ∧ D.v (x - y) = min (D.v x) (D.v y) := by
  rw [sub_eq_add_neg]
  have hne' : D.v x ≠ D.v (-y) := by rwa [D.v_neg y hy]
  have h := v_add_eq_min_of_ne D hx (neg_ne_zero.mpr hy) hne'
  rwa [D.v_neg y hy] at h

private lemma isInt_zero {F : Type*} [Field F] (D : DiscreteValField F) : isInt D 0 :=
  Or.inl rfl

private lemma isInt_one {F : Type*} [Field F] (D : DiscreteValField F) : isInt D 1 :=
  Or.inr (by rw [v_one])

private lemma isInt_neg {F : Type*} [Field F] (D : DiscreteValField F) {x : F}
    (hx : isInt D x) : isInt D (-x) := by
  rcases hx with rfl | hv
  · simp [isInt]
  · by_cases h0 : x = 0
    · subst h0; simp [isInt]
    · exact Or.inr (by rw [D.v_neg x h0]; exact hv)

private lemma isInt_add {F : Type*} [Field F] (D : DiscreteValField F) {x y : F}
    (hx : isInt D x) (hy : isInt D y) : isInt D (x + y) := by
  by_cases h0 : x + y = 0
  · exact Or.inl h0
  · by_cases hx0 : x = 0
    · subst hx0; simpa using hy
    · by_cases hy0 : y = 0
      · subst hy0; simpa using hx
      · rcases hx with rfl | hvx
        · exact False.elim (hx0 rfl)
        · rcases hy with rfl | hvy
          · exact False.elim (hy0 rfl)
          · exact Or.inr (le_trans (le_min hvx hvy) (D.v_add_ge x y hx0 hy0 h0))

private lemma isInt_sub {F : Type*} [Field F] (D : DiscreteValField F) {x y : F}
    (hx : isInt D x) (hy : isInt D y) : isInt D (x - y) := by
  rw [sub_eq_add_neg]
  exact isInt_add D hx (isInt_neg D hy)

private lemma isInt_mul {F : Type*} [Field F] (D : DiscreteValField F) {x y : F}
    (hx : isInt D x) (hy : isInt D y) : isInt D (x * y) := by
  by_cases hx0 : x = 0
  · subst hx0; simp [isInt]
  · by_cases hy0 : y = 0
    · subst hy0; simp [isInt]
    · rcases hx with rfl | hvx
      · exact False.elim (hx0 rfl)
      · rcases hy with rfl | hvy
        · exact False.elim (hy0 rfl)
        · exact Or.inr (by rw [D.v_mul x y hx0 hy0]; omega)

private lemma isInt_t_pow {F : Type*} [Field F] (D : DiscreteValField F) (k : ℕ) :
    isInt D (D.t ^ k) :=
  Or.inr (by rw [v_t_pow]; omega)

private lemma isInt_sum {F : Type*} [Field F] (D : DiscreteValField F)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, isInt D (f i)) : isInt D (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isInt_zero D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isInt_add D (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma isInt_prod {F : Type*} [Field F] (D : DiscreteValField F)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, isInt D (f i)) : isInt D (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using isInt_one D
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact isInt_mul D (hf a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)))

private lemma v_prod {F : Type*} [Field F] (D : DiscreteValField F)
    {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → F)
    (hf : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i) ≠ 0 ∧ D.v (∏ i ∈ s, f i) = ∑ i ∈ s, D.v (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    simp [v_one]
  | @insert a s ha ih =>
    have ha0 : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hrest := ih (fun i hi => hf i (Finset.mem_insert_of_mem hi))
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    refine ⟨mul_ne_zero ha0 hrest.1, ?_⟩
    rw [D.v_mul (f a) (∏ i ∈ s, f i) ha0 hrest.1, hrest.2]

private lemma isInt_det {F : Type*} [Field F] (D : DiscreteValField F) {r : ℕ}
    {U : Matrix (Fin r) (Fin r) F} (hU : isIntMat D U) : isInt D U.det := by
  rw [Matrix.det_apply]
  refine isInt_sum D Finset.univ _ (fun σ _ => ?_)
  have hp : isInt D (∏ i : Fin r, U (σ i) i) :=
    isInt_prod D Finset.univ _ (fun i _ => hU (σ i) i)
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1
  · rw [h1, one_smul]; exact hp
  · rw [h1, Units.neg_smul, one_smul]; exact isInt_neg D hp

/-! ### Section 2: Proof of Part 1 (General rank-r Gram-determinant valuation formula) -/

private lemma gl_det_val_zero {F : Type*} [Field F] (D : DiscreteValField F) {r : ℕ}
    {U Uinv : Matrix (Fin r) (Fin r) F}
    (hU : isIntMat D U) (hUinv : isIntMat D Uinv) (hmul : U * Uinv = 1) :
    U.det ≠ 0 ∧ D.v U.det = 0 := by
  have hdet : U.det * Uinv.det = 1 := by
    have h := congrArg Matrix.det hmul
    rwa [Matrix.det_mul, Matrix.det_one] at h
  have hU0 : U.det ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hdet
    exact zero_ne_one hdet
  have hUinv0 : Uinv.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have h1 : 0 ≤ D.v U.det := (isInt_det D hU).resolve_left hU0
  have h2 : 0 ≤ D.v Uinv.det := (isInt_det D hUinv).resolve_left hUinv0
  have hsum : D.v U.det + D.v Uinv.det = 0 := by
    rw [← D.v_mul U.det Uinv.det hU0 hUinv0, hdet, v_one]
  exact ⟨hU0, by omega⟩

private lemma part1_proof : Part1 := by
  intro F _ D r GM hGM
  have hgram : ∀ A : Matrix (Fin r) (Fin r) F, A.det ≠ 0 →
      (A.transpose * GM * A).det = A.det ^ 2 * GM.det ∧
      (A.transpose * GM * A).det ≠ 0 ∧
      D.v (A.transpose * GM * A).det - D.v GM.det = 2 * D.v A.det := by
    intro A hA
    have hdet : (A.transpose * GM * A).det = A.det ^ 2 * GM.det := by
      rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
      ring
    have hne : (A.transpose * GM * A).det ≠ 0 := by
      rw [hdet]
      exact mul_ne_zero (pow_ne_zero 2 hA) hGM
    refine ⟨hdet, hne, ?_⟩
    rw [hdet, D.v_mul (A.det ^ 2) GM.det (pow_ne_zero 2 hA) hGM, v_pow D hA 2]
    push_cast
    omega
  refine ⟨hgram, ?_, ?_, ?_⟩
  · intro U Uinv hU hUinv hmul
    rcases gl_det_val_zero D hU hUinv hmul with ⟨hU0, hvU⟩
    rcases hgram U hU0 with ⟨_, _, hdiff⟩
    refine ⟨hU0, hvU, ?_⟩
    rw [hvU] at hdiff
    omega
  · intro A U Uinv V Vinv a hU hUinv hUmul hV hVinv hVmul hAeq
    rcases gl_det_val_zero D hU hUinv hUmul with ⟨hU0, hvU⟩
    rcases gl_det_val_zero D hV hVinv hVmul with ⟨hV0, hvV⟩
    have hdiag : (Matrix.diagonal (fun i : Fin r => D.t ^ a i)).det =
        ∏ i : Fin r, D.t ^ a i := Matrix.det_diagonal
    have hprod := v_prod D Finset.univ (fun i : Fin r => D.t ^ a i)
      (fun i _ => pow_ne_zero (a i) D.t_ne_zero)
    have hAdet : A.det = U.det * (∏ i : Fin r, D.t ^ a i) * V.det := by
      rw [hAeq, Matrix.det_mul, Matrix.det_mul, hdiag]
    have hA0 : A.det ≠ 0 := by
      rw [hAdet]
      exact mul_ne_zero (mul_ne_zero hU0 hprod.1) hV0
    have hvA : D.v A.det = ∑ i : Fin r, (a i : ℤ) := by
      rw [hAdet, D.v_mul (U.det * ∏ i : Fin r, D.t ^ a i) V.det
            (mul_ne_zero hU0 hprod.1) hV0,
          D.v_mul U.det (∏ i : Fin r, D.t ^ a i) hU0 hprod.1,
          hvU, hvV, hprod.2]
      have hsum : (∑ i : Fin r, D.v (D.t ^ a i)) = ∑ i : Fin r, (a i : ℤ) :=
        Finset.sum_congr rfl (fun i _ => v_t_pow D (a i))
      rw [hsum]
      omega
    rcases hgram A hA0 with ⟨_, _, hdiff⟩
    refine ⟨hA0, ?_⟩
    rw [hdiff, hvA]
  · intro A B _ _
    ring

/-! ### Section 3: Proof of Part 2 (Explicit SL_2(F) affine Springer fiber calculations) -/

private lemma part2_proof : Part2 := by
  intro F _ D h2ne hv2
  have h8ne : (8 : F) ≠ 0 := by
    have h8 : (8 : F) = 2 * 2 * 2 := by ring
    rw [h8]
    exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
  have hv8 : D.v 8 = 0 := by
    have h8 : (8 : F) = 2 * 2 * 2 := by ring
    rw [h8, D.v_mul (2 * 2) 2 (mul_ne_zero h2ne h2ne) h2ne,
      D.v_mul 2 2 h2ne h2ne, hv2]
    omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 2a: Lie algebra centralizer z(N_d), integral lattice M, intersection L, Killing form
    intro d _
    dsimp only
    set m := d / 2
    set N := regElem D d
    set eM := smul2 (D.t ^ m)⁻¹ N
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro X
      constructor
      · rintro ⟨htr, hcomm⟩
        have hda : X.d = -X.a := by
          unfold tr2 at htr
          exact eq_neg_of_add_eq_zero_right htr
        have hb : X.b = X.c * D.t ^ d := by
          have h1 := congrArg Mat2.a hcomm
          simp [mul2, N, regElem] at h1
          rw [mul_comm] at h1
          exact h1
        have ha : X.a = 0 := by
          have h2 := congrArg Mat2.b hcomm
          simp [mul2, N, regElem, hda] at h2
          have hmul : 2 * X.a * D.t ^ d = 0 := by
            calc
              2 * X.a * D.t ^ d = X.a * D.t ^ d - (-(X.a * D.t ^ d)) := by ring
              _ = X.a * D.t ^ d - (-(X.a) * D.t ^ d) := by ring
              _ = 0 := by rw [h2]; ring
          have h2t : 2 * D.t ^ d ≠ 0 := mul_ne_zero h2ne (pow_ne_zero d D.t_ne_zero)
          have hmul' : X.a * (2 * D.t ^ d) = 0 := by
            calc
              X.a * (2 * D.t ^ d) = 2 * X.a * D.t ^ d := by ring
              _ = 0 := hmul
          exact (mul_eq_zero.mp hmul').resolve_right h2t
        refine ⟨X.c, ?_⟩
        cases X with
        | mk xa xb xc xd =>
          simp only at ha hb hda
          subst ha
          simp only [neg_zero] at hda
          subst hda
          subst hb
          simp [smul2, N, regElem]
      · rintro ⟨c, rfl⟩
        constructor
        · simp [tr2, smul2, N, regElem]
        · simp [mul2, smul2, N, regElem]
          ring
    · intro c
      have hdet : -det2 (smul2 c N) = c ^ 2 * D.t ^ d := by
        simp [det2, smul2, N, regElem]
        ring
      rw [hdet]
      by_cases hc : c = 0
      · subst hc
        simp [isInt]
      · have hne : c ^ 2 * D.t ^ d ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hc) (pow_ne_zero d D.t_ne_zero)
        have hv : D.v (c ^ 2 * D.t ^ d) = 2 * D.v c + (d : ℤ) := by
          rw [D.v_mul (c ^ 2) (D.t ^ d) (pow_ne_zero 2 hc) (pow_ne_zero d D.t_ne_zero),
            v_pow D hc 2, v_t_pow D d]
          push_cast
          ring
        constructor
        · intro hint
          have h0 : 0 ≤ D.v (c ^ 2 * D.t ^ d) := hint.resolve_left hne
          rw [hv] at h0
          exact Or.inr (by omega)
        · intro hcond
          have hge : -(m : ℤ) ≤ D.v c := hcond.resolve_left hc
          exact Or.inr (by rw [hv]; omega)
    · intro c
      constructor
      · rintro ⟨_, _, hc, _⟩
        simpa [smul2, N, regElem] using hc
      · intro hc
        refine ⟨?_, ?_, ?_, ?_⟩
        · simpa [smul2, N, regElem] using isInt_zero D
        · simpa [smul2, N, regElem] using isInt_mul D hc (isInt_t_pow D d)
        · simpa [smul2, N, regElem] using hc
        · simpa [smul2, N, regElem] using isInt_zero D
    · have hkN : sl2Killing N N = 8 * D.t ^ d := by
        simp [sl2Killing, tr2, mul2, N, regElem]
        ring
      have hkeM : sl2Killing eM eM = (D.t ^ m)⁻¹ ^ 2 * (8 * D.t ^ d) := by
        simp [sl2Killing, tr2, mul2, eM, smul2, N, regElem]
        ring
      have hkN0 : sl2Killing N N ≠ 0 := by
        rw [hkN]
        exact mul_ne_zero h8ne (pow_ne_zero d D.t_ne_zero)
      have htm0 : (D.t ^ m)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero m D.t_ne_zero)
      have hkeM0 : sl2Killing eM eM ≠ 0 := by
        rw [hkeM]
        exact mul_ne_zero (pow_ne_zero 2 htm0) (mul_ne_zero h8ne (pow_ne_zero d D.t_ne_zero))
      have hvkN : D.v (sl2Killing N N) = (d : ℤ) := by
        rw [hkN, D.v_mul 8 (D.t ^ d) h8ne (pow_ne_zero d D.t_ne_zero), hv8, v_t_pow, zero_add]
      have hvkeM : D.v (sl2Killing eM eM) = (d : ℤ) - 2 * (m : ℤ) := by
        rw [hkeM,
          D.v_mul ((D.t ^ m)⁻¹ ^ 2) (8 * D.t ^ d) (pow_ne_zero 2 htm0)
            (mul_ne_zero h8ne (pow_ne_zero d D.t_ne_zero)),
          v_pow D htm0 2, v_inv D (pow_ne_zero m D.t_ne_zero), v_t_pow D m,
          D.v_mul 8 (D.t ^ d) h8ne (pow_ne_zero d D.t_ne_zero), hv8, v_t_pow D d]
        push_cast
        ring
      refine ⟨hkN0, hkeM0, hvkN, hvkeM, ?_⟩
      rw [hvkN, hvkeM]
      ring
  · -- Part 2b(1): Group centralizer Z(N_d) in SL_2(F)
    intro d g _
    constructor
    · rintro ⟨hdet, hcomm⟩
      have hb : g.b = g.c * D.t ^ d := by
        have h1 := congrArg Mat2.a hcomm
        simp [mul2, regElem] at h1
        rw [mul_comm] at h1
        exact h1
      have ha : g.a = g.d := by
        have h2 := congrArg Mat2.c hcomm
        simp [mul2, regElem] at h2
        exact h2.symm
      refine ⟨g.a, g.c, ?_, ?_⟩
      · cases g with
        | mk ga gb gc gd =>
          simp only at ha hb
          subst ha; subst hb; rfl
      · unfold det2 at hdet
        rw [← ha, hb] at hdet
        calc
          g.a ^ 2 - g.c ^ 2 * D.t ^ d = g.a * g.a - g.c * D.t ^ d * g.c := by ring
          _ = 1 := hdet
    · rintro ⟨x, z, rfl, heq⟩
      constructor
      · unfold det2
        calc
          x * x - z * D.t ^ d * z = x ^ 2 - z ^ 2 * D.t ^ d := by ring
          _ = 1 := heq
      · simp [mul2, regElem]
        constructor <;> ring
  · -- Part 2b(2): Elliptic case d = 2m + 1
    intro m x z heq
    have hx_and_z : x ≠ 0 ∧ D.v x = 0 ∧ (z = 0 ∨ -(m : ℤ) ≤ D.v z) := by
      by_cases hz : z = 0
      · subst hz
        simp only [zero_pow (by decide : 2 ≠ 0), zero_mul, sub_zero] at heq
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide : 2 ≠ 0)] at heq
          exact zero_ne_one heq
        have hvx : D.v x = 0 := by
          have hv := congrArg D.v heq
          rw [v_pow D hx0 2, v_one] at hv
          push_cast at hv
          omega
        exact ⟨hx0, hvx, Or.inl rfl⟩
      · have hzt0 : z ^ 2 * D.t ^ (2 * m + 1) ≠ 0 :=
          mul_ne_zero (pow_ne_zero 2 hz) (pow_ne_zero (2 * m + 1) D.t_ne_zero)
        have hvzt : D.v (z ^ 2 * D.t ^ (2 * m + 1)) = 2 * D.v z + (2 * (m : ℤ) + 1) := by
          rw [D.v_mul (z ^ 2) (D.t ^ (2 * m + 1)) (pow_ne_zero 2 hz)
                (pow_ne_zero (2 * m + 1) D.t_ne_zero),
              v_pow D hz 2, v_t_pow D (2 * m + 1)]
          push_cast
          ring
        have hx0 : x ≠ 0 := by
          intro h0
          rw [h0, zero_pow (by decide : 2 ≠ 0), zero_sub] at heq
          have hv := congrArg D.v heq
          rw [D.v_neg _ hzt0, hvzt, v_one] at hv
          omega
        have hvx2 : D.v (x ^ 2) = 2 * D.v x := by
          rw [v_pow D hx0 2]
          push_cast
          ring
        have hne : D.v (x ^ 2) ≠ D.v (z ^ 2 * D.t ^ (2 * m + 1)) := by
          rw [hvx2, hvzt]
          omega
        have hmin := (v_sub_eq_min_of_ne D (pow_ne_zero 2 hx0) hzt0 hne).2
        rw [heq, v_one, hvx2, hvzt] at hmin
        have hvx : D.v x = 0 := by omega
        have hvz : -(m : ℤ) ≤ D.v z := by omega
        exact ⟨hx0, hvx, Or.inr hvz⟩
    rcases hx_and_z with ⟨hx0, hvx, hvz⟩
    refine ⟨hx0, hvx, hvz, ?_⟩
    constructor
    · rintro ⟨_, _, hzint, _⟩
      exact hzint
    · intro hzint
      have hxint : isInt D x := Or.inr (by omega)
      exact ⟨hxint, isInt_mul D hzint (isInt_t_pow D (2 * m + 1)), hzint, hxint⟩
  · -- Part 2b(3): Split case d = 2m
    intro m x z heq
    dsimp only
    set lam : F := x + z * D.t ^ m
    have hprod : lam * (x - z * D.t ^ m) = 1 := by
      calc
        (x + z * D.t ^ m) * (x - z * D.t ^ m) = x ^ 2 - z ^ 2 * (D.t ^ m) ^ 2 := by ring
        _ = x ^ 2 - z ^ 2 * D.t ^ (2 * m) := by
              rw [← pow_mul, mul_comm m 2]
        _ = 1 := heq
    have hlam0 : lam ≠ 0 := by
      intro h0
      rw [h0, zero_mul] at hprod
      exact zero_ne_one hprod
    have hinv : x - z * D.t ^ m = lam⁻¹ := by
      calc
        x - z * D.t ^ m = lam⁻¹ * (lam * (x - z * D.t ^ m)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hlam0, one_mul]
        _ = lam⁻¹ := by rw [hprod, mul_one]
    have hx_eq : x = (lam + lam⁻¹) / 2 := by
      rw [← hinv]
      have h2x : 2 * x = (lam + (x - z * D.t ^ m)) := by
        simp only [lam]
        ring
      calc
        x = (2 * x) / 2 := by rw [mul_div_cancel_left₀ x h2ne]
        _ = (lam + (x - z * D.t ^ m)) / 2 := by rw [h2x]
    have hzt_eq : z * D.t ^ m = (lam - lam⁻¹) / 2 := by
      rw [← hinv]
      have h2z : 2 * (z * D.t ^ m) = lam - (x - z * D.t ^ m) := by
        simp only [lam]
        ring
      calc
        z * D.t ^ m = (2 * (z * D.t ^ m)) / 2 := by rw [mul_div_cancel_left₀ _ h2ne]
        _ = (lam - (x - z * D.t ^ m)) / 2 := by rw [h2z]
    have hz_eq : z = (lam - lam⁻¹) / (2 * D.t ^ m) := by
      have htm0 : D.t ^ m ≠ 0 := pow_ne_zero m D.t_ne_zero
      calc
        z = (z * D.t ^ m) / D.t ^ m := by rw [mul_div_cancel_right₀ z htm0]
        _ = ((lam - lam⁻¹) / 2) / D.t ^ m := by rw [hzt_eq]
        _ = (lam - lam⁻¹) / (2 * D.t ^ m) := by rw [div_div]
    refine ⟨hlam0, hinv, hx_eq, hzt_eq, ?_⟩
    constructor
    · rintro ⟨hxint, _, hzint, _⟩
      have hlam_int : isInt D lam := isInt_add D hxint (isInt_mul D hzint (isInt_t_pow D m))
      have hlaminv_int : isInt D lam⁻¹ := by
        rw [← hinv]
        exact isInt_sub D hxint (isInt_mul D hzint (isInt_t_pow D m))
      have h1 : 0 ≤ D.v lam := hlam_int.resolve_left hlam0
      have h2 : 0 ≤ D.v lam⁻¹ := hlaminv_int.resolve_left (inv_ne_zero hlam0)
      rw [v_inv D hlam0] at h2
      refine ⟨by omega, ?_⟩
      rwa [← hz_eq]
    · rintro ⟨hvlam, hfrac⟩
      have hzint : isInt D z := by rwa [hz_eq]
      have hlam_int : isInt D lam := Or.inr (by omega)
      have hlaminv_int : isInt D lam⁻¹ := Or.inr (by rw [v_inv D hlam0]; omega)
      have hsum_int : isInt D (lam + lam⁻¹) := isInt_add D hlam_int hlaminv_int
      have hxint : isInt D x := by
        rw [hx_eq]
        rcases hsum_int with h0 | hvsum
        · exact Or.inl (by rw [h0, zero_div])
        · by_cases hnum : lam + lam⁻¹ = 0
          · exact Or.inl (by rw [hnum, zero_div])
          · exact Or.inr (by rw [v_div D hnum h2ne, hv2]; omega)
      exact ⟨hxint, isInt_mul D hzint (isInt_t_pow D (2 * m)), hzint, hxint⟩

end OMA.P_mo_278369

theorem OMA.solution : type_of% @OMA.S_mo_278369.main :=
  ⟨OMA.P_mo_278369.part1_proof, OMA.P_mo_278369.part2_proof⟩
