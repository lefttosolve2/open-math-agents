import OMAStatements.S_mo_303323

/-!
# Proof of MO 303323: Symmetry group of the totally nonnegative Grassmannian `Gr_{tnn}(k, n)`

We prove `OMA.S_mo_303323.main`, establishing for all `1 ≤ k < n`:
* When `k = 1` or `k = n - 1`: `SymPGL k n ≃* PosTorus n ⋊ S_n` and `SymPO k n ≃* S_n`.
* When `2 ≤ k ≤ n - 2`: `SymPGL k n ≃* PosTorus n ⋊ D_n` and `SymPO k n ≃* D_n`.

Proof outline:
1. Establish the Cauchy-Binet formula for `k × k` minors and show
   `Z(GL_n(ℝ)) = ℝˣ · I_n ≤ SymGL k n`.
2. Using coordinate test matrices and two-minor adjacent test matrices over the connected Johnson
   graph `J(n, k)`, prove that for any `g ∈ SymGL k n`, the exterior power matrix `Λ^k g` has
   constant sign; since `Λ^k g` and `Λ^k(g⁻¹)` are both nonnegative up to a shared sign, `Λ^k g`
   is monomial, and Cramer's rule plus a nonzero-diagonal Hall argument force `g` itself to be
   a monomial matrix `posDiagGL d * signedPermGL σ s`.
3. Compute the exact `k × k` minors of `signedPermGL σ s` via the Vandermonde sign formula, prove
   uniqueness of signs up to `±1` in `PGL n`, classify valid signed permutations for `k = 1`,
   `k = n - 1` (via inversion-removal parity), and `2 ≤ k ≤ n - 2` (multiplying four `k`-subsets
   yields the 4-element `pairSign` identity, which forces dihedral cyclic adjacency on `ZMod n`).
4. Construct the explicit lifts for all generators and assemble the group isomorphisms via
   `SemidirectProduct.lift` and `MulEquiv.ofBijective`.
-/

namespace MO303323Proof

open Matrix OMA.S_mo_303323

/-! ### Section 1: Basic linear algebra, center of `GL_n(ℝ)`, and Cauchy-Binet -/

abbrev KSet (k n : ℕ) := {I : Finset (Fin n) // I.card = k}

def extMat {k n : ℕ} (g : Matrix (Fin n) (Fin n) ℝ) : Matrix (KSet k n) (KSet k n) ℝ :=
  fun I J => (g.submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det

lemma actGL_rowSpace {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (g : GL (Fin n) ℝ) :
    actGL g (rowSpace A) = rowSpace (A * g.val) := by
  unfold actGL rowSpace
  rw [Submodule.map_span]
  congr 1
  ext v
  simp only [Set.mem_image, Matrix.vecMulLinear_apply]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by ext j; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨A i, ⟨i, rfl⟩, by ext j; simp [Matrix.vecMul, Matrix.mul_apply, dotProduct]⟩

def vecMulEquiv {n : ℕ} (g : GL (Fin n) ℝ) : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  LinearEquiv.ofLinearMap (Matrix.vecMulLinear g.val) (Matrix.vecMulLinear g⁻¹.val)
    (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul])
    (LinearMap.ext fun v => by simp [Matrix.vecMul_vecMul])

lemma finrank_actGL {n : ℕ} (g : GL (Fin n) ℝ) (V : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (actGL g V) = Module.finrank ℝ V := by
  change Module.finrank ℝ (V.map (vecMulEquiv g).toLinearMap) = Module.finrank ℝ V
  exact LinearEquiv.finrank_map_eq (vecMulEquiv g) V

lemma mem_center_GL_iff {n : ℕ} (hn : 0 < n) (g : GL (Fin n) ℝ) :
    g ∈ Subgroup.center (GL (Fin n) ℝ) ↔
      ∃ c : ℝˣ, g.val = (c : ℝ) • (1 : Matrix (Fin n) (Fin n) ℝ) := by
  constructor
  · intro hg
    have hcomm : ∀ h : GL (Fin n) ℝ, h.val * g.val = g.val * h.val := fun h =>
      congrArg Units.val (Subgroup.mem_center_iff.mp hg h)
    have hoff : ∀ i j : Fin n, i ≠ j → g.val i j = 0 := by
      intro i j hij
      let E : Matrix (Fin n) (Fin n) ℝ := Matrix.single j i (1 : ℝ)
      have hE2 : E * E = 0 := by
        ext a b
        simp only [E, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
        apply Finset.sum_eq_zero
        intro r _
        by_cases h1 : j = a ∧ i = r
        · rcases h1 with ⟨rfl, rfl⟩
          simp [hij.symm]
        · simp [h1]
      let u : GL (Fin n) ℝ :=
        ⟨1 + E, 1 - E, by simp [mul_add, add_mul, sub_eq_add_neg, hE2],
          by simp [mul_add, add_mul, sub_eq_add_neg, hE2]⟩
      have hu := hcomm u
      have hEg : E * g.val = g.val * E := by
        have : (1 + E) * g.val = g.val * (1 + E) := hu
        rw [add_mul, one_mul, mul_add, mul_one] at this
        exact add_left_cancel this
      have hji := congrFun (congrFun hEg j) j
      simp only [E, Matrix.mul_apply, Matrix.single_apply] at hji
      rw [Finset.sum_eq_single i] at hji
      · simp only [true_and, ↓reduceIte, one_mul] at hji
        rw [Finset.sum_eq_zero] at hji
        · exact hji
        · intro r _
          simp [hij]
      · intro r _ hri
        simp [hri.symm]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    have hdiag : ∀ i j : Fin n, g.val i i = g.val j j := by
      intro i j
      by_cases hij : i = j
      · rw [hij]
      · let E : Matrix (Fin n) (Fin n) ℝ := Matrix.single i j (1 : ℝ)
        have hE2 : E * E = 0 := by
          ext a b
          simp only [E, Matrix.mul_apply, Matrix.single_apply, Matrix.zero_apply]
          apply Finset.sum_eq_zero
          intro r _
          by_cases h1 : i = a ∧ j = r
          · rcases h1 with ⟨rfl, rfl⟩
            simp [hij]
          · simp [h1]
        let u : GL (Fin n) ℝ :=
          ⟨1 + E, 1 - E, by simp [mul_add, add_mul, sub_eq_add_neg, hE2],
            by simp [mul_add, add_mul, sub_eq_add_neg, hE2]⟩
        have hu := hcomm u
        have hEg : E * g.val = g.val * E := by
          have : (1 + E) * g.val = g.val * (1 + E) := hu
          rw [add_mul, one_mul, mul_add, mul_one] at this
          exact add_left_cancel this
        have hij_eq := congrFun (congrFun hEg i) j
        simp only [E, Matrix.mul_apply, Matrix.single_apply] at hij_eq
        rw [Finset.sum_eq_single j] at hij_eq
        · rw [Finset.sum_eq_single i] at hij_eq
          · simpa using hij_eq.symm
          · intro r _ hri
            simp [hri.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro r _ hrj
          simp [hrj.symm]
        · intro hj; exact absurd (Finset.mem_univ j) hj
    let i0 : Fin n := ⟨0, hn⟩
    let c0 : ℝ := g.val i0 i0
    have hge : g.val = c0 • (1 : Matrix (Fin n) (Fin n) ℝ) := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [c0, hdiag i i0]
      · simp [hij, hoff i j hij]
    have hc0 : c0 ≠ 0 := by
      intro h0
      have h1 : g.val * g⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel g)
      rw [hge, h0, zero_smul, zero_mul] at h1
      have := congrFun (congrFun h1 i0) i0
      simp at this
    exact ⟨Units.mk0 c0 hc0, hge⟩
  · rintro ⟨c, hc⟩
    rw [Subgroup.mem_center_iff]
    intro h
    apply Units.ext
    change h.val * g.val = g.val * h.val
    rw [hc, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]

lemma center_le_SymGL {k n : ℕ} (hn : 0 < n) :
    Subgroup.center (GL (Fin n) ℝ) ≤ SymGL k n := by
  intro g hg
  rcases (mem_center_GL_iff hn g).mp hg with ⟨c, hc⟩
  intro V
  have hact : actGL g V = V := by
    ext v
    simp only [actGL, Submodule.mem_map, Matrix.vecMulLinear_apply]
    constructor
    · rintro ⟨u, hu, rfl⟩
      have : u ᵥ* g.val = (c : ℝ) • u := by
        rw [hc]; ext j; simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
      rw [this]
      exact V.smul_mem _ hu
    · intro hv
      refine ⟨((c⁻¹ : ℝˣ) : ℝ) • v, V.smul_mem _ hv, ?_⟩
      rw [hc]
      ext j
      simp [Matrix.vecMul, dotProduct, Matrix.one_apply, mul_comm]
  rw [hact]

lemma minor_mul_left {k n : ℕ} (h : Matrix (Fin k) (Fin k) ℝ)
    (A : Matrix (Fin k) (Fin n) ℝ) (I : Finset (Fin n)) (hI : I.card = k) :
    minor (h * A) I hI = h.det * minor A I hI := by
  unfold minor
  have hsub : (h * A).submatrix id (I.orderEmbOfFin hI) =
      h * A.submatrix id (I.orderEmbOfFin hI) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_mul]

lemma linearIndependent_rows_of_minor_ne_zero {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (I : Finset (Fin n)) (hI : I.card = k) (hdet : minor A I hI ≠ 0) :
    LinearIndependent ℝ (fun i : Fin k => (A i : Fin n → ℝ)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let B : Matrix (Fin k) (Fin k) ℝ := A.submatrix id (I.orderEmbOfFin hI)
  have hBc : c ᵥ* B = 0 := by
    ext j
    have hj := congrFun hc (I.orderEmbOfFin hI j)
    simpa [B, Matrix.vecMul, dotProduct, Finset.sum_apply, Pi.smul_apply] using hj
  have hBdet : IsUnit B.det := isUnit_iff_ne_zero.mpr hdet
  let uB : GL (Fin k) ℝ := Matrix.nonsingInvUnit B hBdet
  have hinv : c = 0 := by
    have hmul : B * uB⁻¹.val = 1 := congrArg Units.val (mul_inv_cancel uB)
    have h0 : (c ᵥ* B) ᵥ* uB⁻¹.val = 0 := by rw [hBc, Matrix.zero_vecMul]
    rw [Matrix.vecMul_vecMul, hmul, Matrix.vecMul_one] at h0
    exact h0
  exact fun i => congrFun hinv i

lemma finrank_rowSpace_eq_of_minor_ne_zero {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (I : Finset (Fin n)) (hI : I.card = k) (hdet : minor A I hI ≠ 0) :
    Module.finrank ℝ (rowSpace A) = k := by
  have hli := linearIndependent_rows_of_minor_ne_zero A I hI hdet
  unfold rowSpace
  rw [finrank_span_eq_card hli, Fintype.card_fin]

lemma linearIndependent_rows_of_finrank {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hA : Module.finrank ℝ (rowSpace A) = k) :
    LinearIndependent ℝ (fun i : Fin k => (A i : Fin n → ℝ)) := by
  let v : Fin k → rowSpace A := fun i => ⟨A i, Submodule.subset_span ⟨i, rfl⟩⟩
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range v) := by
    rintro ⟨x, hx⟩ _
    have hx' : x ∈ Submodule.span ℝ (Set.range (fun i : Fin k => (A i : Fin n → ℝ))) := hx
    rw [Submodule.mem_span_range_iff_exists_fun] at hx'
    rcases hx' with ⟨c, hc⟩
    rw [Submodule.mem_span_range_iff_exists_fun]
    refine ⟨c, Subtype.ext ?_⟩
    simpa [v] using hc
  have hli_sub : LinearIndependent ℝ v :=
    linearIndependent_of_top_le_span_of_card_eq_finrank hspan (by rw [hA, Fintype.card_fin])
  exact hli_sub.map' (rowSpace A).subtype (Submodule.ker_subtype _)

lemma rowSpace_eq_iff_mul_GL {k n : ℕ} (A B : Matrix (Fin k) (Fin n) ℝ)
    (hA : Module.finrank ℝ (rowSpace A) = k) (hAB : rowSpace B = rowSpace A) :
    ∃ h : GL (Fin k) ℝ, B = h.val * A := by
  have hliA := linearIndependent_rows_of_finrank A hA
  have hliB := linearIndependent_rows_of_finrank B (by rw [hAB, hA])
  have hex : ∀ (X Y : Matrix (Fin k) (Fin n) ℝ), rowSpace X ≤ rowSpace Y →
      ∃ H : Matrix (Fin k) (Fin k) ℝ, X = H * Y := by
    intro X Y hXY
    have hrow : ∀ i : Fin k, ∃ c : Fin k → ℝ, (X i : Fin n → ℝ) = ∑ r, c r • (Y r : Fin n → ℝ) := by
      intro i
      have hi : (X i : Fin n → ℝ) ∈
          Submodule.span ℝ (Set.range (fun r : Fin k => (Y r : Fin n → ℝ))) :=
        hXY (Submodule.subset_span ⟨i, rfl⟩)
      rw [Submodule.mem_span_range_iff_exists_fun] at hi
      rcases hi with ⟨c, hc⟩
      exact ⟨c, hc.symm⟩
    choose H hH using hrow
    refine ⟨Matrix.of H, ?_⟩
    ext i j
    simp only [Matrix.mul_apply, Matrix.of_apply]
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun (hH i) j
  rcases hex B A (le_of_eq hAB) with ⟨H, hH⟩
  rcases hex A B (le_of_eq hAB.symm) with ⟨K, hK⟩
  have hKH : K * H = 1 := by
    have hKHA : (K * H) * A = A := by rw [Matrix.mul_assoc, ← hH, ← hK]
    ext i r
    have hrow : ∑ j, (K * H) i j • A j = ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j • A j := by
      ext m
      have hm := congrFun (congrFun hKHA i) m
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hm ⊢
      exact hm
    have hsub : ∑ j, ((K * H) i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) • A j = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, hrow]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hliA _ hsub r)
  have hHK : H * K = 1 := by
    have hHKB : (H * K) * B = B := by rw [Matrix.mul_assoc, ← hK, ← hH]
    ext i r
    have hrow : ∑ j, (H * K) i j • B j = ∑ j, (1 : Matrix (Fin k) (Fin k) ℝ) i j • B j := by
      ext m
      have hm := congrFun (congrFun hHKB i) m
      simp only [Matrix.mul_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at hm ⊢
      exact hm
    have hsub : ∑ j, ((H * K) i j - (1 : Matrix (Fin k) (Fin k) ℝ) i j) • B j = 0 := by
      simp [sub_smul, Finset.sum_sub_distrib, hrow]
    exact sub_eq_zero.mp (Fintype.linearIndependent_iff.mp hliB _ hsub r)
  exact ⟨⟨H, K, hHK, hKH⟩, hH⟩

lemma rowSpace_mul_GL_left {k n : ℕ} (h : GL (Fin k) ℝ) (A : Matrix (Fin k) (Fin n) ℝ) :
    rowSpace (h.val * A) = rowSpace A := by
  apply le_antisymm
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have : (h.val * A) i = ∑ r, h.val i r • A r := by
      ext j; simp [Matrix.mul_apply, Finset.sum_apply]
    rw [this]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)
  · rw [rowSpace, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hA : A = h⁻¹.val * (h.val * A) := by
      rw [← Matrix.mul_assoc, show h⁻¹.val * h.val = 1 from
        congrArg Units.val (inv_mul_cancel h), Matrix.one_mul]
    have : A i = ∑ r, h⁻¹.val i r • (h.val * A) r := by
      ext j
      have hj := congrFun (congrFun hA i) j
      simpa [Matrix.mul_apply, Finset.sum_apply] using hj
    rw [this]
    exact Submodule.sum_mem _ fun r _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨r, rfl⟩)

lemma mem_GrTnn_of_sign_consistent {k n : ℕ} (hk : 1 ≤ k) (A : Matrix (Fin k) (Fin n) ℝ)
    (hfr : Module.finrank ℝ (rowSpace A) = k)
    (hsign : ∀ (I : Finset (Fin n)) (hI : I.card = k) (J : Finset (Fin n)) (hJ : J.card = k),
      0 ≤ minor A I hI * minor A J hJ) :
    rowSpace A ∈ GrTnn k n := by
  refine ⟨hfr, ?_⟩
  by_cases hall : ∀ (I : Finset (Fin n)) (hI : I.card = k), 0 ≤ minor A I hI
  · exact ⟨A, rfl, hall⟩
  · push Not at hall
    rcases hall with ⟨I0, hI0, hneg⟩
    let d : Fin k → ℝ := fun i => if i = ⟨0, hk⟩ then -1 else 1
    have hd2 : ∀ i, d i * d i = 1 := fun i => by by_cases h : i = ⟨0, hk⟩ <;> simp [d, h]
    let hmat : GL (Fin k) ℝ :=
      ⟨Matrix.diagonal d, Matrix.diagonal d,
        by ext i j; rw [Matrix.diagonal_mul_diagonal]; by_cases hij : i = j <;>
            simp [Matrix.one_apply, hij, hd2],
        by ext i j; rw [Matrix.diagonal_mul_diagonal]; by_cases hij : i = j <;>
            simp [Matrix.one_apply, hij, hd2]⟩
    have hdet : hmat.val.det = -1 := by
      change (Matrix.diagonal d).det = -1
      rw [Matrix.det_diagonal, Finset.prod_eq_single ⟨0, hk⟩]
      · simp [d]
      · intro i _ hi; simp [d, hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨hmat.val * A, rowSpace_mul_GL_left hmat A, fun J hJ => ?_⟩
    rw [minor_mul_left, hdet, neg_one_mul]
    have hprod := hsign I0 hI0 J hJ
    nlinarith

lemma sign_consistent_of_mem_GrTnn {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (hfr : Module.finrank ℝ (rowSpace A) = k) (hmem : rowSpace A ∈ GrTnn k n) :
    ∀ (I : Finset (Fin n)) (hI : I.card = k) (J : Finset (Fin n)) (hJ : J.card = k),
      0 ≤ minor A I hI * minor A J hJ := by
  rcases hmem with ⟨_, B, hBA, hBnonneg⟩
  rcases rowSpace_eq_iff_mul_GL B A (by rw [hBA]; exact hfr) hBA.symm with ⟨h, rfl⟩
  intro I hI J hJ
  rw [minor_mul_left, minor_mul_left]
  have h1 := hBnonneg I hI
  have h2 := hBnonneg J hJ
  have : h.val.det * minor B I hI * (h.val.det * minor B J hJ) =
      (h.val.det ^ 2) * (minor B I hI * minor B J hJ) := by ring
  rw [this]
  exact mul_nonneg (sq_nonneg _) (mul_nonneg h1 h2)

/-- Cauchy-Binet formula for `det (A * B)`. -/
lemma cauchy_binet {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (B : Matrix (Fin n) (Fin k) ℝ) :
    (A * B).det =
      ∑ I : KSet k n,
        (A.submatrix id (I.1.orderEmbOfFin I.2)).det *
          (B.submatrix (I.1.orderEmbOfFin I.2) id).det := by
  have hrows : A * B = Matrix.of (fun i : Fin k => ∑ r : Fin n, A i r • B r) := by
    ext i j
    simp [Matrix.mul_apply, Finset.sum_apply]
  have hdet_alt : (A * B).det =
      Matrix.detRowAlternating (fun i : Fin k => ∑ r : Fin n, A i r • B r) := by
    rw [hrows]; rfl
  rw [hdet_alt]
  have hexp :
      Matrix.detRowAlternating (fun i : Fin k => ∑ r : Fin n, A i r • B r) =
        ∑ f : Fin k → Fin n, (∏ i : Fin k, A i (f i)) * (Matrix.of (fun i => B (f i))).det := by
    have h1 := (Matrix.detRowAlternating (n := Fin k) (R := ℝ)).toMultilinearMap.map_sum_finset
      (fun (i : Fin k) (r : Fin n) => A i r • B r) (fun _ => (Finset.univ : Finset (Fin n)))
    change Matrix.detRowAlternating.toMultilinearMap _ = _
    rw [h1]
    have hpi :
        Fintype.piFinset (fun _ : Fin k => (Finset.univ : Finset (Fin n))) = Finset.univ := by
      ext f; simp
    rw [hpi]
    apply Finset.sum_congr rfl
    intro f _
    have h2 := Matrix.detRowAlternating.toMultilinearMap.map_smul_univ (fun i => A i (f i))
      (fun i => B (f i))
    change Matrix.detRowAlternating.toMultilinearMap _ =
      (∏ i, A i (f i)) * Matrix.detRowAlternating (fun i => B (f i))
    simpa [smul_eq_mul] using h2
  rw [hexp]
  -- Split off non-injective functions (whose determinant vanishes)
  let InjSet : Finset (Fin k → Fin n) := Finset.univ.filter (fun f => Function.Injective f)
  have hsplit :
      ∑ f : Fin k → Fin n, (∏ i, A i (f i)) * (Matrix.of (fun i => B (f i))).det =
        ∑ f : ↥InjSet,
          (∏ i, A i (f.1 i)) * (Matrix.of (fun i => B (f.1 i))).det := by
    rw [Finset.sum_coe_sort InjSet (fun f => (∏ i, A i (f i)) * (Matrix.of (fun i => B (f i))).det)]
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro f _ hf
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hf
    have hnot : ∃ i j : Fin k, i ≠ j ∧ f i = f j := by
      by_contra hall
      push Not at hall
      exact hf fun i j hij => by_contra fun hne => hall i j hne hij
    rcases hnot with ⟨i, j, hij, hfij⟩
    have hdet0 : (Matrix.of (fun a => B (f a))).det = 0 :=
      Matrix.det_zero_of_row_eq hij (funext fun col => by simp [hfij])
    simp [hdet0]
  rw [hsplit]
  -- Bijection between `KSet k n × Equiv.Perm (Fin k)` and `↥InjSet`
  let Φ : KSet k n × Equiv.Perm (Fin k) → ↥InjSet :=
    fun p => ⟨fun i => p.1.1.orderEmbOfFin p.1.2 (p.2 i),
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (p.1.1.orderEmbOfFin p.1.2).injective.comp p.2.injective⟩⟩
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rintro ⟨⟨I, hI⟩, σ⟩ ⟨⟨J, hJ⟩, τ⟩ heq
      have hfun : ∀ i, I.orderEmbOfFin hI (σ i) = J.orderEmbOfFin hJ (τ i) :=
        congrFun (congrArg Subtype.val heq)
      have hIJ : I = J := by
        ext x
        constructor
        · intro hx
          have hx' : x ∈ Set.range (I.orderEmbOfFin hI) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hx' with ⟨r, rfl⟩
          rw [← σ.apply_symm_apply r, hfun]
          exact Finset.orderEmbOfFin_mem J hJ _
        · intro hx
          have hx' : x ∈ Set.range (J.orderEmbOfFin hJ) := by
            rw [Finset.range_orderEmbOfFin]; exact hx
          rcases hx' with ⟨r, rfl⟩
          rw [← τ.apply_symm_apply r, ← hfun]
          exact Finset.orderEmbOfFin_mem I hI _
      subst hIJ
      have hστ : σ = τ := Equiv.ext fun i => (I.orderEmbOfFin hI).injective (hfun i)
      subst hστ
      rfl
    · rintro ⟨f, hf_mem⟩
      have hf : Function.Injective f := (Finset.mem_filter.mp hf_mem).2
      let I : Finset (Fin n) := Finset.univ.image f
      have hI : I.card = k := by
        rw [Finset.card_image_of_injective _ hf, Finset.card_fin]
      have hmem : ∀ i : Fin k, f i ∈ Set.range (I.orderEmbOfFin hI) := by
        intro i
        rw [Finset.range_orderEmbOfFin]
        exact Finset.mem_image_of_mem f (Finset.mem_univ i)
      choose σ hσ using hmem
      have hσ_inj : Function.Injective σ := by
        intro i j hij
        apply hf
        rw [← hσ i, ← hσ j, hij]
      let σe : Equiv.Perm (Fin k) := Equiv.ofBijective σ (Finite.injective_iff_bijective.mp hσ_inj)
      refine ⟨(⟨I, hI⟩, σe), Subtype.ext (funext fun i => hσ i)⟩
  let eΦ := Equiv.ofBijective Φ hΦ_bij
  rw [← Equiv.sum_comp eΦ, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro I _
  have hdetA : (A.submatrix id (I.1.orderEmbOfFin I.2)).det =
      ∑ σ : Equiv.Perm (Fin k),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin k, A i (I.1.orderEmbOfFin I.2 (σ i)) := by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    apply Finset.sum_congr rfl
    intro σ _
    simp [Units.smul_def, zsmul_eq_mul]
  rw [hdetA, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro σ _
  have hpermB :
      (Matrix.of (fun i => B (I.1.orderEmbOfFin I.2 (σ i)))).det =
        (Equiv.Perm.sign σ : ℝ) * (B.submatrix (I.1.orderEmbOfFin I.2) id).det := by
    have hsub : Matrix.of (fun i => B (I.1.orderEmbOfFin I.2 (σ i))) =
        (B.submatrix (I.1.orderEmbOfFin I.2) id).submatrix σ id := by
      ext i j; rfl
    rw [hsub, Matrix.det_permute]
  change (∏ i, A i (I.1.orderEmbOfFin I.2 (σ i))) *
      (Matrix.of (fun i => B (I.1.orderEmbOfFin I.2 (σ i)))).det = _
  rw [hpermB]
  ring

lemma minor_mul_right {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ)
    (g : Matrix (Fin n) (Fin n) ℝ) (J : KSet k n) :
    minor (A * g) J.1 J.2 = ∑ I : KSet k n, minor A I.1 I.2 * extMat g I J := by
  unfold minor extMat
  have hsub : (A * g).submatrix id (J.1.orderEmbOfFin J.2) =
      A * g.submatrix id (J.1.orderEmbOfFin J.2) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, cauchy_binet]
  rfl

lemma extMat_one {k n : ℕ} :
    extMat (k := k) (1 : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  ext I J
  unfold extMat
  by_cases hIJ : I = J
  · subst hIJ
    simp only [Matrix.one_apply_eq]
    have hsub : (1 : Matrix (Fin n) (Fin n) ℝ).submatrix
        (I.1.orderEmbOfFin I.2) (I.1.orderEmbOfFin I.2) = 1 := by
      ext i j
      simp [Matrix.one_apply, (I.1.orderEmbOfFin I.2).injective.eq_iff]
    rw [hsub, Matrix.det_one]
  · simp only [Matrix.one_apply_ne hIJ]
    have hne : I.1 ≠ J.1 := fun h => hIJ (Subtype.ext h)
    have hex : ∃ a ∈ I.1, a ∉ J.1 := by
      by_contra hall
      push Not at hall
      have hsub : I.1 ⊆ J.1 := hall
      exact hne (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, J.2]))
    rcases hex with ⟨a, haI, haJ⟩
    have ha_mem : a ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact haI
    rcases ha_mem with ⟨r, rfl⟩
    apply Matrix.det_eq_zero_of_row_eq_zero r
    intro c
    simp only [Matrix.submatrix_apply, Matrix.one_apply]
    rw [if_neg]
    intro heq
    exact haJ (heq ▸ Finset.orderEmbOfFin_mem J.1 J.2 c)

lemma extMat_mul {k n : ℕ} (g h : Matrix (Fin n) (Fin n) ℝ) :
    extMat (k := k) (g * h) = extMat g * extMat h := by
  ext I K
  unfold extMat
  have hsub : (g * h).submatrix (I.1.orderEmbOfFin I.2) (K.1.orderEmbOfFin K.2) =
      g.submatrix (I.1.orderEmbOfFin I.2) id * h.submatrix id (K.1.orderEmbOfFin K.2) := by
    ext i j; simp [Matrix.mul_apply]
  rw [hsub, cauchy_binet]
  rfl

/-! ### Section 2: Sign-consistency of `extMat g` and monomiality of `g` -/

def coordMat {k n : ℕ} (I : KSet k n) : Matrix (Fin k) (Fin n) ℝ :=
  fun r j => if I.1.orderEmbOfFin I.2 r = j then 1 else 0

lemma minor_coordMat {k n : ℕ} (I J : KSet k n) :
    minor (coordMat I) J.1 J.2 = if I = J then 1 else 0 := by
  have h : (coordMat I).submatrix id (J.1.orderEmbOfFin J.2) =
      (1 : Matrix (Fin n) (Fin n) ℝ).submatrix
        (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) := by
    ext r c; simp [coordMat, Matrix.one_apply]
  unfold minor
  rw [h]
  change extMat (1 : Matrix (Fin n) (Fin n) ℝ) I J = _
  rw [extMat_one]
  simp [Matrix.one_apply]

lemma coordMat_mem_GrTnn {k n : ℕ} (I : KSet k n) :
    rowSpace (coordMat I) ∈ GrTnn k n := by
  refine ⟨finrank_rowSpace_eq_of_minor_ne_zero (coordMat I) I.1 I.2 (by
    rw [minor_coordMat]; simp), coordMat I, rfl, fun J hJ => ?_⟩
  change 0 ≤ minor (coordMat I) (⟨J, hJ⟩ : KSet k n).1 (⟨J, hJ⟩ : KSet k n).2
  rw [minor_coordMat]
  split_ifs <;> norm_num

/-- Two-minor test matrix for adjacent `k`-subsets `I = K ∪ {a}` and `I' = K ∪ {b}`. -/
lemma exists_two_minor_matrix {k n : ℕ} (hk : 1 ≤ k) (I I' : KSet k n)
    (hcard : (I.1 ∩ I'.1).card = k - 1) (t : ℝ) (ht : 0 < t) :
    ∃ (A : Matrix (Fin k) (Fin n) ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧
      rowSpace A ∈ GrTnn k n ∧
      (∀ J : KSet k n, minor A J.1 J.2 =
        if J = I then σ else if J = I' then σ * t else 0) := by
  let K : Finset (Fin n) := I.1 ∩ I'.1
  have hK : K.card = k - 1 := hcard
  have hIa : (I.1 \ K).card = 1 := by
    have hsd : I.1 \ K = I.1 \ I'.1 := by ext x; simp [K]
    have := Finset.card_sdiff_add_card_inter I.1 I'.1
    rw [hsd]
    have hIcard := I.2
    omega
  have hIb : (I'.1 \ K).card = 1 := by
    have hsd : I'.1 \ K = I'.1 \ I.1 := by ext x; simp [K]
    have := Finset.card_sdiff_add_card_inter I'.1 I.1
    rw [Finset.inter_comm] at this
    rw [hsd]
    have hI'card := I'.2
    omega
  rcases Finset.card_eq_one.mp hIa with ⟨a, ha_eq⟩
  rcases Finset.card_eq_one.mp hIb with ⟨b, hb_eq⟩
  have haI : a ∈ I.1 := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).1
  have haK : a ∉ K := (Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)).2
  have hbI' : b ∈ I'.1 := (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).1
  have hbK : b ∉ K := (Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)).2
  have hab : a ≠ b := by
    intro h; subst h; exact haK (Finset.mem_inter.mpr ⟨haI, hbI'⟩)
  have hI_eq : I.1 = insert a K := by
    ext x
    simp only [Finset.mem_insert, K, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hx' : x ∈ I'.1
      · exact Or.inr ⟨hx, hx'⟩
      · left
        have : x ∈ I.1 \ K := Finset.mem_sdiff.mpr ⟨hx, fun h => hx' (Finset.mem_inter.mp h).2⟩
        rw [ha_eq, Finset.mem_singleton] at this
        exact this
    · rintro (rfl | ⟨hx, _⟩)
      · exact haI
      · exact hx
  have hI'_eq : I'.1 = insert b K := by
    ext x
    simp only [Finset.mem_insert, K, Finset.mem_inter]
    constructor
    · intro hx
      by_cases hx' : x ∈ I.1
      · exact Or.inr ⟨hx', hx⟩
      · left
        have : x ∈ I'.1 \ K := Finset.mem_sdiff.mpr ⟨hx, fun h => hx' (Finset.mem_inter.mp h).1⟩
        rw [hb_eq, Finset.mem_singleton] at this
        exact this
    · rintro (rfl | ⟨_, hx⟩)
      · exact hbI'
      · exact hx
  have hII' : I ≠ I' := by
    intro h
    have : a ∈ I'.1 := h ▸ haI
    exact haK (Finset.mem_inter.mpr ⟨haI, this⟩)
  -- Build base rows `e_x` for `x ∈ K` in rows `0..k-2` and a variable last row `k-1`.
  let lastIdx : Fin k := ⟨k - 1, by omega⟩
  let baseMat (v : Fin n → ℝ) : Matrix (Fin k) (Fin n) ℝ :=
    fun r j =>
      if hr : r.1 < k - 1 then
        if K.orderEmbOfFin hK ⟨r.1, hr⟩ = j then 1 else 0
      else v j
  let ea : Fin n → ℝ := fun j => if a = j then 1 else 0
  let eb : Fin n → ℝ := fun j => if b = j then 1 else 0
  have hdet_unit : ∀ (x : Fin n) (hxK : x ∉ K) (L : KSet k n),
      L.1 = insert x K →
      minor (baseMat (fun j => if x = j then 1 else 0)) L.1 L.2 = 1 ∨
      minor (baseMat (fun j => if x = j then 1 else 0)) L.1 L.2 = -1 := by
    intro x hxK L hL
    let f : Fin k → Fin n := fun r =>
      if hr : r.1 < k - 1 then K.orderEmbOfFin hK ⟨r.1, hr⟩ else x
    have hf_mem : ∀ r, f r ∈ Set.range (L.1.orderEmbOfFin L.2) := by
      intro r
      rw [Finset.range_orderEmbOfFin, hL]
      dsimp only [f]
      split_ifs with hr
      · exact Finset.mem_insert_of_mem (Finset.orderEmbOfFin_mem K hK _)
      · exact Finset.mem_insert_self x K
    have hf_inj : Function.Injective f := by
      intro r1 r2 hr12
      dsimp only [f] at hr12
      by_cases h1 : r1.1 < k - 1 <;> by_cases h2 : r2.1 < k - 1 <;>
        simp only [h1, h2, ↓reduceDIte] at hr12
      · have := (K.orderEmbOfFin hK).injective hr12
        exact Fin.ext (by simpa using congrArg Fin.val this)
      · exact absurd (hr12 ▸ Finset.orderEmbOfFin_mem K hK ⟨r1.1, h1⟩) hxK
      · exact absurd (hr12.symm ▸ Finset.orderEmbOfFin_mem K hK ⟨r2.1, h2⟩) hxK
      · exact Fin.ext (by omega)
    choose π hπ using hf_mem
    have hπ_inj : Function.Injective π := fun r1 r2 h => hf_inj (by rw [← hπ r1, ← hπ r2, h])
    let πe : Equiv.Perm (Fin k) := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
    have hsub : (baseMat (fun j => if x = j then 1 else 0)).submatrix id (L.1.orderEmbOfFin L.2) =
        (1 : Matrix (Fin k) (Fin k) ℝ).submatrix πe id := by
      ext r c
      change (if hr : r.1 < k - 1 then
          if K.orderEmbOfFin hK ⟨r.1, hr⟩ = L.1.orderEmbOfFin L.2 c then 1 else 0
        else if x = L.1.orderEmbOfFin L.2 c then 1 else 0) =
        (if πe r = c then 1 else 0)
      have hfr : f r = L.1.orderEmbOfFin L.2 (πe r) := (hπ r).symm
      dsimp only [f] at hfr
      by_cases hr : r.1 < k - 1
      · simp only [hr, ↓reduceDIte] at hfr ⊢
        simp [hfr, (L.1.orderEmbOfFin L.2).injective.eq_iff]
      · simp only [hr, ↓reduceDIte] at hfr ⊢
        simp [hfr, (L.1.orderEmbOfFin L.2).injective.eq_iff]
    unfold minor
    rw [hsub, Matrix.det_permute, Matrix.det_one]
    rcases Int.units_eq_one_or (Equiv.Perm.sign πe) with h | h <;> simp [h]
  have hdet_zero : ∀ (x : Fin n) (L : KSet k n),
      L.1 ≠ insert x K →
      minor (baseMat (fun j => if x = j then 1 else 0)) L.1 L.2 = 0 := by
    intro x L hL
    have hex : ∃ y ∈ L.1, y ≠ x ∧ y ∉ K := by
      by_contra hall
      push Not at hall
      have hsub : L.1 ⊆ insert x K := by
        intro y hy
        rw [Finset.mem_insert]
        by_cases hyx : y = x
        · exact Or.inl hyx
        · exact Or.inr (hall y hy hyx)
      by_cases hxK : x ∈ K
      · have hle : L.1.card ≤ K.card := by
          rw [Finset.insert_eq_of_mem hxK] at hsub
          exact Finset.card_le_card hsub
        rw [L.2, hK] at hle; omega
      · have hcard_ins : (insert x K).card = k := by
          rw [Finset.card_insert_of_notMem hxK, hK]; omega
        exact hL (Finset.eq_of_subset_of_card_le hsub (by rw [L.2, hcard_ins]))
    rcases hex with ⟨y, hyL, hyx, hyK⟩
    have hy_mem : y ∈ Set.range (L.1.orderEmbOfFin L.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hyL
    rcases hy_mem with ⟨c, rfl⟩
    unfold minor
    apply Matrix.det_eq_zero_of_column_eq_zero c
    intro r
    change (if hr : r.1 < k - 1 then
        if K.orderEmbOfFin hK ⟨r.1, hr⟩ = L.1.orderEmbOfFin L.2 c then 1 else 0
      else if x = L.1.orderEmbOfFin L.2 c then 1 else 0) = 0
    by_cases hr : r.1 < k - 1
    · rw [dif_pos hr, if_neg]
      intro h; exact hyK (h ▸ Finset.orderEmbOfFin_mem K hK _)
    · rw [dif_neg hr, if_neg hyx.symm]
  let σa : ℝ := minor (baseMat ea) I.1 I.2
  let σb : ℝ := minor (baseMat eb) I'.1 I'.2
  have hσa : σa = 1 ∨ σa = -1 := hdet_unit a haK I hI_eq
  have hσb : σb = 1 ∨ σb = -1 := hdet_unit b hbK I' hI'_eq
  have hσb2 : σb * σb = 1 := by rcases hσb with h | h <;> rw [h] <;> norm_num
  let c : ℝ := σa * σb * t
  let A : Matrix (Fin k) (Fin n) ℝ := baseMat (fun j => ea j + c * eb j)
  have hminorA : ∀ J : KSet k n, minor A J.1 J.2 =
      minor (baseMat ea) J.1 J.2 + c * minor (baseMat eb) J.1 J.2 := by
    intro J
    unfold minor
    let M0 := (baseMat ea).submatrix id (J.1.orderEmbOfFin J.2)
    let va : Fin k → ℝ := fun col => ea (J.1.orderEmbOfFin J.2 col)
    let vb : Fin k → ℝ := fun col => eb (J.1.orderEmbOfFin J.2 col)
    have hA_eq : A.submatrix id (J.1.orderEmbOfFin J.2) = M0.updateRow lastIdx (va + c • vb) := by
      ext r col
      by_cases hr : r = lastIdx
      · subst hr
        rw [Matrix.updateRow_self]
        change (if hr : (k - 1) < k - 1 then _ else ea _ + c * eb _) = _
        rw [dif_neg (lt_irrefl _)]
        rfl
      · have hlt : r.1 < k - 1 := by
          have := r.2
          have : r.1 ≠ k - 1 := fun h => hr (Fin.ext h)
          omega
        rw [Matrix.updateRow_ne hr]
        change (if hr : r.1 < k - 1 then _ else _) = (if hr : r.1 < k - 1 then _ else _)
        rw [dif_pos hlt, dif_pos hlt]
    have hB_eq : (baseMat eb).submatrix id (J.1.orderEmbOfFin J.2) = M0.updateRow lastIdx vb := by
      ext r col
      by_cases hr : r = lastIdx
      · subst hr
        rw [Matrix.updateRow_self]
        change (if hr : (k - 1) < k - 1 then _ else eb _) = _
        rw [dif_neg (lt_irrefl _)]
      · have hlt : r.1 < k - 1 := by
          have := r.2
          have : r.1 ≠ k - 1 := fun h => hr (Fin.ext h)
          omega
        rw [Matrix.updateRow_ne hr]
        change (if hr : r.1 < k - 1 then _ else _) = (if hr : r.1 < k - 1 then _ else _)
        rw [dif_pos hlt, dif_pos hlt]
    have hE_eq : M0 = M0.updateRow lastIdx va := by
      ext r col
      by_cases hr : r = lastIdx
      · subst hr
        rw [Matrix.updateRow_self]
        change (if hr : (k - 1) < k - 1 then _ else ea _) = _
        rw [dif_neg (lt_irrefl _)]
      · rw [Matrix.updateRow_ne hr]
    rw [hA_eq, hB_eq, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, ← hE_eq]
  have hval : ∀ J : KSet k n, minor A J.1 J.2 =
      if J = I then σa else if J = I' then σa * t else 0 := by
    intro J
    rw [hminorA J]
    by_cases hJI : J = I
    · rw [hJI, if_pos rfl]
      have h0 : minor (baseMat eb) I.1 I.2 = 0 := hdet_zero b I (by
        intro h; exact hII' (Subtype.ext (h.trans hI'_eq.symm)))
      simp [σa, h0]
    · by_cases hJI' : J = I'
      · rw [hJI', if_neg hII'.symm, if_pos rfl]
        have h0 : minor (baseMat ea) I'.1 I'.2 = 0 := hdet_zero a I' (by
          intro h; exact hII' (Subtype.ext (hI_eq.trans h.symm)))
        rw [h0, zero_add]
        change c * σb = σa * t
        dsimp only [c]
        calc σa * σb * t * σb = σa * (σb * σb) * t := by ring
          _ = σa * 1 * t := by rw [hσb2]
          _ = σa * t := by ring
      · have h0a : minor (baseMat ea) J.1 J.2 = 0 := hdet_zero a J (by
          intro h; exact hJI (Subtype.ext (h.trans hI_eq.symm)))
        have h0b : minor (baseMat eb) J.1 J.2 = 0 := hdet_zero b J (by
          intro h; exact hJI' (Subtype.ext (h.trans hI'_eq.symm)))
        simp [hJI, hJI', h0a, h0b]
  have hfr : Module.finrank ℝ (rowSpace A) = k :=
    finrank_rowSpace_eq_of_minor_ne_zero A I.1 I.2 (by
      rw [hval I, if_pos rfl]; rcases hσa with h | h <;> rw [h] <;> norm_num)
  refine ⟨A, σa, hσa, mem_GrTnn_of_sign_consistent hk A hfr ?_, hval⟩
  intro J1 hJ1 J2 hJ2
  change 0 ≤ minor A (⟨J1, hJ1⟩ : KSet k n).1 (⟨J1, hJ1⟩ : KSet k n).2 *
    minor A (⟨J2, hJ2⟩ : KSet k n).1 (⟨J2, hJ2⟩ : KSet k n).2
  rw [hval ⟨J1, hJ1⟩, hval ⟨J2, hJ2⟩]
  have hσa2 : σa * σa = 1 := by rcases hσa with h | h <;> rw [h] <;> norm_num
  split_ifs <;> nlinarith

/-- Two linearly independent nonnegative vectors cannot keep constant sign in `u - t • v` for all
`t > 0`. -/
lemma not_all_sign_consistent_sub {α : Type*} [Fintype α] (u v : α → ℝ)
    (hu : ∀ j, 0 ≤ u j) (hv : ∀ j, 0 ≤ v j)
    (hli : ∀ c : ℝ, u ≠ c • v) (hv_ne : v ≠ 0)
    (hcons : ∀ t : ℝ, 0 < t → ∀ j1 j2, 0 ≤ (u j1 - t * v j1) * (u j2 - t * v j2)) :
    False := by
  have hex_v : ∃ j0, 0 < v j0 := by
    by_contra hall
    push Not at hall
    exact hv_ne (funext fun j => le_antisymm (hall j) (hv j))
  rcases hex_v with ⟨j0, hj0⟩
  set t0 : ℝ := u j0 / v j0
  have ht0_nn : 0 ≤ t0 := div_nonneg (hu j0) (le_of_lt hj0)
  have hne : ∃ j1, u j1 ≠ t0 * v j1 := by
    by_contra hall
    push Not at hall
    exact hli t0 (funext hall)
  rcases hne with ⟨j1, hj1⟩
  rcases lt_or_gt_of_ne hj1 with hlt | hgt
  · have hv1 : 0 < v j1 := by
      rcases eq_or_lt_of_le (hv j1) with h0 | hp
      · exfalso; rw [← h0, mul_zero] at hlt; linarith [hu j1]
      · exact hp
    have ht1 : u j1 / v j1 < t0 := (div_lt_iff₀ hv1).mpr hlt
    have ht1_nn : 0 ≤ u j1 / v j1 := div_nonneg (hu j1) (le_of_lt hv1)
    set t : ℝ := (u j1 / v j1 + t0) / 2
    have ht_pos : 0 < t := by dsimp only [t]; linarith
    have h0_pos : 0 < u j0 - t * v j0 := by
      have ht_lt : t < t0 := by dsimp only [t]; linarith
      have : t * v j0 < u j0 := (lt_div_iff₀ hj0).mp ht_lt
      linarith
    have h1_neg : u j1 - t * v j1 < 0 := by
      have ht_gt : u j1 / v j1 < t := by dsimp only [t]; linarith
      have : u j1 < t * v j1 := (div_lt_iff₀ hv1).mp ht_gt
      linarith
    linarith [hcons t ht_pos j0 j1, mul_neg_of_pos_of_neg h0_pos h1_neg]
  · by_cases hv1 : v j1 = 0
    · set t : ℝ := t0 + 1
      have ht_pos : 0 < t := by dsimp only [t]; linarith
      have h0_neg : u j0 - t * v j0 < 0 := by
        have ht_gt : t0 < t := by dsimp only [t]; linarith
        have : u j0 < t * v j0 := (div_lt_iff₀ hj0).mp ht_gt
        linarith
      have h1_pos : 0 < u j1 - t * v j1 := by
        rw [hv1, mul_zero, sub_zero]; rw [hv1, mul_zero] at hgt; exact hgt
      linarith [hcons t ht_pos j0 j1, mul_neg_of_neg_of_pos h0_neg h1_pos]
    · have hv1p : 0 < v j1 := lt_of_le_of_ne (hv j1) (Ne.symm hv1)
      have ht1 : t0 < u j1 / v j1 := (lt_div_iff₀ hv1p).mpr hgt
      set t : ℝ := (t0 + u j1 / v j1) / 2
      have ht_pos : 0 < t := by dsimp only [t]; linarith
      have h0_neg : u j0 - t * v j0 < 0 := by
        have ht_gt : t0 < t := by dsimp only [t]; linarith
        have : u j0 < t * v j0 := (div_lt_iff₀ hj0).mp ht_gt
        linarith
      have h1_pos : 0 < u j1 - t * v j1 := by
        have ht_lt : t < u j1 / v j1 := by dsimp only [t]; linarith
        have : t * v j1 < u j1 := (lt_div_iff₀ hv1p).mp ht_lt
        linarith
      linarith [hcons t ht_pos j0 j1, mul_neg_of_neg_of_pos h0_neg h1_pos]

/-- For `g ∈ SymGL k n`, the exterior power matrix `extMat g.val` has constant sign. -/
lemma extMat_constant_sign {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (g : GL (Fin n) ℝ) (hg : g ∈ SymGL k n) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧ ∀ I J : KSet k n, 0 ≤ ε * extMat g.val I J := by
  have hrow_cons : ∀ I J1 J2 : KSet k n, 0 ≤ extMat g.val I J1 * extMat g.val I J2 := by
    intro I J1 J2
    have hmem : rowSpace (coordMat I * g.val) ∈ GrTnn k n := by
      rw [← actGL_rowSpace]
      exact (hg _).mp (coordMat_mem_GrTnn I)
    have hfr : Module.finrank ℝ (rowSpace (coordMat I * g.val)) = k := by
      rw [← actGL_rowSpace, finrank_actGL]
      exact (coordMat_mem_GrTnn I).1
    have hs := sign_consistent_of_mem_GrTnn (coordMat I * g.val) hfr hmem J1.1 J1.2 J2.1 J2.2
    have hm : ∀ J : KSet k n, minor (coordMat I * g.val) J.1 J.2 = extMat g.val I J := by
      intro J
      rw [minor_mul_right, Finset.sum_eq_single I]
      · rw [minor_coordMat, if_pos rfl, one_mul]
      · intro L _ hLI; rw [minor_coordMat, if_neg (Ne.symm hLI), zero_mul]
      · intro h; exact absurd (Finset.mem_univ I) h
    rwa [hm J1, hm J2] at hs
  have hrow_sign : ∀ I : KSet k n, ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      ∀ J : KSet k n, 0 ≤ s * extMat g.val I J := by
    intro I
    by_cases hpos : ∀ J, 0 ≤ extMat g.val I J
    · exact ⟨1, Or.inl rfl, fun J => by simpa using hpos J⟩
    · push Not at hpos
      rcases hpos with ⟨J0, hJ0⟩
      refine ⟨-1, Or.inr rfl, fun J => ?_⟩
      have := hrow_cons I J0 J
      nlinarith
  have hrow_ne : ∀ I : KSet k n, extMat g.val I ≠ 0 := by
    intro I h0
    have hmul : extMat (k := k) g.val * extMat g⁻¹.val = 1 := by
      rw [← extMat_mul, show g.val * g⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel g),
        extMat_one]
    have h1 := congrFun (congrFun hmul I) I
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hzero : ∑ J, extMat g.val I J * extMat g⁻¹.val J I = 0 :=
      Finset.sum_eq_zero fun J _ => by
        have hJ : extMat g.val I J = 0 := congrFun h0 J
        rw [hJ, zero_mul]
    linarith
  have hrow_li : ∀ I I' : KSet k n, I ≠ I' → ∀ c : ℝ,
      extMat g.val I ≠ c • extMat g.val I' := by
    intro I I' hII' c hc
    have hmul : extMat (k := k) g.val * extMat g⁻¹.val = 1 := by
      rw [← extMat_mul, show g.val * g⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel g),
        extMat_one]
    have h1 := congrFun (congrFun hmul I) I
    have h2 := congrFun (congrFun hmul I') I
    simp only [Matrix.mul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (Ne.symm hII')] at h1 h2
    have hrel : ∑ J, extMat g.val I J * extMat g⁻¹.val J I =
        c * ∑ J, extMat g.val I' J * extMat g⁻¹.val J I := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro J _
      have := congrFun hc J
      simp only [Pi.smul_apply, smul_eq_mul] at this
      rw [this]; ring
    rw [h1, h2, mul_zero] at hrel
    linarith
  have hadj : ∀ I I' : KSet k n, (I.1 ∩ I'.1).card = k - 1 →
      ∀ J1 J2 : KSet k n, 0 ≤ extMat g.val I J1 * extMat g.val I' J2 := by
    intro I I' hcard J1 J2
    rcases hrow_sign I with ⟨s1, hs1, h1⟩
    rcases hrow_sign I' with ⟨s2, hs2, h2⟩
    have hs_eq : s1 = s2 := by
      by_contra hne
      have hs2_eq : s2 = -s1 := by
        rcases hs1 with rfl | rfl <;> rcases hs2 with rfl | rfl <;> simp_all
      have hII' : I ≠ I' := by
        intro h; subst h
        rcases (show ∃ J, extMat g.val I J ≠ 0 by
          by_contra hall; push Not at hall; exact hrow_ne I (funext hall)) with ⟨J, hJ⟩
        have ha := h1 J
        have hb := h2 J
        rw [hs2_eq] at hb
        have : s1 * extMat g.val I J = 0 := by linarith
        rcases mul_eq_zero.mp this with h0 | h0
        · rcases hs1 with rfl | rfl <;> norm_num at h0
        · exact hJ h0
      let u : KSet k n → ℝ := fun J => s1 * extMat g.val I J
      let v : KSet k n → ℝ := fun J => s2 * extMat g.val I' J
      apply not_all_sign_consistent_sub u v h1 h2
      · intro c hc
        apply hrow_li I I' hII' (-c)
        ext J
        have hJ := congrFun hc J
        dsimp only [u, v, Pi.smul_apply, smul_eq_mul] at hJ ⊢
        rw [hs2_eq] at hJ
        rcases hs1 with rfl | rfl <;> linarith
      · intro hv0
        apply hrow_ne I'
        ext J
        have hJ : s2 * extMat g.val I' J = 0 := congrFun hv0 J
        change extMat g.val I' J = 0
        rcases hs2 with rfl | rfl <;> linarith
      · intro t ht K1 K2
        rcases exists_two_minor_matrix hk I I' hcard t ht with ⟨A, σ, hσ, hAGr, hminorA⟩
        have hmem : rowSpace (A * g.val) ∈ GrTnn k n := by
          rw [← actGL_rowSpace]
          exact (hg _).mp hAGr
        have hfr : Module.finrank ℝ (rowSpace (A * g.val)) = k := by
          rw [← actGL_rowSpace, finrank_actGL]
          exact hAGr.1
        have hsc := sign_consistent_of_mem_GrTnn (A * g.val) hfr hmem K1.1 K1.2 K2.1 K2.2
        have hAg : ∀ K : KSet k n, minor (A * g.val) K.1 K.2 =
            σ * (extMat g.val I K + t * extMat g.val I' K) := by
          intro K
          rw [minor_mul_right]
          have hsum : ∑ L : KSet k n, minor A L.1 L.2 * extMat g.val L K =
              minor A I.1 I.2 * extMat g.val I K + minor A I'.1 I'.2 * extMat g.val I' K := by
            rw [← Finset.sum_subset (s₁ := {I, I'}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hII']
            · intro L _ hL
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hL
              rw [hminorA L, if_neg hL.1, if_neg hL.2, zero_mul]
          rw [hsum, hminorA I, if_pos rfl, hminorA I', if_neg hII'.symm, if_pos rfl]
          ring
        rw [hAg K1, hAg K2] at hsc
        have hσ2 : σ * σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
        have hs12 : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
        have hrel : (u K1 - t * v K1) * (u K2 - t * v K2) =
            (σ * (extMat g.val I K1 + t * extMat g.val I' K1)) *
              (σ * (extMat g.val I K2 + t * extMat g.val I' K2)) := by
          dsimp only [u, v]
          rw [hs2_eq]
          calc (s1 * extMat g.val I K1 - t * (-s1 * extMat g.val I' K1)) *
                (s1 * extMat g.val I K2 - t * (-s1 * extMat g.val I' K2))
              = (s1 * s1) * ((extMat g.val I K1 + t * extMat g.val I' K1) *
                (extMat g.val I K2 + t * extMat g.val I' K2)) := by ring
            _ = (σ * σ) * ((extMat g.val I K1 + t * extMat g.val I' K1) *
                (extMat g.val I K2 + t * extMat g.val I' K2)) := by rw [hs12, hσ2]
            _ = _ := by ring
        linarith
    rw [← hs_eq] at h2
    have hs12 : s1 * s1 = 1 := by rcases hs1 with rfl | rfl <;> norm_num
    have := mul_nonneg (h1 J1) (h2 J2)
    nlinarith
  -- Johnson graph connectivity: induction on `(I.1 \ I'.1).card`
  have hsame : ∀ (m : ℕ) (I I' : KSet k n), (I.1 \ I'.1).card = m →
      ∀ s : ℝ, (s = 1 ∨ s = -1) →
      (∀ J, 0 ≤ s * extMat g.val I J) → (∀ J, 0 ≤ s * extMat g.val I' J) := by
    intro m
    induction m with
    | zero =>
      intro I I' h0 s _ hI
      have hsub : I.1 ⊆ I'.1 := Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)
      have hEq : I = I' := Subtype.ext (Finset.eq_of_subset_of_card_le hsub (by rw [I.2, I'.2]))
      subst hEq; exact hI
    | succ m ih =>
      intro I I' hm s hs hI
      have hne1 : (I.1 \ I'.1).Nonempty := Finset.card_pos.mp (by omega)
      have hne2 : (I'.1 \ I.1).Nonempty := by
        apply Finset.card_pos.mp
        have h1 := Finset.card_sdiff_add_card_inter I.1 I'.1
        have h2 := Finset.card_sdiff_add_card_inter I'.1 I.1
        rw [Finset.inter_comm] at h2
        omega
      rcases hne1 with ⟨a, ha⟩
      rcases hne2 with ⟨b, hb⟩
      have haI : a ∈ I.1 := (Finset.mem_sdiff.mp ha).1
      have haI' : a ∉ I'.1 := (Finset.mem_sdiff.mp ha).2
      have hbI' : b ∈ I'.1 := (Finset.mem_sdiff.mp hb).1
      have hbI : b ∉ I.1 := (Finset.mem_sdiff.mp hb).2
      let I1_set : Finset (Fin n) := insert b (I.1.erase a)
      have hb_not_er : b ∉ I.1.erase a := fun h => hbI (Finset.mem_of_mem_erase h)
      have hI1_card : I1_set.card = k := by
        rw [Finset.card_insert_of_notMem hb_not_er, Finset.card_erase_of_mem haI, I.2]
        omega
      let I1 : KSet k n := ⟨I1_set, hI1_card⟩
      have hinter : (I.1 ∩ I1.1).card = k - 1 := by
        have : I.1 ∩ I1_set = I.1.erase a := by
          ext x
          simp only [I1_set, Finset.mem_inter, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨hxI, rfl | ⟨hxa, _⟩⟩
            · exact absurd hxI hbI
            · exact ⟨hxa, hxI⟩
          · rintro ⟨hxa, hxI⟩
            exact ⟨hxI, Or.inr ⟨hxa, hxI⟩⟩
        change (I.1 ∩ I1_set).card = k - 1
        rw [this, Finset.card_erase_of_mem haI, I.2]
      have hI1_sign : ∀ J, 0 ≤ s * extMat g.val I1 J := by
        rcases (show ∃ J0, extMat g.val I J0 ≠ 0 by
          by_contra hall; push Not at hall; exact hrow_ne I (funext hall)) with ⟨J0, hJ0⟩
        have hpos0 : 0 < s * extMat g.val I J0 :=
          lt_of_le_of_ne (hI J0)
            (Ne.symm (mul_ne_zero (by rcases hs with rfl | rfl <;> norm_num) hJ0))
        intro J
        have hp := hadj I I1 hinter J0 J
        have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
        have : 0 ≤ (s * extMat g.val I J0) * (s * extMat g.val I1 J) := by nlinarith
        exact nonneg_of_mul_nonneg_right this hpos0
      have hsdiff : (I1.1 \ I'.1).card = m := by
        have : I1_set \ I'.1 = (I.1 \ I'.1).erase a := by
          ext x
          simp only [I1_set, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
          constructor
          · rintro ⟨rfl | ⟨hxa, hxI⟩, hxI'⟩
            · exact absurd hbI' hxI'
            · exact ⟨hxa, hxI, hxI'⟩
          · rintro ⟨hxa, hxI, hxI'⟩
            exact ⟨Or.inr ⟨hxa, hxI⟩, hxI'⟩
        change (I1_set \ I'.1).card = m
        rw [this, Finset.card_erase_of_mem ha, hm]
        omega
      exact ih I1 I' hsdiff s hs hI1_sign
  -- Pick one base `k`-subset `I0`
  have hexI0 : Nonempty (KSet k n) := by
    let e : Fin k ↪ Fin n := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hkn⟩, fun i j h =>
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    exact ⟨⟨Finset.univ.map e, by simp⟩⟩
  rcases hexI0 with ⟨I0⟩
  rcases hrow_sign I0 with ⟨ε, hε, hε0⟩
  exact ⟨ε, hε, fun I => hsame (I0.1 \ I.1).card I0 I rfl ε hε hε0⟩

/-- A nonnegative invertible matrix with nonnegative inverse is a positive monomial matrix. -/
lemma nonneg_inv_nonneg_monomial {α : Type*} [Fintype α] [DecidableEq α]
    (A B : Matrix α α ℝ) (hAB : A * B = 1) (hBA : B * A = 1)
    (hA : ∀ i j, 0 ≤ A i j) (hB : ∀ i j, 0 ≤ B i j) :
    ∃ π : Equiv.Perm α, ∀ i j, A i j ≠ 0 ↔ j = π i := by
  have hrow_ne : ∀ i, ∃ j, 0 < A i j := by
    intro i
    by_contra hall
    push Not at hall
    have h1 := congrFun (congrFun hAB i) i
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    have hz : ∑ j, A i j * B j i = 0 := Finset.sum_eq_zero fun j _ => by
      rw [le_antisymm (hall j) (hA i j), zero_mul]
    linarith
  have hrow_uniq : ∀ i j1 j2, 0 < A i j1 → 0 < A i j2 → j1 = j2 := by
    intro i j1 j2 hj1 hj2
    by_contra hne
    have hBz : ∀ j, 0 < A i j → ∀ r, r ≠ i → B j r = 0 := by
      intro j hj r hri
      have h0 := congrFun (congrFun hAB i) r
      simp only [Matrix.mul_apply, Matrix.one_apply_ne (Ne.symm hri)] at h0
      have hterm : A i j * B j r = 0 := by
        have hle := Finset.single_le_sum (fun m _ => mul_nonneg (hA i m) (hB m r))
          (Finset.mem_univ j)
        linarith [mul_nonneg (hA i j) (hB j r)]
      exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hj)
    have hB1 : ∀ r, r ≠ i → B j1 r = 0 := hBz j1 hj1
    have hB2 : ∀ r, r ≠ i → B j2 r = 0 := hBz j2 hj2
    have hB1i : 0 < B j1 i := by
      have h1 := congrFun (congrFun hBA j1) j1
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single i] at h1
      · by_contra hle
        push Not at hle
        rw [le_antisymm hle (hB j1 i), zero_mul] at h1
        linarith
      · intro r _ hri; rw [hB1 r hri, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hB2i : 0 < B j2 i := by
      have h1 := congrFun (congrFun hBA j2) j2
      simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
      rw [Finset.sum_eq_single i] at h1
      · by_contra hle
        push Not at hle
        rw [le_antisymm hle (hB j2 i), zero_mul] at h1
        linarith
      · intro r _ hri; rw [hB2 r hri, zero_mul]
      · intro h; exact absurd (Finset.mem_univ i) h
    -- Then `B j1 i * A i j2 = (B * A) j1 j2 = 0`, contradicting `B j1 i > 0` and `A i j2 > 0`!
    have h0 := congrFun (congrFun hBA j1) j2
    simp only [Matrix.mul_apply, Matrix.one_apply_ne hne] at h0
    rw [Finset.sum_eq_single i] at h0
    · linarith [mul_pos hB1i hj2]
    · intro r _ hri; rw [hB1 r hri, zero_mul]
    · intro h; exact absurd (Finset.mem_univ i) h
  choose π hπ using hrow_ne
  have hπ_inj : Function.Injective π := by
    intro i1 i2 heq
    by_contra hne
    have h0 := congrFun (congrFun hAB i1) i2
    simp only [Matrix.mul_apply, Matrix.one_apply_ne hne] at h0
    -- `B (π i1) i2 = 0` from `(A * B) i1 i2 = 0`, while `(A * B) i2 i2 = 1` needs `B (π i2) i2 > 0`
    have hterm : A i1 (π i1) * B (π i1) i2 = 0 := by
      have hle := Finset.single_le_sum (fun m _ => mul_nonneg (hA i1 m) (hB m i2))
        (Finset.mem_univ (π i1))
      linarith [mul_nonneg (hA i1 (π i1)) (hB (π i1) i2)]
    have hB0 : B (π i1) i2 = 0 := (mul_eq_zero.mp hterm).resolve_left (ne_of_gt (hπ i1))
    have h1 := congrFun (congrFun hAB i2) i2
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single (π i2)] at h1
    · rw [← heq, hB0, mul_zero] at h1; linarith
    · intro j _ hj
      have hj0 : A i2 j = 0 := by
        by_contra hne0
        exact hj (hrow_uniq i2 j (π i2) (lt_of_le_of_ne (hA i2 j) (Ne.symm hne0)) (hπ i2))
      rw [hj0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  let πe : Equiv.Perm α := Equiv.ofBijective π (Finite.injective_iff_bijective.mp hπ_inj)
  refine ⟨πe, fun i j => ⟨fun hne => ?_, fun hj => hj ▸ ne_of_gt (hπ i)⟩⟩
  exact hrow_uniq i j (π i) (lt_of_le_of_ne (hA i j) (Ne.symm hne)) (hπ i)

/-- Every `g ∈ SymGL k n` (`1 ≤ k < n`) is a monomial matrix `g_{i, j} = d_j * δ_{i, σ j}`. -/
lemma SymGL_is_monomial {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (g : GL (Fin n) ℝ) (hg : g ∈ SymGL k n) :
    ∃ (σ : Equiv.Perm (Fin n)) (d : Fin n → ℝ), (∀ j, d j ≠ 0) ∧
      ∀ i j, g.val i j = if i = σ j then d j else 0 := by
  have hg_inv : g⁻¹ ∈ SymGL k n := (SymGL k n).inv_mem hg
  rcases extMat_constant_sign hk (le_of_lt hkn) g hg with ⟨ε1, hε1, h1⟩
  rcases extMat_constant_sign hk (le_of_lt hkn) g⁻¹ hg_inv with ⟨ε2, hε2, h2⟩
  have hmul : extMat (k := k) g.val * extMat g⁻¹.val = 1 := by
    rw [← extMat_mul, show g.val * g⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel g),
      extMat_one]
  have hmul' : extMat (k := k) g⁻¹.val * extMat g.val = 1 := by
    rw [← extMat_mul, show g⁻¹.val * g.val = 1 from congrArg Units.val (inv_mul_cancel g),
      extMat_one]
  have hε_eq : ε1 = ε2 := by
    let e0 : Fin k ↪ Fin n := ⟨fun i => ⟨i.1, lt_trans i.2 hkn⟩, fun i j h =>
      Fin.ext (by simpa using congrArg Fin.val h)⟩
    let I0 : KSet k n := ⟨Finset.univ.map e0, by simp⟩
    have hdiag := congrFun (congrFun hmul I0) I0
    simp only [Matrix.mul_apply, Matrix.one_apply_eq] at hdiag
    have hnn : 0 ≤ ∑ J, (ε1 * extMat g.val I0 J) * (ε2 * extMat g⁻¹.val J I0) :=
      Finset.sum_nonneg fun J _ => mul_nonneg (h1 I0 J) (h2 J I0)
    have hrew : ∑ J, (ε1 * extMat g.val I0 J) * (ε2 * extMat g⁻¹.val J I0) =
        (ε1 * ε2) * ∑ J, extMat g.val I0 J * extMat g⁻¹.val J I0 := by
      rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro J _; ring
    rw [hrew, hdiag, mul_one] at hnn
    rcases hε1 with rfl | rfl <;> rcases hε2 with rfl | rfl <;> linarith
  subst hε_eq
  have hε2 : ε1 * ε1 = 1 := by rcases hε1 with rfl | rfl <;> norm_num
  have hAB : (ε1 • extMat (k := k) g.val) * (ε1 • extMat g⁻¹.val) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε2, one_smul, hmul]
  have hBA : (ε1 • extMat (k := k) g⁻¹.val) * (ε1 • extMat g.val) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hε2, one_smul, hmul']
  rcases nonneg_inv_nonneg_monomial _ _ hAB hBA h1 h2 with ⟨π, hπ⟩
  have hπ' : ∀ I J : KSet k n, extMat g.val I J ≠ 0 ↔ J = π I := by
    intro I J
    have hε0 : ε1 ≠ 0 := by rcases hε1 with rfl | rfl <;> norm_num
    simpa [Matrix.smul_apply, smul_eq_mul, hε0] using hπ I J
  -- Step A: For each `I : KSet k n` and `j ∉ (π I).1`, column `j` of `g[I, :]` is identically zero.
  have hcol_zero : ∀ (I : KSet k n) (j : Fin n), j ∉ (π I).1 →
      ∀ i ∈ I.1, g.val i j = 0 := by
    intro I j hj
    let J0 : KSet k n := π I
    let B : Matrix (Fin k) (Fin k) ℝ :=
      g.val.submatrix (I.1.orderEmbOfFin I.2) (J0.1.orderEmbOfFin J0.2)
    have hBdet : B.det ≠ 0 := (hπ' I J0).mpr rfl
    let uB : GL (Fin k) ℝ := Matrix.nonsingInvUnit B (isUnit_iff_ne_zero.mpr hBdet)
    let u : Fin k → ℝ := fun r => g.val (I.1.orderEmbOfFin I.2 r) j
    let w : Fin k → ℝ := uB⁻¹.val.mulVec u
    have hBw : B.mulVec w = u := by
      dsimp only [w]
      rw [Matrix.mulVec_mulVec, show B * uB⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel uB),
        Matrix.one_mulVec]
    have hw0 : ∀ c : Fin k, w c = 0 := by
      intro c
      have hupd : B.updateCol c u = B * (1 : Matrix (Fin k) (Fin k) ℝ).updateCol c w := by
        ext r col
        by_cases hcol : col = c
        · subst hcol
          simp only [Matrix.updateCol_self, Matrix.mul_apply]
          have := congrFun hBw r
          simpa [Matrix.mulVec, dotProduct] using this.symm
        · simp [Matrix.updateCol_ne hcol, Matrix.mul_apply, Matrix.one_apply]
      have hdet1 : ((1 : Matrix (Fin k) (Fin k) ℝ).updateCol c w).det = w c := by
        rw [Matrix.det_apply, Finset.sum_eq_single 1]
        · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
          rw [Finset.prod_eq_single c]
          · simp [Matrix.updateCol_self]
          · intro j _ hjc; simp [Matrix.updateCol_ne hjc]
          · intro hc; exact absurd (Finset.mem_univ c) hc
        · intro τ _ hτ
          have hex : ∃ j : Fin k, j ≠ c ∧ τ j ≠ j := by
            by_contra hall
            push Not at hall
            apply hτ
            apply Equiv.ext
            intro j
            by_cases hjc : j = c
            · rw [hjc]
              by_contra hne
              have h1 : τ (τ c) = τ c := hall (τ c) hne
              exact hne (τ.injective h1)
            · exact hall j hjc
          rcases hex with ⟨j, hjc, hτj⟩
          have h0 : ((1 : Matrix (Fin k) (Fin k) ℝ).updateCol c w) (τ j) j = 0 := by
            simp [Matrix.updateCol_ne hjc, hτj]
          have hprod0 : (∏ i : Fin k, ((1 : Matrix (Fin k) (Fin k) ℝ).updateCol c w) (τ i) i) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ j) h0
          rw [hprod0, smul_zero]
        · intro h1; exact absurd (Finset.mem_univ 1) h1
      -- And `(B.updateCol c u).det = 0` since its columns are `J' = (J0 \ {J0 c}) ∪ {j} ≠ J0`!
      let j_rem : Fin n := J0.1.orderEmbOfFin J0.2 c
      let J'_set : Finset (Fin n) := insert j (J0.1.erase j_rem)
      have hj_not : j ∉ J0.1.erase j_rem := fun h => hj (Finset.mem_of_mem_erase h)
      have hJ'_card : J'_set.card = k := by
        rw [Finset.card_insert_of_notMem hj_not,
          Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem J0.1 J0.2 c), J0.2]
        omega
      let J' : KSet k n := ⟨J'_set, hJ'_card⟩
      have hJ'_ne : J' ≠ J0 := by
        intro h
        have hjJ0 : j ∈ J0.1 := by rw [← h]; exact Finset.mem_insert_self j _
        exact hj hjJ0
      have hJ'_det : extMat g.val I J' = 0 := by
        by_contra hne; exact hJ'_ne ((hπ' I J').mp hne)
      let fcol : Fin k → Fin n := fun col => if col = c then j else J0.1.orderEmbOfFin J0.2 col
      have hfcol_mem : ∀ col, fcol col ∈ Set.range (J'.1.orderEmbOfFin J'.2) := by
        intro col
        rw [Finset.range_orderEmbOfFin]
        dsimp only [fcol, J', J'_set]
        split_ifs with h
        · exact Finset.mem_insert_self j _
        · exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr
            ⟨fun heq => h ((J0.1.orderEmbOfFin J0.2).injective heq),
              Finset.orderEmbOfFin_mem J0.1 J0.2 col⟩)
      have hfcol_inj : Function.Injective fcol := by
        intro c1 c2 h
        dsimp only [fcol] at h
        split_ifs at h with h1 h2
        · exact h1.trans h2.symm
        · exact absurd (h ▸ Finset.orderEmbOfFin_mem J0.1 J0.2 c2) hj
        · exact absurd (h.symm ▸ Finset.orderEmbOfFin_mem J0.1 J0.2 c1) hj
        · exact (J0.1.orderEmbOfFin J0.2).injective h
      choose τ hτ using hfcol_mem
      have hτ_inj : Function.Injective τ := fun c1 c2 h => hfcol_inj (by rw [← hτ c1, ← hτ c2, h])
      let τe : Equiv.Perm (Fin k) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
      have hBupd_sub : B.updateCol c u =
          (g.val.submatrix (I.1.orderEmbOfFin I.2) (J'.1.orderEmbOfFin J'.2)).submatrix id τe := by
        ext r col
        simp only [Matrix.submatrix_apply, id_eq]
        have hf : fcol col = J'.1.orderEmbOfFin J'.2 (τe col) := (hτ col).symm
        dsimp only [fcol] at hf
        by_cases hcol : col = c
        · subst hcol
          simp only [↓reduceIte] at hf
          simp [Matrix.updateCol_self, u, hf]
        · simp only [hcol, ↓reduceIte] at hf
          simp [Matrix.updateCol_ne hcol, B, hf]
      have hBupd_det : (B.updateCol c u).det = 0 := by
        rw [hBupd_sub, Matrix.det_permute']
        change (Equiv.Perm.sign τe : ℝ) * extMat g.val I J' = 0
        rw [hJ'_det, mul_zero]
      rw [hupd, Matrix.det_mul, hdet1] at hBupd_det
      exact (mul_eq_zero.mp hBupd_det).resolve_left hBdet
    have hu0 : u = 0 := by
      rw [← hBw, show w = 0 from funext hw0, Matrix.mulVec_zero]
    intro i hi
    have hi_mem : i ∈ Set.range (I.1.orderEmbOfFin I.2) := by
      rw [Finset.range_orderEmbOfFin]; exact hi
    rcases hi_mem with ⟨r, rfl⟩
    exact congrFun hu0 r
  -- Step B: Extract a nonzero diagonal permutation `ρ` from `det g ≠ 0`.
  have hgdet : g.val.det ≠ 0 := by
    intro h0
    have h1 : (g.val * g⁻¹.val).det = 1 := by
      rw [show g.val * g⁻¹.val = 1 from congrArg Units.val (mul_inv_cancel g), Matrix.det_one]
    rw [Matrix.det_mul, h0, zero_mul] at h1
    norm_num at h1
  have hex_perm : ∃ σ : Equiv.Perm (Fin n), ∀ j : Fin n, g.val (σ j) j ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hgdet
    rw [Matrix.det_apply]
    apply Finset.sum_eq_zero
    intro σ _
    rcases hall σ with ⟨j, hj⟩
    have hprod0 : (∏ i : Fin n, g.val (σ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) hj
    rw [hprod0, smul_zero]
  rcases hex_perm with ⟨σ, hσ⟩
  -- Step C: Show `g.val i j = 0` whenever `i ≠ σ j`!
  have hoff : ∀ i j : Fin n, i ≠ σ j → g.val i j = 0 := by
    intro i0 j0 hne
    by_contra hg0
    let i1 : Fin n := σ j0
    have hi01 : i0 ≠ i1 := hne
    have hrem_card : ((Finset.univ.erase i0).erase i1).card = n - 2 := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hi01.symm, Finset.mem_univ i1⟩),
        Finset.card_erase_of_mem (Finset.mem_univ i0), Finset.card_fin]
      omega
    have hk_le : k - 1 ≤ ((Finset.univ.erase i0).erase i1).card := by omega
    rcases Finset.exists_subset_card_eq hk_le with ⟨K, hKsub, hKcard⟩
    have hi0K : i0 ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hKsub h))).1 rfl
    have hi1K : i1 ∉ K := fun h => (Finset.mem_erase.mp (hKsub h)).1 rfl
    let I : KSet k n := ⟨insert i0 K, by rw [Finset.card_insert_of_notMem hi0K, hKcard]; omega⟩
    let cols : Finset (Fin n) := insert j0 (I.1.image σ.symm)
    have hcols_sub : cols ⊆ (π I).1 := by
      intro j hj
      by_contra hnot
      simp only [cols, Finset.mem_insert, Finset.mem_image] at hj
      rcases hj with rfl | ⟨i, hiI, rfl⟩
      · exact hg0 (hcol_zero I j hnot i0 (Finset.mem_insert_self i0 K))
      · exact hσ (σ.symm i) (by simpa using hcol_zero I (σ.symm i) hnot i hiI)
    have hj0_not : j0 ∉ I.1.image σ.symm := by
      intro h
      rcases Finset.mem_image.mp h with ⟨i, hiI, hi_eq⟩
      have hi_i1 : i = i1 := by
        have := congrArg σ hi_eq
        simpa [i1] using this
      rw [hi_i1] at hiI
      rcases Finset.mem_insert.mp hiI with h0 | hK
      · exact hi01 h0.symm
      · exact hi1K hK
    have hcols_card : cols.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hj0_not,
        Finset.card_image_of_injective _ σ.symm.injective, I.2]
    have hle := Finset.card_le_card hcols_sub
    rw [hcols_card, (π I).2] at hle
    omega
  refine ⟨σ, fun j => g.val (σ j) j, hσ, fun i j => ?_⟩
  by_cases h : i = σ j
  · subst h; simp
  · simp [h, hoff i j h]



/-- Pairwise order-sign of a function `f` on two elements `a, b`. -/
def pairSign {α : Type*} [LinearOrder α] (f : α → α) (a b : α) : ℝ :=
  if (a < b ↔ f a < f b) then 1 else -1

lemma pairSign_comm {α : Type*} [LinearOrder α] (f : α → α) (hf : Function.Injective f)
    {a b : α} (hab : a ≠ b) : pairSign f a b = pairSign f b a := by
  unfold pairSign
  rcases lt_or_gt_of_ne hab with h | h <;>
    rcases lt_or_gt_of_ne (hf.ne hab) with h' | h' <;>
    simp [h, h', not_lt_of_gt h, not_lt_of_gt h']

lemma pairSign_sq {α : Type*} [LinearOrder α] (f : α → α) (a b : α) :
    pairSign f a b * pairSign f a b = 1 := by
  unfold pairSign; split_ifs <;> norm_num

/-- Sign of a permutation on `Fin k` as the product of inversion signs over `i < j`. -/
lemma sign_perm_eq_prod_pairSign {k : ℕ} (τ : Equiv.Perm (Fin k)) :
    (Equiv.Perm.sign τ : ℝ) =
      ∏ p ∈ (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin k × Fin k => p.1 < p.2),
        if τ p.1 < τ p.2 then (1 : ℝ) else -1 := by
  let S : Finset (Fin k × Fin k) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin k × Fin k => p.1 < p.2)
  have hv1 : (Matrix.vandermonde (fun i : Fin k => (i : ℝ))).det =
      ∏ p ∈ S, ((p.2 : ℝ) - (p.1 : ℝ)) := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j; simp [Finset.mem_Ioi]
  have hv2 : (Matrix.vandermonde (fun i : Fin k => (τ i : ℝ))).det =
      ∏ p ∈ S, ((τ p.2 : ℝ) - (τ p.1 : ℝ)) := by
    rw [Matrix.det_vandermonde]
    rw [Finset.prod_filter, Finset.prod_product]
    apply Finset.prod_congr rfl
    intro i _
    rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    apply Finset.prod_congr _ (fun _ _ => rfl)
    ext j; simp [Finset.mem_Ioi]
  have hperm : (Matrix.vandermonde (fun i : Fin k => (τ i : ℝ))).det =
      (Equiv.Perm.sign τ : ℝ) * (Matrix.vandermonde (fun i : Fin k => (i : ℝ))).det := by
    have hsub : Matrix.vandermonde (fun i : Fin k => (τ i : ℝ)) =
        (Matrix.vandermonde (fun i : Fin k => (i : ℝ))).submatrix τ id := by
      ext i j; simp [Matrix.vandermonde_apply]
    rw [hsub, Matrix.det_permute]
  have hpos : 0 < ∏ p ∈ S, ((p.2 : ℝ) - (p.1 : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact sub_pos.mpr (Nat.cast_lt.mpr hlt)
  have habs_eq : ∏ p ∈ S, |(τ p.2 : ℝ) - (τ p.1 : ℝ)| = ∏ p ∈ S, ((p.2 : ℝ) - (p.1 : ℝ)) := by
    let ψ : Fin k × Fin k → Fin k × Fin k := fun p => (min (τ p.1) (τ p.2), max (τ p.1) (τ p.2))
    apply Finset.prod_bij (fun p _ => ψ p)
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : τ p.1 ≠ τ p.2 := τ.injective.ne (ne_of_lt hlt)
      simp only [S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, ψ]
      rcases lt_or_gt_of_ne hne with h | h
      · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
      · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
    · intro p1 hp1 p2 hp2 hψ
      have hlt1 : p1.1 < p1.2 := (Finset.mem_filter.mp hp1).2
      have hlt2 : p2.1 < p2.2 := (Finset.mem_filter.mp hp2).2
      have hmin : min (τ p1.1) (τ p1.2) = min (τ p2.1) (τ p2.2) := congrArg Prod.fst hψ
      have hmax : max (τ p1.1) (τ p1.2) = max (τ p2.1) (τ p2.2) := congrArg Prod.snd hψ
      rcases lt_or_gt_of_ne (τ.injective.ne (ne_of_lt hlt1)) with h1 | h1 <;>
        rcases lt_or_gt_of_ne (τ.injective.ne (ne_of_lt hlt2)) with h2 | h2
      · rw [min_eq_left (le_of_lt h1), min_eq_left (le_of_lt h2)] at hmin
        rw [max_eq_right (le_of_lt h1), max_eq_right (le_of_lt h2)] at hmax
        exact Prod.ext (τ.injective hmin) (τ.injective hmax)
      · rw [min_eq_left (le_of_lt h1), min_eq_right (le_of_lt h2)] at hmin
        rw [max_eq_right (le_of_lt h1), max_eq_left (le_of_lt h2)] at hmax
        have ha : p1.1 = p2.2 := τ.injective hmin
        have hb : p1.2 = p2.1 := τ.injective hmax
        omega
      · rw [min_eq_right (le_of_lt h1), min_eq_left (le_of_lt h2)] at hmin
        rw [max_eq_left (le_of_lt h1), max_eq_right (le_of_lt h2)] at hmax
        have ha : p1.2 = p2.1 := τ.injective hmin
        have hb : p1.1 = p2.2 := τ.injective hmax
        omega
      · rw [min_eq_right (le_of_lt h1), min_eq_right (le_of_lt h2)] at hmin
        rw [max_eq_left (le_of_lt h1), max_eq_left (le_of_lt h2)] at hmax
        exact Prod.ext (τ.injective hmax) (τ.injective hmin)
    · intro q hq
      have hlt : q.1 < q.2 := (Finset.mem_filter.mp hq).2
      let a := min (τ.symm q.1) (τ.symm q.2)
      let b := max (τ.symm q.1) (τ.symm q.2)
      have hne : τ.symm q.1 ≠ τ.symm q.2 := τ.symm.injective.ne (ne_of_lt hlt)
      have hab : a < b := by
        dsimp only [a, b]
        rcases lt_or_gt_of_ne hne with h | h
        · rwa [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h)]
        · rwa [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h)]
      refine ⟨(a, b), by simp [S, hab], ?_⟩
      dsimp only [ψ, a, b]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
          τ.apply_symm_apply, τ.apply_symm_apply,
          min_eq_left (le_of_lt hlt), max_eq_right (le_of_lt hlt)]
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
          τ.apply_symm_apply, τ.apply_symm_apply,
          min_eq_right (le_of_lt hlt), max_eq_left (le_of_lt hlt)]
    · intro p hp
      have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
      have hne : τ p.1 ≠ τ p.2 := τ.injective.ne (ne_of_lt hlt)
      dsimp only [ψ]
      rcases lt_or_gt_of_ne hne with h | h
      · rw [min_eq_left (le_of_lt h), max_eq_right (le_of_lt h),
          abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
      · rw [min_eq_right (le_of_lt h), max_eq_left (le_of_lt h),
          abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h)), neg_sub]
  have hfactor : ∏ p ∈ S, ((τ p.2 : ℝ) - (τ p.1 : ℝ)) =
      (∏ p ∈ S, if τ p.1 < τ p.2 then (1 : ℝ) else -1) *
        ∏ p ∈ S, |(τ p.2 : ℝ) - (τ p.1 : ℝ)| := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hne : τ p.1 ≠ τ p.2 := τ.injective.ne (ne_of_lt hlt)
    rcases lt_or_gt_of_ne hne with h | h
    · rw [if_pos h, one_mul, abs_of_pos (sub_pos.mpr (Nat.cast_lt.mpr h))]
    · rw [if_neg (not_lt_of_gt h), abs_of_neg (sub_neg.mpr (Nat.cast_lt.mpr h))]; ring
  rw [hv2, hv1] at hperm
  rw [hfactor, habs_eq] at hperm
  exact mul_right_cancel₀ (ne_of_gt hpos) hperm.symm

/-- Kernel-decidable 4-element dihedral criterion on `Fin 4`. -/
def cycAdj4 (x y : Fin 4) : Bool :=
  (y - x == 1) || (x - y == 1)

def pairSign4 (a b c d : Fin 4) : Int :=
  if (decide (a < b) == decide (c < d)) then 1 else -1

def checkFin4Tuple (f0 f1 f2 f3 : Fin 4) : Bool :=
  if (f0 == f1) || (f0 == f2) || (f0 == f3) || (f1 == f2) || (f1 == f3) || (f2 == f3) then true
  else if (pairSign4 0 2 f0 f2 * pairSign4 0 3 f0 f3 * pairSign4 1 2 f1 f2 *
      pairSign4 1 3 f1 f3 == 1) &&
    (pairSign4 0 1 f0 f1 * pairSign4 0 3 f0 f3 * pairSign4 2 1 f2 f1 *
      pairSign4 2 3 f2 f3 == 1) &&
    (pairSign4 0 1 f0 f1 * pairSign4 0 2 f0 f2 * pairSign4 3 1 f3 f1 *
      pairSign4 3 2 f3 f2 == 1)
  then cycAdj4 f0 f1 && cycAdj4 f1 f2 && cycAdj4 f2 f3 && cycAdj4 f3 f0
  else true

lemma checkFin4_all :
    (List.finRange 4).all (fun f0 =>
      (List.finRange 4).all (fun f1 =>
        (List.finRange 4).all (fun f2 =>
          (List.finRange 4).all (fun f3 => checkFin4Tuple f0 f1 f2 f3)))) = true := by
  decide

lemma fin4_dihedral_adj (f0 f1 f2 f3 : Fin 4)
    (h01 : f0 ≠ f1) (h02 : f0 ≠ f2) (h03 : f0 ≠ f3)
    (h12 : f1 ≠ f2) (h13 : f1 ≠ f3) (h23 : f2 ≠ f3)
    (e1 : pairSign4 0 2 f0 f2 * pairSign4 0 3 f0 f3 * pairSign4 1 2 f1 f2 *
      pairSign4 1 3 f1 f3 = 1)
    (e2 : pairSign4 0 1 f0 f1 * pairSign4 0 3 f0 f3 * pairSign4 2 1 f2 f1 *
      pairSign4 2 3 f2 f3 = 1)
    (e3 : pairSign4 0 1 f0 f1 * pairSign4 0 2 f0 f2 * pairSign4 3 1 f3 f1 *
      pairSign4 3 2 f3 f2 = 1) :
    cycAdj4 f0 f1 = true ∧ cycAdj4 f1 f2 = true ∧ cycAdj4 f2 f3 = true ∧
      cycAdj4 f3 f0 = true := by
  have hall := checkFin4_all
  rw [List.all_eq_true] at hall
  have h1 := hall f0 (List.mem_finRange f0)
  rw [List.all_eq_true] at h1
  have h2 := h1 f1 (List.mem_finRange f1)
  rw [List.all_eq_true] at h2
  have h3 := h2 f2 (List.mem_finRange f2)
  rw [List.all_eq_true] at h3
  have h4 := h3 f3 (List.mem_finRange f3)
  simp only [checkFin4Tuple, beq_iff_eq, Bool.or_eq_true, Bool.and_eq_true,
    h01, h02, h03, h12, h13, h23, or_self, ↓reduceIte, e1, e2, e3, and_self] at h4
  exact ⟨h4.1.1.1, h4.1.1.2, h4.1.2, h4.2⟩

/-- Parity of inversions removed when deleting one element `r` from `Fin n`. -/
lemma inv_erase_parity {n : ℕ} (σ : Equiv.Perm (Fin n)) (r : Fin n) :
    (∏ p ∈ ((Finset.univ.erase r) ×ˢ (Finset.univ.erase r)).filter
        (fun p : Fin n × Fin n => p.1 < p.2),
        if σ p.1 < σ p.2 then (1 : ℝ) else -1) =
      (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (r.1 + (σ r).1) := by
  let S : Finset (Fin n × Fin n) :=
    (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin n × Fin n => p.1 < p.2)
  let Sr : Finset (Fin n × Fin n) :=
    ((Finset.univ.erase r) ×ˢ (Finset.univ.erase r)).filter
      (fun p : Fin n × Fin n => p.1 < p.2)
  let T1 : Finset (Fin n × Fin n) := S.filter (fun p => p.2 = r)
  let T2 : Finset (Fin n × Fin n) := S.filter (fun p => p.1 = r)
  have hS_part : S = Sr ∪ (T1 ∪ T2) := by
    ext ⟨a, b⟩
    simp only [S, Sr, T1, T2, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
      Finset.mem_univ, Finset.mem_erase, true_and, and_true]
    constructor
    · intro hab
      by_cases ha : a = r
      · exact Or.inr (Or.inr ⟨hab, ha⟩)
      · by_cases hb : b = r
        · exact Or.inr (Or.inl ⟨hab, hb⟩)
        · exact Or.inl ⟨⟨ha, hb⟩, hab⟩
    · rintro (⟨_, hab⟩ | ⟨hab, _⟩ | ⟨hab, _⟩) <;> exact hab
  have hdisj1 : Disjoint Sr (T1 ∪ T2) := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ hSr hT
    simp only [Sr, Finset.mem_filter, Finset.mem_product, Finset.mem_erase] at hSr
    simp only [T1, T2, Finset.mem_union, Finset.mem_filter] at hT
    rcases hT with ⟨_, hb⟩ | ⟨_, ha⟩
    · exact hSr.1.2.1 hb
    · exact hSr.1.1.1 ha
  have hdisj2 : Disjoint T1 T2 := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [T1, T2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at h1 h2
    exact ne_of_lt h1.1 (h2.2.trans h1.2.symm)
  have hsign : (Equiv.Perm.sign σ : ℝ) =
      (∏ p ∈ Sr, if σ p.1 < σ p.2 then (1 : ℝ) else -1) *
      ((∏ p ∈ T1, if σ p.1 < σ p.2 then (1 : ℝ) else -1) *
       (∏ p ∈ T2, if σ p.1 < σ p.2 then (1 : ℝ) else -1)) := by
    rw [sign_perm_eq_prod_pairSign]
    change ∏ p ∈ S, _ = _
    rw [hS_part, Finset.prod_union hdisj1, Finset.prod_union hdisj2]
  let X : Finset (Fin n) := Finset.univ.filter (fun a => a < r ∧ σ a < σ r)
  let Y : Finset (Fin n) := Finset.univ.filter (fun a => a < r ∧ σ r < σ a)
  let Z : Finset (Fin n) := Finset.univ.filter (fun b => r < b ∧ σ b < σ r)
  have hXY : X.card + Y.card = r.1 := by
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [X, Y, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2.2 h2.2.2
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : X ∪ Y = Finset.Iio r := by
      ext a
      simp only [X, Y, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_Iio]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
      · intro har
        rcases lt_or_gt_of_ne (σ.injective.ne (ne_of_lt har)) with h | h
        · exact Or.inl ⟨har, h⟩
        · exact Or.inr ⟨har, h⟩
    rw [hu, Fin.card_Iio]
  have hXZ : X.card + Z.card = (σ r).1 := by
    have hdisj : Disjoint X Z := by
      rw [Finset.disjoint_left]
      intro a h1 h2
      simp only [X, Z, Finset.mem_filter] at h1 h2
      exact lt_asymm h1.2.1 h2.2.1
    rw [← Finset.card_union_of_disjoint hdisj]
    have hu : X ∪ Z = Finset.univ.filter (fun a : Fin n => σ a < σ r) := by
      ext a
      simp only [X, Z, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩) <;> exact h
      · intro hlt
        have hne : a ≠ r := fun h => ne_of_lt hlt (congrArg σ h)
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ⟨h, hlt⟩
        · exact Or.inr ⟨h, hlt⟩
    rw [hu]
    have himg : (Finset.univ.filter (fun a : Fin n => σ a < σ r)).image σ = Finset.Iio (σ r) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨a, ha, rfl⟩; exact ha
      · intro hy; exact ⟨σ⁻¹ y, by simpa using hy, by simp⟩
    rw [← Finset.card_image_of_injective _ σ.injective, himg, Fin.card_Iio]
  have hT1 : (∏ p ∈ T1, if σ p.1 < σ p.2 then (1 : ℝ) else -1) = (-1 : ℝ) ^ Y.card := by
    have hbij : ∏ p ∈ T1, (if σ p.1 < σ p.2 then (1 : ℝ) else -1) =
        ∏ a ∈ Finset.univ.filter (fun a : Fin n => a < r),
          (if σ a < σ r then (1 : ℝ) else -1) := by
      apply Finset.prod_bij (fun p _ => p.1)
      · intro p hp
        simp only [T1, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro p1 hp1 p2 hp2 h
        simp only [T1, Finset.mem_filter] at hp1 hp2
        exact Prod.ext h (hp1.2.trans hp2.2.symm)
      · intro a ha
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
        exact ⟨(a, r), by simp [T1, S, ha], rfl⟩
      · intro p hp
        simp only [T1, Finset.mem_filter] at hp
        rw [hp.2]
    rw [hbij, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2
    ext a
    simp only [Y, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨har, hnot⟩
      exact ⟨har, lt_of_le_of_ne (le_of_not_gt hnot) (σ.injective.ne (ne_of_gt har))⟩
    · rintro ⟨har, hgt⟩
      exact ⟨har, not_lt_of_gt hgt⟩
  have hT2 : (∏ p ∈ T2, if σ p.1 < σ p.2 then (1 : ℝ) else -1) = (-1 : ℝ) ^ Z.card := by
    have hbij : ∏ p ∈ T2, (if σ p.1 < σ p.2 then (1 : ℝ) else -1) =
        ∏ b ∈ Finset.univ.filter (fun b : Fin n => r < b),
          (if σ r < σ b then (1 : ℝ) else -1) := by
      apply Finset.prod_bij (fun p _ => p.2)
      · intro p hp
        simp only [T2, S, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
        exact hp.2 ▸ hp.1
      · intro p1 hp1 p2 hp2 h
        simp only [T2, Finset.mem_filter] at hp1 hp2
        exact Prod.ext (hp1.2.trans hp2.2.symm) h
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact ⟨(r, b), by simp [T2, S, hb], rfl⟩
      · intro p hp
        simp only [T2, Finset.mem_filter] at hp
        rw [hp.2]
    rw [hbij, Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
    congr 2
    ext b
    simp only [Z, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hrb, hnot⟩
      exact ⟨hrb, lt_of_le_of_ne (le_of_not_gt hnot) (σ.injective.ne (ne_of_gt hrb))⟩
    · rintro ⟨hrb, hlt⟩
      exact ⟨hrb, not_lt_of_gt hlt⟩
  have hpow : (-1 : ℝ) ^ Y.card * (-1 : ℝ) ^ Z.card = (-1 : ℝ) ^ (r.1 + (σ r).1) := by
    have hpar : Y.card + Z.card + 2 * X.card = r.1 + (σ r).1 := by omega
    rw [← hpar, pow_add, pow_add, pow_mul]
    norm_num
  rw [hT1, hT2, hpow] at hsign
  have hsq : ((-1 : ℝ) ^ (r.1 + (σ r).1)) * ((-1 : ℝ) ^ (r.1 + (σ r).1)) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc (∏ p ∈ Sr, if σ p.1 < σ p.2 then (1 : ℝ) else -1)
      = (∏ p ∈ Sr, if σ p.1 < σ p.2 then (1 : ℝ) else -1) *
          (((-1 : ℝ) ^ (r.1 + (σ r).1)) * ((-1 : ℝ) ^ (r.1 + (σ r).1))) := by rw [hsq, mul_one]
    _ = ((∏ p ∈ Sr, if σ p.1 < σ p.2 then (1 : ℝ) else -1) * (-1 : ℝ) ^ (r.1 + (σ r).1)) *
          (-1 : ℝ) ^ (r.1 + (σ r).1) := by ring
    _ = (Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (r.1 + (σ r).1) := by rw [← hsign]

/-- Helper: strictly increasing 4-tuple determines `orderEmbOfFin`. -/
lemma orderEmbOfFin_four {n : ℕ} (T : Finset (Fin n)) (hT : T.card = 4)
    (q0 q1 q2 q3 : Fin n) (hTeq : T = {q0, q1, q2, q3})
    (h01 : q0 < q1) (h12 : q1 < q2) (h23 : q2 < q3) :
    T.orderEmbOfFin hT 0 = q0 ∧ T.orderEmbOfFin hT 1 = q1 ∧
    T.orderEmbOfFin hT 2 = q2 ∧ T.orderEmbOfFin hT 3 = q3 := by
  let g : Fin 4 → Fin n := fun r => match r with | 0 => q0 | 1 => q1 | 2 => q2 | 3 => q3
  have hg_mono : StrictMono g := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> dsimp only [g] at *
    all_goals first
      | exact absurd hab (by decide)
      | exact h01
      | exact h12
      | exact h23
      | exact lt_trans h01 h12
      | exact lt_trans h12 h23
      | exact lt_trans (lt_trans h01 h12) h23
  let emb : Fin 4 ↪o Fin n := OrderEmbedding.ofStrictMono g hg_mono
  have hmem : ∀ r : Fin 4, emb r ∈ T := by
    intro r
    rw [hTeq]
    fin_cases r <;> simp [emb, g]
  have heq := (Finset.orderEmbOfFin_unique hT hmem emb.strictMono).symm
  exact ⟨congrFun heq 0, congrFun heq 1, congrFun heq 2, congrFun heq 3⟩

lemma fin4_adj_of_no_between (ri rj : Fin 4) (hlt : ri < rj)
    (hno : ∀ r : Fin 4, ¬(ri < r ∧ r < rj)) : cycAdj4 ri rj = true := by
  fin_cases ri <;> fin_cases rj
  all_goals first
    | exact absurd hlt (by decide)
    | decide
    | exact absurd ⟨by decide, by decide⟩ (hno 1)
    | exact absurd ⟨by decide, by decide⟩ (hno 2)

lemma fin4_cyc_map (f : Fin 4 → Fin 4)
    (h : cycAdj4 (f 0) (f 1) = true ∧ cycAdj4 (f 1) (f 2) = true ∧
      cycAdj4 (f 2) (f 3) = true ∧ cycAdj4 (f 3) (f 0) = true)
    (ri rj : Fin 4) (hcyc : cycAdj4 ri rj = true) : cycAdj4 (f ri) (f rj) = true := by
  have hcomm : ∀ a b : Fin 4, cycAdj4 a b = cycAdj4 b a := by decide
  fin_cases ri <;> fin_cases rj
  all_goals first
    | exact absurd hcyc (by decide)
    | exact h.1
    | exact h.2.1
    | exact h.2.2.1
    | exact h.2.2.2
    | exact (hcomm _ _).trans h.1
    | exact (hcomm _ _).trans h.2.1
    | exact (hcomm _ _).trans h.2.2.1
    | exact (hcomm _ _).trans h.2.2.2

/-- Any permutation of `Fin (m + 1)` (`m ≥ 3`) satisfying the 4-element `pairSign` identity is
dihedral (a rotation or reflection of `ZMod (m + 1)`). -/
lemma perm_zmod_dihedral_of_four_pairSign {m : ℕ} (hm : 3 ≤ m) (σ : Equiv.Perm (Fin (m + 1)))
    (h4 : ∀ a b c d : Fin (m + 1), a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      pairSign σ a c * pairSign σ a d * pairSign σ b c * pairSign σ b d = 1) :
    ∃ (a : ZMod (m + 1)),
      (∀ x : Fin (m + 1), ZMod.finEquiv (m + 1) (σ x) = ZMod.finEquiv (m + 1) x - a) ∨
      (∀ x : Fin (m + 1), ZMod.finEquiv (m + 1) (σ x) = a - ZMod.finEquiv (m + 1) x) := by
  have : Fact (1 < m + 1) := ⟨by omega⟩
  let e : Fin (m + 1) ≃+* ZMod (m + 1) := ZMod.finEquiv (m + 1)
  let σz : Equiv.Perm (ZMod (m + 1)) := e.toEquiv.symm.trans (σ.trans e.toEquiv)
  have hσz : ∀ x : Fin (m + 1), σz (e x) = e (σ x) := fun x => by simp [σz]
  have hval_e : ∀ w : Fin (m + 1), (e w).val = w.1 := fun w => rfl
  have htwo_ne : (2 : ZMod (m + 1)) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod (m + 1)) = 0 := by simpa using h2
    have hval := congrArg ZMod.val h2'
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < m + 1)] at hval
    omega
  have hone_ne : (1 : ZMod (m + 1)) ≠ 0 := by
    intro h1
    have hval := congrArg ZMod.val h1
    rw [ZMod.val_zero, ZMod.val_one] at hval
    omega
  -- Step 1: `σz` maps every cyclically adjacent pair `(z, z + 1)` to a cyclically adjacent pair.
  have hadj : ∀ z : ZMod (m + 1), σz (z + 1) = σz z + 1 ∨ σz (z + 1) = σz z - 1 := by
    intro z
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨hnp, hnm⟩
    let i : Fin (m + 1) := e.symm z
    let j : Fin (m + 1) := e.symm (z + 1)
    let x : ZMod (m + 1) := σz z
    let y : ZMod (m + 1) := σz (z + 1)
    have hxy : x ≠ y := fun h => hone_ne (by
      have := σz.injective h.symm
      exact add_left_cancel (this.trans (add_zero z).symm))
    have hx_xp : x ≠ x + 1 := fun h => hone_ne (add_left_cancel (h.symm.trans (add_zero x).symm))
    have hx_xm : x ≠ x - 1 := fun h => hone_ne (sub_eq_zero.mp (by
      have : x - 1 = x := h.symm
      linear_combination -this))
    have hxp_xm : x + 1 ≠ x - 1 := fun h => htwo_ne (by linear_combination h)
    let px : Fin (m + 1) := e.symm x
    let py : Fin (m + 1) := e.symm y
    let pp : Fin (m + 1) := e.symm (x + 1)
    let pm : Fin (m + 1) := e.symm (x - 1)
    have hσi : σ i = px := by
      apply e.injective
      change e (σ (e.symm z)) = e (e.symm x)
      rw [← hσz, e.apply_symm_apply, e.apply_symm_apply]
    have hσj : σ j = py := by
      apply e.injective
      change e (σ (e.symm (z + 1))) = e (e.symm y)
      rw [← hσz, e.apply_symm_apply, e.apply_symm_apply]
    let u : Fin (m + 1) := σ.symm pp
    let v : Fin (m + 1) := σ.symm pm
    have hσu : σ u = pp := σ.apply_symm_apply pp
    have hσv : σ v = pm := σ.apply_symm_apply pm
    have hpx_py : px ≠ py := e.symm.injective.ne hxy
    have hpx_pp : px ≠ pp := e.symm.injective.ne hx_xp
    have hpx_pm : px ≠ pm := e.symm.injective.ne hx_xm
    have hpy_pp : py ≠ pp := e.symm.injective.ne hnp
    have hpy_pm : py ≠ pm := e.symm.injective.ne hnm
    have hpp_pm : pp ≠ pm := e.symm.injective.ne hxp_xm
    have hij : i ≠ j := fun h => hpx_py (by rw [← hσi, ← hσj, h])
    have hiu : i ≠ u := fun h => hpx_pp (by rw [← hσi, ← hσu, h])
    have hiv : i ≠ v := fun h => hpx_pm (by rw [← hσi, ← hσv, h])
    have hju : j ≠ u := fun h => hpy_pp (by rw [← hσj, ← hσu, h])
    have hjv : j ≠ v := fun h => hpy_pm (by rw [← hσj, ← hσv, h])
    have huv : u ≠ v := fun h => hpp_pm (by rw [← hσu, ← hσv, h])
    let S : Finset (Fin (m + 1)) := {i, j, u, v}
    let T : Finset (Fin (m + 1)) := {px, py, pp, pm}
    have hS : S.card = 4 := by
      simp [S, Finset.card_insert_of_notMem, hij, hiu, hiv, hju, hjv, huv]
    have hT : T.card = 4 := by
      simp [T, Finset.card_insert_of_notMem, hpx_py, hpx_pp, hpx_pm, hpy_pp, hpy_pm, hpp_pm]
    let oS := S.orderEmbOfFin hS
    let oT := T.orderEmbOfFin hT
    have hσS : ∀ r : Fin 4, σ (oS r) ∈ Set.range oT := by
      intro r
      rw [Finset.range_orderEmbOfFin, Finset.mem_coe]
      have hr : oS r ∈ S := Finset.orderEmbOfFin_mem S hS r
      simp only [S, T, Finset.mem_insert, Finset.mem_singleton] at hr ⊢
      rcases hr with h | h | h | h <;> rw [h]
      · exact Or.inl hσi
      · exact Or.inr (Or.inl hσj)
      · exact Or.inr (Or.inr (Or.inl hσu))
      · exact Or.inr (Or.inr (Or.inr hσv))
    choose f hf using hσS
    have hf_inj : Function.Injective f := fun r1 r2 h =>
      oS.injective (σ.injective (by rw [← hf r1, ← hf r2, h]))
    have hps : ∀ a b : Fin 4, (pairSign4 a b (f a) (f b) : ℝ) = pairSign σ (oS a) (oS b) := by
      intro a b
      unfold pairSign4 pairSign
      have h1 : (a < b ↔ oS a < oS b) := oS.lt_iff_lt.symm
      have h2 : (f a < f b ↔ σ (oS a) < σ (oS b)) := by rw [← hf a, ← hf b]; exact oT.lt_iff_lt.symm
      by_cases hab : a < b <;> by_cases hfab : f a < f b <;>
        simp [hab, hfab, h1.mp, h2.mp, mt h1.mpr, mt h2.mpr]
    have heq4 : ∀ a b c d : Fin 4, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
        pairSign4 a c (f a) (f c) * pairSign4 a d (f a) (f d) *
        pairSign4 b c (f b) (f c) * pairSign4 b d (f b) (f d) = 1 := by
      intro a b c d h1 h2 h3 h4' h5 h6
      have hR : ((pairSign4 a c (f a) (f c) * pairSign4 a d (f a) (f d) *
          pairSign4 b c (f b) (f c) * pairSign4 b d (f b) (f d) : Int) : ℝ) = 1 := by
        push_cast
        rw [hps, hps, hps, hps]
        exact h4 (oS a) (oS b) (oS c) (oS d) (oS.injective.ne h1) (oS.injective.ne h2)
          (oS.injective.ne h3) (oS.injective.ne h4') (oS.injective.ne h5) (oS.injective.ne h6)
      exact_mod_cast hR
    have hadj4 := fin4_dihedral_adj (f 0) (f 1) (f 2) (f 3)
      (hf_inj.ne (by decide)) (hf_inj.ne (by decide)) (hf_inj.ne (by decide))
      (hf_inj.ne (by decide)) (hf_inj.ne (by decide)) (hf_inj.ne (by decide))
      (heq4 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (heq4 0 2 1 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
      (heq4 0 3 1 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))
    have hiS : i ∈ Set.range oS := by rw [Finset.range_orderEmbOfFin]; simp [S]
    have hjS : j ∈ Set.range oS := by rw [Finset.range_orderEmbOfFin]; simp [S]
    rcases hiS with ⟨ri, hri⟩
    rcases hjS with ⟨rj, hrj⟩
    have hcyc_ij : cycAdj4 ri rj = true := by
      have hej : e j = e i + 1 := by simp [i, j]
      by_cases him : i.1 < m
      · have hj_val : j.1 = i.1 + 1 := by
          have := congrArg ZMod.val hej
          rw [hval_e j, ZMod.val_add, hval_e i, ZMod.val_one, Nat.mod_eq_of_lt (by omega)] at this
          exact this
        have hlt_ij : i < j := Fin.lt_def.mpr (by omega)
        have hri_lt_rj : ri < rj := oS.lt_iff_lt.mp (by rw [hri, hrj]; exact hlt_ij)
        have hno_between : ∀ r : Fin 4, ¬(ri < r ∧ r < rj) := by
          rintro r ⟨h1, h2⟩
          have hw1 : i < oS r := by rw [← hri]; exact oS.lt_iff_lt.mpr h1
          have hw2 : oS r < j := by rw [← hrj]; exact oS.lt_iff_lt.mpr h2
          have : i.1 < (oS r).1 ∧ (oS r).1 < j.1 := ⟨hw1, hw2⟩
          omega
        exact fin4_adj_of_no_between ri rj hri_lt_rj hno_between
      · have hi_val : i.1 = m := by omega
        have hj_val : j.1 = 0 := by
          have := congrArg ZMod.val hej
          rw [hval_e j, ZMod.val_add, hval_e i, hi_val, ZMod.val_one, Nat.mod_self] at this
          exact this
        have hri3 : ri = 3 := by
          have hle : ∀ r : Fin 4, r ≤ ri := fun r =>
            oS.le_iff_le.mp (by rw [hri]; exact Fin.le_def.mpr (by omega))
          have := hle 3
          omega
        have hrj0 : rj = 0 := by
          have hle : ∀ r : Fin 4, rj ≤ r := fun r =>
            oS.le_iff_le.mp (by rw [hrj]; exact Fin.le_def.mpr (by omega))
          have := hle 0
          omega
        rw [hri3, hrj0]; decide
    have hcyc_f : cycAdj4 (f ri) (f rj) = true := fin4_cyc_map f hadj4 ri rj hcyc_ij
    have hfri : oT (f ri) = px := (hf ri).trans (by rw [hri, hσi])
    have hfrj : oT (f rj) = py := (hf rj).trans (by rw [hrj, hσj])
    have hpx_val : x.val = px.1 := by
      have := hval_e px; rwa [e.apply_symm_apply] at this
    have hpp_val : pp.1 = (x.val + 1) % (m + 1) := by
      have := hval_e pp
      rw [e.apply_symm_apply, ZMod.val_add, ZMod.val_one] at this
      exact this.symm
    have hpm_val : pm.1 = (x.val + m) % (m + 1) := by
      have hneg1 : (-1 : ZMod (m + 1)).val = m := by
        have h1 : ((m : ℕ) : ZMod (m + 1)) = -1 := by
          have : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
          push_cast at this
          linear_combination this
        rw [← h1, ZMod.val_natCast_of_lt (by omega)]
      have := hval_e pm
      rw [e.apply_symm_apply, sub_eq_add_neg, ZMod.val_add, hneg1] at this
      exact this.symm
    by_cases hx0 : px.1 = 0
    · have hpp1 : pp.1 = 1 := by rw [hpp_val, hpx_val, hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hpmm : pm.1 = m := by rw [hpm_val, hpx_val, hx0, zero_add, Nat.mod_eq_of_lt (by omega)]
      have hpy_gt : 1 < py.1 := by
        have h0 : py.1 ≠ 0 := fun h => hpx_py (Fin.ext (hx0.trans h.symm))
        have h1 : py.1 ≠ 1 := fun h => hpy_pp (Fin.ext (h.trans hpp1.symm))
        omega
      have hpy_lt : py.1 < m := by
        have hm' : py.1 ≠ m := fun h => hpy_pm (Fin.ext (h.trans hpmm.symm))
        omega
      have hTeq : T = {px, pp, py, pm} := by
        ext w; simp only [T, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
          fun h => by rcases h with h | h | h | h <;> simp [h]⟩
      have hord := orderEmbOfFin_four T hT px pp py pm hTeq (Fin.lt_def.mpr (by omega))
        (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
      have hfri0 : f ri = 0 := oT.injective (hfri.trans hord.1.symm)
      have hfrj2 : f rj = 2 := oT.injective (hfrj.trans hord.2.2.1.symm)
      rw [hfri0, hfrj2] at hcyc_f
      exact absurd hcyc_f (by decide)
    · by_cases hxm : px.1 = m
      · have hpp0 : pp.1 = 0 := by rw [hpp_val, hpx_val, hxm, Nat.mod_self]
        have hpmm : pm.1 = m - 1 := by
          rw [hpm_val, hpx_val, hxm]
          have : m + m = (m + 1) + (m - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hpy_gt : 0 < py.1 := by
          have h0 : py.1 ≠ 0 := fun h => hpy_pp (Fin.ext (h.trans hpp0.symm))
          omega
        have hpy_lt : py.1 < m - 1 := by
          have hm1 : py.1 ≠ m - 1 := fun h => hpy_pm (Fin.ext (h.trans hpmm.symm))
          have hm2 : py.1 ≠ m := fun h => hpx_py (Fin.ext (hxm.trans h.symm))
          omega
        have hTeq : T = {pp, py, pm, px} := by
          ext w; simp only [T, Finset.mem_insert, Finset.mem_singleton]
          exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
            fun h => by rcases h with h | h | h | h <;> simp [h]⟩
        have hord := orderEmbOfFin_four T hT pp py pm px hTeq (Fin.lt_def.mpr (by omega))
          (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
        have hfri3 : f ri = 3 := oT.injective (hfri.trans hord.2.2.2.symm)
        have hfrj1 : f rj = 1 := oT.injective (hfrj.trans hord.2.1.symm)
        rw [hfri3, hfrj1] at hcyc_f
        exact absurd hcyc_f (by decide)
      · have hpp1 : pp.1 = px.1 + 1 := by
          rw [hpp_val, hpx_val, Nat.mod_eq_of_lt (by omega)]
        have hpm1 : pm.1 = px.1 - 1 := by
          rw [hpm_val, hpx_val]
          have : px.1 + m = (m + 1) + (px.1 - 1) := by omega
          rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]
        have hne0 : py.1 ≠ px.1 := fun h => hpx_py (Fin.ext h.symm)
        have hne1 : py.1 ≠ px.1 + 1 := fun h => hpy_pp (Fin.ext (h.trans hpp1.symm))
        have hne2 : py.1 ≠ px.1 - 1 := fun h => hpy_pm (Fin.ext (h.trans hpm1.symm))
        by_cases hylt : py.1 < px.1 - 1
        · have hTeq : T = {py, pm, px, pp} := by
            ext w; simp only [T, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
              fun h => by rcases h with h | h | h | h <;> simp [h]⟩
          have hord := orderEmbOfFin_four T hT py pm px pp hTeq (Fin.lt_def.mpr (by omega))
            (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          have hfri2 : f ri = 2 := oT.injective (hfri.trans hord.2.2.1.symm)
          have hfrj0 : f rj = 0 := oT.injective (hfrj.trans hord.1.symm)
          rw [hfri2, hfrj0] at hcyc_f
          exact absurd hcyc_f (by decide)
        · have hygt : px.1 + 1 < py.1 := by omega
          have hTeq : T = {pm, px, pp, py} := by
            ext w; simp only [T, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun h => by rcases h with h | h | h | h <;> simp [h],
              fun h => by rcases h with h | h | h | h <;> simp [h]⟩
          have hord := orderEmbOfFin_four T hT pm px pp py hTeq (Fin.lt_def.mpr (by omega))
            (Fin.lt_def.mpr (by omega)) (Fin.lt_def.mpr (by omega))
          have hfri1 : f ri = 1 := oT.injective (hfri.trans hord.2.1.symm)
          have hfrj3 : f rj = 3 := oT.injective (hfrj.trans hord.2.2.2.symm)
          rw [hfri1, hfrj3] at hcyc_f
          exact absurd hcyc_f (by decide)
  -- Step 2: Induction on `t ≤ m` gives `σz t = σz 0 + t * δ` where `δ = σz 1 - σz 0 ∈ {1, -1}`.
  let δ : ZMod (m + 1) := σz 1 - σz 0
  have hδ : δ = 1 ∨ δ = -1 := by
    rcases hadj 0 with h | h
    · left; simp only [zero_add] at h; dsimp only [δ]; linear_combination h
    · right; simp only [zero_add] at h; dsimp only [δ]; linear_combination h
  have hind : ∀ t : ℕ, t ≤ m → σz (t : ZMod (m + 1)) = σz 0 + (t : ZMod (m + 1)) * δ := by
    intro t
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      cases t with
      | zero => simp
      | succ t1 =>
        cases t1 with
        | zero =>
          change σz 1 = σz 0 + 1 * (σz 1 - σz 0)
          ring
        | succ t' =>
          have ht0 := ih t' (by omega) (by omega)
          have ht1 := ih (t' + 1) (by omega) (by omega)
          have hstep := hadj ((t' + 1 : ℕ) : ZMod (m + 1))
          have hcast : ((t' + 1 + 1 : ℕ) : ZMod (m + 1)) =
              ((t' + 1 : ℕ) : ZMod (m + 1)) + 1 := by
            push_cast; ring
          rw [hcast]
          rcases hδ with hδ1 | hδ1
          · rcases hstep with hp | hm'
            · rw [hp, ht1, hδ1]; push_cast; ring
            · exfalso
              have heq : σz (((t' + 1 : ℕ) : ZMod (m + 1)) + 1) = σz (t' : ZMod (m + 1)) := by
                rw [hm', ht1, ht0, hδ1]; push_cast; ring
              have hinj := σz.injective heq
              have h2 : (2 : ZMod (m + 1)) = 0 := by
                push_cast at hinj; linear_combination hinj
              exact htwo_ne h2
          · rcases hstep with hp | hm'
            · exfalso
              have heq : σz (((t' + 1 : ℕ) : ZMod (m + 1)) + 1) = σz (t' : ZMod (m + 1)) := by
                rw [hp, ht1, ht0, hδ1]; push_cast; ring
              have hinj := σz.injective heq
              have h2 : (2 : ZMod (m + 1)) = 0 := by
                push_cast at hinj; linear_combination hinj
              exact htwo_ne h2
            · rw [hm', ht1, hδ1]; push_cast; ring
  have hall : ∀ z : ZMod (m + 1), σz z = σz 0 + z * δ := by
    intro z
    have hlt : z.val ≤ m := by have := z.val_lt; omega
    have h := hind z.val hlt
    rwa [ZMod.natCast_zmod_val] at h
  rcases hδ with hδ1 | hδ1
  · refine ⟨-σz 0, Or.inl fun x => ?_⟩
    rw [← hσz, hall (e x), hδ1]
    ring
  · refine ⟨σz 0, Or.inr fun x => ?_⟩
    rw [← hσz, hall (e x), hδ1]
    ring


/-! ### Section 4: Signed permutation matrices, generators, and group isomorphisms -/

section Sec4

/-- Positive diagonal matrix in `GL_n(ℝ)` associated to `d : Fin n → NNRealˣ`. -/
noncomputable def posDiagGL {n : ℕ} (d : Fin n → NNRealˣ) : GL (Fin n) ℝ where
  val := Matrix.diagonal fun j => ((d j : NNReal) : ℝ)
  inv := Matrix.diagonal fun j => (((d j)⁻¹ : NNReal) : ℝ)
  val_inv := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]
  inv_val := by
    ext i j
    rw [Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij
      simp
    · simp [hij]

lemma posDiagGL_one {n : ℕ} : posDiagGL (1 : Fin n → NNRealˣ) = 1 := by
  apply Units.ext
  ext i j
  by_cases hij : i = j <;> simp [posDiagGL, hij]

lemma posDiagGL_mul {n : ℕ} (d1 d2 : Fin n → NNRealˣ) :
    posDiagGL (d1 * d2) = posDiagGL d1 * posDiagGL d2 := by
  apply Units.ext
  ext i j
  change (Matrix.diagonal fun r => (((d1 * d2) r : NNReal) : ℝ)) i j =
    (Matrix.diagonal (fun r => ((d1 r : NNReal) : ℝ)) *
      Matrix.diagonal (fun r => ((d2 r : NNReal) : ℝ))) i j
  rw [Matrix.diagonal_mul_diagonal]
  by_cases hij : i = j <;> simp [hij]

lemma minor_mul_posDiag {k n : ℕ} (A : Matrix (Fin k) (Fin n) ℝ) (d : Fin n → NNRealˣ)
    (I : Finset (Fin n)) (hI : I.card = k) :
    minor (A * (posDiagGL d).val) I hI =
      (∏ j ∈ I, ((d j : NNReal) : ℝ)) * minor A I hI := by
  unfold minor
  have hsub : (A * (posDiagGL d).val).submatrix id (I.orderEmbOfFin hI) =
      A.submatrix id (I.orderEmbOfFin hI) *
        Matrix.diagonal (fun c => ((d (I.orderEmbOfFin hI c) : NNReal) : ℝ)) := by
    ext r c
    simp [posDiagGL, Matrix.mul_diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_diagonal, mul_comm]
  congr 1
  apply Finset.prod_bij (fun (c : Fin k) _ => I.orderEmbOfFin hI c)
  · intro c _; exact Finset.orderEmbOfFin_mem I hI c
  · intro c1 _ c2 _ h; exact (I.orderEmbOfFin hI).injective h
  · intro x hx
    have hx' : x ∈ Set.range (I.orderEmbOfFin hI) := by rw [Finset.range_orderEmbOfFin]; exact hx
    rcases hx' with ⟨c, rfl⟩
    exact ⟨c, Finset.mem_univ c, rfl⟩
  · intro _ _; rfl

lemma posDiagGL_mem_SymGL {k n : ℕ} (d : Fin n → NNRealˣ) : posDiagGL d ∈ SymGL k n := by
  have hdir : ∀ (d' : Fin n → NNRealˣ) (V : Submodule ℝ (Fin n → ℝ)),
      V ∈ GrTnn k n → actGL (posDiagGL d') V ∈ GrTnn k n := by
    intro d' V ⟨hfr, A, hAV, hAnn⟩
    refine ⟨by rw [finrank_actGL, hfr], A * (posDiagGL d').val,
      by rw [← hAV, actGL_rowSpace], fun I hI => ?_⟩
    rw [minor_mul_posDiag]
    exact mul_nonneg (Finset.prod_nonneg fun j _ => NNReal.coe_nonneg _) (hAnn I hI)
  intro V
  constructor
  · exact hdir d V
  · intro hact
    have hinv := hdir d⁻¹ (actGL (posDiagGL d) V) hact
    have heq : actGL (posDiagGL d⁻¹) (actGL (posDiagGL d) V) = V := by
      unfold actGL
      rw [← Submodule.map_comp]
      have hcomp : (Matrix.vecMulLinear (posDiagGL d⁻¹).val).comp
          (Matrix.vecMulLinear (posDiagGL d).val) = LinearMap.id := by
        ext v j
        simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, LinearMap.id_apply,
          Matrix.vecMul_vecMul]
        have hmul : (posDiagGL d).val * (posDiagGL d⁻¹).val = 1 := by
          rw [← Units.val_mul, ← posDiagGL_mul, mul_inv_cancel, posDiagGL_one]; rfl
        rw [hmul, Matrix.vecMul_one]
      rw [hcomp, Submodule.map_id]
    rwa [heq] at hinv

/-- Signed permutation matrix `M_{i, j} = s_j * δ_{i, σ j}`. -/
def signedPermMat {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  fun i j => if i = σ j then s j else 0

lemma signedPermMat_mul {n : ℕ} (σ1 σ2 : Equiv.Perm (Fin n)) (s1 s2 : Fin n → ℝ) :
    signedPermMat σ1 s1 * signedPermMat σ2 s2 =
      signedPermMat (σ1 * σ2) (fun j => s1 (σ2 j) * s2 j) := by
  ext i j
  simp only [Matrix.mul_apply, signedPermMat, Equiv.Perm.mul_apply]
  rw [Finset.sum_eq_single (σ2 j)]
  · by_cases h : i = σ1 (σ2 j) <;> simp [h]
  · intro r _ hr; simp [hr]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma signedPermMat_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) :
    (signedPermMat σ s)ᵀ = signedPermMat σ.symm (fun i => s (σ.symm i)) := by
  ext i j
  simp only [Matrix.transpose_apply, signedPermMat]
  by_cases h : j = σ i
  · subst h; simp
  · have h' : i ≠ σ.symm j := fun heq => h (by rw [heq, σ.apply_symm_apply])
    simp [h, h']

lemma signedPermMat_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) :
    signedPermMat σ s * (signedPermMat σ s)ᵀ = 1 := by
  rw [signedPermMat_transpose, signedPermMat_mul]
  ext i j
  simp only [signedPermMat, Equiv.Perm.mul_apply, Equiv.apply_symm_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rcases hs (σ.symm i) with h | h <;> simp [h]
  · simp [hij]

lemma signedPermMat_transpose_mul {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) :
    (signedPermMat σ s)ᵀ * signedPermMat σ s = 1 := by
  rw [signedPermMat_transpose, signedPermMat_mul]
  ext i j
  simp only [signedPermMat, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rcases hs i with h | h <;> simp [h]
  · simp [hij]

def signedPermGL {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) : GL (Fin n) ℝ where
  val := signedPermMat σ s
  inv := (signedPermMat σ s)ᵀ
  val_inv := signedPermMat_mul_transpose σ s hs
  inv_val := signedPermMat_transpose_mul σ s hs

lemma signedPermGL_mem_orthGL {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) : signedPermGL σ s hs ∈ orthGL n :=
  signedPermMat_mul_transpose σ s hs

lemma signedPermGL_conj_posDiag {n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (hs : ∀ j, s j = 1 ∨ s j = -1) (d : Fin n → NNRealˣ) :
    signedPermGL σ s hs * posDiagGL d * (signedPermGL σ s hs)⁻¹ =
      posDiagGL (permPosVecHom n σ d) := by
  apply Units.ext
  ext i j
  change ((signedPermMat σ s * Matrix.diagonal (fun r => ((d r : NNReal) : ℝ))) *
      (signedPermMat σ s)ᵀ) i j =
    Matrix.diagonal (fun r => ((d (σ.symm r) : NNReal) : ℝ)) i j
  rw [Matrix.mul_apply]
  rw [Finset.sum_eq_single (σ.symm i)]
  · rw [Matrix.mul_diagonal]
    simp only [signedPermMat, Matrix.transpose_apply, Matrix.diagonal_apply, Equiv.apply_symm_apply,
      ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      have hs2 : s (σ.symm i) * s (σ.symm i) = 1 := by
        rcases hs (σ.symm i) with h | h <;> rw [h] <;> norm_num
      simp only [↓reduceIte]
      calc s (σ.symm i) * ((d (σ.symm i) : NNReal) : ℝ) * s (σ.symm i)
          = (s (σ.symm i) * s (σ.symm i)) * ((d (σ.symm i) : NNReal) : ℝ) := by ring
        _ = ((d (σ.symm i) : NNReal) : ℝ) := by rw [hs2, one_mul]
    · simp [hij, Ne.symm hij]
  · intro r _ hr
    rw [Matrix.mul_diagonal]
    have hne : i ≠ σ r := fun h => hr (by rw [h, σ.symm_apply_apply])
    simp [signedPermMat, hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Image of a `k`-subset under a permutation `σ`. -/
def imageKSet {k n : ℕ} (σ : Equiv.Perm (Fin n)) (J : KSet k n) : KSet k n :=
  ⟨J.1.image σ, by rw [Finset.card_image_of_injective _ σ.injective, J.2]⟩

/-- Pairwise inversion product of `σ` on a `k`-subset `J`. -/
def subsetPairProd {n : ℕ} (σ : Equiv.Perm (Fin n)) (J : Finset (Fin n)) : ℝ :=
  ∏ p ∈ (J ×ˢ J).filter (fun p : Fin n × Fin n => p.1 < p.2),
    if σ p.1 < σ p.2 then (1 : ℝ) else -1

lemma extMat_signedPerm_ne {k n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
    (I J : KSet k n) (hne : I ≠ imageKSet σ J) :
    extMat (signedPermMat σ s) I J = 0 := by
  have hne1 : I.1 ≠ (imageKSet σ J).1 := fun h => hne (Subtype.ext h)
  have hex : ∃ a ∈ I.1, a ∉ (imageKSet σ J).1 := by
    by_contra hall
    push Not at hall
    exact hne1 (Finset.eq_of_subset_of_card_le hall (by rw [I.2, (imageKSet σ J).2]))
  rcases hex with ⟨a, haI, haJ⟩
  have ha_mem : a ∈ Set.range (I.1.orderEmbOfFin I.2) := by
    rw [Finset.range_orderEmbOfFin]; exact haI
  rcases ha_mem with ⟨r, rfl⟩
  unfold extMat
  apply Matrix.det_eq_zero_of_row_eq_zero r
  intro c
  simp only [Matrix.submatrix_apply, signedPermMat]
  rw [if_neg]
  intro heq
  apply haJ
  rw [heq]
  exact Finset.mem_image_of_mem σ (Finset.orderEmbOfFin_mem J.1 J.2 c)

lemma extMat_signedPerm_eq {k n : ℕ} (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (J : KSet k n) :
    extMat (signedPermMat σ s) (imageKSet σ J) J =
      (∏ j ∈ J.1, s j) * subsetPairProd σ J.1 := by
  let I := imageKSet σ J
  have hmem : ∀ c : Fin k, σ (J.1.orderEmbOfFin J.2 c) ∈ Set.range (I.1.orderEmbOfFin I.2) := by
    intro c
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_image_of_mem σ (Finset.orderEmbOfFin_mem J.1 J.2 c)
  choose τ hτ using hmem
  have hτ_inj : Function.Injective τ := fun c1 c2 h =>
    (J.1.orderEmbOfFin J.2).injective (σ.injective (by rw [← hτ c1, ← hτ c2, h]))
  let τe : Equiv.Perm (Fin k) := Equiv.ofBijective τ (Finite.injective_iff_bijective.mp hτ_inj)
  have hsub : (signedPermMat σ s).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2) =
      (1 : Matrix (Fin k) (Fin k) ℝ).submatrix id τe *
        Matrix.diagonal (fun c => s (J.1.orderEmbOfFin J.2 c)) := by
    ext r c
    simp only [Matrix.submatrix_apply, id_eq, signedPermMat, Matrix.mul_diagonal,
      Matrix.one_apply, ite_mul, one_mul, zero_mul]
    rw [← hτ c]
    simp [(I.1.orderEmbOfFin I.2).injective.eq_iff, τe]
  unfold extMat
  change ((signedPermMat σ s).submatrix (I.1.orderEmbOfFin I.2) (J.1.orderEmbOfFin J.2)).det = _
  rw [hsub, Matrix.det_mul, Matrix.det_permute', Matrix.det_one, mul_one, Matrix.det_diagonal,
    mul_comm]
  congr 1
  · apply Finset.prod_bij (fun (c : Fin k) _ => J.1.orderEmbOfFin J.2 c)
    · intro c _; exact Finset.orderEmbOfFin_mem J.1 J.2 c
    · intro c1 _ c2 _ h; exact (J.1.orderEmbOfFin J.2).injective h
    · intro x hx
      have hx' : x ∈ Set.range (J.1.orderEmbOfFin J.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hx
      rcases hx' with ⟨c, rfl⟩
      exact ⟨c, Finset.mem_univ c, rfl⟩
    · intro _ _; rfl
  · rw [sign_perm_eq_prod_pairSign]
    unfold subsetPairProd
    apply Finset.prod_bij (fun (p : Fin k × Fin k) _ =>
      (J.1.orderEmbOfFin J.2 p.1, J.1.orderEmbOfFin J.2 p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨Finset.orderEmbOfFin_mem J.1 J.2 p.1, Finset.orderEmbOfFin_mem J.1 J.2 p.2⟩,
        (J.1.orderEmbOfFin J.2).lt_iff_lt.mpr hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext ((J.1.orderEmbOfFin J.2).injective (congrArg Prod.fst h))
        ((J.1.orderEmbOfFin J.2).injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      have h1 : q.1 ∈ Set.range (J.1.orderEmbOfFin J.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hq.1.1
      have h2 : q.2 ∈ Set.range (J.1.orderEmbOfFin J.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hq.1.2
      rcases h1 with ⟨c1, hc1⟩
      rcases h2 with ⟨c2, hc2⟩
      refine ⟨(c1, c2), ?_, Prod.ext hc1 hc2⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact (J.1.orderEmbOfFin J.2).lt_iff_lt.mp (by rw [hc1, hc2]; exact hq.2)
    · intro p _
      have hiff :
          τe p.1 < τe p.2 ↔ σ (J.1.orderEmbOfFin J.2 p.1) < σ (J.1.orderEmbOfFin J.2 p.2) := by
        rw [← hτ p.1, ← hτ p.2]
        exact (I.1.orderEmbOfFin I.2).lt_iff_lt.symm
      by_cases h : τe p.1 < τe p.2
      · rw [if_pos h, if_pos (hiff.mp h)]
      · rw [if_neg h, if_neg (mt hiff.mpr h)]

lemma signedPermGL_mem_SymGL_iff {k n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n)
    (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1) :
    signedPermGL σ s hs ∈ SymGL k n ↔
      ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
        ∀ J : KSet k n, (∏ j ∈ J.1, s j) * subsetPairProd σ J.1 = ε := by
  have hpm : ∀ J : KSet k n,
      (∏ j ∈ J.1, s j) * subsetPairProd σ J.1 = 1 ∨
      (∏ j ∈ J.1, s j) * subsetPairProd σ J.1 = -1 := by
    intro J
    have h1 : ∀ (S : Finset (Fin n)), (∏ j ∈ S, s j) = 1 ∨ (∏ j ∈ S, s j) = -1 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => exact Or.inl (by simp)
      | cons a S ha ih =>
        rw [Finset.prod_cons]
        rcases hs a with h | h <;> rcases ih with ih | ih <;> rw [h, ih] <;> norm_num
    have h2 : ∀ (S : Finset (Fin n × Fin n)),
        (∏ p ∈ S, if σ p.1 < σ p.2 then (1 : ℝ) else -1) = 1 ∨
        (∏ p ∈ S, if σ p.1 < σ p.2 then (1 : ℝ) else -1) = -1 := by
      intro S
      induction S using Finset.cons_induction with
      | empty => exact Or.inl (by simp)
      | cons a S ha ih =>
        rw [Finset.prod_cons]
        by_cases h : σ a.1 < σ a.2 <;> rcases ih with ih | ih <;> simp [h, ih]
    rcases h1 J.1 with ha | ha <;> rcases h2 _ with hb | hb <;>
      unfold subsetPairProd <;> rw [ha, hb] <;> norm_num
  constructor
  · intro hmem
    rcases extMat_constant_sign hk hkn (signedPermGL σ s hs) hmem with ⟨ε, hε, hnn⟩
    refine ⟨ε, hε, fun J => ?_⟩
    have hJ := hnn (imageKSet σ J) J
    change 0 ≤ ε * extMat (signedPermMat σ s) (imageKSet σ J) J at hJ
    rw [extMat_signedPerm_eq] at hJ
    rcases hε with rfl | rfl <;> rcases hpm J with h | h <;> rw [h] at hJ ⊢ <;> linarith
  · rintro ⟨ε, hε, hval⟩
    have hminor_eq : ∀ (A : Matrix (Fin k) (Fin n) ℝ) (J : KSet k n),
        minor (A * signedPermMat σ s) J.1 J.2 =
          ε * minor A (imageKSet σ J).1 (imageKSet σ J).2 := by
      intro A J
      rw [minor_mul_right, Finset.sum_eq_single (imageKSet σ J)]
      · rw [extMat_signedPerm_eq, hval J, mul_comm]
      · intro I _ hI; rw [extMat_signedPerm_ne σ s I J hI, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    intro V
    constructor
    · rintro ⟨hfr, A, hAV, hAnn⟩
      have hfr' : Module.finrank ℝ (rowSpace (A * signedPermMat σ s)) = k := by
        have : rowSpace (A * signedPermMat σ s) = actGL (signedPermGL σ s hs) V := by
          rw [← hAV, actGL_rowSpace]; rfl
        rw [this, finrank_actGL, hfr]
      have hsc : ∀ (J1 : Finset (Fin n)) (hJ1 : J1.card = k)
          (J2 : Finset (Fin n)) (hJ2 : J2.card = k),
          0 ≤ minor (A * signedPermMat σ s) J1 hJ1 * minor (A * signedPermMat σ s) J2 hJ2 := by
        intro J1 hJ1 J2 hJ2
        change 0 ≤ minor (A * signedPermMat σ s) (⟨J1, hJ1⟩ : KSet k n).1 _ *
          minor (A * signedPermMat σ s) (⟨J2, hJ2⟩ : KSet k n).1 _
        rw [hminor_eq A ⟨J1, hJ1⟩, hminor_eq A ⟨J2, hJ2⟩]
        calc (ε * minor A (imageKSet σ ⟨J1, hJ1⟩).1 _) * (ε * minor A (imageKSet σ ⟨J2, hJ2⟩).1 _)
            = (ε * ε) * (minor A (imageKSet σ ⟨J1, hJ1⟩).1 _ *
                minor A (imageKSet σ ⟨J2, hJ2⟩).1 _) := by ring
          _ = minor A (imageKSet σ ⟨J1, hJ1⟩).1 _ * minor A (imageKSet σ ⟨J2, hJ2⟩).1 _ := by
              rw [hε2, one_mul]
          _ ≥ 0 := mul_nonneg (hAnn _ _) (hAnn _ _)
      have : actGL (signedPermGL σ s hs) V = rowSpace (A * signedPermMat σ s) := by
        rw [← hAV, actGL_rowSpace]; rfl
      rw [this]
      exact mem_GrTnn_of_sign_consistent hk _ hfr' hsc
    · intro hact
      rcases hact with ⟨hfr', B, hBV, hBnn⟩
      have hfr : Module.finrank ℝ V = k := by rw [← finrank_actGL (signedPermGL σ s hs) V, hfr']
      let A : Matrix (Fin k) (Fin n) ℝ := B * (signedPermMat σ s)ᵀ
      have hAB : A * signedPermMat σ s = B := by
        dsimp only [A]
        rw [Matrix.mul_assoc, signedPermMat_transpose_mul σ s hs, Matrix.mul_one]
      have hAV : rowSpace A = V := by
        have h1 : actGL (signedPermGL σ s hs) (rowSpace A) = actGL (signedPermGL σ s hs) V := by
          rw [actGL_rowSpace]; change rowSpace (A * signedPermMat σ s) = _; rw [hAB, hBV]
        have hinj : actGL (signedPermGL σ s hs)⁻¹ (actGL (signedPermGL σ s hs) (rowSpace A)) =
            actGL (signedPermGL σ s hs)⁻¹ (actGL (signedPermGL σ s hs) V) :=
          congrArg (actGL (signedPermGL σ s hs)⁻¹) h1
        have hcancel : ∀ W : Submodule ℝ (Fin n → ℝ),
            actGL (signedPermGL σ s hs)⁻¹ (actGL (signedPermGL σ s hs) W) = W := by
          intro W
          unfold actGL
          rw [← Submodule.map_comp]
          have : (Matrix.vecMulLinear (signedPermGL σ s hs)⁻¹.val).comp
              (Matrix.vecMulLinear (signedPermGL σ s hs).val) = LinearMap.id := by
            ext v j
            simp only [LinearMap.comp_apply, Matrix.vecMulLinear_apply, LinearMap.id_apply,
              Matrix.vecMul_vecMul]
            have hmul : (signedPermGL σ s hs).val * (signedPermGL σ s hs)⁻¹.val = 1 :=
              congrArg Units.val (mul_inv_cancel _)
            rw [hmul, Matrix.vecMul_one]
          rw [this, Submodule.map_id]
        rwa [hcancel, hcancel] at hinj
      rw [← hAV]
      apply mem_GrTnn_of_sign_consistent hk A (by rw [hAV]; exact hfr)
      intro I1 hI1 I2 hI2
      let J1 : KSet k n := imageKSet σ.symm ⟨I1, hI1⟩
      let J2 : KSet k n := imageKSet σ.symm ⟨I2, hI2⟩
      have hJ1 : imageKSet σ J1 = ⟨I1, hI1⟩ := by
        apply Subtype.ext; ext x
        simp [J1, imageKSet]
      have hJ2 : imageKSet σ J2 = ⟨I2, hI2⟩ := by
        apply Subtype.ext; ext x
        simp [J2, imageKSet]
      have hm1 : minor B J1.1 J1.2 = ε * minor A I1 hI1 := by
        rw [← hAB, hminor_eq A J1, hJ1]
      have hm2 : minor B J2.1 J2.2 = ε * minor A I2 hI2 := by
        rw [← hAB, hminor_eq A J2, hJ2]
      have hprod : 0 ≤ minor B J1.1 J1.2 * minor B J2.1 J2.2 := mul_nonneg (hBnn _ _) (hBnn _ _)
      rw [hm1, hm2] at hprod
      have : (ε * minor A I1 hI1) * (ε * minor A I2 hI2) =
          (ε * ε) * (minor A I1 hI1 * minor A I2 hI2) := by ring
      rw [this, hε2, one_mul] at hprod
      exact hprod

/-- Uniqueness of signs up to overall `±1` for signed permutation matrices in `SymGL k n`. -/
lemma signedPermGL_unique_in_PGL {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n)
    (σ : Equiv.Perm (Fin n)) (s1 s2 : Fin n → ℝ)
    (hs1 : ∀ j, s1 j = 1 ∨ s1 j = -1) (hs2 : ∀ j, s2 j = 1 ∨ s2 j = -1)
    (hm1 : signedPermGL σ s1 hs1 ∈ SymGL k n)
    (hm2 : signedPermGL σ s2 hs2 ∈ SymGL k n) :
    (QuotientGroup.mk (signedPermGL σ s1 hs1) : PGL n) =
      QuotientGroup.mk (signedPermGL σ s2 hs2) := by
  rcases (signedPermGL_mem_SymGL_iff hk (le_of_lt hkn) σ s1 hs1).mp hm1 with ⟨ε1, hε1, hv1⟩
  rcases (signedPermGL_mem_SymGL_iff hk (le_of_lt hkn) σ s2 hs2).mp hm2 with ⟨ε2, hε2, hv2⟩
  let t : Fin n → ℝ := fun j => s1 j * s2 j
  have ht_const : ∀ a b : Fin n, t a = t b := by
    intro a b
    by_cases hab : a = b
    · rw [hab]
    · have hrem : ((Finset.univ.erase a).erase b).card = n - 2 := by
        rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hab, Finset.mem_univ b⟩),
          Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
        omega
      rcases Finset.exists_subset_card_eq (by omega : k - 1 ≤ ((Finset.univ.erase a).erase b).card)
        with ⟨K, hKsub, hKcard⟩
      have haK : a ∉ K := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase (hKsub h))).1 rfl
      have hbK : b ∉ K := fun h => (Finset.mem_erase.mp (hKsub h)).1 rfl
      let Ja : KSet k n := ⟨insert a K, by rw [Finset.card_insert_of_notMem haK, hKcard]; omega⟩
      let Jb : KSet k n := ⟨insert b K, by rw [Finset.card_insert_of_notMem hbK, hKcard]; omega⟩
      have hprod_t : ∀ J : KSet k n, (∏ j ∈ J.1, t j) = ε1 * ε2 := by
        intro J
        have hpp2 : subsetPairProd σ J.1 * subsetPairProd σ J.1 = 1 := by
          unfold subsetPairProd
          rw [← Finset.prod_mul_distrib]
          apply Finset.prod_eq_one
          intro p _; split_ifs <;> norm_num
        calc ∏ j ∈ J.1, t j = (∏ j ∈ J.1, s1 j) * (∏ j ∈ J.1, s2 j) := Finset.prod_mul_distrib
          _ = ((∏ j ∈ J.1, s1 j) * subsetPairProd σ J.1) *
              ((∏ j ∈ J.1, s2 j) * subsetPairProd σ J.1) := by
              calc _ = ((∏ j ∈ J.1, s1 j) * (∏ j ∈ J.1, s2 j)) *
                    (subsetPairProd σ J.1 * subsetPairProd σ J.1) := by rw [hpp2, mul_one]
                _ = _ := by ring
          _ = ε1 * ε2 := by rw [hv1 J, hv2 J]
      have hta := hprod_t Ja
      have htb := hprod_t Jb
      simp only [Ja, Jb, Finset.prod_insert haK, Finset.prod_insert hbK] at hta htb
      have hK_ne : (∏ j ∈ K, t j) ≠ 0 := by
        rw [Finset.prod_ne_zero_iff]
        intro j _
        dsimp only [t]
        rcases hs1 j with h1 | h1 <;> rcases hs2 j with h2 | h2 <;> rw [h1, h2] <;> norm_num
      exact mul_right_cancel₀ hK_ne (hta.trans htb.symm)
  let j0 : Fin n := ⟨0, by omega⟩
  have ht0 : t j0 = 1 ∨ t j0 = -1 := by
    dsimp only [t]
    rcases hs1 j0 with h1 | h1 <;> rcases hs2 j0 with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have ht0_ne : t j0 ≠ 0 := by rcases ht0 with h | h <;> rw [h] <;> norm_num
  rw [QuotientGroup.eq, mem_center_GL_iff (by omega)]
  refine ⟨Units.mk0 (t j0) ht0_ne, ?_⟩
  change (signedPermMat σ s1)ᵀ * signedPermMat σ s2 = t j0 • (1 : Matrix (Fin n) (Fin n) ℝ)
  rw [signedPermMat_transpose, signedPermMat_mul]
  ext i j
  simp only [signedPermMat, Equiv.Perm.mul_apply, Equiv.symm_apply_apply, Matrix.smul_apply,
    Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  by_cases hij : i = j
  · subst hij; simp [ht_const i j0, t]
  · simp [hij]

/-- Case `k = 1`: every permutation lifts with sign `+1`. -/
lemma perm_lift_k1 {n : ℕ} (hn : 1 < n) (σ : Equiv.Perm (Fin n)) :
    signedPermGL σ (fun _ => 1) (fun _ => Or.inl rfl) ∈ SymGL 1 n := by
  rw [signedPermGL_mem_SymGL_iff le_rfl (le_of_lt hn)]
  refine ⟨1, Or.inl rfl, fun J => ?_⟩
  rcases Finset.card_eq_one.mp J.2 with ⟨a, ha⟩
  rw [ha]
  unfold subsetPairProd
  simp only [Finset.prod_const_one, one_mul]
  apply Finset.prod_eq_one
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_singleton] at hp
  have hlt : p.1 < p.2 := hp.2
  rw [hp.1.1, hp.1.2] at hlt
  exact absurd hlt (lt_irrefl a)

/-- Case `k = n - 1`: every permutation lifts with sign `(-1)^(j + σ j)`. -/
lemma perm_lift_kn1 {n : ℕ} (hn : 2 ≤ n) (σ : Equiv.Perm (Fin n)) :
    signedPermGL σ (fun j => (-1 : ℝ) ^ (j.1 + (σ j).1))
      (fun j => by
        rcases Nat.even_or_odd (j.1 + (σ j).1) with ⟨m, hm⟩ | ⟨m, hm⟩
        · left; rw [hm, ← two_mul, pow_mul]; norm_num
        · right; rw [hm, pow_add, pow_mul]; norm_num) ∈ SymGL (n - 1) n := by
  rw [signedPermGL_mem_SymGL_iff (by omega) (by omega)]
  refine ⟨(Equiv.Perm.sign σ : ℝ), by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h], fun J => ?_⟩
  have hcomp : (Finset.univ \ J.1).card = 1 := by
    have := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ J.1)
    rw [Finset.card_fin, J.2] at this
    omega
  rcases Finset.card_eq_one.mp hcomp with ⟨r, hr⟩
  have hJeq : J.1 = Finset.univ.erase r := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · intro hx hxr
      rw [hxr] at hx
      have : r ∈ Finset.univ \ J.1 := by rw [hr]; exact Finset.mem_singleton_self r
      exact (Finset.mem_sdiff.mp this).2 hx
    · intro hxr
      by_contra hnot
      have : x ∈ Finset.univ \ J.1 := Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, hnot⟩
      rw [hr, Finset.mem_singleton] at this
      exact hxr this
  rw [hJeq]
  unfold subsetPairProd
  rw [inv_erase_parity σ r]
  have htot : (∏ j : Fin n, (-1 : ℝ) ^ (j.1 + (σ j).1)) = 1 := by
    rw [Finset.prod_pow_eq_pow_sum]
    have hsum : ∑ j : Fin n, (j.1 + (σ j).1) = 2 * ∑ j : Fin n, j.1 := by
      rw [Finset.sum_add_distrib, Equiv.sum_comp σ (fun j : Fin n => j.1), two_mul]
    rw [hsum, pow_mul]; norm_num
  have hmul_r : (∏ j ∈ Finset.univ.erase r, (-1 : ℝ) ^ (j.1 + (σ j).1)) *
      (-1 : ℝ) ^ (r.1 + (σ r).1) = 1 := by
    rw [mul_comm,
      Finset.mul_prod_erase Finset.univ (fun j : Fin n => (-1 : ℝ) ^ (j.1 + (σ j).1))
        (Finset.mem_univ r), htot]
  calc (∏ j ∈ Finset.univ.erase r, (-1 : ℝ) ^ (j.1 + (σ j).1)) *
        ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (r.1 + (σ r).1))
      = (Equiv.Perm.sign σ : ℝ) *
          ((∏ j ∈ Finset.univ.erase r, (-1 : ℝ) ^ (j.1 + (σ j).1)) *
            (-1 : ℝ) ^ (r.1 + (σ r).1)) := by ring
    _ = (Equiv.Perm.sign σ : ℝ) := by rw [hmul_r, mul_one]

/-- Case `2 ≤ k ≤ n - 2`: extracting the 4-element `pairSign` identity from `SymGL k n`. -/
lemma four_pairSign_of_signedPerm_mem_SymGL {k n : ℕ} (hk2 : 2 ≤ k) (hkn2 : k ≤ n - 2)
    (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1)
    (hmem : signedPermGL σ s hs ∈ SymGL k n) :
    ∀ a b c d : Fin n, a ≠ b → a ≠ c → a ≠ d → b ≠ c → b ≠ d → c ≠ d →
      pairSign σ a c * pairSign σ a d * pairSign σ b c * pairSign σ b d = 1 := by
  rcases (signedPermGL_mem_SymGL_iff (by omega) (by omega) σ s hs).mp hmem with ⟨ε, hε, hval⟩
  intro a b c d hab hac had hbc hbd hcd
  let rem : Finset (Fin n) := (((Finset.univ.erase a).erase b).erase c).erase d
  have hrem_card : rem.card = n - 4 := by
    have hd : d ∈ ((Finset.univ.erase a).erase b).erase c := by
      simp [hcd.symm, hbd.symm, had.symm]
    have hc : c ∈ (Finset.univ.erase a).erase b := by simp [hbc.symm, hac.symm]
    have hb : b ∈ Finset.univ.erase a := by simp [hab.symm]
    rw [Finset.card_erase_of_mem hd, Finset.card_erase_of_mem hc,
      Finset.card_erase_of_mem hb, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_fin]
    omega
  rcases Finset.exists_subset_card_eq (by omega : k - 2 ≤ rem.card) with ⟨K, hKsub, hKcard⟩
  have hnotK : ∀ x ∈ ({a, b, c, d} : Finset (Fin n)), x ∉ K := by
    intro x hx hxK
    have hxr := hKsub hxK
    simp only [rem, Finset.mem_erase] at hxr
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hxr.2.2.2.1 rfl
    · exact hxr.2.2.1 rfl
    · exact hxr.2.1 rfl
    · exact hxr.1 rfl
  have haK : a ∉ K := hnotK a (by simp)
  have hbK : b ∉ K := hnotK b (by simp)
  have hcK : c ∉ K := hnotK c (by simp)
  have hdK : d ∉ K := hnotK d (by simp)
  -- Express `subsetPairProd σ (insert u (insert v K))` cleanly!
  have hsplit : ∀ (u v : Fin n), u ≠ v → u ∉ K → v ∉ K →
      subsetPairProd σ (insert u (insert v K)) =
        subsetPairProd σ K *
        (∏ x ∈ K, pairSign σ x u) *
        (∏ x ∈ K, pairSign σ x v) *
        pairSign σ u v := by
    intro u v huv huK hvK
    have hpair_eq : ∀ p : Fin n × Fin n, p.1 < p.2 →
        (if σ p.1 < σ p.2 then (1 : ℝ) else -1) = pairSign σ p.1 p.2 := fun p hp => by
      simp [pairSign, hp]
    let S := ((insert u (insert v K)) ×ˢ (insert u (insert v K))).filter
      (fun p : Fin n × Fin n => p.1 < p.2)
    let SK := (K ×ˢ K).filter (fun p : Fin n × Fin n => p.1 < p.2)
    let Su := S.filter (fun p => (p.1 = u ∧ p.2 ∈ K) ∨ (p.2 = u ∧ p.1 ∈ K))
    let Sv := S.filter (fun p => (p.1 = v ∧ p.2 ∈ K) ∨ (p.2 = v ∧ p.1 ∈ K))
    let Suv := S.filter (fun p => (p.1 = u ∧ p.2 = v) ∨ (p.1 = v ∧ p.2 = u))
    have hSpart : S = SK ∪ (Su ∪ (Sv ∪ Suv)) := by
      ext ⟨x, y⟩
      simp only [S, SK, Su, Sv, Suv, Finset.mem_union, Finset.mem_filter, Finset.mem_product,
        Finset.mem_insert]
      constructor
      · rintro ⟨⟨rfl | rfl | hxK, rfl | rfl | hyK⟩, hxy⟩
        · exact absurd hxy (lt_irrefl _)
        · exact Or.inr (Or.inr (Or.inr
            ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, hxy⟩, Or.inl ⟨rfl, rfl⟩⟩))
        · exact Or.inr (Or.inl ⟨⟨⟨Or.inl rfl, Or.inr (Or.inr hyK)⟩, hxy⟩, Or.inl ⟨rfl, hyK⟩⟩)
        · exact Or.inr (Or.inr (Or.inr
            ⟨⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hxy⟩, Or.inr ⟨rfl, rfl⟩⟩))
        · exact absurd hxy (lt_irrefl _)
        · exact Or.inr (Or.inr (Or.inl
            ⟨⟨⟨Or.inr (Or.inl rfl), Or.inr (Or.inr hyK)⟩, hxy⟩, Or.inl ⟨rfl, hyK⟩⟩))
        · exact Or.inr (Or.inl ⟨⟨⟨Or.inr (Or.inr hxK), Or.inl rfl⟩, hxy⟩, Or.inr ⟨rfl, hxK⟩⟩)
        · exact Or.inr (Or.inr (Or.inl
            ⟨⟨⟨Or.inr (Or.inr hxK), Or.inr (Or.inl rfl)⟩, hxy⟩, Or.inr ⟨rfl, hxK⟩⟩))
        · exact Or.inl ⟨⟨hxK, hyK⟩, hxy⟩
      · rintro (⟨⟨hxK, hyK⟩, hxy⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact ⟨⟨Or.inr (Or.inr hxK), Or.inr (Or.inr hyK)⟩, hxy⟩
        · exact h
        · exact h
        · exact h
    have hd1 : Disjoint SK (Su ∪ (Sv ∪ Suv)) := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [SK, Finset.mem_filter, Finset.mem_product] at h1
      simp only [Su, Sv, Suv, Finset.mem_union, Finset.mem_filter] at h2
      rcases h2 with ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ | ⟨_, ⟨rfl, _⟩ | ⟨rfl, _⟩⟩ |
          ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact huK h1.1.1
      · exact huK h1.1.2
      · exact hvK h1.1.1
      · exact hvK h1.1.2
      · exact huK h1.1.1
      · exact hvK h1.1.1
    have hd2 : Disjoint Su (Sv ∪ Suv) := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Su, Finset.mem_filter] at h1
      simp only [Sv, Suv, Finset.mem_union, Finset.mem_filter] at h2
      rcases h1.2 with ⟨rfl, hyK⟩ | ⟨rfl, hxK⟩ <;>
        rcases h2 with ⟨_, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩ | ⟨_, ⟨h1', h2'⟩ | ⟨h1', h2'⟩⟩
      · exact huv h1'
      · exact hvK (h1' ▸ hyK)
      · exact hvK (h2' ▸ hyK)
      · exact huv h1'
      · exact hvK (h1' ▸ hxK)
      · exact huv h1'
      · exact huv h2'
      · exact hvK (h1' ▸ hxK)
    have hd3 : Disjoint Sv Suv := by
      rw [Finset.disjoint_left]
      intro ⟨x, y⟩ h1 h2
      simp only [Sv, Finset.mem_filter] at h1
      simp only [Suv, Finset.mem_filter] at h2
      rcases h1.2 with ⟨rfl, hyK⟩ | ⟨rfl, hxK⟩ <;> rcases h2.2 with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
      · exact huv h1'.symm
      · exact huK (h2' ▸ hyK)
      · exact huK (h1' ▸ hxK)
      · exact huv h2'.symm
    have hprod_K : ∀ (w : Fin n) (hwK : w ∉ K) (Sw : Finset (Fin n × Fin n)),
        Sw = S.filter (fun p => (p.1 = w ∧ p.2 ∈ K) ∨ (p.2 = w ∧ p.1 ∈ K)) →
        w ∈ insert u (insert v K) →
        (∏ p ∈ Sw, if σ p.1 < σ p.2 then (1 : ℝ) else -1) = ∏ x ∈ K, pairSign σ x w := by
      intro w hwK Sw hSw hwS
      rw [hSw]
      apply Finset.prod_bij (fun (p : Fin n × Fin n) _ => if p.1 = w then p.2 else p.1)
      · intro p hp
        simp only [Finset.mem_filter] at hp
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp [h1, h2]
        · have hne : p.1 ≠ w := fun h => hwK (h ▸ h2)
          simp [hne, h2]
      · intro p1 hp1 p2 hp2 h
        simp only [S, Finset.mem_filter, Finset.mem_product] at hp1 hp2
        rcases hp1.2 with ⟨h11, h12⟩ | ⟨h11, h12⟩ <;> rcases hp2.2 with ⟨h21, h22⟩ | ⟨h21, h22⟩
        · simp only [h11, h21, ↓reduceIte] at h
          exact Prod.ext (h11.trans h21.symm) h
        · have hne2 : p2.1 ≠ w := fun he => hwK (he ▸ h22)
          simp only [h11, hne2, ↓reduceIte] at h
          have : w < p2.1 := by rw [← h11, ← h]; exact hp1.1.2
          have : p2.1 < w := by rw [← h21]; exact hp2.1.2
          exact absurd ‹w < p2.1› (lt_asymm ‹p2.1 < w›)
        · have hne1 : p1.1 ≠ w := fun he => hwK (he ▸ h12)
          simp only [hne1, h21, ↓reduceIte] at h
          have : p1.1 < w := by rw [← h11]; exact hp1.1.2
          have : w < p1.1 := by rw [← h21, h]; exact hp2.1.2
          exact absurd ‹w < p1.1› (lt_asymm ‹p1.1 < w›)
        · have hne1 : p1.1 ≠ w := fun he => hwK (he ▸ h12)
          have hne2 : p2.1 ≠ w := fun he => hwK (he ▸ h22)
          simp only [hne1, hne2, ↓reduceIte] at h
          exact Prod.ext h (h11.trans h21.symm)
      · intro x hxK
        have hxw : x ≠ w := fun h => hwK (h ▸ hxK)
        rcases lt_or_gt_of_ne hxw with hlt | hgt
        · refine ⟨(x, w), ?_, by simp [hxw]⟩
          simp [S, hxK, hwS, hlt]
        · refine ⟨(w, x), ?_, by simp⟩
          simp [S, hxK, hwS, hgt]
      · intro p hp
        simp only [S, Finset.mem_filter, Finset.mem_product] at hp
        rw [hpair_eq p hp.1.2]
        rcases hp.2 with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · simp only [h1, ↓reduceIte]
          exact pairSign_comm σ σ.injective (ne_of_lt (h1 ▸ hp.1.2))
        · have hne : p.1 ≠ w := fun h => hwK (h ▸ h2)
          simp [hne, h1]
    have hprod_uv : (∏ p ∈ Suv, if σ p.1 < σ p.2 then (1 : ℝ) else -1) = pairSign σ u v := by
      rcases lt_or_gt_of_ne huv with hlt | hgt
      · have hSuv : Suv = {(u, v)} := by
          ext ⟨x, y⟩
          simp only [Suv, S, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hxy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact ⟨rfl, rfl⟩
            · exact absurd hxy (lt_asymm hlt)
          · rintro ⟨rfl, rfl⟩
            exact ⟨⟨⟨Or.inl rfl, Or.inr (Or.inl rfl)⟩, hlt⟩, Or.inl ⟨rfl, rfl⟩⟩
        rw [hSuv, Finset.prod_singleton, hpair_eq (u, v) hlt]
      · have hSuv : Suv = {(v, u)} := by
          ext ⟨x, y⟩
          simp only [Suv, S, Finset.mem_filter, Finset.mem_product, Finset.mem_insert,
            Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hxy⟩, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
            · exact absurd hxy (lt_asymm hgt)
            · exact ⟨rfl, rfl⟩
          · rintro ⟨rfl, rfl⟩
            exact ⟨⟨⟨Or.inr (Or.inl rfl), Or.inl rfl⟩, hgt⟩, Or.inr ⟨rfl, rfl⟩⟩
        rw [hSuv, Finset.prod_singleton, hpair_eq (v, u) hgt, pairSign_comm σ σ.injective huv.symm]
    unfold subsetPairProd
    change ∏ p ∈ S, _ = _
    rw [hSpart, Finset.prod_union hd1, Finset.prod_union hd2, Finset.prod_union hd3,
      hprod_K u huK Su rfl (by simp), hprod_K v hvK Sv rfl (by simp), hprod_uv]
    ring
  -- Apply `hval` to the 4 sets `K ∪ {a, c}`, `K ∪ {a, d}`, `K ∪ {b, c}`, `K ∪ {b, d}`!
  have heq_set : ∀ (u v : Fin n), u ≠ v → u ∉ K → v ∉ K →
      (s u * s v * ∏ x ∈ K, s x) *
      (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x u) * (∏ x ∈ K, pairSign σ x v) *
        pairSign σ u v) = ε := by
    intro u v huv huK hvK
    have hv_not : u ∉ insert v K := by simp [huv, huK]
    let J : KSet k n := ⟨insert u (insert v K), by
      rw [Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hvK, hKcard]; omega⟩
    have h := hval J
    simp only [J, Finset.prod_insert hv_not, Finset.prod_insert hvK] at h
    rw [hsplit u v huv huK hvK] at h
    linarith [h]
  have h1 := heq_set a c hac haK hcK
  have h2 := heq_set a d had haK hdK
  have h3 := heq_set b c hbc hbK hcK
  have h4 := heq_set b d hbd hbK hdK
  have hsq_s : ∀ x : Fin n, s x * s x = 1 := fun x => by
    rcases hs x with h | h <;> rw [h] <;> norm_num
  have hsq_prod_s : (∏ x ∈ K, s x) * (∏ x ∈ K, s x) = 1 := by
    rw [← Finset.prod_mul_distrib]; exact Finset.prod_eq_one fun x _ => hsq_s x
  have hsq_prod_p : ∀ w : Fin n, (∏ x ∈ K, pairSign σ x w) * (∏ x ∈ K, pairSign σ x w) = 1 :=
    fun w => by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_eq_one fun x _ => pairSign_sq σ x w
  have hsq_SK : subsetPairProd σ K * subsetPairProd σ K = 1 := by
    unfold subsetPairProd
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun p _ => by split_ifs <;> norm_num
  have hε2 : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
  have hmul4 :
      ((s a * s c * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x a) * (∏ x ∈ K, pairSign σ x c) *
          pairSign σ a c)) *
      ((s a * s d * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x a) * (∏ x ∈ K, pairSign σ x d) *
          pairSign σ a d)) *
      ((s b * s c * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x b) * (∏ x ∈ K, pairSign σ x c) *
          pairSign σ b c)) *
      ((s b * s d * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x b) * (∏ x ∈ K, pairSign σ x d) *
          pairSign σ b d)) = (ε * ε) * (ε * ε) := by
    rw [h1, h2, h3, h4]; ring
  rw [hε2, one_mul] at hmul4
  have hsimp :
      ((s a * s c * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x a) * (∏ x ∈ K, pairSign σ x c) *
          pairSign σ a c)) *
      ((s a * s d * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x a) * (∏ x ∈ K, pairSign σ x d) *
          pairSign σ a d)) *
      ((s b * s c * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x b) * (∏ x ∈ K, pairSign σ x c) *
          pairSign σ b c)) *
      ((s b * s d * ∏ x ∈ K, s x) *
        (subsetPairProd σ K * (∏ x ∈ K, pairSign σ x b) * (∏ x ∈ K, pairSign σ x d) *
          pairSign σ b d)) =
      (s a * s a) * (s b * s b) * (s c * s c) * (s d * s d) *
      ((∏ x ∈ K, s x) * (∏ x ∈ K, s x)) * ((∏ x ∈ K, s x) * (∏ x ∈ K, s x)) *
      (subsetPairProd σ K * subsetPairProd σ K) * (subsetPairProd σ K * subsetPairProd σ K) *
      ((∏ x ∈ K, pairSign σ x a) * (∏ x ∈ K, pairSign σ x a)) *
      ((∏ x ∈ K, pairSign σ x b) * (∏ x ∈ K, pairSign σ x b)) *
      ((∏ x ∈ K, pairSign σ x c) * (∏ x ∈ K, pairSign σ x c)) *
      ((∏ x ∈ K, pairSign σ x d) * (∏ x ∈ K, pairSign σ x d)) *
      (pairSign σ a c * pairSign σ a d * pairSign σ b c * pairSign σ b d) := by ring
  rw [hsimp, hsq_s a, hsq_s b, hsq_s c, hsq_s d, hsq_prod_s, hsq_SK,
    hsq_prod_p a, hsq_prod_p b, hsq_prod_p c, hsq_prod_p d] at hmul4
  linarith

/-- Injectivity of `dihedralToPerm (m + 1)` for `m ≥ 3` (i.e. `n ≥ 4`). -/
lemma dihedralToPerm_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (dihedralToPerm (m + 1)) := by
  rw [injective_iff_map_eq_one]
  intro x hx
  have : Fact (1 < m + 1) := ⟨by omega⟩
  let e := ZMod.finEquiv (m + 1)
  have htwo : (2 : ZMod (m + 1)) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod (m + 1)) = 0 := by simpa using h2
    have hval := congrArg ZMod.val h2'
    rw [ZMod.val_zero, ZMod.val_natCast_of_lt (by omega : 2 < m + 1)] at hval
    omega
  have hz : ∀ z : ZMod (m + 1), dihedralZModHom m x z = z := by
    intro z
    have h0 := congrFun (congrArg DFunLike.coe hx) (e.symm z)
    change e.symm (dihedralZModHom m x (e (e.symm z))) = e.symm z at h0
    rw [e.apply_symm_apply] at h0
    exact e.symm.injective h0
  cases x with
  | r i =>
    have h0 := hz 0
    simp only [dihedralZModHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.subRight_apply,
      zero_sub, neg_eq_zero] at h0
    subst h0; rfl
  | sr i =>
    have h0 := hz 0
    have h1 := hz 1
    simp only [dihedralZModHom, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.subLeft_apply,
      sub_zero] at h0 h1
    rw [h0, zero_sub] at h1
    exact absurd (by linear_combination -h1 : (2 : ZMod (m + 1)) = 0) htwo

/-- Dihedral generators `r (-1)` (cyclic shift) and `sr (-1)` (reversal) lift to `SymGL k n`. -/
lemma dihedral_lift_exists {k m : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    ∀ x : DihedralGroup (m + 1),
      ∃ (s : Fin (m + 1) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
        signedPermGL (dihedralToPerm (m + 1) x) s hs ∈ SymGL k (m + 1) := by
  have : Fact (1 < m + 1) := ⟨by omega⟩
  let e := ZMod.finEquiv (m + 1)
  have hval_e : ∀ w : Fin (m + 1), (e w).val = w.1 := fun _ => rfl
  -- Generator 1: cyclic shift `r (-1)` (`j ↦ j + 1 mod (m + 1)`)
  have hgen_r : ∃ (s : Fin (m + 1) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
      signedPermGL (dihedralToPerm (m + 1) (DihedralGroup.r (-1))) s hs ∈ SymGL k (m + 1) := by
    let σ := dihedralToPerm (m + 1) (DihedralGroup.r (-1))
    let s : Fin (m + 1) → ℝ := fun j => if j.1 = m then (-1 : ℝ) ^ (k - 1) else 1
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by
      dsimp only [s]
      split_ifs
      · rcases Nat.even_or_odd (k - 1) with ⟨t, ht⟩ | ⟨t, ht⟩
        · left; rw [ht, ← two_mul, pow_mul]; norm_num
        · right; rw [ht, pow_add, pow_mul]; norm_num
      · exact Or.inl rfl
    refine ⟨s, hs, ?_⟩
    rw [signedPermGL_mem_SymGL_iff hk (by omega)]
    refine ⟨1, Or.inl rfl, fun J => ?_⟩
    have hσ_val : ∀ j : Fin (m + 1), (σ j).1 = if j.1 = m then 0 else j.1 + 1 := by
      intro j
      have he : e (σ j) = e j + 1 := by
        change e (e.symm (e j - (-1))) = e j + 1
        rw [e.apply_symm_apply, sub_neg_eq_add]
      have hv := congrArg ZMod.val he
      rw [hval_e (σ j), ZMod.val_add, hval_e j, ZMod.val_one] at hv
      by_cases hjm : j.1 = m
      · rw [if_pos hjm, hv, hjm, Nat.mod_self]
      · rw [if_neg hjm, hv, Nat.mod_eq_of_lt (by omega)]
    let top : Fin (m + 1) := ⟨m, by omega⟩
    by_cases htop : top ∈ J.1
    · have hprod_s : (∏ j ∈ J.1, s j) = (-1 : ℝ) ^ (k - 1) := by
        rw [Finset.prod_eq_single top]
        · simp [s, top]
        · intro j _ hj; simp [s, show j.1 ≠ m from fun h => hj (Fin.ext h)]
        · intro h; exact absurd htop h
      have hprod_p : subsetPairProd σ J.1 = (-1 : ℝ) ^ (k - 1) := by
        unfold subsetPairProd
        rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
        congr 1
        have hfilt : ((J.1 ×ˢ J.1).filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2)).filter
            (fun p => ¬ σ p.1 < σ p.2) = (J.1.erase top).map
              ⟨fun j => (j, top), fun a b h => congrArg Prod.fst h⟩ := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map, Finset.mem_erase]
          constructor
          · rintro ⟨⟨⟨haJ, hbJ⟩, hab⟩, hnot⟩
            have hbm : b.1 = m := by
              by_contra hne
              have ha_lt : a.1 < m := by omega
              have h1 := hσ_val a
              have h2 := hσ_val b
              rw [if_neg (ne_of_lt ha_lt)] at h1
              rw [if_neg hne] at h2
              exact hnot (Fin.lt_def.mpr (by rw [h1, h2]; omega))
            have hbtop : b = top := Fin.ext hbm
            have hatop : a ≠ top := ne_of_lt (hbtop ▸ hab)
            exact ⟨a, ⟨hatop, haJ⟩, Prod.ext rfl hbtop.symm⟩
          · rintro ⟨x, ⟨hxtop, hxJ⟩, hpair⟩
            rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
            have hxlt : x.1 < m := by
              have : x.1 ≠ m := fun h => hxtop (Fin.ext h)
              omega
            refine ⟨⟨⟨hxJ, htop⟩, Fin.lt_def.mpr hxlt⟩, ?_⟩
            have h1 : (σ x).1 = x.1 + 1 := by
              have := hσ_val x; rwa [if_neg (ne_of_lt hxlt)] at this
            have h2 : (σ top).1 = 0 := by simpa [top] using hσ_val top
            intro hlt
            have : (σ x).1 < (σ top).1 := hlt
            omega
        rw [hfilt, Finset.card_map, Finset.card_erase_of_mem htop, J.2]
      rw [hprod_s, hprod_p, ← pow_add, ← two_mul, pow_mul]; norm_num
    · have hprod_s : (∏ j ∈ J.1, s j) = 1 := Finset.prod_eq_one fun j hj => by
        have hjm : j.1 ≠ m := fun h => htop ((Fin.ext h : j = top) ▸ hj)
        simp [s, hjm]
      have hprod_p : subsetPairProd σ J.1 = 1 := by
        unfold subsetPairProd
        apply Finset.prod_eq_one
        intro p hp
        simp only [Finset.mem_filter, Finset.mem_product] at hp
        have h1m : p.1.1 ≠ m := fun h => htop ((Fin.ext h : p.1 = top) ▸ hp.1.1)
        have h2m : p.2.1 ≠ m := fun h => htop ((Fin.ext h : p.2 = top) ▸ hp.1.2)
        have h1 := hσ_val p.1
        have h2 := hσ_val p.2
        rw [if_neg h1m] at h1
        rw [if_neg h2m] at h2
        have hlt : σ p.1 < σ p.2 :=
          Fin.lt_def.mpr (by rw [h1, h2]; have : p.1.1 < p.2.1 := hp.2; omega)
        rw [if_pos hlt]
      rw [hprod_s, hprod_p, one_mul]
  -- Generator 2: reversal `sr (-1)` (`j ↦ m - j`)
  have hgen_sr : ∃ (s : Fin (m + 1) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
      signedPermGL (dihedralToPerm (m + 1) (DihedralGroup.sr (-1))) s hs ∈ SymGL k (m + 1) := by
    let σ := dihedralToPerm (m + 1) (DihedralGroup.sr (-1))
    refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
    rw [signedPermGL_mem_SymGL_iff hk (by omega)]
    let N : ℕ := ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin k × Fin k => p.1 < p.2)).card
    refine ⟨(-1 : ℝ) ^ N, by
      rcases Nat.even_or_odd N with ⟨t, ht⟩ | ⟨t, ht⟩
      · left; rw [ht, ← two_mul, pow_mul]; norm_num
      · right; rw [ht, pow_add, pow_mul]; norm_num, fun J => ?_⟩
    have hσ_val : ∀ j : Fin (m + 1), (σ j).1 = m - j.1 := by
      intro j
      have hneg1 : ((-1 : ZMod (m + 1))) = ((m : ℕ) : ZMod (m + 1)) := by
        have h0 : ((m + 1 : ℕ) : ZMod (m + 1)) = 0 := ZMod.natCast_self (m + 1)
        push_cast at h0
        linear_combination -h0
      have he : e (σ j) = ((m - j.1 : ℕ) : ZMod (m + 1)) := by
        change e (e.symm ((-1) - e j)) = _
        rw [e.apply_symm_apply, hneg1, Nat.cast_sub (by omega : j.1 ≤ m)]
        have hj : ((j.1 : ℕ) : ZMod (m + 1)) = e j := by
          rw [← hval_e j, ZMod.natCast_zmod_val]
        rw [hj]
      have hv := congrArg ZMod.val he
      rw [hval_e (σ j), ZMod.val_natCast_of_lt (by omega : m - j.1 < m + 1)] at hv
      exact hv
    simp only [Finset.prod_const_one, one_mul]
    unfold subsetPairProd
    have hall_neg : ∀ p ∈ (J.1 ×ˢ J.1).filter (fun p : Fin (m + 1) × Fin (m + 1) => p.1 < p.2),
        (if σ p.1 < σ p.2 then (1 : ℝ) else -1) = -1 := by
      intro p hp
      have hlt : p.1.1 < p.2.1 := (Finset.mem_filter.mp hp).2
      rw [if_neg]
      intro hlt'
      have h1 := hσ_val p.1
      have h2 := hσ_val p.2
      have : (σ p.1).1 < (σ p.2).1 := hlt'
      omega
    rw [Finset.prod_congr rfl hall_neg, Finset.prod_const]
    congr 1
    symm
    apply Finset.card_bij (fun (p : Fin k × Fin k) _ =>
      (J.1.orderEmbOfFin J.2 p.1, J.1.orderEmbOfFin J.2 p.2))
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp ⊢
      exact ⟨⟨Finset.orderEmbOfFin_mem J.1 J.2 p.1, Finset.orderEmbOfFin_mem J.1 J.2 p.2⟩,
        (J.1.orderEmbOfFin J.2).lt_iff_lt.mpr hp⟩
    · intro p1 _ p2 _ h
      exact Prod.ext ((J.1.orderEmbOfFin J.2).injective (congrArg Prod.fst h))
        ((J.1.orderEmbOfFin J.2).injective (congrArg Prod.snd h))
    · intro q hq
      simp only [Finset.mem_filter, Finset.mem_product] at hq
      have h1 : q.1 ∈ Set.range (J.1.orderEmbOfFin J.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hq.1.1
      have h2 : q.2 ∈ Set.range (J.1.orderEmbOfFin J.2) := by
        rw [Finset.range_orderEmbOfFin]; exact hq.1.2
      rcases h1 with ⟨c1, hc1⟩
      rcases h2 with ⟨c2, hc2⟩
      refine ⟨(c1, c2), ?_, Prod.ext hc1 hc2⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      exact (J.1.orderEmbOfFin J.2).lt_iff_lt.mp (by rw [hc1, hc2]; exact hq.2)
  -- Close under multiplication using `signedPermMat_mul` and subgroup closure of `SymGL`!
  have hmul_lift : ∀ a b : DihedralGroup (m + 1),
      (∃ (sa : Fin (m + 1) → ℝ) (hsa : ∀ j, sa j = 1 ∨ sa j = -1),
        signedPermGL (dihedralToPerm (m + 1) a) sa hsa ∈ SymGL k (m + 1)) →
      (∃ (sb : Fin (m + 1) → ℝ) (hsb : ∀ j, sb j = 1 ∨ sb j = -1),
        signedPermGL (dihedralToPerm (m + 1) b) sb hsb ∈ SymGL k (m + 1)) →
      ∃ (s : Fin (m + 1) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
        signedPermGL (dihedralToPerm (m + 1) (a * b)) s hs ∈ SymGL k (m + 1) := by
    rintro a b ⟨sa, hsa, ha⟩ ⟨sb, hsb, hb⟩
    let s : Fin (m + 1) → ℝ := fun j => sa (dihedralToPerm (m + 1) b j) * sb j
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by
      dsimp only [s]
      rcases hsa _ with h1 | h1 <;> rcases hsb j with h2 | h2 <;> rw [h1, h2] <;> norm_num
    refine ⟨s, hs, ?_⟩
    have heq : signedPermGL (dihedralToPerm (m + 1) (a * b)) s hs =
        signedPermGL (dihedralToPerm (m + 1) a) sa hsa *
        signedPermGL (dihedralToPerm (m + 1) b) sb hsb := by
      apply Units.ext
      change signedPermMat _ s = signedPermMat _ sa * signedPermMat _ sb
      rw [signedPermMat_mul, map_mul]
    rw [heq]
    exact (SymGL k (m + 1)).mul_mem ha hb
  have hpow_r : ∀ t : ℕ,
      ∃ (s : Fin (m + 1) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
        signedPermGL (dihedralToPerm (m + 1) (DihedralGroup.r (- (t : ZMod (m + 1))))) s hs ∈
          SymGL k (m + 1) := by
    intro t
    induction t with
    | zero =>
      refine ⟨fun _ => 1, fun _ => Or.inl rfl, ?_⟩
      have h1 : signedPermGL (dihedralToPerm (m + 1) (DihedralGroup.r (-((0 : ℕ) : ZMod (m + 1)))))
          (fun _ => 1) (fun _ => Or.inl rfl) = 1 := by
        apply Units.ext
        ext i j
        have hr0 : dihedralToPerm (m + 1) (DihedralGroup.r (-((0 : ℕ) : ZMod (m + 1)))) = 1 := by
          simp only [Nat.cast_zero, neg_zero]; exact map_one _
        rw [hr0]
        change signedPermMat 1 (fun _ => 1) i j = (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j
        by_cases hij : i = j <;> simp [signedPermMat, Matrix.one_apply, hij]
      rw [h1]; exact (SymGL k (m + 1)).one_mem
    | succ t ih =>
      have hmul : DihedralGroup.r (-((t + 1 : ℕ) : ZMod (m + 1))) =
          DihedralGroup.r (-(t : ZMod (m + 1))) * DihedralGroup.r (-1) := by
        change DihedralGroup.r _ = DihedralGroup.r (-(t : ZMod (m + 1)) + (-1))
        congr 1; push_cast; ring
      rw [hmul]
      exact hmul_lift _ _ ih hgen_r
  have hall_r : ∀ i : ZMod (m + 1),
      ∃ (s : Fin (m + 1) → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
        signedPermGL (dihedralToPerm (m + 1) (DihedralGroup.r i)) s hs ∈ SymGL k (m + 1) := by
    intro i
    have hi : -((-i).val : ZMod (m + 1)) = i := by rw [ZMod.natCast_zmod_val, neg_neg]
    rw [← hi]
    exact hpow_r (-i).val
  intro x
  cases x with
  | r i => exact hall_r i
  | sr i =>
    have hmul : DihedralGroup.sr i = DihedralGroup.sr (-1) * DihedralGroup.r (i + 1) := by
      change DihedralGroup.sr i = DihedralGroup.sr (-1 + (i + 1))
      congr 1; ring
    rw [hmul]
    exact hmul_lift _ _ hgen_sr (hall_r (i + 1))

/-- Unified classification lemma producing both `SymPGL ≃* PosTorus ⋊ G` and `SymPO ≃* G`. -/
lemma classify_sym_groups {k n : ℕ} {G : Type*} [Group G]
    (hk : 1 ≤ k) (hkn : k < n) (ι : G →* Equiv.Perm (Fin n))
    (hι_inj : Function.Injective ι)
    (hnec : ∀ (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
      signedPermGL σ s hs ∈ SymGL k n → σ ∈ ι.range)
    (hsuf : ∀ x : G, ∃ (s : Fin n → ℝ) (hs : ∀ j, s j = 1 ∨ s j = -1),
      signedPermGL (ι x) s hs ∈ SymGL k n) :
    Nonempty (SymPGL k n ≃* PosTorus n ⋊[(permAction n).comp ι] G) ∧
    Nonempty (SymPO k n ≃* G) := by
  have hn : 0 < n := by omega
  let q : GL (Fin n) ℝ →* PGL n := QuotientGroup.mk' (Subgroup.center (GL (Fin n) ℝ))
  -- Choose canonical signed permutation lift `w x ∈ SymGL k n ∩ orthGL n` for each `x : G`.
  choose sw hsw hw_mem using hsuf
  let wGL : G → GL (Fin n) ℝ := fun x => signedPermGL (ι x) (sw x) (hsw x)
  have hw_orth : ∀ x : G, wGL x ∈ orthGL n := fun x => signedPermGL_mem_orthGL _ _ _
  have hw_mul : ∀ x y : G, q (wGL (x * y)) = q (wGL x) * q (wGL y) := by
    intro x y
    rw [← map_mul]
    let sxy : Fin n → ℝ := fun j => sw x (ι y j) * sw y j
    have hsxy : ∀ j, sxy j = 1 ∨ sxy j = -1 := fun j => by
      dsimp only [sxy]
      rcases hsw x _ with h1 | h1 <;> rcases hsw y j with h2 | h2 <;> rw [h1, h2] <;> norm_num
    have hprod_eq : wGL x * wGL y = signedPermGL (ι (x * y)) sxy hsxy := by
      apply Units.ext
      change signedPermMat (ι x) (sw x) * signedPermMat (ι y) (sw y) =
        signedPermMat (ι (x * y)) sxy
      rw [signedPermMat_mul, map_mul]
    have hmem_prod : signedPermGL (ι (x * y)) sxy hsxy ∈ SymGL k n := by
      rw [← hprod_eq]
      exact (SymGL k n).mul_mem (hw_mem x) (hw_mem y)
    rw [hprod_eq]
    exact signedPermGL_unique_in_PGL hk hkn (ι (x * y)) (sw (x * y)) sxy (hsw (x * y)) hsxy
      (hw_mem (x * y)) hmem_prod
  -- Build `wPO : G →* SymPO k n` and prove it is bijective!
  let wPO : G →* SymPO k n :=
    { toFun := fun x => ⟨q (wGL x), ⟨⟨wGL x, hw_mem x, rfl⟩, ⟨wGL x, hw_orth x, rfl⟩⟩⟩
      map_one' := by
        apply Subtype.ext
        change q (wGL 1) = q 1
        have h1 : (1 : GL (Fin n) ℝ) = signedPermGL (ι 1) (fun _ => 1) (fun _ => Or.inl rfl) := by
          apply Units.ext; ext i j; rw [map_one]
          change (1 : Matrix (Fin n) (Fin n) ℝ) i j = signedPermMat 1 (fun _ => 1) i j
          by_cases hij : i = j <;> simp [signedPermMat, Matrix.one_apply, hij]
        rw [h1]
        exact signedPermGL_unique_in_PGL hk hkn (ι 1) (sw 1) (fun _ => 1) (hsw 1)
          (fun _ => Or.inl rfl) (hw_mem 1) (h1 ▸ (SymGL k n).one_mem)
      map_mul' := fun x y => Subtype.ext (hw_mul x y) }
  -- Helper: any monomial matrix in `GL_n(ℝ)` factors as `posDiagGL d * signedPermGL σ s`.
  have hfactor : ∀ (g : GL (Fin n) ℝ), g ∈ SymGL k n →
      ∃ (d : Fin n → NNRealˣ) (σ : Equiv.Perm (Fin n)) (s : Fin n → ℝ)
        (hs : ∀ j, s j = 1 ∨ s j = -1),
        g = posDiagGL d * signedPermGL σ s hs ∧ signedPermGL σ s hs ∈ SymGL k n := by
    intro g hg
    rcases SymGL_is_monomial hk hkn g hg with ⟨σ, c, hc, hg_eq⟩
    let d : Fin n → NNRealˣ := fun i =>
      Units.mk0 ⟨|c (σ.symm i)|, abs_nonneg _⟩ (by
        intro h0
        have : |c (σ.symm i)| = 0 := congrArg NNReal.toReal h0
        exact hc (σ.symm i) (abs_eq_zero.mp this))
    let s : Fin n → ℝ := fun j => if 0 < c j then 1 else -1
    have hs : ∀ j, s j = 1 ∨ s j = -1 := fun j => by dsimp only [s]; split_ifs <;> simp
    have hfac : g = posDiagGL d * signedPermGL σ s hs := by
      apply Units.ext
      ext i j
      rw [hg_eq i j]
      change _ = (Matrix.diagonal (fun r => |c (σ.symm r)|) * signedPermMat σ s) i j
      rw [Matrix.diagonal_mul]
      simp only [signedPermMat]
      by_cases hij : i = σ j
      · subst hij
        simp only [↓reduceIte, Equiv.symm_apply_apply, s]
        rcases lt_or_gt_of_ne (hc j) with hlt | hgt
        · rw [if_neg (not_lt_of_gt hlt), abs_of_neg hlt]; ring
        · rw [if_pos hgt, abs_of_pos hgt, mul_one]
      · simp [hij]
    have hs_mem : signedPermGL σ s hs ∈ SymGL k n := by
      have : signedPermGL σ s hs = (posDiagGL d)⁻¹ * g := by rw [hfac, inv_mul_cancel_left]
      rw [this]
      exact (SymGL k n).mul_mem ((SymGL k n).inv_mem (posDiagGL_mem_SymGL d)) hg
    exact ⟨d, σ, s, hs, hfac, hs_mem⟩
  -- Prove `wPO` is bijective!
  have hwPO_bij : Function.Bijective wPO := by
    constructor
    · intro x y hxy
      have hq : q (wGL x) = q (wGL y) := congrArg Subtype.val hxy
      have hmem_c : (wGL x)⁻¹ * wGL y ∈ Subgroup.center (GL (Fin n) ℝ) :=
        QuotientGroup.eq.mp hq
      rcases (mem_center_GL_iff hn _).mp hmem_c with ⟨c, hc⟩
      have hperm : ι x = ι y := by
        apply Equiv.ext
        intro j
        have hdiag := congrFun (congrFun hc j) j
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hdiag
        have hne : (c : ℝ) ≠ 0 := c.ne_zero
        change ((signedPermMat (ι x) (sw x))ᵀ * signedPermMat (ι y) (sw y)) j j = (c : ℝ) at hdiag
        rw [signedPermMat_transpose, signedPermMat_mul] at hdiag
        simp only [signedPermMat, Equiv.Perm.mul_apply] at hdiag
        by_cases heq : j = (ι x).symm (ι y j)
        · exact ((Equiv.symm_apply_eq (ι x)).mp heq.symm).symm
        · simp only [heq, ↓reduceIte] at hdiag
          exact absurd hdiag.symm hne
      exact hι_inj hperm
    · rintro ⟨u, ⟨⟨g1, hg1, rfl⟩, ⟨g2, hg2, hq12⟩⟩⟩
      have hdiff : g1⁻¹ * g2 ∈ Subgroup.center (GL (Fin n) ℝ) := QuotientGroup.eq.mp hq12.symm
      have hg2_sym : g2 ∈ SymGL k n := by
        have : g2 = g1 * (g1⁻¹ * g2) := by group
        rw [this]
        exact (SymGL k n).mul_mem hg1 (center_le_SymGL hn hdiff)
      rcases hfactor g2 hg2_sym with ⟨d, σ, s, hs, hg2_eq, hs_mem⟩
      -- Since `g2 ∈ orthGL n`, `d = 1`!
      have hd1 : d = 1 := by
        have horth : g2.val * g2.valᵀ = 1 := hg2
        rw [hg2_eq] at horth
        change (posDiagGL d).val * signedPermMat σ s *
          ((posDiagGL d).val * signedPermMat σ s)ᵀ = 1 at horth
        rw [Matrix.transpose_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (signedPermMat σ s), signedPermMat_mul_transpose σ s hs,
          Matrix.one_mul] at horth
        ext i
        have hi := congrFun (congrFun horth i) i
        dsimp only [posDiagGL] at hi
        rw [Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal] at hi
        simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hi
        have hpos : (0 : ℝ) ≤ ((d i : NNReal) : ℝ) := NNReal.coe_nonneg _
        change ((d i : NNReal) : ℝ) = 1
        nlinarith
      rcases hnec σ s hs hs_mem with ⟨x, rfl⟩
      refine ⟨x, Subtype.ext ?_⟩
      change q (wGL x) = q g1
      rw [← hq12, hg2_eq, hd1, posDiagGL_one, one_mul]
      exact signedPermGL_unique_in_PGL hk hkn (ι x) (sw x) s (hsw x) hs (hw_mem x) hs_mem
  -- Now build `PosTorus n ⋊ G →* SymPGL k n` via `SemidirectProduct.lift`!
  let fn : PosTorus n →* SymPGL k n :=
    QuotientGroup.lift (constPosHom n).range
      { toFun := fun d => ⟨q (posDiagGL d), ⟨posDiagGL d, posDiagGL_mem_SymGL d, rfl⟩⟩
        map_one' := Subtype.ext (by change q (posDiagGL 1) = 1; rw [posDiagGL_one, map_one])
        map_mul' := fun d1 d2 => Subtype.ext (by
          change q (posDiagGL (d1 * d2)) = q (posDiagGL d1) * q (posDiagGL d2)
          rw [posDiagGL_mul, map_mul]) }
      (by
        rintro d ⟨c, rfl⟩
        apply Subtype.ext
        change (QuotientGroup.mk (posDiagGL (constPosHom n c)) : PGL n) = 1
        rw [QuotientGroup.eq_one_iff, mem_center_GL_iff hn]
        have hne : ((c : NNReal) : ℝ) ≠ 0 := by exact_mod_cast c.ne_zero
        refine ⟨Units.mk0 ((c : NNReal) : ℝ) hne, ?_⟩
        ext i j
        by_cases hij : i = j <;> simp [posDiagGL, constPosHom, hij])
  let fg : G →* SymPGL k n := (Subgroup.inclusion inf_le_left).comp wPO
  have hconj : ∀ x : G,
      fn.comp (((permAction n).comp ι) x).toMonoidHom =
        (MulAut.conj (fg x)).toMonoidHom.comp fn := by
    intro x
    apply MonoidHom.ext
    refine Quotient.ind fun d => ?_
    apply Subtype.ext
    change q (posDiagGL (permPosVecHom n (ι x) d)) =
      q (wGL x) * q (posDiagGL d) * (q (wGL x))⁻¹
    rw [← map_inv, ← map_mul, ← map_mul, signedPermGL_conj_posDiag]
  let Φ : PosTorus n ⋊[(permAction n).comp ι] G →* SymPGL k n :=
    SemidirectProduct.lift fn fg hconj
  have hΦ_bij : Function.Bijective Φ := by
    constructor
    · rw [injective_iff_map_eq_one]
      rintro ⟨td, x⟩ h1
      refine Quotient.inductionOn td (fun d h1 => ?_) h1
      have hq1 : (QuotientGroup.mk (posDiagGL d * wGL x) : PGL n) = 1 := by
        have hv := congrArg Subtype.val h1
        change q (posDiagGL d) * q (wGL x) = 1 at hv
        rw [← map_mul] at hv
        exact hv
      have hmem_c : posDiagGL d * wGL x ∈ Subgroup.center (GL (Fin n) ℝ) :=
        (QuotientGroup.eq_one_iff _).mp hq1
      rcases (mem_center_GL_iff hn _).mp hmem_c with ⟨c, hc⟩
      have hιx : ι x = 1 := by
        apply Equiv.ext
        intro j
        have hjj := congrFun (congrFun hc j) j
        simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at hjj
        change (Matrix.diagonal (fun r => ((d r : NNReal) : ℝ)) *
          signedPermMat (ι x) (sw x)) j j = (c : ℝ) at hjj
        rw [Matrix.diagonal_mul] at hjj
        simp only [signedPermMat] at hjj
        by_cases h : j = ι x j
        · exact h.symm
        · rw [if_neg h, mul_zero] at hjj
          exact absurd hjj.symm c.ne_zero
      have hx1 : x = 1 := hι_inj (hιx.trans (map_one ι).symm)
      subst hx1
      have hfg1 : fg 1 = 1 := map_one fg
      have hfn1 : fn (QuotientGroup.mk d) = 1 := by
        have : Φ ⟨QuotientGroup.mk d, 1⟩ = fn (QuotientGroup.mk d) * fg 1 := rfl
        rw [this, hfg1, mul_one] at h1
        exact h1
      have hqd1 : (QuotientGroup.mk (posDiagGL d) : PGL n) = 1 := congrArg Subtype.val hfn1
      rcases (mem_center_GL_iff hn _).mp ((QuotientGroup.eq_one_iff _).mp hqd1) with ⟨c', hc'⟩
      have hc'_pos : 0 < (c' : ℝ) := by
        have h0 := congrFun (congrFun hc' ⟨0, hn⟩) ⟨0, hn⟩
        simp only [posDiagGL, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one] at h0
        rw [← h0]
        exact NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (d ⟨0, hn⟩).ne_zero)
      let cNN : NNRealˣ := Units.mk0 ⟨(c' : ℝ), le_of_lt hc'_pos⟩ (by
        intro h0; exact ne_of_gt hc'_pos (congrArg NNReal.toReal h0))
      have hd_const : d = constPosHom n cNN := by
        ext j
        have hj := congrFun (congrFun hc' j) j
        simp only [posDiagGL, Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
          smul_eq_mul, mul_one] at hj
        have hj' : ((d j : NNReal) : ℝ) = ((constPosHom n cNN j : NNReal) : ℝ) := hj
        exact hj'
      have htd1 : (QuotientGroup.mk d : PosTorus n) = 1 := by
        rw [QuotientGroup.eq_one_iff]
        exact ⟨cNN, hd_const.symm⟩
      exact SemidirectProduct.ext htd1 rfl
    · rintro ⟨u, ⟨g, hg, rfl⟩⟩
      rcases hfactor g hg with ⟨d, σ, s, hs, hg_eq, hs_mem⟩
      rcases hnec σ s hs hs_mem with ⟨x, rfl⟩
      refine ⟨⟨QuotientGroup.mk d, x⟩, Subtype.ext ?_⟩
      change q (posDiagGL d) * q (wGL x) = q g
      rw [hg_eq, map_mul]
      congr 1
      exact signedPermGL_unique_in_PGL hk hkn (ι x) (sw x) s (hsw x) hs (hw_mem x) hs_mem
  exact ⟨⟨(MulEquiv.ofBijective Φ hΦ_bij).symm⟩, ⟨(MulEquiv.ofBijective wPO hwPO_bij).symm⟩⟩

/-- Final proof of `OMA.S_mo_303323.main`. -/
theorem main_proof :
    ∀ (k n : ℕ), 1 ≤ k → k < n →
      ((k = 1 ∨ k = n - 1) →
        Nonempty (SymPGL k n ≃* PosTorus n ⋊[permAction n] Equiv.Perm (Fin n)) ∧
        Nonempty (SymPO k n ≃* Equiv.Perm (Fin n))) ∧
      ((2 ≤ k ∧ k ≤ n - 2) →
        Nonempty (SymPGL k n ≃* PosTorus n ⋊[dihedralAction n] DihedralGroup n) ∧
        Nonempty (SymPO k n ≃* DihedralGroup n)) := by
  intro k n hk hkn
  constructor
  · rintro (rfl | rfl)
    · exact classify_sym_groups hk hkn (MonoidHom.id _) Function.injective_id
        (fun σ _ _ _ => ⟨σ, rfl⟩)
        (fun σ => ⟨fun _ => 1, fun _ => Or.inl rfl, perm_lift_k1 hkn σ⟩)
    · have hn2 : 2 ≤ n := by omega
      exact classify_sym_groups hk hkn (MonoidHom.id _) Function.injective_id
        (fun σ _ _ _ => ⟨σ, rfl⟩)
        (fun σ => ⟨fun j => (-1 : ℝ) ^ (j.1 + (σ j).1), _, perm_lift_kn1 hn2 σ⟩)
  · rintro ⟨hk2, hkn2⟩
    have hn4 : 4 ≤ n := by omega
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hm3 : 3 ≤ m := by omega
    exact classify_sym_groups hk hkn (dihedralToPerm (m + 1)) (dihedralToPerm_injective hm3)
      (fun σ s hs hmem => by
        have h4 := four_pairSign_of_signedPerm_mem_SymGL hk2 hkn2 σ s hs hmem
        rcases perm_zmod_dihedral_of_four_pairSign hm3 σ h4 with ⟨a, hrot | href⟩
        · refine ⟨DihedralGroup.r a, Equiv.ext fun x => ?_⟩
          apply (ZMod.finEquiv (m + 1)).injective
          have h := hrot x
          change ZMod.finEquiv (m + 1) ((ZMod.finEquiv (m + 1)).symm
            (ZMod.finEquiv (m + 1) x - a)) = ZMod.finEquiv (m + 1) (σ x)
          rw [(ZMod.finEquiv (m + 1)).apply_symm_apply, h]
        · refine ⟨DihedralGroup.sr a, Equiv.ext fun x => ?_⟩
          apply (ZMod.finEquiv (m + 1)).injective
          have h := href x
          change ZMod.finEquiv (m + 1) ((ZMod.finEquiv (m + 1)).symm
            (a - ZMod.finEquiv (m + 1) x)) = ZMod.finEquiv (m + 1) (σ x)
          rw [(ZMod.finEquiv (m + 1)).apply_symm_apply, h])
      (dihedral_lift_exists hk (by omega))

end Sec4

end MO303323Proof

theorem OMA.solution : type_of% @OMA.S_mo_303323.main :=
  MO303323Proof.main_proof
