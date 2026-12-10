import OMAStatements.S_mo_312001

/- Crux.
For every pair of types I and J with J finite, every additive homomorphism
L : (I → ℤ) →+ (J → ℝ), and all a b c μ : ℝ satisfying
0 < a, a ≤ c, 2 * |b| ≤ a, 0 < μ, and
∀ z : I → ℤ, z ≠ 0 → μ ≤ sqNorm (L z),
for every z w : I → ℤ with z ≠ 0 or w ≠ 0, the quantity
a * sqNorm (L z) + c * sqNorm (L w) + 2 * b * ∑ j, L z j * L w j
is at least a * μ. If it equals a * μ, then
z = 0 or w = 0 or z = w or z = -w.
-/

open OMA.S_mo_312001
open scoped BigOperators

private theorem sq_nonneg' {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    0 ≤ sqNorm x := Finset.sum_nonneg fun _ _ => sq_nonneg _

private theorem sq_zero' {ι : Type*} [Fintype ι] : sqNorm (0 : ι → ℝ) = 0 := by
  simp [sqNorm]

private theorem sq_neg' {ι : Type*} [Fintype ι] (x : ι → ℝ) :
    sqNorm (-x) = sqNorm x := by
  simp [sqNorm]

private def binaryEnergy {ι : Type*} [Fintype ι] (a b c : ℝ) (x y : ι → ℝ) : ℝ :=
  a * sqNorm x + c * sqNorm y + 2 * b * ∑ j, x j * y j

private theorem binary_decompose {ι : Type*} [Fintype ι] (a b c : ℝ) (x y : ι → ℝ) :
    binaryEnergy a b c x y =
      (a - b) * sqNorm x + (c - b) * sqNorm y + b * sqNorm (x + y) := by
  unfold binaryEnergy sqNorm
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply]
  apply Finset.sum_congr rfl
  intro i _
  ring

private theorem binary_pos {I J : Type*} [Fintype J] (L : (I → ℤ) →+ (J → ℝ))
    (a b c μ : ℝ) (ha : 0 < a) (hc : a ≤ c) (hb : 0 ≤ b)
    (hab : 2 * b ≤ a) (hμ : 0 < μ)
    (hmin : ∀ z : I → ℤ, z ≠ 0 → μ ≤ sqNorm (L z))
    (z w : I → ℤ) (hn : z ≠ 0 ∨ w ≠ 0) :
    a * μ ≤ binaryEnergy a b c (L z) (L w) ∧
      (binaryEnergy a b c (L z) (L w) = a * μ → z = 0 ∨ w = 0 ∨ z + w = 0) := by
  by_cases hz : z = 0
  · subst z
    have hw := hmin w (hn.resolve_left (not_not_intro rfl))
    constructor
    · simp [binaryEnergy, sq_zero']
      exact (mul_le_mul_of_nonneg_right hc hμ.le).trans
        (mul_le_mul_of_nonneg_left hw (ha.le.trans hc))
    · exact fun _ => Or.inl rfl
  by_cases hw : w = 0
  · subst w
    constructor
    · simpa [binaryEnergy, sq_zero'] using mul_le_mul_of_nonneg_left (hmin z hz) ha.le
    · exact fun _ => Or.inr (Or.inl rfl)
  have h₁ := mul_le_mul_of_nonneg_left (hmin z hz) (show 0 ≤ a-b by linarith)
  have h₂ := mul_le_mul_of_nonneg_left (hmin w hw) (show 0 ≤ c-b by linarith)
  have h₃ := mul_nonneg hb (sq_nonneg' (L z + L w))
  have h₄ := mul_nonneg (show 0 ≤ c - 2*b by linarith) hμ.le
  rw [binary_decompose]
  constructor
  · linarith only [h₁, h₂, h₃, h₄]
  · intro he
    right
    right
    by_contra hzw
    have h₅ := mul_le_mul_of_nonneg_left (hmin (z+w) hzw) hb
    rw [map_add] at h₅
    have h₆ := mul_pos (show 0 < c-b by linarith) hμ
    linarith only [h₁, h₂, h₅, h₆, he]

private theorem binary_min {I J : Type*} [Fintype J] (L : (I → ℤ) →+ (J → ℝ))
    (a b c μ : ℝ) (ha : 0 < a) (hc : a ≤ c) (hab : 2 * |b| ≤ a) (hμ : 0 < μ)
    (hmin : ∀ z : I → ℤ, z ≠ 0 → μ ≤ sqNorm (L z))
    (z w : I → ℤ) (hn : z ≠ 0 ∨ w ≠ 0) :
    a * μ ≤ binaryEnergy a b c (L z) (L w) ∧
      (binaryEnergy a b c (L z) (L w) = a * μ → z = 0 ∨ w = 0 ∨ z = w ∨ z = -w) := by
  by_cases hb : 0 ≤ b
  · rw [abs_of_nonneg hb] at hab
    obtain ⟨h, he⟩ := binary_pos L a b c μ ha hc hb hab hμ hmin z w hn
    exact ⟨h, fun e => (he e).imp_right (Or.imp_right fun hzw =>
      Or.inr (eq_neg_of_add_eq_zero_left hzw))⟩
  · have hb' := le_of_lt (lt_of_not_ge hb)
    rw [abs_of_nonpos hb'] at hab
    have hn' : z ≠ 0 ∨ -w ≠ 0 := hn.imp_right fun hw => neg_ne_zero.mpr hw
    obtain ⟨h, he⟩ := binary_pos L a (-b) c μ ha hc (neg_nonneg.mpr hb') hab hμ hmin z (-w) hn'
    have hE : binaryEnergy a (-b) c (L z) (L (-w)) = binaryEnergy a b c (L z) (L w) := by
      rw [map_neg]
      simp only [binaryEnergy, sq_neg', Pi.neg_apply, mul_neg, Finset.sum_neg_distrib]
      ring
    rw [hE] at h he
    exact ⟨h, fun e => (he e).imp_right (Or.imp
      (fun hw => neg_eq_zero.mp hw) (fun hzw => Or.inl (add_neg_eq_zero.mp hzw)))⟩

private theorem tensor_apply' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    tensorLatVec B D C i j = ∑ k, ∑ l, (C k l : ℝ) * (B i k * D j l) := by
  simp [tensorLatVec, Matrix.sum_apply, pureTensor, smul_eq_mul]

private theorem tensor_mul' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ) :
    tensorLatVec B D C = B * C.map Int.cast * D.transpose := by
  ext i j
  simp only [tensor_apply', Matrix.mul_apply, Matrix.map_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro l _
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem tensor_lat' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ) (i : Fin n) (j : Fin m) :
    tensorLatVec B D C i j = latVec (kronBasis B D) (fun p => C p.1 p.2) (i,j) := by
  rw [tensor_apply']
  simp only [latVec, Fintype.sum_prod_type, kronBasis, Matrix.kroneckerMap_apply]
  simp only [mul_comm]

private theorem tensor_norm' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin n) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B D C) = sqNorm (latVec (kronBasis B D) (fun p => C p.1 p.2)) := by
  simp only [frobSqNorm, sqNorm, Fintype.sum_prod_type, tensor_lat']

private theorem pure_norm' {n m : ℕ} (u : Fin n → ℝ) (w : Fin m → ℝ) :
    frobSqNorm (pureTensor u w) = sqNorm u * sqNorm w := by
  simp only [frobSqNorm, pureTensor, Matrix.of_apply, mul_pow, sqNorm, Finset.sum_mul_sum]

private theorem gram_kron' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (i k : Fin n) (j l : Fin m) :
    gram (kronBasis B D) (i,j) (k,l) = gram B i k * gram D j l := by
  have h : (kronBasis B D).transpose = kronBasis B.transpose D.transpose := rfl
  change ((kronBasis B D).transpose * kronBasis B D) (i,j) (k,l) = _
  rw [h]
  simp only [kronBasis, ← Matrix.mul_kronecker_mul, Matrix.kroneckerMap_apply, gram]

private theorem det_kron' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) :
    (kronBasis B D).det = B.det ^ m * D.det ^ n := by
  simpa only [kronBasis, Fintype.card_fin] using Matrix.det_kronecker B D

private def outerInt {n m : ℕ} (z : Fin n → ℤ) (w : Fin m → ℤ) : Matrix (Fin n) (Fin m) ℤ :=
  Matrix.of fun i j => z i * w j

private theorem outer_ne' {n m : ℕ} {z : Fin n → ℤ} {w : Fin m → ℤ}
    (hz : z ≠ 0) (hw : w ≠ 0) : outerInt z w ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hz
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hw
  intro h
  have hh := congrArg (fun M : Matrix (Fin n) (Fin m) ℤ => M i j) h
  exact mul_ne_zero hi hj hh

private theorem outer_factors_ne' {n m : ℕ} {z : Fin n → ℤ} {w : Fin m → ℤ}
    (h : outerInt z w ≠ 0) : z ≠ 0 ∧ w ≠ 0 := by
  constructor
  · rintro rfl
    apply h
    ext i j
    simp [outerInt]
  · rintro rfl
    apply h
    ext i j
    simp [outerInt]

private theorem pure_lat' {n m : ℕ} (B : Matrix (Fin n) (Fin n) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (z : Fin n → ℤ) (w : Fin m → ℤ) :
    tensorLatVec B D (outerInt z w) = pureTensor (latVec B z) (latVec D w) := by
  ext i j
  simp only [tensor_apply', pureTensor, outerInt, Matrix.of_apply, Int.cast_mul, latVec,
    Finset.sum_mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

private theorem mat_flat_ne' {n m : ℕ} {C : Matrix (Fin n) (Fin m) ℤ} (h : C ≠ 0) :
    (fun p : Fin n × Fin m => C p.1 p.2) ≠ 0 := by
  intro hzero
  apply h
  ext i j
  exact congrFun hzero (i,j)

private theorem unflat_ne' {n m : ℕ} {z : Fin n × Fin m → ℤ} (h : z ≠ 0) :
    (Matrix.of fun i j => z (i,j)) ≠ 0 := by
  intro hzero
  apply h
  funext p
  exact congrArg (fun C : Matrix (Fin n) (Fin m) ℤ => C p.1 p.2) hzero

private theorem shortest_nonneg' {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (h : IsShortestSqNorm B μ) : 0 ≤ μ := by
  obtain ⟨z, _, rfl⟩ := h.2
  exact sq_nonneg' _

private theorem tensor_witness' {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin m) (Fin m) ℝ} {μ ν : ℝ}
    (hB : IsShortestSqNorm B μ) (hD : IsShortestSqNorm D ν) :
    ∃ C : Matrix (Fin n) (Fin m) ℤ, C ≠ 0 ∧ frobSqNorm (tensorLatVec B D C) = μ * ν := by
  obtain ⟨z, hz, hez⟩ := hB.2
  obtain ⟨w, hw, hew⟩ := hD.2
  exact ⟨outerInt z w, outer_ne' hz hw, by rw [pure_lat', pure_norm', hez, hew]⟩

private theorem tensor_shortest' {n m : ℕ} {B : Matrix (Fin n) (Fin n) ℝ}
    {D : Matrix (Fin m) (Fin m) ℝ} {μ ν : ℝ}
    (hB : IsShortestSqNorm B μ) (hD : IsShortestSqNorm D ν)
    (hbound : ∀ C : Matrix (Fin n) (Fin m) ℤ, C ≠ 0 →
      μ * ν ≤ frobSqNorm (tensorLatVec B D C)) :
    IsShortestSqNorm (kronBasis B D) (μ * ν) := by
  constructor
  · intro z hz
    simpa only [tensor_norm', Matrix.of_apply, Prod.eta] using
      hbound (Matrix.of fun i j => z (i,j)) (unflat_ne' hz)
  · obtain ⟨C, hC, hE⟩ := tensor_witness' hB hD
    exact ⟨_, mat_flat_ne' hC, (tensor_norm' B D C).symm.trans hE⟩

private theorem rank_one' {m : ℕ} (B : Matrix (Fin 1) (Fin 1) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (μ ν : ℝ)
    (hB : IsShortestSqNorm B μ) (hD : IsShortestSqNorm D ν) :
    IsShortestSqNorm (kronBasis B D) (μ * ν) := by
  apply tensor_shortest' hB hD
  intro C hC
  have hfactor : C = outerInt (fun _ => 1) (C 0) := by
    ext i j
    have : i = 0 := Subsingleton.elim _ _
    subst i
    simp [outerInt]
  rw [hfactor] at hC ⊢
  obtain ⟨hz, hw⟩ := outer_factors_ne' hC
  rw [pure_lat', pure_norm']
  exact mul_le_mul (hB.1 _ hz) (hD.1 _ hw) (shortest_nonneg' hD) (sq_nonneg' _)

private theorem frob_one' {n : ℕ} :
    frobSqNorm (1 : Matrix (Fin n) (Fin n) ℝ) = (n : ℝ) := by
  simp [frobSqNorm, Matrix.one_apply, apply_ite (fun x : ℝ => x ^ 2)]

private theorem dual' {n : ℕ} (hn : 1 ≤ n) (B : Matrix (Fin n) (Fin n) ℝ) (hB : B.det ≠ 0) :
    (1 : Matrix (Fin n) (Fin n) ℤ) ≠ 0 ∧
    tensorLatVec B (B⁻¹).transpose 1 = 1 ∧
    frobSqNorm (tensorLatVec B (B⁻¹).transpose 1) = (n : ℝ) ∧
    (∀ μ₁ μ₂ μ : ℝ,
      IsShortestSqNorm B μ₁ → IsShortestSqNorm (B⁻¹).transpose μ₂ →
      (n : ℝ) < μ₁ * μ₂ →
      IsShortestSqNorm (kronBasis B (B⁻¹).transpose) μ →
      μ < μ₁ * μ₂ ∧
      ∀ (z₁ z₂ : Fin n → ℤ),
        (Matrix.of fun i j => z₁ i * z₂ j) ≠ 0 →
        μ < frobSqNorm (tensorLatVec B (B⁻¹).transpose (Matrix.of fun i j => z₁ i * z₂ j))) := by
  have hI : (1 : Matrix (Fin n) (Fin n) ℤ) ≠ 0 := by
    intro h
    let i : Fin n := ⟨0, hn⟩
    have he := congrArg (fun C : Matrix (Fin n) (Fin n) ℤ => C i i) h
    simp at he
  have hT : tensorLatVec B (B⁻¹).transpose 1 = 1 := by
    rw [tensor_mul', Matrix.map_one _ Int.cast_zero Int.cast_one, mul_one,
      Matrix.transpose_transpose, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hB)]
  have hN : frobSqNorm (tensorLatVec B (B⁻¹).transpose 1) = (n : ℝ) := by
    rw [hT, frob_one']
  refine ⟨hI, hT, hN, ?_⟩
  intro μ₁ μ₂ μ h₁ h₂ hlt hμ
  have hle := hμ.1 _ (mat_flat_ne' hI)
  rw [← tensor_norm', hN] at hle
  have hs := lt_of_le_of_lt hle hlt
  refine ⟨hs, ?_⟩
  intro z w hzw
  change outerInt z w ≠ 0 at hzw
  obtain ⟨hz, hw⟩ := outer_factors_ne' hzw
  change μ < frobSqNorm (tensorLatVec B (B⁻¹).transpose (outerInt z w))
  rw [pure_lat', pure_norm']
  exact hs.trans_le
    (mul_le_mul (h₁.1 _ hz) (h₂.1 _ hw) (shortest_nonneg' h₂) (sq_nonneg' _))

private def latAdd {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) : (ι → ℤ) →+ (ι → ℝ) where
  toFun := latVec B
  map_zero' := by
    funext i
    simp [latVec]
  map_add' z w := by
    funext i
    simp [latVec, Int.cast_add, mul_add, Finset.sum_add_distrib]

private theorem lat_add_apply' {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (z : ι → ℤ) :
    latAdd B z = latVec B z := rfl

private theorem shortest_pos' {ι : Type*} [Fintype ι] [DecidableEq ι] {B : Matrix ι ι ℝ} {μ : ℝ}
    (hB : B.det ≠ 0) (h : IsShortestSqNorm B μ) : 0 < μ := by
  obtain ⟨z, hz, rfl⟩ := h.2
  have hlat : latVec B z ≠ 0 := by
    intro hzero
    change B.mulVec (fun i => (z i : ℝ)) = 0 at hzero
    have hcast : (fun i => (z i : ℝ)) = 0 := by
      have hh := congrArg (B⁻¹).mulVec hzero
      rwa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B (isUnit_iff_ne_zero.mpr hB),
        Matrix.one_mulVec, Matrix.mulVec_zero] at hh
    apply hz
    funext i
    apply Int.cast_injective (α := ℝ)
    simpa using congrFun hcast i
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hlat
  exact (sq_pos_of_ne_zero hi).trans_le
    (Finset.single_le_sum (f := fun j => latVec B z j ^ 2) (fun j _ => sq_nonneg _) (Finset.mem_univ i))

private theorem binary_tensor_apply' {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 2) (Fin m) ℤ) (i : Fin 2) (j : Fin m) :
    tensorLatVec B D C i j = B i 0 * latVec D (C 0) j + B i 1 * latVec D (C 1) j := by
  simp only [tensor_apply', Fin.sum_univ_two, latVec, Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro l _ <;> ring

private theorem binary_tensor_norm' {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (C : Matrix (Fin 2) (Fin m) ℤ) :
    frobSqNorm (tensorLatVec B D C) =
      binaryEnergy (gram B 0 0) (gram B 0 1) (gram B 1 1) (latVec D (C 0)) (latVec D (C 1)) := by
  rw [frobSqNorm, Finset.sum_comm]
  simp only [binary_tensor_apply', binaryEnergy, sqNorm, gram, Matrix.mul_apply,
    Matrix.transpose_apply, Fin.sum_univ_two, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

private theorem rank_two_bound' {m : ℕ} (B : Matrix (Fin 2) (Fin 2) ℝ)
    (D : Matrix (Fin m) (Fin m) ℝ) (ν : ℝ)
    (hD : D.det ≠ 0) (ha : 0 < gram B 0 0) (hc : gram B 0 0 ≤ gram B 1 1)
    (hb : 2 * |gram B 0 1| ≤ gram B 0 0) (hν : IsShortestSqNorm D ν)
    (C : Matrix (Fin 2) (Fin m) ℤ) (hC : C ≠ 0) :
    gram B 0 0 * ν ≤ frobSqNorm (tensorLatVec B D C) ∧
      (frobSqNorm (tensorLatVec B D C) = gram B 0 0 * ν →
        C 0 = 0 ∨ C 1 = 0 ∨ C 0 = C 1 ∨ C 0 = -C 1) := by
  have hn : C 0 ≠ 0 ∨ C 1 ≠ 0 := by
    by_contra h
    have hrows := not_or.mp h
    apply hC
    ext i j
    fin_cases i
    · exact congrFun (not_not.mp hrows.1) j
    · exact congrFun (not_not.mp hrows.2) j
  rw [binary_tensor_norm']
  exact binary_min (latAdd D) _ _ _ ν ha hc hb (shortest_pos' hD hν) hν.1 _ _ hn

private theorem rank_two_factor' {m : ℕ} (C : Matrix (Fin 2) (Fin m) ℤ)
    (h : C 0 = 0 ∨ C 1 = 0 ∨ C 0 = C 1 ∨ C 0 = -C 1) :
    ∃ (z : Fin 2 → ℤ) (w : Fin m → ℤ), C = Matrix.of fun i j => z i * w j := by
  rcases h with h | h | h | h
  · refine ⟨![0,1], C 1, ?_⟩
    ext i j
    fin_cases i
    · simpa using congrFun h j
    · simp
  · refine ⟨![1,0], C 0, ?_⟩
    ext i j
    fin_cases i
    · simp
    · simpa using congrFun h j
  · refine ⟨![1,1], C 1, ?_⟩
    ext i j
    fin_cases i
    · simpa using congrFun h j
    · simp
  · refine ⟨![-1,1], C 1, ?_⟩
    ext i j
    fin_cases i
    · simpa using congrFun h j
    · simp

private theorem lat_one' {ι : Type*} [Fintype ι] [DecidableEq ι] (z : ι → ℤ) :
    latVec (1 : Matrix ι ι ℝ) z = fun i => (z i : ℝ) :=
  Matrix.one_mulVec _

private theorem dim_one_unit_norm' :
    sqNorm (latVec (1 : Matrix (Fin 1) (Fin 1) ℝ) (fun _ => 1)) = 1 := by
  simp [lat_one', sqNorm]

private theorem dim_one_shortest' : IsShortestSqNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) 1 := by
  constructor
  · intro z hz
    have hz' : z 0 ≠ 0 := by
      intro hz'
      apply hz
      funext i
      rw [Subsingleton.elim i 0]
      exact hz'
    have hp : (0 : ℤ) < z 0 ^ 2 := sq_pos_of_ne_zero hz'
    have hp' : (1 : ℤ) ≤ z 0 ^ 2 := by omega
    simp only [lat_one', sqNorm, Fin.sum_univ_one]
    exact_mod_cast hp'
  · refine ⟨fun _ => 1, ?_, dim_one_unit_norm'⟩
    intro h
    have h' := congrFun h (0 : Fin 1)
    simp at h'

private theorem binary_shortest' (B : Matrix (Fin 2) (Fin 2) ℝ)
    (ha : 0 < gram B 0 0) (hc : gram B 0 0 ≤ gram B 1 1) (hb : 2 * |gram B 0 1| ≤ gram B 0 0) :
    IsShortestSqNorm B (gram B 0 0) := by
  constructor
  · intro z hz
    have h₁ : (fun _ : Fin 1 => (1 : ℤ)) ≠ 0 := by
      intro h
      have hh := congrFun h (0 : Fin 1)
      simp at hh
    have h := (rank_two_bound' B (1 : Matrix (Fin 1) (Fin 1) ℝ) 1
      (by simp) ha hc hb dim_one_shortest' (outerInt z _) (outer_ne' hz h₁)).1
    simpa only [pure_lat', pure_norm', dim_one_unit_norm', mul_one] using h
  · let z : Fin 2 → ℤ := fun i => if i = 0 then 1 else 0
    refine ⟨z, ?_, ?_⟩
    · intro hz
      have hh := congrFun hz (0 : Fin 2)
      simp [z] at hh
    · have hv (i : Fin 2) : latVec B z i = B i 0 := by
        simp [latVec, z]
      simp only [sqNorm, hv, gram, Matrix.mul_apply, Matrix.transpose_apply, pow_two]

private theorem integral_of_map' {ι : Type*} [Fintype ι] {B : Matrix ι ι ℝ}
    (G : Matrix ι ι ℤ) (h : gram B = G.map Int.cast) : IsIntegralBasis B := by
  intro i j
  exact ⟨G i j, congrArg (fun M : Matrix ι ι ℝ => M i j) h⟩

private theorem integral_det' {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (h : IsIntegralBasis B) : ∃ k : ℤ, (gram B).det = (k : ℝ) := by
  unfold IsIntegralBasis at h
  choose g hg using h
  let G : Matrix ι ι ℤ := Matrix.of g
  have he : gram B = G.map Int.cast := Matrix.ext hg
  rw [he]
  exact ⟨G.det, ((Int.castRingHom ℝ).map_det G).symm⟩

private theorem maximal_of_small_det' {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (d : ℤ) (hi : IsIntegralBasis B)
    (hd : (gram B).det = (d : ℝ)) (hp : 0 < d.natAbs) (hs : d.natAbs < 4) :
    IsMaximalIntegral B := by
  refine ⟨hi, ?_⟩
  rintro ⟨M, K, _, hM, hB, hK⟩
  obtain ⟨k, hk⟩ := integral_det' M hM
  have hdetK : (K.map (Int.cast : ℤ → ℝ)).det = (K.det : ℝ) :=
    ((Int.castRingHom ℝ).map_det K).symm
  have hre : (d : ℝ) = (K.det : ℝ) ^ 2 * (k : ℝ) := by
    rw [← hd, ← hk]
    simp only [gram, Matrix.det_mul, Matrix.det_transpose, hB, hdetK]
    ring
  have hz : d = K.det ^ 2 * k := by exact_mod_cast hre
  have hn := congrArg Int.natAbs hz
  rw [Int.natAbs_mul, Int.natAbs_pow] at hn
  have hk' : 1 ≤ k.natAbs := by
    by_contra! h
    have hzero : k.natAbs = 0 := by omega
    simp [hzero] at hn
    omega
  have hsq : 4 ≤ K.det.natAbs ^ 2 := by nlinarith
  have hge := Nat.mul_le_mul hsq hk'
  omega

private theorem maximal_one' {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsMaximalIntegral (1 : Matrix ι ι ℝ) := by
  have hG : gram (1 : Matrix ι ι ℝ) = 1 := by simp [gram]
  apply maximal_of_small_det' _ 1
  · apply integral_of_map' (1 : Matrix ι ι ℤ)
    simpa only [Matrix.map_one _ Int.cast_zero Int.cast_one] using hG
  · simp [hG]
  · decide
  · decide

private theorem a2_gram' :
    gram basisA2 = Matrix.of (fun i j => if i = j then (2 : ℝ) else 1) := by
  have h₂ : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h₆ : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [gram, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, basisA2] <;>
    nlinarith only [h₂, h₆]

private theorem a2_gram_det' : (gram basisA2).det = 3 := by
  rw [a2_gram', Matrix.det_fin_two]
  norm_num

private theorem a2_det' : basisA2.det ≠ 0 := by
  intro h
  have hh := a2_gram_det'
  norm_num [gram, Matrix.det_mul, Matrix.det_transpose, h] at hh

private theorem a2_maximal' : IsMaximalIntegral basisA2 := by
  apply maximal_of_small_det' _ 3
  · apply integral_of_map' (Matrix.of fun i j => if i = j then 2 else 1)
    ext i j
    by_cases he : i = j <;> simp [a2_gram', he]
  · simpa using a2_gram_det'
  · decide
  · decide

private theorem a2_tensor_not_maximal' : ¬ IsMaximalIntegral (kronBasis basisA2 basisA2) := by
  intro hMax
  let p : Fin 2 × Fin 2 := (0, 0)
  let T : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ := kronBasis basisA2 basisA2
  -- The new first column is one third of the sum of the four original columns.
  let W := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ).updateCol p fun _ => 1 / 3
  let c : Fin 2 × Fin 2 → ℤ := fun i => if i = p then 3 else -1
  let K := (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ).updateCol p c
  let M := T * W
  have hW (i j : Fin 2 × Fin 2) :
      W i j = if j = p then 1 / 3 else (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i j :=
    Matrix.updateCol_apply
  have hWK : W * K.map Int.cast = 1 := by
    ext i j
    by_cases hj : j = p
    · subst j
      have hterm (k : Fin 2 × Fin 2) :
          W i k * (K k p : ℝ) =
            (if k = p then 1 + (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i k else 0) -
              (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ) i k := by
        by_cases hk : k = p <;>
          simp [hW, K, c, hk]
      simp only [Matrix.mul_apply, Matrix.map_apply, hterm, Finset.sum_sub_distrib]
      simp [Matrix.one_apply]
    · simp [Matrix.mul_apply, K, hj, Matrix.one_apply, mul_ite, hW]
  have hRel : T = M * K.map Int.cast := by
    simp [M, Matrix.mul_assoc, hWK]
  have hTd : T.det ≠ 0 := by
    change (kronBasis basisA2 basisA2).det ≠ 0
    rw [det_kron']
    exact mul_ne_zero (pow_ne_zero _ a2_det') (pow_ne_zero _ a2_det')
  have hMd : M.det ≠ 0 := by
    intro h
    apply hTd
    rw [hRel, Matrix.det_mul, h, zero_mul]
  have hKdet : K.det = 3 := by
    have hcol (i : (Fin 2 × Fin 2)) : (∑ j, c j • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) i j) = c i := by
      simp [Matrix.one_apply, mul_ite]
    have hdet := Matrix.det_updateCol_sum (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ) p c
    rw [funext hcol, Matrix.det_one, smul_eq_mul, mul_one] at hdet
    change ((1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℤ).updateCol p c).det = 3
    rw [hdet]
    simp [c]
  have hSumRow (i : Fin 2) : (∑ j, gram basisA2 i j) = 3 := by
    fin_cases i <;> norm_num [Fin.sum_univ_two, a2_gram']
  have hSumCol (j : Fin 2) : (∑ i, gram basisA2 i j) = 3 := by
    fin_cases j <;> norm_num [Fin.sum_univ_two, a2_gram']
  have hRow (i : (Fin 2 × Fin 2)) : (∑ j, gram T i j) = 9 := by
    obtain ⟨i₁, i₂⟩ := i
    simp only [T, Fintype.sum_prod_type, gram_kron', ← Finset.sum_mul_sum, hSumRow]
    norm_num
  have hCol (j : (Fin 2 × Fin 2)) : (∑ i, gram T i j) = 9 := by
    obtain ⟨j₁, j₂⟩ := j
    simp only [T, Fintype.sum_prod_type, gram_kron', ← Finset.sum_mul_sum, hSumCol]
    norm_num
  have hGW (i j : (Fin 2 × Fin 2)) : (gram T * W) i j = if j = p then 3 else gram T i j := by
    by_cases hj : j = p
    · simp only [Matrix.mul_apply, hW, if_pos hj, ← Finset.sum_mul, hRow]
      norm_num
    · simp [Matrix.mul_apply, hW, hj, Matrix.one_apply, mul_ite]
  have hGram : gram M = W.transpose * (gram T * W) := by
    simp [M, gram, Matrix.transpose_mul, Matrix.mul_assoc]
  have hGramEntry (i j : (Fin 2 × Fin 2)) :
      gram M i j = if i = p then (if j = p then 4 else 3) else if j = p then 3 else gram T i j := by
    rw [hGram, Matrix.mul_apply]
    by_cases hi : i = p
    · by_cases hj : j = p
      · norm_num [Matrix.transpose_apply, hW, hGW, hi, hj, Fintype.card_prod]
      · simp only [Matrix.transpose_apply, hW, hGW, if_pos hi, if_neg hj, ← Finset.mul_sum, hCol]
        norm_num
    · simp [Matrix.transpose_apply, hW, hGW, hi, Matrix.one_apply, ite_mul]
  have hInt : IsIntegralBasis M := by
    intro i j
    rw [hGramEntry]
    split_ifs
    · exact ⟨4, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · exact ⟨3, by norm_num⟩
    · obtain ⟨i₁, i₂⟩ := i
      obtain ⟨j₁, j₂⟩ := j
      change ∃ k : ℤ, gram (kronBasis basisA2 basisA2) (i₁,i₂) (j₁,j₂) = (k : ℝ)
      rw [gram_kron']
      obtain ⟨a, ha⟩ := a2_maximal'.1 i₁ j₁
      obtain ⟨b, hb⟩ := a2_maximal'.1 i₂ j₂
      exact ⟨a*b, by rw [ha, hb, Int.cast_mul]⟩
  exact hMax.2 ⟨M, K, hMd, hInt, hRel, by rw [hKdet]; decide⟩

theorem OMA.solution : type_of% @OMA.S_mo_312001.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n m B D C
    exact ⟨tensor_mul' B D C, tensor_norm' B D C⟩
  · intro n m u w
    exact pure_norm' u w
  · intro n m B D
    exact ⟨fun i j k l => gram_kron' B D i k j l, det_kron' B D⟩
  · intro n m B D μ ν hB hD
    obtain ⟨C, hC, hE⟩ := tensor_witness' hB hD
    exact ⟨⟨C, hC, hE⟩, fun _ h => (h.1 _ (mat_flat_ne' hC)).trans
      ((tensor_norm' B D C).symm.trans hE).le⟩
  · intro m B D μ ν hB hD
    exact rank_one' B D μ ν hB hD
  · intro m B D ν _ hD ha hc hb hν
    have hB := binary_shortest' B ha hc hb
    have hbound := rank_two_bound' B D ν hD ha hc hb hν
    exact ⟨hB, tensor_shortest' hB hν fun C hC => (hbound C hC).1,
      fun C hC hE => rank_two_factor' C ((hbound C hC).2 hE)⟩
  · intro n hn B hB
    exact dual' hn B hB
  · intro n m
    refine ⟨maximal_one', ?_⟩
    unfold kronBasis
    rw [Matrix.one_kronecker_one]
    exact maximal_one'
  · refine ⟨a2_det', ?_, ?_, ?_, ?_, a2_gram_det', a2_maximal', a2_tensor_not_maximal'⟩ <;>
      norm_num [a2_gram']
