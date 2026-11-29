import OMAStatements.S_mo_448472

-- Problem: worst margin when halving a hypercube with a hyperplane
-- Credit: @hkvst

open Matrix Finset OMA.S_mo_448472

namespace CubeMargin

private abbrev V (n : ℕ) := Fin n → ℝ
private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

/-- Subtract the first row from the others and extract one factor of two from
each resulting integer row. -/
private theorem det_separation {n : ℕ} (M : Mat (n + 1)) (hs : IsSignMatrix M)
    (hn : M.det ≠ 0) : (2 : ℝ)^n ≤ |M.det| := by
  classical
  let c (i : Fin (n+1)) : ℝ := if i = 0 then 0 else -1
  let a (i : Fin (n+1)) : ℝ := if i = 0 then 1 else 2
  have h (i j : Fin (n+1)) : ∃ b : ℤ, a i * b = M i j + c i * M 0 j := by
    by_cases hi : i = 0
    · subst i
      rcases hs 0 j with h | h
      · exact ⟨1, by simp [a, c, h]⟩
      · exact ⟨-1, by simp [a, c, h]⟩
    · rcases hs i j with h | h <;> rcases hs 0 j with k | k <;>
        first | (use 0; solve | norm_num [a, c, hi, h, k])
              | (use 1; solve | norm_num [a, c, hi, h, k])
              | (use -1; solve | norm_num [a, c, hi, h, k])
  choose b hb using h
  let B : Matrix (Fin (n+1)) (Fin (n+1)) ℤ := Matrix.of b
  have H := Matrix.det_eq_of_forall_row_eq_smul_add_const
    (A := diagonal a * B.map (fun x => (x : ℝ))) (B := M) c 0 (by simp [c])
    (fun i j => by simpa [B] using hb i j)
  rw [det_mul, det_diagonal, ← Int.cast_det] at H
  have ha : ∏ i, a i = 2^n := by simp [Fin.prod_univ_succ, a]
  rw [ha] at H
  have hB : B.det ≠ 0 := by
    intro h
    exact hn (by simpa [h] using H.symm)
  have habs : (1 : ℝ) ≤ |(B.det : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |B.det| by have := abs_pos.mpr hB; omega)
  rw [← H, abs_mul, abs_of_nonneg (by positivity : 0 ≤ (2 : ℝ)^n)]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left habs (by positivity : 0 ≤ (2 : ℝ)^n)

/-- Apply the arithmetic-geometric mean bound to the eigenvalues. -/
private theorem psd_det_le {n : ℕ} (A : Mat n) (hA : A.PosSemidef) (b : ℝ) (hb : 0 < b)
    (htr : A.trace = n * b) : A.det ≤ b ^ n := by
  classical
  let f := hA.isHermitian.eigenvalues
  have hf : ∑ i, f i = n*b := by simpa [f, hA.isHermitian.trace_eq_sum_eigenvalues] using htr
  have hsum : ∑ i, (f i / b - 1) = 0 := by
    rw [Finset.sum_sub_distrib, ← Finset.sum_div, hf]
    simp [hb.ne']
  have hle (i : Fin n) : f i / b ≤ Real.exp (f i / b - 1) := by
    linarith [Real.add_one_le_exp (f i / b - 1)]
  have hP := Finset.prod_le_prod (s := Finset.univ)
    (fun i _ => div_nonneg (hA.eigenvalues_nonneg i) hb.le) (fun i _ => hle i)
  rw [← Real.exp_sum, hsum, Real.exp_zero, Finset.prod_div_distrib] at hP
  have hQ : (∏ i, f i) ≤ b^n := by
    simpa [Finset.prod_const, Fintype.card_fin] using (div_le_iff₀ (by positivity)).mp hP
  simpa [f, hA.isHermitian.det_eq_prod_eigenvalues] using hQ

/-- Adding the all-ones rank-one matrix to the row Gram matrix gives
determinant det(M)² (1 + v·v) and diagonal entries n + 2. -/
private theorem matrix_bound {n : ℕ} (M : Mat (n+1)) (hs : IsSignMatrix M) (h : M.det ≠ 0)
    (v : V (n+1)) (hv : M *ᵥ v = 1) :
    (4 : ℝ)^n * (1 + v ⬝ᵥ v) ≤ ((n : ℝ)+2)^(n+1) := by
  classical
  let e : V (n+1) := 1
  let A := M * Mᵀ + vecMulVec e e
  have hA : A.PosSemidef := by
    exact (show (M * Mᵀ).PosSemidef by simpa using (Matrix.posSemidef_self_mul_conjTranspose M)).add
      (by simpa using Matrix.posSemidef_vecMulVec_self_star e)
  have row (i j) : M i j * M i j = 1 := by rcases hs i j with h | h <;> norm_num [h]
  have htr : A.trace = (n+1 : ℕ) * ((n:ℝ)+2) := by
    simp [A, e, Matrix.trace, Matrix.diag, Matrix.mul_apply, row]
    ring
  have hD := psd_det_le A hA ((n:ℝ)+2) (by positivity) htr
  have eqA : A = M * (1 + vecMulVec v v) * Mᵀ := by
    simp only [A, mul_add, add_mul, mul_one, mul_vecMulVec, vecMulVec_mul,
      vecMul_transpose, hv, e]
  have hdet : A.det = M.det^2 * (1 + v ⬝ᵥ v) := by
    rw [eqA, det_mul, det_mul, det_transpose, vecMulVec_eq Unit,
      det_one_add_replicateCol_mul_replicateRow]
    ring
  rw [hdet] at hD
  have h1 := det_separation M hs h
  have h2 : (4 : ℝ)^n ≤ M.det^2 := by
    have he : (4:ℝ)^n = (2^n)^2 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
    rw [he, ← sq_abs M.det]
    exact pow_le_pow_left₀ (by positivity) h1 2
  have hv0 : 0 ≤ v ⬝ᵥ v := by
    exact Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  exact (mul_le_mul_of_nonneg_right h2 (by linarith)).trans hD

private theorem represents {n : ℕ} (g : V n →ₗ[ℝ] ℝ) :
    ∃ w : V n, ∀ v : V n, v ⬝ᵥ w = g v := by
  let b := Pi.basisFun ℝ (Fin n)
  refine ⟨fun i => g (b i), fun v => ?_⟩
  have hr : ∑ i, v i • b i = v := by simpa [b] using b.sum_repr v
  calc
    _ = g (∑ i, v i • b i) := by simp [dotProduct]
    _ = _ := congrArg g hr

/-- Move to the next supporting hyperplane while retaining every tight constraint. -/
private theorem push {I : Type} [Fintype I] {n : ℕ} (r : I → V n) (x w : V n)
    (hx : ∀ i, 1 ≤ r i ⬝ᵥ x)
    (hz : ∀ i, r i ⬝ᵥ x = 1 → r i ⬝ᵥ w = 0) (hd : ∃ i, r i ⬝ᵥ w < 0) :
    ∃ y : V n, (∀ i, 1 ≤ r i ⬝ᵥ y) ∧
      {i | r i ⬝ᵥ x = 1} ⊂ {i | r i ⬝ᵥ y = 1} := by
  classical
  let D := univ.filter fun i => r i ⬝ᵥ w < 0
  let t (i : I) := (r i ⬝ᵥ x - 1) / -(r i ⬝ᵥ w)
  obtain ⟨k, hk, hmin⟩ := D.exists_min_image t (by
    obtain ⟨i, hi⟩ := hd; exact ⟨i, by simpa [D] using hi⟩)
  have hk' : r k ⬝ᵥ w < 0 := by simpa [D] using hk
  have ht : 0 ≤ t k := div_nonneg (sub_nonneg.mpr (hx k)) (by linarith)
  let y := x + t k • w
  have he (i : I) : r i ⬝ᵥ y = r i ⬝ᵥ x + t k * (r i ⬝ᵥ w) := by
    simp [y, dotProduct_add, dotProduct_smul]
  refine ⟨y, fun i => ?_, ?_⟩
  · rw [he]
    by_cases hi : r i ⬝ᵥ w < 0
    · have ha := (le_div_iff₀ (neg_pos.mpr hi)).mp
          (show t k ≤ (r i ⬝ᵥ x - 1) / -(r i ⬝ᵥ w) from hmin i (by simpa [D] using hi))
      linarith only [ha]
    · exact (hx i).trans (le_add_of_nonneg_right (mul_nonneg ht (le_of_not_gt hi)))
  · refine ⟨fun i (hi : r i ⬝ᵥ x = 1) => ?_, fun hc => ?_⟩
    · change r i ⬝ᵥ y = 1
      rw [he, hz i hi, hi]; ring
    · have heq : r k ⬝ᵥ x = 1 := hc (show k ∈ {i | r i ⬝ᵥ y = 1} by
          change r k ⬝ᵥ y = 1
          rw [he]
          dsimp [t]
          field_simp [ne_of_lt hk']; ring)
      exact hk'.ne (hz k heq)

/-- Every feasible finite system whose normals span admits a feasible point
where a basis of constraints is tight. -/
private theorem vertex_of_feasible {I : Type} [Fintype I] {n : ℕ} (r : I → V n)
    (hspan : Submodule.span ℝ (Set.range r) = ⊤) (h0 : ∃ x : V n, ∀ i, 1 ≤ r i ⬝ᵥ x) :
    ∃ x : V n, (∀ i, 1 ≤ r i ⬝ᵥ x) ∧ ∃ M : Mat n, M.det ≠ 0 ∧
      (∀ i, M i ∈ Set.range r) ∧ M *ᵥ x = 1 := by
  classical
  let T : Set (Set I) := {s | ∃ x : V n, (∀ i, 1 ≤ r i ⬝ᵥ x) ∧ s = {i | r i ⬝ᵥ x = 1}}
  obtain ⟨s, hs⟩ := T.toFinite.exists_maximal (by
    obtain ⟨x, hx⟩ := h0; exact ⟨_, x, hx, rfl⟩)
  obtain ⟨x, hx, rfl⟩ := hs.1
  let S : Set (V n) := r '' {i | r i ⬝ᵥ x = 1}
  have hS : Submodule.span ℝ S = ⊤ := by
    rw [← top_le_iff, ← hspan, Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    by_contra h
    obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨u, hu⟩ := represents g
    let w := (-g (r j)) • u
    have hw (i : I) : r i ⬝ᵥ w = -g (r j) * g (r i) := by
      simp [w, dotProduct_smul, hu]
    have hactive (i : I) (hi : r i ⬝ᵥ x = 1) : g (r i) = 0 :=
      hker (Submodule.subset_span (show r i ∈ S from ⟨i, hi, rfl⟩))
    obtain ⟨y, hy, hsub⟩ := push r x w hx
      (fun i hi => by rw [hw, hactive i hi, mul_zero])
      ⟨j, by rw [hw]; nlinarith [sq_pos_of_ne_zero hg]⟩
    exact hsub.2 (hs.2 (show {i | r i ⬝ᵥ y = 1} ∈ T from ⟨y, hy, rfl⟩) hsub.1)
  have hb := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  have hdim : Module.finrank ℝ (Submodule.span ℝ S) = n := by
    rw [hS, finrank_top]
    simp [V]
  rw [hdim] at hb
  obtain ⟨M, hM, _, hLI⟩ := hb
  refine ⟨x, hx, Matrix.of M, ?_, ?_, ?_⟩
  · exact ((Matrix.isUnit_iff_isUnit_det (Matrix.of M)).mp (Matrix.linearIndependent_rows_iff_isUnit.mp hLI)).ne_zero
  · intro i
    rcases hM i with ⟨j, _, hj⟩
    exact ⟨j, hj⟩
  · funext i
    rcases hM i with ⟨j, hj, hj'⟩
    change M i ⬝ᵥ x = 1
    rwa [← hj']

private abbrev Bits (n : ℕ) := Fin n → Bool

private noncomputable def signs {n : ℕ} (w : V n) : Bits n := fun i => decide (0 ≤ w i)

private theorem signs_mul {n : ℕ} (w : V n) (i : Fin n) :
    vertex (signs w) i * w i = |w i| := by
  by_cases h : 0 ≤ w i
  · simp [vertex, signs, h, abs_of_nonneg h]
  · simp [vertex, signs, h, abs_of_neg (lt_of_not_ge h)]

private noncomputable def oriented {n : ℕ} (a : V n) (s : Bits n) : V n :=
  if 0 < a ⬝ᵥ vertex s then vertex s else -vertex s

private theorem oriented_span {n : ℕ} (a : V n) :
    Submodule.span ℝ (Set.range (oriented a)) = ⊤ := by
  classical
  by_contra h
  obtain ⟨g, hg, hker⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.mpr h)
  obtain ⟨w, hw⟩ := represents g
  have hzero (s : Bits n) : g (vertex s) = 0 := by
    have h0 : g (oriented a s) = 0 := hker (Submodule.subset_span ⟨s, rfl⟩)
    dsimp [oriented] at h0
    split at h0 <;> simpa using h0
  have hsum : ∑ i, |w i| = 0 := by
    simpa only [dotProduct, signs_mul] using (hw (vertex (signs w))).trans (hzero _)
  have hw0 : w = 0 := by
    funext i
    exact abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _)).mp hsum i (mem_univ _))
  apply hg
  apply LinearMap.ext
  intro u
  simpa [hw0] using (hw u).symm

private theorem vertices_signed {n : ℕ} (s : Bits n) (j : Fin n) :
    vertex s j = 1 ∨ vertex s j = -1 := by cases h : s j <;> simp [vertex, h]

private theorem oriented_signed {n : ℕ} (a : V n) (s : Bits n) (j : Fin n) :
    oriented a s j = 1 ∨ oriented a s j = -1 := by
  dsimp [oriented]
  split
  · exact vertices_signed _ _
  · rcases vertices_signed s j with h | h <;> simp [h]

private theorem oriented_dot {n : ℕ} (a : V n) (s : Bits n) :
    oriented a s ⬝ᵥ a = |a ⬝ᵥ vertex s| := by
  unfold oriented
  split_ifs with h
  · rw [dotProduct_comm, abs_of_pos h]
  · rw [neg_dotProduct, dotProduct_comm, abs_of_nonpos (le_of_not_gt h)]

private noncomputable def size {n : ℕ} (v : V n) : ℝ := √(v ⬝ᵥ v)
private noncomputable def depth {n : ℕ} (v : V n) : ℝ := ⨅ s : Bits n, |v ⬝ᵥ vertex s|
private theorem dot_nonneg {n : ℕ} (v : V n) : 0 ≤ v ⬝ᵥ v :=
  Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
private theorem size_sq {n : ℕ} (v : V n) : size v ^ 2 = v ⬝ᵥ v := Real.sq_sqrt (dot_nonneg v)
private theorem size_pos {n : ℕ} {v : V n} (h : v ≠ 0) : 0 < size v :=
  Real.sqrt_pos.mpr (lt_of_le_of_ne (dot_nonneg v) (fun h' => h (dotProduct_self_eq_zero.mp h'.symm)))
private theorem cauchy {n : ℕ} (u v : V n) : u ⬝ᵥ v ≤ size u * size v := by
  simpa [size, dotProduct, sq] using Real.sum_mul_le_sqrt_mul_sqrt univ u v

private theorem depth_le {n : ℕ} (u : V n) (s : Bits n) : depth u ≤ |u ⬝ᵥ vertex s| :=
  ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact abs_nonneg _⟩ s
private theorem depth_nonneg {n : ℕ} (u : V n) : 0 ≤ depth u := le_ciInf fun _ => abs_nonneg _

private theorem chamber_vertex {n : ℕ} (a : V n) (ha : Avoids a) :
    ∃ x : V n, SamePartition x a ∧ (1 ≤ depth x) ∧ ∃ M : Mat n,
      IsSignMatrix M ∧ M.det ≠ 0 ∧ M *ᵥ x = 1 := by
  classical
  obtain ⟨k, _, hk⟩ := univ.exists_min_image (fun s : Bits n => |a ⬝ᵥ vertex s|) univ_nonempty
  have hk' : 0 < |a ⬝ᵥ vertex k| := abs_pos.mpr (ha k)
  obtain ⟨x, hx, M, hM, hr, hMx⟩ := vertex_of_feasible (oriented a) (oriented_span a)
    ⟨|a ⬝ᵥ vertex k|⁻¹ • a, fun i => by
      rw [dotProduct_smul, smul_eq_mul, oriented_dot, ← div_eq_inv_mul, le_div_iff₀ hk']
      simpa using hk i (mem_univ _)⟩
  have hc (s : Bits n) := hx s
  have H (s : Bits n) : (0 < x ⬝ᵥ vertex s ↔ 0 < a ⬝ᵥ vertex s) ∧ 1 ≤ |x ⬝ᵥ vertex s| := by
    have hh := hc s
    by_cases h : 0 < a ⬝ᵥ vertex s
    · simp only [oriented, if_pos h, dotProduct_comm (vertex s) x] at hh
      have hx' : 0 < x ⬝ᵥ vertex s := by linarith
      simp [h, hx', abs_of_pos hx', hh]
    · simp only [oriented, if_neg h, neg_dotProduct, dotProduct_comm (vertex s) x] at hh
      have hx' : x ⬝ᵥ vertex s < 0 := by linarith
      simp [h, hx'.not_gt, abs_of_neg hx', hh]
  refine ⟨x, fun s => (H s).1, le_ciInf (fun s => (H s).2), M, ?_, hM, hMx⟩
  intro i j
  obtain ⟨s, hs⟩ := hr i
  rw [← hs]
  exact oriented_signed _ _ _

/-- Every sign vector is one of the indexed vertices. -/
private theorem as_vertex {n : ℕ} (v : V n) (hv : ∀ i, v i = 1 ∨ v i = -1) :
    ∃ s : Bits n, vertex s = v := by
  classical
  refine ⟨fun i => decide (v i = 1), ?_⟩
  funext i
  rcases hv i with h | h <;> norm_num [vertex, h]

private theorem is_avoiding {n : ℕ} [NeZero n] : Avoids (Pi.single 0 1 : V n) := by
  intro s
  rw [single_dotProduct, one_mul]
  rcases vertices_signed s 0 with h | h <;> simp [h]

/-- Realize arbitrary signs on independent rows, and avoid all cube vertices
by a small perturbation in the first coordinate. -/
private theorem realize {n : ℕ} [NeZero n] (M : Mat n) (hM : IsSignMatrix M)
    (hd : M.det ≠ 0) (b : V n) :
    ∃ a : V n, Avoids a ∧ ∀ i, (0 < (M *ᵥ a) i ↔ 0 ≤ b i) := by
  classical
  let y := M⁻¹ *ᵥ vertex (signs b)
  have hy : M *ᵥ y = vertex (signs b) := by
    rw [show M *ᵥ y = (M * M⁻¹) *ᵥ vertex (signs b) from (Matrix.mulVec_mulVec ..),
      M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), one_mulVec]
  let E := Set.range (fun s : Bits n => |y ⬝ᵥ vertex s|)
  obtain ⟨t, ht, htE⟩ : ∃ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ E :=
    Set.not_subset_iff_exists_mem_notMem.mp (fun h =>
      Set.Ioo_infinite (show (0:ℝ) < 1 by norm_num) ((Set.finite_range _).subset h))
  let a := y + t • Pi.single 0 (1:ℝ)
  have hdot (v : V n) : a ⬝ᵥ v = y ⬝ᵥ v + t * v 0 := by
    simp [a, add_dotProduct, smul_dotProduct, single_dotProduct]
  refine ⟨a, ?_, ?_⟩
  · intro s hs
    rw [hdot] at hs
    apply htE
    refine ⟨s, ?_⟩
    change |y ⬝ᵥ vertex s| = t
    rcases vertices_signed s 0 with he | he
    · rw [he, mul_one] at hs
      rw [show y ⬝ᵥ vertex s = -t by linarith, abs_neg, abs_of_pos ht.1]
    · rw [he] at hs
      rw [show y ⬝ᵥ vertex s = t by linarith, abs_of_pos ht.1]
  · intro i
    have hh := congrFun hy i
    change M i ⬝ᵥ y = vertex (signs b) i at hh
    change 0 < M i ⬝ᵥ a ↔ _
    rw [dotProduct_comm, hdot, dotProduct_comm y, hh]
    by_cases hb : 0 ≤ b i <;> rcases hM i 0 with he | he <;>
      simp [signs, vertex, hb, he] <;> linarith [ht.1, ht.2]

private noncomputable def distM {n : ℕ} (M : Mat n) : ℝ := 1 / size (M⁻¹ *ᵥ (1 : V n))

private theorem inverse_one {n : ℕ} (M : Mat n) (hd : M.det ≠ 0) :
    M *ᵥ (M⁻¹ *ᵥ (1 : V n)) = 1 := by
  rw [mulVec_mulVec, M.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd), one_mulVec]

private theorem inverse_one_ne {n : ℕ} [NeZero n] (M : Mat n) (hd : M.det ≠ 0) :
    M⁻¹ *ᵥ (1 : V n) ≠ 0 := by
  intro h
  have he := inverse_one M hd
  rw [h, mulVec_zero] at he
  have hh := congrFun he 0
  norm_num at hh

/-- For v = M⁻¹ 1, choose a chamber whose row signs match vᵀ M⁻¹.
In that chamber v·u dominates the unnormalized margin times v·v. -/
private theorem bounds_partition {n : ℕ} [NeZero n] (M : Mat n) (hM : IsSignMatrix M)
    (hd : M.det ≠ 0) : ∃ a : V n, Avoids a ∧ ∀ u : V n, SamePartition u a → margin u ≤ distM M := by
  let v := M⁻¹ *ᵥ (1 : V n)
  let b := v ᵥ* M⁻¹
  have hV : 0 < size v := size_pos (inverse_one_ne M hd)
  obtain ⟨a, ha, hs⟩ := realize M hM hd b
  refine ⟨a, ha, fun u hu => ?_⟩
  have identity (w : V n) : b ⬝ᵥ (M *ᵥ w) = v ⬝ᵥ w := by
    rw [dotProduct_mulVec]
    simp [b, vecMul_vecMul, M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd)]
  have Hsum : ∑ i, b i = v ⬝ᵥ v := by
    simpa [v, inverse_one, hd, dotProduct] using identity v
  have hrow (i : Fin n) : depth u * b i ≤ b i * (M *ᵥ u) i := by
    obtain ⟨s, hs'⟩ := as_vertex (M i) (hM i)
    have hval (w : V n) : (M *ᵥ w) i = w ⬝ᵥ vertex s := by
      change M i ⬝ᵥ w = _
      rw [hs', dotProduct_comm]
    have hsign : 0 < (M *ᵥ u) i ↔ 0 ≤ b i := by rw [hval, hu s, ← hval, hs]
    by_cases hb : 0 ≤ b i
    · have hlow := depth_le u s
      rw [← hval, abs_of_pos (hsign.mpr hb)] at hlow
      simpa only [mul_comm (depth u)] using mul_le_mul_of_nonneg_left hlow hb
    · exact (mul_nonpos_of_nonneg_of_nonpos (depth_nonneg u) (le_of_not_ge hb)).trans
          (mul_nonneg_of_nonpos_of_nonpos (le_of_not_ge hb) (le_of_not_gt (hsign.not.mpr hb)))
  have H := Finset.sum_le_sum (s := univ) (fun i _ => hrow i)
  rw [← Finset.mul_sum, Hsum] at H
  change depth u * (v ⬝ᵥ v) ≤ b ⬝ᵥ (M *ᵥ u) at H
  rw [identity, ← size_sq] at H
  have HH := H.trans (cauchy v u)
  by_cases h0 : u = 0
  · subst u
    change depth 0 / size (0 : V n) ≤ 1 / size v
    simp [size]
  · change depth u / size u ≤ 1 / size v
    rw [div_le_div_iff₀ (size_pos h0) hV, one_mul]
    apply le_of_mul_le_mul_right (a := size v)
    · nlinarith only [HH]
    · exact hV

private noncomputable def scores {n : ℕ} (a : V n) : Set ℝ :=
  {γ | ∃ u : V n, SamePartition u a ∧ γ = margin u}
private noncomputable def chambers (n : ℕ) : Set ℝ :=
  {γ | ∃ a : V n, Avoids a ∧ γ = optMargin a}
private noncomputable def matrices (n : ℕ) : Set ℝ :=
  {γ | ∃ M : Mat n, IsSignMatrix M ∧ M.det ≠ 0 ∧ γ = distM M}

private theorem scores_nonempty {n : ℕ} (a : V n) : (scores a).Nonempty :=
  ⟨margin a, a, fun _ => Iff.rfl, rfl⟩

private theorem scores_bdd {n : ℕ} (a : V n) : BddAbove (scores a) := by
  let s : Bits n := fun _ => true
  refine ⟨size (vertex s), ?_⟩
  rintro _ ⟨u, _, rfl⟩
  change depth u / size u ≤ _
  by_cases h : u = 0
  · subst u
    simp [size]
  · apply (div_le_iff₀ (size_pos h)).mpr
    apply (depth_le u s).trans
    rw [abs_le, mul_comm]
    constructor
    · have hh := cauchy (-u) (vertex s)
      have hnu : size (-u) = size u := by simp [size]
      rw [hnu, neg_dotProduct] at hh
      linarith
    · exact cauchy _ _

private theorem chambers_nonempty {n : ℕ} [NeZero n] : (chambers n).Nonempty :=
  ⟨_, _, is_avoiding, rfl⟩

private theorem chambers_bdd (n : ℕ) : BddBelow (chambers n) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨a, ha, rfl⟩
  have hpos : 0 ≤ margin a := div_nonneg (depth_nonneg a) (Real.sqrt_nonneg _)
  exact hpos.trans (le_csSup (scores_bdd a) ⟨a, fun _ => Iff.rfl, rfl⟩)

private theorem matrices_finite (n : ℕ) : (matrices n).Finite := by
  classical
  let f (t : Fin n → Bits n) := distM (Matrix.of fun i => vertex (t i))
  apply (Set.finite_range f).subset
  rintro _ ⟨M, hs, _, rfl⟩
  choose s he using fun i => as_vertex (M i) (hs i)
  exact ⟨s, congrArg distM (show (Matrix.of fun i => vertex (s i)) = M from funext he)⟩

private theorem attained {n : ℕ} [NeZero n] :
    ∃ M : Mat n, IsSignMatrix M ∧ M.det ≠ 0 ∧ dMat n = distM M := by
  obtain ⟨_, _, _, M, hs, hd, _⟩ := chamber_vertex _ (is_avoiding (n := n))
  have hne : (matrices n).Nonempty := ⟨_, M, hs, hd, rfl⟩
  exact hne.csInf_mem (matrices_finite n)

private theorem equality {n : ℕ} [NeZero n] : d n = dMat n := by
  apply le_antisymm
  · obtain ⟨M, hs, hd, he⟩ := attained (n := n)
    obtain ⟨a, ha, hmargin⟩ := bounds_partition M hs hd
    rw [he]
    apply (csInf_le (chambers_bdd n) (show optMargin a ∈ chambers n from ⟨a, ha, rfl⟩)).trans
    change sSup (scores a) ≤ _
    apply csSup_le (scores_nonempty a)
    rintro _ ⟨u, hu, rfl⟩
    exact hmargin u hu
  · change dMat n ≤ sInf (chambers n)
    apply le_csInf chambers_nonempty
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨x, hx, hdep, M, hs, hd, hMx⟩ := chamber_vertex a ha
    have hl : dMat n ≤ distM M := csInf_le (matrices_finite n).bddBelow ⟨M, hs, hd, rfl⟩
    have hxsolve : M⁻¹ *ᵥ (1 : V n) = x := by
      rw [← hMx, mulVec_mulVec, M.nonsing_inv_mul (isUnit_iff_ne_zero.mpr hd), one_mulVec]
    have hdist : distM M ≤ margin x := by
      change 1 / size (M⁻¹ *ᵥ (1 : V n)) ≤ depth x / size x
      rw [hxsolve]
      exact div_le_div_of_nonneg_right hdep (Real.sqrt_nonneg _)
    exact hl.trans (hdist.trans (le_csSup (scores_bdd a) ⟨x, hx, rfl⟩))

end CubeMargin

open CubeMargin in
theorem OMA.solution : type_of% @OMA.S_mo_448472.main := by
  rintro (_ | n) hn
  · omega
  have he := equality (n := n+1)
  refine ⟨he, ?_⟩
  obtain ⟨M, hs, hd, hM⟩ := attained (n := n+1)
  let v := M⁻¹ *ᵥ (1 : V (n+1))
  have hv := inverse_one M hd
  have hsize : 0 < size v := size_pos (inverse_one_ne M hd)
  have hbound := matrix_bound M hs hd v hv
  rw [← size_sq] at hbound
  rw [he, hM]
  change 1 ≤ (1 / size v)^2 * (((↑(n+1 : ℕ):ℝ)+1)^(n+1) / 4^((n+1)-1) - 1)
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, show (n:ℝ)+1+1 = n+2 by ring]
  field_simp
  nlinarith only [hbound]
