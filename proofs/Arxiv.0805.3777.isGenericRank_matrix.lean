import FormalConjectures.Arxiv.«0805.3777».TensorRank

open Filter Topology Matrix
open scoped Arxiv.«0805.3777»

variable {m n : ℕ}

private def idx (i : Fin m) (j : Fin n) : HolorIndex [m, n] :=
  ⟨[i.1, j.1], .cons i.2 (.cons j.2 .nil)⟩

private def Mat (T : Holor ℂ [m, n]) : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => T (idx i j)

private lemma continuous_Mat : Continuous (Mat : Holor ℂ [m, n] → Matrix (Fin m) (Fin n) ℂ) :=
  continuous_matrix fun i j => continuous_apply (idx i j)

private lemma sum_apply_h {ds : List ℕ} {ι : Type*} (s : Finset ι) (f : ι → Holor ℂ ds)
    (t : HolorIndex ds) : (∑ k ∈ s, f k) t = ∑ k ∈ s, f k t := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]; rfl

private lemma rank_le_cprank (T : Holor ℂ [m, n]) : (Mat T).rank ≤ T.cprank := by
  classical
  have haux : ∀ {k : ℕ} {ds : List ℕ} {x : Holor ℂ ds}, Holor.CPRankMax k x →
      ∀ h : ds = [m, n], (Mat (h ▸ x)).rank ≤ k := by
    intro k ds x hx
    induction hx with
    | zero => intro h; subst h; show (Mat 0).rank ≤ 0; rw [show Mat (0 : Holor ℂ [m, n]) = 0 by ext i j; rfl, rank_zero]
    | @succ k ds x y hx _ ih =>
      intro h; subst h; show (Mat (x + y)).rank ≤ k + 1
      have h1 : (Mat x).rank ≤ 1 := by
        cases hx with | cons a y hy => cases hy with | cons b z _ =>
          rw [show Mat (Holor.mul a (Holor.mul b z)) = vecMulVec
            (fun i : Fin m => a ⟨[i.1], .cons i.2 .nil⟩)
            (fun j : Fin n => b ⟨[j.1], .cons j.2 .nil⟩ * z ⟨[], .nil⟩) by ext i j; rfl]
          exact rank_vecMulVec_le _ _
      have h2 := ih rfl; change (Mat y).rank ≤ k at h2
      have h3 : (Mat x + Mat y).rank ≤ (Mat x).rank + (Mat y).rank :=
        (Submodule.finrank_mono (by simpa only [mulVecLin_add] using
          LinearMap.range_add_le (Mat x).mulVecLin (Mat y).mulVecLin)).trans
          (Submodule.finrank_add_le_finrank_add_finrank _ _)
      rw [show Mat (x + y) = Mat x + Mat y by ext i j; rfl]; omega
  exact haux (Nat.find_spec (p := fun k => Holor.CPRankMax k T)
    ⟨[m, n].prod, Holor.cprankMax_upper_bound T⟩) rfl

private def vecH (k : ℕ) (u : Fin k → ℂ) : Holor ℂ [k] := fun t =>
  if h : t.1.headI < k then u ⟨_, h⟩ else 0

private def outer (u : Fin m → ℂ) (v : Fin n → ℂ) : Holor ℂ [m, n] :=
  Holor.mul (vecH m u) (Holor.mul (vecH n v) (fun _ => 1 : Holor ℂ []))

private lemma outer_apply (u : Fin m → ℂ) (v : Fin n → ℂ) (i : Fin m) (j : Fin n) :
    outer u v (idx i j) = u i * v j := by
  change vecH m u ⟨[i.1], .cons i.2 .nil⟩ * (vecH n v ⟨[j.1], .cons j.2 .nil⟩ * (1 : ℂ)) = _
  simp [vecH]

private lemma cprank_of_decomp {r : ℕ} (u : Fin r → Fin m → ℂ) (v : Fin r → Fin n → ℂ)
    (T : Holor ℂ [m, n]) (h : ∀ i j, T (idx i j) = ∑ k, u k i * v k j) : T.cprank ≤ r := by
  classical
  have hT : T = ∑ k, outer (u k) (v k) := funext fun ⟨_, hl⟩ => by
    cases hl with | cons h1 hl => cases hl with | cons h2 hl => cases hl
    change T (idx ⟨_, h1⟩ ⟨_, h2⟩) = _
    rw [h, sum_apply_h]; simp only [outer_apply]
  have hm := Holor.cprankMax_sum (n := 1) Finset.univ (fun k => outer (u k) (v k))
    (fun k _ => Holor.cprankMax_1 (.cons _ _ (.cons _ _ (.nil _))))
  rw [Finset.card_univ, Fintype.card_fin, mul_one, ← hT] at hm
  unfold Holor.cprank; exact Nat.find_min' _ hm

private lemma cprank_le (T : Holor ℂ [m, n]) : T.cprank ≤ min m n :=
  le_min (cprank_of_decomp (fun k i => if i = k then 1 else 0) (fun k j => T (idx k j)) T
      fun _ _ => by simp [ite_mul])
    (cprank_of_decomp (fun k i => T (idx i k)) (fun k j => if k = j then 1 else 0) T
      fun _ _ => by simp [mul_ite])

private lemma eventually_det_ne {k : ℕ} (B : Matrix (Fin k) (Fin k) ℂ) :
    ∀ᶠ t in 𝓝[≠] (0 : ℂ), (B + t • (1 : Matrix (Fin k) (Fin k) ℂ)).det ≠ 0 := by
  simpa only [Polynomial.IsRoot, eval_charpoly, sub_neg_eq_add, scalar_apply,
    ← smul_one_eq_diagonal, add_comm] using
    (Polynomial.eventually_cofinite_not_isRoot (charpoly_monic (-B)).ne_zero).filter_mono
      (nhdsNE_le_cofinite (0 : ℂ))

private def Sel (k l : ℕ) (h : k ≤ l) : Matrix (Fin k) (Fin l) ℂ :=
  (1 : Matrix (Fin l) (Fin l) ℂ).submatrix (Fin.castLE h) id

private def Sel' (k l : ℕ) (h : k ≤ l) : Matrix (Fin l) (Fin k) ℂ :=
  (1 : Matrix (Fin l) (Fin l) ℂ).submatrix id (Fin.castLE h)

private lemma Sel_mul (k l : ℕ) (h : k ≤ l) : Sel k l h * Sel' k l h = 1 := by
  unfold Sel Sel'
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul, submatrix_one _ (Fin.castLE_injective h)]

private def ofMat (A : Matrix (Fin m) (Fin n) ℂ) : Holor ℂ [m, n] :=
  ∑ k : Fin m, outer (fun i => if i = k then 1 else 0) (A k)

private lemma Mat_ofMat (A : Matrix (Fin m) (Fin n) ℂ) : Mat (ofMat A) = A := by
  ext i j; change (ofMat A) (idx i j) = _; rw [ofMat, sum_apply_h]; simp [outer_apply, ite_mul]

private lemma tendsto_perturb (T H : Holor ℂ [m, n]) :
    Tendsto (fun t : ℂ => T + t • H) (𝓝[≠] 0) (𝓝 T) := by
  have hc : Continuous fun t : ℂ => T + t • H := continuous_pi fun x => by
    change Continuous fun t : ℂ => T x + t * H x
    exact continuous_const.add (continuous_id.mul continuous_const)
  have h0 : T + (0 : ℂ) • H = T := funext fun x => by change T x + 0 * H x = T x; simp
  have := hc.continuousAt (x := 0); rw [ContinuousAt, h0] at this
  exact this.mono_left nhdsWithin_le_nhds

theorem OMA.solution : type_of% @Arxiv.«0805.3777».isGenericRank_matrix := by
  intro m n
  rcases le_total m n with h | h
  · refine ⟨{T | (Mat T * Sel' m n h).det ≠ 0},
      isOpen_ne_fun ((continuous_Mat.matrix_mul continuous_const).matrix_det) continuous_const,
      fun T => mem_closure_of_tendsto (tendsto_perturb T (ofMat (Sel m n h))) ?_, fun T hP => ?_⟩
    · filter_upwards [eventually_det_ne (Mat T * Sel' m n h)] with t ht
      change (Mat (T + t • ofMat (Sel m n h)) * Sel' m n h).det ≠ 0
      rwa [show Mat (T + t • ofMat (Sel m n h)) = Mat T + t • Mat (ofMat (Sel m n h)) by ext i j; rfl,
        Mat_ofMat, Matrix.add_mul, Matrix.smul_mul, Sel_mul]
    · have hu : IsUnit (Mat T * Sel' m n h) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hP)
      have h1 := rank_of_isUnit _ hu; rw [Fintype.card_fin] at h1
      have h2 := rank_mul_le_left (Mat T) (Sel' m n h)
      have h3 := rank_le_cprank T; have h4 := cprank_le T; omega
  · refine ⟨{T | (Sel n m h * Mat T).det ≠ 0},
      isOpen_ne_fun ((continuous_const.matrix_mul continuous_Mat).matrix_det) continuous_const,
      fun T => mem_closure_of_tendsto (tendsto_perturb T (ofMat (Sel' n m h))) ?_, fun T hQ => ?_⟩
    · filter_upwards [eventually_det_ne (Sel n m h * Mat T)] with t ht
      change (Sel n m h * Mat (T + t • ofMat (Sel' n m h))).det ≠ 0
      rwa [show Mat (T + t • ofMat (Sel' n m h)) = Mat T + t • Mat (ofMat (Sel' n m h)) by ext i j; rfl,
        Mat_ofMat, Matrix.mul_add, Matrix.mul_smul, Sel_mul]
    · have hu : IsUnit (Sel n m h * Mat T) := (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hQ)
      have h1 := rank_of_isUnit _ hu; rw [Fintype.card_fin] at h1
      have h2 := rank_mul_le_right (Sel n m h) (Mat T)
      have h3 := rank_le_cprank T; have h4 := cprank_le T; omega
