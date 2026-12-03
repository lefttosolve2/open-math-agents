import OMAStatements.S_mo_377532

open OMA.S_mo_377532

private noncomputable def subMat {n m : ℕ} (k : ℕ) (hk : k ≤ min n m)
    (X : Matrix (Fin n) (Fin m) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => X ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_left n m))⟩
    ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk (min_le_right n m))⟩

private noncomputable def subSq {n : ℕ} (k : ℕ) (hk : k ≤ n)
    (A : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin k) (Fin k) ℂ :=
  fun i j => A ⟨i.val, lt_of_lt_of_le i.isLt hk⟩ ⟨j.val, lt_of_lt_of_le j.isLt hk⟩

private noncomputable def evalMat {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) :
    MvPolynomial (Fin n × Fin m) ℂ →+* ℂ :=
  MvPolynomial.eval fun p => X p.1 p.2

private lemma eval_smul {σ : Type*} (f : σ → ℂ) (c : ℂ) (P : MvPolynomial σ ℂ) :
    MvPolynomial.eval f (c • P) = c * MvPolynomial.eval f P := by
  rw [MvPolynomial.smul_eq_C_mul, map_mul, MvPolynomial.eval_C]

private lemma evalMat_smul {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ) (c : ℂ)
    (P : MvPolynomial (Fin n × Fin m) ℂ) : evalMat X (c • P) = c * evalMat X P :=
  eval_smul _ c P

private lemma eval_matAct (n m : ℕ) (g : Matrix (Fin n) (Fin n) ℂ)
    (h : Matrix (Fin m) (Fin m) ℂ) (P : MvPolynomial (Fin n × Fin m) ℂ)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    evalMat X (matAct n m g h P) = evalMat (Matrix.transpose g * X * h) P := by
  change (MvPolynomial.aeval fun p => X p.1 p.2).comp (matAct n m g h) P =
    MvPolynomial.aeval (fun p => (Matrix.transpose g * X * h) p.1 p.2) P
  congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
  simp only [AlgHom.coe_comp, Function.comp_apply, matAct, MvPolynomial.aeval_X, map_sum,
    map_smul, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by ring

private lemma eval_prinMinor {n m k : ℕ} (hk : k ≤ min n m) (X : Matrix (Fin n) (Fin m) ℂ) :
    evalMat X (prinMinor n m k hk) = (subMat k hk X).det := by
  let M : Matrix (Fin k) (Fin k) (MvPolynomial (Fin n × Fin m) ℂ) :=
    Matrix.of fun i j => MvPolynomial.X
      (⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_left n m))⟩,
       ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk (min_le_right n m))⟩)
  change evalMat X M.det = (subMat k hk X).det
  rw [RingHom.map_det]; congr 1; ext i j; simp [M, evalMat, subMat]

private lemma upperUnitriangular_det_one {k : ℕ} {u : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) : u.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (M := u) fun _ _ h => hu.1 _ _ h]
  exact Finset.prod_eq_one fun i _ => hu.2 i

private lemma upperUnitriangular_mul {k : ℕ} {u v : Matrix (Fin k) (Fin k) ℂ}
    (hu : IsUpperUnitriangular u) (hv : IsUpperUnitriangular v) :
    IsUpperUnitriangular (u * v) := by
  refine ⟨fun i j hij => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun t _ => ?_
    by_cases hti : t < i
    · simp [hu.1 i t hti]
    · simp [hv.1 t j (lt_of_lt_of_le hij (not_lt.mp hti))]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · simp [hu.2 i, hv.2 i]
    · intro t _ hti; rcases lt_or_gt_of_ne hti with h | h <;> simp [hu.1, hv.1, h]
    · simp

private noncomputable def mkGL {k : ℕ} (u : Matrix (Fin k) (Fin k) ℂ)
    (hu : IsUpperUnitriangular u) : Matrix.GeneralLinearGroup (Fin k) ℂ :=
  Matrix.GeneralLinearGroup.mk'' u (by rw [upperUnitriangular_det_one hu]; exact isUnit_one)

private lemma sum_fin_eq_of_ge_zero {n k : ℕ} (hk : k ≤ n) (f : Fin n → ℂ)
    (hf : ∀ a : Fin n, k ≤ a.val → f a = 0) :
    ∑ a : Fin n, f a = ∑ a : Fin k, f ⟨a.val, lt_of_lt_of_le a.isLt hk⟩ := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun a : Fin n => a.val < k),
    Finset.sum_eq_zero (fun a ha => hf a (not_lt.mp (Finset.mem_filter.mp ha).2)), add_zero]
  exact Finset.sum_bij (fun a ha => ⟨a.val, (Finset.mem_filter.mp ha).2⟩)
    (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
    (fun b _ => ⟨⟨b.val, lt_of_lt_of_le b.isLt hk⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩) fun _ _ => rfl

private lemma det_subMat_mul_upper {n m k : ℕ} (hk : k ≤ min n m)
    {u : Matrix (Fin n) (Fin n) ℂ} {v : Matrix (Fin m) (Fin m) ℂ}
    (hu : IsUpperUnitriangular u) (hv : IsUpperUnitriangular v)
    (X : Matrix (Fin n) (Fin m) ℂ) :
    (subMat k hk (Matrix.transpose u * X * v)).det = (subMat k hk X).det := by
  have hsub : subMat k hk (Matrix.transpose u * X * v) =
      Matrix.transpose (subSq k (le_trans hk (min_le_left n m)) u) * subMat k hk X *
        subSq k (le_trans hk (min_le_right n m)) v := by
    ext i j; simp only [subMat, subSq, Matrix.mul_apply, Matrix.transpose_apply]
    rw [sum_fin_eq_of_ge_zero (le_trans hk (min_le_right n m)) _ fun b hb => by
      have hvb : v b ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk (min_le_right n m))⟩ = 0 :=
        hv.1 _ _ (Fin.lt_def.mpr (lt_of_lt_of_le j.isLt hb))
      simp [hvb]]
    refine Finset.sum_congr rfl fun b _ => ?_; congr 1
    exact sum_fin_eq_of_ge_zero (le_trans hk (min_le_left n m)) _ fun a ha => by
      have hua : u a ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_left n m))⟩ = 0 :=
        hu.1 _ _ (Fin.lt_def.mpr (lt_of_lt_of_le i.isLt ha))
      simp [hua]
  have huk : IsUpperUnitriangular (subSq k (le_trans hk (min_le_left n m)) u) :=
    ⟨fun i j h => hu.1 _ _ h, fun i => hu.2 _⟩
  have hvk : IsUpperUnitriangular (subSq k (le_trans hk (min_le_right n m)) v) :=
    ⟨fun i j h => hv.1 _ _ h, fun i => hv.2 _⟩
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    upperUnitriangular_det_one huk, upperUnitriangular_det_one hvk, one_mul, mul_one]

private lemma prinMinor_matAct_upper {n m k : ℕ} (hk : k ≤ min n m)
    {u : Matrix (Fin n) (Fin n) ℂ} {v : Matrix (Fin m) (Fin m) ℂ}
    (hu : IsUpperUnitriangular u) (hv : IsUpperUnitriangular v) :
    matAct n m u v (prinMinor n m k hk) = prinMinor n m k hk := by
  apply MvPolynomial.funext; intro f
  let X : Matrix (Fin n) (Fin m) ℂ := fun i j => f (i, j)
  change evalMat X (matAct n m u v (prinMinor n m k hk)) = evalMat X (prinMinor n m k hk)
  rw [eval_matAct, eval_prinMinor, eval_prinMinor, det_subMat_mul_upper hk hu hv]

private lemma prinMinor_matAct_diag {n m k : ℕ} (hk : k ≤ min n m)
    (d₁ : Fin n → ℂ) (d₂ : Fin m → ℂ) :
    matAct n m (Matrix.diagonal d₁) (Matrix.diagonal d₂) (prinMinor n m k hk) =
      (∏ i : Fin k, d₁ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_left n m))⟩ *
        d₂ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_right n m))⟩) •
          prinMinor n m k hk := by
  apply MvPolynomial.funext; intro f
  let X : Matrix (Fin n) (Fin m) ℂ := fun i j => f (i, j)
  change evalMat X _ = evalMat X _
  rw [eval_matAct, evalMat_smul, eval_prinMinor, eval_prinMinor]
  have hsub : subMat k hk (Matrix.transpose (Matrix.diagonal d₁) * X * Matrix.diagonal d₂) =
      Matrix.diagonal (fun i : Fin k =>
        d₁ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans hk (min_le_left n m))⟩) *
        subMat k hk X * Matrix.diagonal (fun j : Fin k =>
          d₂ ⟨j.val, lt_of_lt_of_le j.isLt (le_trans hk (min_le_right n m))⟩) := by
    ext i j; simp [subMat, Matrix.mul_apply, Matrix.diagonal]
  rw [hsub, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal]
  simp [Finset.prod_mul_distrib]; ring

private noncomputable def oneNM (n m : ℕ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if i.val = j.val then 1 else 0

private lemma eval_oneNM_prinMinor {n m k : ℕ} (hk : k ≤ min n m) :
    evalMat (oneNM n m) (prinMinor n m k hk) = 1 := by
  rw [eval_prinMinor]
  have hone : subMat k hk (oneNM n m) = 1 := by
    ext i j; simp [subMat, oneNM, Matrix.one_apply, Fin.ext_iff]
  rw [hone, Matrix.det_one]

private noncomputable def diagNM {n m : ℕ} (d : Fin (min n m) → ℂ) : Matrix (Fin n) (Fin m) ℂ :=
  fun i j => if h : i.val = j.val then d ⟨i.val, lt_min i.isLt (h ▸ j.isLt)⟩ else 0

private lemma ldu_reduction {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℂ)
    (hX : ∀ k : Fin (min n m), (subMat (k.val + 1) (Nat.succ_le_of_lt k.isLt) X).det ≠ 0) :
    ∃ (u : Matrix (Fin n) (Fin n) ℂ) (v : Matrix (Fin m) (Fin m) ℂ)
      (d : Fin (min n m) → ℂ),
      IsUpperUnitriangular u ∧ IsUpperUnitriangular v ∧ Matrix.transpose u * X * v = diagNM d := by
  have hrec : ∀ s ≤ min n m, ∃ (u : Matrix (Fin n) (Fin n) ℂ) (v : Matrix (Fin m) (Fin m) ℂ),
      IsUpperUnitriangular u ∧ IsUpperUnitriangular v ∧
      ∀ (i : Fin n) (j : Fin m), (i.val < s ∨ j.val < s) → i.val ≠ j.val →
        (Matrix.transpose u * X * v) i j = 0 := by
    intro s; induction s with
    | zero =>
      intro _; exact ⟨1, 1, ⟨fun i j h => by simp [Matrix.one_apply, h.ne'], fun i => by simp⟩,
        ⟨fun i j h => by simp [Matrix.one_apply, h.ne'], fun i => by simp⟩, fun _ _ h => by simp at h⟩
    | succ s ih =>
      intro hs; obtain ⟨u, v, hu, hv, hM⟩ := ih (Nat.le_of_succ_le hs)
      let M := Matrix.transpose u * X * v
      let sn : Fin n := ⟨s, lt_of_lt_of_le hs (min_le_left n m)⟩
      let sm : Fin m := ⟨s, lt_of_lt_of_le hs (min_le_right n m)⟩
      have hMs_ne : M sn sm ≠ 0 := by
        let Ms := subMat (s + 1) hs M
        have htri : Ms.IsUpperTriangular := fun i j hij =>
          hM _ _ (Or.inr (lt_of_lt_of_le hij (Nat.lt_succ_iff.mp i.isLt))) (Fin.val_ne_of_ne hij.ne')
        have hdet : Ms.det = (subMat (s + 1) hs X).det := det_subMat_mul_upper hs hu hv X
        rw [Matrix.det_of_isUpperTriangular (M := Ms) htri] at hdet; intro hzero
        exact hX ⟨s, hs⟩ (hdet ▸ Finset.prod_eq_zero (Finset.mem_univ ⟨s, Nat.lt_succ_self s⟩)
          (by simpa [Ms, subMat, sn, sm] using hzero))
      let u₁ : Matrix (Fin n) (Fin n) ℂ := fun a b =>
        (if a = b then 1 else 0) + (if a = sn ∧ s < b.val then -(M b sm / M sn sm) else 0)
      let v₁ : Matrix (Fin m) (Fin m) ℂ := fun a b =>
        (if a = b then 1 else 0) + (if a = sm ∧ s < b.val then -(M sn b / M sn sm) else 0)
      have hu₁ : IsUpperUnitriangular u₁ := ⟨fun i j hij => by
        have h2 : ¬ (i = sn ∧ s < j.val) := fun ⟨h, hj⟩ => by subst h; exact not_lt.mpr (le_of_lt hj) hij
        simp [u₁, hij.ne', h2], fun i => by
        have h2 : ¬ (i = sn ∧ s < i.val) := fun ⟨h, hi⟩ => by subst h; exact lt_irrefl _ hi
        simp [u₁, h2]⟩
      have hv₁ : IsUpperUnitriangular v₁ := ⟨fun i j hij => by
        have h2 : ¬ (i = sm ∧ s < j.val) := fun ⟨h, hj⟩ => by subst h; exact not_lt.mpr (le_of_lt hj) hij
        simp [v₁, hij.ne', h2], fun i => by
        have h2 : ¬ (i = sm ∧ s < i.val) := fun ⟨h, hi⟩ => by subst h; exact lt_irrefl _ hi
        simp [v₁, h2]⟩
      refine ⟨u * u₁, v * v₁, upperUnitriangular_mul hu hu₁, upperUnitriangular_mul hv hv₁,
        fun i j hij hne => ?_⟩
      have hmul : Matrix.transpose (u * u₁) * X * (v * v₁) = Matrix.transpose u₁ * M * v₁ := by
        simp only [M, Matrix.transpose_mul, Matrix.mul_assoc]
      rw [hmul]
      have huM : ∀ a b, (Matrix.transpose u₁ * M) a b =
          M a b + if s < a.val then -(M a sm / M sn sm) * M sn b else 0 := by
        intro a b; rw [Matrix.mul_apply]; simp_rw [Matrix.transpose_apply, u₁, add_mul, Finset.sum_add_distrib]
        congr 1; · simp [Finset.sum_ite_eq']
        · by_cases ha : s < a.val <;> simp [ha, Finset.sum_ite_eq']
      have huv : (Matrix.transpose u₁ * M * v₁) i j =
          (Matrix.transpose u₁ * M) i j +
            if s < j.val then -((Matrix.transpose u₁ * M) i sm) * (M sn j / M sn sm) else 0 := by
        rw [Matrix.mul_apply]; simp_rw [v₁, mul_add, Finset.sum_add_distrib]
        congr 1; · simp [Finset.sum_ite_eq']
        · by_cases hj : s < j.val
          · simp only [hj, and_true, ↓reduceIte, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ]; ring
          · simp [hj]
      rw [huv, huM i j, huM i sm]
      by_cases hi_lt : i.val < s
      · have hnot : ¬ s < i.val := by omega
        have hM1 : M i j = 0 := hM i j (Or.inl hi_lt) hne
        have hM2 : M i sm = 0 := hM i sm (Or.inl hi_lt) (by change i.val ≠ s; omega)
        simp [hnot, hM1, hM2]
      · by_cases hj_lt : j.val < s
        · have hnot : ¬ s < j.val := by omega
          have hM1 : M i j = 0 := hM i j (Or.inr hj_lt) hne
          have hM2 : M sn j = 0 := hM sn j (Or.inr hj_lt) (by change s ≠ j.val; omega)
          simp [hnot, hM1, hM2]
        · rcases hij with hi | hj
          · have his : i = sn := Fin.ext (by dsimp [sn]; omega)
            have hj_gt : s < j.val := by omega
            have hnot_sn : ¬ s < sn.val := by dsimp [sn]; omega
            rw [his]; simp only [hj_gt, hnot_sn, ↓reduceIte, add_zero]
            field_simp [hMs_ne]; ring
          · have hjs : j = sm := Fin.ext (by dsimp [sm]; omega)
            have hi_gt : s < i.val := by omega
            have hnot_sm : ¬ s < sm.val := by dsimp [sm]; omega
            rw [hjs]; simp only [hi_gt, hnot_sm, ↓reduceIte, add_zero]
            field_simp [hMs_ne]; ring
  obtain ⟨u, v, hu, hv, hM⟩ := hrec (min n m) le_rfl
  let d : Fin (min n m) → ℂ := fun k =>
    (Matrix.transpose u * X * v) ⟨k.val, lt_of_lt_of_le k.isLt (min_le_left n m)⟩
      ⟨k.val, lt_of_lt_of_le k.isLt (min_le_right n m)⟩
  refine ⟨u, v, d, hu, hv, ?_⟩; ext i j
  by_cases hij : i.val = j.val
  · simp only [diagNM, dif_pos hij, d]
    exact congrArg₂ (Matrix.transpose u * X * v) (Fin.ext rfl) (Fin.ext hij.symm)
  · have hlt : i.val < min n m ∨ j.val < min n m := by
      rcases le_total n m with hnm | hmn
      · exact Or.inl (lt_of_lt_of_le i.isLt (by simp [hnm]))
      · exact Or.inr (lt_of_lt_of_le j.isLt (by simp [hmn]))
    simp [diagNM, hij, hM i j hlt hij]

private lemma coeff_aeval_smul {σ : Type*} [DecidableEq σ] (c : σ → ℂ)
    (Q : MvPolynomial σ ℂ) (w : σ →₀ ℕ) :
    MvPolynomial.coeff w (MvPolynomial.aeval (fun i => c i • MvPolynomial.X i) Q) =
      (w.prod fun i e => c i ^ e) * Q.coeff w := by
  induction Q using MvPolynomial.induction_on generalizing w with
  | C a =>
    rw [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    by_cases hw : 0 = w
    · subst hw; simp
    · simp [hw]
  | add p q hp hq => simp only [map_add, MvPolynomial.coeff_add, hp, hq, mul_add]
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.aeval_X, MvPolynomial.smul_eq_C_mul, ← mul_assoc,
      MvPolynomial.coeff_mul_X']
    split_ifs with hi
    · rw [mul_comm _ (MvPolynomial.C (c i)), MvPolynomial.coeff_C_mul, hp (w - Finsupp.single i 1),
        MvPolynomial.coeff_mul_X', if_pos hi]
      have hsub : w = (w - Finsupp.single i 1) + Finsupp.single i 1 :=
        (tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)))).symm
      conv_rhs => lhs; rw [hsub]
      rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
        Finsupp.prod_single_index (h := fun x e => c x ^ e) (pow_zero _), pow_one]
      ring
    · rw [MvPolynomial.coeff_mul_X', if_neg hi, mul_zero]

private lemma isHighestWeight_mp (n m : ℕ) (P : MvPolynomial (Fin n × Fin m) ℂ) :
    IsHighestWeightVector n m P →
      ∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
        P = c • ∏ k : Fin (min n m),
          (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ (a k) := by
    rintro ⟨hP0, hU, hT⟩
    let r := min n m
    let diagX : Fin n × Fin m → MvPolynomial (Fin r) ℂ := fun p =>
      if h : p.1.val = p.2.val then MvPolynomial.X ⟨p.1.val, lt_min p.1.isLt (h ▸ p.2.isLt)⟩ else 0
    let Q : MvPolynomial (Fin r) ℂ := MvPolynomial.aeval diagX P
    have hQ_eval : ∀ d : Fin r → ℂ, Q.eval d = evalMat (diagNM d) P := by
      intro d
      change (MvPolynomial.aeval d).comp (MvPolynomial.aeval diagX) P =
        MvPolynomial.aeval (fun p => diagNM d p.1 p.2) P
      congr 1; apply MvPolynomial.algHom_ext; rintro ⟨i, j⟩
      by_cases hij : i.val = j.val <;> simp [diagX, diagNM, hij]
    let prodDelta : MvPolynomial (Fin n × Fin m) ℂ :=
      ∏ k : Fin r, prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)
    have hprod_ne0 : prodDelta ≠ 0 := by
      intro h0; have hev := congr_arg (evalMat (oneNM n m)) h0
      simp only [prodDelta, map_prod, eval_oneNM_prinMinor, Finset.prod_const_one, map_zero] at hev
      exact one_ne_zero hev
    have hPprod_ne0 : P * prodDelta ≠ 0 := mul_ne_zero hP0 hprod_ne0
    have hX_ex : ∃ X : Matrix (Fin n) (Fin m) ℂ, evalMat X (P * prodDelta) ≠ 0 := by
      by_contra hnot; push Not at hnot
      exact hPprod_ne0 (MvPolynomial.funext fun f => hnot (fun i j => f (i, j)))
    obtain ⟨X₀, hX₀⟩ := hX_ex
    simp only [map_mul, mul_ne_zero_iff, prodDelta, map_prod, Finset.prod_ne_zero_iff,
      Finset.mem_univ, forall_true_left, eval_prinMinor] at hX₀
    obtain ⟨u₀, v₀, d₀, hu₀, hv₀, hLDU₀⟩ := ldu_reduction X₀ hX₀.2
    have hQ0 : Q ≠ 0 := by
      intro h0; have hev := congr_arg (MvPolynomial.eval d₀) h0
      have hU₀ : matAct n m u₀ v₀ P = P := hU (mkGL u₀ hu₀) (mkGL v₀ hv₀) hu₀ hv₀
      rw [hQ_eval, ← hLDU₀, ← eval_matAct, hU₀] at hev
      exact hX₀.1 (by simpa using hev)
    have hQ_supp : ∀ w₁ ∈ Q.support, ∀ w₂ ∈ Q.support, w₁ = w₂ := by
      intro w₁ hw₁ w₂ hw₂; by_contra hne
      have hk0 : ∃ k₀ : Fin r, w₁ k₀ ≠ w₂ k₀ := by
        by_contra hall; push Not at hall; exact hne (Finsupp.ext hall)
      obtain ⟨k₀, hk₀⟩ := hk0
      let μ : Fin r → ℂˣ := fun k => if k = k₀ then ⟨2, 2⁻¹, by norm_num, by norm_num⟩ else 1
      let d₁ : Fin n → ℂˣ := fun i => if h : i.val < r then μ ⟨i.val, h⟩ else 1
      obtain ⟨χ, hχ⟩ := hT d₁ (fun _ => 1)
      have hQ_scale : MvPolynomial.aeval (fun k => (μ k : ℂ) • MvPolynomial.X k) Q = χ • Q := by
        apply MvPolynomial.funext; intro t
        have hev := congr_arg (evalMat (diagNM t)) hχ
        rw [eval_matAct, evalMat_smul] at hev
        have hdiag_eq : Matrix.transpose (Matrix.diagonal fun i => (d₁ i : ℂ)) * diagNM t *
            (Matrix.diagonal fun _ : Fin m => ((1 : ℂˣ) : ℂ)) = diagNM fun k => (μ k : ℂ) * t k := by
          rw [Matrix.diagonal_transpose]; ext i j
          simp only [Matrix.diagonal_mul, Matrix.mul_diagonal, diagNM, Units.val_one]
          by_cases hij : i.val = j.val
          · have hir : i.val < r := lt_min i.isLt (hij ▸ j.isLt)
            have hjr : j.val < r := hij ▸ hir
            simp [hij, d₁, hjr]
          · simp [hij]
        rw [hdiag_eq, ← hQ_eval] at hev
        have hcomp : MvPolynomial.eval t (MvPolynomial.aeval (fun k => (μ k : ℂ) • MvPolynomial.X k) Q) =
            Q.eval (fun k => (μ k : ℂ) * t k) := by
          change (MvPolynomial.aeval t).comp (MvPolynomial.aeval fun k => (μ k : ℂ) • MvPolynomial.X k) Q =
            MvPolynomial.aeval (fun k => (μ k : ℂ) * t k) Q
          congr 1; apply MvPolynomial.algHom_ext; intro k; simp
        rw [hcomp, eval_smul]
        rwa [← hQ_eval] at hev
      have hc1 := congr_arg (MvPolynomial.coeff w₁) hQ_scale
      have hc2 := congr_arg (MvPolynomial.coeff w₂) hQ_scale
      rw [coeff_aeval_smul, MvPolynomial.coeff_smul, smul_eq_mul] at hc1 hc2
      have h1 := mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hw₁) hc1
      have h2 := mul_right_cancel₀ (MvPolynomial.mem_support_iff.mp hw₂) hc2
      have hpow : ∀ w : Fin r →₀ ℕ, (w.prod fun k e => (μ k : ℂ) ^ e) = (2 : ℂ) ^ (w k₀) := fun w => by
        rw [Finsupp.prod, Finset.prod_eq_single k₀]
        · simp [μ]
        · intro k _ hk; simp [μ, hk]
        · intro hk; simp [Finsupp.notMem_support_iff.mp hk]
      have hnorm := congr_arg (fun z : ℂ => ‖z‖) ((hpow w₁).symm.trans (h1.trans h2.symm |>.trans (hpow w₂)))
      simp only [norm_pow, Complex.norm_ofNat] at hnorm
      have hnorm' : ((2 ^ w₁ k₀ : ℕ) : ℝ) = ((2 ^ w₂ k₀ : ℕ) : ℝ) := by simpa using hnorm
      exact hk₀ (Nat.pow_right_injective (by norm_num) (Nat.cast_injective hnorm'))
    obtain ⟨w, hw⟩ := MvPolynomial.support_nonempty.mpr hQ0
    have hQ_mono : Q = MvPolynomial.monomial w (Q.coeff w) := by
      ext v
      by_cases hv : v = w
      · subst hv; simp
      · have hv_not : v ∉ Q.support := fun h => hv (hQ_supp v h w hw)
        simp [MvPolynomial.notMem_support_iff.mp hv_not, MvPolynomial.coeff_monomial, Ne.symm hv]
    let c : ℂ := Q.coeff w
    have hc0 : c ≠ 0 := MvPolynomial.mem_support_iff.mp hw
    let b : Fin r → ℤ := fun k =>
      if h : k.val + 1 < r then (w k : ℤ) - w ⟨k.val + 1, h⟩ else w k
    let negExp : Fin r → ℕ := fun k => (max 0 (-b k)).toNat
    let posExp : Fin r → ℕ := fun k => (max 0 (b k)).toNat
    have hb_eq : ∀ k, (posExp k : ℤ) - (negExp k : ℤ) = b k := fun k => by
      dsimp [posExp, negExp]; omega
    let LHS : MvPolynomial (Fin n × Fin m) ℂ :=
      P * ∏ k : Fin r, (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ negExp k
    let RHS : MvPolynomial (Fin n × Fin m) ℂ :=
      c • ∏ k : Fin r, (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ posExp k
    have hpoly_eq : LHS = RHS := by
      have hmul_eq : LHS * prodDelta = RHS * prodDelta := by
        apply MvPolynomial.funext; intro f
        let X : Matrix (Fin n) (Fin m) ℂ := fun i j => f (i, j)
        change evalMat X (LHS * prodDelta) = evalMat X (RHS * prodDelta)
        rw [map_mul (evalMat X) LHS prodDelta, map_mul (evalMat X) RHS prodDelta]
        by_cases hpd : evalMat X prodDelta = 0
        · simp [hpd]
        · suffices evalMat X LHS = evalMat X RHS by rw [this]
          have hmin : ∀ k : Fin r, (subMat (k.val + 1) (Nat.succ_le_of_lt k.isLt) X).det ≠ 0 := by
            simpa [prodDelta, map_prod, Finset.prod_ne_zero_iff, eval_prinMinor] using hpd
          obtain ⟨u, v, d, hu, hv, hLDU⟩ := ldu_reduction X hmin
          have hΔ_val : ∀ k : Fin r, evalMat X (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) =
              ∏ i : Fin (k.val + 1), d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩ := by
            intro k; rw [eval_prinMinor, ← det_subMat_mul_upper (Nat.succ_le_of_lt k.isLt) hu hv X, hLDU]
            have hsubd : subMat (k.val + 1) (Nat.succ_le_of_lt k.isLt) (diagNM d) =
                Matrix.diagonal fun i : Fin (k.val + 1) =>
                  d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩ := by
              ext i j; by_cases h : i.val = j.val <;> simp [subMat, diagNM, Matrix.diagonal, Fin.ext_iff, h]
            rw [hsubd, Matrix.det_diagonal]
          have hd_ne : ∀ k : Fin r, d k ≠ 0 := fun k hk => hmin k (by
            rw [← eval_prinMinor, hΔ_val k]
            exact Finset.prod_eq_zero (Finset.mem_univ ⟨k.val, Nat.lt_succ_self k.val⟩) (by simpa using hk))
          have hP_val : evalMat X P = c * ∏ k : Fin r, d k ^ w k := by
            have hev := congr_arg (MvPolynomial.eval d) hQ_mono
            have hU_eq : matAct n m u v P = P := hU (mkGL u hu) (mkGL v hv) hu hv
            rw [hQ_eval, ← hLDU, ← eval_matAct, hU_eq] at hev
            have hprod_eq : (w.prod fun k e => d k ^ e) = ∏ k : Fin r, d k ^ w k := by
              rw [Finsupp.prod]
              exact Finset.prod_subset (Finset.subset_univ _) fun k _ hk => by
                simp [Finsupp.notMem_support_iff.mp hk]
            simpa [c, MvPolynomial.eval_monomial, hprod_eq, mul_comm] using hev
          have htele : (∏ k : Fin r, d k ^ w k) *
              (∏ k : Fin r, (∏ i : Fin (k.val + 1),
                d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩) ^ negExp k) =
              ∏ k : Fin r, (∏ i : Fin (k.val + 1),
                d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩) ^ posExp k := by
            let D : Fin r → ℂ := fun k =>
              ∏ i : Fin (k.val + 1), d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩
            have hD_ne : ∀ k, D k ≠ 0 := fun k => Finset.prod_ne_zero_iff.mpr fun i _ => hd_ne _
            have hzpow_sum : ∀ (z : ℂ) (hz : z ≠ 0) (f : Fin r → ℤ),
                (∏ k : Fin r, z ^ f k) = z ^ ∑ k : Fin r, f k := by
              intro z hz f
              induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
              | empty => simp
              | insert a s ha ih =>
                rw [Finset.prod_insert ha, Finset.sum_insert ha, zpow_add₀ hz, ih]
            have hsum_b : ∀ j : ℕ, ∀ i : Fin r, r - i.val = j →
                (∑ k : Fin r, if i ≤ k then b k else 0) = (w i : ℤ) := by
              intro j; induction j with
              | zero => intro i hi; omega
              | succ j ih =>
                intro i hi; by_cases hlt : i.val + 1 < r
                · let i' : Fin r := ⟨i.val + 1, hlt⟩
                  have hsplit : (∑ k : Fin r, if i ≤ k then b k else 0) =
                      b i + ∑ k : Fin r, if i' ≤ k then b k else 0 := by
                    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), if_pos le_rfl]
                    congr 1
                    have h2 : ∑ k : Fin r, (if i' ≤ k then b k else 0) =
                        ∑ k ∈ Finset.univ.erase i, (if i' ≤ k then b k else 0) := by
                      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i),
                        if_neg (by simp [Fin.le_def, i']), zero_add]
                    rw [h2]; refine Finset.sum_congr rfl fun k hk => ?_
                    have hne : k ≠ i := (Finset.mem_erase.mp hk).1
                    have heq_iff : i ≤ k ↔ i' ≤ k := by
                      simp only [Fin.le_def, i']; constructor <;> intro h <;>
                        [exact Nat.succ_le_of_lt (lt_of_le_of_ne h (Fin.val_ne_of_ne hne.symm)); omega]
                    simp [heq_iff]
                  rw [hsplit, ih i' (by simp [i']; omega)]
                  have hbi : b i = (w i : ℤ) - (w i' : ℤ) := dif_pos hlt
                  linarith
                · rw [Finset.sum_eq_single i]
                  · simp [b, hlt]
                  · intro k _ hk; have : ¬ i ≤ k := fun h => hk (Fin.ext (by omega)); simp [this]
                  · simp
            have hdecomp : (∏ k : Fin r, D k ^ (b k : ℤ)) = ∏ i : Fin r, d i ^ (w i : ℤ) := by
              calc ∏ k : Fin r, D k ^ (b k : ℤ)
                  = ∏ k : Fin r, ∏ i : Fin r, (if i ≤ k then d i ^ (b k : ℤ) else 1) := by
                    refine Finset.prod_congr rfl fun k _ => ?_
                    have hpz : ∀ {α : Type} [DecidableEq α] (s : Finset α) (g : α → ℂ) (m : ℤ),
                        (∏ i ∈ s, g i) ^ m = ∏ i ∈ s, g i ^ m := fun s g m => by
                      induction s using Finset.induction_on with
                      | empty => simp
                      | insert a s ha ih => rw [Finset.prod_insert ha, mul_zpow, Finset.prod_insert ha, ih]
                    dsimp only [D]
                    trans (∏ i : Fin (k.val + 1), d ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩ ^ b k)
                    · exact hpz Finset.univ _ (b k)
                    · conv_rhs => rw [← Finset.prod_filter]
                      exact Finset.prod_bij (fun i _ => ⟨i.val, lt_of_lt_of_le i.isLt (Nat.succ_le_of_lt k.isLt)⟩)
                        (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.le_def.mpr (Nat.lt_succ_iff.mp i.isLt)⟩)
                        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
                        (fun t ht => ⟨⟨t.val, Nat.lt_succ_iff.mpr (Finset.mem_filter.mp ht).2⟩,
                          Finset.mem_univ _, Fin.ext rfl⟩)
                        fun _ _ => rfl
                _ = ∏ i : Fin r, ∏ k : Fin r, (if i ≤ k then d i ^ (b k : ℤ) else 1) := Finset.prod_comm
                _ = ∏ i : Fin r, d i ^ (w i : ℤ) := by
                    refine Finset.prod_congr rfl fun i _ => ?_
                    have hite : ∀ k : Fin r, (if i ≤ k then d i ^ (b k : ℤ) else 1) =
                        d i ^ (if i ≤ k then b k else 0) := fun k => by split_ifs <;> simp
                    simp_rw [hite, hzpow_sum (d i) (hd_ne i), hsum_b (r - i.val) i rfl]
            have hmul_z : (∏ k : Fin r, d k ^ (w k : ℤ)) * (∏ k : Fin r, D k ^ (negExp k : ℤ)) =
                ∏ k : Fin r, D k ^ (posExp k : ℤ) := by
              rw [← hdecomp, ← Finset.prod_mul_distrib]
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [← zpow_add₀ (hD_ne k), ← hb_eq k]; ring_nf
            simpa [D, zpow_natCast] using hmul_z
          dsimp only [LHS, RHS]; simp only [map_mul, evalMat_smul, map_prod, map_pow, hP_val]
          simp_rw [hΔ_val]
          rw [mul_assoc, htele]
      exact mul_right_cancel₀ hprod_ne0 hmul_eq
    have hb_nonneg : ∀ k : Fin r, 0 ≤ b k := by
      intro k₀; by_contra hneg; push Not at hneg
      have hk₀_lt : k₀.val + 1 < r := by by_contra hnot; have : b k₀ = (w k₀ : ℤ) := dif_neg hnot; omega
      let kn : Fin n := ⟨k₀.val, lt_of_lt_of_le k₀.isLt (min_le_left n m)⟩
      let kn1 : Fin n := ⟨k₀.val + 1, lt_of_lt_of_le hk₀_lt (min_le_left n m)⟩
      let σ : Equiv.Perm (Fin n) := Equiv.swap kn kn1
      let Xswap : Matrix (Fin n) (Fin m) ℂ := fun i j => oneNM n m (σ i) j
      have hΔ_k0 : evalMat Xswap (prinMinor n m (k₀.val + 1) (Nat.succ_le_of_lt k₀.isLt)) = 0 := by
        rw [eval_prinMinor, Matrix.det_succ_row _ ⟨k₀.val, Nat.lt_succ_self _⟩]
        refine Finset.sum_eq_zero fun col _ => ?_
        have hσ : σ ⟨k₀.val, lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (Nat.succ_le_of_lt k₀.isLt) (min_le_left n m))⟩ = kn1 := by
          convert Equiv.swap_apply_left kn kn1
        have hzero : subMat (k₀.val + 1) (Nat.succ_le_of_lt k₀.isLt) Xswap ⟨k₀.val, Nat.lt_succ_self _⟩ col = 0 := by
          simp only [subMat, Xswap, hσ, oneNM, kn1]; exact if_neg (by omega)
        simp [hzero]
      have hΔ_ne : ∀ j : Fin r, j ≠ k₀ →
          evalMat Xswap (prinMinor n m (j.val + 1) (Nat.succ_le_of_lt j.isLt)) ≠ 0 := by
        intro j hj; rw [eval_prinMinor]
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hj_lt | hj_gt
        · have hone : subMat (j.val + 1) (Nat.succ_le_of_lt j.isLt) Xswap = 1 := by
            ext a b
            have ha1 : (⟨a.val, lt_of_lt_of_le a.isLt (le_trans (Nat.succ_le_of_lt j.isLt) (min_le_left n m))⟩ : Fin n) ≠ kn :=
              Fin.ne_of_val_ne (by simp [kn]; omega)
            have ha2 : (⟨a.val, lt_of_lt_of_le a.isLt (le_trans (Nat.succ_le_of_lt j.isLt) (min_le_left n m))⟩ : Fin n) ≠ kn1 :=
              Fin.ne_of_val_ne (by simp [kn1]; omega)
            simp [subMat, Xswap, σ, Equiv.swap_apply_of_ne_of_ne ha1 ha2, oneNM, Matrix.one_apply, Fin.ext_iff]
          rw [hone, Matrix.det_one]; exact one_ne_zero
        · let σj : Equiv.Perm (Fin (j.val + 1)) := Equiv.swap ⟨k₀.val, by omega⟩ ⟨k₀.val + 1, by omega⟩
          have hperm : subMat (j.val + 1) (Nat.succ_le_of_lt j.isLt) Xswap =
              Matrix.submatrix (1 : Matrix (Fin (j.val + 1)) (Fin (j.val + 1)) ℂ) σj id := by
            ext a b
            have hval : (σ ⟨a.val, lt_of_lt_of_le a.isLt (le_trans (Nat.succ_le_of_lt j.isLt) (min_le_left n m))⟩).val = (σj a).val := by
              by_cases ha1 : a = ⟨k₀.val, by omega⟩
              · subst ha1; simp [σ, σj, kn, kn1]
              · by_cases ha2 : a = ⟨k₀.val + 1, by omega⟩
                · subst ha2; simp [σ, σj, kn, kn1]
                · have ha1' : (⟨a.val, lt_of_lt_of_le a.isLt (le_trans (Nat.succ_le_of_lt j.isLt) (min_le_left n m))⟩ : Fin n) ≠ kn :=
                    Fin.ne_of_val_ne (by simp [kn]; intro h; exact ha1 (Fin.ext h))
                  have ha2' : (⟨a.val, lt_of_lt_of_le a.isLt (le_trans (Nat.succ_le_of_lt j.isLt) (min_le_left n m))⟩ : Fin n) ≠ kn1 :=
                    Fin.ne_of_val_ne (by simp [kn1]; intro h; exact ha2 (Fin.ext h))
                  simp [σ, σj, Equiv.swap_apply_of_ne_of_ne ha1' ha2', Equiv.swap_apply_of_ne_of_ne ha1 ha2]
            simp [subMat, Xswap, oneNM, Matrix.one_apply, hval, Fin.ext_iff]
          rw [hperm, Matrix.det_permute σj 1, Matrix.det_one, mul_one,
            Equiv.Perm.sign_swap (Fin.ne_of_val_ne (by dsimp; omega))]; norm_num
      have hev := congr_arg (evalMat Xswap) hpoly_eq
      have hL0 : evalMat Xswap LHS = 0 := by
        dsimp only [LHS]; rw [map_mul, map_prod]
        rw [Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [map_pow, hΔ_k0, zero_pow (by dsimp [negExp]; omega)]), mul_zero]
      have hR_ne : evalMat Xswap RHS ≠ 0 := by
        dsimp only [RHS]; rw [evalMat_smul, map_prod]
        refine mul_ne_zero hc0 (Finset.prod_ne_zero_iff.mpr fun k _ => ?_)
        rw [map_pow]; by_cases hk : k = k₀
        · rw [hk]; have : posExp k₀ = 0 := by dsimp [posExp]; omega
          rw [this, pow_zero]; exact one_ne_zero
        · exact pow_ne_zero _ (hΔ_ne k hk)
      exact hR_ne (hL0 ▸ hev.symm)
    refine ⟨c, hc0, posExp, by
      have hneg_all : ∀ k, negExp k = 0 := fun k => by dsimp [negExp]; have := hb_nonneg k; omega
      simpa [LHS, RHS, hneg_all] using hpoly_eq⟩

private lemma isHighestWeight_mpr (n m : ℕ) (P : MvPolynomial (Fin n × Fin m) ℂ) :
    (∃ (c : ℂ) (_ : c ≠ 0) (a : Fin (min n m) → ℕ),
      P = c • ∏ k : Fin (min n m),
        (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ (a k)) →
      IsHighestWeightVector n m P := by
  rintro ⟨c, hc0, a, rfl⟩
  refine ⟨?_, ?_, ?_⟩
  · intro h0; have hev := congr_arg (evalMat (oneNM n m)) h0
    rw [evalMat_smul, map_prod] at hev
    simp only [map_pow, eval_oneNM_prinMinor, one_pow, Finset.prod_const_one, mul_one, map_zero] at hev
    exact hc0 hev
  · intro g h hg hh; rw [map_smul, map_prod]; congr 1
    exact Finset.prod_congr rfl fun k _ => by
      rw [map_pow, prinMinor_matAct_upper (Nat.succ_le_of_lt k.isLt) hg hh]
  · intro d₁ d₂
    refine ⟨∏ k : Fin (min n m),
      (∏ i : Fin (k.val + 1),
        (d₁ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans (Nat.succ_le_of_lt k.isLt) (min_le_left n m))⟩ : ℂ) *
        (d₂ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans (Nat.succ_le_of_lt k.isLt) (min_le_right n m))⟩ : ℂ)) ^ (a k), ?_⟩
    rw [map_smul, map_prod]
    have hterm : ∀ k : Fin (min n m),
        matAct n m (Matrix.diagonal fun i => (d₁ i : ℂ)) (Matrix.diagonal fun j => (d₂ j : ℂ))
          ((prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ a k) =
        MvPolynomial.C ((∏ i : Fin (k.val + 1),
          (d₁ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans (Nat.succ_le_of_lt k.isLt) (min_le_left n m))⟩ : ℂ) *
          (d₂ ⟨i.val, lt_of_lt_of_le i.isLt (le_trans (Nat.succ_le_of_lt k.isLt) (min_le_right n m))⟩ : ℂ)) ^ a k) *
          (prinMinor n m (k.val + 1) (Nat.succ_le_of_lt k.isLt)) ^ a k := fun k => by
      rw [map_pow, prinMinor_matAct_diag (Nat.succ_le_of_lt k.isLt), smul_pow, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    rw [Finset.prod_congr rfl fun k _ => hterm k, Finset.prod_mul_distrib, ← map_prod,
      ← MvPolynomial.algebraMap_eq, ← Algebra.smul_def, smul_comm]

theorem OMA.solution : type_of% @OMA.S_mo_377532.main :=
  fun n m P => ⟨isHighestWeight_mp n m P, isHighestWeight_mpr n m P⟩
