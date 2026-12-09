import OMAStatements.S_mo_122345

theorem OMA.krylov_cayley (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F) :
    ∃ c : Fin n → F, (A ^ n).mulVec v = ∑ i : Fin n, c i • (A ^ (i : ℕ)).mulVec v := by
  have key : ∀ (c : F) (M : Matrix (Fin n) (Fin n) F), (c • M).mulVec v = c • M.mulVec v := by
    intro c M
    first
    | exact Matrix.smul_mulVec_assoc c M v
    | exact Matrix.smul_mulVec c M v
    | (ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc])
  have h0 := Matrix.aeval_self_charpoly A
  rw [Polynomial.aeval_eq_sum_range, Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin, Finset.sum_range_succ] at h0
  have hn : A.charpoly.coeff n = 1 := by
    have := (Matrix.charpoly_monic A).coeff_natDegree
    rwa [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin] at this
  rw [hn, one_smul] at h0
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) F),
      (∑ i ∈ s, f i).mulVec v = ∑ i ∈ s, (f i).mulVec v := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  have h1 : (A ^ n).mulVec v = -∑ i ∈ Finset.range n, (A.charpoly.coeff i • (A ^ i)).mulVec v := by
    have h2 : A ^ n = -∑ i ∈ Finset.range n, A.charpoly.coeff i • A ^ i :=
      eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
    rw [h2, Matrix.neg_mulVec, hsum]
  refine ⟨fun i => -(A.charpoly.coeff i), ?_⟩
  have h3 : ∑ i : Fin n, (-(A.charpoly.coeff (i : ℕ))) • (A ^ (i : ℕ)).mulVec v
      = ∑ i ∈ Finset.range n, (-(A.charpoly.coeff i)) • (A ^ i).mulVec v :=
    Fin.sum_univ_eq_sum_range (fun i => (-(A.charpoly.coeff i)) • (A ^ i).mulVec v) n
  rw [h1]
  refine Eq.trans ?_ h3.symm
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  simp [neg_smul, key]

theorem OMA.krylov_span (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F)
    (hv : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤)
    (c : Fin n → F) (hc : (A ^ n).mulVec v = ∑ i : Fin n, c i • (A ^ (i : ℕ)).mulVec v) :
    Submodule.span F (Set.range fun j : Fin n => (A ^ (j : ℕ)).mulVec v) = ⊤ := by
  have hinv : ∀ w ∈ Submodule.span F (Set.range fun j : Fin n => (A ^ (j : ℕ)).mulVec v),
      A.mulVec w ∈ Submodule.span F (Set.range fun j : Fin n => (A ^ (j : ℕ)).mulVec v) := by
    intro w hw
    have hle : Submodule.span F (Set.range fun j : Fin n => (A ^ (j : ℕ)).mulVec v) ≤
        (Submodule.span F (Set.range fun j : Fin n => (A ^ (j : ℕ)).mulVec v)).comap (Matrix.mulVecLin A) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
      rw [Matrix.mulVec_mulVec, ← pow_succ']
      rcases Nat.lt_or_ge ((j : ℕ) + 1) n with h | h
      · exact Submodule.subset_span ⟨⟨(j : ℕ) + 1, h⟩, rfl⟩
      · have hjn : (j : ℕ) + 1 = n := by
          have := j.isLt
          omega
        rw [hjn, hc]
        exact Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    have h2 := hle hw
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h2
  have hall : ∀ k : ℕ, (A ^ k).mulVec v ∈ Submodule.span F (Set.range fun j : Fin n => (A ^ (j : ℕ)).mulVec v) := by
    intro k
    induction k with
    | zero =>
      rw [pow_zero, Matrix.one_mulVec]
      rcases Nat.eq_zero_or_pos n with h0 | h0
      · subst h0
        have hv0 : v = 0 := funext fun i => i.elim0
        rw [hv0]
        exact Submodule.zero_mem _
      · exact Submodule.subset_span ⟨⟨0, h0⟩, by simp⟩
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hinv _ ih
  apply eq_top_iff.mpr
  rw [← hv]
  exact Submodule.span_le.mpr (by rintro _ ⟨k, rfl⟩; exact hall k)

theorem OMA.krylov_unit (F : Type*) [Field F] (n : ℕ) (M : Matrix (Fin n) (Fin n) F)
    (h : Submodule.span F (Set.range fun j : Fin n => fun i : Fin n => M i j) = ⊤) :
    IsUnit M.det := by
  have hle : Submodule.span F (Set.range fun j : Fin n => fun i : Fin n => M i j) ≤
      LinearMap.range (Matrix.mulVecLin M) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    refine LinearMap.mem_range.mpr ⟨Pi.single j 1, ?_⟩
    ext i
    simp [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hr : LinearMap.range (Matrix.mulVecLin M) = ⊤ := by
    rw [eq_top_iff, ← h]
    exact hle
  have hsurj : Function.Surjective (Matrix.mulVecLin M) := by
    intro y
    have hy : y ∈ LinearMap.range (Matrix.mulVecLin M) := by
      rw [hr]
      exact Submodule.mem_top
    exact LinearMap.mem_range.mp hy
  have hinj : Function.Injective (Matrix.mulVecLin M) :=
    LinearMap.injective_iff_surjective.mpr hsurj
  have hdet : M.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hMv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    have heq : Matrix.mulVecLin M v = Matrix.mulVecLin M 0 := by
      simp [Matrix.mulVecLin_apply, hMv]
    exact hv (hinj heq)
  exact isUnit_iff_ne_zero.mpr hdet

theorem OMA.krylov_relation (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F) (c : Fin n → F)
    (hc : (A ^ n).mulVec v = ∑ i : Fin n, c i • (A ^ (i : ℕ)).mulVec v) :
    A * Matrix.of (fun i j : Fin n => (A ^ (j : ℕ)).mulVec v i) =
      Matrix.of (fun i j : Fin n => (A ^ (j : ℕ)).mulVec v i) *
        Matrix.of (fun i j : Fin n => (if j.val + 1 = i.val then 1 else 0) + (if j.val + 1 = n then c i else 0)) := by
  ext i j
  have hL : ∑ k : Fin n, A i k * (A ^ (j : ℕ)).mulVec v k = (A ^ ((j : ℕ) + 1)).mulVec v i := by
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    first
    | rfl
    | simp [Matrix.mulVec, dotProduct]
  have hc' : (A ^ n).mulVec v i = ∑ k : Fin n, c k * (A ^ (k : ℕ)).mulVec v i := by
    have := congrFun hc i
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
  have hR : ∀ k : Fin n, (A ^ (k : ℕ)).mulVec v i * ((if (j : ℕ) + 1 = (k : ℕ) then (1 : F) else 0) + (if (j : ℕ) + 1 = n then c k else 0))
      = (if (j : ℕ) + 1 = (k : ℕ) then (A ^ (k : ℕ)).mulVec v i else 0) + (if (j : ℕ) + 1 = n then c k * (A ^ (k : ℕ)).mulVec v i else 0) := by
    intro k
    split_ifs <;> ring
  simp only [Matrix.mul_apply, Matrix.of_apply]
  rw [hL]
  simp only [hR, Finset.sum_add_distrib]
  by_cases h : (j : ℕ) + 1 = n
  · have h1 : ∑ k : Fin n, (if (j : ℕ) + 1 = (k : ℕ) then (A ^ (k : ℕ)).mulVec v i else 0) = 0 :=
      Finset.sum_eq_zero (fun k _ => if_neg (by have := k.isLt; have := j.isLt; omega))
    have h2 : ∑ k : Fin n, (if (j : ℕ) + 1 = n then c k * (A ^ (k : ℕ)).mulVec v i else 0)
        = ∑ k : Fin n, c k * (A ^ (k : ℕ)).mulVec v i :=
      Finset.sum_congr rfl (fun k _ => if_pos h)
    rw [h1, h2, zero_add, ← hc', h]
  · have h2 : ∑ k : Fin n, (if (j : ℕ) + 1 = n then c k * (A ^ (k : ℕ)).mulVec v i else 0) = 0 :=
      Finset.sum_eq_zero (fun k _ => if_neg h)
    have hlt : (j : ℕ) + 1 < n := by
      have := j.isLt
      omega
    have h1 : ∑ k : Fin n, (if (j : ℕ) + 1 = (k : ℕ) then (A ^ (k : ℕ)).mulVec v i else 0)
        = (A ^ ((j : ℕ) + 1)).mulVec v i := by
      rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hlt⟩ : Fin n)]
      · simp
      · intro k _ hk
        rw [if_neg]
        intro heq
        apply hk
        exact Fin.ext heq.symm
      · intro h'
        exact absurd (Finset.mem_univ _) h'
    rw [h1, h2, add_zero]

theorem OMA.sym_krylov (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F)
    (hv : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤) :
    ∃ K C : Matrix (Fin n) (Fin n) F, IsUnit K.det ∧ A * K = K * C ∧
      ∃ c : Fin n → F, ∀ i j : Fin n, C i j = (if j.val + 1 = i.val then 1 else 0) + (if j.val + 1 = n then c i else 0) := by
  obtain ⟨c, hc⟩ := OMA.krylov_cayley F n A v
  have hs := OMA.krylov_span F n A v hv c hc
  refine ⟨Matrix.of (fun i j : Fin n => (A ^ (j : ℕ)).mulVec v i),
    Matrix.of (fun i j : Fin n => (if j.val + 1 = i.val then 1 else 0) + (if j.val + 1 = n then c i else 0)), ?_, ?_, c, ?_⟩
  · exact OMA.krylov_unit F n _ hs
  · exact OMA.krylov_relation F n A v c hc
  · intro i j
    rfl

theorem OMA.antidiag_unit (F : Type*) [Field F] (n : ℕ) (X : Matrix (Fin n) (Fin n) F)
    (h0 : ∀ i j : Fin n, i.val + j.val < n - 1 → X i j = 0)
    (h1 : ∀ i j : Fin n, i.val + j.val = n - 1 → X i j = 1) :
    IsUnit X.det := by
  have step : ∀ (v : Fin n → F), X.mulVec v = 0 → ∀ k : Fin n,
      (∀ j : Fin n, k < j → v j = 0) → v k = 0 := by
    intro v hv k hk
    have hi : n - 1 - k.val < n := by
      have := k.isLt
      omega
    have hrow : ∑ j : Fin n, X ⟨n - 1 - k.val, hi⟩ j * v j = 0 := by
      have := congrFun hv ⟨n - 1 - k.val, hi⟩
      first
      | exact this
      | simpa [Matrix.mulVec, dotProduct] using this
    rw [Finset.sum_eq_single k] at hrow
    · rw [h1 ⟨n - 1 - k.val, hi⟩ k (by
          have := k.isLt
          show n - 1 - k.val + k.val = n - 1
          omega)] at hrow
      simpa using hrow
    · intro b _ hb
      rcases lt_or_gt_of_ne hb with hlt | hgt
      · rw [h0 ⟨n - 1 - k.val, hi⟩ b (by
          have := k.isLt
          have hlt' : b.val < k.val := hlt
          show n - 1 - k.val + b.val < n - 1
          omega), zero_mul]
      · rw [hk b hgt, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ k) h
  have hmain : ∀ v : Fin n → F, X.mulVec v = 0 → v = 0 := by
    intro v hv
    have key : ∀ m : ℕ, ∀ k : Fin n, n - 1 - k.val < m → v k = 0 := by
      intro m
      induction m with
      | zero =>
        intro k hk
        omega
      | succ m ih =>
        intro k hk
        apply step v hv k
        intro j hj
        have hjk : k.val < j.val := hj
        exact ih j (by
          have := j.isLt
          omega)
    funext k
    exact key n k (by
      have := k.isLt
      omega)
  have hdet : X.det ≠ 0 := by
    intro hd
    obtain ⟨v, hv, hXv⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    exact hv (hmain v hXv)
  exact isUnit_iff_ne_zero.mpr hdet

def OMA.symWin (F : Type*) [Field F] (n : ℕ) (c : Fin n → F) : ℕ → Fin n → F
  | 0 => fun i => if i.val + 1 = n then 1 else 0
  | m + 1 => fun i => if h : i.val + 1 < n then OMA.symWin F n c m ⟨i.val + 1, h⟩ else ∑ k : Fin n, c k * OMA.symWin F n c m k

theorem OMA.symWin_succ_lt (F : Type*) [Field F] (n : ℕ) (c : Fin n → F) (m : ℕ) (i : Fin n) (h : i.val + 1 < n) :
    OMA.symWin F n c (m + 1) i = OMA.symWin F n c m ⟨i.val + 1, h⟩ := by
  simp [OMA.symWin, h]

theorem OMA.symWin_succ_last (F : Type*) [Field F] (n : ℕ) (c : Fin n → F) (m : ℕ) (i : Fin n) (h : i.val + 1 = n) :
    OMA.symWin F n c (m + 1) i = ∑ k : Fin n, c k * OMA.symWin F n c m k := by
  have hn : ¬ (i.val + 1 < n) := by omega
  simp [OMA.symWin, hn]

theorem OMA.symWin_shift (F : Type*) [Field F] (n : ℕ) (c : Fin n → F) (hn : 0 < n) :
    ∀ (i : ℕ) (hi : i < n) (m : ℕ), OMA.symWin F n c m ⟨i, hi⟩ = OMA.symWin F n c (m + i) ⟨0, hn⟩ := by
  intro i
  induction i with
  | zero => intro hi m; simp
  | succ i ih =>
    intro hi m
    have h1 : OMA.symWin F n c (m + 1) ⟨i, by omega⟩ = OMA.symWin F n c m ⟨i + 1, hi⟩ :=
      OMA.symWin_succ_lt F n c m ⟨i, by omega⟩ hi
    rw [← h1, ih (by omega) (m + 1), show m + 1 + i = m + (i + 1) by omega]

theorem OMA.sym_hankel_seq (F : Type*) [Field F] (n : ℕ) (C : Matrix (Fin n) (Fin n) F) (c : Fin n → F)
    (hC : ∀ i j : Fin n, C i j = (if j.val + 1 = i.val then 1 else 0) + (if j.val + 1 = n then c i else 0)) :
    ∃ s : ℕ → F, (∀ m : ℕ, s (m + n) = ∑ k : Fin n, c k * s (m + k)) ∧ (∀ k : ℕ, k + 1 < n → s k = 0) ∧ (∀ k : ℕ, k + 1 = n → s k = 1) := by
  rcases Nat.eq_zero_or_pos n with hn0 | hn
  · subst hn0
    refine ⟨fun _ => 0, ?_, ?_, ?_⟩
    · intro m
      simp
    · intro k hk
      exact absurd hk (Nat.not_lt_zero _)
    · intro k hk
      exact absurd hk (by omega)
  · refine ⟨fun k => OMA.symWin F n c k ⟨0, hn⟩, ?_, ?_, ?_⟩
    · intro m
      show OMA.symWin F n c (m + n) ⟨0, hn⟩ = ∑ k : Fin n, c k * OMA.symWin F n c (m + (k : ℕ)) ⟨0, hn⟩
      have hA : OMA.symWin F n c (m + n) ⟨0, hn⟩ = OMA.symWin F n c (m + 1) ⟨n - 1, by omega⟩ := by
        rw [OMA.symWin_shift F n c hn (n - 1) (by omega) (m + 1), show m + 1 + (n - 1) = m + n by omega]
      rw [hA, OMA.symWin_succ_last F n c m ⟨n - 1, by omega⟩ (by show n - 1 + 1 = n; omega)]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      congr 1
      exact OMA.symWin_shift F n c hn k.val k.isLt m
    · intro k hk
      show OMA.symWin F n c k ⟨0, hn⟩ = 0
      have h := OMA.symWin_shift F n c hn k (by omega) 0
      rw [Nat.zero_add] at h
      have h0 : OMA.symWin F n c 0 ⟨k, by omega⟩ = if k + 1 = n then 1 else 0 := by
        first
        | rfl
        | simp [OMA.symWin]
      have hne : ¬ (k + 1 = n) := by omega
      rw [← h, h0, if_neg hne]
    · intro k hk
      show OMA.symWin F n c k ⟨0, hn⟩ = 1
      have h := OMA.symWin_shift F n c hn k (by omega) 0
      rw [Nat.zero_add] at h
      have h0 : OMA.symWin F n c 0 ⟨k, by omega⟩ = if k + 1 = n then 1 else 0 := by
        first
        | rfl
        | simp [OMA.symWin]
      have heq : k + 1 = n := hk
      rw [← h, h0, if_pos heq]

theorem OMA.sym_hankel_comm (F : Type*) [Field F] (n : ℕ) (C : Matrix (Fin n) (Fin n) F) (c : Fin n → F)
    (hC : ∀ i j : Fin n, C i j = (if j.val + 1 = i.val then 1 else 0) + (if j.val + 1 = n then c i else 0))
    (s : ℕ → F) (hs : ∀ m : ℕ, s (m + n) = ∑ k : Fin n, c k * s (m + k)) :
    Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) * C = Matrix.transpose C * Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) := by
  ext i j
  have hL : (Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) * C) i j = s ((i : ℕ) + (j : ℕ) + 1) := by
    rw [Matrix.mul_apply]
    by_cases h : (j : ℕ) + 1 = n
    · have hterm : ∀ k : Fin n, Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) i k * C k j
          = c k * s ((i : ℕ) + (k : ℕ)) := by
        intro k
        have hne : ¬ ((j : ℕ) + 1 = (k : ℕ)) := by
          have := k.isLt
          omega
        rw [hC k j, if_neg hne, if_pos h, zero_add]
        simp only [Matrix.of_apply]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      have hn : (i : ℕ) + (j : ℕ) + 1 = (i : ℕ) + n := by omega
      rw [hn, hs (i : ℕ)]
    · have hterm : ∀ k : Fin n, Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) i k * C k j
          = if (j : ℕ) + 1 = (k : ℕ) then s ((i : ℕ) + (k : ℕ)) else 0 := by
        intro k
        rw [hC k j, if_neg h, add_zero]
        simp only [Matrix.of_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      have hlt : (j : ℕ) + 1 < n := by omega
      rw [Finset.sum_eq_single (⟨(j : ℕ) + 1, hlt⟩ : Fin n)]
      · simp [add_assoc]
      · intro k _ hk
        rw [if_neg]
        intro heq
        apply hk
        exact Fin.ext heq.symm
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  have hR : (Matrix.transpose C * Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ)))) i j = s ((i : ℕ) + (j : ℕ) + 1) := by
    rw [Matrix.mul_apply]
    by_cases h : (i : ℕ) + 1 = n
    · have hterm : ∀ k : Fin n, Matrix.transpose C i k * Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) k j
          = c k * s ((j : ℕ) + (k : ℕ)) := by
        intro k
        have hne : ¬ ((i : ℕ) + 1 = (k : ℕ)) := by
          have := k.isLt
          omega
        rw [Matrix.transpose_apply, hC k i, if_neg hne, if_pos h, zero_add]
        simp only [Matrix.of_apply]
        ring
      rw [Finset.sum_congr rfl (fun k _ => hterm k), ← hs (j : ℕ)]
      rw [show (i : ℕ) + (j : ℕ) + 1 = (j : ℕ) + n by omega]
    · have hterm : ∀ k : Fin n, Matrix.transpose C i k * Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) k j
          = if (i : ℕ) + 1 = (k : ℕ) then s ((k : ℕ) + (j : ℕ)) else 0 := by
        intro k
        rw [Matrix.transpose_apply, hC k i, if_neg h, add_zero]
        simp only [Matrix.of_apply]
        split_ifs <;> simp
      rw [Finset.sum_congr rfl (fun k _ => hterm k)]
      have hlt : (i : ℕ) + 1 < n := by omega
      rw [Finset.sum_eq_single (⟨(i : ℕ) + 1, hlt⟩ : Fin n)]
      · have e : (i : ℕ) + 1 + (j : ℕ) = (i : ℕ) + (j : ℕ) + 1 := by omega
        simp [e]
      · intro k _ hk
        rw [if_neg]
        intro heq
        apply hk
        exact Fin.ext heq.symm
      · intro h'
        exact absurd (Finset.mem_univ _) h'
  rw [hL, hR]

theorem OMA.sym_hankel_unit (F : Type*) [Field F] (n : ℕ) (c : Fin n → F) (s : ℕ → F)
    (hs : ∀ m : ℕ, s (m + n) = ∑ k : Fin n, c k * s (m + k))
    (h0 : ∀ k : ℕ, k + 1 < n → s k = 0) (h1 : ∀ k : ℕ, k + 1 = n → s k = 1) :
    IsUnit (Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ)))).det := by
  refine OMA.antidiag_unit F n _ ?_ ?_
  · intro i j hij
    simp only [Matrix.of_apply]
    exact h0 ((i : ℕ) + (j : ℕ)) (by omega)
  · intro i j hij
    simp only [Matrix.of_apply]
    have hi := i.isLt
    exact h1 ((i : ℕ) + (j : ℕ)) (by omega)

theorem OMA.sym_companion (F : Type*) [Field F] (n : ℕ) (C : Matrix (Fin n) (Fin n) F) (c : Fin n → F)
    (hC : ∀ i j : Fin n, C i j = (if j.val + 1 = i.val then 1 else 0) + (if j.val + 1 = n then c i else 0)) :
    ∃ X : Matrix (Fin n) (Fin n) F, Matrix.transpose X = X ∧ IsUnit X.det ∧ C * X = X * Matrix.transpose C := by
  obtain ⟨s, hs, h0, h1⟩ := OMA.sym_hankel_seq F n C c hC
  obtain ⟨G, hG⟩ : ∃ G : Matrix (Fin n) (Fin n) F, G = Matrix.of (fun i j : Fin n => s ((i : ℕ) + (j : ℕ))) := ⟨_, rfl⟩
  have hGs : Matrix.transpose G = G := by
    rw [hG]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.of_apply]
    rw [Nat.add_comm]
  have hGu : IsUnit G.det := by
    rw [hG]
    exact OMA.sym_hankel_unit F n c s hs h0 h1
  have hcomm : G * C = Matrix.transpose C * G := by
    rw [hG]
    exact OMA.sym_hankel_comm F n C c hC s hs
  have hGinv : G⁻¹ * G = 1 := Matrix.nonsing_inv_mul G hGu
  have hGG : G * G⁻¹ = 1 := Matrix.mul_nonsing_inv G hGu
  refine ⟨G⁻¹, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_nonsing_inv, hGs]
  · first
    | exact Matrix.isUnit_nonsing_inv_det G hGu
    | (rw [Matrix.det_nonsing_inv]; exact hGu.ringInverse)
  · calc C * G⁻¹ = (G⁻¹ * G) * C * G⁻¹ := by rw [hGinv, one_mul]
      _ = G⁻¹ * (G * C) * G⁻¹ := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * (Matrix.transpose C * G) * G⁻¹ := by rw [hcomm]
      _ = G⁻¹ * Matrix.transpose C * (G * G⁻¹) := by simp only [Matrix.mul_assoc]
      _ = G⁻¹ * Matrix.transpose C := by rw [hGG, Matrix.mul_one]

theorem OMA.sym_cyclic (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F)
    (hv : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤) :
    ∃ P : Matrix (Fin n) (Fin n) F, Matrix.transpose P = P ∧ IsUnit P.det ∧ A * P = P * Matrix.transpose A := by
  obtain ⟨K, C, hK, hAK, c, hC⟩ := OMA.sym_krylov F n A v hv
  obtain ⟨X, hXs, hXu, hCX⟩ := OMA.sym_companion F n C c hC
  have hKt : IsUnit (Matrix.transpose K).det := by
    rw [Matrix.det_transpose]
    exact hK
  have hT : Matrix.transpose K * Matrix.transpose A = Matrix.transpose C * Matrix.transpose K := by
    rw [← Matrix.transpose_mul, ← Matrix.transpose_mul, hAK]
  refine ⟨K * X * Matrix.transpose K, ?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hXs, Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul]
    exact (hK.mul hXu).mul hKt
  · calc A * (K * X * Matrix.transpose K) = (A * K) * X * Matrix.transpose K := by simp only [Matrix.mul_assoc]
      _ = K * (C * X) * Matrix.transpose K := by rw [hAK]; simp only [Matrix.mul_assoc]
      _ = K * (X * Matrix.transpose C) * Matrix.transpose K := by rw [hCX]
      _ = K * X * (Matrix.transpose C * Matrix.transpose K) := by simp only [Matrix.mul_assoc]
      _ = K * X * (Matrix.transpose K * Matrix.transpose A) := by rw [hT]
      _ = K * X * Matrix.transpose K * Matrix.transpose A := by simp only [Matrix.mul_assoc]

theorem OMA.sym_compl_maxvec (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (hc : ¬ ∃ v : Fin n → F, Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤) :
    ∃ v : Fin n → F, v ≠ 0 ∧ ∀ w : Fin n → F,
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) := by
  have hne : (Set.range fun w : Fin n → F =>
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w))).Nonempty :=
    Set.range_nonempty _
  have hbdd : BddAbove (Set.range fun w : Fin n → F =>
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w))) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨w, rfl⟩
    have h1 := Submodule.finrank_le (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w))
    exact le_trans h1 (by simp)
  obtain ⟨v, hv⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ w : Fin n → F,
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) := by
    intro w
    have h : Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        sSup (Set.range fun w' : Fin n → F =>
          Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w'))) :=
      le_csSup hbdd ⟨w, rfl⟩
    have hv' : Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) =
        sSup (Set.range fun w' : Fin n → F =>
          Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w'))) := hv
    rw [hv']
    exact h
  refine ⟨v, ?_, hmax⟩
  intro hv0
  subst hv0
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    apply hc
    refine ⟨0, ?_⟩
    rw [eq_top_iff]
    intro x _
    rw [Subsingleton.elim x 0]
    exact Submodule.zero_mem _
  · obtain ⟨w, hw0⟩ : ∃ w : Fin n → F, w ≠ 0 :=
      ⟨(Pi.single ⟨0, hn⟩ (1 : F) : Fin n → F), fun h => by
        have h2 := congrFun h ⟨0, hn⟩
        simp at h2⟩
    have hmem : w ∈ Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w) :=
      Submodule.subset_span ⟨0, by simp⟩
    have hle := hmax w
    have hzero : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec (0 : Fin n → F)) = ⊥ := by
      simp
    rw [hzero, finrank_bot] at hle
    have hpos : 0 < Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) := by
      first
      | exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨w, hmem⟩, fun h => hw0 (congrArg Subtype.val h)⟩
      | exact Nat.pos_of_ne_zero (fun h => hw0 (by
          have h2 := Submodule.finrank_eq_zero.mp h
          rw [h2] at hmem
          exact (Submodule.mem_bot F).mp hmem))
    exact absurd hle (not_le.mpr hpos)

theorem OMA.maxcomp_minpoly_le (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (w : Fin n → F) :
    Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤ (minpoly F A).natDegree := by
  have hmon : (minpoly F A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) A)
  have h0 := minpoly.aeval F A
  have hrel : A ^ (minpoly F A).natDegree = -∑ i ∈ Finset.range (minpoly F A).natDegree, (minpoly F A).coeff i • A ^ i := by
    have h := h0
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul] at h
    exact eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h)
  have hsmul : ∀ (c : F) (M : Matrix (Fin n) (Fin n) F), (c • M).mulVec w = c • M.mulVec w := by
    intro c M
    first
    | exact Matrix.smul_mulVec_assoc c M w
    | exact Matrix.smul_mulVec c M w
    | (ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc])
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) F),
      (∑ i ∈ s, f i).mulVec w = ∑ i ∈ s, (f i).mulVec w := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  have hvec : ∀ j : ℕ, (A ^ (j + (minpoly F A).natDegree)).mulVec w =
      -∑ i ∈ Finset.range (minpoly F A).natDegree, (minpoly F A).coeff i • (A ^ (j + i)).mulVec w := by
    intro j
    have e1 : A ^ (j + (minpoly F A).natDegree) = -∑ i ∈ Finset.range (minpoly F A).natDegree, (minpoly F A).coeff i • A ^ (j + i) := by
      rw [pow_add A j (minpoly F A).natDegree, hrel, mul_neg, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [Matrix.mul_smul, pow_add]
    rw [e1, Matrix.neg_mulVec, hsum]
    simp only [hsmul]
  have hmem : ∀ k : ℕ, (A ^ k).mulVec w ∈ Submodule.span F (Set.range fun i : Fin (minpoly F A).natDegree => (A ^ (i : ℕ)).mulVec w) := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      rcases Nat.lt_or_ge k (minpoly F A).natDegree with hk | hk
      · exact Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + (minpoly F A).natDegree := ⟨k - (minpoly F A).natDegree, by omega⟩
        rw [hvec j]
        refine Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (ih (j + i) (by have := Finset.mem_range.mp hi; omega))))
  have hsub : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w) ≤ Submodule.span F (Set.range fun i : Fin (minpoly F A).natDegree => (A ^ (i : ℕ)).mulVec w) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hmem k
  refine le_trans (Submodule.finrank_mono hsub) (le_trans (finrank_range_le_card _) ?_)
  simp

theorem OMA.maxcomp_ann_exists (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → F) :
    ∃ p : Polynomial F, p ≠ 0 ∧ ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ p ∣ r := by
  let I : Ideal (Polynomial F) :=
    { carrier := {r | (Polynomial.aeval A r).mulVec u = 0}
      add_mem' := by
        intro a b ha hb
        have ha' : (Polynomial.aeval A a).mulVec u = 0 := ha
        have hb' : (Polynomial.aeval A b).mulVec u = 0 := hb
        show (Polynomial.aeval A (a + b)).mulVec u = 0
        rw [map_add, Matrix.add_mulVec, ha', hb', add_zero]
      zero_mem' := by
        show (Polynomial.aeval A (0 : Polynomial F)).mulVec u = 0
        simp
      smul_mem' := by
        intro c r hr
        have hr' : (Polynomial.aeval A r).mulVec u = 0 := hr
        show (Polynomial.aeval A (c • r)).mulVec u = 0
        rw [smul_eq_mul, map_mul, ← Matrix.mulVec_mulVec, hr', Matrix.mulVec_zero] }
  have hmem : ∀ r : Polynomial F, r ∈ I ↔ (Polynomial.aeval A r).mulVec u = 0 := fun r => Iff.rfl
  obtain ⟨p, hspan⟩ : ∃ p : Polynomial F, Ideal.span {p} = I := by
    first
    | exact ⟨Submodule.IsPrincipal.generator I, Submodule.IsPrincipal.span_singleton_generator I⟩
    | exact ⟨Submodule.IsPrincipal.generator I, Ideal.span_singleton_generator I⟩
    | exact ⟨I.generator, I.span_singleton_generator⟩
  have key : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ p ∣ r := by
    intro r
    rw [← Ideal.mem_span_singleton, hspan]
    exact (hmem r).symm
  have hcp : (Polynomial.aeval A A.charpoly).mulVec u = 0 := by
    rw [Matrix.aeval_self_charpoly]
    simp
  refine ⟨p, ?_, key⟩
  intro hp0
  have hd : p ∣ A.charpoly := (key A.charpoly).mp hcp
  rw [hp0, zero_dvd_iff] at hd
  exact (Matrix.charpoly_monic A).ne_zero hd

theorem OMA.maxcomp_ann_indep (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → F)
    (p : Polynomial F) (hp : p ≠ 0)
    (hpu : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ p ∣ r) :
    LinearIndependent F (fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hmv : ∀ (s : Finset (Fin p.natDegree)) (f : Fin p.natDegree → Matrix (Fin n) (Fin n) F),
      (∑ i ∈ s, f i).mulVec u = ∑ i ∈ s, (f i).mulVec u := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  have hterm : ∀ i : Fin p.natDegree,
      Polynomial.aeval A (Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)) = g i • A ^ (i : ℕ) := by
    intro i
    rw [map_mul, Polynomial.aeval_C, Polynomial.aeval_X_pow, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
  have hsmul : ∀ (c : F) (i : Fin p.natDegree), (c • A ^ (i : ℕ)).mulVec u = c • (A ^ (i : ℕ)).mulVec u := by
    intro c i
    first
    | exact Matrix.smul_mulVec_assoc c (A ^ (i : ℕ)) u
    | exact Matrix.smul_mulVec c (A ^ (i : ℕ)) u
    | (ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc])
  have hdvd : p ∣ (∑ i : Fin p.natDegree, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)) := by
    apply (hpu _).mp
    rw [map_sum, hmv]
    simp only [hterm, hsmul]
    first | exact hg | simpa using hg
  have hdeg : (∑ i : Fin p.natDegree, Polynomial.C (g i) * Polynomial.X ^ (i : ℕ)).degree < p.degree := by
    rw [Polynomial.degree_eq_natDegree hp]
    exact Polynomial.degree_sum_fin_lt g
  have hq0 := Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg
  intro i
  have hc := congrArg (fun r => Polynomial.coeff r (i : ℕ)) hq0
  simp only [Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_zero] at hc
  simpa [Fin.val_inj] using hc

theorem OMA.maxcomp_ann_span (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → F)
    (p : Polynomial F) (hp : p ≠ 0)
    (hpu : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ p ∣ r) :
    ∀ k : ℕ, (A ^ k).mulVec u ∈ Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) := by
  have hsum : ∀ (s : Finset ℕ) (f : ℕ → Matrix (Fin n) (Fin n) F),
      (∑ i ∈ s, f i).mulVec u = ∑ i ∈ s, (f i).mulVec u := by
    intro s f
    refine Finset.induction_on s ?_ ?_
    · simp
    · intro a s ha ih
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]
  have hmv : ∀ (c : F) (M : Matrix (Fin n) (Fin n) F), (c • M).mulVec u = c • M.mulVec u := by
    intro c M
    first
    | exact Matrix.smul_mulVec_assoc c M u
    | exact Matrix.smul_mulVec c M u
    | (ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc])
  have h0 : (Polynomial.aeval A p).mulVec u = 0 := (hpu p).mpr (dvd_refl p)
  have hexp : Polynomial.aeval A p = ∑ i ∈ Finset.range p.natDegree, p.coeff i • A ^ i + p.coeff p.natDegree • A ^ p.natDegree := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ]
  rw [hexp, Matrix.add_mulVec, hsum] at h0
  simp only [hmv] at h0
  have hlead : p.coeff p.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hp
  have hneg : p.coeff p.natDegree • (A ^ p.natDegree).mulVec u = -∑ i ∈ Finset.range p.natDegree, p.coeff i • (A ^ i).mulVec u :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
  have hmemd : (A ^ p.natDegree).mulVec u ∈ Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) := by
    have hw : p.coeff p.natDegree • (A ^ p.natDegree).mulVec u ∈ Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) := by
      rw [hneg]
      exact Submodule.neg_mem _ (Submodule.sum_mem _ (fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨i, Finset.mem_range.mp hi⟩, rfl⟩)))
    have hvu : (A ^ p.natDegree).mulVec u = (p.coeff p.natDegree)⁻¹ • (p.coeff p.natDegree • (A ^ p.natDegree).mulVec u) := by
      rw [smul_smul, inv_mul_cancel₀ hlead, one_smul]
    rw [hvu]
    exact Submodule.smul_mem _ _ hw
  have hle : Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) ≤
      (Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u)).comap (Matrix.mulVecLin A) := by
    rw [Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    rcases Nat.lt_or_ge ((i : ℕ) + 1) p.natDegree with h | h
    · exact Submodule.subset_span ⟨⟨(i : ℕ) + 1, h⟩, rfl⟩
    · have hjn : (i : ℕ) + 1 = p.natDegree := by
        have := i.isLt
        omega
      rw [hjn]
      exact hmemd
  have hA : ∀ x ∈ Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u),
      A.mulVec x ∈ Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) := by
    intro x hx
    have h2 := hle hx
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h2
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_trichotomy k p.natDegree with h | h | h
    · exact Submodule.subset_span ⟨⟨k, h⟩, rfl⟩
    · rw [h]
      exact hmemd
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [pow_succ', ← Matrix.mulVec_mulVec]
      exact hA _ (ih m (by omega))

theorem OMA.maxcomp_ann_dim (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (u : Fin n → F)
    (p : Polynomial F) (hp : p ≠ 0)
    (hpu : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ p ∣ r) :
    Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec u)) = p.natDegree := by
  have hind := OMA.maxcomp_ann_indep F n A u p hp hpu
  have hspan := OMA.maxcomp_ann_span F n A u p hp hpu
  have heq : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec u) =
      Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec u) := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hspan k
    · apply Submodule.span_mono
      rintro _ ⟨i, rfl⟩
      exact ⟨(i : ℕ), rfl⟩
  rw [heq, finrank_span_eq_card hind, Fintype.card_fin]

theorem OMA.maxcomp_pow_split (F : Type*) [Field F] (u : Polynomial F) (hu : Irreducible u) :
    ∀ (N : ℕ) (p : Polynomial F), p.natDegree = N → p ≠ 0 → ∃ a : ℕ, ∃ e : Polynomial F, p = u ^ a * e ∧ ¬ u ∣ e := by
  have hu0 : u ≠ 0 := hu.ne_zero
  have hdu : 0 < u.natDegree :=
    Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hu)
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p hpN hp0
    by_cases hd : u ∣ p
    · obtain ⟨s, hs⟩ := hd
      have hs0 : s ≠ 0 := by
        rintro rfl
        apply hp0
        rw [hs, mul_zero]
      have hsdeg : s.natDegree < N := by
        rw [← hpN, hs, Polynomial.natDegree_mul hu0 hs0]
        omega
      obtain ⟨a, e, hse, hue⟩ := ih s.natDegree hsdeg s rfl hs0
      refine ⟨a + 1, e, ?_, hue⟩
      rw [hs, hse]
      ring
    · exact ⟨0, p, by simp, hd⟩

theorem OMA.maxcomp_factor_aux (F : Type*) [Field F] :
    ∀ (N : ℕ) (p q : Polynomial F), q.natDegree = N → p ≠ 0 → q ≠ 0 → ¬ q ∣ p →
    ∃ d1 d2 e1 e2 : Polynomial F, p = d1 * e1 ∧ q = d2 * e2 ∧ IsCoprime d1 d2 ∧
      p.natDegree < (d1 * d2).natDegree := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro p q hqN hp hq hnd
    have hqu : ¬ IsUnit q := fun hunit =>
      hnd (dvd_trans (isUnit_iff_dvd_one.mp hunit) (one_dvd p))
    obtain ⟨u, hu, huq⟩ : ∃ u : Polynomial F, Irreducible u ∧ u ∣ q := by
      first
      | exact WfDvdMonoid.exists_irreducible_factor hqu hq
      | exact UniqueFactorizationMonoid.exists_irreducible_factor hqu hq
    have hu0 : u ≠ 0 := hu.ne_zero
    have hdu : 0 < u.natDegree :=
      Polynomial.natDegree_pos_iff_degree_pos.mpr (Polynomial.degree_pos_of_irreducible hu)
    obtain ⟨q1, hq1⟩ := huq
    have hq10 : q1 ≠ 0 := by
      rintro rfl
      apply hq
      rw [hq1, mul_zero]
    obtain ⟨c, f, hq1f, huf⟩ := OMA.maxcomp_pow_split F u hu q1.natDegree q1 rfl hq10
    have hqf : q = u ^ (c + 1) * f := by
      rw [hq1, hq1f]
      ring
    have hf0 : f ≠ 0 := by
      rintro rfl
      apply hq
      rw [hqf, mul_zero]
    obtain ⟨a, e, hpe, hue⟩ := OMA.maxcomp_pow_split F u hu p.natDegree p rfl hp
    have he0 : e ≠ 0 := by
      rintro rfl
      apply hp
      rw [hpe, mul_zero]
    by_cases hac : a < c + 1
    · have hlt : a * u.natDegree < (c + 1) * u.natDegree :=
        Nat.mul_lt_mul_of_pos_right hac hdu
      refine ⟨e, u ^ (c + 1), u ^ a, f, ?_, hqf, ?_, ?_⟩
      · rw [hpe]
        ring
      · have h := hu.coprime_iff_not_dvd.mpr hue
        exact (h.symm).pow_right
      · rw [hpe, Polynomial.natDegree_mul (pow_ne_zero _ hu0) he0,
          Polynomial.natDegree_mul he0 (pow_ne_zero _ hu0), Polynomial.natDegree_pow,
          Polynomial.natDegree_pow]
        omega
    · push_neg at hac
      have hfe : ¬ f ∣ e := by
        rintro ⟨s, hs⟩
        apply hnd
        rw [hqf, hpe, hs]
        exact mul_dvd_mul (pow_dvd_pow u hac) (dvd_mul_right f s)
      have hfdeg : f.natDegree < N := by
        rw [← hqN, hqf, Polynomial.natDegree_mul (pow_ne_zero _ hu0) hf0,
          Polynomial.natDegree_pow]
        have : 0 < (c + 1) * u.natDegree := Nat.mul_pos (by omega) hdu
        omega
      obtain ⟨d1', d2', e1', e2', he, hf, hcop, hdeg⟩ :=
        ih f.natDegree hfdeg e f rfl he0 hf0 hfe
      have hd1' : d1' ≠ 0 := by
        rintro rfl
        apply he0
        rw [he, zero_mul]
      have hd2' : d2' ≠ 0 := by
        rintro rfl
        apply hf0
        rw [hf, zero_mul]
      have hud2 : ¬ u ∣ d2' := fun h => huf (dvd_trans h ⟨e2', hf⟩)
      have hcop2 : IsCoprime (u ^ a) d2' :=
        (hu.coprime_iff_not_dvd.mpr hud2).pow_left
      have h1 : (u ^ a * e).natDegree = a * u.natDegree + e.natDegree := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ hu0) he0, Polynomial.natDegree_pow]
      have h2 : (d1' * u ^ a * d2').natDegree = (d1' * d2').natDegree + a * u.natDegree := by
        rw [show d1' * u ^ a * d2' = (d1' * d2') * u ^ a by ring,
          Polynomial.natDegree_mul (mul_ne_zero hd1' hd2') (pow_ne_zero _ hu0),
          Polynomial.natDegree_pow]
      refine ⟨d1' * u ^ a, d2', e1', e2' * u ^ (c + 1), ?_, ?_, ?_, ?_⟩
      · rw [hpe, he]
        ring
      · rw [hqf, hf]
        ring
      · exact IsCoprime.mul_left hcop hcop2
      · rw [hpe, h1, h2]
        have := hdeg
        omega

theorem OMA.maxcomp_factor_split (F : Type*) [Field F] (p q : Polynomial F) (hp : p ≠ 0) (hq : q ≠ 0) (hnd : ¬ q ∣ p) :
    ∃ d1 d2 e1 e2 : Polynomial F, p = d1 * e1 ∧ q = d2 * e2 ∧ IsCoprime d1 d2 ∧ p.natDegree < (d1 * d2).natDegree :=
  OMA.maxcomp_factor_aux F q.natDegree p q rfl hp hq hnd

theorem OMA.maxcomp_cofactor_vec (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (p d e : Polynomial F) (hp : p ≠ 0)
    (hpv : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec v = 0 ↔ p ∣ r) (hpe : p = d * e) :
    ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec ((Polynomial.aeval A e).mulVec v) = 0 ↔ d ∣ r := by
  intro r
  have he : e ≠ 0 := by
    rintro rfl
    exact hp (by rw [hpe, mul_zero])
  have hmul : Polynomial.aeval A (r * e) = Polynomial.aeval A r * Polynomial.aeval A e :=
    map_mul _ r e
  rw [Matrix.mulVec_mulVec, ← hmul, hpv (r * e), hpe]
  first
  | exact mul_dvd_mul_iff_right he
  | simp [he]

theorem OMA.maxcomp_coprime_sum (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (u1 u2 : Fin n → F) (a b : Polynomial F) (hab : IsCoprime a b)
    (h1 : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u1 = 0 ↔ a ∣ r)
    (h2 : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u2 = 0 ↔ b ∣ r) :
    ∃ u : Fin n → F, ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ a * b ∣ r := by
  refine ⟨u1 + u2, ?_⟩
  intro r
  have hb2 : ∀ s : Polynomial F, (Polynomial.aeval A (s * b)).mulVec u2 = 0 := by
    intro s
    rw [map_mul, ← Matrix.mulVec_mulVec, (h2 b).mpr dvd_rfl, Matrix.mulVec_zero]
  have ha1 : ∀ s : Polynomial F, (Polynomial.aeval A (s * a)).mulVec u1 = 0 := by
    intro s
    rw [map_mul, ← Matrix.mulVec_mulVec, (h1 a).mpr dvd_rfl, Matrix.mulVec_zero]
  constructor
  · intro hr
    obtain ⟨x, y, hxy⟩ := id hab
    have e1 : (Polynomial.aeval A (r * b)).mulVec u1 = 0 := by
      have hsum : (Polynomial.aeval A (r * b)).mulVec (u1 + u2) = 0 := by
        rw [mul_comm r b, map_mul, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, hb2 r, add_zero] at hsum
      exact hsum
    have e2 : (Polynomial.aeval A (r * a)).mulVec u2 = 0 := by
      have hsum : (Polynomial.aeval A (r * a)).mulVec (u1 + u2) = 0 := by
        rw [mul_comm r a, map_mul, ← Matrix.mulVec_mulVec, hr, Matrix.mulVec_zero]
      rw [Matrix.mulVec_add, ha1 r, zero_add] at hsum
      exact hsum
    have ha_rb : a ∣ r * b := (h1 (r * b)).mp e1
    have hb_ra : b ∣ r * a := (h2 (r * a)).mp e2
    have hra : a ∣ r := by
      have hr_eq : r = a * (r * x) + (r * b) * y := by
        linear_combination (-r) * hxy
      have hd : a ∣ a * (r * x) + (r * b) * y :=
        dvd_add (dvd_mul_right a _) (ha_rb.mul_right y)
      rwa [← hr_eq] at hd
    have hrb : b ∣ r := by
      have hr_eq2 : r = (r * a) * x + b * (r * y) := by
        linear_combination (-r) * hxy
      have hd2 : b ∣ (r * a) * x + b * (r * y) :=
        dvd_add (hb_ra.mul_right x) (dvd_mul_right b _)
      rwa [← hr_eq2] at hd2
    exact IsCoprime.mul_dvd hab hra hrb
  · rintro ⟨s, rfl⟩
    have d1 : a ∣ a * b * s := Dvd.intro (b * s) (by ring)
    have d2 : b ∣ a * b * s := Dvd.intro (a * s) (by ring)
    rw [Matrix.mulVec_add, (h1 (a * b * s)).mpr d1, (h2 (a * b * s)).mpr d2, add_zero]

theorem OMA.maxcomp_lcm_vec (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v w : Fin n → F)
    (p q : Polynomial F) (hp : p ≠ 0) (hq : q ≠ 0)
    (hpv : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec v = 0 ↔ p ∣ r)
    (hqw : ∀ r : Polynomial F, (Polynomial.aeval A r).mulVec w = 0 ↔ q ∣ r) (hnd : ¬ q ∣ p) :
    ∃ u : Fin n → F, ∃ L : Polynomial F, L ≠ 0 ∧
      (∀ r : Polynomial F, (Polynomial.aeval A r).mulVec u = 0 ↔ L ∣ r) ∧ p.natDegree < L.natDegree := by
  obtain ⟨d1, d2, e1, e2, hpe, hqe, hcop, hdeg⟩ := OMA.maxcomp_factor_split F p q hp hq hnd
  have hd1 : d1 ≠ 0 := by
    rintro rfl
    exact hp (by rw [hpe, zero_mul])
  have hd2 : d2 ≠ 0 := by
    rintro rfl
    exact hq (by rw [hqe, zero_mul])
  have hu1 := OMA.maxcomp_cofactor_vec F n A v p d1 e1 hp hpv hpe
  have hu2 := OMA.maxcomp_cofactor_vec F n A w q d2 e2 hq hqw hqe
  obtain ⟨u, hu⟩ := OMA.maxcomp_coprime_sum F n A ((Polynomial.aeval A e1).mulVec v) ((Polynomial.aeval A e2).mulVec w) d1 d2 hcop hu1 hu2
  exact ⟨u, d1 * d2, mul_ne_zero hd1 hd2, hu, hdeg⟩

theorem OMA.maxcomp_minpoly_attained (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    ∃ w : Fin n → F, (minpoly F A).natDegree ≤ Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) := by
  have hne : (Set.range fun w : Fin n → F =>
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w))).Nonempty :=
    Set.range_nonempty _
  have hbdd : BddAbove (Set.range fun w : Fin n → F =>
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w))) := by
    refine ⟨n, ?_⟩
    rintro _ ⟨w, rfl⟩
    have h1 := Submodule.finrank_le (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w))
    exact le_trans h1 (by simp)
  obtain ⟨v, hv⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ w : Fin n → F,
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) := by
    intro w
    have h : Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        sSup (Set.range fun w' : Fin n → F =>
          Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w'))) :=
      le_csSup hbdd ⟨w, rfl⟩
    have hv' : Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) =
        sSup (Set.range fun w' : Fin n → F =>
          Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w'))) := hv
    rw [hv']
    exact h
  obtain ⟨p, hp0, hpv⟩ := OMA.maxcomp_ann_exists F n A v
  have hdv := OMA.maxcomp_ann_dim F n A v p hp0 hpv
  have hall : ∀ w : Fin n → F, (Polynomial.aeval A p).mulVec w = 0 := by
    intro w
    by_contra hw
    obtain ⟨q, hq0, hqw⟩ := OMA.maxcomp_ann_exists F n A w
    have hnd : ¬ q ∣ p := by
      rintro ⟨s, hs⟩
      apply hw
      have hq' : (Polynomial.aeval A q).mulVec w = 0 := (hqw q).mpr (dvd_refl q)
      rw [hs, mul_comm q s, map_mul, ← Matrix.mulVec_mulVec, hq', Matrix.mulVec_zero]
    obtain ⟨u, L, hL0, huL, hpL⟩ := OMA.maxcomp_lcm_vec F n A v w p q hp0 hq0 hpv hqw hnd
    have hdu := OMA.maxcomp_ann_dim F n A u L hL0 huL
    have hle := hmax u
    rw [hdu, hdv] at hle
    omega
  have hA0 : Polynomial.aeval A p = 0 := by
    ext i j
    have h := congrFun (hall (Pi.single j 1)) i
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h
  have hdeg : (minpoly F A).natDegree ≤ p.natDegree :=
    Polynomial.natDegree_le_of_dvd (minpoly.dvd F A hA0) hp0
  refine ⟨v, ?_⟩
  rw [hdv]
  exact hdeg

theorem OMA.maxcomp_rel (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (hmax : ∀ w : Fin n → F,
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))) :
    ∃ c : ℕ → F, A ^ (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))) =
      ∑ k ∈ Finset.range (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))),
        c k • A ^ k := by
  obtain ⟨w, hw⟩ := OMA.maxcomp_minpoly_attained F n A
  have hle := OMA.maxcomp_minpoly_le F n A v
  have hge := hmax w
  have hde : Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) = (minpoly F A).natDegree :=
    le_antisymm hle (le_trans hw hge)
  have hmon : (minpoly F A).Monic := minpoly.monic (Algebra.IsIntegral.isIntegral (R := F) A)
  have h0 := minpoly.aeval F A
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hmon.coeff_natDegree, one_smul] at h0
  have h1 : A ^ (minpoly F A).natDegree = -∑ i ∈ Finset.range (minpoly F A).natDegree, (minpoly F A).coeff i • A ^ i :=
    eq_neg_iff_add_eq_zero.mpr (by rw [add_comm]; exact h0)
  refine ⟨fun k => -(minpoly F A).coeff k, ?_⟩
  rw [hde]
  rw [h1, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl ?_
  intro k _
  rw [neg_smul]

theorem OMA.maxcomp_functional (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (c : ℕ → F)
    (hrel : A ^ (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))) =
      ∑ k ∈ Finset.range (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))),
        c k • A ^ k) :
    ∃ φ : (Fin n → F) →ₗ[F] F, ∀ i : ℕ,
      i < Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) →
      φ ((A ^ i).mulVec v) =
        if i + 1 = Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) then 1 else 0 := by
  obtain ⟨p, hp0, hpv⟩ := OMA.maxcomp_ann_exists F n A v
  have hdv := OMA.maxcomp_ann_dim F n A v p hp0 hpv
  have hind := OMA.maxcomp_ann_indep F n A v p hp0 hpv
  rw [hdv]
  rcases Nat.eq_zero_or_pos p.natDegree with h0 | h0
  · refine ⟨0, ?_⟩
    intro i hi
    exfalso
    omega
  · have hli : LinearIndependent F (fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec v) := hind
    have hlt : p.natDegree - 1 < p.natDegree := by omega
    have hmem : ∀ i : Fin p.natDegree, (A ^ (i : ℕ)).mulVec v ∈
        Submodule.span F (Set.range fun j : Fin p.natDegree => (A ^ (j : ℕ)).mulVec v) :=
      fun i => Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨B, hB⟩ : ∃ B : Module.Basis (Fin p.natDegree) F
        (Submodule.span F (Set.range fun j : Fin p.natDegree => (A ^ (j : ℕ)).mulVec v)),
        ∀ i : Fin p.natDegree, B i = ⟨(A ^ (i : ℕ)).mulVec v, hmem i⟩ :=
      ⟨Module.Basis.span hli, fun i => Subtype.ext (by
        first
        | exact Module.Basis.span_apply hli i
        | exact Module.Basis.span_apply i
        | simp)⟩
    have hiff : ∀ i : Fin p.natDegree, i = ⟨p.natDegree - 1, hlt⟩ ↔ (i : ℕ) + 1 = p.natDegree := by
      intro i
      constructor
      · intro h'
        have h'' : (i : ℕ) = p.natDegree - 1 := congrArg Fin.val h'
        omega
      · intro h'
        apply Fin.ext
        show (i : ℕ) = p.natDegree - 1
        omega
    obtain ⟨g, hg⟩ : ∃ g : (Submodule.span F (Set.range fun j : Fin p.natDegree => (A ^ (j : ℕ)).mulVec v)) →ₗ[F] F,
        ∀ i : Fin p.natDegree, g ⟨(A ^ (i : ℕ)).mulVec v, hmem i⟩ = if (i : ℕ) + 1 = p.natDegree then 1 else 0 := by
      refine ⟨B.coord ⟨p.natDegree - 1, hlt⟩, fun i => ?_⟩
      rw [← hB i, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
      by_cases h : (i : ℕ) + 1 = p.natDegree
      · rw [if_pos ((hiff i).mpr h), if_pos h]
      · rw [if_neg (fun h' => h ((hiff i).mp h')), if_neg h]
    obtain ⟨φ, hφ⟩ : ∃ φ : (Fin n → F) →ₗ[F] F,
        φ.comp (Submodule.span F (Set.range fun j : Fin p.natDegree => (A ^ (j : ℕ)).mulVec v)).subtype = g := by
      first
      | exact LinearMap.exists_extend g
      | exact LinearMap.exists_extend _ g
      | exact LinearMap.exists_extend
    refine ⟨φ, fun i hi => ?_⟩
    have key : φ ((A ^ i).mulVec v) = g ⟨(A ^ i).mulVec v, hmem ⟨i, hi⟩⟩ :=
      LinearMap.congr_fun hφ ⟨(A ^ i).mulVec v, hmem ⟨i, hi⟩⟩
    exact key.trans (hg ⟨i, hi⟩)

theorem OMA.maxcomp_disj_aux (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (c : ℕ → F) (φ : (Fin n → F) →ₗ[F] F)
    (hφ : ∀ i : ℕ,
      i < Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) →
      φ ((A ^ i).mulVec v) =
        if i + 1 = Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) then 1 else 0)
    (U : Submodule F (Fin n → F))
    (hU : ∀ x, x ∈ U ↔ ∀ k : ℕ, φ ((A ^ k).mulVec x) = 0) :
    Disjoint (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) U := by
  obtain ⟨p, hp0, hpv⟩ := OMA.maxcomp_ann_exists F n A v
  have hdv := OMA.maxcomp_ann_dim F n A v p hp0 hpv
  have hspan := OMA.maxcomp_ann_span F n A v p hp0 hpv
  have hφ' : ∀ i : ℕ, i < p.natDegree →
      φ ((A ^ i).mulVec v) = if i + 1 = p.natDegree then 1 else 0 := by
    intro i hi
    have h := hφ i (by rw [hdv]; exact hi)
    rw [hdv] at h
    exact h
  have hent : ∀ r i : ℕ, φ ((A ^ r).mulVec ((A ^ i).mulVec v)) = φ ((A ^ (r + i)).mulVec v) := by
    intro r i
    rw [Matrix.mulVec_mulVec, ← pow_add]
  have hW : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) ≤
      Submodule.span F (Set.range fun i : Fin p.natDegree => (A ^ (i : ℕ)).mulVec v) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    exact hspan k
  have h0 : ∀ i j : Fin p.natDegree, (i : ℕ) + (j : ℕ) < p.natDegree - 1 →
      (Matrix.of fun s t : Fin p.natDegree => φ ((A ^ (s : ℕ)).mulVec ((A ^ (t : ℕ)).mulVec v))) i j = 0 := by
    intro i j hij
    have h' : (i : ℕ) + (j : ℕ) + 1 ≠ p.natDegree := by omega
    simp only [Matrix.of_apply]
    rw [hent, hφ' ((i : ℕ) + (j : ℕ)) (by omega), if_neg h']
  have h1 : ∀ i j : Fin p.natDegree, (i : ℕ) + (j : ℕ) = p.natDegree - 1 →
      (Matrix.of fun s t : Fin p.natDegree => φ ((A ^ (s : ℕ)).mulVec ((A ^ (t : ℕ)).mulVec v))) i j = 1 := by
    intro i j hij
    have hi := i.isLt
    have h' : (i : ℕ) + (j : ℕ) + 1 = p.natDegree := by omega
    simp only [Matrix.of_apply]
    rw [hent, hφ' ((i : ℕ) + (j : ℕ)) (by omega), if_pos h']
  have hX := OMA.antidiag_unit F p.natDegree
    (Matrix.of fun s t : Fin p.natDegree => φ ((A ^ (s : ℕ)).mulVec ((A ^ (t : ℕ)).mulVec v))) h0 h1
  first
  | rw [Submodule.disjoint_def]
  | rw [disjoint_def]
  intro x hxW hxU
  obtain ⟨a, ha⟩ : ∃ a : Fin p.natDegree → F, ∑ i, a i • (A ^ (i : ℕ)).mulVec v = x := by
    first
    | exact (Submodule.mem_span_range_iff_exists_fun F).mp (hW hxW)
    | exact (Submodule.mem_span_range_iff_exists_fun).mp (hW hxW)
  have hz : ∀ k : ℕ, φ ((A ^ k).mulVec x) = 0 := (hU x).mp hxU
  have hr : ∀ r : ℕ, φ ((A ^ r).mulVec x) =
      ∑ i : Fin p.natDegree, φ ((A ^ r).mulVec ((A ^ (i : ℕ)).mulVec v)) * a i := by
    intro r
    have hL : φ ((A ^ r).mulVec x) = (φ ∘ₗ Matrix.mulVecLin (A ^ r)) x := rfl
    rw [hL, ← ha, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_smul, LinearMap.comp_apply, Matrix.mulVecLin_apply, smul_eq_mul]
    ring
  have hXa : (Matrix.of fun s t : Fin p.natDegree => φ ((A ^ (s : ℕ)).mulVec ((A ^ (t : ℕ)).mulVec v))).mulVec a = 0 := by
    funext r
    have h := hr r
    rw [hz r] at h
    first
    | (simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply]; exact h.symm)
    | (simp [Matrix.mulVec, dotProduct]; linarith)
  have hdet := isUnit_iff_ne_zero.mp hX
  have ha0 : a = 0 := by
    by_contra hne
    exact hdet (Matrix.exists_mulVec_eq_zero_iff.mp ⟨a, hne, hXa⟩)
  rw [← ha, ha0]
  simp

theorem OMA.mv_sum_aux (F : Type*) [Field F] (n : ℕ) (x : Fin n → F) (s : Finset ℕ)
    (f : ℕ → Matrix (Fin n) (Fin n) F) :
    (∑ i ∈ s, f i).mulVec x = ∑ i ∈ s, (f i).mulVec x := by
  refine Finset.induction_on s ?_ ?_
  · simp
  · intro a s ha ih
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_mulVec, ih]

theorem OMA.smul_mv_aux (F : Type*) [Field F] (n : ℕ) (x : Fin n → F) (c : F)
    (M : Matrix (Fin n) (Fin n) F) : (c • M).mulVec x = c • M.mulVec x := by
  first
  | exact Matrix.smul_mulVec_assoc c M x
  | exact Matrix.smul_mulVec c M x
  | (ext j; simp [Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc])

theorem OMA.codim_rec (F : Type*) [Field F] (n d : ℕ) (A : Matrix (Fin n) (Fin n) F) (c : ℕ → F)
    (hrel : A ^ d = ∑ k ∈ Finset.range d, c k • A ^ k) (x : Fin n → F) (k : ℕ) (hk : d ≤ k) :
    (A ^ k).mulVec x = ∑ j ∈ Finset.range d, c j • (A ^ (k - d + j)).mulVec x := by
  have hA : A ^ k = A ^ (k - d) * A ^ d := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  rw [hA, hrel, Finset.mul_sum, OMA.mv_sum_aux]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Matrix.mul_smul, OMA.smul_mv_aux, ← pow_add]

theorem OMA.codim_phi_rec (F : Type*) [Field F] (n d : ℕ) (A : Matrix (Fin n) (Fin n) F) (c : ℕ → F)
    (hrel : A ^ d = ∑ k ∈ Finset.range d, c k • A ^ k)
    (φ : (Fin n → F) →ₗ[F] F) (x : Fin n → F)
    (hx : ∀ j : ℕ, j < d → φ ((A ^ j).mulVec x) = 0) :
    ∀ k : ℕ, φ ((A ^ k).mulVec x) = 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases Nat.lt_or_ge k d with hk | hk
    · exact hx k hk
    · rw [OMA.codim_rec F n d A c hrel x k hk, map_sum]
      apply Finset.sum_eq_zero
      intro j hj
      have hjd : j < d := Finset.mem_range.mp hj
      rw [map_smul, smul_eq_mul, ih (k - d + j) (by omega), mul_zero]

theorem OMA.codim_core (F : Type*) [Field F] (n d : ℕ) (A : Matrix (Fin n) (Fin n) F) (c : ℕ → F)
    (hrel : A ^ d = ∑ k ∈ Finset.range d, c k • A ^ k)
    (φ : (Fin n → F) →ₗ[F] F) (U : Submodule F (Fin n → F))
    (hU : ∀ x, x ∈ U ↔ ∀ k : ℕ, φ ((A ^ k).mulVec x) = 0) :
    n ≤ d + Module.finrank F U := by
  let Ψ : (Fin n → F) →ₗ[F] (Fin d → F) :=
    LinearMap.pi (fun k : Fin d => φ ∘ₗ Matrix.mulVecLin (A ^ (k : ℕ)))
  have hker : LinearMap.ker Ψ = U := by
    ext x
    rw [hU, LinearMap.mem_ker]
    constructor
    · intro hx
      exact OMA.codim_phi_rec F n d A c hrel φ x
        (fun j hj => by
          have := congrFun hx ⟨j, hj⟩
          simpa [Ψ] using this)
    · intro hx
      funext k
      simpa [Ψ] using hx k
  have hrk := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [hker] at hrk
  have hr : Module.finrank F (LinearMap.range Ψ) ≤ d := by
    have := Submodule.finrank_le (LinearMap.range Ψ)
    rwa [Module.finrank_fin_fun] at this
  rw [Module.finrank_fin_fun] at hrk
  omega

theorem OMA.maxcomp_codim_aux (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (c : ℕ → F) (φ : (Fin n → F) →ₗ[F] F)
    (hrel : A ^ (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))) =
      ∑ k ∈ Finset.range (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))),
        c k • A ^ k)
    (hφ : ∀ i : ℕ,
      i < Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) →
      φ ((A ^ i).mulVec v) =
        if i + 1 = Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) then 1 else 0)
    (U : Submodule F (Fin n → F))
    (hU : ∀ x, x ∈ U ↔ ∀ k : ℕ, φ ((A ^ k).mulVec x) = 0) :
    n ≤ Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) + Module.finrank F U := by
  exact OMA.codim_core F n _ A c hrel φ U hU

theorem OMA.maxcomp_complement (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) (v : Fin n → F)
    (c : ℕ → F) (φ : (Fin n → F) →ₗ[F] F)
    (hrel : A ^ (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))) =
      ∑ k ∈ Finset.range (Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))),
        c k • A ^ k)
    (hφ : ∀ i : ℕ,
      i < Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) →
      φ ((A ^ i).mulVec v) =
        if i + 1 = Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) then 1 else 0) :
    ∃ U : Submodule F (Fin n → F),
      IsCompl (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) U ∧
      ∀ x ∈ U, A.mulVec x ∈ U := by
  let U : Submodule F (Fin n → F) := ⨅ k : ℕ, LinearMap.ker (φ ∘ₗ Matrix.mulVecLin (A ^ k))
  have hU : ∀ x, x ∈ U ↔ ∀ k : ℕ, φ ((A ^ k).mulVec x) = 0 := by
    intro x
    simp only [U, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply, Matrix.mulVecLin_apply]
  have hinv : ∀ x ∈ U, A.mulVec x ∈ U := by
    intro x hx
    rw [hU] at hx ⊢
    intro k
    rw [Matrix.mulVec_mulVec, ← pow_succ]
    exact hx (k + 1)
  have hd := OMA.maxcomp_disj_aux F n A v c φ hφ U hU
  have hc := OMA.maxcomp_codim_aux F n A v c φ hrel hφ U hU
  refine ⟨U, ⟨hd, ?_⟩, hinv⟩
  rw [codisjoint_iff]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) U
  rw [disjoint_iff.mp hd, finrank_bot, add_zero] at h1
  apply Submodule.eq_top_of_finrank_eq
  rw [Module.finrank_fin_fun]
  have hle := Submodule.finrank_le (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) ⊔ U)
  rw [Module.finrank_fin_fun] at hle
  omega

theorem OMA.sym_compl_maxcomp (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (v : Fin n → F)
    (hmax : ∀ w : Fin n → F,
      Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec w)) ≤
        Module.finrank F (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v))) :
    ∃ U : Submodule F (Fin n → F),
      IsCompl (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)) U ∧
      ∀ x ∈ U, A.mulVec x ∈ U := by
  obtain ⟨c, hrel⟩ := OMA.maxcomp_rel F n A v hmax
  obtain ⟨φ, hφ⟩ := OMA.maxcomp_functional F n A v c hrel
  exact OMA.maxcomp_complement F n A v c φ hrel hφ

theorem OMA.sym_compl_exists (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (hc : ¬ ∃ v : Fin n → F, Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤) :
    ∃ W U : Submodule F (Fin n → F), IsCompl W U ∧ W ≠ ⊥ ∧ U ≠ ⊥ ∧
      (∀ x ∈ W, A.mulVec x ∈ W) ∧ (∀ x ∈ U, A.mulVec x ∈ U) := by
  obtain ⟨v, hv0, hmax⟩ := OMA.sym_compl_maxvec F n A hc
  obtain ⟨U, hcomp, hU⟩ := OMA.sym_compl_maxcomp F n A v hmax
  have hle : Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) ≤
      (Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v)).comap (Matrix.mulVecLin A) := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    simp only [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply]
    rw [Matrix.mulVec_mulVec, ← pow_succ']
    exact Submodule.subset_span ⟨k + 1, rfl⟩
  refine ⟨Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v), U, hcomp, ?_, ?_, ?_, hU⟩
  · intro hbot
    apply hv0
    have h1 : (A ^ 0).mulVec v ∈ Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) :=
      Submodule.subset_span ⟨0, rfl⟩
    rw [pow_zero, Matrix.one_mulVec, hbot] at h1
    simpa using h1
  · intro hbot
    apply hc
    refine ⟨v, ?_⟩
    have h2 := hcomp.sup_eq_top
    rw [hbot, sup_bot_eq] at h2
    exact h2
  · intro x hx
    have h2 := hle hx
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply] at h2

theorem OMA.blocks_basis (F : Type*) [Field F] (n : ℕ) (W U : Submodule F (Fin n → F)) (hWU : IsCompl W U) (hW : W ≠ ⊥) (hU : U ≠ ⊥) :
    ∃ (m k : ℕ) (b : Module.Basis (Fin m ⊕ Fin k) F (Fin n → F)),
      0 < m ∧ 0 < k ∧ (∀ i : Fin m, b (Sum.inl i) ∈ W) ∧ (∀ j : Fin k, b (Sum.inr j) ∈ U) := by
  classical
  have hm : 0 < Module.finrank F W := by
    first
    | exact Nat.pos_of_ne_zero (fun h => hW (Submodule.finrank_eq_zero.mp h))
    | (obtain ⟨x, hxW, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW; exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hxW⟩, fun h => hx0 (congrArg Subtype.val h)⟩)
  have hk : 0 < Module.finrank F U := by
    first
    | exact Nat.pos_of_ne_zero (fun h => hU (Submodule.finrank_eq_zero.mp h))
    | (obtain ⟨x, hxU, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hU; exact Module.finrank_pos_iff_exists_ne_zero.mpr ⟨⟨x, hxU⟩, fun h => hx0 (congrArg Subtype.val h)⟩)
  let bW : Module.Basis (Fin (Module.finrank F W)) F W := Module.finBasis F W
  let bU : Module.Basis (Fin (Module.finrank F U)) F U := Module.finBasis F U
  let e : (W × U) ≃ₗ[F] (Fin n → F) := Submodule.prodEquivOfIsCompl W U hWU
  have he : ∀ x : W × U, e x = (x.1 : Fin n → F) + (x.2 : Fin n → F) := by
    intro x
    first
    | rfl
    | simp [e, Submodule.prodEquivOfIsCompl, LinearEquiv.ofBijective]
  have hpW : ∀ i : Fin (Module.finrank F W), (bW.prod bU) (Sum.inl i) = (bW i, 0) := by
    intro i
    first
    | exact Module.Basis.prod_apply_inl_fst bW bU i
    | simp
  have hpU : ∀ j : Fin (Module.finrank F U), (bW.prod bU) (Sum.inr j) = (0, bU j) := by
    intro j
    first
    | exact Module.Basis.prod_apply_inr_snd bW bU j
    | simp
  refine ⟨Module.finrank F W, Module.finrank F U, (bW.prod bU).map e, hm, hk, ?_, ?_⟩
  · intro i
    rw [Module.Basis.map_apply, hpW i, he]
    have h := (bW i).2
    simpa using h
  · intro j
    rw [Module.Basis.map_apply, hpU j, he]
    have h := (bU j).2
    simpa using h

theorem OMA.blocks_coord_W (F : Type*) [Field F] (n m k : ℕ) (W U : Submodule F (Fin n → F))
    (hWU : IsCompl W U) (b : Module.Basis (Fin m ⊕ Fin k) F (Fin n → F))
    (hbW : ∀ i : Fin m, b (Sum.inl i) ∈ W) (hbU : ∀ j : Fin k, b (Sum.inr j) ∈ U) :
    ∀ x ∈ W, ∀ j : Fin k, b.repr x (Sum.inr j) = 0 := by
  intro x hx j
  have h := b.sum_repr x
  rw [Fintype.sum_sum_type] at h
  have hU' : (∑ j' : Fin k, b.repr x (Sum.inr j') • b (Sum.inr j')) ∈ U :=
    Submodule.sum_mem _ (fun j' _ => Submodule.smul_mem _ _ (hbU j'))
  have hW' : (∑ j' : Fin k, b.repr x (Sum.inr j') • b (Sum.inr j')) ∈ W := by
    have heq : (∑ j' : Fin k, b.repr x (Sum.inr j') • b (Sum.inr j'))
        = x - ∑ i : Fin m, b.repr x (Sum.inl i) • b (Sum.inl i) := by
      rw [eq_sub_iff_add_eq, add_comm]
      exact h
    rw [heq]
    exact Submodule.sub_mem _ hx (Submodule.sum_mem _ (fun i _ => Submodule.smul_mem _ _ (hbW i)))
  have hzero : (∑ j' : Fin k, b.repr x (Sum.inr j') • b (Sum.inr j')) = 0 := by
    have hmem : (∑ j' : Fin k, b.repr x (Sum.inr j') • b (Sum.inr j')) ∈ W ⊓ U :=
      Submodule.mem_inf.mpr ⟨hW', hU'⟩
    have hbot : W ⊓ U = ⊥ := hWU.inf_eq_bot
    rw [hbot] at hmem
    exact (Submodule.mem_bot F).mp hmem
  have hli : LinearIndependent F (fun j' : Fin k => b (Sum.inr j')) :=
    b.linearIndependent.comp (fun j' : Fin k => (Sum.inr j' : Fin m ⊕ Fin k))
      (fun a c hac => Sum.inr_injective hac)
  exact Fintype.linearIndependent_iff.mp hli (fun j' => b.repr x (Sum.inr j')) hzero j

theorem OMA.blocks_coord_U (F : Type*) [Field F] (n m k : ℕ) (W U : Submodule F (Fin n → F))
    (hWU : IsCompl W U) (b : Module.Basis (Fin m ⊕ Fin k) F (Fin n → F))
    (hbW : ∀ i : Fin m, b (Sum.inl i) ∈ W) (hbU : ∀ j : Fin k, b (Sum.inr j) ∈ U) :
    ∀ x ∈ U, ∀ i : Fin m, b.repr x (Sum.inl i) = 0 := by
  intro x hx i
  have h := b.sum_repr x
  rw [Fintype.sum_sum_type] at h
  have hW' : (∑ i' : Fin m, b.repr x (Sum.inl i') • b (Sum.inl i')) ∈ W :=
    Submodule.sum_mem _ (fun i' _ => Submodule.smul_mem _ _ (hbW i'))
  have hU' : (∑ i' : Fin m, b.repr x (Sum.inl i') • b (Sum.inl i')) ∈ U := by
    have heq : (∑ i' : Fin m, b.repr x (Sum.inl i') • b (Sum.inl i'))
        = x - ∑ j : Fin k, b.repr x (Sum.inr j) • b (Sum.inr j) := by
      rw [eq_sub_iff_add_eq]
      exact h
    rw [heq]
    exact Submodule.sub_mem _ hx (Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (hbU j)))
  have hzero : (∑ i' : Fin m, b.repr x (Sum.inl i') • b (Sum.inl i')) = 0 := by
    have hmem : (∑ i' : Fin m, b.repr x (Sum.inl i') • b (Sum.inl i')) ∈ W ⊓ U :=
      Submodule.mem_inf.mpr ⟨hW', hU'⟩
    have hbot : W ⊓ U = ⊥ := hWU.inf_eq_bot
    rw [hbot] at hmem
    exact (Submodule.mem_bot F).mp hmem
  have hli : LinearIndependent F (fun i' : Fin m => b (Sum.inl i')) :=
    b.linearIndependent.comp (fun i' : Fin m => (Sum.inl i' : Fin m ⊕ Fin k))
      (fun a c hac => Sum.inl_injective hac)
  exact Fintype.linearIndependent_iff.mp hli (fun i' => b.repr x (Sum.inl i')) hzero i

theorem OMA.blocks_Q_unit (F : Type*) [Field F] (n m k : ℕ)
    (b : Module.Basis (Fin m ⊕ Fin k) F (Fin n → F)) (e : Fin n ≃ Fin m ⊕ Fin k) :
    IsUnit (Matrix.of fun i j : Fin n => b (e j) i).det := by
  have hli : LinearIndependent F (fun j : Fin n => b (e j)) :=
    b.linearIndependent.comp _ e.injective
  have hdet : (Matrix.of fun i j : Fin n => b (e j) i).det ≠ 0 := by
    intro hd
    obtain ⟨x, hx, hMx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
    apply hx
    have hsum : ∑ j : Fin n, x j • b (e j) = 0 := by
      funext i
      have h := congrFun hMx i
      first
      | simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
      | simp [Matrix.mulVec, dotProduct] at h
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact (Finset.sum_congr rfl (fun j _ => mul_comm (x j) (b (e j) i))).trans h
    funext j
    exact Fintype.linearIndependent_iff.mp hli x hsum j
  exact isUnit_iff_ne_zero.mpr hdet

theorem OMA.blocks_matrix (F : Type*) [Field F] (n m k : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (W U : Submodule F (Fin n → F)) (hWU : IsCompl W U)
    (hAW : ∀ x ∈ W, A.mulVec x ∈ W) (hAU : ∀ x ∈ U, A.mulVec x ∈ U)
    (b : Module.Basis (Fin m ⊕ Fin k) F (Fin n → F))
    (hbW : ∀ i : Fin m, b (Sum.inl i) ∈ W) (hbU : ∀ j : Fin k, b (Sum.inr j) ∈ U)
    (e : Fin n ≃ Fin m ⊕ Fin k) :
    ∃ (Q : Matrix (Fin n) (Fin n) F) (B1 : Matrix (Fin m) (Fin m) F) (B2 : Matrix (Fin k) (Fin k) F),
      IsUnit Q.det ∧ ∀ i j : Fin n, (Q⁻¹ * A * Q) i j = Matrix.fromBlocks B1 0 0 B2 (e i) (e j) := by
  obtain ⟨Q, hQdef⟩ : ∃ Q : Matrix (Fin n) (Fin n) F, Q = Matrix.of fun i j : Fin n => b (e j) i := ⟨_, rfl⟩
  obtain ⟨M, hMdef⟩ : ∃ M : Matrix (Fin n) (Fin n) F,
      M = Matrix.of fun i j : Fin n => b.repr (A.mulVec (b (e j))) (e i) := ⟨_, rfl⟩
  obtain ⟨B1, hB1def⟩ : ∃ B1 : Matrix (Fin m) (Fin m) F,
      B1 = Matrix.of fun a c : Fin m => b.repr (A.mulVec (b (Sum.inl c))) (Sum.inl a) := ⟨_, rfl⟩
  obtain ⟨B2, hB2def⟩ : ∃ B2 : Matrix (Fin k) (Fin k) F,
      B2 = Matrix.of fun a c : Fin k => b.repr (A.mulVec (b (Sum.inr c))) (Sum.inr a) := ⟨_, rfl⟩
  have hQ : IsUnit Q.det := by
    rw [hQdef]
    exact OMA.blocks_Q_unit F n m k b e
  have hUc := OMA.blocks_coord_U F n m k W U hWU b hbW hbU
  have hWc := OMA.blocks_coord_W F n m k W U hWU b hbW hbU
  have hAQ : A * Q = Q * M := by
    ext i j
    have hL : (A * Q) i j = (A.mulVec (b (e j))) i := by
      simp [hQdef, Matrix.mul_apply, Matrix.mulVec, dotProduct]
    have hR : (Q * M) i j = (A.mulVec (b (e j))) i := by
      rw [Matrix.mul_apply]
      have hs : ∑ k : Fin n, Q i k * M k j
          = ∑ p : Fin m ⊕ Fin k, b p i * b.repr (A.mulVec (b (e j))) p := by
        simp only [hQdef, hMdef, Matrix.of_apply]
        exact Equiv.sum_comp e (fun p => b p i * b.repr (A.mulVec (b (e j))) p)
      rw [hs]
      have hv := congrFun (b.sum_repr (A.mulVec (b (e j)))) i
      rw [Finset.sum_apply] at hv
      simp only [Pi.smul_apply, smul_eq_mul] at hv
      rw [← hv]
      exact Finset.sum_congr rfl (fun p _ => mul_comm _ _)
    rw [hL, hR]
  have hinv : Q⁻¹ * A * Q = M := by
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul Q hQ, Matrix.one_mul]
  have H : ∀ p q : Fin m ⊕ Fin k,
      b.repr (A.mulVec (b q)) p = Matrix.fromBlocks B1 0 0 B2 p q := by
    intro p q
    rcases p with a | a <;> rcases q with c | c
    · rw [Matrix.fromBlocks_apply₁₁, hB1def, Matrix.of_apply]
    · rw [Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
      exact hUc _ (hAU _ (hbU c)) a
    · rw [Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
      exact hWc _ (hAW _ (hbW c)) a
    · rw [Matrix.fromBlocks_apply₂₂, hB2def, Matrix.of_apply]
  refine ⟨Q, B1, B2, hQ, ?_⟩
  intro i j
  rw [hinv, hMdef, Matrix.of_apply]
  exact H (e i) (e j)

theorem OMA.sym_blocks_of_compl (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (W U : Submodule F (Fin n → F)) (hWU : IsCompl W U) (hW : W ≠ ⊥) (hU : U ≠ ⊥)
    (hAW : ∀ x ∈ W, A.mulVec x ∈ W) (hAU : ∀ x ∈ U, A.mulVec x ∈ U) :
    ∃ (m k : ℕ) (Q : Matrix (Fin n) (Fin n) F) (e : Fin n ≃ Fin m ⊕ Fin k)
      (B1 : Matrix (Fin m) (Fin m) F) (B2 : Matrix (Fin k) (Fin k) F),
      0 < m ∧ 0 < k ∧ IsUnit Q.det ∧
      ∀ i j : Fin n, (Q⁻¹ * A * Q) i j = Matrix.fromBlocks B1 0 0 B2 (e i) (e j) := by
  obtain ⟨m, k, b, hm, hk, hbW, hbU⟩ := OMA.blocks_basis F n W U hWU hW hU
  have h1 : Module.finrank F (Fin n → F) = Fintype.card (Fin m ⊕ Fin k) := by
    first
    | exact Module.finrank_eq_card_basis b
    | exact FiniteDimensional.finrank_eq_card_basis b
  have hn : n = m + k := by
    simp only [Module.finrank_fin_fun, Fintype.card_sum, Fintype.card_fin] at h1
    exact h1
  obtain ⟨Q, B1, B2, hQ, hdec⟩ := OMA.blocks_matrix F n m k A W U hWU hAW hAU b hbW hbU
    ((finCongr hn).trans finSumFinEquiv.symm)
  exact ⟨m, k, Q, (finCongr hn).trans finSumFinEquiv.symm, B1, B2, hm, hk, hQ, hdec⟩

theorem OMA.sym_blocks_split (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (hc : ¬ ∃ v : Fin n → F, Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤) :
    ∃ (m k : ℕ) (Q : Matrix (Fin n) (Fin n) F) (e : Fin n ≃ Fin m ⊕ Fin k)
      (B1 : Matrix (Fin m) (Fin m) F) (B2 : Matrix (Fin k) (Fin k) F),
      0 < m ∧ 0 < k ∧ IsUnit Q.det ∧
      ∀ i j : Fin n, (Q⁻¹ * A * Q) i j = Matrix.fromBlocks B1 0 0 B2 (e i) (e j) := by
  obtain ⟨W, U, hWU, hW, hU, hAW, hAU⟩ := OMA.sym_compl_exists F n A hc
  exact OMA.sym_blocks_of_compl F n A W U hWU hW hU hAW hAU

theorem OMA.sym_blocks_glue (F : Type*) [Field F] (n m k : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (Q : Matrix (Fin n) (Fin n) F) (e : Fin n ≃ Fin m ⊕ Fin k)
    (B1 : Matrix (Fin m) (Fin m) F) (B2 : Matrix (Fin k) (Fin k) F)
    (hQ : IsUnit Q.det)
    (hdec : ∀ i j : Fin n, (Q⁻¹ * A * Q) i j = Matrix.fromBlocks B1 0 0 B2 (e i) (e j))
    (P1 : Matrix (Fin m) (Fin m) F) (P2 : Matrix (Fin k) (Fin k) F)
    (hP1s : Matrix.transpose P1 = P1) (hP1u : IsUnit P1.det) (hP1 : B1 * P1 = P1 * Matrix.transpose B1)
    (hP2s : Matrix.transpose P2 = P2) (hP2u : IsUnit P2.det) (hP2 : B2 * P2 = P2 * Matrix.transpose B2) :
    ∃ P : Matrix (Fin n) (Fin n) F, Matrix.transpose P = P ∧ IsUnit P.det ∧ A * P = P * Matrix.transpose A := by
  obtain ⟨N, hN⟩ : ∃ N : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) F, N = Matrix.fromBlocks B1 0 0 B2 := ⟨_, rfl⟩
  obtain ⟨N', hN'⟩ : ∃ N' : Matrix (Fin m ⊕ Fin k) (Fin m ⊕ Fin k) F, N' = Matrix.fromBlocks P1 0 0 P2 := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : Matrix (Fin n) (Fin n) F, M = Q⁻¹ * A * Q := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : Matrix (Fin n) (Fin n) F, D = N'.submatrix e e := ⟨_, rfl⟩
  have hMe : ∀ i j : Fin n, M i j = N (e i) (e j) := by
    intro i j
    rw [hM, hN]
    exact hdec i j
  have hNs : Matrix.transpose N' = N' := by
    rw [hN']
    simp [Matrix.fromBlocks_transpose, hP1s, hP2s]
  have hDt : Matrix.transpose D = D := by
    rw [hD]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.submatrix_apply]
    have := congrFun (congrFun hNs (e j)) (e i)
    simp only [Matrix.transpose_apply] at this
    first
    | exact this
    | exact this.symm
  have hblk : N * N' = N' * Matrix.transpose N := by
    rw [hN, hN']
    simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.mul_zero,
      Matrix.zero_mul, add_zero, zero_add, Matrix.transpose_zero, hP1, hP2]
  have hent : ∀ a b : Fin m ⊕ Fin k, ∑ p, N a p * N' p b = ∑ p, N' a p * N b p := by
    intro a b
    have h := congrFun (congrFun hblk a) b
    simp only [Matrix.mul_apply, Matrix.transpose_apply] at h
    exact h
  have hDu : IsUnit D.det := by
    rw [hD, Matrix.det_submatrix_equiv_self, hN', Matrix.det_fromBlocks_zero₂₁]
    exact hP1u.mul hP2u
  have hQinv : Q * Q⁻¹ = 1 := Matrix.mul_nonsing_inv Q hQ
  have hAQ : A * Q = Q * M := by
    rw [hM]
    calc A * Q = (Q * Q⁻¹) * (A * Q) := by rw [hQinv, Matrix.one_mul]
      _ = Q * (Q⁻¹ * A * Q) := by simp only [Matrix.mul_assoc]
  have hT : Matrix.transpose Q * Matrix.transpose A = Matrix.transpose M * Matrix.transpose Q := by
    have h := congrArg Matrix.transpose hAQ
    rw [Matrix.transpose_mul, Matrix.transpose_mul] at h
    exact h
  have hMD : M * D = D * Matrix.transpose M := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.transpose_apply, hD, Matrix.submatrix_apply, hMe]
    have h1 : ∑ k, N (e i) (e k) * N' (e k) (e j) = ∑ p, N (e i) p * N' p (e j) :=
      Equiv.sum_comp e (fun p => N (e i) p * N' p (e j))
    have h2 : ∑ k, N' (e i) (e k) * N (e j) (e k) = ∑ p, N' (e i) p * N (e j) p :=
      Equiv.sum_comp e (fun p => N' (e i) p * N (e j) p)
    rw [h1, h2]
    exact hent (e i) (e j)
  refine ⟨Q * D * Matrix.transpose Q, ?_, ?_, ?_⟩
  · simp only [Matrix.transpose_mul, Matrix.transpose_transpose, hDt, Matrix.mul_assoc]
  · rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose]
    exact (hQ.mul hDu).mul hQ
  · calc A * (Q * D * Matrix.transpose Q) = (A * Q) * D * Matrix.transpose Q := by simp only [Matrix.mul_assoc]
      _ = (Q * M) * D * Matrix.transpose Q := by rw [hAQ]
      _ = Q * (M * D) * Matrix.transpose Q := by simp only [Matrix.mul_assoc]
      _ = Q * (D * Matrix.transpose M) * Matrix.transpose Q := by rw [hMD]
      _ = Q * D * (Matrix.transpose M * Matrix.transpose Q) := by simp only [Matrix.mul_assoc]
      _ = Q * D * (Matrix.transpose Q * Matrix.transpose A) := by rw [hT]
      _ = Q * D * Matrix.transpose Q * Matrix.transpose A := by simp only [Matrix.mul_assoc]

theorem OMA.sym_blocks (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F)
    (h : ∀ m, m < n → ∀ B : Matrix (Fin m) (Fin m) F, ∃ P : Matrix (Fin m) (Fin m) F,
      Matrix.transpose P = P ∧ IsUnit P.det ∧ B * P = P * Matrix.transpose B)
    (hc : ¬ ∃ v : Fin n → F, Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤) :
    ∃ P : Matrix (Fin n) (Fin n) F, Matrix.transpose P = P ∧ IsUnit P.det ∧ A * P = P * Matrix.transpose A := by
  obtain ⟨m, k, Q, e, B1, B2, hm, hk, hQ, hdec⟩ := OMA.sym_blocks_split F n A hc
  have hn : n = m + k := by
    have h1 := Fintype.card_congr e
    simp only [Fintype.card_fin, Fintype.card_sum] at h1
    omega
  obtain ⟨P1, hP1s, hP1u, hP1⟩ := h m (by omega) B1
  obtain ⟨P2, hP2s, hP2u, hP2⟩ := h k (by omega) B2
  exact OMA.sym_blocks_glue F n m k A Q e B1 B2 hQ hdec P1 P2 hP1s hP1u hP1 hP2s hP2u hP2

theorem OMA.sym_intertwiner (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    ∃ P : Matrix (Fin n) (Fin n) F, Matrix.transpose P = P ∧ IsUnit P.det ∧ A * P = P * Matrix.transpose A := by
  revert A
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro A
    by_cases hc : ∃ v : Fin n → F, Submodule.span F (Set.range fun k : ℕ => (A ^ k).mulVec v) = ⊤
    · obtain ⟨v, hv⟩ := hc
      exact OMA.sym_cyclic F n A v hv
    · exact OMA.sym_blocks F n A (fun m hm B => ih m hm B) hc

theorem OMA.sym_pair (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    ∃ S T : Matrix (Fin n) (Fin n) F, Matrix.transpose S = S ∧ Matrix.transpose T = T ∧ A = S * T := by
  obtain ⟨P, hPs, hPu, hAP⟩ := OMA.sym_intertwiner F n A
  refine ⟨A * P, P⁻¹, ?_, ?_, ?_⟩
  · rw [Matrix.transpose_mul, hPs, hAP]
  · rw [Matrix.transpose_nonsing_inv, hPs]
  · rw [Matrix.mul_assoc, Matrix.mul_nonsing_inv P hPu, Matrix.mul_one]

theorem OMA.sym_unit_split (F : Type*) [Field F] (n : ℕ) (A S T : Matrix (Fin n) (Fin n) F)
    (hS : Matrix.transpose S = S) (hT : Matrix.transpose T = T) (hA : A = S * T) :
    ∃ U V : Matrix (Fin n) (Fin n) F, Matrix.transpose U = U ∧ Matrix.transpose V = V ∧
      IsUnit U.det ∧ A = U * V := by
  obtain ⟨P, hPs, hPu, hAP⟩ := OMA.sym_intertwiner F n A
  have hinv : P * P⁻¹ = 1 := Matrix.mul_nonsing_inv P hPu
  have hinv' : P⁻¹ * P = 1 := Matrix.nonsing_inv_mul P hPu
  have hAt : Matrix.transpose A = P⁻¹ * (A * P) := by
    rw [hAP, ← Matrix.mul_assoc, hinv', Matrix.one_mul]
  have hkey : Matrix.transpose A * P⁻¹ = P⁻¹ * A := by
    calc Matrix.transpose A * P⁻¹ = P⁻¹ * (A * P) * P⁻¹ := by rw [← hAt]
      _ = P⁻¹ * A * (P * P⁻¹) := by simp only [Matrix.mul_assoc]
      _ = P⁻¹ * A := by rw [hinv, Matrix.mul_one]
  refine ⟨P, P⁻¹ * A, hPs, ?_, hPu, ?_⟩
  · rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, hPs, hkey]
  · rw [← Matrix.mul_assoc, hinv, Matrix.one_mul]

theorem OMA.intertwiner_exists (F : Type*) [Field F] (n : ℕ) (A : Matrix (Fin n) (Fin n) F) :
    ∃ P : Matrix (Fin n) (Fin n) F, IsUnit P.det ∧ A * P = P * Matrix.transpose A := by
  obtain ⟨S, T, hS, hT, hA⟩ := OMA.sym_pair F n A
  obtain ⟨U, V, hU, hV, hdet, hUV⟩ := OMA.sym_unit_split F n A S T hS hT hA
  refine ⟨U, hdet, ?_⟩
  have hTr : Matrix.transpose A = V * U := by
    rw [hUV, Matrix.transpose_mul, hU, hV]
  rw [hTr, hUV, Matrix.mul_assoc]

theorem OMA.solution : type_of% @OMA.S_mo_122345.main := by
  intro F _ n A
  obtain ⟨S, T, hS, hT, hA⟩ := OMA.sym_pair F n A
  obtain ⟨U, V, hU, hV, hdet, hUV⟩ := OMA.sym_unit_split F n A S T hS hT hA
  refine ⟨U, hdet, ?_⟩
  have hinv : U * U⁻¹ = 1 := Matrix.mul_nonsing_inv U hdet
  have hTr : Matrix.transpose A = V * U := by
    rw [hUV, Matrix.transpose_mul, hU, hV]
  calc A = U * V := hUV
    _ = U * (V * U) * U⁻¹ := by simp [Matrix.mul_assoc, hinv]
    _ = U * Matrix.transpose A * U⁻¹ := by rw [hTr]
