import OMAStatements.S_mo_93091

open OMA.S_mo_93091 Matrix
open scoped BigOperators

namespace BorelAffine

lemma upper_mul_diag {ι : Type*} [LinearOrder ι] [Fintype ι] {A B : Matrix ι ι ℝ}
    (hA : PositiveUpper A) (hB : PositiveUpper B) (i : ι) :
    (A * B) i i = A i i * B i i := by
  rw [Matrix.mul_apply, Finset.sum_eq_single i]
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with h | h
    · simp [hA.1 _ _ h]
    · simp [hB.1 _ _ h]
  · simp

lemma corner_mul {n : ℕ} {A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ}
    (hB : PositiveUpper B) :
    (A * B).submatrix Fin.castSucc Fin.castSucc =
      A.submatrix Fin.castSucc Fin.castSucc * B.submatrix Fin.castSucc Fin.castSucc := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, hB.1 _ _ (Fin.castSucc_lt_last j)]

lemma column_mul {n : ℕ} (A B : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :
    (Matrix.of fun i (_ : Unit) ↦ (A * B) (Fin.castSucc i) (Fin.last n)) =
      A.submatrix Fin.castSucc Fin.castSucc *
        (Matrix.of fun i (_ : Unit) ↦ B (Fin.castSucc i) (Fin.last n)) +
      B (Fin.last n) (Fin.last n) •
        (Matrix.of fun i (_ : Unit) ↦ A (Fin.castSucc i) (Fin.last n)) := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc, mul_comm]

structure AffineRepresentation (n : ℕ) (ι : Type) [Fintype ι] [LinearOrder ι] where
  lin : Matrix (Fin n) (Fin n) ℝ → Matrix ι ι ℝ
  col : Matrix (Fin n) (Fin n) ℝ → Matrix ι Unit ℝ
  lin_one : lin 1 = 1
  col_one : col 1 = 0
  lin_mul : ∀ A B, PositiveUpper A → PositiveUpper B → lin (A * B) = lin A * lin B
  col_mul : ∀ A B, PositiveUpper A → PositiveUpper B →
    col (A * B) = lin A * col B + col A
  upper : ∀ A, PositiveUpper A → PositiveUpper (lin A)
  inj : Set.InjOn col {A | PositiveUpper A}
  leading : ∀ A, PositiveUpper A → A ≠ 1 → ∃ r : ι, col A r () ≠ 0 ∧
    (∀ i, r ≤ i → ∀ j, lin A i j = (1 : Matrix ι ι ℝ) i j) ∧
    (∀ i, r < i → col A i () = 0)

noncomputable def colPair {ι κ : Type} (u : Matrix ι Unit ℝ) (v : Matrix κ Unit ℝ) :
    Matrix (ι ⊕ κ) Unit ℝ := Matrix.of fun i j ↦ i.elim (u · j) (v · j)

lemma colPair_add {ι κ : Type} (u u' : Matrix ι Unit ℝ) (v v' : Matrix κ Unit ℝ) :
    colPair u v + colPair u' v' = colPair (u + u') (v + v') := by
  ext i j
  cases i <;> rfl

lemma colPair_zero {ι κ : Type} :
    colPair (0 : Matrix ι Unit ℝ) (0 : Matrix κ Unit ℝ) = 0 := by
  ext i j
  cases i <;> rfl

lemma colPair_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Matrix ι ι ℝ) (M : Matrix κ κ ℝ) (u : Matrix ι Unit ℝ) (v : Matrix κ Unit ℝ) :
    fromBlocks L 0 0 M * colPair u v = colPair (L * u) (M * v) := by
  ext i j
  cases i <;> simp [colPair, Matrix.mul_apply, Fintype.sum_sum_type]

lemma upper_blocks {ι κ : Type} [LinearOrder ι] [LinearOrder κ]
    {A : Matrix ι ι ℝ} {B : Matrix κ κ ℝ}
    (ha : PositiveUpper A) (hb : PositiveUpper B) (u : Matrix ι κ ℝ) :
    PositiveUpper (ι := ι ⊕ₗ κ) (fromBlocks A u 0 B) := by
  constructor
  · intro i j hj
    rw [Sum.Lex.lt_def] at hj
    change fromBlocks A u 0 B (ofLex i) (ofLex j) = 0
    cases hj with
    | inl h => exact ha.1 _ _ h
    | inr h => exact hb.1 _ _ h
    | sep a b => rfl
  · intro i
    change ι ⊕ κ at i
    cases i with
    | inl a => exact ha.2 _
    | inr b => exact hb.2 _

lemma pos_one {ι : Type} [LinearOrder ι] :
    PositiveUpper (1 : Matrix ι ι ℝ) :=
  ⟨fun i j h ↦ Matrix.one_apply_ne h.ne', by simp⟩

noncomputable def diagBlock {ι κ : Type} (L : Matrix ι ι ℝ) (M : Matrix κ κ ℝ) :
    Matrix (ι ⊕ₗ κ) (ι ⊕ₗ κ) ℝ := fromBlocks L 0 0 M

@[simp]
lemma colPair_inl {ι κ : Type} (u : Matrix ι Unit ℝ) (v : Matrix κ Unit ℝ) (i : ι) (j : Unit) :
    colPair u v (Sum.inl i) j = u i j := rfl

@[simp]
lemma colPair_inr {ι κ : Type} (u : Matrix ι Unit ℝ) (v : Matrix κ Unit ℝ) (i : κ) (j : Unit) :
    colPair u v (Sum.inr i) j = v i j := rfl

lemma diagBlock_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (L L' : Matrix ι ι ℝ) (M M' : Matrix κ κ ℝ) :
    diagBlock L M * diagBlock L' M' = diagBlock (L * L') (M * M') := by
  change (Matrix.fromBlocks L 0 0 M : Matrix (ι ⊕ κ) (ι ⊕ κ) ℝ) *
    Matrix.fromBlocks L' 0 0 M' = Matrix.fromBlocks (L * L') 0 0 (M * M')
  rw [Matrix.fromBlocks_multiply]
  simp

lemma diagBlock_one {ι κ : Type} [DecidableEq ι] [DecidableEq κ] :
    diagBlock (1 : Matrix ι ι ℝ) (1 : Matrix κ κ ℝ) = 1 :=
  Matrix.fromBlocks_one

lemma rightRow {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (i : κ)
    (h : ∀ j, B i j = (1 : Matrix κ κ ℝ) i j) (j : ι ⊕ₗ κ) :
    diagBlock A B (Sum.inrₗ i) j = (1 : Matrix (ι ⊕ₗ κ) (ι ⊕ₗ κ) ℝ) (Sum.inrₗ i) j := by
  rw [← diagBlock_one (ι := ι) (κ := κ)]
  change ι ⊕ κ at j
  cases j with
  | inl j => rfl
  | inr j => exact h j

lemma leftRow {ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι ι ℝ) (B : Matrix κ κ ℝ) (i : ι)
    (h : ∀ j, A i j = (1 : Matrix ι ι ℝ) i j) (j : ι ⊕ₗ κ) :
    diagBlock A B (Sum.inlₗ i) j = (1 : Matrix (ι ⊕ₗ κ) (ι ⊕ₗ κ) ℝ) (Sum.inlₗ i) j := by
  rw [← diagBlock_one (ι := ι) (κ := κ)]
  change ι ⊕ κ at j
  cases j with
  | inl j => exact h j
  | inr j => rfl

noncomputable def colPairLex {ι κ : Type} (u : Matrix ι Unit ℝ) (v : Matrix κ Unit ℝ) :
    Matrix (ι ⊕ₗ κ) Unit ℝ := colPair u v

lemma colPairLex_add {ι κ : Type} (u u' : Matrix ι Unit ℝ) (v v' : Matrix κ Unit ℝ) :
    colPairLex u v + colPairLex u' v' = colPairLex (u + u') (v + v') :=
  colPair_add u u' v v'

lemma colPairLex_mul {ι κ : Type} [Fintype ι] [Fintype κ]
    (L : Matrix ι ι ℝ) (M : Matrix κ κ ℝ) (u : Matrix ι Unit ℝ) (v : Matrix κ Unit ℝ) :
    diagBlock L M * colPairLex u v = colPairLex (L * u) (M * v) :=
  colPair_mul L M u v

lemma colPairLex_zero {ι κ : Type} :
    colPairLex (0 : Matrix ι Unit ℝ) (0 : Matrix κ Unit ℝ) = 0 := colPair_zero

set_option maxHeartbeats 1500000 in
noncomputable def extend {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
    (ρ : AffineRepresentation n ι) : AffineRepresentation (n + 1) (Fin n ⊕ₗ (ι ⊕ₗ Unit)) := by
  let corner (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) :=
    A.submatrix Fin.castSucc Fin.castSucc
  let edge (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix (Fin n) Unit ℝ :=
    Matrix.of fun i _ ↦ A i.castSucc (Fin.last n)
  let d (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) := A (Fin.last n) (Fin.last n)
  let logCol (A : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) : Matrix Unit Unit ℝ :=
    Matrix.of fun _ _ ↦ Real.log (d A)
  let lin A := diagBlock ((d A)⁻¹ • corner A) (diagBlock (ρ.lin (corner A)) (1 : Matrix Unit Unit ℝ))
  let col A := colPairLex ((d A)⁻¹ • edge A) (colPairLex (ρ.col (corner A)) (logCol A))
  have hcorner (A) (hA : PositiveUpper A) : PositiveUpper (corner A) :=
    ⟨fun i j h ↦ hA.1 _ _ (by simpa using h), fun i ↦ hA.2 _⟩
  have hd (A) (hA : PositiveUpper A) : 0 < d A := hA.2 _
  have cOne : corner 1 = 1 := by
    ext i j
    simp [corner, Matrix.one_apply]
  have eOne : edge 1 = 0 := by
    ext i j
    simp [edge, Matrix.one_apply_ne (Fin.castSucc_lt_last i).ne]
  have dOne : d 1 = 1 := by simp [d]
  have inj (A B) (hA : PositiveUpper A) (hB : PositiveUpper B)
      (h : col A = col B) : A = B := by
    have hlog := congrArg (fun u : Matrix (Fin n ⊕ₗ (ι ⊕ₗ Unit)) Unit ℝ ↦
      u (Sum.inrₗ (Sum.inrₗ ())) ()) h
    have hdAB : d A = d B := by
      change Real.log (d A) = Real.log (d B) at hlog
      rw [← Real.exp_log (hd A hA), ← Real.exp_log (hd B hB), hlog]
    have hrec : ρ.col (corner A) = ρ.col (corner B) := by
      ext i j
      exact congrArg (fun u : Matrix (Fin n ⊕ₗ (ι ⊕ₗ Unit)) Unit ℝ ↦
        u (Sum.inrₗ (Sum.inlₗ i)) j) h
    have hcAB := ρ.inj (hcorner A hA) (hcorner B hB) hrec
    ext i j
    induction i using Fin.lastCases with
    | last =>
      induction j using Fin.lastCases with
      | last => exact hdAB
      | cast j => rw [hA.1 _ _ (Fin.castSucc_lt_last j), hB.1 _ _ (Fin.castSucc_lt_last j)]
    | cast i =>
      induction j using Fin.lastCases with
      | last =>
        have hh := congrArg (fun u : Matrix (Fin n ⊕ₗ (ι ⊕ₗ Unit)) Unit ℝ ↦ u (Sum.inlₗ i) ()) h
        change (d A)⁻¹ * A i.castSucc (Fin.last n) = (d B)⁻¹ * B i.castSucc (Fin.last n) at hh
        rw [← hdAB] at hh
        exact mul_left_cancel₀ (inv_ne_zero (hd A hA).ne') hh
      | cast j => exact congrArg (fun u : Matrix (Fin n) (Fin n) ℝ ↦ u i j) hcAB
  have logZero (A) (h : d A = 1) : logCol A = 0 := by
    ext i j
    simp [logCol, h]
  have colOne : col 1 = 0 := by
    simp [col, dOne, cOne, eOne, ρ.col_one, logZero 1 dOne, colPairLex_zero]
  have linLast (A) (u : Unit) (j : Fin n ⊕ₗ (ι ⊕ₗ Unit)) :
      lin A (Sum.inrₗ (Sum.inrₗ u)) j =
        (1 : Matrix (Fin n ⊕ₗ (ι ⊕ₗ Unit)) (Fin n ⊕ₗ (ι ⊕ₗ Unit)) ℝ)
          (Sum.inrₗ (Sum.inrₗ u)) j :=
    rightRow _ _ _ (rightRow _ _ _ (fun _ ↦ rfl)) _
  refine ⟨lin, col, ?_, colOne, ?_, ?_, ?_, ?_, ?_⟩
  · simp [lin, dOne, cOne, ρ.lin_one, diagBlock_one]
    rfl
  · intro A B hA hB
    have h := upper_mul_diag hA hB (Fin.last n)
    change d (A * B) = d A * d B at h
    have hc := corner_mul (A := A) hB
    change corner (A * B) = corner A * corner B at hc
    simp [lin, h, hc, ρ.lin_mul _ _ (hcorner A hA) (hcorner B hB), diagBlock_mul,
      _root_.mul_inv_rev, smul_smul, mul_comm]
  · intro A B hA hB
    have h := upper_mul_diag hA hB (Fin.last n)
    change d (A * B) = d A * d B at h
    have hc := corner_mul (A := A) hB
    change corner (A * B) = corner A * corner B at hc
    have he : edge (A * B) = corner A * edge B + d B • edge A := column_mul A B
    have hn : (d B)⁻¹ * d B = 1 := inv_mul_cancel₀ (hd B hB).ne'
    have hlog : logCol (A * B) = logCol B + logCol A := by
      ext i j
      simp [logCol, h, Real.log_mul (hd A hA).ne' (hd B hB).ne', add_comm]
    rw [show col (A * B) = colPairLex ((d (A * B))⁻¹ • edge (A * B))
      (colPairLex (ρ.col (corner (A * B))) (logCol (A * B))) from rfl]
    simp only [lin, col, colPairLex_mul, colPairLex_add, one_mul, hc, he, hlog,
      ρ.col_mul _ _ (hcorner A hA) (hcorner B hB), h]
    congr 1
    rw [smul_add, _root_.mul_inv_rev, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, smul_smul, mul_comm (d B)⁻¹ (d A)⁻¹,
      mul_assoc, hn, mul_one]
  · intro A hA
    refine upper_blocks (ι := Fin n) (κ := ι ⊕ₗ Unit) ?_
      (upper_blocks (ι := ι) (κ := Unit) (ρ.upper _ (hcorner A hA)) pos_one 0) 0
    refine ⟨fun i j hij ↦ ?_, fun i ↦ ?_⟩
    · simp [hcorner A hA |>.1 i j hij]
    · exact mul_pos (inv_pos.mpr (hd A hA)) ((hcorner A hA).2 i)
  · exact fun _ hA _ hB h ↦ inj _ _ hA hB h
  · intro A hA hne
    -- The log coordinate comes after the two blocks.
    by_cases hlast : d A = 1
    · by_cases hsmall : corner A = 1
      · have hbexist : ∃ i : Fin n, ((d A)⁻¹ • edge A) i () ≠ 0 := by
          by_contra! hb
          apply hne
          apply inj A 1 hA pos_one
          ext i j
          cases j
          rw [colOne]
          change Fin n ⊕ (ι ⊕ Unit) at i
          cases i with
          | inl k => exact hb k
          | inr k =>
            cases k with
            | inl k =>
              change ρ.col (corner A) k () = 0
              rw [hsmall, ρ.col_one]
              rfl
            | inr k =>
              change logCol A k () = 0
              rw [logZero A hlast]
              rfl
        obtain ⟨r, hr, hrmax⟩ := (wellFounded_gt (α := Fin n)).has_min
          {i | ((d A)⁻¹ • edge A) i () ≠ 0} hbexist
        have linId : lin A = 1 := by
          simp [lin, hlast, hsmall, ρ.lin_one, diagBlock_one]
        refine ⟨Sum.inlₗ r, hr, fun i _ j ↦ congrArg (fun L : Matrix (Fin n ⊕ₗ (ι ⊕ₗ Unit)) (Fin n ⊕ₗ (ι ⊕ₗ Unit)) ℝ ↦ L i j) linId, ?_⟩
        intro i hi
        change Sum.Lex (· < ·) (· < ·) (Sum.inl r) (ofLex i) at hi
        cases hi with
        | inl h =>
          change ((d A)⁻¹ • edge A) _ () = 0
          by_contra hz
          exact hrmax _ hz h
        | sep _ j =>
          change ι ⊕ Unit at j
          cases j with
          | inl j => change ρ.col (corner A) j () = 0; rw [hsmall, ρ.col_one]; rfl
          | inr j => change logCol A j () = 0; rw [logZero A hlast]; rfl
      · obtain ⟨r, hr, hlin, hcol⟩ := ρ.leading _ (hcorner A hA) hsmall
        refine ⟨Sum.inrₗ (Sum.inlₗ r), hr, ?_, ?_⟩
        · intro i hi j
          change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr (Sum.inlₗ r)) (ofLex i) at hi
          cases hi with
          | inr hi =>
            change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inl r) _ at hi
            cases hi with
            | inl h => exact rightRow _ _ _ (leftRow _ _ _ (hlin _ h)) _
            | sep _ u => exact linLast A u j
        · intro i hi
          change Sum.Lex (· < ·) (· < ·) (Sum.inr (Sum.inlₗ r)) (ofLex i) at hi
          cases hi with
          | inr hi =>
            change Sum.Lex (· < ·) (· < ·) (Sum.inl r) _ at hi
            cases hi with
            | inl h => exact hcol _ h
            | sep _ u => change logCol A u () = 0; rw [logZero A hlast]; rfl
    · have hlog : Real.log (d A) ≠ 0 := by
        intro h
        apply hlast
        rw [← Real.exp_log (hd A hA), h, Real.exp_zero]
      refine ⟨Sum.inrₗ (Sum.inrₗ ()), hlog, ?_, ?_⟩
      · intro i hi j
        change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr (Sum.inrₗ ())) (ofLex i) at hi
        cases hi with
        | inr hi =>
          change Sum.Lex (· ≤ ·) (· ≤ ·) (Sum.inr ()) _ at hi
          cases hi with
          | inr h => exact linLast A _ j
      · intro i hi
        change Sum.Lex (· < ·) (· < ·) (Sum.inr (Sum.inrₗ ())) (ofLex i) at hi
        cases hi with
        | inr hi =>
          change Sum.Lex (· < ·) (· < ·) (Sum.inr ()) _ at hi
          cases hi with
          | inr h => exact (lt_irrefl () h).elim

-- The zero-dimensional input and output are used for induction.
noncomputable def base : AffineRepresentation 0 (Fin 0) := by
  refine ⟨fun _ ↦ 1, fun _ ↦ 0, rfl, rfl, ?_, ?_, fun _ _ ↦ pos_one, ?_, ?_⟩
  · simp
  · simp
  · intro A _ B _ _
    exact Subsingleton.elim _ _
  · intro A _ h
    exact (h (Subsingleton.elim _ _)).elim

lemma haveAffine (n : ℕ) :
    ∃ (ι : Type) (f : Fintype ι) (l : LinearOrder ι), Nonempty (@AffineRepresentation n ι f l) := by
  induction n with
  | zero => exact ⟨Fin 0, inferInstance, inferInstance, ⟨base⟩⟩
  | succ n ih =>
    obtain ⟨ι, f, l, ⟨r⟩⟩ := ih
    let : Fintype ι := f
    let : LinearOrder ι := l
    exact ⟨Fin n ⊕ₗ (ι ⊕ₗ Unit), inferInstance, inferInstance, ⟨extend r⟩⟩

lemma no_diagonal_conjugate {ι : Type} [Fintype ι] [LinearOrder ι] {last : ι}
    {M U : Matrix ι ι ℝ} (hM : PositiveUpper M) (hU : PositiveUpper U)
    (hMlast : M last last = 1) (hUlast : U last last = 1)
    (ha : Admissible last M) (hne : M ≠ 1) (d : ι → ℝ) :
    M * U ≠ U * Matrix.diagonal d := by
  intro he
  have hd : d last = 1 := by
    have h := congrArg (fun A : Matrix ι ι ℝ ↦ A last last) he
    simpa [upper_mul_diag hM hU last, Matrix.mul_diagonal, hMlast, hUlast] using h.symm
  obtain ⟨r, hr, hrow⟩ := ha.resolve_left hne
  have hs (k : ι) :
      M r k * U k last = (1 : Matrix ι ι ℝ) r k * U k last +
        if k = last then M r last - (1 : Matrix ι ι ℝ) r last else 0 := by
    by_cases hk : k = last
    · subst k
      simp only [hUlast, mul_one, if_true]
      ring
    · have hm : M r k = (1 : Matrix ι ι ℝ) r k := by
        by_contra hnk
        exact (hrow r k hnk).elim (lt_irrefl r) (fun h ↦ hk h.2)
      simp [hm, hk]
  have hh := congrArg (fun A : Matrix ι ι ℝ ↦ A r last) he
  change (M * U) r last = (U * Matrix.diagonal d) r last at hh
  rw [Matrix.mul_apply, Finset.sum_congr rfl (fun k _ ↦ hs k), Finset.sum_add_distrib,
    ← Matrix.mul_apply, one_mul, Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    Matrix.mul_diagonal, hd, mul_one] at hh
  exact hr (by linarith)

lemma affine_block_mul {ι : Type} [Fintype ι]
    (A B : Matrix ι ι ℝ) (u v : Matrix ι Unit ℝ) :
    fromBlocks A u 0 (1 : Matrix Unit Unit ℝ) * fromBlocks B v 0 1 =
      fromBlocks (A * B) (A * v + u) 0 1 := by
  rw [Matrix.fromBlocks_multiply]
  simp

set_option maxHeartbeats 1000000 in
lemma embed_with (n : ℕ) (G : Set (Matrix (Fin n) (Fin n) ℝ))
    (hG : ∀ A ∈ G, PositiveUpper A) : EmbedsAdmissibly n G := by
  obtain ⟨ι, f, l, ⟨ρ⟩⟩ := haveAffine n
  let : Fintype ι := f
  let : LinearOrder ι := l
  let φ (A) : Matrix (ι ⊕ₗ Unit) (ι ⊕ₗ Unit) ℝ := fromBlocks (ρ.lin A) (ρ.col A) 0 1
  have hone : φ 1 = 1 := by
    simp [φ, ρ.lin_one, ρ.col_one, Matrix.fromBlocks_one]
    rfl
  have hmul (A B) (hA : PositiveUpper A) (hB : PositiveUpper B) :
      φ (A * B) = φ A * φ B := by
    let P : Matrix (ι ⊕ₗ Unit) (ι ⊕ₗ Unit) ℝ :=
      fromBlocks (ρ.lin A * ρ.lin B) (ρ.lin A * ρ.col B + ρ.col A) 0 1
    have hP : φ (A * B) = P := by
      simp [φ, P, ρ.lin_mul A B hA hB, ρ.col_mul A B hA hB]
      rfl
    exact hP.trans (affine_block_mul (ρ.lin A) (ρ.lin B) (ρ.col A) (ρ.col B)).symm
  have hpos (A) (hA : PositiveUpper A) : PositiveUpper (φ A) :=
    upper_blocks (ι := ι) (κ := Unit) (ρ.upper A hA) pos_one _
  have hId : (1 : Matrix (ι ⊕ₗ Unit) (ι ⊕ₗ Unit) ℝ) =
      fromBlocks (1 : Matrix ι ι ℝ) 0 0 (1 : Matrix Unit Unit ℝ) := Matrix.fromBlocks_one.symm
  have hAd (A) (hA : PositiveUpper A) : Admissible (Sum.inrₗ ()) (φ A) := by
    by_cases hEq : A = 1
    · exact Or.inl (hEq ▸ hone)
    obtain ⟨r, hr, hlin, hcol⟩ := ρ.leading A hA hEq
    refine Or.inr ⟨Sum.inlₗ r, ?_, ?_⟩
    · rw [hId]; exact hr
    · intro i j hij
      rw [hId] at hij
      change ι ⊕ Unit at i j
      cases i with
      | inl i =>
        by_cases hi : i < r
        · exact Or.inl (Sum.Lex.inl_lt_inl_iff.mpr hi)
        · cases j with
          | inl j => exact (hij (hlin i (le_of_not_gt hi) j)).elim
          | inr j =>
            cases j
            have hir : i = r := by
              by_contra hne
              have hz := hcol i (lt_of_le_of_ne (le_of_not_gt hi) (Ne.symm hne))
              exact hij hz
            exact Or.inr ⟨congrArg Sum.inlₗ hir, rfl⟩
      | inr u =>
        exact (hij (by cases j <;> rfl)).elim
  let m := Fintype.card ι
  let e : (ι ⊕ₗ Unit) ≃o Fin (m + 1) :=
    (Fintype.orderIsoFinOfCardEq (ι ⊕ₗ Unit) (k := m + 1)
      (by change Fintype.card (ι ⊕ Unit) = m + 1; simp [m])).symm
  have elast : e (Sum.inrₗ ()) = Fin.last m := by
    apply le_antisymm (Fin.le_last _)
    rw [← e.apply_symm_apply (Fin.last m), e.le_iff_le]
    generalize e.symm (Fin.last m) = r
    change ι ⊕ Unit at r
    cases r with
    | inl i => exact (Sum.Lex.inl_lt_inr _ _).le
    | inr u => cases u; exact le_rfl
  let E := Matrix.reindexAlgEquiv ℝ ℝ e.toEquiv
  let ψ := E ∘ φ
  have hentry (A) (i j : Fin (m + 1)) :
      ψ A i j = φ A (e.symm i) (e.symm j) := rfl
  have hident (i j : Fin (m + 1)) : (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) i j =
        (1 : Matrix (ι ⊕ₗ Unit) (ι ⊕ₗ Unit) ℝ) (e.symm i) (e.symm j) := by
    simp [Matrix.one_apply]
  refine ⟨m, ψ, ?_, ?_, ?_, ?_⟩
  · intro A hA B hB heq
    apply ρ.inj (hG A hA) (hG B hB)
    have hφ : φ A = φ B := E.injective heq
    ext i j
    exact congrArg (fun M : Matrix (ι ⊕ₗ Unit) (ι ⊕ₗ Unit) ℝ ↦ M (Sum.inlₗ i) (Sum.inrₗ j)) hφ
  · simp [ψ, hone]
  · intro A hA B hB
    simp [ψ, hmul A B (hG A hA) (hG B hB)]
  · intro A hA
    have hPA := hpos A (hG A hA)
    have hψ : PositiveUpper (ψ A) :=
      ⟨fun i j h ↦ hPA.1 _ _ (e.symm.strictMono h), fun i ↦ hPA.2 _⟩
    have hlast : e.symm (Fin.last m) = Sum.inrₗ () := by rw [← elast]; simp
    have hψlast : ψ A (Fin.last m) (Fin.last m) = 1 := by rw [hentry, hlast]; rfl
    have ha : Admissible (Fin.last m) (ψ A) := by
      rcases hAd A (hG A hA) with hφ | ⟨r, hr, hs⟩
      · exact Or.inl (by simp [ψ, hφ])
      · refine Or.inr ⟨e r, ?_, ?_⟩
        · rw [hentry, hident, hlast, e.symm_apply_apply]
          exact hr
        · intro i j hij
          rw [hentry, hident] at hij
          rcases hs _ _ hij with hlt | ⟨hir, hj⟩
          · exact Or.inl (by simpa using e.strictMono hlt)
          · exact Or.inr ⟨by simpa using congrArg e hir, by simpa [elast] using congrArg e hj⟩
    refine ⟨hψ, hψlast, ha, ?_⟩
    intro hn U hU hUlast d
    have hψne : ψ A ≠ 1 := by
      intro h
      have hh : φ A = φ 1 := E.injective (by simpa [ψ, hone] using h)
      apply hn
      apply ρ.inj (hG A hA) pos_one
      ext i j
      exact congrArg (fun M : Matrix (ι ⊕ₗ Unit) (ι ⊕ₗ Unit) ℝ ↦ M (Sum.inlₗ i) (Sum.inrₗ j)) hh
    exact no_diagonal_conjugate hψ hU hψlast hUlast ha hψne d

end BorelAffine

open BorelAffine

theorem OMA.solution : type_of% @OMA.S_mo_93091.main :=
  ⟨fun _n ↦ embed_with _ _ (fun _ h ↦ h.1), fun _n ↦ embed_with _ _ (fun _ h ↦ h)⟩
