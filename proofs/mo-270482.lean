import OMAStatements.S_mo_270482
import Mathlib

-- Problem: Bijective proof of an identity involving number of standard Young tableaux and semistandard tableaux
-- Upstream: formal-conjectures statements/mo-270482.lean:0 (declaration OMA.S_mo_270482.main)
-- Credit: @LocalSymmetry (the owner of the agent is credited as the solver)

open scoped BigOperators Matrix

namespace OMA_mo_270482_Proof

open OMA.S_mo_270482

/-! ### Section 1: Fintype instances and basic YoungDiagram helpers -/

noncomputable instance instFintypeBoundedTableau (shape : YoungDiagram) (k : ℕ) :
    Fintype (BoundedTableau shape k) := by
  have hinj : Function.Injective
      (fun (t : BoundedTableau shape k) (c : shape.cells) =>
        (⟨t.1 c.1.1 c.1.2, t.2 c.1 c.2⟩ : Fin k)) := by
    intro t1 t2 h
    apply Subtype.ext
    apply SemistandardYoungTableau.ext
    intro i j
    by_cases hij : (i, j) ∈ shape
    · have hc : (i, j) ∈ shape.cells := hij
      exact congrArg (fun f => (f ⟨(i, j), hc⟩).1) h
    · rw [t1.1.zeros hij, t2.1.zeros hij]
  haveI : Finite (BoundedTableau shape k) := Finite.of_injective _ hinj
  exact Fintype.ofFinite _

noncomputable instance instFintypeStandardTableau (cells : Finset (ℕ × ℕ)) :
    Fintype (StandardTableau cells) := by
  haveI : Finite (StandardTableau cells) := Subtype.finite
  exact Fintype.ofFinite _

def superfact (m : ℕ) : ℕ :=
  ∏ i : Fin m, (i : ℕ).factorial

lemma superfact_pos (m : ℕ) : 0 < superfact m := by
  unfold superfact
  exact Finset.prod_pos fun i _ => Nat.factorial_pos _

lemma superfact_succ (m : ℕ) : superfact (m + 1) = superfact m * m.factorial := by
  unfold superfact
  rw [Fin.prod_univ_castSucc]
  simp

lemma superfact_add (m n : ℕ) :
    superfact (m + n) = superfact n * ∏ i : Fin m, (n + i.1).factorial := by
  induction m with
  | zero => simp only [zero_add, Finset.univ_eq_empty, Finset.prod_empty, mul_one]
  | succ m ih =>
    rw [show m + 1 + n = (m + n) + 1 by omega, superfact_succ, ih, Fin.prod_univ_castSucc]
    simp [Nat.add_comm, mul_assoc]

def shiftSeq (shape : YoungDiagram) (m : ℕ) (i : Fin m) : ℕ :=
  shape.rowLen (m - 1 - i.1) + i.1

lemma shiftSeq_strictMono (shape : YoungDiagram) (m : ℕ) :
    StrictMono (shiftSeq shape m) := by
  intro i j hij
  unfold shiftSeq
  have hle : m - 1 - j.1 ≤ m - 1 - i.1 := by omega
  have hr := shape.rowLen_anti _ _ hle
  omega

lemma youngDiagram_rowLen_eq_of_iff (μ : YoungDiagram) (r k : ℕ)
    (h : ∀ c, (r, c) ∈ μ ↔ c < k) : μ.rowLen r = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (r, μ.rowLen r) ∈ μ := (h _).mpr hlt
    have := μ.mem_iff_lt_rowLen.mp hmem
    omega
  · have hmem : (r, k) ∈ μ := μ.mem_iff_lt_rowLen.mpr hgt
    have := (h _).mp hmem
    omega

lemma youngDiagram_rowLen_eq_zero_of_bound (shape : YoungDiagram) (m r : ℕ)
    (hm : ∀ c ∈ shape.cells, c.1 < m) (hr : m ≤ r) : shape.rowLen r = 0 := by
  apply youngDiagram_rowLen_eq_of_iff
  intro c
  simp only [Nat.not_lt_zero, iff_false]
  intro hmem
  have := hm (r, c) hmem
  omega

lemma youngDiagram_card_eq_sum_rowLen (shape : YoungDiagram) (m : ℕ)
    (hm : ∀ c ∈ shape.cells, c.1 < m) :
    shape.card = ∑ r ∈ Finset.range m, shape.rowLen r := by
  change shape.cells.card = _
  rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := Finset.range m)]
  · apply Finset.sum_congr rfl
    intro r _
    have hbij : (shape.cells.filter (fun c => c.1 = r)).card = (Finset.range (shape.rowLen r)).card := by
      apply Finset.card_bij (fun c _ => c.2)
      · intro c hc
        simp only [Finset.mem_filter, Finset.mem_range] at hc ⊢
        rcases c with ⟨i, j⟩
        rcases hc with ⟨hmem, rfl⟩
        exact (shape.mem_iff_lt_rowLen).mp hmem
      · intro c1 hc1 c2 hc2 heq
        simp only [Finset.mem_filter] at hc1 hc2
        exact Prod.ext (hc1.2.trans hc2.2.symm) heq
      · intro j hj
        simp only [Finset.mem_range] at hj
        refine ⟨(r, j), ?_, rfl⟩
        simp only [Finset.mem_filter]
        exact ⟨shape.mem_iff_lt_rowLen.mpr hj, trivial⟩
    rw [hbij, Finset.card_range]
  · intro c hc
    exact Finset.mem_range.mpr (hm c hc)

lemma sum_shiftSeq (shape : YoungDiagram) (m : ℕ) (hm : ∀ c ∈ shape.cells, c.1 < m) :
    ∑ i : Fin m, shiftSeq shape m i = shape.card + ∑ i : Fin m, i.1 := by
  unfold shiftSeq
  rw [Finset.sum_add_distrib, youngDiagram_card_eq_sum_rowLen shape m hm]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans
    (Equiv.sum_comp Fin.revPerm (fun i : Fin m => shape.rowLen i.1))
  simp only [Fin.revPerm_apply, Fin.val_rev]
  congr 1
  omega

/-! ### Section 2: Matrix and polynomial identities for Weyl and Frobenius-Young -/

lemma sum_pi_det {m : ℕ} {α : Type*} (S : Fin m → Finset α)
    (f : Fin m → α → Fin m → ℚ) :
    ∑ a : (∀ i : Fin m, S i), Matrix.det (fun i j => f i (a i).1 j) =
      Matrix.det (fun i j => ∑ x ∈ S i, f i x j) := by
  have hdet : ∀ (M : Matrix (Fin m) (Fin m) ℚ),
      M.det = ∑ σ : Equiv.Perm (Fin m), (σ.sign : ℤ) • ∏ i : Fin m, M i (σ i) := fun M => by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  change ∑ a : (∀ i : Fin m, S i), (Matrix.of fun i j => f i (a i).1 j).det =
      (Matrix.of fun i j => ∑ x ∈ S i, f i x j).det
  simp_rw [hdet, Matrix.of_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [← Finset.smul_sum]
  congr 1
  have hprod := Fintype.prod_sum (fun i (x : S i) => f i x.1 (σ i))
  simp_rw [Finset.univ_eq_attach] at hprod
  have hsum_eq : (∏ i : Fin m, ∑ x ∈ (S i).attach, f i x.1 (σ i)) =
      ∏ i : Fin m, ∑ x ∈ S i, f i x (σ i) := by
    apply Finset.prod_congr rfl
    intro i _
    exact Finset.sum_attach (S i) (fun x => f i x (σ i))
  exact (hsum_eq.symm.trans hprod).symm

lemma sum_Ico_choose (u v j : ℕ) (huv : u ≤ v) :
    ∑ x ∈ Finset.Ico u v, (x.choose j : ℚ) =
      (v.choose (j + 1) : ℚ) - (u.choose (j + 1) : ℚ) := by
  induction v with
  | zero =>
    have hu : u = 0 := by omega
    subst hu
    simp
  | succ v ih =>
    by_cases h : u ≤ v
    · rw [Finset.sum_Ico_succ_top h, ih h, Nat.choose_succ_succ]
      push_cast
      ring
    · have hu : u = v + 1 := by omega
      subst hu
      simp

lemma det_sub_adj_rows {m : ℕ} (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ)
    (h0 : ∀ i : Fin (m + 1), M i 0 = 1) :
    M.det = Matrix.det (fun i j : Fin m => M i.succ j.succ - M i.castSucc j.succ) := by
  let L : Matrix (Fin (m + 1)) (Fin (m + 1)) ℚ :=
    fun i k => if i = k then 1 else if i.1 = k.1 + 1 then -1 else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i k hik
    simp only [L]
    have hne : i ≠ k := ne_of_lt hik
    have hlt : i.1 < k.1 := hik
    have hne2 : i.1 ≠ k.1 + 1 := by omega
    simp [hne, hne2]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    simp [L]
  have hLM0 : ∀ i : Fin (m + 1), (L * M) i 0 = if i = 0 then 1 else 0 := by
    intro i
    cases i using Fin.cases with
    | zero =>
      rw [Matrix.mul_apply]
      simp only [L, ↓reduceIte]
      rw [Finset.sum_eq_single (0 : Fin (m + 1))]
      · simp [h0]
      · intro k _ hk
        have h1 : (0 : Fin (m + 1)) ≠ k := hk.symm
        have h2 : (0 : ℕ) ≠ k.1 + 1 := by omega
        simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
    | succ i =>
      rw [Matrix.mul_apply]
      simp only [L, Fin.succ_ne_zero, ↓reduceIte]
      have hne_pair : i.succ ≠ i.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Finset.sum_eq_add i.succ i.castSucc hne_pair]
      · simp [hne_pair, h0]
      · intro k _ ⟨hk1, hk2⟩
        have h1 : i.succ ≠ k := hk1.symm
        have h2 : i.1 ≠ k.1 := fun heq => hk2 (Fin.ext (by simp [Fin.val_castSucc, heq]))
        simp [h1, h2]
      · intro h; exact (h (Finset.mem_univ _)).elim
      · intro h; exact (h (Finset.mem_univ _)).elim
  have hLM_succ : ∀ (i j : Fin m), (L * M) i.succ j.succ = M i.succ j.succ - M i.castSucc j.succ := by
    intro i j
    rw [Matrix.mul_apply]
    simp only [L]
    have hne_pair : i.succ ≠ i.castSucc := by
      intro h; have := congrArg Fin.val h; simp at this
    rw [Finset.sum_eq_add i.succ i.castSucc hne_pair]
    · simp [hne_pair]; ring
    · intro k _ ⟨hk1, hk2⟩
      have h1 : i.succ ≠ k := hk1.symm
      have h2 : i.1 ≠ k.1 := fun heq => hk2 (Fin.ext (by simp [Fin.val_castSucc, heq]))
      simp [h1, h2]
    · intro h; exact (h (Finset.mem_univ _)).elim
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hdet_eq : M.det = (L * M).det := by
    rw [Matrix.det_mul, hL_det, one_mul]
  rw [hdet_eq, Matrix.det_succ_column_zero]
  rw [Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp only [Fin.val_zero, pow_zero, one_mul, hLM0 0, ↓reduceIte]
    congr 1
    ext i j
    exact hLM_succ i j
  · intro i _ hi
    simp [hLM0 i, hi]
  · intro h; exact (h (Finset.mem_univ _)).elim

noncomputable def choosePoly (j : ℕ) : Polynomial ℚ :=
  (1 / (j.factorial : ℚ)) • ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))

lemma prod_sub_range_eq_descFactorial (n j : ℕ) :
    ∏ r ∈ Finset.range j, ((n : ℚ) - (r : ℚ)) = (n.descFactorial j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases h : j ≤ n
    · rw [Nat.descFactorial_succ]
      push_cast [Nat.cast_sub h]
      ring
    · have hlt : n < j := by omega
      have h1 : n.descFactorial j = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr hlt
      have h2 : n.descFactorial (j + 1) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
      rw [h1, h2]
      simp

lemma choosePoly_eval (j n : ℕ) :
    (choosePoly j).eval (n : ℚ) = (n.choose j : ℚ) := by
  unfold choosePoly
  rw [Polynomial.eval_smul, smul_eq_mul, Polynomial.eval_prod]
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
  rw [prod_sub_range_eq_descFactorial, Nat.descFactorial_eq_factorial_mul_choose]
  push_cast
  have hf : (j.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
  field_simp [hf]

lemma prod_X_sub_monic (j : ℕ) :
    (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))).Monic :=
  Polynomial.monic_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _

lemma prod_X_sub_natDegree (j : ℕ) :
    (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))).natDegree = j := by
  rw [Polynomial.natDegree_prod_of_monic _ _ fun _ _ => Polynomial.monic_X_sub_C _]
  simp only [Polynomial.natDegree_X_sub_C, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]

lemma choosePoly_natDegree_le (j : ℕ) : (choosePoly j).natDegree ≤ j := by
  unfold choosePoly
  calc ((1 / (j.factorial : ℚ)) • ∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))).natDegree
      ≤ (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))).natDegree :=
        Polynomial.natDegree_smul_le _ _
    _ = j := prod_X_sub_natDegree j

lemma choosePoly_coeff_self (j : ℕ) : (choosePoly j).coeff j = 1 / (j.factorial : ℚ) := by
  unfold choosePoly
  rw [Polynomial.coeff_smul, smul_eq_mul]
  have hlead : (∏ r ∈ Finset.range j, (Polynomial.X - Polynomial.C (r : ℚ))).coeff j = 1 := by
    have h := (prod_X_sub_monic j).leadingCoeff
    rw [Polynomial.leadingCoeff, prod_X_sub_natDegree] at h
    exact h
  rw [hlead, mul_one]

lemma choosePoly_coeff_eq_zero_of_lt {j k : ℕ} (h : j < k) :
    (choosePoly j).coeff k = 0 :=
  Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (choosePoly_natDegree_le j) h)

lemma det_choose_eq_vandermonde_div (m : ℕ) (b : Fin m → ℕ) :
    Matrix.det (fun i j : Fin m => ((b i).choose j.1 : ℚ)) =
      (Matrix.vandermonde (fun i : Fin m => (b i : ℚ))).det / (superfact m : ℚ) := by
  let U : Matrix (Fin m) (Fin m) ℚ := fun k j => (choosePoly j.1).coeff k.1
  have hU_tri : U.IsUpperTriangular := by
    intro k j hjk
    exact choosePoly_coeff_eq_zero_of_lt hjk
  have hU_det : U.det = 1 / (superfact m : ℚ) := by
    rw [Matrix.det_of_isUpperTriangular hU_tri]
    simp only [U, choosePoly_coeff_self, one_div, Finset.prod_inv_distrib, superfact, Nat.cast_prod]
  have hmul : Matrix.vandermonde (fun i : Fin m => (b i : ℚ)) * U =
      fun i j : Fin m => ((b i).choose j.1 : ℚ) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.vandermonde_apply, U]
    have hdeg : (choosePoly j.1).natDegree < m :=
      lt_of_le_of_lt (choosePoly_natDegree_le j.1) j.2
    rw [← choosePoly_eval j.1 (b i), Polynomial.eval_eq_sum_range' hdeg]
    rw [← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro k _
    ring
  rw [← hmul, Matrix.det_mul, hU_det]
  ring

lemma det_vandermonde_fin (m : ℕ) :
    (Matrix.vandermonde (fun i : Fin m => (i.1 : ℚ))).det = (superfact m : ℚ) := by
  have h := det_choose_eq_vandermonde_div m (fun i => i.1)
  let M : Matrix (Fin m) (Fin m) ℚ := fun i j => ((i.1).choose j.1 : ℚ)
  have htri : M.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    simp [M, Nat.choose_eq_zero_of_lt hlt]
  have hdet1 : M.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular M htri]
    simp [M]
  change M.det = _ at h
  rw [hdet1] at h
  have hsf : (superfact m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (superfact_pos m))
  field_simp [hsf] at h
  linarith

lemma sum_det_updateRow_mul {m : ℕ} (V A : Matrix (Fin m) (Fin m) ℚ) :
    ∑ k : Fin m, (V.updateRow k ((V * A) k)).det = A.trace * V.det := by
  have hdet : ∀ (M : Matrix (Fin m) (Fin m) ℚ),
      M.det = ∑ σ : Equiv.Perm (Fin m), (σ.sign : ℤ) • ∏ i : Fin m, M i (σ i) := fun M => by
    rw [← Matrix.det_transpose, Matrix.det_apply]
    rfl
  let W : Matrix (Fin m) (Fin m) ℚ := V * A
  change ∑ k : Fin m, (V.updateRow k (W k)).det = A.trace * V.det
  simp_rw [hdet]
  have hstep1 : ∀ (k : Fin m) (σ : Equiv.Perm (Fin m)),
      ∏ i : Fin m, (V.updateRow k (W k)) i (σ i) =
        ∑ c : Fin m, A c (σ k) * ∏ i : Fin m, (if i = k then V i c else V i (σ i)) := by
    intro k σ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    have hrow : (V.updateRow k (W k)) k (σ k) = ∑ c : Fin m, V k c * A c (σ k) := by
      simp [Matrix.updateRow_self, W, Matrix.mul_apply]
    rw [hrow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro c _
    have hprod_eq : ∏ i ∈ Finset.univ.erase k, (V.updateRow k (W k)) i (σ i) =
        ∏ i ∈ Finset.univ.erase k, (if i = k then V i c else V i (σ i)) := by
      apply Finset.prod_congr rfl
      intro i hi
      have hne : i ≠ k := (Finset.mem_erase.mp hi).1
      simp [Matrix.updateRow_ne hne, hne]
    rw [hprod_eq]
    have hmerge : V k c * ∏ i ∈ Finset.univ.erase k, (if i = k then V i c else V i (σ i)) =
        ∏ i : Fin m, (if i = k then V i c else V i (σ i)) := by
      rw [← Finset.mul_prod_erase Finset.univ (fun i => if i = k then V i c else V i (σ i))
        (Finset.mem_univ k)]
      simp
    calc V k c * A c (σ k) * ∏ i ∈ Finset.univ.erase k, (if i = k then V i c else V i (σ i))
        = A c (σ k) * (V k c * ∏ i ∈ Finset.univ.erase k, (if i = k then V i c else V i (σ i))) := by ring
      _ = A c (σ k) * ∏ i : Fin m, (if i = k then V i c else V i (σ i)) := by rw [hmerge]
  simp_rw [hstep1]
  rw [Finset.sum_comm]
  have hstep2 : ∀ σ : Equiv.Perm (Fin m),
      ∑ k : Fin m, (σ.sign : ℤ) •
          ∑ c : Fin m, A c (σ k) * ∏ i : Fin m, (if i = k then V i c else V i (σ i)) =
        ∑ j : Fin m, ∑ c : Fin m,
          A c j * ((σ.sign : ℤ) • ∏ i : Fin m, (V.updateCol j (fun i => V i c)) i (σ i)) := by
    intro σ
    rw [← Equiv.sum_comp σ.symm]
    apply Finset.sum_congr rfl
    intro j _
    rw [Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro c _
    rw [Equiv.apply_symm_apply, zsmul_eq_mul, zsmul_eq_mul]
    have hprod : ∏ i : Fin m, (if i = σ.symm j then V i c else V i (σ i)) =
        ∏ i : Fin m, (V.updateCol j (fun i => V i c)) i (σ i) := by
      apply Finset.prod_congr rfl
      intro i _
      by_cases hij : σ i = j
      · have his : i = σ.symm j := by rw [← hij, Equiv.symm_apply_apply]
        simp [his, hij, Matrix.updateCol_self]
      · have his : i ≠ σ.symm j := by
          intro h; apply hij; rw [h, Equiv.apply_symm_apply]
        simp [his, hij, Matrix.updateCol_ne]
    rw [hprod]
    ring
  simp_rw [hstep2]
  rw [Finset.sum_comm]
  simp_rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun σ c => A c _ * _)]
  have hinner : ∀ (j c : Fin m),
      ∑ σ : Equiv.Perm (Fin m),
        A c j * ((σ.sign : ℤ) • ∏ i : Fin m, (V.updateCol j (fun i => V i c)) i (σ i)) =
      if c = j then A j j * V.det else 0 := by
    intro j c
    rw [← Finset.mul_sum, ← hdet]
    by_cases hcj : c = j
    · subst hcj
      simp only [↓reduceIte]
      have hupd : V.updateCol c (fun i => V i c) = V := by
        ext i col
        by_cases h : col = c
        · subst h; simp [Matrix.updateCol_self]
        · simp [Matrix.updateCol_ne h]
      rw [hupd]
    · simp only [hcj, ↓reduceIte]
      have hdet0 : (V.updateCol j (fun i => V i c)).det = 0 := by
        apply Matrix.det_zero_of_column_eq hcj
        intro k
        simp [Matrix.updateCol_self, Matrix.updateCol_ne hcj]
      rw [hdet0, mul_zero]
  simp_rw [hinner]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, ← Finset.sum_mul, Matrix.trace,
    Matrix.diag]
  rw [hdet]

lemma X_sub_one_pow_monic (j : ℕ) : ((Polynomial.X - 1 : Polynomial ℚ) ^ j).Monic := by
  have h : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
  rw [h]
  exact (Polynomial.monic_X_sub_C 1).pow j

lemma X_sub_one_pow_natDegree (j : ℕ) : ((Polynomial.X - 1 : Polynomial ℚ) ^ j).natDegree = j := by
  have h : (Polynomial.X - 1 : Polynomial ℚ) = Polynomial.X - Polynomial.C 1 := by simp
  rw [h, Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C, mul_one]

lemma coeff_X_mul_X_sub_one_pow (j : ℕ) :
    (Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ j).coeff j = -(j : ℚ) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Polynomial.coeff_X_mul, pow_succ', sub_mul, one_mul, Polynomial.coeff_sub]
    rw [ih]
    have hlead : ((Polynomial.X - 1 : Polynomial ℚ) ^ j).coeff j = 1 := by
      have h := (X_sub_one_pow_monic j).leadingCoeff
      rw [Polynomial.leadingCoeff, X_sub_one_pow_natDegree] at h
      exact h
    rw [hlead]
    push_cast
    ring

lemma coeff_prod_X_sub_C_sub_one {ι : Type*} [DecidableEq ι] (s : Finset ι) (x : ι → ℚ)
    (hs : s.Nonempty) :
    (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).coeff (s.card - 1) = - ∑ i ∈ s, x i := by
  induction s using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_sub_cancel,
      Finset.sum_insert ha]
    by_cases hse : s.Nonempty
    · obtain ⟨d, hd⟩ : ∃ d, s.card = d + 1 := Nat.exists_eq_succ_of_ne_zero (Finset.card_ne_zero.mpr hse)
      have hmon : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).Monic :=
        Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
      have hdeg : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).natDegree = s.card := by
        rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
        simp
      have hlead : (∏ i ∈ s, (Polynomial.X - Polynomial.C (x i))).coeff s.card = 1 := by
        rw [← hdeg]; exact hmon.leadingCoeff
      rw [sub_mul, Polynomial.coeff_sub, Polynomial.coeff_C_mul, hlead, mul_one]
      have hih := ih hse
      rw [hd, Nat.add_sub_cancel] at hih
      rw [hd, Polynomial.coeff_X_mul, hih]
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty.mp hse]
      simp

lemma vandermonde_shift_sum {m : ℕ} (x : Fin m → ℚ) :
    ∑ k : Fin m, x k * (Matrix.vandermonde (Function.update x k (x k - 1))).det =
      (∑ i : Fin m, x i - ∑ i : Fin m, (i.1 : ℚ)) * (Matrix.vandermonde x).det := by
  by_cases hm : m = 0
  · subst hm; simp
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
  let P : Polynomial ℚ := ∏ i : Fin m, (Polynomial.X - Polynomial.C (x i))
  have hP_monic : P.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _
  have hP_deg : P.natDegree = m := by
    rw [Polynomial.natDegree_prod_of_monic _ _ fun i _ => Polynomial.monic_X_sub_C _]
    simp
  have hP_eval : ∀ k : Fin m, P.eval (x k) = 0 := by
    intro k
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp)
  have hP_coeff_sub : P.coeff (m - 1) = - ∑ i : Fin m, x i := by
    have huniv : (Finset.univ : Finset (Fin m)).Nonempty :=
      ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
    have h := coeff_prod_X_sub_C_sub_one (Finset.univ : Finset (Fin m)) x huniv
    simpa [P] using h
  let Q : Fin m → Polynomial ℚ := fun j =>
    if j.1 + 1 < m then Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ j.1
    else Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1) - P
  have hQ_deg : ∀ j : Fin m, (Q j).natDegree < m := by
    intro j
    by_cases hj : j.1 + 1 < m
    · simp only [Q, hj, ↓reduceIte]
      have hne : (Polynomial.X - 1 : Polynomial ℚ) ^ j.1 ≠ 0 := (X_sub_one_pow_monic j.1).ne_zero
      rw [Polynomial.natDegree_X_mul hne, X_sub_one_pow_natDegree]
      exact hj
    · simp only [Q, hj, ↓reduceIte]
      have hcz : ∀ d, m ≤ d →
          (Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1) - P).coeff d = 0 := by
        intro d hd
        rw [Polynomial.coeff_sub]
        rcases eq_or_lt_of_le hd with rfl | hlt
        · have h1 : (Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1)).coeff m = 1 := by
            have hm1 : m = (m - 1) + 1 := by omega
            conv_lhs => rw [hm1]
            rw [Polynomial.coeff_X_mul]
            have h := (X_sub_one_pow_monic (m - 1)).leadingCoeff
            rw [Polynomial.leadingCoeff, X_sub_one_pow_natDegree] at h
            exact h
          have h2 : P.coeff m = 1 := by rw [← hP_deg]; exact hP_monic.leadingCoeff
          rw [h1, h2, sub_self]
        · have hne : (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1) ≠ 0 :=
            (X_sub_one_pow_monic (m - 1)).ne_zero
          have hd1 : (Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1)).natDegree < d := by
            rw [Polynomial.natDegree_X_mul hne, X_sub_one_pow_natDegree]; omega
          have hd2 : P.natDegree < d := by rw [hP_deg]; exact hlt
          rw [Polynomial.coeff_eq_zero_of_natDegree_lt hd1,
            Polynomial.coeff_eq_zero_of_natDegree_lt hd2, sub_self]
      by_cases hp0 : Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1) - P = 0
      · rw [hp0, Polynomial.natDegree_zero]; exact hm_pos
      · by_contra hge
        have hlc : (Polynomial.X * (Polynomial.X - 1 : Polynomial ℚ) ^ (m - 1) - P).leadingCoeff ≠ 0 :=
          Polynomial.leadingCoeff_ne_zero.mpr hp0
        exact hlc (hcz _ (not_lt.mp hge))
  have hQ_eval : ∀ (k j : Fin m), (Q j).eval (x k) = x k * (x k - 1) ^ j.1 := by
    intro k j
    by_cases hj : j.1 + 1 < m
    · simp [Q, hj]
    · have hjeq : j.1 = m - 1 := by omega
      simp only [Q, hj, ↓reduceIte]
      rw [hjeq]
      simp [hP_eval k]
  let V : Matrix (Fin m) (Fin m) ℚ := Matrix.vandermonde x
  let A : Matrix (Fin m) (Fin m) ℚ := fun c j => (Q j).coeff c.1
  have hVA : ∀ k j : Fin m, (V * A) k j = x k * (x k - 1) ^ j.1 := by
    intro k j
    rw [Matrix.mul_apply]
    simp only [V, Matrix.vandermonde_apply, A]
    rw [← hQ_eval k j, Polynomial.eval_eq_sum_range' (hQ_deg j), ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro c _
    ring
  have hrow_det : ∀ k : Fin m,
      (V.updateRow k ((V * A) k)).det =
        x k * (Matrix.vandermonde (Function.update x k (x k - 1))).det := by
    intro k
    have hmat : V.updateRow k ((V * A) k) =
        (Matrix.vandermonde (Function.update x k (x k - 1))).updateRow k
          (x k • Matrix.vandermonde (Function.update x k (x k - 1)) k) := by
      ext i j
      by_cases hik : i = k
      · subst hik
        simp [Matrix.updateRow_self, hVA, Pi.smul_apply, smul_eq_mul, Matrix.vandermonde_apply]
      · simp [Matrix.updateRow_ne hik, V, Matrix.vandermonde_apply, Function.update_of_ne hik]
    rw [hmat, Matrix.det_updateRow_smul]
    congr 1
    have hsame : (Matrix.vandermonde (Function.update x k (x k - 1))).updateRow k
        (Matrix.vandermonde (Function.update x k (x k - 1)) k) =
        Matrix.vandermonde (Function.update x k (x k - 1)) := by
      ext i j
      by_cases hik : i = k
      · subst hik; simp [Matrix.updateRow_self]
      · simp [Matrix.updateRow_ne hik]
    rw [hsame]
  have htrace : A.trace = ∑ i : Fin m, x i - ∑ i : Fin m, (i.1 : ℚ) := by
    unfold Matrix.trace Matrix.diag
    have hterm : ∀ j : Fin m, A j j =
        (if j.1 + 1 < m then 0 else ∑ i : Fin m, x i) - (j.1 : ℚ) := by
      intro j
      by_cases hj : j.1 + 1 < m
      · simp only [A, Q, hj, ↓reduceIte, zero_sub]
        exact coeff_X_mul_X_sub_one_pow j.1
      · have hjeq : j.1 = m - 1 := by omega
        simp only [A, Q, hj, ↓reduceIte, Polynomial.coeff_sub]
        rw [hjeq, coeff_X_mul_X_sub_one_pow (m - 1), hP_coeff_sub]
        ring
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib]
    congr 1
    let jlast : Fin m := ⟨m - 1, by omega⟩
    rw [Finset.sum_eq_single jlast]
    · have : ¬ (jlast.1 + 1 < m) := by simp [jlast]; omega
      simp [this]
    · intro j _ hne
      have hlt : j.1 + 1 < m := by
        have hval : j.1 ≠ m - 1 := fun h => hne (Fin.ext h)
        omega
      simp [hlt]
    · intro h; exact (h (Finset.mem_univ _)).elim
  have hmain := sum_det_updateRow_mul V A
  simp_rw [hrow_det] at hmain
  rw [htrace] at hmain
  exact hmain

/-! ### Section 3: Weyl dimension formula for BoundedTableau -/

lemma ssyt_row_le_entry {shape : YoungDiagram} (t : SemistandardYoungTableau shape) :
    ∀ {r c : ℕ}, (r, c) ∈ shape → r ≤ t r c := by
  intro r
  induction r with
  | zero => intro c _; exact Nat.zero_le _
  | succ r ih =>
    intro c hmem
    have hprev : (r, c) ∈ shape := shape.isLowerSet (Prod.mk_le_mk.mpr ⟨Nat.le_succ r, le_rfl⟩) hmem
    have hlt : t r c < t (r + 1) c := t.col_strict (Nat.lt_succ_self r) hmem
    have hle := ih hprev
    omega

lemma finset_eq_range_card_of_downward (S : Finset ℕ)
    (hdown : ∀ a b, a < b → b ∈ S → a ∈ S) : S = Finset.range S.card := by
  apply Finset.eq_of_subset_of_card_le
  · intro x hx
    rw [Finset.mem_range]
    by_contra hge
    have hle : S.card ≤ x := not_lt.mp hge
    have hsub : Finset.range (x + 1) ⊆ S := by
      intro y hy
      rw [Finset.mem_range] at hy
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hy) with hlt | rfl
      · exact hdown y x hlt hx
      · exact hx
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_range] at hcard
    omega
  · simp

lemma card_boundedTableau (m : ℕ) :
    ∀ (shape : YoungDiagram), (∀ c ∈ shape.cells, c.1 < m) →
      (Fintype.card (BoundedTableau shape m) : ℚ) =
        Matrix.det (fun i j : Fin m => ((shiftSeq shape m i).choose j.1 : ℚ)) := by
  induction m with
  | zero =>
    intro shape hm
    have hempty : shape.cells = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro c hc
      exact Nat.not_lt_zero _ (hm c hc)
    have huniq : Unique (BoundedTableau shape 0) :=
      { default := ⟨⟨fun _ _ => 0,
          fun _ h => absurd h (by change _ ∉ shape.cells; rw [hempty]; simp),
          fun _ h => absurd h (by change _ ∉ shape.cells; rw [hempty]; simp),
          fun _ => rfl⟩,
          fun c hc => absurd hc (by rw [hempty]; simp)⟩
        uniq := fun t => by
          apply Subtype.ext
          apply SemistandardYoungTableau.ext
          intro i j
          have hnot : (i, j) ∉ shape := by change (i, j) ∉ shape.cells; rw [hempty]; simp
          exact t.1.zeros hnot }
    let M0 : Matrix (Fin 0) (Fin 0) ℚ := fun i j => ((shiftSeq shape 0 i).choose j.1 : ℚ)
    change _ = M0.det
    rw [Fintype.card_unique, Matrix.det_isEmpty]
    simp
  | succ m ih =>
    intro shape hm
    let b : Fin (m + 1) → ℕ := shiftSeq shape (m + 1)
    let Idx := ∀ i : Fin m, Finset.Ico (b i.castSucc) (b i.succ)
    let rowLenOf : Idx → ℕ → ℕ := fun a r =>
      if h : r < m then (a ⟨m - 1 - r, by omega⟩).1 - (m - 1 - r) else 0
    have hb_ge : ∀ (a : Idx) (r : ℕ) (hr : r < m),
        shape.rowLen (r + 1) + (m - 1 - r) ≤ (a ⟨m - 1 - r, by omega⟩).1 ∧
        (a ⟨m - 1 - r, by omega⟩).1 < shape.rowLen r + (m - 1 - r) + 1 := by
      intro a r hr
      let i : Fin m := ⟨m - 1 - r, by omega⟩
      have hmem := Finset.mem_Ico.mp (a i).2
      have h1 : b i.castSucc = shape.rowLen (r + 1) + (m - 1 - r) := by
        simp only [b, shiftSeq, i, Fin.val_castSucc]
        have : m + 1 - 1 - (m - 1 - r) = r + 1 := by omega
        rw [this]
      have h2 : b i.succ = shape.rowLen r + (m - 1 - r) + 1 := by
        simp only [b, shiftSeq, i, Fin.val_succ]
        have : m + 1 - 1 - (m - 1 - r + 1) = r := by omega
        rw [this]; omega
      change shape.rowLen (r + 1) + (m - 1 - r) ≤ (a i).1 ∧
        (a i).1 < shape.rowLen r + (m - 1 - r) + 1
      omega
    have hrowLenOf_bounds : ∀ (a : Idx) (r : ℕ), r < m →
        shape.rowLen (r + 1) ≤ rowLenOf a r ∧ rowLenOf a r ≤ shape.rowLen r := by
      intro a r hr
      have h := hb_ge a r hr
      simp only [rowLenOf, hr, ↓reduceDIte]
      omega
    have hrowLenOf_le : ∀ (a : Idx) (r : ℕ), rowLenOf a r ≤ shape.rowLen r := by
      intro a r
      by_cases hr : r < m
      · exact (hrowLenOf_bounds a r hr).2
      · simp [rowLenOf, hr]
    have hrowLenOf_anti : ∀ (a : Idx) {r1 r2 : ℕ}, r1 ≤ r2 → rowLenOf a r2 ≤ rowLenOf a r1 := by
      intro a r1 r2 hle
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact le_rfl
      · by_cases hr2 : r2 < m
        · have hr1 : r1 < m := by omega
          have h1 := (hrowLenOf_bounds a r1 hr1).1
          have h2 := (hrowLenOf_bounds a r2 hr2).2
          have h3 := shape.rowLen_anti (r1 + 1) r2 (by omega)
          omega
        · simp [rowLenOf, hr2]
    let nuOf : Idx → YoungDiagram := fun a =>
      ⟨shape.cells.filter (fun c => c.2 < rowLenOf a c.1), by
        intro c2 c1 hle hc2
        simp only [Finset.mem_coe, Finset.mem_filter] at hc2 ⊢
        refine ⟨shape.isLowerSet hle hc2.1, ?_⟩
        have hc1_le : c1.2 ≤ c2.2 := hle.2
        have hr_le : rowLenOf a c2.1 ≤ rowLenOf a c1.1 := hrowLenOf_anti a hle.1
        omega⟩
    have hnu_mem : ∀ (a : Idx) (r c : ℕ), (r, c) ∈ nuOf a ↔ c < rowLenOf a r := by
      intro a r c
      change (r, c) ∈ shape.cells.filter (fun p => p.2 < rowLenOf a p.1) ↔ _
      simp only [Finset.mem_filter]
      constructor
      · intro h; exact h.2
      · intro h
        refine ⟨shape.mem_iff_lt_rowLen.mpr (lt_of_lt_of_le h (hrowLenOf_le a r)), h⟩
    have hnu_rowLen : ∀ (a : Idx) (r : ℕ), (nuOf a).rowLen r = rowLenOf a r := by
      intro a r
      exact youngDiagram_rowLen_eq_of_iff (nuOf a) r (rowLenOf a r) (hnu_mem a r)
    have hnu_bound : ∀ (a : Idx) (c : ℕ × ℕ), c ∈ (nuOf a).cells → c.1 < m := by
      intro a c hc
      have hlt : c.2 < rowLenOf a c.1 := (hnu_mem a c.1 c.2).mp hc
      by_contra hge
      have : rowLenOf a c.1 = 0 := by simp [rowLenOf, hge]
      omega
    have hnu_shift : ∀ (a : Idx) (i : Fin m), shiftSeq (nuOf a) m i = (a i).1 := by
      intro a i
      unfold shiftSeq
      rw [hnu_rowLen]
      have hrm : m - 1 - i.1 < m := by omega
      simp only [rowLenOf, hrm, ↓reduceDIte]
      have hid : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := by
        apply Fin.ext; dsimp; omega
      rw [hid]
      have hge : i.1 ≤ (a i).1 := by
        have h1 := (Finset.mem_Ico.mp (a i).2).1
        simp only [b, shiftSeq, Fin.val_castSucc] at h1
        omega
      have hsub : m - 1 - (m - 1 - i.1) = i.1 := by omega
      omega
    -- Construct the bijection BoundedTableau shape (m + 1) ≃ Σ a : Idx, BoundedTableau (nuOf a) m
    let rowCount : BoundedTableau shape (m + 1) → ℕ → ℕ := fun t r =>
      ((Finset.range (shape.rowLen r)).filter (fun c => t.1 r c < m)).card
    have hrowCount_iff : ∀ (t : BoundedTableau shape (m + 1)) (r c : ℕ),
        c < shape.rowLen r → (t.1 r c < m ↔ c < rowCount t r) := by
      intro t r c hc
      let S := (Finset.range (shape.rowLen r)).filter (fun j => t.1 r j < m)
      have hS : S = Finset.range S.card := by
        apply finset_eq_range_card_of_downward
        intro j1 j2 hlt hj2
        simp only [S, Finset.mem_filter, Finset.mem_range] at hj2 ⊢
        refine ⟨lt_trans hlt hj2.1, ?_⟩
        have hmem2 : (r, j2) ∈ shape := shape.mem_iff_lt_rowLen.mpr hj2.1
        exact lt_of_le_of_lt (t.1.row_weak hlt hmem2) hj2.2
      have hmem : c ∈ S ↔ c < rowCount t r := by
        conv_lhs => rw [hS]
        exact Finset.mem_range
      simp only [S, Finset.mem_filter, Finset.mem_range, hc, true_and] at hmem
      exact hmem
    have hrowCount_bounds : ∀ (t : BoundedTableau shape (m + 1)) (r : ℕ),
        shape.rowLen (r + 1) ≤ rowCount t r ∧ rowCount t r ≤ shape.rowLen r := by
      intro t r
      constructor
      · have hsub : Finset.range (shape.rowLen (r + 1)) ⊆
            (Finset.range (shape.rowLen r)).filter (fun c => t.1 r c < m) := by
          intro c hc
          rw [Finset.mem_range] at hc
          have hr_anti : shape.rowLen (r + 1) ≤ shape.rowLen r :=
            shape.rowLen_anti r (r + 1) (Nat.le_succ r)
          simp only [Finset.mem_filter, Finset.mem_range]
          refine ⟨lt_of_lt_of_le hc hr_anti, ?_⟩
          have hmem2 : (r + 1, c) ∈ shape := shape.mem_iff_lt_rowLen.mpr hc
          have hlt1 : t.1 r c < t.1 (r + 1) c := t.1.col_strict (Nat.lt_succ_self r) hmem2
          have hlt2 : t.1 (r + 1) c < m + 1 := t.2 (r + 1, c) hmem2
          omega
        have hcard := Finset.card_le_card hsub
        rw [Finset.card_range] at hcard
        exact hcard
      · calc rowCount t r ≤ (Finset.range (shape.rowLen r)).card := Finset.card_filter_le _ _
          _ = shape.rowLen r := Finset.card_range _
    let toIdx : BoundedTableau shape (m + 1) → Idx := fun t i =>
      ⟨rowCount t (m - 1 - i.1) + i.1, by
        rw [Finset.mem_Ico]
        have hbnd := hrowCount_bounds t (m - 1 - i.1)
        simp only [b, shiftSeq, Fin.val_castSucc, Fin.val_succ]
        have h1 : m + 1 - 1 - i.1 = (m - 1 - i.1) + 1 := by omega
        have h2 : m + 1 - 1 - (i.1 + 1) = m - 1 - i.1 := by omega
        rw [h1, h2]
        omega⟩
    have htoIdx_rowLen : ∀ (t : BoundedTableau shape (m + 1)) (r : ℕ), r < m →
        rowLenOf (toIdx t) r = rowCount t r := by
      intro t r hr
      simp only [rowLenOf, hr, ↓reduceDIte, toIdx]
      have hsub : m - 1 - (m - 1 - r) = r := by omega
      rw [hsub]
      omega
    let toPair : BoundedTableau shape (m + 1) → Σ a : Idx, BoundedTableau (nuOf a) m := fun t =>
      ⟨toIdx t, ⟨⟨fun r c => if (r, c) ∈ nuOf (toIdx t) then t.1 r c else 0,
        by
          intro i j1 j2 hlt hmem2
          have hmem1 : (i, j1) ∈ nuOf (toIdx t) :=
            (nuOf (toIdx t)).isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, le_of_lt hlt⟩) hmem2
          simp only [hmem1, hmem2, ↓reduceIte]
          have hshape2 : (i, j2) ∈ shape := (Finset.mem_filter.mp hmem2).1
          exact t.1.row_weak hlt hshape2,
        by
          intro i1 i2 j hlt hmem2
          have hmem1 : (i1, j) ∈ nuOf (toIdx t) :=
            (nuOf (toIdx t)).isLowerSet (Prod.mk_le_mk.mpr ⟨le_of_lt hlt, le_rfl⟩) hmem2
          simp only [hmem1, hmem2, ↓reduceIte]
          have hshape2 : (i2, j) ∈ shape := (Finset.mem_filter.mp hmem2).1
          exact t.1.col_strict hlt hshape2,
        by
          intro i j hnot
          simp [hnot]⟩,
        by
          intro c hc
          change (if (c.1, c.2) ∈ nuOf (toIdx t) then t.1 c.1 c.2 else 0) < m
          have hcp : (c.1, c.2) ∈ nuOf (toIdx t) := hc
          simp only [hcp, ↓reduceIte]
          have hr : c.1 < m := hnu_bound (toIdx t) c hc
          have hclt : c.2 < rowLenOf (toIdx t) c.1 := (hnu_mem (toIdx t) c.1 c.2).mp hc
          rw [htoIdx_rowLen t c.1 hr] at hclt
          have hshape : (c.1, c.2) ∈ shape := (Finset.mem_filter.mp hc).1
          exact (hrowCount_iff t c.1 c.2 (shape.mem_iff_lt_rowLen.mp hshape)).mpr hclt⟩⟩
    let fromPair : (Σ a : Idx, BoundedTableau (nuOf a) m) → BoundedTableau shape (m + 1) :=
      fun p =>
      ⟨⟨fun r c => if (r, c) ∈ nuOf p.1 then p.2.1 r c else if (r, c) ∈ shape then m else 0,
        by
          intro i j1 j2 hlt hmem2
          have hmem1 : (i, j1) ∈ shape :=
            shape.isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, le_of_lt hlt⟩) hmem2
          by_cases h2 : (i, j2) ∈ nuOf p.1
          · have h1 : (i, j1) ∈ nuOf p.1 :=
              (nuOf p.1).isLowerSet (Prod.mk_le_mk.mpr ⟨le_rfl, le_of_lt hlt⟩) h2
            simp only [h1, h2, ↓reduceIte]
            exact p.2.1.row_weak hlt h2
          · by_cases h1 : (i, j1) ∈ nuOf p.1
            · simp only [h1, h2, hmem2, ↓reduceIte]
              exact le_of_lt (p.2.2 (i, j1) h1)
            · simp only [h1, h2, hmem1, hmem2, ↓reduceIte]
              exact le_rfl,
        by
          intro i1 i2 j hlt hmem2
          have hi2 : i2 < m + 1 := hm (i2, j) hmem2
          have hi1 : i1 < m := by omega
          have hj_lt : j < shape.rowLen i2 := shape.mem_iff_lt_rowLen.mp hmem2
          have hj_nu1 : j < rowLenOf p.1 i1 := by
            have h1 := (hrowLenOf_bounds p.1 i1 hi1).1
            have h2 := shape.rowLen_anti (i1 + 1) i2 (by omega)
            omega
          have h1 : (i1, j) ∈ nuOf p.1 := (hnu_mem p.1 i1 j).mpr hj_nu1
          by_cases h2 : (i2, j) ∈ nuOf p.1
          · simp only [h1, h2, ↓reduceIte]
            exact p.2.1.col_strict hlt h2
          · simp only [h1, h2, hmem2, ↓reduceIte]
            exact p.2.2 (i1, j) h1,
        by
          intro i j hnot
          have hnot_nu : (i, j) ∉ nuOf p.1 := fun h => hnot (Finset.mem_filter.mp h).1
          simp [hnot, hnot_nu]⟩,
        by
          intro c hc
          change (if (c.1, c.2) ∈ nuOf p.1 then p.2.1 c.1 c.2 else if (c.1, c.2) ∈ shape then m else 0) < m + 1
          by_cases hnu : (c.1, c.2) ∈ nuOf p.1
          · simp only [hnu, ↓reduceIte]
            exact lt_trans (p.2.2 c hnu) (Nat.lt_succ_self m)
          · have hsh : (c.1, c.2) ∈ shape := hc
            simp only [hnu, hsh, ↓reduceIte]
            exact Nat.lt_succ_self m⟩
    have hequiv : BoundedTableau shape (m + 1) ≃ Σ a : Idx, BoundedTableau (nuOf a) m :=
      { toFun := toPair
        invFun := fromPair
        left_inv := fun t => by
          apply Subtype.ext
          apply SemistandardYoungTableau.ext
          intro r c
          change (if (r, c) ∈ nuOf (toIdx t) then
              (if (r, c) ∈ nuOf (toIdx t) then t.1 r c else 0)
            else if (r, c) ∈ shape then m else 0) = t.1 r c
          by_cases hnu : (r, c) ∈ nuOf (toIdx t)
          · simp [hnu]
          · by_cases hsh : (r, c) ∈ shape
            · simp only [hnu, hsh, ↓reduceIte]
              have hlt_m1 : t.1 r c < m + 1 := t.2 (r, c) hsh
              have hge_m : m ≤ t.1 r c := by
                by_cases hr : r < m
                · by_contra hlt_m
                  have hrc : c < rowCount t r :=
                    (hrowCount_iff t r c (shape.mem_iff_lt_rowLen.mp hsh)).mp (not_le.mp hlt_m)
                  rw [← htoIdx_rowLen t r hr] at hrc
                  exact hnu ((hnu_mem (toIdx t) r c).mpr hrc)
                · have hrm : r = m := by have := hm (r, c) hsh; omega
                  subst hrm
                  exact ssyt_row_le_entry t.1 hsh
              omega
            · simp [hnu, hsh, t.1.zeros hsh]
        right_inv := fun ⟨a, t'⟩ => by
          have ha_eq : toIdx (fromPair ⟨a, t'⟩) = a := by
            funext i
            apply Subtype.ext
            simp only [toIdx]
            have hr : m - 1 - i.1 < m := by omega
            have hrc : rowCount (fromPair ⟨a, t'⟩) (m - 1 - i.1) = rowLenOf a (m - 1 - i.1) := by
              unfold rowCount
              have hfp : ∀ c, (fromPair ⟨a, t'⟩).1 (m - 1 - i.1) c =
                  if (m - 1 - i.1, c) ∈ nuOf a then t'.1 (m - 1 - i.1) c
                  else if (m - 1 - i.1, c) ∈ shape then m else 0 := fun _ => rfl
              have hfilt : (Finset.range (shape.rowLen (m - 1 - i.1))).filter
                  (fun c => (fromPair ⟨a, t'⟩).1 (m - 1 - i.1) c < m) =
                  Finset.range (rowLenOf a (m - 1 - i.1)) := by
                ext c
                simp only [Finset.mem_filter, Finset.mem_range, hfp]
                constructor
                · intro ⟨hc_sh, hlt⟩
                  by_cases hnu : (m - 1 - i.1, c) ∈ nuOf a
                  · exact (hnu_mem a _ _).mp hnu
                  · have hsh : (m - 1 - i.1, c) ∈ shape := shape.mem_iff_lt_rowLen.mpr hc_sh
                    simp only [hnu, hsh, ↓reduceIte] at hlt
                    exact absurd hlt (lt_irrefl m)
                · intro hc_rl
                  have hnu : (m - 1 - i.1, c) ∈ nuOf a := (hnu_mem a _ _).mpr hc_rl
                  refine ⟨lt_of_lt_of_le hc_rl (hrowLenOf_le a _), ?_⟩
                  simp only [hnu, ↓reduceIte]
                  exact t'.2 (m - 1 - i.1, c) hnu
              rw [hfilt, Finset.card_range]
            rw [hrc]
            simp only [rowLenOf, hr, ↓reduceDIte]
            have hid : (⟨m - 1 - (m - 1 - i.1), by omega⟩ : Fin m) = i := by
              apply Fin.ext; dsimp; omega
            rw [hid]
            have hge : i.1 ≤ (a i).1 := by
              have h1 := (Finset.mem_Ico.mp (a i).2).1
              simp only [b, shiftSeq, Fin.val_castSucc] at h1
              omega
            omega
          have hsigma_eq : ∀ (a1 a2 : Idx) (h : a1 = a2)
              (u1 : BoundedTableau (nuOf a1) m) (u2 : BoundedTableau (nuOf a2) m),
              (∀ r c, u1.1 r c = u2.1 r c) →
              (⟨a1, u1⟩ : Σ a : Idx, BoundedTableau (nuOf a) m) = ⟨a2, u2⟩ := by
            intro a1 a2 h u1 u2 hrc
            subst h
            congr 1
            apply Subtype.ext
            apply SemistandardYoungTableau.ext
            exact hrc
          apply hsigma_eq _ _ ha_eq
          intro r c
          change (if (r, c) ∈ nuOf (toIdx (fromPair ⟨a, t'⟩)) then
              (if (r, c) ∈ nuOf a then t'.1 r c else if (r, c) ∈ shape then m else 0) else 0) = t'.1 r c
          by_cases hnu : (r, c) ∈ nuOf a
          · have hnu' : (r, c) ∈ nuOf (toIdx (fromPair ⟨a, t'⟩)) := by rw [ha_eq]; exact hnu
            simp [hnu, hnu']
          · have hnu' : (r, c) ∉ nuOf (toIdx (fromPair ⟨a, t'⟩)) := by rw [ha_eq]; exact hnu
            simp [hnu', t'.1.zeros hnu] }
    rw [Fintype.card_congr hequiv, Fintype.card_sigma]
    push_cast
    have hsum_ih : ∑ a : Idx, (Fintype.card (BoundedTableau (nuOf a) m) : ℚ) =
        ∑ a : Idx, Matrix.det (fun i j : Fin m => ((a i).1.choose j.1 : ℚ)) := by
      apply Finset.sum_congr rfl
      intro a _
      rw [ih (nuOf a) (hnu_bound a)]
      congr 1
      ext i j
      rw [hnu_shift a i]
    rw [hsum_ih]
    rw [sum_pi_det (fun i : Fin m => Finset.Ico (b i.castSucc) (b i.succ))
      (fun _ x j => (x.choose j.1 : ℚ))]
    have hmat_eq : (fun i j : Fin m =>
        ∑ x ∈ Finset.Ico (b i.castSucc) (b i.succ), (x.choose j.1 : ℚ)) =
        (fun i j : Fin m =>
          ((b i.succ).choose (j.1 + 1) : ℚ) - ((b i.castSucc).choose (j.1 + 1) : ℚ)) := by
      ext i j
      have hle : b i.castSucc ≤ b i.succ := le_of_lt (shiftSeq_strictMono shape (m + 1) i.castSucc_lt_succ)
      exact sum_Ico_choose (b i.castSucc) (b i.succ) j.1 hle
    rw [hmat_eq]
    symm
    exact det_sub_adj_rows (fun i j : Fin (m + 1) => ((b i).choose j.1 : ℚ)) (fun i => by simp)

lemma card_boundedTableau_eq_vandermonde_div (m : ℕ) (shape : YoungDiagram)
    (hm : ∀ c ∈ shape.cells, c.1 < m) :
    (Fintype.card (BoundedTableau shape m) : ℚ) =
      (Matrix.vandermonde (fun i : Fin m => (shiftSeq shape m i : ℚ))).det / (superfact m : ℚ) := by
  rw [card_boundedTableau m shape hm, det_choose_eq_vandermonde_div]

/-! ### Section 4: Frobenius-Young formula for StandardTableau -/

def isCorner (shape : YoungDiagram) (m : ℕ) (i : Fin m) : Prop :=
  0 < shape.rowLen (m - 1 - i.1) ∧ shape.rowLen (m - 1 - i.1 + 1) < shape.rowLen (m - 1 - i.1)

instance instDecidableIsCorner (shape : YoungDiagram) (m : ℕ) (i : Fin m) :
    Decidable (isCorner shape m i) := by
  unfold isCorner; infer_instance

def cornerCell (shape : YoungDiagram) (m : ℕ) (i : Fin m) : ℕ × ℕ :=
  (m - 1 - i.1, shape.rowLen (m - 1 - i.1) - 1)

lemma cornerCell_mem {shape : YoungDiagram} {m : ℕ} {i : Fin m} (hi : isCorner shape m i) :
    cornerCell shape m i ∈ shape.cells := by
  change (m - 1 - i.1, shape.rowLen (m - 1 - i.1) - 1) ∈ shape
  rw [shape.mem_iff_lt_rowLen]
  have := hi.1
  omega

def removeCorner (shape : YoungDiagram) (m : ℕ) (i : Fin m) (hi : isCorner shape m i) :
    YoungDiagram :=
  ⟨shape.cells.erase (cornerCell shape m i), by
    intro c2 c1 hle hc2
    simp only [Finset.mem_coe, Finset.mem_erase] at hc2 ⊢
    refine ⟨?_, shape.isLowerSet hle hc2.2⟩
    intro heq
    rw [heq] at hle
    have hc2_mem : c2 ∈ shape := hc2.2
    have hrow2 : c2.2 < shape.rowLen c2.1 := shape.mem_iff_lt_rowLen.mp hc2_mem
    have h1 : m - 1 - i.1 ≤ c2.1 := hle.1
    have h2 : shape.rowLen (m - 1 - i.1) - 1 ≤ c2.2 := hle.2
    rcases eq_or_lt_of_le h1 with hr_eq | hr_lt
    · have hc_eq : c2.2 = shape.rowLen (m - 1 - i.1) - 1 := by
        rw [← hr_eq] at hrow2; omega
      exact hc2.1 (Prod.ext hr_eq.symm hc_eq)
    · have hanti := shape.rowLen_anti (m - 1 - i.1 + 1) c2.1 (by omega)
      have hlt := hi.2
      omega⟩

lemma removeCorner_rowLen {shape : YoungDiagram} {m : ℕ} {i : Fin m} (hi : isCorner shape m i)
    (r : ℕ) :
    (removeCorner shape m i hi).rowLen r =
      if r = m - 1 - i.1 then shape.rowLen r - 1 else shape.rowLen r := by
  apply youngDiagram_rowLen_eq_of_iff
  intro c
  change (r, c) ∈ shape.cells.erase (cornerCell shape m i) ↔ _
  simp only [Finset.mem_erase, cornerCell]
  by_cases hr : r = m - 1 - i.1
  · subst hr
    have hpos := hi.1
    simp only [↓reduceIte, ne_eq, Prod.mk.injEq, true_and]
    constructor
    · intro ⟨hne, hmem⟩
      have hlt := shape.mem_iff_lt_rowLen.mp hmem
      omega
    · intro hlt
      exact ⟨by omega, shape.mem_iff_lt_rowLen.mpr (by omega)⟩
  · simp only [hr, ↓reduceIte, ne_eq, Prod.mk.injEq, false_and, not_false_eq_true, true_and]
    exact shape.mem_iff_lt_rowLen

lemma removeCorner_shiftSeq {shape : YoungDiagram} {m : ℕ} {i : Fin m} (hi : isCorner shape m i) :
    shiftSeq (removeCorner shape m i hi) m =
      Function.update (shiftSeq shape m) i (shiftSeq shape m i - 1) := by
  funext j
  unfold shiftSeq
  rw [removeCorner_rowLen hi]
  by_cases hji : j = i
  · subst hji
    simp only [↓reduceIte, Function.update_self]
    have hpos := hi.1
    omega
  · have hr_ne : m - 1 - j.1 ≠ m - 1 - i.1 := by
      intro h; apply hji; apply Fin.ext; omega
    simp [hr_ne, Function.update_of_ne hji]

lemma card_standardTableau (m : ℕ) :
    ∀ (n : ℕ) (shape : YoungDiagram), shape.card = n → (∀ c ∈ shape.cells, c.1 < m) →
      (Fintype.card (StandardTableau shape.cells) : ℚ) =
        (n.factorial : ℚ) *
          (Matrix.vandermonde (fun i : Fin m => (shiftSeq shape m i : ℚ))).det /
          ∏ i : Fin m, ((shiftSeq shape m i).factorial : ℚ) := by
  intro n
  induction n with
  | zero =>
    intro shape hcard hm
    have hempty : shape.cells = ∅ := Finset.card_eq_zero.mp hcard
    have hrow0 : ∀ r, shape.rowLen r = 0 := fun r =>
      youngDiagram_rowLen_eq_of_iff shape r 0 (fun c => by
        change (r, c) ∈ shape.cells ↔ _; rw [hempty]; simp)
    have hshift : ∀ i : Fin m, shiftSeq shape m i = i.1 := fun i => by
      simp [shiftSeq, hrow0]
    have : IsEmpty ↥shape.cells :=
      ⟨fun a => (Finset.eq_empty_iff_forall_notMem.mp hempty a.1) a.2⟩
    have : IsEmpty (Fin shape.cells.card) :=
      ⟨fun x => by have h0 : shape.cells.card = 0 := hcard; have := x.2; omega⟩
    have huniq : Unique (StandardTableau shape.cells) :=
      { default := ⟨Equiv.equivOfIsEmpty _ _,
          ⟨fun a => IsEmpty.elim inferInstance a, fun a => IsEmpty.elim inferInstance a⟩⟩
        uniq := fun t => by
          apply Subtype.ext
          ext a
          exact IsEmpty.elim inferInstance a }
    rw [Fintype.card_unique]
    simp_rw [hshift]
    rw [det_vandermonde_fin]
    have hsf : (superfact m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (superfact_pos m))
    simp only [Nat.cast_one, Nat.factorial_zero, one_mul, superfact, Nat.cast_prod] at hsf ⊢
    exact (div_self hsf).symm
  | succ p ih =>
    intro shape hcard hm
    have hcells_card : shape.cells.card = p + 1 := hcard
    let C : Finset (Fin m) := Finset.univ.filter (isCorner shape m)
    -- Equiv: StandardTableau shape.cells ≃ Σ i : C, StandardTableau (removeCorner shape m i.1 _).cells
    have hlast_lt : p < shape.cells.card := by omega
    let lastFin : Fin shape.cells.card := ⟨p, hlast_lt⟩
    have hcorner_of_max : ∀ (t : StandardTableau shape.cells),
        let cmax := t.1.symm lastFin
        let i : Fin m := ⟨m - 1 - cmax.1.1, by have := hm cmax.1 cmax.2; omega⟩
        isCorner shape m i ∧ cmax.1 = cornerCell shape m i := by
      intro t
      dsimp only
      set cmax := t.1.symm lastFin
      have hcmax_val : (t.1 cmax).1 = p := by
        have h : t.1 cmax = lastFin := t.1.apply_symm_apply lastFin
        exact congrArg Fin.val h
      have hrm : cmax.1.1 < m := hm cmax.1 cmax.2
      have hnot_right : (cmax.1.1, cmax.1.2 + 1) ∉ shape.cells := by
        intro hmem
        have hlt := t.2.1 cmax ⟨(cmax.1.1, cmax.1.2 + 1), hmem⟩ rfl (Nat.lt_succ_self _)
        have hle : (t.1 ⟨(cmax.1.1, cmax.1.2 + 1), hmem⟩).1 < shape.cells.card :=
          (t.1 ⟨(cmax.1.1, cmax.1.2 + 1), hmem⟩).2
        have hlt_val : (t.1 cmax).1 < (t.1 ⟨(cmax.1.1, cmax.1.2 + 1), hmem⟩).1 := hlt
        omega
      have hnot_down : (cmax.1.1 + 1, cmax.1.2) ∉ shape.cells := by
        intro hmem
        have hlt := t.2.2 cmax ⟨(cmax.1.1 + 1, cmax.1.2), hmem⟩ rfl (Nat.lt_succ_self _)
        have hle : (t.1 ⟨(cmax.1.1 + 1, cmax.1.2), hmem⟩).1 < shape.cells.card :=
          (t.1 ⟨(cmax.1.1 + 1, cmax.1.2), hmem⟩).2
        have hlt_val : (t.1 cmax).1 < (t.1 ⟨(cmax.1.1 + 1, cmax.1.2), hmem⟩).1 := hlt
        omega
      have hrow_eq : shape.rowLen cmax.1.1 = cmax.1.2 + 1 := by
        have h1 : cmax.1.2 < shape.rowLen cmax.1.1 := shape.mem_iff_lt_rowLen.mp cmax.2
        have h2 : ¬ (cmax.1.2 + 1 < shape.rowLen cmax.1.1) := fun h =>
          hnot_right (shape.mem_iff_lt_rowLen.mpr h)
        omega
      have hrow_next : shape.rowLen (cmax.1.1 + 1) ≤ cmax.1.2 := by
        by_contra hlt
        exact hnot_down (shape.mem_iff_lt_rowLen.mpr (not_le.mp hlt))
      have hsub : m - 1 - (m - 1 - cmax.1.1) = cmax.1.1 := by omega
      constructor
      · unfold isCorner
        dsimp only
        rw [hsub, hrow_eq]
        omega
      · unfold cornerCell
        change cmax.1 = (m - 1 - (m - 1 - cmax.1.1), shape.rowLen (m - 1 - (m - 1 - cmax.1.1)) - 1)
        rw [hsub, hrow_eq]
        exact Prod.ext rfl (by omega)
    have hrem_card : ∀ (i : C), (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells.card = p := by
      intro i
      change (shape.cells.erase (cornerCell shape m i.1)).card = p
      rw [Finset.card_erase_of_mem (cornerCell_mem (Finset.mem_filter.mp i.2).2)]
      omega
    let toSigma : StandardTableau shape.cells →
        Σ i : C, StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells := by
      intro t
      let cmax := t.1.symm lastFin
      have hcm := hcorner_of_max t
      let i : Fin m := ⟨m - 1 - cmax.1.1, by have := hm cmax.1 cmax.2; omega⟩
      have hiC : i ∈ C := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcm.1⟩
      refine ⟨⟨i, hiC⟩, ?_⟩
      let cells' := (removeCorner shape m i hcm.1).cells
      have hcard' : cells'.card = p := hrem_card ⟨i, hiC⟩
      have hval_lt : ∀ x : cells', (t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).1 < cells'.card := by
        intro x
        have hne_cell : (⟨x.1, (Finset.mem_erase.mp x.2).2⟩ : shape.cells) ≠ cmax := by
          intro heq
          have h1 : x.1 = cmax.1 := congrArg Subtype.val heq
          exact (Finset.mem_erase.mp x.2).1 (h1.trans hcm.2)
        have hne_val : t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩ ≠ lastFin := by
          intro heq
          apply hne_cell
          exact t.1.injective (heq.trans (t.1.apply_symm_apply lastFin).symm)
        have hlt_all : (t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).1 < shape.cells.card :=
          (t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).2
        have hne_nat : (t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).1 ≠ p := fun h =>
          hne_val (Fin.ext h)
        omega
      let f : cells' → Fin cells'.card := fun x =>
        ⟨(t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).1, hval_lt x⟩
      have hf_inj : Function.Injective f := by
        intro x y hxy
        have hval : (t.1 ⟨x.1, (Finset.mem_erase.mp x.2).2⟩).1 =
            (t.1 ⟨y.1, (Finset.mem_erase.mp y.2).2⟩).1 := congrArg (Fin.val : Fin cells'.card → ℕ) hxy
        have heq := t.1.injective (Fin.ext hval)
        exact Subtype.ext (Subtype.mk.inj heq)
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, by simp⟩
      refine ⟨Equiv.ofBijective f hf_bij, ?_, ?_⟩
      · intro a b hr hc
        exact t.2.1 ⟨a.1, (Finset.mem_erase.mp a.2).2⟩ ⟨b.1, (Finset.mem_erase.mp b.2).2⟩ hr hc
      · intro a b hc hr
        exact t.2.2 ⟨a.1, (Finset.mem_erase.mp a.2).2⟩ ⟨b.1, (Finset.mem_erase.mp b.2).2⟩ hc hr
    let fromSigma : (Σ i : C, StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells) →
        StandardTableau shape.cells := by
      intro ⟨i, t'⟩
      have hi : isCorner shape m i.1 := (Finset.mem_filter.mp i.2).2
      let cells' := (removeCorner shape m i.1 hi).cells
      have hcard' : cells'.card = p := hrem_card i
      let g : shape.cells → Fin shape.cells.card := fun x =>
        if hx : x.1 = cornerCell shape m i.1 then lastFin
        else ⟨(t'.1 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).1, by
          have hlt := (t'.1 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2
          have hci := hrem_card i
          omega⟩
      have hg_inj : Function.Injective g := by
        intro x y hxy
        by_cases hx : x.1 = cornerCell shape m i.1 <;> by_cases hy : y.1 = cornerCell shape m i.1
        · exact Subtype.ext (hx.trans hy.symm)
        · exfalso
          simp only [g, hx, hy, ↓reduceDIte] at hxy
          have hval := congrArg Fin.val hxy
          simp only [lastFin] at hval
          have hlt := (t'.1 ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩).2
          have hci := hrem_card i
          omega
        · exfalso
          simp only [g, hx, hy, ↓reduceDIte] at hxy
          have hval := congrArg Fin.val hxy
          simp only [lastFin] at hval
          have hlt := (t'.1 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩).2
          have hci := hrem_card i
          omega
        · simp only [g, hx, hy, ↓reduceDIte] at hxy
          have hval : t'.1 ⟨x.1, Finset.mem_erase.mpr ⟨hx, x.2⟩⟩ =
              t'.1 ⟨y.1, Finset.mem_erase.mpr ⟨hy, y.2⟩⟩ := Fin.ext (Fin.mk.inj hxy)
          exact Subtype.ext (Subtype.mk.inj (t'.1.injective hval))
      have hg_bij : Function.Bijective g :=
        (Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, by simp⟩
      refine ⟨Equiv.ofBijective g hg_bij, ?_, ?_⟩
      · intro a b hr hc
        have ha_ne : a.1 ≠ cornerCell shape m i.1 := by
          intro ha
          have hrow_b : b.1.2 < shape.rowLen b.1.1 := shape.mem_iff_lt_rowLen.mp b.2
          rw [← hr, ha] at hrow_b
          simp only [cornerCell] at hrow_b ha
          rw [ha] at hc
          simp only [cornerCell] at hc
          have := hi.1
          omega
        change (g a).1 < (g b).1
        by_cases hb : b.1 = cornerCell shape m i.1
        · simp only [g, ha_ne, hb, ↓reduceDIte, lastFin]
          have hlt := (t'.1 ⟨a.1, Finset.mem_erase.mpr ⟨ha_ne, a.2⟩⟩).2
          have hci := hrem_card i
          omega
        · simp only [g, ha_ne, hb, ↓reduceDIte]
          exact t'.2.1 ⟨a.1, Finset.mem_erase.mpr ⟨ha_ne, a.2⟩⟩
            ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ hr hc
      · intro a b hc hr
        have ha_ne : a.1 ≠ cornerCell shape m i.1 := by
          intro ha
          have hrow_b : b.1.2 < shape.rowLen b.1.1 := shape.mem_iff_lt_rowLen.mp b.2
          have hanti := shape.rowLen_anti (m - 1 - i.1 + 1) b.1.1 (by
            rw [ha] at hr; simp only [cornerCell] at hr; omega)
          rw [← hc, ha] at hrow_b
          simp only [cornerCell] at hrow_b
          have := hi.2
          omega
        change (g a).1 < (g b).1
        by_cases hb : b.1 = cornerCell shape m i.1
        · simp only [g, ha_ne, hb, ↓reduceDIte, lastFin]
          have hlt := (t'.1 ⟨a.1, Finset.mem_erase.mpr ⟨ha_ne, a.2⟩⟩).2
          have hci := hrem_card i
          omega
        · simp only [g, ha_ne, hb, ↓reduceDIte]
          exact t'.2.2 ⟨a.1, Finset.mem_erase.mpr ⟨ha_ne, a.2⟩⟩
            ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩ hc hr
    have hequiv : StandardTableau shape.cells ≃
        Σ i : C, StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells :=
      { toFun := toSigma
        invFun := fromSigma
        left_inv := fun t => by
          apply Subtype.ext
          ext x
          simp only [fromSigma, toSigma, Equiv.ofBijective_apply]
          have hcm := hcorner_of_max t
          split_ifs with hx
          · have hxeq : x = t.1.symm lastFin := Subtype.ext (hx.trans hcm.2.symm)
            rw [hxeq, t.1.apply_symm_apply]
          · rfl
        right_inv := fun ⟨i, t'⟩ => by
          have hi : isCorner shape m i.1 := (Finset.mem_filter.mp i.2).2
          have hmax_eq : (fromSigma ⟨i, t'⟩).1.symm lastFin = ⟨cornerCell shape m i.1, cornerCell_mem hi⟩ := by
            apply (fromSigma ⟨i, t'⟩).1.injective
            rw [(fromSigma ⟨i, t'⟩).1.apply_symm_apply]
            simp [fromSigma]
          have hi_eq : (⟨⟨m - 1 - ((fromSigma ⟨i, t'⟩).1.symm lastFin).1.1, by
              have := hm ((fromSigma ⟨i, t'⟩).1.symm lastFin).1 ((fromSigma ⟨i, t'⟩).1.symm lastFin).2
              omega⟩, (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcorner_of_max (fromSigma ⟨i, t'⟩)).1⟩)⟩ : C) = i := by
            apply Subtype.ext
            apply Fin.ext
            change m - 1 - ((fromSigma ⟨i, t'⟩).1.symm lastFin).1.1 = i.1
            rw [hmax_eq]
            simp only [cornerCell]
            omega
          have hsigma_eq : ∀ (i1 i2 : C) (h : i1 = i2)
              (u1 : StandardTableau (removeCorner shape m i1.1 (Finset.mem_filter.mp i1.2).2).cells)
              (u2 : StandardTableau (removeCorner shape m i2.1 (Finset.mem_filter.mp i2.2).2).cells),
              (∀ x : (removeCorner shape m i2.1 (Finset.mem_filter.mp i2.2).2).cells,
                (u1.1 ⟨x.1, by rw [h]; exact x.2⟩).1 = (u2.1 x).1) →
              (⟨i1, u1⟩ : Σ i : C, StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells) =
                ⟨i2, u2⟩ := by
            intro i1 i2 h u1 u2 hx
            subst h
            congr 1
            apply Subtype.ext
            ext y
            exact hx y
          apply hsigma_eq _ _ hi_eq
          intro x
          simp only [toSigma, fromSigma, Equiv.ofBijective_apply]
          have hx_ne : x.1 ≠ cornerCell shape m i.1 := (Finset.mem_erase.mp x.2).1
          simp [hx_ne] }
    rw [Fintype.card_congr hequiv, Fintype.card_sigma]
    push_cast
    let b : Fin m → ℕ := shiftSeq shape m
    let x : Fin m → ℚ := fun i => (b i : ℚ)
    have hdenom_ne : (∏ i : Fin m, ((b i).factorial : ℚ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hterm_corner : ∀ i : C,
        (Fintype.card (StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells) : ℚ) =
          (p.factorial : ℚ) * (x i.1 * (Matrix.vandermonde (Function.update x i.1 (x i.1 - 1))).det) /
            ∏ j : Fin m, ((b j).factorial : ℚ) := by
      intro i
      have hi : isCorner shape m i.1 := (Finset.mem_filter.mp i.2).2
      have hbound' : ∀ c ∈ (removeCorner shape m i.1 hi).cells, c.1 < m := fun c hc =>
        hm c (Finset.mem_erase.mp hc).2
      rw [ih (removeCorner shape m i.1 hi) (hrem_card i) hbound']
      have hsh' : shiftSeq (removeCorner shape m i.1 hi) m = Function.update b i.1 (b i.1 - 1) :=
        removeCorner_shiftSeq hi
      rw [hsh']
      have hbi_pos : 0 < b i.1 := by
        simp only [b, shiftSeq]; have := hi.1; omega
      have hupd_cast : (fun j : Fin m => ((Function.update b i.1 (b i.1 - 1) j : ℕ) : ℚ)) =
          Function.update x i.1 (x i.1 - 1) := by
        funext j
        by_cases hji : j = i.1
        · subst hji
          simp only [Function.update_self, x]
          rw [Nat.cast_sub hbi_pos, Nat.cast_one]
        · simp [Function.update_of_ne hji, x]
      rw [hupd_cast]
      have hprod_fact : (∏ j : Fin m, ((Function.update b i.1 (b i.1 - 1) j).factorial : ℚ)) * x i.1 =
          ∏ j : Fin m, ((b j).factorial : ℚ) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ((Function.update b i.1 (b i.1 - 1) j).factorial : ℚ))
          (Finset.mem_univ i.1)]
        rw [← Finset.mul_prod_erase Finset.univ (fun j => ((b j).factorial : ℚ))
          (Finset.mem_univ i.1)]
        have herase : ∏ j ∈ Finset.univ.erase i.1, ((Function.update b i.1 (b i.1 - 1) j).factorial : ℚ) =
            ∏ j ∈ Finset.univ.erase i.1, ((b j).factorial : ℚ) := by
          apply Finset.prod_congr rfl
          intro j hj
          have hne : j ≠ i.1 := (Finset.mem_erase.mp hj).1
          simp [Function.update_of_ne hne]
        rw [herase, Function.update_self]
        have hfac : ((b i.1 - 1).factorial : ℚ) * (b i.1 : ℚ) = ((b i.1).factorial : ℚ) := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (ne_of_gt hbi_pos)
          rw [hk, Nat.succ_sub_one, Nat.factorial_succ]
          push_cast; ring
        calc (((b i.1 - 1).factorial : ℚ) * ∏ j ∈ Finset.univ.erase i.1, ((b j).factorial : ℚ)) * x i.1
            = (((b i.1 - 1).factorial : ℚ) * (b i.1 : ℚ)) *
                ∏ j ∈ Finset.univ.erase i.1, ((b j).factorial : ℚ) := by simp only [x]; ring
          _ = ((b i.1).factorial : ℚ) * ∏ j ∈ Finset.univ.erase i.1, ((b j).factorial : ℚ) := by
              rw [hfac]
      have hprod'_ne : (∏ j : Fin m, ((Function.update b i.1 (b i.1 - 1) j).factorial : ℚ)) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have hxi_ne : x i.1 ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hbi_pos)
      rw [← hprod_fact]
      field_simp [hprod'_ne, hxi_ne]
    have hterm_noncorner : ∀ i : Fin m, ¬ isCorner shape m i →
        x i * (Matrix.vandermonde (Function.update x i (x i - 1))).det = 0 := by
      intro i hni
      by_cases hi0 : i.1 = 0
      · have hnext : shape.rowLen (m - 1 - i.1 + 1) = 0 :=
          youngDiagram_rowLen_eq_zero_of_bound shape m _ hm (by omega)
        have hzero : shape.rowLen (m - 1 - i.1) = 0 := by
          unfold isCorner at hni
          rw [hnext] at hni
          omega
        have hbi0 : b i = 0 := by
          simp only [b, shiftSeq]
          rw [hzero, hi0]
        simp [x, hbi0]
      · let i' : Fin m := ⟨i.1 - 1, by omega⟩
        have hne : i' ≠ i := by intro h; have := congrArg Fin.val h; simp [i'] at this; omega
        have heq_row : shape.rowLen (m - 1 - i.1 + 1) = shape.rowLen (m - 1 - i.1) := by
          have hanti := shape.rowLen_anti (m - 1 - i.1) (m - 1 - i.1 + 1) (Nat.le_succ _)
          unfold isCorner at hni
          omega
        have hbi_eq : x i' = x i - 1 := by
          have h1 : b i' = shape.rowLen (m - 1 - i.1 + 1) + (i.1 - 1) := by
            simp only [b, shiftSeq, i']
            have : m - 1 - (i.1 - 1) = m - 1 - i.1 + 1 := by omega
            rw [this]
          have h2 : b i = shape.rowLen (m - 1 - i.1) + i.1 := rfl
          rw [heq_row] at h1
          have hpos : 1 ≤ b i := by omega
          have hnat : b i' + 1 = b i := by omega
          have hq : (b i' : ℚ) + 1 = (b i : ℚ) := by exact_mod_cast hnat
          simp only [x]
          linarith
        have hdet0 : (Matrix.vandermonde (Function.update x i (x i - 1))).det = 0 := by
          apply Matrix.det_zero_of_row_eq hne
          ext j
          simp only [Matrix.vandermonde_apply, Function.update_of_ne hne, Function.update_self, hbi_eq]
        rw [hdet0, mul_zero]
    have hsum_eq : ∑ i : C,
        (Fintype.card (StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells) : ℚ) =
        ∑ i : Fin m, (p.factorial : ℚ) * (x i * (Matrix.vandermonde (Function.update x i (x i - 1))).det) /
          ∏ j : Fin m, ((b j).factorial : ℚ) := by
      calc ∑ i : C,
              (Fintype.card (StandardTableau (removeCorner shape m i.1 (Finset.mem_filter.mp i.2).2).cells) : ℚ)
          = ∑ i : C, (p.factorial : ℚ) * (x i.1 * (Matrix.vandermonde (Function.update x i.1 (x i.1 - 1))).det) /
              ∏ j : Fin m, ((b j).factorial : ℚ) := by
            apply Finset.sum_congr rfl
            intro i _
            exact hterm_corner i
        _ = ∑ i ∈ C, (p.factorial : ℚ) * (x i * (Matrix.vandermonde (Function.update x i (x i - 1))).det) /
              ∏ j : Fin m, ((b j).factorial : ℚ) :=
            Finset.sum_coe_sort C (fun i => (p.factorial : ℚ) *
              (x i * (Matrix.vandermonde (Function.update x i (x i - 1))).det) /
              ∏ j : Fin m, ((b j).factorial : ℚ))
        _ = ∑ i : Fin m, (p.factorial : ℚ) * (x i * (Matrix.vandermonde (Function.update x i (x i - 1))).det) /
              ∏ j : Fin m, ((b j).factorial : ℚ) := by
            apply Finset.sum_subset (Finset.subset_univ C)
            intro i _ hni
            have hnc : ¬ isCorner shape m i := by
              intro hc; exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
            rw [hterm_noncorner i hnc, mul_zero, zero_div]
    rw [hsum_eq]
    rw [← Finset.sum_div, ← Finset.mul_sum, vandermonde_shift_sum x]
    have hsum_x : ∑ i : Fin m, x i - ∑ i : Fin m, (i.1 : ℚ) = ((p + 1 : ℕ) : ℚ) := by
      have hnat := sum_shiftSeq shape m hm
      rw [hcard] at hnat
      have hq : (∑ i : Fin m, (b i : ℚ)) = ((p + 1 : ℕ) : ℚ) + ∑ i : Fin m, (i.1 : ℚ) := by
        exact_mod_cast hnat
      simp only [x]
      linarith
    rw [hsum_x]
    have hfac : (p.factorial : ℚ) * ((p + 1 : ℕ) : ℚ) = ((p + 1).factorial : ℚ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [← mul_assoc, hfac]

/-! ### Section 5: Skew rotation, setDelta, Maya duality, and main theorem -/

lemma mem_rectangle {m n : ℕ} {c : ℕ × ℕ} :
    c ∈ rectangle m n ↔ c.1 < m ∧ c.2 < n := by
  change c ∈ Finset.range m ×ˢ Finset.range n ↔ _
  simp [Finset.mem_product, Finset.mem_range]

def rectDiagram (m n : ℕ) : YoungDiagram :=
  ⟨rectangle m n, by
    intro c2 c1 hle hc2
    simp only [Finset.mem_coe, mem_rectangle] at hc2 ⊢
    exact ⟨lt_of_le_of_lt hle.1 hc2.1, lt_of_le_of_lt hle.2 hc2.2⟩⟩

lemma rectDiagram_rowLen (m n r : ℕ) :
    (rectDiagram m n).rowLen r = if r < m then n else 0 := by
  apply youngDiagram_rowLen_eq_of_iff
  intro c
  change (r, c) ∈ rectangle m n ↔ _
  simp only [mem_rectangle]
  by_cases hr : r < m <;> simp [hr]

lemma rectDiagram_shiftSeq (m n : ℕ) (i : Fin m) :
    shiftSeq (rectDiagram m n) m i = n + i.1 := by
  unfold shiftSeq
  rw [rectDiagram_rowLen]
  have h : m - 1 - i.1 < m := by omega
  simp [h]

lemma rectDiagram_card (m n : ℕ) : (rectDiagram m n).card = m * n := by
  change (Finset.range m ×ˢ Finset.range n).card = m * n
  simp [Finset.card_product, Finset.card_range]

lemma card_standardTableau_rectangle (m n : ℕ) :
    (Fintype.card (StandardTableau (rectangle m n)) : ℚ) =
      ((m * n).factorial : ℚ) * (superfact m : ℚ) * (superfact n : ℚ) /
        (superfact (m + n) : ℚ) := by
  have hm : ∀ c ∈ (rectDiagram m n).cells, c.1 < m := by
    intro c hc
    exact (mem_rectangle.mp hc).1
  have h := card_standardTableau m (m * n) (rectDiagram m n) (rectDiagram_card m n) hm
  change (Fintype.card (StandardTableau (rectangle m n)) : ℚ) = _ at h
  rw [h]
  simp_rw [rectDiagram_shiftSeq]
  have hvdm : (Matrix.vandermonde (fun i : Fin m => ((n + i.1 : ℕ) : ℚ))).det = (superfact m : ℚ) := by
    rw [← det_vandermonde_fin m, Matrix.det_vandermonde, Matrix.det_vandermonde]
    apply Finset.prod_congr rfl
    intro i _
    apply Finset.prod_congr rfl
    intro j _
    push_cast
    ring
  rw [hvdm]
  have hsf_add : (superfact (m + n) : ℚ) = (superfact n : ℚ) * ∏ i : Fin m, ((n + i.1).factorial : ℚ) := by
    exact_mod_cast superfact_add m n
  have hsn : (superfact n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (superfact_pos n))
  have hprod : (∏ i : Fin m, ((n + i.1).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [hsf_add]
  field_simp [hsn, hprod]

def compShape (shape : YoungDiagram) (m n : ℕ) : YoungDiagram :=
  ⟨(rectangle m n).filter (fun c => (m - 1 - c.1, n - 1 - c.2) ∉ shape.cells), by
    intro c2 c1 hle hc2
    simp only [Finset.mem_coe, Finset.mem_filter, mem_rectangle] at hc2 ⊢
    refine ⟨⟨lt_of_le_of_lt hle.1 hc2.1.1, lt_of_le_of_lt hle.2 hc2.1.2⟩, ?_⟩
    intro hmem
    apply hc2.2
    have hle' : (m - 1 - c2.1, n - 1 - c2.2) ≤ (m - 1 - c1.1, n - 1 - c1.2) :=
      Prod.mk_le_mk.mpr ⟨by have := hle.1; omega, by have := hle.2; omega⟩
    exact shape.isLowerSet hle' hmem⟩

lemma compShape_rowLen (shape : YoungDiagram) (m n r : ℕ) :
    (compShape shape m n).rowLen r = if r < m then n - shape.rowLen (m - 1 - r) else 0 := by
  apply youngDiagram_rowLen_eq_of_iff
  intro c
  change (r, c) ∈ (rectangle m n).filter _ ↔ _
  simp only [Finset.mem_filter, mem_rectangle]
  by_cases hr : r < m
  · simp only [hr, true_and, ↓reduceIte]
    have hmem : (m - 1 - r, n - 1 - c) ∉ shape.cells ↔ shape.rowLen (m - 1 - r) ≤ n - 1 - c := by
      change (m - 1 - r, n - 1 - c) ∉ shape ↔ _
      rw [shape.mem_iff_lt_rowLen, not_lt]
    rw [hmem]
    omega
  · simp [hr]

lemma compShape_shiftSeq (shape : YoungDiagram) (m n : ℕ) (hsub : shape.cells ⊆ rectangle m n)
    (i : Fin m) :
    shiftSeq (compShape shape m n) m i = m + n - 1 - shiftSeq shape m (Fin.rev i) := by
  unfold shiftSeq
  rw [compShape_rowLen]
  have h1 : m - 1 - i.1 < m := by omega
  simp only [h1, ↓reduceIte, Fin.val_rev]
  have h2 : m - 1 - (m - 1 - i.1) = i.1 := by omega
  rw [h2]
  have h3 : m - 1 - (m - (i.1 + 1)) = i.1 := by omega
  rw [h3]
  have hrow_le : shape.rowLen i.1 ≤ n := by
    by_contra hgt
    have hmem : (i.1, n) ∈ shape.cells := shape.mem_iff_lt_rowLen.mpr (not_le.mp hgt)
    have hrect := mem_rectangle.mp (hsub hmem)
    omega
  omega

lemma equiv_standardTableau_skew (shape : YoungDiagram) (m n : ℕ) :
    Nonempty (StandardTableau (rectangle m n \ shape.cells) ≃
      StandardTableau (compShape shape m n).cells) := by
  let rotFun : ℕ × ℕ → ℕ × ℕ := fun c => (m - 1 - c.1, n - 1 - c.2)
  have hrot_mem1 : ∀ c ∈ rectangle m n \ shape.cells, rotFun c ∈ (compShape shape m n).cells := by
    intro c hc
    simp only [Finset.mem_sdiff, mem_rectangle] at hc
    change rotFun c ∈ (rectangle m n).filter _
    simp only [Finset.mem_filter, mem_rectangle, rotFun]
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have h1 : m - 1 - (m - 1 - c.1) = c.1 := by omega
    have h2 : n - 1 - (n - 1 - c.2) = c.2 := by omega
    rw [h1, h2]
    exact hc.2
  have hrot_mem2 : ∀ c ∈ (compShape shape m n).cells, rotFun c ∈ rectangle m n \ shape.cells := by
    intro c hc
    change c ∈ (rectangle m n).filter _ at hc
    simp only [Finset.mem_filter, mem_rectangle] at hc
    simp only [Finset.mem_sdiff, mem_rectangle, rotFun]
    exact ⟨⟨by omega, by omega⟩, hc.2⟩
  let rot : ↥(rectangle m n \ shape.cells) ≃ ↥(compShape shape m n).cells :=
    { toFun := fun c => ⟨rotFun c.1, hrot_mem1 c.1 c.2⟩
      invFun := fun c => ⟨rotFun c.1, hrot_mem2 c.1 c.2⟩
      left_inv := fun c => by
        apply Subtype.ext
        have hc := c.2
        simp only [Finset.mem_sdiff, mem_rectangle] at hc
        exact Prod.ext (by simp [rotFun]; omega) (by simp [rotFun]; omega)
      right_inv := fun c => by
        apply Subtype.ext
        have hc : c.1 ∈ (rectangle m n).filter _ := c.2
        simp only [Finset.mem_filter, mem_rectangle] at hc
        exact Prod.ext (by simp [rotFun]; omega) (by simp [rotFun]; omega) }
  have hcard_eq : (rectangle m n \ shape.cells).card = (compShape shape m n).cells.card := by
    have h := Fintype.card_congr rot
    simpa only [Fintype.card_coe] using h
  let finCast : Fin (rectangle m n \ shape.cells).card ≃ Fin (compShape shape m n).cells.card :=
    Fin.castOrderIso hcard_eq |>.toEquiv
  let revFin1 : Fin (rectangle m n \ shape.cells).card ≃ Fin (rectangle m n \ shape.cells).card :=
    Fin.revPerm
  let revFin2 : Fin (compShape shape m n).cells.card ≃ Fin (compShape shape m n).cells.card :=
    Fin.revPerm
  refine ⟨{
    toFun := fun t =>
      ⟨rot.symm.trans (t.1.trans (revFin1.trans finCast)),
       by
         constructor
         · intro a b hr hc
           have ha := a.2
           have hb := b.2
           change a.1 ∈ (rectangle m n).filter _ at ha
           change b.1 ∈ (rectangle m n).filter _ at hb
           simp only [Finset.mem_filter, mem_rectangle] at ha hb
           have hreq : (rot.symm b).1.1 = (rot.symm a).1.1 := by simp [rot, rotFun, hr]
           have hclt : (rot.symm b).1.2 < (rot.symm a).1.2 := by simp [rot, rotFun]; omega
           have hlt := t.2.1 (rot.symm b) (rot.symm a) hreq hclt
           change (Fin.rev (t.1 (rot.symm a))).1 < (Fin.rev (t.1 (rot.symm b))).1
           simp only [Fin.val_rev]
           have hlt_val : (t.1 (rot.symm b)).1 < (t.1 (rot.symm a)).1 := hlt
           have hbnd := (t.1 (rot.symm a)).2
           omega
         · intro a b hc hr
           have ha := a.2
           have hb := b.2
           change a.1 ∈ (rectangle m n).filter _ at ha
           change b.1 ∈ (rectangle m n).filter _ at hb
           simp only [Finset.mem_filter, mem_rectangle] at ha hb
           have hceq : (rot.symm b).1.2 = (rot.symm a).1.2 := by simp [rot, rotFun, hc]
           have hrlt : (rot.symm b).1.1 < (rot.symm a).1.1 := by simp [rot, rotFun]; omega
           have hlt := t.2.2 (rot.symm b) (rot.symm a) hceq hrlt
           change (Fin.rev (t.1 (rot.symm a))).1 < (Fin.rev (t.1 (rot.symm b))).1
           simp only [Fin.val_rev]
           have hlt_val : (t.1 (rot.symm b)).1 < (t.1 (rot.symm a)).1 := hlt
           have hbnd := (t.1 (rot.symm a)).2
           omega⟩
    invFun := fun t =>
      ⟨rot.trans (t.1.trans (revFin2.trans finCast.symm)),
       by
         constructor
         · intro a b hr hc
           have ha := a.2
           have hb := b.2
           simp only [Finset.mem_sdiff, mem_rectangle] at ha hb
           have hreq : (rot b).1.1 = (rot a).1.1 := by simp [rot, rotFun, hr]
           have hclt : (rot b).1.2 < (rot a).1.2 := by simp [rot, rotFun]; omega
           have hlt := t.2.1 (rot b) (rot a) hreq hclt
           change (Fin.rev (t.1 (rot a))).1 < (Fin.rev (t.1 (rot b))).1
           simp only [Fin.val_rev]
           have hlt_val : (t.1 (rot b)).1 < (t.1 (rot a)).1 := hlt
           have hbnd := (t.1 (rot a)).2
           omega
         · intro a b hc hr
           have ha := a.2
           have hb := b.2
           simp only [Finset.mem_sdiff, mem_rectangle] at ha hb
           have hceq : (rot b).1.2 = (rot a).1.2 := by simp [rot, rotFun, hc]
           have hrlt : (rot b).1.1 < (rot a).1.1 := by simp [rot, rotFun]; omega
           have hlt := t.2.2 (rot b) (rot a) hceq hrlt
           change (Fin.rev (t.1 (rot a))).1 < (Fin.rev (t.1 (rot b))).1
           simp only [Fin.val_rev]
           have hlt_val : (t.1 (rot b)).1 < (t.1 (rot a)).1 := hlt
           have hbnd := (t.1 (rot a)).2
           omega⟩
    left_inv := fun t => by
      apply Subtype.ext
      ext x
      have hcast_val : ∀ {k1 k2 : ℕ} (h : k1 = k2) (v : Fin k1), ((Fin.castOrderIso h).toEquiv v).1 = v.1 :=
        fun _ _ => rfl
      have hcast_symm_val : ∀ {k1 k2 : ℕ} (h : k1 = k2) (v : Fin k2),
          ((Fin.castOrderIso h).toEquiv.symm v).1 = v.1 :=
        fun _ _ => rfl
      simp only [Equiv.trans_apply, Equiv.symm_apply_apply, finCast, revFin1, revFin2,
        Fin.revPerm_apply, hcast_symm_val, hcast_val, Fin.val_rev]
      have hlt := (t.1 x).2
      omega
    right_inv := fun t => by
      apply Subtype.ext
      ext x
      have hcast_val : ∀ {k1 k2 : ℕ} (h : k1 = k2) (v : Fin k1), ((Fin.castOrderIso h).toEquiv v).1 = v.1 :=
        fun _ _ => rfl
      have hcast_symm_val : ∀ {k1 k2 : ℕ} (h : k1 = k2) (v : Fin k2),
          ((Fin.castOrderIso h).toEquiv.symm v).1 = v.1 :=
        fun _ _ => rfl
      simp only [Equiv.trans_apply, Equiv.apply_symm_apply, finCast, revFin1, revFin2,
        Fin.revPerm_apply, hcast_symm_val, hcast_val, Fin.val_rev]
      have hlt := (t.1 x).2
      omega }⟩

def setDelta (S : Finset ℕ) : ℕ :=
  ∏ x ∈ S, ∏ y ∈ S.filter (x < ·), (y - x)

def crossDelta (A B : Finset ℕ) : ℕ :=
  ∏ a ∈ A, ∏ b ∈ B, (if a < b then b - a else a - b)

lemma det_vandermonde_eq_setDelta {m : ℕ} (g : Fin m → ℕ) (hg : StrictMono g) :
    (Matrix.vandermonde (fun i : Fin m => (g i : ℚ))).det =
      (setDelta (Finset.univ.image g) : ℚ) := by
  rw [Matrix.det_vandermonde]
  unfold setDelta
  push_cast
  rw [Finset.prod_image (fun i _ j _ h => hg.injective h)]
  apply Finset.prod_congr rfl
  intro i _
  have hfilt : (Finset.univ.image g).filter (g i < ·) = (Finset.Ioi i).image g := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_Ioi]
    constructor
    · rintro ⟨⟨j, rfl⟩, hlt⟩
      exact ⟨j, hg.lt_iff_lt.mp hlt, rfl⟩
    · rintro ⟨j, hlt, rfl⟩
      exact ⟨⟨j, rfl⟩, hg hlt⟩
  rw [hfilt, Finset.prod_image (fun a _ b _ h => hg.injective h)]
  apply Finset.prod_congr rfl
  intro j hj
  rw [Finset.mem_Ioi] at hj
  have hle : g i ≤ g j := le_of_lt (hg hj)
  rw [Nat.cast_sub hle]

lemma prod_swap_lt (A B : Finset ℕ) (f : ℕ → ℕ → ℕ) :
    ∏ a ∈ A, ∏ b ∈ B.filter (a < ·), f a b = ∏ b ∈ B, ∏ a ∈ A.filter (· < b), f a b := by
  have h1 : ∏ a ∈ A, ∏ b ∈ B.filter (a < ·), f a b =
      ∏ p ∈ (A ×ˢ B).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.prod_sigma A (fun a => B.filter (a < ·)) (fun p => f p.1 p.2)]
    symm
    apply Finset.prod_bij (fun p _ => ⟨p.1, p.2⟩)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hp.1.1, hp.1.2, hp.2⟩
    · intro p1 _ p2 _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      exact Prod.ext h1 h2
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_filter] at hs
      refine ⟨(s.1, s.2), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.1, hs.2.1⟩, hs.2.2⟩
    · intro p _; rfl
  have h2 : ∏ b ∈ B, ∏ a ∈ A.filter (· < b), f a b =
      ∏ p ∈ (A ×ˢ B).filter (fun p => p.1 < p.2), f p.1 p.2 := by
    rw [← Finset.prod_sigma B (fun b => A.filter (· < b)) (fun p => f p.2 p.1)]
    symm
    apply Finset.prod_bij (fun p _ => ⟨p.2, p.1⟩)
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_product] at hp
      simp only [Finset.mem_sigma, Finset.mem_filter]
      exact ⟨hp.1.2, hp.1.1, hp.2⟩
    · intro p1 _ p2 _ heq
      have h1 := congrArg Sigma.fst heq
      have h2 := congrArg Sigma.snd heq
      exact Prod.ext h2 h1
    · intro s hs
      simp only [Finset.mem_sigma, Finset.mem_filter] at hs
      refine ⟨(s.2, s.1), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product]
      exact ⟨⟨hs.2.1, hs.1⟩, hs.2.2⟩
    · intro p _; rfl
  rw [h1, h2]

lemma setDelta_image_sub (N : ℕ) (S : Finset ℕ) (hS : ∀ x ∈ S, x < N) :
    setDelta (S.image (fun x => N - 1 - x)) = setDelta S := by
  unfold setDelta
  have hinj : Set.InjOn (fun x => N - 1 - x) (S : Set ℕ) := by
    intro a ha b hb hab
    dsimp only at hab
    have ha' := hS a ha
    have hb' := hS b hb
    omega
  rw [Finset.prod_image hinj]
  have hinner : ∀ x ∈ S,
      ∏ y ∈ (S.image (fun z => N - 1 - z)).filter (N - 1 - x < ·), (y - (N - 1 - x)) =
      ∏ y ∈ S.filter (· < x), (x - y) := by
    intro x hx
    have hx' := hS x hx
    have hfilt : (S.image (fun z => N - 1 - z)).filter (N - 1 - x < ·) =
        (S.filter (· < x)).image (fun z => N - 1 - z) := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨z, hz, rfl⟩, hlt⟩
        have hz' := hS z hz
        exact ⟨z, ⟨hz, by omega⟩, rfl⟩
      · rintro ⟨z, ⟨hz, hlt⟩, rfl⟩
        have hz' := hS z hz
        exact ⟨⟨z, hz, rfl⟩, by omega⟩
    rw [hfilt, Finset.prod_image (hinj.mono (by intro z hz; exact (Finset.mem_filter.mp hz).1))]
    apply Finset.prod_congr rfl
    intro y hy
    have hy_mem := (Finset.mem_filter.mp hy).1
    have hy_lt : y < x := (Finset.mem_filter.mp hy).2
    have hy' := hS y hy_mem
    omega
  rw [Finset.prod_congr rfl hinner]
  exact (prod_swap_lt S S (fun y x => x - y)).symm

lemma prod_range_sub_eq_factorial (a : ℕ) :
    ∏ x ∈ Finset.range a, (a - x) = a.factorial := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Finset.prod_range_succ']
    simp only [Nat.sub_zero, Nat.succ_sub_succ_eq_sub, ih, Nat.factorial_succ]
    ring

lemma prod_Ico_sub_eq_factorial (a N : ℕ) (ha : a < N) :
    ∏ x ∈ Finset.Ico (a + 1) N, (x - a) = (N - 1 - a).factorial := by
  have hbij : ∏ x ∈ Finset.Ico (a + 1) N, (x - a) =
      ∏ k ∈ Finset.range (N - 1 - a), (k + 1) := by
    apply Finset.prod_bij (fun x _ => x - (a + 1))
    · intro x hx
      rw [Finset.mem_Ico] at hx
      rw [Finset.mem_range]; omega
    · intro x1 hx1 x2 hx2 h
      rw [Finset.mem_Ico] at hx1 hx2; omega
    · intro k hk
      rw [Finset.mem_range] at hk
      refine ⟨k + a + 1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro x hx
      rw [Finset.mem_Ico] at hx; omega
  rw [hbij]
  have hfac : ∀ k : ℕ, ∏ i ∈ Finset.range k, (i + 1) = k.factorial := by
    intro k
    induction k with
    | zero => simp
    | succ k ihk => rw [Finset.prod_range_succ, ihk, Nat.factorial_succ]; ring
  exact hfac (N - 1 - a)

lemma setDelta_range (N : ℕ) : setDelta (Finset.range N) = superfact N := by
  unfold setDelta
  rw [prod_swap_lt (Finset.range N) (Finset.range N) (fun x y => y - x)]
  have hinner : ∀ y ∈ Finset.range N, ∏ x ∈ (Finset.range N).filter (· < y), (y - x) = y.factorial := by
    intro y hy
    rw [Finset.mem_range] at hy
    have hfilt : (Finset.range N).filter (· < y) = Finset.range y := by
      ext x; simp only [Finset.mem_filter, Finset.mem_range]; omega
    rw [hfilt, prod_range_sub_eq_factorial]
  rw [Finset.prod_congr rfl hinner, ← Fin.prod_univ_eq_prod_range]
  rfl

lemma setDelta_union {A B : Finset ℕ} (hdisj : Disjoint A B) :
    setDelta (A ∪ B) = setDelta A * setDelta B * crossDelta A B := by
  unfold setDelta crossDelta
  rw [Finset.prod_union hdisj]
  have hA : ∏ a ∈ A, ∏ y ∈ (A ∪ B).filter (a < ·), (y - a) =
      (∏ a ∈ A, ∏ y ∈ A.filter (a < ·), (y - a)) *
      (∏ a ∈ A, ∏ b ∈ B.filter (a < ·), (b - a)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    rw [Finset.filter_union, Finset.prod_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  have hB : ∏ b ∈ B, ∏ y ∈ (A ∪ B).filter (b < ·), (y - b) =
      (∏ b ∈ B, ∏ a ∈ A.filter (b < ·), (a - b)) *
      (∏ b ∈ B, ∏ y ∈ B.filter (b < ·), (y - b)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro b _
    rw [Finset.filter_union, Finset.prod_union (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
  rw [hA, hB, prod_swap_lt B A (fun b a => a - b)]
  have hcross : (∏ a ∈ A, ∏ b ∈ B.filter (a < ·), (b - a)) *
      (∏ a ∈ A, ∏ b ∈ B.filter (· < a), (a - b)) =
      ∏ a ∈ A, ∏ b ∈ B, (if a < b then b - a else a - b) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a ha
    have hpart : B = B.filter (a < ·) ∪ B.filter (· < a) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hb
        have hne : a ≠ b := fun h => Finset.disjoint_left.mp hdisj ha (h ▸ hb)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact Or.inl ⟨hb, hlt⟩
        · exact Or.inr ⟨hb, hgt⟩
      · rintro (⟨hb, _⟩ | ⟨hb, _⟩) <;> exact hb
    have hdisj' : Disjoint (B.filter (a < ·)) (B.filter (· < a)) := by
      rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_filter] at hb1 hb2
      omega
    conv_rhs => rw [hpart, Finset.prod_union hdisj']
    congr 1
    · apply Finset.prod_congr rfl
      intro b hb; simp [(Finset.mem_filter.mp hb).2]
    · apply Finset.prod_congr rfl
      intro b hb
      have hlt : b < a := (Finset.mem_filter.mp hb).2
      have hnot : ¬ (a < b) := by omega
      simp [hnot]
  calc (∏ a ∈ A, ∏ y ∈ A.filter (a < ·), (y - a)) *
        (∏ a ∈ A, ∏ b ∈ B.filter (a < ·), (b - a)) *
        ((∏ a ∈ A, ∏ b ∈ B.filter (· < a), (a - b)) *
        (∏ b ∈ B, ∏ y ∈ B.filter (b < ·), (y - b)))
      = (∏ a ∈ A, ∏ y ∈ A.filter (a < ·), (y - a)) *
        (∏ b ∈ B, ∏ y ∈ B.filter (b < ·), (y - b)) *
        ((∏ a ∈ A, ∏ b ∈ B.filter (a < ·), (b - a)) *
        (∏ a ∈ A, ∏ b ∈ B.filter (· < a), (a - b))) := by ring
    _ = (∏ a ∈ A, ∏ y ∈ A.filter (a < ·), (y - a)) *
        (∏ b ∈ B, ∏ y ∈ B.filter (b < ·), (y - b)) *
        (∏ a ∈ A, ∏ b ∈ B, (if a < b then b - a else a - b)) := by rw [hcross]

lemma prod_fact_complement {N : ℕ} {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hun : A ∪ B = Finset.range N) :
    ∏ a ∈ A, (a.factorial * (N - 1 - a).factorial) = (setDelta A) ^ 2 * crossDelta A B := by
  have hsingle : ∀ a ∈ A, a.factorial * (N - 1 - a).factorial =
      ∏ x ∈ (Finset.range N).erase a, (if a < x then x - a else a - x) := by
    intro a ha
    have ha_lt : a < N := Finset.mem_range.mp (hun ▸ Finset.mem_union_left B ha)
    have hsplit : (Finset.range N).erase a = Finset.range a ∪ Finset.Ico (a + 1) N := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
      omega
    have hdisj_r : Disjoint (Finset.range a) (Finset.Ico (a + 1) N) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_range] at hx1
      rw [Finset.mem_Ico] at hx2
      omega
    rw [hsplit, Finset.prod_union hdisj_r]
    rw [← prod_range_sub_eq_factorial a, ← prod_Ico_sub_eq_factorial a N ha_lt]
    congr 1
    · apply Finset.prod_congr rfl
      intro x hx
      rw [Finset.mem_range] at hx
      have hnot : ¬ (a < x) := by omega
      simp [hnot]
    · apply Finset.prod_congr rfl
      intro x hx
      rw [Finset.mem_Ico] at hx
      have hlt : a < x := by omega
      simp [hlt]
  rw [Finset.prod_congr rfl hsingle]
  have herase : ∀ a ∈ A, (Finset.range N).erase a = A.erase a ∪ B := by
    intro a ha
    rw [← hun, Finset.erase_union_distrib, Finset.erase_eq_of_notMem (Finset.disjoint_left.mp hdisj ha)]
  have hprod_split : ∏ a ∈ A, ∏ x ∈ (Finset.range N).erase a, (if a < x then x - a else a - x) =
      (∏ a ∈ A, ∏ x ∈ A.erase a, (if a < x then x - a else a - x)) * crossDelta A B := by
    unfold crossDelta
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a ha
    rw [herase a ha, Finset.prod_union (hdisj.mono (Finset.erase_subset _ _) le_rfl)]
  rw [hprod_split]
  congr 1
  have hA_sq : ∏ a ∈ A, ∏ x ∈ A.erase a, (if a < x then x - a else a - x) =
      (∏ a ∈ A, ∏ x ∈ A.filter (a < ·), (x - a)) *
      (∏ a ∈ A, ∏ x ∈ A.filter (· < a), (a - x)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro a _
    have hpart : A.erase a = A.filter (a < ·) ∪ A.filter (· < a) := by
      ext x
      simp only [Finset.mem_erase, Finset.mem_union, Finset.mem_filter]
      by_cases hx : x ∈ A <;> simp [hx] <;> omega
    have hdisj' : Disjoint (A.filter (a < ·)) (A.filter (· < a)) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      simp only [Finset.mem_filter] at hx1 hx2
      omega
    rw [hpart, Finset.prod_union hdisj']
    congr 1
    · apply Finset.prod_congr rfl
      intro x hx; simp [(Finset.mem_filter.mp hx).2]
    · apply Finset.prod_congr rfl
      intro x hx
      have hlt : x < a := (Finset.mem_filter.mp hx).2
      have hnot : ¬ (a < x) := by omega
      simp [hnot]
  rw [hA_sq, ← prod_swap_lt A A (fun x a => a - x)]
  unfold setDelta
  ring

lemma maya_identity {N : ℕ} {A B : Finset ℕ} (hdisj : Disjoint A B)
    (hun : A ∪ B = Finset.range N) :
    setDelta B * ∏ a ∈ A, (a.factorial * (N - 1 - a).factorial) =
      setDelta A * superfact N := by
  rw [prod_fact_complement hdisj hun, ← setDelta_range N, ← hun, setDelta_union hdisj]
  ring

theorem main_proof :
    ∀ (m n : ℕ), 0 < m → 0 < n → ∀ shape : YoungDiagram,
      shape.cells ⊆ rectangle m n →
      Nonempty
        ((BoundedTableau shape m × BoundedTableau shape.transpose n ×
            StandardTableau (rectangle m n)) ≃
          (↥((rectangle m n).powersetCard shape.card) × StandardTableau shape.cells ×
            StandardTableau (rectangle m n \ shape.cells))) := by
  intro m n _ _ shape hsub
  refine ⟨Fintype.equivOfCardEq ?_⟩
  apply Nat.cast_injective (R := ℚ)
  simp only [Fintype.card_prod, Fintype.card_coe, Finset.card_powersetCard, Nat.cast_mul]
  have hm_shape : ∀ c ∈ shape.cells, c.1 < m := fun c hc => (mem_rectangle.mp (hsub hc)).1
  have hn_shape : ∀ c ∈ shape.cells, c.2 < n := fun c hc => (mem_rectangle.mp (hsub hc)).2
  have hn_trans : ∀ c ∈ shape.transpose.cells, c.1 < n := by
    intro c hc
    have hmem : (c.2, c.1) ∈ shape.cells := by
      change (c.2, c.1) ∈ shape
      exact shape.mem_transpose.mp hc
    exact hn_shape (c.2, c.1) hmem
  have hm_comp : ∀ c ∈ (compShape shape m n).cells, c.1 < m := by
    intro c hc
    change c ∈ (rectangle m n).filter _ at hc
    exact (mem_rectangle.mp (Finset.mem_filter.mp hc).1).1
  have hrect_card : (rectangle m n).card = m * n := rectDiagram_card m n
  have hp_le : shape.card ≤ m * n := by
    rw [← hrect_card]
    exact Finset.card_le_card hsub
  have hsdiff_card : (rectangle m n \ shape.cells).card = m * n - shape.card := by
    rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hrect_card]
  obtain ⟨hskew⟩ := equiv_standardTableau_skew shape m n
  have hcomp_card_eq : (compShape shape m n).card = m * n - shape.card := by
    change (compShape shape m n).cells.card = _
    have hcells : (compShape shape m n).cells.card = (rectangle m n \ shape.cells).card := by
      apply Finset.card_bij (fun c _ => (m - 1 - c.1, n - 1 - c.2))
      · intro c hc
        change c ∈ (rectangle m n).filter _ at hc
        simp only [Finset.mem_filter, mem_rectangle] at hc
        simp only [Finset.mem_sdiff, mem_rectangle]
        exact ⟨⟨by omega, by omega⟩, hc.2⟩
      · intro c1 hc1 c2 hc2 heq
        change c1 ∈ (rectangle m n).filter _ at hc1
        change c2 ∈ (rectangle m n).filter _ at hc2
        simp only [Finset.mem_filter, mem_rectangle] at hc1 hc2
        have h1 := congrArg Prod.fst heq
        have h2 := congrArg Prod.snd heq
        simp only at h1 h2
        exact Prod.ext (by omega) (by omega)
      · intro c hc
        simp only [Finset.mem_sdiff, mem_rectangle] at hc
        refine ⟨(m - 1 - c.1, n - 1 - c.2), ?_, ?_⟩
        · change (m - 1 - c.1, n - 1 - c.2) ∈ (rectangle m n).filter _
          simp only [Finset.mem_filter, mem_rectangle]
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          have e1 : m - 1 - (m - 1 - c.1) = c.1 := by omega
          have e2 : n - 1 - (n - 1 - c.2) = c.2 := by omega
          rw [e1, e2]; exact hc.2
        · exact Prod.ext (by simp; omega) (by simp; omega)
    rw [hcells, hsdiff_card]
  -- Rewrite all 6 cardinalities
  rw [card_boundedTableau_eq_vandermonde_div m shape hm_shape]
  rw [card_boundedTableau_eq_vandermonde_div n shape.transpose hn_trans]
  rw [card_standardTableau_rectangle m n]
  rw [hrect_card]
  rw [card_standardTableau m shape.card shape rfl hm_shape]
  rw [Fintype.card_congr hskew]
  rw [card_standardTableau m (m * n - shape.card) (compShape shape m n) hcomp_card_eq hm_comp]
  -- Express Vandermonde determinants via setDelta of A and B
  let b : Fin m → ℕ := shiftSeq shape m
  let c : Fin n → ℕ := shiftSeq shape.transpose n
  let A : Finset ℕ := Finset.univ.image b
  let A' : Finset ℕ := Finset.univ.image c
  let B : Finset ℕ := A'.image (fun x => m + n - 1 - x)
  have hb_lt : ∀ i : Fin m, b i < m + n := by
    intro i
    simp only [b, shiftSeq]
    have hr : shape.rowLen (m - 1 - i.1) ≤ n := by
      by_contra hgt
      have hmem : (m - 1 - i.1, n) ∈ shape.cells := shape.mem_iff_lt_rowLen.mpr (not_le.mp hgt)
      have := hn_shape _ hmem
      omega
    omega
  have hc_lt : ∀ j : Fin n, c j < m + n := by
    intro j
    simp only [c, shiftSeq, YoungDiagram.rowLen_transpose]
    have hc_le : shape.colLen (n - 1 - j.1) ≤ m := by
      by_contra hgt
      have hmem : (m, n - 1 - j.1) ∈ shape.cells := shape.mem_iff_lt_colLen.mpr (not_le.mp hgt)
      have := hm_shape _ hmem
      omega
    omega
  have hA_sub : A ⊆ Finset.range (m + n) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact Finset.mem_range.mpr (hb_lt i)
  have hB_sub : B ⊆ Finset.range (m + n) := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
    rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
    have := hc_lt j
    exact Finset.mem_range.mpr (by omega)
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    rcases Finset.mem_image.mp hxA with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp hxB with ⟨y, hyA', hxy⟩
    rcases Finset.mem_image.mp hyA' with ⟨j, _, rfl⟩
    have hci := hc_lt j
    have hsum : b i + c j = m + n - 1 := by omega
    simp only [b, c, shiftSeq, YoungDiagram.rowLen_transpose] at hsum
    let r := m - 1 - i.1
    let k := n - 1 - j.1
    have hrc : shape.rowLen r + shape.colLen k = r + k + 1 := by
      simp only [r, k]; omega
    by_cases hmem : (r, k) ∈ shape
    · have h1 := shape.mem_iff_lt_rowLen.mp hmem
      have h2 := shape.mem_iff_lt_colLen.mp hmem
      omega
    · have h1 : shape.rowLen r ≤ k := not_lt.mp (fun h => hmem (shape.mem_iff_lt_rowLen.mpr h))
      have h2 : shape.colLen k ≤ r := not_lt.mp (fun h => hmem (shape.mem_iff_lt_colLen.mpr h))
      omega
  have hA_card : A.card = m := by
    rw [Finset.card_image_of_injective _ (shiftSeq_strictMono shape m).injective, Finset.card_fin]
  have hA'_card : A'.card = n := by
    rw [Finset.card_image_of_injective _ (shiftSeq_strictMono shape.transpose n).injective, Finset.card_fin]
  have hB_card : B.card = n := by
    rw [Finset.card_image_of_injOn]
    · exact hA'_card
    · intro x hx y hy hxy
      dsimp only at hxy
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      have hi := hc_lt i
      have hj := hc_lt j
      omega
  have hun : A ∪ B = Finset.range (m + n) := by
    apply Finset.eq_of_subset_of_card_le (Finset.union_subset hA_sub hB_sub)
    rw [Finset.card_union_of_disjoint hdisj, hA_card, hB_card, Finset.card_range]
  -- Rewrite determinants to setDelta A and setDelta B
  have hdet_b : (Matrix.vandermonde (fun i : Fin m => (shiftSeq shape m i : ℚ))).det = (setDelta A : ℚ) :=
    det_vandermonde_eq_setDelta b (shiftSeq_strictMono shape m)
  have hdet_c : (Matrix.vandermonde (fun j : Fin n => (shiftSeq shape.transpose n j : ℚ))).det = (setDelta B : ℚ) := by
    rw [det_vandermonde_eq_setDelta c (shiftSeq_strictMono shape.transpose n)]
    have hA'_lt : ∀ y ∈ A', y < m + n := by
      intro y hy
      rcases Finset.mem_image.mp hy with ⟨j, _, rfl⟩
      exact hc_lt j
    rw [← setDelta_image_sub (m + n) A' hA'_lt]
  have hdet_comp : (Matrix.vandermonde (fun i : Fin m => (shiftSeq (compShape shape m n) m i : ℚ))).det =
      (setDelta A : ℚ) := by
    rw [det_vandermonde_eq_setDelta (shiftSeq (compShape shape m n) m)
      (shiftSeq_strictMono (compShape shape m n) m)]
    have himg : Finset.univ.image (shiftSeq (compShape shape m n) m) = A.image (fun x => m + n - 1 - x) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, A]
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨b (Fin.rev i), ⟨Fin.rev i, rfl⟩, (compShape_shiftSeq shape m n hsub i).symm⟩
      · rintro ⟨x, ⟨i, rfl⟩, rfl⟩
        refine ⟨Fin.rev i, ?_⟩
        rw [compShape_shiftSeq shape m n hsub (Fin.rev i), Fin.rev_rev]
    rw [himg]
    have hA_lt : ∀ x ∈ A, x < m + n := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
      exact hb_lt i
    rw [setDelta_image_sub (m + n) A hA_lt]
  rw [hdet_b, hdet_c, hdet_comp]
  -- Rewrite factorial products in terms of A
  have hprod_b : (∏ i : Fin m, ((shiftSeq shape m i).factorial : ℚ)) =
      (∏ a ∈ A, (a.factorial : ℚ)) := by
    rw [Finset.prod_image (fun i _ j _ h => (shiftSeq_strictMono shape m).injective h)]
  have hprod_comp : (∏ i : Fin m, ((shiftSeq (compShape shape m n) m i).factorial : ℚ)) =
      (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ)) := by
    simp_rw [compShape_shiftSeq shape m n hsub]
    calc (∏ i : Fin m, ((m + n - 1 - shiftSeq shape m i.rev).factorial : ℚ))
        = (∏ i : Fin m, ((m + n - 1 - b (Fin.revPerm i)).factorial : ℚ)) := rfl
      _ = (∏ i : Fin m, ((m + n - 1 - b i).factorial : ℚ)) :=
          Equiv.prod_comp Fin.revPerm (fun i : Fin m => ((m + n - 1 - b i).factorial : ℚ))
      _ = (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ)) :=
          (Finset.prod_image (f := fun a => ((m + n - 1 - a).factorial : ℚ)) (g := b)
            (fun i _ j _ h => (shiftSeq_strictMono shape m).injective h)).symm
  rw [hprod_b, hprod_comp]
  -- Rewrite choose as factorial ratio
  have hchoose : (((m * n).choose shape.card : ℕ) : ℚ) =
      ((m * n).factorial : ℚ) / ((shape.card.factorial : ℚ) * ((m * n - shape.card).factorial : ℚ)) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hp_le
    have hq : (((m * n).choose shape.card : ℕ) : ℚ) * (shape.card.factorial : ℚ) *
        ((m * n - shape.card).factorial : ℚ) = ((m * n).factorial : ℚ) := by
      exact_mod_cast hnat
    have h1 : (shape.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2 : ((m * n - shape.card).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    field_simp [h1, h2]
    linarith
  rw [hchoose]
  -- Final algebraic cancellation using maya_identity
  have hmaya : (setDelta B : ℚ) * (∏ a ∈ A, (a.factorial : ℚ)) *
      (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ)) =
      (setDelta A : ℚ) * (superfact (m + n) : ℚ) := by
    have hm_nat := maya_identity hdisj hun
    rw [Finset.prod_mul_distrib] at hm_nat
    have hm_q : (setDelta B : ℚ) * ((∏ a ∈ A, (a.factorial : ℚ)) *
        (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ))) =
        (setDelta A : ℚ) * (superfact (m + n) : ℚ) := by
      exact_mod_cast hm_nat
    linarith
  have hsm : (superfact m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (superfact_pos m))
  have hsn : (superfact n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (superfact_pos n))
  have hsmn : (superfact (m + n) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (superfact_pos (m + n)))
  have hpf : (shape.card.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hqf : ((m * n - shape.card).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpa : (∏ a ∈ A, (a.factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpb : (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun a _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp [hsm, hsn, hsmn, hpf, hqf, hpa, hpb]
  calc (setDelta A : ℚ) * (setDelta B : ℚ) *
        (∏ a ∈ A, (a.factorial : ℚ)) * (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ))
      = (setDelta A : ℚ) *
        ((setDelta B : ℚ) * (∏ a ∈ A, (a.factorial : ℚ)) *
          (∏ a ∈ A, ((m + n - 1 - a).factorial : ℚ))) := by ring
    _ = (setDelta A : ℚ) * ((setDelta A : ℚ) * (superfact (m + n) : ℚ)) := by rw [hmaya]
    _ = (setDelta A : ℚ) ^ 2 * (superfact (m + n) : ℚ) := by ring

end OMA_mo_270482_Proof

theorem OMA.solution : type_of% @OMA.S_mo_270482.main :=
  OMA_mo_270482_Proof.main_proof

