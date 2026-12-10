import OMAStatements.S_mo_412556

/-!
# Proof of the elliptope relaxation and Grothendieck constant-factor bound (MO 412556)
-/

open MeasureTheory Filter Set
open scoped Topology BigOperators NNReal

namespace OMA.P_mo_412556

open OMA.S_mo_412556

/-! ### Section 1: Basic properties of `bilinMax`, `IsElliptope`, and PSD shift -/

private lemma krivineConst_pos : 0 < krivineConst := by
  have hsqrt : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hlog : 0 < Real.log (1 + √2) := Real.log_pos (by linarith)
  unfold krivineConst
  exact div_pos Real.pi_pos (by positivity)

private lemma blockSym_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (blockSym A).IsHermitian := by
  ext i j
  rcases i with i | i <;> rcases j with j | j <;> simp [blockSym, Matrix.fromBlocks]

private lemma isElliptope_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsElliptope (1 : Matrix ι ι ℝ) :=
  ⟨Matrix.PosSemidef.one, fun i => Matrix.one_apply_eq i⟩

private lemma isElliptope_entry_abs_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : Matrix ι ι ℝ} (hC : IsElliptope C) (k l : ι) :
    |C k l| ≤ 1 := by
  rcases Matrix.posSemidef_iff_dotProduct_mulVec.mp hC.1 with ⟨hSym, hQuad⟩
  by_cases hkl : k = l
  · subst hkl
    rw [hC.2 k]
    norm_num
  · have hsym : C l k = C k l := by
      have := congrFun (congrFun hSym.eq k) l
      simpa using this
    have hsplitL (a b : ℝ) (g : ι → ℝ) :
        (∑ t : ι, (if t = k then a else if t = l then b else 0) * g t) = a * g k + b * g l := by
      have hfun : (fun t : ι => (if t = k then a else if t = l then b else 0) * g t) =
          fun t => (if t = k then a * g t else 0) + (if t = l then b * g t else 0) := by
        ext t
        by_cases htk : t = k
        · subst htk
          simp [hkl]
        · by_cases htl : t = l
          · subst htl
            simp [htk]
          · simp [htk, htl]
      rw [hfun, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.sum_ite_eq']
      simp
    have hsplitR (a b : ℝ) (g : ι → ℝ) :
        (∑ s : ι, g s * (if s = k then a else if s = l then b else 0)) = g k * a + g l * b := by
      simpa only [mul_comm] using hsplitL a b g
    have hexp (a b : ℝ) :
        star (fun t => if t = k then a else if t = l then b else 0) ⬝ᵥ
          C.mulVec (fun t => if t = k then a else if t = l then b else 0) =
        a * a * C k k + a * b * C k l + b * a * C l k + b * b * C l l := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
      rw [hsplitL a b (fun t => ∑ s : ι, C t s * (if s = k then a else if s = l then b else 0))]
      rw [hsplitR a b (fun s => C k s), hsplitR a b (fun s => C l s)]
      ring
    have hpos := hQuad (fun t => if t = k then (1 : ℝ) else if t = l then 1 else 0)
    have hneg := hQuad (fun t => if t = k then (1 : ℝ) else if t = l then -1 else 0)
    rw [hexp 1 1, hC.2 k, hC.2 l, hsym] at hpos
    rw [hexp 1 (-1), hC.2 k, hC.2 l, hsym] at hneg
    exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma trace_mul_blockSym {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hSym : C.IsHermitian) :
    (C * blockSym A).trace = ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * A i j := by
  have hC : ∀ i j : Fin n, C (Sum.inr j) (Sum.inl i) = C (Sum.inl i) (Sum.inr j) := by
    intro i j
    have := congrFun (congrFun hSym.eq (Sum.inl i)) (Sum.inr j)
    simpa using this
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_sum_type, blockSym,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, mul_zero, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
  have hswap :
      (∑ i : Fin n, ∑ j : Fin n, C (Sum.inr i) (Sum.inl j) * ((1 / 2 : ℝ) * A j i)) =
      ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * ((1 / 2 : ℝ) * A i j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hC i j]
  rw [hswap, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private def signFun {n : ℕ} (b : Fin n → Bool) : Fin n → ℝ :=
  fun i => if b i then 1 else -1

private lemma isSignVec_signFun {n : ℕ} (b : Fin n → Bool) : IsSignVec (signFun b) := by
  intro i
  cases h : b i <;> simp [signFun, h]

private lemma exists_signFun_eq {n : ℕ} {x : Fin n → ℝ} (hx : IsSignVec x) :
    ∃ b : Fin n → Bool, signFun b = x := by
  classical
  refine ⟨fun i => decide (x i = 1), funext fun i => ?_⟩
  rcases hx i with h | h <;> simp [signFun, h]
  norm_num

private lemma bilinMax_properties {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    0 ≤ bilinMax A ∧
    (∃ x y : Fin n → ℝ, IsSignVec x ∧ IsSignVec y ∧ x ⬝ᵥ A.mulVec y = bilinMax A) ∧
    (∀ x y : Fin n → ℝ, IsSignVec x → IsSignVec y → x ⬝ᵥ A.mulVec y ≤ bilinMax A) := by
  classical
  let S : Set ℝ := { v : ℝ | ∃ x y : Fin n → ℝ, IsSignVec x ∧ IsSignVec y ∧ v = x ⬝ᵥ A.mulVec y }
  let F : Finset ((Fin n → Bool) × (Fin n → Bool)) := Finset.univ
  let g : ((Fin n → Bool) × (Fin n → Bool)) → ℝ := fun p => signFun p.1 ⬝ᵥ A.mulVec (signFun p.2)
  have hS : S = ↑(F.image g) := by
    ext v
    simp only [Finset.mem_coe, Finset.mem_image, S, Set.mem_ofPred_eq, g]
    constructor
    · rintro ⟨x, y, hx, hy, rfl⟩
      obtain ⟨bx, rfl⟩ := exists_signFun_eq hx
      obtain ⟨by_, rfl⟩ := exists_signFun_eq hy
      exact ⟨(bx, by_), Finset.mem_univ _, rfl⟩
    · rintro ⟨⟨bx, by_⟩, _, hbv⟩
      exact ⟨signFun bx, signFun by_, isSignVec_signFun bx, isSignVec_signFun by_, hbv.symm⟩
  have hBdd : BddAbove S := by
    rw [hS]
    exact Finset.bddAbove (F.image g)
  have hle : ∀ x y : Fin n → ℝ, IsSignVec x → IsSignVec y → x ⬝ᵥ A.mulVec y ≤ bilinMax A := by
    intro x y hx hy
    exact le_csSup hBdd ⟨x, y, hx, hy, rfl⟩
  obtain ⟨⟨bx, by_⟩, _, hmax⟩ := Finset.exists_max_image F g Finset.univ_nonempty
  have hmem : g (bx, by_) ∈ S :=
    ⟨signFun bx, signFun by_, isSignVec_signFun bx, isSignVec_signFun by_, rfl⟩
  have hsup : bilinMax A = g (bx, by_) := by
    apply le_antisymm
    · exact csSup_le ⟨g (bx, by_), hmem⟩ fun v hv => by
        have hv' : v ∈ (F.image g : Set ℝ) := hS ▸ hv
        rcases Finset.mem_image.mp (Finset.mem_coe.mp hv') with ⟨p, hp, rfl⟩
        exact hmax p hp
    · exact le_csSup hBdd hmem
  let x₀ : Fin n → ℝ := fun _ => 1
  let y₀ : Fin n → ℝ := fun j => if 0 ≤ ∑ i : Fin n, A i j then 1 else -1
  have hx₀ : IsSignVec x₀ := fun _ => Or.inl rfl
  have hy₀ : IsSignVec y₀ := fun j => by dsimp [y₀]; split_ifs <;> simp
  have hnonneg : 0 ≤ x₀ ⬝ᵥ A.mulVec y₀ := by
    have heq : x₀ ⬝ᵥ A.mulVec y₀ = ∑ j : Fin n, (∑ i : Fin n, A i j) * y₀ j := by
      simp only [dotProduct, Matrix.mulVec, x₀, one_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_mul]
    rw [heq]
    refine Finset.sum_nonneg fun j _ => ?_
    dsimp [y₀]
    split_ifs <;> linarith
  exact ⟨hnonneg.trans (hle x₀ y₀ hx₀ hy₀),
    ⟨signFun bx, signFun by_, isSignVec_signFun bx, isSignVec_signFun by_, hsup.symm⟩, hle⟩

private lemma elliptope_bddAbove {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    BddAbove { v : ℝ | ∃ C : Matrix ι ι ℝ, IsElliptope C ∧ v = (C * M).trace } := by
  refine ⟨∑ k : ι, ∑ l : ι, |M l k|, ?_⟩
  rintro v ⟨C, hC, rfl⟩
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  calc
    ∑ k : ι, ∑ l : ι, C k l * M l k
        ≤ ∑ k : ι, ∑ l : ι, |C k l * M l k| :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => le_abs_self _
    _ = ∑ k : ι, ∑ l : ι, |C k l| * |M l k| := by
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => abs_mul _ _
    _ ≤ ∑ k : ι, ∑ l : ι, 1 * |M l k| :=
      Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
        mul_le_mul_of_nonneg_right (isElliptope_entry_abs_le_one hC k l) (abs_nonneg _)
    _ = ∑ k : ι, ∑ l : ι, |M l k| := by simp

private lemma elliptope_exists_max {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsElliptope C ∧ (C * blockSym A).trace = elliptopeRelax (blockSym A) := by
  let ι := Fin n ⊕ Fin n
  let E : Set (Matrix ι ι ℝ) := { C | IsElliptope C }
  have hcont_entry (k l : ι) : Continuous (fun C : Matrix ι ι ℝ => C k l) :=
    (continuous_apply l).comp (continuous_apply k)
  have hE_closed : IsClosed E := by
    have hEq : E = ({ C : Matrix ι ι ℝ | ∀ k l, C l k = C k l } ∩
        ⋂ x : ι → ℝ, { C : Matrix ι ι ℝ | 0 ≤ x ⬝ᵥ C.mulVec x }) ∩
        ⋂ i : ι, { C : Matrix ι ι ℝ | C i i = 1 } := by
      ext C
      simp only [E, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, IsElliptope,
        Matrix.posSemidef_iff_dotProduct_mulVec]
      constructor
      · rintro ⟨⟨hSym, hQuad⟩, hDiag⟩
        refine ⟨⟨fun k l => ?_, fun x => ?_⟩, hDiag⟩
        · have := congrFun (congrFun hSym.eq k) l
          simpa using this
        · simpa using hQuad x
      · rintro ⟨⟨hSym, hQuad⟩, hDiag⟩
        refine ⟨⟨?_, fun x => by simpa using hQuad x⟩, hDiag⟩
        ext k l
        simpa using hSym k l
    rw [hEq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · rw [show { C : Matrix ι ι ℝ | ∀ k l, C l k = C k l } =
          ⋂ k : ι, ⋂ l : ι, { C : Matrix ι ι ℝ | C l k = C k l } by ext; simp]
      exact isClosed_iInter fun k => isClosed_iInter fun l =>
        isClosed_eq (hcont_entry l k) (hcont_entry k l)
    · refine isClosed_iInter fun x => ?_
      have hcont_quad : Continuous (fun C : Matrix ι ι ℝ => x ⬝ᵥ C.mulVec x) := by
        simp only [dotProduct, Matrix.mulVec]
        exact continuous_finsetSum _ fun k _ =>
          continuous_const.mul (continuous_finsetSum _ fun l _ =>
            (hcont_entry k l).mul continuous_const)
      exact isClosed_Ici.preimage hcont_quad
    · refine isClosed_iInter fun i => isClosed_eq (hcont_entry i i) continuous_const
  let box : Set (Matrix ι ι ℝ) := Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (-1 : ℝ) 1
  have hbox_compact : IsCompact box :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hE_sub : E ⊆ box := by
    intro C hC k _ l _
    exact abs_le.mp (isElliptope_entry_abs_le_one hC k l)
  have hE_compact : IsCompact E := IsCompact.of_isClosed_subset hbox_compact hE_closed hE_sub
  have hE_ne : E.Nonempty := ⟨1, isElliptope_one⟩
  have hcont_obj : Continuous (fun C : Matrix ι ι ℝ => (C * blockSym A).trace) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    exact continuous_finsetSum _ fun k _ => continuous_finsetSum _ fun l _ =>
      (hcont_entry k l).mul continuous_const
  obtain ⟨C, hCE, hCmax⟩ := hE_compact.exists_isMaxOn hE_ne hcont_obj.continuousOn
  refine ⟨C, hCE, le_antisymm ?_ ?_⟩
  · exact le_csSup (elliptope_bddAbove (blockSym A)) ⟨C, hCE, rfl⟩
  · exact csSup_le ⟨(1 * blockSym A).trace, ⟨1, isElliptope_one, rfl⟩⟩ fun v ⟨C', hC', hv⟩ => by
      subst hv
      exact hCmax hC'

private lemma bilinMax_le_elliptopeRelax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    bilinMax A ≤ elliptopeRelax (blockSym A) := by
  obtain ⟨x, y, hx, hy, hxy⟩ := (bilinMax_properties A).2.1
  rw [← hxy]
  let z : Fin n ⊕ Fin n → ℝ := Sum.elim x y
  let C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ := Matrix.vecMulVec z z
  have hC_sym : C.IsHermitian := by
    ext k l
    simp [C, Matrix.vecMulVec_apply, mul_comm]
  have hC_psd : C.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hC_sym, fun v => ?_⟩
    have hv : star v ⬝ᵥ C.mulVec v = (z ⬝ᵥ v) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, C, Matrix.vecMulVec_apply, Pi.star_apply, star_trivial]
      rw [sq]
      simp_rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
      ring
    rw [hv]
    exact sq_nonneg _
  have hC_diag : ∀ k, C k k = 1 := by
    intro k
    rcases k with i | j
    · rcases hx i with h | h <;> simp [C, z, Matrix.vecMulVec_apply, h]
    · rcases hy j with h | h <;> simp [C, z, Matrix.vecMulVec_apply, h]
  have hC_ell : IsElliptope C := ⟨hC_psd, hC_diag⟩
  have htrace : (C * blockSym A).trace = x ⬝ᵥ A.mulVec y := by
    rw [trace_mul_blockSym A hC_sym]
    simp only [C, z, Matrix.vecMulVec_apply, Sum.elim_inl, Sum.elim_inr, dotProduct, Matrix.mulVec]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [← htrace]
  exact le_csSup (elliptope_bddAbove (blockSym A)) ⟨C, hC_ell, rfl⟩

private lemma csSup_image_add {S : Set ℝ} (hne : S.Nonempty) (hbdd : BddAbove S) (c : ℝ) :
    sSup { v : ℝ | ∃ s ∈ S, v = s + c } = sSup S + c := by
  let S' : Set ℝ := { v : ℝ | ∃ s ∈ S, v = s + c }
  have hne' : S'.Nonempty := let ⟨s, hs⟩ := hne; ⟨s + c, s, hs, rfl⟩
  apply le_antisymm
  · exact csSup_le hne' fun v ⟨s, hs, hv⟩ => by
      subst hv
      linarith [le_csSup hbdd hs]
  · rw [← le_sub_iff_add_le]
    exact csSup_le hne fun s hs => by
      rw [le_sub_iff_add_le]
      exact le_csSup (by
        obtain ⟨M, hM⟩ := hbdd
        exact ⟨M + c, fun v ⟨t, ht, hv⟩ => by subst hv; linarith [hM ht]⟩)
        ⟨s, hs, rfl⟩

private lemma psd_shift_property {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧
      (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)).PosSemidef ∧
      (∀ C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ, IsElliptope C →
        (C * (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ))).trace =
          (C * blockSym A).trace + (2 * (n : ℝ)) * r) ∧
      elliptopeRelax (blockSym A) =
        elliptopeRelax (blockSym A + r • (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ)) -
          (2 * (n : ℝ)) * r := by
  let ι := Fin n ⊕ Fin n
  let r : ℝ := ∑ k : ι, ∑ l : ι, |(blockSym A) k l|
  have htr_add : ∀ C : Matrix ι ι ℝ, IsElliptope C →
      (C * (blockSym A + r • (1 : Matrix ι ι ℝ))).trace =
        (C * blockSym A).trace + (2 * (n : ℝ)) * r := by
    intro C hC
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      smul_eq_mul]
    have hCtr : C.trace = 2 * (n : ℝ) := by
      simp only [Matrix.trace, Matrix.diag, hC.2, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
      rw [Fintype.card_sum, Fintype.card_fin]
      push_cast
      ring
    rw [hCtr]
    ring
  refine ⟨r, Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _, ?_, htr_add, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext k l
      have hsym := congrFun (congrFun (blockSym_isHermitian A).eq k) l
      simp only [Matrix.conjTranspose_apply, Matrix.add_apply, Matrix.smul_apply,
        smul_eq_mul, star_trivial] at hsym ⊢
      by_cases hkl : k = l
      · subst hkl
        simp
      · simp [Matrix.one_apply_ne hkl, Matrix.one_apply_ne (Ne.symm hkl), hsym]
    · intro v
      have hmv (k : ι) : (blockSym A + r • (1 : Matrix ι ι ℝ)).mulVec v k =
          (blockSym A).mulVec v k + r * v k := by
        simp only [Matrix.mulVec, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
        simp [dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq]
      have hv_sum : (star v) ⬝ᵥ (blockSym A + r • (1 : Matrix ι ι ℝ)).mulVec v =
          (v ⬝ᵥ (blockSym A).mulVec v) + r * ∑ m : ι, v m ^ 2 := by
        simp only [dotProduct, Pi.star_apply, star_trivial, hmv, mul_add, Finset.sum_add_distrib]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        ring
      rw [hv_sum]
      have hbound : -(v ⬝ᵥ (blockSym A).mulVec v) ≤ r * ∑ m : ι, v m ^ 2 := by
        have h1 : -(v ⬝ᵥ (blockSym A).mulVec v) ≤
            ∑ k : ι, ∑ l : ι, |(blockSym A) k l| * |v k * v l| := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => ?_
          have hle := neg_le_abs (v k * ((blockSym A) k l * v l))
          simpa [abs_mul, mul_assoc, mul_left_comm, mul_comm] using hle
        have h2 : ∀ k l : ι, |v k * v l| ≤ ∑ m : ι, v m ^ 2 := by
          intro k l
          have hsq : |v k * v l| ≤ (v k ^ 2 + v l ^ 2) / 2 := by
            rw [abs_mul, ← sq_abs (v k), ← sq_abs (v l)]
            nlinarith [sq_nonneg (|v k| - |v l|)]
          have hk : v k ^ 2 ≤ ∑ m : ι, v m ^ 2 :=
            Finset.single_le_sum (fun m _ => sq_nonneg (v m)) (Finset.mem_univ k)
          have hl : v l ^ 2 ≤ ∑ m : ι, v m ^ 2 :=
            Finset.single_le_sum (fun m _ => sq_nonneg (v m)) (Finset.mem_univ l)
          linarith
        calc
          -(v ⬝ᵥ (blockSym A).mulVec v)
              ≤ ∑ k : ι, ∑ l : ι, |(blockSym A) k l| * |v k * v l| := h1
          _ ≤ ∑ k : ι, ∑ l : ι, |(blockSym A) k l| * ∑ m : ι, v m ^ 2 :=
            Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ =>
              mul_le_mul_of_nonneg_left (h2 k l) (abs_nonneg _)
          _ = r * ∑ m : ι, v m ^ 2 := by
            simp_rw [← Finset.sum_mul, r]
      linarith
  · let S : Set ℝ := { v : ℝ | ∃ C : Matrix ι ι ℝ, IsElliptope C ∧ v = (C * blockSym A).trace }
    have hEqSet : { v : ℝ | ∃ C : Matrix ι ι ℝ, IsElliptope C ∧
        v = (C * (blockSym A + r • (1 : Matrix ι ι ℝ))).trace } =
        { v : ℝ | ∃ s ∈ S, v = s + (2 * (n : ℝ)) * r } := by
      ext v
      constructor
      · rintro ⟨C, hC, rfl⟩
        exact ⟨(C * blockSym A).trace, ⟨C, hC, rfl⟩, htr_add C hC⟩
      · rintro ⟨s, ⟨C, hC, rfl⟩, rfl⟩
        exact ⟨C, hC, (htr_add C hC).symm⟩
    have hne : S.Nonempty := ⟨(1 * blockSym A).trace, 1, isElliptope_one, rfl⟩
    unfold elliptopeRelax
    rw [hEqSet, csSup_image_add hne (elliptope_bddAbove (blockSym A))]
    ring

/-! ### Section 2: Schur product theorem and Krivine matrix construction -/

private lemma posSemidef_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) :
    ∃ F : ι → ι → ℝ, ∀ i j : ι, M i j = ∑ a : ι, F i a * F j a := by
  have hHerm := hM.isHermitian
  let U : Matrix ι ι ℝ := hHerm.eigenvectorUnitary
  let ev : ι → ℝ := hHerm.eigenvalues
  refine ⟨fun i a => U i a * √(ev a), fun i j => ?_⟩
  have hspec := hHerm.spectral_theorem
  rw [Unitary.conjStarAlgAut_apply] at hspec
  have hij := congrFun (congrFun hspec i) j
  rw [hij]
  simp only [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.star_apply, RCLike.ofReal_real_eq_id,
    Function.id_comp, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    star_trivial]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hev : 0 ≤ ev a := hM.eigenvalues_nonneg a
  change U i a * ev a * U j a = (U i a * √(ev a)) * (U j a * √(ev a))
  calc
    U i a * ev a * U j a = U i a * (√(ev a) * √(ev a)) * U j a := by
      rw [Real.mul_self_sqrt hev]
    _ = (U i a * √(ev a)) * (U j a * √(ev a)) := by ring

private lemma posSemidef_hadamard {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M N : Matrix ι ι ℝ} (hM : M.PosSemidef) (hN : N.PosSemidef) :
    (Matrix.of fun i j => M i j * N i j).PosSemidef := by
  obtain ⟨F, hF⟩ := posSemidef_factor hM
  obtain ⟨G, hG⟩ := posSemidef_factor hN
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · ext i j
    have hMij := congrFun (congrFun hM.isHermitian.eq i) j
    have hNij := congrFun (congrFun hN.isHermitian.eq i) j
    simp only [Matrix.conjTranspose_apply, star_trivial] at hMij hNij ⊢
    simp [Matrix.of_apply, hMij, hNij]
  · intro x
    have hL : (star x) ⬝ᵥ (Matrix.of fun i j => M i j * N i j).mulVec x =
        ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι,
          (x i * F i a * G i b) * (x j * F j a * G j b) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, hF, hG]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hprod : (∑ a : ι, F i a * F j a) * (∑ b : ι, G i b * G j b) =
          ∑ a : ι, ∑ b : ι, (F i a * F j a) * (G i b * G j b) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [hprod, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    have hR : (∑ a : ι, ∑ b : ι, (∑ i : ι, x i * F i a * G i b) ^ 2) =
        ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι,
          (x i * F i a * G i b) * (x j * F j a * G j b) := by
      have h1 : (∑ a : ι, ∑ b : ι, (∑ i : ι, x i * F i a * G i b) ^ 2) =
          ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι,
            (x i * F i a * G i b) * (x j * F j a * G j b) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
      rw [h1]
      calc
        ∑ a : ι, ∑ b : ι, ∑ i : ι, ∑ j : ι, (x i * F i a * G i b) * (x j * F j a * G j b)
            = ∑ a : ι, ∑ i : ι, ∑ b : ι, ∑ j : ι,
                (x i * F i a * G i b) * (x j * F j a * G j b) :=
          Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ a : ι, ∑ b : ι, ∑ j : ι,
              (x i * F i a * G i b) * (x j * F j a * G j b) := Finset.sum_comm
        _ = ∑ i : ι, ∑ a : ι, ∑ j : ι, ∑ b : ι,
              (x i * F i a * G i b) * (x j * F j a * G j b) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => Finset.sum_comm
        _ = ∑ i : ι, ∑ j : ι, ∑ a : ι, ∑ b : ι,
              (x i * F i a * G i b) * (x j * F j a * G j b) :=
          Finset.sum_congr rfl fun i _ => Finset.sum_comm
    rw [hL, ← hR]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma posSemidef_hadPow {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : M.PosSemidef) (m : ℕ) :
    (Matrix.of fun i j => M i j ^ m).PosSemidef := by
  induction m with
  | zero =>
    have heq : (Matrix.of fun i j : ι => M i j ^ 0) = Matrix.of fun _ _ => (1 : ℝ) := by
      ext i j; simp
    rw [heq, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by ext i j; simp, fun x => ?_⟩
    have hsq : (star x) ⬝ᵥ (Matrix.of fun (_ _ : ι) => (1 : ℝ)).mulVec x = (∑ i : ι, x i) ^ 2 := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial, one_mul,
        sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hsq]
    exact sq_nonneg _
  | succ m ih =>
    have heq : (Matrix.of fun i j => M i j ^ (m + 1)) =
        Matrix.of fun i j => (Matrix.of fun a b => M a b ^ m) i j * M i j := by
      ext i j
      simp [pow_succ]
    rw [heq]
    exact posSemidef_hadamard ih hM

private noncomputable def krivineC : ℝ := Real.log (1 + √2)

private lemma krivineC_props :
    0 < krivineC ∧ krivineC < Real.pi / 2 ∧ Real.sinh krivineC = 1 := by
  have hsqrt_pos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
  have hsqrt_lt : √2 < (3 / 2 : ℝ) := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hpos : 0 < krivineC := Real.log_pos (by linarith)
  have hlt1 : krivineC < 1 := by
    rw [krivineC, Real.log_lt_iff_lt_exp (by linarith)]
    linarith [Real.exp_one_gt_d9]
  have hltpi : krivineC < Real.pi / 2 := by
    linarith [Real.pi_gt_three]
  have hsinh : Real.sinh krivineC = 1 := by
    rw [Real.sinh_eq, krivineC, Real.exp_neg, Real.exp_log (by linarith)]
    have hne : (1 + √2 : ℝ) ≠ 0 := by linarith
    field_simp
    have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith
  exact ⟨hpos, hltpi, hsinh⟩

private lemma krivine_matrix_exists {n : ℕ}
    {C : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ} (hC : IsElliptope C) :
    ∃ Ctilde : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ,
      IsElliptope Ctilde ∧
      ∀ i j : Fin n, Ctilde (Sum.inl i) (Sum.inr j) = Real.sin (krivineC * C (Sum.inl i) (Sum.inr j)) := by
  let ι := Fin n ⊕ Fin n
  let s : ι → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)
  let C' : Matrix ι ι ℝ := Matrix.of fun k l => s k * C k l * s l
  have hC'_ell : IsElliptope C' := by
    rw [IsElliptope, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨⟨?_, fun x => ?_⟩, fun k => ?_⟩
    · ext k l
      have hsym := congrFun (congrFun hC.1.isHermitian.eq k) l
      simp only [Matrix.conjTranspose_apply, star_trivial, C', Matrix.of_apply] at hsym ⊢
      rw [hsym]
      ring
    · have hquad := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hC.1).2 (fun k => s k * x k)
      have heq : (star x) ⬝ᵥ C'.mulVec x =
          (star (fun k => s k * x k)) ⬝ᵥ C.mulVec (fun k => s k * x k) := by
        simp only [dotProduct, Matrix.mulVec, C', Matrix.of_apply, Pi.star_apply, star_trivial,
          Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
        ring
      rw [heq]
      exact hquad
    · rcases k with i | j <;> simp [C', s, hC.2]
  let c := krivineC
  let term : ℕ → Matrix ι ι ℝ := fun m =>
    (c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) •
      (if Even m then Matrix.of fun k l => C k l ^ (2 * m + 1)
       else Matrix.of fun k l => C' k l ^ (2 * m + 1))
  have hterm_psd : ∀ m : ℕ, (term m).PosSemidef := by
    intro m
    dsimp [term]
    apply Matrix.PosSemidef.smul
    · split_ifs
      · exact posSemidef_hadPow hC.1 (2 * m + 1)
      · exact posSemidef_hadPow hC'_ell.1 (2 * m + 1)
    · have := krivineC_props.1
      positivity
  have hterm_summable : ∀ k l : ι, Summable (fun m => term m k l) := by
    intro k l
    have hmaj : Summable (fun m : ℕ => c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) :=
      (Real.hasSum_sinh c).summable
    refine Summable.of_norm_bounded hmaj fun m => ?_
    change |term m k l| ≤ c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)
    have hteq : term m k l = (c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
        (if Even m then C k l ^ (2 * m + 1) else C' k l ^ (2 * m + 1)) := by
      dsimp [term]
      split_ifs <;> rfl
    rw [hteq, abs_mul]
    have hc_pos := krivineC_props.1
    have hc_coeff : |c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)| =
        c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := abs_of_nonneg (by positivity)
    rw [hc_coeff]
    have hpow_le : |(if Even m then C k l ^ (2 * m + 1) else C' k l ^ (2 * m + 1))| ≤ 1 := by
      split_ifs
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (isElliptope_entry_abs_le_one hC k l)
      · rw [abs_pow]
        exact pow_le_one₀ (abs_nonneg _) (isElliptope_entry_abs_le_one hC'_ell k l)
    calc
      (c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
          |(if Even m then C k l ^ (2 * m + 1) else C' k l ^ (2 * m + 1))|
          ≤ (c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) * 1 :=
        mul_le_mul_of_nonneg_left hpow_le (by positivity)
      _ = c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := mul_one _
  let Ctilde : Matrix ι ι ℝ := Matrix.of fun k l => ∑' m, term m k l
  refine ⟨Ctilde, ⟨?_, ?_⟩, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    constructor
    · ext k l
      simp only [Matrix.conjTranspose_apply, star_trivial, Ctilde, Matrix.of_apply]
      congr 1
      ext m
      have hsym := congrFun (congrFun (hterm_psd m).isHermitian.eq k) l
      simpa using hsym
    · intro x
      let partSum : ℕ → ℝ := fun N =>
        ∑ m ∈ Finset.range N, (star x) ⬝ᵥ (term m).mulVec x
      have hnonneg : ∀ N : ℕ, 0 ≤ partSum N := fun N =>
        Finset.sum_nonneg fun m _ => (Matrix.posSemidef_iff_dotProduct_mulVec.mp (hterm_psd m)).2 x
      have htend : Tendsto partSum atTop (𝓝 ((star x) ⬝ᵥ Ctilde.mulVec x)) := by
        have hsum_term : ∀ k l : ι,
            Tendsto (fun N => ∑ m ∈ Finset.range N, term m k l) atTop (𝓝 (Ctilde k l)) :=
          fun k l => (hterm_summable k l).hasSum.tendsto_sum_nat
        have hpart : partSum = fun N => ∑ k : ι, ∑ l : ι,
            x k * (∑ m ∈ Finset.range N, term m k l) * x l := by
          ext N
          have hp1 : partSum N = ∑ m ∈ Finset.range N, ∑ k : ι, ∑ l : ι,
              x k * term m k l * x l := by
            dsimp [partSum]
            refine Finset.sum_congr rfl fun m _ => ?_
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
          have hp2 : (∑ k : ι, ∑ l : ι, x k * (∑ m ∈ Finset.range N, term m k l) * x l) =
              ∑ k : ι, ∑ l : ι, ∑ m ∈ Finset.range N, x k * term m k l * x l := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
            simp_rw [Finset.mul_sum, Finset.sum_mul]
          rw [hp1, hp2]
          calc
            ∑ m ∈ Finset.range N, ∑ k : ι, ∑ l : ι, x k * term m k l * x l
                = ∑ k : ι, ∑ m ∈ Finset.range N, ∑ l : ι, x k * term m k l * x l :=
              Finset.sum_comm
            _ = ∑ k : ι, ∑ l : ι, ∑ m ∈ Finset.range N, x k * term m k l * x l :=
              Finset.sum_congr rfl fun k _ => Finset.sum_comm
        rw [hpart]
        have hlim : (star x) ⬝ᵥ Ctilde.mulVec x =
            ∑ k : ι, ∑ l : ι, x k * Ctilde k l * x l := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        rw [hlim]
        exact tendsto_finsetSum _ fun k _ => tendsto_finsetSum _ fun l _ =>
          ((tendsto_const_nhds.mul (hsum_term k l)).mul tendsto_const_nhds)
      exact ge_of_tendsto htend (Eventually.of_forall hnonneg)
  · intro k
    simp only [Ctilde, Matrix.of_apply]
    have hdiag : (fun m : ℕ => term m k k) =
        fun m : ℕ => c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ) := by
      ext m
      have hteq : term m k k = (c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
          (if Even m then C k k ^ (2 * m + 1) else C' k k ^ (2 * m + 1)) := by
        dsimp [term]
        split_ifs <;> rfl
      rw [hteq]
      split_ifs <;> simp [hC.2 k, hC'_ell.2 k]
    rw [hdiag, ← Real.sinh_eq_tsum]
    exact krivineC_props.2.2
  · intro i j
    simp only [Ctilde, Matrix.of_apply]
    have hoff : (fun m : ℕ => term m (Sum.inl i) (Sum.inr j)) =
        fun m : ℕ => (-1 : ℝ) ^ m * (c * C (Sum.inl i) (Sum.inr j)) ^ (2 * m + 1) /
          ((2 * m + 1).factorial : ℝ) := by
      ext m
      have hteq : term m (Sum.inl i) (Sum.inr j) =
          (c ^ (2 * m + 1) / ((2 * m + 1).factorial : ℝ)) *
            (if Even m then C (Sum.inl i) (Sum.inr j) ^ (2 * m + 1)
             else C' (Sum.inl i) (Sum.inr j) ^ (2 * m + 1)) := by
        dsimp [term]
        split_ifs <;> rfl
      rw [hteq]
      rcases Nat.even_or_odd m with hm | hm
      · rw [if_pos hm, hm.neg_one_pow, one_mul, mul_pow]
        ring
      · rw [if_neg (Nat.not_even_iff_odd.mpr hm), hm.neg_one_pow]
        have hC' : C' (Sum.inl i) (Sum.inr j) = -C (Sum.inl i) (Sum.inr j) := by
          simp [C', s]
        rw [hC', Odd.neg_pow ⟨m, rfl⟩, mul_pow]
        ring
    rw [hoff, ← Real.sin_eq_tsum]

/-! ### Section 3: Gaussian probability measure, dimension reduction, and 2D wedge identity -/

private noncomputable def sign0 (t : ℝ) : ℝ := if 0 ≤ t then 1 else -1

private lemma sign0_isSignVec {n : ℕ} (f : Fin n → ℝ) : IsSignVec (fun i => sign0 (f i)) := by
  intro i
  dsimp [sign0]
  split_ifs <;> simp

private lemma sign0_measurable : Measurable sign0 :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

private noncomputable def stdGauss1D (t : ℝ) : ℝ :=
  (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (- t ^ 2 / 2)

private lemma integrable_stdGauss1D : Integrable stdGauss1D volume := by
  have h : Integrable (fun t : ℝ => Real.exp (-(1 / 2 : ℝ) * t ^ 2)) volume :=
    integrable_exp_neg_mul_sq (by norm_num)
  have h' := h.const_mul ((2 * Real.pi) ^ (-(1 : ℝ) / 2))
  have heq : stdGauss1D = fun t : ℝ => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t
    unfold stdGauss1D
    congr 1
    congr 1
    ring
  rwa [heq]

private lemma integral_stdGauss1D : ∫ t : ℝ, stdGauss1D t = 1 := by
  have hg := integral_gaussian (1 / 2 : ℝ)
  have heq : stdGauss1D =
      fun t => (2 * Real.pi) ^ (-(1 : ℝ) / 2) * Real.exp (-(1 / 2 : ℝ) * t ^ 2) := by
    ext t
    unfold stdGauss1D
    congr 1
    congr 1
    ring
  rw [heq, integral_const_mul, hg]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [show Real.pi / (1 / 2 : ℝ) = 2 * Real.pi by ring, Real.sqrt_eq_rpow,
    ← Real.rpow_add hpi]
  norm_num

private noncomputable def gaussDensity (D : ℕ) {E : Type*} [NormedAddCommGroup E]
    (x : E) : ℝ :=
  (2 * Real.pi) ^ (-(D : ℝ) / 2) * Real.exp (- ‖x‖ ^ 2 / 2)

private lemma gaussDensity_nonneg (D : ℕ) {E : Type*} [NormedAddCommGroup E] (x : E) :
    0 ≤ gaussDensity D x := by
  unfold gaussDensity
  positivity

private noncomputable def gaussNN (D : ℕ) {E : Type*} [NormedAddCommGroup E] (x : E) : ℝ≥0 :=
  ⟨gaussDensity D x, gaussDensity_nonneg D x⟩

private lemma gaussNN_measurable (D : ℕ) {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [BorelSpace E] :
    Measurable (gaussNN D (E := E)) := by
  have hc : Continuous (gaussDensity D (E := E)) :=
    continuous_const.mul (Real.continuous_exp.comp (((continuous_norm.pow 2).neg).div_const 2))
  exact (hc.subtype_mk (gaussDensity_nonneg D)).measurable

private noncomputable def gaussMeasure (D : ℕ) (E : Type*) [NormedAddCommGroup E]
    [MeasureSpace E] : Measure E :=
  volume.withDensity (fun x => (gaussNN D x : ENNReal))

private lemma gaussMeasure_univ_of_integral {D : ℕ} {E : Type*} [NormedAddCommGroup E]
    [MeasureSpace E] [BorelSpace E]
    (hint : Integrable (gaussDensity D (E := E)) volume)
    (heq : ∫ x : E, gaussDensity D x = 1) :
    gaussMeasure D E Set.univ = 1 := by
  have hcoe : (fun x : E => (gaussNN D x : ENNReal)) =
      fun x : E => ENNReal.ofReal (gaussDensity D x) := by
    ext x
    exact (ENNReal.ofReal_eq_coe_nnreal (gaussDensity_nonneg D x)).symm
  rw [gaussMeasure, hcoe, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall (gaussDensity_nonneg D)),
    heq, ENNReal.ofReal_one]

private lemma linearIsometryEquiv_measurePreserving_gauss {D : ℕ} {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasureSpace E]
    [BorelSpace E] (T : E ≃ₗᵢ[ℝ] E)
    (hTvol : MeasurePreserving T volume volume) :
    MeasurePreserving T (gaussMeasure D E) (gaussMeasure D E) := by
  refine ⟨T.continuous.measurable, ?_⟩
  ext s hs
  have hind : (fun x => (T ⁻¹' s).indicator (fun x => (gaussNN D x : ENNReal)) x) =
      fun x => s.indicator (fun y => (gaussNN D y : ENNReal)) (T x) := by
    ext x
    have hnorm : gaussNN D (T x) = gaussNN D x := by
      ext
      simp [gaussNN, gaussDensity, T.norm_map]
    by_cases hx : T x ∈ s
    · simp [Set.indicator_of_mem, hx, hnorm]
    · simp [Set.indicator_of_notMem, hx]
  calc
    Measure.map (⇑T) (gaussMeasure D E) s = gaussMeasure D E (T ⁻¹' s) :=
      Measure.map_apply T.continuous.measurable hs
    _ = ∫⁻ x in T ⁻¹' s, (gaussNN D x : ENNReal) ∂volume :=
      withDensity_apply _ (T.continuous.measurable hs)
    _ = ∫⁻ x, (T ⁻¹' s).indicator (fun x => (gaussNN D x : ENNReal)) x ∂volume :=
      (lintegral_indicator (T.continuous.measurable hs) _).symm
    _ = ∫⁻ x, s.indicator (fun y => (gaussNN D y : ENNReal)) (T x) ∂volume := by
      rw [hind]
    _ = ∫⁻ y, s.indicator (fun y => (gaussNN D y : ENNReal)) y ∂(Measure.map (⇑T) volume) :=
      (lintegral_map ((gaussNN_measurable D).coe_nnreal_ennreal.indicator hs)
        T.continuous.measurable).symm
    _ = ∫⁻ y, s.indicator (fun y => (gaussNN D y : ENNReal)) y ∂volume := by
      rw [hTvol.map_eq]
    _ = ∫⁻ y in s, (gaussNN D y : ENNReal) ∂volume :=
      lintegral_indicator hs _
    _ = gaussMeasure D E s := (withDensity_apply _ hs).symm

private noncomputable def stdGaussProd (m : ℕ) (y : Fin m → ℝ) : ℝ :=
  ∏ k : Fin m, stdGauss1D (y k)

private lemma gaussDensity_toLp (m : ℕ) (y : Fin m → ℝ) :
    gaussDensity m (WithLp.toLp 2 y) = stdGaussProd m y := by
  unfold gaussDensity stdGaussProd stdGauss1D
  have hnorm : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin m))‖ ^ 2 = ∑ k : Fin m, (y k) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [Real.norm_eq_abs, sq_abs]
  rw [hnorm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]
  have hpi : 0 < 2 * Real.pi := by positivity
  rw [← Real.rpow_natCast, ← Real.rpow_mul hpi.le, show (-(1 : ℝ) / 2) * (m : ℝ) = -(m : ℝ) / 2 by ring]
  rw [← Real.exp_sum]
  congr 2
  rw [← Finset.sum_neg_distrib, ← Finset.sum_div]

private lemma integrable_stdGaussProd : ∀ m : ℕ, Integrable (stdGaussProd m) volume
  | 0 => integrable_const _
  | m + 1 => by
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => ℝ) (Fin.last m)
    have mp := (MeasureTheory.volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) => ℝ)
      (Fin.last m)).symm
    refine (mp.integrable_comp_emb e.symm.measurableEmbedding).mp ?_
    have hint : Integrable (fun p : ℝ × (Fin m → ℝ) => stdGauss1D p.1 * stdGaussProd m p.2) volume :=
      integrable_stdGauss1D.mul_prod (integrable_stdGaussProd m)
    have heq : (fun p : ℝ × (Fin m → ℝ) => stdGaussProd (m + 1) (e.symm p)) =
        fun p => stdGauss1D p.1 * stdGaussProd m p.2 := by
      ext ⟨t, z⟩
      simp only [stdGaussProd, e]
      rw [Fin.prod_univ_castSucc]
      simp [MeasurableEquiv.piFinSuccAbove, Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
    change Integrable (fun p : ℝ × (Fin m → ℝ) => stdGaussProd (m + 1) (e.symm p)) volume
    rwa [heq]

private lemma integral_stdGaussProd_two (r : ℕ) (h : ℝ → ℝ → ℝ) :
    (∫ y : Fin (r + 2) → ℝ, h (y 0) (y 1) * stdGaussProd (r + 2) y) =
      ∫ p : Fin 2 → ℝ, h (p 0) (p 1) * stdGaussProd 2 p := by
  induction r with
  | zero => rfl
  | succ r ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (r + 3) => ℝ) (Fin.last (r + 2))
    have mp := (MeasureTheory.volume_preserving_piFinSuccAbove
      (fun _ : Fin (r + 3) => ℝ) (Fin.last (r + 2))).symm
    have h1 : (∫ y : Fin (r + 3) → ℝ, h (y 0) (y 1) * stdGaussProd (r + 3) y) =
        ∫ p : ℝ × (Fin (r + 2) → ℝ),
          stdGauss1D p.1 * (h (p.2 0) (p.2 1) * stdGaussProd (r + 2) p.2) ∂(volume.prod volume) := by
      rw [← mp.integral_comp']
      change (∫ p : ℝ × (Fin (r + 2) → ℝ),
          h (e.symm p 0) (e.symm p 1) * stdGaussProd (r + 3) (e.symm p) ∂volume) = _
      congr 1
      ext ⟨t, z⟩
      have h0 : e.symm (t, z) (0 : Fin (r + 3)) = z 0 := by
        rw [show (0 : Fin (r + 3)) = (0 : Fin (r + 2)).castSucc from rfl]
        simp [e, MeasurableEquiv.piFinSuccAbove]
      have h1' : e.symm (t, z) (1 : Fin (r + 3)) = z 1 := by
        have hcast : (1 : Fin (r + 3)) = (1 : Fin (r + 2)).castSucc := Fin.ext (by simp)
        rw [hcast]
        simp [e, MeasurableEquiv.piFinSuccAbove]
        rw [hcast, Fin.snoc_castSucc]
      have hprod : stdGaussProd (r + 3) (e.symm (t, z)) =
          stdGauss1D t * stdGaussProd (r + 2) z := by
        dsimp [stdGaussProd]
        rw [Fin.prod_univ_castSucc]
        simp [e, MeasurableEquiv.piFinSuccAbove, Fin.snoc_last, Fin.snoc_castSucc, mul_comm]
      rw [h0, h1', hprod]
      ring
    rw [h1, MeasureTheory.integral_prod_mul stdGauss1D
      (fun z : Fin (r + 2) → ℝ => h (z 0) (z 1) * stdGaussProd (r + 2) z),
      integral_stdGauss1D, one_mul, ih]

private lemma integral_finTwo_gauss (h : ℝ → ℝ → ℝ) :
    (∫ p : Fin 2 → ℝ, h (p 0) (p 1) * stdGaussProd 2 p) =
      ∫ q : ℝ × ℝ, h q.1 q.2 * (stdGauss1D q.1 * stdGauss1D q.2) := by
  have mp := MeasureTheory.volume_preserving_finTwoArrow ℝ
  rw [← mp.integral_comp']
  congr 1
  ext p
  simp [MeasurableEquiv.finTwoArrow, stdGaussProd, Fin.prod_univ_two]

private noncomputable def toLpMeasEquiv (m : ℕ) : (Fin m → ℝ) ≃ᵐ EuclideanSpace ℝ (Fin m) where
  toFun := WithLp.toLp 2
  invFun := WithLp.ofLp
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (PiLp.continuous_toLp 2 (fun _ : Fin m => ℝ)).measurable
  measurable_invFun := (PiLp.continuous_ofLp 2 (fun _ : Fin m => ℝ)).measurable

private lemma volume_preserving_toLpMeasEquiv (m : ℕ) :
    MeasurePreserving (toLpMeasEquiv m) volume volume :=
  PiLp.volume_preserving_toLp (Fin m)

private lemma gauss2_integrable_and_univ :
    Integrable (gaussDensity 2 (E := EuclideanSpace ℝ (Fin 2))) volume ∧
    (∫ x : EuclideanSpace ℝ (Fin 2), gaussDensity 2 x) = 1 := by
  have mp := volume_preserving_toLpMeasEquiv 2
  have hint : Integrable (gaussDensity 2 (E := EuclideanSpace ℝ (Fin 2))) volume := by
    rw [← mp.integrable_comp_emb (toLpMeasEquiv 2).measurableEmbedding]
    have heq : (fun y : Fin 2 → ℝ => gaussDensity 2 (toLpMeasEquiv 2 y)) = stdGaussProd 2 := by
      ext y
      exact gaussDensity_toLp 2 y
    change Integrable (fun y : Fin 2 → ℝ => gaussDensity 2 (toLpMeasEquiv 2 y)) volume
    rw [heq]
    exact integrable_stdGaussProd 2
  have hint_val : ∫ x : EuclideanSpace ℝ (Fin 2), gaussDensity 2 x = 1 := by
    rw [← mp.integral_comp']
    have heq : (fun y : Fin 2 → ℝ => gaussDensity 2 (toLpMeasEquiv 2 y)) =
        fun y => 1 * stdGaussProd 2 y := by
      ext y
      rw [one_mul]
      exact gaussDensity_toLp 2 y
    change ∫ y : Fin 2 → ℝ, gaussDensity 2 (toLpMeasEquiv 2 y) = 1
    rw [heq, integral_finTwo_gauss (fun _ _ => (1 : ℝ))]
    simp_rw [one_mul]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul stdGauss1D stdGauss1D, integral_stdGauss1D, one_mul]
  exact ⟨hint, hint_val⟩

private lemma gauss_basis_reduce {r : ℕ} {α : Type*} [Fintype α]
    (_hcard : Fintype.card α = r + 2)
    (b : OrthonormalBasis (Fin (r + 2)) ℝ (EuclideanSpace ℝ α))
    (h : ℝ → ℝ → ℝ) :
    Integrable (gaussDensity (r + 2) (E := EuclideanSpace ℝ α)) volume ∧
    (∫ x : EuclideanSpace ℝ α, gaussDensity (r + 2) x) = 1 ∧
    (∫ x : EuclideanSpace ℝ α, h (inner ℝ (b 0) x) (inner ℝ (b 1) x) * gaussDensity (r + 2) x) =
      ∫ y : EuclideanSpace ℝ (Fin 2), h (y.ofLp 0) (y.ofLp 1) * gaussDensity 2 y := by
  let E := EuclideanSpace ℝ α
  let bMeas : EuclideanSpace ℝ (Fin (r + 2)) ≃ᵐ E := b.repr.symm.toHomeomorph.toMeasurableEquiv
  have mp1_symm : MeasurePreserving bMeas volume volume := b.repr.symm.measurePreserving
  have mp2 : MeasurePreserving (toLpMeasEquiv (r + 2)) volume volume :=
    volume_preserving_toLpMeasEquiv (r + 2)
  have hnorm_repr (y : Fin (r + 2) → ℝ) :
      gaussDensity (r + 2) (b.repr.symm (WithLp.toLp 2 y)) = stdGaussProd (r + 2) y := by
    have hnorm : ‖b.repr.symm (WithLp.toLp 2 y)‖ = ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin (r + 2)))‖ :=
      b.repr.symm.norm_map _
    unfold gaussDensity
    rw [hnorm]
    exact gaussDensity_toLp (r + 2) y
  have hint : Integrable (gaussDensity (r + 2) (E := E)) volume := by
    rw [← mp1_symm.integrable_comp_emb bMeas.measurableEmbedding]
    rw [← mp2.integrable_comp_emb (toLpMeasEquiv (r + 2)).measurableEmbedding]
    have heq : (fun y : Fin (r + 2) → ℝ => gaussDensity (r + 2) (bMeas (toLpMeasEquiv (r + 2) y))) =
        stdGaussProd (r + 2) := funext fun y => hnorm_repr y
    change Integrable (fun y : Fin (r + 2) → ℝ =>
      gaussDensity (r + 2) (bMeas (toLpMeasEquiv (r + 2) y))) volume
    rw [heq]
    exact integrable_stdGaussProd (r + 2)
  have huniv : ∫ x : E, gaussDensity (r + 2) x = 1 := by
    rw [← mp1_symm.integral_comp', ← mp2.integral_comp']
    have heq : (fun y : Fin (r + 2) → ℝ => gaussDensity (r + 2) (bMeas (toLpMeasEquiv (r + 2) y))) =
        fun y => (1 : ℝ) * stdGaussProd (r + 2) y := by
      ext y
      rw [one_mul]
      exact hnorm_repr y
    change ∫ y : Fin (r + 2) → ℝ, gaussDensity (r + 2) (bMeas (toLpMeasEquiv (r + 2) y)) = 1
    rw [heq, integral_stdGaussProd_two r (fun _ _ => (1 : ℝ)), integral_finTwo_gauss (fun _ _ => (1 : ℝ))]
    simp_rw [one_mul]
    rw [show (volume : Measure (ℝ × ℝ)) = volume.prod volume from rfl,
      MeasureTheory.integral_prod_mul stdGauss1D stdGauss1D, integral_stdGauss1D, one_mul]
  have hred : (∫ x : E, h (inner ℝ (b 0) x) (inner ℝ (b 1) x) * gaussDensity (r + 2) x) =
      ∫ y : EuclideanSpace ℝ (Fin 2), h (y.ofLp 0) (y.ofLp 1) * gaussDensity 2 y := by
    have mp2' := volume_preserving_toLpMeasEquiv 2
    rw [← mp1_symm.integral_comp', ← mp2.integral_comp']
    have hL : (fun y : Fin (r + 2) → ℝ =>
        h (inner ℝ (b 0) (bMeas (toLpMeasEquiv (r + 2) y)))
          (inner ℝ (b 1) (bMeas (toLpMeasEquiv (r + 2) y))) *
          gaussDensity (r + 2) (bMeas (toLpMeasEquiv (r + 2) y))) =
        fun y => h (y 0) (y 1) * stdGaussProd (r + 2) y := by
      ext y
      have hk (k : Fin (r + 2)) : inner ℝ (b k) (b.repr.symm (WithLp.toLp 2 y)) = y k := by
        rw [← b.repr_apply_apply]
        simp
      change h (inner ℝ (b 0) (b.repr.symm (WithLp.toLp 2 y)))
          (inner ℝ (b 1) (b.repr.symm (WithLp.toLp 2 y))) *
          gaussDensity (r + 2) (b.repr.symm (WithLp.toLp 2 y)) = _
      rw [hk 0, hk 1, hnorm_repr y]
    change (∫ y : Fin (r + 2) → ℝ,
        h (inner ℝ (b 0) (bMeas (toLpMeasEquiv (r + 2) y)))
          (inner ℝ (b 1) (bMeas (toLpMeasEquiv (r + 2) y))) *
          gaussDensity (r + 2) (bMeas (toLpMeasEquiv (r + 2) y))) = _
    rw [hL, integral_stdGaussProd_two r h]
    symm
    rw [← mp2'.integral_comp']
    congr 1
    ext p
    change h ((toLpMeasEquiv 2 p).ofLp 0) ((toLpMeasEquiv 2 p).ofLp 1) *
        gaussDensity 2 (toLpMeasEquiv 2 p) = _
    simp [toLpMeasEquiv, gaussDensity_toLp 2 p]
  exact ⟨hint, huniv, hred⟩

/-! #### 2D rotation, line nullity, and rational wedge measure -/

private abbrev E2 := EuclideanSpace ℝ (Fin 2)

private noncomputable def γ2 : Measure E2 := gaussMeasure 2 E2

private lemma γ2_univ : γ2 Set.univ = 1 :=
  gaussMeasure_univ_of_integral gauss2_integrable_and_univ.1 gauss2_integrable_and_univ.2

private noncomputable def rot2DFun (α : ℝ) (x : E2) : E2 :=
  WithLp.toLp 2 fun i : Fin 2 =>
    if i = 0 then x.ofLp 0 * Real.cos α - x.ofLp 1 * Real.sin α
    else x.ofLp 0 * Real.sin α + x.ofLp 1 * Real.cos α

private lemma rot2DFun_apply_zero (α : ℝ) (x : E2) :
    (rot2DFun α x).ofLp 0 = x.ofLp 0 * Real.cos α - x.ofLp 1 * Real.sin α := rfl

private lemma rot2DFun_apply_one (α : ℝ) (x : E2) :
    (rot2DFun α x).ofLp 1 = x.ofLp 0 * Real.sin α + x.ofLp 1 * Real.cos α := rfl

private noncomputable def rot2D (α : ℝ) : E2 ≃ₗᵢ[ℝ] E2 where
  toFun := rot2DFun α
  invFun := rot2DFun (-α)
  map_add' x y := by
    ext i
    fin_cases i <;> simp [rot2DFun] <;> ring
  map_smul' c x := by
    ext i
    fin_cases i <;> simp [rot2DFun] <;> ring
  left_inv x := by
    ext i
    fin_cases i
    · change (rot2DFun (-α) (rot2DFun α x)).ofLp 0 = x.ofLp 0
      rw [rot2DFun_apply_zero, rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination x.ofLp 0 * hsc
    · change (rot2DFun (-α) (rot2DFun α x)).ofLp 1 = x.ofLp 1
      rw [rot2DFun_apply_one, rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination x.ofLp 1 * hsc
  right_inv x := by
    ext i
    fin_cases i
    · change (rot2DFun α (rot2DFun (-α) x)).ofLp 0 = x.ofLp 0
      rw [rot2DFun_apply_zero, rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination x.ofLp 0 * hsc
    · change (rot2DFun α (rot2DFun (-α) x)).ofLp 1 = x.ofLp 1
      rw [rot2DFun_apply_one, rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
      have hsc := Real.sin_sq_add_cos_sq α
      linear_combination x.ofLp 1 * hsc
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (rot2DFun α x).ofLp 0 ^ 2 + (rot2DFun α x).ofLp 1 ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2
    rw [rot2DFun_apply_zero, rot2DFun_apply_one]
    have hsc := Real.sin_sq_add_cos_sq α
    linear_combination (x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2) * hsc

private noncomputable def neg2D : E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := -x
  invFun x := -x
  map_add' := neg_add
  map_smul' c x := by simp [smul_neg]
  left_inv := neg_neg
  right_inv := neg_neg
  norm_map' := norm_neg

private noncomputable def reflX2D : E2 ≃ₗᵢ[ℝ] E2 where
  toFun x := WithLp.toLp 2 fun i : Fin 2 => if i = 0 then -x.ofLp 0 else x.ofLp 1
  invFun x := WithLp.toLp 2 fun i : Fin 2 => if i = 0 then -x.ofLp 0 else x.ofLp 1
  map_add' x y := by
    ext i
    fin_cases i
    · simp; ring
    · simp
  map_smul' c x := by
    ext i
    fin_cases i <;> simp
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv x := by
    ext i
    fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp [Real.norm_eq_abs, sq_abs]

private lemma γ2_line_zero {a b : ℝ} (hne : a ≠ 0 ∨ b ≠ 0) :
    γ2 { x : E2 | a * x.ofLp 0 + b * x.ofLp 1 = 0 } = 0 := by
  let L : Submodule ℝ E2 :=
    { carrier := { x : E2 | a * x.ofLp 0 + b * x.ofLp 1 = 0 }
      add_mem' := fun hx hy => by simp only [Set.mem_ofPred_eq, PiLp.add_apply] at hx hy ⊢; linarith
      zero_mem' := by simp
      smul_mem' := fun c x hx => by
        simp only [Set.mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul] at hx ⊢
        linear_combination c * hx }
  have hneTop : L ≠ ⊤ := by
    intro htop
    let v : E2 := WithLp.toLp 2 fun i : Fin 2 => if i = 0 then a else b
    have hv : v ∈ L := by rw [htop]; trivial
    change a * v.ofLp 0 + b * v.ofLp 1 = 0 at hv
    simp [v] at hv
    have hpos : 0 < a * a + b * b := by
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr h) (mul_self_nonneg b)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg a) (mul_self_pos.mpr h)
    linarith
  have hvol : volume (L : Set E2) = 0 := Measure.addHaar_submodule volume L hneTop
  rw [γ2, gaussMeasure, withDensity_apply']
  exact setLIntegral_measure_zero (L : Set E2) (fun x => (gaussNN 2 x : ENNReal)) hvol

private noncomputable def aset (θ : ℝ) : Set E2 :=
  { x : E2 | 0 < x.ofLp 0 ∧ Real.cos θ * x.ofLp 0 + Real.sin θ * x.ofLp 1 < 0 }

private lemma aset_measurable (θ : ℝ) : MeasurableSet (aset θ) := by
  have hc0 : Continuous (fun x : E2 => x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous (fun x : E2 => x.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const hc0).measurableSet.inter
    (isOpen_lt ((continuous_const.mul hc0).add (continuous_const.mul hc1)) continuous_const).measurableSet

private lemma aset_mono {θ₁ θ₂ : ℝ} (h1 : 0 < θ₁) (hle : θ₁ ≤ θ₂) (h2 : θ₂ < Real.pi) :
    aset θ₁ ⊆ aset θ₂ := by
  intro x ⟨hx0, hlt⟩
  refine ⟨hx0, ?_⟩
  have hs1 : 0 < Real.sin θ₁ := Real.sin_pos_of_pos_of_lt_pi h1 (hle.trans_lt h2)
  have hs2 : 0 < Real.sin θ₂ := Real.sin_pos_of_pos_of_lt_pi (h1.trans_le hle) h2
  have hdiff : 0 ≤ Real.sin (θ₂ - θ₁) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hle) (by linarith)
  have hid : Real.cos θ₂ * Real.sin θ₁ - Real.cos θ₁ * Real.sin θ₂ = -Real.sin (θ₂ - θ₁) := by
    rw [Real.sin_sub]
    ring
  have hcomb : (Real.cos θ₂ * x.ofLp 0 + Real.sin θ₂ * x.ofLp 1) * Real.sin θ₁ =
      (Real.cos θ₁ * x.ofLp 0 + Real.sin θ₁ * x.ofLp 1) * Real.sin θ₂ -
        x.ofLp 0 * Real.sin (θ₂ - θ₁) := by
    linear_combination x.ofLp 0 * hid
  have hrhs : (Real.cos θ₁ * x.ofLp 0 + Real.sin θ₁ * x.ofLp 1) * Real.sin θ₂ -
      x.ofLp 0 * Real.sin (θ₂ - θ₁) < 0 := by
    have hterm1 : (Real.cos θ₁ * x.ofLp 0 + Real.sin θ₁ * x.ofLp 1) * Real.sin θ₂ < 0 :=
      mul_neg_of_neg_of_pos hlt hs2
    have hterm2 : 0 ≤ x.ofLp 0 * Real.sin (θ₂ - θ₁) := mul_nonneg hx0.le hdiff
    linarith
  rw [← hcomb] at hrhs
  exact (mul_neg_iff.mp hrhs).elim (fun ⟨_, h⟩ => absurd hs1 h.not_gt) (fun ⟨h, _⟩ => h)

private noncomputable def wedge (δ : ℝ) : Set E2 :=
  { x : E2 | 0 < x.ofLp 1 ∧ 0 < x.ofLp 0 * Real.sin δ - x.ofLp 1 * Real.cos δ }

private lemma wedge_measurable (δ : ℝ) : MeasurableSet (wedge δ) := by
  have hc0 : Continuous (fun x : E2 => x.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  have hc1 : Continuous (fun x : E2 => x.ofLp 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous
  exact (isOpen_lt continuous_const hc1).measurableSet.inter
    (isOpen_lt continuous_const ((hc0.mul continuous_const).sub (hc1.mul continuous_const))).measurableSet

private noncomputable def rotWedge (δ : ℝ) (k : ℕ) : Set E2 :=
  (rot2D (-((k : ℝ) * δ))) ⁻¹' wedge δ

private lemma rotWedge_mem_iff (δ : ℝ) (k : ℕ) (y : E2) :
    y ∈ rotWedge δ k ↔
      y.ofLp 0 * Real.sin ((k : ℝ) * δ) - y.ofLp 1 * Real.cos ((k : ℝ) * δ) < 0 ∧
      0 < y.ofLp 0 * Real.sin (((k + 1 : ℕ) : ℝ) * δ) - y.ofLp 1 * Real.cos (((k + 1 : ℕ) : ℝ) * δ) := by
  change (rot2DFun (-((k : ℝ) * δ)) y).ofLp 1 > 0 ∧
      (rot2DFun (-((k : ℝ) * δ)) y).ofLp 0 * Real.sin δ -
        (rot2DFun (-((k : ℝ) * δ)) y).ofLp 1 * Real.cos δ > 0 ↔ _
  rw [rot2DFun_apply_zero, rot2DFun_apply_one, Real.cos_neg, Real.sin_neg]
  have h1 : 0 < y.ofLp 0 * -Real.sin ((k : ℝ) * δ) + y.ofLp 1 * Real.cos ((k : ℝ) * δ) ↔
      y.ofLp 0 * Real.sin ((k : ℝ) * δ) - y.ofLp 1 * Real.cos ((k : ℝ) * δ) < 0 := by
    constructor <;> intro h <;> linarith
  have h2 : (y.ofLp 0 * Real.cos ((k : ℝ) * δ) - y.ofLp 1 * -Real.sin ((k : ℝ) * δ)) * Real.sin δ -
      (y.ofLp 0 * -Real.sin ((k : ℝ) * δ) + y.ofLp 1 * Real.cos ((k : ℝ) * δ)) * Real.cos δ =
      y.ofLp 0 * Real.sin (((k + 1 : ℕ) : ℝ) * δ) - y.ofLp 1 * Real.cos (((k + 1 : ℕ) : ℝ) * δ) := by
    rw [show ((k + 1 : ℕ) : ℝ) * δ = (k : ℝ) * δ + δ by push_cast; ring, Real.sin_add, Real.cos_add]
    ring
  rw [gt_iff_lt, gt_iff_lt, h1, h2]

private lemma rotWedge_disjoint {q : ℕ} (hq : 1 ≤ q) :
    ∀ {k₁ k₂ : ℕ}, k₁ ≠ k₂ → (k₁ < k₂ → k₂ - k₁ < 4 * q) → (k₂ < k₁ → k₁ - k₂ < 4 * q) →
      Disjoint (rotWedge (Real.pi / (2 * q)) k₁) (rotWedge (Real.pi / (2 * q)) k₂) := by
  let δ : ℝ := Real.pi / (2 * (q : ℝ))
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hδpos : 0 < δ := by positivity
  have hδle : δ ≤ Real.pi / 2 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [Real.pi_pos]
  have hsinδ : 0 < Real.sin δ := Real.sin_pos_of_pos_of_lt_pi hδpos (hδle.trans_lt (by linarith [Real.pi_pos]))
  have hdisj_zero : ∀ m : ℕ, 1 ≤ m → m < 4 * q → Disjoint (rotWedge δ 0) (rotWedge δ m) := by
    intro m hm1 hm4
    rw [Set.disjoint_left]
    intro z hz0 hzm
    rw [rotWedge_mem_iff] at hz0 hzm
    simp only [Nat.cast_zero, zero_mul, Real.sin_zero, mul_zero, Real.cos_zero, mul_one,
      zero_sub, neg_lt_zero, zero_add, Nat.cast_one, one_mul] at hz0
    rcases hz0 with ⟨hz1_pos, hz_wedge⟩
    rcases hzm with ⟨hzm1, hzm2⟩
    by_cases hm2q : m < 2 * q
    · have hmδ_pos : 0 < (m : ℝ) * δ := mul_pos (by exact_mod_cast hm1) hδpos
      have hmδ_lt : (m : ℝ) * δ < Real.pi := by
        dsimp [δ]
        have hm_lt : (m : ℝ) < 2 * (q : ℝ) := by exact_mod_cast hm2q
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hsin_m : 0 < Real.sin ((m : ℝ) * δ) := Real.sin_pos_of_pos_of_lt_pi hmδ_pos hmδ_lt
      have hcomb : z.ofLp 1 * Real.sin (((m : ℝ) - 1) * δ) < 0 := by
        have hid : Real.cos ((m : ℝ) * δ) * Real.sin δ - Real.sin ((m : ℝ) * δ) * Real.cos δ =
            -Real.sin (((m : ℝ) - 1) * δ) := by
          rw [show ((m : ℝ) - 1) * δ = (m : ℝ) * δ - δ by ring, Real.sin_sub]
          ring
        have h1 : (z.ofLp 0 * Real.sin ((m : ℝ) * δ) - z.ofLp 1 * Real.cos ((m : ℝ) * δ)) *
            Real.sin δ < 0 := mul_neg_of_neg_of_pos hzm1 hsinδ
        have h2 : 0 < (z.ofLp 0 * Real.sin δ - z.ofLp 1 * Real.cos δ) * Real.sin ((m : ℝ) * δ) :=
          mul_pos hz_wedge hsin_m
        have h3 : (z.ofLp 0 * Real.sin ((m : ℝ) * δ) - z.ofLp 1 * Real.cos ((m : ℝ) * δ)) * Real.sin δ -
            (z.ofLp 0 * Real.sin δ - z.ofLp 1 * Real.cos δ) * Real.sin ((m : ℝ) * δ) =
            z.ofLp 1 * Real.sin (((m : ℝ) - 1) * δ) := by
          linear_combination -z.ofLp 1 * hid
        linarith
      have hm1_nonneg : 0 ≤ ((m : ℝ) - 1) * δ := mul_nonneg (by
        have : (1 : ℝ) ≤ m := by exact_mod_cast hm1
        linarith) hδpos.le
      have hm1_le : ((m : ℝ) - 1) * δ ≤ Real.pi := by linarith
      have hsin_m1 : 0 ≤ Real.sin (((m : ℝ) - 1) * δ) :=
        Real.sin_nonneg_of_nonneg_of_le_pi hm1_nonneg hm1_le
      nlinarith
    · have hm2q' : 2 * q ≤ m := Nat.le_of_not_lt hm2q
      have hu_ge : Real.pi ≤ (m : ℝ) * δ := by
        dsimp [δ]
        have hm_ge : 2 * (q : ℝ) ≤ m := by exact_mod_cast hm2q'
        rw [mul_div_assoc', le_div_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hv_le : ((m + 1 : ℕ) : ℝ) * δ ≤ 2 * Real.pi := by
        dsimp [δ]
        have hm_le : ((m + 1 : ℕ) : ℝ) ≤ 4 * (q : ℝ) := by exact_mod_cast hm4
        rw [mul_div_assoc', div_le_iff₀ (by positivity)]
        nlinarith [Real.pi_pos]
      have hu_le : (m : ℝ) * δ ≤ 2 * Real.pi := by
        have : (m : ℝ) * δ ≤ ((m + 1 : ℕ) : ℝ) * δ := by
          gcongr
          exact_mod_cast Nat.le_succ m
        linarith
      have hv_ge : Real.pi ≤ ((m + 1 : ℕ) : ℝ) * δ := by
        have : (m : ℝ) * δ ≤ ((m + 1 : ℕ) : ℝ) * δ := by
          gcongr
          exact_mod_cast Nat.le_succ m
        linarith
      have hsin_u : Real.sin ((m : ℝ) * δ) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu_ge) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
      have hsin_v : Real.sin (((m + 1 : ℕ) : ℝ) * δ) ≤ 0 := by
        have := Real.sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hv_ge) (by linarith)
        rw [Real.sin_sub_pi] at this
        linarith
      have hid : Real.sin ((m : ℝ) * δ) * Real.cos (((m + 1 : ℕ) : ℝ) * δ) -
          Real.cos ((m : ℝ) * δ) * Real.sin (((m + 1 : ℕ) : ℝ) * δ) = -Real.sin δ := by
        rw [show ((m + 1 : ℕ) : ℝ) * δ = (m : ℝ) * δ + δ by push_cast; ring,
          Real.sin_add, Real.cos_add]
        have hsc := Real.sin_sq_add_cos_sq ((m : ℝ) * δ)
        linear_combination -Real.sin δ * hsc
      have hcomb : z.ofLp 1 * Real.sin δ < 0 := by
        have hstrict : 0 < -(z.ofLp 0 * Real.sin ((m : ℝ) * δ) - z.ofLp 1 * Real.cos ((m : ℝ) * δ)) *
            (-Real.sin (((m + 1 : ℕ) : ℝ) * δ)) +
            (z.ofLp 0 * Real.sin (((m + 1 : ℕ) : ℝ) * δ) -
            z.ofLp 1 * Real.cos (((m + 1 : ℕ) : ℝ) * δ)) * (-Real.sin ((m : ℝ) * δ)) := by
          by_cases hsv : Real.sin (((m + 1 : ℕ) : ℝ) * δ) = 0
          · have hv2 : ((m + 1 : ℕ) : ℝ) * δ = 2 * Real.pi := by
              by_contra hne
              have hv_lt : ((m + 1 : ℕ) : ℝ) * δ < 2 * Real.pi := lt_of_le_of_ne hv_le hne
              have hv_gt : Real.pi < ((m + 1 : ℕ) : ℝ) * δ := by
                have : Real.pi < (m : ℝ) * δ + δ := by linarith
                simpa [Nat.cast_add, Nat.cast_one, add_mul, one_mul] using this
              have hneg := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hv_gt) (by linarith)
              rw [Real.sin_sub_pi] at hneg
              linarith
            rw [hv2, Real.sin_two_pi, Real.cos_two_pi] at hzm2
            linarith
          · have hsv_neg : 0 < -Real.sin (((m + 1 : ℕ) : ℝ) * δ) :=
              lt_of_le_of_ne (neg_nonneg.mpr hsin_v) (Ne.symm (neg_ne_zero.mpr hsv))
            have ha : 0 < -(z.ofLp 0 * Real.sin ((m : ℝ) * δ) - z.ofLp 1 * Real.cos ((m : ℝ) * δ)) *
                (-Real.sin (((m + 1 : ℕ) : ℝ) * δ)) := mul_pos (neg_pos.mpr hzm1) hsv_neg
            have hb : 0 ≤ (z.ofLp 0 * Real.sin (((m + 1 : ℕ) : ℝ) * δ) -
                z.ofLp 1 * Real.cos (((m + 1 : ℕ) : ℝ) * δ)) * (-Real.sin ((m : ℝ) * δ)) :=
              mul_nonneg hzm2.le (neg_nonneg.mpr hsin_u)
            linarith
        have hident : -(z.ofLp 0 * Real.sin ((m : ℝ) * δ) - z.ofLp 1 * Real.cos ((m : ℝ) * δ)) *
            (-Real.sin (((m + 1 : ℕ) : ℝ) * δ)) +
            (z.ofLp 0 * Real.sin (((m + 1 : ℕ) : ℝ) * δ) -
            z.ofLp 1 * Real.cos (((m + 1 : ℕ) : ℝ) * δ)) * (-Real.sin ((m : ℝ) * δ)) =
            z.ofLp 1 * (Real.sin ((m : ℝ) * δ) * Real.cos (((m + 1 : ℕ) : ℝ) * δ) -
              Real.cos ((m : ℝ) * δ) * Real.sin (((m + 1 : ℕ) : ℝ) * δ)) := by
          ring
        rw [hident, hid] at hstrict
        linarith
      nlinarith
  intro k₁ k₂ hne hk12 hk21
  wlog hklt : k₁ < k₂ generalizing k₁ k₂
  · exact (this hne.symm hk21 hk12 (lt_of_le_of_ne (Nat.le_of_not_lt hklt) hne.symm)).symm
  let m := k₂ - k₁
  have hm1 : 1 ≤ m := Nat.sub_pos_of_lt hklt
  have hm4 : m < 4 * q := hk12 hklt
  have hdisj := hdisj_zero m hm1 hm4
  rw [Set.disjoint_left]
  intro y hy1 hy2
  have hz : rot2D (-((k₁ : ℝ) * δ)) y ∈ rotWedge δ 0 ∩ rotWedge δ m := by
    refine ⟨?_, ?_⟩
    · simp only [rotWedge, Set.mem_preimage, Nat.cast_zero, zero_mul, neg_zero]
      have hrot0 : rot2D 0 (rot2D (-((k₁ : ℝ) * δ)) y) = rot2D (-((k₁ : ℝ) * δ)) y := by
        ext i
        fin_cases i
        · change (rot2DFun 0 (rot2D (-((k₁ : ℝ) * δ)) y)).ofLp 0 = _
          simp [rot2DFun]
        · change (rot2DFun 0 (rot2D (-((k₁ : ℝ) * δ)) y)).ofLp 1 = _
          simp [rot2DFun]
      rw [hrot0]
      exact hy1
    · simp only [rotWedge, Set.mem_preimage] at hy2 ⊢
      have hm_eq : (k₂ : ℝ) * δ = (m : ℝ) * δ + (k₁ : ℝ) * δ := by
        have : k₂ = m + k₁ := by omega
        rw [this]
        push_cast
        ring
      have hcomp : rot2D (-((m : ℝ) * δ)) (rot2D (-((k₁ : ℝ) * δ)) y) =
          rot2D (-((k₂ : ℝ) * δ)) y := by
        ext i
        fin_cases i
        · change (rot2DFun (-((m : ℝ) * δ)) (rot2D (-((k₁ : ℝ) * δ)) y)).ofLp 0 =
              (rot2DFun (-((k₂ : ℝ) * δ)) y).ofLp 0
          rw [rot2DFun_apply_zero, rot2DFun_apply_zero]
          change (rot2DFun (-((k₁ : ℝ) * δ)) y).ofLp 0 * Real.cos (-((m : ℝ) * δ)) -
              (rot2DFun (-((k₁ : ℝ) * δ)) y).ofLp 1 * Real.sin (-((m : ℝ) * δ)) = _
          rw [rot2DFun_apply_zero, rot2DFun_apply_one, hm_eq, neg_add, Real.cos_add, Real.sin_add]
          ring
        · change (rot2DFun (-((m : ℝ) * δ)) (rot2D (-((k₁ : ℝ) * δ)) y)).ofLp 1 =
              (rot2DFun (-((k₂ : ℝ) * δ)) y).ofLp 1
          rw [rot2DFun_apply_one, rot2DFun_apply_one]
          change (rot2DFun (-((k₁ : ℝ) * δ)) y).ofLp 0 * Real.sin (-((m : ℝ) * δ)) +
              (rot2DFun (-((k₁ : ℝ) * δ)) y).ofLp 1 * Real.cos (-((m : ℝ) * δ)) = _
          rw [rot2DFun_apply_zero, rot2DFun_apply_one, hm_eq, neg_add, Real.cos_add, Real.sin_add]
          ring
      rw [hcomp]
      exact hy2
  exact (Set.disjoint_left.mp hdisj) hz.1 hz.2

private lemma exists_sign_change {f : ℕ → ℝ} {a b : ℕ} (hab : a < b)
    (ha : f a < 0) (hb : 0 < f b) (hnz : ∀ k, a ≤ k → k ≤ b → f k ≠ 0) :
    ∃ k, a ≤ k ∧ k < b ∧ f k < 0 ∧ 0 < f (k + 1) := by
  induction b, hab using Nat.le_induction with
  | base => exact ⟨a, le_rfl, Nat.lt_succ_self a, ha, hb⟩
  | succ b hab ih =>
    by_cases hfb : 0 < f b
    · obtain ⟨k, hka, hkb, hfk, hfk1⟩ := ih hfb (fun k hk1 hk2 => hnz k hk1 (hk2.trans (Nat.le_succ b)))
      exact ⟨k, hka, hkb.trans (Nat.lt_succ_self b), hfk, hfk1⟩
    · have hfb_neg : f b < 0 := lt_of_le_of_ne (le_of_not_gt hfb) (hnz b (Nat.le_of_lt hab) (Nat.le_succ b))
      exact ⟨b, Nat.le_of_lt hab, Nat.lt_succ_self b, hfb_neg, hb⟩

private lemma γ2_rotWedge_eq {q : ℕ} (hq : 1 ≤ q) :
    let δ := Real.pi / (2 * (q : ℝ))
    ∀ k : ℕ, γ2 (rotWedge δ k) = (1 : ENNReal) / (4 * q : ℝ≥0) := by
  intro δ
  have hconst : ∀ k : ℕ, γ2 (rotWedge δ k) = γ2 (wedge δ) := fun k => by
    have mp := linearIsometryEquiv_measurePreserving_gauss (D := 2)
      (rot2D (-((k : ℝ) * δ))) (rot2D (-((k : ℝ) * δ))).measurePreserving
    exact mp.measure_preimage (wedge_measurable δ).nullMeasurableSet
  let L : ℕ → Set E2 := fun k =>
    { y : E2 | Real.sin ((k : ℝ) * δ) * y.ofLp 0 + (-Real.cos ((k : ℝ) * δ)) * y.ofLp 1 = 0 }
  have hL_zero : ∀ k : ℕ, γ2 (L k) = 0 := fun k => by
    apply γ2_line_zero
    by_contra h
    push Not at h
    have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * δ)
    rw [h.1, neg_eq_zero.mp h.2] at hsc
    norm_num at hsc
  let bad : Set E2 := ⋃ k ∈ Finset.range (4 * q), L k
  have hbad_zero : γ2 bad = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc
      γ2 bad ≤ ∑ k ∈ Finset.range (4 * q), γ2 (L k) := measure_biUnion_finset_le _ _
      _ = 0 := by simp [hL_zero]
  have hcov : Set.univ \ bad ⊆ ⋃ k ∈ Finset.range (4 * q), rotWedge δ k := by
    intro y ⟨_, hy⟩
    simp only [bad, Set.mem_iUnion, Finset.mem_range, not_exists] at hy
    let f : ℕ → ℝ := fun k => y.ofLp 0 * Real.sin ((k : ℝ) * δ) - y.ofLp 1 * Real.cos ((k : ℝ) * δ)
    have hfnz : ∀ k < 4 * q, f k ≠ 0 := fun k hk hfk => hy k hk (by
      simp only [L, Set.mem_ofPred_eq]
      linarith)
    have hf0 : f 0 = -y.ofLp 1 := by simp [f]
    have hf2q : f (2 * q) = y.ofLp 1 := by
      have h2q : ((2 * q : ℕ) : ℝ) * δ = Real.pi := by
        dsimp [δ]
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        push_cast
        field_simp
      dsimp [f]
      rw [h2q, Real.sin_pi, Real.cos_pi]
      ring
    have hf4q : f (4 * q) = -y.ofLp 1 := by
      have h4q : ((4 * q : ℕ) : ℝ) * δ = 2 * Real.pi := by
        dsimp [δ]
        have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
        push_cast
        rw [show (4 : ℝ) = 2 * 2 by norm_num]
        field_simp
      dsimp [f]
      rw [h4q, Real.sin_two_pi, Real.cos_two_pi]
      ring
    have h4q_nz : f (4 * q) ≠ 0 := by
      rw [hf4q, ← hf0]
      exact hfnz 0 (by omega)
    have h2q_lt : 2 * q < 4 * q := by omega
    have h0_lt : 0 < 2 * q := by omega
    by_cases hy1 : f 0 < 0
    · have hf2q_pos : 0 < f (2 * q) := by linarith
      obtain ⟨k, _, hk2, hfk, hfk1⟩ := exists_sign_change h0_lt hy1 hf2q_pos
        (fun k _ hk => hfnz k (hk.trans_lt h2q_lt))
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨k, hk2.trans h2q_lt, (rotWedge_mem_iff δ k y).mpr ⟨hfk, hfk1⟩⟩
    · have hf0_pos : 0 < f 0 := lt_of_le_of_ne (le_of_not_gt hy1) (hfnz 0 (by omega)).symm
      have hf2q_neg : f (2 * q) < 0 := by linarith
      have hf4q_pos : 0 < f (4 * q) := by linarith
      obtain ⟨k, _, hk4, hfk, hfk1⟩ := exists_sign_change h2q_lt hf2q_neg hf4q_pos
        (fun k _ hk => by
          by_cases hlt : k < 4 * q
          · exact hfnz k hlt
          · have heq : k = 4 * q := by omega
            subst heq
            exact h4q_nz)
      simp only [Set.mem_iUnion, Finset.mem_range]
      exact ⟨k, hk4, (rotWedge_mem_iff δ k y).mpr ⟨hfk, hfk1⟩⟩
  have hbad_meas : MeasurableSet bad :=
    MeasurableSet.biUnion (Finset.countable_toSet _) fun k _ =>
      isClosed_eq ((continuous_const.mul (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous).add
        (continuous_const.mul (EuclideanSpace.proj (1 : Fin 2) : E2 →L[ℝ] ℝ).continuous)) continuous_const
        |>.measurableSet
  have hunion : γ2 (⋃ k ∈ Finset.range (4 * q), rotWedge δ k) = 1 := by
    apply le_antisymm
    · exact (measure_mono (Set.subset_univ _)).trans γ2_univ.le
    · have h1 : γ2 (Set.univ \ bad) = 1 := by
        rw [measure_sdiff (Set.subset_univ _) hbad_meas.nullMeasurableSet
          (by rw [hbad_zero]; exact ENNReal.zero_ne_top), hbad_zero, tsub_zero, γ2_univ]
      rw [← h1]
      exact measure_mono hcov
  have hsum : (∑ k ∈ Finset.range (4 * q), γ2 (rotWedge δ k)) = 1 := by
    rw [← hunion, measure_biUnion_finset]
    · intro k₁ hk₁ k₂ hk₂ hne
      have h1 := Finset.mem_range.mp hk₁
      have h2 := Finset.mem_range.mp hk₂
      exact rotWedge_disjoint hq hne (fun _ => by omega) (fun _ => by omega)
    · intro k _
      exact (rot2D (-((k : ℝ) * δ))).continuous.measurable (wedge_measurable δ)
  have hwedge : ((4 * q : ℕ) : ENNReal) * γ2 (wedge δ) = 1 := by
    calc
      ((4 * q : ℕ) : ENNReal) * γ2 (wedge δ) = ∑ _k ∈ Finset.range (4 * q), γ2 (wedge δ) := by
        simp [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ = ∑ k ∈ Finset.range (4 * q), γ2 (rotWedge δ k) := by
        refine Finset.sum_congr rfl fun k _ => (hconst k).symm
      _ = 1 := hsum
  intro k
  rw [hconst k]
  have h4q_ne : ((4 * q : ℕ) : ENNReal) ≠ 0 := by positivity
  have h4q_top : ((4 * q : ℕ) : ENNReal) ≠ ⊤ := ENNReal.natCast_ne_top _
  have hmul : ((4 * q : ℕ) : ENNReal)⁻¹ * (((4 * q : ℕ) : ENNReal) * γ2 (wedge δ)) =
      ((4 * q : ℕ) : ENNReal)⁻¹ * 1 := congrArg (((4 * q : ℕ) : ENNReal)⁻¹ * ·) hwedge
  rw [← mul_assoc, ENNReal.inv_mul_cancel h4q_ne h4q_top, one_mul, mul_one] at hmul
  rw [hmul]
  simp [ENNReal.coe_natCast, one_div]

private lemma γ2_aset_rat {p q : ℕ} (hp : 1 ≤ p) (hpq : p < q) :
    γ2 (aset ((p : ℝ) / q * Real.pi)) = ENNReal.ofReal ((p : ℝ) / (2 * q)) := by
  have hq : 1 ≤ q := hp.trans hpq.le
  let δ : ℝ := Real.pi / (2 * (q : ℝ))
  let θ : ℝ := (p : ℝ) / q * Real.pi
  have hθ_eq : θ = ((2 * p : ℕ) : ℝ) * δ := by
    dsimp [θ, δ]
    push_cast
    ring
  have hθ_pos : 0 < θ := by
    dsimp [θ]
    have : (0 : ℝ) < p := by exact_mod_cast hp
    have : (0 : ℝ) < q := by exact_mod_cast hq
    positivity
  have hθ_lt : θ < Real.pi := by
    dsimp [θ]
    have hpq' : (p : ℝ) < q := by exact_mod_cast hpq
    have hq' : (0 : ℝ) < q := by exact_mod_cast hq
    rw [div_mul_eq_mul_div, div_lt_iff₀ hq']
    nlinarith [Real.pi_pos]
  let L : ℕ → Set E2 := fun k =>
    { y : E2 | Real.sin ((k : ℝ) * δ) * y.ofLp 0 + (-Real.cos ((k : ℝ) * δ)) * y.ofLp 1 = 0 }
  have hL_zero : ∀ k : ℕ, γ2 (L k) = 0 := fun k => by
    apply γ2_line_zero
    by_contra h
    push Not at h
    have hsc := Real.sin_sq_add_cos_sq ((k : ℝ) * δ)
    rw [h.1, neg_eq_zero.mp h.2] at hsc
    norm_num at hsc
  let bad : Set E2 := ⋃ k ∈ Finset.Icc (3 * q) (3 * q + 2 * p), L k
  have hbad_zero : γ2 bad = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc
      γ2 bad ≤ ∑ k ∈ Finset.Icc (3 * q) (3 * q + 2 * p), γ2 (L k) := measure_biUnion_finset_le _ _
      _ = 0 := by simp [hL_zero]
  let U : Set E2 := ⋃ k ∈ Finset.Ico (3 * q) (3 * q + 2 * p), rotWedge δ k
  have hsin_shift (t : ℝ) : Real.sin (3 * Real.pi / 2 + t) = -Real.cos t := by
    rw [show 3 * Real.pi / 2 + t = (Real.pi / 2 + t) + Real.pi by ring, Real.sin_add_pi,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hcos_shift (t : ℝ) : Real.cos (3 * Real.pi / 2 + t) = Real.sin t := by
    rw [show 3 * Real.pi / 2 + t = (Real.pi / 2 + t) + Real.pi by ring, Real.cos_add_pi,
      Real.cos_add, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  have hU_sub : U ⊆ aset θ := by
    intro y hy
    simp only [U, Set.mem_iUnion, Finset.mem_Ico] at hy
    obtain ⟨k, ⟨hk1, hk2⟩, hyk⟩ := hy
    rw [rotWedge_mem_iff] at hyk
    let r := k - 3 * q
    have hr_lt : r < 2 * p := by omega
    have hk_eq : k = 3 * q + r := by omega
    have h3q : ((3 * q : ℕ) : ℝ) * δ = 3 * Real.pi / 2 := by
      dsimp [δ]
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast
      field_simp
    have hkδ : (k : ℝ) * δ = 3 * Real.pi / 2 + (r : ℝ) * δ := by
      rw [hk_eq]
      push_cast
      rw [add_mul]
      have h3q' : 3 * (q : ℝ) * δ = 3 * Real.pi / 2 := by exact_mod_cast h3q
      rw [h3q']
    have hk1δ : ((k + 1 : ℕ) : ℝ) * δ = 3 * Real.pi / 2 + ((r + 1 : ℕ) : ℝ) * δ := by
      rw [hk_eq]
      push_cast
      rw [show (3 * (q : ℝ) + (r : ℝ) + 1) * δ = 3 * (q : ℝ) * δ + ((r : ℝ) + 1) * δ by ring]
      have h3q' : 3 * (q : ℝ) * δ = 3 * Real.pi / 2 := by exact_mod_cast h3q
      rw [h3q']
    rw [hkδ, hk1δ, hsin_shift, hcos_shift, hsin_shift, hcos_shift] at hyk
    rcases hyk with ⟨hy_left, hy_right⟩
    have ha : 0 < y.ofLp 0 * Real.cos ((r : ℝ) * δ) + y.ofLp 1 * Real.sin ((r : ℝ) * δ) := by
      linarith
    have hb : 0 < -(y.ofLp 0 * Real.cos (((r + 1 : ℕ) : ℝ) * δ) +
        y.ofLp 1 * Real.sin (((r + 1 : ℕ) : ℝ) * δ)) := by
      linarith
    have hδpos : 0 < δ := by dsimp [δ]; positivity
    have hr1_lt : ((r + 1 : ℕ) : ℝ) * δ ≤ θ := by
      rw [hθ_eq]
      gcongr
      exact_mod_cast hr_lt
    have hr_nonneg : 0 ≤ (r : ℝ) * δ := by positivity
    have hr1_pos : 0 < ((r + 1 : ℕ) : ℝ) * δ := by positivity
    have hsin_r : 0 ≤ Real.sin ((r : ℝ) * δ) :=
      Real.sin_nonneg_of_nonneg_of_le_pi hr_nonneg ((mul_le_mul_of_nonneg_right
        (by exact_mod_cast Nat.le_succ r) hδpos.le).trans (hr1_lt.trans hθ_lt.le))
    have hsin_r1 : 0 < Real.sin (((r + 1 : ℕ) : ℝ) * δ) :=
      Real.sin_pos_of_pos_of_lt_pi hr1_pos (hr1_lt.trans_lt hθ_lt)
    have hsinδ : 0 < Real.sin δ :=
      Real.sin_pos_of_pos_of_lt_pi hδpos (by
        have h1 : δ ≤ ((r + 1 : ℕ) : ℝ) * δ := by
          nth_rw 1 [← one_mul δ]
          gcongr
          exact_mod_cast Nat.succ_pos r
        linarith)
    have hy0 : 0 < y.ofLp 0 := by
      have hid : Real.cos ((r : ℝ) * δ) * Real.sin (((r + 1 : ℕ) : ℝ) * δ) -
          Real.cos (((r + 1 : ℕ) : ℝ) * δ) * Real.sin ((r : ℝ) * δ) = Real.sin δ := by
        rw [show ((r + 1 : ℕ) : ℝ) * δ = (r : ℝ) * δ + δ by push_cast; ring,
          Real.sin_add, Real.cos_add]
        have hsc := Real.sin_sq_add_cos_sq ((r : ℝ) * δ)
        linear_combination Real.sin δ * hsc
      have h1 : 0 < (y.ofLp 0 * Real.cos ((r : ℝ) * δ) + y.ofLp 1 * Real.sin ((r : ℝ) * δ)) *
          Real.sin (((r + 1 : ℕ) : ℝ) * δ) := mul_pos ha hsin_r1
      have h2 : 0 ≤ -(y.ofLp 0 * Real.cos (((r + 1 : ℕ) : ℝ) * δ) +
          y.ofLp 1 * Real.sin (((r + 1 : ℕ) : ℝ) * δ)) * Real.sin ((r : ℝ) * δ) :=
        mul_nonneg hb.le hsin_r
      have hident : (y.ofLp 0 * Real.cos ((r : ℝ) * δ) + y.ofLp 1 * Real.sin ((r : ℝ) * δ)) *
          Real.sin (((r + 1 : ℕ) : ℝ) * δ) +
          -(y.ofLp 0 * Real.cos (((r + 1 : ℕ) : ℝ) * δ) +
          y.ofLp 1 * Real.sin (((r + 1 : ℕ) : ℝ) * δ)) * Real.sin ((r : ℝ) * δ) =
          y.ofLp 0 * Real.sin δ := by
        linear_combination y.ofLp 0 * hid
      have hcomb : 0 < y.ofLp 0 * Real.sin δ := by linarith
      exact (mul_pos_iff.mp hcomb).elim (fun ⟨h, _⟩ => h) (fun ⟨_, h⟩ => absurd hsinδ h.not_gt)
    have hy_mem_r1 : y ∈ aset (((r + 1 : ℕ) : ℝ) * δ) := ⟨hy0, by linarith⟩
    exact aset_mono hr1_pos hr1_lt hθ_lt hy_mem_r1
  have hsub_U : aset θ \ bad ⊆ U := by
    intro y ⟨hyA, hybad⟩
    simp only [bad, Set.mem_iUnion, Finset.mem_Icc, not_exists] at hybad
    let f : ℕ → ℝ := fun k => y.ofLp 0 * Real.sin ((k : ℝ) * δ) - y.ofLp 1 * Real.cos ((k : ℝ) * δ)
    have hfnz : ∀ k, 3 * q ≤ k → k ≤ 3 * q + 2 * p → f k ≠ 0 := fun k hk1 hk2 hfk =>
      hybad k ⟨hk1, hk2⟩ (by simp only [L, Set.mem_ofPred_eq]; linarith)
    have h3q : ((3 * q : ℕ) : ℝ) * δ = 3 * Real.pi / 2 := by
      dsimp [δ]
      have hqne : (q : ℝ) ≠ 0 := by exact_mod_cast (by omega : q ≠ 0)
      push_cast
      field_simp
    have hf3q : f (3 * q) = -y.ofLp 0 := by
      have hs : Real.sin (3 * Real.pi / 2) = -1 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.sin_add_pi, Real.sin_pi_div_two]
      have hc : Real.cos (3 * Real.pi / 2) = 0 := by
        rw [show 3 * Real.pi / 2 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi, Real.cos_pi_div_two,
          neg_zero]
      dsimp [f]
      rw [h3q, hs, hc]
      ring
    have hfend : f (3 * q + 2 * p) = -(Real.cos θ * y.ofLp 0 + Real.sin θ * y.ofLp 1) := by
      have hend : ((3 * q + 2 * p : ℕ) : ℝ) * δ = 3 * Real.pi / 2 + θ := by
        rw [hθ_eq]
        push_cast
        rw [add_mul]
        have h3q' : 3 * (q : ℝ) * δ = 3 * Real.pi / 2 := by exact_mod_cast h3q
        rw [h3q']
      dsimp [f]
      rw [hend, hsin_shift, hcos_shift]
      ring
    have hlt : 3 * q < 3 * q + 2 * p := by omega
    obtain ⟨k, hk1, hk2, hfk, hfk1⟩ := exists_sign_change hlt (by rw [hf3q]; linarith [hyA.1])
      (by rw [hfend]; linarith [hyA.2]) hfnz
    simp only [U, Set.mem_iUnion, Finset.mem_Ico]
    exact ⟨k, ⟨hk1, hk2⟩, (rotWedge_mem_iff δ k y).mpr ⟨hfk, hfk1⟩⟩
  have hγ_U : γ2 U = ENNReal.ofReal ((p : ℝ) / (2 * q)) := by
    have hU_eq : γ2 U = ∑ k ∈ Finset.Ico (3 * q) (3 * q + 2 * p), γ2 (rotWedge δ k) := by
      rw [measure_biUnion_finset]
      · intro k₁ hk₁ k₂ hk₂ hne
        have h1 := Finset.mem_Ico.mp hk₁
        have h2 := Finset.mem_Ico.mp hk₂
        exact rotWedge_disjoint hq hne (fun _ => by omega) (fun _ => by omega)
      · intro k _
        exact (rot2D (-((k : ℝ) * δ))).continuous.measurable (wedge_measurable δ)
    rw [hU_eq]
    have hw : ∀ k : ℕ, γ2 (rotWedge δ k) = (1 : ENNReal) / (4 * q : ℝ≥0) := fun k => γ2_rotWedge_eq hq k
    simp_rw [hw]
    rw [Finset.sum_const, Nat.card_Ico, show 3 * q + 2 * p - 3 * q = 2 * p by omega, nsmul_eq_mul]
    have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
    have hfrac : ((1 : ENNReal) / (4 * q : ℝ≥0)) = ENNReal.ofReal (1 / (4 * (q : ℝ))) := by
      rw [one_div, one_div, ENNReal.ofReal_inv_of_pos (by positivity)]
      norm_cast
    rw [hfrac, ← ENNReal.ofReal_natCast (2 * p), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    push_cast
    field_simp
    norm_num
  have hU_le : γ2 U ≤ γ2 (aset θ) := measure_mono hU_sub
  have hA_le : γ2 (aset θ) ≤ γ2 U := by
    calc
      γ2 (aset θ) = γ2 (aset θ \ bad) := by
        rw [← measure_sdiff_null hbad_zero]
      _ ≤ γ2 U := measure_mono hsub_U
  rw [← hγ_U]
  exact le_antisymm hA_le hU_le

private lemma γ2_aset_zero : γ2 (aset 0) = 0 := by
  have h : aset 0 = ∅ := by
    ext x
    dsimp [aset]
    simp only [Set.mem_empty_iff_false, iff_false, not_and,
      Real.cos_zero, one_mul, Real.sin_zero, zero_mul, add_zero]
    intro hx0 hx1
    linarith
  rw [h, measure_empty]

private lemma γ2_aset_pi : γ2 (aset Real.pi) = ENNReal.ofReal (1 / 2) := by
  have heq : aset Real.pi = { x : E2 | 0 < x.ofLp 0 } := by
    ext x
    simp only [aset, Set.mem_ofPred_eq, Real.cos_pi, neg_mul, one_mul, Real.sin_pi, zero_mul,
      add_zero, Left.neg_neg_iff]
    exact ⟨fun h => h.1, fun h => ⟨h, h⟩⟩
  rw [heq]
  let R := { x : E2 | 0 < x.ofLp 0 }
  let L := { x : E2 | x.ofLp 0 < 0 }
  let Z := { x : E2 | 1 * x.ofLp 0 + 0 * x.ofLp 1 = 0 }
  have hZ : γ2 Z = 0 := γ2_line_zero (Or.inl one_ne_zero)
  have hRL : γ2 L = γ2 R := by
    have mp := linearIsometryEquiv_measurePreserving_gauss (D := 2) reflX2D reflX2D.measurePreserving
    have hpre : reflX2D ⁻¹' R = L := by
      ext x
      simp [R, L, reflX2D]
    rw [← hpre]
    exact mp.measure_preimage (isOpen_lt continuous_const
      (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous).measurableSet.nullMeasurableSet
  have hcov : Set.univ = (R ∪ L) ∪ Z := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, R, L, Z, Set.mem_ofPred_eq, one_mul, zero_mul, add_zero,
      true_iff]
    rcases lt_trichotomy (x.ofLp 0) 0 with h | h | h
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
    · exact Or.inl (Or.inl h)
  have hdisj : Disjoint R L := Set.disjoint_left.mpr fun x h1 h2 => by
    simp [R, L] at h1 h2
    linarith
  have hsum : γ2 R + γ2 L = 1 := by
    have h1 : γ2 ((R ∪ L) ∪ Z) = γ2 (R ∪ L) := by
      apply le_antisymm
      · calc
          γ2 ((R ∪ L) ∪ Z) ≤ γ2 (R ∪ L) + γ2 Z := measure_union_le _ _
          _ = γ2 (R ∪ L) := by simp [hZ]
      · exact measure_mono Set.subset_union_left
    have h2 : γ2 (R ∪ L) = γ2 R + γ2 L :=
      measure_union hdisj (isOpen_lt (EuclideanSpace.proj (0 : Fin 2) : E2 →L[ℝ] ℝ).continuous
        continuous_const).measurableSet
    rw [← h2, ← h1, ← hcov, γ2_univ]
  rw [hRL, ← two_mul] at hsum
  have hmul : (2 : ENNReal)⁻¹ * (2 * γ2 R) = (2 : ENNReal)⁻¹ * 1 := congrArg ((2 : ENNReal)⁻¹ * ·) hsum
  rw [← mul_assoc, ENNReal.inv_mul_cancel (by norm_num) (by norm_num), one_mul, mul_one] at hmul
  rw [hmul, ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_one]
  norm_num

private lemma γ2_aset_eq {θ : ℝ} (h0 : 0 ≤ θ) (hpi : θ ≤ Real.pi) :
    γ2 (aset θ) = ENNReal.ofReal (θ / (2 * Real.pi)) := by
  rcases eq_or_lt_of_le h0 with rfl | h0_pos
  · simpa using γ2_aset_zero
  rcases eq_or_lt_of_le hpi with rfl | hpi_lt
  · rw [γ2_aset_pi]
    congr 1
    field_simp
  have hfin : γ2 (aset θ) ≠ ⊤ :=
    ne_top_of_le_ne_top (by rw [γ2_univ]; exact ENNReal.one_ne_top) (measure_mono (Set.subset_univ _))
  have h_real : (γ2 (aset θ)).toReal = θ / (2 * Real.pi) := by
    have h_abs : ∀ ε > 0, |(γ2 (aset θ)).toReal - θ / (2 * Real.pi)| ≤ ε := by
      intro ε hε
      let t := θ / Real.pi
      have ht0 : 0 < t := div_pos h0_pos Real.pi_pos
      have ht1 : t < 1 := (div_lt_one Real.pi_pos).mpr hpi_lt
      have hm_pos : 0 < min (min t (1 - t)) (2 * ε) := by positivity
      obtain ⟨q0, hq0_lt⟩ := exists_nat_one_div_lt hm_pos
      let q := q0 + 1
      have hq_lt : 1 / (q : ℝ) < min (min t (1 - t)) (2 * ε) := by
        simpa [q] using hq0_lt
      have hqt : 1 / (q : ℝ) < t := hq_lt.trans_le ((min_le_left _ _).trans (min_le_left _ _))
      have hq1t : 1 / (q : ℝ) < 1 - t := hq_lt.trans_le ((min_le_left _ _).trans (min_le_right _ _))
      have hqeps : 1 / (q : ℝ) < 2 * ε := hq_lt.trans_le (min_le_right _ _)
      have hqpos : (0 : ℝ) < q := by positivity
      let p : ℕ := Nat.floor ((q : ℝ) * t)
      have h1lt : 1 ≤ (q : ℝ) * t := by
        rw [one_div, inv_lt_iff_one_lt_mul₀ hqpos] at hqt
        linarith
      have hp1 : 1 ≤ p := Nat.le_floor (by exact_mod_cast h1lt)
      have hpq : p + 1 < q := by
        have h1 : (p : ℝ) ≤ (q : ℝ) * t := Nat.floor_le (by positivity)
        have h2 : (q : ℝ) * t < (q : ℝ) - 1 := by
          rw [one_div] at hq1t
          have := mul_lt_mul_of_pos_left hq1t hqpos
          rw [mul_inv_cancel₀ hqpos.ne'] at this
          linarith
        have h3 : ((p + 1 : ℕ) : ℝ) < (q : ℝ) := by push_cast; linarith
        exact_mod_cast h3
      have hpq' : p < q := by omega
      have hθ1 : 0 < (p : ℝ) / q * Real.pi := by
        have : (0 : ℝ) < p := by exact_mod_cast hp1
        positivity
      have hθ1_le : (p : ℝ) / q * Real.pi ≤ θ := by
        have h1 : (p : ℝ) ≤ (q : ℝ) * t := Nat.floor_le (by positivity)
        rw [div_mul_eq_mul_div, div_le_iff₀ hqpos]
        calc
          (p : ℝ) * Real.pi ≤ (q : ℝ) * t * Real.pi := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
          _ = θ * (q : ℝ) := by dsimp [t]; field_simp
      have hθ_le2 : θ ≤ ((p + 1 : ℕ) : ℝ) / q * Real.pi := by
        have h1 : (q : ℝ) * t < ((p + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        rw [div_mul_eq_mul_div, le_div_iff₀ hqpos]
        have h2 : θ * (q : ℝ) = (q : ℝ) * t * Real.pi := by dsimp [t]; field_simp
        rw [h2]
        exact mul_le_mul_of_nonneg_right h1.le Real.pi_pos.le
      have hθ2_lt : ((p + 1 : ℕ) : ℝ) / q * Real.pi < Real.pi := by
        have hp1_lt : ((p + 1 : ℕ) : ℝ) < q := by exact_mod_cast hpq
        rw [div_mul_eq_mul_div, div_lt_iff₀ hqpos]
        nlinarith [Real.pi_pos]
      have hm1 : γ2 (aset ((p : ℝ) / q * Real.pi)) ≤ γ2 (aset θ) :=
        measure_mono (aset_mono hθ1 hθ1_le hpi_lt)
      have hm2 : γ2 (aset θ) ≤ γ2 (aset (((p + 1 : ℕ) : ℝ) / q * Real.pi)) :=
        measure_mono (aset_mono h0_pos hθ_le2 hθ2_lt)
      rw [γ2_aset_rat hp1 hpq'] at hm1
      rw [γ2_aset_rat (by omega : 1 ≤ p + 1) hpq] at hm2
      have hlow : (p : ℝ) / (2 * q) ≤ (γ2 (aset θ)).toReal := by
        have := ENNReal.toReal_mono hfin hm1
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have hhigh : (γ2 (aset θ)).toReal ≤ ((p + 1 : ℕ) : ℝ) / (2 * q) := by
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hm2
        rwa [ENNReal.toReal_ofReal (by positivity)] at this
      have ht_low : (p : ℝ) / (2 * q) ≤ θ / (2 * Real.pi) := by
        have h1 : (p : ℝ) ≤ (q : ℝ) * t := Nat.floor_le (by positivity)
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          (p : ℝ) * (2 * Real.pi) ≤ (q : ℝ) * t * (2 * Real.pi) := by gcongr
          _ = θ * (2 * (q : ℝ)) := by dsimp [t]; field_simp
      have ht_high : θ / (2 * Real.pi) ≤ ((p + 1 : ℕ) : ℝ) / (2 * q) := by
        have h1 : (q : ℝ) * t < ((p + 1 : ℕ) : ℝ) := by
          push_cast
          exact Nat.lt_floor_add_one _
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc
          θ * (2 * (q : ℝ)) = (q : ℝ) * t * (2 * Real.pi) := by dsimp [t]; field_simp
          _ ≤ ((p + 1 : ℕ) : ℝ) * (2 * Real.pi) := by gcongr
      have hgap : ((p + 1 : ℕ) : ℝ) / (2 * q) - (p : ℝ) / (2 * q) < ε := by
        have : ((p + 1 : ℕ) : ℝ) / (2 * q) - (p : ℝ) / (2 * q) = (1 / (q : ℝ)) / 2 := by
          push_cast
          ring
        rw [this]
        linarith
      rw [abs_le]
      constructor <;> linarith
    by_contra hne
    have hpos : 0 < |(γ2 (aset θ)).toReal - θ / (2 * Real.pi)| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have := h_abs (|(γ2 (aset θ)).toReal - θ / (2 * Real.pi)| / 2) (by positivity)
    linarith
  rw [← ENNReal.ofReal_toReal hfin, h_real]

private lemma integral_2d_grothendieck (ρ : ℝ) (hρ : -1 ≤ ρ ∧ ρ ≤ 1) :
    (∫ y : E2, sign0 (y.ofLp 0) * sign0 (ρ * y.ofLp 0 + √(1 - ρ ^ 2) * y.ofLp 1) *
      gaussDensity 2 y) = (2 / Real.pi) * Real.arcsin ρ := by
  let θ := Real.arccos ρ
  have hθ0 : 0 ≤ θ := Real.arccos_nonneg ρ
  have hθpi : θ ≤ Real.pi := Real.arccos_le_pi ρ
  have hcos : Real.cos θ = ρ := Real.cos_arccos hρ.1 hρ.2
  have hsin : Real.sin θ = √(1 - ρ ^ 2) := Real.sin_arccos ρ
  let f : E2 → ℝ := fun y =>
    sign0 (y.ofLp 0) * sign0 (Real.cos θ * y.ofLp 0 + Real.sin θ * y.ofLp 1)
  have hmain : (∫ y : E2, f y * gaussDensity 2 y) = ∫ y : E2, f y ∂γ2 := by
    rw [γ2, gaussMeasure, integral_withDensity_eq_integral_smul (gaussNN_measurable 2)]
    congr 1
    ext y
    change f y * gaussDensity 2 y = (gaussNN 2 y : ℝ) * f y
    rw [mul_comm]
    rfl
  have hf_eq : (fun y : E2 => f y * gaussDensity 2 y) =
      fun y => sign0 (y.ofLp 0) * sign0 (ρ * y.ofLp 0 + √(1 - ρ ^ 2) * y.ofLp 1) * gaussDensity 2 y := by
    ext y
    simp [f, hcos, hsin]
  rw [← hf_eq, hmain]
  let A1 := aset θ
  let A2 := neg2D ⁻¹' aset θ
  let Z1 : Set E2 := { y : E2 | 1 * y.ofLp 0 + 0 * y.ofLp 1 = 0 }
  let Z2 : Set E2 := { y : E2 | Real.cos θ * y.ofLp 0 + Real.sin θ * y.ofLp 1 = 0 }
  have hZ1 : γ2 Z1 = 0 := γ2_line_zero (Or.inl one_ne_zero)
  have hZ2 : γ2 Z2 = 0 := by
    apply γ2_line_zero
    by_contra h
    push Not at h
    have hsc := Real.sin_sq_add_cos_sq θ
    rw [h.1, h.2] at hsc
    norm_num at hsc
  have hZ : γ2 (Z1 ∪ Z2) = 0 := by
    rw [← nonpos_iff_eq_zero]
    calc
      γ2 (Z1 ∪ Z2) ≤ γ2 Z1 + γ2 Z2 := measure_union_le Z1 Z2
      _ = 0 := by simp [hZ1, hZ2]
  have hae : f =ᵐ[γ2] fun y =>
      (1 : ℝ) - 2 * A1.indicator (fun _ => (1 : ℝ)) y - 2 * A2.indicator (fun _ => (1 : ℝ)) y := by
    rw [EventuallyEq, ae_iff]
    have hsub : { y : E2 | ¬ f y =
        1 - 2 * A1.indicator (fun _ => (1 : ℝ)) y - 2 * A2.indicator (fun _ => (1 : ℝ)) y } ⊆
        Z1 ∪ Z2 := by
      intro y hy
      by_contra hyZ
      apply hy
      simp only [Set.mem_union, Z1, Z2, Set.mem_ofPred_eq, one_mul, zero_mul, add_zero, not_or] at hyZ
      rcases hyZ with ⟨hy0_ne, hyu_ne⟩
      have hA2_iff : y ∈ A2 ↔ y.ofLp 0 < 0 ∧ 0 < Real.cos θ * y.ofLp 0 + Real.sin θ * y.ofLp 1 := by
        have hneg : neg2D y = -y := rfl
        rw [show y ∈ A2 ↔ neg2D y ∈ aset θ from Iff.rfl, hneg]
        simp only [aset, Set.mem_ofPred_eq, PiLp.neg_apply]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      by_cases h1 : y ∈ A1
      · have h2 : y ∉ A2 := fun h2 => by linarith [h1.1, (hA2_iff.mp h2).1]
        simp only [Set.indicator_of_mem h1, Set.indicator_of_notMem h2, f, sign0]
        rw [if_pos h1.1.le, if_neg (not_le.mpr h1.2)]
        norm_num
      · by_cases h2 : y ∈ A2
        · have h2' := hA2_iff.mp h2
          simp only [Set.indicator_of_notMem h1, Set.indicator_of_mem h2, f, sign0]
          rw [if_neg (not_le.mpr h2'.1), if_pos h2'.2.le]
          norm_num
        · simp only [Set.indicator_of_notMem h1, Set.indicator_of_notMem h2, mul_zero, sub_zero, f, sign0]
          rcases lt_or_gt_of_ne hy0_ne with hy0_neg | hy0_pos
          · have hu_neg : Real.cos θ * y.ofLp 0 + Real.sin θ * y.ofLp 1 < 0 := by
              by_contra hge
              exact h2 (hA2_iff.mpr ⟨hy0_neg, lt_of_le_of_ne (not_lt.mp hge) (Ne.symm hyu_ne)⟩)
            rw [if_neg (not_le.mpr hy0_neg), if_neg (not_le.mpr hu_neg)]
            norm_num
          · have hu_pos : 0 < Real.cos θ * y.ofLp 0 + Real.sin θ * y.ofLp 1 := by
              by_contra hle
              exact h1 ⟨hy0_pos, lt_of_le_of_ne (not_lt.mp hle) hyu_ne⟩
            rw [if_pos hy0_pos.le, if_pos hu_pos.le]
            norm_num
    rw [← nonpos_iff_eq_zero]
    exact (measure_mono hsub).trans hZ.le
  have hγ2_prob : IsProbabilityMeasure γ2 := ⟨γ2_univ⟩
  have hA1_meas : MeasurableSet A1 := aset_measurable θ
  have hA2_meas : MeasurableSet A2 := neg2D.continuous.measurable (aset_measurable θ)
  have hint1 : Integrable (fun _ : E2 => (1 : ℝ)) γ2 := integrable_const 1
  have hintA1 : Integrable (fun y => 2 * A1.indicator (fun _ => (1 : ℝ)) y) γ2 :=
    ((integrable_const (1 : ℝ)).indicator hA1_meas).const_mul 2
  have hintA2 : Integrable (fun y => 2 * A2.indicator (fun _ => (1 : ℝ)) y) γ2 :=
    ((integrable_const (1 : ℝ)).indicator hA2_meas).const_mul 2
  rw [integral_congr_ae hae]
  have heq1 : (fun a : E2 => 1 - 2 * A1.indicator (fun _ => (1 : ℝ)) a -
      2 * A2.indicator (fun _ => (1 : ℝ)) a) =
      fun a => ((fun _ : E2 => (1 : ℝ)) - fun y => 2 * A1.indicator (fun _ => (1 : ℝ)) y) a -
        (fun y : E2 => 2 * A2.indicator (fun _ => (1 : ℝ)) y) a := rfl
  have heq2 : (fun a : E2 => ((fun _ : E2 => (1 : ℝ)) - fun y => 2 * A1.indicator (fun _ => (1 : ℝ)) y) a) =
      fun a => (1 : ℝ) - 2 * A1.indicator (fun _ => (1 : ℝ)) a := rfl
  have hA1_int : (∫ a : E2, A1.indicator (fun _ => (1 : ℝ)) a ∂γ2) = γ2.real A1 :=
    integral_indicator_one hA1_meas
  have hA2_int : (∫ a : E2, A2.indicator (fun _ => (1 : ℝ)) a ∂γ2) = γ2.real A2 :=
    integral_indicator_one hA2_meas
  rw [heq1, integral_sub (hint1.sub hintA1) hintA2, heq2, integral_sub hint1 hintA1,
    integral_const, smul_eq_mul, mul_one,
    integral_const_mul, integral_const_mul, hA1_int, hA2_int]
  simp only [Measure.real_def]
  have hmA1 : γ2 A1 = ENNReal.ofReal (θ / (2 * Real.pi)) := γ2_aset_eq hθ0 hθpi
  have hmA2 : γ2 A2 = γ2 A1 :=
    (linearIsometryEquiv_measurePreserving_gauss (D := 2) neg2D neg2D.measurePreserving).measure_preimage
      hA1_meas.nullMeasurableSet
  rw [hmA2, hmA1, γ2_univ, ENNReal.toReal_one, ENNReal.toReal_ofReal (by positivity)]
  have harcsin : Real.arcsin ρ = Real.pi / 2 - θ := by
    have hs : Real.sin (Real.pi / 2 - θ) = ρ := by
      rw [Real.sin_pi_div_two_sub, hcos]
    rw [← hs, Real.arcsin_sin (by linarith) (by linarith)]
  rw [harcsin]
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring

private lemma grothendieck_identity {n : ℕ} (hn : 1 ≤ n) (p q : EuclideanSpace ℝ (Fin n ⊕ Fin n))
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) :
    (∫ x : EuclideanSpace ℝ (Fin n ⊕ Fin n),
      sign0 (inner ℝ p x) * sign0 (inner ℝ q x) * gaussDensity (2 * n) x) =
      (2 / Real.pi) * Real.arcsin (inner ℝ p q) := by
  let α := Fin n ⊕ Fin n
  let E := EuclideanSpace ℝ α
  let ρ := inner ℝ p q
  have hcard : Fintype.card α = 2 * n := by
    simp [α, two_mul]
  obtain ⟨r, hr⟩ : ∃ r : ℕ, 2 * n = r + 2 := ⟨2 * n - 2, by omega⟩
  have hfin : Module.finrank ℝ E = Fintype.card (Fin (r + 2)) := by
    rw [finrank_euclideanSpace, Fintype.card_fin, hcard, hr]
  have hρ_abs : |ρ| ≤ 1 := by
    have := abs_real_inner_le_norm p q
    rwa [hp, hq, mul_one] at this
  have hρ_bounds : -1 ≤ ρ ∧ ρ ≤ 1 := abs_le.mp hρ_abs
  by_cases hρ1 : ρ = 1
  · have hsub : ‖p - q‖ ^ 2 = 0 := by
      rw [norm_sub_sq_real, hp, hq]
      change 1 ^ 2 - 2 * ρ + 1 ^ 2 = 0
      rw [hρ1]
      norm_num
    have hpq : q = p := by
      have : ‖p - q‖ = 0 := sq_eq_zero_iff.mp hsub
      exact (sub_eq_zero.mp (norm_eq_zero.mp this)).symm
    rw [hpq]
    have hsign : ∀ x : E, sign0 (inner ℝ p x) * sign0 (inner ℝ p x) = 1 := fun x => by
      dsimp [sign0]
      split_ifs <;> norm_num
    simp_rw [hsign, one_mul]
    have hself : inner ℝ p p = 1 := by rw [real_inner_self_eq_norm_sq, hp, one_pow]
    rw [hself, Real.arcsin_one]
    have hv_empty : Orthonormal ℝ ((∅ : Set (Fin (r + 2))).domRestrict (fun _ : Fin (r + 2) => (0 : E))) := by
      simp [Orthonormal]
    obtain ⟨b, _⟩ := hv_empty.exists_orthonormalBasis_extension_of_card_eq hfin
    have hred := (gauss_basis_reduce (hcard.trans hr) b (fun _ _ => 1)).2.1
    rw [hr, hred]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  by_cases hρm1 : ρ = -1
  · have hadd : ‖p + q‖ ^ 2 = 0 := by
      rw [norm_add_sq_real, hp, hq]
      change 1 ^ 2 + 2 * ρ + 1 ^ 2 = 0
      rw [hρm1]
      norm_num
    have hpq : q = -p := by
      have : ‖p + q‖ = 0 := sq_eq_zero_iff.mp hadd
      exact eq_neg_of_add_eq_zero_right (norm_eq_zero.mp this)
    rw [hpq]
    let H : Submodule ℝ E := (Submodule.span ℝ {p})ᗮ
    have hH_ne : H ≠ ⊤ := by
      intro htop
      have hp_mem : p ∈ H := by rw [htop]; trivial
      have h0 := Submodule.mem_orthogonal_singleton_iff_inner_left.mp hp_mem
      rw [real_inner_self_eq_norm_sq, hp] at h0
      norm_num at h0
    have hH_vol : volume (H : Set E) = 0 := Measure.addHaar_submodule volume H hH_ne
    have hae : (fun x : E => sign0 (inner ℝ p x) * sign0 (inner ℝ (-p) x) * gaussDensity (2 * n) x) =ᵐ[volume]
        fun x => -gaussDensity (2 * n) x := by
      rw [EventuallyEq, ae_iff]
      have hsub : { x : E | ¬ (sign0 (inner ℝ p x) * sign0 (inner ℝ (-p) x) * gaussDensity (2 * n) x =
          -gaussDensity (2 * n) x) } ⊆ (H : Set E) := by
        intro x hx
        by_contra hxH
        apply hx
        have hne : inner ℝ p x ≠ 0 := fun h0 =>
          hxH (Submodule.mem_orthogonal_singleton_iff_inner_left.mpr (by rw [real_inner_comm]; exact h0))
        rw [inner_neg_left]
        dsimp [sign0]
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · rw [if_neg (not_le.mpr hlt), if_pos (by linarith)]
          ring
        · rw [if_pos hgt.le, if_neg (by linarith)]
          ring
      rw [← nonpos_iff_eq_zero]
      exact (measure_mono hsub).trans hH_vol.le
    have hint_eq : (∫ x : E, sign0 (inner ℝ p x) * sign0 (inner ℝ (-p) x) * gaussDensity (2 * n) x) =
        -∫ x : E, gaussDensity (2 * n) x := by
      rw [integral_congr_ae hae, integral_neg]
    rw [hint_eq]
    have hv_empty : Orthonormal ℝ ((∅ : Set (Fin (r + 2))).domRestrict (fun _ : Fin (r + 2) => (0 : E))) := by
      simp [Orthonormal]
    obtain ⟨b, _⟩ := hv_empty.exists_orthonormalBasis_extension_of_card_eq hfin
    have hred := (gauss_basis_reduce (hcard.trans hr) b (fun _ _ => 1)).2.1
    have hself : inner ℝ p (-p) = -1 := by
      rw [inner_neg_right, real_inner_self_eq_norm_sq, hp]
      norm_num
    rw [hr, hred, hself, Real.arcsin_neg, Real.arcsin_one]
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  -- Case |ρ| < 1
  have h1mρ2 : 0 < 1 - ρ ^ 2 := by
    have hlt1 : ρ < 1 := lt_of_le_of_ne hρ_bounds.2 hρ1
    have hgt1 : -1 < ρ := lt_of_le_of_ne hρ_bounds.1 (Ne.symm hρm1)
    nlinarith
  let s : ℝ := √(1 - ρ ^ 2)
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1mρ2
  let e0 : E := p
  let e1 : E := s⁻¹ • (q - ρ • p)
  have he01 : inner ℝ e0 e1 = 0 := by
    dsimp [e0, e1]
    erw [real_inner_smul_right, inner_sub_right, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hp]
    change s⁻¹ * (ρ - ρ * 1 ^ 2) = 0
    ring
  have he1_norm : ‖e1‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow]
    dsimp [e1]
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, inv_pow, norm_sub_sq_real,
      norm_smul, Real.norm_eq_abs, hp, hq]
    change (s ^ 2)⁻¹ * (1 ^ 2 - 2 * inner ℝ q (ρ • p) + (|ρ| * 1) ^ 2) = 1
    rw [real_inner_smul_right, real_inner_comm, mul_one, sq_abs, Real.sq_sqrt h1mρ2.le]
    change (1 - ρ ^ 2)⁻¹ * (1 ^ 2 - 2 * (ρ * ρ) + ρ ^ 2) = 1
    have hne : 1 - ρ ^ 2 ≠ 0 := h1mρ2.ne'
    field_simp
    ring
  let S : Set (Fin (r + 2)) := {0, 1}
  let v : Fin (r + 2) → E := fun i => if i = 0 then e0 else if i = 1 then e1 else 0
  have hv_ortho : Orthonormal ℝ (S.domRestrict v) := by
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi⟩
      simp only [Set.domRestrict_apply, v]
      rcases hi with rfl | rfl
      · simpa using hp
      · have h10 : (1 : Fin (r + 2)) ≠ 0 := by
          intro h
          have := congrArg Fin.val h
          simp at this
        rw [if_neg h10, if_pos rfl]
        exact he1_norm
    · rintro ⟨i, hi⟩ ⟨j, hj⟩ hij
      have hij' : i ≠ j := fun h => hij (Subtype.ext h)
      simp only [Set.domRestrict_apply, v]
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · exact absurd rfl hij'
      · have h10 : (1 : Fin (r + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [if_pos rfl, if_neg h10, if_pos rfl]
        exact he01
      · have h10 : (1 : Fin (r + 2)) ≠ 0 := by
          intro h; have := congrArg Fin.val h; simp at this
        rw [if_neg h10, if_pos rfl, if_pos rfl, real_inner_comm]
        exact he01
      · exact absurd rfl hij'
  obtain ⟨b, hb⟩ := hv_ortho.exists_orthonormalBasis_extension_of_card_eq hfin
  have hb0 : b 0 = p := by
    have := hb 0 (Set.mem_insert 0 _)
    simpa [v, e0] using this
  have hb1 : b 1 = e1 := by
    have hmem : (1 : Fin (r + 2)) ∈ S := Set.mem_insert_of_mem 0 rfl
    have h10 : (1 : Fin (r + 2)) ≠ 0 := by
      intro h; have := congrArg Fin.val h; simp at this
    have := hb 1 hmem
    simpa [v, h10] using this
  have hq_decomp : q = ρ • b 0 + s • b 1 := by
    rw [hb0, hb1]
    dsimp [e1]
    rw [smul_smul, mul_inv_cancel₀ hs_pos.ne', one_smul]
    abel
  have hinner_eq : ∀ x : E, inner ℝ q x = ρ * inner ℝ (b 0) x + s * inner ℝ (b 1) x := by
    intro x
    rw [hq_decomp, inner_add_left, inner_smul_left, inner_smul_left]
    simp
  have hintegrand : (fun x : E => sign0 (inner ℝ p x) * sign0 (inner ℝ q x) * gaussDensity (2 * n) x) =
      fun x => (sign0 (inner ℝ (b 0) x) * sign0 (ρ * inner ℝ (b 0) x + s * inner ℝ (b 1) x)) *
        gaussDensity (r + 2) x := by
    ext x
    rw [hb0, hinner_eq x, hb0, hr]
  rw [hintegrand, (gauss_basis_reduce (hcard.trans hr) b
    (fun u v => sign0 u * sign0 (ρ * u + s * v))).2.2]
  exact integral_2d_grothendieck ρ hρ_bounds

/-! ### Section 4: Proof of `OMA.solution` -/

private lemma elliptopeRelax_le_grothendieck {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    elliptopeRelax (blockSym A) ≤ krivineConst * bilinMax A := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hopt : bilinMax A = 0 := by
      obtain ⟨x, y, _, _, hxy⟩ := (bilinMax_properties A).2.1
      rw [← hxy]
      simp [dotProduct]
    have hrel : elliptopeRelax (blockSym A) = 0 := by
      obtain ⟨C, _, hC⟩ := elliptope_exists_max A
      rw [← hC]
      simp [Matrix.trace]
    rw [hopt, hrel, mul_zero]
  · obtain ⟨C, hC_ell, hC_eq⟩ := elliptope_exists_max A
    rw [← hC_eq, trace_mul_blockSym A hC_ell.1.isHermitian]
    obtain ⟨Ctilde, hCtilde_ell, hCtilde_off⟩ := krivine_matrix_exists hC_ell
    obtain ⟨F, hF⟩ := posSemidef_factor hCtilde_ell.1
    let ι := Fin n ⊕ Fin n
    let E := EuclideanSpace ℝ ι
    let w : ι → E := fun k => WithLp.toLp 2 (F k)
    have hw_inner : ∀ k l : ι, inner ℝ (w k) (w l) = Ctilde k l := by
      intro k l
      rw [EuclideanSpace.inner_eq_star_dotProduct, hF k l]
      simp only [w, star_trivial, dotProduct]
      refine Finset.sum_congr rfl fun a _ => mul_comm _ _
    have hw_norm : ∀ k : ι, ‖w k‖ = 1 := by
      intro k
      rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, ← real_inner_self_eq_norm_sq,
        hw_inner k k, hCtilde_ell.2 k]
    let c := krivineC
    have hc_pos := krivineC_props.1
    have hc_lt := krivineC_props.2.1
    have hterm_id : ∀ i j : Fin n,
        (2 * c / Real.pi) * C (Sum.inl i) (Sum.inr j) =
          ∫ x : E, (sign0 (inner ℝ (w (Sum.inl i)) x) *
            sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity (2 * n) x := by
      intro i j
      have hid := grothendieck_identity hn (w (Sum.inl i)) (w (Sum.inr j))
        (hw_norm (Sum.inl i)) (hw_norm (Sum.inr j))
      rw [hw_inner, hCtilde_off] at hid
      have hbd : |c * C (Sum.inl i) (Sum.inr j)| ≤ Real.pi / 2 := by
        rw [abs_mul, abs_of_pos hc_pos]
        calc
          c * |C (Sum.inl i) (Sum.inr j)| ≤ c * 1 :=
            mul_le_mul_of_nonneg_left (isElliptope_entry_abs_le_one hC_ell _ _) hc_pos.le
          _ = c := mul_one _
          _ ≤ Real.pi / 2 := hc_lt.le
      have harc : Real.arcsin (Real.sin (c * C (Sum.inl i) (Sum.inr j))) =
          c * C (Sum.inl i) (Sum.inr j) :=
        Real.arcsin_sin (abs_le.mp hbd).1 (abs_le.mp hbd).2
      rw [harc] at hid
      rw [hid]
      ring
    let D := 2 * n
    have hcard : Fintype.card ι = D := by simp [ι, D, two_mul]
    obtain ⟨r, hr⟩ : ∃ r : ℕ, D = r + 2 := ⟨D - 2, by omega⟩
    have hfin : Module.finrank ℝ E = Fintype.card (Fin (r + 2)) := by
      rw [finrank_euclideanSpace, Fintype.card_fin, hcard, hr]
    have hv_empty : Orthonormal ℝ ((∅ : Set (Fin (r + 2))).domRestrict (fun _ : Fin (r + 2) => (0 : E))) := by
      simp [Orthonormal]
    obtain ⟨b, _⟩ := hv_empty.exists_orthonormalBasis_extension_of_card_eq hfin
    have hg_props := gauss_basis_reduce (hcard.trans hr) b (fun _ _ => 1)
    have hg_int : Integrable (gaussDensity D (E := E)) volume := by rw [hr]; exact hg_props.1
    have hg_univ : ∫ x : E, gaussDensity D x = 1 := by rw [hr]; exact hg_props.2.1
    have hmeas_inner (v : E) : Measurable (fun x : E => sign0 (inner ℝ v x)) :=
      sign0_measurable.comp (continuous_inner.comp (continuous_const.prodMk continuous_id)).measurable
    have hint_ij (i j : Fin n) :
        Integrable (fun x : E => A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
          sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity D x) volume := by
      refine (hg_int.const_mul |A i j|).mono' ?_ (Eventually.of_forall fun x => ?_)
      · exact ((measurable_const.mul ((hmeas_inner _).mul (hmeas_inner _))).aestronglyMeasurable.mul
          hg_int.aestronglyMeasurable)
      · simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (gaussDensity_nonneg D x)]
        have hs1 : |sign0 (inner ℝ (w (Sum.inl i)) x)| = 1 := by
          dsimp [sign0]; split_ifs <;> norm_num
        have hs2 : |sign0 (inner ℝ (w (Sum.inr j)) x)| = 1 := by
          dsimp [sign0]; split_ifs <;> norm_num
        rw [hs1, hs2, mul_one, mul_one]
    have hsum_eq :
        (2 * c / Real.pi) * ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * A i j =
          ∫ x : E, (∑ i : Fin n, ∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
            sign0 (inner ℝ (w (Sum.inr j)) x))) * gaussDensity D x := by
      calc
        (2 * c / Real.pi) * ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * A i j
            = ∑ i : Fin n, ∑ j : Fin n, A i j * ((2 * c / Real.pi) * C (Sum.inl i) (Sum.inr j)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring
        _ = ∑ i : Fin n, ∑ j : Fin n, A i j *
              ∫ x : E, (sign0 (inner ℝ (w (Sum.inl i)) x) *
                sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity D x := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hterm_id i j]
        _ = ∑ i : Fin n, ∑ j : Fin n,
              ∫ x : E, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
                sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity D x := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [← integral_const_mul]
          congr 1
          ext x
          ring
        _ = ∑ i : Fin n, ∫ x : E, (∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
              sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity D x) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← integral_finsetSum _ fun j _ => hint_ij i j]
        _ = ∫ x : E, (∑ i : Fin n, ∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
              sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity D x) := by
          rw [← integral_finsetSum _ fun i _ =>
            integrable_finsetSum _ fun j _ => hint_ij i j]
        _ = ∫ x : E, (∑ i : Fin n, ∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
              sign0 (inner ℝ (w (Sum.inr j)) x))) * gaussDensity D x := by
          congr 1
          ext x
          simp_rw [Finset.sum_mul]
    have hpt : ∀ x : E,
        (∑ i : Fin n, ∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
          sign0 (inner ℝ (w (Sum.inr j)) x))) * gaussDensity D x ≤
          bilinMax A * gaussDensity D x := by
      intro x
      refine mul_le_mul_of_nonneg_right ?_ (gaussDensity_nonneg D x)
      let xvec : Fin n → ℝ := fun i => sign0 (inner ℝ (w (Sum.inl i)) x)
      let yvec : Fin n → ℝ := fun j => sign0 (inner ℝ (w (Sum.inr j)) x)
      have hle := (bilinMax_properties A).2.2 xvec yvec (sign0_isSignVec _) (sign0_isSignVec _)
      have heq : xvec ⬝ᵥ A.mulVec yvec =
          ∑ i : Fin n, ∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
            sign0 (inner ℝ (w (Sum.inr j)) x)) := by
        simp only [dotProduct, Matrix.mulVec, xvec, yvec, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      rwa [← heq]
    have hint_lhs : Integrable (fun x : E => (∑ i : Fin n, ∑ j : Fin n,
        A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
          sign0 (inner ℝ (w (Sum.inr j)) x))) * gaussDensity D x) volume := by
      have heq : (fun x : E => (∑ i : Fin n, ∑ j : Fin n,
          A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
            sign0 (inner ℝ (w (Sum.inr j)) x))) * gaussDensity D x) =
          fun x => ∑ i : Fin n, ∑ j : Fin n,
            A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
              sign0 (inner ℝ (w (Sum.inr j)) x)) * gaussDensity D x := by
        ext x
        simp_rw [Finset.sum_mul]
      rw [heq]
      exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hint_ij i j
    have hint_rhs : Integrable (fun x : E => bilinMax A * gaussDensity D x) volume :=
      hg_int.const_mul (bilinMax A)
    have hbound : (2 * c / Real.pi) * ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * A i j ≤
        bilinMax A := by
      rw [hsum_eq]
      calc
        (∫ x : E, (∑ i : Fin n, ∑ j : Fin n, A i j * (sign0 (inner ℝ (w (Sum.inl i)) x) *
            sign0 (inner ℝ (w (Sum.inr j)) x))) * gaussDensity D x)
            ≤ ∫ x : E, bilinMax A * gaussDensity D x := integral_mono hint_lhs hint_rhs hpt
        _ = bilinMax A * ∫ x : E, gaussDensity D x := integral_const_mul _ _
        _ = bilinMax A := by rw [hg_univ, mul_one]
    have hfactor : 0 < 2 * c / Real.pi := div_pos (by positivity) Real.pi_pos
    have hinv : (2 * c / Real.pi)⁻¹ = krivineConst := by
      unfold krivineConst
      dsimp [c, krivineC]
      field_simp
    calc
      ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * A i j
          = (2 * c / Real.pi)⁻¹ * ((2 * c / Real.pi) *
              ∑ i : Fin n, ∑ j : Fin n, C (Sum.inl i) (Sum.inr j) * A i j) := by
            rw [← mul_assoc, inv_mul_cancel₀ hfactor.ne', one_mul]
      _ ≤ (2 * c / Real.pi)⁻¹ * bilinMax A := mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hfactor.le)
      _ = krivineConst * bilinMax A := by rw [hinv]

end OMA.P_mo_412556

open OMA.S_mo_412556 OMA.P_mo_412556

theorem OMA.solution : type_of% @OMA.S_mo_412556.main := by
  refine ⟨krivineConst_pos, fun n A => ?_⟩
  have hbm := bilinMax_properties A
  refine ⟨hbm.1, hbm.2.1, elliptope_exists_max A, blockSym_isHermitian A,
    bilinMax_le_elliptopeRelax A, elliptopeRelax_le_grothendieck A, psd_shift_property A⟩
