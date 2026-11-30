import OMAStatements.S_mo_440182
import Mathlib

/-!
# mo-440182: convex reformulation of the minimum diagonal determinant problem

AI-assisted (Claude). Credit: @timlantin. Source: MathOverflow question 440182.

Proof sketch. Write `B` for the symmetric block matrix with `A` and its transpose off the
diagonal. Flipping the sign of the second half of a vector negates the quadratic form of `B`,
so `B + diag d` is positive semidefinite iff `|x B x| ≤ ∑ d i * x i ^ 2` for all `x`.

Convexity. The feasible set is closed, so midpoint closure suffices (a bisection argument).
For the midpoint, let `g = sqrt (d * d')` entrywise and suppose `B + diag g` has an eigenvector
`z` with eigenvalue `μ < 0`, so `B z = (μ - g) z`. Polarising the two-sided bound for `d` and
testing it on `x = ((μ - g) / d) z`, `y = z` gives `∑ ((μ - g)^2 / d) z^2 ≤ ∑ d z^2`, and
likewise for `d'`. As `(μ - g)^2 > g^2 = d d'` these two inequalities contradict each other.
(This is the eigenvector form of the Heinz/McIntosh inequality.)

Positivity. A positive semidefinite matrix has nonnegative 2 x 2 principal minors, so
`d (inl i) * d (inr j) ≥ (A i j)^2`; a nonzero entry in every row and column forces `d > 0`.

Zero row or column. Take `d` to be the absolute row sums and column sums of `A`; the sum is
positive semidefinite by diagonal dominance and a zero row or column gives a zero entry of `d`.
-/

namespace OMA.P440182

open OMA.S_mo_440182 Matrix

theorem block_isHermitian {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : (block A).IsHermitian := by
  unfold block Matrix.IsHermitian
  rw [Matrix.fromBlocks_conjTranspose]
  simp

theorem block_quad {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (x : Fin n ⊕ Fin n → ℝ) :
    x ⬝ᵥ block A *ᵥ x = 2 * ∑ i, ∑ j, x (Sum.inl i) * A i j * x (Sum.inr j) := by
  have h1 : x ⬝ᵥ block A *ᵥ x = (∑ i, ∑ j, x (Sum.inl i) * A i j * x (Sum.inr j)) +
      ∑ j, ∑ i, x (Sum.inl i) * A i j * x (Sum.inr j) := by
    simp only [dotProduct, mulVec, block, Fintype.sum_sum_type, fromBlocks_apply₁₁,
      fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul,
      Finset.sum_const_zero, zero_add, add_zero, transpose_apply, Finset.mul_sum]
    congr 1
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1, Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
  ring

theorem diag_quad {ι : Type*} [Fintype ι] [DecidableEq ι] (d x : ι → ℝ) :
    x ⬝ᵥ diagonal d *ᵥ x = ∑ i, d i * x i ^ 2 := by
  simp only [dotProduct, mulVec_diagonal]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem psd_iff {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (d : ι → ℝ) :
    (B + diagonal d).PosSemidef ↔ ∀ x : ι → ℝ, 0 ≤ x ⬝ᵥ B *ᵥ x + ∑ i, d i * x i ^ 2 := by
  have hH : (B + diagonal d).IsHermitian := hB.add (isHermitian_diagonal d)
  rw [posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨-, h⟩ x
    have := h x
    rwa [star_trivial, add_mulVec, dotProduct_add, diag_quad] at this
  · intro h
    refine ⟨hH, fun x => ?_⟩
    rw [star_trivial, add_mulVec, dotProduct_add, diag_quad]
    exact h x

/-- Flip the sign of the second half of a vector. -/
def flip {n : ℕ} (x : Fin n ⊕ Fin n → ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => x (Sum.inl i)) (fun i => -x (Sum.inr i))

theorem two_sided {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n ⊕ Fin n → ℝ)
    (h : (block A + diagonal d).PosSemidef) (x : Fin n ⊕ Fin n → ℝ) :
    |x ⬝ᵥ block A *ᵥ x| ≤ ∑ i, d i * x i ^ 2 := by
  rw [psd_iff _ (block_isHermitian A)] at h
  have h1 := h x
  have h2 := h (flip x)
  have e1 : flip x ⬝ᵥ block A *ᵥ flip x = -(x ⬝ᵥ block A *ᵥ x) := by
    rw [block_quad, block_quad]
    simp only [flip, Sum.elim_inl, Sum.elim_inr, mul_neg, Finset.sum_neg_distrib]
  have e2 : ∑ i, d i * flip x i ^ 2 = ∑ i, d i * x i ^ 2 := by
    simp only [Fintype.sum_sum_type, flip, Sum.elim_inl, Sum.elim_inr, neg_sq]
  rw [e1, e2] at h2
  rw [abs_le]
  constructor <;> linarith

theorem bilin_symm {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (x y : ι → ℝ) : x ⬝ᵥ B *ᵥ y = y ⬝ᵥ B *ᵥ x := by
  have hT : Bᵀ = B := by
    have := hB.eq
    rwa [conjTranspose_eq_transpose_of_trivial] at this
  rw [dotProduct_mulVec, ← mulVec_transpose, hT, dotProduct_comm]

theorem polar {ι : Type*} [Fintype ι] (B : Matrix ι ι ℝ) (hB : B.IsHermitian)
    (d : ι → ℝ) (h : ∀ x : ι → ℝ, |x ⬝ᵥ B *ᵥ x| ≤ ∑ i, d i * x i ^ 2) (x y : ι → ℝ) :
    2 * (x ⬝ᵥ B *ᵥ y) ≤ ∑ i, d i * x i ^ 2 + ∑ i, d i * y i ^ 2 := by
  have a := (abs_le.mp (h (x + y))).2
  have b := (abs_le.mp (h (x - y))).1
  have e1 : (x + y) ⬝ᵥ B *ᵥ (x + y) =
      x ⬝ᵥ B *ᵥ x + 2 * (x ⬝ᵥ B *ᵥ y) + y ⬝ᵥ B *ᵥ y := by
    rw [mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, bilin_symm B hB y x]
    ring
  have e2 : (x - y) ⬝ᵥ B *ᵥ (x - y) =
      x ⬝ᵥ B *ᵥ x - 2 * (x ⬝ᵥ B *ᵥ y) + y ⬝ᵥ B *ᵥ y := by
    rw [mulVec_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub, bilin_symm B hB y x]
    ring
  have e3 : ∑ i, d i * (x + y) i ^ 2 + ∑ i, d i * (x - y) i ^ 2 =
      2 * (∑ i, d i * x i ^ 2 + ∑ i, d i * y i ^ 2) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply, Pi.sub_apply]; ring
  rw [e1] at a
  rw [e2] at b
  linarith

theorem midpoint_core {ι : Type*} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℝ)
    (hB : B.IsHermitian) (d d' g : ι → ℝ) (hd : ∀ i, 0 < d i) (hd' : ∀ i, 0 < d' i)
    (hg : ∀ i, 0 < g i) (hgg : ∀ i, g i ^ 2 = d i * d' i)
    (h1 : ∀ x : ι → ℝ, |x ⬝ᵥ B *ᵥ x| ≤ ∑ i, d i * x i ^ 2)
    (h2 : ∀ x : ι → ℝ, |x ⬝ᵥ B *ᵥ x| ≤ ∑ i, d' i * x i ^ 2) :
    (B + diagonal g).PosSemidef := by
  have hH : (B + diagonal g).IsHermitian := hB.add (isHermitian_diagonal g)
  rw [hH.posSemidef_iff_eigenvalues_nonneg]
  intro j
  show 0 ≤ hH.eigenvalues j
  by_contra hneg
  push Not at hneg
  obtain ⟨μ, hμ⟩ : ∃ μ, μ = hH.eigenvalues j := ⟨_, rfl⟩
  obtain ⟨z, hzdef⟩ : ∃ z : ι → ℝ, z = ⇑(hH.eigenvectorBasis j) := ⟨_, rfl⟩
  have hz : (B + diagonal g) *ᵥ z = μ • z := by
    rw [hzdef, hμ]; exact hH.mulVec_eigenvectorBasis j
  rw [← hμ] at hneg
  have hz0 : ∃ i, z i ≠ 0 := by
    by_contra hall
    push Not at hall
    have hne := (hH.eigenvectorBasis).orthonormal.ne_zero j
    apply hne
    ext i
    have := hall i
    rw [hzdef] at this
    simpa using this
  have hBz : ∀ i, (B *ᵥ z) i = (μ - g i) * z i := by
    intro i
    have := congrFun hz i
    simp only [add_mulVec, mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
    linarith
  -- the key estimate, for a generic positive weight
  have key : ∀ e : ι → ℝ, (∀ i, 0 < e i) → (∀ x : ι → ℝ, |x ⬝ᵥ B *ᵥ x| ≤ ∑ i, e i * x i ^ 2) →
      ∑ i, (μ - g i) ^ 2 / e i * z i ^ 2 ≤ ∑ i, e i * z i ^ 2 := by
    intro e he hh
    have p := polar B hB e hh (fun i => (μ - g i) / e i * z i) z
    have q1 : (fun i => (μ - g i) / e i * z i) ⬝ᵥ B *ᵥ z =
        ∑ i, (μ - g i) ^ 2 / e i * z i ^ 2 := by
      simp only [dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hBz i]
      ring
    have q2 : ∑ i, e i * ((μ - g i) / e i * z i) ^ 2 =
        ∑ i, (μ - g i) ^ 2 / e i * z i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      have := (he i).ne'
      field_simp
    rw [q1, q2] at p
    linarith
  have k1 := key d hd h1
  have k2 := key d' hd' h2
  have hbig : ∀ i, d i * d' i < (μ - g i) ^ 2 := by
    intro i
    rw [← hgg i]
    nlinarith [hg i]
  have hpos : 0 < ∑ i, (((μ - g i) ^ 2 / d i - d' i) + ((μ - g i) ^ 2 / d' i - d i)) * z i ^ 2 := by
    have hc : ∀ i, 0 < ((μ - g i) ^ 2 / d i - d' i) + ((μ - g i) ^ 2 / d' i - d i) := by
      intro i
      have a1 : d' i < (μ - g i) ^ 2 / d i := by
        rw [lt_div_iff₀ (hd i)]; linarith [hbig i, mul_comm (d i) (d' i)]
      have a2 : d i < (μ - g i) ^ 2 / d' i := by
        rw [lt_div_iff₀ (hd' i)]; exact hbig i
      linarith
    obtain ⟨i0, hi0⟩ := hz0
    exact Finset.sum_pos' (fun i _ => mul_nonneg (hc i).le (sq_nonneg _))
      ⟨i0, Finset.mem_univ _, mul_pos (hc i0) (by positivity)⟩
  have heq : ∑ i, (((μ - g i) ^ 2 / d i - d' i) + ((μ - g i) ^ 2 / d' i - d i)) * z i ^ 2 =
      (∑ i, (μ - g i) ^ 2 / d i * z i ^ 2 - ∑ i, d i * z i ^ 2) +
      (∑ i, (μ - g i) ^ 2 / d' i * z i ^ 2 - ∑ i, d' i * z i ^ 2) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [heq] at hpos
  linarith

/-- A closed set closed under midpoints is convex. -/
theorem convex_of_closed_midpoint {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] (S : Set E) (hc : IsClosed S)
    (hm : ∀ x ∈ S, ∀ y ∈ S, (1 / 2 : ℝ) • x + (1 / 2 : ℝ) • y ∈ S) : Convex ℝ S := by
  have key : ∀ x ∈ S, ∀ y ∈ S, ∀ t ∈ Set.Icc (0 : ℝ) 1, (1 - t) • x + t • y ∈ S := by
    intro x hx y hy t ht
    by_contra hnot
    have hf : Continuous fun s : ℝ => (1 - s) • x + s • y := by fun_prop
    set T : Set ℝ := Set.Icc (0 : ℝ) 1 ∩ (fun s : ℝ => (1 - s) • x + s • y) ⁻¹' S with hT
    have hTc : IsClosed T := isClosed_Icc.inter (hc.preimage hf)
    have h0 : (0 : ℝ) ∈ T := ⟨⟨le_refl _, zero_le_one⟩, by simpa using hx⟩
    have h1 : (1 : ℝ) ∈ T := ⟨⟨zero_le_one, le_refl _⟩, by simpa using hy⟩
    have hLc : IsClosed (T ∩ Set.Iic t) := hTc.inter isClosed_Iic
    have hUc : IsClosed (T ∩ Set.Ici t) := hTc.inter isClosed_Ici
    have hLne : (T ∩ Set.Iic t).Nonempty := ⟨0, h0, ht.1⟩
    have hUne : (T ∩ Set.Ici t).Nonempty := ⟨1, h1, ht.2⟩
    have hLb : BddAbove (T ∩ Set.Iic t) := ⟨t, fun s hs => hs.2⟩
    have hUb : BddBelow (T ∩ Set.Ici t) := ⟨t, fun s hs => hs.2⟩
    have hlo := hLc.csSup_mem hLne hLb
    have hhi := hUc.csInf_mem hUne hUb
    set lo := sSup (T ∩ Set.Iic t) with hlodef
    set hi := sInf (T ∩ Set.Ici t) with hhidef
    have hlot : lo < t := by
      rcases lt_or_eq_of_le (show lo ≤ t from hlo.2) with h | h
      · exact h
      · exact absurd (h ▸ hlo.1.2) hnot
    have hthi : t < hi := by
      rcases lt_or_eq_of_le (show t ≤ hi from hhi.2) with h | h
      · exact h
      · exact absurd (h.symm ▸ hhi.1.2) hnot
    have hmid : (lo + hi) / 2 ∈ T := by
      refine ⟨⟨by linarith [hlo.1.1.1, hhi.1.1.1], by linarith [hlo.1.1.2, hhi.1.1.2]⟩, ?_⟩
      have := hm _ hlo.1.2 _ hhi.1.2
      show (1 - (lo + hi) / 2) • x + ((lo + hi) / 2) • y ∈ S
      convert this using 1
      module
    rcases le_total ((lo + hi) / 2) t with h | h
    · have := le_csSup hLb (show (lo + hi) / 2 ∈ T ∩ Set.Iic t from ⟨hmid, h⟩)
      rw [← hlodef] at this
      linarith
    · have := csInf_le hUb (show (lo + hi) / 2 ∈ T ∩ Set.Ici t from ⟨hmid, h⟩)
      rw [← hhidef] at this
      linarith
  intro x hx y hy a b ha hb hab
  have := key x hx y hy b ⟨hb, by linarith⟩
  have e : 1 - b = a := by linarith
  rwa [e] at this

theorem logFeasible_closed {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : IsClosed (logFeasible A) := by
  have : logFeasible A = ⋂ x : Fin n ⊕ Fin n → ℝ,
      {u : Fin n ⊕ Fin n → ℝ | 0 ≤ x ⬝ᵥ block A *ᵥ x + ∑ i, Real.exp (u i) * x i ^ 2} := by
    ext u
    simp only [logFeasible, Set.mem_ofPred_eq, Set.mem_iInter]
    exact psd_iff _ (block_isHermitian A) _
  rw [this]
  refine isClosed_iInter fun x => isClosed_le continuous_const ?_
  fun_prop

theorem logFeasible_convex {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Convex ℝ (logFeasible A) := by
  refine convex_of_closed_midpoint _ (logFeasible_closed A) ?_
  intro u hu v hv
  show (block A + diagonal fun i => Real.exp (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) i)).PosSemidef
  refine midpoint_core (block A) (block_isHermitian A) (fun i => Real.exp (u i))
    (fun i => Real.exp (v i)) _ (fun i => Real.exp_pos _) (fun i => Real.exp_pos _)
    (fun i => Real.exp_pos _) ?_ (two_sided A _ hu) (two_sided A _ hv)
  intro i
  show Real.exp (((1 / 2 : ℝ) • u + (1 / 2 : ℝ) • v) i) ^ 2 = Real.exp (u i) * Real.exp (v i)
  rw [sq, ← Real.exp_add, ← Real.exp_add]
  congr 1
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem minor_two {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) (hM : M.PosSemidef)
    (p q : ι) : M p q * M q p ≤ M p p * M q q := by
  have h := (hM.submatrix ![p, q]).det_nonneg
  rw [det_fin_two] at h
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h
  linarith

theorem pos_of_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n ⊕ Fin n → ℝ)
    (hr : ∀ i : Fin n, ∃ j, A i j ≠ 0) (hcol : ∀ j : Fin n, ∃ i, A i j ≠ 0)
    (h : (block A + diagonal d).PosSemidef) : ∀ p, 0 < d p := by
  have hnn : ∀ p, 0 ≤ d p := by
    intro p
    have := h.diag_nonneg (i := p)
    rcases p with i | j <;> simpa [block] using this
  have hprod : ∀ i j, A i j ≠ 0 → 0 < d (Sum.inl i) * d (Sum.inr j) := by
    intro i j hij
    have := minor_two _ h (Sum.inl i) (Sum.inr j)
    simp [block] at this
    have hsq : 0 < A i j * A i j := mul_self_pos.mpr hij
    linarith
  rintro (i | j)
  · obtain ⟨j, hij⟩ := hr i
    have := hprod i j hij
    rcases (hnn (Sum.inl i)).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at this; exact absurd this (lt_irrefl _)
  · obtain ⟨i, hij⟩ := hcol j
    have := hprod i j hij
    rcases (hnn (Sum.inr j)).lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at this; exact absurd this (lt_irrefl _)

/-- Absolute row sums and column sums. -/
noncomputable def dom {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Fin n ⊕ Fin n → ℝ :=
  Sum.elim (fun i => ∑ j, |A i j|) (fun j => ∑ i, |A i j|)

theorem dom_psd {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    (block A + diagonal (dom A)).PosSemidef := by
  rw [psd_iff _ (block_isHermitian A)]
  intro x
  rw [block_quad]
  have e : 2 * ∑ i, ∑ j, x (Sum.inl i) * A i j * x (Sum.inr j) + ∑ p, dom A p * x p ^ 2 =
      ∑ i, ∑ j, (2 * (x (Sum.inl i) * A i j * x (Sum.inr j)) + |A i j| * x (Sum.inl i) ^ 2 +
        |A i j| * x (Sum.inr j) ^ 2) := by
    have e1 : ∑ i, (∑ j, |A i j|) * x (Sum.inl i) ^ 2 =
        ∑ i, ∑ j, |A i j| * x (Sum.inl i) ^ 2 :=
      Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    have e2 : ∑ j, (∑ i, |A i j|) * x (Sum.inr j) ^ 2 =
        ∑ i, ∑ j, |A i j| * x (Sum.inr j) ^ 2 := by
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_mul _ _ _
    simp only [Fintype.sum_sum_type, dom, Sum.elim_inl, Sum.elim_inr]
    rw [e1, e2, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [e]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  rcases abs_cases (A i j) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h]
  · nlinarith [mul_nonneg (show 0 ≤ A i j by assumption)
      (sq_nonneg (x (Sum.inl i) + x (Sum.inr j)))]
  · nlinarith [mul_nonneg (show 0 ≤ -A i j by linarith)
      (sq_nonneg (x (Sum.inl i) - x (Sum.inr j)))]

end OMA.P440182

open OMA.S_mo_440182 OMA.P440182 Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_440182.main := by
  intro n A
  refine ⟨logFeasible_convex A, fun u => (Real.exp_sum _ _).symm, ?_, ?_⟩
  · intro d hr hcol h
    have hpos := pos_of_psd A d hr hcol h
    refine ⟨fun i => Real.log (d i), ?_, fun i => Real.exp_log (hpos i)⟩
    show (block A + diagonal fun i => Real.exp (Real.log (d i))).PosSemidef
    have e : (fun i => Real.exp (Real.log (d i))) = d := funext fun i => Real.exp_log (hpos i)
    rw [e]
    exact h
  · intro hz
    refine ⟨dom A, dom_psd A, ?_⟩
    rcases hz with ⟨i, hi⟩ | ⟨j, hj⟩
    · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inl i)) ?_
      show ∑ j, |A i j| = 0
      exact Finset.sum_eq_zero fun j _ => by rw [hi j, abs_zero]
    · refine Finset.prod_eq_zero (Finset.mem_univ (Sum.inr j)) ?_
      show ∑ i, |A i j| = 0
      exact Finset.sum_eq_zero fun i _ => by rw [hj i, abs_zero]
