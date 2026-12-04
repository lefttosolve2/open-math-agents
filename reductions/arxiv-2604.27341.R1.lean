import OMAStatements.S_arxiv_2604_27341

open scoped BigOperators

namespace OMA.R_arxiv_2604_27341_R1

open OMA.S_arxiv_2604_27341

/-! ## Hypotheses: Grevlex Initial-Ideal Bounds for `q ≥ 3` (Derksen-Pevzner, Sections 5-6) -/

/-- Section 5 initial-ideal lower bound of Derksen and Pevzner (arXiv:2604.27341) for `q ≥ 3`:
every monomial `d` with no gap of `p - 1` consecutive zero variables in the paper ordering
`e₁, ..., e_{qp - 1}` occurs as the grevlex leading monomial of an element of the maximal-minor
ideal `J = I_{2q - 1}(coefficientMatrix K p q)`. -/
def H1 : Prop :=
  ∀ (K : Type) [Field K], ∀ (p q : ℕ), 3 ≤ p → 3 ≤ q →
    let idx : Fin p × Fin q → ℕ := fun v =>
      (q - 1 - v.2.val) * p + (if v.1.val = 0 then p - 1 else v.1.val - 1)
    let ltGrev : (Fin p × Fin q →₀ ℕ) → (Fin p × Fin q →₀ ℕ) → Prop := fun a b =>
      a.sum (fun _ n => n) < b.sum (fun _ n => n) ∨
        (a.sum (fun _ n => n) = b.sum (fun _ n => n) ∧
          ∃ v, b v < a v ∧ ∀ w, idx v < idx w → a w = b w)
    let noGap : (Fin p × Fin q →₀ ℕ) → Prop := fun d =>
      ∀ s ≤ (q - 1) * p, ∃ v : Fin p × Fin q,
        s ≤ idx v ∧ idx v ≤ s + (p - 2) ∧ d v ≠ 0
    let J : Ideal (CoeffRing K p q) :=
      Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
        g = ((coefficientMatrix K p q).submatrix id c).det}
    ∀ d : Fin p × Fin q →₀ ℕ, noGap d →
      ∃ f ∈ J, d ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d → ltGrev e d

/-- Open Gröbner initial-ideal upper bound of Derksen and Pevzner (arXiv:2604.27341, Section 5)
for `q ≥ 3`: the grevlex leading monomial of every nonzero element of the maximal-minor ideal
`J = I_{2q - 1}(coefficientMatrix K p q)` belongs to the squarefree no-large-gap monomial ideal. -/
def H2 : Prop :=
  ∀ (K : Type) [Field K], ∀ (p q : ℕ), 3 ≤ p → 3 ≤ q →
    let idx : Fin p × Fin q → ℕ := fun v =>
      (q - 1 - v.2.val) * p + (if v.1.val = 0 then p - 1 else v.1.val - 1)
    let ltGrev : (Fin p × Fin q →₀ ℕ) → (Fin p × Fin q →₀ ℕ) → Prop := fun a b =>
      a.sum (fun _ n => n) < b.sum (fun _ n => n) ∨
        (a.sum (fun _ n => n) = b.sum (fun _ n => n) ∧
          ∃ v, b v < a v ∧ ∀ w, idx v < idx w → a w = b w)
    let noGap : (Fin p × Fin q →₀ ℕ) → Prop := fun d =>
      ∀ s ≤ (q - 1) * p, ∃ v : Fin p × Fin q,
        s ≤ idx v ∧ idx v ≤ s + (p - 2) ∧ d v ≠ 0
    let J : Ideal (CoeffRing K p q) :=
      Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
        g = ((coefficientMatrix K p q).submatrix id c).det}
    ∀ f ∈ J, f ≠ 0 →
      ∃ d ∈ f.support, (∀ e ∈ f.support, e ≠ d → ltGrev e d) ∧ noGap d

/-! ## Section 1: Unconditional Containment `RHS ≤ LHS` for All `K, p ≥ 1, q ≥ 1` -/

/-- Every column `col` of `coefficientMatrix K p q` represents the exact polynomial
`X ^ col.2.val * genericPolynomial K p q col.1` in the degree `< 2 * q - 1` monomial basis. -/
lemma column_poly_eq_sum_coeff (K : Type) [Field K] {p q : ℕ} (hq : 1 ≤ q)
    (col : Columns p q) :
    Polynomial.X ^ col.2.val * genericPolynomial K p q col.1 =
      ∑ j : Fin (2 * q - 1),
        Polynomial.C (coefficientMatrix K p q j col) * Polynomial.X ^ j.val := by
  rcases col with ⟨i, r⟩
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < 2 * q - 1
  · let j₀ : Fin (2 * q - 1) := ⟨n, hn⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀, coefficientMatrix]
    · intro j _ hj
      have hne : n ≠ j.val := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ j₀))
  · rw [Finset.sum_eq_zero]
    · unfold genericPolynomial
      obtain ⟨rv, hrv⟩ : ∃ rv : ℕ, r.val = rv := ⟨r.val, rfl⟩
      have hd_bound : rv < if i.val = 0 then q - 1 else q := hrv ▸ r.isLt
      rw [hrv, mul_add, Polynomial.coeff_add, Finset.mul_sum, Polynomial.finsetSum_coeff]
      have h1 : ((Polynomial.X : Polynomial (CoeffRing K p q)) ^ rv *
          (if i.val = 0 then Polynomial.X ^ q else 0)).coeff n = 0 := by
        by_cases hi0 : i.val = 0
        · rw [if_pos hi0] at hd_bound ⊢
          rw [← pow_add, Polynomial.coeff_X_pow, if_neg]
          omega
        · rw [if_neg hi0, mul_zero, Polynomial.coeff_zero]
      have h2 : (∑ x : Fin q, ((Polynomial.X : Polynomial (CoeffRing K p q)) ^ rv *
          Polynomial.monomial x.val (MvPolynomial.X (i, x) : CoeffRing K p q)).coeff n) = 0 := by
        refine Finset.sum_eq_zero ?_
        intro x _
        have hd_lt_q : rv < q := by
          by_cases hi0 : i.val = 0
          · rw [if_pos hi0] at hd_bound; omega
          · rwa [if_neg hi0] at hd_bound
        have hx : x.val < q := x.isLt
        rw [← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_pow, one_mul, one_pow,
          Polynomial.monomial_mul_monomial, one_mul, Polynomial.coeff_monomial, if_neg]
        omega
      rw [h1, h2, add_zero]
    · intro j _
      have hlt : j.val < 2 * q - 1 := j.isLt
      have hne : n ≠ j.val := by omega
      simp [hne]

/-- Cramer-adjugate theorem: every `(2q - 1) × (2q - 1)` maximal minor of `coefficientMatrix K p q`
belongs to the elimination ideal `Ideal.comap C (Ideal.span (Set.range (genericPolynomial K p q)))`. -/
theorem minor_mem_elimIdeal (K : Type) [Field K] {p q : ℕ} (hq : 1 ≤ q)
    (c : Fin (2 * q - 1) ↪ Columns p q) :
    ((coefficientMatrix K p q).submatrix id c).det ∈
      Ideal.comap (Polynomial.C : CoeffRing K p q →+* Polynomial (CoeffRing K p q))
        (Ideal.span (Set.range (genericPolynomial K p q))) := by
  classical
  rw [Ideal.mem_comap]
  obtain ⟨B, hB⟩ : ∃ B : Matrix (Fin (2 * q - 1)) (Fin (2 * q - 1)) (CoeffRing K p q),
      B = (coefficientMatrix K p q).submatrix id c := ⟨_, rfl⟩
  rw [← hB]
  obtain ⟨BC, hBC⟩ :
      ∃ BC : Matrix (Fin (2 * q - 1)) (Fin (2 * q - 1)) (Polynomial (CoeffRing K p q)),
        BC = B.map Polynomial.C := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ :
      ∃ A : Matrix (Fin (2 * q - 1)) (Fin (2 * q - 1)) (Polynomial (CoeffRing K p q)),
        BC * A = BC.det • 1 := ⟨BC.adjugate, Matrix.mul_adjugate BC⟩
  have hdet : BC.det = Polynomial.C B.det := by
    rw [hBC]
    exact (RingHom.map_det (Polynomial.C : CoeffRing K p q →+* Polynomial (CoeffRing K p q)) B).symm
  let i₀ : Fin (2 * q - 1) := ⟨0, by omega⟩
  have hrow :
      (∑ j : Fin (2 * q - 1), Polynomial.X ^ j.val * (BC * A) j i₀) =
        Polynomial.C B.det := by
    rw [hA]
    rw [Finset.sum_eq_single i₀]
    · simp [i₀, hdet]
    · intro j _ hj
      simp [hj]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ i₀))
  have hlhs :
      (∑ j : Fin (2 * q - 1), Polynomial.X ^ j.val * (BC * A) j i₀) =
        ∑ s : Fin (2 * q - 1),
          (Polynomial.X ^ (c s).2.val * genericPolynomial K p q (c s).1) *
            A s i₀ := by
    simp_rw [Matrix.mul_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro s _
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, column_poly_eq_sum_coeff K hq (c s)]
    refine congrArg (· * A s i₀) ?_
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [hBC, hB]
    dsimp only [Matrix.map_apply, Matrix.submatrix_apply, id_eq]
    rw [mul_comm]
  rw [← hrow, hlhs]
  refine Ideal.sum_mem _ ?_
  intro s _
  exact Ideal.mul_mem_right _ _
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨(c s).1, rfl⟩))

/-- Unconditional Pillar 1: the maximal-minor ideal is always contained in the elimination ideal
for all fields `K` and all `p, q` with `1 ≤ q`. -/
theorem minorIdeal_le_elimIdeal (K : Type) [Field K] (p q : ℕ) (hq : 1 ≤ q) :
    Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
      g = ((coefficientMatrix K p q).submatrix id c).det} ≤
    Ideal.comap (Polynomial.C : CoeffRing K p q →+* Polynomial (CoeffRing K p q))
      (Ideal.span (Set.range (genericPolynomial K p q))) := by
  rw [Ideal.span_le]
  rintro g ⟨c, rfl⟩
  exact minor_mem_elimIdeal K hq c

/-! ## Section 2: Unconditional Proof of Conjecture 4.2 for `q = 1` -/

/-- Unconditional Pillar 2: Conjecture 4.2 holds unconditionally for `q = 1` over every field `K`
and every `p ≥ 3`. -/
theorem main_q_eq_one (K : Type) [Field K] (p : ℕ) (hp : 3 ≤ p) :
    Ideal.comap (Polynomial.C : CoeffRing K p 1 →+* Polynomial (CoeffRing K p 1))
      (Ideal.span (Set.range (genericPolynomial K p 1))) =
    Ideal.span {g | ∃ c : Fin (2 * 1 - 1) ↪ Columns p 1,
      g = ((coefficientMatrix K p 1).submatrix id c).det} := by
  classical
  apply le_antisymm
  · intro g hg
    rw [Ideal.mem_comap, Submodule.mem_span_range_iff_exists_fun] at hg
    obtain ⟨h, hh⟩ := hg
    let i₀ : Fin p := ⟨0, by omega⟩
    let j₀ : Fin 1 := ⟨0, by omega⟩
    let x₀ : CoeffRing K p 1 := MvPolynomial.X (i₀, j₀)
    have hev := congrArg (Polynomial.eval (-x₀)) hh
    rw [Polynomial.eval_C, Polynomial.eval_finsetSum] at hev
    rw [← hev]
    refine Ideal.sum_mem _ ?_
    intro i _
    rw [smul_eq_mul, Polynomial.eval_mul]
    by_cases hi0 : i.val = 0
    · have hi_eq : i = i₀ := Fin.ext hi0
      have hf0 : Polynomial.eval (-x₀) (genericPolynomial K p 1 i) = 0 := by
        rw [hi_eq]
        unfold genericPolynomial
        simp [i₀, j₀, x₀]
      rw [hf0, mul_zero]
      exact Ideal.zero_mem _
    · have hfi : Polynomial.eval (-x₀) (genericPolynomial K p 1 i) =
          MvPolynomial.X (i, j₀) := by
        unfold genericPolynomial
        simp [hi0, j₀]
      rw [hfi]
      refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
      let col : Columns p 1 := ⟨i, ⟨0, by simp [hi0]⟩⟩
      let c : Fin (2 * 1 - 1) ↪ Columns p 1 :=
        ⟨fun _ => col, fun a b _ => Fin.ext (by omega)⟩
      refine ⟨c, ?_⟩
      have hdet : ((coefficientMatrix K p 1).submatrix id c).det =
          coefficientMatrix K p 1 ⟨0, by omega⟩ col :=
        Matrix.det_fin_one _
      rw [hdet]
      unfold coefficientMatrix genericPolynomial
      simp [col, hi0, j₀]
  · exact minorIdeal_le_elimIdeal K p 1 (by omega)

/-! ## Section 3: Koszul Syzygies on `MvPolynomial` & Unconditional Proof of `q = 2` -/

private noncomputable def killVar {K σ : Type*} [Field K] [DecidableEq σ] (v : σ) :
    MvPolynomial σ K →+* MvPolynomial σ K :=
  MvPolynomial.eval₂Hom MvPolynomial.C (fun w => if w = v then 0 else MvPolynomial.X w)

private noncomputable def divVar {K σ : Type*} [Field K] [DecidableEq σ] (v : σ)
    (f : MvPolynomial σ K) : MvPolynomial σ K :=
  ∑ d ∈ f.support,
    if d v = 0 then 0 else MvPolynomial.monomial (d - Finsupp.single v 1) (f.coeff d)

lemma killVar_X_self {K σ : Type*} [Field K] [DecidableEq σ] (v : σ) :
    killVar v (MvPolynomial.X v : MvPolynomial σ K) = 0 := by
  simp [killVar]

lemma killVar_X_ne {K σ : Type*} [Field K] [DecidableEq σ] {v w : σ} (h : w ≠ v) :
    killVar v (MvPolynomial.X w : MvPolynomial σ K) = MvPolynomial.X w := by
  simp [killVar, h]

lemma eq_killVar_add_divVar_mul_X {K σ : Type*} [Field K] [DecidableEq σ] (v : σ)
    (f : MvPolynomial σ K) :
    f = killVar v f + divVar v f * MvPolynomial.X v := by
  have hf := MvPolynomial.as_sum f
  conv_lhs => rw [hf]
  conv_rhs => arg 1; rw [hf]
  unfold divVar
  rw [map_sum, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro d _
  by_cases hdv : d v = 0
  · rw [if_pos hdv, zero_mul, add_zero]
    unfold killVar
    rw [MvPolynomial.eval₂Hom_monomial]
    have hprod : (d.prod fun w n => (if w = v then (0 : MvPolynomial σ K) else MvPolynomial.X w) ^ n) =
        d.prod (fun w n => (MvPolynomial.X w : MvPolynomial σ K) ^ n) := by
      refine Finsupp.prod_congr ?_
      intro w hw
      have hwv : w ≠ v := by
        intro heq
        subst heq
        exact Finsupp.mem_support_iff.mp hw hdv
      simp [hwv]
    rw [hprod, ← MvPolynomial.monomial_eq]
  · rw [if_neg hdv]
    have hkill : killVar v (MvPolynomial.monomial d (f.coeff d)) = 0 := by
      unfold killVar
      rw [MvPolynomial.eval₂Hom_monomial]
      have hv_mem : v ∈ d.support := Finsupp.mem_support_iff.mpr hdv
      have hprod_zero :
          (d.prod fun w n => (if w = v then (0 : MvPolynomial σ K) else MvPolynomial.X w) ^ n) = 0 := by
        unfold Finsupp.prod
        refine Finset.prod_eq_zero hv_mem ?_
        dsimp only
        rw [if_pos rfl, zero_pow hdv]
      rw [hprod_zero, mul_zero]
    rw [hkill, zero_add, MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    have hd_eq : d - Finsupp.single v 1 + Finsupp.single v 1 = d := by
      ext w
      simp only [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
      by_cases hwv : v = w
      · subst hwv
        simp only [↓reduceIte]
        omega
      · simp [hwv]
    rw [hd_eq]

/-- Exactness of the first Koszul differential for any `m` distinct variables in `MvPolynomial σ K`
(valid in arbitrary characteristic, including characteristic `2`, with explicit zero diagonal). -/
theorem koszul_syzygy_vars {K σ : Type*} [Field K] [DecidableEq σ] :
    ∀ (m : ℕ) (v : Fin m ↪ σ) (c : Fin m → MvPolynomial σ K),
      (∑ k : Fin m, c k * MvPolynomial.X (v k)) = 0 →
      ∃ s : Fin m → Fin m → MvPolynomial σ K,
        (∀ k, s k k = 0) ∧
        (∀ k l, s k l = -s l k) ∧
        (∀ k, c k = ∑ l : Fin m, s k l * MvPolynomial.X (v l)) := by
  intro m
  induction m with
  | zero =>
    intro v c _
    exact ⟨fun k => Fin.elim0 k, fun k => Fin.elim0 k,
      fun k => Fin.elim0 k, fun k => Fin.elim0 k⟩
  | succ m ih =>
    intro v c hsum
    let vLast : σ := v (Fin.last m)
    let vInit : Fin m ↪ σ :=
      ⟨fun k => v k.castSucc, fun a b h => Fin.castSucc_injective m (v.injective h)⟩
    have hvInit_apply : ∀ k : Fin m, vInit k = v k.castSucc := fun _ => rfl
    have hv_ne : ∀ k : Fin m, v (k.castSucc) ≠ vLast := by
      intro k h
      exact Fin.castSucc_ne_last k (v.injective h)
    have hkill_sum : (∑ k : Fin m, killVar vLast (c k.castSucc) * MvPolynomial.X (vInit k)) = 0 := by
      have h1 := congrArg (killVar vLast) hsum
      rw [Fin.sum_univ_castSucc, map_add, map_sum, map_zero, map_mul,
        killVar_X_self, mul_zero, add_zero] at h1
      rw [← h1]
      refine Finset.sum_congr rfl ?_
      intro k _
      rw [map_mul, killVar_X_ne (hv_ne k), hvInit_apply]
    obtain ⟨s', hs'_diag, hs'_skew, hs'_eq⟩ := ih vInit (fun k => killVar vLast (c k.castSucc)) hkill_sum
    have hdecomp :
        ((∑ k : Fin m, divVar vLast (c k.castSucc) * MvPolynomial.X (vInit k)) +
          c (Fin.last m)) * MvPolynomial.X vLast = 0 := by
      have h2 := hsum
      rw [Fin.sum_univ_castSucc] at h2
      have hsplit : (∑ k : Fin m, c k.castSucc * MvPolynomial.X (v k.castSucc)) =
          (∑ k : Fin m, killVar vLast (c k.castSucc) * MvPolynomial.X (vInit k)) +
          (∑ k : Fin m, divVar vLast (c k.castSucc) * MvPolynomial.X (vInit k)) *
            MvPolynomial.X vLast := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro k _
        conv_lhs => rw [eq_killVar_add_divVar_mul_X vLast (c k.castSucc)]
        rw [hvInit_apply]
        ring
      rw [hsplit, hkill_sum, zero_add] at h2
      simpa [add_mul] using h2
    have hX_ne : (MvPolynomial.X vLast : MvPolynomial σ K) ≠ 0 := MvPolynomial.X_ne_zero vLast
    have hlast_eq : c (Fin.last m) =
        -∑ k : Fin m, divVar vLast (c k.castSucc) * MvPolynomial.X (vInit k) := by
      have h0 := (mul_eq_zero.mp hdecomp).resolve_right hX_ne
      exact eq_neg_of_add_eq_zero_right h0
    let s : Fin (m + 1) → Fin (m + 1) → MvPolynomial σ K :=
      Fin.lastCases
        (Fin.lastCases 0 (fun l => -divVar vLast (c l.castSucc)))
        (fun k => Fin.lastCases (divVar vLast (c k.castSucc)) (fun l => s' k l))
    refine ⟨s, ?_, ?_, ?_⟩
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · simp [s]
      · intro k₀
        simp [s, hs'_diag k₀]
    · intro k l
      refine Fin.lastCases ?_ ?_ k <;> refine Fin.lastCases ?_ ?_ l
      · simp [s]
      · intro l₀; simp [s]
      · intro k₀; simp [s]
      · intro l₀ k₀; simp [s, hs'_skew k₀ l₀]
    · intro k
      refine Fin.lastCases ?_ ?_ k
      · rw [Fin.sum_univ_castSucc, hlast_eq]
        simp only [s, Fin.lastCases_last, Fin.lastCases_castSucc, zero_mul, add_zero,
          neg_mul, Finset.sum_neg_distrib, hvInit_apply]
      · intro k₀
        rw [Fin.sum_univ_castSucc]
        simp only [s, Fin.lastCases_castSucc, Fin.lastCases_last]
        change c k₀.castSucc =
          (∑ l : Fin m, s' k₀ l * MvPolynomial.X (v l.castSucc)) +
            divVar vLast (c k₀.castSucc) * MvPolynomial.X vLast
        have hs'_k : killVar vLast (c k₀.castSucc) =
            ∑ l : Fin m, s' k₀ l * MvPolynomial.X (v l.castSucc) := by
          simpa [hvInit_apply] using hs'_eq k₀
        rw [← hs'_k]
        exact eq_killVar_add_divVar_mul_X vLast (c k₀.castSucc)

/-- Skew-symmetric bilinear contraction over `Fin m` expresses as pairs `(k, l)` with `k < l`,
valid in arbitrary characteristic whenever the diagonal vanishes. -/
lemma skew_double_sum_eq_lt {R : Type*} [CommRing R] {m : ℕ}
    (s F : Fin m → Fin m → R) (hdiag : ∀ k, s k k = 0) (hskew : ∀ k l, s k l = -s l k) :
    (∑ k : Fin m, ∑ l : Fin m, s k l * F k l) =
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2),
        s p.1 p.2 * (F p.1 p.2 - F p.2 p.1) := by
  rw [← Finset.sum_product']
  let S_lt := Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)
  let S_gt := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)
  let S_eq := Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)
  have huniv : (Finset.univ ×ˢ Finset.univ : Finset (Fin m × Fin m)) =
      (S_lt ∪ S_gt) ∪ S_eq := by
    ext ⟨a, b⟩
    simp only [Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_filter, S_lt, S_gt, S_eq, true_iff]
    rcases lt_trichotomy a b with hlt | heq | hgt
    · exact Or.inl (Or.inl hlt)
    · exact Or.inr heq
    · exact Or.inl (Or.inr hgt)
  have hdisj1 : Disjoint S_lt S_gt := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_filter, S_lt, S_gt] at h1 h2
    exact lt_asymm h1.2 h2.2
  have hdisj2 : Disjoint (S_lt ∪ S_gt) S_eq := by
    rw [Finset.disjoint_left]
    intro ⟨a, b⟩ h1 h2
    simp only [Finset.mem_union, Finset.mem_filter, S_lt, S_gt, S_eq] at h1 h2
    rcases h1 with hlt | hgt
    · exact ne_of_lt hlt.2 h2.2
    · exact ne_of_gt hgt.2 h2.2
  rw [huniv, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  have heq0 : (∑ p ∈ S_eq, s p.1 p.2 * F p.1 p.2) = 0 := by
    refine Finset.sum_eq_zero ?_
    intro ⟨a, b⟩ hab
    simp only [Finset.mem_filter, S_eq] at hab
    rw [hab.2, hdiag b, zero_mul]
  have hgt_eq : (∑ p ∈ S_gt, s p.1 p.2 * F p.1 p.2) =
      ∑ p ∈ S_lt, -(s p.1 p.2 * F p.2 p.1) := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt, S_lt] at hp ⊢
        exact hp)
      (fun p₁ _ p₂ _ h => by
        ext <;> simp only [Prod.mk.injEq] at h <;> tauto)
      (fun q hq => ⟨(q.2, q.1), by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_gt, S_lt] at hq ⊢
        exact hq, Prod.ext rfl rfl⟩)
      (fun p _ => by
        rw [hskew p.1 p.2]
        ring)
  rw [heq0, add_zero, hgt_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl ?_
  intro p _
  ring

lemma coeffMat_q2_col0 (K : Type) [Field K] {p : ℕ} (hp : 3 ≤ p) :
    let col0 : Columns p 2 := ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩
    coefficientMatrix K p 2 0 col0 = MvPolynomial.X (⟨0, by omega⟩, (0 : Fin 2)) ∧
    coefficientMatrix K p 2 1 col0 = MvPolynomial.X (⟨0, by omega⟩, (1 : Fin 2)) ∧
    coefficientMatrix K p 2 2 col0 = 1 := by
  intro col0
  unfold coefficientMatrix genericPolynomial
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [col0, Fin.sum_univ_two, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_monomial]

lemma coeffMat_q2_coli_zero (K : Type) [Field K] {p : ℕ} {i : Fin p} (hi : i.val ≠ 0) :
    let coli0 : Columns p 2 := ⟨i, ⟨0, by simp [hi]⟩⟩
    coefficientMatrix K p 2 0 coli0 = MvPolynomial.X (i, (0 : Fin 2)) ∧
    coefficientMatrix K p 2 1 coli0 = MvPolynomial.X (i, (1 : Fin 2)) ∧
    coefficientMatrix K p 2 2 coli0 = 0 := by
  intro coli0
  unfold coefficientMatrix genericPolynomial
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp [coli0, hi, Fin.sum_univ_two, Polynomial.coeff_add, Polynomial.coeff_monomial]

lemma coeffMat_q2_coli_one (K : Type) [Field K] {p : ℕ} {i : Fin p} (hi : i.val ≠ 0) :
    let coli1 : Columns p 2 := ⟨i, ⟨1, by simp [hi]⟩⟩
    coefficientMatrix K p 2 0 coli1 = 0 ∧
    coefficientMatrix K p 2 1 coli1 = MvPolynomial.X (i, (0 : Fin 2)) ∧
    coefficientMatrix K p 2 2 coli1 = MvPolynomial.X (i, (1 : Fin 2)) := by
  intro coli1
  unfold coefficientMatrix genericPolynomial
  refine ⟨?_, ?_, ?_⟩
  · simp [coli1, hi, Fin.sum_univ_two, mul_add, Polynomial.coeff_add,
      ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_monomial]
  · simp [coli1, hi, Fin.sum_univ_two, mul_add, Polynomial.coeff_add,
      ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_monomial]
  · simp [coli1, hi, Fin.sum_univ_two, mul_add, Polynomial.coeff_add,
      ← Polynomial.monomial_one_one_eq_X, Polynomial.monomial_mul_monomial,
      Polynomial.coeff_monomial]

/-- Type-(i) `3 × 3` minor of `coefficientMatrix K p 2`: `x_{i,0} x_{j,1} - x_{i,1} x_{j,0} ∈ J`. -/
lemma q2_minor_delta (K : Type) [Field K] {p : ℕ} (hp : 3 ≤ p)
    {i j : Fin p} (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2)) -
      MvPolynomial.X (i, (1 : Fin 2)) * MvPolynomial.X (j, (0 : Fin 2)) ∈
    Ideal.span {g | ∃ c : Fin (2 * 2 - 1) ↪ Columns p 2,
      g = ((coefficientMatrix K p 2).submatrix id c).det} := by
  classical
  by_cases hij : i = j
  · subst hij
    ring_nf
    exact Ideal.zero_mem _
  · let col0 : Columns p 2 := ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩
    let col1 : Columns p 2 := ⟨i, ⟨0, by simp [hi]⟩⟩
    let col2 : Columns p 2 := ⟨j, ⟨0, by simp [hj]⟩⟩
    let f : Fin 3 → Columns p 2 := ![col0, col1, col2]
    have hfinj : Function.Injective f := by
      intro a b hab
      fin_cases a <;> fin_cases b
      · rfl
      · exfalso; exact hi (congrArg (fun x : Columns p 2 => x.1.val) hab).symm
      · exfalso; exact hj (congrArg (fun x : Columns p 2 => x.1.val) hab).symm
      · exfalso; exact hi (congrArg (fun x : Columns p 2 => x.1.val) hab)
      · rfl
      · exfalso; exact hij (congrArg Sigma.fst hab)
      · exfalso; exact hj (congrArg (fun x : Columns p 2 => x.1.val) hab)
      · exfalso; exact hij (congrArg Sigma.fst hab).symm
      · rfl
    let c : Fin 3 ↪ Columns p 2 := ⟨f, hfinj⟩
    have hmem : ((coefficientMatrix K p 2).submatrix id c).det ∈
        Ideal.span {g | ∃ c' : Fin 3 ↪ Columns p 2,
          g = ((coefficientMatrix K p 2).submatrix id c').det} :=
      Ideal.subset_span ⟨c, rfl⟩
    obtain ⟨h00, h10, h20⟩ := coeffMat_q2_col0 K hp
    obtain ⟨h01, h11, h21⟩ := coeffMat_q2_coli_zero K hi
    obtain ⟨h02, h12, h22⟩ := coeffMat_q2_coli_zero K hj
    have hc0 : c 0 = col0 := rfl
    have hc1 : c 1 = col1 := rfl
    have hc2 : c 2 = col2 := rfl
    have hdet : ((coefficientMatrix K p 2).submatrix id c).det =
        MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2)) -
          MvPolynomial.X (i, (1 : Fin 2)) * MvPolynomial.X (j, (0 : Fin 2)) := by
      rw [Matrix.det_fin_three]
      dsimp only [Matrix.submatrix_apply, id_eq]
      rw [hc0, hc1, hc2, h00, h10, h20, h01, h11, h21, h02, h12, h22]
      ring
    rwa [← hdet]

/-- Type-(ii) `3 × 3` minor of `coefficientMatrix K p 2`:
`x_{0,0} x_{i,1} x_{j,1} - x_{0,1} x_{i,0} x_{j,1} + x_{i,0} x_{j,0} ∈ J`. -/
lemma q2_minor_gamma (K : Type) [Field K] {p : ℕ} (hp : 3 ≤ p)
    {i j : Fin p} (hi : i.val ≠ 0) (hj : j.val ≠ 0) :
    MvPolynomial.X ((⟨0, by omega⟩ : Fin p), (0 : Fin 2)) *
        MvPolynomial.X (i, (1 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2)) -
      MvPolynomial.X (⟨0, by omega⟩, (1 : Fin 2)) *
        MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2)) +
      MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (j, (0 : Fin 2)) ∈
    Ideal.span {g | ∃ c : Fin (2 * 2 - 1) ↪ Columns p 2,
      g = ((coefficientMatrix K p 2).submatrix id c).det} := by
  classical
  let col0 : Columns p 2 := ⟨⟨0, by omega⟩, ⟨0, by simp⟩⟩
  let col1 : Columns p 2 := ⟨i, ⟨0, by simp [hi]⟩⟩
  let col2 : Columns p 2 := ⟨j, ⟨1, by simp [hj]⟩⟩
  let f : Fin 3 → Columns p 2 := ![col0, col1, col2]
  have hfinj : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso; exact hi (congrArg (fun x : Columns p 2 => x.1.val) hab).symm
    · exfalso; exact hj (congrArg (fun x : Columns p 2 => x.1.val) hab).symm
    · exfalso; exact hi (congrArg (fun x : Columns p 2 => x.1.val) hab)
    · rfl
    · exfalso
      have h2 := congrArg (fun x : Columns p 2 => x.2.val) hab
      simp [f, col1, col2] at h2
    · exfalso; exact hj (congrArg (fun x : Columns p 2 => x.1.val) hab)
    · exfalso
      have h2 := congrArg (fun x : Columns p 2 => x.2.val) hab
      simp [f, col1, col2] at h2
    · rfl
  let c : Fin 3 ↪ Columns p 2 := ⟨f, hfinj⟩
  have hmem : ((coefficientMatrix K p 2).submatrix id c).det ∈
      Ideal.span {g | ∃ c' : Fin 3 ↪ Columns p 2,
        g = ((coefficientMatrix K p 2).submatrix id c').det} :=
    Ideal.subset_span ⟨c, rfl⟩
  obtain ⟨h00, h10, h20⟩ := coeffMat_q2_col0 K hp
  obtain ⟨h01, h11, h21⟩ := coeffMat_q2_coli_zero K hi
  obtain ⟨h02, h12, h22⟩ := coeffMat_q2_coli_one K hj
  have hc0 : c 0 = col0 := rfl
  have hc1 : c 1 = col1 := rfl
  have hc2 : c 2 = col2 := rfl
  have hdet : ((coefficientMatrix K p 2).submatrix id c).det =
      MvPolynomial.X ((⟨0, by omega⟩ : Fin p), (0 : Fin 2)) *
          MvPolynomial.X (i, (1 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2)) -
        MvPolynomial.X (⟨0, by omega⟩, (1 : Fin 2)) *
          MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (j, (1 : Fin 2)) +
        MvPolynomial.X (i, (0 : Fin 2)) * MvPolynomial.X (j, (0 : Fin 2)) := by
    rw [Matrix.det_fin_three]
    dsimp only [Matrix.submatrix_apply, id_eq]
    rw [hc0, hc1, hc2, h00, h10, h20, h01, h11, h21, h02, h12, h22]
    ring
  rwa [← hdet]

lemma poly_eq_C_add_C_mul_X_of_natDegree_lt_two {R : Type*} [CommRing R] {r : Polynomial R}
    (hr : r.natDegree < 2) :
    r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
  ext n
  rcases n with _ | _ | n
  · simp
  · simp
  · have hlt : r.natDegree < n + 2 := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
      Polynomial.coeff_C]
    simp

lemma monic_eq_zero_of_mul_coeff_ge_eq_zero {R : Type*} [CommRing R] [Nontrivial R]
    {P f : Polynomial R} (hf : f.Monic) (d : ℕ) (hfd : f.natDegree = d)
    (hcoeff : ∀ n, d ≤ n → (P * f).coeff n = 0) : P = 0 := by
  by_contra hP
  have hdeg : (P * f).natDegree = P.natDegree + d := by
    rw [Polynomial.natDegree_mul' (by
      rw [hf.leadingCoeff, mul_one]
      exact Polynomial.leadingCoeff_ne_zero.mpr hP), hfd]
  have hlead : (P * f).coeff (P.natDegree + d) ≠ 0 := by
    rw [← hdeg, Polynomial.coeff_natDegree]
    exact Polynomial.leadingCoeff_ne_zero.mpr (by
      intro hmul0
      have hlc := congrArg Polynomial.leadingCoeff hmul0
      rw [Polynomial.leadingCoeff_zero, Polynomial.leadingCoeff_mul_monic hf] at hlc
      exact Polynomial.leadingCoeff_ne_zero.mpr hP hlc)
  exact hlead (hcoeff (P.natDegree + d) (by omega))

/-- Unconditional Pillar 3 (Corollary 6.9 of Derksen and Pevzner, arXiv:2604.27341):
Conjecture 4.2 holds unconditionally for `q = 2` over every field `K` and every `p ≥ 3`. -/
theorem main_q_eq_two (K : Type) [Field K] (p : ℕ) (hp : 3 ≤ p) :
    Ideal.comap (Polynomial.C : CoeffRing K p 2 →+* Polynomial (CoeffRing K p 2))
      (Ideal.span (Set.range (genericPolynomial K p 2))) =
    Ideal.span {g | ∃ c : Fin (2 * 2 - 1) ↪ Columns p 2,
      g = ((coefficientMatrix K p 2).submatrix id c).det} := by
  classical
  let J : Ideal (CoeffRing K p 2) :=
    Ideal.span {g | ∃ c : Fin (2 * 2 - 1) ↪ Columns p 2,
      g = ((coefficientMatrix K p 2).submatrix id c).det}
  apply le_antisymm
  · intro g hg
    rw [Ideal.mem_comap, Submodule.mem_span_range_iff_exists_fun] at hg
    obtain ⟨h, hh⟩ := hg
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
    let f₀ : Polynomial (CoeffRing K (m + 1) 2) := genericPolynomial K (m + 1) 2 0
    have hf₀_eq : f₀ = Polynomial.X ^ 2 +
        Polynomial.C (MvPolynomial.X ((0 : Fin (m + 1)), (1 : Fin 2))) * Polynomial.X +
        Polynomial.C (MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin 2))) := by
      unfold f₀ genericPolynomial
      simp [Fin.sum_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    have hf₀_deg : f₀.natDegree = 2 := by
      rw [hf₀_eq]
      compute_degree!
    have hf₀_monic : f₀.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hf₀_deg, hf₀_eq]
      simp [Polynomial.coeff_X_pow]
    have hf₀_ne_one : f₀ ≠ 1 := by
      intro h1
      have hd := congrArg Polynomial.natDegree h1
      rw [hf₀_deg, Polynomial.natDegree_one] at hd
      omega
    have hfi_eq : ∀ t : Fin m, genericPolynomial K (m + 1) 2 t.succ =
        Polynomial.C (MvPolynomial.X (t.succ, (1 : Fin 2))) * Polynomial.X +
          Polynomial.C (MvPolynomial.X (t.succ, (0 : Fin 2))) := by
      intro t
      unfold genericPolynomial
      simp [Fin.sum_univ_two, ← Polynomial.C_mul_X_pow_eq_monomial]
      ring
    let rem : Fin m → Polynomial (CoeffRing K (m + 1) 2) := fun t => h t.succ %ₘ f₀
    let quo : Fin m → Polynomial (CoeffRing K (m + 1) 2) := fun t => h t.succ /ₘ f₀
    let a : Fin m → CoeffRing K (m + 1) 2 := fun t => (rem t).coeff 0
    let b : Fin m → CoeffRing K (m + 1) 2 := fun t => (rem t).coeff 1
    have hrem_eq : ∀ t : Fin m,
        rem t = Polynomial.C (a t) + Polynomial.C (b t) * Polynomial.X := by
      intro t
      have hlt := Polynomial.natDegree_modByMonic_lt (h t.succ) hf₀_monic hf₀_ne_one
      rw [hf₀_deg] at hlt
      exact poly_eq_C_add_C_mul_X_of_natDegree_lt_two hlt
    let P : Polynomial (CoeffRing K (m + 1) 2) :=
      h 0 + (∑ t : Fin m, quo t * genericPolynomial K (m + 1) 2 t.succ) +
        Polynomial.C (∑ t : Fin m, b t * MvPolynomial.X (t.succ, (1 : Fin 2)))
    have hPf₀ : P * f₀ = Polynomial.C g -
        (∑ t : Fin m, rem t * genericPolynomial K (m + 1) 2 t.succ) +
        Polynomial.C (∑ t : Fin m, b t * MvPolynomial.X (t.succ, (1 : Fin 2))) * f₀ := by
      have hh' := hh
      rw [Fin.sum_univ_succ] at hh'
      simp only [smul_eq_mul] at hh'
      change h 0 * f₀ + ∑ t : Fin m, h t.succ * genericPolynomial K (m + 1) 2 t.succ =
        Polynomial.C g at hh'
      have hdiv : ∀ t : Fin m, h t.succ = rem t + f₀ * quo t :=
        fun t => (Polynomial.modByMonic_add_div (h t.succ) f₀).symm
      simp_rw [hdiv] at hh'
      have hexpand : (∑ t : Fin m, (rem t + f₀ * quo t) * genericPolynomial K (m + 1) 2 t.succ) =
          (∑ t : Fin m, rem t * genericPolynomial K (m + 1) 2 t.succ) +
          (∑ t : Fin m, quo t * genericPolynomial K (m + 1) 2 t.succ) * f₀ := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl ?_
        intro t _
        ring
      rw [hexpand] at hh'
      unfold P
      linear_combination hh'
    have hc_prod : ∀ t : Fin m,
        (Polynomial.C (a t) + Polynomial.C (b t) * Polynomial.X) *
          (Polynomial.C (MvPolynomial.X (t.succ, (1 : Fin 2))) * Polynomial.X +
            Polynomial.C (MvPolynomial.X (t.succ, (0 : Fin 2)))) =
        Polynomial.C (b t * MvPolynomial.X (t.succ, (1 : Fin 2))) * Polynomial.X ^ 2 +
        Polynomial.C (a t * MvPolynomial.X (t.succ, (1 : Fin 2)) +
          b t * MvPolynomial.X (t.succ, (0 : Fin 2))) * Polynomial.X +
        Polynomial.C (a t * MvPolynomial.X (t.succ, (0 : Fin 2))) := by
      intro t
      simp only [Polynomial.C_add, Polynomial.C_mul]
      ring
    obtain ⟨B2, hB2⟩ : ∃ B2, B2 = ∑ t : Fin m, b t * MvPolynomial.X (t.succ, (1 : Fin 2)) := ⟨_, rfl⟩
    obtain ⟨B1, hB1⟩ : ∃ B1, B1 = ∑ t : Fin m, (a t * MvPolynomial.X (t.succ, (1 : Fin 2)) +
      b t * MvPolynomial.X (t.succ, (0 : Fin 2))) := ⟨_, rfl⟩
    obtain ⟨B0, hB0⟩ : ∃ B0, B0 = ∑ t : Fin m, a t * MvPolynomial.X (t.succ, (0 : Fin 2)) := ⟨_, rfl⟩
    have hsimp_poly :
        Polynomial.C g - (Polynomial.C B2 * Polynomial.X ^ 2 +
          Polynomial.C B1 * Polynomial.X + Polynomial.C B0) +
        Polynomial.C B2 * (Polynomial.X ^ 2 +
          Polynomial.C (MvPolynomial.X ((0 : Fin (m + 1)), (1 : Fin 2))) * Polynomial.X +
          Polynomial.C (MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin 2)))) =
        Polynomial.C (g - B0 + B2 * MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin 2))) +
        Polynomial.C (B2 * MvPolynomial.X ((0 : Fin (m + 1)), (1 : Fin 2)) - B1) *
          Polynomial.X := by
      simp only [Polynomial.C_add, Polynomial.C_sub, Polynomial.C_mul]
      ring
    have hPf₀_simplified : P * f₀ =
        Polynomial.C (g - B0 + B2 * MvPolynomial.X ((0 : Fin (m + 1)), (0 : Fin 2))) +
        Polynomial.C (B2 * MvPolynomial.X ((0 : Fin (m + 1)), (1 : Fin 2)) - B1) *
          Polynomial.X := by
      rw [hPf₀, hf₀_eq]
      simp_rw [hrem_eq, hfi_eq, hc_prod, Finset.sum_add_distrib, ← Finset.sum_mul, ← map_sum,
        ← hB2, ← hB1, ← hB0]
      exact hsimp_poly
    have hP_zero : P = 0 := by
      refine monic_eq_zero_of_mul_coeff_ge_eq_zero hf₀_monic 2 hf₀_deg ?_
      intro n hn
      rw [hPf₀_simplified, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X,
        if_neg (by omega), mul_zero, add_zero, Polynomial.coeff_C, if_neg (by omega)]
    rw [hP_zero, zero_mul] at hPf₀_simplified
    have hc1 := congrArg (fun q => q.coeff 1) hPf₀_simplified
    have hc0 := congrArg (fun q => q.coeff 0) hPf₀_simplified
    simp only [Polynomial.coeff_zero, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      Polynomial.coeff_X, Polynomial.coeff_C, ↓reduceIte, one_ne_zero,
      mul_one, mul_zero, add_zero, zero_add] at hc1 hc0
    obtain ⟨x00, hx00⟩ : ∃ x00 : CoeffRing K (m + 1) 2, x00 = MvPolynomial.X (0, 0) := ⟨_, rfl⟩
    obtain ⟨x01, hx01⟩ : ∃ x01 : CoeffRing K (m + 1) 2, x01 = MvPolynomial.X (0, 1) := ⟨_, rfl⟩
    rw [← hx01] at hc1
    rw [← hx00] at hc0
    have hrel1 : (∑ t : Fin m, (a t * MvPolynomial.X (t.succ, (1 : Fin 2)) +
        b t * (MvPolynomial.X (t.succ, (0 : Fin 2)) -
          x01 * MvPolynomial.X (t.succ, (1 : Fin 2))))) = 0 := by
      rw [hB2, hB1, Finset.sum_mul] at hc1
      have hsub : (∑ t : Fin m, (a t * MvPolynomial.X (t.succ, 1) +
          b t * (MvPolynomial.X (t.succ, 0) - x01 * MvPolynomial.X (t.succ, 1)))) =
          (∑ t : Fin m, (a t * MvPolynomial.X (t.succ, 1) + b t * MvPolynomial.X (t.succ, 0))) -
          ∑ t : Fin m, b t * MvPolynomial.X (t.succ, 1) * x01 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro t _
        ring
      rw [hsub]
      linear_combination hc1
    have hg_expr : g = ∑ t : Fin m,
        (a t * MvPolynomial.X (t.succ, (0 : Fin 2)) -
          b t * (x00 * MvPolynomial.X (t.succ, (1 : Fin 2)))) := by
      rw [hB2, hB0, Finset.sum_mul] at hc0
      have hsub : (∑ t : Fin m, (a t * MvPolynomial.X (t.succ, 0) -
          b t * (x00 * MvPolynomial.X (t.succ, 1)))) =
          (∑ t : Fin m, a t * MvPolynomial.X (t.succ, 0)) -
          ∑ t : Fin m, b t * MvPolynomial.X (t.succ, 1) * x00 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro t _
        ring
      rw [hsub]
      linear_combination -hc0
    -- Triangular automorphism Φ and its inverse Ψ on CoeffRing K (m + 1) 2 (opaque via obtain)
    obtain ⟨Φ, hΦ_C, hΦ_X⟩ : ∃ Φ : CoeffRing K (m + 1) 2 →+* CoeffRing K (m + 1) 2,
        (∀ r : K, Φ (MvPolynomial.C r) = MvPolynomial.C r) ∧
        (∀ w : Fin (m + 1) × Fin 2, Φ (MvPolynomial.X w) =
          if w.1.val ≠ 0 ∧ w.2 = (0 : Fin 2) then
            MvPolynomial.X w + x01 * MvPolynomial.X (w.1, 1)
          else MvPolynomial.X w) :=
      ⟨MvPolynomial.eval₂Hom MvPolynomial.C _,
        fun r => MvPolynomial.eval₂Hom_C _ _ r,
        fun w => MvPolynomial.eval₂Hom_X' _ _ w⟩
    obtain ⟨Ψ, hΨ_C, hΨ_X⟩ : ∃ Ψ : CoeffRing K (m + 1) 2 →+* CoeffRing K (m + 1) 2,
        (∀ r : K, Ψ (MvPolynomial.C r) = MvPolynomial.C r) ∧
        (∀ w : Fin (m + 1) × Fin 2, Ψ (MvPolynomial.X w) =
          if w.1.val ≠ 0 ∧ w.2 = (0 : Fin 2) then
            MvPolynomial.X w - x01 * MvPolynomial.X (w.1, 1)
          else MvPolynomial.X w) :=
      ⟨MvPolynomial.eval₂Hom MvPolynomial.C _,
        fun r => MvPolynomial.eval₂Hom_C _ _ r,
        fun w => MvPolynomial.eval₂Hom_X' _ _ w⟩
    have hj10 : (1 : Fin 2) ≠ (0 : Fin 2) := by decide
    have hΨΦ : ∀ f : CoeffRing K (m + 1) 2, Ψ (Φ f) = f := by
      intro f
      have hcomp : Ψ.comp Φ = RingHom.id _ := by
        apply MvPolynomial.ringHom_ext
        · intro r
          simp [RingHom.comp_apply, hΦ_C, hΨ_C]
        · rintro ⟨i, j⟩
          simp only [RingHom.comp_apply, RingHom.id_apply]
          by_cases hcond : i.val ≠ 0 ∧ j = (0 : Fin 2)
          · rw [hΦ_X, if_pos hcond, map_add, map_mul]
            have h01 : Ψ x01 = x01 := by
              rw [hx01, hΨ_X, if_neg (by simp)]
            have hi1 : Ψ (MvPolynomial.X (i, (1 : Fin 2))) = MvPolynomial.X (i, 1) := by
              rw [hΨ_X, if_neg (by simp [hj10])]
            have hi0' : Ψ (MvPolynomial.X (i, j)) =
                MvPolynomial.X (i, j) - x01 * MvPolynomial.X (i, 1) := by
              rw [hΨ_X, if_pos hcond]
            rw [hi0', h01, hi1]
            ring
          · rw [hΦ_X, if_neg hcond, hΨ_X, if_neg hcond]
      exact RingHom.congr_fun hcomp f
    let eSum : Fin m ⊕ Fin m ≃ Fin (m + m) := finSumFinEquiv
    let varFun : Fin (m + m) → Fin (m + 1) × Fin 2 := fun k =>
      match eSum.symm k with
      | Sum.inl t => (t.succ, 1)
      | Sum.inr t => (t.succ, 0)
    have hvarInj : Function.Injective varFun := by
      intro k₁ k₂ hk
      apply eSum.symm.injective
      dsimp only [varFun] at hk
      cases h1 : eSum.symm k₁ with
      | inl t₁ =>
        cases h2 : eSum.symm k₂ with
        | inl t₂ =>
          rw [h1, h2] at hk
          exact congrArg Sum.inl (Fin.succ_injective _ (Prod.mk.inj hk).1)
        | inr t₂ =>
          rw [h1, h2] at hk
          exact False.elim (hj10 (Prod.mk.inj hk).2)
      | inr t₁ =>
        cases h2 : eSum.symm k₂ with
        | inl t₂ =>
          rw [h1, h2] at hk
          exact False.elim (hj10 (Prod.mk.inj hk).2.symm)
        | inr t₂ =>
          rw [h1, h2] at hk
          exact congrArg Sum.inr (Fin.succ_injective _ (Prod.mk.inj hk).1)
    let varOf : Fin (m + m) ↪ Fin (m + 1) × Fin 2 := ⟨varFun, hvarInj⟩
    let cVec : Fin (m + m) → CoeffRing K (m + 1) 2 := fun k =>
      match eSum.symm k with
      | Sum.inl t => Φ (a t)
      | Sum.inr t => Φ (b t)
    have hkosz_in : (∑ k : Fin (m + m), cVec k * MvPolynomial.X (varOf k)) = 0 := by
      rw [← eSum.sum_comp, Fintype.sum_sum_type]
      have hΦ0 := congrArg Φ hrel1
      rw [map_zero, map_sum] at hΦ0
      rw [← hΦ0, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro t _
      have ht_ne : (t.succ).val ≠ 0 := Nat.succ_ne_zero t.val
      have hΦ_x1 : Φ (MvPolynomial.X (t.succ, (1 : Fin 2))) = MvPolynomial.X (t.succ, 1) := by
        rw [hΦ_X, if_neg (by simp [hj10])]
      have hΦ_z : Φ (MvPolynomial.X (t.succ, 0) - x01 * MvPolynomial.X (t.succ, 1)) =
          MvPolynomial.X (t.succ, 0) := by
        have h01 : Φ x01 = x01 := by
          rw [hx01, hΦ_X, if_neg (by simp)]
        rw [map_sub, map_mul, h01, hΦ_x1]
        have hx0 : Φ (MvPolynomial.X (t.succ, 0)) =
            MvPolynomial.X (t.succ, 0) + x01 * MvPolynomial.X (t.succ, 1) := by
          rw [hΦ_X, if_pos ⟨ht_ne, rfl⟩]
        rw [hx0]
        ring
      simp only [cVec, varOf, Function.Embedding.coeFn_mk, varFun, Equiv.symm_apply_apply,
        map_add, map_mul, hΦ_x1, hΦ_z]
    obtain ⟨s, hs_diag, hs_skew, hs_eq⟩ := koszul_syzygy_vars (m + m) varOf cVec hkosz_in
    let sΨ : Fin (m + m) → Fin (m + m) → CoeffRing K (m + 1) 2 := fun k l => Ψ (s k l)
    have hsΨ_diag : ∀ k, sΨ k k = 0 := fun k => by simp [sΨ, hs_diag k]
    have hsΨ_skew : ∀ k l, sΨ k l = -sΨ l k := fun k l => by simp [sΨ, hs_skew k l]
    let wVec : Fin (m + m) → CoeffRing K (m + 1) 2 := fun k =>
      match eSum.symm k with
      | Sum.inl t => MvPolynomial.X (t.succ, 0)
      | Sum.inr t => -(x00 * MvPolynomial.X (t.succ, 1))
    let zVec : Fin (m + m) → CoeffRing K (m + 1) 2 := fun l =>
      Ψ (MvPolynomial.X (varOf l))
    have hg_sum : g = ∑ k : Fin (m + m), ∑ l : Fin (m + m), sΨ k l * (zVec l * wVec k) := by
      rw [hg_expr]
      have hsum_split : (∑ k : Fin (m + m), ∑ l : Fin (m + m), sΨ k l * (zVec l * wVec k)) =
          ∑ k : Fin (m + m), (∑ l : Fin (m + m), sΨ k l * zVec l) * wVec k := by
        refine Finset.sum_congr rfl ?_
        intro k _
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl ?_
        intro l _
        ring
      rw [hsum_split, ← eSum.sum_comp, Fintype.sum_sum_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl ?_
      intro t _
      have ha_t : a t = ∑ l : Fin (m + m), sΨ (eSum (Sum.inl t)) l * zVec l := by
        have h1 := congrArg Ψ (hs_eq (eSum (Sum.inl t)))
        simp only [cVec, Equiv.symm_apply_apply, hΨΦ, map_sum, map_mul] at h1
        exact h1
      have hb_t : b t = ∑ l : Fin (m + m), sΨ (eSum (Sum.inr t)) l * zVec l := by
        have h1 := congrArg Ψ (hs_eq (eSum (Sum.inr t)))
        simp only [cVec, Equiv.symm_apply_apply, hΨΦ, map_sum, map_mul] at h1
        exact h1
      simp only [wVec, Equiv.symm_apply_apply, ← ha_t, ← hb_t]
      ring
    rw [hg_sum, skew_double_sum_eq_lt sΨ (fun k l => zVec l * wVec k) hsΨ_diag hsΨ_skew]
    refine Ideal.sum_mem _ ?_
    rintro ⟨k, l⟩ _
    refine Ideal.mul_mem_left _ _ ?_
    dsimp only
    have h0_fin : (⟨0, by omega⟩ : Fin (m + 1)) = (0 : Fin (m + 1)) := Fin.ext (by simp)
    have hz_inl : ∀ (u : Fin (m + m)) (t : Fin m), eSum.symm u = Sum.inl t →
        zVec u = MvPolynomial.X (t.succ, 1) := by
      intro u t hu
      dsimp only [zVec, varOf, Function.Embedding.coeFn_mk, varFun]
      rw [hu, hΨ_X, if_neg (by simp [hj10])]
    have hz_inr : ∀ (u : Fin (m + m)) (t : Fin m), eSum.symm u = Sum.inr t →
        zVec u = MvPolynomial.X (t.succ, 0) - x01 * MvPolynomial.X (t.succ, 1) := by
      intro u t hu
      have ht_ne : (t.succ).val ≠ 0 := Nat.succ_ne_zero t.val
      dsimp only [zVec, varOf, Function.Embedding.coeFn_mk, varFun]
      rw [hu, hΨ_X, if_pos ⟨ht_ne, rfl⟩]
    cases hk : eSum.symm k with
    | inl t₁ =>
      have hz_k := hz_inl k t₁ hk
      have hw_k : wVec k = MvPolynomial.X (t₁.succ, 0) := by simp [wVec, hk]
      cases hl : eSum.symm l with
      | inl t₂ =>
        have hz_l := hz_inl l t₂ hl
        have hw_l : wVec l = MvPolynomial.X (t₂.succ, 0) := by simp [wVec, hl]
        rw [hz_l, hw_k, hz_k, hw_l]
        have hmem := q2_minor_delta K hp (i := t₁.succ) (j := t₂.succ)
          (Nat.succ_ne_zero t₁.val) (Nat.succ_ne_zero t₂.val)
        have heq_lin :
            (MvPolynomial.X (t₂.succ, (1 : Fin 2)) * MvPolynomial.X (t₁.succ, (0 : Fin 2)) -
              MvPolynomial.X (t₁.succ, (1 : Fin 2)) * MvPolynomial.X (t₂.succ, (0 : Fin 2)) :
                CoeffRing K (m + 1) 2) =
            MvPolynomial.X (t₁.succ, (0 : Fin 2)) * MvPolynomial.X (t₂.succ, (1 : Fin 2)) -
              MvPolynomial.X (t₁.succ, (1 : Fin 2)) * MvPolynomial.X (t₂.succ, (0 : Fin 2)) := by
          ring
        rw [heq_lin]
        exact hmem
      | inr t₂ =>
        have hz_l := hz_inr l t₂ hl
        have hw_l : wVec l = -(x00 * MvPolynomial.X (t₂.succ, 1)) := by simp [wVec, hl]
        rw [hz_l, hw_k, hz_k, hw_l]
        have hmem := q2_minor_gamma K hp (i := t₂.succ) (j := t₁.succ)
          (Nat.succ_ne_zero t₂.val) (Nat.succ_ne_zero t₁.val)
        rw [h0_fin, ← hx00, ← hx01] at hmem
        have hmem_delta := q2_minor_delta K hp (i := t₁.succ) (j := t₂.succ)
          (Nat.succ_ne_zero t₁.val) (Nat.succ_ne_zero t₂.val)
        have heq_lin : (MvPolynomial.X (t₂.succ, 0) - x01 * MvPolynomial.X (t₂.succ, 1)) *
            MvPolynomial.X (t₁.succ, 0) -
            MvPolynomial.X (t₁.succ, 1) * -(x00 * MvPolynomial.X (t₂.succ, 1)) =
            (x00 * MvPolynomial.X (t₂.succ, 1) * MvPolynomial.X (t₁.succ, 1) -
              x01 * MvPolynomial.X (t₂.succ, 0) * MvPolynomial.X (t₁.succ, 1) +
              MvPolynomial.X (t₂.succ, 0) * MvPolynomial.X (t₁.succ, 0)) -
            x01 * (MvPolynomial.X (t₁.succ, 0) * MvPolynomial.X (t₂.succ, 1) -
              MvPolynomial.X (t₁.succ, 1) * MvPolynomial.X (t₂.succ, 0)) := by ring
        rw [heq_lin]
        exact J.sub_mem hmem (J.mul_mem_left x01 hmem_delta)
    | inr t₁ =>
      have hz_k := hz_inr k t₁ hk
      have hw_k : wVec k = -(x00 * MvPolynomial.X (t₁.succ, 1)) := by simp [wVec, hk]
      cases hl : eSum.symm l with
      | inl t₂ =>
        have hz_l := hz_inl l t₂ hl
        have hw_l : wVec l = MvPolynomial.X (t₂.succ, 0) := by simp [wVec, hl]
        rw [hz_l, hw_k, hz_k, hw_l]
        have hmem := q2_minor_gamma K hp (i := t₁.succ) (j := t₂.succ)
          (Nat.succ_ne_zero t₁.val) (Nat.succ_ne_zero t₂.val)
        rw [h0_fin, ← hx00, ← hx01] at hmem
        have hmem_delta := q2_minor_delta K hp (i := t₂.succ) (j := t₁.succ)
          (Nat.succ_ne_zero t₂.val) (Nat.succ_ne_zero t₁.val)
        have heq_lin : MvPolynomial.X (t₂.succ, 1) * -(x00 * MvPolynomial.X (t₁.succ, 1)) -
            (MvPolynomial.X (t₁.succ, 0) - x01 * MvPolynomial.X (t₁.succ, 1)) *
              MvPolynomial.X (t₂.succ, 0) =
            -(x00 * MvPolynomial.X (t₁.succ, 1) * MvPolynomial.X (t₂.succ, 1) -
              x01 * MvPolynomial.X (t₁.succ, 0) * MvPolynomial.X (t₂.succ, 1) +
              MvPolynomial.X (t₁.succ, 0) * MvPolynomial.X (t₂.succ, 0)) +
            x01 * (MvPolynomial.X (t₂.succ, 0) * MvPolynomial.X (t₁.succ, 1) -
              MvPolynomial.X (t₂.succ, 1) * MvPolynomial.X (t₁.succ, 0)) := by ring
        rw [heq_lin]
        exact J.add_mem (J.neg_mem hmem) (J.mul_mem_left x01 hmem_delta)
      | inr t₂ =>
        have hz_l := hz_inr l t₂ hl
        have hw_l : wVec l = -(x00 * MvPolynomial.X (t₂.succ, 1)) := by simp [wVec, hl]
        rw [hz_l, hw_k, hz_k, hw_l]
        have hmem_delta := q2_minor_delta K hp (i := t₁.succ) (j := t₂.succ)
          (Nat.succ_ne_zero t₁.val) (Nat.succ_ne_zero t₂.val)
        have heq_lin : (MvPolynomial.X (t₂.succ, 0) - x01 * MvPolynomial.X (t₂.succ, 1)) *
            -(x00 * MvPolynomial.X (t₁.succ, 1)) -
            (MvPolynomial.X (t₁.succ, 0) - x01 * MvPolynomial.X (t₁.succ, 1)) *
            -(x00 * MvPolynomial.X (t₂.succ, 1)) =
            x00 * (MvPolynomial.X (t₁.succ, 0) * MvPolynomial.X (t₂.succ, 1) -
              MvPolynomial.X (t₁.succ, 1) * MvPolynomial.X (t₂.succ, 0)) := by ring
        rw [heq_lin]
        exact J.mul_mem_left x00 hmem_delta
  · exact minorIdeal_le_elimIdeal K p 2 (by omega)

/-! ## Section 4: Unconditional Radical Containment `LHS ≤ RHS.radical` for All `K, p ≥ 3, q ≥ 1` -/

/-- Gaussian-elimination extraction of a nonsingular `m × m` submatrix from any right-invertible
`m × α` matrix over a field `F` (`M * N = 1`). -/
theorem exists_submatrix_det_ne_zero_of_mul_eq_one {F : Type*} [Field F] :
    ∀ (m : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
      (M : Matrix (Fin m) α F) (N : Matrix α (Fin m) F),
      M * N = 1 → ∃ c : Fin m ↪ α, (M.submatrix id c).det ≠ 0 := by
  intro m
  induction m with
  | zero =>
    intro α _ _ M _ _
    refine ⟨⟨Fin.elim0, fun k => Fin.elim0 k⟩, ?_⟩
    simp
  | succ m ih =>
    intro α _ _ M N hMN
    have h00 : (∑ a : α, M 0 a * N a 0) = (1 : F) := by
      have h := congrFun (congrFun hMN 0) 0
      simpa [Matrix.mul_apply] using h
    have hex : ∃ a₀ : α, M 0 a₀ * N a₀ 0 ≠ 0 := by
      by_contra hall
      simp only [not_exists, not_ne_iff] at hall
      rw [Finset.sum_eq_zero (fun a _ => hall a)] at h00
      exact zero_ne_one h00
    obtain ⟨a₀, ha₀_mul⟩ := hex
    have ha₀ : M 0 a₀ ≠ 0 := left_ne_zero_of_mul ha₀_mul
    let α' := {a : α // a ≠ a₀}
    let M' : Matrix (Fin m) α' F := fun i a =>
      M i.succ a.val - M i.succ a₀ * (M 0 a₀)⁻¹ * M 0 a.val
    let N' : Matrix α' (Fin m) F := fun a j => N a.val j.succ
    have hM'N' : M' * N' = 1 := by
      ext i j
      have hrow0 : M 0 a₀ * N a₀ j.succ + ∑ a : α', M 0 a.val * N a.val j.succ = 0 := by
        have h := congrFun (congrFun hMN 0) j.succ
        have h0s : (0 : Fin (m + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
        simp only [Matrix.mul_apply, Matrix.one_apply, h0s, ↓reduceIte] at h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h
        rw [← h]
        congr 1
        exact (Finset.sum_subtype (Finset.univ.erase a₀)
          (fun a => by simp [ne_comm]) (fun a => M 0 a * N a j.succ)).symm
      have hrowi : M i.succ a₀ * N a₀ j.succ + ∑ a : α', M i.succ a.val * N a.val j.succ =
          if i = j then 1 else 0 := by
        have h := congrFun (congrFun hMN i.succ) j.succ
        simp only [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj] at h
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)] at h
        rw [← h]
        congr 1
        exact (Finset.sum_subtype (Finset.univ.erase a₀)
          (fun a => by simp [ne_comm]) (fun a => M i.succ a * N a j.succ)).symm
      have hNa₀ : N a₀ j.succ = -(M 0 a₀)⁻¹ * ∑ a : α', M 0 a.val * N a.val j.succ := by
        have h1 : M 0 a₀ * N a₀ j.succ = -∑ a : α', M 0 a.val * N a.val j.succ :=
          eq_neg_of_add_eq_zero_left hrow0
        calc
          N a₀ j.succ = (M 0 a₀)⁻¹ * (M 0 a₀ * N a₀ j.succ) := by
            rw [← mul_assoc, inv_mul_cancel₀ ha₀, one_mul]
          _ = -(M 0 a₀)⁻¹ * ∑ a : α', M 0 a.val * N a.val j.succ := by
            rw [h1]; ring
      simp only [Matrix.mul_apply, Matrix.one_apply]
      dsimp only [M', N']
      have hsplit : (∑ a : α', (M i.succ a.val - M i.succ a₀ * (M 0 a₀)⁻¹ * M 0 a.val) *
          N a.val j.succ) =
          (∑ a : α', M i.succ a.val * N a.val j.succ) -
          M i.succ a₀ * (M 0 a₀)⁻¹ * ∑ a : α', M 0 a.val * N a.val j.succ := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl ?_
        intro a _
        ring
      rw [hsplit, ← hrowi, hNa₀]
      ring
    obtain ⟨c', hc'⟩ := ih M' N' hM'N'
    let f : Fin (m + 1) → α := Fin.cases a₀ (fun k => (c' k).val)
    have hfinj : Function.Injective f := by
      intro x y
      refine Fin.cases ?_ ?_ x <;> refine Fin.cases ?_ ?_ y
      · intro _; rfl
      · intro y₀ hxy
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hxy
        exact False.elim ((c' y₀).prop hxy.symm)
      · intro x₀ hxy
        simp only [f, Fin.cases_zero, Fin.cases_succ] at hxy
        exact False.elim ((c' x₀).prop hxy)
      · intro y₀ x₀ hxy
        simp only [f, Fin.cases_succ] at hxy
        exact congrArg Fin.succ (c'.injective (Subtype.ext hxy))
    let c : Fin (m + 1) ↪ α := ⟨f, hfinj⟩
    refine ⟨c, ?_⟩
    let B : Matrix (Fin (m + 1)) (Fin (m + 1)) F := M.submatrix id c
    let L : Matrix (Fin (m + 1)) (Fin (m + 1)) F := fun i j =>
      Fin.cases (Fin.cases 1 (fun _ => 0) j)
        (fun i₀ => Fin.cases (-M i₀.succ a₀ * (M 0 a₀)⁻¹)
          (fun j₀ => if i₀ = j₀ then 1 else 0) j) i
    have hL_det : L.det = 1 := by
      rw [Matrix.det_succ_row_zero]
      rw [Finset.sum_eq_single 0]
      · have hsub1 : L.submatrix Fin.succ (Fin.succAbove 0) = 1 := by
          ext i j
          rw [Matrix.submatrix_apply, Matrix.one_apply, Fin.succAbove_zero]
          dsimp only [L, Fin.cases_succ]
        have hL00 : L 0 0 = 1 := rfl
        rw [Fin.val_zero, pow_zero, one_mul, hL00, one_mul, hsub1, Matrix.det_one]
      · intro j _ hj0
        obtain ⟨j₀, rfl⟩ := Fin.eq_succ_of_ne_zero hj0
        have hL0j : L 0 j₀.succ = 0 := rfl
        rw [hL0j, mul_zero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    have hLB_det : (L * B).det = M 0 a₀ * (M'.submatrix id c').det := by
      rw [Matrix.det_succ_column_zero]
      rw [Finset.sum_eq_single 0]
      · have h00_LB : (L * B) 0 0 = M 0 a₀ := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          simp [L, B, c, f]
        have hsub_LB : (L * B).submatrix (Fin.succAbove 0) Fin.succ = M'.submatrix id c' := by
          ext i j
          rw [Matrix.submatrix_apply, Matrix.submatrix_apply, Fin.succAbove_zero]
          dsimp only [id_eq, M']
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          dsimp only [L, Fin.cases_zero, Fin.cases_succ]
          rw [Finset.sum_eq_single i]
          · simp only [↓reduceIte, one_mul]
            dsimp only [B, Matrix.submatrix_apply, id_eq, c, Function.Embedding.coeFn_mk, f,
              Fin.cases_zero, Fin.cases_succ]
            ring
          · intro k _ hki
            have hne : i ≠ k := fun h => hki h.symm
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i))
        rw [Fin.val_zero, pow_zero, one_mul, h00_LB, hsub_LB]
      · intro i _ hi0
        obtain ⟨i₀, rfl⟩ := Fin.eq_succ_of_ne_zero hi0
        have hi0_LB : (L * B) i₀.succ 0 = 0 := by
          rw [Matrix.mul_apply, Fin.sum_univ_succ]
          dsimp only [L, B, c, Function.Embedding.coeFn_mk, f, Fin.cases_zero, Fin.cases_succ]
          rw [Finset.sum_eq_single i₀]
          · simp only [↓reduceIte, one_mul]
            calc
              -M i₀.succ a₀ * (M 0 a₀)⁻¹ * M 0 a₀ + M i₀.succ a₀
                = -M i₀.succ a₀ * ((M 0 a₀)⁻¹ * M 0 a₀) + M i₀.succ a₀ := by ring
              _ = 0 := by rw [inv_mul_cancel₀ ha₀]; ring
          · intro k _ hki
            have hne : i₀ ≠ k := fun h => hki h.symm
            simp [hne]
          · intro hmem
            exact False.elim (hmem (Finset.mem_univ i₀))
        rw [hi0_LB, mul_zero, zero_mul]
      · intro hmem
        exact False.elim (hmem (Finset.mem_univ 0))
    have hB_eq : B.det = (L * B).det := by
      rw [Matrix.det_mul, hL_det, one_mul]
    rw [hB_eq, hLB_det]
    exact mul_ne_zero ha₀ hc'

lemma poly_eq_sum_fin_of_coeff_ge_zero {R : Type*} [CommSemiring R] (p : Polynomial R) (d : ℕ)
    (h : ∀ n, d ≤ n → p.coeff n = 0) :
    p = ∑ k : Fin d, Polynomial.C (p.coeff k.val) * Polynomial.X ^ k.val := by
  ext n
  rw [Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < d
  · let k₀ : Fin d := ⟨n, hn⟩
    rw [Finset.sum_eq_single k₀]
    · simp [k₀]
    · intro k _ hk
      have hne : n ≠ k.val := fun heq => hk (Fin.ext heq.symm)
      simp [hne]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k₀))
  · rw [h n (by omega), eq_comm]
    refine Finset.sum_eq_zero ?_
    intro k _
    have hne : n ≠ k.val := by have := k.isLt; omega
    simp [hne]

/-- Unconditional Pillar 4 (Prime-Specialization Radical Theorem over Arbitrary Fields):
for every field `K`, `p ≥ 3`, and `q ≥ 1`, the elimination ideal is contained in the radical of the
maximal-minor ideal `I_{2q - 1}(coefficientMatrix K p q)`. -/
theorem elimIdeal_le_minorIdeal_radical (K : Type) [Field K] (p q : ℕ)
    (hp : 3 ≤ p) (hq : 1 ≤ q) :
    Ideal.comap (Polynomial.C : CoeffRing K p q →+* Polynomial (CoeffRing K p q))
      (Ideal.span (Set.range (genericPolynomial K p q))) ≤
    (Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
      g = ((coefficientMatrix K p q).submatrix id c).det}).radical := by
  classical
  let J : Ideal (CoeffRing K p q) :=
    Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
      g = ((coefficientMatrix K p q).submatrix id c).det}
  rw [Ideal.radical_eq_sInf J, le_sInf_iff]
  rintro P ⟨hJP, hP_prime⟩ g hg
  by_contra hgP
  have : P.IsPrime := hP_prime
  let Q := CoeffRing K p q ⧸ P
  let F := FractionRing Q
  let φ : CoeffRing K p q →+* F := (algebraMap Q F).comp (Ideal.Quotient.mk P)
  have hφg_ne : φ g ≠ 0 := by
    intro h0
    have hq0 : Ideal.Quotient.mk P g = 0 :=
      IsFractionRing.injective Q F (by simpa [φ] using h0)
    exact hgP (Ideal.Quotient.eq_zero_iff_mem.mp hq0)
  rw [Ideal.mem_comap, Submodule.mem_span_range_iff_exists_fun] at hg
  obtain ⟨h, hh⟩ := hg
  let fBar : Fin p → Polynomial F := fun i => (genericPolynomial K p q i).map φ
  let u : Fin p → Polynomial F := fun i => Polynomial.C (φ g)⁻¹ * (h i).map φ
  have hbez : (∑ i : Fin p, u i * fBar i) = 1 := by
    have hmap := congrArg (Polynomial.mapRingHom φ) hh
    simp only [Polynomial.coe_mapRingHom, Polynomial.map_sum, Polynomial.map_mul,
      Polynomial.map_C, smul_eq_mul] at hmap
    calc
      (∑ i : Fin p, u i * fBar i)
        = Polynomial.C (φ g)⁻¹ * ∑ i : Fin p, (h i).map φ * fBar i := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro i _
          simp [u, mul_assoc]
      _ = Polynomial.C (φ g)⁻¹ * Polynomial.C (φ g) := by rw [hmap]
      _ = 1 := by rw [← Polynomial.C_mul, inv_mul_cancel₀ hφg_ne, Polynomial.C_1]
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, p = m + 1 := ⟨p - 1, by omega⟩
  let i₀ : Fin (m + 1) := 0
  have hf0_eq : fBar i₀ = Polynomial.X ^ q +
      ∑ j : Fin q, Polynomial.monomial j.val (φ (MvPolynomial.X (i₀, j))) := by
    unfold fBar genericPolynomial
    simp [i₀, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_sum]
  have hsum_deg_lt : ∀ i : Fin (m + 1), ∀ n, q ≤ n →
      (∑ j : Fin q, Polynomial.monomial j.val (φ (MvPolynomial.X (i, j)))).coeff n = 0 := by
    intro i n hn
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero ?_
    intro j _
    rw [Polynomial.coeff_monomial, if_neg]
    have := j.isLt
    omega
  have hf0_deg : (fBar i₀).natDegree = q := by
    apply le_antisymm
    · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
      intro n hn
      rw [hf0_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega),
        hsum_deg_lt i₀ n (by omega), add_zero]
    · refine Polynomial.le_natDegree_of_ne_zero ?_
      rw [hf0_eq, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
        hsum_deg_lt i₀ q (le_refl q), add_zero]
      exact one_ne_zero
  have hf0_monic : (fBar i₀).Monic := by
    rw [Polynomial.Monic, Polynomial.leadingCoeff, hf0_deg, hf0_eq,
      Polynomial.coeff_add, Polynomial.coeff_X_pow, if_pos rfl,
      hsum_deg_lt i₀ q (le_refl q), add_zero]
  have hf0_ne_one : fBar i₀ ≠ 1 := by
    intro h1
    have hd := congrArg Polynomial.natDegree h1
    rw [hf0_deg, Polynomial.natDegree_one] at hd
    omega
  let rem_i : Fin (2 * q - 1) → Fin m → Polynomial F :=
    fun r t => (Polynomial.X ^ r.val * u t.succ) %ₘ fBar i₀
  let quo_i : Fin (2 * q - 1) → Fin m → Polynomial F :=
    fun r t => (Polynomial.X ^ r.val * u t.succ) /ₘ fBar i₀
  let rem_0 : Fin (2 * q - 1) → Polynomial F :=
    fun r => Polynomial.X ^ r.val * u i₀ + ∑ t : Fin m, quo_i r t * fBar t.succ
  have hXr_decomp : ∀ r : Fin (2 * q - 1),
      Polynomial.X ^ r.val =
        rem_0 r * fBar i₀ + ∑ t : Fin m, rem_i r t * fBar t.succ := by
    intro r
    have hmul := congrArg (fun z => Polynomial.X ^ r.val * z) hbez
    simp only [mul_one, Finset.mul_sum, ← mul_assoc] at hmul
    rw [Fin.sum_univ_succ] at hmul
    have hdiv : ∀ t : Fin m,
        Polynomial.X ^ r.val * u t.succ = rem_i r t + fBar i₀ * quo_i r t :=
      fun t => (Polynomial.modByMonic_add_div _ _).symm
    simp_rw [hdiv] at hmul
    rw [← hmul]
    unfold rem_0
    rw [add_mul, Finset.sum_mul, add_assoc]
    congr 1
    rw [add_comm (∑ t : Fin m, quo_i r t * fBar t.succ * fBar i₀), ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro t _
    ring
  have hrem_i_coeff : ∀ r : Fin (2 * q - 1), ∀ t : Fin m, ∀ n, q ≤ n →
      (rem_i r t).coeff n = 0 := by
    intro r t n hn
    have hlt : (rem_i r t).natDegree < (fBar i₀).natDegree :=
      Polynomial.natDegree_modByMonic_lt (Polynomial.X ^ r.val * u t.succ) hf0_monic hf0_ne_one
    rw [hf0_deg] at hlt
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  have hprod_i_coeff : ∀ r : Fin (2 * q - 1), ∀ t : Fin m, ∀ n, 2 * q - 1 ≤ n →
      (rem_i r t * fBar t.succ).coeff n = 0 := by
    intro r t n hn
    rw [Polynomial.coeff_mul]
    refine Finset.sum_eq_zero ?_
    rintro ⟨a, b⟩ hab
    have hab_eq : a + b = n := by simpa using hab
    by_cases ha : q ≤ a
    · rw [hrem_i_coeff r t a ha, zero_mul]
    · have hb : q ≤ b := by omega
      have hfb : (fBar t.succ).coeff b = 0 := by
        unfold fBar genericPolynomial
        have ht0 : (t.succ).val ≠ 0 := Nat.succ_ne_zero t.val
        simp only [ht0, ↓reduceIte, zero_add, Polynomial.map_sum, Polynomial.map_monomial]
        exact hsum_deg_lt t.succ b hb
      rw [hfb, mul_zero]
  have hrem_0_coeff : ∀ r : Fin (2 * q - 1), ∀ k, q - 1 ≤ k → (rem_0 r).coeff k = 0 := by
    intro r k hk
    by_cases hrem0 : rem_0 r = 0
    · simp [hrem0]
    · have hd_lt : (rem_0 r).natDegree < q - 1 := by
        by_contra hd_ge_not
        have hd_ge : q - 1 ≤ (rem_0 r).natDegree := by omega
        have hmul_zero : ∀ n, 2 * q - 1 ≤ n → (rem_0 r * fBar i₀).coeff n = 0 := by
          intro n hn
          have heq := congrArg (fun z => z.coeff n) (hXr_decomp r)
          rw [Polynomial.coeff_X_pow, if_neg (by have := r.isLt; omega),
            Polynomial.coeff_add, Polynomial.finsetSum_coeff] at heq
          rw [Finset.sum_eq_zero (fun t _ => hprod_i_coeff r t n hn), add_zero] at heq
          exact heq.symm
        have hdeg : (rem_0 r * fBar i₀).natDegree = (rem_0 r).natDegree + q := by
          rw [Polynomial.natDegree_mul' (by
            rw [hf0_monic.leadingCoeff, mul_one]
            exact Polynomial.leadingCoeff_ne_zero.mpr hrem0), hf0_deg]
        have hnz : (rem_0 r * fBar i₀).coeff ((rem_0 r).natDegree + q) ≠ 0 := by
          rw [← hdeg, Polynomial.coeff_natDegree, Polynomial.leadingCoeff_mul_monic hf0_monic]
          exact Polynomial.leadingCoeff_ne_zero.mpr hrem0
        exact hnz (hmul_zero ((rem_0 r).natDegree + q) (by omega))
      exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
  let MBar : Matrix (Fin (2 * q - 1)) (Columns (m + 1) q) F :=
    (coefficientMatrix K (m + 1) q).map φ
  let N : Matrix (Columns (m + 1) q) (Fin (2 * q - 1)) F := fun col r =>
    if h0 : col.1 = 0 then
      (rem_0 r).coeff col.2.val
    else
      (rem_i r (col.1.pred h0)).coeff col.2.val
  have hMN : MBar * N = 1 := by
    ext j r
    rw [Matrix.mul_apply, Matrix.one_apply]
    have hXr := congrArg (fun z => z.coeff j.val) (hXr_decomp r)
    rw [Polynomial.coeff_X_pow] at hXr
    have hr_eq : (if j.val = r.val then (1 : F) else 0) = if j = r then 1 else 0 := by
      by_cases hjr : j = r
      · subst hjr; simp
      · have hne : j.val ≠ r.val := fun h => hjr (Fin.ext h)
        simp [hjr, hne]
    rw [← hr_eq, hXr, Polynomial.coeff_add, Polynomial.finsetSum_coeff]
    rw [Fintype.sum_sigma, Fin.sum_univ_succ, eq_comm]
    congr 1
    · have h0_sum := poly_eq_sum_fin_of_coeff_ge_zero (rem_0 r) (q - 1) (hrem_0_coeff r)
      conv_lhs => rw [h0_sum]
      rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
      refine Finset.sum_bij
        (fun k _ => (⟨k.val, by simp [k.isLt]⟩ :
          Fin (if (0 : Fin (m + 1)).val = 0 then q - 1 else q)))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (congrArg Fin.val h))
        (fun k' _ => ⟨⟨k'.val, by have hk' : k'.val < if (0 : Fin (m + 1)).val = 0 then q - 1 else q := k'.isLt; simpa using hk'⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ => ?_)
      let k' : Fin (if (0 : Fin (m + 1)).val = 0 then q - 1 else q) :=
        ⟨k.val, by simp [k.isLt]⟩
      have hN0 : N ⟨0, k'⟩ r = (rem_0 r).coeff k.val := by simp [N, k']
      have hM0 : MBar j ⟨0, k'⟩ = (Polynomial.X ^ k.val * fBar i₀).coeff j.val := by
        simp only [MBar, Matrix.map_apply, coefficientMatrix, fBar, i₀, k']
        rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      change (Polynomial.C ((rem_0 r).coeff k.val) * Polynomial.X ^ k.val * fBar i₀).coeff j.val =
        MBar j ⟨0, k'⟩ * N ⟨0, k'⟩ r
      rw [hN0, hM0, mul_assoc, Polynomial.coeff_C_mul, mul_comm]
    · refine Finset.sum_congr rfl ?_
      intro t _
      have hi_sum := poly_eq_sum_fin_of_coeff_ge_zero (rem_i r t) q (hrem_i_coeff r t)
      conv_lhs => rw [hi_sum]
      rw [Finset.sum_mul, Polynomial.finsetSum_coeff]
      have ht0 : (t.succ).val ≠ 0 := Nat.succ_ne_zero t.val
      have ht_if : (if (t.succ).val = 0 then q - 1 else q) = q := if_neg ht0
      refine Finset.sum_bij
        (fun k _ => (⟨k.val, by rw [ht_if]; exact k.isLt⟩ :
          Fin (if (t.succ).val = 0 then q - 1 else q)))
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ h => Fin.ext (congrArg Fin.val h))
        (fun k' _ => ⟨⟨k'.val, by
            let kv : ℕ := k'.val
            have hkv : kv < if (t.succ).val = 0 then q - 1 else q := k'.isLt
            rwa [ht_if] at hkv⟩,
          Finset.mem_univ _, Fin.ext rfl⟩)
        (fun k _ => ?_)
      let k' : Fin (if (t.succ).val = 0 then q - 1 else q) :=
        ⟨k.val, by rw [ht_if]; exact k.isLt⟩
      have hNi : N ⟨t.succ, k'⟩ r = (rem_i r t).coeff k.val := by
        simp [N, k', Fin.succ_ne_zero]
      have hMi : MBar j ⟨t.succ, k'⟩ = (Polynomial.X ^ k.val * fBar t.succ).coeff j.val := by
        simp only [MBar, Matrix.map_apply, coefficientMatrix, fBar, k']
        rw [← Polynomial.coeff_map, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X]
      change (Polynomial.C ((rem_i r t).coeff k.val) * Polynomial.X ^ k.val *
        fBar t.succ).coeff j.val = MBar j ⟨t.succ, k'⟩ * N ⟨t.succ, k'⟩ r
      rw [hNi, hMi, mul_assoc, Polynomial.coeff_C_mul, mul_comm]
  obtain ⟨c, hc_ne⟩ := exists_submatrix_det_ne_zero_of_mul_eq_one (2 * q - 1) MBar N hMN
  have hc_map : (MBar.submatrix id c).det =
      φ (((coefficientMatrix K (m + 1) q).submatrix id c).det) := by
    have hsub : MBar.submatrix id c =
        φ.mapMatrix ((coefficientMatrix K (m + 1) q).submatrix id c) := rfl
    rw [hsub, ← RingHom.map_det]
  have hc_memP : ((coefficientMatrix K (m + 1) q).submatrix id c).det ∈ P :=
    hJP (Ideal.subset_span ⟨c, rfl⟩)
  have hc_zero : φ (((coefficientMatrix K (m + 1) q).submatrix id c).det) = 0 := by
    simp only [φ, RingHom.comp_apply]
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hc_memP, map_zero]
  exact hc_ne (hc_map.trans hc_zero)

/-! ## Section 5: Sturmfels Well-Founded Gröbner Descent & Main Reduction Assembly -/

private def varIdx (p q : ℕ) (v : Fin p × Fin q) : ℕ :=
  (q - 1 - v.2.val) * p + (if v.1.val = 0 then p - 1 else v.1.val - 1)

private def ltGrev (p q : ℕ) (a b : Fin p × Fin q →₀ ℕ) : Prop :=
  a.sum (fun _ n => n) < b.sum (fun _ n => n) ∨
    (a.sum (fun _ n => n) = b.sum (fun _ n => n) ∧
      ∃ v, b v < a v ∧ ∀ w, varIdx p q v < varIdx p q w → a w = b w)

private def noGap (p q : ℕ) (d : Fin p × Fin q →₀ ℕ) : Prop :=
  ∀ s ≤ (q - 1) * p, ∃ v : Fin p × Fin q,
    s ≤ varIdx p q v ∧ varIdx p q v ≤ s + (p - 2) ∧ d v ≠ 0

lemma varIdx_injective {p q : ℕ} (hp : 3 ≤ p) :
    Function.Injective (varIdx p q) := by
  intro v₁ v₂ h
  unfold varIdx at h
  let r₁ := if v₁.1.val = 0 then p - 1 else v₁.1.val - 1
  let r₂ := if v₂.1.val = 0 then p - 1 else v₂.1.val - 1
  have hr₁ : r₁ < p := by
    dsimp only [r₁]
    by_cases h0 : v₁.1.val = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]; have := v₁.1.isLt; omega
  have hr₂ : r₂ < p := by
    dsimp only [r₂]
    by_cases h0 : v₂.1.val = 0
    · rw [if_pos h0]; omega
    · rw [if_neg h0]; have := v₂.1.isLt; omega
  change (q - 1 - v₁.2.val) * p + r₁ = (q - 1 - v₂.2.val) * p + r₂ at h
  have hquot : q - 1 - v₁.2.val = q - 1 - v₂.2.val := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (q - 1 - v₁.2.val + 1) * p ≤ (q - 1 - v₂.2.val) * p :=
        Nat.mul_le_mul_right p hlt
      nlinarith
    · have hle : (q - 1 - v₂.2.val + 1) * p ≤ (q - 1 - v₁.2.val) * p :=
        Nat.mul_le_mul_right p hgt
      nlinarith
  have hrem : r₁ = r₂ := by rw [hquot] at h; omega
  have hj : v₁.2 = v₂.2 := by
    apply Fin.ext
    have := v₁.2.isLt
    have := v₂.2.isLt
    omega
  have hi : v₁.1 = v₂.1 := by
    apply Fin.ext
    dsimp only [r₁, r₂] at hrem
    have := v₁.1.isLt
    have := v₂.1.isLt
    by_cases h10 : v₁.1.val = 0 <;> by_cases h20 : v₂.1.val = 0
    · omega
    · rw [if_pos h10, if_neg h20] at hrem; omega
    · rw [if_neg h10, if_pos h20] at hrem; omega
    · rw [if_neg h10, if_neg h20] at hrem; omega
  exact Prod.ext hi hj

lemma ltGrev_irrefl (p q : ℕ) (a : Fin p × Fin q →₀ ℕ) : ¬ ltGrev p q a a := by
  rintro (hlt | ⟨_, v, hlt, _⟩) <;> omega

lemma ltGrev_trans {p q : ℕ} (hp : 3 ≤ p)
    {a b c : Fin p × Fin q →₀ ℕ} (hab : ltGrev p q a b) (hbc : ltGrev p q b c) :
    ltGrev p q a c := by
  rcases hab with hlt1 | ⟨heq1, v₁, hv₁, hw₁⟩
  · rcases hbc with hlt2 | ⟨heq2, _⟩
    · exact Or.inl (by omega)
    · exact Or.inl (by omega)
  · rcases hbc with hlt2 | ⟨heq2, v₂, hv₂, hw₂⟩
    · exact Or.inl (by omega)
    · refine Or.inr ⟨heq1.trans heq2, ?_⟩
      rcases lt_trichotomy (varIdx p q v₁) (varIdx p q v₂) with hlt | heq | hgt
      · refine ⟨v₂, ?_, fun w hw => (hw₁ w (lt_trans hlt hw)).trans (hw₂ w hw)⟩
        have hab_v2 := hw₁ v₂ hlt
        omega
      · have hv_eq : v₁ = v₂ := varIdx_injective hp heq
        subst hv_eq
        exact ⟨v₁, by omega, fun w hw => (hw₁ w hw).trans (hw₂ w hw)⟩
      · refine ⟨v₁, ?_, fun w hw => (hw₁ w hw).trans (hw₂ w (lt_trans hgt hw))⟩
        have hbc_v1 := hw₂ v₁ hgt
        omega

lemma ltGrev_trichotomous {p q : ℕ}
    {a b : Fin p × Fin q →₀ ℕ} (hab : a ≠ b) :
    ltGrev p q a b ∨ ltGrev p q b a := by
  rcases lt_trichotomy (a.sum (fun _ n => n)) (b.sum (fun _ n => n)) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · classical
    let diffSet := Finset.univ.filter (fun v : Fin p × Fin q => a v ≠ b v)
    have hne : diffSet.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hab
      ext v
      by_contra hne_v
      have hmem : v ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hne_v⟩
      rw [hempty] at hmem
      exact Finset.notMem_empty v hmem
    obtain ⟨v, hv_mem, hv_max⟩ := Finset.exists_max_image diffSet (varIdx p q) hne
    have hv_ne : a v ≠ b v := (Finset.mem_filter.mp hv_mem).2
    have hw_eq : ∀ w, varIdx p q v < varIdx p q w → a w = b w := by
      intro w hlt_w
      by_contra hne_w
      have hw_mem : w ∈ diffSet := Finset.mem_filter.mpr ⟨Finset.mem_univ w, hne_w⟩
      have hle := hv_max w hw_mem
      omega
    rcases lt_or_gt_of_ne hv_ne with hlt_v | hgt_v
    · exact Or.inr (Or.inr ⟨heq.symm, v, hlt_v, fun w hw => (hw_eq w hw).symm⟩)
    · exact Or.inl (Or.inr ⟨heq, v, hgt_v, hw_eq⟩)
  · exact Or.inr (Or.inl hgt)

lemma finsupp_sum_add {p q : ℕ} (a b : Fin p × Fin q →₀ ℕ) :
    (a + b).sum (fun _ n => n) = a.sum (fun _ n => n) + b.sum (fun _ n => n) :=
  Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)

lemma ltGrev_add_right {p q : ℕ} {a b : Fin p × Fin q →₀ ℕ} (c : Fin p × Fin q →₀ ℕ)
    (hab : ltGrev p q a b) :
    ltGrev p q (a + c) (b + c) := by
  rcases hab with hlt | ⟨heq, v, hv, hw⟩
  · refine Or.inl ?_
    rw [finsupp_sum_add, finsupp_sum_add]
    omega
  · refine Or.inr ⟨?_, v, ?_, ?_⟩
    · rw [finsupp_sum_add, finsupp_sum_add, heq]
    · simp only [Finsupp.add_apply]; omega
    · intro w hvw
      simp only [Finsupp.add_apply, hw w hvw]

lemma apply_le_finsupp_sum {p q : ℕ} (a : Fin p × Fin q →₀ ℕ) (v : Fin p × Fin q) :
    a v ≤ a.sum (fun _ n => n) := by
  unfold Finsupp.sum
  by_cases hv : a v = 0
  · omega
  · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finsupp.mem_support_iff.mpr hv)

/-- Well-foundedness of `ltGrev p q` via total-degree strong induction and finiteness of fixed-degree
monomial fibers. -/
theorem ltGrev_wf {p q : ℕ} (hp : 3 ≤ p) :
    WellFounded (ltGrev p q) := by
  have hacc : ∀ (D : ℕ) (a : Fin p × Fin q →₀ ℕ),
      a.sum (fun _ n => n) = D → Acc (ltGrev p q) a := by
    intro D
    induction D using Nat.strong_induction_on with
    | h D ihD =>
      let Fiber := {x : Fin p × Fin q →₀ ℕ // x.sum (fun _ n => n) = D}
      have hfin : Finite Fiber := by
        refine Finite.of_injective
          (fun x : Fiber => fun v : Fin p × Fin q =>
            (⟨x.val v, by
              have hle := apply_le_finsupp_sum x.val v
              have hxD : x.val.sum (fun _ n => n) = D := x.prop
              omega⟩ : Fin (D + 1))) ?_
        intro x₁ x₂ h
        apply Subtype.ext
        ext v
        exact congrArg Fin.val (congrFun h v)
      let rD : Fiber → Fiber → Prop := fun x y => ltGrev p q x.val y.val
      have : Std.Irrefl rD := ⟨fun x => ltGrev_irrefl p q x.val⟩
      have : IsTrans Fiber rD := ⟨fun x y z hxy hyz => ltGrev_trans hp hxy hyz⟩
      have hwfD : WellFounded rD := Finite.wellFounded_of_trans_of_irrefl rD
      have hfiber : ∀ x : Fiber, Acc (ltGrev p q) x.val := by
        intro x
        induction x using hwfD.induction with
        | h x ihx =>
          refine Acc.intro x.val ?_
          intro b hb
          rcases hb with hlt | ⟨heq, hrest⟩
          · rw [x.prop] at hlt
            exact ihD _ hlt b rfl
          · have hbD : b.sum (fun _ n => n) = D := heq.trans x.prop
            exact ihx ⟨b, hbD⟩ (Or.inr ⟨heq, hrest⟩)
      intro a ha
      exact hfiber ⟨a, ha⟩
  exact ⟨fun a => hacc _ a rfl⟩

lemma exists_lead_monomial {K : Type} [Field K] {p q : ℕ} (hp : 3 ≤ p)
    {f : CoeffRing K p q} (hf : f ≠ 0) :
    ∃ d ∈ f.support, ∀ e ∈ f.support, e ≠ d → ltGrev p q e d := by
  classical
  have hS : f.support.Nonempty := MvPolynomial.support_nonempty.mpr hf
  revert hS
  refine Finset.Nonempty.cons_induction ?_ ?_
  · intro a
    exact ⟨a, Finset.mem_singleton_self a,
      fun e he hne => False.elim (hne (Finset.mem_singleton.mp he))⟩
  · intro a s has _ ih
    obtain ⟨m, hm_mem, hm_max⟩ := ih
    have ham : a ≠ m := fun heq => has (heq ▸ hm_mem)
    rcases ltGrev_trichotomous ham with hlt | hgt
    · refine ⟨m, Finset.mem_cons_of_mem hm_mem, ?_⟩
      intro e he hne
      rcases Finset.mem_cons.mp he with rfl | hes
      · exact hlt
      · exact hm_max e hes hne
    · refine ⟨a, Finset.mem_cons_self a s, ?_⟩
      intro e he hne
      rcases Finset.mem_cons.mp he with rfl | hes
      · exact False.elim (hne rfl)
      · by_cases hem : e = m
        · exact hem ▸ hgt
        · exact ltGrev_trans hp (hm_max e hes hem) hgt

lemma lead_monomial_unique {K : Type} [Field K] {p q : ℕ} (hp : 3 ≤ p)
    {f : CoeffRing K p q} {d₁ d₂ : Fin p × Fin q →₀ ℕ}
    (hd₁ : d₁ ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d₁ → ltGrev p q e d₁)
    (hd₂ : d₂ ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d₂ → ltGrev p q e d₂) :
    d₁ = d₂ := by
  by_contra hne
  exact ltGrev_irrefl p q d₁
    (ltGrev_trans hp (hd₂.2 d₁ hd₁.1 hne) (hd₁.2 d₂ hd₂.1 (Ne.symm hne)))

lemma ltGrev_add_add {p q : ℕ} (hp : 3 ≤ p)
    {x₁ x₂ d₁ d₂ : Fin p × Fin q →₀ ℕ}
    (h1 : x₁ = d₁ ∨ ltGrev p q x₁ d₁) (h2 : x₂ = d₂ ∨ ltGrev p q x₂ d₂)
    (hne : (x₁, x₂) ≠ (d₁, d₂)) :
    ltGrev p q (x₁ + x₂) (d₁ + d₂) := by
  rcases h1 with rfl | hlt1
  · rcases h2 with rfl | hlt2
    · exact False.elim (hne rfl)
    · rw [add_comm x₁ x₂, add_comm x₁ d₂]
      exact ltGrev_add_right x₁ hlt2
  · rcases h2 with rfl | hlt2
    · exact ltGrev_add_right x₂ hlt1
    · have hstep1 : ltGrev p q (x₁ + x₂) (d₁ + x₂) := ltGrev_add_right x₂ hlt1
      have hstep2 : ltGrev p q (d₁ + x₂) (d₁ + d₂) := by
        rw [add_comm d₁ x₂, add_comm d₁ d₂]
        exact ltGrev_add_right d₁ hlt2
      exact ltGrev_trans hp hstep1 hstep2

lemma lead_monomial_mul {K : Type} [Field K] {p q : ℕ} (hp : 3 ≤ p)
    {f g : CoeffRing K p q} {d₁ d₂ : Fin p × Fin q →₀ ℕ}
    (hd₁ : d₁ ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d₁ → ltGrev p q e d₁)
    (hd₂ : d₂ ∈ g.support ∧ ∀ e ∈ g.support, e ≠ d₂ → ltGrev p q e d₂) :
    d₁ + d₂ ∈ (f * g).support ∧
      ∀ e ∈ (f * g).support, e ≠ d₁ + d₂ → ltGrev p q e (d₁ + d₂) := by
  classical
  have hcoeff_top : (f * g).coeff (d₁ + d₂) = f.coeff d₁ * g.coeff d₂ := by
    rw [MvPolynomial.coeff_mul]
    rw [Finset.sum_eq_single (d₁, d₂)]
    · intro x hx hne
      have hx_eq : x.1 + x.2 = d₁ + d₂ := by simpa using hx
      by_contra hmul_ne
      have hx1 : x.1 ∈ f.support :=
        MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hmul_ne)
      have hx2 : x.2 ∈ g.support :=
        MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hmul_ne)
      have ho1 : x.1 = d₁ ∨ ltGrev p q x.1 d₁ :=
        if h : x.1 = d₁ then Or.inl h else Or.inr (hd₁.2 x.1 hx1 h)
      have ho2 : x.2 = d₂ ∨ ltGrev p q x.2 d₂ :=
        if h : x.2 = d₂ then Or.inl h else Or.inr (hd₂.2 x.2 hx2 h)
      have hlt := ltGrev_add_add hp ho1 ho2 hne
      rw [hx_eq] at hlt
      exact ltGrev_irrefl p q (d₁ + d₂) hlt
    · intro hmem
      exact False.elim (hmem (by simp))
  have htop_mem : d₁ + d₂ ∈ (f * g).support := by
    rw [MvPolynomial.mem_support_iff, hcoeff_top]
    exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hd₁.1)
      (MvPolynomial.mem_support_iff.mp hd₂.1)
  refine ⟨htop_mem, ?_⟩
  intro e he hne_e
  have hce : (f * g).coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
  rw [MvPolynomial.coeff_mul] at hce
  have hex : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal e, f.coeff x.1 * g.coeff x.2 ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_and, not_ne_iff] at hall
    exact hce (Finset.sum_eq_zero hall)
  obtain ⟨x, hx_anti, hx_mul⟩ := hex
  have hx_eq : x.1 + x.2 = e := by simpa using hx_anti
  have hx1 : x.1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hx_mul)
  have hx2 : x.2 ∈ g.support :=
    MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hx_mul)
  have ho1 : x.1 = d₁ ∨ ltGrev p q x.1 d₁ :=
    if h : x.1 = d₁ then Or.inl h else Or.inr (hd₁.2 x.1 hx1 h)
  have ho2 : x.2 = d₂ ∨ ltGrev p q x.2 d₂ :=
    if h : x.2 = d₂ then Or.inl h else Or.inr (hd₂.2 x.2 hx2 h)
  have hx_ne : x ≠ (d₁, d₂) := by
    intro hpair
    apply hne_e
    rw [← hx_eq, hpair]
  rw [← hx_eq]
  exact ltGrev_add_add hp ho1 ho2 hx_ne

lemma lead_monomial_pow_succ {K : Type} [Field K] {p q : ℕ} (hp : 3 ≤ p)
    {f : CoeffRing K p q} {d : Fin p × Fin q →₀ ℕ}
    (hd : d ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d → ltGrev p q e d) :
    ∀ k : ℕ, (k + 1) • d ∈ (f ^ (k + 1)).support ∧
      ∀ e ∈ (f ^ (k + 1)).support, e ≠ (k + 1) • d → ltGrev p q e ((k + 1) • d) := by
  intro k
  induction k with
  | zero =>
    simpa [pow_one, one_nsmul] using hd
  | succ k ih =>
    rw [pow_succ, add_nsmul, one_nsmul]
    exact lead_monomial_mul hp ih hd

/-- Sturmfels' Gröbner radicality descent theorem: under `H1` and `H2`, the maximal-minor ideal
`J` is radical (`J.radical ≤ J`) for every `p ≥ 3, q ≥ 3`. -/
theorem minorIdeal_radical_le_of_H1_H2 (h1 : H1) (h2 : H2)
    (K : Type) [Field K] (p q : ℕ) (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
      g = ((coefficientMatrix K p q).submatrix id c).det}).radical ≤
    Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
      g = ((coefficientMatrix K p q).submatrix id c).det} := by
  classical
  let J : Ideal (CoeffRing K p q) :=
    Ideal.span {g | ∃ c : Fin (2 * q - 1) ↪ Columns p q,
      g = ((coefficientMatrix K p q).submatrix id c).det}
  have h1' : ∀ d : Fin p × Fin q →₀ ℕ, noGap p q d →
      ∃ f ∈ J, d ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d → ltGrev p q e d :=
    h1 K p q hp hq
  have h2' : ∀ f ∈ J, f ≠ 0 →
      ∃ d ∈ f.support, (∀ e ∈ f.support, e ≠ d → ltGrev p q e d) ∧ noGap p q d :=
    h2 K p q hp hq
  have hind : ∀ (d : Fin p × Fin q →₀ ℕ) (f : CoeffRing K p q),
      f ∈ J.radical →
      (d ∈ f.support ∧ ∀ e ∈ f.support, e ≠ d → ltGrev p q e d) →
      f ∈ J := by
    intro d
    induction d using (ltGrev_wf hp).induction with
    | h d ih =>
      intro f hfrad hfd
      obtain ⟨n, hfn⟩ := Ideal.mem_radical_iff.mp hfrad
      rcases n with _ | k
      · rw [pow_zero] at hfn
        have h1f := J.mul_mem_left f hfn
        rwa [mul_one] at h1f
      · have hpow_lead := lead_monomial_pow_succ hp hfd k
        have hpow_ne : f ^ (k + 1) ≠ 0 :=
          fun h0 => by simp [h0] at hpow_lead
        obtain ⟨d_max, hd_max_mem, hd_max_lt, hd_max_nogap⟩ := h2' (f ^ (k + 1)) hfn hpow_ne
        have hd_eq : (k + 1) • d = d_max :=
          lead_monomial_unique hp hpow_lead ⟨hd_max_mem, hd_max_lt⟩
        rw [← hd_eq] at hd_max_nogap
        have hnogap_d : noGap p q d := by
          intro s hs
          obtain ⟨v, hsv1, hsv2, hnz⟩ := hd_max_nogap s hs
          refine ⟨v, hsv1, hsv2, ?_⟩
          intro hdv0
          apply hnz
          simp [Finsupp.smul_apply, hdv0]
        obtain ⟨h, hhJ, hhd⟩ := h1' d hnogap_d
        let scale : K := f.coeff d * (h.coeff d)⁻¹
        let f' : CoeffRing K p q := f - MvPolynomial.C scale * h
        have hch_J : MvPolynomial.C scale * h ∈ J := J.mul_mem_left _ hhJ
        by_cases hf'0 : f' = 0
        · have hfeq : f = MvPolynomial.C scale * h := sub_eq_zero.mp hf'0
          rwa [hfeq]
        · have hf'_rad : f' ∈ J.radical :=
            J.radical.sub_mem hfrad (Ideal.le_radical hch_J)
          obtain ⟨d', hd'⟩ := exists_lead_monomial hp hf'0
          have hd_coeff0 : f'.coeff d = 0 := by
            simp only [f', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul, scale]
            have hhd_ne : h.coeff d ≠ 0 := MvPolynomial.mem_support_iff.mp hhd.1
            rw [mul_assoc, inv_mul_cancel₀ hhd_ne, mul_one, sub_self]
          have hd'_ne_d : d' ≠ d := by
            intro heq
            subst heq
            exact MvPolynomial.mem_support_iff.mp hd'.1 hd_coeff0
          have hd'_lt_d : ltGrev p q d' d := by
            have hce_ne : f'.coeff d' ≠ 0 := MvPolynomial.mem_support_iff.mp hd'.1
            simp only [f', MvPolynomial.coeff_sub, MvPolynomial.coeff_C_mul] at hce_ne
            by_cases hfc : f.coeff d' ≠ 0
            · exact hfd.2 d' (MvPolynomial.mem_support_iff.mpr hfc) hd'_ne_d
            · have hfc0 : f.coeff d' = 0 := not_ne_iff.mp hfc
              rw [hfc0, zero_sub, neg_ne_zero] at hce_ne
              have hhc : h.coeff d' ≠ 0 := right_ne_zero_of_mul hce_ne
              exact hhd.2 d' (MvPolynomial.mem_support_iff.mpr hhc) hd'_ne_d
          have hf'_J : f' ∈ J := ih d' hd'_lt_d f' hf'_rad hd'
          have hfeq : f = f' + MvPolynomial.C scale * h := by simp [f']
          rw [hfeq]
          exact J.add_mem hf'_J hch_J
  intro f hfrad
  by_cases hf0 : f = 0
  · rw [hf0]; exact J.zero_mem
  · obtain ⟨d, hd⟩ := exists_lead_monomial hp hf0
    exact hind d f hfrad hd

/-- Main reduction theorem: combining unconditional `RHS ≤ LHS` (all `q ≥ 1`), unconditional
solutions of `q = 1` and `q = 2` (Corollary 6.9 of Derksen-Pevzner), unconditional radical
containment `LHS ≤ RHS.radical` (all `q ≥ 1`), and Sturmfels Gröbner radicality descent from
`H1` and `H2` for `q ≥ 3`. -/
theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2604_27341.main := by
  intro h1 h2 K _ p q hp hq
  rcases (show q = 1 ∨ q = 2 ∨ 3 ≤ q by omega) with rfl | rfl | hq3
  · exact main_q_eq_one K p hp
  · exact main_q_eq_two K p hp
  · apply le_antisymm
    · exact (elimIdeal_le_minorIdeal_radical K p q hp hq).trans
        (minorIdeal_radical_le_of_H1_H2 h1 h2 K p q hp hq3)
    · exact minorIdeal_le_elimIdeal K p q hq

end OMA.R_arxiv_2604_27341_R1
