import OMAStatements.S_mo_112232
import Mathlib

namespace OMA.P112232

theorem exists_minor {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ]
    (A : Matrix ι κ ℂ) :
    ∃ (ρ : Fin A.rank → ι) (γ : Fin A.rank → κ), (A.submatrix ρ γ).det ≠ 0 := by
  obtain ⟨κ1, a, ainj, hsp, hli⟩ := exists_linearIndependent' ℂ A.col
  have : Fintype κ1 := Fintype.ofInjective a ainj
  have hc1 : Fintype.card κ1 = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, ← hsp, finrank_span_eq_card hli]
  let e1 : κ1 ≃ Fin A.rank := Fintype.equivFinOfCardEq hc1
  let γ : Fin A.rank → κ := a ∘ e1.symm
  let C : Matrix ι (Fin A.rank) ℂ := A.submatrix id γ
  have hCcol : C.col = A.col ∘ γ := by ext; rfl
  have hliC : LinearIndependent ℂ C.col := by
    rw [hCcol]; exact hli.comp e1.symm e1.symm.injective
  have hCrank : C.rank = A.rank := by
    rw [Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hliC]
    simp
  obtain ⟨κ2, b, binj, hsp2, hli2⟩ := exists_linearIndependent' ℂ C.transpose.col
  have : Fintype κ2 := Fintype.ofInjective b binj
  have hc2 : Fintype.card κ2 = A.rank := by
    rw [← hCrank, ← Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, ← hsp2,
      finrank_span_eq_card hli2]
  let e2 : κ2 ≃ Fin A.rank := Fintype.equivFinOfCardEq hc2
  let ρ : Fin A.rank → ι := b ∘ e2.symm
  refine ⟨ρ, γ, ?_⟩
  have hS : (A.submatrix ρ γ).row = C.transpose.col ∘ ρ := by ext; rfl
  have hliS : LinearIndependent ℂ (A.submatrix ρ γ).row := by
    rw [hS]; exact hli2.comp e2.symm e2.symm.injective
  have hU := Matrix.linearIndependent_rows_iff_isUnit.mp hliS
  exact (Matrix.isUnit_iff_isUnit_det _).mp hU |>.ne_zero


section abstract
variable {σ ι κ : Type} [Fintype σ] [DecidableEq σ] [Fintype ι] [Fintype κ] [DecidableEq ι]
  [DecidableEq κ] (L : ι → κ → ((σ → ℂ) →ₗ[ℂ] ℂ))

/-- The matrix attached to a point. -/
def M (c : σ → ℂ) : Matrix ι κ ℂ := Matrix.of fun a b => L a b c

theorem lin_eval (f : (σ → ℂ) →ₗ[ℂ] ℂ) (y : σ → ℂ) :
    f y = ∑ s, y s * f (Pi.single s 1) := by
  conv_lhs => rw [pi_eq_sum_univ y]
  simp only [map_sum, map_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro s _
  congr 2
  funext j
  simp [Pi.single_apply, eq_comm]

/-- Polynomial minors. -/
noncomputable def minorPoly {r : ℕ} (ρ : Fin r → ι) (γ : Fin r → κ) : MvPolynomial σ ℂ :=
  (Matrix.of fun i j : Fin r =>
    ∑ s, MvPolynomial.C (L (ρ i) (γ j) (Pi.single s 1)) * MvPolynomial.X s).det

theorem eval_minorPoly {r : ℕ} (ρ : Fin r → ι) (γ : Fin r → κ) (y : σ → ℂ) :
    MvPolynomial.eval y (minorPoly L ρ γ) = ((M L y).submatrix ρ γ).det := by
  unfold minorPoly
  rw [RingHom.map_det]
  congr 1
  ext i j
  simp [M, lin_eval (L (ρ i) (γ j)) y, mul_comm]

theorem totalDegree_minorPoly {r : ℕ} (ρ : Fin r → ι) (γ : Fin r → κ) :
    (minorPoly L ρ γ).totalDegree ≤ r := by
  unfold minorPoly
  rw [Matrix.det_apply]
  refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun τ _ => ?_)
  refine (MvPolynomial.totalDegree_smul_le _ _).trans ?_
  refine (MvPolynomial.totalDegree_finset_prod _ _).trans ?_
  calc ∑ i : Fin r, (Matrix.of (fun i j : Fin r => ∑ s, MvPolynomial.C (L (ρ i) (γ j) (Pi.single s 1)) *
          (MvPolynomial.X s : MvPolynomial σ ℂ)) (τ i) i).totalDegree ≤ ∑ _i : Fin r, 1 := by
        apply Finset.sum_le_sum
        intro i _
        refine (MvPolynomial.totalDegree_finset_sum _ _).trans (Finset.sup_le fun s _ => ?_)
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_
        simp
    _ = r := by simp


theorem grid_pt (B : ℕ) {r : ℕ} (hr : r ≤ B) (ρ : Fin r → ι) (γ : Fin r → κ)
    (h : ∃ c : σ → ℂ, MvPolynomial.eval c (minorPoly L ρ γ) ≠ 0) :
    ∃ x : σ → Fin (B + 1), MvPolynomial.eval (fun i => ((x i).val : ℂ)) (minorPoly L ρ γ) ≠ 0 := by
  by_contra hcon
  push_neg at hcon
  obtain ⟨c, hc⟩ := h
  apply hc
  have hQ : minorPoly L ρ γ = 0 := by
    apply MvPolynomial.eq_zero_of_eval_zero_at_prod_finset _
      (fun _ => Finset.image (fun k : Fin (B + 1) => ((k.val : ℕ) : ℂ)) Finset.univ)
    · intro i
      rw [Finset.card_image_of_injective _ (fun a b hab => Fin.ext (by exact_mod_cast hab))]
      simp only [Finset.card_univ, Fintype.card_fin]
      exact lt_of_le_of_lt ((MvPolynomial.degreeOf_le_totalDegree _ i).trans
        ((totalDegree_minorPoly L ρ γ).trans hr)) (Nat.lt_succ_self B)
    · intro x hx
      choose k hk using fun i => Finset.mem_image.mp (hx i)
      have : x = fun i => ((k i).val : ℂ) := by
        funext i; exact (hk i).2.symm
      rw [this]
      exact hcon k
  rw [hQ]; simp

theorem rank_le_grid (B : ℕ) (hB : ∀ c, (M L c).rank ≤ B) (c : σ → ℂ) :
    (M L c).rank ≤ (Finset.univ : Finset (σ → Fin (B + 1))).sup
      (fun x => (M L (fun i => ((x i).val : ℂ))).rank) := by
  obtain ⟨ρ, γ, hdet⟩ := exists_minor (M L c)
  obtain ⟨x, hx⟩ := grid_pt L B (hB c) ρ γ ⟨c, by rw [eval_minorPoly]; exact hdet⟩
  rw [eval_minorPoly] at hx
  set y : σ → ℂ := fun i => ((x i).val : ℂ) with hy
  have h1 : IsUnit ((M L y).submatrix ρ γ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hx)
  have h2 := Matrix.rank_of_isUnit _ h1
  have h3 := Matrix.rank_submatrix_le (M L y) ρ γ
  rw [h2] at h3
  simp only [Fintype.card_fin] at h3
  have h4 : (M L y).rank ≤ (Finset.univ : Finset (σ → Fin (B + 1))).sup
      (fun x => (M L (fun i => ((x i).val : ℂ))).rank) :=
    Finset.le_sup (f := fun x : σ → Fin (B + 1) => (M L (fun i => ((x i).val : ℂ))).rank)
      (Finset.mem_univ x)
  exact h3.trans h4

theorem exists_poly (B : ℕ) (hB : ∀ c, (M L c).rank ≤ B) :
    ∃ p : MvPolynomial σ ℂ, p ≠ 0 ∧ p.totalDegree ≤ (Finset.univ : Finset (σ → Fin (B + 1))).sup
      (fun x => (M L (fun i => ((x i).val : ℂ))).rank) ∧
      ∀ c, MvPolynomial.eval c p ≠ 0 → (M L c).rank = (Finset.univ : Finset (σ → Fin (B + 1))).sup
      (fun x => (M L (fun i => ((x i).val : ℂ))).rank) := by
  obtain ⟨x0, -, hx0⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (σ → Fin (B + 1)))
    ⟨fun _ => 0, Finset.mem_univ _⟩ (fun x => (M L (fun i => ((x i).val : ℂ))).rank)
  obtain ⟨ρ, γ, hdet⟩ := exists_minor (M L (fun i => ((x0 i).val : ℂ)))
  refine ⟨minorPoly L ρ γ, ?_, ?_, ?_⟩
  · intro h0
    have := eval_minorPoly L ρ γ (fun i => ((x0 i).val : ℂ))
    rw [h0] at this
    exact hdet (by simpa using this.symm)
  · rw [hx0]; exact totalDegree_minorPoly L ρ γ
  · intro c hc
    rw [eval_minorPoly] at hc
    have h1 : IsUnit ((M L c).submatrix ρ γ) :=
      (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hc)
    have h2 := Matrix.rank_of_isUnit _ h1
    have h3 := Matrix.rank_submatrix_le (M L c) ρ γ
    rw [h2] at h3
    simp only [Fintype.card_fin] at h3
    apply le_antisymm _ _
    · exact rank_le_grid L B hB c
    · rw [hx0]; exact h3

end abstract


open OMA.S_mo_112232 Finset MvPolynomial in
theorem pderiv_hom_zero {n : ℕ} {p : Poly n} (h : p.IsHomogeneous 0) (i : Fin n) : pderiv i p = 0 := by
  have : p.totalDegree = 0 ∨ p = 0 := by
    by_cases hp : p = 0
    · exact Or.inr hp
    · exact Or.inl (h.totalDegree hp)
  rcases this with h0 | h0
  · rw [totalDegree_eq_zero_iff_eq_C.mp h0]
    simp
  · simp [h0]

open OMA.S_mo_112232 Finset MvPolynomial in
theorem diffWord_hom {n : ℕ} (w : List (Fin n)) : ∀ (d : ℕ) (p : Poly n), p.IsHomogeneous d →
    (diffWord w p).IsHomogeneous (d - w.length) ∧ (d < w.length → diffWord w p = 0) := by
  induction w with
  | nil => intro d p h; simpa [diffWord] using h
  | cons i w ih =>
    intro d p h
    have h1 : (pderiv i p).IsHomogeneous (d - 1) := IsHomogeneous.pderiv h
    obtain ⟨ih1, ih2⟩ := ih (d - 1) (pderiv i p) h1
    refine ⟨?_, ?_⟩
    · have : d - (i :: w).length = d - 1 - w.length := by simp; omega
      rw [this]
      simpa [diffWord] using ih1
    · intro hd
      simp only [List.length_cons] at hd
      by_cases hd0 : d = 0
      · subst hd0
        have := pderiv_hom_zero h i
        simp [diffWord, this]
      · simp [diffWord]
        exact ih2 (by omega)


section concrete
open OMA.S_mo_112232 Finset MvPolynomial

theorem mem_exp {n D : ℕ} (a : Fin n →₀ ℕ) :
    a ∈ (univ : Finset (Fin n)).finsuppAntidiag D ↔ a.degree = D := by
  rw [mem_finsuppAntidiag, Finsupp.degree_eq_sum]
  simp

theorem ofCoeffs_hom {n d : ℕ} (f : Exp n d → ℂ) : (ofCoeffs n d f).IsHomogeneous d := by
  show (∑ a : Exp n d, monomial a.val (f a)).IsHomogeneous d
  apply IsHomogeneous.sum
  intro a _
  exact isHomogeneous_monomial _ ((mem_exp _).mp a.property)

theorem shifted_hom {n k l d : ℕ} (c : Column n k l) {p : Poly n} (hp : p.IsHomogeneous d) :
    (shifted c p).IsHomogeneous (d - k + l) ∧ (d < k → shifted c p = 0) := by
  obtain ⟨h1, h2⟩ := diffWord_hom (List.ofFn c.1) d p hp
  simp only [List.length_ofFn] at h1 h2
  have hm : (monomial c.2.val (1 : ℂ)).IsHomogeneous l :=
    isHomogeneous_monomial _ ((mem_exp _).mp c.2.property)
  refine ⟨?_, fun hd => ?_⟩
  · show (monomial c.2.val (1 : ℂ) * diffWord (List.ofFn c.1) p).IsHomogeneous (d - k + l)
    rw [add_comm]; exact hm.mul h1
  · simp [shifted, h2 hd]


/-- Coefficient extraction on the homogeneous part of degree `D`. -/
noncomputable def Phi (n D : ℕ) : Poly n →ₗ[ℂ] (Exp n D → ℂ) :=
  LinearMap.pi fun a => lcoeff ℂ a.val

theorem Phi_apply (n D : ℕ) (q : Poly n) (a : Exp n D) : Phi n D q a = coeff a.val q := rfl

theorem Phi_inj_hom {n D : ℕ} {q : Poly n} (hq : q.IsHomogeneous D) (h : Phi n D q = 0) : q = 0 := by
  ext m
  by_cases hm : m.degree = D
  · have := congrFun h ⟨m, (mem_exp m).mpr hm⟩
    simpa [Phi_apply] using this
  · simpa using hq.coeff_eq_zero hm

theorem rank_eq_finrank (n d k l : ℕ) (c : Exp n d → ℂ) :
    Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) = (matrix n d k l c).rank := by
  set p := ofCoeffs n d c with hp
  have hpH : p.IsHomogeneous d := ofCoeffs_hom c
  have hcol : (matrix n d k l c).col = fun b => Phi n (d - k + l) (shifted b p) := by
    funext b a; rfl
  rw [Matrix.rank_eq_finrank_span_cols, hcol]
  have hV : shiftedSpan k l p ≤ homogeneousSubmodule (Fin n) ℂ (d - k + l) := by
    unfold shiftedSpan
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    exact (shifted_hom b hpH).1
  have hmap : Submodule.span ℂ (Set.range fun b : Column n k l => Phi n (d - k + l) (shifted b p)) =
      (shiftedSpan k l p).map (Phi n (d - k + l)) := by
    unfold shiftedSpan
    rw [Submodule.map_span, ← Set.range_comp]
    rfl
  rw [hmap]
  have hinj : Function.Injective ((Phi n (d - k + l)).domRestrict (shiftedSpan k l p)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    have hv0 : Phi n (d - k + l) v = 0 := hv
    have := Phi_inj_hom (hV v.property) hv0
    exact Subtype.ext this
  have := LinearMap.finrank_range_of_inj hinj
  rw [LinearMap.range_domRestrict] at this
  exact this.symm


theorem hB (n d k l : ℕ) (c : Exp n d → ℂ) :
    (M (entry n d k l) c).rank ≤ bound n d k l :=
  le_min (Matrix.rank_le_card_height _) (Matrix.rank_le_card_width _)

theorem part1 (n d k l : ℕ) (c : Exp n d → ℂ) :
    Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) ≤ answer n d k l := by
  rw [rank_eq_finrank]
  exact rank_le_grid (entry n d k l) (bound n d k l) (hB n d k l) c

theorem part2 (n d k l : ℕ) :
    ∃ p : MvPolynomial (Exp n d) ℂ, p ≠ 0 ∧ p.totalDegree ≤ answer n d k l ∧
      ∀ c : Exp n d → ℂ, eval c p ≠ 0 →
        Module.finrank ℂ (shiftedSpan k l (ofCoeffs n d c)) = answer n d k l := by
  obtain ⟨p, p0, pdeg, hp⟩ := exists_poly (entry n d k l) (bound n d k l) (hB n d k l)
  refine ⟨p, p0, pdeg, fun c hc => ?_⟩
  rw [rank_eq_finrank]
  exact hp c hc

theorem part3 (n d : ℕ) : ∀ f : Poly n, f.IsHomogeneous d → ∃ c : Exp n d → ℂ, ofCoeffs n d c = f := by
  intro f hf
  refine ⟨fun a => coeff a.val f, ?_⟩
  show (∑ a : Exp n d, monomial a.val (coeff a.val f)) = f
  ext m
  rw [coeff_sum]
  by_cases hm : m.degree = d
  · have hmem : m ∈ (univ : Finset (Fin n)).finsuppAntidiag d := (mem_exp m).mpr hm
    rw [Finset.sum_eq_single ⟨m, hmem⟩]
    · simp
    · intro b _ hb
      have : b.val ≠ m := fun h => hb (Subtype.ext h)
      simp [coeff_monomial, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [hf.coeff_eq_zero hm]
    apply Finset.sum_eq_zero
    intro b _
    have : b.val ≠ m := by
      intro h
      exact hm (by rw [← h]; exact (mem_exp _).mp b.property)
    simp [coeff_monomial, this]


theorem iter_pderiv {n : ℕ} (i : Fin n) (k : ℕ) (a : Fin n →₀ ℕ) (r : ℂ) :
    diffWord (List.replicate k i) (monomial a r : Poly n) =
      monomial (a - Finsupp.single i k) (r * ((a i).descFactorial k : ℂ)) := by
  induction k generalizing a r with
  | zero => simp [diffWord]
  | succ k ih =>
    simp only [List.replicate_succ, diffWord, LinearMap.comp_apply]
    show diffWord (List.replicate k i) (pderiv i (monomial a r)) = _
    rw [pderiv_monomial, ih]
    have hexp : (a - Finsupp.single i 1) - Finsupp.single i k = a - Finsupp.single i (k + 1) := by
      ext j
      simp only [Finsupp.tsub_apply, Finsupp.single_apply]
      split_ifs <;> omega
    rw [hexp]
    congr 1
    · simp only [Finsupp.tsub_apply, Finsupp.single_eq_same]
      rcases Nat.eq_zero_or_pos (a i) with h | h
      · simp [h]
      · obtain ⟨m, hm⟩ : ∃ m, a i = m + 1 := ⟨a i - 1, by omega⟩
        rw [hm]
        have e : (m + 1).descFactorial (k + 1) = (m + 1) * m.descFactorial k :=
          Nat.succ_descFactorial_succ m k
        rw [e]
        push_cast
        ring


/-- The Fermat form as a coefficient array. -/
noncomputable def cF (n d : ℕ) : Exp n d → ℂ := fun a =>
  open Classical in if ∃ j : Fin n, a.val = Finsupp.single j d then 1 else 0

theorem single_inj {n d : ℕ} (hd : 1 ≤ d) {i j : Fin n} (h : (Finsupp.single i d : Fin n →₀ ℕ) = Finsupp.single j d) :
    i = j := by
  have := congrArg (fun f => f i) h
  simp only [Finsupp.single_eq_same, Finsupp.single_apply] at this
  by_contra hij
  rw [if_neg (Ne.symm hij)] at this
  omega

theorem ofCoeffs_fermat (n d : ℕ) (hd : 1 ≤ d) :
    ofCoeffs n d (cF n d) = ∑ j : Fin n, monomial (Finsupp.single j d) (1 : ℂ) := by
  show (∑ a : Exp n d, monomial a.val (cF n d a)) = _
  ext m
  rw [coeff_sum, coeff_sum]
  simp only [coeff_monomial]
  by_cases hm : ∃ j : Fin n, m = Finsupp.single j d
  · obtain ⟨j, rfl⟩ := hm
    have hmem : (Finsupp.single j d : Fin n →₀ ℕ) ∈ (univ : Finset (Fin n)).finsuppAntidiag d := by
      rw [mem_exp]; simp [Finsupp.degree_single]
    rw [Finset.sum_eq_single (⟨Finsupp.single j d, hmem⟩ : Exp n d)]
    · rw [Finset.sum_eq_single j]
      · simp [cF]
        exact ⟨j, rfl⟩
      · intro b _ hb
        have : ¬ (Finsupp.single b d : Fin n →₀ ℕ) = Finsupp.single j d := fun h => hb (single_inj hd h)
        simp [this]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      have : ¬ b.val = Finsupp.single j d := fun h => hb (Subtype.ext h)
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · have h1 : ∀ b : Fin n, ¬ (Finsupp.single b d : Fin n →₀ ℕ) = m := fun b h => hm ⟨b, h.symm⟩
    simp only [h1, if_false, Finset.sum_const_zero]
    apply Finset.sum_eq_zero
    intro a _
    by_cases h : a.val = m
    · have : cF n d a = 0 := by
        simp only [cF]
        rw [if_neg]
        rintro ⟨j, hj⟩
        exact hm ⟨j, h ▸ hj⟩
      simp [this]
    · simp [h]


theorem shifted_fermat (n d k l : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (i : Fin n) (m : Exp n l) :
    shifted (n := n) (k := k) (l := l) ((fun _ => i), m) (ofCoeffs n d (cF n d)) =
      monomial (m.val + Finsupp.single i (d - k)) ((d.descFactorial k : ℕ) : ℂ) := by
  have hd : 1 ≤ d := le_trans hk hkd
  have h1 : shifted (n := n) (k := k) (l := l) ((fun _ => i), m) (ofCoeffs n d (cF n d)) =
      monomial m.val 1 * diffWord (List.replicate k i) (ofCoeffs n d (cF n d)) := by
    simp [shifted, List.ofFn_const]
  rw [h1, ofCoeffs_fermat n d hd, map_sum, Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · rw [iter_pderiv, monomial_mul]
    simp only [Finsupp.single_eq_same, mul_one, one_mul]
    rw [Finsupp.single_tsub]
  · intro j _ hj
    rw [iter_pderiv, monomial_mul]
    have : (Finsupp.single j d : Fin n →₀ ℕ) i = 0 := by
      simp [Finsupp.single_apply, Ne.symm hj]
    rw [this, Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h


theorem pigeon {n e l : ℕ} (hn : 0 < n) (hl : (n - 1) * (e - 1) ≤ l) (a : Fin n →₀ ℕ)
    (ha : a.degree = e + l) : ∃ i, e ≤ a i := by
  by_contra hcon
  push_neg at hcon
  have hsum : ∑ i, a i ≤ ∑ _i : Fin n, (e - 1) :=
    Finset.sum_le_sum fun i _ => by have := hcon i; omega
  rw [Finsupp.degree_eq_sum] at ha
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rcases Nat.eq_zero_or_pos e with he | he
  · have := hcon ⟨0, hn⟩; omega
  · obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    simp only [Nat.add_sub_cancel] at hl
    have : (n' + 1) * (e - 1) = n' * (e - 1) + (e - 1) := by ring
    omega

theorem col_fermat (n d k l : ℕ) (hk : 1 ≤ k) (hkd : k ≤ d) (hn : 0 < n)
    (hl : (n - 1) * (d - k - 1) ≤ l) (a : Exp n (d - k + l)) :
    Pi.single a 1 ∈ Submodule.span ℂ (Set.range (matrix n d k l (cF n d)).col) := by
  obtain ⟨i, hi⟩ := pigeon (e := d - k) hn hl a.val ((mem_exp _).mp a.property)
  have hmle : Finsupp.single i (d - k) ≤ a.val := by
    intro j
    simp only [Finsupp.single_apply]
    split_ifs with h
    · subst h; exact hi
    · exact Nat.zero_le _
  set m : Fin n →₀ ℕ := a.val - Finsupp.single i (d - k) with hm
  have hma : m + Finsupp.single i (d - k) = a.val := tsub_add_cancel_of_le hmle
  have hmdeg : m.degree = l := by
    have h1 := (mem_exp a.val).mp a.property
    rw [← hma, map_add, Finsupp.degree_single] at h1
    omega
  have hmem : m ∈ (univ : Finset (Fin n)).finsuppAntidiag l := (mem_exp m).mpr hmdeg
  set b : Column n k l := ((fun _ => i), ⟨m, hmem⟩) with hb
  have hcol : (matrix n d k l (cF n d)).col b =
      Phi n (d - k + l) (shifted b (ofCoeffs n d (cF n d))) := by
    funext a'; rfl
  have hne : ((d.descFactorial k : ℕ) : ℂ) ≠ 0 := by
    have : d.descFactorial k ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  have hsh := shifted_fermat n d k l hk hkd i ⟨m, hmem⟩
  have hPhi : (matrix n d k l (cF n d)).col b = ((d.descFactorial k : ℕ) : ℂ) • Pi.single a 1 := by
    rw [hcol, hb, hsh]
    simp only
    rw [hma]
    funext a'
    simp only [Phi_apply, coeff_monomial, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases h : a = a'
    · subst h; simp
    · have : ¬ a.val = a'.val := fun h' => h (Subtype.ext h')
      have h2 : ¬ a' = a := fun h' => h h'.symm
      simp [this, h, h2]
  have : Pi.single a (1 : ℂ) = ((d.descFactorial k : ℕ) : ℂ)⁻¹ • (matrix n d k l (cF n d)).col b := by
    rw [hPhi, smul_smul, inv_mul_cancel₀ hne, one_smul]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)


theorem card_exp (n D : ℕ) : Fintype.card (Exp n D) = (n + D - 1).choose D := by
  rw [Fintype.card_coe]
  simpa using Finset.card_finsuppAntidiag_nat_eq_choose (s := (Finset.univ : Finset (Fin n))) D

theorem part4 (n d k l : ℕ) (hn : 0 < n) (hk : 0 < k) (hkd : k ≤ d)
    (hl : (n - 1) * (d - k - 1) ≤ l) :
    answer n d k l = (n + (d - k + l) - 1).choose (d - k + l) := by
  rw [← card_exp]
  apply le_antisymm
  · apply Finset.sup_le
    intro x _
    exact Matrix.rank_le_card_height _
  · have h1 : (matrix n d k l (cF n d)).rank = Fintype.card (Exp n (d - k + l)) := by
      rw [Matrix.rank_eq_finrank_span_cols]
      have htop : Submodule.span ℂ (Set.range (matrix n d k l (cF n d)).col) = ⊤ := by
        rw [eq_top_iff]
        intro v _
        have : v = ∑ a, v a • (Pi.single a (1 : ℂ) : Exp n (d - k + l) → ℂ) := by
          funext a'
          simp [Finset.sum_apply, Pi.single_apply]
        rw [this]
        exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (col_fermat n d k l hk hkd hn hl a)
      rw [htop]
      simp
    rw [← h1]
    exact rank_le_grid (entry n d k l) (bound n d k l) (hB n d k l) (cF n d)

end concrete

end OMA.P112232

theorem OMA.solution : type_of% @OMA.S_mo_112232.main := by
  intro n d k l
  exact ⟨OMA.P112232.part1 n d k l, OMA.P112232.part2 n d k l, OMA.P112232.part3 n d,
    fun hn hk hkd hl => OMA.P112232.part4 n d k l hn hk hkd hl⟩
