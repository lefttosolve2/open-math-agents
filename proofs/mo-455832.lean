import OMAStatements.S_mo_455832
import Mathlib

namespace OMA.X_mo_455832

open OMA.S_mo_455832

lemma aeval_prod {K S : Type*} [Field K] [CommRing S] [Algebra K S] {n : ℕ} (c : K)
    (a : Fin n → K) (x : S) :
    Polynomial.aeval x (Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (a i))) =
      algebraMap K S c * ∏ i, (x - algebraMap K S (a i)) := by
  simp [map_prod]

/-- `c * ∏ (X - a_i)` with distinct `a_i` and `c ≠ 0` lies in `E`. -/
lemma memE {K : Type*} [Field K] (n : ℕ) (Gs : Subgroup (Equiv.Perm (Fin n))) (c : K)
    (hc : c ≠ 0) (a : Fin n → K) (ha : Function.Injective a) :
    (Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (a i))) ∈ E K n Gs := by
  set p := Polynomial.C c * ∏ i, (Polynomial.X - Polynomial.C (a i)) with hpdef
  have hprod : (∏ i, (Polynomial.X - Polynomial.C (a i))).natDegree = n := by
    rw [Polynomial.natDegree_finset_prod_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]
  have hdeg : p.natDegree = n := by rw [hpdef, Polynomial.natDegree_C_mul hc, hprod]
  have hsep : p.Separable := by
    rw [hpdef]
    refine Polynomial.Separable.mul ((Polynomial.separable_C c).2 (isUnit_iff_ne_zero.2 hc))
      (Polynomial.separable_prod_X_sub_C_iff.2 ha) ?_
    exact ⟨Polynomial.C c⁻¹, 0, by
      rw [zero_mul, add_zero, ← Polynomial.C_mul, inv_mul_cancel₀ hc, Polynomial.C_1]⟩
  have hp0 : p ≠ 0 := by
    rw [hpdef]
    exact mul_ne_zero (Polynomial.C_ne_zero.2 hc)
      (Polynomial.monic_prod_of_monic _ _ (fun i _ => Polynomial.monic_X_sub_C (a i))).ne_zero
  refine ⟨hdeg, hsep, ?_⟩
  let SF := p.SplittingField
  have hmem : ∀ i, algebraMap K SF (a i) ∈ p.rootSet SF := by
    intro i
    rw [Polynomial.mem_rootSet]
    refine ⟨hp0, ?_⟩
    have h := aeval_prod (S := SF) c a (algebraMap K SF (a i))
    refine h.trans ?_
    apply mul_eq_zero_of_right
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
  let r0 : Fin n → p.rootSet SF := fun i => ⟨algebraMap K SF (a i), hmem i⟩
  have hinj : Function.Injective r0 := by
    intro i j hij
    apply ha
    have := congrArg Subtype.val hij
    exact (algebraMap K SF).injective this
  have hsurj : Function.Surjective r0 := by
    rintro ⟨x, hx⟩
    rw [Polynomial.mem_rootSet] at hx
    obtain ⟨-, hx⟩ := hx
    rw [show Polynomial.aeval x p = _ from aeval_prod (S := SF) c a x] at hx
    rcases mul_eq_zero.1 hx with h | h
    · exact absurd ((map_eq_zero_iff _ (algebraMap K SF).injective).1 h) hc
    · obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.1 h
      refine ⟨i, Subtype.ext ?_⟩
      simp only [map_sub, Polynomial.aeval_X, Polynomial.aeval_C, sub_eq_zero] at hi
      exact hi.symm
  refine ⟨Equiv.ofBijective r0 ⟨hinj, hsurj⟩, fun σ => ⟨1, Gs.one_mem, fun i => ?_⟩⟩
  simp only [Equiv.ofBijective_apply, Equiv.Perm.coe_one, id, r0]
  exact σ.commutes (a i)

/-- The generic polynomial `c * ∏ (X - a_i)` with coefficients in `K[c, a]`. -/
noncomputable def Q (K : Type*) [Field K] (n : ℕ) : Polynomial (MvPolynomial (Option (Fin n)) K) :=
  Polynomial.C (MvPolynomial.X none) *
    ∏ i : Fin n, (Polynomial.X - Polynomial.C (MvPolynomial.X (some i)))

lemma Q_map {K L : Type*} [Field K] [Field L] [Algebra K L] (n : ℕ) (v : Option (Fin n) → L) :
    (Q K n).map (MvPolynomial.aeval v : MvPolynomial (Option (Fin n)) K →ₐ[K] L).toRingHom =
      Polynomial.C (v none) * ∏ i : Fin n, (Polynomial.X - Polynomial.C (v (some i))) := by
  simp [Q, Polynomial.map_prod]

lemma eval_G {K L : Type*} [Field K] [Field L] [Algebra K L] (n : ℕ)
    (F : MvPolynomial (Fin (n + 1)) K) (v : Option (Fin n) → L) :
    MvPolynomial.aeval v (MvPolynomial.aeval (fun j : Fin (n + 1) => (Q K n).coeff j) F) =
      MvPolynomial.aeval (fun j : Fin (n + 1) =>
        (Polynomial.C (v none) * ∏ i : Fin n,
          (Polynomial.X - Polynomial.C (v (some i)))).coeff j) F := by
  rw [← Q_map (K := K) n v]
  have := congrArg (fun φ : MvPolynomial (Fin (n + 1)) K →ₐ[K] L => φ F)
    (MvPolynomial.comp_aeval (R := K) (fun j : Fin (n + 1) => (Q K n).coeff j)
      (MvPolynomial.aeval v))
  simp only [AlgHom.comp_apply] at this
  rw [this]
  congr 2
  funext j
  rw [Polynomial.coeff_map]
  rfl

end OMA.X_mo_455832

open OMA.X_mo_455832 OMA.S_mo_455832 in
theorem OMA.solution : type_of% @OMA.S_mo_455832.main := by
  intro K _ _ n Gs F hF
  set Gp := MvPolynomial.aeval (fun j : Fin (n + 1) => (Q K n).coeff j) F with hGp
  -- the discriminant-type factor
  let Dp : MvPolynomial (Option (Fin n)) K := MvPolynomial.X none *
    ∏ q ∈ (Finset.univ.filter fun q : Fin n × Fin n => q.1 < q.2),
      (MvPolynomial.X (some q.1) - MvPolynomial.X (some q.2))
  have hD0 : Dp ≠ 0 := by
    refine mul_ne_zero (MvPolynomial.X_ne_zero _) ?_
    rw [Finset.prod_ne_zero_iff]
    intro q hq
    rw [Finset.mem_filter] at hq
    rw [sub_ne_zero]
    intro h
    have := MvPolynomial.X_injective h
    simp only [Option.some.injEq] at this
    exact absurd this hq.2.ne
  have hGD : Gp * Dp = 0 := by
    apply MvPolynomial.funext
    intro v
    rw [map_zero, map_mul]
    by_cases hv : MvPolynomial.eval v Dp = 0
    · rw [hv, mul_zero]
    · have hc : v none ≠ 0 := by
        intro h0
        apply hv
        simp [Dp, h0]
      have ha : Function.Injective (fun i => v (some i)) := by
        intro i j hij
        by_contra hne
        apply hv
        simp only [Dp, map_mul, MvPolynomial.eval_X, map_prod, map_sub]
        apply mul_eq_zero_of_right
        rcases lt_or_gt_of_ne hne with h | h
        · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (i, j), h⟩)
            (sub_eq_zero.2 hij)
        · exact Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ (j, i), h⟩)
            (sub_eq_zero.2 hij.symm)
      have hE := hF _ (memE n Gs (v none) hc (fun i => v (some i)) ha)
      have h1 : MvPolynomial.eval v Gp = 0 := (eval_G (L := K) n F v).trans hE
      rw [h1, zero_mul]
  have hG : Gp = 0 := (mul_eq_zero.1 hGD).resolve_right hD0
  -- pass to the algebraic closure
  set Lc := AlgebraicClosure K
  have hvan : ∀ p : Fin (n + 1) → Lc, p (Fin.last n) ≠ 0 →
      MvPolynomial.aeval p F = 0 := by
    intro p hpn
    let q : Polynomial Lc := ∑ j : Fin (n + 1), Polynomial.monomial (j : ℕ) (p j)
    have hq : ∀ m : ℕ, q.coeff m = if h : m < n + 1 then p ⟨m, h⟩ else 0 := by
      intro m
      simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      split_ifs with h
      · rw [Finset.sum_eq_single ⟨m, h⟩]
        · simp
        · intro b _ hb
          rw [if_neg]
          intro hbm
          exact hb (Fin.ext hbm)
        · simp
      · apply Finset.sum_eq_zero
        intro b _
        rw [if_neg]
        intro hbm
        exact h (hbm ▸ b.isLt)
    have hqn : q.coeff n = p (Fin.last n) := by
      rw [hq, dif_pos (Nat.lt_succ_self n)]
      rfl
    have hdeg : q.natDegree = n := by
      apply Polynomial.natDegree_eq_of_le_of_coeff_ne_zero
      · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
        intro m hm
        rw [hq, dif_neg]
        have : n < m := by exact_mod_cast hm
        omega
      · rw [hqn]
        exact hpn
    have hlc : q.leadingCoeff = p (Fin.last n) := by
      rw [Polynomial.leadingCoeff, hdeg, hqn]
    have hfac := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C
      (IsAlgClosed.card_roots_eq_natDegree (p := q))
    set l := q.roots.toList with hldef
    have hl : l.length = n := by
      rw [hldef, Multiset.length_toList, IsAlgClosed.card_roots_eq_natDegree, hdeg]
    let b : Fin n → Lc := fun i => l.get (Fin.cast hl.symm i)
    have hprod : (q.roots.map fun a => Polynomial.X - Polynomial.C a).prod =
        ∏ i : Fin n, (Polynomial.X - Polynomial.C (b i)) := by
      rw [← Multiset.coe_toList q.roots, Multiset.map_coe, Multiset.prod_coe, ← hldef]
      rw [Fin.prod_congr' (fun i : Fin l.length => Polynomial.X - Polynomial.C (l.get i)) hl.symm]
      rw [← List.prod_ofFn]
      congr 1
      conv_lhs => rw [← List.ofFn_get l]
      rw [List.map_ofFn]
      rfl
    let v : Option (Fin n) → Lc := fun o => match o with
      | none => p (Fin.last n)
      | some i => b i
    have hqv : Polynomial.C (v none) * ∏ i : Fin n,
        (Polynomial.X - Polynomial.C (v (some i))) = q := by
      simp only [v]
      rw [← hprod, ← hlc]
      exact hfac
    have := eval_G (L := Lc) n F v
    rw [← hGp, hG, map_zero, hqv] at this
    have hcoef : (fun j : Fin (n + 1) => q.coeff j) = p := by
      funext j
      rw [hq, dif_pos j.isLt]
    rw [hcoef] at this
    exact this.symm
  have hmap : MvPolynomial.map (algebraMap K Lc) F * MvPolynomial.X (Fin.last n) = 0 := by
    apply MvPolynomial.funext
    intro p
    rw [map_zero, map_mul, MvPolynomial.eval_X]
    by_cases hp : p (Fin.last n) = 0
    · rw [hp, mul_zero]
    · rw [MvPolynomial.eval_map, ← MvPolynomial.aeval_def, hvan p hp, zero_mul]
  have hmap0 : MvPolynomial.map (algebraMap K Lc) F = 0 :=
    (mul_eq_zero.1 hmap).resolve_right (MvPolynomial.X_ne_zero _)
  exact (MvPolynomial.map_injective _ (algebraMap K Lc).injective) (by rw [hmap0, map_zero])
