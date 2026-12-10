import OMAStatements.S_mo_150536
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic

/-!
# Proof of MathOverflow 150536: Global sections of a non-reduced projective scheme

We prove all four parts of `OMA.S_mo_150536.main`:
1. Pointwise coefficient formulas for `Polynomial.toLaurentAlg`, `invChartMap`, and
   `twistChartMap`, yielding explicit linear equivalences for `H0P1 k m` and `H1P1 k m`
   and their exact `Module.finrank` for all `m : ℤ`.
2. Explicit linear equivalence `RibbonGlobalSections k m ≃ₗ[k] (H0P1 k 0 × H0P1 k m)`, exact
   dimension `if m < 0 then 1 else (m + 2).toNat`, and the reducedness dichotomy
   `IsReduced (RibbonGlobalSections k m) ↔ m < 0`.
3. General exact-sequence criterion and exact formula for `C = 2ℓ + C'` on a smooth degree-`d`
   surface via rank-nullity and Part (1).
4. Concrete degree-`d` homogeneous surface `X_d = V₊(x₂ x₀^(d-1) - x₃ x₁^(d-1)) ⊂ ℙ³_k`:
   homogeneity, containment of `ℓ = V₊(x₂, x₃)`, smoothness along `ℓ`, and the `d = 1` vs
   `d ≥ 2` global-section dichotomy.
-/

namespace OMA.P_mo_150536

open OMA.S_mo_150536 Polynomial LaurentPolynomial

/-! ### Section 1: Coefficient formulas for Laurent chart maps -/

private lemma laurent_coeff_C_mul_T {k : Type*} [Field k] (c : k) (m n : ℤ) :
    (LaurentPolynomial.C c * LaurentPolynomial.T m).coeff n = if m = n then c else 0 := by
  rw [← LaurentPolynomial.single_eq_C_mul_T, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]

private lemma toLaurentAlg_coeff {k : Type*} [Field k] (f : Polynomial k) (n : ℤ) :
    (Polynomial.toLaurentAlg f).coeff n = if 0 ≤ n then f.coeff n.toNat else 0 := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j c =>
    rw [Polynomial.toLaurentAlg_apply, Polynomial.toLaurent_C_mul_T,
      laurent_coeff_C_mul_T, Polynomial.coeff_monomial]
    split_ifs <;> (try rfl) <;> omega

private lemma invChartMap_monomial {k : Type*} [Field k] (j : ℕ) (c : k) :
    invChartMap k (Polynomial.monomial j c) =
      LaurentPolynomial.C c * LaurentPolynomial.T (-(j : ℤ)) := by
  rw [invChartMap, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X]
  change LaurentPolynomial.C c * LaurentPolynomial.T (-1 : ℤ) ^ j =
    LaurentPolynomial.C c * LaurentPolynomial.T (-(j : ℤ))
  congr 1
  rw [LaurentPolynomial.T_pow]
  simp

private lemma twistChartMap_monomial {k : Type*} [Field k] (m : ℤ) (j : ℕ) (c : k) :
    twistChartMap k m (Polynomial.monomial j c) =
      LaurentPolynomial.C c * LaurentPolynomial.T (m - (j : ℤ)) := by
  simp only [twistChartMap, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.mulLeft_apply, invChartMap_monomial]
  rw [← mul_assoc, mul_comm (LaurentPolynomial.T m) (LaurentPolynomial.C c), mul_assoc,
    ← LaurentPolynomial.T_add, sub_eq_add_neg]

private lemma twistChartMap_coeff {k : Type*} [Field k] (m : ℤ) (g : Polynomial k) (n : ℤ) :
    (twistChartMap k m g).coeff n = if n ≤ m then g.coeff (m - n).toNat else 0 := by
  induction g using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, ihp, ihq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial j c =>
    rw [twistChartMap_monomial, laurent_coeff_C_mul_T, Polynomial.coeff_monomial]
    split_ifs <;> (try rfl) <;> omega

private lemma invChartMap_eq_twistChartMap_zero {k : Type*} [Field k] (g : Polynomial k) :
    invChartMap k g = twistChartMap k 0 g := by
  simp [twistChartMap, LaurentPolynomial.T_zero]

private lemma cechDiff_coeff {k : Type*} [Field k] (m : ℤ)
    (fg : Polynomial k × Polynomial k) (n : ℤ) :
    (cechDiff k m fg).coeff n =
      (if 0 ≤ n then fg.1.coeff n.toNat else 0) -
        (if n ≤ m then fg.2.coeff (m - n).toNat else 0) := by
  simp only [cechDiff, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
    LinearMap.fst_apply, LinearMap.snd_apply, AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply,
    toLaurentAlg_coeff, twistChartMap_coeff]

private lemma mem_H0P1_iff {k : Type*} [Field k] (m : ℤ) (fg : Polynomial k × Polynomial k) :
    fg ∈ H0P1 k m ↔
      ∀ n : ℤ, (if 0 ≤ n then fg.1.coeff n.toNat else 0) =
        (if n ≤ m then fg.2.coeff (m - n).toNat else 0) := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h n
    have hn := congrArg (fun p : LaurentPolynomial k => p.coeff n) h
    rw [cechDiff_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_eq_zero] at hn
    exact hn
  · intro h
    ext n
    rw [cechDiff_coeff, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, sub_eq_zero]
    exact h n

/-! ### Section 2: Part (1) — Exact Čech cohomology `H0P1` and `H1P1` -/

private lemma h0P1_subsingleton_of_neg {k : Type*} [Field k] {m : ℤ} (hm : m < 0) :
    Subsingleton (H0P1 k m) := by
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext ?_⟩
  have hzero : ∀ fg ∈ H0P1 k m, fg = 0 := by
    intro fg hfg
    rw [mem_H0P1_iff] at hfg
    apply Prod.ext
    · ext j
      have h := hfg (j : ℤ)
      have h1 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
      have h2 : ¬ ((j : ℤ) ≤ m) := by omega
      simp [h1, h2] at h
      exact h
    · ext j
      have h := hfg (m - (j : ℤ))
      have h1 : ¬ ((0 : ℤ) ≤ m - (j : ℤ)) := by omega
      have h2 : m - (j : ℤ) ≤ m := by omega
      have h3 : (m - (m - (j : ℤ))).toNat = j := by omega
      rw [if_neg h1, if_pos h2, h3] at h
      exact h.symm
  change a = b
  rw [hzero a ha, hzero b hb]

private noncomputable def h0P1EquivFin {k : Type*} [Field k] {m : ℤ} (hm : 0 ≤ m) :
    H0P1 k m ≃ₗ[k] (Fin (m + 1).toNat → k) := by
  let M : ℕ := m.toNat
  have hM : (M : ℤ) = m := Int.toNat_of_nonneg hm
  have hM1 : (m + 1).toNat = M + 1 := by omega
  let invFun : (Fin (m + 1).toNat → k) → H0P1 k m := fun v =>
    ⟨(∑ i : Fin (m + 1).toNat, Polynomial.monomial i.1 (v i),
      ∑ i : Fin (m + 1).toNat, Polynomial.monomial (M - i.1) (v i)), by
      rw [mem_H0P1_iff]
      intro n
      simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      split_ifs with h1 h2
      · apply Finset.sum_congr rfl
        intro i _
        have hi : i.1 ≤ M := by omega
        split_ifs <;> (try rfl) <;> omega
      · apply Finset.sum_eq_zero
        intro i _
        have hi : i.1 ≤ M := by omega
        split_ifs with ha
        · omega
        · rfl
      · symm
        apply Finset.sum_eq_zero
        intro i _
        have hi : i.1 ≤ M := by omega
        split_ifs with hb
        · omega
        · rfl
      · rfl⟩
  refine
    { toFun := fun x i => x.1.1.coeff i.1
      invFun := invFun
      map_add' := fun x y => by ext i; exact Polynomial.coeff_add _ _ _
      map_smul' := fun c x => by ext i; exact Polynomial.coeff_smul _ _ _
      left_inv := fun x => by
        apply Subtype.ext
        have hx := (mem_H0P1_iff m x.1).mp x.2
        apply Prod.ext
        · apply Polynomial.ext
          intro j
          change (∑ i : Fin (m + 1).toNat, Polynomial.monomial i.1 (x.1.1.coeff i.1)).coeff j =
            x.1.1.coeff j
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial]
          by_cases hj : j < (m + 1).toNat
          · rw [Finset.sum_eq_single ⟨j, hj⟩]
            · simp
            · intro i _ hij
              have hne : i.1 ≠ j := fun h => hij (Fin.ext h)
              simp [hne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · rw [Finset.sum_eq_zero]
            · have h := hx (j : ℤ)
              have h1 : (0 : ℤ) ≤ (j : ℤ) := Int.natCast_nonneg j
              have h2 : ¬ ((j : ℤ) ≤ m) := by omega
              rw [if_pos h1, if_neg h2, Int.toNat_natCast] at h
              exact h.symm
            · intro i _
              have hne : i.1 ≠ j := by omega
              simp [hne]
        · apply Polynomial.ext
          intro j
          change (∑ i : Fin (m + 1).toNat,
              Polynomial.monomial (M - i.1) (x.1.1.coeff i.1)).coeff j = x.1.2.coeff j
          rw [Polynomial.finsetSum_coeff]
          simp only [Polynomial.coeff_monomial]
          by_cases hj : j ≤ M
          · have hMj : M - j < (m + 1).toNat := by omega
            rw [Finset.sum_eq_single ⟨M - j, hMj⟩]
            · have heq : M - (M - j) = j := by omega
              simp only [heq, ↓reduceIte]
              have h := hx ((M - j : ℕ) : ℤ)
              have h1 : (0 : ℤ) ≤ ((M - j : ℕ) : ℤ) := Int.natCast_nonneg _
              have h2 : ((M - j : ℕ) : ℤ) ≤ m := by omega
              have h3 : (m - ((M - j : ℕ) : ℤ)).toNat = j := by omega
              rw [if_pos h1, if_pos h2, Int.toNat_natCast, h3] at h
              exact h
            · intro i _ hij
              have hi : i.1 ≤ M := by omega
              have hne : M - i.1 ≠ j := by
                intro heq
                apply hij
                apply Fin.ext
                dsimp
                omega
              simp [hne]
            · intro hmem
              exact absurd (Finset.mem_univ _) hmem
          · rw [Finset.sum_eq_zero]
            · have h := hx (m - (j : ℤ))
              have h1 : ¬ ((0 : ℤ) ≤ m - (j : ℤ)) := by omega
              have h2 : m - (j : ℤ) ≤ m := by omega
              have h3 : (m - (m - (j : ℤ))).toNat = j := by omega
              rw [if_neg h1, if_pos h2, h3] at h
              exact h
            · intro i _
              have hne : M - i.1 ≠ j := by omega
              simp [hne]
      right_inv := fun v => by
        ext i
        change (∑ j : Fin (m + 1).toNat, Polynomial.monomial j.1 (v j)).coeff i.1 = v i
        rw [Polynomial.finsetSum_coeff]
        simp only [Polynomial.coeff_monomial]
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          simp [Fin.ext_iff.not.mp hji]
        · intro hi
          exact absurd (Finset.mem_univ i) hi }

private lemma finrank_H0P1 (k : Type) [Field k] (m : ℤ) :
    Module.finrank k (H0P1 k m) = if m < 0 then 0 else (m + 1).toNat := by
  split_ifs with hm
  · have : Subsingleton (H0P1 k m) := h0P1_subsingleton_of_neg hm
    exact Module.finrank_zero_of_subsingleton
  · push Not at hm
    rw [(h0P1EquivFin (k := k) hm).finrank_eq, Module.finrank_pi, Fintype.card_fin]

private lemma single_mem_range_cechDiff_of_nonneg {k : Type*} [Field k] (m : ℤ)
    {n : ℤ} (hn : 0 ≤ n) (c : k) :
    AddMonoidAlgebra.single n c ∈ LinearMap.range (cechDiff k m) := by
  refine ⟨(Polynomial.monomial n.toNat c, 0), ?_⟩
  ext r
  rw [cechDiff_coeff, Polynomial.coeff_zero, ite_self, sub_zero, Polynomial.coeff_monomial,
    AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> (try rfl) <;> omega

private lemma single_mem_range_cechDiff_of_le {k : Type*} [Field k] (m : ℤ)
    {n : ℤ} (hn : n ≤ m) (c : k) :
    AddMonoidAlgebra.single n c ∈ LinearMap.range (cechDiff k m) := by
  refine ⟨(0, -Polynomial.monomial (m - n).toNat c), ?_⟩
  ext r
  rw [cechDiff_coeff, Polynomial.coeff_zero, ite_self, zero_sub, Polynomial.coeff_neg,
    Polynomial.coeff_monomial, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
  split_ifs <;> (try simp) <;> omega

private lemma mem_range_cechDiff_iff {k : Type*} [Field k] (m : ℤ) (p : LaurentPolynomial k) :
    p ∈ LinearMap.range (cechDiff k m) ↔ ∀ n : ℤ, m < n → n < 0 → p.coeff n = 0 := by
  constructor
  · rintro ⟨fg, rfl⟩ n h1 h2
    rw [cechDiff_coeff]
    have ha : ¬ (0 ≤ n) := by omega
    have hb : ¬ (n ≤ m) := by omega
    rw [if_neg ha, if_neg hb, sub_self]
  · intro hp
    have hsum : p = ∑ n ∈ p.coeff.support, AddMonoidAlgebra.single n (p.coeff n) := by
      ext r
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      by_cases hr : r ∈ p.coeff.support
      · rw [Finset.sum_eq_single r]
        · simp
        · intro n _ hnr
          simp [hnr]
        · intro h
          exact absurd hr h
      · rw [Finset.sum_eq_zero]
        · exact Finsupp.notMem_support_iff.mp hr
        · intro n hn
          have hnr : n ≠ r := fun h => hr (h ▸ hn)
          simp [hnr]
    rw [hsum]
    apply Submodule.sum_mem
    intro n hn
    by_cases h1 : 0 ≤ n
    · exact single_mem_range_cechDiff_of_nonneg m h1 (p.coeff n)
    · by_cases h2 : n ≤ m
      · exact single_mem_range_cechDiff_of_le m h2 (p.coeff n)
      · have hp0 : p.coeff n = 0 := hp n (by omega) (by omega)
        exact absurd hp0 (Finsupp.mem_support_iff.mp hn)

private lemma h1P1_subsingleton_of_ge {k : Type*} [Field k] {m : ℤ} (hm : -1 ≤ m) :
    Subsingleton (H1P1 k m) := by
  have htop : LinearMap.range (cechDiff k m) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    rw [mem_range_cechDiff_iff]
    intro n h1 h2
    omega
  refine ⟨fun a b => ?_⟩
  obtain ⟨pa, rfl⟩ := Submodule.Quotient.mk_surjective _ a
  obtain ⟨pb, rfl⟩ := Submodule.Quotient.mk_surjective _ b
  rw [Submodule.Quotient.eq, htop]
  trivial

private lemma finrank_H1P1 (k : Type) [Field k] (m : ℤ) :
    Module.finrank k (H1P1 k m) = if -1 ≤ m then 0 else (-m - 1).toNat := by
  split_ifs with hm
  · have : Subsingleton (H1P1 k m) := h1P1_subsingleton_of_ge hm
    exact Module.finrank_zero_of_subsingleton
  · push Not at hm
    let K : ℕ := (-m - 1).toNat
    have hK : (K : ℤ) = -m - 1 := by omega
    let ev : LaurentPolynomial k →ₗ[k] (Fin K → k) :=
      { toFun := fun p i => p.coeff (-(i.1 + 1 : ℤ))
        map_add' := fun p q => by
          ext i
          rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply]
          rfl
        map_smul' := fun c p => by
          ext i
          rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply]
          rfl }
    have hev_surj : Function.Surjective ev := by
      intro v
      refine ⟨∑ i : Fin K, AddMonoidAlgebra.single (-(i.1 + 1 : ℤ)) (v i), ?_⟩
      ext j
      change (∑ i : Fin K, AddMonoidAlgebra.single (-(i.1 + 1 : ℤ)) (v i)).coeff
        (-(j.1 + 1 : ℤ)) = v j
      rw [AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply]
      simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro i _ hij
        simp [Fin.ext_iff.not.mp hij]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    have hev_ker : LinearMap.ker ev = LinearMap.range (cechDiff k m) := by
      ext p
      rw [LinearMap.mem_ker, mem_range_cechDiff_iff]
      constructor
      · intro h n h1 h2
        have hlt : (-n - 1).toNat < K := by omega
        have hi := congrFun h ⟨(-n - 1).toNat, hlt⟩
        have hidx : -(((-n - 1).toNat : ℤ) + 1) = n := by omega
        change p.coeff (-(((-n - 1).toNat : ℤ) + 1)) = 0 at hi
        rwa [hidx] at hi
      · intro h
        ext i
        exact h (-(i.1 + 1 : ℤ)) (by omega) (by omega)
    have e1 : H1P1 k m ≃ₗ[k] (LaurentPolynomial k ⧸ LinearMap.ker ev) :=
      Submodule.quotEquivOfEq _ _ hev_ker.symm
    have e2 : (LaurentPolynomial k ⧸ LinearMap.ker ev) ≃ₗ[k] (Fin K → k) :=
      ev.quotKerEquivOfSurjective hev_surj
    rw [(e1.trans e2).finrank_eq, Module.finrank_pi, Fintype.card_fin]

/-! ### Section 3: Part (2) — Concrete ribbon global section algebra -/

private noncomputable def ribbonEquivProd (k : Type) [Field k] (m : ℤ) :
    RibbonGlobalSections k m ≃ₗ[k] (H0P1 k 0 × H0P1 k m) := by
  have hmem : ∀ p : DualNumber (Polynomial k) × DualNumber (Polynomial k),
      p ∈ RibbonGlobalSections k m ↔
        (p.1.fst, p.2.fst) ∈ H0P1 k 0 ∧ (p.1.snd, p.2.snd) ∈ H0P1 k m := by
    intro p
    change (Polynomial.toLaurentAlg p.1.fst = invChartMap k p.2.fst ∧
      Polynomial.toLaurentAlg p.1.snd = twistChartMap k m p.2.snd) ↔ _
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    simp only [cechDiff, LinearMap.sub_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply,
      LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero, invChartMap_eq_twistChartMap_zero]
  refine
    { toFun := fun x =>
        (⟨(x.1.1.fst, x.1.2.fst), ((hmem x.1).mp x.2).1⟩,
         ⟨(x.1.1.snd, x.1.2.snd), ((hmem x.1).mp x.2).2⟩)
      invFun := fun y =>
        ⟨(TrivSqZeroExt.inl y.1.1.1 + TrivSqZeroExt.inr y.2.1.1,
          TrivSqZeroExt.inl y.1.1.2 + TrivSqZeroExt.inr y.2.1.2),
         by
          rw [hmem]
          simp [y.1.2, y.2.2]⟩
      map_add' := fun x y => rfl
      map_smul' := fun c x => rfl
      left_inv := fun x => by
        apply Subtype.ext
        apply Prod.ext <;> (apply TrivSqZeroExt.ext <;> simp)
      right_inv := fun y => by
        apply Prod.ext <;> (apply Subtype.ext; apply Prod.ext <;> simp) }

private lemma ribbon_properties (k : Type) [Field k] (m : ℤ) :
    Module.finrank k (RibbonGlobalSections k m) = (if m < 0 then 1 else (m + 2).toNat) ∧
    (Module.finrank k (RibbonGlobalSections k m) ≤ 1 ↔ m < 0) ∧
    (IsReduced (RibbonGlobalSections k m) ↔ m < 0) := by
  have hfin0 : Module.Finite k (H0P1 k 0) :=
    Module.Finite.equiv (h0P1EquivFin (k := k) (le_refl 0)).symm
  have hfinm : Module.Finite k (H0P1 k m) := by
    by_cases hm : m < 0
    · have : Subsingleton (H0P1 k m) := h0P1_subsingleton_of_neg hm
      exact ⟨⟨∅, by ext x; simp [Subsingleton.elim x 0]⟩⟩
    · push Not at hm
      exact Module.Finite.equiv (h0P1EquivFin (k := k) hm).symm
  have hdim : Module.finrank k (RibbonGlobalSections k m) =
      if m < 0 then 1 else (m + 2).toNat := by
    rw [(ribbonEquivProd k m).finrank_eq, Module.finrank_prod, finrank_H0P1 k 0, finrank_H0P1 k m]
    have h00 : ¬ ((0 : ℤ) < 0) := by omega
    rw [if_neg h00]
    split_ifs with hm <;> omega
  refine ⟨hdim, ?_, ?_⟩
  · rw [hdim]
    split_ifs with hm
    · simp [hm]
    · constructor
      · intro hle
        omega
      · intro hlt
        exact absurd hlt hm
  · constructor
    · intro hred
      by_contra hm
      push Not at hm
      let M : ℕ := m.toNat
      have hM : (M : ℤ) = m := Int.toNat_of_nonneg hm
      let ε : DualNumber (Polynomial k) × DualNumber (Polynomial k) :=
        (TrivSqZeroExt.inr 1, TrivSqZeroExt.inr (Polynomial.X ^ M))
      have hε_mem : ε ∈ RibbonGlobalSections k m := by
        refine ⟨?_, ?_⟩
        · simp [ε]
        · simp only [ε, TrivSqZeroExt.snd_inr]
          rw [map_one]
          have hX : (Polynomial.X ^ M : Polynomial k) = Polynomial.monomial M 1 := by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_one, one_mul]
          rw [hX, twistChartMap_monomial, hM, sub_self, map_one, one_mul,
            LaurentPolynomial.T_zero]
      have hε_nil : IsNilpotent (⟨ε, hε_mem⟩ : RibbonGlobalSections k m) := by
        refine ⟨2, ?_⟩
        apply Subtype.ext
        change ε ^ 2 = 0
        rw [sq]
        apply Prod.ext <;>
        · apply TrivSqZeroExt.ext
          · simp [ε]
          · simp [ε]
      have hε_zero : (⟨ε, hε_mem⟩ : RibbonGlobalSections k m) = 0 :=
        IsReduced.eq_zero _ hε_nil
      have h10 : (1 : Polynomial k) = 0 := by
        have h := congrArg (fun x : RibbonGlobalSections k m => x.1.1.snd) hε_zero
        simp [ε] at h
      exact one_ne_zero h10
    · intro hm
      refine ⟨fun x hx => ?_⟩
      have hsub : Subsingleton (H0P1 k m) := h0P1_subsingleton_of_neg hm
      have hsnd : (x.1.1.snd, x.1.2.snd) = 0 := by
        have hmem_snd : (x.1.1.snd, x.1.2.snd) ∈ H0P1 k m := by
          rw [LinearMap.mem_ker]
          simp only [cechDiff, LinearMap.sub_apply, LinearMap.comp_apply,
            AlgHom.toLinearMap_apply, LinearMap.fst_apply, LinearMap.snd_apply, sub_eq_zero]
          exact x.2.2
        have h0 := Subsingleton.elim (⟨(x.1.1.snd, x.1.2.snd), hmem_snd⟩ : H0P1 k m) 0
        exact congrArg Subtype.val h0
      have hsnd1 : x.1.1.snd = 0 := congrArg Prod.fst hsnd
      have hsnd2 : x.1.2.snd = 0 := congrArg Prod.snd hsnd
      obtain ⟨n, hn⟩ := hx
      have hfst1 : x.1.1.fst ^ n = 0 := by
        have h1 := congrArg (fun y : RibbonGlobalSections k m => y.1.1.fst) hn
        have hpow : ∀ r : ℕ, (x ^ r).1.1.fst = x.1.1.fst ^ r := by
          intro r
          induction r with
          | zero => rfl
          | succ r ih =>
            rw [pow_succ, pow_succ]
            change (x ^ r).1.1.fst * x.1.1.fst = _
            rw [ih]
        rw [hpow n] at h1
        exact h1
      have hfst2 : x.1.2.fst ^ n = 0 := by
        have h2 := congrArg (fun y : RibbonGlobalSections k m => y.1.2.fst) hn
        have hpow : ∀ r : ℕ, (x ^ r).1.2.fst = x.1.2.fst ^ r := by
          intro r
          induction r with
          | zero => rfl
          | succ r ih =>
            rw [pow_succ, pow_succ]
            change (x ^ r).1.2.fst * x.1.2.fst = _
            rw [ih]
        rw [hpow n] at h2
        exact h2
      have hx1 : x.1.1.fst = 0 := eq_zero_of_pow_eq_zero hfst1
      have hx2 : x.1.2.fst = 0 := eq_zero_of_pow_eq_zero hfst2
      apply Subtype.ext
      apply Prod.ext
      · apply TrivSqZeroExt.ext <;> simp [hx1, hsnd1]
      · apply TrivSqZeroExt.ext <;> simp [hx2, hsnd2]

/-! ### Section 4: Part (3) — General exact-sequence criterion for `C = 2ℓ + C'` -/

private lemma exact_seq_criterion (k : Type) [Field k] (d r : ℕ) (hd : 1 ≤ d)
    (V_C V_red : Type) [AddCommGroup V_C] [Module k V_C] [Module.Finite k V_C]
    [AddCommGroup V_red] [Module k V_red] [Module.Finite k V_red]
    (ι : H0P1 k ((d : ℤ) - 2 - (r : ℤ)) →ₗ[k] V_C)
    (ρ : V_C →ₗ[k] V_red)
    (δ : V_red →ₗ[k] H1P1 k ((d : ℤ) - 2 - (r : ℤ)))
    (hι : Function.Injective ι)
    (hker_ρ : LinearMap.ker ρ = LinearMap.range ι)
    (hker_δ : LinearMap.ker δ = LinearMap.range ρ) :
    (d - 1 ≤ r → Module.finrank k V_C ≤ Module.finrank k V_red) ∧
    (r ≤ d - 1 →
      Function.Surjective ρ ∧
      Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r)) ∧
    (Module.finrank k V_red = 1 → r ≤ d - 1 →
      (Module.finrank k V_C ≤ 1 ↔ r = d - 1)) := by
  let m : ℤ := (d : ℤ) - 2 - (r : ℤ)
  have hrn : Module.finrank k (LinearMap.range ρ) +
      Module.finrank k (H0P1 k m) = Module.finrank k V_C := by
    have h1 := Submodule.finrank_quotient_add_finrank (LinearMap.ker ρ)
    rw [ρ.quotKerEquivRange.finrank_eq, hker_ρ, LinearMap.finrank_range_of_inj hι] at h1
    exact h1
  have hpart1 : d - 1 ≤ r → Module.finrank k V_C ≤ Module.finrank k V_red := by
    intro hr
    have hm : m < 0 := by omega
    have h0 : Module.finrank k (H0P1 k m) = 0 := by
      rw [finrank_H0P1 k m, if_pos hm]
    rw [← hrn, h0, add_zero]
    exact Submodule.finrank_le (LinearMap.range ρ)
  have hpart2 : r ≤ d - 1 →
      Function.Surjective ρ ∧
      Module.finrank k V_C = Module.finrank k V_red + (d - 1 - r) := by
    intro hr
    have hm : -1 ≤ m := by omega
    have hsub : Subsingleton (H1P1 k m) := h1P1_subsingleton_of_ge hm
    have hsurj : Function.Surjective ρ := by
      rw [← LinearMap.range_eq_top, ← hker_δ, LinearMap.ker_eq_top]
      ext v
      exact Subsingleton.elim _ _
    refine ⟨hsurj, ?_⟩
    have hrange_dim : Module.finrank k (LinearMap.range ρ) = Module.finrank k V_red := by
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top]
    rw [← hrn, hrange_dim, finrank_H0P1 k m]
    split_ifs with hm0
    · omega
    · omega
  refine ⟨hpart1, hpart2, ?_⟩
  intro hred1 hr
  rw [(hpart2 hr).2, hred1]
  omega

/-! ### Section 5: Part (4) — Concrete smooth surface `X_d = V₊(x₂ x₀^(d-1) - x₃ x₁^(d-1))` -/

private lemma witness_surface_family (k : Type) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    MvPolynomial.IsHomogeneous (surfacePoly k d) d ∧
    (∀ a b : k, MvPolynomial.eval ![a, b, 0, 0] (surfacePoly k d) = 0) ∧
    (∀ a b : k, (a ≠ 0 ∨ b ≠ 0) →
      MvPolynomial.eval ![a, b, 0, 0] (MvPolynomial.pderiv 2 (surfacePoly k d)) ≠ 0 ∨
      MvPolynomial.eval ![a, b, 0, 0] (MvPolynomial.pderiv 3 (surfacePoly k d)) ≠ 0) ∧
    Module.finrank k (RibbonGlobalSections k ((1 : ℤ) - 2)) = 1 ∧
    Module.finrank k (RibbonGlobalSections k ((2 : ℤ) - 2)) = 2 ∧
    (2 ≤ d →
      Module.finrank k (RibbonGlobalSections k ((d : ℤ) - 2)) = d ∧
      ¬ IsReduced (RibbonGlobalSections k ((d : ℤ) - 2))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Homogeneity of degree `d`
    have h1 : MvPolynomial.IsHomogeneous (MvPolynomial.X 2 * MvPolynomial.X 0 ^ (d - 1) :
        MvPolynomial (Fin 4) k) d := by
      have hmul := (MvPolynomial.isHomogeneous_X k (2 : Fin 4)).mul
        ((MvPolynomial.isHomogeneous_X k (0 : Fin 4)).pow (d - 1))
      have hdeg : 1 + 1 * (d - 1) = d := by omega
      rwa [hdeg] at hmul
    have h2 : MvPolynomial.IsHomogeneous (MvPolynomial.X 3 * MvPolynomial.X 1 ^ (d - 1) :
        MvPolynomial (Fin 4) k) d := by
      have hmul := (MvPolynomial.isHomogeneous_X k (3 : Fin 4)).mul
        ((MvPolynomial.isHomogeneous_X k (1 : Fin 4)).pow (d - 1))
      have hdeg : 1 + 1 * (d - 1) = d := by omega
      rwa [hdeg] at hmul
    exact h1.sub h2
  · -- Vanishing along `ℓ = V₊(x₂, x₃)`
    intro a b
    simp [surfacePoly]
  · -- Smoothness along `ℓ` via explicit partial derivatives `∂F/∂x₂ = x₀^(d-1)`, `∂F/∂x₃ = -x₁^(d-1)`
    intro a b hab
    have hp2 : MvPolynomial.pderiv (2 : Fin 4) (surfacePoly k d) =
        MvPolynomial.X 0 ^ (d - 1) := by
      simp [surfacePoly]
    have hp3 : MvPolynomial.pderiv (3 : Fin 4) (surfacePoly k d) =
        -(MvPolynomial.X 1 ^ (d - 1)) := by
      simp [surfacePoly]
    rw [hp2, hp3]
    rcases hab with ha | hb
    · left
      simp [pow_ne_zero (d - 1) ha]
    · right
      simp [pow_ne_zero (d - 1) hb]
  · -- `d = 1`
    have h := (ribbon_properties k ((1 : ℤ) - 2)).1
    norm_num at h
    exact h
  · -- `d = 2`
    have h := (ribbon_properties k ((2 : ℤ) - 2)).1
    norm_num at h
    exact h
  · -- `d ≥ 2`
    intro hd2
    have h := ribbon_properties k ((d : ℤ) - 2)
    have hge : ¬ ((d : ℤ) - 2 < 0) := by omega
    refine ⟨?_, ?_⟩
    · rw [h.1, if_neg hge]
      omega
    · rw [h.2.2]
      exact hge

end OMA.P_mo_150536

theorem OMA.solution : type_of% @OMA.S_mo_150536.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k _ m
    exact ⟨OMA.P_mo_150536.finrank_H0P1 k m,
      OMA.P_mo_150536.finrank_H1P1 k m,
      OMA.P_mo_150536.h0P1_subsingleton_of_neg,
      OMA.P_mo_150536.h1P1_subsingleton_of_ge⟩
  · intro k _ m
    exact OMA.P_mo_150536.ribbon_properties k m
  · intro k _ d r hd V_C V_red _ _ _ _ _ _ ι ρ δ hι hker_ρ hker_δ
    exact OMA.P_mo_150536.exact_seq_criterion k d r hd V_C V_red ι ρ δ hι hker_ρ hker_δ
  · intro k _ d hd
    exact OMA.P_mo_150536.witness_surface_family k d hd
