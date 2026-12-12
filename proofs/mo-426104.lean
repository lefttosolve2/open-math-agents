import OMAStatements.S_mo_426104
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.AlgebraicGeometry.Modules.Tilde
import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor
import Mathlib.CategoryTheory.Sites.EpiMono
import Mathlib.CategoryTheory.Sites.SheafCohomology.MayerVietoris
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Prod
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Flasque
import Mathlib.Topology.Sheaves.MayerVietoris

noncomputable section

namespace MO426104Proof

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace OMA.S_mo_426104

/-- The base algebraically closed field `K = AlgebraicClosure ℚ` of characteristic zero. -/
private def K : Type := AlgebraicClosure ℚ
private instance instFieldK : Field K := inferInstanceAs (Field (AlgebraicClosure ℚ))
private instance instAlgClosedK : IsAlgClosed K :=
    inferInstanceAs (IsAlgClosed (AlgebraicClosure ℚ))
private instance instCharZeroK : CharZero K := inferInstanceAs (CharZero (AlgebraicClosure ℚ))

/-- Laurent polynomials `K[w, w^{-1}]`, the coordinate ring of the affine overlap `U₀ ∩ U₂`. -/
private abbrev L0 : Type := LaurentPolynomial K

private abbrev lcf (p : L0) : ℤ →₀ K := p.coeff
private lemma lcf_add (p q : L0) : lcf (p + q) = lcf p + lcf q := rfl
private lemma lcf_zero : lcf 0 = 0 := rfl
private lemma L0_ext {p q : L0} (h : ∀ m : ℤ, lcf p m = lcf q m) : p = q := by ext m; exact h m

private lemma isUnit_T (m : ℤ) : IsUnit (LaurentPolynomial.T m : L0) :=
  ⟨⟨LaurentPolynomial.T m, LaurentPolynomial.T (-m),
    by rw [← LaurentPolynomial.T_add]; simp,
    by rw [← LaurentPolynomial.T_add]; simp⟩, rfl⟩

private lemma T_pow_eq (m : ℤ) (n : ℕ) :
    (LaurentPolynomial.T m : L0) ^ n = LaurentPolynomial.T ((n : ℤ) * m) :=
  LaurentPolynomial.T_pow m n

private lemma single_T_apply (m k : ℤ) (c : K) :
    (lcf (LaurentPolynomial.C c * LaurentPolynomial.T m)) k = if m = k then c else 0 := by
  change lcf (AddMonoidAlgebra.single 0 c * AddMonoidAlgebra.single m (1 : K)) k = _
  rw [AddMonoidAlgebra.single_mul_single, zero_add, mul_one]
  exact Finsupp.single_apply

/-- The affine cuspidal cubic ring `A₀ = K[w^2, w^3] ⊆ K[w, w^{-1}]`, consisting of all Laurent
polynomials supported on `{0} ∪ {m : ℤ | 2 ≤ m}`. -/
private def A0Sub : Subalgebra K L0 where
  carrier := {p : L0 | ∀ m : ℤ, (lcf p) m ≠ 0 → m = 0 ∨ 2 ≤ m}
  mul_mem' {p q} hp hq m hm := by
    have hmul : (lcf (p * q)) m =
        ∑ a ∈ (lcf p).support, ∑ b ∈ (lcf q).support,
          if a + b = m then (lcf p) a * (lcf q) b else 0 :=
      AddMonoidAlgebra.coeff_mul p q m
    rw [hmul] at hm
    obtain ⟨a, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    obtain ⟨b, _, hne2⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    split_ifs at hne2 with hab
    · have := hp a (left_ne_zero_of_mul hne2); have := hq b (right_ne_zero_of_mul hne2); omega
    · exact absurd rfl hne2
  one_mem' m hm := by
    have h1 : (lcf (1 : L0)) m = if (0 : ℤ) = m then 1 else 0 := by
      simpa using single_T_apply 0 m 1
    rw [h1] at hm; split_ifs at hm with h <;> [exact Or.inl h.symm; exact absurd rfl hm]
  add_mem' {p q} hp hq m hm := by
    simp only [lcf_add, Finsupp.add_apply] at hm
    by_cases h1 : (lcf p) m = 0
    · exact hq m (by rwa [h1, zero_add] at hm)
    · exact hp m h1
  zero_mem' _ hm := absurd rfl hm
  algebraMap_mem' c m hm := by
    have hc : (lcf (algebraMap K L0 c)) m = if (0 : ℤ) = m then c else 0 := by
      simpa using single_T_apply 0 m c
    rw [hc] at hm; split_ifs at hm with h <;> [exact Or.inl h.symm; exact absurd rfl hm]

private abbrev A0 : Type := A0Sub

private lemma T_mem_A0 {m : ℤ} (hm : m = 0 ∨ 2 ≤ m) : (LaurentPolynomial.T m : L0) ∈ A0Sub := by
  intro k hk
  have ht : (lcf (LaurentPolynomial.T m : L0)) k = if m = k then 1 else 0 := by
    simpa only [one_mul, map_one] using single_T_apply m k 1
  rw [ht] at hk; split_ifs at hk with h <;> [exact h ▸ hm; exact absurd rfl hk]

/-- The element `w^3 ∈ A₀` cutting out `U₀₂ ⊆ U₀`, and `w^2 ∈ A₀`. -/
private def w3A0 : A0 := ⟨LaurentPolynomial.T 3, T_mem_A0 (Or.inr (by omega))⟩
private def w2A0 : A0 := ⟨LaurentPolynomial.T 2, T_mem_A0 (Or.inr (by omega))⟩

private lemma L0_mul_T_coeff (p : L0) (d m : ℤ) :
    (lcf (p * LaurentPolynomial.T d)) m = (lcf p) (m - d) :=
  by
  change (p * AddMonoidAlgebra.single d (1 : K)).coeff m = p.coeff (m - d)
  rw [AddMonoidAlgebra.coeff_mul]
  have hsupp : (AddMonoidAlgebra.single d (1 : K)).coeff.support = {d} := by
    ext b; rw [Finsupp.mem_support_iff, Finset.mem_singleton]
    change Finsupp.single d (1 : K) b ≠ 0 ↔ b = d
    rw [Finsupp.single_apply]; by_cases hb : d = b
    · rw [if_pos hb]; exact ⟨fun _ => hb.symm, fun _ => one_ne_zero⟩
    · rw [if_neg hb]; exact ⟨fun h => absurd rfl h, fun h => absurd h.symm hb⟩
  have hsd : (AddMonoidAlgebra.single d (1 : K)).coeff d = 1 := Finsupp.single_eq_same
  have hcongr : ∑ a ∈ p.coeff.support,
      (∑ b ∈ (AddMonoidAlgebra.single d (1 : K)).coeff.support,
        if a + b = m then p.coeff a * (AddMonoidAlgebra.single d (1 : K)).coeff b else 0) =
      ∑ a ∈ p.coeff.support, if m - d = a then p.coeff a else 0 :=
    Finset.sum_congr rfl fun a _ => by
      rw [hsupp, Finset.sum_singleton, hsd, mul_one]
      by_cases ha : a + d = m
      · rw [if_pos ha, if_pos (by omega)]
      · rw [if_neg ha, if_neg (by omega)]
  simp only [Finsupp.sum]; rw [hcongr]
  by_cases hm : m - d ∈ p.coeff.support
  · rw [Finset.sum_ite_eq, if_pos hm]
  · rw [Finset.sum_ite_eq, if_neg hm, Finsupp.notMem_support_iff.mp hm]

private lemma L0_as_sum (p : L0) :
    p = ∑ m ∈ (lcf p).support, LaurentPolynomial.C ((lcf p) m) * LaurentPolynomial.T m := by
  refine L0_ext fun k => ?_
  have hsum : (∑ m ∈ (lcf p).support,
      LaurentPolynomial.C ((lcf p) m) * LaurentPolynomial.T m).coeff k =
      ∑ m ∈ (lcf p).support,
        (LaurentPolynomial.C ((lcf p) m) * LaurentPolynomial.T m).coeff k := by
    induction (lcf p).support using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
  rw [hsum]
  simp only [single_T_apply]
  by_cases hk : k ∈ (lcf p).support
  · rw [Finset.sum_ite_eq', if_pos hk]
  · rw [Finset.sum_ite_eq', if_neg hk, Finsupp.notMem_support_iff.mp hk]

/-- `A₀[(w^3)^{-1}] = L₀` via `A0Sub.subtype`. -/
private lemma isLocalization_A0_w3 : IsLocalization.Away w3A0 L0 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    exact IsUnit.pow k (isUnit_T 3)
  · intro p
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ m ∈ (lcf p).support, 2 ≤ m + 3 * (k : ℤ) := by
      by_cases hs : (lcf p).support.Nonempty
      · let m0 := (lcf p).support.min' hs
        refine ⟨Int.toNat (2 - m0), fun m hm => ?_⟩
        have := Finset.min'_le _ _ hm; omega
      · exact ⟨0, fun m hm => absurd ⟨m, hm⟩ hs⟩
    have hmem : p * LaurentPolynomial.T (3 * (k : ℤ)) ∈ A0Sub := fun n hn => by
      rw [L0_mul_T_coeff] at hn
      have := hk _ (Finsupp.mem_support_iff.mpr hn); omega
    refine ⟨⟨⟨p * LaurentPolynomial.T (3 * (k : ℤ)), hmem⟩, ⟨w3A0 ^ k, k, rfl⟩⟩, ?_⟩
    change p * (LaurentPolynomial.T 3) ^ k = p * LaurentPolynomial.T (3 * (k : ℤ))
    rw [T_pow_eq, mul_comm (k : ℤ) 3]
  · intro x y hxy
    exact ⟨1, by simpa using Subtype.ext hxy⟩

/-- Embedding `emb2 : K[t] →+* L₀` sending `t ↦ w^{-1} = T (-1)`. -/
private def emb2 : Polynomial K →+* L0 :=
  (Polynomial.aeval (R := K) (LaurentPolynomial.T (-1) : L0)).toRingHom

private lemma emb2_X : emb2 Polynomial.X = LaurentPolynomial.T (-1) := by simp [emb2]
private lemma emb2_C (c : K) : emb2 (Polynomial.C c) = LaurentPolynomial.C c := by simp [emb2]

private lemma emb2_X_pow (n : ℕ) : emb2 (Polynomial.X ^ n) = LaurentPolynomial.T (-(n : ℤ)) := by
  rw [map_pow, emb2_X, T_pow_eq]; congr 1; ring

private lemma emb2_coeff (q : Polynomial K) (m : ℤ) :
    (lcf (emb2 q)) m = if m ≤ 0 then q.coeff (-m).toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, lcf_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, emb2_C, emb2_X_pow, single_T_apply,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    by_cases hm : m ≤ 0
    · rw [if_pos hm]
      by_cases he : -(n : ℤ) = m
      · rw [if_pos he, if_pos (by omega)]
      · rw [if_neg he, if_neg (by omega)]
    · rw [if_neg hm, if_neg (by omega)]

private lemma emb2_injective : Function.Injective emb2 := by
  intro p q hpq; ext n
  have h := congrArg (fun r : L0 => (lcf r) (-(n : ℤ))) hpq
  simpa [emb2_coeff] using h

/-- `K[t][t^{-1}] = L₀` along `emb2 : K[t] →+* L₀`. -/
private lemma isLocalization_emb2_X :
    @IsLocalization.Away (Polynomial K) _ Polynomial.X L0 _ emb2.toAlgebra := by
  let _ : Algebra (Polynomial K) L0 := emb2.toAlgebra
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    change IsUnit (emb2 (Polynomial.X ^ k))
    rw [emb2_X_pow]; exact isUnit_T _
  · intro p
    obtain ⟨k, hk⟩ : ∃ k : ℕ, ∀ m ∈ (lcf p).support, m ≤ (k : ℤ) := by
      by_cases hs : (lcf p).support.Nonempty
      · let m1 := (lcf p).support.max' hs
        refine ⟨Int.toNat m1, fun m hm => ?_⟩
        have := Finset.le_max' _ _ hm; omega
      · exact ⟨0, fun m hm => absurd ⟨m, hm⟩ hs⟩
    let q : Polynomial K :=
      ∑ m ∈ (lcf p).support, Polynomial.C ((lcf p) m) * Polynomial.X ^ ((k : ℤ) - m).toNat
    refine ⟨⟨q, ⟨Polynomial.X ^ k, k, rfl⟩⟩, ?_⟩
    change p * emb2 (Polynomial.X ^ k) = emb2 q
    symm
    rw [emb2_X_pow]
    conv_rhs => rw [L0_as_sum p]
    simp only [q, map_sum, map_mul, emb2_C, emb2_X_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun m hm => ?_
    have := hk m hm
    rw [mul_assoc, ← LaurentPolynomial.T_add]
    congr 2; omega
  · intro x y hxy
    exact ⟨1, by simpa using emb2_injective hxy⟩

/-! ### Homogeneous coordinate ring `CRing ⊆ K[w][z]` of the cuspidal cubic `V_+(T₀ T₂² - T₁³)` -/

private abbrev WPoly : Type := Polynomial K
private abbrev WZPoly : Type := Polynomial WPoly

private def genVec : Fin 3 → WZPoly
  | 0 => Polynomial.X
  | 1 => Polynomial.C (Polynomial.X ^ 2) * Polynomial.X
  | 2 => Polynomial.C (Polynomial.X ^ 3) * Polynomial.X

private def phiHom : MvPolynomial (Fin 3) K →ₐ[K] WZPoly := MvPolynomial.aeval genVec

private def cbPred (n : ℕ) (q : WPoly) : Prop :=
  ∀ j : ℕ, q.coeff j ≠ 0 → j ≤ 3 * n ∧ j ≠ 1

private lemma cbPred_iff_sum (n j : ℕ) :
    (j ≤ 3 * n ∧ j ≠ 1) ↔ ∃ a b c : ℕ, a + b + c = n ∧ 2 * b + 3 * c = j := by
  constructor
  · rintro ⟨hle, hne1⟩
    by_cases hj0 : j = 0
    · exact ⟨n, 0, 0, by omega, by omega⟩
    · by_cases he : j % 2 = 0
      · by_cases hjn : j / 2 ≤ n
        · exact ⟨n - j / 2, j / 2, 0, by omega, by omega⟩
        · exact ⟨0, 3 * n - j, j - 2 * n, by omega, by omega⟩
      · by_cases hjn : (j - 3) / 2 + 1 ≤ n
        · exact ⟨n - (j - 3) / 2 - 1, (j - 3) / 2, 1, by omega, by omega⟩
        · exact ⟨0, 3 * n - j, j - 2 * n, by omega, by omega⟩
  · rintro ⟨a, b, c, hn, hj⟩; exact ⟨by omega, by omega⟩

private def CRingSub : Subalgebra K WZPoly := phiHom.range
private abbrev CRing : Type := CRingSub

private lemma phi_monomial (e : Fin 3 →₀ ℕ) (c : K) :
    phiHom (MvPolynomial.monomial e c) =
      Polynomial.C (Polynomial.C c * Polynomial.X ^ (2 * e 1 + 3 * e 2)) *
        Polynomial.X ^ (e 0 + e 1 + e 2) := by
  rw [MvPolynomial.monomial_eq,
    map_mul]; change MvPolynomial.aeval genVec _ * _ = _; rw [MvPolynomial.aeval_C]
  have halg : (algebraMap K WZPoly) c = Polynomial.C (Polynomial.C c) := rfl
  rw [halg, Finsupp.prod_of_support_subset _ (Finset.subset_univ _)
    (fun i k => MvPolynomial.X i ^ k) (fun _ _ => pow_zero _),
    map_prod, Fin.prod_univ_three]
  have h0 : phiHom (MvPolynomial.X 0) = Polynomial.X := MvPolynomial.aeval_X genVec 0
  have h1 : phiHom (MvPolynomial.X 1) = Polynomial.C (Polynomial.X ^ 2) * Polynomial.X :=
    MvPolynomial.aeval_X genVec 1
  have h2 : phiHom (MvPolynomial.X 2) = Polynomial.C (Polynomial.X ^ 3) * Polynomial.X :=
    MvPolynomial.aeval_X genVec 2
  rw [map_pow, map_pow, map_pow, h0, h1, h2, mul_pow, mul_pow, ← Polynomial.C_pow,
    ← Polynomial.C_pow, ← pow_mul, ← pow_mul]
  simp only [pow_add, Polynomial.C_mul]; ring

private lemma mem_CRingSub_iff (p : WZPoly) :
    p ∈ CRingSub ↔ ∀ n : ℕ, cbPred n (p.coeff n) := by
  constructor
  · rintro ⟨f, rfl⟩ n j hj
    rw [f.as_sum, map_sum, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff] at hj
    obtain ⟨e, _, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
    change ((phiHom (MvPolynomial.monomial e _)).coeff n).coeff j ≠ 0 at hne
    rw [phi_monomial, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole] at hne
    split_ifs at hne with hn
    · rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole] at hne
      split_ifs at hne with hje
      · exact (cbPred_iff_sum n j).mpr ⟨e 0, e 1, e 2, hn.symm, hje.symm⟩
      · exact absurd rfl hne
    · exact absurd rfl hne
  · intro hp
    have hsum : p = ∑ n ∈ p.support, Polynomial.C (p.coeff n) * Polynomial.X ^ n := by
      conv_lhs => rw [p.as_sum_support]
      exact Finset.sum_congr rfl fun n _ => Polynomial.C_mul_X_pow_eq_monomial.symm
    rw [hsum]
    refine Subalgebra.sum_mem _ fun n _ => ?_
    set q := p.coeff n
    have hqsum : Polynomial.C q * Polynomial.X ^ n =
        ∑ j ∈ q.support,
          Polynomial.C (Polynomial.C (q.coeff j) * Polynomial.X ^ j) * Polynomial.X ^ n := by
      conv_lhs => rw [q.as_sum_support]
      simp only [map_sum, Finset.sum_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hqsum]
    refine Subalgebra.sum_mem _ fun j hj => ?_
    obtain ⟨a, b, c, habc, hbc⟩ :=
      (cbPred_iff_sum n j).mp (hp n j (Polynomial.mem_support_iff.mp hj))
    let e : Fin 3 →₀ ℕ := Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c
    refine ⟨MvPolynomial.monomial e (q.coeff j), ?_⟩
    change phiHom _ = _
    rw [phi_monomial, show e 0 = a by simp [e], show e 1 = b by simp [e],
      show e 2 = c by simp [e], habc, hbc]

private lemma monomial_mem_CRing (x : CRing) (n : ℕ) :
    Polynomial.monomial n (x.1.coeff n) ∈ CRingSub :=
  (mem_CRingSub_iff _).mpr fun m j hj => by
    rw [Polynomial.coeff_monomial] at hj
    split_ifs at hj with h
    · subst h; exact (mem_CRingSub_iff x.1).mp x.2 n j hj
    · exact absurd (Polynomial.coeff_zero j) hj

private def CGrad (n : ℕ) : Submodule K CRing where
  carrier := {x : CRing | ∀ m : ℕ, m ≠ n → x.1.coeff m = 0}
  add_mem' {x y} hx hy m hm := by
    change (x.1 + y.1).coeff m = 0
    rw [Polynomial.coeff_add, hx m hm, hy m hm, add_zero]
  zero_mem' m _ := Polynomial.coeff_zero m
  smul_mem' c x hx m hm := by
    change (c • x.1).coeff m = 0
    rw [Polynomial.coeff_smul, hx m hm, smul_zero]

private def cPiece (x : CRing) (n : ℕ) : CGrad n :=
  ⟨⟨Polynomial.monomial n (x.1.coeff n), monomial_mem_CRing x n⟩, fun m hm => by
    change (Polynomial.monomial n (x.1.coeff n)).coeff m = 0
    rw [Polynomial.coeff_monomial, if_neg (Ne.symm hm)]⟩

private def cDecompFun (x : CRing) : DirectSum ℕ (fun n => CGrad n) :=
  ∑ n ∈ x.1.support, DirectSum.of (fun k => CGrad k) n (cPiece x n)

private lemma cDecompFun_apply (x : CRing) (n : ℕ) : cDecompFun x n = cPiece x n := by
  simp only [cDecompFun, DirectSum.sum_apply]
  by_cases hn : n ∈ x.1.support
  · rw [Finset.sum_eq_single n, DirectSum.of_eq_same]
    · intro b _ hne; exact DirectSum.of_eq_of_ne _ _ _ (Ne.symm hne)
    · intro h; exact absurd hn h
  · rw [Finset.sum_eq_zero]
    · apply Subtype.ext; apply Subtype.ext
      simp [cPiece, Polynomial.notMem_support_iff.mp hn]
    · intro b hb; exact DirectSum.of_eq_of_ne _ _ _ (fun h => hn (h.symm ▸ hb))

private instance cSetLikeGradedMonoid : SetLike.GradedMonoid CGrad where
  one_mem m hm := by
    change (1 : WZPoly).coeff m = 0
    rw [Polynomial.coeff_one, if_neg hm]
  mul_mem i j x y hx hy m hm := by
    change (x.1 * y.1).coeff m = 0
    have hxe : x.1 = Polynomial.monomial i (x.1.coeff i) := by
      ext r k; rw [Polynomial.coeff_monomial]
      split_ifs with h <;> [rw [h]; rw [hx r (Ne.symm h)]]
    have hye : y.1 = Polynomial.monomial j (y.1.coeff j) := by
      ext r k; rw [Polynomial.coeff_monomial]
      split_ifs with h <;> [rw [h]; rw [hy r (Ne.symm h)]]
    rw [hxe, hye, Polynomial.monomial_mul_monomial, Polynomial.coeff_monomial, if_neg (Ne.symm hm)]

private lemma cDecompFun_add (u v : CRing) : cDecompFun (u + v) = cDecompFun u + cDecompFun v := by
  ext n : 1; rw [DirectSum.add_apply, cDecompFun_apply, cDecompFun_apply, cDecompFun_apply]
  apply Subtype.ext; apply Subtype.ext
  change Polynomial.monomial n ((u.1 + v.1).coeff n) =
    Polynomial.monomial n (u.1.coeff n) + Polynomial.monomial n (v.1.coeff n)
  rw [Polynomial.coeff_add, map_add]

private instance cDecomposition : DirectSum.Decomposition CGrad where
  decompose' := cDecompFun
  left_inv x := by
    simp only [cDecompFun, map_sum, DirectSum.coeAddMonoidHom_of]
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact x.1.as_sum_support.symm
  right_inv y := by
    induction y using DirectSum.induction_on with
    | zero =>
      ext n : 1; change cDecompFun 0 n = 0; rw [cDecompFun_apply]
      apply Subtype.ext; apply Subtype.ext; simp [cPiece]
    | of i x =>
      rw [DirectSum.coeAddMonoidHom_of]; ext n : 1
      rw [cDecompFun_apply]
      by_cases h : n = i
      · subst h; rw [DirectSum.of_eq_same]; apply Subtype.ext; apply Subtype.ext; ext m k
        change ((Polynomial.monomial n (x.1.1.coeff n)).coeff m).coeff k = (x.1.1.coeff m).coeff k
        rw [Polynomial.coeff_monomial]
        by_cases hm : n = m
        · rw [if_pos hm]; exact congrArg (fun r => (x.1.1.coeff r).coeff k) hm
        · rw [if_neg hm, x.2 m (Ne.symm hm)]
      · rw [DirectSum.of_eq_of_ne (β := fun k => CGrad k) i n x h]
        apply Subtype.ext; apply Subtype.ext; simp [cPiece, x.2 n h]
    | add a b ha hb =>
      rw [map_add]; change cDecompFun _ = _; rw [cDecompFun_add]; exact congrArg₂ (· + ·) ha hb

private instance cGradedAlgebra : GradedAlgebra CGrad where

private instance cAddSubgroupClass : AddSubgroupClass (Submodule K CRing) CRing where
  add_mem ha hb := Submodule.add_mem _ ha hb
  zero_mem _ := Submodule.zero_mem _
  neg_mem {I} {a} ha := neg_one_smul K a ▸ I.smul_mem (-1 : K) ha

/-- The projective cuspidal plane cubic curve `CCurve = Proj CGrad`. -/
private def CCurve : Scheme.{0} := Proj CGrad

private def qRingHom : MvPolynomial (Fin 3) K →+* CRing := phiHom.rangeRestrict.toRingHom

private def qGradedHom : MvPolynomial.homogeneousSubmodule (Fin 3) K →+*ᵍ CGrad where
  toRingHom := qRingHom
  map_mem {n x} hx m hm := by
    change (phiHom x).coeff m = 0
    rw [x.as_sum, map_sum, Polynomial.finsetSum_coeff]
    refine Finset.sum_eq_zero fun e he => ?_
    have hdeg : e 0 + e 1 + e 2 = n := by
      have h := hx (MvPolynomial.mem_support_iff.mp he)
      rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
        Fin.sum_univ_three] at h
      simpa using h
    change (phiHom (MvPolynomial.monomial e (x.coeff e))).coeff m = 0
    rw [phi_monomial, hdeg, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
      if_neg hm, mul_zero]

private lemma qGradedHom_surjective_deg (n : ℕ) (y : CRing) (hy : y ∈ CGrad n) :
    ∃ x ∈ MvPolynomial.homogeneousSubmodule (Fin 3) K n, qGradedHom x = y := by
  have hye : y.1 = Polynomial.C (y.1.coeff n) * Polynomial.X ^ n := by
    ext m k; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    by_cases h : m = n
    · rw [if_pos h, h]
    · rw [if_neg h, hy m h, Polynomial.coeff_zero]
  set q := y.1.coeff n
  have hcb : cbPred n q := (mem_CRingSub_iff y.1).mp y.2 n
  have hex : ∀ j ∈ q.support, ∃ e : Fin 3 →₀ ℕ,
      e 0 + e 1 + e 2 = n ∧ 2 * e 1 + 3 * e 2 = j := fun j hj => by
    obtain ⟨a, b, c, h1, h2⟩ := (cbPred_iff_sum n j).mp (hcb j (Polynomial.mem_support_iff.mp hj))
    exact ⟨Finsupp.single 0 a + Finsupp.single 1 b + Finsupp.single 2 c,
      by simp [h1], by simp [h2]⟩
  choose ef hef using hex
  let x : MvPolynomial (Fin 3) K :=
    ∑ j ∈ q.support.attach, MvPolynomial.monomial (ef j.1 j.2) (q.coeff j.1)
  refine ⟨x, Submodule.sum_mem _ fun j _ => ?_, ?_⟩
  · change (MvPolynomial.monomial (ef j.1 j.2) (q.coeff j.1)).IsHomogeneous n
    intro d hd
    have hde : d = ef j.1 j.2 := by
      rw [MvPolynomial.coeff_monomial] at hd
      split_ifs at hd with h <;> [exact h.symm; exact absurd rfl hd]
    rw [hde, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ => zero_mul _),
      Fin.sum_univ_three]
    have h1 := (hef j.1 j.2).1; simp only [Pi.one_apply, smul_eq_mul, mul_one]; exact h1
  · apply Subtype.ext; change phiHom x = y.1
    rw [hye]; change phiHom (∑ j ∈ q.support.attach, _) = _
    rw [map_sum, Finset.sum_congr rfl (fun j _ => phi_monomial (ef j.1 j.2) (q.coeff j.1))]
    have hq1 : Polynomial.C q * Polynomial.X ^ n =
        ∑ j ∈ q.support,
          Polynomial.C (Polynomial.C (q.coeff j) * Polynomial.X ^ j) * Polynomial.X ^ n := by
      conv_lhs => rw [q.as_sum_support]
      simp only [map_sum, Finset.sum_mul, Polynomial.C_mul_X_pow_eq_monomial]
    rw [hq1, ← Finset.sum_attach q.support]
    exact Finset.sum_congr rfl fun j _ => by rw [(hef j.1 j.2).1, (hef j.1 j.2).2]

private lemma mvPoly_irrelevant_coeff_zero (f : MvPolynomial (Fin 3) K)
    (hf : letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
      f ∈ HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) K)) :
    MvPolynomial.coeff 0 f = 0 := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  have h0 : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) f 0 :
      MvPolynomial (Fin 3) K) = 0 :=
    (HomogeneousIdeal.mem_irrelevant_iff _ f).mp hf
  have hcomp : (DirectSum.decompose (MvPolynomial.homogeneousSubmodule (Fin 3) K) f 0 :
      MvPolynomial (Fin 3) K) = MvPolynomial.homogeneousComponent 0 f :=
    MvPolynomial.decomposition.decompose'_apply f 0
  have hc := congrArg (MvPolynomial.coeff 0) (hcomp.symm.trans h0)
  rw [MvPolynomial.coeff_zero, MvPolynomial.coeff_homogeneousComponent] at hc
  simpa using hc

private lemma mvPoly_mem_of_vars_mem (I : Ideal (MvPolynomial (Fin 3) K))
    (hX : ∀ i : Fin 3, MvPolynomial.X i ∈ I) (f : MvPolynomial (Fin 3) K)
    (hf0 : MvPolynomial.coeff 0 f = 0) : f ∈ I := by
  rw [f.as_sum]
  refine I.sum_mem fun e he => ?_
  have he0 : e ≠ 0 := fun h => MvPolynomial.mem_support_iff.mp he (h ▸ hf0)
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, 1 ≤ e i := by
    by_contra hall; apply he0; ext j; have := not_exists.mp hall j; change e j = 0; omega
  have hfac : MvPolynomial.monomial e (MvPolynomial.coeff e f) =
      MvPolynomial.monomial (e - Finsupp.single i 1) (MvPolynomial.coeff e f) *
        MvPolynomial.X i := by
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, mul_one]
    refine congrArg (fun d => MvPolynomial.monomial d (MvPolynomial.coeff e f)) ?_
    ext j; rw [Finsupp.add_apply, Finsupp.tsub_apply, Finsupp.single_apply]
    by_cases h : i = j
    · subst h; rw [if_pos rfl]; omega
    · rw [if_neg h]; omega
  rw [hfac]; exact I.mul_mem_left _ (hX i)

private lemma qGradedHom_map_irrelevant :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
    HomogeneousIdeal.irrelevant CGrad ≤
      (HomogeneousIdeal.irrelevant
        (MvPolynomial.homogeneousSubmodule (Fin 3) K)).map qGradedHom := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  intro y hy
  have hy0 : y.1.coeff 0 = 0 := by
    have h0 : (DirectSum.decompose CGrad y 0 : CRing) = 0 :=
      (HomogeneousIdeal.mem_irrelevant_iff CGrad y).mp hy
    have hc := congrArg (fun z : CRing => z.1.coeff 0) h0
    change (cDecompFun y 0 : CRing).1.coeff 0 = 0 at hc
    rw [cDecompFun_apply] at hc; simpa [cPiece] using hc
  have hysum : y = ∑ n ∈ y.1.support,
      (⟨Polynomial.monomial n (y.1.coeff n), monomial_mem_CRing y n⟩ : CRing) := by
    apply Subtype.ext; rw [AddSubmonoidClass.coe_finsetSum]
    exact y.1.as_sum_support
  rw [hysum]
  refine Ideal.sum_mem _ fun n hn => ?_
  have hn0 : 0 < n :=
    Nat.pos_of_ne_zero fun h => Polynomial.mem_support_iff.mp hn (h ▸ hy0)
  let yn : CRing := ⟨Polynomial.monomial n (y.1.coeff n), monomial_mem_CRing y n⟩
  have hyn : yn ∈ CGrad n := fun m hm => by
    change (Polynomial.monomial n (y.1.coeff n)).coeff m = 0
    rw [Polynomial.coeff_monomial, if_neg (Ne.symm hm)]
  obtain ⟨x, hx, hxy⟩ := qGradedHom_surjective_deg n yn hyn
  have hmem : x ∈ (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3)
      K)).toIdeal := HomogeneousIdeal.mem_irrelevant_of_mem _ hn0 hx
  have hm := Ideal.mem_map_of_mem qGradedHom.toRingHom hmem
  change qGradedHom x ∈ _ at hm; rwa [hxy] at hm

private lemma closedImmersion_of_iso_factor {X Y S T : Scheme.{0}} (g : X ⟶ Y) (φ : S ⟶ T)
    (eS : X ≅ S) (eT : Y ≅ T) {Z : Scheme.{0}} (ι : Y ⟶ Z) [Mono ι]
    (hcomm : eS.inv ≫ (g ≫ ι) = φ ≫ (eT.inv ≫ ι)) [IsClosedImmersion φ] :
    IsClosedImmersion g := by
  have hsq : eS.inv ≫ g = φ ≫ eT.inv :=
    (cancel_mono ι).mp (by simp only [Category.assoc]; exact hcomm)
  have heq : g = eS.hom ≫ (φ ≫ eT.inv) := (Iso.inv_comp_eq eS).mp hsq
  have _ : IsClosedImmersion (φ ≫ eT.inv) := IsClosedImmersion.comp φ eT.inv
  rw [heq]; exact IsClosedImmersion.comp eS.hom (φ ≫ eT.inv)

private lemma projMap_away_surj {A B σA σB : Type} [CommRing A] [CommRing B]
    [SetLike σA A] [SetLike σB B] [AddSubgroupClass σA A] [AddSubgroupClass σB B]
    {𝒜 : ℕ → σA} {ℬ : ℕ → σB} [GradedRing 𝒜] [GradedRing ℬ]
    (q : 𝒜 →+*ᵍ ℬ) (qsurj : ∀ n y, y ∈ ℬ n → ∃ x ∈ 𝒜 n, q x = y)
    (s : A) (hs : s ∈ 𝒜 1) :
    Function.Surjective (HomogeneousLocalization.Away.map q s) := fun z => by
  obtain ⟨n, y, hy, rfl⟩ := HomogeneousLocalization.Away.mk_surjective ℬ (q.map_mem hs) z
  obtain ⟨a, ha, rfl⟩ := qsurj (n • 1) y hy
  exact ⟨HomogeneousLocalization.Away.mk 𝒜 hs n a ha,
    HomogeneousLocalization.Away.map_mk q s hs n a ha⟩

private lemma hom_over_comp_ι {X Y : Scheme.{0}} (g : X ⟶ Y) (V : Y.Opens) :
    (g ∣_ V) ≫ V.ι = (g ⁻¹ᵁ V).ι ≫ g :=
  morphismRestrict_ι g V

private lemma mv3_basicOpen_cov :
    (⨆ i : Fin 3,
      @Proj.basicOpen _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 3) K)
        (MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)) (MvPolynomial.X i)) = ⊤ := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  rw [eq_top_iff]; rintro p -; by_contra hp
  simp only [Opens.mem_iSup, not_exists] at hp
  exact p.not_irrelevant_le fun f hf =>
    mvPoly_mem_of_vars_mem p.asHomogeneousIdeal.toIdeal
      (fun i => Classical.byContradiction fun hni => hp i hni)
      f (mvPoly_irrelevant_coeff_zero f hf)

private lemma isClosedImmersion_projMap_mv3 {k B σB : Type} [Field k] [CommRing B]
    [SetLike σB B] [AddSubgroupClass σB B] {ℬ : ℕ → σB} [GradedRing ℬ]
    (q : MvPolynomial.homogeneousSubmodule (Fin 3) k →+*ᵍ ℬ)
    (hirr : letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
      HomogeneousIdeal.irrelevant ℬ ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) k)).map q)
    (qsurj : ∀ n y, y ∈ ℬ n → ∃ x ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k n, q x = y)
    (hcov : (⨆ i : Fin 3,
      @Proj.basicOpen _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 3) k)
        (MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)) (MvPolynomial.X i)) = ⊤) :
    IsClosedImmersion (show Proj ℬ ⟶ projectiveSpace k 2 from
      letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
      Proj.map q hirr) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 3) k
  have hx : ∀ i : Fin 3, (MvPolynomial.X i : MvPolynomial (Fin 3) k) ∈ 𝒜 1 :=
    MvPolynomial.isHomogeneous_X k
  refine IsZariskiLocalAtTarget.of_iSup_eq_top (P := @IsClosedImmersion)
    (fun i : Fin 3 => Proj.basicOpen 𝒜 (MvPolynomial.X i)) hcov fun i => ?_
  have _ : IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (HomogeneousLocalization.Away.map q (MvPolynomial.X i)))) :=
    IsClosedImmersion.spec_of_surjective _ (projMap_away_surj q qsurj (MvPolynomial.X i) (hx i))
  refine closedImmersion_of_iso_factor (Proj.map q hirr ∣_ Proj.basicOpen 𝒜 (MvPolynomial.X i))
    (Spec.map (CommRingCat.ofHom (HomogeneousLocalization.Away.map q (MvPolynomial.X i))))
    ((Proj ℬ).isoOfEq (Proj.map_preimage_basicOpen q hirr (MvPolynomial.X i)) ≪≫
      Proj.basicOpenIsoSpec ℬ (q (MvPolynomial.X i)) (q.map_mem (hx i)) zero_lt_one)
    (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i) (hx i) zero_lt_one)
    (Proj.basicOpen 𝒜 (MvPolynomial.X i)).ι ?_
  rw [hom_over_comp_ι, Iso.trans_inv, Category.assoc, Scheme.isoOfEq_inv_ι_assoc]
  exact Proj.awayι_comp_map q hirr zero_lt_one (MvPolynomial.X i) (hx i)

private def projMap_mv3_pair {k B σB : Type} [Field k] [CommRing B]
    [SetLike σB B] [AddSubgroupClass σB B] {ℬ : ℕ → σB} [GradedRing ℬ]
    (q : MvPolynomial.homogeneousSubmodule (Fin 3) k →+*ᵍ ℬ)
    (hirr : letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)
      HomogeneousIdeal.irrelevant ℬ ≤
        (HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) k)).map q)
    (qsurj : ∀ n y, y ∈ ℬ n → ∃ x ∈ MvPolynomial.homogeneousSubmodule (Fin 3) k n, q x = y)
    (hcov : (⨆ i : Fin 3,
      @Proj.basicOpen _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin 3) k)
        (MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k)) (MvPolynomial.X i)) = ⊤) :
    {g : Proj ℬ ⟶ projectiveSpace k 2 // IsClosedImmersion g} :=
  ⟨letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := k); Proj.map q hirr,
    isClosedImmersion_projMap_mv3 q hirr qsurj hcov⟩

private def iotaCPair : {g : CCurve ⟶ projectiveSpace K 2 // IsClosedImmersion g} :=
  projMap_mv3_pair qGradedHom qGradedHom_map_irrelevant qGradedHom_surjective_deg mv3_basicOpen_cov

private def fC : CCurve ⟶ Spec (CommRingCat.of K) := iotaCPair.1 ≫ projectiveSpaceToSpec K 2

private theorem isProjectiveOver_C : IsProjectiveOver K CCurve fC :=
  ⟨2, iotaCPair.1, iotaCPair.2, rfl⟩

/-! ### Explicit two-chart affine cover `CCurve = U0 ⊔ U2` and coordinate rings `A0, K[t], L0` -/

private def g0 : CRing := qGradedHom (MvPolynomial.X 0)
private def g1 : CRing := qGradedHom (MvPolynomial.X 1)
private def g2 : CRing := qGradedHom (MvPolynomial.X 2)

private lemma g0_val : g0.1 = Polynomial.X := MvPolynomial.aeval_X genVec 0
private lemma g1_val : g1.1 = Polynomial.C (Polynomial.X ^ 2) * Polynomial.X :=
  MvPolynomial.aeval_X genVec 1
private lemma g2_val : g2.1 = Polynomial.C (Polynomial.X ^ 3) * Polynomial.X :=
  MvPolynomial.aeval_X genVec 2

private lemma g0_mem : g0 ∈ CGrad 1 :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  qGradedHom.map_mem (MvPolynomial.isHomogeneous_X K 0)

private lemma g2_mem : g2 ∈ CGrad 1 :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  qGradedHom.map_mem (MvPolynomial.isHomogeneous_X K 2)

private lemma g02_mem : g0 * g2 ∈ CGrad 2 := SetLike.mul_mem_graded g0_mem g2_mem

private lemma cubic_rel : g1 ^ 3 = g0 * g2 ^ 2 := by
  apply Subtype.ext; change g1.1 ^ 3 = g0.1 * g2.1 ^ 2
  rw [g0_val, g1_val, g2_val, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
    ← pow_mul, ← pow_mul]
  ring

private def U0 : CCurve.Opens := Proj.basicOpen CGrad g0
private def U2 : CCurve.Opens := Proj.basicOpen CGrad g2
private def U02 : CCurve.Opens := U0 ⊓ U2

private lemma U02_eq_basicOpen : U02 = Proj.basicOpen CGrad (g0 * g2) :=
  (Proj.basicOpen_mul CGrad g0 g2).symm

private theorem U0_sup_U2_eq_top : U0 ⊔ U2 = ⊤ := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 3) (R := K)
  rw [eq_top_iff]; rintro p -; by_contra hp
  rw [Opens.mem_sup, not_or] at hp
  have h0 : g0 ∈ p.asHomogeneousIdeal.toIdeal := by by_contra h; exact hp.1 h
  have h2 : g2 ∈ p.asHomogeneousIdeal.toIdeal := by by_contra h; exact hp.2 h
  have h1 : g1 ∈ p.asHomogeneousIdeal.toIdeal :=
    p.isPrime.mem_of_pow_mem 3 (cubic_rel ▸ p.asHomogeneousIdeal.toIdeal.mul_mem_right _ h0)
  refine p.not_irrelevant_le fun y hy => ?_
  refine Submodule.span_induction (p := fun z _ => z ∈ p.asHomogeneousIdeal.toIdeal)
    ?_ (zero_mem _) (fun _ _ _ _ => add_mem)
    (fun r _ _ hz => p.asHomogeneousIdeal.toIdeal.mul_mem_left r hz)
    (qGradedHom_map_irrelevant hy)
  rintro _ ⟨f, hf, rfl⟩
  have hcomap : f ∈ p.asHomogeneousIdeal.toIdeal.comap qGradedHom.toRingHom :=
    mvPoly_mem_of_vars_mem _ (fun i => by fin_cases i; exact h0; exact h1; exact h2)
      f (mvPoly_irrelevant_coeff_zero f hf)
  exact hcomap

/-- Evaluation `K[w] →+* L₀` sending `w ↦ T 1`, and `evalZ1 : CRing →+* L₀` sending `z ↦ 1`. -/
private def wToL0 : WPoly →+* L0 :=
  (Polynomial.aeval (R := K) (LaurentPolynomial.T 1 : L0)).toRingHom

private lemma wToL0_C (c : K) : wToL0 (Polynomial.C c) = LaurentPolynomial.C c := by simp [wToL0]
private lemma wToL0_X : wToL0 Polynomial.X = LaurentPolynomial.T 1 := by simp [wToL0]

private lemma wToL0_coeff (q : WPoly) (m : ℤ) :
    (lcf (wToL0 q)) m = if 0 ≤ m then q.coeff m.toNat else 0 := by
  induction q using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [map_add, lcf_add, Finsupp.add_apply, hp, hq, Polynomial.coeff_add]
    split_ifs <;> simp
  | monomial n c =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, wToL0_C, wToL0_X, T_pow_eq,
      mul_one, single_T_apply, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    by_cases hm : 0 ≤ m
    · rw [if_pos hm]
      by_cases he : (n : ℤ) = m
      · rw [if_pos he, if_pos (by omega)]
      · rw [if_neg he, if_neg (by omega)]
    · rw [if_neg hm, if_neg (by omega)]

private lemma wToL0_injective : Function.Injective wToL0 := by
  intro p q h; ext n
  have hn := congrArg (fun r : L0 => (lcf r) (n : ℤ)) h
  simpa [wToL0_coeff] using hn

private def evalZ1 : CRing →+* L0 :=
  (Polynomial.eval₂RingHom wToL0 1).comp (SubringClass.subtype CRingSub)

private lemma evalZ1_apply (a : CRing) : evalZ1 a = Polynomial.eval₂ wToL0 1 a.1 := rfl

private lemma evalZ1_of_mem {d : ℕ} {a : CRing} (ha : a ∈ CGrad d) :
    evalZ1 a = wToL0 (a.1.coeff d) := by
  have hae : a.1 = Polynomial.C (a.1.coeff d) * Polynomial.X ^ d := by
    ext r k; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    by_cases h : r = d
    · rw [if_pos h, h]
    · rw [if_neg h, ha r h, Polynomial.coeff_zero]
  rw [evalZ1_apply]; conv_lhs => rw [hae]
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X_pow, one_pow, mul_one]

private lemma evalZ1_g0 : evalZ1 g0 = 1 := by rw [evalZ1_apply, g0_val]; simp
private lemma evalZ1_g2 : evalZ1 g2 = LaurentPolynomial.T 3 := by
  rw [evalZ1_apply, g2_val]; simp [wToL0_X, LaurentPolynomial.T_pow]
private lemma evalZ1_g02 : evalZ1 (g0 * g2) = LaurentPolynomial.T 3 := by
  rw [map_mul, evalZ1_g0, evalZ1_g2, one_mul]

private def valRingHom (s : CRing) :
    HomogeneousLocalization.Away CGrad s →+* Localization.Away s where
  toFun := HomogeneousLocalization.val
  map_one' := HomogeneousLocalization.val_one
  map_mul' := HomogeneousLocalization.val_mul
  map_zero' := HomogeneousLocalization.val_zero
  map_add' := HomogeneousLocalization.val_add

private lemma awayToL0_unit {s : CRing} (hs : IsUnit (evalZ1 s)) (y : Submonoid.powers s) :
    IsUnit (evalZ1 y.1) := by
  rcases y with ⟨_, k, rfl⟩; rw [map_pow]; exact hs.pow k

private def awayToL0 (s : CRing) (hs : IsUnit (evalZ1 s)) :
    HomogeneousLocalization.Away CGrad s →+* L0 :=
  (IsLocalization.lift (S := Localization.Away s) (awayToL0_unit hs)).comp (valRingHom s)

private lemma awayToL0_mk {d : ℕ} {s : CRing} (hsm : s ∈ CGrad d) (hs : IsUnit (evalZ1 s))
    (n : ℕ) (a : CRing) (ha : a ∈ CGrad (n • d)) :
    awayToL0 s hs (HomogeneousLocalization.Away.mk CGrad hsm n a ha) * (evalZ1 s) ^ n =
      wToL0 (a.1.coeff (n • d)) := by
  have hpow : s ^ n ∈ Submonoid.powers s := ⟨n, rfl⟩
  have hmk : awayToL0 s hs (HomogeneousLocalization.Away.mk CGrad hsm n a ha) =
      IsLocalization.lift (S := Localization.Away s) (awayToL0_unit hs)
        (IsLocalization.mk' (Localization.Away s) a ⟨s ^ n, hpow⟩) := by
    change IsLocalization.lift (S := Localization.Away s) (awayToL0_unit hs)
      (HomogeneousLocalization.Away.mk CGrad hsm n a ha).val = _
    rw [HomogeneousLocalization.Away.val_mk, Localization.mk_eq_mk']
  have hsp : evalZ1 (s ^ n) * awayToL0 s hs (HomogeneousLocalization.Away.mk CGrad hsm n a ha) =
      evalZ1 a := ((IsLocalization.lift_mk'_spec (S := Localization.Away s)
        (awayToL0_unit hs) a _ ⟨s ^ n, hpow⟩).mp hmk.symm).symm
  rw [mul_comm, ← map_pow, hsp, evalZ1_of_mem ha]

private lemma awayToL0_injective {d : ℕ} {s : CRing} (hsm : s ∈ CGrad d) (hs : IsUnit (evalZ1 s)) :
    Function.Injective (awayToL0 s hs) := by
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective CGrad hsm z
  have hv := awayToL0_mk hsm hs n a ha
  rw [hz, zero_mul] at hv
  have hc0 : a.1.coeff (n • d) = 0 := wToL0_injective (by simpa using hv.symm)
  have ha0 : a = 0 := by
    apply Subtype.ext; ext r k
    by_cases h : r = n • d
    · rw [h, hc0]; rfl
    · rw [ha r h]; rfl
  subst ha0; apply HomogeneousLocalization.val_injective
  rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.val_zero, Localization.mk_zero]

private lemma awayToL0_comp_awayMap {d e : ℕ} {s c x : CRing} (hsm : s ∈ CGrad d) (hcm : c ∈ CGrad
    e)
    (hs : IsUnit (evalZ1 s)) (hx : IsUnit (evalZ1 x)) (hxeq : x = s * c)
    (z : HomogeneousLocalization.Away CGrad s) :
    awayToL0 x hx (HomogeneousLocalization.awayMap CGrad hcm hxeq z) = awayToL0 s hs z := by
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective CGrad hsm z
  have hpow : x ^ n ∈ Submonoid.powers x := ⟨n, rfl⟩
  have hval : (HomogeneousLocalization.awayMap CGrad hcm hxeq
      (HomogeneousLocalization.Away.mk CGrad hsm n a ha)).val =
      Localization.mk (a * c ^ n) ⟨x ^ n, hpow⟩ :=
    HomogeneousLocalization.val_awayMap_mk CGrad hcm hxeq (n • d) ⟨a, ha⟩ n
      (SetLike.pow_mem_graded n hsm)
  refine (hs.pow n).mul_left_inj.mp ?_
  have hc : IsUnit (evalZ1 c ^ n) := by
    have : IsUnit ((evalZ1 s * evalZ1 c) ^ n) := by rw [← map_mul, ← hxeq]; exact hx.pow n
    rw [mul_pow] at this; exact isUnit_of_mul_isUnit_right this
  refine hc.mul_left_inj.mp ?_
  have hmul : awayToL0 x hx (HomogeneousLocalization.awayMap CGrad hcm hxeq
      (HomogeneousLocalization.Away.mk CGrad hsm n a ha)) * (evalZ1 s ^ n * evalZ1 c ^ n) =
      evalZ1 a * evalZ1 c ^ n := by
    rw [← mul_pow, ← map_mul, ← hxeq, ← map_pow]
    have hmk : awayToL0 x hx (HomogeneousLocalization.awayMap CGrad hcm hxeq
        (HomogeneousLocalization.Away.mk CGrad hsm n a ha)) =
        IsLocalization.lift (S := Localization.Away x) (awayToL0_unit hx)
          (IsLocalization.mk' (Localization.Away x) (a * c ^ n) ⟨x ^ n, hpow⟩) := by
      change IsLocalization.lift (S := Localization.Away x) (awayToL0_unit hx)
        (HomogeneousLocalization.awayMap CGrad hcm hxeq
          (HomogeneousLocalization.Away.mk CGrad hsm n a ha)).val = _
      rw [hval, Localization.mk_eq_mk']
    have hsp : evalZ1 (x ^ n) * awayToL0 x hx (HomogeneousLocalization.awayMap CGrad hcm hxeq
        (HomogeneousLocalization.Away.mk CGrad hsm n a ha)) = evalZ1 (a * c ^ n) :=
      ((IsLocalization.lift_mk'_spec (S := Localization.Away x) (awayToL0_unit hx)
        (a * c ^ n) _ ⟨x ^ n, hpow⟩).mp hmk.symm).symm
    rw [mul_comm, ← map_pow, hsp, map_mul, map_pow]
  rw [mul_assoc, hmul, awayToL0_mk hsm hs n a ha, evalZ1_of_mem ha]

private lemma mk_term_CRing (j n : ℕ) (c : K) (h1 : j ≤ 3 * n) (h2 : j ≠ 1) :
    Polynomial.C (Polynomial.C c * Polynomial.X ^ j) * Polynomial.X ^ n ∈ CRingSub :=
  (mem_CRingSub_iff _).mpr fun r k hk => by
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole] at hk
    split_ifs at hk with hr
    · subst hr; rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole] at hk
      split_ifs at hk with hkj
      · subst hkj; exact ⟨h1, h2⟩
      · exact absurd rfl hk
    · exact absurd rfl hk

private lemma poly_term_coeff (q : WPoly) (m : ℕ) :
    (Polynomial.C q * Polynomial.X ^ m).coeff m = q := by
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_pos rfl, mul_one]

private lemma awayToL0_mkTerm {d : ℕ} {s : CRing} (hsm : s ∈ CGrad d) (hs : IsUnit (evalZ1 s))
    (n j : ℕ) (c : K) (h1 : j ≤ 3 * (n * d)) (h2 : j ≠ 1) :
    ∃ z : HomogeneousLocalization.Away CGrad s,
      awayToL0 s hs z * evalZ1 s ^ n =
        LaurentPolynomial.C c * LaurentPolynomial.T (j : ℤ) := by
  let m : ℕ := n • d
  have hm : m = n * d := smul_eq_mul n d
  let q : WPoly := Polynomial.C c * Polynomial.X ^ j
  let a : CRing := ⟨Polynomial.C q * Polynomial.X ^ m, mk_term_CRing j m c (hm ▸ h1) h2⟩
  have ha : a ∈ CGrad m := fun r hr => by
    change (Polynomial.C q * Polynomial.X ^ m).coeff r = 0
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, if_neg hr, mul_zero]
  refine ⟨HomogeneousLocalization.Away.mk CGrad hsm n a ha, ?_⟩
  rw [awayToL0_mk hsm hs n a ha, show a.1.coeff m = q from poly_term_coeff q m]
  dsimp only [q]
  rw [map_mul, map_pow, wToL0_C, wToL0_X, T_pow_eq, mul_one]

/-- Coordinate ring isomorphism `Away CGrad (g0 * g2) ≃+* L₀` on `U02`. -/
private def awayU02Equiv : HomogeneousLocalization.Away CGrad (g0 * g2) ≃+* L0 := by
  have hu : IsUnit (evalZ1 (g0 * g2)) := evalZ1_g02 ▸ isUnit_T 3
  refine RingEquiv.ofBijective (awayToL0 (g0 * g2) hu)
    ⟨awayToL0_injective g02_mem hu, fun p => ?_⟩
  suffices hsingle : ∀ (m : ℤ) (c : K),
      ∃ z, awayToL0 (g0 * g2) hu z = LaurentPolynomial.C c * LaurentPolynomial.T m by
    choose zf hzf using hsingle
    refine ⟨∑ m ∈ (lcf p).support, zf m ((lcf p) m), ?_⟩
    rw [map_sum]; conv_rhs => rw [L0_as_sum p]
    exact Finset.sum_congr rfl fun m _ => hzf m _
  intro m c
  let n : ℕ := Int.toNat (max (2 - m) (m + 2)) + 1
  let j : ℕ := (m + 3 * (n : ℤ)).toNat
  have hj : (j : ℤ) = m + 3 * (n : ℤ) := by omega
  obtain ⟨z, hz⟩ := awayToL0_mkTerm g02_mem hu n j c (by omega) (by omega)
  refine ⟨z, (hu.pow n).mul_left_inj.mp ?_⟩
  rw [hz, evalZ1_g02, T_pow_eq, mul_assoc, ← LaurentPolynomial.T_add]
  exact congrArg (fun k => LaurentPolynomial.C c * LaurentPolynomial.T k) (by omega)

/-- Coordinate ring isomorphism `Away CGrad g0 ≃+* A₀` on `U0`. -/
private def awayU0Equiv : HomogeneousLocalization.Away CGrad g0 ≃+* A0 := by
  have hu0 : IsUnit (evalZ1 g0) := evalZ1_g0 ▸ isUnit_one
  have hmem : ∀ z, awayToL0 g0 hu0 z ∈ A0Sub := fun z => by
    obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective CGrad g0_mem z
    have hv := awayToL0_mk g0_mem hu0 n a ha
    rw [evalZ1_g0, one_pow, mul_one, show n • 1 = n by simp] at hv
    rw [hv]; intro m hm
    rw [wToL0_coeff] at hm
    split_ifs at hm with h0m
    · have := ((mem_CRingSub_iff a.1).mp a.2 n m.toNat hm).2; omega
    · exact absurd rfl hm
  refine RingEquiv.ofBijective ((awayToL0 g0 hu0).codRestrict A0Sub.toSubring hmem)
    ⟨fun x y h => awayToL0_injective g0_mem hu0 (congrArg Subtype.val h), ?_⟩
  rintro ⟨p, hp⟩
  suffices hsingle : ∀ (m : ℤ) (c : K), (m = 0 ∨ 2 ≤ m) →
      ∃ z, awayToL0 g0 hu0 z = LaurentPolynomial.C c * LaurentPolynomial.T m by
    have hp' : ∀ m ∈ (lcf p).support, m = 0 ∨ 2 ≤ m :=
      fun m hm => hp m (Finsupp.mem_support_iff.mp hm)
    choose zf hzf using fun (m : (lcf p).support) => hsingle m.1 ((lcf p) m.1) (hp' m.1 m.2)
    refine ⟨∑ m ∈ (lcf p).support.attach, zf m, Subtype.ext ?_⟩
    change awayToL0 g0 hu0 _ = p
    rw [map_sum]; conv_rhs => rw [L0_as_sum p]
    rw [← Finset.sum_attach (lcf p).support]
    exact Finset.sum_congr rfl fun m _ => hzf m
  intro m c hm
  let j : ℕ := m.toNat
  obtain ⟨z, hz⟩ := awayToL0_mkTerm g0_mem hu0 (j + 1) j c (by omega) (by omega)
  rw [evalZ1_g0, one_pow, mul_one] at hz
  exact ⟨z, hz.trans (congrArg (fun k =>
    LaurentPolynomial.C c * LaurentPolynomial.T k) (by omega))⟩

/-- Coordinate ring isomorphism `Away CGrad g2 ≃+* Polynomial K` on `U2`. -/
private lemma awayU2_exists (z : HomogeneousLocalization.Away CGrad g2) :
    ∃ q : Polynomial K, emb2 q = awayToL0 g2 (evalZ1_g2 ▸ isUnit_T 3) z := by
  have hu2 : IsUnit (evalZ1 g2) := evalZ1_g2 ▸ isUnit_T 3
  obtain ⟨n, a, ha, rfl⟩ := HomogeneousLocalization.Away.mk_surjective CGrad g2_mem z
  set p := awayToL0 g2 hu2 (HomogeneousLocalization.Away.mk CGrad g2_mem n a ha)
  have hpe : p = wToL0 (a.1.coeff n) * LaurentPolynomial.T (-(3 * (n : ℤ))) := by
    refine (hu2.pow n).mul_left_inj.mp ?_
    have hv := awayToL0_mk g2_mem hu2 n a ha
    change p * evalZ1 g2 ^ n = _ at hv
    rw [hv, evalZ1_g2, T_pow_eq, mul_assoc, ← LaurentPolynomial.T_add,
      show -(3 * (n : ℤ)) + (n : ℤ) * 3 = 0 by ring, LaurentPolynomial.T_zero, mul_one,
      show n • 1 = n by simp]
  have hneg : ∀ m : ℤ, (lcf p) m ≠ 0 → m ≤ 0 := fun m hm => by
    rw [hpe, L0_mul_T_coeff, wToL0_coeff] at hm
    split_ifs at hm with h0
    · have := ((mem_CRingSub_iff a.1).mp a.2 n _ hm).1; omega
    · exact absurd rfl hm
  refine ⟨∑ m ∈ (lcf p).support,
    Polynomial.C ((lcf p) m) * Polynomial.X ^ (-m).toNat, L0_ext fun m => ?_⟩
  rw [emb2_coeff, Polynomial.finsetSum_coeff]
  by_cases hm : m ≤ 0
  · rw [if_pos hm]
    simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_boole]
    by_cases hms : m ∈ (lcf p).support
    · rw [Finset.sum_eq_single m, if_pos rfl]
      · intro b hb hne
        have := hneg b (Finsupp.mem_support_iff.mp hb); exact if_neg (by omega)
      · intro h; exact absurd hms h
    · rw [Finset.sum_eq_zero, Finsupp.notMem_support_iff.mp hms]
      intro b hb
      have _ := hneg b (Finsupp.mem_support_iff.mp hb)
      have _ : b ≠ m := fun h => hms (h ▸ hb)
      exact if_neg (by omega)
  · rw [if_neg hm]; symm; by_contra hne; exact hm (hneg m hne)

private def awayU2Hom : HomogeneousLocalization.Away CGrad g2 →+* Polynomial K where
  toFun z := (awayU2_exists z).choose
  map_one' := emb2_injective (by rw [(awayU2_exists _).choose_spec, map_one, map_one])
  map_mul' x y := emb2_injective (by
    rw [(awayU2_exists _).choose_spec, map_mul, map_mul, (awayU2_exists x).choose_spec,
      (awayU2_exists y).choose_spec])
  map_zero' := emb2_injective (by rw [(awayU2_exists _).choose_spec, map_zero, map_zero])
  map_add' x y := emb2_injective (by
    rw [(awayU2_exists _).choose_spec, map_add, map_add, (awayU2_exists x).choose_spec,
      (awayU2_exists y).choose_spec])

private lemma awayU2Hom_emb2 (z : HomogeneousLocalization.Away CGrad g2) :
    emb2 (awayU2Hom z) = awayToL0 g2 (evalZ1_g2 ▸ isUnit_T 3) z :=
  (awayU2_exists z).choose_spec

private def awayU2Equiv : HomogeneousLocalization.Away CGrad g2 ≃+* Polynomial K := by
  have hu2 : IsUnit (evalZ1 g2) := evalZ1_g2 ▸ isUnit_T 3
  have hfn : ∀ z, emb2 (awayU2Hom z) = awayToL0 g2 hu2 z := awayU2Hom_emb2
  refine RingEquiv.ofBijective awayU2Hom
    ⟨fun x y h => awayToL0_injective g2_mem hu2 (by rw [← hfn x, ← hfn y, h]), fun q => ?_⟩
  induction q using Polynomial.induction_on' with
  | add q₁ q₂ h₁ h₂ =>
    obtain ⟨z₁, rfl⟩ := h₁; obtain ⟨z₂, rfl⟩ := h₂
    exact ⟨z₁ + z₂, emb2_injective (by rw [hfn, map_add, map_add, hfn, hfn])⟩
  | monomial d c =>
    let n : ℕ := if d = 1 then 1 else d + 1
    let j : ℕ := 3 * n - d
    obtain ⟨z, hz⟩ := awayToL0_mkTerm g2_mem hu2 n j c
      (by dsimp [j, n]; split_ifs <;> omega) (by dsimp [j, n]; split_ifs <;> omega)
    refine ⟨z, emb2_injective ((hu2.pow n).mul_left_inj.mp ?_)⟩
    rw [hfn, hz, ← Polynomial.C_mul_X_pow_eq_monomial, map_mul, emb2_C, emb2_X_pow, evalZ1_g2,
      T_pow_eq, mul_assoc, ← LaurentPolynomial.T_add]
    exact congrArg (fun k => LaurentPolynomial.C c * LaurentPolynomial.T k)
      (by dsimp [j, n]; split_ifs <;> omega)

private lemma awayU2Equiv_emb2 (z : HomogeneousLocalization.Away CGrad g2) :
    emb2 (awayU2Equiv z) = awayToL0 g2 (evalZ1_g2 ▸ isUnit_T 3) z :=
  awayU2Hom_emb2 z

private lemma awayU0_to_U02 (z : HomogeneousLocalization.Away CGrad g0) :
    awayU02Equiv (HomogeneousLocalization.awayMap CGrad g2_mem rfl z) =
      (awayU0Equiv z : L0) :=
  awayToL0_comp_awayMap g0_mem g2_mem (evalZ1_g0 ▸ isUnit_one) (evalZ1_g02 ▸ isUnit_T 3) rfl z

private lemma awayU2_to_U02 (z : HomogeneousLocalization.Away CGrad g2) :
    awayU02Equiv (HomogeneousLocalization.awayMap CGrad g0_mem (mul_comm g0 g2) z) =
      emb2 (awayU2Equiv z) :=
  (awayToL0_comp_awayMap g2_mem g0_mem (evalZ1_g2 ▸ isUnit_T 3) (evalZ1_g02 ▸ isUnit_T 3)
    (mul_comm g0 g2) z).trans (awayU2Equiv_emb2 z).symm

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory Opposite TopologicalSpace
  OMA.S_mo_426104

/-! ### Explicit coordinate-ring isomorphisms on `U0`, `U2`, and `U02 = U0 ⊓ U2` -/

private def ringEquivU0 : Γ(CCurve, U0) ≃+* A0 :=
  (Proj.basicOpenIsoAway CGrad g0 g0_mem zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
    awayU0Equiv

private def ringEquivU2 : Γ(CCurve, U2) ≃+* Polynomial K :=
  (Proj.basicOpenIsoAway CGrad g2 g2_mem zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
    awayU2Equiv

private def ringEquivU02 : Γ(CCurve, U02) ≃+* L0 :=
  ((CCurve.presheaf.mapIso
      (eqToIso U02_eq_basicOpen.symm).op).commRingCatIsoToRingEquiv.trans
    (Proj.basicOpenIsoAway CGrad (g0 * g2) g02_mem
      (by omega)).symm.commRingCatIsoToRingEquiv).trans awayU02Equiv

private lemma awayToSection_awayMap {s c x : CRing} {e : ℕ} (hcm : c ∈ CGrad e)
    (hxeq : x = s * c) (hle : Proj.basicOpen CGrad x ≤ Proj.basicOpen CGrad s)
    (z : HomogeneousLocalization.Away CGrad s) :
    CCurve.presheaf.map (homOfLE hle).op (Proj.awayToSection CGrad s z) =
      Proj.awayToSection CGrad x (HomogeneousLocalization.awayMap CGrad hcm hxeq z) :=
  (ConcreteCategory.congr_hom (Proj.awayMap_awayToSection CGrad hcm hxeq) z).symm

private lemma ringEquivU02_res0 (r : Γ(CCurve, U0)) :
    ringEquivU02 (CCurve.presheaf.map (homOfLE u02_le0).op r) =
      (ringEquivU0 r : L0) := by
  let e0 := Proj.basicOpenIsoAway CGrad g0 g0_mem zero_lt_one
  let e02 := Proj.basicOpenIsoAway CGrad (g0 * g2) g02_mem (by omega)
  obtain ⟨z, rfl⟩ : ∃ z, e0.hom z = r :=
    ⟨e0.inv r, ConcreteCategory.congr_hom e0.inv_hom_id r⟩
  have h0 : ringEquivU0 (e0.hom z) = awayU0Equiv z :=
    congrArg awayU0Equiv (ConcreteCategory.congr_hom e0.hom_inv_id z)
  have hle : Proj.basicOpen CGrad (g0 * g2) ≤ U0 := U02_eq_basicOpen ▸ inf_le_left
  have hmap : CCurve.presheaf.map (eqToHom U02_eq_basicOpen.symm).op
      (CCurve.presheaf.map (homOfLE u02_le0).op (e0.hom z)) =
      e02.hom (HomogeneousLocalization.awayMap CGrad g2_mem rfl z) := by
    have hcomp := ConcreteCategory.congr_hom
      (CCurve.presheaf.map_comp (homOfLE u02_le0).op
        (eqToHom U02_eq_basicOpen.symm).op) (e0.hom z)
    exact hcomp.symm.trans (awayToSection_awayMap g2_mem rfl hle z)
  rw [h0, ← awayU0_to_U02 z]
  change awayU02Equiv (e02.inv (CCurve.presheaf.map (eqToHom U02_eq_basicOpen.symm).op _)) = _
  rw [hmap]
  exact congrArg awayU02Equiv (ConcreteCategory.congr_hom e02.hom_inv_id _)

private lemma ringEquivU02_res2 (r : Γ(CCurve, U2)) :
    ringEquivU02 (CCurve.presheaf.map (homOfLE u02_le2).op r) =
      emb2 (ringEquivU2 r) := by
  let e2 := Proj.basicOpenIsoAway CGrad g2 g2_mem zero_lt_one
  let e02 := Proj.basicOpenIsoAway CGrad (g0 * g2) g02_mem (by omega)
  obtain ⟨z, rfl⟩ : ∃ z, e2.hom z = r :=
    ⟨e2.inv r, ConcreteCategory.congr_hom e2.inv_hom_id r⟩
  have h2 : ringEquivU2 (e2.hom z) = awayU2Equiv z :=
    congrArg awayU2Equiv (ConcreteCategory.congr_hom e2.hom_inv_id z)
  have hle : Proj.basicOpen CGrad (g0 * g2) ≤ U2 := U02_eq_basicOpen ▸ inf_le_right
  have hmap : CCurve.presheaf.map (eqToHom U02_eq_basicOpen.symm).op
      (CCurve.presheaf.map (homOfLE u02_le2).op (e2.hom z)) =
      e02.hom (HomogeneousLocalization.awayMap CGrad g0_mem (mul_comm g0 g2) z) := by
    have hcomp := ConcreteCategory.congr_hom
      (CCurve.presheaf.map_comp (homOfLE u02_le2).op
        (eqToHom U02_eq_basicOpen.symm).op) (e2.hom z)
    exact hcomp.symm.trans (awayToSection_awayMap g0_mem (mul_comm g0 g2) hle z)
  rw [h2, ← awayU2_to_U02 z]
  change awayU02Equiv (e02.inv (CCurve.presheaf.map (eqToHom U02_eq_basicOpen.symm).op _)) = _
  rw [hmap]
  exact congrArg awayU02Equiv (ConcreteCategory.congr_hom e02.hom_inv_id _)

/-- The transition unit `w^d ∈ Γ(CCurve, U02)` and its restriction `wOn W d ∈ Γ(CCurve, W ⊓ U02)`.
-/
private def wUnit (d : ℤ) : Γ(CCurve, U02) := ringEquivU02.symm (LaurentPolynomial.T d)

/-- Abstract two-chart gluing datum on an arbitrary scheme `X`, keeping all sheaf, tensor, and
twisted-power constructions completely generic over `X`. -/
private structure TwoChartDatum where
  X : Scheme.{0}
  V0 : X.Opens
  V2 : X.Opens
  cov : V0 ⊔ V2 = ⊤
  u : ℤ → Γ(X, V0 ⊓ V2)
  u_zero : u 0 = 1
  u_add : ∀ d₁ d₂ : ℤ, u (d₁ + d₂) = u d₁ * u d₂

section GenericTwoChart

variable (D : TwoChartDatum)

private abbrev dU02 (D : TwoChartDatum) : D.X.Opens := D.V0 ⊓ D.V2

private lemma u02_le0 : D.V0 ⊓ D.V2 ≤ D.V0 := inf_le_left
private lemma u02_le2 : D.V0 ⊓ D.V2 ≤ D.V2 := inf_le_right

private def wOn (W : D.X.Opens) (d : ℤ) : Γ(D.X, W ⊓ dU02 D) :=
  D.X.presheaf.map (homOfLE inf_le_right).op (D.u d)

private lemma wOn_zero (W : D.X.Opens) : wOn D W 0 = 1 := by
  rw [wOn, D.u_zero, map_one]

private lemma wOn_add (W : D.X.Opens) (d₁ d₂ : ℤ) :
    wOn D W (d₁ + d₂) = wOn D W d₁ * wOn D W d₂ := by
  rw [wOn, D.u_add, map_mul]; rfl

private lemma wOn_mul_neg (W : D.X.Opens) (d : ℤ) : wOn D W d * wOn D W (-d) = 1 := by
  rw [← wOn_add, add_neg_cancel, wOn_zero]

private lemma wOn_res {D : TwoChartDatum} {W₁ W₂ : D.X.Opens} (h : W₂ ≤ W₁) (d : ℤ) :
    D.X.presheaf.map (homOfLE (inf_le_inf_right (dU02 D) h)).op (wOn D W₁ d) = wOn D W₂ d := by
  simp only [wOn, ← ConcreteCategory.comp_apply, ← D.X.presheaf.map_comp]; rfl
/-! ### Twisted sheaf `twistModule F d = F(d P)` and invertible sheaf `lineBundle d = 𝒪_C(d P)` -/

private structure TwistPair (F : D.X.Modules) (W : D.X.Opens) where
  fst : F.val.obj (op (W ⊓ D.V0))
  snd : F.val.obj (op (W ⊓ D.V2))

private lemma TwistPair.ext {D : TwoChartDatum} {F : D.X.Modules} {W : D.X.Opens} {p q : TwistPair
    D F W}
    (h1 : p.fst = q.fst) (h2 : p.snd = q.snd) : p = q := by
  cases p; cases q; cases h1; cases h2; rfl

private instance instAddCommGroupTwistPair (F : D.X.Modules) (W : D.X.Opens) :
    AddCommGroup (TwistPair D F W) where
  zero := ⟨0, 0⟩
  add p q := ⟨p.1 + q.1, p.2 + q.2⟩
  neg p := ⟨-p.1, -p.2⟩
  sub p q := ⟨p.1 - q.1, p.2 - q.2⟩
  nsmul n p := ⟨n • p.1, n • p.2⟩
  zsmul n p := ⟨n • p.1, n • p.2⟩
  add_assoc _ _ _ := TwistPair.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := TwistPair.ext (zero_add _) (zero_add _)
  add_zero _ := TwistPair.ext (add_zero _) (add_zero _)
  add_comm _ _ := TwistPair.ext (add_comm _ _) (add_comm _ _)
  neg_add_cancel _ := TwistPair.ext (neg_add_cancel _) (neg_add_cancel _)
  sub_eq_add_neg _ _ := TwistPair.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  nsmul_zero _ := TwistPair.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n _ := TwistPair.ext (succ_nsmul _ n) (succ_nsmul _ n)
  zsmul_zero' _ := TwistPair.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n _ := TwistPair.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := TwistPair.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)

private abbrev rcat {D : TwoChartDatum} {V : D.X.Opens} (r : Γ(D.X,
    V)) : D.X.ringCatSheaf.obj.obj (op V) := r

private def msmul {D : TwoChartDatum} {F : D.X.Modules} {V : D.X.Opens} (r : Γ(D.X, V))
    (x : F.val.obj (op V)) : F.val.obj (op V) :=
  @HSMul.hSMul (D.X.ringCatSheaf.obj.obj (op V)) (F.val.obj (op V)) (F.val.obj (op V))
    instHSMul (rcat r) x

private def mres (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁)
    (x : F.val.obj (op V₁)) : F.val.obj (op V₂) :=
  (F.val.map i.op).hom x

private lemma mres_add (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁)
    (x y : F.val.obj (op V₁)) : mres D F i (x + y) = mres D F i x + mres D F i y :=
  (F.val.map i.op).hom.map_add x y

private lemma mres_zero (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁) :
    mres D F i 0 = 0 :=
  (F.val.map i.op).hom.map_zero

private lemma fmap_comp (F : D.X.Modules) {V₁ V₂ V₃ : D.X.Opens} (i : V₂ ⟶ V₁) (j : V₃ ⟶ V₂)
    (x : F.val.obj (op V₁)) :
    mres D F j (mres D F i x) = mres D F (j ≫ i) x :=
  (ConcreteCategory.congr_hom (F.val.map_comp i.op j.op) x).symm

private lemma fmap_eq (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i₁ i₂ : V₂ ⟶ V₁)
    (x : F.val.obj (op V₁)) : mres D F i₁ x = mres D F i₂ x :=
  congrArg (fun k : V₂ ⟶ V₁ => mres D F k x) (Subsingleton.elim i₁ i₂)

private lemma fmap_id' (F : D.X.Modules) {V : D.X.Opens} (i : V ⟶ V) (x : F.val.obj (op V)) :
    mres D F i x = x :=
  (fmap_eq D F i (𝟙 V) x).trans (ConcreteCategory.congr_hom (F.val.map_id (op V)) x)

private lemma fmap_comp_id (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁) (j : V₁ ⟶ V₂)
    (x : F.val.obj (op V₁)) : mres D F j (mres D F i x) = x :=
  (fmap_comp D F i j x).trans (fmap_id' D F (j ≫ i) x)

private lemma rmap_comp {V₁ V₂ V₃ : D.X.Opens} (i : V₂ ⟶ V₁) (j : V₃ ⟶ V₂) (r : Γ(D.X, V₁)) :
    D.X.presheaf.map j.op (D.X.presheaf.map i.op r) = D.X.presheaf.map (j ≫ i).op r :=
  (ConcreteCategory.congr_hom (D.X.presheaf.map_comp i.op j.op) r).symm

private lemma rmap_eq {V₁ V₂ : D.X.Opens} (i₁ i₂ : V₂ ⟶ V₁) (r : Γ(D.X, V₁)) :
    D.X.presheaf.map i₁.op r = D.X.presheaf.map i₂.op r :=
  congrArg (fun k : V₂ ⟶ V₁ => D.X.presheaf.map k.op r) (Subsingleton.elim i₁ i₂)

private lemma rmap_comp_id {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁) (j : V₁ ⟶ V₂) (r : Γ(D.X, V₁)) :
    D.X.presheaf.map j.op (D.X.presheaf.map i.op r) = r :=
  ((rmap_comp D i j r).trans (rmap_eq D (j ≫ i) (𝟙 V₁) r)).trans
    (ConcreteCategory.congr_hom (D.X.presheaf.map_id (op V₁)) r)

private lemma mres_msmul (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁)
    (r : Γ(D.X, V₁)) (x : F.val.obj (op V₁)) :
    mres D F i (msmul r x) = msmul (D.X.presheaf.map i.op r) (mres D F i x) :=
  F.val.map_smul i.op (rcat r) x

private lemma msmul_mul (F : D.X.Modules) {V : D.X.Opens} (r s : Γ(D.X, V))
    (x : F.val.obj (op V)) : msmul (r * s) x = msmul r (msmul s x) :=
  mul_smul (rcat r) (rcat s) x

private lemma msmul_one (F : D.X.Modules) {V : D.X.Opens} (x : F.val.obj (op V)) :
    msmul (1 : Γ(D.X, V)) x = x :=
  one_smul (D.X.ringCatSheaf.obj.obj (op V)) x

private lemma msmul_add (F : D.X.Modules) {V : D.X.Opens} (r : Γ(D.X, V))
    (x y : F.val.obj (op V)) : msmul r (x + y) = msmul r x + msmul r y :=
  smul_add (rcat r) x y

private lemma add_msmul (F : D.X.Modules) {V : D.X.Opens} (r s : Γ(D.X, V))
    (x : F.val.obj (op V)) : msmul (r + s) x = msmul r x + msmul s x :=
  add_smul (rcat r) (rcat s) x

private lemma msmul_zero (F : D.X.Modules) {V : D.X.Opens} (r : Γ(D.X, V)) :
    msmul (F := F) r 0 = 0 :=
  smul_zero (rcat r)

private lemma msmul_comm (F : D.X.Modules) {V : D.X.Opens} (r s : Γ(D.X, V))
    (x : F.val.obj (op V)) : msmul r (msmul s x) = msmul s (msmul r x) := by
  rw [← msmul_mul, ← msmul_mul, mul_comm]

private instance instModuleRingCatTwistPair (F : D.X.Modules) (W : D.X.Opensᵒᵖ) :
    Module (D.X.ringCatSheaf.obj.obj W) (TwistPair D F (unop W)) where
  smul r p :=
    ⟨(D.X.ringCatSheaf.obj.map (homOfLE (inf_le_left : unop W ⊓ D.V0 ≤ unop W)).op r) • p.1,
     (D.X.ringCatSheaf.obj.map (homOfLE (inf_le_left : unop W ⊓ D.V2 ≤ unop W)).op r) • p.2⟩
  one_smul p := TwistPair.ext
    (by have h1 : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V0 ≤ unop W)).op 1 = 1 :=
          map_one _
        show msmul (D.X.presheaf.map _ 1) p.1 = p.1; rw [h1, msmul_one])
    (by have h1 : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V2 ≤ unop W)).op 1 = 1 :=
          map_one _
        show msmul (D.X.presheaf.map _ 1) p.2 = p.2; rw [h1, msmul_one])
  mul_smul r s p := TwistPair.ext
    (by have hm : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V0 ≤ unop W)).op
          ((r : Γ(D.X, unop W)) * s) =
          D.X.presheaf.map (homOfLE inf_le_left).op r *
            D.X.presheaf.map (homOfLE inf_le_left).op s := map_mul _ r s
        exact (congrArg (fun u => msmul u p.1) hm).trans (msmul_mul D F _ _ p.1))
    (by have hm : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V2 ≤ unop W)).op
          ((r : Γ(D.X, unop W)) * s) =
          D.X.presheaf.map (homOfLE inf_le_left).op r *
            D.X.presheaf.map (homOfLE inf_le_left).op s := map_mul _ r s
        exact (congrArg (fun u => msmul u p.2) hm).trans (msmul_mul D F _ _ p.2))
  smul_zero r := TwistPair.ext (msmul_zero D F _) (msmul_zero D F _)
  smul_add r p q := TwistPair.ext (msmul_add D F _ _ _) (msmul_add D F _ _ _)
  add_smul r s p := TwistPair.ext
    (by have ha : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V0 ≤ unop W)).op
          ((r : Γ(D.X, unop W)) + s) =
          D.X.presheaf.map (homOfLE inf_le_left).op r +
            D.X.presheaf.map (homOfLE inf_le_left).op s := map_add _ r s
        exact (congrArg (fun u => msmul u p.1) ha).trans (add_msmul D F _ _ p.1))
    (by have ha : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V2 ≤ unop W)).op
          ((r : Γ(D.X, unop W)) + s) =
          D.X.presheaf.map (homOfLE inf_le_left).op r +
            D.X.presheaf.map (homOfLE inf_le_left).op s := map_add _ r s
        exact (congrArg (fun u => msmul u p.2) ha).trans (add_msmul D F _ _ p.2))
  zero_smul p := TwistPair.ext
    (by have h0 : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V0 ≤ unop W)).op 0 = 0 :=
          map_zero _
        exact (congrArg (fun u => msmul u p.1) h0).trans (zero_smul _ p.1))
    (by have h0 : D.X.presheaf.map (homOfLE (inf_le_left : unop W ⊓ D.V2 ≤ unop W)).op 0 = 0 :=
          map_zero _
        exact (congrArg (fun u => msmul u p.2) h0).trans (zero_smul _ p.2))

private instance instModuleTwistPair (F : D.X.Modules) (W : D.X.Opens) :
    Module (D.X.ringCatSheaf.obj.obj (op W)) (TwistPair D F W) :=
  instModuleRingCatTwistPair D F (op W)

private def twistCarrier (F : D.X.Modules) (d : ℤ) (W : D.X.Opens) :
    Submodule (D.X.ringCatSheaf.obj.obj (op W)) (TwistPair D F W) :=
  { carrier := {p |
      mres D F (homOfLE (inf_le_inf_left W (u02_le0 D))) p.1 =
        msmul (wOn D W d) (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D))) p.2)}
    add_mem' := fun {p q} hp hq => by
      show mres D F _ (p.1 + q.1) = msmul (wOn D W d) (mres D F _ (p.2 + q.2))
      rw [mres_add, mres_add, msmul_add, hp, hq]
    zero_mem' := by
      show mres D F _ 0 = msmul (wOn D W d) (mres D F _ 0)
      rw [mres_zero, mres_zero, msmul_zero]
    smul_mem' := fun r p hp => by
      show mres D F _ (msmul (D.X.presheaf.map _ r) p.1) =
        msmul (wOn D W d) (mres D F _ (msmul (D.X.presheaf.map _ r) p.2))
      rw [mres_msmul, mres_msmul]
      have hr : D.X.presheaf.map (homOfLE (inf_le_inf_left W (u02_le0 D))).op
          (D.X.presheaf.map (homOfLE (inf_le_left : W ⊓ D.V0 ≤ W)).op r) =
          D.X.presheaf.map (homOfLE (inf_le_inf_left W (u02_le2 D))).op
            (D.X.presheaf.map (homOfLE (inf_le_left : W ⊓ D.V2 ≤ W)).op r) :=
        (rmap_comp D _ _ r).trans ((rmap_eq D _ _ r).trans (rmap_comp D _ _ r).symm)
      rw [hr, hp, msmul_comm] }

private def twistPresheaf (F : D.X.Modules) (d : ℤ) :
    PresheafOfModules.{0} D.X.ringCatSheaf.obj where
  obj W := ModuleCat.of (D.X.ringCatSheaf.obj.obj W) (twistCarrier D F d (unop W))
  map {W₁ W₂} i :=
    have h : unop W₂ ≤ unop W₁ := leOfHom i.unop
    ModuleCat.ofHom
      (X := ModuleCat.of (D.X.ringCatSheaf.obj.obj W₁) (twistCarrier D F d (unop W₁)))
      (Y := (ModuleCat.restrictScalars (D.X.ringCatSheaf.obj.map i).hom).obj
        (ModuleCat.of (D.X.ringCatSheaf.obj.obj W₂) (twistCarrier D F d (unop W₂))))
      { toFun := fun p => ⟨⟨mres D F (homOfLE (inf_le_inf_right D.V0 h)) p.1.1,
            mres D F (homOfLE (inf_le_inf_right D.V2 h)) p.1.2⟩, by
          have h1 := congrArg (mres D F (homOfLE (inf_le_inf_right (dU02 D) h))) p.2
          rw [mres_msmul, wOn_res h d, fmap_comp, fmap_comp] at h1
          exact ((fmap_comp D F _ _ p.1.1).trans (fmap_eq D F _ _ p.1.1)).trans
            (h1.trans (congrArg (msmul (wOn D (unop W₂) d))
              ((fmap_eq D F _ _ p.1.2).trans (fmap_comp D F _ _ p.1.2).symm)))⟩
        map_add' := fun p q => Subtype.ext (TwistPair.ext
          (mres_add D F _ p.1.1 q.1.1) (mres_add D F _ p.1.2 q.1.2))
        map_smul' := fun r p => Subtype.ext (TwistPair.ext
          (by refine (mres_msmul D F _ _ p.1.1).trans
                (congrArg (fun u => msmul u _)
                  ((rmap_comp D _ _ r).trans ((rmap_eq D _ _ r).trans (rmap_comp D _ _ r).symm))))
          (by refine (mres_msmul D F _ _ p.1.2).trans
                (congrArg (fun u => msmul u _)
                  ((rmap_comp D _ _ r).trans ((rmap_eq D _ _ r).trans (rmap_comp D _ _ r).symm)))))
                    }
  map_id W := by
    apply ModuleCat.hom_ext; ext p; apply Subtype.ext; apply TwistPair.ext
    · exact fmap_id' D F _ p.1.1
    · exact fmap_id' D F _ p.1.2
  map_comp {W₁ W₂ W₃} i j := by
    apply ModuleCat.hom_ext; ext p; apply Subtype.ext; apply TwistPair.ext
    · exact (fmap_comp D F _ _ p.1.1).symm
    · exact (fmap_comp D F _ _ p.1.2).symm

private lemma mglueInf (F : D.X.Modules) {ι : Type} (V : ι → D.X.Opens) (U : D.X.Opens)
    (s : ∀ a, F.val.obj (op (V a ⊓ U)))
    (hs : ∀ a b, mres D F (homOfLE (inf_le_inf_right U inf_le_left)) (s a) =
      mres D F (homOfLE (inf_le_inf_right U inf_le_right)) (s b)) :
    ∃! g : F.val.obj (op ((⨆ a, V a) ⊓ U)),
      ∀ a, mres D F (homOfLE (inf_le_inf_right U (le_iSup V a))) g = s a := by
  let PF := (SheafOfModules.toSheaf D.X.ringCatSheaf).obj F
  have hF := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing PF.obj).mp PF.property
  let VU : ι → D.X.Opens := fun a => V a ⊓ U
  have hsup : (⨆ a, V a) ⊓ U = ⨆ a, VU a := by
    ext x
    exact ⟨fun ⟨h1, hu⟩ => Opens.mem_iSup.mpr (let ⟨a, ha⟩ := Opens.mem_iSup.mp h1; ⟨a, ha, hu⟩),
      fun h => let ⟨a, ha, hu⟩ := Opens.mem_iSup.mp h; ⟨Opens.mem_iSup.mpr ⟨a, ha⟩, hu⟩⟩
  obtain ⟨g, hg, hu⟩ := hF VU s fun a b => by
    have he : VU a ⊓ VU b = (V a ⊓ V b) ⊓ U := by
      ext x; exact ⟨fun ⟨⟨ha, h0⟩, ⟨hb, _⟩⟩ => ⟨⟨ha, hb⟩, h0⟩,
        fun ⟨⟨ha, hb⟩, h0⟩ => ⟨⟨ha, h0⟩, ⟨hb, h0⟩⟩⟩
    exact ((fmap_eq D F _ _ (s a)).trans (fmap_comp D F _ (eqToHom he) (s a)).symm).trans
      ((congrArg (mres D F (eqToHom he)) (hs a b)).trans
        ((fmap_comp D F _ (eqToHom he) (s b)).trans (fmap_eq D F _ _ (s b))))
  refine ⟨mres D F (eqToHom hsup) g,
    fun a => ((fmap_comp D F _ _ g).trans (fmap_eq D F _ (homOfLE (le_iSup VU a)) g)).trans (hg a),
    fun q hq => ?_⟩
  have heq : mres D F (eqToHom hsup.symm) q = g :=
    hu _ fun a => ((fmap_comp D F _ _ q).trans (fmap_eq D F _ _ q)).trans (hq a)
  exact (fmap_comp_id D F (eqToHom hsup.symm) (eqToHom hsup) q).symm.trans
    (congrArg (mres D F (eqToHom hsup)) heq)

private lemma isSheaf_twistPresheaf (F : D.X.Modules) (d : ℤ) :
    TopCat.Presheaf.IsSheaf (twistPresheaf D F d).presheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι V s hs
  let sv : ∀ {U : D.X.Opens}, (twistPresheaf D F d).obj (op U) → twistCarrier D F d U := id
  obtain ⟨s0, hr0, hu0⟩ := mglueInf D F V D.V0 (fun a => (sv (s a)).1.1)
    (fun a b => congrArg (fun q => (sv q).1.1) (hs a b))
  obtain ⟨s2, hr2, hu2⟩ := mglueInf D F V D.V2 (fun a => (sv (s a)).1.2)
    (fun a b => congrArg (fun q => (sv q).1.2) (hs a b))
  have hcompat : (⟨s0, s2⟩ : TwistPair D F (⨆ a, V a)) ∈ twistCarrier D F d (⨆ a, V a) := by
    set lhs : F.val.obj (op ((⨆ a, V a) ⊓ (dU02 D))) :=
      mres D F (homOfLE (inf_le_inf_left _ (u02_le0 D))) s0
    set rhs : F.val.obj (op ((⨆ a, V a) ⊓ (dU02 D))) :=
      msmul (wOn D (⨆ a, V a) d) (mres D F (homOfLE (inf_le_inf_left _ (u02_le2 D))) s2)
    obtain ⟨_, _, hu02⟩ := mglueInf D F V (dU02 D)
      (fun a => mres D F (homOfLE (inf_le_inf_right (dU02 D) (le_iSup V a))) lhs)
      (fun a b => (fmap_comp D F _ _ lhs).trans
        ((fmap_eq D F _ _ lhs).trans (fmap_comp D F _ _ lhs).symm))
    refine (hu02 lhs fun _ => rfl).trans (hu02 rhs fun a => ?_).symm
    have hl : mres D F (homOfLE (inf_le_inf_right (dU02 D) (le_iSup V a))) lhs =
        mres D F (homOfLE (inf_le_inf_left (V a) (u02_le0 D))) (sv (s a)).1.1 := by
      rw [← hr0 a]; dsimp only [lhs]; rw [fmap_comp, fmap_comp]; exact fmap_eq D F _ _ s0
    have hr : mres D F (homOfLE (inf_le_inf_right (dU02 D) (le_iSup V a))) rhs =
        msmul (wOn D (V a) d) (mres D F (homOfLE (inf_le_inf_left (V a) (u02_le2 D))) (sv (s
          a)).1.2) := by
      dsimp only [rhs]
      rw [mres_msmul, wOn_res (le_iSup V a) d, ← hr2 a, fmap_comp, fmap_comp]
      exact congrArg (msmul (wOn D (V a) d)) (fmap_eq D F _ _ s2)
    exact (hr.trans (sv (s a)).2.symm).trans hl.symm
  exact ⟨(⟨⟨s0, s2⟩, hcompat⟩ : twistCarrier D F d (⨆ a, V a)),
    fun a => Subtype.ext (TwistPair.ext (hr0 a) (hr2 a)),
    fun q hq => Subtype.ext (TwistPair.ext
      (hu0 (sv q).1.1 fun a => congrArg (fun u => (sv u).1.1) (hq a))
      (hu2 (sv q).1.2 fun a => congrArg (fun u => (sv u).1.2) (hq a)))⟩

private def twistModule (F : D.X.Modules) (d : ℤ) : D.X.Modules where
  val := twistPresheaf D F d
  isSheaf := isSheaf_twistPresheaf D F d

private def lineBundle (d : ℤ) : D.X.Modules :=
  twistModule D (SheafOfModules.unit D.X.ringCatSheaf) d

private abbrev usec {D : TwoChartDatum} {V : D.X.Opens}
    (r : (SheafOfModules.unit D.X.ringCatSheaf).val.obj (op V)) : Γ(D.X, V) := r

private abbrev tsec {D : TwoChartDatum} {F : D.X.Modules} {d : ℤ} {W : D.X.Opens}
    (p : (twistModule D F d).val.obj (op W)) : twistCarrier D F d W := p

private abbrev tmk {D : TwoChartDatum} {F : D.X.Modules} {d : ℤ} {W : D.X.Opens}
    (s0 : F.val.obj (op (W ⊓ D.V0))) (s2 : F.val.obj (op (W ⊓ D.V2)))
    (h : (mres D F (homOfLE (inf_le_inf_left W (u02_le0 D))) s0 : F.val.obj (op (W ⊓ (dU02 D)))) =
      msmul (wOn D W d) (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D))) s2)) :
    ((twistModule D F d).val.obj (op W)) :=
  (⟨⟨s0, s2⟩, h⟩ : twistCarrier D F d W)

/-- Over any `W ≤ D.V0`, `((twistModule F d).val.obj (op W)) ≃ (F.val.obj (op W))` via `p ↦ p.1`.
-/
private def twistTriv0 (F : D.X.Modules) (d : ℤ) {W : D.X.Opens} (hW : W ≤ D.V0) :
    ((twistModule D F d).val.obj (op W)) ≃ (F.val.obj (op W)) where
  toFun p := mres D F (eqToHom (inf_eq_left.mpr hW).symm) (tsec p).1.1
  invFun m :=
    have h0 : W ⊓ D.V0 = W := inf_eq_left.mpr hW
    have h2 : W ⊓ D.V2 = W ⊓ (dU02 D) := by
      ext x; exact ⟨fun ⟨h1, h3⟩ => ⟨h1, hW h1, h3⟩, fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩⟩
    tmk (mres D F (eqToHom h0) m)
      (mres D F (eqToHom h2) (msmul (wOn D W (-d)) (mres D F (homOfLE inf_le_left) m))) (by
      have hl : (mres D F (homOfLE (inf_le_inf_left W (u02_le0 D)))
          (mres D F (eqToHom h0) m) : F.val.obj (op (W ⊓ (dU02 D)))) =
          mres D F (homOfLE inf_le_left) m := by
        exact (fmap_comp D F _ _ _).trans (fmap_eq D F _ _ _)
      have hr : (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D)))
          (mres D F (eqToHom h2)
            (msmul (wOn D W (-d)) (mres D F (homOfLE inf_le_left) m))) : F.val.obj (op (W ⊓ (dU02
              D)))) =
          msmul (wOn D W (-d)) (mres D F (homOfLE inf_le_left) m) := by
        exact fmap_comp_id D F _ _ _
      rw [hl, hr]
      rw [← msmul_mul, wOn_mul_neg, msmul_one])
  left_inv p := by
    apply Subtype.ext; apply TwistPair.ext
    · dsimp only; exact fmap_comp_id D F _ _ _
    · dsimp only
      have h2 : W ⊓ D.V2 = W ⊓ (dU02 D) := by
        ext x; exact ⟨fun ⟨h1, h3⟩ => ⟨h1, hW h1, h3⟩, fun ⟨h1, _, h3⟩ => ⟨h1, h3⟩⟩
      have heq : (mres D F (homOfLE (inf_le_left : W ⊓ (dU02 D) ≤ W))
          (mres D F (eqToHom (inf_eq_left.mpr hW).symm) (tsec p).1.1) : F.val.obj (op (W ⊓ (dU02
            D)))) =
          mres D F (homOfLE (inf_le_inf_left W (u02_le0 D))) (tsec p).1.1 := by
        exact (fmap_comp D F _ _ _).trans (fmap_eq D F _ _ _)
      have hmul : msmul (wOn D W (-d))
          (msmul (wOn D W d) (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D)))
            (tsec p).1.2)) =
          mres D F (homOfLE (inf_le_inf_left W (u02_le2 D))) (tsec p).1.2 := by
        rw [← msmul_mul, mul_comm, wOn_mul_neg, msmul_one]
      have hp : mres D F (homOfLE (inf_le_inf_left W (u02_le0 D))) (tsec p).1.1 =
          msmul (wOn D W d) (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D))) (tsec p).1.2) :=
            (tsec p).2
      rw [heq, hp, hmul]; exact fmap_comp_id D F _ _ _
  right_inv m := by
    dsimp only; exact fmap_comp_id D F _ _ _

private lemma twistTriv0_add (F : D.X.Modules) (d : ℤ) {W : D.X.Opens} (hW : W ≤ D.V0)
    (p q : (twistModule D F d).val.obj (op W)) :
    twistTriv0 D F d hW (p + q) = twistTriv0 D F d hW p + twistTriv0 D F d hW q :=
  mres_add D F (eqToHom (inf_eq_left.mpr hW).symm) (tsec p).1.1 (tsec q).1.1

private lemma twistTriv0_smul (F : D.X.Modules) (d : ℤ) {W : D.X.Opens} (hW : W ≤ D.V0)
    (r : Γ(D.X, W)) (p : (twistModule D F d).val.obj (op W)) :
    twistTriv0 D F d hW (msmul r p) = msmul r (twistTriv0 D F d hW p) := by
  change (mres D F (eqToHom (inf_eq_left.mpr hW).symm)
    (msmul (D.X.presheaf.map (homOfLE inf_le_left).op r) (tsec p).1.1) : F.val.obj (op W)) = _
  exact (mres_msmul D F _ _ _).trans (congrArg (fun u => msmul u _) (rmap_comp_id D _ _ r))

/-- Over any `W ≤ D.V2`, `((twistModule F d).val.obj (op W)) ≃ (F.val.obj (op W))` via `p ↦ p.2`.
-/
private def twistTriv2 (F : D.X.Modules) (d : ℤ) {W : D.X.Opens} (hW : W ≤ D.V2) :
    ((twistModule D F d).val.obj (op W)) ≃ (F.val.obj (op W)) where
  toFun p := mres D F (eqToHom (inf_eq_left.mpr hW).symm) (tsec p).1.2
  invFun m :=
    have h2 : W ⊓ D.V2 = W := inf_eq_left.mpr hW
    have h0 : W ⊓ D.V0 = W ⊓ (dU02 D) := by
      ext x; exact ⟨fun ⟨h1, h3⟩ => ⟨h1, h3, hW h1⟩, fun ⟨h1, h3, _⟩ => ⟨h1, h3⟩⟩
    tmk (mres D F (eqToHom h0) (msmul (wOn D W d) (mres D F (homOfLE inf_le_left) m)))
      (mres D F (eqToHom h2) m) (by
      have hl : (mres D F (homOfLE (inf_le_inf_left W (u02_le0 D)))
          (mres D F (eqToHom h0)
            (msmul (wOn D W d) (mres D F (homOfLE inf_le_left) m))) : F.val.obj (op (W ⊓ (dU02
              D)))) =
          msmul (wOn D W d) (mres D F (homOfLE inf_le_left) m) := by
        exact fmap_comp_id D F _ _ _
      have hr : (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D)))
          (mres D F (eqToHom h2) m) : F.val.obj (op (W ⊓ (dU02 D)))) =
          mres D F (homOfLE inf_le_left) m := by
        exact (fmap_comp D F _ _ _).trans (fmap_eq D F _ _ _)
      rw [hl, hr])
  left_inv p := by
    apply Subtype.ext; apply TwistPair.ext
    · dsimp only
      have h0 : W ⊓ D.V0 = W ⊓ (dU02 D) := by
        ext x; exact ⟨fun ⟨h1, h3⟩ => ⟨h1, h3, hW h1⟩, fun ⟨h1, h3, _⟩ => ⟨h1, h3⟩⟩
      have heq : (mres D F (homOfLE (inf_le_left : W ⊓ (dU02 D) ≤ W))
          (mres D F (eqToHom (inf_eq_left.mpr hW).symm) (tsec p).1.2) : F.val.obj (op (W ⊓ (dU02
            D)))) =
          mres D F (homOfLE (inf_le_inf_left W (u02_le2 D))) (tsec p).1.2 := by
        exact (fmap_comp D F _ _ _).trans (fmap_eq D F _ _ _)
      have hp : mres D F (homOfLE (inf_le_inf_left W (u02_le0 D))) (tsec p).1.1 =
          msmul (wOn D W d)
            (mres D F (homOfLE (inf_le_inf_left W (u02_le2 D))) (tsec p).1.2) :=
        (tsec p).2
      rw [heq, ← hp]; exact fmap_comp_id D F _ _ _
    · dsimp only; exact fmap_comp_id D F _ _ _
  right_inv m := by
    dsimp only; exact fmap_comp_id D F _ _ _

private lemma twistTriv2_add (F : D.X.Modules) (d : ℤ) {W : D.X.Opens} (hW : W ≤ D.V2)
    (p q : (twistModule D F d).val.obj (op W)) :
    twistTriv2 D F d hW (p + q) = twistTriv2 D F d hW p + twistTriv2 D F d hW q :=
  mres_add D F (eqToHom (inf_eq_left.mpr hW).symm) (tsec p).1.2 (tsec q).1.2

private lemma twistTriv2_smul (F : D.X.Modules) (d : ℤ) {W : D.X.Opens} (hW : W ≤ D.V2)
    (r : Γ(D.X, W)) (p : (twistModule D F d).val.obj (op W)) :
    twistTriv2 D F d hW (msmul r p) = msmul r (twistTriv2 D F d hW p) := by
  change (mres D F (eqToHom (inf_eq_left.mpr hW).symm)
    (msmul (D.X.presheaf.map (homOfLE inf_le_left).op r) (tsec p).1.2) : F.val.obj (op W)) = _
  exact (mres_msmul D F _ _ _).trans (congrArg (fun u => msmul u _) (rmap_comp_id D _ _ r))

private def moduleCatIsoOfEquiv {R : Type} [Ring R] (M N : ModuleCat.{0} R)
    (e : M ≃ N) (hadd : ∀ x y : M, e (x + y) = e x + e y)
    (hsmul : ∀ (r : R) (x : M), e (r • x) = r • e x) : M ≅ N :=
  LinearEquiv.toModuleIso
    { e with map_add' := hadd, map_smul' := hsmul }

/-- Restriction isomorphism `(twistModule F d).restrict D.V0.ι ≅ F.restrict D.V0.ι`. -/
private def twistRestrictIso0 (F : D.X.Modules) (d : ℤ) :
    (twistModule D F d).restrict D.V0.ι ≅ F.restrict D.V0.ι := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => ?_) fun {V₁ V₂} i => ?_)
  · have hV : D.V0.ι ''ᵁ unop V ≤ D.V0 := (D.V0.ι.image_le_opensRange _).trans (by simp)
    exact moduleCatIsoOfEquiv (((twistModule D F d).restrict D.V0.ι).val.obj V)
      ((F.restrict D.V0.ι).val.obj V) (twistTriv0 D F d hV)
      (fun p q => twistTriv0_add D F d hV p q)
      (fun r p => twistTriv0_smul D F d hV ((D.V0.ι.appIso (unop V)).inv r) p)
  · apply ModuleCat.hom_ext; ext x
    have hV₁ : D.V0.ι ''ᵁ unop V₁ ≤ D.V0 := (D.V0.ι.image_le_opensRange _).trans (by simp)
    have hV₂ : D.V0.ι ''ᵁ unop V₂ ≤ D.V0 := (D.V0.ι.image_le_opensRange _).trans (by simp)
    have him : D.V0.ι ''ᵁ unop V₂ ≤ D.V0.ι ''ᵁ unop V₁ :=
      leOfHom ((Scheme.Hom.opensFunctor D.V0.ι).map i.unop)
    show mres D F (eqToHom (inf_eq_left.mpr hV₂).symm)
        (mres D F (homOfLE (inf_le_inf_right D.V0 him)) (tsec x).1.1) =
      mres D F (homOfLE him) (mres D F (eqToHom (inf_eq_left.mpr hV₁).symm) (tsec x).1.1)
    rw [fmap_comp, fmap_comp]; exact fmap_eq D F _ _ _

/-- Restriction isomorphism `(twistModule F d).restrict D.V2.ι ≅ F.restrict D.V2.ι`. -/
private def twistRestrictIso2 (F : D.X.Modules) (d : ℤ) :
    (twistModule D F d).restrict D.V2.ι ≅ F.restrict D.V2.ι := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => ?_) fun {V₁ V₂} i => ?_)
  · have hV : D.V2.ι ''ᵁ unop V ≤ D.V2 := (D.V2.ι.image_le_opensRange _).trans (by simp)
    exact moduleCatIsoOfEquiv (((twistModule D F d).restrict D.V2.ι).val.obj V)
      ((F.restrict D.V2.ι).val.obj V) (twistTriv2 D F d hV)
      (fun p q => twistTriv2_add D F d hV p q)
      (fun r p => twistTriv2_smul D F d hV ((D.V2.ι.appIso (unop V)).inv r) p)
  · apply ModuleCat.hom_ext; ext x
    have hV₁ : D.V2.ι ''ᵁ unop V₁ ≤ D.V2 := (D.V2.ι.image_le_opensRange _).trans (by simp)
    have hV₂ : D.V2.ι ''ᵁ unop V₂ ≤ D.V2 := (D.V2.ι.image_le_opensRange _).trans (by simp)
    have him : D.V2.ι ''ᵁ unop V₂ ≤ D.V2.ι ''ᵁ unop V₁ :=
      leOfHom ((Scheme.Hom.opensFunctor D.V2.ι).map i.unop)
    show mres D F (eqToHom (inf_eq_left.mpr hV₂).symm)
        (mres D F (homOfLE (inf_le_inf_right D.V2 him)) (tsec x).1.2) =
      mres D F (homOfLE him) (mres D F (eqToHom (inf_eq_left.mpr hV₁).symm) (tsec x).1.2)
    rw [fmap_comp, fmap_comp]; exact fmap_eq D F _ _ _

/-- `L = lineBundle 1 = 𝒪_C(P)` is an invertible sheaf on `D.X`! -/
private theorem isInvertibleSheaf_L : IsInvertibleSheaf (lineBundle D 1) := by
  intro x
  have hx : x ∈ D.V0 ⊔ D.V2 := D.cov.symm ▸ trivial
  rcases Opens.mem_sup.mp hx with hx0 | hx2
  · exact ⟨D.V0, hx0, ⟨twistRestrictIso0 D _ 1 ≪≫ Scheme.Modules.restrictUnitIso D.V0.ι⟩⟩
  · exact ⟨D.V2, hx2, ⟨twistRestrictIso2 D _ 1 ≪≫ Scheme.Modules.restrictUnitIso D.V2.ι⟩⟩

/-- Canonical presheaf morphism `F.val ⊗ (lineBundle d).val ⟶ (twistModule F d).val`, which is an
isomorphism over every `W ≤ D.V0` and every `W ≤ D.V2`, hence induces a sheaf isomorphism
`moduleTensor F (lineBundle D d) ≅ twistModule D F d`! -/
private lemma bijective_of_tmul_triv {R M L T : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] [AddCommGroup T] [Module R T]
    (f : TensorProduct R M L →ₗ[R] T) (trF : T ≃ M)
    (hFadd : ∀ x y : T, trF (x + y) = trF x + trF y) (hF0 : trF 0 = 0)
    (eL : L ≃ₗ[R] R)
    (hcomp : ∀ (m : M) (p : L), trF (f (TensorProduct.tmul R m p)) = eL p • m) :
    Function.Bijective f := by
  have hlin : ∀ z, TensorProduct.tmul R (trF (f z)) (eL.symm 1) = z := fun z => by
    induction z using TensorProduct.induction_on with
    | zero => rw [map_zero, hF0, TensorProduct.zero_tmul]
    | tmul m p =>
      rw [hcomp, TensorProduct.smul_tmul, ← eL.symm.map_smul, smul_eq_mul, mul_one,
        eL.symm_apply_apply]
    | add x y hx hy => rw [map_add, hFadd, TensorProduct.add_tmul, hx, hy]
  refine (Function.Bijective.of_comp_iff' trF.bijective f).mp
    ⟨fun z₁ z₂ hz => (hlin z₁).symm.trans
        ((congrArg (fun v => TensorProduct.tmul R v (eL.symm 1)) hz).trans (hlin z₂)),
     fun m => ⟨TensorProduct.tmul R m (eL.symm 1), by
        change trF (f _) = m; rw [hcomp, eL.apply_symm_apply, one_smul]⟩⟩

private def mkTensorBilin {R M L T : Type} [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup L] [Module R L] [AddCommGroup T] [Module R T]
    (fn : M → L → T)
    (haL : ∀ m p q, fn m (p + q) = fn m p + fn m q)
    (hsL : ∀ m (r : R) p, fn m (r • p) = r • fn m p)
    (haM : ∀ m₁ m₂ p, fn (m₁ + m₂) p = fn m₁ p + fn m₂ p)
    (hsM : ∀ (r : R) m p, fn (r • m) p = r • fn m p) :
    TensorProduct R M L →ₗ[R] T :=
  TensorProduct.lift
    { toFun := fun m => { toFun := fn m, map_add' := haL m, map_smul' := hsL m }
      map_add' := fun m₁ m₂ => LinearMap.ext (haM m₁ m₂)
      map_smul' := fun r m => LinearMap.ext (hsM r m) }

private def twistTensorPair (F : D.X.Modules) (d : ℤ) (W : D.X.Opens)
    (m : F.val.obj (op W)) (p : (lineBundle D d).val.obj (op W)) :
    (twistModule D F d).val.obj (op W) :=
  tmk (msmul (usec (tsec p).1.1) (mres D F (homOfLE inf_le_left) m))
    (msmul (usec (tsec p).1.2) (mres D F (homOfLE inf_le_left) m)) (by
    show mres D F _ (msmul _ _) = msmul (wOn D W d) (mres D F _ (msmul _ _))
    rw [mres_msmul, mres_msmul, fmap_comp, fmap_comp]
    have hp : (D.X.presheaf.map (homOfLE (inf_le_inf_left W (u02_le0 D))).op
          (usec (tsec p).1.1) : Γ(D.X, W ⊓ (dU02 D))) =
        wOn D W d * (D.X.presheaf.map (homOfLE (inf_le_inf_left W (u02_le2 D))).op
          (usec (tsec p).1.2) : Γ(D.X, W ⊓ (dU02 D))) := (tsec p).2
    rw [hp, msmul_mul]
    exact congrArg (fun v => msmul (wOn D W d) (msmul _ v)) (fmap_eq D F _ _ m))

private def twistTensorPreApp (F : D.X.Modules) (d : ℤ) (W : D.X.Opensᵒᵖ) :
    (@tensorObj (PresheafOfModules.{0} (D.X.presheaf ⋙ forget₂ CommRingCat RingCat)) _ _
      F.val (lineBundle D d).val).obj W ⟶ (twistModule D F d).val.obj W :=
  let R := D.X.ringCatSheaf.obj.obj W
  letI : CommRing R := inferInstanceAs (CommRing Γ(D.X, unop W))
  ModuleCat.ofHom (R := R)
    (X := ModuleCat.of R (TensorProduct R (F.val.obj W) ((lineBundle D d).val.obj W)))
    (Y := (twistModule D F d).val.obj W)
    (mkTensorBilin (R := R) (twistTensorPair D F d (unop W))
      (fun _ _ _ => Subtype.ext (TwistPair.ext (add_msmul D F _ _ _) (add_msmul D F _ _ _)))
      (fun _ r p => Subtype.ext (TwistPair.ext
        (msmul_mul D F (D.X.presheaf.map (homOfLE inf_le_left).op r) (usec (tsec p).1.1) _)
        (msmul_mul D F (D.X.presheaf.map (homOfLE inf_le_left).op r) (usec (tsec p).1.2) _)))
      (fun m₁ m₂ _ => Subtype.ext (TwistPair.ext
        (by show msmul _ (mres D F _ (m₁ + m₂)) = _; rw [mres_add, msmul_add]; rfl)
        (by show msmul _ (mres D F _ (m₁ + m₂)) = _; rw [mres_add, msmul_add]; rfl)))
      (fun r m _ => Subtype.ext (TwistPair.ext
        ((congrArg (msmul _) (mres_msmul D F (homOfLE inf_le_left) r m)).trans
          (msmul_comm D F _ _ _))
        ((congrArg (msmul _) (mres_msmul D F (homOfLE inf_le_left) r m)).trans
          (msmul_comm D F _ _ _)))))

private lemma twistTensorPreApp_tmul (F : D.X.Modules) (d : ℤ) (W : D.X.Opens)
    (m : F.val.obj (op W)) (p : (lineBundle D d).val.obj (op W)) :
    let R := D.X.ringCatSheaf.obj.obj (op W)
    letI : CommRing R := inferInstanceAs (CommRing Γ(D.X, W))
    (twistTensorPreApp D F d (op W)).hom (TensorProduct.tmul R m p) =
      twistTensorPair D F d W m p :=
  rfl

private def twistTensorPreHom (F : D.X.Modules) (d : ℤ) :
    @tensorObj (PresheafOfModules.{0} (D.X.presheaf ⋙ forget₂ CommRingCat RingCat)) _ _
      F.val (lineBundle D d).val ⟶ (twistModule D F d).val where
  app := twistTensorPreApp D F d
  naturality {W₁ W₂} i := by
    have hnat : ∀ (m : F.val.obj W₁) (p : (lineBundle D d).val.obj W₁),
        twistTensorPair D F d (unop W₂) (mres D F i.unop m) ((lineBundle D d).val.map i p) =
          (twistModule D F d).val.map i (twistTensorPair D F d (unop W₁) m p) := fun m p => by
      apply Subtype.ext; apply TwistPair.ext
      · have hm := mres_msmul D F (homOfLE (inf_le_inf_right D.V0 (leOfHom i.unop)))
          (usec (tsec p).1.1) (mres D F (homOfLE inf_le_left) m)
        refine (?_ : _ = _).trans hm.symm
        have hf1 := fmap_comp D F (homOfLE (inf_le_left : unop W₁ ⊓ D.V0 ≤ unop W₁))
          (homOfLE (inf_le_inf_right D.V0 (leOfHom i.unop))) m
        have hf2 := fmap_comp D F i.unop (homOfLE (inf_le_left : unop W₂ ⊓ D.V0 ≤ unop W₂)) m
        exact congrArg (msmul _) ((hf2.trans (fmap_eq D F _ _ m)).trans hf1.symm)
      · have hm := mres_msmul D F (homOfLE (inf_le_inf_right D.V2 (leOfHom i.unop)))
          (usec (tsec p).1.2) (mres D F (homOfLE inf_le_left) m)
        refine (?_ : _ = _).trans hm.symm
        have hf1 := fmap_comp D F (homOfLE (inf_le_left : unop W₁ ⊓ D.V2 ≤ unop W₁))
          (homOfLE (inf_le_inf_right D.V2 (leOfHom i.unop))) m
        have hf2 := fmap_comp D F i.unop (homOfLE (inf_le_left : unop W₂ ⊓ D.V2 ≤ unop W₂)) m
        exact congrArg (msmul _) ((hf2.trans (fmap_eq D F _ _ m)).trans hf1.symm)
    let R₁ := D.X.ringCatSheaf.obj.obj W₁
    let _ : CommRing R₁ := inferInstanceAs (CommRing Γ(D.X, unop W₁))
    apply ModuleCat.hom_ext
    exact TensorProduct.ext' hnat

private lemma isIso_twistTensorPreHom_of_le (F : D.X.Modules) (d : ℤ) {W : D.X.Opens}
    (hW : W ≤ D.V0 ∨ W ≤ D.V2) : Function.Bijective ((twistTensorPreHom D F d).app (op W)) := by
  let R := D.X.ringCatSheaf.obj.obj (op W)
  let _ : CommRing R := inferInstanceAs (CommRing Γ(D.X, W))
  rcases hW with h0 | h2
  · exact bijective_of_tmul_triv (R := R) ((twistTensorPreHom D F d).app (op W)).hom
      (twistTriv0 D F d h0) (fun x y => twistTriv0_add D F d h0 x y) (mres_zero D F _)
      { toFun := fun p => twistTriv0 D _ d h0 p
        invFun := fun r => (twistTriv0 D _ d h0).symm r
        left_inv := (twistTriv0 D _ d h0).left_inv
        right_inv := (twistTriv0 D _ d h0).right_inv
        map_add' := fun p q => twistTriv0_add D _ d h0 p q
        map_smul' := fun r p => twistTriv0_smul D _ d h0 r p }
      fun m p => by
        show mres D F (eqToHom (inf_eq_left.mpr h0).symm)
          (msmul (usec (tsec p).1.1) (mres D F (homOfLE inf_le_left) m)) = _
        rw [mres_msmul, fmap_comp_id]; rfl
  · exact bijective_of_tmul_triv (R := R) ((twistTensorPreHom D F d).app (op W)).hom
      (twistTriv2 D F d h2) (fun x y => twistTriv2_add D F d h2 x y) (mres_zero D F _)
      { toFun := fun p => twistTriv2 D _ d h2 p
        invFun := fun r => (twistTriv2 D _ d h2).symm r
        left_inv := (twistTriv2 D _ d h2).left_inv
        right_inv := (twistTriv2 D _ d h2).right_inv
        map_add' := fun p q => twistTriv2_add D _ d h2 p q
        map_smul' := fun r p => twistTriv2_smul D _ d h2 r p }
      fun m p => by
        show mres D F (eqToHom (inf_eq_left.mpr h2).symm)
          (msmul (usec (tsec p).1.2) (mres D F (homOfLE inf_le_left) m)) = _
        rw [mres_msmul, fmap_comp_id]; rfl

/-- Canonical sheaf isomorphism `moduleTensor F (lineBundle d) ≅ twistModule F d`! -/
private def twistTensorIso (F : D.X.Modules) (d : ℤ) :
    moduleTensor F (lineBundle D d) ≅ twistModule D F d := by
  let S := PresheafOfModules.sheafification (𝟙 D.X.ringCatSheaf.obj)
  let adj := PresheafOfModules.sheafificationAdjunction (𝟙 D.X.ringCatSheaf.obj)
  let cIso := (asIso adj.counit).app (twistModule D F d)
  have hIso : IsIso (S.map (twistTensorPreHom D F d)) := by
    let J := Opens.grothendieckTopology D.X
    have hcovS : ∀ W : D.X.Opens,
        Sieve.ofArrows (fun b : Bool => if b then W ⊓ D.V0 else W ⊓ D.V2)
          (fun b => homOfLE (by cases b <;> exact inf_le_left)) ∈ J W := fun W pt hpt => by
      rcases Opens.mem_sup.mp (D.cov.symm ▸ trivial : pt ∈ D.V0 ⊔ D.V2) with h0 | h2
      · exact ⟨W ⊓ D.V0, homOfLE inf_le_left, Sieve.ofArrows_mk _ _ true, ⟨hpt, h0⟩⟩
      · exact ⟨W ⊓ D.V2, homOfLE inf_le_left, Sieve.ofArrows_mk _ _ false, ⟨hpt, h2⟩⟩
    let ψ := (PresheafOfModules.toPresheaf D.X.ringCatSheaf.obj).map (twistTensorPreHom D F d)
    have _ : Presheaf.IsLocallyInjective J ψ := by
      refine ⟨fun {W} x y hxy => J.superset_covering ?_ (hcovS W.unop)⟩
      intro V i hi
      rcases hi with ⟨Z, g, u, ⟨b⟩, fac⟩
      have hV : V ≤ D.V0 ∨ V ≤ D.V2 := by
        cases b
        · exact Or.inr ((leOfHom g).trans inf_le_right)
        · exact Or.inl ((leOfHom g).trans inf_le_right)
      apply (isIso_twistTensorPreHom_of_le D F d hV).1
      have hnx := ConcreteCategory.congr_hom (ψ.naturality i.op) x
      have hny := ConcreteCategory.congr_hom (ψ.naturality i.op) y
      exact hnx.trans ((congrArg ((twistModule D F d).val.map i.op) hxy).trans hny.symm)
    have _ : Presheaf.IsLocallySurjective J ψ := by
      refine ⟨fun {W} y => J.superset_covering ?_ (hcovS W)⟩
      intro V i hi
      rcases hi with ⟨Z, g, u, ⟨b⟩, fac⟩
      have hV : V ≤ D.V0 ∨ V ≤ D.V2 := by
        cases b
        · exact Or.inr ((leOfHom g).trans inf_le_right)
        · exact Or.inl ((leOfHom g).trans inf_le_right)
      exact (isIso_twistTensorPreHom_of_le D F d hV).2 ((twistModule D F d).val.map i.op y)
    rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf D.X.ringCatSheaf)]
    have hW : J.W ψ := J.W_of_isLocallyBijective ψ
    exact CategoryTheory.Localization.inverts (presheafToSheaf J AddCommGrpCat.{0}) J.W ψ hW
  exact (@asIso _ _ _ _ (S.map (twistTensorPreHom D F d)) hIso) ≪≫ cIso

/-- Additive law `twistModule (twistModule F d₁) d₂ ≅ twistModule F (d₁ + d₂)`! -/
private def twistTwistAppIso (F : D.X.Modules) (d₁ d₂ : ℤ) (W : D.X.Opensᵒᵖ) :
    (twistModule D (twistModule D F d₁) d₂).val.obj W ≅ (twistModule D F (d₁ + d₂)).val.obj W := by
  have h0 : unop W ⊓ D.V0 ≤ D.V0 := inf_le_right
  have h2 : unop W ⊓ D.V2 ≤ D.V2 := inf_le_right
  have h020 : (unop W ⊓ (dU02 D)) ⊓ D.V0 = unop W ⊓ (dU02 D) := by
    ext x; exact ⟨fun ⟨h, _⟩ => h, fun ⟨hx, hx0, hx2⟩ => ⟨⟨hx, hx0, hx2⟩, hx0⟩⟩
  have h022 : (unop W ⊓ (dU02 D)) ⊓ D.V2 = unop W ⊓ (dU02 D) := by
    ext x; exact ⟨fun ⟨h, _⟩ => h, fun ⟨hx, hx0, hx2⟩ => ⟨⟨hx, hx0, hx2⟩, hx2⟩⟩
  let t0 := twistTriv0 D F d₁ h0
  let t2 := twistTriv2 D F d₁ h2
  have hto : ∀ p : twistCarrier D (twistModule D F d₁) d₂ (unop W),
      (⟨t0 p.1.1, t2 p.1.2⟩ : TwistPair D F (unop W)) ∈ twistCarrier D F (d₁ + d₂) (unop W) :=
    fun p => by
        have hp := congrArg (fun q : Γ(twistModule D F d₁, unop W ⊓ (dU02 D)) =>
          (mres D F (eqToHom h020.symm) (tsec q).1.1 : F.val.obj (op (unop W ⊓ (dU02 D))))) p.2
        have hl : (mres D F (eqToHom h020.symm)
            (tsec ((twistModule D F d₁).val.map
              (homOfLE (inf_le_inf_left (unop W) (u02_le0 D))).op p.1.1)).1.1 :
            F.val.obj (op (unop W ⊓ (dU02 D)))) =
            mres D F (homOfLE (inf_le_inf_left (unop W) (u02_le0 D)))
              (t0 p.1.1) := by
          exact (fmap_comp D F _ _ (tsec p.1.1).1.1).trans
            ((fmap_eq D F _ _ (tsec p.1.1).1.1).trans (fmap_comp D F _ _ (tsec p.1.1).1.1).symm)
        have hr : (mres D F (eqToHom h020.symm)
            (tsec (msmul (wOn D (unop W) d₂) ((twistModule D F d₁).val.map
              (homOfLE (inf_le_inf_left (unop W) (u02_le2 D))).op p.1.2))).1.1 :
            F.val.obj (op (unop W ⊓ (dU02 D)))) =
            msmul (wOn D (unop W) (d₁ + d₂))
              (mres D F (homOfLE (inf_le_inf_left (unop W) (u02_le2 D)))
                (t2 p.1.2)) := by
          set q2 : Γ(twistModule D F d₁, unop W ⊓ (dU02 D)) :=
            (twistModule D F d₁).val.map
              (homOfLE (inf_le_inf_left (unop W) (u02_le2 D))).op p.1.2
          have hs1 : (mres D F (eqToHom h020.symm)
              (tsec (msmul (wOn D (unop W) d₂) q2)).1.1 : F.val.obj (op (unop W ⊓ (dU02 D)))) =
              msmul (wOn D (unop W) d₂) (mres D F (eqToHom h020.symm) (tsec q2).1.1) :=
            twistTriv0_smul D F d₁ (inf_le_right.trans (u02_le0 D)) (wOn D (unop W) d₂) q2
          have hs2 : (mres D F (eqToHom h020.symm) (tsec q2).1.1 :
              F.val.obj (op (unop W ⊓ (dU02 D)))) =
              msmul (wOn D (unop W) d₁) (mres D F (eqToHom h022.symm) (tsec q2).1.2) := by
            have hq := (tsec q2).2
            have hid02 : (unop W ⊓ (dU02 D)) ⊓ (dU02 D) = unop W ⊓ (dU02 D) :=
                inf_eq_left.mpr inf_le_right
            have hle0 : (unop W ⊓ (dU02 D)) ⊓ (dU02 D) ≤ (unop W ⊓ (dU02 D)) ⊓ D.V0 :=
              inf_le_inf_left (unop W ⊓ (dU02 D)) (u02_le0 D)
            have h0eq : mres D F (eqToHom h020.symm) (tsec q2).1.1 =
                mres D F (eqToHom hid02.symm)
                  (mres D F (homOfLE hle0) (tsec q2).1.1) := by
              rw [fmap_comp]; exact fmap_eq D F _ _ _
            rw [h0eq, hq, mres_msmul]
            have hw : D.X.presheaf.map (eqToHom hid02.symm).op
                (wOn D (unop W ⊓ (dU02 D)) d₁) = wOn D (unop W) d₁ := by
              dsimp only [wOn]; rw [rmap_comp]; rfl
            rw [hw, fmap_comp]; exact congrArg (msmul _) (fmap_eq D F _ _ _)
          have hs3 : (mres D F (eqToHom h022.symm) (tsec q2).1.2 :
              F.val.obj (op (unop W ⊓ (dU02 D)))) =
              mres D F (homOfLE (inf_le_inf_left (unop W) (u02_le2 D)))
                (t2 p.1.2) := by
            exact (fmap_comp D F _ _ (tsec p.1.2).1.2).trans
              ((fmap_eq D F _ _ (tsec p.1.2).1.2).trans (fmap_comp D F _ _ (tsec p.1.2).1.2).symm)
          rw [hs1, hs2, hs3, wOn_add, msmul_mul, msmul_comm]
        exact hl.symm.trans (hp.trans hr)
  have hinv : ∀ q : twistCarrier D F (d₁ + d₂) (unop W),
      (⟨t0.symm q.1.1, t2.symm q.1.2⟩ : TwistPair D (twistModule D F d₁) (unop W)) ∈
        twistCarrier D (twistModule D F d₁) d₂ (unop W) :=
    fun q => by
        apply (twistTriv0 D F d₁ (inf_le_right.trans (u02_le0 D))).injective
        have hl : twistTriv0 D F d₁ (inf_le_right.trans (u02_le0 D))
            ((twistModule D F d₁).val.map
              (homOfLE (inf_le_inf_left (unop W) (u02_le0 D))).op (t0.symm q.1.1)) =
            mres D F (homOfLE (inf_le_inf_left (unop W) (u02_le0 D))) q.1.1 := by
          change (mres D F _ (mres D F _ (mres D F _ q.1.1)) : F.val.obj _) = _
          rw [fmap_comp, fmap_comp]; exact fmap_eq D F _ _ q.1.1
        have hr : twistTriv0 D F d₁ (inf_le_right.trans (u02_le0 D))
            (msmul (wOn D (unop W) d₂) ((twistModule D F d₁).val.map
              (homOfLE (inf_le_inf_left (unop W) (u02_le2 D))).op
              (t2.symm q.1.2))) =
            msmul (wOn D (unop W) (d₁ + d₂))
              (mres D F (homOfLE (inf_le_inf_left (unop W) (u02_le2 D)))
                q.1.2) := by
          refine (twistTriv0_smul D F d₁ (inf_le_right.trans (u02_le0 D)) (wOn D (unop W) d₂)
            _).trans ?_
          have hsub : twistTriv0 D F d₁ (inf_le_right.trans (u02_le0 D))
              ((twistModule D F d₁).val.map
                (homOfLE (inf_le_inf_left (unop W) (u02_le2 D))).op
                (t2.symm q.1.2)) =
              msmul (wOn D (unop W) d₁)
                (mres D F (homOfLE (inf_le_inf_left (unop W) (u02_le2 D)))
                  q.1.2) := by
            change (mres D F _ (mres D F _ (mres D F _
              (msmul (wOn D (unop W ⊓ D.V2) d₁) (mres D F _ q.1.2)))) : F.val.obj _) = _
            rw [fmap_comp, fmap_comp, mres_msmul, fmap_comp]
            have hle2 : unop W ⊓ (dU02 D) ≤ (unop W ⊓ D.V2) ⊓ (dU02 D) :=
              fun _ ⟨hx, h0, h2⟩ => ⟨⟨hx, h2⟩, h0, h2⟩
            have hw : D.X.presheaf.map (homOfLE hle2).op
                (wOn D (unop W ⊓ D.V2) d₁) = wOn D (unop W) d₁ := by
              dsimp only [wOn]; rw [rmap_comp]; rfl
            exact (congrArg (fun v => msmul v _) ((rmap_eq D _ (homOfLE hle2) _).trans hw)).trans
              (congrArg (msmul _) (fmap_eq D F _ _ q.1.2))
          rw [hsub, wOn_add, msmul_mul, msmul_comm]
        exact hl.trans (q.2.trans hr.symm)
  exact moduleCatIsoOfEquiv
    ((twistModule D (twistModule D F d₁) d₂).val.obj W)
    ((twistModule D F (d₁ + d₂)).val.obj W)
    { toFun := fun p => tmk (t0 (tsec p).1.1) (t2 (tsec p).1.2) (hto (tsec p))
      invFun := fun q => tmk (t0.symm (tsec q).1.1) (t2.symm (tsec q).1.2) (hinv (tsec q))
      left_inv := fun p => Subtype.ext (TwistPair.ext
        (t0.left_inv (tsec p).1.1) (t2.left_inv (tsec p).1.2))
      right_inv := fun q => Subtype.ext (TwistPair.ext
        (t0.right_inv (tsec q).1.1) (t2.right_inv (tsec q).1.2)) }
    (fun p q => Subtype.ext (TwistPair.ext
      (twistTriv0_add D F d₁ h0 (tsec p).1.1 (tsec q).1.1)
      (twistTriv2_add D F d₁ h2 (tsec p).1.2 (tsec q).1.2)))
    (fun r p => Subtype.ext (TwistPair.ext
      (twistTriv0_smul D F d₁ h0 (D.X.presheaf.map (homOfLE inf_le_left).op r) (tsec p).1.1)
      (twistTriv2_smul D F d₁ h2 (D.X.presheaf.map (homOfLE inf_le_left).op r) (tsec p).1.2)))

private def twistTwistIso (F : D.X.Modules) (d₁ d₂ : ℤ) :
    twistModule D (twistModule D F d₁) d₂ ≅ twistModule D F (d₁ + d₂) := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (twistTwistAppIso D F d₁ d₂) fun {W₁ W₂} i => ?_)
  apply ModuleCat.hom_ext; ext p; apply Subtype.ext; apply TwistPair.ext
  · exact (fmap_comp D F _ _ (tsec p.1.1).1.1).trans
      ((fmap_eq D F _ _ (tsec p.1.1).1.1).trans (fmap_comp D F _ _ (tsec p.1.1).1.1).symm)
  · exact (fmap_comp D F _ _ (tsec p.1.2).1.2).trans
      ((fmap_eq D F _ _ (tsec p.1.2).1.2).trans (fmap_comp D F _ _ (tsec p.1.2).1.2).symm)

private lemma twistTwistIso_snd (F : D.X.Modules) (d₁ d₂ : ℤ) (W : D.X.Opens)
    (p : (twistModule D (twistModule D F d₁) d₂).val.obj (op W)) :
    (tsec (((twistTwistIso D F d₁ d₂).hom.val.app (op W)) p)).1.2 =
      twistTriv2 D F d₁ (inf_le_right : W ⊓ D.V2 ≤ D.V2) (tsec p).1.2 :=
  rfl

/-- Two-open sheaf gluing for sections of `𝒪_X` over any scheme `X` covered by `V0 ⊔ V2 = ⊤`. -/
private lemma schemeGlueTwo {X : Scheme.{0}} {V0 V2 : X.Opens} (hcov : V0 ⊔ V2 = ⊤) (W : X.Opens)
    (s0 : Γ(X, W ⊓ V0)) (s2 : Γ(X, W ⊓ V2))
    (h : X.presheaf.map (homOfLE (inf_le_inf_left W (inf_le_left : V0 ⊓ V2 ≤ V0))).op s0 =
      X.presheaf.map (homOfLE (inf_le_inf_left W (inf_le_right : V0 ⊓ V2 ≤ V2))).op s2) :
    ∃! g : Γ(X, W),
      X.presheaf.map (homOfLE inf_le_left).op g = s0 ∧
        X.presheaf.map (homOfLE inf_le_left).op g = s2 := by
  let V : Bool → X.Opens := fun b => if b then W ⊓ V0 else W ⊓ V2
  have hsup : (⨆ b : Bool, V b) = W := by
    apply le_antisymm (iSup_le fun b => by cases b <;> exact inf_le_left)
    intro x hx
    rcases Opens.mem_sup.mp (hcov.symm ▸ trivial : x ∈ V0 ⊔ V2) with h0 | h2
    · exact Opens.mem_iSup.mpr ⟨true, hx, h0⟩
    · exact Opens.mem_iSup.mpr ⟨false, hx, h2⟩
  have hrc : ∀ {A B C : X.Opens} (i : B ⟶ A) (j : C ⟶ B) (r : Γ(X, A)),
      X.presheaf.map j.op (X.presheaf.map i.op r) = X.presheaf.map (j ≫ i).op r :=
    fun i j r => (ConcreteCategory.congr_hom (X.presheaf.map_comp i.op j.op) r).symm
  have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing X.presheaf).mp X.sheaf.2
  obtain ⟨g, hg, hu⟩ := hsh V (fun b => match b with | true => s0 | false => s2) fun b₁ b₂ => by
    cases b₁ <;> cases b₂
    · rfl
    · have heq : (W ⊓ V2) ⊓ (W ⊓ V0) ≤ W ⊓ (V0 ⊓ V2) :=
        fun _ ⟨⟨hx, h2⟩, ⟨_, h0⟩⟩ => ⟨hx, h0, h2⟩
      exact (hrc _ (homOfLE heq) s2).symm.trans
        ((congrArg (X.presheaf.map (homOfLE heq).op) h.symm).trans (hrc _ (homOfLE heq) s0))
    · have heq : (W ⊓ V0) ⊓ (W ⊓ V2) ≤ W ⊓ (V0 ⊓ V2) :=
        fun _ ⟨⟨hx, h0⟩, ⟨_, h2⟩⟩ => ⟨hx, h0, h2⟩
      exact (hrc _ (homOfLE heq) s0).symm.trans
        ((congrArg (X.presheaf.map (homOfLE heq).op) h).trans (hrc _ (homOfLE heq) s2))
    · rfl
  refine ⟨X.presheaf.map (eqToHom hsup.symm).op g,
    ⟨(hrc _ _ g).trans (hg true), (hrc _ _ g).trans (hg false)⟩, fun q hq => ?_⟩
  have heq : X.presheaf.map (eqToHom hsup).op q = g :=
    hu _ fun b => by cases b
                     · exact (hrc _ (homOfLE (le_iSup V false)) q).trans hq.2
                     · exact (hrc _ (homOfLE (le_iSup V true)) q).trans hq.1
  rw [← heq, hrc, Subsingleton.elim (eqToHom hsup.symm ≫ eqToHom hsup) (𝟙 W),
    op_id, X.presheaf.map_id]
  rfl

/-- Unit isomorphism `𝒪_C ≅ lineBundle 0` (sends `r ↦ (r|_{W⊓D.V0}, r|_{W⊓D.V2})`). -/
private def unitToLineBundle0 : SheafOfModules.unit D.X.ringCatSheaf ≅ lineBundle D 0 := by
  refine (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun W => ?_) fun {W₁ W₂} i => ?_)
  · have hglue : ∀ p : (lineBundle D 0).val.obj W,
        ∃! g : Γ(D.X, unop W),
          D.X.presheaf.map (homOfLE inf_le_left).op g = usec (tsec p).1.1 ∧
            D.X.presheaf.map (homOfLE inf_le_left).op g = usec (tsec p).1.2 := fun p =>
      schemeGlueTwo D.cov (unop W) (usec (tsec p).1.1) (usec (tsec p).1.2) (by
        have h : mres D (SheafOfModules.unit D.X.ringCatSheaf) _ (tsec p).1.1 =
            msmul (D := D) (F := SheafOfModules.unit D.X.ringCatSheaf) (wOn D (unop W) 0)
              (mres D (SheafOfModules.unit D.X.ringCatSheaf) _ (tsec p).1.2) := (tsec p).2
        rw [wOn_zero] at h
        exact h.trans (msmul_one D (SheafOfModules.unit D.X.ringCatSheaf) _))
    let toF : ((SheafOfModules.unit D.X.ringCatSheaf).val.obj W) →
        ((lineBundle D 0).val.obj W) := fun r =>
      tmk (D.X.presheaf.map (homOfLE inf_le_left).op (usec r))
        (D.X.presheaf.map (homOfLE inf_le_left).op (usec r)) (by
          let y0 := mres D (SheafOfModules.unit D.X.ringCatSheaf)
            (homOfLE (inf_le_inf_left (unop W) (u02_le0 D)))
            (D.X.presheaf.map (homOfLE inf_le_left).op (usec r))
          let y2 := mres D (SheafOfModules.unit D.X.ringCatSheaf)
            (homOfLE (inf_le_inf_left (unop W) (u02_le2 D)))
            (D.X.presheaf.map (homOfLE inf_le_left).op (usec r))
          have hy : y0 = y2 :=
            (rmap_comp D (homOfLE inf_le_left)
              (homOfLE (inf_le_inf_left (unop W) (u02_le0 D))) (usec r)).trans
              (rmap_comp D (homOfLE inf_le_left)
                (homOfLE (inf_le_inf_left (unop W) (u02_le2 D))) (usec r)).symm
          show y0 = msmul (D := D) (F :=
            SheafOfModules.unit D.X.ringCatSheaf) (wOn D (unop W) 0) y2
          rw [wOn_zero]
          exact hy.trans (msmul_one D (SheafOfModules.unit D.X.ringCatSheaf) y2).symm)
    exact moduleCatIsoOfEquiv
      ((SheafOfModules.unit D.X.ringCatSheaf).val.obj W)
      ((lineBundle D 0).val.obj W)
      { toFun := toF
        invFun := fun p => (hglue p).choose
        left_inv := fun r => (hglue (toF r)).unique (hglue (toF r)).choose_spec.1 ⟨rfl, rfl⟩
        right_inv := fun p => Subtype.ext (TwistPair.ext
          ((hglue p).choose_spec.1.1) ((hglue p).choose_spec.1.2)) }
      (fun r₁ r₂ => Subtype.ext (TwistPair.ext
        (map_add (D.X.presheaf.map (homOfLE inf_le_left).op).hom (usec r₁) (usec r₂))
        (map_add (D.X.presheaf.map (homOfLE inf_le_left).op).hom (usec r₁) (usec r₂))))
      (fun r₁ r₂ => Subtype.ext (TwistPair.ext
        (map_mul (D.X.presheaf.map (homOfLE inf_le_left).op).hom r₁ (usec r₂))
        (map_mul (D.X.presheaf.map (homOfLE inf_le_left).op).hom r₁ (usec r₂))))
  · apply ModuleCat.hom_ext; apply LinearMap.ext; intro r
    apply Subtype.ext; apply TwistPair.ext
    · exact (rmap_comp D i.unop (homOfLE inf_le_left) (usec r)).trans
        ((rmap_eq D _ _ (usec r)).trans (rmap_comp D (homOfLE inf_le_left) _ (usec r)).symm)
    · exact (rmap_comp D i.unop (homOfLE inf_le_left) (usec r)).trans
        ((rmap_eq D _ _ (usec r)).trans (rmap_comp D (homOfLE inf_le_left) _ (usec r)).symm)

/-- Functoriality of `moduleTensor` on isomorphisms. -/
private def moduleTensorIso {X : Scheme.{0}} {M₁ M₂ N₁ N₂ : X.Modules}
    (eM : M₁ ≅ M₂) (eN : N₁ ≅ N₂) : moduleTensor M₁ N₁ ≅ moduleTensor M₂ N₂ where
  hom := moduleTensorHom eM.hom eN.hom
  inv := moduleTensorHom eM.inv eN.inv
  hom_inv_id := by
    let C := PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)
    let S := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    have hM : eM.hom.val ≫ eM.inv.val = 𝟙 M₁.val := congrArg SheafOfModules.Hom.val eM.hom_inv_id
    have hN : eN.hom.val ≫ eN.inv.val = 𝟙 N₁.val := congrArg SheafOfModules.Hom.val eN.hom_inv_id
    refine (S.map_comp _ _).symm.trans ((congrArg S.map ?_).trans (S.map_id _))
    have h1 := MonoidalCategory.tensorHom_comp_tensorHom
      (C := C) eM.hom.val eN.hom.val eM.inv.val eN.inv.val
    refine h1.trans (?_ : _ = 𝟙 _)
    exact ((congrArg (fun f => @tensorHom C _ _ _ _ _ _ f _) hM).trans
      (congrArg (fun g => @tensorHom C _ _ _ _ _ _ (𝟙 M₁.val) g) hN)).trans
      (@id_tensorHom_id C _ _ M₁.val N₁.val)
  inv_hom_id := by
    let C := PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)
    let S := PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)
    have hM : eM.inv.val ≫ eM.hom.val = 𝟙 M₂.val := congrArg SheafOfModules.Hom.val eM.inv_hom_id
    have hN : eN.inv.val ≫ eN.hom.val = 𝟙 N₂.val := congrArg SheafOfModules.Hom.val eN.inv_hom_id
    refine (S.map_comp _ _).symm.trans ((congrArg S.map ?_).trans (S.map_id _))
    have h1 := MonoidalCategory.tensorHom_comp_tensorHom
      (C := C) eM.inv.val eN.inv.val eM.hom.val eN.hom.val
    refine h1.trans (?_ : _ = 𝟙 _)
    exact ((congrArg (fun f => @tensorHom C _ _ _ _ _ _ f _) hM).trans
      (congrArg (fun g => @tensorHom C _ _ _ _ _ _ (𝟙 M₂.val) g) hN)).trans
      (@id_tensorHom_id C _ _ M₂.val N₂.val)

private lemma sigmaPow_refl (m : ℕ) : sigmaPow (Iso.refl D.X) m = Iso.refl D.X := by
  induction m with
  | zero => rfl
  | succ n ihn =>
    change sigmaPow (Iso.refl D.X) n ≪≫ Iso.refl D.X = Iso.refl D.X
    rw [ihn]; ext1; exact Category.id_comp _

private def pullbackSigmaReflIso (m : ℕ) (M : D.X.Modules) :
    (Scheme.Modules.pullback (sigmaPow (Iso.refl D.X) m).hom).obj M ≅ M :=
  (Scheme.Modules.pullbackCongr (congrArg Iso.hom (sigmaPow_refl D m))).app M ≪≫
    (Scheme.Modules.pullbackId D.X).app M

/-- By induction on `m`, `twistedPow (Iso.refl D.X) (lineBundle 1) m ≅ lineBundle m`! -/
private def twistedPowIso : (m : ℕ) →
    twistedPow (Iso.refl D.X) (lineBundle D 1) m ≅ lineBundle D (m : ℤ)
  | 0 => (unitToLineBundle0 D)
  | m + 1 =>
    moduleTensorIso (twistedPowIso m) (pullbackSigmaReflIso D m (lineBundle D 1)) ≪≫
      twistTensorIso D (lineBundle D (m : ℤ)) 1 ≪≫
      twistTwistIso D (SheafOfModules.unit D.X.ringCatSheaf) (m : ℤ) 1 ≪≫
      eqToIso (congrArg (lineBundle D) (by push_cast; rfl))

private lemma pullbackCongr_eq_refl {X Y : Scheme.{0}} {f : X ⟶ Y} (h : f = f) (M : Y.Modules) :
    (Scheme.Modules.pullbackCongr h).hom.app M = 𝟙 ((Scheme.Modules.pullback f).obj M) := rfl

private lemma pullbackId_unit_comp (X : Scheme.{0}) :
    (Scheme.Modules.pullbackId X).inv.app (SheafOfModules.unit X.ringCatSheaf) ≫
      (Scheme.Modules.pullbackCongr (Iso.refl X).hom_inv_id.symm).hom.app _ ≫
      (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app _ ≫
      (Scheme.Modules.pullbackId X).hom.app _ ≫
      ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).symm
        (SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom (𝟙 X))) =
    𝟙 (SheafOfModules.unit X.ringCatSheaf) := by
  let U : X.Modules := SheafOfModules.unit X.ringCatSheaf
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)
  have hu0 : (adj.homEquiv U U).symm
      (SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom (𝟙 X))) =
      (Scheme.Modules.pullbackId X).hom.app U := by
    apply (adj.homEquiv U U).injective
    refine ((adj.homEquiv U U).apply_symm_apply _).trans ?_
    have hc := congrArg (fun τ => τ.app U) (Scheme.Modules.conjugateEquiv_pullbackId_hom X)
    refine (?_ : _ = (Scheme.Modules.pushforwardId X).inv.app U).trans hc.symm
    apply SheafOfModules.hom_ext; apply PresheafOfModules.hom_ext; intro W
    apply ModuleCat.hom_ext; apply LinearMap.ext; intro r; rfl
  rw [hu0]
  have hru := congrArg (fun τ => τ.app U)
    (Scheme.Modules.pseudofunctor_right_unitality (f := 𝟙 X))
  have happ : (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app U ≫
      (Scheme.Modules.pullbackId X).hom.app ((Scheme.Modules.pullback (𝟙 X)).obj U) =
      (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 X))).hom.app U := by
    dsimp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.rightUnitor_hom_app] at hru
    exact (Category.comp_id _).symm.trans hru
  have hcg : (Scheme.Modules.pullbackCongr (Iso.refl X).hom_inv_id.symm).hom.app U ≫
      (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 X))).hom.app U = 𝟙 _ :=
    ((Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 X))).app U).inv_hom_id
  calc (Scheme.Modules.pullbackId X).inv.app U ≫
        (Scheme.Modules.pullbackCongr (Iso.refl X).hom_inv_id.symm).hom.app U ≫
        (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app U ≫
        (Scheme.Modules.pullbackId X).hom.app _ ≫ (Scheme.Modules.pullbackId X).hom.app U
      = (Scheme.Modules.pullbackId X).inv.app U ≫
        (Scheme.Modules.pullbackCongr (Iso.refl X).hom_inv_id.symm).hom.app U ≫
        ((Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app U ≫
          (Scheme.Modules.pullbackId X).hom.app _) ≫ (Scheme.Modules.pullbackId X).hom.app U := by
          simp only [Category.assoc]
    _ = (Scheme.Modules.pullbackId X).inv.app U ≫
        ((Scheme.Modules.pullbackCongr (Iso.refl X).hom_inv_id.symm).hom.app U ≫
          (Scheme.Modules.pullbackCongr (Category.id_comp (𝟙 X))).hom.app U) ≫
        (Scheme.Modules.pullbackId X).hom.app U := by rw [happ, Category.assoc]
    _ = 𝟙 U := by
        rw [hcg, Category.id_comp]; exact ((Scheme.Modules.pullbackId X).app U).inv_hom_id

private lemma pullbackSection_id_eq {X : Scheme.{0}} {M : X.Modules}
    (b : SheafOfModules.unit X.ringCatSheaf ⟶ M) :
    pullbackSection (Iso.refl X) b ≫ (Scheme.Modules.pullbackId X).hom.app M = b := by
  let F := Scheme.Modules.pullback (𝟙 X)
  let u0 := ((Scheme.Modules.pullbackPushforwardAdjunction (𝟙 X)).homEquiv _ _).symm
    (SheafOfModules.unitToPushforwardObjUnit (Scheme.Hom.toRingCatSheafHom (𝟙 X)))
  have hnb : F.map b ≫ (Scheme.Modules.pullbackId X).hom.app M =
      (Scheme.Modules.pullbackId X).hom.app _ ≫ b :=
    (Scheme.Modules.pullbackId X).hom.naturality b
  have hnu : F.map u0 ≫ (Scheme.Modules.pullbackId X).hom.app _ =
      (Scheme.Modules.pullbackId X).hom.app _ ≫ u0 :=
    (Scheme.Modules.pullbackId X).hom.naturality u0
  have h1 : F.map (u0 ≫ b) ≫ (Scheme.Modules.pullbackId X).hom.app M =
      (Scheme.Modules.pullbackId X).hom.app _ ≫ u0 ≫ b :=
    ((F.map_comp u0 b) =≫ (Scheme.Modules.pullbackId X).hom.app M).trans
      ((Category.assoc _ _ _).trans ((F.map u0 ≫= hnb).trans
        ((Category.assoc _ _ _).symm.trans ((hnu =≫ b).trans (Category.assoc _ _ _)))))
  let p1 := (Scheme.Modules.pullbackId X).inv.app (SheafOfModules.unit X.ringCatSheaf)
  let p2 := (Scheme.Modules.pullbackCongr (Iso.refl X).hom_inv_id.symm).hom.app
    (SheafOfModules.unit X.ringCatSheaf)
  let p3 := (Scheme.Modules.pullbackComp (𝟙 X) (𝟙 X)).inv.app (SheafOfModules.unit X.ringCatSheaf)
  let p4 := (Scheme.Modules.pullbackId X).hom.app (F.obj (SheafOfModules.unit X.ringCatSheaf))
  have h2 : pullbackSection (Iso.refl X) b ≫ (Scheme.Modules.pullbackId X).hom.app M =
      (p1 ≫ p2 ≫ p3 ≫ p4 ≫ u0) ≫ b := by
    have step : (p1 ≫ p2 ≫ p3 ≫ F.map (u0 ≫ b)) ≫ (Scheme.Modules.pullbackId X).hom.app M =
        p1 ≫ p2 ≫ p3 ≫ F.map (u0 ≫ b) ≫ (Scheme.Modules.pullbackId X).hom.app M := by
      simp only [Category.assoc]
    refine step.trans ?_; rw [h1]
    exact (p1 ≫= (p2 ≫= (p3 ≫= (Category.assoc p4 u0 b).symm))).trans
      ((p1 ≫= (p2 ≫= (Category.assoc p3 (p4 ≫ u0) b).symm)).trans
        ((p1 ≫= (Category.assoc p2 _ b).symm).trans (Category.assoc p1 _ b).symm))
  exact h2.trans ((pullbackId_unit_comp X =≫ b).trans (Category.id_comp b))

private lemma pullbackSection_congr_refl {τ : D.X ≅ D.X} (h : τ = Iso.refl D.X)
    {M : D.X.Modules} (b : SheafOfModules.unit D.X.ringCatSheaf ⟶ M) :
    pullbackSection τ b ≫
      ((Scheme.Modules.pullbackCongr (congrArg Iso.hom h)).app M ≪≫
        (Scheme.Modules.pullbackId D.X).app M).hom = b := by
  subst h
  rw [Iso.trans_hom, Iso.app_hom, pullbackCongr_eq_refl, Category.id_comp]
  exact pullbackSection_id_eq b

private lemma pullbackSection_refl {M : D.X.Modules}
    (b : SheafOfModules.unit D.X.ringCatSheaf ⟶ M) (m : ℕ) :
    pullbackSection (sigmaPow (Iso.refl D.X) m) b ≫ (pullbackSigmaReflIso D m M).hom = b :=
  pullbackSection_congr_refl D (sigmaPow_refl D m) b

private lemma presheafLeftUnitor_tensorHom_one {X : Scheme.{0}} {M N : X.Modules}
    (a : SheafOfModules.unit X.ringCatSheaf ⟶ M)
    (b : SheafOfModules.unit X.ringCatSheaf ⟶ N) :
    let C := PresheafOfModules.{0} (X.presheaf ⋙ forget₂ CommRingCat RingCat)
    let R := X.ringCatSheaf.obj.obj (op ⊤)
    letI : CommRing R := inferInstanceAs (CommRing Γ(X, ⊤))
    (((@leftUnitor C _ _ (SheafOfModules.unit X.ringCatSheaf).val).inv ≫
      @tensorHom C _ _ _ _ _ _ a.val b.val).app (op ⊤)) (1 : Γ(X, ⊤)) =
      TensorProduct.tmul R (a.val.app (op ⊤) (1 : Γ(X, ⊤))) (b.val.app (op ⊤) (1 : Γ(X, ⊤))) :=
  rfl

/-- Generic evaluation on the `V2`-chart `Γ(lineBundle D d, ⊤) →+ Γ(D.X, D.V2)`. -/
private def evalV2Top (d : ℤ) : Γ(lineBundle D d, ⊤) →+ Γ(D.X, D.V2) where
  toFun p := D.X.presheaf.map (eqToHom (top_inf_eq D.V2).symm).op (usec (tsec p).1.2)
  map_zero' := map_zero (D.X.presheaf.map (eqToHom (top_inf_eq D.V2).symm).op).hom
  map_add' p q := map_add (D.X.presheaf.map (eqToHom (top_inf_eq D.V2).symm).op).hom
    (usec (tsec p).1.2) (usec (tsec q).1.2)

private lemma twistTwist_tensorPair_evalV2 (m : ℕ)
    (sa : (lineBundle D (m : ℤ)).val.obj (op ⊤)) (sb : (lineBundle D 1).val.obj (op ⊤)) :
    evalV2Top D ((m : ℤ) + 1)
      (((twistTwistIso D (SheafOfModules.unit D.X.ringCatSheaf) (m : ℤ) 1).hom.val.app (op ⊤))
        (twistTensorPair D (lineBundle D (m : ℤ)) 1 ⊤ sa sb)) =
      evalV2Top D (m : ℤ) sa * evalV2Top D 1 sb := by
  have hmid : usec (tsec (((twistTwistIso D (SheafOfModules.unit D.X.ringCatSheaf)
        (m : ℤ) 1).hom.val.app (op ⊤))
        (twistTensorPair D (lineBundle D (m : ℤ)) 1 ⊤ sa sb))).1.2 =
      usec (tsec sb).1.2 *
        D.X.presheaf.map (eqToHom (inf_eq_left.mpr (inf_le_right : ⊤ ⊓ D.V2 ≤ D.V2)).symm).op
          (usec (tsec (mres D (lineBundle D (m : ℤ)) (homOfLE inf_le_left) sa)).1.2) :=
    (congrArg usec (twistTwistIso_snd D _ (m : ℤ) 1 ⊤ _)).trans
      (twistTriv2_smul D (SheafOfModules.unit D.X.ringCatSheaf) (m : ℤ)
        (inf_le_right : ⊤ ⊓ D.V2 ≤ D.V2) (usec (tsec sb).1.2)
        (mres D (lineBundle D (m : ℤ)) (homOfLE inf_le_left) sa))
  change D.X.presheaf.map (eqToHom (top_inf_eq D.V2).symm).op
    (usec (tsec (((twistTwistIso D _ (m : ℤ) 1).hom.val.app (op ⊤)) _)).1.2) = _
  rw [hmid, map_mul, mul_comm]; congr 1
  exact (rmap_comp D _ _ _).trans ((rmap_comp D _ _ (usec (tsec sa).1.2)).trans
    (rmap_eq D _ _ (usec (tsec sa).1.2)))

/-- Generic multiplicativity of `evalV2Top` on `twistedMulDegOne (Iso.refl D.X) (lineBundle D 1)`.
-/
private lemma evalV2Top_twistedMulDegOne {m : ℕ}
    (a : SheafOfModules.unit D.X.ringCatSheaf ⟶
      twistedPow (Iso.refl D.X) (lineBundle D 1) m)
    (b : SheafOfModules.unit D.X.ringCatSheaf ⟶ lineBundle D 1) :
    evalV2Top D ((m + 1 : ℕ) : ℤ)
      (((twistedPowIso D (m + 1)).hom.val.app (op ⊤))
        ((twistedMulDegOne (Iso.refl D.X) (lineBundle D 1) a b).val.app (op ⊤) (1 : Γ(D.X, ⊤)))) =
      evalV2Top D (m : ℤ)
        (((twistedPowIso D m).hom.val.app (op ⊤)) (a.val.app (op ⊤) (1 : Γ(D.X, ⊤)))) *
      evalV2Top D 1 (b.val.app (op ⊤) (1 : Γ(D.X, ⊤))) := by
  let a' : SheafOfModules.unit D.X.ringCatSheaf ⟶ lineBundle D (m : ℤ) :=
    a ≫ (twistedPowIso D m).hom
  let C := PresheafOfModules.{0} (D.X.presheaf ⋙ forget₂ CommRingCat RingCat)
  let raw : SheafOfModules.unit D.X.ringCatSheaf ⟶ twistModule D (lineBundle D (m : ℤ)) 1 :=
    ⟨(@leftUnitor C _ _ (SheafOfModules.unit D.X.ringCatSheaf).val).inv ≫
      @tensorHom C _ _ _ _ _ _ a'.val b.val ≫ twistTensorPreHom D (lineBundle D (m : ℤ)) 1⟩
  have hcast : ((m : ℤ) + 1) = ((m + 1 : ℕ) : ℤ) := by push_cast; rfl
  have hraw : unitToUnitTensor D.X ≫ moduleTensorHom a' b ≫
      (twistTensorIso D (lineBundle D (m : ℤ)) 1).hom = raw := by
    let adj := PresheafOfModules.sheafificationAdjunction (𝟙 D.X.ringCatSheaf.obj)
    let S := PresheafOfModules.sheafification (𝟙 D.X.ringCatSheaf.obj)
    let f1 := (@leftUnitor C _ _ (SheafOfModules.unit D.X.ringCatSheaf).val).inv
    let f2 := @tensorHom C _ _ _ _ _ _ a'.val b.val
    let f3 := twistTensorPreHom D (lineBundle D (m : ℤ)) 1
    let cu := adj.counit.app (SheafOfModules.unit D.X.ringCatSheaf)
    let ct := adj.counit.app (twistModule D (lineBundle D (m : ℤ)) 1)
    have h23 : S.map f2 ≫ S.map f3 = S.map (f2 ≫ f3) := (S.map_comp f2 f3).symm
    have h123 : S.map f1 ≫ S.map (f2 ≫ f3) = S.map raw.val := (S.map_comp f1 (f2 ≫ f3)).symm
    have hnat : S.map raw.val ≫ ct = cu ≫ raw := adj.counit.naturality raw
    have hcu : (asIso cu).inv ≫ cu = 𝟙 _ := (asIso cu).inv_hom_id
    exact ((asIso cu).inv ≫= (S.map f1 ≫= ((Category.assoc (S.map f2) (S.map f3) ct).symm.trans
        (h23 =≫ ct)))).trans
      (((asIso cu).inv ≫= ((Category.assoc (S.map f1) (S.map (f2 ≫ f3)) ct).symm.trans
        ((h123 =≫ ct).trans hnat))).trans
        ((Category.assoc (asIso cu).inv cu raw).symm.trans ((hcu =≫ raw).trans
          (Category.id_comp raw))))
  have hmh : moduleTensorHom a (pullbackSection (sigmaPow (Iso.refl D.X) m) b) ≫
      (moduleTensorIso (twistedPowIso D m) (pullbackSigmaReflIso D m (lineBundle D 1))).hom =
      moduleTensorHom a' b := by
    let S := PresheafOfModules.sheafification (𝟙 D.X.ringCatSheaf.obj)
    have ht := MonoidalCategory.tensorHom_comp_tensorHom (C := C) a.val
      (pullbackSection (sigmaPow (Iso.refl D.X) m) b).val
      (twistedPowIso D m).hom.val (pullbackSigmaReflIso D m (lineBundle D 1)).hom.val
    have hb := congrArg SheafOfModules.Hom.val (pullbackSection_refl D b m)
    exact (S.map_comp _ _).symm.trans
      (congrArg S.map (ht.trans (congrArg (fun g => @tensorHom C _ _ _ _ _ _ a'.val g) hb)))
  have hcomp : twistedMulDegOne (Iso.refl D.X) (lineBundle D 1) a b ≫
      (twistedPowIso D (m + 1)).hom =
      raw ≫ (twistTwistIso D (SheafOfModules.unit D.X.ringCatSheaf) (m : ℤ) 1).hom ≫
        (eqToIso (congrArg (lineBundle D) hcast)).hom := by
    let u1 := unitToUnitTensor D.X
    let m1 := moduleTensorHom a (pullbackSection (sigmaPow (Iso.refl D.X) m) b)
    let m2 := (moduleTensorIso (twistedPowIso D m) (pullbackSigmaReflIso D m (lineBundle D 1))).hom
    let t1 := (twistTensorIso D (lineBundle D (m : ℤ)) 1).hom
    let t2 := (twistTwistIso D (SheafOfModules.unit D.X.ringCatSheaf) (m : ℤ) 1).hom ≫
      (eqToIso (congrArg (lineBundle D) hcast)).hom
    exact (Category.assoc u1 m1 (m2 ≫ t1 ≫ t2)).trans
      ((u1 ≫= ((Category.assoc m1 m2 (t1 ≫ t2)).symm.trans ((hmh =≫ (t1 ≫ t2)).trans
        (Category.assoc (moduleTensorHom a' b) t1 t2).symm))).trans
        ((Category.assoc u1 (moduleTensorHom a' b ≫ t1) t2).symm.trans (hraw =≫ t2)))
  refine (congrArg (fun f => evalV2Top D ((m + 1 : ℕ) : ℤ)
    (f.val.app (op ⊤) (1 : Γ(D.X, ⊤)))) hcomp).trans ?_
  let sa : (lineBundle D (m : ℤ)).val.obj (op ⊤) := a'.val.app (op ⊤) (1 : Γ(D.X, ⊤))
  let sb : (lineBundle D 1).val.obj (op ⊤) := b.val.app (op ⊤) (1 : Γ(D.X, ⊤))
  have h1 : raw.val.app (op ⊤) (1 : Γ(D.X, ⊤)) =
      twistTensorPair D (lineBundle D (m : ℤ)) 1 ⊤ sa sb := by
    have h0 := presheafLeftUnitor_tensorHom_one a' b
    exact (congrArg (twistTensorPreApp D (lineBundle D (m : ℤ)) 1 (op ⊤)).hom h0).trans
      (twistTensorPreApp_tmul D (lineBundle D (m : ℤ)) 1 ⊤ sa sb)
  change evalV2Top D ((m + 1 : ℕ) : ℤ)
    (((eqToIso (congrArg (lineBundle D) hcast)).hom.val.app (op ⊤))
      (((twistTwistIso D _ (m : ℤ) 1).hom.val.app (op ⊤))
        (raw.val.app (op ⊤) (1 : Γ(D.X, ⊤))))) = _
  rw [h1]
  have h2 := twistTwist_tensorPair_evalV2 D m sa sb
  cases hcast; exact h2

private lemma not_isGeneratedInDegreeOne_of_char (D : TwoChartDatum) {R : Type} [CommRing R]
    [Nontrivial R]
    (ev : Γ(D.X, D.V2) →+* R)
    (hB1 : ∀ p : Γ(lineBundle D 1, ⊤), ev (evalV2Top D 1 p) = 0)
    (q2 : Γ(lineBundle D 2, ⊤)) (hB2 : ev (evalV2Top D 2 q2) = 1) :
    ¬ IsGeneratedInDegreeOne (Iso.refl D.X) (lineBundle D 1) := by
  intro hgen
  have h2 := hgen 2 (by omega)
  let φ : Γ(twistedPow (Iso.refl D.X) (lineBundle D 1) 2, ⊤) →+ R :=
    ev.toAddMonoidHom.comp
      ((evalV2Top D ((2 : ℕ) : ℤ)).comp
        ((twistedPowIso D 2).hom.val.app (op ⊤)).hom.toAddMonoidHom)
  have hkill : ∀ s : Fin 2 → (SheafOfModules.unit D.X.ringCatSheaf ⟶ lineBundle D 1),
      φ (twistedDegOneProdSection (Iso.refl D.X) (lineBundle D 1) 2 s) = 0 := fun s => by
    change ev (evalV2Top D ((2 : ℕ) : ℤ)
      (((twistedPowIso D 2).hom.val.app (op ⊤))
        ((twistedMulDegOne (Iso.refl D.X) (lineBundle D 1)
          (twistedDegOneProd (Iso.refl D.X) (lineBundle D 1) 1 (Fin.init s))
          (s (Fin.last 1))).val.app (op ⊤) (1 : Γ(D.X, ⊤))))) = 0
    rw [evalV2Top_twistedMulDegOne D, map_mul,
      hB1 ((s (Fin.last 1)).val.app (op ⊤) (1 : Γ(D.X, ⊤))), mul_zero]
  let z2 : Γ(twistedPow (Iso.refl D.X) (lineBundle D 1) 2, ⊤) :=
    ((twistedPowIso D 2).inv.val.app (op ⊤)) q2
  have hz_mem : z2 ∈ AddSubgroup.closure
      (Set.range (twistedDegOneProdSection (Iso.refl D.X) (lineBundle D 1) 2)) :=
    h2.symm ▸ trivial
  have hz0 : φ z2 = 0 := AddSubgroup.closure_induction
    (p := fun z _ => φ z = 0)
    (by rintro _ ⟨s, rfl⟩; exact hkill s)
    (map_zero φ)
    (fun _ _ _ _ h₁ h₂ => by rw [map_add, h₁, h₂, add_zero])
    (fun _ _ h => by rw [map_neg, h, neg_zero])
    hz_mem
  have hz1 : φ z2 = 1 := by
    have hinv : ((twistedPowIso D 2).hom.val.app (op ⊤)) z2 = q2 :=
      congrArg (fun f : lineBundle D ((2 : ℕ) : ℤ) ⟶ lineBundle D ((2 : ℕ) : ℤ) =>
        f.val.app (op ⊤) q2) (twistedPowIso D 2).inv_hom_id
    change ev (evalV2Top D ((2 : ℕ) : ℤ) (((twistedPowIso D 2).hom.val.app (op ⊤)) z2)) = 1
    rw [hinv]; exact hB2
  exact one_ne_zero (hz1.symm.trans hz0)

private def evalV0Top (d : ℤ) (p : Γ(lineBundle D d, ⊤)) : Γ(D.X, D.V0) :=
  D.X.presheaf.map (eqToHom (top_inf_eq D.V0).symm).op (usec (tsec p).1.1)

private lemma globalSection_rel (d : ℤ) (p : Γ(lineBundle D d, ⊤)) :
    D.X.presheaf.map (homOfLE (u02_le0 D)).op (evalV0Top D d p) =
      D.u d * D.X.presheaf.map (homOfLE (u02_le2 D)).op (evalV2Top D d p) := by
  have hp := congrArg (D.X.presheaf.map (eqToHom (top_inf_eq (dU02 D)).symm).op) (tsec p).2
  have hl : D.X.presheaf.map (eqToHom (top_inf_eq (dU02 D)).symm).op
      (D.X.presheaf.map (homOfLE (inf_le_inf_left ⊤ (u02_le0 D))).op (usec (tsec p).1.1)) =
      D.X.presheaf.map (homOfLE (u02_le0 D)).op (evalV0Top D d p) :=
    (rmap_comp D _ _ _).trans ((rmap_eq D _ _ _).trans (rmap_comp D _ _ _).symm)
  have hr : D.X.presheaf.map (eqToHom (top_inf_eq (dU02 D)).symm).op
      (wOn D ⊤ d * D.X.presheaf.map (homOfLE (inf_le_inf_left ⊤ (u02_le2 D))).op
        (usec (tsec p).1.2)) =
      D.u d * D.X.presheaf.map (homOfLE (u02_le2 D)).op (evalV2Top D d p) := by
    rw [map_mul]; congr 1
    · exact rmap_comp_id D _ _ (D.u d)
    · exact (rmap_comp D _ _ _).trans ((rmap_eq D _ _ _).trans (rmap_comp D _ _ _).symm)
  exact hl.symm.trans (hp.trans hr)

private def mkGlobalSection (d : ℤ) (s0 : Γ(D.X, D.V0)) (s2 : Γ(D.X, D.V2))
    (h : D.X.presheaf.map (homOfLE (u02_le0 D)).op s0 =
      D.u d * D.X.presheaf.map (homOfLE (u02_le2 D)).op s2) :
    {p : Γ(lineBundle D d, ⊤) // evalV2Top D d p = s2} :=
  ⟨tmk (D.X.presheaf.map (eqToHom (top_inf_eq D.V0)).op s0)
      (D.X.presheaf.map (eqToHom (top_inf_eq D.V2)).op s2) (by
        let resTop : Γ(D.X, ⊤ ⊓ dU02 D) →+* Γ(D.X, dU02 D) :=
          (D.X.presheaf.map (eqToHom (top_inf_eq (dU02 D)).symm).op).hom
        apply (ConcreteCategory.bijective_of_isIso
          (D.X.presheaf.map (eqToHom (top_inf_eq (dU02 D)).symm).op)).1
        have hl : resTop (D.X.presheaf.map (homOfLE (inf_le_inf_left ⊤ (u02_le0 D))).op
            (D.X.presheaf.map (eqToHom (top_inf_eq D.V0)).op s0)) =
            D.X.presheaf.map (homOfLE (u02_le0 D)).op s0 :=
          (rmap_comp D _ _ _).trans ((rmap_comp D _ _ s0).trans (rmap_eq D _ _ s0))
        have hw : resTop (wOn D ⊤ d) = D.u d := rmap_comp_id D _ _ (D.u d)
        have hr : resTop (D.X.presheaf.map (homOfLE (inf_le_inf_left ⊤ (u02_le2 D))).op
            (D.X.presheaf.map (eqToHom (top_inf_eq D.V2)).op s2)) =
            D.X.presheaf.map (homOfLE (u02_le2 D)).op s2 :=
          (rmap_comp D _ _ _).trans ((rmap_comp D _ _ s2).trans (rmap_eq D _ _ s2))
        refine hl.trans (h.trans ?_)
        rw [← hw, ← hr]; exact (resTop.map_mul _ _).symm),
    rmap_comp_id D (eqToHom (top_inf_eq D.V2)) (eqToHom (top_inf_eq D.V2).symm) s2⟩

end GenericTwoChart

/-- Specialization of `TwoChartDatum` to the projective cuspidal cubic `CCurve = U0 ⊔ U2` with
transition unit `w^d ∈ Γ(CCurve, U02)`. -/
private def cDatum : TwoChartDatum where
  X := CCurve
  V0 := U0
  V2 := U2
  cov := U0_sup_U2_eq_top
  u := wUnit
  u_zero := by rw [wUnit, LaurentPolynomial.T_zero, map_one]; rfl
  u_add d₁ d₂ := by rw [wUnit, wUnit, wUnit, LaurentPolynomial.T_add, map_mul]; rfl

/-- Every global section of `lineBundle cDatum 1` has `U₂`-component `c • X ∈ K[t]` (so `dim B_1 =
1`
and every section vanishes at `P = [0 : 0 : 1]`). -/
private lemma lineBundle1_global_section (p : Γ(lineBundle cDatum 1, ⊤)) :
    ∃ c : K, ringEquivU2 (evalV2Top cDatum 1 p) = Polynomial.C c * Polynomial.X := by
  let v0 : Γ(CCurve, U0) := evalV0Top cDatum 1 p
  let v2 : Γ(CCurve, U2) := evalV2Top cDatum 1 p
  let s0 : A0 := ringEquivU0 v0
  let s2 : Polynomial K := ringEquivU2 v2
  have hrel : (s0 : L0) = LaurentPolynomial.T 1 * emb2 s2 := by
    let r0 : Γ(CCurve, U02) := CCurve.presheaf.map (homOfLE (inf_le_left : U02 ≤ U0)).op v0
    let r2 : Γ(CCurve, U02) := CCurve.presheaf.map (homOfLE (inf_le_right : U02 ≤ U2)).op v2
    have h0 : r0 = wUnit 1 * r2 := globalSection_rel cDatum 1 p
    refine (ringEquivU02_res0 v0).symm.trans ((congrArg ringEquivU02 h0).trans ?_)
    rw [map_mul, wUnit, ringEquivU02.apply_symm_apply]
    exact congrArg (LaurentPolynomial.T 1 * ·) (ringEquivU02_res2 v2)
  refine ⟨s2.coeff 1, ?_⟩
  ext k
  rw [Polynomial.coeff_C_mul, Polynomial.coeff_X, mul_boole]
  by_cases hk : 1 = k
  · subst hk; rw [if_pos rfl]
  · rw [if_neg hk]
    have hc := congrArg (fun u : L0 => u.coeff (1 - (k : ℤ))) hrel
    rw [mul_comm (LaurentPolynomial.T 1), L0_mul_T_coeff,
      show 1 - (k : ℤ) - 1 = -(k : ℤ) by omega, emb2_coeff, if_pos (by omega),
      show (- -(k : ℤ)).toNat = k by omega] at hc
    rw [← hc]
    by_contra hne
    have hmem := s0.2 (1 - (k : ℤ)) hne
    omega

/-- `B(CCurve, id, lineBundle cDatum 1)` is NOT generated in degree `1`: every element in `B_1 ·
B_1`
vanishes at `P = [0 : 0 : 1]` (`t = 0`), while `q₂ = (w^2, 1) ∈ B_2` evaluates to `1 ≠ 0`. -/
private theorem not_isGeneratedInDegreeOne :
    ¬ IsGeneratedInDegreeOne (Iso.refl CCurve) (lineBundle cDatum 1) := by
  let r0 : Γ(CCurve, U02) :=
    CCurve.presheaf.map (homOfLE (inf_le_left : U02 ≤ U0)).op (ringEquivU0.symm w2A0)
  let r2 : Γ(CCurve, U02) :=
    CCurve.presheaf.map (homOfLE (inf_le_right : U02 ≤ U2)).op (1 : Γ(CCurve, U2))
  have hrel2 : r0 = wUnit 2 * r2 := ringEquivU02.injective <| by
    refine (ringEquivU02_res0 (ringEquivU0.symm w2A0)).trans ?_
    have hr2 : ringEquivU02 r2 = 1 :=
      (ringEquivU02_res2 1).trans ((congrArg emb2 ringEquivU2.map_one).trans emb2.map_one)
    rw [ringEquivU0.apply_symm_apply, map_mul, wUnit, ringEquivU02.apply_symm_apply,
      hr2, mul_one]; rfl
  obtain ⟨q2, hq2⟩ := mkGlobalSection cDatum 2 (ringEquivU0.symm w2A0) (1 : Γ(CCurve, U2)) hrel2
  refine not_isGeneratedInDegreeOne_of_char cDatum
    ((Polynomial.evalRingHom 0).comp ringEquivU2.toRingHom)
    (fun p => ?_) q2 ?_
  · obtain ⟨c, hc⟩ := lineBundle1_global_section p
    have hv : Polynomial.eval 0 (ringEquivU2 (evalV2Top cDatum 1 p)) = 0 := by
      rw [hc, Polynomial.eval_mul, Polynomial.eval_X, mul_zero]
    exact hv
  · have hq2' : ringEquivU2 (evalV2Top cDatum 2 q2) = 1 :=
      (congrArg ringEquivU2 hq2).trans ringEquivU2.map_one
    exact (congrArg (Polynomial.eval 0) hq2').trans Polynomial.eval_one

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace

private def topSheafEquiv (Y : TopCat.{0}) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} ≌
      TopCat.Sheaf AddCommGrpCat.{0} Y :=
  CategoryTheory.Equivalence.mk
    { obj := fun G => ⟨G.obj, G.property⟩, map := fun α => ⟨α.hom⟩ }
    { obj := fun G => ⟨G.obj, G.property⟩, map := fun α => ⟨α.hom⟩ }
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))
    (NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl))

private lemma tilde_isLocAway (R : CommRingCat.{0}) (M : ModuleCat.{0} R) (f : R) :
    IsLocalizedModule.Away f
      (AlgebraicGeometry.tilde.toOpen (R := R) M (PrimeSpectrum.basicOpen f)).hom :=
  inferInstance

private lemma abSheaf_section_ext {Y : TopCat.{0}}
    (P : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) {U : Opens Y}
    {ι : Type} (W : ι → Opens Y) (hW : ∀ a, W a ≤ U)
    (hcov : ∀ x ∈ U, ∃ a, x ∈ W a) (s₁ s₂ : P.obj.obj (op U))
    (h : ∀ a, P.obj.map (homOfLE (hW a)).op s₁ = P.obj.map (homOfLE (hW a)).op s₂) :
    s₁ = s₂ := by
  have hsh := (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing P.obj).mp P.property W
    (fun a => P.obj.map (homOfLE (hW a)).op s₁)
    (fun a b => by
      change (P.obj.map _ ≫ P.obj.map _) s₁ = (P.obj.map _ ≫ P.obj.map _) s₁
      rw [← P.obj.map_comp, ← P.obj.map_comp]; rfl)
  have hsup : ⨆ a, W a = U := le_antisymm (iSup_le hW)
    (fun x hx => let ⟨a, ha⟩ := hcov x hx; Opens.mem_iSup.mpr ⟨a, ha⟩)
  obtain ⟨_, _, huniq⟩ := hsh
  have ht : P.obj.map (eqToHom hsup).op s₁ = P.obj.map (eqToHom hsup).op s₂ :=
    (huniq (P.obj.map (eqToHom hsup).op s₁) (fun a => by
        change (P.obj.map _ ≫ P.obj.map _) s₁ = _; rw [← P.obj.map_comp]; rfl)).trans
      (huniq (P.obj.map (eqToHom hsup).op s₂) (fun a => by
        change (P.obj.map _ ≫ P.obj.map _) s₂ = _; rw [← P.obj.map_comp]
        exact (h a).symm)).symm
  have hb := congrArg (P.obj.map (eqToHom hsup.symm).op) ht
  change (P.obj.map _ ≫ P.obj.map _) s₁ = (P.obj.map _ ≫ P.obj.map _) s₂ at hb
  rw [← P.obj.map_comp, eqToHom_op, eqToHom_op, eqToHom_trans, eqToHom_refl, P.obj.map_id] at hb
  exact hb

private lemma end_isUnit_of_bij {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    (g : Module.End A M) (hg : Function.Bijective g) : IsUnit g :=
  let e := LinearEquiv.ofBijective g hg
  ⟨⟨g, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩,
    rfl⟩

private lemma end_bij_of_isUnit {A M : Type} [CommRing A] [AddCommGroup M] [Module A M]
    {g : Module.End A M} (hg : IsUnit g) : Function.Bijective g := by
  rcases hg with ⟨u, rfl⟩
  exact ⟨fun x y h => by
      have := congrArg u.inv h
      change (u.inv * u.val) x = (u.inv * u.val) y at this
      rwa [u.inv_val, Module.End.one_apply, Module.End.one_apply] at this,
    fun y => ⟨u.inv y, by
      change (u.val * u.inv) y = y; rw [u.val_inv, Module.End.one_apply]⟩⟩

/-! ### Part A: Flasque sheaves on topological spaces have vanishing `Sheaf.H` in degree `q ≥ 1` -/

/-- The indicator free abelian presheaf `ℤ_U` on `Opens Y`, sending `W` to `ℤ` if `W ≤ U` and
`0` otherwise. -/
private def openFreePresheaf (Y : TopCat.{0}) (U : Opens Y) : (Opens Y)ᵒᵖ ⥤ AddCommGrpCat.{0} where
  obj W := AddCommGrpCat.of (PLift (unop W ≤ U) →₀ ℤ)
  map {W₁ W₂} i := AddCommGrpCat.ofHom
    (Finsupp.lmapDomain ℤ ℤ (fun h => ⟨(leOfHom i.unop).trans h.down⟩)).toAddMonoidHom
  map_id _ := by
    apply AddCommGrpCat.ext; intro x
    change Finsupp.mapDomain id x = x; exact Finsupp.mapDomain_id
  map_comp {W₁ W₂ W₃} f g := by
    apply AddCommGrpCat.ext; intro x
    induction x using Finsupp.induction_linear with
    | zero => exact map_zero _
    | add a b ha hb =>
      change Finsupp.mapDomain _ (a + b) = Finsupp.mapDomain _ (Finsupp.mapDomain _ (a + b))
      rw [Finsupp.mapDomain_add, Finsupp.mapDomain_add,
        Finsupp.mapDomain_add]; exact congrArg₂ _ ha hb
    | single h n =>
      change Finsupp.mapDomain _ _ = Finsupp.mapDomain _ (Finsupp.mapDomain _ _)
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single]

/-- The objectwise-injective inclusion `ℤ_V ⟶ ℤ_U` for `V ≤ U`. -/
private def openFreeInclusion (Y : TopCat.{0}) {V U : Opens Y} (hVU : V ≤ U) :
    openFreePresheaf Y V ⟶ openFreePresheaf Y U where
  app W := AddCommGrpCat.ofHom
    (Finsupp.lmapDomain ℤ ℤ (fun h => ⟨h.down.trans hVU⟩)).toAddMonoidHom
  naturality {W₁ W₂} i := by
    apply AddCommGrpCat.ext; intro x
    let g₁ : PLift (unop W₁ ≤ V) → PLift (unop W₂ ≤ V) := fun h => ⟨(leOfHom i.unop).trans h.down⟩
    let g₂ : PLift (unop W₂ ≤ V) → PLift (unop W₂ ≤ U) := fun h => ⟨h.down.trans hVU⟩
    let k₁ : PLift (unop W₁ ≤ V) → PLift (unop W₁ ≤ U) := fun h => ⟨h.down.trans hVU⟩
    let k₂ : PLift (unop W₁ ≤ U) → PLift (unop W₂ ≤ U) := fun h => ⟨(leOfHom i.unop).trans h.down⟩
    change Finsupp.mapDomain g₂ (Finsupp.mapDomain g₁ x) =
      Finsupp.mapDomain k₂ (Finsupp.mapDomain k₁ x)
    induction x using Finsupp.induction_linear with
    | zero => simp only [Finsupp.mapDomain_zero]
    | add a b ha hb => simp only [Finsupp.mapDomain_add, ha, hb]
    | single _ _ =>
      rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
        Finsupp.mapDomain_single]

private lemma mono_openFreeInclusion (Y : TopCat.{0}) {V U : Opens Y} (hVU : V ≤ U) :
    Mono (openFreeInclusion Y hVU) := by
  have _ : ∀ W, Mono ((openFreeInclusion Y hVU).app W) := fun W =>
    (AddCommGrpCat.mono_iff_injective _).mpr
      (Finsupp.mapDomain_injective fun _ _ _ => Subsingleton.elim _ _)
  exact NatTrans.mono_of_mono_app (openFreeInclusion Y hVU)

/-- Every injective abelian sheaf on a topological space is flasque. -/
private lemma isFlasque_of_injective (Y : TopCat.{0})
    (E : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) [Injective E] :
    TopCat.Presheaf.IsFlasque E.obj where
  epi {U V} i := by
    rw [AddCommGrpCat.epi_iff_surjective]
    intro s
    have hVU : unop V ≤ unop U := leOfHom i.unop
    let α : openFreePresheaf Y (unop V) ⟶ E.obj :=
      { app := fun W => AddCommGrpCat.ofHom
          (Finsupp.liftAddHom fun h : PLift (unop W ≤ unop V) =>
            zmultiplesHom (E.obj.obj W) (E.obj.map (homOfLE h.down).op s))
        naturality := fun {W₁ W₂} j => by
          apply AddCommGrpCat.ext; intro x
          induction x using Finsupp.induction_linear with
          | zero =>
            let l₁ := Finsupp.liftAddHom fun h' : PLift (unop W₁ ≤ unop V) =>
              zmultiplesHom (E.obj.obj W₁) (E.obj.map (homOfLE h'.down).op s)
            let l₂ := Finsupp.liftAddHom fun h' : PLift (unop W₂ ≤ unop V) =>
              zmultiplesHom (E.obj.obj W₂) (E.obj.map (homOfLE h'.down).op s)
            let md : (PLift (unop W₁ ≤ unop V) →₀ ℤ) → (PLift (unop W₂ ≤ unop V) →₀ ℤ) :=
              Finsupp.mapDomain fun h' => ⟨(leOfHom j.unop).trans h'.down⟩
            change l₂ (md 0) = (AddCommGrpCat.Hom.hom (E.obj.map j)) (l₁ 0)
            rw [show md 0 = 0 from Finsupp.mapDomain_zero, l₂.map_zero, l₁.map_zero, map_zero]
          | add a b ha hb =>
            exact (map_add _ a b).trans ((congrArg₂ (· + ·) ha hb).trans (map_add _ a b).symm)
          | single h n =>
            change (Finsupp.liftAddHom fun h' : PLift (unop W₂ ≤ unop V) =>
              zmultiplesHom (E.obj.obj W₂) (E.obj.map (homOfLE h'.down).op s))
                (Finsupp.mapDomain (fun h' : PLift (unop W₁ ≤ unop V) =>
                  (⟨(leOfHom j.unop).trans h'.down⟩ : PLift (unop W₂ ≤ unop V)))
                  (Finsupp.single h n)) =
              E.obj.map j ((Finsupp.liftAddHom fun h' : PLift (unop W₁ ≤ unop V) =>
                zmultiplesHom (E.obj.obj W₁) (E.obj.map (homOfLE h'.down).op s))
                  (Finsupp.single h n))
            rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single,
              Finsupp.liftAddHom_apply_single]
            change n • E.obj.map _ s = E.obj.map j (n • E.obj.map _ s)
            rw [map_zsmul, ← ConcreteCategory.comp_apply, ← E.obj.map_comp]; rfl }
    let L := presheafToSheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}
    let adj := sheafificationAdjunction (Opens.grothendieckTopology Y) AddCommGrpCat.{0}
    have _ : Mono (openFreeInclusion Y hVU) := mono_openFreeInclusion Y hVU
    have _ : Mono (L.map (openFreeInclusion Y hVU)) := Functor.map_mono L (openFreeInclusion Y hVU)
    let αS : L.obj (openFreePresheaf Y (unop V)) ⟶ E := (adj.homEquiv _ E).symm α
    let βS : L.obj (openFreePresheaf Y (unop U)) ⟶ E :=
      Injective.factorThru αS (L.map (openFreeInclusion Y hVU))
    have hfacS : L.map (openFreeInclusion Y hVU) ≫ βS = αS :=
      Injective.comp_factorThru αS (L.map (openFreeInclusion Y hVU))
    let β : openFreePresheaf Y (unop U) ⟶ E.obj := adj.homEquiv _ E βS
    have hfac : openFreeInclusion Y hVU ≫ β = α := by
      have h1 : adj.homEquiv _ E (L.map (openFreeInclusion Y hVU) ≫ βS) = adj.homEquiv _ E αS :=
        congrArg (adj.homEquiv _ E) hfacS
      rw [Adjunction.homEquiv_naturality_left, Equiv.apply_symm_apply] at h1
      exact h1
    let uU : PLift (unop U ≤ unop U) →₀ ℤ := Finsupp.single ⟨le_rfl⟩ 1
    let uV : PLift (unop V ≤ unop V) →₀ ℤ := Finsupp.single ⟨le_rfl⟩ 1
    refine ⟨β.app U uU, ?_⟩
    have hnat := ConcreteCategory.congr_hom (β.naturality i) uU
    have h1 : β.app V (Finsupp.single ⟨hVU⟩ 1) = E.obj.map i (β.app U uU) := by
      let md : (PLift (unop U ≤ unop U) →₀ ℤ) → (PLift (unop V ≤ unop U) →₀ ℤ) :=
        Finsupp.mapDomain fun h => ⟨hVU.trans h.down⟩
      have hmd : md uU = Finsupp.single ⟨hVU⟩ 1 := Finsupp.mapDomain_single
      change β.app V (md uU) = E.obj.map i (β.app U uU) at hnat
      rwa [hmd] at hnat
    rw [← h1]
    have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hfac V) uV
    have h2 : β.app V (Finsupp.single ⟨hVU⟩ 1) = s := by
      change β.app V (Finsupp.mapDomain _ uV) = (Finsupp.liftAddHom _) uV at happ
      rw [Finsupp.mapDomain_single, Finsupp.liftAddHom_apply_single] at happ
      change β.app V (Finsupp.single ⟨hVU⟩ 1) = (1 : ℤ) • E.obj.map (𝟙 V) s at happ
      rwa [one_zsmul, E.obj.map_id, ConcreteCategory.id_apply] at happ
    exact h2

/-- Exact cohomology vanishing from a short exact sequence `0 → F → E → Q → 0` when `E` is
`H^{q≥1}`-acyclic and `E(⊤) → Q(⊤)` is surjective. -/
private lemma subsingleton_H_one_of_shortExact {Y : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (h2 : Subsingleton (Sheaf.H.{0} S.X₂ 1))
    (hsurj : Function.Surjective (S.g.hom.app (op (⊤ : Opens Y)))) :
    Subsingleton (Sheaf.H.{0} S.X₁ 1) := by
  refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
  set d := x - y
  have hd0' : d.comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 := h2.elim _ _
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS d hd0' (zero_add 1)
  rw [← hz]
  let hTop : IsTerminal (⊤ : Opens Y) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  let eQ := Sheaf.H.equiv₀ S.X₃ hTop
  let eE := Sheaf.H.equiv₀ S.X₂ hTop
  obtain ⟨w0, hw0⟩ := hsurj (eQ z)
  let w : Sheaf.H.{0} S.X₂ 0 := eE.symm w0
  have hwz : Sheaf.H.map S.g 0 w = z := eQ.injective (by
    have hn := Sheaf.H.equiv₀_naturality (f := S.g) (hT := hTop) w
    have hew : eE w = w0 := eE.apply_symm_apply w0
    exact hn.symm.trans ((congrArg (S.g.hom.app (op ⊤)) hew).trans hw0))
  rw [← hwz]
  change (w.comp (Abelian.Ext.mk₀ S.g) (add_zero 0)).comp hS.extClass (zero_add 1) = 0
  rw [Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass, Abelian.Ext.comp_zero]

private lemma subsingleton_H_succ_succ_of_shortExact {Y : TopCat.{0}}
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})}
    (hS : S.ShortExact) (n : ℕ)
    (h2 : Subsingleton (Sheaf.H.{0} S.X₂ (n + 2)))
    (h3 : Subsingleton (Sheaf.H.{0} S.X₃ (n + 1))) :
    Subsingleton (Sheaf.H.{0} S.X₁ (n + 2)) := by
  refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
  set d := x - y
  have hd0 : d.comp (Abelian.Ext.mk₀ S.f) (add_zero (n + 2)) = 0 := h2.elim _ _
  obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₁ _ hS d hd0 rfl
  rw [← hz, h3.elim z 0, Abelian.Ext.zero_comp]

/-- Every flasque abelian sheaf on `Y` has vanishing sheaf cohomology `H^q(Y, G) = 0` for all
`q ≥ 1`. -/
private theorem subsingleton_H_of_isFlasque (Y : TopCat.{0}) (n : ℕ) :
    ∀ (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}),
      TopCat.Presheaf.IsFlasque G.obj → Subsingleton (Sheaf.H.{0} G (n + 1)) := by
  induction n with
  | zero =>
    intro G hG
    let E := Injective.under G
    let j : G ⟶ E := Injective.ι G
    let S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
      ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    let toT := (topSheafEquiv Y).functor
    have hST : (S.map toT).ShortExact := ShortComplex.ShortExact.map_of_exact hS toT
    have _ : TopCat.Presheaf.IsFlasque (S.map toT).X₁.1 := hG
    have hepi : Epi ((S.map toT).g.hom.app (op (⊤ : Opens Y))) :=
      TopCat.Sheaf.IsFlasque.epi_of_shortExact hST
    exact subsingleton_H_one_of_shortExact hS
      (Abelian.Ext.subsingleton_of_injective _ E 0)
      ((AddCommGrpCat.epi_iff_surjective _).mp hepi)
  | succ m ih =>
    intro G hG
    let E := Injective.under G
    let j : G ⟶ E := Injective.ι G
    let S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) :=
      ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    let toT := (topSheafEquiv Y).functor
    have hST : (S.map toT).ShortExact := ShortComplex.ShortExact.map_of_exact hS toT
    have _ : TopCat.Presheaf.IsFlasque (S.map toT).X₁.1 := hG
    have _ : TopCat.Presheaf.IsFlasque (S.map toT).X₂.1 := isFlasque_of_injective Y E
    have hQ : TopCat.Presheaf.IsFlasque (S.map toT).X₃.1 :=
      TopCat.Sheaf.IsFlasque.of_shortExact_of_isFlasque₁₂ hST
    exact subsingleton_H_succ_succ_of_shortExact hS m
      (Abelian.Ext.subsingleton_of_injective _ E (m + 1)) (ih S.X₃ hQ)

/-! ### Part B: Serre vanishing `H^q(Spec A, G) = 0` (`q ≥ 1`) for 1-dim Noetherian domains `A` -/

/-- A commutative ring `A` is a Noetherian integral domain of Krull dimension at most `1` if `A`
is a Noetherian domain and every nonzero prime ideal of `A` is maximal. -/
private def IsDimLeOneNoethDomain (A : Type) [CommRing A] : Prop :=
  IsNoetherianRing A ∧ IsDomain A ∧ ∀ P : Ideal A, P.IsPrime → P ≠ ⊥ → P.IsMaximal

/-- In a `IsDimLeOneNoethDomain A`, every nonzero ideal contains a finite product of maximal
ideals. -/
private lemma exists_maxProd_le {A : Type} [CommRing A] (hA : IsDimLeOneNoethDomain A) :
    ∀ (J : Ideal A), J ≠ ⊥ →
      ∃ L : List {M : Ideal A // M.IsMaximal}, (L.map Subtype.val).prod ≤ J := by
  have _ := hA.1
  intro J0
  exact WellFounded.fix (isNoetherian_iff.mp hA.1)
    (C := fun J : Ideal A => J ≠ ⊥ →
      ∃ L : List {M : Ideal A // M.IsMaximal}, (L.map Subtype.val).prod ≤ J)
    (fun J ih hJne => by
  by_cases htop : J = ⊤
  · exact ⟨[], by simp [htop]⟩
  · by_cases hpr : J.IsPrime
    · exact ⟨[⟨J, hA.2.2 J hpr hJne⟩], by simp⟩
    · rw [Ideal.isPrime_iff] at hpr
      push Not at hpr
      obtain ⟨a, b, hab, ha, hb⟩ := hpr htop
      have hlt₁ : J < J ⊔ Ideal.span {a} :=
        lt_of_le_of_ne le_sup_left fun h =>
          ha (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self a))
      have hlt₂ : J < J ⊔ Ideal.span {b} :=
        lt_of_le_of_ne le_sup_left fun h =>
          hb (h ▸ Ideal.mem_sup_right (Ideal.mem_span_singleton_self b))
      obtain ⟨L₁, hL₁⟩ := ih _ hlt₁ (fun h => hJne (le_bot_iff.mp (h ▸ le_sup_left)))
      obtain ⟨L₂, hL₂⟩ := ih _ hlt₂ (fun h => hJne (le_bot_iff.mp (h ▸ le_sup_left)))
      refine ⟨L₁ ++ L₂, ?_⟩
      rw [List.map_append, List.prod_append]
      refine (Ideal.mul_mono hL₁ hL₂).trans ?_
      rw [Ideal.mul_le]
      intro u hu v hv
      rcases Submodule.mem_sup.mp hu with ⟨j₁, hj₁, r₁, hr₁, rfl⟩
      rcases Submodule.mem_sup.mp hv with ⟨j₂, hj₂, r₂, hr₂, rfl⟩
      obtain ⟨c₁, rfl⟩ := Ideal.mem_span_singleton.mp hr₁
      obtain ⟨c₂, rfl⟩ := Ideal.mem_span_singleton.mp hr₂
      have heq : (j₁ + a * c₁) * (j₂ + b * c₂) =
          j₁ * (j₂ + b * c₂) + a * c₁ * j₂ + c₁ * c₂ * (a * b) := by ring
      rw [heq]
      exact add_mem (add_mem (J.mul_mem_right _ hj₁) (J.mul_mem_left _ hj₂))
        (J.mul_mem_left _ hab)) J0

/-- In a `IsDimLeOneNoethDomain A`, any nonzero element `f ≠ 0` lies in only finitely many
maximal ideals. -/
private lemma finite_maxIdeals_containing {A : Type} [CommRing A] (hA : IsDimLeOneNoethDomain A)
    {f : A} (hf : f ≠ 0) :
    Set.Finite {M : {M : Ideal A // M.IsMaximal} | f ∈ M.1} := by
  have hne : Ideal.span ({f} : Set A) ≠ ⊥ := fun h =>
    hf (Ideal.mem_bot.mp (h ▸ Ideal.mem_span_singleton_self f))
  obtain ⟨L, hL⟩ := exists_maxProd_le hA _ hne
  refine L.toFinset.finite_toSet.subset fun M hM => List.mem_toFinset.mpr ?_
  have hlist : ∀ K : List (Ideal A), K.prod ≤ M.1 → ∃ I ∈ K, I ≤ M.1 := fun K => by
    induction K with
    | nil =>
      intro h; exfalso; apply M.2.ne_top; rw [eq_top_iff]
      simpa only [List.prod_nil, Ideal.one_eq_top] using h
    | cons I Kt ih =>
      intro h; rw [List.prod_cons] at h
      rcases M.2.isPrime.mul_le.mp h with hI | hKt
      · exact ⟨I, List.mem_cons_self, hI⟩
      · obtain ⟨I', h1, h2⟩ := ih hKt; exact ⟨I', List.mem_cons_of_mem _ h1, h2⟩
  obtain ⟨I, hIL, hIM⟩ := hlist _ (hL.trans ((Ideal.span_singleton_le_iff_mem M.1).mpr hM))
  obtain ⟨N, hNL, rfl⟩ := List.mem_map.mp hIL
  have hNM : N = M := Subtype.ext (N.2.eq_of_le M.2.ne_top hIM)
  exact hNM ▸ hNL

/-- Pairwise coprimality of powers of distinct maximal ideals. -/
private lemma maxIdeal_pow_sup_prod {A : Type} [CommRing A] {M : {M : Ideal A // M.IsMaximal}}
    (s : Finset {M : Ideal A // M.IsMaximal}) (hMs : M ∉ s) (e : ℕ)
    (d : {M : Ideal A // M.IsMaximal} → ℕ) :
    M.1 ^ e ⊔ (∏ N ∈ s, N.1 ^ d N) = ⊤ := by
  rw [← Ideal.isCoprime_iff_sup_eq]
  refine IsCoprime.prod_right fun N hN => ?_
  have hne : M.1 ≠ N.1 := fun h => hMs (Subtype.ext h ▸ hN)
  exact (Ideal.isCoprime_iff_sup_eq.mpr (Ideal.IsMaximal.coprime_of_ne M.2 N.2 hne)).pow

/-- Torsion submodule of an `A`-module `I` over a domain `A`. -/
private def domTorsion (A : Type) [CommRing A] [IsDomain A]
    (I : Type) [AddCommGroup I] [Module A I] : Submodule A I where
  carrier := {x : I | ∃ a : A, a ≠ 0 ∧ a • x = 0}
  add_mem' := by
    rintro x y ⟨a, ha, hax⟩ ⟨b, hb, hby⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    rw [smul_add, mul_smul a b y, hby, smul_zero, add_zero, mul_comm a b, mul_smul b a x, hax,
      smul_zero]
  zero_mem' := ⟨1, one_ne_zero, smul_zero 1⟩
  smul_mem' := by
    rintro r x ⟨a, ha, hax⟩
    exact ⟨a, ha, by rw [smul_comm, hax, smul_zero]⟩

private lemma domTorsion_baer {A : Type} [CommRing A] [IsNoetherianRing A] [IsDomain A]
    {I : Type} [AddCommGroup I] [Module A I] (hI : Module.Baer A I) :
    Module.Baer A (domTorsion A I) := by
  intro J g
  by_cases hJ : J = ⊥
  · refine ⟨0, fun x hx => Subtype.ext ?_⟩
    have hx0 : (⟨x, hx⟩ : J) = 0 := Subtype.ext (Ideal.mem_bot.mp (hJ ▸ hx))
    simp [hx0]
  · obtain ⟨a₀, ha₀J, ha₀ne⟩ : ∃ a₀ ∈ J, a₀ ≠ 0 := by
      by_contra hall; apply hJ; rw [eq_bot_iff]; intro x hx
      by_contra hne; exact hall ⟨x, hx, hne⟩
    obtain ⟨s₀, hs₀ne, hs₀⟩ := (g ⟨a₀, ha₀J⟩).2
    obtain ⟨h, hh⟩ := hI J ((domTorsion A I).subtype.comp g)
    have h1_mem : h 1 ∈ domTorsion A I := ⟨s₀ * a₀, mul_ne_zero hs₀ne ha₀ne, by
      rw [mul_smul, ← map_smul, smul_eq_mul, mul_one, hh a₀ ha₀J]
      exact hs₀⟩
    refine ⟨LinearMap.toSpanSingleton A (domTorsion A I) ⟨h 1, h1_mem⟩, fun x hx => Subtype.ext ?_⟩
    change x • h 1 = (g ⟨x, hx⟩).1
    rw [← map_smul, smul_eq_mul, mul_one, hh x hx]; rfl

/-- `M`-primary torsion submodule `{x : T | ∃ e, M^e • x = 0}`. -/
private def maxPrimary {A : Type} [CommRing A] {T : Type} [AddCommGroup T] [Module A T]
    (M : {M : Ideal A // M.IsMaximal}) : Submodule A T where
  carrier := {x : T | ∃ e : ℕ, ∀ r ∈ M.1 ^ e, r • x = 0}
  add_mem' := by
    rintro x y ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
    refine ⟨e₁ + e₂, fun r hr => ?_⟩
    rw [smul_add, h₁ r (Ideal.pow_le_pow_right (by omega) hr),
      h₂ r (Ideal.pow_le_pow_right (by omega) hr), add_zero]
  zero_mem' := ⟨0, fun _ _ => smul_zero _⟩
  smul_mem' := by
    rintro c x ⟨e, he⟩
    exact ⟨e, fun r hr => by rw [smul_comm, he r hr, smul_zero]⟩

/-- Every torsion module over a `IsDimLeOneNoethDomain A` is the direct sum of its `M`-primary
submodules across all maximal ideals `M`. -/
private lemma list_maxProd_eq {A : Type} [CommRing A]
    [DecidableEq {M : Ideal A // M.IsMaximal}]
    (L : List {M : Ideal A // M.IsMaximal}) :
    (∏ M ∈ L.toFinset, M.1 ^ L.count M) = (L.map Subtype.val).prod := by
  induction L with
  | nil => simp
  | cons M tail ih =>
    simp only [List.map_cons, List.prod_cons]
    by_cases hMt : M ∈ tail.toFinset
    · have hins : (M :: tail).toFinset = tail.toFinset := by
        ext N; simp only [List.mem_toFinset, List.mem_cons]
        exact ⟨fun h => h.elim (fun he => he ▸ List.mem_toFinset.mp hMt) id, Or.inr⟩
      rw [hins, ← Finset.mul_prod_erase tail.toFinset _ hMt, ← ih,
        ← Finset.mul_prod_erase tail.toFinset (fun N => N.1 ^ tail.count N) hMt,
        List.count_cons_self, pow_succ', mul_assoc]
      congr 2; refine Finset.prod_congr rfl fun N hN => ?_
      rw [List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hN))]
    · have hins : (M :: tail).toFinset = insert M tail.toFinset := by
        ext N; simp [List.mem_toFinset]
      rw [hins, Finset.prod_insert hMt, List.count_cons_self,
        List.count_eq_zero.mpr (fun h => hMt (List.mem_toFinset.mpr h)), zero_add, pow_one, ← ih]
      congr 1; refine Finset.prod_congr rfl fun N hN => ?_
      have hne : M ≠ N := fun h => hMt (by rwa [h])
      rw [List.count_cons_of_ne hne]

private lemma maxProd_erase_iSup_eq_top {A : Type} [CommRing A]
    [DecidableEq {M : Ideal A // M.IsMaximal}]
    (s : Finset {M : Ideal A // M.IsMaximal}) (hs : s.Nonempty)
    (e : {M : Ideal A // M.IsMaximal} → ℕ) :
    (⨆ M ∈ s, ∏ N ∈ s.erase M, N.1 ^ e N) = ⊤ := by
  by_contra hne
  obtain ⟨Q, hQmax, hleQ⟩ := Ideal.exists_le_maximal _ hne
  let QM : {M : Ideal A // M.IsMaximal} := ⟨Q, hQmax⟩
  obtain ⟨M₀, hM₀s⟩ := hs
  have hstep : ∀ M₁ ∈ s, ∃ N ∈ s.erase M₁, N = QM := fun M₁ hM₁ => by
    have hle : (∏ N ∈ s.erase M₁, N.1 ^ e N) ≤ Q :=
      (le_biSup (fun M => ∏ N ∈ s.erase M, N.1 ^ e N) hM₁).trans hleQ
    have hfin : ∀ t : Finset {M : Ideal A // M.IsMaximal},
        (∏ N ∈ t, N.1 ^ e N) ≤ Q → ∃ N ∈ t, N.1 ^ e N ≤ Q := fun t => by
      induction t using Finset.cons_induction with
      | empty =>
        intro h; exfalso; apply hQmax.ne_top; rw [eq_top_iff]
        simpa only [Finset.prod_empty, Ideal.one_eq_top] using h
      | cons a u ha ih =>
        intro h; rw [Finset.prod_cons] at h
        rcases hQmax.isPrime.mul_le.mp h with h1 | h2
        · exact ⟨a, Finset.mem_cons_self a u, h1⟩
        · obtain ⟨N, hN, hNQ⟩ := ih h2; exact ⟨N, Finset.mem_cons_of_mem hN, hNQ⟩
    obtain ⟨N, hNs, hNQ⟩ := hfin _ hle
    exact ⟨N, hNs, Subtype.ext (N.2.eq_of_le hQmax.ne_top (hQmax.isPrime.le_of_pow_le hNQ))⟩
  by_cases hQs : QM ∈ s
  · obtain ⟨N, hNs, hN⟩ := hstep QM hQs
    exact Finset.ne_of_mem_erase hNs hN
  · obtain ⟨N, hNs, hN⟩ := hstep M₀ hM₀s
    exact hQs (hN ▸ Finset.erase_subset M₀ s hNs)

private lemma ideal_mul_mem_left {A : Type} [CommRing A] {I J : Ideal A} {v : A} (hv : v ∈ I * J) :
    v ∈ I :=
  Submodule.mul_induction_on hv (fun _ hr s _ => I.mul_mem_right s hr) (fun _ _ => I.add_mem)

private lemma ideal_mul_mem_right {A : Type} [CommRing A] {I J : Ideal A} {v : A} (hv : v ∈ I * J)
    :
    v ∈ J :=
  Submodule.mul_induction_on hv (fun r _ _ hs => J.mul_mem_left r hs) (fun _ _ => J.add_mem)

private lemma mem_of_mem_finset_prod {ι A : Type} [CommRing A] [DecidableEq ι]
    (s : Finset ι) (I : ι → Ideal A)
    {i : ι} (hi : i ∈ s) {v : A} (hv : v ∈ ∏ j ∈ s, I j) : v ∈ I i := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Finset.notMem_empty i hi)
  | insert a t hat ih =>
    rw [Finset.prod_insert hat] at hv
    rcases Finset.mem_insert.mp hi with rfl | hit
    · exact ideal_mul_mem_left hv
    · exact ih hit (ideal_mul_mem_right hv)

private lemma torsionPrimary_injective {A : Type} [CommRing A]
    (T : Type) [AddCommGroup T] [Module A T] :
    Function.Injective
      (DirectSum.coeLinearMap fun M : {M : Ideal A // M.IsMaximal} => maxPrimary (T := T) M) := by
  classical
  intro z₁ z₂ hz'
  rw [← sub_eq_zero]; set z := z₁ - z₂
  have hz : DirectSum.coeLinearMap (fun M => maxPrimary (T := T) M) z = 0 := by
    rw [map_sub, hz', sub_self]
  ext M : 1; apply Subtype.ext
  change (z M : T) = 0
  obtain ⟨e, he⟩ := (z M).2
  let s := (DFinsupp.support z).erase M
  choose d hd using fun N : {M : Ideal A // M.IsMaximal} => (z N).2
  have hsup := maxIdeal_pow_sup_prod s (Finset.notMem_erase M _) e d
  obtain ⟨u, hu, v, hv, huv⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_top)
  have hsum : ∑ N ∈ DFinsupp.support z, (z N : T) = 0 := by
    have hz0 := hz
    rw [← DirectSum.sum_support_of z, map_sum] at hz0
    simpa only [DirectSum.coeLinearMap_of] using hz0
  have hkill : ∀ N ∈ s, v • (z N : T) = 0 := fun N hN =>
    hd N v (mem_of_mem_finset_prod s (fun K => K.1 ^ d K) hN hv)
  have hvz : v • (z M : T) = 0 := by
    by_cases hMz : M ∈ DFinsupp.support z
    · have hsp : v • ∑ N ∈ DFinsupp.support z, (z N : T) = 0 := by rw [hsum, smul_zero]
      rw [← Finset.add_sum_erase _ _ hMz, smul_add, Finset.smul_sum,
        Finset.sum_eq_zero hkill, add_zero] at hsp
      exact hsp
    · rw [DFinsupp.notMem_support_iff.mp hMz]; simp
  calc (z M : T) = (1 : A) • (z M : T) := (one_smul _ _).symm
    _ = (u + v) • (z M : T) := by rw [huv]
    _ = u • (z M : T) + v • (z M : T) := add_smul u v _
    _ = 0 := by rw [he u hu, hvz, add_zero]

private lemma torsionPrimary_surjective {A : Type} [CommRing A] (hA : IsDimLeOneNoethDomain A)
    (T : Type) [AddCommGroup T] [Module A T]
    (htors : ∀ x : T, ∃ a : A, a ≠ 0 ∧ a • x = 0) :
    Function.Surjective
      (DirectSum.coeLinearMap fun M : {M : Ideal A // M.IsMaximal} => maxPrimary (T := T) M) := by
  classical
  intro x
  obtain ⟨a, hane, hax⟩ := htors x
  let J : Ideal A :=
    { carrier := {r : A | r • x = 0}
      add_mem' := fun h₁ h₂ => by change _ = 0; rw [add_smul, h₁, h₂, add_zero]
      zero_mem' := zero_smul A x
      smul_mem' := fun c _ h => by change _ = 0; rw [smul_eq_mul, mul_smul, h, smul_zero] }
  have hJne : J ≠ ⊥ := fun h => hane (Ideal.mem_bot.mp (h ▸ hax))
  obtain ⟨L, hL⟩ := exists_maxProd_le hA J hJne
  let s : Finset {M : Ideal A // M.IsMaximal} := L.toFinset
  let e : {M : Ideal A // M.IsMaximal} → ℕ := fun M => L.count M
  have hprod_le : (∏ M ∈ s, M.1 ^ e M) ≤ J := (list_maxProd_eq L).trans_le hL
  by_cases hs : s = ∅
  · rw [hs, Finset.prod_empty, Ideal.one_eq_top, top_le_iff] at hprod_le
    have h1 : (1 : A) ∈ J := hprod_le.symm ▸ Submodule.mem_top
    have hx0 : x = 0 := (one_smul A x).symm.trans h1
    exact ⟨0, by rw [map_zero, hx0]⟩
  · have hsup_top := maxProd_erase_iSup_eq_top s (Finset.nonempty_iff_ne_empty.mpr hs) e
    have h1mem : (1 : A) ∈ ⨆ M ∈ s, ∏ N ∈ s.erase M, N.1 ^ e N :=
      hsup_top.symm ▸ Submodule.mem_top
    rw [Submodule.mem_iSup_finset_iff_exists_sum] at h1mem
    obtain ⟨c, hc⟩ := h1mem
    have hprim : ∀ M : s, (c M.1 : A) • x ∈ maxPrimary (T := T) M.1 := fun M =>
      ⟨e M.1, fun r hr => by
        rw [← mul_smul]
        have hmem : r * (c M.1 : A) ∈ ∏ N ∈ s, N.1 ^ e N := by
          rw [← Finset.mul_prod_erase s _ M.2]
          exact Ideal.mul_mem_mul hr (c M.1).2
        exact hprod_le hmem⟩
    refine ⟨∑ M ∈ s.attach, DirectSum.of (fun N => maxPrimary (T := T) N) M.1
      ⟨(c M.1 : A) • x, hprim M⟩, ?_⟩
    simp only [map_sum, DirectSum.coeLinearMap_of]
    rw [Finset.sum_attach s (fun M => (c M : A) • x), ← Finset.sum_smul, hc, one_smul]

private noncomputable def torsionPrimaryEquiv {A : Type} [CommRing A] (hA : IsDimLeOneNoethDomain
    A)
    (T : Type) [AddCommGroup T] [Module A T]
    (htors : ∀ x : T, ∃ a : A, a ≠ 0 ∧ a • x = 0) :
    DirectSum {M : Ideal A // M.IsMaximal} (fun M => maxPrimary (T := T) M) ≃ₗ[A] T := by
  classical
  exact LinearEquiv.ofBijective (DirectSum.coeLinearMap fun M => maxPrimary (T := T) M)
    ⟨torsionPrimary_injective T, torsionPrimary_surjective hA T htors⟩

/-- Multiplicative action of `f ∉ M` on `maxPrimary M` is bijective. -/
private lemma maxPrimary_smul_bijective {A : Type} [CommRing A] {T : Type} [AddCommGroup T] [Module
    A T]
    (M : {M : Ideal A // M.IsMaximal}) {f : A} (hf : f ∉ M.1) :
    Function.Bijective (fun y : maxPrimary (T := T) M => f • y) := by
  have hcop : ∀ e : ℕ, ∃ a b : A, b ∈ M.1 ^ e ∧ a * f + b = 1 := fun e => by
    have hsup : Ideal.span ({f} : Set A) ⊔ M.1 = ⊤ := by
      by_contra hnt
      have heq : M.1 = Ideal.span ({f} : Set A) ⊔ M.1 := M.2.eq_of_le hnt le_sup_right
      exact hf (heq.symm ▸ Ideal.mem_sup_left (Ideal.mem_span_singleton_self f))
    have hc : IsCoprime (Ideal.span ({f} : Set A)) (M.1 ^ e) :=
      (Ideal.isCoprime_iff_sup_eq.mpr hsup).pow_right
    obtain ⟨u, hu, b, hb, hub⟩ :=
      Submodule.mem_sup.mp ((Ideal.isCoprime_iff_sup_eq.mp hc).symm ▸ Submodule.mem_top)
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hu
    exact ⟨a, b, hb, by rw [mul_comm a f]; exact hub⟩
  refine ⟨fun y₁ y₂ h => ?_, fun y => ?_⟩
  · have hsub : f • (y₁ - y₂) = 0 := by rw [smul_sub]; exact sub_eq_zero.mpr h
    obtain ⟨e, he⟩ := (y₁ - y₂).2
    obtain ⟨a, b, hb, hab⟩ := hcop e
    have h0 : ((y₁ - y₂ : maxPrimary M) : T) = 0 := by
      calc ((y₁ - y₂ : maxPrimary M) : T) = (1 : A) • (y₁ - y₂).1 := (one_smul _ _).symm
        _ = (a * f + b) • (y₁ - y₂).1 := by rw [hab]
        _ = a • (f • (y₁ - y₂).1) + b • (y₁ - y₂).1 := by rw [add_smul, mul_smul]
        _ = 0 := by rw [show f • (y₁ - y₂).1 = 0 from congrArg Subtype.val hsub,
            smul_zero, he b hb, add_zero]
    exact sub_eq_zero.mp (Subtype.ext h0)
  · obtain ⟨e, he⟩ := y.2
    obtain ⟨a, b, hb, hab⟩ := hcop e
    refine ⟨a • y, Subtype.ext ?_⟩
    change f • (a • y.1) = y.1
    calc f • (a • y.1) = (a * f) • y.1 := by rw [← mul_smul, mul_comm]
      _ = (a * f) • y.1 + b • y.1 := by rw [he b hb, add_zero]
      _ = (a * f + b) • y.1 := (add_smul _ _ _).symm
      _ = y.1 := by rw [hab, one_smul]

/-- Submodule of `⨁ M, maxPrimary M` supported on `{M | f ∉ M.1}`, realizing `(⨁ M, T_M)[f^{-1}]`.
-/
private def primaryAwaySub {A : Type} [CommRing A] (T : Type) [AddCommGroup T] [Module A T] (f : A)
    :
    Submodule A (DirectSum {M : Ideal A // M.IsMaximal} (fun M => maxPrimary (T := T) M)) where
  carrier := {z | ∀ M : {M : Ideal A // M.IsMaximal}, f ∈ M.1 → z M = 0}
  add_mem' h₁ h₂ M hM := by rw [DirectSum.add_apply, h₁ M hM, h₂ M hM, add_zero]
  zero_mem' _ _ := rfl
  smul_mem' c z hz M hM := by change c • z M = 0; rw [hz M hM, smul_zero]

private lemma dsum_of_ne {A : Type} [CommRing A] {T : Type} [AddCommGroup T] [Module A T]
    [DecidableEq {M : Ideal A // M.IsMaximal}]
    {N M : {M : Ideal A // M.IsMaximal}} (x : maxPrimary (T := T) N) (h : N ≠ M) :
    DirectSum.of (fun K => maxPrimary (T := T) K) N x M = 0 :=
  DFinsupp.single_eq_of_ne h.symm

private def primaryAwayProj {A : Type} [CommRing A] (T : Type) [AddCommGroup T] [Module A T] (f :
    A) :
    DirectSum {M : Ideal A // M.IsMaximal} (fun M => maxPrimary (T := T) M) →ₗ[A]
      primaryAwaySub T f := by
  classical
  let fn (w : DirectSum {M : Ideal A // M.IsMaximal} (fun N => maxPrimary (T := T) N)) :
      DirectSum {M : Ideal A // M.IsMaximal} (fun N => maxPrimary (T := T) N) :=
    ∑ N ∈ (DFinsupp.support w).filter (fun N => f ∉ N.1),
      DirectSum.of (fun N => maxPrimary (T := T) N) N (w N)
  have hfn_mem : ∀ z, fn z ∈ primaryAwaySub T f := fun z M hM => by
    dsimp only [fn]; rw [DFinsupp.finsetSum_apply]
    exact Finset.sum_eq_zero fun N hN =>
      dsum_of_ne (z N) (fun h => (Finset.mem_filter.mp hN).2 (by rwa [h]))
  refine
    { toFun := fun z => ⟨fn z, hfn_mem z⟩
      map_add' := fun z₁ z₂ => Subtype.ext (DFinsupp.ext (f := fn (z₁ + z₂))
        (g := fn z₁ + fn z₂) fun M => by
        change fn (z₁ + z₂) M = fn z₁ M + fn z₂ M
        dsimp only [fn]
        rw [DFinsupp.finsetSum_apply, DFinsupp.finsetSum_apply, DFinsupp.finsetSum_apply]
        by_cases hM : f ∉ M.1
        · have hev : ∀ w : DirectSum _ (fun N => maxPrimary (T := T) N),
              (∑ N ∈ (DFinsupp.support w).filter (fun N => f ∉ N.1),
                DirectSum.of (fun N => maxPrimary (T := T) N) N (w N)) M = w M := fun w => by
            rw [DFinsupp.finsetSum_apply]
            by_cases hw : M ∈ DFinsupp.support w
            · rw [Finset.sum_eq_single M, DirectSum.of_eq_same]
              · intro N _ hne; exact dsum_of_ne (w N) hne
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨hw, hM⟩) h
            · rw [Finset.sum_eq_zero, DFinsupp.notMem_support_iff.mp hw]
              intro N hN; exact dsum_of_ne (w N)
                (fun h => hw (by rw [← h]; exact (Finset.mem_filter.mp hN).1))
          have h1 := hev z₁; have h2 := hev z₂; have h12 := hev (z₁ + z₂)
          rw [DFinsupp.finsetSum_apply] at h1 h2 h12
          rw [h12, h1, h2, DirectSum.add_apply]
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
          all_goals (intro N hN; exact DFinsupp.single_eq_of_ne (fun h =>
            (Finset.mem_filter.mp hN).2 (by rw [← h]; exact Classical.not_not.mp hM))))
      map_smul' := fun c z => Subtype.ext (DFinsupp.ext (f := fn (c • z))
        (g := c • fn z) fun M => by
        change fn (c • z) M = c • fn z M
        dsimp only [fn]; rw [DFinsupp.finsetSum_apply, DFinsupp.finsetSum_apply]
        by_cases hM : f ∉ M.1
        · have hev : ∀ w : DirectSum _ (fun N => maxPrimary (T := T) N),
              ∑ N ∈ (DFinsupp.support w).filter (fun N => f ∉ N.1),
                (DirectSum.of (fun N => maxPrimary (T := T) N) N (w N)) M = w M := fun w => by
            by_cases hw : M ∈ DFinsupp.support w
            · rw [Finset.sum_eq_single M, DirectSum.of_eq_same]
              · intro N _ hne; exact dsum_of_ne (w N) hne
              · intro h; exact absurd (Finset.mem_filter.mpr ⟨hw, hM⟩) h
            · rw [Finset.sum_eq_zero, DFinsupp.notMem_support_iff.mp hw]
              intro N hN; exact dsum_of_ne (w N)
                (fun h => hw (by rw [← h]; exact (Finset.mem_filter.mp hN).1))
          rw [hev (c • z), hev z]; rfl
        · rw [Finset.sum_eq_zero, Finset.sum_eq_zero, smul_zero]
          all_goals (intro N hN; exact DFinsupp.single_eq_of_ne (fun h =>
            (Finset.mem_filter.mp hN).2 (by rw [← h]; exact Classical.not_not.mp hM)))) }

private lemma primaryAwayProj_apply {A : Type} [CommRing A] {T : Type} [AddCommGroup T] [Module A
    T]
    (f : A) (z : DirectSum {M : Ideal A // M.IsMaximal} (fun M => maxPrimary (T := T) M))
    (M : {M : Ideal A // M.IsMaximal}) :
    (primaryAwayProj T f z).1 M = @ite _ (f ∉ M.1) (Classical.propDecidable _) (z M) 0 := by
  classical
  change (∑ N ∈ (DFinsupp.support z).filter (fun N => f ∉ N.1),
    DirectSum.of (fun N => maxPrimary (T := T) N) N (z N)) M = _
  rw [DFinsupp.finsetSum_apply]
  by_cases hM : f ∉ M.1
  · rw [if_pos hM]
    by_cases hz : M ∈ DFinsupp.support z
    · rw [Finset.sum_eq_single M, DirectSum.of_eq_same]
      · intro N _ hne; exact dsum_of_ne (z N) hne
      · intro h; exact absurd (Finset.mem_filter.mpr ⟨hz, hM⟩) h
    · rw [Finset.sum_eq_zero, DFinsupp.notMem_support_iff.mp hz]
      intro N hN; exact dsum_of_ne (z N) (fun h =>
        hz (by rw [← h]; exact (Finset.mem_filter.mp hN).1))
  · rw [if_neg hM]
    exact Finset.sum_eq_zero fun N hN =>
      dsum_of_ne (z N) (fun h =>
        (Finset.mem_filter.mp hN).2 (by rw [h]; exact Classical.not_not.mp hM))

private lemma isLocalizedModule_primaryAwayProj {A : Type} [CommRing A]
    (T : Type) [AddCommGroup T] [Module A T] (f : A) :
    IsLocalizedModule.Away f (primaryAwayProj T f) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, k, rfl⟩
    suffices h1 : Function.Bijective (fun w : primaryAwaySub T f => f • w) by
      have hk : Function.Bijective (fun w : primaryAwaySub T f => (f ^ k) • w) := by
        induction k with
        | zero => simp only [pow_zero, one_smul]; exact Function.bijective_id
        | succ n ihn =>
          have : (fun w : primaryAwaySub T f => (f ^ (n + 1)) • w) =
              (fun w => f • w) ∘ (fun w => (f ^ n) • w) := by
            funext w; simp [pow_succ', mul_smul]
          rw [this]; exact h1.comp ihn
      exact end_isUnit_of_bij (Algebra.lsmul A A (primaryAwaySub T f) (f ^ k)) ⟨fun _ _ h =>
        hk.1 h, fun w => hk.2 w⟩
    refine ⟨fun w₁ w₂ h => Subtype.ext <| DFinsupp.ext fun M => ?_, fun w => ?_⟩
    · by_cases hM : f ∉ M.1
      · exact (maxPrimary_smul_bijective M hM).1 (by
          have := congrArg (fun u : primaryAwaySub T f => u.1 M) h; exact this)
      · push Not at hM; rw [w₁.2 M hM, w₂.2 M hM]
    · have hex : ∀ M : DFinsupp.support w.1, ∃ y : maxPrimary M.1, f • y = w.1 M.1 := fun M => by
        have hM : f ∉ M.1.1 := fun hf =>
          (DFinsupp.mem_support_toFun w.1 M.1).mp M.2 (w.2 M.1 hf)
        exact (maxPrimary_smul_bijective M.1 hM).2 (w.1 M.1)
      choose yf hyf using hex
      let u : DirectSum {M : Ideal A // M.IsMaximal} (fun N => maxPrimary (T := T) N) :=
        ∑ M ∈ (DFinsupp.support w.1).attach, DirectSum.of (fun N => maxPrimary (T :=
          T) N) M.1 (yf M)
      have hu : u ∈ primaryAwaySub T f := fun M hM => by
        dsimp only [u]; rw [DFinsupp.finsetSum_apply]
        refine Finset.sum_eq_zero fun N _ => dsum_of_ne (yf N) fun h =>
          (DFinsupp.mem_support_toFun w.1 N.1).mp N.2 (w.2 N.1 (by rwa [h]))
      refine ⟨⟨u, hu⟩, Subtype.ext <| DFinsupp.ext fun M => ?_⟩
      change f • u M = w.1 M
      dsimp only [u]; rw [DFinsupp.finsetSum_apply, Finset.smul_sum]
      by_cases hMs : M ∈ DFinsupp.support w.1
      · rw [Finset.sum_eq_single ⟨M, hMs⟩, DirectSum.of_eq_same, hyf]
        · intro N _ hne
          rw [dsum_of_ne (yf N) (fun h => hne (Subtype.ext h)), smul_zero]
        · intro h; exact absurd (Finset.mem_attach _ _) h
      · rw [Finset.sum_eq_zero, DFinsupp.notMem_support_iff.mp hMs]
        intro N _
        rw [dsum_of_ne (yf N) (fun h => hMs (by rw [← h]; exact N.2)), smul_zero]
  · intro w
    refine ⟨(w.1, 1), Subtype.ext <| DFinsupp.ext fun M => ?_⟩
    change (1 : A) • w.1 M = (primaryAwayProj T f w.1).1 M
    rw [one_smul, primaryAwayProj_apply]
    by_cases hM : f ∉ M.1
    · rw [if_pos hM]
    · rw [if_neg hM]; exact w.2 M (Classical.not_not.mp hM)
  · intro z₁ z₂ h
    let d := z₁ - z₂
    have hd : ∀ M, f ∉ M.1 → d M = 0 := fun M hM => by
      have h0 : primaryAwayProj T f d = 0 := by rw [map_sub, h, sub_self]
      have hm := congrArg (fun u : primaryAwaySub T f => u.1 M) h0
      rwa [primaryAwayProj_apply, if_pos hM] at hm
    choose ef hef using fun M : {M : Ideal A // M.IsMaximal} => (d M).2
    let E : ℕ := (DFinsupp.support d).sup ef
    refine ⟨⟨f ^ E, E, rfl⟩, ?_⟩
    change (f ^ E) • z₁ = (f ^ E) • z₂
    rw [← sub_eq_zero, ← smul_sub (f ^ E) z₁ z₂]
    refine DFinsupp.ext fun M => ?_
    change (f ^ E) • d M = 0
    by_cases hMs : M ∈ DFinsupp.support d
    · have hfM : f ∈ M.1 := by
        by_contra hnot; exact (DFinsupp.mem_support_toFun d M).mp hMs (hd M hnot)
      have hle : ef M ≤ E := Finset.le_sup hMs
      have hpow : f ^ E ∈ M.1 ^ ef M :=
        Ideal.pow_le_pow_right hle (Ideal.pow_mem_pow hfM E)
      exact Subtype.ext (hef M (f ^ E) hpow)
    · rw [DFinsupp.notMem_support_iff.mp hMs, smul_zero]

/-- For a torsion module `T` over a `IsDimLeOneNoethDomain A`, `tilde T` is flasque on `Spec A`
(it is the direct sum of skyscraper sheaves `maxPrimary M` over all maximal ideals `M`). -/
private lemma tilde_res_toOpen {A : Type} [CommRing A] (M : ModuleCat.{0} A)
    {U V : (Spec (CommRingCat.of A)).Opens} (i : V ⟶ U) (m : M) :
    (AlgebraicGeometry.tilde (R := CommRingCat.of A) M).val.map i.op
      (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M U m) =
      AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) M V m :=
  ConcreteCategory.congr_hom
    (AlgebraicGeometry.tilde.toOpen_res (R := CommRingCat.of A) M U V i) m

private lemma sheafMod_section_ext {X : Scheme.{0}} (G : X.Modules) {U : X.Opens}
    {ι : Type} (W : ι → X.Opens) (hW : ∀ a, W a ≤ U)
    (hcov : ∀ x ∈ U, ∃ a, x ∈ W a) (s₁ s₂ : Γ(G, U))
    (h : ∀ a, G.val.map (homOfLE (hW a)).op s₁ = G.val.map (homOfLE (hW a)).op s₂) :
    s₁ = s₂ :=
  abSheaf_section_ext ((SheafOfModules.toSheaf X.ringCatSheaf).obj G) W hW hcov s₁ s₂ h

private lemma isFlasque_tilde_torsion {A : Type} [CommRing A] (hA : IsDimLeOneNoethDomain A)
    (T : Type) [AddCommGroup T] [Module A T]
    (htors : ∀ x : T, ∃ a : A, a ≠ 0 ∧ a • x = 0) :
    TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (R := CommRingCat.of A) (ModuleCat.of A T))).obj := by
  classical
  let D := DirectSum {M : Ideal A // M.IsMaximal} (fun M => maxPrimary (T := T) M)
  let eDT : D ≃ₗ[A] T := torsionPrimaryEquiv hA T htors
  let FT := AlgebraicGeometry.tilde (R := CommRingCat.of A) (ModuleCat.of A T)
  let FD := AlgebraicGeometry.tilde (R := CommRingCat.of A) (ModuleCat.of A D)
  let isoFD : FD ≅ FT :=
    (AlgebraicGeometry.tilde.functor (CommRingCat.of A)).mapIso eDT.toModuleIso
  -- Suffices to prove `FD` is flasque!
  suffices hFD : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).obj FD).obj by
    refine ⟨fun {U V} i => ?_⟩
    have _ := hFD.epi i
    let α := (SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).mapIso isoFD
    have hnat : α.inv.hom.app U ≫ ((SheafOfModules.toSheaf _).obj FD).obj.map i ≫
        α.hom.hom.app V = ((SheafOfModules.toSheaf _).obj FT).obj.map i := by
      rw [α.hom.hom.naturality i, ← Category.assoc,
        show α.inv.hom.app U ≫ α.hom.hom.app U = 𝟙 _ from
          congrArg (fun τ => τ.hom.app U) α.inv_hom_id,
        Category.id_comp]
    rw [← hnat]; infer_instance
  -- Establish exact `basicOpen f` equivalence `boEquiv f : Γ(FD, basicOpen f) ≃ₗ[A] primaryAwaySub
  -- T f`!
  let bo : A → (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen
  let secFD (U : (Spec (CommRingCat.of A)).Opens) : ModuleCat.{0} A :=
    ((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).obj FD).presheaf.obj (op U)
  let toOp (U : (Spec (CommRingCat.of A)).Opens) : D →ₗ[A] secFD U :=
    (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A D) U).hom
  have hloc : ∀ f : A, IsLocalizedModule.Away f (toOp (bo f)) := fun f =>
    tilde_isLocAway (CommRingCat.of A) (ModuleCat.of A D) f
  have hlocP : ∀ f : A, IsLocalizedModule.Away f (primaryAwayProj T f) :=
    fun f => isLocalizedModule_primaryAwayProj T f
  let boEq (f : A) : secFD (bo f) ≃ₗ[A] primaryAwaySub T f :=
    IsLocalizedModule.linearEquiv (Submonoid.powers f) (toOp (bo f)) (primaryAwayProj T f)
  have hbo_res : ∀ (f g : A) (h : bo g ≤ bo f) (s : secFD (bo f)) (M : {M : Ideal A //
      M.IsMaximal}),
      (boEq g (FD.val.map (homOfLE h).op s)).1 M =
        if g ∉ M.1 then (boEq f s).1 M else 0 := fun f g h s M => by
    -- Both sides agree on `s = toOp (bo f) z`, and `f^k • s = toOp (bo f) z` with `f ∉ M.1` when
    -- `g ∉ M.1`!
    obtain ⟨⟨z, ⟨_, k, rfl⟩⟩, hzs⟩ := IsLocalizedModule.surj (Submonoid.powers f) (toOp (bo f)) s
    change (f ^ k) • s = toOp (bo f) z at hzs
    by_cases hgM : g ∉ M.1
    · rw [if_pos hgM]
      have hfM : f ∉ M.1 := fun hfM =>
        hgM (by
          have hmem : (⟨M.1, M.2.isPrime⟩ : Spec (CommRingCat.of A)) ∈ bo g := hgM
          exact False.elim ((h hmem) hfM))
      have hbij : ∀ m : ℕ, ∀ a b : maxPrimary (T := T) M, (f ^ m) • a = (f ^ m) • b → a = b := by
        intro m; induction m with
        | zero => intro a b hab; simpa only [pow_zero, one_smul] using hab
        | succ n ihn =>
          intro a b hab
          rw [pow_succ', mul_smul, mul_smul] at hab
          exact ihn a b ((maxPrimary_smul_bijective M hfM).1 hab)
      apply hbij k
      let resfg : secFD (bo f) →ₗ[A] secFD (bo g) :=
        (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).obj FD).presheaf.map
          (homOfLE h).op).hom
      have h1 : (f ^ k) • (boEq g (FD.val.map (homOfLE h).op s)).1 M =
          (boEq g ((f ^ k) • resfg s)).1 M := (congrArg (fun u : primaryAwaySub T g => u.1 M)
            ((boEq g).map_smul (f ^ k) (resfg s))).symm
      have h2 : (f ^ k) • (boEq f s).1 M = (boEq f ((f ^ k) • s)).1 M :=
        (congrArg (fun u : primaryAwaySub T f => u.1 M) ((boEq f).map_smul (f ^ k) s)).symm
      have hsmul_res : (f ^ k) • resfg s = FD.val.map (homOfLE h).op ((f ^ k) • s) :=
        (resfg.map_smul (f ^ k) s).symm
      rw [h1, h2, hsmul_res, hzs]
      have hto : FD.val.map (homOfLE h).op (toOp (bo f) z) = toOp (bo g) z :=
        tilde_res_toOpen (ModuleCat.of A D) (homOfLE h) z
      rw [hto, IsLocalizedModule.linearEquiv_apply, IsLocalizedModule.linearEquiv_apply,
        primaryAwayProj_apply, primaryAwayProj_apply, if_pos hgM, if_pos hfM]
    · rw [if_neg hgM]
      push Not at hgM
      exact (boEq g _).2 M hgM
  -- Now prove `Γ(FD, U) → Γ(FD, V)` is surjective for every `V ≤ U`!
  refine ⟨fun {Uop Vop} i => ?_⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  set U : (Spec (CommRingCat.of A)).Opens := unop Uop
  set V : (Spec (CommRingCat.of A)).Opens := unop Vop
  have hVU : V ≤ U := leOfHom i.unop
  have _ := hA.2.1
  intro s
  by_cases hV : (V : Set (Spec (CommRingCat.of A))).Nonempty
  · -- Extract the coordinate `coord M : maxPrimary M` for every `M`, zero outside `V`!
    have hex_bo : ∀ M : {M : Ideal A // M.IsMaximal},
        (⟨M.1, M.2.isPrime⟩ : Spec (CommRingCat.of A)) ∈ V →
        ∃ f : A, f ∉ M.1 ∧ bo f ≤ V := fun M hMV => by
      obtain ⟨W, ⟨f, rfl⟩, hMW, hWV⟩ :=
        PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hMV V.2
      exact ⟨f, hMW, hWV⟩
    let coord (M : {M : Ideal A // M.IsMaximal}) : maxPrimary (T := T) M :=
      if hMV : (⟨M.1, M.2.isPrime⟩ : Spec (CommRingCat.of A)) ∈ V then
        (boEq (hex_bo M hMV).choose
          (FD.val.map (homOfLE (hex_bo M hMV).choose_spec.2).op s)).1 M
      else 0
    have hcoord_eq : ∀ (g : A) (hgV : bo g ≤ V) (M : {M : Ideal A // M.IsMaximal}),
        g ∉ M.1 → (boEq g (FD.val.map (homOfLE hgV).op s)).1 M = coord M := fun g hgV M hgM => by
      have hMV : (⟨M.1, M.2.isPrime⟩ : Spec (CommRingCat.of A)) ∈ V := hgV hgM
      simp only [coord, dif_pos hMV]
      set f := (hex_bo M hMV).choose
      have hfM : f ∉ M.1 := (hex_bo M hMV).choose_spec.1
      have hfV : bo f ≤ V := (hex_bo M hMV).choose_spec.2
      have hfgM : f * g ∉ M.1 := fun h => (M.2.isPrime.mul_mem_iff_mem_or_mem.mp h).elim hfM hgM
      have hle1 : bo (f * g) ≤ bo f := fun p hp hf => hp (p.asIdeal.mul_mem_right g hf)
      have hle2 : bo (f * g) ≤ bo g := fun p hp hg => hp (p.asIdeal.mul_mem_left f hg)
      have r1 := hbo_res f (f * g) hle1 (FD.val.map (homOfLE hfV).op s) M
      have r2 := hbo_res g (f * g) hle2 (FD.val.map (homOfLE hgV).op s) M
      rw [if_pos hfgM] at r1 r2
      have hres12 : FD.val.map (homOfLE hle1).op (FD.val.map (homOfLE hfV).op s) =
          FD.val.map (homOfLE hle2).op (FD.val.map (homOfLE hgV).op s) :=
        (ConcreteCategory.congr_hom (FD.val.map_comp (homOfLE hfV).op (homOfLE hle1).op)
          s).symm.trans
          (ConcreteCategory.congr_hom (FD.val.map_comp (homOfLE hgV).op (homOfLE hle2).op) s)
      rw [← hres12] at r2; exact r2.symm.trans r1
    -- Show `{M | coord M ≠ 0}` is FINITE!
    obtain ⟨x₀, hx₀V⟩ := hV
    obtain ⟨_, ⟨f₀, rfl⟩, hx₀f, hf₀V⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx₀V V.2
    have hf₀ne : f₀ ≠ 0 := fun h => hx₀f (h ▸ x₀.asIdeal.zero_mem)
    have hfin : Set.Finite {M : {M : Ideal A // M.IsMaximal} | coord M ≠ 0} := by
      let z₀ := (boEq f₀ (FD.val.map (homOfLE hf₀V).op s)).1
      refine ((DFinsupp.support z₀).finite_toSet.union
        (finite_maxIdeals_containing hA hf₀ne)).subset fun M hM => ?_
      by_cases hfM : f₀ ∈ M.1
      · exact Or.inr hfM
      · left; rw [Finset.mem_coe, DFinsupp.mem_support_toFun]
        have hce := hcoord_eq f₀ hf₀V M hfM; exact fun hz => hM (hce.symm.trans hz)
    -- Assemble global element `zGlob : D`!
    let zGlob : D := ∑ M ∈ hfin.toFinset, DirectSum.of _ M (coord M)
    have hzGlob : ∀ M, zGlob M = coord M := fun M => by
      dsimp only [zGlob]; rw [DFinsupp.finsetSum_apply]
      by_cases hM : M ∈ hfin.toFinset
      · rw [Finset.sum_eq_single M, DirectSum.of_eq_same]
        · intro N _ hne; exact dsum_of_ne (coord N) hne
        · intro h; exact absurd hM h
      · rw [Finset.sum_eq_zero]
        · have : ¬ coord M ≠ 0 := fun hc => hM (hfin.mem_toFinset.mpr hc)
          exact (Classical.not_not.mp this).symm
        · intro N hN; exact dsum_of_ne (coord N) (fun h => hM (by rw [← h]; exact hN))
    -- `t := toOp U zGlob ∈ Γ(FD, U)` restricts to `s ∈ Γ(FD, V)` IN ONE SINGLE LINE!!
    refine ⟨toOp U zGlob, ?_⟩
    change FD.val.map i.unop.op _ = s
    rw [tilde_res_toOpen (ModuleCat.of A D) i.unop zGlob]
    refine sheafMod_section_ext FD (fun g : {g : A // bo g ≤ V} => bo g.1) (fun g => g.2)
      (fun x hx => by
        obtain ⟨_, ⟨g, rfl⟩, hxg, hgV⟩ :=
          PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx V.2
        exact ⟨⟨g, hgV⟩, hxg⟩)
      (toOp V zGlob) s fun g => ?_
    rw [tilde_res_toOpen (ModuleCat.of A D) (homOfLE g.2) zGlob]
    refine (boEq g.1).injective <| Subtype.ext <| DFinsupp.ext fun M => ?_
    rw [IsLocalizedModule.linearEquiv_apply, primaryAwayProj_apply, hzGlob]
    by_cases hgM : g.1 ∉ M.1
    · rw [if_pos hgM, hcoord_eq g.1 g.2 M hgM]
    · rw [if_neg hgM]; push Not at hgM; exact ((boEq g.1 _).2 M hgM).symm
  · -- `V = ⊥`: `Γ(FD, ⊥)` is subsingleton, so `0 ↦ 0 = s`!
    refine ⟨0, ?_⟩
    rw [map_zero]
    exact sheafMod_section_ext FD (fun _ : PEmpty => ⊥) (fun _ => bot_le)
      (fun x hx => False.elim (hV ⟨x, hx⟩)) 0 s fun e => PEmpty.elim e

/-- For a torsion-free divisible module `Q` over an integral domain `A`, `tilde Q` is flasque on
`Spec A` (it is constant on all nonempty opens!). -/
private lemma isFlasque_tilde_divisible {A : Type} [CommRing A] [IsDomain A]
    (Q : Type) [AddCommGroup Q] [Module A Q]
    (htf : ∀ (a : A), a ≠ 0 → ∀ x : Q, a • x = 0 → x = 0)
    (hdiv : ∀ (a : A), a ≠ 0 → ∀ x : Q, ∃ y : Q, a • y = x) :
    TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (R := CommRingCat.of A) (ModuleCat.of A Q))).obj := by
  let FQ := AlgebraicGeometry.tilde (R := CommRingCat.of A) (ModuleCat.of A Q)
  let bo : A → (Spec (CommRingCat.of A)).Opens := PrimeSpectrum.basicOpen
  let secFQ (U : (Spec (CommRingCat.of A)).Opens) : ModuleCat.{0} A :=
    ((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).obj FQ).presheaf.obj (op U)
  let toOp (U : (Spec (CommRingCat.of A)).Opens) : Q →ₗ[A] secFQ U :=
    (AlgebraicGeometry.tilde.toOpen (R := CommRingCat.of A) (ModuleCat.of A Q) U).hom
  have hbij_bo : ∀ {f : A}, f ≠ 0 → Function.Bijective (toOp (bo f)) := fun {f} hf => by
    have hloc : IsLocalizedModule.Away f (toOp (bo f)) :=
      tilde_isLocAway (CommRingCat.of A) (ModuleCat.of A Q) f
    have hid : IsLocalizedModule.Away f (LinearMap.id (R := A) (M := Q)) := by
      refine ⟨?_, fun x => ⟨(x, 1), one_smul A x⟩, fun {x y} h => ⟨1, by
        change (1 : A) • x = (1 : A) • y; rw [one_smul, one_smul]; exact h⟩⟩
      rintro ⟨_, k, rfl⟩
      refine end_isUnit_of_bij (Algebra.lsmul A A Q (f ^ k)) ?_
      by_cases hk : k = 0
      · subst hk
        exact ⟨fun _ _ h => by simpa only [pow_zero, map_one, Module.End.one_apply] using h,
          fun x => ⟨x, by simp only [pow_zero, map_one, Module.End.one_apply]⟩⟩
      · have hfk : f ^ k ≠ 0 := pow_ne_zero k hf
        refine ⟨fun x y h => sub_eq_zero.mp (htf _ hfk _ ?_), hdiv _ hfk⟩
        change (f ^ k) • x = (f ^ k) • y at h; rw [smul_sub, h, sub_self]
    let eqv := IsLocalizedModule.linearEquiv (Submonoid.powers f) (LinearMap.id) (toOp (bo f))
    have heq : (toOp (bo f) : Q → secFQ (bo f)) = eqv := funext fun x =>
      (IsLocalizedModule.linearEquiv_apply (Submonoid.powers f) LinearMap.id (toOp (bo f)) x).symm
    rw [heq]; exact eqv.bijective
  refine ⟨fun {Uop Vop} i => ?_⟩
  rw [AddCommGrpCat.epi_iff_surjective]
  set U : (Spec (CommRingCat.of A)).Opens := unop Uop
  set V : (Spec (CommRingCat.of A)).Opens := unop Vop
  intro s
  by_cases hV : (V : Set (Spec (CommRingCat.of A))).Nonempty
  · obtain ⟨x₀, hx₀⟩ := hV
    obtain ⟨_, ⟨f₀, rfl⟩, hx₀f, hf₀V⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx₀ V.2
    have hf₀ : f₀ ≠ 0 := fun h => hx₀f (h ▸ x₀.asIdeal.zero_mem)
    obtain ⟨q, hq⟩ := (hbij_bo hf₀).2 (FQ.val.map (homOfLE hf₀V).op s)
    refine ⟨toOp U q, ?_⟩
    change FQ.val.map i.unop.op _ = s
    rw [tilde_res_toOpen (ModuleCat.of A Q) i.unop q]
    refine sheafMod_section_ext FQ (fun g : {g : A // bo g ≤ V} => bo g.1) (fun g => g.2)
      (fun x hx => by
        obtain ⟨_, ⟨g, rfl⟩, hxg, hgV⟩ :=
          PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx V.2
        exact ⟨⟨g, hgV⟩, hxg⟩) (toOp V q) s fun g => ?_
    by_cases hg0 : g.1 = 0
    · exact sheafMod_section_ext FQ (fun _ : PEmpty => ⊥) (fun _ => bot_le)
        (fun x hx => absurd (hg0 ▸ x.asIdeal.zero_mem : g.1 ∈ x.asIdeal) hx) _ _ fun e =>
          PEmpty.elim e
    · have hfg : f₀ * g.1 ≠ 0 := mul_ne_zero hf₀ hg0
      have hle1 : bo (f₀ * g.1) ≤ bo f₀ := fun p hp hf => hp (p.asIdeal.mul_mem_right g.1 hf)
      have hle2 : bo (f₀ * g.1) ≤ bo g.1 := fun p hp hg => hp (p.asIdeal.mul_mem_left f₀ hg)
      -- Restriction `Γ(FQ, bo g.1) → Γ(FQ, bo (f₀ * g.1))` is injective!
      have hinj : Function.Injective (FQ.val.map (homOfLE hle2).op) := fun a b hab => by
        obtain ⟨qa, rfl⟩ := (hbij_bo hg0).2 a
        obtain ⟨qb, rfl⟩ := (hbij_bo hg0).2 b
        have hta : FQ.val.map (homOfLE hle2).op (toOp (bo g.1) qa) = toOp (bo (f₀ * g.1)) qa :=
          ConcreteCategory.congr_hom (AlgebraicGeometry.tilde.toOpen_res (ModuleCat.of A Q) (bo
            g.1) (bo (f₀ * g.1)) (homOfLE hle2)) qa
        have htb : FQ.val.map (homOfLE hle2).op (toOp (bo g.1) qb) = toOp (bo (f₀ * g.1)) qb :=
          ConcreteCategory.congr_hom (AlgebraicGeometry.tilde.toOpen_res (ModuleCat.of A Q) (bo
            g.1) (bo (f₀ * g.1)) (homOfLE hle2)) qb
        rw [hta, htb] at hab
        exact congrArg (toOp (bo g.1)) ((hbij_bo hfg).1 hab)
      apply hinj
      have h1 : FQ.val.map (homOfLE hle2).op (FQ.val.map (homOfLE g.2).op (toOp V q)) =
          FQ.val.map (homOfLE hle1).op (toOp (bo f₀) q) := by
        rw [tilde_res_toOpen (ModuleCat.of A Q) (homOfLE g.2) q,
          tilde_res_toOpen (ModuleCat.of A Q) (homOfLE hle2) q,
          tilde_res_toOpen (ModuleCat.of A Q) (homOfLE hle1) q]
      have h2 : FQ.val.map (homOfLE hle1).op (FQ.val.map (homOfLE hf₀V).op s) =
          FQ.val.map (homOfLE hle2).op (FQ.val.map (homOfLE g.2).op s) :=
        (ConcreteCategory.congr_hom (FQ.val.map_comp (homOfLE hf₀V).op (homOfLE hle1).op)
          s).symm.trans
          (ConcreteCategory.congr_hom (FQ.val.map_comp (homOfLE g.2).op (homOfLE hle2).op) s)
      rw [h1, hq, h2]
  · have hVbot : V = ⊥ := by
      ext x; simp only [Opens.coe_bot, Set.mem_empty_iff_false, iff_false]
      exact fun hx => hV ⟨x, hx⟩
    refine ⟨0, ?_⟩; rw [map_zero]
    exact sheafMod_section_ext FQ (fun _ : PEmpty => ⊥) (fun _ => bot_le)
      (fun x hx => False.elim (hV ⟨x, hx⟩)) 0 s fun e => PEmpty.elim e

private lemma tilde_map_add (R : CommRingCat.{0}) {M N : ModuleCat.{0} R} (u v : M ⟶ N) :
    (AlgebraicGeometry.tilde.functor R).map (u + v) =
      (AlgebraicGeometry.tilde.functor R).map u + (AlgebraicGeometry.tilde.functor R).map v :=
  Functor.map_add (F := AlgebraicGeometry.tilde.functor R)

private lemma baer_split_torsion_divisible {A : Type} [CommRing A] [IsDomain A] [IsNoetherianRing
    A]
    {I : Type} [AddCommGroup I] [Module A I] (hI : Module.Baer A I) :
    Nonempty (I ≃ₗ[A] domTorsion A I × (I ⧸ domTorsion A I)) ∧
      (∀ a : A, a ≠ 0 → ∀ q : I ⧸ domTorsion A I, a • q = 0 → q = 0) ∧
      (∀ a : A, a ≠ 0 → ∀ q : I ⧸ domTorsion A I, ∃ q' : I ⧸ domTorsion A I, a • q' = q) := by
  let T := domTorsion A I
  obtain ⟨rlin, hrlin⟩ := (domTorsion_baer hI).extension_property T.subtype
    Subtype.val_injective (LinearMap.id (R := A) (M := T))
  let Q := I ⧸ T
  let splitTo : I →ₗ[A] T × Q := rlin.prod T.mkQ
  have hbij : Function.Bijective splitTo := by
    refine ⟨fun x y h => ?_, fun ⟨t, q⟩ => ?_⟩
    · have hsub : splitTo (x - y) = 0 := by rw [map_sub, h, sub_self]
      have hmem : x - y ∈ T := (Submodule.Quotient.mk_eq_zero T).mp (congrArg Prod.snd hsub)
      have ht : rlin (T.subtype ⟨x - y, hmem⟩) = 0 := congrArg Prod.fst hsub
      have hid : rlin (T.subtype ⟨x - y, hmem⟩) = ⟨x - y, hmem⟩ :=
        LinearMap.congr_fun hrlin ⟨x - y, hmem⟩
      exact sub_eq_zero.mp (congrArg Subtype.val (hid.symm.trans ht))
    · obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective T q
      refine ⟨y + T.subtype (t - rlin y), Prod.ext ?_ ?_⟩
      · have hid : rlin (T.subtype (t - rlin y)) = t - rlin y :=
          LinearMap.congr_fun hrlin (t - rlin y)
        change rlin (y + T.subtype (t - rlin y)) = t
        rw [map_add, hid, add_sub_cancel]
      · change Submodule.Quotient.mk (y + (t - rlin y).1) = Submodule.Quotient.mk y
        rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero T).mpr (t - rlin y).2,
          add_zero]
  refine ⟨⟨LinearEquiv.ofBijective splitTo hbij⟩, fun a ha q hq => ?_, fun a ha q => ?_⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T q
    obtain ⟨b, hb, hbx⟩ := (Submodule.Quotient.mk_eq_zero T).mp hq
    exact (Submodule.Quotient.mk_eq_zero T).mpr ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩
  · obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective T q
    let g : Ideal.span ({a} : Set A) →ₗ[A] I :=
      { toFun := fun u => (Ideal.mem_span_singleton.mp u.2).choose • x
        map_add' := fun u₁ u₂ => by
          have hc : (Ideal.mem_span_singleton.mp (u₁ + u₂).2).choose =
              (Ideal.mem_span_singleton.mp u₁.2).choose +
              (Ideal.mem_span_singleton.mp u₂.2).choose :=
            mul_left_cancel₀ ha (by
              rw [mul_add, ← (Ideal.mem_span_singleton.mp (u₁ + u₂).2).choose_spec,
                ← (Ideal.mem_span_singleton.mp u₁.2).choose_spec,
                ← (Ideal.mem_span_singleton.mp u₂.2).choose_spec]; rfl)
          rw [hc, add_smul]
        map_smul' := fun r u => by
          have hc : (Ideal.mem_span_singleton.mp (r • u).2).choose =
              r * (Ideal.mem_span_singleton.mp u.2).choose :=
            mul_left_cancel₀ ha (by
              rw [← (Ideal.mem_span_singleton.mp (r • u).2).choose_spec]
              change r * u.1 = a * (r * _)
              rw [mul_left_comm, ← (Ideal.mem_span_singleton.mp u.2).choose_spec])
          change _ • x = r • (_ • x); rw [hc, mul_smul] }
    obtain ⟨h, hh⟩ := hI _ g
    refine ⟨Submodule.Quotient.mk (h 1), ?_⟩
    change Submodule.Quotient.mk (a • h 1) = Submodule.Quotient.mk x
    have hma := Ideal.mem_span_singleton_self a
    rw [← map_smul, smul_eq_mul, mul_one, hh a hma]
    have hc : (Ideal.mem_span_singleton.mp hma).choose = 1 :=
      mul_left_cancel₀ ha (by rw [← (Ideal.mem_span_singleton.mp hma).choose_spec, mul_one])
    change Submodule.Quotient.mk ((Ideal.mem_span_singleton.mp hma).choose • x) = _
    rw [hc, one_smul]

private lemma flasque_of_retract_sum {X : TopCat.{0}} {G G₁ G₂ : TopCat.Presheaf AddCommGrpCat.{0}
    X}
    (h₁ : G₁.IsFlasque) (h₂ : G₂.IsFlasque)
    (p₁ : G ⟶ G₁) (p₂ : G ⟶ G₂) (i₁ : G₁ ⟶ G) (i₂ : G₂ ⟶ G)
    (htot : ∀ V : (Opens X)ᵒᵖ, ∀ s : G.obj V, i₁.app V (p₁.app V s) + i₂.app V (p₂.app V s) = s) :
    G.IsFlasque := ⟨fun {U V} j => by
  rw [AddCommGrpCat.epi_iff_surjective]; intro s
  obtain ⟨t₁, ht₁⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (h₁.epi j) (p₁.app V s)
  obtain ⟨t₂, ht₂⟩ := (AddCommGrpCat.epi_iff_surjective _).mp (h₂.epi j) (p₂.app V s)
  refine ⟨i₁.app U t₁ + i₂.app U t₂, ((AddCommGrpCat.Hom.hom (G.map j)).map_add _ _).trans ?_⟩
  have hn1 := ConcreteCategory.congr_hom (i₁.naturality j) t₁
  have hn2 := ConcreteCategory.congr_hom (i₂.naturality j) t₂
  exact (congrArg₂ (· + ·) (hn1.symm.trans (congrArg (i₁.app V) ht₁))
    (hn2.symm.trans (congrArg (i₂.app V) ht₂))).trans (htot V s)⟩

private lemma tilde_map_add_app (R : CommRingCat.{0}) {M N : ModuleCat.{0} R} (u v : M ⟶ N)
    (V : (Opens (Spec R))ᵒᵖ)
    (s : ((AlgebraicGeometry.tilde.functor R).obj M).val.obj V) :
    ((AlgebraicGeometry.tilde.functor R).map (u + v)).val.app V s =
      ((AlgebraicGeometry.tilde.functor R).map u).val.app V s +
        ((AlgebraicGeometry.tilde.functor R).map v).val.app V s := by
  rw [tilde_map_add]; rfl

private lemma tilde_retract_sum_app (R : CommRingCat.{0}) {I M₁ M₂ : ModuleCat.{0} R}
    (p₁ : I ⟶ M₁) (p₂ : I ⟶ M₂) (i₁ : M₁ ⟶ I) (i₂ : M₂ ⟶ I)
    (htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 I)
    (V : (Opens (Spec R))ᵒᵖ)
    (s : ((AlgebraicGeometry.tilde.functor R).obj I).val.obj V) :
    ((AlgebraicGeometry.tilde.functor R).map i₁).val.app V
        (((AlgebraicGeometry.tilde.functor R).map p₁).val.app V s) +
      ((AlgebraicGeometry.tilde.functor R).map i₂).val.app V
        (((AlgebraicGeometry.tilde.functor R).map p₂).val.app V s) = s := by
  let Ft := AlgebraicGeometry.tilde.functor R
  have h := tilde_map_add_app R (p₁ ≫ i₁) (p₂ ≫ i₂) V s
  rw [htot, Ft.map_id, Ft.map_comp, Ft.map_comp] at h
  exact h.symm

private lemma isFlasque_tilde_prod_equiv (R : CommRingCat.{0}) {I : ModuleCat.{0} R}
    {T Q : Type} [AddCommGroup T] [Module R T] [AddCommGroup Q] [Module R Q]
    (eI : I ≃ₗ[R] T × Q)
    (hFT : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (R := R) (ModuleCat.of R T))).obj)
    (hFQ : TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (R := R) (ModuleCat.of R Q))).obj) :
    TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (R := R) I)).obj := by
  let F := AlgebraicGeometry.tilde.functor R ⋙ SheafOfModules.toSheaf (Spec R).ringCatSheaf
  let p₁ : I ⟶ ModuleCat.of R T := ModuleCat.ofHom ((LinearMap.fst R T Q).comp eI.toLinearMap)
  let p₂ : I ⟶ ModuleCat.of R Q := ModuleCat.ofHom ((LinearMap.snd R T Q).comp eI.toLinearMap)
  let i₁ : ModuleCat.of R T ⟶ I := ModuleCat.ofHom (eI.symm.toLinearMap.comp (LinearMap.inl R T Q))
  let i₂ : ModuleCat.of R Q ⟶ I := ModuleCat.ofHom (eI.symm.toLinearMap.comp (LinearMap.inr R T Q))
  have htot : p₁ ≫ i₁ + p₂ ≫ i₂ = 𝟙 I := by
    ext x
    change eI.symm ((eI x).1, 0) + eI.symm (0, (eI x).2) = x
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add, Prod.mk.eta, eI.symm_apply_apply]
  exact flasque_of_retract_sum hFT hFQ (F.map p₁).hom (F.map p₂).hom (F.map i₁).hom (F.map i₂).hom
    (tilde_retract_sum_app R p₁ p₂ i₁ i₂ htot)

private lemma baer_of_injective (R : CommRingCat.{0}) (I : ModuleCat.{0} R) [Injective I] :
    Module.Baer R I := fun J g => by
  let ιJ : ModuleCat.of R J ⟶ ModuleCat.of R R := ModuleCat.ofHom J.subtype
  have _ : Mono ιJ := (ModuleCat.mono_iff_injective ιJ).mpr Subtype.val_injective
  exact ⟨(Injective.factorThru (ModuleCat.ofHom g) ιJ).hom, fun x hx =>
    ConcreteCategory.congr_hom (Injective.comp_factorThru (ModuleCat.ofHom g) ιJ) ⟨x, hx⟩⟩

/-- Every injective `R`-module `I` over a `IsDimLeOneNoethDomain R` defines a flasque sheaf
`tilde I` on `Spec R`. -/
private theorem isFlasque_tilde_of_injective (R : CommRingCat.{0}) (hA : IsDimLeOneNoethDomain R)
    (I : ModuleCat.{0} R) [Injective I] :
    TopCat.Presheaf.IsFlasque
      ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj
        (AlgebraicGeometry.tilde (R := R) I)).obj := by
  have _ := hA.1; have _ := hA.2.1
  obtain ⟨⟨eI⟩, htf, hdiv⟩ := baer_split_torsion_divisible (baer_of_injective R I)
  exact isFlasque_tilde_prod_equiv R eI
    (isFlasque_tilde_torsion (A := R) hA (domTorsion R I)
      (fun t => let ⟨a, ha, hax⟩ := t.2; ⟨a, ha, Subtype.ext hax⟩))
    (isFlasque_tilde_divisible (A := R) (I ⧸ domTorsion R I) htf hdiv)

/-- Exactness of `AlgebraicGeometry.tilde.functor` on short exact sequences of `A`-modules, and
Serre
affine cohomology vanishing `Subsingleton (Sheaf.H.{0} (toSheaf G) q)` for every `q ≥ 1` and
every quasi-coherent `G : (Spec A).Modules` on a `IsDimLeOneNoethDomain A`! -/
private lemma tilde_map_zero (R : CommRingCat.{0}) (M N : ModuleCat.{0} R) :
    (AlgebraicGeometry.tilde.functor R).map (0 : M ⟶ N) = 0 :=
  Functor.map_zero (AlgebraicGeometry.tilde.functor R) M N

private lemma preservesZeroTildeComp (R : CommRingCat.{0}) :
    Functor.PreservesZeroMorphisms
      (AlgebraicGeometry.tilde.functor R ⋙
        SheafOfModules.toSheaf (Spec R).ringCatSheaf) where
  map_zero M N := by
    apply Sheaf.hom_ext; ext U : 2; apply AddCommGrpCat.ext; intro x
    change ((AlgebraicGeometry.tilde.functor R).map (0 : M ⟶ N)).val.app U x = 0
    rw [tilde_map_zero]; rfl

private lemma loc_shortExact {A M₁ M₂ M₃ L₁ L₂ L₃ : Type} [CommRing A]
    [AddCommGroup M₁] [AddCommGroup M₂] [AddCommGroup M₃]
    [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup L₃]
    [Module A M₁] [Module A M₂] [Module A M₃] [Module A L₁] [Module A L₂] [Module A L₃]
    (p : Submonoid A) (f : M₁ →ₗ[A] M₂) (g : M₂ →ₗ[A] M₃)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    (hex : ∀ m₂, g m₂ = 0 → ∃ m₁, f m₁ = m₂)
    (t₁ : M₁ →ₗ[A] L₁) (t₂ : M₂ →ₗ[A] L₂) (t₃ : M₃ →ₗ[A] L₃)
    [IsLocalizedModule p t₁] [IsLocalizedModule p t₂] [IsLocalizedModule p t₃]
    (φ : L₁ →ₗ[A] L₂) (ψ : L₂ →ₗ[A] L₃)
    (hφ : ∀ m, φ (t₁ m) = t₂ (f m)) (hψ : ∀ m, ψ (t₂ m) = t₃ (g m)) :
    Function.Injective φ ∧ Function.Surjective ψ ∧ ∀ z₂, ψ z₂ = 0 → ∃ z₁, φ z₁ = z₂ := by
  refine ⟨fun z₁ z₂ hz => ?_, fun z₃ => ?_, fun z₂ hz₂ => ?_⟩
  · have hsub : φ (z₁ - z₂) = 0 := by rw [map_sub, hz, sub_self]
    obtain ⟨⟨m, s⟩, hms⟩ := IsLocalizedModule.surj p t₁ (z₁ - z₂)
    have hm0 : t₂ (f m) = 0 := by
      rw [← hφ, ← hms]; change φ (s.1 • (z₁ - z₂)) = 0; rw [map_smul, hsub, smul_zero]
    obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff p t₂).mp hm0
    have hum : u • m = 0 := hf (by rw [map_zero]; change f (u.1 • m) = 0; rwa [map_smul])
    have hsz : s.1 • (z₁ - z₂) = 0 :=
      hms.trans ((IsLocalizedModule.eq_zero_iff p t₁).mpr ⟨u, hum⟩)
    exact sub_eq_zero.mp ((end_bij_of_isUnit (IsLocalizedModule.map_units t₁ s)).1
      (hsz.trans (smul_zero s.1).symm))
  · obtain ⟨⟨m₃, s⟩, hms⟩ := IsLocalizedModule.surj p t₃ z₃
    obtain ⟨m₂, rfl⟩ := hg m₃
    obtain ⟨z₂, hz₂⟩ := (end_bij_of_isUnit (IsLocalizedModule.map_units t₂ s)).2 (t₂ m₂)
    refine ⟨z₂, (end_bij_of_isUnit (IsLocalizedModule.map_units t₃ s)).1 ?_⟩
    change s.1 • ψ z₂ = s.1 • z₃
    rw [← map_smul, show s.1 • z₂ = t₂ m₂ from hz₂, hψ]; exact hms.symm
  · obtain ⟨⟨m₂, s⟩, hms⟩ := IsLocalizedModule.surj p t₂ z₂
    have hm0 : t₃ (g m₂) = 0 := by
      rw [← hψ, ← hms]; change ψ (s.1 • z₂) = 0; rw [map_smul, hz₂, smul_zero]
    obtain ⟨u, hu⟩ := (IsLocalizedModule.eq_zero_iff p t₃).mp hm0
    obtain ⟨m₁, hm₁⟩ := hex (u.1 • m₂) (by rw [map_smul]; exact hu)
    obtain ⟨z₁, hz₁⟩ := (end_bij_of_isUnit (IsLocalizedModule.map_units t₁ (u * s))).2 (t₁ m₁)
    refine ⟨z₁, (end_bij_of_isUnit (IsLocalizedModule.map_units t₂ (u * s))).1 ?_⟩
    change (u * s).1 • φ z₁ = (u * s).1 • z₂
    rw [← map_smul, show (u * s).1 • z₁ = t₁ m₁ from hz₁, hφ, hm₁, Submonoid.coe_mul, mul_smul,
      show s.1 • z₂ = t₂ m₂ from hms, map_smul]

private lemma tilde_bo_shortExact (R : CommRingCat.{0})
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) (a : R) :
    Function.Injective
      ((AlgebraicGeometry.tilde.map (R := R) S.f).val.app (op (PrimeSpectrum.basicOpen a))) ∧
    Function.Surjective
      ((AlgebraicGeometry.tilde.map (R := R) S.g).val.app (op (PrimeSpectrum.basicOpen a))) ∧
    ∀ z₂, (AlgebraicGeometry.tilde.map (R := R) S.g).val.app (op (PrimeSpectrum.basicOpen a)) z₂ =
      0 → ∃ z₁,
        (AlgebraicGeometry.tilde.map (R := R) S.f).val.app (op (PrimeSpectrum.basicOpen a)) z₁ =
          z₂ := by
  let bo := PrimeSpectrum.basicOpen a
  let ms := AlgebraicGeometry.modulesSpecToSheaf (R := R)
  have _ := tilde_isLocAway R S.X₁ a
  have _ := tilde_isLocAway R S.X₂ a
  have _ := tilde_isLocAway R S.X₃ a
  exact loc_shortExact (Submonoid.powers a) S.f.hom S.g.hom
    ((ModuleCat.mono_iff_injective S.f).mp hS.mono_f)
    ((ModuleCat.epi_iff_surjective S.g).mp hS.epi_g)
    ((ShortComplex.moduleCat_exact_iff S).mp hS.exact)
    (AlgebraicGeometry.tilde.toOpen (R := R) S.X₁ bo).hom
    (AlgebraicGeometry.tilde.toOpen (R := R) S.X₂ bo).hom
    (AlgebraicGeometry.tilde.toOpen (R := R) S.X₃ bo).hom
    (((ms.map (AlgebraicGeometry.tilde.map (R := R) S.f)).1.app (op bo)).hom)
    (((ms.map (AlgebraicGeometry.tilde.map (R := R) S.g)).1.app (op bo)).hom)
    (fun m => ConcreteCategory.congr_hom (AlgebraicGeometry.tilde.toOpen_map_app S.f bo) m)
    (fun m => ConcreteCategory.congr_hom (AlgebraicGeometry.tilde.toOpen_map_app S.g bo) m)

private lemma tilde_map_shortExact (R : CommRingCat.{0})
    {S : ShortComplex (ModuleCat.{0} R)} (hS : S.ShortExact) :
    let _ := preservesZeroTildeComp R
    (S.map (AlgebraicGeometry.tilde.functor R ⋙
      SheafOfModules.toSheaf (Spec R).ringCatSheaf)).ShortExact := by
  let _ := preservesZeroTildeComp R
  let X := Spec R
  let F := AlgebraicGeometry.tilde.functor R ⋙ SheafOfModules.toSheaf X.ringCatSheaf
  have hbasis : ∀ (U : X.Opens) (x : X), x ∈ U →
      ∃ a : R, x ∈ PrimeSpectrum.basicOpen a ∧ PrimeSpectrum.basicOpen a ≤ U := fun U x hx => by
    obtain ⟨W, ⟨a, rfl⟩, hxa, haU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open hx U.2
    exact ⟨a, hxa, haU⟩
  have hmono : Mono (S.map F).f := by
    refine Sheaf.mono_of_injective (S.map F).f fun Uop z₁ z₂ hz => ?_
    let U : X.Opens := unop Uop
    refine sheafMod_section_ext (AlgebraicGeometry.tilde (R := R) S.X₁)
      (fun a : {a : R // PrimeSpectrum.basicOpen a ≤ U} => PrimeSpectrum.basicOpen a.1)
      (fun a => a.2)
      (fun x hx => let ⟨a, hxa, haU⟩ := hbasis U x hx; ⟨⟨a, haU⟩, hxa⟩) z₁ z₂ fun a => ?_
    refine (tilde_bo_shortExact R hS a.1).1 ?_
    have hn1 := ConcreteCategory.congr_hom ((S.map F).f.hom.naturality (homOfLE a.2).op) z₁
    have hn2 := ConcreteCategory.congr_hom ((S.map F).f.hom.naturality (homOfLE a.2).op) z₂
    exact hn1.trans ((congrArg ((S.map F).X₂.obj.map (homOfLE a.2).op) hz).trans hn2.symm)
  have hepi : Epi (S.map F).g := ⟨fun {Z} u₁ u₂ hu => by
    ext Uop z₃
    let U : X.Opens := unop Uop
    refine abSheaf_section_ext Z (fun a : {a : R // PrimeSpectrum.basicOpen a ≤ U} =>
        PrimeSpectrum.basicOpen a.1) (fun a => a.2)
      (fun x hx => let ⟨a, hxa, haU⟩ := hbasis U x hx; ⟨⟨a, haU⟩, hxa⟩)
      (u₁.hom.app Uop z₃) (u₂.hom.app Uop z₃) fun a => ?_
    obtain ⟨z₂, hz₂⟩ := (tilde_bo_shortExact R hS a.1).2.1
      ((S.map F).X₃.obj.map (homOfLE a.2).op z₃)
    have n1 := ConcreteCategory.congr_hom (u₁.hom.naturality (homOfLE a.2).op) z₃
    have n2 := ConcreteCategory.congr_hom (u₂.hom.naturality (homOfLE a.2).op) z₃
    exact n1.symm.trans <| (congrArg (u₁.hom.app _) hz₂.symm).trans <|
      (ConcreteCategory.congr_hom
        (congrArg (fun τ : (S.map F).X₂ ⟶ Z => τ.hom.app (op (PrimeSpectrum.basicOpen a.1))) hu)
        z₂).trans <|
      (congrArg (u₂.hom.app _) hz₂).trans n2⟩
  refine { mono_f := hmono, epi_g := hepi, exact := ?_ }
  let toT : Sheaf (Opens.grothendieckTopology X.toTopCat) AddCommGrpCat.{0} ⥤
      TopCat.Sheaf AddCommGrpCat.{0} X.toTopCat :=
    (topSheafEquiv X.toTopCat).functor
  suffices hT : ((S.map F).map toT).Exact by
    exact hT.map (topSheafEquiv X.toTopCat).inverse
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro x; rw [ShortComplex.ab_exact_iff]; intro s₂ hs₂
  obtain ⟨U, hxU, z₂, rfl⟩ := TopCat.Presheaf.exists_germ_eq (S.map F).X₂.obj s₂
  have hgerm : TopCat.Presheaf.germ (S.map F).X₃.obj U x hxU ((S.map F).g.hom.app (op U) z₂) = 0 :=
    (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hxU (S.map F).g.hom z₂).symm.trans hs₂
  have hgerm' : TopCat.Presheaf.germ (S.map F).X₃.obj U x hxU ((S.map F).g.hom.app (op U) z₂) =
      TopCat.Presheaf.germ (S.map F).X₃.obj U x hxU 0 :=
    hgerm.trans (map_zero (ConcreteCategory.hom (TopCat.Presheaf.germ (S.map F).X₃.obj U x
      hxU))).symm
  obtain ⟨W, hxW, iWU, _, hW0⟩ :=
    TopCat.Presheaf.germ_eq (S.map F).X₃.obj x hxU hxU _ 0 hgerm'
  rw [map_zero (ConcreteCategory.hom ((S.map F).X₃.obj.map _))] at hW0
  obtain ⟨a, hxa, haW⟩ := hbasis W x hxW
  have ha0 : (S.map F).g.hom.app (op (PrimeSpectrum.basicOpen a))
      ((S.map F).X₂.obj.map (homOfLE (haW.trans (leOfHom iWU))).op z₂) = 0 := by
    let Va : X.Opens := PrimeSpectrum.basicOpen a
    have haW' : Va ≤ W := haW
    have hn := ConcreteCategory.congr_hom
      ((S.map F).g.hom.naturality (homOfLE (haW'.trans (leOfHom iWU))).op) z₂
    have hmap := ConcreteCategory.congr_hom
      ((S.map F).X₃.obj.map_comp iWU.op (homOfLE haW').op)
      (((S.map F).g.hom.app (op U)) z₂)
    have hcomp : ((S.map F).X₃.obj.map (homOfLE (haW'.trans (leOfHom iWU))).op)
        (((S.map F).g.hom.app (op U)) z₂) = 0 :=
      hmap.trans ((congrArg ((S.map F).X₃.obj.map (homOfLE haW').op) hW0).trans
        (map_zero (ConcreteCategory.hom ((S.map F).X₃.obj.map (homOfLE haW').op))))
    exact hn.trans hcomp
  obtain ⟨z₁, hz₁⟩ := (tilde_bo_shortExact R hS a).2.2 _ ha0
  refine ⟨TopCat.Presheaf.germ (S.map F).X₁.obj (PrimeSpectrum.basicOpen a) x hxa z₁, ?_⟩
  exact (TopCat.Presheaf.stalkFunctor_map_germ_apply (PrimeSpectrum.basicOpen a) x hxa
    (S.map F).f.hom z₁).trans ((congrArg _ hz₁).trans
      (TopCat.Presheaf.germ_res_apply (S.map F).X₂.obj
        (homOfLE (haW.trans (leOfHom iWU))) x hxa z₂))

/-- Serre affine cohomology vanishing on any `IsDimLeOneNoethDomain A`: for every `n : ℕ` and
every `M : ModuleCat.{0} A`, `H^{n+1}(Spec A, tilde M) = 0`, and hence for every quasi-coherent
`G : (Spec A).Modules`, `H^{n+1}(Spec A, G) = 0`! -/
private theorem subsingleton_H_tilde (R : CommRingCat.{0}) (hA : IsDimLeOneNoethDomain R) (n : ℕ) :
    ∀ M : ModuleCat.{0} R,
      Subsingleton (Sheaf.H.{0}
        ((SheafOfModules.toSheaf (Spec R).ringCatSheaf).obj
          (AlgebraicGeometry.tilde (R := R) M)) (n + 1)) := by
  let F := AlgebraicGeometry.tilde.functor R ⋙ SheafOfModules.toSheaf (Spec R).ringCatSheaf
  let _ := preservesZeroTildeComp R
  induction n with
  | zero =>
    intro M
    let I := Injective.under M
    let j : M ⟶ I := Injective.ι M
    let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    have hSF : (S.map F).ShortExact := tilde_map_shortExact R hS
    have hsurj : Function.Surjective ((S.map F).g.hom.app (op ⊤)) := by
      intro y
      have _ := AlgebraicGeometry.tilde.isIso_toOpen_top (R := R) (M := S.X₃)
      obtain ⟨q, hqy⟩ := (ConcreteCategory.bijective_of_isIso
        (AlgebraicGeometry.tilde.toOpen (R := R) S.X₃ ⊤)).2 y
      obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective S.g).mp hS.epi_g q
      refine ⟨AlgebraicGeometry.tilde.toOpen (R := R) I ⊤ z, ?_⟩
      have hmap := ConcreteCategory.congr_hom
        (AlgebraicGeometry.tilde.toOpen_map_app (R := R) S.g ⊤) z
      exact hmap.trans hqy
    exact subsingleton_H_one_of_shortExact hSF
      (subsingleton_H_of_isFlasque _ 0 (F.obj I) (isFlasque_tilde_of_injective R hA I)) hsurj
  | succ m ih =>
    intro M
    let I := Injective.under M
    let j : M ⟶ I := Injective.ι M
    let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    have hSF : (S.map F).ShortExact := tilde_map_shortExact R hS
    exact subsingleton_H_succ_succ_of_shortExact hSF m
      (subsingleton_H_of_isFlasque _ (m + 1) (F.obj I)
        (isFlasque_tilde_of_injective R hA I))
      (ih S.X₃)

private theorem subsingleton_H_spec_qc {A : Type} [CommRing A] (hA : IsDimLeOneNoethDomain A)
    (G : (Spec (CommRingCat.of A)).Modules) [SheafOfModules.IsQuasicoherent G]
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{0}
      ((SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).obj G) q) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have _ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := CommRingCat.of A) G
  let e := asIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of A) G)
  let eAb := (SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).mapIso e
  have hT := subsingleton_H_tilde (CommRingCat.of A) hA n
    (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).obj G).presheaf.obj (op ⊤))
  refine Subsingleton.intro fun x y => ?_
  have hinj : Function.Injective (Sheaf.H.map eAb.inv (n + 1)) := fun a b h => by
    have h1 := congrArg (Sheaf.H.map eAb.hom (n + 1)) h
    rw [← Sheaf.H.map_comp_apply, ← Sheaf.H.map_comp_apply, eAb.inv_hom_id,
      Sheaf.H.map_id_apply, Sheaf.H.map_id_apply] at h1
    exact h1
  exact hinj (hT.elim _ _)

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace OMA.S_mo_426104

/-! ### Part 1: `Polynomial K`, `L0`, and `A0 = K[w^2, w^3]` are 1-dim Noetherian domains -/

private lemma isDimLeOneNoethDomain_poly : IsDimLeOneNoethDomain (Polynomial K) :=
  ⟨Polynomial.isNoetherianRing, inferInstance,
    fun _ hP hne => @IsPrime.to_maximal_ideal _ _ _ _ _ hP hne⟩

private lemma isDimLeOneNoethDomain_L0 : IsDimLeOneNoethDomain L0 := by
  let _ : Algebra (Polynomial K) L0 := emb2.toAlgebra
  have _ : IsLocalization.Away (Polynomial.X : Polynomial K) L0 := isLocalization_emb2_X
  have _ : IsNoetherianRing (Polynomial K) := Polynomial.isNoetherianRing
  refine ⟨IsLocalization.isNoetherianRing (Submonoid.powers (Polynomial.X : Polynomial K)) L0
      Polynomial.isNoetherianRing, inferInstance, fun P hP hne => ?_⟩
  let Q : Ideal (Polynomial K) := P.comap (algebraMap (Polynomial K) L0)
  have hQprime : Q.IsPrime := hP.comap _
  have hQne : Q ≠ ⊥ := fun hQ => hne <| eq_bot_iff.mpr fun z hz => by
    obtain ⟨⟨q, s⟩, hqs⟩ :=
      IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) z
    have hqQ : q ∈ Q := by
      change algebraMap (Polynomial K) L0 q ∈ P; rw [← hqs]; exact P.mul_mem_right _ hz
    have hq0 : q = 0 := Ideal.mem_bot.mp (hQ ▸ hqQ)
    have hzs : z * algebraMap (Polynomial K) L0 s.1 = 0 := by rw [hqs, hq0, map_zero]
    exact Ideal.mem_bot.mpr
      ((IsLocalization.map_units L0 s).mul_left_inj.mp (hzs.trans (zero_mul _).symm))
  have hQmax : Q.IsMaximal := @IsPrime.to_maximal_ideal _ _ _ _ _ hQprime hQne
  refine Ideal.isMaximal_def.mpr ⟨hP.ne_top, fun J hPJ =>
    Ideal.eq_top_of_isUnit_mem J ?_ isUnit_one⟩
  obtain ⟨y, hyJ, hyP⟩ := SetLike.exists_of_lt hPJ
  obtain ⟨⟨q, s⟩, hqs⟩ :=
    IsLocalization.surj (Submonoid.powers (Polynomial.X : Polynomial K)) y
  have hqQ : q ∉ Q := fun hq => hyP <| by
    obtain ⟨u, hu⟩ := (IsLocalization.map_units L0 s).exists_right_inv
    rw [show y = algebraMap (Polynomial K) L0 q * u by rw [← hqs, mul_assoc, hu, mul_one]]
    exact P.mul_mem_right u hq
  have htop : Q ⊔ Ideal.span {q} = ⊤ := by
    by_contra hnt
    exact hqQ ((hQmax.eq_of_le hnt le_sup_left).symm ▸
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self q))
  obtain ⟨a, haQ, b, hb, hab⟩ := Submodule.mem_sup.mp (htop.symm ▸ Submodule.mem_top)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have h1 := congrArg (algebraMap (Polynomial K) L0) hab
  rw [map_add, map_mul, map_one] at h1
  rw [← h1]
  exact add_mem (hPJ.le haQ) (J.mul_mem_right _ (hqs ▸ J.mul_mem_right _ hyJ))

private lemma A0_even_odd_decomp (x : A0) :
    let ι2 : Polynomial K →+* A0 := (Polynomial.aeval (R := K) w2A0).toRingHom
    ∃ q₀ q₁ : Polynomial K, x = ι2 q₀ + w3A0 * ι2 q₁ := by
  intro ι2
  let q₀ : Polynomial K :=
    ∑ m ∈ (lcf x.1).support.filter (fun m => m % 2 = 0),
      Polynomial.C ((lcf x.1) m) * Polynomial.X ^ (m / 2).toNat
  let q₁ : Polynomial K :=
    ∑ m ∈ (lcf x.1).support.filter (fun m => ¬ m % 2 = 0),
      Polynomial.C ((lcf x.1) m) * Polynomial.X ^ ((m - 3) / 2).toNat
  have hterm : ∀ (c : K) (k : ℕ),
      (ι2 (Polynomial.C c * Polynomial.X ^ k) : L0) =
        LaurentPolynomial.C c * LaurentPolynomial.T (2 * (k : ℤ)) := fun c k => by
    have h1 : ι2 (Polynomial.C c * Polynomial.X ^ k) = algebraMap K A0 c * w2A0 ^ k := by
      simp [ι2]
    rw [h1, MulMemClass.coe_mul, SubmonoidClass.coe_pow]
    change LaurentPolynomial.C c * (LaurentPolynomial.T 2 : L0) ^ k = _
    rw [T_pow_eq, mul_comm (k : ℤ) 2]
  refine ⟨q₀, q₁, Subtype.ext ?_⟩
  change x.1 = (ι2 q₀ : L0) + LaurentPolynomial.T 3 * (ι2 q₁ : L0)
  dsimp only [q₀, q₁]
  simp only [map_sum, AddSubmonoidClass.coe_finsetSum, hterm, Finset.mul_sum]
  have hodd : ∀ m ∈ (lcf x.1).support.filter (fun m => ¬ m % 2 = 0),
      LaurentPolynomial.T 3 *
        (LaurentPolynomial.C ((lcf x.1) m) *
          LaurentPolynomial.T (2 * (((m - 3) / 2).toNat : ℤ))) =
        LaurentPolynomial.C ((lcf x.1) m) * LaurentPolynomial.T m := fun m hm => by
    obtain ⟨hms, _⟩ := Finset.mem_filter.mp hm
    have hx := x.2 m (Finsupp.mem_support_iff.mp hms)
    rw [mul_left_comm, ← LaurentPolynomial.T_add]
    exact congrArg (fun k => _ * LaurentPolynomial.T k) (by omega)
  have heven : ∀ m ∈ (lcf x.1).support.filter (fun m => m % 2 = 0),
      LaurentPolynomial.C ((lcf x.1) m) * LaurentPolynomial.T (2 * ((m / 2).toNat : ℤ)) =
        LaurentPolynomial.C ((lcf x.1) m) * LaurentPolynomial.T m := fun m hm => by
    obtain ⟨hms, _⟩ := Finset.mem_filter.mp hm
    have hx := x.2 m (Finsupp.mem_support_iff.mp hms)
    exact congrArg (fun k => _ * LaurentPolynomial.T k) (by omega)
  rw [Finset.sum_congr rfl heven, Finset.sum_congr rfl hodd,
    Finset.sum_filter_add_sum_filter_not]
  exact L0_as_sum x.1

private lemma isDimLeOneNoethDomain_A0 : IsDimLeOneNoethDomain A0 := by
  let ι2 : Polynomial K →+* A0 := (Polynomial.aeval (R := K) w2A0).toRingHom
  let _ : Algebra (Polynomial K) A0 := ι2.toAlgebra
  have _ : IsNoetherianRing (Polynomial K) := Polynomial.isNoetherianRing
  have hw3sq : w3A0 ^ 2 = ι2 (Polynomial.X ^ 3) := Subtype.ext <| by
    have h1 : ι2 (Polynomial.X ^ 3) = w2A0 ^ 3 := by simp [ι2]
    rw [h1, SubmonoidClass.coe_pow, SubmonoidClass.coe_pow]
    change (LaurentPolynomial.T 3 : L0) ^ 2 = (LaurentPolynomial.T 2 : L0) ^ 3
    rw [T_pow_eq, T_pow_eq]; rfl
  have hfg : (⊤ : Submodule (Polynomial K) A0) = Submodule.span (Polynomial K) {1, w3A0} := by
    refine le_antisymm (fun x _ => ?_) le_top
    obtain ⟨q₀, q₁, rfl⟩ := A0_even_odd_decomp x
    have h1 : ι2 q₀ = q₀ • (1 : A0) := (mul_one (ι2 q₀)).symm
    have h2 : w3A0 * ι2 q₁ = q₁ • w3A0 := mul_comm w3A0 (ι2 q₁)
    rw [h1, h2]
    exact add_mem (Submodule.smul_mem _ q₀ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ q₁ (Submodule.subset_span (by simp)))
  have hModNoeth : IsNoetherian (Polynomial K) A0 := by
    classical
    have htopN : IsNoetherian (Polynomial K) (⊤ : Submodule (Polynomial K) A0) :=
      isNoetherian_of_fg_of_noetherian (⊤ : Submodule (Polynomial K) A0)
        ⟨({1, w3A0} : Finset A0), by simpa using hfg.symm⟩
    refine ⟨fun N : Submodule (Polynomial K) A0 => ?_⟩
    obtain ⟨s, hs⟩ := htopN.noetherian (N.comap (Submodule.subtype ⊤))
    let fval : (⊤ : Submodule (Polynomial K) A0) → A0 := Subtype.val
    refine ⟨s.image fval, le_antisymm
      (Submodule.span_le.mpr fun z hz => ?_) (fun z hz => ?_)⟩
    · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hz
      have hmy : y ∈ N.comap (Submodule.subtype ⊤) := hs ▸ Submodule.subset_span hy
      exact hmy
    · have hmz : (⟨z, trivial⟩ : (⊤ : Submodule (Polynomial K) A0)) ∈
          Submodule.span (Polynomial K) (s : Set (⊤ : Submodule (Polynomial K) A0)) :=
        hs.symm ▸ hz
      exact Submodule.span_induction
        (p := fun (y : (⊤ : Submodule (Polynomial K) A0)) _ =>
          fval y ∈ Submodule.span (Polynomial K) (s.image fval : Set A0))
        (fun y hy => Submodule.subset_span
          (Finset.mem_coe.mpr (Finset.mem_image_of_mem fval hy)))
        (Submodule.zero_mem _) (fun _ _ _ _ => Submodule.add_mem _)
        (fun q _ _ => Submodule.smul_mem _ q) hmz
  have hNoeth : IsNoetherianRing A0 :=
    isNoetherianRing_iff.mpr ⟨fun I : Ideal A0 => by
      let Isub : Submodule (Polynomial K) A0 :=
        { carrier := I.carrier, add_mem' := I.add_mem', zero_mem' := I.zero_mem',
          smul_mem' := fun q _ hx => I.mul_mem_left (ι2 q) hx }
      obtain ⟨s, hs⟩ := hModNoeth.noetherian Isub
      refine ⟨s, le_antisymm (Submodule.span_le.mpr fun z hz => ?_) fun z hz => ?_⟩
      · have hmem : z ∈ Isub := hs ▸ Submodule.subset_span (Finset.mem_coe.mpr hz); exact hmem
      · have hzI : z ∈ Submodule.span (Polynomial K) (s : Set A0) := hs.symm ▸ hz
        exact Submodule.span_induction (p := fun z _ => z ∈ Ideal.span (s : Set A0))
          (fun y hy => Ideal.subset_span hy) (Submodule.zero_mem _)
          (fun _ _ _ _ h₁ h₂ => Submodule.add_mem _ h₁ h₂)
          (fun q _ _ hy => Ideal.mul_mem_left _ (ι2 q) hy) hzI⟩
  have _ : Algebra.IsIntegral (Polynomial K) A0 :=
    ⟨fun x => by
      obtain ⟨q₀, q₁, rfl⟩ := A0_even_odd_decomp x
      have h3 : IsIntegral (Polynomial K) w3A0 :=
        ⟨Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 3),
          Polynomial.monic_X_pow_sub_C _ (by omega), by
            simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
            exact sub_eq_zero.mpr hw3sq⟩
      exact isIntegral_algebraMap.add (h3.mul isIntegral_algebraMap)⟩
  refine ⟨hNoeth, inferInstance, fun P hP hne => ?_⟩
  let Q : Ideal (Polynomial K) := P.comap (algebraMap (Polynomial K) A0)
  have hQprime : Q.IsPrime := hP.comap _
  have hQne : Q ≠ ⊥ := fun hQ => hne <| eq_bot_iff.mpr fun x hx => by
    obtain ⟨q₀, q₁, rfl⟩ := A0_even_odd_decomp x
    have hnorm : (ι2 q₀ + w3A0 * ι2 q₁) * (ι2 q₀ - w3A0 * ι2 q₁) =
        ι2 (q₀ ^ 2 - Polynomial.X ^ 3 * q₁ ^ 2) := by
      have hsub : ι2 (q₀ ^ 2 - Polynomial.X ^ 3 * q₁ ^ 2) =
          ι2 q₀ ^ 2 - w3A0 ^ 2 * ι2 q₁ ^ 2 := by
        rw [map_sub, map_mul, ← hw3sq, map_pow, map_pow]
      rw [hsub]; ring
    have hmem : q₀ ^ 2 - Polynomial.X ^ 3 * q₁ ^ 2 ∈ Q := by
      change ι2 _ ∈ P; rw [← hnorm]; exact P.mul_mem_right _ hx
    have h0 : (ι2 q₀ + w3A0 * ι2 q₁) * (ι2 q₀ - w3A0 * ι2 q₁) = 0 := by
      have hm0 : q₀ ^ 2 - Polynomial.X ^ 3 * q₁ ^ 2 = 0 := Ideal.mem_bot.mp (hQ ▸ hmem)
      rw [hnorm, hm0, map_zero]
    rcases mul_eq_zero.mp h0 with hpos | _
    · exact Ideal.mem_bot.mpr hpos
    · have hq0 : q₀ = 0 ∧ q₁ = 0 := by
        have hrel : q₀ ^ 2 = Polynomial.X ^ 3 * q₁ ^ 2 :=
          sub_eq_zero.mp (Ideal.mem_bot.mp (hQ ▸ hmem))
        by_cases h1 : q₁ = 0
        · refine ⟨(pow_eq_zero_iff (n := 2) (by omega)).mp
            (by rw [hrel, h1, zero_pow (by omega), mul_zero]), h1⟩
        · have h0ne : q₀ ≠ 0 := fun h => by
            rw [h, zero_pow (by omega)] at hrel
            exact mul_ne_zero (pow_ne_zero 3 Polynomial.X_ne_zero) (pow_ne_zero 2 h1) hrel.symm
          have hd := congrArg Polynomial.natDegree hrel
          rw [Polynomial.natDegree_pow, Polynomial.natDegree_mul
              (pow_ne_zero 3 Polynomial.X_ne_zero) (pow_ne_zero 2 h1),
            Polynomial.natDegree_X_pow, Polynomial.natDegree_pow] at hd
          omega
      have hzero : ι2 q₀ + w3A0 * ι2 q₁ = 0 := by
        rw [hq0.1, hq0.2, map_zero, mul_zero, add_zero]
      exact Ideal.mem_bot.mpr hzero
  have hQmax : Q.IsMaximal := @IsPrime.to_maximal_ideal _ _ _ _ _ hQprime hQne
  exact Ideal.isMaximal_of_isIntegral_of_isMaximal_comap (R := Polynomial K) P hQmax

/-! ### Part 2: Transport of `Sheaf.H` and `Sheaf.H'` to affine open subschemes -/

/-- Exact restriction of abelian sheaves from `Y` to an open subspace `U : Opens Y`. -/
private def abOpenRes {Y : TopCat.{0}} (U : Opens Y) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} ⥤
      Sheaf (Opens.grothendieckTopology (TopCat.of U)) AddCommGrpCat.{0} where
  obj G :=
    { obj := U.isOpenEmbedding.functor.op ⋙ G.obj
      property := TopCat.Presheaf.isSheaf_of_isOpenEmbedding U.isOpenEmbedding G.property }
  map α := ⟨Functor.whiskerLeft U.isOpenEmbedding.functor.op α.hom⟩

private lemma abOpenRes_preservesZero {Y : TopCat.{0}} (U : Opens Y) :
    (abOpenRes U).PreservesZeroMorphisms where
  map_zero _ _ := by ext : 2; rfl

private lemma isFlasque_abOpenRes {Y : TopCat.{0}} (U : Opens Y)
    (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})
    (hG : TopCat.Presheaf.IsFlasque G.obj) :
    TopCat.Presheaf.IsFlasque ((abOpenRes U).obj G).obj where
  epi {_ _} i := hG.epi (U.isOpenEmbedding.functor.map i.unop).op

private lemma abOpenRes_shortExact {Y : TopCat.{0}} (U : Opens Y)
    {S : ShortComplex (Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0})}
    (hS : S.ShortExact) :
    letI := abOpenRes_preservesZero U
    (S.map (abOpenRes U)).ShortExact := by
  let _ := abOpenRes_preservesZero U
  have _ := hS.mono_f
  have _ := hS.epi_g
  have hmono : Mono (S.map (abOpenRes U)).f :=
    Sheaf.mono_of_injective _ fun V =>
      (AddCommGrpCat.mono_iff_injective (S.f.hom.app _)).mp
        (inferInstanceAs (Mono (S.f.hom.app (op (U.isOpenEmbedding.functor.obj (unop V))))))
  have _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology Y) S.g.hom :=
    (Sheaf.isLocallySurjective_iff_epi' (φ := S.g)).mpr hS.epi_g
  have _ : Presheaf.IsLocallySurjective (Opens.grothendieckTopology (TopCat.of U))
      (S.map (abOpenRes U)).g.hom := by
    refine ⟨fun {W} z₃ => ?_⟩
    have hcov := Presheaf.imageSieve_mem (Opens.grothendieckTopology Y) S.g.hom z₃
    intro u huW
    have huUW : u.1 ∈ U.isOpenEmbedding.functor.obj W := ⟨u, huW, rfl⟩
    obtain ⟨V, iV, ⟨y₂, hy₂⟩, huV⟩ := hcov u.1 huUW
    let W' : Opens (TopCat.of U) :=
      ⟨Subtype.val ⁻¹' (V : Set Y), V.2.preimage continuous_subtype_val⟩
    have hW'le : U.isOpenEmbedding.functor.obj W' ≤ V := by
      rintro _ ⟨v, hv, rfl⟩; exact hv
    have hW'W : W' ≤ W := fun v hv =>
      let ⟨v', hv', he⟩ := (leOfHom iV) hv; (Subtype.val_injective he) ▸ hv'
    refine ⟨W', homOfLE hW'W, ⟨S.X₂.obj.map (homOfLE hW'le).op y₂, ?_⟩, huV⟩
    have hn := ConcreteCategory.congr_hom (S.g.hom.naturality (homOfLE hW'le).op) y₂
    have hsub : homOfLE hW'le ≫ iV = U.isOpenEmbedding.functor.map (homOfLE hW'W) :=
      Subsingleton.elim _ _
    exact hn.trans ((congrArg (S.X₃.obj.map (homOfLE hW'le).op) hy₂).trans
      ((ConcreteCategory.congr_hom (S.X₃.obj.map_comp iV.op (homOfLE hW'le).op) z₃).symm.trans
        (congrArg (fun k : U.isOpenEmbedding.functor.obj W' ⟶ U.isOpenEmbedding.functor.obj W =>
          S.X₃.obj.map k.op z₃) hsub)))
  have hepi : Epi (S.map (abOpenRes U)).g := Sheaf.epi_of_isLocallySurjective _
  refine { mono_f := hmono, epi_g := hepi, exact := ?_ }
  suffices hT : ((S.map (abOpenRes U)).map (topSheafEquiv (TopCat.of U)).functor).Exact from
    hT.map (topSheafEquiv (TopCat.of U)).inverse
  rw [TopCat.Sheaf.exact_iff_stalkFunctor_map_exact]
  intro u; rw [ShortComplex.ab_exact_iff]; intro s₂ hs₂
  obtain ⟨W, huW, z₂, rfl⟩ :=
    TopCat.Presheaf.exists_germ_eq ((S.map (abOpenRes U)).X₂.obj) s₂
  have h0 : TopCat.Presheaf.germ ((S.map (abOpenRes U)).X₃.obj) W u huW
      (S.g.hom.app (op (U.isOpenEmbedding.functor.obj W)) z₂) =
      TopCat.Presheaf.germ ((S.map (abOpenRes U)).X₃.obj) W u huW 0 :=
    ((TopCat.Presheaf.stalkFunctor_map_germ_apply W u huW
      (S.map (abOpenRes U)).g.hom z₂).symm.trans hs₂).trans
      (map_zero (ConcreteCategory.hom
        (TopCat.Presheaf.germ ((S.map (abOpenRes U)).X₃.obj) W u huW))).symm
  obtain ⟨W₁, huW₁, j₁, _, hW₁0⟩ :=
    TopCat.Presheaf.germ_eq ((S.map (abOpenRes U)).X₃.obj) u huW huW _ 0 h0
  rw [map_zero (ConcreteCategory.hom (((S.map (abOpenRes U)).X₃.obj).map _))] at hW₁0
  let y₂ := S.X₂.obj.map (U.isOpenEmbedding.functor.map j₁).op z₂
  have hy₂0 : S.g.hom.app (op (U.isOpenEmbedding.functor.obj W₁)) y₂ = 0 :=
    (ConcreteCategory.congr_hom
      (S.g.hom.naturality (U.isOpenEmbedding.functor.map j₁).op) z₂).trans hW₁0
  have huW₁' : u.1 ∈ U.isOpenEmbedding.functor.obj W₁ := ⟨u, huW₁, rfl⟩
  have hexY := (TopCat.Sheaf.exact_iff_stalkFunctor_map_exact
    (S := S.map (topSheafEquiv Y).functor)).mp
    (hS.exact.map (topSheafEquiv Y).functor) u.1
  obtain ⟨t₁, ht₁⟩ := (ShortComplex.ab_exact_iff _).mp hexY
    (TopCat.Presheaf.germ S.X₂.obj _ u.1 huW₁' y₂) (by
      refine (TopCat.Presheaf.stalkFunctor_map_germ_apply _ u.1 huW₁' S.g.hom y₂).trans ?_
      rw [hy₂0]
      exact map_zero (ConcreteCategory.hom (TopCat.Presheaf.germ S.X₃.obj _ u.1 huW₁')))
  obtain ⟨V₁, huV₁, z₁, rfl⟩ := TopCat.Presheaf.exists_germ_eq S.X₁.obj t₁
  have ht₁' := (TopCat.Presheaf.stalkFunctor_map_germ_apply V₁ u.1 huV₁ S.f.hom z₁).symm.trans ht₁
  obtain ⟨V₂, huV₂, k₁, k₂, hfk⟩ := TopCat.Presheaf.germ_eq S.X₂.obj u.1 huV₁ huW₁' _ _ ht₁'
  let W₂ : Opens (TopCat.of U) :=
    ⟨Subtype.val ⁻¹' (V₂ : Set Y), V₂.2.preimage continuous_subtype_val⟩
  have hW₂le : U.isOpenEmbedding.functor.obj W₂ ≤ V₂ := by
    rintro _ ⟨v, hv, rfl⟩; exact hv
  have hW₂W₁ : W₂ ≤ W₁ := fun v hv =>
    let ⟨v', hv', he⟩ := (leOfHom k₂) hv; (Subtype.val_injective he) ▸ hv'
  have huW₂ : u ∈ W₂ := huV₂
  let y₁ := S.X₁.obj.map (homOfLE (hW₂le.trans (leOfHom k₁))).op z₁
  refine ⟨TopCat.Presheaf.germ ((S.map (abOpenRes U)).X₁.obj) W₂ u huW₂ y₁, ?_⟩
  refine (TopCat.Presheaf.stalkFunctor_map_germ_apply W₂ u huW₂
    (S.map (abOpenRes U)).f.hom y₁).trans ?_
  have hfy : S.f.hom.app (op (U.isOpenEmbedding.functor.obj W₂)) y₁ =
      S.X₂.obj.map (U.isOpenEmbedding.functor.map (homOfLE hW₂W₁ ≫ j₁)).op z₂ := by
    have hn : S.f.hom.app (op (U.isOpenEmbedding.functor.obj W₂)) y₁ =
        S.X₂.obj.map (homOfLE hW₂le).op (S.X₂.obj.map k₁.op (S.f.hom.app (op V₁) z₁)) :=
      (ConcreteCategory.congr_hom
        (S.f.hom.naturality (homOfLE (hW₂le.trans (leOfHom k₁))).op) z₁).trans
        (ConcreteCategory.congr_hom (S.X₂.obj.map_comp k₁.op (homOfLE hW₂le).op)
          (S.f.hom.app (op V₁) z₁))
    refine hn.trans ((congrArg (S.X₂.obj.map (homOfLE hW₂le).op) hfk).trans ?_)
    have hc1 := (ConcreteCategory.congr_hom (S.X₂.obj.map_comp k₂.op (homOfLE hW₂le).op) y₂).symm
    have hc2 := (ConcreteCategory.congr_hom
      (S.X₂.obj.map_comp (U.isOpenEmbedding.functor.map j₁).op
        (homOfLE hW₂le ≫ k₂).op) z₂).symm
    exact hc1.trans (hc2.trans (congrArg
      (fun q : U.isOpenEmbedding.functor.obj W₂ ⟶ U.isOpenEmbedding.functor.obj W =>
        S.X₂.obj.map q.op z₂) (Subsingleton.elim _ _)))
  exact (congrArg (TopCat.Presheaf.germ ((S.map (abOpenRes U)).X₂.obj) W₂ u huW₂) hfy).trans
    (TopCat.Presheaf.germ_res_apply ((S.map (abOpenRes U)).X₂.obj)
      (homOfLE hW₂W₁ ≫ j₁) u huW₂ z₂)

/-- Evaluation of `G.H' 0 U` agrees naturally with `G.obj.obj (op U)`. -/
private def equivH'Zero {Y : TopCat.{0}} (G : Sheaf (Opens.grothendieckTopology Y)
    AddCommGrpCat.{0})
    (U : Opens Y) : (G.H' 0 U : Type) ≃ (G.obj.obj (op U) : Type) :=
  let J := Opens.grothendieckTopology Y
  let adjF := (AddCommGrpCat.adj.whiskerRight (Opens Y)ᵒᵖ).comp
    (sheafificationAdjunction J AddCommGrpCat.{0})
  Abelian.Ext.addEquiv₀.toEquiv.trans
    ((adjF.homEquiv (yoneda.obj U) G).trans
      (yonedaEquiv (X := U) (F := G.obj ⋙ forget AddCommGrpCat.{0})))

private lemma equivH'Zero_sub {Y : TopCat.{0}} (G : Sheaf (Opens.grothendieckTopology Y)
    AddCommGrpCat.{0})
    (U : Opens Y) (x y : G.H' 0 U) :
    equivH'Zero G U (x - y) = equivH'Zero G U x - equivH'Zero G U y := by
  let J := Opens.grothendieckTopology Y
  let adj1 := AddCommGrpCat.adj.whiskerRight (Opens Y)ᵒᵖ
  let adj2 := sheafificationAdjunction J AddCommGrpCat.{0}
  let FU := ((Functor.whiskeringRight (Opens Y)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
    AddCommGrpCat.free).obj (yoneda.obj U)
  let ev : (yoneda.obj U ⟶ G.obj ⋙ forget AddCommGrpCat.{0}) → G.obj.obj (op U) := yonedaEquiv
  let toSec : ((presheafToSheaf J AddCommGrpCat.{0}).obj FU ⟶ G) → G.obj.obj (op U) :=
    fun f => ev (adj1.homEquiv (yoneda.obj U) G.obj (adj2.homEquiv FU G f))
  have hadd : ∀ f g, toSec (f + g) = toSec f + toSec g := fun f g => by
    have h2 : adj2.homEquiv FU G (f + g) = adj2.homEquiv FU G f + adj2.homEquiv FU G g := by
      simp only [Adjunction.homEquiv_unit, Functor.map_add, Preadditive.comp_add]
    have h1 : ∀ a b : FU ⟶ G.obj,
        ev (adj1.homEquiv (yoneda.obj U) G.obj (a + b)) =
          ev (adj1.homEquiv (yoneda.obj U) G.obj a) +
            ev (adj1.homEquiv (yoneda.obj U) G.obj b) := fun a b => by
      simp only [Adjunction.homEquiv_unit]; rfl
    show ev (adj1.homEquiv (yoneda.obj U) G.obj (adj2.homEquiv FU G (f + g))) = _
    rw [h2]; exact h1 _ _
  apply add_right_cancel (b := equivH'Zero G U y)
  rw [sub_add_cancel]
  exact (hadd (Abelian.Ext.addEquiv₀ (x - y)) (Abelian.Ext.addEquiv₀ y)).symm.trans
    (congrArg toSec ((map_add Abelian.Ext.addEquiv₀ (x - y) y).symm.trans
      (congrArg Abelian.Ext.addEquiv₀ (sub_add_cancel x y))))

private lemma equivH'Zero_map {Y : TopCat.{0}} (G : Sheaf (Opens.grothendieckTopology Y)
    AddCommGrpCat.{0})
    {U V : Opens Y} (i : V ⟶ U) (x : G.H' 0 U) :
    equivH'Zero G V ((G.cohomologyPresheaf 0).map i.op x) =
      G.obj.map i.op (equivH'Zero G U x) := by
  let J := Opens.grothendieckTopology Y
  let L := (Functor.whiskeringRight (Opens Y)ᵒᵖ (Type 0) AddCommGrpCat.{0}).obj
    AddCommGrpCat.free ⋙ presheafToSheaf J AddCommGrpCat.{0}
  let adjF := (AddCommGrpCat.adj.whiskerRight (Opens Y)ᵒᵖ).comp
    (sheafificationAdjunction J AddCommGrpCat.{0})
  have h1 : Abelian.Ext.homEquiv₀ (X := L.obj (yoneda.obj V)) (Y := G)
        ((G.cohomologyPresheaf 0).map i.op x) =
      L.map (yoneda.map i) ≫ Abelian.Ext.homEquiv₀ (X := L.obj (yoneda.obj U)) (Y := G) x := by
    apply (Abelian.Ext.mk₀_bijective (L.obj (yoneda.obj V)) G).injective
    refine (Abelian.Ext.mk₀_homEquiv₀_apply
      (f := ((G.cohomologyPresheaf 0).map i.op x : Abelian.Ext (L.obj (yoneda.obj V)) G 0))).trans
        ?_
    refine Eq.symm ((Abelian.Ext.mk₀_comp_mk₀ (L.map (yoneda.map i))
      (Abelian.Ext.homEquiv₀ (X := L.obj (yoneda.obj U)) (Y := G) x)).symm.trans ?_)
    exact congrArg ((Abelian.Ext.mk₀ (L.map (yoneda.map i))).comp · (zero_add 0))
      (Abelian.Ext.mk₀_homEquiv₀_apply (f := (x : Abelian.Ext (L.obj (yoneda.obj U)) G 0)))
  change yonedaEquiv (adjF.homEquiv (yoneda.obj V) G
      (Abelian.Ext.homEquiv₀ ((G.cohomologyPresheaf 0).map i.op x))) =
    G.obj.map i.op (yonedaEquiv (adjF.homEquiv (yoneda.obj U) G (Abelian.Ext.homEquiv₀ x)))
  rw [h1, Adjunction.homEquiv_naturality_left adjF (yoneda.map i)]
  let α := adjF.homEquiv (yoneda.obj U) G (Abelian.Ext.homEquiv₀ x)
  have hn := congrArg (fun φ : (yoneda.obj U).obj (op U) ⟶ G.obj.obj (op V) => φ (𝟙 U))
    (α.naturality i.op)
  change α.app (op V) (i ≫ 𝟙 U) = G.obj.map i.op (α.app (op U) (𝟙 U)) at hn
  change α.app (op V) (𝟙 V ≫ i) = G.obj.map i.op (α.app (op U) (𝟙 U))
  rw [Category.id_comp, ← Category.comp_id i]; exact hn

/-- Flasque dimension-shifting: `H^{n+1}(U, G|_U) = 0` implies `G.H' (n + 1) U = 0`. -/
private lemma subsingleton_H'_of_abOpenRes {Y : TopCat.{0}} (U : Opens Y) (n : ℕ) :
    ∀ G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0},
      Subsingleton (Sheaf.H.{0} ((abOpenRes U).obj G) (n + 1)) →
      Subsingleton (G.H' (n + 1) U) := by
  let _ := abOpenRes_preservesZero U
  let hTopU : IsTerminal (⊤ : Opens (TopCat.of U)) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  have hmapTop : U.isOpenEmbedding.functor.obj ⊤ = U := by
    ext x
    exact ⟨fun ⟨u, _, hux⟩ => hux ▸ u.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  let J := Opens.grothendieckTopology Y
  let adjF := (AddCommGrpCat.adj.whiskerRight (Opens Y)ᵒᵖ).comp
    (sheafificationAdjunction J AddCommGrpCat.{0})
  induction n with
  | zero =>
    intro G hG1
    let E := Injective.under G
    let j : G ⟶ E := Injective.ι G
    let S : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
      ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    have hSU : (S.map (abOpenRes U)).ShortExact := abOpenRes_shortExact U hS
    have hsurjTop : Function.Surjective ((S.map (abOpenRes U)).g.hom.app (op ⊤)) := fun q => by
      let q0 : Sheaf.H.{0} (S.map (abOpenRes U)).X₃ 0 :=
        (Sheaf.H.equiv₀ (S.map (abOpenRes U)).X₃ hTopU).symm q
      have hδ0 : q0.comp hSU.extClass (zero_add 1) = 0 := hG1.elim _ _
      obtain ⟨e0, he0⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSU q0 (zero_add 1) hδ0
      refine ⟨Sheaf.H.equiv₀ (S.map (abOpenRes U)).X₂ hTopU e0, ?_⟩
      have hnat := Sheaf.H.equiv₀_naturality (S.map (abOpenRes U)).g (hT := hTopU) e0
      exact hnat.trans ((congrArg (Sheaf.H.equiv₀ _ hTopU) he0).trans
        (AddEquiv.apply_symm_apply _ q))
    have hsurjU : Function.Surjective (S.g.hom.app (op U)) := fun q => by
      obtain ⟨e, he⟩ := hsurjTop (S.X₃.obj.map (eqToHom hmapTop).op q)
      refine ⟨S.X₂.obj.map (eqToHom hmapTop.symm).op e, ?_⟩
      apply (ConcreteCategory.bijective_of_isIso (S.X₃.obj.map (eqToHom hmapTop).op)).1
      have hn := ConcreteCategory.congr_hom (S.g.hom.naturality (eqToHom hmapTop.symm).op) e
      have hback : S.X₃.obj.map (eqToHom hmapTop).op
          (S.X₃.obj.map (eqToHom hmapTop.symm).op (S.X₃.obj.map (eqToHom hmapTop).op q)) =
          S.X₃.obj.map (eqToHom hmapTop).op q := by
        have hc := (ConcreteCategory.congr_hom
          (S.X₃.obj.map_comp (eqToHom hmapTop.symm).op (eqToHom hmapTop).op)
          (S.X₃.obj.map (eqToHom hmapTop).op q)).symm
        refine hc.trans ?_
        rw [← op_comp, Subsingleton.elim (eqToHom hmapTop ≫ eqToHom hmapTop.symm) (𝟙 _), op_id]
        exact ConcreteCategory.congr_hom (S.X₃.obj.map_id _) _
      have hne : S.g.hom.app (op U) (S.X₂.obj.map (eqToHom hmapTop.symm).op e) =
          S.X₃.obj.map (eqToHom hmapTop.symm).op (S.X₃.obj.map (eqToHom hmapTop).op q) :=
        hn.trans (congrArg (S.X₃.obj.map (eqToHom hmapTop.symm).op) he)
      exact (congrArg (S.X₃.obj.map (eqToHom hmapTop).op) hne).trans hback
    refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
    let FU := ((presheafToSheaf J AddCommGrpCat.{0}).obj
      (yoneda.obj U ⋙ AddCommGrpCat.free))
    set d : Abelian.Ext FU G 1 := x - y
    have hd0 : d.comp (Abelian.Ext.mk₀ S.f) (add_zero 1) = 0 :=
      Abelian.Ext.eq_zero_of_injective _
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₁ FU hS d hd0 (zero_add 1)
    rw [← hz]
    let αz : FU ⟶ S.X₃ := Abelian.Ext.homEquiv₀ z
    obtain ⟨eU, heU⟩ := hsurjU
      (yonedaEquiv (X := U) (F := S.X₃.obj ⋙ forget AddCommGrpCat.{0})
        (adjF.homEquiv (yoneda.obj U) S.X₃ αz))
    let αe := (adjF.homEquiv (yoneda.obj U) E).symm
      ((yonedaEquiv (X := U) (F := E.obj ⋙ forget AddCommGrpCat.{0})).symm eU)
    have hαe : αe ≫ S.g = αz := by
      apply (adjF.homEquiv (yoneda.obj U) S.X₃).injective
      rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply]
      apply (yonedaEquiv (X := U) (F := S.X₃.obj ⋙ forget AddCommGrpCat.{0})).injective
      have hlhs : yonedaEquiv (X := U) (F := S.X₃.obj ⋙ forget AddCommGrpCat.{0})
          ((yonedaEquiv (X := U) (F := E.obj ⋙ forget AddCommGrpCat.{0})).symm eU ≫
            Functor.whiskerRight S.g.hom (forget AddCommGrpCat.{0})) =
          S.g.hom.app (op U) eU := by
        change S.g.hom.app (op U)
          (yonedaEquiv ((yonedaEquiv (X := U)
            (F := E.obj ⋙ forget AddCommGrpCat.{0})).symm eU)) = _
        rw [Equiv.apply_symm_apply]
      exact hlhs.trans heU
    have hze : (Abelian.Ext.mk₀ αe).comp (Abelian.Ext.mk₀ S.g) (add_zero 0) = z := by
      rw [Abelian.Ext.mk₀_comp_mk₀, hαe]; exact Abelian.Ext.mk₀_homEquiv₀_apply z
    rw [← hze, Abelian.Ext.comp_assoc_of_second_deg_zero, hS.comp_extClass,
      Abelian.Ext.comp_zero]; rfl
  | succ m ih =>
    intro G hG
    let E := Injective.under G
    let j : G ⟶ E := Injective.ι G
    let S : ShortComplex (Sheaf J AddCommGrpCat.{0}) :=
      ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    have hSU : (S.map (abOpenRes U)).ShortExact := abOpenRes_shortExact U hS
    have hEU : Subsingleton (Sheaf.H.{0} (S.map (abOpenRes U)).X₂ (m + 1)) :=
      subsingleton_H_of_isFlasque (TopCat.of U) m _
        (isFlasque_abOpenRes U E (isFlasque_of_injective Y E))
    have hQU : Subsingleton (Sheaf.H.{0} (S.map (abOpenRes U)).X₃ (m + 1)) := by
      refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
      have hd0 : (x - y).comp hSU.extClass rfl = 0 := hG.elim _ _
      obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSU (x - y) rfl hd0
      rw [← hw, hEU.elim w 0, Abelian.Ext.zero_comp]
    have hQ : Subsingleton (S.X₃.H' (m + 1) U) := ih S.X₃ hQU
    refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
    let FU := (presheafToSheaf J AddCommGrpCat.{0}).obj (yoneda.obj U ⋙ AddCommGrpCat.free)
    have hd0 : (x - y).comp (Abelian.Ext.mk₀ S.f) (add_zero (m + 2)) = 0 :=
      Abelian.Ext.eq_zero_of_injective _
    obtain ⟨z, hz⟩ := Abelian.Ext.covariant_sequence_exact₁ FU hS (x - y) hd0 rfl
    rw [← hz, hQ.elim z 0]
    exact Abelian.Ext.zero_comp (Y := S.X₃) (Z := S.X₁) FU (m + 1) hS.extClass (m + 2) rfl

/-- Direct pushforward equivalence of abelian sheaves along a homeomorphism `h : Y ≃ₜ Z`. -/
private def abHomeoEquiv {Y Z : TopCat.{0}} (h : Y ≃ₜ Z) :
    Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0} ≌
      Sheaf (Opens.grothendieckTopology Z) AddCommGrpCat.{0} :=
  let fh : Y ⟶ Z := TopCat.ofHom ⟨h, h.continuous⟩
  let gh : Z ⟶ Y := TopCat.ofHom ⟨h.symm, h.symm.continuous⟩
  let pf := (Opens.map fh).sheafPushforwardContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology Z) (Opens.grothendieckTopology Y)
  let pb := (Opens.map gh).sheafPushforwardContinuous AddCommGrpCat.{0}
    (Opens.grothendieckTopology Y) (Opens.grothendieckTopology Z)
  CategoryTheory.Equivalence.mk pf pb
    (NatIso.ofComponents
      (fun G => (CategoryTheory.fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
        (fun W => G.obj.mapIso (eqToIso (by
          ext y
          exact ⟨fun hy => by change y ∈ unop W; simpa [fh, gh] using hy,
            fun hy => by change h.symm (h y) ∈ unop W; rwa [h.symm_apply_apply]⟩)).op)
        (fun i => by
          change G.obj.map _ ≫ G.obj.map _ = G.obj.map _ ≫ G.obj.map _
          rw [← Functor.map_comp, ← Functor.map_comp]; rfl)))
      (fun α => by ext W : 3; exact (α.hom.naturality _).symm))
    (NatIso.ofComponents
      (fun H => (CategoryTheory.fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
        (fun W => H.obj.mapIso (eqToIso (by
          ext z
          exact ⟨fun hz => by change h (h.symm z) ∈ unop W; rwa [h.apply_symm_apply],
            fun hz => by change z ∈ unop W; simpa [fh, gh] using hz⟩)).op)
        (fun i => by
          change H.obj.map _ ≫ H.obj.map _ = H.obj.map _ ≫ H.obj.map _
          rw [← Functor.map_comp, ← Functor.map_comp]; rfl)))
      (fun β => by ext W : 3; exact (β.hom.naturality _).symm))

/-- Transport of `Sheaf.H.{0}` vanishing along a homeomorphism `h : Y ≃ₜ Z`. -/
private lemma subsingleton_H_of_homeomorph {Y Z : TopCat.{0}} (h : Y ≃ₜ Z) (n : ℕ) :
    ∀ G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0},
      Subsingleton (Sheaf.H.{0} ((abHomeoEquiv h).functor.obj G) (n + 1)) →
      Subsingleton (Sheaf.H.{0} G (n + 1)) := by
  let eqv := abHomeoEquiv h
  have _ : eqv.functor.PreservesZeroMorphisms :=
    eqv.functor.preservesZeroMorphisms_of_map_zero_object
      (Limits.IsZero.iso (Limits.isZero_zero _)
        (eqv.functor.map_isZero (Limits.isZero_zero _))).symm
  let hTopZ : IsTerminal (⊤ : Opens Z) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (fun _ _ => Subsingleton.elim _ _)
  induction n with
  | zero =>
    intro G hG1
    let E := Injective.under G
    let j : G ⟶ E := Injective.ι G
    let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    have hSZ : (S.map eqv.functor).ShortExact := hS.map_of_exact eqv.functor
    refine subsingleton_H_one_of_shortExact hS inferInstance fun q => ?_
    let q0 := (Sheaf.H.equiv₀ (S.map eqv.functor).X₃ hTopZ).symm q
    have hδ0 : q0.comp hSZ.extClass (zero_add 1) = 0 := hG1.elim _ _
    obtain ⟨e0, he0⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSZ q0 (zero_add 1) hδ0
    refine ⟨Sheaf.H.equiv₀ (S.map eqv.functor).X₂ hTopZ e0, ?_⟩
    have hn := Sheaf.H.equiv₀_naturality (S.map eqv.functor).g (hT := hTopZ) e0
    exact hn.trans ((congrArg (Sheaf.H.equiv₀ _ hTopZ) he0).trans
      (AddEquiv.apply_symm_apply _ q))
  | succ m ih =>
    intro G hG
    let E := Injective.under G
    let j : G ⟶ E := Injective.ι G
    let S := ShortComplex.mk j (cokernel.π j) (cokernel.condition j)
    have hS : S.ShortExact :=
      { exact := ShortComplex.exact_cokernel j, mono_f := inferInstance, epi_g := inferInstance }
    have hSZ : (S.map eqv.functor).ShortExact := hS.map_of_exact eqv.functor
    have hEZ : TopCat.Presheaf.IsFlasque (eqv.functor.obj E).obj :=
      ⟨fun i => (isFlasque_of_injective Y E).epi
        ((Opens.map (TopCat.ofHom ⟨h, h.continuous⟩)).map i.unop).op⟩
    have hEsub : Subsingleton (Sheaf.H.{0} (S.map eqv.functor).X₂ (m + 1)) :=
      subsingleton_H_of_isFlasque Z m _ hEZ
    have hQZ : Subsingleton (Sheaf.H.{0} (S.map eqv.functor).X₃ (m + 1)) :=
      Subsingleton.intro fun x y => sub_eq_zero.mp <| by
        have hd0 : (x - y).comp hSZ.extClass rfl = 0 := hG.elim _ _
        obtain ⟨w, hw⟩ := Abelian.Ext.covariant_sequence_exact₃ _ hSZ (x - y) rfl hd0
        rw [← hw, hEsub.elim w 0, Abelian.Ext.zero_comp]
    exact subsingleton_H_succ_succ_of_shortExact hS m inferInstance (ih S.X₃ hQZ)

/-- For any affine open `U ≅ Spec A` of `X` with `IsDimLeOneNoethDomain A` and quasi-coherent `G`,
`((toSheaf _).obj G).H' (n + 1) U` vanishes. -/
private lemma subsingleton_H'_of_iso_spec {X : Scheme.{0}} (U : X.Opens) {A : Type} [CommRing A]
    (hA : IsDimLeOneNoethDomain A) (e : U.toScheme ≅ Spec (CommRingCat.of A))
    (G : X.Modules) [SheafOfModules.IsQuasicoherent G] (n : ℕ) :
    Subsingleton (((SheafOfModules.toSheaf X.ringCatSheaf).obj G).H' (n + 1) U) := by
  refine subsingleton_H'_of_abOpenRes U n _ ?_
  let ι : Spec (CommRingCat.of A) ⟶ X := e.inv ≫ U.ι
  let GA : (Spec (CommRingCat.of A)).Modules := G.restrict ι
  have hSpec : Subsingleton (Sheaf.H.{0}
      ((SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).obj GA) (n + 1)) :=
    subsingleton_H_spec_qc hA GA (n + 1) (Nat.succ_pos n)
  let A_U := (abOpenRes U).obj ((SheafOfModules.toSheaf X.ringCatSheaf).obj G)
  let A_S := (SheafOfModules.toSheaf (Spec (CommRingCat.of A)).ringCatSheaf).obj GA
  let he : U.toScheme ≃ₜ Spec (CommRingCat.of A) :=
    TopCat.homeoOfIso (Scheme.forgetToTop.mapIso e)
  refine subsingleton_H_of_homeomorph he n A_U ?_
  have heqOpen : ∀ W : (Spec (CommRingCat.of A)).Opens,
      U.isOpenEmbedding.functor.obj ((Opens.map e.hom.base).obj W) = ι ''ᵁ W := fun W => by
    ext x
    constructor
    · rintro ⟨u, hu, rfl⟩
      refine ⟨e.hom.base u, hu, ?_⟩
      change U.ι.base ((e.hom ≫ e.inv).base u) = u.1
      rw [e.hom_inv_id]; rfl
    · rintro ⟨s, hs, rfl⟩
      refine ⟨e.inv.base s, ?_, rfl⟩
      change (e.inv ≫ e.hom).base s ∈ W
      rw [e.inv_hom_id]; exact hs
  let isoAb : (abHomeoEquiv he).functor.obj A_U ≅ A_S :=
    (CategoryTheory.fullyFaithfulSheafToPresheaf _ _).preimageIso (NatIso.ofComponents
      (fun W => ((SheafOfModules.toSheaf X.ringCatSheaf).obj G).obj.mapIso
        (eqToIso (heqOpen (unop W)).symm).op)
      (fun i => by
        change ((SheafOfModules.toSheaf X.ringCatSheaf).obj G).obj.map _ ≫
            ((SheafOfModules.toSheaf X.ringCatSheaf).obj G).obj.map _ =
          ((SheafOfModules.toSheaf X.ringCatSheaf).obj G).obj.map _ ≫
            ((SheafOfModules.toSheaf X.ringCatSheaf).obj G).obj.map _
        rw [← Functor.map_comp, ← Functor.map_comp]; rfl))
  refine Subsingleton.intro fun x y => ?_
  have h1 : Sheaf.H.map isoAb.hom (n + 1) x = Sheaf.H.map isoAb.hom (n + 1) y := hSpec.elim _ _
  have h2 := congrArg (Sheaf.H.map isoAb.inv (n + 1)) h1
  simpa only [← Sheaf.H.map_comp_apply, isoAb.hom_inv_id, Sheaf.H.map_id_apply] using h2

private lemma subsingleton_H'_charts (G : CCurve.Modules) [SheafOfModules.IsQuasicoherent G] (n :
    ℕ) :
    Subsingleton (((SheafOfModules.toSheaf CCurve.ringCatSheaf).obj G).H' (n + 1) U0) ∧
    Subsingleton (((SheafOfModules.toSheaf CCurve.ringCatSheaf).obj G).H' (n + 1) U2) ∧
    Subsingleton (((SheafOfModules.toSheaf CCurve.ringCatSheaf).obj G).H' (n + 1) U02) := by
  let e0 : U0.toScheme ≅ Spec (CommRingCat.of A0) :=
    Proj.basicOpenIsoSpec CGrad g0 g0_mem zero_lt_one ≪≫
      Scheme.Spec.mapIso awayU0Equiv.symm.toCommRingCatIso.op
  let e2 : U2.toScheme ≅ Spec (CommRingCat.of (Polynomial K)) :=
    Proj.basicOpenIsoSpec CGrad g2 g2_mem zero_lt_one ≪≫
      Scheme.Spec.mapIso awayU2Equiv.symm.toCommRingCatIso.op
  let e02 : U02.toScheme ≅ Spec (CommRingCat.of L0) :=
    CCurve.isoOfEq U02_eq_basicOpen ≪≫
      Proj.basicOpenIsoSpec CGrad (g0 * g2) g02_mem (by omega) ≪≫
      Scheme.Spec.mapIso awayU02Equiv.symm.toCommRingCatIso.op
  exact ⟨subsingleton_H'_of_iso_spec U0 isDimLeOneNoethDomain_A0 e0 G n,
    subsingleton_H'_of_iso_spec U2 isDimLeOneNoethDomain_poly e2 G n,
    subsingleton_H'_of_iso_spec U02 isDimLeOneNoethDomain_L0 e02 G n⟩

/-! ### Part 3: Mayer-Vietoris on `CCurve = U0 ⊔ U2` and quasi-coherence of `twistModule` -/

private lemma subsingleton_H_of_H'_top {Y : TopCat.{0}}
    (G : Sheaf (Opens.grothendieckTopology Y) AddCommGrpCat.{0}) (q : ℕ)
    (h : Subsingleton (G.H' q (⊤ : Opens Y))) : Subsingleton (Sheaf.H.{0} G q) := by
  let J := Opens.grothendieckTopology Y
  let uliftAdd : ULift.{0} ℤ ≃+ ℤ :=
    { toFun := ULift.down, invFun := ULift.up,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl }
  let toZ : ∀ W : (Opens Y)ᵒᵖ, FreeAbelianGroup (unop W ⟶ (⊤ : Opens Y)) →+ ℤ :=
    fun _ => FreeAbelianGroup.lift (fun _ => (1 : ℤ))
  let ptEquiv : ∀ W : (Opens Y)ᵒᵖ,
      (AddCommGrpCat.free.obj (unop W ⟶ (⊤ : Opens Y))) ≅ AddCommGrpCat.of (ULift.{0} ℤ) :=
    fun W =>
      let t : unop W ⟶ ⊤ := homOfLE le_top
      AddEquiv.toAddCommGrpIso
        { toFun := fun f => uliftAdd.symm (toZ W f)
          invFun := fun z => z.down • FreeAbelianGroup.of t
          left_inv := fun f => by
            have hind : ∀ x : FreeAbelianGroup (unop W ⟶ ⊤),
                toZ W x • FreeAbelianGroup.of t = x := fun x =>
              FreeAbelianGroup.induction_on x
                (by rw [map_zero, zero_zsmul])
                (fun u => by
                  rw [FreeAbelianGroup.lift_apply_of, one_zsmul, Subsingleton.elim t u])
                (fun u _ => by
                  rw [map_neg, FreeAbelianGroup.lift_apply_of, neg_smul, one_zsmul,
                    Subsingleton.elim t u])
                (fun x y hx hy => by rw [map_add, add_zsmul, hx, hy])
            exact hind f
          right_inv := fun z => by
            apply uliftAdd.injective
            change toZ W (z.down • FreeAbelianGroup.of t) = z.down
            rw [map_zsmul, FreeAbelianGroup.lift_apply_of, smul_eq_mul, mul_one]
          map_add' := fun f g => congrArg ULift.up ((toZ W).map_add f g) }
  let isoPre : yoneda.obj (⊤ : Opens Y) ⋙ AddCommGrpCat.free ≅
      (Functor.const (Opens Y)ᵒᵖ).obj (AddCommGrpCat.of (ULift.{0} ℤ)) :=
    NatIso.ofComponents ptEquiv fun {W₁ W₂} i => by
      ext f : 2
      apply uliftAdd.injective
      have hind : ∀ x : FreeAbelianGroup (unop W₁ ⟶ ⊤),
          toZ W₂ (FreeAbelianGroup.map ((yoneda.obj (⊤ : Opens Y)).map i) x) = toZ W₁ x :=
        fun x => FreeAbelianGroup.induction_on x
          (by rw [map_zero, map_zero, map_zero])
          (fun u => by rw [FreeAbelianGroup.map_of_apply, FreeAbelianGroup.lift_apply_of,
            FreeAbelianGroup.lift_apply_of])
          (fun u _ => by rw [map_neg, FreeAbelianGroup.map_of_apply, map_neg, map_neg,
            FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of])
          (fun x y hx hy => by rw [map_add, map_add, map_add, hx, hy])
      exact hind f
  let isoZ : (presheafToSheaf J AddCommGrpCat.{0}).obj
        (yoneda.obj (⊤ : Opens Y) ⋙ AddCommGrpCat.free) ≅
      (constantSheaf J AddCommGrpCat.{0}).obj (AddCommGrpCat.of (ULift.{0} ℤ)) :=
    (presheafToSheaf J AddCommGrpCat.{0}).mapIso isoPre
  refine Subsingleton.intro fun x y => ?_
  have heq : (Abelian.Ext.mk₀ isoZ.hom).comp x (zero_add q) =
      (Abelian.Ext.mk₀ isoZ.hom).comp y (zero_add q) := h.elim _ _
  have h1 := congrArg (fun u => (Abelian.Ext.mk₀ isoZ.inv).comp u (zero_add q)) heq
  have hsimp : ∀ w : Sheaf.H.{0} G q,
      (Abelian.Ext.mk₀ isoZ.inv).comp ((Abelian.Ext.mk₀ isoZ.hom).comp w (zero_add q))
        (zero_add q) = w := fun w => by
    rw [← Abelian.Ext.comp_assoc_of_second_deg_zero _ _ _ (zero_add q),
      Abelian.Ext.mk₀_comp_mk₀, isoZ.inv_hom_id, Abelian.Ext.mk₀_id_comp]
  exact (hsimp x).symm.trans (h1.trans (hsimp y))

private lemma subsingleton_H_CCurve_qc (D : TwoChartDatum)
    (hcharts : ∀ (G : D.X.Modules) [SheafOfModules.IsQuasicoherent G] (n : ℕ),
      Subsingleton (((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G).H' (n + 1) D.V0) ∧
      Subsingleton (((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G).H' (n + 1) D.V2) ∧
      Subsingleton (((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G).H' (n + 1) (dU02 D)))
    (G : D.X.Modules) [SheafOfModules.IsQuasicoherent G]
    (hcech : ∀ z : Γ(G, dU02 D), ∃ (s₀ : Γ(G, D.V0)) (s₂ : Γ(G, D.V2)),
      mres D G (homOfLE (u02_le0 D)) s₀ - mres D G (homOfLE (u02_le2 D)) s₂ = z)
    (q : ℕ) (hq : 0 < q) :
    Subsingleton (Sheaf.H.{0} ((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G) q) := by
  let A := (SheafOfModules.toSheaf D.X.ringCatSheaf).obj G
  let sq : CategoryTheory.Square (Opens D.X.toTopCat) :=
    { X₁ := dU02 D, X₂ := D.V0, X₃ := D.V2, X₄ := ⊤,
      f₁₂ := homOfLE inf_le_left, f₁₃ := homOfLE inf_le_right,
      f₂₄ := homOfLE le_top, f₃₄ := homOfLE le_top, fac := rfl }
  let MV := Opens.mayerVietorisSquare' sq D.cov.symm rfl
  refine subsingleton_H_of_H'_top A q ?_
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hq)
  have ⟨h0_1, h2_1, _⟩ := hcharts G n
  have hbip_sub : Subsingleton ((A.H' (n + 1) D.V0 ⊞ A.H' (n + 1) D.V2 : AddCommGrpCat.{0}) :
      Type) := by
    let eb := (AddCommGrpCat.biprodIsoProd (A.H' (n + 1) D.V0)
      (A.H' (n + 1) D.V2)).addCommGroupIsoToAddEquiv
    exact Subsingleton.intro fun a b => eb.injective (Prod.ext (h0_1.elim _ _) (h2_1.elim _ _))
  have hex := MV.sequence_exact A n (n + 1) rfl
  have hex3 : (ShortComplex.mk (MV.δ A n (n + 1) rfl) (MV.toBiprod A (n + 1))
      (MV.δ_toBiprod A n (n + 1) rfl)).Exact := hex.exact 2
  refine Subsingleton.intro fun x y => sub_eq_zero.mp ?_
  have hto0 : MV.toBiprod A (n + 1) (x - y) = 0 := hbip_sub.elim _ _
  obtain ⟨u, hu⟩ := (ShortComplex.ab_exact_iff _).mp hex3 (x - y) hto0
  change MV.δ A n (n + 1) rfl u = x - y at hu
  rw [← hu]
  cases n with
  | zero =>
    let e0 := equivH'Zero A D.V0
    let e2 := equivH'Zero A D.V2
    let e02 := equivH'Zero A (dU02 D)
    obtain ⟨s₀, s₂, hs⟩ := hcech (e02 u)
    let w := (AddCommGrpCat.biprodIsoProd (A.H' 0 D.V0) (A.H' 0 D.V2)).inv
      (e0.symm s₀, e2.symm s₂)
    have hfw : MV.fromBiprod A 0 w = u := by
      refine (GrothendieckTopology.MayerVietorisSquare.fromBiprod_biprodIsoProd_inv_apply
        MV A (e0.symm s₀) (e2.symm s₂)).trans ?_
      apply e02.injective
      refine (equivH'Zero_sub A (dU02 D) _ _).trans ?_
      have hm1 := equivH'Zero_map A (homOfLE (u02_le0 D)) (e0.symm s₀)
      have hm2 := equivH'Zero_map A (homOfLE (u02_le2 D)) (e2.symm s₂)
      refine (congrArg₂ (· - ·) hm1 hm2).trans ?_
      have hr1 : A.obj.map (homOfLE (u02_le0 D)).op (e0 (e0.symm s₀)) =
          mres D G (homOfLE (u02_le0 D)) s₀ :=
        congrArg (A.obj.map (homOfLE (u02_le0 D)).op) (e0.apply_symm_apply s₀)
      have hr2 : A.obj.map (homOfLE (u02_le2 D)).op (e2 (e2.symm s₂)) =
          mres D G (homOfLE (u02_le2 D)) s₂ :=
        congrArg (A.obj.map (homOfLE (u02_le2 D)).op) (e2.apply_symm_apply s₂)
      exact (congrArg₂ (· - ·) hr1 hr2).trans hs
    rw [← hfw]
    exact (ConcreteCategory.congr_hom (MV.fromBiprod_δ A 0 1 rfl) w).trans rfl
  | succ k =>
    have h02_k : Subsingleton (A.H' (k + 1) (dU02 D)) := (hcharts G k).2.2
    rw [h02_k.elim u 0]
    exact map_zero (ConcreteCategory.hom (MV.δ A (k + 1) (k + 2) rfl))

/-- `twistModule D F d` is quasi-coherent whenever `F` is quasi-coherent. -/
private lemma isQuasicoherent_twistModule (D : TwoChartDatum) (F : D.X.Modules)
    [SheafOfModules.IsQuasicoherent F] (d : ℤ) :
    SheafOfModules.IsQuasicoherent (twistModule D F d) := by
  let covF : Bool → D.X.Opens := fun b => if b then D.V0 else D.V2
  have hcovT : (Opens.grothendieckTopology D.X).CoversTop covF := fun W pt hpt => by
    rcases Opens.mem_sup.mp (D.cov.symm ▸ trivial : pt ∈ D.V0 ⊔ D.V2) with h0 | h2
    · exact ⟨W ⊓ D.V0, homOfLE inf_le_left,
        (Sieve.mem_ofObjects_iff ..).mpr ⟨true, ⟨homOfLE inf_le_right⟩⟩, ⟨hpt, h0⟩⟩
    · exact ⟨W ⊓ D.V2, homOfLE inf_le_left,
        (Sieve.mem_ofObjects_iff ..).mpr ⟨false, ⟨homOfLE inf_le_right⟩⟩, ⟨hpt, h2⟩⟩
  have hOver : ∀ U : D.X.Opens,
      Nonempty ((twistModule D F d).restrict U.ι ≅ F.restrict U.ι) →
      SheafOfModules.IsQuasicoherent ((twistModule D F d).over U) := fun U ⟨eU⟩ => by
    have hFover : SheafOfModules.IsQuasicoherent (F.over U) :=
      SheafOfModules.isQuasicoherent_over F U
    let eOv : (twistModule D F d).over U ≅ F.over U :=
      (Scheme.Modules.overEquiv U).fullyFaithfulFunctor.preimageIso
        ((Scheme.Modules.overFunctorEquiv U).app (twistModule D F d) ≪≫ eU ≪≫
          ((Scheme.Modules.overFunctorEquiv U).app F).symm)
    exact (SheafOfModules.isQuasicoherent _).prop_of_iso eOv.symm hFover
  have _ : ∀ b : Bool, SheafOfModules.IsQuasicoherent ((twistModule D F d).over (covF b)) :=
    fun b => by
      cases b
      · exact hOver D.V2 ⟨twistRestrictIso2 D F d⟩
      · exact hOver D.V0 ⟨twistRestrictIso0 D F d⟩
  exact SheafOfModules.IsQuasicoherent.of_coversTop (twistModule D F d) covF hcovT

/-- Generic two-chart Čech surjectivity transport for `twistModule D F d`. -/
private lemma twistModule_cech_surj (D : TwoChartDatum) (F : D.X.Modules) (d : ℤ)
    (hsplit : ∀ z : Γ(F, dU02 D), ∃ (s₀ : Γ(F, D.V0)) (s₂ : Γ(F, D.V2)),
      mres D F (homOfLE (u02_le0 D)) s₀ -
        msmul (D := D) (D.u d) (mres D F (homOfLE (u02_le2 D)) s₂) = z)
    (zp : Γ(twistModule D F d, dU02 D)) :
    ∃ (p₀ : Γ(twistModule D F d, D.V0)) (p₂ : Γ(twistModule D F d, D.V2)),
      mres D (twistModule D F d) (homOfLE (u02_le0 D)) p₀ -
        mres D (twistModule D F d) (homOfLE (u02_le2 D)) p₂ = zp := by
  let t0 := twistTriv0 D F d (le_rfl : D.V0 ≤ D.V0)
  let t2 := twistTriv2 D F d (le_rfl : D.V2 ≤ D.V2)
  let t02 := twistTriv0 D F d (u02_le0 D)
  obtain ⟨s₀, s₂, hs⟩ := hsplit (t02 zp)
  refine ⟨t0.symm s₀, t2.symm s₂, t02.injective ?_⟩
  have hsub_t : ∀ a b, t02 (a - b) = t02 a - t02 b := fun a b =>
    eq_sub_of_add_eq (by rw [← twistTriv0_add D F d (u02_le0 D) (a - b) b, sub_add_cancel])
  rw [hsub_t, ← hs]; congr 1
  · change mres D F _ (mres D F _ (mres D F _ s₀)) = mres D F _ s₀
    exact (fmap_comp D F _ _ _).trans ((fmap_comp D F _ _ s₀).trans (fmap_eq D F _ _ s₀))
  · change mres D F _ (mres D F _ (mres D F _
        (msmul (wOn D D.V2 d) (mres D F _ s₂)))) = msmul (D.u d) (mres D F _ s₂)
    have hw : ∀ k : dU02 D ⟶ D.V2 ⊓ dU02 D,
        D.X.presheaf.map k.op (wOn D D.V2 d) = D.u d := fun k => by
      dsimp only [wOn]
      exact (rmap_comp D _ k _).trans ((rmap_eq D _ (𝟙 (dU02 D)) _).trans
        (ConcreteCategory.congr_hom (D.X.presheaf.map_id (op (dU02 D))) _))
    refine (fmap_comp D F _ _ _).trans ((fmap_comp D F _ _ _).trans
      ((mres_msmul D F (V₁ := D.V2 ⊓ dU02 D) _ (wOn D D.V2 d) _).trans ?_))
    exact (congrArg (fun r => msmul (D := D) r _) (hw _)).trans
      (congrArg (msmul (D := D) (D.u d))
        ((fmap_comp D F _ _ s₂).trans (fmap_eq D F _ (homOfLE (u02_le2 D)) s₂)))

/-! ### Part 4: Coherent finite generation + localization + Laurent split → `IsSigmaAmple` -/

/-- Opaque `tilde Γ(G, ⊤) ≅ G` witness for any quasi-coherent `G : (Spec R).Modules`. -/
private lemma exists_tildeΓ_iso (R : CommRingCat.{0}) (G : (Spec R).Modules)
    [SheafOfModules.IsQuasicoherent G] :
    ∃ isoG : AlgebraicGeometry.tilde
        (((AlgebraicGeometry.modulesSpecToSheaf (R := R)).obj G).obj.obj (op ⊤)) ≅ G,
      ∀ U : (Spec R).Opens,
        AlgebraicGeometry.tilde.toOpen _ U ≫
          ((AlgebraicGeometry.modulesSpecToSheaf (R := R)).map isoG.hom).1.app (op U) =
        ((AlgebraicGeometry.modulesSpecToSheaf (R := R)).obj G).1.map
          (homOfLE (le_top : U ≤ ⊤)).op :=
  ⟨@asIso _ _ _ _ (Scheme.Modules.fromTildeΓ (R := R) G)
    (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent (R := R) G),
    Scheme.Modules.toOpen_fromTildeΓ_app (R := R) G⟩

/-- A section morphism `φ : F₁ ⟶ F₂` killing `s` on `⊤` kills `s` on every open `V`. -/
private lemma section_map_eq_zero_of_top {X : Scheme.{0}} {F₁ F₂ : X.Modules} (φ : F₁ ⟶ F₂)
    (s : F₁.sections) (V : X.Opensᵒᵖ) (hz : φ.val.app (op ⊤) (s.val (op ⊤)) = 0) :
    φ.val.app V (s.val V) = 0 :=
  let i := (homOfLE (le_top : unop V ≤ ⊤)).op
  (congrArg (φ.val.app V) (s.prop i).symm).trans
    ((ConcreteCategory.congr_hom (φ.val.naturality i) (s.val (op ⊤))).trans
      ((congrArg (F₂.val.map i) hz).trans (map_zero (ConcreteCategory.hom (F₂.val.map i)))))

/-- If a quasi-coherent module `G` on `Spec RB` admits finite `GeneratingSections`, then its global
sections `Γ(Spec RB, G)` are finitely generated over `RB`. -/
private lemma spec_finite_of_generatingSections (RB : CommRingCat.{0})
    (G : (Spec RB).Modules) [SheafOfModules.IsQuasicoherent G]
    (gen : G.GeneratingSections) [gen.IsFiniteType] :
    Module.Finite RB
      (((AlgebraicGeometry.modulesSpecToSheaf (R := RB)).obj G).obj.obj (op ⊤)) := by
  let Rsh : Sheaf (Opens.grothendieckTopology (Spec RB)) RingCat.{0} := (Spec RB).ringCatSheaf
  let ms := AlgebraicGeometry.modulesSpecToSheaf (R := RB)
  let M : ModuleCat.{0} RB := (ms.obj G).obj.obj (op ⊤)
  let ej : gen.I → (M : Type) := fun j => (gen.s j).val (op ⊤)
  let S : Submodule RB (M : Type) := Submodule.span RB (Set.range ej)
  have hS : S = ⊤ := by
    let Q : ModuleCat.{0} RB := ModuleCat.of RB ((M : Type) ⧸ S)
    let mkQhom : M ⟶ Q := ModuleCat.ofHom (X := (M : Type)) (Y := ((M : Type) ⧸ S)) S.mkQ
    obtain ⟨isoG, hnatG⟩ := exists_tildeΓ_iso RB G
    have htopG : ∀ m : M,
        (ms.map isoG.hom).1.app (op ⊤) ((AlgebraicGeometry.tilde.toOpen M ⊤) m) = m :=
      fun m => (ConcreteCategory.congr_hom (hnatG ⊤) m).trans
        (ConcreteCategory.congr_hom ((ms.obj G).obj.map_id (op ⊤)) m)
    let TQ : (Spec RB).Modules := AlgebraicGeometry.tilde Q
    let q' : G ⟶ TQ := isoG.inv ≫ AlgebraicGeometry.tilde.map mkQhom
    let zGT : G ⟶ TQ := 0
    let piG : SheafOfModules.free (R := Rsh) gen.I ⟶ (G : SheafOfModules.{0} Rsh) := gen.π
    have _ : Epi piG := gen.epi
    have hcomp0 : piG ≫ (q' : (G : SheafOfModules.{0} Rsh) ⟶ (TQ : SheafOfModules.{0} Rsh)) =
        piG ≫ (zGT : (G : SheafOfModules.{0} Rsh) ⟶ (TQ : SheafOfModules.{0} Rsh)) := by
      apply TQ.freeHomEquiv.injective
      ext j W
      have hj : (TQ.freeHomEquiv (piG ≫ q') j).val W = q'.val.app W ((gen.s j).val W) := by
        have hc := SheafOfModules.freeHomEquiv_comp_apply piG q' j
        rw [hc]
        change q'.val.app W ((G.freeHomEquiv (G.freeHomEquiv.symm gen.s) j).val W) = _
        rw [Equiv.apply_symm_apply]
      have h0 : (TQ.freeHomEquiv (piG ≫ zGT) j).val W = 0 := by
        have hc := SheafOfModules.freeHomEquiv_comp_apply piG zGT j
        rw [hc]; rfl
      rw [hj, h0]
      have htop : (ms.map q').1.app (op ⊤) (ej j) = 0 := by
        have h1 : (ms.map q').1.app (op ⊤) (ej j) =
            (AlgebraicGeometry.tilde.toOpen Q ⊤) (S.mkQ (ej j)) := by
          have hiso : isoG.hom ≫ q' = AlgebraicGeometry.tilde.map mkQhom :=
            isoG.hom_inv_id_assoc _
          have hcomp : (ms.map q').1.app (op ⊤)
              ((ms.map isoG.hom).1.app (op ⊤) ((AlgebraicGeometry.tilde.toOpen M ⊤) (ej j))) =
              (ms.map (isoG.hom ≫ q')).1.app (op ⊤)
                ((AlgebraicGeometry.tilde.toOpen M ⊤) (ej j)) := by
            rw [ms.map_comp]; rfl
          exact (congrArg ((ms.map q').1.app (op ⊤)) (htopG (ej j)).symm).trans
            (hcomp.trans ((ConcreteCategory.congr_hom
              (congrArg (fun φ => (ms.map φ).1.app (op ⊤)) hiso)
              ((AlgebraicGeometry.tilde.toOpen M ⊤) (ej j))).trans
              (ConcreteCategory.congr_hom
                (AlgebraicGeometry.tilde.toOpen_map_app mkQhom ⊤) (ej j))))
        have hmkz : S.mkQ (ej j) = 0 :=
          (Submodule.Quotient.mk_eq_zero S).mpr (Submodule.subset_span ⟨j, rfl⟩)
        rw [h1, hmkz, map_zero]
      exact section_map_eq_zero_of_top q' (gen.s j) W htop
    have hq'0 : q' = zGT := (cancel_epi piG).mp hcomp0
    have hmap0 : AlgebraicGeometry.tilde.map mkQhom = 0 :=
      (isoG.hom_inv_id_assoc (AlgebraicGeometry.tilde.map mkQhom)).symm.trans
        ((isoG.hom ≫= hq'0).trans Limits.comp_zero)
    refine le_antisymm le_top fun m _ => (Submodule.Quotient.mk_eq_zero S).mp ?_
    apply (ConcreteCategory.bijective_of_isIso (AlgebraicGeometry.tilde.toOpen Q ⊤)).1
    have htm := (ConcreteCategory.congr_hom
      (AlgebraicGeometry.tilde.toOpen_map_app mkQhom ⊤) m).symm
    refine htm.trans ?_
    rw [hmap0]
    change (ms.map (0 : AlgebraicGeometry.tilde M ⟶ TQ)).1.app (op ⊤)
      ((AlgebraicGeometry.tilde.toOpen M ⊤) m) = _
    rw [map_zero]; rfl
  have _ : Finite gen.I := SheafOfModules.GeneratingSections.IsFiniteType.finite
  classical
  refine ⟨⟨(Set.finite_range ej).toFinset, ?_⟩⟩
  change Submodule.span RB ((Set.finite_range ej).toFinset : Set M) = ⊤
  rw [Set.Finite.coe_toFinset]; exact hS

/-- Localization property for any quasi-coherent module `G` on `Spec RA`: `Γ(G, ⊤) → Γ(G, D(f))`
is `IsLocalizedModule.Away f`. -/
private lemma spec_qc_isLocAway (RA : CommRingCat.{0}) (G : (Spec RA).Modules)
    [SheafOfModules.IsQuasicoherent G] (f : RA) :
    IsLocalizedModule.Away f
      (((AlgebraicGeometry.modulesSpecToSheaf (R := RA)).obj G).obj.map
        (homOfLE (le_top : PrimeSpectrum.basicOpen f ≤ ⊤)).op).hom := by
  let ms := AlgebraicGeometry.modulesSpecToSheaf (R := RA)
  let M : ModuleCat.{0} RA := (ms.obj G).obj.obj (op ⊤)
  obtain ⟨isoG, hnatG⟩ := exists_tildeΓ_iso RA G
  let eBo := (((TopCat.Sheaf.forget (ModuleCat.{0} RA) (Spec RA)).mapIso
    (ms.mapIso isoG)).app (op (PrimeSpectrum.basicOpen f))).toLinearEquiv
  have hcomp : eBo.toLinearMap.comp
      (AlgebraicGeometry.tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom =
      ((ms.obj G).obj.map (homOfLE (le_top : PrimeSpectrum.basicOpen f ≤ ⊤)).op).hom :=
    LinearMap.ext fun m => ConcreteCategory.congr_hom (hnatG (PrimeSpectrum.basicOpen f)) m
  have hL : IsLocalizedModule (Submonoid.powers f)
      (eBo.toLinearMap.comp (AlgebraicGeometry.tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom) :=
    IsLocalizedModule.of_linearEquiv (Submonoid.powers f)
      (AlgebraicGeometry.tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom eBo
  rw [hcomp] at hL; exact hL

/-- If `ι : Spec A ⟶ X` is an open immersion and `F : X.Modules` is coherent, then `F.restrict ι`
has finitely generated global sections over `A`. -/
private lemma spec_restrict_coherent_fg {X : Scheme.{0}} {A : Type} [CommRing A]
    (ι : Spec (CommRingCat.of A) ⟶ X) [IsOpenImmersion ι]
    (F : X.Modules) [SheafOfModules.IsQuasicoherent F] [SheafOfModules.IsFiniteType F] :
    Module.Finite A
      (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A)).obj
        (F.restrict ι)).obj.obj (op ⊤)) := by
  let RA := CommRingCat.of A
  let G : (Spec RA).Modules := F.restrict ι
  let ms := AlgebraicGeometry.modulesSpecToSheaf (R := RA)
  let M : ModuleCat.{0} RA := (ms.obj G).obj.obj (op ⊤)
  obtain ⟨σ, hσ⟩ := SheafOfModules.IsFiniteType.exists_localGeneratorsData (M := F)
  have hlocal : ∀ x : Spec RA, ∃ (f : A) (E : Finset M),
      x ∈ PrimeSpectrum.basicOpen f ∧
      ∀ m : M, ∃ (k : ℕ) (c : M → A), (f ^ k) • m = ∑ e ∈ E, c e • e := fun x => by
    obtain ⟨V, _, hjσ, hix⟩ := σ.coversTop ⊤ (ι.base x) trivial
    obtain ⟨i, ⟨hiV⟩⟩ := (Sieve.mem_ofObjects_iff ..).mp hjσ
    let Wi : X.Opens := σ.X i
    have hxWi : x ∈ ι ⁻¹ᵁ Wi := (leOfHom hiV) hix
    obtain ⟨_, ⟨f, rfl⟩, hxf, hfW⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        hxWi (ι ⁻¹ᵁ Wi).2
    let Af := Localization.Away f
    let jSpec : Spec (CommRingCat.of Af) ⟶ Spec RA :=
      Spec.map (CommRingCat.ofHom (algebraMap A Af))
    have _ : IsOpenImmersion jSpec := IsOpenImmersion.of_isLocalization (S := Af) f
    have hrange : Set.range (jSpec ≫ ι).base ⊆ Set.range Wi.ι.base := by
      rw [Wi.range_ι]
      rintro _ ⟨z, rfl⟩
      apply hfW
      change ¬ f ∈ (jSpec.base z).asIdeal
      intro hfz
      have hunit : IsUnit (algebraMap A Af f) := IsLocalization.Away.algebraMap_isUnit f
      have hzmem : algebraMap A Af f ∈ z.asIdeal := hfz
      exact z.isPrime.ne_top (z.asIdeal.eq_top_of_isUnit_mem hzmem hunit)
    let g : Spec (CommRingCat.of Af) ⟶ Wi.toScheme :=
      IsOpenImmersion.lift Wi.ι (jSpec ≫ ι) hrange
    have hfac : g ≫ Wi.ι = jSpec ≫ ι := IsOpenImmersion.lift_fac Wi.ι (jSpec ≫ ι) hrange
    have hcompOI : IsOpenImmersion (g ≫ Wi.ι) := hfac.symm ▸ inferInstance
    have _ : IsOpenImmersion g := @IsOpenImmersion.of_comp _ _ _ g Wi.ι _ hcompOI
    let RshAf : Sheaf (Opens.grothendieckTopology (Spec (CommRingCat.of Af))) RingCat.{0} :=
      (Spec (CommRingCat.of Af)).ringCatSheaf
    let GF : SheafOfModules.{0} (X.ringCatSheaf.over Wi) ⥤ SheafOfModules.{0} RshAf :=
      (Scheme.Modules.overEquiv Wi).functor ⋙ Scheme.Modules.restrictFunctor g
    let η : SheafOfModules.unit RshAf ≅
        GF.obj (SheafOfModules.unit (X.ringCatSheaf.over Wi)) :=
      (Scheme.Modules.restrictUnitIso g).symm ≪≫
        (Scheme.Modules.restrictFunctor g).mapIso
          ((Scheme.Modules.overFunctorEquiv Wi).app
            (SheafOfModules.unit X.ringCatSheaf) ≪≫ Scheme.Modules.restrictUnitIso Wi.ι).symm
    have hft_i : (σ.generators i).IsFiniteType := hσ.isFiniteType i
    have hpresGF : Limits.PreservesColimitsOfSize.{0, 0} GF :=
      ((Scheme.Modules.overEquiv Wi).toAdjunction.comp
        (Scheme.Modules.restrictAdjunction g)).leftAdjoint_preservesColimits
    let gen0 : (GF.obj (F.over Wi)).GeneratingSections :=
      @SheafOfModules.GeneratingSections.map _ _ _ _ _ _ _ _ _ _ _ _ _
        (σ.generators i) GF hpresGF η
    let isoRestr : GF.obj (F.over Wi) ≅
        (F.restrict (jSpec ≫ ι) : SheafOfModules.{0} RshAf) :=
      (Scheme.Modules.restrictFunctor g).mapIso ((Scheme.Modules.overFunctorEquiv Wi).app F) ≪≫
        (Scheme.Modules.restrictFunctorComp g Wi.ι).symm.app F ≪≫
        (Scheme.Modules.restrictFunctorCongr hfac).app F
    have hepi : Epi isoRestr.hom :=
      ⟨fun _ _ h => (Iso.cancel_iso_hom_left isoRestr _ _).mp h⟩
    let gen1 : (F.restrict (jSpec ≫ ι)).GeneratingSections :=
      @SheafOfModules.GeneratingSections.ofEpi _ _ _ _ _ _ _ _ gen0 isoRestr.hom hepi
    have hft1 : gen1.IsFiniteType := { finite := hft_i.finite }
    let msAf := AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of Af)
    let MAf := (msAf.obj (F.restrict (jSpec ≫ ι))).obj.obj (op ⊤)
    have hfinAf : Module.Finite Af MAf :=
      @spec_finite_of_generatingSections (CommRingCat.of Af)
        (F.restrict (jSpec ≫ ι)) inferInstance gen1 hft1
    let bo : (Spec RA).Opens := PrimeSpectrum.basicOpen f
    have hboEq : (jSpec ≫ ι) ''ᵁ ⊤ = ι ''ᵁ bo := by
      ext y
      constructor
      · rintro ⟨z, _, rfl⟩
        refine ⟨jSpec.base z, ?_, rfl⟩
        exact PrimeSpectrum.localization_away_comap_range Af f ▸ ⟨z, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        obtain ⟨z, rfl⟩ := (PrimeSpectrum.localization_away_comap_range Af f).symm ▸ hw
        exact ⟨z, trivial, rfl⟩
    obtain ⟨sAf, hsAf⟩ := hfinAf.fg_top
    let eAfBo : (MAf : Type) ≃+ ((ms.obj G).obj.obj (op bo) : Type) :=
      (((SheafOfModules.toSheaf X.ringCatSheaf).obj F).obj.mapIso
        (eqToIso hboEq.symm).op).addCommGroupIsoToAddEquiv
    have hjRange : jSpec ''ᵁ ⊤ = bo := by
      ext w
      exact ⟨fun ⟨z, _, hz⟩ => PrimeSpectrum.localization_away_comap_range Af f ▸ ⟨z, hz⟩,
        fun hw => let ⟨z, hz⟩ := (PrimeSpectrum.localization_away_comap_range Af f).symm ▸ hw
          ⟨z, trivial, hz⟩⟩
    let smBo : Γ(Spec RA, bo) → ((ms.obj G).obj.obj (op bo) : Type) →
        ((ms.obj G).obj.obj (op bo) : Type) :=
      fun r z => @HSMul.hSMul ((Spec RA).ringCatSheaf.obj.obj (op bo)) (G.val.obj (op bo)) _
        inferInstance r z
    have heAf_smul : ∀ (b : Af) (v : MAf),
        eAfBo (b • v) =
          smBo ((Spec RA).presheaf.map (eqToHom hjRange.symm).op
            ((jSpec.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of Af)).inv b)))
            (eAfBo v) := fun b v => by
      let rTop : Γ(Spec (CommRingCat.of Af), ⊤) := (Scheme.ΓSpecIso (CommRingCat.of Af)).inv b
      let smX : ∀ W : X.Opens, Γ(X, W) → F.val.obj (op W) → F.val.obj (op W) :=
        fun W r w => @HSMul.hSMul (X.ringCatSheaf.obj.obj (op W)) (F.val.obj (op W)) _
          inferInstance r w
      have h1 : (b • v : MAf) = smX ((jSpec ≫ ι) ''ᵁ ⊤) (((jSpec ≫ ι).appIso ⊤).inv rTop) v := rfl
      rw [h1]
      have hmap : F.val.map (eqToHom hboEq.symm).op
            (smX ((jSpec ≫ ι) ''ᵁ ⊤) (((jSpec ≫ ι).appIso ⊤).inv rTop) v) =
          smX (ι ''ᵁ bo) (X.presheaf.map (eqToHom hboEq.symm).op
            (((jSpec ≫ ι).appIso ⊤).inv rTop)) (F.val.map (eqToHom hboEq.symm).op v) :=
        F.val.map_smul (eqToHom hboEq.symm).op _ v
      refine hmap.trans ?_
      suffices hr : X.presheaf.map (eqToHom hboEq.symm).op (((jSpec ≫ ι).appIso ⊤).inv rTop) =
          (ι.appIso bo).inv ((Spec RA).presheaf.map (eqToHom hjRange.symm).op
            ((jSpec.appIso ⊤).inv rTop)) from congrArg (fun r => smX (ι ''ᵁ bo) r (eAfBo v)) hr
      have hc := ConcreteCategory.congr_hom
        (congrArg Iso.inv (Scheme.Hom.comp_appIso jSpec ι ⊤)) rTop
      have hn := ConcreteCategory.congr_hom
        (ι.appIso_inv_naturality (eqToHom hjRange.symm).op) ((jSpec.appIso ⊤).inv rTop)
      refine (congrArg (X.presheaf.map (eqToHom hboEq.symm).op) hc).trans
        (((ConcreteCategory.congr_hom (X.presheaf.map_comp _ _) _).symm.trans
          (congrArg (fun k : ι ''ᵁ bo ⟶ ι ''ᵁ (jSpec ''ᵁ ⊤) =>
            X.presheaf.map k.op ((ι.appIso (jSpec ''ᵁ ⊤)).inv ((jSpec.appIso ⊤).inv rTop)))
            (Subsingleton.elim _ _))).trans hn.symm)
    let resTop : M →ₗ[A] (ms.obj G).obj.obj (op bo) :=
      ((ms.obj G).obj.map (homOfLE (le_top : bo ≤ ⊤)).op).hom
    have _ : IsLocalizedModule.Away f resTop := spec_qc_isLocAway RA G f
    classical
    have hlifts : ∀ v : sAf, ∃ (k : ℕ) (m : M), (f ^ k) • eAfBo v.1 = resTop m := fun v => by
      obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ :=
        IsLocalizedModule.surj (Submonoid.powers f) resTop (eAfBo v.1)
      exact ⟨k, m, hm⟩
    choose kf mf hmf using hlifts
    refine ⟨f, sAf.attach.image mf, hxf, fun m => ?_⟩
    have hv : eAfBo.symm (resTop m) ∈ Submodule.span Af (sAf : Set MAf) :=
      hsAf.symm ▸ Submodule.mem_top
    obtain ⟨cAf, -, hcAf⟩ := Submodule.mem_span_finset.mp hv
    let bo0 : Opens (PrimeSpectrum A) := PrimeSpectrum.basicOpen f
    let _ : Algebra A ((Spec.structureSheaf A).obj.obj (op bo0)) :=
      StructureSheaf.openAlgebra A (op bo0)
    let cf : MAf → (Spec.structureSheaf A).obj.obj (op bo0) := fun v =>
      (Spec RA).presheaf.map (eqToHom hjRange.symm).op
        ((jSpec.appIso ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of Af)).inv (cAf v)))
    have hcf : (∑ v ∈ sAf, smBo (cf v) (eAfBo v)) = resTop m := by
      have happ := congrArg eAfBo hcAf
      rw [eAfBo.apply_symm_apply, map_sum] at happ
      exact (Finset.sum_congr rfl fun v _ => (heAf_smul (cAf v) v).symm).trans happ
    have _ : IsLocalization.Away f ((Spec.structureSheaf A).obj.obj (op bo0)) :=
      StructureSheaf.IsLocalization.to_basicOpen A f
    let algBo : A →+* (Spec.structureSheaf A).obj.obj (op bo0) :=
      algebraMap A ((Spec.structureSheaf A).obj.obj (op bo0))
    have hcd : ∀ v : sAf, ∃ (d : ℕ) (a : A),
        cf v.1 * algBo (f ^ d) = algBo a := fun v => by
      obtain ⟨⟨a, ⟨_, d, rfl⟩⟩, ha⟩ :=
        @IsLocalization.surj A _ (Submonoid.powers f)
          ((Spec.structureSheaf A).obj.obj (op bo0)) _ _ _ (cf v.1)
      exact ⟨d, a, ha⟩
    choose df af haf using hcd
    let N : ℕ := sAf.attach.sup (fun v => df v + kf v)
    have hsmA : ∀ (a : A) (z : (ms.obj G).obj.obj (op bo)),
        a • z = smBo (algBo a) z := fun _ _ => rfl
    have hsm_mul : ∀ (r₁ r₂ : (Spec.structureSheaf A).obj.obj (op bo0))
        (z : (ms.obj G).obj.obj (op bo)),
        smBo r₁ (smBo r₂ z) = smBo (r₁ * r₂) z := fun r₁ r₂ z => by
      let Rbo := (Spec RA).ringCatSheaf.obj.obj (op bo)
      let Gbo := G.val.obj (op bo)
      exact (@mul_smul Rbo Gbo _ inferInstance (r₁ : Rbo) (r₂ : Rbo) (z : Gbo)).symm
    have heqBo : resTop ((f ^ N) • m) =
        resTop (∑ y ∈ sAf.attach, (af y * f ^ (N - df y - kf y)) • mf y) := by
      rw [map_smul, ← hcf, Finset.smul_sum, ← Finset.sum_attach sAf, map_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hle : df y + kf y ≤ N :=
        Finset.le_sup (f := fun v : sAf => df v + kf v) (Finset.mem_attach sAf y)
      have hsplit : f ^ N = f ^ (N - df y - kf y) * f ^ df y * f ^ kf y := by
        rw [← pow_add, ← pow_add]; congr 1; omega
      have hcomm : (algBo (f ^ (N - df y - kf y)) * algBo (f ^ df y) * algBo (f ^ kf y)) *
            cf y.1 =
          (algBo (f ^ (N - df y - kf y)) * (cf y.1 * algBo (f ^ df y))) * algBo (f ^ kf y) := by
        ring
      rw [hsmA, hsm_mul, hsplit, map_mul, map_mul, hcomm, haf y, ← map_mul, ← hsm_mul,
        ← hsmA, ← hsmA, hmf y, ← map_smul, mul_comm (af y), mul_smul]
    obtain ⟨⟨_, t, rfl⟩, ht⟩ :=
      (IsLocalizedModule.eq_iff_exists (Submonoid.powers f) resTop).mp heqBo
    change (f ^ t) • ((f ^ N) • m) = (f ^ t) • _ at ht
    rw [← mul_smul, ← pow_add, Finset.smul_sum] at ht
    let ccoef : sAf → A := fun y => f ^ t * (af y * f ^ (N - df y - kf y))
    refine ⟨t + N, fun e => ∑ y ∈ sAf.attach.filter (fun y => mf y = e), ccoef y, ht.trans ?_⟩
    have hfib : (∑ e ∈ sAf.attach.image mf,
          (∑ y ∈ sAf.attach.filter (fun y => mf y = e), ccoef y) • e) =
        ∑ e ∈ sAf.attach.image mf,
          ∑ y ∈ sAf.attach.filter (fun y => mf y = e), ccoef y • mf y :=
      Finset.sum_congr rfl fun e _ => (Finset.sum_smul).trans
        (Finset.sum_congr rfl fun y hy => by rw [(Finset.mem_filter.mp hy).2])
    rw [hfib, ← Finset.sum_biUnion fun e₁ _ e₂ _ hne => Finset.disjoint_left.mpr fun _ h₁ h₂ =>
      hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)]
    have hset : (sAf.attach.image mf).biUnion
        (fun e => sAf.attach.filter fun y => mf y = e) = sAf.attach := by
      ext y
      simp only [Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter, Finset.mem_attach,
        true_and]
      exact ⟨fun _ => trivial, fun _ => ⟨mf y, ⟨y, rfl⟩, rfl⟩⟩
    refine Finset.sum_congr hset.symm fun y _ => (mul_smul (f ^ t) _ (mf y)).symm
  choose ff Ef hxf hgen using hlocal
  obtain ⟨pts, hcov⟩ := isCompact_univ.elim_finite_subcover
    (fun x => (PrimeSpectrum.basicOpen (ff x)).1)
    (fun x => (PrimeSpectrum.basicOpen (ff x)).2)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hxf x⟩)
  classical
  refine ⟨⟨pts.biUnion Ef, le_antisymm le_top fun m _ => ?_⟩⟩
  choose km cm hcm using fun x => hgen x m
  have hItop : Ideal.span ((pts.image fun x => ff x ^ km x) : Set A) = ⊤ := by
    by_contra hnt
    obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hnt
    let pt : Spec RA := ⟨P, hPmax.isPrime⟩
    obtain ⟨x, hxpts, hptx⟩ : ∃ x ∈ pts, pt ∈ PrimeSpectrum.basicOpen (ff x) := by
      obtain ⟨x, h1⟩ := Set.mem_iUnion.mp (hcov (Set.mem_univ pt))
      obtain ⟨hx, h2⟩ := Set.mem_iUnion.mp h1
      exact ⟨x, hx, h2⟩
    have hpowP : ff x ^ km x ∈ P :=
      hle (Ideal.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxpts)))
    exact hptx (hPmax.isPrime.mem_of_pow_mem (km x) hpowP)
  have h1 : (1 : A) ∈ (Ideal.span ((pts.image fun x => ff x ^ km x) : Set A) : Submodule A A) := by
    rw [hItop]; exact Submodule.mem_top
  obtain ⟨r, -, hr⟩ := Submodule.mem_span_finset.mp h1
  have hm1 : m = (∑ g ∈ pts.image (fun x => ff x ^ km x), r g • g) • m := by
    rw [hr, one_smul]
  rw [hm1, Finset.sum_smul]
  refine Submodule.sum_mem _ fun g hg => ?_
  obtain ⟨x, hxpts, rfl⟩ := Finset.mem_image.mp hg
  rw [smul_eq_mul, mul_smul, hcm x, Finset.smul_sum]
  exact Submodule.sum_mem _ fun e he => Submodule.smul_mem _ _
    (Submodule.smul_mem _ _ (Submodule.subset_span
      (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨x, hxpts, he⟩))))

private lemma open_iso_inv_image_top {X Y : Scheme.{0}} (U : X.Opens) (e : U.toScheme ≅ Y) :
    (e.inv ≫ U.ι) ''ᵁ ⊤ = U := by
  ext x
  exact ⟨fun ⟨s, _, hs⟩ => hs ▸ (e.inv.base s).2, fun hx =>
    ⟨e.hom.base ⟨x, hx⟩, trivial, by
      change U.ι.base ((e.hom ≫ e.inv).base ⟨x, hx⟩) = x; rw [e.hom_inv_id]; rfl⟩⟩

/-- Identification of `(ι.appIso ⊤).inv` on a basic affine open `D_+(f)` of `Proj 𝒜`. -/
private lemma proj_chart_appIso_inv {S : Type} [CommRing S] {σ : Type} [SetLike σ S]
    [AddSubgroupClass σ S] {𝒜 : ℕ → σ} [GradedRing 𝒜] {f : S} (hf : f ∈ 𝒜 1)
    {A : Type} [CommRing A] (eqv : HomogeneousLocalization.Away 𝒜 f ≃+* A) (a : A) :
    let U := Proj.basicOpen 𝒜 f
    let e : U.toScheme ≅ Spec (CommRingCat.of A) :=
      Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one ≪≫
        Scheme.Spec.mapIso eqv.symm.toCommRingCatIso.op
    let ι : Spec (CommRingCat.of A) ⟶ Proj 𝒜 := e.inv ≫ U.ι
    let rEqv : Γ(Proj 𝒜, U) ≃+* A :=
      (Proj.basicOpenIsoAway 𝒜 f hf zero_lt_one).symm.commRingCatIsoToRingEquiv.trans eqv
    ∀ (hOI : IsOpenImmersion ι),
      (Proj 𝒜).presheaf.map (eqToHom (open_iso_inv_image_top U e).symm).op
        ((@Scheme.Hom.appIso _ _ ι hOI ⊤).inv ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
      rEqv.symm a := by
  intro U e ι rEqv _
  let htop : ι ''ᵁ ⊤ = U := open_iso_inv_image_top U e
  let sA : Γ(Proj 𝒜, U) := Proj.awayToSection 𝒜 f (eqv.symm a)
  have hle : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ ι ⁻¹ᵁ U := fun s _ => by
    change ι.base s ∈ U; rw [← htop]; exact ⟨s, trivial, rfl⟩
  suffices h : ι.appLE U ⊤ hle sA = (Scheme.ΓSpecIso (CommRingCat.of A)).inv a by
    rw [← h]
    have h1 := ConcreteCategory.congr_hom (Scheme.Hom.appLE_appIso_inv ι hle) sA
    exact (congrArg ((Proj 𝒜).presheaf.map (eqToHom htop.symm).op) h1).trans
      ((ConcreteCategory.congr_hom ((Proj 𝒜).presheaf.map_comp _ _) sA).symm.trans
        ((congrArg (fun k : U ⟶ U => (Proj 𝒜).presheaf.map k.op sA)
          (Subsingleton.elim _ (𝟙 U))).trans
          (ConcreteCategory.congr_hom ((Proj 𝒜).presheaf.map_id (op U)) sA)))
  let b := eqv.symm a
  let isoS := Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one
  let φ : CommRingCat.of (HomogeneousLocalization.Away 𝒜 f) ⟶ CommRingCat.of A :=
    CommRingCat.ofHom eqv.toRingHom
  have hι : ι = (Spec.map φ ≫ isoS.inv) ≫ U.ι := by
    dsimp only [ι, e, isoS, φ]; rw [Iso.trans_inv]; rfl
  have hleU : (⊤ : U.toScheme.Opens) ≤ U.ι ⁻¹ᵁ U := fun u _ => u.2
  have hstep1 : U.topIso.inv (Proj.awayToSection 𝒜 f b) =
      isoS.hom.appTop ((Scheme.ΓSpecIso _).inv b) := by
    have hbt : isoS.hom.appTop =
        (Scheme.ΓSpecIso _).hom ≫ Proj.awayToSection 𝒜 f ≫ U.topIso.inv := by
      change (Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).hom.app ⊤ = _
      rw [Proj.basicOpenIsoSpec_hom]
      exact Proj.basicOpenToSpec_app_top 𝒜 f
    rw [hbt]
    change U.topIso.inv (Proj.awayToSection 𝒜 f b) =
      U.topIso.inv (Proj.awayToSection 𝒜 f (((Scheme.ΓSpecIso _).inv ≫ (Scheme.ΓSpecIso _).hom) b))
    rw [Iso.inv_hom_id]; rfl
  have hstep2 : isoS.inv.appTop (U.topIso.inv (Proj.awayToSection 𝒜 f b)) =
      (Scheme.ΓSpecIso _).inv b := by
    rw [hstep1]
    change ((isoS.inv ≫ isoS.hom).appTop) ((Scheme.ΓSpecIso _).inv b) = _
    rw [isoS.inv_hom_id]; rfl
  have hstep3 : (Spec.map φ).appTop ((Scheme.ΓSpecIso _).inv b) =
      (Scheme.ΓSpecIso (CommRingCat.of A)).inv a := by
    have hn := (ConcreteCategory.congr_hom (Scheme.ΓSpecIso_inv_naturality φ) b).symm
    refine hn.trans ?_
    change (Scheme.ΓSpecIso (CommRingCat.of A)).inv (eqv (eqv.symm a)) = _
    rw [eqv.apply_symm_apply]
  have happ : ι.appLE U ⊤ hle sA =
      (Spec.map φ).appTop (isoS.inv.appTop (U.topIso.inv (Proj.awayToSection 𝒜 f b))) := by
    have hUtop : U.ι.appLE U ⊤ hleU = U.topIso.inv := by
      dsimp only [Scheme.Hom.appLE, Scheme.Opens.topIso_inv]
      exact ((Proj 𝒜).presheaf.map_comp _ _).symm.trans
        (congrArg (fun k : U.ι ''ᵁ ⊤ ⟶ U => (Proj 𝒜).presheaf.map k.op) (Subsingleton.elim _ _))
    have hc1 := Scheme.Hom.appLE_comp_appLE (Spec.map φ ≫ isoS.inv) U.ι U ⊤ ⊤ hleU
      (fun _ _ => trivial)
    rw [hUtop] at hc1
    have htopEq : (Spec.map φ ≫ isoS.inv).appLE ⊤ ⊤ (fun _ _ => trivial) =
        isoS.inv.appTop ≫ (Spec.map φ).appTop := by
      let kTop : (⊤ : (Spec (CommRingCat.of A)).Opens) ⟶ (Spec.map φ ≫ isoS.inv) ⁻¹ᵁ ⊤ :=
        homOfLE (fun _ _ => trivial)
      change (Spec.map φ ≫ isoS.inv).app ⊤ ≫ (Spec (CommRingCat.of A)).presheaf.map kTop.op = _
      have hk : kTop.op = 𝟙 (op (⊤ : (Spec (CommRingCat.of A)).Opens)) :=
        congrArg Quiver.Hom.op (Subsingleton.elim kTop (𝟙 ⊤))
      rw [hk]
      exact (congrArg ((Spec.map φ ≫ isoS.inv).app ⊤ ≫ ·)
        ((Spec (CommRingCat.of A)).presheaf.map_id (op ⊤))).trans (Category.comp_id _)
    rw [htopEq] at hc1
    have hcongr : ∀ {g₁ g₂ : Spec (CommRingCat.of A) ⟶ Proj 𝒜} (hg : g₁ = g₂)
        (e₁ : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ g₁ ⁻¹ᵁ U)
        (e₂ : (⊤ : (Spec (CommRingCat.of A)).Opens) ≤ g₂ ⁻¹ᵁ U),
        g₁.appLE U ⊤ e₁ = g₂.appLE U ⊤ e₂ := by rintro _ _ rfl _ _; rfl
    exact (ConcreteCategory.congr_hom (hc1.trans (hcongr hι.symm _ hle))
      (Proj.awayToSection 𝒜 f b)).symm
  rw [happ, hstep2, hstep3]

/-- Image of `D(h)` under the affine chart `Spec A ≅ D_+(f) ↪ Proj 𝒜` when `h = eqv (g / f)`. -/
private lemma proj_chart_basicOpen_image {S : Type} [CommRing S] {σ : Type} [SetLike σ S]
    [AddSubgroupClass σ S] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {f g : S} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hg1 : g ∈ 𝒜 (1 * 1))
    {A : Type} [CommRing A] (eqv : HomogeneousLocalization.Away 𝒜 f ≃+* A)
    {h : A} (hh : eqv (HomogeneousLocalization.Away.mk 𝒜 hf 1 g hg1) = h) :
    let U := Proj.basicOpen 𝒜 f
    let V := Proj.basicOpen 𝒜 g
    let e : U.toScheme ≅ Spec (CommRingCat.of A) :=
      Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one ≪≫
        Scheme.Spec.mapIso eqv.symm.toCommRingCatIso.op
    let ι : Spec (CommRingCat.of A) ⟶ Proj 𝒜 := e.inv ≫ U.ι
    ι ''ᵁ PrimeSpectrum.basicOpen h = U ⊓ V := by
  intro U V e ι
  have hpre : e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen h =
      ⟨U.ι ⁻¹' ((U ⊓ V : (Proj 𝒜).Opens) : Set (Proj 𝒜)),
        (U ⊓ V).2.preimage U.ι.continuous⟩ := by
    ext pt
    change h ∉ (e.hom.base pt).asIdeal ↔ pt.1 ∈ U ∧ pt.1 ∈ V
    rw [and_iff_right pt.2]
    refine not_congr ?_
    let mkfg : HomogeneousLocalization.Away 𝒜 f :=
      HomogeneousLocalization.Away.mk 𝒜 hf 1 g hg1
    have hmk : mkfg = HomogeneousLocalization.Away.isLocalizationElem hf hg := by
      apply HomogeneousLocalization.val_injective
      rw [HomogeneousLocalization.Away.val_mk, HomogeneousLocalization.Away.isLocalizationElem,
        HomogeneousLocalization.Away.val_mk]
      exact congrArg (fun x => Localization.mk x (⟨f ^ 1, 1, rfl⟩ : Submonoid.powers f))
        (pow_one g).symm
    have hiff : h ∈ (e.hom.base pt).asIdeal ↔ mkfg ∈
        ((Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).hom.base pt).asIdeal := by
      have hsymm : eqv.symm h = mkfg := by rw [← hh, eqv.symm_apply_apply]
      change eqv.symm h ∈ ((Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).hom.base pt).asIdeal ↔ _
      rw [hsymm]
    have hpt : mkfg ∈ ((Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).hom.base pt).asIdeal ↔
        (g ∉ pt.1.asHomogeneousIdeal → False) := by
      let pAway : PrimeSpectrum (HomogeneousLocalization.Away 𝒜 f) :=
        (Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).hom.base pt
      have hstalk := Proj.awayι_preimage_basicOpen (𝒜 := 𝒜) hf zero_lt_one hg zero_lt_one
      have h1 : mkfg ∉ pAway.asIdeal ↔
          pAway ∈ (Proj.awayι 𝒜 f hf zero_lt_one) ⁻¹ᵁ V := by
        have hmem1 : (mkfg ∉ pAway.asIdeal) = (pAway ∈ PrimeSpectrum.basicOpen mkfg) := rfl
        have hmem2 : pAway ∈ PrimeSpectrum.basicOpen mkfg ↔
            pAway ∈ (Proj.awayι 𝒜 f hf zero_lt_one) ⁻¹ᵁ V := by
          rw [hmk, ← hstalk]; rfl
        exact (Iff.of_eq hmem1).trans hmem2
      have h2 : pAway ∈ (Proj.awayι 𝒜 f hf zero_lt_one) ⁻¹ᵁ V ↔ pt.1 ∈ V := by
        change U.ι.base (((Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).hom ≫
          (Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one).inv).base pt) ∈ V ↔ pt.1 ∈ V
        rw [Iso.hom_inv_id]; rfl
      have h3 : mkfg ∉ pAway.asIdeal ↔ pt.1 ∈ V := h1.trans h2
      exact ⟨fun hm hnv => h3.mpr hnv hm, fun hfn => Classical.byContradiction (hfn ∘ h3.mp)⟩
    exact hiff.trans ⟨fun hm => Classical.byContradiction (hpt.mp hm),
      fun hgmem => hpt.mpr fun hng => hng hgmem⟩
  ext x
  constructor
  · rintro ⟨s, hs, rfl⟩
    have hmem : e.inv.base s ∈ e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen h := by
      have heq : (e.inv ≫ e.hom).base s = s := by rw [e.inv_hom_id]; rfl
      show e.hom.base (e.inv.base s) ∈ PrimeSpectrum.basicOpen h
      exact heq.symm ▸ hs
    rw [hpre] at hmem; exact hmem
  · intro hx
    have hmem : (⟨x, hx.1⟩ : U) ∈ e.hom ⁻¹ᵁ PrimeSpectrum.basicOpen h := by
      rw [hpre]; exact hx
    refine ⟨e.hom.base ⟨x, hx.1⟩, hmem, ?_⟩
    change U.ι.base ((e.hom ≫ e.inv).base ⟨x, hx.1⟩) = x
    rw [e.hom_inv_id]; rfl

/-- Packaged basic affine chart isomorphism `D_+(f) ≅ Spec A` with overlap and `appIso` data. -/
private lemma exists_proj_chart_iso {S : Type} [CommRing S] {σ : Type} [SetLike σ S]
    [AddSubgroupClass σ S] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {f g : S} (hf : f ∈ 𝒜 1) (hg : g ∈ 𝒜 1) (hg1 : g ∈ 𝒜 (1 * 1))
    {A : Type} [CommRing A] (eqv : HomogeneousLocalization.Away 𝒜 f ≃+* A)
    {h : A} (hh : eqv (HomogeneousLocalization.Away.mk 𝒜 hf 1 g hg1) = h) :
    let U := Proj.basicOpen 𝒜 f
    let rEqv : Γ(Proj 𝒜, U) ≃+* A :=
      (Proj.basicOpenIsoAway 𝒜 f hf zero_lt_one).symm.commRingCatIsoToRingEquiv.trans eqv
    ∃ (e : U.toScheme ≅ Spec (CommRingCat.of A)) (hOI : IsOpenImmersion (e.inv ≫ U.ι)),
      (e.inv ≫ U.ι) ''ᵁ PrimeSpectrum.basicOpen h = U ⊓ Proj.basicOpen 𝒜 g ∧
      ∀ a : A, (Proj 𝒜).presheaf.map (eqToHom (open_iso_inv_image_top U e).symm).op
        ((@Scheme.Hom.appIso _ _ (e.inv ≫ U.ι) hOI ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of A)).inv a)) =
        rEqv.symm a :=
  ⟨Proj.basicOpenIsoSpec 𝒜 f hf zero_lt_one ≪≫
      Scheme.Spec.mapIso eqv.symm.toCommRingCatIso.op,
    inferInstance,
    proj_chart_basicOpen_image hf hg hg1 eqv hh,
    fun a => proj_chart_appIso_inv hf eqv a inferInstance⟩

/-- Generic two-chart coherent-module finite generation and localization transport. -/
private lemma coherent_chart_data_of_datum (D : TwoChartDatum)
    (e0 : D.V0.toScheme ≅ Spec (CommRingCat.of A0))
    (hOI0 : IsOpenImmersion (e0.inv ≫ D.V0.ι))
    (e2 : D.V2.toScheme ≅ Spec (CommRingCat.of (Polynomial K)))
    (hOI2 : IsOpenImmersion (e2.inv ≫ D.V2.ι))
    (r0 : Γ(D.X, D.V0) ≃+* A0) (r2 : Γ(D.X, D.V2) ≃+* Polynomial K)
    (r02 : Γ(D.X, dU02 D) ≃+* L0)
    (hbo0 : (e0.inv ≫ D.V0.ι) ''ᵁ PrimeSpectrum.basicOpen w3A0 = dU02 D)
    (hbo2 : (e2.inv ≫ D.V2.ι) ''ᵁ PrimeSpectrum.basicOpen (Polynomial.X ^ 3 : Polynomial K) =
      dU02 D)
    (happ0 : ∀ a : A0,
      D.X.presheaf.map (eqToHom (open_iso_inv_image_top D.V0 e0).symm).op
        ((@Scheme.Hom.appIso _ _ (e0.inv ≫ D.V0.ι) hOI0 ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of A0)).inv a)) =
      r0.symm a)
    (happ2 : ∀ q : Polynomial K,
      D.X.presheaf.map (eqToHom (open_iso_inv_image_top D.V2 e2).symm).op
        ((@Scheme.Hom.appIso _ _ (e2.inv ≫ D.V2.ι) hOI2 ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv q)) =
      r2.symm q)
    (hres0 : ∀ s : Γ(D.X, D.V0),
      r02 (D.X.presheaf.map (homOfLE (u02_le0 D)).op s) = (r0 s : L0))
    (hres2 : ∀ s : Γ(D.X, D.V2),
      r02 (D.X.presheaf.map (homOfLE (u02_le2 D)).op s) = emb2 (r2 s))
    (F : D.X.Modules) (hF : IsCoherentModule F) :
    (∃ E : Finset Γ(F, D.V0), ∀ m : Γ(F, D.V0), ∃ c : Γ(F, D.V0) → A0,
      m = ∑ e ∈ E, msmul (D := D) (r0.symm (c e)) e) ∧
    (∀ z : Γ(F, dU02 D), ∃ (k : ℕ) (m : Γ(F, D.V0)),
      msmul (D := D) (r02.symm ((w3A0 : L0) ^ k)) z = mres D F (homOfLE (u02_le0 D)) m) ∧
    (∀ z : Γ(F, dU02 D), ∃ (k : ℕ) (m : Γ(F, D.V2)),
      msmul (D := D) (r02.symm (emb2 (Polynomial.X ^ k))) z =
        mres D F (homOfLE (u02_le2 D)) m) := by
  let ι0 : Spec (CommRingCat.of A0) ⟶ D.X := e0.inv ≫ D.V0.ι
  let ι2 : Spec (CommRingCat.of (Polynomial K)) ⟶ D.X := e2.inv ≫ D.V2.ι
  have htop0 : ι0 ''ᵁ ⊤ = D.V0 := open_iso_inv_image_top D.V0 e0
  have htop2 : ι2 ''ᵁ ⊤ = D.V2 := open_iso_inv_image_top D.V2 e2
  let GA0 : (Spec (CommRingCat.of A0)).Modules := F.restrict ι0
  let GP : (Spec (CommRingCat.of (Polynomial K))).Modules := F.restrict ι2
  have hfg0 := @spec_restrict_coherent_fg D.X A0 _ ι0 inferInstance F hF.1 hF.2
  obtain ⟨E0, hE0⟩ := hfg0.fg_top
  have hloc0 := @spec_qc_isLocAway (CommRingCat.of A0) GA0
    (@Scheme.Modules.isQuasicoherent_restrictFunctor _ _ ι0 _ F hF.1) w3A0
  have hloc2 := @spec_qc_isLocAway (CommRingCat.of (Polynomial K)) GP
    (@Scheme.Modules.isQuasicoherent_restrictFunctor _ _ ι2 _ F hF.1)
    (Polynomial.X ^ 3 : Polynomial K)
  let abF := ((SheafOfModules.toSheaf D.X.ringCatSheaf).obj F).obj
  let iTop0 : (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A0)).obj
      GA0).obj.obj (op ⊤)) ≃+ Γ(F, D.V0) :=
    (abF.mapIso (eqToIso htop0.symm).op).addCommGroupIsoToAddEquiv
  let iBo0 : ((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A0)).obj GA0).obj.obj
      (op (PrimeSpectrum.basicOpen w3A0)) ≃+ Γ(F, dU02 D) :=
    (abF.mapIso (eqToIso hbo0.symm).op).addCommGroupIsoToAddEquiv
  let iTop2 : (((AlgebraicGeometry.modulesSpecToSheaf
      (R := CommRingCat.of (Polynomial K))).obj GP).obj.obj (op ⊤)) ≃+ Γ(F, D.V2) :=
    (abF.mapIso (eqToIso htop2.symm).op).addCommGroupIsoToAddEquiv
  let iBo2 : ((AlgebraicGeometry.modulesSpecToSheaf
      (R := CommRingCat.of (Polynomial K))).obj GP).obj.obj
      (op (PrimeSpectrum.basicOpen (Polynomial.X ^ 3 : Polynomial K))) ≃+ Γ(F, dU02 D) :=
    (abF.mapIso (eqToIso hbo2.symm).op).addCommGroupIsoToAddEquiv
  have hsm0 : ∀ (a : A0) (m : _),
      iTop0 (a • m) = msmul (D := D) (r0.symm a) (iTop0 m) := fun a m => by
    have hdef : iTop0 (a • m) = mres D F (eqToHom htop0.symm)
        (msmul (D := D) ((ι0.appIso ⊤).inv
          ((Scheme.ΓSpecIso (CommRingCat.of A0)).inv a)) m) := rfl
    exact hdef.trans ((mres_msmul D F (eqToHom htop0.symm) _ m).trans
      (congrArg (fun r => msmul (D := D) r (iTop0 m)) (happ0 a)))
  have hsm02 : ∀ (a : A0) (z : _),
      iBo0 (a • z) = msmul (D := D) (r02.symm (a : L0)) (iBo0 z) := fun a z => by
    let boA := PrimeSpectrum.basicOpen w3A0
    let aBo : Γ(Spec (CommRingCat.of A0), boA) :=
      (Spec (CommRingCat.of A0)).presheaf.map (homOfLE (le_top : boA ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of A0)).inv a)
    have hdef : iBo0 (a • z) = mres D F (eqToHom hbo0.symm)
        (msmul (D := D) ((ι0.appIso boA).inv aBo) z) := rfl
    refine hdef.trans ((mres_msmul D F (eqToHom hbo0.symm) _ z).trans
      (congrArg (fun r => msmul (D := D) r (iBo0 z)) ?_))
    have hr : D.X.presheaf.map (eqToHom hbo0.symm).op ((ι0.appIso boA).inv aBo) =
        D.X.presheaf.map (homOfLE (u02_le0 D)).op (r0.symm a) := by
      rw [← happ0 a]
      have hnat := ConcreteCategory.congr_hom
        (ι0.appIso_inv_naturality (homOfLE (le_top : boA ≤ ⊤)).op)
        ((Scheme.ΓSpecIso (CommRingCat.of A0)).inv a)
      exact ((congrArg (D.X.presheaf.map (eqToHom hbo0.symm).op) hnat).trans
        ((rmap_comp D _ _ _).trans (rmap_eq D _ _ _))).trans
        (rmap_comp D _ _ _).symm
    refine hr.trans (r02.injective ?_)
    exact (hres0 (r0.symm a)).trans
      ((congrArg Subtype.val (r0.apply_symm_apply a)).trans
        (r02.apply_symm_apply (a : L0)).symm)
  have hsm2 : ∀ (q : Polynomial K) (z : _),
      iBo2 (q • z) = msmul (D := D) (r02.symm (emb2 q)) (iBo2 z) := fun q z => by
    let boP := PrimeSpectrum.basicOpen (Polynomial.X ^ 3 : Polynomial K)
    let qBo : Γ(Spec (CommRingCat.of (Polynomial K)), boP) :=
      (Spec (CommRingCat.of (Polynomial K))).presheaf.map (homOfLE (le_top : boP ≤ ⊤)).op
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv q)
    have hdef : iBo2 (q • z) = mres D F (eqToHom hbo2.symm)
        (msmul (D := D) ((ι2.appIso boP).inv qBo) z) := rfl
    refine hdef.trans ((mres_msmul D F (eqToHom hbo2.symm) _ z).trans
      (congrArg (fun r => msmul (D := D) r (iBo2 z)) ?_))
    have hr : D.X.presheaf.map (eqToHom hbo2.symm).op ((ι2.appIso boP).inv qBo) =
        D.X.presheaf.map (homOfLE (u02_le2 D)).op (r2.symm q) := by
      rw [← happ2 q]
      have hnat := ConcreteCategory.congr_hom
        (ι2.appIso_inv_naturality (homOfLE (le_top : boP ≤ ⊤)).op)
        ((Scheme.ΓSpecIso (CommRingCat.of (Polynomial K))).inv q)
      exact ((congrArg (D.X.presheaf.map (eqToHom hbo2.symm).op) hnat).trans
        ((rmap_comp D _ _ _).trans (rmap_eq D _ _ _))).trans
        (rmap_comp D _ _ _).symm
    refine hr.trans (r02.injective ?_)
    exact (hres2 (r2.symm q)).trans
      ((congrArg emb2 (r2.apply_symm_apply q)).trans
        (r02.apply_symm_apply (emb2 q)).symm)
  refine ⟨?_, ?_, ?_⟩
  · classical
    refine ⟨E0.image iTop0, fun m => ?_⟩
    have hm : iTop0.symm m ∈ Submodule.span A0 (E0 : Set _) := hE0.symm ▸ Submodule.mem_top
    obtain ⟨c, -, hc⟩ := Submodule.mem_span_finset.mp hm
    refine ⟨fun u => if iTop0.symm u ∈ E0 then c (iTop0.symm u) else 0, ?_⟩
    have happ := congrArg iTop0 hc.symm
    rw [iTop0.apply_symm_apply, map_sum] at happ
    rw [happ, Finset.sum_image (fun _ _ _ _ h => iTop0.injective h)]
    refine Finset.sum_congr rfl fun e he => ?_
    have hcond : (if iTop0.symm (iTop0 e) ∈ E0 then c (iTop0.symm (iTop0 e)) else 0) = c e := by
      rw [iTop0.symm_apply_apply, if_pos he]
    exact (hsm0 (c e) e).trans (congrArg (fun a => msmul (D := D) (r0.symm a) _) hcond.symm)
  · intro z
    let resMap0 := (((AlgebraicGeometry.modulesSpecToSheaf (R := CommRingCat.of A0)).obj
      GA0).obj.map (homOfLE (le_top : PrimeSpectrum.basicOpen w3A0 ≤ ⊤)).op).hom
    have _ : IsLocalizedModule.Away w3A0 resMap0 := hloc0
    obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ :=
      IsLocalizedModule.surj (Submonoid.powers w3A0) resMap0 (iBo0.symm z)
    have h1 : iBo0 ((w3A0 ^ k) • iBo0.symm z) = iBo0 (resMap0 m) := congrArg iBo0 hm
    rw [hsm02, iBo0.apply_symm_apply, SubmonoidClass.coe_pow] at h1
    refine ⟨k, iTop0 m, h1.trans ?_⟩
    exact (fmap_comp D F _ _ m).trans
      ((fmap_eq D F _ _ m).trans (fmap_comp D F _ _ m).symm)
  · intro z
    let resMap2 := (((AlgebraicGeometry.modulesSpecToSheaf
      (R := CommRingCat.of (Polynomial K))).obj GP).obj.map
      (homOfLE (le_top :
        PrimeSpectrum.basicOpen (Polynomial.X ^ 3 : Polynomial K) ≤ ⊤)).op).hom
    have _ : IsLocalizedModule.Away (Polynomial.X ^ 3 : Polynomial K) resMap2 := hloc2
    obtain ⟨⟨m, ⟨_, k, rfl⟩⟩, hm⟩ :=
      IsLocalizedModule.surj (Submonoid.powers (Polynomial.X ^ 3 : Polynomial K))
        resMap2 (iBo2.symm z)
    have h1 : iBo2 (((Polynomial.X ^ 3 : Polynomial K) ^ k) • iBo2.symm z) = iBo2 (resMap2 m) :=
      congrArg iBo2 hm
    rw [hsm2, iBo2.apply_symm_apply, ← pow_mul] at h1
    refine ⟨3 * k, iTop2 m, h1.trans ?_⟩
    let jbo2 : ι2 ''ᵁ PrimeSpectrum.basicOpen (Polynomial.X ^ 3 : Polynomial K) ⟶ ι2 ''ᵁ ⊤ :=
      homOfLE (fun _ ⟨s, _, hs⟩ => ⟨s, trivial, hs⟩)
    exact (fmap_comp D F jbo2 (eqToHom hbo2.symm) m).trans
      ((fmap_eq D F (eqToHom hbo2.symm ≫ jbo2)
        (homOfLE (u02_le2 D) ≫ eqToHom htop2.symm) m).trans
        (fmap_comp D F (eqToHom htop2.symm) (homOfLE (u02_le2 D)) m).symm)

/-- Generic `σ = id` ampleness of `lineBundle D 1` on a cuspidal-cubic `TwoChartDatum`. -/
private lemma msmul_sum (D : TwoChartDatum) (F : D.X.Modules) {V : D.X.Opens} {ι : Type}
    (s : Finset ι) (f : ι → F.val.obj (op V)) (r : Γ(D.X, V)) :
    msmul (D := D) r (∑ a ∈ s, f a) = ∑ a ∈ s, msmul (D := D) r (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact msmul_zero D F r
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (msmul_add D F r _ _).trans (congrArg _ ih)

private lemma mres_sum (D : TwoChartDatum) (F : D.X.Modules) {V₁ V₂ : D.X.Opens} (i : V₂ ⟶ V₁)
    {ι : Type} (s : Finset ι) (f : ι → F.val.obj (op V₁)) :
    mres D F i (∑ a ∈ s, f a) = ∑ a ∈ s, mres D F i (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact mres_zero D F i
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]; exact (mres_add D F i _ _).trans (congrArg _ ih)

private lemma msmul_neg_left (D : TwoChartDatum) (F : D.X.Modules) {V : D.X.Opens}
    (r : Γ(D.X, V)) (x : F.val.obj (op V)) :
    msmul (D := D) (-r) x = -msmul (D := D) r x := by
  apply add_left_cancel (a := msmul (D := D) r x)
  rw [add_neg_cancel]
  exact (add_msmul D F r (-r) x).symm.trans
    ((congrArg (fun u => msmul (D := D) u x) (add_neg_cancel r)).trans
      (zero_smul (D.X.ringCatSheaf.obj.obj (op V)) x))

private lemma isSigmaAmple_of_datum (D : TwoChartDatum)
    (r0 : Γ(D.X, D.V0) ≃+* A0) (r2 : Γ(D.X, D.V2) ≃+* Polynomial K)
    (r02 : Γ(D.X, dU02 D) ≃+* L0)
    (hres0 : ∀ s : Γ(D.X, D.V0),
      r02 (D.X.presheaf.map (homOfLE (u02_le0 D)).op s) = (r0 s : L0))
    (hres2 : ∀ s : Γ(D.X, D.V2),
      r02 (D.X.presheaf.map (homOfLE (u02_le2 D)).op s) = emb2 (r2 s))
    (hu : ∀ d : ℤ, D.u d = r02.symm (LaurentPolynomial.T d))
    (hcharts : ∀ (G : D.X.Modules) [SheafOfModules.IsQuasicoherent G] (n : ℕ),
      Subsingleton (((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G).H' (n + 1) D.V0) ∧
      Subsingleton (((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G).H' (n + 1) D.V2) ∧
      Subsingleton (((SheafOfModules.toSheaf D.X.ringCatSheaf).obj G).H' (n + 1) (dU02 D)))
    (hdata : ∀ (F : D.X.Modules), IsCoherentModule F →
      (∃ E : Finset Γ(F, D.V0), ∀ m : Γ(F, D.V0), ∃ c : Γ(F, D.V0) → A0,
        m = ∑ e ∈ E, msmul (D := D) (r0.symm (c e)) e) ∧
      (∀ z : Γ(F, dU02 D), ∃ (k : ℕ) (m : Γ(F, D.V0)),
        msmul (D := D) (r02.symm ((w3A0 : L0) ^ k)) z = mres D F (homOfLE (u02_le0 D)) m) ∧
      (∀ z : Γ(F, dU02 D), ∃ (k : ℕ) (m : Γ(F, D.V2)),
        msmul (D := D) (r02.symm (emb2 (Polynomial.X ^ k))) z =
          mres D F (homOfLE (u02_le2 D)) m)) :
    IsSigmaAmple (Iso.refl D.X) (lineBundle D 1) := by
  intro F hF
  obtain ⟨⟨E, hE⟩, hloc0, hloc2⟩ := hdata F hF
  let res0 : Γ(F, D.V0) → Γ(F, dU02 D) := mres D F (homOfLE (u02_le0 D))
  let res2 : Γ(F, D.V2) → Γ(F, dU02 D) := mres D F (homOfLE (u02_le2 D))
  let sub02 : Γ(F, dU02 D) → Γ(F, dU02 D) → Γ(F, dU02 D) := (· - ·)
  choose ke m2e hke using fun e : Γ(F, D.V0) => hloc2 (res0 e)
  let K0 : ℕ := E.sup ke
  refine ⟨K0 + 1, fun m hm q hq => ?_⟩
  let isoG : moduleTensor F (twistedPow (Iso.refl D.X) (lineBundle D 1) m) ≅
      twistModule D F (m : ℤ) :=
    moduleTensorIso (Iso.refl F) (twistedPowIso D m) ≪≫ twistTensorIso D F (m : ℤ)
  have hqcT : SheafOfModules.IsQuasicoherent (twistModule D F (m : ℤ)) :=
    @isQuasicoherent_twistModule D F hF.1 (m : ℤ)
  have hsub : Subsingleton (Sheaf.H.{0}
      ((SheafOfModules.toSheaf D.X.ringCatSheaf).obj (twistModule D F (m : ℤ))) q) := by
    refine @subsingleton_H_CCurve_qc D hcharts (twistModule D F (m : ℤ)) hqcT
      (twistModule_cech_surj D F (m : ℤ) ?_) q hq
    intro z
    have he_split : ∀ e ∈ E, ∀ p : L0, ∃ (s₀ : Γ(F, D.V0)) (s₂ : Γ(F, D.V2)),
        sub02 (res0 s₀) (msmul (D := D) (D.u (m : ℤ)) (res2 s₂)) =
          msmul (D := D) (r02.symm p) (res0 e) := fun e he p => by
      let pHi : L0 := ∑ d ∈ (lcf p).support.filter (fun d => 2 ≤ d),
        LaurentPolynomial.C ((lcf p) d) * LaurentPolynomial.T d
      have hpHi : pHi ∈ A0Sub := fun k hk => Or.inr <| by
        have hsum : (lcf pHi) k = ∑ d ∈ (lcf p).support.filter (fun d => 2 ≤ d),
            (lcf (LaurentPolynomial.C ((lcf p) d) * LaurentPolynomial.T d)) k := by
          dsimp only [pHi]
          induction ((lcf p).support.filter (fun d => 2 ≤ d)) using Finset.cons_induction with
          | empty => simp
          | cons a s _ ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih]; rfl
        rw [hsum] at hk
        obtain ⟨d, hd, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
        rw [single_T_apply] at hne
        split_ifs at hne with hdk
        · exact hdk ▸ (Finset.mem_filter.mp hd).2
        · exact absurd rfl hne
      let qLo : Polynomial K := ∑ d ∈ (lcf p).support.filter (fun d => ¬ 2 ≤ d),
        Polynomial.C (-(lcf p) d) * Polynomial.X ^ ((m : ℤ) - d - (ke e : ℤ)).toNat
      have hke_le : ke e ≤ K0 := Finset.le_sup he
      refine ⟨msmul (D := D) (r0.symm ⟨pHi, hpHi⟩) e,
        msmul (D := D) (r2.symm qLo) (m2e e), ?_⟩
      have h1 : res0 (msmul (D := D) (r0.symm ⟨pHi, hpHi⟩) e) =
          msmul (D := D) (r02.symm pHi) (res0 e) := by
        refine (mres_msmul D F (homOfLE (u02_le0 D)) _ e).trans ?_
        refine congrArg (fun r => msmul (D := D) r (res0 e)) (r02.injective ?_)
        refine (hres0 (r0.symm ⟨pHi, hpHi⟩)).trans ?_
        rw [r0.apply_symm_apply, r02.apply_symm_apply]
      let pLo : L0 := ∑ d ∈ (lcf p).support.filter (fun d => ¬ 2 ≤ d),
        LaurentPolynomial.C ((lcf p) d) * LaurentPolynomial.T d
      have h2 : msmul (D := D) (D.u (m : ℤ))
            (res2 (msmul (D := D) (r2.symm qLo) (m2e e))) =
          msmul (D := D) (r02.symm (-pLo)) (res0 e) := by
        let rq : Γ(D.X, dU02 D) := D.X.presheaf.map (homOfLE (u02_le2 D)).op (r2.symm qLo)
        have hr2 : res2 (msmul (D := D) (r2.symm qLo) (m2e e)) =
            msmul (D := D) rq (res2 (m2e e)) :=
          mres_msmul D F (homOfLE (u02_le2 D)) (r2.symm qLo) (m2e e)
        have hstep : msmul (D := D) (D.u (m : ℤ))
              (res2 (msmul (D := D) (r2.symm qLo) (m2e e))) =
            msmul (D := D)
              ((D.u (m : ℤ) * rq) * r02.symm (emb2 (Polynomial.X ^ ke e))) (res0 e) := by
          have hres2e : res2 (m2e e) =
              msmul (D := D) (r02.symm (emb2 (Polynomial.X ^ ke e))) (res0 e) := (hke e).symm
          rw [hr2, hres2e]
          exact (msmul_mul D F (D.u (m : ℤ)) rq _).symm.trans
            (msmul_mul D F (D.u (m : ℤ) * rq) _ (res0 e)).symm
        rw [hstep]
        refine congrArg (fun r => msmul (D := D) r (res0 e)) (r02.injective ?_)
        have hrq : r02 rq = emb2 qLo :=
          (hres2 (r2.symm qLo)).trans (congrArg emb2 (r2.apply_symm_apply qLo))
        rw [map_mul, map_mul, hu (m : ℤ), r02.apply_symm_apply, hrq,
          r02.apply_symm_apply, r02.apply_symm_apply]
        simp only [qLo, pLo, map_sum, map_mul, map_neg, emb2_C, emb2_X_pow, Finset.mul_sum,
          Finset.sum_mul, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d hd => ?_
        have hd1 : d ≤ 1 := by have hnd := (Finset.mem_filter.mp hd).2; omega
        simp only [neg_mul, mul_neg, neg_inj]
        rw [mul_left_comm (LaurentPolynomial.T (m : ℤ)), mul_assoc, ← LaurentPolynomial.T_add,
          ← LaurentPolynomial.T_add]
        exact congrArg (fun k => _ * LaurentPolynomial.T k) (by omega)
      dsimp only [sub02]
      have hneg : msmul (D := D) (r02.symm (-pLo)) (res0 e) =
          -msmul (D := D) (r02.symm pLo) (res0 e) := by
        rw [map_neg]; exact msmul_neg_left D F (r02.symm pLo) (res0 e)
      rw [h1, h2, hneg]
      refine (sub_neg_eq_add (a := msmul (D := D) (r02.symm pHi) (res0 e))
        (b := msmul (D := D) (r02.symm pLo) (res0 e))).trans
        ((add_msmul D F _ _ (res0 e)).symm.trans
          ((congrArg (fun r => msmul (D := D) r (res0 e))
            (map_add r02.symm pHi pLo).symm).trans ?_))
      refine congrArg (fun r => msmul (D := D) (r02.symm r) (res0 e)) ?_
      dsimp only [pHi, pLo]
      rw [Finset.sum_filter_add_sum_filter_not]
      exact (L0_as_sum p).symm
    obtain ⟨k, m0, hk⟩ := hloc0 z
    obtain ⟨c, hc⟩ := hE m0
    have hz : z = ∑ e ∈ E, msmul (D := D)
        (r02.symm ((c e : L0) * LaurentPolynomial.T (-(3 * (k : ℤ))))) (res0 e) := by
      let tinv : Γ(D.X, dU02 D) := r02.symm (LaurentPolynomial.T (-(3 * (k : ℤ))))
      have hprod : tinv * r02.symm ((w3A0 : L0) ^ k) = 1 := by
        rw [← map_mul, show (w3A0 : L0) = LaurentPolynomial.T 3 from rfl, T_pow_eq,
          ← LaurentPolynomial.T_add, show -(3 * (k : ℤ)) + (k : ℤ) * 3 = 0 by ring,
          LaurentPolynomial.T_zero, map_one]
      have hlhs : msmul (D := D) tinv (msmul (D := D) (r02.symm ((w3A0 : L0) ^ k)) z) = z :=
        (msmul_mul D F tinv _ z).symm.trans
          ((congrArg (fun r => msmul (D := D) r z) hprod).trans (msmul_one D F z))
      refine hlhs.symm.trans ((congrArg (msmul (D := D) tinv) hk).trans ?_)
      rw [hc]
      refine (congrArg (msmul (D := D) tinv) (mres_sum D F (homOfLE (u02_le0 D)) E _)).trans
        ((msmul_sum D F E _ tinv).trans (Finset.sum_congr rfl fun e _ => ?_))
      refine (congrArg (msmul (D := D) tinv)
        (mres_msmul D F (homOfLE (u02_le0 D)) (r0.symm (c e)) e)).trans
        ((msmul_mul D F tinv _ (res0 e)).symm.trans ?_)
      let rc : Γ(D.X, dU02 D) := D.X.presheaf.map (homOfLE (u02_le0 D)).op (r0.symm (c e))
      have hrc : r02 rc = (c e : L0) :=
        (hres0 (r0.symm (c e))).trans (congrArg Subtype.val (r0.apply_symm_apply (c e)))
      have hrm : r02 (tinv * rc) =
          r02 (r02.symm ((c e : L0) * LaurentPolynomial.T (-(3 * (k : ℤ))))) := by
        rw [map_mul, r02.apply_symm_apply, hrc, r02.apply_symm_apply, mul_comm]
      exact congrArg (fun r => msmul (D := D) r (res0 e)) (r02.injective hrm)
    choose s0f s2f hsf using fun e : E =>
      he_split e.1 e.2 ((c e.1 : L0) * LaurentPolynomial.T (-(3 * (k : ℤ))))
    refine ⟨∑ e ∈ E.attach, s0f e, ∑ e ∈ E.attach, s2f e, ?_⟩
    show sub02 (res0 (∑ e ∈ E.attach, s0f e))
      (msmul (D := D) (D.u (m : ℤ)) (res2 (∑ e ∈ E.attach, s2f e))) = z
    have hr0s : res0 (∑ e ∈ E.attach, s0f e) = ∑ e ∈ E.attach, res0 (s0f e) :=
      mres_sum D F (homOfLE (u02_le0 D)) E.attach s0f
    have hr2s : msmul (D := D) (D.u (m : ℤ)) (res2 (∑ e ∈ E.attach, s2f e)) =
        ∑ e ∈ E.attach, msmul (D := D) (D.u (m : ℤ)) (res2 (s2f e)) :=
      (congrArg (msmul (D := D) (D.u (m : ℤ)))
        (mres_sum D F (homOfLE (u02_le2 D)) E.attach s2f)).trans
        (msmul_sum D F E.attach _ (D.u (m : ℤ)))
    have hdiff : sub02 (∑ e ∈ E.attach, res0 (s0f e))
        (∑ e ∈ E.attach, msmul (D := D) (D.u (m : ℤ)) (res2 (s2f e))) =
        ∑ e ∈ E.attach, sub02 (res0 (s0f e)) (msmul (D := D) (D.u (m : ℤ)) (res2 (s2f e))) :=
      (Finset.sum_sub_distrib (s := E.attach) _ _).symm
    have hsum_eq : ∑ e ∈ E.attach, sub02 (res0 (s0f e))
          (msmul (D := D) (D.u (m : ℤ)) (res2 (s2f e))) = z :=
      (Finset.sum_congr rfl fun e _ => hsf e).trans
        ((Finset.sum_attach E fun e => msmul (D := D)
          (r02.symm ((c e : L0) * LaurentPolynomial.T (-(3 * (k : ℤ)))))
          (res0 e)).trans hz.symm)
    rw [hr0s, hr2s]; exact hdiff.trans hsum_eq
  let eAb := (SheafOfModules.toSheaf D.X.ringCatSheaf).mapIso isoG
  refine Subsingleton.intro fun x y => ?_
  have h1 : Sheaf.H.map eAb.hom q x = Sheaf.H.map eAb.hom q y := hsub.elim _ _
  have h2 := congrArg (Sheaf.H.map eAb.inv q) h1
  simpa only [← Sheaf.H.map_comp_apply, eAb.hom_inv_id, Sheaf.H.map_id_apply] using h2

private lemma awayU0Equiv_mk_g2 :
    awayU0Equiv (HomogeneousLocalization.Away.mk CGrad g0_mem 1 g2
      (by simpa using g2_mem)) = w3A0 := by
  apply Subtype.ext
  have hu0 : IsUnit (evalZ1 g0) := evalZ1_g0 ▸ isUnit_one
  have hv := awayToL0_mk g0_mem hu0 1 g2 (by simpa using g2_mem)
  rw [← evalZ1_of_mem (by simpa using g2_mem), evalZ1_g2] at hv
  exact (mul_one _).symm.trans ((congrArg (_ * ·) (by rw [evalZ1_g0, one_pow])).symm.trans hv)

private lemma awayU2Equiv_mk_g0 :
    awayU2Equiv (HomogeneousLocalization.Away.mk CGrad g2_mem 1 g0
      (by simpa using g0_mem)) = Polynomial.X ^ 3 := emb2_injective <| by
  rw [awayU2Equiv_emb2, emb2_X_pow]
  have hu2 : IsUnit (evalZ1 g2) := evalZ1_g2 ▸ isUnit_T 3
  refine (hu2.pow 1).mul_left_inj.mp ?_
  have hv := awayToL0_mk g2_mem hu2 1 g0 (by simpa using g0_mem)
  rw [← evalZ1_of_mem (by simpa using g0_mem), evalZ1_g0] at hv
  have hg2p : evalZ1 g2 ^ 1 = LaurentPolynomial.T 3 := by rw [evalZ1_g2, pow_one]
  have hmul : LaurentPolynomial.T (-3) * evalZ1 g2 ^ 1 = (1 : L0) := by
    rw [hg2p, ← LaurentPolynomial.T_add]; simp
  exact hv.trans hmul.symm

private lemma proj_two_chart_isSigmaAmple {S : Type} [CommRing S] {σ : Type} [SetLike σ S]
    [AddSubgroupClass σ S] {𝒜 : ℕ → σ} [GradedRing 𝒜]
    {f0 f2 : S} (hf0 : f0 ∈ 𝒜 1) (hf2 : f2 ∈ 𝒜 1)
    (hcov : Proj.basicOpen 𝒜 f0 ⊔ Proj.basicOpen 𝒜 f2 = ⊤)
    (u : ℤ → Γ(Proj 𝒜, Proj.basicOpen 𝒜 f0 ⊓ Proj.basicOpen 𝒜 f2))
    (hu0 : u 0 = 1) (hua : ∀ d₁ d₂, u (d₁ + d₂) = u d₁ * u d₂)
    (eqv0 : HomogeneousLocalization.Away 𝒜 f0 ≃+* A0)
    (eqv2 : HomogeneousLocalization.Away 𝒜 f2 ≃+* Polynomial K)
    (r02 : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f0 ⊓ Proj.basicOpen 𝒜 f2) ≃+* L0)
    (hmk0 : ∀ h, eqv0 (HomogeneousLocalization.Away.mk 𝒜 hf0 1 f2 h) = w3A0)
    (hmk2 : ∀ h, eqv2 (HomogeneousLocalization.Away.mk 𝒜 hf2 1 f0 h) = Polynomial.X ^ 3)
    (hres0 : ∀ s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f0),
      r02 ((Proj 𝒜).presheaf.map (homOfLE inf_le_left).op s) =
        (((Proj.basicOpenIsoAway 𝒜 f0 hf0 zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
          eqv0) s : L0))
    (hres2 : ∀ s : Γ(Proj 𝒜, Proj.basicOpen 𝒜 f2),
      r02 ((Proj 𝒜).presheaf.map (homOfLE inf_le_right).op s) =
        emb2 (((Proj.basicOpenIsoAway 𝒜 f2 hf2 zero_lt_one).symm.commRingCatIsoToRingEquiv.trans
          eqv2) s))
    (hu : ∀ d : ℤ, u d = r02.symm (LaurentPolynomial.T d))
    (hcharts : ∀ (G : (Proj 𝒜).Modules) [SheafOfModules.IsQuasicoherent G] (n : ℕ),
      Subsingleton (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj G).H' (n + 1)
        (Proj.basicOpen 𝒜 f0)) ∧
      Subsingleton (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj G).H' (n + 1)
        (Proj.basicOpen 𝒜 f2)) ∧
      Subsingleton (((SheafOfModules.toSheaf (Proj 𝒜).ringCatSheaf).obj G).H' (n + 1)
        (Proj.basicOpen 𝒜 f0 ⊓ Proj.basicOpen 𝒜 f2)))
    (D : TwoChartDatum)
    (hD : D = ⟨Proj 𝒜, Proj.basicOpen 𝒜 f0, Proj.basicOpen 𝒜 f2, hcov, u, hu0, hua⟩) :
    IsSigmaAmple (Iso.refl D.X) (lineBundle D 1) := by
  subst hD
  let D : TwoChartDatum := ⟨Proj 𝒜, Proj.basicOpen 𝒜 f0, Proj.basicOpen 𝒜 f2, hcov, u, hu0, hua⟩
  let iso0 := Proj.basicOpenIsoAway 𝒜 f0 hf0 zero_lt_one
  let iso2 := Proj.basicOpenIsoAway 𝒜 f2 hf2 zero_lt_one
  let r0 : Γ(D.X, D.V0) ≃+* A0 := iso0.symm.commRingCatIsoToRingEquiv.trans eqv0
  let r2 : Γ(D.X, D.V2) ≃+* Polynomial K := iso2.symm.commRingCatIsoToRingEquiv.trans eqv2
  refine isSigmaAmple_of_datum D r0 r2 r02 hres0 hres2 hu hcharts fun F hF => ?_
  obtain ⟨e0, hOI0, hbo0, happ0⟩ :=
    exists_proj_chart_iso hf0 hf2 ((one_mul 1).symm ▸ hf2) eqv0 (hmk0 _)
  obtain ⟨e2, hOI2, hbo2, happ2⟩ :=
    exists_proj_chart_iso hf2 hf0 ((one_mul 1).symm ▸ hf0) eqv2 (hmk2 _)
  exact coherent_chart_data_of_datum D e0 hOI0 e2 hOI2 r0 r2 r02
    hbo0 (hbo2.trans (inf_comm D.V2 D.V0)) happ0 happ2 hres0 hres2 F hF

/-- Artin-Van den Bergh `σ`-ampleness of `lineBundle cDatum 1` on `CCurve` for `σ = id`. -/
private theorem isSigmaAmple_L : IsSigmaAmple (Iso.refl CCurve) (lineBundle cDatum 1) :=
  proj_two_chart_isSigmaAmple g0_mem g2_mem U0_sup_U2_eq_top wUnit cDatum.u_zero cDatum.u_add
    awayU0Equiv awayU2Equiv ringEquivU02 (fun _ => awayU0Equiv_mk_g2) (fun _ => awayU2Equiv_mk_g0)
    ringEquivU02_res0 ringEquivU02_res2 (fun _ => rfl)
    (fun G hGqc n => @subsingleton_H'_charts G hGqc n) cDatum rfl

end MO426104Proof

end

/-- Disproof of MathOverflow 426104: on the projective cuspidal plane cubic curve
`X = V_+(T_0 T_2^2 - T_1^3) ⊆ ℙ^2_K` over `K = AlgebraicClosure ℚ`, with `k`-scheme automorphism
`σ = id_X` and `σ`-ample degree-`1` invertible sheaf `L = 𝒪_X(P)` (`P = [0 : 0 : 1]`), the twisted
homogeneous coordinate ring `B(X, σ, L)` has `dim_K B_1 = 1` and `dim_K B_2 = 2`, so `B_1 · B_1`
is strictly contained in `B_2` and `B(X, σ, L)` is not generated in degree `1`. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426104.main) := fun h =>
  MO426104Proof.not_isGeneratedInDegreeOne
    (h MO426104Proof.K MO426104Proof.CCurve MO426104Proof.fC
      MO426104Proof.isProjectiveOver_C (CategoryTheory.Iso.refl MO426104Proof.CCurve)
      (CategoryTheory.Category.id_comp MO426104Proof.fC)
      (MO426104Proof.lineBundle MO426104Proof.cDatum 1)
      (MO426104Proof.isInvertibleSheaf_L MO426104Proof.cDatum)
      MO426104Proof.isSigmaAmple_L)
