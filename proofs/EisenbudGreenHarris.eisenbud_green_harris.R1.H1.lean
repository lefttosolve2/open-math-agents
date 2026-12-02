import OMAReductions.R_EisenbudGreenHarris_eisenbud_green_harris_R1
import Mathlib.Algebra.Polynomial.Degree.Defs
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Proof of `EisenbudGreenHarris.eisenbud_green_harris.R1.H1` (Two-variable EGH theorem)

We prove the full Eisenbud–Green–Harris theorem in at most two variables (`n ≤ 2`) over an
arbitrary field `k`, for every `c ≤ n` and every homogeneous ideal `I ⊆ k[x_1, ..., x_n]`
containing a regular sequence `(f_1, ..., f_c)` of forms of degrees `d_1 ≤ ... ≤ d_c`.

* **`n = 0`**: `MvPolynomial (Fin 0) k` is a field, so `I = ⊥` or `I = ⊤`, both lex ideals.
* **`n = 1`**: Every homogeneous ideal in `k[x_0]` is automatically a lex ideal; for `c = 1`,
  `f_0` is a nonzero scalar multiple of `x_0^{d_0}`, so `(x_0^{d_0}) ≤ I` and `L = I` works.
* **`n = 2`**: Via dehomogenization `dehom e : k[x, y]_e →ₗ[k] k[T]`, we prove:
  1. **Macaulay growth**: if `a_e = dim_k I_e ≥ 1`, then `a_{e+1} ≥ a_e + 1` (so the
     codimension `h_e = (e + 1) - a_e` is non-increasing).
  2. **Persistence / common-factor theorem**: if `a_e ≥ 1`, `h_e ≥ 1`, and `a_{e+1} = a_e + 1`,
     then every form in `I_e` and `I_{e+1}` is divisible by a fixed non-constant homogeneous
     polynomial `P` of degree `h_e`.
  3. **Coprimality of regular sequences**: when `c = 2`, a regular sequence `(f_0, f_1)` of
     degrees `d_0 ≤ d_1` has `1 ≤ d_0 ≤ d_1` and admits no non-constant homogeneous common
     factor, forcing strict decrease `h_{e+1} ≤ h_e - 1` whenever `e + 1 ≥ d_1`, `a_e ≥ 1`,
     and `h_e ≥ 1`.
  4. **Koszul bound**: `h_e ≤ μ_e = #{i ≤ e | i < d_0 ∧ e - i < d_1}` via the Koszul map
     `S_{e - d_0} × S_{e - d_1} → I_e` whose kernel is isomorphic to `S_{e - d_0 - d_1}`.
  5. **Explicit lex ideal**: threshold `t_e = h_e` for `c ≤ 1`, and
     `t_e = if h_e = 0 then 0 else if h_e = μ_e then e + 1 else (e + 1 - d_1) + h_e`
     for `c = 2`.

Credit: @IvanWest33
-/

namespace OMA

open MvPolynomial
open scoped Classical

/- ### Helper lemmas for homogeneity, `n = 0`, and `n = 1` -/

private lemma isHomogeneous_degree {n : ℕ} {k : Type*} [Field k] {p : MvPolynomial (Fin n) k}
    {e : ℕ} (hp : p.IsHomogeneous e) {u : Fin n →₀ ℕ} (hu : p.coeff u ≠ 0) : u.degree = e := by
  rw [Finsupp.degree_eq_weight_one]
  exact hp hu

private lemma isHomogeneous_monomial_of_deg {n : ℕ} {k : Type*} [Field k]
    (u : Fin n →₀ ℕ) (c : k) {e : ℕ} (h : u.degree = e) :
    (monomial u c).IsHomogeneous e := by
  intro v hv
  rw [coeff_monomial] at hv
  split_ifs at hv with huv
  · subst huv
    rw [← h]
    exact (congrArg (fun f : (Fin n →₀ ℕ) →+ ℕ => f u) Finsupp.degree_eq_weight_one).symm
  · exact absurd rfl hv

private lemma isLexIdeal_bot {n : ℕ} {k : Type*} [Field k] :
    IsLexIdeal (⊥ : Ideal (MvPolynomial (Fin n) k)) := by
  refine ⟨⟨∅, by simp⟩, fun u v _ _ hv => ?_⟩
  exfalso
  rw [Submodule.mem_bot] at hv
  have h := congrArg (coeff v) hv
  simp at h

private lemma egh_zero {k : Type} [Field k] {c : ℕ} (hc : c ≤ 0) (d : Fin c → ℕ)
    (I : Ideal (MvPolynomial (Fin 0) k)) :
    ∃ L : Ideal (MvPolynomial (Fin 0) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e := by
  have hc0 : c = 0 := by omega
  subst hc0
  rw [purePowersIdeal_zero]
  by_cases hI : I = ⊥
  · refine ⟨⊥, isLexIdeal_bot, fun e => ?_⟩
    rw [hI, Submodule.add_eq_sup, sup_bot_eq]
  · have htop : I = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hne : ∃ p ∈ I, p ≠ 0 := by
        by_contra h
        push Not at h
        apply hI
        ext p
        simp only [Submodule.mem_bot]
        exact ⟨h p, fun hp => hp ▸ I.zero_mem⟩
      obtain ⟨p, hpI, hp0⟩ := hne
      have hp_eq : p = C (p.coeff 0) := by
        ext u
        have hu : u = 0 := Subsingleton.elim u 0
        subst hu
        simp
      have hc_ne : p.coeff 0 ≠ 0 := by
        intro h0
        apply hp0
        rw [hp_eq, h0, map_zero]
      have h1 : (1 : MvPolynomial (Fin 0) k) = C (p.coeff 0)⁻¹ * p := by
        conv_rhs => rhs; rw [hp_eq]
        rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      rw [h1]
      exact I.mul_mem_left _ hpI
    refine ⟨⊤, isLexIdeal_top, fun e => ?_⟩
    rw [htop, Submodule.add_eq_sup, sup_bot_eq]

private lemma fin1_degree_eq (u : Fin 1 →₀ ℕ) : u.degree = u 0 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ u.support)
    (fun x _ hx => Finsupp.notMem_support_iff.mp hx), Fin.sum_univ_one]

private lemma fin1_eq_single (u : Fin 1 →₀ ℕ) : u = Finsupp.single 0 u.degree := by
  apply Finsupp.ext
  intro i
  have hi : i = 0 := Subsingleton.elim i 0
  subst hi
  simp [fin1_degree_eq]

private lemma isLexIdeal_of_homogeneous_fin1 {k : Type} [Field k]
    (I : Ideal (MvPolynomial (Fin 1) k))
    (hI : ∀ p ∈ I, ∀ e, homogeneousComponent e p ∈ I) :
    IsLexIdeal I := by
  refine ⟨⟨{u : Fin 1 →₀ ℕ | monomial u (1 : k) ∈ I}, ?_⟩, ?_⟩
  · apply le_antisymm
    · intro p hpI
      rw [← sum_homogeneousComponent p]
      refine Ideal.sum_mem _ fun e _ => ?_
      have hpe : homogeneousComponent e p ∈ I := hI p hpI e
      have hhom : (homogeneousComponent e p).IsHomogeneous e := homogeneousComponent_isHomogeneous e p
      have hpe_eq : homogeneousComponent e p =
          C ((homogeneousComponent e p).coeff (Finsupp.single 0 e)) *
            monomial (Finsupp.single 0 e) (1 : k) := by
        ext u
        by_cases hu : u = Finsupp.single 0 e
        · subst hu; simp
        · have hdeg : u.degree ≠ e := by
            intro hd
            apply hu
            rw [fin1_eq_single u, hd]
          have h0 : (homogeneousComponent e p).coeff u = 0 := by
            by_contra hne
            exact hdeg (isHomogeneous_degree hhom hne)
          simp [h0, Ne.symm hu]
      rw [hpe_eq]
      by_cases hcz : (homogeneousComponent e p).coeff (Finsupp.single 0 e) = 0
      · simp [hcz]
      · refine Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨Finsupp.single 0 e, ?_, rfl⟩)
        change monomial (Finsupp.single 0 e) (1 : k) ∈ I
        have hmon : monomial (Finsupp.single 0 e) (1 : k) =
            C ((homogeneousComponent e p).coeff (Finsupp.single 0 e))⁻¹ *
              homogeneousComponent e p := by
          conv_rhs => rhs; rw [hpe_eq]
          rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hcz, C_1, one_mul]
        rw [hmon]
        exact I.mul_mem_left _ hpe
    · rw [Ideal.span_le]
      rintro p ⟨u, hu, rfl⟩
      exact hu
  · intro u v hdeg hlt _
    exfalso
    have huv : u = v := by rw [fin1_eq_single u, fin1_eq_single v, hdeg]
    subst huv
    exact lt_irrefl _ hlt

private lemma regular_first_ne_zero {n c : ℕ} {k : Type*} [Field k]
    {f : Fin c → MvPolynomial (Fin n) k} (hc : 0 < c)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn f)) :
    f ⟨0, hc⟩ ≠ 0 := by
  intro h0
  have hlen : 0 < (List.ofFn f).length := by simpa using hc
  have hreg0 := hf.regular_mod_prev 0 hlen
  have hval0 : (List.ofFn f)[0]'hlen = 0 := by simpa [List.getElem_ofFn] using h0
  have heq : (List.ofFn f)[0]'hlen • (Submodule.Quotient.mk (1 : MvPolynomial (Fin n) k) :
      MvPolynomial (Fin n) k ⧸ (Ideal.ofList ((List.ofFn f).take 0) • ⊤ :
        Submodule (MvPolynomial (Fin n) k) _)) =
      (List.ofFn f)[0]'hlen • Submodule.Quotient.mk (0 : MvPolynomial (Fin n) k) := by
    rw [hval0, zero_smul, zero_smul]
  have hq := hreg0 heq
  have h10 : (-(1 : MvPolynomial (Fin n) k) + 0) ∈ (⊥ : Ideal (MvPolynomial (Fin n) k)) := by
    simpa [Ideal.ofList_nil] using (Submodule.Quotient.eq' _).mp hq
  rw [add_zero, Submodule.mem_bot, neg_eq_zero] at h10
  exact one_ne_zero h10

private lemma egh_one {k : Type} [Field k] {c : ℕ} (hc : c ≤ 1) (d : Fin c → ℕ)
    (I : Ideal (MvPolynomial (Fin 1) k))
    (hI : ∀ p ∈ I, ∀ e, homogeneousComponent e p ∈ I)
    (f : Fin c → MvPolynomial (Fin 1) k) (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hfI : ∀ i, f i ∈ I)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 1) k) (List.ofFn f)) :
    ∃ L : Ideal (MvPolynomial (Fin 1) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e := by
  have hlex : IsLexIdeal I := isLexIdeal_of_homogeneous_fin1 I hI
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hc with rfl | rfl
  · refine ⟨I, hlex, fun e => ?_⟩
    rw [purePowersIdeal_zero, Submodule.add_eq_sup, sup_bot_eq]
  · have hf0_ne : f 0 ≠ 0 := regular_first_ne_zero (by omega) hf
    have hf0_eq : f 0 = C ((f 0).coeff (Finsupp.single 0 (d 0))) * (X 0 ^ d 0) := by
      ext u
      by_cases hu : u = Finsupp.single 0 (d 0)
      · subst hu
        rw [coeff_C_mul, X_pow_eq_monomial, coeff_monomial, if_pos rfl, mul_one]
      · have hdeg : u.degree ≠ d 0 := by
          intro hd; apply hu; rw [fin1_eq_single u, hd]
        have h0 : (f 0).coeff u = 0 := by
          by_contra hne; exact hdeg (isHomogeneous_degree (hfd 0) hne)
        rw [h0, coeff_C_mul, X_pow_eq_monomial, coeff_monomial, if_neg (Ne.symm hu), mul_zero]
    have hc0_ne : (f 0).coeff (Finsupp.single 0 (d 0)) ≠ 0 := by
      intro h0; apply hf0_ne; rw [hf0_eq, h0, map_zero, zero_mul]
    have hpow_mem : (X 0 : MvPolynomial (Fin 1) k) ^ d 0 ∈ I := by
      have : (X 0 : MvPolynomial (Fin 1) k) ^ d 0 =
          C ((f 0).coeff (Finsupp.single 0 (d 0)))⁻¹ * f 0 := by
        conv_rhs => rhs; rw [hf0_eq]
        rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc0_ne, map_one, one_mul]
      rw [this]
      exact I.mul_mem_left _ (hfI 0)
    have hpure_le : purePowersIdeal hc d ≤ I := by
      rw [purePowersIdeal, Ideal.span_le]
      rintro p ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hpow_mem
    refine ⟨I, hlex, fun e => ?_⟩
    have hsup : I + purePowersIdeal hc d = I := by
      rw [Submodule.add_eq_sup, sup_eq_left]
      exact hpure_le
    rw [hsup]

/- ### Helper lemmas for `n = 2`: monomials, basis, and dehomogenization -/

private noncomputable def exp2 (e i : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.single 0 i + Finsupp.single 1 (e - i)

private lemma exp2_apply_zero (e i : ℕ) : exp2 e i 0 = i := by
  simp [exp2]

private lemma exp2_apply_one (e i : ℕ) : exp2 e i 1 = e - i := by
  simp [exp2]

private lemma fin2_degree_eq (u : Fin 2 →₀ ℕ) : u.degree = u 0 + u 1 := by
  rw [Finsupp.degree_apply, Finset.sum_subset (Finset.subset_univ u.support)
    (fun x _ hx => Finsupp.notMem_support_iff.mp hx), Fin.sum_univ_two]

private lemma exp2_degree {e i : ℕ} (hi : i ≤ e) : (exp2 e i).degree = e := by
  rw [fin2_degree_eq, exp2_apply_zero, exp2_apply_one]
  omega

private lemma fin2_eq_exp2 (u : Fin 2 →₀ ℕ) : u = exp2 u.degree (u 0) := by
  ext j
  fin_cases j
  · simp [exp2]
  · simp [exp2, fin2_degree_eq]

private lemma exp2_inj {e i j : ℕ} (h : exp2 e i = exp2 e j) : i = j := by
  have := congrArg (fun u : Fin 2 →₀ ℕ => u 0) h
  simpa [exp2_apply_zero] using this

private lemma toLex_lt_iff_fin2 {u v : Fin 2 →₀ ℕ} (hdeg : u.degree = v.degree) :
    toLex v < toLex u ↔ v 0 < u 0 := by
  constructor
  · intro hlt
    rcases hlt with ⟨i, hi_eq, hi_lt⟩
    fin_cases i
    · exact hi_lt
    · exfalso
      have h0 : v 0 = u 0 := hi_eq 0 (by decide)
      have h1 : v 1 < u 1 := hi_lt
      rw [fin2_degree_eq, fin2_degree_eq] at hdeg
      omega
  · intro h0
    refine ⟨0, ?_, h0⟩
    intro j hj
    exact absurd hj (Fin.not_lt_zero j)

private lemma monomial_exp2_isHomogeneous {k : Type*} [Field k] {e i : ℕ} (hi : i ≤ e) :
    (monomial (exp2 e i) (1 : k)).IsHomogeneous e :=
  isHomogeneous_monomial_of_deg (exp2 e i) (1 : k) (exp2_degree hi)

private lemma finrank_hom2 (k : Type*) [Field k] (e : ℕ) :
    Module.finrank k (homogeneousSubmodule (Fin 2) k e) = e + 1 := by
  let fam : Fin (e + 1) → homogeneousSubmodule (Fin 2) k e :=
    fun i => ⟨monomial (exp2 e i.1) (1 : k), monomial_exp2_isHomogeneous (Nat.lt_succ_iff.mp i.2)⟩
  have hli : LinearIndependent k fam := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hval : (∑ j ∈ s, c j • fam j).1 = 0 := congrArg Subtype.val hsum
    have hc := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (exp2 e i.1)) hval
    simp only [Submodule.coe_sum, SetLike.val_smul, fam, coeff_sum, coeff_smul, coeff_monomial,
      smul_eq_mul, coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hji
      have hne : exp2 e j.1 ≠ exp2 e i.1 := fun h => hji (Fin.ext (exp2_inj h))
      simp [hne]
    · intro hni; exact absurd hi hni
  have hspan : Submodule.span k (Set.range fam) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp_eq : p = ∑ i : Fin (e + 1), p.1.coeff (exp2 e i.1) • fam i := by
      apply Subtype.ext
      ext u
      simp only [Submodule.coe_sum, SetLike.val_smul, fam, coeff_sum, coeff_smul, coeff_monomial,
        smul_eq_mul]
      by_cases hdeg : u.degree = e
      · have hu0 : u 0 < e + 1 := by rw [fin2_degree_eq] at hdeg; omega
        rw [Finset.sum_eq_single ⟨u 0, hu0⟩]
        · have hueq : exp2 e (u 0) = u := by rw [← hdeg]; exact (fin2_eq_exp2 u).symm
          simp [hueq]
        · intro j _ hju
          have hne : exp2 e j.1 ≠ u := by
            intro h; apply hju; apply Fin.ext
            have := congrArg (fun w : Fin 2 →₀ ℕ => w 0) h
            simpa [exp2_apply_zero] using this
          simp [hne]
        · intro hni; exact absurd (Finset.mem_univ _) hni
      · have hp0 : p.1.coeff u = 0 := by
          by_contra hne; exact hdeg (isHomogeneous_degree p.2 hne)
        rw [hp0, eq_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        have hne : exp2 e j.1 ≠ u := by
          intro h; apply hdeg; rw [← h, exp2_degree (Nat.lt_succ_iff.mp j.2)]
        simp [hne]
    rw [hp_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis (Fin (e + 1)) k (homogeneousSubmodule (Fin 2) k e) :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  rw [Module.finrank_eq_card_basis b, Fintype.card_fin]

private lemma finite_hom2 (k : Type*) [Field k] (e : ℕ) :
    Module.Finite k (homogeneousSubmodule (Fin 2) k e) :=
  Module.finite_of_finrank_pos (by rw [finrank_hom2]; omega)

private lemma hilbertFunction_le_succ {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 2) k)) (e : ℕ) :
    hilbertFunction I e ≤ e + 1 := by
  have : Module.Finite k (homogeneousSubmodule (Fin 2) k e) := finite_hom2 k e
  calc hilbertFunction I e
      ≤ Module.finrank k (homogeneousSubmodule (Fin 2) k e) := Submodule.finrank_mono inf_le_right
    _ = e + 1 := finrank_hom2 k e

/- ### Monomial ideal Hilbert function in 2 variables -/

private lemma finrank_monomial_ideal_fin2 {k : Type*} [Field k]
    (J : Ideal (MvPolynomial (Fin 2) k)) (S : Set (Fin 2 →₀ ℕ))
    (hmem : ∀ p : MvPolynomial (Fin 2) k, p ∈ J ↔ ∀ u ∈ p.support, u ∈ S) (e : ℕ) :
    hilbertFunction J e =
      ((Finset.range (e + 1)).filter (fun i => exp2 e i ∈ S)).card := by
  let V : Submodule k (MvPolynomial (Fin 2) k) :=
    Submodule.restrictScalars k J ⊓ homogeneousSubmodule (Fin 2) k e
  let F : Finset ℕ := (Finset.range (e + 1)).filter (fun i => exp2 e i ∈ S)
  let fam : F → V := fun i =>
    ⟨monomial (exp2 e i.1) (1 : k),
      (hmem _).mpr (fun u hu => by
        have hueq : u = exp2 e i.1 := Finset.mem_singleton.mp (support_monomial_subset hu)
        rw [hueq]
        exact (Finset.mem_filter.mp i.2).2),
      monomial_exp2_isHomogeneous (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp i.2).1))⟩
  have hli : LinearIndependent k fam := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    have hval : (∑ j ∈ s, c j • fam j).1 = 0 := congrArg Subtype.val hsum
    have hc := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff (exp2 e i.1)) hval
    simp only [Submodule.coe_sum, SetLike.val_smul, fam, coeff_sum, coeff_smul, coeff_monomial,
      smul_eq_mul, coeff_zero] at hc
    rw [Finset.sum_eq_single i] at hc
    · simpa using hc
    · intro j _ hji
      have hne : exp2 e j.1 ≠ exp2 e i.1 := fun h => hji (Subtype.ext (exp2_inj h))
      simp [hne]
    · intro hni; exact absurd hi hni
  have hspan : Submodule.span k (Set.range fam) = ⊤ := by
    rw [eq_top_iff]
    intro p _
    have hp_eq : p = ∑ i : F, p.1.coeff (exp2 e i.1) • fam i := by
      apply Subtype.ext
      ext u
      simp only [Submodule.coe_sum, SetLike.val_smul, fam, coeff_sum, coeff_smul, coeff_monomial,
        smul_eq_mul]
      by_cases hpu : p.1.coeff u = 0
      · rw [hpu, eq_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        by_cases hj : exp2 e j.1 = u
        · rw [hj, hpu, zero_mul]
        · simp [hj]
      · have hdeg : u.degree = e := isHomogeneous_degree p.2.2 hpu
        have huS : u ∈ S := (hmem p.1).mp p.2.1 u (mem_support_iff.mpr hpu)
        have hu0 : u 0 < e + 1 := by rw [fin2_degree_eq] at hdeg; omega
        have hueq : exp2 e (u 0) = u := by rw [← hdeg]; exact (fin2_eq_exp2 u).symm
        have huF : u 0 ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hu0, by rwa [hueq]⟩
        rw [Finset.sum_eq_single ⟨u 0, huF⟩]
        · simp [hueq]
        · intro j _ hju
          have hne : exp2 e j.1 ≠ u := by
            intro h; apply hju; apply Subtype.ext
            have := congrArg (fun w : Fin 2 →₀ ℕ => w 0) h
            simpa [exp2_apply_zero] using this
          simp [hne]
        · intro hni; exact absurd (Finset.mem_univ _) hni
    rw [hp_eq]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  let b : Module.Basis F k V := Module.Basis.mk hli (le_of_eq hspan.symm)
  change Module.finrank k V = F.card
  rw [Module.finrank_eq_card_basis b, Fintype.card_coe]

private lemma mem_monomial_ideal_iff_of_closed {k : Type*} [Field k]
    (S : Set (Fin 2 →₀ ℕ)) (hclosed : ∀ u ∈ S, ∀ w : Fin 2 →₀ ℕ, u + w ∈ S)
    (p : MvPolynomial (Fin 2) k) :
    p ∈ Ideal.span ((fun u => monomial u (1 : k)) '' S) ↔ ∀ u ∈ p.support, u ∈ S := by
  constructor
  · intro hp
    let J : Ideal (MvPolynomial (Fin 2) k) :=
      { carrier := {q | ∀ u ∈ q.support, u ∈ S}
        add_mem' := fun {a b} ha hb u hu => by
          rcases Finset.mem_union.mp (support_add hu) with h | h
          · exact ha u h
          · exact hb u h
        zero_mem' := fun u hu => by simp at hu
        smul_mem' := fun q {a} ha u hu => by
          rw [smul_eq_mul, mem_support_iff, coeff_mul] at hu
          obtain ⟨⟨v, w⟩, hvw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
          have hwa : w ∈ a.support := mem_support_iff.mpr (right_ne_zero_of_mul hne)
          have hadd : v + w = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hvw
          rw [← hadd, add_comm]
          exact hclosed w (ha w hwa) v }
    have hle : Ideal.span ((fun u => monomial u (1 : k)) '' S) ≤ J := by
      rw [Ideal.span_le]
      rintro q ⟨u, hu, rfl⟩ v hv
      have hveq : v = u := Finset.mem_singleton.mp (support_monomial_subset hv)
      rwa [hveq]
    exact hle hp
  · intro hp
    rw [as_sum p]
    refine Ideal.sum_mem _ fun u hu => ?_
    have : monomial u (p.coeff u) = C (p.coeff u) * monomial u (1 : k) := by
      rw [C_mul_monomial, mul_one]
    rw [this]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨u, hp u hu, rfl⟩)

/- ### Threshold lex ideals in 2 variables -/

private lemma threshold_set_closed (t : ℕ → ℕ) (ht_step : ∀ e, t e ≤ e → t (e + 1) ≤ t e) :
    ∀ u : Fin 2 →₀ ℕ, t u.degree ≤ u 0 → ∀ w : Fin 2 →₀ ℕ, t (u + w).degree ≤ (u + w) 0 := by
  intro u hu w
  have hdeg : (u + w).degree = u.degree + w.degree := by
    simp only [fin2_degree_eq, Finsupp.add_apply]; omega
  rw [hdeg]
  have hmono : ∀ r : ℕ, t (u.degree + r) ≤ u 0 := by
    intro r
    induction r with
    | zero => simpa using hu
    | succ r ih =>
      have hle : t (u.degree + r) ≤ u.degree + r := by
        have : u 0 ≤ u.degree := by rw [fin2_degree_eq]; omega
        omega
      calc t (u.degree + (r + 1))
          = t ((u.degree + r) + 1) := by ring_nf
        _ ≤ t (u.degree + r) := ht_step _ hle
        _ ≤ u 0 := ih
  calc t (u.degree + w.degree)
      ≤ u 0 := hmono w.degree
    _ ≤ u 0 + w 0 := Nat.le_add_right _ _
    _ = (u + w) 0 := rfl

private lemma isLexIdeal_threshold {k : Type*} [Field k] (t : ℕ → ℕ)
    (ht_step : ∀ e, t e ≤ e → t (e + 1) ≤ t e) :
    IsLexIdeal (Ideal.span ((fun u => monomial u (1 : k)) '' {u : Fin 2 →₀ ℕ | t u.degree ≤ u 0})) := by
  let S : Set (Fin 2 →₀ ℕ) := {u | t u.degree ≤ u 0}
  have hclosed : ∀ u ∈ S, ∀ w : Fin 2 →₀ ℕ, u + w ∈ S := threshold_set_closed t ht_step
  refine ⟨⟨S, rfl⟩, ?_⟩
  intro u v hdeg hlt hv
  have hvS : v ∈ S := by
    have hmem := (mem_monomial_ideal_iff_of_closed S hclosed (monomial v (1 : k))).mp hv
    exact hmem v (by simp)
  have hv0_lt : v 0 < u 0 := (toLex_lt_iff_fin2 hdeg).mp hlt
  have huS : u ∈ S := by
    show t u.degree ≤ u 0
    rw [hdeg]
    exact le_trans hvS (le_of_lt hv0_lt)
  exact Ideal.subset_span ⟨u, huS, rfl⟩

/- ### Dehomogenization and homogenization between `k[x, y]_e` and `k[T]` -/

private noncomputable def dehom {k : Type*} [Field k] (e : ℕ) :
    MvPolynomial (Fin 2) k →ₗ[k] Polynomial k where
  toFun p := ∑ i ∈ Finset.range (e + 1), Polynomial.monomial i (p.coeff (exp2 e i))
  map_add' p q := by
    simp only [coeff_add, map_add, Finset.sum_add_distrib]
  map_smul' a p := by
    simp only [coeff_smul, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Polynomial.smul_monomial, smul_eq_mul]

private lemma coeff_dehom {k : Type*} [Field k] (e : ℕ) (p : MvPolynomial (Fin 2) k) (i : ℕ) :
    (dehom e p).coeff i = if i ≤ e then p.coeff (exp2 e i) else 0 := by
  simp only [dehom, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.finsetSum_coeff,
    Polynomial.coeff_monomial]
  by_cases hi : i ≤ e
  · rw [if_pos hi, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hni; exact absurd (Finset.mem_range.mpr (by omega)) hni
  · rw [if_neg hi]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjle : j ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hne : j ≠ i := by omega
    simp [hne]

private lemma natDegree_dehom_le {k : Type*} [Field k] (e : ℕ) (p : MvPolynomial (Fin 2) k) :
    (dehom e p).natDegree ≤ e := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [coeff_dehom, if_neg (by omega)]

private lemma dehom_injOn_hom {k : Type*} [Field k] {e : ℕ} {p q : MvPolynomial (Fin 2) k}
    (hp : p.IsHomogeneous e) (hq : q.IsHomogeneous e) (heq : dehom e p = dehom e q) :
    p = q := by
  ext u
  by_cases hdeg : u.degree = e
  · have hu0 : u 0 ≤ e := by rw [fin2_degree_eq] at hdeg; omega
    have hueq : exp2 e (u 0) = u := by rw [← hdeg]; exact (fin2_eq_exp2 u).symm
    have hc := congrArg (fun f : Polynomial k => f.coeff (u 0)) heq
    rw [coeff_dehom, coeff_dehom, if_pos hu0, if_pos hu0, hueq] at hc
    exact hc
  · have hp0 : p.coeff u = 0 := by by_contra hne; exact hdeg (isHomogeneous_degree hp hne)
    have hq0 : q.coeff u = 0 := by by_contra hne; exact hdeg (isHomogeneous_degree hq hne)
    rw [hp0, hq0]

private lemma dehom_X1_mul {k : Type*} [Field k] (e : ℕ) (p : MvPolynomial (Fin 2) k) :
    dehom (e + 1) (X 1 * p) = dehom e p := by
  ext i
  rw [coeff_dehom, coeff_dehom]
  by_cases hi : i ≤ e
  · rw [if_pos (by omega), if_pos hi]
    have hexp : exp2 (e + 1) i = exp2 e i + Finsupp.single 1 1 := by
      ext j; fin_cases j <;> (simp [exp2]; try omega)
    rw [hexp, mul_comm, coeff_mul_X]
  · by_cases hi1 : i ≤ e + 1
    · rw [if_pos hi1, if_neg hi]
      have hie : i = e + 1 := by omega
      subst hie
      have h0 : exp2 (e + 1) (e + 1) 1 = 0 := by simp [exp2]
      rw [mul_comm, X, coeff_mul_monomial']
      simp [Finsupp.le_iff, h0]
    · rw [if_neg hi1, if_neg hi]

private lemma dehom_X1_pow_mul {k : Type*} [Field k] (e r : ℕ) (p : MvPolynomial (Fin 2) k) :
    dehom (e + r) (X 1 ^ r * p) = dehom e p := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [← add_assoc, pow_succ', mul_assoc, dehom_X1_mul, ih]

private lemma dehom_X0_mul {k : Type*} [Field k] (e : ℕ) (p : MvPolynomial (Fin 2) k) :
    dehom (e + 1) (X 0 * p) = Polynomial.X * dehom e p := by
  ext i
  cases i with
  | zero =>
    rw [coeff_dehom, if_pos (Nat.zero_le _), Polynomial.coeff_X_mul_zero]
    have h0 : exp2 (e + 1) 0 0 = 0 := by simp [exp2]
    rw [mul_comm, X, coeff_mul_monomial']
    simp [Finsupp.le_iff, h0]
  | succ i =>
    rw [coeff_dehom, Polynomial.coeff_X_mul, coeff_dehom]
    by_cases hi : i ≤ e
    · rw [if_pos (by omega), if_pos hi]
      have hexp : exp2 (e + 1) (i + 1) = exp2 e i + Finsupp.single 0 1 := by
        ext j; fin_cases j <;> simp [exp2]
      rw [hexp, mul_comm, coeff_mul_X]
    · rw [if_neg (by omega), if_neg hi]

private noncomputable def homog {k : Type*} [Field k] (e : ℕ) (f : Polynomial k) :
    MvPolynomial (Fin 2) k :=
  ∑ i ∈ Finset.range (e + 1), monomial (exp2 e i) (f.coeff i)

private lemma homog_isHomogeneous {k : Type*} [Field k] (e : ℕ) (f : Polynomial k) :
    (homog e f).IsHomogeneous e := by
  unfold homog
  refine IsHomogeneous.sum (Finset.range (e + 1)) _ e fun i hi => ?_
  exact isHomogeneous_monomial_of_deg (exp2 e i) (f.coeff i)
    (exp2_degree (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

private lemma dehom_homog {k : Type*} [Field k] {e : ℕ} {f : Polynomial k}
    (hf : f.natDegree ≤ e) : dehom e (homog e f) = f := by
  ext i
  rw [coeff_dehom]
  by_cases hi : i ≤ e
  · rw [if_pos hi, homog, coeff_sum]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : exp2 e j ≠ exp2 e i := fun h => hji (exp2_inj h)
      simp [hne]
    · intro hni; exact absurd (Finset.mem_range.mpr (by omega)) hni
  · rw [if_neg hi, eq_comm]
    exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

private noncomputable def evalDehom (k : Type*) [Field k] :
    MvPolynomial (Fin 2) k →+* Polynomial k :=
  MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : Polynomial k)]

private lemma dehom_eq_evalDehom {k : Type*} [Field k] {e : ℕ} {p : MvPolynomial (Fin 2) k}
    (hp : p.IsHomogeneous e) :
    dehom e p = evalDehom k p := by
  have hp_sum : p = homog e (dehom e p) :=
    dehom_injOn_hom hp (homog_isHomogeneous e _) (dehom_homog (natDegree_dehom_le e p)).symm
  conv_rhs => rw [hp_sum, homog, evalDehom, map_sum]
  ext i
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (e + 1),
      (MvPolynomial.eval₂Hom Polynomial.C ![Polynomial.X, (1 : Polynomial k)]
        (monomial (exp2 e j) ((dehom e p).coeff j))).coeff i =
      if j = i then (dehom e p).coeff i else 0 := by
    intro j _
    rw [eval₂Hom_monomial, Finsupp.prod_fintype _ _ (fun _ => by simp), Fin.prod_univ_two]
    simp only [exp2_apply_zero, exp2_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_pow, mul_one, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hji : j = i
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hi
  · rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt]
    exact lt_of_le_of_lt (natDegree_dehom_le e p) (by simpa [Finset.mem_range] using hi)

private lemma dehom_mul {k : Type*} [Field k] {e₁ e₂ : ℕ} {p q : MvPolynomial (Fin 2) k}
    (hp : p.IsHomogeneous e₁) (hq : q.IsHomogeneous e₂) :
    dehom (e₁ + e₂) (p * q) = dehom e₁ p * dehom e₂ q := by
  rw [dehom_eq_evalDehom (hp.mul hq), dehom_eq_evalDehom hp, dehom_eq_evalDehom hq, map_mul]

/- ### Polynomial subspace growth and persistence lemma -/

private lemma finite_of_natDegree_le {k : Type*} [Field k]
    (U : Submodule k (Polynomial k)) (N : ℕ) (hN : ∀ u ∈ U, u.natDegree ≤ N) :
    Module.Finite k U := by
  let f : U →ₗ[k] (Fin (N + 1) → k) :=
    { toFun := fun u i => u.1.coeff i.1
      map_add' := fun a b => by ext i; simp
      map_smul' := fun c a => by ext i; simp }
  have hinj : Function.Injective f := by
    intro a b hab
    apply Subtype.ext
    ext j
    by_cases hj : j ≤ N
    · exact congrFun hab ⟨j, by omega⟩
    · rw [Polynomial.coeff_eq_zero_of_natDegree_lt ((hN a.1 a.2).trans_lt (by omega)),
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hN b.1 b.2).trans_lt (by omega))]
  exact Module.Finite.of_injective f hinj

private lemma finrank_le_of_degree_bounds {k : Type*} [Field k]
    (U : Submodule k (Polynomial k)) (m d : ℕ)
    (hbounds : ∀ u ∈ U, u ≠ 0 → m ≤ u.natDegree ∧ u.natDegree ≤ m + d) :
    Module.finrank k U ≤ d + 1 := by
  induction d generalizing U with
  | zero =>
    by_cases hbot : U = ⊥
    · rw [hbot, finrank_bot]; omega
    · obtain ⟨u₀, hu₀U, hu₀ne⟩ : ∃ u₀ ∈ U, u₀ ≠ 0 := by
        by_contra h; push Not at h; apply hbot; ext x
        exact ⟨h x, fun hx => hx ▸ Submodule.zero_mem _⟩
      have hdeg0 : u₀.natDegree = m := by have := hbounds u₀ hu₀U hu₀ne; omega
      have hspan : U ≤ Submodule.span k {u₀} := by
        intro u huU
        by_cases hu0 : u = 0
        · rw [hu0]; exact Submodule.zero_mem _
        · have hdegu : u.natDegree = m := by have := hbounds u huU hu0; omega
          let c : k := u.coeff m * (u₀.coeff m)⁻¹
          have hlc0 : u₀.coeff m ≠ 0 := by
            rw [← hdeg0]; exact Polynomial.leadingCoeff_ne_zero.mpr hu₀ne
          have hwU : u - c • u₀ ∈ U := U.sub_mem huU (U.smul_mem c hu₀U)
          have hw0 : u - c • u₀ = 0 := by
            by_contra hne
            have hdegw := hbounds _ hwU hne
            have hdegw_eq : (u - c • u₀).natDegree = m := by omega
            have hlcw : (u - c • u₀).coeff m ≠ 0 := by
              rw [← hdegw_eq]; exact Polynomial.leadingCoeff_ne_zero.mpr hne
            apply hlcw
            simp only [Polynomial.coeff_sub, Polynomial.coeff_smul, smul_eq_mul, c, mul_assoc,
              inv_mul_cancel₀ hlc0, mul_one, sub_self]
          have : u = c • u₀ := sub_eq_zero.mp hw0
          rw [this]
          exact Submodule.smul_mem _ c (Submodule.subset_span (Set.mem_singleton u₀))
      have : Module.Finite k (Submodule.span k {u₀}) :=
        Module.Finite.span_of_finite k (Set.finite_singleton u₀)
      calc Module.finrank k U
          ≤ Module.finrank k (Submodule.span k {u₀}) := Submodule.finrank_mono hspan
        _ = 1 := finrank_span_singleton hu₀ne
  | succ d ih =>
    let ℓ : U →ₗ[k] k :=
      { toFun := fun u => u.1.coeff (m + d + 1)
        map_add' := fun a b => by simp
        map_smul' := fun c a => by simp }
    let K : Submodule k (Polynomial k) := (LinearMap.ker ℓ).map U.subtype
    have hK_bounds : ∀ u ∈ K, u ≠ 0 → m ≤ u.natDegree ∧ u.natDegree ≤ m + d := by
      rintro u ⟨⟨v, hvU⟩, hvker, rfl⟩ hv0
      dsimp only [Submodule.coe_subtype] at hv0 ⊢
      have hb := hbounds v hvU hv0
      have hc0 : v.coeff (m + d + 1) = 0 := hvker
      refine ⟨hb.1, ?_⟩
      by_contra hgt
      have heq : v.natDegree = m + d + 1 := by omega
      have hlc : v.coeff v.natDegree ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hv0
      rw [heq] at hlc
      exact hlc hc0
    have hK_fin : Module.finrank k K ≤ d + 1 := ih K hK_bounds
    have hker_eq : Module.finrank k (LinearMap.ker ℓ) = Module.finrank k K := by
      have heq : LinearMap.ker ℓ ≃ₗ[k] K :=
        (LinearEquiv.ofInjective (U.subtype.comp (LinearMap.ker ℓ).subtype)
          (U.injective_subtype.comp (LinearMap.ker ℓ).injective_subtype)).trans
          (LinearEquiv.ofEq _ _ (by ext x; simp [K, LinearMap.mem_range]))
      exact heq.finrank_eq
    have : Module.Finite k U := finite_of_natDegree_le U (m + d + 1) fun u hu => by
      by_cases h0 : u = 0
      · rw [h0, Polynomial.natDegree_zero]; omega
      · exact (hbounds u hu h0).2
    have hrank := LinearMap.finrank_range_add_finrank_ker ℓ
    have hrange_le : Module.finrank k (LinearMap.range ℓ) ≤ 1 := by
      calc Module.finrank k (LinearMap.range ℓ)
          ≤ Module.finrank k k := Submodule.finrank_le _
        _ = 1 := Module.finrank_self k
    omega

private lemma poly_subspace_growth_and_persistence {k : Type*} [Field k]
    (W : Submodule k (Polynomial k)) (e : ℕ) (hdeg : ∀ w ∈ W, w.natDegree ≤ e)
    (hne : 1 ≤ Module.finrank k W) :
    let W' : Submodule k (Polynomial k) := W ⊔ W.map (LinearMap.mulLeft k Polynomial.X)
    Module.finrank k W + 1 ≤ Module.finrank k W' ∧
      (Module.finrank k W' = Module.finrank k W + 1 →
        ∃ (q : Polynomial k) (m M : ℕ), q ≠ 0 ∧ q.natDegree = m ∧ m ≤ M ∧ M ≤ e ∧
          M - m + 1 = Module.finrank k W ∧
          (∀ w ∈ W, w.natDegree ≤ M ∧ q ∣ w) ∧
          (∀ w ∈ W', w.natDegree ≤ M + 1 ∧ q ∣ w)) := by
  intro W'
  have hW_ne_bot : W ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hne; omega
  have hW'_deg : ∀ w ∈ W', w.natDegree ≤ e + 1 := by
    intro w hw
    rcases Submodule.mem_sup.mp hw with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨v₀, hv₀, rfl⟩
    calc (u + Polynomial.X * v₀).natDegree
        ≤ max u.natDegree (Polynomial.X * v₀).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ e + 1 := by
          apply max_le
          · exact (hdeg u hu).trans (Nat.le_succ e)
          · by_cases hv0 : v₀ = 0
            · simp [hv0]
            · rw [Polynomial.natDegree_X_mul hv0]
              have := hdeg v₀ hv₀; omega
  have : Module.Finite k W' := finite_of_natDegree_le W' (e + 1) hW'_deg
  have : Module.Finite k W := finite_of_natDegree_le W e hdeg
  let S_deg : Finset ℕ := (Finset.range (e + 1)).filter (fun d => ∃ w ∈ W, w ≠ 0 ∧ w.natDegree = d)
  have hS_ne : S_deg.Nonempty := by
    obtain ⟨w, hwW, hw0⟩ : ∃ w ∈ W, w ≠ 0 := by
      by_contra h; push Not at h; apply hW_ne_bot; ext x
      exact ⟨h x, fun hx => hx ▸ Submodule.zero_mem _⟩
    exact ⟨w.natDegree, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg w hwW)), w, hwW, hw0, rfl⟩⟩
  let M : ℕ := S_deg.max' hS_ne
  have hM_mem : M ∈ S_deg := Finset.max'_mem S_deg hS_ne
  have hM_le_e : M ≤ e := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hM_mem).1)
  obtain ⟨g, hgW, hg0, hgdeg⟩ := (Finset.mem_filter.mp hM_mem).2
  have hW_le_M : ∀ w ∈ W, w.natDegree ≤ M := by
    intro w hwW
    by_cases hw0 : w = 0
    · rw [hw0, Polynomial.natDegree_zero]; exact Nat.zero_le M
    · exact Finset.le_max' S_deg w.natDegree
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg w hwW)), w, hwW, hw0, rfl⟩)
  have hXg_in : Polynomial.X * g ∈ W' :=
    Submodule.mem_sup_right (Submodule.mem_map_of_mem hgW)
  have hXg_deg : (Polynomial.X * g).natDegree = M + 1 := by
    rw [Polynomial.natDegree_X_mul hg0, hgdeg]
  have hXg_not : Polynomial.X * g ∉ W := by
    intro hmem
    have := hW_le_M _ hmem
    omega
  have hW_lt : W < W' := lt_of_le_of_ne le_sup_left fun h => hXg_not (h ▸ hXg_in)
  have hgrowth : Module.finrank k W + 1 ≤ Module.finrank k W' := by
    have := Submodule.finrank_lt_finrank_of_lt hW_lt
    omega
  refine ⟨hgrowth, ?_⟩
  intro heq_dim
  -- Equality case: W' = W ⊔ span {X * g}
  let m : ℕ := S_deg.min' hS_ne
  have hm_mem : m ∈ S_deg := Finset.min'_mem S_deg hS_ne
  obtain ⟨q, hqW, hq0, hqdeg⟩ := (Finset.mem_filter.mp hm_mem).2
  have hm_le_M : m ≤ M := Finset.min'_le S_deg M hM_mem
  have hW_ge_m : ∀ w ∈ W, w ≠ 0 → m ≤ w.natDegree := by
    intro w hwW hw0
    exact Finset.min'_le S_deg w.natDegree
      (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hdeg w hwW)), w, hwW, hw0, rfl⟩)
  let W1 : Submodule k (Polynomial k) := W ⊔ Submodule.span k {Polynomial.X * g}
  have hW_lt_W1 : W < W1 :=
    lt_of_le_of_ne le_sup_left fun h => hXg_not (h ▸ Submodule.mem_sup_right (Submodule.subset_span (Set.mem_singleton _)))
  have hW1_le_W' : W1 ≤ W' := sup_le le_sup_left (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hXg_in))
  have hW1_eq_W' : W1 = W' := by
    have hlt1 : Module.finrank k W < Module.finrank k W1 := Submodule.finrank_lt_finrank_of_lt hW_lt_W1
    have hle1 : Module.finrank k W1 ≤ Module.finrank k W' := Submodule.finrank_mono hW1_le_W'
    have hfin_eq : Module.finrank k W1 = Module.finrank k W' := by omega
    exact Submodule.eq_of_le_of_finrank_eq hW1_le_W' hfin_eq
  -- Every w ∈ W with natDegree < M satisfies X * w ∈ W
  have hX_shift : ∀ w ∈ W, w.natDegree < M → Polynomial.X * w ∈ W := by
    intro w hwW hwlt
    have hXw_in : Polynomial.X * w ∈ W1 := hW1_eq_W'.symm ▸
      Submodule.mem_sup_right (Submodule.mem_map_of_mem hwW)
    rcases Submodule.mem_sup.mp hXw_in with ⟨u, huW, v, hv, heq_v⟩
    rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
    have hc0 : c = 0 := by
      by_contra hne_c
      have hcoeff := congrArg (fun p : Polynomial k => p.coeff (M + 1)) heq_v
      have hlhs : (Polynomial.X * w).coeff (M + 1) = 0 := by
        rw [Polynomial.coeff_X_mul]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt hwlt
      have hu0 : u.coeff (M + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt ((hW_le_M u huW).trans_lt (Nat.lt_succ_self M))
      have hXg_lc : (Polynomial.X * g).coeff (M + 1) ≠ 0 := by
        rw [← hXg_deg]; exact Polynomial.leadingCoeff_ne_zero.mpr (mul_ne_zero Polynomial.X_ne_zero hg0)
      rw [Polynomial.coeff_add, Polynomial.coeff_smul, smul_eq_mul, hlhs, hu0, zero_add] at hcoeff
      exact mul_ne_zero hne_c hXg_lc hcoeff
    rw [hc0, zero_smul, add_zero] at heq_v
    exact heq_v ▸ huW
  -- X ^ j * q ∈ W for all j ≤ M - m
  have hXq_mem : ∀ j : ℕ, j ≤ M - m → Polynomial.X ^ j * q ∈ W := by
    intro j
    induction j with
    | zero => intro _; simpa using hqW
    | succ j ih =>
      intro hj
      have hprev : Polynomial.X ^ j * q ∈ W := ih (by omega)
      have hprev_deg : (Polynomial.X ^ j * q).natDegree < M := by
        rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
          Polynomial.natDegree_X_pow, hqdeg]; omega
      have := hX_shift _ hprev hprev_deg
      rwa [← mul_assoc, ← pow_succ'] at this
  -- Linear independence of {X ^ j * q | j < M - m + 1} in W
  let fam : Fin (M - m + 1) → W := fun j => ⟨Polynomial.X ^ j.1 * q, hXq_mem j.1 (by omega)⟩
  have hli : LinearIndependent k fam := by
    rw [linearIndependent_iff']
    intro s c hsum
    by_contra hnot
    push Not at hnot
    let T : Finset (Fin (M - m + 1)) := s.filter (fun j => c j ≠ 0)
    have hT_ne : T.Nonempty := by
      obtain ⟨j, hj, hcj⟩ := hnot
      exact ⟨j, Finset.mem_filter.mpr ⟨hj, hcj⟩⟩
    let jmax := T.max' hT_ne
    have hjmax_mem : jmax ∈ T := Finset.max'_mem T hT_ne
    have hcjmax : c jmax ≠ 0 := (Finset.mem_filter.mp hjmax_mem).2
    have hval : (∑ j ∈ s, c j • (fam j).1) = 0 := by
      have := congrArg Subtype.val hsum
      simpa [Submodule.coe_sum, SetLike.val_smul] using this
    have hcoeff := congrArg (fun p : Polynomial k => p.coeff (jmax.1 + m)) hval
    rw [Polynomial.finsetSum_coeff, Polynomial.coeff_zero] at hcoeff
    rw [Finset.sum_eq_single jmax] at hcoeff
    · simp only [fam, Polynomial.coeff_smul, smul_eq_mul, Polynomial.coeff_X_pow_mul'] at hcoeff
      have hle : jmax.1 ≤ jmax.1 + m := Nat.le_add_right _ _
      rw [if_pos hle, Nat.add_sub_cancel_left] at hcoeff
      have hqlc : q.coeff m ≠ 0 := by rw [← hqdeg]; exact Polynomial.leadingCoeff_ne_zero.mpr hq0
      exact mul_ne_zero hcjmax hqlc hcoeff
    · intro j hjs hjne
      by_cases hcj : c j = 0
      · simp [hcj]
      · have hjT : j ∈ T := Finset.mem_filter.mpr ⟨hjs, hcj⟩
        have hjle : j ≤ jmax := Finset.le_max' T j hjT
        have hjlt : j.1 < jmax.1 := lt_of_le_of_ne hjle (fun h => hjne (Fin.ext h))
        simp only [fam, Polynomial.coeff_smul, smul_eq_mul]
        have hdeg_lt : (Polynomial.X ^ j.1 * q).natDegree < jmax.1 + m := by
          rw [Polynomial.natDegree_mul (pow_ne_zero _ Polynomial.X_ne_zero) hq0,
            Polynomial.natDegree_X_pow, hqdeg]; omega
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt, mul_zero]
    · intro hni; exact absurd (Finset.mem_filter.mp hjmax_mem).1 hni
  have hdim_ge : M - m + 1 ≤ Module.finrank k W := by
    have := hli.fintype_card_le_finrank
    simpa using this
  have hdim_le : Module.finrank k W ≤ M - m + 1 :=
    finrank_le_of_degree_bounds W m (M - m) fun w hwW hw0 =>
      ⟨hW_ge_m w hwW hw0, by have := hW_le_M w hwW; omega⟩
  have hdim_eq : M - m + 1 = Module.finrank k W := by omega
  have hspan_top : Submodule.span k (Set.range fam) = ⊤ := by
    have hfin_span : Module.finrank k (Submodule.span k (Set.range fam)) = Module.finrank k W := by
      rw [finrank_span_eq_card hli, Fintype.card_fin, hdim_eq]
    exact Submodule.eq_top_of_finrank_eq hfin_span
  have hq_div_W : ∀ w ∈ W, q ∣ w := by
    intro w hwW
    have hmem : (⟨w, hwW⟩ : W) ∈ Submodule.span k (Set.range fam) := by
      rw [hspan_top]; trivial
    have hq_div_span : ∀ x : W, x ∈ Submodule.span k (Set.range fam) → q ∣ x.1 := by
      intro x hx
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨j, rfl⟩
        exact ⟨Polynomial.X ^ j.1, by simp [fam, mul_comm]⟩
      · exact dvd_zero q
      · intro a b _ _ ha hb
        exact dvd_add ha hb
      · intro c a _ ha
        rcases ha with ⟨r, hr⟩
        refine ⟨Polynomial.C c * r, ?_⟩
        change c • a.1 = q * (Polynomial.C c * r)
        rw [hr, Polynomial.smul_eq_C_mul]
        ring
    exact hq_div_span ⟨w, hwW⟩ hmem
  refine ⟨q, m, M, hq0, hqdeg, hm_le_M, hM_le_e, hdim_eq,
    fun w hw => ⟨hW_le_M w hw, hq_div_W w hw⟩, ?_⟩
  intro w hw
  have hw1 : w ∈ W1 := hW1_eq_W'.symm ▸ hw
  rcases Submodule.mem_sup.mp hw1 with ⟨u, huW, v, hv, rfl⟩
  rcases Submodule.mem_span_singleton.mp hv with ⟨c, rfl⟩
  refine ⟨?_, ?_⟩
  · calc (u + c • (Polynomial.X * g)).natDegree
        ≤ max u.natDegree (c • (Polynomial.X * g)).natDegree := Polynomial.natDegree_add_le _ _
      _ ≤ M + 1 := by
          apply max_le
          · exact (hW_le_M u huW).trans (Nat.le_succ M)
          · exact (Polynomial.natDegree_smul_le c _).trans (le_of_eq hXg_deg)
  · apply dvd_add (hq_div_W u huW)
    rcases hq_div_W g hgW with ⟨r, hr⟩
    refine ⟨Polynomial.C c * Polynomial.X * r, ?_⟩
    rw [hr, Polynomial.smul_eq_C_mul]
    ring

/- ### Applying growth & persistence to homogeneous ideals in `k[x, y]` -/

private lemma growth_and_persistence_ideal {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin 2) k)) (e : ℕ) (ha : 1 ≤ hilbertFunction I e) :
    hilbertFunction I e + 1 ≤ hilbertFunction I (e + 1) ∧
      (hilbertFunction I (e + 1) = hilbertFunction I e + 1 →
        ∃ (q : Polynomial k) (m M : ℕ), q ≠ 0 ∧ q.natDegree = m ∧ m ≤ M ∧ M ≤ e ∧
          M - m + 1 = hilbertFunction I e ∧
          (∀ p ∈ I, p.IsHomogeneous (e + 1) →
            (dehom (e + 1) p).natDegree ≤ M + 1 ∧ q ∣ dehom (e + 1) p)) := by
  let V : ℕ → Submodule k (MvPolynomial (Fin 2) k) :=
    fun r => Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin 2) k r
  let W : Submodule k (Polynomial k) := (V e).map (dehom e)
  let Wnext : Submodule k (Polynomial k) := (V (e + 1)).map (dehom (e + 1))
  let W' : Submodule k (Polynomial k) := W ⊔ W.map (LinearMap.mulLeft k Polynomial.X)
  have hinj_e : Function.Injective ((dehom e).domRestrict (V e)) := by
    intro a b hab
    exact Subtype.ext (dehom_injOn_hom a.2.2 b.2.2 hab)
  have hinj_next : Function.Injective ((dehom (e + 1)).domRestrict (V (e + 1))) := by
    intro a b hab
    exact Subtype.ext (dehom_injOn_hom a.2.2 b.2.2 hab)
  have hdim_W : Module.finrank k W = hilbertFunction I e := by
    have heq : V e ≃ₗ[k] W :=
      (LinearEquiv.ofInjective ((dehom e).domRestrict (V e)) hinj_e).trans
        (LinearEquiv.ofEq _ _ (by ext x; simp [W]))
    exact heq.finrank_eq.symm
  have hdim_Wnext : Module.finrank k Wnext = hilbertFunction I (e + 1) := by
    have heq : V (e + 1) ≃ₗ[k] Wnext :=
      (LinearEquiv.ofInjective ((dehom (e + 1)).domRestrict (V (e + 1))) hinj_next).trans
        (LinearEquiv.ofEq _ _ (by ext x; simp [Wnext]))
    exact heq.finrank_eq.symm
  have hW_deg : ∀ w ∈ W, w.natDegree ≤ e := by
    rintro w ⟨p, _, rfl⟩
    exact natDegree_dehom_le e p
  have hWnext_deg : ∀ w ∈ Wnext, w.natDegree ≤ e + 1 := by
    rintro w ⟨p, _, rfl⟩
    exact natDegree_dehom_le (e + 1) p
  have hW'_le : W' ≤ Wnext := by
    apply sup_le
    · rintro w ⟨p, ⟨hpI, hphom⟩, rfl⟩
      refine ⟨X 1 * p, ⟨I.mul_mem_left _ hpI, ?_⟩, dehom_X1_mul e p⟩
      simpa [add_comm] using (isHomogeneous_X k (1 : Fin 2)).mul hphom
    · rintro w ⟨_, ⟨p, ⟨hpI, hphom⟩, rfl⟩, rfl⟩
      refine ⟨X 0 * p, ⟨I.mul_mem_left _ hpI, ?_⟩, dehom_X0_mul e p⟩
      simpa [add_comm] using (isHomogeneous_X k (0 : Fin 2)).mul hphom
  have : Module.Finite k Wnext := finite_of_natDegree_le Wnext (e + 1) hWnext_deg
  have ⟨hgrow, hpers⟩ := poly_subspace_growth_and_persistence W e hW_deg (by omega)
  have hW'_dim_le : Module.finrank k W' ≤ Module.finrank k Wnext := Submodule.finrank_mono hW'_le
  dsimp only [W'] at hW'_dim_le
  refine ⟨by omega, ?_⟩
  intro heq
  have hW'_dim_eq : Module.finrank k W' = Module.finrank k Wnext := by
    dsimp only [W']; omega
  have hW'_eq_Wnext : W' = Wnext := Submodule.eq_of_le_of_finrank_eq hW'_le hW'_dim_eq
  obtain ⟨q, m, M, hq0, hqdeg, hmM, hMe, hdim, _, hW'_prop⟩ := hpers (by omega)
  refine ⟨q, m, M, hq0, hqdeg, hmM, hMe, by omega, ?_⟩
  intro p hpI hphom
  have hmem : dehom (e + 1) p ∈ W' := hW'_eq_Wnext ▸ Submodule.mem_map_of_mem ⟨hpI, hphom⟩
  exact hW'_prop _ hmem

/- ### Regular sequence coprimality and Koszul bound for `c = 2` -/

private lemma regular_two_facts {k : Type*} [Field k] {d : Fin 2 → ℕ}
    {f : Fin 2 → MvPolynomial (Fin 2) k} (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) k) (List.ofFn f)) :
    f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ 1 ≤ d 0 ∧
      (∀ a b : MvPolynomial (Fin 2) k, a * f 1 = b * f 0 → a ∈ Ideal.span {f 0}) := by
  have hf0_ne : f 0 ≠ 0 := regular_first_ne_zero (by omega) hf
  have hmod : ∀ a b : MvPolynomial (Fin 2) k, a * f 1 = b * f 0 → a ∈ Ideal.span {f 0} := by
    intro a b hab
    have hreg1 := hf.regular_mod_prev 1 (by simp)
    have htake : (List.ofFn f).take 1 = [f 0] := by simp [List.ofFn_succ]
    have hget : (List.ofFn f)[1] = f 1 := by simp
    have hmem : (List.ofFn f)[1] • a ∈
        (Ideal.ofList ((List.ofFn f).take 1) • ⊤ : Submodule (MvPolynomial (Fin 2) k) _) := by
      simp only [htake, hget, Ideal.ofList_singleton, Ideal.smul_top_eq_map,
        Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_self]
      rw [smul_eq_mul, mul_comm, hab]
      exact Ideal.mem_span_singleton.mpr ⟨b, mul_comm _ _⟩
    have hq : (List.ofFn f)[1] • (Submodule.Quotient.mk a :
        MvPolynomial (Fin 2) k ⧸ (Ideal.ofList ((List.ofFn f).take 1) • ⊤ :
          Submodule (MvPolynomial (Fin 2) k) _)) =
        (List.ofFn f)[1] • Submodule.Quotient.mk (0 : MvPolynomial (Fin 2) k) := by
      rw [Submodule.Quotient.mk_zero, smul_zero, ← Submodule.Quotient.mk_smul,
        Submodule.Quotient.mk_eq_zero]
      exact hmem
    have hq0 := hreg1 hq
    have ha0 := (Submodule.Quotient.eq' _).mp hq0
    simp only [add_zero, neg_mem_iff, htake, Ideal.ofList_singleton, Ideal.smul_top_eq_map,
      Algebra.algebraMap_self, Ideal.map_id, Submodule.restrictScalars_self] at ha0
    exact ha0
  have hd0_pos : 1 ≤ d 0 := by
    by_contra h0
    have hd0 : d 0 = 0 := by omega
    have hfeq : f 0 = C ((f 0).coeff 0) := by
      ext u
      by_cases hu : u = 0
      · subst hu; simp
      · have hdeg : u.degree ≠ 0 := by
          rw [fin2_degree_eq]
          intro hsum
          apply hu
          ext j; fin_cases j <;> simp <;> omega
        have hzero : (f 0).coeff u = 0 := by
          by_contra hne; exact hdeg (hd0 ▸ isHomogeneous_degree (hfd 0) hne)
        simp [hzero, coeff_C, Ne.symm hu]
    have hc_ne : (f 0).coeff 0 ≠ 0 := by
      intro h; apply hf0_ne; rw [hfeq, h, map_zero]
    apply hf.top_ne_smul
    rw [eq_comm, Submodule.eq_top_iff']
    intro x
    have h1 : (1 : MvPolynomial (Fin 2) k) ∈ Ideal.ofList (List.ofFn f) := by
      have hf0_in : f 0 ∈ Ideal.ofList (List.ofFn f) :=
        Ideal.subset_span (by simp [List.ofFn_succ])
      have h1eq : (1 : MvPolynomial (Fin 2) k) = C ((f 0).coeff 0)⁻¹ * f 0 := by
        conv_rhs => rhs; rw [hfeq]
        rw [← map_mul, inv_mul_cancel₀ hc_ne, map_one]
      rw [h1eq]
      exact Ideal.mul_mem_left _ _ hf0_in
    have hx : x ∈ Ideal.ofList (List.ofFn f) := by
      simpa using Ideal.mul_mem_left _ x h1
    simpa [Ideal.smul_top_eq_map] using hx
  have hf1_ne : f 1 ≠ 0 := by
    intro h1
    have h1_in : (1 : MvPolynomial (Fin 2) k) ∈ Ideal.span {f 0} :=
      hmod 1 0 (by simp [h1])
    rcases Ideal.mem_span_singleton.mp h1_in with ⟨q, hq⟩
    have hcoeff := congrArg (fun p : MvPolynomial (Fin 2) k => p.coeff 0) hq
    rw [coeff_one, if_pos rfl, coeff_mul] at hcoeff
    have hsum0 : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (0 : Fin 2 →₀ ℕ),
        (f 0).coeff x.1 * q.coeff x.2 = 0 := by
      refine Finset.sum_eq_zero fun x hx => ?_
      have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hx1 : x.1 = 0 := add_eq_zero.mp hadd |>.1
      rw [hx1]
      have hf00 : (f 0).coeff 0 = 0 := by
        by_contra hne
        have := isHomogeneous_degree (hfd 0) hne
        simp at this
        omega
      rw [hf00, zero_mul]
    rw [hsum0] at hcoeff
    exact one_ne_zero hcoeff
  exact ⟨hf0_ne, hf1_ne, hd0_pos, hmod⟩

private lemma no_common_hom_factor {k : Type*} [Field k] {d : Fin 2 → ℕ}
    {f : Fin 2 → MvPolynomial (Fin 2) k} (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) k) (List.ofFn f))
    {P G₀ G₁ : MvPolynomial (Fin 2) k} {r : ℕ} (hr : 1 ≤ r) (hrd : r ≤ d 0)
    (hG₀ : G₀.IsHomogeneous (d 0 - r))
    (hf0 : f 0 = P * G₀) (hf1 : f 1 = P * G₁) : False := by
  obtain ⟨hf0_ne, _, _, hmod⟩ := regular_two_facts hfd hf
  have hmul : G₀ * f 1 = G₁ * f 0 := by rw [hf0, hf1]; ring
  have hmem : G₀ ∈ Ideal.span {f 0} := hmod G₀ G₁ hmul
  rcases Ideal.mem_span_singleton.mp hmem with ⟨s, hs⟩
  have hG₀_ne : G₀ ≠ 0 := by
    intro h0; apply hf0_ne; rw [hf0, h0, mul_zero]
  obtain ⟨u, hu⟩ : ∃ u, G₀.coeff u ≠ 0 := by
    by_contra h; push Not at h; apply hG₀_ne; ext u; exact h u
  have hudeg : u.degree = d 0 - r := isHomogeneous_degree hG₀ hu
  rw [hs, coeff_mul] at hu
  obtain ⟨⟨v, w⟩, hvw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
  have hvdeg : v.degree = d 0 := isHomogeneous_degree (hfd 0) (left_ne_zero_of_mul hne)
  have hadd : v + w = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hvw
  have hdeg_add : v.degree + w.degree = u.degree := by
    rw [← hadd]; simp only [fin2_degree_eq, Finsupp.add_apply]; omega
  omega

private lemma strict_decrease_of_reg2 {k : Type*} [Field k] {d : Fin 2 → ℕ} (hd : Monotone d)
    (I : Ideal (MvPolynomial (Fin 2) k))
    (f : Fin 2 → MvPolynomial (Fin 2) k) (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hfI : ∀ i, f i ∈ I)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) k) (List.ofFn f))
    {e : ℕ} (he : d 1 ≤ e + 1) (ha_pos : 1 ≤ hilbertFunction I e)
    (ha_lt : hilbertFunction I e < e + 1) :
    hilbertFunction I e + 2 ≤ hilbertFunction I (e + 1) := by
  obtain ⟨hgrow, hpers⟩ := growth_and_persistence_ideal I e ha_pos
  by_contra hlt
  have heq : hilbertFunction I (e + 1) = hilbertFunction I e + 1 := by omega
  obtain ⟨q, m, M, hq0, hqdeg, hmM, hMe, hdim, hdiv⟩ := hpers heq
  obtain ⟨hf0_ne, hf1_ne, hd0_pos, _⟩ := regular_two_facts hfd hf
  have hd01 : d 0 ≤ d 1 := hd (by decide : (0 : Fin 2) ≤ 1)
  by_cases hMlt : M < e
  · -- Case 1: M < e, so every p ∈ I_{e+1} has deg(dehom p) ≤ M + 1 ≤ e, i.e. X 1 ∣ p
    have hX1_div_of_le : ∀ (s : ℕ) (p : MvPolynomial (Fin 2) k),
        p.IsHomogeneous s → (∀ u ∈ p.support, 1 ≤ u 1) →
        ∃ g : MvPolynomial (Fin 2) k, g.IsHomogeneous (s - 1) ∧ p = X 1 * g := by
      intro s p hphom h1
      let g : MvPolynomial (Fin 2) k :=
        ∑ u ∈ p.support, monomial (u - Finsupp.single 1 1) (p.coeff u)
      refine ⟨g, ?_, ?_⟩
      · refine IsHomogeneous.sum p.support _ (s - 1) fun u hu => ?_
        apply isHomogeneous_monomial_of_deg
        have hu1 : 1 ≤ u 1 := h1 u hu
        have hudeg : u.degree = s := isHomogeneous_degree hphom (mem_support_iff.mp hu)
        rw [fin2_degree_eq] at hudeg ⊢
        simp only [Finsupp.tsub_apply, Finsupp.single_eq_same,
          Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1)]
        omega
      · ext v
        rw [mul_comm, X, coeff_mul_monomial']
        split_ifs with hle
        · simp only [g, coeff_sum, coeff_monomial, mul_one]
          by_cases hv : v ∈ p.support
          · rw [Finset.sum_eq_single v]
            · simp
            · intro u hu huv
              have hne : u - Finsupp.single 1 1 ≠ v - Finsupp.single 1 1 := by
                intro heq_sub
                apply huv
                have hu1 : 1 ≤ u 1 := h1 u hu
                have hv1 : 1 ≤ v 1 := by
                  have := Finsupp.le_def.mp hle 1
                  simpa using this
                have h0 := congrArg (fun w : Fin 2 →₀ ℕ => w 0) heq_sub
                have h1' := congrArg (fun w : Fin 2 →₀ ℕ => w 1) heq_sub
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                  Nat.sub_zero] at h0
                simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h1'
                ext j; fin_cases j
                · exact h0
                · exact (by omega : u 1 = v 1)
              simp [hne]
            · intro hni; exact absurd hv hni
          · rw [notMem_support_iff.mp hv, eq_comm]
            refine Finset.sum_eq_zero fun u hu => ?_
            have hne : u - Finsupp.single 1 1 ≠ v - Finsupp.single 1 1 := by
              intro heq_sub
              apply hv
              have hu1 : 1 ≤ u 1 := h1 u hu
              have hv1 : 1 ≤ v 1 := by
                have := Finsupp.le_def.mp hle 1
                simpa using this
              have h0 := congrArg (fun w : Fin 2 →₀ ℕ => w 0) heq_sub
              have h1' := congrArg (fun w : Fin 2 →₀ ℕ => w 1) heq_sub
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1),
                Nat.sub_zero] at h0
              simp only [Finsupp.tsub_apply, Finsupp.single_eq_same] at h1'
              have huv : u = v := by
                ext j; fin_cases j
                · exact h0
                · exact (by omega : u 1 = v 1)
              rwa [← huv]
            simp [hne]
        · by_contra hne
          have hv1 : 1 ≤ v 1 := h1 v (mem_support_iff.mpr hne)
          apply hle
          rw [Finsupp.le_def]
          intro j
          fin_cases j
          · simp
          · simpa using hv1
    have hX1_div_f : ∀ i : Fin 2, ∀ u ∈ (f i).support, 1 ≤ u 1 := by
      intro i u hu
      let r := e + 1 - d i
      have hpI : X 0 ^ r * f i ∈ I := I.mul_mem_left _ (hfI i)
      have hdi : d i ≤ e + 1 := by
        by_cases hi : i = 0
        · subst hi; omega
        · have hi1 : i = 1 := Fin.ext (by have := i.isLt; have : i.1 ≠ 0 := fun h => hi (Fin.ext h); omega)
          subst hi1; omega
      have hphom : (X 0 ^ r * f i).IsHomogeneous (e + 1) := by
        have : r + d i = e + 1 := by dsimp [r]; omega
        rw [← this]
        simpa using ((isHomogeneous_X k (0 : Fin 2)).pow r).mul (hfd i)
      have hdeg_le := (hdiv _ hpI hphom).1
      by_contra hlt1
      have hu1 : u 1 = 0 := by omega
      have hu0 : u 0 = d i := by
        have := isHomogeneous_degree (hfd i) (mem_support_iff.mp hu)
        rw [fin2_degree_eq] at this; omega
      have hcoeff_ne : (X 0 ^ r * f i).coeff (exp2 (e + 1) (e + 1)) ≠ 0 := by
        have hexp : exp2 (e + 1) (e + 1) = Finsupp.single 0 r + u := by
          ext j; fin_cases j <;> simp [exp2, r] <;> omega
        rw [hexp, X_pow_eq_monomial, mul_comm, coeff_mul_monomial']
        have hle : Finsupp.single 0 r ≤ Finsupp.single 0 r + u := le_self_add
        rw [if_pos hle, add_tsub_cancel_left, mul_one]
        exact mem_support_iff.mp hu
      have hcoeff0 : (dehom (e + 1) (X 0 ^ r * f i)).coeff (e + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [coeff_dehom, if_pos (le_refl _)] at hcoeff0
      exact hcoeff_ne hcoeff0
    obtain ⟨G₀, hG₀, hfeq0⟩ := hX1_div_of_le (d 0) (f 0) (hfd 0) (hX1_div_f 0)
    obtain ⟨G₁, _, hfeq1⟩ := hX1_div_of_le (d 1) (f 1) (hfd 1) (hX1_div_f 1)
    exact no_common_hom_factor hfd hf (r := 1) (le_refl 1) hd0_pos hG₀ hfeq0 hfeq1
  · -- Case 2: M = e, so m ≥ 1 and q ∣ dehom (d i) (f i) for i = 0, 1
    have hMeq : M = e := by omega
    have hm_pos : 1 ≤ m := by omega
    have hq_div_f : ∀ i : Fin 2, q ∣ dehom (d i) (f i) := by
      intro i
      let r := e + 1 - d i
      have hsum : d i + r = e + 1 := by fin_cases i <;> dsimp [r] <;> omega
      have hpI : X 1 ^ r * f i ∈ I := I.mul_mem_left _ (hfI i)
      have hphom : (X 1 ^ r * f i).IsHomogeneous (e + 1) := by
        rw [← hsum, add_comm]
        simpa using ((isHomogeneous_X k (1 : Fin 2)).pow r).mul (hfd i)
      have hdvd := (hdiv _ hpI hphom).2
      rw [← hsum, dehom_X1_pow_mul] at hdvd
      exact hdvd
    obtain ⟨u₀, hu₀⟩ := hq_div_f 0
    obtain ⟨u₁, hu₁⟩ := hq_div_f 1
    have hdehom0_ne : dehom (d 0) (f 0) ≠ 0 := by
      intro h0
      exact hf0_ne (dehom_injOn_hom (hfd 0) (isHomogeneous_zero _ _ _) (by simpa using h0))
    have hu₀_ne : u₀ ≠ 0 := by
      intro h0; apply hdehom0_ne; rw [hu₀, h0, mul_zero]
    have hdeg_le0 : m + u₀.natDegree ≤ d 0 := by
      have := natDegree_dehom_le (d 0) (f 0)
      rw [hu₀, Polynomial.natDegree_mul hq0 hu₀_ne, hqdeg] at this
      exact this
    have hm_le_d0 : m ≤ d 0 := by omega
    have hu₀_deg : u₀.natDegree ≤ d 0 - m := by omega
    have hu₁_deg : u₁.natDegree ≤ d 1 - m := by
      by_cases hu₁0 : u₁ = 0
      · rw [hu₁0, Polynomial.natDegree_zero]; exact Nat.zero_le _
      · have := natDegree_dehom_le (d 1) (f 1)
        rw [hu₁, Polynomial.natDegree_mul hq0 hu₁0, hqdeg] at this
        omega
    let P : MvPolynomial (Fin 2) k := homog m q
    let G₀ : MvPolynomial (Fin 2) k := homog (d 0 - m) u₀
    let G₁ : MvPolynomial (Fin 2) k := homog (d 1 - m) u₁
    have hP_hom : P.IsHomogeneous m := homog_isHomogeneous m q
    have hG₀_hom : G₀.IsHomogeneous (d 0 - m) := homog_isHomogeneous (d 0 - m) u₀
    have hG₁_hom : G₁.IsHomogeneous (d 1 - m) := homog_isHomogeneous (d 1 - m) u₁
    have hf0_eq : f 0 = P * G₀ := by
      apply dehom_injOn_hom (hfd 0)
      · have hsum : m + (d 0 - m) = d 0 := by omega
        rw [← hsum]; exact hP_hom.mul hG₀_hom
      · have hsum : m + (d 0 - m) = d 0 := by omega
        calc dehom (d 0) (f 0)
            = q * u₀ := hu₀
          _ = dehom m P * dehom (d 0 - m) G₀ := by
              rw [dehom_homog (le_of_eq hqdeg), dehom_homog hu₀_deg]
          _ = dehom (m + (d 0 - m)) (P * G₀) := (dehom_mul hP_hom hG₀_hom).symm
          _ = dehom (d 0) (P * G₀) := by rw [hsum]
    have hf1_eq : f 1 = P * G₁ := by
      apply dehom_injOn_hom (hfd 1)
      · have hsum : m + (d 1 - m) = d 1 := by omega
        rw [← hsum]; exact hP_hom.mul hG₁_hom
      · have hsum : m + (d 1 - m) = d 1 := by omega
        calc dehom (d 1) (f 1)
            = q * u₁ := hu₁
          _ = dehom m P * dehom (d 1 - m) G₁ := by
              rw [dehom_homog (le_of_eq hqdeg), dehom_homog hu₁_deg]
          _ = dehom (m + (d 1 - m)) (P * G₁) := (dehom_mul hP_hom hG₁_hom).symm
          _ = dehom (d 1) (P * G₁) := by rw [hsum]
    exact no_common_hom_factor hfd hf hm_pos hm_le_d0 hG₀_hom hf0_eq hf1_eq

/- ### Koszul lower bound on `hilbertFunction I e` for `c = 2` -/

private lemma koszul_lower_bound {k : Type*} [Field k] {d : Fin 2 → ℕ} (hd : Monotone d)
    (I : Ideal (MvPolynomial (Fin 2) k))
    (f : Fin 2 → MvPolynomial (Fin 2) k) (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hfI : ∀ i, f i ∈ I)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) k) (List.ofFn f)) (e : ℕ) :
    (e + 1) - (min (e + 1) (d 0) - (e + 1 - d 1)) ≤ hilbertFunction I e := by
  obtain ⟨hf0_ne, _, hd0_pos, hmod⟩ := regular_two_facts hfd hf
  have hd01 : d 0 ≤ d 1 := hd (by decide : (0 : Fin 2) ≤ 1)
  let V_I : Submodule k (MvPolynomial (Fin 2) k) :=
    Submodule.restrictScalars k I ⊓ homogeneousSubmodule (Fin 2) k e
  have : Module.Finite k (homogeneousSubmodule (Fin 2) k e) := finite_hom2 k e
  let V0 : Submodule k (MvPolynomial (Fin 2) k) :=
    if d 0 ≤ e then homogeneousSubmodule (Fin 2) k (e - d 0) else ⊥
  let V1 : Submodule k (MvPolynomial (Fin 2) k) :=
    if d 1 ≤ e then homogeneousSubmodule (Fin 2) k (e - d 1) else ⊥
  let V01 : Submodule k (MvPolynomial (Fin 2) k) :=
    if d 0 + d 1 ≤ e then homogeneousSubmodule (Fin 2) k (e - d 0 - d 1) else ⊥
  have hfin_V0 : Module.finrank k V0 = if d 0 ≤ e then e - d 0 + 1 else 0 := by
    by_cases h : d 0 ≤ e
    · rw [if_pos h]
      exact (LinearEquiv.ofEq V0 _ (if_pos h)).finrank_eq.trans (finrank_hom2 k (e - d 0))
    · rw [if_neg h]
      exact (LinearEquiv.ofEq V0 ⊥ (if_neg h)).finrank_eq.trans (finrank_bot k (MvPolynomial (Fin 2) k))
  have hfin_V1 : Module.finrank k V1 = if d 1 ≤ e then e - d 1 + 1 else 0 := by
    by_cases h : d 1 ≤ e
    · rw [if_pos h]
      exact (LinearEquiv.ofEq V1 _ (if_pos h)).finrank_eq.trans (finrank_hom2 k (e - d 1))
    · rw [if_neg h]
      exact (LinearEquiv.ofEq V1 ⊥ (if_neg h)).finrank_eq.trans (finrank_bot k (MvPolynomial (Fin 2) k))
  have hfin_V01 : Module.finrank k V01 = if d 0 + d 1 ≤ e then e - d 0 - d 1 + 1 else 0 := by
    by_cases h : d 0 + d 1 ≤ e
    · rw [if_pos h]
      exact (LinearEquiv.ofEq V01 _ (if_pos h)).finrank_eq.trans (finrank_hom2 k (e - d 0 - d 1))
    · rw [if_neg h]
      exact (LinearEquiv.ofEq V01 ⊥ (if_neg h)).finrank_eq.trans (finrank_bot k (MvPolynomial (Fin 2) k))
  have : Module.Finite k V0 := by
    by_cases h : d 0 ≤ e
    · have := finite_hom2 k (e - d 0)
      exact Module.Finite.equiv (LinearEquiv.ofEq _ V0 (if_pos h).symm)
    · exact Module.Finite.equiv (LinearEquiv.ofEq (⊥ : Submodule k _) V0 (if_neg h).symm)
  have : Module.Finite k V1 := by
    by_cases h : d 1 ≤ e
    · have := finite_hom2 k (e - d 1)
      exact Module.Finite.equiv (LinearEquiv.ofEq _ V1 (if_pos h).symm)
    · exact Module.Finite.equiv (LinearEquiv.ofEq (⊥ : Submodule k _) V1 (if_neg h).symm)
  have : Module.Finite k V01 := by
    by_cases h : d 0 + d 1 ≤ e
    · have := finite_hom2 k (e - d 0 - d 1)
      exact Module.Finite.equiv (LinearEquiv.ofEq _ V01 (if_pos h).symm)
    · exact Module.Finite.equiv (LinearEquiv.ofEq (⊥ : Submodule k _) V01 (if_neg h).symm)
  have hV0_hom : ∀ g : V0, (g.1 * f 0).IsHomogeneous e := by
    intro ⟨g, hg⟩
    change (g * f 0).IsHomogeneous e
    by_cases h : d 0 ≤ e
    · simp only [V0, if_pos h] at hg
      have hsum : e - d 0 + d 0 = e := by omega
      rw [← hsum]
      exact hg.mul (hfd 0)
    · simp only [V0, if_neg h, Submodule.mem_bot] at hg
      rw [hg, zero_mul]
      exact isHomogeneous_zero _ _ e
  have hV1_hom : ∀ g : V1, (g.1 * f 1).IsHomogeneous e := by
    intro ⟨g, hg⟩
    change (g * f 1).IsHomogeneous e
    by_cases h : d 1 ≤ e
    · simp only [V1, if_pos h] at hg
      have hsum : e - d 1 + d 1 = e := by omega
      rw [← hsum]
      exact hg.mul (hfd 1)
    · simp only [V1, if_neg h, Submodule.mem_bot] at hg
      rw [hg, zero_mul]
      exact isHomogeneous_zero _ _ e
  let φ : (V0 × V1) →ₗ[k] V_I :=
    { toFun := fun p =>
        ⟨p.1.1 * f 0 + p.2.1 * f 1,
          I.add_mem (I.mul_mem_left _ (hfI 0)) (I.mul_mem_left _ (hfI 1)),
          (hV0_hom p.1).add (hV1_hom p.2)⟩
      map_add' := fun a b => by apply Subtype.ext; dsimp; ring
      map_smul' := fun c a => by
        apply Subtype.ext
        change (c • a.1.1) * f 0 + (c • a.2.1) * f 1 = c • (a.1.1 * f 0 + a.2.1 * f 1)
        rw [smul_add, smul_mul_assoc, smul_mul_assoc] }
  -- Show ker φ has finrank ≤ finrank V01 by constructing an injection ker φ → V01
  have hker_le : Module.finrank k (LinearMap.ker φ) ≤ Module.finrank k V01 := by
    have hdiv_hom : ∀ p : LinearMap.ker φ, ∃ r : V01, p.1.2.1 = r.1 * f 0 := by
      intro ⟨⟨⟨g0, hg0⟩, ⟨g1, hg1⟩⟩, hpker⟩
      have hzero : g0 * f 0 + g1 * f 1 = 0 := congrArg Subtype.val hpker
      have hmul : g1 * f 1 = (-g0) * f 0 := by
        calc g1 * f 1 = -(g0 * f 0) := eq_neg_of_add_eq_zero_right hzero
          _ = (-g0) * f 0 := by ring
      obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp (hmod g1 (-g0) hmul)
      by_cases h01 : d 0 + d 1 ≤ e
      · have hd1 : d 1 ≤ e := by omega
        simp only [V1, if_pos hd1] at hg1
        let r := homogeneousComponent (e - d 0 - d 1) s
        have hr_hom : r.IsHomogeneous (e - d 0 - d 1) := homogeneousComponent_isHomogeneous _ _
        have hr_mem : r ∈ V01 := by simp only [V01, if_pos h01]; exact hr_hom
        refine ⟨⟨r, hr_mem⟩, ?_⟩
        -- Compare homogeneousComponent (e - d 1) of g1 = f 0 * s
        have hcomp : homogeneousComponent (e - d 1) g1 = r * f 0 := by
          ext u
          rw [coeff_homogeneousComponent]
          by_cases hu : u.degree = e - d 1
          · rw [if_pos hu, hs, coeff_mul, mul_comm r (f 0), coeff_mul]
            refine Finset.sum_congr rfl fun x hx => ?_
            have hadd := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
            by_cases hf0x : (f 0).coeff x.1 = 0
            · simp [hf0x]
            · have hx1deg : x.1.degree = d 0 := isHomogeneous_degree (hfd 0) hf0x
              have hx2deg : x.2.degree = e - d 0 - d 1 := by
                have hdeg_add : x.1.degree + x.2.degree = u.degree := by
                  rw [← hadd]; simp only [fin2_degree_eq, Finsupp.add_apply]; omega
                omega
              rw [coeff_homogeneousComponent, if_pos hx2deg]
          · rw [if_neg hu, eq_comm]
            have hrf_hom : (r * f 0).IsHomogeneous (e - d 1) := by
              have hsum : e - d 0 - d 1 + d 0 = e - d 1 := by omega
              rw [← hsum]; exact hr_hom.mul (hfd 0)
            by_contra hne
            exact hu (isHomogeneous_degree hrf_hom hne)
        rwa [homogeneousComponent_eq_self hg1] at hcomp
      · refine ⟨⟨0, Submodule.zero_mem _⟩, ?_⟩
        rw [zero_mul]
        by_cases hd1 : d 1 ≤ e
        · simp only [V1, if_pos hd1] at hg1
          by_contra hg1_ne
          obtain ⟨u, hu⟩ : ∃ u, g1.coeff u ≠ 0 := by
            by_contra h; push Not at h; apply hg1_ne; ext u; exact h u
          have hudeg : u.degree = e - d 1 := isHomogeneous_degree hg1 hu
          rw [hs, coeff_mul] at hu
          obtain ⟨⟨v, w⟩, hvw, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hu
          have hvdeg : v.degree = d 0 := isHomogeneous_degree (hfd 0) (left_ne_zero_of_mul hne)
          have hadd : v + w = u := Finset.HasAntidiagonal.mem_antidiagonal.mp hvw
          have hdeg_add : v.degree + w.degree = u.degree := by
            rw [← hadd]; simp only [fin2_degree_eq, Finsupp.add_apply]; omega
          omega
        · simp only [V1, if_neg hd1, Submodule.mem_bot] at hg1
          exact hg1
    choose rfun hrfun using hdiv_hom
    let ψ : LinearMap.ker φ →ₗ[k] V01 :=
      { toFun := rfun
        map_add' := fun a b => by
          apply Subtype.ext
          apply mul_right_cancel₀ hf0_ne
          rw [Submodule.coe_add, add_mul, ← hrfun a, ← hrfun b, ← hrfun (a + b)]
          rfl
        map_smul' := fun c a => by
          apply Subtype.ext
          apply mul_right_cancel₀ hf0_ne
          rw [RingHom.id_apply, SetLike.val_smul, smul_mul_assoc, ← hrfun a, ← hrfun (c • a)]
          rfl }
    have hψ_inj : Function.Injective ψ := by
      intro a b hab
      have hhab : (rfun a).1 = (rfun b).1 := congrArg Subtype.val hab
      have hg1 : a.1.2.1 = b.1.2.1 := by
        rw [hrfun a, hrfun b, hhab]
      have ha0 : a.1.1.1 * f 0 + a.1.2.1 * f 1 = 0 := congrArg Subtype.val a.2
      have hb0 : b.1.1.1 * f 0 + b.1.2.1 * f 1 = 0 := congrArg Subtype.val b.2
      have hg0 : a.1.1.1 = b.1.1.1 := by
        apply mul_right_cancel₀ hf0_ne
        have : a.1.1.1 * f 0 = b.1.1.1 * f 0 := by
          rw [hg1] at ha0
          have hsub : (a.1.1.1 * f 0 + b.1.2.1 * f 1) - (b.1.1.1 * f 0 + b.1.2.1 * f 1) = 0 := by
            rw [ha0, hb0, sub_self]
          have hsub' : a.1.1.1 * f 0 - b.1.1.1 * f 0 = 0 := by
            simpa [add_sub_add_right_eq_sub] using hsub
          exact sub_eq_zero.mp hsub'
        exact this
      exact Subtype.ext (Prod.ext (Subtype.ext hg0) (Subtype.ext hg1))
    exact LinearMap.finrank_le_finrank_of_injective hψ_inj
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  have hprod : Module.finrank k (V0 × V1) = Module.finrank k V0 + Module.finrank k V1 :=
    Module.finrank_prod
  have hrange_le : Module.finrank k (LinearMap.range φ) ≤ Module.finrank k V_I :=
    Submodule.finrank_le _
  change (e + 1) - (min (e + 1) (d 0) - (e + 1 - d 1)) ≤ Module.finrank k V_I
  rw [hprod] at hrank
  by_cases h0 : d 0 ≤ e <;> by_cases h1 : d 1 ≤ e <;> by_cases h01 : d 0 + d 1 ≤ e <;>
    simp only [h0, h1, h01, ↓reduceIte] at hfin_V0 hfin_V1 hfin_V01 <;> omega

/- ### Full two-variable EGH theorem (`n = 2`) -/

private lemma egh_two {k : Type} [Field k] {c : ℕ} (hc : c ≤ 2) (d : Fin c → ℕ) (hd : Monotone d)
    (I : Ideal (MvPolynomial (Fin 2) k))
    (f : Fin c → MvPolynomial (Fin 2) k) (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hfI : ∀ i, f i ∈ I)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin 2) k) (List.ofFn f)) :
    ∃ L : Ideal (MvPolynomial (Fin 2) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e := by
  let a : ℕ → ℕ := fun e => hilbertFunction I e
  let h : ℕ → ℕ := fun e => (e + 1) - a e
  have ha_le : ∀ e, a e ≤ e + 1 := fun e => hilbertFunction_le_succ I e
  have hh_step : ∀ e, h e ≤ e → h (e + 1) ≤ h e := by
    intro e hle
    have ha_pos : 1 ≤ a e := by
      dsimp only [h, a] at hle ⊢
      have := ha_le e
      dsimp only [a] at this
      omega
    have hgrow := (growth_and_persistence_ideal I e ha_pos).1
    have hle1 := ha_le (e + 1)
    dsimp only [h, a] at hle hle1 ⊢
    omega
  -- Split on c = 0, 1, 2
  have hc_cases : c = 0 ∨ c = 1 ∨ c = 2 := by omega
  rcases hc_cases with rfl | rfl | rfl
  · -- c = 0 (Macaulay in 2 variables)
    let S : Set (Fin 2 →₀ ℕ) := {u | h u.degree ≤ u 0}
    let L : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ((fun u => monomial u (1 : k)) '' S)
    have hclosed : ∀ u ∈ S, ∀ w : Fin 2 →₀ ℕ, u + w ∈ S := threshold_set_closed h hh_step
    refine ⟨L, isLexIdeal_threshold h hh_step, fun e => ?_⟩
    rw [purePowersIdeal_zero, Submodule.add_eq_sup, sup_bot_eq]
    rw [finrank_monomial_ideal_fin2 L S (mem_monomial_ideal_iff_of_closed S hclosed) e]
    trans (Finset.Ico (h e) (e + 1)).card
    · rw [Nat.card_Ico]
      have := ha_le e
      dsimp only [h, a] at this ⊢
      omega
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hge, hi⟩
        refine ⟨hi, ?_⟩
        rw [exp2_degree (by omega), exp2_apply_zero]
        exact hge
      · rintro ⟨hi, hmem⟩
        rw [exp2_degree (by omega), exp2_apply_zero] at hmem
        exact ⟨hmem, hi⟩
  · -- c = 1: threshold t e = h e already contains X 0 ^ (d 0)
    let S : Set (Fin 2 →₀ ℕ) := {u | h u.degree ≤ u 0}
    let L : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ((fun u => monomial u (1 : k)) '' S)
    have hclosed : ∀ u ∈ S, ∀ w : Fin 2 →₀ ℕ, u + w ∈ S := threshold_set_closed h hh_step
    have hf0_ne : f 0 ≠ 0 := regular_first_ne_zero (by omega) hf
    have ha_d0_pos : 1 ≤ a (d 0) := by
      have : Module.Finite k (homogeneousSubmodule (Fin 2) k (d 0)) := finite_hom2 k (d 0)
      have hpos : 0 < a (d 0) := Module.finrank_pos_iff.mpr
        ⟨⟨⟨f 0, hfI 0, hfd 0⟩, 0, fun heq => hf0_ne (congrArg Subtype.val heq)⟩⟩
      omega
    have hX0_in_L : (X 0 : MvPolynomial (Fin 2) k) ^ d 0 ∈ L := by
      rw [X_pow_eq_monomial]
      refine Ideal.subset_span ⟨Finsupp.single 0 (d 0), ?_, rfl⟩
      show h (Finsupp.single (0 : Fin 2) (d 0)).degree ≤ (Finsupp.single (0 : Fin 2) (d 0)) 0
      have hdeg : (Finsupp.single (0 : Fin 2) (d 0)).degree = d 0 := by
        rw [fin2_degree_eq]; simp
      rw [hdeg, Finsupp.single_eq_same]
      have hle := ha_le (d 0)
      dsimp only [h, a] at hle ha_d0_pos ⊢
      omega
    have hpure_le : purePowersIdeal hc d ≤ L := by
      rw [purePowersIdeal, Ideal.span_le]
      rintro p ⟨i, rfl⟩
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      exact hX0_in_L
    refine ⟨L, isLexIdeal_threshold h hh_step, fun e => ?_⟩
    have hsup : L + purePowersIdeal hc d = L := by
      rw [Submodule.add_eq_sup, sup_eq_left]
      exact hpure_le
    rw [hsup, finrank_monomial_ideal_fin2 L S (mem_monomial_ideal_iff_of_closed S hclosed) e]
    trans (Finset.Ico (h e) (e + 1)).card
    · rw [Nat.card_Ico]
      have := ha_le e
      dsimp only [h, a] at this ⊢
      omega
    · congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, S, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hge, hi⟩
        refine ⟨hi, ?_⟩
        rw [exp2_degree (by omega), exp2_apply_zero]
        exact hge
      · rintro ⟨hi, hmem⟩
        rw [exp2_degree (by omega), exp2_apply_zero] at hmem
        exact ⟨hmem, hi⟩
  · -- c = 2: full lex-plus-powers theorem
    obtain ⟨_, _, hd0_pos, _⟩ := regular_two_facts hfd hf
    have hd01 : d 0 ≤ d 1 := hd (by decide : (0 : Fin 2) ≤ 1)
    let μ : ℕ → ℕ := fun e => min (e + 1) (d 0) - (e + 1 - d 1)
    have hh_le_μ : ∀ e, h e ≤ μ e := by
      intro e
      have hkosz := koszul_lower_bound hd I f hfd hfI hf e
      have hle := ha_le e
      dsimp only [h, a, μ] at hle ⊢
      omega
    let t : ℕ → ℕ := fun e =>
      if h e = 0 then 0 else if h e = μ e then e + 1 else (e + 1 - d 1) + h e
    have ht_step : ∀ e, t e ≤ e → t (e + 1) ≤ t e := by
      intro e hte
      by_cases hh1_0 : h (e + 1) = 0
      · simp [t, hh1_0]
      · by_cases hh0 : h e = 0
        · have hle : h (e + 1) ≤ h e := hh_step e (by omega)
          omega
        · have hh_lt_μ : h e < μ e := by
            by_contra hge
            have heq : h e = μ e := by have := hh_le_μ e; omega
            dsimp only [t] at hte
            rw [if_neg hh0, if_pos heq] at hte
            omega
          have hte_eq : t e = (e + 1 - d 1) + h e := by
            simp [t, hh0, ne_of_lt hh_lt_μ]
          have ha_pos : 1 ≤ a e := by
            have hμ_le : μ e ≤ e + 1 := by dsimp only [μ]; omega
            have hle := ha_le e
            dsimp only [h, a] at hh_lt_μ hle ⊢
            omega
          have ha_lt : a e < e + 1 := by
            have hle := ha_le e
            dsimp only [h, a] at hh0 hle ⊢
            omega
          by_cases he1 : e + 1 < d 1
          · have hle : h (e + 1) ≤ h e := hh_step e (by omega)
            have hμ_inc : μ e ≤ μ (e + 1) := by dsimp only [μ]; omega
            have hh1_lt : h (e + 1) < μ (e + 1) := by omega
            have ht1_eq : t (e + 1) = (e + 2 - d 1) + h (e + 1) := by
              simp [t, hh1_0, ne_of_lt hh1_lt]
            rw [hte_eq, ht1_eq]
            omega
          · have hstrict := strict_decrease_of_reg2 hd I f hfd hfI hf (by omega) ha_pos ha_lt
            have hh1_le : h (e + 1) + 1 ≤ h e := by
              have hle1 := ha_le (e + 1)
              have hle0 := ha_le e
              dsimp only [h, a] at hle1 hle0 ⊢
              omega
            have hμ_dec : μ (e + 1) + 1 = μ e := by
              have hμ_pos : 1 ≤ μ e := by omega
              dsimp only [μ] at hμ_pos ⊢
              omega
            have hh1_lt : h (e + 1) < μ (e + 1) := by omega
            have ht1_eq : t (e + 1) = (e + 2 - d 1) + h (e + 1) := by
              simp [t, hh1_0, ne_of_lt hh1_lt]
            rw [hte_eq, ht1_eq]
            omega
    let S : Set (Fin 2 →₀ ℕ) := {u | t u.degree ≤ u 0}
    let L : Ideal (MvPolynomial (Fin 2) k) := Ideal.span ((fun u => monomial u (1 : k)) '' S)
    let S' : Set (Fin 2 →₀ ℕ) := {u | t u.degree ≤ u 0 ∨ d 0 ≤ u 0 ∨ d 1 ≤ u 1}
    have hS'_closed : ∀ u ∈ S', ∀ w : Fin 2 →₀ ℕ, u + w ∈ S' := by
      intro u hu w
      rcases hu with h1 | h2 | h3
      · exact Or.inl (threshold_set_closed t ht_step u h1 w)
      · exact Or.inr (Or.inl (le_trans h2 (Nat.le_add_right (u 0) (w 0))))
      · exact Or.inr (Or.inr (le_trans h3 (Nat.le_add_right (u 1) (w 1))))
    have hsum_eq : L + purePowersIdeal hc d = Ideal.span ((fun u => monomial u (1 : k)) '' S') := by
      rw [Submodule.add_eq_sup]
      apply le_antisymm
      · refine sup_le ?_ ?_
        · rw [Ideal.span_le]
          rintro p ⟨u, hu, rfl⟩
          exact Ideal.subset_span ⟨u, Or.inl hu, rfl⟩
        · rw [purePowersIdeal, Ideal.span_le]
          rintro p ⟨i, rfl⟩
          dsimp only
          by_cases hi : i = 0
          · subst hi
            rw [show (X (Fin.castLE hc 0) : MvPolynomial (Fin 2) k) ^ d 0 =
                monomial (Finsupp.single 0 (d 0)) (1 : k) from by simp [X_pow_eq_monomial]]
            exact Ideal.subset_span ⟨Finsupp.single 0 (d 0), Or.inr (Or.inl (by simp)), rfl⟩
          · have hi1 : i = 1 :=
              Fin.ext (by have := i.isLt; have : i.1 ≠ 0 := fun h => hi (Fin.ext h); omega)
            subst hi1
            rw [show (X (Fin.castLE hc 1) : MvPolynomial (Fin 2) k) ^ d 1 =
                monomial (Finsupp.single 1 (d 1)) (1 : k) from by simp [X_pow_eq_monomial]]
            exact Ideal.subset_span ⟨Finsupp.single 1 (d 1), Or.inr (Or.inr (by simp)), rfl⟩
      · rw [Ideal.span_le]
        rintro p ⟨u, hu, rfl⟩
        dsimp only
        rcases hu with h1 | h2 | h3
        · exact Ideal.mem_sup_left (Ideal.subset_span ⟨u, h1, rfl⟩)
        · apply Ideal.mem_sup_right
          have hpow : (X (Fin.castLE hc 0) : MvPolynomial (Fin 2) k) ^ d 0 ∈ purePowersIdeal hc d :=
            Ideal.subset_span ⟨0, rfl⟩
          have hmul : monomial u (1 : k) =
              monomial (u - Finsupp.single 0 (d 0)) (1 : k) *
                (X (Fin.castLE hc 0) : MvPolynomial (Fin 2) k) ^ d 0 := by
            rw [show (X (Fin.castLE hc 0) : MvPolynomial (Fin 2) k) ^ d 0 =
                monomial (Finsupp.single 0 (d 0)) (1 : k) from by simp [X_pow_eq_monomial]]
            rw [monomial_mul, mul_one]
            apply congrArg (fun a => monomial a (1 : k))
            apply Finsupp.ext
            intro j; fin_cases j <;> (simp [Finsupp.add_apply, Finsupp.tsub_apply]; try omega)
          rw [hmul]
          exact Ideal.mul_mem_left _ _ hpow
        · apply Ideal.mem_sup_right
          have hpow : (X (Fin.castLE hc 1) : MvPolynomial (Fin 2) k) ^ d 1 ∈ purePowersIdeal hc d :=
            Ideal.subset_span ⟨1, rfl⟩
          have hmul : monomial u (1 : k) =
              monomial (u - Finsupp.single 1 (d 1)) (1 : k) *
                (X (Fin.castLE hc 1) : MvPolynomial (Fin 2) k) ^ d 1 := by
            rw [show (X (Fin.castLE hc 1) : MvPolynomial (Fin 2) k) ^ d 1 =
                monomial (Finsupp.single 1 (d 1)) (1 : k) from by simp [X_pow_eq_monomial]]
            rw [monomial_mul, mul_one]
            apply congrArg (fun a => monomial a (1 : k))
            apply Finsupp.ext
            intro j; fin_cases j <;> (simp [Finsupp.add_apply, Finsupp.tsub_apply]; try omega)
          rw [hmul]
          exact Ideal.mul_mem_left _ _ hpow
    refine ⟨L, isLexIdeal_threshold t ht_step, fun e => ?_⟩
    rw [hsum_eq, finrank_monomial_ideal_fin2 _ S' (mem_monomial_ideal_iff_of_closed S' hS'_closed) e]
    let C : Finset ℕ := Finset.Ico (e + 1 - d 1) (min (t e) (min (e + 1) (d 0)))
    have hC_sub : C ⊆ Finset.range (e + 1) := by
      intro i hi
      simp only [C, Finset.mem_Ico, Finset.mem_range] at hi ⊢
      omega
    have hC_card : C.card = h e := by
      simp only [C, Nat.card_Ico]
      have hle := hh_le_μ e
      dsimp only [t, μ] at hle ⊢
      by_cases hh0 : h e = 0
      · rw [if_pos hh0]; omega
      · by_cases hheq : h e = min (e + 1) (d 0) - (e + 1 - d 1)
        · rw [if_neg hh0, if_pos hheq]; omega
        · rw [if_neg hh0, if_neg hheq]; omega
    trans (Finset.range (e + 1) \ C).card
    · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hC_sub, Finset.card_range, hC_card]
      have hle := ha_le e
      dsimp only [h, a] at hle ⊢
      omega
    · congr 1
      ext i
      simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_range, C, Finset.mem_Ico,
        S', Set.mem_ofPred_eq]
      constructor
      · rintro ⟨hi, hnot⟩
        refine ⟨hi, ?_⟩
        by_contra hnotS
        simp only [not_or, not_le] at hnotS
        obtain ⟨ht_lt, hd0_lt, hd1_lt⟩ := hnotS
        rw [exp2_degree (by omega), exp2_apply_zero] at ht_lt
        rw [exp2_apply_zero] at hd0_lt
        rw [exp2_apply_one] at hd1_lt
        exact hnot ⟨by omega, by omega⟩
      · rintro ⟨hi, hS⟩
        refine ⟨hi, ?_⟩
        rintro ⟨hlow, hhigh⟩
        rcases hS with ht_ge | hd0_ge | hd1_ge
        · rw [exp2_degree (by omega), exp2_apply_zero] at ht_ge; omega
        · rw [exp2_apply_zero] at hd0_ge; omega
        · rw [exp2_apply_one] at hd1_ge; omega

end OMA

theorem OMA.solution : OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1.H1 := by
  intro n hn k _ c hc d hd I hI f hfd hfI hf
  have hn_cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases hn_cases with rfl | rfl | rfl
  · exact OMA.egh_zero hc d I
  · exact OMA.egh_one hc d I hI f hfd hfI hf
  · exact OMA.egh_two hc d hd I f hfd hfI hf
