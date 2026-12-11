import OMAStatements.S_mo_499106
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# Proof of `mo-499106`: Index of Regularity of Zero-Dimensional Homogeneous Ideals

We prove all four parts of `OMA.S_mo_499106.main`:
1. **Part 1 (Saturated sharp bound `j₀ ≤ c - 1`)**: Over any infinite field `k`, a saturated
   homogeneous ideal `I ⊆ k[x₁, ..., xₙ]` (`n ≥ 1`) with `c ≥ 1` has no irrelevant associated
   prime, so by prime/subspace avoidance over an infinite field there exists a linear form
   `ℓ ∈ S₁` that is a non-zerodivisor on `S / I`. Multiplication by `ℓ` injects `S_j / I_j`
   into `S_{j+1} / I_{j+1}` (monotonicity), and once dimensions agree it is surjective and
   remains surjective in all higher degrees (stabilization persistence), yielding
   `HF_I(j) = c` for all `j ≥ c - 1`.
2. **Parts 2, 3, 4 (Monomial ideal witnesses)**: Via a unified monomial-ideal Hilbert function
   engine expressing `HF_{monoIdeal P}(j)` as the cardinality of `{m : deg m = j ∧ ¬ P m}`,
   we establish exact sharpness of `c - 1` (via `(x₀^c, x₂, ..., x_{n-1})`), exact refutation
   of `n(d - 1)` (via `(x₀^d, ..., x_{n-1}^d)`), and unboundedness without saturation
   (via `(x₀^{c+1}, x₀^c x₁^{M+1}, x₂, ..., x_{n-1})`).
-/

namespace OMA.Proof_mo_499106

open OMA.S_mo_499106

universe u

/-! ## Section 1: Monomial Ideal Hilbert Function Engine -/

section MonomialEngine

variable {k : Type u} [Field k] {n : Nat}

/-- Degree of a finitely supported multi-index on `Fin n` equals the sum of its entries. -/
theorem degree_eq_sum (m : Fin n →₀ Nat) : m.degree = ∑ i : Fin n, m i := by
  change ∑ i ∈ m.support, m i = ∑ i : Fin n, m i
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi

/-- Each coordinate of a multi-index is bounded by its total degree. -/
theorem le_degree (m : Fin n →₀ Nat) (i : Fin n) : m i ≤ m.degree := by
  rw [degree_eq_sum]
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)

/-- An upward-closed monomial ideal `monoIdeal P = {f | ∀ m, f.coeff m ≠ 0 → P m}`. -/
noncomputable def monoIdeal (P : (Fin n →₀ Nat) → Prop)
    (hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b)) :
    Ideal (MvPolynomial (Fin n) k) where
  carrier := {f | ∀ m, f.coeff m ≠ 0 → P m}
  add_mem' {f g} hf hg m hm := by
    rw [MvPolynomial.coeff_add] at hm
    by_cases h1 : f.coeff m = 0
    · rw [h1, zero_add] at hm
      exact hg m hm
    · exact hf m h1
  zero_mem' m hm := by
    simp at hm
  smul_mem' g {f} hf m hm := by
    rw [smul_eq_mul, MvPolynomial.coeff_mul] at hm
    obtain ⟨⟨a, b⟩, hab, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
    rw [Finset.mem_antidiagonal] at hab
    have hfb : f.coeff b ≠ 0 := right_ne_zero_of_mul hne
    have hPb : P b := hf b hfb
    rw [← hab, add_comm]
    exact hP b a hPb

theorem isHomogeneousIdeal_monoIdeal (P : (Fin n →₀ Nat) → Prop)
    (hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b)) :
    IsHomogeneousIdeal (monoIdeal (k := k) P hP) := by
  intro f hf j m hm
  rw [MvPolynomial.coeff_homogeneousComponent] at hm
  split_ifs at hm with hdeg
  · exact hf m hm
  · exact (hm rfl).elim

/-- The finite set of multi-indices `m : Fin n →₀ ℕ` of total degree `j`. -/
noncomputable def degMultiIndices (n j : Nat) : Finset (Fin n →₀ Nat) :=
  ((Fintype.piFinset fun _ : Fin n => Finset.range (j + 1)).image
    (Finsupp.equivFunOnFinite.symm)).filter (fun m => m.degree = j)

theorem mem_degMultiIndices {n j : Nat} {m : Fin n →₀ Nat} :
    m ∈ degMultiIndices n j ↔ m.degree = j := by
  simp only [degMultiIndices, Finset.mem_filter, Finset.mem_image, Fintype.mem_piFinset,
    Finset.mem_range, and_iff_right_iff_imp]
  intro hdeg
  refine ⟨fun i => m i, ?_, ?_⟩
  · intro i
    have hle : m i ≤ m.degree := le_degree m i
    dsimp only
    omega
  · ext i
    simp [Finsupp.equivFunOnFinite]

/-- Explicit `k`-linear equivalence between `S_j / (monoIdeal P)_j` and functions on allowed
monomials `{m : Fin n →₀ ℕ // m.degree = j ∧ ¬ P m}`. -/
noncomputable def monoQuotEquiv (P : (Fin n →₀ Nat) → Prop)
    (hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b)) (j : Nat)
    [DecidablePred P] :
    ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸
      idealDegreePart (monoIdeal (k := k) P hP) j) ≃ₗ[k]
    ({m : Fin n →₀ Nat // m.degree = j ∧ ¬ P m} → k) := by
  let S_allowed : Finset (Fin n →₀ Nat) := (degMultiIndices n j).filter (fun m => ¬ P m)
  have hmem_S : ∀ m : Fin n →₀ Nat, m ∈ S_allowed ↔ m.degree = j ∧ ¬ P m := by
    intro m; simp [S_allowed, mem_degMultiIndices]
  let toFun0 : MvPolynomial.homogeneousSubmodule (Fin n) k j →ₗ[k]
      ({m : Fin n →₀ Nat // m.degree = j ∧ ¬ P m} → k) :=
    { toFun := fun f m => f.1.coeff m.1
      map_add' := fun f g => by ext m; exact MvPolynomial.coeff_add m.1 f.1 g.1
      map_smul' := fun c f => by ext m; exact MvPolynomial.coeff_smul m.1 c f.1 }
  have hker : idealDegreePart (monoIdeal (k := k) P hP) j ≤ LinearMap.ker toFun0 := by
    intro f hf
    rw [LinearMap.mem_ker]
    ext m
    change f.1.coeff m.1 = 0
    by_contra hne
    exact m.2.2 (hf m.1 hne)
  let toFun : ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸
      idealDegreePart (monoIdeal (k := k) P hP) j) →ₗ[k]
      ({m : Fin n →₀ Nat // m.degree = j ∧ ¬ P m} → k) :=
    Submodule.liftQ _ toFun0 hker
  let invFun : ({m : Fin n →₀ Nat // m.degree = j ∧ ¬ P m} → k) →
      ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸
        idealDegreePart (monoIdeal (k := k) P hP) j) :=
    fun v => Submodule.Quotient.mk ⟨∑ m ∈ S_allowed.attach, MvPolynomial.monomial m.1
        (v ⟨m.1, (hmem_S m.1).mp m.2⟩), by
      rw [MvPolynomial.mem_homogeneousSubmodule]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun m _ =>
        MvPolynomial.isHomogeneous_monomial _ ((hmem_S m.1).mp m.2).1⟩
  refine LinearEquiv.ofLinearMap toFun
    { toFun := invFun
      map_add' := fun v w => by
        simp only [invFun, ← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext
        change ∑ m ∈ S_allowed.attach, MvPolynomial.monomial m.1 (v _ + w _) =
          (∑ m ∈ S_allowed.attach, MvPolynomial.monomial m.1 (v _)) +
          (∑ m ∈ S_allowed.attach, MvPolynomial.monomial m.1 (w _))
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun m _ => map_add (MvPolynomial.monomial m.1) _ _
      map_smul' := fun c v => by
        simp only [invFun, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext
        change ∑ m ∈ S_allowed.attach, MvPolynomial.monomial m.1 (c * v _) =
          c • ∑ m ∈ S_allowed.attach, MvPolynomial.monomial m.1 (v _)
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun m _ => (MvPolynomial.smul_monomial c).symm }
    ?_ ?_
  · apply LinearMap.ext; intro v; ext ⟨m, hm⟩
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      invFun, toFun, Submodule.liftQ_apply, toFun0, MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial]
    rw [Finset.sum_eq_single ⟨m, (hmem_S m).mpr hm⟩]
    · simp
    · intro b _ hb
      have hne : b.1 ≠ m := fun h => hb (Subtype.ext h)
      simp [hne]
    · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
  · apply Submodule.linearMap_qext
    apply LinearMap.ext; intro f
    simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
      toFun, Submodule.liftQ_apply, invFun, Submodule.mkQ_apply]
    rw [Submodule.Quotient.eq]
    intro m hm
    change ((∑ x ∈ S_allowed.attach, MvPolynomial.monomial x.1 (f.1.coeff x.1)) - f.1).coeff m ≠ 0 at hm
    rw [MvPolynomial.coeff_sub, MvPolynomial.coeff_sum] at hm
    by_cases hdeg : m.degree = j
    · by_cases hPm : P m
      · exact hPm
      · exfalso; apply hm
        have hmem : m ∈ S_allowed := (hmem_S m).mpr ⟨hdeg, hPm⟩
        rw [Finset.sum_eq_single ⟨m, hmem⟩]
        · simp
        · intro b _ hb
          have hne : b.1 ≠ m := fun h => hb (Subtype.ext h)
          simp [MvPolynomial.coeff_monomial, hne]
        · intro hnot; exact (hnot (Finset.mem_attach _ _)).elim
    · exfalso; apply hm
      have hf0 : f.1.coeff m = 0 := f.2.coeff_eq_zero hdeg
      have hsum0 : ∑ x ∈ S_allowed.attach, (MvPolynomial.monomial x.1 (f.1.coeff x.1)).coeff m = 0 := by
        apply Finset.sum_eq_zero
        intro b _
        have hne : b.1 ≠ m := fun h => hdeg (h ▸ ((hmem_S b.1).mp b.2).1)
        simp [MvPolynomial.coeff_monomial, hne]
      rw [hsum0, hf0, sub_zero]

theorem hilbertFunction_monoIdeal (P : (Fin n →₀ Nat) → Prop)
    (hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b)) (j : Nat)
    [DecidablePred P] :
    hilbertFunction (monoIdeal (k := k) P hP) j =
      ((degMultiIndices n j).filter (fun m => ¬ P m)).card := by
  rw [hilbertFunction, (monoQuotEquiv (k := k) P hP j).finrank_eq]
  have e : {m : Fin n →₀ Nat // m.degree = j ∧ ¬ P m} ≃
      {m : Fin n →₀ Nat // m ∈ (degMultiIndices n j).filter (fun m => ¬ P m)} :=
    Equiv.subtypeEquivRight fun m => by simp [mem_degMultiIndices]
  let _ : Fintype {m : Fin n →₀ Nat // m.degree = j ∧ ¬ P m} :=
    Fintype.ofEquiv _ e.symm
  rw [Module.finrank_fintype_fun_eq_card k, Fintype.card_congr e, Fintype.card_coe]

end MonomialEngine

/-! ## Section 2: Part 1 — Sharp Universal Bound `j₀ ≤ c - 1` for Saturated Ideals -/

section Part1

variable {k : Type u} [Field k]

/-- Over an infinite field `k`, a `k`-vector space cannot be covered by finitely many proper
subspaces. -/
theorem exists_not_mem_finset_submodules [Infinite k] {V : Type*} [AddCommGroup V] [Module k V]
    (s : Finset (Submodule k V)) (hprop : ∀ W ∈ s, W ≠ ⊤) :
    ∃ v : V, ∀ W ∈ s, v ∉ W := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, fun _ h => by simp at h⟩
  | @insert W t hWt ih =>
    have hprop_t : ∀ U ∈ t, U ≠ ⊤ := fun U hU => hprop U (Finset.mem_insert_of_mem hU)
    obtain ⟨u, hu⟩ := ih hprop_t
    by_cases huW : u ∈ W
    · have hWne : W ≠ ⊤ := hprop W (Finset.mem_insert_self W t)
      have hexW : ∃ w : V, w ∉ W := by
        by_contra hall
        push Not at hall
        exact hWne (eq_top_iff.mpr fun x _ => hall x)
      obtain ⟨w, hw⟩ := hexW
      have hsub_fin : ∀ U ∈ t, ({a : k | u + a • w ∈ U} : Set k).Finite := by
        intro U hU
        apply Set.Subsingleton.finite
        intro a₁ ha₁ a₂ ha₂
        by_contra hne
        have hdiff : (a₁ - a₂) • w ∈ U := by
          have h1 : (u + a₁ • w) - (u + a₂ • w) ∈ U := U.sub_mem ha₁ ha₂
          have h2 : (u + a₁ • w) - (u + a₂ • w) = (a₁ - a₂) • w := by
            rw [sub_smul]; abel
          rwa [h2] at h1
        have hwU : w ∈ U := by
          have h3 := U.smul_mem (a₁ - a₂)⁻¹ hdiff
          rwa [smul_smul, inv_mul_cancel₀ (sub_ne_zero.mpr hne), one_smul] at h3
        have huU : u ∈ U := by
          have h4 := U.sub_mem ha₁ (U.smul_mem a₁ hwU)
          have h5 : (u + a₁ • w) - a₁ • w = u := by abel
          rwa [h5] at h4
        exact hu U hU huU
      have hbad_fin : (({0} : Set k) ∪ ⋃ U ∈ (t : Set (Submodule k V)),
          {a : k | u + a • w ∈ U}).Finite :=
        (Set.finite_singleton 0).union (t.finite_toSet.biUnion hsub_fin)
      obtain ⟨a, ha⟩ := hbad_fin.exists_notMem
      refine ⟨u + a • w, fun U hU => ?_⟩
      rw [Finset.mem_insert] at hU
      rcases hU with rfl | hUt
      · intro hmem
        have ha0 : a ≠ 0 := fun h0 => ha (Or.inl h0)
        have haw : a • w ∈ U := by
          have h1 := U.sub_mem hmem huW
          have h2 : (u + a • w) - u = a • w := by abel
          rwa [h2] at h1
        have hwW : w ∈ U := by
          have h3 := U.smul_mem a⁻¹ haw
          rwa [smul_smul, inv_mul_cancel₀ ha0, one_smul] at h3
        exact hw hwW
      · intro hmem
        exact ha (Or.inr (Set.mem_biUnion hUt hmem))
    · refine ⟨u, fun U hU => ?_⟩
      rw [Finset.mem_insert] at hU
      rcases hU with rfl | hUt
      · exact huW
      · exact hu U hUt

/-- The irrelevant maximal ideal `m = (x₁, ..., xₙ)` equals `ker (eval 0)`. -/
theorem irrelevantIdeal_eq_ker_eval_zero (n : Nat) :
    Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k)) =
      RingHom.ker (MvPolynomial.eval (0 : Fin n → k)) := by
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [RingHom.mem_ker]
  · intro f hf
    rw [RingHom.mem_ker] at hf
    have hsum : f = ∑ m ∈ f.support, MvPolynomial.monomial m (f.coeff m) :=
      MvPolynomial.as_sum f
    rw [hsum]
    apply Ideal.sum_mem
    intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      exfalso
      have hc0 : f.coeff 0 = 0 := by
        have hev : MvPolynomial.eval (0 : Fin n → k) f = f.coeff 0 := by
          rw [MvPolynomial.eval_eq']
          rw [Finset.sum_eq_single 0]
          · simp
          · intro b _ hb
            obtain ⟨i, hi⟩ : ∃ i : Fin n, b i ≠ 0 := by
              by_contra hall; push Not at hall; exact hb (Finsupp.ext hall)
            have hprod : (∏ j : Fin n, ((0 : Fin n → k) j) ^ b j) = 0 :=
              Finset.prod_eq_zero (Finset.mem_univ i) (zero_pow hi)
            rw [hprod, mul_zero]
          · intro h0; exact (h0 hm).elim
        rw [← hev]; exact hf
      exact (MvPolynomial.mem_support_iff.mp hm) hc0
    · obtain ⟨i, hi⟩ : ∃ i : Fin n, m i ≠ 0 := by
        by_contra hall
        push Not at hall
        exact hm0 (Finsupp.ext hall)
      have hdecomp : m = Finsupp.single i 1 + (m - Finsupp.single i 1) := by
        ext j
        by_cases hij : j = i
        · subst hij; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
          omega
        · simp [hij]
      have hmon : MvPolynomial.monomial m (f.coeff m) =
          MvPolynomial.X i * MvPolynomial.monomial (m - Finsupp.single i 1) (f.coeff m) := by
        rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, ← hdecomp]
      rw [hmon]
      exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

/-- The irrelevant ideal `m = (x₁, ..., xₙ)` is maximal in `k[x₁, ..., xₙ]`. -/
theorem isMaximal_irrelevantIdeal (n : Nat) :
    (Ideal.span (Set.range (MvPolynomial.X : Fin n → MvPolynomial (Fin n) k))).IsMaximal := by
  rw [irrelevantIdeal_eq_ker_eval_zero]
  have hsurj : Function.Surjective (MvPolynomial.eval (0 : Fin n → k)) :=
    fun r => ⟨MvPolynomial.C r, MvPolynomial.eval_C r⟩
  let e := RingHom.quotientKerEquivOfSurjective hsurj
  rw [Ideal.Quotient.maximal_ideal_iff_isField_quotient]
  exact e.toMulEquiv.isField (Field.toIsField k)

/-- Over an infinite field `k`, any saturated proper ideal `I ⊆ k[x₁, ..., xₙ]` admits a linear
form `ℓ ∈ S₁` that is a non-zerodivisor on `S / I`. -/
theorem exists_linear_nonZeroDivisor [Infinite k] {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (hsat : IsSaturated I) :
    ∃ ℓ ∈ MvPolynomial.homogeneousSubmodule (Fin n) k 1,
      ∀ f : MvPolynomial (Fin n) k, ℓ * f ∈ I → f ∈ I := by
  classical
  let S := MvPolynomial (Fin n) k
  have : IsNoetherianRing S := inferInstanceAs (IsNoetherianRing (MvPolynomial (Fin n) k))
  let mMax : Ideal S := Ideal.span (Set.range (MvPolynomial.X : Fin n → S))
  have hmMax_max : mMax.IsMaximal := isMaximal_irrelevantIdeal (k := k) n
  have hfin : (associatedPrimes S (S ⧸ I)).Finite := associatedPrimes.finite S (S ⧸ I)
  have hmMax_not_mem : mMax ∉ associatedPrimes S (S ⧸ I) := by
    rintro ⟨_, x, hx⟩
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    have hfI : f ∈ I := by
      apply hsat
      intro i
      have hXi : MvPolynomial.X i ∈ mMax := Ideal.subset_span ⟨i, rfl⟩
      rw [hx] at hXi
      obtain ⟨N, hN⟩ := hXi
      rw [Submodule.mem_colon_singleton] at hN
      refine ⟨N, ?_⟩
      have h0 : Ideal.Quotient.mk I (MvPolynomial.X i ^ N * f) = 0 := by
        rw [map_mul]; exact hN
      exact Ideal.Quotient.eq_zero_iff_mem.mp h0
    have hx0 : Ideal.Quotient.mk I f = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hfI
    have h1 : (1 : S) ∈ mMax := by
      rw [hx]
      refine ⟨1, ?_⟩
      rw [pow_one, Submodule.mem_colon_singleton, hx0, smul_zero]
      exact Submodule.zero_mem _
    exact hmMax_max.ne_top (Ideal.eq_top_of_isUnit_mem mMax h1 isUnit_one)
  let s : Finset (Submodule k (MvPolynomial.homogeneousSubmodule (Fin n) k 1)) :=
    hfin.toFinset.image fun p =>
      Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin n) k 1).subtype (p.restrictScalars k)
  have hprop : ∀ W ∈ s, W ≠ ⊤ := by
    intro W hW htop
    rw [Finset.mem_image] at hW
    obtain ⟨p, hp, rfl⟩ := hW
    rw [Set.Finite.mem_toFinset] at hp
    have hmle : mMax ≤ p := by
      rw [Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      have hX1 : MvPolynomial.X i ∈ MvPolynomial.homogeneousSubmodule (Fin n) k 1 :=
        MvPolynomial.isHomogeneous_X k i
      have hmem : (⟨MvPolynomial.X i, hX1⟩ : MvPolynomial.homogeneousSubmodule (Fin n) k 1) ∈
          Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin n) k 1).subtype
            (p.restrictScalars k) := by
        rw [htop]; trivial
      exact hmem
    have hp_eq : mMax = p := hmMax_max.eq_of_le hp.1.ne_top hmle
    exact hmMax_not_mem (hp_eq ▸ hp)
  obtain ⟨⟨ℓ, hℓ1⟩, hℓ_avoid⟩ := exists_not_mem_finset_submodules s hprop
  refine ⟨ℓ, hℓ1, fun f hℓf => ?_⟩
  by_contra hfI
  have hxne : (Ideal.Quotient.mk I f : S ⧸ I) ≠ 0 :=
    fun h0 => hfI (Ideal.Quotient.eq_zero_iff_mem.mp h0)
  have hzd : ℓ ∈ {r : S | ∃ m : S ⧸ I, m ≠ 0 ∧ r • m = 0} := by
    refine ⟨Ideal.Quotient.mk I f, hxne, ?_⟩
    change Ideal.Quotient.mk I (ℓ * f) = 0
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hℓf
  rw [← biUnion_associatedPrimes_eq_zero_divisors S (S ⧸ I)] at hzd
  rw [Set.mem_iUnion₂] at hzd
  obtain ⟨p, hp, hℓp⟩ := hzd
  have hWmem : Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin n) k 1).subtype
      (p.restrictScalars k) ∈ s :=
    Finset.mem_image_of_mem _ (hfin.mem_toFinset.mpr hp)
  exact hℓ_avoid _ hWmem hℓp

/-- Degree-0 Hilbert function is `1` whenever `1 ∉ I`. -/
theorem hilbertFunction_zero_eq_one {n : Nat}
    (I : Ideal (MvPolynomial (Fin n) k)) (h1 : (1 : MvPolynomial (Fin n) k) ∉ I) :
    hilbertFunction I 0 = 1 := by
  have hbot : idealDegreePart I 0 = ⊥ := by
    rw [eq_bot_iff]
    intro f hf
    rw [Submodule.mem_bot]
    apply Subtype.ext
    have hdeg0 : f.1.IsHomogeneous 0 := f.2
    have hC : f.1 = MvPolynomial.C (f.1.coeff 0) := by
      ext m
      by_cases hm : m = 0
      · subst hm; simp
      · have hne : m.degree ≠ 0 := by
          intro hd
          have h0 : ∀ i, m i = 0 := fun i => by
            have hle : m i ≤ m.degree := le_degree m i
            omega
          exact hm (Finsupp.ext h0)
        rw [hdeg0.coeff_eq_zero hne, MvPolynomial.coeff_C, if_neg (Ne.symm hm)]
    by_contra hne0
    have hcne : f.1.coeff 0 ≠ 0 := fun hc0 => by
      apply hne0
      change f.1 = 0
      rw [hC, hc0, map_zero]
    have h1I : (1 : MvPolynomial (Fin n) k) ∈ I := by
      have hfI : MvPolynomial.C (f.1.coeff 0) ∈ I := hC ▸ hf
      have hmul := I.mul_mem_left (MvPolynomial.C (f.1.coeff 0)⁻¹) hfI
      rwa [← map_mul, inv_mul_cancel₀ hcne, map_one] at hmul
    exact h1 h1I
  rw [hilbertFunction, hbot]
  have e1 : (MvPolynomial.homogeneousSubmodule (Fin n) k 0 ⧸
      (⊥ : Submodule k (MvPolynomial.homogeneousSubmodule (Fin n) k 0))) ≃ₗ[k]
      MvPolynomial.homogeneousSubmodule (Fin n) k 0 := Submodule.quotEquivOfEqBot _ rfl
  let e2 : k ≃ₗ[k] MvPolynomial.homogeneousSubmodule (Fin n) k 0 :=
    { toFun := fun r => ⟨MvPolynomial.C r, MvPolynomial.isHomogeneous_C (Fin n) r⟩
      map_add' := fun a b => Subtype.ext (map_add _ a b)
      map_smul' := fun a b => Subtype.ext (by simp [MvPolynomial.smul_eq_C_mul])
      invFun := fun f => f.1.coeff 0
      left_inv := fun r => by simp
      right_inv := fun f => by
        apply Subtype.ext; ext m
        by_cases hm : m = 0
        · subst hm; simp
        · have hne : m.degree ≠ 0 := by
            intro hd
            have h0 : ∀ i, m i = 0 := fun i => by
              have hle : m i ≤ m.degree := le_degree m i
              omega
            exact hm (Finsupp.ext h0)
          rw [MvPolynomial.coeff_C, if_neg (Ne.symm hm), f.2.coeff_eq_zero hne] }
  rw [e1.finrank_eq, ← e2.finrank_eq, Module.finrank_self]

/-- Every homogeneous polynomial of degree `j + 1` is a finite sum of `X i * g` with `g ∈ S_j`. -/
theorem mem_homogeneousSubmodule_succ_decomp {n j : Nat}
    {h : MvPolynomial (Fin n) k} (hh : h ∈ MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1)) :
    ∃ g : Fin n → MvPolynomial (Fin n) k,
      (∀ i, g i ∈ MvPolynomial.homogeneousSubmodule (Fin n) k j) ∧
      h = ∑ i : Fin n, MvPolynomial.X i * g i := by
  classical
  have hsum : h = ∑ m ∈ h.support, MvPolynomial.monomial m (h.coeff m) :=
    MvPolynomial.as_sum h
  have hpick : ∀ m : Fin n →₀ Nat, m ∈ h.support → ∃ i : Fin n, m i ≠ 0 := by
    intro m hm
    have hdeg : m.degree = j + 1 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm) (hh.coeff_eq_zero hne)
    by_contra hall
    push Not at hall
    have hm0 : m = 0 := Finsupp.ext hall
    rw [hm0, map_zero] at hdeg
    exact Nat.succ_ne_zero j hdeg.symm
  let chooseIdx : (Fin n →₀ Nat) → Option (Fin n) := fun m =>
    if hm : m ∈ h.support then some (Classical.choose (hpick m hm)) else none
  let g : Fin n → MvPolynomial (Fin n) k := fun i =>
    ∑ m ∈ h.support.filter (fun m => chooseIdx m = some i),
      MvPolynomial.monomial (m - Finsupp.single i 1) (h.coeff m)
  refine ⟨g, fun i => ?_, ?_⟩
  · rw [MvPolynomial.mem_homogeneousSubmodule]
    apply MvPolynomial.IsHomogeneous.sum
    intro m hm
    rw [Finset.mem_filter] at hm
    have hdeg : m.degree = j + 1 := by
      by_contra hne
      exact (MvPolynomial.mem_support_iff.mp hm.1) (hh.coeff_eq_zero hne)
    have hi : m i ≠ 0 := by
      have hspec := Classical.choose_spec (hpick m hm.1)
      have hch : chooseIdx m = some (Classical.choose (hpick m hm.1)) := dif_pos hm.1
      have heq : i = Classical.choose (hpick m hm.1) := Option.some.inj (hm.2.symm.trans hch)
      rwa [heq]
    have hdeg' : (m - Finsupp.single i 1).degree = j := by
      have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
        ext r
        by_cases hri : r = i
        · subst hri; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
          omega
        · simp [hri]
      have h1 := congr_arg Finsupp.degree hadd
      rw [map_add, Finsupp.degree_single, hdeg] at h1
      omega
    exact MvPolynomial.isHomogeneous_monomial _ hdeg'
  · rw [hsum]
    have hpart : ∑ m ∈ h.support, MvPolynomial.monomial m (h.coeff m) =
        ∑ i : Fin n, ∑ m ∈ h.support.filter (fun m => chooseIdx m = some i),
          MvPolynomial.monomial m (h.coeff m) := by
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := h.support) (t := (Finset.univ : Finset (Fin n)).image some)
        (g := chooseIdx) (f := fun m => MvPolynomial.monomial m (h.coeff m))
        (fun m hm => Finset.mem_image.mpr ⟨Classical.choose (hpick m hm), Finset.mem_univ _, by
          dsimp only [chooseIdx]
          rw [dif_pos hm]⟩)
      rw [← hfiber, Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]
    rw [hpart]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [g, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [Finset.mem_filter] at hm
    have hi : m i ≠ 0 := by
      have hspec := Classical.choose_spec (hpick m hm.1)
      have hch : chooseIdx m = some (Classical.choose (hpick m hm.1)) := dif_pos hm.1
      have heq : i = Classical.choose (hpick m hm.1) := Option.some.inj (hm.2.symm.trans hch)
      rwa [heq]
    have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m := by
      ext r
      by_cases hri : r = i
      · subst hri; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
        omega
      · simp [hri]
    rw [MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, hadd]

/-- Part 1: Monotonicity, stabilization persistence, and sharp bound `j₀ ≤ c - 1` for saturated
zero-dimensional homogeneous ideals over an infinite field `k`. -/
theorem part1_saturated_bound [Infinite k] (n : Nat)
    (I : Ideal (MvPolynomial (Fin n) k)) (c : Nat)
    (_hn : 1 ≤ n) (hc : 1 ≤ c)
    (_hhom : IsHomogeneousIdeal I) (hsat : IsSaturated I)
    (hconst : HasConstantHilbertPoly I c) :
    (∀ j : Nat, hilbertFunction I j ≤ hilbertFunction I (j + 1)) ∧
    (∀ j : Nat, hilbertFunction I j = hilbertFunction I (j + 1) →
      ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j) ∧
    (∀ j ≥ c - 1, hilbertFunction I j = c) := by
  obtain ⟨ℓ, hℓ1, hℓ_nzd⟩ := exists_linear_nonZeroDivisor I hsat
  have hfd : ∀ j : Nat, Module.Finite k (MvPolynomial.homogeneousSubmodule (Fin n) k j) :=
    fun j => Module.Finite.iff_fg.mpr (MvPolynomial.homogeneousSubmodule_fg (σ := Fin n) (R := k) j)
  -- Linear map `mulL j : S_j / I_j →ₗ[k] S_{j+1} / I_{j+1}` induced by multiplication by `ℓ`
  let mulL_hom (j : Nat) :
      MvPolynomial.homogeneousSubmodule (Fin n) k j →ₗ[k]
      MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1) :=
    { toFun := fun f => ⟨ℓ * f.1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        have := MvPolynomial.IsHomogeneous.mul hℓ1 f.2
        rwa [add_comm] at this⟩
      map_add' := fun f g => Subtype.ext (mul_add ℓ f.1 g.1)
      map_smul' := fun r f => Subtype.ext (mul_smul_comm r ℓ f.1) }
  let mulL (j : Nat) :
      ((MvPolynomial.homogeneousSubmodule (Fin n) k j) ⧸ idealDegreePart I j) →ₗ[k]
      ((MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1)) ⧸ idealDegreePart I (j + 1)) :=
    Submodule.liftQ _ ((idealDegreePart I (j + 1)).mkQ.comp (mulL_hom j))
      (fun f hf => by
        rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact I.mul_mem_left ℓ hf)
  have hmulL_inj : ∀ j : Nat, Function.Injective (mulL j) := by
    intro j
    rw [injective_iff_map_eq_zero]
    intro x hx
    obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    change Submodule.Quotient.mk _ = 0 at hx
    rw [Submodule.Quotient.mk_eq_zero] at hx
    rw [Submodule.Quotient.mk_eq_zero]
    exact hℓ_nzd f.1 hx
  have hmono : ∀ j : Nat, hilbertFunction I j ≤ hilbertFunction I (j + 1) := by
    intro j
    let _ := hfd j
    let _ := hfd (j + 1)
    exact LinearMap.finrank_le_finrank_of_injective (hmulL_inj j)
  have hsurj_step : ∀ j : Nat, Function.Surjective (mulL j) → Function.Surjective (mulL (j + 1)) := by
    intro j hsurj y
    obtain ⟨⟨h, hh⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨g, hg_hom, hh_eq⟩ := mem_homogeneousSubmodule_succ_decomp hh
    have hg_lift : ∀ i : Fin n, ∃ f : MvPolynomial.homogeneousSubmodule (Fin n) k j,
        g i - ℓ * f.1 ∈ I := by
      intro i
      obtain ⟨x, hx⟩ := hsurj (Submodule.Quotient.mk ⟨g i, hg_hom i⟩)
      obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
      refine ⟨f, ?_⟩
      have hsub : Submodule.Quotient.mk (⟨g i, hg_hom i⟩ : MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1)) -
          mulL j (Submodule.Quotient.mk f) = 0 := by rw [hx, sub_self]
      change Submodule.Quotient.mk (⟨g i - ℓ * f.1, _⟩ :
          MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1)) = 0 at hsub
      rw [Submodule.Quotient.mk_eq_zero] at hsub; exact hsub
    choose f hf using hg_lift
    let F : MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1) :=
      ⟨∑ i : Fin n, MvPolynomial.X i * (f i).1, by
        rw [MvPolynomial.mem_homogeneousSubmodule]
        apply MvPolynomial.IsHomogeneous.sum
        intro i _
        have := MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X k i) (f i).2
        rwa [add_comm] at this⟩
    refine ⟨Submodule.Quotient.mk F, ?_⟩
    change Submodule.Quotient.mk (⟨ℓ * F.1, _⟩ :
        MvPolynomial.homogeneousSubmodule (Fin n) k (j + 1 + 1)) = Submodule.Quotient.mk ⟨h, hh⟩
    rw [Submodule.Quotient.eq]
    change ℓ * F.1 - h ∈ I
    have hdiff : ℓ * F.1 - h = - ∑ i : Fin n, MvPolynomial.X i * (g i - ℓ * (f i).1) := by
      rw [hh_eq]
      simp only [F, Finset.mul_sum, mul_sub, Finset.sum_sub_distrib, neg_sub]
      congr 1
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hdiff]
    exact I.neg_mem (I.sum_mem fun i _ => I.mul_mem_left _ (hf i))
  have hstab : ∀ j : Nat, hilbertFunction I j = hilbertFunction I (j + 1) →
      ∀ m ≥ j, hilbertFunction I m = hilbertFunction I j := by
    intro j heq
    let _ := hfd j
    let _ := hfd (j + 1)
    have hsurj0 : Function.Surjective (mulL j) := by
      rw [← LinearMap.range_eq_top]
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj (hmulL_inj j)]
      exact heq
    have hsurj_all : ∀ d : Nat, Function.Surjective (mulL (j + d)) := by
      intro d
      induction d with
      | zero => simpa using hsurj0
      | succ d ih => exact hsurj_step (j + d) ih
    intro m hm
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction d with
    | zero => simp
    | succ d ih =>
      have hbij : Function.Bijective (mulL (j + d)) := ⟨hmulL_inj (j + d), hsurj_all d⟩
      have hstep : hilbertFunction I (j + d) = hilbertFunction I (j + d + 1) :=
        (LinearEquiv.ofBijective (mulL (j + d)) hbij).finrank_eq
      rw [← Nat.add_assoc, ← hstep, ih (Nat.le_add_right j d)]
  have hmono_le : ∀ a b : Nat, a ≤ b → hilbertFunction I a ≤ hilbertFunction I b := by
    intro a b hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
    induction d with
    | zero => exact le_refl _
    | succ d ih => exact (ih (Nat.le_add_right a d)).trans (hmono (a + d))
  obtain ⟨N, hN⟩ := hconst
  have hle_c : ∀ j : Nat, hilbertFunction I j ≤ c := fun j => by
    have h1 := hmono_le j (max j N) (le_max_left j N)
    rwa [hN (max j N) (le_max_right j N)] at h1
  have h1notI : (1 : MvPolynomial (Fin n) k) ∉ I := by
    intro h1I
    have htop : I = ⊤ := Ideal.eq_top_of_isUnit_mem I h1I isUnit_one
    have h0 : hilbertFunction I N = 0 := by
      have hpart : idealDegreePart I N = ⊤ := by
        rw [eq_top_iff]; intro x _; rw [idealDegreePart, Submodule.mem_comap, htop]; trivial
      rw [hilbertFunction, hpart]
      have : Subsingleton ((MvPolynomial.homogeneousSubmodule (Fin n) k N) ⧸
          (⊤ : Submodule k (MvPolynomial.homogeneousSubmodule (Fin n) k N))) :=
        Submodule.Quotient.subsingleton_iff.mpr rfl
      exact Module.finrank_zero_of_subsingleton
    have hNc := hN N (le_refl N)
    omega
  have h0_eq : hilbertFunction I 0 = 1 := hilbertFunction_zero_eq_one I h1notI
  have hstrict : ∀ j : Nat, hilbertFunction I j < c → j + 1 ≤ hilbertFunction I j := by
    intro j
    induction j with
    | zero => intro _; omega
    | succ j ih =>
      intro hlt
      have hlt_j : hilbertFunction I j < c := lt_of_le_of_lt (hmono j) hlt
      have hge_j := ih hlt_j
      have hne : hilbertFunction I j ≠ hilbertFunction I (j + 1) := by
        intro heq
        have hst := hstab j heq (max j N) (le_max_left j N)
        rw [hN (max j N) (le_max_right j N)] at hst
        omega
      have hlt_step : hilbertFunction I j < hilbertFunction I (j + 1) :=
        lt_of_le_of_ne (hmono j) hne
      omega
  have hbound : ∀ j ≥ c - 1, hilbertFunction I j = c := by
    intro j hj
    have hle := hle_c j
    by_contra hne
    have hlt : hilbertFunction I j < c := lt_of_le_of_ne hle hne
    have hge := hstrict j hlt
    omega
  exact ⟨hmono, hstab, hbound⟩

end Part1

/-! ## Section 3: Parts 2, 3, and 4 — Sharpness, Refutation, and Unboundedness -/

section Parts234

variable {k : Type u} [Field k]

/-- Part 2: Exact sharpness of `c - 1` for saturated ideals (`n ≥ 2`, `c ≥ 1`) via
`I = (x₀^c, x₂, ..., x_{n-1})`. -/
theorem part2_saturated_sharpness (n c : Nat) (hn : 2 ≤ n) (hc : 1 ≤ c) :
    ∃ I : Ideal (MvPolynomial (Fin n) k),
      IsHomogeneousIdeal I ∧ IsSaturated I ∧ HasConstantHilbertPoly I c ∧
      (∀ j < c - 1, hilbertFunction I j = j + 1) ∧
      (∀ j ≥ c - 1, hilbertFunction I j = c) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let P : (Fin n →₀ Nat) → Prop := fun m => c ≤ m i0 ∨ ∃ i : Fin n, 2 ≤ i.1 ∧ 0 < m i
  have hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b) := by
    intro a b ha
    rcases ha with h0 | ⟨i, hi2, hmi⟩
    · left; simp only [Finsupp.add_apply]; omega
    · right; exact ⟨i, hi2, by simp only [Finsupp.add_apply]; omega⟩
  classical
  let I := monoIdeal (k := k) P hP
  have hsat : IsSaturated I := by
    intro f hf m hm
    obtain ⟨N, hN⟩ := hf i1
    have hcoeff : (MvPolynomial.X i1 ^ N * f).coeff (m + Finsupp.single i1 N) = f.coeff m := by
      rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_mul]
      rw [Finset.sum_eq_single (Finsupp.single i1 N, m)]
      · simp [MvPolynomial.coeff_monomial]
      · intro p hp hne
        rw [Finset.mem_antidiagonal] at hp
        have h1 : p.1 ≠ Finsupp.single i1 N := fun h => by
          apply hne
          apply Prod.ext h
          rw [h, add_comm] at hp
          exact add_right_cancel hp
        simp [MvPolynomial.coeff_monomial, h1.symm]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr (add_comm _ _))).elim
    have hPmN : P (m + Finsupp.single i1 N) := hN (m + Finsupp.single i1 N) (by rwa [hcoeff])
    rcases hPmN with h0 | ⟨i, hi2, hmi⟩
    · left
      have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
      simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] using h0
    · right
      have hne : i ≠ i1 := fun h => by subst h; simp [i1] at hi2
      exact ⟨i, hi2, by simpa [Finsupp.add_apply, Finsupp.single_eq_of_ne hne] using hmi⟩
  have hhf : ∀ j : Nat, hilbertFunction I j = min (j + 1) c := by
    intro j
    rw [hilbertFunction_monoIdeal (k := k) P hP j]
    let e : Fin (min (j + 1) c) ≃
        {m : Fin n →₀ Nat // m ∈ (degMultiIndices n j).filter (fun m => ¬ P m)} :=
      { toFun := fun a =>
          ⟨Finsupp.single i0 a.1 + Finsupp.single i1 (j - a.1), by
            rw [Finset.mem_filter, mem_degMultiIndices]
            have ha_le : a.1 ≤ j := by have := a.2; omega
            have ha_lt : a.1 < c := by have := a.2; omega
            have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
            refine ⟨?_, ?_⟩
            · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
            · dsimp only [P]; push Not
              refine ⟨?_, fun i hi2 => ?_⟩
              · simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, ha_lt]
              · have hne0 : i ≠ i0 := fun h => by subst h; simp [i0] at hi2
                have hne1 : i ≠ i1 := fun h => by subst h; simp [i1] at hi2
                simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne0, Finsupp.single_eq_of_ne hne1]⟩
        invFun := fun m => ⟨m.1 i0, by
          have hm := m.2
          rw [Finset.mem_filter, mem_degMultiIndices] at hm
          have hnotP := hm.2
          dsimp only [P] at hnotP; push Not at hnotP
          have hle : m.1 i0 ≤ m.1.degree := le_degree m.1 i0
          have h1 : m.1 i0 < c := hnotP.1
          have h2 : m.1 i0 < j + 1 := by omega
          exact Nat.lt_min.mpr ⟨h2, h1⟩⟩
        left_inv := fun a => by
          apply Fin.ext
          have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
        right_inv := fun m => by
          apply Subtype.ext; ext r
          have hm := m.2
          rw [Finset.mem_filter, mem_degMultiIndices] at hm
          have hnotP := hm.2
          dsimp only [P] at hnotP; push Not at hnotP
          have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
          have hdeg_sum : m.1 i0 + m.1 i1 = j := by
            calc m.1 i0 + m.1 i1
                = ∑ r ∈ ({i0, i1} : Finset (Fin n)), m.1 r := (Finset.sum_pair h01).symm
              _ = ∑ r : Fin n, m.1 r := Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                  have hr2 : 2 ≤ r.1 := by
                    have h1 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
                    have h2 : r.1 ≠ 1 := fun h => hr.2 (Fin.ext h)
                    omega
                  exact Nat.eq_zero_of_le_zero (hnotP.2 r hr2)
              _ = m.1.degree := (degree_eq_sum m.1).symm
              _ = j := hm.1
          by_cases hr0 : r = i0
          · subst hr0; simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
          · by_cases hr1 : r = i1
            · subst hr1
              simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm]
              omega
            · have hr2 : 2 ≤ r.1 := by
                have h1 : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
                have h2 : r.1 ≠ 1 := fun h => hr1 (Fin.ext h)
                omega
              have hmr0 : m.1 r = 0 := Nat.eq_zero_of_le_zero (hnotP.2 r hr2)
              simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hr0, Finsupp.single_eq_of_ne hr1, hmr0] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  refine ⟨I, isHomogeneousIdeal_monoIdeal P hP, hsat,
    ⟨c - 1, fun j hj => by rw [hhf j]; omega⟩,
    fun j hj => by rw [hhf j]; omega,
    fun j hj => by rw [hhf j]; omega⟩

/-- Part 3: Exact refutation of `j₀ ≤ n(d - 1)` via `I = (x₀^d, ..., x_{n-1}^d)`. -/
theorem part3_refute_nd_minus_one (n d : Nat) (_hn : 1 ≤ n) (hd : 1 ≤ d) :
    ∃ I : Ideal (MvPolynomial (Fin n) k),
      IsHomogeneousIdeal I ∧ IsGeneratedInDegLe I d ∧ HasConstantHilbertPoly I 0 ∧
      hilbertFunction I (n * (d - 1)) = 1 ∧
      (∀ j > n * (d - 1), hilbertFunction I j = 0) := by
  let P : (Fin n →₀ Nat) → Prop := fun m => ∃ i : Fin n, d ≤ m i
  have hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b) := by
    intro a b ⟨i, hi⟩
    exact ⟨i, by simp only [Finsupp.add_apply]; omega⟩
  classical
  let I := monoIdeal (k := k) P hP
  have hgen : IsGeneratedInDegLe I d := by
    refine ⟨Set.range (fun i : Fin n => MvPolynomial.X i ^ d), ?_, ?_⟩
    · apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩ m hm
        dsimp only at hm
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hm
        split_ifs at hm with heq
        · subst heq; exact ⟨i, by simp⟩
        · exact (hm rfl).elim
      · intro f hf
        rw [MvPolynomial.as_sum f]
        apply Ideal.sum_mem
        intro m hm
        obtain ⟨i, hi⟩ := hf m (MvPolynomial.mem_support_iff.mp hm)
        have hdecomp : Finsupp.single i d + (m - Finsupp.single i d) = m := by
          ext r
          by_cases hri : r = i
          · subst hri; simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.tsub_apply]
            omega
          · simp [hri]
        have hmon : MvPolynomial.monomial m (f.coeff m) =
            MvPolynomial.X i ^ d * MvPolynomial.monomial (m - Finsupp.single i d) (f.coeff m) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul, hdecomp]
        rw [hmon]
        exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)
    · rintro _ ⟨i, rfl⟩
      exact ⟨d, le_refl d, MvPolynomial.isHomogeneous_X_pow (R := k) i d⟩
  have htop_eq : hilbertFunction I (n * (d - 1)) = 1 := by
    rw [hilbertFunction_monoIdeal (k := k) P hP (n * (d - 1))]
    let mTop : Fin n →₀ Nat := Finsupp.equivFunOnFinite.symm (fun _ => d - 1)
    have hcard_eq : (degMultiIndices n (n * (d - 1))).filter (fun m => ¬ P m) = {mTop} := by
      ext m
      simp only [Finset.mem_filter, mem_degMultiIndices, Finset.mem_singleton]
      constructor
      · rintro ⟨hdeg, hnotP⟩
        dsimp only [P] at hnotP; push Not at hnotP
        have hle : ∀ i : Fin n, m i ≤ d - 1 := fun i => by have := hnotP i; omega
        have hsum_eq : ∑ i : Fin n, m i = ∑ _i : Fin n, (d - 1) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, ← hdeg, degree_eq_sum]
        have hall_eq : ∀ i ∈ (Finset.univ : Finset (Fin n)), m i = d - 1 :=
          (Finset.sum_eq_sum_iff_of_le (fun i _ => hle i)).mp hsum_eq
        ext i
        simpa [mTop, Finsupp.equivFunOnFinite] using hall_eq i (Finset.mem_univ i)
      · rintro rfl
        refine ⟨?_, ?_⟩
        · rw [degree_eq_sum]
          simp [mTop, Finsupp.equivFunOnFinite]
        · dsimp only [P]; push Not
          intro i
          have hval : mTop i = d - 1 := by simp [mTop, Finsupp.equivFunOnFinite]
          omega
    rw [hcard_eq, Finset.card_singleton]
  have hgt_zero : ∀ j > n * (d - 1), hilbertFunction I j = 0 := by
    intro j hj
    rw [hilbertFunction_monoIdeal (k := k) P hP j, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro m hm
    rw [mem_degMultiIndices] at hm
    dsimp only [P]; push Not
    by_contra hall
    push Not at hall
    have hle : ∀ i : Fin n, m i ≤ d - 1 := fun i => by have := hall i; omega
    have hsum : m.degree ≤ n * (d - 1) := by
      rw [degree_eq_sum]
      calc ∑ i : Fin n, m i ≤ ∑ _i : Fin n, (d - 1) := Finset.sum_le_sum fun i _ => hle i
        _ = n * (d - 1) := by simp
    omega
  exact ⟨I, isHomogeneousIdeal_monoIdeal P hP, hgen,
    ⟨n * (d - 1) + 1, fun j hj => hgt_zero j (by omega)⟩,
    htop_eq, hgt_zero⟩

/-- Part 4: Unbounded index of regularity without saturation for fixed `n ≥ 2` and `c ≥ 1`, via
`I = (x₀^{c+1}, x₀^c x₁^{M+1}, x₂, ..., x_{n-1})`. -/
theorem part4_unsaturated_unbounded (n c M : Nat) (hn : 2 ≤ n) (_hc : 1 ≤ c) :
    ∃ I : Ideal (MvPolynomial (Fin n) k),
      IsHomogeneousIdeal I ∧ HasConstantHilbertPoly I c ∧
      hilbertFunction I (c + M) = c + 1 ∧
      (∀ j ≥ c + M + 1, hilbertFunction I j = c) := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  let P : (Fin n →₀ Nat) → Prop := fun m =>
    (c + 1 ≤ m i0) ∨ (c ≤ m i0 ∧ M + 1 ≤ m i1) ∨ (∃ i : Fin n, 2 ≤ i.1 ∧ 0 < m i)
  have hP : ∀ a b : Fin n →₀ Nat, P a → P (a + b) := by
    intro a b ha
    rcases ha with h1 | ⟨h1, h2⟩ | ⟨i, hi2, hmi⟩
    · left; simp only [Finsupp.add_apply]; omega
    · right; left; simp only [Finsupp.add_apply]; omega
    · right; right; exact ⟨i, hi2, by simp only [Finsupp.add_apply]; omega⟩
  classical
  let I := monoIdeal (k := k) P hP
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have hval_cM : hilbertFunction I (c + M) = c + 1 := by
    rw [hilbertFunction_monoIdeal (k := k) P hP (c + M)]
    let e : Fin (c + 1) ≃
        {m : Fin n →₀ Nat // m ∈ (degMultiIndices n (c + M)).filter (fun m => ¬ P m)} :=
      { toFun := fun a =>
          ⟨Finsupp.single i0 a.1 + Finsupp.single i1 (c + M - a.1), by
            rw [Finset.mem_filter, mem_degMultiIndices]
            have ha_le : a.1 ≤ c := Nat.lt_succ_iff.mp a.2
            refine ⟨?_, ?_⟩
            · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
            · dsimp only [P]; push Not
              refine ⟨?_, ?_, fun i hi2 => ?_⟩
              · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, add_zero]; omega
              · intro hge
                simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne h01, Finsupp.single_eq_of_ne h01.symm,
                  add_zero, zero_add] at hge ⊢
                omega
              · have hne0 : i ≠ i0 := fun h => by subst h; simp [i0] at hi2
                have hne1 : i ≠ i1 := fun h => by subst h; simp [i1] at hi2
                simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne0, Finsupp.single_eq_of_ne hne1]⟩
        invFun := fun m => ⟨m.1 i0, by
          have hm := m.2
          rw [Finset.mem_filter, mem_degMultiIndices] at hm
          have hnotP := hm.2
          dsimp only [P] at hnotP; push Not at hnotP
          exact hnotP.1⟩
        left_inv := fun a => by
          apply Fin.ext
          simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
        right_inv := fun m => by
          apply Subtype.ext; ext r
          have hm := m.2
          rw [Finset.mem_filter, mem_degMultiIndices] at hm
          have hnotP := hm.2
          dsimp only [P] at hnotP; push Not at hnotP
          have hdeg_sum : m.1 i0 + m.1 i1 = c + M := by
            calc m.1 i0 + m.1 i1
                = ∑ r ∈ ({i0, i1} : Finset (Fin n)), m.1 r := (Finset.sum_pair h01).symm
              _ = ∑ r : Fin n, m.1 r := Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                  have hr2 : 2 ≤ r.1 := by
                    have h1 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
                    have h2 : r.1 ≠ 1 := fun h => hr.2 (Fin.ext h)
                    omega
                  exact Nat.eq_zero_of_le_zero (hnotP.2.2 r hr2)
              _ = m.1.degree := (degree_eq_sum m.1).symm
              _ = c + M := hm.1
          by_cases hr0 : r = i0
          · subst hr0; simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
          · by_cases hr1 : r = i1
            · subst hr1
              simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm]
              omega
            · have hr2 : 2 ≤ r.1 := by
                have h1 : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
                have h2 : r.1 ≠ 1 := fun h => hr1 (Fin.ext h)
                omega
              have hmr0 : m.1 r = 0 := Nat.eq_zero_of_le_zero (hnotP.2.2 r hr2)
              simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hr0, Finsupp.single_eq_of_ne hr1, hmr0] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  have hval_ge : ∀ j ≥ c + M + 1, hilbertFunction I j = c := by
    intro j hj
    rw [hilbertFunction_monoIdeal (k := k) P hP j]
    let e : Fin c ≃
        {m : Fin n →₀ Nat // m ∈ (degMultiIndices n j).filter (fun m => ¬ P m)} :=
      { toFun := fun a =>
          ⟨Finsupp.single i0 a.1 + Finsupp.single i1 (j - a.1), by
            rw [Finset.mem_filter, mem_degMultiIndices]
            have ha_lt : a.1 < c := a.2
            refine ⟨?_, ?_⟩
            · rw [map_add, Finsupp.degree_single, Finsupp.degree_single]; omega
            · dsimp only [P]; push Not
              refine ⟨?_, ?_, fun i hi2 => ?_⟩
              · simp only [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01, add_zero]; omega
              · intro hge
                simp only [Finsupp.add_apply, Finsupp.single_eq_same,
                  Finsupp.single_eq_of_ne h01, add_zero] at hge
                omega
              · have hne0 : i ≠ i0 := fun h => by subst h; simp [i0] at hi2
                have hne1 : i ≠ i1 := fun h => by subst h; simp [i1] at hi2
                simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hne0, Finsupp.single_eq_of_ne hne1]⟩
        invFun := fun m => ⟨m.1 i0, by
          have hm := m.2
          rw [Finset.mem_filter, mem_degMultiIndices] at hm
          have hnotP := hm.2
          dsimp only [P] at hnotP; push Not at hnotP
          have hdeg_sum : m.1 i0 + m.1 i1 = j := by
            calc m.1 i0 + m.1 i1
                = ∑ r ∈ ({i0, i1} : Finset (Fin n)), m.1 r := (Finset.sum_pair h01).symm
              _ = ∑ r : Fin n, m.1 r := Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                  have hr2 : 2 ≤ r.1 := by
                    have h1 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
                    have h2 : r.1 ≠ 1 := fun h => hr.2 (Fin.ext h)
                    omega
                  exact Nat.eq_zero_of_le_zero (hnotP.2.2 r hr2)
              _ = m.1.degree := (degree_eq_sum m.1).symm
              _ = j := hm.1
          by_contra hge
          push Not at hge
          have h1 : m.1 i0 < c + 1 := hnotP.1
          have h2 : m.1 i1 < M + 1 := hnotP.2.1 hge
          omega⟩
        left_inv := fun a => by
          apply Fin.ext
          simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
        right_inv := fun m => by
          apply Subtype.ext; ext r
          have hm := m.2
          rw [Finset.mem_filter, mem_degMultiIndices] at hm
          have hnotP := hm.2
          dsimp only [P] at hnotP; push Not at hnotP
          have hdeg_sum : m.1 i0 + m.1 i1 = j := by
            calc m.1 i0 + m.1 i1
                = ∑ r ∈ ({i0, i1} : Finset (Fin n)), m.1 r := (Finset.sum_pair h01).symm
              _ = ∑ r : Fin n, m.1 r := Finset.sum_subset (Finset.subset_univ _) fun r _ hr => by
                  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr
                  have hr2 : 2 ≤ r.1 := by
                    have h1 : r.1 ≠ 0 := fun h => hr.1 (Fin.ext h)
                    have h2 : r.1 ≠ 1 := fun h => hr.2 (Fin.ext h)
                    omega
                  exact Nat.eq_zero_of_le_zero (hnotP.2.2 r hr2)
              _ = m.1.degree := (degree_eq_sum m.1).symm
              _ = j := hm.1
          by_cases hr0 : r = i0
          · subst hr0; simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01]
          · by_cases hr1 : r = i1
            · subst hr1
              simp [Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h01.symm]
              omega
            · have hr2 : 2 ≤ r.1 := by
                have h1 : r.1 ≠ 0 := fun h => hr0 (Fin.ext h)
                have h2 : r.1 ≠ 1 := fun h => hr1 (Fin.ext h)
                omega
              have hmr0 : m.1 r = 0 := Nat.eq_zero_of_le_zero (hnotP.2.2 r hr2)
              simp [Finsupp.add_apply, Finsupp.single_eq_of_ne hr0, Finsupp.single_eq_of_ne hr1, hmr0] }
    have hcard := Fintype.card_congr e
    rw [Fintype.card_fin, Fintype.card_coe] at hcard
    exact hcard.symm
  exact ⟨I, isHomogeneousIdeal_monoIdeal P hP,
    ⟨c + M + 1, hval_ge⟩, hval_cM, hval_ge⟩

end Parts234

end OMA.Proof_mo_499106

/-- Main solution theorem matching `OMA.S_mo_499106.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_499106.main := by
  intro k _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _ n I c hn hc hhom hsat hconst
    exact OMA.Proof_mo_499106.part1_saturated_bound n I c hn hc hhom hsat hconst
  · intro n c hn hc
    exact OMA.Proof_mo_499106.part2_saturated_sharpness n c hn hc
  · intro n d hn hd
    exact OMA.Proof_mo_499106.part3_refute_nd_minus_one n d hn hd
  · intro n c M hn hc
    exact OMA.Proof_mo_499106.part4_unsaturated_unbounded n c M hn hc
