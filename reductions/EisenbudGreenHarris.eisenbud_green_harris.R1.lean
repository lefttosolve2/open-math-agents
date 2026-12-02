import FormalConjectures.Paper.EisenbudGreenHarris
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Reduction of the Eisenbud–Green–Harris conjecture (`n ≤ 2` vs `3 ≤ n`)

The Eisenbud–Green–Harris (EGH) conjecture states that if a homogeneous ideal
`I ⊆ k[x_1, ..., x_n]` contains a regular sequence of forms of degrees `d_1 ≤ ... ≤ d_c`,
then `I` has the same Hilbert function as `L + (x_1^{d_1}, ..., x_c^{d_c})` for some lex
ideal `L`.

This reduction performs two steps in `main`:
1. **Universe descent (`Type u → Type 0`)**: Since `k[x_1, ..., x_n]` is Noetherian, a
   homogeneous generating set of `I` together with the regular sequence `f_1, ..., f_c` uses
   only finitely many field coefficients. Descending to the finitely generated subfield
   `k₀ : Type` (realised via `FractionRing (MvPolynomial (Fin m) ℤ ⧸ ker ψ)`) preserves
   homogeneity, regular sequences, Hilbert functions, and lex-plus-powers ideals via
   coefficientwise `k₀`-linear retractions `k →ₗ[k₀] k₀`.
2. **Variable-count split**: Separates the regime `n ≤ 2` (`H1`, the full two-variable
   Eisenbud–Green–Harris theorem, including Macaulay's theorem in `≤ 2` variables and the
   `c = 1, 2` regular-sequence cases) from the open regime `3 ≤ n` (`H2`).

Credit: @IvanWest33
-/

namespace OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1

open MvPolynomial
open scoped Classical

private noncomputable def mapCoeff {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (ℓ : k →ₗ[k₀] k₀) : MvPolynomial (Fin n) k →ₗ[k₀] MvPolynomial (Fin n) k₀ where
  toFun p := ∑ m ∈ p.support, monomial m (ℓ (p.coeff m))
  map_add' p q := by
    ext m
    have h : ∀ r : MvPolynomial (Fin n) k,
        (∑ u ∈ r.support, monomial u (ℓ (r.coeff u))).coeff m = ℓ (r.coeff m) := by
      intro r
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hr
      · rfl
      · rw [notMem_support_iff.mp hr, map_zero]
    rw [coeff_add, h (p + q), h p, h q, coeff_add, map_add]
  map_smul' a p := by
    ext m
    have h : ∀ r : MvPolynomial (Fin n) k,
        (∑ u ∈ r.support, monomial u (ℓ (r.coeff u))).coeff m = ℓ (r.coeff m) := by
      intro r
      simp only [coeff_sum, coeff_monomial, Finset.sum_ite_eq']
      split_ifs with hr
      · rfl
      · rw [notMem_support_iff.mp hr, map_zero]
    rw [h (a • p), RingHom.id_apply, coeff_smul, coeff_smul, h p, map_smul]

private lemma coeff_mapCoeff {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (ℓ : k →ₗ[k₀] k₀) (p : MvPolynomial (Fin n) k) (m : Fin n →₀ ℕ) :
    (mapCoeff ℓ p).coeff m = ℓ (p.coeff m) := by
  simp only [mapCoeff, LinearMap.coe_mk, AddHom.coe_mk, coeff_sum, coeff_monomial,
    Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · rw [notMem_support_iff.mp h, map_zero]

private lemma mapCoeff_map_eq {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (φ : k →ₗ[k₀] k₀) (hφ : ∀ a : k₀, φ (algebraMap k₀ k a) = a)
    (p : MvPolynomial (Fin n) k₀) :
    mapCoeff φ (MvPolynomial.map (algebraMap k₀ k) p) = p := by
  ext m
  rw [coeff_mapCoeff, coeff_map, hφ]

private lemma mapCoeff_mul_map {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (ℓ : k →ₗ[k₀] k₀) (q : MvPolynomial (Fin n) k) (p : MvPolynomial (Fin n) k₀) :
    mapCoeff ℓ (q * MvPolynomial.map (algebraMap k₀ k) p) = mapCoeff ℓ q * p := by
  ext m
  rw [coeff_mapCoeff, coeff_mul, coeff_mul, map_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [coeff_map, coeff_mapCoeff, mul_comm (q.coeff x.1), ← Algebra.smul_def, map_smul,
    smul_eq_mul, mul_comm]

private lemma mapCoeff_smul_map {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (ℓ : k →ₗ[k₀] k₀) (c : k) (p : MvPolynomial (Fin n) k₀) :
    mapCoeff ℓ (c • MvPolynomial.map (algebraMap k₀ k) p) = ℓ c • p := by
  ext m
  rw [coeff_mapCoeff, coeff_smul, coeff_smul, coeff_map, smul_eq_mul, smul_eq_mul,
    mul_comm c, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]

private lemma exists_retraction {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k] :
    ∃ φ : k →ₗ[k₀] k₀, ∀ a : k₀, φ (algebraMap k₀ k a) = a := by
  have hinj : Function.Injective (Algebra.linearMap k₀ k) := (algebraMap k₀ k).injective
  obtain ⟨φ, hφ⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨φ, fun a => by simpa using LinearMap.congr_fun hφ a⟩

private lemma exists_functional_eq_one {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    {c : k} (hc : c ≠ 0) :
    ∃ ℓ : k →ₗ[k₀] k₀, ℓ c = 1 := by
  let f : k₀ →ₗ[k₀] k := LinearMap.toSpanSingleton k₀ k c
  have hinj : Function.Injective f := by
    intro a b hab
    have : (a - b) • c = 0 := by
      simpa [f, sub_smul, sub_eq_zero] using hab
    rcases smul_eq_zero.mp this with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hc
  obtain ⟨ℓ, hℓ⟩ := LinearMap.exists_leftInverse_of_injective f (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨ℓ, ?_⟩
  have := LinearMap.congr_fun hℓ 1
  simpa [f] using this

private lemma mem_of_map_mem {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (J₀ : Ideal (MvPolynomial (Fin n) k₀)) (p : MvPolynomial (Fin n) k₀)
    (hp : MvPolynomial.map (algebraMap k₀ k) p ∈ J₀.map (MvPolynomial.map (algebraMap k₀ k))) :
    p ∈ J₀ := by
  obtain ⟨φ, hφ⟩ := exists_retraction (k₀ := k₀) (k := k)
  rw [Ideal.map, Submodule.mem_span_set] at hp
  rcases hp with ⟨g, hg_supp, hg_sum⟩
  have h1 : mapCoeff φ (Finsupp.sum g fun s q => q • s) = p := by
    rw [hg_sum, mapCoeff_map_eq φ hφ]
  rw [← h1, Finsupp.sum, map_sum]
  refine J₀.sum_mem fun s hs => ?_
  rcases hg_supp hs with ⟨s₀, hs₀, rfl⟩
  rw [smul_eq_mul, mapCoeff_mul_map]
  exact J₀.mul_mem_left _ hs₀

private lemma isRegular_of_map {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (rs : List (MvPolynomial (Fin n) k₀))
    (hreg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k)
      (rs.map (MvPolynomial.map (algebraMap k₀ k)))) :
    RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k₀) rs := by
  let Φ : MvPolynomial (Fin n) k₀ →+* MvPolynomial (Fin n) k :=
    MvPolynomial.map (algebraMap k₀ k)
  refine ⟨⟨?_⟩, ?_⟩
  · intro i hi
    have hi' : i < (rs.map Φ).length := by simpa using hi
    have hsmul := hreg.regular_mod_prev i hi'
    intro x y hxy
    refine Quotient.inductionOn₂' x y (fun a b hab => ?_) hxy
    change Submodule.Quotient.mk a = Submodule.Quotient.mk b
    rw [Submodule.Quotient.eq']
    have hmem0 : rs[i] * (-a + b) ∈ Ideal.ofList (rs.take i) := by
      change Submodule.Quotient.mk (rs[i] • a) = Submodule.Quotient.mk (rs[i] • b) at hab
      have hsub := (Submodule.Quotient.eq' _).mp hab
      have hmul : -(rs[i] • a) + rs[i] • b = rs[i] * (-a + b) := by
        simp only [smul_eq_mul]; ring
      rw [← hmul]
      simpa [Ideal.smul_top_eq_map] using hsub
    have hmem1 : -((rs.map Φ)[i] • Φ a) + (rs.map Φ)[i] • Φ b ∈
        (Ideal.ofList ((rs.map Φ).take i) • ⊤ : Submodule (MvPolynomial (Fin n) k) _) := by
      have h1 : Φ (rs[i] * (-a + b)) ∈ (Ideal.ofList (rs.take i)).map Φ :=
        Ideal.mem_map_of_mem Φ hmem0
      rw [Ideal.map_ofList, List.map_take] at h1
      have heq : -((rs.map Φ)[i] • Φ a) + (rs.map Φ)[i] • Φ b = Φ (rs[i] * (-a + b)) := by
        simp only [List.getElem_map, smul_eq_mul, map_mul, map_add, map_neg]; ring
      rw [heq]
      simpa [Ideal.smul_top_eq_map] using h1
    have hq1 : (rs.map Φ)[i] • (Submodule.Quotient.mk (Φ a) :
        MvPolynomial (Fin n) k ⧸ (Ideal.ofList ((rs.map Φ).take i) • ⊤ :
          Submodule (MvPolynomial (Fin n) k) _)) =
        (rs.map Φ)[i] • Submodule.Quotient.mk (Φ b) := by
      rw [← Submodule.Quotient.mk_smul, ← Submodule.Quotient.mk_smul, Submodule.Quotient.eq']
      exact hmem1
    have hq2 := hsmul hq1
    have hmem2 : Φ (-a + b) ∈ (Ideal.ofList (rs.take i)).map Φ := by
      have h2 := (Submodule.Quotient.eq' _).mp hq2
      rw [Ideal.map_ofList, List.map_take]
      simpa [map_add, map_neg, Ideal.smul_top_eq_map] using h2
    have hmem3 : -a + b ∈ Ideal.ofList (rs.take i) := mem_of_map_mem _ _ hmem2
    simpa [Ideal.smul_top_eq_map] using hmem3
  · intro htop
    apply hreg.top_ne_smul
    rw [eq_comm, Submodule.eq_top_iff'] at htop ⊢
    intro x
    have h1 : (1 : MvPolynomial (Fin n) k₀) ∈ Ideal.ofList rs := by
      simpa [Ideal.smul_top_eq_map] using htop 1
    have h1' : (1 : MvPolynomial (Fin n) k) ∈ Ideal.ofList (rs.map Φ) := by
      have := Ideal.mem_map_of_mem Φ h1
      rwa [Ideal.map_ofList, map_one] at this
    have hx : x ∈ Ideal.ofList (rs.map Φ) := by
      simpa using (Ideal.ofList (rs.map Φ)).mul_mem_left x h1'
    simpa [Ideal.smul_top_eq_map] using hx

private lemma map_isHomogeneous {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    {p : MvPolynomial (Fin n) k₀} {e : ℕ} (hp : p.IsHomogeneous e) :
    (MvPolynomial.map (algebraMap k₀ k) p).IsHomogeneous e := by
  intro m hm
  rw [coeff_map] at hm
  exact hp (fun h => hm (by rw [h, map_zero]))

private lemma isHomogeneous_of_map {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    {p : MvPolynomial (Fin n) k₀} {e : ℕ}
    (hp : (MvPolynomial.map (algebraMap k₀ k) p).IsHomogeneous e) :
    p.IsHomogeneous e := by
  intro m hm
  apply hp
  rw [coeff_map]
  exact fun h => hm ((algebraMap k₀ k).injective (by simpa using h))

private lemma map_homogeneousComponent {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (e : ℕ) (p : MvPolynomial (Fin n) k₀) :
    homogeneousComponent e (MvPolynomial.map (algebraMap k₀ k) p) =
      MvPolynomial.map (algebraMap k₀ k) (homogeneousComponent e p) := by
  ext m
  rw [coeff_homogeneousComponent, coeff_map, coeff_map, coeff_homogeneousComponent]
  split_ifs <;> simp

private lemma hilbertFunction_map_eq {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (J₀ : Ideal (MvPolynomial (Fin n) k₀))
    (hJ₀ : ∀ p ∈ J₀, ∀ e, homogeneousComponent e p ∈ J₀) (e : ℕ) :
    hilbertFunction J₀ e = hilbertFunction (J₀.map (MvPolynomial.map (algebraMap k₀ k))) e := by
  let Φ : MvPolynomial (Fin n) k₀ →+* MvPolynomial (Fin n) k :=
    MvPolynomial.map (algebraMap k₀ k)
  let V₀ : Submodule k₀ (MvPolynomial (Fin n) k₀) :=
    Submodule.restrictScalars k₀ J₀ ⊓ homogeneousSubmodule (Fin n) k₀ e
  let V : Submodule k (MvPolynomial (Fin n) k) :=
    Submodule.restrictScalars k (J₀.map Φ) ⊓ homogeneousSubmodule (Fin n) k e
  have hΦ_mem : ∀ v : V₀, Φ v.1 ∈ V := fun v =>
    ⟨Ideal.mem_map_of_mem Φ v.2.1, map_isHomogeneous v.2.2⟩
  let b := Module.Basis.ofVectorSpace k₀ V₀
  let fam : Module.Basis.ofVectorSpaceIndex k₀ V₀ → V := fun i => ⟨Φ (b i).1, hΦ_mem (b i)⟩
  have hli : LinearIndependent k fam := by
    rw [linearIndependent_iff']
    intro s c hsum i hi
    by_contra hci
    obtain ⟨ℓ, hℓ⟩ := exists_functional_eq_one (k₀ := k₀) hci
    have h0 : mapCoeff ℓ (∑ j ∈ s, c j • Φ (b j).1) = 0 := by
      have hv : (∑ j ∈ s, c j • fam j).1 = 0 := congrArg Subtype.val hsum
      have hv' : ∑ j ∈ s, c j • Φ (b j).1 = 0 := by simpa [fam] using hv
      rw [hv', map_zero]
    rw [map_sum] at h0
    have h0' : ∑ j ∈ s, ℓ (c j) • (b j).1 = 0 := by
      simpa [Φ, mapCoeff_smul_map] using h0
    have h0'' : ∑ j ∈ s, ℓ (c j) • b j = 0 := Subtype.ext (by simpa using h0')
    have hcoeff0 : ℓ (c i) = 0 :=
      linearIndependent_iff'.mp b.linearIndependent s (fun j => ℓ (c j)) h0'' i hi
    rw [hℓ] at hcoeff0
    exact one_ne_zero hcoeff0
  have hΦ_span : ∀ w : V₀, (⟨Φ w.1, hΦ_mem w⟩ : V) ∈ Submodule.span k (Set.range fam) := by
    intro w
    have hw : w = ∑ i ∈ (b.repr w).support, b.repr w i • b i := by
      have h := b.linearCombination_repr w
      rw [Finsupp.linearCombination_apply, Finsupp.sum] at h
      exact h.symm
    have hw1 : (⟨Φ w.1, hΦ_mem w⟩ : V) =
        ∑ i ∈ (b.repr w).support, algebraMap k₀ k (b.repr w i) • fam i := by
      apply Subtype.ext
      have hval : w.1 = ∑ i ∈ (b.repr w).support, b.repr w i • (b i).1 := by
        simpa using congrArg Subtype.val hw
      change Φ w.1 = _
      rw [hval, map_sum]
      simp only [Submodule.coe_sum, SetLike.val_smul, fam]
      refine Finset.sum_congr rfl fun i _ => ?_
      ext m
      rw [coeff_map, coeff_smul, coeff_smul, coeff_map, smul_eq_mul, smul_eq_mul, map_mul]
    rw [hw1]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hspan : Submodule.span k (Set.range fam) = ⊤ := by
    rw [eq_top_iff]
    intro v _
    have hvJ : v.1 ∈ J₀.map Φ := v.2.1
    have hvhom : v.1.IsHomogeneous e := v.2.2
    rw [Ideal.map, Submodule.mem_span_set] at hvJ
    rcases hvJ with ⟨g, hg_supp, hg_sum⟩
    have hv_eq : v.1 = ∑ s ∈ g.support, homogeneousComponent e (g s * s) := by
      calc v.1 = homogeneousComponent e v.1 := (homogeneousComponent_eq_self hvhom).symm
        _ = homogeneousComponent e (Finsupp.sum g fun s q => q • s) := by rw [hg_sum]
        _ = ∑ s ∈ g.support, homogeneousComponent e (g s * s) := by
            rw [Finsupp.sum, map_sum]
            refine Finset.sum_congr rfl fun s _ => by rw [smul_eq_mul]
    have hterm : ∀ s ∈ g.support, ∃ w : V, w.1 = homogeneousComponent e (g s * s) ∧
        w ∈ Submodule.span k (Set.range fam) := by
      intro s hs
      rcases hg_supp hs with ⟨s₀, hs₀, rfl⟩
      have hgs : g (Φ s₀) = ∑ m ∈ (g (Φ s₀)).support, (g (Φ s₀)).coeff m • monomial m (1 : k) := by
        conv_lhs => rw [as_sum (g (Φ s₀))]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_monomial, smul_eq_mul, mul_one]
      have hcomp : homogeneousComponent e (g (Φ s₀) * Φ s₀) =
          ∑ m ∈ (g (Φ s₀)).support, (g (Φ s₀)).coeff m •
            Φ (homogeneousComponent e (monomial m (1 : k₀) * s₀)) := by
        conv_lhs => rw [hgs, Finset.sum_mul, map_sum]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [smul_mul_assoc, LinearMap.map_smul]
        congr 1
        have hmon : monomial m (1 : k) * Φ s₀ = Φ (monomial m (1 : k₀) * s₀) := by
          rw [map_mul, map_monomial, RingHom.map_one]
        rw [hmon, map_homogeneousComponent]
      have hw_mem : ∀ m : Fin n →₀ ℕ, homogeneousComponent e (monomial m (1 : k₀) * s₀) ∈ V₀ :=
        fun m => ⟨hJ₀ _ (J₀.mul_mem_left _ hs₀) e, homogeneousComponent_isHomogeneous e _⟩
      let w : V := ∑ m ∈ (g (Φ s₀)).support, (g (Φ s₀)).coeff m •
        ⟨Φ (homogeneousComponent e (monomial m (1 : k₀) * s₀)), hΦ_mem ⟨_, hw_mem m⟩⟩
      refine ⟨w, ?_, ?_⟩
      · simp only [w, Submodule.coe_sum, SetLike.val_smul, hcomp]
      · exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (hΦ_span ⟨_, hw_mem m⟩)
    choose w hw_eq hw_span using hterm
    have hv_sum : v = ∑ s ∈ g.support.attach, w s.1 s.2 := by
      apply Subtype.ext
      rw [hv_eq, Submodule.coe_sum]
      calc ∑ s ∈ g.support, homogeneousComponent e (g s * s)
          = ∑ s ∈ g.support.attach, homogeneousComponent e (g s.1 * s.1) :=
            (Finset.sum_attach g.support _).symm
        _ = ∑ s ∈ g.support.attach, (w s.1 s.2).1 :=
            Finset.sum_congr rfl fun s _ => (hw_eq s.1 s.2).symm
    rw [hv_sum]
    exact Submodule.sum_mem _ fun s _ => hw_span s.1 s.2
  let bV : Module.Basis (Module.Basis.ofVectorSpaceIndex k₀ V₀) k V :=
    Module.Basis.mk hli (le_of_eq hspan.symm)
  change Module.finrank k₀ V₀ = Module.finrank k V
  have h1 : Module.finrank k₀ V₀ =
      Cardinal.toNat (Cardinal.mk (Module.Basis.ofVectorSpaceIndex k₀ V₀)) := by
    rw [Module.finrank, ← b.mk_eq_rank'']
  have h2 : Module.finrank k V =
      Cardinal.toNat (Cardinal.mk (Module.Basis.ofVectorSpaceIndex k₀ V₀)) := by
    have hr := congrArg Cardinal.toNat bV.mk_eq_rank
    simpa [Module.finrank, Cardinal.toNat_lift] using hr.symm
  rw [h1, h2]

private lemma homogeneousComponent_monomial_mul {n : ℕ} {k : Type*} [Field k]
    (e : ℕ) (m : Fin n →₀ ℕ) (c : k) (p : MvPolynomial (Fin n) k) :
    homogeneousComponent e (monomial m c * p) =
      if m.degree ≤ e then monomial m c * homogeneousComponent (e - m.degree) p else 0 := by
  ext u
  rw [coeff_homogeneousComponent]
  split_ifs with hu hme
  · rw [coeff_monomial_mul', coeff_monomial_mul']
    split_ifs with hmu
    · rw [coeff_homogeneousComponent]
      have hsum : (u - m).degree + m.degree = u.degree := by
        rw [← map_add, tsub_add_cancel_of_le hmu]
      have hdeg : (u - m).degree = e - m.degree := by omega
      rw [if_pos hdeg]
    · rfl
  · rw [coeff_zero, coeff_monomial_mul']
    split_ifs with hmu
    · exfalso
      have hsum : (u - m).degree + m.degree = u.degree := by
        rw [← map_add, tsub_add_cancel_of_le hmu]
      omega
    · rfl
  · rw [coeff_monomial_mul']
    split_ifs with hmu
    · rw [coeff_homogeneousComponent]
      have hsum : (u - m).degree + m.degree = u.degree := by
        rw [← map_add, tsub_add_cancel_of_le hmu]
      have hne : (u - m).degree ≠ e - m.degree := by omega
      rw [if_neg hne, mul_zero]
    · rfl
  · simp

private lemma homogeneousComponent_mem_span {n : ℕ} {k : Type*} [Field k]
    {S : Set (MvPolynomial (Fin n) k)} (hS : ∀ s ∈ S, ∃ d, s.IsHomogeneous d) :
    ∀ p ∈ Ideal.span S, ∀ e, homogeneousComponent e p ∈ Ideal.span S := by
  intro p hp
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
  · intro s hs e
    obtain ⟨d, hd⟩ := hS s hs
    by_cases hed : e = d
    · rw [hed, homogeneousComponent_eq_self hd]
      exact Ideal.subset_span hs
    · have h0 : homogeneousComponent e s = 0 := by
        ext u
        rw [coeff_homogeneousComponent, coeff_zero]
        split_ifs with hu
        · by_contra hne
          have hdeg : u.degree = d := by
            rw [Finsupp.degree_eq_weight_one]
            exact hd hne
          exact hed (hu.symm.trans hdeg)
        · rfl
      rw [h0]
      exact (Ideal.span S).zero_mem
  · intro e
    rw [map_zero]
    exact (Ideal.span S).zero_mem
  · intro p q _ _ hp hq e
    rw [map_add]
    exact (Ideal.span S).add_mem (hp e) (hq e)
  · intro r p _ hp e
    change homogeneousComponent e (r * p) ∈ Ideal.span S
    rw [as_sum r, Finset.sum_mul, map_sum]
    refine Ideal.sum_mem _ fun m _ => ?_
    rw [homogeneousComponent_monomial_mul]
    split_ifs
    · exact (Ideal.span S).mul_mem_left _ (hp (e - m.degree))
    · exact (Ideal.span S).zero_mem

private lemma homogeneousComponent_mem_of_isMonomialIdeal {n : ℕ} {k : Type*} [Field k]
    {J : Ideal (MvPolynomial (Fin n) k)} (hJ : IsMonomialIdeal J) :
    ∀ p ∈ J, ∀ e, homogeneousComponent e p ∈ J := by
  rcases hJ with ⟨s, rfl⟩
  apply homogeneousComponent_mem_span
  rintro p ⟨u, _, rfl⟩
  refine ⟨u.degree, fun v hv => ?_⟩
  rw [coeff_monomial] at hv
  split_ifs at hv with huv
  · subst huv
    exact (congrArg (fun f : (Fin n →₀ ℕ) →+ ℕ => f u) Finsupp.degree_eq_weight_one).symm
  · exact absurd rfl hv

private lemma homogeneousComponent_mem_purePowersIdeal {n c : ℕ} {k : Type*} [Field k]
    (hc : c ≤ n) (d : Fin c → ℕ) :
    ∀ p ∈ purePowersIdeal (k := k) hc d, ∀ e,
      homogeneousComponent e p ∈ purePowersIdeal (k := k) hc d := by
  rw [purePowersIdeal]
  apply homogeneousComponent_mem_span
  rintro p ⟨i, rfl⟩
  exact ⟨d i, by simpa using (isHomogeneous_X k (Fin.castLE hc i)).pow (d i)⟩

private lemma exists_small_subfield {k : Type*} [Field k] (C : Finset k) :
    ∃ (k₀ : Type) (_ : Field k₀) (ι : k₀ →+* k), ∀ a ∈ C, ∃ a₀ : k₀, ι a₀ = a := by
  let m := C.card
  let gen : Fin m → k := fun i => (C.equivFin.symm i : k)
  let ψ : MvPolynomial (Fin m) ℤ →+* k := MvPolynomial.eval₂Hom (Int.castRingHom k) gen
  have : (RingHom.ker ψ).IsPrime := RingHom.ker_isPrime ψ
  refine ⟨FractionRing (MvPolynomial (Fin m) ℤ ⧸ RingHom.ker ψ), inferInstance,
    IsFractionRing.lift (RingHom.kerLift_injective ψ), ?_⟩
  intro a ha
  let i : Fin m := C.equivFin ⟨a, ha⟩
  refine ⟨algebraMap _ _ (Ideal.Quotient.mk (RingHom.ker ψ) (X i)), ?_⟩
  rw [IsFractionRing.lift_algebraMap, RingHom.kerLift_mk]
  simp [ψ, gen, i]

private lemma isLexIdeal_map {n : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    {L₀ : Ideal (MvPolynomial (Fin n) k₀)} (hL₀ : IsLexIdeal L₀) :
    IsLexIdeal (L₀.map (MvPolynomial.map (algebraMap k₀ k))) := by
  let Φ : MvPolynomial (Fin n) k₀ →+* MvPolynomial (Fin n) k :=
    MvPolynomial.map (algebraMap k₀ k)
  refine ⟨?_, ?_⟩
  · rcases hL₀.1 with ⟨s, hs⟩
    refine ⟨s, ?_⟩
    change L₀.map Φ = Ideal.span ((fun u => monomial u (1 : k)) '' s)
    rw [hs, Ideal.map_span]
    congr 1
    ext p
    simp only [Set.mem_image]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨u, hu, by rw [map_monomial, RingHom.map_one]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨monomial u (1 : k₀), ⟨u, hu, rfl⟩, by rw [map_monomial, RingHom.map_one]⟩
  · intro u v hdeg hlt hvL
    have hvL' : Φ (monomial v (1 : k₀)) ∈ L₀.map Φ := by
      rw [map_monomial, RingHom.map_one]
      exact hvL
    have hvL₀ : monomial v (1 : k₀) ∈ L₀ := mem_of_map_mem (k := k) L₀ (monomial v (1 : k₀)) hvL'
    have huL₀ : monomial u (1 : k₀) ∈ L₀ := hL₀.2 u v hdeg hlt hvL₀
    have huL : Φ (monomial u (1 : k₀)) ∈ L₀.map Φ := Ideal.mem_map_of_mem Φ huL₀
    rwa [map_monomial, RingHom.map_one] at huL

private lemma map_purePowersIdeal {n c : ℕ} {k₀ k : Type*} [Field k₀] [Field k] [Algebra k₀ k]
    (hc : c ≤ n) (d : Fin c → ℕ) :
    (purePowersIdeal (k := k₀) hc d).map (MvPolynomial.map (algebraMap k₀ k)) =
      purePowersIdeal (k := k) hc d := by
  let Φ : MvPolynomial (Fin n) k₀ →+* MvPolynomial (Fin n) k :=
    MvPolynomial.map (algebraMap k₀ k)
  rw [purePowersIdeal, purePowersIdeal, Ideal.map_span]
  congr 1
  ext p
  simp only [Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, rfl⟩
    exact ⟨i, by rw [map_pow, map_X]⟩
  · rintro ⟨i, rfl⟩
    exact ⟨X (Fin.castLE hc i) ^ d i, ⟨i, rfl⟩, by rw [map_pow, map_X]⟩

private lemma exists_lifted_ideal_and_seq {n c : ℕ} {k₀ : Type} [Field k₀] {k : Type*} [Field k]
    [Algebra k₀ k] (d : Fin c → ℕ) (I : Ideal (MvPolynomial (Fin n) k))
    (S_hom : Finset (MvPolynomial (Fin n) k))
    (hS_hom_span : Ideal.span (S_hom : Set (MvPolynomial (Fin n) k)) = I)
    (hS_hom_deg : ∀ q ∈ S_hom, ∃ e, q.IsHomogeneous e)
    (f : Fin c → MvPolynomial (Fin n) k) (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hf_mem_S : ∀ i, f i ∈ S_hom)
    (hC_range : ∀ q ∈ S_hom, ∀ u ∈ q.support, ∃ a₀ : k₀, algebraMap k₀ k a₀ = q.coeff u) :
    ∃ (I₀ : Ideal (MvPolynomial (Fin n) k₀)) (f₀ : Fin c → MvPolynomial (Fin n) k₀),
      (∀ p ∈ I₀, ∀ e, homogeneousComponent e p ∈ I₀) ∧
      I₀.map (MvPolynomial.map (algebraMap k₀ k)) = I ∧
      (∀ i, MvPolynomial.map (algebraMap k₀ k) (f₀ i) = f i) ∧
      (∀ i, (f₀ i).IsHomogeneous (d i)) ∧
      (∀ i, f₀ i ∈ I₀) := by
  let Φ : MvPolynomial (Fin n) k₀ →+* MvPolynomial (Fin n) k :=
    MvPolynomial.map (algebraMap k₀ k)
  have hlift : ∀ q ∈ S_hom, ∃ q₀ : MvPolynomial (Fin n) k₀, Φ q₀ = q := by
    intro q hq
    choose a₀ ha₀ using hC_range q hq
    refine ⟨∑ u ∈ q.support.attach, monomial u.1 (a₀ u.1 u.2), ?_⟩
    rw [map_sum]
    conv_rhs => rw [as_sum q, ← Finset.sum_attach q.support]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [map_monomial, ha₀ u.1 u.2]
  choose liftQ hliftQ using hlift
  let S₀ : Set (MvPolynomial (Fin n) k₀) :=
    {q₀ | ∃ (q : MvPolynomial (Fin n) k) (hq : q ∈ S_hom), q₀ = liftQ q hq}
  refine ⟨Ideal.span S₀, fun i => liftQ (f i) (hf_mem_S i), ?_, ?_, ?_, ?_, ?_⟩
  · apply homogeneousComponent_mem_span
    rintro q₀ ⟨q, hq, rfl⟩
    obtain ⟨e, he⟩ := hS_hom_deg q hq
    exact ⟨e, isHomogeneous_of_map (by rwa [hliftQ q hq])⟩
  · rw [Ideal.map_span, ← hS_hom_span]
    congr 1
    ext q
    simp only [Set.mem_image, S₀, Set.mem_ofPred_eq, Finset.mem_coe]
    constructor
    · rintro ⟨_, ⟨q', hq', rfl⟩, rfl⟩
      rwa [hliftQ q' hq']
    · intro hq
      exact ⟨liftQ q hq, ⟨q, hq, rfl⟩, hliftQ q hq⟩
  · intro i
    exact hliftQ (f i) (hf_mem_S i)
  · intro i
    exact isHomogeneous_of_map (by rw [hliftQ (f i) (hf_mem_S i)]; exact hfd i)
  · intro i
    exact Ideal.subset_span ⟨f i, hf_mem_S i, rfl⟩

private lemma egh_descend {n c : ℕ} {k₀ : Type} [Field k₀] {k : Type*} [Field k] [Algebra k₀ k]
    (hc : c ≤ n) (d : Fin c → ℕ)
    (I : Ideal (MvPolynomial (Fin n) k))
    (S_hom : Finset (MvPolynomial (Fin n) k))
    (hS_hom_span : Ideal.span (S_hom : Set (MvPolynomial (Fin n) k)) = I)
    (hS_hom_deg : ∀ q ∈ S_hom, ∃ e, q.IsHomogeneous e)
    (f : Fin c → MvPolynomial (Fin n) k) (hfd : ∀ i, (f i).IsHomogeneous (d i))
    (hf_mem_S : ∀ i, f i ∈ S_hom)
    (hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn f))
    (hC_range : ∀ q ∈ S_hom, ∀ u ∈ q.support, ∃ a₀ : k₀, algebraMap k₀ k a₀ = q.coeff u)
    (hbase : ∀ (I₀ : Ideal (MvPolynomial (Fin n) k₀)),
      (∀ p ∈ I₀, ∀ e, homogeneousComponent e p ∈ I₀) →
      ∀ (f₀ : Fin c → MvPolynomial (Fin n) k₀), (∀ i, (f₀ i).IsHomogeneous (d i)) →
      (∀ i, f₀ i ∈ I₀) →
      RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k₀) (List.ofFn f₀) →
      ∃ L₀ : Ideal (MvPolynomial (Fin n) k₀), IsLexIdeal L₀ ∧
        ∀ e, hilbertFunction I₀ e = hilbertFunction (L₀ + purePowersIdeal hc d) e) :
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e := by
  let Φ : MvPolynomial (Fin n) k₀ →+* MvPolynomial (Fin n) k :=
    MvPolynomial.map (algebraMap k₀ k)
  obtain ⟨I₀, f₀, hI₀_hom, hI₀_map, hf₀_map, hf₀d, hf₀I⟩ :=
    exists_lifted_ideal_and_seq (k₀ := k₀) d I S_hom hS_hom_span hS_hom_deg f hfd hf_mem_S hC_range
  have hf₀_reg : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k₀) (List.ofFn f₀) := by
    apply isRegular_of_map (k := k)
    have hlist : (List.ofFn f₀).map Φ = List.ofFn f := by
      rw [List.map_ofFn]
      congr 1
      funext i
      exact hf₀_map i
    rwa [hlist]
  obtain ⟨L₀, hL₀_lex, hL₀_hilb⟩ := hbase I₀ hI₀_hom f₀ hf₀d hf₀I hf₀_reg
  have hsum_map : (L₀ + purePowersIdeal hc d).map Φ = L₀.map Φ + purePowersIdeal hc d := by
    rw [Submodule.add_eq_sup, Submodule.add_eq_sup, Ideal.map_sup, map_purePowersIdeal]
  have hsum_hom : ∀ p ∈ L₀ + purePowersIdeal (k := k₀) hc d, ∀ e,
      homogeneousComponent e p ∈ L₀ + purePowersIdeal (k := k₀) hc d := by
    intro p hp e
    rw [Submodule.add_eq_sup] at hp ⊢
    rcases Submodule.mem_sup.mp hp with ⟨p₁, hp₁, p₂, hp₂, rfl⟩
    rw [map_add]
    exact Submodule.add_mem_sup
      (homogeneousComponent_mem_of_isMonomialIdeal hL₀_lex.1 p₁ hp₁ e)
      (homogeneousComponent_mem_purePowersIdeal hc d p₂ hp₂ e)
  refine ⟨L₀.map (MvPolynomial.map (algebraMap k₀ k)), isLexIdeal_map hL₀_lex, fun e => ?_⟩
  have h1 : hilbertFunction I e = hilbertFunction (I₀.map (MvPolynomial.map (algebraMap k₀ k))) e :=
    congrArg (fun J => hilbertFunction J e) hI₀_map.symm
  have h2 : hilbertFunction (I₀.map (MvPolynomial.map (algebraMap k₀ k))) e = hilbertFunction I₀ e :=
    (hilbertFunction_map_eq I₀ hI₀_hom e).symm
  have h3 : hilbertFunction I₀ e = hilbertFunction (L₀ + purePowersIdeal hc d) e := hL₀_hilb e
  have h4 : hilbertFunction (L₀ + purePowersIdeal hc d) e =
      hilbertFunction ((L₀ + purePowersIdeal hc d).map (MvPolynomial.map (algebraMap k₀ k))) e :=
    hilbertFunction_map_eq (L₀ + purePowersIdeal hc d) hsum_hom e
  have h5 : hilbertFunction ((L₀ + purePowersIdeal hc d).map (MvPolynomial.map (algebraMap k₀ k))) e =
      hilbertFunction (L₀.map (MvPolynomial.map (algebraMap k₀ k)) + purePowersIdeal hc d) e :=
    congrArg (fun J => hilbertFunction J e) hsum_map
  exact h1.trans (h2.trans (h3.trans (h4.trans h5)))

/-- The Eisenbud–Green–Harris conjecture for `n ≤ 2` variables. -/
def H1 : Prop :=
  ∀ {n : ℕ} (_hn : n ≤ 2) {k : Type} [Field k] {c : ℕ} (hc : c ≤ n)
    (d : Fin c → ℕ) (_hd : Monotone d) (I : Ideal (MvPolynomial (Fin n) k))
    (_hI : ∀ p ∈ I, ∀ e, homogeneousComponent e p ∈ I)
    (f : Fin c → MvPolynomial (Fin n) k) (_hfd : ∀ i, (f i).IsHomogeneous (d i))
    (_hfI : ∀ i, f i ∈ I)
    (_hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn f)),
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

/-- The remaining `3 ≤ n` regime of the Eisenbud–Green–Harris conjecture. -/
def H2 : Prop :=
  ∀ {n : ℕ} (_hn : 3 ≤ n) {k : Type} [Field k] {c : ℕ} (hc : c ≤ n)
    (d : Fin c → ℕ) (_hd : Monotone d) (I : Ideal (MvPolynomial (Fin n) k))
    (_hI : ∀ p ∈ I, ∀ e, homogeneousComponent e p ∈ I)
    (f : Fin c → MvPolynomial (Fin n) k) (_hfd : ∀ i, (f i).IsHomogeneous (d i))
    (_hfI : ∀ i, f i ∈ I)
    (_hf : RingTheory.Sequence.IsRegular (MvPolynomial (Fin n) k) (List.ofFn f)),
    ∃ L : Ideal (MvPolynomial (Fin n) k), IsLexIdeal L ∧
      ∀ e, hilbertFunction I e = hilbertFunction (L + purePowersIdeal hc d) e

theorem main :
    H1 → H2 → type_of% @EisenbudGreenHarris.eisenbud_green_harris := by
  intro h1 h2 n k _ c hc d hd I hI f hfd hfI hf
  obtain ⟨S, hS⟩ := IsNoetherian.noetherian I
  let S_hom : Finset (MvPolynomial (Fin n) k) :=
    (S.biUnion fun p => (Finset.range (p.totalDegree + 1)).image fun e =>
      homogeneousComponent e p) ∪ (Finset.univ.image f)
  have hS_hom_sub : (S_hom : Set (MvPolynomial (Fin n) k)) ⊆ (I : Set _) := by
    intro q hq
    simp only [S_hom, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
      Finset.mem_image, Finset.mem_range, Finset.mem_univ, true_and] at hq
    rcases hq with ⟨p, hpS, e, _, rfl⟩ | ⟨i, rfl⟩
    · exact MvPolynomial.homogeneousComponent_mem_of_mem hI (hS ▸ Ideal.subset_span hpS) e
    · exact hfI i
  have hS_hom_span : Ideal.span (S_hom : Set (MvPolynomial (Fin n) k)) = I := by
    apply le_antisymm
    · exact Ideal.span_le.mpr hS_hom_sub
    · rw [← hS, Ideal.span_le]
      intro p hpS
      rw [← sum_homogeneousComponent p]
      refine Ideal.sum_mem _ fun e he => Ideal.subset_span ?_
      simp only [S_hom, Finset.coe_union, Set.mem_union, Finset.mem_coe, Finset.mem_biUnion,
        Finset.mem_image]
      exact Or.inl ⟨p, hpS, e, he, rfl⟩
  have hS_hom_deg : ∀ q ∈ S_hom, ∃ e, q.IsHomogeneous e := by
    intro q hq
    simp only [S_hom, Finset.mem_union, Finset.mem_biUnion, Finset.mem_image, Finset.mem_univ,
      true_and] at hq
    rcases hq with ⟨p, _, e, _, rfl⟩ | ⟨i, rfl⟩
    · exact ⟨e, homogeneousComponent_isHomogeneous e p⟩
    · exact ⟨d i, hfd i⟩
  have hf_mem_S : ∀ i : Fin c, f i ∈ S_hom := fun i =>
    Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
  let C : Finset k := S_hom.biUnion fun q => q.support.image q.coeff
  obtain ⟨k₀, _, ι, hC⟩ := exists_small_subfield C
  let : Algebra k₀ k := ι.toAlgebra
  refine egh_descend (k₀ := k₀) hc d I S_hom hS_hom_span hS_hom_deg f hfd hf_mem_S hf ?_ ?_
  · intro q hq u hu
    exact hC (q.coeff u) (Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_image.mpr ⟨u, hu, rfl⟩⟩)
  · intro I₀ hI₀ f₀ hf₀d hf₀I hf₀_reg
    by_cases hn2 : n ≤ 2
    · exact h1 hn2 hc d hd I₀ hI₀ f₀ hf₀d hf₀I hf₀_reg
    · exact h2 (by omega) hc d hd I₀ hI₀ f₀ hf₀d hf₀I hf₀_reg

end OMA.R_EisenbudGreenHarris_eisenbud_green_harris_R1
