import OMAReductions.R_Erdos241_erdos_241_R3
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree

/-
The finite-field argument is adapted from the merged lower-bound proof
by @ppleskov (PR #11867, proofs/Erdos241.erdos_241.variants.lower_bound.lean).
It uses Bose and Chowla, Theorems in the Additive Theory of Numbers,
Commentarii Mathematici Helvetici 37 (1962), 141–147.
-/

open Polynomial
open scoped IntermediateField

namespace OMA.BoseChowla

private theorem adjoin_eq_top_of_generator {F K : Type*} [Field F] [Field K] [Algebra F K]
    (g : Kˣ) (hg : ∀ x : Kˣ, x ∈ Subgroup.zpowers g) : F⟮(g : K)⟯ = ⊤ := by
  rw [eq_top_iff]
  intro x _
  by_cases hx : x = 0
  · rw [hx]
    exact F⟮(g : K)⟯.zero_mem
  obtain ⟨n, hn⟩ := Set.mem_range.mp (hg (Units.mk0 x hx))
  rw [show x = (g : K) ^ n by norm_cast; rw [hn, Units.val_mk0]]
  exact zpow_mem (IntermediateField.mem_adjoin_simple_self F (E := K) (g : K)) n

private theorem exists_short_pow {G : Type*} [Group G] [Finite G] (g : G)
    (hg : ∀ x : G, x ∈ Subgroup.zpowers g) (u : G) :
    ∃ n : ℕ, n < Nat.card G ∧ g ^ n = u := by
  obtain ⟨n, hn⟩ := (mem_powers_iff_mem_zpowers.mpr (hg u))
  have horder := orderOf_eq_card_of_forall_mem_zpowers hg
  refine ⟨n % orderOf g, ?_, ?_⟩
  · rw [← horder]
    exact Nat.mod_lt _ (orderOf_pos g)
  · exact (pow_mod_orderOf g n).trans hn

private noncomputable def productPolynomial {F : Type*} [Field F] (offset : ℕ → F) (m : Multiset ℕ) : F[X] :=
  (m.map (fun n => X - C (offset n))).prod

private theorem productPolynomial_monic {F : Type*} [Field F]
    (offset : ℕ → F) (m : Multiset ℕ) :
    IsMonicOfDegree (productPolynomial offset m) m.card := by
  let t := m.map offset
  have hprod : productPolynomial offset m = (t.map fun a => X - C a).prod := by
    simp [productPolynomial, t, Multiset.map_map]
  rw [hprod, isMonicOfDegree_iff']
  constructor
  · rw [natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map]
  · exact monic_multiset_prod_of_monic _ _ (by simp [monic_X_sub_C])

private theorem aeval_product_eq_pow {F K : Type*} [Field F] [Field K] [Algebra F K]
    {g : Kˣ} {offset : ℕ → F} (m : Multiset ℕ)
    (h : ∀ n ∈ m, (g : K) ^ n = (g : K) * ((g : K) - algebraMap F K (offset n))) :
    (g : K) ^ m.sum = (g : K) ^ m.card * aeval (g : K) (productPolynomial offset m) := by
  induction m using Multiset.induction_on with
  | empty => simp [productPolynomial]
  | cons n m ih =>
    have hn := h n (by simp)
    have hm := ih (fun i hi => h i (by simp [hi]))
    rw [Multiset.sum_cons, Multiset.card_cons, pow_add, pow_succ, hn, hm]
    simp only [productPolynomial, Multiset.map_cons, Multiset.prod_cons, map_mul, map_sub,
      aeval_X, aeval_C]
    ac_rfl

private theorem not_in_base {F K : Type*} [Field F] [Field K] [Algebra F K]
    (θ : K) (hθ : (minpoly F θ).natDegree = 3) :
    ∀ x : F, θ - algebraMap F K x ≠ 0 := by
  intro x h
  have hd : minpoly F θ ∣ (X - C x : F[X]) := minpoly.dvd F θ (by simpa using h)
  have hz := natDegree_le_of_dvd hd (X_sub_C_ne_zero x)
  rw [hθ, natDegree_X_sub_C] at hz
  omega

private theorem exists_small_B3 (p : ℕ) (hp : p.Prime) :
    p ≤ Erdos241.f (p ^ 3 - 1) 3 := by
  classical
  let : Fact p.Prime := ⟨hp⟩
  let F := ZMod p
  let K := GaloisField p 3
  let : Field F := inferInstanceAs (Field (ZMod p))
  let : Field K := inferInstanceAs (Field (GaloisField p 3))
  let : Algebra F K := inferInstanceAs (Algebra (ZMod p) (GaloisField p 3))
  let : Finite K := inferInstanceAs (Finite (GaloisField p 3))
  let : FiniteDimensional F K := inferInstanceAs (FiniteDimensional (ZMod p) (GaloisField p 3))
  let : Fintype F := ZMod.fintype p
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hθ : (minpoly F (g : K)).natDegree = 3 := by
    rw [(Field.primitive_element_iff_minpoly_natDegree_eq F (g : K)).mp
      (adjoin_eq_top_of_generator (F := F) g hg)]
    exact GaloisField.finrank p (by decide : (3 : ℕ) ≠ 0)
  have hgu : Nat.card Kˣ = p ^ 3 - 1 := by
    rw [Nat.card_units]
    rw [show Nat.card K = p ^ 3 from GaloisField.card p 3 (by decide : (3 : ℕ) ≠ 0)]
  have hexp (x : F) : ∃ n : ℕ, n < p ^ 3 - 1 ∧
      (g : K) ^ n = (g : K) - algebraMap F K x := by
    obtain ⟨n, hn, hpow⟩ := exists_short_pow g hg
      (Units.mk0 ((g : K) - algebraMap F K x) (not_in_base (g : K) hθ x))
    exact ⟨n, hgu ▸ hn, by simpa using congrArg Units.val hpow⟩
  choose ex hexlt hexpow using hexp
  let exponent (x : F) := ex x + 1
  have hexponent (x : F) :
      (g : K) ^ exponent x = (g : K) * ((g : K) - algebraMap F K x) := by
    change (g : K) ^ (ex x + 1) = _
    rw [pow_succ', hexpow]
  have hinj : Function.Injective exponent := by
    intro x y hxy
    have hpow := (hexponent x).symm.trans ((congrArg (fun n : ℕ => (g : K) ^ n) hxy).trans (hexponent y))
    have hsub := mul_left_cancel₀ g.ne_zero hpow
    exact (algebraMap F K).injective (sub_right_inj.mp hsub)
  let A := Finset.univ.image exponent
  have hA : A ⊆ Finset.Icc 1 (p ^ 3 - 1) := by
    intro n hn
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨by simp [exponent], Nat.succ_le_of_lt (hexlt x)⟩
  have hcard : A.card = p := by
    rw [show A = Finset.univ.image exponent from rfl, Finset.card_image_of_injective _ hinj,
      Finset.card_univ]
    exact ZMod.card p
  let offset : ℕ → F := Function.invFun exponent
  have hoff (n : ℕ) (hn : n ∈ A) : exponent (offset n) = n := by
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hn
    exact congrArg exponent (Function.leftInverse_invFun hinj x)
  refine hcard.ge.trans ?_
  apply Finset.le_sup (f := Finset.card)
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_powerset.mpr hA, ?_⟩
  intro m₁ m₂ hc₁ hc₂ hm₁ hm₂ hsum
  have heval (m : Multiset ℕ) (hm : ∀ n ∈ m, n ∈ A) :
      (g : K) ^ m.sum = (g : K) ^ m.card * aeval (g : K) (productPolynomial offset m) := by
    apply aeval_product_eq_pow m
    intro n hn
    rw [← hexponent, hoff n (hm n hn)]
  have h₁ := heval m₁ hm₁
  have h₂ := heval m₂ hm₂
  rw [hc₁, hsum] at h₁
  rw [hc₂] at h₂
  have hvalues := mul_left_cancel₀ (pow_ne_zero 3 g.ne_zero) (h₁.symm.trans h₂)
  have hdiff : minpoly F (g : K) ∣ (productPolynomial offset m₁ - productPolynomial offset m₂) := by
    apply minpoly.dvd F (g : K)
    rw [map_sub, hvalues, sub_self]
  have hless : (productPolynomial offset m₁ - productPolynomial offset m₂).natDegree < 3 :=
    IsMonicOfDegree.natDegree_sub_lt (by decide)
      (hc₁ ▸ productPolynomial_monic offset m₁) (hc₂ ▸ productPolynomial_monic offset m₂)
  have heq : productPolynomial offset m₁ = productPolynomial offset m₂ := by
    apply sub_eq_zero.mp
    by_contra hne
    have hbound := natDegree_le_of_dvd hdiff hne
    omega
  have roots_prod (m : Multiset ℕ) : (productPolynomial offset m).roots = m.map offset := by
    have hshape : productPolynomial offset m = ((m.map offset).map fun a => X - C a).prod := by
      simp [productPolynomial, Multiset.map_map]
    rw [hshape, roots_multiset_prod_X_sub_C]
  have hroots : m₁.map offset = m₂.map offset := by
    rw [← roots_prod m₁, ← roots_prod m₂, heq]
  have hrecover (m : Multiset ℕ) (hm : ∀ n ∈ m, n ∈ A) : (m.map offset).map exponent = m := by
    rw [Multiset.map_map]
    calc
      _ = m.map id := Multiset.map_congr rfl (fun n hn => hoff n (hm n hn))
      _ = m := Multiset.map_id m
  rw [← hrecover m₁ hm₁, ← hrecover m₂ hm₂, hroots]

end OMA.BoseChowla

theorem OMA.solution : OMA.R_Erdos241_erdos_241_R3.H1 := by
  intro p hp
  exact (OMA.BoseChowla.exists_small_B3 p hp).trans
    (OMA.R_Erdos241_erdos_241_R3.monotone_f (Nat.sub_le _ _))
