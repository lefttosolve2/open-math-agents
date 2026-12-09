import OMAStatements.S_mo_120859
import Mathlib

namespace MO120859Proof

open OMA.S_mo_120859 Filter Topology
open scoped Matrix

private lemma circle_mul_star (t : Circle) : (t : ℂ) * star (t : ℂ) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]
  norm_num

private lemma continuous_su_inv {n : ℕ} : Continuous (fun u : SU n => u⁻¹) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  change Continuous (fun u : SU n => star (u.1 j i))
  have hval : Continuous (fun u : SU n => (u.1 : Fin n → Fin n → ℂ)) := continuous_subtype_val
  exact ((continuous_apply i).comp ((continuous_apply j).comp hval)).star

/-! ### Section 0: Explicit top-left `2 × 2` block matrices in `SU(n)` (`n ≥ 2`) -/

private def block2 (n : ℕ) (a b c d : ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j =>
    if i.1 = 0 ∧ j.1 = 0 then a
    else if i.1 = 0 ∧ j.1 = 1 then b
    else if i.1 = 1 ∧ j.1 = 0 then c
    else if i.1 = 1 ∧ j.1 = 1 then d
    else if i = j then 1
    else 0

private lemma block2_one (n : ℕ) : block2 n 1 0 0 1 = 1 := by
  ext i j
  simp only [block2, Matrix.of_apply, Matrix.one_apply]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
    by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1 <;>
    by_cases hij : i = j <;>
    simp_all [Fin.ext_iff]

private lemma block2_conjTranspose (n : ℕ) (a b c d : ℂ) :
    (block2 n a b c d)ᴴ = block2 n (star a) (star c) (star b) (star d) := by
  ext i j
  simp only [Matrix.conjTranspose_apply, block2, Matrix.of_apply]
  by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;>
    by_cases hi1 : i.1 = 1 <;> by_cases hj1 : j.1 = 1 <;>
    by_cases hij : i = j <;>
    simp_all [Fin.ext_iff, eq_comm]

private lemma block2_mul {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ c₁ d₁ a₂ b₂ c₂ d₂ : ℂ) :
    block2 n a₁ b₁ c₁ d₁ * block2 n a₂ b₂ c₂ d₂ =
      block2 n (a₁ * a₂ + b₁ * c₂) (a₁ * b₂ + b₁ * d₂)
        (c₁ * a₂ + d₁ * c₂) (c₁ * b₂ + d₁ * d₂) := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  ext i j
  simp only [Matrix.mul_apply, block2, Matrix.of_apply]
  by_cases hi2 : 2 ≤ i.1
  · have hi0 : i.1 ≠ 0 := by omega
    have hi1 : i.1 ≠ 1 := by omega
    rw [Finset.sum_eq_single i]
    · simp [hi0, hi1]
    · intro k _ hki
      have hne : i ≠ k := hki.symm
      simp [hi0, hi1, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · have hsum : ∀ g : Fin n → ℂ, (∀ k : Fin n, 2 ≤ k.1 → g k = 0) →
        ∑ k : Fin n, g k = g f0 + g f1 := by
      intro g hg
      have hsub : ({f0, f1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.sum_subset hsub]
      · rw [Finset.sum_pair hf01]
      · intro k _ hk
        apply hg k
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        have h0 : k.1 ≠ 0 := fun h => hk.1 (Fin.ext h)
        have h1 : k.1 ≠ 1 := fun h => hk.2 (Fin.ext h)
        omega
    rw [hsum]
    · have hi01 : i.1 = 0 ∨ i.1 = 1 := by omega
      by_cases hj2 : 2 ≤ j.1
      · have hj0 : j.1 ≠ 0 := by omega
        have hj1 : j.1 ≠ 1 := by omega
        have hf0j : f0 ≠ j := fun h => hj0 (congrArg Fin.val h).symm
        have hf1j : f1 ≠ j := fun h => hj1 (congrArg Fin.val h).symm
        have hij : i ≠ j := fun h => by omega
        rcases hi01 with hi | hi <;> simp [f0, f1, hi, hj0, hj1, hf0j, hf1j, hij]
      · have hj01 : j.1 = 0 ∨ j.1 = 1 := by omega
        rcases hi01 with hi | hi <;> rcases hj01 with hj | hj <;>
          simp [f0, f1, hi, hj]
    · intro k hk
      have h0 : k.1 ≠ 0 := by omega
      have h1 : k.1 ≠ 1 := by omega
      have hik : i ≠ k := fun h => by omega
      rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with hi | hi <;>
        simp [hi, h0, h1, hik]

private lemma block2_det {n : ℕ} (hn : 2 ≤ n) (a b c d : ℂ) :
    (block2 n a b c d).det = a * d - b * c := by
  let f0 : Fin n := ⟨0, by omega⟩
  let f1 : Fin n := ⟨1, by omega⟩
  let sw : Equiv.Perm (Fin n) := Equiv.swap f0 f1
  have hf01 : f0 ≠ f1 := by simp [f0, f1, Fin.ext_iff]
  have hsw_ne : (1 : Equiv.Perm (Fin n)) ≠ sw := by
    intro h
    have : f0 = sw f0 := by rw [← h]; rfl
    simp [sw, hf01] at this
  rw [Matrix.det_apply]
  have hsub : ({(1 : Equiv.Perm (Fin n)), sw} : Finset (Equiv.Perm (Fin n))) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub]
  · rw [Finset.sum_pair hsw_ne]
    have hprod1 : ∏ i : Fin n, block2 n a b c d ((1 : Equiv.Perm (Fin n)) i) i = a * d := by
      have hpair : ({f0, f1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hpair]
      · rw [Finset.prod_pair hf01]
        simp [block2, f0, f1]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
        have h1 : i.1 ≠ 1 := fun h => hi.2 (Fin.ext h)
        simp [block2, h0, h1]
    have hprod2 : ∏ i : Fin n, block2 n a b c d (sw i) i = c * b := by
      have hpair : ({f0, f1} : Finset (Fin n)) ⊆ Finset.univ := Finset.subset_univ _
      rw [← Finset.prod_subset hpair]
      · rw [Finset.prod_pair hf01]
        simp [block2, sw, f0, f1]
      · intro i _ hi
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
        have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h)
        have h1 : i.1 ≠ 1 := fun h => hi.2 (Fin.ext h)
        have hswi : sw i = i := Equiv.swap_apply_of_ne_of_ne hi.1 hi.2
        simp [block2, hswi, h0, h1]
    rw [hprod1, hprod2, Equiv.Perm.sign_one, Equiv.Perm.sign_swap hf01]
    simp only [Units.smul_def, Units.val_one, Units.val_neg, zsmul_eq_mul, Int.cast_one,
      Int.cast_neg]
    ring
  · intro σ _ hσ
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hσ
    suffices hzero : ∏ i : Fin n, block2 n a b c d (σ i) i = 0 by
      rw [hzero, smul_zero]
    by_cases hfix : ∀ i : Fin n, 2 ≤ i.1 → σ i = i
    · exfalso
      have h0 : (σ f0).1 < 2 := by
        by_contra hge
        have h2 : 2 ≤ (σ f0).1 := by omega
        have := hfix (σ f0) h2
        have hinv : (σ f0).1 = 0 := congrArg Fin.val (σ.injective this)
        omega
      have h1 : (σ f1).1 < 2 := by
        by_contra hge
        have h2 : 2 ≤ (σ f1).1 := by omega
        have := hfix (σ f1) h2
        have hinv : (σ f1).1 = 1 := congrArg Fin.val (σ.injective this)
        omega
      have h0_cases : σ f0 = f0 ∨ σ f0 = f1 := by
        rcases (show (σ f0).1 = 0 ∨ (σ f0).1 = 1 by omega) with h | h
        · left; exact Fin.ext h
        · right; exact Fin.ext h
      rcases h0_cases with hs0 | hs0
      · have hs1 : σ f1 = f1 := by
          rcases (show (σ f1).1 = 0 ∨ (σ f1).1 = 1 by omega) with h | h
          · exact absurd (σ.injective (hs0.trans (Fin.ext h).symm)) hf01
          · exact Fin.ext h
        apply hσ.1
        apply Equiv.ext
        intro i
        by_cases hi : 2 ≤ i.1
        · exact hfix i hi
        · rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
          · have : i = f0 := Fin.ext h; subst this; exact hs0
          · have : i = f1 := Fin.ext h; subst this; exact hs1
      · have hs1 : σ f1 = f0 := by
          rcases (show (σ f1).1 = 0 ∨ (σ f1).1 = 1 by omega) with h | h
          · exact Fin.ext h
          · exact absurd (σ.injective (hs0.trans (Fin.ext h).symm)) hf01
        apply hσ.2
        apply Equiv.ext
        intro i
        by_cases hi : 2 ≤ i.1
        · have hf0i : i ≠ f0 := fun h => by have := congrArg Fin.val h; simp [f0] at this; omega
          have hf1i : i ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f1] at this; omega
          rw [hfix i hi, Equiv.swap_apply_of_ne_of_ne hf0i hf1i]
        · rcases (show i.1 = 0 ∨ i.1 = 1 by omega) with h | h
          · have : i = f0 := Fin.ext h; subst this; simp [sw, hs0]
          · have : i = f1 := Fin.ext h; subst this; simp [sw, hs1]
    · push Not at hfix
      obtain ⟨i, hi, hne⟩ := hfix
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      have h0 : i.1 ≠ 0 := by omega
      have h1 : i.1 ≠ 1 := by omega
      simp [block2, h0, h1, hne]

private def su2Mat {n : ℕ} (hn : 2 ≤ n) (a b : ℂ) (h : a * star a + b * star b = 1) : SU n :=
  ⟨block2 n a (-star b) b (star a), by
    rw [Matrix.mem_specialUnitaryGroup_iff]
    constructor
    · rw [Matrix.mem_unitaryGroup_iff']
      rw [Matrix.star_eq_conjTranspose, block2_conjTranspose, block2_mul hn]
      have h1 : star a * a + star b * b = 1 := by
        simpa [mul_comm] using h
      have h2 : star a * -star b + star b * star a = 0 := by ring
      have h3 : star (-star b) * a + star (star a) * b = 0 := by simp; ring
      have h4 : star (-star b) * -star b + star (star a) * star a = 1 := by
        simp only [star_neg, star_star, neg_mul_neg]
        simpa [add_comm, mul_comm] using h
      rw [h1, h2, h3, h4, block2_one]
    · rw [block2_det hn]
      have : a * star a - -star b * b = a * star a + b * star b := by ring
      rw [this, h]⟩

private lemma su2Mat_mul {n : ℕ} (hn : 2 ≤ n) (a₁ b₁ a₂ b₂ : ℂ)
    (h₁ : a₁ * star a₁ + b₁ * star b₁ = 1) (h₂ : a₂ * star a₂ + b₂ * star b₂ = 1) :
    (su2Mat hn a₁ b₁ h₁ * su2Mat hn a₂ b₂ h₂).1 =
      block2 n (a₁ * a₂ - star b₁ * b₂) (-a₁ * star b₂ - star b₁ * star a₂)
        (b₁ * a₂ + star a₁ * b₂) (-b₁ * star b₂ + star a₁ * star a₂) := by
  change (su2Mat hn a₁ b₁ h₁).1 * (su2Mat hn a₂ b₂ h₂).1 = _
  simp only [su2Mat]
  rw [block2_mul hn]
  congr 1 <;> ring

private lemma continuous_su2Mat {X : Type*} [TopologicalSpace X] {n : ℕ} (hn : 2 ≤ n)
    {a b : X → ℂ} (ha : Continuous a) (hb : Continuous b)
    (h : ∀ x, a x * star (a x) + b x * star (b x) = 1) :
    Continuous (fun x => su2Mat hn (a x) (b x) (h x)) := by
  apply Continuous.subtype_mk
  apply continuous_matrix
  intro i j
  simp only [block2, Matrix.of_apply]
  split_ifs
  · exact ha
  · exact hb.star.neg
  · exact hb
  · exact ha.star
  · exact continuous_const
  · exact continuous_const

private noncomputable def uMat {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) : SU n :=
  su2Mat hn (Complex.exp ((θ : ℂ) * Complex.I)) 0 (by
    have hstar : star (Complex.exp ((θ : ℂ) * Complex.I)) =
        Complex.exp (-(θ : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]
      simp
    rw [hstar, zero_mul, add_zero, ← Complex.exp_add]
    simp)

private lemma uMat_val {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    (uMat hn θ).1 =
      block2 n (Complex.exp ((θ : ℂ) * Complex.I)) 0 0 (Complex.exp (-(θ : ℂ) * Complex.I)) := by
  have hstar : star (Complex.exp ((θ : ℂ) * Complex.I)) =
      Complex.exp (-(θ : ℂ) * Complex.I) := by
    rw [Complex.star_def, ← Complex.exp_conj]
    simp
  simp [uMat, su2Mat, hstar]

private lemma uMat_zero {n : ℕ} (hn : 2 ≤ n) : uMat hn 0 = 1 := by
  apply Subtype.ext
  rw [uMat_val]
  simpa using block2_one n

private lemma uMat_add {n : ℕ} (hn : 2 ≤ n) (θ₁ θ₂ : ℝ) :
    uMat hn (θ₁ + θ₂) = uMat hn θ₁ * uMat hn θ₂ := by
  apply Subtype.ext
  change (uMat hn (θ₁ + θ₂)).1 = (uMat hn θ₁).1 * (uMat hn θ₂).1
  rw [uMat_val, uMat_val, uMat_val, block2_mul hn]
  simp only [mul_zero, zero_mul, add_zero, zero_add, ← Complex.exp_add]
  congr 1 <;> push_cast <;> ring_nf

private lemma uMat_neg {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    uMat hn (-θ) = (uMat hn θ)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← uMat_add, neg_add_cancel, uMat_zero]

private lemma uMat_pi_sq {n : ℕ} (hn : 2 ≤ n) :
    uMat hn Real.pi * uMat hn Real.pi = 1 := by
  rw [← uMat_add]
  apply Subtype.ext
  rw [uMat_val]
  have h1 : Complex.exp (((Real.pi + Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have : ((Real.pi + Real.pi : ℝ) : ℂ) * Complex.I = 2 * Real.pi * Complex.I := by
      push_cast; ring
    rw [this, Complex.exp_two_pi_mul_I]
  have h2 : Complex.exp (-((Real.pi + Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    have : -((Real.pi + Real.pi : ℝ) : ℂ) * Complex.I = -(2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [this, Complex.exp_neg, Complex.exp_two_pi_mul_I, inv_one]
  rw [h1, h2, block2_one]; rfl

private lemma uMat_pi_val {n : ℕ} (hn : 2 ≤ n) :
    (uMat hn Real.pi).1 = block2 n (-1) 0 0 (-1) := by
  rw [uMat_val]
  rw [Complex.exp_pi_mul_I]
  have h : Complex.exp (-(Real.pi : ℂ) * Complex.I) = -1 := by
    rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  rw [h]

private lemma continuous_uMat {n : ℕ} (hn : 2 ≤ n) : Continuous (uMat hn) :=
  continuous_su2Mat hn
    (Complex.continuous_exp.comp (Complex.continuous_ofReal.mul continuous_const))
    continuous_const _

private noncomputable def uMap {n : ℕ} (hn : 2 ≤ n) : C(ℝ, SU n) :=
  ⟨uMat hn, continuous_uMat hn⟩

private noncomputable def uLoop {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) : LoopGroup n :=
  ContinuousMap.const Circle (uMat hn θ)

private lemma isStdConstTorusLoop_uLoop {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    IsStdConstTorusLoop n θ (uLoop hn θ) := by
  intro t i j
  change (uMat hn θ).1 i j = _
  rw [uMat_val]
  simp only [block2, Matrix.of_apply]
  split_ifs <;> simp_all [Fin.ext_iff]
  omega

private lemma uLoop_zero {n : ℕ} (hn : 2 ≤ n) : uLoop hn 0 = 1 := by
  apply ContinuousMap.ext; intro t; exact uMat_zero hn

private lemma uLoop_add {n : ℕ} (hn : 2 ≤ n) (θ₁ θ₂ : ℝ) :
    uLoop hn (θ₁ + θ₂) = uLoop hn θ₁ * uLoop hn θ₂ := by
  apply ContinuousMap.ext; intro t; exact uMat_add hn θ₁ θ₂

private lemma uLoop_pi_sq {n : ℕ} (hn : 2 ≤ n) :
    uLoop hn Real.pi * uLoop hn Real.pi = 1 := by
  apply ContinuousMap.ext; intro t; exact uMat_pi_sq hn

private lemma continuous_uLoop {n : ℕ} (hn : 2 ≤ n) : Continuous (uLoop hn) := by
  have h : Continuous (fun p : ℝ × Circle => uMat hn p.1) :=
    (continuous_uMat hn).comp continuous_fst
  exact (ContinuousMap.curry ⟨_, h⟩).continuous

private noncomputable def expT {n : ℕ} (hn : 2 ≤ n) (φ : C(Circle, ℝ)) : LoopGroup n :=
  (uMap hn).comp φ

private lemma expT_zero {n : ℕ} (hn : 2 ≤ n) : expT hn 0 = 1 := by
  apply ContinuousMap.ext; intro t; exact uMat_zero hn

private lemma expT_add {n : ℕ} (hn : 2 ≤ n) (φ ψ : C(Circle, ℝ)) :
    expT hn (φ + ψ) = expT hn φ * expT hn ψ := by
  apply ContinuousMap.ext; intro t; exact uMat_add hn (φ t) (ψ t)

private lemma expT_comm {n : ℕ} (hn : 2 ≤ n) (φ ψ : C(Circle, ℝ)) :
    expT hn φ * expT hn ψ = expT hn ψ * expT hn φ := by
  rw [← expT_add, ← expT_add, add_comm]

private lemma expT_const {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    expT hn (ContinuousMap.const Circle θ) = uLoop hn θ := by
  apply ContinuousMap.ext; intro t; rfl

private lemma continuous_expT {n : ℕ} (hn : 2 ≤ n) : Continuous (expT hn) := by
  have h : Continuous (fun p : C(Circle, ℝ) × Circle => uMat hn (p.1 p.2)) :=
    (continuous_uMat hn).comp continuous_eval
  exact (ContinuousMap.curry ⟨_, h⟩).continuous

private noncomputable def wMat {n : ℕ} (hn : 2 ≤ n) (α : ℝ) : SU n :=
  su2Mat hn (Real.cos α : ℂ) (Real.sin α : ℂ) (by
    simp only [Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (by
      have := Real.cos_sq_add_sin_sq α
      nlinarith : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1))

private lemma wMat_zero {n : ℕ} (hn : 2 ≤ n) : wMat hn 0 = 1 := by
  apply Subtype.ext
  change block2 n _ _ _ _ = 1
  simp [block2_one]

private lemma wMat_pi_div_two_conj_uMat {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    wMat hn (Real.pi / 2) * uMat hn (-θ) * (wMat hn (Real.pi / 2))⁻¹ * (uMat hn (-θ))⁻¹ =
      uMat hn (2 * θ) := by
  have hwinv : (wMat hn (Real.pi / 2))⁻¹ = wMat hn (-(Real.pi / 2)) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (wMat hn (Real.pi / 2)).1 * (wMat hn (-(Real.pi / 2))).1 = 1
    simp only [wMat, su2Mat, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg,
      Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, star_zero, star_one, star_neg,
      neg_neg]
    rw [block2_mul hn]
    simpa using block2_one n
  rw [hwinv, ← uMat_neg, neg_neg]
  apply Subtype.ext
  change (wMat hn (Real.pi / 2)).1 * (uMat hn (-θ)).1 *
      (wMat hn (-(Real.pi / 2))).1 * (uMat hn θ).1 = (uMat hn (2 * θ)).1
  simp only [wMat, su2Mat, uMat_val, Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_neg,
    Real.sin_neg, Complex.ofReal_zero, Complex.ofReal_one, Complex.ofReal_neg, star_zero, star_one,
    star_neg, neg_neg, Complex.ofReal_neg]
  rw [block2_mul hn, block2_mul hn, block2_mul hn]
  simp only [mul_zero, zero_mul, add_zero, zero_add, neg_mul, mul_neg, one_mul, mul_one, neg_neg,
    neg_zero, ← Complex.exp_add]
  have h1 : Complex.exp ((θ : ℂ) * Complex.I + (θ : ℂ) * Complex.I) =
      Complex.exp (((2 * θ : ℝ) : ℂ) * Complex.I) := by congr 1; push_cast; ring
  have h2 : Complex.exp (-((θ : ℂ) * Complex.I) + -((θ : ℂ) * Complex.I)) =
      Complex.exp (-(((2 * θ : ℝ) : ℂ) * Complex.I)) := by congr 1; push_cast; ring
  rw [h1, h2]

private lemma continuous_wMat {n : ℕ} (hn : 2 ≤ n) : Continuous (wMat hn) :=
  continuous_su2Mat hn
    (Complex.continuous_ofReal.comp Real.continuous_cos)
    (Complex.continuous_ofReal.comp Real.continuous_sin) _

private noncomputable def wMap {n : ℕ} (hn : 2 ≤ n) : C(ℝ, SU n) :=
  ⟨wMat hn, continuous_wMat hn⟩

private noncomputable def stdGamma {n : ℕ} (hn : 2 ≤ n) : LoopGroup n :=
  ⟨fun t => su2Mat hn (t : ℂ) 0 (by
    have ht : (t : ℂ) * star (t : ℂ) = 1 := circle_mul_star t
    rw [ht, zero_mul, add_zero]),
    continuous_su2Mat hn continuous_subtype_val continuous_const _⟩

private lemma isStdWindingLoop_stdGamma {n : ℕ} (hn : 2 ≤ n) :
    IsStdWindingLoop n (stdGamma hn) := by
  intro t i j
  change block2 n (t : ℂ) (-star (0 : ℂ)) 0 (star (t : ℂ)) i j = _
  simp only [block2, Matrix.of_apply, star_zero, neg_zero]
  split_ifs <;> simp_all [Fin.ext_iff]
  omega

private noncomputable def stdGammaInv {n : ℕ} (hn : 2 ≤ n) : LoopGroup n :=
  ⟨fun t => (stdGamma hn t)⁻¹, continuous_su_inv.comp (stdGamma hn).continuous⟩

private lemma stdGamma_mul_inv {n : ℕ} (hn : 2 ≤ n) :
    stdGamma hn * stdGammaInv hn = 1 := by
  apply ContinuousMap.ext; intro t; exact mul_inv_cancel (stdGamma hn t)

private lemma stdGammaInv_val {n : ℕ} (hn : 2 ≤ n) (t : Circle) :
    (stdGammaInv hn t).1 = block2 n (star (t : ℂ)) 0 0 (t : ℂ) := by
  have h : (stdGamma hn t)⁻¹ = su2Mat hn (star (t : ℂ)) 0 (by
      have ht : star (t : ℂ) * (t : ℂ) = 1 := by rw [mul_comm]; exact circle_mul_star t
      simpa using ht) := by
    apply inv_eq_of_mul_eq_one_right
    apply Subtype.ext
    change (stdGamma hn t).1 * (su2Mat hn (star (t : ℂ)) 0 _).1 = 1
    simp only [stdGamma, su2Mat, ContinuousMap.coe_mk, star_zero, neg_zero, star_star]
    rw [block2_mul hn]
    have ht : (t : ℂ) * star (t : ℂ) = 1 := circle_mul_star t
    have ht' : star (t : ℂ) * (t : ℂ) = 1 := by rw [mul_comm]; exact ht
    simp only [mul_zero, zero_mul, add_zero, zero_add, ht, ht']
    exact block2_one n
  change (stdGamma hn t)⁻¹.1 = _
  rw [h]
  simp [su2Mat]

private noncomputable def baseA {n : ℕ} (hn : 2 ≤ n) (s : ℝ) : LoopGroup n :=
  ⟨fun t => su2Mat hn (Real.cos s : ℂ) ((Real.sin s : ℂ) * (t : ℂ)) (by
    have ht : (t : ℂ) * star (t : ℂ) = 1 := circle_mul_star t
    have hs : star ((Real.sin s : ℂ) * (t : ℂ)) = (Real.sin s : ℂ) * star (t : ℂ) := by
      rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
    have hc : star (Real.cos s : ℂ) = (Real.cos s : ℂ) := by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hs, hc]
    calc (Real.cos s : ℂ) * (Real.cos s : ℂ) +
          (Real.sin s : ℂ) * (t : ℂ) * ((Real.sin s : ℂ) * star (t : ℂ))
        = (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 * ((t : ℂ) * star (t : ℂ)) := by ring
      _ = (Real.cos s : ℂ) ^ 2 + (Real.sin s : ℂ) ^ 2 := by rw [ht, mul_one]
      _ = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq s),
    continuous_su2Mat hn continuous_const (continuous_const.mul continuous_subtype_val) _⟩

private lemma isBaseAMatrix_baseA {n : ℕ} (hn : 2 ≤ n) (s : ℝ) (t : Circle) :
    IsBaseAMatrix n s t (baseA hn s t).1 := by
  intro i j
  change block2 n (Real.cos s : ℂ) (-star ((Real.sin s : ℂ) * (t : ℂ)))
    ((Real.sin s : ℂ) * (t : ℂ)) (star (Real.cos s : ℂ)) i j = _
  have h1 : -star ((Real.sin s : ℂ) * (t : ℂ)) = -(Real.sin s : ℂ) * star (t : ℂ) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  have h2 : star (Real.cos s : ℂ) = (Real.cos s : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
  rw [h1, h2]
  rfl

private noncomputable def baseB {n : ℕ} (hn : 2 ≤ n) (s : ℝ) : LoopGroup n :=
  ⟨fun t => baseA hn s t * (baseA hn s 1)⁻¹,
    (baseA hn s).continuous.mul continuous_const⟩

private lemma continuous_baseB {n : ℕ} (hn : 2 ≤ n) : Continuous (baseB hn) := by
  have hA : Continuous (fun p : ℝ × Circle => baseA hn p.1 p.2) :=
    continuous_su2Mat hn
      (Complex.continuous_ofReal.comp (Real.continuous_cos.comp continuous_fst))
      ((Complex.continuous_ofReal.comp (Real.continuous_sin.comp continuous_fst)).mul
        (continuous_subtype_val.comp continuous_snd))
      (fun p => by
        have ht : (p.2 : ℂ) * star (p.2 : ℂ) = 1 := circle_mul_star p.2
        have hs : star ((Real.sin p.1 : ℂ) * (p.2 : ℂ)) = (Real.sin p.1 : ℂ) * star (p.2 : ℂ) := by
          rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
        have hc : star (Real.cos p.1 : ℂ) = (Real.cos p.1 : ℂ) := by
          rw [Complex.star_def, Complex.conj_ofReal]
        change (Real.cos p.1 : ℂ) * star (Real.cos p.1 : ℂ) +
            ((Real.sin p.1 : ℂ) * (p.2 : ℂ)) * star ((Real.sin p.1 : ℂ) * (p.2 : ℂ)) = 1
        rw [hs, hc]
        calc (Real.cos p.1 : ℂ) * (Real.cos p.1 : ℂ) +
              (Real.sin p.1 : ℂ) * (p.2 : ℂ) * ((Real.sin p.1 : ℂ) * star (p.2 : ℂ))
            = (Real.cos p.1 : ℂ) ^ 2 + (Real.sin p.1 : ℂ) ^ 2 * ((p.2 : ℂ) * star (p.2 : ℂ)) := by
                ring
          _ = (Real.cos p.1 : ℂ) ^ 2 + (Real.sin p.1 : ℂ) ^ 2 := by rw [ht, mul_one]
          _ = 1 := by exact_mod_cast Real.cos_sq_add_sin_sq p.1)
  have hA1 : Continuous (fun p : ℝ × Circle => (baseA hn p.1 1)⁻¹) :=
    continuous_su_inv.comp (hA.comp (continuous_fst.prodMk continuous_const))
  exact (ContinuousMap.curry ⟨_, hA.mul hA1⟩).continuous

private lemma baseB_zero {n : ℕ} (hn : 2 ≤ n) : baseB hn 0 = 1 := by
  apply ContinuousMap.ext; intro t
  change baseA hn 0 t * (baseA hn 0 1)⁻¹ = 1
  have h0 : ∀ τ : Circle, baseA hn 0 τ = 1 := by
    intro τ
    apply Subtype.ext
    change block2 n _ _ _ _ = 1
    simp [block2_one]
  rw [h0 t, h0 1, inv_one, mul_one]

private lemma baseB_pi_div_two {n : ℕ} (hn : 2 ≤ n) :
    baseB hn (Real.pi / 2) = stdGammaInv hn := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext
  change (baseA hn (Real.pi / 2) t * (baseA hn (Real.pi / 2) 1)⁻¹).1 = (stdGammaInv hn t).1
  rw [stdGammaInv_val]
  have hinv : (baseA hn (Real.pi / 2) 1)⁻¹.1 = block2 n 0 1 (-1) 0 := by
    have heq : (baseA hn (Real.pi / 2) 1)⁻¹ = wMat hn (-(Real.pi / 2)) := by
      apply inv_eq_of_mul_eq_one_right
      apply Subtype.ext
      change (baseA hn (Real.pi / 2) 1).1 * (wMat hn (-(Real.pi / 2))).1 = 1
      simp only [baseA, wMat, su2Mat, ContinuousMap.coe_mk, Real.cos_pi_div_two,
        Real.sin_pi_div_two, Real.cos_neg, Real.sin_neg, Complex.ofReal_zero, Complex.ofReal_one,
        Complex.ofReal_neg, Circle.coe_one, mul_one, star_zero, star_one, star_neg, neg_neg]
      rw [block2_mul hn]
      simpa using block2_one n
    rw [heq]
    simp [wMat, su2Mat, Real.cos_neg, Real.sin_neg]
  change (baseA hn (Real.pi / 2) t).1 * (baseA hn (Real.pi / 2) 1)⁻¹.1 = _
  rw [hinv]
  simp only [baseA, su2Mat, ContinuousMap.coe_mk, Real.cos_pi_div_two, Real.sin_pi_div_two,
    Complex.ofReal_zero, Complex.ofReal_one, one_mul, star_zero]
  rw [block2_mul hn]
  simp only [mul_zero, add_zero, zero_add, mul_neg, mul_one, neg_neg, neg_zero]

private lemma baseB_comm_uLoop_pi {n : ℕ} (hn : 2 ≤ n) (s : ℝ) :
    baseB hn s * uLoop hn Real.pi = uLoop hn Real.pi * baseB hn s := by
  have hcomm_block : ∀ a b c d : ℂ,
      block2 n a b c d * block2 n (-1) 0 0 (-1) = block2 n (-1) 0 0 (-1) * block2 n a b c d := by
    intro a b c d
    rw [block2_mul hn, block2_mul hn]
    congr 1 <;> ring
  have hA_comm : ∀ τ : Circle, baseA hn s τ * uMat hn Real.pi = uMat hn Real.pi * baseA hn s τ := by
    intro τ
    apply Subtype.ext
    change (baseA hn s τ).1 * (uMat hn Real.pi).1 = (uMat hn Real.pi).1 * (baseA hn s τ).1
    rw [uMat_pi_val]
    exact hcomm_block _ _ _ _
  apply ContinuousMap.ext; intro t
  change baseA hn s t * (baseA hn s 1)⁻¹ * uMat hn Real.pi =
    uMat hn Real.pi * (baseA hn s t * (baseA hn s 1)⁻¹)
  have h1 : (baseA hn s 1)⁻¹ * uMat hn Real.pi = uMat hn Real.pi * (baseA hn s 1)⁻¹ := by
    have := congrArg (fun x => (baseA hn s 1)⁻¹ * x * (baseA hn s 1)⁻¹) (hA_comm 1).symm
    simpa [mul_assoc] using this
  calc baseA hn s t * (baseA hn s 1)⁻¹ * uMat hn Real.pi
      = baseA hn s t * ((baseA hn s 1)⁻¹ * uMat hn Real.pi) := mul_assoc _ _ _
    _ = baseA hn s t * (uMat hn Real.pi * (baseA hn s 1)⁻¹) := by rw [h1]
    _ = (baseA hn s t * uMat hn Real.pi) * (baseA hn s 1)⁻¹ := (mul_assoc _ _ _).symm
    _ = (uMat hn Real.pi * baseA hn s t) * (baseA hn s 1)⁻¹ := by rw [hA_comm t]
    _ = uMat hn Real.pi * (baseA hn s t * (baseA hn s 1)⁻¹) := mul_assoc _ _ _

private lemma stdGammaInv_comm_uLoop {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    stdGammaInv hn * uLoop hn θ = uLoop hn θ * stdGammaInv hn := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext
  change (stdGammaInv hn t).1 * (uMat hn θ).1 = (uMat hn θ).1 * (stdGammaInv hn t).1
  rw [stdGammaInv_val, uMat_val, block2_mul hn, block2_mul hn]
  congr 1 <;> ring

private lemma stdGamma_comm_uLoop {n : ℕ} (hn : 2 ≤ n) (θ : ℝ) :
    stdGamma hn * uLoop hn θ = uLoop hn θ * stdGamma hn := by
  apply ContinuousMap.ext; intro t
  apply Subtype.ext
  change (stdGamma hn t).1 * (uMat hn θ).1 = (uMat hn θ).1 * (stdGamma hn t).1
  simp only [stdGamma, su2Mat, ContinuousMap.coe_mk, star_zero, neg_zero]
  rw [uMat_val, block2_mul hn, block2_mul hn]
  congr 1 <;> ring

/-! ### Section 1: Continuous commutator lift in a topological central extension -/

section CentralExt

variable {n : ℕ} {E : Type} [Group E] [TopologicalSpace E]
  {ι : Circle →* E} {p : E →* LoopGroup n}

omit [TopologicalSpace E] in
private lemma p_inv_apply (x : E) (t : Circle) : p x⁻¹ t = (p x t)⁻¹ := by
  have h : p x * p x⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  have ht : p x t * p x⁻¹ t = 1 := congrArg (fun f : LoopGroup n => f t) h
  exact eq_inv_of_mul_eq_one_right ht

private noncomputable def commLift (hE : IsTopologicalCentralExtension ι p)
    (x y : LoopGroup n) : E :=
  let e₁ := Classical.choose (hE.2.2.2.2.2.1 x)
  let e₂ := Classical.choose (hE.2.2.2.2.2.1 y)
  e₁ * e₂ * e₁⁻¹ * e₂⁻¹

private lemma commLift_eq (hE : IsTopologicalCentralExtension ι p)
    {x y : LoopGroup n} {e₁ e₂ : E} (h₁ : p e₁ = x) (h₂ : p e₂ = y) :
    commLift hE x y = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by
  have hcent := hE.2.2.2.2.2.2.2
  have hexact := hE.2.2.2.2.2.2.1
  let e₁' := Classical.choose (hE.2.2.2.2.2.1 x)
  let e₂' := Classical.choose (hE.2.2.2.2.2.1 y)
  have he₁' : p e₁' = x := Classical.choose_spec (hE.2.2.2.2.2.1 x)
  have he₂' : p e₂' = y := Classical.choose_spec (hE.2.2.2.2.2.1 y)
  have hd₁ : p (e₁' * e₁⁻¹) = 1 := by
    apply ContinuousMap.ext; intro t
    rw [map_mul]
    change p e₁' t * p e₁⁻¹ t = 1
    rw [he₁', p_inv_apply, h₁, mul_inv_cancel]
  have hd₂ : p (e₂' * e₂⁻¹) = 1 := by
    apply ContinuousMap.ext; intro t
    rw [map_mul]
    change p e₂' t * p e₂⁻¹ t = 1
    rw [he₂', p_inv_apply, h₂, mul_inv_cancel]
  obtain ⟨z₁, hz₁⟩ := (hexact _).mp hd₁
  obtain ⟨z₂, hz₂⟩ := (hexact _).mp hd₂
  have h1eq : e₁' = ι z₁ * e₁ := by rw [hz₁, inv_mul_cancel_right]
  have h2eq : e₂' = ι z₂ * e₂ := by rw [hz₂, inv_mul_cancel_right]
  change e₁' * e₂' * e₁'⁻¹ * e₂'⁻¹ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹
  rw [h1eq, h2eq]
  have hc1 : ∀ a : E, ι z₁ * a = a * ι z₁ := hcent z₁
  have hc2 : ∀ a : E, ι z₂ * a = a * ι z₂ := hcent z₂
  have hc1i : ∀ a : E, (ι z₁)⁻¹ * a = a * (ι z₁)⁻¹ := by
    intro a; rw [← map_inv]; exact hcent z₁⁻¹ a
  have hc2i : ∀ a : E, (ι z₂)⁻¹ * a = a * (ι z₂)⁻¹ := by
    intro a; rw [← map_inv]; exact hcent z₂⁻¹ a
  rw [mul_inv_rev, mul_inv_rev]
  have hstep1 : ι z₁ * e₁ * (ι z₂ * e₂) = (ι z₁ * ι z₂) * (e₁ * e₂) := by
    calc ι z₁ * e₁ * (ι z₂ * e₂) = ι z₁ * ((e₁ * ι z₂) * e₂) := by group
      _ = ι z₁ * ((ι z₂ * e₁) * e₂) := by rw [← hc2 e₁]
      _ = (ι z₁ * ι z₂) * (e₁ * e₂) := by group
  rw [hstep1]
  calc (ι z₁ * ι z₂) * (e₁ * e₂) * (e₁⁻¹ * (ι z₁)⁻¹) * (e₂⁻¹ * (ι z₂)⁻¹)
      = ι z₁ * ι z₂ * ((e₁ * e₂ * e₁⁻¹) * (ι z₁)⁻¹) * e₂⁻¹ * (ι z₂)⁻¹ := by group
    _ = ι z₁ * ι z₂ * ((ι z₁)⁻¹ * (e₁ * e₂ * e₁⁻¹)) * e₂⁻¹ * (ι z₂)⁻¹ := by
          rw [← hc1i (e₁ * e₂ * e₁⁻¹)]
    _ = ι z₁ * (ι z₂ * (ι z₁)⁻¹) * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * (ι z₂)⁻¹ := by group
    _ = ι z₁ * ((ι z₁)⁻¹ * ι z₂) * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * (ι z₂)⁻¹ := by rw [← hc1i (ι z₂)]
    _ = ι z₂ * ((e₁ * e₂ * e₁⁻¹ * e₂⁻¹) * (ι z₂)⁻¹) := by group
    _ = ι z₂ * ((ι z₂)⁻¹ * (e₁ * e₂ * e₁⁻¹ * e₂⁻¹)) := by rw [← hc2i (e₁ * e₂ * e₁⁻¹ * e₂⁻¹)]
    _ = e₁ * e₂ * e₁⁻¹ * e₂⁻¹ := by group

private lemma continuous_commLift (hE : IsTopologicalCentralExtension ι p) :
    Continuous (fun q : LoopGroup n × LoopGroup n => commLift hE q.1 q.2) := by
  let _ : IsTopologicalGroup E := hE.1
  have hq : Topology.IsQuotientMap (Prod.map p p) :=
    (hE.2.2.2.2.1.prodMap hE.2.2.2.2.1).isQuotientMap
      (hE.2.2.2.1.prodMap hE.2.2.2.1) (hE.2.2.2.2.2.1.prodMap hE.2.2.2.2.2.1)
  rw [hq.continuous_iff]
  have heq : (fun q : LoopGroup n × LoopGroup n => commLift hE q.1 q.2) ∘ Prod.map p p =
      fun q : E × E => q.1 * q.2 * q.1⁻¹ * q.2⁻¹ := by
    ext ⟨e₁, e₂⟩
    exact commLift_eq hE rfl rfl
  rw [heq]
  exact (((continuous_fst.mul continuous_snd).mul (continuous_inv.comp continuous_fst)).mul
    (continuous_inv.comp continuous_snd))

private lemma p_commLift_apply (hE : IsTopologicalCentralExtension ι p)
    (x y : LoopGroup n) (t : Circle) :
    p (commLift hE x y) t = x t * y t * (x t)⁻¹ * (y t)⁻¹ := by
  obtain ⟨e₁, rfl⟩ := hE.2.2.2.2.2.1 x
  obtain ⟨e₂, rfl⟩ := hE.2.2.2.2.2.1 y
  rw [commLift_eq hE rfl rfl, map_mul, map_mul, map_mul]
  change (p e₁ t * p e₂ t) * p e₁⁻¹ t * p e₂⁻¹ t = _
  rw [p_inv_apply, p_inv_apply]

private lemma commLift_one_left (hE : IsTopologicalCentralExtension ι p) (y : LoopGroup n) :
    commLift hE 1 y = 1 := by
  obtain ⟨e₂, rfl⟩ := hE.2.2.2.2.2.1 y
  rw [commLift_eq hE (map_one p) rfl]
  simp

private lemma commLift_one_right (hE : IsTopologicalCentralExtension ι p) (x : LoopGroup n) :
    commLift hE x 1 = 1 := by
  obtain ⟨e₁, rfl⟩ := hE.2.2.2.2.2.1 x
  rw [commLift_eq hE rfl (map_one p)]
  simp

private lemma p_commLift_eq_one (hE : IsTopologicalCentralExtension ι p)
    {x y : LoopGroup n} (hxy : x * y = y * x) :
    p (commLift hE x y) = 1 := by
  apply ContinuousMap.ext; intro t
  rw [p_commLift_apply]
  have ht : x t * y t = y t * x t := congrArg (fun f : LoopGroup n => f t) hxy
  change x t * y t * (x t)⁻¹ * (y t)⁻¹ = 1
  rw [ht]
  group

private lemma commLift_central (hE : IsTopologicalCentralExtension ι p)
    {x y : LoopGroup n} (hxy : x * y = y * x) (a : E) :
    commLift hE x y * a = a * commLift hE x y := by
  obtain ⟨z, hz⟩ := (hE.2.2.2.2.2.2.1 _).mp (p_commLift_eq_one hE hxy)
  rw [← hz]
  exact hE.2.2.2.2.2.2.2 z a

private lemma commLift_mul_left (hE : IsTopologicalCentralExtension ι p)
    {x₁ x₂ y : LoopGroup n} (h₁ : x₁ * y = y * x₁) (h₂ : x₂ * y = y * x₂) :
    commLift hE (x₁ * x₂) y = commLift hE x₁ y * commLift hE x₂ y := by
  obtain ⟨e₁, rfl⟩ := hE.2.2.2.2.2.1 x₁
  obtain ⟨e₂, rfl⟩ := hE.2.2.2.2.2.1 x₂
  obtain ⟨f, rfl⟩ := hE.2.2.2.2.2.1 y
  have h12 : p (e₁ * e₂) = p e₁ * p e₂ := map_mul p e₁ e₂
  rw [commLift_eq hE h12 rfl, commLift_eq hE rfl rfl, commLift_eq hE rfl rfl]
  have hc2 : ∀ a : E, (e₂ * f * e₂⁻¹ * f⁻¹) * a = a * (e₂ * f * e₂⁻¹ * f⁻¹) := by
    intro a
    rw [← commLift_eq hE rfl rfl]
    exact commLift_central hE h₂ a
  have hstep : e₂ * f * e₂⁻¹ = (e₂ * f * e₂⁻¹ * f⁻¹) * f := by group
  calc e₁ * e₂ * f * (e₁ * e₂)⁻¹ * f⁻¹
      = e₁ * (e₂ * f * e₂⁻¹) * e₁⁻¹ * f⁻¹ := by group
    _ = e₁ * ((e₂ * f * e₂⁻¹ * f⁻¹) * f) * e₁⁻¹ * f⁻¹ := by rw [← hstep]
    _ = (e₁ * (e₂ * f * e₂⁻¹ * f⁻¹)) * (f * e₁⁻¹ * f⁻¹) := by group
    _ = ((e₂ * f * e₂⁻¹ * f⁻¹) * e₁) * (f * e₁⁻¹ * f⁻¹) := by rw [← hc2 e₁]
    _ = (e₂ * f * e₂⁻¹ * f⁻¹) * (e₁ * f * e₁⁻¹ * f⁻¹) := by group
    _ = (e₁ * f * e₁⁻¹ * f⁻¹) * (e₂ * f * e₂⁻¹ * f⁻¹) := hc2 _

private lemma commLift_mul_right_general (hE : IsTopologicalCentralExtension ι p)
    {x y z : LoopGroup n} (hz : x * z = z * x) :
    commLift hE x (y * z) = commLift hE x y * commLift hE x z := by
  obtain ⟨e, rfl⟩ := hE.2.2.2.2.2.1 x
  obtain ⟨f, rfl⟩ := hE.2.2.2.2.2.1 y
  obtain ⟨g, rfl⟩ := hE.2.2.2.2.2.1 z
  rw [commLift_eq hE rfl (map_mul p f g), commLift_eq hE rfl rfl, commLift_eq hE rfl rfl]
  have hcz : ∀ a : E, (e * g * e⁻¹ * g⁻¹) * a = a * (e * g * e⁻¹ * g⁻¹) := by
    intro a
    rw [← commLift_eq hE rfl rfl]
    exact commLift_central hE hz a
  have hstep : g * e⁻¹ * g⁻¹ = e⁻¹ * (e * g * e⁻¹ * g⁻¹) := by group
  calc e * (f * g) * e⁻¹ * (f * g)⁻¹
      = e * f * (g * e⁻¹ * g⁻¹) * f⁻¹ := by group
    _ = e * f * (e⁻¹ * (e * g * e⁻¹ * g⁻¹)) * f⁻¹ := by rw [hstep]
    _ = (e * f * e⁻¹) * ((e * g * e⁻¹ * g⁻¹) * f⁻¹) := by group
    _ = (e * f * e⁻¹) * (f⁻¹ * (e * g * e⁻¹ * g⁻¹)) := by rw [hcz f⁻¹]
    _ = (e * f * e⁻¹ * f⁻¹) * (e * g * e⁻¹ * g⁻¹) := by group

private lemma commLift_inv_left (hE : IsTopologicalCentralExtension ι p)
    {x x' y : LoopGroup n} (hinv : x * x' = 1) (hx : x * y = y * x) (hx' : x' * y = y * x') :
    commLift hE x' y = (commLift hE x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← commLift_mul_left hE hx hx', hinv, commLift_one_left]

private lemma commLift_inv_right (hE : IsTopologicalCentralExtension ι p)
    {x y y' : LoopGroup n} (hinv : y * y' = 1) (hy' : x * y' = y' * x) :
    commLift hE x y' = (commLift hE x y)⁻¹ := by
  apply eq_inv_of_mul_eq_one_right
  rw [← commLift_mul_right_general hE hy', hinv, commLift_one_right]

private lemma commLift_commutator_eq_one (hE : IsTopologicalCentralExtension ι p)
    {a b c y : LoopGroup n} (ha : a * y = y * a) (hb : b * y = y * b)
    (hc : ∀ t : Circle, c t = a t * b t * (a t)⁻¹ * (b t)⁻¹) :
    commLift hE c y = 1 := by
  obtain ⟨e_a, rfl⟩ := hE.2.2.2.2.2.1 a
  obtain ⟨e_b, rfl⟩ := hE.2.2.2.2.2.1 b
  have hpc : p (e_a * e_b * e_a⁻¹ * e_b⁻¹) = c := by
    apply ContinuousMap.ext; intro t
    rw [map_mul, map_mul, map_mul]
    change (p e_a t * p e_b t) * p e_a⁻¹ t * p e_b⁻¹ t = c t
    rw [p_inv_apply, p_inv_apply, hc t]
  have ha' : p e_a⁻¹ * y = y * p e_a⁻¹ := by
    apply ContinuousMap.ext; intro t
    change p e_a⁻¹ t * y t = y t * p e_a⁻¹ t
    rw [p_inv_apply]
    have ht : p e_a t * y t = y t * p e_a t := congrArg (fun f : LoopGroup n => f t) ha
    have := congrArg (fun u => (p e_a t)⁻¹ * u * (p e_a t)⁻¹) ht.symm
    simpa [mul_assoc] using this
  have hb' : p e_b⁻¹ * y = y * p e_b⁻¹ := by
    apply ContinuousMap.ext; intro t
    change p e_b⁻¹ t * y t = y t * p e_b⁻¹ t
    rw [p_inv_apply]
    have ht : p e_b t * y t = y t * p e_b t := congrArg (fun f : LoopGroup n => f t) hb
    have := congrArg (fun u => (p e_b t)⁻¹ * u * (p e_b t)⁻¹) ht.symm
    simpa [mul_assoc] using this
  have hce : c = p e_a * p e_b * p e_a⁻¹ * p e_b⁻¹ := by
    rw [← hpc, map_mul, map_mul, map_mul]
  have hab : (p e_a * p e_b) * y = y * (p e_a * p e_b) := by
    rw [mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
  have haba : (p e_a * p e_b * p e_a⁻¹) * y = y * (p e_a * p e_b * p e_a⁻¹) := by
    rw [mul_assoc, ha', ← mul_assoc, hab, mul_assoc]
  rw [hce, commLift_mul_left hE haba hb', commLift_mul_left hE hab ha',
    commLift_mul_left hE ha hb]
  have hia : commLift hE (p e_a⁻¹) y = (commLift hE (p e_a) y)⁻¹ :=
    commLift_inv_left hE (by rw [← map_mul, mul_inv_cancel, map_one]) ha ha'
  have hib : commLift hE (p e_b⁻¹) y = (commLift hE (p e_b) y)⁻¹ :=
    commLift_inv_left hE (by rw [← map_mul, mul_inv_cancel, map_one]) hb hb'
  rw [hia, hib]
  have hc_comm : commLift hE (p e_a) y * commLift hE (p e_b) y =
      commLift hE (p e_b) y * commLift hE (p e_a) y := commLift_central hE ha _
  rw [hc_comm]
  group

private noncomputable def commCircle (hE : IsTopologicalCentralExtension ι p)
    {x y : LoopGroup n} (hxy : x * y = y * x) : Circle :=
  Classical.choose ((hE.2.2.2.2.2.2.1 _).mp (p_commLift_eq_one hE hxy))

private lemma ι_commCircle (hE : IsTopologicalCentralExtension ι p)
    {x y : LoopGroup n} (hxy : x * y = y * x) :
    ι (commCircle hE hxy) = commLift hE x y :=
  Classical.choose_spec ((hE.2.2.2.2.2.2.1 _).mp (p_commLift_eq_one hE hxy))

private lemma commCircle_eq_one_iff (hE : IsTopologicalCentralExtension ι p)
    {x y : LoopGroup n} (hxy : x * y = y * x) :
    commCircle hE hxy = 1 ↔ commLift hE x y = 1 := by
  constructor
  · intro h; rw [← ι_commCircle hE hxy, h, map_one]
  · intro h
    apply hE.2.2.1.injective
    rw [ι_commCircle, h, map_one]

private lemma continuous_commCircle (hE : IsTopologicalCentralExtension ι p)
    {X : Type*} [TopologicalSpace X] {f g : X → LoopGroup n}
    (hf : Continuous f) (hg : Continuous g) (hfg : ∀ x, f x * g x = g x * f x) :
    Continuous (fun x => commCircle hE (hfg x)) := by
  rw [hE.2.2.1.continuous_iff]
  have heq : ι ∘ (fun x => commCircle hE (hfg x)) = fun x => commLift hE (f x) (g x) := by
    ext x; exact ι_commCircle hE (hfg x)
  rw [heq]
  exact (continuous_commLift hE).comp (hf.prodMk hg)

private lemma commCircle_mul_left (hE : IsTopologicalCentralExtension ι p)
    {x₁ x₂ y : LoopGroup n} (h₁ : x₁ * y = y * x₁) (h₂ : x₂ * y = y * x₂)
    (h12 : (x₁ * x₂) * y = y * (x₁ * x₂)) :
    commCircle hE h12 = commCircle hE h₁ * commCircle hE h₂ := by
  apply hE.2.2.1.injective
  rw [map_mul, ι_commCircle, ι_commCircle, ι_commCircle, commLift_mul_left hE h₁ h₂]

private lemma commCircle_mul_right (hE : IsTopologicalCentralExtension ι p)
    {x y₁ y₂ : LoopGroup n} (h₁ : x * y₁ = y₁ * x) (h₂ : x * y₂ = y₂ * x)
    (h12 : x * (y₁ * y₂) = (y₁ * y₂) * x) :
    commCircle hE h12 = commCircle hE h₁ * commCircle hE h₂ := by
  apply hE.2.2.1.injective
  rw [map_mul, ι_commCircle, ι_commCircle, ι_commCircle, commLift_mul_right_general hE h₂]

end CentralExt

/-! ### Section 2: Continuous maps & homomorphisms `ℝ → Circle` -/

private lemma circle_roots_finite (M : ℕ) (hM : 1 ≤ M) :
    Set.Finite {z : Circle | z ^ M = 1} := by
  have hpoly : (Polynomial.X ^ M - 1 : Polynomial ℂ) ≠ 0 := by
    intro h
    have hdeg := congrArg Polynomial.natDegree h
    rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, Polynomial.natDegree_zero] at hdeg
    omega
  have hfin : Set.Finite {z : ℂ | z ^ M = 1} := by
    refine (Polynomial.roots (Polynomial.X ^ M - 1 : Polynomial ℂ)).toFinset.finite_toSet.subset ?_
    intro z hz
    change z ^ M = 1 at hz
    simp only [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hpoly,
      Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_one, sub_eq_zero]
    exact hz
  have hset : {z : Circle | z ^ M = 1} = Subtype.val ⁻¹' {z : ℂ | z ^ M = 1} := by
    ext z
    change z ^ M = 1 ↔ (z : ℂ) ^ M = 1
    constructor
    · intro h; rw [← Circle.coe_pow, h, Circle.coe_one]
    · intro h; apply Subtype.ext; simpa [Circle.coe_pow] using h
  rw [hset]
  exact hfin.preimage (Subtype.val_injective.injOn)

private lemma eq_one_of_continuousOn_pow_eq_one {s : Set ℝ} (hs : IsConnected s)
    {t₀ : ℝ} (ht₀ : t₀ ∈ s) {g : ℝ → Circle} (hg : ContinuousOn g s)
    (hg0 : g t₀ = 1) {M : ℕ} (hM : 1 ≤ M) (hpow : ∀ t ∈ s, g t ^ M = 1) :
    ∀ t ∈ s, g t = 1 := by
  let R : Set Circle := {z : Circle | z ^ M = 1} \ {1}
  have hR_closed : IsClosed R := ((circle_roots_finite M hM).sdiff).isClosed
  have hV_open : IsOpen Rᶜ := hR_closed.isOpen_compl
  have h1V : (1 : Circle) ∈ Rᶜ := by simp [R]
  let A : Set ℝ := {t : ℝ | g t = 1}
  have hA_eq : s ∩ A = s ∩ g ⁻¹' Rᶜ := by
    ext t
    constructor
    · rintro ⟨hts, htA⟩
      exact ⟨hts, fun h => h.2 htA⟩
    · rintro ⟨hts, htV⟩
      refine ⟨hts, ?_⟩
      by_contra hne
      exact htV ⟨hpow t hts, hne⟩
  have hA_closed : IsClosed (Subtype.val ⁻¹' A : Set s) :=
    (isClosed_singleton.preimage (continuousOn_iff_continuous_domRestrict.mp hg))
  have hA_open : IsOpen (Subtype.val ⁻¹' A : Set s) := by
    have heq : (Subtype.val ⁻¹' A : Set s) = (s.domRestrict g) ⁻¹' Rᶜ := by
      ext ⟨t, hts⟩
      have := congrArg (fun u : Set ℝ => t ∈ u) hA_eq
      simpa [Set.domRestrict, hts] using this
    rw [heq]
    exact hV_open.preimage (continuousOn_iff_continuous_domRestrict.mp hg)
  have _ : ConnectedSpace s := Subtype.connectedSpace hs
  have hclopen : IsClopen (Subtype.val ⁻¹' A : Set s) := ⟨hA_closed, hA_open⟩
  have hne : (Subtype.val ⁻¹' A : Set s).Nonempty := ⟨⟨t₀, ht₀⟩, hg0⟩
  have huniv : (Subtype.val ⁻¹' A : Set s) = Set.univ :=
    (isClopen_iff.mp hclopen).resolve_left hne.ne_empty
  intro t hts
  have : (⟨t, hts⟩ : s) ∈ (Subtype.val ⁻¹' A : Set s) := by rw [huniv]; trivial
  exact this

private lemma continuous_hom_real_circle {χ : ℝ → Circle} (hcont : Continuous χ)
    (hmul : ∀ a b : ℝ, χ (a + b) = χ a * χ b) (hpi : χ Real.pi = 1) :
    ∃ m : ℤ, ∀ θ : ℝ, (χ θ : ℂ) = Complex.exp (2 * (m : ℂ) * (θ : ℂ) * Complex.I) := by
  have h0 : χ 0 = 1 := by
    have := hmul 0 0
    rw [add_zero] at this
    exact (mul_left_cancel (a := χ 0) (by rw [← this, mul_one])).symm
  have hneg : ∀ a : ℝ, χ (-a) = (χ a)⁻¹ := by
    intro a
    apply eq_inv_of_mul_eq_one_left
    rw [← hmul, neg_add_cancel, h0]
  have hzpow : ∀ (k : ℤ) (a : ℝ), χ ((k : ℝ) * a) = (χ a) ^ k := by
    intro k a
    induction k using Int.induction_on with
    | zero => simp [h0]
    | succ k ih =>
      rw [Int.cast_add, Int.cast_one, add_mul, one_mul, hmul, ih, zpow_add_one]
    | pred k ih =>
      rw [Int.cast_sub, Int.cast_one, sub_mul, one_mul, sub_eq_add_neg, hmul, ih, hneg,
        zpow_sub_one]
  -- Continuity near 0 gives (χ t).re > 0 for |t| ≤ δ
  have hre_cont : Continuous (fun t : ℝ => (χ t : ℂ).re) :=
    Complex.continuous_re.comp (continuous_subtype_val.comp hcont)
  have hre0 : 0 < (χ 0 : ℂ).re := by simp [h0]
  obtain ⟨δ, hδ_pos, hδ⟩ :=
    Metric.continuousAt_iff.mp (hre_cont.continuousAt (x := 0)) 1 zero_lt_one
  have hre_pos : ∀ t : ℝ, |t| < δ → 0 < (χ t : ℂ).re := by
    intro t ht
    have := hδ (by simpa [Real.dist_eq] using ht)
    rw [Real.dist_eq, h0, Circle.coe_one, Complex.one_re, abs_lt] at this
    linarith
  obtain ⟨K, hK⟩ := exists_nat_gt (Real.pi / δ)
  have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  let t₀ : ℝ := Real.pi / (2 * ((K : ℝ) + 1))
  have ht₀_pos : 0 < t₀ := by positivity
  have ht₀_lt : t₀ < δ := by
    have h1 : Real.pi / δ < (K : ℝ) + 1 := by linarith
    have h2 : Real.pi / ((K : ℝ) + 1) < δ := (div_lt_iff₀ hK_pos).mpr
      (by have := (div_lt_iff₀ hδ_pos).mp h1; linarith)
    have : t₀ < Real.pi / ((K : ℝ) + 1) := by
      simp only [t₀]
      rw [div_lt_div_iff₀ (by positivity) hK_pos]
      nlinarith [Real.pi_pos]
    linarith
  let α : ℝ → ℝ := fun t => Complex.arg (χ t : ℂ)
  have hα_exp : ∀ t : ℝ, Complex.exp ((α t : ℂ) * Complex.I) = (χ t : ℂ) := by
    intro t
    have h := Complex.norm_mul_exp_arg_mul_I (χ t : ℂ)
    rw [Circle.norm_coe, Complex.ofReal_one, one_mul] at h
    exact h
  have hα_bd : ∀ t : ℝ, |t| ≤ t₀ → -(Real.pi / 2) < α t ∧ α t < Real.pi / 2 := by
    intro t ht
    have hpos : 0 < (χ t : ℂ).re := hre_pos t (lt_of_le_of_lt ht ht₀_lt)
    exact Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hpos) |> fun hlt =>
      ⟨(Complex.neg_pi_div_two_lt_arg_iff.mpr (Or.inl hpos)), hlt⟩
  have hdyad : ∀ j : ℕ, α (t₀ / (2 : ℝ) ^ j) = α t₀ / (2 : ℝ) ^ j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have hle1 : |t₀ / (2 : ℝ) ^ (j + 1)| ≤ t₀ := by
        rw [abs_of_pos (by positivity)]
        exact div_le_self ht₀_pos.le (by exact_mod_cast Nat.one_le_two_pow)
      have hle2 : |t₀ / (2 : ℝ) ^ j| ≤ t₀ := by
        rw [abs_of_pos (by positivity)]
        exact div_le_self ht₀_pos.le (by exact_mod_cast Nat.one_le_two_pow)
      have hb1 := hα_bd _ hle1
      have hb2 := hα_bd _ hle2
      have hexp : Complex.exp ((2 * α (t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) * Complex.I) =
          Complex.exp ((α (t₀ / (2 : ℝ) ^ j) : ℂ) * Complex.I) := by
        have hadd : t₀ / (2 : ℝ) ^ (j + 1) + t₀ / (2 : ℝ) ^ (j + 1) = t₀ / (2 : ℝ) ^ j := by
          rw [pow_succ]; ring
        calc Complex.exp ((2 * α (t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) * Complex.I)
            = Complex.exp ((α (t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) * Complex.I) *
                Complex.exp ((α (t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) * Complex.I) := by
                rw [← Complex.exp_add]; congr 1; ring
          _ = (χ (t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) * (χ (t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) := by
                rw [hα_exp]
          _ = (χ (t₀ / (2 : ℝ) ^ (j + 1) + t₀ / (2 : ℝ) ^ (j + 1)) : ℂ) := by
                rw [hmul]; rfl
          _ = (χ (t₀ / (2 : ℝ) ^ j) : ℂ) := by rw [hadd]
          _ = Complex.exp ((α (t₀ / (2 : ℝ) ^ j) : ℂ) * Complex.I) := (hα_exp _).symm
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hreal :
          2 * α (t₀ / (2 : ℝ) ^ (j + 1)) = α (t₀ / (2 : ℝ) ^ j) + (k : ℝ) * (2 * Real.pi) := by
        have hI : Complex.I ≠ 0 := Complex.I_ne_zero
        have hk' : ((2 * α (t₀ / (2 : ℝ) ^ (j + 1)) : ℝ) : ℂ) * Complex.I =
            ((α (t₀ / (2 : ℝ) ^ j) + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination hk
        exact Complex.ofReal_injective (mul_right_cancel₀ hI hk')
      have hk0 : k = 0 := by
        by_contra hne
        have habs : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hne
        rcases le_or_gt (0 : ℝ) (k : ℝ) with hkp | hkn
        · rw [abs_of_nonneg hkp] at habs
          nlinarith [Real.pi_pos]
        · rw [abs_of_neg hkn] at habs
          nlinarith [Real.pi_pos]
      rw [hk0, Int.cast_zero, zero_mul, add_zero, ih] at hreal
      rw [show α t₀ / (2 : ℝ) ^ (j + 1) = (α t₀ / (2 : ℝ) ^ j) / 2 by rw [pow_succ, ← div_div]]
      linarith
  let c : ℝ := α t₀ / t₀
  let ψ : ℝ → ℂ := fun θ => (χ θ : ℂ) - Complex.exp ((c * θ : ℝ) * Complex.I)
  have hψ_cont : Continuous ψ :=
    (continuous_subtype_val.comp hcont).sub
      (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_const.mul continuous_id)).mul continuous_const))
  have hψ_dyad : ∀ (k : ℤ) (j : ℕ), ψ ((k : ℝ) * (t₀ / (2 : ℝ) ^ j)) = 0 := by
    intro k j
    simp only [ψ, sub_eq_zero]
    rw [hzpow, Circle.coe_zpow, ← hα_exp, hdyad j, ← Complex.exp_int_mul]
    congr 1
    simp only [c]
    push_cast
    field_simp [ne_of_gt ht₀_pos]
  have hψ_zero : ∀ θ : ℝ, ψ θ = 0 := by
    intro θ
    by_contra hne
    have hpos : 0 < ‖ψ θ‖ := norm_pos_iff.mpr hne
    obtain ⟨ε, hε_pos, hε⟩ := Metric.continuousAt_iff.mp hψ_cont.continuousAt (‖ψ θ‖) hpos
    obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one (show 0 < ε / t₀ by positivity)
      (by norm_num : (2 : ℝ)⁻¹ < 1)
    let step : ℝ := t₀ / (2 : ℝ) ^ j
    have hstep_pos : 0 < step := by positivity
    have hstep_lt : step < ε := by
      have : step = t₀ * (2 : ℝ)⁻¹ ^ j := by simp [step, div_eq_mul_inv, inv_pow]
      rw [this]
      calc t₀ * (2 : ℝ)⁻¹ ^ j < t₀ * (ε / t₀) := mul_lt_mul_of_pos_left hj ht₀_pos
        _ = ε := mul_div_cancel₀ ε (ne_of_gt ht₀_pos)
    let k : ℤ := ⌊θ / step⌋
    have hk_dist : |((k : ℝ) * step) - θ| < ε := by
      have h1 : (k : ℝ) ≤ θ / step := Int.floor_le _
      have h2 : θ / step < (k : ℝ) + 1 := Int.lt_floor_add_one _
      have h3 : (k : ℝ) * step ≤ θ := (le_div_iff₀ hstep_pos).mp h1
      have h4 : θ < ((k : ℝ) + 1) * step := (div_lt_iff₀ hstep_pos).mp h2
      rw [abs_of_nonpos (sub_nonpos.mpr h3)]
      linarith
    have hclose := hε (by simpa [Real.dist_eq] using hk_dist)
    rw [hψ_dyad k j, dist_zero_left] at hclose
    exact lt_irrefl _ hclose
  have hexp_eq : ∀ θ : ℝ, (χ θ : ℂ) = Complex.exp (((c * θ : ℝ) : ℂ) * Complex.I) := by
    intro θ
    exact sub_eq_zero.mp (hψ_zero θ)
  have hpi_eq : Complex.exp (((c * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← hexp_eq Real.pi, hpi, Circle.coe_one]
  rw [Complex.exp_eq_one_iff] at hpi_eq
  obtain ⟨m, hm⟩ := hpi_eq
  have hc_eq : c = 2 * (m : ℝ) := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hm' : ((c * Real.pi : ℝ) : ℂ) * Complex.I =
        ((2 * (m : ℝ) * Real.pi : ℝ) : ℂ) * Complex.I := by
      push_cast at hm ⊢; linear_combination hm
    have hr := Complex.ofReal_injective (mul_right_cancel₀ hI hm')
    exact mul_right_cancel₀ (ne_of_gt Real.pi_pos) hr
  refine ⟨m, ?_⟩
  intro θ
  rw [hexp_eq θ, hc_eq]
  push_cast
  ring_nf

private lemma continuous_hom_family_eq_one {f : ℝ → ℝ → Circle}
    (hf_cont : Continuous (fun q : ℝ × ℝ => f q.1 q.2))
    (hf0 : ∀ φ : ℝ, f 0 φ = 1)
    (hfmul : ∀ s a b : ℝ, f s (a + b) = f s a * f s b)
    (hf_pi_sq : ∀ s : ℝ, f s Real.pi ^ 2 = 1) :
    ∀ s φ : ℝ, f s φ = 1 := by
  have hf_pi : ∀ s : ℝ, f s Real.pi = 1 := by
    intro s
    have hcont_pi : Continuous (fun r : ℝ => f r Real.pi) :=
      hf_cont.comp (Continuous.prodMk continuous_id (continuous_const (y := Real.pi)))
    exact eq_one_of_continuousOn_pow_eq_one (g := fun r => f r Real.pi)
      isConnected_univ (Set.mem_univ (0 : ℝ)) hcont_pi.continuousOn
      (hf0 Real.pi) (by omega : 1 ≤ 2) (fun r _ => hf_pi_sq r) s (Set.mem_univ s)
  have hm_ex : ∀ s : ℝ, ∃ m : ℤ, ∀ φ : ℝ,
      (f s φ : ℂ) = Complex.exp (2 * (m : ℂ) * (φ : ℂ) * Complex.I) := by
    intro s
    have hcs : Continuous (fun φ : ℝ => f s φ) :=
      hf_cont.comp (Continuous.prodMk (continuous_const (y := s)) continuous_id)
    exact continuous_hom_real_circle hcs (hfmul s) (hf_pi s)
  let M : ℝ → ℤ := fun s => Classical.choose (hm_ex s)
  have hM : ∀ s φ, (f s φ : ℂ) = Complex.exp (2 * (M s : ℂ) * (φ : ℂ) * Complex.I) :=
    fun s => Classical.choose_spec (hm_ex s)
  have hM0 : M 0 = 0 := by
    have h1 : ∀ φ, (f 0 φ : ℂ) = 1 := fun φ => by rw [hf0 φ, Circle.coe_one]
    by_contra hne
    let φs : ℝ := Real.pi / (2 * |(M 0 : ℝ)|)
    have hpos : (0 : ℝ) < |(M 0 : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hne)
    have hval := hM 0 φs
    rw [h1 φs] at hval
    have hexp : 2 * (M 0 : ℂ) * (φs : ℂ) * Complex.I =
        if 0 < M 0 then (Real.pi : ℂ) * Complex.I else -(Real.pi : ℂ) * Complex.I := by
      simp only [φs]
      split_ifs with hp
      · have habs : |(M 0 : ℝ)| = (M 0 : ℝ) := abs_of_pos (Int.cast_pos.mpr hp)
        rw [habs]; push_cast
        have hm0 : (M 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
        field_simp [hm0]
      · have hneg : (M 0 : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hp) hne)
        have habs : |(M 0 : ℝ)| = -(M 0 : ℝ) := abs_of_neg hneg
        rw [habs]; push_cast
        have hm0 : (M 0 : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hne
        field_simp [hm0]
    rw [hexp] at hval
    split_ifs at hval
    · rw [Complex.exp_pi_mul_I] at hval; norm_num at hval
    · rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I] at hval; norm_num at hval
  have hM_loc : ∀ s₀ : ℝ, ∃ δ > 0, ∀ s : ℝ, |s - s₀| < δ → M s = M s₀ := by
    intro s₀
    have htube : ∀ φ₀ ∈ Set.Icc (0 : ℝ) Real.pi, ∃ δ > 0, ∃ r > 0,
        ∀ s φ, |s - s₀| < δ → |φ - φ₀| < r →
          ‖(f s φ : ℂ) - (f s₀ φ : ℂ)‖ < 2 := by
      intro φ₀ _
      have hf_coe_cont : Continuous (fun q : ℝ × ℝ => (f q.1 q.2 : ℂ)) :=
        continuous_subtype_val.comp hf_cont
      have hc := Metric.continuousAt_iff.mp (hf_coe_cont.continuousAt (x := (s₀, φ₀))) 1 zero_lt_one
      obtain ⟨η, hη, hball⟩ := hc
      refine ⟨η, hη, η, hη, ?_⟩
      intro s φ hs hφ
      have h1 : ‖(f s φ : ℂ) - (f s₀ φ₀ : ℂ)‖ < 1 := by
        have := hball (show dist (s, φ) (s₀, φ₀) < η by
          rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa [Real.dist_eq] using hs,
            by simpa [Real.dist_eq] using hφ⟩)
        simpa [dist_eq_norm] using this
      have h2 : ‖(f s₀ φ : ℂ) - (f s₀ φ₀ : ℂ)‖ < 1 := by
        have := hball (show dist (s₀, φ) (s₀, φ₀) < η by
          rw [Prod.dist_eq, max_lt_iff]; exact ⟨by simpa [Real.dist_eq] using hη,
            by simpa [Real.dist_eq] using hφ⟩)
        simpa [dist_eq_norm] using this
      calc ‖(f s φ : ℂ) - (f s₀ φ : ℂ)‖
          = ‖((f s φ : ℂ) - (f s₀ φ₀ : ℂ)) - ((f s₀ φ : ℂ) - (f s₀ φ₀ : ℂ))‖ := by ring_nf
        _ ≤ ‖(f s φ : ℂ) - (f s₀ φ₀ : ℂ)‖ + ‖(f s₀ φ : ℂ) - (f s₀ φ₀ : ℂ)‖ := norm_sub_le _ _
        _ < 1 + 1 := add_lt_add h1 h2
        _ = 2 := by norm_num
    choose δf hδf rf hrf hclose using htube
    have hcov : Set.Icc (0 : ℝ) Real.pi ⊆
        ⋃ (φ₀ : Set.Icc (0 : ℝ) Real.pi), Metric.ball φ₀.1 (rf φ₀.1 φ₀.2) := by
      intro φ hφ
      exact Set.mem_iUnion.mpr ⟨⟨φ, hφ⟩, Metric.mem_ball_self (hrf φ hφ)⟩
    obtain ⟨tfin, htfin⟩ := isCompact_Icc.elim_finite_subcover
      (fun φ₀ : Set.Icc (0 : ℝ) Real.pi => Metric.ball φ₀.1 (rf φ₀.1 φ₀.2))
      (fun _ => Metric.isOpen_ball) hcov
    have hne_im : (tfin.image (fun φ₀ => δf φ₀.1 φ₀.2)).Nonempty := by
      have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) Real.pi := ⟨le_rfl, Real.pi_pos.le⟩
      have := htfin h0
      simp only [Set.mem_iUnion] at this
      obtain ⟨φ₀, hφ₀, _⟩ := this
      exact ⟨δf φ₀.1 φ₀.2, Finset.mem_image_of_mem _ hφ₀⟩
    let δmin : ℝ := (tfin.image (fun φ₀ => δf φ₀.1 φ₀.2)).min' hne_im
    have hδmin_pos : 0 < δmin := by
      have hmem := Finset.min'_mem (tfin.image (fun φ₀ => δf φ₀.1 φ₀.2)) hne_im
      rcases Finset.mem_image.mp hmem with ⟨φ₀, _, hEq⟩
      dsimp only [δmin]
      rw [← hEq]
      exact hδf φ₀.1 φ₀.2
    refine ⟨δmin, hδmin_pos, ?_⟩
    intro s hs
    by_contra hne
    let d : ℤ := M s - M s₀
    have hd_ne : d ≠ 0 := sub_ne_zero.mpr hne
    have hd_pos : (0 : ℝ) < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd_ne)
    have hd_ge : (1 : ℝ) ≤ |(d : ℝ)| := by exact_mod_cast Int.one_le_abs hd_ne
    let φs : ℝ := Real.pi / (2 * |(d : ℝ)|)
    have hφs_mem : φs ∈ Set.Icc (0 : ℝ) Real.pi := by
      constructor
      · positivity
      · exact div_le_self Real.pi_pos.le (by linarith)
    have hcov_mem := htfin hφs_mem
    simp only [Set.mem_iUnion] at hcov_mem
    obtain ⟨φ₀, hφ₀_in, hball_mem⟩ := hcov_mem
    have hs_lt : |s - s₀| < δf φ₀.1 φ₀.2 :=
      lt_of_lt_of_le hs (Finset.min'_le _ _ (Finset.mem_image_of_mem _ hφ₀_in))
    have hφ_lt : |φs - φ₀.1| < rf φ₀.1 φ₀.2 := by
      simpa [Metric.mem_ball, Real.dist_eq] using hball_mem
    have hlt2 := hclose φ₀.1 φ₀.2 s φs hs_lt hφ_lt
    have hratio : (f s φs : ℂ) = -(f s₀ φs : ℂ) := by
      rw [hM s φs, hM s₀ φs]
      have hdiff : 2 * (M s : ℂ) * (φs : ℂ) * Complex.I =
          2 * (M s₀ : ℂ) * (φs : ℂ) * Complex.I + 2 * (d : ℂ) * (φs : ℂ) * Complex.I := by
        simp only [d]; push_cast; ring
      rw [hdiff, Complex.exp_add]
      have hpi_d : Complex.exp (2 * (d : ℂ) * (φs : ℂ) * Complex.I) = -1 := by
        have harg : 2 * (d : ℂ) * (φs : ℂ) * Complex.I =
            if 0 < d then (Real.pi : ℂ) * Complex.I else -(Real.pi : ℂ) * Complex.I := by
          simp only [φs]
          split_ifs with hp
          · have habs : |(d : ℝ)| = (d : ℝ) := abs_of_pos (Int.cast_pos.mpr hp)
            rw [habs]; push_cast
            have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
            field_simp [hd0]
          · have hneg : (d : ℝ) < 0 := Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hp) hd_ne)
            have habs : |(d : ℝ)| = -(d : ℝ) := abs_of_neg hneg
            rw [habs]; push_cast
            have hd0 : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd_ne
            field_simp [hd0]
        rw [harg]
        split_ifs
        · exact Complex.exp_pi_mul_I
        · rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
      rw [hpi_d, mul_neg_one]
    rw [hratio] at hlt2
    have hnorm2 : ‖-(f s₀ φs : ℂ) - (f s₀ φs : ℂ)‖ = 2 := by
      have : -(f s₀ φs : ℂ) - (f s₀ φs : ℂ) = (-2 : ℂ) * (f s₀ φs : ℂ) := by ring
      rw [this, norm_mul, Circle.norm_coe, mul_one]
      norm_num
    linarith
  have hM_eq_zero : ∀ s : ℝ, M s = 0 := by
    let S : Set ℝ := {s : ℝ | M s = 0}
    have hopen : IsOpen S := by
      rw [Metric.isOpen_iff]
      intro s₀ hs₀
      obtain ⟨δ, hδ, hloc⟩ := hM_loc s₀
      exact ⟨δ, hδ, fun s hs =>
        (hloc s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).trans hs₀⟩
    have hclosed : IsClosed S := by
      rw [← isOpen_compl_iff, Metric.isOpen_iff]
      intro s₀ hs₀
      obtain ⟨δ, hδ, hloc⟩ := hM_loc s₀
      exact ⟨δ, hδ, fun s hs h0 =>
        hs₀ ((hloc s (by simpa [Metric.mem_ball, Real.dist_eq] using hs)).symm.trans h0)⟩
    have huniv : S = Set.univ :=
      (isClopen_iff.mp ⟨hclosed, hopen⟩).resolve_left (Set.Nonempty.ne_empty ⟨0, hM0⟩)
    intro s
    have : s ∈ S := by rw [huniv]; trivial
    exact this
  intro s φ
  apply Subtype.ext
  rw [hM s φ, hM_eq_zero s]
  simp

/-! ### Section 3: Zero-winding loops commute with constant torus loops -/

section TorusComm

variable {n : ℕ} (hn : 2 ≤ n) {E : Type} [Group E] [TopologicalSpace E]
  {ι : Circle →* E} {p : E →* LoopGroup n} (hE : IsTopologicalCentralExtension ι p)

private lemma commLift_expT_uLoop_eq_one (α : C(Circle, ℝ)) (θ : ℝ) :
    commLift hE (expT hn α) (uLoop hn θ) = 1 := by
  let αs : ℝ → C(Circle, ℝ) := fun s => ⟨fun t => s * α t, continuous_const.mul α.continuous⟩
  have hα0 : αs 0 = 0 := by ext t; change 0 * α t = 0; rw [zero_mul]
  have hα1 : αs 1 = α := by ext t; change 1 * α t = α t; rw [one_mul]
  have hcomm : ∀ (s φ : ℝ), expT hn (αs s) * uLoop hn φ = uLoop hn φ * expT hn (αs s) := by
    intro s φ
    rw [← expT_const hn φ]
    exact expT_comm hn _ _
  have hexp_s : Continuous (fun q : ℝ × ℝ => expT hn (αs q.1)) := by
    have h : Continuous (fun p : (ℝ × ℝ) × Circle => uMat hn (p.1.1 * α p.2)) :=
      (continuous_uMat hn).comp
        ((continuous_fst.comp continuous_fst).mul (α.continuous.comp continuous_snd))
    exact (ContinuousMap.curry ⟨_, h⟩).continuous
  have hf_cont : Continuous (fun q : ℝ × ℝ => commCircle hE (hcomm q.1 q.2)) :=
    continuous_commCircle hE hexp_s ((continuous_uLoop hn).comp continuous_snd)
      (fun q => hcomm q.1 q.2)
  have hf0 : ∀ φ : ℝ, commCircle hE (hcomm 0 φ) = 1 := by
    intro φ
    rw [commCircle_eq_one_iff, hα0, expT_zero, commLift_one_left]
  have hfmul : ∀ s a b : ℝ,
      commCircle hE (hcomm s (a + b)) =
        commCircle hE (hcomm s a) * commCircle hE (hcomm s b) := by
    intro s a b
    apply hE.2.2.1.injective
    rw [map_mul, ι_commCircle, ι_commCircle, ι_commCircle, uLoop_add,
      commLift_mul_right_general hE (hcomm s b)]
  have hf_pi_sq : ∀ s : ℝ, commCircle hE (hcomm s Real.pi) ^ 2 = 1 := by
    intro s
    have hsq : commCircle hE (hcomm s Real.pi) ^ 2 =
        commCircle hE (hcomm s Real.pi) * commCircle hE (hcomm s Real.pi) := sq _
    rw [hsq, ← commCircle_mul_right hE (hcomm s Real.pi) (hcomm s Real.pi)
      (by rw [uLoop_pi_sq]; simp)]
    rw [commCircle_eq_one_iff, uLoop_pi_sq, commLift_one_right]
  have h1 : commCircle hE (hcomm 1 θ) = 1 :=
    continuous_hom_family_eq_one (f := fun s φ => commCircle hE (hcomm s φ))
      hf_cont hf0 hfmul hf_pi_sq 1 θ
  have h1' := (commCircle_eq_one_iff hE (hcomm 1 θ)).mp h1
  rwa [hα1] at h1'

end TorusComm

/-! ### Section 4: Disjoint arc construction and proof that `[γ, u_θ]_E = 1` -/


/-- Piecewise-linear bump on `[a, b]` with plateau `[a', b']` (`a < a' < b' < b`). -/
private noncomputable def trap (a a' b' b y : ℝ) : ℝ :=
  if y ≤ a then 0
  else if y ≤ a' then (y - a) / (a' - a)
  else if y ≤ b' then 1
  else if y ≤ b then (b - y) / (b - b')
  else 0

private lemma continuous_trap {a a' b' b : ℝ} (h1 : a < a') (h2 : a' < b') (h3 : b' < b) :
    Continuous (trap a a' b' b) := by
  unfold trap
  apply Continuous.if_le continuous_const _ continuous_id continuous_const
  · intro y hy; change y = a at hy; rw [hy]
    split_ifs <;> first | (rw [sub_self, zero_div]) | linarith
  · apply Continuous.if_le ((continuous_id.sub continuous_const).div_const _) _
      continuous_id continuous_const
    · intro y hy; change y = a' at hy; dsimp only [Pi.sub_apply, id_eq]; rw [hy]
      have hne : a' - a ≠ 0 := sub_ne_zero.mpr (ne_of_gt h1)
      split_ifs <;> first | (exact div_self hne) | linarith
    · apply Continuous.if_le continuous_const _ continuous_id continuous_const
      · intro y hy; change y = b' at hy; rw [hy]
        have hne : b - b' ≠ 0 := sub_ne_zero.mpr (ne_of_gt h3)
        split_ifs <;> first | (exact (div_self hne).symm) | linarith
      · apply Continuous.if_le ((continuous_const.sub continuous_id).div_const _) continuous_const
          continuous_id continuous_const
        intro y hy; change y = b at hy; dsimp only [Pi.sub_apply, id_eq]
        rw [hy, sub_self, zero_div]

private lemma trap_nonneg {a a' b' b : ℝ} (h1 : a < a') (_h2 : a' < b') (h3 : b' < b) (y : ℝ) :
    0 ≤ trap a a' b' b y := by
  unfold trap
  split_ifs
  · exact le_rfl
  · exact div_nonneg (by linarith) (by linarith)
  · exact zero_le_one
  · exact div_nonneg (by linarith) (by linarith)
  · exact le_rfl

private lemma trap_le_one {a a' b' b : ℝ} (h1 : a < a') (_h2 : a' < b') (h3 : b' < b) (y : ℝ) :
    trap a a' b' b y ≤ 1 := by
  unfold trap
  split_ifs
  · exact zero_le_one
  · rw [div_le_one (by linarith)]; linarith
  · exact le_rfl
  · rw [div_le_one (by linarith)]; linarith
  · exact zero_le_one

private lemma trap_eq_zero_of_not_mem {a a' b' b y : ℝ} (_h1 : a < a') (h2 : a' < b') (h3 : b' < b)
    (hy : y ≤ a ∨ b ≤ y) : trap a a' b' b y = 0 := by
  unfold trap
  rcases hy with hle | hge
  · exact if_pos hle
  · split_ifs with c1 c2 c3 c4
    · rfl
    · linarith
    · linarith
    · have : y = b := le_antisymm c4 hge
      rw [this, sub_self, zero_div]
    · rfl

private lemma trap_eq_one_of_mem {a a' b' b y : ℝ} (h1 : a < a') (_h2 : a' < b') (_h3 : b' < b)
    (hlo : a' ≤ y) (hhi : y ≤ b') : trap a a' b' b y = 1 := by
  unfold trap
  split_ifs with c1 c2
  · linarith
  · have : y = a' := le_antisymm c2 hlo
    rw [this, div_self (sub_ne_zero.mpr (ne_of_gt h1))]
  · rfl

/-- Lift a continuous function supported in `[a, b] ⊂ (0, 1)` to the first quadrant of `Circle`. -/
private noncomputable def liftArc {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    (f : ℝ → ℝ) (hf : Continuous f) (hsupp : ∀ y, y ≤ a ∨ b ≤ y → f y = 0) : C(Circle, ℝ) :=
  ⟨fun t => if 0 ≤ (t : ℂ).re then f (t : ℂ).im else 0, by
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases hre : 0 < (t₀ : ℂ).re
    · have hev : (fun t : Circle => if 0 ≤ (t : ℂ).re then f (t : ℂ).im else 0) =ᶠ[𝓝 t₀]
          (fun t : Circle => f (t : ℂ).im) := by
        have hopen : IsOpen {t : Circle | 0 < (t : ℂ).re} :=
          isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
        filter_upwards [hopen.mem_nhds hre] with t ht
        exact if_pos (le_of_lt ht)
      exact (hf.comp (Complex.continuous_im.comp continuous_subtype_val)).continuousAt.congr
        hev.symm
    · by_cases hneg : (t₀ : ℂ).re < 0
      · have hev : (fun t : Circle => if 0 ≤ (t : ℂ).re then f (t : ℂ).im else 0) =ᶠ[𝓝 t₀]
            (fun _ => (0 : ℝ)) := by
          have hopen : IsOpen {t : Circle | (t : ℂ).re < 0} :=
            isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
          filter_upwards [hopen.mem_nhds hneg] with t ht
          exact if_neg (not_le.mpr ht)
        exact continuousAt_const.congr hev.symm
      · have hre0 : (t₀ : ℂ).re = 0 := le_antisymm (not_lt.mp hre) (not_lt.mp hneg)
        have hsq : (t₀ : ℂ).re ^ 2 + (t₀ : ℂ).im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq (t₀ : ℂ)
          rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
          nlinarith
        rw [hre0] at hsq
        have him_abs : |(t₀ : ℂ).im| = 1 := by
          have : (t₀ : ℂ).im ^ 2 = 1 := by linarith
          have := sq_eq_one_iff.mp this
          rcases this with h | h <;> simp [h]
        have hgt : b < |(t₀ : ℂ).im| := by linarith
        have hopen : IsOpen {t : Circle | b < |(t : ℂ).im|} :=
          isOpen_lt continuous_const
            ((Complex.continuous_im.comp continuous_subtype_val).abs)
        have hev : (fun t : Circle => if 0 ≤ (t : ℂ).re then f (t : ℂ).im else 0) =ᶠ[𝓝 t₀]
            (fun _ => (0 : ℝ)) := by
          filter_upwards [hopen.mem_nhds hgt] with t ht
          split_ifs
          · apply hsupp
            rcases le_or_gt 0 (t : ℂ).im with hp | hn'
            · right; rw [abs_of_nonneg hp] at ht; linarith
            · left; linarith
          · rfl
        exact continuousAt_const.congr hev.symm⟩

private lemma liftArc_zero_outside {a b : ℝ} (ha : 0 < a) (hb : b < 1)
    {f : ℝ → ℝ} (hf : Continuous f) (hsupp : ∀ y, y ≤ a ∨ b ≤ y → f y = 0)
    (t : Circle) (ht : ¬ (0 ≤ (t : ℂ).re ∧ a < (t : ℂ).im ∧ (t : ℂ).im < b)) :
    liftArc ha hb f hf hsupp t = 0 := by
  change (if 0 ≤ (t : ℂ).re then f (t : ℂ).im else 0) = 0
  split_ifs with hre
  · apply hsupp
    by_contra h
    push Not at h
    exact ht ⟨hre, h.1, h.2⟩
  · rfl

section ArcHelpers

variable {n : ℕ} (hn : 2 ≤ n)

/-- Winding-1 loop supported on the first-quadrant arc `t.im ∈ [a, b]` (`0 < a < b < 1`). -/
private noncomputable def arcWindLoop {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    LoopGroup n :=
  ⟨fun t =>
    if 0 ≤ (t : ℂ).re then
      uMat hn (2 * Real.pi * (if (t : ℂ).im ≤ a then 0
        else if (t : ℂ).im ≤ b then ((t : ℂ).im - a) / (b - a) else 1))
    else 1, by
    -- Rewrite as uMat ∘ ramp where ramp jumps by 2π only at im=b, but uMat(2π)=1=uMat(0)!
    have hcont_im : Continuous (fun y : ℝ =>
        uMat hn (2 * Real.pi * (if y ≤ a then 0 else if y ≤ b then (y - a) / (b - a) else 1))) := by
      apply (continuous_uMat hn).comp
      apply continuous_const.mul
      apply Continuous.if_le continuous_const _ continuous_id continuous_const
      · intro y hy; change y = a at hy; rw [hy]
        split_ifs <;> first | (rw [sub_self, zero_div]) | linarith
      · apply Continuous.if_le ((continuous_id.sub continuous_const).div_const _) continuous_const
          continuous_id continuous_const
        intro y hy; change y = b at hy; dsimp only [Pi.sub_apply, id_eq]
        rw [hy, div_self (sub_ne_zero.mpr (ne_of_gt hab))]
    have hu2pi : uMat hn (2 * Real.pi * 1) = 1 := by
      rw [mul_one]
      have : uMat hn (Real.pi + Real.pi) = 1 := by rw [uMat_add, uMat_pi_sq]
      simpa [two_mul] using this
    rw [continuous_iff_continuousAt]
    intro t₀
    by_cases hre : 0 < (t₀ : ℂ).re
    · have hopen : IsOpen {t : Circle | 0 < (t : ℂ).re} :=
        isOpen_lt continuous_const (Complex.continuous_re.comp continuous_subtype_val)
      have hev : (fun t : Circle => if 0 ≤ (t : ℂ).re then
          uMat hn (2 * Real.pi * (if (t : ℂ).im ≤ a then 0
            else if (t : ℂ).im ≤ b then ((t : ℂ).im - a) / (b - a) else 1)) else 1) =ᶠ[𝓝 t₀]
          (fun t : Circle => uMat hn (2 * Real.pi * (if (t : ℂ).im ≤ a then 0
            else if (t : ℂ).im ≤ b then ((t : ℂ).im - a) / (b - a) else 1))) := by
        filter_upwards [hopen.mem_nhds hre] with t ht
        exact if_pos (le_of_lt ht)
      exact (hcont_im.comp (Complex.continuous_im.comp continuous_subtype_val)).continuousAt.congr
        hev.symm
    · by_cases hneg : (t₀ : ℂ).re < 0
      · have hopen : IsOpen {t : Circle | (t : ℂ).re < 0} :=
          isOpen_lt (Complex.continuous_re.comp continuous_subtype_val) continuous_const
        have hev : (fun t : Circle => if 0 ≤ (t : ℂ).re then
            uMat hn (2 * Real.pi * (if (t : ℂ).im ≤ a then 0
              else if (t : ℂ).im ≤ b then ((t : ℂ).im - a) / (b - a) else 1)) else 1) =ᶠ[𝓝 t₀]
            (fun _ => (1 : SU n)) := by
          filter_upwards [hopen.mem_nhds hneg] with t ht
          exact if_neg (not_le.mpr ht)
        exact continuousAt_const.congr hev.symm
      · have hre0 : (t₀ : ℂ).re = 0 := le_antisymm (not_lt.mp hre) (not_lt.mp hneg)
        have hsq : (t₀ : ℂ).re ^ 2 + (t₀ : ℂ).im ^ 2 = 1 := by
          have := Complex.normSq_eq_norm_sq (t₀ : ℂ)
          rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
          nlinarith
        rw [hre0] at hsq
        have him_abs : |(t₀ : ℂ).im| = 1 := by
          have : (t₀ : ℂ).im ^ 2 = 1 := by linarith
          rcases sq_eq_one_iff.mp this with h | h <;> simp [h]
        have hopen : IsOpen {t : Circle | b < |(t : ℂ).im|} :=
          isOpen_lt continuous_const ((Complex.continuous_im.comp continuous_subtype_val).abs)
        have hev : (fun t : Circle => if 0 ≤ (t : ℂ).re then
            uMat hn (2 * Real.pi * (if (t : ℂ).im ≤ a then 0
              else if (t : ℂ).im ≤ b then ((t : ℂ).im - a) / (b - a) else 1)) else 1) =ᶠ[𝓝 t₀]
            (fun _ => (1 : SU n)) := by
          filter_upwards [hopen.mem_nhds (by linarith : b < |(t₀ : ℂ).im|)] with t ht
          split_ifs with c0 c1 c2
          · rw [mul_zero, uMat_zero]
          · exfalso
            rcases le_or_gt 0 (t : ℂ).im with hp | hn'
            · rw [abs_of_nonneg hp] at ht; linarith
            · linarith
          · exact hu2pi
          · rfl
        exact continuousAt_const.congr hev.symm⟩

private lemma arcWindLoop_one_outside {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1)
    (t : Circle) (ht : ¬ (0 ≤ (t : ℂ).re ∧ a < (t : ℂ).im ∧ (t : ℂ).im < b)) :
    arcWindLoop hn ha hab hb t = 1 := by
  have hu2pi : uMat hn (2 * Real.pi * 1) = 1 := by
    rw [mul_one]
    have : uMat hn (Real.pi + Real.pi) = 1 := by rw [uMat_add, uMat_pi_sq]
    simpa [two_mul] using this
  change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1) = 1
  split_ifs with hre h1 h2
  · rw [mul_zero, uMat_zero]
  · by_cases hlt : (t : ℂ).im < b
    · exfalso; exact ht ⟨hre, not_le.mp h1, hlt⟩
    · have heq : (t : ℂ).im = b := le_antisymm h2 (not_lt.mp hlt)
      rw [heq, div_self (sub_ne_zero.mpr (ne_of_gt hab)), hu2pi]
  · exact hu2pi
  · rfl

private lemma arcWindLoop_mul_gammaInv_eq_expT {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 1) :
    ∃ α : C(Circle, ℝ), arcWindLoop hn ha hab hb * stdGammaInv hn = expT hn α := by
  let ramp : ℝ → ℝ := fun y =>
    if y ≤ a then 0 else if y ≤ b then 2 * Real.pi * ((y - a) / (b - a)) else 2 * Real.pi
  have hramp_cont : Continuous ramp := by
    unfold ramp
    apply Continuous.if_le continuous_const _ continuous_id continuous_const
    · intro y hy; change y = a at hy; rw [hy]
      split_ifs <;> first | (rw [sub_self, zero_div, mul_zero]) | linarith
    · apply Continuous.if_le
        (continuous_const.mul ((continuous_id.sub continuous_const).div_const _))
        continuous_const continuous_id continuous_const
      intro y hy; change y = b at hy; dsimp only [Pi.mul_apply, Pi.sub_apply, id_eq]
      rw [hy, div_self (sub_ne_zero.mpr (ne_of_gt hab)), mul_one]
  let αfun : Circle → ℝ := fun t =>
    if 0 ≤ (t : ℂ).re then ramp (t : ℂ).im - Real.arcsin (t : ℂ).im
    else Real.pi + Real.arcsin (t : ℂ).im
  have hα_cont : Continuous αfun := by
    apply Continuous.if_le
    · exact (hramp_cont.comp (Complex.continuous_im.comp continuous_subtype_val)).sub
        (Real.continuous_arcsin.comp (Complex.continuous_im.comp continuous_subtype_val))
    · exact continuous_const.add
        (Real.continuous_arcsin.comp (Complex.continuous_im.comp continuous_subtype_val))
    · exact continuous_const
    · exact Complex.continuous_re.comp continuous_subtype_val
    · intro t ht
      have hre0 : (t : ℂ).re = 0 := ht.symm
      have hsq : (t : ℂ).re ^ 2 + (t : ℂ).im ^ 2 = 1 := by
        have := Complex.normSq_eq_norm_sq (t : ℂ)
        rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
        nlinarith
      rw [hre0] at hsq
      have him : (t : ℂ).im = 1 ∨ (t : ℂ).im = -1 := sq_eq_one_iff.mp (by linarith)
      rcases him with h1 | hm1
      · rw [h1, Real.arcsin_one]
        have hr : ramp 1 = 2 * Real.pi := by
          unfold ramp; split_ifs <;> linarith
        rw [hr]; ring
      · rw [hm1, Real.arcsin_neg, Real.arcsin_one]
        have hr : ramp (-1) = 0 := by
          unfold ramp; split_ifs <;> linarith
        rw [hr]; ring
  refine ⟨⟨αfun, hα_cont⟩, ?_⟩
  apply ContinuousMap.ext; intro t
  apply Subtype.ext
  change (arcWindLoop hn ha hab hb t).1 * (stdGammaInv hn t).1 = (uMat hn (αfun t)).1
  have hsq : (t : ℂ).re ^ 2 + (t : ℂ).im ^ 2 = 1 := by
    have := Complex.normSq_eq_norm_sq (t : ℂ)
    rw [Circle.norm_coe, one_pow, Complex.normSq_apply] at this
    nlinarith
  have hcos : Real.cos (Real.arcsin (t : ℂ).im) = |(t : ℂ).re| := by
    rw [Real.cos_arcsin]
    have : 1 - (t : ℂ).im ^ 2 = (t : ℂ).re ^ 2 := by linarith
    rw [this, Real.sqrt_sq_eq_abs]
  have hsin : Real.sin (Real.arcsin (t : ℂ).im) = (t : ℂ).im := by
    apply Real.sin_arcsin
    · nlinarith [sq_nonneg (t : ℂ).re]
    · nlinarith [sq_nonneg (t : ℂ).re]
  have hexp_star_pos (hre : 0 ≤ (t : ℂ).re) :
      Complex.exp ((-(Real.arcsin (t : ℂ).im) : ℂ) * Complex.I) = star (t : ℂ) := by
    rw [← Complex.ofReal_neg, Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg,
      hcos, abs_of_nonneg hre, hsin]
    apply Complex.ext <;> simp
  have hexp_star_neg (hre : (t : ℂ).re < 0) :
      Complex.exp (((Real.pi + Real.arcsin (t : ℂ).im : ℝ) : ℂ) * Complex.I) = star (t : ℂ) := by
    rw [add_comm Real.pi, Complex.exp_ofReal_mul_I, Real.cos_add_pi, Real.sin_add_pi,
      hcos, abs_of_neg hre, hsin]
    apply Complex.ext <;> simp
  rw [stdGammaInv_val, uMat_val]
  by_cases hre : 0 ≤ (t : ℂ).re
  · have hloop : (arcWindLoop hn ha hab hb t).1 = (uMat hn (ramp (t : ℂ).im)).1 := by
      change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1).1 = _
      rw [if_pos hre]
      congr 2
      unfold ramp
      split_ifs <;> ring
    rw [hloop, uMat_val, block2_mul hn]
    have hαt : αfun t = ramp (t : ℂ).im - Real.arcsin (t : ℂ).im := if_pos hre
    rw [hαt]
    have h1 : Complex.exp ((ramp (t : ℂ).im : ℂ) * Complex.I) * star (t : ℂ) =
        Complex.exp (((ramp (t : ℂ).im - Real.arcsin (t : ℂ).im : ℝ) : ℂ) * Complex.I) := by
      rw [← hexp_star_pos hre, ← Complex.exp_add]
      congr 1; push_cast; ring
    have h2 : Complex.exp (-(ramp (t : ℂ).im : ℂ) * Complex.I) * (t : ℂ) =
        Complex.exp (-((ramp (t : ℂ).im - Real.arcsin (t : ℂ).im : ℝ) : ℂ) * Complex.I) := by
      have hs := congrArg star h1
      rw [star_mul', star_star] at hs
      simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I] at hs
      have hL : Complex.exp (-(ramp (t : ℂ).im : ℂ) * Complex.I) * (t : ℂ) =
          Complex.exp ((ramp (t : ℂ).im : ℂ) * -Complex.I) * (t : ℂ) := by
        congr 1; congr 1; ring
      have hR : Complex.exp (-((ramp (t : ℂ).im - Real.arcsin (t : ℂ).im : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((ramp (t : ℂ).im - Real.arcsin (t : ℂ).im : ℝ) : ℂ) * -Complex.I) := by
        congr 1; ring
      rw [hL, hR]; exact hs
    simp only [mul_zero, zero_mul, add_zero, zero_add, h1, h2]
  · have hneg : (t : ℂ).re < 0 := not_le.mp hre
    have hloop : (arcWindLoop hn ha hab hb t).1 = 1 := by
      change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1).1 = 1
      rw [if_neg hre]; rfl
    rw [hloop, one_mul]
    have hαt : αfun t = Real.pi + Real.arcsin (t : ℂ).im := if_neg hre
    rw [hαt, hexp_star_neg hneg]
    have h2 :
        Complex.exp (-((Real.pi + Real.arcsin (t : ℂ).im : ℝ) : ℂ) * Complex.I) = (t : ℂ) := by
      have hs := congrArg star (hexp_star_neg hneg)
      rw [star_star] at hs
      simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
        Complex.conj_I] at hs
      have hL : Complex.exp (-((Real.pi + Real.arcsin (t : ℂ).im : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((Real.pi + Real.arcsin (t : ℂ).im : ℝ) : ℂ) * -Complex.I) := by
        congr 1; ring
      rw [hL]; exact hs
    rw [h2]

/-- `arcWindLoop^2` is a single commutator `[p, q⁻¹]` of loops supported on `[a', b'] ⊃ [a, b]`. -/
private lemma arcWindLoop_sq_commutator {a' a b b' : ℝ}
    (ha' : 0 < a') (h1 : a' < a) (h2 : a < b) (h3 : b < b') (hb' : b' < 1) :
    ∃ (pLoop qLoop : LoopGroup n),
      (∀ t : Circle, ¬ (0 ≤ (t : ℂ).re ∧ a' < (t : ℂ).im ∧ (t : ℂ).im < b') →
        pLoop t = 1 ∧ qLoop t = 1) ∧
      ∀ t : Circle,
        (arcWindLoop hn (lt_trans ha' h1) h2 (lt_trans h3 hb') *
          arcWindLoop hn (lt_trans ha' h1) h2 (lt_trans h3 hb')) t =
          pLoop t * qLoop t * (pLoop t)⁻¹ * (qLoop t)⁻¹ := by
  let qBase := arcWindLoop hn (lt_trans ha' h1) h2 (lt_trans h3 hb')
  let qLoop : LoopGroup n := ⟨fun t => (qBase t)⁻¹, continuous_su_inv.comp qBase.continuous⟩
  let bump : C(Circle, ℝ) :=
    liftArc ha' hb' (fun y => (Real.pi / 2) * trap a' a b b' y)
      (continuous_const.mul (continuous_trap h1 h2 h3))
      (fun y hy => by rw [trap_eq_zero_of_not_mem h1 h2 h3 hy, mul_zero])
  let pLoop : LoopGroup n := (wMap hn).comp bump
  refine ⟨pLoop, qLoop, ?_, ?_⟩
  · intro t ht
    constructor
    · change wMat hn (bump t) = 1
      rw [liftArc_zero_outside ha' hb' _ _ t ht, wMat_zero]
    · change (qBase t)⁻¹ = 1
      have ht' : ¬ (0 ≤ (t : ℂ).re ∧ a < (t : ℂ).im ∧ (t : ℂ).im < b) :=
        fun ⟨hre, hlo, hhi⟩ => ht ⟨hre, lt_trans h1 hlo, lt_trans hhi h3⟩
      rw [arcWindLoop_one_outside hn _ _ _ t ht', inv_one]
  · intro t
    by_cases ht : 0 ≤ (t : ℂ).re ∧ a < (t : ℂ).im ∧ (t : ℂ).im < b
    · have hpt : pLoop t = wMat hn (Real.pi / 2) := by
        change wMat hn (if 0 ≤ (t : ℂ).re then (Real.pi / 2) * trap a' a b b' (t : ℂ).im else 0) = _
        rw [if_pos ht.1, trap_eq_one_of_mem h1 h2 h3 ht.2.1.le ht.2.2.le, mul_one]
      let θ : ℝ := 2 * Real.pi * (((t : ℂ).im - a) / (b - a))
      have hqt_base : qBase t = uMat hn θ := by
        change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1) = uMat hn θ
        rw [if_pos ht.1, if_neg (not_le.mpr ht.2.1), if_pos ht.2.2.le]
      have hqt : qLoop t = uMat hn (-θ) := by
        change (qBase t)⁻¹ = uMat hn (-θ)
        rw [hqt_base, uMat_neg]
      rw [hpt, hqt, wMat_pi_div_two_conj_uMat]
      change qBase t * qBase t = uMat hn (2 * θ)
      rw [hqt_base, ← uMat_add, two_mul]
    · have hq1 : qBase t = 1 := arcWindLoop_one_outside hn _ _ _ t ht
      have hql1 : qLoop t = 1 := by change (qBase t)⁻¹ = 1; rw [hq1, inv_one]
      change qBase t * qBase t = _
      rw [hq1, hql1]
      simp

end ArcHelpers

section TorusComm2

variable {n : ℕ} (hn : 2 ≤ n) {E : Type} [Group E] [TopologicalSpace E]
  {ι : Circle →* E} {p : E →* LoopGroup n} (hE : IsTopologicalCentralExtension ι p)

private lemma exists_arc_pair {m : ℤ}
    (hm : ∀ φ : ℝ, (commCircle hE (stdGammaInv_comm_uLoop hn φ) : ℂ) =
      Complex.exp (2 * (m : ℂ) * (φ : ℂ) * Complex.I))
    (L R : ℝ) (hL : 0 < L) (hLR : L < R) (hR : R < 1) :
    ∃ (Φ ψ : C(Circle, ℝ)),
      (∀ t : Circle, 0 ≤ Φ t ∧ Φ t ≤ 2 * Real.pi) ∧
      (∀ t : Circle, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t : Circle, ¬ (0 ≤ (t : ℂ).re ∧ L < (t : ℂ).im ∧ (t : ℂ).im < R) →
        Φ t = 0 ∧ ψ t = 0) ∧
      (∀ (η : C(Circle, ℝ)),
        (∀ t : Circle, 0 ≤ (t : ℂ).re ∧ L < (t : ℂ).im ∧ (t : ℂ).im < R → η t = 0) →
        commCircle hE (expT_comm hn ((2 : ℕ) • Φ) η) = 1) ∧
      (∀ φ : ℝ, (commCircle hE (expT_comm hn ((2 : ℕ) • Φ) (φ • ψ)) : ℂ) =
        Complex.exp (-4 * (m : ℂ) * (φ : ℂ) * Complex.I)) := by
  let cT : C(Circle, ℝ) → C(Circle, ℝ) → Circle :=
    fun φ ψ => commCircle hE (expT_comm hn φ ψ)
  change ∃ (Φ ψ : C(Circle, ℝ)),
      (∀ t : Circle, 0 ≤ Φ t ∧ Φ t ≤ 2 * Real.pi) ∧
      (∀ t : Circle, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
      (∀ t : Circle, ¬ (0 ≤ (t : ℂ).re ∧ L < (t : ℂ).im ∧ (t : ℂ).im < R) →
        Φ t = 0 ∧ ψ t = 0) ∧
      (∀ (η : C(Circle, ℝ)),
        (∀ t : Circle, 0 ≤ (t : ℂ).re ∧ L < (t : ℂ).im ∧ (t : ℂ).im < R → η t = 0) →
        cT ((2 : ℕ) • Φ) η = 1) ∧
      (∀ φ : ℝ, (cT ((2 : ℕ) • Φ) (φ • ψ) : ℂ) =
        Complex.exp (-4 * (m : ℂ) * (φ : ℂ) * Complex.I))
  let W := R - L
  have hW : 0 < W := sub_pos.mpr hLR
  -- Sub-intervals inside (L, R):
  -- J  = [L + 0.02W, L + 0.28W]  (support of ψ)
  -- I+ = [L + 0.05W, L + 0.25W]  (support of p, q; ψ ≡ 1 on I+)
  -- I  = [L + 0.10W, L + 0.20W]  (Φ rises 0 -> 2π)
  -- I' = [L + 0.70W, L + 0.80W]  (Φ falls 2π -> 0)
  -- I'+ = [L + 0.65W, L + 0.85W] (support of p', q'; disjoint from J)
  let j0 := L + (2 / 100 : ℝ) * W
  let a' := L + (5 / 100 : ℝ) * W
  let a  := L + (10 / 100 : ℝ) * W
  let b  := L + (20 / 100 : ℝ) * W
  let b' := L + (25 / 100 : ℝ) * W
  let j1 := L + (28 / 100 : ℝ) * W
  let c' := L + (65 / 100 : ℝ) * W
  let c  := L + (70 / 100 : ℝ) * W
  let d  := L + (80 / 100 : ℝ) * W
  let d' := L + (85 / 100 : ℝ) * W
  have hj0 : L < j0 := by simp [j0]; linarith
  have ha' : j0 < a' := by simp [j0, a']; linarith
  have ha  : a' < a := by simp [a', a]; linarith
  have hb  : a < b := by simp [a, b]; linarith
  have hb' : b < b' := by simp [b, b']; linarith
  have hj1 : b' < j1 := by simp [b', j1]; linarith
  have hc' : j1 < c' := by simp [j1, c']; linarith
  have hc  : c' < c := by simp [c', c]; linarith
  have hd  : c < d := by simp [c, d]; linarith
  have hd' : d < d' := by simp [d, d']; linarith
  have hd'R : d' < R := by simp [d', W]; linarith
  let Φ : C(Circle, ℝ) :=
    liftArc (lt_trans hL (by linarith : L < a)) (by linarith : d < 1)
      (fun y => 2 * Real.pi * trap a b c d y)
      (continuous_const.mul (continuous_trap hb (by linarith) hd))
      (fun y hy => by rw [trap_eq_zero_of_not_mem hb (by linarith) hd hy, mul_zero])
  let ψ : C(Circle, ℝ) :=
    liftArc (lt_trans hL hj0) (by linarith : j1 < 1)
      (trap j0 a' b' j1)
      (continuous_trap ha' (by linarith) hj1)
      (fun y hy => trap_eq_zero_of_not_mem ha' (by linarith) hj1 hy)
  -- Decomposition expT (2 • Φ) = q1^2 * q2^{-2}
  let q1 := arcWindLoop hn (by linarith : 0 < a) hb (by linarith : b < 1)
  let q2 := arcWindLoop hn (by linarith : 0 < c) hd (by linarith : d < 1)
  let q2inv : LoopGroup n := ⟨fun t => (q2 t)⁻¹, continuous_su_inv.comp q2.continuous⟩
  have hdecomp : expT hn ((2 : ℕ) • Φ) = (q1 * q1) * (q2inv * q2inv) := by
    apply ContinuousMap.ext; intro t
    have h2pi : uMat hn (2 * Real.pi) = 1 := by
      have : uMat hn (Real.pi + Real.pi) = 1 := by rw [uMat_add, uMat_pi_sq]
      simpa [two_mul] using this
    have h4pi : uMat hn (4 * Real.pi) = 1 := by
      have : (4 : ℝ) * Real.pi = 2 * Real.pi + 2 * Real.pi := by ring
      rw [this, uMat_add, h2pi, mul_one]
    have h2Φ : ((2 : ℕ) • Φ) t = 2 * Φ t := by
      change (2 : ℕ) • Φ t = 2 * Φ t; rw [nsmul_eq_mul]; norm_num
    change uMat hn (((2 : ℕ) • Φ) t) = (q1 t * q1 t) * ((q2 t)⁻¹ * (q2 t)⁻¹)
    rw [h2Φ]
    by_cases hre : 0 ≤ (t : ℂ).re
    · have hΦt : Φ t = 2 * Real.pi * trap a b c d (t : ℂ).im := if_pos hre
      rw [hΦt]
      by_cases h1 : (t : ℂ).im ≤ a
      · have hq1 : q1 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.1])
        have hq2 : q2 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.1])
        rw [trap_eq_zero_of_not_mem hb (by linarith) hd (Or.inl h1), hq1, hq2]
        simp [uMat_zero]
      · by_cases h2 : (t : ℂ).im ≤ b
        · have hq2 : q2 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.1])
          have hq1 : q1 t = uMat hn (2 * Real.pi * (((t : ℂ).im - a) / (b - a))) := by
            change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1) = _
            rw [if_pos hre, if_neg h1, if_pos h2]
          have htr : trap a b c d (t : ℂ).im = ((t : ℂ).im - a) / (b - a) := by
            unfold trap; rw [if_neg h1, if_pos h2]
          rw [htr, hq1, hq2, inv_one, mul_one, mul_one, ← uMat_add]
          congr 1; ring
        · by_cases h3 : (t : ℂ).im ≤ c
          · have hq1 : q1 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.2])
            have hq2 : q2 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.1])
            have htr : trap a b c d (t : ℂ).im = 1 :=
              trap_eq_one_of_mem hb (by linarith) hd (le_of_not_ge h2) h3
            rw [htr, hq1, hq2]
            simpa [mul_one, show (2 : ℝ) * (2 * Real.pi) = 4 * Real.pi by ring] using h4pi
          · by_cases h4 : (t : ℂ).im ≤ d
            · have hq1 : q1 t = 1 :=
                arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.2])
              have hq2 : q2 t = uMat hn (2 * Real.pi * (((t : ℂ).im - c) / (d - c))) := by
                change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1) = _
                rw [if_pos hre, if_neg h3, if_pos h4]
              have htr : trap a b c d (t : ℂ).im = (d - (t : ℂ).im) / (d - c) := by
                unfold trap; rw [if_neg h1, if_neg h2, if_neg h3, if_pos h4]
              rw [htr, hq1, hq2, mul_one, one_mul, ← uMat_neg, ← uMat_add]
              have heq : 2 * (2 * Real.pi * ((d - (t : ℂ).im) / (d - c))) =
                  4 * Real.pi + (-(2 * Real.pi * (((t : ℂ).im - c) / (d - c))) +
                    -(2 * Real.pi * (((t : ℂ).im - c) / (d - c)))) := by
                field_simp [ne_of_gt (sub_pos.mpr hd)]; ring
              rw [heq, uMat_add, h4pi, one_mul]
            · have hq1 : q1 t = 1 :=
                arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.2])
              have hq2 : q2 t = 1 :=
                arcWindLoop_one_outside hn _ _ _ t (fun h => by linarith [h.2.2])
              rw [trap_eq_zero_of_not_mem hb (by linarith) hd (Or.inr (le_of_not_ge h4)), hq1, hq2]
              simp [uMat_zero]
    · have hΦt : Φ t = 0 := if_neg hre
      have hq1 : q1 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => hre h.1)
      have hq2 : q2 t = 1 := arcWindLoop_one_outside hn _ _ _ t (fun h => hre h.1)
      rw [hΦt, hq1, hq2]
      simp [uMat_zero]
  obtain ⟨p1, r1, hsupp1, hcomm1⟩ :=
    arcWindLoop_sq_commutator hn (by linarith : 0 < a') ha hb hb' (by linarith : b' < 1)
  obtain ⟨p2, r2, hsupp2, hcomm2⟩ :=
    arcWindLoop_sq_commutator hn (by linarith : 0 < c') hc hd hd' (by linarith : d' < 1)
  -- Both q1^2 and q2^2 commute with every expT η
  have hq1_comm : ∀ g : LoopGroup n, (∀ t, ∃ θ, g t = uMat hn θ) → q1 * g = g * q1 := by
    intro g hg
    apply ContinuousMap.ext; intro t
    obtain ⟨θ, hgt⟩ := hg t
    simp only [ContinuousMap.mul_apply, hgt]
    change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1) * uMat hn θ =
      uMat hn θ * (if 0 ≤ (t : ℂ).re then uMat hn _ else 1)
    by_cases hre : 0 ≤ (t : ℂ).re
    · rw [if_pos hre, ← uMat_add, ← uMat_add, add_comm]
    · rw [if_neg hre, one_mul, mul_one]
  have hq2_comm : ∀ g : LoopGroup n, (∀ t, ∃ θ, g t = uMat hn θ) → q2 * g = g * q2 := by
    intro g hg
    apply ContinuousMap.ext; intro t
    obtain ⟨θ, hgt⟩ := hg t
    simp only [ContinuousMap.mul_apply, hgt]
    change (if 0 ≤ (t : ℂ).re then uMat hn _ else 1) * uMat hn θ =
      uMat hn θ * (if 0 ≤ (t : ℂ).re then uMat hn _ else 1)
    by_cases hre : 0 ≤ (t : ℂ).re
    · rw [if_pos hre, ← uMat_add, ← uMat_add, add_comm]
    · rw [if_neg hre, one_mul, mul_one]
  have hq2inv_comm : ∀ g : LoopGroup n, (∀ t, ∃ θ, g t = uMat hn θ) → q2inv * g = g * q2inv := by
    intro g hg
    have h := hq2_comm g hg
    apply ContinuousMap.ext; intro t
    have ht : q2 t * g t = g t * q2 t := congrArg (fun f : LoopGroup n => f t) h
    change (q2 t)⁻¹ * g t = g t * (q2 t)⁻¹
    have := congrArg (fun u => (q2 t)⁻¹ * u * (q2 t)⁻¹) ht.symm
    simpa [mul_assoc] using this
  -- Helper: if y vanishes on I+ (resp. I'+), then commLift (q1*q1) y = 1 (resp. (q2*q2))
  have hdisj1 : ∀ y : LoopGroup n,
      (∀ t : Circle, 0 ≤ (t : ℂ).re ∧ a' < (t : ℂ).im ∧ (t : ℂ).im < b' → y t = 1) →
      commLift hE (q1 * q1) y = 1 := by
    intro y hy
    apply commLift_commutator_eq_one hE (a := p1) (b := r1)
    · apply ContinuousMap.ext; intro t; simp only [ContinuousMap.mul_apply]
      by_cases ht : 0 ≤ (t : ℂ).re ∧ a' < (t : ℂ).im ∧ (t : ℂ).im < b'
      · rw [hy t ht, mul_one, one_mul]
      · rw [(hsupp1 t ht).1, one_mul, mul_one]
    · apply ContinuousMap.ext; intro t; simp only [ContinuousMap.mul_apply]
      by_cases ht : 0 ≤ (t : ℂ).re ∧ a' < (t : ℂ).im ∧ (t : ℂ).im < b'
      · rw [hy t ht, mul_one, one_mul]
      · rw [(hsupp1 t ht).2, one_mul, mul_one]
    · exact hcomm1
  have hdisj2 : ∀ y : LoopGroup n,
      (∀ t : Circle, 0 ≤ (t : ℂ).re ∧ c' < (t : ℂ).im ∧ (t : ℂ).im < d' → y t = 1) →
      commLift hE (q2 * q2) y = 1 := by
    intro y hy
    apply commLift_commutator_eq_one hE (a := p2) (b := r2)
    · apply ContinuousMap.ext; intro t; simp only [ContinuousMap.mul_apply]
      by_cases ht : 0 ≤ (t : ℂ).re ∧ c' < (t : ℂ).im ∧ (t : ℂ).im < d'
      · rw [hy t ht, mul_one, one_mul]
      · rw [(hsupp2 t ht).1, one_mul, mul_one]
    · apply ContinuousMap.ext; intro t; simp only [ContinuousMap.mul_apply]
      by_cases ht : 0 ≤ (t : ℂ).re ∧ c' < (t : ℂ).im ∧ (t : ℂ).im < d'
      · rw [hy t ht, mul_one, one_mul]
      · rw [(hsupp2 t ht).2, one_mul, mul_one]
    · exact hcomm2
  have hdisj2inv : ∀ y : LoopGroup n,
      (∀ t, ∃ θ, y t = uMat hn θ) →
      (∀ t : Circle, 0 ≤ (t : ℂ).re ∧ c' < (t : ℂ).im ∧ (t : ℂ).im < d' → y t = 1) →
      commLift hE (q2inv * q2inv) y = 1 := by
    intro y hy_tor hy
    have hinv : (q2 * q2) * (q2inv * q2inv) = 1 := by
      apply ContinuousMap.ext; intro t; change (q2 t * q2 t) * ((q2 t)⁻¹ * (q2 t)⁻¹) = 1; group
    have hc2 : (q2 * q2) * y = y * (q2 * q2) := by
      rw [mul_assoc, hq2_comm y hy_tor, ← mul_assoc, hq2_comm y hy_tor, mul_assoc]
    have hc2i : (q2inv * q2inv) * y = y * (q2inv * q2inv) := by
      rw [mul_assoc, hq2inv_comm y hy_tor, ← mul_assoc, hq2inv_comm y hy_tor, mul_assoc]
    rw [commLift_inv_left hE hinv hc2 hc2i, hdisj2 y hy, inv_one]
  refine ⟨Φ, ψ, ?_, ?_, ?_, ?_, ?_⟩
  · intro t
    dsimp only [Φ, liftArc, ContinuousMap.coe_mk]
    split_ifs
    · exact ⟨mul_nonneg (by positivity) (trap_nonneg hb (by linarith) hd _),
        by nlinarith [trap_le_one hb (by linarith) hd (t : ℂ).im, Real.pi_pos]⟩
    · exact ⟨le_rfl, by positivity⟩
  · intro t
    dsimp only [ψ, liftArc, ContinuousMap.coe_mk]
    split_ifs
    · exact ⟨trap_nonneg ha' (by linarith) hj1 _, trap_le_one ha' (by linarith) hj1 _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  · intro t ht
    constructor
    · apply liftArc_zero_outside
      intro ⟨hre, hlo, hhi⟩; exact ht ⟨hre, by linarith, by linarith⟩
    · apply liftArc_zero_outside
      intro ⟨hre, hlo, hhi⟩; exact ht ⟨hre, by linarith, by linarith⟩
  · intro η hη
    rw [commCircle_eq_one_iff, hdecomp]
    have htor : ∀ t, ∃ θ, expT hn η t = uMat hn θ := fun t => ⟨η t, rfl⟩
    have hc1 : (q1 * q1) * expT hn η = expT hn η * (q1 * q1) := by
      rw [mul_assoc, hq1_comm _ htor, ← mul_assoc, hq1_comm _ htor, mul_assoc]
    have hc2 : (q2inv * q2inv) * expT hn η = expT hn η * (q2inv * q2inv) := by
      rw [mul_assoc, hq2inv_comm _ htor, ← mul_assoc, hq2inv_comm _ htor, mul_assoc]
    rw [commLift_mul_left hE hc1 hc2]
    rw [hdisj1 (expT hn η) (fun t ht => by
      change uMat hn (η t) = 1
      rw [hη t ⟨ht.1, by linarith, by linarith⟩, uMat_zero])]
    rw [hdisj2inv (expT hn η) htor (fun t ht => by
      change uMat hn (η t) = 1
      rw [hη t ⟨ht.1, by linarith, by linarith⟩, uMat_zero])]
    rw [one_mul]
  · intro φ
    have htor : ∀ t, ∃ θ, expT hn (φ • ψ) t = uMat hn θ := fun t => ⟨(φ • ψ) t, rfl⟩
    have hc1 : (q1 * q1) * expT hn (φ • ψ) = expT hn (φ • ψ) * (q1 * q1) := by
      rw [mul_assoc, hq1_comm _ htor, ← mul_assoc, hq1_comm _ htor, mul_assoc]
    have hc2 : (q2inv * q2inv) * expT hn (φ • ψ) = expT hn (φ • ψ) * (q2inv * q2inv) := by
      rw [mul_assoc, hq2inv_comm _ htor, ← mul_assoc, hq2inv_comm _ htor, mul_assoc]
    have hstep1 : commLift hE (expT hn ((2 : ℕ) • Φ)) (expT hn (φ • ψ)) =
        commLift hE (q1 * q1) (expT hn (φ • ψ)) := by
      rw [hdecomp, commLift_mul_left hE hc1 hc2]
      rw [hdisj2inv (expT hn (φ • ψ)) htor (fun t ht => by
        change uMat hn (φ * ψ t) = 1
        have hψ0 : ψ t = 0 := liftArc_zero_outside _ _ _ _ t (fun h => by linarith [h.2.2])
        rw [hψ0, mul_zero, uMat_zero]), mul_one]
    -- Compare expT (φ • ψ) with uLoop φ via diff = uLoop φ * expT (-φ • ψ)
    let diff : LoopGroup n := expT hn (ContinuousMap.const Circle φ - φ • ψ)
    have hsplit : uLoop hn φ = expT hn (φ • ψ) * diff := by
      rw [← expT_const hn φ, ← expT_add]
      congr 1; ext t; simp
    have hdiff_one : ∀ t : Circle, 0 ≤ (t : ℂ).re ∧ a' < (t : ℂ).im ∧ (t : ℂ).im < b' →
        diff t = 1 := by
      intro t ht
      change uMat hn (φ - φ * ψ t) = 1
      have hψ1 : ψ t = 1 := by
        change (if 0 ≤ (t : ℂ).re then trap j0 a' b' j1 (t : ℂ).im else 0) = 1
        rw [if_pos ht.1, trap_eq_one_of_mem ha' (by linarith) hj1 ht.2.1.le ht.2.2.le]
      rw [hψ1, mul_one, sub_self, uMat_zero]
    have hstep2 : commLift hE (q1 * q1) (expT hn (φ • ψ)) =
        commLift hE (q1 * q1) (uLoop hn φ) := by
      have hcd : (q1 * q1) * diff = diff * (q1 * q1) := by
        have htd : ∀ t, ∃ θ, diff t = uMat hn θ := fun t => ⟨_, rfl⟩
        rw [mul_assoc, hq1_comm _ htd, ← mul_assoc, hq1_comm _ htd, mul_assoc]
      have := commLift_mul_right_general hE hcd (y := expT hn (φ • ψ))
      rw [← hsplit, hdisj1 diff hdiff_one, mul_one] at this
      exact this.symm
    -- Compare q1 with stdGamma via q1 * stdGammaInv = expT α
    obtain ⟨α, hα⟩ :=
      arcWindLoop_mul_gammaInv_eq_expT hn (by linarith : 0 < a) hb (by linarith : b < 1)
    have hq1_u : q1 * uLoop hn φ = uLoop hn φ * q1 := hq1_comm _ (fun _ => ⟨φ, rfl⟩)
    have hq1_eq_gam : commLift hE q1 (uLoop hn φ) = commLift hE (stdGamma hn) (uLoop hn φ) := by
      have h1 : commLift hE (q1 * stdGammaInv hn) (uLoop hn φ) = 1 := by
        rw [hα]; exact commLift_expT_uLoop_eq_one hn hE α φ
      rw [commLift_mul_left hE hq1_u (stdGammaInv_comm_uLoop hn φ)] at h1
      have h2 : commLift hE (stdGamma hn * stdGammaInv hn) (uLoop hn φ) = 1 := by
        rw [stdGamma_mul_inv, commLift_one_left]
      rw [commLift_mul_left hE (stdGamma_comm_uLoop hn φ) (stdGammaInv_comm_uLoop hn φ)] at h2
      exact mul_right_cancel (h1.trans h2.symm)
    have hgam_eq_inv : commLift hE (stdGamma hn) (uLoop hn φ) =
        (commLift hE (stdGammaInv hn) (uLoop hn φ))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← commLift_mul_left hE (stdGamma_comm_uLoop hn φ) (stdGammaInv_comm_uLoop hn φ),
        stdGamma_mul_inv, commLift_one_left]
    have hfinal : cT ((2 : ℕ) • Φ) (φ • ψ) =
        (commCircle hE (stdGammaInv_comm_uLoop hn φ))⁻¹ *
          (commCircle hE (stdGammaInv_comm_uLoop hn φ))⁻¹ := by
      apply hE.2.2.1.injective
      rw [ι_commCircle, hstep1, hstep2, commLift_mul_left hE hq1_u hq1_u, hq1_eq_gam,
        hgam_eq_inv, map_mul, map_inv, ι_commCircle]
    rw [hfinal]
    simp only [Circle.coe_mul, Circle.coe_inv_eq_conj, hm φ]
    rw [← Complex.exp_conj, ← Complex.exp_add]
    simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      show starRingEnd ℂ (m : ℂ) = (m : ℂ) by exact Complex.conj_ofReal (m : ℝ)]
    congr 1; ring

private lemma commLift_stdGamma_uLoop_eq_one (θ : ℝ) :
    commLift hE (stdGamma hn) (uLoop hn θ) = 1 := by
  -- Step 1: χ φ := commCircle (stdGammaInv) (uLoop φ) has χ φ = exp(2 m φ I) for some m : ℤ
  have hpi_B : ∀ s ∈ Set.Icc (0 : ℝ) (Real.pi / 2),
      commCircle hE (baseB_comm_uLoop_pi hn s) = 1 := by
    apply eq_one_of_continuousOn_pow_eq_one
      (isConnected_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2))
      ⟨le_rfl, by positivity⟩
    · exact (continuous_commCircle hE (continuous_baseB hn) continuous_const
        (baseB_comm_uLoop_pi hn)).continuousOn
    · rw [commCircle_eq_one_iff, baseB_zero, commLift_one_left]
    · exact (by omega : 1 ≤ 2)
    · intro s _
      have hsq : commCircle hE (baseB_comm_uLoop_pi hn s) ^ 2 =
          commCircle hE (baseB_comm_uLoop_pi hn s) *
            commCircle hE (baseB_comm_uLoop_pi hn s) := sq _
      rw [hsq, ← commCircle_mul_right hE (baseB_comm_uLoop_pi hn s) (baseB_comm_uLoop_pi hn s)
        (by rw [uLoop_pi_sq]; simp)]
      rw [commCircle_eq_one_iff, uLoop_pi_sq, commLift_one_right]
  have hpi_gamInv : commCircle hE (stdGammaInv_comm_uLoop hn Real.pi) = 1 := by
    have h := hpi_B (Real.pi / 2) ⟨by positivity, le_rfl⟩
    rw [commCircle_eq_one_iff] at h ⊢
    rwa [baseB_pi_div_two] at h
  obtain ⟨m, hm⟩ := continuous_hom_real_circle
    (χ := fun φ => commCircle hE (stdGammaInv_comm_uLoop hn φ))
    (continuous_commCircle hE continuous_const (continuous_uLoop hn) (stdGammaInv_comm_uLoop hn))
    (fun a b => by
      have := commCircle_mul_right hE (stdGammaInv_comm_uLoop hn a) (stdGammaInv_comm_uLoop hn b)
        (by rw [← uLoop_add]; exact stdGammaInv_comm_uLoop hn (a + b))
      simpa [uLoop_add] using this)
    hpi_gamInv
  -- Show m = 0 by contradiction using N = k^2 disjoint arc pairs!
  have hm0 : m = 0 := by
    by_contra hm_ne
    -- For any k ≥ 1, build N = k^2 disjoint pairs of arcs in (0, 1/2)
    let cT : C(Circle, ℝ) → C(Circle, ℝ) → Circle :=
      fun φ ψ => commCircle hE (expT_comm hn φ ψ)
    have hcT_cont : Continuous (fun q : C(Circle, ℝ) × C(Circle, ℝ) => cT q.1 q.2) :=
      continuous_commCircle hE
        ((continuous_expT hn).comp continuous_fst)
        ((continuous_expT hn).comp continuous_snd)
        (fun q => expT_comm hn q.1 q.2)
    have hcT_add_left : ∀ φ₁ φ₂ ψ, cT (φ₁ + φ₂) ψ = cT φ₁ ψ * cT φ₂ ψ := by
      intro φ₁ φ₂ ψ
      have := commCircle_mul_left hE (expT_comm hn φ₁ ψ) (expT_comm hn φ₂ ψ)
        (by rw [← expT_add]; exact expT_comm hn _ _)
      simpa [cT, expT_add] using this
    have hcT_add_right : ∀ φ ψ₁ ψ₂, cT φ (ψ₁ + ψ₂) = cT φ ψ₁ * cT φ ψ₂ := by
      intro φ ψ₁ ψ₂
      have := commCircle_mul_right hE (expT_comm hn φ ψ₁) (expT_comm hn φ ψ₂)
        (by rw [← expT_add]; exact expT_comm hn _ _)
      simpa [cT, expT_add] using this
    have hcT_zero_left : ∀ ψ, cT 0 ψ = 1 := by
      intro ψ
      rw [commCircle_eq_one_iff, expT_zero, commLift_one_left]
    have hcT_zero_right : ∀ φ, cT φ 0 = 1 := by
      intro φ
      rw [commCircle_eq_one_iff, expT_zero, commLift_one_right]
    have hcT_nsmul_left : ∀ (M : ℕ) φ ψ, cT (M • φ) ψ = (cT φ ψ) ^ M := by
      intro M φ ψ
      induction M with
      | zero => simp [hcT_zero_left]
      | succ M ih => rw [succ_nsmul, hcT_add_left, ih, pow_succ]
    -- Helper: for any arc [L, R] ⊂ (0, 1/2), build (Φ, ψ) supported in [L, R] with
    -- 0 ≤ Φ ≤ 2π, 0 ≤ ψ ≤ 1, and cT (2 • Φ) (φ • ψ) = exp(-4 m φ I),
    -- and cT (2 • Φ) η = 1 for any η vanishing on [L, R].
    have harc_pair := exists_arc_pair hn hE hm
    -- Build sequence k ≥ 1 with N = k^2 disjoint arcs in (1/4, 3/4)
    have hseq : ∀ k : ℕ, 1 ≤ k → ∃ (u v : C(Circle, ℝ)),
        ‖u‖ ≤ 4 * Real.pi / (k : ℝ) ∧
        ‖v‖ ≤ Real.pi / (4 * |(m : ℝ)| * (k : ℝ)) ∧
        (cT u v : ℂ) = -1 := by
      intro k hk
      let N : ℕ := k * k
      have hN_pos : 0 < N := Nat.mul_pos hk hk
      have hpair_fn : ∀ r : Fin N, ∃ (Φ ψ : C(Circle, ℝ)),
          (∀ t : Circle, 0 ≤ Φ t ∧ Φ t ≤ 2 * Real.pi) ∧
          (∀ t : Circle, 0 ≤ ψ t ∧ ψ t ≤ 1) ∧
          (∀ t : Circle, ¬ (0 ≤ (t : ℂ).re ∧
              (1 / 4 + (r.1 : ℝ) / (2 * (N : ℝ))) < (t : ℂ).im ∧
              (t : ℂ).im < (1 / 4 + ((r.1 : ℝ) + 1) / (2 * (N : ℝ)))) →
            Φ t = 0 ∧ ψ t = 0) ∧
          (∀ η : C(Circle, ℝ),
            (∀ t : Circle, 0 ≤ (t : ℂ).re ∧
              (1 / 4 + (r.1 : ℝ) / (2 * (N : ℝ))) < (t : ℂ).im ∧
              (t : ℂ).im < (1 / 4 + ((r.1 : ℝ) + 1) / (2 * (N : ℝ))) → η t = 0) →
            cT ((2 : ℕ) • Φ) η = 1) ∧
          (∀ φ : ℝ, (cT ((2 : ℕ) • Φ) (φ • ψ) : ℂ) =
            Complex.exp (-4 * (m : ℂ) * (φ : ℂ) * Complex.I)) := by
        intro r
        apply harc_pair
        · positivity
        · have hlt : (r.1 : ℝ) / (2 * (N : ℝ)) < ((r.1 : ℝ) + 1) / (2 * (N : ℝ)) :=
            div_lt_div_of_pos_right (by linarith) (by positivity)
          linarith
        · have hr : (r.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast r.2
          have : ((r.1 : ℝ) + 1) / (2 * (N : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith
          linarith
      choose Φr ψr hΦbd hψbd hsupp hdisj hdiag using hpair_fn
      let ΦN : C(Circle, ℝ) := ∑ r : Fin N, Φr r
      let ΨN : C(Circle, ℝ) := ∑ r : Fin N, ψr r
      -- Disjoint supports give 0 ≤ ΦN t ≤ 2π and 0 ≤ ΨN t ≤ 1
      have hdisj_idx : ∀ (t : Circle) (r s : Fin N), r ≠ s →
          (0 ≤ (t : ℂ).re ∧
            (1 / 4 + (r.1 : ℝ) / (2 * (N : ℝ))) < (t : ℂ).im ∧
            (t : ℂ).im < (1 / 4 + ((r.1 : ℝ) + 1) / (2 * (N : ℝ)))) →
          ¬ (0 ≤ (t : ℂ).re ∧
            (1 / 4 + (s.1 : ℝ) / (2 * (N : ℝ))) < (t : ℂ).im ∧
            (t : ℂ).im < (1 / 4 + ((s.1 : ℝ) + 1) / (2 * (N : ℝ)))) := by
        intro t r s hrs hr hs
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hrs) with hlt | hgt
        · have hle : (r.1 : ℝ) + 1 ≤ (s.1 : ℝ) := by exact_mod_cast hlt
          have : ((r.1 : ℝ) + 1) / (2 * (N : ℝ)) ≤ (s.1 : ℝ) / (2 * (N : ℝ)) :=
            div_le_div_of_nonneg_right hle (by positivity)
          linarith [hr.2.2, hs.2.1]
        · have hle : (s.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hgt
          have : ((s.1 : ℝ) + 1) / (2 * (N : ℝ)) ≤ (r.1 : ℝ) / (2 * (N : ℝ)) :=
            div_le_div_of_nonneg_right hle (by positivity)
          linarith [hs.2.2, hr.2.1]
      have hΦN_bd : ∀ t : Circle, |ΦN t| ≤ 2 * Real.pi := by
        intro t
        simp only [ΦN, ContinuousMap.coe_sum, Finset.sum_apply]
        by_cases hex : ∃ r : Fin N, 0 ≤ (t : ℂ).re ∧
            (1 / 4 + (r.1 : ℝ) / (2 * (N : ℝ))) < (t : ℂ).im ∧
            (t : ℂ).im < (1 / 4 + ((r.1 : ℝ) + 1) / (2 * (N : ℝ)))
        · obtain ⟨r, hr⟩ := hex
          rw [Finset.sum_eq_single r]
          · rw [abs_of_nonneg (hΦbd r t).1]; exact (hΦbd r t).2
          · intro s _ hsr; exact (hsupp s t (hdisj_idx t r s hsr.symm hr)).1
          · intro h; exact absurd (Finset.mem_univ r) h
        · push Not at hex
          have h0 : ∑ r : Fin N, Φr r t = 0 :=
            Finset.sum_eq_zero (fun r _ =>
              (hsupp r t (fun h => by linarith [hex r h.1 h.2.1, h.2.2])).1)
          rw [h0, abs_zero]; positivity
      have hΨN_bd : ∀ t : Circle, |ΨN t| ≤ 1 := by
        intro t
        simp only [ΨN, ContinuousMap.coe_sum, Finset.sum_apply]
        by_cases hex : ∃ r : Fin N, 0 ≤ (t : ℂ).re ∧
            (1 / 4 + (r.1 : ℝ) / (2 * (N : ℝ))) < (t : ℂ).im ∧
            (t : ℂ).im < (1 / 4 + ((r.1 : ℝ) + 1) / (2 * (N : ℝ)))
        · obtain ⟨r, hr⟩ := hex
          rw [Finset.sum_eq_single r]
          · rw [abs_of_nonneg (hψbd r t).1]; exact (hψbd r t).2
          · intro s _ hsr; exact (hsupp s t (hdisj_idx t r s hsr.symm hr)).2
          · intro h; exact absurd (Finset.mem_univ r) h
        · push Not at hex
          have h0 : ∑ r : Fin N, ψr r t = 0 :=
            Finset.sum_eq_zero (fun r _ =>
              (hsupp r t (fun h => by linarith [hex r h.1 h.2.1, h.2.2])).2)
          rw [h0, abs_zero]; exact zero_le_one
      -- Compute cT (2 • ΦN) (φ • ΨN) = exp(-4 m N φ I) for all φ : ℝ
      have hsum_cT : ∀ φ : ℝ, (cT ((2 : ℕ) • ΦN) (φ • ΨN) : ℂ) =
          Complex.exp (-4 * (m : ℂ) * (N : ℂ) * (φ : ℂ) * Complex.I) := by
        intro φ
        have hleft : ∀ (S : Finset (Fin N)) (η : C(Circle, ℝ)),
            cT (∑ r ∈ S, (2 : ℕ) • Φr r) η = ∏ r ∈ S, cT ((2 : ℕ) • Φr r) η := by
          intro S η
          classical
          induction S using Finset.induction_on with
          | empty => simp [hcT_zero_left]
          | insert r S hr ih =>
            rw [Finset.sum_insert hr, Finset.prod_insert hr, hcT_add_left, ih]
        have hright : ∀ (f : C(Circle, ℝ)) (S : Finset (Fin N)),
            cT f (∑ s ∈ S, φ • ψr s) = ∏ s ∈ S, cT f (φ • ψr s) := by
          intro f S
          classical
          induction S using Finset.induction_on with
          | empty => simp [hcT_zero_right]
          | insert s S hs ih =>
            rw [Finset.sum_insert hs, Finset.prod_insert hs, hcT_add_right, ih]
        have h1 : (2 : ℕ) • ΦN = ∑ r : Fin N, (2 : ℕ) • Φr r := Finset.smul_sum
        have h2 : φ • ΨN = ∑ s : Fin N, φ • ψr s := Finset.smul_sum
        rw [h1, h2, hleft]
        have hprod : ∏ r : Fin N, cT ((2 : ℕ) • Φr r) (∑ s : Fin N, φ • ψr s) =
            ∏ r : Fin N, cT ((2 : ℕ) • Φr r) (φ • ψr r) := by
          apply Finset.prod_congr rfl
          intro r _
          rw [hright, Finset.prod_eq_single r]
          · intro s _ hsr
            apply hdisj r (φ • ψr s)
            intro t ht
            change φ * ψr s t = 0
            rw [(hsupp s t (hdisj_idx t r s hsr.symm ht)).2, mul_zero]
          · intro h; exact absurd (Finset.mem_univ r) h
        rw [hprod]
        have hcoe : ((∏ r : Fin N, cT ((2 : ℕ) • Φr r) (φ • ψr r) : Circle) : ℂ) =
            ∏ r : Fin N, (cT ((2 : ℕ) • Φr r) (φ • ψr r) : ℂ) := by
          induction (Finset.univ : Finset (Fin N)) using Finset.induction_on with
          | empty => simp
          | insert r S hr ih =>
            rw [Finset.prod_insert hr, Finset.prod_insert hr, Circle.coe_mul, ih]
        rw [hcoe]
        simp_rw [hdiag _ φ]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Complex.exp_nat_mul]
        congr 1; ring
      -- Now divide ΦN by k: u = (2 / k) • ΦN satisfies k • u = 2 • ΦN!
      let u : C(Circle, ℝ) := ((2 : ℝ) / (k : ℝ)) • ΦN
      have hku : k • u = (2 : ℕ) • ΦN := by
        have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [← Nat.cast_smul_eq_nsmul ℝ k u, ← Nat.cast_smul_eq_nsmul ℝ 2 ΦN]
        simp only [u, smul_smul, mul_div_cancel₀ _ hk0, Nat.cast_ofNat]
      -- Use eq_one_of_continuousOn_pow_eq_one to get cT u (φ • ΨN) = exp(-4 m (N/k) φ I)
      let g : ℝ → Circle := fun φ =>
        cT u (φ • ΨN) * Circle.exp (4 * (m : ℝ) * (k : ℝ) * φ)
      have hg_eq : ∀ φ : ℝ, g φ = 1 := by
        intro φ
        apply eq_one_of_continuousOn_pow_eq_one isConnected_univ (Set.mem_univ (0 : ℝ))
        · exact ((hcT_cont.comp (continuous_const.prodMk
            (continuous_id.smul continuous_const))).mul
            (Circle.exp.continuous.comp (continuous_const.mul continuous_id))).continuousOn
        · simp only [g, zero_smul, hcT_zero_right, mul_zero, Circle.exp_zero, mul_one]
        · exact hk
        · intro r _
          simp only [g, mul_pow, ← hcT_nsmul_left, hku]
          apply Subtype.ext
          rw [Circle.coe_mul, Circle.coe_pow, hsum_cT r, Circle.coe_exp, ← Complex.exp_nat_mul,
            ← Complex.exp_add, Circle.coe_one]
          have : -4 * (m : ℂ) * (N : ℂ) * (r : ℂ) * Complex.I +
              (k : ℂ) * (((4 * (m : ℝ) * (k : ℝ) * r : ℝ) : ℂ) * Complex.I) = 0 := by
            simp only [N]; push_cast; ring
          rw [this, Complex.exp_zero]
        · exact Set.mem_univ φ
      let φk : ℝ := Real.pi / (4 * |(m : ℝ)| * (k : ℝ))
      let v : C(Circle, ℝ) := φk • ΨN
      refine ⟨u, v, ?_, ?_, ?_⟩
      · rw [ContinuousMap.norm_le _ (by positivity)]
        intro t
        rw [Real.norm_eq_abs]
        simp only [u, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (show (0 : ℝ) < 2 / (k : ℝ) by positivity)]
        calc (2 / (k : ℝ)) * |ΦN t| ≤ (2 / (k : ℝ)) * (2 * Real.pi) :=
              mul_le_mul_of_nonneg_left (hΦN_bd t) (by positivity)
          _ = 4 * Real.pi / (k : ℝ) := by ring
      · rw [ContinuousMap.norm_le _ (by positivity)]
        intro t
        rw [Real.norm_eq_abs]
        have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
        simp only [v, ContinuousMap.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul,
          abs_of_pos (show (0 : ℝ) < φk by positivity)]
        calc φk * |ΨN t| ≤ φk * 1 := mul_le_mul_of_nonneg_left (hΨN_bd t) (by positivity)
          _ = φk := mul_one _
      · have hg1 := congrArg (fun z : Circle => (z : ℂ)) (hg_eq φk)
        simp only [g, Circle.coe_mul, Circle.coe_exp, Circle.coe_one] at hg1
        have harg : ((4 * (m : ℝ) * (k : ℝ) * φk : ℝ) : ℂ) * Complex.I =
            if 0 < m then (Real.pi : ℂ) * Complex.I else -(Real.pi : ℂ) * Complex.I := by
          have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hm0' : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm_ne
          simp only [φk]
          split_ifs with hp
          · rw [abs_of_pos (Int.cast_pos.mpr hp)]; push_cast; field_simp [hm0', hk0]
          · rw [abs_of_neg (Int.cast_lt_zero.mpr (lt_of_le_of_ne (not_lt.mp hp) hm_ne))]
            push_cast; field_simp [hm0', hk0]
        rw [harg] at hg1
        have hexp_neg1 : Complex.exp (if 0 < m then (Real.pi : ℂ) * Complex.I
            else -(Real.pi : ℂ) * Complex.I) = -1 := by
          split_ifs
          · exact Complex.exp_pi_mul_I
          · rw [neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
        rw [hexp_neg1, mul_neg_one] at hg1
        exact neg_eq_iff_eq_neg.mp hg1
    -- Pass to limit k → ∞: (u_k, v_k) → (0, 0), so cT u_k v_k → 1, contradicting cT u_k v_k = -1!
    have hcont0 := Metric.continuousAt_iff.mp
      ((continuous_subtype_val.comp hcT_cont).continuousAt
        (x := ((0 : C(Circle, ℝ)), (0 : C(Circle, ℝ)))))
      1 zero_lt_one
    obtain ⟨δ, hδ_pos, hδ⟩ := hcont0
    have hm_pos : (0 : ℝ) < |(m : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hm_ne)
    obtain ⟨k, hk⟩ := exists_nat_gt (max (4 * Real.pi / δ) (Real.pi / (4 * |(m : ℝ)| * δ)))
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    obtain ⟨u, v, hu, hv, hneg1⟩ := hseq (k + 1) hk1
    have hu_lt : ‖u‖ < δ := by
      have h1 : 4 * Real.pi / δ < (k + 1 : ℝ) := by
        have := lt_of_le_of_lt (le_max_left _ _) hk; linarith
      have h2 : 4 * Real.pi / (k + 1 : ℝ) < δ :=
        (div_lt_iff₀ (by positivity)).mpr (by have := (div_lt_iff₀ hδ_pos).mp h1; linarith)
      exact lt_of_le_of_lt (by simpa using hu) h2
    have hv_lt : ‖v‖ < δ := by
      have h1 : Real.pi / (4 * |(m : ℝ)| * δ) < (k + 1 : ℝ) := by
        have := lt_of_le_of_lt (le_max_right _ _) hk; linarith
      have h2 : Real.pi / (4 * |(m : ℝ)| * (k + 1 : ℝ)) < δ := by
        rw [div_lt_iff₀ (by positivity)]
        have := (div_lt_iff₀ (by positivity : 0 < 4 * |(m : ℝ)| * δ)).mp h1
        linarith
      exact lt_of_le_of_lt (by simpa using hv) h2
    have hdist : dist (u, v) ((0 : C(Circle, ℝ)), (0 : C(Circle, ℝ))) < δ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨by simpa [dist_zero_right] using hu_lt, by simpa [dist_zero_right] using hv_lt⟩
    have hclose := hδ hdist
    change dist (cT u v : ℂ) (cT 0 0 : ℂ) < 1 at hclose
    rw [hcT_zero_left, Circle.coe_one, hneg1] at hclose
    have h2 : dist (-1 : ℂ) 1 = 2 := by
      rw [Complex.dist_eq]; norm_num
    linarith
  -- From m = 0, commLift stdGammaInv (uLoop θ) = 1, hence commLift stdGamma (uLoop θ) = 1!
  have hgamInv : commLift hE (stdGammaInv hn) (uLoop hn θ) = 1 := by
    rw [← commCircle_eq_one_iff hE (stdGammaInv_comm_uLoop hn θ)]
    apply Subtype.ext
    rw [hm θ, hm0]
    simp
  have hprod : commLift hE (stdGamma hn) (uLoop hn θ) *
      commLift hE (stdGammaInv hn) (uLoop hn θ) = 1 := by
    rw [← commLift_mul_left hE (stdGamma_comm_uLoop hn θ) (stdGammaInv_comm_uLoop hn θ),
      stdGamma_mul_inv, commLift_one_left]
  rwa [hgamInv, mul_one] at hprod

end TorusComm2

/-! ### Section 5: Continuous global lift `Ftilde : Sphere2 → E` of the degree-1 sphere generator -/

private noncomputable def sOf (v : Sphere2) : ℝ :=
  Real.arccos (-(v.1 2)) / 2

private noncomputable def θOf (v : Sphere2) : ℝ :=
  Complex.arg (⟨v.1 0, v.1 1⟩ : ℂ)

private lemma sphere2_coord_sq (v : Sphere2) :
    (v.1 0) ^ 2 + (v.1 1) ^ 2 + (v.1 2) ^ 2 = 1 := by
  have h : ‖v.1‖ = 1 := by
    have hv := v.2
    simp only [Sphere2, Metric.mem_sphere, dist_zero_right] at hv
    exact hv
  have hsq : ‖v.1‖ ^ 2 = 1 := by rw [h, one_pow]
  rw [EuclideanSpace.norm_sq_eq] at hsq
  simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs] at hsq; exact hsq

private lemma sOf_mem_Icc (v : Sphere2) : 0 ≤ sOf v ∧ sOf v ≤ Real.pi / 2 := by
  unfold sOf
  exact ⟨div_nonneg (Real.arccos_nonneg _) (by norm_num),
    div_le_div_of_nonneg_right (Real.arccos_le_pi _) (by norm_num)⟩

private lemma cos_two_sOf (v : Sphere2) : -Real.cos (2 * sOf v) = v.1 2 := by
  have hsq := sphere2_coord_sq v
  have hle : -(v.1 2) ≤ 1 := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  have hge : -1 ≤ -(v.1 2) := by nlinarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  unfold sOf
  rw [mul_div_cancel₀ _ (by norm_num), Real.cos_arccos hge hle, neg_neg]

private lemma sin_two_sOf (v : Sphere2) :
    Real.sin (2 * sOf v) = Real.sqrt ((v.1 0) ^ 2 + (v.1 1) ^ 2) := by
  have hsq := sphere2_coord_sq v
  unfold sOf
  rw [mul_div_cancel₀ _ (by norm_num), Real.sin_arccos]
  congr 1; linarith

private lemma continuous_sOf : Continuous sOf := by
  unfold sOf
  exact (Real.continuous_arccos.comp
    ((EuclideanSpace.proj (2 : Fin 3)).continuous.comp continuous_subtype_val).neg).div_const 2

section SphereLift

private lemma exists_sphere_lift {n : ℕ} (hn : 2 ≤ n) {E : Type} [Group E] [TopologicalSpace E]
    {ι : Circle →* E} {p : E →* LoopGroup n} (hE : IsTopologicalCentralExtension ι p) :
    ∃ F : Sphere2 → LoopGroup n, Continuous F ∧ IsGenSphereMap n F ∧
      ∃ Ftilde : Sphere2 → E, Continuous Ftilde ∧ ∀ v : Sphere2, p (Ftilde v) = F v := by
  let Ftilde : Sphere2 → E := fun v => commLift hE (baseB hn (sOf v)) (uLoop hn (θOf v / 2))
  let F : Sphere2 → LoopGroup n := fun v => p (Ftilde v)
  have hB_pi : ∀ s : ℝ, 0 ≤ s → s ≤ Real.pi / 2 →
      commLift hE (baseB hn s) (uLoop hn Real.pi) = 1 := by
    intro s hs0 hs1
    rw [← commCircle_eq_one_iff hE (baseB_comm_uLoop_pi hn s)]
    exact eq_one_of_continuousOn_pow_eq_one
      (g := fun r => commCircle hE (baseB_comm_uLoop_pi hn r))
      (isConnected_Icc (by positivity : (0 : ℝ) ≤ Real.pi / 2))
      ⟨le_rfl, by positivity⟩
      (continuous_commCircle hE (continuous_baseB hn) continuous_const
        (baseB_comm_uLoop_pi hn)).continuousOn
      (by rw [commCircle_eq_one_iff, baseB_zero, commLift_one_left])
      (by omega : 1 ≤ 2)
      (fun r _ => by
        have hsq : commCircle hE (baseB_comm_uLoop_pi hn r) ^ 2 =
            commCircle hE (baseB_comm_uLoop_pi hn r) *
              commCircle hE (baseB_comm_uLoop_pi hn r) := sq _
        rw [hsq, ← commCircle_mul_right hE (baseB_comm_uLoop_pi hn r) (baseB_comm_uLoop_pi hn r)
          (by rw [uLoop_pi_sq]; simp)]
        rw [commCircle_eq_one_iff, uLoop_pi_sq, commLift_one_right])
      s ⟨hs0, hs1⟩
  have hB_shift : ∀ (s φ : ℝ), 0 ≤ s → s ≤ Real.pi / 2 →
      commLift hE (baseB hn s) (uLoop hn (φ + Real.pi)) =
        commLift hE (baseB hn s) (uLoop hn φ) := by
    intro s φ hs0 hs1
    rw [uLoop_add, commLift_mul_right_general hE (baseB_comm_uLoop_pi hn s),
      hB_pi s hs0 hs1, mul_one]
  have hB_shift_int : ∀ (k : ℤ) (s φ : ℝ), 0 ≤ s → s ≤ Real.pi / 2 →
      commLift hE (baseB hn s) (uLoop hn (φ + (k : ℝ) * Real.pi)) =
        commLift hE (baseB hn s) (uLoop hn φ) := by
    intro k s φ hs0 hs1
    induction k using Int.induction_on generalizing φ with
    | zero => simp
    | succ k ih =>
      have : φ + (((k : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (φ + ((k : ℤ) : ℝ) * Real.pi) + Real.pi := by
        push_cast; ring
      rw [this, hB_shift s _ hs0 hs1, ih φ]
    | pred k ih =>
      have : φ + ((-(k : ℤ) - 1 : ℤ) : ℝ) * Real.pi + Real.pi =
          φ + ((-(k : ℤ) : ℤ) : ℝ) * Real.pi := by
        push_cast; ring
      rw [← hB_shift s _ hs0 hs1, this, ih φ]
  have hgamInv_one : ∀ φ : ℝ, commLift hE (stdGammaInv hn) (uLoop hn φ) = 1 := by
    intro φ
    have h1 := commLift_stdGamma_uLoop_eq_one hn hE φ
    have h2 : commLift hE (stdGamma hn * stdGammaInv hn) (uLoop hn φ) = 1 := by
      rw [stdGamma_mul_inv, commLift_one_left]
    rw [commLift_mul_left hE (stdGamma_comm_uLoop hn φ) (stdGammaInv_comm_uLoop hn φ),
      h1, one_mul] at h2
    exact h2
  -- Continuity of Ftilde at every v₀ ∈ Sphere2
  have hFtilde_cont : Continuous Ftilde := by
    rw [continuous_iff_continuousAt]
    intro v₀
    by_cases hpole : v₀.1 0 = 0 ∧ v₀.1 1 = 0
    · -- At North or South Pole: B(sOf v₀) is either 1 or stdGammaInv, so commLift = 1 for all φ!
      have hsq0 := sphere2_coord_sq v₀
      rw [hpole.1, hpole.2] at hsq0
      have hv2 : v₀.1 2 = 1 ∨ v₀.1 2 = -1 := sq_eq_one_iff.mp (by linarith)
      have hB0_one : ∀ φ : ℝ, commLift hE (baseB hn (sOf v₀)) (uLoop hn φ) = 1 := by
        intro φ
        rcases hv2 with h1 | hm1
        · have hs : sOf v₀ = Real.pi / 2 := by
            unfold sOf; rw [h1, Real.arccos_neg_one]
          rw [hs, baseB_pi_div_two]; exact hgamInv_one φ
        · have hs : sOf v₀ = 0 := by
            unfold sOf; rw [hm1, neg_neg, Real.arccos_one, zero_div]
          rw [hs, baseB_zero]; exact commLift_one_left hE _
      have hF0 : Ftilde v₀ = 1 := hB0_one _
      rw [ContinuousAt, hF0, tendsto_nhds]
      intro W hW h1W
      let K : Set ℝ := Set.Icc (-(Real.pi / 2)) (Real.pi / 2)
      let g : LoopGroup n × ℝ → E := fun q => commLift hE q.1 (uLoop hn q.2)
      have hg_cont : Continuous g :=
        (continuous_commLift hE).comp
          (continuous_fst.prodMk ((continuous_uLoop hn).comp continuous_snd))
      have htube : ∀ φ ∈ K, ∃ U : Set (LoopGroup n), ∃ V : Set ℝ,
          IsOpen U ∧ IsOpen V ∧ baseB hn (sOf v₀) ∈ U ∧ φ ∈ V ∧
            ∀ x ∈ U, ∀ r ∈ V, g (x, r) ∈ W := by
        intro φ _
        have hmem : (baseB hn (sOf v₀), φ) ∈ g ⁻¹' W := by
          change commLift hE (baseB hn (sOf v₀)) (uLoop hn φ) ∈ W
          rw [hB0_one φ]; exact h1W
        obtain ⟨U, V, hUo, hVo, hU, hV, hsub⟩ :=
          isOpen_prod_iff.mp (hW.preimage hg_cont) _ _ hmem
        exact ⟨U, V, hUo, hVo, hU, hV, fun x hx r hr => hsub (Set.mk_mem_prod hx hr)⟩
      choose Uf Vf hUfo hVfo hUf0 hVf0 hsub using htube
      obtain ⟨tfin, htfin⟩ := isCompact_Icc.elim_finite_subcover
        (fun φ : K => Vf φ.1 φ.2) (fun φ => hVfo φ.1 φ.2)
        (fun φ hφ => Set.mem_iUnion.mpr ⟨⟨φ, hφ⟩, hVf0 φ hφ⟩)
      let U : Set (LoopGroup n) := ⋂ φ ∈ tfin, Uf φ.1 φ.2
      have hUo : IsOpen U := isOpen_biInter_finset (fun φ _ => hUfo φ.1 φ.2)
      have hU0 : baseB hn (sOf v₀) ∈ U := Set.mem_iInter₂.mpr (fun φ _ => hUf0 φ.1 φ.2)
      have hpre : IsOpen ((fun v => baseB hn (sOf v)) ⁻¹' U) :=
        hUo.preimage ((continuous_baseB hn).comp continuous_sOf)
      filter_upwards [hpre.mem_nhds hU0] with v hv
      have hθK : θOf v / 2 ∈ K := by
        have h1 := Complex.neg_pi_lt_arg (⟨v.1 0, v.1 1⟩ : ℂ)
        have h2 := Complex.arg_le_pi (⟨v.1 0, v.1 1⟩ : ℂ)
        change -(Real.pi / 2) ≤ Complex.arg (⟨v.1 0, v.1 1⟩ : ℂ) / 2 ∧
          Complex.arg (⟨v.1 0, v.1 1⟩ : ℂ) / 2 ≤ Real.pi / 2
        exact ⟨by linarith, by linarith⟩
      have hcov := htfin hθK
      simp only [Set.mem_iUnion] at hcov
      obtain ⟨φ, hφ_in, hφ_mem⟩ := hcov
      exact hsub φ.1 φ.2 (baseB hn (sOf v)) (Set.mem_iInter₂.mp hv φ hφ_in) (θOf v / 2) hφ_mem
    · by_cases hslit : 0 < v₀.1 0 ∨ v₀.1 1 ≠ 0
      · have hθ_cont : ContinuousAt θOf v₀ := by
          apply (Complex.continuousAt_arg (by
            simp only [Complex.mem_slitPlane_iff]
            exact hslit)).comp
          have hpair : Continuous (fun v : Sphere2 => (⟨v.1 0, v.1 1⟩ : ℂ)) := by
            have heq : (fun v : Sphere2 => (⟨v.1 0, v.1 1⟩ : ℂ)) =
                fun v => (v.1 0 : ℂ) + (v.1 1 : ℂ) * Complex.I := by
              funext v; apply Complex.ext <;> simp
            rw [heq]
            exact (Complex.continuous_ofReal.comp
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)).add
              ((Complex.continuous_ofReal.comp
                ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val)).mul
                continuous_const)
          exact hpair.continuousAt
        exact ((continuous_commLift hE).continuousAt).comp
          (((continuous_baseB hn).comp continuous_sOf).continuousAt.prodMk
            ((continuous_uLoop hn).continuousAt.comp (hθ_cont.div_const 2)))
      · -- Negative x-axis: v₀.1 0 < 0 and v₀.1 1 = 0
        have hv1 : v₀.1 1 = 0 := not_not.mp (fun h => hslit (Or.inr h))
        have hv0 : v₀.1 0 < 0 := lt_of_le_of_ne (not_lt.mp (fun h => hslit (Or.inl h)))
          (fun h => hpole ⟨h, hv1⟩)
        let θOf' : Sphere2 → ℝ := fun v => Complex.arg (⟨-(v.1 0), -(v.1 1)⟩ : ℂ) + Real.pi
        have hopen : IsOpen {v : Sphere2 | v.1 0 < 0} :=
          isOpen_lt ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val)
            continuous_const
        have hev : Ftilde =ᶠ[𝓝 v₀]
            (fun v => commLift hE (baseB hn (sOf v)) (uLoop hn (θOf' v / 2))) := by
          filter_upwards [hopen.mem_nhds hv0] with v hv
          simp only [Ftilde]
          let z : ℂ := ⟨v.1 0, v.1 1⟩
          have hz_ne : z ≠ 0 := fun h => by
            have : z.re = 0 := by rw [h]; rfl
            change v.1 0 = 0 at this
            linarith
          have hzn : -z = ⟨-(v.1 0), -(v.1 1)⟩ := by apply Complex.ext <;> simp [z]
          have hnorm_ne : (‖z‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz_ne)
          have hexp_eq : Complex.exp ((θOf v : ℂ) * Complex.I) =
              Complex.exp ((θOf' v : ℂ) * Complex.I) := by
            have h1 := Complex.norm_mul_exp_arg_mul_I z
            have h2 := Complex.norm_mul_exp_arg_mul_I (-z)
            rw [norm_neg] at h2
            have h3 : (‖z‖ : ℂ) * Complex.exp ((θOf' v : ℂ) * Complex.I) = z := by
              simp only [θOf', ← hzn, Complex.ofReal_add, add_mul, Complex.exp_add,
                Complex.exp_pi_mul_I, mul_neg_one]
              rw [mul_neg, h2, neg_neg]
            exact mul_left_cancel₀ hnorm_ne (h1.trans h3.symm)
          rw [Complex.exp_eq_exp_iff_exists_int] at hexp_eq
          obtain ⟨k, hk⟩ := hexp_eq
          have hθ_eq : θOf v = θOf' v + (k : ℝ) * (2 * Real.pi) := by
            have hk' : ((θOf v : ℝ) : ℂ) * Complex.I =
                ((θOf' v + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
              push_cast; linear_combination hk
            exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
          have hdiv : θOf v / 2 = θOf' v / 2 + (k : ℝ) * Real.pi := by rw [hθ_eq]; ring
          rw [hdiv]
          exact hB_shift_int k (sOf v) (θOf' v / 2) (sOf_mem_Icc v).1 (sOf_mem_Icc v).2
        have hθ'_cont : ContinuousAt θOf' v₀ := by
          apply ContinuousAt.add _ continuousAt_const
          apply (Complex.continuousAt_arg (by
            simp only [Complex.mem_slitPlane_iff]
            left; change 0 < -(v₀.1 0); linarith)).comp
          have hpair : Continuous (fun v : Sphere2 => (⟨-(v.1 0), -(v.1 1)⟩ : ℂ)) := by
            have heq : (fun v : Sphere2 => (⟨-(v.1 0), -(v.1 1)⟩ : ℂ)) =
                fun v => ((-(v.1 0) : ℝ) : ℂ) + ((-(v.1 1) : ℝ) : ℂ) * Complex.I := by
              funext v; apply Complex.ext <;> simp
            rw [heq]
            exact (Complex.continuous_ofReal.comp
              ((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_subtype_val).neg).add
              ((Complex.continuous_ofReal.comp
                ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_subtype_val).neg).mul
                continuous_const)
          exact hpair.continuousAt
        exact (((continuous_commLift hE).continuousAt).comp
          (((continuous_baseB hn).comp continuous_sOf).continuousAt.prodMk
            ((continuous_uLoop hn).continuousAt.comp (hθ'_cont.div_const 2)))).congr hev.symm
  -- IsGenSphereMap n F
  have hF_gen : IsGenSphereMap n F := by
    intro v s θ hs0 hs1 hx hy hz A_s u_th hA_s hu_th t
    have hs_eq : sOf v = s := by
      unfold sOf
      rw [hz, neg_neg, Real.arccos_cos (by linarith) (by linarith)]
      ring
    have hA_eq : A_s = baseA hn s := by
      apply ContinuousMap.ext; intro τ; apply Subtype.ext; ext i j
      rw [hA_s τ i j, isBaseAMatrix_baseA hn s τ i j]
    have hu_eq : u_th = uLoop hn (θ / 2) := by
      apply ContinuousMap.ext; intro τ; apply Subtype.ext; ext i j
      rw [hu_th τ i j, isStdConstTorusLoop_uLoop hn (θ / 2) τ i j]
    rw [hA_eq, hu_eq]
    have hF_eq : F v t = baseB hn (sOf v) t * uLoop hn (θOf v / 2) t *
        (baseB hn (sOf v) t)⁻¹ * (uLoop hn (θOf v / 2) t)⁻¹ :=
      p_commLift_apply hE _ _ t
    rw [hF_eq, hs_eq]
    by_cases hsin : Real.sin (2 * s) = 0
    · have hsc : s = 0 ∨ s = Real.pi / 2 := by
        have h := Real.sin_eq_zero_iff.mp hsin
        rcases h with ⟨k, hk⟩
        have hk0 : k = 0 ∨ k = 1 := by
          have hlo : (0 : ℝ) ≤ (k : ℝ) := by nlinarith [Real.pi_pos]
          have hhi : (k : ℝ) ≤ 1 := by nlinarith [Real.pi_pos]
          have h0 : (0 : ℤ) ≤ k := by exact_mod_cast hlo
          have h1 : k ≤ 1 := by exact_mod_cast hhi
          omega
        rcases hk0 with rfl | rfl
        · left; simp at hk; linarith
        · right; simp at hk; linarith
      rcases hsc with rfl | rfl
      · rw [baseB_zero]
        have h0 : ∀ τ, baseA hn 0 τ = 1 := by
          intro τ; apply Subtype.ext; change block2 n _ _ _ _ = 1; simp [block2_one]
        simp [h0]
      · rw [baseB_pi_div_two]
        have hB : baseA hn (Real.pi / 2) t * (baseA hn (Real.pi / 2) 1)⁻¹ = stdGammaInv hn t := by
          have := congrArg (fun f : LoopGroup n => f t) (baseB_pi_div_two hn)
          exact this
        rw [hB]
        have h1 : stdGammaInv hn t * uLoop hn (θOf v / 2) t =
            uLoop hn (θOf v / 2) t * stdGammaInv hn t :=
          congrArg (fun f : LoopGroup n => f t) (stdGammaInv_comm_uLoop hn _)
        have h2 : stdGammaInv hn t * uLoop hn (θ / 2) t =
            uLoop hn (θ / 2) t * stdGammaInv hn t :=
          congrArg (fun f : LoopGroup n => f t) (stdGammaInv_comm_uLoop hn _)
        rw [h1, h2]
        group
    · have hsin_pos : 0 < Real.sin (2 * s) :=
        lt_of_le_of_ne (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
          (Ne.symm hsin)
      have hexp : Complex.exp ((θOf v : ℂ) * Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
        let z : ℂ := ⟨v.1 0, v.1 1⟩
        have hnorm : ‖z‖ = Real.sin (2 * s) := by
          rw [Complex.norm_def, Complex.normSq_apply]
          change Real.sqrt (v.1 0 * v.1 0 + v.1 1 * v.1 1) = Real.sin (2 * s)
          rw [← sq, ← sq, ← sin_two_sOf v, hs_eq]
        have hz1 : z = (Real.sin (2 * s) : ℂ) * Complex.exp ((θOf v : ℂ) * Complex.I) := by
          have := Complex.norm_mul_exp_arg_mul_I z
          rw [hnorm] at this
          exact this.symm
        have hz2 : z = (Real.sin (2 * s) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := by
          rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
          apply Complex.ext <;>
            simp only [z, hx, hy, Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
              Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
              mul_zero, mul_one, zero_mul, sub_zero, add_zero, zero_add]
        exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (ne_of_gt hsin_pos)) (hz1.symm.trans hz2)
      rw [Complex.exp_eq_exp_iff_exists_int] at hexp
      obtain ⟨k, hk⟩ := hexp
      have hθ_eq : θOf v = θ + (k : ℝ) * (2 * Real.pi) := by
        have hk' : ((θOf v : ℝ) : ℂ) * Complex.I =
            ((θ + (k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
          push_cast; linear_combination hk
        exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero hk')
      have hshift := hB_shift_int k s (θ / 2) hs0 hs1
      have hdiv : θOf v / 2 = θ / 2 + (k : ℝ) * Real.pi := by rw [hθ_eq]; ring
      have hp_eq := congrArg (fun e => p e t) hshift
      rw [p_commLift_apply, p_commLift_apply] at hp_eq
      rw [hdiv, hp_eq]
      rfl
  exact ⟨F, hE.2.2.2.1.comp hFtilde_cont, hF_gen, Ftilde, hFtilde_cont, fun _ => rfl⟩

end SphereLift

private theorem main_proof :
    ∀ (n : ℕ), 2 ≤ n →
    ∀ (E : Type) [Group E] [TopologicalSpace E]
      (ι : Circle →* E) (p : E →* LoopGroup n),
      IsTopologicalCentralExtension ι p →
      (∃ γ : LoopGroup n, IsStdWindingLoop n γ ∧
        ∀ θ : ℝ, ∃ u : LoopGroup n, IsStdConstTorusLoop n θ u ∧
          ∀ e₁ e₂ : E, p e₁ = γ → p e₂ = u → e₁ * e₂ = e₂ * e₁) ∧
      (∃ F : Sphere2 → LoopGroup n, Continuous F ∧ IsGenSphereMap n F ∧
        ∃ Ftilde : Sphere2 → E, Continuous Ftilde ∧ ∀ v : Sphere2, p (Ftilde v) = F v) := by
  intro n hn E _ _ ι p hE
  constructor
  · refine ⟨stdGamma hn, isStdWindingLoop_stdGamma hn, ?_⟩
    intro θ
    refine ⟨uLoop hn θ, isStdConstTorusLoop_uLoop hn θ, ?_⟩
    intro e₁ e₂ h₁ h₂
    have hcomm := commLift_stdGamma_uLoop_eq_one hn hE θ
    rw [commLift_eq hE h₁ h₂] at hcomm
    have := congrArg (fun x => x * e₂ * e₁) hcomm
    simpa [mul_assoc] using this
  · exact exists_sphere_lift hn hE

end MO120859Proof

theorem OMA.solution : type_of% @OMA.S_mo_120859.main :=
  MO120859Proof.main_proof
