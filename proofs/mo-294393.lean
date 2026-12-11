import OMAStatements.S_mo_294393
import Mathlib.Tactic.Ring

/-!
# Proof of Explicit Polynomial Invariants of Cubic Surfaces in Sylvester Standard Form

Purely constructive proof (zero `Classical.choice`) of `OMA.S_mo_294393.main`:
1. $\mathrm{GL}_4$-substitution equivariance of `sylvesterCubic` realizing the four adjacent
   transpositions generating $S_5$.
2. Factored homogeneity of $\sigma_1, \dots, \sigma_5, \Delta$ yielding exact degrees
   $8, 16, 24, 32, 40, 100$ for $(I_8, \dots, I_{100})$.
3. Factored $S_5$-invariance of $\sigma_1, \dots, \sigma_5$ and skew-invariance of $\Delta$,
   yielding exact invariance of $(I_8, I_{16}, I_{24}, I_{32}, I_{40}, I_{100}^2)$ and
   skew-invariance of $I_{100}$.
4. Universal polynomial recovery of $(\sigma_1, \dots, \sigma_5)$ and explicit bijective
   inversion of `salmonPrimary` on $\sigma_5 \ne 0$ over any field of characteristic $\ne 2$.
5. Constructive field-theoretic non-vanishing characterization of $I_{100}$ and explicit
   evaluations on the Clebsch diagonal surface $(1,1,1,1,1)$ and generic surface $(-2,-1,1,2,3)$.
-/

namespace OMA.P_mo_294393

open OMA.S_mo_294393

/-! ### Section 1: Homogeneity of Elementary Symmetric Polynomials and Vandermonde -/

private lemma sigma_smul {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    sigma1 (a.smul t) = t * sigma1 a ∧
    sigma2 (a.smul t) = t ^ 2 * sigma2 a ∧
    sigma3 (a.smul t) = t ^ 3 * sigma3 a ∧
    sigma4 (a.smul t) = t ^ 4 * sigma4 a ∧
    sigma5 (a.smul t) = t ^ 5 * sigma5 a := by
  simp only [SylvesterCoeffs.smul, sigma1, sigma2, sigma3, sigma4, sigma5]
  exact ⟨by ring, by ring, by ring, by ring, by ring⟩

private lemma vandermonde5_smul {R : Type} [CommRing R] (t : R) (a : SylvesterCoeffs R) :
    vandermonde5 (a.smul t) = t ^ 10 * vandermonde5 a := by
  simp only [SylvesterCoeffs.smul, vandermonde5]
  have h : ∀ x y : R, t * x - t * y = t * (x - y) := fun x y => by ring
  rw [h, h, h, h, h, h, h, h, h, h]
  ring

/-! ### Section 2: Factored S_5-Invariance and Skew-Invariance -/

private lemma inv_of_sigma_vand {R : Type} [CommRing R]
    (τ : SylvesterCoeffs R → SylvesterCoeffs R)
    (h1 : ∀ a, sigma1 (τ a) = sigma1 a)
    (h2 : ∀ a, sigma2 (τ a) = sigma2 a)
    (h3 : ∀ a, sigma3 (τ a) = sigma3 a)
    (h4 : ∀ a, sigma4 (τ a) = sigma4 a)
    (h5 : ∀ a, sigma5 (τ a) = sigma5 a)
    (hv : ∀ a, vandermonde5 (τ a) = -vandermonde5 a) :
    IsPrimaryInvariantSkew100 τ := by
  intro a
  simp only [I8, I16, I24, I32, I40, I100, h1 a, h2 a, h3 a, h4 a, h5 a, hv a]
  exact ⟨trivial, trivial, trivial, trivial, trivial, by ring, by ring⟩

private lemma swap01_inv {R : Type} [CommRing R] :
    IsPrimaryInvariantSkew100 (R := R) swap01 := by
  apply inv_of_sigma_vand
  · intro a; simp only [sigma1, swap01]; ring
  · intro a; simp only [sigma2, swap01]; ring
  · intro a; simp only [sigma3, swap01]; ring
  · intro a; simp only [sigma4, swap01]; ring
  · intro a; simp only [sigma5, swap01]; ring
  · intro a
    simp only [vandermonde5, swap01]
    have h : a.a1 - a.a0 = -(a.a0 - a.a1) := by ring
    rw [h]
    generalize a.a0 - a.a1 = d01
    generalize a.a0 - a.a2 = d02
    generalize a.a0 - a.a3 = d03
    generalize a.a0 - a.a4 = d04
    generalize a.a1 - a.a2 = d12
    generalize a.a1 - a.a3 = d13
    generalize a.a1 - a.a4 = d14
    generalize a.a2 - a.a3 = d23
    generalize a.a2 - a.a4 = d24
    generalize a.a3 - a.a4 = d34
    ring

private lemma swap12_inv {R : Type} [CommRing R] :
    IsPrimaryInvariantSkew100 (R := R) swap12 := by
  apply inv_of_sigma_vand
  · intro a; simp only [sigma1, swap12]; ring
  · intro a; simp only [sigma2, swap12]; ring
  · intro a; simp only [sigma3, swap12]; ring
  · intro a; simp only [sigma4, swap12]; ring
  · intro a; simp only [sigma5, swap12]; ring
  · intro a
    simp only [vandermonde5, swap12]
    have h : a.a2 - a.a1 = -(a.a1 - a.a2) := by ring
    rw [h]
    generalize a.a0 - a.a1 = d01
    generalize a.a0 - a.a2 = d02
    generalize a.a0 - a.a3 = d03
    generalize a.a0 - a.a4 = d04
    generalize a.a1 - a.a2 = d12
    generalize a.a1 - a.a3 = d13
    generalize a.a1 - a.a4 = d14
    generalize a.a2 - a.a3 = d23
    generalize a.a2 - a.a4 = d24
    generalize a.a3 - a.a4 = d34
    ring

private lemma swap23_inv {R : Type} [CommRing R] :
    IsPrimaryInvariantSkew100 (R := R) swap23 := by
  apply inv_of_sigma_vand
  · intro a; simp only [sigma1, swap23]; ring
  · intro a; simp only [sigma2, swap23]; ring
  · intro a; simp only [sigma3, swap23]; ring
  · intro a; simp only [sigma4, swap23]; ring
  · intro a; simp only [sigma5, swap23]; ring
  · intro a
    simp only [vandermonde5, swap23]
    have h : a.a3 - a.a2 = -(a.a2 - a.a3) := by ring
    rw [h]
    generalize a.a0 - a.a1 = d01
    generalize a.a0 - a.a2 = d02
    generalize a.a0 - a.a3 = d03
    generalize a.a0 - a.a4 = d04
    generalize a.a1 - a.a2 = d12
    generalize a.a1 - a.a3 = d13
    generalize a.a1 - a.a4 = d14
    generalize a.a2 - a.a3 = d23
    generalize a.a2 - a.a4 = d24
    generalize a.a3 - a.a4 = d34
    ring

private lemma swap34_inv {R : Type} [CommRing R] :
    IsPrimaryInvariantSkew100 (R := R) swap34 := by
  apply inv_of_sigma_vand
  · intro a; simp only [sigma1, swap34]; ring
  · intro a; simp only [sigma2, swap34]; ring
  · intro a; simp only [sigma3, swap34]; ring
  · intro a; simp only [sigma4, swap34]; ring
  · intro a; simp only [sigma5, swap34]; ring
  · intro a
    simp only [vandermonde5, swap34]
    have h : a.a4 - a.a3 = -(a.a3 - a.a4) := by ring
    rw [h]
    generalize a.a0 - a.a1 = d01
    generalize a.a0 - a.a2 = d02
    generalize a.a0 - a.a3 = d03
    generalize a.a0 - a.a4 = d04
    generalize a.a1 - a.a2 = d12
    generalize a.a1 - a.a3 = d13
    generalize a.a1 - a.a4 = d14
    generalize a.a2 - a.a3 = d23
    generalize a.a2 - a.a4 = d24
    generalize a.a3 - a.a4 = d34
    ring

/-! ### Section 3: Constructive Field Helpers and Bijectivity of `salmonPrimary` -/

private lemma field_one_ne_zero {K : Type} [Field K] : (1 : K) ≠ 0 := by
  intro h10
  obtain ⟨x, y, hxy⟩ := exists_pair_ne K
  apply hxy
  calc x = x * 1 := (mul_one x).symm
    _ = x * 0 := by rw [h10]
    _ = 0 := mul_zero x
    _ = y * 0 := (mul_zero y).symm
    _ = y * 1 := by rw [← h10]
    _ = y := mul_one y

private lemma field_mul_ne_zero {K : Type} [Field K] {u v : K} (hu : u ≠ 0) (hv : v ≠ 0) :
    u * v ≠ 0 := by
  intro h0
  have h1 : (1 : K) = 0 := by
    calc (1 : K) = u * u⁻¹ := (mul_inv_cancel₀ hu).symm
      _ = u * (1 * u⁻¹) := by rw [one_mul]
      _ = u * ((v * v⁻¹) * u⁻¹) := by rw [mul_inv_cancel₀ hv]
      _ = (u * v) * (v⁻¹ * u⁻¹) := by ring
      _ = 0 * (v⁻¹ * u⁻¹) := by rw [h0]
      _ = 0 := zero_mul _
  exact field_one_ne_zero h1

private lemma field_pow_ne_zero {K : Type} [Field K] {u : K} (hu : u ≠ 0) :
    ∀ n : Nat, u ^ n ≠ 0
  | 0 => by rw [pow_zero]; exact field_one_ne_zero
  | n + 1 => by
      rw [pow_succ]
      exact field_mul_ne_zero (field_pow_ne_zero hu n) hu

private lemma field_sub_ne_zero {K : Type} [Field K] {u v : K} (h : u ≠ v) : u - v ≠ 0 := by
  intro h0
  apply h
  calc u = (u - v) + v := by ring
    _ = 0 + v := by rw [h0]
    _ = v := zero_add v

private lemma field_inv_cancel_eq {K : Type} [Field K] {u v c : K} (hc : c ≠ 0)
    (h : u * c = v) : u = v * c⁻¹ := by
  calc u = u * (c * c⁻¹) := by rw [mul_inv_cancel₀ hc, mul_one]
    _ = (u * c) * c⁻¹ := by ring
    _ = v * c⁻¹ := by rw [h]

private lemma salmonPrimary_bijective {K : Type} [Field K] (h2 : (2 : K) ≠ 0)
    (s v8 v16 v24 v32 : K) (hs : s ≠ 0) :
    ∃ q : K × K × K × K,
      salmonPrimary q.1 q.2.1 q.2.2.1 q.2.2.2 s = (v8, v16, v24, v32, s ^ 8) ∧
      ∀ q' : K × K × K × K,
        salmonPrimary q'.1 q'.2.1 q'.2.2.1 q'.2.2.2 s = (v8, v16, v24, v32, s ^ 8) →
          q' = q := by
  have hs3 : s ^ 3 ≠ 0 := field_pow_ne_zero hs 3
  have hs4 : s ^ 4 ≠ 0 := field_pow_ne_zero hs 4
  have hs6 : s ^ 6 ≠ 0 := field_pow_ne_zero hs 6
  have h4 : (4 : K) ≠ 0 := by
    have h4eq : (4 : K) = 2 * 2 := by ring
    rw [h4eq]
    exact field_mul_ne_zero h2 h2
  have h4s : 4 * s ≠ 0 := field_mul_ne_zero h4 hs
  let s1 : K := v16 * (s ^ 3)⁻¹
  let s2 : K := v32 * (s ^ 6)⁻¹
  let s4 : K := v24 * (s ^ 4)⁻¹
  let s3 : K := (s4 ^ 2 - v8) * (4 * s)⁻¹
  refine ⟨(s1, s2, s3, s4), ?_, ?_⟩
  · simp only [salmonPrimary]
    have h1 : s1 * s ^ 3 = v16 := by
      dsimp only [s1]
      calc v16 * (s ^ 3)⁻¹ * s ^ 3 = v16 * (s ^ 3 * (s ^ 3)⁻¹) := by ring
        _ = v16 := by rw [mul_inv_cancel₀ hs3, mul_one]
    have h2' : s2 * s ^ 6 = v32 := by
      dsimp only [s2]
      calc v32 * (s ^ 6)⁻¹ * s ^ 6 = v32 * (s ^ 6 * (s ^ 6)⁻¹) := by ring
        _ = v32 := by rw [mul_inv_cancel₀ hs6, mul_one]
    have h4' : s4 * s ^ 4 = v24 := by
      dsimp only [s4]
      calc v24 * (s ^ 4)⁻¹ * s ^ 4 = v24 * (s ^ 4 * (s ^ 4)⁻¹) := by ring
        _ = v24 := by rw [mul_inv_cancel₀ hs4, mul_one]
    have h3 : s4 ^ 2 - 4 * s3 * s = v8 := by
      dsimp only [s3]
      have hmul : 4 * ((s4 ^ 2 - v8) * (4 * s)⁻¹) * s = s4 ^ 2 - v8 := by
        calc 4 * ((s4 ^ 2 - v8) * (4 * s)⁻¹) * s = (s4 ^ 2 - v8) * ((4 * s) * (4 * s)⁻¹) := by
              ring
          _ = s4 ^ 2 - v8 := by rw [mul_inv_cancel₀ h4s, mul_one]
      rw [hmul]
      ring
    rw [h3, h1, h4', h2']
  · rintro ⟨t1, t2, t3, t4⟩ hq
    simp only [salmonPrimary, Prod.mk.injEq] at hq
    rcases hq with ⟨he8, he16, he24, he32, _⟩
    have ht1 : t1 = s1 := field_inv_cancel_eq hs3 he16
    have ht2 : t2 = s2 := field_inv_cancel_eq hs6 he32
    have ht4 : t4 = s4 := field_inv_cancel_eq hs4 he24
    have ht3 : t3 = s3 := by
      apply field_inv_cancel_eq h4s
      rw [← ht4]
      calc t3 * (4 * s) = t4 ^ 2 - (t4 ^ 2 - 4 * t3 * s) := by ring
        _ = t4 ^ 2 - v8 := by rw [he8]
    rw [ht1, ht2, ht3, ht4]

/-! ### Section 4: Non-Vanishing of `I100` and Concrete Surface Evaluations -/

private lemma i100_ne_zero_iff {K : Type} [Field K] (a : SylvesterCoeffs K) :
    I100 a ≠ 0 ↔ sigma5 a ≠ 0 ∧ AllDistinct5 a := by
  constructor
  · intro hne
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h0; apply hne; simp only [I100, h0]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
    · intro h0; apply hne; simp only [I100, vandermonde5, h0, sub_self]; ring
  · rintro ⟨hs5, h01, h02, h03, h04, h12, h13, h14, h23, h24, h34⟩
    simp only [I100, vandermonde5]
    refine field_mul_ne_zero (field_pow_ne_zero hs5 18) ?_
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h34)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h24)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h23)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h14)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h13)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h12)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h04)
    refine field_mul_ne_zero ?_ (field_sub_ne_zero h03)
    exact field_mul_ne_zero (field_sub_ne_zero h01) (field_sub_ne_zero h02)

private lemma benchmark_evaluations (R : Type) [CommRing R] :
    let clebsch : SylvesterCoeffs R := ⟨1, 1, 1, 1, 1⟩
    let generic : SylvesterCoeffs R := ⟨-2, -1, 1, 2, 3⟩
    I8 clebsch = -15 ∧ I16 clebsch = 5 ∧ I24 clebsch = 5 ∧
    I32 clebsch = 10 ∧ I40 clebsch = 1 ∧ I100 clebsch = 0 ∧
    I8 generic = 736 ∧ I40 generic = 12 ^ 8 ∧ I100 generic = 12 ^ 18 * 2880 := by
  intro clebsch generic
  have hc1 : sigma1 clebsch = 5 := by simp only [clebsch, sigma1]; ring
  have hc2 : sigma2 clebsch = 10 := by simp only [clebsch, sigma2]; ring
  have hc3 : sigma3 clebsch = 10 := by simp only [clebsch, sigma3]; ring
  have hc4 : sigma4 clebsch = 5 := by simp only [clebsch, sigma4]; ring
  have hc5 : sigma5 clebsch = 1 := by simp only [clebsch, sigma5]; ring
  have hcv : vandermonde5 clebsch = 0 := by simp only [clebsch, vandermonde5]; ring
  have hg3 : sigma3 generic = -15 := by simp only [generic, sigma3]; ring
  have hg4 : sigma4 generic = 4 := by simp only [generic, sigma4]; ring
  have hg5 : sigma5 generic = 12 := by simp only [generic, sigma5]; ring
  have hgv : vandermonde5 generic = 2880 := by simp only [generic, vandermonde5]; ring
  simp only [I8, I16, I24, I32, I40, I100, hc1, hc2, hc3, hc4, hc5, hcv, hg3, hg4, hg5, hgv]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring, by ring, trivial, trivial⟩

end OMA.P_mo_294393

theorem OMA.solution : type_of% @OMA.S_mo_294393.main := by
  open OMA.S_mo_294393 OMA.P_mo_294393 in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ a x y z w
    simp only [sylvesterCubic, swap01, swap12, swap23, swap34]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · intro R _ t a
    rcases sigma_smul t a with ⟨h1, h2, h3, h4, h5⟩
    have hv := vandermonde5_smul t a
    simp only [I8, I16, I24, I32, I40, I100, h1, h2, h3, h4, h5, hv]
    exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
  · intro R _
    exact ⟨swap01_inv, swap12_inv, swap23_inv, swap34_inv⟩
  · intro R _ a
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    simp only [I8, I24, I40]
    ring
  · intro K _ h2 s v8 v16 v24 v32 hs
    exact salmonPrimary_bijective h2 s v8 v16 v24 v32 hs
  · intro K _ a
    exact i100_ne_zero_iff a
  · intro R _
    exact benchmark_evaluations R
