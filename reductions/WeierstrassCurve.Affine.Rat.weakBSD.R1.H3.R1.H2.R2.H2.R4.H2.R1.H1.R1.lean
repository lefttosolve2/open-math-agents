import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1
import Mathlib

-- Reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1.R1 of step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1
-- Credit: @dzanis-codes

-- Step WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1.H1: hypothesis H1 of reduction WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H2.R4.H2.R1
-- Credit: @dzanis-codes
-- H1 := ∀ (A : ℤ), A ≠ 0 →     let E : WeierstrassCurve.Affine ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩     ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧       ∃ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,         let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))         (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.toComplex u.val = 1) ∧         (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →           χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) ∧         let b := fun n : ℕ ↦           (∑' z : GaussianInt, if z.norm = (n : ℤ) then χ (q z) * GaussianInt.toComplex z else 0) / 4         b 1 = 1 ∧ (∀ a b' : ℕ, a.Coprime b' → b (a*b') = b a * b b') ∧         ∀ p : ℕ, p.Prime → ∀ k : ℕ, 1 ≤ k → b (p^k) = (E.LFunction (p^k) : ℂ)

open Finset

namespace CMHecke

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The quadratic character sum of an odd function vanishes when `-1` is a non-square. -/
lemma sum_quadraticChar_odd_eq_zero (hneg : quadraticChar F (-1) = -1)
    (f : F → F) (hf : ∀ x, f (-x) = -f x) :
    ∑ x : F, quadraticChar F (f x) = 0 := by
  have h : ∑ x : F, quadraticChar F (f x) = -∑ x : F, quadraticChar F (f x) := by
    calc ∑ x : F, quadraticChar F (f x) = ∑ x : F, quadraticChar F (f (-x)) :=
          (Fintype.sum_equiv (Equiv.neg F) _ _ (fun x => rfl)).symm
      _ = ∑ x : F, (-quadraticChar F (f x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [hf, neg_eq_neg_one_mul, map_mul, hneg, neg_one_mul]
      _ = -∑ x : F, quadraticChar F (f x) := by rw [Finset.sum_neg_distrib]
  omega

/-- Number of affine points of `y^2 = f x` as a character sum. -/
lemma card_sq_eq_fun (hF : ringChar F ≠ 2) (f : F → F) :
    ((Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = f xy.1).card : ℤ) =
      Fintype.card F + ∑ x : F, quadraticChar F (f x) := by
  rw [Finset.card_filter, ← Finset.univ_product_univ, Finset.sum_product]
  push_cast
  have : ∀ x : F, (∑ y : F, if y ^ 2 = f x then (1 : ℤ) else 0) =
      quadraticChar F (f x) + 1 := by
    intro x
    rw [← quadraticChar_card_sqrts hF (f x)]
    rw [Finset.sum_boole]
    congr 2
    ext y; simp
  rw [Finset.sum_congr rfl fun x _ => this x, Finset.sum_add_distrib]
  simp [add_comm]

/-- (C1) For `-1` a non-square (e.g. `F = ZMod p`, `p ≡ 3 mod 4`), the curve
`y^2 = x^3 + a x` has exactly `#F` affine points. -/
theorem card_affine_x3_add_ax (hF : ringChar F ≠ 2) (hneg : quadraticChar F (-1) = -1) (a : F) :
    (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1).card =
      Fintype.card F := by
  have h := card_sq_eq_fun hF (fun x => x ^ 3 + a * x)
  rw [sum_quadraticChar_odd_eq_zero hneg _ (fun x => by ring), add_zero] at h
  exact_mod_cast h


/-- (C1) over `ZMod p`, `p ≡ 3 mod 4`: `#{y^2 = x^3 + a x} = p`, i.e. `a_p = 0`. -/
theorem card_affine_x3_add_ax_zmod {p : ℕ} [Fact p.Prime] (hp : p % 4 = 3) (a : ZMod p) :
    (Finset.univ.filter fun xy : ZMod p × ZMod p => xy.2 ^ 2 = xy.1 ^ 3 + a * xy.1).card = p := by
  have h2 : ringChar (ZMod p) ≠ 2 := by
    rw [ZMod.ringChar_zmod_n]; omega
  have hneg : quadraticChar (ZMod p) (-1) = -1 := by
    rw [quadraticChar_neg_one h2, ZMod.card, ZMod.χ₄_nat_three_mod_four hp]
  simpa [ZMod.card] using card_affine_x3_add_ax h2 hneg a

end CMHecke

namespace CMHecke

open GaussianInt

/-- If a rational prime divides `z` in `ℤ[i]`... helper: `p ∣ star z → p ∣ z`. -/
lemma natCast_dvd_of_dvd_star {p : ℕ} {z : GaussianInt} (h : (p : GaussianInt) ∣ star z) :
    (p : GaussianInt) ∣ z := by
  obtain ⟨w, hw⟩ := h
  refine ⟨star w, ?_⟩
  have := congrArg star hw
  simpa [star_mul, mul_comm] using this

/-- Inert primes: an element of norm `p ^ k` with `p ≡ 3 mod 4` is a unit times
`p ^ (k / 2)`, and `k` is even. -/
theorem norm_eq_pow_of_mod_four_eq_three (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) :
    ∀ (k : ℕ) (z : GaussianInt), z.norm = (p : ℤ) ^ k →
      Even k ∧ ∃ u : GaussianIntˣ, z = u * (p : GaussianInt) ^ (k / 2) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro z hz
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨⟨0, rfl⟩, ?_⟩
    have hu : IsUnit z := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp (by simpa using hz)
    exact ⟨hu.unit, by simp⟩
  · have hprime : Prime (p : GaussianInt) :=
      GaussianInt.prime_of_nat_prime_of_mod_four_eq_three p hp3
    have hdvd : (p : GaussianInt) ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, hz]
      obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
      exact ⟨(p : GaussianInt) ^ j, by push_cast; ring⟩
    have hz' : (p : GaussianInt) ∣ z := by
      rcases hprime.dvd_or_dvd hdvd with h | h
      · exact h
      · exact natCast_dvd_of_dvd_star h
    obtain ⟨w, rfl⟩ := hz'
    have hnorm : (w.norm) * (p : ℤ) ^ 2 = (p : ℤ) ^ k := by
      rw [← hz, Zsqrtd.norm_mul]
      have : (p : GaussianInt).norm = (p : ℤ) ^ 2 := by
        rw [show (p : GaussianInt) = ((p : ℤ) : GaussianInt) by norm_cast, Zsqrtd.norm_intCast]
        ring
      rw [this]; ring
    have hp1 : (1 : ℤ) < p := by exact_mod_cast hp.out.one_lt
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      have hw0 : w.norm ≠ 0 := by
        intro h0; rw [h0] at hnorm; simp at hnorm; omega
      have hwpos : 0 < w.norm := lt_of_le_of_ne (GaussianInt.norm_nonneg w) (Ne.symm hw0)
      nlinarith
    have hw : w.norm = (p : ℤ) ^ (k - 2) := by
      have hpk : (p : ℤ) ^ k = (p : ℤ) ^ (k - 2) * (p : ℤ) ^ 2 := by
        rw [← pow_add]; congr 1; omega
      rw [hpk] at hnorm
      exact mul_right_cancel₀ (pow_ne_zero 2 (by omega)) hnorm
    obtain ⟨he, u, hu⟩ := ih (k - 2) (by omega) w hw
    refine ⟨by
      obtain ⟨r, hr⟩ := he
      exact ⟨r + 1, by omega⟩, u, ?_⟩
    rw [hu]
    have : k / 2 = (k - 2) / 2 + 1 := by omega
    rw [this, pow_succ]; ring

end CMHecke

namespace CMHecke


lemma norm_eq_re_im (z : GaussianInt) : z.norm = z.re * z.re + z.im * z.im := by
  rw [Zsqrtd.norm_def]; ring

lemma mem_gaussBox_of_norm {n : ℕ} {z : GaussianInt} (h : z.norm = (n : ℤ)) : z ∈ ((Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ) ×ˢ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt)) := by
  rw [norm_eq_re_im] at h
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_Icc, Prod.exists]
  refine ⟨z.re, z.im, ⟨⟨?_, ?_⟩, ?_, ?_⟩, rfl⟩ <;> nlinarith [sq_nonneg z.re, sq_nonneg z.im,
    sq_nonneg (z.re - 1), sq_nonneg (z.re + 1), sq_nonneg (z.im - 1), sq_nonneg (z.im + 1)]

/-- The norm-sums defining `b n` are finite sums. -/
lemma tsum_norm_eq_sum (n : ℕ) (f : GaussianInt → ℂ) :
    (∑' z : GaussianInt, if z.norm = (n : ℤ) then f z else 0) =
      ∑ z ∈ (((Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ) ×ˢ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = (n : ℤ)), f z := by
  rw [Finset.sum_filter]
  apply tsum_eq_sum
  intro z hz
  rw [if_neg]
  exact fun h => hz (mem_gaussBox_of_norm h)


lemma norm_eq_one_iff_mem (z : GaussianInt) :
    z.norm = 1 ↔ z = 1 ∨ z = -1 ∨ z = ⟨0, 1⟩ ∨ z = ⟨0, -1⟩ := by
  rw [norm_eq_re_im]
  constructor
  · intro h
    have hr : z.re = 0 ∨ z.re = 1 ∨ z.re = -1 := by
      have : z.re * z.re ≤ 1 := by nlinarith [mul_self_nonneg z.im]
      have h1 : -1 ≤ z.re := by nlinarith
      have h2 : z.re ≤ 1 := by nlinarith
      omega
    rcases hr with hr | hr | hr
    · have : z.im = 1 ∨ z.im = -1 := by
        rw [hr] at h
        have : z.im * z.im = 1 := by linarith
        rcases Int.eq_one_or_neg_one_of_mul_eq_one this with h' | h' <;> simp [h']
      rcases this with hi | hi
      · right; right; left; exact Zsqrtd.ext hr hi
      · right; right; right; exact Zsqrtd.ext hr hi
    · have : z.im = 0 := by rw [hr] at h; nlinarith [mul_self_nonneg z.im]
      left; exact Zsqrtd.ext (by simp [hr]) (by simp [this])
    · have : z.im = 0 := by rw [hr] at h; nlinarith [mul_self_nonneg z.im]
      right; left; exact Zsqrtd.ext (by simp [hr]) (by simp [this])
  · rintro (rfl | rfl | rfl | rfl) <;> simp

/-- `b 1 = 1` for any `χ` with `χ(u) u = 1` on units. -/
theorem b_one {m : ℕ}
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hunit : ∀ u : GaussianIntˣ,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) u.val) *
        GaussianInt.toComplex u.val = 1) :
    (∑' z : GaussianInt, if z.norm = ((1 : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4 = 1 := by
  have h : ∀ z : GaussianInt, z.norm = ((1 : ℕ) : ℤ) →
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
        GaussianInt.toComplex z = 1 := by
    intro z hz
    have hu : IsUnit z := (Zsqrtd.norm_eq_one_iff' (by norm_num) z).mp (by simpa using hz)
    simpa using hunit hu.unit
  have hset : (((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ)) =
      {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hz⟩; exact (norm_eq_one_iff_mem z).mp (by simpa using hz)
    · intro hz
      have hz' : z.norm = ((1 : ℕ) : ℤ) := by simpa using (norm_eq_one_iff_mem z).mpr hz
      exact ⟨mem_gaussBox_of_norm hz', hz'⟩
  rw [tsum_norm_eq_sum, Finset.sum_congr rfl (fun z hz => h z (Finset.mem_filter.mp hz).2),
    hset]
  rw [Finset.sum_const, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair]
  · norm_num
  · decide
  · decide
  · decide

end CMHecke

namespace CMHecke

lemma card_norm_one : ((((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ))).card = 4 := by
  have hset : (((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ)) =
      {1, -1, ⟨0, 1⟩, ⟨0, -1⟩} := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨-, hz⟩; exact (norm_eq_one_iff_mem z).mp (by simpa using hz)
    · intro hz
      have hz' : z.norm = ((1 : ℕ) : ℤ) := by simpa using (norm_eq_one_iff_mem z).mpr hz
      exact ⟨mem_gaussBox_of_norm hz', hz'⟩
  rw [hset, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_pair]
  · decide
  · decide
  · decide

/-- Inert primes: `b (p ^ k) = (χ(p) p) ^ (k / 2)` for even `k`, `0` for odd `k`. -/
theorem b_inert (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3) {m : ℕ}
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hunit : ∀ u : GaussianIntˣ,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) u.val) *
        GaussianInt.toComplex u.val = 1) (k : ℕ) :
    (∑' z : GaussianInt, if z.norm = ((p ^ k : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4 =
      if Even k then
        (χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) (p : GaussianInt))
          * (p : ℂ)) ^ (k / 2) else 0 := by
  set q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
  have hval : ∀ z : GaussianInt, z.norm = ((p ^ k : ℕ) : ℤ) →
      Even k ∧ χ (q z) * GaussianInt.toComplex z = (χ (q (p : GaussianInt)) * (p : ℂ)) ^ (k / 2) := by
    intro z hz
    obtain ⟨he, u, rfl⟩ := norm_eq_pow_of_mod_four_eq_three p hp3 k z (by simpa using hz)
    refine ⟨he, ?_⟩
    have hc : GaussianInt.toComplex (p : GaussianInt) = (p : ℂ) := map_natCast _ _
    rw [map_mul q, map_pow q, map_mul χ, map_pow χ, map_mul GaussianInt.toComplex,
      map_pow GaussianInt.toComplex, hc]
    calc χ (q u.val) * χ (q (p : GaussianInt)) ^ (k / 2) *
          (GaussianInt.toComplex u.val * (p : ℂ) ^ (k / 2))
        = (χ (q u.val) * GaussianInt.toComplex u.val) *
            (χ (q (p : GaussianInt)) * (p : ℂ)) ^ (k / 2) := by ring
      _ = _ := by rw [hunit u, one_mul]
  rw [tsum_norm_eq_sum]
  split_ifs with hk
  · rw [Finset.sum_congr rfl (fun z hz => (hval z (Finset.mem_filter.mp hz).2).2),
      Finset.sum_const]
    obtain ⟨j, hj⟩ := hk
    have hk2 : k / 2 = j := by omega
    have hcard : ((((Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ) ×ˢ Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((p ^ k : ℕ) : ℤ))).card = 4 := by
      have hpj : ((p : GaussianInt) ^ j) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hp.out.ne_zero)
      have himg : (((Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ) ×ˢ Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((p ^ k : ℕ) : ℤ)) =
          ((((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ))).image
            (fun w => w * (p : GaussianInt) ^ j) := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨-, hz⟩
          obtain ⟨-, u, rfl⟩ := norm_eq_pow_of_mod_four_eq_three p hp3 k _ (by simpa using hz)
          have hu1 : (u.val).norm = ((1 : ℕ) : ℤ) := by
            have := (Zsqrtd.norm_eq_one_iff' (d := -1) (by norm_num) u.val).mpr u.isUnit
            simpa using this
          exact ⟨u.val, ⟨Finset.mem_image.mp (mem_gaussBox_of_norm hu1), hu1⟩, by rw [hk2]⟩
        · rintro ⟨w, ⟨-, hw⟩, rfl⟩
          have hn : (w * (p : GaussianInt) ^ j).norm = ((p ^ k : ℕ) : ℤ) := by
            rw [Zsqrtd.norm_mul, hw,
              show (p : GaussianInt) ^ j = (((p : ℤ) ^ j : ℤ) : GaussianInt) by push_cast; rfl,
              Zsqrtd.norm_intCast]
            push_cast; rw [hj]; ring
          exact ⟨Finset.mem_image.mp (mem_gaussBox_of_norm hn), hn⟩
      rw [himg, Finset.card_image_of_injective _ (mul_left_injective₀ hpj), card_norm_one]
    rw [hcard]; ring
  · rw [Finset.sum_eq_zero]
    · simp
    · intro z hz
      exact absurd (hval z (Finset.mem_filter.mp hz).2).1 hk

end CMHecke

namespace CMHecke

open Finset

/-- `S k = ∑_{j ≤ k} α^j β^(k-j)` satisfies `S (k+1) = α^(k+1) + β S k`. -/
lemma geomSum_succ (α β : ℂ) (k : ℕ) :
    ∑ j ∈ range (k + 2), α ^ j * β ^ (k + 1 - j) =
      α ^ (k + 1) + β * ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j) := by
  rw [sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm, mul_sum]
  congr 1
  refine sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
  rw [show k + 1 - j = (k - j) + 1 by omega, pow_succ]
  ring

/-- (B2) A sequence with `c 0 = 1`, `c 1 = α + β`, `c (k+2) = (α+β) c (k+1) - αβ c k`
is `c k = ∑_{j ≤ k} α^j β^(k-j)`. -/
theorem quad_rec_eq_geomSum {c : ℕ → ℂ} {α β : ℂ} (h0 : c 0 = 1) (h1 : c 1 = α + β)
    (hrec : ∀ k, c (k + 2) = (α + β) * c (k + 1) - α * β * c k) :
    ∀ k, c k = ∑ j ∈ range (k + 1), α ^ j * β ^ (k - j) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => simp [h0]
  | 1, _ => rw [h1]; simp [sum_range_succ]; ring
  | k + 2, ih =>
    rw [hrec, ih (k + 1) (by omega), ih k (by omega), geomSum_succ α β (k + 1),
      geomSum_succ α β k]
    ring

/-- Inert case of the recurrence (`a = 0`): `c k = (-q)^(k/2)` for even `k`, else `0`. -/
theorem quad_rec_inert {c : ℕ → ℂ} {q : ℂ} (h0 : c 0 = 1) (h1 : c 1 = 0)
    (hrec : ∀ k, c (k + 2) = - q * c k) :
    ∀ k, c k = if Even k then (-q) ^ (k / 2) else 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  match k, ih with
  | 0, _ => simp [h0]
  | 1, _ => simp [h1]
  | k + 2, ih =>
    rw [hrec, ih k (by omega)]
    by_cases hk : Even k
    · have hk2 : Even (k + 2) := by obtain ⟨r, hr⟩ := hk; exact ⟨r + 1, by omega⟩
      rw [if_pos hk, if_pos hk2, show (k + 2) / 2 = k / 2 + 1 by omega, pow_succ]
      ring
    · have hk2 : ¬ Even (k + 2) := by
        intro ⟨r, hr⟩; exact hk ⟨r - 1, by omega⟩
      rw [if_neg hk, if_neg hk2, mul_zero]

end CMHecke

namespace CMHecke

open NumberField IsDedekindDomain

-- Adapted from the merged proof proofs/WeierstrassCurve.Affine.Rat.weakBSD.R2.H2.lean
-- (`residueField_card_eq_prime` and the `hval` block of `LFunction_rat_props`).
lemma residueField_card_eq_prime (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nat.card (IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ)) =
      (Rat.HeightOneSpectrum.primesEquiv v : ℕ) := by
  let p : Nat.Primes := Rat.HeightOneSpectrum.primesEquiv v
  let : Fact (p : ℕ).Prime := ⟨p.2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[p] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  let e : IsLocalRing.ResidueField (v.adicCompletionIntegers ℚ) ≃+* ZMod p :=
    (IsLocalRing.ResidueField.mapEquiv e₁).trans PadicInt.residueField
  rw [Nat.card_congr e.toEquiv, Nat.card_zmod]

open scoped Classical in
/-- (L1) The coefficient of the L-function of a rational Weierstrass curve at `p ^ k` is the
`k`-th coefficient of the local power series at the place of `p`. -/
theorem LFunction_prime_pow (E : WeierstrassCurve ℚ) (p' : Nat.Primes) (k : ℕ) :
    E.LFunction ((p' : ℕ) ^ k) =
      PowerSeries.coeff k
        ((E.baseChange (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)).localPowerSeries
          (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ)) := by
  let q : HeightOneSpectrum (𝓞 ℚ) → ℕ := fun v => (Rat.HeightOneSpectrum.primesEquiv v : ℕ)
  let g : HeightOneSpectrum (𝓞 ℚ) → PowerSeries ℤ := fun v =>
    (E.baseChange (v.adicCompletion ℚ)).localPowerSeries (v.adicCompletionIntegers ℚ)
  let loc : HeightOneSpectrum (𝓞 ℚ) → ArithmeticFunction ℤ := fun v =>
    ArithmeticFunction.ofPowerSeries (q v) (g v)
  have hloc_eq : ∀ v : HeightOneSpectrum (𝓞 ℚ),
      (E.baseChange (v.adicCompletion ℚ)).localEulerFactor (v.adicCompletionIntegers ℚ) = loc v := by
    intro v
    unfold WeierstrassCurve.localEulerFactor
    rw [residueField_card_eq_prime v]
  have hL_eq : E.LFunction = ArithmeticFunction.eulerProduct loc := by
    unfold WeierstrassCurve.LFunction
    congr 1; funext v; exact hloc_eq v
  have hg_const : ∀ v, (g v).constantCoeff = 1 := fun v => by
    dsimp [g, WeierstrassCurve.localPowerSeries]
    exact PowerSeries.constantCoeff_invOfUnit _ 1
  have hq_inj : Function.Injective q :=
    Subtype.val_injective.comp (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).injective
  have hNorth : Northcott q := by
    refine ⟨fun B => ?_⟩
    exact Set.Finite.preimage hq_inj.injOn (Set.finite_Iic B)
  show E.LFunction ((p' : ℕ) ^ k) =
    PowerSeries.coeff k (g ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'))
  set p : ℕ := p'.1
  have hp : p.Prime := p'.2
  let v₀ : HeightOneSpectrum (𝓞 ℚ) :=
    (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p'
  have hqv₀ : q v₀ = p := by
    dsimp [q, v₀]
    rw [(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply p']
  have htend := ArithmeticFunction.tendsTo_eulerProduct_ofPowerSeries q g hg_const (p ^ k)
  obtain ⟨s₀, hs₀⟩ := Filter.eventually_atTop.mp htend
  let s : Finset (HeightOneSpectrum (𝓞 ℚ)) := insert v₀ s₀
  have hs_eq : (∏ v ∈ s, loc v) (p ^ k) = E.LFunction (p ^ k) := by
    rw [hL_eq]
    exact hs₀ s (Finset.subset_insert v₀ s₀)
  rw [← hs_eq]
  have hsplit : ∏ v ∈ s, loc v = loc v₀ * ∏ v ∈ s.erase v₀, loc v := by
    rw [← Finset.mul_prod_erase s loc (Finset.mem_insert_self v₀ s₀)]
  have hother : ∀ (t : Finset (HeightOneSpectrum (𝓞 ℚ))), v₀ ∉ t →
      ∀ m : ℕ, m ∣ p ^ k → (∏ v ∈ t, loc v) m = if m = 1 then 1 else 0 := by
    intro t ht
    induction t using Finset.induction_on with
    | empty =>
      intro m _
      simp [ArithmeticFunction.one_apply]
    | insert v t' hvt' ih =>
      intro m hm
      have hv_ne : v ≠ v₀ := fun h => ht (h ▸ Finset.mem_insert_self v t')
      have hqv_ne : q v ≠ p := fun h => hv_ne (hq_inj (h.trans hqv₀.symm))
      have hqv_prime : (q v).Prime := (Rat.HeightOneSpectrum.primesEquiv v).2
      have hv₀_not' : v₀ ∉ t' := fun h => ht (Finset.mem_insert_of_mem h)
      rw [Finset.prod_insert hvt', ArithmeticFunction.mul_apply]
      have hterm : ∀ d ∈ m.divisorsAntidiagonal,
          loc v d.1 * (∏ w ∈ t', loc w) d.2 =
            if d = (1, 1) ∧ m = 1 then 1 else 0 := by
        intro d hd
        obtain ⟨hd_mul, hm0⟩ := Nat.mem_divisorsAntidiagonal.mp hd
        have hd2_dvd : d.2 ∣ p ^ k := (Dvd.intro_left d.1 hd_mul).trans hm
        rw [ih hv₀_not' d.2 hd2_dvd]
        by_cases hd2 : d.2 = 1
        · rw [if_pos hd2, mul_one]
          have hd1_eq : d.1 = m := by rw [hd2, mul_one] at hd_mul; exact hd_mul
          by_cases hm1 : m = 1
          · subst hm1
            have hd1 : d.1 = 1 := hd1_eq
            have hd_pair : d = (1, 1) := Prod.ext hd1 hd2
            rw [if_pos ⟨hd_pair, rfl⟩, hd1, ArithmeticFunction.ofPowerSeries_apply_one, hg_const]
          · rw [if_neg (fun h => hm1 h.2)]
            rw [ArithmeticFunction.ofPowerSeries_apply hqv_prime.one_lt, Function.extend_apply']
            · rfl
            · rintro ⟨j, hj⟩
              have hj0 : j ≠ 0 := by
                intro hj0; subst hj0; rw [pow_zero] at hj; exact hm1 (hd1_eq.symm.trans hj.symm)
              have hqv_dvd_m : q v ∣ m := by
                rw [← hd1_eq, ← hj]
                exact dvd_pow_self (q v) hj0
              have hqv_dvd_pk : q v ∣ p ^ k := hqv_dvd_m.trans hm
              have hqv_dvd_p : q v ∣ p := hqv_prime.dvd_of_dvd_pow hqv_dvd_pk
              exact hqv_ne ((Nat.prime_dvd_prime_iff_eq hqv_prime hp).mp hqv_dvd_p)
        · rw [if_neg hd2, mul_zero, if_neg]
          rintro ⟨rfl, _⟩; exact hd2 rfl
      rw [Finset.sum_congr rfl hterm]
      by_cases hm1 : m = 1
      · subst hm1
        rw [if_pos rfl, Finset.sum_eq_single (1, 1)]
        · simp
        · intro d _ hd1; simp [hd1]
        · intro h; exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one 1, one_ne_zero⟩)).elim
      · rw [if_neg hm1]
        exact Finset.sum_eq_zero fun d _ => by simp [hm1]
  rw [hsplit, ArithmeticFunction.mul_apply]
  rw [Finset.sum_eq_single (p ^ k, 1)]
  · rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) 1 (one_dvd _), if_pos rfl, mul_one]
    dsimp [loc]
    rw [hqv₀, ArithmeticFunction.ofPowerSeries_apply_pow hp.one_lt]
  · intro d hd hd_ne
    obtain ⟨hd_mul, _⟩ := Nat.mem_divisorsAntidiagonal.mp hd
    have hd2_dvd : d.2 ∣ p ^ k := Dvd.intro_left d.1 hd_mul
    rw [hother (s.erase v₀) (Finset.notMem_erase v₀ s) d.2 hd2_dvd]
    by_cases hd2 : d.2 = 1
    · exfalso
      rw [hd2, mul_one] at hd_mul
      exact hd_ne (Prod.ext hd_mul hd2)
    · rw [if_neg hd2, mul_zero]
  · intro h
    exact (h (Nat.mem_divisorsAntidiagonal.mpr ⟨mul_one _, pow_ne_zero k hp.ne_zero⟩)).elim

end CMHecke

namespace CMHecke

open Polynomial

/-- Local power series coefficients when the local polynomial is `1` (additive reduction). -/
lemma localPowerSeries_coeff_of_localPolynomial_eq_one
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K)
    (h : W.localPolynomial R = 1) (k : ℕ) (hk : 1 ≤ k) :
    PowerSeries.coeff k (W.localPowerSeries R) = 0 := by
  unfold WeierstrassCurve.localPowerSeries
  rw [h]
  have hmul : ((1 : ℤ[X]) : PowerSeries ℤ) * PowerSeries.invOfUnit ((1 : ℤ[X]) : PowerSeries ℤ) 1
      = 1 := PowerSeries.mul_invOfUnit _ 1 (by simp)
  rw [Polynomial.coe_one, one_mul] at hmul
  rw [Polynomial.coe_one] at *
  rw [hmul, PowerSeries.coeff_one, if_neg (by omega)]

lemma coeff_invOfUnit_quad_rec (a q : ℤ) :
    let φ : PowerSeries ℤ := ((1 - C a * X + C q * X ^ 2 : ℤ[X]) : PowerSeries ℤ)
    let g := PowerSeries.invOfUnit φ 1
    PowerSeries.coeff 0 g = 1 ∧
    PowerSeries.coeff 1 g = a ∧
    ∀ k : ℕ, PowerSeries.coeff (k + 2) g =
      a * PowerSeries.coeff (k + 1) g - q * PowerSeries.coeff k g := by
  intro φ g
  have hφ : φ = 1 - PowerSeries.C a * PowerSeries.X + PowerSeries.C q * PowerSeries.X ^ 2 := by
    dsimp only [φ]
    rw [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_mul,
      Polynomial.coe_pow, Polynomial.coe_C, Polynomial.coe_C]
    simp
  have hconst : PowerSeries.constantCoeff φ = 1 := by
    rw [hφ]; simp
  have hmul : φ * g = 1 := PowerSeries.mul_invOfUnit φ 1 hconst
  have hg0 : PowerSeries.coeff 0 g = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff]
    exact PowerSeries.constantCoeff_invOfUnit φ 1
  have hX2 : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X ^ 2 * g) = PowerSeries.coeff n g := by
    intro n
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_succ_X_mul]
  have hX2_1 : PowerSeries.coeff 1 (PowerSeries.X ^ 2 * g) = 0 := by
    rw [pow_two, mul_assoc, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_zero_X_mul]
  have hg1 : PowerSeries.coeff 1 g = a := by
    have hc := congrArg (PowerSeries.coeff 1) hmul
    rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2_1,
      PowerSeries.coeff_one] at hc
    simp only [Nat.one_ne_zero, ↓reduceIte, mul_zero, add_zero, hg0, mul_one] at hc
    omega
  refine ⟨hg0, hg1, fun k => ?_⟩
  have hc := congrArg (PowerSeries.coeff (k + 2)) hmul
  rw [hφ, add_mul, sub_mul, one_mul, mul_assoc, mul_assoc, map_add, map_sub,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, hX2 k,
    PowerSeries.coeff_one] at hc
  simp only [show k + 2 ≠ 0 by omega, ↓reduceIte] at hc
  linarith

/-- Good reduction: if the local polynomial is `1 - a T + q T^2` with `a = α + β`, `q = α β`,
then the `k`-th coefficient of the local power series is `∑_{j ≤ k} α^j β^(k-j)`. -/
lemma localPowerSeries_coeff_of_quadratic
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) (a q : ℤ)
    (h : W.localPolynomial R = 1 - C a * X + C q * X ^ 2) {α β : ℂ}
    (hsum : α + β = a) (hprod : α * β = q) (k : ℕ) :
    ((PowerSeries.coeff k (W.localPowerSeries R) : ℤ) : ℂ) =
      ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) := by
  unfold WeierstrassCurve.localPowerSeries
  rw [h]
  obtain ⟨h0, h1, hrec⟩ := coeff_invOfUnit_quad_rec a q
  refine quad_rec_eq_geomSum (c := fun k => ((PowerSeries.coeff k (PowerSeries.invOfUnit
    (((1 - C a * X + C q * X ^ 2 : ℤ[X])) : PowerSeries ℤ) 1) : ℤ) : ℂ)) ?_ ?_ ?_ k
  · simp only [h0, Int.cast_one]
  · simp only [h1, hsum]
  · intro n
    simp only [hrec n, hsum, hprod]
    push_cast; ring

end CMHecke

-- The namespace BSDLocalModelTransport below is copied unchanged from the merged proof
-- proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (credit: @mnewlin, @kaleidoKurt, @paulogeyer).
namespace BSDLocalModelTransport

open WeierstrassCurve Polynomial

section Points
variable {F : Type*} [Field F]

private lemma origin_iff (W : WeierstrassCurve F) (C : VariableChange F) :
    ((VariableChange.mk C.u 0 C.s 0) • W).toAffine.Nonsingular 0 0 ↔ W.toAffine.Nonsingular 0 0 := by
  rw [Affine.nonsingular_zero, Affine.nonsingular_zero]
  by_cases h : W.a₃ = 0 <;>
    simp [variableChange_a₆, variableChange_a₄, variableChange_a₃, h]

/-- This change preserves nonsingularity even on a singular special fiber. -/
theorem nonsingular_coord (W : WeierstrassCurve F) (C : VariableChange F) (p : F × F) :
    (C • W).toAffine.Nonsingular p.1 p.2 ↔
      W.toAffine.Nonsingular (C.u ^ 2 * p.1 + C.r) (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
  have h : VariableChange.mk 1 p.1 0 p.2 * C =
      VariableChange.mk C.u 0 C.s 0 *
        VariableChange.mk 1 (C.u ^ 2 * p.1 + C.r) 0 (C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t) := by
    ext <;> simp [VariableChange.mul_def] <;> ring
  rw [Affine.nonsingular_iff_variableChange, ← mul_smul, h, mul_smul, origin_iff,
    ← Affine.nonsingular_iff_variableChange]

theorem point_card_change (W : WeierstrassCurve F) (C : VariableChange F) :
    Nat.card (C • W).toAffine.Point = Nat.card W.toAffine.Point := by
  let coord (p : F × F) : F × F :=
    (C.u ^ 2 * p.1 + C.r, C.u ^ 3 * p.2 + C.s * (C.u ^ 2 * p.1) + C.t)
  let e : (F × F) ≃ (F × F) := {
    toFun := coord
    invFun p := ((p.1 - C.r) / C.u ^ 2, (p.2 - C.s * (p.1 - C.r) - C.t) / C.u ^ 3)
    left_inv p := by ext <;> (simp [coord] <;> field_simp <;> ring)
    right_inv p := by ext <;> simp [coord] <;> field_simp <;> ring }
  apply Nat.card_congr
  exact (C • W).toAffine.nonsingularPointEquiv.trans <|
    (e.subtypeEquiv (nonsingular_coord W C)).optionCongr.trans W.toAffine.nonsingularPointEquiv.symm

end Points

section Polynomial

variable {R : Type*} [CommRing R]

/-- The polynomial appearing in the registered split multiplicative test. -/
theorem node_formula (A : Type*) [CommRing A] :
    ∃ Q : WeierstrassCurve A → A[X], ∀ W, Q W =
      C W.c₄ * X ^ 2 + C (W.a₁ * W.c₄) * X -
        C (54 * W.b₆ - 3 * W.b₂ * W.b₄ + W.a₂ * W.c₄) :=
  ⟨_, fun _ ↦ rfl⟩

theorem nodePolynomial_map {S : Type*} [CommRing S] (φ : R →+* S) (W : WeierstrassCurve R) :
    ((node_formula _).choose W).map φ = (node_formula _).choose (W.map φ) := by
  simp [(node_formula _).choose_spec, map_ofNat]

private lemma quad_comp (a b c u s v : R) :
    C v * (C a * X ^ 2 + C b * X - C c).comp (C u * X + C s) =
    C (v * a * u ^ 2) * X ^ 2 + C (v * (2 * a * u * s + b * u)) * X -
      C (v * (c - a * s ^ 2 - b * s)) := by
  simp only [sub_comp, add_comp, mul_comp, pow_comp, C_comp, X_comp, map_mul, map_add,
    map_sub, map_pow, map_ofNat]
  ring

variable {F : Type*} [Field F]

/-- Integral polynomial identity for the split-node test, with no inverses of
2, 3, or the discriminant. The only denominator is a power of the unit scale. -/
theorem nodePolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (node_formula _).choose (V • W) =
      C ((V.u⁻¹ : Fˣ) : F) ^ 6 * ((node_formula _).choose W).comp (C (V.u : F) * X + C V.s) := by
  rw [← map_pow, (node_formula _).choose_spec, (node_formula _).choose_spec, quad_comp]
  simp only [variableChange_c₄, variableChange_a₁, variableChange_a₂, variableChange_b₂,
    variableChange_b₄, variableChange_b₆, Units.val_inv_eq_inv_val]
  congr 3
  all_goals congr 1
  all_goals field_simp <;> unfold WeierstrassCurve.c₄ <;> ring

theorem nodePolynomial_splits_iff (W : WeierstrassCurve F) (V : VariableChange F) :
    ((node_formula _).choose (V • W)).Splits ↔ ((node_formula _).choose W).Splits := by
  have fw (U : WeierstrassCurve F) (C' : VariableChange F) (h : ((node_formula _).choose U).Splits) :
      ((node_formula _).choose (C' • U)).Splits := by
    rw [nodePolynomial_change]
    refine ((Splits.C _).pow _).mul (h.comp_of_natDegree_le_one ?_)
    compute_degree
  exact ⟨fun h ↦ by simpa using fw (V • W) V⁻¹ h, fw W V⟩

end Polynomial

section Fiber
variable {F : Type*} [Field F]

open scoped Classical in
/-- The Euler polynomial read directly from a special fiber. -/
theorem fiber_formula (A : Type*) [Field A] :
    ∃ P : WeierstrassCurve A → ℤ[X], ∀ W, P W =
      let q : ℤ := Nat.card A
      let a : ℤ := q + 1 - Nat.card W.toAffine.Point
      if W.Δ ≠ 0 then 1 - C a * X + C q * X ^ 2
      else if W.c₄ ≠ 0 ∧ ((node_formula A).choose W).Splits then 1 - X
      else if W.c₄ ≠ 0 then 1 + X else 1 :=
  ⟨_, fun _ ↦ rfl⟩

theorem fiberPolynomial_change (W : WeierstrassCurve F) (V : VariableChange F) :
    (fiber_formula _).choose (V • W) = (fiber_formula _).choose W := by
  classical
  simp [(fiber_formula _).choose_spec, variableChange_Δ, variableChange_c₄, nodePolynomial_splits_iff,
    point_card_change W V]


end Fiber

section IntegralChange

variable {F : Type*} [Field F]

/-- Subtracting the b₈ transformation from r times the b₆ transformation
gives a monic quartic for r in every characteristic. -/
theorem r_quartic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.r ^ 4 = W.b₄ * V.r ^ 2 + (2 * W.b₆ + (V.u : F) ^ 6 * (V • W).b₆) * V.r +
      (W.b₈ - (V.u : F) ^ 8 * (V • W).b₈) := by
  rw [variableChange_b₆, variableChange_b₈, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma s_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.s ^ 2 = -W.a₁ * V.s + (W.a₂ + 3 * V.r - (V.u : F) ^ 2 * (V • W).a₂) := by
  rw [variableChange_a₂, Units.val_inv_eq_inv_val]
  field_simp
  ring

private lemma t_quadratic (W : WeierstrassCurve F) (V : VariableChange F) :
    V.t ^ 2 = (-W.a₃ - V.r * W.a₁) * V.t +
      (W.a₆ + V.r * W.a₄ + V.r ^ 2 * W.a₂ + V.r ^ 3 - (V.u : F) ^ 6 * (V • W).a₆) := by
  rw [variableChange_a₆, Units.val_inv_eq_inv_val]
  field_simp
  ring

variable {R : Type*} [CommRing R] [IsIntegrallyClosed R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma lift_quartic (x : K) (a b c : R) (h : x ^ 4 = algebraMap R K a * x ^ 2 +
    algebraMap R K b * x + algebraMap R K c) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 4 - (C a * X ^ 2 + C b * X + C c),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

private lemma lift_quadratic (x : K) (a b : R) (h : x ^ 2 = algebraMap R K a * x +
    algebraMap R K b) : ∃ y : R, algebraMap R K y = x := by
  refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 2 - (C a * X + C b),
    monic_X_pow_sub (by compute_degree; decide), ?_⟩
  simpa using sub_eq_zero.mpr h

/-- Silverman VII.1.3(b) follows over any integrally closed domain: a change
between integral models whose scale lifts to a unit is itself integral. -/
theorem change_lifts (U W : WeierstrassCurve R) (V : VariableChange K) (u : Rˣ)
    (hu : algebraMap R K (u : R) = (V.u : K)) (hw : V • U⁄K = W⁄K) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = V := by
  obtain ⟨r, hr⟩ := lift_quartic V.r U.b₄ (2 * U.b₆ + (u : R) ^ 6 * W.b₆)
    (U.b₈ - (u : R) ^ 8 * W.b₈) (by
      have h := r_quartic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, map_ofNat] using h)
  obtain ⟨s, hs⟩ := lift_quadratic V.s (-U.a₁) (U.a₂ + 3 * r - (u : R) ^ 2 * W.a₂) (by
    have h := s_quadratic (U⁄K) V
    rw [hw] at h
    simpa [baseChange, hu, hr, map_ofNat] using h)
  obtain ⟨t, ht⟩ := lift_quadratic V.t (-U.a₃ - r * U.a₁)
    (U.a₆ + r * U.a₄ + r ^ 2 * U.a₂ + r ^ 3 - (u : R) ^ 6 * W.a₆) (by
      have h := t_quadratic (U⁄K) V
      rw [hw] at h
      simpa [baseChange, hu, hr] using h)
  exact ⟨⟨u, r, s, t⟩, VariableChange.ext (Units.ext hu) hr hs ht⟩

end IntegralChange

section Local

open IsLocalRing IsDedekindDomain.HeightOneSpectrum
variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

private lemma val_lt_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) < 1 ↔ residue R a = 0 :=
  (valuation_lt_one_iff_mem _ _).trans (residue_eq_zero_iff a).symm

private lemma val_one_iff (a : R) :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (algebraMap R K a) = 1 ↔ residue R a ≠ 0 :=
  (valuation_le_one (IsDiscreteValuationRing.maximalIdeal R) a).ge_iff_eq.symm.trans <|
    not_lt.symm.trans (not_congr (val_lt_iff R a))

/-- This formula unfolds the registered local polynomial on its actual chosen
minimal model, including the split/nonsplit and additive branches. -/
theorem localPolynomial_eq_fiber (W : WeierstrassCurve K) :
    W.localPolynomial R = (fiber_formula _).choose ((W.minimal R).reduction R) := by
  classical
  let U := W.minimal R
  let D := U.reduction R
  have good : U.HasGoodReduction R ↔ D.Δ ≠ 0 := by
    rw [hasGoodReduction_iff, and_iff_right (inferInstance : IsMinimal R U),
      ← integralModel_Δ_eq R U, val_one_iff]
    simp [D, reduction]
  have mult : U.HasMultiplicativeReduction R ↔ D.Δ = 0 ∧ D.c₄ ≠ 0 := by
    rw [hasMultiplicativeReduction_iff, and_iff_right (inferInstance : IsMinimal R U), ← integralModel_Δ_eq R U,
      ← integralModel_c₄_eq R U, val_lt_iff, val_one_iff]
    simp [D, reduction]
  have split : U.HasSplitMultiplicativeReduction R ↔
      (D.Δ = 0 ∧ D.c₄ ≠ 0) ∧ ((node_formula _).choose D).Splits := by
    rw [hasSplitMultiplicativeReduction_iff]
    constructor
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mp hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec]
      exact hs
    · rintro ⟨hm, hs⟩
      refine ⟨mult.mpr hm, ?_⟩
      rw [show D = (U.integralModel R).map (residue R) by rfl, ← nodePolynomial_map, (node_formula _).choose_spec] at hs
      exact hs
  rw [(fiber_formula _).choose_spec]
  unfold localPolynomial
  change (if U.HasGoodReduction R then _ else if U.HasSplitMultiplicativeReduction R then _
    else if U.HasMultiplicativeReduction R then _ else _) = _
  rw [good, split, mult]
  by_cases h : D.Δ = 0 <;> simp [h, D, U] at *

/-- An integral variable change descends to the special fibers of minimal models. -/
theorem reduction_change {U V : WeierstrassCurve K} [IsMinimal R U] [IsMinimal R V]
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • U = V) :
    V.reduction R = C'.map (residue R) • U.reduction R := by
  have hi : C' • U.integralModel R = V.integralModel R := by
    apply WeierstrassCurve.map_injective (IsFractionRing.injective R K)
    change (C' • U.integralModel R).map (algebraMap R K) = (V.integralModel R).map (algebraMap R K)
    rw [← map_variableChange]
    change C'.map (algebraMap R K) • ((U.integralModel R)⁄K) = (V.integralModel R)⁄K
    rwa [baseChange_integralModel_eq, baseChange_integralModel_eq]
  rw [reduction, reduction, map_variableChange, hi]

/-- Equality of the registered local polynomials when an integral unit-scale
change joins their chosen minimal representatives. -/
theorem localPolynomial_eq_of_integral_change (W V : WeierstrassCurve K)
    (C' : VariableChange R) (h : C'.map (algebraMap R K) • W.minimal R = V.minimal R) :
    W.localPolynomial R = V.localPolynomial R := by
  rw [localPolynomial_eq_fiber, localPolynomial_eq_fiber, reduction_change R C' h,
    fiberPolynomial_change]

private lemma val_le_minimal (U : WeierstrassCurve K) [IsMinimal R U]
    (J : VariableChange K) [IsIntegral R (J • U)] :
    valuation K (IsDiscreteValuationRing.maximalIdeal R) (J • U).Δ ≤
      valuation K (IsDiscreteValuationRing.maximalIdeal R) U.Δ := by
  have hm := IsMinimal.val_Δ_maximal (R := R) (W := U)
  have hle : valuation_Δ_aux R (J • U) ≤ valuation_Δ_aux R ((1 : VariableChange K) • U) :=
    le_of_not_gt (fun h ↦ (maximalFor_iff_forall_gt.mp hm).2 h inferInstance)
  rw [one_smul] at hle
  change (valuation_Δ_aux R (J • U)).val ≤ (valuation_Δ_aux R U).val at hle
  simpa only [valuation_Δ_aux_eq_of_isIntegral] using hle

private lemma unit_lifts (u : Kˣ)
    (h : valuation K (IsDiscreteValuationRing.maximalIdeal R) (u : K) = 1) :
    ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = u := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have lift (x : Kˣ) (hv : v (x : K) = 1) (hint : IsLocalization.IsInteger R (x : K)) :
      ∃ w : Rˣ, Units.map (algebraMap R K).toMonoidHom w = x := by
    obtain ⟨a, ha⟩ := hint
    rw [← ha] at hv
    have hau : IsUnit a := notMem_maximalIdeal.mp
      ((valuation_eq_one_iff_notMem (IsDiscreteValuationRing.maximalIdeal R)).mp hv)
    exact ⟨hau.unit, Units.ext (by simpa using ha)⟩
  rcases ValuationRing.isInteger_or_isInteger R (u : K) with hu | hu
  · exact lift u h hu
  · have hinv : v ((u⁻¹ : Kˣ) : K) = 1 := by simpa [v, Units.val_inv_eq_inv_val] using h
    obtain ⟨w, hw⟩ := lift u⁻¹ hinv (by simpa [Units.val_inv_eq_inv_val] using hu)
    exact ⟨w⁻¹, by rw [map_inv, hw, inv_inv]⟩

/-- A change between two minimal models of an elliptic curve is integral,
including when the residue characteristic is two or three. -/
theorem minimal_change_lifts {U W : WeierstrassCurve K} [U.IsElliptic] [IsMinimal R U]
    [IsMinimal R W] (J : VariableChange K) (hJ : J • U = W) :
    ∃ C' : VariableChange R, C'.map (algebraMap R K) = J := by
  let v := valuation K (IsDiscreteValuationRing.maximalIdeal R)
  have hJi : J⁻¹ • W = U := by rw [← hJ, inv_smul_smul]
  let : IsIntegral R (J • U) := hJ ▸ inferInstance
  let : IsIntegral R (J⁻¹ • W) := hJi ▸ inferInstance
  have hD : v (J • U).Δ = v U.Δ := le_antisymm (val_le_minimal R U J)
    (by simpa only [hJi, hJ] using val_le_minimal R W J⁻¹)
  rw [variableChange_Δ, map_mul, map_pow] at hD
  have hne : v U.Δ ≠ 0 := (map_ne_zero v).mpr U.isUnit_Δ.ne_zero
  have hp : v ((J.u⁻¹ : Kˣ) : K) ^ 12 = 1 := mul_right_cancel₀ hne (by simpa using hD)
  have hu := (pow_eq_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0)).mp hp
  obtain ⟨u, hu'⟩ := unit_lifts R J.u (by simpa [Units.val_inv_eq_inv_val] using hu)
  apply change_lifts (U.integralModel R) (W.integralModel R) J u (congrArg Units.val hu')
  simpa only [baseChange_integralModel_eq] using hJ

/-- The registered local polynomial at a DVR is invariant under arbitrary
changes of variables over its fraction field. -/
theorem localPolynomial_change (W : WeierstrassCurve K) [W.IsElliptic] (J : VariableChange K) :
    (J • W).localPolynomial R = W.localPolynomial R := by
  let D := ((J • W).exists_isMinimal R).choose * J * (W.exists_isMinimal R).choose⁻¹
  have hD : D • W.minimal R = (J • W).minimal R := by simp [D, minimal, mul_smul]
  let : (W.minimal R).IsElliptic := by unfold minimal; infer_instance
  obtain ⟨C', hC'⟩ := minimal_change_lifts R D hD
  exact (localPolynomial_eq_of_integral_change R W (J • W) C' (by rw [hC', hD])).symm

end Local


end BSDLocalModelTransport

namespace CMHecke

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum WithZero

section GoodLocal

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-- A minimal elliptic model's registered local polynomial is the fiber formula of its own
reduction (not only of Mathlib's chosen minimal model). -/
theorem localPolynomial_eq_fiber_of_isMinimal (W : WeierstrassCurve K) [W.IsElliptic]
    [IsMinimal R W] :
    W.localPolynomial R =
      (BSDLocalModelTransport.fiber_formula _).choose (W.reduction R) := by
  obtain ⟨C', hC'⟩ := BSDLocalModelTransport.minimal_change_lifts R
    (U := W) (W := W.minimal R) (W.exists_isMinimal R).choose rfl
  rw [BSDLocalModelTransport.localPolynomial_eq_fiber,
    BSDLocalModelTransport.reduction_change R C' (by rw [hC']; rfl),
    BSDLocalModelTransport.fiberPolynomial_change]

/-- An integral model with unit discriminant is minimal. -/
theorem isMinimal_of_isUnit_Δ (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    IsMinimal R (W₀⁄K) := by
  have hint : IsIntegral R (W₀⁄K) := ⟨⟨W₀, rfl⟩⟩
  have hval : (valuation_Δ_aux R (W₀⁄K) : ℤᵐ⁰) = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, baseChange, map_Δ]
    exact (valuation_eq_one_iff_notMem _).mpr
      (fun h => (IsDiscreteValuationRing.maximalIdeal R).isPrime.ne_top
        (Ideal.eq_top_of_isUnit_mem _ h hΔ))
  refine ⟨⟨by simpa using hint, fun j _ _ => ?_⟩⟩
  change (valuation_Δ_aux R (j • W₀⁄K)) ≤ valuation_Δ_aux R ((1 : VariableChange K) • W₀⁄K)
  rw [one_smul]
  change (valuation_Δ_aux R (j • W₀⁄K) : ℤᵐ⁰) ≤ (valuation_Δ_aux R (W₀⁄K) : ℤᵐ⁰)
  rw [hval]
  exact (valuation_Δ_aux R (j • W₀⁄K)).2

open scoped Classical in
/-- (L3, local form) An integral model with unit discriminant has local polynomial
`1 - a T + q T^2` with `a = q + 1 - #W₀(κ)`. -/
theorem localPolynomial_of_isUnit_Δ (W₀ : WeierstrassCurve R) (hΔ : IsUnit W₀.Δ) :
    (W₀⁄K).localPolynomial R =
      1 - C ((Nat.card (ResidueField R) : ℤ) + 1 -
          Nat.card (W₀.map (residue R)).toAffine.Point) * X +
        C (Nat.card (ResidueField R) : ℤ) * X ^ 2 := by
  have : IsMinimal R (W₀⁄K) := isMinimal_of_isUnit_Δ R W₀ hΔ
  have : (W₀⁄K).IsElliptic := ⟨by
    rw [baseChange, map_Δ]
    exact hΔ.map _⟩
  have hred : (W₀⁄K).reduction R = W₀.map (residue R) := by
    have hi : integralModel R (W₀⁄K) = W₀ :=
      WeierstrassCurve.map_injective (IsFractionRing.injective R K)
        (baseChange_integralModel_eq R (W₀⁄K))
    rw [reduction, hi]
  rw [localPolynomial_eq_fiber_of_isMinimal, hred, (BSDLocalModelTransport.fiber_formula _).choose_spec]
  have hD : (W₀.map (residue R)).Δ ≠ 0 := by
    rw [map_Δ]; exact (hΔ.map _).ne_zero
  simp only [ne_eq, hD, not_false_eq_true, if_true]

end GoodLocal

end CMHecke

namespace CMHecke

open WeierstrassCurve Polynomial IsLocalRing NumberField IsDedekindDomain

/-- The residue field at the place of `p` is isomorphic to `ZMod p`. -/
lemma nonempty_residueEquivZMod (v : HeightOneSpectrum (𝓞 ℚ)) :
    Nonempty (ResidueField (v.adicCompletionIntegers ℚ) ≃+*
      ZMod (Rat.HeightOneSpectrum.primesEquiv v : ℕ)) :=
  letI : Fact ((Rat.HeightOneSpectrum.primesEquiv v : ℕ)).Prime :=
    ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  ⟨(ResidueField.mapEquiv
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv).trans
    PadicInt.residueField⟩

/-- Affine point count of `y^2 = x^3 + a x` transported along a field isomorphism. -/
lemma card_equation_x3_add_ax {κ F : Type*} [Field κ] [Field F] [Fintype F] [DecidableEq F]
    (e : κ ≃+* F) (a : κ) :
    Nat.card {xy : κ × κ // (⟨0, 0, 0, a, 0⟩ : WeierstrassCurve κ).toAffine.Equation xy.1 xy.2} =
      (Finset.univ.filter fun xy : F × F => xy.2 ^ 2 = xy.1 ^ 3 + e a * xy.1).card := by
  rw [← Fintype.card_subtype, ← Nat.card_eq_fintype_card]
  refine Nat.card_congr ((e.toEquiv.prodCongr e.toEquiv).subtypeEquiv fun xy => ?_)
  rw [Affine.equation_iff]
  simp only [Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd, RingEquiv.toEquiv_eq_coe,
    EquivLike.coe_coe]
  rw [← map_pow, ← map_pow, ← map_mul, ← map_add, e.injective.eq_iff]
  constructor <;> intro h <;> linear_combination h

open scoped Classical in
/-- (L3) Good reduction of `y^2 = x^3 + A x` at `p ∤ 2A`: the local polynomial is
`1 - a_p T + p T^2` with `a_p = p - #{(x, y) ∈ 𝔽_p² : y^2 = x^3 + A x}`. -/
theorem localPolynomial_x3_add_ax_good (A : ℤ) (p : ℕ) [hp : Fact p.Prime]
    (hA : ¬ (p : ℤ) ∣ 2 * A) :
    let p' : Nat.Primes := ⟨p, hp.out⟩
    ((⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)).localPolynomial
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ) =
    1 - C ((p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
          xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1).card : ℤ)) * X +
      C (p : ℤ) * X ^ 2 := by
  intro p'
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p' with hv
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have hpv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v) = p' := by
    rw [hv, Equiv.apply_symm_apply]
  let W₀ : WeierstrassCurve R := ⟨0, 0, 0, (A : R), 0⟩
  have hbase : (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange K = W₀⁄K := by
    ext <;> simp [W₀, baseChange]
  have hΔ : W₀.Δ = ((-64 * A ^ 3 : ℤ) : R) := by
    simp only [W₀, Δ, b₂, b₄, b₆, b₈]; push_cast; ring
  let e : ResidueField R ≃+* ZMod p :=
    (Classical.choice (nonempty_residueEquivZMod v)).trans (ZMod.ringEquivCongr (by rw [hpv]))
  have hndvd : ¬ (p : ℤ) ∣ -64 * A ^ 3 := by
    intro h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hpz.dvd_or_dvd h with h1 | h1
    · have h2 : ((p' : ℕ) : ℤ) ∣ 2 ^ 6 := by
        rw [show (2 : ℤ) ^ 6 = -(-64) by norm_num]; exact (dvd_neg).mpr h1
      exact hA (dvd_mul_of_dvd_left (hpz.dvd_of_dvd_pow h2) A)
    · exact hA (dvd_mul_of_dvd_right (hpz.dvd_of_dvd_pow h1) 2)
  have hunit : IsUnit W₀.Δ := by
    rw [hΔ, ← residue_ne_zero_iff_isUnit]
    intro h0
    have := congrArg e h0
    rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
    exact hndvd this
  rw [hbase, localPolynomial_of_isUnit_Δ R W₀ hunit]
  have hcard : Nat.card (ResidueField R) = p := by
    rw [residueField_card_eq_prime v, hpv]
  have : Finite (ResidueField R) := Finite.of_equiv _ e.symm.toEquiv
  let D := W₀.map (residue R)
  have hDell : D.IsElliptic := ⟨by rw [map_Δ]; exact hunit.map _⟩
  have hpts : Nat.card D.toAffine.Point =
      Nat.card {xy : ResidueField R × ResidueField R // D.toAffine.Equation xy.1 xy.2} + 1 := by
    rw [Nat.card_congr D.toAffine.pointEquiv]
    exact Finite.card_option
  have hD : D = ⟨0, 0, 0, residue R (A : R), 0⟩ := by
    ext <;> simp [D, W₀]
  have haff : Nat.card {xy : ResidueField R × ResidueField R // D.toAffine.Equation xy.1 xy.2} =
      (Finset.univ.filter fun xy : ZMod p × ZMod p =>
          xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1).card := by
    rw [hD, card_equation_x3_add_ax e]
    simp [map_intCast]
  show (1 : ℤ[X]) - C ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card D.toAffine.Point) * X +
      C (Nat.card (ResidueField R) : ℤ) * X ^ 2 = _
  rw [hpts, haff, hcard]
  congr 3
  congr 1
  push_cast
  ring

end CMHecke

namespace CMHecke

open WeierstrassCurve Polynomial NumberField IsDedekindDomain

/-- Local power series coefficients when the local polynomial is `1 - 0 T + q T^2`. -/
lemma localPowerSeries_coeff_inert
    (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] {K : Type*}
    [Field K] [Algebra R K] [IsFractionRing R K] (W : WeierstrassCurve K) (a q : ℤ) (ha : a = 0)
    (h : W.localPolynomial R = 1 - C a * X + C q * X ^ 2) (k : ℕ) :
    ((PowerSeries.coeff k (W.localPowerSeries R) : ℤ) : ℂ) =
      if Even k then (-(q : ℂ)) ^ (k / 2) else 0 := by
  subst ha
  unfold WeierstrassCurve.localPowerSeries
  rw [h]
  obtain ⟨h0, h1, hrec⟩ := coeff_invOfUnit_quad_rec 0 q
  refine quad_rec_inert (c := fun k => ((PowerSeries.coeff k (PowerSeries.invOfUnit
    (((1 - C 0 * X + C q * X ^ 2 : ℤ[X])) : PowerSeries ℤ) 1) : ℤ) : ℂ)) ?_ ?_ ?_ k
  · simp only [h0, Int.cast_one]
  · simp only [h1, Int.cast_zero]
  · intro n
    simp only [hrec n]
    push_cast; ring

/-- (L3 + C1 + L1) Inert good primes: for `p ≡ 3 mod 4`, `p ∤ A`,
`L(E, p^k) = (-p)^(k/2)` for even `k` and `0` for odd `k`. -/
theorem LFunction_x3_add_ax_inert (A : ℤ) (p : ℕ) [hp : Fact p.Prime] (hp3 : p % 4 = 3)
    (hA : ¬ (p : ℤ) ∣ A) (k : ℕ) :
    (((⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction (p ^ k) : ℤ) : ℂ) =
      if Even k then (-(p : ℂ)) ^ (k / 2) else 0 := by
  have hA2 : ¬ (p : ℤ) ∣ 2 * A := by
    intro h
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp.out
    rcases hpz.dvd_or_dvd h with h1 | h1
    · have : p ∣ 2 := by exact_mod_cast h1
      have := Nat.le_of_dvd (by norm_num) this
      omega
    · exact hA h1
  have hL := LFunction_prime_pow (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ) ⟨p, hp.out⟩ k
  simp only at hL
  rw [hL]
  have hpoly := localPolynomial_x3_add_ax_good A p hA2
  simp only at hpoly
  rw [card_affine_x3_add_ax_zmod hp3] at hpoly
  have := localPowerSeries_coeff_inert _ _ _ _ (by simp) hpoly k
  simpa using this

end CMHecke


namespace CMHecke

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum WithZero

section BadLocal

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

lemma j_mul_Δ (W : WeierstrassCurve K) [W.IsElliptic] : W.j * W.Δ = W.c₄ ^ 3 := by
  rw [j, ← coe_Δ', mul_comm, ← mul_assoc, Units.mul_inv, one_mul]

open scoped Classical in
/-- (L4 core) If `j` is integral and the discriminant is not a twelfth power times a unit,
then the reduction is additive: the local polynomial is `1`. -/
theorem localPolynomial_eq_one_of_not_twelfth (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : ∃ r : R, algebraMap R K r = W.j)
    (h12 : ¬ ∃ (x : K) (ε : Rˣ), W.Δ = x ^ 12 * algebraMap R K (ε : R)) :
    W.localPolynomial R = 1 := by
  set J := (W.exists_isMinimal R).choose
  set M := W.minimal R with hM
  have hMJ : M = J • W := rfl
  have : M.IsElliptic := by rw [hMJ]; infer_instance
  have hMj : M.j = W.j := by simp_rw [hMJ]; exact variableChange_j W J
  have notGood : ¬ M.HasGoodReduction R := by
    intro hg
    have hv := hg.goodReduction
    rw [← integralModel_Δ_eq R M] at hv
    have hunit : IsUnit (integralModel R M).Δ := by
      by_contra hn
      have hmem : (integralModel R M).Δ ∈ (IsDiscreteValuationRing.maximalIdeal R).asIdeal :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      exact ((valuation_lt_one_iff_mem _ _).mpr hmem).ne hv
    apply h12
    refine ⟨(J.u : K), hunit.unit, ?_⟩
    have hΔ : M.Δ = (J.u⁻¹ : Kˣ) ^ 12 * W.Δ := by rw [hMJ, variableChange_Δ]
    rw [IsUnit.unit_spec, integralModel_Δ_eq R M, hΔ, ← mul_assoc, ← mul_pow,
      Units.val_inv_eq_inv_val, mul_inv_cancel₀ J.u.ne_zero, one_pow, one_mul]
  have notMult : ¬ M.HasMultiplicativeReduction R := by
    intro hm
    obtain ⟨r, hr⟩ := hj
    have hjv : valuation K (IsDiscreteValuationRing.maximalIdeal R) M.j ≤ 1 := by
      rw [hMj, ← hr]; exact valuation_le_one _ r
    have key := congrArg (valuation K (IsDiscreteValuationRing.maximalIdeal R)) (j_mul_Δ M)
    rw [map_mul, map_pow, hm.multiplicativeReduction, one_pow] at key
    have : valuation K (IsDiscreteValuationRing.maximalIdeal R) M.j *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) M.Δ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hjv) hm.badReduction
    exact this.ne key
  unfold localPolynomial
  rw [if_neg notGood, if_neg (fun h => notMult h.toHasMultiplicativeReduction), if_neg notMult]

end BadLocal

end CMHecke

namespace CMHecke

open WeierstrassCurve Polynomial IsLocalRing NumberField IsDedekindDomain

/-- A nonzero integer that is a twelfth power times a unit in `ℤ_[q]` has `q`-adic
valuation divisible by `12`. -/
lemma twelve_dvd_padicValInt_of_eq (q : ℕ) [Fact q.Prime] (n : ℤ) (hn : n ≠ 0) (y : ℤ_[q])
    (ε : ℤ_[q]ˣ) (h : (n : ℤ_[q]) = y ^ 12 * ε) : (12 : ℤ) ∣ padicValInt q n := by
  have hn' : (n : ℤ_[q]) ≠ 0 := by exact_mod_cast hn
  have hy : y ≠ 0 := by rintro rfl; simp at h; exact hn h
  have hεv : (ε : ℤ_[q]).valuation = 0 := by
    have h1 := congrArg PadicInt.valuation ε.mul_inv
    rw [PadicInt.valuation_mul ε.ne_zero (ε⁻¹).ne_zero, PadicInt.valuation_one] at h1
    omega
  have hv := congrArg PadicInt.valuation h
  rw [PadicInt.valuation_mul (pow_ne_zero _ hy) ε.ne_zero, PadicInt.valuation_pow, hεv,
    add_zero] at hv
  have hc : ((n : ℤ_[q]).valuation : ℤ) = padicValInt q n := by
    rw [← PadicInt.valuation_coe]
    push_cast
    exact Padic.valuation_intCast n
  rw [← hc, hv]
  exact ⟨y.valuation, by push_cast; ring⟩

open scoped Classical in
/-- (L4) Bad primes of `y^2 = x^3 + A x` where `12 ∤ v_p(64 A^3)`: the local polynomial is `1`
(additive reduction), so `L(E, p^k) = 0` for `k ≥ 1`. Covers odd `p` with `v_p(A) ∈ {1,2,3}` and
`p = 2` with `v_2(A) ∈ {0,1,3}`. -/
theorem localPolynomial_x3_add_ax_bad (A : ℤ) (hA0 : A ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (h12 : ¬ (12 : ℤ) ∣ padicValInt p (64 * A ^ 3)) :
    let p' : Nat.Primes := ⟨p, hp.out⟩
    ((⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).baseChange
        (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletion ℚ)).localPolynomial
      (((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p').adicCompletionIntegers ℚ) = 1 := by
  intro p'
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm p' with hv
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have hpv : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v) = p' := by
    rw [hv, Equiv.apply_symm_apply]
  set E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), 0⟩ with hE
  have hEΔ : E.Δ = ((-64 * A ^ 3 : ℤ) : ℚ) := by
    simp only [E, Δ, b₂, b₄, b₆, b₈]; push_cast; ring
  have hEc4 : E.c₄ = ((-48 * A : ℤ) : ℚ) := by
    simp only [E, c₄, b₂, b₄]; push_cast; ring
  have hEne : E.Δ ≠ 0 := by rw [hEΔ]; push_cast; simp [hA0]
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hEne⟩
  have hEj : E.j = 1728 := by
    have h := j_mul_Δ E
    rw [← eq_div_iff hEne] at h
    rw [h, hEΔ, hEc4]
    push_cast
    field_simp
    ring
  have hΔK : (E.baseChange K).Δ = ((-64 * A ^ 3 : ℤ) : K) := by
    rw [baseChange, map_Δ, hEΔ, map_intCast]
  have : (E.baseChange K).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  refine localPolynomial_eq_one_of_not_twelfth R (E.baseChange K) ⟨1728, ?_⟩ ?_
  · show algebraMap R K 1728 = (E.map (algebraMap ℚ K)).j
    rw [map_j, hEj, map_ofNat, map_ofNat]
  · rintro ⟨x, ε, hx⟩
    rw [hΔK] at hx
    have hint : ∃ y : R, algebraMap R K y = x := by
      refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 12 - C (((-64 * A ^ 3 : ℤ) : R) * ↑ε⁻¹),
        monic_X_pow_sub (by compute_degree!), ?_⟩
      rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, map_mul, map_intCast, hx, mul_assoc,
        ← map_mul, Units.mul_inv, map_one, mul_one]
    obtain ⟨y, rfl⟩ := hint
    have hR : ((-64 * A ^ 3 : ℤ) : R) = y ^ 12 * (ε : R) := by
      apply IsFractionRing.injective R K
      rw [map_intCast, hx, map_mul, map_pow]
    let q : ℕ := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ)
    have hq : q = p := congrArg Subtype.val hpv
    have : Fact q.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v).2⟩
    let e₁ : R ≃+* ℤ_[q] :=
      (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
    have he := congrArg e₁ hR
    rw [map_intCast, map_mul, map_pow] at he
    have h12' := twelve_dvd_padicValInt_of_eq q (-64 * A ^ 3) (by simp [hA0]) (e₁ y)
      (Units.map e₁.toMonoidHom ε) he
    have hneg : padicValInt p (-64 * A ^ 3) = padicValInt p (64 * A ^ 3) := by
      simp [padicValInt, show (-64 * A ^ 3 : ℤ) = -(64 * A ^ 3) by ring, Int.natAbs_neg]
    rw [hq, hneg] at h12'
    exact h12 h12'

end CMHecke

namespace CMHecke

/-- (L4 + L1) At bad primes with `12 ∤ v_p(64 A^3)`: `L(E, p^k) = 0` for `k ≥ 1`. -/
theorem LFunction_x3_add_ax_bad (A : ℤ) (hA0 : A ≠ 0) (p : ℕ) [hp : Fact p.Prime]
    (h12 : ¬ (12 : ℤ) ∣ padicValInt p (64 * A ^ 3)) (k : ℕ) (hk : 1 ≤ k) :
    (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction (p ^ k) = 0 := by
  have hL := LFunction_prime_pow (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ) ⟨p, hp.out⟩ k
  simp only at hL
  rw [hL]
  exact localPowerSeries_coeff_of_localPolynomial_eq_one _ _
    (localPolynomial_x3_add_ax_bad A hA0 p h12) k hk

end CMHecke


-- Copied unchanged from proofs/WeierstrassCurve.Affine.Rat.weakBSD.R1.H3.R1.H2.R2.H1.lean (credit: @mnewlin).
namespace BSDGlobalModelTransport
open WeierstrassCurve

lemma localEulerFactor_change (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).localEulerFactor R = W.localEulerFactor R := by
  simp only [localEulerFactor, localPowerSeries,
    BSDLocalModelTransport.localPolynomial_change R W C]

lemma LFunction_change {K : Type*} [Field K] [NumberField K]
    (W : WeierstrassCurve K) [W.IsElliptic] (C : VariableChange K) :
    (C • W).LFunction = W.LFunction := by
  unfold WeierstrassCurve.LFunction
  apply congrArg ArithmeticFunction.eulerProduct
  funext p
  let : (W.baseChange (p.adicCompletion K)).IsElliptic := by
    unfold WeierstrassCurve.baseChange
    infer_instance
  change ((C • W).map (algebraMap K (p.adicCompletion K))).localEulerFactor
    (p.adicCompletionIntegers K) = _
  rw [← map_variableChange]
  exact localEulerFactor_change (p.adicCompletionIntegers K)
    (W.baseChange (p.adicCompletion K)) (C.map (algebraMap K (p.adicCompletion K)))

end BSDGlobalModelTransport

namespace CMHecke

open WeierstrassCurve

/-- (L2) Removing fourth powers: `y^2 = x^3 + d^4 A x` and `y^2 = x^3 + A x` have the same
L-function (the change `x = d^2 x'`, `y = d^3 y'`). -/
theorem LFunction_x3_add_ax_rescale (A d : ℤ) (hA : A ≠ 0) (hd : d ≠ 0) :
    (⟨0, 0, 0, ((d ^ 4 * A : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction =
      (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction := by
  set W : WeierstrassCurve ℚ := ⟨0, 0, 0, ((d ^ 4 * A : ℤ) : ℚ), 0⟩ with hW
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd
  have hAQ : (A : ℚ) ≠ 0 := by exact_mod_cast hA
  have hΔ : W.Δ ≠ 0 := by
    simp only [W, Δ, b₂, b₄, b₆, b₈]
    push_cast
    ring_nf
    simp [hdQ, hAQ]
  have : W.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hΔ⟩
  let C : VariableChange ℚ := ⟨Units.mk0 (d : ℚ) hdQ, 0, 0, 0⟩
  have hC : C • W = ⟨0, 0, 0, (A : ℚ), 0⟩ := by
    rw [variableChange_def]
    ext <;> simp [C, W]
    field_simp
  rw [← hC, BSDGlobalModelTransport.LFunction_change W C]

end CMHecke

namespace CMHecke

/-- Every nonzero integer is `d^4 * A'` with `A'` free of fourth powers of primes. -/
theorem exists_fourthPowerFree (A : ℤ) (hA : A ≠ 0) :
    ∃ d A' : ℤ, d ≠ 0 ∧ A' ≠ 0 ∧ A = d ^ 4 * A' ∧ ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ A' := by
  induction h : A.natAbs using Nat.strong_induction_on generalizing A with
  | _ n ih =>
  by_cases hfree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ A
  · exact ⟨1, A, one_ne_zero, hA, by ring, hfree⟩
  · push Not at hfree
    obtain ⟨p, hp, B, rfl⟩ := hfree
    have hB : B ≠ 0 := by rintro rfl; simp at hA
    have hp1 : 1 < (p : ℤ) ^ 4 := by
      have h2 : (2 : ℤ) ≤ p := by exact_mod_cast hp.two_le
      calc (1 : ℤ) < 2 ^ 4 := by norm_num
        _ ≤ (p : ℤ) ^ 4 := pow_le_pow_left₀ (by norm_num) h2 4
    have hlt : B.natAbs < n := by
      rw [← h, Int.natAbs_mul]
      have : 1 < ((p : ℤ) ^ 4).natAbs := by omega
      have : 0 < B.natAbs := Int.natAbs_pos.mpr hB
      nlinarith
    obtain ⟨d, A', hd, hA', hBe, hfree'⟩ := ih _ hlt B hB rfl
    refine ⟨p * d, A', mul_ne_zero (by exact_mod_cast hp.ne_zero) hd, hA', ?_, hfree'⟩
    rw [hBe]; ring

end CMHecke


namespace CMHecke

/-- (L4 at 2, arithmetic core) In a domain where every element is a unit or divisible by the
nonunit `2`, the coefficient relations of a change of variables `u = 2 / w` applied to
`y^2 = x^3 + 4 B x` (`B` a unit) cannot produce `a₁'` or `a₃'` a unit. -/
theorem two_adic_change_contra {Z : Type*} [CommRing Z] [IsDomain Z]
    (hdich : ∀ x : Z, IsUnit x ∨ (2 : Z) ∣ x) (h2 : ¬ IsUnit (2 : Z)) (h20 : (2 : Z) ≠ 0)
    (w B r s t a1 a2 a3 a4 : Z) (hw : IsUnit w) (hB : IsUnit B)
    (e1 : a1 = w * s) (e2 : 4 * a2 = w ^ 2 * (3 * r - s ^ 2)) (e3 : 4 * a3 = w ^ 3 * t)
    (e4 : 16 * a4 = w ^ 4 * (4 * B + 3 * r ^ 2 - 2 * s * t))
    (hu : IsUnit a1 ∨ IsUnit a3) : False := by
  have nodvd : ∀ x : Z, IsUnit x → ¬ (2 : Z) ∣ x := fun x hx hd => h2 (isUnit_of_dvd_unit hd hx)
  have h3 : IsUnit (3 : Z) := by
    rcases hdich 3 with h | ⟨c, hc⟩
    · exact h
    · exact absurd (isUnit_of_dvd_unit ⟨c - 1, by linear_combination hc⟩ isUnit_one) h2
  have h4 : (4 : Z) ≠ 0 := by
    rw [show (4 : Z) = 2 * 2 by norm_num]; exact mul_ne_zero h20 h20
  -- case `s` a unit
  have caseS : IsUnit s → False := by
    intro hs
    have hr : IsUnit r := by
      rcases hdich r with h | ⟨c, rfl⟩
      · exact h
      · exfalso
        apply nodvd (w ^ 2 * s ^ 2) ((hw.pow 2).mul (hs.pow 2))
        exact ⟨3 * w ^ 2 * c - 2 * a2, by linear_combination e2⟩
    apply nodvd (w ^ 4 * (3 * r ^ 2)) ((hw.pow 4).mul (h3.mul (hr.pow 2)))
    exact ⟨8 * a4 - w ^ 4 * (2 * B - s * t), by linear_combination -e4⟩
  rcases hu with h1 | h3'
  · exact caseS (isUnit_of_mul_isUnit_right (e1 ▸ h1))
  · rcases hdich s with hs | ⟨σ, rfl⟩
    · exact caseS hs
    · -- `4 ∣ 3 w^2 r`, hence `4 ∣ r`
      have h4r : (4 : Z) ∣ (w ^ 2 * 3) * r :=
        ⟨a2 + w ^ 2 * σ ^ 2, by linear_combination -e2⟩
      obtain ⟨ρ, rfl⟩ := ((hw.pow 2).mul h3).dvd_mul_left.mp h4r
      -- `4 w^4 B = 16 (a4 - 3 w^4 ρ^2 + σ w a3)`
      have hB4 : (4 : Z) * (w ^ 4 * B) = 4 * (4 * (a4 - 3 * w ^ 4 * ρ ^ 2 + σ * w * a3)) := by
        linear_combination -e4 - 4 * σ * w * e3
      have := mul_left_cancel₀ h4 hB4
      exact nodvd (w ^ 4 * B) ((hw.pow 4).mul hB)
        ⟨2 * (a4 - 3 * w ^ 4 * ρ ^ 2 + σ * w * a3), by linear_combination this⟩

end CMHecke

namespace CMHecke

open WeierstrassCurve Polynomial IsLocalRing IsDedekindDomain.HeightOneSpectrum WithZero

section BadTwo

variable (R : Type*) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

open scoped Classical in
/-- (L4 core, second form) If `j` is integral and no change of variables gives an integral
model with unit discriminant, the local polynomial is `1`. -/
theorem localPolynomial_eq_one_of_no_good_model (W : WeierstrassCurve K) [W.IsElliptic]
    (hj : ∃ r : R, algebraMap R K r = W.j)
    (hng : ∀ (C : VariableChange K) (W' : WeierstrassCurve R), C • W = W'⁄K → ¬ IsUnit W'.Δ) :
    W.localPolynomial R = 1 := by
  set J := (W.exists_isMinimal R).choose
  set M := W.minimal R with hM
  have hMJ : M = J • W := rfl
  have : M.IsElliptic := by rw [hMJ]; infer_instance
  have hMj : M.j = W.j := by simp_rw [hMJ]; exact variableChange_j W J
  have notGood : ¬ M.HasGoodReduction R := by
    intro hg
    have hv := hg.goodReduction
    rw [← integralModel_Δ_eq R M] at hv
    have hunit : IsUnit (integralModel R M).Δ := by
      by_contra hn
      have hmem : (integralModel R M).Δ ∈ (IsDiscreteValuationRing.maximalIdeal R).asIdeal :=
        (IsLocalRing.mem_maximalIdeal _).mpr hn
      exact ((valuation_lt_one_iff_mem _ _).mpr hmem).ne hv
    refine hng J (integralModel R M) ?_ hunit
    rw [baseChange_integralModel_eq]
    exact hMJ.symm
  have notMult : ¬ M.HasMultiplicativeReduction R := by
    intro hm
    obtain ⟨r, hr⟩ := hj
    have hjv : valuation K (IsDiscreteValuationRing.maximalIdeal R) M.j ≤ 1 := by
      rw [hMj, ← hr]; exact valuation_le_one _ r
    have key := congrArg (valuation K (IsDiscreteValuationRing.maximalIdeal R)) (j_mul_Δ M)
    rw [map_mul, map_pow, hm.multiplicativeReduction, one_pow] at key
    have : valuation K (IsDiscreteValuationRing.maximalIdeal R) M.j *
        valuation K (IsDiscreteValuationRing.maximalIdeal R) M.Δ < 1 :=
      lt_of_le_of_lt (mul_le_of_le_one_left' hjv) hm.badReduction
    exact this.ne key
  unfold localPolynomial
  rw [if_neg notGood, if_neg (fun h => notMult h.toHasMultiplicativeReduction), if_neg notMult]

/-- (L4 at 2, geometric step) Over a DVR in which every element is a unit or divisible by the
nonunit `2`, no change of variables turns `y^2 = x^3 + 4 B x` (`B` a unit) into an integral model
with unit discriminant. -/
theorem no_good_model_four_mul (hdich : ∀ x : R, IsUnit x ∨ (2 : R) ∣ x)
    (h2 : ¬ IsUnit (2 : R)) (h20 : (2 : R) ≠ 0) (B : R) (hB : IsUnit B)
    (C : VariableChange K) (W' : WeierstrassCurve R)
    (h : C • ((⟨0, 0, 0, 4 * B, 0⟩ : WeierstrassCurve R)⁄K) = W'⁄K) (hΔ : IsUnit W'.Δ) :
    False := by
  set W₀ : WeierstrassCurve R := ⟨0, 0, 0, 4 * B, 0⟩ with hW₀
  have hinj : Function.Injective (algebraMap R K) := IsFractionRing.injective R K
  set u : K := (C.u : K) with hu_def
  have hu0 : u ≠ 0 := C.u.ne_zero
  have hinv : ((C.u⁻¹ : Kˣ) : K) = u⁻¹ := Units.val_inv_eq_inv_val _
  -- coefficient equations
  have c1 := congrArg WeierstrassCurve.a₁ h
  have c2 := congrArg WeierstrassCurve.a₂ h
  have c3 := congrArg WeierstrassCurve.a₃ h
  have c4 := congrArg WeierstrassCurve.a₄ h
  have cD := congrArg WeierstrassCurve.Δ h
  simp only [variableChange_a₁, variableChange_a₂, variableChange_a₃, variableChange_a₄,
    baseChange, map_a₁, map_a₂, map_a₃, map_a₄, W₀, map_zero, hinv] at c1 c2 c3 c4
  rw [variableChange_Δ, hinv] at cD
  simp only [baseChange, map_Δ] at cD
  have hW₀Δ : W₀.Δ = -4096 * B ^ 3 := by
    simp only [W₀, Δ, b₂, b₄, b₆, b₈]; ring
  rw [hW₀Δ] at cD
  -- `w = 2 / u` is a unit of `R`
  set w : K := 2 * u⁻¹ with hw_def
  set β : R := ((hB.unit⁻¹ : Rˣ) : R) with hβ_def
  have hβ : β * B = 1 := hB.val_inv_mul
  have hβu : IsUnit β := Units.isUnit _
  have hw12 : w ^ 12 = (algebraMap R K) (-W'.Δ * β ^ 3) := by
    have hfβ : (algebraMap R K) β * (algebraMap R K) B = 1 := by rw [← map_mul, hβ, map_one]
    rw [map_mul, map_neg, map_pow, ← cD]
    simp only [map_mul, map_neg, map_pow, map_ofNat, hw_def]
    have : (algebraMap R K) β ^ 3 * (algebraMap R K) B ^ 3 = 1 := by rw [← mul_pow, hfβ, one_pow]
    linear_combination (-(4096 : K) * (u⁻¹) ^ 12) * this
  obtain ⟨w₀, hw₀⟩ : ∃ w₀ : R, (algebraMap R K) w₀ = w := by
    refine IsIntegrallyClosed.isIntegral_iff.mp ⟨X ^ 12 - Polynomial.C (-W'.Δ * β ^ 3),
      monic_X_pow_sub (by compute_degree!), ?_⟩
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero, hw12]
  have hw₀12 : w₀ ^ 12 = -W'.Δ * β ^ 3 := hinj (by rw [map_pow, hw₀, hw12])
  have hw₀u : IsUnit w₀ := by
    have : IsUnit (w₀ ^ 12) := by
      rw [hw₀12]
      exact (hΔ.neg).mul (hβu.pow 3)
    exact (isUnit_pow_iff (by norm_num)).mp this
  set u₀ : R := 2 * ((hw₀u.unit⁻¹ : Rˣ) : R) with hu₀_def
  have hu : (algebraMap R K) u₀ = u := by
    have hfw : (algebraMap R K) w₀ * (algebraMap R K) ((hw₀u.unit⁻¹ : Rˣ) : R) = 1 := by
      rw [← map_mul, IsUnit.mul_val_inv, map_one]
    rw [hw₀, hw_def] at hfw
    rw [hu₀_def, map_mul, map_ofNat]
    field_simp at hfw ⊢
    linear_combination hfw
  have hu' : (algebraMap R K) u₀ = (C.u : K) := hu
  -- integrality of `r`, `s`, `t`
  obtain ⟨r, hr⟩ := BSDLocalModelTransport.lift_quartic (R := R) C.r W₀.b₄
    (2 * W₀.b₆ + u₀ ^ 6 * W'.b₆) (W₀.b₈ - u₀ ^ 8 * W'.b₈) (by
      have h' := BSDLocalModelTransport.r_quartic (W₀⁄K) C
      rw [h] at h'
      simpa [baseChange, hu', map_ofNat] using h')
  obtain ⟨s, hs⟩ := BSDLocalModelTransport.lift_quadratic (R := R) C.s (-W₀.a₁)
    (W₀.a₂ + 3 * r - u₀ ^ 2 * W'.a₂) (by
      have h' := BSDLocalModelTransport.s_quadratic (W₀⁄K) C
      rw [h] at h'
      simpa [baseChange, hu', hr, map_ofNat] using h')
  obtain ⟨t, ht⟩ := BSDLocalModelTransport.lift_quadratic (R := R) C.t (-W₀.a₃ - r * W₀.a₁)
    (W₀.a₆ + r * W₀.a₄ + r ^ 2 * W₀.a₂ + r ^ 3 - u₀ ^ 6 * W'.a₆) (by
      have h' := BSDLocalModelTransport.t_quadratic (W₀⁄K) C
      rw [h] at h'
      simpa [baseChange, hu', hr] using h')
  -- the four relations in `R`
  have e1 : W'.a₁ = w₀ * s := hinj (by
    rw [map_mul, hw₀, hs, ← c1, hw_def]; ring)
  have e2 : 4 * W'.a₂ = w₀ ^ 2 * (3 * r - s ^ 2) := hinj (by
    simp only [map_mul, map_sub, map_pow, map_ofNat, hw₀, hs, hr]
    rw [← c2, hw_def]; ring)
  have e3 : 4 * W'.a₃ = w₀ ^ 3 * t := hinj (by
    simp only [map_mul, map_pow, map_ofNat, hw₀, ht]
    rw [← c3, hw_def]; ring)
  have e4 : 16 * W'.a₄ = w₀ ^ 4 * (4 * B + 3 * r ^ 2 - 2 * s * t) := hinj (by
    simp only [map_mul, map_sub, map_add, map_pow, map_ofNat, hw₀, hs, hr, ht]
    rw [← c4, hw_def]; simp only [map_mul, map_ofNat]; ring)
  -- in residue characteristic two a unit discriminant needs `a₁'` or `a₃'` a unit
  have hu13 : IsUnit W'.a₁ ∨ IsUnit W'.a₃ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨α1, hα1⟩ := (hdich W'.a₁).resolve_left hcon.1
    obtain ⟨α3, hα3⟩ := (hdich W'.a₃).resolve_left hcon.2
    have hb2 : W'.b₂ = 2 * (2 * α1 ^ 2 + 2 * W'.a₂) := by rw [b₂, hα1]; ring
    have hb4 : W'.b₄ = 2 * (W'.a₄ + α1 * W'.a₃) := by rw [b₄, hα1]; ring
    have hb6 : W'.b₆ = 2 * (2 * α3 ^ 2 + 2 * W'.a₆) := by rw [b₆, hα3]; ring
    have hdvd : (2 : R) ∣ W'.Δ := by
      refine ⟨-2 * (2 * α1 ^ 2 + 2 * W'.a₂) ^ 2 * W'.b₈
          - 32 * (W'.a₄ + α1 * W'.a₃) ^ 3 - 54 * (2 * α3 ^ 2 + 2 * W'.a₆) ^ 2
          + 36 * (2 * α1 ^ 2 + 2 * W'.a₂) * (W'.a₄ + α1 * W'.a₃) * (2 * α3 ^ 2 + 2 * W'.a₆), ?_⟩
      rw [Δ, hb2, hb4, hb6]; ring
    exact h2 (isUnit_of_dvd_unit hdvd hΔ)
  exact two_adic_change_contra hdich h2 h20 w₀ B r s t W'.a₁ W'.a₂ W'.a₃ W'.a₄ hw₀u hB
    e1 e2 e3 e4 hu13

end BadTwo

end CMHecke

namespace CMHecke

open WeierstrassCurve Polynomial NumberField IsDedekindDomain

/-- Arithmetic of the completed integers at the place of a rational prime `q`: every element is
a unit or divisible by `q`, `q` is a nonzero nonunit, and integers prime to `q` are units. -/
lemma adicCompletionIntegers_facts (v : HeightOneSpectrum (𝓞 ℚ)) :
    (∀ x : v.adicCompletionIntegers ℚ,
        IsUnit x ∨ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ∣ x) ∧
      ¬ IsUnit ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ∧
      ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : v.adicCompletionIntegers ℚ) ≠ 0 ∧
      ∀ n : ℤ, ¬ ((Rat.HeightOneSpectrum.primesEquiv v : ℕ) : ℤ) ∣ n →
        IsUnit (n : v.adicCompletionIntegers ℚ) := by
  set q : ℕ := (Rat.HeightOneSpectrum.primesEquiv v : ℕ) with hq
  have : Fact q.Prime := ⟨(Rat.HeightOneSpectrum.primesEquiv v).2⟩
  let e₁ : v.adicCompletionIntegers ℚ ≃+* ℤ_[q] :=
    (Rat.HeightOneSpectrum.adicCompletionIntegers.padicIntEquiv v).toRingEquiv
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (Fact.out : q.Prime).one_lt
  refine ⟨fun x => ?_, fun h => ?_, fun h => ?_, fun n hn => ?_⟩
  · by_cases hx : IsUnit (e₁ x)
    · exact Or.inl ((isUnit_map_iff e₁ x).mp hx)
    · right
      have hlt : ‖e₁ x‖ < 1 :=
        lt_of_le_of_ne (PadicInt.norm_le_one _) (fun h => hx (PadicInt.isUnit_iff.mpr h))
      obtain ⟨c, hc⟩ := (PadicInt.norm_lt_one_iff_dvd _).mp hlt
      refine ⟨e₁.symm c, e₁.injective ?_⟩
      rw [map_mul, map_natCast, e₁.apply_symm_apply, hc]
  · have h' := (isUnit_map_iff e₁ _).mpr h
    rw [map_natCast, PadicInt.isUnit_iff, PadicInt.norm_p] at h'
    have : (q : ℝ) = 1 := inv_eq_one.mp h'
    linarith
  · have h' := congrArg (fun y => ‖e₁ y‖) h
    simp only [map_natCast, map_zero, norm_zero, PadicInt.norm_p] at h'
    have : (0 : ℝ) < (q : ℝ)⁻¹ := inv_pos.mpr (by linarith)
    linarith
  · refine (isUnit_map_iff e₁ _).mp ?_
    rw [map_intCast, PadicInt.isUnit_iff]
    exact le_antisymm (PadicInt.norm_le_one _)
      (not_lt.mp (fun h => hn ((PadicInt.norm_int_lt_one_iff_dvd n).mp h)))

/-- (L4 at 2, remaining case) For `A = 4 B` with `B` odd, `y^2 = x^3 + A x` has additive
reduction at `2`: `L(E, 2^k) = 0` for `k ≥ 1`. -/
theorem LFunction_x3_add_ax_two (B : ℤ) (hB : ¬ (2 : ℤ) ∣ B) (k : ℕ) (hk : 1 ≤ k) :
    (⟨0, 0, 0, ((4 * B : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction (2 ^ k) = 0 := by
  have hL := LFunction_prime_pow (⟨0, 0, 0, ((4 * B : ℤ) : ℚ), 0⟩ : WeierstrassCurve ℚ)
    (⟨2, Nat.prime_two⟩ : Nat.Primes) k
  simp only at hL
  rw [hL]
  refine localPowerSeries_coeff_of_localPolynomial_eq_one _ _ ?_ k hk
  set v := (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).symm (⟨2, Nat.prime_two⟩ : Nat.Primes)
    with hv
  set R := v.adicCompletionIntegers ℚ
  set K := v.adicCompletion ℚ
  have hq : (Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ) = 2 :=
    congrArg Subtype.val ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)).apply_symm_apply
      (⟨2, Nat.prime_two⟩ : Nat.Primes))
  obtain ⟨hdich, hnu, hq0, hint⟩ := adicCompletionIntegers_facts v
  have h2R : ((Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ) v : ℕ) : R) = 2 := by
    rw [hq]; norm_num
  rw [h2R] at hdich hnu hq0
  have hBu : IsUnit (B : R) := hint B (by rw [hq]; exact_mod_cast hB)
  have hB0 : B ≠ 0 := by rintro rfl; exact hB (dvd_zero 2)
  set E : WeierstrassCurve ℚ := ⟨0, 0, 0, ((4 * B : ℤ) : ℚ), 0⟩ with hE
  have hEΔ : E.Δ = ((-4096 * B ^ 3 : ℤ) : ℚ) := by
    simp only [E, Δ, b₂, b₄, b₆, b₈]; push_cast; ring
  have hEc4 : E.c₄ = ((-192 * B : ℤ) : ℚ) := by
    simp only [E, c₄, b₂, b₄]; push_cast; ring
  have hEne : E.Δ ≠ 0 := by rw [hEΔ]; push_cast; simp [hB0]
  have : E.IsElliptic := ⟨isUnit_iff_ne_zero.mpr hEne⟩
  have hEj : E.j = 1728 := by
    have h := j_mul_Δ E
    rw [← eq_div_iff hEne] at h
    rw [h, hEΔ, hEc4]
    push_cast
    field_simp
    ring
  have : (E.baseChange K).IsElliptic :=
    inferInstanceAs (E.map (algebraMap ℚ K)).IsElliptic
  refine localPolynomial_eq_one_of_no_good_model R (E.baseChange K) ⟨1728, ?_⟩ ?_
  · show algebraMap R K 1728 = (E.map (algebraMap ℚ K)).j
    rw [map_j, hEj, map_ofNat, map_ofNat]
  · intro C W' hC hΔ
    refine no_good_model_four_mul R hdich hnu hq0 (B : R) hBu C W' ?_ hΔ
    rw [← hC]
    congr 1
    ext
    all_goals simp only [E, baseChange, map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, map_zero]
    rw [map_intCast, map_mul, map_ofNat, map_intCast, Int.cast_mul, Int.cast_ofNat]

end CMHecke


namespace CMHecke

open GaussianInt


lemma mem_normSet {n : ℕ} {z : GaussianInt} : z ∈ ((((Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ) ×ˢ Finset.Icc (-((n : ℕ) : ℤ)) ((n : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((n : ℕ) : ℤ))) ↔ z.norm = (n : ℤ) := by
  rw [Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨mem_gaussBox_of_norm h, h⟩⟩

/-- Gaussian integers with coprime norms are coprime. -/
lemma isCoprime_of_norm_coprime {x y : GaussianInt} {a c : ℕ} (hx : x.norm = a)
    (hy : y.norm = c) (hac : a.Coprime c) : IsCoprime x y := by
  obtain ⟨s, t, hst⟩ : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hac
  refine ⟨(s : GaussianInt) * star x, (t : GaussianInt) * star y, ?_⟩
  have h1 : ((a : ℤ) : GaussianInt) = x * star x := by
    rw [← hx]; exact Zsqrtd.norm_eq_mul_conj x
  have h2 : ((c : ℤ) : GaussianInt) = y * star y := by
    rw [← hy]; exact Zsqrtd.norm_eq_mul_conj y
  have h3 := congrArg (fun n : ℤ => (n : GaussianInt)) hst
  simp only [Int.cast_add, Int.cast_mul, Int.cast_one] at h3
  rw [h1, h2] at h3
  linear_combination h3

/-- Two factorizations with coprime norms differ by a unit. -/
lemma factor_unique {z1 z2 w1 w2 : GaussianInt} {a c : ℕ} (ha : z1.norm = a) (hc : z2.norm = c)
    (ha' : w1.norm = a) (hc' : w2.norm = c) (hac : a.Coprime c) (ha0 : 0 < a)
    (h : z1 * z2 = w1 * w2) :
    ∃ u : GaussianIntˣ, w1 = u * z1 ∧ w2 = ↑u⁻¹ * z2 := by
  have h1 : w1 ∣ z1 :=
    (isCoprime_of_norm_coprime ha' hc hac).dvd_of_dvd_mul_right ⟨w2, h⟩
  have h2 : z1 ∣ w1 :=
    (isCoprime_of_norm_coprime ha hc' hac).dvd_of_dvd_mul_right ⟨z2, h.symm⟩
  obtain ⟨u, hu⟩ := associated_of_dvd_dvd h2 h1
  have hz1 : z1 ≠ 0 := by
    rintro rfl
    simp at ha
    omega
  have hz2 : z2 = ↑u * w2 := mul_left_cancel₀ hz1 (by rw [h, ← hu]; ring)
  refine ⟨u, by rw [← hu, mul_comm], ?_⟩
  rw [hz2, ← mul_assoc, Units.inv_mul, one_mul]

/-- An element of norm `a c` (coprime, `a > 0`) factors as elements of norms `a` and `c`. -/
lemma exists_factor {z : GaussianInt} {a c : ℕ} (ha0 : 0 < a) (hac : a.Coprime c)
    (hz : z.norm = ((a * c : ℕ) : ℤ)) :
    ∃ z1 z2 : GaussianInt, z1.norm = a ∧ z2.norm = c ∧ z1 * z2 = z := by
  set g := EuclideanDomain.gcd z (a : GaussianInt) with hg
  have hgz : g ∣ z := EuclideanDomain.gcd_dvd_left _ _
  have hga : g ∣ (a : GaussianInt) := EuclideanDomain.gcd_dvd_right _ _
  have hbez : g = z * EuclideanDomain.gcdA z (a : GaussianInt) +
      (a : GaussianInt) * EuclideanDomain.gcdB z (a : GaussianInt) :=
    EuclideanDomain.gcd_eq_gcd_ab z (a : GaussianInt)
  obtain ⟨s, t, hst⟩ : IsCoprime (a : ℤ) (c : ℤ) := Nat.isCoprime_iff_coprime.mpr hac
  have hn1 : g.norm ∣ (a : ℤ) := by
    obtain ⟨k, hk⟩ := hgz
    obtain ⟨l, hl⟩ := hga
    have d1 : g.norm ∣ (a : ℤ) * c := ⟨k.norm, by rw [← Nat.cast_mul, ← hz, hk, Zsqrtd.norm_mul]⟩
    have d2 : g.norm ∣ (a : ℤ) * a := ⟨l.norm, by
      have := congrArg Zsqrtd.norm hl
      rw [Zsqrtd.norm_mul, show (a : GaussianInt) = ((a : ℤ) : GaussianInt) by norm_cast,
        Zsqrtd.norm_intCast] at this
      exact this⟩
    have : (a : ℤ) = t * ((a : ℤ) * c) + s * ((a : ℤ) * a) := by linear_combination -(a : ℤ) * hst
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right d1 _) (dvd_mul_of_dvd_right d2 _)
  have hn2 : (a : ℤ) ∣ g.norm := by
    set A := EuclideanDomain.gcdA z (a : GaussianInt)
    set Bc := EuclideanDomain.gcdB z (a : GaussianInt)
    have hzz : z * star z = (a : GaussianInt) * (c : GaussianInt) := by
      rw [← Zsqrtd.norm_eq_mul_conj, hz]; push_cast; ring
    have hsg : star g = star z * star A + (a : GaussianInt) * star Bc := by
      rw [hbez, star_add, star_mul, star_mul, star_natCast]; ring
    have hd : ((a : ℤ) : GaussianInt) ∣ ((g.norm : ℤ) : GaussianInt) := by
      refine ⟨(c : GaussianInt) * A * star A + z * A * star Bc + Bc * star z * star A +
        (a : GaussianInt) * Bc * star Bc, ?_⟩
      rw [Zsqrtd.norm_eq_mul_conj, hsg]
      nth_rewrite 1 [hbez]
      push_cast
      linear_combination (A * star A) * hzz
    exact (Zsqrtd.intCast_dvd_intCast _ _).mp hd
  have hng : g.norm = a :=
    Int.dvd_antisymm (GaussianInt.norm_nonneg g) (by positivity) hn1 hn2
  obtain ⟨z2, hz2⟩ := hgz
  refine ⟨g, z2, hng, ?_, hz2.symm⟩
  have := congrArg Zsqrtd.norm hz2
  rw [Zsqrtd.norm_mul, hng, hz] at this
  push_cast at this
  have ha' : (a : ℤ) ≠ 0 := by exact_mod_cast ha0.ne'
  exact (mul_left_cancel₀ ha' this).symm

/-- The fibre of `(z1, z2) ↦ z1 z2` over an element of norm `a c` has four elements. -/
lemma card_fiber {a c : ℕ} (ha0 : 0 < a) (hac : a.Coprime c) {y : GaussianInt}
    (hy : y ∈ ((((Finset.Icc (-((a * c : ℕ) : ℤ)) ((a * c : ℕ) : ℤ) ×ˢ Finset.Icc (-((a * c : ℕ) : ℤ)) ((a * c : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((a * c : ℕ) : ℤ)))) :
    ((((((Finset.Icc (-((a : ℕ) : ℤ)) ((a : ℕ) : ℤ) ×ˢ Finset.Icc (-((a : ℕ) : ℤ)) ((a : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((a : ℕ) : ℤ))) ×ˢ ((((Finset.Icc (-((c : ℕ) : ℤ)) ((c : ℕ) : ℤ) ×ˢ Finset.Icc (-((c : ℕ) : ℤ)) ((c : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((c : ℕ) : ℤ)))).filter (fun p => p.1 * p.2 = y)).card = 4 := by
  obtain ⟨z1, z2, h1, h2, h12⟩ := exists_factor ha0 hac (mem_normSet.mp hy)
  have hz1 : z1 ≠ 0 := by
    rintro rfl
    simp at h1
    omega
  have hunit1 : ∀ u : GaussianInt, u.norm = 1 → u * star u = 1 := by
    intro u hu
    rw [← Zsqrtd.norm_eq_mul_conj, hu]
    rfl
  rw [← card_norm_one]
  symm
  refine Finset.card_bij (fun u _ => (u * z1, star u * z2)) ?_ ?_ ?_
  · intro u hu
    have hu1 : u.norm = 1 := by simpa using (Finset.mem_filter.mp hu).2
    rw [Finset.mem_filter, Finset.mem_product, mem_normSet, mem_normSet]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Zsqrtd.norm_mul, hu1, h1, one_mul]
    · rw [Zsqrtd.norm_mul, Zsqrtd.norm_conj, hu1, h2, one_mul]
    · show u * z1 * (star u * z2) = y
      rw [← h12]
      linear_combination (z1 * z2) * hunit1 u hu1
  · intro u _ u' _ h
    have := congrArg Prod.fst h
    exact mul_right_cancel₀ hz1 this
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product, mem_normSet, mem_normSet] at hp
    obtain ⟨⟨hp1, hp2⟩, hp12⟩ := hp
    obtain ⟨v, hv1, hv2⟩ := factor_unique h1 h2 hp1 hp2 hac ha0 (h12.trans hp12.symm)
    have hvn : (v : GaussianInt).norm = 1 :=
      (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr v.isUnit
    refine ⟨(v : GaussianInt), Finset.mem_filter.mpr
      ⟨mem_gaussBox_of_norm (by simpa using hvn), by simpa using hvn⟩, ?_⟩
    have hstar : star (v : GaussianInt) = ↑v⁻¹ := by
      calc star (v : GaussianInt) = ↑v⁻¹ * ((v : GaussianInt) * star (v : GaussianInt)) := by
            rw [← mul_assoc, Units.inv_mul, one_mul]
        _ = ↑v⁻¹ := by rw [hunit1 _ hvn, mul_one]
    exact Prod.ext hv1.symm (by simp only; rw [hstar, hv2])

/-- Norm sums of a multiplicative function multiply over coprime norms, up to the four units. -/
theorem sum_normSet_mul (ψ : GaussianInt → ℂ) (hψ : ∀ x y, ψ (x * y) = ψ x * ψ y) {a c : ℕ}
    (ha0 : 0 < a) (hac : a.Coprime c) :
    (∑ z ∈ ((((Finset.Icc (-((a : ℕ) : ℤ)) ((a : ℕ) : ℤ) ×ˢ Finset.Icc (-((a : ℕ) : ℤ)) ((a : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((a : ℕ) : ℤ))), ψ z) * (∑ z ∈ ((((Finset.Icc (-((c : ℕ) : ℤ)) ((c : ℕ) : ℤ) ×ˢ Finset.Icc (-((c : ℕ) : ℤ)) ((c : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((c : ℕ) : ℤ))), ψ z) = 4 * ∑ z ∈ ((((Finset.Icc (-((a * c : ℕ) : ℤ)) ((a * c : ℕ) : ℤ) ×ˢ Finset.Icc (-((a * c : ℕ) : ℤ)) ((a * c : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((a * c : ℕ) : ℤ))), ψ z := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  rw [← Finset.sum_fiberwise_of_maps_to (t := ((((Finset.Icc (-((a * c : ℕ) : ℤ)) ((a * c : ℕ) : ℤ) ×ˢ Finset.Icc (-((a * c : ℕ) : ℤ)) ((a * c : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((a * c : ℕ) : ℤ)))) (g := fun p => p.1 * p.2)]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    have hfib : ∀ p ∈ (((((Finset.Icc (-((a : ℕ) : ℤ)) ((a : ℕ) : ℤ) ×ˢ Finset.Icc (-((a : ℕ) : ℤ)) ((a : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((a : ℕ) : ℤ))) ×ˢ ((((Finset.Icc (-((c : ℕ) : ℤ)) ((c : ℕ) : ℤ) ×ˢ Finset.Icc (-((c : ℕ) : ℤ)) ((c : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((c : ℕ) : ℤ)))).filter (fun p => p.1 * p.2 = y),
        ψ p.1 * ψ p.2 = ψ y := by
      intro p hp
      rw [Finset.mem_filter] at hp
      rw [← hψ, hp.2]
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, nsmul_eq_mul, card_fiber ha0 hac hy]
    norm_num
  · intro p hp
    rw [Finset.mem_product, mem_normSet, mem_normSet] at hp
    rw [mem_normSet, Zsqrtd.norm_mul, hp.1, hp.2]
    push_cast
    ring

/-- (B1) `b` is multiplicative on coprime arguments, for any finite character `χ`. -/
theorem b_mul {m : ℕ}
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hunit : ∀ u : GaussianIntˣ,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) u.val) *
        GaussianInt.toComplex u.val = 1)
    (a c : ℕ) (hac : a.Coprime c) :
    (∑' z : GaussianInt, if z.norm = ((a * c : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4 =
      ((∑' z : GaussianInt, if z.norm = ((a : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4) *
      ((∑' z : GaussianInt, if z.norm = ((c : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4) := by
  set q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
  rcases Nat.eq_zero_or_pos a with rfl | ha0
  · have hc : c = 1 := Nat.coprime_zero_left c |>.mp hac
    subst hc
    rw [b_one χ hunit, mul_one, mul_one]
  rcases Nat.eq_zero_or_pos c with rfl | hc0
  · have ha : a = 1 := Nat.coprime_zero_right a |>.mp hac
    subst ha
    rw [b_one χ hunit, one_mul, one_mul]
  rw [tsum_norm_eq_sum, tsum_norm_eq_sum, tsum_norm_eq_sum]
  have h := sum_normSet_mul (fun z => χ (q z) * GaussianInt.toComplex z)
    (fun x y => by simp only [map_mul]; ring) ha0 hac
  rw [div_mul_div_comm, h]
  ring

end CMHecke


namespace CMHecke

open GaussianInt

/-- An element whose norm shares a prime factor with `m` is not a unit modulo `m`,
so every character modulo `m` vanishes on it. -/
lemma chi_eq_zero_of_prime_dvd {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (z : GaussianInt) (hz : (p : ℤ) ∣ z.norm) :
    χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) = 0 := by
  set q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
  apply MulChar.map_nonunit
  rintro ⟨u, hu⟩
  obtain ⟨w, hw⟩ := Ideal.Quotient.mk_surjective (u⁻¹ : (GaussianInt ⧸ _)ˣ).val
  have h1 : q (z * w) = q 1 := by
    rw [map_mul, map_one, ← hu]
    rw [show q w = ((u⁻¹ : (GaussianInt ⧸ _)ˣ) : GaussianInt ⧸ _) from hw, Units.mul_inv]
  rw [Ideal.Quotient.eq, Ideal.mem_span_singleton] at h1
  obtain ⟨y, hy⟩ := h1
  have hzw : z * w = 1 + (m : GaussianInt) * y := by linear_combination hy
  have hnorm : ((m : ℤ) : GaussianInt) ∣ ((z.norm * w.norm - 1 : ℤ) : GaussianInt) := by
    refine ⟨y + star y + (m : GaussianInt) * y * star y, ?_⟩
    have hn : ((z.norm * w.norm : ℤ) : GaussianInt) = (z * w) * star (z * w) := by
      rw [← Zsqrtd.norm_mul]; exact Zsqrtd.norm_eq_mul_conj _
    have hs : star (z * w) = 1 + (m : GaussianInt) * star y := by
      rw [hzw, star_add, star_one, star_mul, star_natCast, mul_comm]
    push_cast at hn ⊢
    rw [hn, hs, hzw]
    ring
  have hmz : (m : ℤ) ∣ z.norm * w.norm - 1 := (Zsqrtd.intCast_dvd_intCast _ _).mp hnorm
  have hp1 : (p : ℤ) ∣ 1 := by
    have h2 : (p : ℤ) ∣ z.norm * w.norm - 1 := (Int.natCast_dvd_natCast.mpr hpm).trans hmz
    have h3 : (p : ℤ) ∣ z.norm * w.norm := dvd_mul_of_dvd_left hz _
    have := dvd_sub h3 h2
    simpa using this
  have : p ∣ 1 := by exact_mod_cast hp1
  exact hp.one_lt.ne' (Nat.dvd_one.mp this)

/-- (B1, bad primes) If `p ∣ m` then `b (p ^ k) = 0` for `k ≥ 1`. -/
theorem b_bad {m p : ℕ} (hp : p.Prime) (hpm : p ∣ m)
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (k : ℕ) (hk : 1 ≤ k) :
    (∑' z : GaussianInt, if z.norm = ((p ^ k : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4 = 0 := by
  have h0 : ∀ z : GaussianInt, (if z.norm = ((p ^ k : ℕ) : ℤ) then
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
        GaussianInt.toComplex z else 0) = 0 := by
    intro z
    split_ifs with hz
    · rw [chi_eq_zero_of_prime_dvd hp hpm χ z ⟨(p : ℤ) ^ (k - 1), by
        rw [hz]; push_cast; rw [← pow_succ']; congr 1; omega⟩, zero_mul]
    · rfl
  simp only [h0, tsum_zero, zero_div]

end CMHecke


namespace CMHecke

open GaussianInt

lemma norm_pow' (z : GaussianInt) (n : ℕ) : (z ^ n).norm = z.norm ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, Zsqrtd.norm_mul, ih, pow_succ]

/-- A Gaussian integer whose norm is a rational prime is a prime element. -/
lemma prime_of_norm_prime {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hπ : π.norm = p) :
    Prime π := by
  apply Irreducible.prime
  refine irreducible_iff.mpr ⟨fun h => ?_, fun x y hxy => ?_⟩
  · have h1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) π).mpr h
    rw [hπ] at h1
    have : p = 1 := by exact_mod_cast h1
    exact hp.one_lt.ne' this
  · have hn := congrArg Zsqrtd.norm hxy
    rw [Zsqrtd.norm_mul, hπ] at hn
    have hx0 := GaussianInt.norm_nonneg x
    have hy0 := GaussianInt.norm_nonneg y
    have hx1 := Int.natAbs_of_nonneg hx0
    have hy1 := Int.natAbs_of_nonneg hy0
    have hnat : x.norm.natAbs * y.norm.natAbs = p := by
      have := congrArg Int.natAbs hn
      rw [Int.natAbs_mul] at this
      simpa using this.symm
    have hpr : (x.norm.natAbs * y.norm.natAbs).Prime := by rw [hnat]; exact hp
    rcases Nat.prime_mul_iff.mp hpr with ⟨_, h⟩ | ⟨_, h⟩
    · right; exact (Zsqrtd.norm_eq_one_iff' (by norm_num) y).mp (by omega)
    · left; exact (Zsqrtd.norm_eq_one_iff' (by norm_num) x).mp (by omega)

lemma not_prime_mul_self {a : ℤ} {p : ℕ} (hp : p.Prime) (h : (p : ℤ) = a * a) : False := by
  have h1 : a.natAbs * a.natAbs = p := by
    have := congrArg Int.natAbs h
    rw [Int.natAbs_mul] at this
    simpa using this.symm
  have hpr : (a.natAbs * a.natAbs).Prime := by rw [h1]; exact hp
  rcases Nat.prime_mul_iff.mp hpr with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;>
    (rw [h3] at h2; exact Nat.not_prime_one h2)

/-- For an odd prime `p = N π`, `π` does not divide its conjugate. -/
lemma not_dvd_star {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hπ : π.norm = p) :
    ¬ π ∣ star π := by
  rintro ⟨w, hw⟩
  have hn := congrArg Zsqrtd.norm hw
  rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, hπ] at hn
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hw1 : w.norm = 1 := (mul_left_cancel₀ hp0 (hn.symm.trans (mul_one _).symm))
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have hab := norm_eq_re_im π
  rw [hπ] at hab
  rcases (norm_eq_one_iff_mem w).mp hw1 with rfl | rfl | rfl | rfl
  · have h2 := congrArg Zsqrtd.im hw
    simp at h2
    have hb : π.im = 0 := by linarith
    rw [hb] at hab
    exact not_prime_mul_self hp (by rw [hab]; ring)
  · have h1 := congrArg Zsqrtd.re hw
    simp at h1
    have ha : π.re = 0 := by linarith
    rw [ha] at hab
    exact not_prime_mul_self hp (by rw [hab]; ring)
  · have h1 := congrArg Zsqrtd.re hw
    simp at h1
    have h2 : (p : ℤ) = 2 * (π.re * π.re) := by rw [hab, h1]; ring
    omega
  · have h1 := congrArg Zsqrtd.re hw
    simp at h1
    have h2 : (p : ℤ) = 2 * (π.re * π.re) := by rw [hab, h1]; ring
    omega

/-- Every element of norm `p^k` (with `p = N π` prime) is `u π^j conj(π)^(k-j)`, `u` a unit. -/
lemma exists_split_form {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hπ : π.norm = p) :
    ∀ (k : ℕ) (z : GaussianInt), z.norm = ((p ^ k : ℕ) : ℤ) →
      ∃ u : GaussianInt, u.norm = 1 ∧ ∃ j ≤ k, z = u * π ^ j * star π ^ (k - j) := by
  have hprime := prime_of_norm_prime hp hπ
  have hpπ : (p : GaussianInt) = π * star π := by
    have h := Zsqrtd.norm_eq_mul_conj π
    rw [hπ] at h
    exact_mod_cast h
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  intro k
  induction k with
  | zero =>
    intro z hz
    exact ⟨z, by simpa using hz, 0, le_rfl, by simp⟩
  | succ k ih =>
    intro z hz
    have hdvd : π ∣ z * star z := by
      rw [← Zsqrtd.norm_eq_mul_conj, hz]
      refine ⟨star π * (p : GaussianInt) ^ k, ?_⟩
      push_cast
      linear_combination (p : GaussianInt) ^ k * hpπ
    rcases hprime.dvd_or_dvd hdvd with ⟨z', hz'⟩ | ⟨y, hy⟩
    · have hn' : z'.norm = ((p ^ k : ℕ) : ℤ) := by
        have := congrArg Zsqrtd.norm hz'
        rw [Zsqrtd.norm_mul, hπ, hz] at this
        push_cast at this ⊢
        exact mul_left_cancel₀ hp0 (this.symm.trans (by ring))
      obtain ⟨u, hu, j, hj, hu'⟩ := ih z' hn'
      refine ⟨u, hu, j + 1, by omega, ?_⟩
      rw [hz', hu', show k + 1 - (j + 1) = k - j by omega]
      ring
    · have hz2 : z = star π * star y := by
        have := congrArg star hy
        rw [star_star, star_mul] at this
        rw [this, mul_comm]
      have hn' : (star y).norm = ((p ^ k : ℕ) : ℤ) := by
        have := congrArg Zsqrtd.norm hy
        rw [Zsqrtd.norm_conj, Zsqrtd.norm_mul, hπ, hz] at this
        rw [Zsqrtd.norm_conj]
        push_cast at this ⊢
        exact mul_left_cancel₀ hp0 (this.symm.trans (by ring))
      obtain ⟨u, hu, j, hj, hu'⟩ := ih (star y) hn'
      refine ⟨u, hu, j, by omega, ?_⟩
      rw [hz2, hu', show k + 1 - j = (k - j) + 1 by omega]
      ring

/-- The forms `u π^j conj(π)^(k-j)` are distinct for odd `p`. -/
lemma split_form_inj {π : GaussianInt} {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hπ : π.norm = p)
    {k j j' : ℕ} (hj : j ≤ k) (hj' : j' ≤ k) {u u' : GaussianInt} (hu : IsUnit u)
    (hu' : IsUnit u')
    (h : u * π ^ j * star π ^ (k - j) = u' * π ^ j' * star π ^ (k - j')) : u = u' ∧ j = j' := by
  have hprime := prime_of_norm_prime hp hπ
  have hπ0 : π ≠ 0 := hprime.ne_zero
  have hs0 : star π ≠ 0 := by
    intro h0
    apply hπ0
    have := congrArg star h0
    rwa [star_star, star_zero] at this
  have hnd := not_dvd_star hp hp2 hπ
  have key : ∀ {j j' : ℕ} {u u' : GaussianInt}, j < j' → j' ≤ k → IsUnit u →
      u * π ^ j * star π ^ (k - j) = u' * π ^ j' * star π ^ (k - j') → False := by
    intro j j' u u' hlt hj'k hu h
    have e1 : π ^ j' = π ^ j * π ^ (j' - j) := by rw [← pow_add]; congr 1; omega
    have e2 : star π ^ (k - j) = star π ^ (k - j') * star π ^ (j' - j) := by
      rw [← pow_add]; congr 1; omega
    rw [e1, e2] at h
    have h' : (π ^ j * star π ^ (k - j')) * (u * star π ^ (j' - j)) =
        (π ^ j * star π ^ (k - j')) * (u' * π ^ (j' - j)) := by linear_combination h
    have h'' := mul_left_cancel₀ (mul_ne_zero (pow_ne_zero _ hπ0) (pow_ne_zero _ hs0)) h'
    have hdvd : π ∣ u * star π ^ (j' - j) := by
      rw [h'']
      exact Dvd.dvd.mul_left (dvd_pow_self π (by omega)) u'
    rcases hprime.dvd_or_dvd hdvd with h1 | h1
    · exact hprime.not_isUnit (isUnit_of_dvd_unit h1 hu)
    · exact hnd (hprime.dvd_of_dvd_pow h1)
  rcases lt_trichotomy j j' with hlt | heq | hgt
  · exact (key hlt hj' hu h).elim
  · subst heq
    exact ⟨mul_right_cancel₀ (pow_ne_zero _ hπ0) (mul_right_cancel₀ (pow_ne_zero _ hs0) h), rfl⟩
  · exact (key hgt hj hu' h.symm).elim

/-- (B1, split primes) For an odd prime `p = N π`:
`b (p ^ k) = ∑_{j ≤ k} ψ(π)^j ψ(conj π)^(k-j)` with `ψ(z) = χ(z) z`. -/
theorem b_split {m : ℕ}
    (χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ)
    (hunit : ∀ u : GaussianIntˣ,
      χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) u.val) *
        GaussianInt.toComplex u.val = 1)
    {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) {π : GaussianInt} (hπ : π.norm = p) (k : ℕ) :
    (∑' z : GaussianInt, if z.norm = ((p ^ k : ℕ) : ℤ) then
        χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) z) *
          GaussianInt.toComplex z else 0) / 4 =
      ∑ j ∈ Finset.range (k + 1),
        (χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) π) *
          GaussianInt.toComplex π) ^ j *
        (χ (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) (star π)) *
          GaussianInt.toComplex (star π)) ^ (k - j) := by
  set q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
  set ψ : GaussianInt → ℂ := fun z => χ (q z) * GaussianInt.toComplex z with hψ
  have hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y := fun x y => by
    simp only [hψ, map_mul]; ring
  have hψu : ∀ u : GaussianInt, u.norm = 1 → ψ u = 1 := fun u hu => by
    have hu' : IsUnit u := (Zsqrtd.norm_eq_one_iff' (by norm_num) u).mp hu
    simp only [hψ]
    simpa using hunit hu'.unit
  have hψpow : ∀ z n, ψ (z ^ n) = ψ z ^ n := by
    intro z n
    induction n with
    | zero => simp [hψ]
    | succ n ih => rw [pow_succ, hψmul, ih, pow_succ]
  rw [tsum_norm_eq_sum]
  change (∑ z ∈ ((((Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ) ×ˢ Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((p ^ k : ℕ) : ℤ))), ψ z) / 4 = _
  have himg : ((((Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ) ×ˢ Finset.Icc (-((p ^ k : ℕ) : ℤ)) ((p ^ k : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((p ^ k : ℕ) : ℤ))) = (((((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ))) ×ˢ Finset.range (k + 1)).image
      (fun x => x.1 * π ^ x.2 * star π ^ (k - x.2)) := by
    ext z
    rw [mem_normSet, Finset.mem_image]
    constructor
    · intro hz
      obtain ⟨u, hu, j, hj, rfl⟩ := exists_split_form hp hπ k z hz
      exact ⟨(u, j), Finset.mem_product.mpr
        ⟨mem_normSet.mpr (by simpa using hu), Finset.mem_range.mpr (by omega)⟩, rfl⟩
    · rintro ⟨⟨u, j⟩, hmem, rfl⟩
      rw [Finset.mem_product, mem_normSet, Finset.mem_range] at hmem
      simp only
      rw [Zsqrtd.norm_mul, Zsqrtd.norm_mul, norm_pow', norm_pow', Zsqrtd.norm_conj, hπ, hmem.1]
      push_cast
      rw [one_mul, ← pow_add]
      congr 1
      omega
  rw [himg, Finset.sum_image]
  · rw [Finset.sum_product]
    have hin : ∀ u ∈ ((((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ))), ∑ j ∈ Finset.range (k + 1), ψ (u * π ^ j * star π ^ (k - j)) =
        ∑ j ∈ Finset.range (k + 1), ψ π ^ j * ψ (star π) ^ (k - j) := by
      intro u hu
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hψmul, hψmul, hψpow, hψpow, hψu u (by simpa using mem_normSet.mp hu), one_mul]
    rw [Finset.sum_congr rfl hin, Finset.sum_const, nsmul_eq_mul]
    have hc : (((((Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ) ×ˢ Finset.Icc (-((1 : ℕ) : ℤ)) ((1 : ℕ) : ℤ)).image fun ab => (⟨ab.1, ab.2⟩ : GaussianInt))).filter (fun z => z.norm = ((1 : ℕ) : ℤ)))).card = 4 := card_norm_one
    rw [hc]
    simp only [hψ]
    push_cast
    ring
  · intro x hx y hy hxy
    simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe,
      Finset.mem_range, mem_normSet] at hx hy
    have hux : IsUnit x.1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mp (by simpa using hx.1)
    have huy : IsUnit y.1 := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mp (by simpa using hy.1)
    obtain ⟨h1, h2⟩ := split_form_inj hp hp2 hπ (by omega) (by omega) hux huy hxy
    exact Prod.ext h1 h2

end CMHecke


namespace CMHecke

open GaussianInt

-- ===== helper lemmas for main =====

lemma exists_primary {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1) :
    ∃ π : GaussianInt, π.norm = p ∧ π.im % 2 = 0 ∧ (π.re + π.im) % 4 = 1 := by
  have := Fact.mk hp
  obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
  have hxy : (a : ℤ) * a + (b : ℤ) * b = p := by rw [← hab]; push_cast; ring
  have h4 : ((a : ℤ) * a + (b : ℤ) * b) % 4 = 1 := by rw [hxy]; omega
  have n1 : ∀ x y : ℤ, x * x + y * y = p → (⟨x, y⟩ : GaussianInt).norm = p := by
    intro x y h
    rw [Zsqrtd.norm_def]
    dsimp only
    rw [← h]
    ring
  rw [Int.add_emod, Int.mul_emod, Int.mul_emod (b : ℤ)] at h4
  have ha : (a : ℤ) % 4 = 0 ∨ (a : ℤ) % 4 = 1 ∨ (a : ℤ) % 4 = 2 ∨ (a : ℤ) % 4 = 3 := by omega
  have hb : (b : ℤ) % 4 = 0 ∨ (b : ℤ) % 4 = 1 ∨ (b : ℤ) % 4 = 2 ∨ (b : ℤ) % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    rw [ha, hb] at h4 <;> norm_num at h4 <;>
    first
    | exact ⟨⟨a, b⟩, n1 _ _ hxy, by dsimp only; omega, by dsimp only; omega⟩
    | exact ⟨⟨-a, -b⟩, n1 _ _ (by rw [← hxy]; ring), by dsimp only; omega, by dsimp only; omega⟩
    | exact ⟨⟨b, a⟩, n1 _ _ (by rw [← hxy]; ring), by dsimp only; omega, by dsimp only; omega⟩
    | exact ⟨⟨-b, -a⟩, n1 _ _ (by rw [← hxy]; ring), by dsimp only; omega, by dsimp only; omega⟩

lemma exists_quartic_symbol (A : ℤ) {p : ℕ} (hp : p.Prime) (hp1 : p % 4 = 1)
    (hA : ¬ (p : ℤ) ∣ A) {π : GaussianInt} (hπ : π.norm = p) :
    ∃ s : GaussianInt, s.norm = 1 ∧ π ∣ ((-A : ℤ) : GaussianInt) ^ ((p - 1) / 4) - s := by
  have hprime := prime_of_norm_prime hp hπ
  have hferm : (p : ℤ) ∣ (-A) ^ (p - 1) - 1 := by
    have := Fact.mk hp
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have hA' : ((-A : ℤ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, dvd_neg]
      exact hA
    rw [Int.cast_sub, Int.cast_pow, Int.cast_one, ZMod.pow_card_sub_one_eq_one hA', sub_self]
  set c : GaussianInt := ((-A : ℤ) : GaussianInt) with hc
  set x : GaussianInt := c ^ ((p - 1) / 4) with hx
  have hπp : π ∣ ((p : ℤ) : GaussianInt) := by
    refine ⟨star π, ?_⟩
    rw [← Zsqrtd.norm_eq_mul_conj, hπ]
  have h1 : ((p : ℤ) : GaussianInt) ∣ c ^ (p - 1) - 1 := by
    have := (Int.castRingHom GaussianInt).map_dvd hferm
    simpa [hc] using this
  have hx4 : x ^ 4 = c ^ (p - 1) := by
    rw [hx, ← pow_mul]
    congr 1
    omega
  set i : GaussianInt := ⟨0, 1⟩ with hi
  have hii : i * i = -1 := by ext <;> simp [hi]
  have hfac : c ^ (p - 1) - 1 = (x - 1) * (x - -1) * (x - i) * (x - -i) := by
    rw [← hx4]
    linear_combination (x ^ 2 - 1) * hii
  have hd : π ∣ (x - 1) * (x - -1) * (x - i) * (x - -i) := by
    rw [← hfac]; exact dvd_trans hπp h1
  rcases hprime.dvd_or_dvd hd with hd | hd
  · rcases hprime.dvd_or_dvd hd with hd | hd
    · rcases hprime.dvd_or_dvd hd with hd | hd
      · exact ⟨1, by simp [Zsqrtd.norm_def], hd⟩
      · exact ⟨-1, by simp [Zsqrtd.norm_def], hd⟩
    · exact ⟨i, by simp [Zsqrtd.norm_def, hi], hd⟩
  · exact ⟨-i, by simp [Zsqrtd.norm_def, hi], hd⟩

lemma star_primary {π : GaussianInt} (h1 : π.im % 2 = 0) (h2 : (π.re + π.im) % 4 = 1) :
    (star π).im % 2 = 0 ∧ ((star π).re + (star π).im) % 4 = 1 := by
  simp only [Zsqrtd.re_star, Zsqrtd.im_star]
  omega

lemma star_symbol {π s : GaussianInt} {n : ℕ} {c : ℤ} (h : π ∣ (c : GaussianInt) ^ n - s) :
    star π ∣ (c : GaussianInt) ^ n - star s := by
  obtain ⟨w, hw⟩ := h
  refine ⟨star w, ?_⟩
  have h2 := congrArg star hw
  rw [star_sub, star_pow, star_intCast, star_mul'] at h2
  exact h2

lemma isUnit_quot_of_not_dvd {m p : ℕ} (hp : p.Prime) (hpm : ¬ p ∣ m) :
    IsUnit (Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
      ((p : ℤ) : GaussianInt)) := by
  have h1 : IsCoprime (p : ℤ) (m : ℤ) :=
    Nat.isCoprime_iff_coprime.mpr ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpm)
  have h2 := h1.map ((Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))).comp
    (Int.castRingHom GaussianInt))
  have h3 : ((Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))).comp
      (Int.castRingHom GaussianInt)) (m : ℤ) = 0 := by
    rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
    simpa using Ideal.mem_span_singleton_self (m : GaussianInt)
  rw [h3, isCoprime_zero_right] at h2
  simpa using h2

lemma LFunction_bad_prime (A : ℤ) (hA : A ≠ 0) (hfree : ∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ A)
    {p : ℕ} (hp : p.Prime) (hpA : (p : ℤ) ∣ 2 * A) (k : ℕ) (hk : 1 ≤ k) :
    (⟨0, 0, 0, (A : ℚ), 0⟩ : WeierstrassCurve ℚ).LFunction (p ^ k) = 0 := by
  have := Fact.mk hp
  have hAn : A.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hA
  obtain ⟨v, hv⟩ : ∃ v, v = padicValNat p A.natAbs := ⟨_, rfl⟩
  have hv3 : v ≤ 3 := by
    by_contra h
    apply hfree p hp
    have h1 : p ^ 4 ∣ A.natAbs := (padicValNat_dvd_iff_le hAn).mpr (by omega)
    have h2 : ((p ^ 4 : ℕ) : ℤ) ∣ A := Int.ofNat_dvd_left.mpr h1
    exact_mod_cast h2
  have hval : (padicValInt p (64 * A ^ 3) : ℤ) = padicValNat p 64 + 3 * v := by
    rw [padicValInt, Int.natAbs_mul, Int.natAbs_pow,
      padicValNat.mul (by norm_num) (pow_ne_zero 3 hAn), padicValNat.pow, hv]
    push_cast
    ring
  by_cases h2 : p = 2
  · subst h2
    have h64 : padicValNat 2 64 = 6 := by
      rw [show (64 : ℕ) = 2 ^ 6 by norm_num, padicValNat.prime_pow]
    by_cases hv2 : v = 2
    · have h4 : 2 ^ 2 ∣ A.natAbs := (padicValNat_dvd_iff_le hAn).mpr (by omega)
      have h4' : ((2 ^ 2 : ℕ) : ℤ) ∣ A := Int.ofNat_dvd_left.mpr h4
      obtain ⟨B, rfl⟩ := h4'
      have hB : ¬ (2 : ℤ) ∣ B := by
        rintro ⟨C, rfl⟩
        have h8 : 2 ^ 3 ∣ (((2 ^ 2 : ℕ) : ℤ) * (2 * C)).natAbs := by
          rw [Int.natAbs_mul, Int.natAbs_mul]
          exact ⟨C.natAbs, by simp; ring⟩
        have := (padicValNat_dvd_iff_le hAn).mp h8
        omega
      have e : (((2 ^ 2 : ℕ) : ℤ) * B) = 4 * B := by norm_num
      rw [e]
      exact LFunction_x3_add_ax_two B hB k hk
    · exact LFunction_x3_add_ax_bad A hA 2 (by rw [hval, h64]; omega) k hk
  · have hp64 : padicValNat p 64 = 0 := by
      refine padicValNat.eq_zero_of_not_dvd (fun h => h2 ?_)
      have h' : p ∣ 2 ^ 6 := by simpa using h
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h')
    have hpA' : (p : ℤ) ∣ A := by
      rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hpA with h | h
      · exfalso
        apply h2
        have h'' : p ∣ 2 := by exact_mod_cast h
        exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h''
      · exact h
    have hv1 : 1 ≤ v := by
      rw [hv]
      exact one_le_padicValNat_of_dvd hAn (Int.ofNat_dvd_left.mp hpA')
    exact LFunction_x3_add_ax_bad A hA p (by rw [hval, hp64]; omega) k hk

end CMHecke

namespace OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1

/-- Existence of the finite part of the Gaussian Hecke character of `y^2 = x^3 + A x`
(Ireland-Rosen, ch. 18): for `A` free of fourth powers there is a character modulo some
`m` with `4 ∣ m`, whose primes are exactly those of `2A`, with `χ(u) u = 1` on units,
`χ(k) = (-1/k)` on rational integers, and `χ(π) = conj((-A/π)₄)` on primary primes `π`
of norm `p ≡ 1 mod 4`. Here `π = a + b i` is primary when `b` is even and `a + b ≡ 1 mod 4`,
and the quartic residue symbol `s = (-A/π)₄` is the unit with `π ∣ (-A)^((p-1)/4) - s`.
This is the content of rational quartic reciprocity. -/
def H1 : Prop := ∀ (A : ℤ), A ≠ 0 → (∀ p : ℕ, p.Prime → ¬ (p : ℤ) ^ 4 ∣ A) →
    ∃ m : ℕ, 0 < m ∧ 4 ∣ m ∧ (∀ p : ℕ, p.Prime → (p ∣ m ↔ (p : ℤ) ∣ 2 * A)) ∧
      ∃ χ : MulChar (GaussianInt ⧸ Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) ℂ,
        let q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt))
        (∀ u : GaussianIntˣ, χ (q u.val) * GaussianInt.toComplex u.val = 1) ∧
        (∀ k : ℤ, IsUnit (q (k : GaussianInt)) →
          χ (q (k : GaussianInt)) = if k % 4 = 1 then 1 else -1) ∧
        ∀ (p : ℕ), p.Prime → p % 4 = 1 → ¬ p ∣ m →
          ∀ π s : GaussianInt, π.norm = p → π.im % 2 = 0 → (π.re + π.im) % 4 = 1 →
            s.norm = 1 → π ∣ ((-A : ℤ) : GaussianInt) ^ ((p - 1) / 4) - s →
              χ (q π) = GaussianInt.toComplex (star s)

/-- Jacobsthal's evaluation of the point count of `y^2 = x^3 + A x` over `𝔽_p`,
`p ≡ 1 mod 4`, via quartic characters (Ireland-Rosen, ch. 18, Theorem 5): with `π` a primary
prime of norm `p` and `s = (-A/π)₄`, the number of affine solutions is
`p - (conj(s) π + s conj(π))`. -/
def H2 : Prop := ∀ (A : ℤ) (p : ℕ), p.Prime → p % 4 = 1 → ¬ (p : ℤ) ∣ A →
    ∀ π s : GaussianInt, π.norm = p → π.im % 2 = 0 → (π.re + π.im) % 4 = 1 →
      s.norm = 1 → π ∣ ((-A : ℤ) : GaussianInt) ^ ((p - 1) / 4) - s →
        (Nat.card {xy : ZMod p × ZMod p // xy.2 ^ 2 = xy.1 ^ 3 + (A : ZMod p) * xy.1} : ℤ) =
          (p : ℤ) - (star s * π + s * star π).re

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1.H1 := by
  intro h1 h2
  unfold H1 at h1
  unfold H2 at h2
  unfold OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1.H1
  intro A hA
  dsimp only
  dsimp only at h1
  obtain ⟨d, A₀, hd, hA₀, rfl, hfree⟩ := CMHecke.exists_fourthPowerFree A hA
  obtain ⟨m, hm, h4, hmp, χ, hunit, hint, hval⟩ := h1 A₀ hA₀ hfree
  refine ⟨m, hm, h4, χ, hunit, hint, CMHecke.b_one χ hunit,
    fun a c hac => CMHecke.b_mul χ hunit a c hac, ?_⟩
  intro p hp k hk
  rw [CMHecke.LFunction_x3_add_ax_rescale A₀ d hA₀ hd]
  set q := Ideal.Quotient.mk (Ideal.span ({(m : GaussianInt)} : Set GaussianInt)) with hq
  by_cases hpm : p ∣ m
  · rw [CMHecke.b_bad hp hpm χ k hk,
      CMHecke.LFunction_bad_prime A₀ hA₀ hfree hp ((hmp p hp).mp hpm) k hk]
    simp
  have hp2 : p ≠ 2 := by
    rintro rfl
    exact hpm (dvd_trans (by norm_num) h4)
  have hpA : ¬ (p : ℤ) ∣ A₀ := fun h => hpm ((hmp p hp).mpr (dvd_mul_of_dvd_right h 2))
  have hA2 : ¬ (p : ℤ) ∣ 2 * A₀ := fun h => hpm ((hmp p hp).mpr h)
  have hpu := CMHecke.isUnit_quot_of_not_dvd (m := m) hp hpm
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h13 : p % 4 = 1 ∨ p % 4 = 3 := by omega
  rcases h13 with hp1 | hp3
  · -- split primes
    obtain ⟨π, hπ, hπ1, hπ2⟩ := CMHecke.exists_primary hp hp1
    obtain ⟨s, hs, hsπ⟩ := CMHecke.exists_quartic_symbol A₀ hp hp1 hpA hπ
    have hχπ := hval p hp hp1 hpm π s hπ hπ1 hπ2 hs hsπ
    obtain ⟨hσ1, hσ2⟩ := CMHecke.star_primary hπ1 hπ2
    have hχσ := hval p hp hp1 hpm (star π) (star s) (by rw [Zsqrtd.norm_conj, hπ]) hσ1 hσ2
      (by rw [Zsqrtd.norm_conj, hs]) (CMHecke.star_symbol hsπ)
    rw [star_star] at hχσ
    have hcount := h2 A₀ p hp hp1 hpA π s hπ hπ1 hπ2 hs hsπ
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at hcount
    rw [CMHecke.b_split χ hunit hp hp2 hπ k]
    have hL := CMHecke.LFunction_prime_pow (⟨0, 0, 0, (A₀ : ℚ), 0⟩ : WeierstrassCurve ℚ)
      ⟨p, hp⟩ k
    simp only at hL
    rw [hL]
    have hpoly := CMHecke.localPolynomial_x3_add_ax_good A₀ p hA2
    simp only at hpoly
    set w : GaussianInt := star s * π + s * star π with hw
    have hwim : w.im = 0 := by
      have : star s * π = star (s * star π) := by rw [star_mul, star_star, mul_comm]
      rw [hw, this]
      simp
      ring
    have hwC : GaussianInt.toComplex w = (w.re : ℂ) := by
      rw [GaussianInt.toComplex_def, hwim]; simp
    have hsum : χ (q π) * GaussianInt.toComplex π + χ (q (star π)) * GaussianInt.toComplex (star π)
        = (((p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + (A₀ : ZMod p) * xy.1).card : ℤ) : ℤ) : ℂ) := by
      rw [hχπ, hχσ, ← map_mul, ← map_mul, ← map_add, ← hw, hwC]
      have : w.re = (p : ℤ) - ((Finset.univ.filter fun xy : ZMod p × ZMod p =>
            xy.2 ^ 2 = xy.1 ^ 3 + (A₀ : ZMod p) * xy.1).card : ℤ) := by
        rw [hcount]; ring
      rw [this]
    have hprod : χ (q π) * GaussianInt.toComplex π *
        (χ (q (star π)) * GaussianInt.toComplex (star π)) = (((p : ℕ) : ℤ) : ℂ) := by
      rw [hχπ, hχσ, ← map_mul, ← map_mul, ← map_mul]
      have h1 : star s * π * (s * star π) = (s * star s) * (π * star π) := by ring
      rw [h1, ← Zsqrtd.norm_eq_mul_conj, ← Zsqrtd.norm_eq_mul_conj, hs, hπ]
      simp
    rw [CMHecke.localPowerSeries_coeff_of_quadratic _ _ _ _ hpoly hsum hprod k]
  · -- inert primes
    rw [CMHecke.b_inert p hp3 χ hunit k, CMHecke.LFunction_x3_add_ax_inert A₀ p hp3 hpA k]
    have hχp : χ (q (p : GaussianInt)) = -1 := by
      have h := hint (p : ℤ) hpu
      have hc : ((p : ℤ) : GaussianInt) = (p : GaussianInt) := Int.cast_natCast p
      rw [hc] at h
      rw [h, if_neg]
      omega
    rw [hχp]
    split_ifs <;> ring


end OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H3_R1_H2_R2_H2_R4_H2_R1_H1_R1
