import OMAStatements.S_mo_350213
import Mathlib

namespace OMA.P_mo_350213

open OMA.S_mo_350213 Matrix

private abbrev BIdx (m : ℕ) := Unit ⊕ (Fin m × Bool)

private noncomputable def dftMat (m : ℕ) : BIdx m → ZMod (2 * m + 1) → ℝ
  | Sum.inl (), _ => (Real.sqrt (2 * m + 1 : ℕ))⁻¹
  | Sum.inr (k, false), l =>
      Real.sqrt (2 / (2 * m + 1 : ℕ)) *
        Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
  | Sum.inr (k, true), l =>
      Real.sqrt (2 / (2 * m + 1 : ℕ)) *
        Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))

private noncomputable def modeAngle (m : ℕ) : BIdx m → ℝ
  | Sum.inl () => 0
  | Sum.inr (k, _) => 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)

private noncomputable def modeEig (m : ℕ) (a : ℝ) (i : BIdx m) : ℝ :=
  (Real.tan a)⁻¹ - (Real.sin a)⁻¹ * Real.cos (modeAngle m i)

private lemma sum_cexp_zmod (N : ℕ) [NeZero N] (d : ℤ) :
    (∑ l : ZMod N, Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ))) =
      if (N : ℤ) ∣ d then (N : ℂ) else 0 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ))
  have hsum : (∑ l : ZMod N,
      Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ))) =
      ∑ l ∈ Finset.range N, z ^ l := by
    have heq : ∀ l : ZMod N,
        Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ)) = z ^ l.val := by
      intro l
      rw [← Complex.exp_nat_mul]
      congr 1
      ring
    simp_rw [heq]
    refine Finset.sum_bij (fun l _ => l.val) (fun l _ => Finset.mem_range.mpr (ZMod.val_lt l))
      (fun a _ b _ h => (ZMod.val_injective N) h)
      (fun k hk => ⟨(k : ZMod N), Finset.mem_univ _, ZMod.val_natCast_of_lt (Finset.mem_range.mp hk)⟩)
      (fun _ _ => rfl)
  rw [hsum]
  by_cases hd : (N : ℤ) ∣ d
  · simp only [hd, ↓reduceIte]
    obtain ⟨q, rfl⟩ := hd
    have hz1 : z = 1 := by
      simp only [z]
      have harg : 2 * Real.pi * Complex.I * ((N : ℤ) * q : ℤ) / (N : ℂ) =
          (q : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I q
    simp [hz1]
  · simp only [hd, ↓reduceIte]
    have hz_ne : z ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨q, hq⟩ := h1
      have hpiI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hmul : (d : ℂ) = (q : ℂ) * (N : ℂ) := by
        have h1' : (2 * Real.pi * Complex.I : ℂ) * (d : ℂ) =
            (2 * Real.pi * Complex.I : ℂ) * ((q : ℂ) * (N : ℂ)) := by
          have := congrArg (· * (N : ℂ)) hq
          simp only [div_mul_cancel₀ _ hN_ne] at this
          linear_combination this
        exact mul_left_cancel₀ hpiI h1'
      have hd_eq : d = (N : ℤ) * q := by
        have hcast : ((d : ℤ) : ℂ) = (((N : ℤ) * q : ℤ) : ℂ) := by
          push_cast
          linear_combination hmul
        exact Int.cast_injective hcast
      exact hd ⟨q, hd_eq⟩
    rw [geom_sum_eq hz_ne]
    have hzN : z ^ N = 1 := by
      rw [← Complex.exp_nat_mul]
      have harg : (N : ℂ) * (2 * Real.pi * Complex.I * (d : ℂ) / (N : ℂ)) =
          (d : ℂ) * (2 * Real.pi * Complex.I) := by
        field_simp [hN_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I d
    simp [hzN]

private lemma sum_cos_zmod (N : ℕ) [NeZero N] (d : ℤ) :
    (∑ l : ZMod N, Real.cos (2 * Real.pi * (d : ℝ) * (l.val : ℝ) / (N : ℝ))) =
      if (N : ℤ) ∣ d then (N : ℝ) else 0 := by
  have h := congrArg Complex.re (sum_cexp_zmod N d)
  rw [Complex.re_sum] at h
  have hre : ∀ l : ZMod N,
      (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ))).re =
        Real.cos (2 * Real.pi * (d : ℝ) * (l.val : ℝ) / (N : ℝ)) := by
    intro l
    have harg : (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ)) =
        ((2 * Real.pi * (d : ℝ) * (l.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_re]
  simp_rw [hre] at h
  rw [h]
  split_ifs <;> simp

private lemma sum_sin_zmod (N : ℕ) [NeZero N] (d : ℤ) :
    (∑ l : ZMod N, Real.sin (2 * Real.pi * (d : ℝ) * (l.val : ℝ) / (N : ℝ))) = 0 := by
  have h := congrArg Complex.im (sum_cexp_zmod N d)
  rw [Complex.im_sum] at h
  have him : ∀ l : ZMod N,
      (Complex.exp (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ))).im =
        Real.sin (2 * Real.pi * (d : ℝ) * (l.val : ℝ) / (N : ℝ)) := by
    intro l
    have harg : (2 * Real.pi * Complex.I * (d : ℂ) * (l.val : ℂ) / (N : ℂ)) =
        ((2 * Real.pi * (d : ℝ) * (l.val : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.exp_ofReal_mul_I_im]
  simp_rw [him] at h
  rw [h]
  split_ifs <;> simp

private lemma not_dvd_sum_pos (m : ℕ) (a b : Fin m) :
    ¬ ((2 * m + 1 : ℕ) : ℤ) ∣ (((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ)) := by
  rintro ⟨q, hq⟩
  have ha : (a.val : ℤ) < m := by exact_mod_cast a.isLt
  have hb : (b.val : ℤ) < m := by exact_mod_cast b.isLt
  have ha0 : (0 : ℤ) ≤ a.val := by positivity
  have hb0 : (0 : ℤ) ≤ b.val := by positivity
  push_cast at hq
  rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith

private lemma dvd_sub_iff_eq (m : ℕ) (a b : Fin m) :
    ((2 * m + 1 : ℕ) : ℤ) ∣ (((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ)) ↔ a = b := by
  constructor
  · rintro ⟨q, hq⟩
    have ha : (a.val : ℤ) < m := by exact_mod_cast a.isLt
    have hb : (b.val : ℤ) < m := by exact_mod_cast b.isLt
    have ha0 : (0 : ℤ) ≤ a.val := by positivity
    have hb0 : (0 : ℤ) ≤ b.val := by positivity
    push_cast at hq
    have hq0 : q = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos <;> nlinarith
    subst hq0
    exact Fin.ext (by omega)
  · rintro rfl
    simp

private lemma not_dvd_single (m : ℕ) (a : Fin m) :
    ¬ ((2 * m + 1 : ℕ) : ℤ) ∣ ((a.val + 1 : ℕ) : ℤ) := by
  rintro ⟨q, hq⟩
  have ha : (a.val : ℤ) < m := by exact_mod_cast a.isLt
  have ha0 : (0 : ℤ) ≤ a.val := by positivity
  push_cast at hq
  rcases le_or_gt q 0 with hq0 | hq1 <;> nlinarith

private lemma dftMat_orthonormal (m : ℕ) (i j : BIdx m) :
    ∑ l : ZMod (2 * m + 1), dftMat m i l * dftMat m j l = if i = j then 1 else 0 := by
  have hN_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hN_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hN_pos
  have hsqN : Real.sqrt ((2 * m + 1 : ℕ) : ℝ) * Real.sqrt ((2 * m + 1 : ℕ) : ℝ) = (2 * m + 1 : ℕ) :=
    Real.mul_self_sqrt (le_of_lt hN_pos)
  have hsq2N : Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) * Real.sqrt (2 / ((2 * m + 1 : ℕ) : ℝ)) =
      2 / ((2 * m + 1 : ℕ) : ℝ) :=
    Real.mul_self_sqrt (by positivity)
  rcases i with ⟨⟩ | ⟨a, ba⟩ <;> rcases j with ⟨⟩ | ⟨b, bb⟩
  · simp only [dftMat, ↓reduceIte, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul]
    rw [← mul_inv, hsqN]
    field_simp [hN_ne]
  · cases bb
    · simp only [dftMat, reduceCtorEq, ↓reduceIte, ← mul_assoc, ← Finset.mul_sum]
      have h0 := sum_cos_zmod (2 * m + 1) ((b.val + 1 : ℕ) : ℤ)
      simp only [not_dvd_single m b, ↓reduceIte, Int.cast_natCast] at h0
      rw [h0, mul_zero]
    · simp only [dftMat, reduceCtorEq, ↓reduceIte, ← mul_assoc, ← Finset.mul_sum]
      have h0 := sum_sin_zmod (2 * m + 1) ((b.val + 1 : ℕ) : ℤ)
      simp only [Int.cast_natCast] at h0
      rw [h0, mul_zero]
  · cases ba
    · simp only [dftMat, reduceCtorEq, ↓reduceIte]
      have hrew : ∀ l : ZMod (2 * m + 1),
          Real.sqrt (2 / (2 * m + 1 : ℕ)) *
            Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
            (Real.sqrt (2 * m + 1 : ℕ))⁻¹ =
          (Real.sqrt (2 / (2 * m + 1 : ℕ)) * (Real.sqrt (2 * m + 1 : ℕ))⁻¹) *
            Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) := by
        intro l; ring
      simp_rw [hrew, ← Finset.mul_sum]
      have h0 := sum_cos_zmod (2 * m + 1) ((a.val + 1 : ℕ) : ℤ)
      simp only [not_dvd_single m a, ↓reduceIte, Int.cast_natCast] at h0
      rw [h0, mul_zero]
    · simp only [dftMat, reduceCtorEq, ↓reduceIte]
      have hrew : ∀ l : ZMod (2 * m + 1),
          Real.sqrt (2 / (2 * m + 1 : ℕ)) *
            Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
            (Real.sqrt (2 * m + 1 : ℕ))⁻¹ =
          (Real.sqrt (2 / (2 * m + 1 : ℕ)) * (Real.sqrt (2 * m + 1 : ℕ))⁻¹) *
            Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) := by
        intro l; ring
      simp_rw [hrew, ← Finset.mul_sum]
      have h0 := sum_sin_zmod (2 * m + 1) ((a.val + 1 : ℕ) : ℤ)
      simp only [Int.cast_natCast] at h0
      rw [h0, mul_zero]
  · cases ba <;> cases bb
    · simp only [dftMat]
      have hrew : ∀ l : ZMod (2 * m + 1),
          Real.sqrt (2 / (2 * m + 1 : ℕ)) *
            Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
            (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) =
          (1 / (2 * m + 1 : ℕ)) *
            (Real.cos (2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) +
             Real.cos (2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
        intro l
        have hprod := Real.two_mul_cos_mul_cos
          (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
          (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
        have ha1 : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) -
            2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        have ha2 : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
            2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        rw [ha1, ha2] at hprod
        calc Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
              (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
                Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)))
            = (Real.sqrt (2 / (2 * m + 1 : ℕ)) * Real.sqrt (2 / (2 * m + 1 : ℕ))) *
              (Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by ring
          _ = (1 / (2 * m + 1 : ℕ)) *
              (2 * Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
              rw [hsq2N]; ring
          _ = _ := by rw [hprod]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, sum_cos_zmod]
      simp only [dvd_sub_iff_eq, not_dvd_sum_pos, ↓reduceIte, add_zero]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, one_div]; field_simp
      · simp [hab]
    · simp only [dftMat]
      have hrew : ∀ l : ZMod (2 * m + 1),
          Real.sqrt (2 / (2 * m + 1 : ℕ)) *
            Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
            (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) =
          (1 / (2 * m + 1 : ℕ)) *
            (Real.sin (2 * Real.pi * ((((b.val + 1 : ℕ) : ℤ) + ((a.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) +
             Real.sin (2 * Real.pi * ((((b.val + 1 : ℕ) : ℤ) - ((a.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
        intro l
        have hprod := Real.two_mul_sin_mul_cos
          (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
          (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
        have ha1 : 2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
            2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((b.val + 1 : ℕ) : ℤ) + ((a.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        have ha2 : 2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) -
            2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((b.val + 1 : ℕ) : ℤ) - ((a.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        rw [ha1, ha2] at hprod
        calc Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
              (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
                Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)))
            = (Real.sqrt (2 / (2 * m + 1 : ℕ)) * Real.sqrt (2 / (2 * m + 1 : ℕ))) *
              (Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by ring
          _ = (1 / (2 * m + 1 : ℕ)) *
              (2 * Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
              rw [hsq2N]; ring
          _ = _ := by rw [hprod]; ring
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, sum_sin_zmod]
      simp
    · simp only [dftMat]
      have hrew : ∀ l : ZMod (2 * m + 1),
          Real.sqrt (2 / (2 * m + 1 : ℕ)) *
            Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
            (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) =
          (1 / (2 * m + 1 : ℕ)) *
            (Real.sin (2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) +
             Real.sin (2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
        intro l
        have hprod := Real.two_mul_sin_mul_cos
          (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
          (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
        have ha1 : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
            2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        have ha2 : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) -
            2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        rw [ha1, ha2] at hprod
        calc Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
              (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
                Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)))
            = (Real.sqrt (2 / (2 * m + 1 : ℕ)) * Real.sqrt (2 / (2 * m + 1 : ℕ))) *
              (Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by ring
          _ = (1 / (2 * m + 1 : ℕ)) *
              (2 * Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.cos (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
              rw [hsq2N]; ring
          _ = _ := by rw [hprod]; ring
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_add_distrib, sum_sin_zmod]
      simp
    · simp only [dftMat]
      have hrew : ∀ l : ZMod (2 * m + 1),
          Real.sqrt (2 / (2 * m + 1 : ℕ)) *
            Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
            (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) =
          (1 / (2 * m + 1 : ℕ)) *
            (Real.cos (2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) -
             Real.cos (2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
        intro l
        have hprod := Real.two_mul_sin_mul_sin
          (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
          (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))
        have ha1 : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) -
            2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) - ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        have ha2 : 2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
            2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) =
            2 * Real.pi * ((((a.val + 1 : ℕ) : ℤ) + ((b.val + 1 : ℕ) : ℤ) : ℤ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) := by
          push_cast; ring
        rw [ha1, ha2] at hprod
        calc Real.sqrt (2 / (2 * m + 1 : ℕ)) *
              Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
              (Real.sqrt (2 / (2 * m + 1 : ℕ)) *
                Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)))
            = (Real.sqrt (2 / (2 * m + 1 : ℕ)) * Real.sqrt (2 / (2 * m + 1 : ℕ))) *
              (Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by ring
          _ = (1 / (2 * m + 1 : ℕ)) *
              (2 * Real.sin (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ)) *
               Real.sin (2 * Real.pi * ((b.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ))) := by
              rw [hsq2N]; ring
          _ = _ := by rw [hprod]
      simp_rw [hrew, ← Finset.mul_sum, Finset.sum_sub_distrib, sum_cos_zmod]
      simp only [dvd_sub_iff_eq, not_dvd_sum_pos, ↓reduceIte, sub_zero]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, one_div]; field_simp
      · simp [hab]

private lemma dftMat_cols_orthonormal (m : ℕ) (l₁ l₂ : ZMod (2 * m + 1)) :
    ∑ i : BIdx m, dftMat m i l₁ * dftMat m i l₂ = if l₁ = l₂ then 1 else 0 := by
  have hcard : Fintype.card (BIdx m) = Fintype.card (ZMod (2 * m + 1)) := by
    simp [BIdx, ZMod.card]; omega
  let e : BIdx m ≃ ZMod (2 * m + 1) := Fintype.equivOfCardEq hcard
  let M : Matrix (ZMod (2 * m + 1)) (ZMod (2 * m + 1)) ℝ :=
    Matrix.of (fun r c => dftMat m (e.symm r) c)
  have hMMT : M * Mᵀ = 1 := by
    ext r₁ r₂
    simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
    rw [dftMat_orthonormal]
    simp [e.symm.injective.eq_iff]
  have hMTM : Mᵀ * M = 1 := mul_eq_one_comm.mp hMMT
  have h := congrFun (congrFun hMTM l₁) l₂
  simp only [M, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply] at h
  rw [← h]
  refine Fintype.sum_equiv e _ _ (fun i => by simp)

private noncomputable def dftHat (m n : ℕ) (q : ZMod (2 * m + 1) → Fin n → ℝ)
    (i : BIdx m) (r : Fin n) : ℝ :=
  ∑ l : ZMod (2 * m + 1), dftMat m i l * q l r

private noncomputable def dftInv (m n : ℕ) (y : BIdx m → Fin n → ℝ)
    (l : ZMod (2 * m + 1)) (r : Fin n) : ℝ :=
  ∑ i : BIdx m, dftMat m i l * y i r

private lemma dftHat_dftInv (m n : ℕ) (y : BIdx m → Fin n → ℝ) :
    dftHat m n (dftInv m n y) = y := by
  ext i r
  simp only [dftHat, dftInv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ j : BIdx m,
      ∑ l : ZMod (2 * m + 1), dftMat m i l * (dftMat m j l * y j r) =
        (∑ l : ZMod (2 * m + 1), dftMat m i l * dftMat m j l) * y j r := by
    intro j; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [h, dftMat_orthonormal]
  simp

private lemma dftInv_dftHat (m n : ℕ) (q : ZMod (2 * m + 1) → Fin n → ℝ) :
    dftInv m n (dftHat m n q) = q := by
  ext l r
  simp only [dftHat, dftInv, Finset.mul_sum]
  rw [Finset.sum_comm]
  have h : ∀ l' : ZMod (2 * m + 1),
      ∑ i : BIdx m, dftMat m i l * (dftMat m i l' * q l' r) =
        (∑ i : BIdx m, dftMat m i l * dftMat m i l') * q l' r := by
    intro l'; rw [Finset.sum_mul]; refine Finset.sum_congr rfl (fun _ _ => by ring)
  simp_rw [h, dftMat_cols_orthonormal]
  simp

private lemma zmod_add_one_val_real (m : ℕ) (l : ZMod (2 * m + 1)) :
    ((l + 1 : ZMod (2 * m + 1)).val : ℝ) =
      (l.val : ℝ) + 1 - if l.val + 1 < 2 * m + 1 then 0 else ((2 * m + 1 : ℕ) : ℝ) := by
  have hlt := ZMod.val_lt l
  by_cases hm : m = 0
  · subst hm
    have hl0 : l.val = 0 := by omega
    have h1 : (l + 1 : ZMod 1).val = 0 := by have := ZMod.val_lt (l + 1); omega
    simp [hl0, h1]
  · have h1mod : (1 : ZMod (2 * m + 1)).val = 1 := by
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_eq_of_lt (by omega)
    by_cases h : l.val + 1 < 2 * m + 1
    · simp only [h, ↓reduceIte, sub_zero]
      have h1 : (l + 1 : ZMod (2 * m + 1)).val = l.val + 1 := by
        rw [ZMod.val_add, h1mod, Nat.mod_eq_of_lt h]
      rw [h1]; push_cast; ring
    · simp only [h, ↓reduceIte]
      have hl : l.val + 1 = 2 * m + 1 := by omega
      have h1 : (l + 1 : ZMod (2 * m + 1)).val = 0 := by
        rw [ZMod.val_add, h1mod, hl, Nat.mod_self]
      rw [h1, Nat.cast_zero]
      have hlR : (l.val : ℝ) + 1 = ((2 * m + 1 : ℕ) : ℝ) := by exact_mod_cast hl
      linarith

private lemma dftMat_shift_cos (m : ℕ) (k : Fin m) (l : ZMod (2 * m + 1)) :
    dftMat m (Sum.inr (k, false)) (l + 1) =
      Real.cos (modeAngle m (Sum.inr (k, false))) * dftMat m (Sum.inr (k, false)) l -
      Real.sin (modeAngle m (Sum.inr (k, false))) * dftMat m (Sum.inr (k, true)) l := by
  have hN_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [dftMat, modeAngle]
  have hcos_eq : Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ((l + 1 : ZMod (2 * m + 1)).val : ℝ) / (2 * m + 1 : ℕ)) =
      Real.cos (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
        2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) := by
    rw [zmod_add_one_val_real]
    by_cases h : l.val + 1 < 2 * m + 1
    · simp only [h, ↓reduceIte, sub_zero]; congr 1; ring
    · simp only [h, ↓reduceIte]
      have harg : 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ((l.val : ℝ) + 1 - (2 * m + 1 : ℕ)) / (2 * m + 1 : ℕ) =
          (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
            2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) -
          ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        field_simp [hN_ne]
      rw [harg, Real.cos_sub_nat_mul_two_pi]
  rw [hcos_eq, Real.cos_add]
  ring

private lemma dftMat_shift_sin (m : ℕ) (k : Fin m) (l : ZMod (2 * m + 1)) :
    dftMat m (Sum.inr (k, true)) (l + 1) =
      Real.sin (modeAngle m (Sum.inr (k, true))) * dftMat m (Sum.inr (k, false)) l +
      Real.cos (modeAngle m (Sum.inr (k, true))) * dftMat m (Sum.inr (k, true)) l := by
  have hN_ne : ((2 * m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  simp only [dftMat, modeAngle]
  have hsin_eq : Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ((l + 1 : ZMod (2 * m + 1)).val : ℝ) / (2 * m + 1 : ℕ)) =
      Real.sin (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
        2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) := by
    rw [zmod_add_one_val_real]
    by_cases h : l.val + 1 < 2 * m + 1
    · simp only [h, ↓reduceIte, sub_zero]; congr 1; ring
    · simp only [h, ↓reduceIte]
      have harg : 2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * ((l.val : ℝ) + 1 - (2 * m + 1 : ℕ)) / (2 * m + 1 : ℕ) =
          (2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) * (l.val : ℝ) / (2 * m + 1 : ℕ) +
            2 * Real.pi * ((k.val + 1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) -
          ((k.val + 1 : ℕ) : ℝ) * (2 * Real.pi) := by
        field_simp [hN_ne]
      rw [harg, Real.sin_sub_nat_mul_two_pi]
  rw [hsin_eq, Real.sin_add]
  ring

private lemma sum_sq_eq_dft (m n : ℕ) (q : ZMod (2 * m + 1) → Fin n → ℝ) (r : Fin n) :
    (∑ l : ZMod (2 * m + 1), (q l r) ^ 2) = ∑ i : BIdx m, (dftHat m n q i r) ^ 2 := by
  have hq : ∀ l, q l r = ∑ i : BIdx m, dftMat m i l * dftHat m n q i r :=
    fun l => (congrFun (congrFun (dftInv_dftHat m n q) l) r).symm
  calc ∑ l : ZMod (2 * m + 1), (q l r) ^ 2
      = ∑ l : ZMod (2 * m + 1), q l r * (∑ i : BIdx m, dftMat m i l * dftHat m n q i r) := by
        refine Finset.sum_congr rfl (fun l _ => by rw [sq, ← hq l])
    _ = ∑ l : ZMod (2 * m + 1), ∑ i : BIdx m, (dftMat m i l * q l r) * dftHat m n q i r := by
        refine Finset.sum_congr rfl (fun l _ => by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun i _ => by ring))
    _ = ∑ i : BIdx m, (∑ l : ZMod (2 * m + 1), dftMat m i l * q l r) * dftHat m n q i r := by
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun i _ => by rw [Finset.sum_mul])
    _ = ∑ i : BIdx m, (dftHat m n q i r) ^ 2 := by
        refine Finset.sum_congr rfl (fun i _ => by rw [sq]; rfl)

private lemma dftHat_shift (m n : ℕ) (q : ZMod (2 * m + 1) → Fin n → ℝ) (r : Fin n) :
    (∑ l : ZMod (2 * m + 1), q l r * q (l + 1) r) =
      ∑ i : BIdx m, Real.cos (modeAngle m i) * (dftHat m n q i r) ^ 2 := by
  set y : BIdx m → ℝ := fun i => dftHat m n q i r
  have hq : ∀ l, q l r = ∑ i : BIdx m, dftMat m i l * y i :=
    fun l => (congrFun (congrFun (dftInv_dftHat m n q) l) r).symm
  have hstep : ∀ i : BIdx m,
      ∑ l : ZMod (2 * m + 1), dftMat m i l * q (l + 1) r =
        match i with
        | Sum.inl () => y (Sum.inl ())
        | Sum.inr (k, false) =>
            Real.cos (modeAngle m (Sum.inr (k, false))) * y (Sum.inr (k, false)) +
            Real.sin (modeAngle m (Sum.inr (k, false))) * y (Sum.inr (k, true))
        | Sum.inr (k, true) =>
            -Real.sin (modeAngle m (Sum.inr (k, true))) * y (Sum.inr (k, false)) +
            Real.cos (modeAngle m (Sum.inr (k, true))) * y (Sum.inr (k, true)) := by
    intro i
    have hshift_eq : ∑ l : ZMod (2 * m + 1), dftMat m i l * q (l + 1) r =
        ∑ j : BIdx m, (∑ l : ZMod (2 * m + 1), dftMat m i l * dftMat m j (l + 1)) * y j := by
      calc ∑ l : ZMod (2 * m + 1), dftMat m i l * q (l + 1) r
          = ∑ l : ZMod (2 * m + 1), dftMat m i l * (∑ j : BIdx m, dftMat m j (l + 1) * y j) := by
            refine Finset.sum_congr rfl (fun l _ => by rw [hq (l + 1)])
        _ = ∑ l : ZMod (2 * m + 1), ∑ j : BIdx m, (dftMat m i l * dftMat m j (l + 1)) * y j := by
            refine Finset.sum_congr rfl (fun l _ => by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => by ring))
        _ = _ := by
            rw [Finset.sum_comm]; refine Finset.sum_congr rfl (fun j _ => by rw [Finset.sum_mul])
    rw [hshift_eq]
    have hinner : ∀ j : BIdx m,
        ∑ l : ZMod (2 * m + 1), dftMat m i l * dftMat m j (l + 1) =
          match j with
          | Sum.inl () => if i = Sum.inl () then 1 else 0
          | Sum.inr (k, false) =>
              Real.cos (modeAngle m (Sum.inr (k, false))) * (if i = Sum.inr (k, false) then 1 else 0) -
              Real.sin (modeAngle m (Sum.inr (k, false))) * (if i = Sum.inr (k, true) then 1 else 0)
          | Sum.inr (k, true) =>
              Real.sin (modeAngle m (Sum.inr (k, true))) * (if i = Sum.inr (k, false) then 1 else 0) +
              Real.cos (modeAngle m (Sum.inr (k, true))) * (if i = Sum.inr (k, true) then 1 else 0) := by
      intro j
      rcases j with ⟨⟩ | ⟨k, b⟩
      · have hconst : ∀ l : ZMod (2 * m + 1), dftMat m (Sum.inl ()) (l + 1) = dftMat m (Sum.inl ()) l :=
          fun _ => rfl
        simp_rw [hconst, dftMat_orthonormal]
      · cases b
        · simp_rw [dftMat_shift_cos, mul_sub, Finset.sum_sub_distrib]
          have h1 : ∀ l, dftMat m i l * (Real.cos (modeAngle m (Sum.inr (k, false))) *
              dftMat m (Sum.inr (k, false)) l) =
              Real.cos (modeAngle m (Sum.inr (k, false))) *
              (dftMat m i l * dftMat m (Sum.inr (k, false)) l) := fun _ => by ring
          have h2 : ∀ l, dftMat m i l * (Real.sin (modeAngle m (Sum.inr (k, false))) *
              dftMat m (Sum.inr (k, true)) l) =
              Real.sin (modeAngle m (Sum.inr (k, false))) *
              (dftMat m i l * dftMat m (Sum.inr (k, true)) l) := fun _ => by ring
          simp_rw [h1, h2, ← Finset.mul_sum, dftMat_orthonormal]
        · simp_rw [dftMat_shift_sin, mul_add, Finset.sum_add_distrib]
          have h1 : ∀ l, dftMat m i l * (Real.sin (modeAngle m (Sum.inr (k, true))) *
              dftMat m (Sum.inr (k, false)) l) =
              Real.sin (modeAngle m (Sum.inr (k, true))) *
              (dftMat m i l * dftMat m (Sum.inr (k, false)) l) := fun _ => by ring
          have h2 : ∀ l, dftMat m i l * (Real.cos (modeAngle m (Sum.inr (k, true))) *
              dftMat m (Sum.inr (k, true)) l) =
              Real.cos (modeAngle m (Sum.inr (k, true))) *
              (dftMat m i l * dftMat m (Sum.inr (k, true)) l) := fun _ => by ring
          simp_rw [h1, h2, ← Finset.mul_sum, dftMat_orthonormal]
    simp_rw [hinner]
    rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    simp only [Fintype.sum_bool]
    rcases i with ⟨⟩ | ⟨k0, b0⟩
    · simp
    · cases b0
      · simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Sum.inr.injEq, Prod.mk.injEq,
          Bool.false_eq_true, and_false, and_true, mul_zero, sub_zero, add_zero, mul_ite, mul_one,
          ite_mul]
        rw [Finset.sum_add_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, modeAngle]
        ring
      · simp only [reduceCtorEq, ↓reduceIte, zero_mul, zero_add, Sum.inr.injEq, Prod.mk.injEq,
          Bool.true_eq_false, and_false, and_true, mul_zero, zero_sub, zero_add, mul_ite, mul_one,
          ite_mul, neg_mul]
        rw [Finset.sum_add_distrib, Finset.sum_neg_distrib]
        simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, modeAngle]
        ring
  calc ∑ l : ZMod (2 * m + 1), q l r * q (l + 1) r
      = ∑ l : ZMod (2 * m + 1), (∑ i : BIdx m, dftMat m i l * y i) * q (l + 1) r := by
        refine Finset.sum_congr rfl (fun l _ => by rw [hq l])
    _ = ∑ i : BIdx m, y i * (∑ l : ZMod (2 * m + 1), dftMat m i l * q (l + 1) r) := by
        simp_rw [Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun l _ => by ring))
    _ = ∑ i : BIdx m, Real.cos (modeAngle m i) * (y i) ^ 2 := by
        simp_rw [hstep]
        simp only [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type,
          Fintype.sum_bool, modeAngle, Real.cos_zero, one_mul]
        congr 1
        · ring
        · refine Finset.sum_congr rfl (fun k _ => by ring)

private lemma omega_eq_dft (m n : ℕ) (a : ℝ) (q : ZMod (2 * m + 1) → Fin n → ℝ) :
    Omega m n a q = ∑ i : BIdx m, modeEig m a i * (∑ r : Fin n, (dftHat m n q i r) ^ 2) := by
  unfold Omega
  simp_rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l r => (q l r) ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun l r => q l r * q (l + 1) r)]
  simp_rw [sum_sq_eq_dft, dftHat_shift]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun r i => (dftHat m n q i r) ^ 2)]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
    (f := fun r i => Real.cos (modeAngle m i) * (dftHat m n q i r) ^ 2)]
  simp_rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp only [modeEig, sub_mul, Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl (fun r _ => by ring)

private lemma diag_iff_dftHat_zero (m n : ℕ) (q : ZMod (2 * m + 1) → Fin n → ℝ) :
    (∀ l₁ l₂ : ZMod (2 * m + 1), q l₁ = q l₂) ↔
      (∀ (k : Fin m) (b : Bool) (r : Fin n), dftHat m n q (Sum.inr (k, b)) r = 0) := by
  constructor
  · intro hdiag k b r
    have hconst : ∀ l : ZMod (2 * m + 1), q l r = q 0 r := fun l => congrFun (hdiag l 0) r
    simp only [dftHat, hconst, ← Finset.sum_mul]
    have h0 : ∑ l : ZMod (2 * m + 1), dftMat m (Sum.inr (k, b)) l = 0 := by
      have horth := dftMat_orthonormal m (Sum.inr (k, b)) (Sum.inl ())
      simp only [reduceCtorEq, ↓reduceIte, dftMat, ← Finset.sum_mul] at horth
      have hne : (Real.sqrt ((2 * m + 1 : ℕ) : ℝ))⁻¹ ≠ 0 := by positivity
      exact (mul_eq_zero.mp horth).resolve_right hne
    rw [h0, zero_mul]
  · intro hzero l₁ l₂
    ext r
    have h1 := (congrFun (congrFun (dftInv_dftHat m n q) l₁) r).symm
    have h2 := (congrFun (congrFun (dftInv_dftHat m n q) l₂) r).symm
    rw [h1, h2]
    simp only [dftInv, Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
    have hz1 : ∑ k : Fin m, ∑ b : Bool, dftMat m (Sum.inr (k, b)) l₁ * dftHat m n q (Sum.inr (k, b)) r = 0 := by
      refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun b _ => by rw [hzero k b r, mul_zero]))
    have hz2 : ∑ k : Fin m, ∑ b : Bool, dftMat m (Sum.inr (k, b)) l₂ * dftHat m n q (Sum.inr (k, b)) r = 0 := by
      refine Finset.sum_eq_zero (fun k _ => Finset.sum_eq_zero (fun b _ => by rw [hzero k b r, mul_zero]))
    rw [hz1, hz2, add_zero, add_zero]
    rfl

private lemma modeEig_neg_eq (m : ℕ) (t : ℝ) (ht0 : 0 < t) (htpi : t < Real.pi) (i : BIdx m) :
    modeEig m (-t) i = (Real.cos (modeAngle m i) - Real.cos t) / Real.sin t := by
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hsin_ne : Real.sin t ≠ 0 := ne_of_gt hsin_pos
  simp only [modeEig, Real.tan_eq_sin_div_cos, Real.sin_neg, Real.cos_neg]
  field_simp [hsin_ne]
  ring

private lemma modeEig_zero_pos (m : ℕ) (t : ℝ) (ht0 : 0 < t) (htpi : t < Real.pi) :
    0 < modeEig m (-t) (Sum.inl ()) := by
  rw [modeEig_neg_eq m t ht0 htpi]
  have hsin_pos : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  have hcos_lt : Real.cos t < 1 := by
    have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
      ⟨le_of_lt ht0, le_of_lt htpi⟩ ht0
    simpa using this
  simp only [modeAngle, Real.cos_zero]
  exact div_pos (by linarith) hsin_pos

private lemma modeEig_antitone (m : ℕ) (a₁ a₂ : ℝ)
    (ha₁ : -Real.pi < a₁) (h12 : a₁ ≤ a₂) (ha₂ : a₂ < 0) (i : BIdx m) :
    modeEig m a₂ i ≤ modeEig m a₁ i := by
  set s := -a₂
  set t := -a₁
  have hs0 : 0 < s := by linarith
  have hst : s ≤ t := by linarith
  have htpi : t < Real.pi := by linarith
  have ht0 : 0 < t := lt_of_lt_of_le hs0 hst
  have hspi : s < Real.pi := lt_of_le_of_lt hst htpi
  rw [show a₂ = -s by ring, show a₁ = -t by ring,
    modeEig_neg_eq m s hs0 hspi, modeEig_neg_eq m t ht0 htpi]
  have hsin_s : 0 < Real.sin s := Real.sin_pos_of_pos_of_lt_pi hs0 hspi
  have hsin_t : 0 < Real.sin t := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
  rw [div_le_div_iff₀ hsin_s hsin_t]
  have hdiff :
      (Real.cos (modeAngle m i) - Real.cos t) * Real.sin s -
      (Real.cos (modeAngle m i) - Real.cos s) * Real.sin t =
      2 * Real.sin ((t - s) / 2) *
        (Real.cos ((t - s) / 2) - Real.cos (modeAngle m i) * Real.cos ((t + s) / 2)) := by
    have h1 := Real.sin_sub t s
    have h2 := Real.sin_sub_sin t s
    have h3 : Real.sin (t - s) = 2 * Real.sin ((t - s) / 2) * Real.cos ((t - s) / 2) := by
      have := Real.sin_two_mul ((t - s) / 2)
      rw [show 2 * ((t - s) / 2) = t - s by ring] at this
      exact this
    linear_combination -h1 - Real.cos (modeAngle m i) * h2 + h3
  have hsin_half : 0 ≤ Real.sin ((t - s) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos_sub_pos : 0 < Real.cos ((t - s) / 2) - Real.cos ((t + s) / 2) := by
    have h := Real.cos_sub_cos ((t - s) / 2) ((t + s) / 2)
    have ha : ((t - s) / 2 + (t + s) / 2) / 2 = t / 2 := by ring
    have hb : ((t - s) / 2 - (t + s) / 2) / 2 = -(s / 2) := by ring
    rw [ha, hb, Real.sin_neg] at h
    have ht_sin : 0 < Real.sin (t / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have hs_sin : 0 < Real.sin (s / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    nlinarith
  have hcos_add_pos : 0 < Real.cos ((t - s) / 2) + Real.cos ((t + s) / 2) := by
    have h := Real.cos_add_cos ((t - s) / 2) ((t + s) / 2)
    have ha : ((t - s) / 2 + (t + s) / 2) / 2 = t / 2 := by ring
    have hb : ((t - s) / 2 - (t + s) / 2) / 2 = -(s / 2) := by ring
    rw [ha, hb, Real.cos_neg] at h
    have ht_cos : 0 < Real.cos (t / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    have hs_cos : 0 < Real.cos (s / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    nlinarith
  have habs_lt : |Real.cos ((t + s) / 2)| < Real.cos ((t - s) / 2) := by
    rw [abs_lt]; constructor <;> linarith
  have hbound : Real.cos (modeAngle m i) * Real.cos ((t + s) / 2) ≤ Real.cos ((t - s) / 2) := by
    calc Real.cos (modeAngle m i) * Real.cos ((t + s) / 2)
        ≤ |Real.cos (modeAngle m i) * Real.cos ((t + s) / 2)| := le_abs_self _
      _ = |Real.cos (modeAngle m i)| * |Real.cos ((t + s) / 2)| := abs_mul _ _
      _ ≤ 1 * |Real.cos ((t + s) / 2)| :=
          mul_le_mul_of_nonneg_right (Real.abs_cos_le_one _) (abs_nonneg _)
      _ = |Real.cos ((t + s) / 2)| := one_mul _
      _ ≤ Real.cos ((t - s) / 2) := le_of_lt habs_lt
  nlinarith

private lemma continuous_coord (m n : ℕ) (l : ZMod (2 * m + 1)) (r : Fin n) :
    Continuous (fun q : ZMod (2 * m + 1) → Fin n → ℝ => q l r) :=
  (continuous_apply r).comp (continuous_apply l)

private lemma isClosed_WPrime (m n : ℕ) (c : ℝ) (hc0 : 0 < c) (hcpi : c < Real.pi) :
    IsClosed (WPrime m n c) := by
  rw [← isSeqClosed_iff_isClosed]
  intro u p hu htend
  have ha_tend : Filter.Tendsto (fun k => (u k).1) Filter.atTop (nhds p.1) :=
    continuous_fst.continuousAt.tendsto.comp htend
  have hge : -c ≤ p.1 := ge_of_tendsto ha_tend (Filter.Eventually.of_forall (fun k => (hu k).1))
  have hle : p.1 ≤ 0 := le_of_tendsto ha_tend (Filter.Eventually.of_forall (fun k => (hu k).2.1))
  refine ⟨hge, hle, ?_, ?_⟩
  · intro hp0
    rw [diag_iff_dftHat_zero]
    have hnonneg : ∀ k : ℕ,
        0 ≤ ∑ i : BIdx m, (Real.cos (modeAngle m i) - Real.cos (-(u k).1)) *
          (∑ r : Fin n, (dftHat m n (u k).2 i r) ^ 2) := by
      intro k
      by_cases hak : (u k).1 = 0
      · have hdiag := (hu k).2.2.1 hak
        rw [diag_iff_dftHat_zero] at hdiag
        rw [Fintype.sum_sum_type, Fintype.sum_unique, Fintype.sum_prod_type]
        simp only [hak, neg_zero, Real.cos_zero, modeAngle, sub_self, zero_mul, zero_add]
        have hz : ∑ a : Fin m, ∑ b : Bool,
            (Real.cos (2 * Real.pi * ((a.val + 1 : ℕ) : ℝ) / (2 * m + 1 : ℕ)) - 1) *
              ∑ r : Fin n, (dftHat m n (u k).2 (Sum.inr (a, b)) r) ^ 2 = 0 := by
          refine Finset.sum_eq_zero (fun a _ => Finset.sum_eq_zero (fun b _ => ?_))
          have : ∑ r : Fin n, (dftHat m n (u k).2 (Sum.inr (a, b)) r) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun r _ => by rw [hdiag a b r]; ring)
          rw [this, mul_zero]
        exact le_of_eq hz.symm
      · have hlt : (u k).1 < 0 := lt_of_le_of_ne (hu k).2.1 hak
        have ht0 : 0 < -(u k).1 := by linarith
        have htpi : -(u k).1 < Real.pi := by linarith [(hu k).1]
        have hsin : 0 < Real.sin (-(u k).1) := Real.sin_pos_of_pos_of_lt_pi ht0 htpi
        have hom := (hu k).2.2.2 hak
        rw [omega_eq_dft] at hom
        have hrew : ∀ i : BIdx m,
            Real.sin (-(u k).1) * (modeEig m (u k).1 i *
              ∑ r : Fin n, (dftHat m n (u k).2 i r) ^ 2) =
            (Real.cos (modeAngle m i) - Real.cos (-(u k).1)) *
              ∑ r : Fin n, (dftHat m n (u k).2 i r) ^ 2 := by
          intro i
          have he := modeEig_neg_eq m (-(u k).1) ht0 htpi i
          rw [neg_neg] at he
          rw [he]
          field_simp [ne_of_gt hsin]
        have hmul := mul_nonneg (le_of_lt hsin) hom
        rw [Finset.mul_sum] at hmul
        simp_rw [hrew] at hmul
        exact hmul
    have hcont : Continuous (fun x : ℝ × (ZMod (2 * m + 1) → Fin n → ℝ) =>
        ∑ i : BIdx m, (Real.cos (modeAngle m i) - Real.cos (-x.1)) *
          (∑ r : Fin n, (dftHat m n x.2 i r) ^ 2)) := by
      refine continuous_finsetSum _ (fun i _ => Continuous.mul ?_ ?_)
      · exact continuous_const.sub (Real.continuous_cos.comp (continuous_fst.neg))
      · refine continuous_finsetSum _ (fun r _ => Continuous.pow ?_ 2)
        refine continuous_finsetSum _ (fun l _ => continuous_const.mul ?_)
        exact (continuous_coord m n l r).comp continuous_snd
    have hlim : 0 ≤ ∑ i : BIdx m, (Real.cos (modeAngle m i) - Real.cos (-p.1)) *
        (∑ r : Fin n, (dftHat m n p.2 i r) ^ 2) :=
      ge_of_tendsto (hcont.continuousAt.tendsto.comp htend) (Filter.Eventually.of_forall hnonneg)
    rw [hp0, neg_zero, Real.cos_zero] at hlim
    have hterm_le : ∀ i : BIdx m,
        (Real.cos (modeAngle m i) - 1) * (∑ r : Fin n, (dftHat m n p.2 i r) ^ 2) ≤ 0 := by
      intro i
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one (modeAngle m i)])
        (Finset.sum_nonneg (fun r _ => sq_nonneg _))
    intro k b r
    have hzero_i : (Real.cos (modeAngle m (Sum.inr (k, b))) - 1) *
        (∑ r' : Fin n, (dftHat m n p.2 (Sum.inr (k, b)) r') ^ 2) = 0 := by
      have hsum_eq : ∑ i : BIdx m,
          (Real.cos (modeAngle m i) - 1) * (∑ r' : Fin n, (dftHat m n p.2 i r') ^ 2) = 0 :=
        le_antisymm (Finset.sum_nonpos (fun i _ => hterm_le i)) hlim
      have hle_all := (Finset.sum_eq_zero_iff_of_nonpos (fun i _ => hterm_le i)).mp hsum_eq
      exact hle_all (Sum.inr (k, b)) (Finset.mem_univ _)
    have hcos_lt : Real.cos (modeAngle m (Sum.inr (k, b))) < 1 := by
      have hθ0 : 0 < modeAngle m (Sum.inr (k, b)) := by
        simp only [modeAngle]; positivity
      have hθpi : modeAngle m (Sum.inr (k, b)) < Real.pi := by
        simp only [modeAngle]
        have hN_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
        rw [div_lt_iff₀ hN_pos]
        have hk : ((k.val + 1 : ℕ) : ℝ) ≤ m := by exact_mod_cast k.isLt
        have hN_eq : ((2 * m + 1 : ℕ) : ℝ) = 2 * (m : ℝ) + 1 := by push_cast; ring
        rw [hN_eq]
        nlinarith [Real.pi_pos]
      have := Real.strictAntiOn_cos (Set.left_mem_Icc.mpr (le_of_lt Real.pi_pos))
        ⟨le_of_lt hθ0, le_of_lt hθpi⟩ hθ0
      simpa using this
    have hsum_sq_zero : ∑ r' : Fin n, (dftHat m n p.2 (Sum.inr (k, b)) r') ^ 2 = 0 :=
      (mul_eq_zero.mp hzero_i).resolve_left (by linarith)
    have hsq_zero := (Finset.sum_eq_zero_iff_of_nonneg (fun r' _ => sq_nonneg _)).mp
      hsum_sq_zero r (Finset.mem_univ _)
    exact sq_eq_zero_iff.mp hsq_zero
  · intro hp_ne
    have hp_lt : p.1 < 0 := lt_of_le_of_ne hle hp_ne
    have hev : ∀ᶠ k in Filter.atTop, (u k).1 < 0 :=
      ha_tend.eventually (Iio_mem_nhds hp_lt)
    have hcont_at : ContinuousAt (fun x : ℝ × (ZMod (2 * m + 1) → Fin n → ℝ) =>
        Omega m n x.1 x.2) p := by
      have hsin_ne : Real.sin p.1 ≠ 0 := by
        have hneg : 0 < Real.sin (-p.1) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
        rw [Real.sin_neg] at hneg
        linarith
      have hrew : (fun x : ℝ × (ZMod (2 * m + 1) → Fin n → ℝ) => Omega m n x.1 x.2) =
          (fun x => ∑ l : ZMod (2 * m + 1),
            ((Real.cos x.1 / Real.sin x.1) * (∑ r : Fin n, (x.2 l r) ^ 2) -
             (Real.sin x.1)⁻¹ * (∑ r : Fin n, x.2 l r * x.2 (l + 1) r))) := by
        ext x
        simp only [Omega, Real.tan_eq_sin_div_cos, inv_div]
      rw [hrew]
      change Filter.Tendsto _ (nhds p) (nhds _)
      refine tendsto_finsetSum _ (fun l _ => Filter.Tendsto.sub ?_ ?_)
      · refine Filter.Tendsto.mul ?_ ?_
        · exact (Real.continuous_cos.comp continuous_fst).continuousAt.div
            (Real.continuous_sin.comp continuous_fst).continuousAt hsin_ne
        · refine tendsto_finsetSum _ (fun r _ => Filter.Tendsto.pow ?_ 2)
          exact ((continuous_coord m n l r).comp continuous_snd).continuousAt
      · refine Filter.Tendsto.mul ?_ ?_
        · exact (Real.continuous_sin.comp continuous_fst).continuousAt.inv₀ hsin_ne
        · refine tendsto_finsetSum _ (fun r _ => Filter.Tendsto.mul ?_ ?_)
          · exact ((continuous_coord m n l r).comp continuous_snd).continuousAt
          · exact ((continuous_coord m n (l + 1) r).comp continuous_snd).continuousAt
    exact ge_of_tendsto (hcont_at.tendsto.comp htend)
      (hev.mono (fun k hk => (hu k).2.2.2 (ne_of_lt hk)))

private lemma pos_card_eq (m n : ℕ) (c : ℝ) (hc0 : 0 < c) (hcpi : c < Real.pi) :
    Fintype.card ({i : BIdx m // 0 < modeEig m (-c) i} × Fin n) =
      2 * n * posModeCount m c + n := by
  classical
  rw [Fintype.card_prod, Fintype.card_fin]
  have hcard_pos : Fintype.card {i : BIdx m // 0 < modeEig m (-c) i} =
      2 * posModeCount m c + 1 := by
    rw [Fintype.card_subtype]
    have hsplit : (Finset.univ.filter (fun i : BIdx m => 0 < modeEig m (-c) i)).card =
        (if 0 < modeEig m (-c) (Sum.inl ()) then 1 else 0) +
        ((Finset.univ : Finset (Fin m × Bool)).filter
          (fun kb => 0 < modeEig m (-c) (Sum.inr kb))).card := by
      have hdisj : Disjoint
          ({Sum.inl ()} : Finset (BIdx m))
          (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
        simp
      have huniv : (Finset.univ : Finset (BIdx m)) =
          {Sum.inl ()} ∪ Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := by
        ext x; rcases x with ⟨⟩ | kb <;> simp
      rw [huniv, Finset.filter_union, Finset.card_union_of_disjoint
        (hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
      congr 1
      · by_cases h0 : 0 < modeEig m (-c) (Sum.inl ())
        · simp [Finset.filter_singleton, h0]
        · simp [Finset.filter_singleton, h0]
      · rw [Finset.filter_map, Finset.card_map]
        rfl
    rw [hsplit, if_pos (modeEig_zero_pos m c hc0 hcpi)]
    have hprod : ((Finset.univ : Finset (Fin m × Bool)).filter
        (fun kb => 0 < modeEig m (-c) (Sum.inr kb))).card = 2 * posModeCount m c := by
      have hfilt : (Finset.univ : Finset (Fin m × Bool)).filter
          (fun kb => 0 < modeEig m (-c) (Sum.inr kb)) =
          ((Finset.univ : Finset (Fin m)).filter
            (fun k => 0 < modeEig m (-c) (Sum.inr (k, false)))) ×ˢ (Finset.univ : Finset Bool) := by
        ext ⟨k, b⟩
        simp [modeEig, modeAngle]
      rw [hfilt, Finset.card_product, Finset.card_univ, Fintype.card_bool, mul_comm]
      congr 1
      unfold posModeCount
      refine Finset.card_bij (fun k _ => k.val + 1) ?_ ?_ ?_
      · intro k hk
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Icc] at hk ⊢
        refine ⟨⟨by omega, by omega⟩, ?_⟩
        simpa [modeEig, modeAngle] using hk
      · intro k₁ _ k₂ _ h
        exact Fin.ext (by omega)
      · intro l hl
        simp only [Finset.mem_filter, Finset.mem_Icc] at hl
        refine ⟨⟨l - 1, by omega⟩, ?_, by simp; omega⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hl' : l - 1 + 1 = l := by omega
        simpa [modeEig, modeAngle, hl'] using hl.2
    rw [hprod]
    omega
  rw [hcard_pos]
  ring

private lemma omega_neg_c_nonneg_of_mem (m n : ℕ) (c : ℝ) (hc0 : 0 < c) (hcpi : c < Real.pi)
    (x : WPrime m n c) : 0 ≤ Omega m n (-c) x.1.2 := by
  by_cases ha0 : x.1.1 = 0
  · have hdiag := x.2.2.2.1 ha0
    rw [diag_iff_dftHat_zero] at hdiag
    rw [omega_eq_dft]
    refine Finset.sum_nonneg (fun i _ => ?_)
    rcases i with ⟨⟩ | ⟨k, b⟩
    · exact mul_nonneg (le_of_lt (modeEig_zero_pos m c hc0 hcpi))
        (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
    · have hz : ∑ r : Fin n, (dftHat m n x.1.2 (Sum.inr (k, b)) r) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun r _ => by rw [hdiag k b r]; ring)
      rw [hz, mul_zero]
  · have hom_a := x.2.2.2.2 ha0
    rw [omega_eq_dft] at hom_a ⊢
    refine le_trans hom_a (Finset.sum_le_sum (fun i _ => ?_))
    exact mul_le_mul_of_nonneg_right
      (modeEig_antitone m (-c) x.1.1 (by linarith) x.2.1 (lt_of_le_of_ne x.2.2.1 ha0) i)
      (Finset.sum_nonneg (fun _ _ => sq_nonneg _))

private lemma exists_norm_bound_on_WPrime (m n : ℕ) (c : ℝ) (hc0 : 0 < c) (hcpi : c < Real.pi)
    (hneg_lt : ∀ i : BIdx m, ¬ (0 < modeEig m (-c) i) → modeEig m (-c) i < 0)
    (B : ℝ) (hB0 : 0 ≤ B) :
    ∃ R : ℝ, ∀ x : WPrime m n c,
      (∀ i : BIdx m, 0 < modeEig m (-c) i → ∀ r : Fin n, |dftHat m n x.1.2 i r| ≤ B) →
      ‖x.1‖ ≤ R := by
  classical
  let posSet := Finset.univ.filter (fun i : BIdx m => 0 < modeEig m (-c) i)
  let negSet := Finset.univ.filter (fun i : BIdx m => ¬ (0 < modeEig m (-c) i))
  let M : ℝ := (∑ i : BIdx m, |modeEig m (-c) i|) + 1
  have hM_pos : 0 < M := by
    have : 0 ≤ ∑ i : BIdx m, |modeEig m (-c) i| := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
    linarith
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ i : BIdx m, ¬ (0 < modeEig m (-c) i) → δ ≤ -modeEig m (-c) i := by
    by_cases hne : negSet.Nonempty
    · obtain ⟨i₀, hi₀_mem, hi₀_min⟩ :=
        negSet.exists_min_image (fun i => -modeEig m (-c) i) hne
      have hi₀_neg : ¬ (0 < modeEig m (-c) i₀) := (Finset.mem_filter.mp hi₀_mem).2
      refine ⟨-modeEig m (-c) i₀, by linarith [hneg_lt i₀ hi₀_neg], ?_⟩
      intro i hi
      exact hi₀_min i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
    · refine ⟨1, zero_lt_one, fun i hi => ?_⟩
      exact absurd ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩ hne
  obtain ⟨δ, hδ_pos, hδ_le⟩ := hδ_ex
  let Kpos : ℝ := (Fintype.card (BIdx m) : ℝ) * (n : ℝ) * B ^ 2
  have hKpos_nonneg : 0 ≤ Kpos := by positivity
  let Rhat : ℝ := Real.sqrt (M * Kpos / δ + B ^ 2)
  have hRhat_nonneg : 0 ≤ Rhat := Real.sqrt_nonneg _
  let Cmat : ℝ := ∑ i : BIdx m, ∑ l : ZMod (2 * m + 1), |dftMat m i l|
  have hCmat_nonneg : 0 ≤ Cmat := Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => abs_nonneg _))
  refine ⟨max c (Cmat * Rhat), fun x hpos_bd => ?_⟩
  have hom_c : 0 ≤ ∑ i : BIdx m, modeEig m (-c) i * ∑ r : Fin n, (dftHat m n x.1.2 i r) ^ 2 := by
    rw [← omega_eq_dft]
    exact omega_neg_c_nonneg_of_mem m n c hc0 hcpi x
  have hhat_bd : ∀ (i : BIdx m) (r : Fin n), |dftHat m n x.1.2 i r| ≤ Rhat := by
    intro i r
    by_cases hi : 0 < modeEig m (-c) i
    · have h1 := hpos_bd i hi r
      have hsq : (dftHat m n x.1.2 i r) ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs]
        exact sq_le_sq' (by linarith [abs_nonneg (dftHat m n x.1.2 i r)]) h1
      have hterm : 0 ≤ M * Kpos / δ := div_nonneg (mul_nonneg (le_of_lt hM_pos) hKpos_nonneg) (le_of_lt hδ_pos)
      rw [← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith)
    · have h1 : δ * (dftHat m n x.1.2 i r) ^ 2 ≤
          (-modeEig m (-c) i) * ∑ r' : Fin n, (dftHat m n x.1.2 i r') ^ 2 := by
        calc δ * (dftHat m n x.1.2 i r) ^ 2
            ≤ (-modeEig m (-c) i) * (dftHat m n x.1.2 i r) ^ 2 :=
              mul_le_mul_of_nonneg_right (hδ_le i hi) (sq_nonneg _)
          _ ≤ (-modeEig m (-c) i) * ∑ r' : Fin n, (dftHat m n x.1.2 i r') ^ 2 :=
              mul_le_mul_of_nonneg_left
                (Finset.single_le_sum (fun r' _ => sq_nonneg _) (Finset.mem_univ r))
                (by linarith [hneg_lt i hi])
      have h2 : (-modeEig m (-c) i) * ∑ r' : Fin n, (dftHat m n x.1.2 i r') ^ 2 ≤
          ∑ j ∈ posSet, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2 := by
        have hsplit_sum :
            (∑ j : BIdx m, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2) =
            (∑ j ∈ posSet, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2) +
            (∑ j ∈ negSet, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2) :=
          (Finset.sum_filter_add_sum_filter_not _ _ _).symm
        rw [hsplit_sum] at hom_c
        have hsingle : (-modeEig m (-c) i) * ∑ r' : Fin n, (dftHat m n x.1.2 i r') ^ 2 ≤
            ∑ j ∈ negSet, (-modeEig m (-c) j) * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2 := by
          refine Finset.single_le_sum
            (f := fun j => (-modeEig m (-c) j) * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2)
            (fun j hj => ?_) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
          exact mul_nonneg (by linarith [hneg_lt j (Finset.mem_filter.mp hj).2])
            (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        have hneg_sum :
            (∑ j ∈ negSet, (-modeEig m (-c) j) * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2) =
            -(∑ j ∈ negSet, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2) := by
          rw [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl (fun j _ => by ring)
        linarith
      have h3 : ∑ j ∈ posSet, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2 ≤
          M * Kpos := by
        calc ∑ j ∈ posSet, modeEig m (-c) j * ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2
            ≤ ∑ j ∈ posSet, M * ((n : ℝ) * B ^ 2) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              have hj_pos : 0 < modeEig m (-c) j := (Finset.mem_filter.mp hj).2
              have hlam_le : modeEig m (-c) j ≤ M := by
                have hle_abs : modeEig m (-c) j ≤ |modeEig m (-c) j| := le_abs_self _
                have hsingle := Finset.single_le_sum (f := fun t => |modeEig m (-c) t|)
                  (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
                linarith
              have hsum_r : ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2 ≤ (n : ℝ) * B ^ 2 := by
                calc ∑ r' : Fin n, (dftHat m n x.1.2 j r') ^ 2
                    ≤ ∑ _ : Fin n, B ^ 2 := by
                      refine Finset.sum_le_sum (fun r' _ => ?_)
                      rw [← sq_abs]
                      exact sq_le_sq' (by linarith [abs_nonneg (dftHat m n x.1.2 j r')])
                        (hpos_bd j hj_pos r')
                  _ = (n : ℝ) * B ^ 2 := by simp
              exact mul_le_mul hlam_le hsum_r (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (le_of_lt hM_pos)
          _ = (posSet.card : ℝ) * (M * ((n : ℝ) * B ^ 2)) := by simp
          _ ≤ (Fintype.card (BIdx m) : ℝ) * (M * ((n : ℝ) * B ^ 2)) := by
              refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (le_of_lt hM_pos) (by positivity))
              exact_mod_cast Finset.card_le_univ posSet
          _ = M * Kpos := by simp only [Kpos]; ring
      have hdiv : (dftHat m n x.1.2 i r) ^ 2 ≤ M * Kpos / δ :=
        (le_div_iff₀' hδ_pos).mpr (le_trans h1 (le_trans h2 h3))
      rw [← Real.sqrt_sq (abs_nonneg _)]
      exact Real.sqrt_le_sqrt (by rw [sq_abs]; linarith [sq_nonneg B])
  have ha_norm : ‖x.1.1‖ ≤ max c (Cmat * Rhat) := by
    rw [Real.norm_eq_abs, abs_le]
    constructor
    · linarith [x.2.1, le_max_left c (Cmat * Rhat)]
    · linarith [x.2.2.1, le_max_left c (Cmat * Rhat)]
  have hq_norm : ‖x.1.2‖ ≤ max c (Cmat * Rhat) := by
    have hmax_nn : 0 ≤ max c (Cmat * Rhat) := le_trans (le_of_lt hc0) (le_max_left _ _)
    rw [pi_norm_le_iff_of_nonneg hmax_nn]
    intro l
    rw [pi_norm_le_iff_of_nonneg hmax_nn]
    intro r
    rw [Real.norm_eq_abs]
    have hinv := (congrFun (congrFun (dftInv_dftHat m n x.1.2) l) r).symm
    rw [hinv]
    calc |dftInv m n (dftHat m n x.1.2) l r|
        ≤ ∑ i : BIdx m, |dftMat m i l * dftHat m n x.1.2 i r| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : BIdx m, |dftMat m i l| * Rhat := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (hhat_bd i r) (abs_nonneg _)
      _ = (∑ i : BIdx m, |dftMat m i l|) * Rhat := by rw [Finset.sum_mul]
      _ ≤ Cmat * Rhat := by
          refine mul_le_mul_of_nonneg_right ?_ hRhat_nonneg
          exact Finset.sum_le_sum (fun i _ =>
            Finset.single_le_sum (f := fun l' => |dftMat m i l'|)
              (fun _ _ => abs_nonneg _) (Finset.mem_univ l))
      _ ≤ max c (Cmat * Rhat) := le_max_right _ _
  exact max_le ha_norm hq_norm

end OMA.P_mo_350213

theorem OMA.solution : type_of% @OMA.S_mo_350213.main := by
  classical
  intro m n R T hR hT hbound c hnondeg Dplus1
  have hN_pos : (0 : ℝ) < (2 * m + 1 : ℕ) := by positivity
  have hR2_pos : (0 : ℝ) < R ^ 2 := sq_pos_of_ne_zero hR
  have hc0 : 0 < c := by
    simp only [c]; positivity
  have hcpi : c < Real.pi := by
    simp only [c]
    have h1 : 2 * T / ((2 * m + 1 : ℕ) * R ^ 2) = 2 * (T / ((2 * m + 1 : ℕ) * R ^ 2)) := by ring
    rw [h1]
    linarith
  let posPred : OMA.P_mo_350213.BIdx m → Prop := fun i => 0 < OMA.P_mo_350213.modeEig m (-c) i
  have hneg_lt : ∀ i : OMA.P_mo_350213.BIdx m, ¬ posPred i → OMA.P_mo_350213.modeEig m (-c) i < 0 := by
    intro i hi
    have hle : OMA.P_mo_350213.modeEig m (-c) i ≤ 0 := not_lt.mp hi
    have hne : OMA.P_mo_350213.modeEig m (-c) i ≠ 0 := by
      rcases i with ⟨⟩ | ⟨k, b⟩
      · exact ne_of_gt (OMA.P_mo_350213.modeEig_zero_pos m c hc0 hcpi)
      · exact hnondeg (k.val + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    exact lt_of_le_of_ne hle hne
  let ePos : ({i : OMA.P_mo_350213.BIdx m // posPred i} × Fin n) ≃ Fin Dplus1 :=
    Fintype.equivOfCardEq (by
      rw [Fintype.card_fin]
      exact OMA.P_mo_350213.pos_card_eq m n c hc0 hcpi)
  let fFun : OMA.S_mo_350213.WPrime m n c → (Fin Dplus1 → ℝ) :=
    fun x u => OMA.P_mo_350213.dftHat m n x.1.2 (ePos.symm u).1.1 (ePos.symm u).2
  have hf_cont : Continuous fFun := by
    refine continuous_pi (fun u => ?_)
    refine continuous_finsetSum _ (fun l _ => continuous_const.mul ?_)
    exact ((OMA.P_mo_350213.continuous_coord m n l (ePos.symm u).2).comp
      continuous_snd).comp continuous_subtype_val
  let f : C(OMA.S_mo_350213.WPrime m n c, Fin Dplus1 → ℝ) := ⟨fFun, hf_cont⟩
  let liftY : (Fin Dplus1 → ℝ) → (OMA.P_mo_350213.BIdx m → Fin n → ℝ) :=
    fun v i r => if h : posPred i then v (ePos (⟨i, h⟩, r)) else 0
  have hg_mem : ∀ v : Fin Dplus1 → ℝ,
      (-c, OMA.P_mo_350213.dftInv m n (liftY v)) ∈ OMA.S_mo_350213.WPrime m n c := by
    intro v
    refine ⟨le_refl _, by linarith, fun h => absurd h (by linarith), fun _ => ?_⟩
    rw [OMA.P_mo_350213.omega_eq_dft, OMA.P_mo_350213.dftHat_dftInv]
    refine Finset.sum_nonneg (fun i _ => ?_)
    by_cases hi : posPred i
    · exact mul_nonneg (le_of_lt hi) (Finset.sum_nonneg (fun r _ => sq_nonneg _))
    · have hz : ∑ r : Fin n, (liftY v i r) ^ 2 = 0 :=
        Finset.sum_eq_zero (fun r _ => by simp [liftY, hi])
      rw [hz, mul_zero]
  let gFun : (Fin Dplus1 → ℝ) → OMA.S_mo_350213.WPrime m n c :=
    fun v => ⟨(-c, OMA.P_mo_350213.dftInv m n (liftY v)), hg_mem v⟩
  have hg_cont : Continuous gFun := by
    refine Continuous.subtype_mk (Continuous.prodMk continuous_const ?_) _
    refine continuous_pi (fun l => continuous_pi (fun r => ?_))
    refine continuous_finsetSum _ (fun i _ => continuous_const.mul ?_)
    by_cases hi : posPred i
    · simp only [liftY, hi, ↓reduceDIte]
      exact continuous_apply _
    · simp only [liftY, hi, ↓reduceDIte]
      exact continuous_const
  let g : C(Fin Dplus1 → ℝ, OMA.S_mo_350213.WPrime m n c) := ⟨gFun, hg_cont⟩
  have hfg : ∀ v, f (g v) = v := by
    intro v
    ext u
    simp only [f, g, ContinuousMap.coe_mk, fFun, gFun, OMA.P_mo_350213.dftHat_dftInv]
    have hpos_u : posPred (ePos.symm u).1.1 := (ePos.symm u).1.2
    simp only [liftY, hpos_u, ↓reduceDIte]
    have hpair : (⟨(ePos.symm u).1.1, hpos_u⟩, (ePos.symm u).2) = ePos.symm u := rfl
    rw [hpair, Equiv.apply_symm_apply]
  have hf_proper : IsProperMap f := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hf_cont, fun K hK => ?_⟩
    obtain ⟨B, hB⟩ := hK.isBounded.subset_closedBall 0
    have hB0 : 0 ≤ max B 0 := le_max_right _ _
    obtain ⟨Rbd, hRbd⟩ :=
      OMA.P_mo_350213.exists_norm_bound_on_WPrime m n c hc0 hcpi hneg_lt (max B 0) hB0
    have hval_closed : IsClosed (Subtype.val '' (f ⁻¹' K)) :=
      (OMA.P_mo_350213.isClosed_WPrime m n c hc0 hcpi).isClosedEmbedding_subtypeVal.isClosedMap
        _ (hK.isClosed.preimage hf_cont)
    have hval_bdd : Bornology.IsBounded (Subtype.val '' (f ⁻¹' K)) := by
      refine (Metric.isBounded_iff_subset_closedBall 0).mpr ⟨Rbd, ?_⟩
      rintro _ ⟨x, hxK, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      refine hRbd x (fun i hi r => ?_)
      have hmem := hB hxK
      rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hle1 : ‖f x (ePos (⟨i, hi⟩, r))‖ ≤ ‖f x‖ := norm_le_pi_norm (f x) _
      have hfx : f x (ePos (⟨i, hi⟩, r)) = OMA.P_mo_350213.dftHat m n x.1.2 i r := by
        simp only [f, ContinuousMap.coe_mk, fFun, Equiv.symm_apply_apply]
      rw [hfx, Real.norm_eq_abs] at hle1
      exact le_trans hle1 (le_trans hmem (le_max_left _ _))
    exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr
      (Metric.isCompact_of_isClosed_isBounded hval_closed hval_bdd)
  have hg_proper : IsProperMap g := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hg_cont, fun K hK => ?_⟩
    have hsub : g ⁻¹' K ⊆ f '' K := fun v hv => ⟨g v, hv, hfg v⟩
    exact (hK.image hf_cont).of_isClosed_subset (hK.isClosed.preimage hg_cont) hsub
  let H_y : unitInterval → OMA.S_mo_350213.WPrime m n c → OMA.P_mo_350213.BIdx m → Fin n → ℝ :=
    fun s x i r =>
      if posPred i then OMA.P_mo_350213.dftHat m n x.1.2 i r
      else (1 - (s : ℝ)) * OMA.P_mo_350213.dftHat m n x.1.2 i r
  let H_a : unitInterval → OMA.S_mo_350213.WPrime m n c → ℝ :=
    fun s x => (1 - (s : ℝ)) * x.1.1 + (s : ℝ) * (-c)
  have hH_mem : ∀ (s : unitInterval) (x : OMA.S_mo_350213.WPrime m n c),
      (H_a s x, OMA.P_mo_350213.dftInv m n (H_y s x)) ∈ OMA.S_mo_350213.WPrime m n c := by
    intro s x
    have hs0 : (0 : ℝ) ≤ s := s.2.1
    have hs1 : (s : ℝ) ≤ 1 := s.2.2
    have ha_ge : -c ≤ H_a s x := by simp only [H_a]; nlinarith [x.2.1]
    have ha_le : H_a s x ≤ 0 := by simp only [H_a]; nlinarith [x.2.2.1]
    refine ⟨ha_ge, ha_le, ?_, ?_⟩
    · intro hHa0
      have hs_eq : (s : ℝ) = 0 := by simp only [H_a] at hHa0; nlinarith [x.2.2.1]
      have hx0 : x.1.1 = 0 := by simp only [H_a, hs_eq] at hHa0; linarith
      have hHy_eq : H_y s x = OMA.P_mo_350213.dftHat m n x.1.2 := by
        ext i r; simp only [H_y, hs_eq, sub_zero, one_mul, ite_self]
      rw [hHy_eq, OMA.P_mo_350213.dftInv_dftHat]
      exact x.2.2.2.1 hx0
    · intro hHa_ne
      have hHa_lt : H_a s x < 0 := lt_of_le_of_ne ha_le hHa_ne
      rw [OMA.P_mo_350213.omega_eq_dft, OMA.P_mo_350213.dftHat_dftInv]
      by_cases hx0 : x.1.1 = 0
      · have hdiag := x.2.2.2.1 hx0
        rw [OMA.P_mo_350213.diag_iff_dftHat_zero] at hdiag
        refine Finset.sum_nonneg (fun i _ => ?_)
        rcases i with ⟨⟩ | ⟨k, b⟩
        · have hpos0 : 0 < OMA.P_mo_350213.modeEig m (H_a s x) (Sum.inl ()) := by
            have := OMA.P_mo_350213.modeEig_zero_pos m (-H_a s x) (by linarith) (by linarith)
            simpa using this
          exact mul_nonneg (le_of_lt hpos0) (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        · have hz : ∑ r : Fin n, (H_y s x (Sum.inr (k, b)) r) ^ 2 = 0 :=
            Finset.sum_eq_zero (fun r _ => by simp [H_y, hdiag k b r])
          rw [hz, mul_zero]
      · have hx_lt : x.1.1 < 0 := lt_of_le_of_ne x.2.2.1 hx0
        have hom_x := x.2.2.2.2 hx0
        rw [OMA.P_mo_350213.omega_eq_dft] at hom_x
        have hHa_le_x : H_a s x ≤ x.1.1 := by simp only [H_a]; nlinarith [x.2.1]
        refine le_trans hom_x (Finset.sum_le_sum (fun i _ => ?_))
        have hlam_ge : OMA.P_mo_350213.modeEig m x.1.1 i ≤ OMA.P_mo_350213.modeEig m (H_a s x) i :=
          OMA.P_mo_350213.modeEig_antitone m (H_a s x) x.1.1 (by linarith) hHa_le_x hx_lt i
        by_cases hi : posPred i
        · simp only [H_y, hi, ↓reduceIte]
          exact mul_le_mul_of_nonneg_right hlam_ge (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        · simp only [H_y, hi, ↓reduceIte]
          have hlam_neg : OMA.P_mo_350213.modeEig m (H_a s x) i ≤ 0 := by
            have hle_c := OMA.P_mo_350213.modeEig_antitone m (-c) (H_a s x)
              (by linarith) ha_ge hHa_lt i
            exact le_trans hle_c (le_of_lt (hneg_lt i hi))
          have hsq_le : (1 - (s : ℝ)) ^ 2 ≤ 1 := by nlinarith
          have hsum_le : ∑ r : Fin n, ((1 - (s : ℝ)) * OMA.P_mo_350213.dftHat m n x.1.2 i r) ^ 2 ≤
              ∑ r : Fin n, (OMA.P_mo_350213.dftHat m n x.1.2 i r) ^ 2 := by
            refine Finset.sum_le_sum (fun r _ => ?_)
            rw [mul_pow]
            exact mul_le_of_le_one_left (sq_nonneg _) hsq_le
          calc OMA.P_mo_350213.modeEig m x.1.1 i *
                ∑ r : Fin n, (OMA.P_mo_350213.dftHat m n x.1.2 i r) ^ 2
              ≤ OMA.P_mo_350213.modeEig m (H_a s x) i *
                ∑ r : Fin n, (OMA.P_mo_350213.dftHat m n x.1.2 i r) ^ 2 :=
                mul_le_mul_of_nonneg_right hlam_ge (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
            _ ≤ OMA.P_mo_350213.modeEig m (H_a s x) i *
                ∑ r : Fin n, ((1 - (s : ℝ)) * OMA.P_mo_350213.dftHat m n x.1.2 i r) ^ 2 :=
                mul_le_mul_of_nonpos_left hsum_le hlam_neg
  let HFun : unitInterval × OMA.S_mo_350213.WPrime m n c → OMA.S_mo_350213.WPrime m n c :=
    fun p => ⟨(H_a p.1 p.2, OMA.P_mo_350213.dftInv m n (H_y p.1 p.2)), hH_mem p.1 p.2⟩
  have hH_cont : Continuous HFun := by
    refine Continuous.subtype_mk (Continuous.prodMk ?_ ?_) _
    · exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
        (continuous_fst.comp (continuous_subtype_val.comp continuous_snd))).add
        ((continuous_subtype_val.comp continuous_fst).mul continuous_const)
    · refine continuous_pi (fun l => continuous_pi (fun r => ?_))
      refine continuous_finsetSum _ (fun i _ => continuous_const.mul ?_)
      have hhat_cont : Continuous (fun p : unitInterval × OMA.S_mo_350213.WPrime m n c =>
          OMA.P_mo_350213.dftHat m n p.2.1.2 i r) := by
        refine continuous_finsetSum _ (fun l' _ => continuous_const.mul ?_)
        exact (OMA.P_mo_350213.continuous_coord m n l' r).comp
          (continuous_snd.comp (continuous_subtype_val.comp continuous_snd))
      by_cases hi : posPred i
      · simp only [H_y, hi, ↓reduceIte]; exact hhat_cont
      · simp only [H_y, hi, ↓reduceIte]
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul hhat_cont
  let H : ContinuousMap.Homotopy (ContinuousMap.id (OMA.S_mo_350213.WPrime m n c)) (g.comp f) :=
    { toFun := HFun
      continuous_toFun := hH_cont
      map_zero_left := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · simp [HFun, H_a]
        · have hHy0 : H_y 0 x = OMA.P_mo_350213.dftHat m n x.1.2 := by
            ext i r; simp [H_y]
          simp [HFun, hHy0, OMA.P_mo_350213.dftInv_dftHat]
      map_one_left := fun x => by
        apply Subtype.ext
        apply Prod.ext
        · simp [HFun, H_a, g, gFun]
        · simp only [HFun, ContinuousMap.comp_apply, g, gFun, f, fFun, ContinuousMap.coe_mk]
          congr 1
          ext i r
          by_cases hi : posPred i
          · simp only [H_y, liftY, hi, ↓reduceIte, ↓reduceDIte, Equiv.symm_apply_apply]
          · simp only [H_y, liftY, hi, ↓reduceIte, ↓reduceDIte, Set.Icc.coe_one, sub_self, zero_mul] }
  have hH_proper : IsProperMap H := by
    rw [isProperMap_iff_isCompact_preimage]
    refine ⟨hH_cont, fun K hK => ?_⟩
    have hfH : ∀ p : unitInterval × OMA.S_mo_350213.WPrime m n c, f (H p) = f p.2 := by
      intro ⟨s, x⟩
      ext u
      change OMA.P_mo_350213.dftHat m n (OMA.P_mo_350213.dftInv m n (H_y s x))
        (ePos.symm u).1.1 (ePos.symm u).2 =
        OMA.P_mo_350213.dftHat m n x.1.2 (ePos.symm u).1.1 (ePos.symm u).2
      rw [OMA.P_mo_350213.dftHat_dftInv]
      have hpos_u : posPred (ePos.symm u).1.1 := (ePos.symm u).1.2
      simp only [H_y, hpos_u, ↓reduceIte]
    have hsub : H ⁻¹' K ⊆ (Set.univ : Set unitInterval) ×ˢ (f ⁻¹' (f '' K)) := by
      intro ⟨s, x⟩ hx
      refine ⟨Set.mem_univ _, ?_⟩
      change f x ∈ f '' K
      rw [← hfH (s, x)]
      exact ⟨H (s, x), hx, rfl⟩
    have hcomp : IsCompact ((Set.univ : Set unitInterval) ×ˢ (f ⁻¹' (f '' K))) :=
      isCompact_univ.prod (hf_proper.isCompact_preimage (hK.image hf_cont))
    exact hcomp.of_isClosed_subset (hK.isClosed.preimage hH_cont) hsub
  exact ⟨f, g, hf_proper, hg_proper, hfg, H, hH_proper⟩
