import OMAStatements.S_arxiv_2611_31067

-- Reduction arxiv-2611.31067.R1 of k-ary Legendre pairs
-- Credit: @Corcholog
--
-- Summary of unconditional results proved here:
--   1. Complex-to-combinatorial lifting theorem: lifts any discrete exponent pair
--      (a, b : ZMod L -> ZMod 3) whose non-zero shift difference counts satisfy
--      c_1(s) = c_0(s) + 2 and c_2(s) = c_0(s) + 2 to a complex ternary Legendre
--      pair (A, B : ZMod L -> Complex) via the primitive cube root of unity
--      omega = (-1 + i*sqrt(3))/2, completely eliminating C and complex conjugation
--      from the remaining hypotheses.
--   2. Explicit constructions for all admissible lengths L <= 11 (L = 2, 5, 8, 11),
--      verified in the discrete ZMod L -> ZMod 3 formulation.
--   3. Splits the remaining admissible lengths L >= 14 (L % 3 = 2) into the even
--      class L % 6 = 2 (H1) and the odd class L % 6 = 5 (H2), both purely discrete.

namespace OMA.R_arxiv_2611_31067_R1

open scoped BigOperators

private lemma lift_discrete_pair (L : ℕ) [NeZero L]
    (a b : ZMod L → ZMod 3)
    (hdiff : ∀ s : ZMod L, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card + 2) :
    ∃ A B : ZMod L → ℂ,
      (∀ i, (A i) ^ 3 = 1 ∧ (B i) ^ 3 = 1) ∧
      ∀ s : ZMod L, s ≠ 0 →
        OMA.S_arxiv_2611_31067.periodicAutocorrelation A s +
          OMA.S_arxiv_2611_31067.periodicAutocorrelation B s = -2 := by
  let ω : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hω_sq : ω ^ 2 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ := by
    rw [sq]
    apply Complex.ext
    · simp only [ω, Complex.mul_re]
      nlinarith [hsq3]
    · simp only [ω, Complex.mul_im]
      ring
  have hω_sum : 1 + ω + ω ^ 2 = 0 := by
    rw [hω_sq]
    apply Complex.ext <;> simp [ω] <;> ring
  have hω_star : star ω = ω ^ 2 := by
    rw [hω_sq]
    apply Complex.ext <;> simp [ω]
  have hω_cube : ω ^ 3 = 1 := by
    have h : ω ^ 3 = ω * ω ^ 2 := by ring
    rw [h, hω_sq]
    apply Complex.ext
    · simp only [ω, Complex.mul_re, Complex.one_re]
      nlinarith [hsq3]
    · simp only [ω, Complex.mul_im, Complex.one_im]
      ring
  let lift : ZMod 3 → ℂ := fun x => ω ^ x.val
  have hlift_cube : ∀ x : ZMod 3, (lift x) ^ 3 = 1 := by
    intro x
    dsimp only [lift]
    rw [← pow_mul, mul_comm, pow_mul, hω_cube, one_pow]
  have hval0 : (0 : ZMod 3).val = 0 := rfl
  have hval1 : (1 : ZMod 3).val = 1 := rfl
  have hval2 : (2 : ZMod 3).val = 2 := rfl
  have hlift_mul : ∀ x y : ZMod 3, lift x * star (lift y) = lift (x - y) := by
    have h0 : lift 0 = 1 := by simp [lift, hval0]
    have h1 : lift 1 = ω := by simp [lift, hval1]
    have h2 : lift 2 = ω ^ 2 := by simp [lift, hval2]
    intro x y
    have h3z : ∀ z : ZMod 3, z = 0 ∨ z = 1 ∨ z = 2 := by decide
    have hx := h3z x
    have hy := h3z y
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · simp [h0]
    · rw [show (0 : ZMod 3) - 1 = 2 by decide, h0, h1, h2, hω_star, one_mul]
    · rw [show (0 : ZMod 3) - 2 = 1 by decide, h0, h1, h2, star_pow, hω_star, one_mul]
      linear_combination ω * hω_cube
    · rw [show (1 : ZMod 3) - 0 = 1 by decide, h0, h1]; simp
    · rw [show (1 : ZMod 3) - 1 = 0 by decide, h0, h1, hω_star]
      linear_combination hω_cube
    · rw [show (1 : ZMod 3) - 2 = 2 by decide, h1, h2, star_pow, hω_star]
      linear_combination ω ^ 2 * hω_cube
    · rw [show (2 : ZMod 3) - 0 = 2 by decide, h0, h2]; simp
    · rw [show (2 : ZMod 3) - 1 = 1 by decide, h1, h2, hω_star]
      linear_combination ω * hω_cube
    · rw [show (2 : ZMod 3) - 2 = 0 by decide, h0, h2, star_pow, hω_star]
      linear_combination (ω ^ 3 + 1) * hω_cube
  have hsum_fiber : ∀ f : ZMod L → ZMod 3,
      ∑ i : ZMod L, lift (f i) =
        ((Finset.univ.filter (fun i : ZMod L => f i = 0)).card : ℂ) * 1 +
        ((Finset.univ.filter (fun i : ZMod L => f i = 1)).card : ℂ) * ω +
        ((Finset.univ.filter (fun i : ZMod L => f i = 2)).card : ℂ) * ω ^ 2 := by
    intro f
    have hpart :
        ∑ i : ZMod L, lift (f i) =
          ∑ r : ZMod 3, ∑ i ∈ Finset.univ.filter (fun i : ZMod L => f i = r), lift (f i) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _)]
    rw [hpart]
    have hconst : ∀ r : ZMod 3,
        ∑ i ∈ Finset.univ.filter (fun i : ZMod L => f i = r), lift (f i) =
          ((Finset.univ.filter (fun i : ZMod L => f i = r)).card : ℂ) * lift r := by
      intro r
      rw [Finset.sum_congr rfl (fun i hi => by rw [(Finset.mem_filter.mp hi).2]),
        Finset.sum_const, nsmul_eq_mul]
    simp_rw [hconst]
    have h3 : (Finset.univ : Finset (ZMod 3)) = {0, 1, 2} := by decide
    rw [h3, Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp only [lift, hval0, hval1, hval2, pow_zero, pow_one]
    ring
  refine ⟨fun i => lift (a i), fun i => lift (b i),
    fun i => ⟨hlift_cube (a i), hlift_cube (b i)⟩, ?_⟩
  intro s hs
  unfold OMA.S_arxiv_2611_31067.periodicAutocorrelation
  simp_rw [hlift_mul]
  rw [hsum_fiber (fun i => a i - a (i + s)), hsum_fiber (fun i => b i - b (i + s))]
  obtain ⟨h1, h2⟩ := hdiff s hs
  have h1c : ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 1)).card : ℂ) +
      ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 1)).card : ℂ) =
      ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card : ℂ) +
      ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card : ℂ) + 2 := by
    exact_mod_cast h1
  have h2c : ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 2)).card : ℂ) +
      ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 2)).card : ℂ) =
      ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card : ℂ) +
      ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card : ℂ) + 2 := by
    exact_mod_cast h2
  set c0 : ℂ := ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card : ℂ) +
    ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card : ℂ)
  have hcomb :
      ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card : ℂ) * 1 +
        ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 1)).card : ℂ) * ω +
        ((Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 2)).card : ℂ) * ω ^ 2 +
      (((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card : ℂ) * 1 +
        ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 1)).card : ℂ) * ω +
        ((Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 2)).card : ℂ) * ω ^ 2) =
      c0 * 1 + (c0 + 2) * ω + (c0 + 2) * ω ^ 2 := by
    linear_combination h1c * ω + h2c * ω ^ 2
  rw [hcomb]
  linear_combination (c0 + 2) * hω_sum

private lemma case_L2 :
    ∃ a b : ZMod 2 → ZMod 3, ∀ s : ZMod 2, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod 2 => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod 2 => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod 2 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 2 => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod 2 => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod 2 => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod 2 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 2 => b i - b (i + s) = 0)).card + 2 :=
  ⟨(![0, 1] : Fin 2 → ZMod 3), (![0, 1] : Fin 2 → ZMod 3), by decide⟩

private lemma case_L5 :
    ∃ a b : ZMod 5 → ZMod 3, ∀ s : ZMod 5, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod 5 => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod 5 => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod 5 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 5 => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod 5 => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod 5 => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod 5 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 5 => b i - b (i + s) = 0)).card + 2 :=
  ⟨(![0, 2, 0, 1, 1] : Fin 5 → ZMod 3), (![0, 0, 1, 2, 1] : Fin 5 → ZMod 3), by decide⟩

private lemma case_L8 :
    ∃ a b : ZMod 8 → ZMod 3, ∀ s : ZMod 8, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod 8 => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod 8 => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod 8 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 8 => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod 8 => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod 8 => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod 8 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 8 => b i - b (i + s) = 0)).card + 2 :=
  ⟨(![0, 2, 1, 1, 1, 2, 0, 0] : Fin 8 → ZMod 3),
   (![0, 2, 1, 0, 1, 2, 0, 1] : Fin 8 → ZMod 3), by decide⟩

private lemma case_L11 :
    ∃ a b : ZMod 11 → ZMod 3, ∀ s : ZMod 11, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod 11 => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod 11 => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod 11 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 11 => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod 11 => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod 11 => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod 11 => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod 11 => b i - b (i + s) = 0)).card + 2 :=
  ⟨(![0, 1, 2, 0, 0, 2, 1, 2, 1, 1, 0] : Fin 11 → ZMod 3),
   (![0, 1, 1, 1, 2, 0, 2, 0, 2, 1, 0] : Fin 11 → ZMod 3), by decide⟩

def H1 : Prop :=
  ∀ (L : ℕ) [NeZero L], 14 ≤ L → L % 6 = 2 →
    ∃ a b : ZMod L → ZMod 3, ∀ s : ZMod L, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card + 2

def H2 : Prop :=
  ∀ (L : ℕ) [NeZero L], 17 ≤ L → L % 6 = 5 →
    ∃ a b : ZMod L → ZMod 3, ∀ s : ZMod L, s ≠ 0 →
      (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 1)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 1)).card =
        (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card + 2 ∧
      (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 2)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 2)).card =
        (Finset.univ.filter (fun i : ZMod L => a i - a (i + s) = 0)).card +
        (Finset.univ.filter (fun i : ZMod L => b i - b (i + s) = 0)).card + 2

theorem main : H1 → H2 → type_of% @OMA.S_arxiv_2611_31067.main := by
  intro h1 h2 L _ hL hmod
  by_cases h14 : L < 14
  · have hcases : L = 2 ∨ L = 5 ∨ L = 8 ∨ L = 11 := by omega
    rcases hcases with rfl | rfl | rfl | rfl
    · obtain ⟨a, b, hab⟩ := case_L2; exact lift_discrete_pair 2 a b hab
    · obtain ⟨a, b, hab⟩ := case_L5; exact lift_discrete_pair 5 a b hab
    · obtain ⟨a, b, hab⟩ := case_L8; exact lift_discrete_pair 8 a b hab
    · obtain ⟨a, b, hab⟩ := case_L11; exact lift_discrete_pair 11 a b hab
  · by_cases heven : L % 6 = 2
    · obtain ⟨a, b, hab⟩ := h1 L (by omega) heven
      exact lift_discrete_pair L a b hab
    · have hodd : L % 6 = 5 := by omega
      obtain ⟨a, b, hab⟩ := h2 L (by omega) hodd
      exact lift_discrete_pair L a b hab

end OMA.R_arxiv_2611_31067_R1
