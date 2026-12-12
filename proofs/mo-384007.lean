import OMAStatements.S_mo_384007
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

open OMA.S_mo_384007

namespace OMA.P_mo_384007

lemma bound_mono {a b : ℕ} (h : a ≤ b) : pluckerBound a ≤ pluckerBound b :=
  Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)

lemma bound_add (a b : ℕ) : pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
  unfold pluckerBound
  rw [Nat.add_mul]
  exact Nat.add_le_add
    (Nat.mul_le_mul_left a (Nat.sub_le_sub_right (by omega) 1))
    (Nat.mul_le_mul_left b (Nat.sub_le_sub_right (by omega) 1))

lemma bound_sum (ds : List ℕ) : (ds.map pluckerBound).sum ≤ pluckerBound ds.sum := by
  induction ds with
  | nil => decide
  | cons a ds ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (Nat.add_le_add_left ih _).trans (bound_add a ds.sum)

lemma genus_bound (d g : ℕ) (hd : 1 ≤ d)
    (hg : 2 * g ≤ (d - 1) * (d - 2)) : 2 * d + 2 * g - 2 ≤ pluckerBound d := by
  unfold pluckerBound
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  cases k with
  | zero =>
    change 2 * g ≤ 0 at hg
    have : g = 0 := by omega
    subst g
    decide
  | succ k =>
    change 2 * g ≤ (k + 1) * k at hg
    change 2 * (k + 1 + 1) + 2 * g - 2 ≤ (k + 1 + 1) * (k + 1)
    have h : 2 * (k + 1) + 2 * g ≤ (k + 1 + 1) * (k + 1) := by
      nlinarith only [hg]
    omega

end OMA.P_mo_384007

open OMA.P_mo_384007

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨genus_bound, bound_sum, ?_⟩, ?_⟩
  · intro R _ α β γ δ a b c
    simp only [gl2ActSym2, quadricHurwitz, binQuadDisc, quadricRestrict]
    ring
  · intro K _ htwo a b c
    have hfour : (4 : K) ≠ 0 := by
      rw [show (4 : K) = 2 * 2 by ring]
      exact mul_ne_zero htwo htwo
    have hd : quadricHurwitz a b c = 0 ↔ a * c - b ^ 2 = 0 := by
      rw [show quadricHurwitz a b c = (-4 : K) * (a * c - b ^ 2) by
        unfold quadricHurwitz binQuadDisc quadricRestrict
        ring]
      simp [hfour]
    rw [hd]
    constructor
    · intro h
      by_cases ha : a = 0
      · have hb : b = 0 := by
          have hbb : b * b = 0 := by linear_combination -h + c * ha
          exact (mul_eq_zero.mp hbb).elim id id
        exact ⟨1, 0, Or.inl one_ne_zero, by simp [ha, hb], by simp [hb]⟩
      · refine ⟨-b, a, Or.inr ha, ?_, ?_⟩
        · ring
        · have he : b * (-b) + c * a = 0 := by linear_combination h
          rw [he, mul_zero]
    · rintro ⟨u, v, huv, h1, h2⟩
      have h1' := (mul_eq_zero.mp h1).resolve_left htwo
      have h2' := (mul_eq_zero.mp h2).resolve_left htwo
      rcases huv with hu | hv
      · have he : (a * c - b ^ 2) * u = 0 := by linear_combination c * h1' - b * h2'
        exact (mul_eq_zero.mp he).resolve_right hu
      · have he : (a * c - b ^ 2) * v = 0 := by linear_combination a * h2' - b * h1'
        exact (mul_eq_zero.mp he).resolve_right hv
  · intro K _ α β γ δ f
    simp only [binCubicDisc, gl2ActCubic]
    ring
  · intro R _ p q r s
    simp only [binCubicDisc, cubicWithDoubleRoot]
    ring
  · intro r d δ h
    exact ⟨bound_mono h, Nat.mul_le_mul_left _ (bound_mono h)⟩
  · intro K _ p hp _ x y z
    refine ⟨?_, ?_, ?_⟩
    · simp [fermatGrad, Nat.cast_add, CharP.cast_eq_zero K p]
    · intro h
      unfold fermatForm at h ⊢
      have he := congrArg (frobenius K p) h
      rw [map_add, map_add, map_zero] at he
      change (x ^ (p + 1)) ^ p + (y ^ (p + 1)) ^ p + (z ^ (p + 1)) ^ p = 0 at he
      simpa only [← pow_mul, Nat.mul_comm p (p + 1)] using he
    · have htwo := hp.out.two_le
      have h := Nat.mul_le_mul_left (p + 1) htwo
      change p + 1 < (p + 1) * p
      omega
