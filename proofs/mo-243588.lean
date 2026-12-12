import OMAStatements.S_mo_243588
import Mathlib

/-!
Part (A): the height is a finite supremum of invariant terms, each term scales by |t|^D, and
|f i a|^(e i) ≤ T^(d i * e i) iff |f i a| ≤ T^(d i).
Part (B): homogeneity by `ring`; invariance by reading off the coefficients of the transformed
quartic from five evaluations, then I(b) = det^4 I(a) and J(b) = det^6 J(a).
Part (C): the supremum over Bool is the max of its two terms.
-/

set_option maxHeartbeats 4000000 in
theorem OMA.solution : type_of% @OMA.S_mo_243588.main := by
  refine ⟨?_, ?_, ?_⟩
  · rintro n ι _ _ f d e D ⟨hinv, hhom⟩ hde -
    refine ⟨?_, ?_, ?_⟩
    · intro a b hab
      unfold OMA.S_mo_243588.height
      simp only [hinv _ a b hab]
    · intro t a
      have hc : (0:ℝ) ≤ |t| ^ D := pow_nonneg (abs_nonneg t) D
      have hterm : ∀ i, |f i (fun j => t * a j)| ^ (e i) = |t| ^ D * |f i a| ^ (e i) := by
        intro i
        rw [hhom, abs_mul, abs_pow, mul_pow, ← pow_mul, (hde i).2.2]
      unfold OMA.S_mo_243588.height
      apply le_antisymm
      · refine Finset.sup'_le _ _ fun i _ => ?_
        rw [hterm i]
        exact mul_le_mul_of_nonneg_left
          (Finset.le_sup' (fun i => |f i a| ^ (e i)) (Finset.mem_univ i)) hc
      · obtain ⟨i, -, hi⟩ :=
          Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun i => |f i a| ^ (e i))
        rw [hi, ← hterm i]
        exact Finset.le_sup' (fun i => |f i (fun j => t * a j)| ^ (e i)) (Finset.mem_univ i)
    · intro a T hT
      unfold OMA.S_mo_243588.height
      rw [Finset.sup'_le_iff]
      constructor
      · intro h i
        have := h i (Finset.mem_univ i)
        rw [← (hde i).2.2, pow_mul] at this
        exact (pow_le_pow_iff_left₀ (abs_nonneg _) (pow_nonneg hT _) (hde i).2.1.ne').mp this
      · intro h i _
        rw [← (hde i).2.2, pow_mul]
        exact pow_le_pow_left₀ (abs_nonneg _) (h i) _
  · refine ⟨?_, ?_⟩
    · rintro i a b ⟨p, q, r, s, hdet, hrel⟩
      have hv : ∀ (c : OMA.S_mo_243588.Form 4) (x y : ℝ), OMA.S_mo_243588.value c x y =
          c 4 * x ^ 4 + c 3 * x ^ 3 * y + c 2 * x ^ 2 * y ^ 2 + c 1 * x * y ^ 3 + c 0 * y ^ 4 := by
        intro c x y
        simp [OMA.S_mo_243588.value, Fin.sum_univ_five]
        ring
      have h01 := hrel 0 1
      have h10 := hrel 1 0
      have h11 := hrel 1 1
      have h1m := hrel 1 (-1)
      have h21 := hrel 2 1
      simp only [hv] at h01 h10 h11 h1m h21
      have hb0 : b 0 = a 0 * s ^ 4 + a 1 * q * s ^ 3 + a 2 * q ^ 2 * s ^ 2 + a 3 * q ^ 3 * s
          + a 4 * q ^ 4 := by
        linear_combination h01
      have hb4 : b 4 = a 0 * r ^ 4 + a 1 * p * r ^ 3 + a 2 * p ^ 2 * r ^ 2 + a 3 * p ^ 3 * r
          + a 4 * p ^ 4 := by
        linear_combination h10
      have hb2 : b 2 = 6 * a 0 * r ^ 2 * s ^ 2 + a 1 * (3 * p * r * s ^ 2 + 3 * q * r ^ 2 * s)
          + a 2 * (p ^ 2 * s ^ 2 + 4 * p * q * r * s + q ^ 2 * r ^ 2)
          + a 3 * (3 * r * p * q ^ 2 + 3 * s * p ^ 2 * q) + 6 * a 4 * p ^ 2 * q ^ 2 := by
        linear_combination (1/2 : ℝ) * h11 + (1/2 : ℝ) * h1m - h01 - h10
      have hb3 : b 3 = 4 * a 0 * r ^ 3 * s + a 1 * (3 * p * r ^ 2 * s + q * r ^ 3)
          + a 2 * (2 * p ^ 2 * r * s + 2 * p * q * r ^ 2)
          + a 3 * (3 * r * p ^ 2 * q + s * p ^ 3) + 4 * a 4 * p ^ 3 * q := by
        linear_combination (1/6 : ℝ) * h21 + (1/2 : ℝ) * h01 - (1/2 : ℝ) * h11
          - (1/6 : ℝ) * h1m - 2 * h10
      have hb1 : b 1 = 4 * a 0 * r * s ^ 3 + a 1 * (p * s ^ 3 + 3 * q * r * s ^ 2)
          + a 2 * (2 * p * q * s ^ 2 + 2 * q ^ 2 * r * s)
          + a 3 * (r * q ^ 3 + 3 * s * p * q ^ 2) + 4 * a 4 * p * q ^ 3 := by
        linear_combination h11 - (1/3 : ℝ) * h1m - (1/6 : ℝ) * h21 - (1/2 : ℝ) * h01 + 2 * h10
      have hD2 : (p * s - q * r) ^ 2 = 1 := by
        rcases hdet with h | h
        · linear_combination (p * s - q * r + 1) * h
        · linear_combination (p * s - q * r - 1) * h
      have hD4 : (p * s - q * r) ^ 4 = 1 := by
        linear_combination ((p * s - q * r) ^ 2 + 1) * hD2
      have hD6 : (p * s - q * r) ^ 6 = 1 := by
        linear_combination ((p * s - q * r) ^ 4 + (p * s - q * r) ^ 2 + 1) * hD2
      cases i
      · show OMA.S_mo_243588.I b = OMA.S_mo_243588.I a
        simp only [OMA.S_mo_243588.I, hb0, hb1, hb2, hb3, hb4]
        linear_combination (12 * a 4 * a 0 - 3 * a 3 * a 1 + a 2 ^ 2) * hD4
      · show OMA.S_mo_243588.J b / 2 = OMA.S_mo_243588.J a / 2
        simp only [OMA.S_mo_243588.J, hb0, hb1, hb2, hb3, hb4]
        linear_combination ((72 * a 4 * a 2 * a 0 + 9 * a 3 * a 2 * a 1 - 27 * a 4 * a 1 ^ 2
          - 27 * a 0 * a 3 ^ 2 - 2 * a 2 ^ 3) / 2) * hD6
    · intro i t a
      cases i
      · show OMA.S_mo_243588.I (fun j => t * a j) = t ^ 2 * OMA.S_mo_243588.I a
        simp only [OMA.S_mo_243588.I]
        ring
      · show OMA.S_mo_243588.J (fun j => t * a j) / 2 = t ^ 3 * (OMA.S_mo_243588.J a / 2)
        simp only [OMA.S_mo_243588.J]
        ring
  · intro a
    unfold OMA.S_mo_243588.height
    have hF : |OMA.S_mo_243588.quartic false a| ^ 3 = |OMA.S_mo_243588.I a| ^ 3 := rfl
    have hT : |OMA.S_mo_243588.quartic true a| ^ 2 = OMA.S_mo_243588.J a ^ 2 / 4 := by
      show |OMA.S_mo_243588.J a / 2| ^ 2 = _
      rw [sq_abs]
      ring
    apply le_antisymm
    · refine Finset.sup'_le _ _ fun i _ => ?_
      cases i
      · exact le_max_of_le_left (le_of_eq hF)
      · exact le_max_of_le_right (le_of_eq hT)
    · refine max_le ?_ ?_
      · rw [← hF]
        exact Finset.le_sup' (fun i : Bool => |OMA.S_mo_243588.quartic i a| ^ (if i = true then 2 else 3))
          (Finset.mem_univ false)
      · rw [← hT]
        exact Finset.le_sup' (fun i : Bool => |OMA.S_mo_243588.quartic i a| ^ (if i = true then 2 else 3))
          (Finset.mem_univ true)
