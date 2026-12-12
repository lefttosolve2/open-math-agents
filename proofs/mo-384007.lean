import OMAStatements.S_mo_384007
import Mathlib
-- Credit: @pankajarm

namespace OMA.S_mo_384007

theorem pb_eq (n : ℕ) : pluckerBound n = n * (n - 1) := rfl

theorem pb_add (a b : ℕ) : pluckerBound a + pluckerBound b ≤ pluckerBound (a + b) := by
  rw [pb_eq, pb_eq, pb_eq]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  simp only [Nat.add_sub_cancel, show a' + 1 + (b' + 1) - 1 = a' + b' + 1 by omega]
  nlinarith

theorem pb_mono {a b : ℕ} (h : a ≤ b) : pluckerBound a ≤ pluckerBound b := by
  rw [pb_eq, pb_eq]
  exact Nat.mul_le_mul h (by omega)

theorem pb_list (ds : List ℕ) : (ds.map pluckerBound).sum ≤ pluckerBound ds.sum := by
  induction ds with
  | nil => simp [pb_eq]
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact le_trans (Nat.add_le_add_left ih _) (pb_add _ _)

theorem quad_iff {K : Type*} [Field K] (h2 : (2 : K) ≠ 0) (b00 b01 b11 : K) :
    quadricHurwitz b00 b01 b11 = 0 ↔
      ∃ u v : K, (u ≠ 0 ∨ v ≠ 0) ∧
        2 * (b00 * u + b01 * v) = 0 ∧ 2 * (b01 * u + b11 * v) = 0 := by
  have e : quadricHurwitz b00 b01 b11 = 4 * (b01 * b01 - b00 * b11) := by
    simp only [quadricHurwitz, binQuadDisc, quadricRestrict]; ring
  have h4 : (4 : K) ≠ 0 := by
    have : (4 : K) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2 h2
  rw [e, mul_eq_zero, or_iff_right h4, sub_eq_zero]
  simp only [mul_eq_zero, or_iff_right h2]
  constructor
  · intro hd
    by_cases hb : b01 = 0 ∧ b00 = 0
    · refine ⟨1, 0, Or.inl one_ne_zero, ?_, ?_⟩
      · rw [hb.1, hb.2]; ring
      · rw [hb.1]
        have : b00 * b11 = 0 := by rw [← hd, hb.1]; ring
        ring
    · refine ⟨b01, -b00, ?_, ?_, ?_⟩
      · by_contra hc; push Not at hc; exact hb ⟨hc.1, by simpa using hc.2⟩
      · ring
      · rw [mul_comm b01 b01, hd]; ring
  · rintro ⟨u, v, huv, h1, h2'⟩
    by_contra hd
    have hd' : b01 * b01 - b00 * b11 ≠ 0 := sub_ne_zero.mpr hd
    have hu : u * (b01 * b01 - b00 * b11) = 0 := by
      linear_combination b01 * h2' - b11 * h1
    have hv : v * (b01 * b01 - b00 * b11) = 0 := by
      linear_combination b01 * h1 - b00 * h2'
    rcases huv with hu0 | hv0
    · exact hu0 ((mul_eq_zero.mp hu).resolve_right hd')
    · exact hv0 ((mul_eq_zero.mp hv).resolve_right hd')

theorem fermat_part {K : Type*} [Field K] (p : ℕ) [hp : Fact (Nat.Prime p)] [CharP K p]
    (x y z : K) :
    fermatGrad p x y z = (x ^ p, y ^ p, z ^ p) ∧
      (fermatForm p x y z = 0 → fermatForm p (x ^ p) (y ^ p) (z ^ p) = 0) ∧
      p + 1 < pluckerBound (p + 1) := by
  have h1 : ((p + 1 : ℕ) : K) = 1 := by
    push_cast; rw [CharP.cast_eq_zero, zero_add]
  refine ⟨?_, ?_, ?_⟩
  · simp only [fermatGrad, h1, one_mul]
  · intro h
    have e : fermatForm p (x ^ p) (y ^ p) (z ^ p) = (fermatForm p x y z) ^ p := by
      simp only [fermatForm]
      rw [add_pow_char, add_pow_char, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul,
        ← pow_mul, ← pow_mul, mul_comm p (p + 1)]
    rw [e, h, zero_pow hp.out.ne_zero]
  · have := hp.out.two_le
    rw [pb_eq, Nat.add_sub_cancel]
    nlinarith

end OMA.S_mo_384007

theorem OMA.solution : type_of% @OMA.S_mo_384007.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro R _ α β γ δ b00 b01 b11
    simp only [OMA.S_mo_384007.gl2ActSym2, OMA.S_mo_384007.quadricHurwitz,
      OMA.S_mo_384007.binQuadDisc, OMA.S_mo_384007.quadricRestrict]
    ring
  · intro K _ h2 b00 b01 b11
    exact OMA.S_mo_384007.quad_iff h2 b00 b01 b11
  · intro K _ α β γ δ f
    simp only [OMA.S_mo_384007.gl2ActCubic, OMA.S_mo_384007.binCubicDisc]
    ring
  · intro R _ p q r s
    simp only [OMA.S_mo_384007.cubicWithDoubleRoot, OMA.S_mo_384007.binCubicDisc]
    ring
  · intro δ g h1 h2
    rw [OMA.S_mo_384007.pb_eq]
    obtain ⟨d, rfl⟩ : ∃ d, δ = d + 1 := ⟨δ - 1, by omega⟩
    rcases d with _ | d
    · simp at h2 ⊢; omega
    · simp only [show d + 1 + 1 - 1 = d + 1 by omega, show d + 1 + 1 - 2 = d by omega] at h2 ⊢
      rw [show 2 * (d + 1 + 1) + 2 * g - 2 = 2 * (d + 1) + 2 * g by omega]
      nlinarith
  · exact OMA.S_mo_384007.pb_list
  · intro r d δ h
    have := OMA.S_mo_384007.pb_mono h
    refine ⟨this, ?_⟩
    unfold OMA.S_mo_384007.bertiniMatrixDegreeBound
    exact Nat.mul_le_mul_left _ this
  · intro K _ p _ _ x y z
    exact OMA.S_mo_384007.fermat_part p x y z
