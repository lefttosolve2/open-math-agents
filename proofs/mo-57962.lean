import OMAStatements.S_mo_57962
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_57962.main := by
  intro a b c d ha hb hc hd
  have han := ha.ne'
  have hbn := hb.ne'
  have hcn := hc.ne'
  have hdn := hd.ne'
  have hq : 0 < b * c / (d * a) := by positivity
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt (b * c / (d * a)) := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := by rw [hs]; exact Real.sqrt_pos.mpr hq
  have hs2 : s ^ 2 = b * c / (d * a) := by rw [hs]; exact Real.sq_sqrt hq.le
  have hs2' : s ^ 2 * (d * a) = b * c := by rw [hs2]; field_simp
  have h1s : (0 : ℝ) < 1 + s := by linarith
  have h1sn := h1s.ne'
  constructor
  · obtain ⟨x0, hx0⟩ : ∃ x0, x0 = 1 / (2 * (1 + s)) := ⟨_, rfl⟩
    have hx0pos : 0 < x0 := by rw [hx0]; exact div_pos one_pos (by linarith)
    have hx : x0 * (1 + s) = 1 / 2 := by rw [hx0]; field_simp
    have hx0n := hx0pos.ne'
    refine ⟨1, (s * x0) * a / (x0 * c), x0 / a, (s * x0) / b, one_pos,
      div_pos (mul_pos (mul_pos hs0 hx0pos) ha) (mul_pos hx0pos hc), div_pos hx0pos ha,
      div_pos (mul_pos hs0 hx0pos) hb, ?_, ?_, ?_, ?_⟩
    all_goals
      have e1 : 1 * (x0 / a) * a = x0 := by field_simp
      have e2 : 1 * (s * x0 / b) * b = s * x0 := by field_simp
      have e3 : s * x0 * a / (x0 * c) * (x0 / a) * c = s * x0 := by field_simp
      have e4 : s * x0 * a / (x0 * c) * (s * x0 / b) * d = x0 := by
        rw [div_mul_div_comm, div_mul_eq_mul_div, div_eq_iff (mul_pos (mul_pos hx0pos hc) hb).ne']
        linear_combination x0 ^ 2 * hs2'
      first
        | (rw [e1, e2]; linarith)
        | (rw [e3, e4]; linarith)
        | (rw [e1, e3]; linarith)
        | (rw [e2, e4]; linarith)
  · intro l m α β hl hm hα hβ hB
    obtain ⟨h1, h2, h3, h4⟩ := hB
    have hYZ : l * β * b = m * α * c := by linarith
    have hXW : l * α * a = m * β * d := by linarith
    refine ⟨?_, hYZ, hXW⟩
    have key : (l * α * a) * (l * α * a) * (b * c) = (l * β * b) * (l * β * b) * (d * a) := by
      have : (l * α * a) * (m * β * d) * (b * c) = (l * β * b) * (m * α * c) * (d * a) := by ring
      rw [← hXW, ← hYZ] at this
      exact this
    have hXp : 0 < l * α * a := by positivity
    have hYp : 0 < l * β * b := by positivity
    generalize l * α * a = X at key h1 hXp ⊢
    generalize l * β * b = Y at key h1 hYp
    have h5 : Y ^ 2 * (d * a) = (s * X) ^ 2 * (d * a) := by linear_combination -key - X ^ 2 * hs2'
    have h6 : Y ^ 2 = (s * X) ^ 2 := mul_right_cancel₀ (mul_pos hd ha).ne' h5
    have hsX : 0 < s * X := mul_pos hs0 hXp
    have hYs : Y = s * X := by
      first
        | exact (pow_left_inj₀ hYp.le hsX.le two_ne_zero).mp h6
        | nlinarith [h6, hsX, hYp]
    rw [hYs] at h1
    rw [eq_div_iff (by linarith)]
    linear_combination 2 * h1
