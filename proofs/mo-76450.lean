import OMAStatements.S_mo_76450
import Mathlib

/-!
Since p^k divides s - t r, we have s - t r = u p^k, so the real number inside the ceiling is u / t.
The ceiling of u / t is the unique m with u ≤ m t < u + t, which (u + (-u) % t) / t satisfies.
When |s| < p^k and t does not divide s, one checks -t < u ≤ 0, so the ceiling is 0.
-/

theorem OMA.solution : type_of% @OMA.S_mo_76450.main := by
  intro p k s t r hp _ _ ht hr hrk hdvd u C
  have hu : s - t * r = u * (p : ℤ) ^ k := (Int.ediv_mul_cancel hdvd).symm
  have hC0 : C = ⌈(((s : ℝ) / (t : ℝ) - (r : ℝ)) / ((p : ℝ) ^ k))⌉ := rfl
  clear_value u C
  have hP : (0 : ℤ) < (p : ℤ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have hpk : (0 : ℝ) < (p : ℝ) ^ k := pow_pos (by exact_mod_cast hp.pos) k
  have htR : (0 : ℝ) < t := by exact_mod_cast ht
  have hur : (s : ℝ) - t * r = u * (p : ℝ) ^ k := by exact_mod_cast hu
  have hx : ((s : ℝ) / t - r) / (p : ℝ) ^ k = (u : ℝ) / t := by
    rw [eq_div_iff htR.ne']
    linear_combination ((s : ℝ) * ((p : ℝ) ^ k)⁻¹) * (mul_inv_cancel₀ htR.ne')
      + ((p : ℝ) ^ k)⁻¹ * hur + (u : ℝ) * (mul_inv_cancel₀ hpk.ne')
  have hC : C = ⌈(u : ℝ) / t⌉ := by rw [hC0, hx]
  have hceil : ∀ m : ℤ, u ≤ m * t → m * t < u + t → ⌈(u : ℝ) / t⌉ = m := by
    intro m h1 h2
    rw [Int.ceil_eq_iff]
    constructor
    · rw [lt_div_iff₀ htR]
      have h3 : ((m * t : ℤ) : ℝ) < ((u + t : ℤ) : ℝ) := by exact_mod_cast h2
      push_cast at h3
      linarith
    · rw [div_le_iff₀ htR]
      exact_mod_cast h1
  rw [hC]
  constructor
  · have he : (-u) % t = -u - t * ((-u) / t) := Int.emod_def _ _
    have hd : t ∣ u + (-u) % t := ⟨-((-u) / t), by rw [he]; ring⟩
    have hm : (u + (-u) % t) / t * t = u + (-u) % t := Int.ediv_mul_cancel hd
    have h0 : 0 ≤ (-u) % t := Int.emod_nonneg _ ht.ne'
    have h1 : (-u) % t < t := Int.emod_lt_of_pos _ ht
    apply hceil <;> linarith
  · intro hs hts
    obtain ⟨hs1, hs2⟩ := abs_lt.mp hs
    have htr : 0 < t * r := mul_pos ht hr
    have htr2 : t * r ≤ t * (p : ℤ) ^ k := mul_le_mul_of_nonneg_left hrk ht.le
    have hu1 : u < 1 := by
      by_contra h
      rw [not_lt] at h
      have := mul_le_mul_of_nonneg_right h hP.le
      linarith
    have hu2 : 0 < u + t + 1 := by
      by_contra h
      rw [not_lt] at h
      nlinarith
    have hu3 : u ≠ -t := by
      intro heq
      exact hts ⟨r - (p : ℤ) ^ k, by linear_combination hu + (p : ℤ) ^ k * heq⟩
    have hu4 : -t < u := by omega
    apply hceil <;> linarith
