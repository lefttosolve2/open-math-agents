import OMAStatements.S_mo_56814
import Mathlib

namespace OMA_Helpers

open OMA.S_mo_56814

private theorem coords (c s t : ℂ) :
    (c • phi s t) 0 - Complex.I * (c • phi s t) 1 = c * (2 * s ^ 2) ∧
    (c • phi s t) 2 = c * (2 * s * t) ∧
    -((c • phi s t) 0 + Complex.I * (c • phi s t) 1) = c * (2 * t ^ 2) := by
  simp [phi, Pi.smul_apply, smul_eq_mul]
  constructor
  · linear_combination -c * (s ^ 2 + t ^ 2) * Complex.I_sq
  · linear_combination -c * (s ^ 2 + t ^ 2) * Complex.I_sq

private theorem eq_of_coords {v w : Fin 3 → ℂ}
    (ha : v 0 - Complex.I * v 1 = w 0 - Complex.I * w 1)
    (hb : v 2 = w 2)
    (hc : -(v 0 + Complex.I * v 1) = -(w 0 + Complex.I * w 1)) :
    v = w := by
  funext j
  fin_cases j
  · change v 0 = w 0
    linear_combination (ha - hc) / 2
  · change v 1 = w 1
    linear_combination
      Complex.I * (ha + hc) / 2 + (v 1 - w 1) * Complex.I_sq
  · exact hb

end OMA_Helpers

open OMA.S_mo_56814 OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_56814.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y z h
    exact ⟨by nlinarith [sq_nonneg y, sq_nonneg z],
      by nlinarith [sq_nonneg x, sq_nonneg z],
      by nlinarith [sq_nonneg x, sq_nonneg y]⟩
  · intro s t h
    have hc := coords 1 s t
    rw [one_smul] at hc
    constructor
    · intro hz
      rw [hz] at hc
      rcases h with hs | ht
      · simpa [hs] using hc.1
      · simpa [ht] using hc.2.2
    · simp [phi]
      linear_combination (s ^ 2 + t ^ 2) ^ 2 * Complex.I_sq
  · intro v hv h
    let a := v 0 - Complex.I * v 1
    let b := v 2
    let k := -(v 0 + Complex.I * v 1)
    have hab : a * k = b ^ 2 := by
      dsimp [a, b, k]
      linear_combination (v 1) ^ 2 * Complex.I_sq - h
    by_cases ha : a = 0
    · have hb : b = 0 := by
        simpa [ha] using hab.symm
      have hk : k ≠ 0 := by
        intro hk
        exact hv (eq_of_coords (w := 0) (by simpa using ha)
          (by simpa using hb) (by simpa [k] using hk))
      refine ⟨0, 1, Or.inr one_ne_zero, k / 2, div_ne_zero hk (by norm_num), ?_⟩
      obtain ⟨e, f, g⟩ := coords (k / 2) 0 1
      apply eq_of_coords
      · rw [e]
        simpa using ha
      · rw [f]
        simpa using hb
      · change k = _
        rw [g]
        ring
    · refine ⟨1, b / a, Or.inl one_ne_zero, a / 2, div_ne_zero ha (by norm_num), ?_⟩
      obtain ⟨e, f, g⟩ := coords (a / 2) 1 (b / a)
      apply eq_of_coords
      · change a = _
        rw [e]
        ring
      · change b = _
        rw [f]
        field_simp
      · change k = _
        rw [g]
        have hk : k = b ^ 2 / a := (eq_div_iff ha).2 (by rw [mul_comm, hab])
        rw [hk]
        field_simp [ha]
  · intro s t s' t' h h'
    constructor
    · rintro ⟨c, hc, he⟩
      obtain ⟨e, f, g⟩ := coords c s t
      have he' := coords 1 s' t'
      rw [one_smul, he, e, f, g] at he'
      simp only [one_mul] at he'
      have hs2 : s' ^ 2 = c * s ^ 2 := by linear_combination -he'.1 / 2
      have hst : s' * t' = c * s * t := by linear_combination -he'.2.1 / 2
      by_cases hs : s = 0
      · have hs' : s' = 0 := by simpa [hs] using hs2
        have ht := h.resolve_left (fun hn => hn hs)
        have ht' := h'.resolve_left (fun hn => hn hs')
        refine ⟨t' / t, div_ne_zero ht' ht, by simp [hs, hs'], ?_⟩
        field_simp
      · have hs' : s' ≠ 0 := by
          intro hz
          simp [hz, hc, hs] at hs2
        have hcross : s * t' - t * s' = 0 := by
          apply (mul_eq_zero.mp (_ : s' * (s * t' - t * s') = 0)).resolve_left hs'
          linear_combination s * hst - t * hs2
        refine ⟨s' / s, div_ne_zero hs' hs, by field_simp, ?_⟩
        field_simp
        linear_combination hcross
    · rintro ⟨d, hd, rfl, rfl⟩
      refine ⟨d ^ 2, pow_ne_zero _ hd, ?_⟩
      funext j
      fin_cases j <;> simp [phi, Pi.smul_apply, smul_eq_mul] <;> ring
