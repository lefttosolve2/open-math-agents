import OMAStatements.S_mo_375339
import Mathlib

theorem OMA.mo375339_tau_image (s t : ℝ) (hs : s ≠ 0) : OMA.S_mo_375339.tau s t '' OMA.S_mo_375339.P = OMA.S_mo_375339.P := by
  ext q
  constructor
  · rintro ⟨p, hp, rfl⟩
    simp only [OMA.S_mo_375339.P, Set.mem_setOf_eq, OMA.S_mo_375339.tau] at hp ⊢
    rw [hp]; ring
  · intro hq
    simp only [OMA.S_mo_375339.P, Set.mem_setOf_eq] at hq
    refine ⟨((q.1 - t) / s, ((q.1 - t) / s) ^ 2), by simp [OMA.S_mo_375339.P], ?_⟩
    simp only [OMA.S_mo_375339.tau]
    ext
    · simp only; field_simp; ring
    · simp only; rw [hq]; field_simp; ring

theorem OMA.solution : type_of% @OMA.S_mo_375339.main := by
  refine ⟨fun a b c d e f hdet => ⟨fun himg => ?_, fun ⟨s, t, hs, hA⟩ => ?_⟩, fun s t s' t' => ?_⟩
  · have h : ∀ x : ℝ, c * x + d * x ^ 2 + f = (a * x + b * x ^ 2 + e) ^ 2 := by
      intro x
      have hmem : OMA.S_mo_375339.aff a b c d e f (x, x ^ 2) ∈ OMA.S_mo_375339.P := by
        rw [← himg]; exact ⟨(x, x ^ 2), by simp [OMA.S_mo_375339.P], rfl⟩
      simpa [OMA.S_mo_375339.P, OMA.S_mo_375339.aff] using hmem
    have h0 := h 0
    have h1 := h 1
    have hm1 := h (-1)
    have h2 := h 2
    have hm2 := h (-2)
    have hb2 : b ^ 2 = 0 := by
      linear_combination (-(1 : ℝ) / 24) * (h2 - 4 * h1 + 6 * h0 - 4 * hm1 + hm2)
    have hb : b = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hb2
    subst hb
    have hf : f = e ^ 2 := by linear_combination h0
    have hd : d = a ^ 2 := by linear_combination (h1 + hm1) / 2 - h0
    have hc : c = 2 * a * e := by linear_combination (h1 - hm1) / 2
    have ha : a ≠ 0 := by
      intro ha0; apply hdet; rw [ha0]; ring
    refine ⟨a, e, ha, ?_⟩
    funext p
    simp only [OMA.S_mo_375339.aff, OMA.S_mo_375339.tau, hf, hd, hc]
    ext <;> simp only <;> ring
  · rw [hA]; exact OMA.mo375339_tau_image s t hs
  · funext p
    simp only [Function.comp, OMA.S_mo_375339.tau]
    ext <;> simp only <;> ring
