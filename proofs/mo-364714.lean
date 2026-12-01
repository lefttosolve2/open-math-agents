import OMAStatements.S_mo_364714

/-!
Take `q = 0`, `x = (0, u, 0)` and `y = (0, -u, 0)` for a unit vector `u` with `e i ⬝ u ≠ 0` for all
`i`; both satisfy every equation and `x ≠ y`. Such `u` is a normalized moment vector
`(1, t, t²)` with `t ∈ {0, …, 6}`: a nonzero `e i` is orthogonal to at most two moment vectors
(three distinct ones are linearly independent), so three `e i` exclude at most six values of `t`.
-/

namespace OMA.P364714

open OMA.S_mo_364714

def w (t : ℕ) : Vec := ![1, (t : ℝ), (t : ℝ) ^ 2]

theorem dot_w (e : Vec) (t : ℕ) : dotProduct e (w t) = e 0 + e 1 * t + e 2 * (t : ℝ) ^ 2 := by
  simp [w, dotProduct, Fin.sum_univ_three]

theorem vander (a b c s t r : ℝ) (hst : s ≠ t) (htr : t ≠ r) (hsr : s ≠ r)
    (h1 : a + b * s + c * s ^ 2 = 0) (h2 : a + b * t + c * t ^ 2 = 0)
    (h3 : a + b * r + c * r ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have e1 : b + c * (s + t) = 0 := by
    have : (s - t) * (b + c * (s + t)) = 0 := by linear_combination h1 - h2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hst)
  have e2 : b + c * (t + r) = 0 := by
    have : (t - r) * (b + c * (t + r)) = 0 := by linear_combination h2 - h3
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 htr)
  have hc : c = 0 := by
    have : (s - r) * c = 0 := by linear_combination e1 - e2
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hsr)
  have hb : b = 0 := by rw [hc] at e1; linarith
  refine ⟨?_, hb, hc⟩
  rw [hb, hc] at h1; linarith

theorem exists_t (e : Fin 3 → Vec) (he : ∀ i, dotProduct (e i) (e i) = 1) :
    ∃ t : ℕ, ∀ i, dotProduct (e i) (w t) ≠ 0 := by
  classical
  by_contra hcon
  push Not at hcon
  choose f hf using hcon
  have hmaps : ∀ t ∈ Finset.range 7, f t ∈ (Finset.univ : Finset (Fin 3)) :=
    fun t _ => Finset.mem_univ _
  obtain ⟨i, -, hi⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hmaps
    (n := 2) (by simp)
  obtain ⟨s, hs, t, ht, r, hr, hst, hsr, htr⟩ := Finset.two_lt_card.1 hi
  simp only [Finset.mem_filter] at hs ht hr
  have k1 := hf s; rw [hs.2, dot_w] at k1
  have k2 := hf t; rw [ht.2, dot_w] at k2
  have k3 := hf r; rw [hr.2, dot_w] at k3
  obtain ⟨a0, a1, a2⟩ := vander _ _ _ (s : ℝ) t r (by exact_mod_cast hst) (by exact_mod_cast htr)
    (by exact_mod_cast hsr) k1 k2 k3
  have := he i
  simp [dotProduct, Fin.sum_univ_three, a0, a1, a2] at this

end OMA.P364714

open OMA.S_mo_364714 OMA.P364714 in
theorem OMA.solution : type_of% @OMA.S_mo_364714.main := by
  intro e he
  obtain ⟨t, ht⟩ := exists_t e he
  set W := w t
  have hWW : 0 < dotProduct W W := by
    have : dotProduct W W = 1 + (t : ℝ) ^ 2 + ((t : ℝ) ^ 2) ^ 2 := by
      simp [W, w, dotProduct, Fin.sum_univ_three]; ring
    rw [this]; positivity
  set c := 1 / Real.sqrt (dotProduct W W)
  have hc : c ≠ 0 := by positivity
  set u := c • W
  have huu : dotProduct u u = 1 := by
    simp only [u, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    rw [← mul_assoc, show c * c = 1 / dotProduct W W by
      rw [show c * c = 1 / (Real.sqrt (dotProduct W W) * Real.sqrt (dotProduct W W)) by
        simp only [c]; field_simp]
      rw [Real.mul_self_sqrt hWW.le]]
    field_simp
  have heu : ∀ i, dotProduct (e i) u ≠ 0 := by
    intro i
    simp only [u, dotProduct_smul, smul_eq_mul]
    exact mul_ne_zero hc (ht i)
  refine ⟨0, (0, u, 0), (0, -u, 0), ?_, ?_, ?_⟩
  · intro h
    have h2 : u = -u := congrArg (fun z => z.2.1) h
    have : dotProduct u u = 0 := by
      have h3 : dotProduct u u = dotProduct u (-u) := by rw [← h2]
      rw [dotProduct_neg] at h3
      linarith
    rw [huu] at this; norm_num at this
  · refine ⟨by simp, huu, fun i => ⟨heu i, by simp⟩⟩
  · refine ⟨by simp, by simp [huu], fun i => ⟨by simpa using heu i, by simp⟩⟩
