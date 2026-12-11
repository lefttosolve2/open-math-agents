import OMAStatements.S_mo_266359
import Mathlib.Tactic

namespace OMA.P_mo_266359

open OMA.S_mo_266359

lemma part1 : ∀ x y z w, X x y z w ↔ y * w = x ^ 2 ∧ (z = y ∨ z = -y) := by
  intro x y z w
  unfold X
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h : (z - y) * (z + y) = 0 := by linear_combination h2
    rcases mul_eq_zero.mp h with hsub | hadd
    · left; exact sub_eq_zero.mp hsub
    · right; exact eq_neg_of_add_eq_zero_left hadd
  · rintro ⟨h1, h2 | h2⟩
    · exact ⟨h1, by rw [h2]⟩
    · exact ⟨h1, by rw [h2]; ring⟩

lemma part2 : ∀ x y z w, X x y z w → (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0 ∨ w ≠ 0) →
    (dependent x y z w ↔ x = 0 ∧ y = 0 ∧ z = 0 ∧ w ≠ 0) := by
  intro x y z w hX hne
  constructor
  · rintro ⟨a, b, hab, h1, h2, h3, h4⟩
    have hx : x = 0 := by
      by_contra hx0
      have ha : a = 0 := by
        have : a * (-2 * x) = 0 := h1
        rcases mul_eq_zero.mp this with ha | h2x
        · exact ha
        · exfalso; apply hx0
          have : (-2 : ℂ) ≠ 0 := by norm_num
          exact (mul_eq_zero.mp h2x).resolve_left this
      have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      rw [ha, zero_mul, zero_add] at h2
      have hy : y = 0 := by
        rcases mul_eq_zero.mp h2 with hb0 | h2y
        · exact absurd hb0 hb
        · exact (mul_eq_zero.mp h2y).resolve_left (by norm_num)
      have hx2 : x ^ 2 = 0 := by rw [← hX.1, hy, zero_mul]
      exact hx0 (eq_zero_of_pow_eq_zero hx2)
    have hy : y = 0 := by
      by_contra hy0
      have ha : a = 0 := (mul_eq_zero.mp h4).resolve_right hy0
      have hb : b ≠ 0 := hab.resolve_left (not_not.mpr ha)
      rw [ha, zero_mul, zero_add] at h2
      rcases mul_eq_zero.mp h2 with hb0 | h2y
      · exact absurd hb0 hb
      · exact hy0 ((mul_eq_zero.mp h2y).resolve_left (by norm_num))
    have hz : z = 0 := by
      have hz2 : z ^ 2 = 0 := by rw [hX.2, hy]; ring
      exact eq_zero_of_pow_eq_zero hz2
    have hw : w ≠ 0 := by
      rcases hne with h | h | h | h
      · exact absurd hx h
      · exact absurd hy h
      · exact absurd hz h
      · exact h
    exact ⟨hx, hy, hz, hw⟩
  · rintro ⟨rfl, rfl, rfl, _⟩
    exact ⟨0, 1, Or.inr one_ne_zero, by ring, by ring, by ring, by ring⟩

lemma part3 : closure offExceptional = {p : P | p.2.1 = p.1 ∧ F p.1 p.2.2 = 0} := by
  let S : Set P := {p : P | p.2.1 = p.1 ∧ F p.1 p.2.2 = 0}
  have hS_closed : IsClosed S := by
    have h1 : IsClosed {p : P | p.2.1 = p.1} :=
      isClosed_eq (continuous_fst.comp continuous_snd) continuous_fst
    have h2 : IsClosed {p : P | F p.1 p.2.2 = 0} := by
      have hc : Continuous (fun p : P => F p.1 p.2.2) := by
        unfold F
        exact ((continuous_snd.comp continuous_snd).pow 2).sub (continuous_fst.pow 2)
      exact isClosed_eq hc continuous_const
    exact h1.inter h2
  have hsub : offExceptional ⊆ S := by
    rintro ⟨x, u, v⟩ ⟨hx, h1, h2⟩
    refine ⟨?_, ?_⟩
    · have : x * (u - x) = 0 := by linear_combination h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx)
    · have hu : u = x := by
        have : x * (u - x) = 0 := by linear_combination h1
        exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hx)
      have hsq : x ^ 2 * (v ^ 2 - x ^ 2) = 0 := by
        rw [hu] at h2
        linear_combination h2
      have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
      exact (mul_eq_zero.mp hsq).resolve_left hx2
  apply Set.Subset.antisymm (closure_minimal hsub hS_closed)
  rintro ⟨x, u, v⟩ ⟨hu, hF⟩
  change u = x at hu
  by_cases hx : x = 0
  · subst hx
    have hv : v = 0 := by
      unfold F at hF
      have : v ^ 2 = 0 := by linear_combination hF
      exact eq_zero_of_pow_eq_zero this
    subst hu; subst hv
    rw [mem_closure_iff_seq_limit]
    refine ⟨fun n : ℕ => (((n : ℂ) + 1)⁻¹, ((n : ℂ) + 1)⁻¹, ((n : ℂ) + 1)⁻¹), ?_, ?_⟩
    · intro n
      have hne : ((n : ℂ) + 1)⁻¹ ≠ 0 := by
        apply inv_ne_zero
        exact_mod_cast Nat.succ_ne_zero n
      refine ⟨hne, ?_, ?_⟩ <;> ring
    · have h0 : Filter.Tendsto (fun n : ℕ => (((n : ℂ) + 1)⁻¹ : ℂ)) Filter.atTop (nhds 0) := by
        have hr : Filter.Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ : ℝ)) Filter.atTop (nhds 0) := by
          simpa [one_div] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
        have hc : Filter.Tendsto (fun n : ℕ => ((↑(((n : ℝ) + 1)⁻¹)) : ℂ)) Filter.atTop (nhds (↑(0 : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.continuousAt.tendsto.comp hr
        simpa using hc
      exact h0.prodMk_nhds (h0.prodMk_nhds h0)
  · apply subset_closure
    refine ⟨hx, ?_, ?_⟩
    · rw [hu]; ring
    · rw [hu]
      unfold F at hF
      linear_combination x ^ 2 * hF

lemma main_proof : type_of% @OMA.S_mo_266359.main := by
  refine ⟨part1, part2, part3, ?_, ?_, ?_⟩
  · unfold F; ring
  · have hfun : (fun x : ℂ => F x 0) = fun x => -x ^ 2 := by ext x; simp [F]
    rw [hfun]
    exact ((hasDerivAt_pow 2 (0 : ℂ)).neg.deriv).trans (by norm_num)
  · have hfun : F 0 = fun v : ℂ => v ^ 2 := by ext v; simp [F]
    rw [hfun]
    exact ((hasDerivAt_pow 2 (0 : ℂ)).deriv).trans (by norm_num)

end OMA.P_mo_266359

theorem OMA.solution : type_of% @OMA.S_mo_266359.main :=
  OMA.P_mo_266359.main_proof
