import OMAStatements.S_arxiv_2608_16737
import Mathlib

-- Induction on the multiset of values: e_{k+1}(a, s) = e_{k+1}(s) + a e_k(s). With m the mean of
-- s (h values) and M = (a + h m)/(h + 1), the tangent bound M^{k+1} ≥ m^{k+1} + (k+1) m^k (M - m)
-- (Bernoulli) and C(h+1,k+1)(k+1) = (h+1) C(h,k), C(h+1,k+1) = C(h,k) + C(h,k+1) give
-- C(h,k+1) m^{k+1} + a C(h,k) m^k ≤ C(h+1,k+1) M^{k+1}.

namespace OMA.Proof_arxiv_2608_16737

theorem tangent (m M : ℝ) (hm : 0 ≤ m) (hM : 0 ≤ M) (k : ℕ) :
    m ^ (k + 1) + (k + 1) * m ^ k * (M - m) ≤ M ^ (k + 1) := by
  rcases hm.eq_or_lt with h0 | hpos
  · subst h0
    rcases k with _ | k
    · simp
    · simp; positivity
  · have hb := one_add_mul_le_pow (a := (M - m) / m) (by
      have : -1 ≤ (M - m) / m := by
        rw [le_div_iff₀ hpos]; linarith
      linarith) (k + 1)
    have e : 1 + (M - m) / m = M / m := by field_simp; ring
    rw [e, div_pow] at hb
    rw [le_div_iff₀ (by positivity)] at hb
    have : (1 + ((k + 1 : ℕ) : ℝ) * ((M - m) / m)) * m ^ (k + 1) =
        m ^ (k + 1) + (k + 1) * m ^ k * (M - m) := by
      field_simp; push_cast; ring
    linarith

theorem esymm_cons (a : ℝ) (s : Multiset ℝ) (k : ℕ) :
    (a ::ₘ s).esymm (k + 1) = s.esymm (k + 1) + a * s.esymm k := by
  simp only [Multiset.esymm, Multiset.powersetCard_cons, Multiset.map_add, Multiset.sum_add,
    Multiset.map_map, Function.comp_def, Multiset.prod_cons, Multiset.sum_map_mul_left]

theorem e0s (k : ℕ) : (0 : Multiset ℝ).esymm (k + 1) = 0 := by
  rw [Multiset.esymm, Multiset.powersetCard_eq_empty (k + 1) (by simp)]
  simp

theorem e00 : (0 : Multiset ℝ).esymm 0 = 1 := by
  simp [Multiset.esymm]

theorem ms (s : Multiset ℝ) (hs : ∀ x ∈ s, 0 ≤ x) : ∀ k : ℕ,
    s.esymm k ≤ ((Multiset.card s).choose k : ℝ) * (s.sum / Multiset.card s) ^ k := by
  induction s using Multiset.induction_on with
  | empty =>
    intro k
    rcases k with _ | k
    · simp [e00]
    · simp [e0s]
  | cons a s ih =>
    intro k
    have ha : 0 ≤ a := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, 0 ≤ x := fun x hx => hs x (Multiset.mem_cons_of_mem hx)
    have ih' := ih hs'
    rcases k with _ | k
    · simp [Multiset.esymm]
    rw [esymm_cons, Multiset.card_cons, Multiset.sum_cons]
    set h := Multiset.card s with hh
    have hsum0 : 0 ≤ s.sum := Multiset.sum_nonneg hs'
    have i1 := ih' (k + 1)
    have i0 := ih' k
    have he0 : 0 ≤ s.esymm k := by
      unfold Multiset.esymm
      exact Multiset.sum_nonneg (fun x hx => by
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.1 hx
        exact Multiset.prod_nonneg (fun y hy =>
          hs' y (Multiset.mem_of_le (Multiset.mem_powersetCard.1 ht).1 hy)))
    rcases Nat.eq_zero_or_pos h with h0 | hpos
    · have hs0 : s = 0 := Multiset.card_eq_zero.1 h0.symm.symm
      subst hs0
      rcases k with _ | k
      · simp [e00, e0s, hh]
      · simp only [e0s, mul_zero, add_zero]
        positivity
    · set m := s.sum / h with hm
      have hhR : (0 : ℝ) < h := by exact_mod_cast hpos
      have hm0 : 0 ≤ m := div_nonneg hsum0 hhR.le
      have hsumm : s.sum = h * m := by rw [hm]; field_simp
      set M := (a + s.sum) / ((h + 1 : ℕ) : ℝ) with hM
      have hM0 : 0 ≤ M := by positivity
      have hMm : M - m = (a - m) / (h + 1) := by
        rw [hM, hsumm]; push_cast; field_simp; ring
      have t := tangent m M hm0 hM0 k
      set c := ((h + 1).choose (k + 1) : ℝ)
      set c0 := (h.choose k : ℝ)
      set c1 := (h.choose (k + 1) : ℝ)
      have hc0 : 0 ≤ c0 := by positivity
      have hc : 0 ≤ c := by positivity
      have pascal : c = c0 + c1 := by
        simp only [c, c0, c1]; rw [Nat.choose_succ_succ']; push_cast; ring
      have hk : c * (k + 1) = (h + 1) * c0 := by
        simp only [c, c0]
        have := Nat.add_one_mul_choose_eq h k
        exact_mod_cast this.symm
      have goal : c1 * m ^ (k + 1) + a * (c0 * m ^ k) ≤ c * M ^ (k + 1) := by
        have h1 : c * (m ^ (k + 1) + (k + 1) * m ^ k * (M - m)) ≤ c * M ^ (k + 1) :=
          mul_le_mul_of_nonneg_left t hc
        have h2 : c * ((k + 1) * m ^ k * (M - m)) = c0 * m ^ k * (a - m) := by
          rw [hMm]
          have : c * (k + 1) = (h + 1) * c0 := hk
          field_simp
          linear_combination (m ^ k * (a - m)) * this
        have h3 : c * m ^ (k + 1) + c0 * m ^ k * (a - m) ≤ c * M ^ (k + 1) := by
          rw [← h2, ← mul_add]; exact h1
        have h4 : c * m ^ (k + 1) + c0 * m ^ k * (a - m) = c1 * m ^ (k + 1) + a * (c0 * m ^ k) := by
          rw [pascal, pow_succ]; ring
        linarith
      calc s.esymm (k + 1) + a * s.esymm k
          ≤ c1 * m ^ (k + 1) + a * (c0 * m ^ k) := by
            gcongr
      _ ≤ c * M ^ (k + 1) := goal
      _ = _ := by simp only [c, M, hh] <;> push_cast <;> ring_nf

theorem main_proof : ∀ (h : ℕ) (b : Fin h → ℝ), (∀ i, 0 ≤ b i) → ∀ k : ℕ,
    ∑ T ∈ Finset.univ.powersetCard k, ∏ i ∈ T, b i ≤ (h.choose k : ℝ) * ((∑ i, b i) / h) ^ k := by
  intro h b hb k
  have := ms (Finset.univ.val.map b) (fun x hx => by
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx; exact hb i) k
  rw [Finset.esymm_map_val, Multiset.card_map, Finset.card_val, Finset.card_univ,
    Fintype.card_fin] at this
  exact this

end OMA.Proof_arxiv_2608_16737

open OMA.Proof_arxiv_2608_16737 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2608_16737.main := main_proof
