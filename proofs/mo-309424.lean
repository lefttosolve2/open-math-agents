import OMAStatements.S_mo_309424
open scoped BigOperators Classical
open OMA.S_mo_309424
namespace OMAAux_S_mo_309424

theorem main_aux : ∀ {I J : Type*} [Fintype I] [Fintype J]
    (p : I → J → ℝ) (hp : ∀ i j, 0 ≤ p i j)
    (ht : ∑ j, ∑ i, p i j = 1),
    let r : I → ℝ := fun i => ∑ j, p i j
    let c : J → ℝ := fun j => ∑ i, p i j
    let q : I × J → ℝ := fun a => r a.1 * c a.2
    let S := {a : I × J // 0 < q a}
    let chi : ℝ := ∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val
    let embed : (S → ℝ) → EuclideanSpace ℝ S :=
      fun f => WithLp.toLp 2 (fun a => Real.sqrt (q a.val) * f a)
    chi = dist (embed (fun a => p a.val.1 a.val.2 / q a.val)) (embed (fun _ => 1)) ^ 2 ∧
    (chi = 0 ↔ ∀ i j, p i j = r i * c j) ∧
    (chi = 0 ↔ ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      ∀ i j, p i j = c j * v i) ∧
    (∀ l u : ℝ, 0 < l → 0 < u → (∀ a : S, l ≤ q a.val ∧ q a.val ≤ u) →
      (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / u ≤ chi ∧
      chi ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / l)  := by
  intro I J _ _ p hp ht r c q S chi embed
  have hr : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg (fun j _ => hp i j)
  have hc : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg (fun i _ => hp i j)
  have hq : ∀ a, 0 ≤ q a := fun a => mul_nonneg (hr _) (hc _)
  have hzero : ∀ i j, q (i,j) = 0 → p i j = 0 := by
    intro i j h
    rcases mul_eq_zero.mp h with h | h
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hp i j)).mp h j (Finset.mem_univ _)
    · exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hp i j)).mp h i (Finset.mem_univ _)
  have h2 : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    have h3 : chi = 0 ↔ ∀ a : S, p a.val.1 a.val.2 = q a.val := by
      change (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) = 0 ↔ _
      rw [Finset.sum_eq_zero_iff_of_nonneg (fun a _ => div_nonneg (sq_nonneg _) (hq _))]
      constructor
      · intro h a
        have := h a (Finset.mem_univ _)
        rcases div_eq_zero_iff.mp this with h' | h'
        · exact sub_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp h')
        · exact absurd h' a.2.ne'
      · intro h a _
        simp [h a]
    rw [h3]
    constructor
    · intro h i j
      rcases eq_or_lt_of_le (hq (i,j)) with h0 | h0
      · rw [hzero i j h0.symm]; exact h0
      · exact h ⟨(i,j), h0⟩
    · intro h a
      exact h _ _
  refine ⟨?_, h2, ?_, ?_⟩
  · rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    have ha : 0 < q a.val := a.2
    show _ = dist (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val)) (Real.sqrt (q a.val) * 1) ^ 2
    rw [Real.dist_eq, sq_abs, ← mul_sub, mul_pow, Real.sq_sqrt ha.le]
    field_simp
  · constructor
    · intro h
      refine ⟨r, hr, ?_, fun i j => ?_⟩
      · exact (Finset.sum_comm.trans ht)
      · rw [h2.mp h i j, mul_comm]
    · rintro ⟨v, _, hv1, hv⟩
      rw [h2]
      have hcs : ∑ j, c j = 1 := ht
      have hrv : ∀ i, r i = v i := by
        intro i
        change ∑ j, p i j = v i
        simp only [hv i]
        rw [← Finset.sum_mul, hcs, one_mul]
      intro i j
      rw [hv i j, hrv i, mul_comm]
  · intro l u hl _ hb
    change (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / u ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val)
      ∧ (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2 / q a.val) ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val)^2) / l
    rw [Finset.sum_div, Finset.sum_div]
    constructor
    · exact Finset.sum_le_sum (fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) a.2 (hb a).2)
    · exact Finset.sum_le_sum (fun a _ => div_le_div_of_nonneg_left (sq_nonneg _) hl (hb a).1)
end OMAAux_S_mo_309424

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by exact @OMAAux_S_mo_309424.main_aux
