import OMAStatements.S_mo_124968
import Mathlib

open OMA.S_mo_124968

lemma mono_nonneg {n d : ℕ} (x : Fin n → ℕ) (a : Exponent n d) :
    (0:ℚ) ≤ ∏ i : Fin n, (x i : ℚ) ^ (a.val i).val :=
  Finset.prod_nonneg fun i _ => pow_nonneg (Nat.cast_nonneg _) _

lemma key_shift {n d : ℕ} (p q : Poly n d) (hp : p ∈ nonnegative n d) (l : ℚ) (hl : 0 ≤ l)
    (h : ∀ a, 0 ≤ q a - l * p a) : q ∈ nonnegative n d := by
  classical
  unfold nonnegative at hp ⊢
  simp only [Set.mem_setOf_eq] at hp ⊢
  intro x
  have e : ∑ a : Exponent n d, q a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) =
      l * ∑ a : Exponent n d, p a * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) +
      ∑ a : Exponent n d, (q a - l * p a) * (∏ i : Fin n, (x i : ℚ) ^ (a.val i).val) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [e]
  exact add_nonneg (mul_nonneg hl (hp x))
    (Finset.sum_nonneg fun a _ => mul_nonneg (h a) (mono_nonneg x a))

theorem OMA.solution : type_of% @OMA.S_mo_124968.main := by
  classical
  intro n d p hp
  let Φ : Set (Poly n d →ₗ[ℚ] ℚ) :=
    {φ | ∃ b, 0 ≤ p b ∧ φ = LinearMap.proj b} ∪
    {φ | ∃ a b, p a < 0 ∧ 0 < p b ∧ φ = p b • LinearMap.proj a - p a • LinearMap.proj b}
  have hmem : ∀ q : Poly n d, q ∈ nef n d Φ ↔
      (∀ b, 0 ≤ p b → 0 ≤ q b) ∧
      (∀ a b, p a < 0 → 0 < p b → 0 ≤ p b * q a - p a * q b) := by
    intro q
    simp only [nef, Φ, Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h
      refine ⟨fun b hb => ?_, fun a b ha hb => ?_⟩
      · simpa using h _ (Or.inl ⟨b, hb, rfl⟩)
      · simpa using h _ (Or.inr ⟨a, b, ha, hb, rfl⟩)
    · rintro ⟨h1, h2⟩ φ (⟨b, hb, rfl⟩ | ⟨a, b, ha, hb, rfl⟩)
      · simpa using h1 b hb
      · simpa using h2 a b ha hb
  refine ⟨Φ, ?_, ?_, ?_, ?_⟩
  · apply Set.Finite.union
    · exact (Set.finite_range (fun b : Exponent n d => (LinearMap.proj b : Poly n d →ₗ[ℚ] ℚ))).subset
        (by rintro φ ⟨b, _, rfl⟩; exact ⟨b, rfl⟩)
    · exact (Set.finite_range (fun ab : Exponent n d × Exponent n d =>
        (p ab.2 • LinearMap.proj ab.1 - p ab.1 • LinearMap.proj ab.2 : Poly n d →ₗ[ℚ] ℚ))).subset
        (by rintro φ ⟨a, b, _, _, rfl⟩; exact ⟨(a, b), rfl⟩)
  · let U : Set (Poly n d) :=
      (⋂ b, {q | 0 ≤ p b → 0 < q b}) ∩
      (⋂ a, ⋂ b, {q | p a < 0 → 0 < p b → 0 < p b * q a - p a * q b})
    have hU : IsOpen U := by
      refine IsOpen.inter (isOpen_iInter_of_finite fun b => ?_)
        (isOpen_iInter_of_finite fun a => isOpen_iInter_of_finite fun b => ?_)
      · by_cases hb : 0 ≤ p b
        · simpa [hb] using isOpen_lt continuous_const (continuous_apply b)
        · simp [hb]
      · by_cases ha : p a < 0
        · by_cases hb : 0 < p b
          · simpa [ha, hb] using isOpen_lt (continuous_const : Continuous fun _ : Poly n d => (0:ℚ))
              (by fun_prop : Continuous fun q : Poly n d => p b * q a - p a * q b)
          · simp [hb]
        · simp [ha]
    have hsub : U ⊆ nef n d Φ := by
      intro q hq
      simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq] at hq
      rw [hmem]
      exact ⟨fun b hb => (hq.1 b hb).le, fun a b ha hb => (hq.2 a b ha hb).le⟩
    refine ⟨fun a => p a + 1, interior_maximal hsub hU ?_⟩
    simp only [U, Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq]
    refine ⟨fun b hb => by linarith, fun a b ha hb => by nlinarith⟩
  · rw [hmem]
    exact ⟨fun b hb => hb, fun a b _ _ => by ring_nf; rfl⟩
  · intro q hq
    rw [hmem] at hq
    obtain ⟨h1, h2⟩ := hq
    by_cases hpos : ∃ b, 0 < p b
    · obtain ⟨b0, hb0⟩ := hpos
      obtain ⟨b, hbm, hmin⟩ := Finset.exists_min_image (Finset.univ.filter (fun b => 0 < p b))
        (fun b => q b / p b) ⟨b0, by simp [hb0]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hbm hmin
      refine key_shift p q hp (q b / p b) (div_nonneg (h1 b hbm.le) hbm.le) fun a => ?_
      rcases lt_trichotomy (p a) 0 with ha | ha | ha
      · have := h2 a b ha hbm
        rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ hbm]
        nlinarith
      · rw [ha, mul_zero, sub_zero]; exact h1 a ha.ge
      · have := hmin a ha
        rw [div_le_div_iff₀ hbm ha] at this
        rw [div_mul_eq_mul_div, sub_nonneg, div_le_iff₀ hbm]
        linarith
    · push_neg at hpos
      refine key_shift p q hp (∑ c, |q c| / |p c|)
        (Finset.sum_nonneg fun c _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) fun a => ?_
      rcases (hpos a).lt_or_eq with ha | ha
      · have hle : |q a| / |p a| ≤ ∑ c, |q c| / |p c| :=
          Finset.single_le_sum (f := fun c => |q c| / |p c|)
            (fun c _ => div_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ a)
        have hpa : 0 < |p a| := abs_pos.mpr ha.ne
        rw [div_le_iff₀ hpa] at hle
        have : |p a| = - p a := abs_of_neg ha
        have hq : -q a ≤ |q a| := neg_le_abs _
        rw [this] at hle
        linarith
      · rw [ha, mul_zero, sub_zero]; exact h1 a ha.ge
