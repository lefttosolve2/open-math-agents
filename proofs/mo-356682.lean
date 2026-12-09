import OMAStatements.S_mo_356682
import Mathlib

-- Problem: mo-356682
-- Upstream: https://mathoverflow.net/questions/356682
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux356682
open OMA.S_mo_356682 Finset

lemma part1 : ∀ T ε L : ℝ, 0 < T → 0 < ε → ∃ K w : ℝ,
      1 < K ∧ L < K ∧ 0 < w ∧ w < 1 ∧ mixture 1 K w 0 = 1 ∧
      ∀ t ∈ Set.Icc 0 T, |mixture 1 K w t - Real.exp t| ≤ ε := by
  intro T ε L hT hε
  have hK2 : (2:ℝ) ≤ max 2 (L+1) := le_max_left _ _
  have hKL : L + 1 ≤ max 2 (L+1) := le_max_right _ _
  generalize max 2 (L+1) = K at hK2 hKL
  have hw0 : 0 < min (1/2) (ε * Real.exp (-(K*T))) := lt_min (by norm_num) (by positivity)
  have hw1 : min (1/2) (ε * Real.exp (-(K*T))) ≤ 1/2 := min_le_left _ _
  have hw2 : min (1/2) (ε * Real.exp (-(K*T))) ≤ ε * Real.exp (-(K*T)) := min_le_right _ _
  generalize min (1/2) (ε * Real.exp (-(K*T))) = w at hw0 hw1 hw2
  refine ⟨K, w, by linarith, by linarith, hw0, by linarith, by simp [mixture], ?_⟩
  rintro t ⟨ht0, htT⟩
  have h1 : mixture 1 K w t - Real.exp t = w * (Real.exp (K*t) - Real.exp t) := by
    unfold mixture; rw [one_mul]; ring
  rw [h1]
  have h2 : Real.exp t ≤ Real.exp (K*t) := Real.exp_le_exp.mpr (by nlinarith)
  have h3 : Real.exp (K*t) ≤ Real.exp (K*T) := Real.exp_le_exp.mpr (by nlinarith)
  rw [abs_of_nonneg (mul_nonneg hw0.le (sub_nonneg.mpr h2))]
  have h4 : w * Real.exp (K*T) ≤ ε := by
    calc w * Real.exp (K*T) ≤ ε * Real.exp (-(K*T)) * Real.exp (K*T) :=
          mul_le_mul_of_nonneg_right hw2 (Real.exp_pos _).le
      _ = ε := by rw [mul_assoc, ← Real.exp_add]; simp
  have h5 := Real.exp_pos t
  calc w * (Real.exp (K*t) - Real.exp t) ≤ w * Real.exp (K*T) :=
        mul_le_mul_of_nonneg_left (by linarith) hw0.le
    _ ≤ ε := h4

lemma key (r K w s y : ℝ) (hD : 0 < Real.exp (K*s) - Real.exp (r*s)) :
    (y ≤ mixture r K w s ↔ fraction r K s y ≤ w) ∧
    (mixture r K w s ≤ y ↔ w ≤ fraction r K s y) := by
  unfold mixture fraction
  rw [div_le_iff₀ hD, le_div_iff₀ hD]
  constructor <;> constructor <;> intro h <;> linarith

lemma part2 : ∀ (T : Finset ℝ) (r K a b : ℝ) (lo hi : ℝ → ℝ),
      r < K → (∀ s ∈ T, 0 < s) →
      ((∃ w ∈ Set.Icc a b, observed T lo hi (mixture r K w)) ↔
        leastFraction T r K a lo ≤ b ∧
        ∀ s ∈ T, leastFraction T r K a lo ≤ fraction r K s (hi s)) := by
  intro T r K a b lo hi hrK hpos
  have hD : ∀ s ∈ T, 0 < Real.exp (K*s) - Real.exp (r*s) := fun s hs =>
    sub_pos.mpr (Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_right hrK (hpos s hs)))
  constructor
  · rintro ⟨w, ⟨hwa, hwb⟩, hobs⟩
    have hle : leastFraction T r K a lo ≤ w := by
      unfold leastFraction
      apply Finset.max'_le
      intro y hy
      rw [Finset.mem_insert, Finset.mem_image] at hy
      rcases hy with rfl | ⟨s, hs, rfl⟩
      · exact hwa
      · exact ((key r K w s (lo s) (hD s hs)).1).mp (hobs s hs).1
    exact ⟨hle.trans hwb, fun s hs =>
      hle.trans (((key r K w s (hi s) (hD s hs)).2).mp (hobs s hs).2)⟩
  · rintro ⟨hb, hhi⟩
    refine ⟨leastFraction T r K a lo, ⟨?_, hb⟩, ?_⟩
    · unfold leastFraction
      exact Finset.le_max' _ _ (by rw [Finset.mem_insert]; exact Or.inl rfl)
    · intro s hs
      refine ⟨((key r K _ s (lo s) (hD s hs)).1).mpr ?_,
        ((key r K _ s (hi s) (hD s hs)).2).mpr (hhi s hs)⟩
      unfold leastFraction
      exact Finset.le_max' _ _
        (by rw [Finset.mem_insert, Finset.mem_image]; exact Or.inr ⟨s, hs, rfl⟩)

lemma part3 : ∀ (n : ℕ) (T : Finset ℕ) (δ Q : ℝ) (lo hi : ℕ → ℝ), 0 < δ →
      ((∃ k a : Fin n → ℝ, positiveDistinct k a ∧ hasLargest (fun i => Real.exp (δ*k i)) Q ∧
          observed T lo hi (fun j => ∑ i, a i * Real.exp ((j:ℝ)*δ*k i))) ↔
        ∃ q a : Fin n → ℝ, Function.Injective q ∧ (∀ i, 0 < a i ∧ 1 < q i) ∧
          hasLargest q Q ∧ observed T lo hi (fun j => ∑ i, a i * q i^j)) := by
  intro n T δ Q lo hi hδ
  constructor
  · rintro ⟨k, a, ⟨hinj, hpos⟩, hL, hobs⟩
    refine ⟨fun i => Real.exp (δ * k i), a, ?_, ?_, hL, ?_⟩
    · intro i j h
      have h' : δ * k i = δ * k j := Real.exp_injective h
      exact hinj (mul_left_cancel₀ hδ.ne' h')
    · intro i
      exact ⟨(hpos i).1, Real.one_lt_exp_iff.mpr (mul_pos hδ (hpos i).2)⟩
    · have : (fun j : ℕ => ∑ i, a i * Real.exp (δ * k i) ^ j) =
          fun j : ℕ => ∑ i, a i * Real.exp ((j:ℝ) * δ * k i) := by
        funext j
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Real.exp_nat_mul, mul_assoc]
      rw [this]; exact hobs
  · rintro ⟨q, a, hinj, hpos, hL, hobs⟩
    have hq : ∀ i, 0 < q i := fun i => by linarith [(hpos i).2]
    have he : ∀ i, Real.exp (δ * (Real.log (q i) / δ)) = q i := fun i => by
      rw [mul_div_cancel₀ _ hδ.ne', Real.exp_log (hq i)]
    refine ⟨fun i => Real.log (q i) / δ, a,
      ⟨?_, fun i => ⟨(hpos i).1, div_pos (Real.log_pos (hpos i).2) hδ⟩⟩, ?_, ?_⟩
    · intro i j h
      apply hinj
      have h' : Real.log (q i) / δ = Real.log (q j) / δ := h
      rw [← he i, ← he j, h']
    · have : (fun i => Real.exp (δ * (Real.log (q i) / δ))) = q := funext he
      show hasLargest (fun i => Real.exp (δ * (Real.log (q i) / δ))) Q
      rw [this]; exact hL
    · have : (fun j : ℕ => ∑ i, a i * Real.exp ((j:ℝ) * δ * (Real.log (q i) / δ))) =
          fun j : ℕ => ∑ i, a i * q i ^ j := by
        funext j
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_assoc, Real.exp_nat_mul, he]
      show observed T lo hi
        (fun j : ℕ => ∑ i, a i * Real.exp ((j:ℝ) * δ * (Real.log (q i) / δ)))
      rw [this]; exact hobs

end OMA.Aux356682

theorem OMA.solution : type_of% @OMA.S_mo_356682.main :=
  ⟨OMA.Aux356682.part1, OMA.Aux356682.part2, OMA.Aux356682.part3⟩
