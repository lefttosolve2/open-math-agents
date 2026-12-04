import OMAStatements.S_mo_476434
import Mathlib

open scoped NNReal

/-- Chaining along the segment from `x` to `y` cut into `n` equal pieces. -/
theorem OMA.S476434_chain {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (s : Set X)
    (f : X → ℝ) (hs : Convex ℝ s) (x y : X) (hx : x ∈ s) (hy : y ∈ s) (n : ℕ) (hn : 1 ≤ n)
    (B : ℝ)
    (hB : ∀ a ∈ s, ∀ b ∈ s, dist a b ≤ dist x y / n → dist (f a) (f b) ≤ B) :
    dist (f x) (f y) ≤ n * B := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hmem : ∀ i : ℕ, i ≤ n → x + ((i : ℝ) / n) • (y - x) ∈ s := by
    intro i hi
    apply hs.add_smul_sub_mem hx hy
    refine ⟨by positivity, ?_⟩
    rw [div_le_one hn0]
    exact_mod_cast hi
  have hdist : ∀ i : ℕ, dist (x + ((i : ℝ) / n) • (y - x))
      (x + (((i + 1 : ℕ) : ℝ) / n) • (y - x)) = dist x y / n := by
    intro i
    have e : x + ((i : ℝ) / n) • (y - x) - (x + (((i + 1 : ℕ) : ℝ) / n) • (y - x))
        = (1 / (n : ℝ)) • (x - y) := by
      push_cast
      module
    rw [dist_eq_norm, e, norm_smul, dist_eq_norm, Real.norm_eq_abs, abs_of_pos (by positivity)]
    ring
  have h0 : x + (((0 : ℕ) : ℝ) / n) • (y - x) = x := by simp
  have hnn : x + ((n : ℝ) / n) • (y - x) = y := by
    rw [div_self hn0.ne', one_smul]
    abel
  have key : dist (f (x + (((0 : ℕ) : ℝ) / n) • (y - x))) (f (x + ((n : ℝ) / n) • (y - x)))
      ≤ ∑ i ∈ Finset.range n, dist (f (x + ((i : ℝ) / n) • (y - x)))
          (f (x + (((i + 1 : ℕ) : ℝ) / n) • (y - x))) :=
    dist_le_range_sum_dist (fun i : ℕ => f (x + ((i : ℝ) / n) • (y - x))) n
  rw [h0, hnn] at key
  calc dist (f x) (f y)
      ≤ ∑ i ∈ Finset.range n, dist (f (x + ((i : ℝ) / n) • (y - x)))
          (f (x + (((i + 1 : ℕ) : ℝ) / n) • (y - x))) := key
    _ ≤ ∑ _i ∈ Finset.range n, B := by
        apply Finset.sum_le_sum
        intro i hi
        have hi' := Finset.mem_range.mp hi
        exact hB _ (hmem i hi'.le) _ (hmem (i + 1) hi') (hdist i).le
    _ = n * B := by simp

theorem OMA.solution : type_of% @OMA.S_mo_476434.main := by
  intro X _ _ s f hs
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- P1, forward
    intro h x hx y hy
    have hd : dist (f x) (f y) ≤ 0 := by
      apply le_of_forall_pos_le_add
      intro η hη
      rw [zero_add]
      have hD0 : 0 ≤ dist x y := dist_nonneg
      have hK : 0 < η / (dist x y + 1) := div_pos hη (by linarith)
      obtain ⟨ε, hε, hεb⟩ := h (η / (dist x y + 1)) hK
      rcases hD0.eq_or_lt with hD0' | hDpos
      · have hxy : x = y := dist_eq_zero.mp hD0'.symm
        rw [hxy, dist_self]
        exact hη.le
      · obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / ε)
        have hn0 : (0 : ℝ) < n := lt_of_le_of_lt (div_nonneg hD0 hε.le) hn
        have hn1 : 1 ≤ n := by
          have : 0 < n := by exact_mod_cast hn0
          omega
        have hδ : dist x y / n < ε := by
          rw [div_lt_iff₀ hn0]
          rw [div_lt_iff₀ hε] at hn
          linarith
        have hδ0 : 0 < dist x y / n := div_pos hDpos hn0
        have hsb := hεb (dist x y / n) hδ0 hδ
        have hc := OMA.S476434_chain s f hs x y hx hy n hn1 (η / (dist x y + 1) * (dist x y / n))
          (fun a ha b hb hab => hsb a ha b hb hab)
        have hle : dist x y / (dist x y + 1) ≤ 1 := by
          rw [div_le_one (by linarith)]
          linarith
        calc dist (f x) (f y) ≤ n * (η / (dist x y + 1) * (dist x y / n)) := hc
          _ = η * (dist x y / (dist x y + 1)) := by
              field_simp
          _ ≤ η := mul_le_of_le_one_right hη.le hle
    exact dist_le_zero.mp hd
  · -- P1, backward
    intro h K hK
    refine ⟨1, one_pos, ?_⟩
    intro δ hδ _ x hx y hy _
    rw [h x hx y hy, dist_self]
    exact (mul_pos hK hδ).le
  · -- P2, forward
    rintro h ⟨K₀, hL⟩
    have hK₀ : (0 : ℝ) ≤ K₀ := K₀.coe_nonneg
    obtain ⟨ε, hε, hεb⟩ := h ((K₀ : ℝ) + 1) (by linarith)
    apply hεb (ε / 2) (by linarith) (by linarith)
    intro x hx y hy hxy
    calc dist (f x) (f y) ≤ K₀ * dist x y := hL.dist_le_mul x hx y hy
      _ ≤ K₀ * (ε / 2) := mul_le_mul_of_nonneg_left hxy hK₀
      _ ≤ ((K₀ : ℝ) + 1) * (ε / 2) := by nlinarith
  · -- P2, backward
    intro h K hK
    have h2K : (0 : ℝ) ≤ 2 * K := by linarith
    have hnl : ¬ LipschitzOnWith (Real.toNNReal (2 * K)) f s := fun hl => h ⟨_, hl⟩
    rw [lipschitzOnWith_iff_dist_le_mul] at hnl
    push_neg at hnl
    obtain ⟨x, hx, y, hy, hxy⟩ := hnl
    rw [Real.coe_toNNReal (2 * K) h2K] at hxy
    have hne : x ≠ y := by
      rintro rfl
      simp at hxy
    have hD : 0 < dist x y := dist_pos.mpr hne
    refine ⟨dist x y, hD, ?_⟩
    intro δ hδ hδD hsb
    have h1 : 1 < dist x y / δ := by
      rw [one_lt_div hδ]
      exact hδD
    obtain ⟨n, hn_ge, hn_lt⟩ : ∃ n : ℕ, dist x y / δ ≤ n ∧ (n : ℝ) < dist x y / δ + 1 :=
      ⟨⌈dist x y / δ⌉₊, Nat.le_ceil _, Nat.ceil_lt_add_one (by linarith)⟩
    have hn0 : (0 : ℝ) < n := by linarith
    have hn1 : 1 ≤ n := by
      have : 0 < n := by exact_mod_cast hn0
      omega
    have hle : dist x y / n ≤ δ := by
      rw [div_le_iff₀ hn0]
      rw [div_le_iff₀ hδ] at hn_ge
      linarith
    have hc := OMA.S476434_chain s f hs x y hx hy n hn1 (K * δ)
      (fun a ha b hb hab => hsb a ha b hb (hab.trans hle))
    have hnδ : (n : ℝ) * δ < 2 * dist x y := by
      have h3 : (n : ℝ) * δ < (dist x y / δ + 1) * δ := mul_lt_mul_of_pos_right hn_lt hδ
      have e : (dist x y / δ + 1) * δ = dist x y + δ := by
        field_simp
      linarith
    nlinarith [mul_pos hK (sub_pos.mpr hnδ)]
