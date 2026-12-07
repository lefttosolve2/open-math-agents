import OMAStatements.S_mo_388694
import Mathlib

namespace OMA.P_mo_388694

open Set

/-- Log-convexity, first step: `b_k^(k+1) ≤ b_(k+1)^k * b_0`. -/
lemma lcA (b : ℕ → ℝ) (p : ℕ) (hb : ∀ k, 0 ≤ b k)
    (h : ∀ k, 1 ≤ k → k < p → b k ^ 2 ≤ b (k - 1) * b (k + 1)) :
    ∀ k, k < p → b k ^ (k + 1) ≤ b (k + 1) ^ k * b 0 := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have h2 := h (n + 1) (by omega) hn
    simp only [Nat.add_sub_cancel] at h2
    rcases (hb (n + 1)).eq_or_lt with h0 | hpos
    · rw [← h0]
      rw [zero_pow (by omega)]
      exact mul_nonneg (pow_nonneg (hb _) _) (hb _)
    · have e1 : (b (n + 1) ^ 2) ^ (n + 1) ≤ (b n * b (n + 1 + 1)) ^ (n + 1) :=
        pow_le_pow_left₀ (by positivity) h2 _
      have e2 : (b n * b (n + 1 + 1)) ^ (n + 1) ≤
          (b (n + 1) ^ n * b 0) * b (n + 1 + 1) ^ (n + 1) := by
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right ih' (pow_nonneg (hb _) _)
      have e3 : b (n + 1) ^ n * b (n + 1) ^ (n + 1 + 1) ≤
          b (n + 1) ^ n * (b (n + 1 + 1) ^ (n + 1) * b 0) := by
        calc b (n + 1) ^ n * b (n + 1) ^ (n + 1 + 1) = (b (n + 1) ^ 2) ^ (n + 1) := by ring
          _ ≤ _ := e1.trans e2
          _ = _ := by ring
      exact le_of_mul_le_mul_left e3 (pow_pos hpos _)

/-- Log-convexity, second step: `b_k^m ≤ b_m^k * b_0^(m-k)` for `k ≤ m ≤ p`, with `m = k + d`. -/
lemma lcB (b : ℕ → ℝ) (p : ℕ) (hb : ∀ k, 0 ≤ b k)
    (h : ∀ k, 1 ≤ k → k < p → b k ^ 2 ≤ b (k - 1) * b (k + 1)) (k : ℕ) :
    ∀ d, k + d ≤ p → b k ^ (k + d) ≤ b (k + d) ^ k * b 0 ^ d := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have ih' := ih (by omega)
    have hA := lcA b p hb h (k + d) (by omega)
    rcases Nat.eq_zero_or_pos (k + d) with h0 | hpos
    · have hk : k = 0 := by omega
      have hd0 : d = 0 := by omega
      subst hk; subst hd0; simp
    · have e1 : (b k ^ (k + d)) ^ (k + d + 1) ≤ (b (k + d) ^ k * b 0 ^ d) ^ (k + d + 1) :=
        pow_le_pow_left₀ (pow_nonneg (hb _) _) ih' _
      have e2 : (b (k + d) ^ (k + d + 1)) ^ k ≤ (b (k + d + 1) ^ (k + d) * b 0) ^ k :=
        pow_le_pow_left₀ (pow_nonneg (hb _) _) hA _
      have e3 : (b k ^ (k + (d + 1))) ^ (k + d) ≤
          (b (k + (d + 1)) ^ k * b 0 ^ (d + 1)) ^ (k + d) := by
        calc (b k ^ (k + (d + 1))) ^ (k + d) = (b k ^ (k + d)) ^ (k + d + 1) := by ring
          _ ≤ (b (k + d) ^ k * b 0 ^ d) ^ (k + d + 1) := e1
          _ = (b (k + d) ^ (k + d + 1)) ^ k * (b 0 ^ d) ^ (k + d + 1) := by ring
          _ ≤ (b (k + d + 1) ^ (k + d) * b 0) ^ k * (b 0 ^ d) ^ (k + d + 1) :=
              mul_le_mul_of_nonneg_right e2 (by have := hb 0; positivity)
          _ = (b (k + (d + 1)) ^ k * b 0 ^ (d + 1)) ^ (k + d) := by
              rw [show k + (d + 1) = k + d + 1 by ring]
              ring
      exact le_of_pow_le_pow_left₀ (by omega)
        (by have := hb 0; have := hb (k + (d + 1)); positivity) e3

/-- The estimate behind the inequality of Landau: `2 h |g'(x)| ≤ 2 A + B h^2`. -/
lemma landau_aux (g : ℝ → ℝ) (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (A B : ℝ) (hA : ∀ x, |g x| ≤ A) (hB : ∀ x, |deriv (deriv g) x| ≤ B) (x h : ℝ)
    (hh : 0 ≤ h) : 2 * h * |deriv g x| ≤ 2 * A + B * h ^ 2 := by
  have hlip : ∀ y, |deriv g y - deriv g x| ≤ B * |y - x| := by
    intro y
    have := Convex.norm_image_sub_le_of_norm_deriv_le (f := deriv g) (s := Set.univ) (x := x)
      (y := y) (C := B) (fun z _ => hg' z) (fun z _ => by simpa using hB z) convex_univ
      (mem_univ _) (mem_univ _)
    simpa [Real.norm_eq_abs] using this
  have hw : ∀ t, HasDerivAt (fun t => g (x + t) - g (x - t) - 2 * deriv g x * t)
      (deriv g (x + t) + deriv g (x - t) - 2 * deriv g x) t := by
    intro t
    have h1 : HasDerivAt (fun t => g (x + t)) (deriv g (x + t)) t := by
      exact (hg (x + t)).hasDerivAt.comp_const_add x t
    have h3 : HasDerivAt (fun t => g (x - t)) (-deriv g (x - t)) t := by
      exact (hg (x - t)).hasDerivAt.comp_const_sub x t
    have h4 : HasDerivAt (fun t : ℝ => 2 * deriv g x * t) (2 * deriv g x) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * deriv g x)
    exact ((h1.sub h3).sub h4).congr_deriv (by ring)
  have hBd : ∀ t, HasDerivAt (fun t : ℝ => B * t ^ 2) (2 * B * t) t := by
    intro t
    exact (((hasDerivAt_id t).pow 2).const_mul B).congr_deriv
      (by simp; ring)
  have key := image_norm_le_of_norm_deriv_right_le_deriv_boundary
    (f := fun t => g (x + t) - g (x - t) - 2 * deriv g x * t)
    (f' := fun t => deriv g (x + t) + deriv g (x - t) - 2 * deriv g x) (a := 0) (b := h)
    (fun t _ => (hw t).continuousAt.continuousWithinAt) (fun t _ => (hw t).hasDerivWithinAt)
    (B := fun t => B * t ^ 2) (B' := fun t => 2 * B * t) (by simp) hBd
    (by
      intro t ht
      have h1 := hlip (x + t)
      have h2 := hlip (x - t)
      have e : deriv g (x + t) + deriv g (x - t) - 2 * deriv g x =
          (deriv g (x + t) - deriv g x) + (deriv g (x - t) - deriv g x) := by ring
      rw [Real.norm_eq_abs, e]
      have e1 : |x + t - x| = t := by
        rw [show x + t - x = t by ring]; exact abs_of_nonneg ht.1
      have e2 : |x - t - x| = t := by
        rw [show x - t - x = -t by ring, abs_neg]; exact abs_of_nonneg ht.1
      rw [e1] at h1
      rw [e2] at h2
      calc _ ≤ |deriv g (x + t) - deriv g x| + |deriv g (x - t) - deriv g x| := abs_add_le _ _
        _ ≤ B * t + B * t := add_le_add h1 h2
        _ = 2 * B * t := by ring)
    (x := h) ⟨hh, le_refl _⟩
  simp only [Real.norm_eq_abs] at key
  have a1 := abs_le.mp (hA (x + h))
  have a2 := abs_le.mp (hA (x - h))
  have k1 := abs_le.mp key
  have : |2 * deriv g x * h| ≤ 2 * A + B * h ^ 2 :=
    abs_le.mpr ⟨by linarith [k1.1, k1.2, a1.1, a1.2, a2.1, a2.2],
      by linarith [k1.1, k1.2, a1.1, a1.2, a2.1, a2.2]⟩
  have e : 2 * h * |deriv g x| = |2 * deriv g x * h| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hh]
    simp
    ring
  rw [e]
  exact this

/-- The inequality of Landau on the real line, pointwise: `g'(x)^2 ≤ 2 A B`. -/
lemma landau (g : ℝ → ℝ) (hg : Differentiable ℝ g) (hg' : Differentiable ℝ (deriv g))
    (A B : ℝ) (hA : ∀ x, |g x| ≤ A) (hB : ∀ x, |deriv (deriv g) x| ≤ B) (x : ℝ) :
    deriv g x ^ 2 ≤ 2 * A * B := by
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA x)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have aux := landau_aux g hg hg' A B hA hB x
  rw [← sq_abs]
  have hd0 : 0 ≤ |deriv g x| := abs_nonneg _
  generalize |deriv g x| = d at aux hd0
  rcases hB0.eq_or_lt with hBz | hBpos
  · subst hBz
    rcases hd0.eq_or_lt with hdz | hdpos
    · rw [← hdz]; simp
    · exfalso
      have := aux ((A + 1) / d) (by positivity)
      have e : 2 * ((A + 1) / d) * d = 2 * (A + 1) := by field_simp
      rw [e] at this
      linarith
  · have h1 := aux (d / B) (by positivity)
    have e1 : 2 * (d / B) * d = 2 * (d ^ 2 / B) := by ring
    have e2 : B * (d / B) ^ 2 = d ^ 2 / B := by field_simp
    rw [e1, e2] at h1
    have h2 : d ^ 2 / B ≤ 2 * A := by linarith
    exact (div_le_iff₀ hBpos).mp h2

/-- Problem 1b of the post without the explicit constant: every interval of length `L` has a
point where the `k`-th derivative is bounded by a constant that does not depend on the
interval. -/
lemma exists_small (f : ℝ → ℝ) (A : ℝ) (hA : ∀ x, |f x| ≤ A) :
    ∀ k : ℕ, (∀ j, j < k → Differentiable ℝ (iteratedDeriv j f)) →
      ∀ L : ℝ, 0 < L → ∃ C, ∀ x, ∃ ξ ∈ Icc x (x + L), |iteratedDeriv k f ξ| ≤ C := by
  intro k
  induction k with
  | zero =>
    intro _ L hL
    exact ⟨A, fun x => ⟨x, ⟨le_refl _, by linarith⟩, by simpa using hA x⟩⟩
  | succ n ih =>
    intro hd L hL
    obtain ⟨C, hC⟩ := ih (fun j hj => hd j (by omega)) (L / 3) (by positivity)
    refine ⟨2 * C / (L / 3), fun x => ?_⟩
    obtain ⟨a, ha, hfa⟩ := hC x
    obtain ⟨b, hb, hfb⟩ := hC (x + 2 * L / 3)
    have hab : a < b := by have := ha.2; have := hb.1; linarith
    have hdn := hd n (by omega)
    obtain ⟨c, hc, hcd⟩ := exists_deriv_eq_slope (iteratedDeriv n f) hab
      hdn.continuous.continuousOn hdn.differentiableOn
    refine ⟨c, ⟨by linarith [ha.1, hc.1], by linarith [hb.2, hc.2]⟩, ?_⟩
    rw [iteratedDeriv_succ, hcd, abs_div]
    have hba : L / 3 ≤ b - a := by linarith [ha.2, hb.1]
    have hC0 : 0 ≤ C := (abs_nonneg _).trans hfa
    rw [abs_of_pos (by linarith : 0 < b - a)]
    have hnum : |iteratedDeriv n f b - iteratedDeriv n f a| ≤ 2 * C :=
      (abs_sub _ _).trans (by linarith)
    calc |iteratedDeriv n f b - iteratedDeriv n f a| / (b - a) ≤ (2 * C) / (b - a) :=
          div_le_div_of_nonneg_right hnum (by linarith)
      _ ≤ 2 * C / (L / 3) := div_le_div_of_nonneg_left (by linarith) (by positivity) hba

/-- If `f` and `f^(n+1)` are bounded then `f^(n)` is bounded. -/
lemma bdd_pred (f : ℝ → ℝ) (n : ℕ) (hd : ∀ j, j < n + 1 → Differentiable ℝ (iteratedDeriv j f))
    (A B : ℝ) (hA : ∀ x, |f x| ≤ A) (hB : ∀ x, |iteratedDeriv (n + 1) f x| ≤ B) :
    ∃ C, ∀ x, |iteratedDeriv n f x| ≤ C := by
  obtain ⟨C, hC⟩ := exists_small f A hA n (fun j hj => hd j (by omega)) 1 one_pos
  refine ⟨C + B, fun x => ?_⟩
  obtain ⟨ξ, hξ, hfξ⟩ := hC x
  have hdn := hd n (by omega)
  have key := Convex.norm_image_sub_le_of_norm_deriv_le (f := iteratedDeriv n f) (s := Set.univ)
    (x := ξ) (y := x) (C := B) (fun z _ => hdn z)
    (fun z _ => by rw [← iteratedDeriv_succ]; simpa using hB z) convex_univ
    (mem_univ _) (mem_univ _)
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at key
  have h1 : |x - ξ| ≤ 1 := abs_le.mpr ⟨by linarith [hξ.1, hξ.2], by linarith [hξ.1, hξ.2]⟩
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB x)
  have h2 : |iteratedDeriv n f x - iteratedDeriv n f ξ| ≤ B :=
    key.trans (by nlinarith [abs_nonneg (x - ξ)])
  have h3 := abs_le.mp h2
  have h4 := abs_le.mp hfξ
  exact abs_le.mpr ⟨by linarith [h3.1, h4.1], by linarith [h3.2, h4.2]⟩

/-- If `f` and `f^(p)` are bounded then all derivatives up to order `p` are bounded. -/
lemma all_bdd (f : ℝ → ℝ) (A : ℝ) (hA : ∀ x, |f x| ≤ A) :
    ∀ p : ℕ, (∀ j, j < p → Differentiable ℝ (iteratedDeriv j f)) →
      (∃ B, ∀ x, |iteratedDeriv p f x| ≤ B) →
      ∀ k, k ≤ p → ∃ C, ∀ x, |iteratedDeriv k f x| ≤ C := by
  intro p
  induction p with
  | zero =>
    intro _ hB k hk
    obtain rfl : k = 0 := by omega
    exact hB
  | succ n ih =>
    intro hd hB k hk
    obtain ⟨B, hB⟩ := hB
    rcases Nat.lt_or_ge k (n + 1) with h | h
    · exact ih (fun j hj => hd j (by omega)) (bdd_pred f n hd A B hA hB) k (by omega)
    · obtain rfl : k = n + 1 := by omega
      exact ⟨B, hB⟩

end OMA.P_mo_388694

open OMA.P_mo_388694 OMA.S_mo_388694 in
theorem OMA.solution : type_of% @OMA.S_mo_388694.main := by
  intro p f hd h0 hp k hk1 hkp
  obtain ⟨A, hA⟩ := h0
  obtain ⟨B, hB⟩ := hp
  have hA' : ∀ x, |f x| ≤ A := fun x => hA ⟨x, rfl⟩
  have hB' : ∀ x, |iteratedDeriv p f x| ≤ B := fun x => hB ⟨x, rfl⟩
  have hall := all_bdd f A hA' p hd ⟨B, hB'⟩
  have hbdd : ∀ j, j ≤ p → BddAbove (Set.range fun x : ℝ => |iteratedDeriv j f x|) := by
    intro j hj
    obtain ⟨C, hC⟩ := hall j hj
    exact ⟨C, by rintro _ ⟨x, rfl⟩; exact hC x⟩
  refine ⟨hbdd k hkp, ?_⟩
  have hle : ∀ j, j ≤ p → ∀ x, |iteratedDeriv j f x| ≤ M f j :=
    fun j hj x => le_ciSup (hbdd j hj) x
  have hM0 : ∀ j, 0 ≤ M f j := fun j => Real.iSup_nonneg (fun x => abs_nonneg _)
  have hland : ∀ i, i + 1 < p → M f (i + 1) ^ 2 ≤ 2 * M f i * M f (i + 1 + 1) := by
    intro i hjp
    have hx : ∀ x, |iteratedDeriv (i + 1) f x| ≤ Real.sqrt (2 * M f i * M f (i + 1 + 1)) := by
      intro x
      apply Real.abs_le_sqrt
      have := landau (iteratedDeriv i f) (hd i (by omega))
        (by rw [← iteratedDeriv_succ]; exact hd (i + 1) hjp) (M f i) (M f (i + 1 + 1))
        (hle i (by omega))
        (by intro y; rw [← iteratedDeriv_succ, ← iteratedDeriv_succ]; exact hle _ (by omega) y) x
      rwa [← iteratedDeriv_succ] at this
    have h1 : M f (i + 1) ≤ Real.sqrt (2 * M f i * M f (i + 1 + 1)) := ciSup_le hx
    calc M f (i + 1) ^ 2 ≤ (Real.sqrt (2 * M f i * M f (i + 1 + 1))) ^ 2 :=
          pow_le_pow_left₀ (hM0 _) h1 2
      _ = _ := Real.sq_sqrt (by have := hM0 i; have := hM0 (i + 1 + 1); positivity)
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hb0 : ∀ j : ℕ, 0 ≤ M f j * (2 : ℝ) ^ ((j : ℝ) ^ 2 / 2) :=
    fun j => mul_nonneg (hM0 j) (Real.rpow_nonneg h2pos.le _)
  have hbc : ∀ j : ℕ, 1 ≤ j → j < p →
      (M f j * (2 : ℝ) ^ ((j : ℝ) ^ 2 / 2)) ^ 2 ≤
        (M f (j - 1) * (2 : ℝ) ^ (((j - 1 : ℕ) : ℝ) ^ 2 / 2)) *
          (M f (j + 1) * (2 : ℝ) ^ (((j + 1 : ℕ) : ℝ) ^ 2 / 2)) := by
    intro j hj1 hjp
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hl := hland i hjp
    simp only [Nat.add_sub_cancel]
    have e1 : ((2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2 / 2)) ^ 2 = (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
      congr 1
      push_cast
      ring
    have e2 : (2 : ℝ) ^ ((i : ℝ) ^ 2 / 2) * (2 : ℝ) ^ (((i + 1 + 1 : ℕ) : ℝ) ^ 2 / 2) =
        2 * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2) := by
      have : (2 : ℝ) * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2) =
          (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2) := by rw [Real.rpow_one]
      rw [this, ← Real.rpow_add h2pos, ← Real.rpow_add h2pos]
      congr 1
      push_cast
      ring
    calc (M f (i + 1) * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2 / 2)) ^ 2
        = M f (i + 1) ^ 2 * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2) := by rw [mul_pow, e1]
      _ ≤ (2 * M f i * M f (i + 1 + 1)) * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hl (Real.rpow_nonneg h2pos.le _)
      _ = M f i * M f (i + 1 + 1) * (2 * (2 : ℝ) ^ (((i + 1 : ℕ) : ℝ) ^ 2)) := by ring
      _ = _ := by rw [← e2]; ring
  have hLC := lcB (fun j : ℕ => M f j * (2 : ℝ) ^ ((j : ℝ) ^ 2 / 2)) p hb0 hbc k (p - k)
    (by omega)
  have hkpk : k + (p - k) = p := by omega
  rw [hkpk] at hLC
  simp only [Nat.cast_zero] at hLC
  have hp0 : p ≠ 0 := by omega
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp0
  -- the p-th power of the right-hand side
  have r0 : (M f 0 ^ (1 - (k : ℝ) / (p : ℝ))) ^ p = M f 0 ^ (p - k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM0 0), ← Real.rpow_natCast]
    congr 1
    rw [Nat.cast_sub hkp]
    field_simp
  have rp : (M f p ^ ((k : ℝ) / (p : ℝ))) ^ p = M f p ^ k := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hM0 p), ← Real.rpow_natCast]
    congr 1
    field_simp
  have r2 : ((2 : ℝ) ^ ((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2)) ^ p *
      ((2 : ℝ) ^ ((k : ℝ) ^ 2 / 2)) ^ p = ((2 : ℝ) ^ ((p : ℝ) ^ 2 / 2)) ^ k := by
    have hpw : ∀ (y : ℝ) (n : ℕ), ((2 : ℝ) ^ y) ^ n = (2 : ℝ) ^ (y * (n : ℝ)) := by
      intro y n
      rw [← Real.rpow_natCast, ← Real.rpow_mul h2pos.le]
    rw [hpw, hpw, hpw, ← Real.rpow_add h2pos]
    congr 1
    ring
  have hT : 0 < ((2 : ℝ) ^ ((k : ℝ) ^ 2 / 2)) ^ p := pow_pos (Real.rpow_pos_of_pos h2pos _) _
  have hfin : M f k ^ p ≤ ((2 : ℝ) ^ ((k : ℝ) * ((p : ℝ) - (k : ℝ)) / 2) *
      M f 0 ^ (1 - (k : ℝ) / (p : ℝ)) * M f p ^ ((k : ℝ) / (p : ℝ))) ^ p := by
    rw [mul_pow, mul_pow, r0, rp]
    refine le_of_mul_le_mul_right ?_ hT
    calc M f k ^ p * ((2 : ℝ) ^ ((k : ℝ) ^ 2 / 2)) ^ p
        = (M f k * (2 : ℝ) ^ ((k : ℝ) ^ 2 / 2)) ^ p := by rw [mul_pow]
      _ ≤ (M f p * (2 : ℝ) ^ ((p : ℝ) ^ 2 / 2)) ^ k *
          (M f 0 * (2 : ℝ) ^ ((0 : ℝ) ^ 2 / 2)) ^ (p - k) := hLC
      _ = M f p ^ k * ((2 : ℝ) ^ ((p : ℝ) ^ 2 / 2)) ^ k * M f 0 ^ (p - k) := by
          rw [mul_pow]
          simp
      _ = _ := by rw [← r2]; ring
  exact le_of_pow_le_pow_left₀ hp0
    (by
      have := hM0 0
      have := hM0 p
      positivity) hfin
