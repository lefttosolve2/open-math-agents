import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H1_R1

-- Step EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
# Proof of `EllipticCurveRank.RatEllipticCurve.goldfeld_conjecture.R1.H1.R1.H1`

Proves both structural components of the squarefree-twist reduction for Goldfeld's rank-≥2
zero-density step:
1. **Quadratic-twist rank invariance (`twistRank_mul_sq`)**: for nonzero integers `d, k`, the
   explicit affine scaling `(x, y) ↦ (k ^ 2 * x, k ^ 3 * y)` commutes with `negY`, `slope`, `addX`,
   and `addY` on short Weierstrass models `y ^ 2 = x ^ 3 + d ^ 2 A x + d ^ 3 B`, yielding an
   `AddEquiv` `(E.quadraticTwist d).Point ≃+ (E.quadraticTwist (d * k ^ 2)).Point` and hence
   `E.twistRank (d * k ^ 2) = E.twistRank d` via `AddEquiv.toIntLinearEquiv` and
   `LinearEquiv.finrank_eq`.
2. **Squarefree-sieve upper bound (`squarefree_sieve_bound`)**: every nonzero integer `d` with
   `|d| ≤ H` factors as `d = s * k ^ 2` with `Squarefree s.natAbs` and `k ≥ 1`. Splitting at
   `k ≤ M` vs `M < k ≤ H`, transferring `2 ≤ E.twistRank d` to `2 ≤ E.twistRank s` via part 1,
   and telescoping `∑_{k = M + 1}^H (1 / (k - 1) - 1 / k) ≤ 1 / M` yields the explicit bound.
-/

namespace OMA.GoldfeldSquarefreeSieveH1

open EllipticCurveRank EllipticCurveRank.RatEllipticCurve

private lemma twist_negY (E : RatEllipticCurve) (d : ℤ) (x y : ℚ) :
    (E.quadraticTwist d).negY x y = -y := by
  simp [RatEllipticCurve.quadraticTwist, WeierstrassCurve.Affine.negY]

private lemma twist_equation_iff (E : RatEllipticCurve) (d : ℤ) (x y : ℚ) :
    (E.quadraticTwist d).Equation x y ↔
      y ^ 2 = x ^ 3 + (d : ℚ) ^ 2 * (E.A : ℚ) * x + (d : ℚ) ^ 3 * (E.B : ℚ) := by
  rw [WeierstrassCurve.Affine.equation_iff]
  simp only [RatEllipticCurve.quadraticTwist, zero_mul, add_zero]

private lemma twist_nonsingular_fwd (E : RatEllipticCurve) {d k : ℤ}
    (hd : d ≠ 0) (hk : k ≠ 0) {x y : ℚ}
    (h : (E.quadraticTwist d).Nonsingular x y) :
    (E.quadraticTwist (d * k ^ 2)).Nonsingular ((k : ℚ) ^ 2 * x) ((k : ℚ) ^ 3 * y) := by
  have _ : (E.quadraticTwist d).IsElliptic := E.isElliptic_quadraticTwist hd
  have _ : (E.quadraticTwist (d * k ^ 2)).IsElliptic :=
    E.isElliptic_quadraticTwist (mul_ne_zero hd (pow_ne_zero 2 hk))
  rw [← (E.quadraticTwist (d * k ^ 2)).equation_iff_nonsingular, twist_equation_iff]
  rw [← (E.quadraticTwist d).equation_iff_nonsingular, twist_equation_iff] at h
  push_cast
  linear_combination (k : ℚ) ^ 6 * h

private lemma twist_nonsingular_bwd (E : RatEllipticCurve) {d k : ℤ}
    (hd : d ≠ 0) (hk : k ≠ 0) {x y : ℚ}
    (h : (E.quadraticTwist (d * k ^ 2)).Nonsingular x y) :
    (E.quadraticTwist d).Nonsingular (x / (k : ℚ) ^ 2) (y / (k : ℚ) ^ 3) := by
  have _ : (E.quadraticTwist d).IsElliptic := E.isElliptic_quadraticTwist hd
  have _ : (E.quadraticTwist (d * k ^ 2)).IsElliptic :=
    E.isElliptic_quadraticTwist (mul_ne_zero hd (pow_ne_zero 2 hk))
  rw [← (E.quadraticTwist d).equation_iff_nonsingular, twist_equation_iff]
  rw [← (E.quadraticTwist (d * k ^ 2)).equation_iff_nonsingular, twist_equation_iff] at h
  have hu : (k : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hk
  have hu6 : (k : ℚ) ^ 6 ≠ 0 := pow_ne_zero 6 hu
  apply mul_left_cancel₀ hu6
  have h1 : (k : ℚ) ^ 6 * (y / (k : ℚ) ^ 3) ^ 2 = y ^ 2 := by
    rw [div_pow, ← pow_mul, show 3 * 2 = 6 by rfl, mul_div_cancel₀ _ hu6]
  have h2 : (k : ℚ) ^ 6 * ((x / (k : ℚ) ^ 2) ^ 3 + (d : ℚ) ^ 2 * (E.A : ℚ) * (x / (k : ℚ) ^ 2) +
      (d : ℚ) ^ 3 * (E.B : ℚ)) =
      x ^ 3 + ((d * k ^ 2 : ℤ) : ℚ) ^ 2 * (E.A : ℚ) * x + ((d * k ^ 2 : ℤ) : ℚ) ^ 3 * (E.B : ℚ) := by
    have hu2 : (k : ℚ) ^ 2 ≠ 0 := pow_ne_zero 2 hu
    push_cast
    rw [mul_add, mul_add, div_pow, ← pow_mul, show 2 * 3 = 6 by rfl, mul_div_cancel₀ _ hu6]
    have hmid : (k : ℚ) ^ 6 * ((d : ℚ) ^ 2 * (E.A : ℚ) * (x / (k : ℚ) ^ 2)) =
        ((d : ℚ) * (k : ℚ) ^ 2) ^ 2 * (E.A : ℚ) * x := by
      have : (k : ℚ) ^ 6 * ((d : ℚ) ^ 2 * (E.A : ℚ) * (x / (k : ℚ) ^ 2)) =
          ((d : ℚ) ^ 2 * (E.A : ℚ) * (k : ℚ) ^ 4 * x) * ((k : ℚ) ^ 2 / (k : ℚ) ^ 2) := by ring
      rw [this, div_self hu2]
      ring
    rw [hmid]
    ring
  rw [h1, h2]
  exact h

private lemma twist_slope_scale (E : RatEllipticCurve) {d k : ℤ} (hk : k ≠ 0)
    (x₁ x₂ y₁ y₂ : ℚ) :
    (E.quadraticTwist (d * k ^ 2)).slope ((k : ℚ) ^ 2 * x₁) ((k : ℚ) ^ 2 * x₂)
        ((k : ℚ) ^ 3 * y₁) ((k : ℚ) ^ 3 * y₂) =
      (k : ℚ) * (E.quadraticTwist d).slope x₁ x₂ y₁ y₂ := by
  set u : ℚ := (k : ℚ)
  have hu : u ≠ 0 := Int.cast_ne_zero.mpr hk
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  unfold WeierstrassCurve.Affine.slope
  simp only [twist_negY]
  have hx_iff : u ^ 2 * x₁ = u ^ 2 * x₂ ↔ x₁ = x₂ := mul_right_inj' hu2
  have hy_iff : u ^ 3 * y₁ = -(u ^ 3 * y₂) ↔ y₁ = -y₂ := by
    rw [show -(u ^ 3 * y₂) = u ^ 3 * (-y₂) by ring]
    exact mul_right_inj' hu3
  by_cases hx : x₁ = x₂
  · rw [if_pos (hx_iff.mpr hx), if_pos hx]
    by_cases hy : y₁ = -y₂
    · rw [if_pos (hy_iff.mpr hy), if_pos hy, mul_zero]
    · rw [if_neg (mt hy_iff.mp hy), if_neg hy]
      simp only [RatEllipticCurve.quadraticTwist, mul_zero, zero_mul, add_zero, sub_zero]
      rw [show ((d * k ^ 2 : ℤ) : ℚ) = (d : ℚ) * u ^ 2 by push_cast; rfl]
      have hnum : 3 * (u ^ 2 * x₁) ^ 2 + ((d : ℚ) * u ^ 2) ^ 2 * (E.A : ℚ) =
          u * (u ^ 3 * (3 * x₁ ^ 2 + (d : ℚ) ^ 2 * (E.A : ℚ))) := by ring
      have hden : u ^ 3 * y₁ - -(u ^ 3 * y₁) = u ^ 3 * (y₁ - -y₁) := by ring
      rw [hnum, hden, mul_div_assoc, mul_div_mul_left _ _ hu3]
  · rw [if_neg (mt hx_iff.mp hx), if_neg hx]
    have hnum : u ^ 3 * y₁ - u ^ 3 * y₂ = u * (u ^ 2 * (y₁ - y₂)) := by ring
    have hden : u ^ 2 * x₁ - u ^ 2 * x₂ = u ^ 2 * (x₁ - x₂) := by ring
    rw [hnum, hden, mul_div_assoc, mul_div_mul_left _ _ hu2]

private lemma twistRank_mul_sq (E : RatEllipticCurve) (d k : ℤ) (hd : d ≠ 0) (hk : k ≠ 0) :
    E.twistRank (d * k ^ 2) = E.twistRank d := by
  set u : ℚ := (k : ℚ)
  have hu : u ≠ 0 := Int.cast_ne_zero.mpr hk
  have hu2 : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
  have hu3 : u ^ 3 ≠ 0 := pow_ne_zero 3 hu
  let e : (E.quadraticTwist d).Point ≃+ (E.quadraticTwist (d * k ^ 2)).Point :=
    { toFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (u ^ 2 * x) (u ^ 3 * y) (twist_nonsingular_fwd E hd hk h)
      invFun := fun P => match P with
        | .zero => .zero
        | .some x y h => .some (x / u ^ 2) (y / u ^ 3) (twist_nonsingular_bwd E hd hk h)
      left_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨mul_div_cancel_left₀ x hu2, mul_div_cancel_left₀ y hu3⟩
      right_inv := fun P => by
        cases P with
        | zero => rfl
        | some x y h =>
          simp only [WeierstrassCurve.Affine.Point.some.injEq]
          exact ⟨mul_div_cancel₀ x hu2, mul_div_cancel₀ y hu3⟩
      map_add' := fun P Q => by
        cases P with
        | zero =>
          cases Q <;> rfl
        | some x₁ y₁ h₁ =>
          cases Q with
          | zero => rfl
          | some x₂ y₂ h₂ =>
            have hcond : (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
                u ^ 3 * y₁ = (E.quadraticTwist (d * k ^ 2)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) ↔
                (x₁ = x₂ ∧ y₁ = (E.quadraticTwist d).negY x₂ y₂) := by
              rw [twist_negY, twist_negY, mul_right_inj' hu2,
                  show -(u ^ 3 * y₂) = u ^ 3 * (-y₂) by ring, mul_right_inj' hu3]
            by_cases hxy : x₁ = x₂ ∧ y₁ = (E.quadraticTwist d).negY x₂ y₂
            · have hxy' := hcond.mpr hxy
              rw [WeierstrassCurve.Affine.Point.add_of_Y_eq hxy.1 hxy.2,
                  WeierstrassCurve.Affine.Point.add_of_Y_eq hxy'.1 hxy'.2]
              rfl
            · have hxy' : ¬ (u ^ 2 * x₁ = u ^ 2 * x₂ ∧
                  u ^ 3 * y₁ = (E.quadraticTwist (d * k ^ 2)).negY (u ^ 2 * x₂) (u ^ 3 * y₂)) :=
                mt hcond.mp hxy
              rw [WeierstrassCurve.Affine.Point.add_some hxy,
                  WeierstrassCurve.Affine.Point.add_some hxy']
              simp only [WeierstrassCurve.Affine.Point.some.injEq]
              rw [twist_slope_scale E hk x₁ x₂ y₁ y₂]
              constructor
              · simp [RatEllipticCurve.quadraticTwist, WeierstrassCurve.Affine.addX]
                ring
              · simp [RatEllipticCurve.quadraticTwist, WeierstrassCurve.Affine.addY,
                  WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.addX,
                  WeierstrassCurve.Affine.negY]
                ring }
  exact (e.toIntLinearEquiv.finrank_eq).symm

private lemma exists_squarefree_mul_sq :
    ∀ n : ℕ, 0 < n → ∃ r k : ℕ, Squarefree r ∧ 0 < k ∧ n = r * k ^ 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hsq : Squarefree n
    · exact ⟨n, 1, hsq, Nat.one_pos, by ring⟩
    · unfold Squarefree at hsq
      push Not at hsq
      obtain ⟨p, hp_dvd, hp_nu⟩ := hsq
      have hp_ne0 : p ≠ 0 := by
        intro h0
        rw [h0, mul_zero, zero_dvd_iff] at hp_dvd
        omega
      have hp_ne1 : p ≠ 1 := fun h1 => hp_nu (h1 ▸ isUnit_one)
      have hp2 : 2 ≤ p := by omega
      obtain ⟨m, hm⟩ := hp_dvd
      have hm_pos : 0 < m := by
        by_contra h0
        have hm0 : m = 0 := by omega
        rw [hm0, mul_zero] at hm
        omega
      have hm_lt : m < n := by
        have h4 : 4 ≤ p * p := by nlinarith
        nlinarith
      obtain ⟨r, k, hr, hk, rfl⟩ := ih m hm_lt hm_pos
      refine ⟨r, p * k, hr, Nat.mul_pos (by omega) hk, ?_⟩
      rw [hm]
      ring

private lemma ncard_biUnion_finset_le {α β : Type*} [DecidableEq α]
    (s : Finset α) (f : α → Set β) :
    (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
  induction s using Finset.induction_on with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hunion : (⋃ x ∈ insert a s, f x) = f a ∪ ⋃ x ∈ s, f x := by
      ext y
      simp
    rw [hunion]
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)

private lemma sum_telescope_le (M : ℕ) (hM : 1 ≤ M) (H : ℕ) :
    ∑ k ∈ Finset.Icc (M + 1) H, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) ≤ 1 / (M : ℝ) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
  by_cases hHM : H ≤ M
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    positivity
  · have hrec : ∀ n : ℕ, M ≤ n →
        ∑ k ∈ Finset.Icc (M + 1) n, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) =
          1 / (M : ℝ) - 1 / (n : ℝ) := by
      intro n
      induction n with
      | zero => omega
      | succ m ihm =>
        intro hMm
        by_cases hmeq : m < M
        · have : m + 1 = M := by omega
          subst this
          rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, sub_self]
        · have hins : Finset.Icc (M + 1) (m + 1) = insert (m + 1) (Finset.Icc (M + 1) m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : m + 1 ∉ Finset.Icc (M + 1) m := by simp only [Finset.mem_Icc]; omega
          rw [hins, Finset.sum_insert hnot, ihm (by omega),
              show ((m + 1 - 1 : ℕ) : ℝ) = (m : ℝ) by simp]
          ring
    rw [hrec H (by omega)]
    linarith [show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity]

private lemma squarefree_sieve_bound (E : RatEllipticCurve) (H M : ℕ) (hM : 1 ≤ M) :
    ({d ∈ twistIndexLE H | 2 ≤ E.twistRank d}.ncard : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 M,
        ({s ∈ twistIndexLE (H / k ^ 2) | Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ)) +
      2 * (H : ℝ) / (M : ℝ) := by
  let A := {d ∈ twistIndexLE H | 2 ≤ E.twistRank d}
  let S (k : ℕ) : Set ℤ :=
    (fun s : ℤ => s * (k : ℤ) ^ 2) ''
      {s ∈ twistIndexLE (H / k ^ 2) | Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}
  let T (k : ℕ) : Set ℤ :=
    (fun q : ℤ => q * (k : ℤ) ^ 2) '' twistIndexLE (H / k ^ 2)
  have hcover : A ⊆ (⋃ k ∈ Finset.Icc 1 M, S k) ∪ (⋃ k ∈ Finset.Icc (M + 1) H, T k) := by
    intro d ⟨⟨hd0, hdH⟩, hrk⟩
    have hdabs_pos : 0 < d.natAbs := Int.natAbs_pos.mpr hd0
    obtain ⟨r, k, hsq_r, hk_pos, hfac⟩ := exists_squarefree_mul_sq d.natAbs hdabs_pos
    let s : ℤ := if 0 ≤ d then (r : ℤ) else -(r : ℤ)
    have hs_abs : s.natAbs = r := by
      by_cases h0 : 0 ≤ d <;> simp [s, h0]
    have hr_pos : 0 < r := by
      by_contra h0
      have hr0 : r = 0 := by omega
      rw [hr0, zero_mul] at hfac
      omega
    have hs_ne0 : s ≠ 0 := by
      intro hs0
      have : s.natAbs = 0 := by rw [hs0]; rfl
      omega
    have hd_eq : d = s * (k : ℤ) ^ 2 := by
      by_cases h0 : 0 ≤ d
      · simp only [s, if_pos h0]
        have h1 : d = (d.natAbs : ℤ) := by rw [← Int.abs_eq_natAbs, abs_of_nonneg h0]
        rw [h1, hfac]
        push_cast
        ring
      · simp only [s, if_neg h0]
        have h1 : -d = (d.natAbs : ℤ) := by
          rw [← Int.abs_eq_natAbs, abs_of_nonpos (le_of_not_ge h0)]
        have h2 : d = -(d.natAbs : ℤ) := by linarith
        rw [h2, hfac]
        push_cast
        ring
    have hk_ne0 : (k : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hk_pos.ne'
    have hrank_s : 2 ≤ E.twistRank s := by
      rw [hd_eq, twistRank_mul_sq E s (k : ℤ) hs_ne0 hk_ne0] at hrk
      exact hrk
    have hd_le_H : d.natAbs ≤ H := by
      have : (d.natAbs : ℤ) ≤ (H : ℤ) := by rwa [← Int.abs_eq_natAbs]
      exact_mod_cast this
    have hs_le_div : |s| ≤ ((H / k ^ 2 : ℕ) : ℤ) := by
      rw [Int.abs_eq_natAbs, hs_abs]
      have hk2_pos : 0 < k ^ 2 := by positivity
      have hr_le : r ≤ H / k ^ 2 := (Nat.le_div_iff_mul_le hk2_pos).mpr (hfac ▸ hd_le_H)
      exact_mod_cast hr_le
    have hs_mem : s ∈ twistIndexLE (H / k ^ 2) := ⟨hs_ne0, hs_le_div⟩
    by_cases hkM : k ≤ M
    · refine Or.inl (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨hk_pos, hkM⟩) ?_)
      exact ⟨s, ⟨hs_mem, hs_abs ▸ hsq_r, hrank_s⟩, hd_eq.symm⟩
    · have hk_le_H : k ≤ H := by
        have h1 : k ≤ k ^ 2 := by nlinarith
        have h2 : k ^ 2 ≤ r * k ^ 2 := Nat.le_mul_of_pos_left _ hr_pos
        omega
      refine Or.inr (Set.mem_biUnion (Finset.mem_Icc.mpr ⟨by omega, hk_le_H⟩) ?_)
      exact ⟨s, hs_mem, hd_eq.symm⟩
  have hfin_S : (⋃ k ∈ Finset.Icc 1 M, S k).Finite :=
    (Finset.Icc 1 M).finite_toSet.biUnion fun k _ =>
      ((OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.finite_twistIndexLE
          (H / k ^ 2)).subset fun _ hx => hx.1).image _
  have hfin_T : (⋃ k ∈ Finset.Icc (M + 1) H, T k).Finite :=
    (Finset.Icc (M + 1) H).finite_toSet.biUnion fun k _ =>
      (OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.finite_twistIndexLE
        (H / k ^ 2)).image _
  have hnat : A.ncard ≤
      (∑ k ∈ Finset.Icc 1 M,
        {s ∈ twistIndexLE (H / k ^ 2) | Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard) +
      (∑ k ∈ Finset.Icc (M + 1) H, 2 * (H / k ^ 2)) := by
    calc A.ncard
        ≤ ((⋃ k ∈ Finset.Icc 1 M, S k) ∪ (⋃ k ∈ Finset.Icc (M + 1) H, T k)).ncard :=
          Set.ncard_le_ncard hcover (hfin_S.union hfin_T)
      _ ≤ (⋃ k ∈ Finset.Icc 1 M, S k).ncard + (⋃ k ∈ Finset.Icc (M + 1) H, T k).ncard :=
          Set.ncard_union_le _ _
      _ ≤ (∑ k ∈ Finset.Icc 1 M, (S k).ncard) + (∑ k ∈ Finset.Icc (M + 1) H, (T k).ncard) :=
          Nat.add_le_add (ncard_biUnion_finset_le _ _) (ncard_biUnion_finset_le _ _)
      _ ≤ (∑ k ∈ Finset.Icc 1 M,
            {s ∈ twistIndexLE (H / k ^ 2) | Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard) +
          (∑ k ∈ Finset.Icc (M + 1) H, 2 * (H / k ^ 2)) := by
        refine Nat.add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun k _ => ?_)
        · exact Set.ncard_image_le
            ((OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.finite_twistIndexLE
              (H / k ^ 2)).subset fun _ hx => hx.1)
        · rw [← ncard_twistIndexLE (H / k ^ 2)]
          exact Set.ncard_image_le
            (OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1.finite_twistIndexLE
              (H / k ^ 2))
  have hreal : (A.ncard : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 M,
        ({s ∈ twistIndexLE (H / k ^ 2) | Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard : ℝ)) +
      (∑ k ∈ Finset.Icc (M + 1) H, (2 * ((H / k ^ 2 : ℕ) : ℝ))) := by
    have hcast : ((A.ncard : ℕ) : ℝ) ≤
        (((∑ k ∈ Finset.Icc 1 M,
          {s ∈ twistIndexLE (H / k ^ 2) | Squarefree s.natAbs ∧ 2 ≤ E.twistRank s}.ncard) +
        (∑ k ∈ Finset.Icc (M + 1) H, 2 * (H / k ^ 2)) : ℕ) : ℝ) := by exact_mod_cast hnat
    simpa only [Nat.cast_add, Nat.cast_sum, Nat.cast_mul, Nat.cast_ofNat] using hcast
  have htail :
      (∑ k ∈ Finset.Icc (M + 1) H, (2 * ((H / k ^ 2 : ℕ) : ℝ))) ≤ 2 * (H : ℝ) / (M : ℝ) := by
    have hstep : ∀ k ∈ Finset.Icc (M + 1) H,
        2 * ((H / k ^ 2 : ℕ) : ℝ) ≤
          2 * (H : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
      intro k hk
      obtain ⟨hk_lo, _⟩ := Finset.mem_Icc.mp hk
      have hk2 : 2 ≤ k := by omega
      have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
      have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
      have hdiv_le : ((H / k ^ 2 : ℕ) : ℝ) ≤ (H : ℝ) / ((k : ℝ) ^ 2) := by
        rw [le_div_iff₀ (by positivity)]
        have hnat_le : (H / k ^ 2) * k ^ 2 ≤ H := Nat.div_mul_le_self H (k ^ 2)
        exact_mod_cast hnat_le
      have hdiff_eq : 1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ) =
          1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        have hksub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
        rw [div_sub_div _ _ hk1_pos.ne' hk_pos.ne']
        congr 1
        linarith
      have hrecip : 1 / ((k : ℝ) ^ 2) ≤ 1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ)) := by
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast (Nat.sub_le k 1)
        nlinarith
      rw [hdiff_eq]
      have hH0 : (0 : ℝ) ≤ (H : ℝ) := Nat.cast_nonneg H
      calc 2 * ((H / k ^ 2 : ℕ) : ℝ)
          ≤ 2 * ((H : ℝ) / ((k : ℝ) ^ 2)) := by linarith
        _ = 2 * (H : ℝ) * (1 / ((k : ℝ) ^ 2)) := by ring
        _ ≤ 2 * (H : ℝ) * (1 / (((k - 1 : ℕ) : ℝ) * (k : ℝ))) :=
            mul_le_mul_of_nonneg_left hrecip (by positivity)
    calc ∑ k ∈ Finset.Icc (M + 1) H, (2 * ((H / k ^ 2 : ℕ) : ℝ))
        ≤ ∑ k ∈ Finset.Icc (M + 1) H, (2 * (H : ℝ) * (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ))) :=
          Finset.sum_le_sum hstep
      _ = 2 * (H : ℝ) * ∑ k ∈ Finset.Icc (M + 1) H, (1 / ((k - 1 : ℕ) : ℝ) - 1 / (k : ℝ)) := by
          rw [Finset.mul_sum]
      _ ≤ 2 * (H : ℝ) * (1 / (M : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_telescope_le M hM H) (by positivity)
      _ = 2 * (H : ℝ) / (M : ℝ) := by ring
  linarith

end OMA.GoldfeldSquarefreeSieveH1

open OMA.GoldfeldSquarefreeSieveH1 in
theorem OMA.solution :
    OMA.R_EllipticCurveRank_RatEllipticCurve_goldfeld_conjecture_R1_H1_R1.H1 :=
  ⟨twistRank_mul_sq, squarefree_sieve_bound⟩
