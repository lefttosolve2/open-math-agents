import OMAStatements.S_mo_396945

/-!
Quadratic programs that are convex on the feasible region (MathOverflow 396945).

Let `P` be the (nonempty) feasible polyhedron and assume the cost is midpoint convex on `P`.

* Relative interior point: for each non-always-tight constraint `i` pick `y i ∈ P` with
  `a i (y i) < b i` (and `y i = xs` otherwise). The average `x₀ = (m+1)⁻¹ • (xs + ∑ y i)` lies in
  `P` and is strictly feasible for every non-always-tight constraint.
* Every `x ∈ P` differs from `x₀` by a vector killed by all always-tight constraints.
* For `v` in the direction space, the slack of `x₀` lets us choose `l > 0` (eventually in
  `atTop`) with `x₀ ± l⁻¹ • v ∈ P`. Midpoint convexity at these two points gives
  `0 ≤ Q w w` for `w = l⁻¹ • v`, hence `0 ≤ Q v v`.
* Expanding the quadratic form, `cost (x₀ + v) = cost x₀ + cost' v` with the linear part
  `c' = Q x₀ + Q.flip x₀ + c`.
-/

namespace OMA.S_mo_396945.Proof
open OMA.S_mo_396945

theorem main' {K E : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    [AddCommGroup E] [Module K E] {m : ℕ}
    (a : Fin m → E →ₗ[K] K) (b : Fin m → K)
    (Q : E →ₗ[K] E →ₗ[K] K) (c : E →ₗ[K] K)
    (hne : (feasible a b).Nonempty)
    (hconv : ∀ x ∈ feasible a b, ∀ y ∈ feasible a b,
      cost Q c ((2 : K)⁻¹ • (x + y)) ≤ (cost Q c x + cost Q c y) / 2) :
    ∃ x₀ ∈ feasible a b,
      (∀ i, ¬ AlwaysTight a b i → a i x₀ < b i) ∧
      (∀ x ∈ feasible a b, x - x₀ ∈ directions a b) ∧
      (∀ v ∈ directions a b, 0 ≤ Q v v) ∧
      ∃ c' : E →ₗ[K] K, ∀ v, cost Q c (x₀ + v) = cost Q c x₀ + cost Q c' v := by
  obtain ⟨xs, hxs⟩ := hne
  have hy : ∀ i, ∃ y ∈ feasible a b, ¬ AlwaysTight a b i → a i y < b i := by
    intro i
    by_cases h : AlwaysTight a b i
    · exact ⟨xs, hxs, fun h' => absurd h h'⟩
    · unfold AlwaysTight at h
      push Not at h
      obtain ⟨y, hyP, hyne⟩ := h
      exact ⟨y, hyP, fun _ => lt_of_le_of_ne (hyP i) hyne⟩
  choose y hyP hylt using hy
  have hMpos : (0 : K) < (m : K) + 1 := by positivity
  have hax : ∀ j, a j (((m : K) + 1)⁻¹ • (xs + ∑ i, y i)) =
      ((m : K) + 1)⁻¹ * (a j xs + ∑ i, a j (y i)) := by
    intro j
    rw [map_smul, smul_eq_mul, map_add, map_sum]
  have hsumb : ∀ j, ∑ _i : Fin m, b j = (m : K) * b j := by
    intro j; simp
  have hle : ∀ j, a j (((m : K) + 1)⁻¹ • (xs + ∑ i, y i)) ≤ b j := by
    intro j
    have h1 : a j xs + ∑ i, a j (y i) ≤ ((m : K) + 1) * b j := by
      have h2 := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hyP i j)
      rw [hsumb] at h2
      have h3 : a j xs ≤ b j := hxs j
      rw [add_mul, one_mul]; linarith
    rw [hax]
    calc ((m : K) + 1)⁻¹ * (a j xs + ∑ i, a j (y i))
        ≤ ((m : K) + 1)⁻¹ * (((m : K) + 1) * b j) :=
          mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hMpos.le)
      _ = b j := inv_mul_cancel_left₀ hMpos.ne' _
  have hlt : ∀ j, ¬ AlwaysTight a b j → a j (((m : K) + 1)⁻¹ • (xs + ∑ i, y i)) < b j := by
    intro j hj
    have h1 : a j xs + ∑ i, a j (y i) < ((m : K) + 1) * b j := by
      have h2 := Finset.sum_lt_sum (fun i (_ : i ∈ Finset.univ) => hyP i j)
        ⟨j, Finset.mem_univ _, hylt j hj⟩
      rw [hsumb] at h2
      have h3 : a j xs ≤ b j := hxs j
      rw [add_mul, one_mul]; linarith
    rw [hax]
    calc ((m : K) + 1)⁻¹ * (a j xs + ∑ i, a j (y i))
        < ((m : K) + 1)⁻¹ * (((m : K) + 1) * b j) :=
          mul_lt_mul_of_pos_left h1 (inv_pos.2 hMpos)
      _ = b j := inv_mul_cancel_left₀ hMpos.ne' _
  generalize ((m : K) + 1)⁻¹ • (xs + ∑ i, y i) = x₀ at hle hlt
  have hx₀ : x₀ ∈ feasible a b := hle
  have hdir : ∀ x ∈ feasible a b, x - x₀ ∈ directions a b := by
    intro x hx
    unfold directions
    rw [Submodule.mem_iInf]
    rintro ⟨i, hi⟩
    rw [LinearMap.mem_ker, map_sub, hi x hx, hi x₀ hx₀, sub_self]
  have hpsd : ∀ v ∈ directions a b, 0 ≤ Q v v := by
    intro v hv
    have hvt : ∀ i, AlwaysTight a b i → a i v = 0 := by
      intro i hi
      unfold directions at hv
      rw [Submodule.mem_iInf] at hv
      exact hv ⟨i, hi⟩
    have hev : ∀ᶠ l in Filter.atTop, (0 : K) < l ∧
        ∀ i, ¬ AlwaysTight a b i → |a i v| ≤ l * (b i - a i x₀) := by
      refine (Filter.eventually_gt_atTop (0 : K)).and (Filter.eventually_all.2 fun i => ?_)
      by_cases hi : AlwaysTight a b i
      · exact Filter.Eventually.of_forall fun _ h => absurd hi h
      · have hs : 0 < b i - a i x₀ := sub_pos.2 (hlt i hi)
        refine (Filter.eventually_ge_atTop (|a i v| / (b i - a i x₀))).mono fun l hl _ => ?_
        calc |a i v| = |a i v| / (b i - a i x₀) * (b i - a i x₀) :=
              (div_mul_cancel₀ _ hs.ne').symm
          _ ≤ l * (b i - a i x₀) := mul_le_mul_of_nonneg_right hl hs.le
    obtain ⟨l, hl0, hl⟩ := hev.exists
    have hwa : ∀ i, |a i (l⁻¹ • v)| ≤ b i - a i x₀ := by
      intro i
      have e : a i (l⁻¹ • v) = l⁻¹ * a i v := by simp
      rw [e, abs_mul, abs_of_pos (inv_pos.2 hl0)]
      by_cases hi : AlwaysTight a b i
      · rw [hvt i hi, abs_zero, mul_zero]; exact sub_nonneg.2 (hle i)
      · calc l⁻¹ * |a i v| ≤ l⁻¹ * (l * (b i - a i x₀)) :=
              mul_le_mul_of_nonneg_left (hl i hi) (inv_nonneg.2 hl0.le)
          _ = b i - a i x₀ := inv_mul_cancel_left₀ hl0.ne' _
    generalize hw : l⁻¹ • v = w at hwa
    have hp : x₀ + w ∈ feasible a b := by
      show ∀ i, a i (x₀ + w) ≤ b i
      intro i
      rw [map_add]
      have h1 := hwa i
      have h2 := le_abs_self (a i w)
      linarith
    have hm : x₀ - w ∈ feasible a b := by
      show ∀ i, a i (x₀ - w) ≤ b i
      intro i
      rw [map_sub]
      have h1 := hwa i
      have h2 := neg_abs_le (a i w)
      linarith
    have hmid : (2 : K)⁻¹ • ((x₀ + w) + (x₀ - w)) = x₀ := by
      rw [show (x₀ + w) + (x₀ - w) = (2 : K) • x₀ by rw [two_smul]; abel, smul_smul,
        inv_mul_cancel₀ two_ne_zero, one_smul]
    have h := hconv _ hp _ hm
    rw [hmid] at h
    simp only [cost, map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply] at h
    have hww : 0 ≤ Q w w := by linarith
    rw [← hw] at hww
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul] at hww
    by_contra hq
    push Not at hq
    have : l⁻¹ * (l⁻¹ * Q v v) < 0 :=
      mul_neg_of_pos_of_neg (inv_pos.2 hl0) (mul_neg_of_pos_of_neg (inv_pos.2 hl0) hq)
    linarith
  refine ⟨x₀, hx₀, hlt, hdir, hpsd, Q x₀ + Q.flip x₀ + c, fun v => ?_⟩
  simp only [cost, map_add, LinearMap.add_apply, LinearMap.flip_apply]
  ring

end OMA.S_mo_396945.Proof

theorem OMA.solution : type_of% @OMA.S_mo_396945.main := by
  exact fun a b Q c hne hconv => OMA.S_mo_396945.Proof.main' a b Q c hne hconv
