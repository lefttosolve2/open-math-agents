import OMAStatements.S_mo_309424

/-!
Proof of `OMA.S_mo_309424.main` (MathOverflow 309424):
1. Using `EuclideanSpace.dist_sq_eq`, `dist (embed (p / q)) (embed 1) ^ 2` expands to
   `∑ a : S, (√(q a) * (p a / q a) - √(q a)) ^ 2 = ∑ a : S, (p a - q a) ^ 2 / q a = chi`.
2. Since every summand of `chi` is nonnegative, `chi = 0` iff `p i j = r i * c j` on `S`,
   which extends to all `(i, j)` because `r i = 0` or `c j = 0` forces `p i j = 0`.
3. Independence `p i j = r i * c j` is equivalent to `p i j = c j * v i` for a probability
   vector `v` (taking `v = r`, and conversely summing over `j` forces `v = r`).
4. On `S`, `l ≤ q a ≤ u` yields the two-sided bound `(∑ (p - q)^2) / u ≤ chi ≤ (∑ (p - q)^2) / l`.
-/

open scoped BigOperators Classical

theorem OMA.solution : type_of% @OMA.S_mo_309424.main := by
  intro I J _ _ p hp ht
  dsimp only
  let r : I → ℝ := fun i => ∑ j, p i j
  let c : J → ℝ := fun j => ∑ i, p i j
  let q : I × J → ℝ := fun a => r a.1 * c a.2
  let S := {a : I × J // 0 < q a}
  let chi : ℝ := ∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val
  let embed : (S → ℝ) → EuclideanSpace ℝ S :=
    fun f => WithLp.toLp 2 (fun a => Real.sqrt (q a.val) * f a)
  have hr_nonneg : ∀ i, 0 ≤ r i := fun i => Finset.sum_nonneg fun j _ => hp i j
  have hc_nonneg : ∀ j, 0 ≤ c j := fun j => Finset.sum_nonneg fun i _ => hp i j
  have h1 : chi = dist (embed (fun a => p a.val.1 a.val.2 / q a.val)) (embed (fun _ => 1)) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq]
    refine Finset.sum_congr rfl fun a _ => ?_
    change (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val =
      dist (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val)) (Real.sqrt (q a.val) * 1) ^ 2
    rw [Real.dist_eq, sq_abs]
    have hq : 0 < q a.val := a.2
    have hsq : Real.sqrt (q a.val) ^ 2 = q a.val := Real.sq_sqrt hq.le
    have hfac :
        (Real.sqrt (q a.val) * (p a.val.1 a.val.2 / q a.val) - Real.sqrt (q a.val) * 1) ^ 2 =
        Real.sqrt (q a.val) ^ 2 * (p a.val.1 a.val.2 / q a.val - 1) ^ 2 := by
      ring
    rw [hfac, hsq]
    field_simp [hq.ne']
  have h2 : chi = 0 ↔ ∀ i j, p i j = r i * c j := by
    have hnonneg : ∀ a ∈ (Finset.univ : Finset S), 0 ≤ (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val :=
      fun a _ => div_nonneg (sq_nonneg _) a.2.le
    rw [show chi = ∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2 / q a.val from rfl,
      Finset.sum_eq_zero_iff_of_nonneg hnonneg]
    constructor
    · intro h i j
      by_cases hq : 0 < r i * c j
      · have h0 := h ⟨(i, j), hq⟩ (Finset.mem_univ _)
        rw [div_eq_zero_iff] at h0
        rcases h0 with hsq | hq0
        · exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
        · exact absurd hq0 hq.ne'
      · have hq0 : r i * c j = 0 :=
          le_antisymm (not_lt.mp hq) (mul_nonneg (hr_nonneg i) (hc_nonneg j))
        rw [hq0]
        rcases mul_eq_zero.mp hq0 with hr0 | hc0
        · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun j' _ => hp i j').mp hr0
          exact hall j (Finset.mem_univ j)
        · have hall := (Finset.sum_eq_zero_iff_of_nonneg fun i' _ => hp i' j).mp hc0
          exact hall i (Finset.mem_univ i)
    · intro h a _
      have ha : p a.val.1 a.val.2 = q a.val := h a.val.1 a.val.2
      rw [ha, sub_self, zero_pow two_ne_zero, zero_div]
  have h3 : chi = 0 ↔ ∃ v : I → ℝ, (∀ i, 0 ≤ v i) ∧ (∑ i, v i = 1) ∧
      ∀ i j, p i j = c j * v i := by
    rw [h2]
    constructor
    · intro h
      refine ⟨r, hr_nonneg, ?_, fun i j => by rw [h i j, mul_comm]⟩
      change ∑ i, ∑ j, p i j = 1
      rw [Finset.sum_comm]
      exact ht
    · rintro ⟨v, _, _, hv⟩ i j
      have hri : r i = v i := by
        change ∑ j', p i j' = v i
        simp_rw [hv i]
        rw [← Finset.sum_mul]
        have hcsum : ∑ j', c j' = 1 := ht
        rw [hcsum, one_mul]
      rw [hv i j, hri, mul_comm]
  have h4 : ∀ l u : ℝ, 0 < l → 0 < u → (∀ a : S, l ≤ q a.val ∧ q a.val ≤ u) →
      (∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2) / u ≤ chi ∧
      chi ≤ (∑ a : S, (p a.val.1 a.val.2 - q a.val) ^ 2) / l := by
    intro l u hl _ hlu
    constructor
    · rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) a.2 (hlu a).2
    · rw [Finset.sum_div]
      refine Finset.sum_le_sum fun a _ => ?_
      exact div_le_div_of_nonneg_left (sq_nonneg _) hl (hlu a).1
  exact ⟨h1, h2, h3, h4⟩
