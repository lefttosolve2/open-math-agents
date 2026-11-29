import OMAStatements.S_oeis_a014153
import Mathlib

/-!
# Proof of OEIS A014153

We prove that for all `k : ℕ`, `a k = (t 2 (k + 3) : ℚ)`, where `a k` is the coefficient of `X^k`
in `((1 - X)^2 * ∏ m ∈ Finset.range k, (1 - X^(m + 1)))⁻¹` and
`t 2 (k + 3) = ∑ i ∈ Finset.range (k + 4), ∑ j ∈ Finset.range 3, s 2 j * C i j * p (k + 1 - i)`.

The proof proceeds in two parts:
1. Evaluate the inner sum `∑ j ∈ Finset.range 3, s 2 j * C i j = i` directly using the values of
   `s 2 j` and `Nat.multichoose`, then reindex to obtain
   `t 2 (k + 3) = ∑ j ∈ Finset.range (k + 1), (j + 1) * p(k - j)`.
2. Identify the power series inverse `((1 - X)^2 * ∏ m ∈ Finset.range k, (1 - X^(m + 1)))⁻¹` as
   `(∑ j ≥ 0, (j + 1) X^j) * ∏ m ∈ Finset.range k, (∑ c ≥ 0, X^(c * (m + 1)))`, show by induction
   on `N` that the `m`-th coefficient of the product counts partitions of `m` into parts `≤ N`,
   and extract the `k`-th coefficient via `PowerSeries.coeff_mul`.
-/

namespace OMA.S_oeis_a014153.Proof

open PowerSeries

private lemma multichoose_two (i : ℕ) : Nat.multichoose 2 i = i + 1 := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Nat.multichoose_succ_succ, Nat.multichoose_one, ih]
    omega

private lemma s_two_zero : s 2 0 = 0 := by decide
private lemma s_two_one : s 2 1 = -1 := by decide
private lemma s_two_two : s 2 2 = 1 := by decide

private lemma inner_sum_two (i : ℕ) :
    ∑ j ∈ Finset.range 3, s 2 j * C i j = (i : ℤ) := by
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  rw [s_two_zero, s_two_one, s_two_two]
  unfold C
  rw [Nat.multichoose_one, multichoose_two]
  push_cast
  ring

private lemma t_two_eq (k : ℕ) :
    t 2 (k + 3) =
      ∑ j ∈ Finset.range (k + 1),
        ((j + 1 : ℕ) : ℤ) * (Fintype.card (Nat.Partition (k - j)) : ℤ) := by
  unfold t
  have h1 : ∀ i : ℕ,
      ∑ j ∈ Finset.range (2 + 1), s 2 j * C i j * p ((↑(k + 3) : ℤ) - ↑(2 : ℕ) - ↑i) =
        (i : ℤ) * p ((k + 1 : ℤ) - i) := by
    intro i
    rw [← Finset.sum_mul, inner_sum_two]
    congr 2
    push_cast
    ring
  simp_rw [h1]
  rw [show k + 3 + 1 = (k + 3) + 1 by rfl, Finset.sum_range_succ']
  rw [Nat.cast_zero, zero_mul, add_zero]
  rw [Finset.sum_range_succ, Finset.sum_range_succ]
  have hp1 : p ((k + 1 : ℤ) - ↑(k + 1 + 1)) = 0 := by
    unfold p
    rw [if_pos]
    omega
  have hp2 : p ((k + 1 : ℤ) - ↑(k + 2 + 1)) = 0 := by
    unfold p
    rw [if_pos]
    omega
  rw [hp1, hp2, mul_zero, mul_zero, add_zero, add_zero]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  congr 1
  unfold p
  have hnn : ¬ ((k + 1 : ℤ) - ↑(j + 1) < 0) := by omega
  rw [if_neg hnn]
  have hto : ((k + 1 : ℤ) - ↑(j + 1)).toNat = k - j := by omega
  rw [hto]

private noncomputable def F : ℚ⟦X⟧ := PowerSeries.mk (fun n => (n + 1 : ℚ))

private lemma one_sub_X_sq_mul_F : ((1 - X) ^ 2 : ℚ⟦X⟧) * F = 1 := by
  ext n
  have hsq : ((1 - X) ^ 2 : ℚ⟦X⟧) * F = F - (2 : ℚ) • (X * F) + X ^ 2 * F := by
    have : ((1 - X) ^ 2 : ℚ⟦X⟧) = 1 - (2 : ℚ) • X + X ^ 2 := by
      simp [sq, sub_mul, mul_sub, two_smul]
      ring
    rw [this]
    simp [add_mul, sub_mul]
  rw [hsq, map_add, map_sub, map_smul, coeff_one]
  rcases n with _ | _ | n
  · rw [if_pos rfl, coeff_zero_X_mul, sq, mul_assoc, coeff_zero_X_mul, F, coeff_mk]
    norm_num
  · rw [if_neg (by omega), coeff_succ_X_mul, sq, mul_assoc, coeff_succ_X_mul, coeff_zero_X_mul,
      F, coeff_mk, coeff_mk]
    norm_num
  · rw [if_neg (by omega)]
    have h1 : coeff (n + 2) (X * F) = (n + 2 : ℚ) := by
      rw [coeff_succ_X_mul, F, coeff_mk]
      push_cast
      ring
    have h2 : coeff (n + 2) (X ^ 2 * F) = (n + 1 : ℚ) := by
      rw [sq, mul_assoc, coeff_succ_X_mul, coeff_succ_X_mul, F, coeff_mk]
    have h0 : coeff (n + 2) F = (n + 3 : ℚ) := by
      rw [F, coeff_mk]
      push_cast
      ring
    rw [h0, h1, h2, smul_eq_mul]
    ring

private noncomputable def geom (d : ℕ) : ℚ⟦X⟧ :=
  PowerSeries.mk (fun m => if d ∣ m then (1 : ℚ) else 0)

private lemma one_sub_X_pow_mul_geom (r : ℕ) :
    (1 - X ^ (r + 1) : ℚ⟦X⟧) * geom (r + 1) = 1 := by
  ext m
  rw [sub_mul, one_mul, map_sub, coeff_one]
  by_cases hm : m < r + 1
  · have hzero : coeff m (X ^ (r + 1) * geom (r + 1)) = 0 := by
      rw [coeff_X_pow_mul', if_neg (not_le.mpr hm)]
    rw [hzero, sub_zero, geom, coeff_mk]
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · rw [if_neg hm0, if_neg]
      intro hd
      exact hm0 (Nat.eq_zero_of_dvd_of_lt hd hm)
  · have hle : r + 1 ≤ m := not_lt.mp hm
    have hm0 : m ≠ 0 := by omega
    rw [if_neg hm0, coeff_X_pow_mul', if_pos hle, geom, coeff_mk, coeff_mk]
    have hdvd : (r + 1) ∣ (m - (r + 1)) ↔ (r + 1) ∣ m :=
      ⟨fun h => by
        have h' := dvd_add h (dvd_refl (r + 1))
        rwa [Nat.sub_add_cancel hle] at h',
       fun h => Nat.dvd_sub h (dvd_refl (r + 1))⟩
    by_cases h : (r + 1) ∣ m
    · rw [if_pos h, if_pos (hdvd.mpr h), sub_self]
    · rw [if_neg h, if_neg (fun h' => h (hdvd.mp h')), sub_self]

private lemma prod_mul_geom (N : ℕ) :
    (∏ r ∈ Finset.range N, (1 - X ^ (r + 1) : ℚ⟦X⟧)) *
      (∏ r ∈ Finset.range N, geom (r + 1)) = 1 := by
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro r _
  exact one_sub_X_pow_mul_geom r

private def boundedPartEquiv (N m : ℕ) :
    { q : Nat.Partition m // ∀ x ∈ q.parts, x ≤ N + 1 } ≃
      Σ c : Fin (m / (N + 1) + 1),
        { q : Nat.Partition (m - c.1 * (N + 1)) // ∀ x ∈ q.parts, x ≤ N } where
  toFun := fun ⟨q, hq⟩ =>
    let c := q.parts.count (N + 1)
    have hcm : c * (N + 1) ≤ m := by
      have hsub : Multiset.replicate c (N + 1) ≤ q.parts :=
        Multiset.le_count_iff_replicate_le.mp le_rfl
      obtain ⟨s, hs⟩ := Multiset.le_iff_exists_add.mp hsub
      calc c * (N + 1) = (Multiset.replicate c (N + 1)).sum := by simp
        _ ≤ (Multiset.replicate c (N + 1) + s).sum := by
          rw [Multiset.sum_add]
          exact Nat.le_add_right _ _
        _ = q.parts.sum := by rw [← hs]
        _ = m := q.parts_sum
    have hc_lt : c < m / (N + 1) + 1 := by
      have : c ≤ m / (N + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mpr hcm
      omega
    have hsplit : q.parts = q.parts.filter (· ≤ N) + Multiset.replicate c (N + 1) := by
      ext a
      rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
      by_cases ha : a ≤ N
      · have hne : N + 1 ≠ a := by omega
        simp [ha, hne]
      · by_cases ha' : a = N + 1
        · subst ha'
          simp [ha, c]
        · have hne : N + 1 ≠ a := Ne.symm ha'
          have hmem : a ∉ q.parts := fun hmem => by
            have := hq a hmem
            omega
          simp [ha, hne, Multiset.count_eq_zero.mpr hmem]
    have hsum : (q.parts.filter (· ≤ N)).sum = m - c * (N + 1) := by
      have := congrArg Multiset.sum hsplit
      rw [q.parts_sum, Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul] at this
      omega
    ⟨⟨c, hc_lt⟩, ⟨{
      parts := q.parts.filter (· ≤ N)
      parts_pos := fun hx => q.parts_pos (Multiset.mem_of_mem_filter hx)
      parts_sum := hsum
    }, fun x hx => (Multiset.mem_filter.mp hx).2⟩⟩
  invFun := fun ⟨⟨c, hc⟩, ⟨q, hq⟩⟩ =>
    have hcm : c * (N + 1) ≤ m := by
      have : c ≤ m / (N + 1) := Nat.lt_succ_iff.mp hc
      exact (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp this
    ⟨{
      parts := q.parts + Multiset.replicate c (N + 1)
      parts_pos := by
        intro x hx
        rcases Multiset.mem_add.mp hx with h1 | h2
        · exact q.parts_pos h1
        · rw [Multiset.eq_of_mem_replicate h2]
          exact Nat.succ_pos N
      parts_sum := by
        rw [Multiset.sum_add, q.parts_sum, Multiset.sum_replicate, smul_eq_mul]
        dsimp only
        omega
    }, by
      intro x hx
      rcases Multiset.mem_add.mp hx with h1 | h2
      · exact Nat.le_succ_of_le (hq x h1)
      · rw [Multiset.eq_of_mem_replicate h2]⟩
  left_inv := fun ⟨q, hq⟩ => by
    apply Subtype.ext
    apply Nat.Partition.ext
    dsimp only
    ext a
    rw [Multiset.count_add, Multiset.count_filter, Multiset.count_replicate]
    by_cases ha : a ≤ N
    · have hne : N + 1 ≠ a := by omega
      simp [ha, hne]
    · by_cases ha' : a = N + 1
      · subst ha'
        simp [ha]
      · have hne : N + 1 ≠ a := Ne.symm ha'
        have hmem : a ∉ q.parts := fun hmem => by
          have := hq a hmem
          omega
        simp [ha, hne, Multiset.count_eq_zero.mpr hmem]
  right_inv := fun ⟨⟨c, hc⟩, ⟨q, hq⟩⟩ => by
    have hnotmem : N + 1 ∉ q.parts := fun hm => by
      have := hq (N + 1) hm
      omega
    have hcount : (q.parts + Multiset.replicate c (N + 1)).count (N + 1) = c := by
      rw [Multiset.count_add, Multiset.count_eq_zero.mpr hnotmem, Multiset.count_replicate_self,
        zero_add]
    have hfilt : (q.parts + Multiset.replicate c (N + 1)).filter (· ≤ N) = q.parts := by
      ext a
      rw [Multiset.count_filter, Multiset.count_add, Multiset.count_replicate]
      by_cases ha : a ≤ N
      · have hne : N + 1 ≠ a := by omega
        simp [ha, hne]
      · have hmem : a ∉ q.parts := fun hm => ha (hq a hm)
        simp [ha, Multiset.count_eq_zero.mpr hmem]
    refine Sigma.ext (Fin.ext hcount) ?_
    have hheq : ∀ (c' : Fin (m / (N + 1) + 1)) (hc' : c' = ⟨c, hc⟩)
        (p : { q : Nat.Partition (m - c'.1 * (N + 1)) // ∀ x ∈ q.parts, x ≤ N }),
        p.1.parts = q.parts →
        HEq p (⟨q, hq⟩ : { q : Nat.Partition (m - c * (N + 1)) // ∀ x ∈ q.parts, x ≤ N }) := by
      intro c' hc' p hp
      subst hc'
      exact heq_of_eq (Subtype.ext (Nat.Partition.ext hp))
    exact hheq _ (Fin.ext hcount) _ hfilt

private lemma coeff_prod_geom (N : ℕ) :
    ∀ m : ℕ, coeff m (∏ r ∈ Finset.range N, geom (r + 1)) =
      (Fintype.card { q : Nat.Partition m // ∀ x ∈ q.parts, x ≤ N } : ℚ) := by
  induction N with
  | zero =>
    intro m
    rw [Finset.range_zero, Finset.prod_empty, coeff_one]
    by_cases hm : m = 0
    · subst hm
      rw [if_pos rfl]
      have hcard : Fintype.card { q : Nat.Partition 0 // ∀ x ∈ q.parts, x ≤ 0 } = 1 := by
        rw [Fintype.card_eq_one_iff]
        refine ⟨⟨{ parts := 0, parts_pos := by simp, parts_sum := by simp }, by simp⟩, ?_⟩
        rintro ⟨q, _⟩
        apply Subtype.ext
        apply Nat.Partition.ext
        by_contra hne
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := q.parts_pos hx
        have hle : x ≤ q.parts.sum := Multiset.le_sum_of_mem hx
        rw [q.parts_sum] at hle
        omega
      rw [hcard, Nat.cast_one]
    · rw [if_neg hm]
      have hcard : Fintype.card { q : Nat.Partition m // ∀ x ∈ q.parts, x ≤ 0 } = 0 := by
        rw [Fintype.card_eq_zero_iff]
        refine ⟨fun ⟨q, hq⟩ => ?_⟩
        have hne : q.parts ≠ 0 := by
          intro h0
          have := q.parts_sum
          rw [h0, Multiset.sum_zero] at this
          exact hm this.symm
        obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne
        have hpos := q.parts_pos hx
        have hle := hq x hx
        omega
      rw [hcard, Nat.cast_zero]
  | succ N ih =>
    intro m
    rw [Finset.prod_range_succ, coeff_mul]
    simp_rw [ih, geom, coeff_mk]
    have hcard : Fintype.card { q : Nat.Partition m // ∀ x ∈ q.parts, x ≤ N + 1 } =
        ∑ c : Fin (m / (N + 1) + 1),
          Fintype.card { q : Nat.Partition (m - c.1 * (N + 1)) // ∀ x ∈ q.parts, x ≤ N } := by
      rw [Fintype.card_congr (boundedPartEquiv N m), Fintype.card_sigma]
    rw [hcard, Nat.cast_sum, Fin.sum_univ_eq_sum_range
      (fun c => (Fintype.card { q : Nat.Partition (m - c * (N + 1)) // ∀ x ∈ q.parts, x ≤ N } : ℚ))]
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (Fintype.card { q : Nat.Partition a // ∀ x ∈ q.parts, x ≤ N } : ℚ) *
        if (N + 1) ∣ b then 1 else 0)]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun c _ => m - c * (N + 1)) ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_range] at hc
      rw [Finset.mem_filter, Finset.mem_range]
      have hle : c * (N + 1) ≤ m :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp (Nat.lt_succ_iff.mp hc)
      refine ⟨by omega, ?_⟩
      have hsub : m - (m - c * (N + 1)) = c * (N + 1) := by omega
      rw [hsub]
      exact dvd_mul_left (N + 1) c
    · intro c1 hc1 c2 hc2 h
      rw [Finset.mem_range] at hc1 hc2
      have h1 : c1 * (N + 1) ≤ m :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp (Nat.lt_succ_iff.mp hc1)
      have h2 : c2 * (N + 1) ≤ m :=
        (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mp (Nat.lt_succ_iff.mp hc2)
      have hmul : c1 * (N + 1) = c2 * (N + 1) := by omega
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos N) hmul
    · intro a ha
      rw [Finset.mem_filter, Finset.mem_range] at ha
      rcases ha.2 with ⟨c, hc⟩
      have hma : m - a = c * (N + 1) := by linarith
      have hle : c * (N + 1) ≤ m := by omega
      refine ⟨c, ?_, by omega⟩
      rw [Finset.mem_range]
      have : c ≤ m / (N + 1) := (Nat.le_div_iff_mul_le (Nat.succ_pos N)).mpr hle
      omega
    · intro c _
      rfl

private lemma card_bounded_eq_card_partition {m k : ℕ} (hmk : m ≤ k) :
    Fintype.card { q : Nat.Partition m // ∀ x ∈ q.parts, x ≤ k } =
      Fintype.card (Nat.Partition m) := by
  refine Fintype.card_congr
    { toFun := Subtype.val
      invFun := fun q => ⟨q, fun x hx => le_trans (by
        have := Multiset.le_sum_of_mem hx
        rwa [q.parts_sum] at this) hmk⟩
      left_inv := fun ⟨_, _⟩ => rfl
      right_inv := fun _ => rfl }

private lemma inv_eq_of_mul_eq_one {f g : ℚ⟦X⟧} (h : f * g = 1) : f⁻¹ = g := by
  have hne : constantCoeff f ≠ 0 := by
    have hc : constantCoeff f * constantCoeff g = 1 := by
      rw [← map_mul, h, map_one]
    exact left_ne_zero_of_mul_eq_one hc
  have hinv : f⁻¹ * f = 1 := PowerSeries.inv_mul_cancel f hne
  calc f⁻¹ = f⁻¹ * 1 := (mul_one _).symm
    _ = f⁻¹ * (f * g) := by rw [h]
    _ = (f⁻¹ * f) * g := (mul_assoc _ _ _).symm
    _ = 1 * g := by rw [hinv]
    _ = g := one_mul _

theorem main_proof : ∀ k : ℕ, a k = (t 2 (k + 3) : ℚ) := by
  intro k
  rw [t_two_eq]
  push_cast
  unfold a
  have hmul :
      (((1 - X) ^ 2 * ∏ r ∈ Finset.range k, (1 - X ^ (r + 1)) : ℚ⟦X⟧)) *
        (F * ∏ r ∈ Finset.range k, geom (r + 1)) = 1 := by
    calc (((1 - X) ^ 2 * ∏ r ∈ Finset.range k, (1 - X ^ (r + 1)) : ℚ⟦X⟧)) *
          (F * ∏ r ∈ Finset.range k, geom (r + 1))
        = ((1 - X) ^ 2 * F) *
            ((∏ r ∈ Finset.range k, (1 - X ^ (r + 1))) *
              (∏ r ∈ Finset.range k, geom (r + 1))) := by ring
      _ = 1 * 1 := by rw [one_sub_X_sq_mul_F, prod_mul_geom]
      _ = 1 := mul_one 1
  rw [inv_eq_of_mul_eq_one hmul, coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => coeff i F * coeff j (∏ r ∈ Finset.range k, geom (r + 1)))]
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  rw [F, coeff_mk, coeff_prod_geom, card_bounded_eq_card_partition (by omega)]

end OMA.S_oeis_a014153.Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a014153.main :=
  OMA.S_oeis_a014153.Proof.main_proof
