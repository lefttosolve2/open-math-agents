import OMAStatements.S_oeis_a014153
import Mathlib

namespace OMA.A014153Proof

open OMA.S_oeis_a014153 PowerSeries
open scoped PowerSeries.WithPiTopology

/-- The partition generating function. -/
noncomputable def G : ℚ⟦X⟧ := PowerSeries.mk fun n => (Fintype.card (Nat.Partition n) : ℚ)

noncomputable def g (i : ℕ) : ℚ⟦X⟧ := ∑' j : ℕ, (X : ℚ⟦X⟧) ^ ((i + 1) * j)

lemma g_mul (i : ℕ) : g i * (1 - X ^ (i + 1)) = 1 := by
  have h0 : constantCoeff ((X : ℚ⟦X⟧) ^ (i + 1)) = 0 := by simp
  have := PowerSeries.WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero h0
  simpa [g, pow_mul] using this

lemma G_eq : G = ∏' i : ℕ, g i := by
  have h := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℚ (fun _ => True)
  simp only [if_true] at h
  have hc : ∀ n, (Nat.Partition.restricted n (fun _ => True)).card = Fintype.card (Nat.Partition n) := by
    intro n
    rw [← Finset.card_univ]
    congr 1
    ext q; simp [Nat.Partition.restricted]
  simp only [hc] at h
  exact h

lemma multipliable_g : Multipliable g := by
  have h := Nat.Partition.powerSeriesMk_card_restricted_eq_tprod ℚ (fun _ => True)
  by_contra hm
  have : (∏' i : ℕ, g i) = 1 := tprod_eq_one_of_not_multipliable hm
  rw [← G_eq] at this
  have h1 := congrArg (coeff 1) this
  simp [G] at h1

lemma order_one_sub_g (i : ℕ) : ((i + 1 : ℕ) : ℕ∞) ≤ (1 - g i).order := by
  have e : 1 - g i = -(X ^ (i + 1) * g i) := by
    have := g_mul i
    linear_combination (-1 : ℚ⟦X⟧) * this
  rw [e, PowerSeries.order_neg]
  apply PowerSeries.le_order
  intro k hk
  rw [PowerSeries.coeff_X_pow_mul']
  have : ¬ (i + 1 ≤ k) := by
    have : (k : ℕ∞) < ((i + 1 : ℕ) : ℕ∞) := hk
    exact_mod_cast not_le.mpr (by exact_mod_cast this)
  simp [this]

/-- `P N = Product_{k=1..N} (1 - x^k)`. -/
noncomputable def P (N : ℕ) : ℚ⟦X⟧ := ∏ k ∈ Finset.range N, (1 - X ^ (k + 1))

lemma coeff_G_mul_P (N m : ℕ) (hm : m ≤ N) :
    coeff m (G * P N) = if m = 0 then 1 else 0 := by
  have hp : HasProd g G := by rw [G_eq]; exact multipliable_g.hasProd
  have ht : Filter.Tendsto (fun s : Finset ℕ => coeff m ((∏ i ∈ s, g i) * P N))
      Filter.atTop (nhds (coeff m (G * P N))) := by
    have hc : Continuous fun f : ℚ⟦X⟧ => coeff m (f * P N) :=
      (PowerSeries.WithPiTopology.continuous_coeff ℚ m).comp (continuous_mul_const _)
    exact (hc.tendsto G).comp hp
  have hev : ∀ᶠ s : Finset ℕ in Filter.atTop,
      coeff m ((∏ i ∈ s, g i) * P N) = if m = 0 then 1 else 0 := by
    filter_upwards [Filter.eventually_ge_atTop (Finset.range N)] with s hs
    have e : (∏ i ∈ s, g i) * P N = ∏ i ∈ s \ Finset.range N, g i := by
      rw [← Finset.prod_sdiff hs, P, mul_assoc, ← Finset.prod_mul_distrib]
      simp [g_mul]
    rw [e]
    have e2 : (∏ i ∈ s \ Finset.range N, g i) = 1 * ∏ i ∈ s \ Finset.range N, (1 - (1 - g i)) := by
      simp
    rw [e2, PowerSeries.coeff_mul_prod_one_sub_of_lt_order]
    · simp [PowerSeries.coeff_one]
    · intro i hi
      rw [Finset.mem_sdiff, Finset.mem_range] at hi
      refine lt_of_lt_of_le ?_ (order_one_sub_g i)
      exact_mod_cast (by omega : m < i + 1)
  exact tendsto_nhds_unique ht (tendsto_const_nhds.congr' (Filter.EventuallyEq.symm hev))

lemma constantCoeff_P (N : ℕ) : constantCoeff (P N) = 1 := by
  simp [P, map_prod]

lemma coeff_P_inv (N m : ℕ) (hm : m ≤ N) :
    coeff m ((P N)⁻¹) = (Fintype.card (Nat.Partition m) : ℚ) := by
  have hu : constantCoeff (P N) ≠ 0 := by rw [constantCoeff_P]; norm_num
  have hinv : (P N)⁻¹ * P N = 1 := PowerSeries.inv_mul_cancel _ hu
  have e : G = (P N)⁻¹ + (P N)⁻¹ * (G * P N - 1) := by
    linear_combination (-G) * hinv
  have h2 : coeff m ((P N)⁻¹ * (G * P N - 1)) = 0 := by
    rw [PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have : coeff x.2 (G * P N - 1) = 0 := by
      rw [map_sub, coeff_G_mul_P N x.2 (by omega), PowerSeries.coeff_one]
      split_ifs <;> simp
    rw [this, mul_zero]
  have := congrArg (coeff m) e
  rw [map_add, h2, add_zero] at this
  rw [← this]; simp [G]

lemma coeff_inv_sq (i : ℕ) : coeff i (((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹) = (i + 1 : ℚ) := by
  have hu : constantCoeff ((1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by simp
  have key : (PowerSeries.mk 1 : ℚ⟦X⟧) ^ 2 * (1 - X) ^ 2 = 1 := by
    rw [← mul_pow, PowerSeries.mk_one_mul_one_sub_eq_one, one_pow]
  have hinv : ((1 - X) ^ 2 : ℚ⟦X⟧)⁻¹ = (PowerSeries.mk 1 : ℚ⟦X⟧) ^ 2 := by
    rw [PowerSeries.inv_eq_iff_mul_eq_one hu]; exact key
  rw [hinv, sq, PowerSeries.coeff_mul]
  simp only [PowerSeries.coeff_mk, Pi.one_apply, mul_one, Finset.sum_const,
    Finset.Nat.card_antidiagonal, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

lemma a_eq (k : ℕ) :
    a k = ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℚ) * (Fintype.card (Nat.Partition (k - i)) : ℚ)) := by
  unfold a
  have h1 : constantCoeff ((1 - X) ^ 2 : ℚ⟦X⟧) ≠ 0 := by simp
  have h2 : constantCoeff (P k) ≠ 0 := by rw [constantCoeff_P]; norm_num
  rw [show (∏ j ∈ Finset.range k, (1 - X ^ (j + 1)) : ℚ⟦X⟧) = P k from rfl,
    PowerSeries.mul_inv_rev, mul_comm, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  simp only
  rw [coeff_inv_sq, coeff_P_inv k (k - i) (by omega)]

lemma bracket (i : ℕ) : ∑ j ∈ Finset.range 3, s 2 j * C i j = i := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, OMA.S_oeis_a014153.s,
    OMA.S_oeis_a014153.C]
  have e1 : Nat.multichoose 1 i = 1 := by simp [Nat.multichoose_eq]
  have e2 : Nat.multichoose 2 i = i + 1 := by
    rw [Nat.multichoose_eq, show 2 + i - 1 = i + 1 by omega, Nat.choose_succ_self_right]
  rw [e1, e2]
  have s0 : Nat.stirlingFirst 2 0 = 0 := by decide
  have s1 : Nat.stirlingFirst 2 1 = 1 := by decide
  have s2 : Nat.stirlingFirst 2 2 = 1 := by decide
  rw [s0, s1, s2]
  push_cast
  ring

lemma t_eq (k : ℕ) :
    t 2 (k + 3) = ∑ i ∈ Finset.range (k + 1), ((i + 1 : ℤ) * (Fintype.card (Nat.Partition (k - i)) : ℤ)) := by
  unfold t
  have hrw : ∀ i : ℕ, (∑ j ∈ Finset.range (2 + 1),
      OMA.S_oeis_a014153.s 2 j * OMA.S_oeis_a014153.C i j * p (((k + 3 : ℕ) : ℤ) - ((2 : ℕ) : ℤ) - (i : ℤ)))
      = (i : ℤ) * p ((k : ℤ) + 1 - i) := by
    intro i
    rw [← Finset.sum_mul, bracket]
    congr 2; push_cast; ring
  rw [Finset.sum_congr rfl (fun i _ => hrw i)]
  rw [Finset.sum_range_succ _ (k + 3), Finset.sum_range_succ _ (k + 2),
    Finset.sum_range_succ' _ (k + 1)]
  have hn1 : p ((k : ℤ) + 1 - ((k + 2 : ℕ) : ℤ)) = 0 := by
    unfold p; rw [if_pos (by push_cast; omega)]
  have hn2 : p ((k : ℤ) + 1 - ((k + 3 : ℕ) : ℤ)) = 0 := by
    unfold p; rw [if_pos (by push_cast; omega)]
  rw [hn1, hn2]
  simp only [mul_zero, add_zero, Nat.cast_zero, zero_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  unfold p
  have : ¬ ((k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ) < 0) := by push_cast; omega
  rw [if_neg this]
  have e : ((k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ)).toNat = k - i := by push_cast; omega
  rw [e]; push_cast; ring

theorem main_proof : ∀ k : ℕ, a k = (t 2 (k + 3) : ℚ) := by
  intro k
  rw [a_eq, t_eq]
  push_cast
  rfl

end OMA.A014153Proof

open OMA.A014153Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a014153.main := main_proof
