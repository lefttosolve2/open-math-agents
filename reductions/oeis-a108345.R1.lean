import OMAStatements.S_oeis_a108345

-- Reduction oeis-a108345.R1 of A108345: The set N such that each positive integer can be written in the form s^2 + n, s>=0, n in N, in an even number of ways.
-- Credit: @para1lel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a108345_R1

open Filter PowerSeries
open scoped Topology

noncomputable section
open Classical

private abbrev BinarySeries := PowerSeries (ZMod 2)

private theorem coeff_square_product (N : Set ℕ) (m : ℕ) :
    coeff m ((mk (fun i => if ∃ s : ℕ, s ^ 2 = i then 1 else 0) : BinarySeries) *
      mk (fun i => if i ∈ N then 1 else 0)) =
    (((Finset.range (m + 1)).filter (fun s => s ^ 2 ≤ m ∧ m - s ^ 2 ∈ N)).card : ZMod 2) := by
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => coeff i (mk (fun n => if ∃ s : ℕ, s ^ 2 = n then 1 else 0) : BinarySeries) *
      coeff j (mk fun n => if n ∈ N then 1 else 0)) m]
  simp only [coeff_mk]
  calc
    _ = ∑ i ∈ Finset.range (m + 1),
        if (∃ s : ℕ, s ^ 2 = i) ∧ m - i ∈ N then (1 : ZMod 2) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      by_cases hs : ∃ s : ℕ, s ^ 2 = i <;> by_cases hn : m - i ∈ N <;> simp [hs, hn]
    _ = _ := by
      rw [Finset.sum_boole (fun i => (∃ s : ℕ, s ^ 2 = i) ∧ m - i ∈ N)]
      congr 1
      symm
      apply Finset.card_bij (fun s _ => s ^ 2)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_range] at hs ⊢
        exact ⟨by omega, ⟨s, rfl⟩, hs.2.2⟩
      · intro a _ b _ hab
        exact Nat.pow_left_injective (by decide : 2 ≠ 0) hab
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_range] at hi
        obtain ⟨s, rfl⟩ := hi.2.1
        refine ⟨s, ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_range]
        exact ⟨lt_of_le_of_lt (Nat.le_self_pow (by decide : 2 ≠ 0) s) hi.1, by omega, hi.2.2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7048accf4ce243b4bacbf4efdc0cdec275e8b436/proofs/oeis-a259271.lean#L447-L451 (via LTS Wiki)
private theorem square_eq_expand (f : BinarySeries) :
    f ^ 2 = expand 2 (by decide) f := by
  have h := MvPowerSeries.map_frobenius_expand (R := ZMod 2) (f := f) 2 (by decide)
  rw [ZMod.frobenius_zmod, MvPowerSeries.map_id] at h
  exact h.symm

private theorem square_at_even_index (k : ℕ) :
    (∃ r : ℕ, r ^ 2 = 2 * k) ↔ ∃ r : ℕ, 2 * r ^ 2 = k := by
  constructor
  · rintro ⟨r, hr⟩
    have hEven : Even (r ^ 2) := by rw [hr, even_iff_two_dvd]; exact dvd_mul_right 2 k
    obtain ⟨s, rfl⟩ := even_iff_exists_two_mul.mp (Nat.even_pow' (by decide) |>.mp hEven)
    refine ⟨s, ?_⟩
    nlinarith
  · rintro ⟨r, rfl⟩
    exact ⟨2 * r, by ring⟩

-- Monsky, arXiv:1009.3985, Theorem 1.1.
theorem even_terms (N : Set ℕ) (h0 : 0 ∈ N)
    (hParity : ∀ m : ℕ, 1 ≤ m →
      Even ((Finset.range (m + 1)).filter (fun s => s ^ 2 ≤ m ∧ m - s ^ 2 ∈ N)).card)
    (k : ℕ) : 2 * k ∈ N ↔ ∃ r : ℕ, r ^ 2 = k := by
  let θ : BinarySeries := mk fun i => if ∃ s : ℕ, s ^ 2 = i then 1 else 0
  let F : BinarySeries := mk fun i => if i ∈ N then 1 else 0
  let E : BinarySeries →ₐ[ZMod 2] BinarySeries := expand 2 (by decide)
  have hθF : θ * F = 1 := by
    ext m
    rw [show coeff m (θ * F) = _ from coeff_square_product N m, coeff_one]
    rcases m with _ | m
    · simp [h0]
    · rw [if_neg (Nat.succ_ne_zero _)]
      exact ZMod.natCast_eq_zero_iff_even.mpr (hParity _ (by omega))
  have hθeven (m : ℕ) : coeff (2 * m) θ = coeff (2 * m) (E (E θ)) := by
    change coeff (2 * m) θ = coeff (2 * m) (expand 2 (by decide) (E θ))
    rw [coeff_expand_mul]
    change coeff (2 * m) θ = coeff m (expand 2 (by decide) θ)
    rw [coeff_expand]
    by_cases hm : 2 ∣ m
    · obtain ⟨a, rfl⟩ := hm
      simp only [dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by decide : 0 < 2), θ,
        coeff_mk, square_at_even_index, Nat.mul_right_inj (by decide : 2 ≠ 0)]
      by_cases ha : ∃ r : ℕ, r ^ 2 = a <;> simp [ha]
    · have hnot : ¬ ∃ r : ℕ, r ^ 2 = 2 * m := by
        rw [square_at_even_index]
        rintro ⟨r, hr⟩
        exact hm ⟨r ^ 2, hr.symm⟩
      simp [hm, θ, hnot]
  have hreplace : coeff (2 * k) (θ * E F) = coeff (2 * k) (E (E θ) * E F) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro p hp
    have hp' := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
    by_cases h : 2 ∣ p.2
    · have hleft : 2 ∣ p.1 := by omega
      obtain ⟨m, hm⟩ := hleft
      rw [hm, hθeven]
    · have hz : coeff p.2 (E F) = 0 := coeff_expand_of_not_dvd 2 (by decide) F h
      rw [hz, mul_zero, mul_zero]
  have hreduce : E (E θ) * E F = E θ := calc
    _ = E (E θ * F) := (map_mul E _ _).symm
    _ = E θ := by
      apply congrArg E
      rw [← show θ ^ 2 = E θ from square_eq_expand θ, pow_two, mul_assoc, hθF, mul_one]
  have hc : coeff (2 * k) F = coeff k θ := calc
    _ = coeff (2 * k) ((θ * F) * F) := by rw [hθF, one_mul]
    _ = coeff (2 * k) (θ * E F) := by
      rw [mul_assoc, ← pow_two, show F ^ 2 = E F from square_eq_expand F]
    _ = coeff (2 * k) (E (E θ) * E F) := hreplace
    _ = coeff k θ := by
      rw [hreduce]
      exact coeff_expand_mul 2 (by decide) θ k
  simp only [F, θ, coeff_mk] at hc
  by_cases hN : 2 * k ∈ N <;> by_cases hS : ∃ r : ℕ, r ^ 2 = k <;> simp_all

private theorem even_count_le (N : Set ℕ)
    (hEven : ∀ k : ℕ, 2 * k ∈ N → ∃ r : ℕ, r ^ 2 = k) (M : ℕ) :
    ((Finset.Icc 1 M).filter (fun n => n ∈ N ∧ n % 2 = 0)).card ≤ Nat.sqrt M := by
  have hsub : (Finset.Icc 1 M).filter (fun n => n ∈ N ∧ n % 2 = 0) ⊆
      (Finset.Icc 1 (Nat.sqrt M)).image (fun r => 2 * r ^ 2) := by
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hn, hnN, hnEven⟩
    obtain ⟨k, rfl⟩ : 2 ∣ n := by omega
    obtain ⟨r, rfl⟩ := hEven k hnN
    obtain ⟨hpos, hbound⟩ := Finset.mem_Icc.mp hn
    apply Finset.mem_image.mpr
    refine ⟨r, Finset.mem_Icc.mpr ⟨?_, Nat.le_sqrt'.mpr (by omega)⟩, rfl⟩
    by_contra! hr
    have : r = 0 := by omega
    simp [this] at hpos
  calc
    _ ≤ ((Finset.Icc 1 (Nat.sqrt M)).image (fun r => 2 * r ^ 2)).card := Finset.card_le_card hsub
    _ ≤ (Finset.Icc 1 (Nat.sqrt M)).card := Finset.card_image_le
    _ = _ := by simp [Nat.card_Icc]

private theorem even_zero_density (N : Set ℕ)
    (hEven : ∀ k : ℕ, 2 * k ∈ N → ∃ r : ℕ, r ^ 2 = k) :
    Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter
      (fun n => n ∈ N ∧ n % 2 = 0)).card : ℝ) / (M : ℝ)) atTop (𝓝 0) := by
  have hs : Tendsto (fun M : ℕ => Real.sqrt (M : ℝ)) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (max b 0 ^ 2)] with M hM
    exact (le_max_left b 0).trans (Real.le_sqrt_of_sq_le hM)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hs.inv_tendsto_atTop
    (Eventually.of_forall fun _ => by positivity) ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with M hM
  have hMpos : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hsq : Real.sqrt (M : ℝ) ^ 2 = M := Real.sq_sqrt hMpos.le
  have hroot : (Nat.sqrt M : ℝ) ≤ Real.sqrt (M : ℝ) :=
    Real.le_sqrt_of_sq_le (by exact_mod_cast Nat.sqrt_le' M)
  calc
    _ ≤ Real.sqrt (M : ℝ) / (M : ℝ) :=
      div_le_div_of_nonneg_right ((by exact_mod_cast even_count_le N hEven M :
        (((Finset.Icc 1 M).filter (fun n => n ∈ N ∧ n % 2 = 0)).card : ℝ) ≤ Nat.sqrt M).trans hroot)
        hMpos.le
    _ = Real.sqrt (M : ℝ) / Real.sqrt (M : ℝ) ^ 2 :=
      congrArg (fun d : ℝ => Real.sqrt (M : ℝ) / d) hsq.symm
    _ = (Real.sqrt (M : ℝ))⁻¹ := by
      field_simp [ne_of_gt (Real.sqrt_pos.2 hMpos)]

/-- The odd residue classes for which Monsky proves sparsity (arXiv:1009.3985). -/
def H1 : Prop :=
  ∀ N : Set ℕ, 0 ∈ N →
    (∀ m : ℕ, 1 ≤ m →
      Even ((Finset.range (m + 1)).filter (fun s => s ^ 2 ≤ m ∧ m - s ^ 2 ∈ N)).card) →
    Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter
      (fun n => n ∈ N ∧ n % 2 = 1 ∧ n % 16 ≠ 15)).card : ℝ) / (M : ℝ)) atTop (𝓝 0)

/-- The remaining residue class in the density conjecture. -/
def H2 : Prop :=
  ∀ N : Set ℕ, 0 ∈ N →
    (∀ m : ℕ, 1 ≤ m →
      Even ((Finset.range (m + 1)).filter (fun s => s ^ 2 ≤ m ∧ m - s ^ 2 ∈ N)).card) →
    Tendsto (fun M : ℕ => (((Finset.Icc 1 M).filter
      (fun n => n ∈ N ∧ n % 16 = 15)).card : ℝ) / (M : ℝ)) atTop (𝓝 0)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a108345.main := by
  intro h1 h2 N h0 hParity
  have he := even_zero_density N (fun k => (even_terms N h0 hParity k).mp)
  have hs := (he.add (h1 N h0 hParity)).add (h2 N h0 hParity)
  simp only [add_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs
    (fun _ => by positivity) ?_
  intro M
  let E := (Finset.Icc 1 M).filter (fun n => n ∈ N ∧ n % 2 = 0)
  let A := (Finset.Icc 1 M).filter (fun n => n ∈ N ∧ n % 2 = 1 ∧ n % 16 ≠ 15)
  let B := (Finset.Icc 1 M).filter (fun n => n ∈ N ∧ n % 16 = 15)
  change _ ≤ ((E.card : ℝ) / M + (A.card : ℝ) / M) + (B.card : ℝ) / M
  have hc : ((Finset.Icc 1 M).filter (fun n => n ∈ N)).card ≤ E.card + A.card + B.card := by
    calc
      _ ≤ ((E ∪ A) ∪ B).card := by
        apply Finset.card_le_card
        intro n hn
        rcases Finset.mem_filter.mp hn with ⟨hI, hN⟩
        by_cases hEven : n % 2 = 0
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI, hN, hEven⟩))
        by_cases hLast : n % 16 = 15
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI, hN, hLast⟩)
        exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.mpr ⟨hI, hN, by omega, hLast⟩))
      _ ≤ (E ∪ A).card + B.card := Finset.card_union_le _ _
      _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
  rw [← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end

end OMA.R_oeis_a108345_R1
