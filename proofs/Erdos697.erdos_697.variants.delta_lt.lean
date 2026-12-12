import FormalConjectures.ErdosProblems.«697»

/-!
# Erdős Problem 697: `δ(m, α) < (m ^ α + 1) / m`

Let `B = exp (m ^ α)` and let `D` be the finite set of `d ≡ 1 (mod m)` with `1 < d < B`.
* Union bound: an integer below `b` in the set is a multiple of some `d ∈ D`, and there are at most
  `b / d + 1` multiples of `d` below `b`. Dividing by `b` and letting `b → ∞`, `δ ≤ ∑_{d ∈ D} 1/d`.
* Every `d ∈ D` is `k m + 1` with `1 ≤ k ≤ B / m`, and `1/d < 1/(k m)`; the map `d ↦ (d - 1)/m` is
  injective on `D`. Hence `∑_{d ∈ D} 1/d < H_K / m` with `K = ⌊B/m⌋`, and
  `H_K ≤ 1 + log K ≤ 1 + log B = 1 + m ^ α` (`harmonic_le_one_add_log`).
-/

open Filter Set Real Finset
open scoped Topology

namespace OMA.E697

/-- The divisors allowed in Problem 697, as a finset. -/
noncomputable def D (m : ℕ) (α : ℝ) : Finset ℕ :=
  open Classical in
  Finset.filter (fun d => d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 (exp ((m : ℝ) ^ α)))
    (Finset.range (⌈exp ((m : ℝ) ^ α)⌉₊ + 1))

lemma mem_D {m : ℕ} {α : ℝ} {d : ℕ} :
    d ∈ D m α ↔ d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Ioo 1 (exp ((m : ℝ) ^ α)) := by
  classical
  unfold D
  simp only [Finset.mem_filter, Finset.mem_range, and_iff_right_iff_imp]
  rintro ⟨-, -, h⟩
  have := Nat.le_ceil (exp ((m : ℝ) ^ α))
  have : (d : ℝ) < ⌈exp ((m : ℝ) ^ α)⌉₊ + 1 := by linarith
  exact_mod_cast this

/-- Multiples of `d` below `b`: at most `b / d + 1`. -/
lemma card_multiples_lt (b d : ℕ) :
    ((Finset.range b).filter (fun n => d ∣ n)).card ≤ b / d + 1 := by
  classical
  calc ((Finset.range b).filter (fun n => d ∣ n)).card
      ≤ (insert 0 ((Finset.Ioc 0 b).filter (fun n => d ∣ n))).card := by
        apply Finset.card_le_card
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_range] at hn
        rcases Nat.eq_zero_or_pos n with h | h
        · simp [h]
        · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨h, hn.1.le⟩, hn.2⟩)
    _ ≤ ((Finset.Ioc 0 b).filter (fun n => d ∣ n)).card + 1 := Finset.card_insert_le _ _
    _ = b / d + 1 := by rw [Nat.Ioc_filter_dvd_card_eq_div]

/-- The union bound: `δ ≤ ∑_{d ∈ D} 1/d`. -/
lemma delta_le_sum (m : ℕ) (α : ℝ) : Erdos697.δ m α ≤ ∑ d ∈ D m α, (1 : ℝ) / d := by
  classical
  set S := {n : ℕ | ∃ d, d ≡ 1 [MOD m] ∧ (d : ℝ) ∈ Set.Ioo 1 (exp (m ^ α)) ∧ d ∣ n} with hS
  have hδ : Set.HasDensity S (Erdos697.δ m α) := (Erdos697.density_exists m α).choose_spec
  have bound : ∀ b : ℕ, 0 < b →
      S.partialDensity Set.univ b ≤ ∑ d ∈ D m α, (1 : ℝ) / d + ((D m α).card : ℝ) * (1 / (b : ℝ)) := by
    intro b hb
    have hsub : (S ∩ Set.univ) ∩ Set.Iio b ⊆
        ↑((D m α).biUnion fun d => (Finset.range b).filter (fun n => d ∣ n)) := by
      rintro n ⟨⟨⟨d, hd1, hd2, hdn⟩, -⟩, hnb⟩
      simp only [Finset.coe_biUnion, Finset.coe_filter, Finset.mem_range, Set.mem_iUnion,
        Set.mem_ofPred_eq, Finset.mem_coe, exists_prop]
      exact ⟨d, mem_D.mpr ⟨hd1, hd2⟩, hnb, hdn⟩
    have hnum : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤ ∑ d ∈ D m α, ((b / d : ℕ) + 1 : ℝ) := by
      have h1 := Set.ncard_le_ncard hsub (Finset.finite_toSet _)
      rw [Set.ncard_coe_finset] at h1
      have h2 := (Finset.card_biUnion_le (s := D m α)
        (t := fun d => (Finset.range b).filter (fun n => d ∣ n)))
      have h3 : ∑ d ∈ D m α, ((Finset.range b).filter (fun n => d ∣ n)).card ≤
          ∑ d ∈ D m α, (b / d + 1) := Finset.sum_le_sum fun d _ => card_multiples_lt b d
      have := h1.trans (h2.trans h3)
      exact_mod_cast this
    have hden : ((Set.univ : Set ℕ) ∩ Set.Iio b).ncard = b := by
      rw [Set.univ_inter, ← Finset.coe_range, Set.ncard_coe_finset, Finset.card_range]
    have hbpos : (0 : ℝ) < b := by exact_mod_cast hb
    unfold Set.partialDensity
    rw [hden, div_le_iff₀ hbpos]
    refine hnum.trans ?_
    rw [add_mul, Finset.sum_mul, Finset.sum_add_distrib]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hb0 : (b : ℝ) ≠ 0 := hbpos.ne'
    refine add_le_add (Finset.sum_le_sum fun d _ => ?_) (le_of_eq (by field_simp))
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · rw [div_mul_eq_mul_div, one_mul]
      exact Nat.cast_div_le
  have hlim : Tendsto (fun b : ℕ => ∑ d ∈ D m α, (1 : ℝ) / d + ((D m α).card : ℝ) * (1 / (b : ℝ)))
      atTop (𝓝 (∑ d ∈ D m α, (1 : ℝ) / d + ((D m α).card : ℝ) * 0)) := by
    refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
    simpa using tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)
  rw [mul_zero, add_zero] at hlim
  exact le_of_tendsto_of_tendsto hδ hlim
    (Filter.eventually_atTop.mpr ⟨1, fun b hb => bound b hb⟩)

/-- The harmonic estimate: `∑_{d ∈ D} 1/d < (m ^ α + 1) / m`. -/
lemma sum_lt (m : ℕ) (α : ℝ) (hm : 0 < m) :
    ∑ d ∈ D m α, (1 : ℝ) / d < ((m : ℝ) ^ α + 1) / m := by
  classical
  set B := exp ((m : ℝ) ^ α) with hB
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hpow : 0 < (m : ℝ) ^ α := Real.rpow_pos_of_pos hmR α
  have hrhs : 0 < ((m : ℝ) ^ α + 1) / m := by positivity
  rcases (D m α).eq_empty_or_nonempty with hE | hne
  · simpa [hE] using hrhs
  set K := ⌊B / m⌋₊ with hK
  -- each `d ∈ D` is `k m + 1` with `1 ≤ k ≤ K`
  have key : ∀ d ∈ D m α, 1 ≤ (d - 1) / m ∧ (d - 1) / m ≤ K ∧ d = (d - 1) / m * m + 1 := by
    intro d hd
    obtain ⟨h1, h2, h3⟩ := mem_D.mp hd
    have hd1 : 1 < d := by exact_mod_cast h2
    have hdvd : m ∣ d - 1 := (Nat.modEq_iff_dvd' hd1.le).mp h1.symm
    have hdecomp : d = (d - 1) / m * m + 1 := by
      have := Nat.div_mul_cancel hdvd
      omega
    refine ⟨?_, ?_, hdecomp⟩
    · rcases Nat.eq_zero_or_pos ((d - 1) / m) with h0 | h0
      · rw [h0, zero_mul, zero_add] at hdecomp; omega
      · exact h0
    · apply Nat.le_floor
      rw [le_div_iff₀ hmR]
      have : (((d - 1) / m * m : ℕ) : ℝ) ≤ d := by
        exact_mod_cast (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)
      push_cast at this
      linarith
  -- termwise: `1/d < 1/(m k)`
  have step1 : ∑ d ∈ D m α, (1 : ℝ) / d < ∑ d ∈ D m α, (1 : ℝ) / (m * ((d - 1) / m : ℕ)) := by
    apply Finset.sum_lt_sum_of_nonempty hne
    intro d hd
    obtain ⟨hk1, -, hdk⟩ := key d hd
    have hk : (0 : ℝ) < ((d - 1) / m : ℕ) := by exact_mod_cast hk1
    apply one_div_lt_one_div_of_lt (by positivity)
    have : (d : ℝ) = (((d - 1) / m : ℕ) : ℝ) * m + 1 := by
      conv_lhs => rw [hdk]
      push_cast; ring
    rw [this]; linarith
  -- reindex by `k = (d - 1) / m`, an injective map into `Icc 1 K`
  have step2 : ∑ d ∈ D m α, (1 : ℝ) / (m * ((d - 1) / m : ℕ)) ≤
      ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (m * k) := by
    rw [← Finset.sum_image (g := fun d => (d - 1) / m) (f := fun k : ℕ => (1 : ℝ) / (m * k))]
    · apply Finset.sum_le_sum_of_subset_of_nonneg
      · intro k hk
        obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hk
        obtain ⟨h1, h2, -⟩ := key d hd
        exact Finset.mem_Icc.mpr ⟨h1, h2⟩
      · intro k _ _; positivity
    · intro x hx y hy hxy
      have ex := (key x hx).2.2
      have ey := (key y hy).2.2
      simp only at hxy
      rw [ex, ey, hxy]
  have step3 : ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (m * k) = (harmonic K : ℝ) / m := by
    rw [harmonic_eq_sum_Icc]
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  have step4 : (harmonic K : ℝ) ≤ 1 + (m : ℝ) ^ α := by
    have h := harmonic_le_one_add_log K
    rcases Nat.eq_zero_or_pos K with h0 | h0
    · rw [h0]; simp; linarith
    · have hKB : (K : ℝ) ≤ B := by
        have := Nat.floor_le (show (0 : ℝ) ≤ B / m by positivity)
        rw [← hK] at this
        have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
        calc (K : ℝ) ≤ B / m := this
          _ ≤ B := div_le_self (exp_pos _).le hm1
      have hlog : Real.log K ≤ (m : ℝ) ^ α := by
        have := Real.log_le_log (by exact_mod_cast h0) hKB
        rwa [hB, Real.log_exp] at this
      linarith
  calc ∑ d ∈ D m α, (1 : ℝ) / d
      < ∑ d ∈ D m α, (1 : ℝ) / (m * ((d - 1) / m : ℕ)) := step1
    _ ≤ ∑ k ∈ Finset.Icc 1 K, (1 : ℝ) / (m * k) := step2
    _ = (harmonic K : ℝ) / m := step3
    _ ≤ ((m : ℝ) ^ α + 1) / m := by
        rw [div_le_div_iff_of_pos_right hmR]; linarith

end OMA.E697

theorem OMA.solution : type_of% @Erdos697.erdos_697.variants.delta_lt := by
  intro m α hm
  exact (OMA.E697.delta_le_sum m α).trans_lt (OMA.E697.sum_lt m α hm)
