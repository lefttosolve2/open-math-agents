import OMAStatements.S_arxiv_2104_11686

namespace OMA.P_arxiv_2104_11686

open OMA.S_arxiv_2104_11686 MeasureTheory Set
open scoped BigOperators

theorem solution : type_of% @OMA.S_arxiv_2104_11686.main := by
  intro σ hσ_nn hfin p z hp hz
  let S : Finset ℕ := (hfin z).toFinset
  have hS_mem : ∀ j : ℕ, j ∈ S ↔ σ j < z := fun j => (hfin z).mem_toFinset
  -- Step 1: Rewrite LHS as a finite sum over S
  have hlhs : (∑' j, (max (z - σ j) 0) ^ p) = ∑ j ∈ S, (z - σ j) ^ p := by
    rw [tsum_eq_sum (s := S)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have hlt : σ j < z := (hS_mem j).mp hj
      rw [max_eq_left (sub_nonneg.mpr hlt.le)]
    · intro j hj
      have hge : z ≤ σ j := not_lt.mp (mt (hS_mem j).mpr hj)
      rw [max_eq_right (sub_nonpos.mpr hge), Real.zero_rpow hp.ne']
  -- Step 2: For t ≤ z, spectralCount σ t is a finite sum over S
  have hcount : ∀ t : ℝ, t ≤ z →
      spectralCount σ t = ∑ j ∈ S, (if σ j < t then (1 : ℝ) else 0) := by
    intro t ht
    unfold spectralCount
    refine tsum_eq_sum fun j hj => ?_
    have hge : z ≤ σ j := not_lt.mp (mt (hS_mem j).mpr hj)
    rw [if_neg (not_lt.mpr (ht.trans hge))]
  -- Step 3: For each j ∈ S, compute ∫ t in 0..z, (if σ j < t then (z - t)^(p-1) else 0)
  have hterm_int : ∀ j ∈ S,
      IntervalIntegrable (fun t => if σ j < t then (z - t) ^ (p - 1) else 0) volume 0 z ∧
      (∫ t in (0 : ℝ)..z, (if σ j < t then (z - t) ^ (p - 1) else 0)) = (z - σ j) ^ p / p := by
    intro j hj
    have hlt : σ j < z := (hS_mem j).mp hj
    have hnn : 0 ≤ σ j := hσ_nn j
    have hpos : 0 < z - σ j := sub_pos.mpr hlt
    have hrpow_int : IntervalIntegrable (fun u : ℝ => u ^ (p - 1)) volume 0 (z - σ j) :=
      intervalIntegral.intervalIntegrable_rpow' (by linarith)
    have hsub_int : IntervalIntegrable (fun t : ℝ => (z - t) ^ (p - 1)) volume (σ j) z := by
      have h := hrpow_int.comp_sub_left z
      simpa [sub_self, sub_sub_cancel] using h.symm
    have hpart1_int : IntervalIntegrable (fun t => if σ j < t then (z - t) ^ (p - 1) else 0)
        volume 0 (σ j) := by
      refine (intervalIntegrable_const (c := (0 : ℝ))).congr ?_
      intro t ht
      rw [Set.uIoc_of_le hnn] at ht
      exact (if_neg (not_lt.mpr ht.2)).symm
    have hpart2_int : IntervalIntegrable (fun t => if σ j < t then (z - t) ^ (p - 1) else 0)
        volume (σ j) z := by
      refine hsub_int.congr ?_
      intro t ht
      rw [Set.uIoc_of_le hlt.le] at ht
      exact (if_pos ht.1).symm
    have hfull_int : IntervalIntegrable (fun t => if σ j < t then (z - t) ^ (p - 1) else 0)
        volume 0 z := hpart1_int.trans hpart2_int
    refine ⟨hfull_int, ?_⟩
    rw [← intervalIntegral.integral_add_adjacent_intervals hpart1_int hpart2_int]
    have hzero : (∫ t in (0 : ℝ)..(σ j), (if σ j < t then (z - t) ^ (p - 1) else 0)) = 0 := by
      have h1 : (∫ t in (0 : ℝ)..(σ j), (if σ j < t then (z - t) ^ (p - 1) else 0)) =
          ∫ _ in (0 : ℝ)..(σ j), (0 : ℝ) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hnn] at ht
        rw [if_neg (not_lt.mpr ht.2)]
      rw [h1, intervalIntegral.integral_zero]
    have hpos_int : (∫ t in (σ j)..z, (if σ j < t then (z - t) ^ (p - 1) else 0)) =
        (z - σ j) ^ p / p := by
      have h1 : (∫ t in (σ j)..z, (if σ j < t then (z - t) ^ (p - 1) else 0)) =
          ∫ t in (σ j)..z, (z - t) ^ (p - 1) := by
        refine intervalIntegral.integral_congr_ae ?_
        filter_upwards with t ht
        rw [Set.uIoc_of_le hlt.le] at ht
        rw [if_pos ht.1]
      rw [h1, intervalIntegral.integral_comp_sub_left (fun u => u ^ (p - 1)) z,
        sub_self, integral_rpow (Or.inl (by linarith))]
      have hpow0 : (0 : ℝ) ^ (p - 1 + 1) = 0 := by
        have : p - 1 + 1 = p := by ring
        rw [this, Real.zero_rpow hp.ne']
      rw [hpow0, sub_zero]
      have : p - 1 + 1 = p := by ring
      rw [this]
    rw [hzero, zero_add, hpos_int]
  -- Step 4: Combine finite sum with integral
  have hsum_int : ∀ T : Finset ℕ, T ⊆ S →
      (∫ t in (0 : ℝ)..z, ∑ j ∈ T, (if σ j < t then (z - t) ^ (p - 1) else 0)) =
        ∑ j ∈ T, (z - σ j) ^ p / p := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro _; simp
    | @insert a T ha ih =>
      intro hsub
      have haS : a ∈ S := hsub (Finset.mem_insert_self a T)
      have hTS : T ⊆ S := fun x hx => hsub (Finset.mem_insert_of_mem hx)
      simp_rw [Finset.sum_insert ha]
      have hintT : IntervalIntegrable
          (fun t => ∑ j ∈ T, (if σ j < t then (z - t) ^ (p - 1) else 0)) volume 0 z := by
        clear ih ha haS hsub
        induction T using Finset.induction_on with
        | empty => simp [intervalIntegrable_const]
        | @insert b T' hb ih' =>
          simp_rw [Finset.sum_insert hb]
          exact (hterm_int b (hTS (Finset.mem_insert_self b T'))).1.add
            (ih' fun x hx => hTS (Finset.mem_insert_of_mem hx))
      rw [intervalIntegral.integral_add (hterm_int a haS).1 hintT,
        (hterm_int a haS).2, ih hTS]
  have hint_eq : (∫ t in (0 : ℝ)..z, (z - t) ^ (p - 1) * spectralCount σ t) =
      ∫ t in (0 : ℝ)..z, ∑ j ∈ S, (if σ j < t then (z - t) ^ (p - 1) else 0) := by
    refine intervalIntegral.integral_congr fun t ht => ?_
    rw [Set.uIcc_of_le hz.le] at ht
    rw [hcount t ht.2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : σ j < t <;> simp [h]
  rw [hlhs, hint_eq, hsum_int S (Finset.Subset.refl S), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  field_simp [hp.ne']

end OMA.P_arxiv_2104_11686

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_11686.main :=
  OMA.P_arxiv_2104_11686.solution
