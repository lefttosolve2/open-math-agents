import OMAReductions.R_Erdos929_erdos_929_parts_ii_R1
import Mathlib

namespace OMA.Aux_Erdos929_erdos_929_parts_ii_R1_H1

open Filter Topology

/-- Number of elements of `T` below `b`, as a sum of indicators. -/
noncomputable def cnt (T : Set ℕ) (b : ℕ) : ℕ :=
  ∑ n ∈ Finset.range b, T.indicator (fun _ => (1 : ℕ)) n

lemma ind_le_one (T : Set ℕ) (n : ℕ) : T.indicator (fun _ => (1 : ℕ)) n ≤ 1 := by
  by_cases h : n ∈ T <;> simp [Set.indicator, h]

lemma ind_shift {T : Set ℕ} {M : ℕ} (hper : ∀ n, n ∈ T ↔ n + M ∈ T) (q n : ℕ) :
    T.indicator (fun _ => (1 : ℕ)) (q * M + n) = T.indicator (fun _ => (1 : ℕ)) n := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [← ih]
    have e : (q + 1) * M + n = (q * M + n) + M := by ring
    rw [e]
    by_cases h : q * M + n ∈ T
    · simp [Set.indicator, h, (hper _).1 h]
    · have h' : ¬ (q * M + n + M ∈ T) := fun hh => h ((hper _).2 hh)
      simp [Set.indicator, h, h']

lemma cnt_mul {T : Set ℕ} {M : ℕ} (hper : ∀ n, n ∈ T ↔ n + M ∈ T) (q : ℕ) :
    cnt T (q * M) = q * cnt T M := by
  induction q with
  | zero => simp [cnt]
  | succ q ih =>
    have e : (q + 1) * M = q * M + M := by ring
    rw [e]
    unfold cnt at ih ⊢
    rw [Finset.sum_range_add, ih]
    have : ∑ x ∈ Finset.range M, T.indicator (fun _ => (1 : ℕ)) (q * M + x)
        = ∑ x ∈ Finset.range M, T.indicator (fun _ => (1 : ℕ)) x :=
      Finset.sum_congr rfl (fun x _ => ind_shift hper q x)
    rw [this]
    ring

lemma cnt_mono (T : Set ℕ) {a b : ℕ} (h : a ≤ b) : cnt T a ≤ cnt T b := by
  unfold cnt
  exact Finset.sum_le_sum_of_subset (Finset.range_mono h)

lemma cnt_pos {T : Set ℕ} {M n0 : ℕ} (h0 : n0 ∈ T) (hlt : n0 < M) : 1 ≤ cnt T M := by
  unfold cnt
  have h1 : T.indicator (fun _ => (1 : ℕ)) n0 = 1 := by simp [Set.indicator, h0]
  calc 1 = T.indicator (fun _ => (1 : ℕ)) n0 := h1.symm
    _ ≤ ∑ n ∈ Finset.range M, T.indicator (fun _ => (1 : ℕ)) n :=
      Finset.single_le_sum (f := fun n => T.indicator (fun _ => (1 : ℕ)) n)
        (fun _ _ => Nat.zero_le _) (Finset.mem_range.2 hlt)

lemma ncard_eq_cnt (T : Set ℕ) (b : ℕ) : (T ∩ Set.Iio b).ncard = cnt T b := by
  classical
  have e : T ∩ Set.Iio b = ↑((Finset.range b).filter (fun n => n ∈ T)) := by
    ext n; simp [and_comm]
  rw [e, Set.ncard_coe_finset, Finset.card_filter]
  unfold cnt
  refine Finset.sum_congr rfl (fun n _ => ?_)
  by_cases h : n ∈ T <;> simp [Set.indicator, h]

lemma bounds {T : Set ℕ} {M : ℕ} (hM : 1 ≤ M) (hper : ∀ n, n ∈ T ↔ n + M ∈ T) (b : ℕ) :
    cnt T M * b ≤ (cnt T b + cnt T M) * M ∧ cnt T b * M ≤ cnt T M * b + cnt T M * M := by
  have hdm := Nat.div_add_mod b M
  have hml : b % M < M := Nat.mod_lt _ hM
  have hlo : (b / M) * cnt T M ≤ cnt T b := by
    rw [← cnt_mul hper]
    exact cnt_mono T (Nat.div_mul_le_self b M)
  have hhi : cnt T b ≤ (b / M + 1) * cnt T M := by
    rw [← cnt_mul hper]
    exact cnt_mono T (le_of_lt ((Nat.div_lt_iff_lt_mul hM).1 (Nat.lt_succ_self _)))
  generalize cnt T M = c at *
  generalize cnt T b = f at *
  generalize b / M = q at *
  generalize b % M = r at *
  constructor
  · calc c * b ≤ c * (M * q + M) := Nat.mul_le_mul_left _ (by linarith)
      _ = (q * c + c) * M := by ring
      _ ≤ (f + c) * M := Nat.mul_le_mul_right _ (Nat.add_le_add_right hlo c)
  · calc f * M ≤ ((q + 1) * c) * M := Nat.mul_le_mul_right _ hhi
      _ = c * (M * q) + c * M := by ring
      _ ≤ c * b + c * M := by
        have : c * (M * q) ≤ c * b := Nat.mul_le_mul_left _ (Nat.le.intro hdm)
        exact Nat.add_le_add_right this _

lemma periodic_hasPosDensity {T : Set ℕ} {M n0 : ℕ} (hper : ∀ n, n ∈ T ↔ n + M ∈ T)
    (h0 : n0 ∈ T) (hlt : n0 < M) : T.HasPosDensity := by
  have hM : 1 ≤ M := by omega
  have hc : 1 ≤ cnt T M := cnt_pos h0 hlt
  have hMr : (0 : ℝ) < M := by exact_mod_cast hM
  refine ⟨(cnt T M : ℝ) / M, by positivity, ?_⟩
  unfold Set.HasDensity
  have key : ∀ b : ℕ, T.partialDensity Set.univ b = (cnt T b : ℝ) / b := by
    intro b
    unfold Set.partialDensity
    rw [Set.inter_univ, Set.univ_inter, ncard_eq_cnt, Set.ncard_Iio_nat]
  simp only [key]
  have t1 : Tendsto (fun b : ℕ => (cnt T M : ℝ) / M - (cnt T M : ℝ) / b) atTop
      (𝓝 ((cnt T M : ℝ) / M)) := by
    simpa using (tendsto_const_nhds (x := (cnt T M : ℝ) / M)).sub
      (tendsto_const_div_atTop_nhds_zero_nat (cnt T M : ℝ))
  have t2 : Tendsto (fun b : ℕ => (cnt T M : ℝ) / M + (cnt T M : ℝ) / b) atTop
      (𝓝 ((cnt T M : ℝ) / M)) := by
    simpa using (tendsto_const_nhds (x := (cnt T M : ℝ) / M)).add
      (tendsto_const_div_atTop_nhds_zero_nat (cnt T M : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' t1 t2 ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with b hb
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    obtain ⟨hA, -⟩ := bounds hM hper b
    have hA' : (cnt T M : ℝ) * b ≤ ((cnt T b : ℝ) + cnt T M) * M := by exact_mod_cast hA
    have : (cnt T M : ℝ) / M ≤ ((cnt T b : ℝ) + cnt T M) / b := by
      rw [div_le_div_iff₀ hMr hbr]; exact hA'
    rw [add_div] at this
    linarith
  · filter_upwards [eventually_ge_atTop 1] with b hb
    have hbr : (0 : ℝ) < b := by exact_mod_cast hb
    obtain ⟨-, hB⟩ := bounds hM hper b
    have hB' : (cnt T b : ℝ) * M ≤ (cnt T M : ℝ) * b + (cnt T M : ℝ) * M := by exact_mod_cast hB
    have : (cnt T b : ℝ) / b ≤ ((cnt T M : ℝ) * b + (cnt T M : ℝ) * M) / (M * b) := by
      rw [div_le_div_iff₀ hbr (by positivity)]; nlinarith
    have e : ((cnt T M : ℝ) * b + (cnt T M : ℝ) * M) / (M * b)
        = (cnt T M : ℝ) / M + (cnt T M : ℝ) / b := by
      field_simp
    linarith

lemma nonempty_S (k : ℕ) (hk : 1 ≤ k) :
    {n : ℕ | Erdos929.AllHaveSmallPrimeFactor (k + 1) k n}.HasPosDensity := by
  have hfac : k + 1 ≤ (k + 1).factorial := Nat.self_le_factorial _
  refine periodic_hasPosDensity (M := (k + 1).factorial) (n0 := 1) ?_ ?_ (by omega)
  · intro n
    simp only [Set.mem_ofPred_eq, Erdos929.AllHaveSmallPrimeFactor]
    have aux : ∀ i p : ℕ, p.Prime → p ≤ k + 1 →
        (p ∣ n + i ↔ p ∣ n + (k + 1).factorial + i) := by
      intro i p hp hple
      have hd : p ∣ (k + 1).factorial := (Nat.Prime.dvd_factorial hp).2 hple
      have e : n + (k + 1).factorial + i = (k + 1).factorial + (n + i) := by ring
      rw [e]
      exact (Nat.dvd_add_right hd).symm
    constructor
    · intro h i hi
      obtain ⟨p, hp, hple, hdv⟩ := h i hi
      exact ⟨p, hp, hple, (aux i p hp hple).1 hdv⟩
    · intro h i hi
      obtain ⟨p, hp, hple, hdv⟩ := h i hi
      exact ⟨p, hp, hple, (aux i p hp hple).2 hdv⟩
  · simp only [Set.mem_ofPred_eq, Erdos929.AllHaveSmallPrimeFactor]
    intro i hi
    rw [Finset.mem_Icc] at hi
    refine ⟨(1 + i).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd _⟩
    exact (Nat.minFac_le (by omega)).trans (by omega)

lemma not_posDensity_of_empty {T : Set ℕ} (h : ∀ n, n ∉ T) : ¬ T.HasPosDensity := by
  rintro ⟨α, hα, hd⟩
  have e : T = ∅ := Set.eq_empty_of_forall_notMem h
  rw [e] at hd
  have := tendsto_nhds_unique hd (Set.HasDensity.empty (β := ℕ) Set.univ)
  linarith

end OMA.Aux_Erdos929_erdos_929_parts_ii_R1_H1

open OMA.Aux_Erdos929_erdos_929_parts_ii_R1_H1 Filter in
theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R1.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm1 : 1 ≤ m := by exact_mod_cast hmpos
  have hmε : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ hmpos]
    rw [div_lt_iff₀ hε] at hm
    linarith
  obtain ⟨K, hK⟩ := h m hm1
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hkK : K ≤ k := le_trans (le_max_left _ _) hk
  have hk1 : 1 ≤ k := le_trans (le_max_right _ _) hk
  have hmem : Erdos929.S k ∈
      {x : ℕ | {n : ℕ | Erdos929.AllHaveSmallPrimeFactor x k n}.HasPosDensity} := by
    unfold Erdos929.S
    exact Nat.sInf_mem ⟨k + 1, nonempty_S k hk1⟩
  have hge : k ^ (m - 1) ≤ Erdos929.S k ^ m := by
    by_contra hlt
    rw [not_le] at hlt
    refine not_posDensity_of_empty ?_ hmem
    intro n hn
    obtain ⟨i, hi1, hik, hi⟩ := hK k hkK _ hlt n
    obtain ⟨p, hp, hple, hdv⟩ := hn i (Finset.mem_Icc.2 ⟨hi1, hik⟩)
    exact hi p hp hple hdv
  have hkr : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hk0 : (0 : ℝ) ≤ k := by linarith
  have h1 : (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (1 - 1 / (m : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hkr (by linarith)
  have h2 : ((k : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m = (k : ℝ) ^ (m - 1) := by
    calc ((k : ℝ) ^ (1 - 1 / (m : ℝ))) ^ m
        = ((k : ℝ) ^ (1 - 1 / (m : ℝ))) ^ ((m : ℕ) : ℝ) := (Real.rpow_natCast _ _).symm
      _ = (k : ℝ) ^ ((1 - 1 / (m : ℝ)) * m) := (Real.rpow_mul hk0 _ _).symm
      _ = (k : ℝ) ^ (((m - 1 : ℕ)) : ℝ) := by
        congr 1
        rw [Nat.cast_sub hm1]
        field_simp
        simp
      _ = (k : ℝ) ^ (m - 1) := Real.rpow_natCast _ _
  have h3 : (k : ℝ) ^ (1 - 1 / (m : ℝ)) ≤ (Erdos929.S k : ℝ) := by
    rw [← pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) (show m ≠ 0 by omega), h2]
    exact_mod_cast hge
  exact h1.trans h3
