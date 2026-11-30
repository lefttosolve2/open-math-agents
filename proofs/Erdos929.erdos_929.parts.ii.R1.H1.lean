import OMAReductions.R_Erdos929_erdos_929_parts_ii_R1

-- Step Erdos929.erdos_929.parts.ii.R1.H1: hypothesis H1 of reduction Erdos929.erdos_929.parts.ii.R1
-- Credit: @shenxicao
import Mathlib

open Filter

open scoped Classical in
theorem OMA.periodic_hasDensity (S : Set ℕ) (M : ℕ) (hM : 0 < M)
    (hper : ∀ n, n + M ∈ S ↔ n ∈ S) :
    S.HasDensity ((((Finset.range M).filter (· ∈ S)).card : ℝ) / M) := by
  set f : ℕ → ℕ := fun N => ((Finset.range N).filter (· ∈ S)).card with hf
  set c := f M with hc
  have hadd : ∀ N, f (M + N) = c + f N := by
    intro N
    simp only [hf, hc, Finset.card_filter]
    rw [Finset.sum_range_add]
    congr 1
    apply Finset.sum_congr rfl
    intro n _
    rw [add_comm M n, hper n]
  have hmul : ∀ q, f (q * M) = q * c := by
    intro q
    induction q with
    | zero => simp [hf]
    | succ q ih => rw [Nat.succ_mul, add_comm (q * M), hadd, ih]; ring
  have hmono : Monotone f := by
    intro a b hab
    exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hab))
  have hpd : ∀ N, S.partialDensity Set.univ N = (f N : ℝ) / N := by
    intro N
    simp only [Set.partialDensity, Set.inter_univ, Set.univ_inter]
    congr 2
    · rw [show S ∩ Set.Iio N = ↑((Finset.range N).filter (· ∈ S)) by
        ext x; simp [and_comm]]
      exact Set.ncard_coe_finset _
    · simp
  have hMR : (0 : ℝ) < M := by exact_mod_cast hM
  have hc0 : (0 : ℝ) ≤ c := by positivity
  have key : ∀ N : ℕ, 1 ≤ N →
      (c : ℝ) / M - c / N ≤ (f N : ℝ) / N ∧ (f N : ℝ) / N ≤ (c : ℝ) / M + c / N := by
    intro N hN
    have hNR : (0 : ℝ) < N := by exact_mod_cast hN
    set q := N / M with hq
    have hC : q * M ≤ N := Nat.div_mul_le_self N M
    have hD : N < q * M + M := Nat.lt_div_mul_add hM
    have hA : q * c ≤ f N := by rw [← hmul]; exact hmono hC
    have hB : f N ≤ (q + 1) * c := by
      rw [← hmul]; apply hmono
      rw [Nat.succ_mul]; omega
    have hAR : (q : ℝ) * c ≤ f N := by exact_mod_cast hA
    have hBR : (f N : ℝ) ≤ ((q : ℝ) + 1) * c := by exact_mod_cast hB
    have hCR : (q : ℝ) * M ≤ N := by exact_mod_cast hC
    have hDR : (N : ℝ) < q * M + M := by exact_mod_cast hD
    have p1 := mul_le_mul_of_nonneg_left hDR.le hc0
    have p2 := mul_le_mul_of_nonneg_right hAR hMR.le
    have p3 := mul_le_mul_of_nonneg_right hBR hMR.le
    have p4 := mul_le_mul_of_nonneg_left hCR hc0
    have e1 : (f N : ℝ) / N - ((c : ℝ) / M - c / N) =
        ((f N : ℝ) * M - c * N + c * M) / (M * N) := by field_simp; ring
    have e2 : ((c : ℝ) / M + c / N) - (f N : ℝ) / N =
        ((c : ℝ) * N + c * M - (f N : ℝ) * M) / (M * N) := by field_simp
    constructor
    · have : 0 ≤ (f N : ℝ) / N - ((c : ℝ) / M - c / N) := by
        rw [e1]; apply div_nonneg _ (by positivity); nlinarith
      linarith
    · have : 0 ≤ ((c : ℝ) / M + c / N) - (f N : ℝ) / N := by
        rw [e2]; apply div_nonneg _ (by positivity); nlinarith
      linarith
  unfold Set.HasDensity
  have hlim : Tendsto (fun N : ℕ => (f N : ℝ) / N) atTop (nhds ((c : ℝ) / M)) := by
    have h0 : Tendsto (fun N : ℕ => (c : ℝ) / N) atTop (nhds 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
    have hlo : Tendsto (fun N : ℕ => (c : ℝ) / M - c / N) atTop (nhds ((c : ℝ) / M)) := by
      simpa using tendsto_const_nhds.sub h0
    have hhi : Tendsto (fun N : ℕ => (c : ℝ) / M + c / N) atTop (nhds ((c : ℝ) / M)) := by
      simpa using tendsto_const_nhds.add h0
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi ?_ ?_
    · filter_upwards [eventually_ge_atTop 1] with N hN using (key N hN).1
    · filter_upwards [eventually_ge_atTop 1] with N hN using (key N hN).2
  refine hlim.congr' ?_
  filter_upwards with N
  rw [hpd N]

theorem OMA.mem_set (k : ℕ) (hk : 1 ≤ k) :
    ({n : ℕ | Erdos929.AllHaveSmallPrimeFactor (k + 1) k n}).HasPosDensity := by
  classical
  set S := {n : ℕ | Erdos929.AllHaveSmallPrimeFactor (k + 1) k n} with hS
  set M := (k + 1).factorial with hMdef
  have hM : 0 < M := Nat.factorial_pos _
  have hper : ∀ n, n + M ∈ S ↔ n ∈ S := by
    intro n
    simp only [hS, Set.mem_setOf_eq, Erdos929.AllHaveSmallPrimeFactor]
    apply forall₂_congr
    intro i _
    apply exists_congr
    intro p
    constructor
    · rintro ⟨hp, hpx, hd⟩
      refine ⟨hp, hpx, ?_⟩
      have hpM : p ∣ M := Nat.dvd_factorial hp.pos hpx
      have h' : n + M + i = M + (n + i) := by omega
      rw [h'] at hd
      exact (Nat.dvd_add_right hpM).mp hd
    · rintro ⟨hp, hpx, hd⟩
      refine ⟨hp, hpx, ?_⟩
      have hpM : p ∣ M := Nat.dvd_factorial hp.pos hpx
      have : n + M + i = (n + i) + M := by omega
      rw [this]
      exact Nat.dvd_add hd hpM
  have h1 : 1 ∈ S := by
    simp only [hS, Set.mem_setOf_eq, Erdos929.AllHaveSmallPrimeFactor, Finset.mem_Icc]
    rintro i ⟨hi1, hik⟩
    refine ⟨(1 + i).minFac, Nat.minFac_prime (by omega), ?_, Nat.minFac_dvd _⟩
    exact (Nat.minFac_le (by omega)).trans (by omega)
  have h1M : 1 < M := by
    have : 2 ≤ k + 1 := by omega
    calc 1 < (k + 1) := by omega
      _ ≤ M := Nat.self_le_factorial _
  refine ⟨_, ?_, OMA.periodic_hasDensity S M hM hper⟩
  apply div_pos _ (by exact_mod_cast hM)
  have : 1 ∈ (Finset.range M).filter (· ∈ S) := by simp [h1M, h1]
  exact_mod_cast Finset.card_pos.mpr ⟨1, this⟩

theorem OMA.solution : OMA.R_Erdos929_erdos_929_parts_ii_R1.H1 := by
  intro H ε hε
  set m : ℕ := ⌈1 / ε⌉₊ + 1 with hmdef
  have hm : 1 ≤ m := by omega
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hmε : 1 / (m : ℝ) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h1 : 1 / ε ≤ (⌈1 / ε⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (m : ℝ) = (⌈1 / ε⌉₊ : ℝ) + 1 := by simp [hmdef]
    rw [div_le_iff₀ hε] at h1
    nlinarith
  obtain ⟨K, hK⟩ := H m hm
  filter_upwards [eventually_ge_atTop (max K 1)] with k hk
  have hkK : K ≤ k := le_of_max_le_left hk
  have hk1 : 1 ≤ k := le_of_max_le_right hk
  have hne : {x : ℕ | ({n : ℕ | Erdos929.AllHaveSmallPrimeFactor x k n}).HasPosDensity}.Nonempty :=
    ⟨k + 1, OMA.mem_set k hk1⟩
  have hmem := Nat.sInf_mem hne
  have hSdef : Erdos929.S k = sInf {x : ℕ | ({n : ℕ | Erdos929.AllHaveSmallPrimeFactor x k n}).HasPosDensity} := rfl
  rw [← hSdef] at hmem
  set x := Erdos929.S k with hx
  have hxm : k ^ (m - 1) ≤ x ^ m := by
    by_contra hlt
    push_neg at hlt
    have hempty : {n : ℕ | Erdos929.AllHaveSmallPrimeFactor x k n} = ∅ := by
      ext n
      simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
      intro hall
      obtain ⟨i, hi1, hik, hno⟩ := hK k hkK x hlt n
      obtain ⟨p, hp, hpx, hd⟩ := hall i (Finset.mem_Icc.mpr ⟨hi1, hik⟩)
      exact hno p hp hpx hd
    obtain ⟨α, hα, hd⟩ := hmem
    rw [hempty] at hd
    have h0 : Tendsto (fun b : ℕ => (∅ : Set ℕ).partialDensity Set.univ b) atTop (nhds 0) := by
      simp [Set.partialDensity]
    have := tendsto_nhds_unique hd h0
    linarith
  have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hxR : ((k : ℝ) ^ (m - 1)) ≤ (x : ℝ) ^ m := by exact_mod_cast hxm
  have hm0 : (m : ℝ) ≠ 0 := by positivity
  calc (k : ℝ) ^ (1 - ε) ≤ (k : ℝ) ^ (1 - 1 / (m : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le hkR (by linarith)
    _ = ((k : ℝ) ^ (m - 1)) ^ ((m : ℝ)⁻¹) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        rw [Nat.cast_sub hm]
        field_simp
        ring
    _ ≤ ((x : ℝ) ^ m) ^ ((m : ℝ)⁻¹) :=
        Real.rpow_le_rpow (by positivity) hxR (by positivity)
    _ = x := Real.pow_rpow_inv_natCast (by positivity) (by omega)
