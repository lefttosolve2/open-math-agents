import OMAReductions.R_Erdos663_erdos_663_R1

-- Credit: @Oceanswave
/-! Prime-product non-divisibility, least-prime `sInf` extraction, and `o(1)` synthesis bridge
(`Erdos663.erdos_663.R1.H1`). -/

open Filter Asymptotics
open scoped BigOperators Classical

private def sched (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (sched N m + 1) (N (m + 1))

private lemma sched_strictMono (N : ℕ → ℕ) : StrictMono (sched N) :=
  strictMono_nat_of_lt_succ fun m => lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)

private lemma sched_ge_N (N : ℕ → ℕ) {m : ℕ} (hm : 1 ≤ m) : N m ≤ sched N m := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hm
  exact le_max_right _ _

private lemma sched_ge_id (N : ℕ → ℕ) (m : ℕ) : m ≤ sched N m :=
  (sched_strictMono N).id_le m

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1.H1 := by
  intro h2 k hk
  let N : ℕ → ℕ := fun m => if hm : 1 ≤ m then Classical.choose (h2 k hk m hm) else 0
  have hN : ∀ m, 1 ≤ m → ∀ n, N m ≤ n →
      ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
        (q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ) := by
    intro m hm
    have hNeq : N m = Classical.choose (h2 k hk m hm) := dif_pos hm
    rw [hNeq]
    exact Classical.choose_spec (h2 k hk m hm)
  let T : ℕ → ℕ := sched N
  let s : ℕ → ℕ := fun n => Nat.findGreatest (fun m => T m ≤ n) n
  let err : ℕ → ℝ := fun n => if s n = 0 then 1 else 1 / (s n : ℝ)
  have hs_top : Tendsto s atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro M
    refine ⟨T M, fun n hn => ?_⟩
    exact Nat.le_findGreatest ((sched_ge_id N M).trans hn) hn
  have herr_o : err =o[atTop] (fun _ : ℕ => (1 : ℝ)) := by
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    set M : ℕ := max 1 ⌈1 / c⌉₊
    have hM1 : 1 ≤ M := le_max_left _ _
    have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
    have hM_inv : 1 / (M : ℝ) ≤ c := by
      have h1 : 1 / c ≤ (⌈1 / c⌉₊ : ℝ) := Nat.le_ceil _
      have h2' : (⌈1 / c⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast le_max_right 1 _
      have h3 : 1 / c ≤ (M : ℝ) := h1.trans h2'
      rw [div_le_iff₀ hc] at h3
      rw [div_le_iff₀ hM_pos]
      linarith
    filter_upwards [hs_top.eventually (eventually_ge_atTop M)] with n hsn
    have hs_pos : 0 < s n := by omega
    have hs_ne : s n ≠ 0 := hs_pos.ne'
    have herr_eq : err n = 1 / (s n : ℝ) := by simp [err, hs_ne]
    rw [herr_eq, Real.norm_of_nonneg (by positivity), norm_one, mul_one]
    have hle : 1 / (s n : ℝ) ≤ 1 / (M : ℝ) := by
      have h1 : (M : ℝ) ≤ (s n : ℝ) := by exact_mod_cast hsn
      exact one_div_le_one_div_of_le hM_pos h1
    exact hle.trans hM_inv
  refine ⟨err, herr_o, ?_⟩
  filter_upwards [hs_top.eventually (eventually_ge_atTop 1)] with n hsn
  have hTs : T (s n) ≤ n :=
    Nat.findGreatest_spec (P := fun m => T m ≤ n) (Nat.zero_le n) (Nat.zero_le n)
  have hNs : N (s n) ≤ n := (sched_ge_N N hsn).trans hTs
  obtain ⟨q0, hq0_prime, hq0_ndvd, hq0_lt⟩ := hN (s n) hsn n hNs
  let P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
  have hq0_ndvd_P : ¬ q0 ∣ P := by
    intro hdvd
    obtain ⟨i, hi, hidvd⟩ := (hq0_prime.prime.dvd_finset_prod_iff _).mp hdvd
    exact hq0_ndvd i hi hidvd
  let S : Set ℕ := {p : ℕ | p.Prime ∧ ¬ p ∣ P}
  have hS_ne : S.Nonempty := ⟨q0, hq0_prime, hq0_ndvd_P⟩
  let q : ℕ := sInf S
  have hq_mem : q ∈ S := Nat.sInf_mem hS_ne
  have hq_le_q0 : q ≤ q0 := Nat.sInf_le ⟨hq0_prime, hq0_ndvd_P⟩
  have herr_eq : err n = 1 / (s n : ℝ) := by
    have : s n ≠ 0 := by omega
    simp [err, this]
  refine ⟨q, hq_mem.1, hq_mem.2, fun p hp hndvd => Nat.sInf_le ⟨hp, hndvd⟩, ?_⟩
  rw [herr_eq]
  have hq_le_r : (q : ℝ) ≤ (q0 : ℝ) := by exact_mod_cast hq_le_q0
  exact lt_of_le_of_lt hq_le_r hq0_lt
