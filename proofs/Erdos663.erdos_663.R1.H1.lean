import OMAReductions.R_Erdos663_erdos_663_R1

-- Step Erdos663.erdos_663.R1.H1
-- Credit: @xor2k

open Filter Asymptotics
open scoped BigOperators Classical

private def makeT (N : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => max (makeT N m + 1) (max (N (m + 1)) 2)

private lemma makeT_strictMono (N : ℕ → ℕ) : StrictMono (makeT N) :=
  strictMono_nat_of_lt_succ fun m => by
    simp only [makeT]
    omega

private lemma makeT_ge_N (N : ℕ → ℕ) (m : ℕ) (hm : 1 ≤ m) : N m ≤ makeT N m := by
  rcases m with _ | m
  · omega
  · simp only [makeT]
    exact le_trans (le_max_left _ _) (le_max_right _ _)

theorem OMA.solution : OMA.R_Erdos663_erdos_663_R1.H1 := by
  intro h k hk
  have hN : ∀ m : ℕ, ∃ N : ℕ, ∀ n : ℕ, N ≤ n → m = 0 ∨
      ∃ q : ℕ, q.Prime ∧ (∀ i ∈ Finset.Icc 1 k, ¬ q ∣ (n + i)) ∧
        (q : ℝ) < (1 + 1 / (m : ℝ)) * Real.log (n : ℝ) := by
    intro m
    rcases m with _ | m
    · exact ⟨0, fun _ _ => Or.inl rfl⟩
    · obtain ⟨N, hNm⟩ := h k hk (m + 1) (by omega)
      exact ⟨N, fun n hn => Or.inr (hNm n hn)⟩
  choose N hN_spec using hN
  let T : ℕ → ℕ := makeT N
  have hT_mono : StrictMono T := makeT_strictMono N
  let idx : ℕ → ℕ := fun n => Nat.findGreatest (fun m => T m ≤ n) n
  let err : ℕ → ℝ := fun n => if idx n = 0 then 1 else 1 / (idx n : ℝ)
  refine ⟨err, ?_, ?_⟩
  · rw [Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / c)
    have hM_pos : 1 ≤ M := by
      have hpos : (0 : ℝ) < (M : ℝ) := lt_trans (by positivity) hM
      exact Nat.succ_le_of_lt (by exact_mod_cast hpos : 0 < M)
    filter_upwards [eventually_ge_atTop (max (T M) M)] with n hn
    have hTM : T M ≤ n := le_trans (le_max_left _ _) hn
    have hMn : M ≤ n := le_trans (le_max_right _ _) hn
    have hidx_ge : M ≤ idx n := Nat.le_findGreatest hMn hTM
    have hidx_pos : 0 < idx n := by omega
    have hidx_ne : idx n ≠ 0 := by omega
    have herr_eq : err n = 1 / (idx n : ℝ) := if_neg hidx_ne
    rw [herr_eq, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / (idx n : ℝ)),
      Real.norm_eq_abs, abs_of_pos one_pos, mul_one]
    have h1 : 1 / (idx n : ℝ) ≤ 1 / (M : ℝ) :=
      one_div_le_one_div_of_le (by exact_mod_cast (by omega : 0 < M)) (by exact_mod_cast hidx_ge)
    have h2 : 1 / (M : ℝ) < c := by
      rw [div_lt_iff₀ (by exact_mod_cast (by omega : 0 < M))]
      have := (div_lt_iff₀ hc).mp hM
      linarith
    exact le_of_lt (lt_of_le_of_lt h1 h2)
  · filter_upwards [eventually_ge_atTop (max (T 1) 1)] with n hn
    have hT1 : T 1 ≤ n := le_trans (le_max_left _ _) hn
    have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
    have hidx_ge1 : 1 ≤ idx n := Nat.le_findGreatest hn1 hT1
    have hidx_ne0 : idx n ≠ 0 := by omega
    have hT_idx_le : T (idx n) ≤ n := Nat.findGreatest_spec (P := fun m => T m ≤ n) (Nat.zero_le n)
      (by simp only [T, makeT]; omega)
    have hN_le : N (idx n) ≤ n := le_trans (makeT_ge_N N (idx n) hidx_ge1) hT_idx_le
    rcases hN_spec (idx n) n hN_le with h0 | ⟨q₀, hq₀_prime, hq₀_ndvd, hq₀_lt⟩
    · exact absurd h0 hidx_ne0
    · set P : ℕ := ∏ i ∈ Finset.Icc 1 k, (n + i)
      have hq₀_notP : ¬ q₀ ∣ P := by
        intro hdvd
        obtain ⟨i, hi, hqi⟩ := hq₀_prime.prime.dvd_finset_prod_iff _ |>.mp hdvd
        exact hq₀_ndvd i hi hqi
      have hne : {p : ℕ | p.Prime ∧ ¬ p ∣ P}.Nonempty := ⟨q₀, hq₀_prime, hq₀_notP⟩
      set q : ℕ := sInf {p : ℕ | p.Prime ∧ ¬ p ∣ P}
      have hq_mem : q ∈ {p : ℕ | p.Prime ∧ ¬ p ∣ P} := Nat.sInf_mem hne
      have hq_le_q₀ : q ≤ q₀ := Nat.sInf_le ⟨hq₀_prime, hq₀_notP⟩
      have herr_eq : err n = 1 / (idx n : ℝ) := if_neg hidx_ne0
      refine ⟨q, hq_mem.1, hq_mem.2, fun p hp hndvd => Nat.sInf_le ⟨hp, hndvd⟩, ?_⟩
      rw [herr_eq]
      exact lt_of_le_of_lt (by exact_mod_cast hq_le_q₀) hq₀_lt
