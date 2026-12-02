import OMAStatements.S_mo_436034
import Mathlib

namespace W292B

lemma harm_add (N d : ℕ) : (harmonic (N + d) : ℝ) ≤ harmonic N + d / (N + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harmonic_succ]
    push_cast
    have h : ((N : ℝ) + d + 1)⁻¹ ≤ 1 / (N + 1) := by
      rw [inv_eq_one_div]; apply one_div_le_one_div_of_le (by positivity); linarith [(d.cast_nonneg : (0:ℝ) ≤ d)]
    have : ((d : ℝ) + 1) / (N + 1) = d / (N + 1) + 1 / (N + 1) := by ring
    linarith

lemma harm_mono (N d : ℕ) : (harmonic N : ℝ) ≤ harmonic (N + d) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, harmonic_succ]
    push_cast
    have : (0:ℝ) ≤ ((N : ℝ) + d + 1)⁻¹ := by positivity
    linarith

lemma harm_le (n : ℕ) : (harmonic n : ℝ) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [harmonic_succ]; push_cast
    have : ((n : ℝ) + 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [(n.cast_nonneg : (0:ℝ) ≤ n)])
    linarith

lemma exists_cross (m : ℕ) (hm : 0 < m) : ∃ N : ℕ, 1 ≤ N ∧ (m : ℝ) ≤ harmonic N ∧ (harmonic N : ℝ) < m + 1 / N := by
  have hex : ∃ n : ℕ, (m : ℝ) ≤ harmonic n := by
    obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp m)
    refine ⟨n, ?_⟩
    have h1 := log_add_one_le_harmonic n
    push_cast at h1
    have h2 : (m : ℝ) ≤ Real.log (n + 1) := by
      rw [Real.le_log_iff_exp_le (by positivity)]; linarith
    linarith
  classical
  let N := Nat.find hex
  have hN : (m : ℝ) ≤ harmonic N := Nat.find_spec hex
  have hN1 : 1 ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · rw [h] at hN; simp at hN; exact absurd hN (by exact_mod_cast hm.ne')
    · exact h
  have hlt : ¬ (m : ℝ) ≤ harmonic (N - 1) := Nat.find_min hex (by omega)
  refine ⟨N, hN1, hN, ?_⟩
  have e : N = (N - 1) + 1 := by omega
  rw [e, harmonic_succ]; push_cast
  rw [not_le] at hlt
  rw [inv_eq_one_div]; linarith

end W292B

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436034.main) := by
  intro h
  have ht := h 0 (1/2) le_rfl (by norm_num) (by norm_num)
  set cnt : ℕ → ℕ := fun n => ((Finset.Icc 1 n).filter
          (fun k => (0:ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1/2)).card with hcnt
  have hev := (Metric.tendsto_atTop.mp ht) (1/100) (by norm_num)
  obtain ⟨M, hM⟩ := hev
  obtain ⟨N, hN1, hNlo, hNhi⟩ := W292B.exists_cross (M + 100) (by omega)
  have hNge : M + 100 ≤ N := by
    have := W292B.harm_le N
    have : ((M + 100 : ℕ) : ℝ) ≤ N := by push_cast at hNlo ⊢; linarith
    exact_mod_cast this
  set L := N + N / 3 with hL
  -- all k in Ioc N L are counted
  have hsub : (Finset.Icc 1 N).filter (fun k => (0:ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1/2)
      ∪ Finset.Ioc N L ⊆ (Finset.Icc 1 L).filter
        (fun k => (0:ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1/2) := by
    intro k hk
    rcases Finset.mem_union.mp hk with hk | hk
    · rw [Finset.mem_filter] at hk ⊢
      refine ⟨?_, hk.2⟩
      have := Finset.mem_Icc.mp hk.1
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    · have hk' := Finset.mem_Ioc.mp hk
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_Icc.mpr ⟨by omega, hk'.2⟩, Int.fract_nonneg _, ?_⟩
      obtain ⟨d, rfl⟩ : ∃ d, k = N + d := ⟨k - N, by omega⟩
      have hd : d ≤ N / 3 := by omega
      have hd' : (d : ℝ) ≤ N / 3 := by
        have : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
        have : (d : ℝ) ≤ ((N / 3 : ℕ) : ℝ) := by exact_mod_cast hd
        linarith
      have hup := W292B.harm_add N d
      have hmono : (harmonic N : ℝ) ≤ harmonic (N + d) := by
        exact W292B.harm_mono N d
      have hNr : (100 : ℝ) ≤ N := by
        have : ((M + 100 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNge
        push_cast at this; linarith [(M.cast_nonneg : (0:ℝ) ≤ M)]
      have h1N : 1 / (N : ℝ) ≤ 1 / 100 := one_div_le_one_div_of_le (by norm_num) hNr
      have hdiv : (d : ℝ) / (N + 1) ≤ 1 / 3 := by
        rw [div_le_iff₀ (by positivity)]; linarith
      have hfl : ⌊(harmonic (N + d) : ℝ)⌋ = ((M + 100 : ℕ) : ℤ) := by
        rw [Int.floor_eq_iff]; push_cast at hNlo hNhi ⊢
        constructor <;> linarith
      rw [← Int.self_sub_floor, hfl]; push_cast at hNhi ⊢; linarith
  have hdisj : Disjoint ((Finset.Icc 1 N).filter (fun k => (0:ℝ) ≤ Int.fract (harmonic k : ℝ) ∧ Int.fract (harmonic k : ℝ) < 1/2)) (Finset.Ioc N L) := by
    rw [Finset.disjoint_left]
    intro k hk hk2
    have := Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1
    have := Finset.mem_Ioc.mp hk2
    omega
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Nat.card_Ioc] at hcard
  have hc : (cnt N : ℝ) + (L - N : ℕ) ≤ cnt L := by
    have := (Nat.cast_le (α := ℝ)).mpr hcard
    push_cast at this; exact this
  have hLN : L - N = N / 3 := by omega
  rw [hLN] at hc
  have hN3 : (N : ℝ) / 3 - 1 ≤ ((N / 3 : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := N) (b := 3) (by norm_num)
    have : (N : ℝ) < (N / 3 : ℕ) * 3 + 3 := by exact_mod_cast this
    linarith
  have hLr : (L : ℝ) ≤ N + N / 3 := by
    have : ((N / 3 : ℕ) : ℝ) ≤ (N : ℝ) / 3 := Nat.cast_div_le
    rw [hL]; push_cast; linarith
  have hNM : M ≤ N := by omega
  have hLM : M ≤ L := by omega
  have e1 := hM N hNM
  have e2 := hM L hLM
  rw [Real.dist_eq, abs_lt] at e1 e2
  have hNr : (100 : ℝ) ≤ N := by
    have : ((M + 100 : ℕ) : ℝ) ≤ N := by exact_mod_cast hNge
    push_cast at this; linarith [(M.cast_nonneg : (0:ℝ) ≤ M)]
  have hLpos : (0 : ℝ) < L := by
    have : (N : ℝ) ≤ L := by exact_mod_cast (show N ≤ L by omega)
    linarith
  have hNpos : (0 : ℝ) < N := by linarith
  simp only [sub_zero] at e1 e2
  have f1 : (cnt N : ℝ) ≥ (1/2 - 1/100) * N := by
    have := e1.1; rw [lt_sub_iff_add_lt, lt_div_iff₀ hNpos] at this; linarith
  have f2 : (cnt L : ℝ) ≤ (1/2 + 1/100) * L := by
    have := e2.2; rw [sub_lt_iff_lt_add, div_lt_iff₀ hLpos] at this; linarith
  nlinarith
