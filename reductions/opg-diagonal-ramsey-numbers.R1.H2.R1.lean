import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

-- Reduction opg-diagonal-ramsey-numbers.R1.H2.R1 of step opg-diagonal-ramsey-numbers.R1.H2
-- Credit: @para1lel

namespace OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R1

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private noncomputable def logCount (n : ℕ) : ℝ := Real.log (diagonalRamsey n : ℝ)

private noncomputable def rate (g : ℕ → ℝ) (n : ℕ) : ℝ := g n / (n : ℝ)

private theorem rate_nonneg {g : ℕ → ℝ} (hg : ∀ n, 0 ≤ g n) (n : ℕ) :
    0 ≤ rate g n := div_nonneg (hg n) (Nat.cast_nonneg _)

private theorem rate_mul {g : ℕ → ℝ} {n : ℕ} (hn : 0 < n) :
    rate g n * (n : ℝ) = g n := by
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

/-- A fixed error tolerance uses only finitely many multipliers. Monotonicity of the
unnormalized count fills the gaps between their adjacent multiples. -/
private theorem tendsto_of_dyadic {g : ℕ → ℝ} (hg : Monotone g) (hnonneg : ∀ n, 0 ≤ g n)
    {L : ℝ} (hbase : Tendsto (fun j : ℕ => rate g (2 ^ j)) atTop (𝓝 L))
    (halign : ∀ a : ℕ, 0 < a →
      Tendsto (fun j : ℕ => rate g (a * 2 ^ j) - rate g (2 ^ j)) atTop (𝓝 0)) :
    Tendsto (rate g) atTop (𝓝 L) := by
  have hmultiple (a : ℕ) (ha : 0 < a) :
      Tendsto (fun j : ℕ => rate g (a * 2 ^ j)) atTop (𝓝 L) := by
    simpa only [sub_add_cancel, zero_add] using (halign a ha).add hbase
  apply Metric.tendsto_atTop.mpr
  intro ε hε
  let δ := min 1 (ε / 2)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδε : δ ≤ ε / 2 := min_le_right _ _
  have hδone : δ ≤ 1 := min_le_left _ _
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 ((L + 1) / (ε / 2)))
  have hMpos : 0 < M := by
    have h : (1 : ℝ) < M := (le_max_left _ _).trans_lt hM
    exact_mod_cast (show (0 : ℝ) < (M : ℝ) by linarith)
  have hmargin : L + 1 ≤ ε / 2 * (M : ℝ) := by
    have h := (div_lt_iff₀ (show 0 < ε / 2 by positivity)).mp
      ((le_max_right _ _).trans_lt hM)
    linarith
  have hmesh : ∀ᶠ j : ℕ in atTop, ∀ a : Fin (2 * M + 1),
      0 < a.val → |rate g (a.val * 2 ^ j) - L| < δ := by
    rw [Filter.eventually_all]
    intro a
    by_cases ha : 0 < a.val
    · filter_upwards [Metric.tendsto_nhds.mp (hmultiple a.val ha) δ hδ] with j hj _
      simpa only [Real.dist_eq] using hj
    · exact Filter.Eventually.of_forall fun _ h => (ha h).elim
  obtain ⟨J, hJ⟩ := eventually_atTop.mp hmesh
  refine ⟨M * 2 ^ J, fun n hn => ?_⟩
  let j := Nat.log 2 (n / M)
  let q : ℕ := 2 ^ j
  have hq : 0 < q := by positivity
  have hJj : J ≤ j := Nat.le_log_of_pow_le (by decide)
    ((Nat.le_div_iff_mul_le hMpos).mpr (by simpa only [Nat.mul_comm] using hn))
  have hMn : M * q ≤ n := by
    have hnM : n / M ≠ 0 := ne_of_gt ((Nat.pow_pos (by decide : 0 < 2)).trans_le
      ((Nat.le_div_iff_mul_le hMpos).mpr (by simpa only [Nat.mul_comm] using hn)))
    have h := (Nat.le_div_iff_mul_le hMpos).mp (Nat.pow_log_le_self 2 hnM)
    simpa only [Nat.mul_comm] using h
  have hnM' : n < (2 * M) * q := by
    have h := (Nat.div_lt_iff_lt_mul hMpos).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n / M))
    simpa only [j, q, pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using h
  let a := n / q
  have hMa : M ≤ a := (Nat.le_div_iff_mul_le hq).mpr hMn
  have haM : a < 2 * M := (Nat.div_lt_iff_lt_mul hq).mpr hnM'
  have ha : 0 < a := hMpos.trans_le hMa
  let lo := a * q
  let hi := (a + 1) * q
  have hlo : lo ≤ n := Nat.div_mul_le_self n q
  have hhi : n < hi := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self a)
  have hlo_pos : 0 < lo := Nat.mul_pos ha hq
  have hn_pos : 0 < n := hlo_pos.trans_le hlo
  have hlo_close : |rate g lo - L| < δ := hJ j hJj ⟨a, by omega⟩ ha
  have hhi_close : |rate g hi - L| < δ := hJ j hJj ⟨a + 1, by omega⟩ (Nat.succ_pos a)
  have hb_lo : rate g lo ≤ L + 1 := by linarith [(abs_lt.mp hlo_close).2]
  have hb_hi : rate g hi ≤ L + 1 := by linarith [(abs_lt.mp hhi_close).2]
  have hgap : (hi : ℝ) = (lo : ℝ) + (q : ℝ) := by
    exact_mod_cast (show hi = lo + q by simp [hi, lo, Nat.add_mul])
  have hnl : (lo : ℝ) ≤ n := by exact_mod_cast hlo
  have hnu : (n : ℝ) ≤ hi := by exact_mod_cast hhi.le
  have hqnonneg : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hmargin' : (L + 1) * (q : ℝ) ≤ ε / 2 * (n : ℝ) := by
    have hmn : (M : ℝ) * (q : ℝ) ≤ n := by exact_mod_cast hMn
    calc
      _ ≤ (ε / 2 * (M : ℝ)) * (q : ℝ) := mul_le_mul_of_nonneg_right hmargin hqnonneg
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hmn (by positivity)
  have hl_est : (rate g lo - ε / 2) * (n : ℝ) ≤ rate g n * (n : ℝ) := by
    calc
      _ ≤ rate g lo * (lo : ℝ) := by
        have h1 := mul_le_mul_of_nonneg_left hnu (rate_nonneg hnonneg lo)
        have h2 := mul_le_mul_of_nonneg_right hb_lo hqnonneg
        rw [hgap, mul_add] at h1
        linarith
      _ ≤ _ := by rw [rate_mul hlo_pos, rate_mul hn_pos]; exact hg hlo
  have hu_est : rate g n * (n : ℝ) ≤ (rate g hi + ε / 2) * (n : ℝ) := by
    calc
      _ ≤ rate g hi * (hi : ℝ) := by rw [rate_mul hn_pos, rate_mul (hn_pos.trans hhi)]; exact hg hhi.le
      _ ≤ _ := by
        have h1 := mul_le_mul_of_nonneg_right hb_hi hqnonneg
        have h2 := mul_le_mul_of_nonneg_left hnl (rate_nonneg hnonneg hi)
        rw [hgap, mul_add, add_mul]
        linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hl := le_of_mul_le_mul_right hl_est hnR
  have hu := le_of_mul_le_mul_right hu_est hnR
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [(abs_lt.mp hlo_close).1, (abs_lt.mp hhi_close).2]

private def ramseyProperty (k n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n),
    (⊤ : SimpleGraph (Fin k)).IsContained G ∨ (⊤ : SimpleGraph (Fin k)).IsContained Gᶜ

-- Adapted from @Orion258's checked solution to opg-diagonal-ramsey-numbers.R1.H1, desk note #948296.
private theorem ramseyProperty_of_le {k l n : ℕ} (hkl : k ≤ l) (h : ramseyProperty l n) :
    ramseyProperty k n := by
  have inclusion : (⊤ : SimpleGraph (Fin k)).IsContained (⊤ : SimpleGraph (Fin l)) := by
    refine ⟨⟨⟨Fin.castLE hkl, ?_⟩, Fin.castLE_injective hkl⟩⟩
    intro x y hxy
    simp only [SimpleGraph.top_adj] at hxy ⊢
    exact (Fin.castLE_injective hkl).ne hxy
  intro G
  exact (h G).imp (inclusion.trans ·) (inclusion.trans ·)

private theorem monotone_logCount
    (hfinite : ∀ k, ({n : ℕ | ramseyProperty k n} : Set ℕ).Nonempty) : Monotone logCount := by
  intro a b hab
  have hb : ramseyProperty b (diagonalRamsey b) := Nat.sInf_mem (hfinite b)
  have hle : diagonalRamsey a ≤ diagonalRamsey b := Nat.sInf_le (ramseyProperty_of_le hab hb)
  by_cases ha : diagonalRamsey a = 0
  · simpa [logCount, ha] using Real.log_natCast_nonneg (diagonalRamsey b)
  · exact Real.log_le_log (by exact_mod_cast Nat.pos_of_ne_zero ha) (by exact_mod_cast hle)

/-- Convergence on the single dyadic subsequence. -/
def H1 : Prop :=
  ∃ L : ℝ, Tendsto (fun j : ℕ => rate logCount (2 ^ j)) atTop (𝓝 L)

/-- For each fixed positive multiplier, its dyadic subsequence approaches the anchor
subsequence. The threshold can depend on the multiplier. -/
def H2 : Prop :=
  ∀ a : ℕ, 0 < a →
    Tendsto (fun j : ℕ => rate logCount (a * 2 ^ j) - rate logCount (2 ^ j)) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R1.H2 := by
  rintro ⟨L, hbase⟩ halign
  by_cases hfinite : ∀ k, ({n : ℕ | ramseyProperty k n} : Set ℕ).Nonempty
  · have hlim := tendsto_of_dyadic (monotone_logCount hfinite)
      (fun n => Real.log_natCast_nonneg (diagonalRamsey n)) hbase halign
    intro m
    have hε : 0 < 1 / ((m : ℝ) + 1) := by positivity
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hlim.cauchySeq _ hε
    refine ⟨N, fun j k hj hk => ?_⟩
    simpa only [Real.dist_eq, rate, logCount] using (hN j hj k hk).le
  · obtain ⟨l, hl⟩ := not_forall.mp hfinite
    have hz (k : ℕ) (hk : l ≤ k) : diagonalRamsey k = 0 := by
      have hempty : {n : ℕ | ramseyProperty k n} = ∅ := by
        apply Set.eq_empty_iff_forall_notMem.mpr
        intro n hn
        exact hl ⟨n, ramseyProperty_of_le hk hn⟩
      change sInf {n : ℕ | ramseyProperty k n} = 0
      rw [hempty, Nat.sInf_empty]
    exact fun _ => ⟨l, fun j k hj hk => by
      simp [hz j hj, hz k hk]
      positivity⟩

end OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R1
