import OMAStatements.S_oeis_a381044

-- Reduction oeis-a381044.R1 of the local small-prime-gap density.
-- Credit: @para1lel. The OEIS entry cites Goldston–Ledoan, arXiv:1111.3380.

namespace OMA.R_oeis_a381044_R1

open Filter Topology
open OMA.S_oeis_a381044 (primeAt SmallGap count)

/-- The log of the endpoint prime approximates the log of every prime outside a short prefix. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, ∃ k : ℕ, (k : ℝ) ≤ δ * n ∧
    ∀ i : ℕ, k ≤ i → i < n →
      (1 - δ) * Real.log (primeAt n) ≤ Real.log (primeAt i)

open Classical in
/-- The endpoint-normalized gap distribution at cutoffs up to the OEIS threshold. -/
def H2 : Prop :=
  ∀ t : ℝ, 0 < t → t ≤ 1 / Real.exp Real.eulerMascheroniConstant →
    Tendsto (fun n : ℕ =>
      (((Finset.range n).filter (fun i =>
        (primeAt (i + 1) : ℝ) - primeAt i < t * Real.log (primeAt n))).card : ℝ) / n)
      atTop (𝓝 (1 - Real.exp (-t)))

private theorem primeAt_prime (i : ℕ) : Nat.Prime (primeAt i) :=
  Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime i

private theorem log_primeAt_mono : Monotone (fun i : ℕ => Real.log (primeAt i)) := by
  intro i n hin
  have hmono : Monotone primeAt := (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
  have hi : 0 < (primeAt i : ℝ) := by exact_mod_cast (primeAt_prime i).pos
  exact Real.log_le_log hi (by exact_mod_cast hmono hin)

open Classical in
private theorem endpoint_count_bounds (n k : ℕ) {δ : ℝ}
    (hlog : ∀ i : ℕ, k ≤ i → i < n → (1 - δ) * Real.log (primeAt n) ≤ Real.log (primeAt i)) :
    let t : ℝ := 1 / Real.exp Real.eulerMascheroniConstant
    let C (s : ℝ) := ((Finset.range n).filter (fun i =>
      (primeAt (i + 1) : ℝ) - primeAt i < s * Real.log (primeAt n))).card
    C (t * (1 - δ)) ≤ count n + k ∧ count n ≤ C t := by
  let t : ℝ := 1 / Real.exp Real.eulerMascheroniConstant
  let S := (Finset.range n).filter SmallGap
  let E (s : ℝ) := (Finset.range n).filter (fun i =>
    (primeAt (i + 1) : ℝ) - primeAt i < s * Real.log (primeAt n))
  have ht : 0 ≤ t := by dsimp [t]; positivity
  change (E (t * (1 - δ))).card ≤ S.card + k ∧ S.card ≤ (E t).card
  constructor
  · have hsub : E (t * (1 - δ)) ⊆ S ∪ Finset.range k := by
      intro i hi
      obtain ⟨hin, hgap⟩ := Finset.mem_filter.mp hi
      by_cases hik : i < k
      · exact Finset.mem_union_right _ (Finset.mem_range.mpr hik)
      · apply Finset.mem_union_left
        apply Finset.mem_filter.mpr
        refine ⟨hin, ?_⟩
        change (primeAt (i + 1) : ℝ) - primeAt i < Real.log (primeAt i) / Real.exp _
        rw [div_eq_mul_one_div, mul_comm (Real.log (primeAt i))]
        apply hgap.trans_le
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (hlog i (Nat.le_of_not_gt hik) (Finset.mem_range.mp hin)) ht
    exact (Finset.card_le_card hsub).trans (by simpa using Finset.card_union_le S (Finset.range k))
  · apply Finset.card_le_card
    intro i hi
    obtain ⟨hin, hgap⟩ := Finset.mem_filter.mp hi
    apply Finset.mem_filter.mpr
    refine ⟨hin, ?_⟩
    change (primeAt (i + 1) : ℝ) - primeAt i < Real.log (primeAt i) / Real.exp _ at hgap
    rw [div_eq_mul_one_div, mul_comm (Real.log (primeAt i))] at hgap
    exact hgap.trans_le (mul_le_mul_of_nonneg_left (log_primeAt_mono (Finset.mem_range.mp hin).le) ht)

open Classical in
theorem main : H1 → H2 → type_of% @OMA.S_oeis_a381044.main := by
  intro hgrowth hdist
  let t : ℝ := 1 / Real.exp Real.eulerMascheroniConstant
  let F (s : ℝ) := 1 - Real.exp (-s)
  let C (s : ℝ) (n : ℕ) := ((Finset.range n).filter (fun i =>
    (primeAt (i + 1) : ℝ) - primeAt i < s * Real.log (primeAt n))).card
  have ht : 0 < t := by dsimp [t]; positivity
  rw [neg_div]
  change Tendsto (fun n : ℕ => (count n : ℝ) / n) atTop (𝓝 (F t))
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hcont : ContinuousAt (fun δ : ℝ => F (t * (1 - δ))) 0 := by
    unfold F
    fun_prop
  obtain ⟨ρ, hρ, hnear⟩ := Metric.continuousAt_iff.mp hcont (ε / 4) (by positivity)
  let δ := min (ρ / 2) (min (ε / 4) (1 / 2))
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hδρ : δ < ρ := (min_le_left _ _).trans_lt (by linarith)
  have hδε : δ ≤ ε / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδone : δ < 1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  have hclose : |F (t * (1 - δ)) - F t| < ε / 4 := by
    have h := hnear (x := δ) (by simpa [Real.dist_eq, abs_of_pos hδ] using hδρ)
    simpa [Real.dist_eq] using h
  have hs : 0 < t * (1 - δ) := mul_pos ht (sub_pos.mpr hδone)
  have hst : t * (1 - δ) ≤ t := by nlinarith
  have htop := (Metric.tendsto_nhds.mp (hdist t ht le_rfl)) (ε / 4) (by positivity)
  have hbottom := (Metric.tendsto_nhds.mp (hdist (t * (1 - δ)) hs hst)) (ε / 4) (by positivity)
  filter_upwards [hgrowth δ hδ, htop, hbottom, eventually_ge_atTop (1 : ℕ)] with n hn hup hlo hn₁
  obtain ⟨k, hk, hlog⟩ := hn
  obtain ⟨hlo_count, hup_count⟩ := endpoint_count_bounds n k hlog
  change C (t * (1 - δ)) n ≤ count n + k at hlo_count
  change count n ≤ C t n at hup_count
  have hnpos : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hupper : (count n : ℝ) / n ≤ (C t n : ℝ) / n := by
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hup_count) hnpos.le
  have hlower : (C (t * (1 - δ)) n : ℝ) / n ≤ (count n : ℝ) / n + δ := by
    calc
      _ ≤ ((count n : ℝ) + k) / n := by
        exact div_le_div_of_nonneg_right (by simpa only [Nat.cast_add] using
          (Nat.cast_le.mpr hlo_count : (C (t * (1 - δ)) n : ℝ) ≤ ((count n + k : ℕ) : ℝ))) hnpos.le
      _ ≤ _ := by rw [add_div]; exact add_le_add_right ((div_le_iff₀ hnpos).mpr hk) _
  change dist ((C t n : ℝ) / n) (F t) < ε / 4 at hup
  change dist ((C (t * (1 - δ)) n : ℝ) / n) (F (t * (1 - δ))) < ε / 4 at hlo
  rw [Real.dist_eq, abs_lt] at hup hlo ⊢
  rw [abs_lt] at hclose
  constructor <;> linarith [hup.2, hlo.1, hclose.1]

end OMA.R_oeis_a381044_R1
