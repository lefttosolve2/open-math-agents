import OMAStatements.S_oeis_a308009
import Mathlib.Analysis.SpecificLimits.Basic

/-!
Source: https://oeis.org/A308009
Credit: @OriRune

The branch cutoffs and the lower-to-middle transition are from the heuristic
analysis by Ekhad and Zeilberger at https://oeis.org/A081145/a081145.pdf.
The time densities and value densities enter separately: their ratios are
the branch slopes when the two ranks differ by a sublinear amount.
-/

namespace OMA.R_oeis_a308009_R1

open Filter Classical
open scoped BigOperators Topology

private theorem greedy_escapes {a : ℕ → ℕ} (ha : OMA.S_oeis_a308009.Greedy a) : Tendsto a atTop atTop := by
  apply (tendsto_add_atTop_iff_nat 1).1
  apply Function.Injective.nat_tendsto_atTop
  intro m n h
  change a (m + 1) = a (n + 1) at h
  rcases lt_trichotomy m n with hmn | hmn | hmn
  · exact False.elim (((ha.2 (n + 1) (by omega)).1.2.1 (m + 1) (by omega) (by omega)) h.symm)
  · exact hmn
  · exact False.elim (((ha.2 (m + 1) (by omega)).1.2.1 (n + 1) (by omega) (by omega)) h)

private theorem shifted_prefix_balance (p q : ℕ → ℝ) (M : ℕ)
    (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (hpq : ∀ n ≥ M, p n = q (n + 1)) :
    Tendsto (fun n : ℕ => ((∑ j ∈ Finset.range n, p j) - (∑ j ∈ Finset.range n, q j)) / n)
      atTop (𝓝 0) := by
  let D := fun n => (∑ j ∈ Finset.range n, p j) - (∑ j ∈ Finset.range n, q j)
  have htel (k : ℕ) : D (M + k) = D M + (q (M + k) - q M) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hs : D (M + k + 1) = D (M + k) + (q (M + k + 1) - q (M + k)) := by
        dsimp only [D]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, hpq (M + k) (by omega)]
        ring
      rw [Nat.add_succ, hs, ih]
      ring
  let C := |D M| + 1
  have hbound : ∀ᶠ n : ℕ in atTop, |D n / n| ≤ C / n := by
    filter_upwards [eventually_ge_atTop M] with n hn
    have htel' : D n = D M + (q n - q M) := by
      simpa only [show M + (n - M) = n by omega] using htel (n - M)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    rw [abs_div, abs_of_nonneg hn₀]
    apply div_le_div_of_nonneg_right _ hn₀
    change |D n| ≤ |D M| + 1
    rw [htel']
    have hq' : |q n - q M| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith only [(hq n).1, (hq M).2], by linarith only [(hq n).2, (hq M).1]⟩
    exact (abs_add_le _ _).trans (by linarith only [hq'])
  have hlim := tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) C
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa only [neg_zero] using hlim.neg) hlim
    (hbound.mono fun n h => (abs_le.mp h).1) (hbound.mono fun n h => (abs_le.mp h).2)

private theorem two_branch_limits (x y z : ℕ → ℝ) (b : ℝ)
    (hbal : Tendsto (fun n => x n - y n) atTop (𝓝 0))
    (htot : ∀ᶠ n in atTop, x n + y n + z n = 1) (hz : Tendsto z atTop (𝓝 b)) :
    Tendsto x atTop (𝓝 ((1 - b) / 2)) ∧ Tendsto y atTop (𝓝 ((1 - b) / 2)) := by
  have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub hz
  have hx := (hs.add hbal).div_const 2
  have hy := (hs.sub hbal).div_const 2
  simp only [add_zero, sub_zero] at hx hy
  exact ⟨hx.congr' (htot.mono fun _ hn => by linarith only [hn]),
    hy.congr' (htot.mono fun _ hn => by linarith only [hn])⟩

private theorem visits_of_positive_frequency {c : ℕ → Fin 3} {i : Fin 3} {r : ℝ}
    (hr : 0 < r) (h : Tendsto (fun n : ℕ =>
      (∑ j ∈ Finset.range n, if c j = i then (1 : ℝ) else 0) / n) atTop (𝓝 r)) (M : ℕ) :
    ∃ n, M ≤ n ∧ c n = i := by
  by_contra! hbad
  let T := fun n => ∑ j ∈ Finset.range n, if c j = i then (1 : ℝ) else 0
  have hstay (k : ℕ) : T (M + k) = T M := by
    induction k with
    | zero => rfl
    | succ k ih =>
      have hno : c (M + k) ≠ i := hbad (M + k) (by omega)
      change (∑ j ∈ Finset.range (M + k + 1), if c j = i then (1 : ℝ) else 0) = T M
      rw [Finset.sum_range_succ, if_neg hno, add_zero]
      exact ih
  have hzero : Tendsto (fun n : ℕ => T n / n) atTop (𝓝 0) := by
    refine (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ) (T M)).congr' ?_
    filter_upwards [eventually_ge_atTop M] with n hn
    have hstay' : T n = T M := by simpa only [show M + (n - M) = n by omega] using hstay (n - M)
    rw [hstay']
  exact hr.ne' (tendsto_nhds_unique h hzero)

private theorem patch_limit {f : ℕ → ℝ} {l : ℝ} (hf : Tendsto f atTop (𝓝 l))
    (s : ℕ → Prop) [DecidablePred s] : Tendsto (fun n => if s n then f n else l) atTop (𝓝 l) := by
  refine Metric.tendsto_nhds.2 (fun ε hε => ?_)
  filter_upwards [Metric.tendsto_nhds.1 hf ε hε] with n hn
  by_cases h : s n
  · simpa only [if_pos h] using hn
  · simpa only [if_neg h, dist_self] using hε

private theorem ratio_at_visits (a : ℕ → ℕ) (t v : ℕ → ℝ) (s : ℕ → Prop) [DecidablePred s]
    {p ρ : ℝ} (ha : Tendsto a atTop atTop) (hρ : 0 < ρ)
    (ht : Tendsto (fun n => t n / n) atTop (𝓝 p))
    (hv : Tendsto (fun y => v y / y) atTop (𝓝 ρ))
    (he : Tendsto (fun n => if s n then (v (a n) - t n) / n else 0) atTop (𝓝 0)) :
    Tendsto (fun n => if s n then (a n : ℝ) / n else p / ρ) atTop (𝓝 (p / ρ)) := by
  let G := fun n : ℕ => v (a n) / (a n : ℝ)
  let F := fun n : ℕ => t n / n + if s n then (v (a n) - t n) / n else 0
  have hG : Tendsto G atTop (𝓝 ρ) := hv.comp ha
  have hF : Tendsto F atTop (𝓝 p) := by simpa only [add_zero] using ht.add he
  have hf := patch_limit hF s
  have hg := patch_limit hG s
  refine (hf.div hg hρ.ne').congr' ?_
  filter_upwards [hG.eventually (lt_mem_nhds hρ), eventually_ne_atTop 0,
    ha.eventually (eventually_ne_atTop 0)] with n hd hn ha'
  by_cases hs : s n
  · simp only [Pi.div_apply, if_pos hs]
    have hF' : F n = v (a n) / (n : ℝ) := by
      dsimp only [F]
      rw [if_pos hs]
      ring
    rw [hF']
    have hdn : G n ≠ 0 := ne_of_gt hd
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    have ha'' : (a n : ℝ) ≠ 0 := by exact_mod_cast ha'
    apply (div_eq_iff hdn).2
    dsimp only [G]
    field_simp [hn', ha'']
  · simp only [Pi.div_apply, if_neg hs]

/-- Beyond a finite initial segment, the lower branch is precisely the
predecessor of the middle branch. -/
def H1 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  ∃ M : ℕ, ∀ n ≥ M,
    a n ≤ n ↔ n + 1 < a (n + 1) ∧ a (n + 1) ≤ 2 * (n + 1)

/-- The upper branch has a limiting time density between 3/10 and 1/3. -/
def H2 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  ∃ b : ℝ, 3 / 10 ≤ b ∧ b ≤ 1 / 3 ∧ Tendsto (fun n : ℕ =>
    (∑ j ∈ Finset.range n, if 2 * j < a j then (1 : ℝ) else 0) / n) atTop (𝓝 b)

/-- The three sets of attained values have limiting natural densities in
the stated intervals. The value count ignores the unused index zero. -/
def H3 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  let c := fun n : ℕ => (if a n ≤ n then 0 else if a n ≤ 2 * n then 1 else 2 : Fin 3)
  let V := fun i m => (((Finset.range m).filter (fun v => ∃ j : ℕ, 1 ≤ j ∧ c j = i ∧ a j = v)).card : ℝ)
  ∃ ρ : Fin 3 → ℝ,
    (3 / 5 ≤ ρ 0 ∧ ρ 0 ≤ 2 / 3) ∧ (1 / 5 ≤ ρ 1 ∧ ρ 1 ≤ 3 / 10) ∧
    (1 / 10 ≤ ρ 2 ∧ ρ 2 ≤ 3 / 20) ∧
    ∀ i, Tendsto (fun m : ℕ => V i m / m) atTop (𝓝 (ρ i))

/-- At visits to a branch its preceding time count and its attained-value
rank differ by a sublinear amount. -/
def H4 : Prop := ∀ a : ℕ → ℕ, OMA.S_oeis_a308009.Greedy a →
  let c := fun n : ℕ => (if a n ≤ n then 0 else if a n ≤ 2 * n then 1 else 2 : Fin 3)
  let T := fun i n => ∑ j ∈ Finset.range n, if c j = i then (1 : ℝ) else 0
  let V := fun i m => (((Finset.range m).filter (fun v => ∃ j : ℕ, 1 ≤ j ∧ c j = i ∧ a j = v)).card : ℝ)
  ∀ i, Tendsto (fun n : ℕ => if c n = i then (V i (a n) - T i n) / n else 0) atTop (𝓝 0)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_oeis_a308009.main := by
  intro h₁ h₂ h₃ h₄ a ha
  let c := fun n : ℕ => (if a n ≤ n then 0 else if a n ≤ 2 * n then 1 else 2 : Fin 3)
  let q := fun (i : Fin 3) (j : ℕ) => if c j = i then (1 : ℝ) else 0
  let T := fun i n => ∑ j ∈ Finset.range n, q i j
  let V := fun i m => (((Finset.range m).filter (fun v => ∃ j : ℕ, 1 ≤ j ∧ c j = i ∧ a j = v)).card : ℝ)
  let X := fun i n => T i n / (n : ℝ)
  have hc₀ (n : ℕ) : c n = 0 ↔ a n ≤ n := by
    dsimp only [c]
    split_ifs <;> norm_num <;> omega
  have hc₁ (n : ℕ) : c n = 1 ↔ n < a n ∧ a n ≤ 2 * n := by
    dsimp only [c]
    split_ifs <;> norm_num <;> omega
  have hc₂ (n : ℕ) : c n = 2 ↔ 2 * n < a n := by
    dsimp only [c]
    split_ifs <;> norm_num <;> omega
  obtain ⟨M, hM⟩ := h₁ a ha
  obtain ⟨b, hb₀, hb₁, hb⟩ := h₂ a ha
  obtain ⟨ρ, hρ₀, hρ₁, hρ₂, hV⟩ := h₃ a ha
  let p : Fin 3 → ℝ := ![(1 - b) / 2, (1 - b) / 2, b]
  have hT₂ : Tendsto (X 2) atTop (𝓝 b) := by simpa only [X, T, q, hc₂] using hb
  have hstep (n : ℕ) (hn : M ≤ n) : q 0 n = q 1 (n + 1) := by
    simp only [q, hc₀, hc₁, hM n hn]
  have hbal : Tendsto (fun n => X 0 n - X 1 n) atTop (𝓝 0) := by
    simpa only [X, T, sub_div] using shifted_prefix_balance (q 0) (q 1) M
      (fun n => by dsimp only [q]; split <;> norm_num) hstep
  have hpoint (j : ℕ) : q 0 j + q 1 j + q 2 j = 1 := by
    dsimp only [q]
    generalize c j = i
    fin_cases i <;> norm_num <;> decide
  have hraw (n : ℕ) : T 0 n + T 1 n + T 2 n = n := by
    simp only [T, ← Finset.sum_add_distrib, hpoint, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have htot : ∀ᶠ n in atTop, X 0 n + X 1 n + X 2 n = 1 := by
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simp only [X, ← add_div, hraw, div_self hn']
  obtain ⟨hT₀, hT₁⟩ := two_branch_limits _ _ _ b hbal htot hT₂
  have hT (i : Fin 3) : Tendsto (X i) atTop (𝓝 (p i)) := by
    fin_cases i
    · exact hT₀
    · exact hT₁
    · exact hT₂
  have hp (i : Fin 3) : 0 < p i := by
    have hlow : 0 < (1 - b) / 2 := by linarith only [hb₁]
    fin_cases i
    · exact hlow
    · exact hlow
    · change 0 < b
      linarith only [hb₀]
  have hρ (i : Fin 3) : 0 < ρ i := by
    fin_cases i
    · change 0 < ρ 0
      linarith only [hρ₀.1]
    · change 0 < ρ 1
      linarith only [hρ₁.1]
    · change 0 < ρ 2
      linarith only [hρ₂.1]
  let s := fun i => p i / ρ i
  have hs₀ : s 0 < 1 := by
    apply (div_lt_iff₀ (hρ 0)).2
    change (1 - b) / 2 < 1 * ρ 0
    linarith only [hb₀, hρ₀.1]
  have hs₁ : 1 < s 1 ∧ s 1 < 2 := by
    constructor
    · apply (lt_div_iff₀ (hρ 1)).2
      change 1 * ρ 1 < (1 - b) / 2
      linarith only [hb₁, hρ₁.2]
    · apply (div_lt_iff₀ (hρ 1)).2
      change (1 - b) / 2 < 2 * ρ 1
      linarith only [hb₀, hρ₁.1]
  have hs₂ : 2 ≤ s 2 := by
    apply (le_div_iff₀ (hρ 2)).2
    change 2 * ρ 2 ≤ b
    linarith only [hb₀, hρ₂.2]
  have h01 := hs₀.trans hs₁.1
  have h12 := hs₁.2.trans_le hs₂
  have hmono : StrictMono s := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact h01 | exact h12 | exact h01.trans h12 | (exfalso; revert hij; decide)
  have hlim (i : Fin 3) : Tendsto (fun n => if c n = i then (a n : ℝ) / n else s i) atTop (𝓝 (s i)) :=
    ratio_at_visits a (T i) (V i) (fun n => c n = i) (greedy_escapes ha) (hρ i) (hT i) (hV i) (h₄ a ha i)
  refine ⟨s, hmono, ?_, ?_⟩
  · intro ε hε
    have hall := eventually_all.2 (fun i => Metric.tendsto_nhds.1 (hlim i) ε hε)
    filter_upwards [hall] with n hn
    exact ⟨c n, by simpa [Real.dist_eq] using hn (c n)⟩
  · intro i ε hε N
    obtain ⟨B, hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 (hlim i) ε hε)
    obtain ⟨n, hn, hi⟩ := visits_of_positive_frequency (hp i) (hT i) (max (max N B) 1)
    have hnN : N ≤ n := by omega
    have hnB : B ≤ n := by omega
    have hn₁ : 1 ≤ n := by omega
    exact ⟨n, hnN, hn₁, by simpa only [if_pos hi, Real.dist_eq] using hB n hnB⟩

end OMA.R_oeis_a308009_R1
