import OMAStatements.S_oeis_a306526

/-!
Sources: https://oeis.org/A306526 and https://oeis.org/A306521

The two counting functions have increments at most one. For a sufficiently
large base their first and last crossing coincide exactly when there is one
tie after index two. Bracket the bases with a unique tie by phase windows
inside and outside the proposed half-open interval.
-/

namespace OMA.R_oeis_a306526_R1

open OMA.S_oeis_a306526 Filter
open scoped Topology

private theorem count_step (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Nat.count P n ≤ Nat.count P (n + 1) ∧ Nat.count P (n + 1) ≤ Nat.count P n + 1 := by
  rw [Nat.count_succ]
  split <;> omega

private theorem zero_step (b n : ℕ) :
    zeroDigitCount b n ≤ zeroDigitCount b (n + 1) ∧
      zeroDigitCount b (n + 1) ≤ zeroDigitCount b n + 1 := by
  simp only [zeroDigitCount, ← Nat.count_eq_card_filter_range]
  exact count_step (fun k => k = 0 ∨ 0 ∈ Nat.digits b k) (n + 1)

private theorem prime_step (n : ℕ) :
    Nat.primeCounting n ≤ Nat.primeCounting (n + 1) ∧
      Nat.primeCounting (n + 1) ≤ Nat.primeCounting n + 1 :=
  count_step Nat.Prime (n + 1)

private theorem between_tie (a b : ℕ → ℕ)
    (ha : ∀ n, a n ≤ a (n + 1)) (hb : ∀ n, b (n + 1) ≤ b n + 1)
    (u v : ℕ) (huv : u ≤ v) (hu : b u ≤ a u) (hv : a v ≤ b v) :
    ∃ k, u ≤ k ∧ k ≤ v ∧ a k = b k := by
  induction v, huv using Nat.le_induction with
  | base => exact ⟨u, le_rfl, le_rfl, le_antisymm hv hu⟩
  | succ v huv ih =>
    by_cases hp : a v ≤ b v
    · obtain ⟨k, huk, hkv, he⟩ := ih hp
      exact ⟨k, huk, by omega, he⟩
    · have ha' := ha v
      have hb' := hb v
      exact ⟨v + 1, by omega, le_rfl, by omega⟩

private theorem initial_strict (b : ℕ) (hb : 4 ≤ b) :
    zeroDigitCount b 3 < Nat.primeCounting 3 := by
  have hz : ((Finset.range 4).filter (fun k => k = 0 ∨ 0 ∈ Nat.digits b k)) = {0} := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, rfl | h⟩
      · rfl
      · by_contra hk₀
        have hkb : k < b := by omega
        rw [Nat.digits_of_lt b k hk₀ hkb] at h
        simp [Ne.symm hk₀] at h
    · rintro rfl
      exact ⟨by decide, Or.inl rfl⟩
  change (((Finset.range 4).filter (fun k => k = 0 ∨ 0 ∈ Nat.digits b k)).card) < Nat.primeCounting 3
  rw [hz, Finset.card_singleton]
  decide

private theorem multiple_count (b m : ℕ) (hb : 1 < b) : m + 1 ≤ zeroDigitCount b (b * m) := by
  let vals := (Finset.range (m + 1)).image (fun i => b * i)
  have hcard : vals.card = m + 1 := by
    rw [Finset.card_image_of_injective _ (mul_right_injective₀ (by omega : b ≠ 0)), Finset.card_range]
  rw [← hcard]
  apply Finset.card_le_card
  intro k hk
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hk
  apply Finset.mem_filter.2
  refine ⟨Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.mul_le_mul_left b (by simpa using Finset.mem_range.1 hi))), ?_⟩
  by_cases hi₀ : i = 0
  · exact Or.inl (by simp [hi₀])
  · exact Or.inr (by rw [Nat.digits_base_mul hb (Nat.pos_of_ne_zero hi₀)]; simp)

private theorem arbitrarily_negative (b : ℕ) (hb : 1 < b) (T : ℕ) :
    ∃ k ≥ T, Nat.primeCounting k < zeroDigitCount b k := by
  let x := fun m : ℕ => (b : ℝ) * m
  have hbR : (0 : ℝ) < b := by exact_mod_cast (show 0 < b by omega)
  have hx : Tendsto x atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hbR
  have hlog := Real.tendsto_log_atTop.comp hx
  have he : ∀ᶠ m in atTop, ((Nat.primeCounting ⌊x m⌋₊ : ℕ) : ℝ) ≤
      (Real.log 4 + 1) * x m / Real.log (x m) :=
    hx.eventually (Chebyshev.eventually_primeCounting_le (by norm_num : (0 : ℝ) < 1))
  obtain ⟨m, hp, hl, hm, hm₀⟩ := (he.and ((hlog.eventually_gt_atTop ((Real.log 4 + 1) * b)).and
    ((eventually_ge_atTop T).and (eventually_gt_atTop (0 : ℕ))))).exists
  change (Real.log 4 + 1) * (b : ℝ) < Real.log (x m) at hl
  have hfloor : ⌊x m⌋₊ = b * m := by
    dsimp [x]
    rw [← Nat.cast_mul, Nat.floor_natCast]
  rw [hfloor] at hp
  have hL : 0 < Real.log (x m) := lt_trans (by positivity) hl
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm₀
  have hlt : (Real.log 4 + 1) * x m / Real.log (x m) < (m : ℝ) := by
    apply (div_lt_iff₀ hL).2
    calc
      (Real.log 4 + 1) * x m = ((Real.log 4 + 1) * b) * m := by simp [x, mul_assoc]
      _ < Real.log (x m) * m := mul_lt_mul_of_pos_right hl hmR
      _ = (m : ℝ) * Real.log (x m) := mul_comm _ _
  have hpi : Nat.primeCounting (b * m) < m := by exact_mod_cast hp.trans_lt hlt
  exact ⟨b * m, hm.trans (Nat.le_mul_of_pos_left m (by omega)), hpi.trans_le (by
    have hz := multiple_count b m hb
    omega)⟩

private theorem coincide_iff_unique (b : ℕ) (hb : 4 ≤ b) : crossingsCoincide b ↔
    ∃! k : ℕ, 2 < k ∧ zeroDigitCount b k = Nat.primeCounting k := by
  let Z := zeroDigitCount b
  let P := Nat.primeCounting
  constructor
  · rintro ⟨k, hfirst, hlast⟩
    refine ⟨k, ⟨hfirst.1.1, le_antisymm hlast.1 hfirst.1.2⟩, ?_⟩
    rintro j ⟨hj, he⟩
    exact le_antisymm (hlast.2 he.le) (hfirst.2 ⟨hj, he.ge⟩)
  · rintro ⟨k, ⟨hk, he⟩, hunique⟩
    have hinit : Z 3 < P 3 := initial_strict b hb
    refine ⟨k, ⟨⟨hk, he.ge⟩, ?_⟩, ⟨he.le, ?_⟩⟩
    · rintro j ⟨hj, hle⟩
      by_contra! hlt
      obtain ⟨i, hi, hij, hit⟩ := between_tie P Z (fun n => (prime_step n).1)
        (fun n => (zero_step b n).2) 3 j (by omega) hinit.le hle
      have := hunique i ⟨by omega, hit.symm⟩
      omega
    · intro j hj
      by_contra! hlt
      obtain ⟨v, hv, hneg⟩ := arbitrarily_negative b (by omega) j
      obtain ⟨i, hij, _, hit⟩ := between_tie P Z (fun n => (prime_step n).1)
        (fun n => (zero_step b n).2) j v hv hj hneg.le
      have := hunique i ⟨by omega, hit.symm⟩
      omega

open Classical in
private theorem count_comparison (p q : ℕ → Prop) (B N : ℕ)
    (hpq : ∀ b ≥ B, p b → q b) :
    (((Finset.Icc 2 N).filter p).card : ℝ) ≤
      (((Finset.Icc 2 N).filter q).card : ℝ) + B := by
  have h : (Finset.Icc 2 N).filter p ⊆ ((Finset.Icc 2 N).filter q) ∪ Finset.range B := by
    intro b hb
    obtain ⟨hbN, hbp⟩ := Finset.mem_filter.1 hb
    by_cases hbB : B ≤ b
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hbN, hpq b hbB hbp⟩)
    · exact Finset.mem_union_right _ (Finset.mem_range.2 (lt_of_not_ge hbB))
  have hc := (Finset.card_le_card h).trans (Finset.card_union_le _ _)
  rw [Finset.card_range] at hc
  exact_mod_cast hc

open Classical in
private theorem phase_density (phase : ℕ → ℝ) (p : ℕ → Prop)
    (huniform : ∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
      Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun b => l ≤ phase b ∧ phase b < u)).card : ℝ) / N)
        atTop (𝓝 (u - l)))
    (hphase : ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ b ≥ K,
      ((1 / 2 + δ ≤ phase b ∧ phase b < 3 / 4 - δ) → p b) ∧
      (p b → (1 / 2 - δ ≤ phase b ∧ phase b < 3 / 4 + δ))) :
    Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter p).card : ℝ) / N) atTop (𝓝 (1 / 4)) := by
  let A := fun l u : ℝ => fun N : ℕ =>
    (((Finset.Icc 2 N).filter (fun b => l ≤ phase b ∧ phase b < u)).card : ℝ) / N
  apply Metric.tendsto_atTop.2
  intro ε hε
  let δ := min (ε / 8) (1 / 16)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδ₁ : δ ≤ ε / 8 := min_le_left _ _
  have hδ₂ : δ ≤ 1 / 16 := min_le_right _ _
  obtain ⟨K, hK⟩ := hphase δ hδ
  have hlo : Tendsto (A (1 / 2 + δ) (3 / 4 - δ)) atTop
      (𝓝 ((3 / 4 - δ) - (1 / 2 + δ))) := huniform _ _ (by linarith) (by linarith) (by linarith)
  have hhi : Tendsto (A (1 / 2 - δ) (3 / 4 + δ)) atTop
      (𝓝 ((3 / 4 + δ) - (1 / 2 - δ))) := huniform _ _ (by linarith) (by linarith) (by linarith)
  have hKlim : Tendsto (fun N : ℕ => (K : ℝ) / N) atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨N₁, hN₁⟩ := Metric.tendsto_atTop.1 hlo (ε / 4) (by positivity)
  obtain ⟨N₂, hN₂⟩ := Metric.tendsto_atTop.1 hhi (ε / 4) (by positivity)
  obtain ⟨N₃, hN₃⟩ := Metric.tendsto_atTop.1 hKlim (ε / 4) (by positivity)
  refine ⟨max N₁ (max N₂ N₃), fun N hN => ?_⟩
  have h₁ := hN₁ N (by omega)
  have h₂ := hN₂ N (by omega)
  have h₃ := hN₃ N (by omega)
  have hadd (p q : ℕ → Prop) [DecidablePred p] [DecidablePred q] (h : ∀ b ≥ K, p b → q b) :
      (((Finset.Icc 2 N).filter p).card : ℝ) / N ≤
        (((Finset.Icc 2 N).filter q).card : ℝ) / N + (K : ℝ) / N := by
    rw [← add_div]
    have hc := count_comparison p q K N h
    rw [Finset.filter_congr_decidable (Finset.Icc 2 N) p (Classical.decPred p),
      Finset.filter_congr_decidable (Finset.Icc 2 N) q (Classical.decPred q)] at hc
    exact div_le_div_of_nonneg_right hc (Nat.cast_nonneg _)
  have hlow : A (1 / 2 + δ) (3 / 4 - δ) N ≤
      (((Finset.Icc 2 N).filter p).card : ℝ) / N + (K : ℝ) / N :=
    hadd (fun b => 1 / 2 + δ ≤ phase b ∧ phase b < 3 / 4 - δ) p (fun b hb => (hK b hb).1)
  have hupp : (((Finset.Icc 2 N).filter p).card : ℝ) / N ≤
      A (1 / 2 - δ) (3 / 4 + δ) N + (K : ℝ) / N :=
    hadd p (fun b => 1 / 2 - δ ≤ phase b ∧ phase b < 3 / 4 + δ) (fun b hb => (hK b hb).2)
  rw [Real.dist_eq, abs_lt] at h₁ h₂ h₃ ⊢
  constructor <;> linarith only [h₁.1, h₂.2, h₃.2, hlow, hupp, hδ₁, hε]

open Classical in
/-- The fractional parts of `sqrt(b/log b)` have uniform interval frequencies. -/
def H1 : Prop :=
  let phase := fun b : ℕ => Int.fract (Real.sqrt ((b : ℝ) / Real.log b))
  ∀ l u : ℝ, 0 ≤ l → l < u → u ≤ 1 →
    Tendsto (fun N : ℕ => (((Finset.Icc 2 N).filter (fun b => l ≤ phase b ∧ phase b < u)).card : ℝ) / N)
      atTop (𝓝 (u - l))

/-- Except near the two phase endpoints, the location of the fractional part
predicts whether there is exactly one tie after index two. -/
def H2 : Prop :=
  let phase := fun b : ℕ => Int.fract (Real.sqrt ((b : ℝ) / Real.log b))
  let uniqueTie := fun b : ℕ => ∃! k : ℕ, 2 < k ∧ zeroDigitCount b k = Nat.primeCounting k
  ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ b ≥ B,
    ((1 / 2 + δ ≤ phase b ∧ phase b < 3 / 4 - δ) → uniqueTie b) ∧
    (uniqueTie b → (1 / 2 - δ ≤ phase b ∧ phase b < 3 / 4 + δ))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a306526.main := by
  classical
  intro huniform hphase
  refine phase_density (fun b => Int.fract (Real.sqrt ((b : ℝ) / Real.log b)))
    crossingsCoincide huniform ?_
  intro δ hδ
  obtain ⟨B, hB⟩ := hphase δ hδ
  refine ⟨max B 4, fun b hb => ?_⟩
  have hBb : B ≤ b := (le_max_left B 4).trans hb
  have h4b : 4 ≤ b := (le_max_right B 4).trans hb
  exact ⟨fun h => (coincide_iff_unique b h4b).2 ((hB b hBb).1 h),
    fun h => (hB b hBb).2 ((coincide_iff_unique b h4b).1 h)⟩

end OMA.R_oeis_a306526_R1
