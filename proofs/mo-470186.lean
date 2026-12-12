import OMAStatements.S_mo_470186
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sobolev evaluation and the precise spectral summability criterion

Source https://mathoverflow.net/questions/470186 by geometricK.
Proof by @kimihiro64. Test point evaluation with coordinates divided
by the spectral weights, then integrate. For necessity build finite
rows whose sums are small but first moments grow without bound.
-/

open MeasureTheory Set Filter
open scoped Topology
noncomputable section
namespace OMA.S_mo_470186

section
variable {ι X : Type*} {L a : ι → ℝ}

lemma w_one (t : ℝ) : 1 ≤ w t := le_add_of_nonneg_right (sq_nonneg _)

lemma w_pos (t : ℝ) : 0 < w t := zero_lt_one.trans_le (w_one t)

lemma graph_le (k : ℕ) (t : ℝ) : graph k t ≤ ((k : ℝ) + 1) * w t ^ k := by
  have hl (j) (hj : j ∈ Finset.range (k + 1)) : (t ^ 2) ^ j ≤ w t ^ k :=
    (pow_le_pow_left₀ (sq_nonneg t) (show t ^ 2 ≤ w t from le_add_of_nonneg_left zero_le_one) j).trans
      (pow_le_pow_right₀ (w_one t) (Nat.le_of_lt_succ (Finset.mem_range.mp hj)))
  simpa only [graph, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one] using
    (Finset.range (k+1)).sum_le_card_nsmul (fun j => (t ^ 2) ^ j) (w t ^ k) hl

lemma w_le_graph (k : ℕ) (t : ℝ) : w t ^ k ≤ 2 ^ k * graph k t := by
  have term (j) (hj : j ≤ k) : (t^2)^j ≤ graph k t :=
    Finset.single_le_sum (f := fun l => (t^2)^l)
      (fun _ _ => pow_nonneg (sq_nonneg t) _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  rcases le_total (t^2) 1 with ht | ht
  · have h : w t ≤ 2 := by unfold w; linarith
    have h1 : 1 ≤ graph k t := by simpa only [pow_zero] using term 0 (Nat.zero_le k)
    exact (pow_le_pow_left₀ (w_pos t).le h k).trans (le_mul_of_one_le_right (by positivity) h1)
  · have h : w t ≤ 2 * t^2 := by unfold w; linarith
    apply (pow_le_pow_left₀ (w_pos t).le h k).trans
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left (term k le_rfl) (by positivity)

lemma graph_nonneg (k : ℕ) (t : ℝ) : 0 ≤ graph k t :=
  Finset.sum_nonneg fun _ _ => pow_nonneg (sq_nonneg t) _

lemma all_iff (hs : SpectralSum L) (ha : ∀ i, 0 ≤ a i) :
    AllOrders L a ↔ Rapid L a := by
  constructor
  · intro h k
    refine ⟨2^k * ∑' i, graph k (L i) * a i, fun i => ?_⟩
    apply (mul_le_mul_of_nonneg_right (w_le_graph k (L i)) (ha i)).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left
      ((h k).le_tsum i fun j _ => mul_nonneg (graph_nonneg _ _) (ha j)) (by positivity)
  · intro h k
    obtain ⟨r, hr⟩ := hs
    obtain ⟨B, hB⟩ := h (k + r)
    apply Summable.of_nonneg_of_le (fun i => mul_nonneg (graph_nonneg _ _) (ha i)) _
      (hr.mul_left (((k : ℝ) + 1) * B))
    intro i
    apply (mul_le_mul_of_nonneg_right (graph_le k (L i)) (ha i)).trans
    have hpos : 0 < w (L i) := w_pos _
    rw [mul_one_div, le_div_iff₀ (pow_pos hpos r)]
    have hi := hB i
    rw [pow_add] at hi
    calc
      _ = ((k : ℝ) + 1) * (w (L i) ^ k * w (L i) ^ r * a i) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hi (by positivity)

lemma evaluation_bound [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {d : ℕ} {v : ι → Fin d → X → ℝ} {r : ℕ} {C : ℝ} (hC : 0 ≤ C) (he : Evaluation μ v L r C) :
    ∀ s : Finset ι, (∑ i ∈ s, 1 / w (L i) ^ r) ≤ (d : ℝ) * (μ.real univ * C) := by
  intro s
  let W := fun i => w (L i) ^ r
  have hw (i) : 0 < W i := pow_pos (w_pos _) r
  have hb (j : Fin d) (x : X) : (∑ i ∈ s, v i j x ^ 2 / W i) ≤ C := by
    have h := he.2.2 s (fun i => v i j x / W i) j x
    have h1 (i) : v i j x / W i * v i j x = v i j x ^ 2 / W i := by ring
    have h2 (i) : w (L i) ^ r * (v i j x / W i) ^ 2 = v i j x ^ 2 / W i := by
      change W i * _ = _
      have := hw i
      field_simp
    simp only [h1, h2] at h
    apply le_of_not_gt
    intro hlt
    nlinarith [mul_pos (sub_pos.mpr hlt) (hC.trans_lt hlt)]
  have hpart (j : Fin d) : (∑ i ∈ s, (∫ x, v i j x ^ 2 ∂μ) / W i) ≤ μ.real univ * C := by
    have hI (i) (_ : i ∈ s) : Integrable (fun x => v i j x ^ 2 / W i) μ :=
      (he.1 i j).div_const _
    have h := integral_mono (integrable_finsetSum s hI) (integrable_const C) (hb j)
    rw [integral_finsetSum s hI, integral_const, smul_eq_mul] at h
    simpa only [integral_div] using h
  calc
    _ = ∑ i ∈ s, ∑ j, (∫ x, v i j x ^ 2 ∂μ) / W i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_div, he.2.1]
    _ = ∑ j, ∑ i ∈ s, (∫ x, v i j x ^ 2 ∂μ) / W i := Finset.sum_comm
    _ ≤ ∑ _j : Fin d, μ.real univ * C := Finset.sum_le_sum fun j _ => hpart j
    _ = _ := by simp

lemma evaluation_result [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    {d : ℕ} {v : ι → Fin d → X → ℝ} {r : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (he : Evaluation μ v L r C) :
    Summable (fun i => 1 / w (L i) ^ r) ∧
    (∑' i, 1 / w (L i) ^ r) ≤ (d : ℝ) * (μ.real univ * C) ∧
    ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → (AllOrders L a ↔ Rapid L a) := by
  have hb := evaluation_bound μ hC he
  have hs : Summable (fun i => 1 / w (L i) ^ r) :=
    summable_of_sum_le (fun i => one_div_nonneg.mpr (pow_pos (w_pos _) _).le) hb
  exact ⟨hs, hs.tsum_le_of_sum_le hb, fun _ ha => all_iff ⟨r, hs⟩ ha⟩
end

section
variable {ι : Type*} {L : ι → ℝ}

/-- Failure of spectral summability persists after discarding every
bounded spectral window. -/
lemma large_sum (hd : ∀ R : ℝ, {i | w (L i) < R}.Finite)
    (hn : ¬ SpectralSum L) (n : ℕ) (M : ℝ) :
    ∃ s : Finset ι, (∀ i ∈ s, M ≤ w (L i)) ∧ M < ∑ i ∈ s, 1 / w (L i) ^ n := by
  classical
  by_contra h
  apply hn
  refine ⟨n, ?_⟩
  let f := fun i => 1 / w (L i) ^ n
  have hs : Summable (fun i => if M ≤ w (L i) then f i else 0) := by
    apply summable_of_sum_le (c := M)
    · intro i
      change 0 ≤ if M ≤ w (L i) then f i else 0
      split
      · exact one_div_nonneg.mpr (pow_pos (w_pos _) _).le
      · exact le_rfl
    intro s
    rw [← Finset.sum_filter]
    exact le_of_not_gt fun h' => h ⟨_, fun i hi => (Finset.mem_filter.mp hi).2, h'⟩
  have hl : Summable (fun i => if M ≤ w (L i) then 0 else f i) := by
    apply summable_of_ne_finset_zero (s := (hd M).toFinset)
    intro i hi
    have hh : M ≤ w (L i) := le_of_not_gt fun h' => hi ((hd M).mem_toFinset.mpr h')
    exact if_pos hh
  exact (hs.add hl).congr fun i => by
    change (if M ≤ w (L i) then f i else 0) + (if M ≤ w (L i) then 0 else f i) = f i
    split <;> simp

/-- Each finite row has small mass and small weighted coordinates up
to order n, but first moment n+1. The supports need not be disjoint. -/
lemma make_row (hd : ∀ R : ℝ, {i | w (L i) < R}.Finite)
    (hn : ¬ SpectralSum L) (n : ℕ) :
    ∃ (s : Finset ι) (b : ι → ℝ), (∀ i, 0 ≤ b i) ∧ (∀ i ∉ s, b i = 0) ∧
      (∀ t : Finset ι, (∑ i ∈ t, b i) ≤ (1/2 : ℝ)^n) ∧
      (∀ k ≤ n, ∀ i, w (L i)^k * b i ≤ (1/2 : ℝ)^n) ∧
      (∑ i ∈ s, w (L i) * b i) = n + (1 : ℝ) := by
  classical
  let D := (n : ℝ) + 1
  let M := D * 2^n
  have hD : 0 < D := by unfold D; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨s, hlarge, hs⟩ := large_sum hd hn n M
  let Z := ∑ i ∈ s, 1 / w (L i) ^ n
  have hZ : 0 < Z := hM.trans hs
  let b := fun i => if i ∈ s then (D / Z) / w (L i)^(n + 1) else 0
  have hpos (i) : 0 ≤ b i := by
    have := w_pos (L i)
    unfold b
    split <;> positivity
  have hout (i) (hi : i ∉ s) : b i = 0 := if_neg hi
  have he : (∑ i ∈ s, w (L i) * b i) = D := by
    calc
      _ = ∑ i ∈ s, (D / Z) * (1 / w (L i)^n) := by
        apply Finset.sum_congr rfl
        intro i hi
        have := w_pos (L i)
        rw [show b i = (D / Z) / w (L i)^(n+1) from if_pos hi, pow_succ]
        field_simp
      _ = (D / Z) * Z := by rw [← Finset.mul_sum]
      _ = D := div_mul_cancel₀ D hZ.ne'
  refine ⟨s, b, hpos, hout, ?_, ?_, he⟩
  · intro t
    have htm : M * (∑ i ∈ t, b i) ≤ D := by
      rw [Finset.mul_sum, ← he]
      calc
        _ ≤ ∑ i ∈ t, w (L i) * b i := by
          apply Finset.sum_le_sum
          intro i _
          by_cases hh : i ∈ s
          · exact mul_le_mul_of_nonneg_right (hlarge i hh) (hpos i)
          · rw [hout i hh, mul_zero, mul_zero]
        _ = ∑ i ∈ t ∩ s, w (L i) * b i := by
          symm
          apply Finset.sum_subset Finset.inter_subset_left
          intro i hit his
          rw [hout i (fun h => his (Finset.mem_inter.mpr ⟨hit, h⟩)), mul_zero]
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg Finset.inter_subset_right
          (fun i _ _ => mul_nonneg (w_pos _).le (hpos i))
    apply le_of_mul_le_mul_left _ hM
    apply htm.trans_eq
    unfold M
    rw [one_div_pow, mul_one_div, mul_div_cancel_right₀ _ (by positivity)]
  · intro k hk i
    by_cases hi : i ∈ s
    · have hw := w_pos (L i)
      calc
        _ ≤ w (L i)^(n+1) * b i :=
          mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (w_one _) (hk.trans (Nat.le_succ n)))
            (hpos i)
        _ = D / Z := by
          rw [show b i = (D / Z) / w (L i)^(n+1) from if_pos hi,
            mul_div_cancel₀ _ (pow_pos hw _).ne']
        _ ≤ _ := by
          rw [one_div_pow, div_le_div_iff₀ hZ (by positivity), one_mul]
          exact hs.le
    · rw [hout i hi, mul_zero]
      positivity
end

section
variable {ι : Type*} {L : ι → ℝ}

/-- The entries a i represent squared norms. Summing the rows preserves
the zeroth order sum and every pointwise decay estimate, but the first
order sum would have to be larger than every natural number. -/
lemma counterexample (hd : ∀ R : ℝ, {i | w (L i) < R}.Finite) (hn : ¬ SpectralSum L) :
    ∃ a : ι → ℝ, (∀ i, 0 ≤ a i) ∧ Summable a ∧ Rapid L a ∧
      ¬ Summable (fun i => w (L i) * a i) := by
  classical
  choose s b hp hout hmass hdecay hmoment using make_row hd hn
  let g := fun n : ℕ => (1/2 : ℝ)^n
  have hg : Summable g := summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hcol (i : ι) : Summable (fun n => b n i) := by
    apply Summable.of_nonneg_of_le (fun n => hp n i) _ hg
    intro n
    simpa only [pow_zero, one_mul] using hdecay n 0 (Nat.zero_le n) i
  let a := fun i => ∑' n, b n i
  have ha (i) : 0 ≤ a i := tsum_nonneg fun n => hp n i
  refine ⟨a, ha, ?_, ?_, ?_⟩
  · apply summable_of_sum_le (c := ∑' n, g n) ha
    intro t
    have hs (i) (_ : i ∈ t) : Summable (fun n => b n i) := hcol i
    have he : (∑' n, ∑ i ∈ t, b n i) = ∑ i ∈ t, a i :=
      Summable.tsum_finsetSum (f := fun i n => b n i) hs
    rw [← he]
    exact (summable_sum (f := fun i n => b n i) hs).tsum_le_tsum (fun n => hmass n t) hg
  · intro k
    let B := fun n => if k ≤ n then g n else ∑ j ∈ s n, w (L j)^k * b n j
    have hB : Summable B := by
      apply (summable_nat_add_iff k).mp
      exact ((summable_nat_add_iff k).mpr hg).congr fun n => (if_pos (Nat.le_add_left k n)).symm
    refine ⟨∑' n, B n, fun i => ?_⟩
    unfold a
    rw [← (hcol i).tsum_mul_left]
    apply ((hcol i).mul_left _).tsum_le_tsum _ hB
    intro n
    unfold B
    split
    · exact hdecay n k (by assumption) i
    · have hpos (j) : 0 ≤ w (L j)^k * b n j :=
        mul_nonneg (pow_pos (w_pos _) _).le (hp n j)
      by_cases hi : i ∈ s n
      · exact Finset.single_le_sum (f := fun j => w (L j)^k * b n j) (fun j _ => hpos j) hi
      · rw [hout n i hi, mul_zero]
        exact Finset.sum_nonneg fun j _ => hpos j
  · intro h
    obtain ⟨n, hlt⟩ := exists_nat_gt (∑' i, w (L i) * a i)
    have hh : (n : ℝ) + 1 ≤ ∑' i, w (L i) * a i := by
      rw [← hmoment n]
      apply le_trans _ (h.sum_le_tsum (s n) fun i _ => mul_nonneg (w_pos _).le (ha i))
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left ((hcol i).le_tsum n (fun m _ => hp m i)) (w_pos _).le
    linarith

lemma exact_condition (hd : ∀ R : ℝ, {i | w (L i) < R}.Finite) :
    SpectralSum L ↔
      ∀ a : ι → ℝ, (∀ i, 0 ≤ a i) → Summable a → (AllOrders L a ↔ Rapid L a) := by
  refine ⟨fun hs _ ha _ => all_iff hs ha, ?_⟩
  intro h
  by_contra hn
  obtain ⟨a, ha, hs, hr, hf⟩ := counterexample hd hn
  apply hf
  have he : graph 1 = w := by
    funext t
    simp [graph, w, Finset.sum_range_succ]
  rw [← he]
  exact (h a ha hs).mpr hr 1
end

section
/-- The slowly growing spectrum suggested in the discussion of the question. -/
lemma log_example :
    ∃ a : ℕ → ℝ, (∀ i, 0 ≤ a i) ∧ Summable a ∧
      Rapid (fun i : ℕ => Real.log ((i : ℝ) + 3)) a ∧
      ¬ Summable (fun i : ℕ => w (Real.log ((i : ℝ) + 3)) * a i) := by
  let L := fun i : ℕ => Real.log ((i : ℝ) + 3)
  have hx : Tendsto (fun i : ℕ => (i : ℝ) + 3) atTop atTop :=
    tendsto_atTop_mono (fun i => le_add_of_nonneg_right (by norm_num : (0:ℝ) ≤ 3))
      tendsto_natCast_atTop_atTop
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp hx
  apply counterexample (L := L)
  · intro R
    obtain ⟨N, hN⟩ := eventually_atTop.mp (hl.eventually_ge_atTop R)
    apply (finite_Iio N).subset
    intro i hi
    have hi' : 1 + L i ^ 2 < R := hi
    exact lt_of_not_ge fun h => by nlinarith [hN i h, sq_nonneg (L i - 1)]
  · rintro ⟨r, hr⟩
    have hlim : Tendsto (fun i : ℕ => L i ^ (2*r) / (i : ℝ)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, L, one_mul, add_neg_cancel_right] using
        (Real.tendsto_pow_log_div_mul_add_atTop 1 (-3) (2*r) one_ne_zero).comp hx
    have hle : ∀ᶠ i : ℕ in atTop, w (L i)^r ≤ (i : ℝ) := by
      filter_upwards [hl.eventually_ge_atTop 1, eventually_ge_atTop 1,
        hlim.eventually_lt_const (show (0:ℝ) < 1 / 2^r by positivity)] with i hi hi' ht
      have hi0 : 0 < (i : ℝ) := Nat.cast_pos.mpr hi'
      have hw : w (L i) ≤ 2 * L i ^ 2 := by unfold w; nlinarith
      calc
        _ ≤ (2 * L i ^ 2)^r := pow_le_pow_left₀ (w_pos _).le hw r
        _ ≤ _ := by
          rw [mul_pow, ← pow_mul, mul_comm]
          have h := (div_lt_div_iff₀ hi0 (show 0 < (2:ℝ)^r by positivity)).mp ht
          rw [one_mul] at h
          exact h.le
    apply Real.not_summable_one_div_natCast
    obtain ⟨N, hN⟩ := eventually_atTop.mp hle
    apply (summable_nat_add_iff N).mp
    apply Summable.of_nonneg_of_le (fun n => one_div_nonneg.mpr (Nat.cast_nonneg _)) _
      ((summable_nat_add_iff N).mpr hr)
    intro n
    exact one_div_le_one_div_of_le (pow_pos (w_pos _) _) (hN _ (Nat.le_add_left N n))
end

end OMA.S_mo_470186
end

open OMA.S_mo_470186 in
theorem OMA.solution : type_of% @OMA.S_mo_470186.main := by
  refine ⟨?_, ?_, log_example⟩
  · intro ι X m μ hμ d r C v L hC he
    exact evaluation_result μ hC he
  · intro ι L hd
    exact exact_condition hd
