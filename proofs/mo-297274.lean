import OMAStatements.S_mo_297274
import Mathlib
open Filter Topology Real

private lemma scale {A I : Type*} {p : Filter A} {X : A → I → ℝ} {F : Finset I} {r : A → ℝ} {v : I → ℝ} (pos : ∀ s, 0 < r s) (esc : Tendsto (fun s => ∑ i ∈ F, X s i) p atTop) (h : ∀ i, Tendsto (fun s => X s i / r s) p (𝓝 (v i))) : Tendsto r p atTop := by
  let k := |∑ i ∈ F, v i| + 1
  have hk : 0 < k := by dsimp [k]; positivity
  have hl : (∑ i ∈ F, v i) < k := lt_of_le_of_lt (le_abs_self _) (by dsimp [k]; linarith)
  have hs := (tendsto_finsetSum F (fun i _ => h i)).eventually_lt_const hl
  apply tendsto_atTop.2
  intro M
  filter_upwards [hs, esc.eventually_ge_atTop (M*k)] with s hs he
  rw [← Finset.sum_div] at hs
  have hh := (div_lt_iff₀ (pos s)).mp hs
  exact ((mul_lt_mul_iff_left₀ hk).mp (he.trans_lt (by simpa [mul_comm] using hh))).le

theorem OMA.solution : type_of% @OMA.S_mo_297274.main := by
  intro A I p L T F hn ht esc r pos v hv
  let Y := fun s i => 2 * log (|T s i| + 2)
  have bounds (s : A) (i : I) : L s i ≤ Y s i ∧ Y s i ≤ L s i + 2 * log 4 := by
    let t := L s i / 2
    have h : 0 ≤ t := div_nonneg (hn s i) (by norm_num)
    have h1 : 1 ≤ exp t := Real.one_le_exp h
    have h2 : exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have he := exp_pos (-t)
    have eq : |T s i| + 2 = exp t + exp (-t) + 2 := by rw [ht, cosh_eq]; dsimp [t]; ring
    have low := log_le_log (exp_pos t) (show exp t ≤ |T s i| + 2 by rw [eq]; linarith)
    have high := log_le_log (show 0 < |T s i| + 2 by positivity) (show |T s i| + 2 ≤ 4 * exp t by rw [eq]; linarith)
    rw [log_exp] at low
    rw [log_mul (by norm_num) (exp_ne_zero _), log_exp] at high
    dsimp only [Y,t] at low high ⊢
    constructor <;> linarith
  have diff (hr : Tendsto r p atTop) (i : I) : Tendsto (fun s => (Y s i - L s i) / r s) p (𝓝 0) := by
    apply squeeze_zero' _ _ (show Tendsto (fun s => (2 * log 4) / r s) p (𝓝 0) from tendsto_const_nhds.div_atTop hr)
    · exact Eventually.of_forall fun s => div_nonneg (sub_nonneg.mpr (bounds s i).1) (pos s).le
    · exact Eventually.of_forall fun s => div_le_div_of_nonneg_right (by linarith [(bounds s i).2]) (pos s).le
  change (∀ i, Tendsto (fun s => L s i / r s) p (𝓝 (v i))) ↔ (∀ i, Tendsto (fun s => Y s i / r s) p (𝓝 (v i)))
  constructor
  · intro h i
    have hh := (h i).add (diff (scale pos esc h) i)
    simpa only [add_zero, ← add_div, add_sub_cancel] using hh
  · intro h i
    have ey : Tendsto (fun s => ∑ j ∈ F, Y s j) p atTop := tendsto_atTop_mono (fun s => Finset.sum_le_sum fun j _ => (bounds s j).1) esc
    have hh := (h i).sub (diff (scale pos ey h) i)
    simpa only [sub_zero, ← sub_div, sub_sub_cancel] using hh
