import OMAStatements.S_arxiv_2605_26968
import Mathlib
open MeasureTheory OMA.S_arxiv_2605_26968
noncomputable section
local instance : MeasurableSpace Real.Angle := borel _
local instance : BorelSpace Real.Angle := ⟨rfl⟩
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
local instance : CompactSpace Real.Angle := AddCircle.compactSpace _
private theorem cle (x : Real.Angle) : x.cos ≤ 1 := by rw [← Real.Angle.cos_toReal]; exact Real.cos_le_one _
private theorem cge (x : Real.Angle) : -1 ≤ x.cos := by rw [← Real.Angle.cos_toReal]; exact Real.neg_one_le_cos _
private theorem bounds (μ : Measure Real.Angle) [IsProbabilityMeasure μ] (θ : Real.Angle) (a : ℝ) (ha : 1 < a) :
 (a-1)/(a+1) ≤ ∫ x, poisson a (θ+x) ∂μ ∧ (∫ x, poisson a (θ+x) ∂μ) ≤ (a+1)/(a-1) := by
 have den (x : Real.Angle) : 0 < a^2+1-2*a*(θ+x).cos := by
   nlinarith [sq_pos_of_pos (sub_pos.mpr ha), mul_nonneg (show 0 ≤ a by linarith) (sub_nonneg.mpr (cle (θ+x)))]
 have hc : Continuous (fun x => poisson a (θ+x)) := by
   have c : Continuous (fun x => (θ+x).cos) := Real.Angle.continuous_cos.comp (continuous_const.add continuous_id)
   unfold poisson
   exact continuous_const.div (continuous_const.sub (continuous_const.mul c)) (fun x => (den x).ne')
 have hi := hc.integrable_of_hasCompactSupport (μ := μ) (HasCompactSupport.of_compactSpace _)
 constructor
 · calc
    _ = ∫ _ : Real.Angle, (a-1)/(a+1) ∂μ := by simp
    _ ≤ _ := integral_mono (integrable_const _) hi (fun x => by
      unfold poisson
      apply (div_le_div_iff₀ (by linarith : 0<a+1) (den x)).2
      nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.mpr ha.le) (show 0 ≤ a by linarith)) (show 0 ≤ 1+(θ+x).cos by linarith [cge (θ+x)])])
 · calc
    _ ≤ ∫ _ : Real.Angle, (a+1)/(a-1) ∂μ := integral_mono hi (integrable_const _) (fun x => by
      unfold poisson
      apply (div_le_div_iff₀ (den x) (sub_pos.mpr ha)).2
      nlinarith [mul_nonneg (mul_nonneg (show 0 ≤ a+1 by linarith) (show 0 ≤ a by linarith)) (sub_nonneg.mpr (cle (θ+x)))])
    _ = _ := by simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2605_26968.main := by
 intro μ inst ε he
 let k := ε*Real.pi
 have hk : 0 < k := mul_pos he Real.pi_pos
 refine ⟨(8/k)*Real.pi, by positivity, ?_⟩
 intro t ht x
 let s := t/Real.pi
 have hs : 8/k ≤ s := (le_div_iff₀ Real.pi_pos).2 ht
 have hsk : 8 ≤ s*k := (div_le_iff₀ hk).1 hs
 have sp : 0 < s := lt_of_lt_of_le (by positivity : 0 < 8/k) hs
 let θ := Function.invFun (physicalAngle μ s) x
 change |height μ s θ / (2*Real.pi) - 1/(2*Real.pi)| < ε
 have low : ∀ d ∈ levels μ s θ, 1-k ≤ d := by
   intro d hd
   obtain ⟨hd, hI⟩ := hd
   let a := Real.exp (s*d/2)
   have ha : 1 < a := Real.one_lt_exp_iff.mpr (by positivity)
   have hb := lt_of_le_of_lt (bounds μ θ a ha).1 hI
   have h := (div_lt_iff₀ (by linarith : 0<a+1)).1 hb
   by_contra! hn
   have h1 : 0 < 1-d := by linarith
   have he' : s*d/2+1 ≤ a := Real.add_one_le_exp _
   have aux := mul_le_mul_of_nonneg_right he' h1.le
   have aux2 := mul_le_mul_of_nonneg_left (show k ≤ 1-d by linarith) (mul_nonneg sp.le hd.le)
   nlinarith [mul_le_mul_of_nonneg_right hsk hd.le]
 let d := 1+k
 have dp : 0 < d := by dsimp [d]; linarith
 have mem : d ∈ levels μ s θ := by
   refine ⟨dp, ?_⟩
   let a := Real.exp (s*d/2)
   have ha : 1 < a := Real.one_lt_exp_iff.mpr (by positivity)
   apply lt_of_le_of_lt (bounds μ θ a ha).2
   apply (div_lt_iff₀ (sub_pos.mpr ha)).2
   have hh : s*d/2+1 ≤ a := Real.add_one_le_exp _
   dsimp [d] at hh ⊢
   nlinarith [mul_le_mul_of_nonneg_right hh hk.le, mul_nonneg (mul_nonneg sp.le hk.le) hk.le]
 have hl := le_csInf (show (levels μ s θ).Nonempty from ⟨d,mem⟩) low
 have hu := csInf_le (show BddBelow (levels μ s θ) from ⟨_,low⟩) mem
 change 1-k ≤ height μ s θ at hl
 change height μ s θ ≤ 1+k at hu
 rw [← sub_div, abs_div, abs_of_pos (by positivity : 0<2*Real.pi), div_lt_iff₀ (by positivity)]
 apply abs_lt.mpr
 dsimp [k] at hl hu hk
 constructor <;> nlinarith