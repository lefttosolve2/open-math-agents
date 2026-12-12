import OMAStatements.S_mo_350163
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open OMA.S_mo_350163 Filter Topology
namespace Jump
noncomputable section

def horner : List ℕ → ℝ → ℝ
  | [], _ => 0
  | a::l,t => a + t * horner l t

def terms : List ℕ := [75557480919946013704191, 226672442759838041112576, 434455515289689578799104, 680017328279514123337728, 949190854056821797158912, 1232531407506619348549632, 1524136060432035995189248, 1820463055914949267685376, 2119446369086454392225792, 2419905414307177212346368, 2721176112154969765036032, 3022889529617527626399744, 3324842753538083363295232, 3626925104012945648553984, 3929076629427615013293056, 4231265048143514820421632, 4533473066425693300069632, 4835691460948842841639680, 5137915331821393777001920, 5440142084983103340675840, 5742370351346621184213392, 6044599410339657650536656, 6346828883661760669679724, 6649058573155550585946168, 6951288375238760761131037, 5289015301211349739110402, 3551185126818008107319271, 2228923571086391165059020, 1341119909107981564772273, 783881986217348134076310, 448595328976189037477755, 252618502612560232578912, 140463690714093135855429, 77303435561405174382378, 42182233538205921115919, 22851445458050592243444, 12301308038567010713305, 6584217793994195427006, 3505012059164209548963, 1855429040349361518216, 975997610113943982701, 509312089454172480594, 262834581225189388087, 133378608033083196828, 65892166770156804417, 31119873677190985542, 13569345771890790491, 5062046011766075880, 1292533099900435753]

def Q (t : ℝ) := 1 + horner terms t
def D (t : ℝ) := (t-1)*((t-2)^2 * Q t)
def S (t : ℝ) := ∑ i ∈ Finset.range 26, t^i

lemma lower (t : ℝ) (ht : 0 ≤ t) : 1 ≤ Q t := by
  have h (l : List ℕ) : 0 ≤ horner l t := by
    induction l with
    | nil => exact le_rfl
    | cons a l ih => rw [horner]; positivity
  exact le_add_of_nonneg_right (h terms)

lemma smooth : ContDiff ℝ 1 Q := by
  have h (l : List ℕ) : ContDiff ℝ 1 (horner l) := by
    induction l with
    | nil => exact contDiff_const
    | cons a l ih =>
      change ContDiff ℝ 1 (fun t => (a : ℝ) + t * horner l t)
      fun_prop
  exact contDiff_const.add (h terms)

set_option maxHeartbeats 6000000 in
lemma factor (t : ℝ) : value 0 t = (t-1) * D t := by
  simp only [value,D,Q,terms,horner,Nat.cast_ofNat]
  ring

lemma tilted (h t : ℝ) : value h t = (t-1) * (D t + h * S t) := by
  have e : S t * (t-1) = t^26-1 := geom_sum_mul _ _
  have v : value h t = value 0 t + h * (t^26-1) := by unfold value; ring
  rw [v, factor, ← e]
  ring

lemma rise : ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 ∧ StrictMonoOn D (Set.Icc (1-ρ) 1) := by
  have hQ := smooth
  have g : ContDiff ℝ 1 (fun t => (t-2)^2 * Q t) := by fun_prop
  have d : ContDiff ℝ 1 D := by unfold D; fun_prop
  have hd : 0 < deriv D 1 := by
    have hdg := (g.differentiable one_ne_zero 1).hasDerivAt
    have e := ((hasDerivAt_id' (1:ℝ)).sub_const 1).fun_mul hdg
    change 0 < deriv (fun t => (t-1)*((t-2)^2 * Q t)) 1
    rw [e.deriv]
    norm_num
    linarith [lower 1 zero_le_one]
  have near : ∀ᶠ t in 𝓝 (1:ℝ), 0 < deriv D t :=
    d.continuous_deriv_one.continuousAt.eventually (lt_mem_nhds hd)
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff.mp near
  refine ⟨min (δ/2) 1,by positivity,min_le_right _ _,?_⟩
  apply strictMonoOn_of_deriv_pos (convex_Icc _ _) d.continuous.continuousOn
  intro t ht
  have u := interior_subset ht
  apply h
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith [u.1,u.2,min_le_left (δ/2) 1]


lemma Smono {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : S x ≤ S y :=
  Finset.sum_le_sum fun i _ => pow_le_pow_left₀ hx h i

lemma Sone : S 1 = 26 := by simp [S]

lemma outside {ρ h t : ℝ} (hρ : 0 < ρ) (hh : 0 < h) (he : h < ρ / 26)
    (ht : 0 ≤ t) (ht' : t ≤ 1-ρ) : D t + h * S t < 0 := by
  have h1 : t < 1 := by linarith
  have hm := (Smono ht h1.le).trans_eq Sone
  have q : 1 ≤ (t-2)^2 * Q t :=
    one_le_mul_of_one_le_of_one_le (by nlinarith) (lower _ ht)
  have p := mul_le_mul_of_nonpos_left q (sub_nonpos.mpr h1.le)
  unfold D
  linarith [mul_le_mul_of_nonneg_left hm hh.le]

lemma above {h t : ℝ} (hh : 0 < h) (ht : 1 ≤ t) : 0 < D t + h * S t := by
  have l := lower t (zero_le_one.trans ht)
  have s := Smono zero_le_one ht
  rw [Sone] at s
  exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht)
    (mul_nonneg (sq_nonneg _) (zero_le_one.trans l))) (mul_pos hh (by linarith))
end
end Jump
open Jump

theorem OMA.solution : type_of% @OMA.S_mo_350163.main := by
  constructor
  · intro t ht
    have hq : Q t ≠ 0 := (zero_lt_one.trans_le (lower _ ht)).ne'
    rw [factor]
    simp [D,hq,sub_eq_zero]
  obtain ⟨ρ,hρ,h1,mono⟩ := rise
  refine ⟨ρ/26,by positivity,?_⟩
  intro h hh he
  let g := fun t => D t + h * S t
  have cg : Continuous g := by
    have q := smooth.continuous
    unfold g D S
    fun_prop
  have left : g (1-ρ) < 0 := outside hρ hh he (by linarith) le_rfl
  have right : 0 < g 1 := above hh le_rfl
  obtain ⟨u,hu,hu0⟩ := intermediate_value_Ioo (show 1-ρ ≤ 1 by linarith)
    cg.continuousOn (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨left,right⟩)
  have up : 0 < u := by linarith [hu.1]
  have unique : StrictMonoOn g (Set.Icc (1-ρ) 1) := by
    intro x hx y hy lt
    exact add_lt_add_of_lt_of_le (mono hx hy lt)
      (mul_le_mul_of_nonneg_left (Smono (by linarith [hx.1]) lt.le) hh.le)
  refine ⟨u,up,hu.2,fun t ht => ?_⟩
  rw [tilted,mul_eq_zero,sub_eq_zero]
  change t = 1 ∨ g t = 0 ↔ _
  constructor
  · rintro (r|r)
    · exact Or.inr r
    have lo : 1-ρ < t := lt_of_not_ge fun l => (outside hρ hh he ht l).ne r
    have hi : t < 1 := lt_of_not_ge fun l => (above hh l).ne' r
    exact Or.inl (unique.injOn ⟨lo.le,hi.le⟩ ⟨hu.1.le,hu.2.le⟩ (r.trans hu0.symm))
  · rintro (rfl|rfl)
    · exact Or.inr hu0
    · exact Or.inl rfl


