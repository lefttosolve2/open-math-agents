import OMAStatements.S_mo_489640
open Filter Topology OMA.S_mo_489640
open scoped ContDiff
namespace MO489640
noncomputable section

def δ (n : ℕ) : ℝ := 1 / ((n:ℝ)+1)
def a (n : ℕ) : ℝ := -1 + if n%2=0 then δ n else 0
def h (n : ℕ) (x : ℝ) : ℝ := 1 - ((1+x^2)⁻¹)^n
def f (n : ℕ) (p : Plane) : Plane := (a n * p.1, h n p.1)
lemma dlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
lemma dpos (n) : 0 < δ n := by unfold δ; positivity
lemma dle (n) : δ n ≤ 1 := by unfold δ; rw [div_le_iff₀ (by positivity)]; simp
lemma alim : Tendsto a atTop (𝓝 (-1)) := by
  have ht : Tendsto (fun n => if n%2=0 then δ n else 0) atTop (𝓝 0) :=
    squeeze_zero (fun n => by split <;> positivity [dpos n]) (fun n => by split <;> simp [le_of_lt (dpos n)]) dlim
  change Tendsto (fun n => -1 + (if n%2=0 then δ n else 0)) _ _
  simpa only [add_zero] using ht.const_add (-1)
lemma hzero (n) : h n 0 = 0 := by simp [h]
lemma hs (n) : ContDiff ℝ ∞ (h n) := by
  unfold h; fun_prop (disch := intro x; positivity)
lemma fst_iter (n k) (p : Plane) : ((f n)^[k] p).1 = a n ^ k * p.1 := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply']; change a n * _ = _; rw [ih,pow_succ]; ring
lemma orbit (n) (p : Plane) (ht : Tendsto (fun k : ℕ => a n ^ k * p.1) atTop (𝓝 0)) : p ∈ stable (f n) := by
  change Tendsto _ _ _
  apply (tendsto_add_atTop_iff_nat 1).mp
  have hp := (ht.const_mul (a n)).prodMk_nhds (((hs n).continuous.continuousAt.tendsto).comp ht)
  change Tendsto _ _ (𝓝 ((0:ℝ), (0:ℝ)))
  simpa [Function.iterate_succ_apply', f, fst_iter, Function.comp_def, hzero] using hp
end
end MO489640
open MO489640

theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  classical
  refine ⟨f, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n; exact (by unfold f; exact (contDiff_const.mul contDiff_fst).prodMk ((hs n).comp contDiff_fst))
  · intro p
    have hx := alim.mul_const p.1
    apply Filter.Tendsto.prodMk_nhds (by simpa [f,limitMap] using hx)
    by_cases hp : p.1=0
    · simp [f,limitMap,hp,hzero]
    · have hz : 0 < p.1^2 := sq_pos_of_ne_zero hp
      have hr : (1+p.1^2)⁻¹ < 1 := (inv_lt_one₀ (by positivity)).mpr (by linarith)
      have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity : 0 ≤ (1+p.1^2)⁻¹) hr
      simpa [f,h,limitMap,hp] using ht.const_sub 1
  · intro hc
    have ht : Tendsto (fun n => (δ n, (0:ℝ))) atTop (𝓝 (0:Plane)) := dlim.prodMk_nhds tendsto_const_nhds
    have hbad := (continuous_snd.tendsto (limitMap 0)).comp (hc.tendsto.comp ht)
    have hh : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 0) := by simpa [limitMap, Function.comp_def, ne_of_gt (dpos _)] using hbad
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hh)
  · rintro ⟨x,y⟩; simp [limitMap, Prod.ext_iff]; constructor
    · rintro ⟨h,k⟩
      have hx : x=0 := by linarith
      subst x; simp_all
    · simp_all
  · intro n; rintro ⟨x,y⟩
    have han : a n ≤ 0 := by unfold a; split <;> linarith [dle n]
    constructor
    · intro hh
      have hx : a n*x=x := congrArg Prod.fst hh
      have hx' : (a n-1)*x=0 := by linarith
      have h0 : x=0 := (mul_eq_zero.mp hx').resolve_left (by linarith)
      subst x; simpa [f,hzero] using hh.symm
    · intro hh; rw [hh]; simp [f,hzero]
  · intro n; apply Set.eq_univ_of_forall; intro p
    apply orbit
    have ha : |a (2*n)| < 1 := by rw [a, if_pos (by omega),abs_lt]; constructor <;> linarith [dle (2*n),dpos (2*n)]
    simpa using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one ha).mul_const p.1
  · intro n; ext p
    have ha : a (2*n+1) = -1 := by rw [a,if_neg (by omega)]; ring
    constructor
    · intro ht
      have hfst := ((continuous_fst.tendsto (0:Plane)).comp (ht : Tendsto (fun k : ℕ => (f (2*n+1))^[k] p) atTop (𝓝 0))).abs
      have hx : Tendsto (fun _ : ℕ => |p.1|) atTop (𝓝 0) := by simpa [Function.comp_def, fst_iter, ha, abs_mul, abs_pow] using hfst
      exact abs_eq_zero.mp (tendsto_nhds_unique tendsto_const_nhds hx)
    · intro hp; apply orbit; change p.1=0 at hp; simp [hp]
