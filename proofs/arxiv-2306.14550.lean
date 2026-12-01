import OMAStatements.S_arxiv_2306_14550
import Mathlib

open OMA.S_arxiv_2306_14550 MeasureTheory Set Filter Topology
open scoped ContDiff

private noncomputable def prof (c t : ℝ) := if t < -10 then 1 else if t < -1 then 8 else if t < 1 then c else if t < 10 then 8 else 1

private lemma profPieces (c : ℝ) : Pieces (prof c) := by
  have step (a : ℝ) (f g : ℝ → ℝ) (hf : Pieces f) (hg : Pieces g) : Pieces (fun t => if t < a then f t else g t) := by
    convert Pieces.cut a (g a) hf hg using 1
    funext t
    split_ifs <;> simp_all
  apply step <;> try exact Pieces.continuous continuous_const
  apply step <;> try exact Pieces.continuous continuous_const
  apply step <;> try exact Pieces.continuous continuous_const
  apply step <;> exact Pieces.continuous continuous_const

private lemma calcWindow (h : ℝ → ℂ) (hone : ∀ y, |y| ≤ 5 → h y = 1) (hzero : ∀ y, 6 ≤ |y| → h y = 0) (t x : ℝ) (hx : |x| < 1/10) (z v : ℂ) :
    (v+v) * star (z * (Real.sqrt (prof 1 t) : ℂ) * h (prof 1 t * (x-t))) = v * star (z * (Real.sqrt (prof 4 t) : ℂ) * h (prof 4 t * (x-t))) := by
  rw [abs_lt] at hx
  unfold prof
  split_ifs
  · rw [hzero _ (by rw [abs_of_nonneg (by linarith : 0 ≤ 1*(x-t))]; linarith)]; simp
  · rw [hzero _ (by rw [abs_of_nonneg (by linarith : 0 ≤ 8*(x-t))]; linarith)]; simp
  · rw [hone _ (by rw [abs_le]; constructor <;> linarith), hone _ (by rw [abs_le]; constructor <;> linarith)]
    norm_num [star_mul]; ring
  · rw [hzero _ (by rw [abs_of_nonpos (by linarith : 8*(x-t) ≤ 0)]; linarith)]; simp
  · rw [hzero _ (by rw [abs_of_nonpos (by linarith : 1*(x-t) ≤ 0)]; linarith)]; simp

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_14550.main := by
  classical
  intro γ _ _ _
  let b : ContDiffBump (0 : ℝ) := ⟨1/20, 1/10, by norm_num, by norm_num⟩
  let w : ContDiffBump (0 : ℝ) := ⟨5, 6, by norm_num, by norm_num⟩
  let g : ℝ → ℂ := fun x => (b x : ℂ)
  have hg : ContDiff ℝ ∞ g := Complex.ofRealCLM.contDiff.comp b.contDiff
  have hc : HasCompactSupport g := b.hasCompactSupport.comp_left (by simp : Complex.ofReal 0 = 0)
  have hm : MemLp g 2 volume := hg.continuous.memLp_of_hasCompactSupport hc
  let B := hm.toLp g
  let A : Signal := B + B
  have hB : (B : ℝ → ℂ) =ᵐ[volume] g := hm.coeFn_toLp
  have hAB : A ≠ B := by
    intro he
    have hz : B = 0 := by simpa [A] using he
    rw [hz] at hB
    have hg0 := (Continuous.ae_eq_iff_eq volume hg.continuous (continuous_const : Continuous (fun _ : ℝ => (0 : ℂ)))).mp (hB.symm.trans (Lp.coeFn_zero ℂ 2 volume))
    have hval := congrFun hg0 0
    have hb0 := b.one_of_mem_closedBall (Metric.mem_closedBall_self b.rIn_pos.le)
    simp [g,hb0] at hval
  let σ : Signal → ℝ → ℝ := fun f => prof (if f = B then 4 else 1)
  let h : ℝ → ℂ := fun x => (w x : ℂ)
  have hone (y : ℝ) (hy : |y| ≤ 5) : h y = 1 := by
    have := w.one_of_mem_closedBall (x := y) (by simpa [Metric.mem_closedBall,Real.dist_eq,w] using hy)
    simp [h,this]
  have hzero (y : ℝ) (hy : 6 ≤ |y|) : h y = 0 := by
    have := w.zero_of_le_dist (x := y) (by simpa [Real.dist_eq,w] using hy)
    simp [h,this]
  refine ⟨h, σ, Complex.continuous_ofReal.comp w.continuous, w.hasCompactSupport.comp_left (by simp : Complex.ofReal 0 = 0), hone 0 (by norm_num), ?_, ?_, ?_⟩
  · refine ⟨?_, fun f _ _ => ⟨_, profPieces _, fun _ _ => rfl⟩, ?_, ?_⟩
    · intro f t; dsimp [σ,prof]; split_ifs <;> norm_num
    · intro f
      constructor
      · apply tendsto_const_nhds.congr'; filter_upwards [eventually_lt_atBot (-10 : ℝ)] with t ht; simp [σ,prof,ht]
      · apply tendsto_const_nhds.congr'; filter_upwards [eventually_ge_atTop (10 : ℝ)] with t ht; simp [σ,prof,show ¬t < -10 by linarith, show ¬t < -1 by linarith, show ¬t < 1 by linarith, not_lt.mpr ht]
    · intro f
      by_cases hf : f = B
      · subst f
        exact ⟨fun _ => B, fun _ => ⟨g,hB,hc,hg⟩, tendsto_const_nhds, fun ε hε => Eventually.of_forall (fun _ t => by simpa using hε)⟩
      · obtain ⟨u,hu,huf⟩ := mem_closure_iff_seq_limit.mp ((Lp.dense_hasCompactSupport_contDiff (μ := volume) (E := ℝ) (F := ℂ) (p := 2) (by norm_num)) f)
        refine ⟨u,hu,huf,fun ε hε => ?_⟩
        filter_upwards [huf (isOpen_ne.eventually_mem hf)] with n hn
        change u n ≠ B at hn
        simp [σ,hn,hf,hε]
  · intro f t; dsimp [σ,prof]; split_ifs <;> norm_num
  · intro hinj
    apply hAB; apply hinj; funext t freq
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_add B B, hB] with x hax hbx
    change A x = B x + B x at hax
    simp only [hax,hbx,σ,if_neg hAB]
    by_cases hx : |x| < 1/10
    · apply calcWindow h hone hzero t x hx
    · have hb := b.zero_of_le_dist (x := x) (by simpa [Real.dist_eq,b] using le_of_not_gt hx)
      simp [g,hb]
