import OMAStatements.S_arxiv_2510_02955
import Mathlib

namespace OMA.W197a
open OMA.S_arxiv_2510_02955 Set

def uu : E → E := fun p => (-4 * p.2.1, 2 * p.1, 0)
def PP : E → ℝ := fun p => 4 * (p.1 ^ 2 + p.2.1 ^ 2)
def UU : Set E := {p | 0 < p.2.2}
noncomputable def Hf : E → ℝ := fun p => 6 * (p.1 ^ 2 + 2 * p.2.1 ^ 2)

lemma dir_uu (x v : E) : direction uu x v = (-4 * v.2.1, 2 * v.1, 0) := by
  unfold direction
  have h : (fun t : ℝ => uu (x + t • v)) =
      fun t => uu x + t • ((-4 * v.2.1, 2 * v.1, 0) : E) := by
    funext t
    simp only [uu, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      Prod.mk_add_mk, Prod.smul_mk]
    ext <;> simp <;> ring
  rw [h]
  have := ((hasDerivAt_id (0:ℝ)).smul_const ((-4 * v.2.1, 2 * v.1, 0) : E)).const_add (uu x)
  simpa using this.deriv

lemma dir_quad (f : E → ℝ) (x v : E) (a b c : ℝ)
    (h : ∀ t : ℝ, f (x + t • v) = a + b * t + c * t ^ 2) : direction f x v = b := by
  unfold direction
  rw [show (fun t : ℝ => f (x + t • v)) = fun t => a + b * t + c * t ^ 2 from funext h]
  have h1 := (((hasDerivAt_id (0:ℝ)).const_mul b).const_add a).add
    ((hasDerivAt_pow 2 (0:ℝ)).const_mul c)
  rw [show (fun t : ℝ => a + b * t + c * t ^ 2) = (fun x => a + b * id x) + fun y => c * y ^ 2
    from rfl, h1.deriv]
  simp

lemma hH : bernoulliPressure PP uu = Hf := by
  funext p; simp only [bernoulliPressure, PP, uu, Hf]; ring

lemma gradH (x : E) : grad Hf x = (12 * x.1, 24 * x.2.1, 0) := by
  unfold grad
  rw [dir_quad Hf x ex (Hf x) (12 * x.1) 6, dir_quad Hf x ey (Hf x) (24 * x.2.1) 12,
    dir_quad Hf x ez (Hf x) 0 0]
  all_goals intro t; simp [Hf, ex, ey, ez]; try ring

lemma gradP (x : E) : grad PP x = (8 * x.1, 8 * x.2.1, 0) := by
  unfold grad
  rw [dir_quad PP x ex (PP x) (8 * x.1) 4, dir_quad PP x ey (PP x) (8 * x.2.1) 4,
    dir_quad PP x ez (PP x) 0 0]
  all_goals intro t; simp [PP, ex, ey, ez]; try ring

lemma hopen : IsOpen UU := isOpen_lt continuous_const (continuous_snd.comp continuous_snd)

lemma hconv : Convex ℝ UU := by
  intro x hx y hy a b ha hb hab
  simp only [UU, mem_setOf_eq, Prod.snd_add, Prod.smul_snd, smul_eq_mul] at *
  rcases le_total x.2.2 y.2.2 with hxy | hxy
  · nlinarith [mul_nonneg hb (sub_nonneg.2 hxy)]
  · nlinarith [mul_nonneg ha (sub_nonneg.2 hxy)]

lemma hfr : frontier UU = (fun p : E => p.2.2) ⁻¹' {0} := by
  have : UU = (fun p : E => p.2.2) ⁻¹' Ioi 0 := rfl
  rw [this]
  show frontier ((Prod.snd ∘ Prod.snd) ⁻¹' Ioi (0:ℝ)) = _
  rw [← (isOpenMap_snd.comp isOpenMap_snd).preimage_frontier_eq_frontier_preimage
    (continuous_snd.comp continuous_snd), frontier_Ioi]
  rfl

lemma nosym : ¬ continuousSymmetry UU uu := by
  rintro ⟨⟨c1, c2, c3⟩, ⟨w1, w2, w3⟩, hne, heq, hinv⟩
  have e1 := heq (1, 0, 1) (by simp [UU])
  have e2 := heq (0, 1, 1) (by simp [UU])
  have e3 := heq (0, 0, 1) (by simp [UU])
  rw [dir_uu] at e1 e2 e3
  simp [angularVelocityAt, uu, Prod.ext_iff] at e1 e2 e3
  have hw1 : w1 = 0 := by linarith
  have hw2 : w2 = 0 := by linarith
  have hc2 : c2 = 0 := by linarith
  have hw3 : w3 = 0 := by linarith
  have hc1 : c1 = 0 := by linarith
  subst hw1 hw2 hw3 hc1 hc2
  have hc3 : c3 ≠ 0 := by
    rintro rfl; simp at hne
  have hg : ∀ t : ℝ, HasDerivAt (fun t : ℝ => ((1:ℝ), (0:ℝ), 1 + t * c3) : ℝ → E)
      ((0, 0, c3) + angularVelocityAt (0, 0, 0) ((1:ℝ), (0:ℝ), 1 + t * c3)) t := by
    intro t
    have := (hasDerivAt_const t (1:ℝ)).prodMk ((hasDerivAt_const t (0:ℝ)).prodMk
      (((hasDerivAt_id t).mul_const c3).const_add 1))
    simpa [angularVelocityAt] using this
  have := hinv _ hg (by simp [UU]) (-2 / c3)
  simp [UU] at this
  field_simp at this
  linarith

theorem disproof_main : ¬ (type_of% @OMA.S_arxiv_2510_02955.main) := by
  intro h
  apply nosym
  refine h UU uu PP hopen hconv.isPreconnected ?_ ?_ ?_ ?_ ?_
  · apply ContDiff.contDiffOn
    unfold uu; fun_prop
  · apply ContDiff.contDiffOn
    unfold PP; fun_prop
  · intro x hx
    rw [hfr] at hx
    simp only [mem_preimage, mem_singleton_iff] at hx
    have : uu x = (x + uu x) - x := by abel
    rw [this]
    apply mem_tangentConeAt_of_segment_subset
    rw [hfr, segment_eq_image']
    rintro _ ⟨θ, _, rfl⟩
    simp [uu, hx]
  · intro x hx
    refine ⟨?_, ?_⟩
    · simp [divergence, dir_uu, ex, ey, ez]
    · rw [dir_uu, gradP]
      ext <;> simp [uu] <;> ring
  · rw [hH]
    refine ⟨?_, ⟨(1, 0, 1), by simp [UU], by rw [gradH]; simp⟩, ?_⟩
    · intro x hx
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨(x.1 + (if 0 ≤ x.1 then ε / 2 else -(ε / 2)), x.2.1, x.2.2), ⟨hx, ?_⟩, ?_⟩
      · rw [gradH]
        intro h0
        simp only [Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at h0
        split_ifs at h0 with hs
        · have : 0 < x.1 + ε / 2 := by linarith
          linarith [h0.1]
        · have : x.1 + -(ε / 2) < 0 := by push_neg at hs; linarith
          linarith [h0.1]
      · rw [Prod.dist_eq, Prod.dist_eq]
        simp only [dist_self, Real.dist_eq]
        split_ifs <;> simp [abs_of_pos, hε, max_lt_iff] <;> linarith
    · intro x hx hreg
      have hpos : 0 < Hf x := by
        rw [gradH] at hreg
        by_contra hle
        push_neg at hle
        have a1 : x.1 = 0 := by simp only [Hf] at hle; nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
        have a2 : x.2.1 = 0 := by simp only [Hf] at hle; nlinarith [sq_nonneg x.1, sq_nonneg x.2.1]
        apply hreg; simp [a1, a2]
      have s2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have s2' : Real.sqrt 2 ≠ 0 := by positivity
      refine ⟨UU ∩ Hf ⁻¹' Ioi 0, Ioi 0, false, 6, 0,
        fun p => (p.1, Real.sqrt 2 * p.2.1, Real.log p.2.2),
        fun y => (y.1, y.2.1 / Real.sqrt 2, Real.exp y.2.2), ?_⟩
      intro T
      refine ⟨hopen.inter (isOpen_Ioi.preimage (show Continuous Hf by unfold Hf; fun_prop)), ⟨hx, hpos⟩,
        subset_rfl, isOpen_Ioi, isPreconnected_Ioi, by norm_num, ?_, ?_, ?_, ?_, ?_, ?_,
        ?_, ?_, ?_⟩
      · intro c hc; simp only [mem_Ioi] at hc; simp; positivity
      · intro z _; exact connectedComponentIn_subset _ _
      · rintro p ⟨_, hp⟩
        simp only [T, mem_preimage, mem_Ioi, radiusParameter, Hf] at hp ⊢
        simp only [Bool.false_eq_true, if_false, mul_pow, s2]; linarith
      · rintro y hy
        simp only [T, mem_preimage, mem_Ioi, radiusParameter] at hy
        simp only [Bool.false_eq_true, if_false] at hy
        refine ⟨Real.exp_pos _, ?_⟩
        simp only [mem_preimage, mem_Ioi, Hf, div_pow, s2]
        linarith
      · rintro p ⟨hp, _⟩
        simp only [UU, mem_setOf_eq] at hp
        ext <;> simp [Real.exp_log hp, s2']
      · rintro y _
        ext <;> simp [mul_div_cancel₀ _ s2']
      · apply ContDiffOn.prodMk contDiffOn_fst
        apply ContDiffOn.prodMk
        · exact (contDiff_const.mul (contDiff_fst.comp contDiff_snd)).contDiffOn
        · apply Real.contDiffOn_log.comp (contDiff_snd.comp contDiff_snd).contDiffOn
          rintro p ⟨hp, _⟩
          simp only [UU, mem_setOf_eq] at hp
          simpa using hp.ne'
      · apply ContDiff.contDiffOn
        fun_prop
      · intro z _
        simp only [Hf, radiusParameter, Bool.false_eq_true, if_false, mul_pow, s2]
        ring

end OMA.W197a

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2510_02955.main) := OMA.W197a.disproof_main
