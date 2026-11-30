import OMAStatements.S_mo_89077

/-! David Feldman (MO 89077), https://mathoverflow.net/q/89077. Arithmetic test via rational squares and compactness. Formalization: @AndrewG179. -/

namespace MO89077

abbrev RatI := QuadraticAlgebra ℚ (-1) 0

def qEval (p : Polynomial ℤ) (a b : ℚ) : RatI :=
  p.eval₂ (Int.castRingHom RatI) ⟨a,b⟩

def qRe (p : Polynomial ℤ) (a b : ℚ) : ℚ := (qEval p a b).re
def qIm (p : Polynomial ℤ) (a b : ℚ) : ℚ := (qEval p a b).im

noncomputable def embed : RatI →+* ℂ where
  toFun z := ⟨z.re, z.im⟩
  map_one' := by apply Complex.ext <;> norm_num [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_zero' := by apply Complex.ext <;> norm_num
  map_add' x y := by apply Complex.ext <;> simp
  map_mul' x y := by apply Complex.ext <;> simp [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, sub_eq_add_neg] <;> ring

theorem squared_eval (p : Polynomial ℤ) (a b : ℚ) :
    ((qRe p a b ^ 2 + qIm p a b ^ 2 : ℚ) : ℝ) =
    Complex.normSq ((p.map (Int.castRingHom ℂ)).eval (⟨(a:ℝ), (b:ℝ)⟩ : ℂ)) := by
  have he : embed (qEval p a b) =
      (p.map (Int.castRingHom ℂ)).eval (⟨(a:ℝ), (b:ℝ)⟩ : ℂ) := by
    rw [qEval, Polynomial.hom_eval₂, Polynomial.eval_map]
    have H : embed.comp (Int.castRingHom RatI) = Int.castRingHom ℂ := Subsingleton.elim _ _
    rw [H]
    rfl
  rw [← he, Complex.normSq_apply]
  change _ = ((qEval p a b).re:ℝ) * _ + ((qEval p a b).im:ℝ) * _
  simp [qRe, qIm, pow_two, embed]

end MO89077


/- Worker-local helper, not checked. MO 89077 (David Feldman): a rational
sublevel test on a smaller disk detects a zero in the open disk. -/
namespace MO89077

variable {X : Type*} [MetricSpace X] [ProperSpace X]

/-- `D` will consist of Gaussian-rational points. This is the mathematical
bridge only; the eventual arithmetic predicate must use rational arithmetic. -/
def diskTest (D : Set X) (f : X → ℝ) (c : X) (r : ℝ) : Prop :=
  ∃ s : ℚ, (0 : ℝ) < s ∧ (s : ℝ) < r ∧
    ∀ ε : ℚ, 0 < ε → ∃ x ∈ D, dist x c < (s : ℝ) ∧ f x < (ε : ℝ)

theorem diskTest_iff (D : Set X) (hD : Dense D) (f : X → ℝ)
    (hf : Continuous f) (hf0 : ∀ x, 0 ≤ f x) (c : X) (r : ℝ) :
    diskTest D f c r ↔ ∃ x, dist x c < r ∧ f x = 0 := by
  constructor
  · rintro ⟨s, hs, hsr, hsmall⟩
    have hc : c ∈ Metric.closedBall c (s : ℝ) :=
      Metric.mem_closedBall_self hs.le
    obtain ⟨x, hx, hmin⟩ := (isCompact_closedBall c (s : ℝ)).exists_isMinOn
      ⟨c, hc⟩ hf.continuousOn
    refine ⟨x, lt_of_le_of_lt (Metric.mem_closedBall.mp hx) hsr, le_antisymm ?_ (hf0 x)⟩
    by_contra! hpos
    obtain ⟨e, he, hex⟩ := exists_rat_btwn hpos
    obtain ⟨y, _, hyd, hyf⟩ := hsmall e (by exact_mod_cast he)
    have hm : f x ≤ f y := hmin (Metric.mem_closedBall.mpr hyd.le)
    linarith
  · rintro ⟨x, hxr, hfx⟩
    obtain ⟨s, hxs, hsr⟩ := exists_rat_btwn hxr
    refine ⟨s, lt_of_le_of_lt dist_nonneg hxs, hsr, ?_⟩
    intro ε hε
    let U := Metric.ball c (s : ℝ) ∩ f ⁻¹' Set.Iio (ε : ℝ)
    have hU : IsOpen U := Metric.isOpen_ball.inter (isOpen_Iio.preimage hf)
    have hxU : x ∈ U := ⟨Metric.mem_ball.mpr hxs, by change f x < (ε : ℝ); rw [hfx]; exact_mod_cast hε⟩
    obtain ⟨y, hyD, hyU⟩ := hD.exists_mem_open hU ⟨x, hxU⟩
    exact ⟨y, hyD, Metric.mem_ball.mp hyU.1, hyU.2⟩

end MO89077

namespace OMA.S_mo_89077

private abbrev gridPt (a b : ℚ) : ℝ × ℝ := ((a : ℝ),(b : ℝ))
private def grid : Set (ℝ × ℝ) := {x | ∃ a b : ℚ, gridPt a b = x}

private theorem grid_dense : Dense grid := by
  intro x
  apply Metric.mem_closure_iff.mpr
  intro r hr
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn (show x.1 < x.1+r by linarith)
  obtain ⟨b, hb, hb'⟩ := exists_rat_btwn (show x.2 < x.2+r by linarith)
  refine ⟨gridPt a b, ⟨a,b,rfl⟩, ?_⟩
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  change |x.1 - (a:ℝ)| < r ∧ |x.2 - (b:ℝ)| < r
  constructor <;> rw [abs_lt] <;> constructor <;> linarith

private theorem test_iff (p : Polynomial ℤ) (a b r : ℚ) :
    test p a b r ↔ ∃ x, dist x (gridPt a b) < (r : ℝ) ∧ root p x := by
  let f : ℝ × ℝ → ℝ := fun x => Complex.normSq ((p.map (Int.castRingHom ℂ)).eval (⟨x.1,x.2⟩ : ℂ))
  have hf : Continuous f := Complex.continuous_normSq.comp ((p.map (Int.castRingHom ℂ)).continuous.comp Complex.equivRealProdCLM.symm.continuous)
  have hgrid (u v : ℚ) : (((qEval p u v).re ^ 2 + (qEval p u v).im ^ 2 : ℚ) : ℝ) = f (gridPt u v) := MO89077.squared_eval p u v
  have hd (u v : ℚ) : ((max |u-a| |v-b| : ℚ) : ℝ) = dist (gridPt u v) (gridPt a b) := by simp [Prod.dist_eq, Real.dist_eq, gridPt]
  have H := MO89077.diskTest_iff grid grid_dense f hf (fun x => Complex.normSq_nonneg _) (gridPt a b) (r:ℝ)
  have ht : test p a b r ↔ MO89077.diskTest grid f (gridPt a b) (r : ℝ) := by
    constructor
    · rintro ⟨s, hs, hsr, h⟩
      refine ⟨s, by exact_mod_cast hs, by exact_mod_cast hsr, ?_⟩
      intro e he
      obtain ⟨u,v,hd',hv⟩ := h e he
      refine ⟨gridPt u v, ⟨u,v,rfl⟩, ?_, ?_⟩
      · rw [← hd]; exact_mod_cast hd'
      · rw [← hgrid]; exact_mod_cast hv
    · rintro ⟨s, hs, hsr, h⟩
      refine ⟨s, by exact_mod_cast hs, by exact_mod_cast hsr, ?_⟩
      intro e he
      obtain ⟨_, ⟨u,v,rfl⟩,hd',hv⟩ := h e he
      rw [← hd] at hd'
      rw [← hgrid] at hv
      exact ⟨u,v,by exact_mod_cast hd',by exact_mod_cast hv⟩
  simpa [root, f, Complex.normSq_eq_zero] using ht.trans H

theorem proof (S : Set (Polynomial ℤ)) (q : Polynomial ℤ) :
    {x | root q x} ⊆ closure {x | ∃ p ∈ S, root p x} ↔
    ∀ a b r : ℚ, test q a b r → ∃ p ∈ S, test p a b r := by
  constructor
  · intro h a b r hq
    obtain ⟨x, hxr, hx⟩ := (test_iff ..).mp hq
    obtain ⟨y, ⟨p,hp,hyp⟩, hy⟩ := Metric.mem_closure_iff.mp (h hx) ((r:ℝ)-dist x (gridPt a b)) (by linarith)
    refine ⟨p,hp,(test_iff ..).mpr ⟨y,?_,hyp⟩⟩
    linarith [dist_triangle y x (gridPt a b), dist_comm y x]
  · intro h x hx
    apply Metric.mem_closure_iff.mpr
    intro ε hε
    obtain ⟨r, hr,hr'⟩ := exists_rat_btwn (show (0:ℝ) < ε/2 by linarith)
    obtain ⟨_, ⟨a,b,rfl⟩,hc⟩ := Metric.mem_closure_iff.mp (grid_dense x) (r:ℝ) hr
    obtain ⟨p,hp,ht⟩ := h a b r ((test_iff ..).mpr ⟨x,hc,hx⟩)
    obtain ⟨y, hy, hry⟩ := (test_iff ..).mp ht
    exact ⟨y,⟨p,hp,hry⟩,by linarith [dist_triangle x (gridPt a b) y, dist_comm y (gridPt a b)]⟩

end OMA.S_mo_89077

theorem OMA.solution : type_of% @OMA.S_mo_89077.main := OMA.S_mo_89077.proof
