import OMAStatements.S_mo_358978
import Mathlib

open OMA.S_mo_358978

private lemma forwardBound {a b x y : ℝ} (ha : 0 < a) (h : 1/a*x-b ≤ y) : x ≤ a*(y+b) := by
  rw [one_div_mul_eq_div] at h
  have hh : x/a ≤ y+b := by linarith
  nlinarith [(div_le_iff₀ ha).mp hh]

private lemma reverseBound {a b x y : ℝ} (ha : 0 < a) (h : x ≤ a*(y+b)) : 1/a*x-b ≤ y := by
  rw [one_div_mul_eq_div]
  have hh : x/a ≤ y+b := (div_le_iff₀ ha).mpr (by nlinarith)
  linarith

theorem OMA.solution : type_of% @OMA.S_mo_358978.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro M _
    refine ⟨id, 1, 0, 0, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · intro x y
      simp
    · intro z
      exact ⟨z, by simp⟩
  · intro X Y _ _ ⟨f,a,b,c,ha,hb,hc,h,s⟩
    have pa : 0 < a := by linarith
    choose g hg using s
    let d := 2*c+b
    have pd : 0 ≤ d := by dsimp [d]; positivity
    refine ⟨g,a,a*d,a*(c+b),ha,by positivity,by positivity,?_,?_⟩
    · intro x y
      have hx := hg x
      have hy := hg y
      have hx' := hx
      have hy' := hy
      rw [dist_comm] at hx' hy'
      have t := dist_triangle4 x (f (g x)) (f (g y)) y
      have u := dist_triangle4 (f (g x)) x y (f (g y))
      constructor
      · apply reverseBound pa
        have hh := (h (g x) (g y)).2
        have hh' : d ≤ a*(a*d) := by nlinarith [mul_nonneg (show 0 ≤ a^2-1 by nlinarith) pd]
        dsimp [d] at hh' ⊢
        nlinarith
      · have hh := forwardBound pa (h (g x) (g y)).1
        have hv : dist (f (g x)) (f (g y)) ≤ dist x y + 2*c := by linarith
        dsimp [d]
        nlinarith [mul_le_mul_of_nonneg_left hv pa.le]
    · intro z
      refine ⟨f z, ?_⟩
      have hh := forwardBound pa (h z (g (f z))).1
      nlinarith [mul_le_mul_of_nonneg_left (hg (f z)) pa.le]
  · intro X Y Z _ _ _ ⟨f,a,b,c,ha,hb,hc,hf,sf⟩ ⟨g,p,q,r,hp,hq,hr,hg,sg⟩
    have pa : 0 < a := by linarith
    have pp : 0 < p := by linarith
    refine ⟨fun x => g (f x),a*p,p*b+q,r+p*c+q,by nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hp)],by positivity,by positivity,?_,?_⟩
    · intro x y
      constructor
      · apply reverseBound (mul_pos pa pp)
        have hf' := forwardBound pa (hf x y).1
        have hg' := forwardBound pp (hg (f x) (f y)).1
        have hb' : b ≤ p*(p*b) := by nlinarith [mul_nonneg (show 0 ≤ p^2-1 by nlinarith) hb]
        nlinarith [mul_le_mul_of_nonneg_left hg' pa.le, mul_le_mul_of_nonneg_left hb' pa.le]
      · nlinarith [(hg (f x) (f y)).2, mul_le_mul_of_nonneg_left (hf x y).2 pp.le]
    · intro z
      obtain ⟨y,hy⟩ := sg z
      obtain ⟨x,hx⟩ := sf y
      refine ⟨x, ?_⟩
      nlinarith [dist_triangle z (g y) (g (f x)), (hg y (f x)).2, mul_le_mul_of_nonneg_left hx pp.le]
