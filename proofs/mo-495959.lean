import OMAStatements.S_mo_495959
import Mathlib
open OMA.S_mo_495959 Real
private lemma k (t r : ℝ) (u : 0 < t) (o : 0 < r) :
    law t (polarized r) ↔ r * (1+t*r^2) = t+r^2 := by
  let A := (1+t)*(1+t*r^2)
  let B := (1+t)*(t+r^2)
  have pA : 0 < A := by dsimp [A]; positivity
  have pB : 0 < B := by dsimp [B]; positivity
  have h (s : Spin) : (∑ u : Spin, t ^ d s u * polarized r u) = if s.1 then B else A := by
    rcases s with ⟨a,b⟩; cases a <;> cases b <;>
      simp [Fintype.sum_prod_type, d, polarized, A, B] <;> ring
  constructor
  · rintro ⟨_, c, hc, he⟩
    have ha := he (false,false); have hb := he (true,false)
    rw [h] at ha hb
    change 1 = c * A^2 at ha
    change r^2 = c * B^2 at hb
    have e := (mul_eq_zero.mp (show c*((r*A)^2-B^2)=0 by linear_combination -r^2*ha + hb)).resolve_left hc.ne'
    have w : (r*A-B)*(r*A+B) = 0 := by linarith only [e]
    have z := (mul_eq_zero.mp w).resolve_right (by positivity)
    have x : (1+t)*(r*(1+t*r^2)-(t+r^2))=0 := by
      dsimp [A,B] at z
      linarith only [z]
    have v := x |> mul_eq_zero.mp |>.resolve_left (by positivity : 1+t ≠ 0)
    linarith
  · intro e
    have e' : B = r*A := by dsimp [A,B]; rw [← e]; ring
    refine ⟨fun s => ?_, 1 / A^2, by positivity, fun s => ?_⟩
    · unfold polarized; split <;> positivity
    · rw [h]; rcases s with ⟨a,b⟩; cases a
      · change 1 = 1/A^2*A^2
        field_simp
      · change r^2 = 1/A^2*B^2
        rw [e']; field_simp

theorem OMA.solution : type_of% @OMA.S_mo_495959.main := by
  intro t y _
  constructor
  · have h := (k t 1 y one_pos).2 (by ring)
    convert h using 1
    funext s; simp [polarized]
  · constructor
    · rintro ⟨r, u, h⟩
      have e := (k t r y (by linarith)).1 h
      have f : (r-1)*(t*r^2+(t-1)*r+t)=0 := by linarith only [e]
      have g := (mul_eq_zero.mp f).resolve_left (by linarith)
      by_contra! hn
      nlinarith [mul_nonneg (show 0 ≤ 3*t-1 by linarith) (show 0 ≤ r by linarith),
        mul_pos y (sq_pos_of_pos (show 0 < r-1 by linarith))]
    · intro h
      let D := (1-t)^2-4*t^2
      have d : 0 < D := by
        dsimp [D]
        nlinarith [mul_pos (show 0 < 1-3*t by linarith) (show 0 < 1+t by linarith)]
      let r := (1-t+sqrt D)/(2*t)
      have u : 1 < r := by
        dsimp [r]
        apply (lt_div_iff₀ (by positivity)).2
        linarith [sqrt_nonneg D]
      refine ⟨r, u, (k t r y (by linarith)).2 ?_⟩
      have q : t*r^2+(t-1)*r+t=0 := by
        dsimp [r]
        field_simp
        nlinarith [sq_sqrt d.le, show D = (1-t)^2-4*t^2 from rfl]
      linear_combination (r-1)*q
