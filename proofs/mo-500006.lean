import OMAStatements.S_mo_500006
import Mathlib
noncomputable section
namespace Ur
abbrev E := EuclideanSpace ℝ (Fin 3)
def r (p : E) := Real.sqrt (p 0 ^ 2 + p 1 ^ 2)
def d (p : E) : E := WithLp.toLp 2 ![if r p = 0 then 1 else -(p 1) / r p, if r p = 0 then 0 else p 0 / r p, (0:ℝ)]
lemma sqn (p : E) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
lemma rs (p : E) : r p ^ 2 = p 0 ^ 2 + p 1 ^ 2 := Real.sq_sqrt (by positivity)
lemma facts (p : E) : d p 0 ^ 2 + d p 1 ^ 2 = 1 ∧ p 0 * d p 0 + p 1 * d p 1 = 0 := by
  have h := rs p
  by_cases e : r p = 0
  · rw [e] at h
    have : p 0 = 0 := by nlinarith [sq_nonneg (p 1)]
    simp [d,e,this]
  · simp [d,e]; constructor <;> field_simp <;> nlinarith
lemma form {p x : E} (h : x ∈ segment ℝ p (p + d p)) : ∃ t : ℝ, 0 ≤ t ∧ x = p + t • d p := by
  rw [segment_eq_image] at h
  obtain ⟨t,ht,rfl⟩ := h
  exact ⟨t,ht.1,by module⟩
lemma height (p : E) (t : ℝ) : (p + t • d p) 2 = p 2 := by simp [PiLp.add_apply, PiLp.smul_apply,d]
lemma lengthSq (p : E) (t : ℝ) : ‖p + t • d p‖ ^ 2 = ‖p‖ ^ 2 + t ^ 2 := by
  rw [sqn,sqn p,height]; simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
  linear_combination t^2 * (facts p).1 + 2*t*(facts p).2
end Ur
open Ur
set_option maxHeartbeats 1000000 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_500006.main) := by
  intro H
  obtain ⟨p,hp,he⟩ := H d (by intro p _; have h := sqn (d p); have hz : d p 2 = 0 := rfl; rw [(facts p).1,hz] at h; nlinarith [norm_nonneg (d p)]) (by
    intro p hp x hx hn
    obtain ⟨t,ht,rfl⟩ := form hx
    simp at hp
    have h := lengthSq p t
    rw [hn,hp] at h
    have : t = 0 := by nlinarith
    simp [this]) (by
    intro p hp q hq ne
    apply Set.disjoint_left.mpr
    intro x hx hy
    obtain ⟨t,ht,rfl⟩ := form hx
    obtain ⟨s,hs,e⟩ := form hy
    simp at hp hq
    have h := lengthSq p t
    rw [e,lengthSq,hp,hq] at h
    have : t = s := by nlinarith [sq_nonneg (t-s)]
    subst s
    have z := congrArg (fun a : E => a 2) e
    change (p + t • d p) 2 = (q + t • d q) 2 at z
    rw [height,height] at z
    have a := sqn p; have b := sqn q
    rw [hp,z] at a; rw [hq] at b
    have rr : r p = r q := by nlinarith [rs p,rs q,show 0 ≤ r p from Real.sqrt_nonneg _,show 0 ≤ r q from Real.sqrt_nonneg _]
    apply ne
    have X := congrArg (fun a : E => a 0) e
    have Y := congrArg (fun a : E => a 1) e
    simp [PiLp.add_apply,PiLp.smul_apply,d,rr] at X Y
    by_cases k : r q = 0
    · simp [k] at X Y; ext i; fin_cases i <;> assumption
    · simp [k] at X Y
      field_simp at X Y
      have L : (p 0-q 0)*(r q^2+t^2) = 0 := by linear_combination r q * X + t * Y
      have M : (p 1-q 1)*(r q^2+t^2) = 0 := by linear_combination r q * Y - t * X
      have N : r q^2+t^2 ≠ 0 := by positivity
      have A := sub_eq_zero.mp ((mul_eq_zero.mp L).resolve_right N)
      have B := sub_eq_zero.mp ((mul_eq_zero.mp M).resolve_right N)
      ext i; fin_cases i <;> assumption)
  have h := facts p
  rw [he] at h
  nlinarith [h.1,h.2]
