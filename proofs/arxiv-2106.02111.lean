import OMAStatements.S_arxiv_2106_02111
import Mathlib

open Matrix OMA.S_arxiv_2106_02111

private lemma core {n u t : ℝ} (hn : 1 < n) (hu : 0 < u) (hnu : n*u < 1) (ht : 0 ≤ t) (ht' : t < 1) :
    let c := 1-n*u
    let H := n-1+c*t
    let a := n*c^2*(1-u*t)/(1-u)
    let b := u*(1-c*t)
    let B := u^2/(1-u)*H
    let g := u/(1-u)*c*H
    0 < a ∧ 0 < b-B ∧ 0 < a*B-g^2 := by
  dsimp only
  have h1 : 0 < 1-u := by nlinarith [mul_pos (sub_pos.mpr hn) hu]
  have hc : 0 < 1-n*u := by linarith
  have h2 : 0 < 1-u*t := by nlinarith [mul_pos hu (sub_pos.mpr ht')]
  have hh : 0 < n-1+(1-n*u)*t := by nlinarith [mul_nonneg hc.le ht]
  refine ⟨by positivity, ?_, ?_⟩
  · have e : u*(1-(1-n*u)*t)-u^2/(1-u)*(n-1+(1-n*u)*t) = u*(1-n*u)*(1-t)/(1-u) := by field_simp; ring
    rw [e]; positivity
  · have e : n*(1-n*u)^2*(1-u*t)/(1-u)*(u^2/(1-u)*(n-1+(1-n*u)*t))-(u/(1-u)*(1-n*u)*(n-1+(1-n*u)*t))^2 = (1-n*u)^2*u^2*(n-1+(1-n*u)*t)*(1-t)/(1-u)^2 := by field_simp; ring
    rw [e]; positivity

private lemma block {k : ℕ} {a b B g : ℝ} (ha : 0 < a) (hb : 0 < b-B) (hg : 0 < a*B-g^2) : IsUnit (Matrix.fromBlocks (fun (_ _ : Unit) => a) (fun (_ : Unit) (_ : Fin k) => g) (fun (_ : Fin k) (_ : Unit) => g) (fun i j : Fin k => if i=j then b else B)) := by
  apply Matrix.mulVec_injective_iff_isUnit.mp
  set M := Matrix.fromBlocks (fun (_ _ : Unit) => a) (fun (_ : Unit) (_ : Fin k) => g) (fun (_ : Fin k) (_ : Unit) => g) (fun i j : Fin k => if i=j then b else B)
  intro x y h
  let z := x-y
  have hz : M *ᵥ z = 0 := by rw [show z = x-y from rfl, Matrix.mulVec_sub, h, sub_self]
  set s := ∑ j : Fin k, z (.inr j) with hsdef
  have h0 := congrFun hz (.inl ())
  simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, ← Finset.mul_sum, ← hsdef, Matrix.fromBlocks] at h0
  have hi (i : Fin k) : g*z (.inl ()) + (b-B)*z (.inr i) + B*s = 0 := by
    have h' := congrFun hz (.inr i)
    simp [M, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.fromBlocks] at h'
    have he (j : Fin k) : (if i=j then b*z (.inr j) else B*z (.inr j)) = (if i=j then (b-B)*z (.inr i) else 0) + B*z (.inr j) := by split_ifs with e <;> simp_all <;> ring
    simpa [he, Finset.sum_add_distrib, ← Finset.mul_sum, s, add_assoc] using h'
  have hi' (i : Fin k) : a*(b-B)*z (.inr i) + (a*B-g^2)*s = 0 := by linear_combination a * hi i - g * h0
  have hs := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin k)) = Finset.univ) (fun i _ => hi' i)
  simp [Finset.sum_add_distrib, ← Finset.mul_sum, ← hsdef] at hs
  have hs' : (a*(b-B)+(k:ℝ)*(a*B-g^2))*s = 0 := by linarith only [hs]
  have sz := (mul_eq_zero.mp hs').resolve_left (by positivity)
  apply sub_eq_zero.mp
  funext i
  change z i = 0
  cases i with
  | inl i => cases i; simpa [sz, ha.ne'] using h0
  | inr i => simpa [sz, ha.ne', hb.ne'] using hi' i

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_02111.main := by
  intro d u t hd hu hnu ht ht'
  have hd' : 1 < 2*(d:ℝ) := by exact_mod_cast (show 1 < 2*d by omega)
  obtain ⟨ha,hb,hg⟩ := core hd' hu hnu ht ht'
  exact block ha hb hg
