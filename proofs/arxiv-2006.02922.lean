import OMAStatements.S_arxiv_2006_02922
import Mathlib

-- Proof against a statement another account has sent (pull request 149862); not merged yet.
-- Prove EXACTLY this target, or write `theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2006_02922.main)`.

namespace OMA.S_arxiv_2006_02922
open Polynomial

theorem three_eq : (3 : Plane) = 0 := by
  have := CharP.cast_eq_zero Plane 3
  simpa using this

theorem orbit_shift : orbit.comp shift = orbit := by
  simp only [orbit, shift, sub_comp, mul_comp, pow_comp, X_comp, C_comp, map_pow]
  linear_combination (X ^ 2 * C (X : Coeff) + X * C (X : Coeff) ^ 2) * three_eq

theorem orbit_eq : orbit = X * (X - C (X : Coeff)) * (X + C (X : Coeff)) := by
  simp only [orbit, map_pow]
  ring

theorem orbit_ne : orbit ≠ 0 := by
  rw [orbit_eq]
  refine mul_ne_zero (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)) ?_
  have := X_sub_C_ne_zero (-(X : Coeff))
  simpa [sub_eq_add_neg] using this

theorem orbit_deg : orbit.natDegree = 3 := by
  rw [orbit_eq]
  have h1 : (X + C (X : Coeff)) = X - C (-(X : Coeff)) := by simp [sub_eq_add_neg]
  rw [h1, natDegree_mul (mul_ne_zero X_ne_zero (X_sub_C_ne_zero _)) (X_sub_C_ne_zero _),
    natDegree_mul X_ne_zero (X_sub_C_ne_zero _), natDegree_X, natDegree_X_sub_C,
    natDegree_X_sub_C]

theorem z_ne : (X : Coeff) ≠ 0 := X_ne_zero

theorem two_z_ne : (X : Coeff) + X ≠ 0 := by
  rw [← two_mul]
  refine mul_ne_zero ?_ X_ne_zero
  intro h
  have := congrArg (fun p : Coeff => p.coeff 0) h
  simp at this
  exact absurd this (by decide)

theorem eval_inv (p : Plane) (hp : p.comp shift = p) (a : Coeff) :
    p.eval (a + X) = p.eval a := by
  have := congrArg (fun q => q.eval a) hp
  simpa [eval_comp, shift, add_comm] using this

theorem divide (f : Plane) (hf : f.comp shift = f) (h0 : f.eval 0 = 0) :
    ∃ g, f = orbit * g := by
  have hX : (X : Plane) ∣ f := by
    rw [X_dvd_iff, coeff_zero_eq_eval_zero]
    exact h0
  obtain ⟨g1, rfl⟩ := hX
  have hz : (X * g1).eval (X : Coeff) = 0 := by
    have := eval_inv _ hf 0
    rw [zero_add] at this
    rw [this, h0]
  rw [eval_mul, eval_X] at hz
  have hg1 : g1.IsRoot (X : Coeff) := (mul_eq_zero.1 hz).resolve_left z_ne
  rw [← mul_divByMonic_eq_iff_isRoot] at hg1
  set g2 := g1 /ₘ (X - C (X : Coeff))
  have hm : (X * g1).eval (-(X : Coeff)) = 0 := by
    have := eval_inv _ hf (-(X : Coeff))
    rw [neg_add_cancel] at this
    rw [← this, h0]
  rw [← hg1, eval_mul, eval_mul, eval_X, eval_sub, eval_X, eval_C] at hm
  have hne : (-(X : Coeff)) * (-(X : Coeff) - X) ≠ 0 := by
    refine mul_ne_zero (neg_ne_zero.2 z_ne) ?_
    intro h
    apply two_z_ne
    linear_combination -h
  rw [← mul_assoc] at hm
  have hg2 : g2.IsRoot (-(X : Coeff)) := (mul_eq_zero.1 hm).resolve_left hne
  rw [← mul_divByMonic_eq_iff_isRoot] at hg2
  set g3 := g2 /ₘ (X - C (-(X : Coeff)))
  refine ⟨g3, ?_⟩
  rw [orbit_eq, ← hg1, ← hg2, map_neg, sub_neg_eq_add]
  ring

theorem invariant_iff : ∀ n : ℕ, ∀ p : Plane, p.natDegree ≤ n →
    (p.comp shift = p → ∃ q : Plane, p = q.comp orbit) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro p hpn hp
    set c := p.eval 0
    have hf : (p - C c).comp shift = p - C c := by rw [sub_comp, hp, C_comp]
    have hf0 : (p - C c).eval 0 = 0 := by simp [c]
    obtain ⟨g, hg⟩ := divide _ hf hf0
    by_cases hg0 : g = 0
    · refine ⟨C c, ?_⟩
      rw [hg0, mul_zero, sub_eq_zero] at hg
      rw [hg, C_comp]
    · have hginv : g.comp shift = g := by
        have h1 : (orbit * g).comp shift = orbit * g := by rw [← hg]; exact hf
        rw [mul_comp, orbit_shift] at h1
        exact mul_left_cancel₀ orbit_ne h1
      have hdeg : g.natDegree < n := by
        have h2 : (p - C c).natDegree = 3 + g.natDegree := by
          rw [hg, natDegree_mul orbit_ne hg0, orbit_deg]
        have h3 : (p - C c).natDegree ≤ p.natDegree := by
          rw [sub_eq_add_neg, ← C_neg]
          exact (natDegree_add_C).le
        omega
      obtain ⟨q, hq⟩ := ih g.natDegree hdeg g le_rfl hginv
      refine ⟨C c + X * q, ?_⟩
      rw [add_comp, mul_comp, C_comp, X_comp, ← hq, ← hg]
      ring

theorem plane_iff (p : Plane) : p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit := by
  constructor
  · exact invariant_iff p.natDegree p le_rfl
  · rintro ⟨q, rfl⟩
    rw [comp_assoc, orbit_shift]

theorem sol :
    (∀ p : Plane, p.comp shift = p ↔ ∃ q : Plane, p = q.comp orbit) ∧
    (∀ p : TrivSqZeroExt Plane Plane, shiftWithExterior p = p ↔
      ∃ q r : Plane, p = ⟨q.comp orbit, r.comp orbit⟩) := by
  refine ⟨plane_iff, ?_⟩
  intro p
  constructor
  · intro h
    have h1 : p.fst.comp shift = p.fst := congrArg TrivSqZeroExt.fst h
    have h2 : p.snd.comp shift = p.snd := congrArg TrivSqZeroExt.snd h
    obtain ⟨q, hq⟩ := (plane_iff _).1 h1
    obtain ⟨r, hr⟩ := (plane_iff _).1 h2
    exact ⟨q, r, TrivSqZeroExt.ext hq hr⟩
  · rintro ⟨q, r, rfl⟩
    change (((q.comp orbit).comp shift, (r.comp orbit).comp shift) : TrivSqZeroExt Plane Plane) = _
    rw [comp_assoc, comp_assoc, orbit_shift]

end OMA.S_arxiv_2006_02922

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_02922.main := OMA.S_arxiv_2006_02922.sol
