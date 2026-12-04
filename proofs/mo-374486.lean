import OMAStatements.S_mo_374486
import Mathlib

/-!
Part 1: if A is indecomposable, the Boolean function recording whether a vertex is reachable from a
fixed root of A by a walk is constant along the arrows of B, hence equal to true on all of A.
Conversely a function constant along the arrows of B is constant along every walk, so it takes the
value of the root everywhere on A.
Part 2: rescaling by vertex scalars g multiplies the transport along a walk from u to v (and the
weight of a path) by g v / g u. Choosing g v as the inverse of the transport along the chosen walk
from the root gives a valid isomorphic weight with transport one; any other such weight has
rescaling scalars proportional to g on A, so it coincides with it.
-/

open OMA.S_mo_374486 in
theorem OMA.solution : type_of% @OMA.S_mo_374486.main := by
  intro K V E _ s t A B R w hV
  obtain ⟨h1, h2, h3⟩ := hV
  classical
  have hN : ∀ {u v : V} (q : Walk s t B u v), transport w q ≠ 0 := by
    intro u v q
    induction q with
    | nil => exact one_ne_zero
    | fwd e he q ih => exact mul_ne_zero ih ((h1 e).2 he)
    | rev e he q ih => exact mul_ne_zero ih (inv_ne_zero ((h1 e).2 he))
  have hT : ∀ (w' : E → K) (g : V → K), (∀ v, g v ≠ 0) → ∀ (z' : E → K),
      (∀ e, z' e = g (t e) * w' e / g (s e)) →
      ∀ {u v : V} (q : Walk s t B u v), g u * transport z' q = g v * transport w' q := by
    intro w' g hg z' hz u v q
    induction q with
    | nil => rfl
    | fwd e _ q ih =>
      simp only [OMA.S_mo_374486.transport]
      rw [hz e]
      linear_combination (g (t e) * w' e / g (s e)) * ih
        + (transport w' q * g (t e) * w' e) * mul_inv_cancel₀ (hg (s e))
    | rev e _ q ih =>
      simp only [OMA.S_mo_374486.transport]
      rw [hz e, inv_div]
      linear_combination ((g (t e))⁻¹ * (w' e)⁻¹ * g (s e)) * ih
        + (g (s e) * transport w' q * (w' e)⁻¹) * mul_inv_cancel₀ (hg (t e))
  have hP : ∀ (w' : E → K) (g : V → K), (∀ v, g v ≠ 0) → ∀ (z' : E → K),
      (∀ e, z' e = g (t e) * w' e / g (s e)) →
      ∀ {u v : V} (q : Path s t u v), g u * pathWeight z' q = g v * pathWeight w' q := by
    intro w' g hg z' hz u v q
    induction q with
    | nil => rfl
    | snoc e q ih =>
      simp only [OMA.S_mo_374486.pathWeight]
      rw [hz e]
      linear_combination (g (t e) * w' e / g (s e)) * ih
        + (pathWeight w' q * g (t e) * w' e) * mul_inv_cancel₀ (hg (s e))
  constructor
  · constructor
    · rintro ⟨⟨r, hr⟩, hI⟩
      refine ⟨⟨r, hr⟩, fun v => ?_⟩
      let f : V → Bool := fun x => decide (Nonempty (Walk s t B r x))
      have hf : ∀ e ∈ B, f (s e) = f (t e) := by
        intro e he
        simp only [f, decide_eq_decide]
        exact ⟨fun ⟨q⟩ => ⟨Walk.fwd e he q⟩, fun ⟨q⟩ => ⟨Walk.rev e he q⟩⟩
      have hfv := hI f hf r hr v v.2
      have hr' : f r = true := by
        show decide (Nonempty (Walk s t B r r)) = true
        exact decide_eq_true ⟨Walk.nil r⟩
      rw [hr'] at hfv
      exact of_decide_eq_true hfv.symm
    · rintro ⟨⟨r, hr⟩, hw⟩
      refine ⟨⟨r, hr⟩, fun f hf u hu v hv => ?_⟩
      have key : ∀ {x y : V} (q : Walk s t B x y), f x = f y := by
        intro x y q
        induction q with
        | nil => rfl
        | fwd e he q ih => exact ih.trans (hf e he)
        | rev e he q ih => exact ih.trans (hf e he).symm
      obtain ⟨qu⟩ := hw ⟨u, hu⟩
      obtain ⟨qv⟩ := hw ⟨v, hv⟩
      exact (key qu).symm.trans (key qv)
  · rintro ⟨r, hr⟩ p hp
    let g : V → K := fun v => if hv : v ∈ A then (transport w (p ⟨v, hv⟩))⁻¹ else 1
    have hgA : ∀ v (hv : v ∈ A), g v = (transport w (p ⟨v, hv⟩))⁻¹ := fun v hv => dif_pos hv
    have hg : ∀ v, g v ≠ 0 := by
      intro v
      by_cases hv : v ∈ A
      · rw [hgA v hv]
        exact inv_ne_zero (hN _)
      · have h : g v = 1 := dif_neg hv
        rw [h]
        exact one_ne_zero
    let z : E → K := fun e => g (t e) * w e / g (s e)
    have hz : ∀ e, z e = g (t e) * w e / g (s e) := fun e => rfl
    have hgr : g r = 1 := by
      rw [hgA r hr, hp]
      exact inv_one
    refine ⟨z, ⟨⟨fun e => ?_, h2, ?_⟩, ⟨g, hg, hz⟩, ?_⟩, ?_⟩
    · rw [hz e, div_ne_zero_iff, mul_ne_zero_iff, ← h1 e]
      exact ⟨fun h => h.1.2, fun h => ⟨⟨hg _, h⟩, hg _⟩⟩
    · intro u hu v rel hrel
      have hmul : g u * rel.sum (fun q c => c * pathWeight z q)
          = g v * rel.sum (fun q c => c * pathWeight w q) := by
        simp only [Finsupp.sum, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun q _ => ?_)
        linear_combination (rel q) * hP w g hg z hz q
      rw [h3 u hu v rel hrel, mul_zero] at hmul
      exact (mul_eq_zero.mp hmul).resolve_left (hg u)
    · rintro ⟨v, hv⟩
      have h := hT w g hg z hz (u := r) (v := v) (p ⟨v, hv⟩)
      rw [hgr, one_mul, hgA v hv] at h
      rw [h]
      exact inv_mul_cancel₀ (hN _)
    · rintro z' ⟨-, ⟨g', hg', hz'⟩, htr'⟩
      funext e
      by_cases he : e ∈ B
      · obtain ⟨hs, ht⟩ := h2 e he
        have key : ∀ x (hx : x ∈ A), g' x = g' r * g x := by
          intro x hx
          have h := hT w g' hg' z' hz' (u := r) (v := x) (p ⟨x, hx⟩)
          rw [htr' ⟨x, hx⟩, mul_one] at h
          rw [hgA x hx, h, mul_assoc, mul_inv_cancel₀ (hN _), mul_one]
        rw [hz' e, hz e, key _ hs, key _ ht]
        rw [div_eq_div_iff (mul_ne_zero (hg' r) (hg _)) (hg _)]
        ring
      · have hw : w e = 0 := by
          by_contra h
          exact he ((h1 e).1 h)
        rw [hz' e, hz e, hw]
        simp
