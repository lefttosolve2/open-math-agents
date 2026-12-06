import OMAStatements.S_mo_335717
import Mathlib

open OMA.S_mo_335717

theorem OMA.solution : type_of% @OMA.S_mo_335717.main := by
  intro f
  have ht (p : Curve f) : Real.sqrt ‖f p.1.1‖ = ‖p.1.2‖ := by rw [← p.2, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  have ex x : ∃ y, y ^ 2 = f x := IsAlgClosed.exists_pow_nat_eq _ two_pos
  refine ⟨Set.ext fun w => ⟨by rintro ⟨p, rfl⟩; exact (ht p).symm, fun hw => ?_⟩, fun x hx => ?_, fun x hx => ⟨⟨(x, 0), by simp [hx]⟩, rfl, fun p hp => Subtype.ext (Prod.ext hp (by simpa [hp, hx] using p.2))⟩⟩
  · obtain ⟨y, hy⟩ := ex w.1
    exact ⟨⟨(w.1, y), hy⟩, Prod.ext rfl ((ht ⟨(w.1, y), hy⟩).symm.trans hw.symm)⟩
  obtain ⟨y, hy⟩ := ex x
  refine ⟨⟨(x, y), hy⟩, ⟨(x, -y), by simpa using hy⟩, rfl, rfl, fun h => hx ?_, by simp [visual], fun r hr => (sq_eq_sq_iff_eq_or_eq_neg.1 (by rw [r.2, hr, hy])).imp (fun h => Subtype.ext (Prod.ext hr h)) (fun h => Subtype.ext (Prod.ext hr h))⟩
  have := congrArg (fun r : Curve f => r.1.2) h
  rw [← hy, show y = 0 by linear_combination this / 2]
  ring
