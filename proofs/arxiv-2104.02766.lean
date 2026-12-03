import OMAStatements.S_arxiv_2104_02766
import Mathlib

open OMA.S_arxiv_2104_02766

namespace OMA.X_arxiv_2104_02766

theorem hol_gauge {V E G : Type} [Group G] {src dst : E → V} (g : V → G) (f : E → G) :
    ∀ {u v : V} (p : Walk src dst u v),
      holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) p = g u * holonomy f p * (g v)⁻¹
  | _, _, .nil v => by simp [holonomy]
  | _, _, .forward e p => by
      simp only [holonomy]; rw [hol_gauge g f p]; group
  | _, _, .backward e p => by
      simp only [holonomy]; rw [hol_gauge g f p]; group

end OMA.X_arxiv_2104_02766

open OMA.X_arxiv_2104_02766 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  have pres : ∀ (g : V → G) (c : (E → G) × (P → X)), FullyFlat D c →
      FullyFlat D (gaugeTransform D g c) := by
    rintro g ⟨c1, c2⟩ ⟨h1, h2⟩
    refine ⟨fun p => ?_, fun e => ?_⟩
    · show holonomy (fun e => g (D.src e) * c1 e * (g (D.dst e))⁻¹) (D.boundary p) = 1
      rw [hol_gauge, h1 p]; group
    · show (holonomy (fun e => g (D.src e) * c1 e * (g (D.dst e))⁻¹) (D.leftPath e))⁻¹ •
          (g (D.base (D.left e)) • c2 (D.left e)) =
        (holonomy (fun e => g (D.src e) * c1 e * (g (D.dst e))⁻¹) (D.rightPath e))⁻¹ •
          (g (D.base (D.right e)) • c2 (D.right e))
      rw [hol_gauge, hol_gauge, ← mul_smul, ← mul_smul]
      have := h2 e
      simp only [mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      rw [mul_smul, mul_smul, this]
  let sm : (V → G) → {c : (E → G) × (P → X) // FullyFlat D c} →
      {c : (E → G) × (P → X) // FullyFlat D c} :=
    fun g c => ⟨gaugeTransform D g c.val, pres g c.val c.property⟩
  refine ⟨MulAction.mk (toSemigroupAction := SemigroupAction.mk (toSMul := ⟨sm⟩)
    (fun g h c => ?_)) (fun c => ?_), fun g c => rfl⟩
  rotate_left
  · apply Subtype.ext
    obtain ⟨⟨c1, c2⟩, _⟩ := c
    show gaugeTransform D 1 (c1, c2) = (c1, c2)
    simp [gaugeTransform]
  · apply Subtype.ext
    obtain ⟨⟨c1, c2⟩, _⟩ := c
    show gaugeTransform D (g * h) (c1, c2) = gaugeTransform D g (gaugeTransform D h (c1, c2))
    simp only [gaugeTransform, Pi.mul_apply, Prod.mk.injEq]
    refine ⟨funext fun e => by group, funext fun p => mul_smul _ _ _⟩
