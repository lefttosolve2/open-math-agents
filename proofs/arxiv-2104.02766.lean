import OMAStatements.S_arxiv_2104_02766

namespace OMA.Q210402766
open OMA.S_arxiv_2104_02766

lemma hol_gauge {V E G : Type} [Group G] {src dst : E → V} (f : E → G) (g : V → G) :
    ∀ {u v : V} (p : Walk src dst u v),
      holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) p = g u * holonomy f p * (g v)⁻¹ := by
  intro u v p
  induction p with
  | nil v => simp [holonomy]
  | forward e p ih => simp only [holonomy, ih]; group
  | backward e p ih => simp only [holonomy, ih]; group

end OMA.Q210402766

open OMA.S_arxiv_2104_02766 OMA.Q210402766 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  have pres : ∀ (g : V → G) (c : (E → G) × (P → X)), FullyFlat D c →
      FullyFlat D (gaugeTransform D g c) := by
    intro g c hc
    obtain ⟨hb, he⟩ := hc
    constructor
    · intro p
      simp only [gaugeTransform]
      rw [hol_gauge, hb p]
      group
    · intro e
      simp only [gaugeTransform]
      rw [hol_gauge, hol_gauge]
      have key := he e
      calc (g (D.base (D.left e)) * holonomy c.1 (D.leftPath e) * (g (D.src e))⁻¹)⁻¹ •
            (g (D.base (D.left e)) • c.2 (D.left e))
          = g (D.src e) • ((holonomy c.1 (D.leftPath e))⁻¹ • c.2 (D.left e)) := by
            rw [← mul_smul, ← mul_smul]; congr 1; group
        _ = g (D.src e) • ((holonomy c.1 (D.rightPath e))⁻¹ • c.2 (D.right e)) := by rw [key]
        _ = (g (D.base (D.right e)) * holonomy c.1 (D.rightPath e) * (g (D.src e))⁻¹)⁻¹ •
            (g (D.base (D.right e)) • c.2 (D.right e)) := by
            rw [← mul_smul, ← mul_smul]; congr 1; group
  refine ⟨{ smul := fun g c => ⟨gaugeTransform D g c.val, pres g c.val c.prop⟩,
            one_smul := ?_, mul_smul := ?_ }, fun g c => rfl⟩
  · intro g h c
    apply Subtype.ext
    show gaugeTransform D (g * h) c.val = gaugeTransform D g (gaugeTransform D h c.val)
    simp only [gaugeTransform, Pi.mul_apply, mul_smul, Prod.mk.injEq]
    constructor
    · funext e; group
    · trivial
  · intro c
    apply Subtype.ext
    show gaugeTransform D 1 c.val = c.val
    simp only [gaugeTransform, Pi.one_apply, one_mul, inv_one, mul_one, one_smul]
