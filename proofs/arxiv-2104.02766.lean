import OMAStatements.S_arxiv_2104_02766

open OMA.S_arxiv_2104_02766

namespace OMA.P_arxiv_2104_02766

theorem hol_gauge {V E G : Type} [Group G] {src dst : E → V} (f : E → G) (g : V → G) :
    ∀ {u v : V} (w : Walk src dst u v),
      holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) w = g u * holonomy f w * (g v)⁻¹ := by
  intro u v w
  induction w with
  | nil v => simp [holonomy]
  | forward e p ih => simp only [holonomy, ih]; group
  | backward e p ih => simp only [holonomy, ih]; group

theorem flat_gauge {V E P G X : Type} [Group G] [Group X] [MulDistribMulAction G X]
    (D : CellPaths V E P) (g : V → G) (c : (E → G) × (P → X)) (h : FullyFlat D c) :
    FullyFlat D (gaugeTransform D g c) := by
  obtain ⟨h1, h2⟩ := h
  constructor
  · intro p
    show holonomy (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹) (D.boundary p) = 1
    rw [hol_gauge, h1]
    group
  · intro e
    show (holonomy (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹) (D.leftPath e))⁻¹ •
        (g (D.base (D.left e)) • c.2 (D.left e)) =
      (holonomy (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹) (D.rightPath e))⁻¹ •
        (g (D.base (D.right e)) • c.2 (D.right e))
    rw [hol_gauge, hol_gauge, smul_smul, smul_smul]
    have e1 : (g (D.base (D.left e)) * holonomy c.1 (D.leftPath e) * (g (D.src e))⁻¹)⁻¹ *
        g (D.base (D.left e)) = g (D.src e) * (holonomy c.1 (D.leftPath e))⁻¹ := by group
    have e2 : (g (D.base (D.right e)) * holonomy c.1 (D.rightPath e) * (g (D.src e))⁻¹)⁻¹ *
        g (D.base (D.right e)) = g (D.src e) * (holonomy c.1 (D.rightPath e))⁻¹ := by group
    rw [e1, e2, mul_smul, mul_smul, h2]

end OMA.P_arxiv_2104_02766

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  refine ⟨{ smul := fun g c => ⟨gaugeTransform D g c.val, OMA.P_arxiv_2104_02766.flat_gauge D g c.val c.property⟩
            one_smul := ?_
            mul_smul := ?_ }, fun g c => rfl⟩
  · rintro g h ⟨⟨c1, c2⟩, hc⟩
    apply Subtype.ext
    show gaugeTransform D (g * h) (c1, c2) = gaugeTransform D g (gaugeTransform D h (c1, c2))
    simp only [gaugeTransform, Pi.mul_apply, Prod.mk.injEq]
    constructor
    · funext e
      group
    · funext p
      rw [mul_smul]
  · rintro ⟨⟨c1, c2⟩, hc⟩
    apply Subtype.ext
    show gaugeTransform D 1 (c1, c2) = (c1, c2)
    simp [gaugeTransform]
