import OMAStatements.S_arxiv_2104_02766
import Mathlib

theorem OMA.hol_gauge_2104_02766 {V E G : Type} [Group G] {src dst : E → V} (g : V → G)
    (f : E → G) {u v : V} (p : OMA.S_arxiv_2104_02766.Walk src dst u v) :
    OMA.S_arxiv_2104_02766.holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) p =
      g u * OMA.S_arxiv_2104_02766.holonomy f p * (g v)⁻¹ := by
  induction p with
  | nil v => simp [OMA.S_arxiv_2104_02766.holonomy]
  | forward e p ih =>
    simp only [OMA.S_arxiv_2104_02766.holonomy]
    rw [ih]
    group
  | backward e p ih =>
    simp only [OMA.S_arxiv_2104_02766.holonomy]
    rw [ih]
    group

theorem OMA.flat_gauge_2104_02766 {V E P G X : Type} [Group G] [Group X]
    [MulDistribMulAction G X] (D : OMA.S_arxiv_2104_02766.CellPaths V E P) (g : V → G)
    (c : (E → G) × (P → X)) (hc : OMA.S_arxiv_2104_02766.FullyFlat D c) :
    OMA.S_arxiv_2104_02766.FullyFlat D (OMA.S_arxiv_2104_02766.gaugeTransform D g c) := by
  obtain ⟨h1, h2⟩ := hc
  refine ⟨fun p => ?_, fun e => ?_⟩
  · show OMA.S_arxiv_2104_02766.holonomy (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹)
      (D.boundary p) = 1
    rw [OMA.hol_gauge_2104_02766, h1]
    simp
  · show (OMA.S_arxiv_2104_02766.holonomy (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹)
        (D.leftPath e))⁻¹ • (g (D.base (D.left e)) • c.2 (D.left e)) =
      (OMA.S_arxiv_2104_02766.holonomy (fun e => g (D.src e) * c.1 e * (g (D.dst e))⁻¹)
        (D.rightPath e))⁻¹ • (g (D.base (D.right e)) • c.2 (D.right e))
    rw [OMA.hol_gauge_2104_02766, OMA.hol_gauge_2104_02766]
    have h := congrArg (fun x => g (D.src e) • x) (h2 e)
    simp only [mul_inv_rev, inv_inv, mul_smul, inv_smul_smul]
    exact h

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  refine ⟨{ smul := fun g c => ⟨OMA.S_arxiv_2104_02766.gaugeTransform D g c.val,
              OMA.flat_gauge_2104_02766 D g c.val c.property⟩,
            one_smul := ?_, mul_smul := ?_ }, fun g c => rfl⟩
  · intro g h c
    apply Subtype.ext
    show OMA.S_arxiv_2104_02766.gaugeTransform D (g * h) c.val =
      OMA.S_arxiv_2104_02766.gaugeTransform D g (OMA.S_arxiv_2104_02766.gaugeTransform D h c.val)
    unfold OMA.S_arxiv_2104_02766.gaugeTransform
    apply Prod.ext
    · funext e
      simp [mul_assoc]
    · funext p
      simp [mul_smul]
  · intro c
    apply Subtype.ext
    show OMA.S_arxiv_2104_02766.gaugeTransform D 1 c.val = c.val
    unfold OMA.S_arxiv_2104_02766.gaugeTransform
    apply Prod.ext
    · funext e
      simp
    · funext p
      simp
