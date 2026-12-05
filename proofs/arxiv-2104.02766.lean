import OMAStatements.S_arxiv_2104_02766
import Mathlib

open OMA.S_arxiv_2104_02766

lemma oma2104_hol {V E G : Type} [Group G] {src dst : E → V} (f : E → G) (g : V → G) {u v : V}
    (p : Walk src dst u v) :
    holonomy (fun e => g (src e) * f e * (g (dst e))⁻¹) p = g u * holonomy f p * (g v)⁻¹ := by
  induction p with
  | nil v => simp [holonomy]
  | forward e p ih => simp only [holonomy, ih]; group
  | backward e p ih => simp only [holonomy, ih]; group

lemma oma2104_helper {G X : Type} [Group G] [Group X] [MulDistribMulAction G X] (a h b : G)
    (x : X) : (a * h * b⁻¹)⁻¹ • (a • x) = b • (h⁻¹ • x) := by
  rw [smul_smul, smul_smul]
  congr 1
  group

lemma oma2104_flat {V E P G X : Type} [Group G] [Group X] [MulDistribMulAction G X]
    (D : CellPaths V E P) (g : V → G) (c : (E → G) × (P → X)) (hc : FullyFlat D c) :
    FullyFlat D (gaugeTransform D g c) := by
  obtain ⟨h1, h2⟩ := hc
  constructor
  · intro p
    simp only [gaugeTransform]
    rw [oma2104_hol, h1 p]
    group
  · intro e
    simp only [gaugeTransform]
    rw [oma2104_hol, oma2104_hol, oma2104_helper, oma2104_helper, h2 e]

theorem OMA.solution : type_of% @OMA.S_arxiv_2104_02766.main := by
  intro V E P G X _ _ _ _ _ _ _ _ D
  refine ⟨{ smul := fun g c => ⟨gaugeTransform D g c.1, oma2104_flat D g c.1 c.2⟩,
            one_smul := ?_, mul_smul := ?_ }, fun g c => rfl⟩
  · intro g h c
    apply Subtype.ext
    show gaugeTransform D (g * h) c.1 = gaugeTransform D g (gaugeTransform D h c.1)
    refine Prod.ext (funext fun e => ?_) (funext fun p => ?_)
    · simp only [gaugeTransform, Pi.mul_apply]
      group
    · simp only [gaugeTransform, Pi.mul_apply, mul_smul]
  · intro c
    apply Subtype.ext
    show gaugeTransform D 1 c.1 = c.1
    refine Prod.ext (funext fun e => ?_) (funext fun p => ?_)
    · simp [gaugeTransform]
    · simp [gaugeTransform]
