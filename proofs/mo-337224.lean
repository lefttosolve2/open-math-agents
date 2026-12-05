import OMAStatements.S_mo_337224
import Mathlib
open OMA.S_mo_337224

private theorem bar_bar (A : M) : bar (bar A) = A := by ext i j; simp [bar]
private theorem bar_mul (A B : M) : bar (A * B) = bar A * bar B := Matrix.map_mul (f := starRingEnd ℂ)
private theorem bar_one : bar 1 = 1 := Matrix.map_one _ (map_zero _) (map_one _)
private theorem bar_star (A : M) : bar (star A) = star (bar A) := by ext i j; rfl

private def cSU (g : SU) : SU := ⟨bar g.val, by
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp g.property
  refine Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff] at hu ⊢
    have h := congrArg bar hu
    simpa only [bar_mul, bar_star, bar_one] using h
  · change (g.val.conjTranspose.transpose).det = 1
    rw [Matrix.det_transpose, Matrix.det_conjTranspose, hd, star_one]⟩

private def cEquiv : SU ≃* SU where
  toFun := cSU
  invFun := cSU
  left_inv g := Subtype.ext (bar_bar g.val)
  right_inv g := Subtype.ext (bar_bar g.val)
  map_mul' g h := Subtype.ext (bar_mul g.val h.val)

private def alpha : H ≃* H := (MulEquiv.refl SU).prodCongr (cEquiv.prodCongr cEquiv)

private def tr : sl ≃ₗ[ℂ] sl where
  toFun X := ⟨X.val.transpose, (Matrix.trace_transpose _).trans X.property⟩
  invFun X := ⟨X.val.transpose, (Matrix.trace_transpose _).trans X.property⟩
  left_inv X := Subtype.ext (Matrix.transpose_transpose _)
  right_inv X := Subtype.ext (Matrix.transpose_transpose _)
  map_add' X Y := Subtype.ext rfl
  map_smul' c X := Subtype.ext rfl

private theorem tr_adj (g : SU) (X : sl) : tr (adj (cEquiv g) X) = adj g (tr X) := by
  have hinv (h : SU) : (h⁻¹ : SU).val = h.val.conjTranspose := by rfl
  apply Subtype.ext
  change (bar g.val * X.val * ((cEquiv g)⁻¹ : SU).val).transpose = g.val * X.val.transpose * (g⁻¹ : SU).val
  rw [Matrix.transpose_mul, Matrix.transpose_mul, hinv (cEquiv g), hinv g, ← mul_assoc]
  have h : (cEquiv g).val.conjTranspose.transpose = g.val := by
    ext i j
    simp [cEquiv, cSU, bar, Matrix.conjTranspose_apply]
  rw [h]
  rfl

private def E : W ≃ₗ[ℂ] W :=
  (LinearEquiv.refl ℂ sl).prodCongr (tr.prodCongr (tr.prodCongr (LinearEquiv.refl ℂ (T × T))))

private theorem transport (g : H) (w : W) :
    E (branching false (alpha g) w) = branching true g (E w) := by
  change (adj g.1 w.1, tr (adj (cEquiv g.2.1) w.2.1), tr (adj (cEquiv g.2.2) w.2.2.1),
    ten g.1.val (bar g.2.1.val) (bar g.2.2.val) w.2.2.2.1,
    ten (bar g.1.val) (bar (bar g.2.1.val)) (bar (bar g.2.2.val)) w.2.2.2.2) = _
  rw [tr_adj, tr_adj, bar_bar, bar_bar]
  rfl

theorem OMA.solution : type_of% @OMA.S_mo_337224.main := by
  refine ⟨alpha, fun g => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro G _ i
    ext y
    change (∃ x, i (alpha x) = y) ↔ (∃ x, i x = y)
    exact ⟨fun ⟨x, h⟩ => ⟨alpha x, h⟩, fun ⟨x, h⟩ => ⟨alpha.symm x, by simpa using h⟩⟩
  · intro G V _ _ _ i ρ
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans E, fun g v => ?_⟩
      change E (e (ρ (i (alpha g)) v)) = branching true g (E (e v))
      rw [he, transport]
    · rintro ⟨e, he⟩
      refine ⟨e.trans E.symm, fun g v => E.injective ?_⟩
      change E (E.symm (e (ρ (i g) v))) = E (branching false g (E.symm (e v)))
      rw [show g = alpha (alpha.symm g) from (alpha.apply_symm_apply g).symm, transport]
      simpa using he (alpha.symm g) v
