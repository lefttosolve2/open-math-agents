import OMAStatements.S_mo_337224
import Mathlib

namespace OMA.P337224

open OMA.S_mo_337224

theorem bar_mul (A B : M) : bar (A * B) = bar A * bar B :=
  map_mul (starRingEnd ℂ).mapMatrix A B

theorem bar_bar (A : M) : bar (bar A) = A := by
  ext i j
  simp [bar]

theorem star_bar (A : M) : star (bar A) = bar (star A) := by
  ext i j
  simp [bar, Matrix.star_apply]

theorem bar_mem (g : SU) : bar g.val ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  have h := Matrix.mem_specialUnitaryGroup_iff.1 g.2
  rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · have h1 := Matrix.mem_unitaryGroup_iff.1 h.1
    rw [star_bar, ← bar_mul, h1]
    exact map_one (starRingEnd ℂ).mapMatrix
  · show ((starRingEnd ℂ).mapMatrix g.val).det = 1
    rw [← RingHom.map_det, h.2, map_one]

def barSU (g : SU) : SU := ⟨bar g.val, bar_mem g⟩

theorem barSU_barSU (g : SU) : barSU (barSU g) = g := Subtype.ext (bar_bar g.val)

theorem barSU_mul (g h : SU) : barSU (g * h) = barSU g * barSU h :=
  Subtype.ext (bar_mul g.val h.val)

def a : H ≃* H where
  toFun g := (g.1, barSU g.2.1, barSU g.2.2)
  invFun g := (g.1, barSU g.2.1, barSU g.2.2)
  left_inv g := Prod.ext rfl (Prod.ext (barSU_barSU _) (barSU_barSU _))
  right_inv g := Prod.ext rfl (Prod.ext (barSU_barSU _) (barSU_barSU _))
  map_mul' g h := Prod.ext rfl (Prod.ext (barSU_mul _ _) (barSU_mul _ _))

theorem a_a (g : H) : a (a g) = g :=
  Prod.ext rfl (Prod.ext (barSU_barSU _) (barSU_barSU _))

def tr : sl ≃ₗ[ℂ] sl where
  toFun X := ⟨X.val.transpose, by
    change X.val.transpose.trace = 0
    rw [Matrix.trace_transpose]
    exact X.2⟩
  invFun X := ⟨X.val.transpose, by
    change X.val.transpose.trace = 0
    rw [Matrix.trace_transpose]
    exact X.2⟩
  map_add' X Y := Subtype.ext (Matrix.transpose_add X.val Y.val)
  map_smul' c X := Subtype.ext (Matrix.transpose_smul c X.val)
  left_inv X := Subtype.ext (Matrix.transpose_transpose X.val)
  right_inv X := Subtype.ext (Matrix.transpose_transpose X.val)

theorem tr_adj (g : SU) (X : sl) : tr (adj (barSU g) X) = adj g (tr X) := by
  apply Subtype.ext
  show (bar g.val * X.val * star (bar g.val)).transpose =
    g.val * X.val.transpose * star g.val
  have h1 : (star (bar g.val)).transpose = g.val := by
    ext i j
    simp [bar, Matrix.star_apply]
  have h2 : (bar g.val).transpose = star g.val := by
    ext i j
    simp [bar, Matrix.star_apply]
  rw [Matrix.transpose_mul, Matrix.transpose_mul, ← mul_assoc, h1, h2]

noncomputable def E : W ≃ₗ[ℂ] W :=
  LinearEquiv.prodCongr (LinearEquiv.refl ℂ sl)
    (LinearEquiv.prodCongr tr (LinearEquiv.prodCongr tr (LinearEquiv.refl ℂ (T × T))))

theorem L1 (g : H) (w : W) : E (branching false (a g) w) = branching true g (E w) := by
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  refine Prod.ext rfl (Prod.ext (tr_adj g2 w2) (Prod.ext (tr_adj g3 w3) (Prod.ext rfl ?_)))
  show ten (bar g1.val) (bar (bar g2.val)) (bar (bar g3.val)) w5 =
    ten (bar g1.val) g2.val g3.val w5
  rw [bar_bar, bar_bar]

theorem L2 (g : H) (w : W) : E (branching true (a g) w) = branching false g (E w) := by
  obtain ⟨g1, g2, g3⟩ := g
  obtain ⟨w1, w2, w3, w4, w5⟩ := w
  refine Prod.ext rfl (Prod.ext (tr_adj g2 w2) (Prod.ext (tr_adj g3 w3) (Prod.ext ?_ rfl)))
  show ten g1.val (bar (bar g2.val)) (bar (bar g3.val)) w4 = ten g1.val g2.val g3.val w4
  rw [bar_bar, bar_bar]

end OMA.P337224

open OMA.P337224 in
theorem OMA.solution : type_of% @OMA.S_mo_337224.main := by
  refine ⟨a, fun g => ⟨rfl, rfl, rfl⟩, ?_, ?_⟩
  · intro G _ i
    ext x
    simp only [MonoidHom.mem_range]
    constructor
    · rintro ⟨g, rfl⟩
      exact ⟨a g, rfl⟩
    · rintro ⟨g, rfl⟩
      refine ⟨a g, ?_⟩
      show i (a (a g)) = i g
      rw [a_a]
  · intro G V _ _ _ i ρ
    constructor
    · rintro ⟨e, he⟩
      refine ⟨e.trans E, fun g v => ?_⟩
      show E (e (ρ (i (a g)) v)) = OMA.S_mo_337224.branching true g (E (e v))
      rw [he, L1]
    · rintro ⟨e, he⟩
      refine ⟨e.trans E, fun g v => ?_⟩
      show E (e (ρ (i g) v)) = OMA.S_mo_337224.branching false g (E (e v))
      have h := he (a g) v
      rw [a_a] at h
      rw [h, L2]
