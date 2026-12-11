import OMAStatements.S_mo_354243
import Mathlib

-- Problem: mo-354243
-- Upstream: https://mathoverflow.net/questions/354243
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_354243 in
theorem OMA.test1 : ∀ x y z : Gr25Chow,
      Gr25Chow.add (Gr25Chow.add x y) z = Gr25Chow.add x (Gr25Chow.add y z) ∧
      Gr25Chow.add x y = Gr25Chow.add y x ∧
      Gr25Chow.add x Gr25Chow.zero = x ∧
      Gr25Chow.add x (Gr25Chow.neg x) = Gr25Chow.zero ∧
      Gr25Chow.mul (Gr25Chow.mul x y) z = Gr25Chow.mul x (Gr25Chow.mul y z) ∧
      Gr25Chow.mul x y = Gr25Chow.mul y x ∧
      Gr25Chow.mul x Gr25Chow.one = x ∧
      Gr25Chow.mul x (Gr25Chow.add y z) =
        Gr25Chow.add (Gr25Chow.mul x y) (Gr25Chow.mul x z) := by
  intro x y z
  cases x; cases y; cases z
  simp only [Gr25Chow.mul, Gr25Chow.add, Gr25Chow.zero, Gr25Chow.one, Gr25Chow.neg, Gr25Chow.sub,
    Gr25Chow.smul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.mk.injEq]
  and_intros <;> grind

open OMA.S_mo_354243 in
theorem OMA.test2 : ∀ a b c : IncidenceChow,
      IncidenceChow.add (IncidenceChow.add a b) c =
        IncidenceChow.add a (IncidenceChow.add b c) ∧
      IncidenceChow.add a b = IncidenceChow.add b a ∧
      IncidenceChow.add a IncidenceChow.zero = a ∧
      IncidenceChow.add a (IncidenceChow.neg a) = IncidenceChow.zero ∧
      IncidenceChow.mul (IncidenceChow.mul a b) c =
        IncidenceChow.mul a (IncidenceChow.mul b c) ∧
      IncidenceChow.mul a b = IncidenceChow.mul b a ∧
      IncidenceChow.mul a IncidenceChow.one = a ∧
      IncidenceChow.mul a (IncidenceChow.add b c) =
        IncidenceChow.add (IncidenceChow.mul a b) (IncidenceChow.mul a c) := by
  intro x y z
  cases x; cases y; cases z
  simp only [IncidenceChow.mul, IncidenceChow.add, IncidenceChow.zero, IncidenceChow.one,
    IncidenceChow.neg, IncidenceChow.smul, IncidenceChow.mulH, IncidenceChow.mulXi,
    IncidenceChow.mk.injEq]
  and_intros <;> grind

open OMA.S_mo_354243 in
theorem OMA.test3 : (∀ a b : IncidenceChow,
      pullbackC0 (IncidenceChow.add a b) = LineChow.add (pullbackC0 a) (pullbackC0 b) ∧
      pullbackC0 (IncidenceChow.mul a b) = LineChow.mul (pullbackC0 a) (pullbackC0 b)) ∧
    IncidenceChow.integral topChernResidual = 80 ∧
    IncidenceChow.integral totalChernResidual = IncidenceChow.integral topChernResidual ∧
    excessContribution = -1 ∧
    fultonIncidentCount = 81 ∧ sym4TopChern = Gr25Chow.smul 320 Gr25Chow.sigma32 ∧
    scrollDegreeGr25 = 320 ∧ (∀ a b : Int,
      (4 * a) * (3 * a + b) * (2 * a + 2 * b) * (a + 3 * b) * (4 * b) =
        (16 * (a * b)) * (2 * (a + b)) * (3 * ((a + b) * (a + b)) + 4 * (a * b))) := by
  refine ⟨?_, by decide, by decide, by decide, by decide, rfl, by decide, ?_⟩
  · intro x y
    cases x; cases y
    simp only [IncidenceChow.mul, IncidenceChow.add, LineChow.add, LineChow.mul, pullbackC0,
      IncidenceChow.smul, IncidenceChow.mulH, IncidenceChow.mulXi, LineChow.mk.injEq]
    and_intros <;> grind
  · intro a b; grind

namespace OMA.Aux354243
open OMA.S_mo_354243

def ext {d : Nat} (p : HomogPoly d) (k : Nat) : Int :=
  if h : k < d + 1 then p ⟨k, h⟩ else 0

theorem ext_eq_iff {d : Nat} {p q : HomogPoly d} : p = q ↔ ∀ k, ext p k = ext q k := by
  constructor
  · intro h k; rw [h]
  · intro h; funext i
    have := h i.val
    simpa [ext, i.isLt] using this

theorem ext_out {d : Nat} (p : HomogPoly d) (k : Nat) (hk : d + 1 ≤ k) : ext p k = 0 := by
  unfold ext; rw [dif_neg (by omega)]

theorem ext_add {d : Nat} (p q : HomogPoly d) (k : Nat) :
    ext (HomogPoly.add p q) k = ext p k + ext q k := by
  unfold ext HomogPoly.add; split <;> simp

theorem ext_sub {d : Nat} (p q : HomogPoly d) (k : Nat) :
    ext (HomogPoly.sub p q) k = ext p k - ext q k := by
  unfold ext HomogPoly.sub; split <;> simp

theorem ext_neg {d : Nat} (p : HomogPoly d) (k : Nat) :
    ext (HomogPoly.neg p) k = - ext p k := by
  unfold ext HomogPoly.neg; split <;> simp

theorem ext_zero (d : Nat) (k : Nat) : ext (HomogPoly.zero d) k = 0 := by
  unfold ext HomogPoly.zero; split <;> simp

theorem ext_mulX0 {d : Nat} (p : HomogPoly d) (k : Nat) :
    ext (HomogPoly.mulX0 p) k = ext p k := by
  unfold ext HomogPoly.mulX0
  by_cases h : k < d + 1
  · simp [h, show k < d + 1 + 1 by omega]
  · simp [h]

theorem ext_mulX1_zero {d : Nat} (p : HomogPoly d) : ext (HomogPoly.mulX1 p) 0 = 0 := by
  unfold ext HomogPoly.mulX1; simp

theorem ext_mulX1_succ {d : Nat} (p : HomogPoly d) (k : Nat) :
    ext (HomogPoly.mulX1 p) (k + 1) = ext p k := by
  unfold ext HomogPoly.mulX1
  by_cases h : k < d + 1
  · simp [h, show k + 1 < d + 1 + 1 by omega]
  · simp [h, show ¬ k + 1 < d + 1 + 1 by omega]

theorem ext_cubic {d : Nat} (p2 p3 p4 : HomogPoly d) (k : Nat) :
    ext (cubicPartialMap p2 p3 p4) k =
      ext p2 k + ext (HomogPoly.mulX1 (HomogPoly.mulX1 p3)) k +
        ext (HomogPoly.mulX1 (HomogPoly.mulX1 (HomogPoly.mulX1 p4))) k := by
  simp only [cubicPartialMap, ext_add, ext_mulX0]

theorem gen (m : Nat) (p2 p3 p4 : HomogPoly (m + 2)) :
      cubicPartialMap p2 p3 p4 = HomogPoly.zero (m + 5) ↔
      ∃ uv : HomogPoly (m + 1) × HomogPoly m,
        (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv.2) ∧
          p3 = HomogPoly.sub (HomogPoly.mulX1 uv.1)
            (HomogPoly.mulX0 (HomogPoly.mulX0 uv.2)) ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 uv.1)) ∧
        ∀ uv' : HomogPoly (m + 1) × HomogPoly m,
          (p2 = HomogPoly.mulX1 (HomogPoly.mulX1 uv'.2) ∧
            p3 = HomogPoly.sub (HomogPoly.mulX1 uv'.1)
              (HomogPoly.mulX0 (HomogPoly.mulX0 uv'.2)) ∧
            p4 = HomogPoly.neg (HomogPoly.mulX0 uv'.1)) → uv' = uv := by
  constructor
  · intro h
    have H : ∀ k, ext p2 k + ext (HomogPoly.mulX1 (HomogPoly.mulX1 p3)) k +
        ext (HomogPoly.mulX1 (HomogPoly.mulX1 (HomogPoly.mulX1 p4))) k = 0 := by
      intro k; rw [← ext_cubic, h, ext_zero]
    have F0 : ext p2 0 = 0 := by
      have := H 0; rw [ext_mulX1_zero, ext_mulX1_zero] at this; omega
    have F1 : ext p2 (0 + 1) = 0 := by
      have := H (0 + 1)
      rw [ext_mulX1_succ, ext_mulX1_zero, ext_mulX1_succ, ext_mulX1_zero] at this; omega
    have F2 : ext p2 (0 + 1 + 1) + ext p3 0 = 0 := by
      have := H (0 + 1 + 1)
      rw [ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ,
        ext_mulX1_zero] at this; omega
    have F3 : ∀ j, ext p2 (j + 1 + 1 + 1) + ext p3 (j + 1) + ext p4 j = 0 := by
      intro j
      have := H (j + 1 + 1 + 1)
      rw [ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ,
        ext_mulX1_succ] at this; omega
    have top : ext p4 (m + 2) = 0 := by
      have := F3 (m + 2)
      rw [ext_out p2 _ (by omega), ext_out p3 _ (by omega)] at this; omega
    have p4out : ∀ j, m + 2 ≤ j → ext p4 j = 0 := by
      intro j hj
      by_cases h' : j = m + 2
      · subst h'; exact top
      · exact ext_out p4 j (by omega)
    let v : HomogPoly m := fun i => p2 ⟨i.val + 1 + 1, by omega⟩
    let u : HomogPoly (m + 1) := fun i => - p4 ⟨i.val, by omega⟩
    have hv : ∀ j, ext v j = ext p2 (j + 1 + 1) := by
      intro j
      by_cases hj : j < m + 1
      · unfold ext; rw [dif_pos hj, dif_pos (by omega)]
      · rw [ext_out v j (by omega), ext_out p2 _ (by omega)]
    have hu : ∀ j, ext u j = - ext p4 j := by
      intro j
      by_cases hj : j < m + 1 + 1
      · unfold ext; rw [dif_pos hj, dif_pos (by omega)]
      · rw [ext_out u j (by omega), p4out j (by omega)]; rfl
    refine ⟨(u, v), ⟨?_, ?_, ?_⟩, ?_⟩
    · apply ext_eq_iff.mpr
      intro k
      rcases k with _ | _ | j
      · rw [ext_mulX1_zero]; exact F0
      · rw [ext_mulX1_succ, ext_mulX1_zero]; exact F1
      · rw [ext_mulX1_succ, ext_mulX1_succ, hv]
    · apply ext_eq_iff.mpr
      intro k
      rcases k with _ | j
      · rw [ext_sub, ext_mulX1_zero, ext_mulX0, ext_mulX0, hv]; omega
      · rw [ext_sub, ext_mulX1_succ, ext_mulX0, ext_mulX0, hv, hu]
        have := F3 j; omega
    · apply ext_eq_iff.mpr
      intro k
      rw [ext_neg, ext_mulX0, hu]; omega
    · rintro ⟨u', v'⟩ ⟨e2, e3, e4⟩
      have a2 : ∀ j, ext p2 (j + 1 + 1) = ext v' j := by
        intro j; rw [e2, ext_mulX1_succ, ext_mulX1_succ]
      have a4 : ∀ j, ext p4 j = - ext u' j := by
        intro j; rw [e4, ext_neg, ext_mulX0]
      show (u', v') = (u, v)
      have eu : u' = u := by
        apply ext_eq_iff.mpr; intro j; rw [hu, a4]; omega
      have ev : v' = v := by
        apply ext_eq_iff.mpr; intro j; rw [hv, a2]
      rw [eu, ev]
  · rintro ⟨⟨u, v⟩, ⟨e2, e3, e4⟩, _⟩
    subst e2 e3 e4
    apply ext_eq_iff.mpr
    intro k
    rw [ext_cubic, ext_zero]
    rcases k with _ | _ | _ | j
    all_goals simp only [ext_mulX1_succ, ext_mulX1_zero, ext_sub, ext_neg, ext_mulX0]
    all_goals omega

theorem deg1 (p2 p3 p4 : HomogPoly 1) :
      cubicPartialMap p2 p3 p4 = HomogPoly.zero 4 ↔
      ∃ u : HomogPoly 0,
        (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u ∧
          p4 = HomogPoly.neg (HomogPoly.mulX0 u)) ∧
        ∀ u' : HomogPoly 0,
          (p2 = HomogPoly.zero 1 ∧ p3 = HomogPoly.mulX1 u' ∧
            p4 = HomogPoly.neg (HomogPoly.mulX0 u')) → u' = u := by
  constructor
  · intro h
    have H : ∀ k, ext p2 k + ext (HomogPoly.mulX1 (HomogPoly.mulX1 p3)) k +
        ext (HomogPoly.mulX1 (HomogPoly.mulX1 (HomogPoly.mulX1 p4))) k = 0 := by
      intro k; rw [← ext_cubic, h, ext_zero]
    have F0 : ext p2 0 = 0 := by
      have := H 0; rw [ext_mulX1_zero, ext_mulX1_zero] at this; omega
    have F1 : ext p2 (0 + 1) = 0 := by
      have := H (0 + 1)
      rw [ext_mulX1_succ, ext_mulX1_zero, ext_mulX1_succ, ext_mulX1_zero] at this; omega
    have F2 : ext p2 (0 + 1 + 1) + ext p3 0 = 0 := by
      have := H (0 + 1 + 1)
      rw [ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ,
        ext_mulX1_zero] at this; omega
    have F3 : ∀ j, ext p2 (j + 1 + 1 + 1) + ext p3 (j + 1) + ext p4 j = 0 := by
      intro j
      have := H (j + 1 + 1 + 1)
      rw [ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_succ,
        ext_mulX1_succ] at this; omega
    have p2z : ∀ j, ext p2 j = 0 := by
      intro j
      rcases j with _ | _ | j
      · exact F0
      · exact F1
      · exact ext_out p2 _ (by omega)
    have top : ext p4 1 = 0 := by
      have := F3 1
      rw [ext_out p2 _ (by omega), ext_out p3 _ (by omega)] at this; omega
    have p4out : ∀ j, 1 ≤ j → ext p4 j = 0 := by
      intro j hj
      by_cases h' : j = 1
      · subst h'; exact top
      · exact ext_out p4 j (by omega)
    have p30 : ext p3 0 = 0 := by have := p2z (0 + 1 + 1); omega
    let u : HomogPoly 0 := fun _ => - p4 ⟨0, by omega⟩
    have hu : ∀ j, ext u j = - ext p4 j := by
      intro j
      by_cases hj : j < 0 + 1
      · unfold ext; rw [dif_pos hj, dif_pos (by omega)]
        have : j = 0 := by omega
        subst this; rfl
      · rw [ext_out u j (by omega), p4out j (by omega)]; rfl
    refine ⟨u, ⟨?_, ?_, ?_⟩, ?_⟩
    · apply ext_eq_iff.mpr; intro k; rw [ext_zero]; exact p2z k
    · apply ext_eq_iff.mpr
      intro k
      rcases k with _ | j
      · rw [ext_mulX1_zero]; exact p30
      · rw [ext_mulX1_succ, hu]
        have := F3 j; rw [p2z] at this; omega
    · apply ext_eq_iff.mpr
      intro k
      rw [ext_neg, ext_mulX0, hu]; omega
    · rintro u' ⟨_, _, e4⟩
      apply ext_eq_iff.mpr; intro j
      rw [hu, e4, ext_neg, ext_mulX0]; omega
  · rintro ⟨u, ⟨e2, e3, e4⟩, _⟩
    subst e2 e3 e4
    apply ext_eq_iff.mpr
    intro k
    rw [ext_cubic, ext_zero]
    rcases k with _ | _ | _ | j
    · rw [ext_mulX1_zero, ext_mulX1_zero, ext_zero]; omega
    · rw [ext_mulX1_succ, ext_mulX1_zero, ext_mulX1_succ, ext_mulX1_zero, ext_zero]; omega
    · rw [ext_mulX1_succ, ext_mulX1_succ, ext_mulX1_zero, ext_mulX1_succ, ext_mulX1_succ,
        ext_mulX1_zero, ext_zero]; omega
    · simp only [ext_mulX1_succ, ext_neg, ext_mulX0, ext_zero]; omega

end OMA.Aux354243

open OMA.S_mo_354243 in
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  have h320 : scrollDegreeGr25 = 320 := by decide
  refine ⟨OMA.test1, ?_, OMA.test3.2.2.2.2.2.2.2, OMA.test3.2.2.2.2.2.1,
    OMA.test3.2.2.2.2.2.2.1, OMA.test2, ?_, OMA.test3.1, OMA.test3.2.1, OMA.test3.2.2.1,
    OMA.test3.2.2.2.1, OMA.test3.2.2.2.2.1, ?_, ?_, ?_, ?_, OMA.Aux354243.deg1,
    OMA.Aux354243.gen⟩
  · intros; exact ⟨rfl, rfl⟩
  · intros; exact ⟨rfl, rfl⟩
  · intro d
    have e1 := d.scrollClass_eq
    have e2 := d.adjunction_eq
    have e3 := d.scrollRestrict_eq
    have e4 := d.incidentCount_eq
    have hf : fultonIncidentCount = 81 := by decide
    rw [h320] at e1
    omega
  · intro d1 d2
    have e1 := d1.scrollClass_eq
    have e2 := d1.adjunction_eq
    have e3 := d1.scrollRestrict_eq
    have e4 := d1.incidentCount_eq
    have f1 := d2.scrollClass_eq
    have f2 := d2.adjunction_eq
    have f3 := d2.scrollRestrict_eq
    have f4 := d2.incidentCount_eq
    rw [h320] at e1 f1
    omega
  · exact ⟨⟨80, -2, 82, 81, by rw [h320]; decide, by decide, by decide, by decide⟩, rfl⟩
  · intro x0 x1 h1 _ h3
    simp only [Int.mul_eq_zero, or_self] at h1 h3
    exact ⟨h1, h3⟩
