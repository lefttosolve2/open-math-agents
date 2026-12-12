import OMAStatements.S_mo_354243
import Mathlib

namespace OMA.Sol354243
open OMA.S_mo_354243

def E {d : ℕ} (p : HomogPoly d) : ℕ → ℤ := fun i => if h : i < d + 1 then p ⟨i, h⟩ else 0

theorem E_inj {d : ℕ} {p q : HomogPoly d} : p = q ↔ E p = E q := by
  constructor
  · rintro rfl; rfl
  · intro h; funext k; have := congrFun h k.val; simpa [E, k.isLt] using this

theorem E_out {d : ℕ} (p : HomogPoly d) (i : ℕ) (h : d + 1 ≤ i) : E p i = 0 := by
  simp only [E]; rw [dif_neg (by omega)]

theorem E_X0 {d : ℕ} (p : HomogPoly d) : E (HomogPoly.mulX0 p) = E p := by
  funext i; simp only [E, HomogPoly.mulX0]; split_ifs <;> first | rfl | omega

theorem E_X1 {d : ℕ} (p : HomogPoly d) (i : ℕ) :
    E (HomogPoly.mulX1 p) i = if i = 0 then 0 else E p (i - 1) := by
  simp only [E, HomogPoly.mulX1]; split_ifs <;> first | rfl | omega

theorem E_add {d : ℕ} (p q : HomogPoly d) (i : ℕ) : E (HomogPoly.add p q) i = E p i + E q i := by
  simp only [E, HomogPoly.add]; split_ifs <;> simp

theorem E_sub {d : ℕ} (p q : HomogPoly d) (i : ℕ) : E (HomogPoly.sub p q) i = E p i - E q i := by
  simp only [E, HomogPoly.sub]; split_ifs <;> simp

theorem E_neg {d : ℕ} (p : HomogPoly d) (i : ℕ) : E (HomogPoly.neg p) i = - E p i := by
  simp only [E, HomogPoly.neg]; split_ifs <;> simp

theorem E_zero (d : ℕ) (i : ℕ) : E (HomogPoly.zero d) i = 0 := by
  simp only [E, HomogPoly.zero]; split_ifs <;> simp

def mkP (d : ℕ) (f : ℕ → ℤ) : HomogPoly d := fun j => f j.val

theorem E_mk {d : ℕ} (f : ℕ → ℤ) (i : ℕ) :
    E (mkP d f) i = if i < d + 1 then f i else 0 := by
  simp only [E, mkP]; split_ifs <;> rfl

theorem coef {d : ℕ} (p2 p3 p4 : HomogPoly d) (i : ℕ) :
    E (cubicPartialMap p2 p3 p4) i =
      E p2 i + (if i < 2 then 0 else E p3 (i - 2)) + (if i < 3 then 0 else E p4 (i - 3)) := by
  simp only [cubicPartialMap, E_add, E_X0, E_X1]
  rcases i with _ | _ | _ | i <;> simp

theorem coefEq {d : ℕ} (p2 p3 p4 : HomogPoly d) (h : cubicPartialMap p2 p3 p4 = HomogPoly.zero (d + 3)) :
    E p2 0 = 0 ∧ E p2 1 = 0 ∧ E p2 2 + E p3 0 = 0 ∧
      ∀ j, E p2 (j + 3) + E p3 (j + 1) + E p4 j = 0 := by
  have hE : ∀ i, E (cubicPartialMap p2 p3 p4) i = 0 := fun i => by rw [h, E_zero]
  refine ⟨?_, ?_, ?_, fun j => ?_⟩
  · have := hE 0; rw [coef] at this; simpa using this
  · have := hE 1; rw [coef] at this; simpa using this
  · have := hE 2; rw [coef] at this; simpa using this
  · have := hE (j + 3); rw [coef] at this
    simp only [show ¬ (j + 3 < 2) by omega, show ¬ (j + 3 < 3) by omega, if_false,
      show j + 3 - 2 = j + 1 by omega, show j + 3 - 3 = j by omega] at this
    exact this

end OMA.Sol354243

/-- Chow-ring parts: ring axioms by `ring` on coordinates, numerical identities by evaluation;
the K3 data is pinned down by its linear equations; the kernel of `(p₂,p₃,p₄) ↦ x₀³p₂ + x₀x₁²p₃ + x₁³p₄`
is computed coefficientwise after extending coefficient vectors by zero to `ℕ → ℤ`. -/
theorem OMA.solution : type_of% @OMA.S_mo_354243.main := by
  open OMA.S_mo_354243 OMA.Sol354243 in
  have h320 : scrollDegreeGr25 = 320 := by rfl
  have hF : fultonIncidentCount = 81 := by rfl
  refine ⟨fun x y z => ?_, ⟨by rfl, by rfl⟩, fun a b => by ring, by rfl, h320, fun a b c => ?_,
    ⟨by rfl, by rfl⟩, fun a b => ?_, by rfl, by rfl, by rfl, hF, fun d => ?_, fun d1 d2 => ?_,
    ⟨⟨80, -2, 82, 81, by rw [h320]; norm_num, by norm_num, by norm_num, by norm_num⟩, rfl⟩,
    fun x0 x1 h0 _ h1 => ⟨?_, ?_⟩, fun p2 p3 p4 => ?_, fun m p2 p3 p4 => ?_⟩
  · cases x; cases y; cases z
    simp only [Gr25Chow.mul, Gr25Chow.mulC1, Gr25Chow.mulC2, Gr25Chow.smul, Gr25Chow.sub,
      Gr25Chow.add, Gr25Chow.neg, Gr25Chow.zero, Gr25Chow.one, Gr25Chow.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · cases a; cases b; cases c
    simp only [IncidenceChow.mul, IncidenceChow.mulH, IncidenceChow.mulXi, IncidenceChow.smul,
      IncidenceChow.add, IncidenceChow.neg, IncidenceChow.zero, IncidenceChow.one,
      IncidenceChow.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring
  · cases a; cases b
    simp only [pullbackC0, LineChow.add, LineChow.mul, IncidenceChow.mul, IncidenceChow.mulH,
      IncidenceChow.mulXi, IncidenceChow.smul, IncidenceChow.add, LineChow.mk.injEq]
    constructor <;> (try constructor) <;> first | trivial | ring
  · have e1 := d.scrollClass_eq; have e2 := d.adjunction_eq
    have e3 := d.scrollRestrict_eq; have e4 := d.incidentCount_eq
    rw [h320] at e1; rw [hF]
    omega
  · have := d1.scrollClass_eq; have := d1.adjunction_eq
    have := d1.scrollRestrict_eq; have := d1.incidentCount_eq
    have := d2.scrollClass_eq; have := d2.adjunction_eq
    have := d2.scrollRestrict_eq; have := d2.incidentCount_eq
    omega
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by rw [pow_succ, pow_two]; exact h0)
  · exact pow_eq_zero_iff (n := 3) (by norm_num) |>.mp (by rw [pow_succ, pow_two]; exact h1)
  · constructor
    · intro h
      obtain ⟨a0, a1, a2, a3⟩ := coefEq p2 p3 p4 h
      have b3 := a3 0
      have b4 := a3 1
      rw [E_out p2 2 (by norm_num)] at a2
      rw [E_out p2 3 (by norm_num)] at b3
      rw [E_out p2 4 (by norm_num), E_out p3 2 (by norm_num)] at b4
      refine ⟨mkP 0 (fun j => -E p4 j), ⟨?_, ?_, ?_⟩, fun u' hu' => ?_⟩
      · rw [E_inj]; funext i; rw [E_zero]
        rcases i with _ | _ | i
        · exact a0
        · exact a1
        · exact E_out p2 _ (by omega)
      · rw [E_inj]; funext i; rw [E_X1, E_mk]
        rcases i with _ | _ | i
        · simp; linarith
        · simp; linarith
        · simp; exact E_out p3 _ (by omega)
      · rw [E_inj]; funext i; rw [E_neg, E_X0, E_mk]
        rcases i with _ | _ | i
        · simp
        · simp; linarith
        · simp; exact E_out p4 _ (by omega)
      · obtain ⟨_, _, h4⟩ := hu'
        rw [E_inj]; funext i
        have := congrFun (E_inj.mp h4) i
        rw [E_neg, E_X0] at this
        rw [E_mk]
        split_ifs with hi
        · linarith
        · exact E_out u' i (by omega)
    · rintro ⟨u, ⟨rfl, rfl, rfl⟩, -⟩
      rw [E_inj]; funext i; rw [coef, E_zero]
      rcases i with _ | _ | _ | i <;> simp [E_X1, E_X0, E_neg, E_zero]
      rw [if_neg (by omega)]; ring
  · constructor
    · intro h
      obtain ⟨a0, a1, a2, a3⟩ := coefEq p2 p3 p4 h
      have top : E p4 (m + 2) = 0 := by
        have := a3 (m + 2)
        rw [E_out p2 _ (by omega), E_out p3 _ (by omega)] at this; linarith
      refine ⟨(mkP (m + 1) (fun j => -E p4 j), mkP m (fun j => E p2 (j + 2))),
        ⟨?_, ?_, ?_⟩, fun uv' huv' => ?_⟩
      · rw [E_inj]; funext i; rw [E_X1, E_X1, E_mk]
        rcases i with _ | _ | i
        · simpa using a0
        · simpa using a1
        · simp only [show i + 1 + 1 ≠ 0 by omega, show i + 1 + 1 - 1 ≠ 0 by omega, if_false,
            show i + 1 + 1 - 1 - 1 = i by omega]
          split_ifs with hi
          · rfl
          · exact E_out p2 _ (by omega)
      · rw [E_inj]; funext i; rw [E_sub, E_X1, E_X0, E_X0, E_mk, E_mk]
        rcases i with _ | j
        · simp; linarith
        · have := a3 j
          simp only [show j + 1 ≠ 0 by omega, if_false, show j + 1 - 1 = j by omega]
          split_ifs with h1 h2 h2
          · linarith
          · rw [E_out p2 _ (by omega)] at this; linarith
          · omega
          · rw [E_out p2 _ (by omega)] at this
            rcases Nat.lt_or_ge (m + 2) j with h3 | h3
            · rw [E_out p4 _ (by omega)] at this; linarith
            · have : j = m + 2 := by omega
              subst this; linarith
      · rw [E_inj]; funext i; rw [E_neg, E_X0, E_mk]
        split_ifs with hi
        · ring
        · rcases Nat.lt_or_ge (m + 2) i with h3 | h3
          · rw [E_out p4 _ (by omega)]; ring
          · have : i = m + 2 := by omega
            subst this; rw [top]; ring
      · obtain ⟨u', v'⟩ := uv'
        obtain ⟨h2, _, h4⟩ := huv'
        refine Prod.ext ?_ ?_
        · show u' = _
          rw [E_inj]; funext i
          have := congrFun (E_inj.mp h4) i
          rw [E_neg, E_X0] at this
          rw [E_mk]
          split_ifs with hi
          · linarith
          · exact E_out u' i (by omega)
        · show v' = _
          rw [E_inj]; funext i
          have := congrFun (E_inj.mp h2) (i + 2)
          rw [E_X1, E_X1] at this
          simp only [show i + 2 ≠ 0 by omega, show i + 2 - 1 ≠ 0 by omega, if_false,
            show i + 2 - 1 - 1 = i by omega] at this
          rw [E_mk]
          split_ifs with hi
          · exact this.symm
          · exact E_out v' i (by omega)
    · rintro ⟨⟨u, v⟩, ⟨rfl, rfl, rfl⟩, -⟩
      rw [E_inj]; funext i; rw [coef, E_zero]
      rcases i with _ | _ | _ | i <;> simp [E_X1, E_X0, E_neg, E_sub]
      rw [if_neg (by omega)]; ring
