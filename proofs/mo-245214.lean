import OMAStatements.S_mo_245214
import Mathlib

-- Counterexample idea from https://mathoverflow.net/questions/245214:
-- a deterministic ergodic system (swap on Fin 2) where v_k reveals the point
-- through X_1, then picks a time that lands outside A = {0}.

open MeasureTheory

namespace MO245214

def sw (ω : Fin 2) : Fin 2 := 1 - ω

lemma sw0 : sw 0 = 1 := by decide
lemma sw1 : sw 1 = 0 := by decide
lemma sw_inj : ∀ a b : Fin 2, sw a = sw b → a = b := by decide
lemma sw2 : ∀ ω : Fin 2, sw^[2] ω = ω := by decide

lemma it_even (k : ℕ) (ω : Fin 2) : sw^[2 * k] ω = ω := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e : 2 * (k + 1) = 2 * k + 2 := by ring
    rw [e, Function.iterate_add_apply, sw2, ih]

noncomputable def P : Measure (Fin 2) :=
  (2⁻¹ : ENNReal) • (Measure.dirac 0 + Measure.dirac 1)

lemma P_apply (s : Set (Fin 2)) :
    P s = 2⁻¹ * (s.indicator (1 : Fin 2 → ENNReal) 0 + s.indicator 1 1) := by
  have hs : MeasurableSet s := MeasurableSet.of_discrete
  rw [P, Measure.smul_apply, Measure.add_apply, Measure.dirac_apply' _ hs,
    Measure.dirac_apply' _ hs, smul_eq_mul]

instance : IsProbabilityMeasure P := ⟨by
  rw [P_apply]
  simp only [Set.indicator_univ, Pi.one_apply]
  rw [one_add_one_eq_two]
  exact ENNReal.inv_mul_cancel (by simp) (by simp)⟩

lemma mp : MeasurePreserving sw P P := by
  refine ⟨Measurable.of_discrete, ?_⟩
  refine Measure.ext fun s hs => ?_
  rw [Measure.map_apply Measurable.of_discrete hs, P_apply, P_apply]
  by_cases h0 : (0 : Fin 2) ∈ s <;> by_cases h1 : (1 : Fin 2) ∈ s <;>
    simp [Set.indicator_apply, Set.mem_preimage, sw0, sw1, h0, h1]

lemma inv_cases (s : Set (Fin 2)) (hinv : sw ⁻¹' s = s) : s = ∅ ∨ s = Set.univ := by
  have e0 : (0 : Fin 2) ∈ s ↔ (1 : Fin 2) ∈ s := by
    have := Set.ext_iff.mp hinv 0
    rw [Set.mem_preimage, sw0] at this
    exact this.symm
  by_cases h0 : (0 : Fin 2) ∈ s
  · right
    exact Set.eq_univ_iff_forall.mpr (Fin.forall_fin_two.mpr ⟨h0, e0.mp h0⟩)
  · left
    have hx' : ∀ x : Fin 2, x ∉ s :=
      Fin.forall_fin_two.mpr ⟨h0, fun h1 => h0 (e0.mpr h1)⟩
    exact Set.ext fun x => ⟨fun hx => absurd hx (hx' x), fun hx => by simp at hx⟩

lemma erg : Ergodic sw P := by
  refine ⟨mp, ?_⟩
  constructor
  intro s hs hinv
  rcases inv_cases s hinv with rfl | rfl
  · first
      | exact Or.inl Filter.EventuallyEq.rfl
      | exact Filter.EventuallyConst.const _
      | (simp; done)
  · first
      | exact Or.inr Filter.EventuallyEq.rfl
      | exact Filter.EventuallyConst.const _
      | (simp; done)

def X (k : ℕ) (ω : Fin 2) : Fin 2 := sw^[k] ω

def v (k : ℕ) (ω : Fin 2) : ℕ := 2 * (k + 1) + (ω.val + 1)

lemma base : ∀ ω : Fin 2, sw^[ω.val + 1] ω = 1 := by decide

lemma key (k : ℕ) (ω : Fin 2) : sw^[v k ω] ω = 1 := by
  unfold v
  rw [Function.iterate_add_apply, it_even]
  exact base ω

lemma hset (k : ℕ) : {ω : Fin 2 | sw^[v k ω] ω ∈ ({0} : Set (Fin 2))} = ∅ := by
  ext ω
  first
    | (simp [key]; done)
    | (simp [key]; decide)

theorem disproof_aux : ¬ (type_of% @OMA.S_mo_245214.main) := by
  intro h
  have hbad := h (Fin 2) P sw (Fin 2) X v {0} erg
    (fun k => Measurable.of_discrete)
    (fun k ω => rfl)
    (fun k => Measurable.of_discrete)
    (fun k ω => by unfold v; omega)
    (fun k ω => by unfold v; omega)
    (by
      intro k ω ω' hh
      have h1 := hh 1 le_rfl (by unfold v; omega)
      have h2 : sw ω = sw ω' := h1
      have h3 : ω = ω' := sw_inj _ _ h2
      subst h3
      rfl)
    MeasurableSet.of_discrete
    (by
      rw [P_apply]
      simp [Set.indicator_apply])
  simp only [hset, measure_empty] at hbad
  simp at hbad

end MO245214

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_245214.main) := MO245214.disproof_aux
