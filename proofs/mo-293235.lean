import OMAStatements.S_mo_293235
import Mathlib

-- Problem: mo-293235
-- Upstream: https://mathoverflow.net/questions/293235
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_293235
open OMA.S_mo_293235

theorem foldl_sum {R α : Type} [CommRing R] (g : α → R) :
    ∀ (l : List α) (acc : R), l.foldl (fun acc j => acc + g j) acc = acc + (l.map g).sum := by
  intro l
  induction l with
  | nil => intro acc; simp
  | cons x l ih => intro acc; simp [ih, add_assoc]

theorem det_lower {R : Type} [CommRing R] : ∀ (k : Nat) (M : Fin k → Fin k → R),
    (∀ i j : Fin k, i.1 < j.1 → M i j = 0) → matDet M = ∏ i : Fin k, M i i := by
  intro k
  induction k with
  | zero => intro M _; simp [matDet]
  | succ k ih =>
    intro M hM
    rw [matDet, foldl_sum, List.finRange_succ, List.map_cons, List.sum_cons, List.map_map]
    have hz : ((List.finRange k).map
        ((fun j : Fin (k + 1) => altSign (R := R) j.1 * M ⟨0, Nat.zero_lt_succ k⟩ j *
          matDet (deleteRow0Col j M)) ∘ Fin.succ)).sum = 0 := by
      apply List.sum_eq_zero
      intro x hx
      rw [List.mem_map] at hx
      obtain ⟨j, _, rfl⟩ := hx
      have : M 0 j.succ = 0 := hM _ _ (by simp)
      simp [this]
    rw [hz, ih (deleteRow0Col 0 M), Fin.prod_univ_succ]
    · have e : ∀ i : Fin k, deleteRow0Col 0 M i i = M i.succ i.succ := by
        intro i
        simp [deleteRow0Col]
        rfl
      simp only [e]
      simp [altSign]
    · intro i j hij
      have e : deleteRow0Col 0 M i j = M i.succ j.succ := by
        simp [deleteRow0Col]
        rfl
      rw [e]
      exact hM _ _ (by simpa using hij)

theorem prod_range {R : Type} [CommRing R] (u : R) (a : Nat) : ∀ n : Nat,
    ∏ i ∈ Finset.range n, (if i ≤ a then (1 : R) else u) = u ^ (n - (a + 1)) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.prod_range_succ, ih]
    by_cases h : n ≤ a
    · have e1 : n - (a + 1) = 0 := by omega
      have e2 : n + 1 - (a + 1) = 0 := by omega
      simp [h, e1, e2]
    · have e2 : n + 1 - (a + 1) = (n - (a + 1)) + 1 := by omega
      simp [h, e2, pow_succ]

end OMA.Aux_mo_293235

theorem OMA.solution : type_of% @OMA.S_mo_293235.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro kY m d
    simp only [OMA.S_mo_293235.prodCanonClass, OMA.S_mo_293235.pullbackCanonClass,
      OMA.S_mo_293235.hypersurfaceCanonDeg, Prod.mk.injEq, true_and]
    refine ⟨by omega, fun h => ⟨by omega, by omega⟩⟩
  · intro R _ a b
    refine ⟨?_, ?_, ?_⟩
    · intro v1 v2 h
      funext i
      have := congrFun h ⟨i.1, by omega⟩
      simpa [OMA.S_mo_293235.prodDiffPullback] using this
    · intro u
      refine ⟨fun i => if h : a ≤ i.1 then u ⟨i.1 - a, by omega⟩ else 0, ?_⟩
      funext j
      simp [OMA.S_mo_293235.prodDiffRelProj]
    · intro w
      constructor
      · intro h
        refine ⟨fun i => w ⟨i.1, by omega⟩, ?_⟩
        funext i
        by_cases hi : i.1 < a
        · simp [OMA.S_mo_293235.prodDiffPullback, hi]
        · have := congrFun h ⟨i.1 - a, by omega⟩
          simp only [OMA.S_mo_293235.prodDiffRelProj] at this
          have e : (⟨a + (i.1 - a), by omega⟩ : Fin (a + b)) = i := by
            apply Fin.ext; simp; omega
          rw [e] at this
          simp [OMA.S_mo_293235.prodDiffPullback, hi, this]
      · rintro ⟨v, rfl⟩
        funext j
        simp [OMA.S_mo_293235.prodDiffRelProj, OMA.S_mo_293235.prodDiffPullback]
  · intro R _ m x hR ⟨i, hi⟩
    refine ⟨i, fun h => hi ?_⟩
    simp only [OMA.S_mo_293235.fermatGrad, Nat.add_sub_cancel] at h
    have := hR (x i) h
    exact this
  · intro R _ a b c d
    simp [OMA.S_mo_293235.matDet, List.finRange_succ, OMA.S_mo_293235.altSign,
      OMA.S_mo_293235.deleteRow0Col]
    ring
  · intro R _ n c u t hc hcn
    refine ⟨?_, by omega⟩
    rw [OMA.Aux_mo_293235.det_lower]
    · have e : ∀ i : Fin n, OMA.S_mo_293235.blowupChartJac n c u t i i =
          (fun k : Nat => if k ≤ n - c then (1 : R) else u) i.1 := by
        intro i
        simp [OMA.S_mo_293235.blowupChartJac]
      simp only [e]
      rw [Fin.prod_univ_eq_prod_range (fun k : Nat => if k ≤ n - c then (1 : R) else u) n,
        OMA.Aux_mo_293235.prod_range]
      congr 1
      omega
    · intro i j hij
      simp only [OMA.S_mo_293235.blowupChartJac]
      split_ifs with h1 h2 h3 h4
      · omega
      · rfl
      · omega
      · omega
      · rfl
  · intro R _ k h10 hk
    simp only [OMA.S_mo_293235.powerMapDeriv]
    constructor
    · intro h
      by_contra hk1
      apply h
      have : k - 1 ≠ 0 := by omega
      simp [this]
    · rintro rfl
      simpa using h10
  · intro g1 g2 d ramDeg hd
    simp only [OMA.S_mo_293235.riemannHurwitz]
    have hd' : (1 : Int) ≤ d := by exact_mod_cast hd
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro _ h
      have : 2 * (g1 : Int) - 2 = -2 * d := by rw [h]; push_cast; ring
      omega
    · intro _
      constructor
      · intro h
        have : 2 * (g1 : Int) - 2 = 0 := by rw [h]; push_cast; ring
        omega
      · rintro rfl
        push_cast; ring
    · intro hg h
      obtain ⟨e, rfl⟩ : ∃ e, g2 = e + 2 := ⟨g2 - 2, by omega⟩
      have h1 : g1 = d * (e + 2 - 1) + 1 := by
        have : (g1 : Int) = d * (e + 1) + 1 := by push_cast at h; linarith
        have e2 : e + 2 - 1 = e + 1 := by omega
        rw [e2]
        exact_mod_cast this
      have e2 : e + 2 - 1 = e + 1 := by omega
      rw [e2] at h1
      have h2 : e + 1 ≤ d * (e + 1) := Nat.le_mul_of_pos_left _ hd
      refine ⟨by rw [e2]; exact h1, by omega, ?_⟩
      constructor
      · intro h3
        have : d * (e + 1) = 1 * (e + 1) := by omega
        exact Nat.eq_of_mul_eq_mul_right (by omega) this
      · rintro rfl
        omega
    · intro hr h
      have : (1 : Int) ≤ ramDeg := by exact_mod_cast hr
      linarith
  · intro m g d
    simp only [OMA.S_mo_293235.projSpaceCanonDeg, OMA.S_mo_293235.curveCanonDeg,
      OMA.S_mo_293235.hypersurfaceCanonDeg]
    refine ⟨fun _ => by omega, by omega, fun _ => by omega⟩
