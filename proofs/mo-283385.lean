import OMAStatements.S_mo_283385
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open OMA.S_mo_283385

private lemma build (ω : ℝ) (α : ℂ) (hα : α ≠ 0) (d : ℕ)
    (nz : ∀ j, j < d → C ω j ≠ 0) :
    ∃ a : ℕ → ℂ, a d = 1 ∧ (∀ j, d < j → a j = 0) ∧
      ∀ j, j < d → α * C ω j * a j = ((j : ℂ) + 1) * S ω (j+1) * a (j+1) := by
  induction d with
  | zero =>
    exact ⟨fun i => if i = 0 then 1 else 0, by simp,
      fun i hi => if_neg (by omega), fun i hi => by omega⟩
  | succ d ih =>
    obtain ⟨a, ha, tail, recu⟩ := ih (fun j hj => nz j (by omega))
    let c := ((d : ℂ) + 1) * S ω (d+1) / (α * C ω d)
    let b := fun j => if j = d+1 then (1 : ℂ) else c * a j
    refine ⟨b, by simp [b], ?_, ?_⟩
    · intro j hj
      simp [b, ne_of_gt hj, tail j (by omega)]
    · intro j hj
      by_cases e : j = d
      · subst j
        have hd := nz d (by omega)
        simp [b, ha, c]
        field_simp
      · have h := recu j (by omega)
        simp only [b, if_neg (show j ≠ d + 1 by omega),
          if_neg (show j+1 ≠ d+1 by omega)]
        linear_combination c * h

theorem OMA.solution : type_of% @OMA.S_mo_283385.main := by
  intro ω α N _ _ hα
  constructor
  · rintro ⟨a, b, hb, tail, ⟨k, hk⟩, bd⟩
    by_contra no
    have nz (j : ℕ) (hj : j ≤ N) : C ω j ≠ 0 := fun e => no ⟨j, hj, e⟩
    have bz (j : ℕ) : b j = 0 := by
      induction j with
      | zero => exact hb
      | succ j ih =>
        by_cases h : j+1 ≤ N
        · have hn : (j : ℂ) + 1 ≠ 0 := by
            exact_mod_cast (Nat.succ_ne_zero j)
          have he := (bd j).1
          have ho := (bd j).2
          unfold ray at he ho
          rw [ih] at he ho
          have vanish : ((j : ℂ) + 1) * C ω (j+1) * b (j+1) = 0 := by
            linear_combination he / 2 - ho / 2
          exact (mul_eq_zero.mp vanish).resolve_left (mul_ne_zero hn (nz _ h))
        · exact (tail _ (by omega)).2
    have desc (i : ℕ) : ∀ j, N < j + i → a j = 0 := by
      induction i with
      | zero => exact fun j hj => (tail j hj).1
      | succ i ih =>
        intro j hj
        by_cases h : j ≤ N
        · have e := (bd j).1
          simp only [ray, ih (j+1) (by omega), bz, mul_zero, add_zero, zero_add] at e
          exact (mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_left hα)).resolve_left (nz j h)
        · exact (tail _ (by omega)).1
    exact hk.elim (fun h => h (desc (N+1) k (by omega))) (fun h => h (bz k))
  · intro ex
    classical
    let d := Nat.find ex
    have hd : d ≤ N ∧ C ω d = 0 := Nat.find_spec ex
    obtain ⟨a, ha, tail, recu⟩ := build ω α hα d (fun j hj ej =>
      (Nat.find_min ex hj) ⟨le_trans hj.le hd.1, ej⟩)
    refine ⟨a, fun _ => 0, rfl, fun j hj => ⟨tail j (hd.1.trans_lt hj), rfl⟩,
      ⟨d, Or.inl (by rw [ha]; exact one_ne_zero)⟩, ?_⟩
    intro j
    have e : α * C ω j * a j = ((j : ℂ) + 1) * S ω (j+1) * a (j+1) := by
      rcases lt_trichotomy j d with hj | hj | hj
      · exact recu _ hj
      · rw [hj, hd.2, tail (d+1) (Nat.lt_succ_self d)]
        ring
      · rw [tail _ hj, tail _ (by omega)]
        ring
    constructor <;> unfold ray <;> linear_combination e


