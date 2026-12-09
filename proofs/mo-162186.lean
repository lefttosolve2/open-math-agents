import OMAStatements.S_mo_162186
import Mathlib.Tactic.Linarith

namespace OMA.P162186

open RegularExpression OMA.S_mo_162186

theorem clauseNodes : ∀ (n : ℕ) (c : Fin n → Bool),
    regexNodes (clauseRegex c) ≤ 4 * n + 1 := by
  intro n
  induction n with
  | zero => intro c; simp [clauseRegex, ← one_def, regexNodes]
  | succ n ih =>
    intro c
    have hs : regexNodes (symbolRegex (c 0)) ≤ 3 := by
      unfold symbolRegex
      split_ifs <;> simp [regexNodes]
    have := ih (fun i : Fin n => c i.succ)
    simp only [clauseRegex, ← comp_def, regexNodes]
    omega

theorem dnfNodes {n : ℕ} : ∀ (cs : List (Fin n → Bool)),
    regexNodes (dnfRegex cs) ≤ cs.length * (4 * n + 2) + 1 := by
  intro cs
  induction cs with
  | nil => simp [dnfRegex, ← zero_def, regexNodes]
  | cons c cs ih =>
    have := clauseNodes n c
    simp only [dnfRegex, ← plus_def, regexNodes,
      List.length_cons]
    nlinarith

theorem symLang (b : Bool) (u : List Bool) :
    u ∈ (symbolRegex b).matches' ↔ ∃ x : Bool, u = [x] ∧ (b = true → x = true) := by
  have hs : ∀ a : Bool, u ∈ (char a : RegularExpression Bool).matches' ↔ u = [a] := fun a => by
    rw [matches'_char]; exact Iff.rfl
  cases b
  · simp only [symbolRegex, Bool.false_eq_true, ↓reduceIte, matches'_add,
      Language.mem_add, hs]
    constructor
    · rintro (h | h)
      · exact ⟨false, h, by simp⟩
      · exact ⟨true, h, by simp⟩
    · rintro ⟨x, rfl, -⟩; cases x <;> simp
  · simp only [symbolRegex, ↓reduceIte, hs]
    constructor
    · intro h; exact ⟨true, h, fun _ => rfl⟩
    · rintro ⟨x, rfl, hx⟩; simp_all

theorem clauseLang : ∀ (n : ℕ) (c : Fin n → Bool) (w : List Bool),
    w ∈ (clauseRegex c).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∀ i, c i = true → a i = true := by
  intro n
  induction n with
  | zero =>
    intro c w
    simp only [clauseRegex, matches'_epsilon, Language.mem_one]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, by simp, fun i => i.elim0⟩
    · rintro ⟨a, rfl, -⟩; simp
  | succ n ih =>
    intro c w
    simp only [clauseRegex, matches'_mul, Language.mem_mul, symLang, ih]
    constructor
    · rintro ⟨u, ⟨x, rfl, hx⟩, v, ⟨a, rfl, ha⟩, rfl⟩
      refine ⟨Fin.cons x a, by simp [List.ofFn_succ], fun i hi => ?_⟩
      cases i using Fin.cases with
      | zero => simpa using hx hi
      | succ i => simpa using ha i hi
    · rintro ⟨a, rfl, ha⟩
      refine ⟨[a 0], ⟨a 0, rfl, ha 0⟩, List.ofFn (fun i : Fin n => a i.succ),
        ⟨fun i => a i.succ, rfl, fun i hi => ha i.succ hi⟩, ?_⟩
      simp [List.ofFn_succ]

theorem dnfLang {n : ℕ} : ∀ (cs : List (Fin n → Bool)) (w : List Bool),
    w ∈ (dnfRegex cs).matches' ↔
      ∃ a : Fin n → Bool, w = List.ofFn a ∧ ∃ c ∈ cs, ∀ i, c i = true → a i = true := by
  intro cs
  induction cs with
  | nil =>
    intro w
    simp [dnfRegex, matches'_zero, Language.notMem_zero]
  | cons c cs ih =>
    intro w
    simp only [dnfRegex, matches'_add, Language.mem_add, clauseLang, ih, List.mem_cons,
      exists_eq_or_imp, and_or_left, exists_or]

end OMA.P162186

open OMA.P162186 in
theorem OMA.solution : type_of% @OMA.S_mo_162186.main := by
  intro n clauses
  refine ⟨dnfNodes clauses, fun word => ?_⟩
  rw [dnfLang]
  constructor
  · rintro ⟨a, rfl, h⟩
    exact ⟨a, ⟨rfl, h⟩, fun _ ha => List.ofFn_injective ha.1.symm⟩
  · rintro ⟨a, ⟨h₁, h₂⟩, -⟩
    exact ⟨a, h₁, h₂⟩
