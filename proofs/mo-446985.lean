import OMAStatements.S_mo_446985
import Mathlib

open OMA.S_mo_446985

theorem OMA.P446985.run_add (ord c : List ℕ) (a b : ℕ) :
    run ord c (a + b) = (run ord c a).bind (fun d => run ord d b) := by
  induction b with
  | zero => cases run ord c a <;> rfl
  | succ b ih =>
    rw [← Nat.add_assoc]
    show (run ord c (a + b)).bind (next ord) = _
    rw [ih, Option.bind_assoc]
    rfl

theorem OMA.P446985.periodic (ord c : List ℕ) (p : ℕ) (h : run ord c p = some c) :
    ∀ q r : ℕ, run ord c (p * q + r) = run ord c r := by
  intro q
  induction q with
  | zero => intro r; simp
  | succ q ih =>
    intro r
    have : p * (q + 1) + r = p + (p * q + r) := by ring
    rw [this, OMA.P446985.run_add, h, Option.bind_some, ih]

theorem OMA.P446985.pmm_of_period (ord c : List ℕ) (p : ℕ) (hp : 0 < p)
    (h : run ord c p = some c) (hall : ∀ t < p, (run ord c t).isSome) : IsPMM ord c := by
  intro t
  have e := OMA.P446985.periodic ord c p h (t / p) (t % p)
  rw [Nat.div_add_mod] at e
  rw [e]
  exact hall _ (Nat.mod_lt _ hp)

theorem OMA.solution : type_of% @OMA.S_mo_446985.main := by
  intro M hM
  simp only [Finset.mem_insert, Finset.mem_singleton] at hM
  rcases hM with rfl | rfl | rfl | rfl
  · refine ⟨[1, 2], [1, 1], by decide +kernel, rfl, ?_⟩
    exact OMA.P446985.pmm_of_period _ _ 2 (by norm_num) (by decide +kernel) (by decide +kernel)
  · refine ⟨[3, 1, 2, 4], [1, 0, 0, 4], by decide +kernel, rfl, ?_⟩
    exact OMA.P446985.pmm_of_period _ _ 6 (by norm_num) (by decide +kernel) (by decide +kernel)
  · refine ⟨[1, 4, 3, 2, 5, 6], [0, 4, 3, 0, 1, 3], by decide +kernel, rfl, ?_⟩
    exact OMA.P446985.pmm_of_period _ _ 8 (by norm_num) (by decide +kernel) (by decide +kernel)
  · refine ⟨[1, 6, 8, 7, 5, 2, 3, 4], [0, 0, 2, 6, 3, 2, 2, 2], by decide +kernel, rfl, ?_⟩
    exact OMA.P446985.pmm_of_period _ _ 24 (by norm_num) (by decide +kernel) (by decide +kernel)
