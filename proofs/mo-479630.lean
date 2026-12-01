import OMAStatements.S_mo_479630
import Mathlib

/-!
(1) and (2) follow directly from the definition of `box` as an infimum over later indices.
(3): if `f` worked, the upward-closed set `{⊤}` forces `f ⊤ = ⊤`; the non-upward-closed set
of finite indices forces some finite `i` with `f i = ⊤`; then `{i, ⊤}` is closed under `f` but
not upward closed.
-/

open OMA.S_mo_479630

theorem mo479630_part1 {I : Type*} [PartialOrder I] {D : Type*} [CompleteLattice D] (a : I → D) :
    Monotone a ↔ a ≤ box a := by
  constructor
  · intro h i
    show a i ≤ ⨅ j : {j : I // i < j}, a j.1
    exact le_iInf fun j => h (le_of_lt j.2)
  · intro h i j hij
    rcases hij.lt_or_eq with hlt | heq
    · exact (h i).trans (iInf_le (fun k : {k : I // i < k} => a k.1) ⟨j, hlt⟩)
    · rw [heq]

theorem mo479630_part2 {D : Type*} [CompleteLattice D] (a : ℕ → D) (h : Monotone a) :
    box a = fun n => a (n + 1) := by
  funext n
  apply le_antisymm
  · exact iInf_le (fun k : {k : ℕ // n < k} => a k.1) ⟨n + 1, Nat.lt_succ_self n⟩
  · exact le_iInf fun j => h (Nat.succ_le_of_lt j.2)

theorem mo479630_part3 :
    ¬ ∃ f : WithTop ℕ → WithTop ℕ,
        ∀ a : WithTop ℕ → Bool, Monotone a ↔ ∀ i, a i ≤ a (f i) := by
  rintro ⟨f, hf⟩
  have h1 : f ⊤ = ⊤ := by
    have hm : Monotone (fun x : WithTop ℕ => decide (x = ⊤)) := by
      intro x y hxy
      by_cases hx : x = ⊤
      · subst hx
        have : y = ⊤ := top_le_iff.mp hxy
        simp [this]
      · simp [hx]
    have := (hf _).1 hm ⊤
    simpa [Bool.le_iff_imp] using this
  obtain ⟨i, hi⟩ : ∃ i, i ≠ ⊤ ∧ f i = ⊤ := by
    by_contra hcon
    push_neg at hcon
    have hall : ∀ i, (fun x : WithTop ℕ => decide (x ≠ ⊤)) i ≤
        (fun x : WithTop ℕ => decide (x ≠ ⊤)) (f i) := by
      intro i
      by_cases hi : i = ⊤
      · simp [hi, Bool.le_iff_imp]
      · simp [hi, hcon i hi, Bool.le_iff_imp]
    have hm := (hf _).2 hall
    have := hm (le_top : ((0 : ℕ) : WithTop ℕ) ≤ ⊤)
    simp [Bool.le_iff_imp] at this
  obtain ⟨hi1, hi2⟩ := hi
  have hall : ∀ j, (fun x : WithTop ℕ => decide (x = i ∨ x = ⊤)) j ≤
      (fun x : WithTop ℕ => decide (x = i ∨ x = ⊤)) (f j) := by
    intro j
    by_cases hj : j = i
    · subst hj; beta_reduce; rw [hi2]; simp [Bool.le_iff_imp]
    · by_cases hj2 : j = ⊤
      · subst hj2; beta_reduce; rw [h1]
      · simp [hj, hj2]
  have hm := (hf _).2 hall
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp hi1
  have hle : i ≤ WithTop.some (n + 1) := by
    rw [← hn]; exact WithTop.coe_le_coe.mpr (Nat.le_succ n)
  have hne : WithTop.some (n + 1) ≠ i := by
    rw [← hn]; exact fun h => Nat.succ_ne_self n (Option.some.inj h)
  have hnt : WithTop.some (n + 1) ≠ ⊤ := WithTop.coe_ne_top
  have := hm hle
  simp only [Bool.le_iff_imp, decide_eq_true_eq] at this
  rcases this (Or.inl trivial) with h | h
  · exact hne h
  · exact hnt h

theorem OMA.solution : type_of% @OMA.S_mo_479630.main := by
  refine ⟨fun l D _ a => mo479630_part1 a, fun D _ a h => mo479630_part2 a h, mo479630_part3⟩
