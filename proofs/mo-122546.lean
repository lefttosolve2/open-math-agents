import OMAStatements.S_mo_122546
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_122546.main := by
  let A : NFA Unit Unit := ⟨fun _ _ => Set.univ, Set.univ, Set.univ⟩
  let B : NFA Unit Bool := ⟨fun b _ => if b then ∅ else Set.univ, Set.univ, {true}⟩
  have hS : ∀ a : Unit, B.stepSet Set.univ a = Set.univ := by
    intro a
    ext b
    simp only [Set.mem_univ, iff_true]
    rw [NFA.mem_stepSet]
    exact ⟨false, Set.mem_univ _, by simp [B]⟩
  have hB : ∀ x : List Unit, B.evalFrom Set.univ x = Set.univ := by
    intro x
    induction x with
    | nil => rfl
    | cons a x ih => rw [NFA.evalFrom_cons, hS, ih]
  refine ⟨Unit, Unit, Bool, inferInstance, inferInstance, inferInstance, A, B, ?_, ?_⟩
  · intro x _
    rw [NFA.mem_accepts]
    refine ⟨true, rfl, ?_⟩
    have : B.start = Set.univ := rfl
    rw [this, hB]
    exact Set.mem_univ _
  · intro h
    obtain ⟨r, -, hr, hinf⟩ := h (fun _ => ()) ⟨fun _ => (), Set.mem_univ _, fun _ => Set.mem_univ _,
      fun N => ⟨N, le_refl N, Set.mem_univ _⟩⟩
    obtain ⟨n, -, hn⟩ := hinf 0
    have h1 := hr n
    have h2 : r n = true := hn
    simp [B, h2] at h1
