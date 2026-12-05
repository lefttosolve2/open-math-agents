import OMAStatements.S_mo_149802
import Mathlib

/-!
Myhill-Nerode. (→) Words are related when they induce the same state transformation of the
finite automaton: a congruence of finite index (it injects into `σ → σ`) saturating `L`.
(←) The quotient by the congruence is the state set of a DFA reading letters by appending
them on the right; it reaches the class of `w` after reading `w`.
-/

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α L
  constructor
  · rintro ⟨σ, _, M, rfl⟩
    refine ⟨fun u v => ∀ s, M.evalFrom s u = M.evalFrom s v,
      ⟨fun _ _ => rfl, fun h s => (h s).symm, fun h1 h2 s => (h1 s).trans (h2 s)⟩, ?_, ?_, ?_⟩
    · intro x y u v h s
      simp only [DFA.evalFrom_of_append, h]
    · refine Finite.of_injective
        (fun q => Quot.lift (fun u s => M.evalFrom s u) (fun _ _ h => funext h) q) ?_
      intro a b hab
      induction a using Quot.ind
      induction b using Quot.ind
      exact Quot.sound (fun s => congrFun hab s)
    · intro u v h
      rw [DFA.mem_accepts, DFA.mem_accepts]
      show M.evalFrom M.start u ∈ M.accept ↔ M.evalFrom M.start v ∈ M.accept
      rw [h M.start]
  · rintro ⟨r, -, hc, hf, hs⟩
    let M : DFA α (Quot r) :=
      { step := fun q a => Quot.map (fun u => u ++ [a]) (fun u v h => hc [] [a] u v h) q
        start := Quot.mk r []
        accept := {q | Quot.lift (fun u => u ∈ L) (fun u v h => propext (hs u v h)) q} }
    refine ⟨Quot r, Fintype.ofFinite _, M, ?_⟩
    have key : ∀ w u, M.evalFrom (Quot.mk r u) w = Quot.mk r (u ++ w) := by
      intro w
      induction w with
      | nil => intro u; exact (congrArg (Quot.mk r) (List.append_nil u)).symm
      | cons a w ih =>
        intro u
        show M.evalFrom (Quot.mk r (u ++ [a])) w = _
        rw [ih, List.append_assoc, List.singleton_append]
    apply Set.ext
    intro w
    exact iff_of_eq (congrArg (Quot.lift (fun u => u ∈ L) (fun u v h => propext (hs u v h)))
      (key w []))
