import OMAStatements.S_mo_149802
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_149802.main := by
  intro α L
  constructor
  · rintro ⟨σ, hσ, M, rfl⟩
    have : Finite σ := Finite.of_fintype σ
    refine ⟨fun u v => ∀ s : σ, M.evalFrom s u = M.evalFrom s v,
      ⟨fun _ _ => rfl, fun h s => (h s).symm, fun h1 h2 s => (h1 s).trans (h2 s)⟩, ?_, ?_, ?_⟩
    · intro x y u v h s
      rw [DFA.evalFrom_of_append, DFA.evalFrom_of_append, DFA.evalFrom_of_append,
        DFA.evalFrom_of_append, h]
    · have hinj : Function.Injective
          (Quot.lift (fun (u : List α) (s : σ) => M.evalFrom s u) (fun u v h => funext h) :
            Quot (fun u v : List α => ∀ s : σ, M.evalFrom s u = M.evalFrom s v) → (σ → σ)) := by
        rintro ⟨u⟩ ⟨v⟩ h
        exact Quot.sound (fun s => congrFun h s)
      exact Finite.of_injective _ hinj
    · intro u v h
      rw [DFA.mem_accepts, DFA.mem_accepts]
      unfold DFA.eval
      rw [h]
  · rintro ⟨r, hr, hcong, hfin, hsat⟩
    have := hfin
    let M : DFA α (Quot r) :=
      { step := fun q a => Quot.lift (fun u => Quot.mk r (u ++ [a]))
          (fun u v h => Quot.sound (by simpa using hcong [] [a] u v h)) q
        start := Quot.mk r []
        accept := {q | ∃ u, u ∈ L ∧ Quot.mk r u = q} }
    have key : ∀ (w u : List α), M.evalFrom (Quot.mk r u) w = Quot.mk r (u ++ w) := by
      intro w
      induction w with
      | nil => intro u; simp
      | cons a w ih =>
        intro u
        rw [DFA.evalFrom_cons]
        have hstep : M.step (Quot.mk r u) a = Quot.mk r (u ++ [a]) := rfl
        rw [hstep, ih]
        simp
    refine ⟨Quot r, Fintype.ofFinite _, M, ?_⟩
    ext w
    rw [DFA.mem_accepts]
    have h1 : M.eval w = Quot.mk r w := by
      have h2 := key w []
      rw [List.nil_append] at h2
      exact h2
    rw [h1]
    constructor
    · rintro ⟨u, hu, huw⟩
      have h3 := hr.eqvGen_iff.1 (Quot.eqvGen_exact huw)
      exact (hsat u w h3).1 hu
    · intro hw
      exact ⟨w, hw, rfl⟩
