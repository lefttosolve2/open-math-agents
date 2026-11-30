import OMAStatements.S_arxiv_2609_28556

namespace OMA.P_arxiv_2609_28556

open OMA.S_arxiv_2609_28556

/-- Abstract core: a 4-cycle `w` with at most one vertex on the side `S`, in a graph whose
vertices off `S` have at most one neighbour off `S`, cannot exist. -/
theorem core {V : Type} (G : SimpleGraph V) (S : V → Prop) (w : Fin 4 → V)
    (hinj : Function.Injective w)
    (h1 : ∀ i j, S (w i) → S (w j) → i = j)
    (h2 : ∀ u v v', ¬ S u → ¬ S v → ¬ S v' → G.Adj u v → G.Adj u v' → v = v')
    (hc : ∀ i, G.Adj (w i) (w (i + 1))) : False := by
  have key : ∃ i, ¬ S (w i) ∧ ¬ S (w (i + 1)) ∧ ¬ S (w (i + 3)) := by
    by_cases h : ∃ j, S (w j)
    · obtain ⟨j, hj⟩ := h
      refine ⟨j + 2, fun h' => ?_, fun h' => ?_, fun h' => ?_⟩
      · exact (by decide : ∀ j : Fin 4, j + 2 ≠ j) j (h1 _ _ h' hj)
      · exact (by decide : ∀ j : Fin 4, j + 2 + 1 ≠ j) j (h1 _ _ h' hj)
      · exact (by decide : ∀ j : Fin 4, j + 2 + 3 ≠ j) j (h1 _ _ h' hj)
    · exact ⟨0, fun h' => h ⟨_, h'⟩, fun h' => h ⟨_, h'⟩, fun h' => h ⟨_, h'⟩⟩
  obtain ⟨i, hi, hi1, hi3⟩ := key
  have e : i + 3 + 1 = i := (by decide : ∀ i : Fin 4, i + 3 + 1 = i) i
  have a3 : G.Adj (w i) (w (i + 3)) := by
    have := (hc (i + 3)).symm
    rwa [e] at this
  exact (by decide : ∀ i : Fin 4, i + 1 ≠ i + 3) i (hinj (h2 _ _ _ hi hi1 hi3 (hc i) a3))

theorem wadj (i : Fin 4) : wheelFive.Adj (some i) (some (i + 1)) := by
  refine ⟨?_, Or.inl rfl⟩
  intro h
  exact (by decide : ∀ i : Fin 4, i ≠ i + 1) i (Option.some.inj h)

theorem hadj (i : Fin 4) : wheelFive.Adj none (some i) :=
  ⟨by simp, Or.inl trivial⟩

end OMA.P_arxiv_2609_28556

open OMA.S_arxiv_2609_28556 OMA.P_arxiv_2609_28556 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2609_28556.main := by
  intro a b _ MA MB hA hB ⟨f⟩
  have hinj : Function.Injective fun i : Fin 4 => f (some i) :=
    fun i j h => Option.some.inj (f.injective h)
  have hc : ∀ i : Fin 4, (bipartitePlus MA MB).Adj (f (some i)) (f (some (i + 1))) :=
    fun i => f.toHom.map_adj (wadj i)
  have hh : ∀ i : Fin 4, (bipartitePlus MA MB).Adj (f none) (f (some i)) :=
    fun i => f.toHom.map_adj (hadj i)
  rcases hx : f none with x | x
  · refine core (bipartitePlus MA MB) (fun v => v.isLeft) (fun i => f (some i)) hinj ?_ ?_ hc
    · intro i j hi hj
      have ai := hh i
      have aj := hh j
      rw [hx] at ai aj
      rcases hi' : f (some i) with y | y
      · rcases hj' : f (some j) with z | z
        · rw [hi'] at ai
          rw [hj'] at aj
          simp [bipartitePlus] at ai aj
          have := hA _ _ _ ai aj
          subst this
          exact hinj (hi'.trans hj'.symm)
        · simp [hj'] at hj
      · simp [hi'] at hi
    · intro u v v' hu hv hv' huv huv'
      rcases u with u | u
      · simp at hu
      rcases v with v | v
      · simp at hv
      rcases v' with v' | v'
      · simp at hv'
      simp [bipartitePlus] at huv huv'
      rw [hB _ _ _ huv huv']
  · refine core (bipartitePlus MA MB) (fun v => v.isRight) (fun i => f (some i)) hinj ?_ ?_ hc
    · intro i j hi hj
      have ai := hh i
      have aj := hh j
      rw [hx] at ai aj
      rcases hi' : f (some i) with y | y
      · simp [hi'] at hi
      · rcases hj' : f (some j) with z | z
        · simp [hj'] at hj
        · rw [hi'] at ai
          rw [hj'] at aj
          simp [bipartitePlus] at ai aj
          have := hB _ _ _ ai aj
          subst this
          exact hinj (hi'.trans hj'.symm)
    · intro u v v' hu hv hv' huv huv'
      rcases u with u | u
      swap
      · simp at hu
      rcases v with v | v
      swap
      · simp at hv
      rcases v' with v' | v'
      swap
      · simp at hv'
      simp [bipartitePlus] at huv huv'
      rw [hA _ _ _ huv huv']
