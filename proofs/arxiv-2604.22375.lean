import OMAStatements.S_arxiv_2604_22375

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  classical
  intro G _ S _ _ hsurj
  let π : FreeMonoid S →* G := FreeMonoid.lift ((↑) : S → G)
  let value : List S → G := π ∘ FreeMonoid.ofList
  change Language.IsRegular {w | value w = 1} ↔ Finite G
  have hvalue : Function.Surjective value := hsurj.comp FreeMonoid.ofList.surjective
  have append (v w : List S) : value (v ++ w) = value v * value w := by
    simp only [value, Function.comp_apply, FreeMonoid.ofList_append, map_mul]
  constructor
  · rintro ⟨Q, hQ, M, hM⟩
    let : Fintype Q := hQ
    obtain ⟨word, hword⟩ := hvalue.hasRightInverse
    refine Finite.of_injective (fun g => M.eval (word g)) ?_
    intro g h hh
    have accepts (w : List S) : M.eval w ∈ M.accept ↔ value w = 1 := by
      change w ∈ M.accepts ↔ _
      rw [hM]
      rfl
    have hstates : M.eval (word g ++ word g⁻¹) = M.eval (word h ++ word g⁻¹) := by
      simp only [DFA.eval, DFA.evalFrom_of_append]
      exact congrArg (fun s => M.evalFrom s (word g⁻¹)) hh
    have hg : M.eval (word g ++ word g⁻¹) ∈ M.accept :=
      (accepts _).2 (by rw [append, hword g, hword g⁻¹, mul_inv_cancel])
    have heq := (accepts _).1 (hstates ▸ hg)
    rw [append, hword h, hword g⁻¹, mul_inv_eq_one] at heq
    exact heq.symm
  · intro hG
    let : Finite G := hG
    let M : DFA S G :=
      { step := fun g s => g * s.val
        start := 1
        accept := {1} }
    have eval (g : G) (w : List S) : M.evalFrom g w = g * value w := by
      induction w generalizing g with
      | nil => change g = g * 1; simp
      | cons s w ih =>
        rw [DFA.evalFrom_cons, ih]
        change (g * s.val) * value w = g * value ([s] ++ w)
        rw [append]
        have hs : value [s] = s.val := FreeMonoid.lift_eval_of _ _
        rw [hs, mul_assoc]
    refine ⟨G, Fintype.ofFinite G, M, ?_⟩
    ext w
    change M.evalFrom 1 w ∈ ({1} : Set G) ↔ value w = 1
    rw [eval, one_mul, Set.mem_singleton_iff]
