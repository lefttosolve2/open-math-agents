import OMAStatements.S_arxiv_2604_22375

theorem OMA.solution : type_of% @OMA.S_arxiv_2604_22375.main := by
  intro G _ S _ _ hgen
  let φ : FreeMonoid S →* G := FreeMonoid.lift ((↑) : S → G)
  let prod (w : List S) := φ (FreeMonoid.ofList w)
  have happ (u v : List S) : prod (u ++ v) = prod u * prod v := by
    change φ (FreeMonoid.ofList u * FreeMonoid.ofList v) = _
    exact map_mul φ _ _
  have hsurj : Function.Surjective prod := by
    intro g
    obtain ⟨w,hw⟩ := hgen g
    refine ⟨w.toList,?_⟩
    change φ (FreeMonoid.ofList w.toList) = g
    rwa [FreeMonoid.ofList_toList]
  constructor
  · rintro ⟨σ,_,M,hM⟩
    have hsep (u v : List S) (he : M.eval u = M.eval v) : prod u = prod v := by
      obtain ⟨w,hw⟩ := hsurj (prod u)⁻¹
      have hu : u ++ w ∈ M.accepts := by
        rw [hM]
        change prod (u ++ w) = 1
        simp [happ,hw]
      have hv : v ++ w ∈ M.accepts := by
        change M.evalFrom M.start (v ++ w) ∈ M.accept
        change M.evalFrom M.start (u ++ w) ∈ M.accept at hu
        rw [DFA.evalFrom_of_append, ← show M.evalFrom M.start u = M.evalFrom M.start v from he,
          ← DFA.evalFrom_of_append]
        exact hu
      rw [hM] at hv
      change prod (v ++ w) = 1 at hv
      rw [happ,hw] at hv
      exact (eq_of_mul_inv_eq_one hv).symm
    let rep (g : G) := (hsurj g).choose
    have hrep (g : G) := (hsurj g).choose_spec
    exact Finite.of_injective (fun g => M.eval (rep g))
      (fun {g g'} h => (hrep g).symm.trans ((hsep _ _ h).trans (hrep g')))
  · intro h
    let M : DFA S G := {
      step := fun g a => g * (a : G)
      start := 1
      accept := {1}}
    have he (g : G) (w : List S) : M.evalFrom g w = g * prod w := by
      induction w generalizing g with
      | nil => simp [prod,φ]
      | cons a w ih =>
        rw [DFA.evalFrom_cons,ih]
        have haf : prod [a] = (a : G) := by simp [prod,φ]
        change g * (a : G) * prod w = g * prod ([a] ++ w)
        rw [happ, haf, mul_assoc]
    refine ⟨G, Fintype.ofFinite G, M, ?_⟩
    ext w
    change M.evalFrom (1 : G) w ∈ ({1} : Set G) ↔ prod w = 1
    rw [he, one_mul, Set.mem_singleton_iff]
