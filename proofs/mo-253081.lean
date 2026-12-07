import OMAStatements.S_mo_253081

open OMA.S_mo_253081

private def linePoint (t : ℂ) : Affine4 := ![1, 1, 0, t]

private lemma semistable_character_of_ne_zero {p : Affine4} (hp : p 0 ≠ 0) :
    Semistable character p := by
  refine ⟨1, Nat.one_pos, MvPolynomial.X 0, ?_, ?_⟩
  · simpa using hp
  · intro g q
    simp [act, torusCoords, character]

private lemma semistable_opposite_of_ne_zero {p : Affine4} (hp : p 1 ≠ 0) :
    Semistable oppositeCharacter p := by
  refine ⟨1, Nat.one_pos, MvPolynomial.X 1, ?_, ?_⟩
  · simpa using hp
  · intro g q
    simp [act, torusCoords, oppositeCharacter, character]

private lemma eval_line_poly (f : CoordinateRing) (t : ℂ) :
    Polynomial.eval t
      (MvPolynomial.eval₂ Polynomial.C
        (fun i : Fin 4 =>
          if i = 0 then (1 : Polynomial ℂ)
          else if i = 1 then (1 : Polynomial ℂ)
          else if i = 2 then (0 : Polynomial ℂ)
          else Polynomial.X) f)
      = MvPolynomial.eval (linePoint t) f := by
  classical
  induction f using MvPolynomial.induction_on
  · simp
  · rename_i p q hp hq
    simp [hp, hq]
  · rename_i p n hp
    fin_cases n <;> simp [hp, linePoint]

private lemma eval_line_zero_of_forall_ne_zero {f : CoordinateRing}
    (h : ∀ t : ℂ, t ≠ 0 → MvPolynomial.eval (linePoint t) f = 0) :
    MvPolynomial.eval (linePoint 0) f = 0 := by
  classical
  let P : Polynomial ℂ :=
    MvPolynomial.eval₂ Polynomial.C
      (fun i : Fin 4 =>
        if i = 0 then (1 : Polynomial ℂ)
        else if i = 1 then (1 : Polynomial ℂ)
        else if i = 2 then (0 : Polynomial ℂ)
        else Polynomial.X) f
  have hP_eval : ∀ t : ℂ, Polynomial.eval t P = MvPolynomial.eval (linePoint t) f := by
    intro t
    simpa [P] using eval_line_poly f t
  have hroot : ∀ t : ℂ, t ≠ 0 → P.IsRoot t := by
    intro t ht
    change Polynomial.eval t P = 0
    rw [hP_eval t]
    exact h t ht
  have hne : {t : ℂ | t ≠ 0}.Infinite := by
    have hsub : (Set.univ \ ({0} : Set ℂ)) ⊆ {t : ℂ | t ≠ 0} := by
      intro t ht
      simp only [Set.mem_diff, Set.mem_univ, Set.mem_singleton_iff, Set.mem_setOf_eq,
        true_and] at ht
      exact ht
    exact Set.Infinite.mono hsub (Set.infinite_univ.diff (Set.finite_singleton 0))
  have hinf : {t : ℂ | P.IsRoot t}.Infinite := by
    refine Set.Infinite.mono ?_ hne
    intro t ht
    exact hroot t ht
  have hPzero : P = 0 := by
    by_contra hne'
    exact hinf (Polynomial.finite_setOf_isRoot hne')
  have h0 : Polynomial.eval (0 : ℂ) P = 0 := by simp [hPzero]
  simpa [hP_eval 0] using h0

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_253081.main) := by
  intro hmain
  let p : Affine4 := ![1, 1, 0, 1]
  have hp0 : p 0 ≠ 0 := by simp [p]
  have hp1 : p 1 ≠ 0 := by simp [p]
  have hsem : Semistable character p := semistable_character_of_ne_zero hp0
  have hopp : Semistable oppositeCharacter p := semistable_opposite_of_ne_zero hp1
  have hclosed : ClosedOrbit p := hmain p hsem hopp
  rcases hclosed with ⟨I, hI⟩
  have hline_mem : ∀ c : ℂ, c ≠ 0 → linePoint c ∈ MvPolynomial.zeroLocus ℂ I := by
    intro c hc
    rw [← hI]
    refine ⟨(1, (Units.mk0 c hc)⁻¹), ?_⟩
    funext i
    fin_cases i <;> simp [act, torusCoords, linePoint, p, hc]
  have hvan : ∀ f ∈ I, MvPolynomial.eval (linePoint 0) f = 0 := by
    intro f hf
    apply eval_line_zero_of_forall_ne_zero
    intro c hc
    exact hline_mem c hc f hf
  have hmem0 : linePoint 0 ∈ MvPolynomial.zeroLocus ℂ I := by
    intro f hf
    exact hvan f hf
  have hmem_range : linePoint 0 ∈ Set.range (fun g : Torus => act g p) := by
    rw [hI]
    exact hmem0
  have hnot : linePoint 0 ∉ Set.range (fun g : Torus => act g p) := by
    rintro ⟨g, hg⟩
    have h3 := congrFun hg 3
    simp [act, torusCoords, linePoint, p] at h3
  exact hnot hmem_range
