import OMAStatements.S_mo_210042

open Polynomial Set

theorem OMA.solution : type_of% @OMA.S_mo_210042.main := by
  intro k _
  dsimp only
  let Z : Set (PrimeSpectrum k[X]) := {p | X ∈ p.asIdeal}
  have eq : {p : PrimeSpectrum k[X] | Function.Surjective
      (fun f : p.asIdeal.ResidueField[X] =>
        (C (algebraMap k[X] p.asIdeal.ResidueField X) * X - 1) * f)} = Z := by
    ext p
    let a := algebraMap k[X] p.asIdeal.ResidueField X
    change Function.Surjective (fun f : p.asIdeal.ResidueField[X] => (C a * X - 1) * f) ↔
      X ∈ p.asIdeal
    rw [← Ideal.algebraMap_residueField_eq_zero]
    change _ ↔ a = 0
    constructor
    · intro h
      by_contra hn
      obtain ⟨f, hf⟩ := h 1
      have hh := congrArg (Polynomial.eval a⁻¹) hf
      simp [hn] at hh
    · intro ha f
      exact ⟨-f, by simp [ha]⟩
  rw [eq]
  let generic : PrimeSpectrum k[X] := ⟨⊥, Ideal.isPrime_bot⟩
  let origin : PrimeSpectrum k[X] :=
    PrimeSpectrum.comap (Polynomial.evalRingHom (0 : k)) ⟨⊥, Ideal.isPrime_bot⟩
  have ho : origin ∈ Z := by
    change Polynomial.eval 0 (X : k[X]) ∈ (⊥ : Ideal k)
    simp
  refine ⟨rfl, ?_, ?_⟩
  · exact ⟨origin, ho⟩
  · intro hOpen
    have hDense : closure ({generic} : Set (PrimeSpectrum k[X])) = univ := by
      rw [PrimeSpectrum.closure_singleton]
      exact PrimeSpectrum.zeroLocus_bot
    have hm : origin ∈ closure ({generic} : Set (PrimeSpectrum k[X])) := by rw [hDense]; trivial
    obtain ⟨a, ha, hg⟩ := mem_closure_iff.1 hm Z hOpen ho
    have ea : a = generic := by simpa using hg
    subst a
    have hz : (X : k[X]) = 0 := Ideal.mem_bot.mp ha
    exact X_ne_zero hz
