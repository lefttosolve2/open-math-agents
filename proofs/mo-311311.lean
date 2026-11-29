import OMAStatements.S_mo_311311

open TensorProduct

private theorem splitFamily {R : Type u} [CommRing R] :
    ∀ (m : ℕ) (S : Fin m → Type u) [∀ i, CommRing (S i)] [∀ i, Algebra R (S i)]
      [∀ i, Module.Finite R (S i)] [∀ i, Algebra.Etale R (S i)],
      (∀ i, ∃ n : ℕ, Module.rankAtStalk (R := R) (S i) = n) →
      ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T)
        (_ : Module.Finite R T) (_ : Algebra.Etale R T) (_ : Module.FaithfullyFlat R T),
        ∀ i, Algebra.IsFiniteSplit T (T ⊗[R] S i) := by
  intro m
  induction m with
  | zero =>
    intro S _ _ _ _ _
    exact ⟨R, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
      fun i => i.elim0⟩
  | succ m ih =>
    intro S _ _ _ _ hrank
    obtain ⟨T, _, _, _, _, _, hs⟩ := ih (fun j => S j.castSucc) (fun j => hrank j.castSucc)
    let j := Fin.last m
    obtain ⟨n, hn⟩ := hrank j
    have hbase : Module.rankAtStalk (R := T) (T ⊗[R] S j) = n := by
      ext p
      simp [Module.rankAtStalk_baseChange, hn]
    obtain ⟨U, _, _, _, _, _, hU⟩ := Algebra.IsFiniteSplit.exists_tensorProduct_of_etale hbase
    algebraize [(algebraMap T U).comp (algebraMap R T)]
    refine ⟨U, inferInstance, inferInstance, Module.Finite.trans T U,
      Algebra.Etale.comp R T U, Module.FaithfullyFlat.trans R T U, ?_⟩
    intro i
    suffices h : Algebra.IsFiniteSplit U (U ⊗[T] (T ⊗[R] S i)) by
      letI := h
      exact Algebra.IsFiniteSplit.of_algEquiv (Algebra.TensorProduct.cancelBaseChange R T U U (S i))
    refine Fin.lastCases ?_ (fun a => ?_) i
    · exact hU
    · haveI := hs a
      infer_instance

theorem OMA.solution : type_of% @OMA.S_mo_311311.main := by
  intro k R _ _ _ _ _ _ x hx r S _ _ _ _
  have hrank (i) : ∃ n : ℕ, Module.rankAtStalk (R := R) (S i) = n := by
    haveI : Module.FinitePresentation R (S i) :=
      Module.FinitePresentation.of_finite_of_finitePresentation (R := R) (S := S i)
    let p : PrimeSpectrum R := ⟨x, hx.isPrime⟩
    refine ⟨Module.rankAtStalk (R := R) (S i) p, ?_⟩
    ext q
    exact (Module.isLocallyConstant_rankAtStalk (R := R) (M := S i)).apply_eq_of_preconnectedSpace q p
  obtain ⟨T, _, _, _, _, _, hT⟩ := splitFamily _ S hrank
  obtain ⟨y, hy⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := R) (B := T) ⟨x,hx.isPrime⟩
  exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    ⟨y, congrArg PrimeSpectrum.asIdeal hy⟩, fun i => (hT i).nonempty_algEquiv_fun⟩
