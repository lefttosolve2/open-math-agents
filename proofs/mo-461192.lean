import OMAStatements.S_mo_461192

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_461192.main) := by
  classical
  intro h
  let p : Polynomial (ZMod 4) := (Polynomial.X ^ 2 : Polynomial ℤ).map (Int.castRingHom (ZMod 4))
  have hp : p = Polynomial.X ^ 2 := by simp [p]
  let y : AdjoinRoot p := AdjoinRoot.of p (2 : ZMod 4)
  let x : AdjoinRoot p := AdjoinRoot.root p
  have hφp : Polynomial.eval₂ (TrivSqZeroExt.inlHom (ZMod 4) (ZMod 4)) DualNumber.eps p = 0 := by
    rw [hp, Polynomial.eval₂_pow, Polynomial.eval₂_X]
    simp
  let φ : AdjoinRoot p →+* DualNumber (ZMod 4) :=
    AdjoinRoot.lift (TrivSqZeroExt.inlHom (ZMod 4) (ZMod 4)) DualNumber.eps hφp
  have hφy : φ y = TrivSqZeroExt.inl (2 : ZMod 4) := AdjoinRoot.lift_of hφp
  have hφx : φ x = DualNumber.eps := AdjoinRoot.lift_root hφp
  have hne : y ≠ x := fun heq => by
    have hfst : (φ y).fst = (φ x).fst := congrArg (fun z => (φ z).fst) heq
    rw [hφy, hφx, TrivSqZeroExt.fst_inl, DualNumber.fst_eps] at hfst
    exact absurd hfst (by decide)
  have hysq : y ^ 2 = 0 := by
    rw [show y ^ 2 = AdjoinRoot.of p ((2 : ZMod 4) ^ 2) from (map_pow (AdjoinRoot.of p) 2 2).symm,
      show (2 : ZMod 4) ^ 2 = 0 from by decide, map_zero]
  have hxsq : x ^ 2 = 0 := by
    have hr : (Polynomial.X ^ 2 : Polynomial (ZMod 4)).eval₂ (AdjoinRoot.of p) x = 0 := by
      rw [← hp]
      exact AdjoinRoot.eval₂_root p
    simpa [Polynomial.eval₂_pow] using hr
  have hprod : ({y, x} : Finset (AdjoinRoot p)).prod id ≠ 0 := by
    rw [Finset.prod_pair hne]
    intro h0
    have hsnd : (φ (y * x)).snd = (φ 0).snd := congrArg (fun z => (φ z).snd) h0
    rw [map_mul, map_zero, hφy, hφx, DualNumber.snd_mul, TrivSqZeroExt.fst_inl,
      TrivSqZeroExt.snd_inl, DualNumber.fst_eps, DualNumber.snd_eps,
      TrivSqZeroExt.snd_zero] at hsnd
    exact absurd hsnd (by decide)
  have hcard : ({y, x} : Finset (AdjoinRoot p)).card ≤ 1 :=
    h 4 (Polynomial.X ^ 2) {y, x} (fun g hg => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hg
      rcases hg with rfl | rfl <;> assumption) hprod
  rw [Finset.card_pair hne] at hcard
  omega
