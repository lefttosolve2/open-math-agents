import OMAStatements.S_mo_405828

open scoped Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_405828.main := by
  intro L _ _ _ _ n degree σ generator
  let norm : Lˣ →* ℚˣ := Units.map (Algebra.norm ℚ)
  let rationalUnit (k : ℕ) : ℚˣ := Units.mk0 ((k : ℚ) + 1) (by positivity)
  let scalarUnit (k : ℕ) : Lˣ :=
    Units.map (algebraMap ℚ L).toMonoidHom (rationalUnit k)
  let scalarNorm (k : ℕ) : norm.range := norm.rangeRestrict (scalarUnit k)
  have normValue (k : ℕ) :
      ((scalarNorm k : ℚˣ) : ℚ) = ((k : ℚ) + 1) ^ Module.finrank ℚ L := by
    change Algebra.norm ℚ (algebraMap ℚ L ((k : ℚ) + 1)) = _
    exact Algebra.norm_algebraMap _
  have positiveDegree : 0 < Module.finrank ℚ L := Module.finrank_pos
  have strictPowers : StrictMono (fun k : ℕ => ((k : ℚ) + 1) ^ Module.finrank ℚ L) := by
    intro i j hij
    have castLt : (i : ℚ) < (j : ℚ) := by exact_mod_cast hij
    exact pow_lt_pow_left₀ (add_lt_add_left castLt 1) (by positivity) (ne_of_gt positiveDegree)
  have scalarNormInjective : Function.Injective scalarNorm := by
    intro i j h
    apply strictPowers.injective
    change ((i : ℚ) + 1) ^ Module.finrank ℚ L = ((j : ℚ) + 1) ^ Module.finrank ℚ L
    rw [← normValue i, ← normValue j, h]
  have normInfinite : Infinite norm.range := Infinite.of_injective scalarNorm scalarNormInjective
  have normToRatInjective : Function.Injective (fun x : norm.range => ((x : ℚˣ) : ℚ)) :=
    Units.val_injective.comp Subtype.val_injective
  have normCountable : Countable norm.range := normToRatInjective.countable
  change Cardinal.mk (Lˣ ⧸ norm.ker) = ℵ₀
  let quotientEquiv := (QuotientGroup.quotientKerEquivRange norm).toEquiv
  exact @Cardinal.mk_eq_aleph0 _ (quotientEquiv.countable_iff.mpr normCountable)
    (quotientEquiv.infinite_iff.mpr normInfinite)
