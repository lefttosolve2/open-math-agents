import OMAStatements.S_oeis_a211175

theorem OMA.solution : type_of% @OMA.S_oeis_a211175.main := by
  intro hfin
  have hne : OMA.S_oeis_a211175.primeIndices.Nonempty :=
    ⟨1, by norm_num [OMA.S_oeis_a211175.primeIndices]⟩
  have hb : BddAbove OMA.S_oeis_a211175.primeIndices := hfin.bddAbove
  have hgr : IsGreatest OMA.S_oeis_a211175.primeIndices (sSup OMA.S_oeis_a211175.primeIndices) :=
    ⟨Nat.sSup_mem hne hb, fun k hk => le_csSup hb hk⟩
  refine ⟨_, hgr, ?_⟩
  set last := sSup OMA.S_oeis_a211175.primeIndices with hlast
  have hnp : ∀ k, last < k → ¬ (k ^ 2 + 1).Prime := by
    intro k hk hpk
    have : k ∈ OMA.S_oeis_a211175.primeIndices := hpk
    exact absurd (hgr.2 this) (by omega)
  ext p
  simp only [OMA.S_oeis_a211175.row, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hp, k, hk, _, hcomp, hdvd⟩
    have := Fact.mk hp
    by_cases h2 : p = 2
    · exact Or.inl h2
    · right
      refine ⟨hp, ?_⟩
      have hodd : p % 2 = 1 := by
        rcases hp.eq_two_or_odd with h | h
        · exact absurd h h2
        · exact h
      have hz : ((k ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
      push_cast at hz
      have hsq : IsSquare (-1 : ZMod p) := ⟨(k : ZMod p), by linear_combination (-1 : ZMod p) * hz⟩
      have := ZMod.exists_sq_eq_neg_one_iff.mp hsq
      omega
  · rintro (h | ⟨hp, h4⟩)
    · subst h
      refine ⟨Nat.prime_two, 2 * last + 1, by omega, WithTop.coe_lt_top _,
        hnp _ (by omega), ⟨2 * last ^ 2 + 2 * last + 1, by ring⟩⟩
    · have := Fact.mk hp
      obtain ⟨r, hr⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr (by omega : p % 4 ≠ 3)
      have hp1 : 1 ≤ p := hp.one_lt.le
      refine ⟨hp, r.val + p * (last + 1), ?_, WithTop.coe_lt_top _, hnp _ ?_, ?_⟩
      · nlinarith
      · nlinarith
      · rw [← ZMod.natCast_eq_zero_iff]
        push_cast
        rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
        linear_combination (-1 : ZMod p) * hr
