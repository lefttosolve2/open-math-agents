import OMAStatements.S_mo_311050

open OMA.S_mo_311050

lemma OMA.mo311050_rank_eq_card (F V : Type) [Field F] [Countable F]
    [AddCommGroup V] [Module F V] [Uncountable V] :
    Module.rank F V = Cardinal.mk V := by
  classical
  let ι := Module.Free.ChooseBasisIndex F V
  have hrepr : Cardinal.mk V = Cardinal.mk (ι →₀ F) :=
    Cardinal.mk_congr (Module.Free.chooseBasis F V).repr.toEquiv
  have hF : Cardinal.mk F ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0
  have hV : Cardinal.aleph0 < Cardinal.mk V := Cardinal.aleph0_lt_mk
  letI : Infinite ι := Infinite.of_not_fintype fun hfin => by
    letI : Fintype ι := hfin
    apply (not_le_of_gt hV)
    rw [hrepr, Cardinal.mk_finsupp_of_fintype ι F]
    exact Cardinal.power_le_aleph0 hF Cardinal.natCast_lt_aleph0
  rw [Cardinal.mk_finsupp_of_infinite ι F] at hrepr
  have hι : Cardinal.mk ι = Cardinal.mk V := by
    rcases max_eq_iff.mp hrepr.symm with h | h
    · exact h.1
    · exact ((lt_of_le_of_lt hF hV).ne h.1).elim
  exact (Module.Free.rank_eq_card_chooseBasisIndex F V).trans hι

lemma OMA.mo311050_addEquiv_of_card (F V W : Type) [Field F] [Countable F]
    [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    [Uncountable V] [Uncountable W] (h : Cardinal.mk V = Cardinal.mk W) :
    Nonempty (V ≃+ W) := by
  have hr : Module.rank F V = Module.rank F W :=
    (OMA.mo311050_rank_eq_card F V).trans
      (h.trans (OMA.mo311050_rank_eq_card F W).symm)
  exact ⟨(LinearEquiv.ofRankEq V W hr).toAddEquiv⟩

theorem OMA.solution : type_of% @OMA.S_mo_311050.main := by
  intro K L _ _ hK hL hchar
  letI : Uncountable K := hK
  letI : Uncountable L := hL
  constructor
  · rintro ⟨e⟩
    exact Cardinal.mk_congr e.toEquiv
  · intro hcard
    by_cases hzero : ringChar K = 0
    · letI : CharZero K := (CharP.ringChar_zero_iff_CharZero K).mp hzero
      letI : CharZero L :=
        (CharP.ringChar_zero_iff_CharZero L).mp (hchar.symm.trans hzero)
      exact OMA.mo311050_addEquiv_of_card ℚ K L hcard
    · letI : CharP K (ringChar K) := ringChar.charP K
      letI : CharP L (ringChar K) := ringChar.of_eq hchar.symm
      letI : Fact (Nat.Prime (ringChar K)) := ⟨CharP.char_prime_of_ne_zero K hzero⟩
      letI : NeZero (ringChar K) := ⟨hzero⟩
      letI : Algebra (ZMod (ringChar K)) K := ZMod.algebra K (ringChar K)
      letI : Algebra (ZMod (ringChar K)) L := ZMod.algebra L (ringChar K)
      exact OMA.mo311050_addEquiv_of_card (ZMod (ringChar K)) K L hcard
