import OMAStatements.S_mo_19905

-- Credit: @Oceanswave
/-! Direct proof of `mo-19905`: characterizes attainable believer shares `b c = r` via
`g = 4 (p c - r)` and `b i = p i - (p c - r)`. -/

open OMA.S_mo_19905

theorem OMA.solution : type_of% @OMA.S_mo_19905.main := by
  intro p _ hsum c r
  refine ⟨fun ⟨g, b, ⟨hg, hb, _, hfit⟩, hr⟩ =>
      ⟨by linarith [hfit c], fun i => by linarith [hfit c, hfit i, hb i]⟩,
    fun ⟨hrc, hri⟩ => ⟨4 * (p c - r), fun i => p i - (p c - r),
      ⟨by linarith, fun i => by linarith [hri i], ?_, fun _ => by ring⟩, by ring⟩⟩
  rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast; ring
