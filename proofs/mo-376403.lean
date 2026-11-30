import OMAStatements.S_mo_376403

-- Enumerate `Iio α` as `e : ℕ → Ordinal`, let `a n` be the maximum of the first `n` values
-- (`a 0 = 0`, `a` monotone, cofinal in `α`), and send `β` to `a (N - 1)` where `N` is the
-- least index with `β ≤ a N`.

open Ordinal Cardinal

theorem OMA.solution : type_of% @OMA.S_mo_376403.main := by
  intro α hα hcard
  have hpos : (0 : Ordinal.{0}) < α := hα.pos
  have hcount : (Set.Iio α).Countable := by
    have h1 : #(Set.Iio α) ≤ ℵ₀ := by
      rw [Cardinal.mk_Iio_ordinal]
      exact Cardinal.lift_le_aleph0.2 hcard
    exact Set.countable_coe_iff.1 (Cardinal.mk_le_aleph0_iff.1 h1)
  obtain ⟨e, he⟩ := hcount.exists_eq_range ⟨0, hpos⟩
  let a : ℕ → Ordinal.{0} := fun n => (Finset.range n).sup e
  have ha0 : a 0 = 0 := by simp [a]
  have hamono : Monotone a := fun m n hmn =>
    Finset.sup_mono (Finset.range_mono hmn)
  have halt : ∀ n, a n < α := by
    intro n
    refine (Finset.sup_lt_iff (by simpa using hpos)).2 ?_
    intro b _
    have : e b ∈ Set.Iio α := by rw [he]; exact ⟨b, rfl⟩
    exact this
  have hea : ∀ k, e k ≤ a (k + 1) := fun k =>
    Finset.le_sup (f := e) (Finset.mem_range.2 (Nat.lt_succ_self k))
  have hex : ∀ β < α, ∃ n, β ≤ a n := by
    intro β hβ
    have : β ∈ Set.range e := by rw [← he]; exact hβ
    obtain ⟨k, rfl⟩ := this
    exact ⟨k + 1, hea k⟩
  classical
  let f : Ordinal.{0} → Ordinal.{0} := fun β =>
    if h : ∃ n, β ≤ a n then a (Nat.find h - 1) else 0
  refine ⟨f, ?_, ?_, ?_, ?_⟩
  · intro β hβ
    simp only [f]
    split_ifs
    · exact halt _
    · exact hpos
  · intro β hβ0 hβ
    have h := hex β hβ
    simp only [f, dif_pos h]
    have hN : Nat.find h ≠ 0 := by
      intro h0
      have := Nat.find_spec h
      rw [h0, ha0] at this
      exact absurd hβ0 (not_lt.2 this)
    have := Nat.find_min h (Nat.sub_lt (Nat.pos_of_ne_zero hN) Nat.one_pos)
    exact lt_of_not_ge this
  · intro β γ hβγ hγ
    have hg := hex γ hγ
    have hb : ∃ n, β ≤ a n := ⟨Nat.find hg, le_trans hβγ (Nat.find_spec hg)⟩
    simp only [f, dif_pos hg, dif_pos hb]
    apply hamono
    have : Nat.find hb ≤ Nat.find hg :=
      Nat.find_min' hb (le_trans hβγ (Nat.find_spec hg))
    omega
  · intro δ hδ
    have : δ ∈ Set.range e := by rw [← he]; exact hδ
    obtain ⟨k, rfl⟩ := this
    refine ⟨Order.succ (a (k + 1)), hα.succ_lt (halt _), ?_⟩
    have h := hex _ (hα.succ_lt (halt (k + 1)))
    simp only [f, dif_pos h]
    refine le_trans (hea k) (hamono ?_)
    have hs := Nat.find_spec h
    by_contra hlt
    push Not at hlt
    have : Nat.find h ≤ k + 1 := by omega
    have := le_trans hs (hamono this)
    exact absurd (Order.lt_succ (a (k + 1))) (not_lt.2 this)
