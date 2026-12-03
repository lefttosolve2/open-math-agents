import OMAStatements.S_arxiv_2208_02726

open OMA.S_arxiv_2208_02726

private lemma exists_minset_subset {p n : ℕ} (V : Finset (Fin n → ZMod p))
    (T : (Fin n → ZMod p) → ZMod p) :
    ∀ S : Finset (Fin n), Fits V T S → ∃ M : Finset (Fin n), M ⊆ S ∧ IsMinset V T M := by
  intro S
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | h k ih =>
    intro hfit
    by_cases hmin : ∀ S' : Finset (Fin n), S' ⊂ S → ¬ Fits V T S'
    · exact ⟨S, Finset.Subset.rfl, hfit, hmin⟩
    · push_neg at hmin
      obtain ⟨S', hS'sub, hS'fit⟩ := hmin
      have hlt : S'.card < k := hcard ▸ Finset.card_lt_card hS'sub
      obtain ⟨M, hMsub, hMmin⟩ := ih S'.card hlt S' rfl hS'fit
      exact ⟨M, hMsub.trans hS'sub.subset, hMmin⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2208_02726.main := by
  intro p hp n V hVcard hdiag
  classical
  obtain ⟨a, haV, hdiag_a⟩ := hdiag
  haveI : NeZero p := ⟨hp.out.ne_zero⟩
  have h10 : (1 : ZMod p) ≠ 0 := by
    haveI : Nontrivial (ZMod p) := ZMod.nontrivial_iff.mpr hp.out.ne_one
    exact one_ne_zero
  let T : (Fin n → ZMod p) → ZMod p := fun x => if x = a then 1 else 0
  have hfits_iff : ∀ S : Finset (Fin n),
      Fits V T S ↔ ∀ b ∈ V, b ≠ a → ∃ i ∈ S, a i ≠ b i := by
    intro S
    constructor
    · rintro ⟨f, hdep, hagree⟩ b hbV hba
      by_contra hall
      push_neg at hall
      have hfeq : f a = f b := hdep a b hall
      rw [hagree a haV, hagree b hbV] at hfeq
      simp only [T, ↓reduceIte, hba] at hfeq
      exact h10 hfeq
    · intro hsep
      refine ⟨fun x => if ∀ i ∈ S, x i = a i then 1 else 0, ?_, ?_⟩
      · intro x y hxy
        have hiff : (∀ i ∈ S, x i = a i) ↔ (∀ i ∈ S, y i = a i) :=
          ⟨fun hx i hi => (hxy i hi).symm.trans (hx i hi),
           fun hy i hi => (hxy i hi).trans (hy i hi)⟩
        simp [hiff]
      · intro v hvV
        dsimp only [T]
        by_cases hva : v = a
        · subst hva; simp
        · rw [if_neg hva]
          obtain ⟨i, hiS, hne⟩ := hsep v hvV hva
          rw [if_neg]
          intro hall
          exact hne (hall i hiS).symm
  have huniv_fits : Fits V T Finset.univ := by
    rw [hfits_iff]
    intro b hbV hba
    have hcard := hdiag_a b hbV hba
    have hne : (Finset.univ.filter (fun i : Fin n => a i ≠ b i)).Nonempty :=
      Finset.card_pos.mp (by omega)
    obtain ⟨i, hi⟩ := hne
    rw [Finset.mem_filter] at hi
    exact ⟨i, Finset.mem_univ i, hi.2⟩
  obtain ⟨S₁, _, hS₁⟩ := exists_minset_subset V T Finset.univ huniv_fits
  have hS₁_ne : S₁.Nonempty := by
    by_contra hempty
    rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hfit := (hfits_iff S₁).mp hS₁.1
    rw [hempty] at hfit
    have hex_b : ∃ b ∈ V, b ≠ a := by
      have hcard_erase : 1 ≤ (V.erase a).card := by
        rw [Finset.card_erase_of_mem haV]
        omega
      obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (V.erase a).card)
      rw [Finset.mem_erase] at hb
      exact ⟨b, hb.2, hb.1⟩
    obtain ⟨b, hbV, hba⟩ := hex_b
    obtain ⟨i, hi, _⟩ := hfit b hbV hba
    exact Finset.notMem_empty i hi
  obtain ⟨i₀, hi₀⟩ := hS₁_ne
  have herase_fits : Fits V T (Finset.univ.erase i₀) := by
    rw [hfits_iff]
    intro b hbV hba
    let D := Finset.univ.filter (fun i : Fin n => a i ≠ b i)
    have hDcard : 2 ≤ D.card := hdiag_a b hbV hba
    have hne : (D.erase i₀).Nonempty := by
      refine Finset.card_pos.mp ?_
      have hle : D.card - 1 ≤ (D.erase i₀).card := Finset.pred_card_le_card_erase
      omega
    obtain ⟨j, hj⟩ := hne
    rw [Finset.mem_erase, Finset.mem_filter] at hj
    exact ⟨j, Finset.mem_erase.mpr ⟨hj.1, Finset.mem_univ j⟩, hj.2.2⟩
  obtain ⟨S₂, hS₂sub, hS₂⟩ := exists_minset_subset V T (Finset.univ.erase i₀) herase_fits
  refine ⟨T, S₁, S₂, ?_, hS₁, hS₂⟩
  intro heq
  subst heq
  have hi₀_mem := hS₂sub hi₀
  exact (Finset.mem_erase.mp hi₀_mem).1 rfl
