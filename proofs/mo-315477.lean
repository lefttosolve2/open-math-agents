import OMAStatements.S_mo_315477

open OMA.S_mo_315477

theorem OMA.solution : type_of% @OMA.S_mo_315477.main := by
  intro m n k
  classical
  let c : Grid m n := (0, 0)
  let a : Grid m n := (0, ⟨1, by omega⟩)
  let b : Grid m n := (⟨1, by omega⟩, 0)
  have hca : c ≠ a := by
    intro h
    have h' := congrArg (fun x : Grid m n => x.2.val) h
    change (0 : ℕ) = 1 at h'
    omega
  have hcb : c ≠ b := by
    intro h
    have h' := congrArg (fun x : Grid m n => x.1.val) h
    change (0 : ℕ) = 1 at h'
    omega
  have hab : a ≠ b := by
    intro h
    have h' := congrArg (fun x : Grid m n => x.1.val) h
    change (0 : ℕ) = 1 at h'
    omega
  have hadj (x : Grid m n) : Adjacent c x ↔ x = a ∨ x = b := by
    rcases x with ⟨i,j⟩
    change ((0 = i ∧ (1 = j.val ∨ j.val + 1 = 0)) ∨
      (0 = j ∧ (1 = i.val ∨ i.val + 1 = 0))) ↔ (i,j) = a ∨ (i,j) = b
    simp only [a, b, Prod.mk.injEq, Fin.ext_iff, Fin.val_zero, Fin.val_mk,
      Nat.succ_ne_zero, Nat.add_one, or_false]
    omega
  let forbidden : Finset (Grid m n) := {c, a, b}
  let rest : Finset (Grid m n) := Finset.univ \ forbidden
  let choices : Finset (Finset (Grid m n) × Grid m n) := (rest.powersetCard k) ×ˢ {a, b}
  let extend (p : Finset (Grid m n) × Grid m n) := insert c (insert p.2 p.1)
  let bad := choices.image extend
  let all : Finset (Finset (Grid m n)) := Finset.univ.powersetCard (k + 2)
  have outside (p : Finset (Grid m n) × Grid m n) (hp : p ∈ choices) :
      p.1 ⊆ rest ∧ p.1.card = k ∧ (p.2 = a ∨ p.2 = b) := by
    simpa [choices, and_assoc] using hp
  have hnmem (p : Finset (Grid m n) × Grid m n) (hp : p ∈ choices)
      (x : Grid m n) (hx : x ∈ forbidden) : x ∉ p.1 := by
    intro hm
    exact (Finset.mem_sdiff.mp ((outside p hp).1 hm)).2 hx
  have hc (p : Finset (Grid m n) × Grid m n) (hp : p ∈ choices) : c ≠ p.2 :=
    (outside p hp).2.2.elim (fun h => h ▸ hca) (fun h => h ▸ hcb)
  have hcf : c ∈ forbidden := by simp [forbidden]
  have hpf (p : Finset (Grid m n) × Grid m n) (hp : p ∈ choices) : p.2 ∈ forbidden := by
    rcases (outside p hp).2.2 with h | h <;> simp [forbidden, h]
  have recover (p : Finset (Grid m n) × Grid m n) (hp : p ∈ choices) :
      extend p \ forbidden = p.1 := by
    ext x
    simp only [extend, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨hx | hx | hx, hnot⟩
      · exact (hnot (hx ▸ hcf)).elim
      · exact (hnot (hx ▸ hpf p hp)).elim
      · exact hx
    · intro hx
      exact ⟨Or.inr (Or.inr hx), (Finset.mem_sdiff.mp ((outside p hp).1 hx)).2⟩
  have chosen (p : Finset (Grid m n) × Grid m n) (hp : p ∈ choices) :
      (extend p).filter (Adjacent c) = {p.2} := by
    ext x
    simp only [extend, Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, hadj]
    constructor
    · rintro ⟨he | he | he, hx⟩
      · subst x
        exact (hx.elim hca hcb).elim
      · exact he
      · exfalso
        apply hnmem p hp x _ he
        rcases hx with h | h <;> simp [forbidden, h]
    · rintro rfl
      exact ⟨Or.inr (Or.inl rfl), (outside p hp).2.2⟩
  have hcardBad : bad.card = 2 * Nat.choose ((m + 2) * (n + 2) - 3) k := by
    change (choices.image extend).card = _
    rw [Finset.card_image_iff.mpr]
    · have hf : forbidden.card = 3 := by
        simp [forbidden, hca, hcb, hab, Finset.card_insert_of_notMem]
      rw [show choices.card = (rest.powersetCard k).card * ({a, b} : Finset _).card
        from Finset.card_product .., Finset.card_powersetCard]
      simp [rest, Finset.card_sdiff_of_subset (Finset.subset_univ forbidden), hf,
        Finset.card_insert_of_notMem, hab, Fintype.card_prod, mul_comm]
    · intro p hp q hq heq
      apply Prod.ext
      · simpa [recover p hp, recover q hq] using congrArg (fun s : Finset _ => s \ forbidden) heq
      · simpa [chosen p hp, chosen q hq] using congrArg (fun s : Finset _ => s.filter (Adjacent c)) heq
  have hbsub : bad ⊆ all := by
    intro s hs
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hs
    have hn₁ : p.2 ∉ p.1 := hnmem p hp _ (hpf p hp)
    have hn₂ : c ∉ insert p.2 p.1 := by
      simp [hc p hp, hnmem p hp c hcf]
    change extend p ∈ Finset.univ.powersetCard _
    simp [extend, Finset.card_insert_of_notMem, hn₁, hn₂, (outside p hp).2.1]
  have hesub : evenSubsets m n (k + 2) ⊆ all := Finset.filter_subset _ _
  have hdis : Disjoint (evenSubsets m n (k + 2)) bad := by
    apply Finset.disjoint_left.mpr
    intro s hs hb
    obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hb
    have hev := (Finset.mem_filter.mp hs).2 c (by simp [extend])
    rw [chosen p hp] at hev
    norm_num at hev
  have hall : all.card = Nat.choose ((m + 2) * (n + 2)) (k + 2) := by
    simp [all, Finset.card_powersetCard, Fintype.card_prod]
  have hle := Finset.card_le_card (Finset.union_subset hesub hbsub)
  rw [Finset.card_union_of_disjoint hdis, hall, hcardBad] at hle
  omega
