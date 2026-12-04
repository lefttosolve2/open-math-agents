import OMAStatements.S_arxiv_2511_16173
import Mathlib

/-!
For `a < b`, the partial diagonal of `I` is contained in `{z | z a = z b}` exactly when `a` and `b`
both lie in `I`: otherwise the configuration which is `some 1` at the index outside `I` and `none`
elsewhere is on the partial diagonal but takes different values at `a` and `b`. So the set to count
is the set `T` of pairs `a < b` of elements of `I`. The off-diagonal pairs of `I` are the disjoint
union of `T` and its image under the swap, so `2 #T = #I (#I - 1)`.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2511_16173.main := by
  intro N I _
  classical
  have hchar : ∀ a b : Fin N, a < b →
      (OMA.S_arxiv_2511_16173.partialDiagonal I ⊆ {z | z a = z b} ↔ a ∈ I ∧ b ∈ I) := by
    intro a b hab
    constructor
    · intro hsub
      by_contra hno
      by_cases ha : a ∈ I
      · have hb : b ∉ I := fun hb => hno ⟨ha, hb⟩
        have hz : (fun i : Fin N => if i = b then some (1 : ℂ) else none)
            ∈ OMA.S_arxiv_2511_16173.partialDiagonal I := by
          intro i hi j hj
          have hib : i ≠ b := fun h => hb (h ▸ hi)
          have hjb : j ≠ b := fun h => hb (h ▸ hj)
          show (if i = b then some (1 : ℂ) else none) = (if j = b then some (1 : ℂ) else none)
          rw [if_neg hib, if_neg hjb]
        have h2 : (if a = b then some (1 : ℂ) else none)
            = (if b = b then some (1 : ℂ) else none) := hsub hz
        rw [if_neg hab.ne, if_pos rfl] at h2
        exact Option.some_ne_none (1 : ℂ) h2.symm
      · have hz : (fun i : Fin N => if i = a then some (1 : ℂ) else none)
            ∈ OMA.S_arxiv_2511_16173.partialDiagonal I := by
          intro i hi j hj
          have hia : i ≠ a := fun h => ha (h ▸ hi)
          have hja : j ≠ a := fun h => ha (h ▸ hj)
          show (if i = a then some (1 : ℂ) else none) = (if j = a then some (1 : ℂ) else none)
          rw [if_neg hia, if_neg hja]
        have h2 : (if a = a then some (1 : ℂ) else none)
            = (if b = a then some (1 : ℂ) else none) := hsub hz
        rw [if_pos rfl, if_neg hab.ne'] at h2
        exact Option.some_ne_none (1 : ℂ) h2
    · rintro ⟨ha, hb⟩ z hz
      exact hz a ha b hb
  have hmem : ∀ p : Fin N × Fin N, p ∈ OMA.S_arxiv_2511_16173.containingDiagonals I
      ↔ p ∈ (I ×ˢ I).filter (fun p => p.1 < p.2) := by
    intro p
    unfold OMA.S_arxiv_2511_16173.containingDiagonals
    rw [Finset.mem_filter, Finset.mem_filter]
    constructor
    · rintro ⟨_, hlt, hsub⟩
      exact ⟨Finset.mem_product.mpr ((hchar p.1 p.2 hlt).mp hsub), hlt⟩
    · rintro ⟨hI, hlt⟩
      exact ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hlt,
        (hchar p.1 p.2 hlt).mpr (Finset.mem_product.mp hI)⟩
  have hcount : ∀ T : Finset (Fin N × Fin N), T = (I ×ˢ I).filter (fun p => p.1 < p.2) →
      T.card * 2 = I.card * (I.card - 1) := by
    intro T hT
    have hTmem : ∀ a b, (a, b) ∈ T ↔ (a ∈ I ∧ b ∈ I) ∧ a < b := by
      intro a b
      rw [hT, Finset.mem_filter, Finset.mem_product]
    have hoff : I.offDiag = T ∪ T.image Prod.swap := by
      ext ⟨a, b⟩
      rw [Finset.mem_offDiag, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨ha, hb, hne⟩
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inl ((hTmem a b).mpr ⟨⟨ha, hb⟩, h⟩)
        · exact Or.inr ⟨(b, a), (hTmem b a).mpr ⟨⟨hb, ha⟩, h⟩, rfl⟩
      · rintro (h | ⟨⟨c, d⟩, hcd, hsw⟩)
        · obtain ⟨⟨ha, hb⟩, hlt⟩ := (hTmem a b).mp h
          exact ⟨ha, hb, hlt.ne⟩
        · obtain ⟨⟨hc, hd⟩, hlt⟩ := (hTmem c d).mp hcd
          have h1 : d = a := congrArg Prod.fst hsw
          have h2 : c = b := congrArg Prod.snd hsw
          rw [← h1, ← h2]
          exact ⟨hd, hc, hlt.ne'⟩
    have hdisj : Disjoint T (T.image Prod.swap) := by
      rw [Finset.disjoint_left]
      rintro ⟨a, b⟩ hab hab'
      obtain ⟨⟨c, d⟩, hcd, hsw⟩ := Finset.mem_image.mp hab'
      have h1 : d = a := congrArg Prod.fst hsw
      have h2 : c = b := congrArg Prod.snd hsw
      have hlt1 := ((hTmem a b).mp hab).2
      have hlt2 := ((hTmem c d).mp hcd).2
      rw [h1, h2] at hlt2
      exact lt_asymm hlt1 hlt2
    have hc := congrArg Finset.card hoff
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ Prod.swap_injective, Finset.offDiag_card] at hc
    rw [Nat.mul_sub_one]
    omega
  rw [Finset.ext hmem]
  exact (Nat.div_eq_of_eq_mul_left two_pos (hcount _ rfl).symm).symm
