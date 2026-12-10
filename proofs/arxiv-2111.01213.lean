import OMAStatements.S_arxiv_2111_01213

open OMA.S_arxiv_2111_01213

namespace OMA.P_arxiv_2111_01213

def relOf (b : Bool × Bool × Bool) : Rel ℚ :=
  {p | (p.1 < p.2 ∧ b.1 = true) ∨ (p.1 = p.2 ∧ b.2.1 = true) ∨ (p.2 < p.1 ∧ b.2.2 = true)}

def ptAlg : Set (Rel ℚ) := Set.range relOf

lemma relOf_empty : relOf (false, false, false) = ∅ := by
  ext p
  simp [relOf]

lemma relOf_univ : relOf (true, true, true) = Set.univ := by
  ext p
  simp only [relOf, Set.mem_setOf_eq, Set.mem_univ, iff_true, and_true]
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

lemma relOf_id : relOf (false, true, false) = {p : ℚ × ℚ | p.1 = p.2} := by
  ext p
  simp [relOf]

lemma relOf_neg (a b c : Bool) : (relOf (a, b, c))ᶜ = relOf (!a, !b, !c) := by
  ext p
  simp only [Set.mem_compl_iff, relOf, Set.mem_setOf_eq]
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have h1 : ¬ p.1 = p.2 := ne_of_lt h
    have h2 : ¬ p.2 < p.1 := not_lt.mpr (le_of_lt h)
    cases a <;> simp [h, h1, h2]
  · have h1 : ¬ p.1 < p.2 := by simp [h]
    have h2 : ¬ p.2 < p.1 := by simp [h]
    cases b <;> simp [h, h1, h2]
  · have h1 : ¬ p.1 < p.2 := not_lt.mpr (le_of_lt h)
    have h2 : ¬ p.1 = p.2 := ne_of_gt h
    cases c <;> simp [h, h1, h2]

lemma relOf_union (a b c a' b' c' : Bool) :
    relOf (a, b, c) ∪ relOf (a', b', c') = relOf (a || a', b || b', c || c') := by
  ext p
  simp only [Set.mem_union, relOf, Set.mem_setOf_eq, Bool.or_eq_true]
  tauto

lemma relOf_inter (a b c a' b' c' : Bool) :
    relOf (a, b, c) ∩ relOf (a', b', c') = relOf (a && a', b && b', c && c') := by
  ext p
  simp only [Set.mem_inter_iff, relOf, Set.mem_setOf_eq, Bool.and_eq_true]
  rcases lt_trichotomy p.1 p.2 with h | h | h
  · have h1 : ¬ p.1 = p.2 := ne_of_lt h
    have h2 : ¬ p.2 < p.1 := not_lt.mpr (le_of_lt h)
    simp [h, h1, h2]
  · have h1 : ¬ p.1 < p.2 := by simp [h]
    have h2 : ¬ p.2 < p.1 := by simp [h]
    simp [h, h1, h2]
  · have h1 : ¬ p.1 < p.2 := not_lt.mpr (le_of_lt h)
    have h2 : ¬ p.1 = p.2 := ne_of_gt h
    simp [h, h1, h2]

lemma relOf_converse (a b c : Bool) :
    applyOp .converse (relOf (a, b, c)) (relOf (a, b, c)) = relOf (c, b, a) := by
  ext p
  simp only [applyOp, relOf, Set.mem_setOf_eq, Prod.swap]
  constructor
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨h.1.symm, h.2⟩)
    · exact Or.inl h
  · rintro (h | h | h)
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl ⟨h.1.symm, h.2⟩)
    · exact Or.inl h

lemma relOf_comp (a b c a' b' c' : Bool) :
    applyOp .comp (relOf (a, b, c)) (relOf (a', b', c')) =
      relOf ((a && a') || (a && b') || (a && c') || (b && a') || (c && a'),
             (a && c') || (b && b') || (c && a'),
             (c && c') || (c && b') || (c && a') || (b && c') || (a && c')) := by
  ext ⟨x, z⟩
  simp only [applyOp, relOf, Set.mem_setOf_eq, Bool.or_eq_true, Bool.and_eq_true]
  rcases lt_trichotomy x z with hxz | hxz | hxz
  · have h1 : ¬ x = z := ne_of_lt hxz
    have h2 : ¬ z < x := not_lt.mpr (le_of_lt hxz)
    simp only [hxz, h1, h2, true_and, false_and, or_false]
    constructor
    · rintro ⟨y, hy1, hy2⟩
      rcases hy1 with ⟨hxy, ha⟩ | ⟨rfl, hb⟩ | ⟨hyx, hc⟩ <;>
        rcases hy2 with ⟨hyz, ha'⟩ | ⟨rfl, hb'⟩ | ⟨hzy, hc'⟩
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨ha, ha'⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨ha, hb'⟩)))
      · exact Or.inl (Or.inl (Or.inr ⟨ha, hc'⟩))
      · exact Or.inl (Or.inr ⟨hb, ha'⟩)
      · exact absurd rfl h1
      · exact absurd hzy h2
      · exact Or.inr ⟨hc, ha'⟩
      · exact absurd hyx h2
      · exact absurd (lt_trans hzy hyx) h2
    · rintro ((((⟨ha, ha'⟩ | ⟨ha, hb'⟩) | ⟨ha, hc'⟩) | ⟨hb, ha'⟩) | ⟨hc, ha'⟩)
      · refine ⟨(x + z) / 2, Or.inl ⟨by linarith, ha⟩, Or.inl ⟨by linarith, ha'⟩⟩
      · refine ⟨z, Or.inl ⟨hxz, ha⟩, Or.inr (Or.inl ⟨rfl, hb'⟩)⟩
      · refine ⟨z + 1, Or.inl ⟨by linarith, ha⟩, Or.inr (Or.inr ⟨by linarith, hc'⟩)⟩
      · refine ⟨x, Or.inr (Or.inl ⟨rfl, hb⟩), Or.inl ⟨hxz, ha'⟩⟩
      · refine ⟨x - 1, Or.inr (Or.inr ⟨by linarith, hc⟩), Or.inl ⟨by linarith, ha'⟩⟩
  · subst hxz
    simp only [lt_irrefl, false_and, true_and, false_or, or_false]
    constructor
    · rintro ⟨y, hy1, hy2⟩
      rcases hy1 with ⟨hxy, ha⟩ | ⟨rfl, hb⟩ | ⟨hyx, hc⟩ <;>
        rcases hy2 with ⟨hyx', ha'⟩ | ⟨hxyeq, hb'⟩ | ⟨hxy', hc'⟩
      · exact absurd (lt_trans hxy hyx') (lt_irrefl _)
      · exact absurd (hxyeq ▸ hxy) (lt_irrefl _)
      · exact Or.inl (Or.inl ⟨ha, hc'⟩)
      · exact absurd hyx' (lt_irrefl _)
      · exact Or.inl (Or.inr ⟨hb, hb'⟩)
      · exact absurd hxy' (lt_irrefl _)
      · exact Or.inr ⟨hc, ha'⟩
      · exact absurd (hxyeq ▸ hyx) (lt_irrefl _)
      · exact absurd (lt_trans hxy' hyx) (lt_irrefl _)
    · rintro ((⟨ha, hc'⟩ | ⟨hb, hb'⟩) | ⟨hc, ha'⟩)
      · refine ⟨x + 1, Or.inl ⟨by linarith, ha⟩, Or.inr (Or.inr ⟨by linarith, hc'⟩)⟩
      · refine ⟨x, Or.inr (Or.inl ⟨rfl, hb⟩), Or.inr (Or.inl ⟨rfl, hb'⟩)⟩
      · refine ⟨x - 1, Or.inr (Or.inr ⟨by linarith, hc⟩), Or.inl ⟨by linarith, ha'⟩⟩
  · have h1 : ¬ x < z := not_lt.mpr (le_of_lt hxz)
    have h2 : ¬ x = z := ne_of_gt hxz
    simp only [hxz, h1, h2, true_and, false_and, false_or]
    constructor
    · rintro ⟨y, hy1, hy2⟩
      rcases hy1 with ⟨hxy, ha⟩ | ⟨rfl, hb⟩ | ⟨hyx, hc⟩ <;>
        rcases hy2 with ⟨hyz, ha'⟩ | ⟨rfl, hb'⟩ | ⟨hzy, hc'⟩
      · exact absurd (lt_trans hxy hyz) h1
      · exact absurd hxy h1
      · exact Or.inr ⟨ha, hc'⟩
      · exact absurd hyz h1
      · exact absurd rfl h2
      · exact Or.inl (Or.inr ⟨hb, hc'⟩)
      · exact Or.inl (Or.inl (Or.inr ⟨hc, ha'⟩))
      · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hc, hb'⟩)))
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨hc, hc'⟩)))
    · rintro ((((⟨hc, hc'⟩ | ⟨hc, hb'⟩) | ⟨hc, ha'⟩) | ⟨hb, hc'⟩) | ⟨ha, hc'⟩)
      · refine ⟨(x + z) / 2, Or.inr (Or.inr ⟨by linarith, hc⟩), Or.inr (Or.inr ⟨by linarith, hc'⟩)⟩
      · refine ⟨z, Or.inr (Or.inr ⟨hxz, hc⟩), Or.inr (Or.inl ⟨rfl, hb'⟩)⟩
      · refine ⟨z - 1, Or.inr (Or.inr ⟨by linarith, hc⟩), Or.inl ⟨by linarith, ha'⟩⟩
      · refine ⟨x, Or.inr (Or.inl ⟨rfl, hb⟩), Or.inr (Or.inr ⟨hxz, hc'⟩)⟩
      · refine ⟨x + 1, Or.inl ⟨by linarith, ha⟩, Or.inr (Or.inr ⟨by linarith, hc'⟩)⟩

lemma ptAlg_closed (sig : Set Op) : Closed sig ptAlg := by
  intro op _ R hR S hS
  rcases hR with ⟨⟨a, b, c⟩, rfl⟩
  rcases hS with ⟨⟨a', b', c'⟩, rfl⟩
  cases op with
  | empty => exact ⟨(false, false, false), relOf_empty⟩
  | full => exact ⟨(true, true, true), relOf_univ⟩
  | neg => exact ⟨(!a, !b, !c), (relOf_neg a b c).symm⟩
  | join => exact ⟨(a || a', b || b', c || c'), (relOf_union a b c a' b' c').symm⟩
  | meet => exact ⟨(a && a', b && b', c && c'), (relOf_inter a b c a' b' c').symm⟩
  | identity => exact ⟨(false, true, false), relOf_id⟩
  | converse => exact ⟨(c, b, a), (relOf_converse a b c).symm⟩
  | comp => exact ⟨_, (relOf_comp a b c a' b' c').symm⟩

lemma empty_eq_empty_of_comp {α : Type} {E : Rel α}
    (hne : E ≠ Eᶜ)
    (h1 : applyOp .comp E Eᶜ = E)
    (h2 : applyOp .comp Eᶜ E = E)
    (h3 : applyOp .comp E E = E) : E = ∅ := by
  have hEc : Eᶜ.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    have hE : E = ∅ := by
      rw [← h1, h]
      ext p
      simp [applyOp]
    exact hne (hE.trans h.symm)
  ext ⟨x, y⟩
  simp only [Set.mem_empty_iff_false, iff_false]
  intro hxy
  rcases hEc with ⟨⟨u, v⟩, huv⟩
  by_cases hux : (u, x) ∈ E
  · by_cases hxv : (x, v) ∈ E
    · have : (u, v) ∈ applyOp .comp E E := ⟨x, hux, hxv⟩
      rw [h3] at this
      exact huv this
    · have : (u, v) ∈ applyOp .comp E Eᶜ := ⟨x, hux, hxv⟩
      rw [h1] at this
      exact huv this
  · have huy : (u, y) ∈ E := by
      rw [← h2]
      exact ⟨x, hux, hxy⟩
    by_cases hyv : (y, v) ∈ E
    · have : (u, v) ∈ applyOp .comp E E := ⟨y, huy, hyv⟩
      rw [h3] at this
      exact huv this
    · have : (u, v) ∈ applyOp .comp E Eᶜ := ⟨y, huy, hyv⟩
      rw [h1] at this
      exact huv this

lemma no_finite_dense_strict {n : ℕ} (hn : 0 < n) (L : Rel (Fin n))
    (htrans : ∀ x y z, (x, y) ∈ L → (y, z) ∈ L → (x, z) ∈ L)
    (hstep : ∀ x, ∃ y, (x, y) ∈ L ∧ (y, x) ∉ L) : False := by
  choose step hstepL hstepN using hstep
  let seq : ℕ → Fin n := Nat.rec ⟨0, hn⟩ (fun _ x => step x)
  have hchain : ∀ i d, (seq i, seq (i + d + 1)) ∈ L ∧ (seq (i + d + 1), seq i) ∉ L := by
    intro i d
    induction d with
    | zero => exact ⟨hstepL (seq i), hstepN (seq i)⟩
    | succ d ih =>
      refine ⟨htrans _ _ _ ih.1 (hstepL (seq (i + d + 1))), ?_⟩
      intro hback
      exact hstepN (seq (i + d + 1)) (htrans _ _ _ hback ih.1)
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite seq
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h := hchain i d
    rw [heq] at h
    exact h.2 h.1
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hlt
    have h := hchain j d
    rw [heq] at h
    exact h.2 h.1

end OMA.P_arxiv_2111_01213

theorem OMA.solution : type_of% @OMA.S_arxiv_2111_01213.main := by
  intro sig hneg hcomp
  refine ⟨ℚ, OMA.P_arxiv_2111_01213.ptAlg, Set.finite_range _,
    ⟨_, ⟨(false, false, false), rfl⟩⟩, OMA.P_arxiv_2111_01213.ptAlg_closed sig, ?_⟩
  rintro ⟨n, f, hf⟩
  let rE : OMA.P_arxiv_2111_01213.ptAlg := ⟨∅, ⟨(false, false, false), OMA.P_arxiv_2111_01213.relOf_empty⟩⟩
  let rU : OMA.P_arxiv_2111_01213.ptAlg := ⟨Set.univ, ⟨(true, true, true), OMA.P_arxiv_2111_01213.relOf_univ⟩⟩
  let rL : OMA.P_arxiv_2111_01213.ptAlg := ⟨OMA.P_arxiv_2111_01213.relOf (true, false, false), ⟨_, rfl⟩⟩
  let rLc : OMA.P_arxiv_2111_01213.ptAlg := ⟨OMA.P_arxiv_2111_01213.relOf (false, true, true), ⟨_, rfl⟩⟩
  have hEU : rE ≠ rU := by
    intro h
    have h0 : (0, 0) ∈ (rE : Rel ℚ) := by
      rw [h]
      trivial
    exact h0
  have hn : 0 < n := by
    by_contra h
    have h0 : n = 0 := Nat.eq_zero_of_not_pos h
    subst h0
    have hfeq : f rE = f rU := by
      ext ⟨x, _⟩
      exact Fin.elim0 x
    exact hEU (f.injective hfeq)
  have hfU : f rU = (f rE)ᶜ := by
    have h1 := hf .neg hneg rE rE
    have hsub : (⟨applyOp .neg rE.val rE.val,
        OMA.P_arxiv_2111_01213.ptAlg_closed sig .neg hneg rE.val rE.property rE.val rE.property⟩ :
        OMA.P_arxiv_2111_01213.ptAlg) = rU := by
      apply Subtype.ext
      simp [rE, rU, applyOp]
    rw [hsub] at h1
    exact h1
  have hEempty : f rE = ∅ := by
    apply OMA.P_arxiv_2111_01213.empty_eq_empty_of_comp
    · rw [← hfU]
      exact fun h => hEU (f.injective h)
    · rw [← hfU, ← hf .comp hcomp rE rU]
      congr 1
      apply Subtype.ext
      ext p
      simp [rE, rU, applyOp]
    · rw [← hfU, ← hf .comp hcomp rU rE]
      congr 1
      apply Subtype.ext
      ext p
      simp [rE, rU, applyOp]
    · rw [← hf .comp hcomp rE rE]
      congr 1
      apply Subtype.ext
      ext p
      simp [rE, applyOp]
  have hUuniv : f rU = Set.univ := by
    rw [hfU, hEempty, Set.compl_empty]
  have hfLc : f rLc = (f rL)ᶜ := by
    have h1 := hf .neg hneg rL rL
    have hsub : (⟨applyOp .neg rL.val rL.val,
        OMA.P_arxiv_2111_01213.ptAlg_closed sig .neg hneg rL.val rL.property rL.val rL.property⟩ :
        OMA.P_arxiv_2111_01213.ptAlg) = rLc := by
      apply Subtype.ext
      simpa [rL, rLc, applyOp] using OMA.P_arxiv_2111_01213.relOf_neg true false false
    rw [hsub] at h1
    exact h1
  have hLcompL : applyOp .comp (f rL) (f rL) = f rL := by
    rw [← hf .comp hcomp rL rL]
    congr 1
    apply Subtype.ext
    simpa [rL] using OMA.P_arxiv_2111_01213.relOf_comp true false false true false false
  have hLcompLc : applyOp .comp (f rL) (f rL)ᶜ = Set.univ := by
    rw [← hfLc, ← hf .comp hcomp rL rLc, ← hUuniv]
    congr 1
    apply Subtype.ext
    have hc := OMA.P_arxiv_2111_01213.relOf_comp true false false false true true
    simpa [rL, rLc, rU, OMA.P_arxiv_2111_01213.relOf_univ] using hc
  apply OMA.P_arxiv_2111_01213.no_finite_dense_strict hn (f rL)
  · intro x y z hxy hyz
    rw [← hLcompL]
    exact ⟨y, hxy, hyz⟩
  · intro x
    have hx : (x, x) ∈ applyOp .comp (f rL) (f rL)ᶜ := by
      rw [hLcompLc]
      trivial
    exact hx
