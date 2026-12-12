import OMAReductions.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-! Normalize the matching at q13 under the full 8-element symmetry group (rows and column involution (0 2)(1 3)) preserving q23 (involution) and q01 (![2, 3, 0, 1]). -/
-- Reduction Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1 of step Erdos723.erdos_723.variants.leq_11.R1.H2.R2.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3

namespace OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1

open Finset
open scoped Classical

private abbrev F := Fin 4
private abbrev L := F ⊕ F
private abbrev Q := {e : F × F // e.1 < e.2}
private abbrev P := ((F × F) ⊕ (Unit ⊕ (Q ⊕ ((F × Fin 6) ⊕ (F × F))))) ⊕ Fin 48
private abbrev Line := L ⊕ Fin 72
private abbrev Inc := Line → P → Bool

private def g (a b : F) : P := .inl (.inl (a, b))
private def quad : P := .inl (.inr (.inl ()))
private def q (e : Q) : P := .inl (.inr (.inr (.inl e)))
private def q01 : P := q ⟨(0, 1), by decide⟩
private def q13 : P := q ⟨(1, 3), by decide⟩
private def q23 : P := q ⟨(2, 3), by decide⟩
private def rv (b : F) (i : Fin 6) : P := .inl (.inr (.inr (.inr (.inl (b, i)))))
private def cv (b : F) (i : F) : P := .inl (.inr (.inr (.inr (.inr (b, i)))))
private def r (a : F) : Line := .inl (.inl a)
private def c (a : F) : Line := .inl (.inr a)
private def m (i : Fin 72) : Line := .inr i
private def first (a : F) : Fin 72 := ⟨a.val, by omega⟩

private def U : Finset P := univ.filter fun p => ∃ a b : F, p = g a b
private def A (M : Inc) (p : P) := (univ.filter fun l : L => M (.inl l) p = true).card
private def B (M : Inc) (p : P) := (univ.filter fun l : Fin 72 => M (m l) p = true).card

private def Counterexample (M : Inc) (extra : Inc → Prop) : Prop :=
    (∀ l, (univ.filter fun p => M l p = true).card = 11) ∧
    (∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2) ∧
    (∀ p ∈ U, A M p = 2 ∧ B M p = 9) ∧
    (∀ p ∉ U, 2 * A M p + B M p = 8) ∧
    (∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true) ∧
    (∀ p t, p ≠ t → ∀ l k, M l p = true → M l t = true → M k p = true → M k t = true → l = k) ∧
    (∀ a b j, M (r a) (g b j) = decide (a = b)) ∧
    (∀ a b j, M (c a) (g j b) = decide (a = b)) ∧
    (∀ a, M (r a) quad = true ∧ M (c a) quad = false) ∧
    (∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) ∧
    (∀ a b i, M (r a) (rv b i) = decide (a = b) ∧ M (c a) (rv b i) = false) ∧
    (∀ a b i, M (r a) (cv b i) = false ∧ M (c a) (cv b i) = decide (a = b)) ∧
    (∀ a i, M (.inl a) (.inr i) = false) ∧ extra M

private def Claim (extra : Inc → Prop) : Prop :=
  ¬ ∃ M : Inc, Counterexample M extra

private def Anchor (seed : F → F) (M : Inc) : Prop :=
  ∀ a, M (m (first a)) q23 = true ∧
    M (m (first a)) (g a 0) = true ∧ M (m (first a)) (g (seed a) 1) = true

private def Opposite (perm : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q01 = true ∧
    M (m b) (g a 2) = true ∧ M (m b) (g (perm a) 3) = true

private def MatchQ13 (perm : F → F) (M : Inc) : Prop :=
  ∀ a, ∃ b : Fin 72, M (m b) q13 = true ∧
    M (m b) (g a 0) = true ∧ M (m b) (g (perm a) 2) = true

private def Refined3 (seed opp cross : F → F) : Prop :=
  Claim fun M => Anchor seed M ∧ Opposite opp M ∧ MatchQ13 cross M

private theorem match_q13 {M : Inc}
    (sec : ∀ b : Fin 72, (U.filter fun p => M (m b) p = true).card = 2)
    (outside : ∀ p ∉ U, 2 * A M p + B M p = 8)
    (pairs : ∀ l k, l ≠ k → ∃! p, M l p = true ∧ M k p = true)
    (rows : ∀ a b j, M (r a) (g b j) = decide (a = b))
    (cols : ∀ a b j, M (c a) (g j b) = decide (a = b))
    (atQ : ∀ a (e : Q), M (r a) (q e) = false ∧
      M (c a) (q e) = decide (a = e.1.1 ∨ a = e.1.2)) :
    ∃ π : Equiv.Perm F, (∀ a, π a ≠ a) ∧ MatchQ13 π M := by
  have unique {l k : Line} (ne : l ≠ k) {p t : P}
      (hlp : M l p = true) (hkp : M k p = true)
      (hlt : M l t = true) (hkt : M k t = true) : p = t :=
    (pairs l k ne).unique ⟨hlp, hkp⟩ ⟨hlt, hkt⟩
  have ng (a b : F) : g a b ≠ q13 := by simp [g, q13, q]
  have hU : q13 ∉ U := by simp [U, ng, Ne.symm]
  have support : (univ.filter fun l : L => M (.inl l) q13 = true) =
      {Sum.inr 1, Sum.inr 3} := by
    ext l
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
    cases l with
    | inl a =>
      have h : M (r a) q13 = false := (atQ a ⟨(1, 3), by decide⟩).1
      change M (r a) q13 = true ↔ _
      simp [h]
    | inr a =>
      have h : M (c a) q13 = decide (a = 1 ∨ a = 3) := (atQ a ⟨(1, 3), by decide⟩).2
      change M (c a) q13 = true ↔ _
      simp [h]
  have hA : A M q13 = 2 := by rw [A, support, card_pair (by decide)]
  let S := univ.filter fun b : Fin 72 => M (m b) q13 = true
  have hS : S.card = 4 := by
    have h := outside q13 hU
    change 2 * A M q13 + S.card = 8 at h
    omega
  have at13 (b : ↥S) : M (m b.1) q13 = true := (mem_filter.mp b.2).2
  have endpointCol (b : ↥S) {a j : F} (on : M (m b.1) (g a j) = true) : j = 0 ∨ j = 2 := by
    have no13 (k : F) (hk : k = 1 ∨ k = 3) (eq : j = k) : False := by
      subst j
      exact ng a k (unique (by simp [c, m]) (by simp [cols]) on
        ((atQ k ⟨(1, 3), by decide⟩).2.trans (by simp [hk])) (at13 b))
    have key : ∀ j : F, (j = 1 ∨ j = 3) ∨ (j = 0 ∨ j = 2) := by decide
    rcases key j with bad | good
    · exact (no13 j bad rfl).elim
    · exact good
  have endpoints (b : ↥S) : ∃ a d : F, a ≠ d ∧
      M (m b.1) (g a 0) = true ∧ M (m b.1) (g d 2) = true := by
    obtain ⟨x, y, ne, hxy⟩ := card_eq_two.mp (sec b.1)
    have hx : x ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    have hy : y ∈ U.filter (fun p => M (m b.1) p = true) := by rw [hxy]; simp
    obtain ⟨hxU, hax⟩ := mem_filter.mp hx
    obtain ⟨hyU, hdy⟩ := mem_filter.mp hy
    obtain ⟨a, j, rfl⟩ := (mem_filter.mp hxU).2
    obtain ⟨d, k, rfl⟩ := (mem_filter.mp hyU).2
    have hneRow : a ≠ d := by
      rintro rfl
      exact ne (unique (l := r a) (by simp [r, m]) (by simp [rows]) hax (by simp [rows]) hdy)
    have hneCol : j ≠ k := by
      rintro rfl
      exact ne (unique (l := c j) (by simp [c, m]) (by simp [cols]) hax (by simp [cols]) hdy)
    rcases endpointCol b hax with rfl | rfl <;> rcases endpointCol b hdy with rfl | rfl
    · exact (hneCol rfl).elim
    · exact ⟨a, d, hneRow, hax, hdy⟩
    · exact ⟨d, a, hneRow.symm, hdy, hax⟩
    · exact (hneCol rfl).elim
  choose left right ends using endpoints
  have inject (f : ↥S → F) (j : F) (on : ∀ b, M (m b.1) (g (f b) j) = true) :
      Function.Injective f := by
    intro b d eq
    apply Subtype.ext
    by_contra ne
    exact ng (f b) j (unique (fun h => ne (Sum.inr.inj h))
      (on b) (by rw [eq]; exact on d) (at13 b) (at13 d))
  have cardS : Fintype.card ↥S = Fintype.card F := by rw [Fintype.card_coe, hS, Fintype.card_fin]
  let eL := Equiv.ofBijective left ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject left 0 (fun b => (ends b).2.1), cardS⟩)
  let eR := Equiv.ofBijective right ((Fintype.bijective_iff_injective_and_card _).mpr
    ⟨inject right 2 (fun b => (ends b).2.2), cardS⟩)
  refine ⟨eL.symm.trans eR, ?_, ?_⟩
  · intro a h
    exact (ends (eL.symm a)).1 ((eL.apply_symm_apply a).trans h.symm)
  · intro a
    let b := eL.symm a
    exact ⟨b.1, at13 b, (eL.apply_symm_apply a) ▸ (ends b).2.1, (ends b).2.2⟩

private def colEquiv (sw : Bool) : Equiv.Perm F :=
  if sw then (Equiv.swap 0 2).trans (Equiv.swap 1 3) else Equiv.refl F

private def qEquiv (sw : Bool) : Equiv.Perm Q :=
  if sw then
    (Equiv.swap ⟨(0, 1), by decide⟩ ⟨(2, 3), by decide⟩).trans
      (Equiv.swap ⟨(0, 3), by decide⟩ ⟨(1, 2), by decide⟩)
  else Equiv.refl Q

private theorem col_at_q : ∀ (sw : Bool) (a : F) (e : Q),
    (colEquiv sw a = (qEquiv sw e).1.1 ∨ colEquiv sw a = (qEquiv sw e).1.2) ↔
      (a = e.1.1 ∨ a = e.1.2) := by decide

private theorem col_values : ∀ sw : Bool,
    colEquiv sw 0 = (if sw then 2 else 0) ∧
      colEquiv sw 1 = (if sw then 3 else 1) ∧
      colEquiv sw 2 = (if sw then 0 else 2) ∧
      colEquiv sw 3 = (if sw then 1 else 3) := by decide

private theorem q_values : ∀ sw : Bool,
    qEquiv sw ⟨(0, 1), by decide⟩ = (if sw then ⟨(2, 3), by decide⟩ else ⟨(0, 1), by decide⟩) ∧
      qEquiv sw ⟨(1, 3), by decide⟩ = ⟨(1, 3), by decide⟩ ∧
      qEquiv sw ⟨(2, 3), by decide⟩ = (if sw then ⟨(0, 1), by decide⟩ else ⟨(2, 3), by decide⟩) := by
  decide

private def lightEquivId (ρ : Equiv.Perm F) : Equiv.Perm (Fin 72) :=
  ((finSumFinEquiv (m := 4) (n := 68)).symm.trans
    (Equiv.sumCongr ρ (Equiv.refl (Fin 68)))).trans finSumFinEquiv

private theorem light_first_id (ρ : Equiv.Perm F) (a : F) :
    lightEquivId ρ (first a) = first (ρ a) := by
  have h (x : F) : finSumFinEquiv (n := 68) (Sum.inl x) = first x := rfl
  rw [← h a, ← h (ρ a)]
  simp [lightEquivId]

private def swap4 (f : F → Fin 72) : Equiv.Perm (Fin 72) :=
  (Equiv.swap (first 0) (f 0)).trans
    ((Equiv.swap (first 1) (f 1)).trans
      ((Equiv.swap (first 2) (f 2)).trans
        (Equiv.swap (first 3) (f 3))))

private theorem swap4_first (f : F → Fin 72)
    (hinj : Function.Injective f) (hdisj : ∀ a b, f a ≠ first b) (a : F) :
    swap4 f (first a) = f a := by
  have h01 : first 0 ≠ first 1 := by decide
  have h02 : first 0 ≠ first 2 := by decide
  have h03 : first 0 ≠ first 3 := by decide
  have h12 : first 1 ≠ first 2 := by decide
  have h13 : first 1 ≠ first 3 := by decide
  have h23 : first 2 ≠ first 3 := by decide
  have hf01 : f 0 ≠ f 1 := fun h => by have := hinj h; revert this; decide
  have hf02 : f 0 ≠ f 2 := fun h => by have := hinj h; revert this; decide
  have hf03 : f 0 ≠ f 3 := fun h => by have := hinj h; revert this; decide
  have hf12 : f 1 ≠ f 2 := fun h => by have := hinj h; revert this; decide
  have hf13 : f 1 ≠ f 3 := fun h => by have := hinj h; revert this; decide
  have hf23 : f 2 ≠ f 3 := fun h => by have := hinj h; revert this; decide
  fin_cases a
  · simp [swap4, Equiv.swap_apply_of_ne_of_ne, hdisj, hf01, hf02, hf03]
  · simp [swap4, Equiv.swap_apply_of_ne_of_ne, h01.symm, (hdisj 0 1).symm,
      hdisj, hf12, hf13]
  · simp [swap4, Equiv.swap_apply_of_ne_of_ne, h02.symm, h12.symm,
      (hdisj 0 2).symm, (hdisj 1 2).symm, hdisj, hf23]
  · simp [swap4, Equiv.swap_apply_of_ne_of_ne, h03.symm, h13.symm, h23.symm,
      (hdisj 0 3).symm, (hdisj 1 3).symm, (hdisj 2 3).symm]

private def heavyEquiv (ρ : Equiv.Perm F) (sw : Bool) : Equiv.Perm L :=
  Equiv.sumCongr ρ (colEquiv sw)

private def pointEquiv (ρ : Equiv.Perm F) (sw : Bool) : Equiv.Perm P :=
  Equiv.sumCongr
    (Equiv.sumCongr (Equiv.prodCongr ρ (colEquiv sw))
      (Equiv.sumCongr (Equiv.refl Unit)
        (Equiv.sumCongr (qEquiv sw)
          (Equiv.sumCongr (Equiv.prodCongr ρ (Equiv.refl (Fin 6)))
            (Equiv.prodCongr (colEquiv sw) (Equiv.refl F))))))
    (Equiv.refl (Fin 48))

private theorem grid_equiv (ρ : Equiv.Perm F) (sw : Bool) (p : P) :
    pointEquiv ρ sw p ∈ U ↔ p ∈ U := by
  simp only [U, mem_filter, mem_univ, true_and]
  cases p with
  | inl p =>
    cases p with
    | inl ab =>
      rcases ab with ⟨a, b⟩
      simp [pointEquiv, g]
    | inr p => simp [pointEquiv, g]
  | inr p => simp [pointEquiv, g]

private theorem filter_card {X : Type} [Fintype X] (e : Equiv.Perm X)
    (test : X → Prop) [DecidablePred test] :
    (univ.filter fun p => test (e p)).card = (univ.filter test).card := by
  have h := filter_map (s := univ) (p := test) (f := e.toEmbedding)
  rw [map_univ_equiv] at h
  rw [h, card_map]
  rfl

private theorem transport {M : Inc} {seed opp target : F → F} (ρ : Equiv.Perm F) (sw : Bool)
    (commSeed : ∀ a, if sw then ρ (seed a) = opp (ρ a) else ρ (seed a) = seed (ρ a))
    (commOpp : ∀ a, if sw then ρ (opp a) = seed (ρ a) else ρ (opp a) = opp (ρ a))
    (π : Equiv.Perm F) (h13 : MatchQ13 π M)
    (align : ∀ a, if sw then π (ρ (target a)) = ρ a else π (ρ a) = ρ (target a))
    (valid : Counterexample M (fun N => Anchor seed N ∧ Opposite opp N)) :
    ∃ M' : Inc, Counterexample M' (fun N => Anchor seed N ∧ Opposite opp N ∧ MatchQ13 target N) := by
  obtain ⟨size, sec, inside, outside, intersect, shared, rows, cols, atQuad,
    atQ, atRow, atCol, atZero, anchor, opposite⟩ := valid
  have unique {l k : Line} (ne : l ≠ k) {p t : P}
      (hlp : M l p = true) (hkp : M k p = true)
      (hlt : M l t = true) (hkt : M k t = true) : p = t :=
    (intersect l k ne).unique ⟨hlp, hkp⟩ ⟨hlt, hkt⟩
  choose oppLine hopp using opposite
  have hoppInj : Function.Injective (fun a => oppLine (ρ a)) := by
    intro a b hab
    dsimp only at hab
    by_contra hne
    have hne' : ρ a ≠ ρ b := fun h => hne (ρ.injective h)
    have eq := unique (l := c 2) (k := m (oppLine (ρ a))) (by simp [c, m])
      (by simp [cols]) (hopp (ρ a)).2.1
      (by simp [cols]) (hab.symm ▸ (hopp (ρ b)).2.1)
    have : ρ a = ρ b := by simpa [g] using eq
    exact hne' this
  have hoppDisj : ∀ a b, oppLine (ρ a) ≠ first b := by
    intro a b hab
    have h1 : M (c 2) (g (ρ a) 2) = true := by simp [cols]
    have h2 : M (m (first b)) (g (ρ a) 2) = true := hab ▸ (hopp (ρ a)).2.1
    have h3 : M (c 2) q23 = true := (atQ 2 ⟨(2, 3), by decide⟩).2.trans (by decide)
    have h4 : M (m (first b)) q23 = true := (anchor b).1
    have eq := unique (by simp [c, m]) h1 h2 h3 h4
    exact (by simp [g, q23, q] : g (ρ a) 2 ≠ q23) eq
  let eLight : Equiv.Perm (Fin 72) := if sw then swap4 (fun a => oppLine (ρ a)) else lightEquivId ρ
  let eL : Equiv.Perm Line := Equiv.sumCongr (heavyEquiv ρ sw) eLight
  let eP : Equiv.Perm P := pointEquiv ρ sw
  let N : Inc := fun l p => M (eL l) (eP p)
  have grid (p : P) : eP p ∈ U ↔ p ∈ U := grid_equiv ρ sw p
  have heavy (p : P) : A N p = A M (eP p) :=
    filter_card (heavyEquiv ρ sw) (fun l : L => M (.inl l) (eP p) = true)
  have light (p : P) : B N p = B M (eP p) :=
    filter_card eLight (fun b : Fin 72 => M (m b) (eP p) = true)
  have onGrid (a b : F) : eP (g a b) = g (ρ a) (colEquiv sw b) := rfl
  have onQ01 : eP q01 = q (qEquiv sw ⟨(0, 1), by decide⟩) := rfl
  have onQ13 : eP q13 = q13 := congrArg q (q_values sw).2.1
  have onQ23 : eP q23 = q (qEquiv sw ⟨(2, 3), by decide⟩) := rfl
  refine ⟨N, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro l
    exact (filter_card eP fun p => M (eL l) p = true).trans (size _)
  · intro b
    have restrict (test : P → Prop) [DecidablePred test] :
        (univ.filter fun p => p ∈ U ∧ test p) = U.filter test := by ext p; simp
    have h := filter_card eP (fun p => p ∈ U ∧ M (eL (m b)) p = true)
    simp only [grid, restrict] at h
    exact h.trans (sec (eLight b))
  · intro p hp
    rw [heavy, light]
    exact inside _ ((grid p).2 hp)
  · intro p hp
    rw [heavy, light]
    exact outside _ (fun h => hp ((grid p).1 h))
  · intro l k ne
    obtain ⟨p, hp, uniq⟩ := intersect (eL l) (eL k) (fun h => ne (eL.injective h))
    refine ⟨eP.symm p, ?_, ?_⟩
    · simpa only [N, Equiv.apply_symm_apply] using hp
    · intro t ht
      exact eP.injective ((uniq _ ht).trans (eP.apply_symm_apply p).symm)
  · intro p t ne l k h₁ h₂ h₃ h₄
    exact eL.injective (shared (eP p) (eP t) (fun h => ne (eP.injective h)) _ _ h₁ h₂ h₃ h₄)
  · intro a b j
    change M (r (ρ a)) (g (ρ b) (colEquiv sw j)) = _
    simpa using rows (ρ a) (ρ b) (colEquiv sw j)
  · intro a b j
    change M (c (colEquiv sw a)) (g (ρ j) (colEquiv sw b)) = _
    simpa using cols (colEquiv sw a) (colEquiv sw b) (ρ j)
  · intro a
    exact ⟨(atQuad (ρ a)).1, (atQuad (colEquiv sw a)).2⟩
  · intro a e
    refine ⟨(atQ (ρ a) (qEquiv sw e)).1, ?_⟩
    change M (c (colEquiv sw a)) (q (qEquiv sw e)) = _
    simpa only [col_at_q] using (atQ (colEquiv sw a) (qEquiv sw e)).2
  · intro a b i
    refine ⟨?_, (atRow (colEquiv sw a) (ρ b) i).2⟩
    change M (r (ρ a)) (rv (ρ b) i) = _
    simpa using (atRow (ρ a) (ρ b) i).1
  · intro a b i
    refine ⟨(atCol (ρ a) (colEquiv sw b) i).1, ?_⟩
    change M (c (colEquiv sw a)) (cv (colEquiv sw b) i) = _
    simpa using (atCol (colEquiv sw a) (colEquiv sw b) i).2
  · intro a i
    exact atZero (heavyEquiv ρ sw a) i
  · intro a
    cases hsw : sw
    · change M (m (eLight (first a))) (eP q23) = true ∧
        M (m (eLight (first a))) (eP (g a 0)) = true ∧
        M (m (eLight (first a))) (eP (g (seed a) 1)) = true
      have heL : eLight (first a) = first (ρ a) := by
        simp [eLight, hsw, light_first_id]
      have hcs : ρ (seed a) = seed (ρ a) := by simpa [hsw] using commSeed a
      rw [heL, onQ23, (q_values sw).2.2, onGrid, onGrid,
        (col_values sw).1, (col_values sw).2.1, hsw, hcs]
      exact anchor (ρ a)
    · change M (m (eLight (first a))) (eP q23) = true ∧
        M (m (eLight (first a))) (eP (g a 0)) = true ∧
        M (m (eLight (first a))) (eP (g (seed a) 1)) = true
      have heL : eLight (first a) = oppLine (ρ a) := by
        simp [eLight, hsw, swap4_first _ hoppInj hoppDisj]
      have hcs : ρ (seed a) = opp (ρ a) := by simpa [hsw] using commSeed a
      rw [heL, onQ23, (q_values sw).2.2, onGrid, onGrid,
        (col_values sw).1, (col_values sw).2.1, hsw, hcs]
      exact hopp (ρ a)
  · intro a
    cases hsw : sw
    · refine ⟨eLight.symm (oppLine (ρ a)), ?_⟩
      change M (m (eLight (eLight.symm (oppLine (ρ a))))) (eP q01) = true ∧
        M (m (eLight (eLight.symm (oppLine (ρ a))))) (eP (g a 2)) = true ∧
        M (m (eLight (eLight.symm (oppLine (ρ a))))) (eP (g (opp a) 3)) = true
      have hco : ρ (opp a) = opp (ρ a) := by simpa [hsw] using commOpp a
      rw [Equiv.apply_symm_apply, onQ01, (q_values sw).1, onGrid, onGrid,
        (col_values sw).2.2.1, (col_values sw).2.2.2, hsw, hco]
      exact hopp (ρ a)
    · refine ⟨eLight.symm (first (ρ a)), ?_⟩
      change M (m (eLight (eLight.symm (first (ρ a))))) (eP q01) = true ∧
        M (m (eLight (eLight.symm (first (ρ a))))) (eP (g a 2)) = true ∧
        M (m (eLight (eLight.symm (first (ρ a))))) (eP (g (opp a) 3)) = true
      have hco : ρ (opp a) = seed (ρ a) := by simpa [hsw] using commOpp a
      rw [Equiv.apply_symm_apply, onQ01, (q_values sw).1, onGrid, onGrid,
        (col_values sw).2.2.1, (col_values sw).2.2.2, hsw, hco]
      exact anchor (ρ a)
  · intro a
    cases hsw : sw
    · obtain ⟨b, hbq, hb0, hb2⟩ := h13 (ρ a)
      refine ⟨eLight.symm b, ?_⟩
      change M (m (eLight (eLight.symm b))) (eP q13) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g a 0)) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g (target a) 2)) = true
      have hal : π (ρ a) = ρ (target a) := by simpa [hsw] using align a
      rw [Equiv.apply_symm_apply, onQ13, onGrid, onGrid,
        (col_values sw).1, (col_values sw).2.2.1, hsw]
      exact ⟨hbq, hb0, hal ▸ hb2⟩
    · obtain ⟨b, hbq, hb0, hb2⟩ := h13 (ρ (target a))
      refine ⟨eLight.symm b, ?_⟩
      change M (m (eLight (eLight.symm b))) (eP q13) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g a 0)) = true ∧
        M (m (eLight (eLight.symm b))) (eP (g (target a) 2)) = true
      have hal : π (ρ (target a)) = ρ a := by simpa [hsw] using align a
      rw [Equiv.apply_symm_apply, onQ13, onGrid, onGrid,
        (col_values sw).1, (col_values sw).2.2.1, hsw]
      exact ⟨hbq, hal ▸ hb2, hb0⟩

private def CoversSwap (seed opp : F → F) (reps : F → F → F) : Prop :=
  ∀ π : Equiv.Perm F, (∀ a, π a ≠ a) →
    ∃ (ρ : Equiv.Perm F) (sw : Bool) (i : F),
      (∀ a, if sw then ρ (seed a) = opp (ρ a) else ρ (seed a) = seed (ρ a)) ∧
      (∀ a, if sw then ρ (opp a) = seed (ρ a) else ρ (opp a) = opp (ρ a)) ∧
      (∀ a, if sw then π (ρ (reps i a)) = ρ a else π (ρ a) = ρ (reps i a))

private theorem reduce {seed opp : F → F} {reps : F → F → F} (covered : CoversSwap seed opp reps)
    (branches : ∀ i, Refined3 seed opp (reps i)) :
    Claim (fun M => Anchor seed M ∧ Opposite opp M) := by
  rintro ⟨M, valid⟩
  have constraints := valid
  obtain ⟨_, sec, _, outside, pairs, _, rows, cols, _, atQ, _⟩ := constraints
  obtain ⟨π, hπ, h13⟩ := match_q13 sec outside pairs rows cols atQ
  obtain ⟨ρ, sw, i, commSeed, commOpp, align⟩ := covered π hπ
  exact branches i (transport ρ sw commSeed commOpp π h13 align valid)

private def cycle (a : F) : F := a + 1
private def involution (a : F) : F := if a.val % 2 = 0 then a + 1 else a - 1
private def opp3 : F → F := ![2, 3, 0, 1]

private def h3Reps : F → F → F
  | 0 => involution
  | 1 => cycle
  | 2 => ![1, 3, 0, 2]
  | 3 => ![3, 2, 1, 0]

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem h3_covers : CoversSwap involution opp3 h3Reps := by
  unfold CoversSwap
  decide

def H1 : Prop := Refined3 involution opp3 (h3Reps 0)
def H2 : Prop := Refined3 involution opp3 (h3Reps 1)
def H3 : Prop := Refined3 involution opp3 (h3Reps 2)
def H4 : Prop := Refined3 involution opp3 (h3Reps 3)

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4
  change Claim (fun M => Anchor involution M ∧ Opposite opp3 M)
  exact reduce h3_covers (fun i =>
    Fin.cases h1 (Fin.cases h2 (Fin.cases h3 (Fin.cases h4 (fun j => j.elim0)))) i)

end OMA.R_Erdos723_erdos_723_variants_leq_11_R1_H2_R2_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1
