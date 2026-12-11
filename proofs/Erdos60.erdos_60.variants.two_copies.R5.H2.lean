import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R5

/-! # One-vertex extensions and four-cycles

Credit: @para1lel. -/

namespace FourExtend
open SimpleGraph
variable {V : Type*} {C : SimpleGraph V}

/-- All edges inside S have the same two endpoints. -/
def OneEdge (C : SimpleGraph V) (S : Finset V) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, C.Adj a b ∧ ∀ x ∈ S, ∀ y ∈ S, C.Adj x y →
    (x = a ∧ y = b) ∨ (x = b ∧ y = a)

theorem oneEdge_iff_private (S : Finset V) : OneEdge C S ↔
    ∃ (I : Finset V) (a : V) (ha : a ∉ I), S = I.cons a ha ∧ C.IsIndepSet I ∧
      ∃! b : V, b ∈ I ∧ C.Adj a b := by
  classical
  constructor
  · rintro ⟨a,ha,b,hb,hab,hu⟩
    let I := S.erase a
    have hm {x : V} : x ∈ I ↔ x ≠ a ∧ x ∈ S := Finset.mem_erase
    have hI : a ∉ I := by simp [I]
    refine ⟨I,a,hI,?_,?_,b,⟨hm.mpr ⟨hab.ne.symm,hb⟩,hab⟩,?_⟩
    · ext t; by_cases h : t = a <;> simp_all [I]
    · intro x hx y hy _ hxy
      rcases hu x (hm.mp hx).2 y (hm.mp hy).2 hxy with h | h
      · exact (hm.mp hx).1 h.1
      · exact (hm.mp hy).1 h.2
    · rintro t ⟨ht,hat⟩
      rcases hu a ha t (hm.mp ht).2 hat with h | h
      · exact h.2
      · exact (hab.ne h.1).elim
  · rintro ⟨I,a,ha,rfl,hi,b,⟨hb,hab⟩,hu⟩
    refine ⟨a,by simp,b,by simp [hb],hab,?_⟩
    intro x hx y hy hxy
    rcases Finset.mem_cons.mp hx with ex | hx'
    · subst x
      rcases Finset.mem_cons.mp hy with ey | hy'
      · exact (hxy.ne ey.symm).elim
      · exact Or.inl ⟨rfl,hu _ ⟨hy',hxy⟩⟩
    · rcases Finset.mem_cons.mp hy with ey | hy'
      · subst y
        exact Or.inr ⟨hu _ ⟨hx',hxy.symm⟩,rfl⟩
      · exact (hi hx' hy' hxy.ne hxy).elim

end FourExtend

namespace FourExtend
open SimpleGraph
variable {V : Type*}

/-- Two vertices conflict if they have an available common neighbor in T. -/
def conflict (F : SimpleGraph V) (T : Set V) : SimpleGraph V where
  Adj x y := x ≠ y ∧ ∃ t ∈ T, F.Adj t x ∧ F.Adj t y
  symm := ⟨fun _ _ ⟨h,t,ht,hx,hy⟩ => ⟨h.symm,t,ht,hy,hx⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

abbrev Witness (F : SimpleGraph V) (T S : Set V) :=
  Σ t : V, {p : Sym2 V // t ∈ T ∧ ¬p.IsDiag ∧ ∀ x ∈ p, x ∈ S ∧ F.Adj t x}

private def witnessOf {F : SimpleGraph V} {T S : Set V} {t a b : V}
    (ht : t ∈ T) (hab : a ≠ b) (ha : a ∈ S) (hb : b ∈ S) (h1 : F.Adj t a) (h2 : F.Adj t b) : Witness F T S :=
  ⟨t,s(a,b),ht,hab,by
    intro x hx
    rcases Sym2.mem_iff.mp hx with h | h
    · simpa only [h] using And.intro ha h1
    · simpa only [h] using And.intro hb h2⟩

private theorem ends {F : SimpleGraph V} {T S : Set V} (w : Witness F T S) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ F.Adj w.1 a ∧ F.Adj w.1 b ∧ w.2.val = s(a,b) := by
  obtain ⟨t,p,ht,hd,h⟩ := w
  induction p using Sym2.inductionOn with
  | _ a b =>
    have ha := h a (Sym2.mem_mk_left a b)
    have hb := h b (Sym2.mem_mk_right a b)
    exact ⟨a,ha.1,b,hb.1,hd,ha.2,hb.2,rfl⟩

theorem empty_iff_independent (F : SimpleGraph V) (T S : Set V) :
    IsEmpty (Witness F T S) ↔ (conflict F T).IsIndepSet S := by
  constructor
  · intro he a ha b hb hn hc
    obtain ⟨_,t,ht,h1,h2⟩ := hc
    exact he.false (witnessOf ht hn ha hb h1 h2)
  · intro hi; constructor; intro w
    obtain ⟨a,ha,b,hb,hn,h1,h2,_⟩ := ends w
    exact hi ha hb hn ⟨hn,w.1,w.2.property.1,h1,h2⟩

theorem one_iff (F : SimpleGraph V) (T : Set V) (S : Finset V) :
    (∃ w : Witness F T S, ∀ v, v = w) ↔
      OneEdge (conflict F T) S ∧ ∀ a ∈ S, ∀ b ∈ S, a ≠ b →
        Set.Subsingleton {t | t ∈ T ∧ F.Adj t a ∧ F.Adj t b} := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨a,ha,b,hb,hn,h1,h2,he⟩ := ends w
    refine ⟨⟨a,ha,b,hb,⟨hn,w.1,w.2.property.1,h1,h2⟩,?_⟩,?_⟩
    · intro x hx y hy hxy
      obtain ⟨hne,t,ht,hx',hy'⟩ := hxy
      have eq := congrArg (fun v : Witness F T S => v.2.val) (hw (witnessOf ht hne hx hy hx' hy'))
      exact Sym2.eq_iff.mp (eq.trans he)
    · intro x hx y hy hne t ht u hu
      exact congrArg Sigma.fst ((hw (witnessOf ht.1 hne hx hy ht.2.1 ht.2.2)).trans
        (hw (witnessOf hu.1 hne hx hy hu.2.1 hu.2.2)).symm)
  · rintro ⟨⟨a,ha,b,hb,⟨hn,t,ht,h1,h2⟩,hu⟩,hs⟩
    refine ⟨witnessOf ht hn ha hb h1 h2,?_⟩
    intro v
    obtain ⟨x,hx,y,hy,hne,hx',hy',he⟩ := ends v
    have hpair : s(x,y) = s(a,b) := Sym2.eq_iff.mpr (hu x hx y hy ⟨hne,v.1,v.2.property.1,hx',hy'⟩)
    have hp := he.trans hpair
    have hmem := v.2.property.2.2
    rw [hp] at hmem
    have ht' := hs a ha b hb hn (show v.1 ∈ _ from ⟨v.2.property.1,(hmem a (Sym2.mem_mk_left a b)).2,(hmem b (Sym2.mem_mk_right a b)).2⟩) (show t ∈ _ from ⟨ht,h1,h2⟩)
    cases v with
    | mk u p => dsimp at ht' hp; subst u; congr 1; exact Subtype.ext hp

end FourExtend

namespace FourExtend
open SimpleGraph
variable {V : Type*}

/-- A single rooted square enlarges an independent attachment by exactly one vertex. -/
theorem private_budget [Finite V] (F : SimpleGraph V) (S : Finset V)
    (h : Nat.card (Witness F Set.univ S) = 1) :
    ∃ (I : Finset V) (a : V), a ∉ I ∧ S.card = I.card + 1 ∧
      (conflict F Set.univ).IsIndepSet I ∧ ∃! b : V, b ∈ I ∧ (conflict F Set.univ).Adj a b := by
  have he := ((one_iff F Set.univ S).mp (Nat.card_eq_one_iff_exists.mp h)).1
  obtain ⟨I,a,ha,rfl,hi,hb⟩ := (oneEdge_iff_private S).mp he
  exact ⟨I,a,ha,Finset.card_cons _ ,hi,hb⟩


end FourExtend

open FourExtend SimpleGraph

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R5.H2 := by
  classical
  intro V _ F S hs
  have hw : Nat.card (Witness F Set.univ S) = 1 := by simpa [Witness] using hs
  obtain ⟨I,a,ha,hc,hi,b,⟨hb,hadj⟩,hu⟩ := private_budget F S hw
  refine ⟨I,a,ha,hc,?_,b,⟨hb,?_⟩,?_⟩
  · intro x hx y hy hn ⟨t,ht,ht'⟩
    exact hi hx hy hn ⟨hn,t,Set.mem_univ _,ht,ht'⟩
  · obtain ⟨_,t,_,h1,h2⟩ := hadj
    exact ⟨t,h1,h2⟩
  · rintro y ⟨hy,t,h1,h2⟩
    exact hu _ ⟨hy,fun h => ha (h ▸ hy),t,Set.mem_univ _,h1,h2⟩

