import OMAReductions.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1

/-!
In a special directed cycle no vertex can reach its predecessor along a
monochromatic path. In a three-colored tournament without a rainbow directed
triangle, such a cycle must have at least six vertices. For five vertices,
the diagonal orientations force either a monochromatic return path or four
distinct colors. The two residual cases distinguish whether a special
six-cycle exists.
-/

namespace OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1_H2_R1

open OMA.S_opg_monochromatic_reachability_vs_rainbow_triangles

private def Mono {V : Type} (G : Digraph V) (col : V → V → Fin 3) (u v : V) : Prop :=
  ∃ k : Fin 3, Relation.TransGen (fun x y => G.Adj x y ∧ col x y = k) u v

private def Rainbow {V : Type} (G : Digraph V) (col : V → V → Fin 3) : Prop :=
  ∃ a b c : V, G.Adj a b ∧ G.Adj b c ∧ G.Adj c a ∧
    col a b ≠ col b c ∧ col b c ≠ col c a ∧ col a b ≠ col c a

private def Cycle {V : Type} (G : Digraph V) (col : V → V → Fin 3) (n : ℕ) : Prop :=
  ∃ f : Fin (n + 1) → V, Function.Injective f ∧
    (∀ i : Fin n, G.Adj (f i.castSucc) (f i.succ)) ∧ G.Adj (f (Fin.last n)) (f 0) ∧
    (∀ i : Fin n, ¬ Mono G col (f i.succ) (f i.castSucc)) ∧ ¬ Mono G col (f 0) (f (Fin.last n))

private theorem mono_two {V : Type} {G : Digraph V} {col : V → V → Fin 3} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (he : col a b = col b c) : Mono G col a c :=
  ⟨col a b, (Relation.TransGen.single ⟨hab, rfl⟩).tail ⟨hbc, he.symm⟩⟩

private theorem mono_three {V : Type} {G : Digraph V} {col : V → V → Fin 3} {a b c d : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d)
    (habc : col a b = col b c) (hbcd : col b c = col c d) : Mono G col a d :=
  ⟨col a b, ((Relation.TransGen.single ⟨hab, rfl⟩).tail ⟨hbc, habc.symm⟩).tail
    ⟨hcd, (habc.trans hbcd).symm⟩⟩

private theorem triangle {V : Type} {G : Digraph V} {col : V → V → Fin 3} {a b c : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hba : ¬ Mono G col b a) (hcb : ¬ Mono G col c b) (hac : ¬ Mono G col a c) :
    Rainbow G col :=
  ⟨a, b, c, hab, hbc, hca, fun he => hac (mono_two hab hbc he),
    fun he => hba (mono_two hbc hca he), fun he => hcb (mono_two hca hab he.symm)⟩

private theorem equal_at_middle {V : Type} {G : Digraph V} {col : V → V → Fin 3} {a b c : V}
    (no : ¬ Rainbow G col) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a)
    (hba : ¬ Mono G col b a) (hcb : ¬ Mono G col c b) : col a b = col b c := by
  classical
  by_contra he
  apply no
  exact ⟨a, b, c, hab, hbc, hca, he, fun e => hba (mono_two hbc hca e),
    fun e => hcb (mono_two hca hab e.symm)⟩

private theorem cycle_three {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    (hc : Cycle G col 2) : Rainbow G col := by
  obtain ⟨f, _, arcs, close, reverse, reverseClose⟩ := hc
  exact triangle (arcs 0) (arcs 1) close (reverse 0) (reverse 1) reverseClose

private theorem cycle_four {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    (hT : IsTournament G) (hc : Cycle G col 3) : Rainbow G col := by
  classical
  obtain ⟨f, hi, arcs, close, reverse, reverseClose⟩ := hc
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  have hab : G.Adj a b := arcs 0
  have hbc : G.Adj b c := arcs 1
  have hcd : G.Adj c d := arcs 2
  have hda : G.Adj d a := close
  have hba : ¬ Mono G col b a := reverse 0
  have hcb : ¬ Mono G col c b := reverse 1
  have hdc : ¬ Mono G col d c := reverse 2
  have had : ¬ Mono G col a d := reverseClose
  have ac : a ≠ c := fun h => (by decide : (0 : Fin 4) ≠ 2) (hi h)
  have bd : b ≠ d := fun h => (by decide : (1 : Fin 4) ≠ 3) (hi h)
  have diag₁ : G.Adj c a ∨ G.Adj a c := by
    by_cases h : G.Adj a c
    · exact Or.inr h
    · exact Or.inl ((hT.2 c a ac.symm).mpr h)
  have diag₂ : G.Adj d b ∨ G.Adj b d := by
    by_cases h : G.Adj b d
    · exact Or.inr h
    · exact Or.inl ((hT.2 d b bd.symm).mpr h)
  by_contra hno
  rcases diag₁ with hca | hac <;> rcases diag₂ with hdb | hbd
  · exact had (mono_three hab hbc hcd (equal_at_middle hno hab hbc hca hba hcb)
      (equal_at_middle hno hbc hcd hdb hcb hdc))
  · exact hdc (mono_three hda hab hbc (equal_at_middle hno hda hab hbd had hba)
      (equal_at_middle hno hab hbc hca hba hcb))
  · exact hba (mono_three hbc hcd hda (equal_at_middle hno hbc hcd hdb hcb hdc)
      (equal_at_middle hno hcd hda hac hdc had))
  · exact hcb (mono_three hcd hda hab (equal_at_middle hno hcd hda hac hdc had)
      (equal_at_middle hno hda hab hbd had hba))

private theorem mono_four {V : Type} {G : Digraph V} {col : V → V → Fin 3} {a b c d e : V}
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hde : G.Adj d e)
    (h₁ : col a b = col b c) (h₂ : col b c = col c d) (h₃ : col c d = col d e) :
    Mono G col a e :=
  ⟨col a b, (((Relation.TransGen.single ⟨hab, rfl⟩).tail ⟨hbc, h₁.symm⟩).tail
    ⟨hcd, (h₁.trans h₂).symm⟩).tail ⟨hde, (h₁.trans (h₂.trans h₃)).symm⟩⟩

private theorem triangle_colors {V : Type} {G : Digraph V} {col : V → V → Fin 3} {a b c : V}
    (no : ¬ Rainbow G col) (hab : G.Adj a b) (hbc : G.Adj b c) (hca : G.Adj c a) :
    col a b = col b c ∨ col b c = col c a ∨ col a b = col c a := by
  classical
  by_contra h
  push Not at h
  exact no ⟨a, b, c, hab, hbc, hca, h.1, h.2.1, h.2.2⟩

private theorem three_backward {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    {a b c d e : V} (no : ¬ Rainbow G col)
    (ebc : G.Adj b c)
    (ecd : G.Adj c d)
    (ede : G.Adj d e)
    (eea : G.Adj e a)
    (edb : G.Adj d b)
    (eec : G.Adj e c)
    (ead : G.Adj a d)
    (ra : ¬ Mono G col b a)
    (rb : ¬ Mono G col c b)
    (rc : ¬ Mono G col d c)
    (rd : ¬ Mono G col e d)
    (re : ¬ Mono G col a e) : False := by
  have t0 := triangle_colors no ebc ecd edb
  have t1 := triangle_colors no ecd ede eec
  have t2 := triangle_colors no ead ede eea
  have p0 (h0 : col b c = col c d) (h1 : col c d = col d e) (h2 : col d e = col e a) : False :=
    ra (mono_four ebc ecd ede eea h0 h1 h2)
  have p1 (h : col c d = col d b) : False :=
    rb (mono_two ecd edb h)
  have p2 (h : col d e = col e c) : False :=
    rc (mono_two ede eec h)
  have p3 (h : col d b = col b c) : False :=
    rc (mono_two edb ebc h)
  have p4 (h : col e a = col a d) : False :=
    rd (mono_two eea ead h)
  have p5 (h : col e c = col c d) : False :=
    rd (mono_two eec ecd h)
  have p6 (h : col a d = col d e) : False :=
    re (mono_two ead ede h)
  grind

private theorem two_backward {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    {a b c d e : V} (no : ¬ Rainbow G col)
    (eab : G.Adj a b)
    (ebc : G.Adj b c)
    (ecd : G.Adj c d)
    (eca : G.Adj c a)
    (edb : G.Adj d b)
    (ece : G.Adj c e)
    (eeb : G.Adj e b)
    (ra : ¬ Mono G col b a)
    (rb : ¬ Mono G col c b)
    (rc : ¬ Mono G col d c)
    (rd : ¬ Mono G col e d)
    (re : ¬ Mono G col a e) : False := by
  have t0 := triangle_colors no eab ebc eca
  have t1 := triangle_colors no ebc ecd edb
  have t2 := triangle_colors no ebc ece eeb
  have p0 (h : col b c = col c a) : False :=
    ra (mono_two ebc eca h)
  have p1 (h : col c d = col d b) : False :=
    rb (mono_two ecd edb h)
  have p2 (h : col c e = col e b) : False :=
    rb (mono_two ece eeb h)
  have p3 (h : col c a = col a b) : False :=
    rb (mono_two eca eab h)
  have p4 (h : col d b = col b c) : False :=
    rc (mono_two edb ebc h)
  have p5 (h0 : col e b = col b c) (h1 : col b c = col c d) : False :=
    rd (mono_three eeb ebc ecd h0 h1)
  have p6 (h0 : col a b = col b c) (h1 : col b c = col c e) : False :=
    re (mono_three eab ebc ece h0 h1)
  grind

private theorem separated_backward {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    {a b c d e : V} (no : ¬ Rainbow G col)
    (eab : G.Adj a b)
    (ebc : G.Adj b c)
    (ecd : G.Adj c d)
    (ede : G.Adj d e)
    (eca : G.Adj c a)
    (ebd : G.Adj b d)
    (eec : G.Adj e c)
    (eda : G.Adj d a)
    (eeb : G.Adj e b)
    (ra : ¬ Mono G col b a)
    (rb : ¬ Mono G col c b)
    (rc : ¬ Mono G col d c)
    (rd : ¬ Mono G col e d)
    (re : ¬ Mono G col a e) : False := by
  have t0 := triangle_colors no eab ebc eca
  have t1 := triangle_colors no eab ebd eda
  have t2 := triangle_colors no ecd ede eec
  have t3 := triangle_colors no ebd ede eeb
  have p0 (h : col b c = col c a) : False :=
    ra (mono_two ebc eca h)
  have p1 (h : col b d = col d a) : False :=
    ra (mono_two ebd eda h)
  have p2 (h : col c a = col a b) : False :=
    rb (mono_two eca eab h)
  have p3 (h0 : col c d = col d e) (h1 : col d e = col e b) : False :=
    rb (mono_three ecd ede eeb h0 h1)
  have p4 (h : col d e = col e c) : False :=
    rc (mono_two ede eec h)
  have p5 (h0 : col d a = col a b) (h1 : col a b = col b c) : False :=
    rc (mono_three eda eab ebc h0 h1)
  have p6 (h : col e b = col b d) : False :=
    rd (mono_two eeb ebd h)
  have p7 (h : col e c = col c d) : False :=
    rd (mono_two eec ecd h)
  have p8 (h0 : col a b = col b c) (h1 : col b c = col c d) (h2 : col c d = col d e) : False :=
    re (mono_four eab ebc ecd ede h0 h1 h2)
  grind

private theorem one_backward {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    {a b c d e : V} (no : ¬ Rainbow G col)
    (eab : G.Adj a b)
    (ebc : G.Adj b c)
    (eca : G.Adj c a)
    (ebd : G.Adj b d)
    (ece : G.Adj c e)
    (eda : G.Adj d a)
    (eeb : G.Adj e b)
    (ra : ¬ Mono G col b a)
    (rb : ¬ Mono G col c b)
    (rc : ¬ Mono G col d c)
    (rd : ¬ Mono G col e d)
    (re : ¬ Mono G col a e) : False := by
  have t0 := triangle_colors no eab ebc eca
  have t1 := triangle_colors no eab ebd eda
  have t2 := triangle_colors no ebc ece eeb
  have p0 (h : col b c = col c a) : False :=
    ra (mono_two ebc eca h)
  have p1 (h : col b d = col d a) : False :=
    ra (mono_two ebd eda h)
  have p2 (h : col c e = col e b) : False :=
    rb (mono_two ece eeb h)
  have p3 (h : col c a = col a b) : False :=
    rb (mono_two eca eab h)
  have p4 (h0 : col d a = col a b) (h1 : col a b = col b c) : False :=
    rc (mono_three eda eab ebc h0 h1)
  have p5 (h : col e b = col b d) : False :=
    rd (mono_two eeb ebd h)
  have p6 (h0 : col a b = col b c) (h1 : col b c = col c e) : False :=
    re (mono_three eab ebc ece h0 h1)
  grind

private theorem adjacent_chords_ne {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    {a b c d e : V} (no : ¬ Rainbow G col)
    (eab : G.Adj a b)
    (ebc : G.Adj b c)
    (ecd : G.Adj c d)
    (ede : G.Adj d e)
    (eea : G.Adj e a)
    (eac : G.Adj a c)
    (ebd : G.Adj b d)
    (ece : G.Adj c e)
    (eda : G.Adj d a)
    (eeb : G.Adj e b)
    (ra : ¬ Mono G col b a)
    (rb : ¬ Mono G col c b)
    (rc : ¬ Mono G col d c)
    (rd : ¬ Mono G col e d)
    (re : ¬ Mono G col a e) : col a c ≠ col b d := by
  intro he
  have t0 := triangle_colors no eab ebd eda
  have t1 := triangle_colors no ebc ece eeb
  have t2 := triangle_colors no eac ecd eda
  have t3 := triangle_colors no eac ece eea
  have t4 := triangle_colors no ebd ede eeb
  have p0 (h0 : col b c = col c e) (h1 : col c e = col e a) : False :=
    ra (mono_three ebc ece eea h0 h1)
  have p1 (h : col c e = col e b) : False :=
    rb (mono_two ece eeb h)
  have p2 (h0 : col c d = col d a) (h1 : col d a = col a b) : False :=
    rb (mono_three ecd eda eab h0 h1)
  have p3 (h : col d a = col a c) : False :=
    rc (mono_two eda eac h)
  have p4 (h0 : col d e = col e b) (h1 : col e b = col b c) : False :=
    rc (mono_three ede eeb ebc h0 h1)
  have p5 (h : col e b = col b d) : False :=
    rd (mono_two eeb ebd h)
  have p6 (h0 : col e a = col a b) (h1 : col a b = col b d) : False :=
    rd (mono_three eea eab ebd h0 h1)
  have p7 (h0 : col e a = col a c) (h1 : col a c = col c d) : False :=
    rd (mono_three eea eac ecd h0 h1)
  have p8 (h : col a c = col c e) : False :=
    re (mono_two eac ece h)
  have p9 (h0 : col a b = col b d) (h1 : col b d = col d e) : False :=
    re (mono_three eab ebd ede h0 h1)
  have p10 (h0 : col a c = col c d) (h1 : col c d = col d e) : False :=
    re (mono_three eac ecd ede h0 h1)
  grind

/-- With every diagonal oriented two steps forward, the return-path restrictions
force four different colors on the first four diagonals. -/
private theorem all_diagonals_forward {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    {a b c d e : V} (no : ¬ Rainbow G col)
    (eab : G.Adj a b)
    (ebc : G.Adj b c)
    (ecd : G.Adj c d)
    (ede : G.Adj d e)
    (eea : G.Adj e a)
    (eac : G.Adj a c)
    (ebd : G.Adj b d)
    (ece : G.Adj c e)
    (eda : G.Adj d a)
    (eeb : G.Adj e b)
    (ra : ¬ Mono G col b a)
    (rb : ¬ Mono G col c b)
    (rc : ¬ Mono G col d c)
    (rd : ¬ Mono G col e d)
    (re : ¬ Mono G col a e) : False := by
  have h01 := adjacent_chords_ne no eab ebc ecd ede eea eac ebd ece eda eeb ra rb rc rd re
  have h12 := adjacent_chords_ne no ebc ecd ede eea eab ebd ece eda eeb eac rb rc rd re ra
  have h23 := adjacent_chords_ne no ecd ede eea eab ebc ece eda eeb eac ebd rc rd re ra rb
  have h02 : col a c ≠ col c e := fun h => re (mono_two eac ece h)
  have h03 : col a c ≠ col d a := fun h => rc (mono_two eda eac h.symm)
  have h13 : col b d ≠ col d a := fun h => ra (mono_two ebd eda h)
  have val_ne (x y : Fin 3) (h : x ≠ y) : x.val ≠ y.val := fun e => h (Fin.ext e)
  have v01 := val_ne _ _ h01
  have v12 := val_ne _ _ h12
  have v23 := val_ne _ _ h23
  have v02 := val_ne _ _ h02
  have v03 := val_ne _ _ h03
  have v13 := val_ne _ _ h13
  have b0 := (col a c).isLt
  have b1 := (col b d).isLt
  have b2 := (col c e).isLt
  have b3 := (col d a).isLt
  omega

private theorem cycle_five {V : Type} {G : Digraph V} {col : V → V → Fin 3}
    (hT : IsTournament G) (hc : Cycle G col 4) : Rainbow G col := by
  classical
  obtain ⟨f, hi, arcs, close, reverse, reverseClose⟩ := hc
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let e := f 4
  have eab : G.Adj a b := arcs 0
  have ebc : G.Adj b c := arcs 1
  have ecd : G.Adj c d := arcs 2
  have ede : G.Adj d e := arcs 3
  have eea : G.Adj e a := close
  have ra : ¬ Mono G col b a := reverse 0
  have rb : ¬ Mono G col c b := reverse 1
  have rc : ¬ Mono G col d c := reverse 2
  have rd : ¬ Mono G col e d := reverse 3
  have re : ¬ Mono G col a e := reverseClose
  have orient (i j : Fin 5) (h : i ≠ j) : G.Adj (f j) (f i) ∨ G.Adj (f i) (f j) := by
    by_cases h' : G.Adj (f i) (f j)
    · exact Or.inr h'
    · exact Or.inl ((hT.2 _ _ (fun e => h (hi e.symm))).mpr h')
  have d0 : G.Adj c a ∨ G.Adj a c := orient 0 2 (by decide)
  have d1 : G.Adj d b ∨ G.Adj b d := orient 1 3 (by decide)
  have d2 : G.Adj e c ∨ G.Adj c e := orient 2 4 (by decide)
  have d3 : G.Adj a d ∨ G.Adj d a := orient 3 0 (by decide)
  have d4 : G.Adj b e ∨ G.Adj e b := orient 4 1 (by decide)
  by_contra no
  rcases d0 with eca | eac <;> rcases d1 with edb | ebd <;> rcases d2 with eec | ece <;> rcases d3 with ead | eda <;> rcases d4 with ebe | eeb
  · exact three_backward no ebc ecd ede eea edb eec ead ra rb rc rd re
  · exact three_backward no ebc ecd ede eea edb eec ead ra rb rc rd re
  · exact three_backward no eea eab ebc ecd ebe eca edb rd re ra rb rc
  · exact three_backward no eab ebc ecd ede eca edb eec re ra rb rc rd
  · exact three_backward no ede eea eab ebc ead ebe eca rc rd re ra rb
  · exact two_backward no eab ebc ecd eca edb ece eeb ra rb rc rd re
  · exact three_backward no eea eab ebc ecd ebe eca edb rd re ra rb rc
  · exact two_backward no eab ebc ecd eca edb ece eeb ra rb rc rd re
  · exact three_backward no ecd ede eea eab eec ead ebe rb rc rd re ra
  · exact two_backward no ecd ede eea eec ead eeb ebd rc rd re ra rb
  · exact two_backward no eea eab ebc ebe eca ebd eda re ra rb rc rd
  · exact separated_backward no eab ebc ecd ede eca ebd eec eda eeb ra rb rc rd re
  · exact three_backward no ede eea eab ebc ead ebe eca rc rd re ra rb
  · exact separated_backward no ede eea eab ebc ead eeb eca ebd ece rd re ra rb rc
  · exact two_backward no eea eab ebc ebe eca ebd eda re ra rb rc rd
  · exact one_backward no eab ebc eca ebd ece eda eeb ra rb rc rd re
  · exact three_backward no ebc ecd ede eea edb eec ead ra rb rc rd re
  · exact three_backward no ebc ecd ede eea edb eec ead ra rb rc rd re
  · exact two_backward no ebc ecd ede edb eec eda eac rb rc rd re ra
  · exact two_backward no ebc ecd ede edb eec eda eac rb rc rd re ra
  · exact two_backward no ede eea eab ead ebe eac ece rd re ra rb rc
  · exact separated_backward no ebc ecd ede eea edb ece ead eeb eac rb rc rd re ra
  · exact separated_backward no eea eab ebc ecd ebe eac edb ece eda re ra rb rc rd
  · exact one_backward no ebc ecd edb ece eda eeb eac rb rc rd re ra
  · exact three_backward no ecd ede eea eab eec ead ebe rb rc rd re ra
  · exact two_backward no ecd ede eea eec ead eeb ebd rc rd re ra rb
  · exact separated_backward no ecd ede eea eab eec eda ebe eac ebd rc rd re ra rb
  · exact one_backward no ecd ede eec eda eeb eac ebd rc rd re ra rb
  · exact two_backward no ede eea eab ead ebe eac ece rd re ra rb rc
  · exact one_backward no ede eea ead eeb eac ebd ece rd re ra rb rc
  · exact one_backward no eea eab ebe eac ebd ece eda re ra rb rc rd
  · exact all_diagonals_forward no eab ebc ecd ede eea eac ebd ece eda eeb ra rb rc rd re

/-- In the no-rainbow case a special directed cycle can first have six vertices. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G → (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (¬ Rainbow G col) → Cycle G col 5 → ∃ v : V, ∀ w : V, w ≠ v → Mono G col v w

/-- The long-cycle case when there is no special directed cycle of length six. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) (col : V → V → Fin 3),
    IsTournament G → (∃ v : V, ∀ k : Fin 3, ∃ w : V,
      (G.Adj v w ∧ col v w = k) ∨ (G.Adj w v ∧ col w v = k)) →
    (¬ Rainbow G col) → ¬ Cycle G col 5 → (∃ n : ℕ, 6 ≤ n ∧ Cycle G col n) →
      ∃ v : V, ∀ w : V, w ≠ v → Mono G col v w

theorem main : H1 → H2 →
    OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1.H2 := by
  classical
  intro six long V _ _ G col hT hv hcycle
  change Rainbow G col ∨ ∃ v : V, ∀ w : V, w ≠ v → Mono G col v w
  by_cases hr : Rainbow G col
  · exact Or.inl hr
  apply Or.inr
  by_cases h₆ : Cycle G col 5
  · exact six V G col hT hv hr h₆
  apply long V G col hT hv hr h₆
  obtain ⟨n, hn, h⟩ := hcycle
  change Cycle G col n at h
  by_cases he : n = 2
  · subst n
    exact (hr (cycle_three h)).elim
  by_cases he : n = 3
  · subst n
    exact (hr (cycle_four hT h)).elim
  by_cases he : n = 4
  · subst n
    exact (hr (cycle_five hT h)).elim
  by_cases he : n = 5
  · subst n
    exact (h₆ h).elim
  exact ⟨n, by omega, h⟩

end OMA.R_opg_monochromatic_reachability_vs_rainbow_triangles_R1_H2_R1_H2_R1_H2_R1
