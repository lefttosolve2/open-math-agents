import OMAStatements.S_mo_345357
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.LocalRing.Basic
import Mathlib.Tactic.FinCases

section MO345357Disproof

open OMA.S_mo_345357

universe u

/-! ### 1. The `2`-edge, multiplicity-`2` star Brauer tree `star22` -/

private def star22Adj (v w : Fin 3) : Prop :=
  (v = 0 ∧ (w = 1 ∨ w = 2)) ∨ (w = 0 ∧ (v = 1 ∨ v = 2))

private instance star22AdjDec : DecidableRel star22Adj := fun v w => by
  unfold star22Adj; exact inferInstance

private def star22Graph : SimpleGraph (Fin 3) where
  Adj := star22Adj
  symm := ⟨fun _ _ h => Or.elim h Or.inr Or.inl⟩
  loopless := ⟨fun v h => by fin_cases v <;> simp [star22Adj] at h⟩

private def star22Cyc : ∀ v : Fin 3, Equiv.Perm { w : Fin 3 // star22Graph.Adj v w }
  | 0 =>
      { toFun := fun x =>
          if x.1 = 1 then ⟨2, Or.inl ⟨rfl, Or.inr rfl⟩⟩ else ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        invFun := fun x =>
          if x.1 = 1 then ⟨2, Or.inl ⟨rfl, Or.inr rfl⟩⟩ else ⟨1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
        left_inv := fun ⟨w, hw⟩ => by
          fin_cases w <;> simp at hw ⊢
        right_inv := fun ⟨w, hw⟩ => by
          fin_cases w <;> simp at hw ⊢ }
  | 1 => Equiv.refl _
  | 2 => Equiv.refl _

private lemma star22_isTree : star22Graph.IsTree := by
  have hreach0 : ∀ v : Fin 3, star22Graph.Reachable 0 v := fun v => by
    fin_cases v
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Or.inl rfl⟩)
    · exact SimpleGraph.Adj.reachable (Or.inl ⟨rfl, Or.inr rfl⟩)
  refine ⟨⟨fun u v => (hreach0 u).symm.trans (hreach0 v)⟩, fun v p hp => ?_⟩
  have hbip : ∀ {a b : Fin 3} (q : star22Graph.Walk a b),
      (b = 0 ↔ (a = 0 ↔ Even q.length)) := by
    intro a b q; induction q with
    | nil => simp
    | @cons x y z hxy r ih =>
      have hflip : (y = 0) ↔ ¬ (x = 0) := by
        rcases hxy with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ <;> simp
      rw [SimpleGraph.Walk.length_cons, Nat.even_add_one, ih, hflip]
      by_cases hx : x = 0 <;> simp [hx]
  have hev : Even p.length := by
    have := hbip p
    by_cases hv : v = 0 <;> simp_all
  have h3 : 3 ≤ p.length := hp.three_le_length
  rcases hev with ⟨m, hm⟩
  have h4 : 4 ≤ p.support.tail.length := by
    rw [List.length_tail, SimpleGraph.Walk.length_support]; omega
  have hle : p.support.tail.length ≤ Fintype.card (Fin 3) := hp.support_nodup.length_le_card
  simp at hle; omega

private abbrev star22 : BrauerTree where
  V := Fin 3
  instFintype := inferInstance
  instDecidableEq := inferInstance
  tree := star22Graph
  instDecidableRel := star22AdjDec
  isTree := star22_isTree
  hasEdge := ⟨0, 1, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  cyc := star22Cyc
  cyc_transitive := fun v ⟨x, hx⟩ ⟨y, hy⟩ => by
    fin_cases v
    · fin_cases x <;> fin_cases y <;> simp [star22Graph, star22Adj] at hx hy
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · fin_cases x <;> fin_cases y <;> simp [star22Graph, star22Adj] at hx hy; exact ⟨0, rfl⟩
    · fin_cases x <;> fin_cases y <;> simp [star22Graph, star22Adj] at hx hy; exact ⟨0, rfl⟩
  vStar := 0
  mult := 2
  mult_pos := by omega

private abbrev B22 (K : Type u) [Field K] : Type u := BrauerTreeAlgebra K star22

private def d01 : star22.tree.Dart := ⟨(0, 1), Or.inl ⟨rfl, Or.inl rfl⟩⟩
private def d02 : star22.tree.Dart := ⟨(0, 2), Or.inl ⟨rfl, Or.inr rfl⟩⟩
private def d10 : star22.tree.Dart := ⟨(1, 0), Or.inr ⟨rfl, Or.inl rfl⟩⟩
private def d20 : star22.tree.Dart := ⟨(2, 0), Or.inr ⟨rfl, Or.inr rfl⟩⟩

private def edge0 : star22.Edge := ⟨s(0, 1), star22.tree.mem_edgeSet.mpr d01.adj⟩
private def edge1 : star22.Edge := ⟨s(0, 2), star22.tree.mem_edgeSet.mpr d02.adj⟩

private lemma star22_edge_cases (e : star22.Edge) : e = edge0 ∨ e = edge1 := by
  rcases e with ⟨s, hs⟩
  induction s using Sym2.ind with
  | _ a b =>
    change star22Adj a b at hs
    fin_cases a <;> fin_cases b <;> simp [star22Adj] at hs
    · exact Or.inl (Subtype.ext rfl)
    · exact Or.inr (Subtype.ext rfl)
    · exact Or.inl (Subtype.ext (Sym2.eq_swap))
    · exact Or.inr (Subtype.ext (Sym2.eq_swap))

private lemma edge0_ne_edge1 : edge0 ≠ edge1 := by
  intro h
  have h1 : (1 : Fin 3) ∈ (edge1.1 : Sym2 (Fin 3)) := by rw [← h]; simp [edge0]
  simp [edge1] at h1

private lemma star22_dart_cases (d : star22.tree.Dart) :
    d = d01 ∨ d = d02 ∨ d = d10 ∨ d = d20 := by
  rcases d with ⟨⟨a, b⟩, hab⟩
  change star22Adj a b at hab
  fin_cases a <;> fin_cases b <;> simp [star22Adj] at hab
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

private lemma star22_nextDart :
    star22.nextDart d01 = d02 ∧ star22.nextDart d02 = d01 ∧
    star22.nextDart d10 = d10 ∧ star22.nextDart d20 = d20 :=
  ⟨rfl, rfl, rfl, rfl⟩

private lemma star22_valency :
    star22.valency 0 = 4 ∧ star22.valency 1 = 1 ∧ star22.valency 2 = 1 := by
  let _ : DecidableRel star22.tree.Adj := star22AdjDec
  have hc0 : Fintype.card { w : Fin 3 // star22.tree.Adj 0 w } = 2 := by
    let s1 : { w : Fin 3 // star22.tree.Adj 0 w } := ⟨1, d01.adj⟩
    let s2 : { w : Fin 3 // star22.tree.Adj 0 w } := ⟨2, d02.adj⟩
    have hu : (Finset.univ : Finset { w : Fin 3 // star22.tree.Adj 0 w }) = {s1, s2} := by
      ext ⟨w, hw⟩; fin_cases w <;> simp [s1, s2] at hw ⊢
    rw [← Finset.card_univ, hu, Finset.card_pair
      (by intro h; have := congrArg Subtype.val h; simp [s1, s2] at this)]
  have hc1 : Fintype.card { w : Fin 3 // star22.tree.Adj 1 w } = 1 := by
    let s0 : { w : Fin 3 // star22.tree.Adj 1 w } := ⟨0, d10.adj⟩
    have hu : (Finset.univ : Finset { w : Fin 3 // star22.tree.Adj 1 w }) = {s0} := by
      ext ⟨w, hw⟩; fin_cases w
      · simp [s0]
      · exact absurd hw (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp at h)
      · exact absurd hw (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp at h)
    rw [← Finset.card_univ, hu, Finset.card_singleton]
  have hc2 : Fintype.card { w : Fin 3 // star22.tree.Adj 2 w } = 1 := by
    let s0 : { w : Fin 3 // star22.tree.Adj 2 w } := ⟨0, d20.adj⟩
    have hu : (Finset.univ : Finset { w : Fin 3 // star22.tree.Adj 2 w }) = {s0} := by
      ext ⟨w, hw⟩; fin_cases w
      · simp [s0]
      · exact absurd hw (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp at h)
      · exact absurd hw (by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> simp at h)
    rw [← Finset.card_univ, hu, Finset.card_singleton]
  refine ⟨?_, ?_, ?_⟩
  · change 2 * Fintype.card { w : Fin 3 // star22.tree.Adj 0 w } = 4; rw [hc0]
  · change 1 * Fintype.card { w : Fin 3 // star22.tree.Adj 1 w } = 1; rw [hc1]
  · change 1 * Fintype.card { w : Fin 3 // star22.tree.Adj 2 w } = 1; rw [hc2]

private lemma star22_dartEdge :
    ⟨d01.edge, d01.edge_mem⟩ = edge0 ∧ ⟨d02.edge, d02.edge_mem⟩ = edge1 ∧
    ⟨d10.edge, d10.edge_mem⟩ = edge0 ∧ ⟨d20.edge, d20.edge_mem⟩ = edge1 :=
  ⟨rfl, rfl, Subtype.ext Sym2.eq_swap, Subtype.ext Sym2.eq_swap⟩

private noncomputable def b22Mk (K : Type u) [Field K] :
    FreeAlgebra K (star22.Edge ⊕ star22.tree.Dart) →ₐ[K] B22 K :=
  RingQuot.mkAlgHom K (BrauerTreeRel K star22)

private noncomputable def b22Idem (K : Type u) [Field K] (i : Fin 2) : B22 K :=
  b22Mk K (FreeAlgebra.ι K (Sum.inl (if i = 0 then edge0 else edge1)))

private noncomputable def b22Arr (K : Type u) [Field K] (d : star22.tree.Dart) : B22 K :=
  b22Mk K (FreeAlgebra.ι K (Sum.inr d))

/-- The `10` canonical spanning words of `B_K(star22)`: lengths `0..4` from `edge0` and `edge1`. -/
private noncomputable def b22Word (K : Type u) [Field K] (i : Fin 2) : Fin 5 → B22 K
  | 0 => b22Idem K i
  | 1 => if i = 0 then b22Arr K d02 else b22Arr K d01
  | 2 => if i = 0 then b22Arr K d01 * b22Arr K d02 else b22Arr K d02 * b22Arr K d01
  | 3 =>
      if i = 0 then b22Arr K d02 * (b22Arr K d01 * b22Arr K d02)
      else b22Arr K d01 * (b22Arr K d02 * b22Arr K d01)
  | 4 => if i = 0 then b22Arr K d10 else b22Arr K d20

private lemma b22_rel_lemmas (K : Type u) [Field K] :
    (∀ e, b22Mk K (FreeAlgebra.ι K (Sum.inl e)) * b22Mk K (FreeAlgebra.ι K (Sum.inl e)) =
      b22Mk K (FreeAlgebra.ι K (Sum.inl e))) ∧
    (∀ e₁ e₂, e₁ ≠ e₂ → b22Mk K (FreeAlgebra.ι K (Sum.inl e₁)) *
      b22Mk K (FreeAlgebra.ι K (Sum.inl e₂)) = 0) ∧
    (∀ d, b22Mk K (FreeAlgebra.ι K (Sum.inl ⟨d.edge, d.edge_mem⟩)) * b22Arr K d = b22Arr K d) ∧
    (∀ d, b22Arr K d *
      b22Mk K (FreeAlgebra.ι K (Sum.inl ⟨(star22.nextDart d).edge,
        (star22.nextDart d).edge_mem⟩)) = b22Arr K d) ∧
    (∀ d₁ d₂, d₁.fst ≠ d₂.fst → b22Arr K d₁ * b22Arr K d₂ = 0) := by
  refine ⟨fun e => ?_, fun e₁ e₂ h => ?_, fun d => ?_, fun d => ?_, fun d₁ d₂ h => ?_⟩
  · have r := RingQuot.mkAlgHom_rel K (BrauerTreeRel.idem (K := K) (T := star22) e)
    rwa [map_mul] at r
  · have r := RingQuot.mkAlgHom_rel K (BrauerTreeRel.orth (K := K) (T := star22) e₁ e₂ h)
    rwa [map_mul, map_zero] at r
  · have r := RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_src (K := K) (T := star22) d)
    rwa [map_mul] at r
  · have r := RingQuot.mkAlgHom_rel K (BrauerTreeRel.arrow_tgt (K := K) (T := star22) d)
    rwa [map_mul] at r
  · have r := RingQuot.mkAlgHom_rel K (BrauerTreeRel.cross_zero (K := K) (T := star22) d₁ d₂ h)
    rwa [map_mul, map_zero] at r

private lemma b22_cycle_rels (K : Type u) [Field K] :
    b22Arr K d01 * (b22Arr K d02 * (b22Arr K d01 * b22Arr K d02)) = b22Arr K d10 ∧
    b22Arr K d02 * (b22Arr K d01 * (b22Arr K d02 * b22Arr K d01)) = b22Arr K d20 := by
  rcases b22_rel_lemmas K with ⟨_, _, _, atgt, _⟩
  have h1 := RingQuot.mkAlgHom_rel K (BrauerTreeRel.cycle_eq (K := K) (T := star22) d01)
  have h2 := RingQuot.mkAlgHom_rel K (BrauerTreeRel.cycle_eq (K := K) (T := star22) d02)
  change b22Mk K (brauerCyclePath K star22 (star22.valency 0) d01) =
    b22Mk K (brauerCyclePath K star22 (star22.valency 1) d10) at h1
  change b22Mk K (brauerCyclePath K star22 (star22.valency 0) d02) =
    b22Mk K (brauerCyclePath K star22 (star22.valency 2) d20) at h2
  rw [star22_valency.1, star22_valency.2.1] at h1
  rw [star22_valency.1, star22_valency.2.2] at h2
  simp only [brauerCyclePath, star22_nextDart, map_mul] at h1 h2
  change b22Arr K d01 * (b22Arr K d02 * (b22Arr K d01 * (b22Arr K d02 * _))) =
    b22Arr K d10 * _ at h1
  change b22Arr K d02 * (b22Arr K d01 * (b22Arr K d02 * (b22Arr K d01 * _))) =
    b22Arr K d20 * _ at h2
  have t02 := atgt d02; rw [star22_nextDart.2.1] at t02
  have t01 := atgt d01; rw [star22_nextDart.1] at t01
  have t10 := atgt d10; rw [star22_nextDart.2.2.1] at t10
  have t20 := atgt d20; rw [star22_nextDart.2.2.2] at t20
  rw [t02, t10] at h1; rw [t01, t20] at h2
  exact ⟨h1, h2⟩

private lemma b22_gen_mul_word (K : Type u) [Field K]
    (g : star22.Edge ⊕ star22.tree.Dart) (i : Fin 2) (k : Fin 5) :
    ∃ r : Option (Fin 5),
      b22Mk K (FreeAlgebra.ι K g) * b22Word K i k =
        match r with | none => 0 | some k' => b22Word K i k' := by
  rcases b22_rel_lemmas K with ⟨idem, orth, asrc, atgt, cz⟩
  have ⟨de01, de02, de10, de20⟩ := star22_dartEdge
  have ⟨nd01, nd02, nd10, nd20⟩ := star22_nextDart
  have eorth : ∀ d e, e ≠ ⟨d.edge, d.edge_mem⟩ →
      b22Mk K (FreeAlgebra.ι K (Sum.inl e)) * b22Arr K d = 0 := fun d e h => by
    rw [← asrc d, ← mul_assoc, orth e _ h, zero_mul]
  have aorth : ∀ d e, e ≠ ⟨(star22.nextDart d).edge, (star22.nextDart d).edge_mem⟩ →
      b22Arr K d * b22Mk K (FreeAlgebra.ι K (Sum.inl e)) = 0 := fun d e h => by
    rw [← atgt d, mul_assoc, orth _ e h.symm, mul_zero]
  have s01 : b22Idem K 0 * b22Arr K d01 = b22Arr K d01 := by simpa [b22Idem, de01] using asrc d01
  have s02 : b22Idem K 1 * b22Arr K d02 = b22Arr K d02 := by simpa [b22Idem, de02] using asrc d02
  have s10 : b22Idem K 0 * b22Arr K d10 = b22Arr K d10 := by simpa [b22Idem, de10] using asrc d10
  have s20 : b22Idem K 1 * b22Arr K d20 = b22Arr K d20 := by simpa [b22Idem, de20] using asrc d20
  have z0_02 : b22Idem K 0 * b22Arr K d02 = 0 :=
    eorth d02 edge0 (de02.symm ▸ edge0_ne_edge1)
  have z0_20 : b22Idem K 0 * b22Arr K d20 = 0 :=
    eorth d20 edge0 (de20.symm ▸ edge0_ne_edge1)
  have z1_01 : b22Idem K 1 * b22Arr K d01 = 0 :=
    eorth d01 edge1 (de01.symm ▸ edge0_ne_edge1.symm)
  have z1_10 : b22Idem K 1 * b22Arr K d10 = 0 :=
    eorth d10 edge1 (de10.symm ▸ edge0_ne_edge1.symm)
  have h01_01 : b22Arr K d01 * b22Arr K d01 = 0 := by
    have t := atgt d01; rw [nd01, de02] at t
    calc b22Arr K d01 * b22Arr K d01
        = (b22Arr K d01 * b22Idem K 1) * b22Arr K d01 := by
            exact congrArg (· * b22Arr K d01) t.symm
      _ = b22Arr K d01 * (b22Idem K 1 * b22Arr K d01) := mul_assoc _ _ _
      _ = 0 := by rw [z1_01, mul_zero]
  have h02_02 : b22Arr K d02 * b22Arr K d02 = 0 := by
    have t := atgt d02; rw [nd02, de01] at t
    calc b22Arr K d02 * b22Arr K d02
        = (b22Arr K d02 * b22Idem K 0) * b22Arr K d02 := by
            exact congrArg (· * b22Arr K d02) t.symm
      _ = b22Arr K d02 * (b22Idem K 0 * b22Arr K d02) := mul_assoc _ _ _
      _ = 0 := by rw [z0_02, mul_zero]
  have cz01_10 : b22Arr K d01 * b22Arr K d10 = 0 := cz d01 d10 (by simp [d01, d10])
  have cz01_20 : b22Arr K d01 * b22Arr K d20 = 0 := cz d01 d20 (by simp [d01, d20])
  have cz02_10 : b22Arr K d02 * b22Arr K d10 = 0 := cz d02 d10 (by simp [d02, d10])
  have cz02_20 : b22Arr K d02 * b22Arr K d20 = 0 := cz d02 d20 (by simp [d02, d20])
  have cz10_01 : b22Arr K d10 * b22Arr K d01 = 0 := cz d10 d01 (by simp [d10, d01])
  have cz10_02 : b22Arr K d10 * b22Arr K d02 = 0 := cz d10 d02 (by simp [d10, d02])
  have cz10_20 : b22Arr K d10 * b22Arr K d20 = 0 := cz d10 d20 (by simp [d10, d20])
  have cz20_01 : b22Arr K d20 * b22Arr K d01 = 0 := cz d20 d01 (by simp [d20, d01])
  have cz20_02 : b22Arr K d20 * b22Arr K d02 = 0 := cz d20 d02 (by simp [d20, d02])
  have cz20_10 : b22Arr K d20 * b22Arr K d10 = 0 := cz d20 d10 (by simp [d20, d10])
  have cz10_10 : b22Arr K d10 * b22Arr K d10 = 0 := by
    calc b22Arr K d10 * b22Arr K d10
        = b22Arr K d10 * (b22Arr K d01 * (b22Arr K d02 * (b22Arr K d01 * b22Arr K d02))) :=
            congrArg (b22Arr K d10 * ·) (b22_cycle_rels K).1.symm
      _ = 0 := by rw [← mul_assoc, cz10_01, zero_mul]
  have cz20_20 : b22Arr K d20 * b22Arr K d20 = 0 := by
    calc b22Arr K d20 * b22Arr K d20
        = b22Arr K d20 * (b22Arr K d02 * (b22Arr K d01 * (b22Arr K d02 * b22Arr K d01))) :=
            congrArg (b22Arr K d20 * ·) (b22_cycle_rels K).2.symm
      _ = 0 := by rw [← mul_assoc, cz20_02, zero_mul]
  rcases g with e | d
  · rcases star22_edge_cases e with rfl | rfl <;> fin_cases i <;> fin_cases k
    · exact ⟨some 0, idem edge0⟩
    · exact ⟨none, z0_02⟩
    · exact ⟨some 2, by change b22Idem K 0 * (_ * _) = _; rw [← mul_assoc, s01]; rfl⟩
    · exact ⟨none, by change b22Idem K 0 * (_ * _) = 0; rw [← mul_assoc, z0_02, zero_mul]⟩
    · exact ⟨some 4, s10⟩
    · exact ⟨none, orth edge0 edge1 edge0_ne_edge1⟩
    · exact ⟨some 1, s01⟩
    · exact ⟨none, by change b22Idem K 0 * (_ * _) = 0; rw [← mul_assoc, z0_02, zero_mul]⟩
    · exact ⟨some 3, by change b22Idem K 0 * (_ * _) = _; rw [← mul_assoc, s01]; rfl⟩
    · exact ⟨none, z0_20⟩
    · exact ⟨none, orth edge1 edge0 edge0_ne_edge1.symm⟩
    · exact ⟨some 1, s02⟩
    · exact ⟨none, by change b22Idem K 1 * (_ * _) = 0; rw [← mul_assoc, z1_01, zero_mul]⟩
    · exact ⟨some 3, by change b22Idem K 1 * (_ * _) = _; rw [← mul_assoc, s02]; rfl⟩
    · exact ⟨none, z1_10⟩
    · exact ⟨some 0, idem edge1⟩
    · exact ⟨none, z1_01⟩
    · exact ⟨some 2, by change b22Idem K 1 * (_ * _) = _; rw [← mul_assoc, s02]; rfl⟩
    · exact ⟨none, by change b22Idem K 1 * (_ * _) = 0; rw [← mul_assoc, z1_01, zero_mul]⟩
    · exact ⟨some 4, s20⟩
  · change ∃ r : Option (Fin 5), b22Arr K d * b22Word K i k = _
    rcases star22_dart_cases d with rfl | rfl | rfl | rfl <;> fin_cases i <;> fin_cases k
    · exact ⟨none, aorth d01 edge0 (by rw [nd01, de02]; exact edge0_ne_edge1)⟩
    · exact ⟨some 2, rfl⟩
    · exact ⟨none, by change b22Arr K d01 * (_ * _) = 0; rw [← mul_assoc, h01_01, zero_mul]⟩
    · exact ⟨some 4, (b22_cycle_rels K).1⟩
    · exact ⟨none, cz01_10⟩
    · exact ⟨some 1, by simpa [b22Word, b22Idem, nd01, de02] using atgt d01⟩
    · exact ⟨none, h01_01⟩
    · exact ⟨some 3, rfl⟩
    · exact ⟨none, by change b22Arr K d01 * (_ * _) = 0; rw [← mul_assoc, h01_01, zero_mul]⟩
    · exact ⟨none, cz01_20⟩
    · exact ⟨some 1, by simpa [b22Word, b22Idem, nd02, de01] using atgt d02⟩
    · exact ⟨none, h02_02⟩
    · exact ⟨some 3, rfl⟩
    · exact ⟨none, by change b22Arr K d02 * (_ * _) = 0; rw [← mul_assoc, h02_02, zero_mul]⟩
    · exact ⟨none, cz02_10⟩
    · exact ⟨none, aorth d02 edge1 (by rw [nd02, de01]; exact edge0_ne_edge1.symm)⟩
    · exact ⟨some 2, rfl⟩
    · exact ⟨none, by change b22Arr K d02 * (_ * _) = 0; rw [← mul_assoc, h02_02, zero_mul]⟩
    · exact ⟨some 4, (b22_cycle_rels K).2⟩
    · exact ⟨none, cz02_20⟩
    · exact ⟨some 4, by simpa [b22Word, b22Idem, nd10, de10] using atgt d10⟩
    · exact ⟨none, cz10_02⟩
    · exact ⟨none, by change b22Arr K d10 * (_ * _) = 0; rw [← mul_assoc, cz10_01, zero_mul]⟩
    · exact ⟨none, by change b22Arr K d10 * (_ * _) = 0; rw [← mul_assoc, cz10_02, zero_mul]⟩
    · exact ⟨none, cz10_10⟩
    · exact ⟨none, aorth d10 edge1 (by rw [nd10, de10]; exact edge0_ne_edge1.symm)⟩
    · exact ⟨none, cz10_01⟩
    · exact ⟨none, by change b22Arr K d10 * (_ * _) = 0; rw [← mul_assoc, cz10_02, zero_mul]⟩
    · exact ⟨none, by change b22Arr K d10 * (_ * _) = 0; rw [← mul_assoc, cz10_01, zero_mul]⟩
    · exact ⟨none, cz10_20⟩
    · exact ⟨none, aorth d20 edge0 (by rw [nd20, de20]; exact edge0_ne_edge1)⟩
    · exact ⟨none, cz20_02⟩
    · exact ⟨none, by change b22Arr K d20 * (_ * _) = 0; rw [← mul_assoc, cz20_01, zero_mul]⟩
    · exact ⟨none, by change b22Arr K d20 * (_ * _) = 0; rw [← mul_assoc, cz20_02, zero_mul]⟩
    · exact ⟨none, cz20_10⟩
    · exact ⟨some 4, by simpa [b22Word, b22Idem, nd20, de20] using atgt d20⟩
    · exact ⟨none, cz20_01⟩
    · exact ⟨none, by change b22Arr K d20 * (_ * _) = 0; rw [← mul_assoc, cz20_02, zero_mul]⟩
    · exact ⟨none, by change b22Arr K d20 * (_ * _) = 0; rw [← mul_assoc, cz20_01, zero_mul]⟩
    · exact ⟨none, cz20_20⟩

private lemma b22_span (K : Type u) [Field K] :
    ∀ a : B22 K, ∃ c : Fin 2 → Fin 5 → K, a = ∑ i, ∑ k, c i k • b22Word K i k := by
  let S : Submodule K (B22 K) :=
    Submodule.span K (Set.range fun p : Fin 2 × Fin 5 => b22Word K p.1 p.2)
  have hmem : ∀ i k, b22Word K i k ∈ S := fun i k => Submodule.subset_span ⟨(i, k), rfl⟩
  have h1 : (1 : B22 K) ∈ S := by
    have hs := RingQuot.mkAlgHom_rel K (BrauerTreeRel.sum_one (K := K) (T := star22))
    have heq : (∑ e ∈ star22.allEdges,
        FreeAlgebra.ι K (Sum.inl e : star22.Edge ⊕ star22.tree.Dart)) =
        FreeAlgebra.ι K (Sum.inl edge0) + FreeAlgebra.ι K (Sum.inl edge1) := by
      have huniv : star22.allEdges = {edge0, edge1} := by
        ext e; simpa [BrauerTree.allEdges] using star22_edge_cases e
      rw [huniv, Finset.sum_pair edge0_ne_edge1]
    rw [heq, map_add, map_one] at hs
    rw [← hs]; exact S.add_mem (hmem 0 0) (hmem 1 0)
  have hmul : ∀ g, ∀ x ∈ S, b22Mk K (FreeAlgebra.ι K g) * x ∈ S := fun g x hx => by
    refine Submodule.span_induction ?_ (by simp)
      (fun u v _ _ hu hv => by rw [mul_add]; exact S.add_mem hu hv)
      (fun c u _ hu => by rw [mul_smul_comm]; exact S.smul_mem c hu) hx
    rintro _ ⟨⟨i, k⟩, rfl⟩
    rcases b22_gen_mul_word K g i k with ⟨none | k', hr⟩ <;> rw [hr]
    · exact S.zero_mem
    · exact hmem i k'
  have hall : ∀ a : B22 K, a ∈ S := by
    intro a
    obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective K (BrauerTreeRel K star22) a
    induction w using FreeAlgebra.induction with
    | grade0 c =>
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]; exact S.smul_mem c h1
    | grade1 g =>
      have := hmul g 1 h1; rwa [mul_one] at this
    | add x y hx hy => rw [map_add]; exact S.add_mem hx hy
    | mul x y _ hy =>
      clear *- hmul hy
      induction x using FreeAlgebra.induction generalizing y with
      | grade0 c =>
        rw [map_mul, Algebra.algebraMap_eq_smul_one, map_smul, map_one,
          smul_mul_assoc, one_mul]; exact S.smul_mem c hy
      | grade1 g => rw [map_mul]; exact hmul g _ hy
      | add u v ihu ihv =>
        rw [add_mul, map_add]; exact S.add_mem (ihu y hy) (ihv y hy)
      | mul u v ihu ihv =>
        rw [mul_assoc]; exact ihu (v * y) (ihv y hy)
  intro a
  have ha := (Finsupp.mem_span_range_iff_exists_finsupp).mp (hall a)
  rcases ha with ⟨cf, rfl⟩
  refine ⟨fun i k => cf (i, k), ?_⟩
  rw [Finsupp.sum, Finset.sum_subset (Finset.subset_univ _) (fun p _ hp => by
    rw [Finsupp.notMem_support_iff.mp hp, zero_smul]), Fintype.sum_prod_type]

/-! ### 2. Uniserial modules `N(i, l)` over `B_K(star22)` and shift homomorphisms -/

private abbrev UMod (K : Type u) (i : Fin 2) (l : ℕ) : Type u :=
  let _ := i; Fin l → K

private def genEnd (K : Type u) [Field K] (i : Fin 2) (l : ℕ) :
    star22.Edge ⊕ star22.tree.Dart → Module.End K (UMod K i l)
  | Sum.inl e =>
      { toFun := fun f r =>
          if (i.1 + r.1) % 2 = (if e = edge0 then 0 else 1) then f r else 0
        map_add' := fun f g => funext fun r => by dsimp; split_ifs <;> simp
        map_smul' := fun c f => funext fun r => by dsimp; split_ifs <;> simp }
  | Sum.inr d =>
      { toFun := fun f r =>
          if d = d01 then
            if h : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 0 then f ⟨r.1 - 1, by omega⟩ else 0
          else if d = d02 then
            if h : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 1 then f ⟨r.1 - 1, by omega⟩ else 0
          else if d = d10 then
            if h : 4 ≤ r.1 ∧ (i.1 + r.1) % 2 = 0 then f ⟨r.1 - 4, by omega⟩ else 0
          else
            if h : 4 ≤ r.1 ∧ (i.1 + r.1) % 2 = 1 then f ⟨r.1 - 4, by omega⟩ else 0
        map_add' := fun f g => funext fun r => by
          dsimp; repeat (first | split_ifs | simp)
        map_smul' := fun c f => funext fun r => by
          dsimp; repeat (first | split_ifs | simp) }

private lemma d_pairwise_ne :
    d01 ≠ d02 ∧ d01 ≠ d10 ∧ d01 ≠ d20 ∧ d02 ≠ d10 ∧ d02 ≠ d20 ∧ d10 ≠ d20 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;>
    have := congrArg (fun d : star22.tree.Dart => d.toProd) h <;> simp [d01, d02, d10, d20] at this

private lemma genEnd_cross_zero (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5)
    (d₁ d₂ : star22.tree.Dart) (hne : d₁.fst ≠ d₂.fst) :
    genEnd K i l (Sum.inr d₁) * genEnd K i l (Sum.inr d₂) = 0 := by
  have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
  have h01 : ∀ g (r : Fin l), genEnd K i l (Sum.inr d01) g r =
      if h : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 0 then g ⟨r.1 - 1, by omega⟩ else 0 :=
    fun g r => by simp [genEnd]
  have h02 : ∀ g (r : Fin l), genEnd K i l (Sum.inr d02) g r =
      if h : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 1 then g ⟨r.1 - 1, by omega⟩ else 0 :=
    fun g r => by simp [genEnd, hne01_02.symm]
  have h10 : ∀ g (r : Fin l), genEnd K i l (Sum.inr d10) g r =
      if h : 4 ≤ r.1 ∧ (i.1 + r.1) % 2 = 0 then g ⟨r.1 - 4, by omega⟩ else 0 :=
    fun g r => by simp [genEnd, hne01_10.symm, hne02_10.symm]
  have h20 : ∀ g (r : Fin l), genEnd K i l (Sum.inr d20) g r =
      if h : 4 ≤ r.1 ∧ (i.1 + r.1) % 2 = 1 then g ⟨r.1 - 4, by omega⟩ else 0 :=
    fun g r => by simp [genEnd, hne01_20.symm, hne02_20.symm, hne10_20.symm]
  have kill : ∀ {p₁ p₂ : Fin l → Prop} [DecidablePred p₁] [DecidablePred p₂]
      (a b : ℕ) (ha : ∀ r : Fin l, p₁ r → a ≤ r.1) (hb : ∀ r : Fin l, p₂ r → b ≤ r.1)
      (hab : 5 ≤ a + b) (f : UMod K i l) (r : Fin l),
      (if h₁ : p₁ r then
        (let r' : Fin l := ⟨r.1 - a, by have := ha r h₁; omega⟩
         if h₂ : p₂ r' then f ⟨r'.1 - b, by have := hb r' h₂; omega⟩ else 0)
       else 0) = 0 := fun {p₁ p₂} _ _ a b ha hb hab f r => by
    have hr5 : r.1 < 5 := lt_of_lt_of_le r.2 hl
    by_cases h₁ : p₁ r
    · rw [dif_pos h₁]
      refine dif_neg fun h₂ => ?_
      have := ha r h₁; have := hb ⟨r.1 - a, by omega⟩ h₂; dsimp at this; omega
    · exact dif_neg h₁
  apply LinearMap.ext; intro f; funext r
  simp only [Module.End.mul_apply, LinearMap.zero_apply, Pi.zero_apply]
  rcases star22_dart_cases d₁ with rfl | rfl | rfl | rfl <;>
    rcases star22_dart_cases d₂ with rfl | rfl | rfl | rfl <;>
    try exact absurd rfl hne
  · rw [h01]; simp only [h10]; exact kill 1 4 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h01]; simp only [h20]; exact kill 1 4 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h02]; simp only [h10]; exact kill 1 4 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h02]; simp only [h20]; exact kill 1 4 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h10]; simp only [h01]; exact kill 4 1 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h10]; simp only [h02]; exact kill 4 1 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h10]; simp only [h20]; exact kill 4 4 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h20]; simp only [h01]; exact kill 4 1 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h20]; simp only [h02]; exact kill 4 1 (fun _ => And.left) (fun _ => And.left) (by omega) f r
  · rw [h20]; simp only [h10]; exact kill 4 4 (fun _ => And.left) (fun _ => And.left) (by omega) f r

private lemma genEnd_respects (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5)
    {a b : FreeAlgebra K (star22.Edge ⊕ star22.tree.Dart)} (hr : BrauerTreeRel K star22 a b) :
    FreeAlgebra.lift K (genEnd K i l) a = FreeAlgebra.lift K (genEnd K i l) b := by
      have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
      have ⟨de01, de02, de10, de20⟩ := star22_dartEdge
      have he01 := edge0_ne_edge1
      cases hr with
      | idem e =>
        apply LinearMap.ext; intro f; funext r
        simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd,
          LinearMap.coe_mk, AddHom.coe_mk]
        split_ifs <;> rfl
      | orth e₁ e₂ hne =>
        rcases star22_edge_cases e₁ with rfl | rfl <;>
          rcases star22_edge_cases e₂ with rfl | rfl
        · exact absurd rfl hne
        · apply LinearMap.ext; intro f; funext r
          simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
            LinearMap.zero_apply, genEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            if_neg he01.symm]
          split_ifs <;> first | rfl | omega
        · apply LinearMap.ext; intro f; funext r
          simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
            LinearMap.zero_apply, genEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            if_neg he01.symm]
          split_ifs <;> first | rfl | omega
        · exact absurd rfl hne
      | sum_one =>
        have huniv : star22.allEdges = {edge0, edge1} := by
          ext e; simpa [BrauerTree.allEdges] using star22_edge_cases e
        apply LinearMap.ext; intro f; funext r
        rw [huniv, Finset.sum_pair he01]
        simp only [map_add, map_one, FreeAlgebra.lift_ι_apply, LinearMap.add_apply,
          Module.End.one_apply, Pi.add_apply, genEnd, LinearMap.coe_mk, AddHom.coe_mk,
          ↓reduceIte, if_neg he01.symm]
        by_cases hp : (i.1 + r.1) % 2 = 0
        · rw [if_pos hp, if_neg (by omega), add_zero]
        · rw [if_neg hp, if_pos (by omega), zero_add]
      | arrow_src d =>
        apply LinearMap.ext; intro f; funext r
        rcases star22_dart_cases d with rfl | rfl | rfl | rfl
        · rw [de01]; simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd,
            LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte]; split_ifs <;> first | rfl | omega
        · rw [de02]; simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd,
            LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, if_neg he01.symm, if_neg hne01_02.symm]
          split_ifs <;> first | rfl | omega
        · rw [de10]; simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd,
            LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, if_neg hne01_10.symm, if_neg hne02_10.symm]
          split_ifs <;> first | rfl | omega
        · rw [de20]; simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd,
            LinearMap.coe_mk, AddHom.coe_mk, if_neg he01.symm, if_neg hne01_20.symm,
            if_neg hne02_20.symm, if_neg hne10_20.symm]
          split_ifs <;> first | rfl | omega
      | arrow_tgt d =>
        apply LinearMap.ext; intro f; funext r
        rcases star22_dart_cases d with rfl | rfl | rfl | rfl
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, star22_nextDart.1,
            de02, genEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, if_neg he01.symm]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply, star22_nextDart.2.1,
            de01, genEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte, if_neg hne01_02.symm]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
            star22_nextDart.2.2.1, de10, genEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte,
            if_neg hne01_10.symm, if_neg hne02_10.symm]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
        · simp only [map_mul, FreeAlgebra.lift_ι_apply, Module.End.mul_apply,
            star22_nextDart.2.2.2, de20, genEnd, LinearMap.coe_mk, AddHom.coe_mk,
            if_neg he01.symm, if_neg hne01_20.symm, if_neg hne02_20.symm, if_neg hne10_20.symm]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
      | cross_zero d₁ d₂ hne =>
        simp only [map_mul, map_zero, FreeAlgebra.lift_ι_apply]
        exact genEnd_cross_zero K i l hl d₁ d₂ hne
      | cycle_eq d =>
        have hstep01 : ∀ (g : UMod K i l) (r : Fin l),
            (genEnd K i l (Sum.inr d01) g) r =
              if h : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 0 then g ⟨r.1 - 1, by omega⟩ else 0 := by
          intro g r; simp [genEnd]
        have hstep02 : ∀ (g : UMod K i l) (r : Fin l),
            (genEnd K i l (Sum.inr d02) g) r =
              if h : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 1 then g ⟨r.1 - 1, by omega⟩ else 0 := by
          intro g r; simp [genEnd, hne01_02.symm]
        have he_act : ∀ (e : star22.Edge) (g : UMod K i l) (r : Fin l),
            (genEnd K i l (Sum.inl e) g) r =
              if (i.1 + r.1) % 2 = (if e = edge0 then 0 else 1) then g r else 0 :=
          fun _ _ _ => rfl
        have eq01 : (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22 4 d01) =
            genEnd K i l (Sum.inr d10) := by
          apply LinearMap.ext; intro f; funext r
          simp only [brauerCyclePath, star22_nextDart, map_mul, FreeAlgebra.lift_ι_apply,
            Module.End.mul_apply]
          rw [de01, hstep01]
          by_cases h1 : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 0
          · rw [dif_pos h1, hstep02]
            by_cases h2 : 2 ≤ r.1
            · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, hstep01]
              by_cases h3 : 3 ≤ r.1
              · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, hstep02]
                by_cases h4 : 4 ≤ r.1
                · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, he_act edge0,
                    if_pos (by dsimp; omega)]
                  simp only [genEnd, if_neg hne01_10.symm, if_neg hne02_10.symm, ↓reduceIte,
                    LinearMap.coe_mk, AddHom.coe_mk, dif_pos (⟨h4, h1.2⟩ : 4 ≤ r.1 ∧ _)]
                  congr 1
                · rw [dif_neg (by dsimp; omega)]
                  simp [genEnd, hne01_10.symm, hne02_10.symm, h4]
              · rw [dif_neg (by dsimp; omega)]
                simp [genEnd, hne01_10.symm, hne02_10.symm, show ¬ 4 ≤ r.1 by omega]
            · rw [dif_neg (by dsimp; omega)]
              simp [genEnd, hne01_10.symm, hne02_10.symm, show ¬ 4 ≤ r.1 by omega]
          · rw [dif_neg h1]
            simp only [genEnd, if_neg hne01_10.symm, if_neg hne02_10.symm, ↓reduceIte,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_neg (fun h : 4 ≤ r.1 ∧ _ => h1 ⟨by omega, h.2⟩)]
        have eq02 : (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22 4 d02) =
            genEnd K i l (Sum.inr d20) := by
          apply LinearMap.ext; intro f; funext r
          simp only [brauerCyclePath, star22_nextDart, map_mul, FreeAlgebra.lift_ι_apply,
            Module.End.mul_apply]
          rw [de02, hstep02]
          by_cases h1 : 1 ≤ r.1 ∧ (i.1 + r.1) % 2 = 1
          · rw [dif_pos h1, hstep01]
            by_cases h2 : 2 ≤ r.1
            · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, hstep02]
              by_cases h3 : 3 ≤ r.1
              · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, hstep01]
                by_cases h4 : 4 ≤ r.1
                · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, he_act edge1,
                    if_pos (by dsimp; rw [if_neg he01.symm]; omega)]
                  simp only [genEnd, if_neg hne01_20.symm, if_neg hne02_20.symm,
                    if_neg hne10_20.symm, LinearMap.coe_mk, AddHom.coe_mk,
                    dif_pos (⟨h4, h1.2⟩ : 4 ≤ r.1 ∧ _)]
                  congr 1
                · rw [dif_neg (by dsimp; omega)]
                  simp [genEnd, hne01_20.symm, hne02_20.symm, hne10_20.symm, h4]
              · rw [dif_neg (by dsimp; omega)]
                simp [genEnd, hne01_20.symm, hne02_20.symm, hne10_20.symm,
                  show ¬ 4 ≤ r.1 by omega]
            · rw [dif_neg (by dsimp; omega)]
              simp [genEnd, hne01_20.symm, hne02_20.symm, hne10_20.symm,
                show ¬ 4 ≤ r.1 by omega]
          · rw [dif_neg h1]
            simp only [genEnd, if_neg hne01_20.symm, if_neg hne02_20.symm, if_neg hne10_20.symm,
              LinearMap.coe_mk, AddHom.coe_mk]
            rw [dif_neg (fun h : 4 ≤ r.1 ∧ _ => h1 ⟨by omega, h.2⟩)]
        have eq10 : (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22 1 d10) =
            genEnd K i l (Sum.inr d10) := by
          apply LinearMap.ext; intro f; funext r
          simp only [brauerCyclePath, star22_nextDart.2.2.1, de10, map_mul,
            FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd, ↓reduceIte,
            if_neg hne01_10.symm, if_neg hne02_10.symm, LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
        have eq20 : (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22 1 d20) =
            genEnd K i l (Sum.inr d20) := by
          apply LinearMap.ext; intro f; funext r
          simp only [brauerCyclePath, star22_nextDart.2.2.2, de20, map_mul,
            FreeAlgebra.lift_ι_apply, Module.End.mul_apply, genEnd, if_neg he01.symm,
            if_neg hne01_20.symm, if_neg hne02_20.symm, if_neg hne10_20.symm,
            LinearMap.coe_mk, AddHom.coe_mk]
          split_ifs <;> first | rfl | (exfalso; dsimp at *; omega)
        rcases star22_dart_cases d with rfl | rfl | rfl | rfl
        · change (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22
            (star22.valency 0) d01) = (FreeAlgebra.lift K (genEnd K i l))
            (brauerCyclePath K star22 (star22.valency 1) d10)
          rw [star22_valency.1, star22_valency.2.1, eq01, eq10]
        · change (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22
            (star22.valency 0) d02) = (FreeAlgebra.lift K (genEnd K i l))
            (brauerCyclePath K star22 (star22.valency 2) d20)
          rw [star22_valency.1, star22_valency.2.2, eq02, eq20]
        · change (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22
            (star22.valency 1) d10) = (FreeAlgebra.lift K (genEnd K i l))
            (brauerCyclePath K star22 (star22.valency 0) d01)
          rw [star22_valency.1, star22_valency.2.1, eq01, eq10]
        · change (FreeAlgebra.lift K (genEnd K i l)) (brauerCyclePath K star22
            (star22.valency 2) d20) = (FreeAlgebra.lift K (genEnd K i l))
            (brauerCyclePath K star22 (star22.valency 0) d02)
          rw [star22_valency.1, star22_valency.2.2, eq02, eq20]

private noncomputable def umodAct (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5) :
    B22 K →ₐ[K] Module.End K (UMod K i l) :=
  RingQuot.liftAlgHom K
    ⟨FreeAlgebra.lift K (genEnd K i l), fun {_ _} hr => genEnd_respects K i l hl hr⟩

private noncomputable abbrev umodInst (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5) :
    Module (B22 K) (UMod K i l) :=
  Module.compHom (UMod K i l) (umodAct K i l hl).toRingHom

private lemma umodAct_gen (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5)
    (g : star22.Edge ⊕ star22.tree.Dart) (f : UMod K i l) :
    umodAct K i l hl (b22Mk K (FreeAlgebra.ι K g)) f = genEnd K i l g f := by
  unfold umodAct b22Mk
  rw [RingQuot.liftAlgHom_mkAlgHom_apply, FreeAlgebra.lift_ι_apply]

private lemma umodTower (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5) :
    @IsScalarTower K (B22 K) (UMod K i l) _ (umodInst K i l hl).toSMul _ := by
  let _ := umodInst K i l hl
  refine ⟨fun c a f => ?_⟩
  change umodAct K i l hl (c • a) f = c • umodAct K i l hl a f
  rw [map_smul]; rfl

private lemma umod_linear_of_gen (K : Type u) [Field K] {M₁ M₂ : Type u}
    [AddCommGroup M₁] [Module K M₁] [Module (B22 K) M₁] [IsScalarTower K (B22 K) M₁]
    [AddCommGroup M₂] [Module K M₂] [Module (B22 K) M₂] [IsScalarTower K (B22 K) M₂]
    (φ : M₁ →ₗ[K] M₂)
    (hgen : ∀ g : star22.Edge ⊕ star22.tree.Dart, ∀ x : M₁,
      φ (b22Mk K (FreeAlgebra.ι K g) • x) = b22Mk K (FreeAlgebra.ι K g) • φ x) :
    ∀ a : B22 K, ∀ x : M₁, φ (a • x) = a • φ x := by
  intro a
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective K (BrauerTreeRel K star22) a
  induction w using FreeAlgebra.induction with
  | grade0 c =>
    intro x
    have h1 : RingQuot.mkAlgHom K (BrauerTreeRel K star22) (algebraMap K _ c) = c • 1 := by
      rw [Algebra.algebraMap_eq_smul_one, map_smul, map_one]
    rw [h1, smul_one_smul, φ.map_smul, smul_one_smul]
  | grade1 g => exact hgen g
  | add u v hu hv => intro x; simp only [map_add, add_smul, hu, hv]
  | mul u v hu hv => intro x; simp only [map_mul, mul_smul, hu, hv]

private lemma umod_word_top (K : Type u) [Field K] (i : Fin 2) {l : ℕ} (hl0 : 0 < l) (hl : l ≤ 5)
    (k : ℕ) (hk : k < l) :
    umodAct K i l hl (b22Word K i ⟨k, lt_of_lt_of_le hk hl⟩) (Pi.single ⟨0, hl0⟩ 1) =
      Pi.single ⟨k, hk⟩ (1 : K) := by
  have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
  have he01 := edge0_ne_edge1
  have step01 : ∀ (m : ℕ) (hm : m + 1 < l), (i.1 + (m + 1)) % 2 = 0 →
      genEnd K i l (Sum.inr d01) (Pi.single ⟨m, by omega⟩ 1) = Pi.single ⟨m + 1, hm⟩ 1 := by
    intro m hm hp; funext ⟨r, hr⟩
    simp only [genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hrm : r = m + 1
    · subst hrm; rw [dif_pos ⟨by omega, hp⟩]; simp
    · split_ifs with h
      · rw [Pi.single_eq_of_ne (by intro he; have := congrArg Fin.val he; dsimp at this; omega),
          Pi.single_eq_of_ne (by intro he; exact hrm (congrArg Fin.val he))]
      · rw [Pi.single_eq_of_ne (by intro he; exact hrm (congrArg Fin.val he))]
  have step02 : ∀ (m : ℕ) (hm : m + 1 < l), (i.1 + (m + 1)) % 2 = 1 →
      genEnd K i l (Sum.inr d02) (Pi.single ⟨m, by omega⟩ 1) = Pi.single ⟨m + 1, hm⟩ 1 := by
    intro m hm hp; funext ⟨r, hr⟩
    simp only [genEnd, if_neg hne01_02.symm, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hrm : r = m + 1
    · subst hrm; rw [dif_pos ⟨by omega, hp⟩]; simp
    · split_ifs with h
      · rw [Pi.single_eq_of_ne (by intro he; have := congrArg Fin.val he; dsimp at this; omega),
          Pi.single_eq_of_ne (by intro he; exact hrm (congrArg Fin.val he))]
      · rw [Pi.single_eq_of_ne (by intro he; exact hrm (congrArg Fin.val he))]
  have hact := umodAct_gen K i l hl
  have hk5 : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
  have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  rcases hi2 with rfl | rfl <;> rcases hk5 with rfl | rfl | rfl | rfl | rfl
  · dsimp only [b22Word, b22Idem, ↓reduceIte]; rw [hact]; funext ⟨r, hr⟩
    simp only [genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hne : (⟨r, hr⟩ : Fin l) ≠ ⟨0, hl0⟩ := fun h => hr0 (congrArg Fin.val h)
      split_ifs <;> simp [Pi.single_eq_of_ne hne]
  · change umodAct K 0 l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d02))) _ = _
    rw [hact]; exact step02 0 hk rfl
  · change umodAct K 0 l hl (b22Arr K d01 * b22Arr K d02) _ = _
    simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
    rw [step02 0 (by omega) rfl, step01 1 hk rfl]
  · change umodAct K 0 l hl (b22Arr K d02 * (b22Arr K d01 * b22Arr K d02)) _ = _
    simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
    rw [step02 0 (by omega) rfl, step01 1 (by omega) rfl, step02 2 hk rfl]
  · change umodAct K 0 l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d10))) _ = _
    rw [hact]; funext ⟨r, hr⟩
    simp only [genEnd, if_neg hne01_10.symm, if_neg hne02_10.symm, ↓reduceIte,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h4 : r = 4
    · subst h4; simp
    · rw [dif_neg (by omega), Pi.single_eq_of_ne (fun e => h4 (congrArg Fin.val e))]
  · change umodAct K 1 l hl (b22Mk K (FreeAlgebra.ι K (Sum.inl edge1))) _ = _
    rw [hact]; funext ⟨r, hr⟩
    simp only [genEnd, if_neg he01.symm, LinearMap.coe_mk, AddHom.coe_mk]
    by_cases hr0 : r = 0
    · subst hr0; simp
    · have hne : (⟨r, hr⟩ : Fin l) ≠ ⟨0, hl0⟩ := fun h => hr0 (congrArg Fin.val h)
      split_ifs <;> simp [Pi.single_eq_of_ne hne]
  · change umodAct K 1 l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d01))) _ = _
    rw [hact]; exact step01 0 hk rfl
  · change umodAct K 1 l hl (b22Arr K d02 * b22Arr K d01) _ = _
    simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
    rw [step01 0 (by omega) rfl, step02 1 hk rfl]
  · change umodAct K 1 l hl (b22Arr K d01 * (b22Arr K d02 * b22Arr K d01)) _ = _
    simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
    rw [step01 0 (by omega) rfl, step02 1 (by omega) rfl, step01 2 hk rfl]
  · change umodAct K 1 l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d20))) _ = _
    rw [hact]; funext ⟨r, hr⟩
    simp only [genEnd, if_neg hne01_20.symm, if_neg hne02_20.symm, if_neg hne10_20.symm,
      LinearMap.coe_mk, AddHom.coe_mk]
    by_cases h4 : r = 4
    · subst h4; simp
    · rw [dif_neg (by omega), Pi.single_eq_of_ne (fun e => h4 (congrArg Fin.val e))]

private lemma umod_word_other (K : Type u) [Field K] (i j : Fin 2) (hij : i ≠ j)
    {l : ℕ} (hl0 : 0 < l) (hl : l ≤ 5) (k : Fin 5) :
    umodAct K j l hl (b22Word K i k) (Pi.single ⟨0, hl0⟩ 1) = 0 := by
  have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
  have he01 := edge0_ne_edge1
  have hact := umodAct_gen K j l hl
  have kill : ∀ g : star22.Edge ⊕ star22.tree.Dart,
      g = Sum.inl (if i = 0 then edge0 else edge1) ∨
      g = Sum.inr (if i = 0 then d02 else d01) ∨
      g = Sum.inr (if i = 0 then d10 else d20) →
      genEnd K j l g (Pi.single ⟨0, hl0⟩ 1) = 0 := by
    have hzero : ∀ (t : Fin l), t.1 ≠ 0 →
        (Pi.single (⟨0, hl0⟩ : Fin l) (1 : K) : Fin l → K) t = 0 :=
      fun t ht => by rw [Pi.single_apply, if_neg (fun he => ht (congrArg Fin.val he))]
    have hi : i = 0 ∨ i = 1 := by fin_cases i <;> simp
    have hj : j = 0 ∨ j = 1 := by fin_cases j <;> simp
    rintro g (rfl | rfl | rfl) <;> rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      try exact absurd rfl hij
    · funext ⟨r, hr⟩
      simp only [↓reduceIte, genEnd, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h; · exact hzero _ (by change r ≠ 0; change (1 + r) % 2 = 0 at h; omega)
      · rfl
    · funext ⟨r, hr⟩
      rw [if_neg (by simp : (1 : Fin 2) ≠ 0)]
      simp only [genEnd, if_neg he01.symm, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h; · exact hzero _ (by change r ≠ 0; change (0 + r) % 2 = 1 at h; omega)
      · rfl
    · funext ⟨r, hr⟩
      simp only [↓reduceIte, genEnd, if_neg hne01_02.symm, LinearMap.coe_mk, AddHom.coe_mk,
        Pi.zero_apply]
      split_ifs with h
      · exact hzero _ (by change r - 1 ≠ 0; have : 1 ≤ r ∧ (1 + r) % 2 = 1 := h; omega)
      · rfl
    · funext ⟨r, hr⟩
      rw [if_neg (by simp : (1 : Fin 2) ≠ 0)]
      simp only [genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · exact hzero _ (by change r - 1 ≠ 0; have : 1 ≤ r ∧ (0 + r) % 2 = 0 := h; omega)
      · rfl
    · funext ⟨r, hr⟩
      simp only [↓reduceIte, genEnd, if_neg hne01_10.symm, if_neg hne02_10.symm, LinearMap.coe_mk,
        AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · exact hzero _ (by change r - 4 ≠ 0; have : 4 ≤ r ∧ (1 + r) % 2 = 0 := h; omega)
      · rfl
    · funext ⟨r, hr⟩
      rw [if_neg (by simp : (1 : Fin 2) ≠ 0)]
      simp only [genEnd, if_neg hne01_20.symm, if_neg hne02_20.symm, if_neg hne10_20.symm,
        LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
      split_ifs with h
      · exact hzero _ (by change r - 4 ≠ 0; have : 4 ≤ r ∧ (0 + r) % 2 = 1 := h; omega)
      · rfl
  have hi2 : i = 0 ∨ i = 1 := by fin_cases i <;> simp
  fin_cases k
  · change umodAct K j l hl (b22Mk K (FreeAlgebra.ι K _)) _ = 0
    rw [hact]; exact kill _ (Or.inl rfl)
  · rcases hi2 with rfl | rfl
    · change umodAct K j l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d02))) _ = 0
      rw [hact]; exact kill (Sum.inr d02) (Or.inr (Or.inl rfl))
    · change umodAct K j l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d01))) _ = 0
      rw [hact]; exact kill (Sum.inr d01) (Or.inr (Or.inl rfl))
  · rcases hi2 with rfl | rfl
    · change umodAct K j l hl (b22Arr K d01 * b22Arr K d02) _ = 0
      simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
      rw [kill (Sum.inr d02) (Or.inr (Or.inl rfl)), map_zero]
    · change umodAct K j l hl (b22Arr K d02 * b22Arr K d01) _ = 0
      simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
      rw [kill (Sum.inr d01) (Or.inr (Or.inl rfl)), map_zero]
  · rcases hi2 with rfl | rfl
    · change umodAct K j l hl (b22Arr K d02 * (b22Arr K d01 * b22Arr K d02)) _ = 0
      simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
      rw [kill (Sum.inr d02) (Or.inr (Or.inl rfl)), map_zero, map_zero]
    · change umodAct K j l hl (b22Arr K d01 * (b22Arr K d02 * b22Arr K d01)) _ = 0
      simp only [map_mul, Module.End.mul_apply, b22Arr, hact]
      rw [kill (Sum.inr d01) (Or.inr (Or.inl rfl)), map_zero, map_zero]
  · rcases hi2 with rfl | rfl
    · change umodAct K j l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d10))) _ = 0
      rw [hact]; exact kill (Sum.inr d10) (Or.inr (Or.inr rfl))
    · change umodAct K j l hl (b22Mk K (FreeAlgebra.ι K (Sum.inr d20))) _ = 0
      rw [hact]; exact kill (Sum.inr d20) (Or.inr (Or.inr rfl))

/-- Canonical shift `B22 K`-homomorphism `UMod K i l₁ → UMod K j l₂` of shift `s`. -/
private noncomputable def shiftHom (K : Type u) [Field K] {i j : Fin 2} {l₁ l₂ : ℕ}
    (hl₁ : l₁ ≤ 5) (hl₂ : l₂ ≤ 5) (s : ℕ) (hs : s < l₂) (hpar : (j.1 + s) % 2 = i.1)
    (hlen : l₂ ≤ s + l₁) :
    @LinearMap (B22 K) (B22 K) _ _ (RingHom.id _) (UMod K i l₁) (UMod K j l₂) _ _
      (umodInst K i l₁ hl₁) (umodInst K j l₂ hl₂) := by
  let _ := umodInst K i l₁ hl₁
  let _ := umodInst K j l₂ hl₂
  have := umodTower K i l₁ hl₁
  have := umodTower K j l₂ hl₂
  let φ : UMod K i l₁ →ₗ[K] UMod K j l₂ :=
    { toFun := fun f r => if h : s ≤ r.1 then f ⟨r.1 - s, by omega⟩ else 0
      map_add' := fun f g => funext fun r => by dsimp; split_ifs <;> simp
      map_smul' := fun c f => funext fun r => by dsimp; split_ifs <;> simp }
  refine { toFun := φ, map_add' := φ.map_add', map_smul' := umod_linear_of_gen K φ ?_ }
  have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
  have he01 := edge0_ne_edge1
  have hi2 : i.1 < 2 := i.2
  have hj2 : j.1 < 2 := j.2
  have hmod : ∀ m : ℕ, (i.1 + m) % 2 = (j.1 + (s + m)) % 2 := fun m => by
    rw [← hpar, ← Nat.add_assoc]; omega
  intro g f; funext ⟨r, hr⟩
  have hr5 : r < 5 := lt_of_lt_of_le hr hl₂
  change φ (umodAct K i l₁ hl₁ (b22Mk K (FreeAlgebra.ι K g)) f) ⟨r, hr⟩ =
    umodAct K j l₂ hl₂ (b22Mk K (FreeAlgebra.ι K g)) (φ f) ⟨r, hr⟩
  rw [umodAct_gen, umodAct_gen]
  rcases g with e | d
  · rcases star22_edge_cases e with rfl | rfl <;>
      (dsimp only [φ, genEnd, LinearMap.coe_mk, AddHom.coe_mk]
       simp only [↓reduceIte, if_neg he01.symm]
       split_ifs <;> first | rfl | (exfalso; have := hmod (r - s); omega))
  · have h_arrow : ∀ (a p : ℕ), a = 1 ∨ a = 4 →
        (if hs1 : s ≤ r then
          if ha1 : a ≤ r - s ∧ (i.1 + (r - s)) % 2 = p then
            f ⟨r - s - a, by omega⟩ else 0
         else 0) =
        (if ha2 : a ≤ r ∧ (j.1 + r) % 2 = p then
          if hs2 : s ≤ r - a then f ⟨r - a - s, by omega⟩ else 0
         else 0) := fun a p _ => by
      split_ifs
      all_goals first
        | rfl
        | (congr 1; ext; dsimp; omega)
        | (exfalso; have := hmod (r - s); omega)
    rcases star22_dart_cases d with rfl | rfl | rfl | rfl
    · simpa only [φ, genEnd, LinearMap.coe_mk, AddHom.coe_mk, ↓reduceIte] using
        h_arrow 1 0 (Or.inl rfl)
    · simpa only [φ, genEnd, LinearMap.coe_mk, AddHom.coe_mk, if_neg hne01_02.symm, ↓reduceIte]
        using h_arrow 1 1 (Or.inl rfl)
    · simpa only [φ, genEnd, LinearMap.coe_mk, AddHom.coe_mk, if_neg hne01_10.symm,
        if_neg hne02_10.symm, ↓reduceIte] using h_arrow 4 0 (Or.inr rfl)
    · simpa only [φ, genEnd, LinearMap.coe_mk, AddHom.coe_mk, if_neg hne01_20.symm,
        if_neg hne02_20.symm, if_neg hne10_20.symm] using h_arrow 4 1 (Or.inr rfl)

private lemma shiftHom_apply (K : Type u) [Field K] {i j : Fin 2} {l₁ l₂ : ℕ}
    (hl₁ : l₁ ≤ 5) (hl₂ : l₂ ≤ 5) (s : ℕ) (hs : s < l₂) (hpar : (j.1 + s) % 2 = i.1)
    (hlen : l₂ ≤ s + l₁) (f : UMod K i l₁) (r : Fin l₂) :
    shiftHom K hl₁ hl₂ s hs hpar hlen f r =
      if h : s ≤ r.1 then f ⟨r.1 - s, by omega⟩ else 0 := rfl

private def validShifts (i j : Fin 2) (l₁ l₂ : ℕ) : Finset (Fin l₂) :=
  Finset.univ.filter fun s => (j.1 + s.1) % 2 = i.1 ∧ l₂ ≤ s.1 + l₁

/-- Every `B22 K`-homomorphism `UMod K i l₁ → UMod K j l₂` is uniquely a `K`-linear combination of
`shiftHom` over `validShifts i j l₁ l₂`, determined by evaluation on `Pi.single 0 1`. -/
private lemma umod_hom_decomp (K : Type u) [Field K] {i j : Fin 2} {l₁ l₂ : ℕ}
    (hl₁0 : 0 < l₁) (hl₁ : l₁ ≤ 5) (hl₂ : l₂ ≤ 5)
    (ψ : @LinearMap (B22 K) (B22 K) _ _ (RingHom.id _) (UMod K i l₁) (UMod K j l₂) _ _
      (umodInst K i l₁ hl₁) (umodInst K j l₂ hl₂)) :
    (∀ s : Fin l₂, s ∉ validShifts i j l₁ l₂ → ψ (Pi.single ⟨0, hl₁0⟩ 1) s = 0) ∧
    (∀ f : UMod K i l₁, ∀ r : Fin l₂,
      ψ f r = ∑ s ∈ validShifts i j l₁ l₂,
        ψ (Pi.single ⟨0, hl₁0⟩ 1) s *
          (if h : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ then f ⟨r.1 - s.1, h.2⟩ else 0)) := by
  let _ := umodInst K i l₁ hl₁
  let _ := umodInst K j l₂ hl₂
  have := umodTower K i l₁ hl₁
  have := umodTower K j l₂ hl₂
  have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
  have he01 := edge0_ne_edge1
  let v₀ : UMod K i l₁ := Pi.single ⟨0, hl₁0⟩ 1
  let w : UMod K j l₂ := ψ v₀
  have hpar_w : ∀ s : Fin l₂, (j.1 + s.1) % 2 ≠ i.1 → w s = 0 := fun s hne => by
    have he : umodAct K i l₁ hl₁ (b22Idem K i) v₀ = v₀ :=
      umod_word_top K i hl₁0 hl₁ 0 hl₁0
    have h1 : w s = umodAct K j l₂ hl₂ (b22Idem K i) w s := by
      change ψ v₀ s = (b22Idem K i • ψ v₀) s
      rw [← ψ.map_smul]; exact congrFun (congrArg ψ he.symm) s
    rw [h1]
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · rw [show b22Idem K 0 = b22Mk K (FreeAlgebra.ι K (Sum.inl edge0)) from rfl, umodAct_gen]
      simp only [genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]; exact if_neg hne
    · rw [show b22Idem K 1 = b22Mk K (FreeAlgebra.ι K (Sum.inl edge1)) from rfl, umodAct_gen]
      simp only [genEnd, if_neg he01.symm, LinearMap.coe_mk, AddHom.coe_mk]; exact if_neg hne
  have ps0 : ∀ (a b : Fin l₁), a.1 ≠ b.1 →
      (Pi.single b (1 : K) : Fin l₁ → K) a = 0 :=
    fun a b h => by rw [Pi.single_apply, if_neg (fun e => h (congrArg Fin.val e))]
  have hstep_w : ∀ (m : ℕ) (r : Fin l₂),
      (genEnd K j l₂ (Sum.inr (if (i.1 + m + 1) % 2 = 0 then d01 else d02))
        (if h : m < l₁ then ψ (Pi.single ⟨m, h⟩ 1) else 0)) r =
        if h : m + 1 ≤ r.1 ∧ (j.1 + r.1) % 2 = (i.1 + m + 1) % 2 then
          w ⟨r.1 - (m + 1), by omega⟩
        else 0 := by
    intro m; induction m with
    | zero =>
      intro r
      rw [dif_pos hl₁0]
      by_cases hp : (i.1 + 0 + 1) % 2 = 0
      · rw [if_pos hp]
        simp only [genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : 1 ≤ r.1 ∧ (j.1 + r.1) % 2 = 0
        · rw [dif_pos h, dif_pos ⟨h.1, by omega⟩]
        · rw [dif_neg h, dif_neg (by omega)]
      · rw [if_neg hp]
        simp only [genEnd, if_neg hne01_02.symm, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h : 1 ≤ r.1 ∧ (j.1 + r.1) % 2 = 1
        · rw [dif_pos h, dif_pos ⟨h.1, by omega⟩]
        · rw [dif_neg h, dif_neg (by omega)]
    | succ m ih =>
      intro r
      have hact : (if h : m + 1 < l₁ then ψ (Pi.single ⟨m + 1, h⟩ 1) else 0) =
          genEnd K j l₂ (Sum.inr (if (i.1 + m + 1) % 2 = 0 then d01 else d02))
            (if h : m < l₁ then ψ (Pi.single ⟨m, h⟩ 1) else 0) := by
        let d := if (i.1 + m + 1) % 2 = 0 then d01 else d02
        by_cases hm0 : m < l₁
        · rw [dif_pos hm0]
          have hsrc : genEnd K i l₁ (Sum.inr d) (Pi.single ⟨m, hm0⟩ 1) =
              if h : m + 1 < l₁ then Pi.single ⟨m + 1, h⟩ 1 else 0 := by
            funext ⟨t, ht⟩
            by_cases hp : (i.1 + m + 1) % 2 = 0
            · simp only [d, if_pos hp, genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
              by_cases htm : t = m + 1
              · subst htm; rw [dif_pos ⟨by omega, by omega⟩, dif_pos ht]; simp
              · split_ifs with h1 h2
                · rw [ps0 _ _ (by dsimp; omega), ps0 _ _ (by dsimp; omega)]
                · exact ps0 _ _ (by dsimp; omega)
                · exact (ps0 _ _ (by dsimp; omega)).symm
                · rfl
            · simp only [d, if_neg hp, genEnd, if_neg hne01_02.symm, ↓reduceIte,
                LinearMap.coe_mk, AddHom.coe_mk]
              by_cases htm : t = m + 1
              · subst htm; rw [dif_pos ⟨by omega, by omega⟩, dif_pos ht]; simp
              · split_ifs with h1 h2
                · rw [ps0 _ _ (by dsimp; omega), ps0 _ _ (by dsimp; omega)]
                · exact ps0 _ _ (by dsimp; omega)
                · exact (ps0 _ _ (by dsimp; omega)).symm
                · rfl
          have hmap : ψ (umodAct K i l₁ hl₁ (b22Arr K d) (Pi.single ⟨m, hm0⟩ 1)) =
              umodAct K j l₂ hl₂ (b22Arr K d) (ψ (Pi.single ⟨m, hm0⟩ 1)) :=
            ψ.map_smul (b22Arr K d) (Pi.single ⟨m, hm0⟩ 1)
          rw [b22Arr, umodAct_gen, umodAct_gen] at hmap
          rw [hsrc] at hmap
          by_cases hm1 : m + 1 < l₁
          · rw [dif_pos hm1] at hmap ⊢; exact hmap
          · rw [dif_neg hm1, map_zero] at hmap; rw [dif_neg hm1]; exact hmap
        · rw [dif_neg hm0, dif_neg (by omega), map_zero]
      rw [hact]
      by_cases hp : (i.1 + (m + 1) + 1) % 2 = 0
      · rw [if_pos hp]
        simp only [genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h1 : 1 ≤ r.1 ∧ (j.1 + r.1) % 2 = 0
        · rw [dif_pos h1]; exact (ih ⟨r.1 - 1, by omega⟩).trans (by
          by_cases h2 : m + 2 ≤ r.1
          · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, dif_pos ⟨h2, by omega⟩]
            congr 1; ext; dsimp; omega
          · rw [dif_neg (by dsimp; omega), dif_neg (by omega)])
        · rw [dif_neg h1, dif_neg (by omega)]
      · rw [if_neg hp]
        simp only [genEnd, if_neg hne01_02.symm, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
        by_cases h1 : 1 ≤ r.1 ∧ (j.1 + r.1) % 2 = 1
        · rw [dif_pos h1]; exact (ih ⟨r.1 - 1, by omega⟩).trans (by
          by_cases h2 : m + 2 ≤ r.1
          · rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩, dif_pos ⟨h2, by omega⟩]
            congr 1; ext; dsimp; omega
          · rw [dif_neg (by dsimp; omega), dif_neg (by omega)])
        · rw [dif_neg h1, dif_neg (by omega)]
  have hpsi_single : ∀ (m : Fin l₁) (r : Fin l₂),
      ψ (Pi.single m 1) r =
        if h : m.1 ≤ r.1 ∧ (j.1 + r.1) % 2 = (i.1 + m.1) % 2 then
          w ⟨r.1 - m.1, by omega⟩
        else 0 := by
    intro ⟨m, hm⟩ r
    cases m with
    | zero =>
      by_cases hp : (j.1 + r.1) % 2 = i.1
      · rw [dif_pos ⟨Nat.zero_le _,
          by dsimp; rwa [Nat.mod_eq_of_lt i.2]⟩]
        rfl
      · rw [dif_neg (by
          dsimp; rw [Nat.mod_eq_of_lt i.2]; exact not_and_of_not_right _ hp)]
        exact hpar_w r hp
    | succ m =>
      have h0 := hstep_w m r
      have hm0 : m < l₁ := by omega
      rw [dif_pos hm0] at h0
      have hmap := ψ.map_smul
        (b22Arr K (if (i.1 + m + 1) % 2 = 0 then d01 else d02)) (Pi.single ⟨m, hm0⟩ 1)
      have hsrc : genEnd K i l₁ (Sum.inr (if (i.1 + m + 1) % 2 = 0 then d01 else d02))
          (Pi.single ⟨m, hm0⟩ 1) = Pi.single ⟨m + 1, hm⟩ 1 := by
        funext ⟨t, ht⟩
        by_cases hp : (i.1 + m + 1) % 2 = 0
        · simp only [if_pos hp, genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk]
          by_cases htm : t = m + 1
          · subst htm; rw [dif_pos ⟨by omega, by omega⟩]; simp
          · split_ifs
            · rw [ps0 _ _ (by dsimp; omega), ps0 _ _ (by dsimp; omega)]
            · exact (ps0 _ _ (by dsimp; omega)).symm
        · simp only [if_neg hp, genEnd, if_neg hne01_02.symm, ↓reduceIte,
            LinearMap.coe_mk, AddHom.coe_mk]
          by_cases htm : t = m + 1
          · subst htm; rw [dif_pos ⟨by omega, by omega⟩]; simp
          · split_ifs
            · rw [ps0 _ _ (by dsimp; omega), ps0 _ _ (by dsimp; omega)]
            · exact (ps0 _ _ (by dsimp; omega)).symm
      change ψ (umodAct K i l₁ hl₁ (b22Arr K _) _) =
        umodAct K j l₂ hl₂ (b22Arr K _) _ at hmap
      rw [b22Arr, umodAct_gen, umodAct_gen] at hmap
      rw [hsrc] at hmap
      exact (congrFun hmap r).trans h0
  have hvan : ∀ s : Fin l₂, s ∉ validShifts i j l₁ l₂ → w s = 0 := fun s hs => by
    simp only [validShifts, Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hs
    by_cases hp : (j.1 + s.1) % 2 = i.1
    · have hlt : s.1 + l₁ < l₂ := by have := hs hp; omega
      have h0 := hstep_w (l₁ - 1) ⟨s.1 + l₁, hlt⟩
      have hm1 : l₁ - 1 + 1 = l₁ := by omega
      have hkill : genEnd K i l₁ (Sum.inr (if (i.1 + (l₁ - 1) + 1) % 2 = 0 then d01 else d02))
          (Pi.single ⟨l₁ - 1, by omega⟩ 1) = 0 := by
        funext ⟨t, ht⟩
        by_cases hq : (i.1 + (l₁ - 1) + 1) % 2 = 0
        · simp only [if_pos hq, genEnd, ↓reduceIte, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply]
          split_ifs
          · exact ps0 _ _ (by dsimp; omega)
          · rfl
        · simp only [if_neg hq, genEnd, if_neg hne01_02.symm, ↓reduceIte, LinearMap.coe_mk,
            AddHom.coe_mk, Pi.zero_apply]
          split_ifs
          · exact ps0 _ _ (by dsimp; omega)
          · rfl
      rw [dif_pos (by omega)] at h0
      have hmap := ψ.map_smul
        (b22Arr K (if (i.1 + (l₁ - 1) + 1) % 2 = 0 then d01 else d02))
        (Pi.single ⟨l₁ - 1, by omega⟩ 1)
      change ψ (umodAct K i l₁ hl₁ (b22Arr K _) _) =
        umodAct K j l₂ hl₂ (b22Arr K _) _ at hmap
      rw [b22Arr, umodAct_gen, umodAct_gen] at hmap
      rw [hkill, map_zero] at hmap
      have hmap' : (0 : K) = _ := congrFun hmap ⟨s.1 + l₁, hlt⟩
      have hzero : (0 : K) = _ := hmap'.trans h0
      rw [dif_pos ⟨by dsimp; omega, by dsimp; omega⟩] at hzero
      convert hzero.symm using 2; ext; dsimp; omega
    · exact hpar_w s hp
  refine ⟨hvan, fun f r => ?_⟩
  have hf : f = ∑ m : Fin l₁, f m • Pi.single m (1 : K) := by
    funext m; simp [Pi.single_apply]
  have hlin : ψ f = ∑ m : Fin l₁, f m • ψ (Pi.single m 1) := by
    conv_lhs => rw [hf]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have := ψ.map_smul (algebraMap K (B22 K) (f m)) (Pi.single m 1)
    rwa [algebraMap_smul, algebraMap_smul] at this
  have hcond : ∀ {s : Fin l₂}
      (hne : (if h : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ then f ⟨r.1 - s.1, h.2⟩ * w s else 0) ≠ 0),
      s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ := fun {s} hne => by
    by_cases hc : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁
    · exact hc
    · exact absurd (dif_neg hc) hne
  have hrhs : ∀ s ∈ validShifts i j l₁ l₂,
      w s * (if h : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ then f ⟨r.1 - s.1, h.2⟩ else 0) =
      if h : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ then f ⟨r.1 - s.1, h.2⟩ * w s else 0 := by
    intro s _
    by_cases h1 : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁
    · rw [dif_pos h1, dif_pos h1, mul_comm]
    · rw [dif_neg h1, dif_neg h1, mul_zero]
  calc ψ f r
      = ∑ m : Fin l₁, f m *
          (if h : m.1 ≤ r.1 ∧ (j.1 + r.1) % 2 = (i.1 + m.1) % 2 then
            w ⟨r.1 - m.1, by omega⟩ else 0) := by
          rw [hlin, Finset.sum_apply]; simp only [Pi.smul_apply, smul_eq_mul, hpsi_single]
    _ = ∑ s ∈ validShifts i j l₁ l₂,
          if h : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ then f ⟨r.1 - s.1, h.2⟩ * w s else 0 := by
          symm
          refine Finset.sum_bij_ne_zero (fun s _ h => ⟨r.1 - s.1, (hcond h).2⟩) ?_ ?_ ?_ ?_
          · intro _ _ _; exact Finset.mem_univ _
          · intro s₁ _ h₁ s₂ _ h₂ heq
            have c₁ := hcond h₁; have c₂ := hcond h₂
            have hv := congrArg Fin.val heq; dsimp at hv
            exact Fin.ext (by omega)
          · intro m _ hm
            have hmr : m.1 ≤ r.1 ∧ (j.1 + r.1) % 2 = (i.1 + m.1) % 2 := by
              by_contra hc; exact hm (by rw [dif_neg hc, mul_zero])
            rw [dif_pos hmr] at hm
            let s : Fin l₂ := ⟨r.1 - m.1, by omega⟩
            have hs_mem : s ∈ validShifts i j l₁ l₂ := by
              by_contra hnm; exact hm (by rw [hvan s hnm, mul_zero])
            have hsc : s.1 ≤ r.1 ∧ r.1 - s.1 < l₁ := ⟨by dsimp [s]; omega, by dsimp [s]; omega⟩
            refine ⟨s, hs_mem, ?_, Fin.ext (by dsimp [s]; omega)⟩
            rw [dif_pos hsc]
            rwa [show (⟨r.1 - s.1, hsc.2⟩ : Fin l₁) = m from Fin.ext (by dsimp [s]; omega)]
          · intro s hs hne
            have hsr := hcond hne
            rcases (Finset.mem_filter.mp hs).2 with ⟨hp, _⟩
            rw [dif_pos hsr, dif_pos ⟨by dsimp; omega, by dsimp; omega⟩]
            exact congrArg (f ⟨r.1 - s.1, hsr.2⟩ * ·) (congrArg w (Fin.ext (by dsimp; omega)))
    _ = _ := Finset.sum_congr rfl fun s hs => (hrhs s hs).symm

private lemma umodSMulComm (K : Type u) [Field K] (i : Fin 2) (l : ℕ) (hl : l ≤ 5) :
    @SMulCommClass (B22 K) K (UMod K i l) (umodInst K i l hl).toSMul _ := by
  let _ := umodInst K i l hl
  exact ⟨fun a c f => (umodAct K i l hl a).map_smul c f⟩

/-! ### 3. The `4`-summand non-NCR PNCR `M = N(0,5) ⊕ N(1,5) ⊕ N(0,2) ⊕ N(1,4)` -/

private def yPar : Fin 4 → Fin 2 | 0 => 0 | 1 => 1 | 2 => 0 | 3 => 1
private def yLen : Fin 4 → ℕ | 0 => 5 | 1 => 5 | 2 => 2 | 3 => 4

private lemma yLen_pos (k : Fin 4) : 0 < yLen k := by fin_cases k <;> simp [yLen]
private lemma yLen_le (k : Fin 4) : yLen k ≤ 5 := by fin_cases k <;> simp [yLen]

private abbrev YMod (K : Type u) (k : Fin 4) : Type u := UMod K (yPar k) (yLen k)

private noncomputable instance yModInst (K : Type u) [Field K] (k : Fin 4) :
    Module (B22 K) (YMod K k) :=
  umodInst K (yPar k) (yLen k) (yLen_le k)

private instance yModTower (K : Type u) [Field K] (k : Fin 4) :
    IsScalarTower K (B22 K) (YMod K k) :=
  umodTower K (yPar k) (yLen k) (yLen_le k)

private instance yModSMulComm (K : Type u) [Field K] (k : Fin 4) :
    SMulCommClass (B22 K) K (YMod K k) :=
  umodSMulComm K (yPar k) (yLen k) (yLen_le k)

private noncomputable def yModHomEquiv (K : Type u) [Field K] (i j : Fin 4) :
    (YMod K i →ₗ[B22 K] YMod K j) ≃ₗ[K]
      (validShifts (yPar i) (yPar j) (yLen i) (yLen j) → K) where
  toFun := fun ψ s => ψ (Pi.single ⟨0, yLen_pos i⟩ 1) s.1
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  invFun := fun c => ∑ s : validShifts (yPar i) (yPar j) (yLen i) (yLen j),
    c s • shiftHom K (yLen_le i) (yLen_le j) s.1.1 s.1.2 (Finset.mem_filter.mp s.2).2.1
      (Finset.mem_filter.mp s.2).2.2
  left_inv := fun ψ => by
    rcases umod_hom_decomp K (yLen_pos i) (yLen_le i) (yLen_le j) ψ with ⟨_, hdec⟩
    apply LinearMap.ext; intro f; funext r
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.univ_eq_attach, hdec f r,
      ← Finset.sum_attach (validShifts (yPar i) (yPar j) (yLen i) (yLen j))]
    refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ => ?_
    have hlen : yLen j ≤ s.1 + yLen i := (Finset.mem_filter.mp hs).2.2
    rw [shiftHom_apply]
    by_cases h1 : s.1 ≤ r.1
    · have hsub : r.1 - s.1 < yLen i := by have := r.2; omega
      rw [dif_pos h1, dif_pos ⟨h1, hsub⟩]
    · rw [dif_neg h1, dif_neg (fun h => h1 h.1)]
  right_inv := fun c => by
    ext ⟨s, hs⟩
    simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
      smul_eq_mul]
    rw [Finset.sum_eq_single ⟨s, hs⟩]
    · rw [shiftHom_apply, dif_pos le_rfl]; simp
    · rintro ⟨t, ht⟩ _ hne
      rw [shiftHom_apply]
      by_cases hts : t.1 ≤ s.1
      · rw [dif_pos hts]
        have hne' : t.1 ≠ s.1 := fun h => hne (Subtype.ext (Fin.ext h))
        have h0 : (Pi.single (⟨0, yLen_pos i⟩ : Fin (yLen i)) (1 : K) : Fin (yLen i) → K)
            ⟨s.1 - t.1, by have := (Finset.mem_filter.mp ht).2.2; omega⟩ = 0 := by
          rw [Pi.single_apply, if_neg (by
            intro e; have := congrArg Fin.val e; dsimp at this; omega)]
        rw [h0, mul_zero]
      · rw [dif_neg hts, mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h

private abbrev MMod (K : Type u) : Type u := ∀ k : Fin 4, YMod K k
private abbrev Lam (K : Type u) [Field K] : Type u := Module.End (B22 K) (MMod K)

private lemma mMod_faithful (K : Type u) [Field K] : FaithfulSMul (B22 K) (MMod K) := by
  refine ⟨fun {a₁ a₂} h => ?_⟩
  suffices ∀ a : B22 K, (∀ m : MMod K, a • m = 0) → a = 0 by
    exact sub_eq_zero.mp (this (a₁ - a₂) fun m => by rw [sub_smul, h m, sub_self])
  intro a ha
  rcases b22_span K a with ⟨c, rfl⟩
  have hc : ∀ (i : Fin 2) (k : Fin 5), c i k = 0 := by
    intro i k
    let idx : Fin 4 := if i = 0 then 0 else 1
    let m : MMod K := Pi.single idx (Pi.single ⟨0, yLen_pos idx⟩ 1)
    have h0 := congrFun (congrFun (ha m) idx) ⟨k.1, by fin_cases i <;> exact k.2⟩
    have hm : m idx = Pi.single ⟨0, yLen_pos idx⟩ 1 := Pi.single_eq_same idx _
    change (umodAct K (yPar idx) (yLen idx) (yLen_le idx)
      (∑ j : Fin 2, ∑ t : Fin 5, c j t • b22Word K j t) (m idx)) _ = 0 at h0
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply] at h0
    rw [hm] at h0
    rcases (show i = 0 ∨ i = 1 by fin_cases i <;> simp) with rfl | rfl
    · change (∑ j : Fin 2, ∑ t : Fin 5, c j t • umodAct K 0 5 le_rfl
        (b22Word K j t) (Pi.single ⟨0, by omega⟩ 1)) k = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp_rw [umod_word_other K 1 0 (by simp) (by omega) le_rfl, smul_zero,
        Finset.sum_const_zero, add_zero,
        show ∀ t : Fin 5, umodAct K 0 5 le_rfl (b22Word K 0 t) (Pi.single ⟨0, by omega⟩ 1) =
          Pi.single t 1 from fun t => umod_word_top K 0 (by omega) le_rfl t.1 t.2] at h0
      rw [Finset.sum_apply, Finset.sum_eq_single k] at h0
      · simpa using h0
      · intro t _ htk; simp [Pi.single_eq_of_ne htk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    · change (∑ j : Fin 2, ∑ t : Fin 5, c j t • umodAct K 1 5 le_rfl
        (b22Word K j t) (Pi.single ⟨0, by omega⟩ 1)) k = 0 at h0
      rw [Fin.sum_univ_two] at h0
      simp_rw [umod_word_other K 0 1 (by simp) (by omega) le_rfl, smul_zero,
        Finset.sum_const_zero, zero_add,
        show ∀ t : Fin 5, umodAct K 1 5 le_rfl (b22Word K 1 t) (Pi.single ⟨0, by omega⟩ 1) =
          Pi.single t 1 from fun t => umod_word_top K 1 (by omega) le_rfl t.1 t.2] at h0
      rw [Finset.sum_apply, Finset.sum_eq_single k] at h0
      · simpa using h0
      · intro t _ htk; simp [Pi.single_eq_of_ne htk.symm]
      · intro hk; exact absurd (Finset.mem_univ k) hk
  simp [hc]

private noncomputable def mInc (K : Type u) [Field K] (k : Fin 4) : YMod K k →ₗ[B22 K] MMod K :=
  LinearMap.single (B22 K) (YMod K) k

private noncomputable def mProj (K : Type u) [Field K] (k : Fin 4) : MMod K →ₗ[B22 K] YMod K k :=
  LinearMap.proj k

private noncomputable def lamE (K : Type u) [Field K] (k : Fin 4) : Lam K :=
  (mInc K k).comp (mProj K k)

private lemma lamE_props (K : Type u) [Field K] :
    (∀ k, IsIdempotentElem (lamE K k)) ∧
    (∀ j k, j ≠ k → lamE K j * lamE K k = 0) ∧
    (∑ k : Fin 4, lamE K k) = 1 := by
  refine ⟨fun k => LinearMap.ext fun m => ?_, fun j k hjk => LinearMap.ext fun m => ?_,
    LinearMap.ext fun m => ?_⟩
  · ext t; simp [lamE, mInc, mProj]
  · ext t; simp [lamE, mInc, mProj, hjk]
  · ext t; simp [lamE, mInc, mProj]

/-- Diagonal scalar character `χ_k(f)` reading the `s = 0` coefficient of `f_{k, k}`. -/
private noncomputable def lamChar (K : Type u) [Field K] (k : Fin 4) : Lam K →+* K where
  toFun := fun f => (mProj K k (f (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)))) ⟨0, yLen_pos k⟩
  map_one' := by simp [mProj, mInc]
  map_zero' := rfl
  map_add' := fun _ _ => rfl
  map_mul' := fun f g => by
    let gk : YMod K k →ₗ[B22 K] MMod K := g.comp (mInc K k)
    have hsum : g (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)) =
        ∑ j : Fin 4, mInc K j (mProj K j (gk (Pi.single ⟨0, yLen_pos k⟩ 1))) := by
      ext j; simp [mInc, mProj, gk]
    change mProj K k (f (g (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)))) ⟨0, yLen_pos k⟩ =
      mProj K k (f (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1))) ⟨0, yLen_pos k⟩ *
        mProj K k (gk (Pi.single ⟨0, yLen_pos k⟩ 1)) ⟨0, yLen_pos k⟩
    rw [hsum, map_sum, map_sum, Finset.sum_apply]
    have hterm : ∀ j : Fin 4,
        mProj K k (f (mInc K j (mProj K j (gk (Pi.single ⟨0, yLen_pos k⟩ 1)))))
          ⟨0, yLen_pos k⟩ =
        if j = k then
          mProj K k (f (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1))) ⟨0, yLen_pos k⟩ *
            mProj K k (gk (Pi.single ⟨0, yLen_pos k⟩ 1)) ⟨0, yLen_pos k⟩
        else 0 := by
      intro j
      let fjk : YMod K j →ₗ[B22 K] YMod K k := (mProj K k).comp (f.comp (mInc K j))
      let gkj : YMod K k →ₗ[B22 K] YMod K j := (mProj K j).comp gk
      rcases umod_hom_decomp K (yLen_pos j) (yLen_le j) (yLen_le k) fjk with ⟨_, hdf⟩
      rcases umod_hom_decomp K (yLen_pos k) (yLen_le k) (yLen_le j) gkj with ⟨hvg, _⟩
      change fjk (gkj (Pi.single ⟨0, yLen_pos k⟩ 1)) ⟨0, yLen_pos k⟩ = _
      rw [hdf]
      by_cases hjk : j = k
      · subst hjk; rw [if_pos rfl]
        have h0mem : (⟨0, yLen_pos j⟩ : Fin (yLen j)) ∈
            validShifts (yPar j) (yPar j) (yLen j) (yLen j) := by
          simp [validShifts, Nat.mod_eq_of_lt (yPar j).2]
        rw [Finset.sum_eq_single ⟨0, yLen_pos j⟩]
        · rw [dif_pos ⟨le_rfl, yLen_pos j⟩]; rfl
        · intro s _ hs
          rw [dif_neg (fun h => hs (Fin.ext (Nat.le_zero.mp h.1))), mul_zero]
        · intro h; exact absurd h0mem h
      · rw [if_neg hjk]
        refine Finset.sum_eq_zero fun s hs => ?_
        by_cases hs0 : s.1 = 0
        · have hsub : (⟨0, yLen_pos k⟩ : Fin (yLen k)).1 - s.1 < yLen j := by
            have := yLen_pos j; dsimp; omega
          rw [dif_pos ⟨Nat.le_of_eq hs0, hsub⟩]
          have hlen_f := (Finset.mem_filter.mp hs).2.2
          have hpar_f := (Finset.mem_filter.mp hs).2.1
          rw [hs0, zero_add] at hlen_f
          rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt (yPar k).2] at hpar_f
          have hlt : yLen k < yLen j := by
            fin_cases j <;> fin_cases k <;> try exact absurd rfl hjk
            all_goals simp only [yPar, yLen] at hlen_f hpar_f ⊢; omega
          have hnot : (⟨0, yLen_pos j⟩ : Fin (yLen j)) ∉
              validShifts (yPar k) (yPar j) (yLen k) (yLen j) := by
            simp [validShifts]; omega
          have h0 : (⟨(⟨0, yLen_pos k⟩ : Fin (yLen k)).1 - s.1, hsub⟩ : Fin (yLen j)) =
              ⟨0, yLen_pos j⟩ := Fin.ext (by change 0 - s.1 = 0; omega)
          rw [h0, hvg ⟨0, yLen_pos j⟩ hnot, mul_zero]
        · rw [dif_neg (fun h => hs0 (Nat.le_zero.mp h.1)), mul_zero]
    simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private lemma lamChar_lamE (K : Type u) [Field K] (j k : Fin 4) :
    lamChar K j (lamE K k) = if j = k then 1 else 0 := by
  by_cases h : j = k
  · subst h; simp [lamChar, lamE, mInc, mProj]
  · simp [lamChar, lamE, mInc, mProj, h]

/-- Weight `2 * r + (1 if k ∈ {2, 3} else 0) ∈ {0, ..., 8}` strictly increased by `J(Λ)`. -/
private def mWeight (k : Fin 4) (r : ℕ) : ℕ :=
  2 * r + if 2 ≤ k.1 then 1 else 0

private lemma lamRad_step (K : Type u) [Field K] {f : Lam K}
    (hf : ∀ k, lamChar K k f = 0) {d : ℕ} {m : MMod K}
    (hm : ∀ k (r : Fin (yLen k)), mWeight k r.1 < d → m k r = 0) :
    ∀ k (r : Fin (yLen k)), mWeight k r.1 < d + 1 → (f m) k r = 0 := by
  intro k r hr
  have hsum : m = ∑ j : Fin 4, mInc K j (m j) := by ext j; simp [mInc]
  have hfm : (f m) k r = ∑ j : Fin 4, ((mProj K k).comp (f.comp (mInc K j))) (m j) r := by
    conv_lhs => rw [hsum]
    simp [mProj]
  rw [hfm]
  refine Finset.sum_eq_zero fun j _ => ?_
  let fjk : YMod K j →ₗ[B22 K] YMod K k := (mProj K k).comp (f.comp (mInc K j))
  rcases umod_hom_decomp K (yLen_pos j) (yLen_le j) (yLen_le k) fjk with ⟨_, hdf⟩
  rw [hdf]
  refine Finset.sum_eq_zero fun s hs => ?_
  by_cases hsr : s.1 ≤ r.1 ∧ r.1 - s.1 < yLen j
  · rw [dif_pos hsr]
    by_cases hs0 : s.1 = 0
    · by_cases hjk : j = k
      · subst hjk
        have hs' : s = ⟨0, yLen_pos j⟩ := Fin.ext hs0
        have hf0 : fjk (Pi.single ⟨0, yLen_pos j⟩ 1) s = lamChar K j f := by rw [hs']; rfl
        rw [hf0, hf j, zero_mul]
      · have hlen := (Finset.mem_filter.mp hs).2.2
        have hpar := (Finset.mem_filter.mp hs).2.1
        rw [hs0, zero_add] at hlen
        rw [hs0, Nat.add_zero, Nat.mod_eq_of_lt (yPar k).2] at hpar
        have hdrop : mWeight j (r.1 - s.1) < d := by
          rw [hs0, Nat.sub_zero]
          fin_cases j <;> fin_cases k <;> try exact absurd rfl hjk
          all_goals dsimp [yPar, yLen, mWeight] at hlen hpar hr ⊢; omega
        rw [hm j _ hdrop, mul_zero]
    · have hdrop : mWeight j (r.1 - s.1) < d := by
        simp only [mWeight] at hr ⊢; split_ifs at hr ⊢ <;> omega
      rw [hm j _ hdrop, mul_zero]
  · rw [dif_neg hsr, mul_zero]

private lemma lamRad_pow_nine (K : Type u) [Field K] (fs : Fin 9 → Lam K)
    (hfs : ∀ t, ∀ k, lamChar K k (fs t) = 0) :
    (List.ofFn fs).prod = 0 := by
  have haux : ∀ (n : ℕ) (gs : Fin n → Lam K), (∀ t, ∀ k, lamChar K k (gs t) = 0) →
      ∀ m : MMod K, ∀ k (r : Fin (yLen k)), mWeight k r.1 < n →
        ((List.ofFn gs).prod m) k r = 0 := by
    intro n; induction n with
    | zero => intro _ _ _ _ _ h; omega
    | succ n ih =>
      intro gs hgs m k r hr
      rw [List.ofFn_succ, List.prod_cons, Module.End.mul_apply]
      exact lamRad_step K (hgs 0) (ih (fun t => gs t.succ) (fun t => hgs t.succ) m) k r hr
  apply LinearMap.ext; intro m; funext k r
  have hw : mWeight k r.1 < 9 := by
    have hlt := r.2; fin_cases k <;> (dsimp [yLen, mWeight] at hlt ⊢; omega)
  exact haux 9 fs hfs m k r hw

private lemma lamRad_nilpotent (K : Type u) [Field K] {f : Lam K}
    (hf : ∀ k, lamChar K k f = 0) : f ^ 9 = 0 := by
  have h := lamRad_pow_nine K (fun _ => f) (fun _ => hf)
  rwa [List.ofFn_const, List.prod_replicate] at h

private lemma lam_isUnit_iff (K : Type u) [Field K] (f : Lam K) :
    IsUnit f ↔ ∀ k : Fin 4, lamChar K k f ≠ 0 := by
  refine ⟨fun ⟨u, hu⟩ k h0 => ?_, fun hnz => ?_⟩
  · have h1 : lamChar K k (u.1 * u.inv) = 1 := by rw [u.val_inv, map_one]
    rw [map_mul, hu, h0, zero_mul] at h1; exact zero_ne_one h1
  · let d : Lam K := ∑ k : Fin 4, (lamChar K k f)⁻¹ • lamE K k
    have hsmul : ∀ (j : Fin 4) (c : K) (x : Lam K),
        lamChar K j (c • x) = c * lamChar K j x := fun j c x => by
      change lamChar K j (algebraMap K (Lam K) c * x) = _
      rw [map_mul]
      suffices lamChar K j (algebraMap K (Lam K) c) = c by rw [this]
      simp [lamChar, Algebra.algebraMap_eq_smul_one, mProj, mInc]
    have hdf : ∀ j, lamChar K j (1 - d * f) = 0 := fun j => by
      rw [map_sub, map_one, map_mul, map_sum]
      simp_rw [hsmul, lamChar_lamE]
      simp [inv_mul_cancel₀ (hnz j)]
    have hfd : ∀ j, lamChar K j (1 - f * d) = 0 := fun j => by
      rw [map_sub, map_mul, mul_comm, ← map_mul, ← map_sub]; exact hdf j
    let n₁ := 1 - d * f
    let n₂ := 1 - f * d
    have hgeom : ∀ (x : Lam K) (m : ℕ),
        (∑ t ∈ Finset.range m, x ^ t) * (1 - x) = 1 - x ^ m ∧
        (1 - x) * (∑ t ∈ Finset.range m, x ^ t) = 1 - x ^ m := fun x m => by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, add_mul, ih.1, mul_add, ih.2, mul_sub, sub_mul,
          mul_one, one_mul, ← pow_succ, ← pow_succ']
        exact ⟨by abel, by abel⟩
    have h1 : (∑ t ∈ Finset.range 9, n₁ ^ t) * (d * f) = 1 := by
      rw [show d * f = 1 - n₁ by simp [n₁], (hgeom n₁ 9).1, lamRad_nilpotent K hdf, sub_zero]
    have h2 : (f * d) * (∑ t ∈ Finset.range 9, n₂ ^ t) = 1 := by
      rw [show f * d = 1 - n₂ by simp [n₂], (hgeom n₂ 9).2, lamRad_nilpotent K hfd, sub_zero]
    let lInv := (∑ t ∈ Finset.range 9, n₁ ^ t) * d
    let rInv := d * (∑ t ∈ Finset.range 9, n₂ ^ t)
    have hl : lInv * f = 1 := by simpa [lInv, mul_assoc] using h1
    have hr : f * rInv = 1 := by simpa [rInv, mul_assoc] using h2
    have heq : lInv = rInv := by rw [← mul_one lInv, ← hr, ← mul_assoc, hl, one_mul]
    exact ⟨⟨f, rInv, hr, heq ▸ hl⟩, rfl⟩

/-! ### 4. Proof of `HasCartanDet K (Lam K) 1` (`IsPNCR`) -/

private def cornerSubmod (K : Type u) [Field K] (R : Type u) [Ring R] [Algebra K R]
    (e₁ e₂ : R) : Submodule K R where
  carrier := { r : R | e₁ * r = r ∧ r * e₂ = r }
  zero_mem' := ⟨mul_zero e₁, zero_mul e₂⟩
  add_mem' := fun ha hb => ⟨by rw [mul_add, ha.1, hb.1], by rw [add_mul, ha.2, hb.2]⟩
  smul_mem' := fun c r hr => ⟨by rw [mul_smul_comm, hr.1], by rw [smul_mul_assoc, hr.2]⟩

private noncomputable def leftIdealHomEquiv (K : Type u) [Field K] (R : Type u) [Ring R]
    [Algebra K R] {e₁ e₂ : R} (h₁ : IsIdempotentElem e₁) (h₂ : IsIdempotentElem e₂) :
    (leftProjIdeal R e₁ →ₗ[R] leftProjIdeal R e₂) ≃ₗ[K] cornerSubmod K R e₁ e₂ where
  toFun := fun φ =>
    ⟨(φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1, by
      have hsm : e₁ • (⟨e₁, ⟨1, one_mul e₁⟩⟩ : leftProjIdeal R e₁) = ⟨e₁, ⟨1, one_mul e₁⟩⟩ :=
        Subtype.ext h₁.eq
      have h1 : e₁ * (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1 = (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1 :=
        congrArg Subtype.val ((φ.map_smul e₁ _).symm.trans (congrArg φ hsm))
      rcases (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).2 with ⟨y, hy⟩
      dsimp only [LinearMap.mulRight_apply] at hy
      exact ⟨h1, by rw [← hy, mul_assoc, h₂.eq]⟩⟩
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
  invFun := fun r =>
    { toFun := fun x =>
        ⟨x.1 * r.1, ⟨x.1 * r.1, by change x.1 * r.1 * e₂ = _; rw [mul_assoc, r.2.2]⟩⟩
      map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 r.1)
      map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 r.1) }
  left_inv := fun φ => LinearMap.ext fun x => Subtype.ext (by
    rcases x.2 with ⟨y, hy⟩; change y * e₁ = x.1 at hy
    have hx : x = y • ⟨e₁, ⟨1, one_mul e₁⟩⟩ := Subtype.ext hy.symm
    have h1 : (φ x).1 = y * (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1 :=
      congrArg Subtype.val ((congrArg φ hx).trans (φ.map_smul y _))
    change x.1 * (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1 = (φ x).1
    have heφ : e₁ * (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1 = (φ ⟨e₁, ⟨1, one_mul e₁⟩⟩).1 :=
      congrArg Subtype.val ((φ.map_smul e₁ _).symm.trans (congrArg φ (Subtype.ext h₁.eq)))
    rw [h1, ← hy, mul_assoc, heφ])
  right_inv := fun ⟨r, hr₁, _⟩ => Subtype.ext hr₁

private lemma lam_leftIdeal_isLocal (K : Type u) [Field K] (k : Fin 4) :
    IsLocalRing (Module.End (Lam K) (leftProjIdeal (Lam K) (lamE K k))) := by
  have he := (lamE_props K).1 k
  let P := leftProjIdeal (Lam K) (lamE K k)
  let eP : P := ⟨lamE K k, ⟨1, one_mul _⟩⟩
  let χ : Module.End (Lam K) P →+* K :=
    { toFun := fun φ => lamChar K k (φ eP).1
      map_one' := by simp [eP, lamChar_lamE]
      map_zero' := map_zero _
      map_add' := fun φ ψ => map_add _ _ _
      map_mul' := fun φ ψ => by
        have hψ : ψ eP = (ψ eP).1 • eP := by
          rcases (ψ eP).2 with ⟨y, hy⟩
          exact Subtype.ext (by
            dsimp only [LinearMap.mulRight_apply] at hy
            change (ψ eP).1 = (ψ eP).1 * lamE K k
            rw [← hy, mul_assoc, he.eq])
        change lamChar K k (φ (ψ eP)).1 = lamChar K k (φ eP).1 * lamChar K k (ψ eP).1
        have h1 : (φ (ψ eP)).1 = (ψ eP).1 * (φ eP).1 :=
          congrArg Subtype.val ((congrArg φ hψ).trans (φ.map_smul (ψ eP).1 eP))
        rw [h1, map_mul, mul_comm] }
  have hunit : ∀ φ : Module.End (Lam K) P, IsUnit φ ↔ χ φ ≠ 0 := by
    intro φ
    refine ⟨fun ⟨u, hu⟩ h0 => ?_, fun hnz => ?_⟩
    · have h1 : χ (u.1 * u.inv) = 1 := by rw [u.val_inv, map_one]
      rw [map_mul, hu, h0, zero_mul] at h1; exact zero_ne_one h1
    · let r : Lam K := (φ eP).1
      have hr₁ : lamE K k * r = r :=
        congrArg Subtype.val ((φ.map_smul (lamE K k) eP).symm.trans
          (congrArg φ (Subtype.ext he.eq)))
      have hr₂ : r * lamE K k = r := by
        rcases (φ eP).2 with ⟨y, hy⟩
        change y * lamE K k = r at hy
        rw [← hy, mul_assoc, he.eq]
      let u : Lam K := r + (1 - lamE K k)
      have hu : IsUnit u := (lam_isUnit_iff K u).mpr fun j => by
        simp only [u, map_add, map_sub, map_one, lamChar_lamE]
        by_cases hjk : j = k
        · subst hjk; simpa [χ, r] using hnz
        · have hjr : lamChar K j r = 0 := by
            rw [← hr₁, map_mul, lamChar_lamE, if_neg hjk, zero_mul]
          simp [hjk, hjr]
      rcases hu with ⟨uv, huv⟩
      let s : Lam K := lamE K k * uv.inv * lamE K k
      have h1mr : (1 - lamE K k) * r = 0 := by rw [sub_mul, one_mul, hr₁, sub_self]
      have hr1m : r * (1 - lamE K k) = 0 := by rw [mul_sub, mul_one, hr₂, sub_self]
      have hrs : r * s = lamE K k := by
        have hmul : lamE K k * (u * uv.inv) * lamE K k = lamE K k := by
          rw [← huv, uv.val_inv, mul_one, he.eq]
        have hlu : lamE K k * u = r := by
          simp [u, mul_add, mul_sub, hr₁, he.eq]
        have hrk : r = r * lamE K k := hr₂.symm
        calc r * s = (r * lamE K k) * uv.inv * lamE K k := by simp only [s, mul_assoc]
          _ = r * uv.inv * lamE K k := by rw [hr₂]
          _ = lamE K k * (u * uv.inv) * lamE K k := by rw [← mul_assoc, hlu]
          _ = lamE K k := hmul
      have hsr : s * r = lamE K k := by
        have hmul : lamE K k * (uv.inv * u) * lamE K k = lamE K k := by
          rw [← huv, uv.inv_val, mul_one, he.eq]
        have hru : u * lamE K k = r := by simp [u, add_mul, sub_mul, hr₂, he.eq]
        calc s * r = lamE K k * uv.inv * (lamE K k * r) := by simp only [s, mul_assoc]
          _ = lamE K k * uv.inv * (u * lamE K k) := by rw [hr₁, hru]
          _ = lamE K k * (uv.inv * u) * lamE K k := by simp only [mul_assoc]
          _ = lamE K k := hmul
      let ψ : Module.End (Lam K) P :=
        { toFun := fun x => ⟨x.1 * s, ⟨x.1 * lamE K k * uv.inv, by
            dsimp only [LinearMap.mulRight_apply, s]; simp [mul_assoc]⟩⟩
          map_add' := fun x y => Subtype.ext (add_mul x.1 y.1 s)
          map_smul' := fun a x => Subtype.ext (mul_assoc a x.1 s) }
      have hφx : ∀ x : P, (φ x).1 = x.1 * r := fun x => by
        rcases x.2 with ⟨y, hy⟩
        change y * lamE K k = x.1 at hy
        have hx : x = y • eP := Subtype.ext hy.symm
        have h1 : (φ x).1 = y * r := congrArg Subtype.val (congrArg φ hx |>.trans (φ.map_smul y eP))
        rw [h1, ← hy, mul_assoc, hr₁]
      have hx_e : ∀ x : P, x.1 * lamE K k = x.1 := fun x => by
        rcases x.2 with ⟨y, hy⟩; change y * lamE K k = x.1 at hy; rw [← hy, mul_assoc, he.eq]
      exact ⟨⟨φ, ψ,
        LinearMap.ext fun x => Subtype.ext (by
          change (φ (ψ x)).1 = x.1; rw [hφx]; change x.1 * s * r = x.1
          rw [mul_assoc, hsr, hx_e]),
        LinearMap.ext fun x => Subtype.ext (by
          change (φ x).1 * s = x.1; rw [hφx, mul_assoc, hrs, hx_e])⟩, rfl⟩
  have : Nontrivial (Module.End (Lam K) P) :=
    ⟨⟨0, 1, fun h => zero_ne_one ((map_zero χ).symm.trans ((congrArg χ h).trans (map_one χ)))⟩⟩
  exact IsLocalRing.of_nonunits_add fun a b ha hb => by
    rw [mem_nonunits_iff, hunit, not_not] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]

private noncomputable def lamCoatom (K : Type u) [Field K] (k : Fin 4) :
    Submodule (Lam K) (leftProjIdeal (Lam K) (lamE K k)) where
  carrier := { x | lamChar K k x.1 = 0 }
  zero_mem' := map_zero _
  add_mem' := fun {a b} ha hb => by
    change lamChar K k (a.1 + b.1) = 0; rw [map_add, ha, hb, add_zero]
  smul_mem' := fun a x hx => by change lamChar K k (a * x.1) = 0; rw [map_mul, hx, mul_zero]

private lemma lamCoatom_isCoatom (K : Type u) [Field K] (k : Fin 4) :
    IsCoatom (lamCoatom K k) := by
  have he := (lamE_props K).1 k
  let P := leftProjIdeal (Lam K) (lamE K k)
  let eP : P := ⟨lamE K k, ⟨1, one_mul _⟩⟩
  refine ⟨fun htop => ?_, fun N hlt => ?_⟩
  · have : eP ∈ lamCoatom K k := htop ▸ Submodule.mem_top
    change lamChar K k (lamE K k) = 0 at this
    rw [lamChar_lamE, if_pos rfl] at this; exact one_ne_zero this
  · obtain ⟨x, hxN, hxM⟩ := SetLike.exists_of_lt hlt
    change lamChar K k x.1 ≠ 0 at hxM
    have hx_e : x.1 * lamE K k = x.1 := by
      rcases x.2 with ⟨y, hy⟩; dsimp only [LinearMap.mulRight_apply] at hy
      rw [← hy, mul_assoc, he.eq]
    let u : Lam K := lamE K k * x.1 + (1 - lamE K k)
    have hu : IsUnit u := (lam_isUnit_iff K u).mpr fun j => by
      simp only [u, map_add, map_sub, map_one, map_mul, lamChar_lamE]
      by_cases hjk : j = k
      · subst hjk; simpa using hxM
      · simp [hjk]
    rcases hu with ⟨uv, huv⟩
    have heN : eP ∈ N := by
      have h1 : (uv.inv * lamE K k) • x = eP := Subtype.ext (by
        change uv.inv * lamE K k * x.1 = lamE K k
        have hlu : u * lamE K k = lamE K k * x.1 := by
          simp [u, add_mul, sub_mul, mul_assoc, hx_e, he.eq]
        rw [mul_assoc, ← hlu, ← mul_assoc, ← huv, uv.inv_val, one_mul])
      exact h1 ▸ N.smul_mem _ hxN
    refine eq_top_iff.mpr fun ⟨z, ⟨y, hy⟩⟩ _ => ?_
    dsimp only [LinearMap.mulRight_apply] at hy
    have hz : (⟨z, ⟨y, hy⟩⟩ : P) = y • eP := Subtype.ext hy.symm
    exact hz ▸ N.smul_mem y heN

private lemma validShifts_card_eq (a b : Fin 2) (l₁ l₂ : ℕ) (S : Finset (Fin l₂))
    (h : ∀ s : Fin l₂, s ∈ S ↔ (b.1 + s.1) % 2 = a.1 ∧ l₂ ≤ s.1 + l₁) :
    ((validShifts a b l₁ l₂).card : ℤ) = (S.card : ℤ) :=
  congrArg Nat.cast (congrArg Finset.card (Finset.ext fun s =>
    (Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s))).trans (h s).symm))

private lemma lam_cartan_entry (i j : Fin 4) :
    ((validShifts (yPar j) (yPar i) (yLen j) (yLen i)).card : ℤ) =
      (!![(3 : ℤ), 2, 1, 2; 2, 3, 1, 2; 1, 1, 1, 1; 2, 2, 1, 2] :
        Matrix (Fin 4) (Fin 4) ℤ) i j := by
  fin_cases i <;> fin_cases j
  · exact validShifts_card_eq 0 0 5 5 {0, 2, 4} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 0 5 5 {1, 3} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 0 2 5 {4} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 0 4 5 {1, 3} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 1 5 5 {1, 3} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 1 5 5 {0, 2, 4} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 1 2 5 {3} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 1 4 5 {2, 4} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 0 5 2 {0} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 0 5 2 {1} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 0 2 2 {0} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 0 4 2 {1} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 1 5 4 {1, 3} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 1 5 4 {0, 2} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 0 1 2 4 {3} (fun s => by fin_cases s <;> simp)
  · exact validShifts_card_eq 1 1 4 4 {0, 2} (fun s => by fin_cases s <;> simp)

private lemma lam_cartan_det_eval :
    (Matrix.of (fun i j : Fin 4 =>
      (((validShifts (yPar j) (yPar i) (yLen j) (yLen i)).card : ℕ) : ℤ))).det = 1 := by
  let C : Matrix (Fin 4) (Fin 4) ℤ := !![3, 2, 1, 2; 2, 3, 1, 2; 1, 1, 1, 1; 2, 2, 1, 2]
  have hC : Matrix.of (fun i j : Fin 4 =>
      (((validShifts (yPar j) (yPar i) (yLen j) (yLen i)).card : ℕ) : ℤ)) = C :=
    Matrix.ext lam_cartan_entry
  rw [hC, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [C, Matrix.det_fin_three, Fin.succAbove]

private lemma lam_top_finrank (K : Type u) [Field K] (i : Fin 4) :
    Module.finrank K (leftProjIdeal (Lam K) (lamE K i) →ₗ[Lam K]
      (leftProjIdeal (Lam K) (lamE K i) ⧸ lamCoatom K i)) = 1 := by
      let Pi_ := leftProjIdeal (Lam K) (lamE K i)
      let eI : Pi_ := ⟨lamE K i, ⟨1, one_mul _⟩⟩
      let ev : (Pi_ →ₗ[Lam K] (Pi_ ⧸ lamCoatom K i)) ≃ₗ[K] K :=
        { toFun := fun φ =>
            Quotient.liftOn' (φ eI) (fun x : Pi_ => lamChar K i x.1) fun a b hab => by
              have hsub : a - b ∈ lamCoatom K i :=
                (Submodule.quotientRel_def (lamCoatom K i)).mp hab
              change lamChar K i (a.1 - b.1) = 0 at hsub
              exact sub_eq_zero.mp (by rwa [map_sub] at hsub)
          map_add' := fun φ ψ => by
            rcases Submodule.Quotient.mk_surjective _ (φ eI) with ⟨a, ha⟩
            rcases Submodule.Quotient.mk_surjective _ (ψ eI) with ⟨b, hb⟩
            change Quotient.liftOn' (φ eI + ψ eI) _ _ = _
            rw [← ha, ← hb, ← Submodule.Quotient.mk_add]; exact map_add _ a.1 b.1
          map_smul' := fun c φ => by
            rcases Submodule.Quotient.mk_surjective _ (φ eI) with ⟨a, ha⟩
            change Quotient.liftOn' (c • φ eI) _ _ = c • Quotient.liftOn' (φ eI) _ _
            have hmk : c • (Submodule.Quotient.mk a : Pi_ ⧸ lamCoatom K i) =
                Submodule.Quotient.mk (c • a) := rfl
            rw [← ha, hmk]
            change lamChar K i (algebraMap K (Lam K) c * a.1) = c * lamChar K i a.1
            rw [map_mul]
            suffices lamChar K i (algebraMap K (Lam K) c) = c by rw [this]
            simp [lamChar, Algebra.algebraMap_eq_smul_one, mProj, mInc]
          invFun := fun c =>
            { toFun := fun x => Submodule.Quotient.mk (c • x)
              map_add' := fun x y => by rw [smul_add, Submodule.Quotient.mk_add]
              map_smul' := fun a x => by
                change Submodule.Quotient.mk (c • (a • x)) = a • Submodule.Quotient.mk (c • x)
                rw [smul_comm]; rfl }
          left_inv := fun φ => by
            ext x
            rcases x.2 with ⟨y, hy⟩
            dsimp only [LinearMap.mulRight_apply] at hy
            have hx : x = y • eI := Subtype.ext hy.symm
            rw [hx, φ.map_smul]
            rcases Submodule.Quotient.mk_surjective _ (φ eI) with ⟨a, ha⟩
            dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
            rw [← ha]
            change Submodule.Quotient.mk (lamChar K i a.1 • (y • eI)) =
              Submodule.Quotient.mk (y • a)
            have hmem : a - (lamChar K i a.1) • eI ∈ lamCoatom K i := by
              change lamChar K i (a.1 - algebraMap K (Lam K) (lamChar K i a.1) * lamE K i) = 0
              rw [map_sub, map_mul, lamChar_lamE, if_pos rfl, mul_one]
              suffices lamChar K i (algebraMap K (Lam K) (lamChar K i a.1)) =
                  lamChar K i a.1 by rw [this, sub_self]
              simp [lamChar, Algebra.algebraMap_eq_smul_one, mProj, mInc]
            have hq : (Submodule.Quotient.mk (lamChar K i a.1 • eI) : Pi_ ⧸ lamCoatom K i) =
                Submodule.Quotient.mk a :=
              (Submodule.Quotient.eq _).mpr (by simpa using (lamCoatom K i).neg_mem hmem)
            rw [smul_comm]
            change y • (Submodule.Quotient.mk (lamChar K i a.1 • eI) : Pi_ ⧸ lamCoatom K i) =
              y • Submodule.Quotient.mk a
            rw [hq]
          right_inv := fun c => by
            change lamChar K i (algebraMap K (Lam K) c * lamE K i) = c
            rw [map_mul, lamChar_lamE, if_pos rfl, mul_one]
            simp [lamChar, Algebra.algebraMap_eq_smul_one, mProj, mInc] }
      rw [ev.finrank_eq, Module.finrank_self]
private lemma lam_cartan_goal (K : Type u) [Field K]
    (hidem : ∀ k : Fin 4, IsIdempotentElem (lamE K k)) :
    (Matrix.of (fun i j : Fin 4 =>
      ((Module.finrank K (leftProjIdeal (Lam K) (lamE K i) →ₗ[Lam K]
          leftProjIdeal (Lam K) (lamE K j)) /
        Module.finrank K (leftProjIdeal (Lam K) (lamE K i) →ₗ[Lam K]
          (leftProjIdeal (Lam K) (lamE K i) ⧸ lamCoatom K i)) : ℕ) : ℤ))).det = 1 := by
  have hhom : ∀ i j : Fin 4,
      Module.finrank K (leftProjIdeal (Lam K) (lamE K i) →ₗ[Lam K]
        leftProjIdeal (Lam K) (lamE K j)) =
        (validShifts (yPar j) (yPar i) (yLen j) (yLen i)).card := fun i j => by
      let cornerEquiv : cornerSubmod K (Lam K) (lamE K i) (lamE K j) ≃ₗ[K]
          (YMod K j →ₗ[B22 K] YMod K i) :=
        { toFun := fun r => (mProj K i).comp (r.1.comp (mInc K j))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          invFun := fun ψ =>
            ⟨(mInc K i).comp (ψ.comp (mProj K j)),
              ⟨LinearMap.ext fun m => by ext t; simp [lamE, mInc, mProj],
               LinearMap.ext fun m => by ext t; simp [lamE, mInc, mProj]⟩⟩
          left_inv := fun ⟨r, hr₁, hr₂⟩ => Subtype.ext (by
            calc (mInc K i).comp (((mProj K i).comp (r.comp (mInc K j))).comp (mProj K j))
                = lamE K i * r * lamE K j := rfl
              _ = r := by rw [hr₁, hr₂])
          right_inv := fun ψ => LinearMap.ext fun y => by simp [mInc, mProj] }
      rw [((leftIdealHomEquiv K (Lam K) (hidem i) (hidem j)).trans cornerEquiv).finrank_eq]
      rw [(yModHomEquiv K j i).finrank_eq,
        Module.finrank_pi (R := K), Fintype.card_coe]
  have hent : ∀ i j : Fin 4,
      Module.finrank K (leftProjIdeal (Lam K) (lamE K i) →ₗ[Lam K]
          leftProjIdeal (Lam K) (lamE K j)) /
        Module.finrank K (leftProjIdeal (Lam K) (lamE K i) →ₗ[Lam K]
          (leftProjIdeal (Lam K) (lamE K i) ⧸ lamCoatom K i)) =
        (validShifts (yPar j) (yPar i) (yLen j) (yLen i)).card := fun i j => by
    rw [lam_top_finrank K i, Nat.div_one]; exact hhom i j
  refine (congrArg Matrix.det (Matrix.ext fun i j => ?_)).trans lam_cartan_det_eval
  simp only [Matrix.of_apply, hent i j]

private lemma lam_hasCartanDet_one (K : Type u) [Field K] : HasCartanDet K (Lam K) 1 := by
  rcases lamE_props K with ⟨hidem, horth, hsum⟩
  refine ⟨4, lamE K, lamCoatom K, hidem, lam_leftIdeal_isLocal K, lamCoatom_isCoatom K,
    ?_, ?_, ?_⟩
  · intro i j ⟨φ⟩
    by_contra hij
    let eI : leftProjIdeal (Lam K) (lamE K i) := ⟨lamE K i, ⟨1, one_mul _⟩⟩
    have h1 : eI = (lamE K i) • eI := Subtype.ext (hidem i).eq.symm
    have hφ : (φ eI).1 = lamE K i * (φ eI).1 :=
      congrArg Subtype.val (congrArg φ h1 |>.trans (φ.map_smul _ _))
    have h2 : φ.symm (φ eI) = eI := φ.symm_apply_apply eI
    have h3 : (φ.symm (φ eI)).1 = (φ eI).1 * (φ.symm ⟨lamE K j, ⟨1, one_mul _⟩⟩).1 := by
      rcases (φ eI).2 with ⟨y, hy⟩
      dsimp only [LinearMap.mulRight_apply] at hy
      have hy' : φ eI = (φ eI).1 • ⟨lamE K j, ⟨1, one_mul _⟩⟩ := Subtype.ext (by
        change (φ eI).1 = (φ eI).1 * lamE K j; rw [← hy, mul_assoc, (hidem j).eq])
      exact congrArg Subtype.val (congrArg φ.symm hy' |>.trans (φ.symm.map_smul _ _))
    have h4 : lamChar K i (lamE K i) =
        lamChar K i (φ eI).1 * lamChar K i (φ.symm ⟨lamE K j, ⟨1, one_mul _⟩⟩).1 := by
      rw [← map_mul, ← h3, h2]
    have h5 : lamChar K i (φ eI).1 = 0 := by
      rcases (φ eI).2 with ⟨y, hy⟩
      dsimp only [LinearMap.mulRight_apply] at hy
      rw [← hy, map_mul, lamChar_lamE, if_neg hij, mul_zero]
    rw [lamChar_lamE, if_pos rfl, h5, zero_mul] at h4
    exact one_ne_zero h4
  · intro f hf hloc
    let Pf := leftProjIdeal (Lam K) f
    let ef : Pf := ⟨f, ⟨1, one_mul f⟩⟩
    have hfx : ∀ x : Pf, x.1 * f = x.1 := fun x => by
      rcases x.2 with ⟨y, hy⟩; change y * f = x.1 at hy; rw [← hy, mul_assoc, hf.eq]
    let α : Fin 4 → Module.End (Lam K) Pf := fun i =>
      { toFun := fun x => ⟨x.1 * lamE K i * f, ⟨x.1 * lamE K i, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (by simp [add_mul])
        map_smul' := fun a x => Subtype.ext (by simp [mul_assoc]) }
    have hsumα : (∑ i : Fin 4, α i) = 1 := LinearMap.ext fun x => Subtype.ext (by
      simp only [LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum, α, LinearMap.coe_mk,
        AddHom.coe_mk, Module.End.one_apply, ← Finset.sum_mul, ← Finset.mul_sum, hsum, mul_one,
        hfx])
    have hex : ∃ i : Fin 4, IsUnit (α i) := by
      by_contra hall; simp only [not_exists] at hall
      have hnu : ∀ {x y : Module.End (Lam K) Pf}, ¬ IsUnit x → ¬ IsUnit y → ¬ IsUnit (x + y) :=
        fun {x y} hx hy ⟨u, hu⟩ => by
          let _ := hloc
          have h1 : u.inv * x + u.inv * y = 1 := by rw [← mul_add, ← hu, u.inv_val]
          rcases IsLocalRing.isUnit_or_isUnit_of_add_one h1 with ⟨v, hv⟩ | ⟨v, hv⟩
          · exact hx ⟨⟨x, v.inv * u.inv,
              by
                have hxu : u.inv * (x * (v.inv * u.inv)) = u.inv := by
                  calc u.inv * (x * (v.inv * u.inv))
                      = ((u.inv * x) * v.inv) * u.inv := by simp only [mul_assoc]
                    _ = u.inv := by rw [← hv, v.val_inv, one_mul]
                have := congrArg (u.val * ·) hxu
                simpa only [← mul_assoc, u.val_inv, one_mul] using this,
              by rw [mul_assoc, ← hv, v.inv_val]⟩, rfl⟩
          · exact hy ⟨⟨y, v.inv * u.inv,
              by
                have hyu : u.inv * (y * (v.inv * u.inv)) = u.inv := by
                  calc u.inv * (y * (v.inv * u.inv))
                      = ((u.inv * y) * v.inv) * u.inv := by simp only [mul_assoc]
                    _ = u.inv := by rw [← hv, v.val_inv, one_mul]
                have := congrArg (u.val * ·) hyu
                simpa only [← mul_assoc, u.val_inv, one_mul] using this,
              by rw [mul_assoc, ← hv, v.inv_val]⟩, rfl⟩
      have hnot : ¬ IsUnit (∑ i : Fin 4, α i) := by
        rw [Fin.sum_univ_four, add_assoc, add_assoc]
        exact hnu (hall 0) (hnu (hall 1) (hnu (hall 2) (hall 3)))
      rw [hsumα] at hnot; exact hnot isUnit_one
    rcases hex with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    let Pi_ := leftProjIdeal (Lam K) (lamE K i)
    let p : Pf →ₗ[Lam K] Pi_ :=
      { toFun := fun x => ⟨x.1 * lamE K i, ⟨x.1, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (add_mul _ _ _)
        map_smul' := fun a x => Subtype.ext (mul_assoc _ _ _) }
    let q : Pi_ →ₗ[Lam K] Pf :=
      { toFun := fun y => ⟨y.1 * f, ⟨y.1, rfl⟩⟩
        map_add' := fun x y => Subtype.ext (add_mul _ _ _)
        map_smul' := fun a x => Subtype.ext (mul_assoc _ _ _) }
    have hqp : q.comp p = α i := rfl
    rcases hi with ⟨u, hu⟩
    let s : Pi_ →ₗ[Lam K] Pf := u.inv.comp q
    have hsp : s.comp p = LinearMap.id := by
      change u.inv * (q.comp p : Module.End (Lam K) Pf) = 1; rw [hqp, ← hu, u.inv_val]
    have hps_idem : IsIdempotentElem (p.comp s : Module.End (Lam K) Pi_) := by
      change p.comp (s.comp (p.comp s)) = p.comp s
      rw [← LinearMap.comp_assoc s p s, hsp, LinearMap.id_comp]
    have hloc_i := lam_leftIdeal_isLocal K i
    have hps_unit : IsUnit (p.comp s : Module.End (Lam K) Pi_) := by
      let _ := hloc_i
      rcases IsLocalRing.isUnit_or_isUnit_of_add_one
        (a := (p.comp s : Module.End (Lam K) Pi_))
        (b := 1 - (p.comp s : Module.End (Lam K) Pi_)) (add_sub_cancel _ _) with h | h
      · exact h
      · exfalso
        have h0 : (1 - (p.comp s : Module.End (Lam K) Pi_)) * (p.comp s) = 0 := by
          rw [sub_mul, one_mul, hps_idem.eq, sub_self]
        have hps0 : (p.comp s : Module.End (Lam K) Pi_) = 0 := by
          rcases h with ⟨v, hv⟩
          calc (p.comp s : Module.End (Lam K) Pi_) = v.inv * (v.1 * (p.comp s)) := by
                rw [← mul_assoc, v.inv_val, one_mul]
            _ = 0 := by rw [hv, h0, mul_zero]
        have hid0 : (LinearMap.id : Module.End (Lam K) Pf) = 0 := by
          calc LinearMap.id = s.comp p := hsp.symm
            _ = (s.comp (LinearMap.id)).comp p := rfl
            _ = s.comp ((p.comp s).comp p) := by
                rw [LinearMap.comp_assoc p s p, hsp, LinearMap.comp_id]; rfl
            _ = 0 := by rw [hps0]; ext; simp
        have : ef = 0 := LinearMap.congr_fun hid0 ef
        have hf0 : f = 0 := congrArg Subtype.val this
        have : ¬ Nontrivial (Module.End (Lam K) Pf) := fun hnt => by
          rcases hnt.exists_pair_ne with ⟨φ₁, φ₂, hne⟩
          exact hne (LinearMap.ext fun x => Subtype.ext (by
            rcases x.2 with ⟨y, hy⟩; change y * f = x.1 at hy
            have hx0 : x = 0 := Subtype.ext (show x.1 = 0 by rw [← hy, hf0, mul_zero])
            rw [hx0, map_zero, map_zero]))
        exact this hloc.toNontrivial
    rcases hps_unit with ⟨w, hw⟩
    have hpw : p.comp (s.comp (w.inv : Module.End (Lam K) Pi_)) = LinearMap.id := by
      change (p.comp s : Module.End (Lam K) Pi_) * w.inv = 1; rw [← hw, w.val_inv]
    have hwp : (s.comp (w.inv : Module.End (Lam K) Pi_)).comp p = LinearMap.id := by
      have hwi : (w.inv : Module.End (Lam K) Pi_).comp (p.comp s) = LinearMap.id := by
        change w.inv * (p.comp s : Module.End (Lam K) Pi_) = 1; rw [← hw, w.inv_val]
      calc (s.comp w.inv).comp p
          = s.comp ((w.inv : Module.End (Lam K) Pi_).comp ((p.comp s).comp p)) := by
              rw [LinearMap.comp_assoc p s p, hsp, LinearMap.comp_id]; rfl
        _ = s.comp (((w.inv : Module.End (Lam K) Pi_).comp (p.comp s)).comp p) := rfl
        _ = LinearMap.id := by rw [hwi, LinearMap.id_comp, hsp]
    exact ⟨{ toLinearMap := p, invFun := s.comp w.inv,
             left_inv := LinearMap.congr_fun hwp, right_inv := LinearMap.congr_fun hpw }⟩
  · exact lam_cartan_goal K hidem

/-! ### 5. Proof of `¬ HasFiniteGlobalDim (Lam K)` via `1`-periodic syzygy of `F(N(1, 3))` -/

private lemma schanuel_iso {R : Type u} [Ring R] {P₁ P₂ N : Type u}
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂]
    [AddCommGroup N] [Module R N] [Module.Projective R P₁] [Module.Projective R P₂]
    (f₁ : P₁ →ₗ[R] N) (f₂ : P₂ →ₗ[R] N)
    (hf₁ : Function.Surjective f₁) (hf₂ : Function.Surjective f₂) :
    Nonempty ((LinearMap.ker f₁ × P₂) ≃ₗ[R] (LinearMap.ker f₂ × P₁)) := by
  rcases Module.projective_lifting_property f₂ f₁ hf₂ with ⟨g₁, hg₁⟩
  rcases Module.projective_lifting_property f₁ f₂ hf₁ with ⟨g₂, hg₂⟩
  let φ : LinearMap.ker f₁ × P₂ →ₗ[R] LinearMap.ker f₂ × P₁ :=
    { toFun := fun ⟨k, p₂⟩ =>
        ⟨⟨p₂ - g₁ (k.1 + g₂ p₂), LinearMap.mem_ker.mpr (by
          have h1 : f₂ (g₁ (k.1 + g₂ p₂)) = f₁ (k.1 + g₂ p₂) := LinearMap.congr_fun hg₁ _
          have h2 : f₁ (g₂ p₂) = f₂ p₂ := LinearMap.congr_fun hg₂ p₂
          rw [map_sub, h1, map_add, LinearMap.mem_ker.mp k.2, zero_add, h2, sub_self])⟩,
          k.1 + g₂ p₂⟩
      map_add' := fun x y => by ext <;> simp <;> abel
      map_smul' := fun r x => by ext <;> simp [smul_sub] }
  let ψ : LinearMap.ker f₂ × P₁ →ₗ[R] LinearMap.ker f₁ × P₂ :=
    { toFun := fun ⟨k, p₁⟩ =>
        ⟨⟨p₁ - g₂ (k.1 + g₁ p₁), LinearMap.mem_ker.mpr (by
          have h1 : f₁ (g₂ (k.1 + g₁ p₁)) = f₂ (k.1 + g₁ p₁) := LinearMap.congr_fun hg₂ _
          have h2 : f₂ (g₁ p₁) = f₁ p₁ := LinearMap.congr_fun hg₁ p₁
          rw [map_sub, h1, map_add, LinearMap.mem_ker.mp k.2, zero_add, h2, sub_self])⟩,
          k.1 + g₁ p₁⟩
      map_add' := fun x y => by ext <;> simp <;> abel
      map_smul' := fun r x => by ext <;> simp [smul_sub] }
  exact ⟨{ toLinearMap := φ, invFun := ψ,
           left_inv := fun ⟨k, p₂⟩ => Prod.ext
             (Subtype.ext (by dsimp [φ, ψ]; rw [sub_add_cancel, add_sub_cancel_right]))
             (by dsimp [φ, ψ]; rw [sub_add_cancel]),
           right_inv := fun ⟨k, p₁⟩ => Prod.ext
             (Subtype.ext (by dsimp [φ, ψ]; rw [sub_add_cancel, add_sub_cancel_right]))
             (by dsimp [φ, ψ]; rw [sub_add_cancel]) }⟩

private lemma hasProjDimLE_of_equiv {R : Type u} [Ring R] :
    ∀ (n : ℕ) {N₁ N₂ : Type u} [AddCommGroup N₁] [Module R N₁]
      [AddCommGroup N₂] [Module R N₂], (N₁ ≃ₗ[R] N₂) → HasProjDimLE R n N₁ → HasProjDimLE R n N₂
  | 0, N₁, N₂, _, _, _, _, e, h => by
      have : Module.Projective R N₁ := h
      exact Module.Projective.of_split e.symm.toLinearMap e.toLinearMap
        (LinearMap.ext e.apply_symm_apply)
  | n + 1, _, _, _, _, _, _, e, ⟨P, a, m, hp, f, hf, hk⟩ => by
      let _ := a; let _ := m
      let f' : P →ₗ[R] _ := e.toLinearMap.comp f
      have hker : LinearMap.ker f ≃ₗ[R] LinearMap.ker f' :=
        LinearEquiv.ofEq _ _ (by ext x; simp [f'])
      exact ⟨P, a, m, hp, f', e.surjective.comp hf, hasProjDimLE_of_equiv n hker hk⟩

private lemma proj_prod {R : Type u} [Ring R] {P Q : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q]
    (hP : Module.Projective R P) (hQ : Module.Projective R Q) :
    Module.Projective R (P × Q) := by
  have : Module.Projective R P := hP
  have : Module.Projective R Q := hQ
  refine Module.Projective.of_lifting_property'' fun {f} hf => ?_
  rcases Module.projective_lifting_property f (LinearMap.inl R P Q) hf with ⟨l₁, hl₁⟩
  rcases Module.projective_lifting_property f (LinearMap.inr R P Q) hf with ⟨l₂, hl₂⟩
  refine ⟨l₁.comp (LinearMap.fst R P Q) + l₂.comp (LinearMap.snd R P Q),
    LinearMap.ext fun ⟨p, q⟩ => ?_⟩
  have h₁ : f (l₁ p) = (p, 0) := LinearMap.congr_fun hl₁ p
  have h₂ : f (l₂ q) = (0, q) := LinearMap.congr_fun hl₂ q
  change f (l₁ p + l₂ q) = (p, q)
  rw [map_add, h₁, h₂, Prod.mk_add_mk, add_zero, zero_add]

private lemma hasProjDimLE_add_proj {R : Type u} [Ring R] :
    ∀ (n : ℕ) {N Q : Type u} [AddCommGroup N] [Module R N]
      [AddCommGroup Q] [Module R Q], Module.Projective R Q →
      HasProjDimLE R n N → HasProjDimLE R n (N × Q)
  | 0, N, Q, _, _, _, _, hq, hn => by
      exact proj_prod hn hq
  | n + 1, N, Q, _, _, _, _, hq, ⟨P, a, m, hp, f, hf, hk⟩ => by
      let _ := a; let _ := m; let _ := hp; let _ := hq
      let g : P × Q →ₗ[R] N × Q := f.prodMap LinearMap.id
      have hg : Function.Surjective g := hf.prodMap Function.surjective_id
      have hker : LinearMap.ker f ≃ₗ[R] LinearMap.ker g :=
        { toFun := fun x => ⟨(x.1, 0), Prod.ext x.2 rfl⟩
          invFun := fun y => ⟨y.1.1, (Prod.ext_iff.mp y.2).1⟩
          map_add' := fun _ _ => Subtype.ext (Prod.ext rfl (add_zero 0).symm)
          map_smul' := fun r _ => Subtype.ext (Prod.ext rfl (smul_zero r).symm)
          left_inv := fun ⟨_, _⟩ => Subtype.ext rfl
          right_inv := fun ⟨⟨p, q⟩, hy⟩ =>
            Subtype.ext (Prod.ext rfl (show (0 : Q) = q from (Prod.ext_iff.mp hy).2.symm)) }
      exact ⟨P × Q, inferInstance, inferInstance, proj_prod hp hq, g, hg,
        hasProjDimLE_of_equiv n hker hk⟩

private lemma hasProjDimLE_fst {R : Type u} [Ring R] :
    ∀ (n : ℕ) {N₁ N₂ : Type u} [AddCommGroup N₁] [Module R N₁]
      [AddCommGroup N₂] [Module R N₂],
      HasProjDimLE R n (N₁ × N₂) → HasProjDimLE R n N₁
  | 0, N₁, N₂, _, _, _, _, h => by
      have : Module.Projective R (N₁ × N₂) := h
      exact Module.Projective.of_split (LinearMap.inl R N₁ N₂) (LinearMap.fst R N₁ N₂)
        (LinearMap.ext fun _ => rfl)
  | n + 1, N₁, N₂, _, _, _, _, h => by
      rcases h with ⟨P, a, m, hp, f, hf, hk⟩
      let _ := a; let _ := m; let _ := hp
      let P₁ : Type u := N₁ →₀ R
      let P₂ : Type u := N₂ →₀ R
      let f₁ : P₁ →ₗ[R] N₁ := Finsupp.linearCombination R id
      let f₂ : P₂ →ₗ[R] N₂ := Finsupp.linearCombination R id
      have hf₁ : Function.Surjective f₁ := fun x =>
        ⟨Finsupp.single x 1,
          by change (Finsupp.single x (1 : R)).sum (fun a r => r • a) = x
             rw [Finsupp.sum_single_index (zero_smul R x), one_smul]⟩
      have hf₂ : Function.Surjective f₂ := fun x =>
        ⟨Finsupp.single x 1,
          by change (Finsupp.single x (1 : R)).sum (fun a r => r • a) = x
             rw [Finsupp.sum_single_index (zero_smul R x), one_smul]⟩
      let g : P₁ × P₂ →ₗ[R] N₁ × N₂ := f₁.prodMap f₂
      rcases schanuel_iso f g hf (hf₁.prodMap hf₂) with ⟨eqv⟩
      have hk' : HasProjDimLE R n (LinearMap.ker g × P) :=
        hasProjDimLE_of_equiv n eqv (hasProjDimLE_add_proj n inferInstance hk)
      have hkg : HasProjDimLE R n (LinearMap.ker g) := hasProjDimLE_fst n hk'
      let ke : LinearMap.ker g ≃ₗ[R] LinearMap.ker f₁ × LinearMap.ker f₂ :=
        { toFun := fun x => ⟨⟨x.1.1, (Prod.ext_iff.mp x.2).1⟩, ⟨x.1.2, (Prod.ext_iff.mp x.2).2⟩⟩
          invFun := fun y => ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      exact ⟨P₁, inferInstance, inferInstance, inferInstance, f₁, hf₁,
        hasProjDimLE_fst n (hasProjDimLE_of_equiv n ke hkg)⟩

private lemma hasProjDimLE_ker {R : Type u} [Ring R] (n : ℕ) {P N : Type u}
    [AddCommGroup P] [Module R P] [AddCommGroup N] [Module R N] [Module.Projective R P]
    (f : P →ₗ[R] N) (hf : Function.Surjective f) (hN : HasProjDimLE R (n + 1) N) :
    HasProjDimLE R n (LinearMap.ker f) := by
  rcases hN with ⟨Q, a, m, hq, g, hg, hk⟩
  let _ := a; let _ := m; let _ := hq
  rcases schanuel_iso g f hg hf with ⟨eqv⟩
  exact hasProjDimLE_fst n (hasProjDimLE_of_equiv n eqv (hasProjDimLE_add_proj n inferInstance hk))

private noncomputable abbrev yonMod (K : Type u) [Field K] (Z : Type u) [AddCommGroup Z]
    [Module (B22 K) Z] : Module (Lam K) (Z →ₗ[B22 K] MMod K) where
  smul := fun f α => f.comp α
  one_smul := fun _ => rfl
  mul_smul := fun _ _ _ => rfl
  smul_zero := fun f => LinearMap.comp_zero f
  smul_add := fun _ _ _ => LinearMap.comp_add _ _ _
  add_smul := fun _ _ _ => LinearMap.add_comp _ _ _
  zero_smul := fun _ => LinearMap.zero_comp _

private lemma yonMod_proj (K : Type u) [Field K] (k : Fin 4) :
    @Module.Projective (Lam K) _ (YMod K k →ₗ[B22 K] MMod K) _ (yonMod K (YMod K k)) := by
  let _ := yonMod K (YMod K k)
  exact Module.Projective.of_split
    { toFun := fun α => α.comp (mProj K k)
      map_add' := fun _ _ => LinearMap.add_comp _ _ _
      map_smul' := fun _ _ => rfl }
    { toFun := fun f => f.comp (mInc K k)
      map_add' := fun _ _ => LinearMap.add_comp _ _ _
      map_smul' := fun _ _ => rfl }
    (LinearMap.ext fun α => LinearMap.ext fun y => by simp [mProj, mInc])

private def seqPiFun (K : Type u) [Field K] (p : YMod K 2 × YMod K 1) :
    UMod K 1 3 × UMod K 0 1 :=
  (fun r =>
     if r.1 = 0 then p.2 ⟨0, by simp [yLen]⟩
     else if r.1 = 1 then p.2 ⟨1, by simp [yLen]⟩ - p.1 ⟨0, by simp [yLen]⟩
     else p.2 ⟨2, by simp [yLen]⟩ - p.1 ⟨1, by simp [yLen]⟩,
   fun _ => p.1 ⟨0, by simp [yLen]⟩)

private noncomputable def seqPiK (K : Type u) [Field K] :
    YMod K 2 × YMod K 1 →ₗ[K] UMod K 1 3 × UMod K 0 1 where
  toFun := seqPiFun K
  map_add' := fun _ _ => Prod.ext
    (funext fun r => by dsimp [seqPiFun]; split_ifs <;> abel)
    (funext fun _ => rfl)
  map_smul' := fun _ _ => Prod.ext
    (funext fun r => by dsimp [seqPiFun]; split_ifs <;> simp [mul_sub])
    (funext fun _ => rfl)

private lemma seqPiK_gen (K : Type u) [Field K] (g : star22.Edge ⊕ star22.tree.Dart)
    (p : YMod K 2 × YMod K 1) :
    seqPiK K (umodAct K (yPar 2) (yLen 2) (yLen_le 2) (b22Mk K (FreeAlgebra.ι K g)) p.1,
              umodAct K (yPar 1) (yLen 1) (yLen_le 1) (b22Mk K (FreeAlgebra.ι K g)) p.2) =
      (umodAct K 1 3 (by omega) (b22Mk K (FreeAlgebra.ι K g)) (seqPiK K p).1,
       umodAct K 0 1 (by omega) (b22Mk K (FreeAlgebra.ι K g)) (seqPiK K p).2) := by
  have ⟨hne01_02, hne01_10, hne01_20, hne02_10, hne02_20, hne10_20⟩ := d_pairwise_ne
  have he01 := edge0_ne_edge1
  rw [umodAct_gen, umodAct_gen, umodAct_gen, umodAct_gen]
  rcases g with e | d
  · rcases star22_edge_cases e with rfl | rfl <;>
      (refine Prod.ext (funext fun r => ?_) (funext fun t => ?_)
       · fin_cases r <;> simp [seqPiK, seqPiFun, genEnd, yPar, he01.symm]
       · fin_cases t; simp [seqPiK, seqPiFun, genEnd, yPar, he01.symm])
  · rcases star22_dart_cases d with rfl | rfl | rfl | rfl <;>
      (refine Prod.ext (funext fun r => ?_) (funext fun t => ?_)
       · fin_cases r <;>
           simp [seqPiK, seqPiFun, genEnd, yPar, hne01_02.symm, hne01_10.symm, hne02_10.symm,
             hne01_20.symm, hne02_20.symm, hne10_20.symm]
       · fin_cases t
         simp [seqPiK, seqPiFun, genEnd, yPar, hne01_02.symm, hne01_10.symm, hne02_10.symm,
           hne01_20.symm, hne02_20.symm, hne10_20.symm])

private lemma lam_not_hasFiniteGlobalDim (K : Type u) [Field K] :
    ¬ HasFiniteGlobalDim (Lam K) := by
  classical
  intro ⟨gdim, hgdim⟩
  let U := UMod K 1 3
  let _ : Module (B22 K) U := umodInst K 1 3 (by omega)
  have : IsScalarTower K (B22 K) U := umodTower K 1 3 (by omega)
  let W := UMod K 0 1
  let _ : Module (B22 K) W := umodInst K 0 1 (by omega)
  have : IsScalarTower K (B22 K) W := umodTower K 0 1 (by omega)
  let ι₁ : U →ₗ[B22 K] YMod K 2 :=
    shiftHom K (i := 1) (j := yPar 2) (l₁ := 3) (l₂ := yLen 2) (by omega) (yLen_le 2) 1
      (by simp [yLen]) rfl (by simp [yLen])
  let ι₂ : U →ₗ[B22 K] YMod K 1 :=
    shiftHom K (i := 1) (j := yPar 1) (l₁ := 3) (l₂ := yLen 1) (by omega) (yLen_le 1) 2
      (by simp [yLen]) rfl (by simp [yLen])
  let ι : U →ₗ[B22 K] YMod K 2 × YMod K 1 := LinearMap.prod ι₁ ι₂
  let π : YMod K 2 × YMod K 1 →ₗ[B22 K] U × W :=
    { toFun := seqPiK K
      map_add' := (seqPiK K).map_add'
      map_smul' := umod_linear_of_gen K (seqPiK K) (seqPiK_gen K) }
  have hπ_surj : Function.Surjective π := fun ⟨u, w⟩ =>
    ⟨(fun r => if r.1 = 0 then w 0 else 0,
      fun r => if r.1 = 0 then u 0 else if r.1 = 1 then u 1 + w 0 else if r.1 = 2 then u 2 else 0),
     Prod.ext (funext fun r => by fin_cases r <;> simp [π, seqPiK, seqPiFun])
       (funext fun t => by fin_cases t; simp [π, seqPiK, seqPiFun])⟩
  have hι₁ : ∀ (x : U) (r : Fin (yLen 2)),
      ι₁ x r = if h : 1 ≤ r.1 then x ⟨r.1 - 1, by have := r.2; dsimp [yLen] at this; omega⟩
        else 0 := fun _ _ => rfl
  have hι₂ : ∀ (x : U) (r : Fin (yLen 1)),
      ι₂ x r = if h : 2 ≤ r.1 then x ⟨r.1 - 2, by have := r.2; dsimp [yLen] at this; omega⟩
        else 0 := fun _ _ => rfl
  have hπ_ι : π.comp ι = 0 := LinearMap.ext fun x =>
    Prod.ext (funext fun r => by
        change (seqPiFun K (ι₁ x, ι₂ x)).1 r = 0
        fin_cases r <;> simp [seqPiFun, hι₁, hι₂])
      (funext fun t => by
        change (seqPiFun K (ι₁ x, ι₂ x)).2 t = 0
        fin_cases t; simp [seqPiFun, hι₁])
  have hker_π : ∀ p : YMod K 2 × YMod K 1, π p = 0 → ∃ x : U, ι x = p := fun ⟨y, z⟩ hp => by
    have hu := congrArg Prod.fst hp
    have hw := congrArg Prod.snd hp
    have hy0 : y ⟨0, by simp [yLen]⟩ = 0 := congrFun hw 0
    have hz0 : z ⟨0, by simp [yLen]⟩ = 0 := congrFun hu 0
    have hz1 : z ⟨1, by simp [yLen]⟩ = 0 := by
      have h1 : z ⟨1, by simp [yLen]⟩ - y ⟨0, by simp [yLen]⟩ = 0 := congrFun hu 1
      rw [hy0, sub_zero] at h1; exact h1
    have hz2 : z ⟨2, by simp [yLen]⟩ = y ⟨1, by simp [yLen]⟩ := sub_eq_zero.mp (congrFun hu 2)
    refine ⟨fun r => if r.1 = 0 then z ⟨2, by simp [yLen]⟩
        else if r.1 = 1 then z ⟨3, by simp [yLen]⟩ else z ⟨4, by simp [yLen]⟩,
      Prod.ext (funext fun ⟨r, hr⟩ => ?_) (funext fun ⟨r, hr⟩ => ?_)⟩
    · change ι₁ _ ⟨r, hr⟩ = y ⟨r, hr⟩; rw [hι₁]
      have : r = 0 ∨ r = 1 := by dsimp [yLen] at hr; omega
      rcases this with rfl | rfl <;> simp [hy0, hz2]
    · change ι₂ _ ⟨r, hr⟩ = z ⟨r, hr⟩; rw [hι₂]
      have : r = 0 ∨ r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 := by dsimp [yLen] at hr; omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [hz0, hz1]
  let _ := yonMod K U
  let _ := yonMod K W
  let _ := yonMod K (YMod K 2 × YMod K 1)
  let _ := yonMod K (U × W)
  let _ := yonMod K (YMod K 2)
  let _ := yonMod K (YMod K 1)
  let pMap : (YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K) →ₗ[Lam K] (U →ₗ[B22 K] MMod K) :=
    { toFun := fun β => β.comp ι, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have hpSurj : Function.Surjective pMap := fun α => by
    have hcomp : ∀ k : Fin 4, ∃ (β₂ : YMod K 2 →ₗ[B22 K] YMod K k)
        (β₁ : YMod K 1 →ₗ[B22 K] YMod K k),
        (mProj K k).comp α = β₂.comp ι₁ + β₁.comp ι₂ := by
      intro k
      let αk : U →ₗ[B22 K] YMod K k := (mProj K k).comp α
      rcases umod_hom_decomp K (by omega) (by omega) (yLen_le k) αk with ⟨_, hd⟩
      have hfactor : ∀ s : validShifts 1 (yPar k) 3 (yLen k),
          ∃ (g₂ : YMod K 2 →ₗ[B22 K] YMod K k) (g₁ : YMod K 1 →ₗ[B22 K] YMod K k),
            shiftHom K (by omega) (yLen_le k) s.1.1 s.1.2 (Finset.mem_filter.mp s.2).2.1
              (Finset.mem_filter.mp s.2).2.2 = g₂.comp ι₁ + g₁.comp ι₂ := by
        rintro ⟨s, hs⟩
        rcases (Finset.mem_filter.mp hs).2 with ⟨hpar, hlen⟩
        by_cases hs2 : 2 ≤ s.1
        · refine ⟨0, shiftHom K (yLen_le 1) (yLen_le k) (s.1 - 2) (by omega)
            (by change ((yPar k).1 + (s.1 - 2)) % 2 = 1; omega)
            (by change yLen k ≤ s.1 - 2 + 5; have := yLen_le k; omega), ?_⟩
          apply LinearMap.ext; intro x; funext r
          simp only [LinearMap.zero_comp, zero_add, LinearMap.comp_apply, shiftHom_apply, hι₂]
          by_cases h1 : s.1 ≤ r.1
          · rw [dif_pos h1, dif_pos (by omega), dif_pos (by omega)]
            exact congrArg x (Fin.ext (by dsimp; omega))
          · rw [dif_neg h1]
            by_cases h2 : s.1 - 2 ≤ r.1
            · rw [dif_pos h2, dif_neg (by omega)]
            · rw [dif_neg h2]
        · have hk : k = 2 := by
            have hlt := s.2
            fin_cases k
            · exfalso; change (0 + s.1) % 2 = 1 at hpar; change 5 ≤ s.1 + 3 at hlen; omega
            · exfalso; change (1 + s.1) % 2 = 1 at hpar; change 5 ≤ s.1 + 3 at hlen; omega
            · rfl
            · exfalso; change (1 + s.1) % 2 = 1 at hpar; change 4 ≤ s.1 + 3 at hlen; omega
          subst hk
          have hs1 : s.1 = 1 := by
            have hlt2 : s.1 < 2 := by change s.1 < yLen 2; exact s.2
            have hp0 : (0 + s.1) % 2 = 1 := hpar
            omega
          exact ⟨LinearMap.id, 0, by
            apply LinearMap.ext; intro x; funext r
            simp only [LinearMap.id_comp, LinearMap.zero_comp, add_zero, shiftHom_apply, hι₁,
              hs1]⟩
      choose g₂ g₁ hg using hfactor
      let c : validShifts 1 (yPar k) 3 (yLen k) → K :=
        fun s => αk (Pi.single ⟨0, by omega⟩ 1) s.1
      have hαk : αk = ∑ s : validShifts 1 (yPar k) 3 (yLen k),
          c s • shiftHom K (by omega) (yLen_le k) s.1.1 s.1.2
            (Finset.mem_filter.mp s.2).2.1 (Finset.mem_filter.mp s.2).2.2 := by
        apply LinearMap.ext; intro x; funext r
        rw [hd x r, ← Finset.sum_attach]
        simp only [LinearMap.sum_apply, Finset.sum_apply, LinearMap.smul_apply, Pi.smul_apply,
          smul_eq_mul, c]
        refine Finset.sum_congr rfl fun ⟨s, hs⟩ _ => ?_
        have hlen : yLen k ≤ s.1 + 3 := (Finset.mem_filter.mp hs).2.2
        rw [shiftHom_apply]
        by_cases h1 : s.1 ≤ r.1
        · have hsub : r.1 - s.1 < 3 := by have := r.2; omega
          rw [dif_pos ⟨h1, hsub⟩, dif_pos h1]
        · rw [dif_neg (fun h => h1 h.1), dif_neg h1]
      refine ⟨∑ s, c s • g₂ s, ∑ s, c s • g₁ s, ?_⟩
      calc αk = ∑ s, c s • ((g₂ s).comp ι₁ + (g₁ s).comp ι₂) := by
            rw [hαk]; exact Finset.sum_congr rfl fun s _ => by rw [hg s]
        _ = (∑ s, c s • g₂ s).comp ι₁ + (∑ s, c s • g₁ s).comp ι₂ := by
            apply LinearMap.ext; intro x
            simp [LinearMap.sum_apply, Finset.sum_add_distrib]
    choose β₂ β₁ hβ using hcomp
    refine ⟨∑ k : Fin 4, (mInc K k).comp
      ((β₂ k).comp (LinearMap.fst _ _ _) + (β₁ k).comp (LinearMap.snd _ _ _)), ?_⟩
    ext x k
    have hk := LinearMap.congr_fun (hβ k) x
    simpa [pMap, ι, mInc, mProj] using hk.symm
  have hmid_proj : Module.Projective (Lam K) (YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K) := by
    let eqv : ((YMod K 2 →ₗ[B22 K] MMod K) × (YMod K 1 →ₗ[B22 K] MMod K)) ≃ₗ[Lam K]
        (YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K) :=
      { toFun := fun ⟨f₂, f₁⟩ => f₂.comp (LinearMap.fst _ _ _) + f₁.comp (LinearMap.snd _ _ _)
        invFun := fun f => (f.comp (LinearMap.inl _ _ _), f.comp (LinearMap.inr _ _ _))
        map_add' := fun _ _ => LinearMap.ext fun x => by simp; abel
        map_smul' := fun f x => LinearMap.ext fun p =>
          (f.map_add (x.1 p.1) (x.2 p.2)).symm
        left_inv := fun ⟨_, _⟩ => Prod.ext (LinearMap.ext fun _ => by simp)
          (LinearMap.ext fun _ => by simp)
        right_inv := fun f => LinearMap.ext fun ⟨y, z⟩ => by
          have : (y, z) = (y, 0) + (0, z) := by simp
          conv_rhs => rw [this, map_add]
          simp }
    have := proj_prod (yonMod_proj K 2) (yonMod_proj K 1)
    exact Module.Projective.of_split eqv.symm.toLinearMap eqv.toLinearMap
      (LinearMap.ext eqv.apply_symm_apply)
  let kerRaw : ((U →ₗ[B22 K] MMod K) × (W →ₗ[B22 K] MMod K)) →
      (YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K) := fun γ =>
    (γ.1.comp (LinearMap.fst (B22 K) U W) + γ.2.comp (LinearMap.snd (B22 K) U W)).comp π
  have hkerRaw : ∀ γ, kerRaw γ ∈ LinearMap.ker pMap := fun γ => LinearMap.ext fun x => by
    let h : U × W →ₗ[B22 K] MMod K :=
      γ.1.comp (LinearMap.fst (B22 K) U W) + γ.2.comp (LinearMap.snd (B22 K) U W)
    change h (π (ι x)) = 0
    rw [show π (ι x) = (π.comp ι) x from rfl, hπ_ι, LinearMap.zero_apply, map_zero]
  let kerEquiv : ((U →ₗ[B22 K] MMod K) × (W →ₗ[B22 K] MMod K)) ≃ₗ[Lam K] LinearMap.ker pMap :=
    { toFun := fun γ => ⟨kerRaw γ, hkerRaw γ⟩
      invFun := fun ⟨β, hβ⟩ =>
        let lift : U × W →ₗ[B22 K] MMod K :=
          { toFun := fun q => β (Classical.choose (hπ_surj q))
            map_add' := fun q₁ q₂ => by
              have h0 : π (Classical.choose (hπ_surj (q₁ + q₂)) -
                  (Classical.choose (hπ_surj q₁) + Classical.choose (hπ_surj q₂))) = 0 := by
                simp [Classical.choose_spec (hπ_surj _)]
              rcases hker_π _ h0 with ⟨x, hx⟩
              have hbx : β (ι x) = 0 := LinearMap.congr_fun hβ x
              rw [hx, map_sub, map_add] at hbx
              exact sub_eq_zero.mp hbx
            map_smul' := fun a q => by
              have h0 : π (Classical.choose (hπ_surj (a • q)) -
                  a • Classical.choose (hπ_surj q)) = 0 := by
                simp [Classical.choose_spec (hπ_surj _)]
              rcases hker_π _ h0 with ⟨x, hx⟩
              have hbx : β (ι x) = 0 := LinearMap.congr_fun hβ x
              rw [hx, map_sub, map_smul] at hbx
              exact sub_eq_zero.mp hbx }
        (lift.comp (LinearMap.inl _ _ _), lift.comp (LinearMap.inr _ _ _))
      map_add' := fun _ _ => Subtype.ext (LinearMap.ext fun _ => by simp [kerRaw]; abel)
      map_smul' := fun f x => Subtype.ext (LinearMap.ext fun p =>
        (f.map_add (x.1 (π p).1) (x.2 (π p).2)).symm)
      left_inv := fun ⟨γ₁, γ₂⟩ => by
        refine Prod.ext (LinearMap.ext fun u => ?_) (LinearMap.ext fun w => ?_)
        · change γ₁ (π (Classical.choose (hπ_surj (u, 0)))).1 +
              γ₂ (π (Classical.choose (hπ_surj (u, 0)))).2 = γ₁ u
          rw [Classical.choose_spec (hπ_surj (u, 0))]; simp
        · change γ₁ (π (Classical.choose (hπ_surj (0, w)))).1 +
              γ₂ (π (Classical.choose (hπ_surj (0, w)))).2 = γ₂ w
          rw [Classical.choose_spec (hπ_surj (0, w))]; simp
      right_inv := fun ⟨β, hβ⟩ => Subtype.ext (LinearMap.ext fun p => by
        dsimp [kerRaw]
        have h1 : π (Classical.choose (hπ_surj ((π p).1, 0)) +
            Classical.choose (hπ_surj (0, (π p).2)) - p) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (hπ_surj _),
            Classical.choose_spec (hπ_surj _)]
          simp
        rcases hker_π _ h1 with ⟨x, hx⟩
        have hbx : β (ι x) = 0 := LinearMap.congr_fun hβ x
        rw [hx, map_sub, map_add] at hbx
        exact sub_eq_zero.mp hbx) }
  -- Every element of `ker pMap` lies in `J • P`.
  have hker_rad : ∀ z : LinearMap.ker pMap,
      ∃ fs : Fin 4 → Lam K, ∃ ws : Fin 4 → (YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K),
        (∀ i k, lamChar K k (fs i) = 0) ∧ z.1 = ∑ i, fs i • ws i := by
    intro z
    rcases kerEquiv.surjective z with ⟨⟨γ₁, γ₂⟩, rfl⟩
    let π₁ : YMod K 2 × YMod K 1 →ₗ[B22 K] U := (LinearMap.fst _ _ _).comp π
    let π₂ : YMod K 2 × YMod K 1 →ₗ[B22 K] W := (LinearMap.snd _ _ _).comp π
    let w₂ : YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K :=
      (mInc K 2).comp (LinearMap.fst _ _ _)
    let w₁ : YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K :=
      (mInc K 1).comp (LinearMap.snd _ _ _)
    let f₀ : Lam K := (γ₁.comp (π₁.comp (LinearMap.inl _ _ _))).comp (mProj K 2)
    let f₁ : Lam K := (γ₁.comp (π₁.comp (LinearMap.inr _ _ _))).comp (mProj K 1)
    let f₂ : Lam K := (γ₂.comp (π₂.comp (LinearMap.inl _ _ _))).comp (mProj K 2)
    let f₃ : Lam K := (γ₂.comp (π₂.comp (LinearMap.inr _ _ _))).comp (mProj K 1)
    refine ⟨![f₀, f₁, f₂, f₃], ![w₂, w₁, w₂, w₁], ?_, ?_⟩
    · intro idx k
      have hno_ret : ∀ (a : Fin 4) {b : Fin 2} {lb : ℕ} (hlb0 : 0 < lb) (hlb : lb ≤ 5),
          lb ≠ yLen a →
          ∀ (α : @LinearMap (B22 K) (B22 K) _ _ (RingHom.id _) (YMod K a) (UMod K b lb)
              _ _ _ (umodInst K b lb hlb))
            (β : @LinearMap (B22 K) (B22 K) _ _ (RingHom.id _) (UMod K b lb) (YMod K a)
              _ _ (umodInst K b lb hlb) _),
            β (α (Pi.single ⟨0, yLen_pos a⟩ 1)) ⟨0, yLen_pos a⟩ = 0 := by
        intro a b lb hlb0 hlb hne α β
        rcases umod_hom_decomp K (yLen_pos a) (yLen_le a) hlb α with ⟨hvα, _⟩
        rcases umod_hom_decomp K hlb0 hlb (yLen_le a) β with ⟨_, hdβ⟩
        rw [hdβ]
        refine Finset.sum_eq_zero fun s hs => ?_
        by_cases hs0 : s.1 = 0
        · have hsub : (⟨0, yLen_pos a⟩ : Fin (yLen a)).1 - s.1 < lb := by
            change 0 - s.1 < lb; omega
          rw [dif_pos ⟨Nat.le_of_eq hs0, hsub⟩]
          have hlen_β := (Finset.mem_filter.mp hs).2.2
          rw [hs0, zero_add] at hlen_β
          have hlt : yLen a < lb := lt_of_le_of_ne hlen_β hne.symm
          have hnot : (⟨0, hlb0⟩ : Fin lb) ∉ validShifts (yPar a) b (yLen a) lb := by
            simp [validShifts]; omega
          have h0 : (⟨(⟨0, yLen_pos a⟩ : Fin (yLen a)).1 - s.1, hsub⟩ : Fin lb) =
              ⟨0, hlb0⟩ := Fin.ext (by change 0 - s.1 = 0; omega)
          rw [h0, hvα ⟨0, hlb0⟩ hnot, mul_zero]
        · rw [dif_neg (fun h => hs0 (Nat.le_zero.mp h.1)), mul_zero]
      fin_cases idx
      · by_cases hk : k = 2
        · subst hk
          exact hno_ret 2 (b := 1) (lb := 3) (by omega) (by omega) (by simp [yLen])
            (π₁.comp (LinearMap.inl _ _ _)) ((mProj K 2).comp γ₁)
        · have hz : mProj K 2 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)) = 0 := by
            simp [mProj, mInc, Ne.symm hk]
          let g : YMod K 2 →ₗ[B22 K] MMod K :=
            γ₁.comp (π₁.comp (LinearMap.inl (B22 K) (YMod K 2) (YMod K 1)))
          change (mProj K k) (g (mProj K 2 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)))) _ = 0
          rw [hz, map_zero, map_zero]; rfl
      · by_cases hk : k = 1
        · subst hk
          exact hno_ret 1 (b := 1) (lb := 3) (by omega) (by omega) (by simp [yLen])
            (π₁.comp (LinearMap.inr _ _ _)) ((mProj K 1).comp γ₁)
        · have hz : mProj K 1 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)) = 0 := by
            simp [mProj, mInc, Ne.symm hk]
          let g : YMod K 1 →ₗ[B22 K] MMod K :=
            γ₁.comp (π₁.comp (LinearMap.inr (B22 K) (YMod K 2) (YMod K 1)))
          change (mProj K k) (g (mProj K 1 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)))) _ = 0
          rw [hz, map_zero, map_zero]; rfl
      · by_cases hk : k = 2
        · subst hk
          exact hno_ret 2 (b := 0) (lb := 1) (by omega) (by omega) (by simp [yLen])
            (π₂.comp (LinearMap.inl _ _ _)) ((mProj K 2).comp γ₂)
        · have hz : mProj K 2 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)) = 0 := by
            simp [mProj, mInc, Ne.symm hk]
          let g : YMod K 2 →ₗ[B22 K] MMod K :=
            γ₂.comp (π₂.comp (LinearMap.inl (B22 K) (YMod K 2) (YMod K 1)))
          change (mProj K k) (g (mProj K 2 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)))) _ = 0
          rw [hz, map_zero, map_zero]; rfl
      · by_cases hk : k = 1
        · subst hk
          exact hno_ret 1 (b := 0) (lb := 1) (by omega) (by omega) (by simp [yLen])
            (π₂.comp (LinearMap.inr _ _ _)) ((mProj K 1).comp γ₂)
        · have hz : mProj K 1 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)) = 0 := by
            simp [mProj, mInc, Ne.symm hk]
          let g : YMod K 1 →ₗ[B22 K] MMod K :=
            γ₂.comp (π₂.comp (LinearMap.inr (B22 K) (YMod K 2) (YMod K 1)))
          change (mProj K k) (g (mProj K 1 (mInc K k (Pi.single ⟨0, yLen_pos k⟩ 1)))) _ = 0
          rw [hz, map_zero, map_zero]; rfl
    · apply LinearMap.ext; intro ⟨y, z⟩
      have : (y, z) = (y, 0) + (0, z) := by simp
      simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      change (γ₁ (π₁ (y, z)) + γ₂ (π₂ (y, z))) =
        γ₁ (π₁ (y, 0)) + γ₁ (π₁ (0, z)) + γ₂ (π₂ (y, 0)) + γ₂ (π₂ (0, z))
      conv_lhs => rw [this]
      simp only [map_add]; abel
  -- Minimal projective dimension contradiction on `F(U) = (U →ₗ[B22 K] MMod K)`.
  have hex : ∃ n, HasProjDimLE (Lam K) n (U →ₗ[B22 K] MMod K) := ⟨gdim, hgdim _⟩
  let n₀ := Nat.find hex
  have hn₀ : HasProjDimLE (Lam K) n₀ (U →ₗ[B22 K] MMod K) := Nat.find_spec hex
  cases h : n₀ with
  | zero =>
    rw [h] at hn₀
    have : Module.Projective (Lam K) (U →ₗ[B22 K] MMod K) := hn₀
    rcases Module.projective_lifting_property pMap LinearMap.id hpSurj with ⟨σ, hσ⟩
    let ret : (YMod K 2 × YMod K 1 →ₗ[B22 K] MMod K) →ₗ[Lam K] LinearMap.ker pMap :=
      { toFun := fun β => ⟨β - σ (pMap β), by
          change pMap (β - σ (pMap β)) = 0
          have h1 : pMap (σ (pMap β)) = pMap β := LinearMap.congr_fun hσ (pMap β)
          rw [map_sub, h1, sub_self]⟩
        map_add' := fun a b => Subtype.ext (by simp; abel)
        map_smul' := fun r a => Subtype.ext (by simp [smul_sub]) }
    have hret : ∀ z : LinearMap.ker pMap, ret z.1 = z := fun z =>
      Subtype.ext (by change z.1 - σ (pMap z.1) = z.1; rw [z.2, map_zero, sub_zero])
    have hiter : ∀ (d : ℕ) (z : LinearMap.ker pMap),
        ∃ (q : ℕ) (fn : Fin q → Fin d → Lam K) (zn : Fin q → LinearMap.ker pMap),
          (∀ a t k, lamChar K k (fn a t) = 0) ∧
          z = ∑ a : Fin q, (List.ofFn (fn a)).prod • zn a := by
      intro d; induction d with
      | zero =>
        intro z; exact ⟨1, fun _ => Fin.elim0, fun _ => z, fun _ t => Fin.elim0 t, by simp⟩
      | succ d ih =>
        intro z
        rcases hker_rad z with ⟨fs, ws, hfs, hz⟩
        have hz' : z = ∑ i : Fin 4, fs i • ret (ws i) := by
          rw [← hret z, hz, map_sum]; exact Finset.sum_congr rfl fun i _ => ret.map_smul _ _
        choose q fn zn hfn hzn using fun i : Fin 4 => ih (ret (ws i))
        let eqv : (Σ i : Fin 4, Fin (q i)) ≃ Fin (∑ i, q i) :=
          Fintype.equivFinOfCardEq (by simp)
        refine ⟨∑ i, q i,
          fun a => Fin.cons (fs (eqv.symm a).1) (fn (eqv.symm a).1 (eqv.symm a).2),
          fun a => zn (eqv.symm a).1 (eqv.symm a).2,
          fun a t k => Fin.cases (hfs _ k) (fun s => hfn _ _ s k) t, ?_⟩
        symm
        rw [← Equiv.sum_comp eqv, Fintype.sum_sigma]
        simp only [Equiv.symm_apply_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
          List.prod_cons, mul_smul]
        rw [hz']
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hzn i, Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hsb : eqv.symm (eqv ⟨i, b⟩) = ⟨i, b⟩ := eqv.symm_apply_apply ⟨i, b⟩
        rw [hsb]
    have hker_zero : ∀ z : LinearMap.ker pMap, z = 0 := fun z => by
      rcases hiter 9 z with ⟨q, fn, zn, hfn, rfl⟩
      exact Finset.sum_eq_zero fun a _ => by rw [lamRad_pow_nine K _ (hfn a), zero_smul]
    let α₀ : U →ₗ[B22 K] MMod K :=
      (mInc K 1).comp ι₂
    have hα₀ : α₀ ≠ 0 := fun h0 => by
      have := congrFun (congrFun (LinearMap.congr_fun h0 (Pi.single 0 1)) 1)
        ⟨2, by simp [yLen]⟩
      simp [α₀, hι₂, mInc] at this
    have hz0 := hker_zero (kerEquiv (α₀, 0))
    have hpair : (α₀, (0 : W →ₗ[B22 K] MMod K)) = 0 :=
      kerEquiv.injective (hz0.trans (map_zero kerEquiv).symm)
    exact hα₀ (congrArg Prod.fst hpair)
  | succ m =>
    rw [h] at hn₀
    have hk_pd : HasProjDimLE (Lam K) m (LinearMap.ker pMap) :=
      hasProjDimLE_ker (R := Lam K) m pMap hpSurj hn₀ (P := _)
    have hu_pd : HasProjDimLE (Lam K) m (U →ₗ[B22 K] MMod K) :=
      hasProjDimLE_fst m (hasProjDimLE_of_equiv m kerEquiv.symm hk_pd)
    exact Nat.find_min hex (by omega : m < n₀) hu_pd

private theorem not_great_star22 (K : Type u) [Field K] :
    ¬ IsGreatAlgebra K (BrauerTreeAlgebra K star22) := fun hgr => by
  have hpncr : IsPNCR K (B22 K) (MMod K) := ⟨mMod_faithful K, lam_hasCartanDet_one K⟩
  exact lam_not_hasFiniteGlobalDim K ((hgr (MMod K)).mpr hpncr).2

private def f2Add (a b : ULift.{u} Bool) : ULift.{u} Bool := ⟨Bool.xor a.down b.down⟩
private def f2Mul (a b : ULift.{u} Bool) : ULift.{u} Bool := ⟨a.down && b.down⟩
private def f2Nsmul : ℕ → ULift.{u} Bool → ULift.{u} Bool
  | 0, _ => ⟨false⟩
  | n + 1, a => f2Add (f2Nsmul n a) a
private def f2Npow : ℕ → ULift.{u} Bool → ULift.{u} Bool
  | 0, _ => ⟨true⟩
  | n + 1, a => f2Mul (f2Npow n a) a
private def f2NatCast : ℕ → ULift.{u} Bool
  | 0 => ⟨false⟩
  | n + 1 => f2Add (f2NatCast n) ⟨true⟩
private def f2IntCast : ℤ → ULift.{u} Bool
  | Int.ofNat n => f2NatCast n
  | Int.negSucc n => f2NatCast (n + 1)

private abbrev uliftF2Field : Field (ULift.{u} Bool) where
  zero := ⟨false⟩
  one := ⟨true⟩
  add := f2Add
  neg := id
  sub := f2Add
  mul := f2Mul
  inv := id
  div := f2Mul
  nsmul := f2Nsmul
  nsmul_zero := fun _ => rfl
  nsmul_succ := fun _ _ => rfl
  zsmul := fun n a => match n with | Int.ofNat k => f2Nsmul k a | Int.negSucc k => f2Nsmul (k + 1) a
  zsmul_zero' := fun _ => rfl
  zsmul_succ' := fun _ _ => rfl
  zsmul_neg' := fun _ _ => rfl
  npow := f2Npow
  npow_zero := fun _ => rfl
  npow_succ := fun _ _ => rfl
  zpow := fun n a => match n with | Int.ofNat k => f2Npow k a | Int.negSucc k => f2Npow (k + 1) a
  zpow_zero' := fun _ => rfl
  zpow_succ' := fun _ _ => rfl
  zpow_neg' := fun _ _ => rfl
  natCast := f2NatCast
  natCast_zero := rfl
  natCast_succ := fun _ => rfl
  intCast := f2IntCast
  intCast_ofNat := fun _ => rfl
  intCast_negSucc := fun _ => rfl
  nnqsmul := fun q a => f2Mul (f2Mul (f2NatCast q.num) (f2NatCast q.den)) a
  nnqsmul_def := fun _ _ => rfl
  nnratCast := fun q => f2Mul (f2NatCast q.num) (f2NatCast q.den)
  nnratCast_def := fun _ => rfl
  qsmul := fun q a => f2Mul (f2Mul (f2IntCast q.num) (f2NatCast q.den)) a
  qsmul_def := fun _ _ => rfl
  ratCast := fun q => f2Mul (f2IntCast q.num) (f2NatCast q.den)
  ratCast_def := fun _ => rfl
  add_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg ULift.up (by cases a <;> cases b <;> cases c <;> rfl)
  zero_add := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  add_zero := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  neg_add_cancel := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  sub_eq_add_neg := fun _ _ => rfl
  add_comm := fun ⟨a⟩ ⟨b⟩ => congrArg ULift.up (by cases a <;> cases b <;> rfl)
  left_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg ULift.up (by cases a <;> cases b <;> cases c <;> rfl)
  right_distrib := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg ULift.up (by cases a <;> cases b <;> cases c <;> rfl)
  zero_mul := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  mul_zero := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  mul_assoc := fun ⟨a⟩ ⟨b⟩ ⟨c⟩ => congrArg ULift.up (by cases a <;> cases b <;> cases c <;> rfl)
  one_mul := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  mul_one := fun ⟨a⟩ => congrArg ULift.up (by cases a <;> rfl)
  mul_comm := fun ⟨a⟩ ⟨b⟩ => congrArg ULift.up (by cases a <;> cases b <;> rfl)
  div_eq_mul_inv := fun _ _ => rfl
  exists_pair_ne := ⟨⟨false⟩, ⟨true⟩, fun h => Bool.false_ne_true (congrArg ULift.down h)⟩
  mul_inv_cancel := fun ⟨a⟩ ha => by
    cases a
    · exact absurd rfl ha
    · change f2Mul ⟨true⟩ ⟨true⟩ = ⟨true⟩; rfl
  inv_zero := rfl

end MO345357Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345357.main) := fun hall =>
  @not_great_star22 (ULift Bool) uliftF2Field (@hall (ULift Bool) uliftF2Field star22)
