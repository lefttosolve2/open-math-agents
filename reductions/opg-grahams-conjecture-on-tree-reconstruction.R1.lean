import OMAStatements.S_opg_grahams_conjecture_on_tree_reconstruction
import Mathlib

/-!
Reduction of Graham's tree reconstruction conjecture (`opg-grahams-conjecture-on-tree-reconstruction`)
by proving `Nat.card V = Nat.card W` from the `k = 0` term of `lineSeq` and unconditionally
discharging all finite trees of order `|V| ≤ 3` (each order `1, 2, 3` has a unique tree up to
isomorphism), then splitting `|V| = 4` (`H1`) from `5 ≤ |V|` (`H2`).
-/

namespace OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1

open OMA.S_opg_grahams_conjecture_on_tree_reconstruction SimpleGraph
open scoped Classical

private lemma tree_card_three_center {V : Type} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) (hcard : Fintype.card V = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ x : V, x = a ∨ x = b ∨ x = c) ∧
      T.Adj a b ∧ T.Adj b c ∧ ¬ T.Adj a c := by
  let eqv : Fin 3 ≃ V := (Fintype.equivFinOfCardEq hcard).symm
  let x : V := eqv 0
  let y : V := eqv 1
  let z : V := eqv 2
  have hxy : x ≠ y := fun h => absurd (eqv.injective h) (by decide)
  have hxz : x ≠ z := fun h => absurd (eqv.injective h) (by decide)
  have hyz : y ≠ z := fun h => absurd (eqv.injective h) (by decide)
  have hall : ∀ v : V, v = x ∨ v = y ∨ v = z := by
    intro v
    have hv : eqv (eqv.symm v) = v := eqv.apply_symm_apply v
    match i : eqv.symm v with
    | ⟨0, _⟩ => left; rw [← hv, i]; rfl
    | ⟨1, _⟩ => right; left; rw [← hv, i]; rfl
    | ⟨2, _⟩ => right; right; rw [← hv, i]; rfl
  have hno_tri : ¬ (T.Adj x y ∧ T.Adj y z ∧ T.Adj z x) := by
    rintro ⟨h1, h2, h3⟩
    let cyc : T.Walk x x := Walk.cons h1 (Walk.cons h2 (Walk.cons h3 Walk.nil))
    have hcyc : cyc.IsCycle := by
      rw [Walk.isCycle_def]
      refine ⟨⟨?_⟩, by simp [cyc], ?_⟩
      · simp [cyc, hxy, hxz, hyz, hxy.symm, hxz.symm]
      · change ([y, z, x] : List V).Nodup
        simp [hyz, hxy.symm, hxz.symm]
    exact hT.2 cyc hcyc
  have hadj_some : ∀ u : V, ∃ w : V, T.Adj u w := by
    intro u
    have hex : ∃ v : V, v ≠ u := by
      rcases hall u with rfl | rfl | rfl
      · exact ⟨y, hxy.symm⟩
      · exact ⟨x, hxy⟩
      · exact ⟨x, hxz⟩
    obtain ⟨v, hvu⟩ := hex
    obtain ⟨p⟩ := hT.1.preconnected u v
    cases p with
    | nil => exact absurd rfl hvu
    | @cons _ w _ huw _ => exact ⟨w, huw⟩
  by_cases h1 : T.Adj x y
  · by_cases h2 : T.Adj y z
    · have h3 : ¬ T.Adj x z := fun h => hno_tri ⟨h1, h2, h.symm⟩
      exact ⟨x, y, z, hxy, hxz, hyz, hall, h1, h2, h3⟩
    · have h3 : T.Adj x z := by
        obtain ⟨w, hzw⟩ := hadj_some z
        rcases hall w with rfl | rfl | rfl
        · exact hzw.symm
        · exact absurd hzw.symm h2
        · exact absurd hzw (T.loopless.irrefl z)
      exact ⟨y, x, z, hxy.symm, hyz, hxz,
        fun v => by rcases hall v with rfl | rfl | rfl <;> tauto, h1.symm, h3, h2⟩
  · have h3 : T.Adj x z := by
      obtain ⟨w, hxw⟩ := hadj_some x
      rcases hall w with rfl | rfl | rfl
      · exact absurd hxw (T.loopless.irrefl x)
      · exact absurd hxw h1
      · exact hxw
    have h2 : T.Adj y z := by
      obtain ⟨w, hyw⟩ := hadj_some y
      rcases hall w with rfl | rfl | rfl
      · exact absurd hyw.symm h1
      · exact absurd hyw (T.loopless.irrefl y)
      · exact hyw
    exact ⟨x, z, y, hxz, hxy, hyz.symm,
      fun v => by rcases hall v with rfl | rfl | rfl <;> tauto, h3, h2.symm, h1⟩

private lemma iso_of_tree_card_le_three {V W : Type} [Finite V] [Finite W]
    (T : SimpleGraph V) (T' : SimpleGraph W) (hT : T.IsTree) (hT' : T'.IsTree)
    (heq : Nat.card V = Nat.card W) (hle : Nat.card V ≤ 3) :
    Nonempty (T ≃g T') := by
  have : Fintype V := Fintype.ofFinite V
  have : Fintype W := Fintype.ofFinite W
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at heq
  rw [Nat.card_eq_fintype_card] at hle
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos_iff.mpr hT.1.nonempty
  rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 ∨ Fintype.card V = 3 by omega) with h1 | h2 | h3
  · have : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have : Subsingleton W := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    let e : V ≃ W := Fintype.equivOfCardEq heq
    refine ⟨⟨e, ?_⟩⟩
    intro u v
    have huv : u = v := Subsingleton.elim u v
    subst huv
    simp
  · let e : V ≃ W := Fintype.equivOfCardEq heq
    have hK2 : ∀ {U : Type} [Fintype U] (G : SimpleGraph U), G.Connected → Fintype.card U = 2 →
        ∀ u v : U, G.Adj u v ↔ u ≠ v := by
      intro U _ G hG h2' u v
      constructor
      · exact G.ne_of_adj
      · intro huv
        obtain ⟨p⟩ := hG.preconnected u v
        cases p with
        | nil => exact absurd rfl huv
        | @cons _ c _ huc _ =>
          have hcv : c = v := by
            by_contra hne
            have h3 : ({u, v, c} : Finset U).card = 3 := by
              rw [Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hne)]
              simp [huv, G.ne_of_adj huc]
            have hle' := Finset.card_le_univ ({u, v, c} : Finset U)
            omega
          exact hcv ▸ huc
    refine ⟨⟨e, ?_⟩⟩
    intro u v
    rw [hK2 T hT.1 h2, hK2 T' hT'.1 (by omega)]
    exact e.injective.ne_iff
  · obtain ⟨a, b, c, hab, hac, hbc, hall, hTab, hTbc, hTnac⟩ := tree_card_three_center T hT h3
    obtain ⟨a', b', c', hab', hac', hbc', hall', hT'ab, hT'bc, hT'nac⟩ :=
      tree_card_three_center T' hT' (by omega)
    let f : V → W := fun x => if x = a then a' else if x = b then b' else c'
    let g : W → V := fun y => if y = a' then a else if y = b' then b else c
    have hfg : Function.LeftInverse g f := by
      intro x
      rcases hall x with rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, hab.symm, hab'.symm]
      · simp [f, g, hac.symm, hbc.symm, hac'.symm, hbc'.symm]
    have hgf : Function.RightInverse g f := by
      intro y
      rcases hall' y with rfl | rfl | rfl
      · simp [f, g]
      · simp [f, g, hab.symm, hab'.symm]
      · simp [f, g, hac.symm, hbc.symm, hac'.symm, hbc'.symm]
    let e : V ≃ W := ⟨f, g, hfg, hgf⟩
    refine ⟨⟨e, ?_⟩⟩
    intro u v
    change T'.Adj (f u) (f v) ↔ T.Adj u v
    have hTnca : ¬ T.Adj c a := fun h => hTnac h.symm
    have hT'nca : ¬ T'.Adj c' a' := fun h => hT'nac h.symm
    rcases hall u with rfl | rfl | rfl <;> rcases hall v with rfl | rfl | rfl <;>
      simp [f, hab.symm, hac.symm, hbc.symm, hTab, hTab.symm, hTbc, hTbc.symm, hTnac, hTnca,
        hT'ab, hT'ab.symm, hT'bc, hT'bc.symm, hT'nac, hT'nca]

/-- Order-`4` case of Graham's tree reconstruction conjecture. -/
def H1 : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (T : SimpleGraph V) (T' : SimpleGraph W),
    Nat.card V = 4 → Nat.card W = 4 →
    T.IsTree → T'.IsTree → (∀ k : ℕ, lineSeq ⟨V, T⟩ k = lineSeq ⟨W, T'⟩ k) →
      Nonempty (T ≃g T')

/-- Higher-order (`5 ≤ |V| = |W|`) case of Graham's tree reconstruction conjecture. -/
def H2 : Prop :=
  ∀ (V W : Type) [Finite V] [Finite W] (T : SimpleGraph V) (T' : SimpleGraph W),
    5 ≤ Nat.card V → Nat.card V = Nat.card W →
    T.IsTree → T'.IsTree → (∀ k : ℕ, lineSeq ⟨V, T⟩ k = lineSeq ⟨W, T'⟩ k) →
      Nonempty (T ≃g T')

theorem main : H1 → H2 → type_of% @OMA.S_opg_grahams_conjecture_on_tree_reconstruction.main := by
  intro h1 h2 V W _ _ T T' hT hT' hseq
  have hcard : Nat.card V = Nat.card W := by simpa [lineSeq] using hseq 0
  by_cases hle3 : Nat.card V ≤ 3
  · exact iso_of_tree_card_le_three T T' hT hT' hcard hle3
  · by_cases h4 : Nat.card V = 4
    · exact h1 V W T T' h4 (hcard.symm.trans h4) hT hT' hseq
    · exact h2 V W T T' (by omega) hcard hT hT' hseq

end OMA.R_opg_grahams_conjecture_on_tree_reconstruction_R1
