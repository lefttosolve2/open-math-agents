import OMAReductions.R_Erdos761_erdos_761_parts_ii_R1
import Mathlib

-- Proof of Erdos761.erdos_761.parts.ii.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `Erdos761.erdos_761.parts.ii.R1.H1`

1. Shows that `1 ≤ G.cochromaticNumber` forces `0 < n` (since the empty graph is `0`-cocolorable),
   and for `0 < n` the top subgraph `⊤ : G.Subgraph` admits an orientation (via `<` on `Fin n`)
   and is not `0`-dicolorable, giving `1 ≤ dichromaticNumber (⊤ : G.Subgraph).coe`.
2. Proves monotonicity of `Dicolorable G r` in `r`, yielding the exact equivalence
   `(k : ℕ∞) ≤ dichromaticNumber G ↔ ¬ Dicolorable G (k - 1)` for all $k \ge 2$.
-/

namespace OMA.P_Erdos761_erdos_761_parts_ii_R1_H1

open SimpleGraph Erdos761

private lemma dicolorable_mono {n r₁ r₂ : ℕ} {G : SimpleGraph (Fin n)} (hle : r₁ ≤ r₂)
    (h : Dicolorable G r₁) : Dicolorable G r₂ := by
  intro D hD
  obtain ⟨c, hc⟩ := h D hD
  refine ⟨fun v => Fin.castLE hle (c v), fun i v htr => ?_⟩
  by_cases hi : i.val < r₁
  · let j : Fin r₁ := ⟨i.val, hi⟩
    have htr' : Relation.TransGen
        (fun a b : Fin n => a ∈ {v | c v = j} ∧ b ∈ {v | c v = j} ∧ D.Adj a b) v v := by
      have lift : ∀ x y,
          Relation.TransGen (fun a b : Fin n => a ∈ {v | Fin.castLE hle (c v) = i} ∧
            b ∈ {v | Fin.castLE hle (c v) = i} ∧ D.Adj a b) x y →
          Relation.TransGen (fun a b : Fin n => a ∈ {v | c v = j} ∧ b ∈ {v | c v = j} ∧ D.Adj a b) x y := by
        intro x y hxy
        induction hxy with
        | single hs =>
          refine Relation.TransGen.single ⟨?_, ?_, hs.2.2⟩
          · exact Fin.ext (by simpa [j] using congrArg Fin.val (show Fin.castLE hle (c _) = i from hs.1))
          · exact Fin.ext (by simpa [j] using congrArg Fin.val (show Fin.castLE hle (c _) = i from hs.2.1))
        | tail _ hs ih =>
          refine Relation.TransGen.tail ih ⟨?_, ?_, hs.2.2⟩
          · exact Fin.ext (by simpa [j] using congrArg Fin.val (show Fin.castLE hle (c _) = i from hs.1))
          · exact Fin.ext (by simpa [j] using congrArg Fin.val (show Fin.castLE hle (c _) = i from hs.2.1))
      exact lift v v htr
    exact hc j v htr'
  · cases htr with
    | single hs =>
      have hv : (c v).val = i.val := congrArg Fin.val (show Fin.castLE hle (c v) = i from hs.1)
      exact hi (hv ▸ (c v).isLt)
    | tail _ hs =>
      have hv : (c v).val = i.val := congrArg Fin.val (show Fin.castLE hle (c v) = i from hs.2.1)
      exact hi (hv ▸ (c v).isLt)

theorem proof : OMA.R_Erdos761_erdos_761_parts_ii_R1.H1 := by
  refine ⟨?_, ?_⟩
  · intro n G hco
    have hn_pos : 0 < n := by
      by_contra h0
      have hn0 : n = 0 := by omega
      subst hn0
      have hcoc : G.Cocolorable 0 := ⟨fun v => v.elim0, fun i => i.elim0⟩
      have hle : G.cochromaticNumber ≤ (0 : ℕ∞) := by
        unfold SimpleGraph.cochromaticNumber
        exact iInf₂_le 0 hcoc
      have : (1 : ℕ∞) ≤ (0 : ℕ∞) := le_trans hco hle
      exact absurd (ENat.coe_le_coe.mp this) (by norm_num)
    refine ⟨⊤, ?_⟩
    unfold dichromaticNumber
    refine le_iInf₂ fun r hr => ?_
    rcases Nat.eq_zero_or_pos r with rfl | hrpos
    · exfalso
      let D : Digraph (⊤ : G.Subgraph).verts :=
        ⟨fun u v => (⊤ : G.Subgraph).coe.Adj u v ∧ u.1 < v.1⟩
      have hD : D.IsOrientation (⊤ : G.Subgraph).coe := by
        refine ⟨fun _ _ h => h.1, fun u v huv => ?_⟩
        constructor
        · rintro ⟨_, hlt⟩ ⟨_, hgt⟩
          exact lt_asymm hlt hgt
        · intro hnot
          refine ⟨huv, ?_⟩
          have hne : u.1 ≠ v.1 := fun h => ((⊤ : G.Subgraph).coe.ne_of_adj huv) (Subtype.ext h)
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact hlt
          · exact absurd ⟨SimpleGraph.adj_symm _ huv, hgt⟩ hnot
      obtain ⟨c, _⟩ := hr D hD
      exact Fin.elim0 (c ⟨⟨0, hn_pos⟩, trivial⟩)
    · exact ENat.coe_le_coe.mpr hrpos
  · intro n G k hk
    constructor
    · intro hge hdic
      have hle : dichromaticNumber G ≤ ((k - 1 : ℕ) : ℕ∞) := dichromaticNumber_le hdic
      have hle' : (k : ℕ∞) ≤ ((k - 1 : ℕ) : ℕ∞) := le_trans hge hle
      have : k ≤ k - 1 := ENat.coe_le_coe.mp hle'
      omega
    · intro hnot
      unfold dichromaticNumber
      refine le_iInf₂ fun r hr => ?_
      have hkr : k ≤ r := by
        by_contra hlt
        push_neg at hlt
        exact hnot (dicolorable_mono (by omega : r ≤ k - 1) hr)
      exact ENat.coe_le_coe.mpr hkr

end OMA.P_Erdos761_erdos_761_parts_ii_R1_H1

theorem OMA.solution : OMA.R_Erdos761_erdos_761_parts_ii_R1.H1 :=
  OMA.P_Erdos761_erdos_761_parts_ii_R1_H1.proof
