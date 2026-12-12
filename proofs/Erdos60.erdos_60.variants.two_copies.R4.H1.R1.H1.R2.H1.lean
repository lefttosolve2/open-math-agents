import OMAReductions.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R2

/-!
Build the two stars in succession. After the first attachment the only
new possible common neighbor for a pair in the second packing is the
first center. The one-point intersection bound rules this out.
-/

open Finset SimpleGraph
open OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R2

namespace TwoStarPacking

/- A single attachment with the full adjacency description retained
    for the next attachment. -/
set_option maxHeartbeats 900000 in
theorem attach {n : ℕ} (D : SimpleGraph (Fin n)) (b : Fin n) (P : Finset (Fin n))
    (iso : ∀ i, ¬ D.Adj b i)
    (uniq : ∀ u v x y, u ≠ v → D.Adj u x → D.Adj v x → D.Adj u y → D.Adj v y → x = y)
    (out : b ∉ P)
    (ind : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → ∀ z, D.Adj x z → ¬ D.Adj y z) :
    ∃ F : SimpleGraph (Fin n),
      (∀ u v x y, u ≠ v → F.Adj u x → F.Adj v x → F.Adj u y → F.Adj v y → x = y) ∧
      D.edgeSet.ncard + P.card = F.edgeSet.ncard ∧
      (∀ x, F.Adj b x ↔ x ∈ P) ∧
      ∀ x y, x ≠ b → y ≠ b → (F.Adj x y ↔ D.Adj x y) := by
  classical
  let F : SimpleGraph (Fin n) := {
    Adj := fun i j => D.Adj i j ∨ (i = b ∧ j ∈ P) ∨ (j = b ∧ i ∈ P)
    symm := ⟨by
      intro i j h
      rcases h with h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)⟩
    loopless := ⟨by
      intro i h
      rcases h with h | ⟨rfl, h⟩ | ⟨rfl, h⟩
      · exact D.irrefl h
      · exact out h
      · exact out h⟩ }
  have star (x) : F.Adj b x ↔ x ∈ P := by
    change D.Adj b x ∨ (b = b ∧ x ∈ P) ∨ (x = b ∧ b ∈ P) ↔ x ∈ P
    simp [iso x, out]
  have away (x y) (hx : x ≠ b) (hy : y ≠ b) : F.Adj x y ↔ D.Adj x y := by
    change D.Adj x y ∨ (x = b ∧ y ∈ P) ∨ (y = b ∧ x ∈ P) ↔ D.Adj x y
    simp [hx, hy]
  have through (x y z) (xz : F.Adj x z) (yz : F.Adj y z)
      (bx : F.Adj b x) (by' : F.Adj b y) (xy : x ≠ y) (zb : z ≠ b) : False :=
    ind x ((star x).mp bx) y ((star y).mp by') xy z
      ((away x z bx.ne.symm zb).mp xz) ((away y z by'.ne.symm zb).mp yz)
  refine ⟨F, ?_, ?_, star, away⟩
  · intro u v x y uv ux vx uy vy
    by_contra xy
    by_cases ub : u = b
    · subst u
      exact through x y v vx.symm vy.symm ux uy xy uv.symm
    by_cases vb : v = b
    · subst v
      exact through x y u ux.symm uy.symm vx vy xy ub
    by_cases xb : x = b
    · subst x
      exact through u v y uy vy ux.symm vx.symm uv (Ne.symm xy)
    by_cases yb : y = b
    · subst y
      exact through u v x ux vx uy.symm vy.symm uv xb
    exact xy (uniq u v x y uv ((away u x ub xb).mp ux) ((away v x vb xb).mp vx)
      ((away u y ub yb).mp uy) ((away v y vb yb).mp vy))
  · have cut : F.deleteIncidenceSet b = D := by
      ext x y
      rw [deleteIncidenceSet_adj]
      constructor
      · exact fun h => (away x y h.2.1 h.2.2).mp h.1
      · intro h
        have xb : x ≠ b := fun e => iso y (e ▸ h)
        have yb : y ≠ b := fun e => iso x (e ▸ h.symm)
        exact ⟨(away x y xb yb).mpr h, xb, yb⟩
    have neigh : F.neighborFinset b = P := by
      ext x
      exact (F.mem_neighborFinset b x).trans (star x)
    have bal := edge_balance F b
    rw [cut, ← F.card_neighborFinset_eq_degree, neigh] at bal
    exact bal

theorem no_square {n : ℕ} (F : SimpleGraph (Fin n))
    (uniq : ∀ u v x y, u ≠ v → F.Adj u x → F.Adj v x → F.Adj u y → F.Adj v y → x = y) :
    (cycleGraph 4).Free F := by
  rintro ⟨k⟩
  have e : k 1 = k 3 := uniq (k 0) (k 2) (k 1) (k 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (k.injective h))
    (k.toHom.map_adj (show (cycleGraph 4).Adj 0 1 by decide))
    (k.toHom.map_adj (show (cycleGraph 4).Adj 2 1 by decide))
    (k.toHom.map_adj (show (cycleGraph 4).Adj 0 3 by decide))
    (k.toHom.map_adj (show (cycleGraph 4).Adj 2 3 by decide))
  exact (by decide : (1 : Fin 4) ≠ 3) (k.injective e)

end TwoStarPacking

theorem OMA.solution : OMA.R_Erdos60_erdos_60_variants_two_copies_R4_H1_R1_H1_R2.H1 := by
  intro n D b d bd ib id' uniq pack P Q p q cap
  obtain ⟨A, ua, sizeA, star, away⟩ :=
    TwoStarPacking.attach D b P ib uniq p.1 p.2.2
  have iso (z) : ¬ A.Adj d z := by
    intro h
    by_cases hz : z = b
    · subst z
      exact p.2.1 ((star d).mp h.symm)
    exact id' z ((away d z bd.symm hz).mp h)
  have ind : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → ∀ z, A.Adj x z → ¬ A.Adj y z := by
    intro x hx y hy xy z xz yz
    by_cases hz : z = b
    · subst z
      exact xy (card_le_one.mp cap x (mem_inter.mpr ⟨(star x).mp xz.symm, hx⟩)
        y (mem_inter.mpr ⟨(star y).mp yz.symm, hy⟩))
    exact q.2.2 x hx y hy xy z
      ((away x z (ne_of_mem_of_not_mem hx q.1) hz).mp xz)
      ((away y z (ne_of_mem_of_not_mem hy q.1) hz).mp yz)
  obtain ⟨F, uf, sizeF, _, _⟩ := TwoStarPacking.attach A d Q iso ua q.2.1 ind
  exact ⟨F, TwoStarPacking.no_square F uf, by rw [sizeA, sizeF]⟩
