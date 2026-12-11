import OMAReductions.R_opg_hoand_reed_conjecture_R1_H2_R1

/-!
Delete an endpoint of a digon and lower the required outdegree by one. A packing in the
remaining graph lifts back, with the deleted digon appended last. After all digons have
been removed, thin the outgoing arcs to the required degree and take a sink strongly
connected component. The resulting orientation is either a regular tournament or a
strongly connected out-regular digraph with a nonadjacent pair.
-/

open OMA.S_opg_hoand_reed_conjecture
open private OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking
  OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.exists_directed_cycle
  OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.append_cycle
  from OMAReductions.R_opg_hoand_reed_conjecture_R1_H2_R1

namespace OMA.R_opg_hoand_reed_conjecture_R1_H2_R1_H2_R1

/-- The regular tournament case of Havet, Thomassé and Yeo's tournament theorem. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ), 2 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, outdegree G v = r) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, u ≠ v → G.Adj u v ∨ G.Adj v u) →
    OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking G r

/-- The nonsaturated oriented core has constant outdegree and is strongly connected. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj]
    (r : ℕ), 2 ≤ r → (∀ v, ¬ G.Adj v v) → (∀ v, outdegree G v = r) →
    (∀ u v, G.Adj u v → ¬ G.Adj v u) →
    (∀ u v, Relation.ReflTransGen G.Adj u v) →
    (∃ u v, u ≠ v ∧ ¬ G.Adj u v ∧ ¬ G.Adj v u) →
    OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking G r

section

private theorem map_overlap {U V : Type} [Fintype U] [Fintype V] {r : ℕ}
    (f : U ↪ V) (len : Fin r → ℕ) (C : (i : Fin r) → Fin (len i) → U) (j : Fin r)
    (h : (Set.range (C j) ∩ ⋃ (i : Fin r) (_ : i < j), Set.range (C i)).ncard ≤ 1) :
    (Set.range (f ∘ C j) ∩ ⋃ (i : Fin r) (_ : i < j), Set.range (f ∘ C i)).ncard ≤ 1 := by
  rw [Set.ncard_le_one_iff] at h ⊢
  rintro _ _ ⟨⟨a, rfl⟩, ha⟩ ⟨⟨b, rfl⟩, hb⟩
  simp only [Set.mem_iUnion] at ha hb
  obtain ⟨i, hij, x, hx⟩ := ha
  obtain ⟨i', hi'j, y, hy⟩ := hb
  apply congrArg f
  apply h
  · exact ⟨⟨a, rfl⟩, Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr
      ⟨hij, x, f.injective hx⟩⟩⟩
  · exact ⟨⟨b, rfl⟩, Set.mem_iUnion.mpr ⟨i', Set.mem_iUnion.mpr
      ⟨hi'j, y, f.injective hy⟩⟩⟩

private theorem map_packing {U V : Type} [Fintype U] [Fintype V]
    {D : Digraph U} {G : Digraph V} {r : ℕ} (f : U ↪ V)
    (hf : ∀ u v, D.Adj u v → G.Adj (f u) (f v))
    (hp : OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking D r) :
    OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking G r := by
  obtain ⟨len, C, hc, hpack⟩ := hp
  refine ⟨len, fun i => f ∘ C i, ?_, ?_⟩
  · intro i
    exact ⟨(hc i).1, f.injective.comp (hc i).2.1, fun j => hf _ _ ((hc i).2.2 j)⟩
  · exact fun j => map_overlap f len C j (hpack j)

private theorem outdegree_on {V : Type} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (S : Set V) [Fintype S] [DecidablePred (· ∈ S)] (D : Digraph S) [DecidableRel D.Adj]
    (hD : ∀ x y, D.Adj x y ↔ G.Adj x.val y.val) (u : S) :
    outdegree D u = ((Finset.univ.filter fun v => G.Adj u.val v).filter fun v => v ∈ S).card := by
  classical
  let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  have heq : (Finset.univ.filter fun v => D.Adj u v).map f =
      (Finset.univ.filter fun v => G.Adj u.val v).filter fun v => v ∈ S := by
    ext v
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(hD _ _).mp hw, w.property⟩
    · rintro ⟨hv, hS⟩
      exact ⟨⟨v, hS⟩, (hD _ _).mpr hv, rfl⟩
  unfold outdegree
  rw [← heq, Finset.card_map]

private theorem core_packing (hT : H1) (hN : H2) {V : Type} [Fintype V] [Nonempty V]
    (G : Digraph V) [DecidableRel G.Adj] (r : ℕ) (hr : 2 ≤ r)
    (hloop : ∀ v, ¬ G.Adj v v) (hdeg : ∀ v, r ≤ outdegree G v)
    (hasym : ∀ u v, G.Adj u v → ¬ G.Adj v u) :
    OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking G r := by
  classical
  choose out hout hcard using fun v => Finset.exists_subset_card_eq (hdeg v)
  let D : Digraph V := ⟨fun v w => w ∈ out v⟩
  let _ : DecidableRel D.Adj := Classical.decRel _
  have hDG : ∀ v w, D.Adj v w → G.Adj v w := fun v w h => (Finset.mem_filter.mp (hout v h)).2
  have hreg (v : V) : outdegree D v = r := by
    unfold outdegree
    have heq : (Finset.univ.filter fun w => D.Adj v w) = out v := by
      ext w
      simp [D]
    rw [heq, hcard]
  let reach (v : V) : Set V := {w | Relation.ReflTransGen D.Adj v w}
  have hex : ∃ n : ℕ, ∃ v : V, (reach v).ncard = n :=
    ⟨_, Classical.arbitrary V, rfl⟩
  obtain ⟨x, hx⟩ := Nat.find_spec hex
  have hreach {v : V} (hv : v ∈ reach x) : reach v = reach x := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · exact fun w hw => Relation.ReflTransGen.trans hv hw
    · rw [hx]
      exact Nat.find_min' hex ⟨v, rfl⟩
  let S := reach x
  let E : Digraph S := ⟨fun u v => D.Adj u.val v.val⟩
  let _ : DecidableRel E.Adj := Classical.decRel _
  let _ : Nonempty S := ⟨⟨x, Relation.ReflTransGen.refl⟩⟩
  have hclosed {u v : V} (hu : u ∈ S) (h : D.Adj u v) : v ∈ S :=
    Relation.ReflTransGen.trans hu (Relation.ReflTransGen.single h)
  have hconn (u v : S) : Relation.ReflTransGen E.Adj u v := by
    have hpath : v.val ∈ reach u.val := by
      rw [hreach u.property]
      exact v.property
    change Relation.ReflTransGen D.Adj u.val v.val at hpath
    suffices lift : ∀ w, Relation.ReflTransGen D.Adj u.val w → ∀ hw : w ∈ S,
        Relation.ReflTransGen E.Adj u ⟨w, hw⟩ from lift _ hpath v.property
    intro w hw
    induction hw with
    | refl => intro h; exact Relation.ReflTransGen.refl
    | tail hstep harc ih =>
      intro hlast
      exact (ih (Relation.ReflTransGen.trans u.property hstep)).tail harc
  have hEreg (u : S) : outdegree E u = r := by
    rw [outdegree_on D S E (fun _ _ => Iff.rfl), ← hreg u.val]
    unfold outdegree
    congr 1
    exact Finset.filter_eq_self.mpr fun v hv => hclosed u.property (Finset.mem_filter.mp hv).2
  have hEloop (u : S) : ¬ E.Adj u u := fun h => hloop u.val (hDG _ _ h)
  have hEasym (u v : S) (h : E.Adj u v) : ¬ E.Adj v u :=
    fun h' => hasym _ _ (hDG _ _ h) (hDG _ _ h')
  apply map_packing (D := E) ⟨Subtype.val, Subtype.val_injective⟩ (fun _ _ h => hDG _ _ h)
  by_cases ht : ∀ u v : S, u ≠ v → E.Adj u v ∨ E.Adj v u
  · exact hT S E r hr hEloop hEreg hEasym ht
  · push Not at ht
    exact hN S E r hr hEloop hEreg hEasym hconn ht

private theorem peel_digons (hT : H1) (hN : H2) (r : ℕ) :
    ∀ (V : Type) [Fintype V] [Nonempty V] (G : Digraph V) [DecidableRel G.Adj],
      (∀ v, ¬ G.Adj v v) → (∀ v, r + 1 ≤ outdegree G v) →
      OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.CyclePacking G (r + 1) := by
  classical
  induction r with
  | zero =>
    intro V _ _ G _ hloop hdeg
    obtain ⟨n, c, hc⟩ :=
      OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.exists_directed_cycle G hloop hdeg
    refine ⟨fun _ => n, fun _ => c, fun _ => hc, fun j => ?_⟩
    simp
  | succ r ih =>
    intro V _ _ G _ hloop hdeg
    by_cases hasym : ∀ u v, G.Adj u v → ¬ G.Adj v u
    · exact core_packing hT hN G (r + 1 + 1) (by omega) hloop hdeg hasym
    push Not at hasym
    obtain ⟨x, y, hxy, hyx⟩ := hasym
    have hne : x ≠ y := by
      intro h
      subst y
      exact hloop x hxy
    let S : Set V := {v | v ≠ x}
    let D : Digraph S := ⟨fun u v => G.Adj u.val v.val⟩
    let _ : DecidableRel D.Adj := Classical.decRel _
    let _ : Nonempty S := ⟨⟨y, hne.symm⟩⟩
    have hDdeg (u : S) : r + 1 ≤ outdegree D u := by
      rw [outdegree_on G S D (fun _ _ => Iff.rfl)]
      let N := Finset.univ.filter fun v => G.Adj u.val v
      have heq : (N.filter fun v => v ∈ S) = N.erase x := by
        ext w
        simp [S, and_comm]
      rw [heq]
      have hu := hdeg u.val
      change r + 1 + 1 ≤ N.card at hu
      by_cases hxN : x ∈ N
      · have hcard := Finset.card_erase_add_one hxN
        omega
      · rw [Finset.erase_eq_of_notMem hxN]
        omega
    obtain ⟨len, C, hc, hp⟩ := ih S D (fun u => hloop u.val) hDdeg
    let f : S ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    let c (i : Fin 2) := if i = 0 then x else y
    have hcycle : IsDirectedCycle G c := by
      refine ⟨by decide, ?_, ?_⟩
      · intro a b h
        fin_cases a <;> fin_cases b <;> simp [c] at h ⊢
        · exact hne h
        · exact hne h.symm
      · intro i
        fin_cases i
        · have hrot : finRotate 2 (0 : Fin 2) = 1 := by decide
          simpa [c, hrot] using hxy
        · have hrot : finRotate 2 (1 : Fin 2) = 0 := by decide
          simpa [c, hrot] using hyx
    refine OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.append_cycle
      G (r + 1) len (fun j => f ∘ C j) ?_ ?_ 2 c hcycle ?_
    · exact fun i => ⟨(hc i).1, f.injective.comp (hc i).2.1, (hc i).2.2⟩
    · exact fun j => map_overlap f len C j (hp j)
    · apply (Set.ncard_le_ncard (t := ({y} : Set V)) ?_).trans (by simp)
      rintro v ⟨⟨i, rfl⟩, hmem⟩
      obtain ⟨j, b, hb⟩ := Set.mem_iUnion.mp hmem
      have hv : c i ≠ x := by
        rw [← hb]
        exact (C j b).property
      by_cases hi : i = 0
      · exact (hv (by simp [c, hi])).elim
      · simp [c, hi]

end

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R1_H2_R1.H2 := by
  intro hT hN V _ _ G _ k hk hloop hdeg _ _ _ _
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact peel_digons hT hN r V G hloop hdeg

end OMA.R_opg_hoand_reed_conjecture_R1_H2_R1_H2_R1
