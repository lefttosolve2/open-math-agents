import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic.FinCases
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Logic.Equiv.Fin.Basic

-- Witness infrastructure and the 13- and 35-vertex examples are adapted from
-- Erdos151.erdos_151.R1.H1.R1.H1 by OjusSinghal and its cited contributors
-- (Apache-2.0). The 21- and 24-vertex examples are circulant graphs.
open Finset SimpleGraph
open scoped Classical

namespace Erdos151OrderBound

private def Witness (n cap : ℕ) : Prop :=
  ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
    ∀ s : Finset (Fin n), G.IsIndepSet (s : Set (Fin n)) → s.card ≤ cap

private theorem Witness.upper {n cap : ℕ} (h : Witness n cap) : Erdos151.H n ≤ cap := by
  obtain ⟨G, hG, hcap⟩ := h
  unfold Erdos151.H
  apply csSup_le
  · exact ⟨0, fun F _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk G hG
    simpa only [hs.card_eq] using hcap s hs.isIndepSet

private theorem Witness.restrict {m n cap : ℕ} (h : Witness n cap) (hmn : m ≤ n) :
    Witness m cap := by
  obtain ⟨G, hG, hcap⟩ := h
  let e := Fin.castLEEmb hmn
  refine ⟨G.comap e, hG.comap (SimpleGraph.Embedding.comap e G).isContained, ?_⟩
  intro s hs
  have hind : G.IsIndepSet ((s.map e : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  simpa only [Finset.card_map] using hcap (s.map e) hind

private theorem sum_triangle_free {V W : Type} {G : SimpleGraph V} {F : SimpleGraph W}
    (hG : G.CliqueFree 3) (hF : F.CliqueFree 3) : (G ⊕g F).CliqueFree 3 := by
  classical
  intro s hs
  obtain ⟨x, y, z, hxy, hxz, hyz, -⟩ := SimpleGraph.is3Clique_iff.mp hs
  rcases x with a | a <;> rcases y with b | b <;> rcases z with c | c <;>
    simp_all only [SimpleGraph.sum, reduceCtorEq]
  · exact hG _ (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hxy, hxz, hyz, rfl⟩)
  · exact hF _ (SimpleGraph.is3Clique_iff.mpr ⟨a, b, c, hxy, hxz, hyz, rfl⟩)

private theorem Witness.disjSum {m n a b : ℕ} (h : Witness m a) (h' : Witness n b) :
    Witness (m + n) (a + b) := by
  obtain ⟨G, hG, hcapG⟩ := h
  obtain ⟨F, hF, hcapF⟩ := h'
  let e := (finSumFinEquiv (m := m) (n := n)).symm.toEmbedding
  refine ⟨(G ⊕g F).comap e, (sum_triangle_free hG hF).comap
    (SimpleGraph.Embedding.comap e (G ⊕g F)).isContained, ?_⟩
  intro s hs
  let t := s.map e
  have hind : (G ⊕g F).IsIndepSet (t : Set (Fin m ⊕ Fin n)) := by
    intro x hx y hy hxy
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
    exact hs hu hv (fun h => hxy (congrArg e h))
  have hleft : G.IsIndepSet (t.toLeft : Set (Fin m)) := by
    intro x hx y hy hxy hxyG
    exact hind (Finset.mem_toLeft.mp hx) (Finset.mem_toLeft.mp hy)
      (fun h => hxy (Sum.inl.inj h)) (SimpleGraph.sum_adj_inl.mpr hxyG)
  have hright : F.IsIndepSet (t.toRight : Set (Fin n)) := by
    intro x hx y hy hxy hxyF
    exact hind (Finset.mem_toRight.mp hx) (Finset.mem_toRight.mp hy)
      (fun h => hxy (Sum.inr.inj h)) (SimpleGraph.sum_adj_inr.mpr hxyF)
  have ht := Finset.card_toLeft_add_card_toRight (u := t)
  have hc : t.card ≤ a + b := ht ▸ Nat.add_le_add (hcapG _ hleft) (hcapF _ hright)
  simpa only [t, Finset.card_map] using hc

private def edge (rows : Array Nat) (i j : ℕ) : Bool := (rows.getD i 0).testBit j

private def valid (rows : Array Nat) (n : ℕ) : Bool :=
  (List.range n).all fun i =>
    !edge rows i i && (List.range n).all fun j =>
      (edge rows i j == edge rows j i) &&
      (!edge rows i j || (rows.getD i 0 &&& rows.getD j 0) == 0)

/-- Branch on whether the first vertex of the candidate list is selected. -/
private def bounded (adj : ℕ → ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, cap, xs => decide (xs.length ≤ cap)
  | fuel + 1, cap, xs =>
    if xs.length ≤ cap then true else
      match cap, xs with
      | k + 1, x :: tail =>
        bounded adj fuel (k + 1) tail && bounded adj fuel k (tail.filter fun y => !adj x y)
      | _, _ => false

private theorem bounded_sound (adj : ℕ → ℕ → Bool) (fuel cap : ℕ) (xs : List ℕ)
    (s : Finset ℕ) (checked : bounded adj fuel cap xs = true)
    (mem : ∀ x ∈ s, x ∈ xs) (ind : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adj x y = false) :
    s.card ≤ cap := by
  have size_bound {t : Finset ℕ} {ys : List ℕ} (incl : ∀ x ∈ t, x ∈ ys) :
      t.card ≤ ys.length := by
    exact (Finset.card_le_card (show t ⊆ ys.toFinset from fun _ hx => by simpa using incl _ hx)).trans
      ys.toFinset_card_le
  induction fuel generalizing cap xs s with
  | zero => exact (size_bound mem).trans (by simpa [bounded] using checked)
  | succ fuel ih =>
    by_cases short : xs.length ≤ cap
    · exact (size_bound mem).trans short
    cases xs with
    | nil => simp at short
    | cons x tail =>
      cases cap with
      | zero => simp [bounded] at checked
      | succ k =>
        have both : bounded adj fuel (k + 1) tail = true ∧
            bounded adj fuel k (tail.filter fun y => !adj x y) = true := by
          have long : ¬ tail.length ≤ k := by simpa using short
          simpa [bounded, long] using checked
        by_cases hx : x ∈ s
        · have hsmall : (s.erase x).card ≤ k := by
            apply ih k _ (s.erase x) both.2
            · intro y hy
              obtain ⟨hyx, hyS⟩ := Finset.mem_erase.mp hy
              exact List.mem_filter.mpr ⟨(List.mem_cons.mp (mem y hyS)).resolve_left hyx,
                by simp [ind x hx y hyS hyx.symm]⟩
            · intro y hy z hz hyz
              exact ind y (Finset.mem_of_mem_erase hy) z (Finset.mem_of_mem_erase hz) hyz
          have := Finset.card_erase_add_one hx
          omega
        · apply ih (k + 1) tail s both.1 _ ind
          intro y hy
          exact (List.mem_cons.mp (mem y hy)).resolve_left (fun he => hx (he ▸ hy))

private def laterNonneighbors (rows : Array Nat) (n i : ℕ) : List ℕ :=
  (List.range n).filter fun j => decide (i < j) && !edge rows i j

private theorem of_rows (rows : Array Nat) (n cap : ℕ) (hv : valid rows n = true)
    (checks : ∀ i : Fin n, bounded (edge rows) n cap (laterNonneighbors rows n i) = true) :
    Witness n (cap + 1) := by
  have hrow (i : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp hv i.val (List.mem_range.mpr i.isLt))
  have hpair (i j : Fin n) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (hrow i).2 j.val (List.mem_range.mpr j.isLt))
  let G : SimpleGraph (Fin n) :=
    { Adj := fun i j => edge rows i j = true
      symm := ⟨fun i j h => (beq_iff_eq.mp (hpair i j).1).symm.trans h⟩
      loopless := ⟨fun i h => by simpa [h] using (hrow i).1⟩ }
  refine ⟨G, ?_, ?_⟩
  · intro s hs
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := SimpleGraph.is3Clique_iff.mp hs
    change edge rows a b = true at hab
    have hzero : rows.getD a.val 0 &&& rows.getD b.val 0 = 0 := by
      simpa [hab] using (hpair a b).2
    have hbit : (rows.getD a.val 0 &&& rows.getD b.val 0).testBit c.val = true := by
      rw [Nat.testBit_and]
      exact Bool.and_eq_true_iff.mpr ⟨hac, hbc⟩
    rw [hzero] at hbit
    simp at hbit
  · intro s hs
    let t := s.map ⟨Fin.val, Fin.val_injective⟩
    have hcards : t.card = s.card := Finset.card_map _
    by_cases ht : t.Nonempty
    · let i := t.min' ht
      have hi : i ∈ t := t.min'_mem ht
      obtain ⟨a, ha, hea⟩ := Finset.mem_map.mp hi
      change a.val = i at hea
      have hind : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → edge rows x y = false := by
        intro x hx y hy hxy
        obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hx
        obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hy
        exact Bool.eq_false_iff.mpr (hs hu hv (fun h => hxy (congrArg Fin.val h)))
      have hsmall : (t.erase i).card ≤ cap := by
        apply bounded_sound (edge rows) n cap (laterNonneighbors rows n a)
          (t.erase i) (checks a)
        · intro j hj
          obtain ⟨hne, hjt⟩ := Finset.mem_erase.mp hj
          have hlt : i < j := lt_of_le_of_ne (t.min'_le j hjt) hne.symm
          have hnot := hind i hi j hjt hne.symm
          obtain ⟨b, -, rfl⟩ := Finset.mem_map.mp hjt
          change i < b.val at hlt
          change edge rows i b.val = false at hnot
          exact List.mem_filter.mpr ⟨List.mem_range.mpr b.isLt, by simp [hea, hlt, hnot]⟩
        · intro x hx y hy hxy
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy
      have heq := Finset.card_erase_add_one hi
      omega
    · have hempty := Finset.not_nonempty_iff_eq_empty.mp ht
      rw [hempty, Finset.card_empty] at hcards
      omega

private def rowsThirteen : Array Nat :=
  #[4386, 581, 1162, 2324, 4648, 1105, 2210, 4420, 649, 1298, 2596, 5192, 2193]

private theorem thirteen : Witness 13 4 :=
  of_rows rowsThirteen 13 3 (by rfl) (by intro i; fin_cases i <;> rfl)

private def rowsThirtyFive : Array Nat := #[
  17465673858, 571609349, 1143218698, 2286437396, 4572874792, 9145749584, 18291499168,
  2223259969, 4446519938, 8893039876, 17786079752, 1212421137, 2424842274, 4849684548,
  9699369096, 19398738192, 4437738017, 8875476034, 17750952068, 1142165769, 2284331538,
  4568663076, 9137326152, 18274652304, 2189566241, 4379132482, 8758264964, 17516529928,
  673321489, 1346642978, 2693285956, 5386571912, 10773143824, 21546287648, 8732836929]

private def rowsTwentyOne : Array Nat :=
  #[458808, 917616, 1835232, 1573313, 1049475, 1799, 3598, 7196, 14392, 28784, 57568, 115136,
    230272, 460544, 921088, 1842176, 1587201, 1077251, 57351, 114702, 229404]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem twentyOne : Witness 21 6 := by
  apply of_rows rowsTwentyOne 21 5 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

private def rowsTwentyFour : Array Nat :=
  #[4980836, 9961672, 3146129, 6292258, 12584516, 8391817, 6419, 12838, 25676, 51352, 102704, 205408,
    410816, 821632, 1643264, 3286528, 6573056, 13146112, 9515009, 2252803, 4505606, 9011212, 1245209, 2490418]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem twentyFour : Witness 24 7 := by
  apply of_rows rowsTwentyFour 24 6 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 100000000 in
private theorem thirtyFive : Witness 35 8 := by
  apply of_rows rowsThirtyFive 35 7 (by rfl)
  intro i
  fin_cases i <;> decide +kernel

private theorem strictWitness (n : ℕ) (hn : 22 ≤ n) :
    ∃ cap, Witness n cap ∧ 3 * cap < n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n ≤ 24
    · exact ⟨7, twentyFour.restrict small, by omega⟩
    by_cases medium : n ≤ 34
    · exact ⟨8, thirtyFive.restrict (by omega), by omega⟩
    obtain ⟨cap, hcap, hlt⟩ := ih (n - 13) (by omega) (by omega)
    have hs : Witness ((n - 13) + 13) (cap + 4) := hcap.disjSum thirteen
    exact ⟨cap + 4, by simpa only [Nat.sub_add_cancel (show 13 ≤ n by omega)] using hs,
      by omega⟩

theorem three_mul_H_lt (n : ℕ) (hn : 7 ≤ Erdos151.H n) : 3 * Erdos151.H n < n := by
  have horder : 22 ≤ n := by
    by_contra! h
    have hcap : Erdos151.H n ≤ 6 := (twentyOne.restrict (by omega)).upper
    omega
  obtain ⟨cap, hcap, hlt⟩ := strictWitness n horder
  have := hcap.upper
  omega

end Erdos151OrderBound

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2.H2 := by
  exact Erdos151OrderBound.three_mul_H_lt

