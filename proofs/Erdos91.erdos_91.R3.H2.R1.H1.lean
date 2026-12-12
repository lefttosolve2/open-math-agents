import OMAReductions.R_Erdos91_erdos_91_R3_H2_R1
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Topology.MetricSpace.DilationEquiv
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

-- Proof of step Erdos91.erdos_91.R3.H2.R1.H1

/-
# Rare-Length Jump-Host Non-Uniqueness in the Euclidean Plane

We prove `OMA.R_Erdos91_erdos_91_R3_H2_R1.H1`: at any strict jump
`minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1)`, an `(n + r)`-point planar
host `B ⊆ ℝ²` (`r ≥ 3`) with `distinctDistances B = minimalDistinctDistances ℝ² n + 1` and a
distance `d ∈ distanceSet B` of multiplicity at most `r` forces `¬ UniqueMinimizer n`.

The proof proceeds in four stages:
1. **Dilation rigidity & squared-distance energy invariance**: Any similarity between finite sets
   `A, B ⊆ ℝ²` with `distanceSet B ⊆ distanceSet A` and `(distanceSet A).Nonempty` has dilation
   ratio `1` and preserves total squared-distance energy; two compatible single-site replacements on
   a common `(n - 2)`-point core satisfy the rectangle identity, forcing orthogonal displacements
   under `UniqueMinimizer n`.
2. **Orthogonal displacement dimension bound**: At a strict jump `D(n) < D(n + 1)`, every point
   outside an optimal `n`-set `P` misses at least one old site (`1 ≤ (bad P x).card`). A pairwise
   palette-compatible outside subset `W` each missing exactly one old site yields pairwise
   orthogonal nonzero displacement vectors in `ℝ²`, bounding `W.card ≤ Module.finrank ℝ ℝ² = 2`.
3. **Maximal-feasible charging**: Selecting a maximum-cardinality feasible subset `W ⊆ T` charges at
   least two new-distance incidences to every remaining point of `T \ W`, yielding
   `2 * T.card ≤ old A T + pairs A T T / 2 + 2`.
4. **Rare-distance deletion & incidence contradiction**: Deleting one endpoint per `d`-edge yields an
   optimal `n`-subset `A ⊆ B` with `distanceSet A = (distanceSet B).erase d`. All non-`A`-palette
   pairs inside `B` are then `d`-edges, forcing `4 * r ≤ 2 * r + 4`, contradicting `3 ≤ r`.
-/

namespace Erdos91RareHost

open Finset EuclideanGeometry Erdos91
open scoped Classical BigOperators RealInnerProductSpace

noncomputable section

private def row (A : Finset ℝ²) (p : ℝ²) : ℝ :=
  ∑ t ∈ A, dist p t ^ 2

private def energy (A : Finset ℝ²) : ℝ :=
  ∑ p ∈ A, row A p

private theorem mem_distanceSet {A : Finset ℝ²} {r : ℝ} :
    r ∈ distanceSet A ↔ ∃ p ∈ A, ∃ q ∈ A, p ≠ q ∧ dist p q = r := by
  unfold distanceSet
  constructor
  · intro h
    obtain ⟨⟨p, q⟩, hoff, rfl⟩ := mem_image.mp h
    obtain ⟨hp, hq, hne⟩ := mem_offDiag.mp hoff
    exact ⟨p, hp, q, hq, hne, rfl⟩
  · rintro ⟨p, hp, q, hq, hne, rfl⟩
    exact mem_image.mpr ⟨(p, q), mem_offDiag.mpr ⟨hp, hq, hne⟩, rfl⟩

private theorem distanceSet_pos {A : Finset ℝ²} {r : ℝ} (h : r ∈ distanceSet A) : 0 < r := by
  obtain ⟨p, -, q, -, hne, rfl⟩ := mem_distanceSet.mp h
  exact dist_pos.mpr hne

private theorem dilation_ratio_one {A B : Finset ℝ²} (hn : (distanceSet A).Nonempty)
    (hs : distanceSet B ⊆ distanceSet A) (f : ℝ² ≃ᵈ ℝ²) (hf : f '' (A : Set ℝ²) = B) :
    (Dilation.ratio f : ℝ) = 1 := by
  have hmaps (x : ℝ²) (hx : x ∈ A) : f x ∈ B := by
    change f x ∈ (B : Set ℝ²)
    rw [← hf]
    exact ⟨x, hx, rfl⟩
  have him (r : ℝ) (hr : r ∈ distanceSet A) :
      (Dilation.ratio f : ℝ) * r ∈ distanceSet A := by
    obtain ⟨p, hp, q, hq, hne, rfl⟩ := mem_distanceSet.mp hr
    exact hs (mem_distanceSet.mpr ⟨f p, hmaps _ hp, f q, hmaps _ hq,
      fun h => hne (f.injective h), Dilation.dist_eq f p q⟩)
  rcases lt_trichotomy (Dilation.ratio f : ℝ) 1 with h | h | h
  · have hl := min'_mem (distanceSet A) hn
    exact False.elim ((mul_lt_of_lt_one_left (distanceSet_pos hl) h).not_ge
      (min'_le _ _ (him _ hl)))
  · exact h
  · have hh := max'_mem (distanceSet A) hn
    exact False.elim ((lt_mul_of_one_lt_left (distanceSet_pos hh) h).not_ge
      (le_max' _ _ (him _ hh)))

private theorem equal_energy {A B : Finset ℝ²} (hn : (distanceSet A).Nonempty)
    (hs : distanceSet B ⊆ distanceSet A) (hsim : DilationEquivSimilar A B) :
    energy B = energy A := by
  obtain ⟨f, hf⟩ := hsim
  have hr := dilation_ratio_one hn hs f hf
  have him : A.image f = B := by
    apply Finset.coe_injective
    rw [Finset.coe_image, hf]
  rw [← him, energy, energy, sum_image f.injective.injOn]
  refine sum_congr rfl fun p _ => ?_
  rw [row, row, sum_image f.injective.injOn]
  exact sum_congr rfl fun t _ => by rw [Dilation.dist_eq, hr, one_mul]

private theorem energy_insert {C : Finset ℝ²} {p : ℝ²} (hp : p ∉ C) :
    energy (insert p C) = energy C + 2 * row C p := by
  unfold energy row
  rw [sum_insert hp]
  simp_rw [sum_insert hp, dist_self, zero_pow (by decide : 2 ≠ 0), zero_add]
  rw [sum_add_distrib]
  simp_rw [dist_comm _ p]
  ring

private def addPair (C : Finset ℝ²) (a b : ℝ²) : Finset ℝ² :=
  insert a (insert b C)

private theorem energy_pair {C : Finset ℝ²} {a b : ℝ²}
    (ha : a ∉ C) (hb : b ∉ C) (hab : a ≠ b) :
    energy (addPair C a b) = energy C + 2 * (row C a + row C b + dist a b ^ 2) := by
  have ha' : a ∉ insert b C := by simp [ha, hab]
  rw [addPair, energy_insert ha', energy_insert hb]
  unfold row
  rw [sum_insert hb]
  ring

private theorem two_sites {C : Finset ℝ²} {p q a b : ℝ²} {n : ℕ}
    (hp : p ∉ C) (hq : q ∉ C) (hpq : p ≠ q) (ho : IsOptimal (addPair C p q) n)
    (hu : UniqueMinimizer n) (ha : a ∉ C) (hb : b ∉ C) (hab : a ≠ b)
    (hs : distanceSet (addPair C a b) ⊆ distanceSet (addPair C p q)) :
    row C a + row C b + dist a b ^ 2 = row C p + row C q + dist p q ^ 2 := by
  have hcard : (addPair C a b).card = n := by
    rw [← ho.1, addPair, addPair,
      card_insert_of_notMem (show a ∉ insert b C by simp [ha, hab]),
      card_insert_of_notMem (show p ∉ insert q C by simp [hp, hpq]),
      card_insert_of_notMem hb, card_insert_of_notMem hq]
  have hle : distinctDistances (addPair C a b) ≤ distinctDistances (addPair C p q) :=
    card_le_card hs
  have hopt : IsOptimal (addPair C a b) n := by
    refine ⟨hcard, le_antisymm (hle.trans_eq ho.2) ?_⟩
    exact Nat.sInf_le ⟨addPair C a b, hcard, rfl⟩
  have hsim := hu _ _ ho hopt
  have hn : (distanceSet (addPair C p q)).Nonempty :=
    ⟨dist p q, mem_distanceSet.mpr ⟨p, mem_insert_self _ _, q,
      mem_insert_of_mem (mem_insert_self _ _), hpq, rfl⟩⟩
  have he := equal_energy hn hs hsim
  rw [energy_pair ha hb hab, energy_pair hp hq hpq] at he
  linarith

private theorem rectangle {C : Finset ℝ²} {p q x y : ℝ²} {n : ℕ}
    (hp : p ∉ C) (hq : q ∉ C) (hx : x ∉ C) (hy : y ∉ C)
    (hpq : p ≠ q) (hxq : x ≠ q) (hpy : p ≠ y) (hxy : x ≠ y)
    (ho : IsOptimal (addPair C p q) n) (hu : UniqueMinimizer n)
    (h₁ : distanceSet (addPair C x q) ⊆ distanceSet (addPair C p q))
    (h₂ : distanceSet (addPair C p y) ⊆ distanceSet (addPair C p q))
    (h₃ : distanceSet (addPair C x y) ⊆ distanceSet (addPair C p q)) :
    dist x y ^ 2 + dist p q ^ 2 = dist x q ^ 2 + dist p y ^ 2 := by
  linarith only [two_sites hp hq hpq ho hu hx hq hxq h₁,
    two_sites hp hq hpq ho hu hp hy hpy h₂,
    two_sites hp hq hpq ho hu hx hy hxy h₃]

private theorem two_moves {C : Finset ℝ²} {p q x y : ℝ²} {n : ℕ}
    (hp : p ∉ C) (hq : q ∉ C) (hx : x ∉ C) (hy : y ∉ C)
    (hpq : p ≠ q) (hxq : x ≠ q) (hpy : p ≠ y) (hxy : x ≠ y)
    (ho : IsOptimal (addPair C p q) n)
    (h₁ : distanceSet (addPair C x q) ⊆ distanceSet (addPair C p q))
    (h₂ : distanceSet (addPair C p y) ⊆ distanceSet (addPair C p q))
    (h₃ : distanceSet (addPair C x y) ⊆ distanceSet (addPair C p q))
    (hne : ⟪x - p, y - q⟫ ≠ 0) : ¬ UniqueMinimizer n := by
  intro hu
  have h := rectangle hp hq hx hy hpq hxq hpy hxy ho hu h₁ h₂ h₃
  simp only [dist_eq_norm, norm_sub_sq_real] at h
  apply hne
  rw [inner_sub_left, inner_sub_right, inner_sub_right]
  linarith

private def bad (A : Finset ℝ²) (x : ℝ²) : Finset ℝ² :=
  A.filter fun z => dist x z ∉ distanceSet A

private theorem distanceSet_subset {A C : Finset ℝ²} (h : C ⊆ A) :
    distanceSet C ⊆ distanceSet A := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_distanceSet.mp ht
  exact mem_distanceSet.mpr ⟨a, h ha, b, h hb, hab, rfl⟩

private theorem adjoin {A C : Finset ℝ²} {x : ℝ²}
    (h : distanceSet C ⊆ distanceSet A) (hh : ∀ z ∈ C, dist x z ∈ distanceSet A) :
    distanceSet (insert x C) ⊆ distanceSet A := by
  intro t ht
  obtain ⟨a, ha, b, hb, hab, rfl⟩ := mem_distanceSet.mp ht
  rcases mem_insert.mp ha with rfl | e <;> rcases mem_insert.mp hb with rfl | f
  · exact (hab rfl).elim
  · exact hh _ f
  · rw [dist_comm]
    exact hh _ e
  · exact h (mem_distanceSet.mpr ⟨_, e, _, f, hab, rfl⟩)

private theorem blocked {A C : Finset ℝ²} {n : ℕ} (ho : IsOptimal A n)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hc : C.card = n + 1) (h : distanceSet C ⊆ distanceSet A) : False := by
  have hm : minimalDistinctDistances ℝ² (n + 1) ≤ distinctDistances C :=
    Nat.sInf_le ⟨C, hc, rfl⟩
  have hle : distinctDistances C ≤ distinctDistances A := card_le_card h
  exact hj.not_ge (hm.trans (hle.trans_eq ho.2))

private theorem bad_pos {A : Finset ℝ²} {n : ℕ} {x : ℝ²} (ho : IsOptimal A n)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hx : x ∉ A) : 1 ≤ (bad A x).card := by
  by_contra! he
  have hz : bad A x = ∅ := card_eq_zero.mp (by omega)
  exact blocked ho hj (C := insert x A) (by rw [card_insert_of_notMem hx, ho.1])
    (adjoin Subset.rfl (fun z h => by
      by_contra hn
      have hh : z ∈ bad A x := mem_filter.mpr ⟨h, hn⟩
      simp [hz] at hh))

private theorem pin {A : Finset ℝ²} {x p : ℝ²} (h : bad A x = {p}) : p ∈ A :=
  (mem_filter.mp (show p ∈ bad A x from h.symm ▸ mem_singleton_self p)).1

private theorem fits {A : Finset ℝ²} {x p : ℝ²} (h : bad A x = {p})
    (z : ℝ²) (hz : z ∈ A.erase p) : dist x z ∈ distanceSet A := by
  by_contra hn
  have he : z ∈ bad A x := mem_filter.mpr ⟨(mem_erase.mp hz).2, hn⟩
  rw [h] at he
  exact (mem_erase.mp hz).1 (mem_singleton.mp he)

private theorem different {A : Finset ℝ²} {n : ℕ} {x y p q : ℝ²}
    (ho : IsOptimal A n)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hx : x ∉ A) (hy : y ∉ A) (hne : x ≠ y)
    (hp : bad A x = {p}) (hq : bad A y = {q}) (hxy : dist x y ∈ distanceSet A) : p ≠ q := by
  rintro rfl
  have h1 : y ∉ A.erase p := fun h => hy (mem_of_mem_erase h)
  have h2 : x ∉ insert y (A.erase p) := fun h =>
    (mem_insert.mp h).elim hne (fun e => hx (mem_of_mem_erase e))
  apply blocked ho hj (C := insert x (insert y (A.erase p)))
  · rw [card_insert_of_notMem h2, card_insert_of_notMem h1, card_erase_add_one (pin hp), ho.1]
  · refine adjoin (adjoin (distanceSet_subset (erase_subset _ _)) (fits hq)) ?_
    intro z hz
    rcases mem_insert.mp hz with rfl | e
    · exact hxy
    · exact fits hp z e

private theorem orthogonal {P : Finset ℝ²} {n : ℕ} {a b u v : ℝ²}
    (ho : IsOptimal P n)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hu : UniqueMinimizer n) (ha : a ∉ P) (hb : b ∉ P) (hne : a ≠ b)
    (hx : bad P a = {u}) (hy : bad P b = {v}) (hab : dist a b ∈ distanceSet P) :
    ⟪a - u, b - v⟫ = 0 := by
  have hne' := different ho hj ha hb hne hx hy hab
  have hu' := pin hx
  have hv' := pin hy
  let D := (P.erase u).erase v
  have hdu : D ⊆ P.erase u := erase_subset _ _
  have hdv : D ⊆ P.erase v := by
    intro t ht
    obtain ⟨h, h'⟩ := mem_erase.mp ht
    exact mem_erase.mpr ⟨h, mem_of_mem_erase h'⟩
  have hd : D ⊆ P := Subset.trans hdu (erase_subset _ _)
  have huD : u ∉ D := fun h => notMem_erase _ _ (hdu h)
  have hvD : v ∉ D := notMem_erase _ _
  have e1 : insert v D = P.erase u := insert_erase (mem_erase.mpr ⟨hne'.symm, hv'⟩)
  have e2 : insert u D = P.erase v := by
    unfold D
    rw [erase_right_comm]
    exact insert_erase (mem_erase.mpr ⟨hne', hu'⟩)
  have eo : addPair D u v = P := by rw [addPair, e1, insert_erase hu']
  by_contra h
  refine two_moves huD hvD (fun e => ha (hd e)) (fun e => hb (hd e)) hne'
    (fun e => ha (e.symm ▸ hv')) (fun e => hb (e ▸ hu')) hne
    (by rw [eo]; exact ho) ?_ ?_ ?_ h hu
  · rw [eo, addPair, e1]
    exact adjoin (distanceSet_subset (erase_subset _ _)) (fits hx)
  · rw [eo, addPair, insert_comm, e2]
    exact adjoin (distanceSet_subset (erase_subset _ _)) (fits hy)
  · rw [eo, addPair]
    refine adjoin (adjoin (distanceSet_subset hd) (fun z hz => fits hy z (hdv hz))) ?_
    intro z hz
    rcases mem_insert.mp hz with rfl | e
    · exact hab
    · exact fits hx z (hdu e)

private theorem dimension {P W : Finset ℝ²} {n : ℕ}
    (ho : IsOptimal P n)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hu : UniqueMinimizer n)
    (hW : ∀ a ∈ W, a ∉ P ∧ (bad P a).card = 1)
    (hc : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → dist a b ∈ distanceSet P) :
    W.card ≤ 2 := by
  obtain ⟨f, hf⟩ := Classical.axiomOfChoice
    (fun a : W => card_eq_one.mp (hW a a.property).2)
  let d (a : W) : ℝ² := a.val - f a
  have hne (a : W) : d a ≠ 0 :=
    sub_ne_zero.mpr (fun e => (hW a a.property).1 (e.symm ▸ pin (hf a)))
  have ho' : Pairwise fun a b : W => ⟪d a, d b⟫ = 0 := by
    intro a b h
    have h' : a.val ≠ b.val := fun e => h (Subtype.ext e)
    exact orthogonal ho hj hu (hW a a.property).1 (hW b b.property).1 h'
      (hf a) (hf b) (hc a a.property b b.property h')
  have hl : LinearIndependent ℝ d := linearIndependent_of_ne_zero_of_inner_eq_zero hne ho'
  have hfin := hl.fintype_card_le_finrank
  simpa using hfin

private def wt (P : Finset ℝ²) (x y : ℝ²) : ℕ :=
  if x ≠ y ∧ dist x y ∉ distanceSet P then 1 else 0

private def pairs (P U W : Finset ℝ²) : ℕ :=
  ∑ x ∈ U, ∑ y ∈ W, wt P x y

private def old (P S : Finset ℝ²) : ℕ :=
  ∑ x ∈ S, (bad P x).card

private def feasible (P W : Finset ℝ²) : Prop :=
  (∀ x ∈ W, (bad P x).card = 1) ∧
  (∀ x ∈ W, ∀ y ∈ W, x ≠ y → dist x y ∈ distanceSet P)

private theorem flip (P U W : Finset ℝ²) : pairs P U W = pairs P W U := by
  unfold pairs
  rw [sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp only [wt, ne_comm (a := x) (b := y), dist_comm x y]

private theorem twice {P S W : Finset ℝ²} (h : W ⊆ S) :
    2 * pairs P (S \ W) W ≤ pairs P S S := by
  have h1 : pairs P (S \ W) W ≤ pairs P (S \ W) S :=
    sum_le_sum fun _ _ => sum_le_sum_of_subset h
  have h2 : pairs P (S \ W) W ≤ pairs P W S := by
    rw [flip]
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset (show S \ W ⊆ S from sdiff_subset)
  have he : pairs P (S \ W) S + pairs P W S = pairs P S S :=
    sum_sdiff (f := fun x => ∑ y ∈ S, wt P x y) h
  omega

private theorem insertable {P W : Finset ℝ²} {x : ℝ²}
    (hW : feasible P W) (hx : (bad P x).card = 1)
    (hz : (∑ y ∈ W, wt P x y) = 0) : feasible P (insert x W) := by
  have edge (y : ℝ²) (hy : y ∈ W) (hne : x ≠ y) : dist x y ∈ distanceSet P := by
    by_contra hn
    have hle := single_le_sum (f := wt P x) (fun _ _ => Nat.zero_le _) hy
    rw [hz, show wt P x y = 1 from if_pos ⟨hne, hn⟩] at hle
    omega
  constructor
  · intro y hy
    rcases mem_insert.mp hy with rfl | h
    · exact hx
    · exact hW.1 y h
  · intro a ha b hb hne
    rcases mem_insert.mp ha with rfl | h <;> rcases mem_insert.mp hb with rfl | k
    · exact (hne rfl).elim
    · exact edge _ k hne
    · rw [dist_comm]
      exact edge _ h hne.symm
    · exact hW.2 a h b k hne

private theorem charge {P S : Finset ℝ²} (hp : ∀ x ∈ S, 1 ≤ (bad P x).card) :
    ∃ W ⊆ S, feasible P W ∧
      4 * S.card ≤ 2 * old P S + pairs P S S + 2 * W.card := by
  let H := S.powerset.filter (feasible P)
  have h0 : H.Nonempty := ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),
    by simp [feasible]⟩⟩
  obtain ⟨W, hW, hm⟩ := exists_max_image H Finset.card h0
  obtain ⟨hw, hf⟩ := mem_filter.mp hW
  have hsub := mem_powerset.mp hw
  refine ⟨W, hsub, hf, ?_⟩
  have point (x : ℝ²) (hx : x ∈ S \ W) :
      2 ≤ (bad P x).card + ∑ y ∈ W, wt P x y := by
    by_contra! lt
    obtain ⟨hs, hn⟩ := mem_sdiff.mp hx
    have := hp x hs
    have hmem : insert x W ∈ H :=
      mem_filter.mpr ⟨mem_powerset.mpr (insert_subset hs hsub),
        insertable hf (by omega) (by omega)⟩
    have hmax := hm _ hmem
    rw [card_insert_of_notMem hn] at hmax
    omega
  have hx := sum_le_sum point
  rw [sum_const, nsmul_eq_mul, sum_add_distrib] at hx
  change (S \ W).card * 2 ≤ old P (S \ W) + pairs P (S \ W) W at hx
  have hw' : W.card = old P W := by
    calc
      W.card = ∑ _ ∈ W, (1 : ℕ) := by simp
      _ = old P W := sum_congr rfl (fun x h => (hf.1 x h).symm)
  have he : old P (S \ W) + old P W = old P S :=
    sum_sdiff (f := fun x => (bad P x).card) hsub
  have hc := card_sdiff_add_card_eq_card hsub
  have ht := twice (P := P) hsub
  omega

private theorem plane {A T : Finset ℝ²} {n : ℕ} (ho : IsOptimal A n)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hu : UniqueMinimizer n) (ht : ∀ x ∈ T, x ∉ A) :
    2 * T.card ≤ old A T + pairs A T T / 2 + 2 := by
  obtain ⟨W, hw, hf, hc⟩ := charge (P := A) (S := T)
    (fun x hx => bad_pos ho hj (ht x hx))
  have hdim := dimension ho hj hu (W := W)
    (fun x hx => ⟨ht x (hw hx), hf.1 x hx⟩) hf.2
  omega

private def links (B : Finset ℝ²) (d : ℝ) : Finset (ℝ² × ℝ²) :=
  B.offDiag.filter (fun e => dist e.1 e.2 = d)

private theorem mem_links {B : Finset ℝ²} {d : ℝ} {x y : ℝ²} :
    (x, y) ∈ links B d ↔ (x ∈ B ∧ y ∈ B ∧ x ≠ y) ∧ dist x y = d := by
  rw [links, mem_filter, mem_offDiag]

private theorem links_card_le_two_mul {B : Finset ℝ²} {d : ℝ} {r : ℕ}
    (hm : distanceMultiplicity B d ≤ r) : (links B d).card ≤ 2 * r := by
  have hev : Even (links B d).card := even_card_offDiag_filter_dist_eq B d
  obtain ⟨k, hk⟩ := hev
  change (links B d).card / 2 ≤ r at hm
  omega

private theorem avoid (B : Finset ℝ²) (d : ℝ) :
    ∃ A ⊆ B, d ∉ distanceSet A ∧ 2 * B.card ≤ 2 * A.card + (links B d).card := by
  induction B using Finset.strongInductionOn with
  | _ B ih =>
    by_cases hd : d ∈ distanceSet B
    · obtain ⟨x, hx, y, hy, hne, hxy⟩ := mem_distanceSet.mp hd
      obtain ⟨A, ha, hn, hc⟩ := ih _ (erase_ssubset hx)
      let E := links (B.erase x) d
      have h1 : (y, x) ∉ E := fun h => notMem_erase x B (mem_links.mp h).1.2.1
      have h2 : (x, y) ∉ insert (y, x) E := by
        intro h
        rcases mem_insert.mp h with e | e
        · exact hne (congrArg Prod.fst e)
        · exact notMem_erase x B (mem_links.mp e).1.1
      have hs : insert (x, y) (insert (y, x) E) ⊆ links B d := by
        intro z hz
        rcases mem_insert.mp hz with rfl | h
        · exact mem_links.mpr ⟨⟨hx, hy, hne⟩, hxy⟩
        rcases mem_insert.mp h with rfl | h
        · exact mem_links.mpr ⟨⟨hy, hx, hne.symm⟩, (dist_comm _ _).trans hxy⟩
        rcases z with ⟨p, q⟩
        obtain ⟨⟨hp, hq, hn'⟩, he⟩ := mem_links.mp h
        exact mem_links.mpr ⟨⟨mem_of_mem_erase hp, mem_of_mem_erase hq, hn'⟩, he⟩
      have hcard := card_le_card hs
      rw [card_insert_of_notMem h2, card_insert_of_notMem h1] at hcard
      change 2 * (B.erase x).card ≤ 2 * A.card + E.card at hc
      have := card_erase_add_one hx
      exact ⟨A, Subset.trans ha (erase_subset _ _), hn, by omega⟩
    · exact ⟨B, Subset.rfl, hd, by omega⟩

private theorem obtain_optimal {B : Finset ℝ²} {d : ℝ} {n r : ℕ}
    (hb : B.card = n + r) (hk : distinctDistances B = minimalDistinctDistances ℝ² n + 1)
    (hd : d ∈ distanceSet B) (he : (links B d).card ≤ 2 * r) :
    ∃ A ⊆ B, IsOptimal A n ∧ distanceSet A = (distanceSet B).erase d := by
  obtain ⟨C, hC, hmiss, hc⟩ := avoid B d
  obtain ⟨A, ha, hn⟩ := exists_subset_card_eq (show n ≤ C.card from by omega)
  have hsub : distanceSet A ⊆ (distanceSet B).erase d := by
    intro t ht
    have ht' := distanceSet_subset ha ht
    exact mem_erase.mpr ⟨fun e => hmiss (e ▸ ht'), distanceSet_subset hC ht'⟩
  have hl : minimalDistinctDistances ℝ² n ≤ distinctDistances A := Nat.sInf_le ⟨A, hn, rfl⟩
  have hk' : ((distanceSet B).erase d).card = minimalDistinctDistances ℝ² n := by
    rw [card_erase_of_mem hd]
    change distinctDistances B - 1 = minimalDistinctDistances ℝ² n
    omega
  have eq := eq_of_subset_of_card_le hsub (hk'.le.trans hl)
  exact ⟨A, Subset.trans ha hC, ⟨hn, by unfold distinctDistances; rw [eq, hk']⟩, eq⟩

private theorem cross {A T : Finset ℝ²} (ht : ∀ x ∈ T, x ∉ A) :
    pairs A T A = old A T := by
  refine sum_congr rfl fun x hx => ?_
  rw [bad, card_filter]
  refine sum_congr rfl fun y hy => ?_
  have hn : x ≠ y := fun e => ht x hx (e.symm ▸ hy)
  by_cases h : dist x y ∉ distanceSet A
  · rw [wt, if_pos ⟨hn, h⟩, if_pos h]
  · rw [wt, if_neg (fun e => h e.2), if_neg h]

private theorem split (A T : Finset ℝ²) (ht : ∀ x ∈ T, x ∉ A) :
    2 * old A T + pairs A T T ≤ pairs A (A ∪ T) (A ∪ T) := by
  have hd : Disjoint A T := disjoint_left.mpr (fun _ h1 h2 => ht _ h2 h1)
  have hs (S : Finset ℝ²) : pairs A (A ∪ T) S = pairs A A S + pairs A T S :=
    sum_union hd
  rw [hs, flip A A (A ∪ T), flip A T (A ∪ T), hs, hs, flip A A T, cross ht]
  omega

private theorem single {A B : Finset ℝ²} {d : ℝ}
    (hs : distanceSet A = (distanceSet B).erase d) :
    pairs A B B ≤ (links B d).card := by
  let H := (B ×ˢ B).filter (fun e => e.1 ≠ e.2 ∧ dist e.1 e.2 ∉ distanceSet A)
  have eq : H.card = pairs A B B := by
    unfold H
    rw [card_filter, sum_product]
    rfl
  rw [← eq]
  apply card_le_card
  rintro ⟨x, y⟩ he
  obtain ⟨hxy, hn, hf⟩ := mem_filter.mp he
  obtain ⟨hx, hy⟩ := mem_product.mp hxy
  apply mem_links.mpr
  refine ⟨⟨hx, hy, hn⟩, ?_⟩
  by_contra h
  apply hf
  rw [hs]
  exact mem_erase.mpr ⟨h, mem_distanceSet.mpr ⟨_, hx, _, hy, hn, rfl⟩⟩

private theorem large {A B : Finset ℝ²} {d : ℝ} {n r : ℕ}
    (hb : B.card = n + r) (ha : A ⊆ B) (ho : IsOptimal A n)
    (hs : distanceSet A = (distanceSet B).erase d)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hu : UniqueMinimizer n) : 4 * r ≤ (links B d).card + 4 := by
  have hout (x : ℝ²) (hx : x ∈ B \ A) : x ∉ A := (mem_sdiff.mp hx).2
  have hc := plane ho hj hu hout
  have he := split A (B \ A) hout
  rw [union_sdiff_of_subset ha] at he
  have he' := he.trans (single hs)
  rw [card_sdiff_of_subset ha, hb, ho.1] at hc
  omega

theorem rare_host_not_unique {B : Finset ℝ²} {d : ℝ} {n r : ℕ}
    (hb : B.card = n + r) (hr : 3 ≤ r)
    (hk : distinctDistances B = minimalDistinctDistances ℝ² n + 1)
    (hj : minimalDistinctDistances ℝ² n < minimalDistinctDistances ℝ² (n + 1))
    (hd : d ∈ distanceSet B) (hm : distanceMultiplicity B d ≤ r) :
    ¬ UniqueMinimizer n := by
  intro hu
  have he := links_card_le_two_mul hm
  obtain ⟨A, ha, ho, hs⟩ := obtain_optimal hb hk hd he
  have hlarge := large hb ha ho hs hj hu
  omega

end
end Erdos91RareHost

theorem OMA.solution : OMA.R_Erdos91_erdos_91_R3_H2_R1.H1 := by
  intro n r hr hj hhost
  obtain ⟨B, hb, hk, d, hd, hm⟩ := hhost
  exact Erdos91RareHost.rare_host_not_unique hb hr hk hj hd hm
