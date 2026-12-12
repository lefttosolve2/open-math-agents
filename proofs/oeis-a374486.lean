import OMAStatements.S_oeis_a374486
import Mathlib.Combinatorics.Enumerative.Partition.Basic
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Tactic.Ring
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Bounds.Basic
import Mathlib.Data.Nat.Nth
import Mathlib.Data.List.OfFn
import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic
import Mathlib.Data.Multiset.Sort
import Mathlib.Data.Set.Card
import Mathlib.Algebra.BigOperators.Fin

/-!
# Stable multiplicities of sums of positive squares

This proves Conjecture 4.1 of Benfield, Lippard and Roy for positive squares,
as proposed in Left to Solve statement PR 89420. `A374486.listed_no_oeis_fit`
and `A374486.listed_log_littleO_sqrt` also address the separate numerical
prediction in the OEIS entry. The statement was proposed by @romechenko.
-/

namespace A374486

def weight (s : Multiset ℕ) : ℕ := (s.map (fun b => b^2 - 1)).sum

def Full (j n : ℕ) := {s : Multiset ℕ // (∀ b ∈ s, 0 < b) ∧ s.card = j ∧ (s.map (fun b => b^2)).sum = n}

def Core (t : ℕ) := {s : Multiset ℕ // (∀ b ∈ s, 2 ≤ b) ∧ weight s = t}

noncomputable def multiplicity (j n : ℕ) : ℕ := Nat.card (Full j n)

noncomputable def shiftCount (t : ℕ) : ℕ := Nat.card (Core t)

open Filter in
noncomputable def stable (k : ℕ) : Prop := 0 < k ∧ ∀ᶠ j : ℕ in atTop, ∃ n, multiplicity j n = k

end A374486

namespace A374486

private def fullPartition {j n : ℕ} (s : Full j n) : Nat.Partition n where
  parts := s.1.map (fun b => b^2)
  parts_pos := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hi
    exact pow_pos (s.2.1 b hb) 2
  parts_sum := s.2.2.2

instance (j n : ℕ) : Finite (Full j n) := by
  apply Finite.of_injective (@fullPartition j n)
  intro x y h
  apply Subtype.ext
  have hm := congrArg (fun p : Nat.Partition n => p.parts) h
  exact Multiset.map_injective (fun a b hab => by simpa using congrArg Nat.sqrt hab) hm

private def corePartition {t : ℕ} (s : Core t) : Nat.Partition t where
  parts := s.1.map (fun b => b^2-1)
  parts_pos := by
    intro i hi
    obtain ⟨b, hb, rfl⟩ := Multiset.mem_map.mp hi
    have h := s.2.1 b hb
    have : 1 < b^2 := by nlinarith
    omega
  parts_sum := s.2.2

private theorem recoverCore {t : ℕ} (s : Core t) :
    (corePartition s).parts.map (fun w => Nat.sqrt (w+1)) = s.1 := by
  change (s.1.map (fun b => b^2-1)).map _ = s.1
  rw [Multiset.map_map]
  apply Eq.trans _ (Multiset.map_id s.1)
  apply Multiset.map_congr rfl
  intro b hb
  have h := s.property.1 b hb
  have hp : 1 ≤ b^2 := by nlinarith
  simp [Function.comp_apply,Nat.sub_add_cancel hp]

instance (t : ℕ) : Finite (Core t) := by
  apply Finite.of_injective (@corePartition t)
  intro x y h
  apply Subtype.ext
  rw [← recoverCore x, ← recoverCore y, h]

end A374486

namespace A374486
open Multiset

private theorem full_sum (s : Multiset ℕ) (h : ∀ b ∈ s, 0 < b) :
    (s.map (fun b => b^2)).sum = s.card + weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons a s ih =>
    have ha : 0 < a := h a (by simp)
    have hp : 0 < a^2 := by positivity
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    simp only [weight, Multiset.map_cons, Multiset.sum_cons] at *
    omega

private theorem core_card_le (s : Multiset ℕ) (h : ∀ b ∈ s, 2 ≤ b) :
    s.card ≤ weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [weight]
  | cons a s ih =>
    have ha : 2 ≤ a := h a (by simp)
    have hp : 2 ≤ a^2 := by nlinarith
    have hs := ih (fun x hx => h x (by simp [hx]))
    simp only [weight, Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons] at *
    omega

private def trim (s : Multiset ℕ) := s.filter (fun b => 2 ≤ b)
private def pad (j : ℕ) (s : Multiset ℕ) := s + replicate (j-s.card) 1

private theorem weight_trim (s : Multiset ℕ) : weight (trim s) = weight s := by
  induction s using Multiset.induction_on with
  | empty => simp [trim, weight]
  | cons a s ih =>
    by_cases h : 2 ≤ a
    · simpa [trim, weight, Multiset.filter_cons_of_pos _ h] using ih
    · have hz : a^2-1 = 0 := by interval_cases a <;> simp_all
      simpa [trim, weight, Multiset.filter_cons_of_neg _ h, hz] using ih

private theorem pad_trim (s : Multiset ℕ) (h : ∀ b ∈ s, 0 < b) :
    pad s.card (trim s) = s := by
  let ones := s.filter (fun b => ¬ 2 ≤ b)
  have split : trim s + ones = s := Multiset.filter_add_not _ _
  have hcard : (trim s).card + ones.card = s.card := by
    simpa using congrArg Multiset.card split
  have hone : ones = replicate ones.card 1 := Multiset.eq_replicate_card.mpr (by
    intro b hb
    obtain ⟨hs, hn⟩ := Multiset.mem_filter.mp hb
    have := h b hs
    omega)
  rw [pad, show s.card-(trim s).card=ones.card by omega, ← hone]
  exact split

private theorem trim_pad (j : ℕ) (s : Multiset ℕ) (h : ∀ b ∈ s, 2 ≤ b) :
    trim (pad j s) = s := by
  rw [trim, pad, Multiset.filter_add, Multiset.filter_eq_self.mpr h]
  simp [Multiset.mem_replicate]

private def toCore {j t : ℕ} (x : Full j (j+t)) : Core t :=
  ⟨trim x.1, fun _ hb => (Multiset.mem_filter.mp hb).2, by
    have h := full_sum x.1 x.2.1
    rw [x.2.2.2, x.2.2.1] at h
    rw [weight_trim]
    omega⟩

private def toFull {j t : ℕ} (h : t ≤ j) (x : Core t) : Full j (j+t) := by
  have hc := core_card_le x.1 x.2.1
  rw [x.2.2] at hc
  have positive : ∀ b ∈ pad j x.1, 0 < b := by
    intro b hb
    rcases Multiset.mem_add.mp hb with hs | hs
    · have := x.2.1 b hs
      omega
    · obtain rfl := Multiset.eq_of_mem_replicate hs
      decide
  have card : (pad j x.1).card = j := by simp [pad]; omega
  refine ⟨pad j x.1, positive, card, ?_⟩
  rw [full_sum _ positive, card]
  suffices h' : weight (pad j x.1) = weight x.1 by rw [h', x.2.2]
  simp [weight, pad]

/-- Delete every one from a representation and recover it by padding the nonunit roots. -/
def paddingEquiv {j t : ℕ} (h : t ≤ j) : Full j (j+t) ≃ Core t where
  toFun := toCore
  invFun := toFull h
  left_inv x := by
    apply Subtype.ext
    change pad j (trim x.1) = x.1
    exact (congrArg (fun m => pad m (trim x.1)) x.2.2.1.symm).trans (pad_trim x.1 x.2.1)
  right_inv x := by
    apply Subtype.ext
    exact trim_pad j x.1 x.2.1

theorem pad_eq {j t : ℕ} (h : t ≤ j) : multiplicity j (j+t) = shiftCount t :=
  Nat.card_congr (paddingEquiv h)

theorem low_zero {j n : ℕ} (h : n < j) : multiplicity j n = 0 := by
  have : IsEmpty (Full j n) := ⟨fun x => by
    have hs := full_sum x.1 x.2.1
    rw [x.2.2.2, x.2.2.1] at hs
    omega⟩
  exact Nat.card_of_isEmpty

end A374486

/-!
Uniform localization of bounded four-square excess multiplicities. For a fixed number of
copies of 2, Lagrange's theorem supplies eight positive odd bases contributing any remaining
multiple of eight to the excess. Counts of the base 2 distinguish the witnesses.
-/

namespace A374486

/-- Two positive odd bases whose squares sum to eight times a square plus two. -/
private def oddPair : ℕ → Multiset ℕ
  | 0 => 1 ::ₘ 1 ::ₘ 0
  | n+1 => (2*n+1) ::ₘ (2*n+3) ::ₘ 0

private lemma oddPair_card (a : ℕ) : (oddPair a).card = 2 := by
  cases a <;> simp [oddPair]

private lemma oddPair_pos (a b : ℕ) (hb : b ∈ oddPair a) : 0 < b := by
  cases a <;> simp [oddPair] at hb <;> omega

private lemma oddPair_twos (a : ℕ) : (oddPair a).count 2 = 0 := by
  cases a with
  | zero => decide
  | succ m =>
    simp [oddPair, show (2:ℕ) ≠ 2*m+1 by omega]

private lemma oddPair_sum (a : ℕ) :
    ((oddPair a).map (fun b => b^2)).sum = 8*a^2+2 := by
  cases a with
  | zero => decide
  | succ m => simp [oddPair]; ring

private lemma fourPairs (u : ℕ) : ∃ s : Multiset ℕ,
    (∀ b ∈ s, 0 < b) ∧ s.card = 8 ∧ (s.map (fun b => b^2)).sum = 8*u+8 ∧
    s.count 2 = 0 := by
  obtain ⟨a,b,c,d,h⟩ := Nat.sum_four_squares u
  refine ⟨oddPair a + oddPair b + oddPair c + oddPair d, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp only [Multiset.mem_add] at hx
    rcases hx with ((h | h) | h) | h <;> exact oddPair_pos _ _ h
  · simp [oddPair_card]
  · simp only [Multiset.map_add, Multiset.sum_add, oddPair_sum]
    omega
  · simp [oddPair_twos]

private lemma prescribed_twos (j t m : ℕ) (hlen : m+8 ≤ j)
    (hs : 3*m ≤ t) (hmod : 8*((t-3*m)/8) = t-3*m) :
    ∃ w : Full j (j+t), w.val.count 2 = m := by
  obtain ⟨s,hpos,hcard,hsum,hcnt⟩ := fourPairs ((t-3*m)/8)
  let w := s + Multiset.replicate m 2 + Multiset.replicate (j-(m+8)) 1
  have hw : (∀ b ∈ w, 0 < b) ∧ w.card = j ∧ (w.map (fun b => b^2)).sum = j+t := by
    constructor
    · intro b hb
      simp only [w, Multiset.mem_add] at hb
      rcases hb with (h | h) | h
      · exact hpos b h
      · have := Multiset.eq_of_mem_replicate h; omega
      · have := Multiset.eq_of_mem_replicate h; omega
    constructor
    · simp [w,hcard]; omega
    · simp [w,hsum]; omega
  refine ⟨⟨w,hw⟩, ?_⟩
  simp [w,hcnt,Multiset.count_replicate]

/-- Beyond these two explicit thresholds, no multiplicity at most k can occur. -/
theorem uniform_large_shift (k j t : ℕ) (hj : 8*k+15 ≤ j) (ht : 24*k+21 ≤ t) :
    k < multiplicity j (j+t) := by
  classical
  let r := (3*t)%8
  have h (i : Fin (k+1)) : ∃ w : Full j (j+t), w.val.count 2 = r+8*i.val := by
    have hi := i.isLt
    apply prescribed_twos
    all_goals dsimp [r]; omega
  choose f hf using h
  have hinj : Function.Injective f := by
    intro i l hfil
    have hh := congrArg (fun w : Full j (j+t) => w.val.count 2) hfil
    rw [hf i, hf l] at hh
    apply Fin.ext
    omega
  simpa [multiplicity] using Nat.card_le_card_of_injective f hinj

/-- A fixed bounded value of the shifted partition count can occur only at a bounded offset. -/
theorem shift_large (k t : ℕ) (ht : 24*k+21 ≤ t) : k < shiftCount t := by
  rw [← pad_eq (j := t) (t := t) le_rfl]
  exact uniform_large_shift k t t (by omega) ht

/-- At and beyond the threshold, every positive multiplicity fiber is a translate of a fixed
set of offsets. The assertion includes the empty fiber. -/
theorem full_fiber_iff {k j : ℕ} (hk : 0 < k) (hj : 24*k+21 ≤ j) (n : ℕ) :
    multiplicity j n = k ↔ ∃ t, shiftCount t = k ∧ n = j+t := by
  constructor
  · intro h
    have hmin : j ≤ n := by
      by_contra! hlt
      exact (Nat.ne_of_gt hk) (h.symm.trans (low_zero hlt))
    have heq : n = j+(n-j) := by omega
    rw [heq] at h
    have hsmall : n-j < 24*k+21 := by
      by_contra! hlarge
      have := uniform_large_shift k j (n-j) (by omega) hlarge
      omega
    exact ⟨n-j, (pad_eq (j := j) (by omega : n-j ≤ j)).symm.trans h, heq⟩
  · rintro ⟨t, h, rfl⟩
    have hsmall : t < 24*k+21 := by
      by_contra! hlarge
      have := shift_large k t hlarge
      omega
    exact (pad_eq (by omega : t ≤ j)).trans h

open Filter in
/-- The eventual multiplicities are exactly the positive values of the shifted count. -/
theorem stable_iff (k : ℕ) : stable k ↔ 0 < k ∧ ∃ t, shiftCount t = k := by
  constructor
  · rintro ⟨hk, h⟩
    obtain ⟨j₀, hj₀⟩ := eventually_atTop.mp h
    let j := max j₀ (24*k+21)
    obtain ⟨n, hn⟩ := hj₀ j (le_max_left _ _)
    obtain ⟨t, ht, _⟩ := (full_fiber_iff hk (le_max_right _ _) n).1 hn
    exact ⟨hk, t, ht⟩
  · rintro ⟨hk, t, ht⟩
    refine ⟨hk, eventually_atTop.mpr ⟨24*k+21, ?_⟩⟩
    intro j hj
    exact ⟨j+t, (full_fiber_iff hk hj _).2 ⟨t, ht, rfl⟩⟩

end A374486

namespace A374486

private def threeCount (t b : ℕ) : ℕ := (2*t)%3 + 3*b
private def twoCount (t a b : ℕ) : ℕ := (t - (15*a + 8*threeCount t b))/3

private def makeCore (t : ℕ) (ht : 6000 ≤ t) (p : Fin 192 × Fin (t/48+1)) : Core t := by
  let a : ℕ := p.1.val
  let b : ℕ := p.2.val
  let s := Multiset.replicate a 4 + Multiset.replicate (threeCount t b) 3 + Multiset.replicate (twoCount t a b) 2
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    simp only [s, Multiset.mem_add, Multiset.mem_replicate] at hi
    omega
  · have ha : a < 192 := p.1.isLt
    have hb : b < t/48 + 1 := p.2.isLt
    simp [weight,s,threeCount,twoCount]
    omega

private theorem makeCore_injective (t : ℕ) (ht : 6000 ≤ t) : Function.Injective (makeCore t ht) := by
  intro x y h
  have h4 := congrArg (fun s : Core t => s.1.count 4) h
  have h3 := congrArg (fun s : Core t => s.1.count 3) h
  simp [makeCore, Multiset.count_replicate, threeCount] at h4 h3
  apply Prod.ext <;> apply Fin.ext <;> omega

/-- The three allowed weights 3, 8 and 15 suffice to force super-unit linear growth. -/
theorem shiftCount_lower (t : ℕ) (ht : 6000 ≤ t) : 3*t ≤ shiftCount t := by
  have h := Nat.card_le_card_of_injective (makeCore t ht) (makeCore_injective t ht)
  change _ ≤ shiftCount t at h
  rw [Nat.card_prod] at h
  simp only [Nat.card_fin] at h
  omega

end A374486

namespace A374486

/-- A superlinear lower bound on all late offset counts forces infinitely many positive
multiplicities to appear and infinitely many to be absent. -/
theorem infinite_and_coinfinite_of_identification
    (characterize : ∀ k, stable k ↔ 0 < k ∧ ∃ t, shiftCount t = k) :
    {k : ℕ | stable k}.Infinite ∧ {k : ℕ | 0 < k ∧ ¬stable k}.Infinite := by
  classical
  constructor
  · apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro n
    have h := shiftCount_lower (n+6000) (by omega)
    exact ⟨shiftCount (n+6000), (characterize _).2 ⟨by omega, n+6000, rfl⟩, by omega⟩
  · apply Set.infinite_of_not_bddAbove
    rw [not_bddAbove_iff]
    intro n
    by_contra h
    let m := n+6001
    have hm : n < m ∧ 6000 ≤ m := by dsimp [m]; omega
    have hex (i : Fin (2*m)) : ∃ t, shiftCount t = m+i.val+1 := by
      have hp : 0 < m+i.val+1 := by omega
      have hs : stable (m+i.val+1) := by
        by_contra hn
        exact h ⟨m+i.val+1, ⟨hp, hn⟩, by omega⟩
      exact ((characterize _).1 hs).2
    let pre (i : Fin (2*m)) : ℕ := Classical.choose (hex i)
    have spec (i : Fin (2*m)) : shiftCount (pre i) = m+i.val+1 := Classical.choose_spec (hex i)
    have bound (i : Fin (2*m)) : pre i < m+1 := by
      by_cases hi : 6000 ≤ pre i
      · have hq := shiftCount_lower (pre i) hi
        have hs := spec i
        have := i.isLt
        omega
      · omega
    let f (i : Fin (2*m)) : Fin (m+1) := ⟨pre i, bound i⟩
    have hinj : Function.Injective f := by
      intro x y he
      have hh : pre x = pre y := congrArg Fin.val he
      have hx := spec x
      have hy := spec y
      rw [hh] at hx
      exact Fin.ext (by omega)
    have hc := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_fin] at hc
    omega

end A374486

namespace A374486

/-- OEIS A374486 and Benfield–Lippard–Roy, Conjecture 4.1. Both the square
multiplicities attained at every sufficiently large number of terms and the positive
multiplicities outside that set are infinite. -/
theorem infinite_and_coinfinite :
    {k : ℕ | stable k}.Infinite ∧ {k : ℕ | 0 < k ∧ ¬stable k}.Infinite :=
  infinite_and_coinfinite_of_identification stable_iff

end A374486

namespace A374486

private def allTwos (n : ℕ) : Core (15*n) := by
  refine ⟨Multiset.replicate (5*n) 2, ?_, ?_⟩
  · intro b hb
    exact le_of_eq (Multiset.eq_of_mem_replicate hb).symm
  · simp [weight]; omega

private def addFour (n : ℕ) (s : Core (15*n)) : Core (15*(n+1)) := by
  refine ⟨4 ::ₘ s.val, ?_, ?_⟩
  · intro b hb
    rcases Multiset.mem_cons.mp hb with rfl | h
    · decide
    · exact s.property.1 b h
  · have hw := s.property.2
    simp only [weight, Multiset.map_cons, Multiset.sum_cons]
    change 15 + weight s.val = _
    omega

end A374486

namespace A374486
open Multiset

private def large (B : ℕ) (s : Multiset ℕ) := s.filter (LT.lt B)

private def unpack {B t : ℕ} (f : Fin B → Fin (t+1)) : Multiset ℕ :=
  large B (↑(List.ofFn (fun i => (f i : ℕ))) : Multiset ℕ)

end A374486

open Filter Asymptotics
open scoped Topology

namespace A374486

end A374486

namespace A374486
open Filter Asymptotics

/-- OEIS numbers its values from one. Set the unused zeroth term equal to the first. -/
noncomputable def listed (n : ℕ) := Nat.nth stable (n-1)

end A374486

namespace A374486
open Filter Asymptotics

end A374486

open OMA.S_oeis_a374486

namespace A374486PR89420

private abbrev TupleRep (j n : ℕ) :=
  {a : Fin j → ℕ // Monotone a ∧ (∀ i, 0 < a i) ∧ (∑ i, a i ^ 2) = n}

private theorem sum_as_multiset {j : ℕ} (a : Fin j → ℕ) :
    ((List.ofFn a : Multiset ℕ).map (fun b => b^2)).sum = ∑ i, a i ^ 2 := by
  simp [List.map_ofFn, List.sum_ofFn,Function.comp_def]

private def toFull {j n : ℕ} (a : TupleRep j n) : A374486.Full j n := by
  refine ⟨(List.ofFn a.1 : Multiset ℕ), ?_, by simp, (sum_as_multiset a.1).trans a.2.2.2⟩
  intro b hb
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp (Multiset.mem_coe.mp hb)
  exact a.2.2.1 i

private def indices (l : List ℕ) {j : ℕ} (h : l.length = j) (i : Fin j) := l.get (i.cast h.symm)

private theorem ofFn_indices (l : List ℕ) {j : ℕ} (h : l.length = j) :
    List.ofFn (indices l h) = l := by
  cases h
  exact List.ofFn_get l

private theorem toFull_bijective (j n : ℕ) : Function.Bijective (@toFull j n) := by
  constructor
  · intro a b h
    apply Subtype.ext
    apply List.ofFn_injective
    have hp := Multiset.coe_eq_coe.mp (congrArg Subtype.val h)
    exact hp.eq_of_sortedLE (List.sortedLE_ofFn_iff.mpr a.2.1) (List.sortedLE_ofFn_iff.mpr b.2.1)
  · intro s
    let l := s.1.sort (· ≤ ·)
    have hl : l.length = j := (Multiset.length_sort (· ≤ ·)).trans s.2.2.1
    let a := indices l hl
    have hlist : List.ofFn a = l := ofFn_indices l hl
    have hm : (List.ofFn a : Multiset ℕ) = s.1 := by rw [hlist]; exact Multiset.sort_eq _ _
    have hmono : Monotone a := by
      apply List.sortedLE_ofFn_iff.mp
      rw [hlist]
      exact List.sortedLE_iff_pairwise.mpr (Multiset.pairwise_sort _ _)
    have hpos (i : Fin j) : 0 < a i := by
      apply s.2.1
      rw [← hm]
      exact Multiset.mem_coe.mpr (List.mem_ofFn.mpr ⟨i,rfl⟩)
    have hsum : (∑ i, a i^2) = n := by
      rw [← sum_as_multiset, hm]
      exact s.2.2.2
    exact ⟨⟨a,hmono,hpos,hsum⟩,Subtype.ext hm⟩

theorem partitionCount_eq (j n : ℕ) : squarePartitionCount j n = A374486.multiplicity j n := by
  unfold squarePartitionCount A374486.multiplicity
  rw [← Nat.card_coe_set_eq]
  exact Nat.card_congr (Equiv.ofBijective toFull (toFull_bijective j n))

theorem stable_iff_original (k : ℕ) : A374486.stable k ↔ 0 < k ∧ EventuallyExists k := by
  constructor
  · rintro ⟨hk,h⟩
    obtain ⟨J,hJ⟩ := Filter.eventually_atTop.mp h
    refine ⟨hk,J+1,?_⟩
    intro j hj
    obtain ⟨n,hn⟩ := hJ j (by omega)
    refine ⟨n,?_,(partitionCount_eq j n).trans hn⟩
    by_contra hz
    have : n < j := by omega
    have := A374486.low_zero this
    omega
  · rintro ⟨hk,J,hJ⟩
    refine ⟨hk, Filter.eventually_atTop.mpr ⟨J,?_⟩⟩
    intro j hj
    obtain ⟨n,_,hn⟩ := hJ j hj
    exact ⟨n,(partitionCount_eq j n).symm.trans hn⟩

/-- A proof of the proposed statement in pull request 89420. -/
theorem main :
    Set.Infinite {k : ℕ | 0 < k ∧ EventuallyExists k} ∧
    Set.Infinite {k : ℕ | 0 < k ∧ ¬EventuallyExists k} := by
  have h := A374486.infinite_and_coinfinite
  have h₁ : {k : ℕ | 0 < k ∧ EventuallyExists k} = {k : ℕ | A374486.stable k} := by
    ext k; exact (stable_iff_original k).symm
  have h₂ : {k : ℕ | 0 < k ∧ ¬EventuallyExists k} = {k : ℕ | 0 < k ∧ ¬A374486.stable k} := by
    ext k
    simp only [Set.mem_ofPred_eq,stable_iff_original]
    tauto
  rwa [h₁,h₂]

end A374486PR89420
namespace A374486PR89420

end A374486PR89420


theorem OMA.solution : type_of% @OMA.S_oeis_a374486.main :=
  A374486PR89420.main
