import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1

/-!
Credit: @AlexZander-666
License: Apache-2.0

The degree and cut identities follow the merged reductions of the
black-and-white cycle conjecture.

For bipartite cubic graphs, a spanning two-factor gives a positive
integer flow with values one and two. Every edge outside a two-edge
cut is removable. A minimum side of a two-edge cut has no internal
edge belonging to any two-edge cut.
-/

namespace BWC_Bipartite

open Finset
open OMA.S_opg_black_and_white_cycle_conjecture
open scoped BigOperators

variable {V E : Type}
variable [DecidableEq V] [DecidableEq E]

private def bit (p : Prop) [Decidable p] : ℤ :=
  if p then 1 else 0

private def cnt (s t : E → V) (a : E) (v : V) : ℤ :=
  bit (s a = v) + bit (t a = v)

private def inc (s t : E → V) (a : E) (v : V) : ℤ :=
  bit (s a = v) - bit (t a = v)

private def cut (s t : E → V) (D : Finset E)
    (S : Finset V) : Finset E :=
  D.filter fun a => ¬ (s a ∈ S ↔ t a ∈ S)

private def inside (s t : E → V) (D : Finset E)
    (S : Finset V) : Finset E :=
  D.filter fun a => s a ∈ S ∧ t a ∈ S

private def cb (s t : E → V) (a : E)
    (S : Finset V) : ℤ :=
  bit (¬ (s a ∈ S ↔ t a ∈ S))

private def cs (s t : E → V) (a : E)
    (S : Finset V) : ℤ :=
  bit (s a ∈ S) - bit (t a ∈ S)

private theorem cut_eq_bool (s t : E → V)
    (D : Finset E) (S : Finset V) :
    cut s t D S =
      D.filter
        (fun a => decide (s a ∈ S) != decide (t a ∈ S)) := by
  ext a
  by_cases hs : s a ∈ S <;>
    by_cases ht : t a ∈ S <;>
    simp [cut, hs, ht]

private theorem cardZ_filter {α : Type}
    (D : Finset α) (p : α → Prop) [DecidablePred p] :
    ((D.filter p).card : ℤ) =
      ∑ a ∈ D, bit (p a) := by
  rw [Finset.card_filter]
  push_cast <;>
    first
    | rfl
    | apply Finset.sum_congr rfl
      intro a ha
      by_cases h : p a <;> simp [bit, h]

private theorem degNat (s t : E → V)
    (D : Finset E) (v : V) :
    degIn s t D v =
      ∑ a ∈ D,
        ((if s a = v then 1 else 0) +
         (if t a = v then 1 else 0)) := by
  simp only [degIn, Finset.sum_add_distrib,
    Finset.card_filter]

private theorem degZ (s t : E → V)
    (D : Finset E) (v : V) :
    (degIn s t D v : ℤ) =
      ∑ a ∈ D, cnt s t a v := by
  rw [degNat]
  push_cast <;>
    first
    | rfl
    | apply Finset.sum_congr rfl
      intro a ha
      by_cases hs : s a = v <;>
        by_cases ht : t a = v <;>
        simp [cnt, bit, hs, ht]

private theorem cutZ (s t : E → V)
    (D : Finset E) (S : Finset V) :
    ((cut s t D S).card : ℤ) =
      ∑ a ∈ D, cb s t a S := by
  exact cardZ_filter D
    (fun a => ¬ (s a ∈ S ↔ t a ∈ S))

private theorem filterMem {α : Type}
    [DecidableEq α] {F D : Finset α} (h : F ⊆ D) :
    D.filter (fun a => a ∈ F) = F := by
  ext a
  simp only [Finset.mem_filter]
  exact ⟨fun ha => ha.2, fun ha => ⟨h ha, ha⟩⟩

private theorem sumMask {α : Type}
    [DecidableEq α] {F D : Finset α}
    (h : F ⊆ D) (f : α → ℤ) :
    (∑ a ∈ D, if a ∈ F then f a else 0) =
      ∑ a ∈ F, f a := by
  rw [← Finset.sum_filter, filterMem h]

private theorem degFull [Fintype E]
    (s t : E → V) (A : Finset E) (v : V) :
    (degIn s t A v : ℤ) =
      ∑ a : E, if a ∈ A then cnt s t a v else 0 := by
  rw [degZ, sumMask (Finset.subset_univ A)]

private theorem sumBit (S : Finset V) (x : V) :
    (∑ v ∈ S, bit (x = v)) = bit (x ∈ S) := by
  by_cases h : x ∈ S
  · rw [show bit (x ∈ S) = 1 by simp [bit, h]]
    rw [Finset.sum_eq_single x]
    · simp [bit]
    · intro v hv hne
      simp [bit, Ne.symm hne]
    · intro hn
      exact (hn h).elim
  · rw [show bit (x ∈ S) = 0 by simp [bit, h]]
    apply Finset.sum_eq_zero
    intro v hv
    have hn : x ≠ v := fun he => h (he ▸ hv)
    simp [bit, hn]

private theorem sumDegree (s t : E → V)
    (D : Finset E) (S : Finset V) :
    (∑ v ∈ S, (degIn s t D v : ℤ)) =
      ((cut s t D S).card : ℤ) +
        2 * ((inside s t D S).card : ℤ) := by
  calc
    _ = ∑ a ∈ D, ∑ v ∈ S, cnt s t a v := by
      simp_rw [degZ]
      exact Finset.sum_comm
    _ = ∑ a ∈ D,
        (bit (s a ∈ S) + bit (t a ∈ S)) := by
      apply Finset.sum_congr rfl
      intro a ha
      simp only [cnt, Finset.sum_add_distrib, sumBit]
    _ = _ := by
      rw [cutZ, inside, cardZ_filter,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro a ha
      by_cases hs : s a ∈ S <;>
        by_cases ht : t a ∈ S <;>
        norm_num [cb, bit, hs, ht]

private theorem sumEven {α : Type} [DecidableEq α]
    (D : Finset α) (f : α → ℤ)
    (h : ∀ a ∈ D, ∃ k : ℤ, f a = 2 * k) :
    ∃ k : ℤ, (∑ a ∈ D, f a) = 2 * k := by
  revert h
  induction D using Finset.induction_on with
  | empty =>
      intro h
      exact ⟨0, by simp⟩
  | @insert a D ha ih =>
      intro h
      obtain ⟨k, hk⟩ :=
        h a (Finset.mem_insert_self a D)
      obtain ⟨l, hl⟩ :=
        ih (fun b hb =>
          h b (Finset.mem_insert_of_mem hb))
      refine ⟨k + l, ?_⟩
      rw [Finset.sum_insert ha, hk, hl] <;> ring

private theorem evenCut (s t : E → V)
    (D : Finset E) (S : Finset V)
    (h : ∀ v, Even (degIn s t D v)) :
    Even (cut s t D S).card := by
  obtain ⟨k, hk⟩ :=
    sumEven S (fun v => (degIn s t D v : ℤ))
      (fun v hv => by
        obtain ⟨l, hl⟩ := h v
        exact ⟨(l : ℤ), by omega⟩)
  rw [sumDegree] at hk
  refine ⟨(cut s t D S).card / 2, ?_⟩
  omega

private theorem degreeMono (s t : E → V)
    {A D : Finset E} (h : A ⊆ D) (v : V) :
    degIn s t A v ≤ degIn s t D v := by
  unfold degIn
  exact Nat.add_le_add
    (Finset.card_le_card
      (Finset.filter_subset_filter _ h))
    (Finset.card_le_card
      (Finset.filter_subset_filter _ h))

private theorem cutMono (s t : E → V)
    {A D : Finset E} (h : A ⊆ D) (S : Finset V) :
    cut s t A S ⊆ cut s t D S := by
  exact Finset.filter_subset_filter _ h

private theorem compatible_of_zero
    (s t : E → V) (A : Finset E) (S : Finset V)
    (hz : (cut s t A S).card = 0) :
    ∀ a ∈ A, s a ∈ S ↔ t a ∈ S := by
  intro a ha
  by_contra hn
  have hm : a ∈ cut s t A S :=
    Finset.mem_filter.mpr ⟨ha, hn⟩
  have hp := Finset.card_pos.mpr ⟨a, hm⟩
  omega

private theorem noOneCut [Fintype E]
    (s t : E → V) (A : Finset E)
    (he : ∀ v, Even (degIn s t A v))
    (hc : ∀ S : Finset V,
      (∀ a ∈ A, s a ∈ S ↔ t a ∈ S) →
      Even (cut s t Finset.univ S).card) :
    ∀ S : Finset V, (cut s t Finset.univ S).card ≠ 1 := by
  intro S h
  have hb := Finset.card_le_card
    (cutMono s t (Finset.subset_univ A) S)
  have hzero : (cut s t A S).card = 0 := by
    obtain ⟨k, hk⟩ := evenCut s t A S he
    omega
  obtain ⟨k, hk⟩ :=
    hc S (compatible_of_zero s t A S hzero)
  omega

private theorem factorDegree [Fintype E]
    (s t : E → V) (A : Finset E)
    (hloop : ∀ a, s a ≠ t a)
    (h3 : ∀ v, degIn s t Finset.univ v = 3)
    (he : ∀ v, Even (degIn s t A v))
    (hc : ∀ S : Finset V,
      (∀ a ∈ A, s a ∈ S ↔ t a ∈ S) →
      Even (cut s t Finset.univ S).card) :
    ∀ v, degIn s t A v = 2 := by
  intro v
  have hb := degreeMono s t (Finset.subset_univ A) v
  rw [h3 v] at hb
  by_contra hn
  have h0 : degIn s t A v = 0 := by
    obtain ⟨k, hk⟩ := he v
    omega
  have hz : (cut s t A {v}).card = 0 := by
    have hd := sumDegree s t A {v}
    simp only [Finset.sum_singleton, h0,
      Nat.cast_zero] at hd
    omega
  have hodd := hc {v}
    (compatible_of_zero s t A {v} hz)
  have hi : inside s t (Finset.univ : Finset E) {v} = ∅ := by
    ext a
    constructor
    · intro ha
      have hh := (Finset.mem_filter.mp ha).2
      have hs : s a = v := by simpa using hh.1
      have ht : t a = v := by simpa using hh.2
      exact (hloop a (hs.trans ht.symm)).elim
    · intro ha
      simpa using ha
  have hd := sumDegree s t (Finset.univ : Finset E) {v}
  simp [h3 v, hi] at hd
  obtain ⟨k, hk⟩ := hodd
  omega

private def bal (s t : E → V) (w : E → ℤ)
    (D : Finset E) (v : V) : ℤ :=
  ∑ a ∈ D, w a * inc s t a v

private theorem balInsert (s t : E → V) (w : E → ℤ)
    {D : Finset E} {a : E} (h : a ∉ D) (v : V) :
    bal s t w (insert a D) v =
      w a * inc s t a v + bal s t w D v := by
  simp only [bal, Finset.sum_insert h]

private theorem balAugment (s t : E → V)
    (w : E → ℤ) {F D : Finset E} (h : F ⊆ D)
    (v : V) :
    bal s t (fun a => w a + if a ∈ F then 1 else 0) D v =
      bal s t w D v + bal s t (fun _ => 1) F v := by
  simp only [bal, one_mul]
  rw [← sumMask h (fun a => inc s t a v),
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro a ha
  by_cases hf : a ∈ F <;> simp [hf] <;> ring

private theorem sumBalance (s t : E → V)
    (w : E → ℤ) (D : Finset E) (S : Finset V) :
    (∑ v ∈ S, bal s t w D v) =
      ∑ a ∈ D, w a * cs s t a S := by
  simp only [bal]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  rw [← Finset.mul_sum]
  unfold inc cs
  rw [Finset.sum_sub_distrib, sumBit, sumBit]

private def outEdges (s t : E → V) (D : Finset E)
    (S : Finset V) : Finset E :=
  D.filter fun a => s a ∈ S ∧ t a ∉ S

private def inEdges (s t : E → V) (D : Finset E)
    (S : Finset V) : Finset E :=
  D.filter fun a => s a ∉ S ∧ t a ∈ S

private theorem cutUnion (s t : E → V)
    (D : Finset E) (S : Finset V) :
    cut s t D S =
      outEdges s t D S ∪ inEdges s t D S := by
  ext a
  by_cases hs : s a ∈ S <;>
    by_cases ht : t a ∈ S <;>
    simp [cut, outEdges, inEdges, hs, ht]

private theorem outInDisjoint (s t : E → V)
    (D : Finset E) (S : Finset V) :
    Disjoint (outEdges s t D S) (inEdges s t D S) := by
  rw [Finset.disjoint_left]
  intro a ha hb
  exact (Finset.mem_filter.mp hb).2.1
    (Finset.mem_filter.mp ha).2.1

private theorem cutFlow (s t : E → V)
    (w : E → ℤ) (D : Finset E)
    (hb : ∀ v, bal s t w D v = 0) (S : Finset V) :
    (∑ a ∈ outEdges s t D S, w a) =
      ∑ a ∈ inEdges s t D S, w a := by
  have h0 : (∑ a ∈ D, w a * cs s t a S) = 0 := by
    rw [← sumBalance]
    simp [hb]
  have hh :
      (∑ a ∈ D, w a * cs s t a S) =
        (∑ a ∈ outEdges s t D S, w a) -
        (∑ a ∈ inEdges s t D S, w a) := by
    rw [outEdges, inEdges, Finset.sum_filter,
      Finset.sum_filter, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hs : s a ∈ S <;>
      by_cases ht : t a ∈ S <;>
      simp [cs, bit, hs, ht] <;> ring
  omega

private theorem sumWeightLower {α : Type}
    (D : Finset α) (w : α → ℤ)
    (h : ∀ a ∈ D, 1 ≤ w a) :
    (D.card : ℤ) ≤ ∑ a ∈ D, w a := by
  calc
    _ = ∑ a ∈ D, (1 : ℤ) := by simp
    _ ≤ _ := Finset.sum_le_sum h

private def pathProperty (s t : E → V)
    (D : Finset E) (u : V) (R : Finset V) : Prop :=
  u ∈ R ∧
    ∀ x ∈ R, ∃ F ⊆ D,
      (∀ a ∈ F, s a ∈ R ∧ t a ∈ R) ∧
      ∀ v,
        bal s t (fun _ => 1) F v =
          bit (u = v) - bit (x = v)

set_option maxHeartbeats 800000 in
private theorem pathOfCuts [Fintype V]
    (s t : E → V) (D : Finset E) (u x : V)
    (hsep : ∀ S : Finset V, u ∈ S → x ∉ S →
      ∃ a ∈ D, s a ∈ S ∧ t a ∉ S) :
    ∃ F ⊆ D, ∀ v,
      bal s t (fun _ => 1) F v =
        bit (u = v) - bit (x = v) := by
  classical
  let R : Finset V :=
    Finset.univ.filter fun y =>
      ∃ S : Finset V, pathProperty s t D u S ∧ y ∈ S
  have hR : ∀ y, y ∈ R ↔
      ∃ S : Finset V, pathProperty s t D u S ∧ y ∈ S := by
    intro y
    simp [R]
  have hu : u ∈ R := by
    apply (hR u).mpr
    refine ⟨{u}, ?_, by simp⟩
    refine ⟨by simp, ?_⟩
    intro y hy
    have hy' : y = u := by simpa using hy
    subst y
    refine ⟨∅, Finset.empty_subset _, ?_, ?_⟩
    · simp
    · intro v
      simp [bal]
  have hclosed : ∀ a ∈ D, s a ∈ R → t a ∈ R := by
    intro a ha hs
    by_contra ht
    obtain ⟨S, hS, hsS⟩ := (hR (s a)).mp hs
    have htS : t a ∉ S := fun h =>
      ht ((hR (t a)).mpr ⟨S, hS, h⟩)
    apply ht
    apply (hR (t a)).mpr
    refine ⟨insert (t a) S, ?_, by simp⟩
    refine ⟨Finset.mem_insert_of_mem hS.1, ?_⟩
    intro y hy
    rcases Finset.mem_insert.mp hy with rfl | hy
    · obtain ⟨F, hF, hends, hbal⟩ := hS.2 (s a) hsS
      have haF : a ∉ F :=
        fun h => htS (hends a h).2
      refine ⟨insert a F, ?_, ?_, ?_⟩
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ha
        · exact hF hb
      · intro b hb
        rcases Finset.mem_insert.mp hb with rfl | hb
        · exact ⟨Finset.mem_insert_of_mem hsS,
            Finset.mem_insert_self _ _⟩
        · exact ⟨Finset.mem_insert_of_mem (hends b hb).1,
            Finset.mem_insert_of_mem (hends b hb).2⟩
      · intro v
        rw [balInsert s t (fun _ => 1) haF v, hbal v]
        simp only [one_mul, inc]
        ring
    · obtain ⟨F, hF, hends, hbal⟩ := hS.2 y hy
      refine ⟨F, hF, ?_, hbal⟩
      intro b hb
      exact ⟨Finset.mem_insert_of_mem (hends b hb).1,
        Finset.mem_insert_of_mem (hends b hb).2⟩
  have hx : x ∈ R := by
    by_contra hn
    obtain ⟨a, ha, hs, ht⟩ := hsep R hu hn
    exact ht (hclosed a ha hs)
  obtain ⟨S, hS, hxS⟩ := (hR x).mp hx
  obtain ⟨F, hF, hends, hbal⟩ := hS.2 x hxS
  exact ⟨F, hF, hbal⟩

private def os (s t : E → V) (χ : V → Bool)
    (A : Finset E) (a : E) : V :=
  if χ (s a) = decide (a ∈ A) then t a else s a

private def ot (s t : E → V) (χ : V → Bool)
    (A : Finset E) (a : E) : V :=
  if χ (s a) = decide (a ∈ A) then s a else t a

private def side (χ : V → Bool) (v : V) : ℤ :=
  if χ v = true then -1 else 1

private def flip (A : Finset E) (a : E) : ℤ :=
  if a ∈ A then 1 else -1

private def weight (A : Finset E) (a : E) : ℤ :=
  if a ∈ A then 1 else 2

private theorem weightBounds (A : Finset E) (a : E) :
    1 ≤ weight A a ∧ weight A a ≤ 2 := by
  by_cases h : a ∈ A <;> simp [weight, h]

private theorem degOrient
    (s t : E → V) (χ : V → Bool) (A D : Finset E)
    (v : V) :
    degIn (os s t χ A) (ot s t χ A) D v =
      degIn s t D v := by
  have h :
      (degIn (os s t χ A) (ot s t χ A) D v : ℤ) =
        (degIn s t D v : ℤ) := by
    rw [degZ, degZ]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hh : χ (s a) = decide (a ∈ A) <;>
      simp [cnt, os, ot, hh] <;> ring
  omega

private theorem cutOrient
    (s t : E → V) (χ : V → Bool) (A D : Finset E)
    (S : Finset V) :
    cut (os s t χ A) (ot s t χ A) D S =
      cut s t D S := by
  apply Finset.ext
  intro a
  have hEnds :
      (os s t χ A a ∈ S ↔ ot s t χ A a ∈ S) ↔
        (s a ∈ S ↔ t a ∈ S) := by
    by_cases h : χ (s a) = decide (a ∈ A)
    · have hp : os s t χ A a = t a := by
        change
          (if χ (s a) = decide (a ∈ A)
            then t a else s a) = t a
        exact if_pos h
      have hq : ot s t χ A a = s a := by
        change
          (if χ (s a) = decide (a ∈ A)
            then s a else t a) = s a
        exact if_pos h
      constructor
      · intro hh
        rw [hp, hq] at hh
        exact hh.symm
      · intro hh
        rw [hp, hq]
        exact hh.symm
    · have hp : os s t χ A a = s a := by
        change
          (if χ (s a) = decide (a ∈ A)
            then t a else s a) = s a
        exact if_neg h
      have hq : ot s t χ A a = t a := by
        change
          (if χ (s a) = decide (a ∈ A)
            then s a else t a) = t a
        exact if_neg h
      rw [hp, hq]
  unfold cut
  constructor
  · intro ha
    have hm :
        a ∈ D ∧
          ¬ (os s t χ A a ∈ S ↔ ot s t χ A a ∈ S) :=
      Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨hm.1, ?_⟩
    intro hh
    exact hm.2 (hEnds.mpr hh)
  · intro ha
    have hm : a ∈ D ∧ ¬ (s a ∈ S ↔ t a ∈ S) :=
      Finset.mem_filter.mp ha
    apply Finset.mem_filter.mpr
    refine ⟨hm.1, ?_⟩
    intro hh
    exact hm.2 (hEnds.mp hh)

set_option maxHeartbeats 800000 in
private theorem incOrient
    (s t : E → V) (χ : V → Bool) (A : Finset E)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (a : E) (v : V) :
    inc (os s t χ A) (ot s t χ A) a v =
      side χ v * flip A a * cnt s t a v := by
  have hc := hχ a
  by_cases hs : s a = v <;>
    by_cases ht : t a = v <;>
    by_cases hA : a ∈ A <;>
    cases hcs : χ (s a) <;>
    cases hct : χ (t a) <;>
    simp_all [inc, cnt, bit, os, ot, side, flip]

private theorem baseBalance [Fintype E]
    (s t : E → V) (χ : V → Bool) (A : Finset E)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (h3 : ∀ v, degIn s t Finset.univ v = 3)
    (hA : ∀ v, degIn s t A v = 2) :
    ∀ v,
      bal (os s t χ A) (ot s t χ A)
        (weight A) Finset.univ v = 0 := by
  intro v
  unfold bal
  calc
    _ = ∑ a : E,
        side χ v *
          (3 * (if a ∈ A then cnt s t a v else 0) -
            2 * cnt s t a v) := by
      apply Finset.sum_congr rfl
      intro a ha
      rw [incOrient s t χ A hχ a v]
      by_cases h : a ∈ A
      · simp only [weight, flip, if_pos h] <;> ring
      · simp only [weight, flip, if_neg h] <;> ring
    _ = side χ v *
        (3 * (degIn s t A v : ℤ) -
          2 * (degIn s t Finset.univ v : ℤ)) := by
      simp only [← Finset.mul_sum,
        Finset.sum_sub_distrib, ← degFull, ← degZ]
    _ = 0 := by
      rw [hA v, h3 v]
      norm_num

set_option maxHeartbeats 800000 in
private theorem toggleDegree [Fintype E]
    (s t : E → V) (χ : V → Bool) (A C : Finset E)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (hA : ∀ v, degIn s t A v = 2)
    (hC : ∀ v, bal (os s t χ A) (ot s t χ A)
        (fun _ => 1) C v = 0) :
    ∀ v, degIn s t ((A \ C) ∪ (C \ A)) v = 2 := by
  intro v
  let B : Finset E := (A \ C) ∪ (C \ A)
  have hterm : ∀ a ∈ (Finset.univ : Finset E),
      (if a ∈ B then cnt s t a v else 0) -
        (if a ∈ A then cnt s t a v else 0) =
      -side χ v *
        (if a ∈ C then
          inc (os s t χ A) (ot s t χ A) a v else 0) := by
    intro a ha
    rw [incOrient s t χ A hχ a v]
    by_cases h1 : a ∈ A <;>
      by_cases h2 : a ∈ C <;>
      cases hv : χ v <;>
      simp [B, side, flip, h1, h2, hv] <;> ring
  have hh := Finset.sum_congr rfl hterm
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum,
    ← degFull] at hh
  rw [sumMask (Finset.subset_univ C)] at hh
  have hc :
      (∑ a ∈ C, inc (os s t χ A) (ot s t χ A) a v) = 0 := by
    simpa [bal] using hC v
  rw [hc, mul_zero, hA v] at hh
  change degIn s t B v = 2
  omega

set_option maxHeartbeats 800000 in
private theorem factorToggle [Fintype V] [Fintype E]
    (s t : E → V) (χ : V → Bool) (A : Finset E)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (h3 : ∀ v, degIn s t Finset.univ v = 3)
    (hA : ∀ v, degIn s t A v = 2)
    (e : E) :
    ∃ B : Finset E,
      (∀ v, degIn s t B v = 2) ∧
      (e ∈ B ↔ e ∉ A) := by
  let p := os s t χ A
  let q := ot s t χ A
  let w := weight A
  let D : Finset E := Finset.univ.erase e
  have hbal : ∀ v, bal p q w Finset.univ v = 0 :=
    baseBalance s t χ A hχ h3 hA
  have hsep : ∀ S : Finset V, q e ∈ S → p e ∉ S →
      ∃ a ∈ D, p a ∈ S ∧ q a ∉ S := by
    intro S hs ht
    let O := outEdges p q Finset.univ S
    let I := inEdges p q Finset.univ S
    have heI : e ∈ I := by
      simp [I, inEdges, hs, ht]
    have hp : 0 < I.card :=
      Finset.card_pos.mpr ⟨e, heI⟩
    have hl := sumWeightLower I w
      (fun a ha => (weightBounds A a).1)
    have hf :
        (∑ a ∈ O, w a) = ∑ a ∈ I, w a :=
      cutFlow p q w Finset.univ hbal S
    have ho : O.Nonempty := by
      by_contra hn
      have hz : O = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hn
      rw [hz, Finset.sum_empty] at hf
      omega
    obtain ⟨a, ha⟩ := ho
    obtain ⟨haU, hap, haq⟩ := Finset.mem_filter.mp ha
    have hne : a ≠ e := by
      intro h
      subst a
      exact ht hap
    exact ⟨a, Finset.mem_erase.mpr ⟨hne, haU⟩, hap, haq⟩
  obtain ⟨F, hF, hpath⟩ :=
    pathOfCuts p q D (q e) (p e) hsep
  have heF : e ∉ F := by
    intro h
    have hh := hF h
    simpa [D] using hh
  let C := insert e F
  have hC : ∀ v, bal p q (fun _ => 1) C v = 0 := by
    intro v
    change bal p q (fun _ => 1) (insert e F) v = 0
    rw [balInsert p q (fun _ => 1) heF v, hpath v]
    simp only [one_mul, inc]
    ring
  refine ⟨(A \ C) ∪ (C \ A), ?_, ?_⟩
  · exact toggleDegree s t χ A C hχ hA hC
  · simp [C]

private theorem factorChoice [Fintype V] [Fintype E]
    (s t : E → V) (χ : V → Bool) (A : Finset E)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (h3 : ∀ v, degIn s t Finset.univ v = 3)
    (hA : ∀ v, degIn s t A v = 2)
    (e : E) (want : Prop) :
    ∃ B : Finset E,
      (∀ v, degIn s t B v = 2) ∧
      (e ∈ B ↔ want) := by
  classical
  by_cases h : (e ∈ A ↔ want)
  · exact ⟨A, hA, h⟩
  · obtain ⟨B, hB, he⟩ :=
      factorToggle s t χ A hχ h3 hA e
    exact ⟨B, hB, by tauto⟩

set_option maxHeartbeats 800000 in
private theorem certificateOfFlow
    (s t : E → V) (D : Finset E) (w : E → ℤ)
    (hw : ∀ a ∈ D, 1 ≤ w a ∧ w a ≤ 3)
    (hbal : ∀ v, bal s t w D v = 0) :
    ∃ B ⊆ D,
      (∀ v, Even (degIn s t B v)) ∧
      ∀ S : Finset V,
        (∀ a ∈ B, s a ∈ S ↔ t a ∈ S) →
        Even (cut s t D S).card := by
  let B := D.filter fun a => w a ≠ 2
  refine ⟨B, Finset.filter_subset _ _, ?_, ?_⟩
  · intro v
    let f : E → ℤ := fun a =>
      (if w a ≠ 2 then cnt s t a v else 0) -
        w a * inc s t a v
    have hf : ∀ a ∈ D, ∃ k : ℤ, f a = 2 * k := by
      intro a ha
      have hh := hw a ha
      have hh' : w a = 1 ∨ w a = 2 ∨ w a = 3 := by
        omega
      refine ⟨f a / 2, ?_⟩
      rcases hh' with h | h | h <;>
        by_cases hs : s a = v <;>
        by_cases ht : t a = v <;>
        norm_num [f, h, cnt, inc, bit, hs, ht]
    obtain ⟨k, hk⟩ := sumEven D f hf
    change (∑ a ∈ D,
      ((if w a ≠ 2 then cnt s t a v else 0) -
        w a * inc s t a v)) = 2 * k at hk
    rw [Finset.sum_sub_distrib] at hk
    have hd := degZ s t B v
    change (degIn s t B v : ℤ) =
      ∑ a ∈ D.filter (fun a => w a ≠ 2), cnt s t a v at hd
    rw [Finset.sum_filter] at hd
    rw [← hd] at hk
    change (degIn s t B v : ℤ) - bal s t w D v =
      2 * k at hk
    rw [hbal v, sub_zero] at hk
    refine ⟨degIn s t B v / 2, ?_⟩
    omega
  · intro S hS
    let O := outEdges s t D S
    let I := inEdges s t D S
    have ho : ∀ a ∈ O, w a = 2 := by
      intro a ha
      obtain ⟨haD, hs, ht⟩ := Finset.mem_filter.mp ha
      by_contra hn
      have haB : a ∈ B :=
        Finset.mem_filter.mpr ⟨haD, hn⟩
      exact ht ((hS a haB).mp hs)
    have hi : ∀ a ∈ I, w a = 2 := by
      intro a ha
      obtain ⟨haD, hs, ht⟩ := Finset.mem_filter.mp ha
      by_contra hn
      have haB : a ∈ B :=
        Finset.mem_filter.mpr ⟨haD, hn⟩
      exact hs ((hS a haB).mpr ht)
    have hsO : (∑ a ∈ O, w a) = (O.card : ℤ) * 2 := by
      calc
        _ = ∑ a ∈ O, (2 : ℤ) :=
          Finset.sum_congr rfl ho
        _ = _ := by simp [nsmul_eq_mul]
    have hsI : (∑ a ∈ I, w a) = (I.card : ℤ) * 2 := by
      calc
        _ = ∑ a ∈ I, (2 : ℤ) :=
          Finset.sum_congr rfl hi
        _ = _ := by simp [nsmul_eq_mul]
    have hf :
        (∑ a ∈ O, w a) = ∑ a ∈ I, w a :=
      cutFlow s t w D hbal S
    rw [hsO, hsI] at hf
    rw [cutUnion, Finset.card_union_of_disjoint
      (outInDisjoint s t D S)]
    change Even (O.card + I.card)
    exact ⟨O.card, by omega⟩

private def Good [Fintype E]
    (s t : E → V) (e : E) : Prop :=
  ∀ S : Finset V,
    e ∈ cut s t Finset.univ S →
      (cut s t Finset.univ S).card ≠ 2

set_option maxHeartbeats 1200000 in
private theorem goodIsWhite [Fintype V] [Fintype E]
    (s t : E → V) (χ : V → Bool) (A : Finset E)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (h3 : ∀ v, degIn s t Finset.univ v = 3)
    (hA : ∀ v, degIn s t A v = 2)
    (e : E) (hg : Good s t e) :
    ∃ C ⊆ (Finset.univ.erase e : Finset E),
      (∀ v, Even (degIn s t C v)) ∧
      ∀ S : Finset V,
        (∀ a ∈ C, s a ∈ S ↔ t a ∈ S) →
        Even (cut s t (Finset.univ.erase e) S).card := by
  obtain ⟨B, hB, hmem⟩ :=
    factorChoice s t χ A hχ h3 hA e True
  have heB : e ∈ B := hmem.mpr trivial
  let p := os s t χ B
  let q := ot s t χ B
  let w := weight B
  let D : Finset E := Finset.univ.erase e
  have hwe : w e = 1 := by
    simp [w, weight, heB]
  have hbal : ∀ v, bal p q w Finset.univ v = 0 :=
    baseBalance s t χ B hχ h3 hB
  have hg' : Good p q e := by
    intro S hs
    change e ∈ cut (os s t χ B) (ot s t χ B)
      Finset.univ S at hs
    change (cut (os s t χ B) (ot s t χ B)
      Finset.univ S).card ≠ 2
    rw [cutOrient] at hs ⊢
    exact hg S hs
  have hsep : ∀ S : Finset V, p e ∈ S → q e ∉ S →
      ∃ a ∈ D, p a ∈ S ∧ q a ∉ S := by
    intro S hs ht
    by_contra hn
    let O := outEdges p q Finset.univ S
    let I := inEdges p q Finset.univ S
    have hO : O = {e} := by
      ext a
      constructor
      · intro ha
        obtain ⟨haU, hp, hq⟩ := Finset.mem_filter.mp ha
        by_contra hne
        have hne' : a ≠ e := by simpa using hne
        exact hn ⟨a, Finset.mem_erase.mpr
          ⟨hne', haU⟩, hp, hq⟩
      · intro ha
        have hh : a = e := by simpa using ha
        subst a
        exact Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, hs, ht⟩
    have hf :
        (∑ a ∈ O, w a) = ∑ a ∈ I, w a :=
      cutFlow p q w Finset.univ hbal S
    rw [hO, Finset.sum_singleton, hwe] at hf
    have hl := sumWeightLower I w
      (fun a ha => (weightBounds B a).1)
    have hp : 0 < I.card := by
      by_contra! hn'
      have hz : I.card = 0 := by omega
      have hI0 := Finset.card_eq_zero.mp hz
      simp [hI0] at hf
    have hI : I.card = 1 := by omega
    have heCut : e ∈ cut p q Finset.univ S := by
      simp [cut, hs, ht]
    have hc2 : (cut p q (Finset.univ : Finset E) S).card = 2 := by
      rw [cutUnion, Finset.card_union_of_disjoint
        (outInDisjoint p q Finset.univ S)]
      change O.card + I.card = 2
      rw [hO, hI]
      simp
    exact hg' S heCut hc2
  obtain ⟨F, hF, hpath⟩ :=
    pathOfCuts p q D (p e) (q e) hsep
  let w' : E → ℤ :=
    fun a => w a + if a ∈ F then 1 else 0
  have hw' : ∀ a ∈ D, 1 ≤ w' a ∧ w' a ≤ 3 := by
    intro a ha
    obtain ⟨hl, hu⟩ := weightBounds B a
    change
      1 ≤ weight B a + (if a ∈ F then 1 else 0) ∧
        weight B a + (if a ∈ F then 1 else 0) ≤ 3
    by_cases h : a ∈ F
    · simp only [if_pos h]
      omega
    · simp only [if_neg h]
      omega
  have heD : e ∉ D := by simp [D]
  have hD : insert e D = Finset.univ := by
    ext a
    by_cases h : a = e <;> simp [D, h]
  have hb' : ∀ v, bal p q w' D v = 0 := by
    intro v
    have hb := hbal v
    rw [← hD, balInsert p q w heD v, hwe, one_mul] at hb
    change bal p q
      (fun a => w a + if a ∈ F then 1 else 0) D v = 0
    rw [balAugment p q w hF v, hpath v]
    change inc p q e v + bal p q w D v = 0 at hb
    unfold inc at hb
    omega
  obtain ⟨C, hC, he, hc⟩ :=
    certificateOfFlow p q D w' hw' hb'
  refine ⟨C, hC, ?_, ?_⟩
  · intro v
    have hv := he v
    change Even (degIn (os s t χ B) (ot s t χ B) C v) at hv
    rw [degOrient] at hv
    exact hv
  · intro S hS
    have hS' : ∀ a ∈ C, p a ∈ S ↔ q a ∈ S := by
      intro a ha
      by_cases h : χ (s a) = decide (a ∈ B)
      · simpa only [p, q, os, ot, if_pos h] using
          (hS a ha).symm
      · simpa only [p, q, os, ot, if_neg h] using
          hS a ha
    have hh := hc S hS'
    change Even (cut (os s t χ B) (ot s t χ B) D S).card at hh
    rw [cutOrient] at hh
    exact hh

set_option maxHeartbeats 1200000 in
private theorem minimalSideGood [Fintype E]
    (s t : E → V) (S : Finset V)
    (hno : ∀ T : Finset V,
      (cut s t Finset.univ T).card ≠ 1)
    (hS : (cut s t Finset.univ S).card = 2)
    (hmin : ∀ T : Finset V,
      (cut s t Finset.univ T).card = 2 →
      S.card ≤ T.card)
    (e : E) (heS : s e ∈ S ∧ t e ∈ S) :
    Good s t e := by
  intro T heT hT
  let U := S ∩ T
  let Z := S \ T
  let J := inside s t (cut s t Finset.univ T) S
  have hcross : ¬ (s e ∈ T ↔ t e ∈ T) :=
    (Finset.mem_filter.mp heT).2
  have heU : e ∈ cut s t Finset.univ U := by
    simp [cut, U, heS.1, heS.2, hcross]
  have heZ : e ∈ cut s t Finset.univ Z := by
    by_cases hs : s e ∈ T <;>
      by_cases ht : t e ∈ T <;>
      simp_all [cut, Z]
  have hUsub : U ⊆ S := by
    intro a ha
    exact (Finset.mem_inter.mp ha).1
  have hZsub : Z ⊆ S := by
    intro a ha
    exact (Finset.mem_sdiff.mp ha).1
  have hUne : U ≠ S := by
    intro h
    rw [h] at heU
    simp [cut, heS.1, heS.2] at heU
  have hZne : Z ≠ S := by
    intro h
    rw [h] at heZ
    simp [cut, heS.1, heS.2] at heZ
  have hUlt : U.card < S.card := by
    by_contra! h
    exact hUne (Finset.eq_of_subset_of_card_le hUsub h)
  have hZlt : Z.card < S.card := by
    by_contra! h
    exact hZne (Finset.eq_of_subset_of_card_le hZsub h)
  have hUpos : 0 < (cut s t Finset.univ U).card :=
    Finset.card_pos.mpr ⟨e, heU⟩
  have hZpos : 0 < (cut s t Finset.univ Z).card :=
    Finset.card_pos.mpr ⟨e, heZ⟩
  have hU1 := hno U
  have hZ1 := hno Z
  have hU2 : (cut s t Finset.univ U).card ≠ 2 := by
    intro h
    exact (not_le_of_gt hUlt) (hmin U h)
  have hZ2 : (cut s t Finset.univ Z).card ≠ 2 := by
    intro h
    exact (not_le_of_gt hZlt) (hmin Z h)
  have hUg : 3 ≤ (cut s t Finset.univ U).card := by
    omega
  have hZg : 3 ≤ (cut s t Finset.univ Z).card := by
    omega
  have hJsub : J ⊆ cut s t Finset.univ T :=
    Finset.filter_subset _ _
  have hJle := Finset.card_le_card hJsub
  have hJz : (J.card : ℤ) =
      ∑ a : E,
        bit ((¬ (s a ∈ T ↔ t a ∈ T)) ∧
          s a ∈ S ∧ t a ∈ S) := by
    change ((inside s t
      (cut s t Finset.univ T) S).card : ℤ) = _
    rw [inside, cardZ_filter, cut, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a ha
    by_cases hs : s a ∈ S <;>
      by_cases ht : t a ∈ S <;>
      by_cases hu : s a ∈ T <;>
      by_cases hv : t a ∈ T <;>
      simp [bit, hs, ht, hu, hv]
  have hterm : ∀ a ∈ (Finset.univ : Finset E),
      cb s t a U + cb s t a Z =
        cb s t a S +
          2 * bit ((¬ (s a ∈ T ↔ t a ∈ T)) ∧
            s a ∈ S ∧ t a ∈ S) := by
    intro a ha
    by_cases hs : s a ∈ S <;>
      by_cases ht : t a ∈ S <;>
      by_cases hu : s a ∈ T <;>
      by_cases hv : t a ∈ T <;>
      norm_num [cb, bit, U, Z, hs, ht, hu, hv]
  have hsum := Finset.sum_congr rfl hterm
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum,
    ← cutZ, ← hJz] at hsum
  have hJ2 : J.card = 2 := by omega
  have hJeq : J = cut s t Finset.univ T :=
    Finset.eq_of_subset_of_card_le hJsub (by omega)
  have hin : ∀ a ∈ cut s t Finset.univ T,
      s a ∈ S ∧ t a ∈ S := by
    intro a ha
    have haJ : a ∈ J := by simpa [hJeq] using ha
    exact (Finset.mem_filter.mp haJ).2
  have hterm2 : ∀ a ∈ (Finset.univ : Finset E),
      cb s t a U = cb s t a T + cb s t a (T \ S) := by
    intro a ha
    have hh : ¬ (s a ∈ T ↔ t a ∈ T) →
        s a ∈ S ∧ t a ∈ S := by
      intro hn
      exact hin a (Finset.mem_filter.mpr ⟨ha, hn⟩)
    by_cases hs : s a ∈ S <;>
      by_cases ht : t a ∈ S <;>
      by_cases hu : s a ∈ T <;>
      by_cases hv : t a ∈ T <;>
      simp_all [cb, bit, U]
  have hsum2 := Finset.sum_congr rfl hterm2
  simp only [Finset.sum_add_distrib, ← cutZ] at hsum2
  have hK : (cut s t Finset.univ (T \ S)).card = 1 := by
    omega
  exact hno (T \ S) hK

set_option maxHeartbeats 800000 in
private theorem restrictDegree
    (s t : E → V) (B : Finset E) (S : Finset V)
    (hc : ∀ a ∈ B, s a ∈ S ↔ t a ∈ S)
    (v : V) :
    degIn s t (inside s t B S) v =
      if v ∈ S then degIn s t B v else 0 := by
  have hh :
      (degIn s t (inside s t B S) v : ℤ) =
        if v ∈ S then (degIn s t B v : ℤ) else 0 := by
    rw [degZ, inside, Finset.sum_filter]
    by_cases hv : v ∈ S
    · rw [if_pos hv, degZ]
      apply Finset.sum_congr rfl
      intro a ha
      have hca := hc a ha
      by_cases hs : s a ∈ S <;>
        by_cases ht : t a ∈ S <;>
        by_cases hsa : s a = v <;>
        by_cases hta : t a = v <;>
        simp_all [cnt, bit]
    · rw [if_neg hv]
      apply Finset.sum_eq_zero
      intro a ha
      have hca := hc a ha
      by_cases hs : s a ∈ S <;>
        by_cases ht : t a ∈ S <;>
        by_cases hsa : s a = v <;>
        by_cases hta : t a = v <;>
        simp_all [cnt, bit]
  by_cases hv : v ∈ S <;>
    simp only [hv, if_true, if_false] at hh ⊢ <;> omega

private theorem nonemptyFactor
    (s t : E → V) (A : Finset E) (hV : Nonempty V)
    (hA : ∀ v, degIn s t A v = 2) :
    A.Nonempty := by
  obtain ⟨v⟩ := hV
  by_contra hn
  have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
  have hh := hA v
  rw [h0] at hh
  simp [degIn] at hh

set_option maxHeartbeats 1200000 in
private theorem goodEvenSubgraph [Fintype V] [Fintype E]
    (s t : E → V) (χ : V → Bool) (A : Finset E)
    (hV : Nonempty V)
    (hχ : ∀ a, χ (s a) ≠ χ (t a))
    (h3 : ∀ v, degIn s t Finset.univ v = 3)
    (hA : ∀ v, degIn s t A v = 2)
    (hno : ∀ S : Finset V,
      (cut s t Finset.univ S).card ≠ 1) :
    ∃ W : Finset E, W.Nonempty ∧
      (∀ v, Even (degIn s t W v)) ∧
      ∀ e ∈ W, Good s t e := by
  classical
  by_cases hcut : ∃ S : Finset V,
      (cut s t Finset.univ S).card = 2
  · let Q : ℕ → Prop := fun n =>
      ∃ S : Finset V,
        (cut s t Finset.univ S).card = 2 ∧ S.card = n
    have hQ : ∃ n, Q n := by
      obtain ⟨S, hS⟩ := hcut
      exact ⟨S.card, S, hS, rfl⟩
    obtain ⟨S, hS, hScard⟩ := Nat.find_spec hQ
    have hmin : ∀ T : Finset V,
        (cut s t Finset.univ T).card = 2 →
        S.card ≤ T.card := by
      intro T hT
      rw [hScard]
      exact Nat.find_min' hQ ⟨T, hT, rfl⟩
    have hp : 0 < (cut s t Finset.univ S).card := by omega
    obtain ⟨e, he⟩ := Finset.card_pos.mp hp
    obtain ⟨B, hB, hmem⟩ :=
      factorChoice s t χ A hχ h3 hA e False
    have heB : e ∉ B := fun h => hmem.mp h
    have hsub : cut s t B S ⊆
        (cut s t Finset.univ S).erase e := by
      intro a ha
      have haB := (Finset.mem_filter.mp ha).1
      have hne : a ≠ e := by
        intro h
        subst a
        exact heB haB
      exact Finset.mem_erase.mpr
        ⟨hne, cutMono s t (Finset.subset_univ B) S ha⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem he, hS] at hle
    have hEvenB : ∀ v, Even (degIn s t B v) := by
      intro v
      rw [hB v]
      exact ⟨1, by decide⟩
    have hz : (cut s t B S).card = 0 := by
      obtain ⟨k, hk⟩ := evenCut s t B S hEvenB
      omega
    have hcomp := compatible_of_zero s t B S hz
    let W := inside s t B S
    have hWdeg : ∀ v,
        degIn s t W v = if v ∈ S then degIn s t B v else 0 :=
      restrictDegree s t B S hcomp
    have hSnon : S.Nonempty := by
      by_contra hn
      have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
      simp [cut, h0] at he
    obtain ⟨v, hv⟩ := hSnon
    have hWnon : W.Nonempty := by
      by_contra hn
      have h0 := Finset.not_nonempty_iff_eq_empty.mp hn
      have hd := hWdeg v
      rw [h0, if_pos hv, hB v] at hd
      simp [degIn] at hd
    refine ⟨W, hWnon, ?_, ?_⟩
    · intro x
      rw [hWdeg x]
      by_cases hx : x ∈ S
      · rw [if_pos hx, hB x]
        exact ⟨1, by decide⟩
      · rw [if_neg hx]
        exact ⟨0, by decide⟩
    · intro a ha
      have hai : s a ∈ S ∧ t a ∈ S :=
        (Finset.mem_filter.mp ha).2
      exact minimalSideGood s t S hno hS hmin a hai
  · refine ⟨A, nonemptyFactor s t A hV hA, ?_, ?_⟩
    · intro v
      rw [hA v]
      exact ⟨1, by decide⟩
    · intro e he S hs hcard
      exact hcut ⟨S, hcard⟩

end BWC_Bipartite

open OMA.S_opg_black_and_white_cycle_conjecture

set_option maxHeartbeats 1200000 in
theorem OMA.solution :
    OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H1 := by
  unfold OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H1
  intro V E _ _ _ _ s t hV h3 htriangle hb P hP hAll
  classical
  obtain ⟨χ, hχ⟩ := hb
  have hloop : ∀ a, s a ≠ t a := by
    intro a h
    exact hχ a (congrArg χ h)
  obtain ⟨A, hA_sub, hEven, hCuts⟩ := (hP Finset.univ).mp hAll
  have hc : ∀ S : Finset V,
      (∀ a ∈ A, s a ∈ S ↔ t a ∈ S) →
      Even (BWC_Bipartite.cut s t Finset.univ S).card := by
    intro S hS
    rw [BWC_Bipartite.cut_eq_bool]
    exact hCuts S hS
  have hA := BWC_Bipartite.factorDegree s t A hloop h3 hEven hc
  have hno := BWC_Bipartite.noOneCut s t A hEven hc
  obtain ⟨W, hW, hWEven, hGood⟩ :=
    BWC_Bipartite.goodEvenSubgraph s t χ A hV hχ h3 hA hno
  refine ⟨W, hW, hWEven, ?_⟩
  intro e he
  obtain ⟨B, hB, heB, hcB⟩ :=
    BWC_Bipartite.goodIsWhite s t χ A hχ h3 hA e
      (hGood e he)
  apply (hP (Finset.univ.erase e)).mpr
  refine ⟨B, hB, heB, ?_⟩
  intro S hS
  rw [← BWC_Bipartite.cut_eq_bool]
  exact hcB S hS
