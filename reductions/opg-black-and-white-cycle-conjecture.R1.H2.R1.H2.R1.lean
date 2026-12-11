import OMAReductions.R_opg_black_and_white_cycle_conjecture_R1_H2_R1
import Mathlib

/-!
Two parallel edges form a white digon in a cubic graph satisfying the cut
certificate. A certificate is a spanning 2-factor. If it uses just one of
the parallel edges, move that edge to the one retained. If it uses both,
drop the digon. In the latter case either endpoint can change sides in a
compatible cut after deletion, since its degree has become even.

The degree-sum identity and factor-degree argument adapt the merged parent
reduction and its use of the proof in PR #28722.
-/

namespace OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H2_R1

open Finset OMA.S_opg_black_and_white_cycle_conjecture

variable {V E : Type*} [DecidableEq V] [DecidableEq E]
variable (s t : E → V)

private def cut (D : Finset E) (S : Finset V) : Finset E :=
  D.filter fun e => decide (s e ∈ S) != decide (t e ∈ S)

private def Ends (e : E) (x y : V) : Prop :=
  (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)

private def Parallel : Prop :=
  ∃ (a b : E) (x y : V), a ≠ b ∧ x ≠ y ∧ Ends s t a x y ∧ Ends s t b x y

omit [DecidableEq V] [DecidableEq E] in
private lemma closed_ends {e : E} {x y : V} (he : Ends s t e x y) (S : Finset V) :
    (s e ∈ S ↔ t e ∈ S) ↔ (x ∈ S ↔ y ∈ S) := by
  rcases he with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
  · rw [hs, ht]; exact ⟨Iff.symm, Iff.symm⟩

omit [DecidableEq E] in
private lemma degree_sum (A : Finset E) (v : V) :
    degIn s t A v = ∑ e ∈ A, ((if s e = v then 1 else 0) + (if t e = v then 1 else 0)) := by
  simp only [degIn, sum_add_distrib, card_filter]

omit [DecidableEq E] in
private lemma degree_mono {A D : Finset E} (h : A ⊆ D) (v : V) :
    degIn s t A v ≤ degIn s t D v := by
  unfold degIn
  exact Nat.add_le_add (card_le_card (filter_subset_filter _ h))
    (card_le_card (filter_subset_filter _ h))

omit [DecidableEq E] in
private lemma edge_degree {e : E} {x y : V} (h : Ends s t e x y) (v : V) :
    (if s e = v then 1 else 0) + (if t e = v then 1 else 0) =
    (if x = v then 1 else 0) + (if y = v then 1 else 0) := by
  rcases h with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [hs, ht]
  · rw [hs, ht, add_comm]

private lemma degree_insert {A : Finset E} {e : E} {x y : V} (he : e ∉ A)
    (h : Ends s t e x y) (v : V) :
    degIn s t (insert e A) v = degIn s t A v +
      ((if x = v then 1 else 0) + (if y = v then 1 else 0)) := by
  rw [degree_sum, sum_insert he, ← degree_sum, edge_degree s t h, add_comm]

private lemma degree_erase (A : Finset E) {e : E} {x y : V} (h : Ends s t e x y) (v : V) :
    degIn s t (A.erase e) v + (if e ∈ A then
      ((if x = v then 1 else 0) + (if y = v then 1 else 0)) else 0) = degIn s t A v := by
  by_cases he : e ∈ A
  · simpa only [if_pos he, insert_erase he] using
      (degree_insert s t (A := A.erase e) (by simp) h v).symm
  · simp [he]

omit [DecidableEq E] in
private lemma no_incidence {A : Finset E} {v : V} (h : degIn s t A v = 0)
    {e : E} (he : e ∈ A) : s e ≠ v ∧ t e ≠ v := by
  have bound := degree_mono s t (singleton_subset_iff.mpr he) v
  rw [h, degree_sum, sum_singleton] at bound
  by_cases hs : s e = v <;> by_cases ht : t e = v <;> simp_all

omit [DecidableEq E] in
private lemma cut_card_cast (D : Finset E) (S : Finset V) :
    (∑ v ∈ S, (degIn s t D v : ZMod 2)) = ((cut s t D S).card : ZMod 2) := by
  have degrees : ∀ v : V, (degIn s t D v : ZMod 2) =
      ∑ e ∈ D, ((if s e = v then (1 : ZMod 2) else 0) + (if t e = v then 1 else 0)) := by
    intro v
    rw [degree_sum]
    push_cast
    refine sum_congr rfl ?_
    intro e _
    split_ifs <;> simp
  simp_rw [degrees]
  rw [sum_comm, cut, card_filter]
  push_cast
  refine sum_congr rfl ?_
  intro e _
  rw [sum_add_distrib]
  have one (x : V) : (∑ v ∈ S, if x = v then (1 : ZMod 2) else 0) =
      if x ∈ S then 1 else 0 := by
    by_cases hx : x ∈ S
    · rw [if_pos hx, sum_eq_single x]
      · simp
      · intro v _ hv; simp [Ne.symm hv]
      · intro hn; exact (hn hx).elim
    · rw [if_neg hx, sum_eq_zero]
      intro v hv
      have hne : x ≠ v := fun eq => hx (eq ▸ hv)
      simp [hne]
  rw [one, one]
  by_cases hs : s e ∈ S <;> by_cases ht : t e ∈ S <;> simp [hs, ht]
  decide

omit [DecidableEq E] in
private lemma even_cut {D : Finset E} {S : Finset V} :
    Even (cut s t D S).card ↔ ∑ v ∈ S, (degIn s t D v : ZMod 2) = 0 := by
  rw [cut_card_cast, ZMod.natCast_eq_zero_iff, even_iff_two_dvd]

private lemma cut_erase_closed {D : Finset E} {S : Finset V} {e : E}
    (he : s e ∈ S ↔ t e ∈ S) : cut s t (D.erase e) S = cut s t D S := by
  ext f
  by_cases h : f = e
  · subst f
    by_cases hs : s e ∈ S
    · simp [cut, hs, he.mp hs]
    · have ht : t e ∉ S := fun h => hs (he.mpr h)
      simp [cut, hs, ht]
  · simp [cut, h]

omit [DecidableEq E] in
private lemma factor_degree [Fintype E] (A : Finset E)
    (cubic : ∀ v, degIn s t (univ : Finset E) v = 3)
    (evenA : ∀ v, Even (degIn s t A v))
    (cuts : ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) →
      Even (cut s t (univ : Finset E) S).card) : ∀ v, degIn s t A v = 2 := by
  intro v
  have bound := degree_mono s t (subset_univ A) v
  rw [cubic] at bound
  by_contra h
  have zero : degIn s t A v = 0 := by obtain ⟨k, hk⟩ := evenA v; omega
  have parity := cuts {v} (fun e he => by
    obtain ⟨hs, ht⟩ := no_incidence s t zero he
    simp [hs, ht])
  have cast := (even_cut s t).mp parity
  simp only [sum_singleton, cubic] at cast
  exact (by decide : ((3 : ℕ) : ZMod 2) ≠ 0) cast

private theorem deletion_of_parallel [Fintype E] {a b : E} {x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (ha : Ends s t a x y) (hb : Ends s t b x y)
    (cubic : ∀ v, degIn s t (univ : Finset E) v = 3) (A : Finset E)
    (factor : ∀ v, degIn s t A v = 2)
    (cuts : ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) →
      Even (cut s t (univ : Finset E) S).card) :
    ∃ A' ⊆ (univ : Finset E).erase a, (∀ v, Even (degIn s t A' v)) ∧
      ∀ S : Finset V, (∀ e ∈ A', s e ∈ S ↔ t e ∈ S) →
        Even (cut s t ((univ : Finset E).erase a) S).card := by
  classical
  let D := (univ : Finset E).erase a
  let B := (A.erase a).erase b
  have inB {e : E} : e ∈ B ↔ e ≠ b ∧ e ≠ a ∧ e ∈ A := by simp [B]
  have not_b : b ∉ B := by simp [B]
  have degree (v : V) := degree_erase s t A ha v
  have inErase : b ∈ A.erase a ↔ b ∈ A := by simp [hab.symm]
  have degree' (v : V) : degIn s t B v + (if b ∈ A then
      ((if x = v then 1 else 0) + (if y = v then 1 else 0)) else 0) =
      degIn s t (A.erase a) v := by
    simpa only [inErase, B] using degree_erase s t (A.erase a) hb v
  have degD (v : V) : degIn s t D v + ((if x = v then 1 else 0) + (if y = v then 1 else 0)) = 3 := by
    simpa [D, cubic] using degree_erase s t (univ : Finset E) ha v
  have in_one : a ∈ A ∨ b ∈ A := by
    by_contra! h
    have subset : A ⊆ D.erase b := by
      intro e he
      change e ∈ ((univ : Finset E).erase a).erase b
      simp only [mem_erase]
      exact ⟨fun eq => h.2 (eq ▸ he), fun eq => h.1 (eq ▸ he), mem_univ e⟩
    have bound := degree_mono s t subset x
    rw [factor] at bound
    have hx : degIn s t D x = 2 := by
      have eq := degD x
      simp [hxy.symm] at eq
      omega
    have hmem : b ∈ D := by simp [D, hab.symm]
    have eq := degree_erase s t D hb x
    simp [hmem, hxy.symm, hx] at eq
    omega
  have away (S : Finset V) (hS : ∀ e ∈ B, s e ∈ S ↔ t e ∈ S)
      (closed : x ∈ S ↔ y ∈ S) : ∀ e ∈ A, s e ∈ S ↔ t e ∈ S := by
    intro e he
    by_cases ea : e = a
    · subst e; exact (closed_ends s t ha S).mpr closed
    by_cases eb : e = b
    · subst e; exact (closed_ends s t hb S).mpr closed
    exact hS e (inB.mpr ⟨eb, ea, he⟩)
  have parity_closed (S : Finset V) (hS : ∀ e ∈ B, s e ∈ S ↔ t e ∈ S)
      (closed : x ∈ S ↔ y ∈ S) : Even (cut s t D S).card := by
    rw [cut_erase_closed s t ((closed_ends s t ha S).mpr closed)]
    exact cuts S (away S hS closed)
  by_cases both : a ∈ A ∧ b ∈ A
  · have degB (v : V) : degIn s t B v +
        2 * ((if x = v then 1 else 0) + (if y = v then 1 else 0)) = 2 := by
      have d := degree v
      have d' := degree' v
      simp only [if_pos both.1, if_pos both.2, factor] at d d'
      omega
    have zero_y : degIn s t B y = 0 := by
      have eq := degB y
      simp [hxy] at eq
      omega
    refine ⟨B, fun e he => mem_erase.mpr ⟨(inB.mp he).2.1, mem_univ _⟩, ?_, ?_⟩
    · intro v
      refine ⟨1 - ((if x = v then 1 else 0) + (if y = v then 1 else 0)), ?_⟩
      have eq := degB v
      omega
    · intro S hS
      let S' := if x ∈ S then insert y S else S.erase y
      have unchanged {u : V} (hy : u ≠ y) : u ∈ S' ↔ u ∈ S := by
        by_cases h : x ∈ S <;> simp [S', h, hy]
      have closed : x ∈ S' ↔ y ∈ S' := by
        rw [unchanged hxy]
        by_cases h : x ∈ S <;> simp [S', h]
      have cutS' := parity_closed S' (fun e he => by
        have hy := no_incidence s t zero_y he
        rw [unchanged hy.1, unchanged hy.2]
        exact hS e he) closed
      have castZero : (degIn s t D y : ZMod 2) = 0 := by
        have eq := degD y
        simp [hxy] at eq
        have hy : degIn s t D y = 2 := by omega
        rw [hy]
        decide
      have eqSum : (∑ v ∈ S', (degIn s t D v : ZMod 2)) = ∑ v ∈ S, (degIn s t D v : ZMod 2) := by
        by_cases hx : x ∈ S
        · simp only [S', if_pos hx]
          by_cases hy : y ∈ S
          · simp [hy]
          · rw [sum_insert hy, castZero, zero_add]
        · simp only [S', if_neg hx]
          exact sum_erase S castZero
      rwa [even_cut s t, eqSum, ← even_cut s t] at cutS'
  · refine ⟨insert b B, ?_, ?_, ?_⟩
    · intro e he
      rw [mem_insert] at he
      rcases he with rfl | he
      · exact mem_erase.mpr ⟨hab.symm, mem_univ _⟩
      · exact mem_erase.mpr ⟨(inB.mp he).2.1, mem_univ _⟩
    · intro v
      rw [degree_insert s t not_b hb]
      have d := degree v
      have d' := degree' v
      have eq : degIn s t B v + ((if x = v then 1 else 0) + (if y = v then 1 else 0)) = 2 := by
        rcases in_one with h | h
        · have hn : b ∉ A := fun hb => both ⟨h, hb⟩
          simp only [if_pos h, if_neg hn, add_zero, factor] at d d'
          omega
        · have hn : a ∉ A := fun ha => both ⟨ha, h⟩
          simp only [if_pos h, if_neg hn, add_zero, factor] at d d'
          omega
      rw [eq]
      decide
    · intro S hS
      exact parity_closed S (fun e he => hS e (mem_insert_of_mem he))
        ((closed_ends s t hb S).mp (hS b (mem_insert_self _ _)))

private def TriangleFree (s t : E → V) : Prop :=
  ¬ ∃ (x y z : V) (a b c : E), x ≠ y ∧ y ≠ z ∧ x ≠ z ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
    Ends s t a x y ∧ Ends s t b y z ∧ Ends s t c z x

private def ParityModel (P : Finset E → Prop) : Prop :=
  ∀ D, P D ↔ ∃ A ⊆ D, (∀ v, Even (degIn s t A v)) ∧
    ∀ S : Finset V, (∀ e ∈ A, s e ∈ S ↔ t e ∈ S) → Even (cut s t D S).card

private def WhiteSet [Fintype E] (P : Finset E → Prop) : Prop :=
  ∃ W : Finset E, W.Nonempty ∧ (∀ v, Even (degIn s t W v)) ∧
    ∀ e ∈ W, P (univ.erase e)

/-- The case without parallel edges and with a two-edge cut. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V), Nonempty V → (∀ v, degIn s t univ v = 3) →
    TriangleFree s t → (¬ ∃ χ : V → Bool, ∀ e, χ (s e) ≠ χ (t e)) →
    ¬ Parallel s t → (∃ S : Finset V, (cut s t univ S).card = 2) →
    ∀ P : Finset E → Prop, ParityModel s t P → P univ → WhiteSet s t P

/-- The case without parallel edges or a two-edge cut. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (s t : E → V), Nonempty V → (∀ v, degIn s t univ v = 3) →
    TriangleFree s t → (¬ ∃ χ : V → Bool, ∀ e, χ (s e) ≠ χ (t e)) →
    ¬ Parallel s t → (¬ ∃ S : Finset V, (cut s t univ S).card = 2) →
    ∀ P : Finset E → Prop, ParityModel s t P → P univ → WhiteSet s t P

theorem main : H1 → H2 → OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 V E _ _ _ _ s t vertices cubic triangles bipartite P model full
  classical
  change ParityModel s t P at model
  change WhiteSet s t P
  by_cases parallel : Parallel s t
  · obtain ⟨a, b, x, y, hab, hxy, ha, hb⟩ := parallel
    obtain ⟨A, _, evenA, cuts⟩ := (model univ).mp full
    have factor := factor_degree s t A cubic evenA cuts
    refine ⟨{a, b}, ⟨a, by simp⟩, ?_, ?_⟩
    · intro v
      rw [degree_insert s t (by simp [hab]) ha, degree_sum, sum_singleton, edge_degree s t hb]
      exact ⟨(if x = v then 1 else 0) + (if y = v then 1 else 0), rfl⟩
    · intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl
      · exact (model _).mpr (deletion_of_parallel s t hab hxy ha hb cubic A factor cuts)
      · exact (model _).mpr (deletion_of_parallel s t hab.symm hxy hb ha cubic A factor cuts)
  · by_cases cutTwo : ∃ S : Finset V, (cut s t univ S).card = 2
    · exact h1 V E s t vertices cubic triangles bipartite parallel cutTwo P model full
    · exact h2 V E s t vertices cubic triangles bipartite parallel cutTwo P model full

end OMA.R_opg_black_and_white_cycle_conjecture_R1_H2_R1_H2_R1
