import OMAStatements.S_mo_187535
import Mathlib.Data.Fintype.Sets
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open OMA.S_mo_187535 Filter Topology
namespace MixedRelations
variable {X : Type} (R S T : Reln X)

lemma left : included (comp R (dual S T)) (dual (comp R S) T) := by
  rintro a b ⟨k, hk, h⟩ l
  exact (h l).imp_left fun hs => ⟨k, hk, hs⟩

lemma right : included (comp (dual R S) T) (dual R (comp S T)) := by
  rintro a b ⟨k, h, hk⟩ l
  exact (h l).imp_right fun hs => ⟨k, hs, hk⟩

lemma equality : (∀ S T, comp R (dual S T) = dual (comp R S) T) ↔
    ∀ a, ∃! k, R a k := by
  classical
  constructor
  · intro h a
    have hr : comp R (dual (fun _ _ => False) (fun _ _ => True)) a a := by
      rw [h]
      exact fun _ => Or.inr trivial
    obtain ⟨k, hk, _⟩ := hr
    refine ⟨k, hk, ?_⟩
    intro j hj
    by_contra hne
    -- Every column is hit, but no single row covers all columns.
    let D : Reln X := fun u v => u ≠ v
    have hc : comp R (dual D (fun _ _ => False)) a a := by
      rw [h]
      intro z
      left
      by_cases he : k = z
      · exact ⟨j, hj, he ▸ hne⟩
      · exact ⟨k, hk, he⟩
    obtain ⟨u, _, hu⟩ := hc
    exact (hu u).elim (fun h' => h' rfl) id
  · intro h S T
    funext a b
    apply propext
    refine ⟨left R S T a b, ?_⟩
    intro hdual
    obtain ⟨k, hk, hu⟩ := h a
    refine ⟨k, hk, ?_⟩
    intro z
    rcases hdual z with ⟨j, hj, hs⟩ | ht
    · exact Or.inl (hu j hj ▸ hs)
    · exact Or.inr ht

lemma fixedPair : (∀ T, proposed R S T) ↔
    ∀ a k l, R a k → (∀ z, R l z → S k z) → comp R S a l := by
  classical
  constructor
  · intro h a k l hk hrow
    have hdual : dual S (fun z _ => ¬ S k z) k a := fun z => Classical.em _
    rcases h _ a a ⟨k, hk, hdual⟩ l with hs | ⟨z, hz, hneg⟩
    · exact hs
    · exact (hneg (hrow z hz)).elim
  · rintro h T a b ⟨k, hk, hdual⟩ l
    by_cases ht : comp R T l b
    · exact Or.inr ht
    left
    refine h a k l hk ?_
    exact fun z hz => (hdual z).resolve_right (fun h' => ht ⟨z, hz, h'⟩)

lemma fixedFirst : (∀ S T, proposed R S T) ↔
    (∀ a k, ¬ R a k) ∨ (∀ a, R a a) := by
  classical
  constructor
  · intro h
    by_cases he : ∃ a k, R a k
    · obtain ⟨a, k, hk⟩ := he
      right
      intro l
      obtain ⟨_, _, hl⟩ := (fixedPair R (fun _ z => R l z)).mp
        (h _) a k l hk (fun _ hz => hz)
      exact hl
    · exact Or.inl fun a k hk => he ⟨a, k, hk⟩
  · intro h S
    apply (fixedPair R S).mpr
    intro a k l hk hrow
    rcases h with he | hr
    · exact (he a k hk).elim
    · exact ⟨k, hk, hrow l (hr l)⟩

lemma exampleBad : ∃ R S T : Reln Bool, ¬ proposed R S T := by
  refine ⟨fun _ z => z = true, fun _ z => z = true, fun z _ => z = false, ?_⟩
  intro h
  have hd : dual (fun _ z => z = true) (fun z _ => z = false) true true := by
    intro z
    cases z <;> simp
  rcases h true true ⟨true, rfl, hd⟩ false with ⟨_, _, he⟩ | ⟨z, hz, he⟩
  · exact Bool.false_ne_true he
  · exact Bool.false_ne_true (he.symm.trans hz)
abbrev Witness (X : Type) := X × X × X

/-- When l witnesses failure in column j and k witnesses the left product,
the j-th column of T determines one bit in R or S for every index z. -/
def Forced (u : Triple X) (w : Witness X) : Prop :=
  ∀ z, (u.2.2 z w.2.2 → ¬ u.1 w.1 z) ∧ (¬ u.2.2 z w.2.2 → u.2.1 w.2.1 z)

lemma forced (u : Bad X) : ∃ w : Witness X, Forced u.val w := by
  classical
  have h := u.property
  unfold proposed included at h
  obtain ⟨a, h⟩ := not_forall.mp h
  obtain ⟨b, h⟩ := not_forall.mp h
  obtain ⟨⟨k, _, hk⟩, hf⟩ := Classical.not_imp.mp h
  obtain ⟨l, hl⟩ := not_forall.mp hf
  refine ⟨(l,k,b), ?_⟩
  intro z
  exact ⟨fun ht hr => hl (Or.inr ⟨z, hr, ht⟩), fun hn => (hk z).resolve_right hn⟩

open scoped Classical

noncomputable def witness (u : Bad X) : Witness X := Classical.choose (forced u)

/-- Overwrite exactly the forced bits with an extra arbitrary bit vector. -/
noncomputable def write (u : Triple X) (w : Witness X) (b : X → Prop) : Triple X :=
  (fun i z => if i = w.1 ∧ u.2.2 z w.2.2 then b z else u.1 i z,
   fun i z => if i = w.2.1 ∧ ¬ u.2.2 z w.2.2 then b z else u.2.1 i z, u.2.2)

noncomputable def restore (u : Triple X) (w : Witness X) : Triple X :=
  (fun i z => if i = w.1 ∧ u.2.2 z w.2.2 then False else u.1 i z,
   fun i z => if i = w.2.1 ∧ ¬ u.2.2 z w.2.2 then True else u.2.1 i z, u.2.2)

noncomputable def read (u : Triple X) (w : Witness X) (z : X) : Prop :=
  if u.2.2 z w.2.2 then u.1 w.1 z else u.2.1 w.2.1 z

lemma recover (u : Triple X) (w : Witness X) (b : X → Prop) (hf : Forced u w) :
    restore (write u w b) w = u := by
  apply Prod.ext
  · funext i z
    by_cases h : i = w.1 ∧ u.2.2 z w.2.2
    · obtain ⟨rfl, ht⟩ := h
      simp [restore, write, ht, (hf z).1 ht]
    · simp [restore, write, h]
  · apply Prod.ext
    · funext i z
      by_cases h : i = w.2.1 ∧ ¬ u.2.2 z w.2.2
      · obtain ⟨rfl, ht⟩ := h
        simp [restore, write, ht, (hf z).2 ht]
      · simp [restore, write, h]
    · rfl

lemma extract (u : Triple X) (w : Witness X) (b : X → Prop) :
    read (write u w b) w = b := by
  funext z
  by_cases h : u.2.2 z w.2.2 <;> simp [read, write, h]

noncomputable def encode (p : Bad X × (X → Prop)) : Witness X × Triple X :=
  (witness p.1, write p.1.val (witness p.1) p.2)

lemma inj : Function.Injective (encode (X := X)) := by
  rintro ⟨u, b⟩ ⟨v, c⟩ h
  have hr := congrArg (fun y => restore y.2 y.1) h
  have hb := congrArg (fun y => read y.2 y.1) h
  dsimp only [encode, witness] at hr hb
  rw [recover _ _ _ (Classical.choose_spec (forced u)),
    recover _ _ _ (Classical.choose_spec (forced v))] at hr
  rw [extract, extract] at hb
  exact Prod.ext (Subtype.ext hr) hb

lemma count (n : ℕ) :
    Nat.card (Bad (Fin n)) * 2^n ≤ n^3 * Nat.card (Triple (Fin n)) := by
  have h := Nat.card_le_card_of_injective _ (inj (X := Fin n))
  rw [Nat.card_prod, Nat.card_fun, Nat.card_fin, Nat.card_eq_fintype_card (α := Prop),
    Fintype.card_prop, Nat.card_prod] at h
  have hw : Nat.card (Witness (Fin n)) = n^3 := by
    unfold Witness
    rw [Nat.card_prod, Nat.card_prod, Nat.card_fin]
    ring
  exact hw ▸ h

lemma bound (n : ℕ) : failureFraction n ≤ (n : ℝ)^3 / 2^n := by
  have h : 0 < Nat.card (Triple (Fin n)) := Nat.card_pos
  unfold failureFraction
  rw [div_le_div_iff₀ (by exact_mod_cast h) (by positivity)]
  exact_mod_cast count n

end MixedRelations

open MixedRelations

theorem OMA.solution : type_of% @OMA.S_mo_187535.main := by
  refine ⟨fun _ r s t => ⟨left r s t, right r s t⟩, fun _ => equality,
    fun _ => fixedPair, fun _ => fixedFirst, exampleBad, bound, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)) ?_ bound
  intro n
  change 0 ≤ failureFraction n
  unfold failureFraction
  positivity

