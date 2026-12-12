import OMAStatements.S_mo_353013
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Recovering exact covers from optimal circuit bases

Source https://mathoverflow.net/questions/353013 by anthony mann.
Proof by @kimihiro64.

If a circuit uses one new edge it uses all N, forcing every old vertex
to be covered an odd number of times. Weight at most 4N/3 forces exactly
one incidence per old vertex. A minimal spanning subset and a one-vector
exchange show why an arbitrary optimum must reveal a short circuit when
one exists, even in the presence of ties.
-/

open Set Submodule
noncomputable section
namespace OMA.S_mo_353013

section
variable {E : Type*} [Fintype E] {C : (E → Bit) → Prop}

/-- Remove redundant generators without increasing weight. -/
lemma extract {A : Finset (E → Bit)} (h : Generates C A) :
    ∃ B, IsBasisOf C B ∧ total B ≤ total A := by
  classical
  obtain ⟨b, hb, he, hi⟩ := exists_linearIndependent Bit (A : Set (E → Bit))
  have hfin : b.Finite := A.finite_toSet.subset hb
  have hs : hfin.toFinset ⊆ A := fun _ hx => hb (hfin.mem_toFinset.mp hx)
  refine ⟨hfin.toFinset, ⟨⟨fun x hx => h.1 x (hs hx), ?_⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [hfin.coe_toFinset, he]
    exact h.2 x hx
  · change LinearIndependent Bit (@Subtype.val _ (fun x => x ∈ (hfin.toFinset : Set (E → Bit))))
    rw [hfin.coe_toFinset]
    exact hi
  · exact Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

lemma has_optimum (C : (E → Bit) → Prop) : ∃ B, Optimal C B := by
  classical
  let A := Finset.univ.filter C
  have hA : Generates C A := by
    constructor
    · exact fun _ hx => (Finset.mem_filter.mp hx).2
    · exact fun x hx => subset_span (show x ∈ (A : Set (E → Bit)) from
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
  obtain ⟨B, hB, _⟩ := extract hA
  let F := Finset.univ.filter (IsBasisOf C)
  obtain ⟨M, hM, hmin⟩ := F.exists_min_image total
    ⟨B, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hB⟩⟩
  exact ⟨M, (Finset.mem_filter.mp hM).2,
    fun A h => hmin A (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)⟩

end

section
variable {E : Type*}

lemma active_in_span {A : Finset (E → Bit)} {x : E → Bit} {j : E}
    (hx : x ∈ span Bit (A : Set (E → Bit))) (hj : x j ≠ 0) :
    ∃ y ∈ A, y j ≠ 0 := by
  by_contra h
  apply hj
  clear hj
  induction hx using Submodule.span_induction with
  | mem y hy => exact Classical.byContradiction fun h' => h ⟨y, hy, h'⟩
  | zero => rfl
  | add y z _ _ hy hz => simp only [Pi.add_apply, hy, hz, add_zero]
  | smul a y _ hy => simp only [Pi.smul_apply, hy, smul_zero]

lemma bit_one {z : Bit} (h : z ≠ 0) : z = 1 := by
  change ZMod 2 at z
  fin_cases z <;> first | rfl | exact False.elim (h rfl)
end

section
variable {E : Type*} [Fintype E] {C : (E → Bit) → Prop}

/-- Some member of every optimal basis uses the distinguished edge
and costs at most as much as the given circuit using that edge. -/
lemma exchange {B : Finset (E → Bit)} (hb : Optimal C B)
    {x : E → Bit} (hx : C x) {j : E} (hj : x j ≠ 0) :
    ∃ y ∈ B, y j ≠ 0 ∧ weight y ≤ weight x := by
  classical
  let F := B.powerset.filter (fun A : Finset (E → Bit) =>
    x ∈ span Bit (↑A : Set (E → Bit)))
  have hB : B ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_powerset.mpr (Finset.Subset.refl B), hb.1.1.2 x hx⟩
  obtain ⟨A, hA, hm⟩ := F.exists_min_image Finset.card ⟨B, hB⟩
  obtain ⟨hsub, hxA⟩ := Finset.mem_filter.mp hA
  have hs : A ⊆ B := Finset.mem_powerset.mp hsub
  obtain ⟨y, hy, hyj⟩ := active_in_span hxA hj
  have hyB := hs hy
  refine ⟨y, hyB, hyj, ?_⟩
  have hn : x ∉ span Bit ((A.erase y : Finset _) : Set (E → Bit)) := by
    intro h
    have hmem : A.erase y ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr ((Finset.erase_subset _ _).trans hs), h⟩
    exact (Finset.card_erase_lt_of_mem hy).not_ge (hm _ hmem)
  have hi : x ∈ span Bit (insert y (↑(A.erase y) : Set (E → Bit))) := by
    rw [← Finset.coe_insert, Finset.insert_erase hy]
    exact hxA
  obtain ⟨a, z, hz, he⟩ := mem_span_insert.mp hi
  have ha : a ≠ 0 := by
    intro h
    rw [h, zero_smul, zero_add] at he
    exact hn (he.symm ▸ hz)
  rw [bit_one ha, one_smul] at he
  let D := insert x (B.erase y)
  have hd : Generates C D := by
    constructor
    · intro b h
      rcases Finset.mem_insert.mp h with rfl | h'
      · exact hx
      · exact hb.1.1.1 b (Finset.mem_erase.mp h').2
    · have hle : span Bit (B : Set (E → Bit)) ≤ span Bit (D : Set (E → Bit)) := by
        apply span_le.mpr
        intro b h
        by_cases hby : b = y
        · subst b
          have hz' : z ∈ span Bit (D : Set (E → Bit)) := by
            apply span_mono _ hz
            intro v hv
            obtain ⟨hne, hv'⟩ := Finset.mem_erase.mp hv
            exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hne, hs hv'⟩)
          have hx' : x ∈ span Bit (D : Set (E → Bit)) :=
            subset_span (Finset.mem_insert_self _ _)
          have hsub' := (span Bit (D : Set (E → Bit))).sub_mem hx' hz'
          rw [he, add_sub_cancel_right] at hsub'
          exact hsub'
        · apply subset_span
          exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hby, h⟩)
      exact fun v hv => hle (hb.1.1.2 v hv)
  obtain ⟨B', hb', hcost⟩ := extract hd
  have hle : total B ≤ total D := (hb.2 _ hb').trans hcost
  have heq : total (B.erase y) + weight y = total B := Finset.sum_erase_add B weight hyB
  have hub : total D ≤ weight x + total (B.erase y) := by
    by_cases h : x ∈ B.erase y
    · unfold D
      rw [Finset.insert_eq_of_mem h]
      exact Nat.le_add_left _ _
    · exact le_of_eq (Finset.sum_insert h)
  omega
end

section
variable {n : ℕ} {E : Type*} (T : E → Finset (Fin (n + 3)))

lemma triple_size (ht : ∀ e, (T e).card = 3) :
    ∀ e, (augmented T e).card = 3 := by
  rintro (e | j)
  · rw [augmented, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj h), ht]
  · simp [augmented]

lemma simple (ht : Function.Injective T) : Function.Injective (augmented T) := by
  rintro (e | i) (f | j) h
  · have hin : Function.Injective (Sum.inl : Fin (n + 3) → Fin (n + 3) ⊕ Fin (n + 3)) :=
      fun _ _ he => Sum.inl.inj he
    exact congrArg Sum.inl (ht (Finset.image_injective hin h))
  · have hm : Sum.inr j ∈ augmented T (.inl e) := by rw [h]; simp [augmented]
    simp [augmented] at hm
  · have hm : Sum.inr i ∈ augmented T (.inl f) := by rw [← h]; simp [augmented]
    simp [augmented] at hm
  · have hm : Sum.inl i ∈ augmented T (.inr j) := by rw [← h]; simp [augmented]
    simp [augmented] at hm
    exact congrArg Sum.inr hm

variable [Fintype E] (x : E ⊕ Fin (n + 3) → Bit)

lemma old_row (i : Fin (n + 3)) :
    (∑ e, if Sum.inl i ∈ augmented T e then x e else 0) =
      (∑ e : E, if i ∈ T e then x (.inl e) else 0) + x (.inr i) := by
  rw [Fintype.sum_sum_type]
  simp [augmented]

lemma tag_row (i : Fin (n + 3)) :
    (∑ e, if Sum.inr (finRotate (n + 3) i) ∈ augmented T e then x e else 0) =
      x (.inr (finRotate (n + 3) i)) + x (.inr i) := by
  rw [Fintype.sum_sum_type]
  have hz : (∑ e : E, if Sum.inr (finRotate (n + 3) i) ∈ augmented T (.inl e)
      then x (.inl e) else 0) = 0 := by simp [augmented]
  rw [hz, zero_add]
  calc
    _ = ∑ j : Fin (n + 3), ((if finRotate (n + 3) i = j then x (.inr j) else 0) +
        if i = j then x (.inr j) else 0) := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases h : i = j
      · subst j
        simp [augmented]
      · simp [augmented, h]
    _ = _ := by rw [Finset.sum_add_distrib, Fintype.sum_ite_eq, Fintype.sum_ite_eq]

lemma tag_constant (hc : Circuit (augmented T) x) (i : Fin (n + 3)) :
    x (.inr i) = x (.inr 0) := by
  have step (j : Fin (n + 3)) : x (.inr (finRotate (n + 3) j)) = x (.inr j) := by
    have h := hc (.inr (finRotate (n + 3) j))
    rw [tag_row] at h
    exact (eq_neg_of_add_eq_zero_left h).trans (ZMod.neg_eq_self_mod_two _)
  obtain ⟨k, hk⟩ := i
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : k < n + 2 := by omega
    have hr := step ⟨k, by omega⟩
    rw [finRotate_of_lt hh] at hr
    exact hr.trans (ih (by omega))
end

section
variable {n : ℕ} {E : Type*} (T : E → Finset (Fin (n + 3)))

lemma count_triples (ht : ∀ e, (T e).card = 3) (s : Finset E) :
    (∑ v, (s.filter fun e => v ∈ T e).card) = 3 * s.card := by
  simp_rw [Finset.card_filter]
  rw [Finset.sum_comm]
  have he (e : E) : (∑ v, if v ∈ T e then 1 else 0) = 3 := by
    rw [← Finset.card_filter]
    have h : Finset.univ.filter (fun v => v ∈ T e) = T e := by ext; simp
    rw [h, ht]
  simp_rw [he]
  simp [Nat.mul_comm]

def flagged (m : ℕ) [DecidableEq E] (s : Finset E) : E ⊕ Fin (m + 3) → Bit :=
  Sum.elim (fun e => if e ∈ s then 1 else 0) (fun _ => 1)

variable [Fintype E] [DecidableEq E]

lemma flag_weight (s : Finset E) : weight (flagged n s) = s.card + (n + 3) := by
  rw [weight, Fintype.sum_sum_type]
  have he (e : E) : (flagged n s (.inl e)).val = if e ∈ s then 1 else 0 := by
    by_cases h : e ∈ s <;> simp [flagged, h, ZMod.val_one]
  simp_rw [he]
  have h : Finset.univ.filter (fun e => e ∈ s) = s := by ext; simp
  rw [← Finset.card_filter, h]
  simp [flagged, ZMod.val_one]

lemma flag_row (s : Finset E) (i : Fin (n + 3)) :
    (∑ e : E, if i ∈ T e then flagged n s (.inl e) else 0) =
      ((s.filter fun e => i ∈ T e).card : Bit) := by
  calc
    _ = ∑ e : E, if e ∈ s then (if i ∈ T e then (1 : Bit) else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro e _
      by_cases h : e ∈ s <;> simp [flagged, h]
    _ = _ := by
      have h : Finset.univ.filter (fun e => e ∈ s) = s := by ext; simp
      rw [← Finset.sum_filter, h, Finset.sum_boole]

lemma encode (s : Finset E) (hs : ∀ v, (s.filter fun e => v ∈ T e).card = 1) :
    Circuit (augmented T) (flagged n s) := by
  have h : (1 : Bit) + 1 = 0 := by
    simpa only [ZMod.neg_eq_self_mod_two] using add_neg_cancel (1 : Bit)
  rintro (i | j)
  · rw [old_row, flag_row, hs, Nat.cast_one]
    exact h
  · obtain ⟨i, rfl⟩ := (finRotate (n + 3)).surjective j
    rw [tag_row]
    exact h

lemma decode (ht : ∀ e, (T e).card = 3) (x : E ⊕ Fin (n + 3) → Bit)
    (hc : Circuit (augmented T) x) (hj : x (.inr 0) ≠ 0)
    (hw : 3 * weight x ≤ 4 * (n + 3)) :
    ∀ v, ((Finset.univ.filter fun e : E => x (.inl e) ≠ 0).filter
      fun e => v ∈ T e).card = 1 := by
  let s := Finset.univ.filter fun e : E => x (.inl e) ≠ 0
  have he : x = flagged n s := by
    funext y
    cases y with
    | inl e =>
      by_cases h : x (.inl e) = 0
      · simp [flagged, s, h]
      · simp [flagged, s, bit_one h]
    | inr j => exact (tag_constant T x hc j).trans (bit_one hj)
  have hge (v : Fin (n + 3)) (_ : v ∈ Finset.univ) :
      1 ≤ (s.filter fun e => v ∈ T e).card := by
    have h := hc (.inl v)
    rw [he, old_row, flag_row] at h
    by_contra! hz
    have heq : (s.filter fun e => v ∈ T e).card = 0 := by omega
    rw [heq, Nat.cast_zero, zero_add] at h
    exact one_ne_zero h
  have hub := count_triples T ht s
  have hsum := Finset.sum_le_sum hge
  have hones : (∑ _ : Fin (n + 3), (1 : ℕ)) = n + 3 := by simp
  rw [he, flag_weight] at hw
  have heq : (∑ _ : Fin (n + 3), (1 : ℕ)) =
      ∑ v, (s.filter fun e => v ∈ T e).card := by omega
  exact fun v => ((Finset.sum_eq_sum_iff_of_le hge).mp heq v (Finset.mem_univ v)).symm
end

section
lemma reduction :
    ∀ (n : ℕ) (E : Type*) [Fintype E] (T : E → Finset (Fin (n + 3))),
      Function.Injective T → (∀ e, (T e).card = 3) →
      Function.Injective (augmented T) ∧
      (∀ e, (augmented T e).card = 3) ∧
      Fintype.card (Fin (n + 3) ⊕ Fin (n + 3)) = 2 * (n + 3) ∧
      Fintype.card (E ⊕ Fin (n + 3)) = Fintype.card E + (n + 3) ∧
      (∃ B, Optimal (Circuit (augmented T)) B) ∧
      ∀ B, Optimal (Circuit (augmented T)) B →
        B.card ≤ Fintype.card E + (n + 3) ∧
        (ExactCover T ↔ ∃ x ∈ B, x (.inr 0) ≠ 0 ∧ 3 * weight x ≤ 4 * (n + 3)) ∧
        ∀ x ∈ B, x (.inr 0) ≠ 0 → 3 * weight x ≤ 4 * (n + 3) →
          ∀ v, ((Finset.univ.filter fun e : E => x (.inl e) ≠ 0).filter
            fun e => v ∈ T e).card = 1 := by
  classical
  intro n E inst T hi ht
  refine ⟨simple T hi, triple_size T ht, by simp [two_mul], by simp,
    has_optimum _, ?_⟩
  intro B hb
  have readout (x) (hx : x ∈ B) := decode T ht x (hb.1.1.1 x hx)
  refine ⟨?_, ?_, readout⟩
  · have h := hb.1.2.fintype_card_le_finrank
    simpa [Module.finrank_pi] using h
  constructor
  · rintro ⟨s, hs⟩
    have hflag : flagged n s (.inr 0) ≠ 0 := one_ne_zero
    obtain ⟨y, hy, hj, hw⟩ := exchange hb (encode T s hs) hflag
    refine ⟨y, hy, hj, ?_⟩
    have hc := count_triples T ht s
    simp_rw [hs] at hc
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hc
    rw [flag_weight] at hw
    omega
  · rintro ⟨x, hx, hj, hw⟩
    exact ⟨_, readout x hx hj hw⟩
end

end OMA.S_mo_353013
end

open OMA.S_mo_353013 in
theorem OMA.solution : type_of% @OMA.S_mo_353013.main := by
  exact reduction
