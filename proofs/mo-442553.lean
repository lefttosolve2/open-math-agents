import OMAStatements.S_mo_442553
import Mathlib

/-!
Part 1 (compact spaces): the canonical map is injective (separate two quasicomponents by a clopen
set and use the two-class discrete quotient of that set), surjective (Mathlib's
`DiscreteQuotient.exists_of_compat`) and continuous; a continuous bijection from a compact space
(the quotient) to a Hausdorff space (a subspace of a product of discrete spaces) is a homeomorphism.

Part 2 (surjectivity can fail): the space of countable ordinals `ω₁` with its order topology.
In every discrete quotient exactly one class contains a final segment (otherwise an increasing
sequence jumping between classes would converge to its supremum, which is a countable ordinal,
contradicting openness of the class of the limit). Choosing that class for every discrete quotient
gives a compatible family, and no point maps to it: for a point `x` the clopen set `Iic x` gives a
discrete quotient in which `x` is not in the class of the final segment.
-/

namespace OMA.P_mo_442553

open Set

abbrev W : Type := (Cardinal.aleph 1).ord.ToType

instance : NoMaxOrder W := Cardinal.noMaxOrder (Cardinal.aleph0_le_aleph 1)

instance : Nonempty W := Cardinal.nonempty_ord_toType (Cardinal.aleph_pos 1).ne'

lemma bdd (z : ℕ → W) : BddAbove (range z) := by
  by_contra h
  have hcof : IsCofinal (range z) := by
    intro a
    rw [not_bddAbove_iff] at h
    obtain ⟨b, ⟨n, rfl⟩, hb⟩ := h a
    exact ⟨z n, ⟨n, rfl⟩, hb.le⟩
  have h1 := Order.cof_le hcof
  rw [Ordinal.cof_toType, Cardinal.isRegular_aleph_one.cof_ord] at h1
  have h2 : Cardinal.mk (range z) ≤ Cardinal.aleph0 := by
    have : Countable (range z) := (Set.countable_range z).to_subtype
    exact Cardinal.mk_le_aleph0
  exact absurd (h1.trans h2) (not_le.2 Cardinal.aleph0_lt_aleph_one)

noncomputable instance instTopW : TopologicalSpace W := Preorder.topology W

instance : OrderTopology W := ⟨rfl⟩

lemma tail (Q : DiscreteQuotient W) : ∃ q : Q, ∃ b : W, ∀ x, b < x → Q.proj x = q := by
  by_contra H
  push Not at H
  choose step hstep1 hstep2 using fun x : W => H (Q.proj x) x
  let x0 : W := Classical.arbitrary W
  let z : ℕ → W := fun n => step^[n] x0
  have hz : ∀ n, z (n + 1) = step (z n) := fun n => Function.iterate_succ_apply' step n x0
  have hmono : Monotone z := monotone_nat_of_le_succ fun n => by
    rw [hz]
    exact (hstep1 _).le
  have hne := bdd z
  obtain ⟨a, ha⟩ : ∃ a, IsLUB (range z) a :=
    ⟨wellFounded_lt.min (upperBounds (range z)) hne, wellFounded_lt.min_mem _ hne,
      fun b hb => not_lt.1 (fun hlt => wellFounded_lt.not_lt_min (upperBounds (range z)) hb hlt)⟩
  have ht := tendsto_atTop_isLUB hmono ha
  have hopen : IsOpen (Q.proj ⁻¹' {Q.proj a}) := Q.isOpen_preimage _
  have hev := ht.eventually (hopen.mem_nhds (Set.mem_singleton _))
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 hev
  have e1 : Q.proj (z N) = Q.proj a := hN N le_rfl
  have e2 : Q.proj (z (N + 1)) = Q.proj a := hN (N + 1) (Nat.le_succ N)
  rw [hz] at e2
  exact hstep2 (z N) (e2.trans e1.symm)

noncomputable def fam (Q : DiscreteQuotient W) : Q := Classical.choose (tail Q)

lemma fam_spec (Q : DiscreteQuotient W) : ∃ b : W, ∀ x, b < x → Q.proj x = fam Q :=
  Classical.choose_spec (tail Q)

lemma fam_unique (Q : DiscreteQuotient W) (q : Q) (h : ∃ b : W, ∀ x, b < x → Q.proj x = q) :
    q = fam Q := by
  obtain ⟨b1, h1⟩ := h
  obtain ⟨b2, h2⟩ := fam_spec Q
  obtain ⟨x, hx⟩ := exists_gt (max b1 b2)
  rw [← h1 x (lt_of_le_of_lt (le_max_left _ _) hx), h2 x (lt_of_le_of_lt (le_max_right _ _) hx)]

lemma fam_compat (A B : DiscreteQuotient W) (h : A ≤ B) :
    DiscreteQuotient.ofLE h (fam A) = fam B := by
  apply fam_unique
  obtain ⟨b, hb⟩ := fam_spec A
  exact ⟨b, fun x hx => by rw [← hb x hx, DiscreteQuotient.ofLE_proj]⟩

end OMA.P_mo_442553

open OMA.P_mo_442553 Set in
theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  refine ⟨fun X _ _ => ?_, ⟨W, instTopW, fun hsurj => ?_⟩⟩
  · have inj : Function.Injective (OMA.S_mo_442553.canonical (X := X)) := by
      intro q1 q2 h
      induction q1, q2 using Quotient.inductionOn₂ with
      | h x y =>
        apply Quotient.sound
        intro U hU
        have e := congrFun (congrArg Subtype.val h) (DiscreteQuotient.ofIsClopen hU)
        exact Quotient.exact' e
    have surj : Function.Surjective (OMA.S_mo_442553.canonical (X := X)) := by
      intro a
      obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat a.1 a.2
      exact ⟨Quotient.mk _ x, Subtype.ext (funext hx)⟩
    have cont : Continuous (OMA.S_mo_442553.canonical (X := X)) := by
      unfold OMA.S_mo_442553.canonical
      refine Continuous.quotient_lift ?_ _
      unfold OMA.S_mo_442553.pointFamily
      exact Continuous.subtype_mk (continuous_pi fun Q => Q.proj_continuous) _
    exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨inj, surj⟩) cont, rfl⟩
  · obtain ⟨q, hq⟩ := hsurj ⟨fam, fam_compat⟩
    induction q using Quotient.inductionOn with
    | h x =>
      have hx : ∀ Q, Q.proj x = fam Q := fun Q => congrFun (congrArg Subtype.val hq) Q
      have hcl : IsClopen (Iic x) := ⟨isClosed_Iic, by rw [← Order.Iio_succ]; exact isOpen_Iio⟩
      obtain ⟨b, hb⟩ := fam_spec (DiscreteQuotient.ofIsClopen hcl)
      obtain ⟨y, hy⟩ := exists_gt (max b x)
      have e : (DiscreteQuotient.ofIsClopen hcl).proj y = (DiscreteQuotient.ofIsClopen hcl).proj x := by
        rw [hb y (lt_of_le_of_lt (le_max_left _ _) hy), hx]
      have hrel : (y ∈ Iic x ↔ x ∈ Iic x) := Quotient.exact' e
      have hyx : x < y := lt_of_le_of_lt (le_max_right _ _) hy
      exact (not_le.2 hyx) (hrel.2 (le_refl x))
