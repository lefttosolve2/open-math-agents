import OMAStatements.S_mo_442553
import Mathlib

namespace OMA.S_mo_442553.Aux

structure CS where
  s : Set ℝ
  c : s.Countable

def lim (A : ℕ → CS) : CS := ⟨⋃ n, (A n).s, Set.countable_iUnion fun n => (A n).c⟩

instance topCS : TopologicalSpace CS where
  IsOpen U := ∀ A : ℕ → CS, (∀ n, (A n).s ⊆ (A (n + 1)).s) → lim A ∈ U → ∃ N, ∀ n, N ≤ n → A n ∈ U
  isOpen_univ := fun _ _ _ => ⟨0, fun _ _ => trivial⟩
  isOpen_inter := by
    intro U V hU hV A hA hl
    obtain ⟨N1, h1⟩ := hU A hA hl.1
    obtain ⟨N2, h2⟩ := hV A hA hl.2
    exact ⟨max N1 N2, fun n hn => ⟨h1 n (le_trans (le_max_left _ _) hn),
      h2 n (le_trans (le_max_right _ _) hn)⟩⟩
  isOpen_sUnion := by
    intro S hS A hA hl
    obtain ⟨U, hU, hlU⟩ := hl
    obtain ⟨N, hN⟩ := hS U hU A hA hlU
    exact ⟨N, fun n hn => ⟨U, hU, hN n hn⟩⟩

lemma isOpen_iff (U : Set CS) : IsOpen U ↔ ∀ A : ℕ → CS, (∀ n, (A n).s ⊆ (A (n + 1)).s) →
    lim A ∈ U → ∃ N, ∀ n, N ≤ n → A n ∈ U := Iff.rfl

lemma isClopen_down (A' : CS) : IsClopen {B : CS | B.s ⊆ A'.s} := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [isOpen_iff]
    intro A hA hl
    have hl' : ¬ (⋃ n, (A n).s) ⊆ A'.s := hl
    rw [Set.not_subset] at hl'
    obtain ⟨x, hx, hxA⟩ := hl'
    obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hx
    refine ⟨m, fun n hn hmem => hxA (hmem ?_)⟩
    have hmono : Monotone (fun n => (A n).s) := monotone_nat_of_le_succ hA
    exact hmono hn hm
  · rw [isOpen_iff]
    intro A hA hl
    exact ⟨0, fun n _ => (Set.subset_iUnion (fun n => (A n).s) n).trans hl⟩

lemma exists_tail (Q : DiscreteQuotient CS) :
    ∃ c : Q, ∃ A₀ : CS, ∀ B : CS, A₀.s ⊆ B.s → Q.proj B = c := by
  by_contra hne
  push Not at hne
  have h : ∀ A : CS, ∃ B : CS, A.s ⊆ B.s ∧ Q.proj B ≠ Q.proj A := fun A => hne (Q.proj A) A
  choose g hg1 hg2 using h
  let A : ℕ → CS := fun n => g^[n] ⟨∅, Set.countable_empty⟩
  have hstep : ∀ n, A (n + 1) = g (A n) := fun n => Function.iterate_succ_apply' g n _
  have hmono : ∀ n, (A n).s ⊆ (A (n + 1)).s := fun n => by rw [hstep]; exact hg1 _
  have hopen : IsOpen (Q.proj ⁻¹' {Q.proj (lim A)}) := Q.isOpen_preimage _
  obtain ⟨N, hN⟩ := (isOpen_iff _).1 hopen A hmono rfl
  have h1 : Q.proj (A N) = Q.proj (lim A) := hN N le_rfl
  have h2 : Q.proj (A (N + 1)) = Q.proj (lim A) := hN (N + 1) (Nat.le_succ N)
  exact hg2 (A N) (by rw [← hstep, h2, h1])

noncomputable def fam : ProDiscrete CS :=
  ⟨fun Q => Classical.choose (exists_tail Q), by
    intro A B h
    obtain ⟨A1, h1⟩ := Classical.choose_spec (exists_tail A)
    obtain ⟨A2, h2⟩ := Classical.choose_spec (exists_tail B)
    let C : CS := ⟨A1.s ∪ A2.s, A1.c.union A2.c⟩
    show DiscreteQuotient.ofLE h (Classical.choose (exists_tail A)) =
      Classical.choose (exists_tail B)
    rw [← h1 C Set.subset_union_left, ← h2 C Set.subset_union_right]
    exact DiscreteQuotient.ofLE_proj h C⟩

lemma not_surj : ¬ Function.Surjective (canonical (X := CS)) := by
  intro hs
  obtain ⟨q, hq⟩ := hs fam
  induction q using Quotient.inductionOn with
  | _ A =>
    have hcl : IsClopen {B : CS | B.s ⊆ A.s} := isClopen_down A
    have h1 : (DiscreteQuotient.ofIsClopen hcl).proj A = fam.1 (DiscreteQuotient.ofIsClopen hcl) :=
      congrArg (fun a => a.1 (DiscreteQuotient.ofIsClopen hcl)) hq
    obtain ⟨A0, h0⟩ := Classical.choose_spec (exists_tail (DiscreteQuotient.ofIsClopen hcl))
    obtain ⟨x, hx⟩ : ∃ x : ℝ, x ∉ A.s := by
      by_contra hcon
      push Not at hcon
      exact Cardinal.not_countable_real (A.c.mono (fun x _ => hcon x))
    let C : CS := ⟨A0.s ∪ {x}, A0.c.union (Set.countable_singleton x)⟩
    have h2 : (DiscreteQuotient.ofIsClopen hcl).proj C = (DiscreteQuotient.ofIsClopen hcl).proj A :=
      (h0 C Set.subset_union_left).trans h1.symm
    have h3 : C ∈ {B : CS | B.s ⊆ A.s} ↔ A ∈ {B : CS | B.s ⊆ A.s} := Quotient.exact h2
    exact hx (h3.2 (Set.Subset.refl _) (Or.inr rfl))

end OMA.S_mo_442553.Aux

theorem OMA.solution : type_of% @OMA.S_mo_442553.main := by
  refine ⟨?_, ⟨OMA.S_mo_442553.Aux.CS, OMA.S_mo_442553.Aux.topCS, OMA.S_mo_442553.Aux.not_surj⟩⟩
  intro X _ _
  have hcont : Continuous (OMA.S_mo_442553.canonical (X := X)) :=
    Continuous.quotient_lift
      (Continuous.subtype_mk (continuous_pi fun Q => Q.proj_continuous) _) _
  have hinj : Function.Injective (OMA.S_mo_442553.canonical (X := X)) := by
    intro q1 q2 h
    induction q1 using Quotient.inductionOn with
    | _ x =>
      induction q2 using Quotient.inductionOn with
      | _ y =>
        apply Quotient.sound
        intro U hU
        have h' := congrArg (fun a => a.1 (DiscreteQuotient.ofIsClopen hU)) h
        exact Quotient.exact h'
  have hsurj : Function.Surjective (OMA.S_mo_442553.canonical (X := X)) := by
    intro a
    obtain ⟨x, hx⟩ := DiscreteQuotient.exists_of_compat a.1 a.2
    exact ⟨Quotient.mk _ x, Subtype.ext (funext hx)⟩
  exact ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ ⟨hinj, hsurj⟩) hcont, rfl⟩
