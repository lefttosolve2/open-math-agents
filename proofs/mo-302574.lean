import OMAStatements.S_mo_302574
import Mathlib

-- Problem mo-302574: the condition of the question does not force N to be a quotient of M.
-- Upstream: statements/mo-302574.lean (declaration OMA.S_mo_302574.main)
--
-- Counterexample from the MathOverflow answer, on Fin 3 = {A, B, C} = {0, 1, 2}:
-- N has bases {0} and {1} (so 2 is a loop), M has bases {0, 1} and {0, 2}.
-- Every set is finite, so each claim reduces to a decidable statement about Finsets.

namespace OMA.Mo302574

open OMA.S_mo_302574

lemma forall_set (P : Set (Fin 3) → Prop) : (∀ X, P X) ↔ ∀ X : Finset (Fin 3), P ↑X :=
  ⟨fun h X => h _, fun h X => by simpa using h (Set.toFinite X).toFinset⟩

/-- The matroid on `Fin 3` whose bases are the members of `S`. -/
noncomputable def mk (S : Finset (Finset (Fin 3))) (hne : S.Nonempty)
    (hex : ∀ X ∈ S, ∀ Y ∈ S, ∀ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ S) :
    Matroid (Fin 3) :=
  Matroid.ofIsBaseOfFinite (E := Set.univ) Set.finite_univ (fun B => ∃ s ∈ S, B = ↑s)
    (by obtain ⟨s, hs⟩ := hne; exact ⟨↑s, s, hs, rfl⟩)
    (by
      rintro _ _ ⟨X, hX, rfl⟩ ⟨Y, hY, rfl⟩ a ha
      have ha' : a ∈ X \ Y := by simpa using ha
      obtain ⟨b, hb, hbS⟩ := hex X hX Y hY a ha'
      refine ⟨b, by simpa using hb, _, hbS, ?_⟩
      ext x
      simp [and_comm])
    (by intros; exact Set.subset_univ _)

variable (S : Finset (Finset (Fin 3))) (hne : S.Nonempty)
    (hex : ∀ X ∈ S, ∀ Y ∈ S, ∀ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ S)

lemma mk_E : (mk S hne hex).E = Set.univ := rfl

lemma mk_isBase (B : Finset (Fin 3)) : (mk S hne hex).IsBase ↑B ↔ B ∈ S := by
  change (∃ s ∈ S, (↑B : Set (Fin 3)) = ↑s) ↔ _
  constructor
  · rintro ⟨s, hs, e⟩; rwa [Finset.coe_inj.mp e]
  · intro h; exact ⟨B, h, rfl⟩

lemma mk_isBase_set (B : Set (Fin 3)) : (mk S hne hex).IsBase B ↔ ∃ s ∈ S, B = ↑s := Iff.rfl

lemma mk_indep (X : Finset (Fin 3)) : (mk S hne hex).Indep ↑X ↔ ∃ s ∈ S, X ⊆ s := by
  rw [Matroid.indep_iff]
  constructor
  · rintro ⟨B, hB, hXB⟩
    obtain ⟨s, hs, rfl⟩ := (mk_isBase_set S hne hex B).mp hB
    exact ⟨s, hs, by exact_mod_cast hXB⟩
  · rintro ⟨s, hs, hXs⟩
    exact ⟨↑s, (mk_isBase S hne hex s).mpr hs, by exact_mod_cast hXs⟩

lemma mk_spanning (X : Finset (Fin 3)) : (mk S hne hex).Spanning ↑X ↔ ∃ s ∈ S, s ⊆ X := by
  rw [Matroid.spanning_iff_exists_isBase_subset (by simp [mk_E])]
  constructor
  · rintro ⟨B, hB, hBX⟩
    obtain ⟨s, hs, rfl⟩ := (mk_isBase_set S hne hex B).mp hB
    exact ⟨s, hs, by exact_mod_cast hBX⟩
  · rintro ⟨s, hs, hsX⟩
    exact ⟨↑s, (mk_isBase S hne hex s).mpr hs, by exact_mod_cast hsX⟩

lemma mk_isCircuit (C : Finset (Fin 3)) : (mk S hne hex).IsCircuit ↑C ↔
    (¬ ∃ s ∈ S, C ⊆ s) ∧ ∀ I : Finset (Fin 3), I ⊂ C → ∃ s ∈ S, I ⊆ s := by
  rw [Matroid.isCircuit_iff_forall_ssubset, Matroid.dep_iff, mk_indep, mk_E]
  simp only [Set.subset_univ, and_true]
  apply and_congr Iff.rfl
  constructor
  · intro h I hI
    rw [← mk_indep]
    exact h (by exact_mod_cast hI)
  · intro h I hI
    have hfin : I.Finite := (Set.toFinite I)
    have : I = ↑hfin.toFinset := by simp
    rw [this, mk_indep]
    apply h
    rw [← Finset.coe_ssubset]
    simpa using hI

def SN : Finset (Finset (Fin 3)) := {{0}, {1}}
def SM : Finset (Finset (Fin 3)) := {{0, 1}, {0, 2}}

lemma hneN : SN.Nonempty := ⟨{0}, by decide⟩
lemma hneM : SM.Nonempty := ⟨{0, 1}, by decide⟩
lemma hexN : ∀ X ∈ SN, ∀ Y ∈ SN, ∀ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ SN := by
  decide
lemma hexM : ∀ X ∈ SM, ∀ Y ∈ SM, ∀ a ∈ X \ Y, ∃ b ∈ Y \ X, insert b (X.erase a) ∈ SM := by
  decide

noncomputable def N : Matroid (Fin 3) := mk SN hneN hexN
noncomputable def M : Matroid (Fin 3) := mk SM hneM hexM

lemma cond : Condition M N := by
  have key : ∀ X Y : Finset (Fin 3), X ⊆ Y → (∃ s ∈ SN, X ⊆ s) → (∃ s ∈ SM, s ⊆ Y) →
      (∃ s ∈ SM, X ⊆ s) ∧ (∃ s ∈ SN, s ⊆ Y) := by decide
  intro X Y hXY hX hY
  obtain ⟨X, rfl⟩ : ∃ X' : Finset (Fin 3), X = ↑X' := ⟨(Set.toFinite X).toFinset, by simp⟩
  obtain ⟨Y, rfl⟩ : ∃ Y' : Finset (Fin 3), Y = ↑Y' := ⟨(Set.toFinite Y).toFinset, by simp⟩
  rw [Finset.coe_subset] at hXY
  rw [N, mk_indep] at hX
  rw [M, mk_spanning] at hY
  rw [M, mk_indep, N, mk_spanning]
  exact key X Y hXY hX hY

lemma not_quot : ¬ IsQuotient N M := by
  intro h
  have hC : M.IsCircuit ↑({1, 2} : Finset (Fin 3)) := by
    rw [M, mk_isCircuit]
    decide
  obtain ⟨C', hC', h1, hsub⟩ := h _ hC 1 (by simp)
  have hfin : C'.Finite := Set.toFinite C'
  have e : C' = ↑hfin.toFinset := by simp
  rw [e] at hC' h1 hsub
  rw [N, mk_isCircuit] at hC'
  rw [Finset.coe_subset] at hsub
  rw [Finset.mem_coe] at h1
  revert hC' h1 hsub
  generalize hfin.toFinset = D
  revert D
  decide

theorem main_proof : ¬ ∀ (α : Type) [Finite α] (M N : Matroid α), M.E = Set.univ →
    N.E = Set.univ → Condition M N → IsQuotient N M := by
  intro h
  exact not_quot (h (Fin 3) M N rfl rfl cond)

end OMA.Mo302574

theorem OMA.solution : type_of% @OMA.S_mo_302574.main := OMA.Mo302574.main_proof
