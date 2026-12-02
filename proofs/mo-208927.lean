import OMAStatements.S_mo_208927
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
import Mathlib.Order.Filter.Ultrafilter.Basic

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_208927.main) := by
  intro h
  let A := alternatingGroup (Fin 5)
  have hc : 5 ≤ Nat.card (Fin 5) := by simp
  have : IsSimpleGroup A := alternatingGroup.isSimpleGroup hc
  obtain ⟨g, hg⟩ := exists_ne (1 : A)
  have ex (x : ℕ → A) : ∃ a : A, ∀ᶠ i in Filter.hyperfilter ℕ, x i = a :=
    Ultrafilter.eventually_exists_iff.1 (.of_forall fun i => ⟨x i, rfl⟩)
  have uniq {x : ℕ → A} {a b : A} (ha : ∀ᶠ i in Filter.hyperfilter ℕ, x i = a)
      (hb : ∀ᶠ i in Filter.hyperfilter ℕ, x i = b) : a = b :=
    ((ha.and hb).mono fun _ ⟨h1, h2⟩ => h1.symm.trans h2).exists.choose_spec
  let φ : (ℕ → A) →* A := ⟨⟨fun x => (ex x).choose,
    uniq (ex 1).choose_spec (.of_forall fun _ => rfl)⟩,
    fun x y => uniq (ex (x * y)).choose_spec (((ex x).choose_spec.and (ex y).choose_spec).mono fun _ ⟨hx, hy⟩ => by simp [hx, hy])⟩
  obtain ⟨s, hs⟩ := h A (commutator_alternatingGroup_eq_top hc) φ.ker (Subgroup.finiteIndex_ker φ)
  let x : ℕ → A := fun i => if i ∈ s then 1 else g
  have hx : φ x = g := uniq (ex x).choose_spec (Filter.Eventually.mono s.finite_toSet.compl_mem_hyperfilter fun _ hi => by simp [x, hi])
  exact hg (hx ▸ hs x fun _ hi => by simp [x, hi])
