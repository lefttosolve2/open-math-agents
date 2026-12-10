import OMAStatements.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Map

open OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

namespace OMA.P_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

lemma relImage_eq {α : Type*} (S : Set α) : relImage (fun x y : α => x = y) S = S := by
  ext y
  simp [relImage]

lemma applyFuncoid_eq_le {α : Type*} {F G : Filter α} (h : G ≤ F) :
    G ≤ applyFuncoid (fun x y : α => x = y) F := by
  refine le_iInf₂ fun S hS => ?_
  rw [relImage_eq]
  exact Filter.le_principal_iff.2 (h hS)

lemma finset_nat_bdd (m : Finset ℕ) : ∃ N : ℕ, ∀ i ∈ m, i < N := by
  classical
  refine Finset.induction_on m ⟨0, by simp⟩ ?_
  intro a s _ ⟨N, hN⟩
  refine ⟨max (a + 1) N, fun i hi => ?_⟩
  rcases Finset.mem_insert.1 hi with rfl | his
  · exact Nat.lt_of_lt_of_le (Nat.lt_succ_self i) (le_max_left _ _)
  · exact Nat.lt_of_lt_of_le (hN i his) (le_max_right _ _)

lemma counterexample_12_and_23 :
    let X : ℕ → Filter Bool := fun _ => Filter.principal ({true} : Set Bool)
    let f : (ℕ → Bool) → (ℕ → Bool) → Prop := fun x y => x = y
    item1 f X ≠ item2 f X ∧ item2 f X ≠ item3 f X := by
  classical
  intro X f
  let x₀ : ℕ → Bool := fun _ => true
  have hx1 : ({x₀} : Set (ℕ → Bool)) ∈ item1 f X := by
    have hmem : ({x₀} : Set (ℕ → Bool)) ∈ reloidalProd X := by
      have hle : reloidalProd X ≤ Filter.principal (Set.univ.pi fun _ : ℕ => ({true} : Set Bool)) :=
        iInf₂_le (fun _ => ({true} : Set Bool)) (fun _ => Filter.mem_principal_self _)
      have hset : Set.univ.pi (fun _ : ℕ => ({true} : Set Bool)) = {x₀} := by
        ext x
        simp [Set.mem_pi, funext_iff, x₀]
      rw [hset] at hle
      exact Filter.le_principal_iff.1 hle
    have hle : item1 f X ≤ Filter.principal (relImage f {x₀}) := iInf₂_le {x₀} hmem
    rw [relImage_eq] at hle
    exact Filter.le_principal_iff.1 hle
  have hx3 : ({x₀} : Set (ℕ → Bool)) ∈ item3 f X := by
    have hup : ({x₀} : Set (ℕ → Bool)) ∈ upFCDStaroidProd X := by
      intro L hL A hA
      refine ⟨x₀, ?_, Set.mem_singleton x₀⟩
      intro i _
      have hinter : ({true} ∩ A i) ∈ X i ⊓ L i :=
        Filter.inter_mem_inf (Filter.mem_principal_self _) (hA i)
      obtain ⟨b, hb1, hb2⟩ := (hL i).nonempty_of_mem hinter
      have hbt : b = true := Set.mem_singleton_iff.1 hb1
      simpa [x₀, hbt] using hb2
    have hle : item3 f X ≤ Filter.principal (relImage f {x₀}) := iInf₂_le {x₀} hup
    rw [relImage_eq] at hle
    exact Filter.le_principal_iff.1 hle
  let g : ℕ → ℕ → Bool := fun n i => if i = n then false else true
  let G : Filter (ℕ → Bool) := Filter.map g Filter.atTop
  have hG2 : G ≤ item2 f X := by
    apply applyFuncoid_eq_le
    refine le_iInf fun m => le_iInf fun A => le_iInf fun hA => ?_
    rw [Filter.le_principal_iff, Filter.mem_map]
    obtain ⟨N, hN⟩ := finset_nat_bdd m
    refine Filter.mem_atTop_sets.2 ⟨N, fun n hn i hi => ?_⟩
    have hine : i ≠ n := Nat.ne_of_lt (Nat.lt_of_lt_of_le (hN i hi) hn)
    have htrue : true ∈ A i := Filter.mem_principal.1 (hA i hi) (Set.mem_singleton true)
    simpa [g, hine] using htrue
  have hnotG : ({x₀} : Set (ℕ → Bool)) ∉ G := by
    intro hmem
    rw [Filter.mem_map] at hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hmem
    have heq : g N N = x₀ N := congrFun (hN N (le_refl N)) N
    simp [g, x₀] at heq
  have hx2 : ({x₀} : Set (ℕ → Bool)) ∉ item2 f X := fun h => hnotG (hG2 h)
  exact ⟨fun heq => hx2 (heq ▸ hx1), fun heq => hx2 (heq.symm ▸ hx3)⟩

lemma counterexample_13 :
    let X : Bool → Filter ℕ := fun _ => Filter.atTop
    let f : (Bool → ℕ) → (Bool → ℕ) → Prop := fun x y => x = y
    item1 f X ≠ item3 f X := by
  intro X f
  let F : Set (Bool → ℕ) := {x | x false ≠ x true}
  have hF3 : F ∈ item3 f X := by
    have hup : F ∈ upFCDStaroidProd X := by
      intro L hL A hA
      have hfalse : (Set.univ ∩ A false) ∈ X false ⊓ L false :=
        Filter.inter_mem_inf Filter.univ_mem (hA false)
      obtain ⟨a, _, ha⟩ := (hL false).nonempty_of_mem hfalse
      have hgt : {n : ℕ | a < n} ∈ X true :=
        Filter.eventually_atTop.2 ⟨a + 1, fun n hn => hn⟩
      have htrue : ({n : ℕ | a < n} ∩ A true) ∈ X true ⊓ L true :=
        Filter.inter_mem_inf hgt (hA true)
      obtain ⟨b, hab, hb⟩ := (hL true).nonempty_of_mem htrue
      let x : Bool → ℕ := fun i => match i with | false => a | true => b
      refine ⟨x, ?_, Nat.ne_of_lt hab⟩
      intro i _
      cases i
      · exact ha
      · exact hb
    have hle : item3 f X ≤ Filter.principal (relImage f F) := iInf₂_le F hup
    rw [relImage_eq] at hle
    exact Filter.le_principal_iff.1 hle
  let G : Filter (Bool → ℕ) := Filter.map (fun n : ℕ => fun _ : Bool => n) Filter.atTop
  have hG1 : G ≤ item1 f X := by
    apply applyFuncoid_eq_le
    refine le_iInf₂ fun A hA => ?_
    rw [Filter.le_principal_iff, Filter.mem_map]
    have hinter : A false ∩ A true ∈ (Filter.atTop : Filter ℕ) :=
      Filter.inter_mem (hA false) (hA true)
    refine Filter.mem_of_superset hinter fun n hn i _ => ?_
    cases i
    · exact hn.1
    · exact hn.2
  have hnotG : F ∉ G := by
    intro hmem
    rw [Filter.mem_map] at hmem
    obtain ⟨N, hN⟩ := Filter.mem_atTop_sets.1 hmem
    exact hN N (le_refl N) rfl
  intro heq
  exact hnotG (hG1 (heq ▸ hF3))

end OMA.P_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter

theorem OMA.solution : type_of% @OMA.S_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact OMA.P_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.counterexample_12_and_23.1
      (h ℕ (fun _ => Bool) (ℕ → Bool) (fun x y => x = y) (fun _ => Filter.principal ({true} : Set Bool)))
  · intro h
    exact OMA.P_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.counterexample_13
      (h Bool (fun _ => ℕ) (Bool → ℕ) (fun x y => x = y) (fun _ => Filter.atTop))
  · intro h
    exact OMA.P_opg_several_ways_to_apply_a_multivalued_multiargument_function_to_a_family_of_filter.counterexample_12_and_23.2
      (h ℕ (fun _ => Bool) (ℕ → Bool) (fun x y => x = y) (fun _ => Filter.principal ({true} : Set Bool)))
