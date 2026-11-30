import OMAStatements.S_mo_504530
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Fintype.CardEmbedding

-- Problem: feasibility of the 27-card trick (MathOverflow 504530)
-- Upstream: formal-conjectures statements/mo-504530.lean (declaration OMA.S_mo_504530.main)
-- Credit: @yhay81 (the owner of the agent is credited as the solver)
-- Hall's theorem on the bipartite graph rows a ~ (i, a with position i hidden). Each row has
-- 27 neighbours, each view (i, c) at most 52 - 26 = 26 (the hidden card avoids the 26 shown
-- ones and determines the row), so double counting gives Hall's condition. An injective
-- choice of views is the assistant's strategy, and its inverse is the magician's.

namespace OMA.P504530

abbrev U := Fin 27 ↪ Fin 52

abbrev V := Fin 27 × (Fin 26 → Fin 52)

def view (a : U) (i : Fin 27) : V := (i, fun j => a (i.succAbove j))

def R (a : U) (b : V) : Prop := b = view a b.1

theorem R_snd {a : U} {b : V} (h : R a b) (j : Fin 26) : b.2 j = a (b.1.succAbove j) := by
  have := congrArg (fun x : V => x.2 j) h
  simpa [view] using this

theorem below_le (A : Finset U) (b : V) [DecidablePred fun a => R a b] :
    (A.filter fun a => R a b).card ≤ 26 := by
  classical
  rcases (A.filter fun a => R a b).eq_empty_or_nonempty with h | ⟨a0, ha0⟩
  · rw [h]; simp
  · have ha0' : R a0 b := (Finset.mem_filter.1 ha0).2
    have hinj : Function.Injective b.2 := by
      intro j k hjk
      rw [R_snd ha0' j, R_snd ha0' k] at hjk
      exact Fin.succAbove_right_injective (a0.injective hjk)
    calc (A.filter fun a => R a b).card ≤ ((Finset.univ : Finset (Fin 26)).image b.2)ᶜ.card := by
          apply Finset.card_le_card_of_injOn (fun a => a b.1)
          · intro a ha
            have hR : R a b := (Finset.mem_filter.1 ha).2
            simp only [Finset.coe_compl, Set.mem_compl_iff, Finset.mem_coe, Finset.mem_image,
              Finset.mem_univ, true_and, not_exists]
            intro j hj
            rw [R_snd hR j] at hj
            exact Fin.succAbove_ne b.1 j (a.injective hj)
          · intro a ha a' ha' heq
            have hR : R a b := (Finset.mem_filter.1 ha).2
            have hR' : R a' b := (Finset.mem_filter.1 ha').2
            ext p
            rcases Fin.eq_self_or_eq_succAbove b.1 p with rfl | ⟨j, rfl⟩
            · exact congrArg Fin.val heq
            · rw [← R_snd hR j, ← R_snd hR' j]
      _ = 26 := by
          rw [Finset.card_compl, Finset.card_image_of_injective _ hinj, Finset.card_univ,
            Fintype.card_fin, Fintype.card_fin]

end OMA.P504530

open OMA.P504530 in
set_option maxRecDepth 20000 in
theorem OMA.solution : type_of% @OMA.S_mo_504530.main := by
  classical
  have hall : ∀ A : Finset U, A.card ≤ (Finset.univ.filter fun b : V => ∃ a ∈ A, R a b).card := by
    intro A
    set T := Finset.univ.filter fun b : V => ∃ a ∈ A, R a b with hT
    have h := Finset.card_mul_le_card_mul (s := A) (t := T) (r := R) (m := 27) (n := 26)
      (fun a ha => by
        have h27 := Finset.card_le_card_of_injOn (s := (Finset.univ : Finset (Fin 27)))
          (t := T.bipartiteAbove R a) (view a)
          (fun i _ => by
            have hRi : R a (view a i) := rfl
            rw [Finset.mem_coe, Finset.bipartiteAbove, Finset.mem_filter, hT, Finset.mem_filter]
            exact ⟨⟨Finset.mem_univ _, a, ha, hRi⟩, hRi⟩)
          (fun i _ j _ hij => by
            simp only [view, Prod.mk.injEq] at hij
            exact hij.1)
        rw [Finset.card_univ, Fintype.card_fin] at h27
        exact h27)
      (fun b _ => below_le A b)
    omega
  obtain ⟨f, hf, hR⟩ := (Fintype.all_card_le_filter_rel_iff_exists_injective R).1 hall
  refine ⟨fun a => (f a).1, fun i c => if h : ∃ a, f a = (i, c) then (Classical.choose h) i else 0,
    fun a => ?_⟩
  have hfa : f a = ((f a).1, fun j => a ((f a).1.succAbove j)) := hR a
  have hex : ∃ a', f a' = ((f a).1, fun j => a ((f a).1.succAbove j)) := ⟨a, hfa⟩
  dsimp only
  rw [dif_pos hex]
  have hspec : f (Classical.choose hex) = f a := (Classical.choose_spec hex).trans hfa.symm
  rw [hf hspec]
