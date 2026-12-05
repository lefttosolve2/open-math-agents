import OMAStatements.S_mo_92517
import Mathlib

/-!
Take X = V ⊕ (Sym2 V × ℕ) with the topology in which S is open when, for every edge uv of H with
inl u ∈ S, a tail of the sequence inr (s(u,v), n) lies in S. Adjacent vertices cannot be separated
(both neighbourhoods contain a tail of the same sequence). Non-adjacent vertices u, v are separated
by {inl u} ∪ {inr (e, n) | e edge at u} and the same set for v. A point inr p is separated from
every other point by the open sets {inr p} and its complement.
-/

theorem OMA.solution : type_of% @OMA.S_mo_92517.main := by
  intro V H
  let T : TopologicalSpace (V ⊕ (Sym2 V × ℕ)) :=
    { IsOpen := fun S => ∀ u v, H.Adj u v → (Sum.inl u : V ⊕ (Sym2 V × ℕ)) ∈ S →
        ∃ N : ℕ, ∀ n, N ≤ n → (Sum.inr (Sym2.mk u v, n) : V ⊕ (Sym2 V × ℕ)) ∈ S
      isOpen_univ := fun _ _ _ _ => ⟨0, fun _ _ => Set.mem_univ _⟩
      isOpen_inter := fun S W hS hW u v h hu => by
        obtain ⟨N1, h1⟩ := hS u v h hu.1
        obtain ⟨N2, h2⟩ := hW u v h hu.2
        exact ⟨max N1 N2, fun n hn => ⟨h1 n (le_of_max_le_left hn), h2 n (le_of_max_le_right hn)⟩⟩
      isOpen_sUnion := fun F hF u v h hu => by
        obtain ⟨S, hSF, huS⟩ := hu
        obtain ⟨N, hN⟩ := hF S hSF u v h huS
        exact ⟨N, fun n hn => ⟨S, hSF, hN n hn⟩⟩ }
  have hO : ∀ S : Set (V ⊕ (Sym2 V × ℕ)), (∀ u v, H.Adj u v →
      (Sum.inl u : V ⊕ (Sym2 V × ℕ)) ∈ S →
      ∃ N : ℕ, ∀ n, N ≤ n → (Sum.inr (Sym2.mk u v, n) : V ⊕ (Sym2 V × ℕ)) ∈ S) →
      @IsOpen _ T S := fun _ h => h
  have hO' : ∀ S : Set (V ⊕ (Sym2 V × ℕ)), @IsOpen _ T S → ∀ u v, H.Adj u v →
      (Sum.inl u : V ⊕ (Sym2 V × ℕ)) ∈ S →
      ∃ N : ℕ, ∀ n, N ≤ n → (Sum.inr (Sym2.mk u v, n) : V ⊕ (Sym2 V × ℕ)) ∈ S :=
    fun _ h => h
  refine ⟨V ⊕ (Sym2 V × ℕ), T, Sum.inl, Sum.inl_injective, ?_, ?_⟩
  · intro u v
    constructor
    · rintro ⟨hne, hns⟩
      by_contra hadj
      have huv : u ≠ v := fun h => hne (h ▸ rfl)
      unfold SeparatedNhds at hns
      apply hns
      refine ⟨{x | Sum.elim (fun a => a = u) (fun p => u ∈ p.1 ∧ p.1 ∈ H.edgeSet) x},
        {x | Sum.elim (fun a => a = v) (fun p => v ∈ p.1 ∧ p.1 ∈ H.edgeSet) x},
        ?_, ?_, ?_, ?_, ?_⟩
      · apply hO
        intro a b hab ha
        have e : a = u := ha
        subst e
        exact ⟨0, fun n _ => show _ ∧ _ from
          ⟨Sym2.mem_mk_left _ _, (SimpleGraph.mem_edgeSet H).2 hab⟩⟩
      · apply hO
        intro a b hab ha
        have e : a = v := ha
        subst e
        exact ⟨0, fun n _ => show _ ∧ _ from
          ⟨Sym2.mem_mk_left _ _, (SimpleGraph.mem_edgeSet H).2 hab⟩⟩
      · exact Set.singleton_subset_iff.2 (rfl : u = u)
      · exact Set.singleton_subset_iff.2 (rfl : v = v)
      · refine Set.disjoint_left.2 ?_
        intro x hxU hxW
        rcases x with a | p
        · exact huv ((hxU : a = u).symm.trans hxW)
        · obtain ⟨h1, he⟩ := (hxU : u ∈ p.1 ∧ p.1 ∈ H.edgeSet)
          have h2 : v ∈ p.1 := (hxW : v ∈ p.1 ∧ p.1 ∈ H.edgeSet).1
          have h3 := (Sym2.mem_and_mem_iff huv).1 ⟨h1, h2⟩
          rw [h3, SimpleGraph.mem_edgeSet] at he
          exact hadj he
    · intro hadj
      refine show _ ∧ _ from ⟨fun h => H.ne_of_adj hadj (Sum.inl_injective h), ?_⟩
      rintro ⟨U, W, hU, hW, hu, hw, hd⟩
      obtain ⟨N1, h1⟩ := hO' U hU u v hadj (hu (Set.mem_singleton _))
      obtain ⟨N2, h2⟩ := hO' W hW v u hadj.symm (hw (Set.mem_singleton _))
      have k1 := h1 (max N1 N2) (le_max_left _ _)
      have k2 := h2 (max N1 N2) (le_max_right _ _)
      rw [Sym2.eq_swap] at k2
      exact Set.disjoint_left.1 hd k1 k2
  · intro x hx y hxy
    rcases x with a | p
    · exact hx ⟨a, rfl⟩
    · obtain ⟨hne, hns⟩ := hxy
      apply hns
      unfold SeparatedNhds
      refine ⟨{Sum.inr p}, {Sum.inr p}ᶜ, ?_, ?_, subset_refl _, ?_, disjoint_compl_right⟩
      · apply hO
        intro a b _ ha
        exact absurd ha Sum.inl_ne_inr
      · apply hO
        intro a b _ _
        refine ⟨p.2 + 1, fun n hn h => ?_⟩
        have h2 : n = p.2 := congrArg Prod.snd (Sum.inr_injective h)
        omega
      · exact Set.singleton_subset_iff.2 (fun h => hne (Set.mem_singleton_iff.1 h).symm)
