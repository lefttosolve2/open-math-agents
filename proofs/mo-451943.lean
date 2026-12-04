import OMAStatements.S_mo_451943
import Mathlib

namespace OMA.X_mo_451943

open OMA.S_mo_451943 Set

variable {α : Type}

def fs (α : Type) : Setoid (Set α) where
  r C D := (symmDiff C D).Finite
  iseqv := by
    refine ⟨fun C => by simp, fun h => by rwa [symmDiff_comm], fun h1 h2 => ?_⟩
    exact (h1.union h2).subset (symmDiff_triangle _ _ _)

noncomputable def rep (C : Set α) : Set α := Quotient.out (Quotient.mk (fs α) C)

lemma rep_rel (C : Set α) : (symmDiff C (rep C)).Finite := by
  have h : Quotient.mk (fs α) (rep C) = Quotient.mk (fs α) C := Quotient.out_eq _
  have := Quotient.exact h
  change (symmDiff (rep C) C).Finite at this
  rwa [symmDiff_comm]

noncomputable def par (C : Set α) : ℕ := (symmDiff C (rep C)).ncard

lemma parity_flip (D : Set α) (hD : D.Finite) (x : α) :
    Even (symmDiff D {x}).ncard ↔ ¬ Even D.ncard := by
  by_cases hx : x ∈ D
  · have h1 : symmDiff D {x} = D \ {x} := by
      ext y
      simp only [Set.mem_symmDiff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨h, h'⟩
        · subst h; exact absurd hx h'
      · rintro ⟨h, h'⟩; exact Or.inl ⟨h, h'⟩
    have h2 : D.ncard = (D \ {x}).ncard + 1 := by
      have hi : insert x (D \ {x}) = D := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
      conv_lhs => rw [← hi]
      exact ncard_insert_of_notMem (by simp) (hD.sdiff)
    rw [h1, h2, Nat.even_add_one, not_not]
  · have h1 : symmDiff D {x} = insert x D := by
      ext y
      simp only [Set.mem_symmDiff, mem_singleton_iff, mem_insert_iff]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩)
        · exact Or.inr h
        · exact Or.inl h
      · rintro (h | h)
        · subst h; exact Or.inr ⟨rfl, hx⟩
        · exact Or.inl ⟨h, fun h' => hx (h' ▸ h)⟩
    rw [h1, ncard_insert_of_notMem hx hD, Nat.even_add_one]

lemma key (B : Set α) (x : α) (hx : x ∈ B) :
    (Even (par (B \ {x})) ↔ ¬ Even (par B)) := by
  have hrep : rep (B \ {x}) = rep B := by
    unfold rep
    congr 1
    apply Quotient.sound
    change (symmDiff (B \ {x}) B).Finite
    refine (finite_singleton x).subset ?_
    intro y hy
    simp only [Set.mem_symmDiff, mem_sdiff, mem_singleton_iff] at hy
    rcases hy with ⟨⟨hb, _⟩, h'⟩ | ⟨h, h'⟩
    · exact absurd hb h'
    · by_contra hne
      exact h' ⟨h, hne⟩
  unfold par
  rw [hrep]
  have he : symmDiff (B \ {x}) (rep B) = symmDiff (symmDiff B (rep B)) {x} := by
    have : B \ {x} = symmDiff B {x} := by
      ext y
      simp only [mem_sdiff, mem_singleton_iff, Set.mem_symmDiff]
      constructor
      · rintro ⟨h, h'⟩; exact Or.inl ⟨h, h'⟩
      · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
        · exact ⟨h, h'⟩
        · subst h; exact absurd hx h'
    rw [this, symmDiff_assoc, symmDiff_comm ({x} : Set α) (rep B), ← symmDiff_assoc]
  rw [he]
  exact parity_flip _ (rep_rel B) x

lemma big_diff (A B : Set α) (hA : A.Infinite) (hB : B ∈ Big A) (x : α) (hx : x ∈ B) :
    B \ {x} ∈ Big A := by
  obtain ⟨hBA, ⟨e⟩⟩ := hB
  refine ⟨sdiff_subset.trans hBA, ?_⟩
  have hBinf : B.Infinite := by
    intro hf
    have : Finite B := hf.to_subtype
    have : Finite A := Finite.of_equiv _ e
    exact hA (Set.toFinite A)
  have hc : Cardinal.mk (B \ {x} : Set α) = Cardinal.mk B := by
    have h1 : Cardinal.mk B = Cardinal.mk (B \ {x} : Set α) + 1 := by
      have hi : insert x (B \ {x}) = B := by rw [Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
      conv_lhs => rw [← hi]
      exact Cardinal.mk_insert (by simp)
    have hinf : Cardinal.aleph0 ≤ Cardinal.mk (B \ {x} : Set α) := by
      rw [Cardinal.aleph0_le_mk_iff]
      exact (hBinf.sdiff (finite_singleton x)).to_subtype
    rw [h1, Cardinal.add_one_of_aleph0_le hinf]
  obtain ⟨f⟩ := Cardinal.eq.1 hc
  exact ⟨f.trans e⟩

end OMA.X_mo_451943

open OMA.S_mo_451943 OMA.X_mo_451943 Set in
theorem OMA.solution : type_of% @OMA.S_mo_451943.main := by
  intro α A hA
  refine ⟨{C | C ∈ Big A ∧ Even (par C)}, fun C hC => hC.1, ?_⟩
  intro B hB hmono
  have hBne : B.Nonempty := by
    obtain ⟨_, ⟨e⟩⟩ := hB
    obtain ⟨a, ha⟩ := hA.nonempty
    exact ⟨(e.symm ⟨a, ha⟩).1, (e.symm ⟨a, ha⟩).2⟩
  obtain ⟨x, hx⟩ := hBne
  have hB' := big_diff A B hA hB x hx
  have hk := key B x hx
  rcases hmono with h | h
  · by_cases he : Even (par B)
    · exact h B subset_rfl ⟨hB, he⟩
    · exact h (B \ {x}) sdiff_subset ⟨hB', hk.2 he⟩
  · by_cases he : Even (par B)
    · exact (hk.1 (h (B \ {x}) sdiff_subset hB').2) he
    · exact he (h B subset_rfl hB).2
