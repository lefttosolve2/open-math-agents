import OMAStatements.S_oeis_a243826
import Mathlib
namespace OMA.S_oeis_a243826
open OMA.S_oeis_a243826

lemma adj_symm {n : ℕ} (g : Grid n) : Symmetric (adjacent g) := by
  intro p q ⟨a, b, h⟩
  exact ⟨b, a, by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
                  · exact Or.inl ⟨h1.symm, h2.symm⟩
                  · exact Or.inr ⟨h1.symm, h2.symm⟩⟩

lemma allwhite : legal (fun _ : Fin 5 × Fin 5 => true) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    simp [white]
    omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
    simp [across, white] at h ⊢
    omega
  · rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ h
    simp [down, white] at h ⊢
    omega
  · have row : ∀ a (ha : a < 5), Relation.ReflTransGen (adjacent (fun _ : Fin 5 × Fin 5 => true)) (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨0, by omega⟩, ⟨a, ha⟩) := by
      intro a
      induction a with
      | zero => intro _; exact Relation.ReflTransGen.refl
      | succ k ih =>
        intro ha
        refine (ih (by omega)).tail ?_
        refine ⟨rfl, rfl, Or.inl ⟨rfl, Or.inl (by simp)⟩⟩
    have col : ∀ a (ha : a < 5) b (hb : b < 5), Relation.ReflTransGen (adjacent (fun _ : Fin 5 × Fin 5 => true)) (⟨0, by omega⟩, ⟨0, by omega⟩) (⟨a, ha⟩, ⟨b, hb⟩) := by
      intro a
      induction a with
      | zero => intro _ b hb; exact row b hb
      | succ k ih =>
        intro ha b hb
        refine (ih (by omega) b hb).tail ?_
        refine ⟨rfl, rfl, Or.inr ⟨rfl, Or.inl (by simp)⟩⟩
    intro p q _ _
    obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := p
    obtain ⟨⟨c, hc⟩, ⟨d, hd⟩⟩ := q
    haveI : Std.Symm (adjacent (fun _ : Fin 5 × Fin 5 => true)) := ⟨fun a b h => adj_symm _ h⟩
    exact (symm_of (Relation.ReflTransGen (adjacent (fun _ : Fin 5 × Fin 5 => true))) (col a ha b hb)).trans (col c hc d hd)

lemma max1 : maximum 1 = 0 := by
  unfold maximum
  apply Nat.le_zero.mp
  apply Finset.sup_le
  intro g hg
  simp only [Finset.mem_filter] at hg
  obtain ⟨_, h2, h3, _⟩ := hg.2
  unfold clues
  have : ∀ p : Fin 1 × Fin 1, g p = false := by
    intro p
    by_contra h
    have h' : g p = true := by simpa using h
    have hp : p.2.val = 0 := by omega
    have := (h2 p (by simp [across, h', hp])).1
    simp [white] at this
  have e : ∀ p : Fin 1 × Fin 1, across g p = false := by intro p; simp [across, this]
  have e2 : ∀ p : Fin 1 × Fin 1, down g p = false := by intro p; simp [down, this]
  simp [e, e2]

lemma max5 : 10 ≤ maximum 5 := by
  unfold maximum
  refine le_trans ?_ (Finset.le_sup (f := clues) (b := fun _ : Fin 5 × Fin 5 => true) (by simp [allwhite]))
  unfold clues
  decide +kernel

end OMA.S_oeis_a243826
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a243826.main) := by
  intro h
  have := h.1 5 le_rfl (by norm_num) (by norm_num) (by norm_num)
  have h5 := OMA.S_oeis_a243826.max5
  rw [OMA.S_oeis_a243826.max1] at this
  norm_num at this
  omega

