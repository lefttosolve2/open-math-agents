import OMAStatements.S_mo_338437

/-!
# Rigid color recovery from satellites

The two-satellite case is independent of both regularity and the shape of the
triangle. For larger configurations lying on a finite forward segment of an
isometry orbit, a recovery rule makes the orbit's color word periodic with a
common multiple of the possible periods. If the corresponding iterate moves
the root, even the one-satellite case rules this out.
-/

namespace OMA.R_mo_338437_R2

open OMA.S_mo_338437 Set MeasureTheory
open scoped symmDiff

/-- Two satellite colors never determine the root color of a nonconstant coloring. -/
def H1 : Prop :=
  ∀ (s p q : Plane), p ≠ s → q ≠ s → ∀ A : Set Plane, A.Nonempty → Aᶜ.Nonempty →
    ∃ e f : Plane ≃ᵢ Plane, (e s ∈ A ↔ f s ∉ A) ∧
      (e p ∈ A ↔ f p ∈ A) ∧ (e q ∈ A ↔ f q ∈ A)

/-- Recovery from a forward orbit window forces a universal period along that orbit. -/
def H2 : Prop :=
  ∀ (N : ℕ), 0 < N → ∀ (s : Plane) (T : Plane ≃ᵢ Plane) (A : Set Plane),
    (∀ e f : Plane ≃ᵢ Plane,
      (∀ k < N, e (T^[k+1] s) ∈ A ↔ f (T^[k+1] s) ∈ A) → (e s ∈ A ↔ f s ∈ A)) →
    ∀ e : Plane ≃ᵢ Plane, e (T^[(2^N).factorial] s) ∈ A ↔ e s ∈ A

/-- The remaining configurations have at least three satellites and admit no
forward orbit cover for which the forced period moves the root. -/
def H3 : Prop :=
  ∀ S : Set Plane, S.Finite → ∀ s ∈ S, 3 ≤ (S \ {s}).ncard →
    (∀ (N : ℕ), 0 < N → ∀ T : Plane ≃ᵢ Plane,
      (∀ z ∈ S \ {s}, ∃ k < N, z = T^[k+1] s) → T^[(2^N).factorial] s = s) →
    ∀ A : Set Plane, volume A ≠ 0 → volume Aᶜ ≠ 0 →
      ∃ e f : Plane ≃ᵢ Plane, (S ∩ e ⁻¹' A) ∆ (S ∩ f ⁻¹' A) = {s}

private theorem recover {S A : Set Plane} {s : Plane} (hs : s ∈ S)
    (no : ¬ ∃ e f : Plane ≃ᵢ Plane, (S ∩ e ⁻¹' A) ∆ (S ∩ f ⁻¹' A) = {s})
    (e f : Plane ≃ᵢ Plane) (agree : ∀ z ∈ S \ {s}, e z ∈ A ↔ f z ∈ A) :
    e s ∈ A ↔ f s ∈ A := by
  classical
  by_contra mismatch
  apply no
  refine ⟨e, f, ?_⟩
  ext z
  simp only [Set.mem_symmDiff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  by_cases eq : z = s
  · subst z
    simp only [hs, true_and, iff_true]
    tauto
  · by_cases mem : z ∈ S
    · have h := agree z ⟨mem, eq⟩
      simp only [eq, mem, true_and, iff_false]
      tauto
    · simp [mem, eq]

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_338437.main := by
  classical
  intro pair orbit residual S hS s hs A hA hB
  have neA : A.Nonempty := Set.nonempty_iff_ne_empty.mpr (by rintro rfl; simp at hA)
  have neB : Aᶜ.Nonempty := Set.nonempty_iff_ne_empty.mpr (by intro h; simp [h] at hB)
  by_contra no
  have det := recover hs no
  have large : 3 ≤ (S \ {s}).ncard := by
    by_contra small
    have cover : ∃ p q : Plane, p ≠ s ∧ q ≠ s ∧ ∀ z ∈ S \ {s}, z = p ∨ z = q := by
      by_cases two : (S \ {s}).ncard = 2
      · obtain ⟨p,q,_,h⟩ := Set.ncard_eq_two.mp two
        have hp : p ∈ S \ {s} := by rw [h]; simp
        have hq : q ∈ S \ {s} := by rw [h]; simp
        exact ⟨p,q,hp.2,hq.2,by simpa [h]⟩
      have one : (S \ {s}).ncard ≤ 1 := by omega
      rcases (Set.ncard_le_one_iff_eq hS.sdiff).mp one with h | ⟨p,h⟩
      · obtain ⟨p,hp⟩ := exists_ne s
        exact ⟨p,p,hp,hp,by simp [h]⟩
      · have hp : p ∈ S \ {s} := by rw [h]; simp
        exact ⟨p,p,hp.2,hp.2,by simp [h]⟩
    obtain ⟨p,q,hp,hq,cover⟩ := cover
    obtain ⟨e,f,flip,ep,eq⟩ := pair s p q hp hq A neA neB
    have same := det e f (fun z hz => (cover z hz).elim (fun h => h ▸ ep) (fun h => h ▸ eq))
    tauto
  apply no (residual S hS s hs large ?_ A hA hB)
  intro N hN T cover
  by_contra moves
  have period := orbit N hN s T A (fun e f h => det e f (by
    intro z hz
    obtain ⟨k,hk,rfl⟩ := cover z hz
    exact h k hk))
  obtain ⟨e,f,flip,same,_⟩ := pair s _ _ moves moves A neA neB
  have h := (period e).symm.trans (same.trans (period f))
  tauto

end OMA.R_mo_338437_R2
