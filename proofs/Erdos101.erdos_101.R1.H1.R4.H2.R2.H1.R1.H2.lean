import OMAReductions.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1
import Mathlib

namespace Go2

open scoped Classical

theorem thin (ι α β : Type) (C : Finset ι) (P : Fin 4 → Finset α) (h : α → β)
    (v : ι → Fin 4 → α)
    (hv : ∀ a ∈ C, ∀ i, v a i ∈ P i)
    (hP : ∀ i t, ((P i).filter (fun p => h p = t)).card ≤ 4) :
    ∃ B ⊆ C, C.card ≤ 256 * B.card ∧
      ∀ i, ∀ a ∈ B, ∀ b ∈ B, h (v a i) = h (v b i) → v a i = v b i := by
  classical
  have hloc : ∀ (i : Fin 4) (t : β), ∃ f : α → Fin 4, ∀ p ∈ P i, ∀ q ∈ P i,
      h p = t → h q = t → f p = f q → p = q := by
    intro i t
    have hcard : Fintype.card (↥((P i).filter (fun p => h p = t))) ≤ Fintype.card (Fin 4) := by
      simpa using hP i t
    obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hcard
    refine ⟨fun p => if hp : p ∈ (P i).filter (fun p => h p = t) then e ⟨p, hp⟩ else 0, ?_⟩
    intro p hp q hq hpt hqt hfe
    have hp' : p ∈ (P i).filter (fun p => h p = t) := Finset.mem_filter.mpr ⟨hp, hpt⟩
    have hq' : q ∈ (P i).filter (fun p => h p = t) := Finset.mem_filter.mpr ⟨hq, hqt⟩
    simp only [dif_pos hp', dif_pos hq'] at hfe
    have := e.injective hfe
    exact congrArg Subtype.val this
  choose f hf using hloc
  let key : ι → (Fin 4 → Fin 4) := fun a i => f i (h (v a i)) (v a i)
  obtain ⟨y, _, hy⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 4 → Fin 4))
    (fun y => (C.filter (fun a => key a = y)).card) Finset.univ_nonempty
  refine ⟨C.filter (fun a => key a = y), Finset.filter_subset _ _, ?_, ?_⟩
  · have h1 : C.card = ∑ b ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
        (C.filter (fun a => key a = b)).card :=
      Finset.card_eq_sum_card_fiberwise (fun _ _ => Finset.mem_univ _)
    have h2 : ∑ b ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
        (C.filter (fun a => key a = b)).card ≤
        ∑ _b ∈ (Finset.univ : Finset (Fin 4 → Fin 4)),
        (C.filter (fun a => key a = y)).card :=
      Finset.sum_le_sum (fun b hb => hy b hb)
    have h3 : (Finset.univ : Finset (Fin 4 → Fin 4)).card = 256 := by
      rw [Finset.card_univ, Fintype.card_fun]; simp
    rw [Finset.sum_const, h3, smul_eq_mul] at h2
    omega
  · intro i a ha b hb heq
    have hka := (Finset.mem_filter.mp ha).2
    have hkb := (Finset.mem_filter.mp hb).2
    have hab : key a i = key b i := by rw [hka, hkb]
    have hab' : f i (h (v a i)) (v a i) = f i (h (v b i)) (v b i) := hab
    rw [heq] at hab'
    exact hf i (h (v b i)) (v a i) (hv a (Finset.mem_filter.mp ha).1 i) (v b i)
      (hv b (Finset.mem_filter.mp hb).1 i) heq rfl hab'

end Go2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R4_H2_R2_H1_R1.H2 := by
  intro ι α β C P h v hv hP
  exact Go2.thin ι α β C P h v hv hP
