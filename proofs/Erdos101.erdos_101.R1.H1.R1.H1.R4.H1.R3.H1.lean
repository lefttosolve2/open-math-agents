import OMAReductions.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R3
import Mathlib

namespace Go1

theorem card_surj {T : Type} [Fintype T]
    [Fintype {f : T → Fin 4 // Function.Surjective f}] (hT : Fintype.card T = 4) :
    Fintype.card {f : T → Fin 4 // Function.Surjective f} = 24 := by
  classical
  have h1 : Fintype.card {f : T → Fin 4 // Function.Surjective f}
      = Fintype.card {f : T → Fin 4 // Function.Injective f} := by
    apply Fintype.card_congr
    apply Equiv.subtypeEquivRight
    intro f
    have hc : Fintype.card T = Fintype.card (Fin 4) := by simp [hT]
    constructor
    · intro h
      exact ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨h, hc⟩).1
    · intro h
      exact ((Fintype.bijective_iff_injective_and_card f).mpr ⟨h, hc⟩).2
  rw [h1, Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding T (Fin 4)),
    Fintype.card_embedding_eq, hT]
  simp [Nat.descFactorial]

theorem key {U : Type} [Fintype U] [DecidableEq U] (S : Finset U) (hS : S.card = 4)
    [DecidablePred (fun c : U → Fin 4 => ∀ i : Fin 4, ∃ p ∈ S, c p = i)] :
    3 * Fintype.card (U → Fin 4)
      = 32 * (Finset.univ.filter
          (fun c : U → Fin 4 => ∀ i : Fin 4, ∃ p ∈ S, c p = i)).card := by
  classical
  have hT : Fintype.card {p // p ∈ S} = 4 := by simp [hS]
  let e := Equiv.piEquivPiSubtypeProd (fun p : U => p ∈ S) (fun _ => Fin 4)
  have h0 : Fintype.card (U → Fin 4)
      = Fintype.card ({p // p ∈ S} → Fin 4) * Fintype.card ({p // ¬ p ∈ S} → Fin 4) := by
    rw [← Fintype.card_prod]
    exact Fintype.card_congr e
  have h1 : (Finset.univ.filter
      (fun c : U → Fin 4 => ∀ i : Fin 4, ∃ p ∈ S, c p = i)).card
      = Fintype.card {c : U → Fin 4 // ∀ i : Fin 4, ∃ p ∈ S, c p = i} := by
    rw [Fintype.card_subtype]
  have h2 : Fintype.card {c : U → Fin 4 // ∀ i : Fin 4, ∃ p ∈ S, c p = i}
      = Fintype.card {q : ({p // p ∈ S} → Fin 4) × ({p // ¬ p ∈ S} → Fin 4) //
          Function.Surjective q.1} := by
    apply Fintype.card_congr
    refine Equiv.subtypeEquiv e ?_
    intro c
    constructor
    · intro h i
      obtain ⟨p, hp, hi⟩ := h i
      exact ⟨⟨p, hp⟩, hi⟩
    · intro h i
      obtain ⟨⟨p, hp⟩, hi⟩ := h i
      exact ⟨p, hp, hi⟩
  have h3 : Fintype.card {q : ({p // p ∈ S} → Fin 4) × ({p // ¬ p ∈ S} → Fin 4) //
          Function.Surjective q.1}
      = 24 * Fintype.card ({p // ¬ p ∈ S} → Fin 4) := by
    rw [Fintype.card_congr (Equiv.prodSubtypeFstEquivSubtypeProd
      (p := fun f : {p // p ∈ S} → Fin 4 => Function.Surjective f)),
      Fintype.card_prod]
    congr 1
    exact card_surj hT
  have h4 : Fintype.card ({p // p ∈ S} → Fin 4) = 256 := by
    rw [Fintype.card_fun, hT]; simp
  rw [h1, h2, h3, h0, h4]
  ring

end Go1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H1_R1_H1_R4_H1_R3.H1 := by
  classical
  intro α β A E hE
  let W : Finset β := A.biUnion E
  let S : α → Finset {p // p ∈ W} := fun a => (E a).subtype (fun p => p ∈ W)
  have hS : ∀ a ∈ A, (S a).card = 4 := by
    intro a ha
    have : (E a).filter (fun p => p ∈ W) = E a := by
      apply Finset.filter_true_of_mem
      intro p hp
      exact Finset.mem_biUnion.mpr ⟨a, ha, hp⟩
    simp only [S]
    rw [Finset.card_subtype, this, hE a ha]
  let R : ({p // p ∈ W} → Fin 4) → α → Prop :=
    fun c a => ∀ i : Fin 4, ∃ p ∈ S a, c p = i
  have hsum : ∑ c : {p // p ∈ W} → Fin 4, 32 * (A.filter (R c)).card
      = ∑ c : {p // p ∈ W} → Fin 4, 3 * A.card := by
    have h1 : ∑ c : {p // p ∈ W} → Fin 4, (A.filter (R c)).card
        = ∑ a ∈ A, (Finset.univ.filter (fun c : {p // p ∈ W} → Fin 4 => R c a)).card := by
      simp only [Finset.card_filter]
      rw [Finset.sum_comm]
    rw [← Finset.mul_sum, h1, Finset.mul_sum]
    have h2 : ∀ a ∈ A, 32 * (Finset.univ.filter
        (fun c : {p // p ∈ W} → Fin 4 => R c a)).card
        = 3 * Fintype.card ({p // p ∈ W} → Fin 4) := by
      intro a ha
      exact (Go1.key (S a) (hS a ha)).symm
    rw [Finset.sum_congr rfl h2]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    ring
  have hex : ∃ c : {p // p ∈ W} → Fin 4, 3 * A.card ≤ 32 * (A.filter (R c)).card := by
    by_contra hne
    simp only [not_exists, not_le] at hne
    have hlt := Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset ({p // p ∈ W} → Fin 4)))
      Finset.univ_nonempty (fun c _ => hne c)
    rw [hsum] at hlt
    exact lt_irrefl _ hlt
  obtain ⟨c, hc⟩ := hex
  refine ⟨fun p => if h : p ∈ W then c ⟨p, h⟩ else 0, A.filter (R c),
    Finset.filter_subset _ _, hc, ?_⟩
  intro a ha i
  obtain ⟨p, hp, hi⟩ := (Finset.mem_filter.mp ha).2 i
  refine ⟨p.1, Finset.mem_subtype.mp hp, ?_⟩
  simp [p.2, hi]
