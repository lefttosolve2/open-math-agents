import OMAStatements.S_mo_160801
import Mathlib

namespace T160801
open OMA.S_mo_160801 SimpleGraph

def G3 (m : ℕ) : SimpleGraph (Fin 3 × Fin m) := (⊤ : SimpleGraph (Fin 3)).comap Prod.fst

lemma g3_adj {m : ℕ} (u v : Fin 3 × Fin m) : (G3 m).Adj u v ↔ u.1 ≠ v.1 := by simp [G3]

instance (m : ℕ) : DecidableRel (G3 m).Adj := fun u v => decidable_of_iff _ (g3_adj u v).symm

lemma oddGirth (m : ℕ) : OddGirthAtLeast (G3 m) 3 := by
  intro v w hodd
  cases w with
  | nil => simp at hodd
  | cons h w' =>
    cases w' with
    | nil => exact absurd rfl h.ne
    | cons h2 w'' =>
      simp only [Walk.length_cons] at hodd ⊢
      rcases hodd with ⟨k, hk⟩
      omega

lemma degBound (m : ℕ) (v : Fin 3 × Fin m) : m ≤ (G3 m).degree v := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : (Finset.univ.image fun x : Fin m => (v.1 + 1, x)) ⊆ (G3 m).neighborFinset v := by
    intro u hu
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
    obtain ⟨x, rfl⟩ := hu
    rw [mem_neighborFinset]
    rw [g3_adj]
    show v.1 ≠ v.1 + 1
    intro h
    have := congrArg (fun t : Fin 3 => t - v.1) h
    simp at this
  have hc := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)] at hc
  simpa using hc

lemma vertexPart (m : ℕ) (R : Finset (Fin 3 × Fin m)) (hR : R.card < m) :
    ¬ BipartiteOff (G3 m) R := by
  rintro ⟨c, hc⟩
  have ex : ∀ a : Fin 3, ∃ x : Fin m, (a, x) ∉ R := by
    intro a
    by_contra hall
    push Not at hall
    have hsub : (Finset.univ.image fun x : Fin m => (a, x)) ⊆ R := by
      intro u hu
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hu
      obtain ⟨x, rfl⟩ := hu
      exact hall x
    have hc := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ (fun x y h => by simpa using h)] at hc
    simp at hc
    omega
  obtain ⟨x0, h0⟩ := ex 0
  obtain ⟨x1, h1⟩ := ex 1
  obtain ⟨x2, h2⟩ := ex 2
  have a01 := hc _ _ h0 h1 ((g3_adj (0, x0) (1, x1)).2 (show (0 : Fin 3) ≠ 1 by decide))
  have a02 := hc _ _ h0 h2 ((g3_adj (0, x0) (2, x2)).2 (show (0 : Fin 3) ≠ 2 by decide))
  have a12 := hc _ _ h1 h2 ((g3_adj (1, x1) (2, x2)).2 (show (1 : Fin 3) ≠ 2 by decide))
  revert a01 a02 a12
  cases c (0, x0) <;> cases c (1, x1) <;> cases c (2, x2) <;> simp

lemma edgePart (m : ℕ) [NeZero m] (F : Finset (Sym2 (Fin 3 × Fin m))) (hF : 3 * F.card < m * m) :
    ¬ BipartiteOffEdges (G3 m) F := by
  rintro ⟨c, hc⟩
  have mono : ∀ u v, u.1 ≠ v.1 → c u = c v → s(u, v) ∈ F := by
    intro u v huv hcuv
    by_contra hn
    exact hc u v ((g3_adj u v).2 huv) hn hcuv
  let S01 := Finset.univ.filter (fun p : Fin m × Fin m => c (0, p.1) = c (1, p.2))
  let S02 := Finset.univ.filter (fun p : Fin m × Fin m => c (0, p.1) = c (2, p.1 + p.2))
  let S12 := Finset.univ.filter (fun p : Fin m × Fin m => c (1, p.2) = c (2, p.1 + p.2))
  have h01 : S01.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p => s(((0 : Fin 3), p.1), ((1 : Fin 3), p.2))) ?_ ?_
    · intro p hp
      simp only [S01, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact mono _ _ (show (0 : Fin 3) ≠ 1 by decide) hp
    · intro p _ q _ h
      simp only [Sym2.eq_iff, Prod.ext_iff] at h
      rcases h with h | h
      · exact Prod.ext h.1.2 h.2.2
      · exact absurd h.1.1 (by decide)
  have h02 : S02.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p => s(((0 : Fin 3), p.1), ((2 : Fin 3), p.1 + p.2))) ?_ ?_
    · intro p hp
      simp only [S02, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact mono _ _ (show (0 : Fin 3) ≠ 2 by decide) hp
    · intro p _ q _ h
      simp only [Sym2.eq_iff, Prod.ext_iff] at h
      rcases h with h | h
      · have h1 := h.1.2
        have h2 := h.2.2
        rw [h1] at h2
        exact Prod.ext h1 (add_left_cancel h2)
      · exact absurd h.1.1 (by decide)
  have h12 : S12.card ≤ F.card := by
    refine Finset.card_le_card_of_injOn (fun p => s(((1 : Fin 3), p.2), ((2 : Fin 3), p.1 + p.2))) ?_ ?_
    · intro p hp
      simp only [S12, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hp
      exact mono _ _ (show (1 : Fin 3) ≠ 2 by decide) hp
    · intro p _ q _ h
      simp only [Sym2.eq_iff, Prod.ext_iff] at h
      rcases h with h | h
      · have h1 := h.1.2
        have h2 := h.2.2
        rw [h1] at h2
        exact Prod.ext (add_right_cancel h2) h1
      · exact absurd h.1.1 (by decide)
  have hu : (Finset.univ : Finset (Fin m × Fin m)) ⊆ S01 ∪ S02 ∪ S12 := by
    intro p _
    simp only [S01, S02, S12, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    cases c (0, p.1) <;> cases c (1, p.2) <;> cases c (2, p.1 + p.2) <;> simp
  have hcard := Finset.card_le_card hu
  have hun := (Finset.card_union_le (S01 ∪ S02) S12).trans
    (Nat.add_le_add_right (Finset.card_union_le S01 S02) _)
  simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hcard
  omega

end T160801

open OMA.S_mo_160801 T160801 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_160801.main) := by
  intro H
  obtain ⟨N, hN⟩ := H 3 le_rfl (1/30) (by norm_num)
  have hcardV : Fintype.card (Fin 3 × Fin (N+1)) = 3 * (N+1) := by simp
  have key := hN (Fin 3 × Fin (N+1)) (G3 (N+1)) (by rw [hcardV]; omega) (oddGirth _)
    (fun v => by rw [hcardV]; have := degBound (N+1) v; omega)
  rw [hcardV] at key
  push_cast at key
  rcases key with ⟨R, hR, hb⟩ | ⟨F, hF, hb⟩
  · apply vertexPart (N+1) R _ hb
    have h1 : (R.card : ℝ) < (N : ℝ) + 1 := by
      have : (0:ℝ) ≤ N := Nat.cast_nonneg N
      linarith
    exact_mod_cast h1
  · apply edgePart (N+1) F _ hb
    have h1 : (3 * F.card : ℝ) < ((N : ℝ) + 1) * ((N : ℝ) + 1) := by
      have : (0:ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    exact_mod_cast h1
