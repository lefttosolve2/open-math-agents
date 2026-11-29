import OMAReductions.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2
import Mathlib

/-!
# Proof of `Erdos101.erdos_101.R1.H2.R1.H2.R1.H1.R2.H3.R2.H1`

Probabilistic 3-coloring rainbow separation on pairwise-distinct triples in `S × S × S`:
averaging over all `3^|S|` colorings `f : ↥S → Fin 3`, each triple `(x, y, z)` with
`x, y, z` pairwise distinct receives `(0, 1, 2)` in exactly `3^(|S| - 3) = (1/27) * 3^|S|`
colorings, so some coloring captures at least `|T| / 27` triples.
-/

open EuclideanGeometry Finset
open scoped BigOperators Classical EuclideanGeometry

private lemma rainbow_triples_poly {α : Type*} [Fintype α] [DecidableEq α]
    (T : Finset (α × α × α))
    (hdist : ∀ t ∈ T, t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2) :
    ∃ f : α → Fin 3,
      T.card ≤ 27 * (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
  by_cases hT0 : T = ∅
  · subst hT0
    exact ⟨fun _ => 0, by simp⟩
  have ht_count : ∀ t ∈ T,
      27 * (Finset.univ.filter (fun f : α → Fin 3 =>
        f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card = Fintype.card (α → Fin 3) := by
    intro t ht
    obtain ⟨h12, h13, h23⟩ := hdist t ht
    let U : Finset α := {t.1, t.2.1, t.2.2}
    have hU_card : U.card = 3 := by
      dsimp [U]
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simp [h23]
      · simp [h12, h13]
    let q : α → Prop := fun a => a ∈ U
    have hq_card : Fintype.card {a : α // q a} = 3 := by
      rw [Fintype.card_subtype]
      have : Finset.univ.filter q = U := by ext a; simp [q]
      rw [this, hU_card]
    have hα_ge3 : 3 ≤ Fintype.card α := by
      have := card_le_univ U
      rw [hU_card] at this
      exact this
    have hq_compl : Fintype.card {a : α // ¬ q a} = Fintype.card α - 3 := by
      have htot := Fintype.card_subtype_compl q
      rw [hq_card] at htot
      exact htot
    let φ : (α → Fin 3) ≃ ({a : α // q a} → Fin 3) × ({a : α // ¬ q a} → Fin 3) :=
      Equiv.piEquivPiSubtypeProd q (fun _ => Fin 3)
    let g₀ : {a : α // q a} → Fin 3 := fun x =>
      if x.1 = t.1 then 0 else if x.1 = t.2.1 then 1 else 2
    have hiff : ∀ f : α → Fin 3,
        (f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2) ↔ (φ f).1 = g₀ := by
      intro f
      constructor
      · rintro ⟨hf1, hf2, hf3⟩
        funext ⟨a, ha⟩
        have haU : a = t.1 ∨ a = t.2.1 ∨ a = t.2.2 := by
          simpa [q, U] using ha
        rcases haU with rfl | rfl | rfl
        · simp [φ, g₀, hf1]
        · simp [φ, g₀, h12.symm, hf2]
        · simp [φ, g₀, h13.symm, h23.symm, hf3]
      · intro hEq
        have h1 : f t.1 = g₀ ⟨t.1, by simp [q, U]⟩ := congrFun hEq ⟨t.1, by simp [q, U]⟩
        have h2 : f t.2.1 = g₀ ⟨t.2.1, by simp [q, U]⟩ := congrFun hEq ⟨t.2.1, by simp [q, U]⟩
        have h3 : f t.2.2 = g₀ ⟨t.2.2, by simp [q, U]⟩ := congrFun hEq ⟨t.2.2, by simp [q, U]⟩
        refine ⟨?_, ?_, ?_⟩
        · simpa [g₀] using h1
        · simpa [g₀, h12.symm] using h2
        · simpa [g₀, h13.symm, h23.symm] using h3
    have hfilt_eq : (Finset.univ.filter (fun f : α → Fin 3 =>
        f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card =
        Fintype.card ({a : α // ¬ q a} → Fin 3) := by
      rw [← card_univ]
      refine Finset.card_bij (fun f _ => (φ f).2) ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro f₁ hf₁ f₂ hf₂ h2eq
        apply φ.injective
        apply Prod.ext
        · exact ((hiff f₁).mp (mem_filter.mp hf₁).2).trans ((hiff f₂).mp (mem_filter.mp hf₂).2).symm
        · exact h2eq
      · intro h _
        refine ⟨φ.symm (g₀, h), ?_, ?_⟩
        · rw [mem_filter]
          refine ⟨mem_univ _, (hiff (φ.symm (g₀, h))).mpr ?_⟩
          simp [φ.apply_symm_apply]
        · simp [φ.apply_symm_apply]
    rw [hfilt_eq, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, hq_compl]
    have hpow : 3 ^ 3 * 3 ^ (Fintype.card α - 3) = 3 ^ Fintype.card α := by
      rw [← pow_add, Nat.add_sub_of_le hα_ge3]
    calc 27 * 3 ^ (Fintype.card α - 3)
        = 3 ^ 3 * 3 ^ (Fintype.card α - 3) := by ring
      _ = 3 ^ Fintype.card α := hpow
  have hdouble :
      ∑ f : α → Fin 3, 27 * (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card =
      ∑ _f : α → Fin 3, T.card := by
    calc ∑ f : α → Fin 3, 27 * (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card
        = 27 * ∑ f : α → Fin 3, (T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
            rw [mul_sum]
      _ = 27 * ∑ f : α → Fin 3, ∑ t ∈ T, if (f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2) then 1 else 0 := by
            simp only [card_filter]
      _ = 27 * ∑ t ∈ T, ∑ f : α → Fin 3, if (f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2) then 1 else 0 := by
            rw [sum_comm]
      _ = ∑ t ∈ T, 27 * (Finset.univ.filter (fun f : α → Fin 3 =>
            f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2)).card := by
            rw [mul_sum]
            refine sum_congr rfl fun t _ => ?_
            simp only [card_filter]
      _ = ∑ _t ∈ T, Fintype.card (α → Fin 3) := sum_congr rfl ht_count
      _ = T.card * Fintype.card (α → Fin 3) := by simp
      _ = Fintype.card (α → Fin 3) * T.card := mul_comm _ _
      _ = ∑ _f : α → Fin 3, T.card := by simp [card_univ]
  have hne : (Finset.univ : Finset (α → Fin 3)).Nonempty := ⟨fun _ => 0, mem_univ _⟩
  obtain ⟨f, _, hf⟩ := Finset.exists_le_of_sum_le hne (le_of_eq hdouble.symm)
  exact ⟨f, hf⟩

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R1_H2_R1_H1_R2_H3_R2.H1 := by
  intro S T hdist
  obtain ⟨f, hf⟩ := rainbow_triples_poly T hdist
  let V1 := S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = 0)
  let V2 := S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = 1)
  let V3 := S.filter (fun p => ∃ hp : p ∈ S, f ⟨p, hp⟩ = 2)
  refine ⟨V1, V2, V3, filter_subset _ _, filter_subset _ _, filter_subset _ _, ?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases (mem_filter.mp hp1).2 with ⟨_, h1⟩
    rcases (mem_filter.mp hp2).2 with ⟨_, h2⟩
    exact absurd (h1.symm.trans h2) (by decide)
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases (mem_filter.mp hp1).2 with ⟨_, h1⟩
    rcases (mem_filter.mp hp2).2 with ⟨_, h2⟩
    exact absurd (h1.symm.trans h2) (by decide)
  · rw [Finset.disjoint_left]
    intro p hp1 hp2
    rcases (mem_filter.mp hp1).2 with ⟨_, h1⟩
    rcases (mem_filter.mp hp2).2 with ⟨_, h2⟩
    exact absurd (h1.symm.trans h2) (by decide)
  · have hEq : T.filter (fun t => f t.1 = 0 ∧ f t.2.1 = 1 ∧ f t.2.2 = 2) =
        T.filter (fun t => (t.1 : ℝ²) ∈ V1 ∧ (t.2.1 : ℝ²) ∈ V2 ∧ (t.2.2 : ℝ²) ∈ V3) := by
      ext t
      simp only [mem_filter, V1, V2, V3]
      constructor
      · rintro ⟨ht, h1, h2, h3⟩
        exact ⟨ht, ⟨t.1.2, t.1.2, h1⟩, ⟨t.2.1.2, t.2.1.2, h2⟩, ⟨t.2.2.2, t.2.2.2, h3⟩⟩
      · rintro ⟨ht, ⟨_, _, h1⟩, ⟨_, _, h2⟩, ⟨_, _, h3⟩⟩
        exact ⟨ht, h1, h2, h3⟩
    rwa [← hEq]
