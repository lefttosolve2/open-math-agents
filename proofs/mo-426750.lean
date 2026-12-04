import OMAStatements.S_mo_426750
import Mathlib

/-!
The statement fails already for `d = 1`. The zero weight is a weighted expander with `η = 0`, and
`η = 0` satisfies the relative bound, so the claim would give every complex the overlap property
with one fixed `δ`. Take `m + 1` disjoint edges with `1 < δ * (m + 1)` and the continuous map that
sends a point to the weighted sum of the indices of its vertices: it is constant on each edge, with
different values on different edges, so every fibre meets at most one edge.
-/

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_426750.main) := by
  intro h
  obtain ⟨δ, hδ, hall⟩ := h 1 Nat.one_pos
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / δ)
  let K : OMA.S_mo_426750.Complex 1 (Fin (m + 1) × Fin (1 + 1)) (Fin (m + 1)) :=
    { vertices := fun s => ⟨fun i => (s, i), fun i j hij => (Prod.ext_iff.mp hij).2⟩
      distinct := by
        intro s t hst
        have h2 : Set.range (fun i : Fin (1 + 1) => ((s, i) : Fin (m + 1) × Fin (1 + 1))) =
            Set.range (fun i : Fin (1 + 1) => ((t, i) : Fin (m + 1) × Fin (1 + 1))) := hst
        have h1 : ((s, 0) : Fin (m + 1) × Fin (1 + 1)) ∈
            Set.range (fun i : Fin (1 + 1) => ((t, i) : Fin (m + 1) × Fin (1 + 1))) := by
          rw [← h2]
          exact ⟨0, rfl⟩
        obtain ⟨i, hi⟩ := h1
        exact ((Prod.ext_iff.mp hi).1).symm }
  have hexp : K.IsWeightedExpander (fun _ => 0) 0 := by
    intro f _
    simp
  have hrel : (0 : ℝ) ≤ |∑ s : Fin (m + 1), (fun _ : Fin (m + 1) => (0 : ℝ)) s| / 2 := by
    simp
  have hov := hall (Fin (m + 1) × Fin (1 + 1)) (Fin (m + 1)) K (fun _ => 0) 0 hexp hrel
  let f : C(K.Realization, Fin 1 → ℝ) :=
    ⟨fun x _ => ∑ v : Fin (m + 1) × Fin (1 + 1), x.val v * ((v.1 : ℕ) : ℝ), by
      refine continuous_pi fun _ => continuous_finsetSum _ fun v _ => ?_
      exact ((continuous_apply v).comp continuous_subtype_val).mul continuous_const⟩
  obtain ⟨y, hy⟩ := hov f
  have hface : ∀ (s : Fin (m + 1)) (x : K.Realization), K.InFace s x.val →
      f x = fun _ => ((s : ℕ) : ℝ) := by
    intro s x hx
    funext _
    show ∑ v : Fin (m + 1) × Fin (1 + 1), x.val v * ((v.1 : ℕ) : ℝ) = ((s : ℕ) : ℝ)
    have e : ∀ v ∈ (Finset.univ : Finset (Fin (m + 1) × Fin (1 + 1))),
        x.val v * ((v.1 : ℕ) : ℝ) = x.val v * ((s : ℕ) : ℝ) := by
      intro v _
      by_cases hv : v.1 = s
      · rw [hv]
      · have h0 : x.val v = 0 := by
          apply hx
          rintro ⟨i, hi⟩
          apply hv
          exact (congrArg Prod.fst hi).symm
        rw [h0, zero_mul, zero_mul]
    rw [Finset.sum_congr rfl e, ← Finset.sum_mul, x.property.2.1, one_mul]
  have hcard : ∀ F : Finset (Fin (m + 1)),
      (∀ s ∈ F, ∃ x : K.Realization, K.InFace s x.val ∧ f x = y) → (F.card : ℝ) ≤ 1 := by
    intro F hF
    have h1 : F.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s hs t ht
      obtain ⟨x, hx, hxy⟩ := hF s hs
      obtain ⟨x', hx', hxy'⟩ := hF t ht
      have h2 := hface s x hx
      have h3 := hface t x' hx'
      rw [hxy] at h2
      rw [hxy'] at h3
      have h4 : ((s : ℕ) : ℝ) = ((t : ℕ) : ℝ) := congrFun (h2.symm.trans h3) 0
      exact Fin.ext (Nat.cast_injective h4)
    exact_mod_cast h1
  have h7 : δ * (Fintype.card (Fin (m + 1)) : ℝ) ≤ 1 := by
    classical
    refine le_trans hy (hcard _ ?_)
    intro s hs
    exact (Finset.mem_filter.mp hs).2
  rw [Fintype.card_fin] at h7
  push_cast at h7
  have h8 : 1 < (m : ℝ) * δ := (div_lt_iff₀ hδ).mp hm
  nlinarith [h7, h8, hδ]
