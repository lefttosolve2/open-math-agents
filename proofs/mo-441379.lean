import OMAStatements.S_mo_441379

/-!
# Proof of OMA.S_mo_441379.main

Apply Hales-Jewett (`Combinatorics.Line.exists_mono_in_high_dimension`) to the `4`-element
alphabet `Fin 2 × Fin 2` and color palette `Fin r`, embedding `ι → Fin 2 × Fin 2` into
`ℕ × ℕ` by summing the first and second coordinates over `i : ι`. A monochromatic line
`l` has at least one wildcard coordinate (`l.proper`), so evaluating `l` at
`(0, 0), (1, 0), (0, 1), (1, 1)` produces a monochromatic axis-aligned square
`(x, y), (x + d, y), (x, y + d), (x + d, y + d)` with `d > 0`.
-/

namespace OMA.P_mo_441379

private lemma line_apply_eq {α ι : Type*} (l : Combinatorics.Line α ι) (a : α) (i : ι) :
    l a i = (l.idxFun i).getD a :=
  rfl

private lemma sum_coord_eq_add {ι : Type*} [Fintype ι] (l : Combinatorics.Line (Fin 2 × Fin 2) ι)
    (a b : Fin 2 × Fin 2) (proj : Fin 2 × Fin 2 → Fin 2)
    (hnone : (proj a).val = (proj b).val + 1) :
    (∑ i : ι, (proj (l a i)).val) =
      (∑ i : ι, (proj (l b i)).val) + (Finset.univ.filter fun i => l.idxFun i = none).card := by
  calc
    (∑ i : ι, (proj (l a i)).val)
      = ∑ i : ι, ((proj (l b i)).val + if l.idxFun i = none then 1 else 0) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [line_apply_eq l a i, line_apply_eq l b i]
          cases l.idxFun i with
          | none => simp [hnone]
          | some c => simp
    _ = (∑ i : ι, (proj (l b i)).val) + ∑ i : ι, (if l.idxFun i = none then 1 else 0) :=
          Finset.sum_add_distrib
    _ = (∑ i : ι, (proj (l b i)).val) + (Finset.univ.filter fun i => l.idxFun i = none).card := by
          rw [Finset.card_filter]

private lemma sum_coord_eq_same {ι : Type*} [Fintype ι] (l : Combinatorics.Line (Fin 2 × Fin 2) ι)
    (a b : Fin 2 × Fin 2) (proj : Fin 2 × Fin 2 → Fin 2)
    (hnone : (proj a).val = (proj b).val) :
    (∑ i : ι, (proj (l a i)).val) = ∑ i : ι, (proj (l b i)).val := by
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [line_apply_eq l a i, line_apply_eq l b i]
  cases l.idxFun i with
  | none => simp [hnone]
  | some c => simp

end OMA.P_mo_441379

theorem OMA.solution : type_of% @OMA.S_mo_441379.main := by
  intro r C
  obtain ⟨ι, _, hHJ⟩ :=
    Combinatorics.Line.exists_mono_in_high_dimension (Fin 2 × Fin 2) (Fin r)
  let Φ : (ι → Fin 2 × Fin 2) → ℕ × ℕ := fun w =>
    (∑ i : ι, (w i).1.val, ∑ i : ι, (w i).2.val)
  obtain ⟨l, c, hc⟩ := hHJ (fun w => C (Φ w))
  dsimp only at hc
  let d : ℕ := (Finset.univ.filter fun i => l.idxFun i = none).card
  have hd : 0 < d := by
    obtain ⟨i₀, hi₀⟩ := l.proper
    exact Finset.card_pos.mpr ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
  let x : ℕ := ∑ i : ι, (l (0, 0) i).1.val
  let y : ℕ := ∑ i : ι, (l (0, 0) i).2.val
  have h00 : Φ (l (0, 0)) = (x, y) := rfl
  have h10 : Φ (l (1, 0)) = (x + d, y) := Prod.ext
    (OMA.P_mo_441379.sum_coord_eq_add l (1, 0) (0, 0) Prod.fst (by decide))
    (OMA.P_mo_441379.sum_coord_eq_same l (1, 0) (0, 0) Prod.snd (by decide))
  have h01 : Φ (l (0, 1)) = (x, y + d) := Prod.ext
    (OMA.P_mo_441379.sum_coord_eq_same l (0, 1) (0, 0) Prod.fst (by decide))
    (OMA.P_mo_441379.sum_coord_eq_add l (0, 1) (0, 0) Prod.snd (by decide))
  have h11 : Φ (l (1, 1)) = (x + d, y + d) := Prod.ext
    (OMA.P_mo_441379.sum_coord_eq_add l (1, 1) (0, 0) Prod.fst (by decide))
    (OMA.P_mo_441379.sum_coord_eq_add l (1, 1) (0, 0) Prod.snd (by decide))
  refine ⟨x, y, d, hd, ?_, ?_, ?_⟩
  · rw [← h00, ← h10, hc (0, 0), hc (1, 0)]
  · rw [← h00, ← h01, hc (0, 0), hc (0, 1)]
  · rw [← h00, ← h11, hc (0, 0), hc (1, 1)]
