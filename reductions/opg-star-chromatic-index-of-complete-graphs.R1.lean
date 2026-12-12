import OMAStatements.S_opg_star_chromatic_index_of_complete_graphs

/-!
# Star edge coloring by refining endpoint sums

On an edge `{x, y}`, the sum of the endpoint labels is already a proper color
and prevents alternating 4-cycles. Only 4-edge paths with alternating sums
need extra labels. Their even and odd vertices form two arithmetic progressions
of lengths three and two, in opposite directions. The two hypotheses seek
bounded secondary palettes for the cases where the progressions occupy disjoint
intervals and where their intervals overlap.
-/

namespace OMA.R_opg_star_chromatic_index_of_complete_graphs_R1

open OMA.S_opg_star_chromatic_index_of_complete_graphs

private def Separated {n : ℕ} (v : Fin 5 → Fin n) : Prop :=
  ∃ t : ℕ,
    ((v 0).val ≤ t ∧ (v 2).val ≤ t ∧ (v 4).val ≤ t ∧ t < (v 1).val ∧ t < (v 3).val) ∨
    ((v 1).val ≤ t ∧ (v 3).val ≤ t ∧ t < (v 0).val ∧ t < (v 2).val ∧ t < (v 4).val)

private def AlternatingSums {n : ℕ} (v : Fin 5 → Fin n) : Prop :=
  (v 0).val + (v 1).val = (v 2).val + (v 3).val ∧
    (v 1).val + (v 2).val = (v 3).val + (v 4).val

private def AlternatingLabels {n m : ℕ} (c : Sym2 (Fin n) → Fin m)
    (v : Fin 5 → Fin n) : Prop :=
  c s(v 0, v 1) = c s(v 2, v 3) ∧ c s(v 1, v 2) = c s(v 3, v 4)

/-- A bounded refinement for alternating-sum paths whose parity classes are separated by a cut. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, ∃ c : Sym2 (Fin n) → Fin A,
    ∀ v : Fin 5 → Fin n, Function.Injective v → AlternatingSums v → Separated v →
      ¬ AlternatingLabels c v

/-- A bounded refinement for alternating-sum paths whose parity intervals overlap. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ n : ℕ, ∃ c : Sym2 (Fin n) → Fin B,
    ∀ v : Fin 5 → Fin n, Function.Injective v → AlternatingSums v → ¬ Separated v →
      ¬ AlternatingLabels c v

private def endpointSum {n : ℕ} : Sym2 (Fin n) → Fin (2 * n) :=
  Sym2.lift ⟨fun a b => ⟨a.val + b.val, by have ha := a.isLt; have hb := b.isLt; omega⟩,
    fun a b => Fin.ext (Nat.add_comm _ _)⟩

private theorem endpointSum_val {n : ℕ} (a b : Fin n) :
    (endpointSum s(a, b)).val = a.val + b.val := rfl

theorem main : H1 → H2 → type_of% @OMA.S_opg_star_chromatic_index_of_complete_graphs.main := by
  classical
  rintro ⟨A, separatedLabels⟩ ⟨B, overlappingLabels⟩
  refine ⟨A * (B * 2), fun n => ?_⟩
  obtain ⟨c₁, avoid₁⟩ := separatedLabels n
  obtain ⟨c₂, avoid₂⟩ := overlappingLabels n
  let col (e : Sym2 (Fin n)) : Fin ((A * (B * 2)) * n) :=
    Fin.cast (by simp only [Nat.mul_assoc])
      (finProdFinEquiv (c₁ e, finProdFinEquiv (c₂ e, endpointSum e)))
  have components {e f : Sym2 (Fin n)} (h : col e = col f) :
      c₁ e = c₁ f ∧ c₂ e = c₂ f ∧ endpointSum e = endpointSum f := by
    simpa only [col, Fin.cast_inj, Equiv.apply_eq_iff_eq, Prod.mk.injEq] using h
  have sums {a b c d : Fin n} (h : col s(a, b) = col s(c, d)) :
      a.val + b.val = c.val + d.val := by
    simpa only [endpointSum_val] using congrArg Fin.val (components h).2.2
  refine ⟨col, ?_, ?_, ?_⟩
  · intro v hv conflict
    have heq := sums conflict
    have same : v 0 = v 2 := Fin.ext (by omega)
    exact (by decide : (0 : Fin 3) ≠ 2) (hv same)
  · rintro v hv ⟨first, second⟩
    have hs : AlternatingSums v := ⟨sums first, sums second⟩
    by_cases h : Separated v
    · exact avoid₁ v hv hs h ⟨(components first).1, (components second).1⟩
    · exact avoid₂ v hv hs h ⟨(components first).2.1, (components second).2.1⟩
  · rintro v hv ⟨first, second⟩
    have h₁ := sums first
    have h₂ := sums second
    have same : v 1 = v 3 := Fin.ext (by omega)
    exact (by decide : (1 : Fin 4) ≠ 3) (hv same)

end OMA.R_opg_star_chromatic_index_of_complete_graphs_R1
