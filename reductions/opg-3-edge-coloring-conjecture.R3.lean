import OMAStatements.S_opg_3_edge_coloring_conjecture

/-!
Reduction of `opg-3-edge-coloring-conjecture` (4-flow form):
1. Unconditionally discharges every multigraph containing a loop (`∃ e, src e = tgt e`), since
   zeroing out the flow on that loop preserves conservation identically.
2. Splits loopless connected cubic multigraphs (`2 < |V|`) into those having parallel edges
   (`H1`) and simple connected cubic graphs (`H2`).
-/

namespace OMA.R_opg_3_edge_coloring_conjecture_R3

open OMA.S_opg_3_edge_coloring_conjecture

/-- Loopless connected cubic multigraphs (`2 < |V|`) with at least one pair of parallel edges. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ e, src e ≠ tgt e) →
    (∃ e₁ e₂ : E, e₁ ≠ e₂ ∧
      ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

/-- Simple connected cubic graphs (`2 < |V|`, loopless and without parallel edges). -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] (src tgt : E → V),
    (underlying src tgt).Connected → 2 < Fintype.card V →
    (∀ e, src e ≠ tgt e) →
    (∀ e₁ e₂ : E, e₁ ≠ e₂ →
      ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))) →
    (∀ v : V, (Finset.univ.filter fun e => src e = v).card +
      (Finset.univ.filter fun e => tgt e = v).card = 3) →
    (∃ f : E → ℤ, (∀ d, 0 < |f d| ∧ |f d| < 4) ∧ IsConservative src tgt f) →
      ∃ e : E, ∃ f : E → ℤ, f e = 0 ∧ (∀ d, d ≠ e → 0 < |f d| ∧ |f d| < 4) ∧
        IsConservative src tgt f

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_edge_coloring_conjecture.main := by
  intro h1 h2 V E _ _ _ src tgt hconn hcard hdeg hflow
  classical
  by_cases hloop : ∃ e : E, src e = tgt e
  · obtain ⟨e₀, he₀⟩ := hloop
    obtain ⟨f, hfbnd, hfcons⟩ := hflow
    let f' : E → ℤ := fun d => if d = e₀ then 0 else f d
    refine ⟨e₀, f', by simp [f'], fun d hd => by simpa [f', hd] using hfbnd d, fun v => ?_⟩
    have hv := hfcons v
    by_cases hve : tgt e₀ = v
    · have hse : src e₀ = v := he₀.trans hve
      have h1 : (∑ d ∈ Finset.univ.filter (fun d => tgt d = v), f' d) + f e₀ =
          ∑ d ∈ Finset.univ.filter (fun d => tgt d = v), f d := by
        have hmem : e₀ ∈ Finset.univ.filter (fun d => tgt d = v) := by simp [hve]
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        have hrest :
            ∑ d ∈ (Finset.univ.filter (fun d => tgt d = v)).erase e₀, f' d =
            ∑ d ∈ (Finset.univ.filter (fun d => tgt d = v)).erase e₀, f d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hne : d ≠ e₀ := (Finset.mem_erase.mp hd).1
          simp [f', hne]
        simp only [f', ite_true, zero_add, hrest]
        ring
      have h2 : (∑ d ∈ Finset.univ.filter (fun d => src d = v), f' d) + f e₀ =
          ∑ d ∈ Finset.univ.filter (fun d => src d = v), f d := by
        have hmem : e₀ ∈ Finset.univ.filter (fun d => src d = v) := by simp [hse]
        rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
        have hrest :
            ∑ d ∈ (Finset.univ.filter (fun d => src d = v)).erase e₀, f' d =
            ∑ d ∈ (Finset.univ.filter (fun d => src d = v)).erase e₀, f d := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hne : d ≠ e₀ := (Finset.mem_erase.mp hd).1
          simp [f', hne]
        simp only [f', ite_true, zero_add, hrest]
        ring
      linarith
    · have hse : src e₀ ≠ v := by rw [he₀]; exact hve
      have ht_eq : ∑ d ∈ Finset.univ.filter (fun d => tgt d = v), f' d =
          ∑ d ∈ Finset.univ.filter (fun d => tgt d = v), f d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hne : d ≠ e₀ := by
          rintro rfl
          exact hve (Finset.mem_filter.mp hd).2
        simp [f', hne]
      have hs_eq : ∑ d ∈ Finset.univ.filter (fun d => src d = v), f' d =
          ∑ d ∈ Finset.univ.filter (fun d => src d = v), f d := by
        refine Finset.sum_congr rfl fun d hd => ?_
        have hne : d ≠ e₀ := by
          rintro rfl
          exact hse (Finset.mem_filter.mp hd).2
        simp [f', hne]
      rw [ht_eq, hs_eq]
      exact hv
  · have hloop' : ∀ e : E, src e ≠ tgt e := fun e h => hloop ⟨e, h⟩
    by_cases hpar : ∃ e₁ e₂ : E, e₁ ≠ e₂ ∧
        ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂))
    · exact h1 V E src tgt hconn hcard hloop' hpar hdeg hflow
    · have hpar' : ∀ e₁ e₂ : E, e₁ ≠ e₂ →
          ¬ ((src e₁ = src e₂ ∧ tgt e₁ = tgt e₂) ∨ (src e₁ = tgt e₂ ∧ tgt e₁ = src e₂)) :=
        fun e₁ e₂ hne h => hpar ⟨e₁, e₂, hne, h⟩
      exact h2 V E src tgt hconn hcard hloop' hpar' hdeg hflow

end OMA.R_opg_3_edge_coloring_conjecture_R3
