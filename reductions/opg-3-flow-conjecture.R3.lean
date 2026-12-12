import OMAStatements.S_opg_3_flow_conjecture

/-!
Reduction of `opg-3-flow-conjecture` (Tutte's 3-flow conjecture):
1. Unconditionally discharges graphs with `|V| ≤ 1` and eliminates all loops (`tail e = head e`)
   by assigning flow `1` on every loop while preserving 4-edge-connectivity.
2. Splits loopless 4-edge-connected multigraphs (`2 ≤ |V|`) into 6-edge-connected multigraphs
   (`H1`, Lovász–Thomassen–Wu–Zhang 2013) and 4- or 5-edge-connected multigraphs (`H2`).
-/

namespace OMA.R_opg_3_flow_conjecture_R3

open OMA.S_opg_3_flow_conjecture

/-- Loopless 6-edge-connected multigraphs with `2 ≤ |V|` admit a nowhere-zero 3-flow. -/
def H1 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    2 ≤ Fintype.card V → (∀ e, tail e ≠ head e) →
    EdgeConnected tail head 6 → ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

/-- Loopless 4-edge-connected multigraphs (`2 ≤ |V|`) that are not 6-edge-connected. -/
def H2 : Prop :=
  ∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq V] (tail head : E → V),
    2 ≤ Fintype.card V → (∀ e, tail e ≠ head e) →
    EdgeConnected tail head 4 → ¬ EdgeConnected tail head 6 →
    ∃ f : E → ℤ, IsNowhereZeroFlow tail head 3 f

theorem main : H1 → H2 → type_of% @OMA.S_opg_3_flow_conjecture.main := by
  intro h1 h2 V E _ _ _ tail head hconn
  classical
  by_cases hV1 : Fintype.card V ≤ 1
  · have hsub : Subsingleton V := Fintype.card_le_one_iff_subsingleton.mp hV1
    refine ⟨fun _ => 1, fun _ => by norm_num, fun v => ?_⟩
    congr 1
    ext e
    simp [Subsingleton.elim (head e) v, Subsingleton.elim (tail e) v]
  · have hV2 : 2 ≤ Fintype.card V := by omega
    let E' := {e : E // tail e ≠ head e}
    let tail' : E' → V := fun e => tail e.1
    let head' : E' → V := fun e => head e.1
    have hloop' : ∀ e : E', tail' e ≠ head' e := fun e => e.2
    have hconn' : EdgeConnected tail' head' 4 := by
      intro S hScard u w
      let S0 : Finset E := S.map ⟨Subtype.val, Subtype.val_injective⟩
      have hS0 : S0.card < 4 := by simpa [S0] using hScard
      have hreach := hconn S0 hS0 u w
      induction hreach with
      | refl => exact Relation.ReflTransGen.refl
      | @tail b c _ hadj ih =>
        by_cases hbc : b = c
        · subst hbc; exact ih
        · refine ih.tail ?_
          rcases hadj with ⟨e, heS0, hdir⟩
          have hne : tail e ≠ head e := by
            rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hbc
            · exact Ne.symm hbc
          refine ⟨⟨e, hne⟩, ?_, hdir⟩
          intro hmem
          exact heS0 (Finset.mem_map.mpr ⟨⟨e, hne⟩, hmem, rfl⟩)
    have hflow' : ∃ f' : E' → ℤ, IsNowhereZeroFlow tail' head' 3 f' := by
      by_cases h6 : EdgeConnected tail' head' 6
      · exact h1 V E' tail' head' hV2 hloop' h6
      · exact h2 V E' tail' head' hV2 hloop' hconn' h6
    obtain ⟨f', hf'bnd, hf'cons⟩ := hflow'
    let f : E → ℤ := fun e => if h : tail e ≠ head e then f' ⟨e, h⟩ else 1
    refine ⟨f, ?_, ?_⟩
    · intro e
      by_cases h : tail e ≠ head e
      · simp only [f, dif_pos h]; exact hf'bnd ⟨e, h⟩
      · simp only [f, dif_neg h]; norm_num
    · intro v
      have hv := hf'cons v
      have hsplit_head :
          (∑ e ∈ Finset.univ.filter (fun e => head e = v), f e) =
          (∑ e ∈ Finset.univ.filter (fun e => head e = v ∧ tail e ≠ head e), f e) +
          (∑ e ∈ Finset.univ.filter (fun e => head e = v ∧ tail e = head e), f e) := by
        rw [← Finset.sum_union]
        · congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          tauto
        · rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
          exact he1.2 he2.2
      have hsplit_tail :
          (∑ e ∈ Finset.univ.filter (fun e => tail e = v), f e) =
          (∑ e ∈ Finset.univ.filter (fun e => tail e = v ∧ tail e ≠ head e), f e) +
          (∑ e ∈ Finset.univ.filter (fun e => tail e = v ∧ tail e = head e), f e) := by
        rw [← Finset.sum_union]
        · congr 1
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
          tauto
        · rw [Finset.disjoint_left]
          intro e he1 he2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he1 he2
          exact he1.2 he2.2
      have hloops :
          (Finset.univ.filter fun e => head e = v ∧ tail e = head e) =
          (Finset.univ.filter fun e => tail e = v ∧ tail e = head e) := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨by rw [h2, h1], h2⟩
        · rintro ⟨h1, h2⟩; exact ⟨by rw [← h2, h1], h2⟩
      have hnonloop_head :
          (∑ e ∈ Finset.univ.filter (fun e => head e = v ∧ tail e ≠ head e), f e) =
          (∑ e ∈ Finset.univ.filter (fun e : E' => head' e = v), f' e) := by
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.2⟩) ?_ ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact he.1
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro e' he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
          refine ⟨e'.1, ?_, Subtype.eta e' e'.2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he', e'.2⟩
        · intro e he
          have hne := (Finset.mem_filter.mp he).2.2
          simp only [f, dif_pos hne]
      have hnonloop_tail :
          (∑ e ∈ Finset.univ.filter (fun e => tail e = v ∧ tail e ≠ head e), f e) =
          (∑ e ∈ Finset.univ.filter (fun e : E' => tail' e = v), f' e) := by
        refine Finset.sum_bij (fun e he => ⟨e, (Finset.mem_filter.mp he).2.2⟩) ?_ ?_ ?_ ?_
        · intro e he
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he ⊢
          exact he.1
        · intro a _ b _ h; exact congrArg Subtype.val h
        · intro e' he'
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he'
          refine ⟨e'.1, ?_, Subtype.eta e' e'.2⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨he', e'.2⟩
        · intro e he
          have hne := (Finset.mem_filter.mp he).2.2
          simp only [f, dif_pos hne]
      rw [hsplit_head, hsplit_tail, hloops, hnonloop_head, hnonloop_tail, hv]

end OMA.R_opg_3_flow_conjecture_R3
