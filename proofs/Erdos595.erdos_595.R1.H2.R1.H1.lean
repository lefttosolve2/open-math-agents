import OMAReductions.R_Erdos595_erdos_595_R1_H2_R1

/-!
Proof of `Erdos595.erdos_595.R1.H2.R1.H1`.

1. **Ramsey-forced infinitude**: suppose `¬ Infinite V`, so `Finite V` and hence `Finite X.edgeSet`.
   Choosing an injection `e : X.edgeSet ↪ ℕ` gives an edge labeling `c : X.EdgeLabeling ℕ` that
   assigns distinct colors to distinct edges. Every color class `c.labelGraph n` therefore has at
   most one edge, so it cannot contain a `3`-clique (`s.card = 3` gives `3` distinct vertices
   `u, v, w` with two distinct edges `s(u, v) ≠ s(u, w)` of the same color `n`, contradiction).
2. **Continuum embedding criterion**: since `Cardinal.mk (ℕ → Bool) = 2 ^ ℵ₀ = Cardinal.continuum`,
   `Cardinal.mk α ≤ Cardinal.continuum` directly yields `Nonempty (α ↪ (ℕ → Bool))` via
   `Cardinal.le_def`.
-/

namespace OMA.P_Erdos595_erdos_595_R1_H2_R1_H1

open SimpleGraph Cardinal

private lemma infinite_of_countable_triangle_ramsey (V : Type) (X : SimpleGraph V)
    (hram : ∀ c : X.EdgeLabeling ℕ, ∃ n, ¬ (c.labelGraph n).CliqueFree 3) : Infinite V := by
  classical
  by_contra hnotinf
  haveI : Finite V := not_infinite_iff_finite.mp hnotinf
  haveI : Finite X.edgeSet := Subtype.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin X.edgeSet
  let c : X.EdgeLabeling ℕ := fun x => (e x).val
  obtain ⟨n, hn⟩ := hram c
  unfold SimpleGraph.CliqueFree at hn
  push Not at hn
  obtain ⟨s, hs⟩ := hn
  have hs3 : s.card = 3 := hs.2
  obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hs3
  have hadj_uv : (c.labelGraph n).Adj u v :=
    hs.1 (by simp) (by simp) huv
  have hadj_uw : (c.labelGraph n).Adj u w :=
    hs.1 (by simp) (by simp) huw
  obtain ⟨⟨h1_mem, h1_c⟩, -⟩ := hadj_uv
  obtain ⟨⟨h2_mem, h2_c⟩, -⟩ := hadj_uw
  have heq_val : (e ⟨s(u, v), h1_mem⟩).val = (e ⟨s(u, w), h2_mem⟩).val :=
    h1_c.trans h2_c.symm
  have heq_sub : (⟨s(u, v), h1_mem⟩ : X.edgeSet) = ⟨s(u, w), h2_mem⟩ :=
    e.injective (Fin.ext heq_val)
  have heq_sym2 : s(u, v) = s(u, w) := congrArg Subtype.val heq_sub
  rw [Sym2.eq_iff] at heq_sym2
  rcases heq_sym2 with ⟨_, rfl⟩ | ⟨rfl, _⟩
  · exact hvw rfl
  · exact huw rfl

private lemma embedding_of_le_continuum (α : Type)
    (h : Cardinal.mk α ≤ Cardinal.continuum) : Nonempty (α ↪ (ℕ → Bool)) := by
  have hmk : Cardinal.mk (ℕ → Bool) = Cardinal.continuum := by
    rw [Cardinal.mk_arrow, Cardinal.mk_bool, Cardinal.mk_nat, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.two_power_aleph0
  rw [← hmk] at h
  exact (Cardinal.le_def α (ℕ → Bool)).mp h

end OMA.P_Erdos595_erdos_595_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos595_erdos_595_R1_H2_R1.H1 :=
  ⟨OMA.P_Erdos595_erdos_595_R1_H2_R1_H1.infinite_of_countable_triangle_ramsey,
   OMA.P_Erdos595_erdos_595_R1_H2_R1_H1.embedding_of_le_continuum⟩
