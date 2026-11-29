import OMAReductions.R_opg_partitioning_planar_digraphs_R1

-- Step opg-partitioning-planar-digraphs.R1.H3: hypothesis H3 of reduction opg-partitioning-planar-digraphs.R1
-- Credit: @xor2k

open scoped Classical

namespace OMA.Proof_opg_partitioning_planar_digraphs_R1_H3

open OMA.S_opg_partitioning_planar_digraphs

private lemma transGen_mem_closed {V : Type} (G : Digraph V) (S : Set V)
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S) (c : V → Fin 2) (i : Fin 2)
    {a b : V} (h : Relation.TransGen (fun x y => c x = i ∧ c y = i ∧ G.Adj x y) a b)
    (ha : a ∈ S) : b ∈ S := by
  induction h with
  | single hab => exact hclosed _ _ ha hab.2.2
  | tail _ hstep ih => exact hclosed _ _ ih hstep.2.2

private lemma lift_transGen_mem {V : Type} (G : Digraph V) (S : Set V)
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S)
    (c₁ : S → Fin 2) (c₂ : (Sᶜ : Set V) → Fin 2) (i : Fin 2)
    {a b : V}
    (h : Relation.TransGen (fun x y =>
      (if hx : x ∈ S then c₁ ⟨x, hx⟩ else c₂ ⟨x, hx⟩) = i ∧
      (if hy : y ∈ S then c₁ ⟨y, hy⟩ else c₂ ⟨y, hy⟩) = i ∧ G.Adj x y) a b)
    (ha : a ∈ S) (hb : b ∈ S) :
    Relation.TransGen (fun x y : S => c₁ x = i ∧ c₁ y = i ∧ G.Adj x.1 y.1)
      ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h with
  | single hab =>
    obtain ⟨h1, h2, h3⟩ := hab
    simp only [dif_pos ha, dif_pos hb] at h1 h2
    exact Relation.TransGen.single ⟨h1, h2, h3⟩
  | @tail y z hyz hstep ih =>
    have hy : y ∈ S := transGen_mem_closed G S hclosed _ i hyz ha
    have h1 := ih hy
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    simp only [dif_pos hy, dif_pos hb] at hs1 hs2
    exact Relation.TransGen.tail h1 ⟨hs1, hs2, hs3⟩

private lemma lift_transGen_not_mem {V : Type} (G : Digraph V) (S : Set V)
    (hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S)
    (c₁ : S → Fin 2) (c₂ : (Sᶜ : Set V) → Fin 2) (i : Fin 2)
    {a b : V}
    (h : Relation.TransGen (fun x y =>
      (if hx : x ∈ S then c₁ ⟨x, hx⟩ else c₂ ⟨x, hx⟩) = i ∧
      (if hy : y ∈ S then c₁ ⟨y, hy⟩ else c₂ ⟨y, hy⟩) = i ∧ G.Adj x y) a b)
    (ha : a ∉ S) (hb : b ∉ S) :
    Relation.TransGen (fun x y : (Sᶜ : Set V) => c₂ x = i ∧ c₂ y = i ∧ G.Adj x.1 y.1)
      ⟨a, ha⟩ ⟨b, hb⟩ := by
  induction h using Relation.TransGen.head_induction_on with
  | single hab =>
    obtain ⟨h1, h2, h3⟩ := hab
    simp only [dif_neg ha, dif_neg hb] at h1 h2
    exact Relation.TransGen.single ⟨h1, h2, h3⟩
  | @head x y hstep hyz ih =>
    have hy : y ∉ S := fun hyS => hb (transGen_mem_closed G S hclosed _ i hyz hyS)
    have h2 := ih hy
    obtain ⟨hs1, hs2, hs3⟩ := hstep
    simp only [dif_neg ha, dif_neg hy] at hs1 hs2
    exact Relation.TransGen.head ⟨hs1, hs2, hs3⟩ h2

end OMA.Proof_opg_partitioning_planar_digraphs_R1_H3

theorem OMA.solution : OMA.R_opg_partitioning_planar_digraphs_R1.H3 := by
  intro V _ G hnot_sc hproper
  open OMA.Proof_opg_partitioning_planar_digraphs_R1_H3 in
  push Not at hnot_sc
  obtain ⟨u₀, v₀, huv⟩ := hnot_sc
  let S : Set V := {w | Relation.ReflTransGen G.Adj u₀ w}
  have hclosed : ∀ a b, a ∈ S → G.Adj a b → b ∈ S := fun a b ha hab => ha.tail hab
  have hS_ne : S ≠ Set.univ := by
    intro h
    have : v₀ ∈ S := h.symm ▸ Set.mem_univ v₀
    exact huv this
  have hSc_ne : (Sᶜ : Set V) ≠ Set.univ := by
    intro h
    have : u₀ ∈ (Sᶜ : Set V) := h.symm ▸ Set.mem_univ u₀
    exact this Relation.ReflTransGen.refl
  obtain ⟨c₁, hc₁⟩ := hproper S hS_ne
  obtain ⟨c₂, hc₂⟩ := hproper (Sᶜ : Set V) hSc_ne
  let c : V → Fin 2 := fun x => if hx : x ∈ S then c₁ ⟨x, hx⟩ else c₂ ⟨x, hx⟩
  refine ⟨c, fun i x hx hcyc => ?_⟩
  by_cases hxS : x ∈ S
  · have hsub := lift_transGen_mem G S hclosed c₁ c₂ i hcyc hxS hxS
    have hx' : c₁ ⟨x, hxS⟩ = i := by
      simpa [c, dif_pos hxS] using hx
    exact hc₁ i ⟨x, hxS⟩ hx' hsub
  · have hsub := lift_transGen_not_mem G S hclosed c₁ c₂ i hcyc hxS hxS
    have hx' : c₂ ⟨x, hxS⟩ = i := by
      simpa [c, dif_neg hxS] using hx
    exact hc₂ i ⟨x, hxS⟩ hx' hsub
