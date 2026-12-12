import OMAReductions.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1

-- Credit: @NathanNT
open Finset

-- Give each point a local number in its level set. No compatibility
-- is needed between level sets for different values of the function.
private lemma number_levels {α : Type} (W : Finset α) (g : α → ℝ)
    (h : ∀ c, (W.filter fun p => g p = c).card ≤ 4) :
    ∃ r : α → Fin 4, ∀ p ∈ W, ∀ q ∈ W, g p = g q → r p = r q → p = q := by
  classical
  let V (c : ℝ) := W.filter fun p => g p = c
  have he (c : ℝ) : Nonempty (↥(V c) ↪ Fin 4) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [V] using h c
  let e (c : ℝ) := (he c).some
  let a (c : ℝ) (p : α) := if hp : p ∈ V c then e c ⟨p,hp⟩ else 0
  refine ⟨fun p => a (g p) p, ?_⟩
  intro p hp q hq hsame heq
  have hp' : p ∈ V (g q) := mem_filter.mpr ⟨hp,hsame⟩
  have hq' : q ∈ V (g q) := mem_filter.mpr ⟨hq,rfl⟩
  change a (g p) p = a (g q) q at heq
  rw [hsame] at heq
  simp only [a,dif_pos hp',dif_pos hq'] at heq
  exact congrArg Subtype.val ((e (g q)).injective heq)

private lemma largest_fiber {ι C : Type} [Fintype C] [Nonempty C] [DecidableEq C]
    (G : Finset ι) (code : ι → C) :
    ∃ s, G.card ≤ (G.filter fun e => code e = s).card * Fintype.card C := by
  let fiber (c : C) := G.filter fun e => code e = c
  obtain ⟨s,_,hs⟩ := (univ : Finset C).exists_max_image (fun z => (fiber z).card) univ_nonempty
  refine ⟨s,?_⟩
  calc
    _ = ∑ z, (fiber z).card := card_eq_sum_card_fiberwise (fun e _ => mem_univ (code e))
    _ ≤ ∑ _z : C, (fiber s).card := sum_le_sum hs
    _ = _ := by simp [Nat.mul_comm,fiber]

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R1_H2_R2_H1_R1.H3 := by
  classical
  let C := Fin 4 → Fin 4 → Fin 4
  have hc : 0 < (Fintype.card C : ℝ) := by exact_mod_cast Fintype.card_pos
  refine ⟨1 / (Fintype.card C : ℝ), by positivity, ?_⟩
  intro α ι W D v f A hf hw hv
  choose r hr using fun i => number_levels W (f i) (hf i)
  choose p hp hmem using fun (e : ↥D) j => hv e e.property j
  let color (u : α) (i : Fin 4) := r i u
  let code (e : ↥D) : C := fun j => color (p e j)
  let fiber (c : C) := D.attach.filter fun e => code e = c
  obtain ⟨s,hs⟩ := largest_fiber D.attach code
  have bound : D.card ≤ (fiber s).card * Fintype.card C := by
    rw [card_attach] at hs
    exact hs
  let B (j : Fin 4) := (A j).filter fun u => color u = s j
  refine ⟨B,(fiber s).image Subtype.val,fun _ => filter_subset _ _,?_,?_,?_,?_⟩
  · intro i j x hx y hy he
    obtain ⟨hx',hcx⟩ := mem_filter.mp hx
    obtain ⟨hy',hcy⟩ := mem_filter.mp hy
    exact hr i _ (hw j hx') _ (hw j hy') he (congrFun (hcx.trans hcy.symm) i)
  · intro e he
    obtain ⟨d,_,rfl⟩ := mem_image.mp he
    exact d.property
  · rw [card_image_of_injective _ Subtype.val_injective, div_mul_eq_mul_div, one_mul, div_le_iff₀ hc]
    exact_mod_cast bound
  intro e he j
  obtain ⟨d,hd,rfl⟩ := mem_image.mp he
  exact ⟨p d j,mem_filter.mpr ⟨hp d j,congrFun (mem_filter.mp hd).2 j⟩,hmem d j⟩
