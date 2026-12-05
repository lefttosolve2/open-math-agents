import OMAStatements.S_arxiv_2009_04606

open OMA.S_arxiv_2009_04606 SimpleGraph
open scoped ENat SimpleGraph

namespace ForbiddenGraphs

/- The second coordinate records the color, hence is the residue modulo r. -/
private theorem host {m r : ℕ} {G : SimpleGraph (Fin m)} (c : G.Coloring (Fin r)) :
    G ⊑ turanGraph (m*r) r := by
  let v (i : Fin m) := finProdFinEquiv (i,c i)
  have residue (i : Fin m) : (v i).val % r = (c i).val := by
    change ((c i).val+r*i.val) % r = _
    simp [Nat.mod_eq_of_lt (c i).isLt]
  refine ⟨⟨⟨v, ?_⟩,?_⟩⟩
  · intro i j e
    rw [turanGraph_adj,residue,residue]
    exact fun h => c.valid e (Fin.ext h)
  · intro i j hij
    exact congrArg Prod.fst (finProdFinEquiv.injective hij)

private theorem criterion (F : Set FiniteGraph) (r : ℕ) (hr : 0<r) :
    admissible F r ↔ (r:ℕ∞)+1 ≤ sInf ((fun H : FiniteGraph => H.2.chromaticNumber) '' F) := by
  constructor
  · intro h
    apply le_sInf
    rintro _ ⟨H, hH, rfl⟩
    apply ENat.natCast_add_one_le_iff.mpr
    by_contra! hcol
    obtain ⟨c⟩ := chromaticNumber_le_iff_colorable.mp hcol
    obtain ⟨G, hG, hf⟩ := h (H.1*r)
    exact hf H hH ((host c).trans hG)
  · intro h n
    refine ⟨turanGraph n r, IsContained.rfl, ?_⟩
    rintro H hH ⟨e⟩
    have hc : (turanGraph n r).Colorable r := by
      refine ⟨Coloring.mk (fun i => ⟨i.val % r,Nat.mod_lt _ hr⟩) ?_⟩
      intro i j hij he
      exact hij (congrArg Fin.val he)
    have hle := chromaticNumber_le_iff_colorable.mpr (hc.of_hom e.toHom)
    have hgt := ENat.natCast_add_one_le_iff.mp (h.trans (sInf_le (Set.mem_image_of_mem _ hH)))
    exact (not_lt_of_ge hle) hgt

private def levels (q : ℕ∞) : Set ℕ∞ :=
  {x | x=0 ∨ ∃ r : ℕ, 0<r ∧ x=r ∧ (r:ℕ∞)+1 ≤ q}

private theorem levelSup (q : ℕ∞) : sSup (levels q)+1 = max q 1 := by
  induction q using ENat.recTopCoe with
  | top =>
    have h : sSup (levels ⊤) = ⊤ := by
      apply ENat.eq_top_iff_forall_ge.mpr
      intro n
      apply le_sSup
      cases n with
      | zero => exact Or.inl rfl
      | succ n => exact Or.inr ⟨n+1,Nat.zero_lt_succ _,rfl,le_top⟩
    simp [h]
  | coe n =>
    cases n with
    | zero =>
      have h : sSup (levels 0)=0 := by
        apply le_antisymm _ bot_le
        apply sSup_le
        rintro x (rfl | ⟨k,_,rfl,hk⟩)
        · rfl
        · exact le_trans (by simp) hk
      simp [h]
    | succ n =>
      have h : sSup (levels (n+1))=n := by
        apply le_antisymm
        · apply sSup_le
          rintro x (rfl | ⟨k,_,rfl,hk⟩)
          · exact bot_le
          · have hk' : k < n+1 := by exact_mod_cast (ENat.natCast_add_one_le_iff.mp hk : (k:ℕ∞)<n+1)
            exact_mod_cast Nat.le_of_lt_succ hk'
        · apply le_sSup
          rcases Nat.eq_zero_or_pos n with rfl | hn
          · exact Or.inl rfl
          · exact Or.inr ⟨n,hn,rfl,le_rfl⟩
      simp only [Nat.cast_succ]
      rw [h,max_eq_left (by simp)]

theorem result : type_of% @OMA.S_arxiv_2009_04606.main := by
  intro F
  let q := sInf ((fun G : FiniteGraph => G.2.chromaticNumber) '' F)
  have hset : {r : ℕ∞ | r=0 ∨ ∃ k : ℕ, 0<k ∧ r=k ∧ admissible F k} = levels q := by
    ext r
    constructor <;> rintro (h | ⟨k,hk,rfl,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,rfl,(criterion F k hk).mp h⟩
    · exact Or.inl h
    · exact Or.inr ⟨k,hk,rfl,(criterion F k hk).mpr h⟩
  unfold abstractChromatic
  rw [hset]
  exact levelSup q

end ForbiddenGraphs

theorem OMA.solution : type_of% @OMA.S_arxiv_2009_04606.main := ForbiddenGraphs.result
