import OMAReductions.R_opg_negative_association_in_uniform_forests_R1

/-!
# Uniform forests: eliminate every bridge of the host

A bridge is a free binary choice in a forest: adding it cannot complete a
cycle. The two identities of H1 express this by deleting the bridge, for an
arbitrary set of marked edges. H2 is Pemantle's edge-correlation question
only on bridgeless hosts. If one of the measured edges is the bridge, H1
already gives exact independence; otherwise every count is multiplied by 2.
Induction deletes unmarked bridges as well as handling the measured ones.

Source: R. Pemantle, *Towards a theory of negative dependence*, J. Math.
Phys. 41 (2000), 1371–1390; problem as stated by the Open Problem Garden.
Edge-count induction follows the pattern in @julianibarz's Jones reduction.
Credit: AndrewG179 (AI-assisted).
-/

namespace OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1
open SimpleGraph OMA.S_opg_negative_association_in_uniform_forests

/-- Forest-count factorization for one bridge, marked or unmarked. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (b : Sym2 V),
  b ∈ G.edgeSet → G.IsBridge b → ∀ S : Set (Sym2 V), b ∉ S →
    numForests G S = 2 * numForests (G.deleteEdges {b}) S ∧
    numForests G (insert b S) = numForests (G.deleteEdges {b}) S

/-- Only the bridgeless case of the correlation inequality is needed. -/
def H2 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
  (∀ b ∈ G.edgeSet, ¬ G.IsBridge b) → ∀ e f : Sym2 V,
  e ∈ G.edgeSet → f ∈ G.edgeSet → e ≠ f →
  numForests G {e,f} * numForests G ∅ ≤ numForests G {e} * numForests G {f}

theorem main : H1 → H2 → OMA.R_opg_negative_association_in_uniform_forests_R1.H2 := by
  classical
  intro h1 h2 V _ G e f he hf hef _
  suffices solveAll : ∀ m (K : SimpleGraph V), K.edgeFinset.card = m →
      e ∈ K.edgeSet → f ∈ K.edgeSet →
      numForests K {e,f} * numForests K ∅ ≤ numForests K {e} * numForests K {f} by
    exact solveAll _ G rfl he hf
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro K hm heK hfK
    by_cases hfree : ∀ b ∈ K.edgeSet, ¬ K.IsBridge b
    · exact h2 V K hfree e f heK hfK hef
    push Not at hfree
    obtain ⟨b,hbK,hb⟩ := hfree
    let D := K.deleteEdges {b}
    have factor := h1 V K b hbK hb
    obtain ⟨h0, hb0'⟩ := factor ∅ (by simp)
    have hb0 : numForests K {b} = numForests D ∅ := by simpa [D] using hb0'
    by_cases heb : e = b
    · subst b
      obtain ⟨hf', hef'⟩ := factor {f} (by simpa using hef)
      rw [hef', h0, hb0, hf']
      exact le_of_eq (by ring)
    by_cases hfb : f = b
    · subst b
      obtain ⟨he', hfe'⟩ := factor {e} (by simpa using hef.symm)
      rw [Set.pair_comm e f, hfe', h0, he', hb0]
      exact le_of_eq (by ring)
    have heD : e ∈ D.edgeSet := by simpa [D,edgeSet_deleteEdges,heb] using heK
    have hfD : f ∈ D.edgeSet := by simpa [D,edgeSet_deleteEdges,hfb] using hfK
    have hlt : D.edgeFinset.card < m := by
      rw [← hm]
      apply Finset.card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      refine ⟨edgeFinset_mono (K.deleteEdges_le _), ?_⟩
      intro heq
      have hd : b ∈ D.edgeFinset := heq.symm ▸ (show b ∈ K.edgeFinset by simpa using hbK)
      simpa [D,edgeSet_deleteEdges] using hd
    have hsmall := ih D.edgeFinset.card hlt D (by congr 1; ext z; simp) heD hfD
    have he' := (factor {e} (by simpa using (Ne.symm heb))).1
    have hf' := (factor {f} (by simpa using (Ne.symm hfb))).1
    have hef' := (factor {e,f} (by simp [Ne.symm heb,Ne.symm hfb])).1
    rw [he',hf',hef',h0]
    dsimp only [D] at hsmall
    nlinarith only [hsmall]

end OMA.R_opg_negative_association_in_uniform_forests_R1_H2_R1
