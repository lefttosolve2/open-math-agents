import OMAReductions.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1

/-!
Reduction of `ReedOmegaDeltaChi.reed_conjecture_-_6_-_2.R1.H2`:
1. Unconditionally discharges graphs of order at most five (`|V| ≤ 5`) by giving every vertex
   its own color.
2. Transfers remaining finite graphs to canonical vertex sets `Fin n` (`6 ≤ n`), splitting
   `emaxDegree ≤ 5` (`H1`, Brooks' theorem range) from `emaxDegree = 6` (`H2`, open core).
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1_H2_R2

open SimpleGraph

/-- Canonical finite triangle-free graphs on `Fin n` (`6 ≤ n`) with `emaxDegree ≤ 5`. -/
def H1 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.emaxDegree ≤ 5 → G.CliqueFree 3 → G.Colorable 5

/-- Canonical finite triangle-free graphs on `Fin n` (`6 ≤ n`) with `emaxDegree = 6`. -/
def H2 : Prop :=
  ∀ (n : ℕ), 6 ≤ n → ∀ (G : SimpleGraph (Fin n)),
    G.emaxDegree = 6 → G.CliqueFree 3 → G.Colorable 5

lemma emaxDegree_comap_equiv {V W : Type} (G : SimpleGraph V) (e : W ≃ V) :
    (G.comap e).emaxDegree = G.emaxDegree := by
  unfold SimpleGraph.emaxDegree
  refine le_antisymm ?_ ?_
  · refine iSup_le fun w => ?_
    refine le_trans ?_ (le_iSup (fun v => G.edegree v) (e w))
    unfold SimpleGraph.edegree
    exact ENat.card_le_card_of_injective (f := fun u => ⟨e u.1, u.2⟩)
      (fun a b h => Subtype.ext (e.injective (congrArg Subtype.val h)))
  · refine iSup_le fun v => ?_
    refine le_trans ?_ (le_iSup (fun w => (G.comap e).edegree w) (e.symm v))
    unfold SimpleGraph.edegree
    exact ENat.card_le_card_of_injective
      (f := fun u : G.neighborSet v =>
        (⟨e.symm u.1, by
          show G.Adj (e (e.symm v)) (e (e.symm u.1))
          rw [e.apply_symm_apply, e.apply_symm_apply]
          exact u.2⟩ : (G.comap e).neighborSet (e.symm v)))
      (fun a b h => Subtype.ext (e.symm.injective (congrArg (fun z : (G.comap e).neighborSet (e.symm v) => z.1) h)))

theorem main : H1 → H2 → OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1.H2 := by
  intro h1 h2 V hfin G hΔ htf
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let n := Fintype.card V
  let e : V ≃ Fin n := Fintype.equivFin V
  by_cases hn5 : n ≤ 5
  · refine ⟨SimpleGraph.Coloring.mk (fun v => Fin.castLE hn5 (e v)) ?_⟩
    intro u v huv heq
    have hev : e u = e v := Fin.ext (by simpa using congrArg Fin.val heq)
    exact G.ne_of_adj huv (e.injective hev)
  · let G' : SimpleGraph (Fin n) := G.comap e.symm
    have hΔ' : G'.emaxDegree ≤ 6 := by
      rw [emaxDegree_comap_equiv G e.symm]
      exact hΔ
    have htf' : G'.CliqueFree 3 := by
      intro s hs
      have hsV : G.IsNClique 3 (s.map e.symm.toEmbedding) := by
        refine ⟨?_, by simp [hs.card_eq]⟩
        intro x hx y hy hxy
        rw [Finset.mem_coe, Finset.mem_map] at hx hy
        rcases hx with ⟨a, ha, rfl⟩
        rcases hy with ⟨b, hb, rfl⟩
        exact hs.1 ha hb (fun h => hxy (congrArg e.symm h))
      exact htf (s.map e.symm.toEmbedding) hsV
    have hcol' : G'.Colorable 5 := by
      by_cases hle5 : G'.emaxDegree ≤ 5
      · exact h1 n (by omega) G' hle5 htf'
      · have heq6 : G'.emaxDegree = 6 := by
          cases hval : G'.emaxDegree with
          | top =>
            rw [hval] at hΔ'
            exact absurd hΔ' (by decide)
          | coe d =>
            rw [hval] at hΔ' hle5
            have hd6 : d ≤ 6 := by exact_mod_cast hΔ'
            have hd5 : ¬ (d ≤ 5) := fun h => hle5 (by exact_mod_cast h)
            have hd_eq : d = 6 := by omega
            subst hd_eq
            rfl
        exact h2 n (by omega) G' heq6 htf'
    obtain ⟨c'⟩ := hcol'
    refine ⟨SimpleGraph.Coloring.mk (fun v => c' (e v)) ?_⟩
    intro u v huv
    exact c'.valid (by simpa [G', SimpleGraph.comap_adj] using huv)

end OMA.R_ReedOmegaDeltaChi_reed_conjecture___6___2_R1_H2_R2
