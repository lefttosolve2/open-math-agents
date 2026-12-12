import FormalConjectures.Paper.ReedOmegaDeltaChi

/-!
Reduction of `ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture`:
1. Unconditionally discharges infinite maximum degree (`G.emaxDegree = ⊤`), infinite clique
   number (`G.ecliqueNum = ⊤`), and edgeless graphs (`G.emaxDegree = 0`).
2. Separates de Bruijn–Erdős compactness (`H1`) from the finite-graph Reed bound for graphs
   with finite positive maximum degree (`H2`).
-/

namespace OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R4

open SimpleGraph

/-- Classical de Bruijn–Erdős compactness for finite colorability. -/
def H1 : Prop :=
  ∀ {V : Type} (G : SimpleGraph V) (c : ℕ),
    (∀ s : Finset V, (G.induce (s : Set V)).Colorable c) → G.Colorable c

/-- Finite-graph Reed conjecture for graphs with `1 ≤ d`, `emaxDegree ≤ d`, and `ecliqueNum ≤ k`. -/
def H2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (d k : ℕ),
    1 ≤ d → G.emaxDegree ≤ (d : ℕ∞) → G.ecliqueNum ≤ (k : ℕ∞) →
    G.Colorable ((k + d + 2) / 2)

lemma emaxDegree_induce_le {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s).emaxDegree ≤ G.emaxDegree := by
  unfold SimpleGraph.emaxDegree
  refine iSup_le fun v => ?_
  refine le_trans ?_ (le_iSup (fun u => G.edegree u) v.1)
  unfold SimpleGraph.edegree
  exact ENat.card_le_card_of_injective
    (f := fun w : (G.induce s).neighborSet v => (⟨w.1.1, w.2⟩ : G.neighborSet v.1))
    (fun a b h => Subtype.ext (Subtype.ext (congrArg (fun z : G.neighborSet v.1 => z.1) h)))

lemma ecliqueNum_induce_le {V : Type} (G : SimpleGraph V) (s : Set V) :
    (G.induce s).ecliqueNum ≤ G.ecliqueNum := by
  classical
  unfold SimpleGraph.ecliqueNum
  refine iSup_le fun t => iSup_le fun ht => ?_
  let t' : Finset V := t.map ⟨Subtype.val, Subtype.val_injective⟩
  have ht' : G.IsClique (t' : Set V) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_map] at hx hy
    rcases hx with ⟨a, ha, rfl⟩
    rcases hy with ⟨b, hb, rfl⟩
    exact ht ha hb (fun h => hxy (congrArg Subtype.val h))
  have hcard : (t.card : ℕ∞) = (t'.card : ℕ∞) := by simp [t']
  rw [hcard]
  exact le_trans (le_iSup (fun _ : G.IsClique (t' : Set V) => (t'.card : ℕ∞)) ht')
    (le_iSup (fun u : Finset V => ⨆ (_ : G.IsClique (u : Set V)), (u.card : ℕ∞)) t')

theorem main : H1 → H2 → type_of% @ReedOmegaDeltaChi.reed_omega_delta_chi_conjecture := by
  intro h1 h2 V G
  dsimp only
  cases hΔ : G.emaxDegree with
  | top => simp
  | coe d =>
    cases hω : G.ecliqueNum with
    | top => simp
    | coe k =>
      by_cases hd0 : d = 0
      · subst hd0
        have hcol1 : G.Colorable 1 := by
          refine ⟨SimpleGraph.Coloring.mk (fun _ => (0 : Fin 1)) ?_⟩
          intro u v huv
          have hpos : (1 : ℕ∞) ≤ G.edegree u := by
            have hne : Nonempty (G.neighborSet u) := ⟨⟨v, huv⟩⟩
            have hcard : 0 < ENat.card (G.neighborSet u) := ENat.card_pos
            exact Order.one_le_iff_pos.mpr hcard
          have hle0 : G.edegree u ≤ 0 := by
            have := le_iSup (fun x => G.edegree x) u
            change G.edegree u ≤ G.emaxDegree at this
            rw [hΔ] at this
            exact this
          exact absurd (hpos.trans hle0) (by decide)
        have hchi : G.chromaticNumber ≤ 1 := hcol1.chromaticNumber_le
        have h2chi : 2 * G.chromaticNumber ≤ 2 := by
          calc
            2 * G.chromaticNumber ≤ 2 * 1 := by gcongr
            _ = 2 := by norm_num
        have h2le : (2 : ℕ∞) ≤ (k : ℕ∞) + (0 : ℕ∞) + 2 := by
          norm_cast
          omega
        exact h2chi.trans h2le
      · have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.mpr hd0
        have hcol : G.Colorable ((k + d + 2) / 2) := by
          refine h1 G ((k + d + 2) / 2) fun s => ?_
          refine h2 (G.induce (s : Set V)) d k hd1 ?_ ?_
          · exact (emaxDegree_induce_le G (s : Set V)).trans (le_of_eq hΔ)
          · exact (ecliqueNum_induce_le G (s : Set V)).trans (le_of_eq hω)
        have hchi : G.chromaticNumber ≤ (((k + d + 2) / 2 : ℕ) : ℕ∞) := hcol.chromaticNumber_le
        calc
          2 * G.chromaticNumber ≤ 2 * (((k + d + 2) / 2 : ℕ) : ℕ∞) := by gcongr
          _ ≤ (k : ℕ∞) + (d : ℕ∞) + 2 := by
              norm_cast
              omega

end OMA.R_ReedOmegaDeltaChi_reed_omega_delta_chi_conjecture_R4
