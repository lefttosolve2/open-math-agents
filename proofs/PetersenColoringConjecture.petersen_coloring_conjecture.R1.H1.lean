import OMAReductions.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1
import Mathlib

-- Proof of PetersenColoringConjecture.petersen_coloring_conjecture.R1.H1
-- Credit: @DiscoCharlie

/-!
# Proof of `PetersenColoringConjecture.petersen_coloring_conjecture.R1.H1`

1. Applies `SimpleGraph.sum_degrees_eq_twice_card_edges` to show `3 * Fintype.card V = 2 * G.edgeFinset.card`,
   forcing `Fintype.card V = 2 * k`.
2. Discharges `k = 0` (`IsEmpty V`) and rules out `k = 1` (since `G.degree v < Fintype.card V` in
   a simple graph, contradicting `degree v = 3`).
3. Transports `degree`, `IsBridgeless`, and `IsPetersenColoring` across `e : V ≃ Fin (2 * k)`.
-/

namespace OMA.P_PetersenColoringConjecture_petersen_coloring_conjecture_R1_H1

open SimpleGraph Finset PetersenColoringConjecture

private lemma iso_preserves_isBridgeless {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (f : G ≃g H) (hbr : G.IsBridgeless) : H.IsBridgeless := by
  intro e he hbridge
  induction e using Sym2.ind with
  | _ u v =>
    have he' : s(f.symm u, f.symm v) ∈ G.edgeSet := by
      simp only [SimpleGraph.mem_edgeSet] at he ⊢
      exact (f.symm.map_rel_iff).mpr he
    have hbr' : G.IsBridge s(f.symm u, f.symm v) := by
      rw [SimpleGraph.isBridge_iff]
      intro hreach
      obtain ⟨p⟩ := hreach
      let ghom : (G.deleteEdges {s(f.symm u, f.symm v)}) →g (H.deleteEdges {s(u, v)}) :=
        { toFun := f
          map_rel' := by
            intro a b hab
            rw [SimpleGraph.deleteEdges_adj] at hab ⊢
            refine ⟨(f.map_rel_iff).mpr hab.1, ?_⟩
            intro heq
            rw [Set.mem_singleton_iff] at heq
            apply hab.2
            rw [Set.mem_singleton_iff]
            have := congrArg (Sym2.map f.symm) heq
            simpa [Sym2.map_mk] using this }
      have hp : (H.deleteEdges {s(u, v)}).Reachable u v := by
        have h1 := (p.map ghom).reachable
        simpa [ghom] using h1
      exact (SimpleGraph.isBridge_iff.mp hbridge) hp
    exact hbr _ he' hbr'

private lemma transport_petersen {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (hk : 2 ≤ k) (e : V ≃ Fin (2 * k))
    (G' : SimpleGraph (Fin (2 * k))) [DecidableRel G'.Adj]
    (hG' : ∀ u v, G'.Adj u v ↔ G.Adj (e.symm u) (e.symm v))
    (hdeg : ∀ v, G.degree v = 3) (hbr : G.IsBridgeless)
    (h : ∀ (k : ℕ), 2 ≤ k → ∀ (G : SimpleGraph (Fin (2 * k))) [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) → G.IsBridgeless → 2 * G.edgeFinset.card = 6 * k →
      ∃ φ : Sym2 (Fin (2 * k)) → Sym2 PetersenVertex, IsPetersenColoring G φ) :
    ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ := by
  let iso : G ≃g G' :=
    { toEquiv := e
      map_rel_iff' := by
        intro a b
        rw [hG', e.symm_apply_apply, e.symm_apply_apply] }
  have hdeg' : ∀ w : Fin (2 * k), G'.degree w = 3 := by
    intro w
    have h1 := iso.degree_eq (e.symm w)
    have h2 : iso (e.symm w) = w := e.apply_symm_apply w
    rw [h2] at h1
    exact h1.trans (hdeg (e.symm w))
  have hbr' : G'.IsBridgeless := iso_preserves_isBridgeless iso hbr
  have hedge' : 2 * G'.edgeFinset.card = 6 * k := by
    have hsh := G'.sum_degrees_eq_twice_card_edges
    have hsum : ∑ w : Fin (2 * k), G'.degree w = 6 * k := by
      simp [hdeg']; omega
    omega
  obtain ⟨φ', hφ'⟩ := h k hk G' hdeg' hbr' hedge'
  refine ⟨fun x => φ' (Sym2.map e x), fun v => ?_⟩
  obtain ⟨w, himg, hinj⟩ := hφ' (e v)
  have hinc : (G.incidenceFinset v).image (Sym2.map e) = G'.incidenceFinset (e v) := by
    ext x
    simp only [Finset.mem_image, SimpleGraph.mem_incidenceFinset, SimpleGraph.mem_incidenceSet]
    constructor
    · rintro ⟨y, ⟨hyE, hyv⟩, rfl⟩
      refine ⟨?_, Sym2.mem_map.mpr ⟨v, hyv, rfl⟩⟩
      induction y using Sym2.ind with
      | _ a b =>
        simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at hyE ⊢
        rw [hG', e.symm_apply_apply, e.symm_apply_apply]
        exact hyE
    · rintro ⟨hxE, hxv⟩
      refine ⟨Sym2.map e.symm x, ⟨?_, ?_⟩, ?_⟩
      · induction x using Sym2.ind with
        | _ a b =>
          simp only [Sym2.map_mk, SimpleGraph.mem_edgeSet] at hxE ⊢
          exact (hG' a b).mp hxE
      · exact Sym2.mem_map.mpr ⟨e v, hxv, e.symm_apply_apply v⟩
      · rw [Sym2.map_map]
        have : (⇑e ∘ ⇑e.symm) = id := funext e.apply_symm_apply
        simp [this]
  refine ⟨w, ?_, ?_⟩
  · change (G.incidenceFinset v).image (φ' ∘ Sym2.map e) = petersenGraph.incidenceFinset w
    rw [← Finset.image_image, hinc, himg]
  · intro x hx y hy hxy
    have hx' : Sym2.map e x ∈ (G'.incidenceFinset (e v) : Set (Sym2 (Fin (2 * k)))) := by
      rw [Finset.mem_coe, ← hinc]
      exact Finset.mem_image_of_mem _ (Finset.mem_coe.mp hx)
    have hy' : Sym2.map e y ∈ (G'.incidenceFinset (e v) : Set (Sym2 (Fin (2 * k)))) := by
      rw [Finset.mem_coe, ← hinc]
      exact Finset.mem_image_of_mem _ (Finset.mem_coe.mp hy)
    have hmap_eq : Sym2.map e x = Sym2.map e y := hinj hx' hy' hxy
    have hsym := congrArg (Sym2.map e.symm) hmap_eq
    simpa [Sym2.map_map, Function.comp_def] using hsym

theorem proof : OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1.H1 := by
  constructor
  · intro h k _ G _ hdeg hbr _
    exact h G hdeg hbr
  · intro h V _ _ G _ hdeg hbr
    have hshake : ∑ v : V, G.degree v = 2 * G.edgeFinset.card :=
      G.sum_degrees_eq_twice_card_edges
    have h3 : 3 * Fintype.card V = 2 * G.edgeFinset.card := by
      have : ∑ v : V, G.degree v = 3 * Fintype.card V := by
        simp [hdeg, mul_comm]
      omega
    have heven : Even (Fintype.card V) := by
      rw [Nat.even_iff]
      omega
    obtain ⟨k, hk⟩ := heven
    have hcardV : Fintype.card V = 2 * k := by omega
    rcases Nat.lt_or_ge k 2 with hklt | hkge
    · interval_cases k
      · have hemp : IsEmpty V := Fintype.card_eq_zero_iff.mp (by omega)
        refine ⟨fun x => Sym2.lift ⟨fun a _ => hemp.elim a, fun a _ => hemp.elim a⟩ x,
          fun v => hemp.elim v⟩
      · have hne : Nonempty V := Fintype.card_pos_iff.mp (by omega)
        obtain ⟨v⟩ := hne
        have hlt : G.degree v < Fintype.card V := G.degree_lt_card_verts v
        have hv3 := hdeg v
        omega
    · let e : V ≃ Fin (2 * k) := Fintype.equivFinOfCardEq hcardV
      exact @transport_petersen V _ _ G _ k hkge e (G.comap e.symm)
        (fun u v => inferInstanceAs (Decidable (G.Adj (e.symm u) (e.symm v))))
        (fun _ _ => Iff.rfl) hdeg hbr h

end OMA.P_PetersenColoringConjecture_petersen_coloring_conjecture_R1_H1

theorem OMA.solution : OMA.R_PetersenColoringConjecture_petersen_coloring_conjecture_R1.H1 :=
  OMA.P_PetersenColoringConjecture_petersen_coloring_conjecture_R1_H1.proof
