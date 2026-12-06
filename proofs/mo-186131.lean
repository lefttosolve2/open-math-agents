import OMAStatements.S_mo_186131
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Card

/-!
# Proof of MathOverflow 186131 (Reduction of f-factor to perfect matching)

We prove `OMA.S_mo_186131.main`: for any simple graph `G` on `n` vertices and degree specification
`f : Fin n → Nat`, `G` has an `f`-factor if and only if `∀ u, f u ≤ n` and the incidence-and-slot
gadget graph `gadgetAdj n G f` admits a matching involution `mate` on active vertices (fixing
inactive vertices).

- `(→)`: Given an `f`-factor `H` of `G`, each neighbor set `S u = {v | H u v = true}` has
  cardinality `f u ≤ n`, and order isomorphism `(S u).orderIsoOfFin` identifies `S u` with
  the active slot indices `i < f u`. Unused active edges `(u, v, false)` with `G u v = true`
  and `H u v = false` pair with `(v, u, false)`; selected edges match `(u, v, false)` with the
  corresponding slot `(u, i, true)`; inactive vertices are fixed.
- `(←)`: Given `∀ u, f u ≤ n` and a valid matching involution `mate`, define
  `H u v := G u v && decide ((mate (u, v, false)).2.2 = true)`. Symmetry of `H` follows because
  any active edge mapped to `false` must map `(u, v, false)` to `(v, u, false)` and conversely;
  for each `u`, `mate` restricts to a bijection between `{v | H u v = true}` and `Fin (f u)`.
-/

namespace OMA.P_mo_186131

open OMA.S_mo_186131

private lemma hasFactor_imp {n : ℕ} {G : Graph n} {f : Fin n → ℕ} (hG : simple n G)
    (hF : hasFactor n G f) : (∀ u, f u ≤ n) ∧ gadgetHasMatching n G f := by
  classical
  rcases hF with ⟨H, hH, hHG, hdeg⟩
  let S : Fin n → Finset (Fin n) := fun u => Finset.univ.filter (fun v => H u v = true)
  have hf_le : ∀ u, f u ≤ n := fun u => by
    have hcard : (S u).card = f u := hdeg u
    have hsub : (S u).card ≤ (Finset.univ : Finset (Fin n)).card :=
      Finset.card_le_card (Finset.subset_univ _)
    rw [hcard, Finset.card_fin] at hsub
    exact hsub
  let e : ∀ u : Fin n, Fin (f u) ≃o S u := fun u => (S u).orderIsoOfFin (hdeg u)
  let mate : Vertex n → Vertex n := fun a =>
    match a with
    | (u, v, false) =>
        if hGuv : G u v = true then
          if hHuv : H u v = true then
            let idx : Fin (f u) := (e u).symm ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, hHuv⟩⟩
            (u, ⟨idx.val, Nat.lt_of_lt_of_le idx.isLt (hf_le u)⟩, true)
          else (v, u, false)
        else (u, v, false)
    | (u, i, true) =>
        if hi : i.val < f u then
          let v : Fin n := ((e u) ⟨i.val, hi⟩).1
          (u, v, false)
        else (u, i, true)
  refine ⟨hf_le, mate, ?_, ?_⟩
  · intro a
    rcases a with ⟨u, x, b⟩
    cases b
    · dsimp only [mate]
      by_cases hGuv : G u x = true
      · rw [dif_pos hGuv]
        by_cases hHux : H u x = true
        · rw [dif_pos hHux]
          dsimp only [mate]
          set idx : Fin (f u) :=
            (e u).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hHux⟩⟩
          have hlt : idx.val < f u := idx.isLt
          rw [dif_pos hlt]
          have hfx : (⟨idx.val, hlt⟩ : Fin (f u)) = idx := Fin.ext rfl
          rw [hfx]
          have heq : ((e u) idx).1 = x := by
            simp only [idx, OrderIso.apply_symm_apply]
          simp [heq]
        · rw [dif_neg hHux]
          dsimp only [mate]
          have hGxu : G x u = true := by rw [hG.1 x u]; exact hGuv
          have hHxu : ¬ H x u = true := by rw [hH.1 x u]; exact hHux
          rw [dif_pos hGxu, dif_neg hHxu]
      · rw [dif_neg hGuv]
        dsimp only [mate]
        rw [dif_neg hGuv]
    · dsimp only [mate]
      by_cases hi : x.val < f u
      · rw [dif_pos hi]
        dsimp only [mate]
        set memv := (e u) ⟨x.val, hi⟩
        have hvS : memv.1 ∈ S u := memv.2
        have hHuv : H u memv.1 = true := (Finset.mem_filter.mp hvS).2
        have hGuv : G u memv.1 = true := hHG u memv.1 hHuv
        rw [dif_pos hGuv, dif_pos hHuv]
        have hsymm : (e u).symm ⟨memv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHuv⟩⟩ =
            ⟨x.val, hi⟩ := by
          have hsub : (⟨memv.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hHuv⟩⟩ : S u) = memv :=
            Subtype.ext rfl
          rw [hsub]
          exact (e u).symm_apply_apply ⟨x.val, hi⟩
        simp only [hsymm]
      · rw [dif_neg hi]
        dsimp only [mate]
        rw [dif_neg hi]
  · intro a
    rcases a with ⟨u, x, b⟩
    cases b
    · by_cases hGuv : G u x = true
      · have hact : active n G f (u, x, false) = true := hGuv
        simp only [hact, ↓reduceIte]
        dsimp only [mate]
        rw [dif_pos hGuv]
        by_cases hHux : H u x = true
        · rw [dif_pos hHux]
          dsimp only [gadgetAdj, active]
          set idx : Fin (f u) :=
            (e u).symm ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, hHux⟩⟩
          simp [hGuv, idx.isLt]
        · rw [dif_neg hHux]
          dsimp only [gadgetAdj, active]
          have hGxu : G x u = true := by rw [hG.1 x u]; exact hGuv
          simp [hGuv, hGxu]
      · have hact : active n G f (u, x, false) = false := by
          dsimp only [active]
          cases h0 : G u x with
          | false => rfl
          | true => exact absurd h0 hGuv
        simp only [hact, Bool.false_eq_true, ↓reduceIte]
        dsimp only [mate]
        rw [dif_neg hGuv]
    · by_cases hix : x.val < f u
      · have hact : active n G f (u, x, true) = true := by
          dsimp only [active]; exact decide_eq_true hix
        simp only [hact, ↓reduceIte]
        dsimp only [mate]
        rw [dif_pos hix]
        dsimp only [gadgetAdj, active]
        set memv := (e u) ⟨x.val, hix⟩
        have hHuv : H u memv.1 = true := (Finset.mem_filter.mp memv.2).2
        have hGuv : G u memv.1 = true := hHG u memv.1 hHuv
        simp [hix, hGuv]
      · have hact : active n G f (u, x, true) = false := by
          dsimp only [active]; exact decide_eq_false hix
        simp only [hact, Bool.false_eq_true, ↓reduceIte]
        dsimp only [mate]
        rw [dif_neg hix]

private lemma imp_hasFactor {n : ℕ} {G : Graph n} {f : Fin n → ℕ} (hG : simple n G)
    (hf_le : ∀ u, f u ≤ n) (hM : gadgetHasMatching n G f) : hasFactor n G f := by
  rcases hM with ⟨mate, hmate_inv, hmate_adj⟩
  let H : Graph n := fun u v => G u v && decide ((mate (u, v, false)).2.2 = true)
  have hmate_false : ∀ u v, G u v = true → (mate (u, v, false)).2.2 = false →
      mate (u, v, false) = (v, u, false) := by
    intro u v hGuv hb
    have hadj := hmate_adj (u, v, false)
    have hact : active n G f (u, v, false) = true := hGuv
    simp only [hact, ↓reduceIte] at hadj
    rcases hm : mate (u, v, false) with ⟨w, z, b⟩
    rw [hm] at hadj hb
    dsimp only at hb
    subst hb
    dsimp only [gadgetAdj] at hadj
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
    rcases hadj with ⟨_, rfl, rfl⟩
    rfl
  refine ⟨H, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro u v
    dsimp only [H]
    by_cases hGuv : G u v = true
    · have hGvu : G v u = true := by rw [hG.1 v u]; exact hGuv
      rw [hGuv, hGvu]
      simp only [Bool.true_and]
      cases h1 : (mate (u, v, false)).2.2 <;> cases h2 : (mate (v, u, false)).2.2 <;> try rfl
      · exfalso
        have hm1 : mate (u, v, false) = (v, u, false) := hmate_false u v hGuv h1
        have hm2 : mate (v, u, false) = (u, v, false) := by
          rw [← hm1, hmate_inv (u, v, false)]
        rw [hm2] at h2
        simp at h2
      · exfalso
        have hm2 : mate (v, u, false) = (u, v, false) := hmate_false v u hGvu h2
        have hm1 : mate (u, v, false) = (v, u, false) := by
          rw [← hm2, hmate_inv (v, u, false)]
        rw [hm1] at h1
        simp at h1
    · have hGvu : G v u = false := by
        rw [hG.1 v u]
        cases h0 : G u v with
        | false => rfl
        | true => exact absurd h0 hGuv
      have hGuv' : G u v = false := by
        cases h0 : G u v with
        | false => rfl
        | true => exact absurd h0 hGuv
      rw [hGuv', hGvu]
      rfl
  · intro u
    dsimp only [H]
    rw [hG.2 u]
    rfl
  · intro u v hHuv
    dsimp only [H] at hHuv
    exact (Bool.and_eq_true _ _ |>.mp hHuv).1
  · intro u
    have hbij : (Finset.univ.filter (fun v => H u v = true)).card =
        (Finset.univ : Finset (Fin (f u))).card := by
      refine Finset.card_bij
        (fun v hv =>
          ⟨(mate (u, v, false)).2.1.val, by
            have hHuv : H u v = true := (Finset.mem_filter.mp hv).2
            dsimp only [H] at hHuv
            rw [Bool.and_eq_true, decide_eq_true_eq] at hHuv
            rcases hHuv with ⟨hGuv, htrue⟩
            have hadj := hmate_adj (u, v, false)
            have hact : active n G f (u, v, false) = true := hGuv
            simp only [hact, ↓reduceIte] at hadj
            rcases hm : mate (u, v, false) with ⟨w, z, b⟩
            rw [hm] at hadj htrue
            dsimp only at htrue
            subst htrue
            dsimp only [gadgetAdj, active] at hadj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            rcases hadj with ⟨⟨_, hzf⟩, huw⟩
            dsimp only
            rw [← huw] at hzf
            exact hzf⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun v₁ hv₁ v₂ hv₂ heq => by
          have h1 : H u v₁ = true := (Finset.mem_filter.mp hv₁).2
          have h2 : H u v₂ = true := (Finset.mem_filter.mp hv₂).2
          have extract : ∀ v, H u v = true →
              (mate (u, v, false)).1 = u ∧ (mate (u, v, false)).2.2 = true := by
            intro v hHv
            dsimp only [H] at hHv
            rw [Bool.and_eq_true, decide_eq_true_eq] at hHv
            rcases hHv with ⟨hGuv, htrue⟩
            have hadj := hmate_adj (u, v, false)
            have hact : active n G f (u, v, false) = true := hGuv
            simp only [hact, ↓reduceIte] at hadj
            rcases hm : mate (u, v, false) with ⟨w, z, b⟩
            rw [hm] at hadj htrue
            dsimp only at htrue
            subst htrue
            dsimp only [gadgetAdj, active] at hadj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            exact ⟨hadj.2.symm, rfl⟩
          obtain ⟨hw1, hb1⟩ := extract v₁ h1
          obtain ⟨hw2, hb2⟩ := extract v₂ h2
          have hval : (mate (u, v₁, false)).2.1.val = (mate (u, v₂, false)).2.1.val :=
            congrArg (fun z : Fin (f u) => z.val) heq
          have h21 : (mate (u, v₁, false)).2.1 = (mate (u, v₂, false)).2.1 :=
            Fin.ext hval
          have hmate_eq : mate (u, v₁, false) = mate (u, v₂, false) :=
            Prod.ext (hw1.trans hw2.symm) (Prod.ext h21 (hb1.trans hb2.symm))
          have hinv := congrArg mate hmate_eq
          rw [hmate_inv, hmate_inv] at hinv
          exact congrArg (fun p => p.2.1) hinv)
        (fun k _ => by
          let i : Fin n := ⟨k.val, Nat.lt_of_lt_of_le k.isLt (hf_le u)⟩
          have hact_i : active n G f (u, i, true) = true := by
            dsimp only [active, i]
            exact decide_eq_true k.isLt
          have hadj := hmate_adj (u, i, true)
          simp only [hact_i, ↓reduceIte] at hadj
          rcases hm : mate (u, i, true) with ⟨w, v, b⟩
          rw [hm] at hadj
          cases b
          · dsimp only [gadgetAdj, active] at hadj
            simp only [Bool.and_eq_true, decide_eq_true_eq] at hadj
            rcases hadj with ⟨⟨_, hGwu⟩, huw⟩
            subst huw
            have hmate_uv : mate (u, v, false) = (u, i, true) := by
              rw [← hm, hmate_inv (u, i, true)]
            refine ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, ?_⟩, ?_⟩
            · dsimp only [H]
              rw [Bool.and_eq_true, decide_eq_true_eq]
              refine ⟨hGwu, ?_⟩
              rw [hmate_uv]
            · ext
              simp [hmate_uv, i]
          · dsimp only [gadgetAdj] at hadj
            simp at hadj)
    rw [hbij, Finset.card_fin]

private theorem main_proof :
    ∀ (n : ℕ) (G : Graph n) (f : Fin n → ℕ),
      simple n G → (hasFactor n G f ↔ (∀ u, f u ≤ n) ∧ gadgetHasMatching n G f) := by
  intro n G f hG
  exact ⟨hasFactor_imp hG, fun ⟨hf_le, hM⟩ => imp_hasFactor hG hf_le hM⟩

end OMA.P_mo_186131

theorem OMA.solution : type_of% @OMA.S_mo_186131.main :=
  OMA.P_mo_186131.main_proof
