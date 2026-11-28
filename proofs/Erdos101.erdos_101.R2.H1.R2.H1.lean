import OMAReductions.R_Erdos101_erdos_101_R2_H1_R2
import Mathlib

namespace OMA.Helpers

theorem e101rb_fin4 :
    (Finset.univ.filter (fun g : Fin 4 → Fin 4 =>
      ∀ i, (Finset.univ.filter (fun q => g q = i)).card = 1)).card = 24 := by
  decide +kernel

theorem e101rb_count24 (Q : Type) [Fintype Q] [DecidableEq Q] (hQ : Fintype.card Q = 4) :
    (Finset.univ.filter (fun g : Q → Fin 4 =>
      ∀ i, (Finset.univ.filter (fun q => g q = i)).card = 1)).card = 24 := by
  obtain e := Fintype.equivFinOfCardEq hQ
  rw [← e101rb_fin4]
  refine Finset.card_equiv (Equiv.arrowCongr e (Equiv.refl _)) ?_
  intro g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine forall_congr' fun i => ?_
  have : (Finset.univ.filter (fun q => g q = i)).card =
      (Finset.univ.filter (fun j => (Equiv.arrowCongr e (Equiv.refl _) g) j = i)).card := by
    refine Finset.card_equiv e ?_
    intro q
    simp [Equiv.arrowCongr_apply]
  rw [this]

theorem e101rb_split {α : Type} [Fintype α] [DecidableEq α] (p : α → Prop) [DecidablePred p]
    (P : ({s // p s} → Fin 4) → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun f : α → Fin 4 => P (fun q => f q.1))).card =
      (Finset.univ.filter P).card * 4 ^ (Fintype.card {s // ¬ p s}) := by
  rw [← Fintype.card_subtype, ← Fintype.card_subtype]
  have e : {f : α → Fin 4 // P (fun q => f q.1)} ≃ {g // P g} × ({s // ¬ p s} → Fin 4) :=
    (Equiv.subtypeEquiv (Equiv.piEquivPiSubtypeProd p (fun _ => Fin 4))
      (fun f => Iff.rfl)).trans Equiv.prodSubtypeFstEquivSubtypeProd
  rw [Fintype.card_congr e, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin]


open EuclideanGeometry
open scoped Classical

theorem e101rb_cardQ (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h4 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4) :
    Fintype.card {s : S // (s : ℝ²) ∈ L} = 4 := by
  classical
  have e : {s : S // (s : ℝ²) ∈ L} ≃ {x // x ∈ S.filter (fun p => p ∈ L)} :=
    { toFun := fun s => ⟨s.1.1, Finset.mem_filter.2 ⟨s.1.2, s.2⟩⟩
      invFun := fun x => ⟨⟨x.1, (Finset.mem_filter.1 x.2).1⟩, (Finset.mem_filter.1 x.2).2⟩
      left_inv := fun s => rfl
      right_inv := fun x => rfl }
  rw [Fintype.card_congr e, Fintype.card_coe, ← h4, ← Set.ncard_coe_finset]
  congr 1
  ext x
  simp [and_comm]

theorem e101rb_fiber (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²) (f : S → Fin 4) (i : Fin 4) :
    (((Finset.univ.filter (fun s : S => f s = i)).map (Function.Embedding.subtype _)).filter
      (fun p => p ∈ L)).card =
    (Finset.univ.filter (fun q : {s : S // (s : ℝ²) ∈ L} => f q.1 = i)).card := by
  classical
  rw [Finset.filter_map, Finset.card_map]
  symm
  refine Finset.card_bij (fun q _ => q.1) ?_ ?_ ?_
  · intro q hq
    have hq' := (Finset.mem_filter.1 hq).2
    exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hq'⟩, q.2⟩
  · intro a _ b _ h
    exact Subtype.ext h
  · intro b hb
    have h1 := Finset.mem_filter.1 hb
    have h2 := (Finset.mem_filter.1 h1.1).2
    exact ⟨⟨b, h1.2⟩, Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩, rfl⟩

theorem e101rb_perline (S : Finset ℝ²) (L : AffineSubspace ℝ ℝ²)
    (h4 : ((L : Set ℝ²) ∩ (S : Set ℝ²)).ncard = 4) :
    256 * (Finset.univ.filter (fun f : S → Fin 4 => ∀ i : Fin 4,
      (((Finset.univ.filter (fun s : S => f s = i)).map (Function.Embedding.subtype _)).filter
        (fun p => p ∈ L)).card = 1)).card = 24 * 4 ^ S.card := by
  have hQ := e101rb_cardQ S L h4
  have hrb : ∀ f : S → Fin 4, (∀ i : Fin 4,
      (((Finset.univ.filter (fun s : S => f s = i)).map (Function.Embedding.subtype _)).filter
        (fun p => p ∈ L)).card = 1) ↔
      (fun g : {s : S // (s : ℝ²) ∈ L} → Fin 4 =>
        ∀ i, (Finset.univ.filter (fun q => g q = i)).card = 1) (fun q => f q.1) := by
    intro f
    refine forall_congr' fun i => ?_
    rw [e101rb_fiber]
  have hs := e101rb_split (α := S) (fun s => (s : ℝ²) ∈ L)
    (fun g => ∀ i, (Finset.univ.filter (fun q => g q = i)).card = 1)
  rw [e101rb_count24 _ hQ] at hs
  rw [Finset.filter_congr (fun f _ => hrb f)]
  rw [show (Finset.univ.filter (fun f : S → Fin 4 => (fun g : {s : S // (s : ℝ²) ∈ L} → Fin 4 =>
        ∀ i, (Finset.univ.filter (fun q => g q = i)).card = 1) (fun q => f q.1))).card =
      24 * 4 ^ Fintype.card {s : S // ¬ (s : ℝ²) ∈ L} by convert hs]
  have hc := Fintype.card_subtype_compl (fun s : S => (s : ℝ²) ∈ L)
  have hle := Fintype.card_subtype_le (fun s : S => (s : ℝ²) ∈ L)
  rw [hc, hQ, Fintype.card_coe]
  rw [Fintype.card_coe, hQ] at hle
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le hle
  rw [hm, Nat.add_sub_cancel_left, pow_add]
  ring

theorem e101rb_main (S : Finset ℝ²) (δ : ℝ)
    (hlines : δ * (S.card : ℝ) ^ 2 ≤ (linesWithPointsFor 4 (S : Set ℝ²)).ncard) :
    ∃ V0 V1 V2 V3 : Finset ℝ²,
      V0 ⊆ S ∧ V1 ⊆ S ∧ V2 ⊆ S ∧ V3 ⊆ S ∧
      Disjoint V0 V1 ∧ Disjoint V0 V2 ∧ Disjoint V0 V3 ∧
      Disjoint V1 V2 ∧ Disjoint V1 V3 ∧ Disjoint V2 V3 ∧
      ∃ A : Finset (AffineSubspace ℝ ℝ²), (3 * δ / 32) * (S.card : ℝ) ^ 2 ≤ A.card ∧
        ∀ L ∈ A, L ∈ linesWithPointsFor 4 (S : Set ℝ²) ∧
          (V0.filter (fun p => p ∈ L)).card = 1 ∧
          (V1.filter (fun p => p ∈ L)).card = 1 ∧
          (V2.filter (fun p => p ∈ L)).card = 1 ∧
          (V3.filter (fun p => p ∈ L)).card = 1 := by
  by_cases hfin : (linesWithPointsFor 4 (S : Set ℝ²)).Finite
  swap
  · rw [Set.Infinite.ncard hfin] at hlines
    refine ⟨∅, ∅, ∅, ∅, by simp, by simp, by simp, by simp, by simp, by simp, by simp,
      by simp, by simp, by simp, ∅, ?_, by simp⟩
    simp only [Finset.card_empty, Nat.cast_zero] at hlines ⊢
    linarith
  set T := hfin.toFinset with hT
  rw [Set.ncard_eq_toFinset_card _ hfin] at hlines
  let V : (S → Fin 4) → Fin 4 → Finset ℝ² := fun f i =>
    (Finset.univ.filter (fun s : S => f s = i)).map (Function.Embedding.subtype _)
  let rb : (S → Fin 4) → AffineSubspace ℝ ℝ² → Prop := fun f L =>
    ∀ i : Fin 4, ((V f i).filter (fun p => p ∈ L)).card = 1
  have hL : ∀ L ∈ T, 256 * (Finset.univ.filter (fun f => rb f L)).card = 24 * 4 ^ S.card := by
    intro L hL
    have hmem : L ∈ linesWithPointsFor 4 (S : Set ℝ²) := hfin.mem_toFinset.1 hL
    exact e101rb_perline S L hmem.2
  have hsum : ∑ f : S → Fin 4, 256 * (T.filter (rb f)).card =
      ∑ f : S → Fin 4, 24 * T.card := by
    have hcf : ∀ f : S → Fin 4, (T.filter (rb f)).card = ∑ L ∈ T, if rb f L then 1 else 0 :=
      fun f => Finset.card_filter _ _
    have hcf2 : ∀ L, (Finset.univ.filter (fun f => rb f L)).card =
        ∑ f : S → Fin 4, if rb f L then 1 else 0 := fun L => Finset.card_filter _ _
    rw [Finset.sum_congr rfl (fun f _ => by rw [hcf f]), ← Finset.mul_sum, Finset.sum_comm,
      Finset.sum_congr rfl (fun L _ => (hcf2 L).symm)]
    rw [Finset.mul_sum, Finset.sum_congr rfl hL, Finset.sum_const, Finset.sum_const,
      Finset.card_univ, Fintype.card_fun, Fintype.card_coe, Fintype.card_fin, smul_eq_mul,
      smul_eq_mul]
    ring
  obtain ⟨f, -, hf⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum.ge
  have hdisj : ∀ i j : Fin 4, i ≠ j → Disjoint (V f i) (V f j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [V, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, hab⟩ := hy
    have : b = a := Subtype.ext hab
    subst this
    exact hij (ha.symm.trans hb)
  have hsub : ∀ i : Fin 4, V f i ⊆ S := by
    intro i x hx
    simp only [V, Finset.mem_map, Function.Embedding.coe_subtype] at hx
    obtain ⟨a, -, rfl⟩ := hx
    exact a.2
  refine ⟨V f 0, V f 1, V f 2, V f 3, hsub 0, hsub 1, hsub 2, hsub 3,
    hdisj 0 1 (by decide), hdisj 0 2 (by decide), hdisj 0 3 (by decide),
    hdisj 1 2 (by decide), hdisj 1 3 (by decide), hdisj 2 3 (by decide),
    T.filter (rb f), ?_, ?_⟩
  · have hf' : (24 * T.card : ℝ) ≤ 256 * (T.filter (rb f)).card := by exact_mod_cast hf
    linarith
  · intro L hLA
    obtain ⟨hLT, hrbL⟩ := Finset.mem_filter.1 hLA
    exact ⟨hfin.mem_toFinset.1 hLT, hrbL 0, hrbL 1, hrbL 2, hrbL 3⟩

end OMA.Helpers

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R2_H1_R2.H1 := by
  intro δ hδ
  refine ⟨3 * δ / 32, by positivity, 0, ?_⟩
  intro S _ _ hlines
  exact OMA.Helpers.e101rb_main S δ hlines
-- Re-run after the statement or reduction merged upstream.
