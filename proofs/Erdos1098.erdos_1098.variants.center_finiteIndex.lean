import FormalConjectures.ErdosProblems.«1098»
import Mathlib.GroupTheory.CosetCover

open scoped Pointwise
open Subgroup

namespace OMA

private abbrev C {G : Type*} [Group G] (x : G) := centralizer ({x} : Set G)

private def finCent (G : Type*) [Group G] : Subgroup G where
  carrier := {x | (C x).FiniteIndex}
  one_mem' := by
    have : C (1 : G) = ⊤ := by ext z; simp [C, mem_centralizer_singleton_iff]
    show (C (1 : G)).FiniteIndex; rw [this]; infer_instance
  mul_mem' {x y} hx hy := by
    haveI : (C x).FiniteIndex := hx; haveI : (C y).FiniteIndex := hy
    exact finiteIndex_of_le (H := C x ⊓ C y) fun z hz => mem_centralizer_singleton_iff.2
      (Commute.mul_right (mem_centralizer_singleton_iff.1 hz.1) (mem_centralizer_singleton_iff.1 hz.2)).eq
  inv_mem' {x} hx := by
    have : C x⁻¹ = C x := by
      ext z; simp only [C, mem_centralizer_singleton_iff]
      exact ⟨fun h => (Commute.inv_right_iff.1 h).eq, fun h => (Commute.inv_right_iff.2 h).eq⟩
    show (C x⁻¹).FiniteIndex; rwa [this]

private structure State (G : Type*) [Group G] where
  D : Subgroup G
  p : G
  seen : Set G
  fi : D.FiniteIndex
  leF : D ≤ finCent G
  cp : ∀ d ∈ D, Commute d p
  cs : ∀ d ∈ D, ∀ z ∈ seen, Commute d z
  sep : ∀ z ∈ seen, ¬ Commute z p

private lemma extend {G : Type*} [Group G]
    (hnc : ∀ D : Subgroup G, D.FiniteIndex → ∃ x ∈ D, ∃ y ∈ D, ¬ Commute x y)
    (S : State G) : ∃ (z : G) (T : State G), T.seen = insert z S.seen ∧ ∀ w ∈ S.seen, ¬ Commute w z := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hnc S.D S.fi
  have hcan {a b c : G} (ha : Commute a c) (h : Commute a (b * c)) : Commute a b := by
    simpa [mul_assoc] using h.mul_right ha.inv_right
  letI := S.fi; letI : (C x).FiniteIndex := S.leF hx; letI : (C y).FiniteIndex := S.leF hy
  refine ⟨S.p * y, ⟨S.D ⊓ C x ⊓ C y, S.p * x, insert (S.p * y) S.seen, inferInstance,
    inf_le_left.trans (inf_le_left.trans S.leF),
    fun d hd => (S.cp d hd.1.1).mul_right (mem_centralizer_singleton_iff.1 hd.1.2),
    by rintro d hd w (rfl | hw)
       · exact (S.cp d hd.1.1).mul_right (mem_centralizer_singleton_iff.1 hd.2)
       · exact S.cs d hd.1.1 w hw,
    by rintro w (rfl | hw) hc
       · have hzx : Commute (S.p * y) x := by
           simpa [mul_assoc] using ((Commute.refl S.p).mul_left (S.cp y hy)).inv_right.mul_right hc
         exact hxy (by simpa [mul_assoc] using (S.cp x hx).inv_right.mul_right hzx.symm)
       · exact S.sep w hw (hcan (S.cs x hx w hw).symm hc)⟩,
    rfl, fun w hw hc => S.sep w hw (hcan (S.cs y hy w hw).symm hc)⟩

end OMA

open Subgroup OMA in
theorem OMA.solution : type_of% @Erdos1098.erdos_1098.variants.center_finiteIndex := fun G _ =>
  ⟨fun h => by
    classical
    let F := finCent G
    haveI : F.FiniteIndex := by
      obtain ⟨s, hs⟩ := zorn_subset {s : Set G | s ⊆ (F : Set G)ᶜ ∧ (Erdos1098.nonCommutingGraph G).IsClique s} fun c hc hch =>
        ⟨⋃₀ c, ⟨fun _ ⟨_, ht, hx⟩ => (hc ht).1 hx, fun _ ⟨u, hu, hx⟩ _ ⟨v, hv, hy⟩ hne =>
          (hch.total hu hv).elim (fun huv => (hc hv).2 (huv hx) hy hne) fun hvu => (hc hu).2 hx (hvu hy) hne⟩,
          fun _ => Set.subset_sUnion_of_mem⟩
      have hcov (x : G) : x ∈ F ∨ ∃ y ∈ s, x ∈ C y := by
        by_contra! hn
        have hcl := hs.1.2.insert fun y hy _ =>
          (Erdos1098.nonCommutingGraph_adj x y).2 fun heq => hn.2 y hy (mem_centralizer_singleton_iff.2 heq)
        exact hn.2 x (hs.2 ⟨Set.insert_subset_iff.2 ⟨hn.1, hs.1.1⟩, hcl⟩ (Set.subset_insert x s) (Set.mem_insert x s))
          (mem_centralizer_singleton_iff.2 rfl)
      let I := insert none ((h s hs.1.2).toFinset.image some)
      obtain ⟨i, hi, hfi⟩ := exists_finiteIndex_of_leftCoset_cover (H := Option.elim' F C) (s := I) (g := fun _ => (1 : G)) <|
        Set.eq_univ_of_forall fun x => (hcov x).elim
          (fun hx => Set.mem_iUnion₂.2 ⟨none, by simp [I], by simpa using hx⟩)
          fun ⟨y, hy, hxy⟩ => Set.mem_iUnion₂.2 ⟨some y, by simp [I, hy], by simpa using hxy⟩
      cases i with | none => exact hfi | some y => exact (hs.1.1 (by simpa [I] using hi) hfi).elim
    obtain ⟨D, hDfi, hD⟩ : ∃ D : Subgroup G, D.FiniteIndex ∧ ∀ a b : D, Commute (a : G) b := by
      by_contra! hn
      have hnc D (hD : D.FiniteIndex) : ∃ x ∈ D, ∃ y ∈ D, ¬ Commute x y := let ⟨a, b, hab⟩ := hn D hD; ⟨a.1, a.2, b.1, b.2, hab⟩
      let st : ℕ → State G := Nat.rec ⟨F, 1, ∅, inferInstance, le_rfl, fun d _ => .one_right d, by simp, by simp⟩
        fun _ S => (extend hnc S).choose_spec.choose
      let z n := (extend hnc (st n)).choose
      have hs n := (extend hnc (st n)).choose_spec.choose_spec
      have hmono : Monotone fun n => (st n).seen := monotone_nat_of_le_succ fun n => (hs n).1.symm ▸ Set.subset_insert _ _
      have hlt {i j} (hij : i < j) : ¬ Commute (z i) (z j) :=
        (hs j).2 _ (hmono hij (by change z i ∈ (st (i + 1)).seen; rw [(hs i).1]; exact Set.mem_insert _ _))
      have hinj : Function.Injective z := fun i j heq => by_contra fun hne =>
        (lt_or_gt_of_ne hne).elim (fun h => hlt h (heq ▸ .refl _)) fun h => hlt h (heq ▸ .refl _)
      exact (Set.infinite_range_of_injective hinj) (h _ <| by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
        exact (lt_or_gt_of_ne fun heq => hne (congrArg z heq)).elim hlt fun hji hc => hlt hji hc.symm)
    letI := hDfi
    have hcent (g : G) : (C g).FiniteIndex := by
      let K := (C g).subgroupOf D
      by_contra hn
      have hnot : ¬ K.FiniteIndex := fun hK => hn <|
        haveI : (K.map D.subtype).FiniteIndex :=
          ⟨by rw [index_map_subtype]; exact mul_ne_zero hK.index_ne_zero hDfi.index_ne_zero⟩
        finiteIndex_of_le (H := K.map D.subtype) fun _ ⟨_, hx, hx'⟩ => hx' ▸ hx
      haveI : Infinite (D ⧸ K) := not_finite_iff_infinite.1 fun _ => hnot K.finiteIndex_of_finite_quotient
      let f (q : D ⧸ K) := g * (q.out : G)
      have hsep (i j : D ⧸ K) (hc : Commute (f i) (f j)) : i = j := by
        let a := i.out; let b := j.out
        have hab : (a : G) * g * b = b * g * a := mul_left_cancel (a := g) (by simpa [f, a, b, mul_assoc] using hc.eq)
        have hcomm : g * ((a : G)⁻¹ * b) = (a : G)⁻¹ * b * g := by
          calc g * ((a : G)⁻¹ * b) = g * (b * (a : G)⁻¹) := congrArg (g * ·) (hD a b).symm.inv_right.eq.symm
            _ = (a : G)⁻¹ * (a * g * b) * (a : G)⁻¹ := by group
            _ = (a : G)⁻¹ * (b * g * a) * (a : G)⁻¹ := congrArg (fun w : G => (a : G)⁻¹ * w * (a : G)⁻¹) hab
            _ = (a : G)⁻¹ * b * g := by group
        simpa [a, b] using QuotientGroup.eq (s := K).2 (mem_centralizer_singleton_iff.2 hcomm.symm)
      exact (Set.infinite_range_of_injective (f := f) fun i j hij => hsep i j (by rw [hij])) (h _ <| by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hc; exact hne (congrArg f (hsep i j hc)))
    obtain ⟨t, _, ht⟩ := exists_leftTransversal_of_FiniteIndex (D := D) (H := ⊤) le_top
    letI : (⨅ i ∈ t, C (i : G)).FiniteIndex := finiteIndex_iInf' _ fun i _ => hcent i
    refine finiteIndex_of_le (H := D ⊓ ⨅ i ∈ t, C (i : G)) fun x hx => mem_center_iff.2 fun g => ?_
    obtain ⟨i, hi, d, hd, rfl⟩ : ∃ i ∈ t, ∃ d ∈ D, (i : G) * d = g := by
      obtain ⟨i, hi, hgi⟩ := Set.mem_iUnion₂.1 (show g ∈ ⋃ i ∈ t, (i : G) • (D : Set G) from ht.symm ▸ mem_top g)
      obtain ⟨d, hd, rfl⟩ := Set.mem_smul_set.1 hgi; exact ⟨i, hi, d, hd, rfl⟩
    exact (Commute.mul_right (mem_centralizer_singleton_iff.1 ((mem_iInf.1 ((mem_iInf.1 hx.2) i)) hi)) (hD ⟨x, hx.1⟩ ⟨d, hd⟩)).eq.symm,
  fun h s hs => by
    haveI := h
    refine Set.Finite.of_finite_image (f := QuotientGroup.mk (s := center G)) (Set.toFinite _) fun x hx y hy hxy => by_contra fun hne => ?_
    exact (Erdos1098.nonCommutingGraph_adj x y).1 (hs hx hy hne)
      (by simpa using ((Commute.refl x).mul_right (mem_center_iff.1 (QuotientGroup.eq.1 hxy) x)).eq)⟩
