import OMAStatements.S_mo_187146
import Mathlib.LinearAlgebra.Dimension.DivisionRing
import Mathlib.LinearAlgebra.Dual.Basis
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Data.Finset.Max
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset

open scoped BigOperators

namespace OMA.S_mo_187146

private theorem mem_positiveSupport {n : ℕ} {x : Fin n → ℝ} {i : Fin n} :
    i ∈ positiveSupport x ↔ 0 < x i := by
  classical
  simp [positiveSupport]

private theorem zero_of_not_mem {n : ℕ} {x : Fin n → ℝ} (hx : ∀ i, 0 ≤ x i)
    {i : Fin n} (hi : i ∉ positiveSupport x) : x i = 0 :=
  le_antisymm (le_of_not_gt (fun h => hi (mem_positiveSupport.mpr h))) (hx i)

private noncomputable def coordinate {n : ℕ} (i : Fin n) : Fin n → ℝ := Pi.single i 1

private theorem coordinate_apply {n : ℕ} (i j : Fin n) :
    coordinate i j = if i = j then 1 else 0 := by
  by_cases h : i = j
  · subst j
    simp [coordinate]
  · rw [if_neg h]
    exact Pi.single_eq_of_ne (fun hji => h hji.symm) _

private theorem coordinate_nonneg {n : ℕ} (i j : Fin n) : 0 ≤ coordinate i j := by
  rw [coordinate_apply]
  split <;> simp

/-- Subtract the largest permissible positive multiple in the given direction. -/
private theorem reduce_support {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)}
    {x y : Fin n → ℝ} (hx : x ∈ U) (hy : y ∈ U) (hpos : ∀ i, 0 ≤ x i)
    (hout : ∀ i, i ∉ positiveSupport x → y i = 0) (hypos : ∃ i, 0 < y i) :
    ∃ z ∈ U, (∀ i, 0 ≤ z i) ∧ positiveSupport z ⊂ positiveSupport x ∧
      ∀ i, y i = 0 → z i = x i := by
  classical
  let t := Finset.univ.filter fun i => 0 < y i
  have ht : t.Nonempty := by
    obtain ⟨i, hi⟩ := hypos
    exact ⟨i, by simp [t, hi]⟩
  obtain ⟨k, hk, hmin⟩ := Finset.exists_min_image t (fun i => x i / y i) ht
  have hyk : 0 < y k := (Finset.mem_filter.mp hk).2
  have hkx : k ∈ positiveSupport x := by
    by_contra h
    exact hyk.ne' (hout k h)
  have hratio : 0 ≤ x k / y k := div_nonneg (hpos k) hyk.le
  let z := x - (x k / y k) • y
  have hzmem : z ∈ U := U.sub_mem hx (U.smul_mem _ hy)
  have hzeq (i : Fin n) : z i = x i - (x k / y k) * y i := rfl
  have hzero (i : Fin n) (hi : y i = 0) : z i = x i := by simp [hzeq, hi]
  have hzpos (i : Fin n) : 0 ≤ z i := by
    rw [hzeq, sub_nonneg]
    by_cases hi : 0 < y i
    · exact (le_div_iff₀ hi).mp (hmin i (by simp [t, hi]))
    · exact (mul_nonpos_of_nonneg_of_nonpos hratio (le_of_not_gt hi)).trans (hpos i)
  have hsub : positiveSupport z ⊆ positiveSupport x := by
    intro i hi
    by_contra h
    have hz := mem_positiveSupport.mp hi
    rw [hzero i (hout i h), zero_of_not_mem hpos h] at hz
    exact (lt_irrefl _) hz
  refine ⟨z, hzmem, hzpos, Finset.ssubset_iff_subset_ne.mpr ⟨hsub, ?_⟩, hzero⟩
  intro heq
  have hzk : z k = 0 := by rw [hzeq, div_mul_cancel₀ _ hyk.ne', sub_self]
  have hk' : 0 < z k := mem_positiveSupport.mp (heq ▸ hkx)
  exact hk'.ne' hzk

/-- Every positive coordinate of a nonnegative vector occurs in a minimal support inside it. -/
private theorem exists_facet_inside {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)} {i : Fin n}
    {s : Finset (Fin n)} (hs : IsSupport U s) (hi : i ∈ s) :
    ∃ t ∈ FacetSupports U, i ∈ t ∧ t ⊆ s := by
  classical
  induction s using Finset.strongInduction with
  | H s ih =>
    let candidates := s.powerset.filter fun t => t.Nonempty ∧ IsSupport U t
    have hsne : s.Nonempty := ⟨i, hi⟩
    have hc : candidates.Nonempty :=
      ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (fun _ hi => hi), hsne, hs⟩⟩
    obtain ⟨t, ht, hmin⟩ := Finset.exists_min_image candidates Finset.card hc
    have hsub : t ⊆ s := Finset.mem_powerset.mp (Finset.mem_filter.mp ht).1
    obtain ⟨htne, hts⟩ := (Finset.mem_filter.mp ht).2
    have hfacet : t ∈ FacetSupports U := by
      refine ⟨htne, hts, fun u hu hus hut => ?_⟩
      have hu' : u ∈ candidates := by simp [candidates, hut.trans hsub, hu, hus]
      exact (Finset.eq_of_subset_of_card_le hut (hmin u hu')).ge
    by_cases hit : i ∈ t
    · exact ⟨t, hfacet, hit, hsub⟩
    obtain ⟨x, hx, hxp, rfl⟩ := hs
    obtain ⟨y, hy, hyp, rfl⟩ := hts
    have hout (j : Fin n) (hj : j ∉ positiveSupport x) : y j = 0 :=
      zero_of_not_mem hyp (fun hj' => hj (hsub hj'))
    have hypos : ∃ j, 0 < y j := by
      obtain ⟨j, hj⟩ := htne
      exact ⟨j, mem_positiveSupport.mp hj⟩
    obtain ⟨z, hz, hzp, hzsub, hzeq⟩ := reduce_support hx hy hxp hout hypos
    have hiz : i ∈ positiveSupport z := by
      rw [mem_positiveSupport, hzeq i (zero_of_not_mem hyp hit)]
      exact mem_positiveSupport.mp hi
    obtain ⟨u, hu, hiu, hus⟩ := ih _ hzsub ⟨z, hz, hzp, rfl⟩ hiz
    exact ⟨u, hu, hiu, hus.trans hzsub.le⟩

private theorem facet_card_le {n : ℕ} (U : Submodule ℝ (Fin n → ℝ))
    {s : Finset (Fin n)} (hs : s ∈ FacetSupports U) :
    s.card ≤ Module.finrank ℝ ((Fin n → ℝ) ⧸ U) + 1 := by
  classical
  obtain ⟨⟨k, hk⟩, ⟨x, hx, hxp, rfl⟩, hminimal⟩ := hs
  let T := (positiveSupport x).erase k
  have hli : LinearIndependent ℝ (fun j : T => U.mkQ (coordinate j.val)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    by_contra hj
    let w : Fin n → ℝ := ∑ l : T, c l • coordinate l.val
    have hw : w ∈ U := by
      have hq : U.mkQ w = 0 := by simpa [w, map_sum, map_smul] using hc
      exact (Submodule.Quotient.mk_eq_zero U).mp hq
    have hterm (l : T) : w l.val = c l := by
      classical
      dsimp [w]
      rw [Finset.sum_apply, Finset.sum_eq_single l]
      · simp [coordinate]
      · intro b _ hb
        have hne : b.val ≠ l.val := fun h => hb (Subtype.ext h)
        simp [coordinate_apply, hne, Pi.smul_apply]
      · simp
    have hzero (a : Fin n) (ha : a ∉ T) : w a = 0 := by
      dsimp [w]
      rw [Finset.sum_apply]
      apply Finset.sum_eq_zero
      intro l _
      have hne : l.val ≠ a := fun h => ha (h ▸ l.property)
      simp [coordinate_apply, hne, Pi.smul_apply]
    have hck : k ∉ T := by simp [T]
    let y := if 0 < c j then w else -w
    have hy : y ∈ U := by
      dsimp [y]
      split <;> first | exact hw | exact U.neg_mem hw
    have hyzero (a : Fin n) (ha : a ∉ T) : y a = 0 := by
      dsimp [y]
      split <;> simp [hzero a ha]
    have hynz : 0 < y j.val := by
      dsimp [y]
      split
      · simpa [hterm] using ‹0 < c j›
      · simp only [Pi.neg_apply, hterm, neg_pos]
        exact lt_of_le_of_ne (le_of_not_gt ‹¬ 0 < c j›) hj
    have hyout (a : Fin n) (ha : a ∉ positiveSupport x) : y a = 0 :=
      hyzero a (fun h => ha (Finset.mem_of_mem_erase h))
    obtain ⟨z, hz, hzp, hzsub, hzeq⟩ := reduce_support hx hy hxp hyout ⟨j.val, hynz⟩
    have hks : k ∈ positiveSupport z := by
      rw [mem_positiveSupport, hzeq k (hyzero k hck)]
      exact mem_positiveSupport.mp hk
    exact hzsub.not_ge (hminimal _ ⟨k, hks⟩ ⟨z, hz, hzp, rfl⟩ hzsub.le)
  have hc := hli.fintype_card_le_finrank
  simp only [Fintype.card_coe, T, Finset.card_erase_of_mem hk] at hc
  have := Finset.card_pos.mpr ⟨k, hk⟩
  omega

private theorem support_coordinate {n : ℕ} (i : Fin n) :
    positiveSupport (coordinate i) = {i} := by
  ext j
  by_cases h : i = j <;> simp [mem_positiveSupport, coordinate_apply, h, eq_comm]

private theorem singleton_facet {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)} {i : Fin n}
    (hi : coordinate i ∈ U) : {i} ∈ FacetSupports U := by
  refine ⟨Finset.singleton_nonempty _, ⟨coordinate i, hi, fun j => ?_, support_coordinate i⟩,
    fun t ht _ hts => ?_⟩
  · exact coordinate_nonneg i j
  · obtain ⟨j, hj⟩ := ht
    have hji := Finset.mem_singleton.mp (hts hj)
    simpa [hji] using hj

private theorem coordinate_mem_of_singleton_facet {n : ℕ}
    {U : Submodule ℝ (Fin n → ℝ)} {i : Fin n} (hi : {i} ∈ FacetSupports U) :
    coordinate i ∈ U := by
  obtain ⟨_, ⟨x, hx, hxp, hs⟩, _⟩ := hi
  have hxi : 0 < x i := mem_positiveSupport.mp (hs ▸ Finset.mem_singleton_self i)
  have heq : (x i)⁻¹ • x = coordinate i := by
    ext j
    by_cases h : i = j
    · subst j
      simp [coordinate_apply, hxi.ne']
    · have hzero := zero_of_not_mem hxp (i := j) (by simp [hs, Ne.symm h])
      simp [coordinate_apply, h, hzero]
  rw [← heq]
  exact U.smul_mem _ hx

private def quotientSpan {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) (A : Finset (Fin n)) :
    Submodule ℝ ((Fin n → ℝ) ⧸ U) :=
  Submodule.span ℝ ((U.mkQ ∘ coordinate) '' (A : Set (Fin n)))

/-- Keep enough minimal supports to span every quotient direction generated on the original support. -/
private theorem small_carrier {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) (A : Finset (Fin n))
    (hA : IsSupport U A) :
    ∃ C : Finset (Fin n), C ⊆ A ∧ IsSupport U C ∧
      quotientSpan U A ≤ quotientSpan U C ∧
      C.card ≤ Module.finrank ℝ ((Fin n → ℝ) ⧸ U) *
        (Module.finrank ℝ ((Fin n → ℝ) ⧸ U) + 1) := by
  classical
  let g : Fin n → ((Fin n → ℝ) ⧸ U) := U.mkQ ∘ coordinate
  let r := Module.finrank ℝ (quotientSpan U A)
  obtain ⟨f, hf, hfspan, _⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ
    (g '' (A : Set (Fin n)))
  change Fin r → _ at f
  have hbasis (j : Fin r) : ∃ i : Fin n, i ∈ A ∧ g i = f j := hf j
  choose b hb hbf using hbasis
  have hex (j : Fin r) : ∃ t ∈ FacetSupports U, b j ∈ t ∧ t ⊆ A :=
    exists_facet_inside hA (hb j)
  choose t ht hbt htA using hex
  let C := Finset.univ.biUnion t
  have htC (j : Fin r) : t j ⊆ C := by
    intro i hi
    exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩
  have hexVec (j : Fin r) : ∃ x ∈ U, (∀ i, 0 ≤ x i) ∧ positiveSupport x = t j :=
    (ht j).2.1
  choose x hx hxp hxt using hexVec
  let w : Fin n → ℝ := ∑ j, x j
  have hwnonneg (i : Fin n) : 0 ≤ w i := by
    dsimp [w]
    rw [Finset.sum_apply]
    exact Finset.sum_nonneg fun j _ => hxp j i
  have hwC : positiveSupport w = C := by
    ext i
    rw [mem_positiveSupport]
    constructor
    · intro hp
      by_contra hi
      have hz (j : Fin r) : x j i = 0 :=
        zero_of_not_mem (hxp j) (fun hj => hi (htC j (hxt j ▸ hj)))
      have hw : w i = 0 := by simp [w, Finset.sum_apply, hz]
      exact hp.ne' hw
    · intro hi
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
      have hp : 0 < x j i := mem_positiveSupport.mp (hxt j ▸ hj)
      exact hp.trans_le (by
        dsimp [w]
        rw [Finset.sum_apply]
        exact Finset.single_le_sum (fun l _ => hxp l i) (Finset.mem_univ j))
  refine ⟨C, ?_, ⟨w, U.sum_mem (fun j _ => hx j), hwnonneg, hwC⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hi
    exact htA j hj
  · change Submodule.span ℝ (g '' (A : Set (Fin n))) ≤ quotientSpan U C
    rw [← hfspan]
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    rw [← hbf j]
    exact Submodule.subset_span ⟨b j, htC j (hbt j), rfl⟩
  · have hcard := Finset.card_biUnion_le_card_mul Finset.univ t
        (Module.finrank ℝ ((Fin n → ℝ) ⧸ U) + 1) (fun j _ => facet_card_le U (ht j))
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    exact hcard.trans (Nat.mul_le_mul_right _ (Submodule.finrank_le _))

/-- A supported carrier that spans the direction of an outside vertex supplies a facet for it. -/
private theorem facet_from_carrier {n : ℕ} {U : Submodule ℝ (Fin n → ℝ)}
    {C : Finset (Fin n)} {i : Fin n} (hC : IsSupport U C) (hi : i ∉ C)
    (hspan : U.mkQ (coordinate i) ∈ quotientSpan U C) :
    ∃ s ∈ FacetSupports U, i ∈ s ∧ s ⊆ insert i C := by
  classical
  obtain ⟨w, hw, hwp, hwC⟩ := hC
  unfold quotientSpan at hspan
  rw [Submodule.mem_span_image_finset_iff_exists_fun'] at hspan
  obtain ⟨c, hc⟩ := hspan
  let y : Fin n → ℝ := ∑ j ∈ C, c j • coordinate j
  have hqy : U.mkQ y = U.mkQ (coordinate i) := by
    simpa [y, map_sum, map_smul, Function.comp_def] using hc
  have hy0 (j : Fin n) (hj : j ∉ C) : y j = 0 := by
    simp only [y, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro k hk
    have hkj : k ≠ j := fun h => hj (h ▸ hk)
    simp [coordinate_apply, hkj, Pi.smul_apply]
  have hwpC (j : Fin n) (hj : j ∈ C) : 0 < w j :=
    mem_positiveSupport.mp (hwC ▸ hj)
  let a := ∑ j ∈ C, |y j| / w j
  let z := coordinate i - y + a • w
  have hzu : z ∈ U := by
    apply U.add_mem _ (U.smul_mem a hw)
    apply (Submodule.Quotient.mk_eq_zero U).mp
    change U.mkQ (coordinate i - y) = 0
    rw [map_sub, hqy, sub_self]
  have hz (j : Fin n) : z j = coordinate i j - y j + a * w j := rfl
  have hout (j : Fin n) (hj : j ∉ C) : z j = coordinate i j := by
    simp [hz, hy0 j hj, zero_of_not_mem hwp (hwC ▸ hj)]
  have hzpos (j : Fin n) : 0 ≤ z j := by
    by_cases hj : j ∈ C
    · have hle : |y j| / w j ≤ a :=
        Finset.single_le_sum (fun k _ => div_nonneg (abs_nonneg _) (hwp k)) hj
      have hjle : y j ≤ a * w j :=
        (le_abs_self _).trans ((div_le_iff₀ (hwpC j hj)).mp hle)
      rw [hz, sub_add_eq_add_sub, add_sub_assoc]
      exact add_nonneg (coordinate_nonneg i j) (sub_nonneg.mpr hjle)
    · rw [hout j hj]
      exact coordinate_nonneg i j
  have hzi : i ∈ positiveSupport z := by
    simp [mem_positiveSupport, hout i hi, coordinate_apply]
  obtain ⟨s, hs, his, hsub⟩ := exists_facet_inside ⟨z, hzu, hzpos, rfl⟩ hzi
  refine ⟨s, hs, his, hsub.trans ?_⟩
  intro j hj
  by_contra hj'
  simp only [Finset.mem_insert, not_or] at hj'
  have hp := mem_positiveSupport.mp hj
  rw [hout j hj'.2, coordinate_apply, if_neg (fun hij => hj'.1 hij.symm)] at hp
  exact lt_irrefl _ hp

private theorem evaluation_dimension {d n : ℕ} (P : Realization d n) :
    Module.finrank ℝ ((Fin n → ℝ) ⧸ P.evaluation.range) + (d + 1) = n := by
  have hinj : Function.Injective P.evaluation := by
    apply (LinearMap.ker_eq_bot).mp
    apply le_antisymm _ bot_le
    intro f hf
    have hzero (i : Fin n) : f (P.point i) = 0 := congrFun (LinearMap.mem_ker.mp hf) i
    have htop : (⊤ : Submodule ℝ (Fin (d + 1) → ℝ)) ≤ f.ker := by
      rw [← P.spanning]
      exact Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact LinearMap.mem_ker.mpr (hzero i))
    rw [Submodule.mem_bot]
    apply LinearMap.ext
    intro x
    exact LinearMap.mem_ker.mp (htop (Submodule.mem_top : x ∈ (⊤ : Submodule ℝ _)))
  have hd : Module.finrank ℝ P.evaluation.range = d + 1 := by
    rw [LinearMap.finrank_range_of_inj hinj]
    simpa using (Module.finrank_eq_card_basis (Pi.basisFun ℝ (Fin (d + 1))).dualBasis)
  simpa [hd, Module.finrank_fintype_fun_eq_card] using P.evaluation.range.finrank_quotient_add_finrank

private theorem support_univ {d n : ℕ} (P : Realization d n) :
    IsSupport P.evaluation.range Finset.univ := by
  let f : (Fin (d + 1) → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj (0 : Fin (d + 1))
  have h (j : Fin n) : P.evaluation f j = 1 := P.normalized j
  refine ⟨P.evaluation f, LinearMap.mem_range_self _ _, ?_, ?_⟩
  · intro j
    simp [h]
  · ext j
    simp [mem_positiveSupport, h]

private theorem support_erase {d n : ℕ} (P : Realization d n) (i : Fin n) :
    IsSupport P.evaluation.range (Finset.univ.erase i) := by
  obtain ⟨f, hfi, hf⟩ := P.exposed i
  refine ⟨P.evaluation f, LinearMap.mem_range_self _ _, ?_, ?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      exact hfi.ge
    · exact (hf j h).le
  · ext j
    rw [mem_positiveSupport]
    change (0 < f (P.point j)) ↔ j ∈ Finset.univ.erase i
    by_cases h : j = i
    · subst j
      simp [hfi]
    · simp [h, hf j h]

private noncomputable def nonsingletonVertices {n : ℕ} (U : Submodule ℝ (Fin n → ℝ)) :
    Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => coordinate i ∉ U

/-- An outside vertex can be recovered from any selected facet using the carrier. -/
private theorem outside_eq {n : ℕ} {C s : Finset (Fin n)} {i j : Fin n}
    (hi : i ∈ s) (hiC : i ∉ C) (hs : s ⊆ insert j C) : i = j :=
  (Finset.mem_insert.mp (hs hi)).resolve_right hiC

private theorem bad_vertices_bound {d n α β : ℕ} (P : Realization d n)
    (hn : n ≤ d + 1 + α) (hf : (FacetSupports P.evaluation.range).ncard ≤ d + 1 + β) :
    let U := P.evaluation.range
    let L := α * (α + 1)
    (nonsingletonVertices U).card ≤ β + 2 * (L + L * L) := by
  classical
  dsimp only
  let U := P.evaluation.range
  let L := α * (α + 1)
  have hdim := evaluation_dimension P
  change Module.finrank ℝ ((Fin n → ℝ) ⧸ U) + (d + 1) = n at hdim
  have hα : Module.finrank ℝ ((Fin n → ℝ) ⧸ U) ≤ α := by omega
  have hL : Module.finrank ℝ ((Fin n → ℝ) ⧸ U) *
      (Module.finrank ℝ ((Fin n → ℝ) ⧸ U) + 1) ≤ L :=
    Nat.mul_le_mul hα (Nat.add_le_add_right hα 1)
  obtain ⟨C₀, _, hC₀, hspan₀, hcard₀⟩ := small_carrier U Finset.univ (support_univ P)
  have hlocal (j : C₀) := small_carrier U (Finset.univ.erase j.val) (support_erase P j.val)
  choose D hDsub hD hDspan hDcard using hlocal
  let C := C₀ ∪ Finset.univ.biUnion D
  have hCC (j : C₀) : D j ⊆ C := by
    intro i hi
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hi⟩)
  have hC₀C : C₀ ⊆ C := Finset.subset_union_left
  have hcardC : C.card ≤ L + L * L := by
    have hDbound := Finset.card_biUnion_le_card_mul Finset.univ D L
      (fun j _ => (hDcard j).trans hL)
    simp only [Finset.card_univ, Fintype.card_coe] at hDbound
    exact (Finset.card_union_le C₀ _).trans (Nat.add_le_add (hcard₀.trans hL)
      (hDbound.trans (Nat.mul_le_mul_right L (hcard₀.trans hL))))
  let A := Cᶜ
  let B := A.filter fun i => coordinate i ∉ U
  have hBC : B ⊆ A := Finset.filter_subset _ _
  have hAout (i : A) : i.val ∉ C := Finset.mem_compl.mp i.property
  have hBbad (i : B) : coordinate i.val ∉ U := (Finset.mem_filter.mp i.property).2
  let toA (i : B) : A := ⟨i.val, hBC i.property⟩
  have hex₁ (i : A) : ∃ s ∈ FacetSupports U, i.val ∈ s ∧ s ⊆ insert i.val C₀ :=
    facet_from_carrier hC₀ (fun hi => hAout i (hC₀C hi))
      (hspan₀ (Submodule.subset_span ⟨i.val, Finset.mem_univ _, rfl⟩))
  choose f hfmem hfi hfsub using hex₁
  have hex₂ (i : B) : ∃ s ∈ FacetSupports U,
      i.val ∈ s ∧ s ⊆ insert i.val C ∧ f (toA i) ≠ s := by
    have hfirst : f (toA i) ≠ {i.val} := by
      intro he
      apply hBbad i
      exact coordinate_mem_of_singleton_facet (he ▸ hfmem (toA i))
    have hnot : ¬ f (toA i) ⊆ {i.val} := by
      intro hh
      exact hfirst (Finset.Subset.antisymm hh (Finset.singleton_subset_iff.mpr (hfi (toA i))))
    obtain ⟨j, hj, hji⟩ := Finset.not_subset.mp hnot
    have hjne : j ≠ i.val := by simpa using hji
    have hj₀ : j ∈ C₀ := (Finset.mem_insert.mp (hfsub (toA i) hj)).resolve_left hjne
    let j₀ : C₀ := ⟨j, hj₀⟩
    have hspan : U.mkQ (coordinate i.val) ∈ quotientSpan U (D j₀) :=
      hDspan j₀ (Submodule.subset_span ⟨i.val, by simp [j₀, hjne.symm], rfl⟩)
    obtain ⟨s, hs, his, hss⟩ :=
      facet_from_carrier (hD j₀) (fun hi => hAout (toA i) (hCC j₀ hi)) hspan
    refine ⟨s, hs, his, hss.trans (Finset.insert_subset_insert i.val (hCC j₀)), ?_⟩
    intro he
    have hjD : j ∈ D j₀ := (Finset.mem_insert.mp (hss (he ▸ hj))).resolve_left hjne
    exact (Finset.notMem_erase j Finset.univ) (hDsub j₀ hjD)
  choose g hgmem hgi hgsub hgf using hex₂
  have hfsub' (i : A) : f i ⊆ insert i.val C :=
    (hfsub i).trans (Finset.insert_subset_insert i.val hC₀C)
  let F : A ⊕ B → FacetSupports U :=
    Sum.elim (fun i => ⟨f i, hfmem i⟩) (fun i => ⟨g i, hgmem i⟩)
  have hF : Function.Injective F := by
    intro a b he
    have hvals := congrArg Subtype.val he
    cases a with
    | inl i =>
      cases b with
      | inl j =>
        change f i = f j at hvals
        have hm : i.val ∈ f j := by rw [← hvals]; exact hfi i
        have hij := outside_eq hm (hAout i) (hfsub' j)
        exact congrArg Sum.inl (Subtype.ext hij)
      | inr j =>
        change f i = g j at hvals
        have hm : i.val ∈ g j := by rw [← hvals]; exact hfi i
        have hij := outside_eq hm (hAout i) (hgsub j)
        have hij' : i = toA j := Subtype.ext hij
        rw [hij'] at hvals
        exact (hgf j hvals).elim
    | inr i =>
      cases b with
      | inl j =>
        change g i = f j at hvals
        have hm : j.val ∈ g i := by rw [hvals]; exact hfi j
        have hji := outside_eq hm (hAout j) (hgsub i)
        have hji' : j = toA i := Subtype.ext hji
        rw [hji'] at hvals
        exact (hgf i hvals.symm).elim
      | inr j =>
        change g i = g j at hvals
        have hm : i.val ∈ g j := by rw [← hvals]; exact hgi i
        have hij := outside_eq hm (hAout (toA i)) (hgsub j)
        exact congrArg Sum.inr (Subtype.ext hij)
  have hncard : A.card + B.card ≤ (FacetSupports U).ncard := by
    have hh := Nat.card_le_card_of_injective F hF
    rw [Nat.card_sum] at hh
    rw [Nat.card_coe_set_eq] at hh
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using hh
  have ha : A.card + C.card = n := by
    simp [A, Finset.card_compl_add_card]
  have hb : B.card ≤ C.card + β := by
    change (FacetSupports U).ncard ≤ d + 1 + β at hf
    omega
  have badSubset : nonsingletonVertices U ⊆ C ∪ B := by
    intro i hi
    by_cases hc : i ∈ C
    · exact Finset.mem_union_left _ hc
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr
        ⟨Finset.mem_compl.mpr hc, (Finset.mem_filter.mp hi).2⟩)
  have badBound := (Finset.card_le_card badSubset).trans (Finset.card_union_le (s := C) (t := B))
  change (nonsingletonVertices U).card ≤ β + 2 * (L + L * L)
  omega

private theorem relabel_initial_segment {n m : ℕ} (E : Finset (Fin n)) (h : n = m) :
    ∃ e : Fin n ≃ Fin m, ∀ i, i ∈ E ↔ (e i).val < E.card := by
  classical
  let A := {i : Fin n // i ∈ E}
  let B := {i : Fin n // i ∉ E}
  let k := Fintype.card B
  let eA : A ≃ Fin E.card := Finset.equivFin E
  let eB : B ≃ Fin k := Fintype.equivFin B
  let eSum : A ⊕ B ≃ Fin n := Equiv.sumCompl fun i => i ∈ E
  have hsum : E.card + k = m := by
    simpa [A, B, k, Fintype.card_sum, Fintype.card_coe, h] using Fintype.card_congr eSum
  let e : Fin n ≃ Fin m :=
    eSum.symm.trans ((Equiv.sumCongr eA eB).trans (finSumFinEquiv.trans (finCongr hsum)))
  refine ⟨e, fun i => ?_⟩
  by_cases hi : i ∈ E
  · have h' : (e i).val = (eA ⟨i, hi⟩).val := by
      simp [e, eSum, Equiv.sumCompl_symm_apply_of_pos hi]
    simp [hi, h', (eA ⟨i, hi⟩).isLt]
  · have h' : (e i).val = E.card + (eB ⟨i, hi⟩).val := by
      simp [e, eSum, Equiv.sumCompl_symm_apply_of_neg hi]
    simp [hi, h']

private theorem lift_label_set {K : ℕ} (S : Finset ℕ) (h : ∀ x ∈ S, x < K) :
    ∃ V : Finset (Fin K), V.image Fin.val = S := by
  let V := Finset.univ.filter fun v : Fin K => v.val ∈ S
  refine ⟨V, Finset.Subset.antisymm ?_ ?_⟩
  · intro x hx
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hx
    exact (Finset.mem_filter.mp hv).2
  · intro x hx
    exact Finset.mem_image.mpr ⟨⟨x, h x hx⟩, by simp [V, hx], rfl⟩

private abbrev PatternCode (α K : ℕ) :=
  Fin (α + 1) × Fin (K + 1) × (Finset (Fin K) → Bool)

private def decodePattern {α K : ℕ} (d : ℕ) (code : PatternCode α K) :
    Σ n : ℕ, Set (Finset (Fin n)) :=
  ⟨d + 1 + code.1.val, {s |
    (∃ i, s = {i} ∧ code.2.1.val ≤ i.val) ∨
    ∃ t : Finset (Fin K), code.2.2 t = true ∧ t.image Fin.val = s.image Fin.val}⟩

private theorem encode_pattern {d n α K : ℕ} (U : Submodule ℝ (Fin n → ℝ))
    (hnlow : d + 1 ≤ n) (hnhigh : n ≤ d + 1 + α)
    (hk : (nonsingletonVertices U).card ≤ K) :
    ∃ (code : PatternCode α K) (e : Fin n ≃ Fin (decodePattern d code).1),
      ∀ s : Finset (Fin n),
        s ∈ FacetSupports U ↔ s.map e.toEmbedding ∈ (decodePattern d code).2 := by
  classical
  let E := nonsingletonVertices U
  let a : Fin (α + 1) := ⟨n - (d + 1), by omega⟩
  let k : Fin (K + 1) := ⟨E.card, Nat.lt_succ_of_le hk⟩
  have heq : n = d + 1 + a.val := by
    dsimp [a]
    omega
  obtain ⟨e, he⟩ := relabel_initial_segment E heq
  let bits (v : Finset (Fin K)) : Bool := decide
    (∃ t ∈ FacetSupports U, t ⊆ E ∧
      (t.map e.toEmbedding).image Fin.val = v.image Fin.val)
  let code : PatternCode α K := (a, k, bits)
  refine ⟨code, e, fun s => ?_⟩
  change s ∈ FacetSupports U ↔
    (∃ i, s.map e.toEmbedding = {i} ∧ k.val ≤ i.val) ∨
    ∃ t : Finset (Fin K), bits t = true ∧
      t.image Fin.val = (s.map e.toEmbedding).image Fin.val
  constructor
  · intro hs
    by_cases hsub : s ⊆ E
    · right
      have hsmall (j : ℕ) (hj : j ∈ (s.map e.toEmbedding).image Fin.val) : j < K := by
        obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hj
        obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp hv
        exact ((he i).mp (hsub hi)).trans_le hk
      obtain ⟨t, ht⟩ := lift_label_set _ hsmall
      exact ⟨t, decide_eq_true ⟨s, hs, hsub, ht.symm⟩, ht⟩
    · left
      obtain ⟨i, his, hi⟩ := Finset.not_subset.mp hsub
      have hui : coordinate i ∈ U := by simpa [E, nonsingletonVertices] using hi
      have hsingleton := singleton_facet hui
      have hmin := hs.2.2 {i} hsingleton.1 hsingleton.2.1
        (Finset.singleton_subset_iff.mpr his)
      have hseq : s = {i} := Finset.Subset.antisymm hmin (Finset.singleton_subset_iff.mpr his)
      exact ⟨e i, by simp [hseq], le_of_not_gt (fun hlt => hi ((he i).mpr hlt))⟩
  · rintro (⟨i, hi, hki⟩ | ⟨t, ht, ht'⟩)
    · obtain ⟨j, rfl⟩ := e.surjective i
      have hseq : s = {j} := Finset.map_injective e.toEmbedding (by simpa using hi)
      have hj : j ∉ E := fun h => (Nat.not_lt_of_ge hki) ((he j).mp h)
      have hU : coordinate j ∈ U := by simpa [E, nonsingletonVertices] using hj
      exact hseq ▸ singleton_facet hU
    · obtain ⟨u, hu, _, hue⟩ := of_decide_eq_true ht
      have he' : u.map e.toEmbedding = s.map e.toEmbedding :=
        Finset.image_injective Fin.val_injective (hue.trans ht')
      exact Finset.map_injective e.toEmbedding he' ▸ hu

end OMA.S_mo_187146

open OMA.S_mo_187146 in
theorem OMA.solution : type_of% @OMA.S_mo_187146.main := by
  classical
  intro α β
  let L := α * (α + 1)
  let K := β + 2 * (L + L * L)
  let e := Fintype.equivFin (PatternCode α K)
  refine ⟨Fintype.card (PatternCode α K), fun d => ⟨fun j => decodePattern d (e.symm j), ?_⟩⟩
  intro n P hn hf
  have hdim := evaluation_dimension P
  have hnlow : d + 1 ≤ n := by omega
  obtain ⟨code, f, hf'⟩ := encode_pattern P.evaluation.range hnlow hn (bad_vertices_bound P hn hf)
  have hj : ∃ j, e.symm j = code := e.symm.surjective code
  obtain ⟨j, hj⟩ := hj
  refine ⟨j, ?_⟩
  subst code
  exact ⟨f, hf'⟩
