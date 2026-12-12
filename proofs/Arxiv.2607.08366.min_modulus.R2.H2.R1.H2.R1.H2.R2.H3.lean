import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib
-- Credit: @vincentkoc

/-!
The centered subset-sum overflow at modulus 420 for the nine-point reduction of
Fonollosa's minimum-modulus problem. The host reduction and the earlier numerical
investigation are due to @holoiii (Open Math Agents PR 141109). The signed-difference
masks and affine normalization adapt @jacklarmer's modulus-330 proof (OMA PR 245925,
Apache-2.0). Sitjar's separate computations for the original unique-multiset
condition at sizes eight and nine are archived under doi:10.5281/zenodo.24228247.

A board with no collision first loses six cross-parity gcd classes by projecting
to 70 and 140. For gcd three, choose the least affine triangle and the least remaining
odd residue. The final search tracks signed sums at four fixed centers. Each possible
three-mark completion induces a triangle in a graph restricted by both pair differences
and sums. We add the fifth centre’s signed sums, then find every possible least
remaining odd mark from ordered rows. Its three neighbours each need two more
neighbours. Packed shifts reuse the same sum and difference rows for each choice.
-/

-- Fonollosa420Anchor

open Finset
namespace Fonollosa420

def centered (a : ZMod 420) (S : Finset (ZMod 420)) : ZMod 420 :=
  ∑ x ∈ S, (x - a)

def Collision (A : Finset (ZMod 420)) : Prop :=
  ∃ a ∈ A, ∃ S ⊆ A.erase a, ∃ T ⊆ A.erase a, S ≠ T ∧ centered a S = centered a T

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem full_fibre {A : Finset (ZMod 420)} (h : Collision A) :
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 420 ∧ ∃ r < d,
      420 / d < ((A.erase a).powerset.filter
        (fun S => (∑ x ∈ S, (x-a)).val % d = r)).card := by
  obtain ⟨a, ha, S, hS, T, hT, hne, heq⟩ := h
  refine ⟨a, ha, 420, by decide, dvd_refl _, (centered a S).val,
    (centered a S).val_lt, ?_⟩
  change 1 < _
  apply Finset.one_lt_card.mpr
  refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS, ?_⟩,
    T, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT, ?_⟩, hne⟩
  · exact Nat.mod_eq_of_lt (centered a S).val_lt
  · change (centered a T).val % 420 = _
    rw [← heq, Nat.mod_eq_of_lt (centered a S).val_lt]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem collision_mono {A B : Finset (ZMod 420)} (hAB : A ⊆ B) (h : Collision A) : Collision B := by
  obtain ⟨a,ha,S,hS,T,hT,hn,he⟩ := h
  exact ⟨a,hAB ha,S,hS.trans (Finset.erase_subset_erase _ hAB),
    T,hT.trans (Finset.erase_subset_erase _ hAB),hn,he⟩

end Fonollosa420

-- Fonollosa420Layers

open Finset
namespace Fonollosa420

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- For odd cardinality every pair of distinct equal-size subsets has a spare center
after canceling its intersection. Thus a centered-collision-free set is injective
on each whole layer of the Boolean lattice. -/
theorem layer_injective {A S T : Finset (ZMod 420)} (hA : A.card = 9)
    (hs : S ⊆ A) (ht : T ⊆ A) (hc : S.card = T.card)
    (he : (∑ s ∈ S,s) = ∑ t ∈ T,t) (hn : ¬ Collision A) : S = T := by
  have hc' := Finset.card_sdiff_eq_card_sdiff_iff.mpr hc
  let I := S \ T
  let J := T \ S
  have hd : Disjoint I J := Finset.disjoint_left.mpr <| by
    intro x hi hj
    exact (Finset.mem_sdiff.mp hi).2 (Finset.mem_sdiff.mp hj).1
  have hiA : I ⊆ A := Finset.sdiff_subset.trans hs
  have hjA : J ⊆ A := Finset.sdiff_subset.trans ht
  have hun : I ∪ J ⊆ A := Finset.union_subset hiA hjA
  have hne : I ∪ J ≠ A := by
    intro eq
    have k := congrArg Finset.card eq
    rw [Finset.card_union_of_disjoint hd, hA] at k
    change (S \ T).card + (T \ S).card = 9 at k
    omega
  obtain ⟨a,ha,haout⟩ : ∃ a ∈ A, a ∉ I ∪ J := by
    by_contra! hh
    exact hne (Finset.Subset.antisymm hun hh)
  have hI : I ⊆ A.erase a := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => haout (h ▸ Finset.mem_union_left J hx),hiA hx⟩
  have hJ : J ⊆ A.erase a := by
    intro x hx
    exact Finset.mem_erase.mpr ⟨fun h => haout (h ▸ Finset.mem_union_right I hx),hjA hx⟩
  have hsum : (∑ x ∈ I,x) = ∑ x ∈ J,x := by
    have eS := Finset.sum_sdiff (f := id) (Finset.inter_subset_left (s₁:=S) (s₂:=T))
    have eT := Finset.sum_sdiff (f := id) (Finset.inter_subset_right (s₁:=S) (s₂:=T))
    have si : S \ (S ∩ T) = I := by ext x; simp [I]
    have tj : T \ (S ∩ T) = J := by ext x; simp [J]
    rw [si] at eS
    rw [tj] at eT
    simpa only [id_eq,add_left_inj] using eS.trans (he.trans eT.symm)
  have ce : centered a I = centered a J := by
    simp only [centered,Finset.sum_sub_distrib,Finset.sum_const,hsum]
    rw [show I.card = J.card from hc']
  have ij : I = J := by
    by_contra h
    exact hn ⟨a,ha,I,hI,J,hJ,h,ce⟩
  ext x
  by_contra! h
  have hmem := Finset.ext_iff.mp ij x
  simp only [I,J,Finset.mem_sdiff] at hmem
  tauto

end Fonollosa420

-- Fonollosa420Capacity

open Finset
namespace Fonollosa420

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Fixed counts in disjoint residue classes yield distinct sums in one class. -/
theorem layered_capacity {d k : ℕ} [NeZero d] (hd : d ∣ 420)
    {A : Finset (ZMod 420)} (hc : A.card = 9) (hn : ¬ Collision A)
    (B : Fin k → Finset (ZMod 420)) (hB : ∀ i, B i ⊆ A)
    (disj : Pairwise (Function.onFun Disjoint B)) (m : Fin k → ℕ)
    (r : Fin k → ZMod d)
    (hr : ∀ i, ∀ x ∈ B i, ZMod.castHom hd (ZMod d) x = r i) :
    ∏ i, (B i).card.choose (m i) ≤ 420 / d := by
  classical
  let Cell (i : Fin k) := (B i).powersetCard (m i)
  let P := (i : Fin k) → ↥(Cell i)
  let U (s : P) := univ.biUnion fun i => (s i).val
  have sub (s : P) (i : Fin k) : (s i).val ⊆ B i :=
    (mem_powersetCard.mp (s i).property).1
  have sz (s : P) (i : Fin k) : (s i).val.card = m i :=
    (mem_powersetCard.mp (s i).property).2
  have dj (s : P) (i j : Fin k) (hij : i ≠ j) : Disjoint (s i).val (s j).val :=
    (disj hij).mono (sub s i) (sub s j)
  have usub (s : P) : U s ⊆ A := by
    intro x hx
    obtain ⟨i,_,hi⟩ := mem_biUnion.mp hx
    exact hB i (sub s i hi)
  have ucard (s : P) : (U s).card = ∑ i,m i := by
    dsimp only [U]
    rw [card_biUnion (fun i _ j _ hij => dj s i j hij)]
    exact sum_congr rfl (fun i _ => sz s i)
  let π := ZMod.castHom hd (ZMod d)
  let tot (s : P) : ZMod 420 := ∑ x ∈ U s,x
  have proj (s : P) : π (tot s) = ∑ i, m i • r i := by
    dsimp only [tot,U]
    rw [map_sum,sum_biUnion (fun i _ j _ hij => dj s i j hij)]
    refine sum_congr rfl (fun i _ => ?_)
    calc ∑ x ∈ (s i).val, π x = ∑ _x ∈ (s i).val, r i :=
          sum_congr rfl (fun x hx => hr i x (sub s i hx))
      _ = _ := by simp [sz]
  have extU (s t : P) (eq : U s = U t) : s = t := by
    ext i x
    have one (s t : P) (e : U s = U t) (h : x ∈ (s i).val) : x ∈ (t i).val := by
      have hx : x ∈ U t := e ▸ (mem_biUnion.mpr ⟨i,mem_univ _,h⟩ : x ∈ U s)
      obtain ⟨j,_,hj⟩ := mem_biUnion.mp hx
      have hji : i = j := by
        by_contra hne
        exact Finset.disjoint_left.mp (disj hne) (sub s i h) (sub t j hj)
      exact hji ▸ hj
    exact ⟨one s t eq,one t s eq.symm⟩
  let f (s : P) : Fin (420/d) := ⟨(tot s).val/d, by
    apply (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mpr
    rw [Nat.div_mul_cancel hd]
    exact (tot s).val_lt⟩
  have inj : Function.Injective f := by
    intro s t h
    apply extU
    apply layer_injective hc (usub s) (usub t) ((ucard s).trans (ucard t).symm) _ hn
    change tot s = tot t
    apply ZMod.val_injective
    have hrm := congrArg ZMod.val ((proj s).trans (proj t).symm)
    have cast (x : ZMod 420) : (π x).val = x.val % d := by
      rw [show π x = (x.val : ZMod d) from by dsimp only [π]; rw [ZMod.castHom_apply, ← ZMod.natCast_val],
        ZMod.val_natCast]
    rw [cast,cast] at hrm
    have hq : (tot s).val/d = (tot t).val/d := congrArg Fin.val h
    simpa only [←hrm,←hq] using
      (Nat.mod_add_div (tot s).val d).symm.trans (by
        rw [hrm,hq,Nat.mod_add_div])
  have z := Fintype.card_le_of_injective f inj
  simpa only [P,Cell,Fintype.card_pi,Fintype.card_coe,Finset.card_powersetCard,Fintype.card_fin] using z

end Fonollosa420

-- Fonollosa420Normalization
/-!
Affine and parity normalization adapted to modulus 420 from @jacklarmer’s modulus-330
proof (Apache-2.0), https://github.com/lefttosolve2/open-math-agents/pull/245925
at commit 87a8fc1e25bae9107626d9d613b8da4676813d14.
-/
open Finset
namespace Fonollosa420
abbrev V := ZMod 420
def Bad (A : Finset V) : Prop :=
  A.card = 9 ∧ 0 ∈ A ∧ AddSubgroup.closure (A : Set V) = ⊤ ∧
  (∀ a ∈ A, ∀ b ∈ A, ¬ IsUnit (b - a)) ∧ ¬ Collision A

end Fonollosa420

-- Generation
section
namespace Fonollosa420

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Translating a generating set containing zero preserves generation after
scaling by a unit. Subtracting the image of zero recovers every scaled generator. -/
theorem affine_generation (A : Finset V) (u : Vˣ) (t : V)
    (hzero : 0 ∈ A) (hgen : AddSubgroup.closure (A : Set V) = ⊤) :
    AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V) = ⊤ := by
  let K := AddSubgroup.closure ((A.image (fun x : V => (u : V) * (x-t))) : Set V)
  let scale : V →+ V := {
    toFun := fun x => (u : V) * x
    map_zero' := mul_zero _
    map_add' := fun x y => mul_add _ x y }
  have image_mem (x : V) (hx : x ∈ A) : (u : V) * (x-t) ∈ K :=
    AddSubgroup.subset_closure (Finset.mem_image.mpr ⟨x, hx, rfl⟩)
  have cover : AddSubgroup.closure (A : Set V) ≤ K.comap scale := by
    apply (AddSubgroup.closure_le (K.comap scale)).mpr
    intro x hx
    change (u : V) * x ∈ K
    have h := K.sub_mem (image_mem x hx) (image_mem 0 hzero)
    convert h using 1
    ring
  rw [hgen] at cover
  apply top_unique
  intro y _
  have h := cover (show ((u⁻¹ : Vˣ) : V) * y ∈ (⊤ : AddSubgroup V) from trivial)
  change (u : V) * (((u⁻¹ : Vˣ) : V) * y) ∈ K at h
  simpa only [← mul_assoc, Units.mul_inv, one_mul] using h

end Fonollosa420
end

-- Minority
section
namespace Fonollosa420

private def parityMap : V →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 420) (ZMod 2)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem val_parityMap (x : V) : (parityMap x).val = x.val % 2 := by
  rw [parityMap, ZMod.castHom_apply, ← ZMod.natCast_val, ZMod.val_natCast]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Multiplying by a unit preserves the two parity classes after recentering. -/
theorem unit_center_even_iff (u : Vˣ) (x t : V) :
    ((u : V) * (x-t)).val % 2 = 0 ↔ x.val % 2 = t.val % 2 := by
  have h01 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
  have hu : parityMap (u : V) = 1 :=
    (h01 _).resolve_left (u.isUnit.map parityMap).ne_zero
  rw [← val_parityMap, ← val_parityMap, ← val_parityMap, map_mul, map_sub, hu, one_mul]
  change (parityMap x - parityMap t).val = (0 : ZMod 2).val ↔ _
  rw [(ZMod.val_injective 2).eq_iff, (ZMod.val_injective 2).eq_iff, sub_eq_zero]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- A generating nine-set containing zero meets both parity classes, and a pivot can
be chosen from a class of at most four elements. -/
theorem exists_minority_pivot {A : Finset V} (hA : Bad A) :
    ∃ t ∈ A, ∃ s ∈ A, t.val % 2 ≠ s.val % 2 ∧
      (A.filter fun x => x.val % 2 = t.val % 2).card ≤ 4 := by
  obtain ⟨hcard, hz, hgen, _, _⟩ := hA
  obtain ⟨b, hb, hodd⟩ : ∃ b ∈ A, b.val % 2 ≠ 0 := by
    by_contra! hall
    have hsub : AddSubgroup.closure (A : Set V) ≤ parityMap.toAddMonoidHom.ker := by
      apply (AddSubgroup.closure_le _).mpr
      intro x hx
      change parityMap x = 0
      apply ZMod.val_injective 2
      rw [val_parityMap, hall x hx]
      rfl
    rw [hgen] at hsub
    have hone := hsub (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
    change parityMap 1 = 0 at hone
    simp at hone
  have hzero : (0 : V).val % 2 = 0 := by decide
  by_cases hsmall : (A.filter fun x => x.val % 2 = 0).card ≤ 4
  · exact ⟨0, hz, b, hb, by omega, by simpa only [hzero] using hsmall⟩
  · have hsplit := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    have heq : (A.filter fun x => x.val % 2 = b.val % 2) =
        A.filter fun x => ¬ x.val % 2 = 0 := by
      ext x
      simp only [Finset.mem_filter]
      apply and_congr_right
      intro _
      omega
    exact ⟨b, hb, 0, hz, by omega, by rw [heq]; omega⟩


end Fonollosa420
end

-- NormalizeUnit
section
namespace Fonollosa420

private lemma gcd_mod_value (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- The gcd stratum of a residue is invariant under every unit. -/
theorem gcd_val_unit_mul {n : ℕ} [NeZero n] (u : (ZMod n)ˣ) (z : ZMod n) :
    ((u : ZMod n) * z).val.gcd n = z.val.gcd n := by
  rw [ZMod.val_mul, gcd_mod_value]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Mathlib's unit-times-divisor decomposition has a unique divisor: the gcd. -/
theorem exists_unit_mul_gcd {n : ℕ} [NeZero n] (z : ZMod n) :
    ∃ u : (ZMod n)ˣ, (u : ZMod n) * z = (z.val.gcd n : ZMod n) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd n = d := by
    rw [hz, gcd_val_unit_mul, ZMod.val_natCast, gcd_mod_value, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem exists_unit_mul_gcd420 (z : ZMod 420) :
    ∃ u : (ZMod 420)ˣ, (u : ZMod 420) * z = (z.val.gcd 420 : ZMod 420) :=
  exists_unit_mul_gcd z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem odd_nonunit_gcd420 {z : ZMod 420} (hodd : Odd z.val) (hunit : ¬ IsUnit z) :
    z.val.gcd 420 ∈ ({3, 5, 7, 15, 21, 35, 105} : Finset ℕ) := by
  have hd := Nat.gcd_dvd_right z.val 420
  have ho := Odd.of_dvd_nat hodd (Nat.gcd_dvd_left z.val 420)
  have hn : z.val.gcd 420 ≠ 1 := by
    intro h
    apply hunit
    simpa using (ZMod.isUnit_iff_coprime z.val 420).2 h
  have cases' : ∀ k : Fin 421, k.val ∣ 420 → k.val % 2 = 1 → k.val ≠ 1 →
      k.val ∈ ({3, 5, 7, 15, 21, 35, 105} : Finset ℕ) := by decide +kernel
  exact cases' ⟨_, Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)⟩ hd (Nat.odd_iff.mp ho) hn

end Fonollosa420
end

-- Affine
section
namespace Fonollosa420

def affineEquiv (u : Vˣ) (t : V) : V ≃ V where
  toFun x := (u : V) * (x - t)
  invFun y := (↑u⁻¹ : V) * y + t
  left_inv x := by simp [← mul_assoc]
  right_inv y := by simp [← mul_assoc]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem collision_map_of_difference (e : V ≃ V) (m : V)
    (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset V} (h : Collision A) :
    Collision (A.map e.toEmbedding) := by
  obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
  have center (X : Finset V) :
      centered (e a) (X.map e.toEmbedding) = m * centered a X := by
    simp only [centered, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
  refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
    T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · rw [center, center, hs]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem affine_collision_iff (u : Vˣ) (t : V) (A : Finset V) :
    Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
  let e := affineEquiv u t
  constructor
  · intro h
    have he (x a : V) : e.symm x - e.symm a = (↑u⁻¹ : V) * (x-a) := by
      change _ * x + t - (_ * a + t) = _; ring
    have back := collision_map_of_difference e.symm _ he h
    have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
      ext x
      simp
    rwa [restore] at back
  · apply collision_map_of_difference e (u : V)
    intro x a
    change _ * (x-t) - _ * (a-t) = _; ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bad_affine {A : Finset V} (hA : Bad A) (u : Vˣ) {t : V} (ht : t ∈ A) :
    Bad (A.map (affineEquiv u t).toEmbedding) := by
  obtain ⟨hcard, hzero, hgen, hnon, hdis⟩ := hA
  let e := affineEquiv u t
  refine ⟨by rwa [Finset.card_map], ?_, ?_, ?_, fun h => hdis ((affine_collision_iff u t A).mp h)⟩
  · exact Finset.mem_map.mpr ⟨t, ht, by simp [affineEquiv]⟩
  · have same : A.map (affineEquiv u t).toEmbedding =
        A.image (fun x : V => (u : V) * (x-t)) := by
      ext z
      rw [Finset.mem_map, Finset.mem_image]
      constructor <;> rintro ⟨x, hx, eq⟩ <;> exact ⟨x, hx, eq⟩
    rw [same]
    exact affine_generation A u t hzero hgen
  · intro a ha b hb hab
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp ha
    obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hb
    change IsUnit ((u : V) * (y-t) - u * (x-t)) at hab
    rw [show (u : V) * (y-t) - u * (x-t) = u*(y-x) by ring] at hab
    exact hnon x hx y hy (isUnit_of_mul_isUnit_right hab)

end Fonollosa420
end

-- GlobalPivot
section
namespace Fonollosa420

/-- A lower bound for the gcd of every difference from an even to an odd point. -/
def CrossGcdMin (A : Finset V) (g : ℕ) : Prop :=
  ∀ x ∈ A, x.val % 2 = 0 → ∀ y ∈ A, y.val % 2 = 1 → g ≤ (y-x).val.gcd 420

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem CrossGcdMin.at_zero {A : Finset V} {g : ℕ} (h : CrossGcdMin A g) (h0 : 0 ∈ A)
    {y : V} (hy : y ∈ A) (ho : y.val % 2 = 1) : g ≤ y.val.gcd 420 := by
  simpa using h 0 h0 (by decide) y hy ho

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem affine_same_parity_count (A : Finset V) (u : Vˣ) (t : V) :
    ((A.map (affineEquiv u t).toEmbedding).filter fun x => x.val % 2 = 0).card =
      (A.filter fun x => x.val % 2 = t.val % 2).card := by
  rw [Finset.filter_map, Finset.card_map]
  congr 1
  ext x
  simp only [Finset.mem_filter, Function.comp_apply, Equiv.coe_toEmbedding]
  exact and_congr_right fun _ => unit_center_even_iff u x t

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem affine_cross_from_pivot {A : Finset V} {g : ℕ} (u : Vˣ) (t : V)
    (least : ∀ x ∈ A, x.val % 2 = t.val % 2 →
      ∀ y ∈ A, y.val % 2 ≠ t.val % 2 → g ≤ (y-x).val.gcd 420) :
    CrossGcdMin (A.map (affineEquiv u t).toEmbedding) g := by
  intro a ha hea b hb hob
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.mp ha
  obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hb
  change ((u : V) * (x-t)).val % 2 = 0 at hea
  change ((u : V) * (y-t)).val % 2 = 1 at hob
  have hxp := (unit_center_even_iff u x t).mp hea
  have hyp : y.val % 2 ≠ t.val % 2 := fun h => by
    have := (unit_center_even_iff u y t).mpr h
    omega
  change g ≤ ((u : V) * (y-t) - u * (x-t)).val.gcd 420
  rw [show (u : V) * (y-t) - u * (x-t) = u * (y-x) by ring, gcd_val_unit_mul]
  exact least x hx hxp y hy hyp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- A single choice of normalization puts a globally least opposite-parity
difference at `g`, counting every pivot in the smaller parity class. -/
theorem exists_normalized_bad_global_min {A : Finset V} (hA : Bad A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val % 2 = 0).card ≤ 4 ∧
      ∃ g ∈ ({3, 5, 7, 15, 21, 35, 105} : Finset ℕ), (g : V) ∈ B ∧
        CrossGcdMin B g := by
  obtain ⟨p, hp, q, hq, hop, hsmall⟩ := exists_minority_pivot hA
  let small := A.filter fun x => x.val % 2 = p.val % 2
  let other := A.filter fun y => y.val % 2 ≠ p.val % 2
  let pairs := small ×ˢ other
  have hne : pairs.Nonempty := ⟨(p,q), Finset.mem_product.mpr
    ⟨Finset.mem_filter.mpr ⟨hp, rfl⟩, Finset.mem_filter.mpr ⟨hq, hop.symm⟩⟩⟩
  obtain ⟨⟨t,s⟩, hpair, hleast⟩ :=
    Finset.exists_min_image pairs (fun z : V × V => (z.2-z.1).val.gcd 420) hne
  obtain ⟨htSmall, hsOther⟩ := Finset.mem_product.mp hpair
  obtain ⟨ht, htp⟩ := Finset.mem_filter.mp htSmall
  obtain ⟨hs, hsp⟩ := Finset.mem_filter.mp hsOther
  have hodd : Odd (s-t).val := by
    have hneven : (s-t).val % 2 ≠ 0 := fun he => by
      have hst := (unit_center_even_iff 1 s t).mp (by simpa using he)
      exact hsp (hst.trans htp)
    exact Nat.odd_iff.mpr (by omega)
  obtain ⟨u, hu⟩ := exists_unit_mul_gcd420 (s-t)
  refine ⟨A.map (affineEquiv u t).toEmbedding, bad_affine hA u ht, ?_, (s-t).val.gcd 420,
    odd_nonunit_gcd420 hodd (hA.2.2.2.1 t ht s hs), Finset.mem_map.mpr ⟨s, hs, hu⟩, ?_⟩
  · rwa [affine_same_parity_count, htp]
  · apply affine_cross_from_pivot
    intro x hx hxp y hy hyp
    apply hleast (x,y)
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨hx, hxp.trans htp⟩,
      Finset.mem_filter.mpr ⟨hy, fun h => hyp (h.trans htp.symm)⟩⟩

end Fonollosa420
end


-- Fonollosa420Grid

open Finset
namespace Fonollosa420

def π70 : V →+* ZMod 70 := ZMod.castHom (by decide) _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem five_in_cell {A B : Finset V} (h : Bad A) (hBA : B ⊆ A)
    {r : ZMod 70} (hr : ∀ x ∈ B, π70 x = r) : B.card ≤ 4 := by
  by_contra! hb
  have cap := layered_capacity (d:=70) (k:=1) (by decide) h.1 h.2.2.2.2
    (fun _ => B) (fun _ => hBA) (fun {i j} hij => (hij (Subsingleton.elim i j)).elim)
    (fun _ => 2) (fun _ => r) (fun _ => hr)
  have hh : B.card.choose 2 ≤ 6 := by simpa only [Fin.prod_univ_one] using cap
  have hlow : 10 ≤ B.card.choose 2 := Nat.choose_le_choose 2 hb
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem no_four_cells {A : Finset V} (h : Bad A) (r : Fin 4 → ZMod 70)
    (cover : ∀ x ∈ A, ∃ i, π70 x = r i) : False := by
  classical
  let label (x : V) : Fin 4 := if hx : x ∈ A then Classical.choose (cover x hx) else 0
  let part (i : Fin 4) := A.filter (fun x => label x = i)
  have sub (i : Fin 4) : part i ⊆ A := filter_subset _ _
  have dis : Pairwise (Function.onFun Disjoint part) := by
    intro i j hne
    apply Finset.disjoint_left.mpr
    intro x hi hj
    exact hne ((Finset.mem_filter.mp hi).2.symm.trans (Finset.mem_filter.mp hj).2)
  have proj (i : Fin 4) (x : V) (hx : x ∈ part i) : π70 x = r i := by
    obtain ⟨ha,hl⟩ := Finset.mem_filter.mp hx
    have s := Classical.choose_spec (cover x ha)
    simpa [← hl,label,ha] using s
  have cap := layered_capacity (d:=70) (by decide) h.1 h.2.2.2.2 part sub dis
    (fun i => (part i).card / 2) r proj
  have union : (univ.biUnion part) = A := by
    ext x
    simpa [part] using (show (∃ i : Fin 4, x ∈ A ∧ label x = i) ↔ x ∈ A from
      ⟨fun ⟨_,h,_⟩ => h,fun v => ⟨_,v,rfl⟩⟩)
  have size : ∑ i,(part i).card = 9 := by
    rw [← card_biUnion (fun i _ j _ hne => dis hne),union,h.1]
  let count (i : Fin 4) : Fin 10 :=
    ⟨(part i).card,by have := Finset.card_le_card (sub i); rw [h.1] at this; omega⟩
  have finite : ∀ a b c d : Fin 10, a.val+b.val+c.val+d.val = 9 →
      6 < a.val.choose (a.val/2) * b.val.choose (b.val/2) *
        c.val.choose (c.val/2) * d.val.choose (d.val/2) := by decide +kernel
  have high := finite (count 0) (count 1) (count 2) (count 3) (by simpa [count,Fin.sum_univ_four] using size)
  rw [Fin.prod_univ_four] at cap
  exact (not_lt_of_ge cap) high

end Fonollosa420

-- Fonollosa420Rooks

open Finset
namespace Fonollosa420
def row : V →+* ZMod 5 := ZMod.castHom (by decide) _
def col : V →+* ZMod 7 := ZMod.castHom (by decide) _
def side : V →+* ZMod 2 := ZMod.castHom (by decide) _
abbrev touches (x y : V) := row x = row y ∨ col x = col y

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem side_val (v : V) : (side v).val = v.val % 2 := by
  rw [side,ZMod.castHom_apply, ← ZMod.natCast_val,ZMod.val_natCast]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cell_eq {x y : V} (hp : x.val % 2 = y.val % 2)
    (hr : row x = row y) (hc : col x = col y) : π70 x = π70 y := by
  have hs : side x = side y := ZMod.val_injective 2 (by simpa only [side_val] using hp)
  have hz : ∀ z : V, side z = 0 → row z = 0 → col z = 0 → π70 z = 0 := by decide +kernel
  have h := hz (x-y) (by rw [map_sub,hs,sub_self]) (by rw [map_sub,hr,sub_self]) (by rw [map_sub,hc,sub_self])
  rwa [map_sub,sub_eq_zero] at h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cross_touches {A : Finset V} {g : ℕ} (hg : 5 ≤ g) (hc : CrossGcdMin A g)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (he : x.val % 2 = 0) (ho : y.val % 2 = 1) :
    touches x y := by
  have par : (y-x).val % 2 = 1 := by
    have hh := unit_center_even_iff 1 y x
    simp only [Units.val_one,one_mul] at hh
    omega
  have fin : ∀ z : V, z.val % 2 = 1 → 5 ≤ z.val.gcd 420 →
      row z = 0 ∨ col z = 0 := by decide +kernel
  have h := fin (y-x) par (hg.trans (hc x hx he y hy ho))
  simpa only [map_sub,sub_eq_zero, eq_comm (a := row y), eq_comm (a := col y)] using h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem nonzero_coordinate {d : ℕ} [NeZero d]
    {A : Finset V} (h : Bad A) (f : V →+* ZMod d) (hd : (1 : ZMod d) ≠ 0) : ∃ z ∈ A, f z ≠ 0 := by
  by_contra! hz
  have sub : AddSubgroup.closure (A : Set V) ≤ f.toAddMonoidHom.ker :=
    (AddSubgroup.closure_le _).mpr (fun x hx => hz x hx)
  rw [h.2.2.1] at sub
  have one := sub (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change f 1 = 0 at one
  exact hd (by simpa only [map_one] using one)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- In the two-coordinate case, distinct minority cells would force either a
single coordinate for the whole board or support on four cells modulo 70. -/
theorem even_cell_zero {A : Finset V} (h : Bad A)
    (hs : (A.filter fun x => x.val % 2 = 0).card ≤ 4)
    (ht : ∀ x ∈ A, ∀ y ∈ A, x.val % 2 = 0 → y.val % 2 = 1 → touches x y)
    {e : V} (he : e ∈ A) (hp : e.val % 2 = 0) : π70 e = 0 := by
  classical
  let O := A.filter fun y => ¬ y.val % 2 = 0
  have many : 5 ≤ O.card := by
    have sz := A.card_filter_add_card_filter_not (fun x => x.val % 2 = 0)
    change _ + O.card = _ at sz
    rw [h.1] at sz
    omega
  have nonempty : O.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨s,hso⟩ := nonempty
  obtain ⟨t,hto,hdiff⟩ : ∃ t ∈ O, π70 t ≠ π70 s := by
    by_contra! hz
    have small : O.card ≤ 4 := five_in_cell h (Finset.filter_subset _ _ : O ⊆ A) hz
    omega
  obtain ⟨hsa,hsp⟩ := Finset.mem_filter.mp hso
  obtain ⟨hta,htp⟩ := Finset.mem_filter.mp hto
  have sp : s.val % 2 = 1 := by omega
  have tp : t.val % 2 = 1 := by omega
  have ne : ¬(row s = row t ∧ col s = col t) := fun hh =>
    hdiff (cell_eq (tp.trans sp.symm) hh.1.symm hh.2.symm)
  have zpar : (0 : V).val % 2 = 0 := rfl
  have st0 := ht 0 h.2.1 s hsa zpar sp
  have tt0 := ht 0 h.2.1 t hta zpar tp
  have ste := ht e he s hsa hp sp
  have tte := ht e he t hta hp tp
  obtain ⟨u,hu,hru⟩ := nonzero_coordinate h row (by decide)
  obtain ⟨v,hv,hcv⟩ := nonzero_coordinate h col (by decide)
  have opt (w : V) (hw : w ∈ A) :
      (touches w s ∧ touches w t) ∨ (touches 0 w ∧ touches e w) := by
    by_cases hw0 : w.val % 2 = 0
    · exact Or.inl ⟨ht w hw s hsa hw0 sp, ht w hw t hta hw0 tp⟩
    · have hw1 : w.val % 2 = 1 := by omega
      exact Or.inr ⟨ht 0 h.2.1 w hw zpar hw1,ht e he w hw hp hw1⟩
  have hu' := opt u hu
  have hv' := opt v hv
  change _ ∨ _ at st0 tt0 ste tte
  have rz : row 0 = 0 := map_zero _
  have cz : col 0 = 0 := map_zero _
  by_cases er : row e = row 0
  · by_cases ec : col e = col 0
    · exact (cell_eq (hp.trans zpar.symm) er ec).trans (map_zero _)
    · unfold touches at hu'
      grind only
  · by_cases ec : col e = col 0
    · unfold touches at hv'
      grind only
    · exfalso
      apply no_four_cells h ![π70 0,π70 e,π70 s,π70 t]
      intro w hw
      by_cases wp : w.val % 2 = 0
      · have h1 := ht w hw s hsa wp sp
        have h2 := ht w hw t hta wp tp
        have alt : (row w = row 0 ∧ col w = col 0) ∨ (row w = row e ∧ col w = col e) := by
          unfold touches at h1 h2
          grind only
        rcases alt with hh | hh
        · exact ⟨0,cell_eq (wp.trans zpar.symm) hh.1 hh.2⟩
        · exact ⟨1,cell_eq (wp.trans hp.symm) hh.1 hh.2⟩
      · have wo : w.val % 2 = 1 := by omega
        have h1 := ht 0 h.2.1 w hw zpar wo
        have h2 := ht e he w hw hp wo
        have alt : (row w = row s ∧ col w = col s) ∨ (row w = row t ∧ col w = col t) := by
          unfold touches at h1 h2
          grind only
        rcases alt with hh | hh
        · exact ⟨2,cell_eq (wo.trans sp.symm) hh.1 hh.2⟩
        · exact ⟨3,cell_eq (wo.trans tp.symm) hh.1 hh.2⟩

end Fonollosa420

-- Fonollosa420ThreePivot

open Finset
namespace Fonollosa420.Three

def π3 : V →+* ZMod 3 := ZMod.castHom (by decide) _

/-- A normalized triangle with its first vertex in the minority parity class.
Its label is the value of the third point after the second is scaled to three. -/
def Presents (A : Finset V) (label : V) : Prop :=
  π3 label ≠ 0 ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ u : Vˣ,
    a.val%2=0 ∧ (u:V)*(b-a)=3 ∧ (u:V)*(c-a)=label

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem trivial_presentation {A : Finset V} (h : Bad A) (h3 : (3:V) ∈ A) :
    ∃ z, Presents A z := by
  obtain ⟨z,hz,ho⟩ := nonzero_coordinate h π3 (by decide)
  refine ⟨z,ho,0,h.2.1,3,h3,z,hz,1,rfl,?_,?_⟩ <;> simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem pullback {A : Finset V} (u : Vˣ) {a : V} (ha : a.val%2 = 0)
    {z : V} (h : Presents (A.map (affineEquiv u a).toEmbedding) z) : Presents A z := by
  obtain ⟨hz,s,hs,t,ht,q,hq,v,he,et,eq⟩ := h
  obtain ⟨s,hsA,rfl⟩ := mem_map.mp hs
  obtain ⟨t,htA,rfl⟩ := mem_map.mp ht
  obtain ⟨q,hqA,rfl⟩ := mem_map.mp hq
  change ((u:V)*(s-a)).val%2=0 at he
  refine ⟨hz,s,hsA,t,htA,q,hqA,v*u,((unit_center_even_iff u s a).mp he).trans ha,?_,?_⟩
  · change (v:V)*((u:V)*(t-a) - (u:V)*(s-a)) = 3 at et
    rw [← et,Units.val_mul]; ring
  · change (v:V)*((u:V)*(q-a) - (u:V)*(s-a)) = z at eq
    rw [← eq,Units.val_mul]; ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem least_triangle {A : Finset V} (h : Bad A)
    (hs : (A.filter fun x => x.val%2=0).card ≤ 4) (h3 : (3:V) ∈ A) :
    ∃ B : Finset V, Bad B ∧ (B.filter fun x => x.val%2=0).card ≤ 4 ∧ (3:V) ∈ B ∧
      ∃ z ∈ B, π3 z ≠ 0 ∧ ∀ w, Presents B w → z.val ≤ w.val := by
  classical
  let T := univ.filter (Presents A)
  obtain ⟨t,ht⟩ := trivial_presentation h h3
  obtain ⟨z,hz,least⟩ := exists_min_image T ZMod.val ⟨t,mem_filter.mpr ⟨mem_univ _,ht⟩⟩
  obtain ⟨ho,a,ha,b,hb,c,hc,u,he,eb,ec⟩ := (mem_filter.mp hz).2
  let B := A.map (affineEquiv u a).toEmbedding
  refine ⟨B,bad_affine h u ha,?_,mem_map.mpr ⟨b,hb,eb⟩,z,mem_map.mpr ⟨c,hc,ec⟩,ho,?_⟩
  · have eqcount : (B.filter fun x => x.val%2=0).card = (A.filter fun x => x.val%2=0).card := by
      dsimp only [B]
      rw [filter_map,card_map]
      congr 1
      ext s
      simp only [mem_filter,Function.comp_apply,Equiv.coe_toEmbedding]
      apply and_congr_right
      intro _
      exact (unit_center_even_iff u s a).trans (by rw [he])
    rwa [eqcount]
  · exact fun w hw => least w (mem_filter.mpr ⟨mem_univ _,pullback u he hw⟩)

end Fonollosa420.Three

-- Fonollosa420ThreeLabels
namespace Fonollosa420.Three
def labels : List ℕ := [5, 7, 8, 10, 25, 28, 35, 38, 49, 52, 55, 58, 65, 68, 77, 80, 85, 88, 91, 94, 95, 98, 115, 118, 119, 122, 125, 128, 133, 136, 155, 158, 161, 164, 185, 188, 203, 206, 215, 218, 245, 248, 275, 278]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem in_labels {B : Finset V} (h : Bad B) (h3 : (3:V) ∈ B) {t : V}
    (ht : t ∈ B) (ht3 : π3 t ≠ 0) (least : ∀ w, Presents B w → t.val ≤ w.val) :
    t.val ∈ labels := by
  let u : Vˣ := ZMod.unitOfCoprime 281 (by decide)
  have unit : (u:V) = 281 := ZMod.coe_unitOfCoprime 281 _
  have nz : π3 ((281:V)*t) ≠ 0 := by
    rw [map_mul]
    have q : π3 281 = 2 := by decide
    rw [q]
    exact mul_ne_zero (by decide) ht3
  have e : Presents B ((281:V)*t) := ⟨nz,0,h.2.1,3,h3,t,ht,u,rfl,
    by rw [unit,sub_zero]; decide,by rw [unit,sub_zero]⟩
  have order := least _ e
  have a := h.2.2.2.1 0 h.2.1 t ht
  have b := h.2.2.2.1 3 h3 t ht
  rw [sub_zero] at a
  have check : ∀ z : V, π3 z ≠ 0 → z.val.gcd 420 ≠ 1 → (z-3).val.gcd 420 ≠ 1 →
      z.val ≤ ((281:V)*z).val → z.val ∈ labels := by decide +kernel
  have ng (z : V) (hn : ¬ IsUnit z) : z.val.gcd 420 ≠ 1 := fun he =>
    hn (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val 420).2 he)
  exact check _ ht3 (ng _ a) (ng _ b) order

end Fonollosa420.Three

-- Fonollosa420Profile
open Finset
namespace Fonollosa420.Profile
def ways {d : ℕ} (a : ZMod d) : List (ZMod d) → ZMod d → ℕ
  | [],r => if r = 0 then 1 else 0
  | x::xs,r => ways a xs r + ways a xs (r-(x-a))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ways_perm {d : ℕ} {xs ys : List (ZMod d)} (perm : xs.Perm ys) (a r : ZMod d) :
    ways a xs r = ways a ys r := by
  induction perm generalizing r with
  | nil => rfl
  | cons x _ ih => simp only [ways,ih]
  | swap x y xs =>
    simp only [ways]
    rw [show r - (x-a) - (y-a) = r - (y-a) - (x-a) by abel]
    omega
  | trans _ _ i j => exact (i r).trans (j r)

variable {d : ℕ}

def slice (f : V →+* ZMod d) (a : V) (B : Finset V) (r : ZMod d) :=
  B.powerset.filter (fun S => f (centered a S) = r)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem slice_insert (f : V →+* ZMod d) (a x : V) {B : Finset V} (hx : x ∉ B) (r : ZMod d) :
    (slice f a (insert x B) r).card = (slice f a B r).card + (slice f a B (r-f (x-a))).card := by
  classical
  let ins := fun T : Finset V => insert x T
  have hb {q : ZMod d} {S : Finset V} (hs : S ∈ slice f a B q) : S ⊆ B :=
    mem_powerset.mp (mem_filter.mp hs).1
  have ins_sum {S : Finset V} (hs : S ⊆ B) : f (centered a (ins S)) = f (x-a) + f (centered a S) := by
    rw [show centered a (ins S) = (x-a)+centered a S from sum_insert (fun h => hx (hs h)),map_add]
  have branches : slice f a (insert x B) r =
      slice f a B r ∪ (slice f a B (r-f (x-a))).image ins := by
    ext S
    simp only [slice,mem_union,mem_image,mem_filter,mem_powerset]
    constructor
    · rintro ⟨hS,eq⟩
      by_cases hh : x ∈ S
      · right
        have he : S.erase x ⊆ B := by
          intro y hy
          exact (mem_insert.mp (hS (mem_erase.mp hy).2)).resolve_left (mem_erase.mp hy).1
        have id : ins (S.erase x) = S := insert_erase hh
        refine ⟨S.erase x,⟨he,?_⟩,id⟩
        rw [← id,ins_sum he] at eq
        exact eq_sub_of_add_eq' eq
      · exact Or.inl ⟨fun y hy => (mem_insert.mp (hS hy)).resolve_left (fun e => hh (e ▸ hy)),eq⟩
    · rintro (⟨hs,hh⟩|⟨T,⟨ht,eq⟩,rfl⟩)
      · exact ⟨hs.trans (subset_insert x B),hh⟩
      · exact ⟨insert_subset_insert x ht,by rw [ins_sum ht,eq]; abel⟩
  have dis : Disjoint (slice f a B r) ((slice f a B (r-f (x-a))).image ins) := by
    apply disjoint_left.mpr
    rintro _ hs ht
    obtain ⟨T,_,rfl⟩ := mem_image.mp ht
    exact hx (hb hs (mem_insert_self _ _))
  rw [branches,card_union_of_disjoint dis,card_image_of_injOn]
  intro S hs T ht eq
  have hS : x ∉ S := fun hh => hx (hb hs hh)
  have hT : x ∉ T := fun hh => hx (hb ht hh)
  simpa only [ins,erase_insert hS,erase_insert hT] using congrArg (fun U => Finset.erase U x) eq

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ways_eq_slice (f : V →+* ZMod d) (a : V) {xs : List V} (nd : xs.Nodup) (r : ZMod d) :
    ways (f a) (xs.map f) r = (slice f a xs.toFinset r).card := by
  induction xs generalizing r with
  | nil => by_cases hr : r = 0 <;> simp [ways,slice,Finset.filter_singleton,centered,hr,Ne.symm,eq_comm (a:=r)]
  | cons x xs ih =>
    obtain ⟨hx,nd'⟩ := List.nodup_cons.mp nd
    have hxn : x ∉ xs.toFinset := by simpa using hx
    simp only [List.map_cons,ways,List.toFinset_cons,slice_insert f a x hxn,ih nd',map_sub]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem admissible [NeZero d] (hd : d ∣ 420) {A : Finset V} (h : Bad A) {a : V} (ha : a ∈ A)
    {xs : List V} (nd : xs.Nodup) (hs : xs.toFinset ⊆ A.erase a) (r : ZMod d) :
    ways (ZMod.castHom hd (ZMod d) a) (xs.map (ZMod.castHom hd (ZMod d))) r ≤ 420/d := by
  let f := ZMod.castHom hd (ZMod d)
  rw [ways_eq_slice _ _ nd]
  let B := slice f a xs.toFinset r
  let q (S : ↥B) : Fin (420/d) := ⟨(centered a S.val).val/d,
    (Nat.div_lt_iff_lt_mul (NeZero.pos d)).mpr (by
      rw [Nat.div_mul_cancel hd]; exact (centered a S.val).val_lt)⟩
  have inj : Function.Injective q := by
    intro S T eq
    obtain ⟨sb,es⟩ := Finset.mem_filter.mp S.property
    obtain ⟨tb,et⟩ := Finset.mem_filter.mp T.property
    apply Subtype.ext
    by_contra hdiff
    apply h.2.2.2.2
    refine ⟨a,ha,S.val,(mem_powerset.mp sb).trans hs,T.val,(mem_powerset.mp tb).trans hs,hdiff,?_⟩
    apply ZMod.val_injective
    have quot : (centered a S.val).val/d = (centered a T.val).val/d := congrArg Fin.val eq
    have rem := congrArg ZMod.val (es.trans et.symm)
    have cast (z : V) : (f z).val = z.val % d := by
      rw [show f z = (z.val : ZMod d) from by dsimp only [f]; rw [ZMod.castHom_apply,← ZMod.natCast_val],
        ZMod.val_natCast]
    change (f _).val = (f _).val at rem
    rw [cast,cast] at rem
    exact (Nat.mod_add_div _ d).symm.trans (by rw [rem,quot,Nat.mod_add_div])
  simpa only [B,Fintype.card_coe,Fintype.card_fin] using Fintype.card_le_of_injective q inj

end Fonollosa420.Profile

-- Fonollosa420Planes

namespace Fonollosa420.Profile
structure Planes (d : ℕ) where
  lo : BitVec d
  mid : BitVec d
  hi : BitVec d

def digit (l m h : Bool) : ℕ :=
  (if l then 1 else 0) + (if m then 2 else 0) + (if h then 4 else 0)

def Planes.get {d : ℕ} (P : Planes d) (z : ZMod d) :=
  digit (P.lo.getLsbD z.val) (P.mid.getLsbD z.val) (P.hi.getLsbD z.val)

def planesAdd {d : ℕ} (x y : Planes d) (three : Bool) : BitVec d × Planes d :=
  let c := x.lo &&& y.lo
  let m := x.mid ^^^ y.mid
  let c₂ := (x.mid &&& y.mid) ||| (c &&& m)
  let h := x.hi ^^^ y.hi
  let overflow := (x.hi &&& y.hi) ||| (c₂ &&& h)
  let P := Planes.mk (x.lo ^^^ y.lo) (c ^^^ m) (c₂ ^^^ h)
  (overflow ||| (if three then P.hi else P.lo &&& P.mid &&& P.hi),P)

def move {d : ℕ} (P : Planes d) (s : ZMod d) : Planes d :=
  ⟨P.lo.rotateLeft s.val,P.mid.rotateLeft s.val,P.hi.rotateLeft s.val⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rotate_at {d : ℕ} [NeZero d] (p : BitVec d) (s z : ZMod d) :
    (p.rotateLeft s.val).getLsbD z.val = p.getLsbD (z-s).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le s.val_lt]
  by_cases h : z.val < s.val
  · have hs : s ≠ 0 := by intro e; simp [e] at h
    let _ : NeZero s := ⟨hs⟩
    rw [sub_eq_add_neg,ZMod.val_add,ZMod.val_neg_of_ne_zero]
    simp [h,Nat.add_comm,Nat.mod_eq_of_lt (show d-s.val+z.val < d by have := s.val_lt; omega)]
  · simp [h,z.val_lt,ZMod.val_sub (le_of_not_gt h)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem move_get {d : ℕ} [NeZero d] (p : Planes d) (s z : ZMod d) :
    (move p s).get z = p.get (z-s) := by simp only [move,Planes.get,rotate_at]

def limit (three : Bool) : ℕ := if three then 3 else 6

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem add_bits :
    ∀ a b c e f g three : Bool, digit a b c + digit e f g ≤ limit three →
    (let u := a && e
     let v := b ^^ f
     let w := (b && f) || (u && v)
     let z := c ^^ g
     let A := a ^^ e
     let B := u ^^ v
     let C := w ^^ z
     ((c && g) || (w && z) || (if three then C else A && B && C)) = false ∧
       digit A B C = digit a b c + digit e f g) := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem add_get {d : ℕ} [NeZero d] (x y : Planes d) (three : Bool) (z : ZMod d)
    (hb : x.get z + y.get z ≤ limit three) :
    ((planesAdd x y three).1).getLsbD z.val = false ∧
      ((planesAdd x y three).2).get z = x.get z + y.get z := by
  have h := add_bits _ _ _ _ _ _ three hb
  cases three <;> simpa only [planesAdd,Planes.get,BitVec.getLsbD_xor,BitVec.getLsbD_and,
    BitVec.getLsbD_or,Bool.false_eq_true,if_false,if_true] using h

def measures {d : ℕ} (a : ZMod d) (three : Bool) : List (ZMod d) → Option (Planes d)
  | [] => some ⟨1,0,0⟩
  | x::xs => do
    let p ← measures a three xs
    let (excess,q) := planesAdd p (move p (x-a)) three
    if excess = 0 then some q else none

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem measures_ok {d : ℕ} [NeZero d] (a : ZMod d) (three : Bool) (xs : List (ZMod d))
    (hb : ∀ z, ways a xs z ≤ limit three) :
    ∃ p, measures a three xs = some p ∧ ∀ z, p.get z = ways a xs z := by
  induction xs with
  | nil =>
    refine ⟨⟨1,0,0⟩,rfl,?_⟩
    intro z
    by_cases hz : z = 0
    · subst z; simp [Planes.get,digit,ways,NeZero.pos d,BitVec.getLsbD]
    · have hp : z.val ≠ 0 := by simpa using hz
      have ht : Nat.testBit 1 z.val = false := Bool.eq_false_iff.mpr (fun h => hp (Nat.testBit_one_eq_true_iff_self_eq_zero.mp h))
      simp [Planes.get,digit,ways,hz,BitVec.getLsbD,ht]
  | cons x xs ih =>
    obtain ⟨p,ep,hp⟩ := ih (fun z => (Nat.le_add_right _ (ways a xs (z-(x-a)))).trans (hb z))
    let R := planesAdd p (move p (x-a)) three
    have add (z : ZMod d) := add_get p (move p (x-a)) three z (by simpa only [move_get,hp,ways] using hb z)
    have zero : R.1 = 0 := by
      apply BitVec.eq_of_getLsbD_eq_iff.mpr
      intro i hi
      have z := (add (i : ZMod d)).1
      change R.1.getLsbD i = (0#d).getLsbD i
      simpa only [ZMod.val_natCast_of_lt hi,BitVec.getLsbD_zero,R] using z
    refine ⟨R.2,?_,?_⟩
    · simp only [measures,ep,Option.bind_some,Option.bind_eq_bind]
      change (if R.1 = 0 then some R.2 else none) = some R.2
      rw [if_pos zero]
    · intro z
      simpa only [R,ways,move_get,hp] using (add z).2

end Fonollosa420.Profile

-- Fonollosa420Fits
open Finset
namespace Fonollosa420.Profile
variable {d : ℕ} [NeZero d]

def Fits (three : Bool) (L : List (ZMod d)) : Prop :=
  ∀ a ∈ L, ∀ z, ways a (L.erase a) z ≤ limit three

def accepts (three : Bool) (L : List (ZMod d)) : Bool :=
  L.all (fun a => (measures a three (L.erase a)).isSome)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem accepts_of_fits {three : Bool} {L : List (ZMod d)} (hf : Fits three L) :
    accepts three L = true := by
  apply List.all_eq_true.mpr
  intro a ha
  obtain ⟨p,eq,_⟩ := measures_ok a three (L.erase a) (hf a ha)
  simp [eq]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem Fits.perm {three : Bool} {L K : List (ZMod d)} (h : Fits three L) (p : L.Perm K) :
    Fits three K := by
  intro a ha z
  rw [← ways_perm (p.erase a) a z]
  exact h a (p.mem_iff.mpr ha) z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fits_project (hd : d ∣ 420) {A : Finset V} (h : Bad A) {L : List V}
    (nd : L.Nodup) (sub : L.toFinset ⊆ A) (three : Bool) (he : 420/d = limit three) :
    Fits three (L.map (ZMod.castHom hd (ZMod d))) := by
  let f := ZMod.castHom hd (ZMod d)
  intro a ha z
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  have mem : f x ∈ L.map f := List.mem_map.mpr ⟨x,hx,rfl⟩
  have p := (List.perm_cons_erase hx).map f
  have p' : ((L.erase x).map f).Perm ((L.map f).erase (f x)) :=
    (p.symm.trans (List.perm_cons_erase mem)).cons_inv
  rw [← he,← ways_perm p' (f x) z]
  refine admissible hd h (sub (by simpa using hx)) (nd.erase x) ?_ z
  intro y hy
  have hye : y ∈ L.erase x := by simpa using hy
  exact mem_erase.mpr ⟨fun ey => nd.not_mem_erase (ey ▸ hye),
    sub (by simpa using List.mem_of_mem_erase hye)⟩

end Fonollosa420.Profile

-- Fonollosa420RookSearch

namespace Fonollosa420.Profile
def pick {α : Type} (f : α → List α → Bool) : List α → Bool
  | [] => false
  | x::xs => f x (x::xs) || pick f xs

def bags {α : Type} : ℕ → List α → (List α → Bool) → Bool
  | 0,_,f => f []
  | k+1,ds,f => pick (fun x pool => bags k pool (fun t => f (x::t))) ds

def options : List (ZMod 70) := [0,5,7,15,21,25,35,45,49,55,63,65]

def lifts : List (ZMod 70) → (List (ZMod 140) → Bool) → Bool
  | [],f => f []
  | x::xs,f =>
    lifts xs (fun ys => f ((x.val : ZMod 140)::ys) || f (((x.val + 70 : ℕ) : ZMod 140)::ys))

def finish (g : ℕ) (ys : List (ZMod 70)) :=
  accepts false (0::(g : ZMod 70)::ys) &&
    lifts ys (fun xs => accepts true (0::(g : ZMod 140)::xs))

def rookCase (g : ℕ) := bags 7 options (finish g)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bags_ok {α : Type} [DecidableEq α] (k : ℕ) (pool : List α) (f : List α → Bool)
    {L : List α} (hl : L.length = k) (hm : ∀ x ∈ L, x ∈ pool)
    (hf : ∀ K, L.Perm K → f K = true) : bags k pool f = true := by
  induction k generalizing L pool f with
  | zero =>
    have hnil := List.length_eq_zero_iff.mp hl
    subst L
    exact hf [] .nil
  | succ k ih =>
    unfold bags
    induction pool with
    | nil =>
      have hnon : L ≠ [] := by rintro rfl; simp at hl
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil L hnon
      exact (List.not_mem_nil (hm x hx)).elim
    | cons a as hind =>
      by_cases ha : a ∈ L
      · simp only [pick,Bool.or_eq_true]
        left
        have pe := List.perm_cons_erase ha
        have sz := pe.length_eq
        apply ih (f:=fun t => f (a::t)) (L:=L.erase a)
        · simp only [List.length_cons] at sz
          omega
        · exact fun x hx => hm x (List.mem_of_mem_erase hx)
        · exact fun K e => hf _ (pe.trans (e.cons a))
      · simp only [pick,Bool.or_eq_true]
        right
        exact hind (fun x hx => (List.mem_cons.mp (hm x hx)).resolve_left (fun e => ha (e ▸ hx)))

def down : ZMod 140 →+* ZMod 70 := ZMod.castHom (by decide) _
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lifts_ok (L : List (ZMod 140)) (f : List (ZMod 140) → Bool) (hf : f L = true) :
    lifts (L.map down) f = true := by
  induction L generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    have ar : ∀ z : ZMod 140, z = ((down z).val : ZMod 140) ∨
        z = (((down z).val+70 : ℕ) : ZMod 140) := by decide +kernel
    apply ih
    rcases ar x with h | h
    · simp only [Bool.or_eq_true]; exact Or.inl (by rw [← h]; exact hf)
    · simp only [Bool.or_eq_true]; exact Or.inr (by rw [← h]; exact hf)

end Fonollosa420.Profile

-- Fonollosa420RookScale
open Finset
namespace Fonollosa420.Profile

def up : V →+* ZMod 140 := ZMod.castHom (by decide) _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem down_up (v : V) : down (up v) = π70 v := by
  rw [← ZMod.natCast_zmod_val v,map_natCast,map_natCast,map_natCast]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rook_normal {A : Finset V} {g : ℕ} (h : Bad A) (hg : 5 ≤ g) (hc : CrossGcdMin A g)
    (hs : (A.filter fun a => a.val%2 = 0).card ≤ 4) :
    ∃ B : Finset V, Bad B ∧ (∀ b ∈ B, π70 b ∈ options) ∧
      ∃ x ∈ B, ∃ y ∈ B, up x = 5 ∧ (up y = 7 ∨ up y = 77) := by
  have even (a : V) (ha : a ∈ A) (hp : a.val%2 = 0) := even_cell_zero h hs
    (fun x hx y hy ex oy => cross_touches hg hc hx hy ex oy) ha hp
  have shape (a : V) (ha : a ∈ A) : π70 a ∈ options := by
    by_cases par : a.val % 2 = 0
    · rw [even a ha par]; decide
    · have t := cross_touches hg hc h.2.1 ha (by decide) (by omega)
      rw [touches,map_zero,map_zero] at t
      have finite : ∀ (z : V), z.val%2 ≠ 0 → (0 = row z ∨ 0 = col z) → π70 z ∈ options := by decide +kernel
      exact finite a par t
  obtain ⟨x,hx,cx⟩ := nonzero_coordinate h col (by decide)
  obtain ⟨y,hy,ry⟩ := nonzero_coordinate h row (by decide)
  have facts : ∀ z : V, π70 z ∈ options →
      (col z ≠ 0 → (up z).val%2=1 ∧ (up z).val%5=0 ∧ (up z).val%7≠0) ∧
      (row z ≠ 0 → (up z).val%2=1 ∧ (up z).val%7=0 ∧ (up z).val%5≠0) := by decide +kernel
  have units : ∀ a b : ZMod 140, a.val%2=1 → a.val%5=0 → a.val%7≠0 →
      b.val%2=1 → b.val%7=0 → b.val%5≠0 → ∃ k : Fin 420, k.val.Coprime 420 ∧
        (k.val : ZMod 140)*a = 5 ∧ ((k.val : ZMod 140)*b = 7 ∨ (k.val : ZMod 140)*b = 77) := by
    decide +kernel
  obtain ⟨x2,x5,x7⟩ := (facts x (shape x hx)).1 cx
  obtain ⟨y2,y7,y5⟩ := (facts y (shape y hy)).2 ry
  obtain ⟨k,hk,ex,ey⟩ := units _ _ x2 x5 x7 y2 y7 y5
  let u := ZMod.unitOfCoprime k.val hk
  let B := A.map (affineEquiv u 0).toEmbedding
  have scaled (a : V) : (affineEquiv u 0) a = (k.val : V)*a := by simp [affineEquiv,u,ZMod.coe_unitOfCoprime]
  have mem (a : V) (ha : a ∈ A) : (affineEquiv u 0) a ∈ B := mem_map.mpr ⟨a,ha,rfl⟩
  refine ⟨B,bad_affine h u h.2.1,?_,_,mem x hx,_,mem y hy,?_,?_⟩
  · intro z hz
    obtain ⟨a,ha,rfl⟩ := mem_map.mp hz
    change π70 ((affineEquiv u 0) a) ∈ options
    rw [scaled,map_mul,map_natCast]
    have mul : ∀ a k : ZMod 70, a ∈ options → k.val%2=1 → k*a ∈ options := by decide +kernel
    apply mul _ _ (shape a ha)
    have odd : ∀ j : Fin 420, j.val.Coprime 420 → (j.val : ZMod 70).val%2=1 := by decide +kernel
    exact odd k hk
  · simpa only [scaled,map_mul,map_natCast] using ex
  · simpa only [scaled,map_mul,map_natCast] using ey

end Fonollosa420.Profile

-- Fonollosa420RookTree

namespace Fonollosa420.Profile
def rookEnd (tail : List (ZMod 70)) : Bool :=
  accepts false (0::5::7::tail) &&
  lifts tail (fun t => accepts true (0::5::7::t) || accepts true (0::5::77::t))

def rookTree : Bool := bags 6 options rookEnd

end Fonollosa420.Profile

-- Fonollosa420RookConclusion
open Finset
namespace Fonollosa420.Profile

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rookTree_of_bad {A : Finset V} {g : ℕ} (h : Bad A) (hg : 5 ≤ g) (hc : CrossGcdMin A g)
    (hs : (A.filter fun a => a.val%2=0).card ≤ 4) : rookTree = true := by
  classical
  obtain ⟨B,hB,hopt,x,hx,y,hy,h5,h7⟩ := rook_normal h hg hc hs
  have x0 : x ≠ 0 := by intro eq; rw [eq,map_zero] at h5; exact (by decide : (0:ZMod 140) ≠ 5) h5
  have y0 : y ≠ 0 := by intro eq; rw [eq,map_zero] at h7; exact (by decide : ¬ ((0:ZMod 140) = 7 ∨ (0:ZMod 140) = 77)) h7
  have xy : x ≠ y := by intro eq; rw [← eq,h5] at h7; exact (by decide : ¬ ((5:ZMod 140) = 7 ∨ (5:ZMod 140) = 77)) h7
  let E := ((B.erase 0).erase x).erase y
  let L := E.toList
  have exm : x ∈ B.erase 0 := mem_erase.mpr ⟨x0,hx⟩
  have eym : y ∈ (B.erase 0).erase x := mem_erase.mpr ⟨xy.symm,mem_erase.mpr ⟨y0,hy⟩⟩
  have size : L.length = 6 := by
    simp only [L,E,Finset.length_toList,card_erase_of_mem eym,card_erase_of_mem exm,card_erase_of_mem hB.2.1,hB.1]
  have memE : ∀ z ∈ L, z ∈ B ∧ z ≠ 0 ∧ z ≠ x ∧ z ≠ y := by
    intro z hz
    have hz' : z ∈ E := Finset.mem_toList.mp hz
    simpa [E,and_assoc,and_comm,and_left_comm] using hz'
  have nd : (0::x::y::L).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,not_or]
    exact ⟨⟨x0.symm,y0.symm,fun hh => (memE _ hh).2.1 rfl⟩,
      ⟨⟨xy,fun hh => (memE _ hh).2.2.1 rfl⟩,
        ⟨fun hh => (memE _ hh).2.2.2 rfl,E.nodup_toList⟩⟩⟩
  have sub : (0::x::y::L).toFinset ⊆ B := by
    intro z hz
    simp only [List.mem_toFinset,List.mem_cons] at hz
    rcases hz with rfl|rfl|rfl|hz
    exacts [hB.2.1,hx,hy,(memE _ hz).1]
  have h5' : π70 x = 5 := by rw [← down_up,h5]; decide
  have h7' : π70 y = 7 := by
    rw [← down_up]; rcases h7 with a|a <;> rw [a] <;> decide
  have low := fits_project (d:=70) (by decide) hB nd sub false (by decide)
  change Fits false (π70 0 :: π70 x :: π70 y :: L.map π70) at low
  rw [map_zero,h5',h7'] at low
  have high := fits_project (d:=140) (by decide) hB nd sub true (by decide)
  change Fits true (up 0 :: up x :: up y :: L.map up) at high
  rw [map_zero,h5] at high
  apply bags_ok (L:=L.map π70) 6 options rookEnd (by simpa using size)
  · intro r hr
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hr
    exact hopt a (memE _ ha).1
  · intro tail perm
    have fine : tail.Perm ((L.map up).map down) := by
      simpa only [List.map_map,show down ∘ up = π70 from funext down_up] using perm.symm
    have relation : (fun a b => List.Perm a (List.map down b)) tail (L.map up) := fine
    rw [← List.eq_map_comp_perm down] at relation
    obtain ⟨K,rfl,pk⟩ := relation
    unfold rookEnd
    simp only [Bool.and_eq_true]
    refine ⟨accepts_of_fits (low.perm (((perm.cons 7).cons 5).cons 0)),lifts_ok K _ ?_⟩
    simp only [Bool.or_eq_true]
    rcases h7 with a|a
    · left; rw [a] at high
      exact accepts_of_fits (high.perm (((pk.symm.cons 7).cons 5).cons 0))
    · right; rw [a] at high
      exact accepts_of_fits (high.perm (((pk.symm.cons 77).cons 5).cons 0))

end Fonollosa420.Profile

-- Fonollosa420RookCells

namespace Fonollosa420.Profile.RookCertificate

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pick_step {α : Type} (f : α → List α → Bool) (x : α) (xs : List α)
    (h : f x (x::xs) = false) (t : pick f xs = false) : pick f (x::xs) = false := by simp [pick,h,t]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_0 : bags 4 ([0,5,7,15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::0::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_1 : bags 4 ([5,7,15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::5::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_2 : bags 4 ([7,15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::7::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_3 : bags 4 ([15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::15::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_4 : bags 4 ([21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::21::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_5 : bags 4 ([25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::25::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (0::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_0_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (0::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_0 : bags 5 ([0,5,7,15,21,25,35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (0::v)) = false := by
  exact pick_step _ _ _ cell_0_0 (pick_step _ _ _ cell_0_1 (pick_step _ _ _ cell_0_2 (pick_step _ _ _ cell_0_3 (pick_step _ _ _ cell_0_4 (pick_step _ _ _ cell_0_5 (pick_step _ _ _ cell_0_6 (pick_step _ _ _ cell_0_7 (pick_step _ _ _ cell_0_8 (pick_step _ _ _ cell_0_9 (pick_step _ _ _ cell_0_10 (pick_step _ _ _ cell_0_11 (rfl))))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_1 : bags 4 ([5,7,15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::5::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_2 : bags 4 ([7,15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::7::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_3 : bags 4 ([15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::15::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_4 : bags 4 ([21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::21::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_5 : bags 4 ([25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::25::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (5::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_1_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (5::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_1 : bags 5 ([5,7,15,21,25,35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (5::v)) = false := by
  exact pick_step _ _ _ cell_1_1 (pick_step _ _ _ cell_1_2 (pick_step _ _ _ cell_1_3 (pick_step _ _ _ cell_1_4 (pick_step _ _ _ cell_1_5 (pick_step _ _ _ cell_1_6 (pick_step _ _ _ cell_1_7 (pick_step _ _ _ cell_1_8 (pick_step _ _ _ cell_1_9 (pick_step _ _ _ cell_1_10 (pick_step _ _ _ cell_1_11 (rfl)))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_2 : bags 4 ([7,15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::7::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_3 : bags 4 ([15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::15::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_4 : bags 4 ([21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::21::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_5 : bags 4 ([25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::25::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (7::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_2_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (7::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_2 : bags 5 ([7,15,21,25,35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (7::v)) = false := by
  exact pick_step _ _ _ cell_2_2 (pick_step _ _ _ cell_2_3 (pick_step _ _ _ cell_2_4 (pick_step _ _ _ cell_2_5 (pick_step _ _ _ cell_2_6 (pick_step _ _ _ cell_2_7 (pick_step _ _ _ cell_2_8 (pick_step _ _ _ cell_2_9 (pick_step _ _ _ cell_2_10 (pick_step _ _ _ cell_2_11 (rfl))))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_3 : bags 4 ([15,21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::15::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_4 : bags 4 ([21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::21::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_5 : bags 4 ([25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::25::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (15::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_3_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (15::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_3 : bags 5 ([15,21,25,35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (15::v)) = false := by
  exact pick_step _ _ _ cell_3_3 (pick_step _ _ _ cell_3_4 (pick_step _ _ _ cell_3_5 (pick_step _ _ _ cell_3_6 (pick_step _ _ _ cell_3_7 (pick_step _ _ _ cell_3_8 (pick_step _ _ _ cell_3_9 (pick_step _ _ _ cell_3_10 (pick_step _ _ _ cell_3_11 (rfl)))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_4 : bags 4 ([21,25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::21::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_5 : bags 4 ([25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::25::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (21::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_4_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (21::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_4 : bags 5 ([21,25,35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (21::v)) = false := by
  exact pick_step _ _ _ cell_4_4 (pick_step _ _ _ cell_4_5 (pick_step _ _ _ cell_4_6 (pick_step _ _ _ cell_4_7 (pick_step _ _ _ cell_4_8 (pick_step _ _ _ cell_4_9 (pick_step _ _ _ cell_4_10 (pick_step _ _ _ cell_4_11 (rfl))))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_5 : bags 4 ([25,35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (25::25::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (25::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (25::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (25::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (25::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (25::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_5_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (25::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_5 : bags 5 ([25,35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (25::v)) = false := by
  exact pick_step _ _ _ cell_5_5 (pick_step _ _ _ cell_5_6 (pick_step _ _ _ cell_5_7 (pick_step _ _ _ cell_5_8 (pick_step _ _ _ cell_5_9 (pick_step _ _ _ cell_5_10 (pick_step _ _ _ cell_5_11 (rfl)))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_6_6 : bags 4 ([35,45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (35::35::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_6_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (35::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_6_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (35::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_6_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (35::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_6_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (35::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_6_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (35::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_6 : bags 5 ([35,45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (35::v)) = false := by
  exact pick_step _ _ _ cell_6_6 (pick_step _ _ _ cell_6_7 (pick_step _ _ _ cell_6_8 (pick_step _ _ _ cell_6_9 (pick_step _ _ _ cell_6_10 (pick_step _ _ _ cell_6_11 (rfl))))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_7_7 : bags 4 ([45,49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (45::45::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_7_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (45::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_7_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (45::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_7_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (45::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_7_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (45::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_7 : bags 5 ([45,49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (45::v)) = false := by
  exact pick_step _ _ _ cell_7_7 (pick_step _ _ _ cell_7_8 (pick_step _ _ _ cell_7_9 (pick_step _ _ _ cell_7_10 (pick_step _ _ _ cell_7_11 (rfl)))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_8_8 : bags 4 ([49,55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (49::49::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_8_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (49::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_8_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (49::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_8_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (49::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_8 : bags 5 ([49,55,63,65] : List (ZMod 70)) (fun v => rookEnd (49::v)) = false := by
  exact pick_step _ _ _ cell_8_8 (pick_step _ _ _ cell_8_9 (pick_step _ _ _ cell_8_10 (pick_step _ _ _ cell_8_11 (rfl))))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_9_9 : bags 4 ([55,63,65] : List (ZMod 70))
    (fun vs => rookEnd (55::55::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_9_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (55::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_9_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (55::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_9 : bags 5 ([55,63,65] : List (ZMod 70)) (fun v => rookEnd (55::v)) = false := by
  exact pick_step _ _ _ cell_9_9 (pick_step _ _ _ cell_9_10 (pick_step _ _ _ cell_9_11 (rfl)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_10_10 : bags 4 ([63,65] : List (ZMod 70))
    (fun vs => rookEnd (63::63::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_10_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (63::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_10 : bags 5 ([63,65] : List (ZMod 70)) (fun v => rookEnd (63::v)) = false := by
  exact pick_step _ _ _ cell_10_10 (pick_step _ _ _ cell_10_11 (rfl))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem cell_11_11 : bags 4 ([65] : List (ZMod 70))
    (fun vs => rookEnd (65::65::vs)) = false := by decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem row_11 : bags 5 ([65] : List (ZMod 70)) (fun v => rookEnd (65::v)) = false := by
  exact pick_step _ _ _ cell_11_11 (rfl)

end Fonollosa420.Profile.RookCertificate

-- Fonollosa420RookCertificate

namespace Fonollosa420.Profile.RookCertificate
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem refute : rookTree = false := by
  let f := fun (x : ZMod 70) (ds : List (ZMod 70)) => bags 5 ds (fun v => rookEnd (x::v))
  change pick f [0,5,7,15,21,25,35,45,49,55,63,65] = false
  have step (x : ZMod 70) (xs : List (ZMod 70)) (h : f x (x::xs) = false)
      (t : pick f xs = false) : pick f (x::xs) = false := by simp [pick,h,t]
  exact step _ _ row_0 (step _ _ row_1 (step _ _ row_2 (step _ _ row_3 (step _ _ row_4 (step _ _ row_5 (step _ _ row_6 (step _ _ row_7 (step _ _ row_8 (step _ _ row_9 (step _ _ row_10 (step _ _ row_11 (rfl))))))))))))

end Fonollosa420.Profile.RookCertificate

-- Fonollosa420HostReduction

open Finset
namespace Fonollosa420
abbrev Host420 := OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H3

/-- The single remaining gcd class, put in its least normalized triple. -/
def Remaining := ∀ (B : Finset V), Bad B →
  (B.filter fun x => x.val%2=0).card ≤ 4 → (3:V) ∈ B →
  ∀ t ∈ B, t.val ∈ Three.labels → Three.π3 t ≠ 0 →
    (∀ w, Three.Presents B w → t.val ≤ w.val) → False

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem reduction (closed : Remaining) : Host420 := by
  intro A h9 h0 hgen hnon
  apply full_fibre
  by_contra hn
  obtain ⟨T,hT,hs,g,hg,hgT,least⟩ := exists_normalized_bad_global_min ⟨h9,h0,hgen,hnon,hn⟩
  by_cases he : 5 ≤ g
  · exact Bool.noConfusion ((Profile.rookTree_of_bad hT he least hs).symm.trans Profile.RookCertificate.refute)
  have eq3 : g = 3 := by simp only [mem_insert,mem_singleton] at hg; omega
  subst g
  obtain ⟨B,hB,minor,h3,t,ht,ht3,hmin⟩ := Three.least_triangle hT hs hgT
  exact closed B hB minor h3 t ht (Three.in_labels hB h3 ht ht3 hmin) ht3 hmin

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bad_impossible (host : Host420) {A : Finset V} (bad : Bad A) : False := by
  obtain ⟨a,ha,d,hd,hdiv,r,hr,too⟩ := host A bad.1 bad.2.1 bad.2.2.1 bad.2.2.2.1
  letI : NeZero d := ⟨hd.ne'⟩
  let f := ZMod.castHom hdiv (ZMod d)
  have cap := Profile.admissible hdiv bad ha (A.erase a).nodup_toList
    (by simp : (A.erase a).toList.toFinset ⊆ A.erase a) (r : ZMod d)
  rw [Profile.ways_eq_slice _ _ (A.erase a).nodup_toList,Finset.toList_toFinset] at cap
  have same (S : Finset V) : f (centered a S) = (r : ZMod d) ↔ (centered a S).val%d = r := by
    rw [← (ZMod.val_injective d).eq_iff,ZMod.val_natCast_of_lt hr]
    rw [show f (centered a S) = ((centered a S).val : ZMod d) from by
      dsimp only [f]; rw [ZMod.castHom_apply,← ZMod.natCast_val],ZMod.val_natCast]
  change ((A.erase a).powerset.filter (fun S => f (centered a S) = (r : ZMod d))).card ≤ 420/d at cap
  simp only [same] at cap
  exact (not_lt_of_ge cap) too

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem host_iff_remaining : Host420 ↔ Remaining :=
  ⟨fun h _ bad _ _ _ _ _ _ _ => bad_impossible h bad,reduction⟩

end Fonollosa420

/-! Signed subset masks adapted from @jacklarmer’s modulus-330 proof, Apache-2.0,
https://github.com/lefttosolve2/open-math-agents/pull/245925. -/
-- BitSupport
section
namespace Fonollosa420.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 420) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centered a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centered a S = centered a T → S = T

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rotate_at (m : BitVec 420) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 420 - d.val + z.val < 420 by omega)]
  · simp [h, z.val_lt, ZMod.val_sub (le_of_not_gt h)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem split_subset {X S : Finset V} {x : V} (hS : S ⊆ insert x X) :
    S ⊆ X ∨ ∃ T ⊆ X, S = insert x T := by
  have h := mem_powerset.mpr hS
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨T, ht, hT⟩
  · exact Or.inl (mem_powerset.mp h)
  · exact Or.inr ⟨T, mem_powerset.mp ht, hT.symm⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem centered_insert {a x : V} {S X : Finset V} (hx : x ∉ X) (hS : S ⊆ X) :
    centered a (insert x S) = (x-a) + centered a S := by
  have hxS : x ∉ S := fun h => hx (hS h)
  exact sum_insert hxS

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracks_empty (a : V) : Tracks (1#420) a ∅ := by
  intro z
  simp [centered]
  exact eq_comm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracks_insert {m : BitVec 420} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    Tracks (m ||| m.rotateLeft (x-a).val) a (insert x X) := by
  intro z
  rw [BitVec.getLsbD_or, Bool.or_eq_true, rotate_at, hm, hm]
  constructor
  · rintro (⟨S, hS, hs⟩ | ⟨S, hS, hs⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), hs⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, ?_⟩
      rw [centered_insert hx hS, hs]
      abel
  · rintro ⟨S, hS, hs⟩
    rcases split_subset hS with hin | ⟨T, hT, rfl⟩
    · exact Or.inl ⟨S, hin, hs⟩
    · rw [centered_insert hx hT] at hs
      exact Or.inr ⟨T, hT, by rw [← hs]; abel⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem and_eq_zero_iff (m n : BitVec 420) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 420 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unique_insert_iff {m : BitVec 420} {a x : V} {X : Finset V}
    (hm : Tracks m a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔
      UniqueSums a X ∧ m &&& m.rotateLeft (x-a).val = 0 := by
  rw [and_eq_zero_iff]
  have hmask : ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centered a S = z := hm
  simp only [rotate_at, hmask]
  constructor
  · intro hi
    refine ⟨fun _ _ hS hT => hi (hS.trans (subset_insert _ _))
      (hT.trans (subset_insert _ _)), ?_⟩
    rintro z ⟨⟨S, hS, hs⟩, ⟨T, hT, ht⟩⟩
    have he : centered a S = centered a (insert x T) := by
      rw [centered_insert hx hT, hs, ht]; abel
    have eqs := hi (hS.trans (subset_insert _ _)) (insert_subset_insert x hT) he
    exact hx (hS (eqs ▸ mem_insert_self x T))
  · rintro ⟨hi, hdis⟩ S T hS hT he
    have cross {P Q : Finset V} (hP : P ⊆ X) (hQ : Q ⊆ X)
        (eqs : centered a P = centered a (insert x Q)) : False := by
      apply hdis (centered a P)
      refine ⟨⟨P, hP, rfl⟩, ⟨Q, hQ, ?_⟩⟩
      rw [eqs, centered_insert hx hQ]; abel
    rcases split_subset hS with hs | ⟨P, hP, rfl⟩ <;>
      rcases split_subset hT with ht | ⟨Q, hQ, rfl⟩
    · exact hi hs ht he
    · exact (cross hs hQ he).elim
    · exact (cross ht hP he.symm).elim
    · rw [centered_insert hx hP, centered_insert hx hQ] at he
      rw [hi hP hQ (add_left_cancel he)]

/-- Rotation and support update used by the integer-mask search. -/
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^420 - 1)) ||| (s >>> (420-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^420 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centered a S = z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem tracks_toNat_iff (m : BitVec 420) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rot_toNat (m : BitVec 420) (d : ℕ) (hd : d < 420) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#420) a ∅).mpr (tracks_empty a)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracksNat_insert {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    TracksNat (extendMask s (x-a).val) a (insert x X) := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  have hu := (tracks_toNat_iff _ _ _).mpr (tracks_insert hm hx)
  simpa only [BitVec.toNat_or, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT,
    extendMask] using hu

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unique_insert_nat_iff {s : ℕ} {a x : V} {X : Finset V}
    (hs : TracksNat s a X) (hx : x ∉ X) :
    UniqueSums a (insert x X) ↔ UniqueSums a X ∧ s &&& rot s (x-a).val = 0 := by
  let m := BitVec.ofNatLT s hs.1
  have hm : Tracks m a X := hs.2
  rw [unique_insert_iff hm hx]
  apply and_congr_right
  intro _
  rw [← BitVec.toNat_inj]
  simp only [BitVec.toNat_and, ← rot_toNat _ _ (x-a).val_lt, m, BitVec.toNat_ofNatLT]
  rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unique_of_no_collision {A X : Finset V} {a : V}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : X ⊆ A.erase a) : UniqueSums a X := by
  intro S T hS hT he
  by_contra hne
  exact hn ⟨a, ha, S, hS.trans hX, T, hT.trans hX, hne, he⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem no_overlap_of_no_collision {A X : Finset V} {a x : V} {s : ℕ}
    (hn : ¬ Collision A) (ha : a ∈ A) (hX : insert x X ⊆ A.erase a)
    (hs : TracksNat s a X) (hx : x ∉ X) : s &&& rot s (x-a).val = 0 :=
  ((unique_insert_nat_iff hs hx).mp (unique_of_no_collision hn ha hX)).2


end Fonollosa420.Bits
end

-- DifferenceSupport
section
namespace Fonollosa420.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centered a S - centered a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^420 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem testBit_rot (m : ℕ) (hm : m < 2^420) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rot_lt (m : ℕ) (hm : m < 2^420) (d : V) : rot m d.val < 2^420 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^420
  rw [rot_toNat v d.val d.val_lt]
  exact BitVec.isLt _

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem from_insert {a x : V} {X S : Finset V} (hx : x ∉ X)
    (hs : S ⊆ insert x X) : ∃ U ⊆ X,
      centered a S = centered a U ∨ centered a S = (x-a) + centered a U := by
  have h := mem_powerset.mpr hs
  rw [powerset_insert, mem_union, mem_image] at h
  rcases h with h | ⟨U, hu, rfl⟩
  · exact ⟨S, mem_powerset.mp h, Or.inl rfl⟩
  · have sub := mem_powerset.mp hu
    exact ⟨U, sub, Or.inr (sum_insert (fun h => hx (sub h)))⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem difference_insert {a x z : V} {X : Finset V} (hx : x ∉ X) :
    Difference a (insert x X) z ↔
      (Difference a X z ∨ Difference a X (z-(x-a))) ∨ Difference a X (z-(a-x)) := by
  constructor
  · rintro ⟨S, hS, T, hT, he⟩
    obtain ⟨U, hU, hsu⟩ := from_insert (a := a) hx hS
    obtain ⟨W, hW, htw⟩ := from_insert (a := a) hx hT
    rcases hsu with hs | hs <;> rcases htw with ht | ht
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]⟩)
    · exact Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩
    · exact Or.inl (Or.inr ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
    · exact Or.inl (Or.inl ⟨U, hU, W, hW, by rw [← he, hs, ht]; abel⟩)
  · have hi (S : Finset V) (hS : S ⊆ X) :
        centered a (insert x S) = (x-a) + centered a S :=
      sum_insert (fun h => hx (hS h))
    rintro ((⟨S, hS, T, hT, he⟩ | ⟨S, hS, T, hT, he⟩) | ⟨S, hS, T, hT, he⟩)
    · exact ⟨S, hS.trans (subset_insert _ _), T, hT.trans (subset_insert _ _), he⟩
    · refine ⟨insert x S, insert_subset_insert _ hS, T, hT.trans (subset_insert _ _), ?_⟩
      rw [hi S hS]
      linear_combination he
    · refine ⟨S, hS.trans (subset_insert _ _), insert x T, insert_subset_insert _ hT, ?_⟩
      rw [hi T hT]
      linear_combination he

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracksD_empty (a : V) : TracksD 1 a ∅ := by
  refine ⟨by decide, ?_⟩
  intro z
  simpa [Difference, centered] using (tracksNat_empty a).2 z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracksD_insert {m : ℕ} {a x : V} {X : Finset V}
    (hm : TracksD m a X) (hx : x ∉ X) :
    TracksD (m ||| rot m (x-a).val ||| rot m (a-x).val) a (insert x X) := by
  refine ⟨Nat.or_lt_two_pow (Nat.or_lt_two_pow hm.1 (rot_lt m hm.1 _)) (rot_lt m hm.1 _), ?_⟩
  intro z
  simp only [Nat.testBit_or, Bool.or_eq_true, testBit_rot _ hm.1, hm.2]
  exact (difference_insert hx).symm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem differenceBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    m.testBit (b-a).val = false := by
  apply Bool.eq_false_iff.mpr
  intro h
  obtain ⟨S, hS, T, hT, he⟩ := (hm.2 _).mp h
  have eqs : centered a S = centered a (insert b T) := by
    have hi : centered a (insert b T) = (b-a) + centered a T :=
      sum_insert (fun h => hb (hT h))
    rw [hi]
    linear_combination he
  have sets := unique_of_no_collision hn ha hX
    (hS.trans (subset_insert _ _)) (insert_subset_insert _ hT) eqs
  exact hb (hS (sets ▸ mem_insert_self b T))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Test the globally indexed candidate bit removed by the rotated difference mask. -/
theorem candidateBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    (rot m a.val).testBit b.val = false := by
  rw [testBit_rot m hm.1]
  exact differenceBit_false hn ha hX hm hb


end Fonollosa420.Differences
end

namespace Fonollosa420.Search
open Finset Differences Bits

abbrev Row := V × ℕ
abbrev Rows := List Row

def keys (rows : Rows) := rows.map Prod.fst
def seen (rows : Rows) := (keys rows).toFinset

def insertMask (m : ℕ) (a x : V) :=
  m ||| rot m (x-a).val ||| rot m (a-x).val

def fresh (a : V) : List V → Option ℕ
  | [] => some 1
  | x :: xs => do
      let m ← fresh a xs
      if m.testBit (x-a).val then none else some (insertMask m a x)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fresh_ok {A : Finset V} (hn : ¬ Collision A) {a : V} (ha : a ∈ A)
    {xs : List V} (hnd : xs.Nodup) (hsub : xs.toFinset ⊆ A.erase a) :
    ∃ m, fresh a xs = some m ∧ TracksD m a xs.toFinset := by
  induction xs with
  | nil => exact ⟨1, rfl, tracksD_empty a⟩
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    rw [List.toFinset_cons] at hsub ⊢
    have hx : x ∉ xs.toFinset := by simpa using hnd.1
    obtain ⟨m,hm,hs⟩ := ih hnd.2 ((Finset.subset_insert _ _).trans hsub)
    have hb := differenceBit_false hn ha hsub hs hx
    exact ⟨_,by simp [fresh,hm,hb,insertMask],tracksD_insert hs hx⟩

structure Good (A : Finset V) (rs : Rows) : Prop where
  nodup : (keys rs).Nodup
  subset : seen rs ⊆ A
  tracks : ∀ r ∈ rs, TracksD r.2 r.1 ((seen rs).erase r.1)

def advance (rs : Rows) (x : V) : Option Rows := do
  let m ← fresh x (keys rs)
  return (x,m) :: rs.map (fun r => (r.1, insertMask r.2 r.1 x))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem advance_ok {A : Finset V} (hn : ¬ Collision A) {rs : Rows}
    (gr : Good A rs) {x : V} (hx : x ∈ A) (hnew : x ∉ seen rs) :
    ∃ out, advance rs x = some out ∧ Good A out ∧ seen out = insert x (seen rs) := by
  have hsub : seen rs ⊆ A.erase x := by
    intro y hy
    exact Finset.mem_erase.mpr ⟨fun h => hnew (h ▸ hy),gr.subset hy⟩
  obtain ⟨m, hm, hmask⟩ := fresh_ok hn hx gr.nodup hsub
  let upd := fun (r : Row) => (r.1, insertMask r.2 r.1 x)
  let out := (x,m) :: rs.map upd
  have key : keys out = x :: keys rs := by simp [out,keys,List.map_map,upd,Function.comp_def]
  have se : seen out = insert x (seen rs) := by simp [seen,key]
  refine ⟨out,by simp [advance,hm,out,upd],⟨?_,?_,?_⟩,se⟩
  · rw [key,List.nodup_cons]
    exact ⟨fun hy => hnew (List.mem_toFinset.mpr hy),gr.nodup⟩
  · rw [se]
    exact Finset.insert_subset hx gr.subset
  · intro r hr
    change r ∈ (x,m) :: rs.map upd at hr
    rcases List.mem_cons.mp hr with hr | hr
    · subst r
      rw [se,Finset.erase_insert hnew]
      exact hmask
    · obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hr
      have hqm : q.1 ∈ seen rs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩)
      have hne : q.1 ≠ x := fun he => hnew (he ▸ hqm)
      rw [se]
      change TracksD _ q.1 ((insert x (seen rs)).erase q.1)
      rw [Finset.erase_insert_of_ne hne.symm]
      exact tracksD_insert (gr.tracks q hq) (fun he => hnew (Finset.mem_of_mem_erase he))

def forbidden : Rows → ℕ
  | [] => 0
  | r :: rest => rot r.2 r.1.val ||| forbidden rest

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem forbidden_false {A : Finset V} {rs : Rows} (hn : ¬ Collision A) (gr : Good A rs)
    {x : V} (hx : x ∈ A) (hnew : x ∉ seen rs) : (forbidden rs).testBit x.val = false := by
  have each (r : Row) (hr : r ∈ rs) : (rot r.2 r.1.val).testBit x.val = false := by
    have hrmem : r.1 ∈ seen rs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
    apply candidateBit_false hn (gr.subset hrmem) _ (gr.tracks r hr)
    · exact fun ha => hnew (Finset.mem_of_mem_erase ha)
    · apply Finset.insert_subset
      · exact Finset.mem_erase.mpr ⟨fun he => hnew (he ▸ hrmem),hx⟩
      · exact Finset.erase_subset_erase _ gr.subset
  clear hn gr hx hnew
  induction rs with
  | nil => simp [forbidden]
  | cons r rs ih =>
    simp [forbidden, Nat.testBit_or, each r (.head _),
      ih (fun y hy => each y (.tail _ hy))]

end Fonollosa420.Search

namespace Fonollosa420.Packed
open Search Bits Differences

def full := 2^420-1
def pairs : ℕ → ℕ
  | 3 => 1352163832554857198052880598843924981797663784415459923973342337419276231189566477669767784239799045284569049013672879668451324
  | 5 => 1008414708289958232451474961106933402093328513807416478720773883005461296506496893904580638420929299142701428601608654917326324
  | 7 => 923799463589497646342981700396544159611586895387822953665558718929063706668408603350981534878619142984326745442841302169671124
  | 15 => 902645672588204881361292970677481979781304684958134825565686329256967778302546764481025081292398027737525469720150161550071124
  | 21 => 902563040592029143242999976465016711166330537819463934455671226904008976091934161984731961741645667750574974982074551317648724
  | 35 => 902561749467090099495137325658701556174208283190799670904995253229098508339536022534165134896654521892239469670631999878288724
  | 105 => 902561749388286087102348367234143475973921055580640135824958286984903374817634069565719180370642944764215816509534670605866324
  | _ => 0

def clearLow (p : ℕ) := p &&& (p-1)
def enough : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, p => p != 0 && enough n (clearLow p)


end Fonollosa420.Packed

namespace Fonollosa420.Packed
open Finset

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pred_bit {p i j : ℕ} (hi : p.testBit i = true) (hij : i < j) :
    (p-1).testBit j = p.testBit j := by
  have hp : 0 < p % 2^j := by
    by_contra! h
    have hbit : (p % 2^j).testBit i = true := by simp [Nat.testBit_mod_two_pow,hij,hi]
    rw [show p % 2^j = 0 by omega] at hbit
    simp at hbit
  have hlt : p % 2^j - 1 < 2^j := by have := Nat.mod_lt p (Nat.two_pow_pos j); omega
  have decomp : p-1 = p % 2^j - 1 + 2^j * (p / 2^j) := by
    have := Nat.mod_add_div p (2^j)
    omega
  have div : (p-1)/2^j = p/2^j := by
    rw [decomp,Nat.add_mul_div_left _ _ (Nat.two_pow_pos j),Nat.div_eq_of_lt hlt, Nat.zero_add]
  simp only [Nat.testBit_eq_decide_div_mod_eq,div]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem enough_of_bits {n p : ℕ} (T : Finset ℕ) (hsize : n ≤ T.card)
    (h : ∀ i ∈ T,p.testBit i=true) : enough n p=true := by
  induction n generalizing T p with
  | zero => rfl
  | succ n ih =>
    have hne : T.Nonempty := Finset.card_pos.mp (by omega)
    let low := T.min' hne
    have hl : low ∈ T := T.min'_mem hne
    have hp : p ≠ 0 := by intro hp; simpa [hp] using h low hl
    simp only [enough,Bool.and_eq_true,bne_iff_ne]
    refine ⟨hp,ih (T.erase low) (by rw [Finset.card_erase_of_mem hl]; omega) ?_⟩
    intro i hi
    obtain ⟨hne',him⟩ := Finset.mem_erase.mp hi
    have hlt : low < i := lt_of_le_of_ne (T.min'_le i him) hne'.symm
    simp [clearLow,Nat.testBit_and,h i him,pred_bit (h low hl) hlt]


end Fonollosa420.Packed

namespace Fonollosa420.Hashed
open Finset Packed

/-- Indices of singleton masks modulo 421, where 2 has multiplicative order 420. -/
def indices : ℕ := 1646098695562069419089820430475328862492724217043893620408617872010212838006074183866719426856077874993382442455208108616454315881293632208595747827040696334578868570988738994334908492304791121186594785343121409029199537120178427398473186635318009476101999385351210368919023992259092077983754226705022266603610700520618483972905553345150578334789471466677541754080818757809883942420633392149438290574179760601677651685032287117642379935710178679292020893822703816384456993291651772508196020623666290385083878362220763166670432924718660763537704805831300976459570424532502844238115808623029005827871823450993873633219011122766564761491009360078653002919112741672944141217583624362886818715789185629375469628145261447997209042780607460446194505393691882168035527103513677071504138912750234359719091789079320904667360398465453334301538006940185547943936121629145075991792478621231865454106403773953890935660930235249414420682620882610802855068426116981739656389007875887130682051740905348051004895031914911081324233396769186105164782409899932387415454587889967527579347807325500972293969845334013340397675151533657257625977413820120181476950016

def index (p : ℕ) := (indices >>> (9*((p ^^^ clearLow p)%421))) &&& 511

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleton_index : ∀ i : Fin 420, (indices >>> (9*(2^i.val%421))) &&& 511 = i.val := by decide +kernel

/-- If a lookup fails or the iteration budget expires, the search reports a
possible solution. A negative certificate therefore covers every marked bit. -/
def choose (f : V → ℕ → Bool) (need : ℕ) : ℕ → ℕ → Bool
  | 0,p => enough (need+1) p
  | fuel+1,p =>
    if !enough (need+1) p then false else
    let i := index p
    if !(i<420 && p.testBit i) then true else
    let rest := p ^^^ (1 <<< i)
    f (i : V) rest || choose f need fuel rest

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_ok (f : V → ℕ → Bool) (need fuel p : ℕ) (T : Finset V)
    (sz : T.card = need+1) (bits : ∀ t ∈ T, p.testBit t.val = true)
    (take : ∀ x ∈ T, ∀ q, (∀ t ∈ T.erase x, q.testBit t.val = true) → f x q = true) :
    choose f need fuel p = true := by
  have en (q : ℕ) (all : ∀ t ∈ T,q.testBit t.val = true) : enough (need+1) q = true := by
    apply enough_of_bits (T.image ZMod.val)
    · rw [card_image_of_injective _ (ZMod.val_injective 420),sz]
    · intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      exact all x hx
  induction fuel generalizing p with
  | zero => exact en p bits
  | succ k ih =>
    let i := index p
    simp only [choose,en p bits,Bool.not_true,Bool.false_eq_true,if_false]
    change (if !(decide (i < 420) && p.testBit i) then true else _) = true
    split
    · rfl
    · rename_i guard
      have hi : i < 420 := by by_contra h; simp [h] at guard
      have cast : (i : V).val = i := ZMod.val_natCast_of_lt hi
      let q := p ^^^ (1 <<< i)
      have keep (t : V) (ht : t ∈ T) (hne : t ≠ (i : V)) : q.testBit t.val = true := by
        have neq : t.val ≠ i := fun e => hne (ZMod.val_injective 420 (e.trans cast.symm))
        simp [q,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,neq,Ne.symm neq,bits t ht]
      simp only [Bool.or_eq_true]
      by_cases hy : (i : V) ∈ T
      · exact Or.inl (take _ hy q (fun t ht => keep t (mem_erase.mp ht).2 (mem_erase.mp ht).1))
      · exact Or.inr (ih q (fun t ht => keep t ht (fun e => hy (e ▸ ht))))

end Fonollosa420.Hashed

namespace Fonollosa420.Hashed
open Finset Packed Search Bits Differences

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem paired {A : Finset V} (h : Bad A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (neq : y ≠ x) :
    (rot (pairs 3) x.val).testBit y.val = true := by
  rw [testBit_rot _ (by decide)]
  have full_table : ∀ z : V, z ≠ 0 → z.val.gcd 420 ≠ 1 → (pairs 3).testBit z.val = true := by decide +kernel
  apply full_table _ (sub_ne_zero.mpr neq)
  intro eq
  exact h.2.2.2.1 x hx y hy (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (y-x).val 420).2 eq)


end Fonollosa420.Hashed

namespace Fonollosa420.FixedCentres
open Finset Search Bits Differences Packed

/-- Each set bit comes from a signed subset difference at one already selected
centre, translated by a prescribed multiple of that centre. -/
def Bound (rs : Rows) (j : V) (m : ℕ) : Prop :=
  m < 2^420 ∧ ∀ z : V, m.testBit z.val = true →
    ∃ r ∈ rs, r.2.testBit (z-j*r.1).val = true

def bundle (j : V) : Rows → ℕ
  | [] => 0
  | r::rs => rot r.2 (j*r.1).val ||| bundle j rs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bundle_bound {rs : Rows} (ub : ∀ r ∈ rs, r.2 < 2^420) (j : V) :
    Bound rs j (bundle j rs) := by
  induction rs with
  | nil => simp [Bound,bundle]
  | cons r rs ih =>
    have hu := ub r (List.mem_cons_self ..)
    have tail := ih (fun q hq => ub q (List.mem_cons_of_mem _ hq))
    constructor
    · exact Nat.or_lt_two_pow (rot_lt r.2 hu _) tail.1
    · intro z hit
      simp only [bundle,Nat.testBit_or,Bool.or_eq_true,testBit_rot _ hu] at hit
      rcases hit with hit|hit
      · exact ⟨r,List.mem_cons_self ..,hit⟩
      · obtain ⟨q,hq,ok⟩ := tail.2 z hit
        exact ⟨q,List.mem_cons_of_mem _ hq,ok⟩

def add (x : V) (low same high : ℕ) : ℕ :=
  same ||| rot low x.val ||| rot high (-x).val

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem grow_bound {A : Finset V} {rs out : Rows} {x j : V} {l s h : ℕ}
    (go : Good A rs) (eq : advance rs x = some out)
    (lo : Bound rs (j-1) l) (mid : Bound rs j s) (hi : Bound rs (j+1) h) :
    Bound out j (add x l s h) := by
  have upd (r : Row) (hr : r ∈ rs) : (r.1,insertMask r.2 r.1 x) ∈ out := by
    unfold advance at eq
    cases e : fresh x (keys rs) with
    | none => simp [e] at eq
    | some v =>
      simp [e] at eq
      rw [← eq]
      exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨r,hr,rfl⟩)
  constructor
  · exact Nat.or_lt_two_pow (Nat.or_lt_two_pow mid.1 (rot_lt l lo.1 _)) (rot_lt h hi.1 _)
  · intro z hit
    simp only [add,Nat.testBit_or,Bool.or_eq_true,testBit_rot _ lo.1,testBit_rot _ hi.1] at hit
    rcases hit with (hit|hit)|hit
    · obtain ⟨r,hr,b⟩ := mid.2 z hit
      refine ⟨_,upd r hr,?_⟩
      simp [insertMask,Nat.testBit_or,b]
    · obtain ⟨r,hr,b⟩ := lo.2 (z-x) hit
      refine ⟨_,upd r hr,?_⟩
      have ub := (go.tracks r hr).1
      simp only [Prod.snd,Prod.fst,insertMask,Nat.testBit_or,Bool.or_eq_true,testBit_rot _ ub]
      exact Or.inl (Or.inr (by convert b using 2 <;> ring))
    · obtain ⟨r,hr,b⟩ := hi.2 (z- -x) hit
      refine ⟨_,upd r hr,?_⟩
      have ub := (go.tracks r hr).1
      simp only [Prod.snd,Prod.fst,insertMask,Nat.testBit_or,Bool.or_eq_true,testBit_rot _ ub]
      exact Or.inr (by convert b using 2 <;> ring)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem clear {A : Finset V} (h : Bad A) {rs : Rows} (go : Good A rs) {m : ℕ}
    (bound : Bound rs 1 m) {y : V} (hy : y ∈ A) (outside : y ∉ seen rs) :
    m.testBit y.val = false := by
  apply Bool.eq_false_iff.mpr
  intro hit
  obtain ⟨r,hr,b⟩ := bound.2 y hit
  rw [one_mul] at b
  have ha : r.1 ∈ seen rs := List.mem_toFinset.mpr (List.mem_map.mpr ⟨r,hr,rfl⟩)
  have sub : insert y ((seen rs).erase r.1) ⊆ A.erase r.1 := by
    refine insert_subset (mem_erase.mpr ⟨fun e => outside (e ▸ ha),hy⟩) (erase_subset_erase _ go.subset)
  have f := differenceBit_false h.2.2.2.2 (go.subset ha) sub (go.tracks r hr)
    (fun e => outside (mem_of_mem_erase e))
  exact Bool.noConfusion (f.symm.trans b)

end Fonollosa420.FixedCentres

namespace Fonollosa420.FixedCentres
open Finset Search Packed Hashed

def oddMask : ℕ := ((2^420-1)/3) <<< 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem odd_bit : ∀ y : V, oddMask.testBit y.val = decide (y.val%2 = 1) := by decide +kernel

def oddPart (T : Finset V) := T.filter (fun x => x.val%2=1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem enough_mask {p n : ℕ} {T : Finset V} (sz : n ≤ T.card) (bits : ∀ y ∈ T, p.testBit y.val = true) :
    enough n p = true := by
  apply enough_of_bits (T.image ZMod.val)
  · simpa only [card_image_of_injective _ (ZMod.val_injective 420)] using sz
  · intro i hi
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
    exact bits v hv

def cap (k r p : ℕ) := enough k p && enough r (p &&& oddMask)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cap_ok {k r p : ℕ} {T : Finset V} (sz : k ≤ T.card) (sr : r ≤ (oddPart T).card)
    (bits : ∀ y ∈ T, p.testBit y.val = true) : cap k r p = true := by
  have o := enough_mask (p:=p &&& oddMask) sr (fun y hy => by
    obtain ⟨h1,h2⟩ := mem_filter.mp hy
    simp only [Nat.testBit_and, bits _ h1,odd_bit,h2,decide_true,Bool.and_self])
  simp only [cap,enough_mask sz bits,o,Bool.and_self]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem visit_many (f : V → ℕ → Bool) (need fuel p : ℕ) (T : Finset V)
    (sz : need+1 ≤ T.card) (bits : ∀ t ∈ T,p.testBit t.val = true)
    (take : ∀ x ∈ T, ∀ q, (∀ t ∈ T.erase x,q.testBit t.val=true) → f x q=true) :
    choose f need fuel p = true := by
  induction fuel generalizing p with
  | zero => exact enough_mask sz bits
  | succ k ih =>
    let i := index p
    simp only [Hashed.choose,enough_mask sz bits,Bool.not_true,Bool.false_eq_true,if_false]
    change (if !(decide (i < 420) && p.testBit i) then true else _) = true
    split
    · rfl
    · rename_i guard
      have hi : i < 420 := by by_contra h; simp [h] at guard
      have cast : (i : V).val = i := ZMod.val_natCast_of_lt hi
      let q := p ^^^ (1 <<< i)
      have keep (t : V) (ht : t ∈ T) (hne : t ≠ (i : V)) : q.testBit t.val = true := by
        have neq : t.val ≠ i := fun e => hne (ZMod.val_injective 420 (e.trans cast.symm))
        simp [q,Nat.testBit_xor,Nat.one_shiftLeft,Ne.symm neq,bits t ht]
      simp only [Bool.or_eq_true]
      by_cases hy : (i : V) ∈ T
      · exact Or.inl (take _ hy q (fun t ht => keep t (mem_erase.mp ht).2 (mem_erase.mp ht).1))
      · exact Or.inr (ih q (fun t ht => keep t ht (fun e => hy (e ▸ ht))))

def select (k r p : ℕ) (f : V → ℕ → Bool) :=
  if r=0 then choose f k 420 p else
    let idle := p &&& (full ^^^ oddMask)
    choose (fun x q => f x (q ||| idle)) (r-1) 420 (p &&& oddMask)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem select_ok (k r p : ℕ) {T : Finset V} (sz : T.card = k+1) (sr : r ≤ (oddPart T).card)
    (bits : ∀ t ∈ T,p.testBit t.val=true) (f : V → ℕ → Bool)
    (take : ∀ x ∈ T, ∀ q, (∀ t ∈ T.erase x,q.testBit t.val=true) →
      r-1 ≤ (oddPart (T.erase x)).card → f x q=true) : select k r p f = true := by
  have sub (x : V) : (oddPart T).erase x = oddPart (T.erase x) := by ext y; simp [oddPart,and_assoc]
  have rest (x : V) : r-1 ≤ (oddPart (T.erase x)).card := by
    rw [← sub]; exact (Nat.sub_le_sub_right sr 1).trans (Finset.pred_card_le_card_erase)
  unfold select
  split
  · exact choose_ok f k 420 p T sz bits (fun x hx q hq => take x hx q hq (rest x))
  · rename_i hr
    apply visit_many _ _ _ _ (oddPart T) (by omega)
    · intro t ht
      obtain ⟨h1,h2⟩ := mem_filter.mp ht
      simp [Nat.testBit_and,bits t h1,odd_bit,h2]
    · intro x hx q hq
      apply take x (mem_filter.mp hx).1 _ _ (rest x)
      intro t ht
      obtain ⟨ne,mem⟩ := mem_erase.mp ht
      by_cases hop : t.val%2=1
      · have tt := hq t (mem_erase.mpr ⟨ne,mem_filter.mpr ⟨mem,hop⟩⟩)
        simp [Nat.testBit_or,tt]
      · have fy : full.testBit t.val = true := (Nat.testBit_two_pow_sub_one 420 t.val).trans (decide_eq_true t.val_lt)
        simp [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,bits t mem,fy,odd_bit,hop]

end Fonollosa420.FixedCentres

namespace Fonollosa420.Bands
open FixedCentres Packed Search Bits

/-- Two identical copies of a 420-bit circular row occupy one 840-bit lane. -/
def laneMask : ℕ → ℕ
  | 0 => 0
  | n+1 => full ||| (laneMask n <<< 840)

def doubleLow (v : ℕ) := v ||| (v <<< 420)

def pack (q : V → ℕ) : ℕ → V → ℕ
  | 0,_ => 0
  | n+1,j => doubleLow (q j) ||| (pack q n (j+1) <<< 840)

def shifted (w x n : ℕ) :=
  let lo := ((w >>> 840) ||| (w >>> (420-x)) ||| (w >>> (1680+x))) &&& laneMask n
  doubleLow lo

def badPair (w x k : ℕ) :=
  (w >>> (840*k+(420-x))) ||| (w >>> (840*(k+2)+x))

def neighbourWord := doubleLow (pairs 3)
def nextPool (p w x k : ℕ) :=
  p &&& (neighbourWord >>> (420-x)) &&& (full ^^^ badPair w x k)

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | 1,r,p,_ => cap 1 r p
  | k+2,r,p,w =>
    select (k+1) r p (fun x post =>
      let avail := nextPool post w x.val k
      if !cap (k+1) (r-1) avail then false else
        run (k+1) (r-1) avail (shifted w x.val (2*k+1)))

def start (k r p : ℕ) (rs : Rows) :=
  run k r p (pack (fun j => bundle j rs) (2*k-1) (2-(k:V)))

end Fonollosa420.Bands

namespace Fonollosa420.Bands
open Packed FixedCentres Search Bits Differences

def Rep (n : ℕ) (b : V) (q : V → ℕ) (w : ℕ) : Prop :=
  ∀ i, i<n → ∀ t, t<840 → w.testBit (840*i+t) = (q (b+(i:V))).testBit (t%420)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem small (m a : ℕ) (hm : m < 2^420) (ha : 420 ≤ a) : m.testBit a = false :=
  Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) ha))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem doubled_read {m t : ℕ} (hm : m < 2^420) (ht : t<840) :
    (doubleLow m).testBit t = m.testBit (t%420) := by
  simp only [doubleLow,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : t < 420
  · simp [Nat.mod_eq_of_lt h,show ¬420≤t by omega]
  · have he : t%420 = t-420 := by omega
    simp [he,show 420≤t by omega,small m t hm (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubled_size {m : ℕ} (hm : m < 2^420) : doubleLow m < 2^840 := by
  have h1 := hm.trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show 420≤840 by decide))
  exact Nat.or_lt_two_pow h1 (by rw [Nat.shiftLeft_eq,show (2:ℕ)^840 = 2^420 * 2^420 from pow_add 2 420 420]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem pack_rep (q : V → ℕ) (bound : ∀ j, q j < 2^420) (n : ℕ) (b : V) : Rep n b q (pack q n b) := by
  induction n generalizing b with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi t ht
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_zero,add_zero,pack,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp [show ¬840 ≤ t by omega,doubled_read (bound b) ht]
    | succ i =>
      have ha : 840 ≤ 840*(i+1)+t := by omega
      have vanish : (doubleLow (q b)).testBit (840*(i+1)+t) = false :=
        Nat.testBit_lt_two_pow ((doubled_size (bound b)).trans_le (Nat.pow_le_pow_right (by decide) ha))
      rw [pack,Nat.testBit_or,vanish,Nat.testBit_shiftLeft]
      have off : 840*(i+1)+t-840 = 840*i+t := by omega
      simp only [ha,decide_true,Bool.true_and,Bool.false_or,off,ih (b+1) i (by omega) t ht]
      have key : b + 1 + (i:V) = b + ((i+1:ℕ):V) := by push_cast; abel
      rw [key]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lane_bit (n i t : ℕ) (hi : i<n) (ht : t<840) :
    (laneMask n).testBit (840*i+t) = decide (t<420) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [laneMask,Nat.testBit_or,Nat.testBit_shiftLeft]
    have base (a : ℕ) : full.testBit a = decide (a<420) := Nat.testBit_two_pow_sub_one 420 a
    rw [base]
    cases i with
    | zero => simp [show ¬840≤t by omega]
    | succ i =>
      have q : 840*(i+1)+t-840=840*i+t := by omega
      simp only [show ¬840*(i+1)+t < 420 by omega,show 840≤840*(i+1)+t by omega,decide_false,decide_true,
        Bool.true_and,Bool.false_or,q]
      exact ih i (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem duplicate_fields (n i t v : ℕ) (hi : i<n) (ht : t<840) :
    (doubleLow (v &&& laneMask n)).testBit (840*i+t) = v.testBit (840*i+t%420) := by
  simp only [doubleLow,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,lane_bit n i t hi ht]
  by_cases hl : t<420
  · rw [Nat.mod_eq_of_lt hl]
    cases i with
    | zero => simp [hl,show ¬420≤t by omega]
    | succ i =>
      have eq : 840*(i+1)+t-420 = 840*i+(t+420) := by omega
      simp [hl,eq,lane_bit n i (t+420) (by omega) (by omega)]
  · have ge : 420 ≤ 840*i+t := by omega
    have eq : 840*i+t-420 = 840*i+(t%420) := by omega
    simp [hl,ge,eq,lane_bit n i (t%420) hi (by omega),Nat.mod_lt _ (by decide : 0<420)]

end Fonollosa420.Bands

namespace Fonollosa420.Bands
open Packed FixedCentres Search Bits Differences

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem subIndex (z x : V) : (420-x.val+z.val)%420 = (z-x).val := by
  by_cases hx : x = 0
  · subst x
    simp [Nat.mod_eq_of_lt z.val_lt]
  · let _ : NeZero x := ⟨hx⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero, Nat.add_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shifted_rep {w n : ℕ} {b : V} {q : V → ℕ} (rep : Rep (n+2) b q w)
    (bound : ∀ j, q j < 2^420) (x : V) :
    Rep n (b+1) (fun j => FixedCentres.add x (q (j-1)) (q j) (q (j+1))) (shifted w x.val n) := by
  intro i hi t ht
  let z : V := (t%420:ℕ)
  have hz : z.val=t%420 := ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
  have xt := x.val_lt
  have zt := z.val_lt
  simp only [shifted,duplicate_fields n i t _ hi ht,Nat.testBit_or,Nat.testBit_shiftRight]
  rw [← hz]
  have mid : 840 + (840*i+z.val) = 840*(i+1)+z.val := by omega
  have lo : 420-x.val + (840*i+z.val) = 840*i+(420-x.val+z.val) := by omega
  have high : 1680+x.val + (840*i+z.val) = 840*(i+2)+(x.val+z.val) := by omega
  rw [mid,lo,high,rep (i+1) (by omega) _ (by omega),rep i (by omega) _ (by omega),
      rep (i+2) (by omega) _ (by omega),Nat.mod_eq_of_lt zt,subIndex]
  rw [show (x.val+z.val)%420 = (z+x).val by rw [ZMod.val_add,Nat.add_comm]]
  simp only [FixedCentres.add,Nat.testBit_or,testBit_rot _ (bound _),sub_neg_eq_add]
  have a : b+((i+1:ℕ):V) = b+1+(i:V) := by push_cast; abel
  have d : b+((i+2:ℕ):V) = (b+1+(i:V))+1 := by push_cast; abel
  have e : (b+1+(i:V))-1=b+(i:V) := by abel
  rw [a,d,e]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem nextPool_ok {A : Finset V} (bad : Bad A) {rs out : Rows} (go : Good A rs)
    {x y : V} (hx : x ∈ A) (hy : y ∈ A) (ne : y ≠ x) (away : y ∉ seen out)
    (go' : Good A out) (step : advance rs x = some out) {k w p : ℕ} {q : V → ℕ}
    (rep : Rep (2*k+3) (-(k:V)) q w) (bound : ∀ j, Bound rs j (q j))
    (present : p.testBit y.val = true) :
    (nextPool p w x.val k).testBit y.val = true := by
  have xt := x.val_lt
  have yt := y.val_lt
  have zero : Bound rs 1 0 := by simp [Bound]
  have grows := grow_bound go step (j:=1) (l:=q 0) (h:=q 2) (by simpa using bound 0) zero
    (by rw [show (1:V)+1=2 by decide]; exact bound 2)
  have f := clear bad go' grows hy away
  have paired := Hashed.paired bad hx hy ne
  rw [testBit_rot _ (by decide)] at paired
  simp only [FixedCentres.add,Nat.testBit_or,Nat.zero_testBit,Bool.false_or,
    testBit_rot _ (bound _).1,sub_neg_eq_add] at f
  simp only [nextPool,neighbourWord,Nat.testBit_and,Nat.testBit_xor,Nat.testBit_shiftRight,
    badPair,Nat.testBit_or,present,Bool.true_and]
  rw [doubled_read (by decide : pairs 3 < 2^420) (by omega),subIndex,paired]
  rw [show 840*k+(420-x.val)+y.val = 840*k+(420-x.val+y.val) by omega,rep k (by omega) _ (by omega),
    show 840*(k+2)+x.val+y.val=840*(k+2)+(x.val+y.val) by omega,rep (k+2) (by omega) _ (by omega)]
  rw [subIndex,show (x.val+y.val)%420=(y+x).val by rw [ZMod.val_add,Nat.add_comm]]
  have two : -(k:V)+((k+2:ℕ):V)=2 := by push_cast; abel
  simp only [neg_add_cancel,two,f,Bool.xor_false,Bool.true_and,full,Nat.testBit_two_pow_sub_one,yt,decide_true]
end Fonollosa420.Bands

namespace Fonollosa420.Three.TriangleFilter
def axis0 : ℕ := 67209138000
def axis1 : ℕ := 42388481229
def axis2 : ℕ := 27835740471
def units0 : ℕ := 8101930757033101716754658959776970869716865527025290496113729700462610037340830024602493788543738892710870685593778912080806269771164033845412962782575481285284842678100672448407784671552148410460152279292285040493329265714447565526819525350070785627410208797525786693990798505130163200136919098790469225696574018423513625431145256018640974129267471875082992080108090647152290466911474976823132164992746814143290743142117346099651925277379783480994506458421724857827794898581244828430128949781172392952108149303106021125056206966630882285040542930217919961100779510575893172151557675172265493157691225547983383803550310632065182364559593565258552199349397334544721557429642252209634282374076232495605557805721043091525175158530590277496892638992152484820183878199606102751715649126492272777819779615516805810441046744654648232001902174262391739906105874952266975625106341532810602722411028773053926434637743566780216814462022190015184502787577778878027920229646066486452310836158627115822135065147127084396794943123658784467970098479282995431485018892550306402133943775761534452005958453325111460811392553139804452510528699577139200
def units1 : ℕ := 24422366814365967418667117715631014951875987217889987029570586629979988894292978234720558002241076444784988639122469745019005598697076067073480809830291043787866961688078347023595679523675984389700190482869357555692224397976521483072968652976918162245179532407904165342963493593580439117351457549985256159979955325577618818964698607493837687299581010035039767352959172140084962455523218223978374327072800060421979452778364390693284618381903635147455861666087459893037692502200153730687860168567144026564392339164875586677260347218453659372506413286658249182496096270819726224075346863511069806220116595063628512367499009868508651243091609014552093115261077206134459665196069294493968902637822079676242917145630221163561325089980604860379087793223223666013861690313363657933837568043489019866357198341648262119751282530531226781819650524128627313133776325580723532774663636387883091242371170082373132576487101917274781627730548652417945645990543125549773496291497965485534000855599715707934869944727258679565669867772402178714994973935282429594184369779015269974384957006744097132591240912857936480669773468269199346148939746036940800
def rootMask : ℕ → ℕ
  | 5 => 2707685248164858261307045101702230179137110613381635811066644803235333399721600842633392467250224279500935511525769183779356585
  | 7 => 2707685248164858261307045101702230179137110613381635811066644915129643297563611709126695390752997372043902938063903168472809417
  | 8 => 2707685248164858261307040622208206851077108902953548775552926050080197528764466418121250785921822873363136173403248774252330825
  | 10 => 2707685248164858261307045101702229918396256980949211649228094815971970889734097765527300646364267916642044474220467015697563209
  | 25 => 2697108350142331973063276124021444158746965914498040454969959689714861707336691272589635503212270370785385436309276581760897609
  | 28 => 2707685248164858256608813186812392820530329022285488544244964944691537139208767623113755964237949478921762293479804223013294665
  | 35 => 2707685248164819773244414692699880332858901732100167465996303070397963942728832199963334543585121724044186021795189760467440201
  | 38 => 1348218482271870784899705220886636501099070647986820945328643938232092440219761496336388859297460901739773757591778674954506825
  | 49 => 2030761353868837953352832922763869423473710092787124003508164130628494629710564411259623804509036711720371015192530161561277001
  | 52 => 2707685242806166179330815116949168117020633599753497823626751813279418085727286675456624389864190967180448164337801464515957321
  | 55 => 2707519963328998181234143904962628121437776760430636510293413181934921192489140405476787649487258612214295948531779671364506185
  | 58 => 2707685240520867701744315934052465713953665685893016281276824485367991375861325852123370745291897746607816289797223889636725321
  | 65 => 2533124319192316499761008437368419235960131063835206717206107526780041079813416151533500796926640433865116975188454787510469193
  | 68 => 2707349535152256699588654055349235661637053240532002526917790956618613645754807286826027362266387255127338948221528887729095241
  | 77 => 2535810030343576026265908495246650122816383421145268607014577909257996131475655333835853559587239032435912220839810614874636873
  | 80 => 2702061104088380319492736076773552957587277735261711728878766628449420290176278283975619312896780843459649034061317254133617225
  | 85 => 1634130353893986199578093313439768976785847987148767926633847351122050594661101593401419278928459659222017228319299763922309641
  | 88 => 2363935640043314719707033571631735762687211619986387838530961697903034312445915585011840107976867875886535263013555518669357065
  | 91 => 2316337529238988213592798089864738395112157432969679841491748627989395887835515647707171622014388516054019701100308001548697609
  | 94 => 2236992412444254104379405914129628144134808552868364504843077591545181363770310870390503638166889747269474405106714453255426569
  | 95 => 2538412766464883065372891277892441391138773773664564415119009533171187367250258033162104529604076729379412478247306734558544457
  | 98 => 2702061104142505555165174359091139557721420249903385808719215522723177918984450519187527966415283627834254394873987851664790089
  | 115 => 2353193791798727431927959254739772179112021726452438046938951997435896375029371819454648618079389538356715625417563339617501193
  | 118 => 2242301430692498246576794294295375851470153722387376010909896381667986730010126126390614422636887566674385845147043566092320777
  | 119 => 2530521328819404323853030621571145305682372526945166095566153621865891386224360812705043045635764829338647044920415868030321225
  | 122 => 1332682746709521757835261579436085680448742112701151744904492714314508026776007381065665354713130474325853814651763630224474697
  | 125 => 2533119069675021587387824526045121432814031199454104295115237434494720652591644607038671167691244427839763889732689116520550985
  | 128 => 1348176429704672702042692159660656676032121485564150236400605992477066317354437384976954765471252255893252636020820362018456137
  | 133 => 2360911548762075544963280911863303249150431617989614678731842285419365862230770235786982365851369281903702505165376249053609993
  | 136 => 2218125903032469219068926873297612562898745786158565523048870889601717893190796804605768942129491720771312341104090077850796041
  | 155 => 779668294338546559945946177860351644595395234022915911866987110555599130071833098220160353437638037087418821718148519037272073
  | 158 => 774379684882400911093118524423656807759430833608847173671123393276199573646497305063716439794776832032436988776784129914343433
  | 161 => 774379667274619640925944952248926782092851857324968482865390844933186488721560196899878544353740480718868415418676733123264521
  | 164 => 779668112774103209418584303818688861913877687740405054917365159221900733305337437720644084485667486517376173692036928967573513
  | 185 => 774379687404129157351062840296997661360564962809998572205939878235643437389202335397346186742947025605625074029793803541712905
  | 188 => 774379665023781389754133982748870594354217318986456226748832834173019241167759382775104226717826565202998251053380841448439817
  | 203 => 774379667230292383954998603422555900559740077862350603495092983141256935398907318387163321058114177697665403364226369033900041
  | 206 => 774379664708563968597393213708319531898715161008390065168835297612085261082246283928499877765388926382146585934590368691814409
  | 215 => 774379664708563968586939205119932654641039141331295721848936680922553124012240598615441862595608863954254464333225466739851273
  | 218 => 779668112498287963501547112217498179011424522469350442688470218561712830807798554219742014594764758597874267663920769089699849
  | 245 => 779668112762844309733696896610655358073157260147691470138384326878002274553477171887199461363472278892773141341203260225388553
  | 248 => 774379826048531246407112539219103823250685092004078934070596914969036375046748773855026474127217781378949390836839429303472137
  | 275 => 762291784136399422788008359895747885602148391738308179125435541506085380581899297183601930484816237250334859594899969750106121
  | 278 => 677676620131247602122162220579228489714770412729486789314172695038617685341526276323303737609242991091892662094000481492041737
  | _ => 0
def witnesses : ℕ → ℕ
  | 5 => 1803616766138845090953578345834541139615923726263426418463353672738199737004495118993056311415775684629117685176568615260576093789353428937340622240116544070464555640095799262191864022129038250182034882675955320258648559699809328971699937680107198263669053445037382330261705006740691123876891793770307814171949316284802643843544385668889766653482788138128808430326983803918873238977358590379493240232803865692227741372479319736033146433067097056365580141241101388353035809846076762501053787560337474220139988652096
  | 7 => 1803616766138845090953578345834541139615923726263426418463353672738199737004495118993056311415775684629117685176568615260531075566301769287747878530018857469542733053802223284584091334731298545016302395420447748255183823259256177753889746587109001338113261486278458702869602600225143568748890140167402091659966807644408377253223711289777743692481325907062438711046807695340744649731700900866718646294772715424929709056803927485120833672125749507193602040630217928324581115253627360396785409469033985949472066113600
  | 8 => 250456797052660306580540294337192127784614102309575933686885926194112817697967957992171011620569960326690927740319883195068821768883393124501533849380590162420727824546626168150919547087739662931418843214075500875696741031308957359778933401538029021541531965764346296210731654066784914772911056102141074784218134596026256194511673905765006184021202374982335953752177579896774646538913553949384450471156003081103109867772206436890495972276482953319679064552983319525265959918988119168164598787447426180563427436483429709029960213991654062366577157862243446071925431060374567645957600061676536327959671081339525733027904
  | 10 => 9741227965642952844512301058465781992771706468127961651613376776949963243451903047482889425765812832986468986814893209885483771389810795432950279864414947626656768571574795302957672947482711756123408762945861962033209388064158957623825279216107347943358876067151106484777469609255583368007982813418378871879061590506266442500464974394472739863843914315369268780965211514130475134384930633505928829138182615591675174627093641453392982788742151951212262703620865356627075042835821425521958934416685332579803672485981480975216000563988158795159269260549689408
  | 25 => 49002397138320066515049653738862006628412966649503711311343229120660413869295013450931757376145187160619840580614854524741707490780732892823555729267045221998988339501360513946644436424399099582655079691548966292609058073452669191053778594097413927168716418423662917564520956419604485654621925302912933200727742534611607086158940169542521786232446026057709203062265036524812567017401396205018041412182033246049138561701918614828315289030811834743965798726531237880891075118376927965641488650944005576630978868611040243012345943464951788483852240986081956541507498088167316325444804551678287109938179896969872006528671650650089848481213463020123813285569783377004126633890123731931446532051821651240728746166563814971007595062331962280854002077760
  | 28 => 332914186377017084215490168817633893784535258750652190791731979668878712712086618610697219614288117768046303470418905536694357514122800847374734136072836229714256512275598715217169817742055231595360995534330380238635237746989472213530350761619418278737065157207782841973354815389650571943078851745552821263500831451073423735731596988711195497329005954135436369337175398298714441594592983215698369452322492488573695455534576516687240153015261220877479122645075940203531206222500471817620387538780031751507086624277294343232558980097654756393589467396927618860231073760393906020460109767660045062520921476329389328320453601343375368287987922119790163923008
  | 35 => 116845709698211456012830368312176101649769631243505817009990156500546217313651052557857479890610947839274641807311197520366173628983675135291531527685691822662203125609988335136505744392163235630467276882974277368376605240568390322140944328588952669211279191355522030553235005130679388601070428709100333602511861662598458817504578078323632963143209213328704574076599714872301816385328094445637381755774239465466412853688416897829368824603081524015692593224172274093184609772761471343005403130830657871407391463569130479097364894073577674364631229074474976167213537898231771293345902078742166503444859708649056600082193305419040747011330714326652632297878698271431608357651222592
  | 38 => 197042122761071141617835402831458089727373956436068956937269197612665790157996535950153170864442886032828087673614709441808603370505418381762676508617639539029571804050396326765764576009213367448809328384976700051797899338852017953700265523833432290120519734489672042655167937623662787998336092367253317672962807327023219256431379341591498388312283587013253616190683158361712996262792945889907885125909758944718096025400655271534655961445769054277670190314153806117845570717579543721690980846381308760730061687316836671127361353516182832471746371491580149743819239281468496313917584573723528685406646243042510053998424136384964549105477866983795432693183059142735883481322143219554146763919445398334819147347572469757748148627401053345068367409416752018231360
  | 49 => 3367419090155018785002927273992593756752171942975786095719441416460088925404135267326057204097926862096658082522039988765201363469316605375920111886823980649076796926538666994630663813551553745828742486166116856090162498471355332651302717406209460740643991310857579469709246916918055766684866121590076039556744975899768316484847403549023408781369904812558353026229243430848878027401447963569901621533978444868771240215747378269558750190473039411025352858291601767951183869491499210811835092113180062760802997708288550008486197799363480731266178717572154932646744354140474250793639469857012976162446351528309425260618029559576889526420429353462897213900599268258516834068338297581594502352480483328194976184659787786599771325396766752202557350643016646266944
  | 52 => 510189520828127808729236247639938720786349673234027382224850093434386893022843309337314343656894761139436181465209773595478152767241751642839218444445057180783237970313138419992630246437002414341805016793997737146196106758844726737327218637882692083936470216978418841673499288586744857193979287620754663223471782899898359403563896424373285028926949166200726820153195373837961891299173767143717695141978006948430277779630948219711417226523413377667768954892876039892801926821853368913165644189195331245222894560517751780183084031316626745723770589142658379108450281055551176729735931393079703263775383346642172004082678799041903102338021669648586351841343239061331118980315890526707706739556514564092337328192
  | 55 => 733452407119131445211903011920683352498220342534574236865533037396744135535823423149923028535169174665579582467211513373718173195773736647636869556622389580838883914603278887285142717856099707828669837056871878795367341578708488950488740085661999052650590447692288520536433477439032506209524770912544073748668400283846717412642313622769562865446103436076155415495155085776755625083454694327023659494321644984608045028688097129205986657498349182801673916497040751366588719806507109145340751211172587063941694837273661332258239888599999283723144107693439171434432562322352211937180792330886913570587911205502105455138751461049612163707325789768471174635246025846111822192465435585697807460722512966830087457816024612190306808570560122944
  | 58 => 337640535048834902217131965238277824186128852529674857986553533886652984982416403993705777360492204144149948391647471676101405311614394719164267804833798636480099347698249082587854106557561957191561566862869897678692506629173734488954145194794502403712569550236668589136983219981649654765302797038996119477970767278595045073577817883435344975217896153364724933091804540755017269912136843824036674231818401510939494151044776101651224970712550791385366909798458930099572360757079645632078145036716719848787503720609571360680582966937127325710426161603108035740919722296805526497783978445957808035745975468042322339971502389067009783220869835186742487682772891605515878530360117504921468906123097851724335943744
  | 65 => 822123801635518685323070516730173121929528107587406943365129038232524183629736396880819590667148040751785229978184586781420488311188423013508140724809772135910138626139602910163425858804112554889356105144931070578634789284997386370244696756848591381418924351331559903784746265323826127901041697519195072484389468609827313107245260227956304947013583042138836981352200546459353675483961141329937996242976706361626163692156086995549588915949772914912777287051142324474376521948588070377267292184394896593431725184215117016039866878034590760003097790378599094188735692782849517742589502856345035693773281638637338492165746211611632519147913808532480285596437328692846509020835409812165413726338234107099236905229758127672514823258630901323515668856387407936
  | 68 => 24774392418834426157958674099306225580476753155507459606512113795616332217793310147064955903801716057893215796981986052923928323659523489358495274320664884217323635244645651526740563588800270499478948442816109971993196722617194516066175942906160095539950925897034256684072366584217510889061969664479736699190354141597980844120943687470482623739116865714057259291479810959397107815756569668903838273530493633510422159117887550750109642256630503968256388277030274118526564459961348363477518544069760382851761004608131185513911383644037942981424517352009522299644277101492355336927716773881883454434010260055345721776455401157201590061437875771627523669672674192904392559710877643617891093056022589492633556002416242708849183223986570399808
  | 77 => 563742035190405331831682032451057121091193698360131484822164310454324523924562956892077464938031860363794078132347362403692424816739672703715173183595750226762029042884900981322124575395867885465875465789791956440613488096078643735467158589737623721373917191450643233021218910944868211126884260910774794633790030332998576257636873077228314357717293027184115554603402141989407450636339987881303016583808287149097073423087117633134416698031327499778672170617931027615570778496102371679936356015716205936720701973731782010661625861111240877858340737372416564576617850403692997879167812235253633595436213541540112239221622491745818275322631969635776521642425681074071199526020574340604234685836494716858135180639517633313149236863023001309659098812646428736
  | 80 => 350017164141864398174475678328362102806050379614941310836498063588916146524798319117729107294700938648821450990010972435020912713024634948992405445015746879245241396872325856469722059690418922230385434240844200788114294291793673589414979342013648642781081125279217530780220872020450963419578222493844920867259630622058112204913728910126689438852455838221779928944332948816530318558838648429251227752626188991033751793888363665044296662682607861101595390696651039135396284132943533896118982195771357004238770565372457808968791653708127121564810128008438226452484903219754766985370854108474975188221135128157601071039489435698276664718669659035484483173282684741178011002850977539103555317211474011537161476731731198798155445015751370367523885120
  | 85 => 2235425272787544955525660412852962160291224035294415705274982992716285282210892227852698421488625106362376129279950198445399376762532506518759263689507710178486516351111497580210428975306060241706828936284408745613540827932843659167299705939832261752895906249495996189398289183164268511638130622977107533587916378798381388138296427136080389910338253492364661480251606088297232794782282282843757366114386958680614835611229334331390165090993660193591784944798286231106126447755016884560427546975247608261243433646137110798095798808874313923148281863820237748489927323037797880165527856138442434285509155518707464054070146396529130522975074109557810436030569898830351993762412985208651518091828602401428041690440929077806335914235780306518721461629318156259392
  | 88 => 22549681407638089343418317042022116413401403695993217885476996153086835237212347550945257129000718130605973171506016468598490502353007552221308476411843056228006898854300586943963785415829780621955266325140475825066700856963632415933529617555966543555783114073706408562596567487505024414648702200474203976795725334335337296762419735774161621284553222600406765792878282090876081702380815082172979599073498628154671561383450745707290214837605864196025823260427562647289863486308275925126541648613742377765740868075558343829071841900225645622130137717605899337636718269493580568958608616846265186288956603208863578483095826748853407232920340015976920277571503669115706291406315221235660306348384396929865673377980649457388296030196719784415290135889074720832
  | 91 => 22549876436828682734866475035972186387685533630615833052603406944438782547312379350379652940080677504594463026956977296653994129648623447547342077141589713398177631502956571301642983568871134532210406832989472719671479660332191231975638196603002199008533088746901699193869155345668496701785771086766165155761090720673618045473826729932416629858763416631225461712583449214213081003759917769543716548389678049385146972851009124403932131343733616029345882721789722372223543404279792711632931359908781565838930387341767907801074650611618081738579546845976682956788725719105872652904313235307859297290593803899922132001723530705154955309367789437497845137568420567428011936243705371556807232822950009177747620445547674652076297581064089862322539737063356371008
  | 94 => 22556844023602770992740557305675650563671763258384105667498031787330867571507029301690734431156199345439115443616922845766277370789575518970589718995318388479160729741425986425399195507166275027488000144166867609531657765806840429444681231272969950065299182239530094004456873869668823827572442174273017694095209040515786361579581652733398268932294461541696549653800163788761314267223482474507813925626339799128304086012314087070691003050731216269310776857038308315226158241721855762899351582582240889878975140208206675020746348937165124333256704016558390604064603440603027944119757012434125289071684649380366015586220450629818169645193046827037763880652912435555147643328000977114729701224123946986464209170214072286755637759626076677217583681729489539136
  | 95 => 540252783716276730294947880249720650619822805884454128514438510466536738517509725767631715204097397402888297962735782590003637200019859296753313998451215649670199365840683973509635527784018910795019128980463825404882191147887671599629300077071816976982101664733772012661525641778539562815580493681788497830996021022415458498788164226481062937165757940530557412029186918049999680820153300231890563088528238970487539955197981256390984872136362990054652466227651245027174372187320006937216240345066709919514461742780157211918129210015927430953931376181347399236714334264414422849337515227777046292013240353750530824186825065569911402216671889829960257056443945294661884406387046797407426228195467514119519297514825695275137274170173027155164196191965548608
  | 98 => 350017147190964322513352256093401706926468191061970730311592177656679273512641565891373032578004769192531002848430110944867964760055865548520939622135774829081810283342617911155024836816573205550981432228766556127506039061493792061459130208825311630414007218049199593133332720861545455975329710581865031484957181781404863711692029209046451033496608500195983954650001218586951833227856911875397831459525008824159216253360689000299557662542353393969471015552875641307688810253104965847374725362165754467938961003136193221485398385764100666286906591438138710755433889241711786213639664952494414275098836156367954756519142613621108441044191513561998834702782501295556540345643055541012194899770683531421341659138412646006057982933296903939910799424
  | 115 => 22549681456640486482206978150508992997418354664477353375110069466443141961863089438732481780225930756303881383772689672048121553201115269417766259093186417028503850775574986473637188882844271091450043401960217740593486120999270429002395418271661898697640408003710259173434756454668527714588586750842609873036179142019652801436550045350555263090824331213550757732346473634482477090903837177883367468694348354148330045075071854319997082569604761379308909345644321484047743562904002030646036325705458790566131962671964434828182448876254852643065040118345704316212762118417799161668394344379720641140813246886488262658588256896675040971671951829181246290004011785654309986662311729555858928782150909136899510666747590266814736092714235838322785701732523446336
  | 118 => 22561621012159179644495225981792599932346648435617272336991268759704064248586406248326087783106505592165250832629046401968630372966620600271519867782415582521493043894805095518843815163717952648949367688855155743742988165536159833469988560112249472748371584079061058486872302945927840661158184223172733266245946705521664151873348523454092463772220726767277466419281927006071639231154313285810274616170995814998663254067797906892429294007089359207999753375787547796659466240985394841271239626372184559859314162267473476573917087281276970772288096072385820830602248217418875283899992223047066357098516125074954682310855033444469452746982050218493611116167308207383466758244129921425350131330854889561300740519238154021746208768744432075402189565671193448512
  | 119 => 845613053109305473263630072879651377458435008623619078862646934327115687111351678599574990920383700671546526636225854069449773947205142453650833612504114913956355975911846145962286582777678170913663132358742768872049092062172857499686783307005043812152663719581665927401167730123416694392629021678912890622395314089727034205785056021447854499897798491103865297411244682553318736675681410512834145302394259902032808416718807277148506551718445390495702334972245360809429401212779154607613438969112176864084960160913980014956226248307921410062112326575178293441447410353998937050624010809109681554070943119692160668227333637815144631945586987195721231468355349019453831063724145144455926937768952266860929678790787246690649799010676994083630795321069539392
  | 122 => 190884556426489833839028711785245329858748003771616282286406530590203542691478540610762757843276502461252629716987489099325140126884252419216295841425726882761376791036583105660316993590533294054067639822542288362777983013193419118639986697472200937716982357062837200512713617026672663290420955037512598405691638845169632678630425258926671775658508981145127467398055683624998781655470385482873907840256927952720208347519758323012823340063031842703097722165711232693030995728271893105953107905179665918071725346630044587275370443853802780035826973756495925271641782101497110075736134825863310916515959372723723943839643753796379847132883415489493896485906096102998257463606481678242714703899915457758202020268166602728349897350212529566396306791048826473943104
  | 125 => 540252784066293852711415329074629766655867919133183138251154453099869601436948448995276450982793224061674489847148313217595039759638661308029914673673972205339357665122007535665854508372672048658561079114062061560708209599015201695595734841366692631509990971764960112781811575633673081662353627146330040321885626549087970497997123116981670813995997271835130474131974879681805233698774263856901591063883311702480396538323009481628716181563288850504037811821627254737004376176270065676359928208124031854052648331848430094928737147617908331362623163014944746638114868532383167667380921072196799273104796831667683377417535683826406037612630290172319183014490842336566759743283573810360563311061579088339515158670213158139762728326315127853149130797271224384
  | 128 => 116993760389386123642870860953316719333507400850560813059848384446354326319704600490078148647364010251421905389828856458312205545894988667579010737192584001623012708386810443753970162889745030359304731346256845760588903298032767515902113350404054107016669562372756468069874369841924670592180916066826302098648579889600245517407085751401867993348475069608740777775998006409253629903250611447607642264817873784596315947725213750795293369587667627326327366804963709329926547444142825563277492233243007961339599502547802906993257655368681816720710511732102540415360711913082311472951379004536706536937893208722377272006452942437217021404550404212726206024787610499422940690407291570488234317420480267497488965063892190026842285174060791308703701419850812853588032
  | 133 => 22549681407638772973218377638019525701051325850678658114857821171712005525824450863580009935489539526099074306642745512625135908893838785410522309865429196353955847946826041242631302333699938668670985859633813332949364227154342987634532624686981480157638836790059872345371348529170732577082215748291338575922972461487222981049956756753849071717958775951642347901673639734255685508736355450036179184203121326263406999258390531933772507563182592971641343335489799290009914765803770172336187280312527326838100737817792105614563637082129302009330960855747711745737524256982325354355742118399558211485591060023635461284505277391411977015788731888229536219911296699916651028908628313064581951879335258190388099303856056835971679987596912825919368298202163843136
  | 136 => 22557216956718768999974436858045723386972076134477629844646172008339441484586156199190637617682641446093072369452871392759662443331095400449249288625651064759233351050009723912521482298265545843595676344813529886955574919438395484868005843118647232803754846913669331413800879404163091904821345626031888283973887403010095946104315435382598216898986079731046968875660618455442683378502794952297670652243711432299140706377406833111712398324533836568427424010062157348967150977558188126008707667243005265419884017072103853087314313236822157144272257073350573667431394258353994495259343878677211884632547125599295640602585633082491166994511447778358156591324981372400742432736788186770969662448848009606926834099308314721756550536009167716785364605645529026624
  | 155 => 12337729521900812826187731091499807516942154156404639132186125920330517619953250887808721185112136265864031738383722188982465545550793027351638891221212612278868218364087845419412790662355242652514368188994363532938669415581661800467477202846975698898736846336207796732545724289966458121083233540055046943556988578109609899064488111992631191764620677136940480064476312391887804313029497772141792003294552187748014006923007855928587237641047587075822999082439601395409885617240617563599055375070615800695578659207480754742506436763900461601509787990061108064722423327264177523251263989904305302892850522448133445355315437550657523357503792393087972451955746481553110434208311670509457919775614244302363217466350156787018066559724108282497707357216877601361984
  | 158 => 12337729521901162843310147663403486443040872039531770116051665617362348660255383397483838435972702451505624553261787593522086847520383080665365480992047358649337809263863186699041083415791433411550743801024665525523999539983846856334428108287141583790402490242870655520024602361685692243723499096696520121021198821183464042911846503394301226159168833597406620109906322851791858269244645580188834110364692853501699401513391217188912364090344014002764571829648884744088020375202585439735416819058981229360898095401301733731305386983723552315261727389684271913603671306695314973430823855886807504423466119130489818452582526510660576974941373586006405604530863489803893180325609826231454272501041827666247011492701566324909500718574157491663055285450665384480832
  | 161 => 12337729527635821500913110697535031701999132310070083014518486227377850826693660669209252366128583634297769920208072074096440078740124377889246464258004565783705232489880335245876474509401433948994555726520862083122993662284381183545848823214507265679621145141180220283850796438275734603613994209826141082554444111015982147291950816435347605648684153397008907171507986097019738306084698611892623052701983990720241267391056251344520637847474720230456523931924919293158735009869540475121034028221414231779822697857039539966874158473846240575905214086837674854891296819170080565359287414724104118835439993584354564966303750256323981023906454952506862511800321798877270850356845994033997926624956544703255548917676884185146148939766201855652324721062392803364928
  | 164 => 12337729521900812826187731091499807516942754983272896299830041755732691193761475287475686799655130109434032244050345216977057129771594946770630311010191017570611040359245105045439004538988721470676335164344735295925299883681426840889964915796732035216865501361219295997799144002977684451313353529075870816505585695044839666264561153094709372708681032109065849522018377839579457481422117971249644085682077590026621772913634814891735453963706073253069656286329352636524631463875481248783779049024737310283870869096433390544041563994112667832434902308369472007224183242196700941427216713977913291104575965083720703575210464014412044172496232711011671364789219479233155056302560788170679370543469236788122464214965060880540467290358251308507864025684749408276544
  | 185 => 12337729521901162843310147663403486443040872039531761372883745206949862082038530998772316707040797477383696167334026831666699088385871380306997220772142049822665160232124701287579341701314008814677726679656947546847538719446057249722734620375868487934854206108796927518508893838112930988643856928769951056242108617291545089269084765587740852167846660077319804898811047098209735913260699116989830064162684469658758115392596881867640492452286012699072423115383265262696248710430141969546755205764797130202638151830047984666470764560345746167064289936246348930251598521807791279936458258107315084850541711470975894768854572512052533611484474247176809971908267996228066525103188396486126872938784419479242503820015922187474243138140270182591432874676054178926656
  | 188 => 12337729527635821500913110697535031701999132310070091500518742643336355751335689760938537484870170668152145596677623924221015851336962700764607694749336341580014677424733093433982149323444417692878320358930551041561011664517946421852584165894644175209444379474970577306231557396969984192825516273195790637989403611081144004675039326869121633730892657032932492184837862816838008892776497554521285097875670490253463311769420635878713881957037938306072992340927228589936685707575650057129467051315473220096549286201564059952653026416904465259526638646542382174679881585285851292763509334757831722022788246205482988446411385923178097225310374698428056553477705051620372447962975349903246867061386709168643738524014868174126945157458143006700313864511341060952128
  | 203 => 12337729521901162843310147663403486443040889711959072977259636425364253724018302154217486990692890548644941148858287383489092702483307131647915045201414675171240297383828154458044063225942884324849267232493414411493261301884857349308911618808120977587707779372404686221018450744243253661726453812986812289175957468656003429410678492020283017095871049174239452474569536079693455714700808217130426337338011479100040778151914654694982974665316689373999134567177171835336696627120108965122086829454768318518035193378805254502279557266033817852930060372354367866062607053097460933059163760599200620188226083456613840924644278614055963758995193446809685086849245714096211969151343741775166859233803579417459809517695519471015556645692976128328689054155730111696960
  | 206 => 12337729527635821500913110697535031701999149981351418727822770467164136266639247367246773583841385352432784924728413262186340903088572752785230785161828693789733750590910821984256643239822787799641739776555627845561224970686973197062739939534874846451541181739086632832807374416628963559737144936208482962559686528476960798850789558905821983532731177776964123244219744908566161347737071900930449540829152925390353803313771937846746589509430142159539160364216730503120352233480475169158297107922180922040775814670611973186511145117504055970629925227208634662764758338977995327653839201745128775931477585983392965556526056296343869024405388364760772436291144914093964748389258643675488770078303104565269404685848645605878348076210322765743479632221430049935424
  | 215 => 12337729527635821500913110697535031701999132310070091500534437953932507230159604591860688413279493737883433751208276078849043179127215785375031352421370382986877115288891493319749262791904584377116640317927726457970346322403973124736913176138041045147787438932046268369855953289427974914985146530146460392478813946348596883168020586449265322783505288800191683879575762091009754574708376495073849761672989595583486066507041269622376336628182778187098842052900035366134877072833168261656851621146442372854740584125131800010789530278968097342290080443539275423704574782158451111637843826941092038782915821881126342000616647392508102520549180319826844419383304637595513457580391493630049566298302816985639749492050438596192213309625071284135934373344086381826112
  | 218 => 12337729521900812826187731091499807516942754983272896556996724793274627501937252121572275546367751322705586675449283495072326000850928460067786534932400404135146052278671353290831270102964252050147580045134975388585206352421435840361566167064122579910901663745553975559726256399683487868998878656348000802075270575915038399228308072151388465590074666372206116096359479733700780379474998223761496357701654001839009179156831103021416406963727798626747241301687409946693439657617739319815717409252461985759165880710820961017234307048421456353934724963575061196948848789018802223082539845429116110236119090809182219321210681275297016640122534373567795384469621071523962058900054414453478820330161399030091649467843637696993159636423746791211916304433975820030016
  | 245 => 12337729521900812826187731091499807516942754983272896299830041759476557751456148184090295265843447322025664311738617179527350274623312968548262008043818785865374334622586820664095448761527735629080992508360510763159729332560277846846540850891210203169893520340332183843666945471515327915191422362975822762142525963979666947391001817969117509366808073200444410800974376552333807644165508913371804845753761724687068917531795931927459135941788036846260751434139139131750056968305498718903476331391860948963266208498666137770890009431769875488061659373949571046281325662406433907666465570005554694261269101490673773200745260769405326552969816823745223783671374384980627323638223113653083608443105663863149327620323132792030762883399428863963918347805644940120128
  | 248 => 12337729521901140967239996627659506510159155465495902740727725567187529052629934390739509508738150891126620077371854239959098663035471077633053904850312982898891575057149106390306244377552105325730380849426808867382300348148801002271157164643765716963504741646751777260950208193483240145107199095757786370359221733113546658675612223881792915281030907279468694823271743094843666753198078108334205430269806586329499178355735170814510185731002161772844415683889580230005323241354552169303651263794175242990124204710315653509036665607593468816121966854482073383491908157243372824047824534002018577439233612186428627636362575365207617536611272739221895981107707671651664823528869426977868397342810365903434385341748178896933195319052876733131465397787851145351232
  | 275 => 12337729521903941114901044828835750267286785469976678269665138866269129768332964515866041856686131047408325475181161433580575041651070845601859552098867136797459028357542597139978653206456264171389152652252043155788421358090549105925285460867402340583870631684256219058188807941933707823690435103855883019070403032362356182522720350786013115015777125699503242674397310371020870029929768719334935619211002848257059826998329762073584915248847843709581065181307093788170772604246637250233843971731227809417751923397546369702025492752457953902894334874523188819570945315709967117611781850716311461808205425498736565825807179741447080335741600682032189786401765514304983597542059983618916553889809271485451084062088072797684184669219888215663355222922262451589184
  | 278 => 12337730261677729958732759842778500014568571479773052172431896072694936769257608021839313897720173811787253742076875747197803128159189935358325545722959916398726525175730941651485008033334483943171110931712662255231950130820665512111146528065421273230400253967480666077456400824681534853894741075650680838374019957823152469540715729645452659826299791398607591858270016570028682477510046111953690691025072549410738209454215941351111592887345119389985558157936863921792350551643081653188701485420193281268530689404807299109807053704956497344929356412124344464298366741837986402591819213584835247016463745723585195749954955248126915706570809076973669951276660210465714035128646046694778872733927273615213545838325318966250696572233298663531215143315171482538048
  | _ => 0
end Fonollosa420.Three.TriangleFilter

namespace Fonollosa420.Three.TriangleFilter
open Finset

def coord (t y : V) : ℕ → V
  | 0 => 0
  | 1 => 3
  | 2 => t
  | _ => y

def cert (t y : V) : Bool :=
  let c := ((witnesses t.val) >>> (6*y.val)) &&& 63
  let k := (c-1)/2
  let read (a : ℕ) := coord t y ((a >>> (2*k)) &&& 3)
  let a := read axis0
  let b := read axis1
  let e := read axis2
  let ds := if (c-1)%2=0 then units0 else units1
  let n := ds >>> (9*(b-a).val) &&& 511
  let u : V := n
  let w := u*(e-a)
  decide (a.val%2=0 ∧ n.Coprime 420 ∧ u*(b-a)=3 ∧ π3 w ≠ 0 ∧ w.val<t.val)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cert_before {B : Finset V} {t y : V} (h : Bad B) (three : (3:V)∈B) (ht : t∈B) (hy : y∈B)
    (hz : cert t y=true) : ∃ w, Presents B w ∧ w.val<t.val := by
  let c := (witnesses t.val >>> (6*y.val)) &&& 63
  let k := (c-1)/2
  let read := fun a : ℕ => coord t y ((a >>> (2*k)) &&& 3)
  have inside (i : ℕ) : coord t y i ∈ B := by
    cases i with
    | zero => exact h.2.1
    | succ i =>
      cases i with
      | zero => exact three
      | succ i => cases i <;> first | exact ht | exact hy
  let ds := if (c-1)%2=0 then units0 else units1
  let n := (ds >>> (9*(read axis1-read axis0).val)) &&& 511
  let w := (n:V)*(read axis2-read axis0)
  change decide ((read axis0).val%2=0 ∧ n.Coprime 420 ∧ (n:V)*(read axis1-read axis0)=3 ∧ π3 w ≠ 0 ∧ w.val<t.val)=true at hz
  obtain ⟨even,unit,scale,non,lt⟩ := of_decide_eq_true hz
  let u : Vˣ := ZMod.unitOfCoprime n unit
  have eu : (u:V)=(n:V) := ZMod.coe_unitOfCoprime _ _
  exact ⟨w,⟨non,read axis0,inside _,read axis1,inside _,read axis2,inside _,u,even,by rw [eu,scale],by rw [eu]⟩,lt⟩

def Row (t : ℕ) := ∀ y : V, (rootMask t).testBit y.val = true ∨ cert (t:V) y = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allowed {B : Finset V} (h : Bad B) (three : (3:V)∈B) {t : V} (ht : t∈B)
    (least : ∀ w, Presents B w → t.val≤w.val) (table : Row t.val) {y : V} (hy : y∈B) :
    (rootMask t.val).testBit y.val = true := by
  rcases table y with bit|hit
  · exact bit
  · rw [ZMod.natCast_zmod_val] at hit
    obtain ⟨w,hw,lt⟩ := cert_before h three ht hy hit
    exact (lt.not_ge (least w hw)).elim

end Fonollosa420.Three.TriangleFilter

namespace Fonollosa420.Three.TriangleFilter
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 : Row 5 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7 : Row 7 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row8 : Row 8 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row10 : Row 10 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row25 : Row 25 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row28 : Row 28 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row35 : Row 35 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row38 : Row 38 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row49 : Row 49 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row52 : Row 52 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row55 : Row 55 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row58 : Row 58 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row65 : Row 65 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row68 : Row 68 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row77 : Row 77 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row80 : Row 80 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row85 : Row 85 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row88 : Row 88 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row91 : Row 91 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row94 : Row 94 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row95 : Row 95 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row98 : Row 98 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row115 : Row 115 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row118 : Row 118 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row119 : Row 119 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row122 : Row 122 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row125 : Row 125 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row128 : Row 128 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row133 : Row 133 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row136 : Row 136 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row155 : Row 155 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row158 : Row 158 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row161 : Row 161 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row164 : Row 164 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row185 : Row 185 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row188 : Row 188 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row203 : Row 203 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row206 : Row 206 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row215 : Row 215 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row218 : Row 218 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row245 : Row 245 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row248 : Row 248 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row275 : Row 275 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row278 : Row 278 := by unfold Row; decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rows : ∀ t ∈ labels, Row t := by
  intro t h
  simp only [labels,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5
  · exact row7
  · exact row8
  · exact row10
  · exact row25
  · exact row28
  · exact row35
  · exact row38
  · exact row49
  · exact row52
  · exact row55
  · exact row58
  · exact row65
  · exact row68
  · exact row77
  · exact row80
  · exact row85
  · exact row88
  · exact row91
  · exact row94
  · exact row95
  · exact row98
  · exact row115
  · exact row118
  · exact row119
  · exact row122
  · exact row125
  · exact row128
  · exact row133
  · exact row136
  · exact row155
  · exact row158
  · exact row161
  · exact row164
  · exact row185
  · exact row188
  · exact row203
  · exact row206
  · exact row215
  · exact row218
  · exact row245
  · exact row248
  · exact row275
  · exact row278
end Fonollosa420.Three.TriangleFilter

namespace Fonollosa420.Degree
open Packed
def pitch := 1024
def repeatMask (d n : ℕ) := ((1 <<< (d*n))-1)/((1 <<< d)-1)
def live (p d s : ℕ) :=
  let ones := repeatMask pitch 420
  let cols := p*ones
  let dd := (Bands.doubleLow d * repeatMask (pitch+1) 420) >>> 420
  let ss := Bands.doubleLow s * repeatMask (pitch-1) 420
  let e := cols &&& dd &&& ss
  let many := e &&& ((e ||| (ones <<< 420))-ones)
  let marked := (((many + full*ones) >>> 420) &&& ones) % ((1 <<< (pitch-1))-1)
  marked &&& p

def trim (p w : ℕ) :=
  live p (pairs 3 &&& (full ^^^ (w >>> 840))) (full &&& (full ^^^ (w >>> 2520)))
end Fonollosa420.Degree

namespace Fonollosa420.Degree
open Finset

def fields (d n : ℕ) (f : ℕ → ℕ) := ∑ i ∈ range n, f i * 2^(d*i)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_tail (d n : ℕ) (f : ℕ → ℕ) :
    fields d (n+1) f = (fields d n (fun i => f (i+1)) <<< d) + f 0 := by
  unfold fields
  rw [sum_range_succ',Nat.shiftLeft_eq,Finset.sum_mul]
  simp only [Nat.mul_zero,pow_zero,Nat.mul_one]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Nat.mul_succ,pow_add]; ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_add (d n : ℕ) (f g : ℕ → ℕ) :
    fields d n f + fields d n g = fields d n (fun i => f i + g i) := by
  simp [fields,add_mul,Finset.sum_add_distrib]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_mul (b d n : ℕ) (f : ℕ → ℕ) :
    b * fields d n f = fields d n (fun i => b * f i) := by simp [fields,Finset.mul_sum,mul_assoc]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_sub (d n : ℕ) (f g : ℕ → ℕ) (le : ∀ i<n,g i≤f i) :
    fields d n f - fields d n g = fields d n (fun i => f i-g i) := by
  have h : fields d n (fun i => f i-g i) + fields d n g = fields d n f := by
    rw [fields_add]; apply Finset.sum_congr rfl; intro i hi
    simp [Nat.sub_add_cancel (le i (mem_range.mp hi))]
  omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_bit {d n : ℕ} {f : ℕ → ℕ} (small : ∀ i<n,f i<2^d) (i j : ℕ) (hi : i<n) (hj : j<d) :
    (fields d n f).testBit (d*i+j) = (f i).testBit j := by
  induction n generalizing f i with
  | zero => omega
  | succ n ih =>
    have h0 := small 0 (by omega)
    rw [fields_tail,Nat.shiftLeft_add_eq_or_of_lt h0,Nat.testBit_or,Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [show ¬ d≤j by omega]
    | succ i =>
      have ge : d≤d*(i+1)+j := by rw [Nat.mul_succ]; omega
      have eq : d*(i+1)+j-d=d*i+j := by rw [Nat.mul_succ]; omega
      have van : (f 0).testBit (d*(i+1)+j)=false :=
        Nat.testBit_lt_two_pow (h0.trans_le (Nat.pow_le_pow_right (by decide) ge))
      simp only [ge,decide_true,Bool.true_and,van,Bool.or_false,eq]
      exact ih (fun l hl => small (l+1) (by omega)) i (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_lt {d n : ℕ} {f : ℕ → ℕ} (small : ∀ i<n,f i<2^d) : fields d n f < 2^(d*n) := by
  induction n with
  | zero => simp [fields]
  | succ n ih =>
    have prior := ih (fun i hi => small i (by omega))
    have ht := small n (by omega)
    change (∑ i ∈ range (n+1), f i * 2^(d*i)) < _
    rw [sum_range_succ,Nat.mul_succ,pow_add]
    have a : (f n+1)*2^(d*n) ≤ 2^d*2^(d*n) := Nat.mul_le_mul_right _ ht
    change fields d n f + f n*2^(d*n) < _
    rw [Nat.succ_mul,Nat.mul_comm (2^d) (2^(d*n))] at a
    omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_ext {d n u : ℕ} {f : ℕ → ℕ} (hd : 0<d) (ub : u<2^(d*n))
    (small : ∀ i<n,f i<2^d) (read : ∀ i<n,∀ j<d,u.testBit (d*i+j)=(f i).testBit j) : u=fields d n f := by
  apply Nat.eq_of_testBit_eq
  intro z
  by_cases hz : z<d*n
  · have hi : z/d<n := (Nat.div_lt_iff_lt_mul hd).mpr (by simpa [Nat.mul_comm] using hz)
    have eq := Nat.div_add_mod z d
    exact (eq ▸ read (z/d) hi (z%d) (Nat.mod_lt _ hd)).trans ((eq ▸ fields_bit small (z/d) (z%d) hi (Nat.mod_lt _ hd)).symm)
  · have large := Nat.pow_le_pow_right (n:=2) (by decide) (Nat.le_of_not_gt hz)
    rw [Nat.testBit_lt_two_pow (ub.trans_le large),Nat.testBit_lt_two_pow ((fields_lt small).trans_le large)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem repeat_pitch : repeatMask pitch 420 = fields pitch 420 (fun _ => 1) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem repeat_plus : repeatMask (pitch+1) 420 = fields (pitch+1) 420 (fun _ => 1) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem repeat_minus : repeatMask (pitch-1) 420 = fields (pitch-1) 420 (fun _ => 1) := by decide +kernel

end Fonollosa420.Degree

namespace Fonollosa420.Degree
open Finset Packed

def digit (d i v : ℕ) := (v >>> (d*i)) % 2^d

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem digit_bit {d i v j : ℕ} (hj : j<d) : (digit d i v).testBit j=v.testBit (d*i+j) := by
  simp only [digit,Nat.testBit_mod_two_pow,hj,decide_true,Bool.true_and,Nat.testBit_shiftRight]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem reconstruct {d n v : ℕ} (hd : 0<d) (size : v<2^(d*n)) : v=fields d n (fun i => digit d i v) :=
  fields_ext hd size (fun _ _ => Nat.mod_lt _ (Nat.two_pow_pos _)) (fun _ _ _ hj => (digit_bit hj).symm)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_or {d n : ℕ} (hd : 0<d) {f g : ℕ→ℕ} (sf : ∀ i<n,f i<2^d) (sg : ∀ i<n,g i<2^d) :
    fields d n f ||| fields d n g = fields d n (fun i => f i ||| g i) := by
  apply fields_ext hd (Nat.or_lt_two_pow (fields_lt sf) (fields_lt sg)) (fun i hi => Nat.or_lt_two_pow (sf i hi) (sg i hi))
  intro i hi j hj
  simp only [Nat.testBit_or,fields_bit sf i j hi hj,fields_bit sg i j hi hj]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fields_and {d n : ℕ} (hd : 0<d) {f g : ℕ→ℕ} (sf : ∀ i<n,f i<2^d) (sg : ∀ i<n,g i<2^d) :
    fields d n f &&& fields d n g = fields d n (fun i => f i &&& g i) := by
  apply fields_ext hd (Nat.and_le_left.trans_lt (fields_lt sf)) (fun i hi => Nat.and_le_left.trans_lt (sf i hi))
  intro i hi j hj
  simp only [Nat.testBit_and,fields_bit sf i j hi hj,fields_bit sg i j hi hj]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem geombits {d v : ℕ} (h : v<2^d) (i j : ℕ) (hi : i<420) (hj : j<d) :
    (v * fields d 420 (fun _ => 1)).testBit (d*i+j) = v.testBit j := by
  rw [fields_mul]; simpa only [Nat.mul_one] using fields_bit (f:=fun _ => v*1) (fun _ _ => by simpa using h) i j hi hj

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cols_bit {p i j : ℕ} (hp : p<2^420) (hi : i<420) (hj : j<pitch) :
    (p*repeatMask pitch 420).testBit (pitch*i+j)=p.testBit j := by
  rw [repeat_pitch]; exact geombits (hp.trans_le (by decide)) _ _ hi hj

def edges (p d s : ℕ) :=
  (p*repeatMask pitch 420) &&& ((Bands.doubleLow d * repeatMask (pitch+1) 420) >>> 420) &&&
    (Bands.doubleLow s * repeatMask (pitch-1) 420)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_bit {p d s : ℕ} (hp : p<2^420) (hd : d<2^420) (hs : s<2^420) (x y : V) :
    (edges p d s).testBit (pitch*x.val+y.val) =
      (p.testBit y.val && d.testBit (y-x).val && s.testBit (y+x).val) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have dx : Bands.doubleLow d < 2^(pitch+1) := by
    apply Nat.or_lt_two_pow (hd.trans_le (by decide))
    rw [Nat.shiftLeft_eq]; exact (Nat.mul_lt_mul_of_pos_right hd (Nat.two_pow_pos 420)).trans_le (by decide)
  have sx : Bands.doubleLow s < 2^(pitch-1) := by
    apply Nat.or_lt_two_pow (hs.trans_le (by decide))
    rw [Nat.shiftLeft_eq]; exact (Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos 420)).trans_le (by decide)
  simp only [edges,Nat.testBit_and,cols_bit hp hx (show y.val<pitch by exact hy.trans_le (by decide)),
    Nat.testBit_shiftRight,repeat_plus,repeat_minus]
  rw [show 420+(pitch*x.val+y.val)=(pitch+1)*x.val+(420-x.val+y.val) by dsimp [pitch]; omega,
    geombits dx _ _ hx (by dsimp [pitch]; omega),Bands.doubled_read hd (by omega)]
  rw [show pitch*x.val+y.val=(pitch-1)*x.val+(x.val+y.val) by dsimp [pitch]; omega,
    geombits sx _ _ hx (by dsimp [pitch]; omega),Bands.doubled_read hs (by omega)]
  have sub : (420-x.val+y.val)%420=(y-x).val := by
    by_cases h : x=0
    · subst x; simp [Nat.mod_eq_of_lt y.val_lt]
    · let _ : NeZero x := ⟨h⟩
      rw [sub_eq_add_neg,ZMod.val_add,ZMod.val_neg_of_ne_zero,Nat.add_comm]
  rw [sub,ZMod.val_add,Nat.add_comm x.val y.val]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrow {p d s : ℕ} (hp : p<2^420) (i : ℕ) (hi : i<420) : digit pitch i (edges p d s)<2^420 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases small : j<pitch
  · simp only [digit_bit small,edges,Nat.testBit_and,cols_bit hp hi small,
      Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) hj)),Bool.false_and]
  · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos pitch)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_size {p d s : ℕ} (hp : p<2^420) : edges p d s < 2^(pitch*420) := by
  have h : p*repeatMask pitch 420 < 2^(pitch*420) := by
    rw [repeat_pitch,fields_mul]
    apply fields_lt
    intro i _
    simpa only [Nat.mul_one] using hp.trans_le (show 2^420≤2^pitch by decide)
  exact Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt h)

end Fonollosa420.Degree

namespace Fonollosa420.Degree
open Finset Packed

set_option maxHeartbeats 1500000 in
theorem collapse {f : ℕ → ℕ} (hf : ∀ i<420,f i<2) :
    fields pitch 420 f % ((1 <<< (pitch-1))-1) = fields 1 420 f := by
  let m := (1 <<< (pitch-1))-1
  have h : 2^pitch ≡ 2 [MOD m] := by decide +kernel
  have c : fields pitch 420 f ≡ fields 1 420 f [MOD m] := by
    unfold fields
    apply Nat.ModEq.sum (s:=range 420)
    intro i _
    simpa only [pow_mul,one_mul] using (h.pow i).mul_left (f i)
  have small := fields_lt (d:=1) (by simpa only [pow_one] using hf)
  change fields pitch 420 f % m = fields 1 420 f % m at c
  exact c.trans (Nat.mod_eq_of_lt (small.trans_le (show 2^(1*420)≤ m by decide +kernel)))

def mark (v : ℕ) := if v.testBit 420 then 1 else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem readout {f : ℕ → ℕ} (sf : ∀ i<420,f i<2^pitch) :
    ((fields pitch 420 f >>> 420) &&& repeatMask pitch 420) = fields pitch 420 (fun i => mark (f i)) := by
  rw [repeat_pitch]
  have oneSm : (1:ℕ)<2^pitch := by decide
  have mar (i : ℕ) : mark (f i) < 2^pitch := by unfold mark; split <;> decide
  apply fields_ext (by decide) (Nat.and_le_right.trans_lt (fields_lt (fun _ _ => oneSm))) (fun i _ => mar i)
  intro i hi j hj
  rw [Nat.testBit_and,fields_bit (fun _ _ => oneSm) i j hi hj]
  cases j with
  | zero =>
    simp only [Nat.add_zero,Nat.testBit_shiftRight]
    rw [Nat.add_comm,fields_bit sf i 420 hi (by decide)]
    unfold mark; cases (f i).testBit 420 <;> decide
  | succ j =>
    have b : (1:ℕ).testBit (j+1)=false := Nat.testBit_lt_two_pow ((by decide : (1:ℕ)<2^1).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [b,Bool.and_false]
    unfold mark; split <;> simp [b]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flagged {n : ℕ} (lo : 0<n) (sm : n<2^420) : mark (n+full)=1 := by
  have h : n+full ≥ 2^420 := by unfold full; have := Nat.two_pow_pos 420; omega
  have e : n+full < 2^(420+1) := by unfold full; rw [pow_succ]; omega
  simp [mark,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt h e]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem survives_lower {a b n : ℕ} (lo : n.testBit a=true) (hi : n.testBit b=true) (lt : a<b) :
    (n-1).testBit b=true := by
  have hp : 0 < n % 2^b := by
    have hbit : (n % 2^b).testBit a=true := by simp [Nat.testBit_mod_two_pow,lt,lo]
    by_contra! h
    rw [show n%2^b=0 by omega] at hbit
    simp at hbit
  have hlt : n%2^b-1 < 2^b := by have := Nat.mod_lt n (Nat.two_pow_pos b); omega
  have decomp : n-1 = n%2^b-1 + 2^b*(n/2^b) := by have := Nat.mod_add_div n (2^b); omega
  have dv : (n-1)/2^b=n/2^b := by
    rw [decomp,Nat.add_mul_div_left _ _ (Nat.two_pow_pos b),Nat.div_eq_of_lt hlt,Nat.zero_add]
  simpa only [Nat.testBit_eq_decide_div_mod_eq,dv] using hi

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bit_pair {n a b : ℕ} (small : n<2^420) (large : b<420) (lt : a<b)
    (h1 : n.testBit a=true) (h2 : n.testBit b=true) :
    0 < n &&& ((n ||| 2^420)-1) := by
  have one : 0<n := by by_contra! hn; simp [show n=0 by omega] at h1
  have high : n ||| 2^420 = 2^420+n := by
    simpa [Nat.or_comm] using (Nat.two_pow_add_eq_or_of_lt small 1).symm
  have eq : 2^420+n-1=2^420+(n-1) := by omega
  have low := survives_lower h1 h2 lt
  have box : n-1 < 2^420 := by omega
  have first : (2^420+(n-1)).testBit b=(n-1).testBit b := by
    rw [show 2^420+(n-1)=2^420 ||| (n-1) by simpa using Nat.two_pow_add_eq_or_of_lt box 1]
    simp [Nat.testBit_or,show 420≠b by omega]
  have ok : (n &&& ((n ||| 2^420)-1)).testBit b=true := by rw [high,eq,Nat.testBit_and,first,h2,low]; rfl
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn] at ok
  simp at ok

end Fonollosa420.Degree

namespace Fonollosa420.Degree
open Finset Packed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem live_of_pair {p d s : ℕ} (hp : p<2^420) {x a b : V} (px : p.testBit x.val=true)
    (lt : a.val < b.val) (ha : (edges p d s).testBit (pitch*x.val+a.val)=true)
    (hb : (edges p d s).testBit (pitch*x.val+b.val)=true) : (live p d s).testBit x.val=true := by
  let e := edges p d s
  let E := fun i => digit pitch i e
  let ones := repeatMask pitch 420
  let M := fun i => E i &&& ((E i ||| 2^420)-1)
  have hd : 0<pitch := by decide
  have ne (i : ℕ) (hi : i<420) : E i<2^420 := narrow hp i hi
  have se (i : ℕ) (hi : i<420) : E i<2^pitch := (ne i hi).trans_le (by decide)
  have sm (i : ℕ) (hi : i<420) : M i<2^420 := Nat.and_le_left.trans_lt (ne i hi)
  have lsm (i : ℕ) (hi : i<420) : M i<2^pitch := (sm i hi).trans_le (by decide)
  have s2 : (2:ℕ)^420<2^pitch := by decide
  have s1 : (1:ℕ)<2^pitch := by decide
  have erep : e=fields pitch 420 E := reconstruct hd (edge_size hp)
  have rc : ones <<< 420 = fields pitch 420 (fun _ => 2^420) := by
    change repeatMask pitch 420 <<< 420 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,repeat_pitch,fields_mul]; simp
  have raised (i : ℕ) (hi : i<420) : 1 ≤ E i ||| 2^420 := by
    exact (by decide : 1 ≤ (2:ℕ)^420).trans Nat.right_le_or
  have so (i : ℕ) (hi : i<420) : (E i ||| 2^420)-1<2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.or_lt_two_pow (se i hi) s2)
  have many : e &&& ((e ||| (ones <<< 420))-ones) = fields pitch 420 M := by
    rw [erep,rc,fields_or hd se (fun _ _ => s2),show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,
      fields_sub _ _ _ _ raised,fields_and hd se so]
  have ff : full*ones=fields pitch 420 (fun _ => full) := by
    rw [show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,fields_mul]; simp
  have ss (i : ℕ) (hi : i<420) : M i+full<2^pitch := by
    have := sm i hi
    exact (Nat.add_lt_add_of_lt_of_le this (Nat.sub_le (2^420) 1)).trans_le (by decide)
  have re (z : V) (v : e.testBit (pitch*x.val+z.val)=true) : (E x.val).testBit z.val=true := by
    rw [show E x.val = digit pitch x.val e from rfl,digit_bit (z.val_lt.trans_le (by decide)),v]
  have positive : 0<M x.val := bit_pair (ne _ x.val_lt) b.val_lt lt (re _ ha) (re _ hb)
  have mf (i : ℕ) (_ : i<420) : mark (M i+full)<2 := by unfold mark; split <;> decide
  have key : (fields 1 420 (fun i => mark (M i+full))).testBit x.val=true := by
    have shape := fields_bit (d:=1) (f:=fun i => mark (M i+full))
      (fun i hi => by simpa only [pow_one] using mf i hi) x.val 0 x.val_lt (by decide)
    simpa only [one_mul,Nat.add_zero,flagged positive (sm _ x.val_lt),show (1:ℕ).testBit 0=true by decide] using shape
  let z := e &&& ((e ||| (ones <<< 420))-ones)
  let u := ((z + full*ones) >>> 420) &&& repeatMask pitch 420
  change (u % ((1 <<< (pitch-1))-1) &&& p).testBit x.val=true
  dsimp only [u,z]
  rw [many,ff,fields_add,readout ss,collapse mf,Nat.testBit_and,key,px]
  rfl

end Fonollosa420.Degree

namespace Fonollosa420.Degree
open Finset Packed FixedCentres Search Bits Differences

/-- Remove vertices of degree at most one from the sum-and-difference graph. -/
def prune (k p w : ℕ) :=
  let dis := pairs 3 &&& (full ^^^ (w >>> (840*k)))
  let total := full &&& (full ^^^ (w >>> (840*(k+2))))
  live (p &&& full) dis total

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prune_ok {A : Finset V} (bad : Bad A) {T : Finset V} (sz : 3≤T.card) {rs : Rows}
    (go : Good A rs) (mem : ∀ x ∈ T,x∈A ∧ x∉seen rs) {p w k : ℕ} (bits : ∀ y∈T,p.testBit y.val=true)
    {q : V → ℕ} (rep : Bands.Rep (2*k+3) (-(k:V)) q w) (bound : ∀ j, Bound rs j (q j)) :
    ∀ x∈T,(prune k p w).testBit x.val=true := by
  let pool := p &&& full
  let d := pairs 3 &&& (full ^^^ (w >>> (840*k)))
  let s := full &&& (full ^^^ (w >>> (840*(k+2))))
  have pool_lt : pool<2^420 := Nat.and_le_right.trans_lt (by decide : full<2^420)
  have d_lt : d<2^420 := Nat.and_le_left.trans_lt (by decide : pairs 3<2^420)
  have s_lt : s<2^420 := Nat.and_le_left.trans_lt (by decide : full<2^420)
  have full_bit (x : V) : full.testBit x.val=true := (Nat.testBit_two_pow_sub_one 420 x.val).trans (decide_eq_true x.val_lt)
  have bp (y : V) (hy : y∈T) : pool.testBit y.val=true := by simp [pool,Nat.testBit_and,bits y hy,full_bit]
  intro x hx
  obtain ⟨out,step,go',seen'⟩ := advance_ok bad.2.2.2.2 go (mem x hx).1 (mem x hx).2
  have edge (y : V) (hy : y ∈ T.erase x) : (edges pool d s).testBit (pitch*x.val+y.val)=true := by
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    have away : y ∉ seen out := by rw [seen',mem_insert]; exact not_or.mpr ⟨ne,(mem _ my).2⟩
    have zero : Bound rs 1 0 := by simp [Bound]
    have grow := grow_bound go step (j:=1) (l:=q 0) (h:=q 2) (by simpa using bound 0) zero
      (by rw [show (1:V)+1=2 by decide]; exact bound 2)
    have miss := clear bad go' grow (mem y my).1 away
    simp only [FixedCentres.add,Nat.testBit_or,Nat.zero_testBit,Bool.false_or,
      testBit_rot _ (bound _).1,sub_neg_eq_add] at miss
    have hits := Bool.or_eq_false_iff.mp miss
    have pair := Hashed.paired bad (mem x hx).1 (mem y my).1 ne
    rw [testBit_rot _ (by decide)] at pair
    have di : (w >>> (840*k)).testBit (y-x).val=(q 0).testBit (y-x).val := by
      rw [Nat.testBit_shiftRight,rep k (by omega) _ ((y-x).val_lt.trans_le (by decide)),neg_add_cancel,Nat.mod_eq_of_lt (y-x).val_lt]
    have su : (w >>> (840*(k+2))).testBit (y+x).val=(q 2).testBit (y+x).val := by
      have two : -(k:V)+((k+2:ℕ):V)=2 := by push_cast; abel
      rw [Nat.testBit_shiftRight,rep (k+2) (by omega) _ ((y+x).val_lt.trans_le (by decide)),two,Nat.mod_eq_of_lt (y+x).val_lt]
    rw [edge_bit pool_lt d_lt s_lt]
    simp only [d,s,Nat.testBit_and,Nat.testBit_xor,di,su,hits.1,hits.2,full_bit,pair,bp _ my,Bool.xor_false,Bool.and_self]
  have gt : 1<(T.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp gt
  rcases lt_or_gt_of_ne (fun e => ne (ZMod.val_injective 420 e)) with lt|gt
  · exact live_of_pair pool_lt (bp x hx) lt (edge _ ha) (edge _ hb)
  · exact live_of_pair pool_lt (bp x hx) gt (edge _ hb) (edge _ ha)

end Fonollosa420.Degree

namespace Fonollosa420.FourMark
open Finset Search Bits Differences Packed FixedCentres Three TriangleFilter

def adjacent : List V → ℕ
  | [] => full
  | a::ls => rot (pairs 3) a.val &&& adjacent ls

def mask (t : V) (rs : Rows) :=
  rootMask t.val &&& adjacent (keys rs) &&& (full ^^^ forbidden rs)

def ordered (x : V) := (full ^^^ oddMask) ||| (full <<< (x.val+1))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mask_ok {A : Finset V} (bad : Bad A) {t : V} (ar : ∀ y∈A, (rootMask t.val).testBit y.val=true)
    {rs : Rows} (good : Good A rs) {y : V} (hy : y ∈ A) (outside : y ∉ seen rs) :
    (mask t rs).testBit y.val = true := by
  have mem (v : V) (hv : v ∈ keys rs) : v ∈ A ∧ v ≠ y := by
    have hin : v ∈ seen rs := List.mem_toFinset.mpr hv
    exact ⟨good.subset hin,fun e => outside (e ▸ hin)⟩
  have adj (L : List V) (m : ∀ v∈L,v ∈ A ∧ v ≠ y) : (adjacent L).testBit y.val=true := by
    induction L with
    | nil => exact (Nat.testBit_two_pow_sub_one 420 y.val).trans (decide_eq_true y.val_lt)
    | cons a ls ih =>
      obtain ⟨ha,ne⟩ := m _ (List.mem_cons_self ..)
      simp only [adjacent,Nat.testBit_and,Hashed.paired bad ha hy ne.symm,
        ih (fun v hv => m v (List.mem_cons_of_mem _ hv)),Bool.true_and]
  simp only [mask,Nat.testBit_and,Nat.testBit_xor,ar _ hy,adj _ mem,
    forbidden_false bad.2.2.2.2 good hy outside,Bool.xor_false,Bool.true_and,
    full,Nat.testBit_two_pow_sub_one,y.val_lt,decide_true]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ordered_ok {x y : V} (h : y.val%2=1 → x.val<y.val) : (ordered x).testBit y.val=true := by
  simp only [ordered,Nat.testBit_or,Nat.testBit_xor,Nat.testBit_shiftLeft,odd_bit,full,
    Nat.testBit_two_pow_sub_one,y.val_lt,decide_true]
  by_cases he : y.val%2=1
  · have lt := h he
    have small : y.val-(x.val+1)<420 := by have := y.val_lt; omega
    simp [he,show x.val+1≤y.val by omega,small]
  · simp [he]


end Fonollosa420.FourMark

namespace Fonollosa420.Quick
open Finset Search Packed FixedCentres

/-- Iterate set bits. Fail open if the finite iteration bound is reached. -/
def walk (f : ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool
  | 0,p => enough k p
  | n+1,p =>
    if !enough k p then false else
    let rest := p &&& (p-1)
    let x := (Hashed.indices >>> (9*((p ^^^ rest)%421))) &&& 511
    f x rest || walk f k n rest

def choose (k r p : ℕ) (f : ℕ → ℕ → Bool) :=
  if r=0 then walk f k 420 p else
    let idle := p &&& (full ^^^ oddMask)
    walk (fun x q => f x (q ||| idle)) r 420 (p &&& oddMask)


end Fonollosa420.Quick

namespace Fonollosa420.Hashed
open Packed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem odd_shift {p : ℕ} (hp : 0<p) : ∃ k i, p=(2*k+1) <<< i := by
  induction p using Nat.strong_induction_on with
  | h p ih =>
    by_cases odd : p%2=1
    · exact ⟨p/2,0,by rw [Nat.shiftLeft_zero]; omega⟩
    · have even : p%2=0 := by omega
      obtain ⟨k,i,eq⟩ := ih (p/2) (by omega) (by omega)
      refine ⟨k,i+1,?_⟩
      rw [Nat.shiftLeft_eq] at eq ⊢
      rw [pow_succ,← Nat.mul_assoc,← eq]
      omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem low_single {p k i : ℕ} (shape : p=(2*k+1) <<< i) :
    p ^^^ clearLow p = 1 <<< i := by
  let a := 2*k*2^i
  have ha : a= k <<< (i+1) := by dsimp [a]; rw [Nat.shiftLeft_eq,pow_succ]; ring
  have base : p=a+2^i := by rw [shape,Nat.shiftLeft_eq]; dsimp [a]; ring
  have up : p=(k <<< (i+1)) ||| 2^i := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self i)) k,← ha,base]
  have down : p-1=(k <<< (i+1)) ||| (2^i-1) := by
    rw [← Nat.shiftLeft_add_eq_or_of_lt (by have := Nat.two_pow_pos i
                                            have := Nat.pow_lt_pow_right (by decide : 1<2) (Nat.lt_succ_self i)
                                            omega : 2^i-1 < 2^(i+1)) k,← ha,base]
    have := Nat.two_pow_pos i
    omega
  apply Nat.eq_of_testBit_eq
  intro j
  unfold clearLow
  rw [down,up]
  simp only [Nat.testBit_xor,Nat.testBit_and,Nat.testBit_or,Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one,Nat.testBit_two_pow,Nat.one_shiftLeft]
  rcases lt_trichotomy j i with lt|rfl|gt
  · simp [show ¬ i+1≤j by omega,show i≠j by omega,lt]
  · simp
  · simp [show i+1≤j by omega,show i≠j by omega,show ¬ j < i by omega]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem index_matches {p : ℕ} (pos : 0<p) (bound : p<2^420) :
    index p<420 ∧ p ^^^ clearLow p = 1 <<< index p := by
  obtain ⟨k,i,h⟩ := odd_shift pos
  have le : 2^i≤p := by rw [h,Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hi : i<420 := by by_contra! e; exact (Nat.not_le_of_lt bound) ((Nat.pow_le_pow_right (by decide) e).trans le)
  have onlyBit := low_single h
  have ans : index p=i := by
    unfold index; rw [onlyBit,Nat.one_shiftLeft]; exact singleton_index ⟨i,hi⟩
  exact ⟨ans ▸ hi,ans.symm ▸ onlyBit⟩

end Fonollosa420.Hashed

namespace Fonollosa420.Quick
open Finset Packed FixedCentres

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem walk_eq (f : ℕ → ℕ → Bool) (need fuel p : ℕ) (ub : p<2^420) :
    walk f (need+1) fuel p = Hashed.choose (fun x z => f x.val z) need fuel p := by
  induction fuel generalizing p with
  | zero => rfl
  | succ n ih =>
    by_cases yes : enough (need+1) p = true
    · have pos : 0<p := by
        by_contra! neg
        have zp : p=0 := by omega
        subst p
        simp [enough] at yes
      obtain ⟨lt,single⟩ := Hashed.index_matches pos ub
      let i := Hashed.index p
      have hit : p.testBit i=true := by
        have bit := congrArg (fun m => m.testBit i) single
        simp only [Nat.testBit_xor,clearLow,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow] at bit
        change ((p.testBit i) ^^ ((p.testBit i) && (p-1).testBit i)) = decide (i=i) at bit
        cases q : p.testBit i <;> simp_all only [q,Bool.false_and,Bool.xor_false,decide_true,Bool.false_eq_true]
      have rest : p ^^^ (1 <<< i) = clearLow p := by rw [← single,← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
      have ce : (i:V).val=i := ZMod.val_natCast_of_lt lt
      have ok : clearLow p<2^420 := Nat.and_le_left.trans_lt ub
      simp only [walk,Hashed.choose,yes,Bool.not_true,Bool.false_eq_true,if_false]
      change (f i (clearLow p) || walk f (need+1) n (clearLow p)) =
        (if !(decide (i<420) && p.testBit i) then true else f (i:V).val (p ^^^ (1 <<< i)) ||
           Hashed.choose (fun x z => f x.val z) need n (p ^^^ (1 <<< i)))
      have li : decide (i<420)=true := decide_eq_true lt
      simp only [li,hit,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,ce,rest,ih _ ok]
    · have no := Bool.eq_false_iff.mpr yes
      simp only [walk,Hashed.choose,no,Bool.not_false,if_true]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_eq (k r p : ℕ) (ub : p<2^420) (f : ℕ → ℕ → Bool) :
    choose (k+1) r p f = FixedCentres.select k r p (fun x z => f x.val z) := by
  cases r with
  | zero => change walk f (k+1) 420 p = Hashed.choose (fun x z => f x.val z) k 420 p
            exact walk_eq f k 420 p ub
  | succ r =>
    have cap : p &&& oddMask<2^420 := Nat.and_le_left.trans_lt ub
    simp only [choose,FixedCentres.select,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,walk_eq _ r _ _ cap]
end Fonollosa420.Quick

namespace Fonollosa420.Degree.Fast
open Finset Packed FixedCentres Search Bits Differences
def choose (k r p : ℕ) (f : ℕ → ℕ → Bool) :=
  Quick.choose k r (p &&& full) f

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_ok (k r p : ℕ) {T : Finset V} (size : T.card=k+1)
    (req : r ≤ (oddPart T).card) (bits : ∀ y ∈ T, p.testBit y.val=true) (f : ℕ → ℕ → Bool)
    (take : ∀ x ∈ T, ∀ post, (∀ y ∈ T.erase x,post.testBit y.val=true) →
      r-1 ≤ (oddPart (T.erase x)).card → f x.val post=true) : choose (k+1) r p f=true := by
  rw [choose, Quick.choose_eq k r _ (Nat.and_le_right.trans_lt (by decide : full < 2^420))]
  apply FixedCentres.select_ok k r _ size req _ _ take
  intro y hy
  rw [Nat.testBit_and,bits y hy]
  exact (Nat.testBit_two_pow_sub_one 420 y.val).trans (decide_eq_true y.val_lt)

def last (r p : ℕ) := if 1<r then (p &&& oddMask) != 0 else p != 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem last_ok {r p : ℕ} {T : Finset V} (sz : 0<T.card) (req : r-1 ≤ (oddPart T).card)
    (bits : ∀ y∈T,p.testBit y.val=true) : last r p=true := by
  unfold last
  split
  · rename_i two
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(oddPart T).card)
    obtain ⟨mem,odd⟩ := mem_filter.mp hy
    apply bne_iff_ne.mpr
    intro eq
    have hit := congrArg (fun a : ℕ => a.testBit y.val) eq
    simp only [Nat.testBit_and,bits _ mem,odd_bit,odd,decide_true,Bool.and_self,Nat.zero_testBit] at hit
    contradiction
  · obtain ⟨y,hy⟩ := card_pos.mp sz
    apply bne_iff_ne.mpr
    intro eq
    simpa only [eq,Nat.zero_testBit,Bool.false_eq_true] using bits y hy

def run : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => true
  | 1,r,p,_ => cap 1 r p
  | k+2,r,p,w =>
    let cand := if k=1 then prune k p w else p
    if k=1 && !cap 3 r cand then false else choose (k+2) r cand fun x post =>
      let avail := Bands.nextPool post w x k
      if k=0 then last r avail else if !cap (k+1) (r-1) avail then false else
        run (k+1) (r-1) avail (Bands.shifted w x (2*k+1))

def start (k r p : ℕ) (rs : Rows) :=
  run k r p (Bands.pack (fun j => bundle j rs) (2*k-1) (2-(k:V)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem run_ok {A : Finset V} (bad : Bad A) (k : ℕ) {T : Finset V} {rs : Rows}
    (good : Good A rs) (mem : ∀ x ∈ T, x ∈ A ∧ x ∉ seen rs) (size : T.card = k)
    {r p w : ℕ} (req : r ≤ (oddPart T).card) (bits : ∀ y ∈ T,p.testBit y.val = true)
    {q : V → ℕ} (bound : ∀ j, Bound rs j (q j))
    (rep : Bands.Rep (2*k-1) (2-(k:V)) q w) : run k r p w = true := by
  induction k generalizing T rs r p w q with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => exact cap_ok size.ge req bits
    | succ k =>
      let cand := if k=1 then prune k p w else p
      have rep' : Bands.Rep (2*k+3) (-(k:V)) q w := by
        have a : 2*(k+1+1)-1=2*k+3 := by omega
        have b : (2:V)-((k+1+1:ℕ):V)= -(k:V) := by push_cast; ring
        rwa [a,b] at rep
      have cb : ∀ y∈T,cand.testBit y.val=true := by
        dsimp only [cand]
        split
        · rename_i eq
          exact prune_ok bad (by omega) good mem bits rep' bound
        · exact bits
      have gate : (decide (k=1) && !cap 3 r cand)=false := by
        by_cases h : k=1
        · subst k
          simp only [cap_ok size.ge req cb,Bool.not_true,Bool.and_false]
        · simp [h]
      simp only [run,← show cand=(if k=1 then prune k p w else p) from rfl,gate,
        Bool.false_eq_true,if_false]
      apply choose_ok (k+1) _ _ size req cb
      intro x hx post hpost hreq
      obtain ⟨out,step,go',seen'⟩ := advance_ok bad.2.2.2.2 good (mem x hx).1 (mem x hx).2
      have ms : ∀ y ∈ T.erase x, y ∈ A ∧ y ∉ seen out := by
        intro y hy
        obtain ⟨ne,memT⟩ := mem_erase.mp hy
        exact ⟨(mem y memT).1,by rw [seen',mem_insert]; exact not_or.mpr ⟨ne,(mem y memT).2⟩⟩
      have sr : (T.erase x).card = k+1 := by rw [card_erase_of_mem hx,size]; omega
      have ok : ∀ y ∈ T.erase x,(Bands.nextPool post w x.val k).testBit y.val = true := by
        intro y hy
        exact Bands.nextPool_ok bad good (mem x hx).1 (ms y hy).1 (mem_erase.mp hy).1
          (ms y hy).2 go' step rep' bound (hpost y hy)
      by_cases atEnd : k=0
      · subst k
        simp only [if_true]
        exact last_ok (by omega) hreq ok
      simp only [atEnd,if_false]
      have c := cap_ok sr.ge hreq ok
      simp only [c,Bool.not_true,Bool.false_eq_true,if_false]
      apply ih go' ms sr hreq ok (q:=fun j => FixedCentres.add x (q (j-1)) (q j) (q (j+1)))
      · exact fun j => grow_bound good step (bound _) (bound _) (bound _)
      · have eq : 2*(k+1)-1=2*k+1 := by omega
        have eq' : (2:V)-((k+1:ℕ):V)= -(k:V)+1 := by push_cast; ring
        rw [eq,eq']
        exact Bands.shifted_rep (n:=2*k+1) (by convert rep' using 1) (fun j => (bound j).1) x

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem start_ok {A : Finset V} (bad : Bad A) (k : ℕ) {T : Finset V} {rs : Rows}
    (good : Good A rs) (mem : ∀ x ∈ T,x ∈ A ∧ x ∉ seen rs) (size : T.card=k)
    {r p : ℕ} (req : r ≤ (oddPart T).card) (bits : ∀ y ∈ T,p.testBit y.val=true) :
    start k r p rs=true := by
  let Q := fun j => bundle j rs
  have bound : ∀ j, Bound rs j (Q j) := bundle_bound (fun a ha => (good.tracks a ha).1)
  exact run_ok bad k good mem size req bits bound (Bands.pack_rep Q (fun j => (bound j).1) _ _)

end Fonollosa420.Degree.Fast
namespace Fonollosa420.PairScreen
open Packed FixedCentres Search

def plane (rs : Rows) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,p =>
    if p=0 then 0 else
      let x := Hashed.index p
      let row := match advance rs (x:V) with
        | none => 0
        | some st => full ^^^ forbidden st
      (row <<< (1024*x)) ||| plane rs k (clearLow p)

def read (g x : ℕ) := (g >>> (1024*x)) &&& full

end Fonollosa420.PairScreen

/-! Every pair belonging to a genuine completion occurs in the stored directed table. -/
namespace Fonollosa420.PairScreen
open Finset Packed Search FixedCentres

def support (p : ℕ) := (range 420).filter fun i => p.testBit i = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem support_clear {p : ℕ} (pos : 0<p) (ub : p<2^420) :
    support (clearLow p)=(support p).erase (Hashed.index p) ∧ Hashed.index p ∈ support p := by
  obtain ⟨lt,single⟩ := Hashed.index_matches pos ub
  let i := Hashed.index p
  have bit := congrArg (fun m : ℕ => m.testBit i) single
  simp only [Nat.testBit_xor,clearLow,Nat.testBit_and,Nat.one_shiftLeft,Nat.testBit_two_pow] at bit
  change (p.testBit i ^^ (p.testBit i && (p-1).testBit i)) = decide (i=i) at bit
  have hit : p.testBit i=true := by cases h : p.testBit i <;> simp_all only [h,Bool.false_and,Bool.xor_false,decide_true,Bool.false_eq_true]
  have rem : clearLow p=p ^^^ (1 <<< i) := by rw [←single,←Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
  refine ⟨?_,mem_filter.mpr ⟨mem_range.mpr lt,hit⟩⟩
  ext j
  by_cases h : j=i
  · subst j; simp [support,rem,Nat.testBit_xor,Nat.one_shiftLeft,hit,i]
  · simp [support,rem,Nat.testBit_xor,Nat.one_shiftLeft,h,Ne.symm h,i] at *

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem plane_bit {A : Finset V} (bad : Bad A) {rs : Rows} (go : Good A rs)
    {x y : V} (hx : x∈A) (ox : x∉seen rs) (hy : y∈A) (oy : y∉seen rs) (ne : y≠x)
    (fuel p : ℕ) (ub : p<2^420) (cnt : (support p).card≤fuel) (mem : x.val∈support p) :
    (plane rs fuel p).testBit (1024*x.val+y.val)=true := by
  induction fuel generalizing p with
  | zero => have := Finset.card_pos.mpr ⟨_,mem⟩; omega
  | succ n ih =>
    have pos : 0<p := by
      by_contra! h
      have eq : p=0 := by omega
      simpa [eq,support] using mem
    obtain ⟨drop,top⟩ := support_clear pos ub
    simp only [plane, Nat.ne_of_gt pos, if_false,Nat.testBit_or,Bool.or_eq_true]
    by_cases hit : Hashed.index p=x.val
    · left
      obtain ⟨out,step,good,seen'⟩ := advance_ok bad.2.2.2.2 go hx ox
      have away : y∉seen out := by rw [seen',mem_insert]; exact not_or.mpr ⟨ne,oy⟩
      have clear := forbidden_false bad.2.2.2.2 good hy away
      have full_bit := (Nat.testBit_two_pow_sub_one 420 y.val).trans (decide_eq_true y.val_lt)
      simp only [hit,ZMod.natCast_zmod_val,step,Nat.testBit_shiftLeft,
        Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left,Nat.testBit_xor,clear,Bool.xor_false]
      exact full_bit
    · right
      apply ih (clearLow p) (Nat.and_le_left.trans_lt ub)
      · rw [drop,card_erase_of_mem top]; omega
      · rw [drop]; exact mem_erase.mpr ⟨Ne.symm hit,mem⟩

def PairBits (g : ℕ) (T : Finset V) : Prop :=
  ∀ x∈T, ∀ y∈T, y≠x → (read g x.val).testBit y.val=true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem initial {A : Finset V} (bad : Bad A) {rs : Rows} (go : Good A rs) {T : Finset V}
    (mem : ∀x∈T,x∈A ∧ x∉seen rs) {p : ℕ} (ub : p<2^420) (bits : ∀x∈T,p.testBit x.val=true) :
    PairBits (plane rs 420 p) T := by
  intro x hx y hy ne
  have bound : (support p).card≤420 := by
    calc (support p).card ≤ (range 420).card := card_le_card (filter_subset _ _)
         _ = 420 := card_range _
  have hit := plane_bit bad go (mem x hx).1 (mem x hx).2 (mem y hy).1 (mem y hy).2 ne 420 p ub bound
    (mem_filter.mpr ⟨mem_range.mpr x.val_lt,bits x hx⟩)
  simp only [read,Nat.testBit_and,Nat.testBit_shiftRight,hit,Bool.true_and]
  exact (Nat.testBit_two_pow_sub_one 420 y.val).trans (decide_eq_true y.val_lt)

end Fonollosa420.PairScreen

/-! Completeness of the two filtered choices before the three-mark degree test. -/
namespace Fonollosa420.PairScreen
open Finset Search FixedCentres Packed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem layer {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀y∈T,y∈A ∧ y∉seen rs) {x : V} (hx : x∈T)
    {post : ℕ} (bits : ∀y∈T.erase x,post.testBit y.val=true)
    (k w : ℕ) {q : V → ℕ} (bound : ∀j, Bound rs j (q j)) (rep : Bands.Rep (2*k+3) (-(k:V)) q w) :
    ∃ out q', Good A out ∧ (∀y∈T.erase x,y∈A ∧ y∉seen out) ∧
      (∀y∈T.erase x,(Bands.nextPool post w x.val k).testBit y.val=true) ∧
      (∀j, Bound out j (q' j)) ∧ Bands.Rep (2*k+1) (-(k:V)+1) q' (Bands.shifted w x.val (2*k+1)) := by
  obtain ⟨out,step,go',seen'⟩ := advance_ok bad.2.2.2.2 go (mem x hx).1 (mem x hx).2
  have ms : ∀y∈T.erase x,y∈A ∧ y∉seen out := by
    intro y hy
    obtain ⟨ne,my⟩ := mem_erase.mp hy
    exact ⟨(mem y my).1,by rw [seen',mem_insert]; exact not_or.mpr ⟨ne,(mem y my).2⟩⟩
  refine ⟨out,fun j => FixedCentres.add x (q (j-1)) (q j) (q (j+1)),go',ms,?_,?_,?_⟩
  · intro y hy
    exact Bands.nextPool_ok bad go (mem x hx).1 (ms y hy).1 (mem_erase.mp hy).1
      (ms y hy).2 go' step rep bound (bits y hy)
  · exact fun j => grow_bound go step (bound _) (bound _) (bound _)
  · exact Bands.shifted_rep (n:=2*k+1) (by convert rep using 1) (fun j => (bound j).1) x

end Fonollosa420.PairScreen

namespace Fonollosa420.BothWays
open Packed FixedCentres Search

abbrev plane := PairScreen.plane

def column (g x : ℕ) := ((g >>> x) &&& Degree.repeatMask 1024 420) % ((1 <<< 1023)-1)
def read (g x : ℕ) := (g >>> (1024*x)) &&& full &&& column g x

end Fonollosa420.BothWays

/-! Extraction of the transposed relation from a single packed directed table. -/
namespace Fonollosa420.BothWays
open Finset Degree Packed Search

set_option maxRecDepth 8192 in
theorem column_bit (g x : ℕ) (y : V) : (column g x).testBit y.val=g.testBit (1024*y.val+x) := by
  let f := fun i => if g.testBit (pitch*i+x) then 1 else 0
  have small (i : ℕ) : f i<2 := by dsimp [f]; split <;> decide
  have big (i : ℕ) (_ : i<420) : f i<2^pitch := (small i).trans_le (by decide)
  have one : (1:ℕ)<2^pitch := by decide
  let ones := repeatMask pitch 420
  have rep : (g >>> x) &&& ones=fields pitch 420 f := by
    apply fields_ext (by decide) (Nat.and_le_right.trans_lt (show ones<2^(pitch*420) by rw [show ones=fields pitch 420 (fun _ => 1) from repeat_pitch]; exact fields_lt (fun _ _ => one))) big
    intro i hi j hj
    rw [Nat.testBit_and,show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,
      fields_bit (fun _ _ => one) i j hi hj,Nat.testBit_shiftRight]
    cases j with
    | zero => simp only [Nat.add_zero,Nat.add_comm x (pitch*i)]; dsimp [f]; split <;> rename_i h <;> simp_all
    | succ j =>
      have vanish : (1:ℕ).testBit (j+1)=false := Nat.testBit_lt_two_pow
        (Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤j+1 by omega) : 2^1≤2^(j+1))
      rw [vanish,Bool.and_false]
      exact (Nat.testBit_lt_two_pow ((small i).trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show 1≤j+1 by omega) : 2^1≤2^(j+1)))).symm
  change (((g >>> x) &&& ones) % ((1 <<< (pitch-1))-1)).testBit y.val=_
  rw [rep,collapse (fun i _ => small i)]
  have h := fields_bit (d:=1) (f:=f) (fun i _ => by simpa only [pow_one] using small i) y.val 0 y.val_lt (by decide)
  simp only [one_mul,Nat.add_zero] at h
  rw [h]; dsimp [f,pitch]
  have encode (b : Bool) : ((if b then 1 else 0) : ℕ).testBit 0=b := by cases b <;> rfl
  exact encode _

def PairBits (g : ℕ) (T : Finset V) : Prop :=
  ∀ x∈T,∀ y∈T,y≠x → (read g x.val).testBit y.val=true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem initial {A : Finset V} (bad : Bad A) {rs : Rows} (go : Good A rs) {T : Finset V}
    (mem : ∀x∈T,x∈A ∧ x∉seen rs) {p : ℕ} (ub : p<2^420) (bits : ∀x∈T,p.testBit x.val=true) :
    PairBits (plane rs 420 p) T := by
  have g := PairScreen.initial bad go mem ub bits
  intro x hx y hy ne
  have h1 := g x hx y hy ne
  have h2 := g y hy x hx ne.symm
  simp only [PairScreen.read,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h2
  change ((PairScreen.read (plane rs 420 p) x.val) &&& column (plane rs 420 p) x.val).testBit y.val=true
  rw [Nat.testBit_and,column_bit]
  have forward : (PairScreen.read (plane rs 420 p) x.val).testBit y.val=true := h1
  rw [forward,h2.1]; rfl

end Fonollosa420.BothWays

namespace Fonollosa420.PackedFifth
open Packed FixedCentres Search

open BothWays (plane read)
def extra (m : ℕ) (x : V) := Bands.pack (fun j => Bits.rot m (j*x).val) 7 (-2)

end Fonollosa420.PackedFifth

namespace Fonollosa420.PackedFifth
open Finset Search FixedCentres Packed Bits Differences
open BothWays (plane read PairBits initial)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem join_bound {rs : Rows} {j : V} {q m : ℕ} {x : V} (hq : Bound rs j q)
    (hx : (x,m) ∈ rs) (hm : m<2^420) : Bound rs j (q ||| rot m (j*x).val) := by
  refine ⟨Nat.or_lt_two_pow hq.1 (rot_lt m hm _),?_⟩
  intro z hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with left|right
  · exact hq.2 z left
  · exact ⟨(x,m),hx,by simpa only [testBit_rot _ hm] using right⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem join_rep {n : ℕ} {b x : V} {q : V→ℕ} {w m : ℕ}
    (h : Bands.Rep n b q w) (hm : m<2^420) :
    Bands.Rep n b (fun j => q j ||| rot m (j*x).val)
      (w ||| Bands.pack (fun j => rot m (j*x).val) n b) := by
  intro i hi t ht
  simp only [Nat.testBit_or,h i hi t ht,
    Bands.pack_rep (fun j => rot m (j*x).val) (fun _ => rot_lt _ hm _) n b i hi t ht]

end Fonollosa420.PackedFifth

namespace Fonollosa420.CachedEdges
open Packed FixedCentres Search

open BothWays (plane read)
def allow (w j : ℕ) := full &&& (full ^^^ (w >>> (840*j)))
def many (p e : ℕ) :=
  let ones := Degree.repeatMask 1024 420
  let z := e &&& ((e ||| (ones <<< 420))-ones)
  ((((z+full*ones) >>> 420) &&& ones) % ((1 <<< 1023)-1)) &&& p

def three (base back ahead x r p v : ℕ) :=
  let e := (p*Degree.repeatMask 1024 420) &&& base &&& (back >>> (420-x)) &&& (ahead >>> x)
  let live := many p e
  if !cap 3 r live then false else Degree.Fast.choose 3 r live fun y post =>
    let f := Bands.nextPool post v y 1
    cap 2 (r-1) f && Degree.Fast.run 2 (r-1) f (Bands.shifted v y 3)

end Fonollosa420.CachedEdges

namespace Fonollosa420.CachedEdges
open Finset Packed Degree

/- Two true entries in a packed row suffice for the degree test, regardless of
the method used to produce the packed adjacency matrix. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem many_of_pair {p e : ℕ} (size : e<2^(pitch*420))
    (skinny : ∀ i, i<420 → digit pitch i e < 2^420)
    {x a b : V} (px : p.testBit x.val=true) (lt : a.val < b.val)
    (ha : e.testBit (pitch*x.val+a.val)=true)
    (hb : e.testBit (pitch*x.val+b.val)=true) : (many p e).testBit x.val=true := by
  let E := fun i => digit pitch i e
  let ones := repeatMask pitch 420
  let M := fun i => E i &&& ((E i ||| 2^420)-1)
  have hd : 0<pitch := by decide
  have ne (i : ℕ) (hi : i<420) : E i<2^420 := skinny i hi
  have se (i : ℕ) (hi : i<420) : E i<2^pitch := (ne i hi).trans_le (by decide)
  have sm (i : ℕ) (hi : i<420) : M i<2^420 := Nat.and_le_left.trans_lt (ne i hi)
  have lsm (i : ℕ) (hi : i<420) : M i<2^pitch := (sm i hi).trans_le (by decide)
  have s2 : (2:ℕ)^420<2^pitch := by decide
  have s1 : (1:ℕ)<2^pitch := by decide
  have erep : e=fields pitch 420 E := reconstruct hd size
  have rc : ones <<< 420 = fields pitch 420 (fun _ => 2^420) := by
    change repeatMask pitch 420 <<< 420 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,repeat_pitch,fields_mul]; simp
  have raised (i : ℕ) (hi : i<420) : 1 ≤ E i ||| 2^420 := by
    exact (by decide : 1 ≤ (2:ℕ)^420).trans Nat.right_le_or
  have so (i : ℕ) (hi : i<420) : (E i ||| 2^420)-1<2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.or_lt_two_pow (se i hi) s2)
  have many : e &&& ((e ||| (ones <<< 420))-ones) = fields pitch 420 M := by
    rw [erep,rc,fields_or hd se (fun _ _ => s2),show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,
      fields_sub _ _ _ _ raised,fields_and hd se so]
  have ff : full*ones=fields pitch 420 (fun _ => full) := by
    rw [show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,fields_mul]; simp
  have ss (i : ℕ) (hi : i<420) : M i+full<2^pitch := by
    have := sm i hi
    exact (Nat.add_lt_add_of_lt_of_le this (Nat.sub_le (2^420) 1)).trans_le (by decide)
  have re (z : V) (v : e.testBit (pitch*x.val+z.val)=true) : (E x.val).testBit z.val=true := by
    rw [show E x.val = digit pitch x.val e from rfl,digit_bit (z.val_lt.trans_le (by decide)),v]
  have positive : 0<M x.val := bit_pair (ne _ x.val_lt) b.val_lt lt (re _ ha) (re _ hb)
  have mf (i : ℕ) (_ : i<420) : mark (M i+full)<2 := by unfold mark; split <;> decide
  have key : (fields 1 420 (fun i => mark (M i+full))).testBit x.val=true := by
    have shape := fields_bit (d:=1) (f:=fun i => mark (M i+full))
      (fun i hi => by simpa only [pow_one] using mf i hi) x.val 0 x.val_lt (by decide)
    simpa only [one_mul,Nat.add_zero,flagged positive (sm _ x.val_lt),show (1:ℕ).testBit 0=true by decide] using shape
  let z := e &&& ((e ||| (ones <<< 420))-ones)
  let u := ((z + full*ones) >>> 420) &&& repeatMask pitch 420
  change (u % ((1 <<< (pitch-1))-1) &&& p).testBit x.val=true
  dsimp only [u,z]
  rw [many,ff,fields_add,readout ss,collapse mf,Nat.testBit_and,key,px]
  rfl


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem double_edge_bit {d s : ℕ} (hd : d<2^420) (hs : s<2^420)
    (x : V) (k : ℕ) (hk : k<840) :
    (Bands.doubleLow (edges full d s)).testBit (pitch*x.val+k) =
      (d.testBit ((k:V)-x).val && s.testBit ((k:V)+x).val) := by
  let e := edges full d s
  let E := fun i => digit pitch i e
  have nf (i : ℕ) (hi : i<420) : E i<2^420 := narrow (by decide : full<2^420) i hi
  have sf (i : ℕ) (hi : i<420) : E i<2^pitch := (nf i hi).trans_le (by decide)
  have xt (i : ℕ) (hi : i<420) : 2^420*E i < 2^pitch := by
    exact (Nat.mul_lt_mul_of_pos_left (nf i hi) (by decide)).trans_le (by decide)
  have sz (i : ℕ) (hi : i<420) : Bands.doubleLow (E i)<2^pitch := by
    apply Nat.or_lt_two_pow (sf i hi)
    simpa only [Nat.shiftLeft_eq,Nat.mul_comm] using xt i hi
  have decomp : e=fields pitch 420 E := reconstruct (by decide) (edge_size (by decide : full<2^420))
  have dup : Bands.doubleLow e=fields pitch 420 (fun i => Bands.doubleLow (E i)) := by
    rw [Bands.doubleLow,decomp,Nat.shiftLeft_eq,Nat.mul_comm,fields_mul,
      fields_or (by decide) sf xt]
    apply congrArg (fields pitch 420); funext i
    simp only [Bands.doubleLow,Nat.shiftLeft_eq,Nat.mul_comm]
  change (Bands.doubleLow e).testBit (pitch*x.val+k)=_
  rw [dup,fields_bit sz _ _ x.val_lt (hk.trans (by decide)),Bands.doubled_read (nf x.val x.val_lt) hk]
  have val : (k:V).val=k%420 := ZMod.val_natCast _ _
  change (digit pitch x.val e).testBit (k%420)=_
  rw [←val,digit_bit ((k:V).val_lt.trans_le (by decide))]
  change (edges full d s).testBit (pitch*x.val+(k:V).val)=_
  rw [edge_bit (by decide) hd hs]
  simp only [full,Nat.testBit_two_pow_sub_one,(k:V).val_lt,decide_true,Bool.true_and]

end Fonollosa420.CachedEdges

/-! Reading a cached pair row after adjoining the sixth mark. -/
namespace Fonollosa420.CachedEdges
open Finset Packed Degree Search Bits Differences FixedCentres

def baseWord (w g : ℕ) := edges full (pairs 3 &&& allow w 2) (allow w 4) &&& g
def backWord (w : ℕ) := Bands.doubleLow (edges full (allow w 1) (allow w 3))
def aheadWord (w : ℕ) := Bands.doubleLow (edges full (allow w 3) (allow w 5))
def edgeWord (p w g x : ℕ) :=
  (p*repeatMask pitch 420) &&& baseWord w g &&& (backWord w >>> (420-x)) &&& (aheadWord w >>> x)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allow_small (w i : ℕ) : allow w i<2^420 := Nat.and_le_left.trans_lt (by decide : full<2^420)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allow_bit {q : V→ℕ} {w : ℕ} (rep : Bands.Rep 7 (-2) q w)
    {i : ℕ} (hi : i<7) (z : V) :
    (allow w i).testBit z.val = ! (q (-2+(i:V))).testBit z.val := by
  have fullpos : full.testBit z.val=true := (Nat.testBit_two_pow_sub_one 420 z.val).trans (decide_eq_true z.val_lt)
  rw [allow,Nat.testBit_and,Nat.testBit_xor,fullpos,Nat.testBit_shiftRight,rep i hi z.val (z.val_lt.trans (by decide)),Nat.mod_eq_of_lt z.val_lt]
  cases (q (-2+(i:V))).testBit z.val <;> rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem pair_misses {A : Finset V} (bad : Bad A) {rs : Rows} (go : Good A rs) {y z : V}
    (hy : y∈A) (yo : y∉seen rs) (hz : z∈A) (zo : z∉seen rs) (ne : z≠y)
    {q : V→ℕ} (bound : ∀ j, Bound rs j (q j)) :
    (pairs 3).testBit (z-y).val=true ∧ (q 0).testBit (z-y).val=false ∧ (q 2).testBit (z+y).val=false := by
  obtain ⟨out,step,good,sn⟩ := advance_ok bad.2.2.2.2 go hy yo
  have away : z∉seen out := by rw [sn,mem_insert]; exact not_or.mpr ⟨ne,zo⟩
  have zero : Bound rs 1 0 := by simp [Bound]
  have grow := grow_bound go step (j:=1) (l:=q 0) (h:=q 2) (by simpa using bound 0) zero
    (by rw [show (1:V)+1=2 by decide]; exact bound 2)
  have miss := clear bad good grow hz away
  simp only [FixedCentres.add,Nat.testBit_or,Nat.zero_testBit,Bool.false_or,
    testBit_rot _ (bound _).1,sub_neg_eq_add] at miss
  have pair := Hashed.paired bad hy hz ne
  rw [testBit_rot _ (by decide)] at pair
  exact ⟨pair,Bool.or_eq_false_iff.mp miss⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_survives {q : V→ℕ} {w g p : ℕ} (rep : Bands.Rep 7 (-2) q w)
    (ub : ∀ j, q j<2^420) (hp : p<2^420) {x y z : V} (pz : p.testBit z.val=true)
    (gg : g.testBit (pitch*y.val+z.val)=true) (pair : (pairs 3).testBit (z-y).val=true)
    (diff : (FixedCentres.add x (q (-1)) (q 0) (q 1)).testBit (z-y).val=false)
    (sum : (FixedCentres.add x (q 1) (q 2) (q 3)).testBit (z+y).val=false) :
    (edgeWord p w g x.val).testBit (pitch*y.val+z.val)=true := by
  have F (v : V) : full.testBit v.val=true := (Nat.testBit_two_pow_sub_one 420 v.val).trans (decide_eq_true v.val_lt)
  have h1 : ((420-x.val+z.val : ℕ):V)=z-x := by
    push_cast [Nat.cast_sub x.val_lt.le]; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    change (0:V)-x+z=z-x; abel
  have h2 : ((x.val+z.val:ℕ):V)=x+z := by push_cast; simp
  have hu : 420-x.val+z.val<840 := by have := z.val_lt; omega
  have hv : x.val+z.val<840 := by have := x.val_lt; have := z.val_lt; omega
  simp only [FixedCentres.add,Nat.testBit_or,testBit_rot _ (ub _),sub_neg_eq_add,Bool.or_eq_false_iff] at diff sum
  simp only [edgeWord,baseWord,Nat.testBit_and,cols_bit hp y.val_lt (z.val_lt.trans_le (by decide)),pz,
    Nat.testBit_shiftRight,backWord,aheadWord,
    show 420-x.val+(pitch*y.val+z.val)=pitch*y.val+(420-x.val+z.val) by omega,
    show x.val+(pitch*y.val+z.val)=pitch*y.val+(x.val+z.val) by omega,
    edge_bit (by decide : full<2^420) (Nat.and_le_right.trans_lt (allow_small w 2)) (allow_small w 4), F,
    double_edge_bit (allow_small w 1) (allow_small w 3) y _ hu,
    double_edge_bit (allow_small w 3) (allow_small w 5) y _ hv,
    h1,h2,gg,pair,allow_bit rep (by decide : 1<7),allow_bit rep (by decide : 2<7),
    allow_bit rep (by decide : 3<7),allow_bit rep (by decide : 4<7),allow_bit rep (by decide : 5<7)]
  change _ = true
  norm_num only at *
  simp only [show z-x-y=(z-y)-x by abel,show z-x+y=(z+y)-x by abel,show x+z-y=(z-y)+x by abel,show x+z+y=(z+y)+x by abel,
    diff.1.1,diff.1.2,diff.2,sum.1.1,sum.1.2,sum.2,Bool.not_false,Bool.true_and,
    Bool.and_true,Nat.testBit_and,pair] <;> decide

end Fonollosa420.CachedEdges

/-! The three remaining marks have two neighbours in every cached row. -/
namespace Fonollosa420.CachedEdges
open Finset Packed Degree Search Bits Differences FixedCentres

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_shape {p : ℕ} (hp : p<2^420) (w g x : ℕ) :
    edgeWord p w g x < 2^(pitch*420) ∧
      ∀ i, i<420 → digit pitch i (edgeWord p w g x)<2^420 := by
  have high : p*repeatMask pitch 420 < 2^(pitch*420) := by
    rw [repeat_pitch,fields_mul]
    exact fields_lt (fun _ _ => by simpa only [Nat.mul_one] using hp.trans_le (show 2^420≤2^pitch by decide))
  refine ⟨Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt high)),?_⟩
  intro i hi
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases small : j<pitch
  · simp only [digit_bit small,edgeWord,Nat.testBit_and,cols_bit hp hi small,
      Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) hj)),Bool.false_and]
  · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos pitch)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem gate_bits {A : Finset V} (bad : Bad A) {rs : Rows} (go : Good A rs)
    {x : V} (hx : x∈A) (xo : x∉seen rs) {T : Finset V} (size : 3≤T.card)
    (mem : ∀y∈T, y∈A ∧ y∉seen rs ∧ y≠x)
    {g w p : ℕ} (pairsT : BothWays.PairBits g T) (hp : p<2^420) (bits : ∀y∈T,p.testBit y.val=true)
    {q : V→ℕ} (bd : ∀j,Bound rs j (q j)) (rep : Bands.Rep 7 (-2) q w) :
    ∀y∈T, (many p (edgeWord p w g x.val)).testBit y.val=true := by
  obtain ⟨out,step,good,sn⟩ := advance_ok bad.2.2.2.2 go hx xo
  have away (y : V) (hy : y∈T) : y∉seen out := by
    rw [sn,mem_insert]; exact not_or.mpr ⟨(mem y hy).2.2,(mem y hy).2.1⟩
  let Q := fun j : V => FixedCentres.add x (q (j-1)) (q j) (q (j+1))
  have newbd (j : V) : Bound out j (Q j) := grow_bound go step (bd _) (bd _) (bd _)
  have eq0 : Q 0 = FixedCentres.add x (q (-1)) (q 0) (q 1) := by simp [Q]
  have eq2 : Q 2 = FixedCentres.add x (q 1) (q 2) (q 3) := by unfold Q; norm_num
  have edge (y : V) (hy : y∈T) (z : V) (hz : z∈T) (ne : z≠y) :
      (edgeWord p w g x.val).testBit (pitch*y.val+z.val)=true := by
    have hits := pair_misses bad good (mem y hy).1 (away y hy) (mem z hz).1 (away z hz) ne newbd
    rw [eq0,eq2] at hits
    have pair := pairsT y hy z hz ne
    simp only [BothWays.read,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at pair
    exact edge_survives rep (fun j => (bd j).1) hp (bits z hz) pair.1.1 hits.1 hits.2.1 hits.2.2
  obtain ⟨high,skinny⟩ := edge_shape hp w g x.val
  intro y hy
  have more : 1 < (T.erase y).card := by rw [card_erase_of_mem hy]; omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp more
  obtain ⟨ay,ma⟩ := mem_erase.mp ha
  obtain ⟨by',mb⟩ := mem_erase.mp hb
  rcases lt_or_gt_of_ne (fun e => ne (ZMod.val_injective 420 e)) with lt|gt
  · exact many_of_pair high skinny (bits y hy) lt (edge y hy a ma ay) (edge y hy b mb by')
  · exact many_of_pair high skinny (bits y hy) gt (edge y hy b mb by') (edge y hy a ma ay)

end Fonollosa420.CachedEdges

namespace Fonollosa420.MatrixSearch
open Finset Packed Degree Search Bits Differences FixedCentres CachedEdges

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem three_ok {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀ y∈T,y∈A ∧ y∉seen rs) (size : T.card=3)
    {base back ahead x r p w : ℕ} (quota : r≤(oddPart T).card)
    (bs : ∀y∈T,(many p ((p*repeatMask 1024 420) &&& base &&& (back >>> (420-x)) &&& (ahead >>> x))).testBit y.val=true)
    {q : V→ℕ} (bd : ∀j,Bound rs j (q j)) (rep : Bands.Rep 5 (-1) q w) :
    three base back ahead x r p w=true := by
  unfold three
  simp only [cap_ok size.ge quota bs,Bool.not_true,Bool.false_eq_true,if_false]
  apply Degree.Fast.choose_ok 2 _ _ size quota bs
  intro y hy post hpost hreq
  obtain ⟨out,q',go',ms,vb,bd',rp⟩ := PairScreen.layer bad go mem hy hpost 1 w bd rep
  have sr : (T.erase y).card=2 := by rw [card_erase_of_mem hy,size]
  have rr : Bands.Rep (2*2-1) (2-((2:ℕ):V)) q' (Bands.shifted w y.val 3) := by convert rp using 1 <;> decide
  have term := Degree.Fast.run_ok bad 2 go' ms sr hreq vb bd' rr
  rw [cap_ok sr.ge hreq vb,term]; rfl

end Fonollosa420.MatrixSearch

namespace Fonollosa420.SymmetricRows
open Packed FixedCentres Search

def symmetric (g : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,p =>
    if p=0 then 0 else
      let x := Hashed.index p
      (BothWays.read g x <<< (1024*x)) ||| symmetric g k (clearLow p)
def make (rs : Rows) (p : ℕ) := symmetric (BothWays.plane rs 420 p) 420 p

end Fonollosa420.SymmetricRows

/-! Collect the intersection of the two directed rows once per four-mark prefix. -/
namespace Fonollosa420.SymmetricRows
open Finset Search Packed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem store_bit {g : ℕ} {T : Finset V} (pairs : BothWays.PairBits g T)
    {x y : V} (hx : x∈T) (hy : y∈T) (ne : y≠x) (k p : ℕ) (ub : p<2^420)
    (cnt : (PairScreen.support p).card≤k) (inside : x.val∈PairScreen.support p) :
    (symmetric g k p).testBit (1024*x.val+y.val)=true := by
  induction k generalizing p with
  | zero => have := card_pos.mpr ⟨_,inside⟩; omega
  | succ k ih =>
    have pos : 0<p := by
      by_contra! z
      have eq : p=0 := by omega
      simpa [eq,PairScreen.support] using inside
    obtain ⟨drop,top⟩ := PairScreen.support_clear pos ub
    simp only [symmetric,Nat.ne_of_gt pos,if_false,Nat.testBit_or,Bool.or_eq_true]
    by_cases h : Hashed.index p=x.val
    · left
      simp only [h,Nat.testBit_shiftLeft,Nat.le_add_right,decide_true,Bool.true_and,Nat.add_sub_cancel_left]
      exact pairs x hx y hy ne
    · right
      exact ih _ (Nat.and_le_left.trans_lt ub) (by rw [drop,card_erase_of_mem top]; omega)
        (by rw [drop]; exact mem_erase.mpr ⟨Ne.symm h,inside⟩)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem initial {A : Finset V} (bad : Bad A) {rs : Rows} (go : Good A rs) {T : Finset V}
    (mem : ∀x∈T,x∈A ∧ x∉seen rs) {p : ℕ} (ub : p<2^420) (bits : ∀x∈T,p.testBit x.val=true) :
    PairScreen.PairBits (make rs p) T ∧ BothWays.PairBits (make rs p) T := by
  have pg := BothWays.initial bad go mem ub bits
  have cnt : (PairScreen.support p).card≤420 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have raw {x y : V} (hx : x∈T) (hy : y∈T) (ne : y≠x) :
      (make rs p).testBit (1024*x.val+y.val)=true :=
    store_bit pg hx hy ne 420 p ub cnt (mem_filter.mpr ⟨mem_range.mpr x.val_lt,bits x hx⟩)
  have F (y : V) : full.testBit y.val=true := (Nat.testBit_two_pow_sub_one 420 y.val).trans (decide_eq_true y.val_lt)
  constructor
  · intro x hx y hy ne
    simp only [PairScreen.read,Nat.testBit_and,Nat.testBit_shiftRight,raw hx hy ne,F,Bool.and_self]
  · intro x hx y hy ne
    simp only [BothWays.read,Nat.testBit_and,Nat.testBit_shiftRight,BothWays.column_bit,raw hx hy ne,raw hy hx ne.symm,F,Bool.and_self]

end Fonollosa420.SymmetricRows

namespace Fonollosa420.PackedChoice
open Packed FixedCentres Search

abbrev make := SymmetricRows.make
abbrev read := PairScreen.read
abbrev allow := CachedEdges.allow
abbrev three := CachedEdges.three

def ones := Degree.repeatMask 1024 420
def orderedRows :=
  ((full ^^^ oddMask)*ones) ||| ((full*ones) ^^^ (2*Degree.repeatMask 1025 420 - ones))
def clearRows (e : ℕ) := e &&& ((e ||| (ones <<< 420))-ones)
def marked (e : ℕ) := ((((e+full*ones) >>> 420) &&& ones) % ((1 <<< 1023)-1))
def four (g _a r p w : ℕ) :=
  let base := Degree.edges full (pairs 3 &&& allow w 2) (allow w 4) &&& g
  let back := Bands.doubleLow (Degree.edges full (allow w 1) (allow w 3))
  let ahead := Bands.doubleLow (Degree.edges full (allow w 3) (allow w 5))
  let e := p*ones &&& base &&& orderedRows
  let roots := p &&& oddMask &&& marked (clearRows (clearRows e))
  let choice := if 1<r then roots &&& marked (e &&& (oddMask*ones)) else roots
  Degree.Fast.choose 1 0 choice fun x _ =>
    let f := (e >>> (1024*x)) &&& full
    three base back ahead x (r-1) f (Bands.shifted w x 5)

abbrev extra := PackedFifth.extra

def start (k r p : ℕ) (rs : Rows) :=
  let w := Bands.pack (fun j => bundle j rs) (2*k-1) (2-(k:V))
  let g := make rs p
  Degree.Fast.choose 5 r p fun x post =>
    let f := Bands.nextPool post w x 3 &&& read g x
    cap 4 (r-1) f && match fresh (x:V) (keys rs) with
      | none => false
      | some m => four g x (r-1) f (Bands.shifted w x 7 ||| extra m (x:V))
end Fonollosa420.PackedChoice

/-! Bit layout of the remaining rows after choosing the least remaining odd mark. -/
namespace Fonollosa420.PackedChoice
open Finset Packed Degree Search FixedCentres
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fullRow (i j : V) (m : ℕ) (h : m<2^420) :
    (m*ones).testBit (pitch*i.val+j.val) = m.testBit j.val :=
  cols_bit h i.val_lt (j.val_lt.trans_le (by decide))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lower_rep : 2*repeatMask 1025 420 - ones = fields pitch 420 (fun i => 2^(i+1)-1) := by
  have diagonal : repeatMask 1025 420=fields pitch 420 (fun i => 2^i) := by
    change repeatMask (pitch+1) 420=_
    rw [repeat_plus]; unfold fields
    apply sum_congr rfl
    intro i _
    rw [Nat.one_mul,Nat.add_mul,Nat.one_mul,pow_add,Nat.mul_comm]
  rw [diagonal,fields_mul,show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,
    fields_sub _ _ _ _ (fun i _ => by have := Nat.two_pow_pos i; omega)]
  apply congrArg (fields pitch 420); funext i; rw [pow_succ,Nat.mul_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ordered_bit {i j : V} (later : j.val%2=1 → i.val<j.val) :
    orderedRows.testBit (pitch*i.val+j.val)=true := by
  have small (k : ℕ) (hk : k<420) : 2^(k+1)-1 < 2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (show k+1<pitch by unfold pitch; omega))
  have fullV : full.testBit j.val=true := (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true j.val_lt)
  have ev : full ^^^ oddMask < 2^420 := Nat.xor_lt_two_pow (by decide) (by decide)
  rw [orderedRows,Nat.testBit_or,Bool.or_eq_true]
  by_cases hj : j.val%2=1
  · right
    rw [Nat.testBit_xor,fullRow i j _ (by decide),fullV,lower_rep,
      fields_bit small _ _ i.val_lt (j.val_lt.trans_le (by decide)),Nat.testBit_two_pow_sub_one]
    simpa using later hj
  · left
    rw [fullRow i j _ ev,Nat.testBit_xor,fullV,odd_bit]; simp [hj]

def rowDegreeMask (p w g : ℕ) := p*ones &&& CachedEdges.baseWord w g &&& orderedRows

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tail_bit {p w g : ℕ} {q : V→ℕ} (rep : Bands.Rep 7 (-2) q w) (hp : p<2^420)
   {x y : V} (py : p.testBit y.val=true) (gp : g.testBit (pitch*x.val+y.val)=true)
   (later : y.val%2=1 → x.val<y.val) (neigh : (pairs 3).testBit (y-x).val=true)
   (diff : (q 0).testBit (y-x).val=false) (total : (q 2).testBit (y+x).val=false) :
   (rowDegreeMask p w g).testBit (pitch*x.val+y.val)=true := by
  have F : full.testBit y.val=true := (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
  simp only [rowDegreeMask,CachedEdges.baseWord,Nat.testBit_and,fullRow x y _ hp,py,
    edge_bit (by decide : full<2^420) (Nat.and_le_right.trans_lt (CachedEdges.allow_small w 2)) (CachedEdges.allow_small w 4),F,
    CachedEdges.allow_bit rep (by decide : 2<7),CachedEdges.allow_bit rep (by decide : 4<7),gp,ordered_bit later,neigh]
  norm_num only
  simp [diff,total]

end Fonollosa420.PackedChoice

/-! Removing one or two set bits independently in each packed row. -/
namespace Fonollosa420.PackedChoice
open Finset Packed Degree

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem clear_scalar {m : ℕ} (hm : m<2^420) : m &&& ((m ||| 2^420)-1) = clearLow m := by
  by_cases h : m=0
  · simp [h,clearLow]
  have step : m ||| 2^420 = 2^420+m := by simpa [Nat.or_comm] using (Nat.two_pow_add_eq_or_of_lt hm 1).symm
  have pos := Nat.pos_of_ne_zero h
  have pred : 2^420+m-1=2^420+(m-1) := by omega
  have small : m-1<2^420 := by omega
  rw [step,pred,show 2^420+(m-1)=2^420 ||| (m-1) by simpa using Nat.two_pow_add_eq_or_of_lt small 1]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [clearLow,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases cmp : 420=j
  · subst j; rw [Nat.testBit_lt_two_pow hm]; rfl
  · simp [cmp]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleared {f : ℕ→ℕ} (nf : ∀i,i<420 → f i<2^420) :
    clearRows (fields pitch 420 f) = fields pitch 420 (fun i => clearLow (f i)) := by
  have hd : 0<pitch := by decide
  have se (i : ℕ) (hi : i<420) : f i<2^pitch := (nf i hi).trans_le (by decide)
  have s2 : (2:ℕ)^420<2^pitch := by decide
  have rc : ones <<< 420 = fields pitch 420 (fun _ => 2^420) := by
    change repeatMask pitch 420 <<< 420 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,repeat_pitch,fields_mul]; simp
  have raised (i : ℕ) (_ : i<420) : 1 ≤ f i ||| 2^420 := (by decide : 1 ≤ (2:ℕ)^420).trans Nat.right_le_or
  have so (i : ℕ) (hi : i<420) : (f i ||| 2^420)-1<2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.or_lt_two_pow (se i hi) s2)
  rw [clearRows,rc,fields_or hd se (fun _ _ => s2),show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,
    fields_sub _ _ _ _ raised,fields_and hd se so]
  unfold fields
  exact sum_congr rfl (fun i hi => by dsimp only; rw [clear_scalar (nf i (mem_range.mp hi))])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mark_pos {f : ℕ→ℕ} (nf : ∀i,i<420 → f i<2^420)
    (x : V) (pos : 0<f x.val) : (marked (fields pitch 420 f)).testBit x.val=true := by
  have ff : full*ones=fields pitch 420 (fun _ => full) := by
    rw [show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,fields_mul]; simp
  have ss (i : ℕ) (hi : i<420) : f i+full<2^pitch :=
    (Nat.add_lt_add_of_lt_of_le (nf i hi) (Nat.sub_le (2^420) 1)).trans_le (by decide)
  have mf (i : ℕ) (_ : i<420) : mark (f i+full)<2 := by unfold mark; split <;> decide
  unfold marked; rw [ff,fields_add]; change (((fields pitch 420 (fun i => f i+full) >>> 420) &&& repeatMask pitch 420) % ((1 <<< (pitch-1))-1)).testBit x.val=true
  rw [readout ss,collapse mf]
  have shape := fields_bit (d:=1) (f:=fun i => mark (f i+full))
    (fun i hi => by simpa only [pow_one] using mf i hi) x.val 0 x.val_lt (by decide)
  simpa only [one_mul,Nat.add_zero,flagged pos (nf _ x.val_lt),show (1:ℕ).testBit 0=true by decide] using shape

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem support_pos {m : ℕ} (yes : 0<(PairScreen.support m).card) : 0 < m := by
  by_contra! z
  simpa [show m=0 by omega,PairScreen.support] using yes

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem three_marks {f : ℕ→ℕ} (nf : ∀i,i<420 → f i<2^420) {x : V}
    (three : 3≤(PairScreen.support (f x.val)).card) :
    (marked (clearRows (clearRows (fields pitch 420 f)))).testBit x.val=true := by
  have lim (i : ℕ) (hi : i<420) : clearLow (f i)<2^420 := Nat.and_le_left.trans_lt (nf i hi)
  rw [cleared nf,cleared lim]
  apply mark_pos (fun i hi => Nat.and_le_left.trans_lt (lim i hi))
  let m := f x.val
  have pos : 0 < m := support_pos (by omega : 0<(PairScreen.support (f x.val)).card)
  have drop {p : ℕ} (pp : 0<p) (ub : p<2^420) : (PairScreen.support (clearLow p)).card=(PairScreen.support p).card-1 := by
    obtain ⟨eq,hit⟩ := PairScreen.support_clear pp ub
    rw [eq,card_erase_of_mem hit]
  have d1 := drop pos (nf x.val x.val_lt)
  have r1 : 0<(PairScreen.support (clearLow m)).card := by dsimp [m] at *; omega
  have d2 := drop (support_pos r1) (lim x.val x.val_lt)
  apply support_pos
  change 0 < (PairScreen.support (clearLow (clearLow m))).card
  rw [d2,d1]
  change 0 < (PairScreen.support (f x.val)).card - 1 - 1
  omega

end Fonollosa420.PackedChoice

namespace Fonollosa420.PackedChoice
open Finset Packed Degree Search FixedCentres

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem layout {p : ℕ} (hp : p<2^420) (w g : ℕ) :
    rowDegreeMask p w g=fields pitch 420 (fun i => digit pitch i (rowDegreeMask p w g)) ∧
      ∀i,i<420 → digit pitch i (rowDegreeMask p w g)<2^420 := by
  have hi : p*ones<2^(pitch*420) := by
    change p*repeatMask pitch 420<_
    rw [repeat_pitch,fields_mul]
    exact fields_lt (fun _ _ => by simpa only [Nat.mul_one] using hp.trans_le (show 2^420≤2^pitch by decide))
  refine ⟨reconstruct (by decide) (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt hi)),?_⟩
  intro i li
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases small : j<pitch
  · change (digit pitch i (p*repeatMask pitch 420 &&& _ &&& _)).testBit j=false
    simp only [digit_bit small,Nat.testBit_and,cols_bit hp li small,Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) hj)),Bool.false_and]
  · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos pitch)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_root {e : ℕ} {f : ℕ→ℕ} (shape : e=fields pitch 420 f) (nf : ∀i,i<420 → f i<2^420)
    {T : Finset V} (size : 3≤T.card) {r p : ℕ} {x : V} (px : p.testBit x.val=true)
    (odd : x.val%2=1) (quota : r-1≤(oddPart T).card)
    (edge : ∀y∈T,e.testBit (pitch*x.val+y.val)=true) :
    (if 1<r then (p &&& oddMask &&& marked (clearRows (clearRows e))) &&& marked (e &&& (oddMask*ones))
       else p &&& oddMask &&& marked (clearRows (clearRows e))).testBit x.val=true := by
  have lim (i : ℕ) (hi : i<420) := (nf i hi).trans_le (show 2^420≤2^pitch by decide)
  have F (y : V) (hy : y∈T) : (f x.val).testBit y.val=true := by
    simpa only [shape,fields_bit lim _ _ x.val_lt (y.val_lt.trans_le (by decide))] using edge y hy
  have sub : T.image ZMod.val ⊆ PairScreen.support (f x.val) := by
    intro n hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr y.val_lt,F y hy⟩
  have c : 3≤(PairScreen.support (f x.val)).card := by
    have := card_le_card sub
    rw [card_image_of_injective _ (ZMod.val_injective 420)] at this; omega
  have root := three_marks nf c
  have b : (p &&& oddMask &&& marked (clearRows (clearRows e))).testBit x.val=true := by
    simp only [shape,Nat.testBit_and,px,odd_bit,odd,decide_true,root,Bool.and_self]
  split
  · rename_i manyOdd
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(oddPart T).card)
    obtain ⟨m,yo⟩ := mem_filter.mp hy
    have form : oddMask*ones=fields pitch 420 (fun _ => oddMask) := by
      rw [show ones=fields pitch 420 (fun _ => 1) from repeat_pitch,fields_mul]; simp
    have sf (i : ℕ) (hi : i<420) : f i &&& oddMask < 2^420 := Nat.and_le_left.trans_lt (nf i hi)
    have pos : 0 < f x.val &&& oddMask := by
      have bit : (f x.val &&& oddMask).testBit y.val=true := by simp only [Nat.testBit_and,F y m,odd_bit,yo,decide_true,Bool.and_self]
      by_contra! z
      simpa [show f x.val &&& oddMask=0 by omega] using bit
    rw [Nat.testBit_and,b,shape,form,fields_and (by decide) lim (fun _ _ => by decide : ∀ i<420, oddMask<2^pitch),mark_pos sf x pos]
    rfl
  · exact b

end Fonollosa420.PackedChoice

/-! A four-mark completion contains a least remaining odd residue. Its ordered
row contains all three other residues and every remaining odd mark. -/
namespace Fonollosa420.PackedChoice
open Finset Packed Degree Search FixedCentres CachedEdges

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem four_ok {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀y∈T,y∈A ∧ y∉seen rs) (size : T.card=4) {g a r p w : ℕ}
    (pairsT : BothWays.PairBits g T) (need : 0<r) (quota : r≤(oddPart T).card)
    (hp : p<2^420) (bits : ∀y∈T,p.testBit y.val=true)
    {q : V→ℕ} (bd : ∀j,Bound rs j (q j)) (rep : Bands.Rep 7 (-2) q w) : four g a r p w=true := by
  obtain ⟨x,hxo,low⟩ := exists_min_image (oddPart T) ZMod.val (card_pos.mp (need.trans_le quota))
  obtain ⟨hx,odd⟩ := mem_filter.mp hxo
  let e := rowDegreeMask p w g
  let row := (e >>> (1024*x.val)) &&& full
  obtain ⟨shape,narrow⟩ := layout hp w g
  have edge (y : V) (hy : y∈T.erase x) : e.testBit (pitch*x.val+y.val)=true := by
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    have adj := pairsT x hx y m ne
    simp only [BothWays.read,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at adj
    have later (ho : y.val%2=1) : x.val<y.val := lt_of_le_of_ne (low y (mem_filter.mpr ⟨m,ho⟩))
      (fun eq => ne (ZMod.val_injective 420 eq.symm))
    obtain ⟨pa,di,su⟩ := pair_misses bad go (mem x hx).1 (mem x hx).2 (mem y m).1 (mem y m).2 ne bd
    exact tail_bit rep hp (bits y m) adj.1.1 later pa di su
  have bs (y : V) (hy : y∈T.erase x) : row.testBit y.val=true := by
    simp only [row,Nat.testBit_and,Nat.testBit_shiftRight,show 1024=pitch from rfl,edge y hy,Bool.true_and]
    exact (Nat.testBit_two_pow_sub_one 420 y.val).trans (decide_eq_true y.val_lt)
  have sr : (T.erase x).card=3 := by rw [card_erase_of_mem hx,size]
  have or' : oddPart (T.erase x)=(oddPart T).erase x := by ext z; simp [oddPart,and_assoc]
  have req : r-1≤(oddPart (T.erase x)).card := by rw [or',card_erase_of_mem hxo]; omega
  let roots := p &&& oddMask &&& marked (clearRows (clearRows e))
  let choice := if 1<r then roots &&& marked (e &&& (oddMask*ones)) else roots
  have hit : choice.testBit x.val=true := choose_root shape narrow sr.ge (bits x hx) odd req edge
  unfold four
  apply Degree.Fast.choose_ok 0 0 choice (T:={x}) (by simp) (Nat.zero_le _) (by simpa only [mem_singleton,forall_eq] using hit)
  intro v hv _ _ _
  have eq : v=x := mem_singleton.mp hv
  subst v
  have restricted : BothWays.PairBits g (T.erase x) := fun y hy z hz => pairsT y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
  have keep := gate_bits bad go (mem x hx).1 (mem x hx).2 sr.ge (fun y hy =>
    ⟨(mem y (mem_erase.mp hy).2).1,(mem y (mem_erase.mp hy).2).2,(mem_erase.mp hy).1⟩) restricted
    (show row<2^420 from Nat.and_le_right.trans_lt (by decide : full<2^420)) bs bd rep
  obtain ⟨out,q',go',ms,_,bd',rp⟩ := PairScreen.layer bad go mem hx bs 2 w bd rep
  have rr : Bands.Rep 5 (-1) q' (Bands.shifted w x.val 5) := by convert rp using 1 <;> decide
  exact MatrixSearch.three_ok bad go' ms sr (base:=baseWord w g) (back:=backWord w) (ahead:=aheadWord w)
    (x:=x.val) req keep bd' rr

end Fonollosa420.PackedChoice

namespace Fonollosa420.PackedChoice
open Finset Search Packed FixedCentres Bits Differences
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem start_ok {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀y∈T,y∈A ∧ y∉seen rs) (size : T.card=5) {r p : ℕ}
    (one : 1<r) (ub : p<2^420) (quota : r≤(oddPart T).card) (bits : ∀y∈T,p.testBit y.val=true) :
    start 5 r p rs=true := by
  let Q := fun j => bundle j rs
  have bound : ∀j,Bound rs j (Q j) := bundle_bound (fun a ha => (go.tracks a ha).1)
  let w := Bands.pack Q 9 (-3)
  have rep : Bands.Rep 9 (-3) Q w := Bands.pack_rep Q (fun j => (bound j).1) _ _
  let g := make rs p
  obtain ⟨pg,both⟩ := SymmetricRows.initial bad go mem ub bits
  unfold start
  apply Degree.Fast.choose_ok 4 _ _ size quota bits
  intro x hx post hpost hreq
  obtain ⟨out,step,go',se⟩ := advance_ok bad.2.2.2.2 go (mem x hx).1 (mem x hx).2
  have ms (y : V) (hy : y∈T.erase x) : y∈A ∧ y∉seen out := by
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    exact ⟨(mem y m).1,by rw [se,mem_insert]; exact not_or.mpr ⟨ne,(mem y m).2⟩⟩
  have vb (y : V) (hy : y∈T.erase x) := Bands.nextPool_ok bad go (mem x hx).1
    (ms y hy).1 (mem_erase.mp hy).1 (ms y hy).2 go' step (k:=3) rep bound (hpost y hy)
  let f := Bands.nextPool post w x.val 3 &&& read g x.val
  have vf (y : V) (hy : y∈T.erase x) : f.testBit y.val=true := by
    simp only [f,Nat.testBit_and,vb y hy,Bool.true_and]
    exact pg x hx y (mem_erase.mp hy).2 (mem_erase.mp hy).1
  have sr : (T.erase x).card=4 := by rw [card_erase_of_mem hx,size]
  obtain ⟨m,freshEq,hm⟩ := fresh_ok bad.2.2.2.2 (mem x hx).1 go.nodup
    (show (keys rs).toFinset ⊆ A.erase x from fun y hy => mem_erase.mpr
      ⟨fun e => (mem x hx).2 (e ▸ hy),go.subset hy⟩)
  have member : (x,m)∈out := by unfold advance at step; simp [freshEq] at step; rw [←step]; exact .head _
  let q' := fun j : V => FixedCentres.add x (Q (j-1)) (Q j) (Q (j+1))
  have old (j : V) : Bound out j (q' j) := grow_bound go step (bound _) (bound _) (bound _)
  have bd (j : V) := PackedFifth.join_bound (old j) member hm.1
  have shifted := Bands.shifted_rep (n:=7) (by convert rep using 1) (fun j => (bound j).1) x
  have rr : Bands.Rep 7 (-2) (fun j => q' j ||| rot m (j*x).val) (Bands.shifted w x.val 7 ||| extra m x) := by
    apply PackedFifth.join_rep (x:=x) _ hm.1
    convert shifted using 1 <;> decide
  have keep : BothWays.PairBits g (T.erase x) := fun y hy z hz =>
    both y (mem_erase.mp hy).2 z (mem_erase.mp hz).2
  have boundF : f<2^420 := Nat.and_le_right.trans_lt (Nat.and_le_right.trans_lt (by decide : full<2^420))
  have term := four_ok bad go' ms sr (a:=x.val) keep (by omega : 0<r-1) hreq boundF vf bd rr
  simp only [ZMod.natCast_zmod_val,freshEq]
  change (cap 4 (r-1) f && four g x.val (r-1) f (Bands.shifted w x.val 7 ||| extra m x))=true
  rw [cap_ok sr.ge hreq vf,term]; rfl


end Fonollosa420.PackedChoice

namespace Fonollosa420.PackedChoiceBoard
open FourMark
open Finset Search Bits Differences Packed FixedCentres Three TriangleFilter

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem root_small : ∀ t : V, rootMask t.val < 2^420 := by decide +kernel

def board (t x : V) : Bool := Id.run do
  if x.val%2≠1 then return false
  let some fi := advance [] 0 | return false
  let some se := advance fi 3 | return false
  let some th := advance se t | return false
  let p := mask t th
  if !p.testBit x.val then return false
  let some fo := advance th x | return false
  let left := p &&& ordered x &&& mask t fo
  if !cap 5 (3-t.val%2) left then return false
  return PackedChoice.start 5 (3-t.val%2) left fo

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem from_bad {A : Finset V} (bad : Bad A) (minor : (A.filter fun a => a.val%2=0).card≤4)
    (h3 : (3:V)∈A) {t : V} (ht : t∈A) (non : π3 t≠0)
    (allow : ∀ y∈A,(rootMask t.val).testBit y.val=true) : ∃ x, board t x=true := by
  have empty : Good A [] := ⟨by simp [keys],by simp [seen,keys],by simp⟩
  obtain ⟨fi,ef,gf,sf⟩ := advance_ok bad.2.2.2.2 empty bad.2.1 (by simp [seen,keys])
  obtain ⟨se,es,gs,ss⟩ := advance_ok bad.2.2.2.2 gf h3 (by rw [sf]; decide)
  have ne0 : t≠0 := fun e => non (by simp [e])
  have ne3 : t≠3 := fun e => non (by rw [e]; decide)
  have outside : t ∉ seen se := by rw [ss,sf]; simpa [seen,keys] using And.intro ne3 ne0
  obtain ⟨th,et,gt,st⟩ := advance_ok bad.2.2.2.2 gs ht outside
  let T := A \ seen th
  have sz : T.card = 6 := by
    rw [card_sdiff_of_subset gt.subset,bad.1,st,ss,sf]
    simp [seen,keys,ne3,ne0,show (3:V)≠0 by decide]
  have allOdds : 5≤(oddPart A).card := by
    have sum := A.card_filter_add_card_filter_not (fun y => y.val%2=0)
    have eq : A.filter (fun y => ¬y.val%2=0)=oddPart A := by ext y; simp [oddPart]
    rw [eq,bad.1] at sum
    omega
  have sc : (oddPart (seen th)).card = 1+t.val%2 := by
    rw [st,ss,sf]
    have threeOdd : (3:V).val%2=1 := by decide
    have zeroEven : ¬(0:V).val%2=1 := by decide
    change ((insert t (insert 3 (insert 0 (∅ : Finset V)))).filter (fun v : V => v.val%2=1)).card = _
    simp only [filter_insert,filter_empty,zeroEven,threeOdd,if_false,if_true]
    by_cases e : t.val%2=1
    · simp [e,ne3]
    · simp [show t.val%2=0 by omega]
  have oa : oddPart T = oddPart A \ oddPart (seen th) := by
    ext v
    simp only [oddPart,T,mem_sdiff,mem_filter]
    tauto
  have subsetOdd : oddPart (seen th) ⊆ oddPart A := filter_subset_filter _ gt.subset
  have ot : 4-t.val%2 ≤ (oddPart T).card := by
    rw [oa,card_sdiff_of_subset subsetOdd,sc]
    omega
  obtain ⟨x,hx,low⟩ := exists_min_image (oddPart T) ZMod.val
    (card_pos.mp (by have := Nat.mod_lt t.val (by decide : 0<2); omega))
  obtain ⟨hxT,xodd⟩ := mem_filter.mp hx
  obtain ⟨hxA,xout⟩ := mem_sdiff.mp hxT
  obtain ⟨fo,ex,gx,sx⟩ := advance_ok bad.2.2.2.2 gt hxA xout
  have ok : ∀ y ∈ T.erase x,(mask t th &&& ordered x &&& mask t fo).testBit y.val = true := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    obtain ⟨ha,ho⟩ := mem_sdiff.mp m
    have a := mask_ok bad allow gt ha ho
    have b := mask_ok bad allow gx ha (by rw [sx,mem_insert]; exact not_or.mpr ⟨ne,ho⟩)
    have c := ordered_ok (x:=x) (y:=y) (fun yo => lt_of_le_of_ne (low y (mem_filter.mpr ⟨m,yo⟩))
      (fun eq => ne (ZMod.val_injective 420 eq.symm)))
    simp only [Nat.testBit_and,a,b,c,Bool.true_and]
  have sz' : (T.erase x).card=5 := by rw [card_erase_of_mem hxT,sz]
  have or' : oddPart (T.erase x) = (oddPart T).erase x := by ext z; simp [oddPart,and_assoc]
  have req : 3-t.val%2 ≤ (oddPart (T.erase x)).card := by rw [or',card_erase_of_mem hx]; omega
  have first : mask t th < 2^420 := Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt (root_small t))
  have lim : mask t th &&& ordered x &&& mask t fo < 2^420 :=
    Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt first)
  have go := PackedChoice.start_ok bad gx (T:=T.erase x) (fun y hy => by
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    obtain ⟨ha,ho⟩ := mem_sdiff.mp m
    exact ⟨ha,by rw [sx,mem_insert]; exact not_or.mpr ⟨ne,ho⟩⟩) sz' (by have := Nat.mod_lt t.val (by decide : 0<2); omega) lim req ok
  exact ⟨x,by simp [board,xodd,ef,es,et,ex,mask_ok bad allow gt hxA xout,cap_ok sz'.ge req ok,go]⟩

end Fonollosa420.PackedChoiceBoard


namespace Fonollosa420.PackedChoiceBoard
def Row (t : ℕ) := ∀ x : V, board (t:V) x=false

def Sector (t b w : ℕ) := ∀ i : Fin w, board (t:V) (b+i.val : ℕ)=false

theorem from_sectors (t w n : ℕ) (hw : 0<w) (eq : w*n=420)
    (h : ∀ j : Fin n, Sector t (w*j.val) w) : Row t := by
  intro x
  let j : Fin n := ⟨x.val/w,(Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm,eq]; exact x.val_lt)⟩
  let i : Fin w := ⟨x.val%w,Nat.mod_lt _ hw⟩
  have e : w*j.val+i.val=x.val := Nat.div_add_mod _ _
  simpa only [e,ZMod.natCast_zmod_val] using h j i

theorem original_of_rows (h : ∀ t ∈ Three.labels, Row t) : Host420 := by
  apply reduction
  intro A bad minority three t ht labels nz least
  obtain ⟨x,yes⟩ := from_bad bad minority three ht nz (fun y hy =>
    Three.TriangleFilter.allowed bad three ht least (Three.TriangleFilter.rows _ labels) hy)
  have no := h _ labels x
  rw [ZMod.natCast_zmod_val] at no
  exact Bool.noConfusion (no.symm.trans yes)
end Fonollosa420.PackedChoiceBoard


namespace Fonollosa420.PackedChoiceBoard
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_0 : Sector 5 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_1 : Sector 5 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_2 : Sector 5 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_3 : Sector 5 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_4 : Sector 5 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_5 : Sector 5 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_6 : Sector 5 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_7 : Sector 5 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_8 : Sector 5 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_9 : Sector 5 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_10 : Sector 5 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_11 : Sector 5 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_12 : Sector 5 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_13 : Sector 5 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_14 : Sector 5 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_15 : Sector 5 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_16 : Sector 5 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_17 : Sector 5 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_18 : Sector 5 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_19 : Sector 5 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_20 : Sector 5 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_21 : Sector 5 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_22 : Sector 5 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_23 : Sector 5 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_24 : Sector 5 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_25 : Sector 5 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_26 : Sector 5 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_27 : Sector 5 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_28 : Sector 5 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block5_29 : Sector 5 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row5 : Row 5 := from_sectors 5 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block5_0
  · exact block5_1
  · exact block5_2
  · exact block5_3
  · exact block5_4
  · exact block5_5
  · exact block5_6
  · exact block5_7
  · exact block5_8
  · exact block5_9
  · exact block5_10
  · exact block5_11
  · exact block5_12
  · exact block5_13
  · exact block5_14
  · exact block5_15
  · exact block5_16
  · exact block5_17
  · exact block5_18
  · exact block5_19
  · exact block5_20
  · exact block5_21
  · exact block5_22
  · exact block5_23
  · exact block5_24
  · exact block5_25
  · exact block5_26
  · exact block5_27
  · exact block5_28
  · exact block5_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_0 : Sector 7 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_1 : Sector 7 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_2 : Sector 7 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_3 : Sector 7 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_4 : Sector 7 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_5 : Sector 7 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_6 : Sector 7 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_7 : Sector 7 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_8 : Sector 7 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_9 : Sector 7 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_10 : Sector 7 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_11 : Sector 7 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_12 : Sector 7 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_13 : Sector 7 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_14 : Sector 7 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_15 : Sector 7 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_16 : Sector 7 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_17 : Sector 7 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_18 : Sector 7 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_19 : Sector 7 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_20 : Sector 7 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_21 : Sector 7 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_22 : Sector 7 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_23 : Sector 7 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_24 : Sector 7 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_25 : Sector 7 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_26 : Sector 7 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_27 : Sector 7 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_28 : Sector 7 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block7_29 : Sector 7 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7 : Row 7 := from_sectors 7 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block7_0
  · exact block7_1
  · exact block7_2
  · exact block7_3
  · exact block7_4
  · exact block7_5
  · exact block7_6
  · exact block7_7
  · exact block7_8
  · exact block7_9
  · exact block7_10
  · exact block7_11
  · exact block7_12
  · exact block7_13
  · exact block7_14
  · exact block7_15
  · exact block7_16
  · exact block7_17
  · exact block7_18
  · exact block7_19
  · exact block7_20
  · exact block7_21
  · exact block7_22
  · exact block7_23
  · exact block7_24
  · exact block7_25
  · exact block7_26
  · exact block7_27
  · exact block7_28
  · exact block7_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row8 : Row 8 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row10 : Row 10 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_0 : Sector 25 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_1 : Sector 25 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_2 : Sector 25 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_3 : Sector 25 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_4 : Sector 25 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_5 : Sector 25 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_6 : Sector 25 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_7 : Sector 25 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_8 : Sector 25 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_9 : Sector 25 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_10 : Sector 25 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_11 : Sector 25 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_12 : Sector 25 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_13 : Sector 25 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_14 : Sector 25 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_15 : Sector 25 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_16 : Sector 25 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_17 : Sector 25 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_18 : Sector 25 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_19 : Sector 25 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_20 : Sector 25 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_21 : Sector 25 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_22 : Sector 25 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_23 : Sector 25 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_24 : Sector 25 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_25 : Sector 25 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_26 : Sector 25 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_27 : Sector 25 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_28 : Sector 25 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block25_29 : Sector 25 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row25 : Row 25 := from_sectors 25 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block25_0
  · exact block25_1
  · exact block25_2
  · exact block25_3
  · exact block25_4
  · exact block25_5
  · exact block25_6
  · exact block25_7
  · exact block25_8
  · exact block25_9
  · exact block25_10
  · exact block25_11
  · exact block25_12
  · exact block25_13
  · exact block25_14
  · exact block25_15
  · exact block25_16
  · exact block25_17
  · exact block25_18
  · exact block25_19
  · exact block25_20
  · exact block25_21
  · exact block25_22
  · exact block25_23
  · exact block25_24
  · exact block25_25
  · exact block25_26
  · exact block25_27
  · exact block25_28
  · exact block25_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row28 : Row 28 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_0 : Sector 35 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_1 : Sector 35 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_2 : Sector 35 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_3 : Sector 35 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_4 : Sector 35 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_5 : Sector 35 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_6 : Sector 35 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_7 : Sector 35 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_8 : Sector 35 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_9 : Sector 35 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_10 : Sector 35 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_11 : Sector 35 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_12 : Sector 35 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_13 : Sector 35 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_14 : Sector 35 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_15 : Sector 35 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_16 : Sector 35 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_17 : Sector 35 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_18 : Sector 35 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_19 : Sector 35 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_20 : Sector 35 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_21 : Sector 35 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_22 : Sector 35 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_23 : Sector 35 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_24 : Sector 35 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_25 : Sector 35 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_26 : Sector 35 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_27 : Sector 35 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_28 : Sector 35 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block35_29 : Sector 35 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row35 : Row 35 := from_sectors 35 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block35_0
  · exact block35_1
  · exact block35_2
  · exact block35_3
  · exact block35_4
  · exact block35_5
  · exact block35_6
  · exact block35_7
  · exact block35_8
  · exact block35_9
  · exact block35_10
  · exact block35_11
  · exact block35_12
  · exact block35_13
  · exact block35_14
  · exact block35_15
  · exact block35_16
  · exact block35_17
  · exact block35_18
  · exact block35_19
  · exact block35_20
  · exact block35_21
  · exact block35_22
  · exact block35_23
  · exact block35_24
  · exact block35_25
  · exact block35_26
  · exact block35_27
  · exact block35_28
  · exact block35_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row38 : Row 38 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_0 : Sector 49 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_1 : Sector 49 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_2 : Sector 49 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_3 : Sector 49 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_4 : Sector 49 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_5 : Sector 49 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_6 : Sector 49 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_7 : Sector 49 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_8 : Sector 49 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_9 : Sector 49 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_10 : Sector 49 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_11 : Sector 49 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_12 : Sector 49 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_13 : Sector 49 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_14 : Sector 49 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_15 : Sector 49 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_16 : Sector 49 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_17 : Sector 49 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_18 : Sector 49 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_19 : Sector 49 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_20 : Sector 49 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_21 : Sector 49 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_22 : Sector 49 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_23 : Sector 49 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_24 : Sector 49 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_25 : Sector 49 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_26 : Sector 49 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_27 : Sector 49 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_28 : Sector 49 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block49_29 : Sector 49 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row49 : Row 49 := from_sectors 49 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block49_0
  · exact block49_1
  · exact block49_2
  · exact block49_3
  · exact block49_4
  · exact block49_5
  · exact block49_6
  · exact block49_7
  · exact block49_8
  · exact block49_9
  · exact block49_10
  · exact block49_11
  · exact block49_12
  · exact block49_13
  · exact block49_14
  · exact block49_15
  · exact block49_16
  · exact block49_17
  · exact block49_18
  · exact block49_19
  · exact block49_20
  · exact block49_21
  · exact block49_22
  · exact block49_23
  · exact block49_24
  · exact block49_25
  · exact block49_26
  · exact block49_27
  · exact block49_28
  · exact block49_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row52 : Row 52 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_0 : Sector 55 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_1 : Sector 55 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_2 : Sector 55 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_3 : Sector 55 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_4 : Sector 55 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_5 : Sector 55 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_6 : Sector 55 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_7 : Sector 55 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_8 : Sector 55 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_9 : Sector 55 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_10 : Sector 55 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_11 : Sector 55 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_12 : Sector 55 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_13 : Sector 55 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_14 : Sector 55 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_15 : Sector 55 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_16 : Sector 55 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_17 : Sector 55 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_18 : Sector 55 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_19 : Sector 55 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_20 : Sector 55 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_21 : Sector 55 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_22 : Sector 55 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_23 : Sector 55 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_24 : Sector 55 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_25 : Sector 55 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_26 : Sector 55 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_27 : Sector 55 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_28 : Sector 55 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block55_29 : Sector 55 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row55 : Row 55 := from_sectors 55 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block55_0
  · exact block55_1
  · exact block55_2
  · exact block55_3
  · exact block55_4
  · exact block55_5
  · exact block55_6
  · exact block55_7
  · exact block55_8
  · exact block55_9
  · exact block55_10
  · exact block55_11
  · exact block55_12
  · exact block55_13
  · exact block55_14
  · exact block55_15
  · exact block55_16
  · exact block55_17
  · exact block55_18
  · exact block55_19
  · exact block55_20
  · exact block55_21
  · exact block55_22
  · exact block55_23
  · exact block55_24
  · exact block55_25
  · exact block55_26
  · exact block55_27
  · exact block55_28
  · exact block55_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_0 : Sector 58 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_1 : Sector 58 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_2 : Sector 58 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_3 : Sector 58 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_4 : Sector 58 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_5 : Sector 58 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_6 : Sector 58 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_7 : Sector 58 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_8 : Sector 58 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_9 : Sector 58 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_10 : Sector 58 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_11 : Sector 58 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_12 : Sector 58 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_13 : Sector 58 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_14 : Sector 58 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_15 : Sector 58 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_16 : Sector 58 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_17 : Sector 58 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_18 : Sector 58 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_19 : Sector 58 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_20 : Sector 58 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_21 : Sector 58 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_22 : Sector 58 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_23 : Sector 58 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_24 : Sector 58 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_25 : Sector 58 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_26 : Sector 58 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_27 : Sector 58 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_28 : Sector 58 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block58_29 : Sector 58 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row58 : Row 58 := from_sectors 58 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block58_0
  · exact block58_1
  · exact block58_2
  · exact block58_3
  · exact block58_4
  · exact block58_5
  · exact block58_6
  · exact block58_7
  · exact block58_8
  · exact block58_9
  · exact block58_10
  · exact block58_11
  · exact block58_12
  · exact block58_13
  · exact block58_14
  · exact block58_15
  · exact block58_16
  · exact block58_17
  · exact block58_18
  · exact block58_19
  · exact block58_20
  · exact block58_21
  · exact block58_22
  · exact block58_23
  · exact block58_24
  · exact block58_25
  · exact block58_26
  · exact block58_27
  · exact block58_28
  · exact block58_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_0 : Sector 65 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_1 : Sector 65 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_2 : Sector 65 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_3 : Sector 65 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_4 : Sector 65 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_5 : Sector 65 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_6 : Sector 65 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_7 : Sector 65 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_8 : Sector 65 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_9 : Sector 65 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_10 : Sector 65 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_11 : Sector 65 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_12 : Sector 65 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_13 : Sector 65 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_14 : Sector 65 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_15 : Sector 65 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_16 : Sector 65 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_17 : Sector 65 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_18 : Sector 65 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_19 : Sector 65 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_20 : Sector 65 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_21 : Sector 65 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_22 : Sector 65 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_23 : Sector 65 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_24 : Sector 65 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_25 : Sector 65 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_26 : Sector 65 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_27 : Sector 65 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_28 : Sector 65 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block65_29 : Sector 65 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row65 : Row 65 := from_sectors 65 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block65_0
  · exact block65_1
  · exact block65_2
  · exact block65_3
  · exact block65_4
  · exact block65_5
  · exact block65_6
  · exact block65_7
  · exact block65_8
  · exact block65_9
  · exact block65_10
  · exact block65_11
  · exact block65_12
  · exact block65_13
  · exact block65_14
  · exact block65_15
  · exact block65_16
  · exact block65_17
  · exact block65_18
  · exact block65_19
  · exact block65_20
  · exact block65_21
  · exact block65_22
  · exact block65_23
  · exact block65_24
  · exact block65_25
  · exact block65_26
  · exact block65_27
  · exact block65_28
  · exact block65_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row68 : Row 68 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_0 : Sector 77 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_1 : Sector 77 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_2 : Sector 77 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_3 : Sector 77 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_4 : Sector 77 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_5 : Sector 77 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_6 : Sector 77 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_7 : Sector 77 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_8 : Sector 77 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_9 : Sector 77 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_10 : Sector 77 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_11 : Sector 77 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_12 : Sector 77 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_13 : Sector 77 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_14 : Sector 77 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_15 : Sector 77 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_16 : Sector 77 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_17 : Sector 77 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_18 : Sector 77 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_19 : Sector 77 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_20 : Sector 77 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_21 : Sector 77 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_22 : Sector 77 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_23 : Sector 77 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_24 : Sector 77 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_25 : Sector 77 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_26 : Sector 77 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_27 : Sector 77 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_28 : Sector 77 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block77_29 : Sector 77 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row77 : Row 77 := from_sectors 77 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block77_0
  · exact block77_1
  · exact block77_2
  · exact block77_3
  · exact block77_4
  · exact block77_5
  · exact block77_6
  · exact block77_7
  · exact block77_8
  · exact block77_9
  · exact block77_10
  · exact block77_11
  · exact block77_12
  · exact block77_13
  · exact block77_14
  · exact block77_15
  · exact block77_16
  · exact block77_17
  · exact block77_18
  · exact block77_19
  · exact block77_20
  · exact block77_21
  · exact block77_22
  · exact block77_23
  · exact block77_24
  · exact block77_25
  · exact block77_26
  · exact block77_27
  · exact block77_28
  · exact block77_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row80 : Row 80 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_0 : Sector 85 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_1 : Sector 85 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_2 : Sector 85 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_3 : Sector 85 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_4 : Sector 85 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_5 : Sector 85 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_6 : Sector 85 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_7 : Sector 85 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_8 : Sector 85 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_9 : Sector 85 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_10 : Sector 85 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_11 : Sector 85 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_12 : Sector 85 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_13 : Sector 85 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_14 : Sector 85 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_15 : Sector 85 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_16 : Sector 85 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_17 : Sector 85 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_18 : Sector 85 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_19 : Sector 85 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_20 : Sector 85 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_21 : Sector 85 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_22 : Sector 85 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_23 : Sector 85 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_24 : Sector 85 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_25 : Sector 85 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_26 : Sector 85 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_27 : Sector 85 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_28 : Sector 85 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block85_29 : Sector 85 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row85 : Row 85 := from_sectors 85 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block85_0
  · exact block85_1
  · exact block85_2
  · exact block85_3
  · exact block85_4
  · exact block85_5
  · exact block85_6
  · exact block85_7
  · exact block85_8
  · exact block85_9
  · exact block85_10
  · exact block85_11
  · exact block85_12
  · exact block85_13
  · exact block85_14
  · exact block85_15
  · exact block85_16
  · exact block85_17
  · exact block85_18
  · exact block85_19
  · exact block85_20
  · exact block85_21
  · exact block85_22
  · exact block85_23
  · exact block85_24
  · exact block85_25
  · exact block85_26
  · exact block85_27
  · exact block85_28
  · exact block85_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row88 : Row 88 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_0 : Sector 91 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_1 : Sector 91 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_2 : Sector 91 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_3 : Sector 91 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_4 : Sector 91 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_5 : Sector 91 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_6 : Sector 91 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_7 : Sector 91 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_8 : Sector 91 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_9 : Sector 91 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_10 : Sector 91 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_11 : Sector 91 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_12 : Sector 91 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_13 : Sector 91 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_14 : Sector 91 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_15 : Sector 91 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_16 : Sector 91 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_17 : Sector 91 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_18 : Sector 91 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_19 : Sector 91 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_20 : Sector 91 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_21 : Sector 91 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_22 : Sector 91 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_23 : Sector 91 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_24 : Sector 91 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_25 : Sector 91 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_26 : Sector 91 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_27 : Sector 91 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_28 : Sector 91 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block91_29 : Sector 91 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row91 : Row 91 := from_sectors 91 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block91_0
  · exact block91_1
  · exact block91_2
  · exact block91_3
  · exact block91_4
  · exact block91_5
  · exact block91_6
  · exact block91_7
  · exact block91_8
  · exact block91_9
  · exact block91_10
  · exact block91_11
  · exact block91_12
  · exact block91_13
  · exact block91_14
  · exact block91_15
  · exact block91_16
  · exact block91_17
  · exact block91_18
  · exact block91_19
  · exact block91_20
  · exact block91_21
  · exact block91_22
  · exact block91_23
  · exact block91_24
  · exact block91_25
  · exact block91_26
  · exact block91_27
  · exact block91_28
  · exact block91_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row94 : Row 94 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_0 : Sector 95 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_1 : Sector 95 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_2 : Sector 95 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_3 : Sector 95 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_4 : Sector 95 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_5 : Sector 95 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_6 : Sector 95 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_7 : Sector 95 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_8 : Sector 95 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_9 : Sector 95 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_10 : Sector 95 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_11 : Sector 95 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_12 : Sector 95 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_13 : Sector 95 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_14 : Sector 95 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_15 : Sector 95 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_16 : Sector 95 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_17 : Sector 95 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_18 : Sector 95 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_19 : Sector 95 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_20 : Sector 95 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_21 : Sector 95 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_22 : Sector 95 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_23 : Sector 95 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_24 : Sector 95 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_25 : Sector 95 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_26 : Sector 95 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_27 : Sector 95 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_28 : Sector 95 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block95_29 : Sector 95 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row95 : Row 95 := from_sectors 95 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block95_0
  · exact block95_1
  · exact block95_2
  · exact block95_3
  · exact block95_4
  · exact block95_5
  · exact block95_6
  · exact block95_7
  · exact block95_8
  · exact block95_9
  · exact block95_10
  · exact block95_11
  · exact block95_12
  · exact block95_13
  · exact block95_14
  · exact block95_15
  · exact block95_16
  · exact block95_17
  · exact block95_18
  · exact block95_19
  · exact block95_20
  · exact block95_21
  · exact block95_22
  · exact block95_23
  · exact block95_24
  · exact block95_25
  · exact block95_26
  · exact block95_27
  · exact block95_28
  · exact block95_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row98 : Row 98 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_0 : Sector 115 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_1 : Sector 115 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_2 : Sector 115 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_3 : Sector 115 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_4 : Sector 115 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_5 : Sector 115 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_6 : Sector 115 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_7 : Sector 115 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_8 : Sector 115 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_9 : Sector 115 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_10 : Sector 115 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_11 : Sector 115 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_12 : Sector 115 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_13 : Sector 115 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_14 : Sector 115 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_15 : Sector 115 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_16 : Sector 115 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_17 : Sector 115 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_18 : Sector 115 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_19 : Sector 115 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_20 : Sector 115 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_21 : Sector 115 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_22 : Sector 115 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_23 : Sector 115 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_24 : Sector 115 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_25 : Sector 115 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_26 : Sector 115 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_27 : Sector 115 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_28 : Sector 115 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block115_29 : Sector 115 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row115 : Row 115 := from_sectors 115 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block115_0
  · exact block115_1
  · exact block115_2
  · exact block115_3
  · exact block115_4
  · exact block115_5
  · exact block115_6
  · exact block115_7
  · exact block115_8
  · exact block115_9
  · exact block115_10
  · exact block115_11
  · exact block115_12
  · exact block115_13
  · exact block115_14
  · exact block115_15
  · exact block115_16
  · exact block115_17
  · exact block115_18
  · exact block115_19
  · exact block115_20
  · exact block115_21
  · exact block115_22
  · exact block115_23
  · exact block115_24
  · exact block115_25
  · exact block115_26
  · exact block115_27
  · exact block115_28
  · exact block115_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row118 : Row 118 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_0 : Sector 119 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_1 : Sector 119 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_2 : Sector 119 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_3 : Sector 119 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_4 : Sector 119 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_5 : Sector 119 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_6 : Sector 119 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_7 : Sector 119 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_8 : Sector 119 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_9 : Sector 119 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_10 : Sector 119 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_11 : Sector 119 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_12 : Sector 119 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_13 : Sector 119 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_14 : Sector 119 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_15 : Sector 119 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_16 : Sector 119 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_17 : Sector 119 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_18 : Sector 119 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_19 : Sector 119 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_20 : Sector 119 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_21 : Sector 119 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_22 : Sector 119 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_23 : Sector 119 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_24 : Sector 119 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_25 : Sector 119 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_26 : Sector 119 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_27 : Sector 119 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_28 : Sector 119 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block119_29 : Sector 119 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row119 : Row 119 := from_sectors 119 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block119_0
  · exact block119_1
  · exact block119_2
  · exact block119_3
  · exact block119_4
  · exact block119_5
  · exact block119_6
  · exact block119_7
  · exact block119_8
  · exact block119_9
  · exact block119_10
  · exact block119_11
  · exact block119_12
  · exact block119_13
  · exact block119_14
  · exact block119_15
  · exact block119_16
  · exact block119_17
  · exact block119_18
  · exact block119_19
  · exact block119_20
  · exact block119_21
  · exact block119_22
  · exact block119_23
  · exact block119_24
  · exact block119_25
  · exact block119_26
  · exact block119_27
  · exact block119_28
  · exact block119_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row122 : Row 122 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_0 : Sector 125 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_1 : Sector 125 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_2 : Sector 125 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_3 : Sector 125 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_4 : Sector 125 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_5 : Sector 125 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_6 : Sector 125 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_7 : Sector 125 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_8 : Sector 125 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_9 : Sector 125 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_10 : Sector 125 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_11 : Sector 125 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_12 : Sector 125 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_13 : Sector 125 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_14 : Sector 125 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_15 : Sector 125 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_16 : Sector 125 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_17 : Sector 125 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_18 : Sector 125 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_19 : Sector 125 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_20 : Sector 125 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_21 : Sector 125 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_22 : Sector 125 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_23 : Sector 125 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_24 : Sector 125 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_25 : Sector 125 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_26 : Sector 125 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_27 : Sector 125 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_28 : Sector 125 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block125_29 : Sector 125 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row125 : Row 125 := from_sectors 125 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block125_0
  · exact block125_1
  · exact block125_2
  · exact block125_3
  · exact block125_4
  · exact block125_5
  · exact block125_6
  · exact block125_7
  · exact block125_8
  · exact block125_9
  · exact block125_10
  · exact block125_11
  · exact block125_12
  · exact block125_13
  · exact block125_14
  · exact block125_15
  · exact block125_16
  · exact block125_17
  · exact block125_18
  · exact block125_19
  · exact block125_20
  · exact block125_21
  · exact block125_22
  · exact block125_23
  · exact block125_24
  · exact block125_25
  · exact block125_26
  · exact block125_27
  · exact block125_28
  · exact block125_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row128 : Row 128 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_0 : Sector 133 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_1 : Sector 133 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_2 : Sector 133 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_3 : Sector 133 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_4 : Sector 133 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_5 : Sector 133 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_6 : Sector 133 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_7 : Sector 133 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_8 : Sector 133 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_9 : Sector 133 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_10 : Sector 133 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_11 : Sector 133 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_12 : Sector 133 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_13 : Sector 133 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_14 : Sector 133 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_15 : Sector 133 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_16 : Sector 133 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_17 : Sector 133 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_18 : Sector 133 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_19 : Sector 133 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_20 : Sector 133 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_21 : Sector 133 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_22 : Sector 133 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_23 : Sector 133 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_24 : Sector 133 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_25 : Sector 133 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_26 : Sector 133 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_27 : Sector 133 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_28 : Sector 133 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block133_29 : Sector 133 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row133 : Row 133 := from_sectors 133 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block133_0
  · exact block133_1
  · exact block133_2
  · exact block133_3
  · exact block133_4
  · exact block133_5
  · exact block133_6
  · exact block133_7
  · exact block133_8
  · exact block133_9
  · exact block133_10
  · exact block133_11
  · exact block133_12
  · exact block133_13
  · exact block133_14
  · exact block133_15
  · exact block133_16
  · exact block133_17
  · exact block133_18
  · exact block133_19
  · exact block133_20
  · exact block133_21
  · exact block133_22
  · exact block133_23
  · exact block133_24
  · exact block133_25
  · exact block133_26
  · exact block133_27
  · exact block133_28
  · exact block133_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row136 : Row 136 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_0 : Sector 155 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_1 : Sector 155 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_2 : Sector 155 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_3 : Sector 155 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_4 : Sector 155 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_5 : Sector 155 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_6 : Sector 155 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_7 : Sector 155 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_8 : Sector 155 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_9 : Sector 155 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_10 : Sector 155 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_11 : Sector 155 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_12 : Sector 155 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_13 : Sector 155 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_14 : Sector 155 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_15 : Sector 155 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_16 : Sector 155 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_17 : Sector 155 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_18 : Sector 155 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_19 : Sector 155 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_20 : Sector 155 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_21 : Sector 155 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_22 : Sector 155 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_23 : Sector 155 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_24 : Sector 155 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_25 : Sector 155 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_26 : Sector 155 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_27 : Sector 155 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_28 : Sector 155 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block155_29 : Sector 155 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row155 : Row 155 := from_sectors 155 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block155_0
  · exact block155_1
  · exact block155_2
  · exact block155_3
  · exact block155_4
  · exact block155_5
  · exact block155_6
  · exact block155_7
  · exact block155_8
  · exact block155_9
  · exact block155_10
  · exact block155_11
  · exact block155_12
  · exact block155_13
  · exact block155_14
  · exact block155_15
  · exact block155_16
  · exact block155_17
  · exact block155_18
  · exact block155_19
  · exact block155_20
  · exact block155_21
  · exact block155_22
  · exact block155_23
  · exact block155_24
  · exact block155_25
  · exact block155_26
  · exact block155_27
  · exact block155_28
  · exact block155_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row158 : Row 158 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_0 : Sector 161 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_1 : Sector 161 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_2 : Sector 161 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_3 : Sector 161 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_4 : Sector 161 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_5 : Sector 161 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_6 : Sector 161 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_7 : Sector 161 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_8 : Sector 161 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_9 : Sector 161 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_10 : Sector 161 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_11 : Sector 161 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_12 : Sector 161 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_13 : Sector 161 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_14 : Sector 161 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_15 : Sector 161 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_16 : Sector 161 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_17 : Sector 161 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_18 : Sector 161 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_19 : Sector 161 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_20 : Sector 161 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_21 : Sector 161 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_22 : Sector 161 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_23 : Sector 161 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_24 : Sector 161 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_25 : Sector 161 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_26 : Sector 161 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_27 : Sector 161 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_28 : Sector 161 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block161_29 : Sector 161 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row161 : Row 161 := from_sectors 161 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block161_0
  · exact block161_1
  · exact block161_2
  · exact block161_3
  · exact block161_4
  · exact block161_5
  · exact block161_6
  · exact block161_7
  · exact block161_8
  · exact block161_9
  · exact block161_10
  · exact block161_11
  · exact block161_12
  · exact block161_13
  · exact block161_14
  · exact block161_15
  · exact block161_16
  · exact block161_17
  · exact block161_18
  · exact block161_19
  · exact block161_20
  · exact block161_21
  · exact block161_22
  · exact block161_23
  · exact block161_24
  · exact block161_25
  · exact block161_26
  · exact block161_27
  · exact block161_28
  · exact block161_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row164 : Row 164 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_0 : Sector 185 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_1 : Sector 185 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_2 : Sector 185 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_3 : Sector 185 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_4 : Sector 185 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_5 : Sector 185 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_6 : Sector 185 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_7 : Sector 185 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_8 : Sector 185 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_9 : Sector 185 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_10 : Sector 185 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_11 : Sector 185 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_12 : Sector 185 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_13 : Sector 185 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_14 : Sector 185 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_15 : Sector 185 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_16 : Sector 185 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_17 : Sector 185 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_18 : Sector 185 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_19 : Sector 185 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_20 : Sector 185 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_21 : Sector 185 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_22 : Sector 185 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_23 : Sector 185 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_24 : Sector 185 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_25 : Sector 185 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_26 : Sector 185 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_27 : Sector 185 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_28 : Sector 185 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block185_29 : Sector 185 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row185 : Row 185 := from_sectors 185 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block185_0
  · exact block185_1
  · exact block185_2
  · exact block185_3
  · exact block185_4
  · exact block185_5
  · exact block185_6
  · exact block185_7
  · exact block185_8
  · exact block185_9
  · exact block185_10
  · exact block185_11
  · exact block185_12
  · exact block185_13
  · exact block185_14
  · exact block185_15
  · exact block185_16
  · exact block185_17
  · exact block185_18
  · exact block185_19
  · exact block185_20
  · exact block185_21
  · exact block185_22
  · exact block185_23
  · exact block185_24
  · exact block185_25
  · exact block185_26
  · exact block185_27
  · exact block185_28
  · exact block185_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row188 : Row 188 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_0 : Sector 203 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_1 : Sector 203 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_2 : Sector 203 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_3 : Sector 203 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_4 : Sector 203 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_5 : Sector 203 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_6 : Sector 203 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_7 : Sector 203 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_8 : Sector 203 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_9 : Sector 203 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_10 : Sector 203 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_11 : Sector 203 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_12 : Sector 203 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_13 : Sector 203 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_14 : Sector 203 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_15 : Sector 203 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_16 : Sector 203 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_17 : Sector 203 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_18 : Sector 203 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_19 : Sector 203 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_20 : Sector 203 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_21 : Sector 203 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_22 : Sector 203 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_23 : Sector 203 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_24 : Sector 203 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_25 : Sector 203 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_26 : Sector 203 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_27 : Sector 203 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_28 : Sector 203 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block203_29 : Sector 203 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row203 : Row 203 := from_sectors 203 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block203_0
  · exact block203_1
  · exact block203_2
  · exact block203_3
  · exact block203_4
  · exact block203_5
  · exact block203_6
  · exact block203_7
  · exact block203_8
  · exact block203_9
  · exact block203_10
  · exact block203_11
  · exact block203_12
  · exact block203_13
  · exact block203_14
  · exact block203_15
  · exact block203_16
  · exact block203_17
  · exact block203_18
  · exact block203_19
  · exact block203_20
  · exact block203_21
  · exact block203_22
  · exact block203_23
  · exact block203_24
  · exact block203_25
  · exact block203_26
  · exact block203_27
  · exact block203_28
  · exact block203_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row206 : Row 206 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_0 : Sector 215 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_1 : Sector 215 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_2 : Sector 215 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_3 : Sector 215 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_4 : Sector 215 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_5 : Sector 215 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_6 : Sector 215 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_7 : Sector 215 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_8 : Sector 215 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_9 : Sector 215 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_10 : Sector 215 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_11 : Sector 215 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_12 : Sector 215 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_13 : Sector 215 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_14 : Sector 215 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_15 : Sector 215 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_16 : Sector 215 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_17 : Sector 215 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_18 : Sector 215 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_19 : Sector 215 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_20 : Sector 215 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_21 : Sector 215 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_22 : Sector 215 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_23 : Sector 215 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_24 : Sector 215 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_25 : Sector 215 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_26 : Sector 215 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_27 : Sector 215 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_28 : Sector 215 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block215_29 : Sector 215 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row215 : Row 215 := from_sectors 215 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block215_0
  · exact block215_1
  · exact block215_2
  · exact block215_3
  · exact block215_4
  · exact block215_5
  · exact block215_6
  · exact block215_7
  · exact block215_8
  · exact block215_9
  · exact block215_10
  · exact block215_11
  · exact block215_12
  · exact block215_13
  · exact block215_14
  · exact block215_15
  · exact block215_16
  · exact block215_17
  · exact block215_18
  · exact block215_19
  · exact block215_20
  · exact block215_21
  · exact block215_22
  · exact block215_23
  · exact block215_24
  · exact block215_25
  · exact block215_26
  · exact block215_27
  · exact block215_28
  · exact block215_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row218 : Row 218 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_0 : Sector 245 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_1 : Sector 245 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_2 : Sector 245 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_3 : Sector 245 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_4 : Sector 245 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_5 : Sector 245 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_6 : Sector 245 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_7 : Sector 245 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_8 : Sector 245 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_9 : Sector 245 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_10 : Sector 245 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_11 : Sector 245 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_12 : Sector 245 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_13 : Sector 245 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_14 : Sector 245 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_15 : Sector 245 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_16 : Sector 245 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_17 : Sector 245 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_18 : Sector 245 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_19 : Sector 245 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_20 : Sector 245 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_21 : Sector 245 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_22 : Sector 245 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_23 : Sector 245 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_24 : Sector 245 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_25 : Sector 245 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_26 : Sector 245 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_27 : Sector 245 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_28 : Sector 245 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem block245_29 : Sector 245 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row245 : Row 245 := from_sectors 245 14 30 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact block245_0
  · exact block245_1
  · exact block245_2
  · exact block245_3
  · exact block245_4
  · exact block245_5
  · exact block245_6
  · exact block245_7
  · exact block245_8
  · exact block245_9
  · exact block245_10
  · exact block245_11
  · exact block245_12
  · exact block245_13
  · exact block245_14
  · exact block245_15
  · exact block245_16
  · exact block245_17
  · exact block245_18
  · exact block245_19
  · exact block245_20
  · exact block245_21
  · exact block245_22
  · exact block245_23
  · exact block245_24
  · exact block245_25
  · exact block245_26
  · exact block245_27
  · exact block245_28
  · exact block245_29)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row248 : Row 248 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row275 : Row 275 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row278 : Row 278 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rows : ∀ t ∈ Three.labels, Row t := by
  intro t ht
  simp only [Three.labels,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row5
  · exact row7
  · exact row8
  · exact row10
  · exact row25
  · exact row28
  · exact row35
  · exact row38
  · exact row49
  · exact row52
  · exact row55
  · exact row58
  · exact row65
  · exact row68
  · exact row77
  · exact row80
  · exact row85
  · exact row88
  · exact row91
  · exact row94
  · exact row95
  · exact row98
  · exact row115
  · exact row118
  · exact row119
  · exact row122
  · exact row125
  · exact row128
  · exact row133
  · exact row136
  · exact row155
  · exact row158
  · exact row161
  · exact row164
  · exact row185
  · exact row188
  · exact row203
  · exact row206
  · exact row215
  · exact row218
  · exact row245
  · exact row248
  · exact row275
  · exact row278
end Fonollosa420.PackedChoiceBoard

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H3 :=
  Fonollosa420.PackedChoiceBoard.original_of_rows Fonollosa420.PackedChoiceBoard.rows
