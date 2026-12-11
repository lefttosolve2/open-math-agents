import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib
-- Credit: @vincentkoc

/-!
# Centred subset sums of nine residues modulo 462

From @jacklarmer's modulus-462 Lean development we use the collision, affine-invariance
and representative lemmas (revision df3a1c1bf30fa586ddf6d570943881b003fd567c).
That work also checks the six complementary triples and gives a numerical census for
the seventeen gcd-three triples. @holoiii reported the original exhaustive numerical
test for all four moduli (Open Math Agents PR 141109). See also Théo Nicolas Sitjar's
separate computations for the original multiset condition (doi:10.5281/zenodo.24228247).

Choose a least affine representative across all anchors and unit scalings. A fourth
mark that produces a smaller representative is excluded. Reflection across the
normalized pair guarantees three remaining odd marks, or four in the reflected case.
The final search tracks signed subset sums at fixed anchors, using the packed
sum-and-difference tests from the modulus-420 proof (Open Math Agents PR 255683).
The resulting collision gives the required strict fibre inequality with divisor 462.
-/

section
namespace Mod462

abbrev V := ZMod 462

def centeredSum (a : V) (S : Finset V) : V := ∑ x ∈ S, (x - a)

def Collision (B : Finset V) : Prop :=
  ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a,
    S ≠ T ∧ centeredSum a S = centeredSum a T

end Mod462
end

section
namespace Mod462

/- The affine transport and unit normalization adapt the public modulus-330 certificate
at jacklarmer/open-math-agents, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90. -/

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
      centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
    simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
  refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
    T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
      (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
  · rw [center, center, hs]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem collision_affine (u : Vˣ) (t : V) (A : Finset V) :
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
private theorem gcd_of_val_mod (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem gcd_preserved (u : Vˣ) (z : V) : ((u : V)*z).val.gcd 462 = z.val.gcd 462 := by
  rw [ZMod.val_mul, gcd_of_val_mod]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unit_scale_gcd462 (z : V) : ∃ u : Vˣ, (u : V)*z = (z.val.gcd 462 : V) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd 462 = d := by
    rw [hz, gcd_preserved, ZMod.val_natCast, gcd_of_val_mod, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

end Mod462
end

section
namespace Mod462

/-- The conclusion of the registered modulus-462 projection problem. -/
def OverCapacity (A : Finset V) : Prop :=
  ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 462 ∧ ∃ r < d,
    462 / d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)).card

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Choosing the full modulus turns the two colliding subsets into a capacity witness. -/
theorem overCapacity_of_collision {A : Finset V} (h : Collision A) : OverCapacity A := by
  obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := h
  let r := (centeredSum a S).val
  refine ⟨a,ha,462,by decide,dvd_refl _,r,(centeredSum a S).val_lt,?_⟩
  have smem : S ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 462 = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  have tmem : T ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 462 = r) :=
    Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,he ▸ Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
  exact Finset.one_lt_card.mpr ⟨S,smem,T,tmem,hne⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- An overflowing residue class, for any divisor, contains two distinct subsets
with equal full centered sum. The quotient and remainder reconstruct its value. -/
theorem collision_of_overCapacity {A : Finset V} (overflow : OverCapacity A) : Collision A := by
  classical
  rcases overflow with ⟨a,ha,d,hd,hdvd,r,_,large⟩
  let P := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
  have less : (Finset.range (462/d)).card < P.card := by simpa only [Finset.card_range] using large
  have onto : Set.MapsTo (fun S => (centeredSum a S).val/d) (↑P) (↑(Finset.range (462/d))) := by
    intro S _
    apply Finset.mem_range.mpr
    apply (Nat.div_lt_iff_lt_mul hd).mpr
    rw [Nat.div_mul_cancel hdvd]
    exact ZMod.val_lt _
  obtain ⟨S,hs,T,ht,hne,quot⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to less onto
  obtain ⟨hS,rs⟩ := Finset.mem_filter.mp hs
  obtain ⟨hT,rt⟩ := Finset.mem_filter.mp ht
  refine ⟨a,ha,S,Finset.mem_powerset.mp hS,T,Finset.mem_powerset.mp hT,hne,ZMod.val_injective 462 ?_⟩
  have mult := congrArg (fun i : ℕ => d*i) quot
  have ds := Nat.div_add_mod (centeredSum a S).val d
  have dt := Nat.div_add_mod (centeredSum a T).val d
  change d*((centeredSum a S).val/d) = d*((centeredSum a T).val/d) at mult
  change (centeredSum a S).val % d = r at rs
  change (centeredSum a T).val % d = r at rt
  omega

end Mod462
end

section
/-! The gcd-three outsider reduction specializes the modulus-390 affine proof
in DirectSeeds390. Each of the 68 admissible third points lies in the orbit of
one of seventeen seeds under the stabilizer of the unordered pair {0,3}. -/

namespace Mod462.Direct

def seeds : List ℕ := [7,10,11,14,35,38,49,52,55,58,77,91,94,121,124,133,136]

def Seed (b : V) : Prop := b.val ∈ seeds

def NonunitPairs (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, ¬ IsUnit (y-x)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem seed_ne_fixed {b : V} (h : Seed b) : b ≠ 0 ∧ b ≠ 3 := by
  constructor
  · rintro rfl
    exact (by unfold Seed; decide : ¬ Seed 0) h
  · rintro rfl
    exact (by unfold Seed; decide : ¬ Seed 3) h

private def pivotUnit (i : Fin 2) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 155 (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pivotUnit_fix (i : Fin 2) : (pivotUnit i : V) * 3 = 3 := by
  fin_cases i <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- The four maps preserving the unordered pair {0,3} cover all
sixty-eight possible third points through seventeen representatives. -/
private theorem third_orbit : ∀ z : V, z.val%3 ≠ 0 → z.val.gcd 462 ≠ 1 →
    (z-3).val.gcd 462 ≠ 1 → ∃ i : Fin 2, Seed ((pivotUnit i : V)*z) ∨
    Seed ((pivotUnit i : V)*(3-z)) := by
  unfold Seed
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- If all nine points were multiples of three, the 256 subsets at center
zero would have at most 154 distinct sums. -/
theorem mandatory_outsider {A : Finset V} (hc : A.card=9) (h0 : 0∈A) (unique : ¬ Collision A) :
    ∃ z ∈ A, z.val%3 ≠ 0 := by
  classical
  by_contra! none
  apply unique
  apply collision_of_overCapacity
  refine ⟨0,h0,3,by decide,by decide,0,by decide,?_⟩
  let f := ZMod.castHom (by decide : 3 ∣ 462) (ZMod 3)
  have castzero (x : V) : f x = 0 ↔ x.val%3 = 0 := by
    change ZMod.castHom _ (ZMod 3) x = 0 ↔ _
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
  have allsum (S : Finset V) (hS : S ⊆ A.erase 0) : (centeredSum 0 S).val%3=0 := by
    apply (castzero _).mp
    simp only [centeredSum, sub_zero, map_sum]
    exact Finset.sum_eq_zero (fun x hx => (castzero x).mpr (none x (Finset.mem_of_mem_erase (hS hx))))
  have eq : (A.erase 0).powerset.filter (fun S => (centeredSum 0 S).val%3=0) = (A.erase 0).powerset := by
    apply Finset.filter_true_of_mem
    exact fun S hS => allsum S (Finset.mem_powerset.mp hS)
  rw [eq, Finset.card_powerset, Finset.card_erase_of_mem h0, hc]
  decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem nonunit_affine (u : Vˣ) (t : V) {A : Finset V} (hn : NonunitPairs A) :
    NonunitPairs (A.map (affineEquiv u t).toEmbedding) := by
  intro x hx y hy
  obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
  obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
  change ¬ IsUnit ((u:V)*(y'-t)-(u:V)*(x'-t))
  rw [show (u:V)*(y'-t)-(u:V)*(x'-t) = (u:V)*(y'-x') by ring]
  intro h
  apply hn x' hx' y' hy'
  simpa only [← mul_assoc,Units.inv_mul,one_mul] using (u⁻¹).isUnit.mul h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem gcd_ne_one {x : V} (hn : ¬ IsUnit x) : x.val.gcd 462 ≠ 1 := by
  intro h
  apply hn
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime x.val 462).mpr h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- A third residue outside the multiples of three can be placed at
one of the seventeen representatives without losing the first pair. -/
theorem normalize_third {A : Finset V} (h0 : 0∈A) (h3 : 3∈A) (hn : NonunitPairs A)
    {z : V} (hz : z∈A) (hz3 : z.val%3 ≠ 0) :
    ∃ (u : Vˣ) (t b : V), Seed b ∧ 0∈A.map (affineEquiv u t).toEmbedding ∧
      3∈A.map (affineEquiv u t).toEmbedding ∧ b∈A.map (affineEquiv u t).toEmbedding := by
  have hn0 : ¬ IsUnit z := by simpa only [sub_zero] using hn 0 h0 z hz
  obtain ⟨i, hi | hi⟩ := third_orbit z hz3 (gcd_ne_one hn0) (gcd_ne_one (hn 3 h3 z hz))
  · let u := pivotUnit i
    refine ⟨u,0,(u:V)*z,hi,?_,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨0,h0,by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨3,h3,by simpa [affineEquiv,u] using pivotUnit_fix i⟩
    · exact Finset.mem_map.mpr ⟨z,hz,by simp [affineEquiv]⟩
  · let u := pivotUnit i
    refine ⟨-u,3,(u:V)*(3-z),hi,?_,?_,?_⟩
    · exact Finset.mem_map.mpr ⟨3,h3,by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨0,h0,by simpa [affineEquiv,u] using pivotUnit_fix i⟩
    · refine Finset.mem_map.mpr ⟨z,hz,?_⟩
      change (-u : Vˣ).val*(z-3) = (u:V)*(3-z)
      rw [Units.val_neg]
      ring

def TripleCases : Prop := ∀ b : V, Seed b → ∀ A : Finset V, A.card=9 → 0∈A → 3∈A →
  b∈A → NonunitPairs A → Collision A

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- A gcd-three pair in any nine-set reduces directly to the seventeen
triple computations, with no class-size or generating-set assumptions. -/
theorem collision_of_seventeen (checked : TripleCases) {A : Finset V} (hc : A.card=9)
    (hn : NonunitPairs A) {a b : V} (ha : a∈A) (hb : b∈A) (hg : (b-a).val.gcd 462=3) :
    Collision A := by
  classical
  obtain ⟨u, hu⟩ := unit_scale_gcd462 (b-a)
  let B := A.map (affineEquiv u a).toEmbedding
  have h0 : 0 ∈ B := Finset.mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩
  have h3 : 3 ∈ B := Finset.mem_map.mpr ⟨b,hb,by
    change (u:V)*(b-a)=3
    simpa only [hg,Nat.cast_ofNat] using hu⟩
  have size : B.card=9 := (Finset.card_map _).trans hc
  have nunit : NonunitPairs B := nonunit_affine u a hn
  apply (collision_affine u a A).mp
  by_contra unique
  obtain ⟨z,hz,hz3⟩ := mandatory_outsider size h0 unique
  obtain ⟨v,t,c,hseed,zero,three,third⟩ := normalize_third h0 h3 nunit hz hz3
  apply unique
  apply (collision_affine v t B).mp
  exact checked c hseed _ ((Finset.card_map _).trans size) zero three third (nonunit_affine v t nunit)

end Mod462.Direct
end

section
/-! Six affine representatives in the complementary modulus-462 case.
The two-coordinate normalization and affine transport specialize the modulus-390 proof
by jacklarmer, signed archive 9a916b874ab2996da1ded5ba04fd87299cd95257.
Earlier complete numerical pruning for this family was reported by holoiii in
parent board note 610354. The finite representative set for modulus 462 is certified below. -/

namespace Mod462

namespace NoPivot

open Finset

def Compatible (A : Finset V) : Prop := ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 154 ≠ 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem compatible_affine (u : Vˣ) (t : V) {B : Finset V} (hB : Compatible B) :
    Compatible (B.map (affineEquiv u t).toEmbedding) := by
  intro i hi j hj
  obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
  obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hj
  change ((u:V)*(z-t)-(u:V)*(x-t)).val.gcd 154 ≠ 1
  have eq : (u:V)*(z-t)-(u:V)*(x-t) = (u:V)*(z-x) := by ring
  have reduce (k : ℕ) : (k%462).gcd 154 = k.gcd 154 := Nat.ModEq.gcd_eq
    (show (k%462) ≡ k [MOD 154] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 154 ∣ 462)])
  rw [eq, ZMod.val_mul, reduce, Nat.Coprime.gcd_mul_left_cancel _ ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 154 ∣ 462))]
  exact hB x hx z hz

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Translation of a generating set containing zero preserves generation after
scaling by a unit. Differences from the image of zero recover all scaled inputs. -/
theorem generating_affine {A : Finset V} (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (u : Vˣ) (t : V) :
    AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset V) : Set V) = ⊤ := by
  let H := AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset V) : Set V)
  let f : V →+ V := AddMonoidHom.mulLeft (u : V)
  have entry {x : V} (hx : x ∈ A) : (u : V)*(x-t) ∈ H :=
    AddSubgroup.subset_closure (Finset.mem_map_of_mem (affineEquiv u t).toEmbedding hx)
  have sub : AddSubgroup.closure (A : Set V) ≤ H.comap f := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change (u:V)*x ∈ H
    convert H.sub_mem (entry hx) (entry h0) using 1; ring
  rw [hg] at sub
  apply top_unique
  intro y _
  have hy := sub (show (↑u⁻¹ : V)*y ∈ (⊤ : AddSubgroup V) from trivial)
  change (u:V)*((↑u⁻¹ : V)*y) ∈ H at hy
  change y ∈ H
  simpa [← mul_assoc] using hy

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem distinct_coordinates {K L : Type} [Ring K] [Nontrivial K]
    [Ring L] [Nontrivial L] (f : V →+* K) (h : V →+* L) (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, f (b-a) ≠ 0 ∧ h (b-a) ≠ 0 := by
  have nz {R : Type} [Ring R] [Nontrivial R] (g : V →+* R) : ∃ x ∈ A, g x ≠ 0 := by
    by_contra! all
    have hk := (AddSubgroup.closure_le g.toAddMonoidHom.ker).mpr (fun x hx => all x hx)
    rw [hg] at hk
    have impossible := hk (show (1:V) ∈ (⊤ : AddSubgroup V) from trivial)
    change g 1 = 0 at impossible
    simp at impossible
  obtain ⟨x,hx,fx⟩ := nz f
  obtain ⟨y,hy,hy'⟩ := nz h
  by_cases hx' : h x = 0
  · by_cases fy : f y = 0
    · exact ⟨x,hx,y,hy,by simpa [map_sub,fy] using fx, by simpa [map_sub,hx'] using hy'⟩
    · exact ⟨0,h0,y,hy,by simpa using fy, by simpa using hy'⟩
  · exact ⟨0,h0,x,hx,by simpa using fx, by simpa using hx'⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- A zero-containing generating compatible set has an affine representative
which contains both zero and one of the residues 7 and 21. -/
theorem normalized_two_pivot (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hc : Compatible A) :
    ∃ (u : Vˣ) (t : V) (g : ℕ), g ∈ ({7,21} : Finset ℕ) ∧
      0 ∈ A.map (affineEquiv u t).toEmbedding ∧ (g : V) ∈ A.map (affineEquiv u t).toEmbedding ∧
      Compatible (A.map (affineEquiv u t).toEmbedding) ∧
      AddSubgroup.closure ((A.map (affineEquiv u t).toEmbedding : Finset V) : Set V) = ⊤ := by
  let _ : Nontrivial (ZMod 11) := ⟨⟨0,1,by decide⟩⟩
  obtain ⟨a,ha,b,hb,h2,h11⟩ := distinct_coordinates
    (ZMod.castHom (by decide : 2 ∣ 462) (ZMod 2))
    (ZMod.castHom (by decide : 11 ∣ 462) (ZMod 11)) A h0 hg
  have nz {k : ℕ} [NeZero k] (hd : k ∣ 462) (h : ZMod.castHom hd (ZMod k) (b-a) ≠ 0) :
      (b-a).val%k ≠ 0 := by
    intro hz
    apply h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  have possible : ∀ i : Fin 462, i.val%2 ≠ 0 → i.val%11 ≠ 0 → i.val.gcd 154 ≠ 1 →
      i.val.gcd 462 ∈ ({7,21} : Finset ℕ) := by decide +kernel
  obtain ⟨u,hu⟩ := unit_scale_gcd462 (b-a)
  exact ⟨u,a,(b-a).val.gcd 462,possible ⟨_,(b-a).val_lt⟩ (nz _ h2) (nz _ h11) (hc a ha b hb),
    mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩,mem_map.mpr ⟨b,hb,hu⟩,
    compatible_affine u a hc,generating_affine h0 hg u a⟩

/-- The three possible representatives for the third residue after the pivot is fixed. -/
def ThirdSeed (g : ℕ) (b : V) : Prop :=
  (g = 7 ∧ b ∈ ({106, 260, 414} : Finset V)) ∨
  (g = 21 ∧ b ∈ ({120, 274, 428} : Finset V))

private def pivotUnit (i : Fin 6) : Vˣ :=
  match i with
  | 0 => 1
  | 1 => ZMod.unitOfCoprime 67 (by decide)
  | 2 => ZMod.unitOfCoprime 199 (by decide)
  | 3 => ZMod.unitOfCoprime 265 (by decide)
  | 4 => ZMod.unitOfCoprime 331 (by decide)
  | 5 => ZMod.unitOfCoprime 397 (by decide)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem pivotUnit_fix {g : ℕ} (hg : g ∈ ({7, 21} : Finset ℕ)) (i : Fin 6) :
    (pivotUnit i : V) * (g : V) = (g : V) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> fin_cases i <;> decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem third_orbit {g : ℕ} (hg : g ∈ ({7, 21} : Finset ℕ)) :
    ∀ z : V, z.val % 7 ≠ 0 → z.val.gcd 154 ≠ 1 → (z - (g : V)).val.gcd 154 ≠ 1 →
      ∃ i : Fin 6, ThirdSeed g ((pivotUnit i : V) * z) ∨
        ThirdSeed g ((pivotUnit i : V) * ((g : V) - z)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hg
  rcases hg with rfl | rfl <;> unfold ThirdSeed <;> decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Multiplication by a unit fixes the normalized pivot. Composing with reflection
in the midpoint exchanges the two pivot residues and gives the other orientation. -/
theorem normalize_third_point {g : ℕ} (hg : g ∈ ({7, 21} : Finset ℕ))
    {B : Finset V} (h0 : 0 ∈ B) (hp : (g : V) ∈ B) (compatible : Compatible B)
    {z : V} (hz : z ∈ B) (h5 : z.val % 7 ≠ 0) :
    ∃ (u : Vˣ) (t b : V), ThirdSeed g b ∧
      0 ∈ B.map (affineEquiv u t).toEmbedding ∧
      (g : V) ∈ B.map (affineEquiv u t).toEmbedding ∧
      b ∈ B.map (affineEquiv u t).toEmbedding := by
  have hc : z.val.gcd 154 ≠ 1 := by simpa using compatible 0 h0 z hz
  obtain ⟨i, hi | hi⟩ := third_orbit hg z h5 hc (compatible _ hp z hz)
  · let u := pivotUnit i
    refine ⟨u, 0, (u : V) * z, hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · exact Finset.mem_map.mpr ⟨z, hz, by simp [affineEquiv]⟩
  · let u := pivotUnit i
    refine ⟨-u, g, (u : V) * ((g : V) - z), hi, ?_, ?_, ?_⟩
    · exact Finset.mem_map.mpr ⟨g, hp, by simp [affineEquiv]⟩
    · exact Finset.mem_map.mpr ⟨0, h0, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
    · refine Finset.mem_map.mpr ⟨z, hz, ?_⟩
      change (-u : Vˣ).val * (z - (g : V)) = (u : V) * ((g : V) - z)
      rw [Units.val_neg]
      ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem has_nonmultiple_seven (B : Finset V)
    (generates : AddSubgroup.closure (B : Set V) = ⊤) :
    ∃ x ∈ B, x.val % 7 ≠ 0 := by
  let f := ZMod.castHom (by decide : 7 ∣ 462) (ZMod 7)
  by_contra! all_zero
  have in_kernel : AddSubgroup.closure (B : Set V) ≤ f.toAddMonoidHom.ker := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    change ZMod.castHom (by decide : 7 ∣ 462) (ZMod 7) x = 0
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff,
      Nat.dvd_iff_mod_eq_zero]
    exact all_zero x hx
  rw [generates] at in_kernel
  have one := in_kernel (show (1 : V) ∈ (⊤ : AddSubgroup V) from trivial)
  change f 1 = 0 at one
  exact (by decide : (1 : ZMod 7) ≠ 0) (by simpa using one)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem affine_map_twice (A : Finset V) (u v : Vˣ) (t s : V) :
    (A.map (affineEquiv u t).toEmbedding).map (affineEquiv v s).toEmbedding =
      A.map (affineEquiv (v * u) (t + (↑u⁻¹ : V) * s)).toEmbedding := by
  rw [Finset.map_map]
  congr 1
  ext x
  change (v : V) * ((u : V) * (x - t) - s) =
    ((v : V) * (u : V)) * (x - (t + (↑u⁻¹ : V) * s))
  have inv_mul : (u : V) * (↑u⁻¹ : V) = 1 := u.mul_inv
  calc
    _ = (v : V) * ((u : V) * (x - t) - 1 * s) := by rw [one_mul]
    _ = _ := by rw [← inv_mul]; ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Any generating, zero-containing compatible set is affinely equivalent to a set
containing one of the six designated triples. Its size and collision behavior are arbitrary. -/
theorem exists_affine_third_seed (A : Finset V) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set V) = ⊤) (hA : Compatible A) :
    ∃ (u : Vˣ) (t : V) (g : ℕ) (b : V), ThirdSeed g b ∧
      ({0, (g : V), b} : Finset V) ⊆ A.map (affineEquiv u t).toEmbedding := by
  obtain ⟨u,t,g,hp,hzero,hpivot,hcomp,hgen⟩ := normalized_two_pivot A h0 hg hA
  obtain ⟨z,hz,h5⟩ := has_nonmultiple_seven _ hgen
  obtain ⟨v,s,b,hseed,hz',hg',hb'⟩ := normalize_third_point hp hzero hpivot hcomp hz h5
  refine ⟨v * u, t + (↑u⁻¹ : V) * s, g, b, hseed, ?_⟩
  rw [← affine_map_twice A u v t s]
  simpa only [Finset.insert_subset_iff, Finset.singleton_subset_iff] using
    And.intro hz' (And.intro hg' hb')


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- The official nonunit assumption and the absence of a pair of gcd three force compatibility. -/
theorem compatible_of_no_three {A : Finset V} (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
    (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 462 ≠ 3) : Compatible A := by
  have check : ∀ i : Fin 462, ¬ i.val.Coprime 462 → i.val.gcd 462 ≠ 3 →
      i.val.gcd 154 ≠ 1 := by decide +kernel
  intro x hx y hy
  apply check ⟨(y-x).val, (y-x).val_lt⟩ _ (noThree x hx y hy)
  intro h
  apply nonunit x hx y hy
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (y-x).val 462).mpr h

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Six normalized triples suffice for the entire complementary nine-point branch. -/
theorem collision_of_six_triples
    (checked : ∀ g b, ThirdSeed g b → ∀ B : Finset V, B.card=9 →
      ({0,(g : V),b} : Finset V) ⊆ B → Compatible B → Collision B)
    (A : Finset V) (size : A.card=9) (h0 : 0∈A)
    (gen : AddSubgroup.closure (A : Set V) = ⊤)
    (nonunit : ∀ x ∈ A, ∀ y ∈ A, ¬IsUnit (y-x))
    (noThree : ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 462 ≠ 3) : Collision A := by
  have hA := compatible_of_no_three nonunit noThree
  obtain ⟨u,t,g,b,hseed,hsub⟩ := exists_affine_third_seed A h0 gen hA
  exact (collision_affine u t A).mp (checked g b hseed _ (by simpa using size) hsub
    (compatible_affine u t hA))

end NoPivot
end Mod462
end

section
/-! Literal OMA comparison for the seventeen published gcd-three representatives. -/
open Mod462
namespace Fonollosa462Comparison
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem original_iff : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H4 ↔
    ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      Direct.NonunitPairs A → OverCapacity A := Iff.rfl

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem original_of_triples (three : Direct.TripleCases)
    (other : ∀ A : Finset V, A.card = 9 → 0 ∈ A → AddSubgroup.closure (A : Set V) = ⊤ →
      Direct.NonunitPairs A → (∀ a ∈ A, ∀ b ∈ A, (b-a).val.gcd 462 ≠ 3) → Collision A) :
    OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H4 := by
  intro A sz zero gen pairs
  apply overCapacity_of_collision
  by_cases h : ∃ a ∈ A, ∃ b ∈ A, (b-a).val.gcd 462=3
  · obtain ⟨a,ha,b,hb,hg⟩ := h
    exact Direct.collision_of_seventeen three sz pairs ha hb hg
  · exact other A sz zero gen pairs (fun a ha b hb hg => h ⟨a,ha,b,hb,hg⟩)
end Fonollosa462Comparison
end

section
/-! Discard every normalized prefix which already contains an earlier affine seed. -/
open Finset Mod462 Mod462.Direct
namespace Fonollosa462

def Presents (A : Finset V) (s : V) : Prop :=
  Seed s ∧ ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, ∃ u : Vˣ,
    (u:V)*(b-a)=3 ∧ (u:V)*(c-a)=s

def LeastCases : Prop :=
  ∀ t : V, Seed t → ∀ A : Finset V, A.card=9 → 0∈A → 3∈A → t∈A →
    NonunitPairs A → (∀ s, Presents A s → t.val ≤ s.val) → Collision A

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem triples_of_least (h : LeastCases) : TripleCases := by
  have all : ∀ k : ℕ, ∀ t : V, t.val=k → Seed t → ∀ A : Finset V,
      A.card=9 → 0∈A → 3∈A → t∈A → NonunitPairs A → Collision A := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro t eq hseed A sz z th tA pairs
      by_cases least : ∀ s, Presents A s → t.val ≤ s.val
      · exact h t hseed A sz z th tA pairs least
      · push_neg at least
        obtain ⟨s,⟨hs,a,ha,b,hb,c,hc,u,scale,label⟩,lt⟩ := least
        let B := A.map (affineEquiv u a).toEmbedding
        have az : (0:V)∈B := mem_map.mpr ⟨a,ha,by change (u:V)*(a-a)=0; simp⟩
        have bt : (3:V)∈B := mem_map.mpr ⟨b,hb,scale⟩
        have cc : s∈B := mem_map.mpr ⟨c,hc,label⟩
        exact (collision_affine u a A).mp (ih s.val (lt_of_lt_of_eq lt eq) s rfl hs B
          ((card_map _).trans sz) az bt cc (nonunit_affine u a pairs))
  intro t ht
  exact all t.val t rfl ht

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem least_iff : LeastCases ↔ TripleCases :=
  ⟨triples_of_least,fun h t ht A sz z th ta pairs _ => h t ht A sz z th ta pairs⟩

end Fonollosa462
end

section
namespace Fonollosa462.Filter
def axis0 : ℕ := 67209138000
def axis1 : ℕ := 42388481229
def axis2 : ℕ := 27835740471
def units0 : ℕ := 11016673116979858569274491198648766179248697763115441891438669837303873453515974048639695582859533559222833036172674054971948495383035010883667714820431038008059885827716568600548413997696144638903332702532155296776469646676682712394548072630159163259744452201287798577610138491431309285531558497607606835898079950143184359781298463090903143949753717398871967580205206581909829433059513829682665352366270464977041501533281952441615961020791081912408634419734194634773063011078881790825475117315515768828246559400999099608263501267200445462999133906696864705543341760932726908022898353770648274623789882727332060025898506966575075184008246095797144298417599801428899777557674082358941481004381071957713434139752070511055701946119639121383447406964033770283289490595306558425040995413940680613204314894911194356960045138192452523105112826308802001957639069977299169359275672124441779524549331302265085056386732841968652895011755299163259811862253400766986223865092303643492261824626671945769852692235128420897483879946411317866770924163944495345572094412280537242644403276239341077450477432858536404936014514927903148278204205309956529235203327647994638733041314149666168843812309165065927101533388730829040671406658156442435948729841576541388013568
def units1 : ℕ := 16542952139829690005622448606184500254228629978929246095240849647123815432765232871379176002496232464348335425982137225720357145714136979138356291004210560250889521232835607606475385541491397223668012854241564206555612444401277641906628154904886166158786129474555437789064632121871091653574402850193861795884552768577035646735607959860183478487451505857267713563259581096605773813596303524777862953741893053563924505124860009248808707121101931098603520119049191431313181033653361111890445336165771884482551561895045175195672517551806274703034897919784133520301074425046847678857839728202747322486859679890950323487221905331896637268750870671457936591608637483320881891337509768008272971819105533041131831353519792999849244834832382290280687082607932132925907756104924837853706435477662982747818563515171867074260911993981403402402715576886555367219744020476214649808244013762211199365194258013735316839609167692440065871867014541005195232508330056603480068692958121932895879176401695803393013620945437401092321622943161058504746843783897330482821967983015030172125381361450799555295840681009541330825285405709293907799826033564211092727429566035660922938813893778549563529881542559290799004381306353035906902105029897329133381725671020437675442176
def label : ℕ → ℕ
  | 7 => 7
  | 10 => 10
  | 11 => 11
  | 14 => 14
  | 35 => 35
  | 38 => 38
  | 49 => 49
  | 52 => 52
  | 55 => 55
  | 58 => 58
  | 77 => 77
  | 91 => 91
  | 94 => 94
  | 121 => 121
  | 124 => 124
  | 133 => 133
  | 136 => 136
  | 329 => 136
  | 332 => 133
  | 341 => 124
  | 344 => 121
  | 371 => 94
  | 374 => 91
  | 388 => 77
  | 407 => 58
  | 410 => 55
  | 413 => 52
  | 416 => 49
  | 427 => 38
  | 430 => 35
  | 451 => 14
  | 454 => 11
  | 455 => 10
  | 458 => 7
  | _ => 0
def mask : ℕ → ℕ
  | 7 => 11908525658859223294760121268437066290850060053501019099651935423375594096449911575776314174894302258147533153997065059263030913083222523903
  | 10 => 11164242805180521818179614664464480928884753413853277440900758358739538224915799425958197050783247051688373647196166345443726930716181659455
  | 11 => 11071207448470684156847300241750085067265916203053429998936147955005881848748082620698481902470876390617066674937532316655307051230698666879
  | 14 => 11024689764397134071726662603960292208820609776678758578277292202072197816879487579169217416694639599293895083047193624562932125543048409919
  | 35 => 11018329931278004236784068921219947535982439401695717578794035008653164044873605654738861983554372935525750121321288716529762020176480383871
  | 38 => 11014514019656200433024858084668202155155829847044529119623288528930599645244815824892608891813550907964347782612814221364476387218650018623
  | 49 => 10995616040527458015519566205184816691048094814959795197012949422987813056151088180135268103779369987794423957221010932381806260630539186543
  | 52 => 10460570642471161542898390936883916717736889430432857395746190024319279456202501119114226008740136987421743395064094166595721508436714693439
  | 55 => 8040653295501985121032138201432288155380368759302659391831414692860093833802764744478628608527276972422696358399476241139053832067755225919
  | 58 => 11015966970146678511824378010720511446876129744304447379948959846490182245539263994721248832093291458371248611394685310987272983352555835709
  | 77 => 11018875057199246010722796204579932106064652073035085680070985449454479394104644797500789760753986118052554105078112500268269947355670754175
  | 91 => 8041368600071637080667353156979485917581952263524937174145454761584260905436630622151165207699643423182942184087534652178783176565767222127
  | 94 => 11015874629125360298719654755560336360007862052346463394494588185694244261807165829161271869119468597424193399638590932229878218478078104381
  | 121 => 10991607159417041942716427269758650107737850167256263215250614243782781851620403225139927327500581661918282371619897179212089524785902465391
  | 124 => 10434405135869523486140944238894544120784565004491475099085468345576017693503525108842924890322826881314681698363290863635927873411811607359
  | 133 => 10995241175562264595367777431658698081686840538313760686690547009533444533755267717443967695430299789627691875177909655703397670690616123775
  | 136 => 10457662577591673874626559149447047574193972273857348863428063791958069541579186463180887777661982182140989195768788148546968851351161996093
  | 329 => 9491965679163216747124103239306985902174657619400668356666140617122275683964819951500478771555280135035289819535891532680443209923360141435
  | 332 => 10805161048459765575181295107993358951922524400892579013416944821851596921043472623731302546197192419251062780837887579269959385020546917247
  | 341 => 9495057537934557276028301958600357168767668785847318118803564837809786845285333202372594245806631488723992177214338001065973350660733608063
  | 344 => 4875633006023494686097050331827618488528613064720566228173130746130231573712080475699343484659479867468465678607423519047671539057762575231
  | 371 => 9518313582745640764972317148539431244021831014299329009720270033074183944991529037949422062187129540744762612400085358218679912907471270779
  | 374 => 5061704162807676301655512941162330700104099348303552046837202516663745638868376653825630795374771118286687038663151419409490908248645808991
  | 388 => 11018875057201953695970961062841239186013632850457202623220648166684072278512609520915092855203331587515960969472513518426865025428758705023
  | 407 => 9332245664374683634869186881946081502943857769017694034203126699358987944809478148117613454772235151060332575672423948610125360276743074683
  | 410 => 9527400930155562199683352123611618572341268504921345612961482855182012490913283224549757718264105954976150819516025655955013384915966866271
  | 413 => 9507050510655946166554064423093132385934228234560323908667047627671335541391846307128060412042818925347698310983522654896909989808136237183
  | 416 => 4878541514241843956719905033317366234243412554872970472020078658314572482854132315346401400709034843801439382996079516956405912691539944319
  | 427 => 9529934573974097067095548926400521893066446209800460578446697626356934381262890193918080160979488957951759248480591984388221579960826868607
  | 430 => 11015876850583554159558184605824720202427192681387795554380015985328566007631818755808989604556069822962500495256865638209110289557941891967
  | 451 => 9536124062758013366455607028868421922325715025757606791524243074023702496081156824376476592418231263632351286783378668024520858176877228927
  | 454 => 11071207448470684156847300241750085067274660933978490204813473174323032418953957274418258628190061480999760987317558534714813730464431340415
  | 455 => 9675677097823118926972424703432562387949827812495683050144329516509558333012216774794091391595676719730846099786806237482964861739186782079
  | 458 => 11908525658859223294760121268437066290850060053501019099651935423375594096449911575776314174894302258147533153997065059263030913083222523903
  | _ => 0
def witness : ℕ → ℕ
  | 7 => 0
  | 10 => 1019951063197558713610899639025308488680448688792730761302635477885080568135479577755971370962413259544744504318887042360008935252648225630015913963642050367170644221052280963441121257258055356243906709240482026171401048390084494262177872861969972807057754172376984555832333359860812852458451538926283035355267968242148850945281972443870744745679916057512472862741050884774634886588271876690248283245200816045294102817855357758865008780596196693240897752751912979492862184543148256098498659627401567577708284204769959693105371502387297934269507658277399801843988865006844700126103155797074651722304685706453682826962899669534486369807171866955614924388797027323104915686758607189098497538584580083752410081353497552379773124726661234533909724196694019778657760865861615751837023893378293839192003401140210915615436016923594194944
  | 11 => 1019954954002090564649693625916631674824280630201608297049252995873201162467480826991421184695975583158099616418577831853189882297854033996666674791337958822575099118690226061137479632450131083936015836288629981303630685904037696745142700594413588097389315336161799917305951525997631350814513471736377646289901599756661571811275035514618985688949061822041111793525997248964167358190033720092587948626001769595117309649246533681384851622857515420242570102050357782512223877348424364841499428407929524314113693093417156654497339175185739633698348761241091766552732236749613033519464078280609154293022645689664832421697936378063463178800553243864492141486551335131890398196248610151572250879356425841108318027796373588205023671656224588940555352708751866955547316604208935862796808277037243506196978812884134815773792997942690316288
  | 14 => 1019955014795911374822174781961808599607778004287023435377410025338851292555854587533550646742175574232460833356496812437792363392940908449401373986869931664461382474679238449391696951353831595447601827369477171041504637316396222427498176029399324190532539121261786625567626164723975660708085346193923536392071032462359334554908894044937165669894795904214047577579702278960139334140014469528234135611176657918076669512172997461244679476731974436497374682554478310393057537916738803257004732500813152003421601898415645272704170636605497514145860342232740337899137579841441781013226235455273405509565420977194772973867045940832903052038716963017075932202711531717204776662663777026040069018528873561549983449881576054307341984365140364002853590619520108185294417784716134806425383453864518852426597971473217481211553564989730062336
  | 35 => 1019955014796143284895698197896614035591008366212639613984402612654077165111652990744798506428018110977580850613075200585928286463909714418908402225630988672897292047202966821142246836645433056362684420394635272352448205460383455397800166193631408258623024849977108907428368751595006181724733524024435820563541337600145634210663441797566683030355852581723209605435968787439365302084162200633890290611811971179973847551923703485470329396824378020248209147810839202991487906040463073018834321520965162736999635343761849881425152348025523526614719240744152336157492455275884627874861698982485236484877094752950357543347870147509130472339331351896238181047022393011830796721979369364489338574087093760932162672141849688746946346531761216435771467847694025917742183579266997939313342104802779736590019602112369281768225778345028091904
  | 38 => 1019955014796164148819555194184738982258478118883715116447009137983155862441227013219225833719665086098216352110751610430513720176011981314248360251488239951618366209317128638170470277013016612815156819691467626202185475173656201811719692076143105067040721144370305814901494050986912792369931821424618213204091334919382786653487039624873091562818435284144282096986044511644455348624802246247758645120853443544235886205044003616170569617426599701899553421304811227228691046889894828975809860202982495674362179380813817388754581168410237639508812055979338830753398287707874903939072493216721251121826699975590609349545986513021519607332110508783540048368150065025822552170405337352826130325598413630023352709669524556229795252859971846038600283063636815979358496305492661515935892163524564072186145222915840553269406253759040847872
  | 49 => 1019955017329219151934706291316408225516495788284957258671823236827256784227528020923469185165029740311136851698538524673510351878237397973945873226207909601000695463665591060936597266722545403615641256573180377150590572637098829349802062331319177445435434398283562687955466649500087437906244462421176825119499899779739332897659215659693051193142619839201073634188505977552293918584768978750049452873033257844354020488179490008128103829114344940654050822491411424704587104906719290823153164607829973265808629686793040262280377148148168381731076291004497894268954957535059957935549612118065682733023880080152140183955406905651291500163417145246221952436870537187722659975369037990803061973864613681508662806276477517166174659224000857861742878866178283762617115074694413870007593750686653435468811516679099487771017383815025786880
  | 52 => 1103456867789042378748221578718429938803821763234001552068022542569135312134007222071669718077069105878498526042546338059713866845513740381118880230782844586398474327560512939344028417477282865231026025056406665315823593185345781447433645274022736600255985288964093040686515242832959351868159878172752076849016073805621767051131506528066770309874217761528126948533527108838787196889190077401664511047193465310553031692528754187327731714949282050055639329922993582420953930674451182548145893553081560952795606200477814013002421803201879478116089610808808226885412461239415114408822204601553567842793095932652230144643370214619868828000001374122796624306231823395704535298112712777309646680088696297151981114968381763407522332376927687784424095842862705454055738895325844506326526055815242777003009624589842435233954751267062415360
  | 55 => 13230465212062597697964061676533395524739762423203030500333092517853425349191618105633347245114529175985268205723149728020833235561243748104203984163236965541654892373988452460359093793513825256708467161142627973550216476131647804365857626411314839659598783243788880482611729861706019274733650969585275171619022984157009462325594616830861585262947103087521248239722739242541317226573261799556493387096271737474670463984328055882444437765811738305500146576813547689496734439962072318434478636283380074407541323627784240000751547697136577804638690925140741641264339824330831895112892006948689259726861592674898569469897383813573616744544540737001033383355520958568147183239397516128660459748244426289013463407939137498512600071596446648800974763127915724361204426254181917584551933323969677293781496697524293521515675349836457561817088
  | 58 => 1019955014796163818544051841273707419526624612403091785198372490387601334191297846408303924191154289966382095907491853162928989095004974600864942271932856811898692693696794905001391419816422129115428239062126359455889318097792030344335427487389973394478000473128342597110795097416261862291507698544613273471940903491528160920690813929034012042896589570309256544093812935765349451195740666907077315474463873798525602573393958662947672308931429823250806034929829157904373324542933718580007341693627457426640595007243370329430466077420170563666256477233034818156503311507457434525526670933097473174458674073534052535246104548039758475448737787768232919467751466032283034411528789883747720271440164825255660264289335564617385858430940722895412222480917043027092960230050769781102407194926423544747850164897415415829884397199235745728
  | 77 => 1019955014796143284844186243147859186983131945239852779207093736855456344547811185619582328129958197215536031719093788987962976536044063865740826159294084827037674067900392554847755909058394609760236691092004227602511051349369036054705131453661938891058392094605873485592158702819301137588890086951909609788217859630420023855649000041622959613865923387918168746916277881223603783336634112370872193996223960835203599227762323905909907513722552766499406837119143842962937318390374913540481274573141712315410719255389832232259596157845341195316368610209270826284134378508988505822591011415448812605139415898923422234932892082639959227332147856385929975137383829571345097398775498315559431074627900400506077327847962667165293811797395077165770068865021220351808385840241003871841705422712400986282327516683195471499921683989489778688
  | 91 => 16015611581967398025260831431993260686468990182365979702463706253213647297412540276155977267232762773684283299824230517154430802607326554347390024593487615010567470274122623954267604163407990545329733493563267331057129504914571789999546953553044300968446023285080203052416361747918882227093264706888776564997855197185583500560005504475754137712109114465736614678054352046480540111916727791607694252964971101576285496793445032595631253233006499237868178462906128862627361393102271184424484603821125427103724420397916186146096128201947877561015038397574176698830330928631832533453578292093931879871829396641439037074707372355365317842138910066044430898679304183520833013792030086576929590718894159509811326855452570427110440780282048613122850806152193778990921696575464622120954369525277279173690730882240806177232210039222398351310848
  | 94 => 1019955014796163214611722539047591071167074754478344894633124576448937789887364892667958253753863180006432406323571242483626111843906987450252216258690165794002853415388952558234180956733265197979005678453740042495806005207366405350040721455289509676326995465966247041783777128942431452701826146555234947925516520296900850308391194658192197476797326065482894795390587970532538104776315216173546339729048637121866600583802149545846898278890152236192666274171905553077125874320354819213532255396997558171970500143651517422270994901378528268832019800992681020989483347628613606071077657025051593672060246943034184208768636845738415296326714003566303570939104711671422901195440743845009791178734134496720454993848159196675471055050961553611276317030342340494428431727505598414036263400770904451752765120628034908970901851312698165440
  | 121 => 1019955017329236065627524268441070562049217854630705645942120397962752556405348166830229084755095843766659744313320416634157937325402969325201597036509991591337668220977694724816133731455583002846445360929447190350045380272738806948439519067137542334773126441065957978292246372069077262839379886632137932341078915284831885835992661399554126336221014473771238146098130862263562791143753096445068614412311938657077841660470178160780893292964518471383694042277365843098504066694573143347265434928657624125290989055301092057349753353546028711343469352549460964204310098883291537121638274776823071788959069073748140620878804220965109132918879312067529482384075879861923375931484150187077090086585600133373637852565446713296338037502015286251488126207665731119486901954598429156893248627147377527474129147937724308455885681889837580288
  | 124 => 1106112992724231243063128555842918856170232465246159810771063478893723829355193851134042215378986096019481443893483405570539234670965511842711614094073203929489044876282301319619072277965701208670593470847304472283588399304215136140651136034979551091968731557252822765400466482011996170478126158724151584249335028804543224382943867948044749081584205388464741383955500775128385307869234098275540222591629145462015706436462688060814760949106267337937619937786426322701957747007564793815244617863650651021784321105264959609611961835798883713609522502151258442817729912899827459675917164960005062667332007964578359246967557216855477762622399895043794840477051351781835577672228933789156154846108274918042139793367486139676188038347204746311688953716341036299695536853123648083611244522823863751076471267833558582914886676214150332416
  | 133 => 1019955017170901910278409893642291386025395836360845606451968716177000223176309825166249352843085182992452910061600866276945836810616555689023928422566300812524913310272569518294765334127595174225764027697990536507257225485904839060089989447691391177013194300968212434021420850703132587991588462666883273012298584288020746606075679923623697813420068602419820657517993964173912644841559738171327476332943027089363691342439614032432359101662784392654356303000901615465711920104122812332244748759775997322925900644055333785167263963391669937109581750010349824036716324464057247495592444369957669066308916593269613194574153532049176466348833511835694005806285387605377272000311785270156544463885893040633174796983962389723376225725274535392578822713233272797809916602250473354024963142818078194099219809504236503630798562230894854144
  | 136 => 1114039856115694114373639841985633031465796267738275037767119262738091403247469582500175858480345262951371356442890128831019977160347467969732353803782444407419847790533463048026902612324975009066979718301901853802068182971692105774062077301658556401898892428828002668271268116538257964636868033179660033283172556292970755080839077736753599058742260043828514244268500667572055645158014182164894449569132996143415915753958616755424627019501470854102095344464273457124091564208218158305629471131496452609436264174929401744596925793805639599518299089511245609793839352542082217060603983316392729982380655287189969004597974651706365070473407566937937995434181713951307004083866693266911369543607433725215562242976617064538061434040330852633888232112011160436342959506541433783710361143883191439204999928925122828274709493600957237184
  | 329 => 175091603137376160399636384316599065763865957540815410805917821502687870324893518019393351184823828489698951772602905907017838382621339454325026866236357264442906253893345317951717942355155660092690039135219959927575086709352616874452845268129777980547768106581077453166946141500240511844749560357518232118778699481395043799794365227856335667781476912475626160578473549283616765269908305000643004357492799990907174016993261086499017648400178602937649766113776968899893928850409442759192527591547275527530398781286193611133943795660812167849666878333581016552893680792051650516681979611375974242801633749730252206716315137951185819081763111854228097938097705501466246076223529147613434860022020760741240753625892095896778866799372717092350036290383440963649986022921018487392656494587037463099990662822458750973322297385382681067520
  | 332 => 1021366083231043568870137493914918725891852199153882021844324994571388056700632192809367102604951647866905214961718434739364250349445557394992024979826876332640037449613312832033478257372311292709268408969926827116710206280784997628770030879649571633872154056250542422586184746054441147140823933544609010870396651546279389064754741134198611208317578826592546659333858771802837978476501130475327163385011648947973865864866545904988395713777843687075995532652796841784698042281281290827329545208556637676799753101835169450650821782056229080520282284217491072001827994117246046703836519377814954375421380233351329474635933311486112607431076522449567436128985781640437031425599145152248037584149008762898721002527335361113917420885239736708611606393124023550274244034433260847871594299148478285914924131948856576091891490875580088320
  | 341 => 175091603137227721075431038449617729077142232739957468523081409864680032699320683079019779472892559509179566793492487532169132875429871370258187898964884007989726619354210113090362883113117399685332897840884429078327465298783172194827058560058962543385908346053343798251309227946926918859736909084119760291292023471335507735850003737844789458647969543272157375751748714739562122354506007535776307911765444230952296445981337273814424368144155086988981008259169931982243477077925369037751419326128986792258334076056136293552255664410444234279104014708215181488990442045998429860900982887643297616445099054211316940410851036386957871162152747201386262421786351514461414875604969559319385710555120930972549325885872178105241575616091226989046397986217942842887708910950289994988936098566340804611360429893167975369712401406929550704640
  | 344 => 1425995962715835758949444205295433770205689450735480540813852995792948406564007169419879332378226207565109123870727463658025257914739636708578616906211437994782520290556269738195807409513217320118039621804410761173688917684995404629622027332133064793679280152021625650547445557348781070928767268860619341517724713646467552907669254568704771314731143539774846459304591354698552536349113011165883615449328908992711470884428241440655254044082136235860594257575667068451758438808123969970846477441370364218533718543143486622747565679925827912533837721810453018664196537766571154981465984193368199635896411852514444311343806551719552644890144922783649882010615035037394598992892627592752306088668058655033996682003475843616258321294535320591269590928390181342792475679888782684229114188374445125327344320433662782934959605487018225218617344
  | 371 => 175091603133893164172268908542458360022114791974964533449497609950702886688591131649239957123458058963828255090910494205723641915754545221819553029314350540740289738647804259106691908251069416308116939214049522788928136075316077608085883792497476465402131931379778978010870542361926239858452857485758067712245319908781206985313033558688294646667461979242631682323472017534164466221823089172629603379479610384142179295987066440779386564334474770573260822738628983938421270886079253951219755525575404939345589848118135830520245856420309127552709592004779074254144072803233023151177560942565307333349903241672049940895834470718730393025755238550333113861722136195938378700999840197365095110616422229238705030462312716455566868202941862738681294480657977827895443655512385510342361559133792489375054737280235727940738295119833588662272
  | 374 => 1425995961346272563737878549812048024444166751943301457198772022463740552202974982325462869936024595159477123446337936649259093572585214844406298028187534163361616840476159361505379722586158689781764938101967006253977512855967061151111111857574057946079086436710345829520213199367617132580211955942271955381907980689485158145058047071246052682079522238475098777970973011274881131961996690389722608797232600717251326568787946788445623945078988110355094785951109578698951596613775261866261084289903451738090797881637570812907966945184510894459304841732884165893624583449646119746852013705202931238861069642619053280627244469921288062347887563638184488978692503546522855390201921980527504603486946448057510084901228167665859656322679142988960905402349363535874684436248472554175090170506223362073916334719542556676342205723729503056822272
  | 388 => 1019955014796143284844186243147859186983131945239852779207093736855443339767708954945892863110707596373529001392251370945886720225163888584608085727578921199242593007888642694032629396885506167465038427931580776782051161782337927181092150446528038295858654121137632704292767576676135485482933871552783551133063971335297247641686946301214224883035257972007840194060877733066822470756758088233519142005950151639139964493749886572803384559509359274547951665911596329154189277526597336593387370953191670271618527912456396507844202727363298552441902991890918831953709169113968859576058871502843439845695947419782440214423381956871610558926356759292376571793227453259723988137915764411009304891811163880257505650628447751216914700977662166407876554544131867844969413045356349770832753455025443572572491744533116682389360765895138344960
  | 407 => 175092972697090849444823543695108343496548054035118171175768912328515457884225408621050494314321627931957889358920512229105738105189953678334374684969768114754371499491323664528779251600557403750863192207411907744083627202678456334785570080742180247406257761296229050977497919494179343105810105897884544839483038395526693035032373459076150740712939989526247592085643101530730364362835579740665530785886737085435220427793116029857866298082533361474237654429529528688318770637762163082944954132742524523063554914323699171240455825947170478108068049910678214671216903978775642420353090376590053298525939336329899891774198289026847165441138131311636523557686497741905774311027122963151817825770685996268269100968829888251464309973156958726663583775376096498716847935842363390187646751762862399973027274695099617751701625282882688860160
  | 410 => 175091603133846180047277813984331818774789323043556809647399188330964082065613082514785451580952158030080442974752731627560318233934896824926377308339791246851392753663804141070305540255062233855585799396668999702073153339219644269351113368200484663052127903024471841138781224266593220821626836912247562482322059991313228557408479188300989887630776173531676268589911563436674007952716147557566189172775253243420339917459763186451734589610120528359585571173034857995090886434144104889143688334984010490443084724606262723320494185414740323742024513590657199537879730000187252291983669908827394058760615841551433556555774700004631394584268125050384105492667243691341683607513913526233872476979535876867586533693403952403736698087694216779256177168592304649385096912870507034556705776539762865339479363407487080331208286752700134064128
  | 413 => 175091603137170825816660698866688395201520472345177816218454321699263271849025266274408995821655850914371524636892906949846915084465649427480106546052440171691983131646998506705143767590083383406067955175809983287495298222425390729569185110382250587012196838129694172296203522468140571334524499306149073342640608483417713507649718918462273503486456540933634451642159480075915542117503580018736107838692020680712247465225211701006479268279505326176291107065876150280561511150072084055238087055514576357539759403298768003463163842847614827458594887517251975592678490255799356382137190626409628259391865745757760536359849191564917884554512290874793174046620001129804427932473440802009554817849338090368862797461045719359757786155860854572382613634738264315917412036519701953261202042503109998937798196915836535265110819689417972645888
  | 416 => 1604245330389742979879744549505531704360594858424610840890870464763543519892920336720840108375506941970420940998939238975203236050935537388311991954008738086414801595422132692653826880516470665562063730637480919946608829191262124829000988611236069946185109228239953742943090295444234852601022319464757314411539290863588836016427981212119306010050687482102941779702909008068736583806476957532667413844901739025795973045021384152981646786659319727886446927605988997011430969569134104836200767922744499433224947692037201583892563802400413934724973254614140684777773518146678278878838356881517881876163588170735901472400007261733058048942980992700314214962871560346310649423391217943240984811998340035549104057953168157652871241684591393982163909808571027931894429573351560878616563712117742240081952354712882424022923214650232604448522240
  | 427 => 175091603133846163741138948589714701974856767525598243848976614031128112223733386221779713013301539774149422491943945958984703177930061148320251549482314392720509443821250972674748181600120327855917434278439168078619776812192728887041995403938163294596406244199590731990565779417607701659717243372928203130899299518443299730318586210878121241940367185172086364168471917300777992744956583320498298975303582048024636631398814814566772497548058312881258542899737216667707000655176697616588432495955901365397045316557346652282312375280613672596847712139423204913433776901576920471252079724091943358254656357598623029982808534750234299708843219183840412687822883572040620720934051032406577656778591580483280644504496868603489731042344331998789526179462813195319674124733502314001458381386064433937282648408385263956455609080267914870784
  | 430 => 1019955014796159591017626922599068272768411510974505244067767003568363187417509061666544268143457628216217233613719930963226646672006563111831514895181511346121997724432311237586533835823503972555961752413740940419679823537655545904811404861055363585471841808981606591795244805978519765677132204659634457098626338798777535018860098032047285089524117628717231446254232083726383685127173195180149298306104145892291539736741633021752383372602568746388674153804076577840888558674294026004672037499758874393966481788599685402404560638488172979323001289438216950632144849601999877390274899089879652780197304690433633679095034930512438806532968682924746097368803672899366895340115329668080599265472385890800384237389025345430022743568948636282390372189202010941428098652452045040352310607989956939635822816877225108670533689598380343296
  | 451 => 175091603133845931831082379842281124001071020891578838604195082120312182508564982631631795174301752529787512855205253691818020317109398370638348937554625561420185943411428524657579473189665004518831048605934920264904183501934079884948560106361754595151967948667461886977653016697334357469125427355301478467125742767594271814718400654791573336146442441546783544081709462985856103862498134066577215008008925246339100312750408034839719835969559312319041884940803158241680968835762907579696600150168802950338405971698375210405278448783798354812370593653177392840872591466985443034169424967175005501373648325261974353528001772568278666915153951010900081664309965704001901477729084299515322334146562134706495718042654177717284230505191282728999602911366571788182152259578001930370426165561248046679649942915918817661183640316840058552320
  | 454 => 1019954954002090564649693625916631674824280630201608297049252995873201162467480826991421184695975583158099616418577831853189882297854033996666674791337958822575099118690226061137479632450131083936015836288629981303630685904037682393509009666232035284224753280265080437535815841893834650749393079575669786289157674032292893059639743048387304466475930294153721754625771391046882459937634618050974706639632200378721276448162573150831699102626345710296607363447871492467381642706368658548891449399525834201109806192742137876150926173153861335523477115434137691155773938830426912575137710932991065077310467178132347506847880262669468800157934193824517075769102157590935814860357437006317002482010856256937681686810369456632592967542711669234626118049021338239490849679775993781552524659194850307057114176139077716938676879383865589760
  | 455 => 175091599182247579169871104699344623890143691576085447356952423703605497529923994181441752015214275794909160847256681842503666997614236092553235016832530890072960117131921661023304101972149541897193297254723530613214124436790453234117703535446367194438223622768565059140765788928373962420924973152314384757350213650718062565379953075464419723064041461142747096386591244557527346563831134594231946576970127290124830214522461135093146271348420717762301324577535447554663462213299309915610995383580300778279235250940285057805739396901155106464042451531169265512070998723518682234367710073063163074153963910026071983949151178904283611942673126959132891962966961772631133445435742482128908944906383350818047008335071360647205205962304530846659786325139491937274075684890308715812518314011968565576849496404053621350057344779705615646720
  | 458 => 0
  | _ => 0
end Fonollosa462.Filter
end

section
/-! Every rejected coordinate gives a smaller one of the published seventeen seeds. -/
open Finset Mod462 Mod462.Direct
namespace Fonollosa462.Filter

def coord (t y : V) : ℕ → V
  | 0 => 0
  | 1 => 3
  | 2 => t
  | _ => y

def cert (t y : V) : Bool :=
  let code := (witness t.val >>> (6*y.val)) &&& 63
  let k := (code-1)/2
  let atAxis := fun m => coord t y (m >>> (2*k) &&& 3)
  let a := atAxis axis0
  let b := atAxis axis1
  let c := atAxis axis2
  let choices := if (code-1)%2=0 then units0 else units1
  let j := choices >>> (9*(b-a).val) &&& 511
  let u : V := j
  let s := u*(c-a)
  decide (j.Coprime 462 ∧ u*(b-a)=3 ∧ s.val∈seeds ∧ s.val<label t.val)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem earlier {A : Finset V} {t y : V} (h0 : 0∈A) (h3 : 3∈A) (ht : t∈A) (hy : y∈A)
    (ok : cert t y=true) : ∃ s, Presents A s ∧ s.val<label t.val := by
  let code := (witness t.val >>> (6*y.val)) &&& 63
  let k := (code-1)/2
  let atAxis := fun m => coord t y (m >>> (2*k) &&& 3)
  have inA (m : ℕ) : atAxis m∈A := by
    change coord t y _∈A
    generalize m >>> (2*k) &&& 3 = i
    cases i with
    | zero => exact h0
    | succ i =>
      cases i with
      | zero => exact h3
      | succ i => cases i <;> first | exact ht | exact hy
  let choices := if (code-1)%2=0 then units0 else units1
  let j := choices >>> (9*(atAxis axis1-atAxis axis0).val) &&& 511
  let s := (j:V)*(atAxis axis2-atAxis axis0)
  change decide (j.Coprime 462 ∧ (j:V)*(atAxis axis1-atAxis axis0)=3 ∧ s.val∈seeds ∧ s.val<label t.val)=true at ok
  obtain ⟨unit,e,hs,lt⟩ := of_decide_eq_true ok
  let u := ZMod.unitOfCoprime j unit
  have ue : (u:V)=(j:V) := ZMod.coe_unitOfCoprime _ _
  exact ⟨s,⟨hs,_,inA axis0,_,inA axis1,_,inA axis2,u,by rw [ue,e],by rw [ue]⟩,lt⟩

def Row (t : ℕ) := ∀ y : V, (mask t).testBit y.val=true ∨ cert (t:V) y=true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allowed {A : Finset V} {t y : V} (h0 : 0∈A) (h3 : 3∈A) (ht : t∈A) (hy : y∈A)
    (least : ∀ s, Presents A s → label t.val ≤ s.val) (row : Row t.val) :
    (mask t.val).testBit y.val=true := by
  rcases row y with hit|ok
  · exact hit
  · rw [ZMod.natCast_zmod_val] at ok
    obtain ⟨s,p,lt⟩ := earlier h0 h3 ht hy ok
    exact (lt.not_ge (least s p)).elim
end Fonollosa462.Filter
end

section
namespace Fonollosa462.Filter
def orientations : List ℕ := [7, 458, 10, 455, 11, 454, 14, 451, 35, 430, 38, 427, 49, 416, 52, 413, 55, 410, 58, 407, 77, 388, 91, 374, 94, 371, 121, 344, 124, 341, 133, 332, 136, 329]
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7 : Row 7 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row458 : Row 458 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row10 : Row 10 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row455 : Row 455 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row11 : Row 11 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row454 : Row 454 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row14 : Row 14 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row451 : Row 451 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row35 : Row 35 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row430 : Row 430 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row38 : Row 38 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row427 : Row 427 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row49 : Row 49 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row416 : Row 416 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row52 : Row 52 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row413 : Row 413 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row55 : Row 55 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row410 : Row 410 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row58 : Row 58 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row407 : Row 407 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row77 : Row 77 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row388 : Row 388 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row91 : Row 91 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row374 : Row 374 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row94 : Row 94 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row371 : Row 371 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row121 : Row 121 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row344 : Row 344 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row124 : Row 124 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row341 : Row 341 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row133 : Row 133 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row332 : Row 332 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row136 : Row 136 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row329 : Row 329 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rows : ∀ t∈orientations, Row t := by
  intro t ht
  simp only [orientations,List.mem_cons,List.not_mem_nil,or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact row7
  · exact row458
  · exact row10
  · exact row455
  · exact row11
  · exact row454
  · exact row14
  · exact row451
  · exact row35
  · exact row430
  · exact row38
  · exact row427
  · exact row49
  · exact row416
  · exact row52
  · exact row413
  · exact row55
  · exact row410
  · exact row58
  · exact row407
  · exact row77
  · exact row388
  · exact row91
  · exact row374
  · exact row94
  · exact row371
  · exact row121
  · exact row344
  · exact row124
  · exact row341
  · exact row133
  · exact row332
  · exact row136
  · exact row329
end Fonollosa462.Filter
end

section
/-! Signed sums and packed compatibility rows, adapted from the checked modulus-420 OMA proof. -/
namespace Cyclic462
abbrev V := Mod462.V
def centered (a : V) (S : Finset V) := ∑ x ∈ S, (x-a)
abbrev Collision := Mod462.Collision
def Bad (A : Finset V) : Prop := A.card=9 ∧ 0∈A ∧ True ∧ Mod462.Direct.NonunitPairs A ∧ ¬Collision A
end Cyclic462

section
namespace Cyclic462.Bits

open Finset


/-- One bit for every centered subset sum of the current points. -/
def Tracks (m : BitVec 462) (a : V) (X : Finset V) : Prop :=
  ∀ z : V, m.getLsbD z.val = true ↔ ∃ S ⊆ X, centered a S = z

def UniqueSums (a : V) (X : Finset V) : Prop :=
  ∀ ⦃S T : Finset V⦄, S ⊆ X → T ⊆ X → centered a S = centered a T → S = T

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rotate_at (m : BitVec 462) (d z : V) :
    (m.rotateLeft d.val).getLsbD z.val = m.getLsbD (z - d).val := by
  rw [BitVec.getLsbD_rotateLeft_of_le d.val_lt]
  by_cases h : z.val < d.val
  · have hd : d ≠ 0 := by intro hd; simp [hd] at h
    let _ : NeZero d := ⟨hd⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero]
    have hz := z.val_lt
    have hd' := d.val_lt
    simp [h, Nat.add_comm, Nat.mod_eq_of_lt (show 462 - d.val + z.val < 462 by omega)]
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
theorem tracks_empty (a : V) : Tracks (1#462) a ∅ := by
  intro z
  simp [centered]
  exact eq_comm

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracks_insert {m : BitVec 462} {a x : V} {X : Finset V}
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
private theorem and_eq_zero_iff (m n : BitVec 462) :
    m &&& n = 0 ↔ ∀ z : V, ¬(m.getLsbD z.val = true ∧ n.getLsbD z.val = true) := by
  constructor
  · rintro he z ⟨hm, hn⟩
    have h := congrArg (fun v : BitVec 462 => v.getLsbD z.val) he
    simp [hm, hn] at h
  · intro h
    refine BitVec.eq_of_getLsbD_eq_iff.mpr fun i hi => ?_
    have hr := h (i : V)
    rw [ZMod.val_natCast_of_lt hi] at hr
    simp_all

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem unique_insert_iff {m : BitVec 462} {a x : V} {X : Finset V}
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
def rot (s d : ℕ) : ℕ := ((s <<< d) &&& (2^462 - 1)) ||| (s >>> (462-d))

def extendMask (s d : ℕ) : ℕ := s ||| rot s d

def TracksNat (s : ℕ) (a : V) (X : Finset V) : Prop :=
  s < 2^462 ∧ ∀ z : V, s.testBit z.val = true ↔ ∃ S ⊆ X, centered a S = z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem tracks_toNat_iff (m : BitVec 462) (a : V) (X : Finset V) :
    TracksNat m.toNat a X ↔ Tracks m a X :=
  ⟨fun h => h.2, fun h => ⟨m.isLt, h⟩⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rot_toNat (m : BitVec 462) (d : ℕ) (hd : d < 462) :
    rot m.toNat d = (m.rotateLeft d).toNat := by
  simp only [rot, BitVec.toNat_rotateLeft, Nat.mod_eq_of_lt hd, Nat.and_two_pow_sub_one_eq_mod]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem tracksNat_empty (a : V) : TracksNat 1 a ∅ :=
  (tracks_toNat_iff (1#462) a ∅).mpr (tracks_empty a)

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


end Cyclic462.Bits
end

-- DifferenceSupport
section
namespace Cyclic462.Differences

open Finset Bits


def Difference (a : V) (X : Finset V) (z : V) : Prop :=
  ∃ S ⊆ X, ∃ T ⊆ X, centered a S - centered a T = z

def TracksD (m : ℕ) (a : V) (X : Finset V) : Prop :=
  m < 2^462 ∧ ∀ z : V, m.testBit z.val = true ↔ Difference a X z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem testBit_rot (m : ℕ) (hm : m < 2^462) (d z : V) :
    (rot m d.val).testBit z.val = m.testBit (z-d).val := by
  let v := BitVec.ofNatLT m hm
  change (rot v.toNat d.val).testBit z.val = v.getLsbD (z-d).val
  rw [rot_toNat v d.val d.val_lt]
  exact rotate_at v d z

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem rot_lt (m : ℕ) (hm : m < 2^462) (d : V) : rot m d.val < 2^462 := by
  let v := BitVec.ofNatLT m hm
  change rot v.toNat d.val < 2^462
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
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
/-- Test the globally indexed candidate bit removed by the rotated difference mask. -/
theorem candidateBit_false {m : ℕ} {A X : Finset V} {a b : V} (hn : ¬ Collision A)
    (ha : a ∈ A) (hX : insert b X ⊆ A.erase a) (hm : TracksD m a X) (hb : b ∉ X) :
    (rot m a.val).testBit b.val = false := by
  rw [testBit_rot m hm.1]
  exact differenceBit_false hn ha hX hm hb


end Cyclic462.Differences
end

namespace Cyclic462.Search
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

end Cyclic462.Search

namespace Cyclic462.Packed
open Search Bits Differences

def full := 2^462-1
def pairs (_ : ℕ) : ℕ := 5580552354262196233961469891740393910270058425414683801762801074600286427100181825659918068147377898858275046700887519036172559677467779036

def clearLow (p : ℕ) := p &&& (p-1)
def enough : ℕ → ℕ → Bool
  | 0, _ => true
  | n+1, p => p != 0 && enough n (clearLow p)


end Cyclic462.Packed

namespace Cyclic462.Packed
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


end Cyclic462.Packed

namespace Cyclic462.Hashed
open Finset Packed

/-- Indices of singleton masks modulo 467, where 2 has multiplicative order 462. -/
def indices : ℕ := 77269893994695331975337969666707518198347328914972219405850331955905263151961725313331733417045396337307636767792634177782471891213656433958976019767888123703387385398899857216680926367200792915352172252470533757481653058026024804299064172764399482421663848679709518274103881424215606508767860516397233942884546688632992619134693733614219515269777133226216287601515533235568293030545031984516940569379681061402873059382372636964891101563571614457595086504943239841378963365028462779854480418862382361015960810980716835193000331858432017073986602176626884393388976403311088292500106094230495984581936621657492015962082260023730324738889262655548730844779198184911525714860366810723506114118588900504969158573538432322234483175276602296482956919852135176365991947248531981552912881149251399215956004428072260510814113051731439791293482771660570857655793772013076006240760696071652665694395305056985166166115479440082271013170591485800041680521113845982950370951869743358581137437173644973731993307236132069501824951589958830977764111492149829404641134386510205289557832677185330368851050979663123199156045767968558736402916611948080192775346173752120229983595355865683066735068670265714296915682487750253166326722777736300042389975047703757046984397427455671163682816

def index (p : ℕ) := (indices >>> (9*((p ^^^ clearLow p)%467))) &&& 511

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem singleton_index : ∀ i : Fin 462, (indices >>> (9*(2^i.val%467))) &&& 511 = i.val := by decide +kernel

/-- If a lookup fails or the iteration budget expires, the search reports a
possible solution. A negative certificate therefore covers every marked bit. -/
def choose (f : V → ℕ → Bool) (need : ℕ) : ℕ → ℕ → Bool
  | 0,p => enough (need+1) p
  | fuel+1,p =>
    if !enough (need+1) p then false else
    let i := index p
    if !(i<462 && p.testBit i) then true else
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
    · rw [card_image_of_injective _ (ZMod.val_injective 462),sz]
    · intro n hn
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hn
      exact all x hx
  induction fuel generalizing p with
  | zero => exact en p bits
  | succ k ih =>
    let i := index p
    simp only [choose,en p bits,Bool.not_true,Bool.false_eq_true,if_false]
    change (if !(decide (i < 462) && p.testBit i) then true else _) = true
    split
    · rfl
    · rename_i guard
      have hi : i < 462 := by by_contra h; simp [h] at guard
      have cast : (i : V).val = i := ZMod.val_natCast_of_lt hi
      let q := p ^^^ (1 <<< i)
      have keep (t : V) (ht : t ∈ T) (hne : t ≠ (i : V)) : q.testBit t.val = true := by
        have neq : t.val ≠ i := fun e => hne (ZMod.val_injective 462 (e.trans cast.symm))
        simp [q,Nat.testBit_xor,Nat.one_shiftLeft,Nat.testBit_two_pow,neq,Ne.symm neq,bits t ht]
      simp only [Bool.or_eq_true]
      by_cases hy : (i : V) ∈ T
      · exact Or.inl (take _ hy q (fun t ht => keep t (mem_erase.mp ht).2 (mem_erase.mp ht).1))
      · exact Or.inr (ih q (fun t ht => keep t ht (fun e => hy (e ▸ ht))))

end Cyclic462.Hashed

namespace Cyclic462.Hashed
open Finset Packed Search Bits Differences

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem paired {A : Finset V} (h : Bad A) {x y : V} (hx : x ∈ A) (hy : y ∈ A) (neq : y ≠ x) :
    (rot (pairs 3) x.val).testBit y.val = true := by
  rw [testBit_rot _ (by decide)]
  have full_table : ∀ z : V, z ≠ 0 → z.val.gcd 462 ≠ 1 → (pairs 3).testBit z.val = true := by decide +kernel
  apply full_table _ (sub_ne_zero.mpr neq)
  intro eq
  exact h.2.2.2.1 x hx y hy (by simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime (y-x).val 462).2 eq)


end Cyclic462.Hashed

namespace Cyclic462.FixedCentres
open Finset Search Bits Differences Packed

/-- Each set bit comes from a signed subset difference at one already selected
centre, translated by a prescribed multiple of that centre. -/
def Bound (rs : Rows) (j : V) (m : ℕ) : Prop :=
  m < 2^462 ∧ ∀ z : V, m.testBit z.val = true →
    ∃ r ∈ rs, r.2.testBit (z-j*r.1).val = true

def bundle (j : V) : Rows → ℕ
  | [] => 0
  | r::rs => rot r.2 (j*r.1).val ||| bundle j rs

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem bundle_bound {rs : Rows} (ub : ∀ r ∈ rs, r.2 < 2^462) (j : V) :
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

end Cyclic462.FixedCentres

namespace Cyclic462.FixedCentres
open Finset Search Packed Hashed

def oddMask : ℕ := ((2^462-1)/3) <<< 1

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem odd_bit : ∀ y : V, oddMask.testBit y.val = decide (y.val%2 = 1) := by decide +kernel

def oddPart (T : Finset V) := T.filter (fun x => x.val%2=1)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem enough_mask {p n : ℕ} {T : Finset V} (sz : n ≤ T.card) (bits : ∀ y ∈ T, p.testBit y.val = true) :
    enough n p = true := by
  apply enough_of_bits (T.image ZMod.val)
  · simpa only [card_image_of_injective _ (ZMod.val_injective 462)] using sz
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
    change (if !(decide (i < 462) && p.testBit i) then true else _) = true
    split
    · rfl
    · rename_i guard
      have hi : i < 462 := by by_contra h; simp [h] at guard
      have cast : (i : V).val = i := ZMod.val_natCast_of_lt hi
      let q := p ^^^ (1 <<< i)
      have keep (t : V) (ht : t ∈ T) (hne : t ≠ (i : V)) : q.testBit t.val = true := by
        have neq : t.val ≠ i := fun e => hne (ZMod.val_injective 462 (e.trans cast.symm))
        simp [q,Nat.testBit_xor,Nat.one_shiftLeft,Ne.symm neq,bits t ht]
      simp only [Bool.or_eq_true]
      by_cases hy : (i : V) ∈ T
      · exact Or.inl (take _ hy q (fun t ht => keep t (mem_erase.mp ht).2 (mem_erase.mp ht).1))
      · exact Or.inr (ih q (fun t ht => keep t ht (fun e => hy (e ▸ ht))))

def select (k r p : ℕ) (f : V → ℕ → Bool) :=
  if r=0 then choose f k 462 p else
    let idle := p &&& (full ^^^ oddMask)
    choose (fun x q => f x (q ||| idle)) (r-1) 462 (p &&& oddMask)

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
  · exact choose_ok f k 462 p T sz bits (fun x hx q hq => take x hx q hq (rest x))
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
      · have fy : full.testBit t.val = true := (Nat.testBit_two_pow_sub_one 462 t.val).trans (decide_eq_true t.val_lt)
        simp [Nat.testBit_or,Nat.testBit_and,Nat.testBit_xor,bits t mem,fy,odd_bit,hop]

end Cyclic462.FixedCentres

namespace Cyclic462.Bands
open FixedCentres Packed Search Bits

/-- Two identical copies of a 462-bit circular row occupy one 924-bit lane. -/
def laneMask : ℕ → ℕ
  | 0 => 0
  | n+1 => full ||| (laneMask n <<< 924)

def doubleLow (v : ℕ) := v ||| (v <<< 462)

def pack (q : V → ℕ) : ℕ → V → ℕ
  | 0,_ => 0
  | n+1,j => doubleLow (q j) ||| (pack q n (j+1) <<< 924)

def shifted (w x n : ℕ) :=
  let lo := ((w >>> 924) ||| (w >>> (462-x)) ||| (w >>> (1848+x))) &&& laneMask n
  doubleLow lo

def badPair (w x k : ℕ) :=
  (w >>> (924*k+(462-x))) ||| (w >>> (924*(k+2)+x))

def neighbourWord := doubleLow (pairs 3)
def nextPool (p w x k : ℕ) :=
  p &&& (neighbourWord >>> (462-x)) &&& (full ^^^ badPair w x k)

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

end Cyclic462.Bands

namespace Cyclic462.Bands
open Packed FixedCentres Search Bits Differences

def Rep (n : ℕ) (b : V) (q : V → ℕ) (w : ℕ) : Prop :=
  ∀ i, i<n → ∀ t, t<924 → w.testBit (924*i+t) = (q (b+(i:V))).testBit (t%462)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem small (m a : ℕ) (hm : m < 2^462) (ha : 462 ≤ a) : m.testBit a = false :=
  Nat.testBit_lt_two_pow (hm.trans_le (Nat.pow_le_pow_right (by decide) ha))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem doubled_read {m t : ℕ} (hm : m < 2^462) (ht : t<924) :
    (doubleLow m).testBit t = m.testBit (t%462) := by
  simp only [doubleLow,Nat.testBit_or,Nat.testBit_shiftLeft]
  by_cases h : t < 462
  · simp [Nat.mod_eq_of_lt h,show ¬462≤t by omega]
  · have he : t%462 = t-462 := by omega
    simp [he,show 462≤t by omega,small m t hm (by omega)]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem doubled_size {m : ℕ} (hm : m < 2^462) : doubleLow m < 2^924 := by
  have h1 := hm.trans_le (Nat.pow_le_pow_right (n:=2) (by decide) (show 462≤924 by decide))
  exact Nat.or_lt_two_pow h1 (by rw [Nat.shiftLeft_eq,show (2:ℕ)^924 = 2^462 * 2^462 from pow_add 2 462 462]; exact Nat.mul_lt_mul_of_pos_right hm (Nat.two_pow_pos _))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem pack_rep (q : V → ℕ) (bound : ∀ j, q j < 2^462) (n : ℕ) (b : V) : Rep n b q (pack q n b) := by
  induction n generalizing b with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi t ht
    cases i with
    | zero =>
      simp only [Nat.mul_zero,Nat.zero_add,Nat.cast_zero,add_zero,pack,Nat.testBit_or,Nat.testBit_shiftLeft]
      simp [show ¬924 ≤ t by omega,doubled_read (bound b) ht]
    | succ i =>
      have ha : 924 ≤ 924*(i+1)+t := by omega
      have vanish : (doubleLow (q b)).testBit (924*(i+1)+t) = false :=
        Nat.testBit_lt_two_pow ((doubled_size (bound b)).trans_le (Nat.pow_le_pow_right (by decide) ha))
      rw [pack,Nat.testBit_or,vanish,Nat.testBit_shiftLeft]
      have off : 924*(i+1)+t-924 = 924*i+t := by omega
      simp only [ha,decide_true,Bool.true_and,Bool.false_or,off,ih (b+1) i (by omega) t ht]
      have key : b + 1 + (i:V) = b + ((i+1:ℕ):V) := by push_cast; abel
      rw [key]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lane_bit (n i t : ℕ) (hi : i<n) (ht : t<924) :
    (laneMask n).testBit (924*i+t) = decide (t<462) := by
  induction n generalizing i with
  | zero => omega
  | succ n ih =>
    rw [laneMask,Nat.testBit_or,Nat.testBit_shiftLeft]
    have base (a : ℕ) : full.testBit a = decide (a<462) := Nat.testBit_two_pow_sub_one 462 a
    rw [base]
    cases i with
    | zero => simp [show ¬924≤t by omega]
    | succ i =>
      have q : 924*(i+1)+t-924=924*i+t := by omega
      simp only [show ¬924*(i+1)+t < 462 by omega,show 924≤924*(i+1)+t by omega,decide_false,decide_true,
        Bool.true_and,Bool.false_or,q]
      exact ih i (by omega)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem duplicate_fields (n i t v : ℕ) (hi : i<n) (ht : t<924) :
    (doubleLow (v &&& laneMask n)).testBit (924*i+t) = v.testBit (924*i+t%462) := by
  simp only [doubleLow,Nat.testBit_or,Nat.testBit_shiftLeft,Nat.testBit_and,lane_bit n i t hi ht]
  by_cases hl : t<462
  · rw [Nat.mod_eq_of_lt hl]
    cases i with
    | zero => simp [hl,show ¬462≤t by omega]
    | succ i =>
      have eq : 924*(i+1)+t-462 = 924*i+(t+462) := by omega
      simp [hl,eq,lane_bit n i (t+462) (by omega) (by omega)]
  · have ge : 462 ≤ 924*i+t := by omega
    have eq : 924*i+t-462 = 924*i+(t%462) := by omega
    simp [hl,ge,eq,lane_bit n i (t%462) hi (by omega),Nat.mod_lt _ (by decide : 0<462)]

end Cyclic462.Bands

namespace Cyclic462.Bands
open Packed FixedCentres Search Bits Differences

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem subIndex (z x : V) : (462-x.val+z.val)%462 = (z-x).val := by
  by_cases hx : x = 0
  · subst x
    simp [Nat.mod_eq_of_lt z.val_lt]
  · let _ : NeZero x := ⟨hx⟩
    rw [sub_eq_add_neg, ZMod.val_add, ZMod.val_neg_of_ne_zero, Nat.add_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem shifted_rep {w n : ℕ} {b : V} {q : V → ℕ} (rep : Rep (n+2) b q w)
    (bound : ∀ j, q j < 2^462) (x : V) :
    Rep n (b+1) (fun j => FixedCentres.add x (q (j-1)) (q j) (q (j+1))) (shifted w x.val n) := by
  intro i hi t ht
  let z : V := (t%462:ℕ)
  have hz : z.val=t%462 := ZMod.val_natCast_of_lt (Nat.mod_lt _ (by decide))
  have xt := x.val_lt
  have zt := z.val_lt
  simp only [shifted,duplicate_fields n i t _ hi ht,Nat.testBit_or,Nat.testBit_shiftRight]
  rw [← hz]
  have mid : 924 + (924*i+z.val) = 924*(i+1)+z.val := by omega
  have lo : 462-x.val + (924*i+z.val) = 924*i+(462-x.val+z.val) := by omega
  have high : 1848+x.val + (924*i+z.val) = 924*(i+2)+(x.val+z.val) := by omega
  rw [mid,lo,high,rep (i+1) (by omega) _ (by omega),rep i (by omega) _ (by omega),
      rep (i+2) (by omega) _ (by omega),Nat.mod_eq_of_lt zt,subIndex]
  rw [show (x.val+z.val)%462 = (z+x).val by rw [ZMod.val_add,Nat.add_comm]]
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
  rw [doubled_read (by decide : pairs 3 < 2^462) (by omega),subIndex,paired]
  rw [show 924*k+(462-x.val)+y.val = 924*k+(462-x.val+y.val) by omega,rep k (by omega) _ (by omega),
    show 924*(k+2)+x.val+y.val=924*(k+2)+(x.val+y.val) by omega,rep (k+2) (by omega) _ (by omega)]
  rw [subIndex,show (x.val+y.val)%462=(y+x).val by rw [ZMod.val_add,Nat.add_comm]]
  have two : -(k:V)+((k+2:ℕ):V)=2 := by push_cast; abel
  simp only [neg_add_cancel,two,f,Bool.xor_false,Bool.true_and,full,Nat.testBit_two_pow_sub_one,yt,decide_true]
end Cyclic462.Bands

namespace Cyclic462.Degree
open Packed
def pitch := 1024
def repeatMask (d n : ℕ) := ((1 <<< (d*n))-1)/((1 <<< d)-1)
def live (p d s : ℕ) :=
  let ones := repeatMask pitch 462
  let cols := p*ones
  let dd := (Bands.doubleLow d * repeatMask (pitch+1) 462) >>> 462
  let ss := Bands.doubleLow s * repeatMask (pitch-1) 462
  let e := cols &&& dd &&& ss
  let many := e &&& ((e ||| (ones <<< 462))-ones)
  let marked := (((many + full*ones) >>> 462) &&& ones) % ((1 <<< (pitch-1))-1)
  marked &&& p

def trim (p w : ℕ) :=
  live p (pairs 3 &&& (full ^^^ (w >>> 924))) (full &&& (full ^^^ (w >>> 2772)))
end Cyclic462.Degree

namespace Cyclic462.Degree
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
theorem repeat_pitch : repeatMask pitch 462 = fields pitch 462 (fun _ => 1) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem repeat_plus : repeatMask (pitch+1) 462 = fields (pitch+1) 462 (fun _ => 1) := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem repeat_minus : repeatMask (pitch-1) 462 = fields (pitch-1) 462 (fun _ => 1) := by decide +kernel

end Cyclic462.Degree

namespace Cyclic462.Degree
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
private theorem geombits {d v : ℕ} (h : v<2^d) (i j : ℕ) (hi : i<462) (hj : j<d) :
    (v * fields d 462 (fun _ => 1)).testBit (d*i+j) = v.testBit j := by
  rw [fields_mul]; simpa only [Nat.mul_one] using fields_bit (f:=fun _ => v*1) (fun _ _ => by simpa using h) i j hi hj

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cols_bit {p i j : ℕ} (hp : p<2^462) (hi : i<462) (hj : j<pitch) :
    (p*repeatMask pitch 462).testBit (pitch*i+j)=p.testBit j := by
  rw [repeat_pitch]; exact geombits (hp.trans_le (by decide)) _ _ hi hj

def edges (p d s : ℕ) :=
  (p*repeatMask pitch 462) &&& ((Bands.doubleLow d * repeatMask (pitch+1) 462) >>> 462) &&&
    (Bands.doubleLow s * repeatMask (pitch-1) 462)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_bit {p d s : ℕ} (hp : p<2^462) (hd : d<2^462) (hs : s<2^462) (x y : V) :
    (edges p d s).testBit (pitch*x.val+y.val) =
      (p.testBit y.val && d.testBit (y-x).val && s.testBit (y+x).val) := by
  have hx := x.val_lt
  have hy := y.val_lt
  have dx : Bands.doubleLow d < 2^(pitch+1) := by
    apply Nat.or_lt_two_pow (hd.trans_le (by decide))
    rw [Nat.shiftLeft_eq]; exact (Nat.mul_lt_mul_of_pos_right hd (Nat.two_pow_pos 462)).trans_le (by decide)
  have sx : Bands.doubleLow s < 2^(pitch-1) := by
    apply Nat.or_lt_two_pow (hs.trans_le (by decide))
    rw [Nat.shiftLeft_eq]; exact (Nat.mul_lt_mul_of_pos_right hs (Nat.two_pow_pos 462)).trans_le (by decide)
  simp only [edges,Nat.testBit_and,cols_bit hp hx (show y.val<pitch by exact hy.trans_le (by decide)),
    Nat.testBit_shiftRight,repeat_plus,repeat_minus]
  rw [show 462+(pitch*x.val+y.val)=(pitch+1)*x.val+(462-x.val+y.val) by dsimp [pitch]; omega,
    geombits dx _ _ hx (by dsimp [pitch]; omega),Bands.doubled_read hd (by omega)]
  rw [show pitch*x.val+y.val=(pitch-1)*x.val+(x.val+y.val) by dsimp [pitch]; omega,
    geombits sx _ _ hx (by dsimp [pitch]; omega),Bands.doubled_read hs (by omega)]
  have sub : (462-x.val+y.val)%462=(y-x).val := by
    by_cases h : x=0
    · subst x; simp [Nat.mod_eq_of_lt y.val_lt]
    · let _ : NeZero x := ⟨h⟩
      rw [sub_eq_add_neg,ZMod.val_add,ZMod.val_neg_of_ne_zero,Nat.add_comm]
  rw [sub,ZMod.val_add,Nat.add_comm x.val y.val]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem narrow {p d s : ℕ} (hp : p<2^462) (i : ℕ) (hi : i<462) : digit pitch i (edges p d s)<2^462 := by
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases small : j<pitch
  · simp only [digit_bit small,edges,Nat.testBit_and,cols_bit hp hi small,
      Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) hj)),Bool.false_and]
  · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos pitch)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_size {p d s : ℕ} (hp : p<2^462) : edges p d s < 2^(pitch*462) := by
  have h : p*repeatMask pitch 462 < 2^(pitch*462) := by
    rw [repeat_pitch,fields_mul]
    apply fields_lt
    intro i _
    simpa only [Nat.mul_one] using hp.trans_le (show 2^462≤2^pitch by decide)
  exact Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt h)

end Cyclic462.Degree

namespace Cyclic462.Degree
open Finset Packed

set_option maxHeartbeats 1500000 in
theorem collapse {f : ℕ → ℕ} (hf : ∀ i<462,f i<2) :
    fields pitch 462 f % ((1 <<< (pitch-1))-1) = fields 1 462 f := by
  let m := (1 <<< (pitch-1))-1
  have h : 2^pitch ≡ 2 [MOD m] := by decide +kernel
  have c : fields pitch 462 f ≡ fields 1 462 f [MOD m] := by
    unfold fields
    apply Nat.ModEq.sum (s:=range 462)
    intro i _
    simpa only [pow_mul,one_mul] using (h.pow i).mul_left (f i)
  have small := fields_lt (d:=1) (by simpa only [pow_one] using hf)
  change fields pitch 462 f % m = fields 1 462 f % m at c
  exact c.trans (Nat.mod_eq_of_lt (small.trans_le (show 2^(1*462)≤ m by decide +kernel)))

def mark (v : ℕ) := if v.testBit 462 then 1 else 0

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem readout {f : ℕ → ℕ} (sf : ∀ i<462,f i<2^pitch) :
    ((fields pitch 462 f >>> 462) &&& repeatMask pitch 462) = fields pitch 462 (fun i => mark (f i)) := by
  rw [repeat_pitch]
  have oneSm : (1:ℕ)<2^pitch := by decide
  have mar (i : ℕ) : mark (f i) < 2^pitch := by unfold mark; split <;> decide
  apply fields_ext (by decide) (Nat.and_le_right.trans_lt (fields_lt (fun _ _ => oneSm))) (fun i _ => mar i)
  intro i hi j hj
  rw [Nat.testBit_and,fields_bit (fun _ _ => oneSm) i j hi hj]
  cases j with
  | zero =>
    simp only [Nat.add_zero,Nat.testBit_shiftRight]
    rw [Nat.add_comm,fields_bit sf i 462 hi (by decide)]
    unfold mark; cases (f i).testBit 462 <;> decide
  | succ j =>
    have b : (1:ℕ).testBit (j+1)=false := Nat.testBit_lt_two_pow ((by decide : (1:ℕ)<2^1).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
    rw [b,Bool.and_false]
    unfold mark; split <;> simp [b]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flagged {n : ℕ} (lo : 0<n) (sm : n<2^462) : mark (n+full)=1 := by
  have h : n+full ≥ 2^462 := by unfold full; have := Nat.two_pow_pos 462; omega
  have e : n+full < 2^(462+1) := by unfold full; rw [pow_succ]; omega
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
theorem bit_pair {n a b : ℕ} (small : n<2^462) (large : b<462) (lt : a<b)
    (h1 : n.testBit a=true) (h2 : n.testBit b=true) :
    0 < n &&& ((n ||| 2^462)-1) := by
  have one : 0<n := by by_contra! hn; simp [show n=0 by omega] at h1
  have high : n ||| 2^462 = 2^462+n := by
    simpa [Nat.or_comm] using (Nat.two_pow_add_eq_or_of_lt small 1).symm
  have eq : 2^462+n-1=2^462+(n-1) := by omega
  have low := survives_lower h1 h2 lt
  have box : n-1 < 2^462 := by omega
  have first : (2^462+(n-1)).testBit b=(n-1).testBit b := by
    rw [show 2^462+(n-1)=2^462 ||| (n-1) by simpa using Nat.two_pow_add_eq_or_of_lt box 1]
    simp [Nat.testBit_or,show 462≠b by omega]
  have ok : (n &&& ((n ||| 2^462)-1)).testBit b=true := by rw [high,eq,Nat.testBit_and,first,h2,low]; rfl
  by_contra! hn
  rw [Nat.eq_zero_of_le_zero hn] at ok
  simp at ok

end Cyclic462.Degree

namespace Cyclic462.Degree
open Finset Packed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem live_of_pair {p d s : ℕ} (hp : p<2^462) {x a b : V} (px : p.testBit x.val=true)
    (lt : a.val < b.val) (ha : (edges p d s).testBit (pitch*x.val+a.val)=true)
    (hb : (edges p d s).testBit (pitch*x.val+b.val)=true) : (live p d s).testBit x.val=true := by
  let e := edges p d s
  let E := fun i => digit pitch i e
  let ones := repeatMask pitch 462
  let M := fun i => E i &&& ((E i ||| 2^462)-1)
  have hd : 0<pitch := by decide
  have ne (i : ℕ) (hi : i<462) : E i<2^462 := narrow hp i hi
  have se (i : ℕ) (hi : i<462) : E i<2^pitch := (ne i hi).trans_le (by decide)
  have sm (i : ℕ) (hi : i<462) : M i<2^462 := Nat.and_le_left.trans_lt (ne i hi)
  have lsm (i : ℕ) (hi : i<462) : M i<2^pitch := (sm i hi).trans_le (by decide)
  have s2 : (2:ℕ)^462<2^pitch := by decide
  have s1 : (1:ℕ)<2^pitch := by decide
  have erep : e=fields pitch 462 E := reconstruct hd (edge_size hp)
  have rc : ones <<< 462 = fields pitch 462 (fun _ => 2^462) := by
    change repeatMask pitch 462 <<< 462 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,repeat_pitch,fields_mul]; simp
  have raised (i : ℕ) (hi : i<462) : 1 ≤ E i ||| 2^462 := by
    exact (by decide : 1 ≤ (2:ℕ)^462).trans Nat.right_le_or
  have so (i : ℕ) (hi : i<462) : (E i ||| 2^462)-1<2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.or_lt_two_pow (se i hi) s2)
  have many : e &&& ((e ||| (ones <<< 462))-ones) = fields pitch 462 M := by
    rw [erep,rc,fields_or hd se (fun _ _ => s2),show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,
      fields_sub _ _ _ _ raised,fields_and hd se so]
  have ff : full*ones=fields pitch 462 (fun _ => full) := by
    rw [show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,fields_mul]; simp
  have ss (i : ℕ) (hi : i<462) : M i+full<2^pitch := by
    have := sm i hi
    exact (Nat.add_lt_add_of_lt_of_le this (Nat.sub_le (2^462) 1)).trans_le (by decide)
  have re (z : V) (v : e.testBit (pitch*x.val+z.val)=true) : (E x.val).testBit z.val=true := by
    rw [show E x.val = digit pitch x.val e from rfl,digit_bit (z.val_lt.trans_le (by decide)),v]
  have positive : 0<M x.val := bit_pair (ne _ x.val_lt) b.val_lt lt (re _ ha) (re _ hb)
  have mf (i : ℕ) (_ : i<462) : mark (M i+full)<2 := by unfold mark; split <;> decide
  have key : (fields 1 462 (fun i => mark (M i+full))).testBit x.val=true := by
    have shape := fields_bit (d:=1) (f:=fun i => mark (M i+full))
      (fun i hi => by simpa only [pow_one] using mf i hi) x.val 0 x.val_lt (by decide)
    simpa only [one_mul,Nat.add_zero,flagged positive (sm _ x.val_lt),show (1:ℕ).testBit 0=true by decide] using shape
  let z := e &&& ((e ||| (ones <<< 462))-ones)
  let u := ((z + full*ones) >>> 462) &&& repeatMask pitch 462
  change (u % ((1 <<< (pitch-1))-1) &&& p).testBit x.val=true
  dsimp only [u,z]
  rw [many,ff,fields_add,readout ss,collapse mf,Nat.testBit_and,key,px]
  rfl

end Cyclic462.Degree

namespace Cyclic462.Degree
open Finset Packed FixedCentres Search Bits Differences

/-- Remove vertices of degree at most one from the sum-and-difference graph. -/
def prune (k p w : ℕ) :=
  let dis := pairs 3 &&& (full ^^^ (w >>> (924*k)))
  let total := full &&& (full ^^^ (w >>> (924*(k+2))))
  live (p &&& full) dis total

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem prune_ok {A : Finset V} (bad : Bad A) {T : Finset V} (sz : 3≤T.card) {rs : Rows}
    (go : Good A rs) (mem : ∀ x ∈ T,x∈A ∧ x∉seen rs) {p w k : ℕ} (bits : ∀ y∈T,p.testBit y.val=true)
    {q : V → ℕ} (rep : Bands.Rep (2*k+3) (-(k:V)) q w) (bound : ∀ j, Bound rs j (q j)) :
    ∀ x∈T,(prune k p w).testBit x.val=true := by
  let pool := p &&& full
  let d := pairs 3 &&& (full ^^^ (w >>> (924*k)))
  let s := full &&& (full ^^^ (w >>> (924*(k+2))))
  have pool_lt : pool<2^462 := Nat.and_le_right.trans_lt (by decide : full<2^462)
  have d_lt : d<2^462 := Nat.and_le_left.trans_lt (by decide : pairs 3<2^462)
  have s_lt : s<2^462 := Nat.and_le_left.trans_lt (by decide : full<2^462)
  have full_bit (x : V) : full.testBit x.val=true := (Nat.testBit_two_pow_sub_one 462 x.val).trans (decide_eq_true x.val_lt)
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
    have di : (w >>> (924*k)).testBit (y-x).val=(q 0).testBit (y-x).val := by
      rw [Nat.testBit_shiftRight,rep k (by omega) _ ((y-x).val_lt.trans_le (by decide)),neg_add_cancel,Nat.mod_eq_of_lt (y-x).val_lt]
    have su : (w >>> (924*(k+2))).testBit (y+x).val=(q 2).testBit (y+x).val := by
      have two : -(k:V)+((k+2:ℕ):V)=2 := by push_cast; abel
      rw [Nat.testBit_shiftRight,rep (k+2) (by omega) _ ((y+x).val_lt.trans_le (by decide)),two,Nat.mod_eq_of_lt (y+x).val_lt]
    rw [edge_bit pool_lt d_lt s_lt]
    simp only [d,s,Nat.testBit_and,Nat.testBit_xor,di,su,hits.1,hits.2,full_bit,pair,bp _ my,Bool.xor_false,Bool.and_self]
  have gt : 1<(T.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨a,ha,b,hb,ne⟩ := one_lt_card.mp gt
  rcases lt_or_gt_of_ne (fun e => ne (ZMod.val_injective 462 e)) with lt|gt
  · exact live_of_pair pool_lt (bp x hx) lt (edge _ ha) (edge _ hb)
  · exact live_of_pair pool_lt (bp x hx) gt (edge _ hb) (edge _ ha)

end Cyclic462.Degree

namespace Cyclic462.Quick
open Finset Search Packed FixedCentres

/-- Iterate set bits. Fail open if the finite iteration bound is reached. -/
def walk (f : ℕ → ℕ → Bool) (k : ℕ) : ℕ → ℕ → Bool
  | 0,p => enough k p
  | n+1,p =>
    if !enough k p then false else
    let rest := p &&& (p-1)
    let x := (Hashed.indices >>> (9*((p ^^^ rest)%467))) &&& 511
    f x rest || walk f k n rest

def choose (k r p : ℕ) (f : ℕ → ℕ → Bool) :=
  if r=0 then walk f k 462 p else
    let idle := p &&& (full ^^^ oddMask)
    walk (fun x q => f x (q ||| idle)) r 462 (p &&& oddMask)


end Cyclic462.Quick

namespace Cyclic462.Hashed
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
theorem index_matches {p : ℕ} (pos : 0<p) (bound : p<2^462) :
    index p<462 ∧ p ^^^ clearLow p = 1 <<< index p := by
  obtain ⟨k,i,h⟩ := odd_shift pos
  have le : 2^i≤p := by rw [h,Nat.shiftLeft_eq]; exact Nat.le_mul_of_pos_left _ (by omega)
  have hi : i<462 := by by_contra! e; exact (Nat.not_le_of_lt bound) ((Nat.pow_le_pow_right (by decide) e).trans le)
  have onlyBit := low_single h
  have ans : index p=i := by
    unfold index; rw [onlyBit,Nat.one_shiftLeft]; exact singleton_index ⟨i,hi⟩
  exact ⟨ans ▸ hi,ans.symm ▸ onlyBit⟩

end Cyclic462.Hashed

namespace Cyclic462.Quick
open Finset Packed FixedCentres

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem walk_eq (f : ℕ → ℕ → Bool) (need fuel p : ℕ) (ub : p<2^462) :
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
      have ok : clearLow p<2^462 := Nat.and_le_left.trans_lt ub
      simp only [walk,Hashed.choose,yes,Bool.not_true,Bool.false_eq_true,if_false]
      change (f i (clearLow p) || walk f (need+1) n (clearLow p)) =
        (if !(decide (i<462) && p.testBit i) then true else f (i:V).val (p ^^^ (1 <<< i)) ||
           Hashed.choose (fun x z => f x.val z) need n (p ^^^ (1 <<< i)))
      have li : decide (i<462)=true := decide_eq_true lt
      simp only [li,hit,Bool.true_and,Bool.not_true,Bool.false_eq_true,if_false,ce,rest,ih _ ok]
    · have no := Bool.eq_false_iff.mpr yes
      simp only [walk,Hashed.choose,no,Bool.not_false,if_true]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_eq (k r p : ℕ) (ub : p<2^462) (f : ℕ → ℕ → Bool) :
    choose (k+1) r p f = FixedCentres.select k r p (fun x z => f x.val z) := by
  cases r with
  | zero => change walk f (k+1) 462 p = Hashed.choose (fun x z => f x.val z) k 462 p
            exact walk_eq f k 462 p ub
  | succ r =>
    have cap : p &&& oddMask<2^462 := Nat.and_le_left.trans_lt ub
    simp only [choose,FixedCentres.select,Nat.succ_ne_zero,if_false,Nat.add_sub_cancel,walk_eq _ r _ _ cap]
end Cyclic462.Quick

namespace Cyclic462.Degree.Fast
open Finset Packed FixedCentres Search Bits Differences
def choose (k r p : ℕ) (f : ℕ → ℕ → Bool) :=
  Quick.choose k r (p &&& full) f

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_ok (k r p : ℕ) {T : Finset V} (size : T.card=k+1)
    (req : r ≤ (oddPart T).card) (bits : ∀ y ∈ T, p.testBit y.val=true) (f : ℕ → ℕ → Bool)
    (take : ∀ x ∈ T, ∀ post, (∀ y ∈ T.erase x,post.testBit y.val=true) →
      r-1 ≤ (oddPart (T.erase x)).card → f x.val post=true) : choose (k+1) r p f=true := by
  rw [choose, Quick.choose_eq k r _ (Nat.and_le_right.trans_lt (by decide : full < 2^462))]
  apply FixedCentres.select_ok k r _ size req _ _ take
  intro y hy
  rw [Nat.testBit_and,bits y hy]
  exact (Nat.testBit_two_pow_sub_one 462 y.val).trans (decide_eq_true y.val_lt)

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

end Cyclic462.Degree.Fast
namespace Cyclic462.PairScreen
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

end Cyclic462.PairScreen

/-! Every pair belonging to a genuine completion occurs in the stored directed table. -/
namespace Cyclic462.PairScreen
open Finset Packed Search FixedCentres

def support (p : ℕ) := (range 462).filter fun i => p.testBit i = true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem support_clear {p : ℕ} (pos : 0<p) (ub : p<2^462) :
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
    (fuel p : ℕ) (ub : p<2^462) (cnt : (support p).card≤fuel) (mem : x.val∈support p) :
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
      have full_bit := (Nat.testBit_two_pow_sub_one 462 y.val).trans (decide_eq_true y.val_lt)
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
    (mem : ∀x∈T,x∈A ∧ x∉seen rs) {p : ℕ} (ub : p<2^462) (bits : ∀x∈T,p.testBit x.val=true) :
    PairBits (plane rs 462 p) T := by
  intro x hx y hy ne
  have bound : (support p).card≤462 := by
    calc (support p).card ≤ (range 462).card := card_le_card (filter_subset _ _)
         _ = 462 := card_range _
  have hit := plane_bit bad go (mem x hx).1 (mem x hx).2 (mem y hy).1 (mem y hy).2 ne 462 p ub bound
    (mem_filter.mpr ⟨mem_range.mpr x.val_lt,bits x hx⟩)
  simp only [read,Nat.testBit_and,Nat.testBit_shiftRight,hit,Bool.true_and]
  exact (Nat.testBit_two_pow_sub_one 462 y.val).trans (decide_eq_true y.val_lt)

end Cyclic462.PairScreen

/-! Completeness of the two filtered choices before the three-mark degree test. -/
namespace Cyclic462.PairScreen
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

end Cyclic462.PairScreen

namespace Cyclic462.BothWays
open Packed FixedCentres Search

abbrev plane := PairScreen.plane

def column (g x : ℕ) := ((g >>> x) &&& Degree.repeatMask 1024 462) % ((1 <<< 1023)-1)
def read (g x : ℕ) := (g >>> (1024*x)) &&& full &&& column g x

end Cyclic462.BothWays

/-! Extraction of the transposed relation from a single packed directed table. -/
namespace Cyclic462.BothWays
open Finset Degree Packed Search

set_option maxRecDepth 8192 in
theorem column_bit (g x : ℕ) (y : V) : (column g x).testBit y.val=g.testBit (1024*y.val+x) := by
  let f := fun i => if g.testBit (pitch*i+x) then 1 else 0
  have small (i : ℕ) : f i<2 := by dsimp [f]; split <;> decide
  have big (i : ℕ) (_ : i<462) : f i<2^pitch := (small i).trans_le (by decide)
  have one : (1:ℕ)<2^pitch := by decide
  let ones := repeatMask pitch 462
  have rep : (g >>> x) &&& ones=fields pitch 462 f := by
    apply fields_ext (by decide) (Nat.and_le_right.trans_lt (show ones<2^(pitch*462) by rw [show ones=fields pitch 462 (fun _ => 1) from repeat_pitch]; exact fields_lt (fun _ _ => one))) big
    intro i hi j hj
    rw [Nat.testBit_and,show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,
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
    (mem : ∀x∈T,x∈A ∧ x∉seen rs) {p : ℕ} (ub : p<2^462) (bits : ∀x∈T,p.testBit x.val=true) :
    PairBits (plane rs 462 p) T := by
  have g := PairScreen.initial bad go mem ub bits
  intro x hx y hy ne
  have h1 := g x hx y hy ne
  have h2 := g y hy x hx ne.symm
  simp only [PairScreen.read,Nat.testBit_and,Nat.testBit_shiftRight,Bool.and_eq_true] at h2
  change ((PairScreen.read (plane rs 462 p) x.val) &&& column (plane rs 462 p) x.val).testBit y.val=true
  rw [Nat.testBit_and,column_bit]
  have forward : (PairScreen.read (plane rs 462 p) x.val).testBit y.val=true := h1
  rw [forward,h2.1]; rfl

end Cyclic462.BothWays

namespace Cyclic462.PackedFifth
open Packed FixedCentres Search

open BothWays (plane read)
def extra (m : ℕ) (x : V) := Bands.pack (fun j => Bits.rot m (j*x).val) 7 (-2)

end Cyclic462.PackedFifth

namespace Cyclic462.PackedFifth
open Finset Search FixedCentres Packed Bits Differences
open BothWays (plane read PairBits initial)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem join_bound {rs : Rows} {j : V} {q m : ℕ} {x : V} (hq : Bound rs j q)
    (hx : (x,m) ∈ rs) (hm : m<2^462) : Bound rs j (q ||| rot m (j*x).val) := by
  refine ⟨Nat.or_lt_two_pow hq.1 (rot_lt m hm _),?_⟩
  intro z hit
  rw [Nat.testBit_or,Bool.or_eq_true] at hit
  rcases hit with left|right
  · exact hq.2 z left
  · exact ⟨(x,m),hx,by simpa only [testBit_rot _ hm] using right⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem join_rep {n : ℕ} {b x : V} {q : V→ℕ} {w m : ℕ}
    (h : Bands.Rep n b q w) (hm : m<2^462) :
    Bands.Rep n b (fun j => q j ||| rot m (j*x).val)
      (w ||| Bands.pack (fun j => rot m (j*x).val) n b) := by
  intro i hi t ht
  simp only [Nat.testBit_or,h i hi t ht,
    Bands.pack_rep (fun j => rot m (j*x).val) (fun _ => rot_lt _ hm _) n b i hi t ht]

end Cyclic462.PackedFifth

namespace Cyclic462.CachedEdges
open Packed FixedCentres Search

open BothWays (plane read)
def allow (w j : ℕ) := full &&& (full ^^^ (w >>> (924*j)))
def many (p e : ℕ) :=
  let ones := Degree.repeatMask 1024 462
  let z := e &&& ((e ||| (ones <<< 462))-ones)
  ((((z+full*ones) >>> 462) &&& ones) % ((1 <<< 1023)-1)) &&& p

def three (base back ahead x r p v : ℕ) :=
  let e := (p*Degree.repeatMask 1024 462) &&& base &&& (back >>> (462-x)) &&& (ahead >>> x)
  let live := many p e
  if !cap 3 r live then false else Degree.Fast.choose 3 r live fun y post =>
    let f := Bands.nextPool post v y 1
    cap 2 (r-1) f && Degree.Fast.run 2 (r-1) f (Bands.shifted v y 3)

end Cyclic462.CachedEdges

namespace Cyclic462.CachedEdges
open Finset Packed Degree

/- Two true entries in a packed row suffice for the degree test, regardless of
the method used to produce the packed adjacency matrix. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem many_of_pair {p e : ℕ} (size : e<2^(pitch*462))
    (skinny : ∀ i, i<462 → digit pitch i e < 2^462)
    {x a b : V} (px : p.testBit x.val=true) (lt : a.val < b.val)
    (ha : e.testBit (pitch*x.val+a.val)=true)
    (hb : e.testBit (pitch*x.val+b.val)=true) : (many p e).testBit x.val=true := by
  let E := fun i => digit pitch i e
  let ones := repeatMask pitch 462
  let M := fun i => E i &&& ((E i ||| 2^462)-1)
  have hd : 0<pitch := by decide
  have ne (i : ℕ) (hi : i<462) : E i<2^462 := skinny i hi
  have se (i : ℕ) (hi : i<462) : E i<2^pitch := (ne i hi).trans_le (by decide)
  have sm (i : ℕ) (hi : i<462) : M i<2^462 := Nat.and_le_left.trans_lt (ne i hi)
  have lsm (i : ℕ) (hi : i<462) : M i<2^pitch := (sm i hi).trans_le (by decide)
  have s2 : (2:ℕ)^462<2^pitch := by decide
  have s1 : (1:ℕ)<2^pitch := by decide
  have erep : e=fields pitch 462 E := reconstruct hd size
  have rc : ones <<< 462 = fields pitch 462 (fun _ => 2^462) := by
    change repeatMask pitch 462 <<< 462 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,repeat_pitch,fields_mul]; simp
  have raised (i : ℕ) (hi : i<462) : 1 ≤ E i ||| 2^462 := by
    exact (by decide : 1 ≤ (2:ℕ)^462).trans Nat.right_le_or
  have so (i : ℕ) (hi : i<462) : (E i ||| 2^462)-1<2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.or_lt_two_pow (se i hi) s2)
  have many : e &&& ((e ||| (ones <<< 462))-ones) = fields pitch 462 M := by
    rw [erep,rc,fields_or hd se (fun _ _ => s2),show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,
      fields_sub _ _ _ _ raised,fields_and hd se so]
  have ff : full*ones=fields pitch 462 (fun _ => full) := by
    rw [show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,fields_mul]; simp
  have ss (i : ℕ) (hi : i<462) : M i+full<2^pitch := by
    have := sm i hi
    exact (Nat.add_lt_add_of_lt_of_le this (Nat.sub_le (2^462) 1)).trans_le (by decide)
  have re (z : V) (v : e.testBit (pitch*x.val+z.val)=true) : (E x.val).testBit z.val=true := by
    rw [show E x.val = digit pitch x.val e from rfl,digit_bit (z.val_lt.trans_le (by decide)),v]
  have positive : 0<M x.val := bit_pair (ne _ x.val_lt) b.val_lt lt (re _ ha) (re _ hb)
  have mf (i : ℕ) (_ : i<462) : mark (M i+full)<2 := by unfold mark; split <;> decide
  have key : (fields 1 462 (fun i => mark (M i+full))).testBit x.val=true := by
    have shape := fields_bit (d:=1) (f:=fun i => mark (M i+full))
      (fun i hi => by simpa only [pow_one] using mf i hi) x.val 0 x.val_lt (by decide)
    simpa only [one_mul,Nat.add_zero,flagged positive (sm _ x.val_lt),show (1:ℕ).testBit 0=true by decide] using shape
  let z := e &&& ((e ||| (ones <<< 462))-ones)
  let u := ((z + full*ones) >>> 462) &&& repeatMask pitch 462
  change (u % ((1 <<< (pitch-1))-1) &&& p).testBit x.val=true
  dsimp only [u,z]
  rw [many,ff,fields_add,readout ss,collapse mf,Nat.testBit_and,key,px]
  rfl


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem double_edge_bit {d s : ℕ} (hd : d<2^462) (hs : s<2^462)
    (x : V) (k : ℕ) (hk : k<924) :
    (Bands.doubleLow (edges full d s)).testBit (pitch*x.val+k) =
      (d.testBit ((k:V)-x).val && s.testBit ((k:V)+x).val) := by
  let e := edges full d s
  let E := fun i => digit pitch i e
  have nf (i : ℕ) (hi : i<462) : E i<2^462 := narrow (by decide : full<2^462) i hi
  have sf (i : ℕ) (hi : i<462) : E i<2^pitch := (nf i hi).trans_le (by decide)
  have xt (i : ℕ) (hi : i<462) : 2^462*E i < 2^pitch := by
    exact (Nat.mul_lt_mul_of_pos_left (nf i hi) (by decide)).trans_le (by decide)
  have sz (i : ℕ) (hi : i<462) : Bands.doubleLow (E i)<2^pitch := by
    apply Nat.or_lt_two_pow (sf i hi)
    simpa only [Nat.shiftLeft_eq,Nat.mul_comm] using xt i hi
  have decomp : e=fields pitch 462 E := reconstruct (by decide) (edge_size (by decide : full<2^462))
  have dup : Bands.doubleLow e=fields pitch 462 (fun i => Bands.doubleLow (E i)) := by
    rw [Bands.doubleLow,decomp,Nat.shiftLeft_eq,Nat.mul_comm,fields_mul,
      fields_or (by decide) sf xt]
    apply congrArg (fields pitch 462); funext i
    simp only [Bands.doubleLow,Nat.shiftLeft_eq,Nat.mul_comm]
  change (Bands.doubleLow e).testBit (pitch*x.val+k)=_
  rw [dup,fields_bit sz _ _ x.val_lt (hk.trans (by decide)),Bands.doubled_read (nf x.val x.val_lt) hk]
  have val : (k:V).val=k%462 := ZMod.val_natCast _ _
  change (digit pitch x.val e).testBit (k%462)=_
  rw [←val,digit_bit ((k:V).val_lt.trans_le (by decide))]
  change (edges full d s).testBit (pitch*x.val+(k:V).val)=_
  rw [edge_bit (by decide) hd hs]
  simp only [full,Nat.testBit_two_pow_sub_one,(k:V).val_lt,decide_true,Bool.true_and]

end Cyclic462.CachedEdges

/-! Reading a cached pair row after adjoining the sixth mark. -/
namespace Cyclic462.CachedEdges
open Finset Packed Degree Search Bits Differences FixedCentres

def baseWord (w g : ℕ) := edges full (pairs 3 &&& allow w 2) (allow w 4) &&& g
def backWord (w : ℕ) := Bands.doubleLow (edges full (allow w 1) (allow w 3))
def aheadWord (w : ℕ) := Bands.doubleLow (edges full (allow w 3) (allow w 5))
def edgeWord (p w g x : ℕ) :=
  (p*repeatMask pitch 462) &&& baseWord w g &&& (backWord w >>> (462-x)) &&& (aheadWord w >>> x)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allow_small (w i : ℕ) : allow w i<2^462 := Nat.and_le_left.trans_lt (by decide : full<2^462)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem allow_bit {q : V→ℕ} {w : ℕ} (rep : Bands.Rep 7 (-2) q w)
    {i : ℕ} (hi : i<7) (z : V) :
    (allow w i).testBit z.val = ! (q (-2+(i:V))).testBit z.val := by
  have fullpos : full.testBit z.val=true := (Nat.testBit_two_pow_sub_one 462 z.val).trans (decide_eq_true z.val_lt)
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
    (ub : ∀ j, q j<2^462) (hp : p<2^462) {x y z : V} (pz : p.testBit z.val=true)
    (gg : g.testBit (pitch*y.val+z.val)=true) (pair : (pairs 3).testBit (z-y).val=true)
    (diff : (FixedCentres.add x (q (-1)) (q 0) (q 1)).testBit (z-y).val=false)
    (sum : (FixedCentres.add x (q 1) (q 2) (q 3)).testBit (z+y).val=false) :
    (edgeWord p w g x.val).testBit (pitch*y.val+z.val)=true := by
  have F (v : V) : full.testBit v.val=true := (Nat.testBit_two_pow_sub_one 462 v.val).trans (decide_eq_true v.val_lt)
  have h1 : ((462-x.val+z.val : ℕ):V)=z-x := by
    push_cast [Nat.cast_sub x.val_lt.le]; rw [ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]
    change (0:V)-x+z=z-x; abel
  have h2 : ((x.val+z.val:ℕ):V)=x+z := by push_cast; simp
  have hu : 462-x.val+z.val<924 := by have := z.val_lt; omega
  have hv : x.val+z.val<924 := by have := x.val_lt; have := z.val_lt; omega
  simp only [FixedCentres.add,Nat.testBit_or,testBit_rot _ (ub _),sub_neg_eq_add,Bool.or_eq_false_iff] at diff sum
  simp only [edgeWord,baseWord,Nat.testBit_and,cols_bit hp y.val_lt (z.val_lt.trans_le (by decide)),pz,
    Nat.testBit_shiftRight,backWord,aheadWord,
    show 462-x.val+(pitch*y.val+z.val)=pitch*y.val+(462-x.val+z.val) by omega,
    show x.val+(pitch*y.val+z.val)=pitch*y.val+(x.val+z.val) by omega,
    edge_bit (by decide : full<2^462) (Nat.and_le_right.trans_lt (allow_small w 2)) (allow_small w 4), F,
    double_edge_bit (allow_small w 1) (allow_small w 3) y _ hu,
    double_edge_bit (allow_small w 3) (allow_small w 5) y _ hv,
    h1,h2,gg,pair,allow_bit rep (by decide : 1<7),allow_bit rep (by decide : 2<7),
    allow_bit rep (by decide : 3<7),allow_bit rep (by decide : 4<7),allow_bit rep (by decide : 5<7)]
  change _ = true
  norm_num only at *
  simp only [show z-x-y=(z-y)-x by abel,show z-x+y=(z+y)-x by abel,show x+z-y=(z-y)+x by abel,show x+z+y=(z+y)+x by abel,
    diff.1.1,diff.1.2,diff.2,sum.1.1,sum.1.2,sum.2,Bool.not_false,Bool.true_and,
    Bool.and_true,Nat.testBit_and,pair] <;> decide

end Cyclic462.CachedEdges

/-! The three remaining marks have two neighbours in every cached row. -/
namespace Cyclic462.CachedEdges
open Finset Packed Degree Search Bits Differences FixedCentres

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edge_shape {p : ℕ} (hp : p<2^462) (w g x : ℕ) :
    edgeWord p w g x < 2^(pitch*462) ∧
      ∀ i, i<462 → digit pitch i (edgeWord p w g x)<2^462 := by
  have high : p*repeatMask pitch 462 < 2^(pitch*462) := by
    rw [repeat_pitch,fields_mul]
    exact fields_lt (fun _ _ => by simpa only [Nat.mul_one] using hp.trans_le (show 2^462≤2^pitch by decide))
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
    {g w p : ℕ} (pairsT : BothWays.PairBits g T) (hp : p<2^462) (bits : ∀y∈T,p.testBit y.val=true)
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
  rcases lt_or_gt_of_ne (fun e => ne (ZMod.val_injective 462 e)) with lt|gt
  · exact many_of_pair high skinny (bits y hy) lt (edge y hy a ma ay) (edge y hy b mb by')
  · exact many_of_pair high skinny (bits y hy) gt (edge y hy b mb by') (edge y hy a ma ay)

end Cyclic462.CachedEdges

namespace Cyclic462.MatrixSearch
open Finset Packed Degree Search Bits Differences FixedCentres CachedEdges

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem three_ok {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀ y∈T,y∈A ∧ y∉seen rs) (size : T.card=3)
    {base back ahead x r p w : ℕ} (quota : r≤(oddPart T).card)
    (bs : ∀y∈T,(many p ((p*repeatMask 1024 462) &&& base &&& (back >>> (462-x)) &&& (ahead >>> x))).testBit y.val=true)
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

end Cyclic462.MatrixSearch

namespace Cyclic462.SymmetricRows
open Packed FixedCentres Search

def symmetric (g : ℕ) : ℕ → ℕ → ℕ
  | 0,_ => 0
  | k+1,p =>
    if p=0 then 0 else
      let x := Hashed.index p
      (BothWays.read g x <<< (1024*x)) ||| symmetric g k (clearLow p)
def make (rs : Rows) (p : ℕ) := symmetric (BothWays.plane rs 462 p) 462 p

end Cyclic462.SymmetricRows

/-! Collect the intersection of the two directed rows once per four-mark prefix. -/
namespace Cyclic462.SymmetricRows
open Finset Search Packed

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem store_bit {g : ℕ} {T : Finset V} (pairs : BothWays.PairBits g T)
    {x y : V} (hx : x∈T) (hy : y∈T) (ne : y≠x) (k p : ℕ) (ub : p<2^462)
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
    (mem : ∀x∈T,x∈A ∧ x∉seen rs) {p : ℕ} (ub : p<2^462) (bits : ∀x∈T,p.testBit x.val=true) :
    PairScreen.PairBits (make rs p) T ∧ BothWays.PairBits (make rs p) T := by
  have pg := BothWays.initial bad go mem ub bits
  have cnt : (PairScreen.support p).card≤462 := (card_le_card (filter_subset _ _)).trans_eq (card_range _)
  have raw {x y : V} (hx : x∈T) (hy : y∈T) (ne : y≠x) :
      (make rs p).testBit (1024*x.val+y.val)=true :=
    store_bit pg hx hy ne 462 p ub cnt (mem_filter.mpr ⟨mem_range.mpr x.val_lt,bits x hx⟩)
  have F (y : V) : full.testBit y.val=true := (Nat.testBit_two_pow_sub_one 462 y.val).trans (decide_eq_true y.val_lt)
  constructor
  · intro x hx y hy ne
    simp only [PairScreen.read,Nat.testBit_and,Nat.testBit_shiftRight,raw hx hy ne,F,Bool.and_self]
  · intro x hx y hy ne
    simp only [BothWays.read,Nat.testBit_and,Nat.testBit_shiftRight,BothWays.column_bit,raw hx hy ne,raw hy hx ne.symm,F,Bool.and_self]

end Cyclic462.SymmetricRows

namespace Cyclic462.PackedChoice
open Packed FixedCentres Search

abbrev make := SymmetricRows.make
abbrev read := PairScreen.read
abbrev allow := CachedEdges.allow
abbrev three := CachedEdges.three

def ones := Degree.repeatMask 1024 462
def orderedRows :=
  ((full ^^^ oddMask)*ones) ||| ((full*ones) ^^^ (2*Degree.repeatMask 1025 462 - ones))
def clearRows (e : ℕ) := e &&& ((e ||| (ones <<< 462))-ones)
def marked (e : ℕ) := ((((e+full*ones) >>> 462) &&& ones) % ((1 <<< 1023)-1))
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
end Cyclic462.PackedChoice

/-! Bit layout of the remaining rows after choosing the least remaining odd mark. -/
namespace Cyclic462.PackedChoice
open Finset Packed Degree Search FixedCentres
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fullRow (i j : V) (m : ℕ) (h : m<2^462) :
    (m*ones).testBit (pitch*i.val+j.val) = m.testBit j.val :=
  cols_bit h i.val_lt (j.val_lt.trans_le (by decide))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem lower_rep : 2*repeatMask 1025 462 - ones = fields pitch 462 (fun i => 2^(i+1)-1) := by
  have diagonal : repeatMask 1025 462=fields pitch 462 (fun i => 2^i) := by
    change repeatMask (pitch+1) 462=_
    rw [repeat_plus]; unfold fields
    apply sum_congr rfl
    intro i _
    rw [Nat.one_mul,Nat.add_mul,Nat.one_mul,pow_add,Nat.mul_comm]
  rw [diagonal,fields_mul,show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,
    fields_sub _ _ _ _ (fun i _ => by have := Nat.two_pow_pos i; omega)]
  apply congrArg (fields pitch 462); funext i; rw [pow_succ,Nat.mul_comm]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem ordered_bit {i j : V} (later : j.val%2=1 → i.val<j.val) :
    orderedRows.testBit (pitch*i.val+j.val)=true := by
  have small (k : ℕ) (hk : k<462) : 2^(k+1)-1 < 2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.pow_lt_pow_right (by decide) (show k+1<pitch by unfold pitch; omega))
  have fullV : full.testBit j.val=true := (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true j.val_lt)
  have ev : full ^^^ oddMask < 2^462 := Nat.xor_lt_two_pow (by decide) (by decide)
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
theorem tail_bit {p w g : ℕ} {q : V→ℕ} (rep : Bands.Rep 7 (-2) q w) (hp : p<2^462)
   {x y : V} (py : p.testBit y.val=true) (gp : g.testBit (pitch*x.val+y.val)=true)
   (later : y.val%2=1 → x.val<y.val) (neigh : (pairs 3).testBit (y-x).val=true)
   (diff : (q 0).testBit (y-x).val=false) (total : (q 2).testBit (y+x).val=false) :
   (rowDegreeMask p w g).testBit (pitch*x.val+y.val)=true := by
  have F : full.testBit y.val=true := (Nat.testBit_two_pow_sub_one _ _).trans (decide_eq_true y.val_lt)
  simp only [rowDegreeMask,CachedEdges.baseWord,Nat.testBit_and,fullRow x y _ hp,py,
    edge_bit (by decide : full<2^462) (Nat.and_le_right.trans_lt (CachedEdges.allow_small w 2)) (CachedEdges.allow_small w 4),F,
    CachedEdges.allow_bit rep (by decide : 2<7),CachedEdges.allow_bit rep (by decide : 4<7),gp,ordered_bit later,neigh]
  norm_num only
  simp [diff,total]

end Cyclic462.PackedChoice

/-! Removing one or two set bits independently in each packed row. -/
namespace Cyclic462.PackedChoice
open Finset Packed Degree

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem clear_scalar {m : ℕ} (hm : m<2^462) : m &&& ((m ||| 2^462)-1) = clearLow m := by
  by_cases h : m=0
  · simp [h,clearLow]
  have step : m ||| 2^462 = 2^462+m := by simpa [Nat.or_comm] using (Nat.two_pow_add_eq_or_of_lt hm 1).symm
  have pos := Nat.pos_of_ne_zero h
  have pred : 2^462+m-1=2^462+(m-1) := by omega
  have small : m-1<2^462 := by omega
  rw [step,pred,show 2^462+(m-1)=2^462 ||| (m-1) by simpa using Nat.two_pow_add_eq_or_of_lt small 1]
  apply Nat.eq_of_testBit_eq; intro j
  simp only [clearLow,Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow]
  by_cases cmp : 462=j
  · subst j; rw [Nat.testBit_lt_two_pow hm]; rfl
  · simp [cmp]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem cleared {f : ℕ→ℕ} (nf : ∀i,i<462 → f i<2^462) :
    clearRows (fields pitch 462 f) = fields pitch 462 (fun i => clearLow (f i)) := by
  have hd : 0<pitch := by decide
  have se (i : ℕ) (hi : i<462) : f i<2^pitch := (nf i hi).trans_le (by decide)
  have s2 : (2:ℕ)^462<2^pitch := by decide
  have rc : ones <<< 462 = fields pitch 462 (fun _ => 2^462) := by
    change repeatMask pitch 462 <<< 462 = _
    rw [Nat.shiftLeft_eq,Nat.mul_comm,repeat_pitch,fields_mul]; simp
  have raised (i : ℕ) (_ : i<462) : 1 ≤ f i ||| 2^462 := (by decide : 1 ≤ (2:ℕ)^462).trans Nat.right_le_or
  have so (i : ℕ) (hi : i<462) : (f i ||| 2^462)-1<2^pitch :=
    (Nat.sub_le _ _).trans_lt (Nat.or_lt_two_pow (se i hi) s2)
  rw [clearRows,rc,fields_or hd se (fun _ _ => s2),show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,
    fields_sub _ _ _ _ raised,fields_and hd se so]
  unfold fields
  exact sum_congr rfl (fun i hi => by dsimp only; rw [clear_scalar (nf i (mem_range.mp hi))])

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mark_pos {f : ℕ→ℕ} (nf : ∀i,i<462 → f i<2^462)
    (x : V) (pos : 0<f x.val) : (marked (fields pitch 462 f)).testBit x.val=true := by
  have ff : full*ones=fields pitch 462 (fun _ => full) := by
    rw [show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,fields_mul]; simp
  have ss (i : ℕ) (hi : i<462) : f i+full<2^pitch :=
    (Nat.add_lt_add_of_lt_of_le (nf i hi) (Nat.sub_le (2^462) 1)).trans_le (by decide)
  have mf (i : ℕ) (_ : i<462) : mark (f i+full)<2 := by unfold mark; split <;> decide
  unfold marked; rw [ff,fields_add]; change (((fields pitch 462 (fun i => f i+full) >>> 462) &&& repeatMask pitch 462) % ((1 <<< (pitch-1))-1)).testBit x.val=true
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
theorem three_marks {f : ℕ→ℕ} (nf : ∀i,i<462 → f i<2^462) {x : V}
    (three : 3≤(PairScreen.support (f x.val)).card) :
    (marked (clearRows (clearRows (fields pitch 462 f)))).testBit x.val=true := by
  have lim (i : ℕ) (hi : i<462) : clearLow (f i)<2^462 := Nat.and_le_left.trans_lt (nf i hi)
  rw [cleared nf,cleared lim]
  apply mark_pos (fun i hi => Nat.and_le_left.trans_lt (lim i hi))
  let m := f x.val
  have pos : 0 < m := support_pos (by omega : 0<(PairScreen.support (f x.val)).card)
  have drop {p : ℕ} (pp : 0<p) (ub : p<2^462) : (PairScreen.support (clearLow p)).card=(PairScreen.support p).card-1 := by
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

end Cyclic462.PackedChoice

namespace Cyclic462.PackedChoice
open Finset Packed Degree Search FixedCentres

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem layout {p : ℕ} (hp : p<2^462) (w g : ℕ) :
    rowDegreeMask p w g=fields pitch 462 (fun i => digit pitch i (rowDegreeMask p w g)) ∧
      ∀i,i<462 → digit pitch i (rowDegreeMask p w g)<2^462 := by
  have hi : p*ones<2^(pitch*462) := by
    change p*repeatMask pitch 462<_
    rw [repeat_pitch,fields_mul]
    exact fields_lt (fun _ _ => by simpa only [Nat.mul_one] using hp.trans_le (show 2^462≤2^pitch by decide))
  refine ⟨reconstruct (by decide) (Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt hi)),?_⟩
  intro i li
  apply Nat.lt_pow_two_of_testBit
  intro j hj
  by_cases small : j<pitch
  · change (digit pitch i (p*repeatMask pitch 462 &&& _ &&& _)).testBit j=false
    simp only [digit_bit small,Nat.testBit_and,cols_bit hp li small,Nat.testBit_lt_two_pow (hp.trans_le (Nat.pow_le_pow_right (by decide) hj)),Bool.false_and]
  · exact Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos pitch)).trans_le (Nat.pow_le_pow_right (by decide) (by omega)))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem choose_root {e : ℕ} {f : ℕ→ℕ} (shape : e=fields pitch 462 f) (nf : ∀i,i<462 → f i<2^462)
    {T : Finset V} (size : 3≤T.card) {r p : ℕ} {x : V} (px : p.testBit x.val=true)
    (odd : x.val%2=1) (quota : r-1≤(oddPart T).card)
    (edge : ∀y∈T,e.testBit (pitch*x.val+y.val)=true) :
    (if 1<r then (p &&& oddMask &&& marked (clearRows (clearRows e))) &&& marked (e &&& (oddMask*ones))
       else p &&& oddMask &&& marked (clearRows (clearRows e))).testBit x.val=true := by
  have lim (i : ℕ) (hi : i<462) := (nf i hi).trans_le (show 2^462≤2^pitch by decide)
  have F (y : V) (hy : y∈T) : (f x.val).testBit y.val=true := by
    simpa only [shape,fields_bit lim _ _ x.val_lt (y.val_lt.trans_le (by decide))] using edge y hy
  have sub : T.image ZMod.val ⊆ PairScreen.support (f x.val) := by
    intro n hn
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hn
    exact mem_filter.mpr ⟨mem_range.mpr y.val_lt,F y hy⟩
  have c : 3≤(PairScreen.support (f x.val)).card := by
    have := card_le_card sub
    rw [card_image_of_injective _ (ZMod.val_injective 462)] at this; omega
  have root := three_marks nf c
  have b : (p &&& oddMask &&& marked (clearRows (clearRows e))).testBit x.val=true := by
    simp only [shape,Nat.testBit_and,px,odd_bit,odd,decide_true,root,Bool.and_self]
  split
  · rename_i manyOdd
    obtain ⟨y,hy⟩ := card_pos.mp (by omega : 0<(oddPart T).card)
    obtain ⟨m,yo⟩ := mem_filter.mp hy
    have form : oddMask*ones=fields pitch 462 (fun _ => oddMask) := by
      rw [show ones=fields pitch 462 (fun _ => 1) from repeat_pitch,fields_mul]; simp
    have sf (i : ℕ) (hi : i<462) : f i &&& oddMask < 2^462 := Nat.and_le_left.trans_lt (nf i hi)
    have pos : 0 < f x.val &&& oddMask := by
      have bit : (f x.val &&& oddMask).testBit y.val=true := by simp only [Nat.testBit_and,F y m,odd_bit,yo,decide_true,Bool.and_self]
      by_contra! z
      simpa [show f x.val &&& oddMask=0 by omega] using bit
    rw [Nat.testBit_and,b,shape,form,fields_and (by decide) lim (fun _ _ => by decide : ∀ i<462, oddMask<2^pitch),mark_pos sf x pos]
    rfl
  · exact b

end Cyclic462.PackedChoice

/-! A four-mark completion contains a least remaining odd residue. Its ordered
row contains all three other residues and every remaining odd mark. -/
namespace Cyclic462.PackedChoice
open Finset Packed Degree Search FixedCentres CachedEdges

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem four_ok {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀y∈T,y∈A ∧ y∉seen rs) (size : T.card=4) {g a r p w : ℕ}
    (pairsT : BothWays.PairBits g T) (need : 0<r) (quota : r≤(oddPart T).card)
    (hp : p<2^462) (bits : ∀y∈T,p.testBit y.val=true)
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
      (fun eq => ne (ZMod.val_injective 462 eq.symm))
    obtain ⟨pa,di,su⟩ := pair_misses bad go (mem x hx).1 (mem x hx).2 (mem y m).1 (mem y m).2 ne bd
    exact tail_bit rep hp (bits y m) adj.1.1 later pa di su
  have bs (y : V) (hy : y∈T.erase x) : row.testBit y.val=true := by
    simp only [row,Nat.testBit_and,Nat.testBit_shiftRight,show 1024=pitch from rfl,edge y hy,Bool.true_and]
    exact (Nat.testBit_two_pow_sub_one 462 y.val).trans (decide_eq_true y.val_lt)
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
    (show row<2^462 from Nat.and_le_right.trans_lt (by decide : full<2^462)) bs bd rep
  obtain ⟨out,q',go',ms,_,bd',rp⟩ := PairScreen.layer bad go mem hx bs 2 w bd rep
  have rr : Bands.Rep 5 (-1) q' (Bands.shifted w x.val 5) := by convert rp using 1 <;> decide
  exact MatrixSearch.three_ok bad go' ms sr (base:=baseWord w g) (back:=backWord w) (ahead:=aheadWord w)
    (x:=x.val) req keep bd' rr

end Cyclic462.PackedChoice

namespace Cyclic462.PackedChoice
open Finset Search Packed FixedCentres Bits Differences
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem start_ok {A : Finset V} (bad : Bad A) {T : Finset V} {rs : Rows}
    (go : Good A rs) (mem : ∀y∈T,y∈A ∧ y∉seen rs) (size : T.card=5) {r p : ℕ}
    (one : 1<r) (ub : p<2^462) (quota : r≤(oddPart T).card) (bits : ∀y∈T,p.testBit y.val=true) :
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
  have boundF : f<2^462 := Nat.and_le_right.trans_lt (Nat.and_le_right.trans_lt (by decide : full<2^462))
  have term := four_ok bad go' ms sr (a:=x.val) keep (by omega : 0<r-1) hreq boundF vf bd rr
  simp only [ZMod.natCast_zmod_val,freshEq]
  change (cap 4 (r-1) f && four g x.val (r-1) f (Bands.shifted w x.val 7 ||| extra m x))=true
  rw [cap_ok sr.ge hreq vf,term]; rfl


end Cyclic462.PackedChoice
end

section
/-! A six-mark completion can be searched from the least remaining odd residue. -/
namespace Cyclic462.Board
open Finset Search Bits Differences Packed FixedCentres

def core (g t : V) : Finset V := insert t (insert g {0})
def adjacent (e : ℕ) : List V → ℕ
  | [] => full
  | a::ls => rot e a.val &&& adjacent e ls

def mask (q e : ℕ) (rs : Rows) := q &&& adjacent e (keys rs) &&& (full ^^^ forbidden rs)
def ordered (x : V) := (full ^^^ oddMask) ||| (full <<< (x.val+1))

def board (g t : V) (n q e : ℕ) (x : V) : Bool := Id.run do
  if x.val%2≠1 then return false
  let some fi := advance [] 0 | return false
  let some se := advance fi g | return false
  let some th := advance se t | return false
  let p := mask q e th
  if !p.testBit x.val then return false
  let some fo := advance th x | return false
  let left := p &&& ordered x &&& mask q e fo
  if !cap 5 (n-1) left then return false
  return PackedChoice.start 5 (n-1) left fo

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem mask_ok {A : Finset V} (bad : Bad A) {e q : ℕ}
    (ur : ∀ a∈A, ∀ y∈A, y≠a → (rot e a.val).testBit y.val=true)
    (ar : ∀ y∈A,q.testBit y.val=true) {rs : Rows} (good : Good A rs)
    {y : V} (hy : y∈A) (outside : y∉seen rs) : (mask q e rs).testBit y.val=true := by
  have adj (L : List V) (mem : ∀a∈L,a∈A ∧ a≠y) : (adjacent e L).testBit y.val=true := by
    induction L with
    | nil => exact (Nat.testBit_two_pow_sub_one 462 y.val).trans (decide_eq_true y.val_lt)
    | cons a L ih =>
      obtain ⟨ha,ne⟩ := mem a (List.mem_cons_self ..)
      simp only [adjacent,Nat.testBit_and,ur a ha y hy ne.symm,
        ih (fun v hv => mem v (List.mem_cons_of_mem _ hv)),Bool.true_and]
  have mem : ∀ a ∈ keys rs, a∈A ∧ a≠y := fun a ha =>
    ⟨good.subset (List.mem_toFinset.mpr ha),fun eq => outside (eq ▸ List.mem_toFinset.mpr ha)⟩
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
    have small : y.val-(x.val+1)<462 := by have := y.val_lt; omega
    simp [he,show x.val+1≤y.val by omega,small]
  · simp [he]


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem from_bad {A : Finset V} (bad : Bad A) {g t : V} (gn : g≠0) (tn : t≠0) (tg : t≠g)
    (hg : g∈A) (ht : t∈A) {n q e : ℕ} (need : 3≤n)
    (odds : n≤(oddPart (A \ core g t)).card) (small : q<2^462)
    (ur : ∀ a∈A, ∀ y∈A, y≠a → (rot e a.val).testBit y.val=true)
    (allow : ∀ y∈A,q.testBit y.val=true) : ∃ x, board g t n q e x=true := by
  have empty : Good A [] := ⟨by simp [keys],by simp [seen,keys],by simp⟩
  obtain ⟨fi,ef,gf,sf⟩ := advance_ok bad.2.2.2.2 empty bad.2.1 (by simp [seen,keys])
  obtain ⟨se,es,gs,ss⟩ := advance_ok bad.2.2.2.2 gf hg (by rw [sf]; simpa [seen,keys] using gn)
  have outside : t∉seen se := by rw [ss,sf]; simpa [seen,keys] using And.intro tg tn
  obtain ⟨th,et,gt,st⟩ := advance_ok bad.2.2.2.2 gs ht outside
  have co : seen th=core g t := by rw [st,ss,sf]; rfl
  let T := A \ seen th
  have sz : T.card=6 := by
    rw [card_sdiff_of_subset gt.subset,bad.1,st,ss,sf]
    simp [seen,keys,tg,tn,gn]
  have ot : n≤(oddPart T).card := by simpa only [T,co] using odds
  obtain ⟨x,hx,low⟩ := exists_min_image (oddPart T) ZMod.val
    (card_pos.mp (by omega))
  obtain ⟨hxT,xodd⟩ := mem_filter.mp hx
  obtain ⟨hxA,xout⟩ := mem_sdiff.mp hxT
  obtain ⟨fo,ex,gx,sx⟩ := advance_ok bad.2.2.2.2 gt hxA xout
  have ok : ∀ y ∈ T.erase x,(mask q e th &&& ordered x &&& mask q e fo).testBit y.val = true := by
    intro y hy
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    obtain ⟨ha,ho⟩ := mem_sdiff.mp m
    have a := mask_ok bad ur allow gt ha ho
    have b := mask_ok bad ur allow gx ha (by rw [sx,mem_insert]; exact not_or.mpr ⟨ne,ho⟩)
    have c := ordered_ok (x:=x) (y:=y) (fun yo => lt_of_le_of_ne (low y (mem_filter.mpr ⟨m,yo⟩))
      (fun eq => ne (ZMod.val_injective 462 eq.symm)))
    simp only [Nat.testBit_and,a,b,c,Bool.true_and]
  have sz' : (T.erase x).card=5 := by rw [card_erase_of_mem hxT,sz]
  have or' : oddPart (T.erase x) = (oddPart T).erase x := by ext z; simp [oddPart,and_assoc]
  have req : n-1 ≤ (oddPart (T.erase x)).card := by rw [or',card_erase_of_mem hx]; omega
  have first : mask q e th < 2^462 := Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt small)
  have lim : mask q e th &&& ordered x &&& mask q e fo < 2^462 :=
    Nat.and_le_left.trans_lt (Nat.and_le_left.trans_lt first)
  have go := PackedChoice.start_ok bad gx (T:=T.erase x) (fun y hy => by
    obtain ⟨ne,m⟩ := mem_erase.mp hy
    obtain ⟨ha,ho⟩ := mem_sdiff.mp m
    exact ⟨ha,by rw [sx,mem_insert]; exact not_or.mpr ⟨ne,ho⟩⟩) sz' (by omega) lim req ok
  exact ⟨x,by simp [board,xodd,ef,es,et,ex,mask_ok bad ur allow gt hxA xout,cap_ok sz'.ge req ok,go]⟩

end Cyclic462.Board
end

section
/-! Reflect around the odd fixed difference when the six free marks have too few odds. -/
namespace Fonollosa462
open Finset Mod462 Mod462.Direct
open Cyclic462.Board (core)
open Cyclic462.FixedCentres (oddPart)

def flip (g : V) : V ≃ V := affineEquiv (-1) g
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flip_eq (g x : V) : flip g x=g-x := by change ((-1:Vˣ):V)*(x-g)=_; simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flip_involutive (g x : V) : flip g (flip g x)=x := by simp only [flip_eq]; abel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem presents_pull {A : Finset V} {g s : V}
    (h : Presents (A.map (flip g).toEmbedding) s) : Presents A s := by
  obtain ⟨hs,a,ha,b,hb,c,hc,u,e,l⟩ := h
  obtain ⟨a',aA,rfl⟩ := mem_map.mp ha
  obtain ⟨b',bA,rfl⟩ := mem_map.mp hb
  obtain ⟨c',cA,rfl⟩ := mem_map.mp hc
  refine ⟨hs,a',aA,b',bA,c',cA,-u,?_,?_⟩
  · change (u:V)*(flip g b'-flip g a')=3 at e
    rw [flip_eq,flip_eq] at e
    rw [Units.val_neg,←e]; ring
  · change (u:V)*(flip g c'-flip g a')=s at l
    rw [flip_eq,flip_eq] at l
    rw [Units.val_neg,←l]; ring

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flip_mem {A : Finset V} {g x : V} : x ∈ A.map (flip g).toEmbedding ↔ flip g x∈A := by
  constructor
  · rintro h
    obtain ⟨v,hv,rfl⟩ := mem_map.mp h
    simpa only [Equiv.toEmbedding_apply,flip_involutive] using hv
  · intro h
    exact mem_map.mpr ⟨_,h,flip_involutive g x⟩

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flip_core (g t : V) :
    (core g t).map (flip g).toEmbedding=core g (g-t) := by
  ext x
  rw [flip_mem]
  simp only [core,mem_insert,mem_singleton,flip_eq]
  constructor
  · rintro (a|a|a)
    · left; rw [←a]; abel
    · right; right; linear_combination -a
    · right; left; linear_combination -a
  · rintro (rfl|rfl|rfl) <;> simp

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem flip_parity : ∀ g x : V, g.val%2=1 → ((flip g x).val%2=1 ↔ x.val%2=0) := by
  intro g x odd
  rw [flip_eq]
  have eo := ZMod.val_sub (n:=462) (a:=g) (b:=x)
  by_cases h : x.val≤g.val
  · rw [eo h]; omega
  · have neg : x≠0 := by intro zz; subst x; simp at h
    let _ : NeZero x := ⟨neg⟩
    rw [sub_eq_add_neg,ZMod.val_add,ZMod.val_neg_of_ne_zero]
    have := g.val_lt; have := x.val_lt
    omega

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem parity_cases {A : Finset V} {g t : V} (size : A.card=9)
    (members : core g t ⊆ A) (gn : g≠0) (tn : t≠0) (tg : t≠g) (odd : g.val%2=1) :
    3≤(oddPart (A \ core g t)).card ∨
    4≤(oddPart (A.map (flip g).toEmbedding \ core g (g-t))).card := by
  let T := A \ core g t
  have nT : T.card=6 := by
    rw [card_sdiff_of_subset members,size]; simp [core,tg,tn,gn]
  have mapped : A.map (flip g).toEmbedding \ core g (g-t)=T.map (flip g).toEmbedding := by
    rw [←flip_core,←Finset.map_sdiff]
  have evenCard : (oddPart (T.map (flip g).toEmbedding)).card =
      (T.filter fun x : V => x.val%2=0).card := by
    have eq : oddPart (T.map (flip g).toEmbedding) =
        (T.filter fun x : V => x.val%2=0).map (flip g).toEmbedding := by
      ext x
      rw [oddPart,mem_filter,flip_mem,flip_mem,mem_filter]
      have h := flip_parity g (flip g x) odd
      rw [flip_involutive] at h
      tauto
    rw [eq,card_map]
  have tot := T.card_filter_add_card_filter_not (fun x => x.val%2=1)
  have notOdd : (T.filter fun x : V => ¬ x.val%2=1)=(T.filter fun x : V => x.val%2=0) := by
    ext x
    simp only [mem_filter]
    apply and_congr_right'
    have := Nat.mod_lt x.val (by decide : 0<2)
    omega
  rw [notOdd,nT] at tot
  rw [mapped,evenCard]
  change 3≤(T.filter fun x : V => x.val%2=1).card ∨ _
  omega

end Fonollosa462
end

section
/-! Numerical domains for the two normalized registry branches. -/
namespace Fonollosa462.Numeric
open Finset Mod462 Mod462.Direct Cyclic462.Packed
def compatibleMask : ℕ := 4068364299617750572565946262144758865185252432080686165523266535399526869334374824931422325581468833884723677078136134814473313681375845844

def cutoff (g t : ℕ) := if g=3 then Filter.mask t else full
def edges (g : ℕ) := if g=3 then pairs 3 else compatibleMask
def run (g t k : ℕ) (x : V) := Cyclic462.Board.board (g:V) (t:V) k (cutoff g t) (edges g) x
def Row (g t k : ℕ) := ∀x : V, run g t k x=false
def Sector (g t k b w : ℕ) := ∀ i : Fin w, run g t k (b+i.val:ℕ)=false

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem from_sectors (g t k w n : ℕ) (hw : 0<w) (eq : w*n=462)
    (h : ∀ j : Fin n, Sector g t k (w*j.val) w) : Row g t k := by
  intro x
  let j : Fin n := ⟨x.val/w,(Nat.div_lt_iff_lt_mul hw).mpr (by rw [Nat.mul_comm,eq]; exact x.val_lt)⟩
  let i : Fin w := ⟨x.val%w,Nat.mod_lt _ hw⟩
  have e : w*j.val+i.val=x.val := Nat.div_add_mod _ _
  simpa only [e,ZMod.natCast_zmod_val] using h j i

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem compatible_hit : ∀ z : V, z.val.gcd 154≠1 → z≠0 → compatibleMask.testBit z.val=true := by decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem edges_small : compatibleMask<2^462 := by decide +kernel

def Satisfied : Prop :=
  (∀ s : V, Seed s → Row 3 s.val 3 ∧ Row 3 (3-s).val 4) ∧
  (∀ g b, NoPivot.ThirdSeed g b → Row g b.val 3 ∧ Row g ((g:V)-b).val 4)

end Fonollosa462.Numeric
end

section
/-! Transfer both families of finite rows to the exact registered capacity proposition. -/
open Finset Mod462 Mod462.Direct
namespace Fonollosa462.Transfer
open Cyclic462.Board (core)
open Cyclic462.FixedCentres (oddPart)
open Numeric

def EdgesOn (e : ℕ) (A : Finset V) := ∀a∈A,∀ y∈A,y≠a → (Cyclic462.Bits.rot e a.val).testBit y.val=true

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem raw {A : Finset V} {g t : V} (bad : Cyclic462.Bad A) (g0 : g≠0) (t0 : t≠0) (tg : t≠g)
    (gA : g∈A) (tA : t∈A) {k : ℕ} (three : 3≤k) (odd : k≤(oddPart (A \ core g t)).card)
    (row : Row g.val t.val k) (small : cutoff g.val t.val<2^462)
    (ar : ∀y∈A,(cutoff g.val t.val).testBit y.val=true) (eu : EdgesOn (edges g.val) A) : False := by
  obtain ⟨x,hit⟩ := Cyclic462.Board.from_bad bad g0 t0 tg gA tA three odd small eu ar
  have no := row x
  simp only [run,ZMod.natCast_zmod_val] at no
  rw [no] at hit; contradiction

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem split {A : Finset V} {g t : V} (bad : Cyclic462.Bad A) (g0 : g≠0) (t0 : t≠0)
    (tg : t≠g) (go : g.val%2=1) (gA : g∈A) (tA : t∈A)
    (row : Row g.val t.val 3 ∧ Row g.val (g-t).val 4)
    (small : cutoff g.val t.val<2^462 ∧ cutoff g.val (g-t).val<2^462)
    (ar : ∀y∈A,(cutoff g.val t.val).testBit y.val=true)
    (br : ∀y∈A.map (flip g).toEmbedding,(cutoff g.val (g-t).val).testBit y.val=true)
    (eu : EdgesOn (edges g.val) A)
    (ev : EdgesOn (edges g.val) (A.map (flip g).toEmbedding)) : False := by
  have coreSub : core g t ⊆ A := by
    intro z hz
    simp only [core,mem_insert,mem_singleton] at hz
    rcases hz with rfl|rfl|rfl
    · exact tA
    · exact gA
    · exact bad.2.1
  rcases parity_cases bad.1 coreSub g0 t0 tg go with ord|ord
  · exact raw bad g0 t0 tg gA tA (by decide) ord row.1 small.1 ar eu
  · let B := A.map (flip g).toEmbedding
    have h0 : (0:V)∈B := flip_mem.mpr (by simpa [flip_eq] using gA)
    have hg : g∈B := flip_mem.mpr (by simpa [flip_eq] using bad.2.1)
    have ht : g-t∈B := mem_map.mpr ⟨t,tA,flip_eq g t⟩
    have badB : Cyclic462.Bad B := ⟨(card_map _).trans bad.1,h0,trivial,
      nonunit_affine (-1) g bad.2.2.2.1,fun h => bad.2.2.2.2 ((collision_affine (-1) g A).mp h)⟩
    exact raw badB g0 (sub_ne_zero.mpr tg.symm) (fun eq => t0 (by linear_combination -eq)) hg ht
      (by decide) ord row.2 small.2 br ev

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem seed_info : ∀s : V, s.val∈seeds →
    s.val∈Filter.orientations ∧ (3-s).val∈Filter.orientations ∧
    Filter.label s.val=s.val ∧ Filter.label (3-s).val=s.val ∧
    Filter.mask s.val<2^462 ∧ Filter.mask (3-s).val<2^462 := by
  set_option maxRecDepth 9000 in decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem fixpoint (rows : Satisfied) : LeastCases := by
  intro s hs A size hz h3 hsA pairs least
  by_contra no
  let B := A.map (flip 3).toEmbedding
  have bad : Cyclic462.Bad A := ⟨size,hz,trivial,pairs,no⟩
  have B0 : (0:V)∈B := flip_mem.mpr (by simpa [flip_eq] using h3)
  have B3 : (3:V)∈B := flip_mem.mpr (by simpa [flip_eq] using hz)
  have Bs : 3-s∈B := mem_map.mpr ⟨s,hsA,flip_eq 3 s⟩
  have badB : Cyclic462.Bad B := ⟨(card_map _).trans size,B0,trivial,
    nonunit_affine (-1) 3 pairs,fun h => no ((collision_affine (-1) 3 A).mp h)⟩
  obtain ⟨i,j,l,m,p,q⟩ := seed_info s hs
  obtain ⟨ne0,ne3⟩ := seed_ne_fixed hs
  apply split bad (g:=3) (t:=s) (by decide) ne0 ne3 (by decide) h3 hsA (rows.1 s hs)
  · exact ⟨p,q⟩
  · intro y hy
    exact Filter.allowed hz h3 hsA hy (by rw [l]; exact least) (Filter.rows s.val i)
  · intro y hy
    exact Filter.allowed B0 B3 Bs hy (by rw [m]; intro v hv; exact least v (presents_pull hv))
      (Filter.rows (3-s).val j)
  · intro a ha y hy ne
    exact Cyclic462.Hashed.paired bad ha hy ne
  · intro a ha y hy ne
    exact Cyclic462.Hashed.paired badB ha hy ne

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem compatible_nonunit {A : Finset V} (h : NoPivot.Compatible A) : NonunitPairs A := by
  intro x hx y hy hu
  have cp : (y-x).val.Coprime 462 := (ZMod.isUnit_iff_coprime _ _).mp (by simpa using hu)
  exact h x hx y hy (cp.of_dvd_right (by decide : 154∣462))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem compEdge {A : Finset V} (h : NoPivot.Compatible A) {g : ℕ} (ng : g≠3) :
    EdgesOn (edges g) A := by
  intro a ha y hy ne
  rw [edges,if_neg ng,Cyclic462.Differences.testBit_rot _ edges_small]
  exact compatible_hit _ (h a ha y hy) (sub_ne_zero.mpr ne)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem other (rows : Satisfied) : ∀g b, NoPivot.ThirdSeed g b → ∀A : Finset V, A.card=9 →
    ({0,(g:V),b} : Finset V)⊆A → NoPivot.Compatible A → Collision A := by
  intro g b seed A size incl h
  by_contra no
  have h0 : (0:V)∈A := incl (by simp)
  have hg : (g:V)∈A := incl (by simp)
  have hb : b∈A := incl (by simp)
  have facts : (g:V).val=g ∧ g≠3 ∧ (g:V)≠0 ∧ (g:V).val%2=1 ∧ b≠0 ∧ b≠(g:V) := by
    rcases seed with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp only [mem_insert,mem_singleton] at h <;>
      rcases h with rfl|rfl|rfl <;> decide
  obtain ⟨gv,ng,gn,go,bn,bg⟩ := facts
  have bA : Cyclic462.Bad A := ⟨size,h0,trivial,compatible_nonunit h,no⟩
  have ar (t : V) (y : V) : (cutoff (g:V).val t.val).testBit y.val=true := by
    rw [gv,cutoff,if_neg ng,Cyclic462.Packed.full,Nat.testBit_two_pow_sub_one]
    exact decide_eq_true y.val_lt
  apply split bA gn bn bg go hg hb (by rw [gv]; exact rows.2 _ _ seed)
  · rw [gv]; simp only [cutoff,if_neg ng]; decide
  · exact fun y _ => ar b y
  · exact fun y _ => ar ((g:V)-b) y
  · rw [gv]; exact compEdge h ng
  · rw [gv]; exact compEdge (NoPivot.compatible_affine (-1) (g:V) h) ng

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem original (rows : Satisfied) : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H4 :=
  Fonollosa462Comparison.original_of_triples (triples_of_least (fixpoint rows))
    (NoPivot.collision_of_six_triples (other rows))

end Fonollosa462.Transfer
end

section
namespace Fonollosa462.Numeric
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem satisfied_of_rows
    (row3_7_3 : Row 3 7 3)
    (row3_458_4 : Row 3 458 4)
    (row3_10_3 : Row 3 10 3)
    (row3_455_4 : Row 3 455 4)
    (row3_11_3 : Row 3 11 3)
    (row3_454_4 : Row 3 454 4)
    (row3_14_3 : Row 3 14 3)
    (row3_451_4 : Row 3 451 4)
    (row3_35_3 : Row 3 35 3)
    (row3_430_4 : Row 3 430 4)
    (row3_38_3 : Row 3 38 3)
    (row3_427_4 : Row 3 427 4)
    (row3_49_3 : Row 3 49 3)
    (row3_416_4 : Row 3 416 4)
    (row3_52_3 : Row 3 52 3)
    (row3_413_4 : Row 3 413 4)
    (row3_55_3 : Row 3 55 3)
    (row3_410_4 : Row 3 410 4)
    (row3_58_3 : Row 3 58 3)
    (row3_407_4 : Row 3 407 4)
    (row3_77_3 : Row 3 77 3)
    (row3_388_4 : Row 3 388 4)
    (row3_91_3 : Row 3 91 3)
    (row3_374_4 : Row 3 374 4)
    (row3_94_3 : Row 3 94 3)
    (row3_371_4 : Row 3 371 4)
    (row3_121_3 : Row 3 121 3)
    (row3_344_4 : Row 3 344 4)
    (row3_124_3 : Row 3 124 3)
    (row3_341_4 : Row 3 341 4)
    (row3_133_3 : Row 3 133 3)
    (row3_332_4 : Row 3 332 4)
    (row3_136_3 : Row 3 136 3)
    (row3_329_4 : Row 3 329 4)
    (row7_106_3 : Row 7 106 3)
    (row7_363_4 : Row 7 363 4)
    (row7_260_3 : Row 7 260 3)
    (row7_209_4 : Row 7 209 4)
    (row7_414_3 : Row 7 414 3)
    (row7_55_4 : Row 7 55 4)
    (row21_120_3 : Row 21 120 3)
    (row21_363_4 : Row 21 363 4)
    (row21_274_3 : Row 21 274 3)
    (row21_209_4 : Row 21 209 4)
    (row21_428_3 : Row 21 428 3)
    (row21_55_4 : Row 21 55 4)
    : Satisfied := by
  constructor
  · intro s hs
    simp only [Mod462.Direct.Seed,Mod462.Direct.seeds,List.mem_cons,List.not_mem_nil,or_false] at hs
    rcases hs with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h
    · have e : s=(7:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_7_3,row3_458_4⟩
    · have e : s=(10:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_10_3,row3_455_4⟩
    · have e : s=(11:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_11_3,row3_454_4⟩
    · have e : s=(14:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_14_3,row3_451_4⟩
    · have e : s=(35:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_35_3,row3_430_4⟩
    · have e : s=(38:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_38_3,row3_427_4⟩
    · have e : s=(49:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_49_3,row3_416_4⟩
    · have e : s=(52:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_52_3,row3_413_4⟩
    · have e : s=(55:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_55_3,row3_410_4⟩
    · have e : s=(58:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_58_3,row3_407_4⟩
    · have e : s=(77:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_77_3,row3_388_4⟩
    · have e : s=(91:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_91_3,row3_374_4⟩
    · have e : s=(94:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_94_3,row3_371_4⟩
    · have e : s=(121:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_121_3,row3_344_4⟩
    · have e : s=(124:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_124_3,row3_341_4⟩
    · have e : s=(133:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_133_3,row3_332_4⟩
    · have e : s=(136:Mod462.V) := (ZMod.natCast_zmod_val s).symm.trans (by rw [h]; rfl)
      subst s; exact ⟨row3_136_3,row3_329_4⟩
  · intro g b hb
    rcases hb with ⟨rfl,h⟩|⟨rfl,h⟩ <;> simp only [Finset.mem_insert,Finset.mem_singleton] at h <;>
      rcases h with rfl|rfl|rfl
    · exact ⟨row7_106_3,row7_363_4⟩
    · exact ⟨row7_260_3,row7_209_4⟩
    · exact ⟨row7_414_3,row7_55_4⟩
    · exact ⟨row21_120_3,row21_363_4⟩
    · exact ⟨row21_274_3,row21_209_4⟩
    · exact ⟨row21_428_3,row21_55_4⟩
end Fonollosa462.Numeric
end

section
namespace Fonollosa462.Numeric
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s0 : Sector 3 7 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s1 : Sector 3 7 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s2 : Sector 3 7 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s3 : Sector 3 7 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s4 : Sector 3 7 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s5 : Sector 3 7 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s6 : Sector 3 7 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s7 : Sector 3 7 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s8 : Sector 3 7 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s9 : Sector 3 7 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s10 : Sector 3 7 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s11 : Sector 3 7 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s12 : Sector 3 7 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s13 : Sector 3 7 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s14 : Sector 3 7 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s15 : Sector 3 7 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s16 : Sector 3 7 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s17 : Sector 3 7 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s18 : Sector 3 7 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s19 : Sector 3 7 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s20 : Sector 3 7 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s21 : Sector 3 7 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s22 : Sector 3 7 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s23 : Sector 3 7 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s24 : Sector 3 7 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s25 : Sector 3 7 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s26 : Sector 3 7 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s27 : Sector 3 7 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s28 : Sector 3 7 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s29 : Sector 3 7 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s30 : Sector 3 7 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s31 : Sector 3 7 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3_s32 : Sector 3 7 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_7_3 : Row 3 7 3 := from_sectors 3 7 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_7_3_s0
  · exact row3_7_3_s1
  · exact row3_7_3_s2
  · exact row3_7_3_s3
  · exact row3_7_3_s4
  · exact row3_7_3_s5
  · exact row3_7_3_s6
  · exact row3_7_3_s7
  · exact row3_7_3_s8
  · exact row3_7_3_s9
  · exact row3_7_3_s10
  · exact row3_7_3_s11
  · exact row3_7_3_s12
  · exact row3_7_3_s13
  · exact row3_7_3_s14
  · exact row3_7_3_s15
  · exact row3_7_3_s16
  · exact row3_7_3_s17
  · exact row3_7_3_s18
  · exact row3_7_3_s19
  · exact row3_7_3_s20
  · exact row3_7_3_s21
  · exact row3_7_3_s22
  · exact row3_7_3_s23
  · exact row3_7_3_s24
  · exact row3_7_3_s25
  · exact row3_7_3_s26
  · exact row3_7_3_s27
  · exact row3_7_3_s28
  · exact row3_7_3_s29
  · exact row3_7_3_s30
  · exact row3_7_3_s31
  · exact row3_7_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_458_4 : Row 3 458 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_10_3 : Row 3 10 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s0 : Sector 3 455 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s1 : Sector 3 455 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s2 : Sector 3 455 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s3 : Sector 3 455 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s4 : Sector 3 455 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s5 : Sector 3 455 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s6 : Sector 3 455 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s7 : Sector 3 455 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s8 : Sector 3 455 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s9 : Sector 3 455 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s10 : Sector 3 455 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s11 : Sector 3 455 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s12 : Sector 3 455 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s13 : Sector 3 455 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s14 : Sector 3 455 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s15 : Sector 3 455 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s16 : Sector 3 455 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s17 : Sector 3 455 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s18 : Sector 3 455 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s19 : Sector 3 455 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s20 : Sector 3 455 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s21 : Sector 3 455 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s22 : Sector 3 455 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s23 : Sector 3 455 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s24 : Sector 3 455 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s25 : Sector 3 455 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s26 : Sector 3 455 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s27 : Sector 3 455 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s28 : Sector 3 455 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s29 : Sector 3 455 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s30 : Sector 3 455 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s31 : Sector 3 455 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4_s32 : Sector 3 455 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_455_4 : Row 3 455 4 := from_sectors 3 455 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_455_4_s0
  · exact row3_455_4_s1
  · exact row3_455_4_s2
  · exact row3_455_4_s3
  · exact row3_455_4_s4
  · exact row3_455_4_s5
  · exact row3_455_4_s6
  · exact row3_455_4_s7
  · exact row3_455_4_s8
  · exact row3_455_4_s9
  · exact row3_455_4_s10
  · exact row3_455_4_s11
  · exact row3_455_4_s12
  · exact row3_455_4_s13
  · exact row3_455_4_s14
  · exact row3_455_4_s15
  · exact row3_455_4_s16
  · exact row3_455_4_s17
  · exact row3_455_4_s18
  · exact row3_455_4_s19
  · exact row3_455_4_s20
  · exact row3_455_4_s21
  · exact row3_455_4_s22
  · exact row3_455_4_s23
  · exact row3_455_4_s24
  · exact row3_455_4_s25
  · exact row3_455_4_s26
  · exact row3_455_4_s27
  · exact row3_455_4_s28
  · exact row3_455_4_s29
  · exact row3_455_4_s30
  · exact row3_455_4_s31
  · exact row3_455_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s0 : Sector 3 11 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s1 : Sector 3 11 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s2 : Sector 3 11 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s3 : Sector 3 11 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s4 : Sector 3 11 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s5 : Sector 3 11 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s6 : Sector 3 11 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s7 : Sector 3 11 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s8 : Sector 3 11 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s9 : Sector 3 11 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s10 : Sector 3 11 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s11 : Sector 3 11 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s12 : Sector 3 11 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s13 : Sector 3 11 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s14 : Sector 3 11 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s15 : Sector 3 11 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s16 : Sector 3 11 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s17 : Sector 3 11 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s18 : Sector 3 11 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s19 : Sector 3 11 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s20 : Sector 3 11 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s21 : Sector 3 11 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s22 : Sector 3 11 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s23 : Sector 3 11 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s24 : Sector 3 11 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s25 : Sector 3 11 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s26 : Sector 3 11 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s27 : Sector 3 11 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s28 : Sector 3 11 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s29 : Sector 3 11 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s30 : Sector 3 11 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s31 : Sector 3 11 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3_s32 : Sector 3 11 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_11_3 : Row 3 11 3 := from_sectors 3 11 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_11_3_s0
  · exact row3_11_3_s1
  · exact row3_11_3_s2
  · exact row3_11_3_s3
  · exact row3_11_3_s4
  · exact row3_11_3_s5
  · exact row3_11_3_s6
  · exact row3_11_3_s7
  · exact row3_11_3_s8
  · exact row3_11_3_s9
  · exact row3_11_3_s10
  · exact row3_11_3_s11
  · exact row3_11_3_s12
  · exact row3_11_3_s13
  · exact row3_11_3_s14
  · exact row3_11_3_s15
  · exact row3_11_3_s16
  · exact row3_11_3_s17
  · exact row3_11_3_s18
  · exact row3_11_3_s19
  · exact row3_11_3_s20
  · exact row3_11_3_s21
  · exact row3_11_3_s22
  · exact row3_11_3_s23
  · exact row3_11_3_s24
  · exact row3_11_3_s25
  · exact row3_11_3_s26
  · exact row3_11_3_s27
  · exact row3_11_3_s28
  · exact row3_11_3_s29
  · exact row3_11_3_s30
  · exact row3_11_3_s31
  · exact row3_11_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_454_4 : Row 3 454 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_14_3 : Row 3 14 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s0 : Sector 3 451 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s1 : Sector 3 451 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s2 : Sector 3 451 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s3 : Sector 3 451 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s4 : Sector 3 451 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s5 : Sector 3 451 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s6 : Sector 3 451 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s7 : Sector 3 451 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s8 : Sector 3 451 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s9 : Sector 3 451 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s10 : Sector 3 451 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s11 : Sector 3 451 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s12 : Sector 3 451 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s13 : Sector 3 451 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s14 : Sector 3 451 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s15 : Sector 3 451 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s16 : Sector 3 451 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s17 : Sector 3 451 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s18 : Sector 3 451 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s19 : Sector 3 451 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s20 : Sector 3 451 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s21 : Sector 3 451 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s22 : Sector 3 451 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s23 : Sector 3 451 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s24 : Sector 3 451 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s25 : Sector 3 451 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s26 : Sector 3 451 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s27 : Sector 3 451 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s28 : Sector 3 451 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s29 : Sector 3 451 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s30 : Sector 3 451 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s31 : Sector 3 451 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4_s32 : Sector 3 451 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_451_4 : Row 3 451 4 := from_sectors 3 451 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_451_4_s0
  · exact row3_451_4_s1
  · exact row3_451_4_s2
  · exact row3_451_4_s3
  · exact row3_451_4_s4
  · exact row3_451_4_s5
  · exact row3_451_4_s6
  · exact row3_451_4_s7
  · exact row3_451_4_s8
  · exact row3_451_4_s9
  · exact row3_451_4_s10
  · exact row3_451_4_s11
  · exact row3_451_4_s12
  · exact row3_451_4_s13
  · exact row3_451_4_s14
  · exact row3_451_4_s15
  · exact row3_451_4_s16
  · exact row3_451_4_s17
  · exact row3_451_4_s18
  · exact row3_451_4_s19
  · exact row3_451_4_s20
  · exact row3_451_4_s21
  · exact row3_451_4_s22
  · exact row3_451_4_s23
  · exact row3_451_4_s24
  · exact row3_451_4_s25
  · exact row3_451_4_s26
  · exact row3_451_4_s27
  · exact row3_451_4_s28
  · exact row3_451_4_s29
  · exact row3_451_4_s30
  · exact row3_451_4_s31
  · exact row3_451_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s0 : Sector 3 35 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s1 : Sector 3 35 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s2 : Sector 3 35 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s3 : Sector 3 35 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s4 : Sector 3 35 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s5 : Sector 3 35 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s6 : Sector 3 35 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s7 : Sector 3 35 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s8 : Sector 3 35 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s9 : Sector 3 35 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s10 : Sector 3 35 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s11 : Sector 3 35 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s12 : Sector 3 35 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s13 : Sector 3 35 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s14 : Sector 3 35 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s15 : Sector 3 35 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s16 : Sector 3 35 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s17 : Sector 3 35 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s18 : Sector 3 35 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s19 : Sector 3 35 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s20 : Sector 3 35 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s21 : Sector 3 35 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s22 : Sector 3 35 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s23 : Sector 3 35 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s24 : Sector 3 35 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s25 : Sector 3 35 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s26 : Sector 3 35 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s27 : Sector 3 35 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s28 : Sector 3 35 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s29 : Sector 3 35 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s30 : Sector 3 35 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s31 : Sector 3 35 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3_s32 : Sector 3 35 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_35_3 : Row 3 35 3 := from_sectors 3 35 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_35_3_s0
  · exact row3_35_3_s1
  · exact row3_35_3_s2
  · exact row3_35_3_s3
  · exact row3_35_3_s4
  · exact row3_35_3_s5
  · exact row3_35_3_s6
  · exact row3_35_3_s7
  · exact row3_35_3_s8
  · exact row3_35_3_s9
  · exact row3_35_3_s10
  · exact row3_35_3_s11
  · exact row3_35_3_s12
  · exact row3_35_3_s13
  · exact row3_35_3_s14
  · exact row3_35_3_s15
  · exact row3_35_3_s16
  · exact row3_35_3_s17
  · exact row3_35_3_s18
  · exact row3_35_3_s19
  · exact row3_35_3_s20
  · exact row3_35_3_s21
  · exact row3_35_3_s22
  · exact row3_35_3_s23
  · exact row3_35_3_s24
  · exact row3_35_3_s25
  · exact row3_35_3_s26
  · exact row3_35_3_s27
  · exact row3_35_3_s28
  · exact row3_35_3_s29
  · exact row3_35_3_s30
  · exact row3_35_3_s31
  · exact row3_35_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_430_4 : Row 3 430 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_38_3 : Row 3 38 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s0 : Sector 3 427 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s1 : Sector 3 427 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s2 : Sector 3 427 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s3 : Sector 3 427 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s4 : Sector 3 427 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s5 : Sector 3 427 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s6 : Sector 3 427 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s7 : Sector 3 427 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s8 : Sector 3 427 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s9 : Sector 3 427 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s10 : Sector 3 427 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s11 : Sector 3 427 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s12 : Sector 3 427 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s13 : Sector 3 427 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s14 : Sector 3 427 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s15 : Sector 3 427 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s16 : Sector 3 427 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s17 : Sector 3 427 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s18 : Sector 3 427 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s19 : Sector 3 427 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s20 : Sector 3 427 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s21 : Sector 3 427 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s22 : Sector 3 427 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s23 : Sector 3 427 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s24 : Sector 3 427 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s25 : Sector 3 427 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s26 : Sector 3 427 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s27 : Sector 3 427 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s28 : Sector 3 427 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s29 : Sector 3 427 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s30 : Sector 3 427 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s31 : Sector 3 427 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4_s32 : Sector 3 427 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_427_4 : Row 3 427 4 := from_sectors 3 427 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_427_4_s0
  · exact row3_427_4_s1
  · exact row3_427_4_s2
  · exact row3_427_4_s3
  · exact row3_427_4_s4
  · exact row3_427_4_s5
  · exact row3_427_4_s6
  · exact row3_427_4_s7
  · exact row3_427_4_s8
  · exact row3_427_4_s9
  · exact row3_427_4_s10
  · exact row3_427_4_s11
  · exact row3_427_4_s12
  · exact row3_427_4_s13
  · exact row3_427_4_s14
  · exact row3_427_4_s15
  · exact row3_427_4_s16
  · exact row3_427_4_s17
  · exact row3_427_4_s18
  · exact row3_427_4_s19
  · exact row3_427_4_s20
  · exact row3_427_4_s21
  · exact row3_427_4_s22
  · exact row3_427_4_s23
  · exact row3_427_4_s24
  · exact row3_427_4_s25
  · exact row3_427_4_s26
  · exact row3_427_4_s27
  · exact row3_427_4_s28
  · exact row3_427_4_s29
  · exact row3_427_4_s30
  · exact row3_427_4_s31
  · exact row3_427_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s0 : Sector 3 49 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s1 : Sector 3 49 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s2 : Sector 3 49 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s3 : Sector 3 49 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s4 : Sector 3 49 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s5 : Sector 3 49 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s6 : Sector 3 49 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s7 : Sector 3 49 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s8 : Sector 3 49 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s9 : Sector 3 49 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s10 : Sector 3 49 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s11 : Sector 3 49 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s12 : Sector 3 49 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s13 : Sector 3 49 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s14 : Sector 3 49 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s15 : Sector 3 49 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s16 : Sector 3 49 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s17 : Sector 3 49 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s18 : Sector 3 49 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s19 : Sector 3 49 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s20 : Sector 3 49 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s21 : Sector 3 49 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s22 : Sector 3 49 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s23 : Sector 3 49 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s24 : Sector 3 49 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s25 : Sector 3 49 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s26 : Sector 3 49 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s27 : Sector 3 49 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s28 : Sector 3 49 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s29 : Sector 3 49 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s30 : Sector 3 49 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s31 : Sector 3 49 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3_s32 : Sector 3 49 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_49_3 : Row 3 49 3 := from_sectors 3 49 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_49_3_s0
  · exact row3_49_3_s1
  · exact row3_49_3_s2
  · exact row3_49_3_s3
  · exact row3_49_3_s4
  · exact row3_49_3_s5
  · exact row3_49_3_s6
  · exact row3_49_3_s7
  · exact row3_49_3_s8
  · exact row3_49_3_s9
  · exact row3_49_3_s10
  · exact row3_49_3_s11
  · exact row3_49_3_s12
  · exact row3_49_3_s13
  · exact row3_49_3_s14
  · exact row3_49_3_s15
  · exact row3_49_3_s16
  · exact row3_49_3_s17
  · exact row3_49_3_s18
  · exact row3_49_3_s19
  · exact row3_49_3_s20
  · exact row3_49_3_s21
  · exact row3_49_3_s22
  · exact row3_49_3_s23
  · exact row3_49_3_s24
  · exact row3_49_3_s25
  · exact row3_49_3_s26
  · exact row3_49_3_s27
  · exact row3_49_3_s28
  · exact row3_49_3_s29
  · exact row3_49_3_s30
  · exact row3_49_3_s31
  · exact row3_49_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_416_4 : Row 3 416 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_52_3 : Row 3 52 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s0 : Sector 3 413 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s1 : Sector 3 413 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s2 : Sector 3 413 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s3 : Sector 3 413 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s4 : Sector 3 413 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s5 : Sector 3 413 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s6 : Sector 3 413 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s7 : Sector 3 413 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s8 : Sector 3 413 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s9 : Sector 3 413 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s10 : Sector 3 413 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s11 : Sector 3 413 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s12 : Sector 3 413 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s13 : Sector 3 413 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s14 : Sector 3 413 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s15 : Sector 3 413 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s16 : Sector 3 413 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s17 : Sector 3 413 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s18 : Sector 3 413 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s19 : Sector 3 413 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s20 : Sector 3 413 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s21 : Sector 3 413 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s22 : Sector 3 413 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s23 : Sector 3 413 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s24 : Sector 3 413 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s25 : Sector 3 413 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s26 : Sector 3 413 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s27 : Sector 3 413 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s28 : Sector 3 413 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s29 : Sector 3 413 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s30 : Sector 3 413 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s31 : Sector 3 413 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4_s32 : Sector 3 413 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_413_4 : Row 3 413 4 := from_sectors 3 413 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_413_4_s0
  · exact row3_413_4_s1
  · exact row3_413_4_s2
  · exact row3_413_4_s3
  · exact row3_413_4_s4
  · exact row3_413_4_s5
  · exact row3_413_4_s6
  · exact row3_413_4_s7
  · exact row3_413_4_s8
  · exact row3_413_4_s9
  · exact row3_413_4_s10
  · exact row3_413_4_s11
  · exact row3_413_4_s12
  · exact row3_413_4_s13
  · exact row3_413_4_s14
  · exact row3_413_4_s15
  · exact row3_413_4_s16
  · exact row3_413_4_s17
  · exact row3_413_4_s18
  · exact row3_413_4_s19
  · exact row3_413_4_s20
  · exact row3_413_4_s21
  · exact row3_413_4_s22
  · exact row3_413_4_s23
  · exact row3_413_4_s24
  · exact row3_413_4_s25
  · exact row3_413_4_s26
  · exact row3_413_4_s27
  · exact row3_413_4_s28
  · exact row3_413_4_s29
  · exact row3_413_4_s30
  · exact row3_413_4_s31
  · exact row3_413_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s0 : Sector 3 55 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s1 : Sector 3 55 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s2 : Sector 3 55 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s3 : Sector 3 55 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s4 : Sector 3 55 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s5 : Sector 3 55 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s6 : Sector 3 55 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s7 : Sector 3 55 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s8 : Sector 3 55 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s9 : Sector 3 55 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s10 : Sector 3 55 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s11 : Sector 3 55 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s12 : Sector 3 55 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s13 : Sector 3 55 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s14 : Sector 3 55 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s15 : Sector 3 55 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s16 : Sector 3 55 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s17 : Sector 3 55 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s18 : Sector 3 55 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s19 : Sector 3 55 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s20 : Sector 3 55 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s21 : Sector 3 55 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s22 : Sector 3 55 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s23 : Sector 3 55 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s24 : Sector 3 55 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s25 : Sector 3 55 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s26 : Sector 3 55 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s27 : Sector 3 55 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s28 : Sector 3 55 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s29 : Sector 3 55 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s30 : Sector 3 55 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s31 : Sector 3 55 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3_s32 : Sector 3 55 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_55_3 : Row 3 55 3 := from_sectors 3 55 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_55_3_s0
  · exact row3_55_3_s1
  · exact row3_55_3_s2
  · exact row3_55_3_s3
  · exact row3_55_3_s4
  · exact row3_55_3_s5
  · exact row3_55_3_s6
  · exact row3_55_3_s7
  · exact row3_55_3_s8
  · exact row3_55_3_s9
  · exact row3_55_3_s10
  · exact row3_55_3_s11
  · exact row3_55_3_s12
  · exact row3_55_3_s13
  · exact row3_55_3_s14
  · exact row3_55_3_s15
  · exact row3_55_3_s16
  · exact row3_55_3_s17
  · exact row3_55_3_s18
  · exact row3_55_3_s19
  · exact row3_55_3_s20
  · exact row3_55_3_s21
  · exact row3_55_3_s22
  · exact row3_55_3_s23
  · exact row3_55_3_s24
  · exact row3_55_3_s25
  · exact row3_55_3_s26
  · exact row3_55_3_s27
  · exact row3_55_3_s28
  · exact row3_55_3_s29
  · exact row3_55_3_s30
  · exact row3_55_3_s31
  · exact row3_55_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_410_4 : Row 3 410 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_58_3 : Row 3 58 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s0 : Sector 3 407 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s1 : Sector 3 407 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s2 : Sector 3 407 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s3 : Sector 3 407 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s4 : Sector 3 407 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s5 : Sector 3 407 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s6 : Sector 3 407 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s7 : Sector 3 407 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s8 : Sector 3 407 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s9 : Sector 3 407 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s10 : Sector 3 407 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s11 : Sector 3 407 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s12 : Sector 3 407 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s13 : Sector 3 407 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s14 : Sector 3 407 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s15 : Sector 3 407 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s16 : Sector 3 407 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s17 : Sector 3 407 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s18 : Sector 3 407 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s19 : Sector 3 407 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s20 : Sector 3 407 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s21 : Sector 3 407 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s22 : Sector 3 407 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s23 : Sector 3 407 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s24 : Sector 3 407 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s25 : Sector 3 407 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s26 : Sector 3 407 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s27 : Sector 3 407 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s28 : Sector 3 407 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s29 : Sector 3 407 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s30 : Sector 3 407 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s31 : Sector 3 407 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4_s32 : Sector 3 407 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_407_4 : Row 3 407 4 := from_sectors 3 407 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_407_4_s0
  · exact row3_407_4_s1
  · exact row3_407_4_s2
  · exact row3_407_4_s3
  · exact row3_407_4_s4
  · exact row3_407_4_s5
  · exact row3_407_4_s6
  · exact row3_407_4_s7
  · exact row3_407_4_s8
  · exact row3_407_4_s9
  · exact row3_407_4_s10
  · exact row3_407_4_s11
  · exact row3_407_4_s12
  · exact row3_407_4_s13
  · exact row3_407_4_s14
  · exact row3_407_4_s15
  · exact row3_407_4_s16
  · exact row3_407_4_s17
  · exact row3_407_4_s18
  · exact row3_407_4_s19
  · exact row3_407_4_s20
  · exact row3_407_4_s21
  · exact row3_407_4_s22
  · exact row3_407_4_s23
  · exact row3_407_4_s24
  · exact row3_407_4_s25
  · exact row3_407_4_s26
  · exact row3_407_4_s27
  · exact row3_407_4_s28
  · exact row3_407_4_s29
  · exact row3_407_4_s30
  · exact row3_407_4_s31
  · exact row3_407_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s0 : Sector 3 77 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s1 : Sector 3 77 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s2 : Sector 3 77 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s3 : Sector 3 77 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s4 : Sector 3 77 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s5 : Sector 3 77 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s6 : Sector 3 77 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s7 : Sector 3 77 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s8 : Sector 3 77 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s9 : Sector 3 77 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s10 : Sector 3 77 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s11 : Sector 3 77 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s12 : Sector 3 77 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s13 : Sector 3 77 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s14 : Sector 3 77 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s15 : Sector 3 77 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s16 : Sector 3 77 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s17 : Sector 3 77 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s18 : Sector 3 77 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s19 : Sector 3 77 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s20 : Sector 3 77 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s21 : Sector 3 77 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s22 : Sector 3 77 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s23 : Sector 3 77 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s24 : Sector 3 77 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s25 : Sector 3 77 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s26 : Sector 3 77 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s27 : Sector 3 77 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s28 : Sector 3 77 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s29 : Sector 3 77 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s30 : Sector 3 77 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s31 : Sector 3 77 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3_s32 : Sector 3 77 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_77_3 : Row 3 77 3 := from_sectors 3 77 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_77_3_s0
  · exact row3_77_3_s1
  · exact row3_77_3_s2
  · exact row3_77_3_s3
  · exact row3_77_3_s4
  · exact row3_77_3_s5
  · exact row3_77_3_s6
  · exact row3_77_3_s7
  · exact row3_77_3_s8
  · exact row3_77_3_s9
  · exact row3_77_3_s10
  · exact row3_77_3_s11
  · exact row3_77_3_s12
  · exact row3_77_3_s13
  · exact row3_77_3_s14
  · exact row3_77_3_s15
  · exact row3_77_3_s16
  · exact row3_77_3_s17
  · exact row3_77_3_s18
  · exact row3_77_3_s19
  · exact row3_77_3_s20
  · exact row3_77_3_s21
  · exact row3_77_3_s22
  · exact row3_77_3_s23
  · exact row3_77_3_s24
  · exact row3_77_3_s25
  · exact row3_77_3_s26
  · exact row3_77_3_s27
  · exact row3_77_3_s28
  · exact row3_77_3_s29
  · exact row3_77_3_s30
  · exact row3_77_3_s31
  · exact row3_77_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_388_4 : Row 3 388 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s0 : Sector 3 91 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s1 : Sector 3 91 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s2 : Sector 3 91 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s3 : Sector 3 91 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s4 : Sector 3 91 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s5 : Sector 3 91 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s6 : Sector 3 91 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s7 : Sector 3 91 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s8 : Sector 3 91 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s9 : Sector 3 91 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s10 : Sector 3 91 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s11 : Sector 3 91 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s12 : Sector 3 91 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s13 : Sector 3 91 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s14 : Sector 3 91 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s15 : Sector 3 91 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s16 : Sector 3 91 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s17 : Sector 3 91 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s18 : Sector 3 91 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s19 : Sector 3 91 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s20 : Sector 3 91 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s21 : Sector 3 91 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s22 : Sector 3 91 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s23 : Sector 3 91 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s24 : Sector 3 91 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s25 : Sector 3 91 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s26 : Sector 3 91 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s27 : Sector 3 91 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s28 : Sector 3 91 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s29 : Sector 3 91 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s30 : Sector 3 91 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s31 : Sector 3 91 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3_s32 : Sector 3 91 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_91_3 : Row 3 91 3 := from_sectors 3 91 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row3_91_3_s0
  · exact row3_91_3_s1
  · exact row3_91_3_s2
  · exact row3_91_3_s3
  · exact row3_91_3_s4
  · exact row3_91_3_s5
  · exact row3_91_3_s6
  · exact row3_91_3_s7
  · exact row3_91_3_s8
  · exact row3_91_3_s9
  · exact row3_91_3_s10
  · exact row3_91_3_s11
  · exact row3_91_3_s12
  · exact row3_91_3_s13
  · exact row3_91_3_s14
  · exact row3_91_3_s15
  · exact row3_91_3_s16
  · exact row3_91_3_s17
  · exact row3_91_3_s18
  · exact row3_91_3_s19
  · exact row3_91_3_s20
  · exact row3_91_3_s21
  · exact row3_91_3_s22
  · exact row3_91_3_s23
  · exact row3_91_3_s24
  · exact row3_91_3_s25
  · exact row3_91_3_s26
  · exact row3_91_3_s27
  · exact row3_91_3_s28
  · exact row3_91_3_s29
  · exact row3_91_3_s30
  · exact row3_91_3_s31
  · exact row3_91_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_374_4 : Row 3 374 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_94_3 : Row 3 94 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_371_4 : Row 3 371 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_121_3 : Row 3 121 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_344_4 : Row 3 344 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_124_3 : Row 3 124 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_341_4 : Row 3 341 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_133_3 : Row 3 133 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_332_4 : Row 3 332 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_136_3 : Row 3 136 3 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row3_329_4 : Row 3 329 4 := by unfold Row; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s0 : Sector 7 106 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s1 : Sector 7 106 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s2 : Sector 7 106 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s3 : Sector 7 106 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s4 : Sector 7 106 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s5 : Sector 7 106 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s6 : Sector 7 106 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s7 : Sector 7 106 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s8 : Sector 7 106 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s9 : Sector 7 106 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s10 : Sector 7 106 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s11 : Sector 7 106 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s12 : Sector 7 106 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s13 : Sector 7 106 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s14 : Sector 7 106 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s15 : Sector 7 106 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s16 : Sector 7 106 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s17 : Sector 7 106 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s18 : Sector 7 106 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s19 : Sector 7 106 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s20 : Sector 7 106 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s21 : Sector 7 106 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s22 : Sector 7 106 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s23 : Sector 7 106 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s24 : Sector 7 106 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s25 : Sector 7 106 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s26 : Sector 7 106 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s27 : Sector 7 106 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s28 : Sector 7 106 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s29 : Sector 7 106 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s30 : Sector 7 106 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s31 : Sector 7 106 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3_s32 : Sector 7 106 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_106_3 : Row 7 106 3 := from_sectors 7 106 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row7_106_3_s0
  · exact row7_106_3_s1
  · exact row7_106_3_s2
  · exact row7_106_3_s3
  · exact row7_106_3_s4
  · exact row7_106_3_s5
  · exact row7_106_3_s6
  · exact row7_106_3_s7
  · exact row7_106_3_s8
  · exact row7_106_3_s9
  · exact row7_106_3_s10
  · exact row7_106_3_s11
  · exact row7_106_3_s12
  · exact row7_106_3_s13
  · exact row7_106_3_s14
  · exact row7_106_3_s15
  · exact row7_106_3_s16
  · exact row7_106_3_s17
  · exact row7_106_3_s18
  · exact row7_106_3_s19
  · exact row7_106_3_s20
  · exact row7_106_3_s21
  · exact row7_106_3_s22
  · exact row7_106_3_s23
  · exact row7_106_3_s24
  · exact row7_106_3_s25
  · exact row7_106_3_s26
  · exact row7_106_3_s27
  · exact row7_106_3_s28
  · exact row7_106_3_s29
  · exact row7_106_3_s30
  · exact row7_106_3_s31
  · exact row7_106_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s0 : Sector 7 363 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s1 : Sector 7 363 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s2 : Sector 7 363 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s3 : Sector 7 363 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s4 : Sector 7 363 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s5 : Sector 7 363 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s6 : Sector 7 363 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s7 : Sector 7 363 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s8 : Sector 7 363 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s9 : Sector 7 363 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s10 : Sector 7 363 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s11 : Sector 7 363 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s12 : Sector 7 363 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s13 : Sector 7 363 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s14 : Sector 7 363 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s15 : Sector 7 363 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s16 : Sector 7 363 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s17 : Sector 7 363 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s18 : Sector 7 363 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s19 : Sector 7 363 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s20 : Sector 7 363 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s21 : Sector 7 363 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s22 : Sector 7 363 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s23 : Sector 7 363 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s24 : Sector 7 363 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s25 : Sector 7 363 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s26 : Sector 7 363 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s27 : Sector 7 363 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s28 : Sector 7 363 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s29 : Sector 7 363 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s30 : Sector 7 363 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s31 : Sector 7 363 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4_s32 : Sector 7 363 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_363_4 : Row 7 363 4 := from_sectors 7 363 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row7_363_4_s0
  · exact row7_363_4_s1
  · exact row7_363_4_s2
  · exact row7_363_4_s3
  · exact row7_363_4_s4
  · exact row7_363_4_s5
  · exact row7_363_4_s6
  · exact row7_363_4_s7
  · exact row7_363_4_s8
  · exact row7_363_4_s9
  · exact row7_363_4_s10
  · exact row7_363_4_s11
  · exact row7_363_4_s12
  · exact row7_363_4_s13
  · exact row7_363_4_s14
  · exact row7_363_4_s15
  · exact row7_363_4_s16
  · exact row7_363_4_s17
  · exact row7_363_4_s18
  · exact row7_363_4_s19
  · exact row7_363_4_s20
  · exact row7_363_4_s21
  · exact row7_363_4_s22
  · exact row7_363_4_s23
  · exact row7_363_4_s24
  · exact row7_363_4_s25
  · exact row7_363_4_s26
  · exact row7_363_4_s27
  · exact row7_363_4_s28
  · exact row7_363_4_s29
  · exact row7_363_4_s30
  · exact row7_363_4_s31
  · exact row7_363_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s0 : Sector 7 260 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s1 : Sector 7 260 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s2 : Sector 7 260 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s3 : Sector 7 260 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s4 : Sector 7 260 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s5 : Sector 7 260 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s6 : Sector 7 260 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s7 : Sector 7 260 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s8 : Sector 7 260 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s9 : Sector 7 260 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s10 : Sector 7 260 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s11 : Sector 7 260 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s12 : Sector 7 260 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s13 : Sector 7 260 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s14 : Sector 7 260 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s15 : Sector 7 260 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s16 : Sector 7 260 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s17 : Sector 7 260 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s18 : Sector 7 260 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s19 : Sector 7 260 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s20 : Sector 7 260 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s21 : Sector 7 260 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s22 : Sector 7 260 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s23 : Sector 7 260 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s24 : Sector 7 260 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s25 : Sector 7 260 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s26 : Sector 7 260 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s27 : Sector 7 260 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s28 : Sector 7 260 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s29 : Sector 7 260 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s30 : Sector 7 260 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s31 : Sector 7 260 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3_s32 : Sector 7 260 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_260_3 : Row 7 260 3 := from_sectors 7 260 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row7_260_3_s0
  · exact row7_260_3_s1
  · exact row7_260_3_s2
  · exact row7_260_3_s3
  · exact row7_260_3_s4
  · exact row7_260_3_s5
  · exact row7_260_3_s6
  · exact row7_260_3_s7
  · exact row7_260_3_s8
  · exact row7_260_3_s9
  · exact row7_260_3_s10
  · exact row7_260_3_s11
  · exact row7_260_3_s12
  · exact row7_260_3_s13
  · exact row7_260_3_s14
  · exact row7_260_3_s15
  · exact row7_260_3_s16
  · exact row7_260_3_s17
  · exact row7_260_3_s18
  · exact row7_260_3_s19
  · exact row7_260_3_s20
  · exact row7_260_3_s21
  · exact row7_260_3_s22
  · exact row7_260_3_s23
  · exact row7_260_3_s24
  · exact row7_260_3_s25
  · exact row7_260_3_s26
  · exact row7_260_3_s27
  · exact row7_260_3_s28
  · exact row7_260_3_s29
  · exact row7_260_3_s30
  · exact row7_260_3_s31
  · exact row7_260_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s0 : Sector 7 209 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s1 : Sector 7 209 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s2 : Sector 7 209 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s3 : Sector 7 209 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s4 : Sector 7 209 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s5 : Sector 7 209 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s6 : Sector 7 209 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s7 : Sector 7 209 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s8 : Sector 7 209 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s9 : Sector 7 209 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s10 : Sector 7 209 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s11 : Sector 7 209 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s12 : Sector 7 209 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s13 : Sector 7 209 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s14 : Sector 7 209 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s15 : Sector 7 209 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s16 : Sector 7 209 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s17 : Sector 7 209 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s18 : Sector 7 209 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s19 : Sector 7 209 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s20 : Sector 7 209 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s21 : Sector 7 209 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s22 : Sector 7 209 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s23 : Sector 7 209 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s24 : Sector 7 209 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s25 : Sector 7 209 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s26 : Sector 7 209 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s27 : Sector 7 209 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s28 : Sector 7 209 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s29 : Sector 7 209 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s30 : Sector 7 209 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s31 : Sector 7 209 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4_s32 : Sector 7 209 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_209_4 : Row 7 209 4 := from_sectors 7 209 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row7_209_4_s0
  · exact row7_209_4_s1
  · exact row7_209_4_s2
  · exact row7_209_4_s3
  · exact row7_209_4_s4
  · exact row7_209_4_s5
  · exact row7_209_4_s6
  · exact row7_209_4_s7
  · exact row7_209_4_s8
  · exact row7_209_4_s9
  · exact row7_209_4_s10
  · exact row7_209_4_s11
  · exact row7_209_4_s12
  · exact row7_209_4_s13
  · exact row7_209_4_s14
  · exact row7_209_4_s15
  · exact row7_209_4_s16
  · exact row7_209_4_s17
  · exact row7_209_4_s18
  · exact row7_209_4_s19
  · exact row7_209_4_s20
  · exact row7_209_4_s21
  · exact row7_209_4_s22
  · exact row7_209_4_s23
  · exact row7_209_4_s24
  · exact row7_209_4_s25
  · exact row7_209_4_s26
  · exact row7_209_4_s27
  · exact row7_209_4_s28
  · exact row7_209_4_s29
  · exact row7_209_4_s30
  · exact row7_209_4_s31
  · exact row7_209_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s0 : Sector 7 414 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s1 : Sector 7 414 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s2 : Sector 7 414 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s3 : Sector 7 414 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s4 : Sector 7 414 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s5 : Sector 7 414 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s6 : Sector 7 414 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s7 : Sector 7 414 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s8 : Sector 7 414 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s9 : Sector 7 414 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s10 : Sector 7 414 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s11 : Sector 7 414 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s12 : Sector 7 414 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s13 : Sector 7 414 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s14 : Sector 7 414 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s15 : Sector 7 414 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s16 : Sector 7 414 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s17 : Sector 7 414 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s18 : Sector 7 414 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s19 : Sector 7 414 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s20 : Sector 7 414 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s21 : Sector 7 414 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s22 : Sector 7 414 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s23 : Sector 7 414 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s24 : Sector 7 414 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s25 : Sector 7 414 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s26 : Sector 7 414 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s27 : Sector 7 414 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s28 : Sector 7 414 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s29 : Sector 7 414 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s30 : Sector 7 414 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s31 : Sector 7 414 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3_s32 : Sector 7 414 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_414_3 : Row 7 414 3 := from_sectors 7 414 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row7_414_3_s0
  · exact row7_414_3_s1
  · exact row7_414_3_s2
  · exact row7_414_3_s3
  · exact row7_414_3_s4
  · exact row7_414_3_s5
  · exact row7_414_3_s6
  · exact row7_414_3_s7
  · exact row7_414_3_s8
  · exact row7_414_3_s9
  · exact row7_414_3_s10
  · exact row7_414_3_s11
  · exact row7_414_3_s12
  · exact row7_414_3_s13
  · exact row7_414_3_s14
  · exact row7_414_3_s15
  · exact row7_414_3_s16
  · exact row7_414_3_s17
  · exact row7_414_3_s18
  · exact row7_414_3_s19
  · exact row7_414_3_s20
  · exact row7_414_3_s21
  · exact row7_414_3_s22
  · exact row7_414_3_s23
  · exact row7_414_3_s24
  · exact row7_414_3_s25
  · exact row7_414_3_s26
  · exact row7_414_3_s27
  · exact row7_414_3_s28
  · exact row7_414_3_s29
  · exact row7_414_3_s30
  · exact row7_414_3_s31
  · exact row7_414_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s0 : Sector 7 55 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s1 : Sector 7 55 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s2 : Sector 7 55 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s3 : Sector 7 55 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s4 : Sector 7 55 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s5 : Sector 7 55 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s6 : Sector 7 55 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s7 : Sector 7 55 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s8 : Sector 7 55 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s9 : Sector 7 55 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s10 : Sector 7 55 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s11 : Sector 7 55 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s12 : Sector 7 55 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s13 : Sector 7 55 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s14 : Sector 7 55 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s15 : Sector 7 55 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s16 : Sector 7 55 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s17 : Sector 7 55 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s18 : Sector 7 55 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s19 : Sector 7 55 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s20 : Sector 7 55 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s21 : Sector 7 55 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s22 : Sector 7 55 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s23 : Sector 7 55 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s24 : Sector 7 55 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s25 : Sector 7 55 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s26 : Sector 7 55 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s27 : Sector 7 55 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s28 : Sector 7 55 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s29 : Sector 7 55 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s30 : Sector 7 55 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s31 : Sector 7 55 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4_s32 : Sector 7 55 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row7_55_4 : Row 7 55 4 := from_sectors 7 55 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row7_55_4_s0
  · exact row7_55_4_s1
  · exact row7_55_4_s2
  · exact row7_55_4_s3
  · exact row7_55_4_s4
  · exact row7_55_4_s5
  · exact row7_55_4_s6
  · exact row7_55_4_s7
  · exact row7_55_4_s8
  · exact row7_55_4_s9
  · exact row7_55_4_s10
  · exact row7_55_4_s11
  · exact row7_55_4_s12
  · exact row7_55_4_s13
  · exact row7_55_4_s14
  · exact row7_55_4_s15
  · exact row7_55_4_s16
  · exact row7_55_4_s17
  · exact row7_55_4_s18
  · exact row7_55_4_s19
  · exact row7_55_4_s20
  · exact row7_55_4_s21
  · exact row7_55_4_s22
  · exact row7_55_4_s23
  · exact row7_55_4_s24
  · exact row7_55_4_s25
  · exact row7_55_4_s26
  · exact row7_55_4_s27
  · exact row7_55_4_s28
  · exact row7_55_4_s29
  · exact row7_55_4_s30
  · exact row7_55_4_s31
  · exact row7_55_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s0 : Sector 21 120 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s1 : Sector 21 120 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s2 : Sector 21 120 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s3 : Sector 21 120 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s4 : Sector 21 120 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s5 : Sector 21 120 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s6 : Sector 21 120 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s7 : Sector 21 120 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s8 : Sector 21 120 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s9 : Sector 21 120 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s10 : Sector 21 120 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s11 : Sector 21 120 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s12 : Sector 21 120 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s13 : Sector 21 120 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s14 : Sector 21 120 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s15 : Sector 21 120 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s16 : Sector 21 120 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s17 : Sector 21 120 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s18 : Sector 21 120 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s19 : Sector 21 120 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s20 : Sector 21 120 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s21 : Sector 21 120 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s22 : Sector 21 120 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s23 : Sector 21 120 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s24 : Sector 21 120 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s25 : Sector 21 120 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s26 : Sector 21 120 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s27 : Sector 21 120 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s28 : Sector 21 120 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s29 : Sector 21 120 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s30 : Sector 21 120 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s31 : Sector 21 120 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3_s32 : Sector 21 120 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_120_3 : Row 21 120 3 := from_sectors 21 120 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row21_120_3_s0
  · exact row21_120_3_s1
  · exact row21_120_3_s2
  · exact row21_120_3_s3
  · exact row21_120_3_s4
  · exact row21_120_3_s5
  · exact row21_120_3_s6
  · exact row21_120_3_s7
  · exact row21_120_3_s8
  · exact row21_120_3_s9
  · exact row21_120_3_s10
  · exact row21_120_3_s11
  · exact row21_120_3_s12
  · exact row21_120_3_s13
  · exact row21_120_3_s14
  · exact row21_120_3_s15
  · exact row21_120_3_s16
  · exact row21_120_3_s17
  · exact row21_120_3_s18
  · exact row21_120_3_s19
  · exact row21_120_3_s20
  · exact row21_120_3_s21
  · exact row21_120_3_s22
  · exact row21_120_3_s23
  · exact row21_120_3_s24
  · exact row21_120_3_s25
  · exact row21_120_3_s26
  · exact row21_120_3_s27
  · exact row21_120_3_s28
  · exact row21_120_3_s29
  · exact row21_120_3_s30
  · exact row21_120_3_s31
  · exact row21_120_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s0 : Sector 21 363 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s1 : Sector 21 363 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s2 : Sector 21 363 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s3 : Sector 21 363 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s4 : Sector 21 363 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s5 : Sector 21 363 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s6 : Sector 21 363 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s7 : Sector 21 363 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s8 : Sector 21 363 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s9 : Sector 21 363 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s10 : Sector 21 363 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s11 : Sector 21 363 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s12 : Sector 21 363 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s13 : Sector 21 363 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s14 : Sector 21 363 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s15 : Sector 21 363 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s16 : Sector 21 363 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s17 : Sector 21 363 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s18 : Sector 21 363 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s19 : Sector 21 363 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s20 : Sector 21 363 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s21 : Sector 21 363 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s22 : Sector 21 363 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s23 : Sector 21 363 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s24 : Sector 21 363 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s25 : Sector 21 363 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s26 : Sector 21 363 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s27 : Sector 21 363 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s28 : Sector 21 363 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s29 : Sector 21 363 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s30 : Sector 21 363 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s31 : Sector 21 363 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4_s32 : Sector 21 363 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_363_4 : Row 21 363 4 := from_sectors 21 363 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row21_363_4_s0
  · exact row21_363_4_s1
  · exact row21_363_4_s2
  · exact row21_363_4_s3
  · exact row21_363_4_s4
  · exact row21_363_4_s5
  · exact row21_363_4_s6
  · exact row21_363_4_s7
  · exact row21_363_4_s8
  · exact row21_363_4_s9
  · exact row21_363_4_s10
  · exact row21_363_4_s11
  · exact row21_363_4_s12
  · exact row21_363_4_s13
  · exact row21_363_4_s14
  · exact row21_363_4_s15
  · exact row21_363_4_s16
  · exact row21_363_4_s17
  · exact row21_363_4_s18
  · exact row21_363_4_s19
  · exact row21_363_4_s20
  · exact row21_363_4_s21
  · exact row21_363_4_s22
  · exact row21_363_4_s23
  · exact row21_363_4_s24
  · exact row21_363_4_s25
  · exact row21_363_4_s26
  · exact row21_363_4_s27
  · exact row21_363_4_s28
  · exact row21_363_4_s29
  · exact row21_363_4_s30
  · exact row21_363_4_s31
  · exact row21_363_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s0 : Sector 21 274 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s1 : Sector 21 274 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s2 : Sector 21 274 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s3 : Sector 21 274 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s4 : Sector 21 274 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s5 : Sector 21 274 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s6 : Sector 21 274 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s7 : Sector 21 274 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s8 : Sector 21 274 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s9 : Sector 21 274 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s10 : Sector 21 274 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s11 : Sector 21 274 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s12 : Sector 21 274 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s13 : Sector 21 274 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s14 : Sector 21 274 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s15 : Sector 21 274 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s16 : Sector 21 274 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s17 : Sector 21 274 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s18 : Sector 21 274 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s19 : Sector 21 274 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s20 : Sector 21 274 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s21 : Sector 21 274 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s22 : Sector 21 274 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s23 : Sector 21 274 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s24 : Sector 21 274 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s25 : Sector 21 274 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s26 : Sector 21 274 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s27 : Sector 21 274 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s28 : Sector 21 274 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s29 : Sector 21 274 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s30 : Sector 21 274 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s31 : Sector 21 274 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3_s32 : Sector 21 274 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_274_3 : Row 21 274 3 := from_sectors 21 274 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row21_274_3_s0
  · exact row21_274_3_s1
  · exact row21_274_3_s2
  · exact row21_274_3_s3
  · exact row21_274_3_s4
  · exact row21_274_3_s5
  · exact row21_274_3_s6
  · exact row21_274_3_s7
  · exact row21_274_3_s8
  · exact row21_274_3_s9
  · exact row21_274_3_s10
  · exact row21_274_3_s11
  · exact row21_274_3_s12
  · exact row21_274_3_s13
  · exact row21_274_3_s14
  · exact row21_274_3_s15
  · exact row21_274_3_s16
  · exact row21_274_3_s17
  · exact row21_274_3_s18
  · exact row21_274_3_s19
  · exact row21_274_3_s20
  · exact row21_274_3_s21
  · exact row21_274_3_s22
  · exact row21_274_3_s23
  · exact row21_274_3_s24
  · exact row21_274_3_s25
  · exact row21_274_3_s26
  · exact row21_274_3_s27
  · exact row21_274_3_s28
  · exact row21_274_3_s29
  · exact row21_274_3_s30
  · exact row21_274_3_s31
  · exact row21_274_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s0 : Sector 21 209 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s1 : Sector 21 209 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s2 : Sector 21 209 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s3 : Sector 21 209 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s4 : Sector 21 209 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s5 : Sector 21 209 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s6 : Sector 21 209 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s7 : Sector 21 209 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s8 : Sector 21 209 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s9 : Sector 21 209 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s10 : Sector 21 209 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s11 : Sector 21 209 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s12 : Sector 21 209 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s13 : Sector 21 209 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s14 : Sector 21 209 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s15 : Sector 21 209 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s16 : Sector 21 209 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s17 : Sector 21 209 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s18 : Sector 21 209 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s19 : Sector 21 209 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s20 : Sector 21 209 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s21 : Sector 21 209 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s22 : Sector 21 209 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s23 : Sector 21 209 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s24 : Sector 21 209 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s25 : Sector 21 209 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s26 : Sector 21 209 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s27 : Sector 21 209 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s28 : Sector 21 209 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s29 : Sector 21 209 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s30 : Sector 21 209 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s31 : Sector 21 209 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4_s32 : Sector 21 209 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_209_4 : Row 21 209 4 := from_sectors 21 209 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row21_209_4_s0
  · exact row21_209_4_s1
  · exact row21_209_4_s2
  · exact row21_209_4_s3
  · exact row21_209_4_s4
  · exact row21_209_4_s5
  · exact row21_209_4_s6
  · exact row21_209_4_s7
  · exact row21_209_4_s8
  · exact row21_209_4_s9
  · exact row21_209_4_s10
  · exact row21_209_4_s11
  · exact row21_209_4_s12
  · exact row21_209_4_s13
  · exact row21_209_4_s14
  · exact row21_209_4_s15
  · exact row21_209_4_s16
  · exact row21_209_4_s17
  · exact row21_209_4_s18
  · exact row21_209_4_s19
  · exact row21_209_4_s20
  · exact row21_209_4_s21
  · exact row21_209_4_s22
  · exact row21_209_4_s23
  · exact row21_209_4_s24
  · exact row21_209_4_s25
  · exact row21_209_4_s26
  · exact row21_209_4_s27
  · exact row21_209_4_s28
  · exact row21_209_4_s29
  · exact row21_209_4_s30
  · exact row21_209_4_s31
  · exact row21_209_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s0 : Sector 21 428 3 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s1 : Sector 21 428 3 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s2 : Sector 21 428 3 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s3 : Sector 21 428 3 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s4 : Sector 21 428 3 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s5 : Sector 21 428 3 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s6 : Sector 21 428 3 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s7 : Sector 21 428 3 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s8 : Sector 21 428 3 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s9 : Sector 21 428 3 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s10 : Sector 21 428 3 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s11 : Sector 21 428 3 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s12 : Sector 21 428 3 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s13 : Sector 21 428 3 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s14 : Sector 21 428 3 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s15 : Sector 21 428 3 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s16 : Sector 21 428 3 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s17 : Sector 21 428 3 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s18 : Sector 21 428 3 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s19 : Sector 21 428 3 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s20 : Sector 21 428 3 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s21 : Sector 21 428 3 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s22 : Sector 21 428 3 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s23 : Sector 21 428 3 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s24 : Sector 21 428 3 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s25 : Sector 21 428 3 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s26 : Sector 21 428 3 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s27 : Sector 21 428 3 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s28 : Sector 21 428 3 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s29 : Sector 21 428 3 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s30 : Sector 21 428 3 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s31 : Sector 21 428 3 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3_s32 : Sector 21 428 3 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_428_3 : Row 21 428 3 := from_sectors 21 428 3 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row21_428_3_s0
  · exact row21_428_3_s1
  · exact row21_428_3_s2
  · exact row21_428_3_s3
  · exact row21_428_3_s4
  · exact row21_428_3_s5
  · exact row21_428_3_s6
  · exact row21_428_3_s7
  · exact row21_428_3_s8
  · exact row21_428_3_s9
  · exact row21_428_3_s10
  · exact row21_428_3_s11
  · exact row21_428_3_s12
  · exact row21_428_3_s13
  · exact row21_428_3_s14
  · exact row21_428_3_s15
  · exact row21_428_3_s16
  · exact row21_428_3_s17
  · exact row21_428_3_s18
  · exact row21_428_3_s19
  · exact row21_428_3_s20
  · exact row21_428_3_s21
  · exact row21_428_3_s22
  · exact row21_428_3_s23
  · exact row21_428_3_s24
  · exact row21_428_3_s25
  · exact row21_428_3_s26
  · exact row21_428_3_s27
  · exact row21_428_3_s28
  · exact row21_428_3_s29
  · exact row21_428_3_s30
  · exact row21_428_3_s31
  · exact row21_428_3_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s0 : Sector 21 55 4 0 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s1 : Sector 21 55 4 14 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s2 : Sector 21 55 4 28 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s3 : Sector 21 55 4 42 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s4 : Sector 21 55 4 56 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s5 : Sector 21 55 4 70 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s6 : Sector 21 55 4 84 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s7 : Sector 21 55 4 98 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s8 : Sector 21 55 4 112 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s9 : Sector 21 55 4 126 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s10 : Sector 21 55 4 140 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s11 : Sector 21 55 4 154 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s12 : Sector 21 55 4 168 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s13 : Sector 21 55 4 182 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s14 : Sector 21 55 4 196 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s15 : Sector 21 55 4 210 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s16 : Sector 21 55 4 224 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s17 : Sector 21 55 4 238 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s18 : Sector 21 55 4 252 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s19 : Sector 21 55 4 266 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s20 : Sector 21 55 4 280 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s21 : Sector 21 55 4 294 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s22 : Sector 21 55 4 308 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s23 : Sector 21 55 4 322 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s24 : Sector 21 55 4 336 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s25 : Sector 21 55 4 350 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s26 : Sector 21 55 4 364 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s27 : Sector 21 55 4 378 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s28 : Sector 21 55 4 392 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s29 : Sector 21 55 4 406 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s30 : Sector 21 55 4 420 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s31 : Sector 21 55 4 434 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4_s32 : Sector 21 55 4 448 14 := by unfold Sector; decide +kernel
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
private theorem row21_55_4 : Row 21 55 4 := from_sectors 21 55 4 14 33 (by decide) (by decide) (fun j => by
  fin_cases j
  · exact row21_55_4_s0
  · exact row21_55_4_s1
  · exact row21_55_4_s2
  · exact row21_55_4_s3
  · exact row21_55_4_s4
  · exact row21_55_4_s5
  · exact row21_55_4_s6
  · exact row21_55_4_s7
  · exact row21_55_4_s8
  · exact row21_55_4_s9
  · exact row21_55_4_s10
  · exact row21_55_4_s11
  · exact row21_55_4_s12
  · exact row21_55_4_s13
  · exact row21_55_4_s14
  · exact row21_55_4_s15
  · exact row21_55_4_s16
  · exact row21_55_4_s17
  · exact row21_55_4_s18
  · exact row21_55_4_s19
  · exact row21_55_4_s20
  · exact row21_55_4_s21
  · exact row21_55_4_s22
  · exact row21_55_4_s23
  · exact row21_55_4_s24
  · exact row21_55_4_s25
  · exact row21_55_4_s26
  · exact row21_55_4_s27
  · exact row21_55_4_s28
  · exact row21_55_4_s29
  · exact row21_55_4_s30
  · exact row21_55_4_s31
  · exact row21_55_4_s32)
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem satisfied : Satisfied := satisfied_of_rows
  row3_7_3 row3_458_4 row3_10_3 row3_455_4 row3_11_3 row3_454_4 row3_14_3 row3_451_4 row3_35_3 row3_430_4 row3_38_3 row3_427_4 row3_49_3 row3_416_4 row3_52_3 row3_413_4 row3_55_3 row3_410_4 row3_58_3 row3_407_4 row3_77_3 row3_388_4 row3_91_3 row3_374_4 row3_94_3 row3_371_4 row3_121_3 row3_344_4 row3_124_3 row3_341_4 row3_133_3 row3_332_4 row3_136_3 row3_329_4 row7_106_3 row7_363_4 row7_260_3 row7_209_4 row7_414_3 row7_55_4 row21_120_3 row21_363_4 row21_274_3 row21_209_4 row21_428_3 row21_55_4
end Fonollosa462.Numeric
end

theorem OMA.solution : OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H4 :=
  Fonollosa462.Transfer.original Fonollosa462.Numeric.satisfied
