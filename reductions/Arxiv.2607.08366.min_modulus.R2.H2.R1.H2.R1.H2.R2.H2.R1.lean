import OMAReductions.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Two affine normal forms for nine residues modulo 390

When a difference has gcd three with the modulus, translating and scaling
fix two residues at zero and three. Otherwise generation provides a difference
with gcd five or fifteen. At that pivot a collision-free set has a third
residue outside the multiples of five. Four units fixing the pivot and the
reflection interchanging the first two residues reduce this third residue to
one of three representatives for each pivot. The first three implications distinguish the number of residues outside
the zero class modulo three. Together with the six-triple implication they imply the projected subset-sum capacity bound.

The affine change of variables follows the public modulus-330 certificate by
@jacklarmer, commit 3d78218a7eb718b84749c55e53b8e3080a82ba90.
-/

open Finset

namespace OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1

/-- At most two residues lie outside the zero class modulo three. -/
def H1 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 →
    (B.filter fun x => x.val % 3 ≠ 0).card ≤ 2 →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

/-- Exactly three residues lie outside the zero class modulo three. -/
def H2 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → 0 ∈ B → 3 ∈ B →
    (B.filter fun x => x.val % 3 ≠ 0).card = 3 →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

/-- At least four residues lie outside the zero class modulo three. -/
def H3 : Prop :=
  ∀ B : Finset (ZMod 390), B.card = 9 → 0 ∈ B → 3 ∈ B →
    (∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y-x)) →
    4 ≤ (B.filter fun x => x.val % 3 ≠ 0).card →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

/-- Six triples cover the branch with every pair difference nonunit modulo 130. -/
def H4 : Prop :=
  ∀ (g : ℕ) (b : ZMod 390), ((g = 5 ∧ b ∈ ({96, 226, 356} : Finset (ZMod 390))) ∨
     (g = 15 ∧ b ∈ ({106, 236, 366} : Finset (ZMod 390)))) →
    ∀ B : Finset (ZMod 390), B.card = 9 → 0 ∈ B → (g : ZMod 390) ∈ B → b ∈ B →
    (∀ x ∈ B, ∀ y ∈ B, (y-x).val.gcd 130 ≠ 1) →
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧
      (∑ x ∈ S, (x-a)) = ∑ x ∈ T, (x-a)

theorem gcd_of_val_mod (k n : ℕ) : (k % n).gcd n = k.gcd n :=
  Nat.ModEq.gcd_eq (show k % n ≡ k [MOD n] by simp [Nat.ModEq])

theorem gcd_preserved (u : (ZMod 390)ˣ) (z : ZMod 390) : ((u : ZMod 390)*z).val.gcd 390 = z.val.gcd 390 := by
  rw [ZMod.val_mul, gcd_of_val_mod]
  exact Nat.Coprime.gcd_mul_left_cancel z.val (ZMod.val_coe_unit_coprime u)

theorem unit_scale_gcd390 (z : ZMod 390) : ∃ u : (ZMod 390)ˣ, (u : ZMod 390)*z = (z.val.gcd 390 : ZMod 390) := by
  obtain ⟨d, hd, _, ⟨u, rfl⟩, hz⟩ := ZMod.eq_unit_mul_divisor z
  have hg : z.val.gcd 390 = d := by
    rw [hz, gcd_preserved, ZMod.val_natCast, gcd_of_val_mod, Nat.gcd_eq_left hd]
  refine ⟨u⁻¹, ?_⟩
  rw [hg, hz, ← mul_assoc]
  simp

theorem gcd130_scale (u : (ZMod 390)ˣ) (x : ZMod 390) :
    ((u : ZMod 390)*x).val.gcd 130 = x.val.gcd 130 := by
  have reduce (k : ℕ) : (k%390).gcd 130 = k.gcd 130 := Nat.ModEq.gcd_eq
    (show (k%390) ≡ k [MOD 130] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 130 ∣ 390)])
  rw [ZMod.val_mul, reduce]
  exact Nat.Coprime.gcd_mul_left_cancel x.val
    ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 130 ∣ 390))

theorem generates_nonzero {K : Type*} [Ring K] [Nontrivial K] (f : ZMod 390 →+* K)
    (A : Finset (ZMod 390)) (hg : AddSubgroup.closure (A : Set (ZMod 390)) = ⊤) : ∃ x ∈ A, f x ≠ 0 := by
  by_contra! none
  have hk : AddSubgroup.closure (A : Set (ZMod 390)) ≤ f.toAddMonoidHom.ker :=
    (AddSubgroup.closure_le _).mpr (fun x hx => none x hx)
  rw [hg] at hk
  have bad := hk (show (1 : ZMod 390) ∈ (⊤ : AddSubgroup (ZMod 390)) from trivial)
  change f 1 = 0 at bad
  simp at bad

theorem cross_pair (A : Finset (ZMod 390)) (h0 : 0 ∈ A)
    (hg : AddSubgroup.closure (A : Set (ZMod 390)) = ⊤) :
    ∃ a ∈ A, ∃ b ∈ A, (ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2)) (b-a) ≠ 0 ∧ (ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)) (b-a) ≠ 0 := by
  let _ : Nontrivial (ZMod 13) := ⟨⟨0,1,by decide⟩⟩
  obtain ⟨y,hy,hy2⟩ := generates_nonzero (ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2)) A hg
  obtain ⟨z,hz,hz13⟩ := generates_nonzero (ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)) A hg
  by_cases hy13 : (ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)) y = 0
  · by_cases hz2 : (ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2)) z = 0
    · refine ⟨y,hy,z,hz,?_,?_⟩
      · simpa [map_sub,hz2] using hy2
      · simpa [map_sub,hy13] using hz13
    · exact ⟨0,h0,z,hz,by simpa using hz2,by simpa using hz13⟩
  · exact ⟨0,h0,y,hy,by simpa using hy2,by simpa using hy13⟩

theorem pivot_values (z : ZMod 390) (h2 : (ZMod.castHom (by decide : 2 ∣ 390) (ZMod 2)) z ≠ 0) (h13 : (ZMod.castHom (by decide : 13 ∣ 390) (ZMod 13)) z ≠ 0)
    (hc : z.val.gcd 130 ≠ 1) : z.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by
  have check : ∀ i : Fin 390, i.val%2 ≠ 0 → i.val%13 ≠ 0 → i.val.gcd 130 ≠ 1 →
      i.val.gcd 390 ∈ ({5,15} : Finset ℕ) := by decide +kernel
  have nz {k : ℕ} [NeZero k] (hd : k ∣ 390) (h : ZMod.castHom hd (ZMod k) z ≠ 0) :
      z.val%k ≠ 0 := by
    intro hz
    apply h
    rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff]
    exact Nat.dvd_iff_mod_eq_zero.mpr hz
  exact check ⟨z.val,z.val_lt⟩ (nz _ h2) (nz _ h13) hc

theorem gcd130_ne_one {z : ZMod 390} (hn : ¬ IsUnit z) (h3 : z.val.gcd 390 ≠ 3) :
    z.val.gcd 130 ≠ 1 := by
  have table : ∀ i : Fin 390, i.val.gcd 390 ≠ 1 → i.val.gcd 390 ≠ 3 → i.val.gcd 130 ≠ 1 := by
    decide +kernel
  apply table ⟨z.val,z.val_lt⟩ _ h3
  intro hcop
  apply hn
  simpa only [ZMod.natCast_zmod_val] using (ZMod.isUnit_iff_coprime z.val 390).mpr hcop

set_option maxHeartbeats 3200000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2.H2 := by
  intro few three many six A size zero generates nonunit
  let centeredSum (a : ZMod 390) (S : Finset (ZMod 390)) : ZMod 390 := ∑ x ∈ S, (x-a)
  let Collision (B : Finset (ZMod 390)) : Prop :=
    ∃ a ∈ B, ∃ S ⊆ B.erase a, ∃ T ⊆ B.erase a, S ≠ T ∧ centeredSum a S = centeredSum a T
  let OverCapacity (A : Finset (ZMod 390)) : Prop :=
    ∃ a ∈ A, ∃ d : ℕ, 0 < d ∧ d ∣ 390 ∧ ∃ r < d,
      390 / d < ((A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)).card
  let Compatible (A : Finset (ZMod 390)) : Prop := ∀ x ∈ A, ∀ y ∈ A, (y-x).val.gcd 130 ≠ 1
  let ThirdSeed (g : ℕ) (b : ZMod 390) : Prop :=
    (g = 5 ∧ b ∈ ({96, 226, 356} : Finset (ZMod 390))) ∨
    (g = 15 ∧ b ∈ ({106, 236, 366} : Finset (ZMod 390)))
  let pivotUnit (i : Fin 4) : (ZMod 390)ˣ :=
    match i with
    | 0 => 1
    | 1 => ZMod.unitOfCoprime 79 (by decide)
    | 2 => ZMod.unitOfCoprime 157 (by decide)
    | 3 => ZMod.unitOfCoprime 313 (by decide)
  let affineEquiv (u : (ZMod 390)ˣ) (t : ZMod 390) : ZMod 390 ≃ (ZMod 390) :=
    { toFun := fun x => (u : ZMod 390) * (x - t)
      invFun := fun y => (↑u⁻¹ : ZMod 390) * y + t
      left_inv := fun x => by simp [← mul_assoc]
      right_inv := fun y => by simp [← mul_assoc] }
  have collision_map_of_difference (e : ZMod 390 ≃ (ZMod 390)) (m : ZMod 390)
      (he : ∀ x a, e x - e a = m * (x-a)) {A : Finset (ZMod 390)} (h : Collision A) :
      Collision (A.map e.toEmbedding) := by
    obtain ⟨a,ha,S,hS,T,hT,hne,hs⟩ := h
    have center (X : Finset (ZMod 390)) :
        centeredSum (e a) (X.map e.toEmbedding) = m * centeredSum a X := by
      simp only [centeredSum, Finset.sum_map, Equiv.coe_toEmbedding, he, Finset.mul_sum]
    refine ⟨e a, Finset.mem_map_of_mem _ ha, S.map e.toEmbedding, ?_,
      T.map e.toEmbedding, ?_, fun eq => hne (Finset.map_inj.mp eq), ?_⟩
    · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
        (Finset.map_subset_map.mpr hS : S.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
    · simpa only [Finset.map_erase, Equiv.coe_toEmbedding] using
        (Finset.map_subset_map.mpr hT : T.map e.toEmbedding ⊆ (A.erase a).map e.toEmbedding)
    · rw [center, center, hs]
  have collision_affine (u : (ZMod 390)ˣ) (t : ZMod 390) (A : Finset (ZMod 390)) :
      Collision (A.map (affineEquiv u t).toEmbedding) ↔ Collision A := by
    let e := affineEquiv u t
    constructor
    · intro h
      have he (x a : ZMod 390) : e.symm x - e.symm a = (↑u⁻¹ : ZMod 390) * (x-a) := by
        change _ * x + t - (_ * a + t) = _; ring
      have back := collision_map_of_difference e.symm _ he h
      have restore : (A.map e.toEmbedding).map e.symm.toEmbedding = A := by
        ext x
        simp
      rwa [restore] at back
    · apply collision_map_of_difference e (u : ZMod 390)
      intro x a
      change _ * (x-t) - _ * (a-t) = _; ring
  have overCapacity_of_collision {A : Finset (ZMod 390)} (h : Collision A) : OverCapacity A := by
    obtain ⟨a,ha,S,hS,T,hT,hne,he⟩ := h
    let r := (centeredSum a S).val
    refine ⟨a,ha,390,by decide,dvd_refl _,r,(centeredSum a S).val_lt,?_⟩
    have smem : S ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 390 = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS,Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
    have tmem : T ∈ (A.erase a).powerset.filter (fun U => (centeredSum a U).val % 390 = r) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hT,he ▸ Nat.mod_eq_of_lt (ZMod.val_lt _)⟩
    exact Finset.one_lt_card.mpr ⟨S,smem,T,tmem,hne⟩
  have collision_of_overCapacity {A : Finset (ZMod 390)} (overflow : OverCapacity A) : Collision A := by
    classical
    rcases overflow with ⟨a,ha,d,hd,hdvd,r,_,large⟩
    let P := (A.erase a).powerset.filter (fun S => (centeredSum a S).val % d = r)
    have less : (Finset.range (390/d)).card < P.card := by simpa only [Finset.card_range] using large
    have onto : Set.MapsTo (fun S => (centeredSum a S).val/d) (↑P) (↑(Finset.range (390/d))) := by
      intro S _
      apply Finset.mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul hd).mpr
      rw [Nat.div_mul_cancel hdvd]
      exact ZMod.val_lt _
    obtain ⟨S,hs,T,ht,hne,quot⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to less onto
    obtain ⟨hS,rs⟩ := Finset.mem_filter.mp hs
    obtain ⟨hT,rt⟩ := Finset.mem_filter.mp ht
    refine ⟨a,ha,S,Finset.mem_powerset.mp hS,T,Finset.mem_powerset.mp hT,hne,ZMod.val_injective 390 ?_⟩
    have mult := congrArg (fun i : ℕ => d*i) quot
    have ds := Nat.div_add_mod (centeredSum a S).val d
    have dt := Nat.div_add_mod (centeredSum a T).val d
    change d*((centeredSum a S).val/d) = d*((centeredSum a T).val/d) at mult
    change (centeredSum a S).val % d = r at rs
    change (centeredSum a T).val % d = r at rt
    omega
  have collision_of_two_pivots
      (checked : ∀ g ∈ ({5,15} : Finset ℕ), ∀ B : Finset (ZMod 390), B.card=9 →
        0∈B → (g : ZMod 390)∈B → Compatible B → Collision B)
      (A : Finset (ZMod 390)) (hc : A.card=9) (h0 : 0∈A)
      (hg : AddSubgroup.closure (A : Set (ZMod 390)) = ⊤) (hA : Compatible A) : Collision A := by
    obtain ⟨a,ha,b,hb,h2,h13⟩ := cross_pair A h0 hg
    have hp := pivot_values (b-a) h2 h13 (hA a ha b hb)
    obtain ⟨u,hu⟩ := unit_scale_gcd390 (b-a)
    let e := affineEquiv u a
    apply (collision_affine u a A).mp
    apply checked ((b-a).val.gcd 390) hp (A.map e.toEmbedding) (by simpa using hc)
    · exact mem_map.mpr ⟨a,ha,by change (u:(ZMod 390))*(a-a)=0; simp⟩
    · exact mem_map.mpr ⟨b,hb,hu⟩
    · intro i hi j hj
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hi
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hj
      change ((u:(ZMod 390))*(z-a)-(u:(ZMod 390))*(x-a)).val.gcd 130 ≠ 1
      have eq : (u:(ZMod 390))*(z-a)-(u:(ZMod 390))*(x-a) = (u:(ZMod 390))*(z-x) := by ring
      rw [eq, gcd130_scale]
      exact hA x hx z hz
  have compatible_affine (u : (ZMod 390)ˣ) (t : ZMod 390) {B : Finset (ZMod 390)} (hB : Compatible B) :
      Compatible (B.map (affineEquiv u t).toEmbedding) := by
    intro i hi j hj
    obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hi
    obtain ⟨z,hz,rfl⟩ := Finset.mem_map.mp hj
    change ((u:(ZMod 390))*(z-t)-(u:(ZMod 390))*(x-t)).val.gcd 130 ≠ 1
    have eq : (u:(ZMod 390))*(z-t)-(u:(ZMod 390))*(x-t) = (u:(ZMod 390))*(z-x) := by ring
    have reduce (k : ℕ) : (k%390).gcd 130 = k.gcd 130 := Nat.ModEq.gcd_eq
      (show (k%390) ≡ k [MOD 130] by simp only [Nat.ModEq, Nat.mod_mod_of_dvd _ (by decide : 130 ∣ 390)])
    rw [eq, ZMod.val_mul, reduce, Nat.Coprime.gcd_mul_left_cancel _ ((ZMod.val_coe_unit_coprime u).of_dvd_right (by decide : 130 ∣ 390))]
    exact hB x hx z hz
  have exists_outside_five {B : Finset (ZMod 390)} (hc : B.card = 9) (h0 : 0 ∈ B)
      (unique : ¬ Collision B) : ∃ z ∈ B, z.val % 5 ≠ 0 := by
    classical
    by_contra! none
    apply unique
    apply collision_of_overCapacity
    refine ⟨0,h0,5,by decide,by decide,0,by decide,?_⟩
    let f := ZMod.castHom (by decide : 5 ∣ 390) (ZMod 5)
    have castzero (x : ZMod 390) : f x = 0 ↔ x.val % 5 = 0 := by
      change ZMod.castHom _ (ZMod 5) x = 0 ↔ _
      rw [ZMod.castHom_apply, ZMod.cast_eq_val, ZMod.natCast_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
    have allsum (S : Finset (ZMod 390)) (hS : S ⊆ B.erase 0) : (centeredSum 0 S).val % 5 = 0 := by
      apply (castzero _).mp
      simp only [centeredSum, sub_zero, map_sum]
      apply Finset.sum_eq_zero
      exact fun x hx => (castzero x).mpr (none x (Finset.mem_of_mem_erase (hS hx)))
    have eq : (B.erase 0).powerset.filter (fun S => (centeredSum 0 S).val % 5 = 0) =
        (B.erase 0).powerset := by
      apply Finset.filter_true_of_mem
      exact fun S hS => allsum S (Finset.mem_powerset.mp hS)
    rw [eq, Finset.card_powerset, Finset.card_erase_of_mem h0, hc]
    decide
  have pivotUnit_fix {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) (i : Fin 4) :
      (pivotUnit i : ZMod 390) * (g : ZMod 390) = (g : ZMod 390) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> fin_cases i <;> simp only [pivotUnit] <;> decide
  have third_orbit {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ)) :
      ∀ z : ZMod 390, z.val % 5 ≠ 0 → z.val.gcd 130 ≠ 1 → (z - (g : ZMod 390)).val.gcd 130 ≠ 1 →
        ∃ i : Fin 4, ThirdSeed g ((pivotUnit i : ZMod 390) * z) ∨
          ThirdSeed g ((pivotUnit i : ZMod 390) * ((g : ZMod 390) - z)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> simp only [ThirdSeed, pivotUnit] <;> decide +kernel
  have normalize_third_point {g : ℕ} (hg : g ∈ ({5, 15} : Finset ℕ))
      {B : Finset (ZMod 390)} (h0 : 0 ∈ B) (hp : (g : ZMod 390) ∈ B) (compatible : Compatible B)
      {z : ZMod 390} (hz : z ∈ B) (h5 : z.val % 5 ≠ 0) :
      ∃ (u : (ZMod 390)ˣ) (t b : ZMod 390), ThirdSeed g b ∧
        0 ∈ B.map (affineEquiv u t).toEmbedding ∧
        (g : ZMod 390) ∈ B.map (affineEquiv u t).toEmbedding ∧
        b ∈ B.map (affineEquiv u t).toEmbedding := by
    have hc : z.val.gcd 130 ≠ 1 := by simpa using compatible 0 h0 z hz
    obtain ⟨i, hi | hi⟩ := third_orbit hg z h5 hc (compatible _ hp z hz)
    · let u := pivotUnit i
      refine ⟨u, 0, (u : ZMod 390) * z, hi, ?_, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨0, h0, by simp [affineEquiv]⟩
      · exact Finset.mem_map.mpr ⟨g, hp, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
      · exact Finset.mem_map.mpr ⟨z, hz, by simp [affineEquiv]⟩
    · let u := pivotUnit i
      refine ⟨-u, g, (u : ZMod 390) * ((g : ZMod 390) - z), hi, ?_, ?_, ?_⟩
      · exact Finset.mem_map.mpr ⟨g, hp, by simp [affineEquiv]⟩
      · exact Finset.mem_map.mpr ⟨0, h0, by simpa [affineEquiv, u] using pivotUnit_fix hg i⟩
      · refine Finset.mem_map.mpr ⟨z, hz, ?_⟩
        change (-u : (ZMod 390)ˣ).val * (z - (g : ZMod 390)) = (u : ZMod 390) * ((g : ZMod 390) - z)
        rw [Units.val_neg]
        ring
  have collision_of_six_triples
      (checked : ∀ g b, ThirdSeed g b → ∀ B : Finset (ZMod 390), B.card=9 →
        0∈B → (g : ZMod 390)∈B → b∈B → Compatible B → Collision B)
      (A : Finset (ZMod 390)) (hc : A.card=9) (h0 : 0∈A)
      (hg : AddSubgroup.closure (A : Set (ZMod 390)) = ⊤) (hA : Compatible A) : Collision A := by
    apply collision_of_two_pivots _ A hc h0 hg hA
    intro g hp B size zero pivot compatible
    by_contra unique
    obtain ⟨z,hz,h5⟩ := exists_outside_five size zero unique
    obtain ⟨u,t,b,hb,h0',hg',hb'⟩ := normalize_third_point hp zero pivot compatible hz h5
    apply unique
    apply (collision_affine u t B).mp
    exact checked g b hb _ (by simpa using size) h0' hg' hb' (compatible_affine u t compatible)
  apply overCapacity_of_collision
  by_cases ex : ∃ a ∈ A, ∃ b ∈ A, (b-a).val.gcd 390 = 3
  · obtain ⟨a,ha,b,hb,hg⟩ := ex
    obtain ⟨u, hu⟩ := unit_scale_gcd390 (b-a)
    let e := affineEquiv u a
    let B := A.map e.toEmbedding
    have h0 : 0 ∈ B := Finset.mem_map.mpr ⟨a, ha, by change (u : ZMod 390) * (a-a) = 0; simp⟩
    have h3 : 3 ∈ B := Finset.mem_map.mpr ⟨b, hb, by
      change (u : ZMod 390) * (b-a) = 3
      simpa only [hg, Nat.cast_ofNat] using hu⟩
    have hcard : B.card = 9 := (Finset.card_map _).trans size
    have transformed : ∀ x ∈ B, ∀ y ∈ B, ¬ IsUnit (y-x) := by
      intro x hx y hy
      obtain ⟨x',hx',rfl⟩ := Finset.mem_map.mp hx
      obtain ⟨y',hy',rfl⟩ := Finset.mem_map.mp hy
      change ¬ IsUnit ((u : ZMod 390)*(y'-a) - (u : ZMod 390)*(x'-a))
      rw [show (u : ZMod 390)*(y'-a) - (u : ZMod 390)*(x'-a) = (u : ZMod 390)*(y'-x') by ring]
      intro h
      apply nonunit x' hx' y' hy'
      simpa only [← mul_assoc, Units.inv_mul, one_mul] using (u⁻¹).isUnit.mul h
    apply (collision_affine u a A).mp
    let outside := (B.filter fun x => x.val % 3 ≠ 0).card
    by_cases hle : outside ≤ 2
    · exact few B hcard hle
    by_cases heq : outside = 3
    · exact three B hcard h0 h3 heq
    exact many B hcard h0 h3 transformed (show 4 ≤ outside by omega)
  · apply collision_of_six_triples six A size zero generates
    intro a ha b hb
    exact gcd130_ne_one (nonunit a ha b hb) (fun eq => ex ⟨a,ha,b,hb,eq⟩)

end OMA.R_Arxiv_2607_08366_min_modulus_R2_H2_R1_H2_R1_H2_R2_H2_R1
