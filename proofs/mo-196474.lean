import OMAStatements.S_mo_196474
import Mathlib

open OMA.S_mo_196474
open scoped BigOperators

noncomputable section

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private abbrev K := ℚ_[3]
private abbrev O := ℤ_[3]
private abbrev V := Fin 3 → O
private abbrev W := Fin 3 → K
private abbrev D := Fin 3 → Kˣ
private abbrev red : O →+* ZMod 3 := PadicInt.toZMod
private def inside (plane : Bool) (z : V) : Prop :=
  if plane then ∑ i, red (z i) = 0 else ∀ i, red (z i) = red (z 0)

private def ints (plane : Bool) : Submodule O V where
  carrier := {z | inside plane z}
  zero_mem' := by cases plane <;> simp [inside]
  add_mem' := by
    intro x y hx hy
    cases plane
    · intro i
      change red (x i + y i) = red (x 0 + y 0)
      rw [map_add, map_add]
      exact congrArg₂ (· + ·) (hx i) (hy i)
    · change ∑ i, red (x i) = 0 at hx
      change ∑ i, red (y i) = 0 at hy
      change ∑ i, red (x i + y i) = 0
      simp [Finset.sum_add_distrib, hx, hy]
  smul_mem' := by
    intro c x hx
    cases plane
    · intro i
      change red (c * x i) = red (c * x 0)
      rw [map_mul, map_mul]
      exact congrArg (red c * ·) (hx i)
    · change ∑ i, red (x i) = 0 at hx
      change ∑ i, red (c * x i) = 0
      simp [← Finset.mul_sum, hx]

private def embed : V →ₗ[O] W where
  toFun z i := z i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem embed_apply (z : V) (i : Fin 3) : embed z i = (z i : K) := rfl

private def lat (plane : Bool) : Lattice 3 3 := (ints plane).map embed

private theorem embed_inj : Function.Injective embed := by
  intro a b h
  funext i
  exact Subtype.coe_injective (congrFun h i)

private theorem full_lat (b : Bool) : Full (lat b) := by
  constructor
  · unfold lat
    infer_instance
  · apply top_unique
    intro x _
    let L := Submodule.span K (lat b : Set W)
    have hs (i : Fin 3) : Pi.single i (1 : K) ∈ L := by
      have hmem : Pi.single i (3 : O) ∈ ints b := by
        change inside b (Pi.single i 3)
        have hred j : red ((Pi.single i (3 : O) : V) j) = 0 := by
          by_cases hh : j = i <;> simp [hh]
          change red ((3 : ℕ) : O) = 0
          rw [map_natCast]
          decide
        cases b <;> simp [inside, hred]
      have hp : embed (Pi.single i (3 : O)) ∈ L :=
        Submodule.subset_span (Submodule.mem_map.mpr ⟨_, hmem, rfl⟩)
      have he : (3 : K)⁻¹ • embed (Pi.single i (3 : O)) = Pi.single i (1 : K) := by
        funext j
        by_cases h : j = i <;> simp [embed_apply, h]
        change (3 : K)⁻¹ * 3 = 1
        exact inv_mul_cancel₀ (by norm_num)
      exact he ▸ L.smul_mem _ hp
    have hx : (∑ i : Fin 3, x i • Pi.single i (1 : K)) = x := by
      funext j
      simp [Pi.single_apply, Pi.smul_apply, Finset.sum_ite_eq]
    exact hx ▸ L.sum_mem (fun i _ => L.smul_mem _ (hs i))

private def unitTest (b : Bool) (i : Fin 3) : V :=
  if b then ![![1, -1, 0], ![0, 1, -1], ![-1, 0, 1]] i else 1

private theorem test_inside (b : Bool) (i : Fin 3) : inside b (unitTest b i) := by
  cases b
  · simp [inside, unitTest]
  · simp only [inside, if_true, Fin.sum_univ_three]
    fin_cases i
    · first | change red 1 + (red (-1) + red 0) = 0
            | change red 1 + red (-1) + red 0 = 0
      simp
    · first | change red 0 + (red 1 + red (-1)) = 0
            | change red 0 + red 1 + red (-1) = 0
      simp
    · first | change red (-1) + (red 0 + red 1) = 0
            | change red (-1) + red 0 + red 1 = 0
      simp

private theorem test_at (b : Bool) (i : Fin 3) : unitTest b i i = 1 := by
  cases b
  · rfl
  · fin_cases i <;> rfl

private def scale (u : D) (x : W) : W := fun i => (u i : K) * x i

private theorem scale_inv (u : D) (x : W) : scale u⁻¹ (scale u x) = x := by
  funext i
  simp [scale]

private theorem int_scale (u : D) (b b' : Bool) (h : Related u (lat b) (lat b')) :
    ∃ a a' : V, (∀ i, (a i : K) = (u i : K)) ∧
      (∀ i, (a' i : K) = ((u i)⁻¹ : K)) := by
  classical
  have hf (v : D) (c d : Bool) (hv : Related v (lat c) (lat d)) (i : Fin 3) :
      ∃ z : O, (z : K) = (v i : K) := by
    have hw : embed (unitTest c i) ∈ lat c := Submodule.mem_map.mpr ⟨_, test_inside c i, rfl⟩
    have hh := (hv _).mp hw
    obtain ⟨z, _, hz⟩ := Submodule.mem_map.mp hh
    refine ⟨z i, ?_⟩
    simpa [embed_apply, test_at] using congrFun hz i
  have hInv : Related u⁻¹ (lat b') (lat b) := by
    intro x
    have hh := (h (scale u⁻¹ x)).symm
    change scale u (scale u⁻¹ x) ∈ lat b' ↔ scale u⁻¹ x ∈ lat b at hh
    rw [show scale u (scale u⁻¹ x) = x from by simpa only [inv_inv] using scale_inv u⁻¹ x] at hh
    exact hh
  choose a ha using hf u b b' h
  choose a' ha' using hf u⁻¹ b' b hInv
  exact ⟨a, a', ha, by simpa only [Pi.inv_apply, Units.val_inv_eq_inv_val] using ha'⟩

private theorem scale_mem {u : D} {a : V} (ha : ∀ i, (a i : K) = (u i : K))
    (z : V) (b : Bool) :
    scale u (embed z) ∈ lat b ↔ inside b (a * z) := by
  have he : embed (a * z) = scale u (embed z) := by
    funext i
    simp [embed_apply, scale, Pi.mul_apply, PadicInt.coe_mul, ha]
  rw [← he]
  constructor
  · rintro ⟨v, hv, he⟩
    exact embed_inj he ▸ hv
  · exact fun h => Submodule.mem_map.mpr ⟨_, h, rfl⟩

private theorem preserving {a : V} (ha : ∀ i, red (a i) = red (a 0))
    (z : V) (b : Bool) (hz : inside b z) : inside b (a * z) := by
  cases b
  · intro i
    change red (a i * z i) = red (a 0 * z 0)
    rw [map_mul, map_mul, ha i, hz i]
  · change ∑ i, red (z i) = 0 at hz
    change ∑ i, red (a i * z i) = 0
    simp only [map_mul, ha]
    rw [← Finset.mul_sum, hz, mul_zero]

private theorem necessary {u : D} {a : V} (ha : ∀ i, (a i : K) = (u i : K))
    (b : Bool) (h : Related u (lat b) (lat b)) :
    ∀ i, red (a i) = red (a 0) := by
  cases b
  · have hm : embed (1 : V) ∈ lat false := ⟨1, fun _ => rfl, rfl⟩
    have hh := (scale_mem ha 1 false).mp ((h _).mp hm)
    simpa [inside] using hh
  · have hh (i : Fin 3) : inside true (a * unitTest true i) := by
      apply (scale_mem ha _ true).mp
      exact (h _).mp (Submodule.mem_map.mpr ⟨_,test_inside true i,rfl⟩)
    have h0 := hh 0
    have h1 := hh 1
    change ∑ j, red (a j * unitTest true 0 j) = 0 at h0
    change ∑ j, red (a j * unitTest true 1 j) = 0 at h1
    simp [Fin.sum_univ_three, unitTest] at h0 h1
    have e01 : red (a 0) = red (a 1) := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
    have e12 : red (a 1) = red (a 2) := eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h1)
    intro i
    fin_cases i <;> simp [← e01, ← e12]

private theorem stabilizes {u : D} {a a' : V}
    (ha : ∀ i, (a i : K) = (u i : K)) (ha' : ∀ i, (a' i : K) = ((u i)⁻¹ : K))
    (he : ∀ i, red (a i) = red (a 0)) (b : Bool) : Related u (lat b) (lat b) := by
  have hunit (i : Fin 3) : red (a i) * red (a' i) = 1 := by
    rw [← map_mul, ← map_one red]
    congr 1
    apply Subtype.coe_injective
    simp [PadicInt.coe_mul, ha, ha']
  have hne : red (a 0) ≠ 0 := by
    intro h
    simpa [h] using hunit 0
  have hinv i : red (a' i) = red (a' 0) := by
    apply mul_left_cancel₀ hne
    rw [← he i, hunit i, he i, hunit 0]
  have haInv : ∀ i, (a' i : K) = ((u⁻¹) i : K) := by simpa using ha'
  intro x
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact (scale_mem ha z b).mpr (preserving he z b hz)
  · intro h
    obtain ⟨z,hz,hr⟩ := Submodule.mem_map.mp h
    have hh := (scale_mem (u := u⁻¹) haInv z b).mpr (preserving hinv z b hz)
    change embed z = scale u x at hr
    rw [hr, scale_inv] at hh
    exact hh

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_196474.main) := by
  intro h
  have hs (u : D) (b c : Bool) (hr : Related u (lat b) (lat b)) :
      Related u (lat c) (lat c) := by
    obtain ⟨a,a',ha,ha'⟩ := int_scale u b b hr
    exact stabilizes ha ha' (necessary ha b hr) c
  obtain ⟨u,hrel⟩ := h 3 (by decide) 3 (lat false) (lat true)
    (full_lat false) (full_lat true) (fun u => ⟨hs u false true, hs u true false⟩)
  obtain ⟨a,a',ha,ha'⟩ := int_scale u false true hrel
  let z := unitTest true 0
  have hz : embed z ∈ lat true := ⟨_,test_inside true 0,rfl⟩
  have hy : scale u⁻¹ (embed z) ∈ lat false := by
    apply (hrel _).mpr
    change scale u (scale u⁻¹ (embed z)) ∈ lat true
    rw [show scale u (scale u⁻¹ (embed z)) = embed z from by
      simpa only [inv_inv] using scale_inv u⁻¹ (embed z)]
    exact hz
  have haInv : ∀ i, (a' i : K) = ((u⁻¹) i : K) := by simpa using ha'
  have hf := (scale_mem (u := u⁻¹) haInv z false).mp hy (2 : Fin 3)
  change red (a' 2 * z 2) = red (a' 0 * z 0) at hf
  have hz2 : z 2 = 0 := rfl
  have hz0 : z 0 = 1 := rfl
  rw [hz2, hz0] at hf
  have hb : a 0 * a' 0 = 1 := by
    apply Subtype.coe_injective
    simp [PadicInt.coe_mul, ha, ha']
  have hr := congrArg red hb
  have hzred : red (a' 0) = 0 := by simpa using hf.symm
  simp [hzred] at hr
