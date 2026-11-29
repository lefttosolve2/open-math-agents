import OMAStatements.S_mo_506902
import Mathlib

namespace P506902

structure H where
  x : ZMod 3
  y : ZMod 3
  z : ZMod 3

lemma hext {u v : H} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

instance : Mul H := ⟨fun u v => ⟨u.x + v.x, u.y + v.y, u.z + v.z + (u.x * v.y - u.y * v.x)⟩⟩
instance : One H := ⟨⟨0, 0, 0⟩⟩
instance : Inv H := ⟨fun u => ⟨-u.x, -u.y, -u.z⟩⟩

@[simp] lemma mul_c (u v : H) :
    (u * v).x = u.x + v.x ∧ (u * v).y = u.y + v.y ∧
      (u * v).z = u.z + v.z + (u.x * v.y - u.y * v.x) := ⟨rfl, rfl, rfl⟩
@[simp] lemma one_c : (1 : H).x = 0 ∧ (1 : H).y = 0 ∧ (1 : H).z = 0 := ⟨rfl, rfl, rfl⟩
@[simp] lemma inv_c (u : H) : u⁻¹.x = -u.x ∧ u⁻¹.y = -u.y ∧ u⁻¹.z = -u.z := ⟨rfl, rfl, rfl⟩

instance : Group H := Group.ofLeftAxioms
  (fun _ _ _ => hext (by simp; ring) (by simp; ring) (by simp; ring))
  (fun _ => hext (by simp) (by simp) (by simp))
  (fun _ => hext (by simp) (by simp) (by simp; ring))

instance : Finite H := Finite.of_injective (fun u => (u.x, u.y, u.z)) fun _ _ h =>
  hext (congrArg Prod.fst h) (congrArg (·.2.1) h) (congrArg (·.2.2) h)

instance : Nontrivial H := ⟨⟨⟨1, 0, 0⟩, 1, fun h => one_ne_zero (congrArg H.x h)⟩⟩

instance : Group.IsSolvable H := Group.isSolvable_of_ker_le_range
  ({ toFun := fun t : Multiplicative (ZMod 3) => ⟨0, 0, t.toAdd⟩
     map_one' := rfl
     map_mul' := fun _ _ => hext (by simp) (by simp) (by simp) } : Multiplicative (ZMod 3) →* H)
  ({ toFun := fun u : H => Multiplicative.ofAdd (u.x, u.y)
     map_one' := rfl
     map_mul' := fun _ _ => rfl } : H →* Multiplicative (ZMod 3 × ZMod 3))
  fun u hu => by
    change (u.x, u.y) = ((0, 0) : ZMod 3 × ZMod 3) at hu
    exact ⟨.ofAdd u.z, hext (congrArg Prod.fst hu).symm (congrArg Prod.snd hu).symm rfl⟩

def rot : H ≃ H := ⟨fun u => ⟨u.z, u.x, u.y⟩, fun u => ⟨u.y, u.z, u.x⟩,
  fun ⟨_, _, _⟩ => rfl, fun ⟨_, _, _⟩ => rfl⟩

def refl : H ≃ H := ⟨fun u => ⟨u.x, u.y, -u.z⟩, fun u => ⟨u.x, u.y, -u.z⟩,
  fun _ => hext rfl rfl (neg_neg _), fun _ => hext rfl rfl (neg_neg _)⟩

end P506902

open P506902 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_506902.main) := by
  intro h
  obtain ⟨K, hK, hcomm, hinv⟩ := h H
  have sw (u v : H) : u * v * u = ⟨u.x + v.x + u.x, u.y + v.y + u.y, u.z + v.z + u.z⟩ :=
    hext rfl rfl (by simp; ring)
  have hrot (u : H) (hu : u ∈ K) : rot u ∈ K := by
    change rot u ∈ (K : Set H)
    rw [← hinv rot rot.bijective fun x y => by rw [sw, sw]; rfl]
    exact ⟨u, hu, rfl⟩
  have hrefl (u : H) (hu : u ∈ K) : refl u ∈ K := by
    change refl u ∈ (K : Set H)
    rw [← hinv refl refl.bijective fun x y => by rw [sw, sw]; exact hext rfl rfl (by dsimp [refl]; ring)]
    exact ⟨u, hu, rfl⟩
  obtain ⟨u, hu⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK
  obtain ⟨v, hv, hz⟩ : ∃ v ∈ K, v.z ≠ 0 := by
    by_cases hz : u.1.z = 0
    · by_cases hy : u.1.y = 0
      · exact ⟨rot (rot u), hrot _ (hrot _ u.2), fun hx => hu (Subtype.ext (hext hx hy hz))⟩
      · exact ⟨rot u, hrot _ u.2, hy⟩
    · exact ⟨u, u.2, hz⟩
  let t := v.z + v.z
  have ht : t ≠ 0 := by rw [show t = 2 * v.z by ring]; exact mul_ne_zero (by decide) hz
  have hc : (⟨0, 0, t⟩ : H) ∈ K := by
    convert K.mul_mem hv (K.inv_mem (hrefl v hv)) using 1
    exact hext (by simp [refl]) (by simp [refl]) (by simp [refl, t]; ring)
  have hc2 := hcomm _ (hrot _ hc) _ (hrot _ (hrot _ hc))
  have h0 : (2 : ZMod 3) * (t * t) = 0 := by
    have := congrArg H.z hc2; simp [rot] at this; linear_combination this
  exact mul_ne_zero (by decide) (mul_ne_zero ht ht) h0
