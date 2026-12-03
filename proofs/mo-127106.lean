import OMAStatements.S_mo_127106
import Mathlib

namespace OMA.X_mo_127106

open OMA.S_mo_127106

def exponentX : FreeGroup (Fin 2) →* Multiplicative ℤ :=
  FreeGroup.lift fun i => if i = 0 then Multiplicative.ofAdd 1 else 1

lemma exponent_c : exponentX c = 1 := by
  simp [exponentX, c, x, y]

lemma exponent_w : exponentX w = Multiplicative.ofAdd 1 := by
  simp [exponentX, w, x, y]

def swap01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def swap12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

def permutationImage : FreeGroup (Fin 2) →* Equiv.Perm (Fin 3) :=
  FreeGroup.lift fun i => if i = 0 then swap01 else swap12

lemma c_ne_one : c ≠ 1 := by
  intro he
  have hn : (swap01 * swap12 * swap01⁻¹ * swap12⁻¹ : Equiv.Perm (Fin 3)) 0 ≠
      (1 : Equiv.Perm (Fin 3)) 0 := by decide
  apply hn
  have h := congrArg permutationImage he
  simp only [permutationImage, c, x, y, map_mul, map_inv, map_one, FreeGroup.lift_apply_of,
    if_true, if_neg (by decide : (1 : Fin 2) ≠ 0)] at h
  rw [h]

lemma normal_closure_commutator {G : Type*} [Group G] (a b : G) (n : ℕ) :
    a * b * a⁻¹ * b⁻¹ ∈ Subgroup.normalClosure ({a * b ^ n} : Set G) := by
  let v := a * b ^ n
  let N := Subgroup.normalClosure ({v} : Set G)
  have hv : v ∈ N := Subgroup.subset_normalClosure (Set.mem_singleton v)
  have hnormal : N.Normal := inferInstance
  have hn : b * v⁻¹ * b⁻¹ ∈ N := hnormal.conj_mem v⁻¹ (N.inv_mem hv) b
  have he : v * (b * v⁻¹ * b⁻¹) = a * b * a⁻¹ * b⁻¹ := by dsimp [v]; group
  exact he ▸ N.mul_mem hv hn

lemma c_mem : c ∈ Subgroup.normalClosure ({w} : Set (FreeGroup (Fin 2))) :=
  normal_closure_commutator x y 2013

lemma not_conj_of_exponent {G : Type*} [Group G] (φ : G →* Multiplicative ℤ)
    {a b : G} (ha : φ a = 1) (hb : φ b = Multiplicative.ofAdd 1) :
    (¬ IsConj a b) ∧ ¬ IsConj a b⁻¹ := by
  constructor
  · intro h
    have hEq := isConj_iff_eq.mp (φ.map_isConj h)
    rw [ha, hb] at hEq
    change (0 : ℤ) = 1 at hEq
    omega
  · intro h
    have hEq := isConj_iff_eq.mp (φ.map_isConj h)
    rw [ha, map_inv, hb] at hEq
    change (0 : ℤ) = -1 at hEq
    omega

end OMA.X_mo_127106

open OMA.S_mo_127106 OMA.X_mo_127106

theorem OMA.solution : type_of% @OMA.S_mo_127106.main := by
  exact ⟨c_mem, c_ne_one, not_conj_of_exponent exponentX exponent_c exponent_w⟩
