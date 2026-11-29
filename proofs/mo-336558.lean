import OMAStatements.S_mo_336558
import Mathlib

namespace OMA.B5336558

variable {V : Type} [AddCommGroup V] [Module (ZMod 2) V]

lemma two_zero : (2 : ZMod 2) = 0 := by decide

lemma add_self_zero (x : V) : x + x = 0 := by
  rw [← two_smul (ZMod 2) x, two_zero, zero_smul]

lemma nec (B : LinearMap.BilinForm (ZMod 2) V) (P : V → ZMod 2)
    (h : ∀ x y, P (x + y) = P x + P y + B x y) (x : V) : B x x = 0 := by
  have h0 := h 0 0
  simp only [add_zero, map_zero] at h0
  have h1 := h x x
  rw [add_self_zero] at h1
  linear_combination (-1 : ZMod 2) * h1 + (-1 : ZMod 2) * h0 + (-(P x)) * two_zero

lemma symm_of_alt (B : LinearMap.BilinForm (ZMod 2) V) (hB : ∀ x, B x x = 0) (x y : V) :
    B x y = B y x := by
  have h := hB (x + y)
  simp only [map_add, LinearMap.add_apply, hB] at h
  have t := two_zero
  linear_combination h - B y x * t


lemma exists_of_alt [FiniteDimensional (ZMod 2) V] (B : LinearMap.BilinForm (ZMod 2) V)
    (hB : ∀ x, B x x = 0) : ∃ P : V → ZMod 2, ∀ x y, P (x + y) = P x + P y + B x y := by
  classical
  let b := Module.finBasis (ZMod 2) V
  let n := Module.finrank (ZMod 2) V
  refine ⟨fun x => ∑ i : Fin n, ∑ j : Fin n,
    if i < j then b.repr x i * b.repr x j * B (b i) (b j) else 0, fun x y => ?_⟩
  have t := two_zero
  have hs : ∀ i j : Fin n, B (b i) (b j) = B (b j) (b i) := fun i j => symm_of_alt B hB _ _
  have hd : ∀ i : Fin n, B (b i) (b i) = 0 := fun i => hB _
  have hxy : B x y = ∑ i : Fin n, ∑ j : Fin n, b.repr x i * b.repr y j * B (b i) (b j) := by
    conv_lhs => rw [← b.sum_repr x, ← b.sum_repr y]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  set a := b.repr x
  set c := b.repr y
  have key : ∀ f : Fin n → Fin n → ZMod 2, (∀ i, f i i = 0) →
      ∑ i, ∑ j, f i j = ∑ i, ∑ j, (if i < j then f i j + f j i else 0) := by
    intro f hf
    have e1 : ∑ i, ∑ j, f i j = ∑ i, ∑ j, ((if i < j then f i j else 0) + (if j < i then f i j else 0)) := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rcases lt_trichotomy i j with h | h | h
      · simp [h, not_lt.mpr h.le]
      · subst h; simp [hf]
      · simp [h, not_lt.mpr h.le]
    have e2 : ∑ i, ∑ j, (if j < i then f i j else 0) = ∑ i, ∑ j, (if i < j then f j i else 0) := by
      rw [Finset.sum_comm]
    rw [e1]
    simp only [Finset.sum_add_distrib, e2]
    simp only [← Finset.sum_add_distrib, ite_add_ite, add_zero]
  have hk := key (fun i j => a i * c j * B (b i) (b j))
    (fun i => by simp [hd])
  rw [hxy, hk]
  simp only [map_add, Finsupp.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i < j
  · simp only [hij, if_true]
    rw [hs j i]
    ring
  · simp [hij]


lemma card_sol [FiniteDimensional (ZMod 2) V] (B : LinearMap.BilinForm (ZMod 2) V)
    (hB : ∀ x, B x x = 0) :
    Nat.card {P : V → ZMod 2 // ∀ x y, P (x + y) = P x + P y + B x y} =
      2 ^ Module.finrank (ZMod 2) V := by
  obtain ⟨P0, h0⟩ := exists_of_alt B hB
  let e : {P : V → ZMod 2 // ∀ x y, P (x + y) = P x + P y + B x y} ≃ Module.Dual (ZMod 2) V :=
    { toFun := fun P => AddMonoidHom.toZModLinearMap 2 (AddMonoidHom.mk' (fun x => P.1 x - P0 x)
        (by
          intro x y
          have h1 := P.2 x y
          have h2 := h0 x y
          linear_combination h1 - h2))
      invFun := fun φ => ⟨fun x => φ x + P0 x, by
        intro x y
        have h2 := h0 x y
        simp only [map_add]
        linear_combination h2⟩
      left_inv := fun P => by
        apply Subtype.ext
        funext x
        simp
      right_inv := fun φ => by
        ext x
        simp }
  haveI : Finite (Module.Dual (ZMod 2) V) := Module.finite_of_finite (ZMod 2)
  haveI : Finite V := Module.finite_of_finite (ZMod 2)
  letI : Fintype (Module.Dual (ZMod 2) V) := Fintype.ofFinite _
  letI : Fintype V := Fintype.ofFinite _
  rw [Nat.card_congr e, Nat.card_eq_fintype_card,
    Module.card_eq_pow_finrank (K := ZMod 2) (V := Module.Dual (ZMod 2) V), ZMod.card,
    Subspace.dual_finrank_eq]

end OMA.B5336558

theorem OMA.solution : type_of% @OMA.S_mo_336558.main := by
  intro V _ _ _ B
  refine ⟨⟨fun ⟨P, hP⟩ => OMA.B5336558.nec B P hP, fun hB => OMA.B5336558.exists_of_alt B hB⟩,
    fun hB => OMA.B5336558.card_sol B hB⟩
