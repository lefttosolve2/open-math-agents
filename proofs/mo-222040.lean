import OMAStatements.S_mo_222040
import Mathlib

namespace OMA.B222040

open OMA.S_mo_222040 CliffordAlgebra

theorem leib {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (d : Module.Dual ℂ H) (x y : Fock H) :
    contractLeft d (x * y) = contractLeft d x * y + involute x * contractLeft d y := by
  induction x using CliffordAlgebra.induction generalizing y with
  | algebraMap r =>
    rw [contractLeft_algebraMap_mul, contractLeft_algebraMap, zero_mul, zero_add,
      AlgHom.commutes]
  | ι a =>
    rw [contractLeft_ι_mul, contractLeft_ι, involute_ι, Algebra.smul_def, neg_mul,
      sub_eq_add_neg]
  | mul a b ha hb =>
    rw [mul_assoc, ha, hb, ha, map_mul]
    simp only [mul_add, add_mul, mul_assoc]
    abel
  | add a b ha hb =>
    rw [add_mul, map_add, ha, hb, map_add, map_add, add_mul, add_mul]
    abel

theorem twist_involute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ (vs : List H) (w : Fock H), twist vs (involute w) = involute (twist vs w) := by
  intro vs
  induction vs with
  | nil => intro w; rfl
  | cons v vs ih =>
    intro w
    simp only [twist]
    rw [ih]

theorem twist_twist {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ (vs : List H) (w : Fock H), twist vs (twist vs w) = w := by
  intro vs
  induction vs with
  | nil => intro w; rfl
  | cons v vs ih =>
    intro w
    simp only [twist]
    rw [twist_involute, ih, involute_involute]

theorem key {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] :
    ∀ (vs : List H) (w z : Fock H),
      annihilate vs (w * z) = twist vs w * annihilate vs z + crossTerms vs w z := by
  intro vs
  induction vs with
  | nil =>
    intro w z
    simp [annihilate, twist, crossTerms]
  | cons v vs ih =>
    intro w z
    simp only [annihilate, twist, crossTerms, LinearMap.comp_apply]
    rw [show lower v (w * z) = lower v w * z + involute w * lower v z from leib _ w z,
      map_add, ih (involute w) (lower v z)]
    abel

theorem expand_append {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b1 b2 : List (ℂ × List H)) : expand (b1 ++ b2) = expand b1 + expand b2 := by
  simp [expand, List.map_append, List.sum_append]

theorem blade_append {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (xs ys : List H) : blade (xs ++ ys) = blade xs * blade ys := by
  simp [blade, List.map_append, List.prod_append]

theorem expand_map_left {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (t : ℂ × List H) (b2 : List (ℂ × List H)) :
    expand (b2.map (fun t2 => (t.1 * t2.1, t.2 ++ t2.2))) = t.1 • (blade t.2 * expand b2) := by
  induction b2 with
  | nil => simp [expand]
  | cons t2 b2 ih =>
    have e1 : expand (t2 :: b2) = t2.1 • blade t2.2 + expand b2 := by simp [expand]
    have e2 : expand (List.map (fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) (t2 :: b2)) =
        (t.1 * t2.1) • blade (t.2 ++ t2.2) +
          expand (List.map (fun t2 => (t.1 * t2.1, t.2 ++ t2.2)) b2) := by
      simp [expand]
    rw [e2, e1, ih, blade_append, mul_add, smul_add, mul_smul_comm, smul_smul]

theorem expand_mul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (b1 b2 : List (ℂ × List H)) :
    expand (b1.flatMap (fun t1 => b2.map (fun t2 => (t1.1 * t2.1, t1.2 ++ t2.2)))) =
      expand b1 * expand b2 := by
  induction b1 with
  | nil => simp [expand]
  | cons t b1 ih =>
    have e1 : expand (t :: b1) = t.1 • blade t.2 + expand b1 := by simp [expand]
    rw [List.flatMap_cons, expand_append, ih, expand_map_left, e1, add_mul, smul_mul_assoc]

theorem exists_expand {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (η : Fock H) : ∃ b, expand b = η := by
  induction η using CliffordAlgebra.induction with
  | algebraMap r =>
    refine ⟨[(r, [])], ?_⟩
    simp [expand, blade, Algebra.algebraMap_eq_smul_one]
  | ι x =>
    refine ⟨[((1 : ℂ), [x])], ?_⟩
    simp [expand, blade]
  | mul a b ha hb =>
    obtain ⟨b1, h1⟩ := ha
    obtain ⟨b2, h2⟩ := hb
    exact ⟨_, (expand_mul b1 b2).trans (by rw [h1, h2])⟩
  | add a b ha hb =>
    obtain ⟨b1, h1⟩ := ha
    obtain ⟨b2, h2⟩ := hb
    exact ⟨b1 ++ b2, by rw [expand_append, h1, h2]⟩

end OMA.B222040

open OMA.S_mo_222040 in
theorem OMA.solution : type_of% @OMA.S_mo_222040.main := by
  intro H _ _ _ ω η
  refine ⟨OMA.B222040.exists_expand η, ?_⟩
  intro b hb z
  clear hb
  induction b with
  | nil => simp [adjointWedge]
  | cons t b ih =>
    simp only [adjointWedge, List.map_cons, List.sum_cons] at ih ⊢
    rw [OMA.B222040.key, OMA.B222040.twist_twist, mul_add, mul_smul_comm, smul_add, neg_add,
      ← ih]
    abel
