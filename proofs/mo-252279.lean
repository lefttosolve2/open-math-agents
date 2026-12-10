import OMAStatements.S_mo_252279
import Mathlib

-- Problem: mo-252279
-- Upstream: https://mathoverflow.net/questions/252279
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_252279
open OMA.S_mo_252279

def lo {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val, by omega⟩
def hi {m : ℕ} (i : Fin (m-1)) : Fin m := ⟨i.val+1, by omega⟩

theorem lo_ne_hi {m : ℕ} (i : Fin (m-1)) : lo i ≠ hi i := by
  intro h
  have := congrArg Fin.val h
  simp [lo, hi] at this

theorem swap_eval {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) (k : Fin m) :
    swapIdx i a k = if k = lo i then a (hi i) else if k = hi i then a (lo i) else a k := by
  simp only [swapIdx, Function.comp_apply, lo, hi, Equiv.swap_apply_def]
  split_ifs <;> simp_all

theorem swap_lo {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) :
    swapIdx i a (lo i) = a (hi i) := by simp [swap_eval]

theorem swap_hi {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) :
    swapIdx i a (hi i) = a (lo i) := by simp [swap_eval, Ne.symm (lo_ne_hi i)]

theorem swap_swap {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) :
    swapIdx i (swapIdx i a) = a := by
  funext k
  by_cases h : k = lo i
  · simp [h, swap_lo, swap_hi]
  by_cases h' : k = hi i
  · simp [h', swap_lo, swap_hi]
  simp [swap_eval, h, h']

theorem swap_of_eq {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n)
    (h : a (lo i) = a (hi i)) : swapIdx i a = a := by
  funext k
  by_cases hk : k = lo i
  · simp [hk, swap_lo, h]
  by_cases hk' : k = hi i
  · simp [hk', swap_hi, h]
  simp [swap_eval, hk, hk']

theorem r_single {q : ℚ} {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) (c : ℚ) :
    jimboCheckR q m n i (Finsupp.single a c) =
    if a (lo i) = a (hi i) then Finsupp.single a (c*q)
    else if a (lo i) < a (hi i) then
      Finsupp.single (swapIdx i a) c + Finsupp.single a (c*(q-q⁻¹))
    else Finsupp.single (swapIdx i a) c := by
  simp only [jimboCheckR, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_coe,
    id_eq]
  change c • (if a (lo i) = a (hi i) then _ else if a (lo i) < a (hi i) then _ else _) = _
  split_ifs <;> simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem quad {q : ℚ} (hq : q ≠ 0) {m n : ℕ} (i : Fin (m-1)) :
    jimboCheckR q m n i * jimboCheckR q m n i =
      (q-q⁻¹) • jimboCheckR q m n i + 1 := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [Module.End.mul_apply, LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply]
  rcases lt_trichotomy (a (lo i)) (a (hi i)) with h|h|h
  · simp only [r_single, h, h.ne, h.ne', h.not_gt, if_true, if_false, map_add,
      swap_lo, swap_hi, swap_swap, smul_add, Finsupp.smul_single, smul_eq_mul]
    ext k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  · simp only [r_single, h, if_true, Finsupp.smul_single, smul_eq_mul]
    have hq' : c * q * q = (q-q⁻¹) * (c*q) + c := by field_simp; ring
    rw [hq', Finsupp.single_add]
  · simp only [r_single, h, h.ne, h.ne', h.not_gt, if_true, if_false,
      swap_lo, swap_hi, swap_swap, Finsupp.smul_single, smul_eq_mul]
    ext k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring

theorem off_swap {m n : ℕ} (i : Fin (m-1)) (a : Fin m → Fin n) (k : Fin m)
    (h₁ : k ≠ lo i) (h₂ : k ≠ hi i) : swapIdx i a k = a k := by simp [swap_eval, h₁, h₂]

theorem adjacent {m : ℕ} (i j : Fin (m-1)) (h : i.val+1 = j.val) : hi i = lo j := by
  apply Fin.ext
  exact h

theorem adj_left {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 = j.val) (a : Fin m → Fin n) :
    swapIdx j a (lo i) = a (lo i) := by
  apply off_swap <;> intro e <;> have := congrArg Fin.val e <;> simp [lo, hi] at this <;> omega

theorem adj_right {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 = j.val) (a : Fin m → Fin n) :
    swapIdx i a (hi j) = a (hi j) := by
  apply off_swap <;> intro e <;> have := congrArg Fin.val e <;> simp [lo, hi] at this <;> omega

theorem adj_braid {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 = j.val) (a : Fin m → Fin n) :
    swapIdx i (swapIdx j (swapIdx i a)) = swapIdx j (swapIdx i (swapIdx j a)) := by
  have e := adjacent i j h
  have l : ∀ b : Fin m → Fin n, swapIdx i b (lo j) = b (lo i) := by
    intro b; rw [← e, swap_hi]
  funext k
  by_cases h0 : k = lo i
  · subst k
    simp only [swap_lo, e, adj_right i j h, adj_left i j h]
  by_cases h1 : k = lo j
  · subst k
    simp only [l, adj_left i j h, swap_lo, e, swap_hi, adj_right i j h]
  by_cases h2 : k = hi j
  · subst k
    simp only [adj_right i j h, swap_hi, l, adj_left i j h]
  simp only [swap_eval, e, h0, h1, h2, if_false]

theorem braid {q : ℚ} (hq : q ≠ 0) {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 = j.val) :
    jimboCheckR q m n i * jimboCheckR q m n j * jimboCheckR q m n i =
      jimboCheckR q m n j * jimboCheckR q m n i * jimboCheckR q m n j := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [Module.End.mul_apply]
  have e := adjacent i j h
  have l : ∀ b : Fin m → Fin n, swapIdx i b (lo j) = b (lo i) := by
    intro b; rw [← e, swap_hi]
  rcases lt_trichotomy (a (lo i)) (a (lo j)) with hxy|hxy|hxy <;>
    rcases lt_trichotomy (a (lo i)) (a (hi j)) with hxz|hxz|hxz <;>
    rcases lt_trichotomy (a (lo j)) (a (hi j)) with hyz|hyz|hyz <;>
    (try omega) <;>
    simp (disch := omega) only [r_single, map_add, e, swap_lo, swap_hi, l,
      adj_left i j h, adj_right i j h, if_pos, if_neg, swap_swap, adj_braid i j h]
  all_goals
    ext k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> field_simp <;> ring

theorem far_eval {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 < j.val) (a : Fin m → Fin n) :
    swapIdx i a (lo j) = a (lo j) ∧ swapIdx i a (hi j) = a (hi j) ∧
    swapIdx j a (lo i) = a (lo i) ∧ swapIdx j a (hi i) = a (hi i) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    apply off_swap <;> intro e <;> have := congrArg Fin.val e <;> simp [lo, hi] at this <;> omega

theorem far_swap {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 < j.val) (a : Fin m → Fin n) :
    swapIdx i (swapIdx j a) = swapIdx j (swapIdx i a) := by
  funext k
  obtain ⟨h₁,h₂,h₃,h₄⟩ := far_eval i j h a
  have e₁ : lo i ≠ lo j := by intro e; have := congrArg Fin.val e; simp [lo] at this; omega
  have e₂ : lo i ≠ hi j := by intro e; have := congrArg Fin.val e; simp [lo,hi] at this; omega
  have e₃ : hi i ≠ lo j := by intro e; have := congrArg Fin.val e; simp [lo,hi] at this; omega
  have e₄ : hi i ≠ hi j := by intro e; have := congrArg Fin.val e; simp [hi] at this; omega
  simp only [swap_eval]
  split_ifs <;> simp_all

theorem far_comm {q : ℚ} {m n : ℕ} (i j : Fin (m-1)) (h : i.val+1 < j.val) :
    jimboCheckR q m n i * jimboCheckR q m n j = jimboCheckR q m n j * jimboCheckR q m n i := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [Module.End.mul_apply]
  rcases lt_trichotomy (a (lo i)) (a (hi i)) with hxy|hxy|hxy <;>
    rcases lt_trichotomy (a (lo j)) (a (hi j)) with hzt|hzt|hzt <;>
    simp (disch := omega) only [r_single, map_add, (far_eval i j h _).1,
      (far_eval i j h _).2.1, (far_eval i j h _).2.2.1, (far_eval i j h _).2.2.2,
      if_pos, if_neg, far_swap i j h] <;>
    (ext k; simp only [Finsupp.add_apply, Finsupp.single_apply]; split_ifs <;> ring)

end OMA.Aux_mo_252279

namespace OMA.Aux_mo_252279
open OMA.S_mo_252279

theorem hecke_rep (q : ℚ) (hq : q ≠ 0) (m n : ℕ) :
    ∃ Φ : HeckeAlg q m →ₐ[ℚ] Module.End ℚ (TensorSpace m n),
      ∀ i : Fin (m-1), Φ (heckeGen q m i) = jimboCheckR q m n i := by
  let f : FreeAlgebra ℚ (Fin (m-1)) →ₐ[ℚ] Module.End ℚ (TensorSpace m n) :=
    FreeAlgebra.lift ℚ (jimboCheckR q m n)
  have hf : ∀ ⦃x y⦄, HeckeRel q m x y → f x = f y := by
    intro x y h
    cases h with
    | quad i =>
      simpa only [f, map_mul, map_add, map_one, map_smul, FreeAlgebra.lift_ι_apply] using quad (n := n) hq i
    | braid i j hij =>
      simpa only [f, map_mul, FreeAlgebra.lift_ι_apply] using braid (n := n) hq i j hij
    | comm i j hij =>
      simpa only [f, map_mul, FreeAlgebra.lift_ι_apply] using far_comm (q := q) (n := n) i j hij
  refine ⟨RingQuot.liftAlgHom ℚ ⟨f,hf⟩, ?_⟩
  intro i
  rw [heckeGen, RingQuot.liftAlgHom_mkAlgHom_apply]
  simp [f]

theorem baxter {A : Type} [Ring A] [Algebra ℚ A] (q : ℚ) (R₁ R₂ : A)
    (h₁ : R₁ ^ 2 = (q-q⁻¹) • R₁ + 1)
    (h₂ : R₂ ^ 2 = (q-q⁻¹) • R₂ + 1)
    (h₃ : R₁ * R₂ * R₁ = R₂ * R₁ * R₂) (u v : ℚ) :
    baxterR q R₁ u * baxterR q R₂ (u*v) * baxterR q R₁ v =
      baxterR q R₂ v * baxterR q R₁ (u*v) * baxterR q R₂ u := by
  let d := q-q⁻¹
  change R₁ ^ 2 = d • R₁ + 1 at h₁
  change R₂ ^ 2 = d • R₂ + 1 at h₂
  have h (r : A) (w : ℚ) : baxterR q r w = (w-1) • r + d • 1 := by
    simp only [baxterR, d, sub_smul, one_smul]
    abel
  simp only [h, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  simp only [← pow_two, h₁, h₂, smul_add, smul_smul, h₃]
  module

end OMA.Aux_mo_252279

namespace OMA.Aux_mo_252279
open OMA.S_mo_252279

theorem pair0 {α : Type} (x y : α) : pair2 x y 0 = x := rfl
theorem pair1 {α : Type} (x y : α) : pair2 x y 1 = y := rfl
theorem pair_eta {α : Type} (a : Fin 2 → α) : pair2 (a 0) (a 1) = a := by
  funext k
  fin_cases k <;> rfl

theorem pair_swap {n : ℕ} (x y : Fin n) : swapIdx (0 : Fin (2-1)) (pair2 x y) = pair2 y x := by
  funext k
  fin_cases k <;> rfl

theorem r_pair (q : ℚ) (x y : Fin 2) (c : ℚ) :
    jimboCheckR q 2 2 0 (Finsupp.single (pair2 x y) c) =
      if x = y then Finsupp.single (pair2 x y) (c*q)
      else if x < y then Finsupp.single (pair2 y x) c + Finsupp.single (pair2 x y) (c*(q-q⁻¹))
      else Finsupp.single (pair2 y x) c := by
  rw [r_single, pair_swap]
  rfl

theorem e_pair (q : ℚ) (x y : Fin 2) (c : ℚ) :
    uqsl2DeltaE q (Finsupp.single (pair2 x y) c) =
      (if x = 1 then Finsupp.single (pair2 0 y) c else 0) +
      (if y = 1 then Finsupp.single (pair2 x 0) (c*(if x = 0 then q else q⁻¹)) else 0) := by
  simp only [uqsl2DeltaE, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_coe,
    id_eq]
  change c • ((if x = 1 then Finsupp.single (pair2 0 y) 1 else 0) +
      (if y = 1 then Finsupp.single (pair2 x 0) (if x = 0 then q else q⁻¹) else 0)) = _
  rw [smul_add]
  split_ifs <;> simp only [Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero]

theorem f_pair (q : ℚ) (x y : Fin 2) (c : ℚ) :
    uqsl2DeltaF q (Finsupp.single (pair2 x y) c) =
      (if x = 0 then Finsupp.single (pair2 1 y) (c*(if y = 0 then q⁻¹ else q)) else 0) +
      (if y = 0 then Finsupp.single (pair2 x 1) c else 0) := by
  simp only [uqsl2DeltaF, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_coe,
    id_eq]
  change c • ((if x = 0 then Finsupp.single (pair2 1 y) (if y = 0 then q⁻¹ else q) else 0) +
      (if y = 0 then Finsupp.single (pair2 x 1) 1 else 0)) = _
  rw [smul_add]
  split_ifs <;> simp only [Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero]

theorem uq_comm (q : ℚ) (hq : q ≠ 0) :
    jimboCheckR q 2 2 0 * uqsl2DeltaE q = uqsl2DeltaE q * jimboCheckR q 2 2 0 ∧
    jimboCheckR q 2 2 0 * uqsl2DeltaF q = uqsl2DeltaF q * jimboCheckR q 2 2 0 := by
  constructor <;> apply Finsupp.lhom_ext <;> intro a c <;>
    simp only [Module.End.mul_apply] <;>
    rw [← pair_eta a] <;>
    generalize a 0 = x <;> generalize a 1 = y <;>
    have hx : x = 0 ∨ x = 1 := by omega
  all_goals have hy : y = 0 ∨ y = 1 := by omega
  all_goals rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    simp (disch := decide) only [r_pair, e_pair, f_pair, map_add, map_zero,
      if_pos, if_neg, add_zero, zero_add] <;>
    (ext k; simp only [Finsupp.add_apply, Finsupp.single_apply];
      split_ifs <;> (try field_simp) <;> ring)

theorem ortho_pair (x y : Fin 3) (c : ℚ) :
    orthoE (Finsupp.single (pair2 x y) c) =
      if x = y then Finsupp.single (pair2 0 0) c + Finsupp.single (pair2 1 1) c +
        Finsupp.single (pair2 2 2) c else 0 := by
  simp only [orthoE, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_coe,
    id_eq]
  change c • (if x = y then Finsupp.single (pair2 0 0) 1 + Finsupp.single (pair2 1 1) 1 +
      Finsupp.single (pair2 2 2) 1 else 0) = _
  split_ifs <;> simp only [smul_add, Finsupp.smul_single, smul_eq_mul, mul_one, smul_zero]

theorem swap_pair (x y : Fin 3) (c : ℚ) :
    swap3 (Finsupp.single (pair2 x y) c) = Finsupp.single (pair2 y x) c := by
  simp only [swap3, Finsupp.lsum_single, LinearMap.smulRight_apply, LinearMap.id_coe,
    id_eq, pair0, pair1, Finsupp.smul_single, smul_eq_mul, mul_one]

theorem ortho_sq : orthoE * orthoE = (3 : ℚ) • orthoE := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [Module.End.mul_apply, LinearMap.smul_apply]
  rw [← pair_eta a]
  generalize a 0 = x
  generalize a 1 = y
  by_cases h : x = y
  · simp only [ortho_pair, h, if_true, map_add, smul_add, Finsupp.smul_single, smul_eq_mul]
    ext k
    simp only [Finsupp.add_apply, Finsupp.single_apply]
    split_ifs <;> ring
  · simp only [ortho_pair, h, if_false, map_zero, smul_zero]

theorem ortho_swap : orthoE * swap3 = orthoE := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [Module.End.mul_apply]
  rw [← pair_eta a, swap_pair, ortho_pair, ortho_pair]
  by_cases h : a 0 = a 1 <;> simp [h, Ne.symm]

theorem swap_ortho : swap3 * orthoE = orthoE := by
  apply Finsupp.lhom_ext
  intro a c
  simp only [Module.End.mul_apply]
  rw [← pair_eta a, ortho_pair]
  split_ifs <;> simp only [map_add, swap_pair, map_zero]

theorem ortho_indep (a b c : ℚ)
    (h : a • (1 : Module.End ℚ (TensorSpace 2 3)) + b • swap3 + c • orthoE = 0) :
    a = 0 ∧ b = 0 ∧ c = 0 := by
  have hh (x y z w : Fin 3) := congrArg
    (fun f : Module.End ℚ (TensorSpace 2 3) => f (Finsupp.single (pair2 x y) 1) (pair2 z w)) h
  have ha := hh 0 1 0 1
  have hb := hh 0 1 1 0
  have hc := hh 0 0 1 1
  simp (disch := decide) only [LinearMap.add_apply, LinearMap.smul_apply, Module.End.one_apply,
    LinearMap.zero_apply, ortho_pair, swap_pair, if_pos, if_neg, Finsupp.smul_apply,
    Finsupp.single_apply, Finsupp.add_apply, Finsupp.zero_apply, smul_eq_mul] at ha hb hc
  exact ⟨by linarith, by linarith, by linarith⟩

end OMA.Aux_mo_252279

open OMA.S_mo_252279 OMA.Aux_mo_252279 in
theorem OMA.solution : type_of% @OMA.S_mo_252279.main := by
  exact ⟨hecke_rep, fun A _ _ => baxter, uq_comm, ortho_sq, ortho_swap, swap_ortho, ortho_indep⟩
