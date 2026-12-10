import OMAStatements.S_mo_49925
import Mathlib

-- Problem: mo-49925
-- Upstream: https://mathoverflow.net/questions/49925
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_49925
open OMA.S_mo_49925
abbrev F := Finset (Fin 6)

def sg (A B : F) : ℤ :=
  if ((A ×ˢ B).filter fun p => p.2 < p.1).card % 2 = 0 then 1 else -1

def eb (A S : F) : ℤ := if S = A then 1 else 0

def wc (S A B : F) : ℤ :=
  if A ⊆ S ∧ S \ A = B then sg A B else 0

lemma sg_cast (A B : F) : (sg A B : ℝ) = shuffleSign A B := by
  unfold sg shuffleSign
  split <;> norm_num

lemma eb_cast (A S : F) : (eb A S : ℝ) = eBasis A S := by
  unfold eb eBasis
  split <;> norm_num

lemma wedge_eb (A B S : F) :
    wedge (eBasis A) (eBasis B) S = (wc S A B : ℝ) := by
  classical
  unfold wedge eBasis
  simp_rw [mul_ite, mul_one, mul_zero]
  conv_lhs =>
    arg 2
    intro x
    rw [show (if S \ x = B then if x = A then shuffleSign x (S \ x) else 0 else 0) =
      (if x = A then if S \ x = B then shuffleSign x (S \ x) else 0 else 0) by
        split_ifs <;> rfl]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_powerset]
  unfold wc
  split_ifs <;> simp_all [sg_cast]

def ds (j : Fin 6) (T : F) : ℤ :=
  if (T.filter fun i => i < j).card % 2 = 0 then 1 else -1

def dc (T S : F) : ℤ :=
  (if 4 ∈ T then ds 4 T * wc S {0,1} (T.erase 4) else 0) +
  (if 5 ∈ T then ds 5 T * wc S {0,2} (T.erase 5) else 0)

lemma dc_cast (T S : F) : (dc T S : ℝ) = dBasis T S := by
  unfold dc dBasis ds
  simp only [Pi.add_apply]
  rw [Int.cast_add]
  split_ifs <;> simp_all [wedge_eb, Pi.smul_apply]

lemma dn (α : Form6) (S : F) : dNil α S = ∑ T : F, α T * (dc T S : ℝ) := by
  simp [dNil, dc_cast]


lemma dc_top : ∀ T : F, dc T Finset.univ = 0 := by decide


lemma dc_zero_of_mem (T S : F) (h : (0 : Fin 6) ∈ T) : dc T S = 0 := by
  have h4 : (0 : Fin 6) ∈ T.erase 4 := by simp [h]
  have h5 : (0 : Fin 6) ∈ T.erase 5 := by simp [h]
  have w4 : wc S {0,1} (T.erase 4) = 0 := by
    unfold wc
    split_ifs with hc
    · have := hc.2.symm ▸ h4
      simp at this
    · rfl
  have w5 : wc S {0,2} (T.erase 5) = 0 := by
    unfold wc
    split_ifs with hc
    · have := hc.2.symm ▸ h5
      simp at this
    · rfl
  simp [dc, w4, w5]

lemma dc_zero_of_not_mem (T S : F) (h : (0 : Fin 6) ∉ S) : dc T S = 0 := by
  have w4 : wc S {0,1} (T.erase 4) = 0 := by
    unfold wc
    split_ifs with hc
    · exact (h (hc.1 (by simp))).elim
    · rfl
  have w5 : wc S {0,2} (T.erase 5) = 0 := by
    unfold wc
    split_ifs with hc
    · exact (h (hc.1 (by simp))).elim
    · rfl
  simp [dc, w4, w5]

lemma dc_sq : ∀ T S : F, (∑ U : F, dc T U * dc U S) = 0 := by
  intro T S
  apply Finset.sum_eq_zero
  intro U _
  by_cases h : (0 : Fin 6) ∈ U
  · simp [dc_zero_of_mem U S h]
  · simp [dc_zero_of_not_mem T U h]

lemma dn_sq (α : Form6) : dNil (dNil α) = 0 := by
  funext S
  simp only [dn, Pi.zero_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp_rw [mul_assoc, ← Finset.mul_sum, ← Int.cast_mul, ← Int.cast_sum, dc_sq, Int.cast_zero,
    mul_zero, Finset.sum_const_zero]

lemma dn_basis (A S : F) : dNil (eBasis A) S = (dc A S : ℝ) := by
  simp [dn, eBasis, ite_mul, Finset.sum_ite_eq']


lemma wc_union (A B S : F) :
    wc S A B = if Disjoint A B ∧ S = A ∪ B then sg A B else 0 := by
  unfold wc
  have h : A ⊆ S ∧ S \ A = B ↔ Disjoint A B ∧ S = A ∪ B := by
    constructor
    · rintro ⟨ha, rfl⟩
      constructor
      · rw [Finset.disjoint_left]
        intro x hx hxx
        exact (Finset.mem_sdiff.mp hxx).2 hx
      · rw [Finset.union_comm, Finset.sdiff_union_of_subset ha]
    · rintro ⟨hd, rfl⟩
      exact ⟨Finset.subset_union_left, Finset.union_sdiff_cancel_left hd⟩
  simp only [h]

def ot (S : F) : ℤ := eb {0,1} S + eb {2,3} S + eb {4,5} S
def on (S : F) : ℤ := eb {0,5} S + eb {1,4} S + eb {2,3} S

lemma ot_cast (S : F) : (ot S : ℝ) = omegaTorus S := by
  simp [ot, omegaTorus, eb_cast]

lemma on_cast (S : F) : (on S : ℝ) = omegaNil S := by
  simp [on, omegaNil, eb_cast]

def hc (o : F → ℤ) (A B : F) : ℤ :=
  if Disjoint A B then sg A B * sg (A ∪ B) (Finset.univ \ (A ∪ B)) *
    o (Finset.univ \ (A ∪ B)) else 0

lemma hr_basis (o : F → ℤ) (A B : F) :
    wedge (wedge (eBasis A) (eBasis B)) (fun S => (o S : ℝ)) Finset.univ =
      (hc o A B : ℝ) := by
  change (∑ C ∈ (Finset.univ : F).powerset,
      shuffleSign C (Finset.univ \ C) * wedge (eBasis A) (eBasis B) C *
        (o (Finset.univ \ C) : ℝ)) = _

  simp_rw [wedge_eb, wc_union]
  by_cases hd : Disjoint A B
  · simp only [hd, true_and, Int.cast_ite, Int.cast_zero, mul_ite, mul_zero, ite_mul,
      Finset.powerset_univ, if_true, hc, Int.cast_mul,
      sg_cast]
    simp only [zero_mul]
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)]
    ring
  · simp [hd, hc]

lemma basis_expand (α : Form6) : α = ∑ A : F, α A • eBasis A := by
  funext S
  simp [Finset.sum_apply, Pi.smul_apply, eBasis, mul_ite, Finset.sum_ite_eq]

lemma wedge_sum_l {ι : Type} (s : Finset ι) (f : ι → Form6) (β : Form6) (S : F) :
    wedge (∑ i ∈ s, f i) β S = ∑ i ∈ s, wedge (f i) β S := by
  simp only [wedge, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]

lemma wedge_sum_r {ι : Type} (s : Finset ι) (f : ι → Form6) (α : Form6) (S : F) :
    wedge α (∑ i ∈ s, f i) S = ∑ i ∈ s, wedge α (f i) S := by
  simp only [wedge, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

lemma wedge_smul_l (c : ℝ) (α β : Form6) (S : F) :
    wedge (c • α) β S = c * wedge α β S := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  ring

lemma wedge_smul_r (c : ℝ) (α β : Form6) (S : F) :
    wedge α (c • β) S = c * wedge α β S := by
  simp only [wedge, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro A _
  ring

lemma hr_left (o : F → ℤ) (α : Form6) (B : F) :
    wedge (wedge α (eBasis B)) (fun S => (o S : ℝ)) Finset.univ =
      ∑ A : F, α A * (hc o A B : ℝ) := by
  have he : wedge α (eBasis B) = ∑ A : F, α A • wedge (eBasis A) (eBasis B) := by
    funext S
    rw [show wedge α (eBasis B) S = wedge (∑ A : F, α A • eBasis A) (eBasis B) S
      from congrArg (fun f => wedge f (eBasis B) S) (basis_expand α)]
    simp [wedge_sum_l, wedge_smul_l, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  simp [wedge_sum_l, wedge_smul_l, hr_basis]

lemma hr_right (o : F → ℤ) (β : Form6) (A : F) :
    wedge (wedge (eBasis A) β) (fun S => (o S : ℝ)) Finset.univ =
      ∑ B : F, β B * (hc o A B : ℝ) := by
  have he : wedge (eBasis A) β = ∑ B : F, β B • wedge (eBasis A) (eBasis B) := by
    funext S
    rw [show wedge (eBasis A) β S = wedge (eBasis A) (∑ B : F, β B • eBasis B) S
      from congrArg (fun f => wedge (eBasis A) f S) (basis_expand β)]
    simp [wedge_sum_r, wedge_smul_r, Finset.sum_apply, Pi.smul_apply]
  rw [he]
  simp [wedge_sum_l, wedge_smul_l, hr_basis]


lemma deg_basis (A : F) (h : A.card = 2) : isDeg 2 (eBasis A) := by
  intro S hs
  unfold eBasis
  rw [if_neg]
  intro he
  exact hs (he.symm ▸ h)

lemma sum_eb (α : Form6) (A : F) : (∑ S : F, α S * (eb A S : ℝ)) = α A := by
  simp [eb_cast, eBasis, mul_ite]

lemma gen_nd {V W : Type} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]
    (P : V →ₗ[ℝ] W →ₗ[ℝ] ℝ)
    (hl : ∀ α : V, (∀ γ : W, P α γ = 0) → α = 0)
    (hr : ∀ γ : W, (∀ α : V, P α γ = 0) → γ = 0)
    (L : V →ₗ[ℝ] W) :
    (∀ α : V, (∀ β : V, P β (L α) = 0) ↔ L α = 0) ∧
    ((∀ α : V, (∀ β : V, P β (L α) = 0) → α = 0) ↔ Function.Bijective L) := by
  have h1 : Function.Injective P := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro a ha
    rw [Submodule.mem_bot]
    exact hl a (fun b => by rw [LinearMap.mem_ker.mp ha]; rfl)
  have h2 : Function.Injective P.flip := by
    rw [← LinearMap.ker_eq_bot]
    apply le_antisymm _ bot_le
    intro a ha
    rw [Submodule.mem_bot]
    exact hr a (fun b => by change P.flip a b = 0; rw [LinearMap.mem_ker.mp ha]; rfl)
  have hh1 := LinearMap.finrank_le_finrank_of_injective h1
  have hh2 := LinearMap.finrank_le_finrank_of_injective h2
  change Module.finrank ℝ V ≤ Module.finrank ℝ (Module.Dual ℝ W) at hh1
  change Module.finrank ℝ W ≤ Module.finrank ℝ (Module.Dual ℝ V) at hh2
  rw [Subspace.dual_finrank_eq] at hh1 hh2
  have hd := le_antisymm hh1 hh2
  have hzero (a : V) : (∀ b : V, P b (L a) = 0) ↔ L a = 0 := by
    constructor
    · exact hr (L a)
    · intro h b
      simp [h]
  refine ⟨hzero, ?_⟩
  constructor
  · intro h
    have hi : Function.Injective L := by
      rw [← LinearMap.ker_eq_bot]
      apply le_antisymm _ bot_le
      intro a ha
      rw [Submodule.mem_bot]
      exact h a ((hzero a).mpr (LinearMap.mem_ker.mp ha))
    exact ⟨hi, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  · intro h a ha
    apply h.1
    simpa using (hzero a).mp ha

lemma row01 : ∀ A : F, hc ot A {0,1} = eb {2,3} A + eb {4,5} A := by decide

lemma row02 : ∀ A : F, hc ot A {0,2} = -eb {1,3} A := by decide

lemma row03 : ∀ A : F, hc ot A {0,3} = eb {1,2} A := by decide

lemma row04 : ∀ A : F, hc ot A {0,4} = -eb {1,5} A := by decide

lemma row05 : ∀ A : F, hc ot A {0,5} = eb {1,4} A := by decide

lemma row12 : ∀ A : F, hc ot A {1,2} = eb {0,3} A := by decide

lemma row13 : ∀ A : F, hc ot A {1,3} = -eb {0,2} A := by decide

lemma row14 : ∀ A : F, hc ot A {1,4} = eb {0,5} A := by decide

lemma row15 : ∀ A : F, hc ot A {1,5} = -eb {0,4} A := by decide

lemma row23 : ∀ A : F, hc ot A {2,3} = eb {0,1} A + eb {4,5} A := by decide

lemma row24 : ∀ A : F, hc ot A {2,4} = -eb {3,5} A := by decide

lemma row25 : ∀ A : F, hc ot A {2,5} = eb {3,4} A := by decide

lemma row34 : ∀ A : F, hc ot A {3,4} = eb {2,5} A := by decide

lemma row35 : ∀ A : F, hc ot A {3,5} = -eb {2,4} A := by decide

lemma row45 : ∀ A : F, hc ot A {4,5} = eb {0,1} A + eb {2,3} A := by decide

lemma pair_cases : ∀ S : F, S.card = 2 → S = {0,1} ∨ S = {0,2} ∨ S = {0,3} ∨ S = {0,4} ∨ S = {0,5} ∨ S = {1,2} ∨ S = {1,3} ∨ S = {1,4} ∨ S = {1,5} ∨ S = {2,3} ∨ S = {2,4} ∨ S = {2,5} ∨ S = {3,4} ∨ S = {3,5} ∨ S = {4,5} := by decide

lemma torus_nd (α : Form6) (hdeg : isDeg 2 α)
    (h : ∀ β : Form6, isDeg 2 β →
      wedge (wedge α β) omegaTorus Finset.univ = 0) : α = 0 := by
  have hh (B : F) (hB : B.card = 2) : ∑ A : F, α A * (hc ot A B : ℝ) = 0 := by
    have he := hr_left ot α B
    simp only [ot_cast] at he
    exact he.symm.trans (h (eBasis B) (deg_basis B hB))
  have h01 := hh {0,1} (by decide)
  simp_rw [row01, Int.cast_add, mul_add, Finset.sum_add_distrib, sum_eb] at h01
  have h02 := hh {0,2} (by decide)
  simp_rw [row02, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h02
  have h03 := hh {0,3} (by decide)
  simp_rw [row03, sum_eb] at h03
  have h04 := hh {0,4} (by decide)
  simp_rw [row04, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h04
  have h05 := hh {0,5} (by decide)
  simp_rw [row05, sum_eb] at h05
  have h12 := hh {1,2} (by decide)
  simp_rw [row12, sum_eb] at h12
  have h13 := hh {1,3} (by decide)
  simp_rw [row13, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h13
  have h14 := hh {1,4} (by decide)
  simp_rw [row14, sum_eb] at h14
  have h15 := hh {1,5} (by decide)
  simp_rw [row15, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h15
  have h23 := hh {2,3} (by decide)
  simp_rw [row23, Int.cast_add, mul_add, Finset.sum_add_distrib, sum_eb] at h23
  have h24 := hh {2,4} (by decide)
  simp_rw [row24, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h24
  have h25 := hh {2,5} (by decide)
  simp_rw [row25, sum_eb] at h25
  have h34 := hh {3,4} (by decide)
  simp_rw [row34, sum_eb] at h34
  have h35 := hh {3,5} (by decide)
  simp_rw [row35, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h35
  have h45 := hh {4,5} (by decide)
  simp_rw [row45, Int.cast_add, mul_add, Finset.sum_add_distrib, sum_eb] at h45
  funext S
  change α S = 0
  by_cases hs : S.card = 2
  · rcases pair_cases S hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> linarith
  · exact hdeg S hs


lemma wedge_add_l (α β γ : Form6) :
    wedge (α + β) γ = wedge α γ + wedge β γ := by
  funext S
  simp only [wedge, Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]

lemma wedge_add_r (α β γ : Form6) :
    wedge α (β + γ) = wedge α β + wedge α γ := by
  funext S
  simp only [wedge, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma dn_add (α β : Form6) : dNil (α + β) = dNil α + dNil β := by
  funext S
  simp only [dn, Pi.add_apply, add_mul, Finset.sum_add_distrib]

lemma dn_neg (α : Form6) : dNil (-α) = -dNil α := by
  funext S
  simp only [dn, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

lemma cube_three (o : F → ℤ) (A B C : F) :
    wedge (wedge (eBasis A + eBasis B + eBasis C) (eBasis A + eBasis B + eBasis C))
      (fun S => (o S : ℝ)) Finset.univ =
      ((hc o A A + hc o A B + hc o A C +
        (hc o B A + hc o B B + hc o B C) +
        (hc o C A + hc o C B + hc o C C) : ℤ) : ℝ) := by
  simp only [wedge_add_l, wedge_add_r, Pi.add_apply, hr_basis, Int.cast_add]
  ring

lemma torus_cube : wedge (wedge omegaTorus omegaTorus) omegaTorus Finset.univ = 6 := by
  have h := cube_three ot {0,1} {2,3} {4,5}
  simp only [ot_cast] at h
  have he : hc ot {0,1} {0,1} + hc ot {0,1} {2,3} + hc ot {0,1} {4,5} +
      (hc ot {2,3} {0,1} + hc ot {2,3} {2,3} + hc ot {2,3} {4,5}) +
      (hc ot {4,5} {0,1} + hc ot {4,5} {2,3} + hc ot {4,5} {4,5}) = 6 := by decide
  rw [he] at h
  norm_num at h
  exact h

lemma nil_cube : wedge (wedge omegaNil omegaNil) omegaNil Finset.univ = 6 := by
  have h := cube_three on {0,5} {1,4} {2,3}
  simp only [on_cast] at h
  have he : hc on {0,5} {0,5} + hc on {0,5} {1,4} + hc on {0,5} {2,3} +
      (hc on {1,4} {0,5} + hc on {1,4} {1,4} + hc on {1,4} {2,3}) +
      (hc on {2,3} {0,5} + hc on {2,3} {1,4} + hc on {2,3} {2,3}) = 6 := by decide
  rw [he] at h
  norm_num at h
  exact h

lemma nil_closed_int : ∀ S : F, dc {0,5} S + dc {1,4} S + dc {2,3} S = 0 := by decide

lemma nil_closed : dNil omegaNil = 0 := by
  funext S
  simp only [omegaNil, dn_add, Pi.add_apply, dn_basis, ← Int.cast_add, nil_closed_int,
    Int.cast_zero, Pi.zero_apply]

lemma alpha_closed_int : ∀ S : F, dc {1,2} S = 0 := by decide

lemma alpha_closed : dNil (eBasis {1,2}) = 0 := by
  funext S
  simp only [dn_basis, alpha_closed_int, Int.cast_zero, Pi.zero_apply]

lemma dn_not_exact_int : ∀ T : F, dc T {1,2} = 0 := by decide

lemma alpha_not_exact (γ : Form6) : dNil γ ≠ eBasis {1,2} := by
  intro h
  have hh := congrFun h ({1,2} : F)
  norm_num [dn, dn_not_exact_int, eBasis] at hh

lemma nil_exact_int : ∀ S : F, wc S {1,2} {0,5} + wc S {1,2} {1,4} +
    wc S {1,2} {2,3} = -dc {2,4,5} S := by decide

lemma nil_exact : wedge (eBasis {1,2}) omegaNil = dNil (-eBasis {2,4,5}) := by
  funext S
  simp only [omegaNil, wedge_add_r, Pi.add_apply, wedge_eb, dn_neg, Pi.neg_apply,
    dn_basis, ← Int.cast_add, nil_exact_int, Int.cast_neg]

lemma nil_row : ∀ B : F, hc on {1,2} B = eb {3,4} B := by decide

lemma nil_drow : ∀ T : F, dc T {0,1,3} = -eb {3,4} T := by decide

lemma nil_rad (β : Form6) (hd : dNil β = 0) :
    wedge (wedge (eBasis {1,2}) β) omegaNil Finset.univ = 0 := by
  have h := congrFun hd ({0,1,3} : F)
  simp only [dn, Pi.zero_apply, nil_drow, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, sum_eb] at h
  have he := hr_right on β {1,2}
  simp only [on_cast, nil_row, sum_eb] at he
  rw [he]
  linarith

end OMA.Aux_mo_49925

theorem OMA.solution : type_of% @OMA.S_mo_49925.main := by
  open OMA.S_mo_49925 OMA.Aux_mo_49925 in
  refine ⟨?_, ⟨?_, torus_nd⟩, dn_sq, ?_, nil_closed, ?_, deg_basis _ (by decide),
    alpha_closed, alpha_not_exact, nil_exact, ?_⟩
  · intro V W _ _ _ _ _ _ P hl hr
    refine ⟨gen_nd P hl hr, ?_⟩
    intro P₄ h α ha
    exact h α ha
  · rw [torus_cube]
    norm_num
  · intro γ
    simp [dn, dc_top]
  · rw [nil_cube]
    norm_num
  · intro β _ h
    exact nil_rad β h
