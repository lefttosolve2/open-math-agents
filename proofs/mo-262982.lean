import OMAStatements.S_mo_262982
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

namespace OMA.P_mo_262982

open OMA.S_mo_262982

section ComplexLaw

variable {k A M : Type} [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [SMulCommClass A Aᵐᵒᵖ M] [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M]
  [SMulCommClass k Aᵐᵒᵖ M]

private def faceTerm (n : ℕ) (f : HochschildCochain k A M n) (i : Fin (n + 2))
    (a : Fin (n + 1) → A) : M :=
  if _h0 : i.val = 0 then
    a 0 • f (fun r => a r.succ)
  else if hle : i.val ≤ n then
    f (mulAt ⟨i.val - 1, by omega⟩ a)
  else
    MulOpposite.op (a (Fin.last n)) • f (fun r => a r.castSucc)

omit [SMulCommClass A Aᵐᵒᵖ M] in
private lemma hochschildDiff_eq_sum_faceTerm (n : ℕ) (f : HochschildCochain k A M n)
    (a : Fin (n + 1) → A) :
    hochschildDiff k A M n f a =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val • faceTerm n f i a := by
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (-1 : k) ^ (0 : Fin (n + 2)).val • faceTerm n f 0 a =
      a 0 • f (fun r => a r.succ) := by
    simp [faceTerm]
  have hlast : (-1 : k) ^ (Fin.last n).succ.val • faceTerm n f (Fin.last n).succ a =
      (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun r => a r.castSucc)) := by
    simp [faceTerm]
  have hmid : ∑ i : Fin n, (-1 : k) ^ i.castSucc.succ.val • faceTerm n f i.castSucc.succ a =
      ∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    have hne0 : (i.castSucc.succ : Fin (n + 2)).val ≠ 0 := by simp
    have hle : (i.castSucc.succ : Fin (n + 2)).val ≤ n := by simp
    have heq : (⟨(i.castSucc.succ : Fin (n + 2)).val - 1, by omega⟩ : Fin n) = i :=
      Fin.ext (by simp)
    unfold faceTerm
    rw [dif_neg hne0, dif_pos hle, heq]
    simp [Fin.val_succ, Fin.val_castSucc]
  rw [h0, hmid, hlast]
  change (a 0 • f (fun j => a j.succ) +
    (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a)) +
    (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc))) = _
  abel

private def face2 (n : ℕ) (f : HochschildCochain k A M n)
    (j : Fin (n + 3)) (i : Fin (n + 2)) (a : Fin (n + 2) → A) : M :=
  if _h0 : j.val = 0 then
    a 0 • faceTerm n f i (fun r => a r.succ)
  else if hle : j.val ≤ n + 1 then
    faceTerm n f i (mulAt ⟨j.val - 1, by omega⟩ a)
  else
    MulOpposite.op (a (Fin.last (n + 1))) • faceTerm n f i (fun r => a r.castSucc)

omit [SMulCommClass A Aᵐᵒᵖ M] in
private lemma faceTerm_hochschildDiff (n : ℕ) (f : HochschildCochain k A M n)
    (j : Fin (n + 3)) (a : Fin (n + 2) → A) :
    faceTerm (n + 1) (hochschildDiff k A M n f) j a =
      ∑ i : Fin (n + 2), (-1 : k) ^ i.val • face2 n f j i a := by
  unfold faceTerm face2
  split_ifs with h0 hle
  · rw [hochschildDiff_eq_sum_faceTerm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact smul_algebra_smul_comm ((-1 : k) ^ i.val) (a 0) _
  · rw [hochschildDiff_eq_sum_faceTerm]
  · rw [hochschildDiff_eq_sum_faceTerm, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    exact (smul_comm ((-1 : k) ^ i.val) (MulOpposite.op (a (Fin.last (n + 1)))) _).symm

private lemma mulAt_succ_eq {n : ℕ} (j : Fin n) (a : Fin (n + 2) → A) :
    mulAt j (fun r => a r.succ) = fun r => (mulAt j.succ a) r.succ := by
  funext r
  simp only [mulAt, Fin.val_succ]
  split_ifs with h1 h2 h3 h4
  · rfl
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · rfl

private lemma mulAt_castSucc_eq {n : ℕ} (i : Fin n) (a : Fin (n + 2) → A) :
    mulAt i (fun r => a r.castSucc) = fun r => (mulAt i.castSucc a) r.castSucc := by
  funext r
  simp only [mulAt, Fin.val_castSucc]
  split_ifs <;> rfl

private lemma mulAt_mulAt_of_lt {n : ℕ} {i j : Fin (n + 1)} (hij : i.val < j.val)
    (a : Fin (n + 2) → A) :
    mulAt ⟨i.val, by omega⟩ (mulAt j a) =
      mulAt ⟨j.val - 1, by omega⟩ (mulAt i a) := by
  funext r
  simp only [mulAt, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> try (first | rfl | omega)
  all_goals first
    | exact congrArg a (Fin.ext (by simp))
    | (congr 1 <;> exact congrArg a (Fin.ext (by simp; omega)))
    | (rw [mul_assoc]; congr 1
       congr 1 <;> exact congrArg a (Fin.ext (by simp; omega)))

omit [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M] in
private lemma face2_cosimplicial (n : ℕ) (f : HochschildCochain k A M n)
    (j : Fin (n + 3)) (i : Fin (n + 2)) (hij : i.val < j.val) (a : Fin (n + 2) → A) :
    face2 n f j i a = face2 n f i.castSucc ⟨j.val - 1, by omega⟩ a := by
  unfold face2 faceTerm
  by_cases hi0 : i.val = 0
  · have hjne0 : j.val ≠ 0 := by omega
    have hi0' : (i.castSucc : Fin (n + 3)).val = 0 := by simp [hi0]
    by_cases hjle : j.val ≤ n + 1
    · by_cases hj1 : j.val = 1
      · have hj1' : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val = 0 := by simp [hj1]
        simp only [dif_neg hjne0, dif_pos hjle, dif_pos hi0, dif_pos hi0', dif_pos hj1']
        have hmul0 : mulAt (⟨j.val - 1, by omega⟩ : Fin (n + 1)) a 0 = a 0 * a (Fin.succ 0) := by
          unfold mulAt
          rw [if_neg (by simp; omega), if_pos (by simp; omega)]
          congr 1
          · exact congrArg a (Fin.ext (by simp; omega))
          · exact congrArg a (Fin.ext (by simp; omega))
        have htail : (fun r : Fin n => mulAt (⟨j.val - 1, by omega⟩ : Fin (n + 1)) a r.succ) =
            fun r : Fin n => a r.succ.succ := by
          funext r
          simp only [mulAt, Fin.val_succ]
          split_ifs <;> try omega
          rfl
        rw [hmul0, htail, mul_smul]
      · have hjne1 : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp; omega
        have hjle' : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≤ n := by simp; omega
        simp only [dif_neg hjne0, dif_pos hjle, dif_pos hi0, dif_pos hi0',
          dif_neg hjne1, dif_pos hjle']
        have hmul0 : mulAt (⟨j.val - 1, by omega⟩ : Fin (n + 1)) a 0 = a 0 := by
          unfold mulAt
          rw [if_pos (by simp; omega)]
          rfl
        have htail : (fun r : Fin n => mulAt (⟨j.val - 1, by omega⟩ : Fin (n + 1)) a r.succ) =
            mulAt ⟨j.val - 1 - 1, by omega⟩ (fun r => a r.succ) := by
          have hs : (⟨j.val - 1, by omega⟩ : Fin (n + 1)) = (⟨j.val - 1 - 1, by omega⟩ : Fin n).succ :=
            Fin.ext (by simp; omega)
          rw [hs, mulAt_succ_eq]
        rw [hmul0, htail]
    · have hjne1 : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp; omega
      have hjnle' : ¬ ((⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≤ n) := by simp; omega
      simp only [dif_neg hjne0, dif_neg hjle, dif_pos hi0, dif_pos hi0',
        dif_neg hjne1, dif_neg hjnle']
      have h0 : (a (0 : Fin (n + 1)).castSucc) = a 0 := congrArg a (Fin.ext rfl)
      have hlast : a (Fin.last n).succ = a (Fin.last (n + 1)) :=
        congrArg a (Fin.ext (by simp))
      have hmid : (fun r : Fin n => a r.succ.castSucc) = fun r : Fin n => a r.castSucc.succ := by
        funext r; exact congrArg a (Fin.ext (by simp))
      rw [h0, hlast, hmid]
      exact (smul_comm (a 0) (MulOpposite.op (a (Fin.last (n + 1)))) _).symm
  · have hjne0 : j.val ≠ 0 := by omega
    have hine0' : (i.castSucc : Fin (n + 3)).val ≠ 0 := by simp [hi0]
    have hile' : (i.castSucc : Fin (n + 3)).val ≤ n + 1 := by simp; omega
    have hjne0' : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≠ 0 := by simp; omega
    by_cases hile : i.val ≤ n
    · by_cases hjle : j.val ≤ n + 1
      · have hjle' : (⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≤ n := by simp; omega
        simp only [dif_neg hjne0, dif_pos hjle, dif_neg hi0, dif_pos hile,
          dif_neg hine0', dif_pos hile', dif_neg hjne0', dif_pos hjle']
        congr 1
        have hlt' : (⟨(i.castSucc : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 1)).val <
            (⟨j.val - 1, by omega⟩ : Fin (n + 1)).val := by simp; omega
        have h := mulAt_mulAt_of_lt hlt' a
        convert h using 2
        exact Fin.ext (by simp)
      · have hjnle' : ¬ ((⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≤ n) := by simp; omega
        simp only [dif_neg hjne0, dif_neg hjle, dif_neg hi0, dif_pos hile,
          dif_neg hine0', dif_pos hile', dif_neg hjne0', dif_neg hjnle']
        have hlast : mulAt (⟨(i.castSucc : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 1)) a (Fin.last n) =
            a (Fin.last (n + 1)) := by
          unfold mulAt
          rw [if_neg (by simp; omega), if_neg (by simp; omega)]
          exact congrArg a (Fin.ext (by simp))
        have hinit : mulAt (⟨i.val - 1, by omega⟩ : Fin n) (fun r => a r.castSucc) =
            fun r => mulAt (⟨(i.castSucc : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 1)) a r.castSucc := by
          have hc : (⟨(i.castSucc : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 1)) =
              (⟨i.val - 1, by omega⟩ : Fin n).castSucc := Fin.ext (by simp)
          rw [hc, mulAt_castSucc_eq]
        rw [hlast, hinit]
    · have hjgt : ¬ (j.val ≤ n + 1) := by omega
      have hjnle' : ¬ ((⟨j.val - 1, by omega⟩ : Fin (n + 2)).val ≤ n) := by simp; omega
      simp only [dif_neg hjne0, dif_neg hjgt, dif_neg hi0, dif_neg hile,
        dif_neg hine0', dif_pos hile', dif_neg hjne0', dif_neg hjnle']
      have hlast : mulAt (⟨(i.castSucc : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 1)) a (Fin.last n) =
          a (Fin.last n).castSucc * a (Fin.last (n + 1)) := by
        unfold mulAt
        rw [if_neg (by simp; omega), if_pos (by simp; omega)]
        congr 1
        · exact congrArg a (Fin.ext (by simp; omega))
        · exact congrArg a (Fin.ext (by simp; omega))
      have hinit : (fun r : Fin n => mulAt (⟨(i.castSucc : Fin (n + 3)).val - 1, by omega⟩ : Fin (n + 1)) a r.castSucc) =
          fun r : Fin n => a r.castSucc.castSucc := by
        funext r
        simp only [mulAt, Fin.val_castSucc]
        split_ifs <;> try omega
        rfl
      rw [hlast, hinit, MulOpposite.op_mul, mul_smul]

private theorem part1_complex_law (n : ℕ) :
    (hochschildDiff k A M (n + 1)).comp (hochschildDiff k A M n) = 0 := by
  ext f a
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, zero_apply]
  rw [hochschildDiff_eq_sum_faceTerm]
  simp_rw [faceTerm_hochschildDiff, Finset.smul_sum, smul_smul, ← pow_add]
  rw [← Finset.sum_product']
  let S : Finset (Fin (n + 3) × Fin (n + 2)) := Finset.univ
  have hsplit : ∑ p ∈ S, (-1 : k) ^ (p.1.val + p.2.val) • face2 n f p.1 p.2 a =
      (∑ p ∈ S.filter (fun p => p.2.val < p.1.val),
        (-1 : k) ^ (p.1.val + p.2.val) • face2 n f p.1 p.2 a) +
      (∑ p ∈ S.filter (fun p => ¬ (p.2.val < p.1.val)),
        (-1 : k) ^ (p.1.val + p.2.val) • face2 n f p.1 p.2 a) :=
    (Finset.sum_filter_add_sum_filter_not S (fun p => p.2.val < p.1.val) _).symm
  change ∑ p ∈ S, (-1 : k) ^ (p.1.val + p.2.val) • face2 n f p.1 p.2 a = 0
  rw [hsplit]
  have hbij :
      ∑ p ∈ S.filter (fun p => ¬ (p.2.val < p.1.val)),
        (-1 : k) ^ (p.1.val + p.2.val) • face2 n f p.1 p.2 a =
      ∑ p ∈ S.filter (fun p => p.2.val < p.1.val),
        (-1 : k) ^ (p.2.val + (p.1.val - 1)) • face2 n f p.1 p.2 a := by
    symm
    refine Finset.sum_bij (fun p hp => (p.2.castSucc, ⟨p.1.val - 1, by
        have := (Finset.mem_filter.mp hp).2; omega⟩)) ?_ ?_ ?_ ?_
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
      simp; omega
    · intro p₁ hp₁ p₂ hp₂ h
      have hlt₁ : p₁.2.val < p₁.1.val := (Finset.mem_filter.mp hp₁).2
      have hlt₂ : p₂.2.val < p₂.1.val := (Finset.mem_filter.mp hp₂).2
      have h1 : p₁.2.castSucc = p₂.2.castSucc := congrArg Prod.fst h
      have h2 : p₁.1.val - 1 = p₂.1.val - 1 := congrArg (fun q => q.2.val) h
      exact Prod.ext (Fin.ext (by omega)) (Fin.castSucc_injective _ h1)
    · intro q hq
      have hge : q.1.val ≤ q.2.val := by
        have := (Finset.mem_filter.mp hq).2; omega
      refine ⟨(q.2.succ, ⟨q.1.val, by omega⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and, S]
        simp; omega
      · exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
    · intro p hp
      have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
      rw [face2_cosimplicial n f p.1 p.2 hlt a]
      rfl
  rw [hbij, ← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero fun p hp => ?_
  have hlt : p.2.val < p.1.val := (Finset.mem_filter.mp hp).2
  rw [← add_smul]
  have hexp : p.1.val + p.2.val = (p.2.val + (p.1.val - 1)) + 1 := by omega
  rw [hexp, pow_succ]
  have hzero : (-1 : k) ^ (p.2.val + (p.1.val - 1)) * (-1 : k) +
      (-1 : k) ^ (p.2.val + (p.1.val - 1)) = 0 := by ring
  rw [hzero, zero_smul]

end ComplexLaw

section DegreeZero

variable (k A M : Type) [CommRing k] [Ring A] [Algebra k A]
  [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
  [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]

private def evalZeroEquiv : HochschildCochain k A M 0 ≃ₗ[k] M where
  toFun f := f Fin.elim0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun m :=
    { toFun := fun _ => m
      map_update_add' := fun _ i => Fin.elim0 i
      map_update_smul' := fun _ i => Fin.elim0 i }
  left_inv f := by
    ext a
    exact congrArg f (funext fun i => Fin.elim0 i)
  right_inv _ := rfl

private lemma mem_ker_diff0_iff (f : HochschildCochain k A M 0) :
    f ∈ LinearMap.ker (hochschildDiff k A M 0) ↔
      ∀ a : A, a • f Fin.elim0 = MulOpposite.op a • f Fin.elim0 := by
  rw [LinearMap.mem_ker]
  constructor
  · intro h a
    have h0 := congrArg (fun g : HochschildCochain k A M 1 => g (fun _ => a)) h
    change a • f (fun j => a) + (∑ i : Fin 0, (-1 : k) ^ (i.val + 1) • f (mulAt i (fun _ => a))) +
      (-1 : k) ^ 1 • (MulOpposite.op a • f (fun j => a)) = 0 at h0
    have hel : (fun _ : Fin 0 => a) = Fin.elim0 := funext fun i => Fin.elim0 i
    simp only [hel, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_one,
      neg_one_smul] at h0
    exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using h0)
  · intro h
    ext v
    change v 0 • f (fun j => v j.succ) +
      (∑ i : Fin 0, (-1 : k) ^ (i.val + 1) • f (mulAt i v)) +
      (-1 : k) ^ 1 • (MulOpposite.op (v (Fin.last 0)) • f (fun j => v j.castSucc)) = 0
    have h1 : (fun j : Fin 0 => v j.succ) = Fin.elim0 := funext fun i => Fin.elim0 i
    have h2 : (fun j : Fin 0 => v j.castSucc) = Fin.elim0 := funext fun i => Fin.elim0 i
    have hlast : v (Fin.last 0) = v 0 := rfl
    simp only [h1, h2, hlast, Finset.univ_eq_empty, Finset.sum_empty, add_zero, pow_one,
      neg_one_smul, h (v 0), add_neg_cancel]

private def hh0CenterEquiv (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    HochschildCohomology k A A 0 ≃ₗ[k] Subalgebra.center k A where
  toFun f :=
    ⟨f.1 Fin.elim0, by
      rw [Subalgebra.mem_center_iff]
      intro a
      exact (mem_ker_diff0_iff k A A f.1).mp f.2 a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z :=
    ⟨(evalZeroEquiv k A A).symm z.1, by
      rw [mem_ker_diff0_iff]
      intro a
      exact (Subalgebra.mem_center_iff.mp z.2) a⟩
  left_inv f := Subtype.ext ((evalZeroEquiv k A A).left_inv f.1)
  right_inv z := Subtype.ext rfl

private def hh0TraceEquiv (k A : Type) [CommRing k] [Ring A] [Algebra k A] :
    HochschildCohomology k A (DualBimodule k A) 0 ≃ₗ[k] TraceFunctionals k A where
  toFun f :=
    ⟨(f.1 Fin.elim0).toDual, by
      intro x y
      have h := (mem_ker_diff0_iff k A (DualBimodule k A) f.1).mp f.2 y
      have hx := congrArg (fun ψ : DualBimodule k A => ψ.toDual x) h
      exact hx⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun φ :=
    ⟨(evalZeroEquiv k A (DualBimodule k A)).symm ⟨φ.1⟩, by
      rw [mem_ker_diff0_iff]
      intro a
      exact congrArg DualBimodule.mk <| LinearMap.ext fun x => φ.2 x a⟩
  left_inv f := Subtype.ext ((evalZeroEquiv k A (DualBimodule k A)).left_inv f.1)
  right_inv φ := Subtype.ext rfl

end DegreeZero

section ContravariantFunctor

private def pullCochain {k A B : Type} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (n : ℕ) :
    HochschildCochain k B (DualBimodule k B) n →ₗ[k]
      HochschildCochain k A (DualBimodule k A) n where
  toFun φ :=
    { toFun := fun a => ⟨(φ (fun i => f (a i))).toDual.comp f.toLinearMap⟩
      map_update_add' := fun a j x y => by
        have hupd : ∀ z : A, (fun i => f (Function.update a j z i)) =
            Function.update (fun i => f (a i)) j (f z) := by
          intro z; funext i
          by_cases h : i = j
          · subst h; simp
          · simp [Function.update_of_ne h]
        refine congrArg DualBimodule.mk <| LinearMap.ext fun t => ?_
        simp only [hupd, map_add, φ.map_update_add]
        rfl
      map_update_smul' := fun a j c x => by
        have hupd : ∀ z : A, (fun i => f (Function.update a j z i)) =
            Function.update (fun i => f (a i)) j (f z) := by
          intro z; funext i
          by_cases h : i = j
          · subst h; simp
          · simp [Function.update_of_ne h]
        refine congrArg DualBimodule.mk <| LinearMap.ext fun t => ?_
        simp only [hupd, map_smul, φ.map_update_smul]
        rfl }
  map_add' _ _ := by
    ext a
    exact congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl
  map_smul' _ _ := by
    ext a
    exact congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl

private lemma mulAt_comp_algHom {k A B : Type} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) {n : ℕ} (i : Fin n) (a : Fin (n + 1) → A) :
    (fun j => f (mulAt i a j)) = mulAt i (fun j => f (a j)) := by
  funext j
  simp only [mulAt]
  split_ifs
  · rfl
  · exact map_mul f _ _
  · rfl

private lemma toDual_finset_sum {k A : Type} [CommRing k] [Ring A] [Algebra k A]
    {ι : Type} (s : Finset ι) (g : ι → DualBimodule k A) (x : A) :
    (∑ i ∈ s, g i).toDual x = ∑ i ∈ s, (g i).toDual x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((g a).toDual x + ·) ih

private lemma pullCochain_comm_diff {k A B : Type} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (n : ℕ) (φ : HochschildCochain k B (DualBimodule k B) n) :
    hochschildDiff k A (DualBimodule k A) n (pullCochain f n φ) =
      pullCochain f (n + 1) (hochschildDiff k B (DualBimodule k B) n φ) := by
  ext a
  refine congrArg DualBimodule.mk <| LinearMap.ext fun x => ?_
  change (φ (fun j => f (a j.succ))).toDual (f (x * a 0)) +
    (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • (pullCochain f n φ (mulAt i a))).toDual x +
    (-1 : k) ^ (n + 1) • (φ (fun j => f (a j.castSucc))).toDual (f (a (Fin.last n) * x)) =
    (φ (fun j => f (a j.succ))).toDual (f x * f (a 0)) +
    (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • φ (mulAt i (fun j => f (a j)))).toDual (f x) +
    (-1 : k) ^ (n + 1) • (φ (fun j => f (a j.castSucc))).toDual (f (a (Fin.last n)) * f x)
  rw [map_mul f, map_mul f, toDual_finset_sum, toDual_finset_sum]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  change (-1 : k) ^ (i.val + 1) • (φ (fun j => f (mulAt i a j))).toDual (f x) =
    (-1 : k) ^ (i.val + 1) • (φ (mulAt i (fun j => f (a j)))).toDual (f x)
  rw [mulAt_comp_algHom]

private lemma pullCochain_id {k A : Type} [CommRing k] [Ring A] [Algebra k A] (n : ℕ) :
    pullCochain (AlgHom.id k A) n = LinearMap.id := by
  ext φ a
  exact congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl

private lemma pullCochain_comp {k A B C : Type} [CommRing k]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    (f : A →ₐ[k] B) (g : B →ₐ[k] C) (n : ℕ) :
    pullCochain (g.comp f) n = (pullCochain f n).comp (pullCochain g n) := by
  ext φ a
  exact congrArg DualBimodule.mk <| LinearMap.ext fun _ => rfl

private def pullKer {k A B : Type} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) (n : ℕ) :
    LinearMap.ker (hochschildDiff k B (DualBimodule k B) n) →ₗ[k]
      LinearMap.ker (hochschildDiff k A (DualBimodule k A) n) where
  toFun φ :=
    ⟨pullCochain f n φ.1, by
      rw [LinearMap.mem_ker, pullCochain_comm_diff, LinearMap.mem_ker.mp φ.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def pullHH {k A B : Type} [CommRing k] [Ring A] [Algebra k A]
    [Ring B] [Algebra k B] (f : A →ₐ[k] B) :
    ∀ n : ℕ, HochschildCohomology k B (DualBimodule k B) n →ₗ[k]
      HochschildCohomology k A (DualBimodule k A) n
  | 0 => pullKer f 0
  | n + 1 =>
    Submodule.mapQ
      (Submodule.comap (LinearMap.ker (hochschildDiff k B (DualBimodule k B) (n + 1))).subtype
        (LinearMap.range (hochschildDiff k B (DualBimodule k B) n)))
      (Submodule.comap (LinearMap.ker (hochschildDiff k A (DualBimodule k A) (n + 1))).subtype
        (LinearMap.range (hochschildDiff k A (DualBimodule k A) n)))
      (pullKer f (n + 1))
      (by
        rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
        refine ⟨pullCochain f n ψ, ?_⟩
        change hochschildDiff k A (DualBimodule k A) n (pullCochain f n ψ) = pullCochain f (n + 1) φ
        rw [pullCochain_comm_diff, hψ]; rfl)

private lemma pullHH_id {k A : Type} [CommRing k] [Ring A] [Algebra k A] (n : ℕ) :
    pullHH (AlgHom.id k A) n = LinearMap.id := by
  cases n with
  | zero =>
    refine LinearMap.ext fun φ => Subtype.ext ?_
    exact congrArg (fun L => L φ.1) (pullCochain_id (k := k) (A := A) 0)
  | succ n =>
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun φ => ?_
    change Submodule.Quotient.mk (pullKer (AlgHom.id k A) (n + 1) φ) = Submodule.Quotient.mk φ
    exact congrArg Submodule.Quotient.mk <| Subtype.ext <|
      congrArg (fun L => L φ.1) (pullCochain_id (k := k) (A := A) (n + 1))

private lemma pullHH_comp {k A B C : Type} [CommRing k]
    [Ring A] [Algebra k A] [Ring B] [Algebra k B] [Ring C] [Algebra k C]
    (f : A →ₐ[k] B) (g : B →ₐ[k] C) (n : ℕ) :
    pullHH (g.comp f) n = (pullHH f n).comp (pullHH g n) := by
  cases n with
  | zero =>
    refine LinearMap.ext fun φ => Subtype.ext ?_
    exact congrArg (fun L => L φ.1) (pullCochain_comp f g 0)
  | succ n =>
    refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun φ => ?_
    change Submodule.Quotient.mk (pullKer (g.comp f) (n + 1) φ) =
      Submodule.Quotient.mk (pullKer f (n + 1) (pullKer g (n + 1) φ))
    exact congrArg Submodule.Quotient.mk <| Subtype.ext <|
      congrArg (fun L => L φ.1) (pullCochain_comp f g (n + 1))

end ContravariantFunctor

section SymmetricAlgebra

private def postCompCochain {k A M N : Type} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N]
    (Φ : M →ₗ[k] N) (n : ℕ) :
    HochschildCochain k A M n →ₗ[k] HochschildCochain k A N n where
  toFun f := Φ.compMultilinearMap f
  map_add' _ _ := by ext a; exact map_add Φ _ _
  map_smul' _ _ := by ext a; exact map_smul Φ _ _

private lemma postCompCochain_comm_diff {k A M N : Type} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass k Aᵐᵒᵖ N]
    (Φ : M →ₗ[k] N)
    (hL : ∀ (a : A) (m : M), Φ (a • m) = a • Φ m)
    (hR : ∀ (a : A) (m : M), Φ (MulOpposite.op a • m) = MulOpposite.op a • Φ m)
    (n : ℕ) (f : HochschildCochain k A M n) :
    hochschildDiff k A N n (postCompCochain Φ n f) =
      postCompCochain Φ (n + 1) (hochschildDiff k A M n f) := by
  ext a
  change a 0 • Φ (f (fun j => a j.succ)) +
    (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • Φ (f (mulAt i a))) +
    (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • Φ (f (fun j => a j.castSucc))) =
    Φ (a 0 • f (fun j => a j.succ) +
      (∑ i : Fin n, (-1 : k) ^ (i.val + 1) • f (mulAt i a)) +
      (-1 : k) ^ (n + 1) • (MulOpposite.op (a (Fin.last n)) • f (fun j => a j.castSucc)))
  simp only [map_add, map_sum, map_smul, hL, hR]

private def postCompKer {k A M N : Type} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass k Aᵐᵒᵖ N]
    (Φ : M →ₗ[k] N)
    (hL : ∀ (a : A) (m : M), Φ (a • m) = a • Φ m)
    (hR : ∀ (a : A) (m : M), Φ (MulOpposite.op a • m) = MulOpposite.op a • Φ m)
    (n : ℕ) :
    LinearMap.ker (hochschildDiff k A M n) →ₗ[k]
      LinearMap.ker (hochschildDiff k A N n) where
  toFun f :=
    ⟨postCompCochain Φ n f.1, by
      rw [LinearMap.mem_ker, postCompCochain_comm_diff Φ hL hR, LinearMap.mem_ker.mp f.2, map_zero]⟩
  map_add' _ _ := Subtype.ext (map_add _ _ _)
  map_smul' _ _ := Subtype.ext (map_smul _ _ _)

private def postCompHH {k A M N : Type} [CommRing k] [Ring A] [Algebra k A]
    [AddCommGroup M] [Module k M] [Module A M] [Module Aᵐᵒᵖ M]
    [IsScalarTower k A M] [IsScalarTower k Aᵐᵒᵖ M] [SMulCommClass k Aᵐᵒᵖ M]
    [AddCommGroup N] [Module k N] [Module A N] [Module Aᵐᵒᵖ N]
    [IsScalarTower k A N] [IsScalarTower k Aᵐᵒᵖ N] [SMulCommClass k Aᵐᵒᵖ N]
    (Φ : M →ₗ[k] N)
    (hL : ∀ (a : A) (m : M), Φ (a • m) = a • Φ m)
    (hR : ∀ (a : A) (m : M), Φ (MulOpposite.op a • m) = MulOpposite.op a • Φ m) :
    ∀ n : ℕ, HochschildCohomology k A M n →ₗ[k] HochschildCohomology k A N n
  | 0 => postCompKer Φ hL hR 0
  | n + 1 =>
    Submodule.mapQ
      (Submodule.comap (LinearMap.ker (hochschildDiff k A M (n + 1))).subtype
        (LinearMap.range (hochschildDiff k A M n)))
      (Submodule.comap (LinearMap.ker (hochschildDiff k A N (n + 1))).subtype
        (LinearMap.range (hochschildDiff k A N n)))
      (postCompKer Φ hL hR (n + 1))
      (by
        rintro ⟨f, hf⟩ ⟨g, hg⟩
        refine ⟨postCompCochain Φ n g, ?_⟩
        change hochschildDiff k A N n (postCompCochain Φ n g) = postCompCochain Φ (n + 1) f
        rw [postCompCochain_comm_diff Φ hL hR, hg]; rfl)

private def symmetricEquivHH {k A : Type} [CommRing k] [Ring A] [Algebra k A]
    (Φ : A ≃ₗ[k] DualBimodule k A)
    (hL : ∀ a x : A, Φ (a * x) = a • Φ x)
    (hR : ∀ a x : A, Φ (x * a) = MulOpposite.op a • Φ x) (n : ℕ) :
    HochschildCohomology k A A n ≃ₗ[k]
      HochschildCohomology k A (DualBimodule k A) n := by
  have hL' : ∀ (a : A) (m : A), Φ.toLinearMap (a • m) = a • Φ.toLinearMap m := hL
  have hR' : ∀ (a : A) (m : A), Φ.toLinearMap (MulOpposite.op a • m) =
      MulOpposite.op a • Φ.toLinearMap m := hR
  have hLinv : ∀ (a : A) (φ : DualBimodule k A), Φ.symm.toLinearMap (a • φ) =
      a • Φ.symm.toLinearMap φ := fun a φ => by
    apply Φ.injective
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change a • φ = Φ (a * Φ.symm φ)
    rw [hL, Φ.apply_symm_apply]
  have hRinv : ∀ (a : A) (φ : DualBimodule k A), Φ.symm.toLinearMap (MulOpposite.op a • φ) =
      MulOpposite.op a • Φ.symm.toLinearMap φ := fun a φ => by
    apply Φ.injective
    simp only [LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]
    change MulOpposite.op a • φ = Φ (Φ.symm φ * a)
    rw [hR, Φ.apply_symm_apply]
  refine LinearEquiv.ofLinearMap
    (postCompHH Φ.toLinearMap hL' hR' n)
    (postCompHH Φ.symm.toLinearMap hLinv hRinv n) ?_ ?_
  · cases n with
    | zero =>
      refine LinearMap.ext fun f => Subtype.ext <| MultilinearMap.ext fun a => ?_
      exact Φ.apply_symm_apply (f.1 a)
    | succ n =>
      refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun f => ?_
      change Submodule.Quotient.mk
        (postCompKer Φ.toLinearMap hL' hR' (n + 1)
          (postCompKer Φ.symm.toLinearMap hLinv hRinv (n + 1) f)) = Submodule.Quotient.mk f
      congr 1
      refine Subtype.ext ?_
      ext a
      exact Φ.apply_symm_apply (f.1 a)
  · cases n with
    | zero =>
      refine LinearMap.ext fun f => Subtype.ext <| MultilinearMap.ext fun a => ?_
      exact Φ.symm_apply_apply (f.1 a)
    | succ n =>
      refine LinearMap.ext fun q => Submodule.Quotient.induction_on _ q fun f => ?_
      change Submodule.Quotient.mk
        (postCompKer Φ.symm.toLinearMap hLinv hRinv (n + 1)
          (postCompKer Φ.toLinearMap hL' hR' (n + 1) f)) = Submodule.Quotient.mk f
      congr 1
      refine Subtype.ext ?_
      ext a
      exact Φ.symm_apply_apply (f.1 a)

end SymmetricAlgebra

section Counterexample

private structure UpperTri2 (k : Type) where
  a : k
  b : k
  c : k

private lemma UpperTri2.ext {k : Type} {x y : UpperTri2 k}
    (ha : x.a = y.a) (hb : x.b = y.b) (hc : x.c = y.c) : x = y := by
  cases x; cases y; simp only at ha hb hc; subst ha hb hc; rfl

private instance instRingUpperTri2 (k : Type) [CommRing k] : Ring (UpperTri2 k) where
  add x y := ⟨x.a + y.a, x.b + y.b, x.c + y.c⟩
  zero := ⟨0, 0, 0⟩
  neg x := ⟨-x.a, -x.b, -x.c⟩
  sub x y := ⟨x.a - y.a, x.b - y.b, x.c - y.c⟩
  nsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  zsmul n x := ⟨n • x.a, n • x.b, n • x.c⟩
  mul x y := ⟨x.a * y.a, x.a * y.b + x.b * y.c, x.c * y.c⟩
  one := ⟨1, 0, 1⟩
  natCast n := ⟨n, 0, n⟩
  intCast n := ⟨n, 0, n⟩
  add_assoc x y z := UpperTri2.ext (add_assoc _ _ _) (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := UpperTri2.ext (zero_add _) (zero_add _) (zero_add _)
  add_zero x := UpperTri2.ext (add_zero _) (add_zero _) (add_zero _)
  nsmul_zero x := UpperTri2.ext (zero_smul ℕ _) (zero_smul ℕ _) (zero_smul ℕ _)
  nsmul_succ n x := UpperTri2.ext (succ_nsmul _ _) (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := UpperTri2.ext (zero_smul ℤ _) (zero_smul ℤ _) (zero_smul ℤ _)
  zsmul_succ' n x := UpperTri2.ext (SubNegMonoid.zsmul_succ' _ _)
    (SubNegMonoid.zsmul_succ' _ _) (SubNegMonoid.zsmul_succ' _ _)
  zsmul_neg' n x := UpperTri2.ext (SubNegMonoid.zsmul_neg' _ _)
    (SubNegMonoid.zsmul_neg' _ _) (SubNegMonoid.zsmul_neg' _ _)
  sub_eq_add_neg x y := UpperTri2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel x := UpperTri2.ext (neg_add_cancel _) (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := UpperTri2.ext (add_comm _ _) (add_comm _ _) (add_comm _ _)
  left_distrib x y z := UpperTri2.ext (mul_add _ _ _)
    (show x.a * (y.b + z.b) + x.b * (y.c + z.c) = (x.a * y.b + x.b * y.c) + (x.a * z.b + x.b * z.c) by ring)
    (mul_add _ _ _)
  right_distrib x y z := UpperTri2.ext (add_mul _ _ _)
    (show (x.a + y.a) * z.b + (x.b + y.b) * z.c = (x.a * z.b + x.b * z.c) + (y.a * z.b + y.b * z.c) by ring)
    (add_mul _ _ _)
  zero_mul x := UpperTri2.ext (zero_mul _) (show 0 * x.b + 0 * x.c = 0 by ring) (zero_mul _)
  mul_zero x := UpperTri2.ext (mul_zero _) (show x.a * 0 + x.b * 0 = 0 by ring) (mul_zero _)
  mul_assoc x y z := UpperTri2.ext (mul_assoc _ _ _)
    (show (x.a * y.a) * z.b + (x.a * y.b + x.b * y.c) * z.c =
      x.a * (y.a * z.b + y.b * z.c) + x.b * (y.c * z.c) by ring)
    (mul_assoc _ _ _)
  one_mul x := UpperTri2.ext (one_mul _) (show 1 * x.b + 0 * x.c = x.b by ring) (one_mul _)
  mul_one x := UpperTri2.ext (mul_one _) (show x.a * 0 + x.b * 1 = x.b by ring) (mul_one _)
  natCast_zero := UpperTri2.ext Nat.cast_zero rfl Nat.cast_zero
  natCast_succ n := UpperTri2.ext (Nat.cast_succ n) (add_zero 0).symm (Nat.cast_succ n)
  intCast_ofNat n := UpperTri2.ext (Int.cast_natCast n) rfl (Int.cast_natCast n)
  intCast_negSucc n := UpperTri2.ext (Int.cast_negSucc n) neg_zero.symm (Int.cast_negSucc n)

private instance instAlgebraUpperTri2 (k : Type) [CommRing k] : Algebra k (UpperTri2 k) where
  smul r x := ⟨r * x.a, r * x.b, r * x.c⟩
  algebraMap :=
    { toFun := fun r => ⟨r, 0, r⟩
      map_one' := rfl
      map_mul' := fun r s => UpperTri2.ext rfl (show 0 = r * 0 + 0 * s by ring) rfl
      map_zero' := rfl
      map_add' := fun r s => UpperTri2.ext rfl (show 0 = 0 + 0 by ring) rfl }
  commutes' r x := UpperTri2.ext (mul_comm r x.a)
    (show r * x.b + 0 * x.c = x.a * 0 + x.b * r by ring) (mul_comm r x.c)
  smul_def' r x := UpperTri2.ext rfl (show r * x.b = r * x.b + 0 * x.c by ring) rfl

private def upperTri2CenterEquiv (k : Type) [CommRing k] :
    Subalgebra.center k (UpperTri2 k) ≃ₗ[k] k where
  toFun x := x.1.a
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun t :=
    ⟨⟨t, 0, t⟩, Subalgebra.mem_center_iff.mpr fun y => UpperTri2.ext (mul_comm y.a t)
      (show y.a * 0 + y.b * t = t * y.b + 0 * y.c by ring) (mul_comm y.c t)⟩
  left_inv x := by
    refine Subtype.ext ?_
    have h1 := (Subalgebra.mem_center_iff.mp x.2) ⟨1, 0, 0⟩
    have h2 := (Subalgebra.mem_center_iff.mp x.2) ⟨0, 1, 0⟩
    have hb : x.1.b = 0 := by
      have := congrArg UpperTri2.b h1
      change 1 * x.1.b + 0 * x.1.c = x.1.a * 0 + x.1.b * 0 at this
      simpa using this
    have hac : x.1.c = x.1.a := by
      have := congrArg UpperTri2.b h2
      change 0 * x.1.b + 1 * x.1.c = x.1.a * 1 + x.1.b * 0 at this
      simpa using this
    exact UpperTri2.ext rfl hb.symm hac.symm
  right_inv _ := rfl

private def upperTri2TraceEquiv (k : Type) [CommRing k] :
    TraceFunctionals k (UpperTri2 k) ≃ₗ[k] (Fin 2 → k) where
  toFun φ := fun i => if i = 0 then φ.1 ⟨1, 0, 0⟩ else φ.1 ⟨0, 0, 1⟩
  map_add' φ ψ := by funext i; fin_cases i <;> rfl
  map_smul' r φ := by funext i; fin_cases i <;> rfl
  invFun p :=
    ⟨{ toFun := fun x => p 0 * x.a + p 1 * x.c
       map_add' := fun x y => by change p 0 * (x.a + y.a) + p 1 * (x.c + y.c) = _; ring
       map_smul' := fun r x => by change p 0 * (r * x.a) + p 1 * (r * x.c) = r * _; ring },
     fun x y => by
       change p 0 * (x.a * y.a) + p 1 * (x.c * y.c) = p 0 * (y.a * x.a) + p 1 * (y.c * x.c)
       ring⟩
  left_inv φ := by
    refine Subtype.ext <| LinearMap.ext fun x => ?_
    have hb : φ.1 ⟨0, 1, 0⟩ = 0 := by
      have h := φ.2 ⟨1, 0, 0⟩ ⟨0, 1, 0⟩
      have hl : (⟨1, 0, 0⟩ : UpperTri2 k) * ⟨0, 1, 0⟩ = ⟨0, 1, 0⟩ :=
        UpperTri2.ext (show 1 * 0 = 0 by ring) (show 1 * 1 + 0 * 0 = 1 by ring) (show 0 * 0 = 0 by ring)
      have hr : (⟨0, 1, 0⟩ : UpperTri2 k) * ⟨1, 0, 0⟩ = 0 :=
        UpperTri2.ext (show 0 * 1 = 0 by ring) (show 0 * 0 + 1 * 0 = 0 by ring) (show 0 * 0 = 0 by ring)
      rw [hl, hr, map_zero] at h
      exact h
    have hx : x = x.a • (⟨1, 0, 0⟩ : UpperTri2 k) + x.b • ⟨0, 1, 0⟩ + x.c • ⟨0, 0, 1⟩ :=
      UpperTri2.ext (by change x.a = x.a * 1 + x.b * 0 + x.c * 0; ring)
        (by change x.b = x.a * 0 + x.b * 1 + x.c * 0; ring)
        (by change x.c = x.a * 0 + x.b * 0 + x.c * 1; ring)
    conv_rhs => rw [hx]
    simp only [map_add, map_smul, hb, smul_eq_mul, mul_zero, add_zero]
    change φ.1 ⟨1, 0, 0⟩ * x.a + φ.1 ⟨0, 0, 1⟩ * x.c =
      x.a * φ.1 ⟨1, 0, 0⟩ + x.c * φ.1 ⟨0, 0, 1⟩
    ring
  right_inv p := by
    funext i
    fin_cases i <;> simp

private theorem part5_counterexample (k : Type) [Field k] :
    ∃ (A : Type) (_ : Ring A) (_ : Algebra k A),
      Module.finrank k (HochschildCohomology k A A 0) = 1 ∧
      Module.finrank k (HochschildCohomology k A (DualBimodule k A) 0) = 2 := by
  refine ⟨UpperTri2 k, inferInstance, inferInstance, ?_, ?_⟩
  · have e := (hh0CenterEquiv k (UpperTri2 k)).trans (upperTri2CenterEquiv k)
    rw [e.finrank_eq, Module.finrank_self]
  · have e := (hh0TraceEquiv k (UpperTri2 k)).trans (upperTri2TraceEquiv k)
    rw [e.finrank_eq, Module.finrank_eq_card_basis (Pi.basisFun k (Fin 2))]
    simp

end Counterexample

end OMA.P_mo_262982

theorem OMA.solution : type_of% @OMA.S_mo_262982.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro k A M _ _ _ _ _ _ _ _ _ _ _ n
    exact OMA.P_mo_262982.part1_complex_law n
  · intro k A _ _ _
    exact ⟨⟨OMA.P_mo_262982.hh0CenterEquiv k A⟩, ⟨OMA.P_mo_262982.hh0TraceEquiv k A⟩⟩
  · intro k _ n
    refine ⟨fun f => OMA.P_mo_262982.pullHH f n, ?_, ?_⟩
    · intro A _ _
      exact OMA.P_mo_262982.pullHH_id n
    · intro A B C _ _ _ _ _ _ f g
      exact OMA.P_mo_262982.pullHH_comp f g n
  · intro k A _ _ _ ⟨Φ, hL, hR⟩ n
    exact ⟨OMA.P_mo_262982.symmetricEquivHH Φ hL hR n⟩
  · intro k _
    exact OMA.P_mo_262982.part5_counterexample k
