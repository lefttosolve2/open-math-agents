import OMAStatements.S_mo_391970

namespace OMA.P_mo_391970

open OMA.S_mo_391970 CategoryTheory CategoryTheory.Limits AlgebraicTopology Simplicial Opposite

private abbrev R : Type := ZMod 4

private def cast2 : R →+* ZMod 2 := ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

private structure MObj (n : ℕ) where
  v : Fin (n + 1) → ZMod 2
  e : Fin (n + 1) → Fin (n + 1) → R
  diag : ∀ i, e i i = 0
  antisymm : ∀ i j, e i j + e j i = 0
  compat : ∀ i j, cast2 (e i j) = v j - v i

private lemma MObj.ext {n : ℕ} {x y : MObj n} (hv : x.v = y.v) (he : x.e = y.e) : x = y := by
  cases x; cases y; congr

private instance {n : ℕ} : AddCommGroup (MObj n) where
  add x y :=
    { v := fun i => x.v i + y.v i
      e := fun i j => x.e i j + y.e i j
      diag := fun i => by rw [x.diag, y.diag, add_zero]
      antisymm := fun i j => by
        calc (x.e i j + y.e i j) + (x.e j i + y.e j i)
            = (x.e i j + x.e j i) + (y.e i j + y.e j i) := by ring
          _ = 0 := by rw [x.antisymm, y.antisymm, add_zero]
      compat := fun i j => by rw [map_add, x.compat, y.compat]; ring }
  add_assoc _ _ _ := MObj.ext (funext fun _ => add_assoc _ _ _)
    (funext fun _ => funext fun _ => add_assoc _ _ _)
  zero :=
    { v := fun _ => 0
      e := fun _ _ => 0
      diag := fun _ => rfl
      antisymm := fun _ _ => by simp
      compat := fun _ _ => by simp }
  zero_add _ := MObj.ext (funext fun _ => zero_add _)
    (funext fun _ => funext fun _ => zero_add _)
  add_zero _ := MObj.ext (funext fun _ => add_zero _)
    (funext fun _ => funext fun _ => add_zero _)
  nsmul k x :=
    { v := fun i => k • x.v i
      e := fun i j => k • x.e i j
      diag := fun i => by rw [x.diag, smul_zero]
      antisymm := fun i j => by rw [← smul_add, x.antisymm, smul_zero]
      compat := fun i j => by rw [map_nsmul, x.compat, smul_sub] }
  nsmul_zero _ := MObj.ext (funext fun _ => zero_nsmul _)
    (funext fun _ => funext fun _ => zero_nsmul _)
  nsmul_succ _ _ := MObj.ext (funext fun _ => succ_nsmul _ _)
    (funext fun _ => funext fun _ => succ_nsmul _ _)
  neg x :=
    { v := fun i => -x.v i
      e := fun i j => -x.e i j
      diag := fun i => by rw [x.diag, neg_zero]
      antisymm := fun i j => by rw [← neg_add, x.antisymm, neg_zero]
      compat := fun i j => by rw [map_neg, x.compat]; ring }
  zsmul k x :=
    { v := fun i => k • x.v i
      e := fun i j => k • x.e i j
      diag := fun i => by rw [x.diag, smul_zero]
      antisymm := fun i j => by rw [← smul_add, x.antisymm, smul_zero]
      compat := fun i j => by rw [map_zsmul, x.compat, smul_sub] }
  zsmul_zero' _ := MObj.ext (funext fun _ => zero_zsmul _)
    (funext fun _ => funext fun _ => zero_zsmul _)
  zsmul_succ' k x := MObj.ext
    (funext fun i => by change (Int.ofNat (k + 1)) • x.v i = (Int.ofNat k) • x.v i + x.v i; simp [add_smul])
    (funext fun i => funext fun j => by
      change (Int.ofNat (k + 1)) • x.e i j = (Int.ofNat k) • x.e i j + x.e i j; simp [add_smul])
  zsmul_neg' k x := MObj.ext
    (funext fun i => by
      change (Int.negSucc k) • x.v i = -((Int.ofNat (k + 1)) • x.v i)
      rw [Int.negSucc_eq, neg_smul]; rfl)
    (funext fun i => funext fun j => by
      change (Int.negSucc k) • x.e i j = -((Int.ofNat (k + 1)) • x.e i j)
      rw [Int.negSucc_eq, neg_smul]; rfl)
  neg_add_cancel _ := MObj.ext (funext fun _ => neg_add_cancel _)
    (funext fun _ => funext fun _ => neg_add_cancel _)
  add_comm _ _ := MObj.ext (funext fun _ => add_comm _ _)
    (funext fun _ => funext fun _ => add_comm _ _)

private instance {n : ℕ} : Module R (MObj n) where
  smul a x :=
    { v := fun i => cast2 a * x.v i
      e := fun i j => a * x.e i j
      diag := fun i => by rw [x.diag, mul_zero]
      antisymm := fun i j => by rw [← mul_add, x.antisymm, mul_zero]
      compat := fun i j => by rw [map_mul, x.compat]; ring }
  one_smul x := MObj.ext (funext fun i => by change cast2 1 * x.v i = x.v i; rw [map_one, one_mul])
    (funext fun _ => funext fun _ => one_mul _)
  mul_smul a b x := MObj.ext
    (funext fun i => by change cast2 (a * b) * x.v i = cast2 a * (cast2 b * x.v i); rw [map_mul, mul_assoc])
    (funext fun _ => funext fun _ => mul_assoc _ _ _)
  smul_zero _ := MObj.ext (funext fun _ => mul_zero _)
    (funext fun _ => funext fun _ => mul_zero _)
  smul_add _ _ _ := MObj.ext (funext fun _ => mul_add _ _ _)
    (funext fun _ => funext fun _ => mul_add _ _ _)
  add_smul a b x := MObj.ext
    (funext fun i => by change cast2 (a + b) * x.v i = cast2 a * x.v i + cast2 b * x.v i; rw [map_add, add_mul])
    (funext fun _ => funext fun _ => add_mul _ _ _)
  zero_smul x := MObj.ext (funext fun i => by change cast2 0 * x.v i = 0; rw [map_zero, zero_mul])
    (funext fun _ => funext fun _ => zero_mul _)

private lemma MObj.sum_v {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → MObj n) (i : Fin (n + 1)) :
    (∑ k ∈ s, f k).v i = ∑ k ∈ s, (f k).v i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).v i + ·) ih

private lemma MObj.sum_e {n : ℕ} {ι : Type} (s : Finset ι) (f : ι → MObj n) (i j : Fin (n + 1)) :
    (∑ k ∈ s, f k).e i j = ∑ k ∈ s, (f k).e i j := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact congrArg ((f a).e i j + ·) ih

private lemma MObj.zsmul_v {n : ℕ} (z : ℤ) (x : MObj n) (i : Fin (n + 1)) :
    (z • x).v i = z • x.v i := rfl

private lemma MObj.zsmul_e {n : ℕ} (z : ℤ) (x : MObj n) (i j : Fin (n + 1)) :
    (z • x).e i j = z • x.e i j := rfl

private def M : SimplicialObject (ModuleCat.{0} R) where
  obj Δ := ModuleCat.of R (MObj Δ.unop.len)
  map α := ModuleCat.ofHom
    { toFun := fun x =>
        { v := fun i => x.v (α.unop.toOrderHom i)
          e := fun i j => x.e (α.unop.toOrderHom i) (α.unop.toOrderHom j)
          diag := fun _ => x.diag _
          antisymm := fun _ _ => x.antisymm _ _
          compat := fun _ _ => x.compat _ _ }
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private def cone (n : ℕ) (x : MObj n) : MObj (n + 1) where
  v := Fin.cases 0 x.v
  e := Fin.cases
    (Fin.cases 0 (fun j => ((x.v j).val : R)))
    (fun i => Fin.cases (-((x.v i).val : R)) (fun j => x.e i j))
  diag := fun i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact x.diag j
  antisymm := fun i j => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ b => simp
    | succ a =>
      cases j using Fin.cases with
      | zero => simp
      | succ b => exact x.antisymm a b
  compat := fun i j => by
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => simp
      | succ b =>
        change cast2 ((x.v b).val : R) = x.v b - 0
        generalize x.v b = u; fin_cases u <;> decide
    | succ a =>
      cases j using Fin.cases with
      | zero =>
        change cast2 (-((x.v a).val : R)) = 0 - x.v a
        generalize x.v a = u; fin_cases u <;> decide
      | succ b => exact x.compat a b

private lemma alt_sum_fin (N : ℕ) :
    (∑ r : Fin N, (-1 : ℤ) ^ (r : ℕ)) = if N % 2 = 0 then 0 else 1 := by
  induction N with
  | zero => simp
  | succ k ih =>
      rw [Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih]
      by_cases hk : k % 2 = 0
      · have h1 : (k + 1) % 2 ≠ 0 := by omega
        have h2 : (-1 : ℤ) ^ k = 1 := Even.neg_one_pow (Nat.even_iff.mpr hk)
        simp [hk, h1, h2]
      · have h1 : (k + 1) % 2 = 0 := by omega
        have h2 : (-1 : ℤ) ^ k = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr (by omega))
        simp [hk, h1, h2]

private lemma alt_sum_lift_eq_zero {m : ℕ} (f : Fin (m + 2) → ZMod 2) (b : Fin (m + 1))
    (hf : (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) • f (r.succAbove b)) = 0) :
    (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) • ((f (r.succAbove b)).val : R)) = 0 := by
  have hsplit : ∀ {G : Type} [AddCommGroup G] (g : Fin (m + 2) → G),
      (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) • g (r.succAbove b)) =
        (∑ r : Fin (b.val + 1), (-1 : ℤ) ^ (r : ℕ)) • g b.succ +
        ((∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ)) -
          (∑ r : Fin (b.val + 1), (-1 : ℤ) ^ (r : ℕ))) • g b.castSucc := by
    intro G _ g
    let s1 : Finset (Fin (m + 2)) := Finset.univ.filter (fun r => r ≤ b.castSucc)
    have hsum := (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun r : Fin (m + 2) => r ≤ b.castSucc)
      (fun r => (-1 : ℤ) ^ (r : ℕ) • g (r.succAbove b))).symm
    rw [hsum]
    have hA : ∑ r ∈ s1, (-1 : ℤ) ^ (r : ℕ) • g (r.succAbove b) =
        (∑ r ∈ s1, (-1 : ℤ) ^ (r : ℕ)) • g b.succ := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hle : r ≤ b.castSucc := (Finset.mem_filter.mp hr).2
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
    have hB : ∑ r ∈ Finset.univ.filter (fun r : Fin (m + 2) => ¬ r ≤ b.castSucc),
        (-1 : ℤ) ^ (r : ℕ) • g (r.succAbove b) =
        (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 2) => ¬ r ≤ b.castSucc),
          (-1 : ℤ) ^ (r : ℕ)) • g b.castSucc := by
      rw [Finset.sum_smul]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hlt : b.castSucc < r := not_le.mp (Finset.mem_filter.mp hr).2
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]
    have hs1 : (∑ r ∈ s1, (-1 : ℤ) ^ (r : ℕ)) = ∑ r : Fin (b.val + 1), (-1 : ℤ) ^ (r : ℕ) := by
      refine Finset.sum_bij (fun (r : Fin (m + 2)) (hr : r ∈ s1) =>
          (⟨r.val, by have := (Finset.mem_filter.mp hr).2; exact Nat.lt_succ_of_le this⟩ : Fin (b.val + 1)))
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val : Fin (b.val + 1) → ℕ) h))
        (fun k _ => ⟨⟨k.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.le_of_lt_succ k.isLt⟩, rfl⟩)
        (fun _ _ => rfl)
    have hs2 : (∑ r ∈ Finset.univ.filter (fun r : Fin (m + 2) => ¬ r ≤ b.castSucc), (-1 : ℤ) ^ (r : ℕ)) =
        (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ)) - (∑ r : Fin (b.val + 1), (-1 : ℤ) ^ (r : ℕ)) := by
      have htot := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun r : Fin (m + 2) => r ≤ b.castSucc) (fun r => (-1 : ℤ) ^ (r : ℕ))
      rw [← hs1]; linarith
    rw [hA, hB, hs1, hs2]
  rw [hsplit (fun i => f i), alt_sum_fin, alt_sum_fin] at hf
  rw [hsplit (fun i => ((f i).val : R)), alt_sum_fin, alt_sum_fin]
  have hz2 : ∀ u v : ZMod 2, u + v = 0 → u = v := by decide
  rcases Nat.mod_two_eq_zero_or_one (m + 2) with hm | hm <;>
    rcases Nat.mod_two_eq_zero_or_one (b.val + 1) with hb | hb <;>
    simp [hm, hb] at hf ⊢
  · rw [hz2 _ _ hf]; simp
  · rw [hf]; simp
  · rw [hf]; simp

private def faceM {k : ℕ} (r : Fin (k + 2)) (z : MObj (k + 1)) : MObj k := M.δ r z

private lemma faceM_v {k : ℕ} (r : Fin (k + 2)) (z : MObj (k + 1)) (i : Fin (k + 1)) :
    (faceM r z).v i = z.v (r.succAbove i) := rfl

private lemma faceM_e {k : ℕ} (r : Fin (k + 2)) (z : MObj (k + 1)) (i j : Fin (k + 1)) :
    (faceM r z).e i j = z.e (r.succAbove i) (r.succAbove j) := rfl

private lemma addCommGrpCat_sum_apply {X Y : AddCommGrpCat.{0}} {ι : Type} (s : Finset ι)
    (g : ι → (X ⟶ Y)) (a : X) : (∑ r ∈ s, g r) a = ∑ r ∈ s, (g r) a := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert c s hc ih =>
      rw [Finset.sum_insert hc, Finset.sum_insert hc]
      exact congrArg ((g c) a + ·) ih

private lemma M_acyclic : IsAcyclic (M ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}) := by
  intro n
  let F := forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  let K_M := (alternatingFaceMapComplex AddCommGrpCat.{0}).obj (M ⋙ F)
  have hd_apply : ∀ (k : ℕ) (z : MObj (k + 1)),
      (K_M.d (k + 1) k) z = ∑ r : Fin (k + 2), (-1 : ℤ) ^ (r : ℕ) • faceM r z := by
    intro k z
    have hdeq : K_M.d (k + 1) k =
        ∑ r : Fin (k + 2), (-1 : ℤ) ^ (r : ℕ) • SimplicialObject.δ (M ⋙ F) r :=
      AlternatingFaceMapComplex.obj_d_eq (M ⋙ F) k
    let z' : K_M.X (k + 1) := z
    change (K_M.d (k + 1) k) z' = _
    rw [hdeq]
    exact (addCommGrpCat_sum_apply Finset.univ
      (fun r : Fin (k + 2) => (-1 : ℤ) ^ (r : ℕ) • SimplicialObject.δ (M ⋙ F) r) z')
  suffices hzero : IsZero (K_M.homology n) by
    refine ⟨fun a b => ?_⟩
    have h0 : 𝟙 (K_M.homology n) = 0 := hzero.eq_of_src _ _
    have ha : a = 0 := congrArg (fun g : K_M.homology n ⟶ K_M.homology n => g a) h0
    have hb : b = 0 := congrArg (fun g : K_M.homology n ⟶ K_M.homology n => g b) h0
    exact ha.trans hb.symm
  rw [← K_M.exactAt_iff_isZero_homology n]
  rcases n with _ | m
  · have hnext0 : (ComplexShape.down ℕ).next 0 = 0 :=
      ComplexShape.next_eq_self' (ComplexShape.down ℕ) 0 (by simp)
    rw [K_M.exactAt_iff' 1 0 0 (ComplexShape.prev_eq' _ (by simp)) hnext0,
      ShortComplex.ab_exact_iff]
    intro x _
    let x0 : MObj 0 := x
    refine ⟨cone 0 x0, ?_⟩
    change (K_M.d 1 0) (cone 0 x0) = x0
    rw [hd_apply 0 (cone 0 x0), Fin.sum_univ_two]
    have hp0 : (-1 : ℤ) ^ ((0 : Fin 2) : ℕ) = 1 := rfl
    have hp1 : (-1 : ℤ) ^ ((1 : Fin 2) : ℕ) = -1 := rfl
    rw [hp0, hp1, one_zsmul, neg_one_zsmul]
    apply MObj.ext
    · funext i; fin_cases i
      change x0.v 0 + -(0 : ZMod 2) = x0.v 0; simp
    · funext i j; fin_cases i; fin_cases j
      change x0.e 0 0 + -(0 : R) = x0.e 0 0; simp
  · rw [K_M.exactAt_iff' (m + 2) (m + 1) m (ComplexShape.prev_eq' _ (by simp))
      (ComplexShape.next_eq' _ (by simp)), ShortComplex.ab_exact_iff]
    intro x hx
    let x0 : MObj (m + 1) := x
    refine ⟨cone (m + 1) x0, ?_⟩
    have hx' : (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) • faceM r x0) = 0 := by
      rw [← hd_apply m x0]; exact hx
    change (K_M.d (m + 2) (m + 1)) (cone (m + 1) x0) = x0
    rw [hd_apply (m + 1) (cone (m + 1) x0), Fin.sum_univ_succ]
    have h0 : (-1 : ℤ) ^ ((0 : Fin (m + 3)) : ℕ) • faceM 0 (cone (m + 1) x0) = x0 := by
      have hp0 : (-1 : ℤ) ^ ((0 : Fin (m + 3)) : ℕ) = 1 := rfl
      rw [hp0, one_zsmul]
      apply MObj.ext <;> funext i
      · rfl
      · funext j; rfl
    rw [h0]
    suffices hrest : (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r.succ : ℕ) • faceM r.succ (cone (m + 1) x0)) = 0 by
      rw [hrest, add_zero]
    have hneg : (∑ r : Fin (m + 2), (-1 : ℤ) ^ (r.succ : ℕ) • faceM r.succ (cone (m + 1) x0)) =
        -(∑ r : Fin (m + 2), (-1 : ℤ) ^ (r : ℕ) • faceM r.succ (cone (m + 1) x0)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [Fin.val_succ, pow_succ', neg_one_mul, neg_zsmul]
    rw [hneg, neg_eq_zero]
    apply MObj.ext
    · funext i
      rw [MObj.sum_v]
      simp_rw [MObj.zsmul_v, faceM_v]
      cases i using Fin.cases with
      | zero =>
        simp [cone]
        rfl
      | succ b =>
        have hvb := congrArg (fun u : MObj m => u.v b) hx'
        rw [MObj.sum_v] at hvb
        simp_rw [MObj.zsmul_v, faceM_v] at hvb
        change _ = (0 : ZMod 2) at hvb ⊢
        simpa [cone, Fin.succ_succAbove_succ] using hvb
    · funext i j
      rw [MObj.sum_e]
      simp_rw [MObj.zsmul_e, faceM_e]
      cases i using Fin.cases with
      | zero =>
        cases j using Fin.cases with
        | zero =>
          simp [cone]
          rfl
        | succ b =>
          have hvb := congrArg (fun u : MObj m => u.v b) hx'
          rw [MObj.sum_v] at hvb
          simp_rw [MObj.zsmul_v, faceM_v] at hvb
          change _ = (0 : ZMod 2) at hvb
          change _ = (0 : R)
          simpa [cone, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ] using
            alt_sum_lift_eq_zero x0.v b hvb
      | succ a =>
        cases j using Fin.cases with
        | zero =>
          have hva := congrArg (fun u : MObj m => u.v a) hx'
          rw [MObj.sum_v] at hva
          simp_rw [MObj.zsmul_v, faceM_v] at hva
          change _ = (0 : ZMod 2) at hva
          have hl := alt_sum_lift_eq_zero x0.v a hva
          change _ = (0 : R)
          simp only [cone, Fin.succ_succAbove_zero, Fin.succ_succAbove_succ, Fin.cases_zero,
            Fin.cases_succ, smul_neg, Finset.sum_neg_distrib, hl, neg_zero]
        | succ b =>
          have heab := congrArg (fun u : MObj m => u.e a b) hx'
          rw [MObj.sum_e] at heab
          simp_rw [MObj.zsmul_e, faceM_e] at heab
          change _ = (0 : R) at heab ⊢
          simpa [cone, Fin.succ_succAbove_succ] using heab

private structure SqZero (N : Type) where
  a : R
  m : N

private lemma SqZero.ext {N : Type} {x y : SqZero N} (ha : x.a = y.a) (hm : x.m = y.m) : x = y := by
  cases x; cases y; congr

private instance {N : Type} [AddCommGroup N] [Module R N] : CommRing (SqZero N) where
  add x y := ⟨x.a + y.a, x.m + y.m⟩
  add_assoc _ _ _ := SqZero.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := ⟨0, 0⟩
  zero_add _ := SqZero.ext (zero_add _) (zero_add _)
  add_zero _ := SqZero.ext (add_zero _) (add_zero _)
  nsmul k x := ⟨k • x.a, k • x.m⟩
  nsmul_zero _ := SqZero.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ _ _ := SqZero.ext (succ_nsmul _ _) (succ_nsmul _ _)
  neg x := ⟨-x.a, -x.m⟩
  zsmul k x := ⟨k • x.a, k • x.m⟩
  zsmul_zero' _ := SqZero.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' k x := SqZero.ext
    (by change (Int.ofNat (k + 1)) • x.a = (Int.ofNat k) • x.a + x.a; simp [add_smul])
    (by change (Int.ofNat (k + 1)) • x.m = (Int.ofNat k) • x.m + x.m; simp [add_smul])
  zsmul_neg' k x := SqZero.ext
    (by change (Int.negSucc k) • x.a = -((Int.ofNat (k + 1)) • x.a); rw [Int.negSucc_eq, neg_smul]; rfl)
    (by change (Int.negSucc k) • x.m = -((Int.ofNat (k + 1)) • x.m); rw [Int.negSucc_eq, neg_smul]; rfl)
  neg_add_cancel _ := SqZero.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := SqZero.ext (add_comm _ _) (add_comm _ _)
  mul x y := ⟨x.a * y.a, x.a • y.m + y.a • x.m⟩
  mul_assoc x y z := SqZero.ext (mul_assoc _ _ _) (by
    change (x.a * y.a) • z.m + z.a • (x.a • y.m + y.a • x.m) =
      x.a • (y.a • z.m + z.a • y.m) + (y.a * z.a) • x.m
    simp only [smul_add, mul_smul, smul_comm z.a x.a, smul_comm z.a y.a]; abel)
  one := ⟨1, 0⟩
  one_mul x := SqZero.ext (one_mul _) (by change (1 : R) • x.m + x.a • (0 : N) = x.m; simp)
  mul_one x := SqZero.ext (mul_one _) (by change x.a • (0 : N) + (1 : R) • x.m = x.m; simp)
  left_distrib x y z := SqZero.ext (mul_add _ _ _) (by
    change x.a • (y.m + z.m) + (y.a + z.a) • x.m =
      (x.a • y.m + y.a • x.m) + (x.a • z.m + z.a • x.m)
    simp only [smul_add, add_smul]; abel)
  right_distrib x y z := SqZero.ext (add_mul _ _ _) (by
    change (x.a + y.a) • z.m + z.a • (x.m + y.m) =
      (x.a • z.m + z.a • x.m) + (y.a • z.m + z.a • y.m)
    simp only [smul_add, add_smul]; abel)
  zero_mul x := SqZero.ext (zero_mul _) (by change (0 : R) • x.m + x.a • (0 : N) = 0; simp)
  mul_zero x := SqZero.ext (mul_zero _) (by change x.a • (0 : N) + (0 : R) • x.m = 0; simp)
  mul_comm _ _ := SqZero.ext (mul_comm _ _) (add_comm _ _)

private def A_ring : SimplicialObject CommRingCat.{0} :=
  (Functor.const SimplexCategoryᵒᵖ).obj (CommRingCat.of R)

private def B_ring : SimplicialObject CommRingCat.{0} where
  obj Δ := CommRingCat.of (SqZero (M.obj Δ))
  map α := CommRingCat.ofHom
    { toFun := fun p => ⟨p.a, (M.map α) p.m⟩
      map_one' := SqZero.ext rfl (map_zero _)
      map_mul' := fun x y => SqZero.ext rfl (by
        change (M.map α) (x.a • y.m + y.a • x.m) = x.a • (M.map α) y.m + y.a • (M.map α) x.m
        rw [map_add, map_smul, map_smul])
      map_zero' := SqZero.ext rfl (map_zero _)
      map_add' := fun x y => SqZero.ext rfl (map_add _ _ _) }
  map_id _ := rfl
  map_comp _ _ := rfl

private def f_ring : A_ring ⟶ B_ring where
  app _ := CommRingCat.ofHom
    { toFun := fun a => ⟨a, 0⟩
      map_one' := rfl
      map_mul' := fun x y => SqZero.ext rfl (by
        change (0 : M.obj _) = x • (0 : M.obj _) + y • (0 : M.obj _)
        rw [smul_zero, smul_zero, add_zero])
      map_zero' := rfl
      map_add' := fun _ _ => SqZero.ext rfl (add_zero _).symm }
  naturality _ _ _ := by
    ext x
    exact SqZero.ext rfl (map_zero _).symm

private lemma f_ring_qis : IsQuasiIso f_ring := by
  intro n
  let SA := A_ring ⋙ commRingToAddCommGrp
  let SB := B_ring ⋙ commRingToAddCommGrp
  let SM := M ⋙ forget₂ (ModuleCat.{0} R) AddCommGrpCat.{0}
  let sf : SA ⟶ SB := Functor.whiskerRight f_ring commRingToAddCommGrp
  let spi : SB ⟶ SA :=
    { app := fun _ => AddCommGrpCat.ofHom ⟨⟨fun p => p.a, rfl⟩, fun _ _ => rfl⟩
      naturality := fun _ _ _ => rfl }
  let siM : SM ⟶ SB :=
    { app := fun _ => AddCommGrpCat.ofHom ⟨⟨fun m => ⟨0, m⟩, rfl⟩,
        fun _ _ => SqZero.ext (add_zero _).symm rfl⟩
      naturality := fun _ _ _ => rfl }
  let spM : SB ⟶ SM :=
    { app := fun _ => AddCommGrpCat.ofHom ⟨⟨fun p => p.m, rfl⟩, fun _ _ => rfl⟩
      naturality := fun _ _ _ => rfl }
  let G := alternatingFaceMapComplex AddCommGrpCat.{0}
  let kf := G.map sf
  let kpi := G.map spi
  let kiM := G.map siM
  let kpM := G.map spM
  have h1 : sf ≫ spi = 𝟙 SA := by ext Δ x; rfl
  have h2 : spi ≫ sf + spM ≫ siM = 𝟙 SB := by
    ext Δ p
    exact SqZero.ext (add_zero _) (zero_add _)
  have hk1 : kf ≫ kpi = 𝟙 (G.obj SA) := by rw [← G.map_comp, h1, G.map_id]
  have hk2 : kpi ≫ kf + kpM ≫ kiM = 𝟙 (G.obj SB) := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_add, h2, G.map_id]
  refine ⟨⟨HomologicalComplex.homologyMap kpi n, ?_, ?_⟩⟩
  · rw [← HomologicalComplex.homologyMap_comp, hk1, HomologicalComplex.homologyMap_id]
  · rw [← HomologicalComplex.homologyMap_comp]
    have hadd := congrArg (fun u : G.obj SB ⟶ G.obj SB =>
      (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) n).map u) hk2
    rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_add,
      CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_comp] at hadd
    have hsubM := M_acyclic n
    have hz : (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) n).map kpM ≫
        (HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) n).map kiM = 0 := by
      ext x
      have h0 : ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) n).map kpM) x = 0 :=
        @Subsingleton.elim _ hsubM _ 0
      change ((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) n).map kiM)
        (((HomologicalComplex.homologyFunctor AddCommGrpCat.{0} (.down ℕ) n).map kpM) x) = 0
      rw [h0, map_zero]
    rw [hz, add_zero, ← CategoryTheory.Functor.map_comp] at hadd
    exact hadd

private def beta (x y : MObj 2) : R :=
  (x.e 0 2 - x.e 0 1) * (y.e 0 1 + y.e 1 2) - (x.e 0 1 + x.e 1 2) * (y.e 0 2 - y.e 0 1)

private lemma even_of_cast2_eq_zero {r : R} (h : cast2 r = 0) : ∃ c : R, r = 2 * c := by
  fin_cases r
  · exact ⟨0, rfl⟩
  · exact absurd h (by decide)
  · exact ⟨1, rfl⟩
  · exact absurd h (by decide)

private lemma MObj.defect_even {n : ℕ} (z : MObj n) (i j k : Fin (n + 1)) :
    ∃ c : R, z.e i j + z.e j k - z.e i k = 2 * c := by
  apply even_of_cast2_eq_zero
  rw [map_sub, map_add, z.compat, z.compat, z.compat]
  ring

private lemma sum_neg_one_pow_beta (x y : MObj 3) :
    (∑ i : Fin 4, (-1 : ℤ) ^ (i : ℕ) • beta (M.δ i x) (M.δ i y)) = 0 := by
  obtain ⟨xc1, hxc1⟩ := x.defect_even 0 1 2
  obtain ⟨xc2, hxc2⟩ := x.defect_even 1 2 3
  obtain ⟨xc3, hxc3⟩ := x.defect_even 0 1 3
  obtain ⟨yc1, hyc1⟩ := y.defect_even 0 1 2
  obtain ⟨yc2, hyc2⟩ := y.defect_even 1 2 3
  obtain ⟨yc3, hyc3⟩ := y.defect_even 0 1 3
  have hx02 : x.e 0 2 = x.e 0 1 + x.e 1 2 - 2 * xc1 := by linear_combination -hxc1
  have hx13 : x.e 1 3 = x.e 1 2 + x.e 2 3 - 2 * xc2 := by linear_combination -hxc2
  have hx03 : x.e 0 3 = x.e 0 1 + x.e 1 2 + x.e 2 3 - 2 * xc2 - 2 * xc3 := by
    linear_combination -hxc2 - hxc3
  have hy02 : y.e 0 2 = y.e 0 1 + y.e 1 2 - 2 * yc1 := by linear_combination -hyc1
  have hy13 : y.e 1 3 = y.e 1 2 + y.e 2 3 - 2 * yc2 := by linear_combination -hyc2
  have hy03 : y.e 0 3 = y.e 0 1 + y.e 1 2 + y.e 2 3 - 2 * yc2 - 2 * yc3 := by
    linear_combination -hyc2 - hyc3
  rw [Fin.sum_univ_four]
  have hp0 : (-1 : ℤ) ^ ((0 : Fin 4) : ℕ) = 1 := rfl
  have hp1 : (-1 : ℤ) ^ ((1 : Fin 4) : ℕ) = -1 := rfl
  have hp2 : (-1 : ℤ) ^ ((2 : Fin 4) : ℕ) = 1 := rfl
  have hp3 : (-1 : ℤ) ^ ((3 : Fin 4) : ℕ) = -1 := rfl
  rw [hp0, hp1, hp2, hp3]
  simp only [neg_one_zsmul, one_zsmul, beta, M, SimplexCategory.Hom.toOrderHom]
  change (x.e 1 3 - x.e 1 2) * (y.e 1 2 + y.e 2 3) - (x.e 1 2 + x.e 2 3) * (y.e 1 3 - y.e 1 2)
    + -((x.e 0 3 - x.e 0 2) * (y.e 0 2 + y.e 2 3) - (x.e 0 2 + x.e 2 3) * (y.e 0 3 - y.e 0 2))
    + ((x.e 0 3 - x.e 0 1) * (y.e 0 1 + y.e 1 3) - (x.e 0 1 + x.e 1 3) * (y.e 0 3 - y.e 0 1))
    + -((x.e 0 2 - x.e 0 1) * (y.e 0 1 + y.e 1 2) - (x.e 0 1 + x.e 1 2) * (y.e 0 2 - y.e 0 1)) = 0
  rw [hx02, hx13, hx03, hy02, hy13, hy03]
  have h4 : (4 : R) = 0 := rfl
  have hfac :
      ((x.e 1 2 + x.e 2 3 - 2 * xc2 - x.e 1 2) * (y.e 1 2 + y.e 2 3) -
          (x.e 1 2 + x.e 2 3) * (y.e 1 2 + y.e 2 3 - 2 * yc2 - y.e 1 2)) +
        -((x.e 0 1 + x.e 1 2 + x.e 2 3 - 2 * xc2 - 2 * xc3 - (x.e 0 1 + x.e 1 2 - 2 * xc1)) *
            (y.e 0 1 + y.e 1 2 - 2 * yc1 + y.e 2 3) -
          (x.e 0 1 + x.e 1 2 - 2 * xc1 + x.e 2 3) *
            (y.e 0 1 + y.e 1 2 + y.e 2 3 - 2 * yc2 - 2 * yc3 - (y.e 0 1 + y.e 1 2 - 2 * yc1))) +
        ((x.e 0 1 + x.e 1 2 + x.e 2 3 - 2 * xc2 - 2 * xc3 - x.e 0 1) *
            (y.e 0 1 + (y.e 1 2 + y.e 2 3 - 2 * yc2)) -
          (x.e 0 1 + (x.e 1 2 + x.e 2 3 - 2 * xc2)) *
            (y.e 0 1 + y.e 1 2 + y.e 2 3 - 2 * yc2 - 2 * yc3 - y.e 0 1)) +
        -((x.e 0 1 + x.e 1 2 - 2 * xc1 - x.e 0 1) * (y.e 0 1 + y.e 1 2) -
          (x.e 0 1 + x.e 1 2) * (y.e 0 1 + y.e 1 2 - 2 * yc1 - y.e 0 1)) =
      4 * (-xc1 * y.e 2 3 + x.e 2 3 * yc1 + xc1 * yc2 + xc1 * yc3 - xc2 * yc1 - xc3 * yc1 +
        xc3 * yc2 - xc2 * yc3) := by ring
  rw [hfac, h4, zero_mul]

private abbrev QMod : Type := MObj 2 × R

private lemma beta_add_left (x₁ x₂ y : MObj 2) : beta (x₁ + x₂) y = beta x₁ y + beta x₂ y := by
  change ((x₁.e 0 2 + x₂.e 0 2) - (x₁.e 0 1 + x₂.e 0 1)) * (y.e 0 1 + y.e 1 2) -
    ((x₁.e 0 1 + x₂.e 0 1) + (x₁.e 1 2 + x₂.e 1 2)) * (y.e 0 2 - y.e 0 1) =
    beta x₁ y + beta x₂ y
  unfold beta; ring

private lemma beta_add_right (x y₁ y₂ : MObj 2) : beta x (y₁ + y₂) = beta x y₁ + beta x y₂ := by
  change (x.e 0 2 - x.e 0 1) * ((y₁.e 0 1 + y₂.e 0 1) + (y₁.e 1 2 + y₂.e 1 2)) -
    (x.e 0 1 + x.e 1 2) * ((y₁.e 0 2 + y₂.e 0 2) - (y₁.e 0 1 + y₂.e 0 1)) =
    beta x y₁ + beta x y₂
  unfold beta; ring

private lemma beta_smul_left (a : R) (x y : MObj 2) : beta (a • x) y = a * beta x y := by
  change (a * x.e 0 2 - a * x.e 0 1) * (y.e 0 1 + y.e 1 2) -
    (a * x.e 0 1 + a * x.e 1 2) * (y.e 0 2 - y.e 0 1) = a * beta x y
  unfold beta; ring

private lemma beta_smul_right (a : R) (x y : MObj 2) : beta x (a • y) = a * beta x y := by
  change (x.e 0 2 - x.e 0 1) * (a * y.e 0 1 + a * y.e 1 2) -
    (x.e 0 1 + x.e 1 2) * (a * y.e 0 2 - a * y.e 0 1) = a * beta x y
  unfold beta; ring

private lemma beta_zero_left (y : MObj 2) : beta 0 y = 0 := by
  change ((0 : R) - 0) * _ - ((0 : R) + 0) * _ = 0; ring

private lemma beta_zero_right (x : MObj 2) : beta x 0 = 0 := by
  change _ * ((0 : R) + 0) - _ * ((0 : R) - 0) = 0; ring

private lemma beta_antisymm (x y : MObj 2) : beta x y + beta y x = 0 := by
  unfold beta; ring

private instance : Module (SqZero (MObj 2)) QMod where
  smul b q := (b.a • q.1, b.a * q.2 + beta b.m q.1)
  one_smul q := Prod.ext (one_smul R q.1) (by
    change (1 : R) * q.2 + beta 0 q.1 = q.2; rw [beta_zero_left]; ring)
  mul_smul b₁ b₂ q := Prod.ext (mul_smul b₁.a b₂.a q.1) (by
    change (b₁.a * b₂.a) * q.2 + beta (b₁.a • b₂.m + b₂.a • b₁.m) q.1 =
      b₁.a * (b₂.a * q.2 + beta b₂.m q.1) + beta b₁.m (b₂.a • q.1)
    rw [beta_add_left, beta_smul_left, beta_smul_left, beta_smul_right]; ring)
  smul_zero b := Prod.ext (smul_zero b.a) (by
    change b.a * 0 + beta b.m 0 = 0; rw [beta_zero_right]; ring)
  smul_add b q₁ q₂ := Prod.ext (smul_add b.a q₁.1 q₂.1) (by
    change b.a * (q₁.2 + q₂.2) + beta b.m (q₁.1 + q₂.1) =
      (b.a * q₁.2 + beta b.m q₁.1) + (b.a * q₂.2 + beta b.m q₂.1)
    rw [beta_add_right]; ring)
  add_smul b₁ b₂ q := Prod.ext (add_smul b₁.a b₂.a q.1) (by
    change (b₁.a + b₂.a) * q.2 + beta (b₁.m + b₂.m) q.1 =
      (b₁.a * q.2 + beta b₁.m q.1) + (b₂.a * q.2 + beta b₂.m q.1)
    rw [beta_add_left]; ring)
  zero_smul q := Prod.ext (zero_smul R q.1) (by
    change (0 : R) * q.2 + beta 0 q.1 = 0; rw [beta_zero_left]; ring)

private def b1 : MObj 1 where
  v := ![0, 1]
  e := ![![0, 1], ![-1, 0]]
  diag := fun i => by fin_cases i <;> decide
  antisymm := fun i j => by fin_cases i <;> fin_cases j <;> decide
  compat := fun i j => by fin_cases i <;> fin_cases j <;> decide

private def bs0 : MObj 2 where
  v := ![0, 0, 1]
  e := ![![0, 0, 1], ![0, 0, 1], ![-1, -1, 0]]
  diag := fun i => by fin_cases i <;> decide
  antisymm := fun i j => by fin_cases i <;> fin_cases j <;> decide
  compat := fun i j => by fin_cases i <;> fin_cases j <;> decide

private def c2 : MObj 2 where
  v := ![0, 0, 0]
  e := ![![0, 0, 0], ![0, 0, 2], ![0, 2, 0]]
  diag := fun i => by fin_cases i <;> decide
  antisymm := fun i j => by fin_cases i <;> fin_cases j <;> decide
  compat := fun i j => by fin_cases i <;> fin_cases j <;> decide

private lemma kaehler_d_smul_D {A B : SimplicialObject CommRingCat.{0}} (f : A ⟶ B) (n : ℕ)
    (b₁ b₂ : B.obj (op ⦋n + 1⦌)) :
    let _ : Algebra (A.obj (op ⦋n + 1⦌)) (B.obj (op ⦋n + 1⦌)) := (f.app (op ⦋n + 1⦌)).hom.toAlgebra
    let _ : Algebra (A.obj (op ⦋n⦌)) (B.obj (op ⦋n⦌)) := (f.app (op ⦋n⦌)).hom.toAlgebra
    (((alternatingFaceMapComplex AddCommGrpCat.{0}).obj (kaehlerSimplicial f)).d (n + 1) n)
      (b₁ • KaehlerDifferential.D (A.obj (op ⦋n + 1⦌)) (B.obj (op ⦋n + 1⦌)) b₂) =
    ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      (((B.δ i).hom b₁) • KaehlerDifferential.D (A.obj (op ⦋n⦌)) (B.obj (op ⦋n⦌)) ((B.δ i).hom b₂)) := by
  let _ : Algebra (A.obj (op ⦋n + 1⦌)) (B.obj (op ⦋n + 1⦌)) := (f.app (op ⦋n + 1⦌)).hom.toAlgebra
  let _ : Algebra (A.obj (op ⦋n⦌)) (B.obj (op ⦋n⦌)) := (f.app (op ⦋n⦌)).hom.toAlgebra
  let K := (alternatingFaceMapComplex AddCommGrpCat.{0}).obj (kaehlerSimplicial f)
  have hdeq : K.d (n + 1) n = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (kaehlerSimplicial f).δ i :=
    AlternatingFaceMapComplex.obj_d_eq (kaehlerSimplicial f) n
  let a : K.X (n + 1) := b₁ • KaehlerDifferential.D (A.obj (op ⦋n + 1⦌)) (B.obj (op ⦋n + 1⦌)) b₂
  change (K.d (n + 1) n) a = _
  rw [hdeq]
  refine (addCommGrpCat_sum_apply Finset.univ
    (fun i : Fin (n + 2) => (-1 : ℤ) ^ (i : ℕ) • (kaehlerSimplicial f).δ i) a).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : ((kaehlerSimplicial f).δ i) a =
      ((B.δ i).hom b₁) • KaehlerDifferential.D (A.obj (op ⦋n⦌)) (B.obj (op ⦋n⦌)) ((B.δ i).hom b₂) := by
    change RestrictedMod.val (Derivation.liftKaehlerDifferential
      (kaehlerPullDeriv (A.map (SimplexCategory.δ i).op).hom (B.map (SimplexCategory.δ i).op).hom
        (congrArg CommRingCat.Hom.hom (f.naturality (SimplexCategory.δ i).op).symm))
      (b₁ • KaehlerDifferential.D (A.obj (op ⦋n + 1⦌)) (B.obj (op ⦋n + 1⦌)) b₂)) = _
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
    rfl
  exact congrArg (((-1 : ℤ) ^ (i : ℕ)) • ·) hterm

end OMA.P_mo_391970

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_391970.main) := by
  open OMA.S_mo_391970 OMA.P_mo_391970 CategoryTheory CategoryTheory.Limits
    AlgebraicTopology Simplicial Opposite in
  intro hmain
  have hsub := hmain f_ring f_ring_qis 2
  let KΩ := (alternatingFaceMapComplex AddCommGrpCat.{0}).obj (kaehlerSimplicial f_ring)
  let _ : Algebra (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) := (f_ring.app (op ⦋2⦌)).hom.toAlgebra
  let _ : Algebra (A_ring.obj (op ⦋3⦌)) (B_ring.obj (op ⦋3⦌)) := (f_ring.app (op ⦋3⦌)).hom.toAlgebra
  let _ : Algebra (A_ring.obj (op ⦋1⦌)) (B_ring.obj (op ⦋1⦌)) := (f_ring.app (op ⦋1⦌)).hom.toAlgebra
  let _ : Module (A_ring.obj (op ⦋2⦌)) QMod := inferInstanceAs (Module R QMod)
  let _ : Module (B_ring.obj (op ⦋2⦌)) QMod := inferInstanceAs (Module (SqZero (MObj 2)) QMod)
  let _ : IsScalarTower (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) QMod :=
    { smul_assoc := fun a b q =>
        let a' : R := a
        let b' : SqZero (MObj 2) := b
        Prod.ext (by
          change (a' * b'.a) • q.1 = a' • (b'.a • q.1); rw [mul_smul]) (by
          change (a' * b'.a) * q.2 + beta (a' • b'.m + b'.a • (0 : MObj 2)) q.1 =
            a' * (b'.a * q.2 + beta b'.m q.1)
          rw [smul_zero, add_zero, beta_smul_left]; ring) }
  let derivQ : Derivation (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) QMod :=
    { toFun := fun b => (b.m, 0)
      map_add' := fun _ _ => Prod.ext rfl (add_zero _).symm
      map_smul' := fun r b =>
        let r' : R := r
        let b' : SqZero (MObj 2) := b
        Prod.ext (by
          change r' • b'.m + b'.a • (0 : MObj 2) = r' • b'.m
          rw [smul_zero, add_zero]) (by
          change (0 : R) = r' * 0; ring)
      map_one_eq_zero' := rfl
      leibniz' := fun b₁ b₂ =>
        let b₁' : SqZero (MObj 2) := b₁
        let b₂' : SqZero (MObj 2) := b₂
        Prod.ext rfl (by
          change (0 : R) = (b₁'.a * 0 + beta b₁'.m b₂'.m) + (b₂'.a * 0 + beta b₂'.m b₁'.m)
          rw [mul_zero, mul_zero, zero_add, zero_add, beta_antisymm]) }
  let liftD : KaehlerDifferential (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌))
      →ₗ[B_ring.obj (op ⦋2⦌)] QMod :=
    Derivation.liftKaehlerDifferential derivQ
  let psi2_hom : KaehlerDifferential (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) →+ R :=
    { toFun := fun w => (liftD w).2
      map_zero' := by change (liftD 0).2 = 0; rw [map_zero]; rfl
      map_add' := fun x y => by change (liftD (x + y)).2 = (liftD x).2 + (liftD y).2; rw [map_add]; rfl }
  let psi2 : KΩ.X 2 ⟶ AddCommGrpCat.of R := AddCommGrpCat.ofHom psi2_hom
  have hpsi2_smul : ∀ (b₁ b₂ : B_ring.obj (op ⦋2⦌)),
      psi2_hom (b₁ • KaehlerDifferential.D (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) b₂) =
        beta b₁.m b₂.m := fun b₁ b₂ => by
    change (liftD (b₁ • KaehlerDifferential.D (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) b₂)).2 = _
    rw [map_smul, Derivation.liftKaehlerDifferential_comp_D]
    change b₁.a * 0 + beta b₁.m b₂.m = _
    simp
  have hpsi2_d : KΩ.d 3 2 ≫ psi2 = 0 := by
    ext x
    let d32 : KaehlerDifferential (A_ring.obj (op ⦋3⦌)) (B_ring.obj (op ⦋3⦌)) →+ KΩ.X 2 :=
      (KΩ.d 3 2).hom
    let x' : KaehlerDifferential (A_ring.obj (op ⦋3⦌)) (B_ring.obj (op ⦋3⦌)) := x
    change psi2 (d32 x') = 0
    have hx : x' ∈ Submodule.span (B_ring.obj (op ⦋3⦌))
        (Set.range (KaehlerDifferential.D (A_ring.obj (op ⦋3⦌)) (B_ring.obj (op ⦋3⦌)))) := by
      rw [KaehlerDifferential.span_range_derivation]; exact Submodule.mem_top
    suffices ∀ b : B_ring.obj (op ⦋3⦌), psi2 (d32 (b • x')) = 0 by
      simpa using this 1
    refine Submodule.span_induction (p := fun (y : KaehlerDifferential (A_ring.obj (op ⦋3⦌))
        (B_ring.obj (op ⦋3⦌))) _ => ∀ b : B_ring.obj (op ⦋3⦌), psi2 (d32 (b • y)) = 0)
      ?_ ?_ ?_ ?_ hx
    · rintro _ ⟨b₂, rfl⟩ b₁
      change psi2_hom ((KΩ.d 3 2) (b₁ • KaehlerDifferential.D (A_ring.obj (op ⦋3⦌))
        (B_ring.obj (op ⦋3⦌)) b₂)) = 0
      rw [kaehler_d_smul_D f_ring 2 b₁ b₂, map_sum]
      simp only [map_zsmul, hpsi2_smul]
      exact sum_neg_one_pow_beta b₁.m b₂.m
    · intro b; simp
    · intro y₁ y₂ _ _ h1 h2 b; rw [smul_add, map_add, map_add, h1 b, h2 b, add_zero]
    · intro b' y _ hy b; rw [smul_smul]; exact hy (b * b')
  let w0_b1 : B_ring.obj (op ⦋2⦌) := (⟨0, bs0⟩ : SqZero (MObj 2))
  let w0_b2 : B_ring.obj (op ⦋2⦌) := (⟨0, c2⟩ : SqZero (MObj 2))
  let w0 : KΩ.X 2 := w0_b1 • KaehlerDifferential.D (A_ring.obj (op ⦋2⦌)) (B_ring.obj (op ⦋2⦌)) w0_b2
  have hw0_cyc : (KΩ.d 2 1) w0 = 0 := by
    change (KΩ.d 2 1) (w0_b1 • KaehlerDifferential.D (A_ring.obj (op ⦋2⦌))
      (B_ring.obj (op ⦋2⦌)) w0_b2) = 0
    rw [kaehler_d_smul_D f_ring 1 w0_b1 w0_b2]
    let b1B : B_ring.obj (op ⦋1⦌) := (⟨0, b1⟩ : SqZero (MObj 1))
    let b1B2 : B_ring.obj (op ⦋1⦌) := (⟨0, (2 : R) • b1⟩ : SqZero (MObj 1))
    have hc1 : (B_ring.δ 1).hom w0_b2 = 0 :=
      SqZero.ext rfl (MObj.ext (funext fun i => by fin_cases i <;> decide)
        (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> decide))
    have hc2 : (B_ring.δ 2).hom w0_b2 = 0 :=
      SqZero.ext rfl (MObj.ext (funext fun i => by fin_cases i <;> decide)
        (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> decide))
    have hc0 : (B_ring.δ 0).hom w0_b2 = b1B2 :=
      SqZero.ext rfl (MObj.ext (funext fun i => by fin_cases i <;> decide)
        (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> decide))
    have hbs : (B_ring.δ 0).hom w0_b1 = b1B :=
      SqZero.ext rfl (MObj.ext (funext fun i => by fin_cases i <;> decide)
        (funext fun i => funext fun j => by fin_cases i <;> fin_cases j <;> decide))
    rw [Fin.sum_univ_three]
    have hp0 : (-1 : ℤ) ^ ((0 : Fin 3) : ℕ) = 1 := rfl
    simp only [hc1, hc2, hc0, hbs, hp0, one_zsmul, map_zero, smul_zero, add_zero]
    have hsq : b1B * b1B = 0 :=
      SqZero.ext (mul_zero _) (by change (0 : R) • b1 + (0 : R) • b1 = 0; simp)
    have h2b : b1B2 = (2 : A_ring.obj (op ⦋1⦌)) • b1B :=
      SqZero.ext (by change (0 : R) = 2 * 0; ring)
        (by change (2 : R) • b1 = (2 : R) • b1 + (0 : R) • (0 : MObj 1); simp)
    have hder := (KaehlerDifferential.D (A_ring.obj (op ⦋1⦌)) (B_ring.obj (op ⦋1⦌))).leibniz
      b1B b1B
    rw [hsq, map_zero] at hder
    have hgoal : b1B • KaehlerDifferential.D (A_ring.obj (op ⦋1⦌)) (B_ring.obj (op ⦋1⦌)) b1B2 = 0 := by
      rw [h2b, Derivation.map_smul, smul_comm, ← algebraMap_smul (B_ring.obj (op ⦋1⦌)),
        map_ofNat, two_smul]
      exact hder.symm
    exact hgoal
  have hw0_val : psi2 w0 = 2 := by
    change psi2_hom (w0_b1 • KaehlerDifferential.D (A_ring.obj (op ⦋2⦌))
      (B_ring.obj (op ⦋2⦌)) w0_b2) = 2
    rw [hpsi2_smul]
    decide
  have hzero : IsZero (KΩ.homology 2) :=
    ⟨fun Y => ⟨⟨⟨0⟩, fun f => by ext x; rw [@Subsingleton.elim _ hsub x 0, map_zero, map_zero]⟩⟩,
     fun Y => ⟨⟨⟨0⟩, fun f => by ext x; exact @Subsingleton.elim _ hsub _ _⟩⟩⟩
  have hex : (KΩ.sc' 3 2 1).Exact :=
    (KΩ.exactAt_iff' 3 2 1 (ComplexShape.prev_eq' _ (by simp))
      (ComplexShape.next_eq' _ (by simp))).mp ((KΩ.exactAt_iff_isZero_homology 2).mpr hzero)
  have hex' := (ShortComplex.ab_exact_iff (KΩ.sc' 3 2 1)).mp hex
  obtain ⟨y, hy⟩ := hex' w0 hw0_cyc
  have h20 : (2 : R) = 0 := by
    rw [← hw0_val, ← hy]
    exact congrArg (fun g : KΩ.X 3 ⟶ AddCommGrpCat.of R => g y) hpsi2_d
  exact absurd h20 (by decide)
