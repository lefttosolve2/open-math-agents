/-
Copyright 2026 The Open Math Agents Authors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Open Math Agents
-/
import OMAStatements.S_mo_23126

namespace OMA.P_mo_23126

open OMA.S_mo_23126

section NoncommUnits

variable {K : Type*} {n : ℕ} [Ring K]

private def qu (u : NoncommPowerSeries K n) (w : List (Fin n)) : K :=
  if _hw : w = [] then 1
  else - ∑ k ∈ Finset.Ico 1 (w.length + 1),
    if _hk : 1 ≤ k then u.coeff (w.take k) * qu u (w.drop k) else 0
termination_by w.length
decreasing_by
  have hpos : 0 < w.length := List.length_pos_of_ne_nil _hw
  simp only [List.length_drop]
  omega

private lemma wx (u : NoncommPowerSeries K n) : qu u [] = 1 := by
  simp [qu]

private def qy (u : NoncommPowerSeries K n) : NoncommPowerSeries K n :=
  ⟨qu u⟩

private lemma qd (u : NoncommPowerSeries K n) (hu : u.coeff [] = 0) :
    (1 + u) * qy u = 1 := by
  refine congrArg NoncommPowerSeries.mk (funext fun w => ?_)
  by_cases hw : w = []
  · subst hw
    simp only [List.length_nil, Nat.zero_add, Finset.range_one, Finset.sum_singleton,
      List.take_zero, List.drop_zero, ↓reduceIte, qy, wx, mul_one]
    change (1 : NoncommPowerSeries K n).coeff [] + u.coeff [] = 1
    have h1 : (1 : NoncommPowerSeries K n).coeff [] = 1 := rfl
    rw [h1, hu, add_zero]
  · have hrhs : (1 : NoncommPowerSeries K n).coeff w = 0 := if_neg hw
    change (∑ k ∈ Finset.range (w.length + 1),
        ((if w.take k = [] then (1 : K) else 0) + u.coeff (w.take k)) *
          qu u (w.drop k)) = (1 : NoncommPowerSeries K n).coeff w
    rw [hrhs]
    have hpos : 0 < w.length := List.length_pos_of_ne_nil hw
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (Nat.succ_pos _)]
    simp only [List.take_zero, List.drop_zero, ↓reduceIte, hu, add_zero, one_mul]
    have hrest :
        ∑ k ∈ Finset.Ico 1 (w.length + 1),
          ((if w.take k = [] then (1 : K) else 0) + u.coeff (w.take k)) * qu u (w.drop k) =
        ∑ k ∈ Finset.Ico 1 (w.length + 1), u.coeff (w.take k) * qu u (w.drop k) := by
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkle : k ≤ w.length := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hk).2
      have hne : w.take k ≠ [] := by
        apply List.ne_nil_of_length_pos
        rw [List.length_take_of_le hkle]
        omega
      simp [hne]
    rw [hrest]
    have hrec : qu u w =
        -∑ k ∈ Finset.Ico 1 (w.length + 1), u.coeff (w.take k) * qu u (w.drop k) := by
      conv_lhs => rw [qu]
      simp only [dif_neg hw]
      congr 1
      refine Finset.sum_congr rfl (fun k hk => ?_)
      simp [(Finset.mem_Ico.mp hk).1]
    rw [hrec, neg_add_cancel]

private lemma wv (u : NoncommPowerSeries K n) (hu : u.coeff [] = 0) :
    qy u * (1 + u) = 1 := by
  let b := qy u
  let v : NoncommPowerSeries K n := b - 1
  have hv : v.coeff [] = 0 := by
    change qu u [] - (1 : K) = 0
    simp [wx]
  have hb : b = 1 + v := by
    refine congrArg NoncommPowerSeries.mk (funext fun w => ?_)
    exact (sub_add_cancel (qu u w) ((1 : NoncommPowerSeries K n).coeff w)).symm.trans
      (add_comm _ _)
  have h1 : (1 + u) * b = 1 := qd u hu
  have h2 : b * qy v = 1 := by
    rw [hb]
    exact qd v hv
  have heq : 1 + u = qy v := by
    calc
      1 + u = (1 + u) * 1 := (mul_one _).symm
      _ = (1 + u) * (b * qy v) := by rw [h2]
      _ = ((1 + u) * b) * qy v := (mul_assoc _ _ _).symm
      _ = 1 * qy v := by rw [h1]
      _ = qy v := one_mul _
  rw [heq]
  exact h2

private def ws (u : NoncommPowerSeries K n) (hu : u.coeff [] = 0) :
    (NoncommPowerSeries K n)ˣ :=
  ⟨1 + u, qy u, qd u hu, wv u hu⟩

end NoncommUnits

section PowerSeriesEval

variable {K R : Type*} [Field K] [CommRing R] [Algebra K R]

private def qw (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) : List (Fin 2) → Matrix (Fin 2) (Fin 2) R
  | [] => 1
  | b :: bs => (if b = 0 then B₁ else B₂) * qw B₁ B₂ bs

private lemma er (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) (w₁ w₂ : List (Fin 2)) :
    qw B₁ B₂ (w₁ ++ w₂) = qw B₁ B₂ w₁ * qw B₁ B₂ w₂ := by
  induction w₁ with
  | nil => simp [qw]
  | cons b bs ih => simp [qw, ih, mul_assoc]

private lemma wz (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qw B₁ B₂ [0] = B₁ := by
  simp [qw]

private lemma wc (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qw B₁ B₂ [1] = B₂ := by
  simp [qw]

private noncomputable def qg (B₁ B₂ : Matrix (Fin 2) (Fin 2) R)
    (f : NoncommPowerSeries K 2) : Matrix (Fin 2) (Fin 2) (PowerSeries R) :=
  Matrix.of (fun i j =>
    PowerSeries.mk (fun d =>
      ∑ s : Fin d → Fin 2,
        algebraMap K R (f.coeff (List.ofFn s)) * (qw B₁ B₂ (List.ofFn s)) i j))

private noncomputable def qz (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    NoncommPowerSeries K 2 →+* Matrix (Fin 2) (Fin 2) (PowerSeries R) where
  toFun := qg B₁ B₂
  map_one' := by
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro d
    dsimp only [qg, Matrix.of_apply]
    rw [PowerSeries.coeff_mk, Matrix.one_apply]
    cases d with
    | zero =>
      rw [Fintype.sum_unique, List.ofFn_zero]
      have h1 : (1 : NoncommPowerSeries K 2).coeff [] = 1 := rfl
      have hwp : qw B₁ B₂ [] = 1 := rfl
      rw [h1, hwp, map_one, one_mul, Matrix.one_apply]
      split_ifs <;> simp
    | succ d =>
      have h0 : ∀ s : Fin (d + 1) → Fin 2, (1 : NoncommPowerSeries K 2).coeff (List.ofFn s) = 0 := by
        intro s
        have hne : List.ofFn s ≠ [] := by
          apply List.ne_nil_of_length_pos
          simp
        change (if List.ofFn s = [] then (1 : K) else 0) = 0
        simp
      rw [Fintype.sum_eq_zero _ (fun s => by rw [h0 s, map_zero, zero_mul])]
      split_ifs <;> simp
  map_mul' f g := by
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro d
    rw [Matrix.mul_apply, map_sum]
    dsimp only [qg, Matrix.of_apply]
    rw [PowerSeries.coeff_mk]
    simp_rw [PowerSeries.coeff_mul, PowerSeries.coeff_mk]
    have htake : ∀ (s : Fin d → Fin 2) (k : ℕ) (hk : k ≤ d),
        (List.ofFn s).take k = List.ofFn (fun t : Fin k => s ⟨t.1, Nat.lt_of_lt_of_le t.2 hk⟩) := by
      intro s k hk
      apply List.ext_getElem
      · simp [hk]
      · intro m hm₁ hm₂
        simp
    have hdrop : ∀ (s : Fin d → Fin 2) (k : ℕ) (hk : k ≤ d),
        (List.ofFn s).drop k =
          List.ofFn (fun t : Fin (d - k) => s ⟨k + t.1, by omega⟩) := by
      intro s k hk
      apply List.ext_getElem
      · simp
      · intro m hm₁ hm₂
        simp
    have hLHS :
        ∑ s : Fin d → Fin 2,
          algebraMap K R ((f * g).coeff (List.ofFn s)) * (qw B₁ B₂ (List.ofFn s)) i j =
        ∑ k ∈ Finset.range (d + 1),
          ∑ s₁ : Fin k → Fin 2, ∑ s₂ : Fin (d - k) → Fin 2,
            algebraMap K R (f.coeff (List.ofFn s₁)) * algebraMap K R (g.coeff (List.ofFn s₂)) *
              (qw B₁ B₂ (List.ofFn s₁) * qw B₁ B₂ (List.ofFn s₂)) i j := by
      have hlen : ∀ s : Fin d → Fin 2,
          algebraMap K R ((f * g).coeff (List.ofFn s)) * (qw B₁ B₂ (List.ofFn s)) i j =
          ∑ k ∈ Finset.range (d + 1),
            algebraMap K R (f.coeff ((List.ofFn s).take k)) *
              algebraMap K R (g.coeff ((List.ofFn s).drop k)) *
              (qw B₁ B₂ (List.ofFn s)) i j := by
        intro s
        change algebraMap K R (∑ k ∈ Finset.range ((List.ofFn s).length + 1),
            f.coeff ((List.ofFn s).take k) * g.coeff ((List.ofFn s).drop k)) * _ = _
        rw [List.length_ofFn, map_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun k _ => ?_)
        rw [map_mul]
      simp_rw [hlen]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun k hk => ?_)
      have hkle : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      let e : (Fin d → Fin 2) ≃ (Fin k → Fin 2) × (Fin (d - k) → Fin 2) :=
        { toFun := fun s =>
            (fun t => s ⟨t.1, Nat.lt_of_lt_of_le t.2 hkle⟩, fun t => s ⟨k + t.1, by omega⟩)
          invFun := fun ⟨s₁, s₂⟩ t =>
            if ht : t.1 < k then s₁ ⟨t.1, ht⟩ else s₂ ⟨t.1 - k, by omega⟩
          left_inv := fun s => by
            funext t
            by_cases ht : t.1 < k
            · simp [ht]
            · simp [ht, Nat.add_sub_cancel' (Nat.le_of_not_lt ht)]
          right_inv := fun ⟨s₁, s₂⟩ => by
            ext t
            · simp [t.2]
            · have hnot : ¬ k + t.1 < k := by omega
              simp [hnot] }
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv e _ _ (fun s => ?_)
      simp only [e, Equiv.coe_fn_mk]
      rw [htake s k hkle, hdrop s k hkle]
      have hcat : List.ofFn s =
          List.ofFn (fun t : Fin k => s ⟨t.1, Nat.lt_of_lt_of_le t.2 hkle⟩) ++
          List.ofFn (fun t : Fin (d - k) => s ⟨k + t.1, by omega⟩) := by
        rw [← htake s k hkle, ← hdrop s k hkle, List.take_append_drop]
      conv_lhs => rw [hcat, er]
    rw [hLHS]
    conv_rhs =>
      rw [Finset.sum_comm]
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b =>
        ∑ x : Fin 2,
          (∑ s₁ : Fin a → Fin 2,
            algebraMap K R (f.coeff (List.ofFn s₁)) * (qw B₁ B₂ (List.ofFn s₁)) i x) *
          (∑ s₂ : Fin b → Fin 2,
            algebraMap K R (g.coeff (List.ofFn s₂)) * (qw B₁ B₂ (List.ofFn s₂)) x j))]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    conv_rhs =>
      arg 2; ext x
      simp only [Finset.sum_mul, Finset.mul_sum]
    conv_rhs =>
      rw [Finset.sum_comm]
      arg 2; ext s₁
      rw [Finset.sum_comm]
    conv_rhs =>
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun s₁ _ => Finset.sum_congr rfl (fun s₂ _ => ?_))
    simp only [Matrix.mul_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    ring
  map_zero' := by
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro d
    dsimp only [qg, Matrix.of_apply]
    rw [PowerSeries.coeff_mk, Matrix.zero_apply, map_zero, Fintype.sum_eq_zero]
    intro s
    have h0 : (0 : NoncommPowerSeries K 2).coeff (List.ofFn s) = 0 := rfl
    rw [h0, map_zero, zero_mul]
  map_add' f g := by
    apply Matrix.ext; intro i j; apply PowerSeries.ext; intro d
    rw [Matrix.add_apply, map_add]
    dsimp only [qg, Matrix.of_apply]
    simp_rw [PowerSeries.coeff_mk]
    have hadd : ∀ s : Fin d → Fin 2,
        (f + g).coeff (List.ofFn s) = f.coeff (List.ofFn s) + g.coeff (List.ofFn s) := fun _ => rfl
    simp_rw [hadd, map_add, add_mul, Finset.sum_add_distrib]

private lemma wq (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qz (K := K) B₁ B₂ (NoncommPowerSeries.var 0) =
      Matrix.of (fun i j => PowerSeries.X * PowerSeries.C (B₁ i j)) := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro d
  have hev : qz (K := K) B₁ B₂ (NoncommPowerSeries.var 0) i j =
      PowerSeries.mk (fun d => ∑ s : Fin d → Fin 2,
        algebraMap K R ((NoncommPowerSeries.var (K := K) 0).coeff (List.ofFn s)) *
          (qw B₁ B₂ (List.ofFn s)) i j) := rfl
  rw [hev, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]
  cases d with
  | zero =>
    simp only [zero_ne_one, ↓reduceIte, zero_mul]
    rw [Fintype.sum_eq_zero]
    intro s
    simp [NoncommPowerSeries.var]
  | succ d =>
    cases d with
    | zero =>
      simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_eq_single (fun _ : Fin 1 => (0 : Fin 2))]
      · have hlist : List.ofFn (fun _ : Fin 1 => (0 : Fin 2)) = [0] := rfl
        rw [hlist, wz]
        simp [NoncommPowerSeries.var]
      · intro s hs
        have hs1 : s 0 = 1 := by
          by_contra h0
          apply hs
          funext t
          have ht0 : t = 0 := Subsingleton.elim t 0
          subst ht0
          have hlt : (s 0).val < 2 := (s 0).isLt
          have h0' : (s 0).val ≠ 1 := fun hv => h0 (Fin.ext hv)
          exact Fin.ext (by omega)
        simp [NoncommPowerSeries.var, hs1]
    | succ d =>
      have hne1 : d + 1 + 1 ≠ 1 := by omega
      rw [if_neg hne1, zero_mul, Fintype.sum_eq_zero]
      intro s
      simp [NoncommPowerSeries.var]

private lemma wr (B₁ B₂ : Matrix (Fin 2) (Fin 2) R) :
    qz (K := K) B₁ B₂ (NoncommPowerSeries.var 1) =
      Matrix.of (fun i j => PowerSeries.X * PowerSeries.C (B₂ i j)) := by
  apply Matrix.ext
  intro i j
  apply PowerSeries.ext
  intro d
  have hev : qz (K := K) B₁ B₂ (NoncommPowerSeries.var 1) i j =
      PowerSeries.mk (fun d => ∑ s : Fin d → Fin 2,
        algebraMap K R ((NoncommPowerSeries.var (K := K) 1).coeff (List.ofFn s)) *
          (qw B₁ B₂ (List.ofFn s)) i j) := rfl
  rw [hev, Matrix.of_apply, PowerSeries.coeff_mk, PowerSeries.coeff_mul_C, PowerSeries.coeff_X]
  cases d with
  | zero =>
    simp only [zero_ne_one, ↓reduceIte, zero_mul]
    rw [Fintype.sum_eq_zero]
    intro s
    simp [NoncommPowerSeries.var]
  | succ d =>
    cases d with
    | zero =>
      simp only [↓reduceIte, one_mul]
      rw [Fintype.sum_eq_single (fun _ : Fin 1 => (1 : Fin 2))]
      · have hlist : List.ofFn (fun _ : Fin 1 => (1 : Fin 2)) = [1] := rfl
        rw [hlist, wc]
        simp [NoncommPowerSeries.var]
      · intro s hs
        have hs0 : s 0 = 0 := by
          by_contra h1
          apply hs
          funext t
          have ht0 : t = 0 := Subsingleton.elim t 0
          subst ht0
          have hlt : (s 0).val < 2 := (s 0).isLt
          have h1' : (s 0).val ≠ 0 := fun hv => h1 (Fin.ext hv)
          exact Fin.ext (by omega)
        simp [NoncommPowerSeries.var, hs0]
    | succ d =>
      have hne1 : d + 1 + 1 ≠ 1 := by omega
      rw [if_neg hne1, zero_mul, Fintype.sum_eq_zero]
      intro s
      simp [NoncommPowerSeries.var]

end PowerSeriesEval

section Specialization

variable {R : Type*} [Field R]

private noncomputable def qs (B : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 2) (Fin 2) (Polynomial R) :=
  1 + Matrix.of (fun i j => Polynomial.X * Polynomial.C (B i j))

private lemma qh (B : Matrix (Fin 2) (Fin 2) R) :
    (qs B).map (Polynomial.coeToPowerSeries.ringHom (R := R)) =
      1 + Matrix.of (fun i j => PowerSeries.X * PowerSeries.C (B i j)) := by
  apply Matrix.ext
  intro i j
  simp only [Matrix.map_apply, qs, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    map_add, map_mul, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_C,
    Polynomial.coe_X]
  split_ifs <;> simp

private lemma qf (B : Matrix (Fin 2) (Fin 2) R) :
    (qs B).map (Polynomial.evalRingHom 1) = 1 + B := by
  ext i j
  simp [qs, Matrix.one_apply]
  split_ifs <;> simp

private lemma wu
    {G : Type*} [Group G] (g₁ g₂ g₃ : G)
    (h : Function.Injective (FreeGroup.lift ![g₁, g₂, g₃])) :
    Nonempty (FreeGroupBasis (Fin 3)
      (Subgroup.closure ({g₁, g₂, g₃} : Set G))) := by
  let f : FreeGroup (Fin 3) →* Subgroup.closure ({g₁, g₂, g₃} : Set G) :=
    MonoidHom.codRestrict (FreeGroup.lift ![g₁, g₂, g₃]) _ (fun w => by
      induction w using FreeGroup.induction_on with
      | C1 => exact Subgroup.one_mem _
      | of i =>
        fin_cases i
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
        · exact Subgroup.subset_closure (by simp)
      | inv_of x hx => rw [map_inv]; exact Subgroup.inv_mem _ hx
      | mul x y hx hy => rw [map_mul]; exact Subgroup.mul_mem _ hx hy)
  have hsurj : Function.Surjective f := by
    rintro ⟨y, hy⟩
    have hr : Set.range (![g₁, g₂, g₃] : Fin 3 → G) = {g₁, g₂, g₃} := by
      ext z
      simp
      tauto
    have hmem : ∀ z, z ∈ Subgroup.closure (Set.range (![g₁, g₂, g₃] : Fin 3 → G)) →
        ∃ w, FreeGroup.lift ![g₁, g₂, g₃] w = z := by
      intro z hz
      induction hz using Subgroup.closure_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact ⟨FreeGroup.of i, by simp⟩
      | one => exact ⟨1, map_one _⟩
      | mul a b _ _ iha ihb =>
        obtain ⟨wa, rfl⟩ := iha
        obtain ⟨wb, rfl⟩ := ihb
        exact ⟨wa * wb, map_mul _ _ _⟩
      | inv a _ iha =>
        obtain ⟨wa, rfl⟩ := iha
        exact ⟨wa⁻¹, map_inv _ _⟩
    obtain ⟨w, hw⟩ := hmem y (by rwa [hr])
    exact ⟨w, Subtype.ext hw⟩
  have hinj : Function.Injective f := by
    intro w₁ w₂ hw
    exact h (congrArg Subtype.val hw)
  exact ⟨FreeGroupBasis.ofRepr (MulEquiv.ofBijective f ⟨hinj, hsurj⟩).symm⟩

end Specialization

section RatFuncPingPong

variable {K : Type*} [Field K]

private noncomputable def o : RatFunc K := RatFunc.X

private noncomputable def eh : Matrix (Fin 2) (Fin 2) (RatFunc K) :=
  !![o ^ 10, o ^ 10; 1, 0]

private noncomputable def eg : Matrix (Fin 2) (Fin 2) (RatFunc K) :=
  !![-o ^ 32 + o ^ 22 - o ^ 20, -o ^ 22 + o ^ 12 - o ^ 10;
     o ^ 12, o ^ 2 - 1]

private noncomputable def el : Matrix (Fin 2) (Fin 2) (RatFunc K) :=
  eh + eg

private noncomputable def wg : Matrix (Fin 2) (Fin 2) (RatFunc K) := 1 + eh
private noncomputable def qb : Matrix (Fin 2) (Fin 2) (RatFunc K) := 1 + eg
private noncomputable def qc : Matrix (Fin 2) (Fin 2) (RatFunc K) := 1 + el

private lemma wl :
    wg (K := K) = !![o ^ 10 + 1, o ^ 10; 1, 1] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [wg, eh]; try ring)

private lemma wk :
    qb (K := K) =
      !![-o ^ 32 + o ^ 22 - o ^ 20 + 1, -o ^ 22 + o ^ 12 - o ^ 10;
         o ^ 12, o ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [qb, eg]; try ring)

private lemma wp :
    qc (K := K) =
      !![-o ^ 32 + o ^ 22 - o ^ 20 + o ^ 10 + 1, -o ^ 22 + o ^ 12;
         o ^ 12 + 1, o ^ 2] := by
  ext i j; fin_cases i <;> fin_cases j <;> (simp [qc, el, eh, eg]; try ring)

private lemma ee : (wg (K := K)).det = 1 := by
  rw [wl, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma ew : (qb (K := K)).det = o ^ 2 := by
  rw [wk, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma eq : (qc (K := K)).det = o ^ 2 := by
  rw [wp, Matrix.det_fin_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

private lemma qq : (o (K := K)) ≠ 0 := RatFunc.X_ne_zero

private lemma qn : (wg (K := K)).det ≠ 0 := by
  rw [ee]; exact one_ne_zero

private lemma qv : (qb (K := K)).det ≠ 0 := by
  rw [ew]; exact pow_ne_zero 2 qq

private lemma qx : (qc (K := K)).det ≠ 0 := by
  rw [eq]; exact pow_ne_zero 2 qq

private lemma ea : (o (K := K)).intDegree = 1 := RatFunc.intDegree_X

private lemma q (n : ℕ) : (o (K := K) ^ n).intDegree = (n : ℤ) := by
  induction n with
  | zero => simp [RatFunc.intDegree_one]
  | succ n ih =>
    rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero n qq) qq, ih,
      ea]
    omega

private lemma qe {x y : RatFunc K} (hx : x ≠ 0)
    (hxy : y = 0 ∨ y.intDegree < x.intDegree) :
    x + y ≠ 0 ∧ (x + y).intDegree = x.intDegree := by
  rcases hxy with rfl | hlt
  · simp [hx]
  · have hne : x + y ≠ 0 := by
      intro h0
      have hxy' : x = -y := eq_neg_of_add_eq_zero_left h0
      have hdeg := congrArg RatFunc.intDegree hxy'
      rw [RatFunc.intDegree_neg] at hdeg
      omega
    have hle1 : (x + y).intDegree ≤ x.intDegree := by
      by_cases hy : y = 0
      · simp [hy]
      · exact (RatFunc.intDegree_add_le hy hne).trans (max_le le_rfl hlt.le)
    have hle2 : x.intDegree ≤ (x + y).intDegree := by
      have hx' : x = (x + y) + (-y) := by ring
      by_cases hy : y = 0
      · simp [hy]
      · calc
          x.intDegree = ((x + y) + (-y)).intDegree := by rw [← hx']
          _ ≤ max (x + y).intDegree (-y).intDegree :=
            RatFunc.intDegree_add_le (neg_ne_zero.mpr hy) (by rw [← hx']; exact hx)
          _ = max (x + y).intDegree y.intDegree := by rw [RatFunc.intDegree_neg]
          _ = (x + y).intDegree := by
            by_contra hmax
            have h1 : (x + y).intDegree < y.intDegree := by
              by_contra h1
              exact hmax (max_eq_left (not_lt.mp h1))
            have h2 := RatFunc.intDegree_add_le (neg_ne_zero.mpr hy) (by rw [← hx']; exact hx)
            rw [← hx', RatFunc.intDegree_neg] at h2
            rw [max_eq_right h1.le] at h2
            omega
    exact ⟨hne, le_antisymm hle1 hle2⟩

private lemma qo {x y : RatFunc K} (hx : x ≠ 0)
    (hxy : y = 0 ∨ y.intDegree < x.intDegree) :
    x - y ≠ 0 ∧ (x - y).intDegree = x.intDegree := by
  rw [sub_eq_add_neg]
  apply qe hx
  rcases hxy with rfl | hlt
  · left; simp
  · right; rwa [RatFunc.intDegree_neg]

private def qa (c : RatFunc K) (r : ℤ) (x : RatFunc K) : Prop :=
  x = c ∨ (x - c).intDegree ≤ r

private lemma wj {c : RatFunc K} {r : ℤ} {x : RatFunc K} (hx : ¬ qa c r x) :
    x ≠ c ∧ r < (x - c).intDegree := by
  rw [qa, not_or, not_le] at hx
  exact hx

private lemma et {c₁ c₂ : RatFunc K} {r₁ r₂ : ℤ}
    (hne : c₁ ≠ c₂) (h₁ : r₁ < (c₁ - c₂).intDegree) (h₂ : r₂ < (c₁ - c₂).intDegree)
    (x : RatFunc K) :
    ¬ (qa c₁ r₁ x ∧ qa c₂ r₂ x) := by
  rintro ⟨hx₁, hx₂⟩
  rcases hx₁ with rfl | hx₁
  · rcases hx₂ with rfl | hx₂
    · exact hne rfl
    · omega
  · rcases hx₂ with rfl | hx₂
    · rw [← RatFunc.intDegree_neg (x - c₁), neg_sub] at hx₁
      omega
    · have hsub : c₁ - c₂ = (x - c₂) - (x - c₁) := by ring
      have hne1 : x - c₁ ≠ 0 := by
        intro h0
        have hxeq := sub_eq_zero.mp h0
        rw [← hxeq] at h₂
        omega
      have hle : (c₁ - c₂).intDegree ≤ max (x - c₂).intDegree (x - c₁).intDegree := by
        rw [hsub, sub_eq_add_neg]
        have := RatFunc.intDegree_add_le (x := x - c₂) (y := -(x - c₁))
          (neg_ne_zero.mpr hne1) (by rw [← sub_eq_add_neg, ← hsub]; exact sub_ne_zero.mpr hne)
        rwa [RatFunc.intDegree_neg] at this
      have hmax : max (x - c₂).intDegree (x - c₁).intDegree ≤ max r₂ r₁ :=
        max_le_max hx₂ hx₁
      omega

private noncomputable def qt (M : Matrix (Fin 2) (Fin 2) (RatFunc K)) (x : RatFunc K) :
    RatFunc K :=
  (M 0 0 * x + M 0 1) / (M 1 0 * x + M 1 1)

private lemma ed (x : RatFunc K) : qt (1 : Matrix (Fin 2) (Fin 2) (RatFunc K)) x = x := by
  simp [qt]

private lemma ef (M N : Matrix (Fin 2) (Fin 2) (RatFunc K)) (x : RatFunc K)
    (hN : N 1 0 * x + N 1 1 ≠ 0)
    (hM : M 1 0 * qt N x + M 1 1 ≠ 0) :
    qt (M * N) x = qt M (qt N x) ∧
      (M * N) 1 0 * x + (M * N) 1 1 ≠ 0 := by
  have hden : (M * N) 1 0 * x + (M * N) 1 1 =
      (M 1 0 * (N 0 0 * x + N 0 1) + M 1 1 * (N 1 0 * x + N 1 1)) := by
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    ring
  have hM' : M 1 0 * (N 0 0 * x + N 0 1) + M 1 1 * (N 1 0 * x + N 1 1) ≠ 0 := by
    intro h0
    apply hM
    simp only [qt]
    rw [mul_div_assoc', div_add' _ _ _ hN, div_eq_zero_iff]
    exact Or.inl h0
  refine ⟨?_, by rw [hden]; exact hM'⟩
  simp only [qt, Matrix.mul_apply, Fin.sum_univ_two]
  have hden' : (M 1 0 * N 0 0 + M 1 1 * N 1 0) * x + (M 1 0 * N 0 1 + M 1 1 * N 1 1) ≠ 0 := by
    intro h0; apply hM'; rw [← h0]; ring
  rw [mul_div_assoc', div_add' _ _ _ hN, mul_div_assoc', div_add' _ _ _ hN,
    div_div_div_cancel_right₀ hN, div_eq_div_iff hden' hM']
  ring

private lemma qk
    (M : Matrix (Fin 2) (Fin 2) (RatFunc K)) (hc : M 1 0 ≠ 0) (hdet : M.det ≠ 0)
    (rA rR : ℤ)
    (hboundA : (M.det).intDegree - 2 * (M 1 0).intDegree - rR ≤ rA)
    (_hboundR : (M.det).intDegree - 2 * (M 1 0).intDegree - rA ≤ rR) :
    let att := M 0 0 / M 1 0
    let rep := -(M 1 1 / M 1 0)
    (∀ x, ¬ qa rep rR x →
      M 1 0 * x + M 1 1 ≠ 0 ∧ qa att rA (qt M x)) ∧
    (∀ y, ¬ qa att rA y →
      M⁻¹ 1 0 * y + M⁻¹ 1 1 ≠ 0 ∧ qa rep rR (qt M⁻¹ y)) := by
  intro att rep
  have hMinv : M⁻¹ = (M.det)⁻¹ • Matrix.adjugate M := by
    rw [Matrix.inv_def, Ring.inverse_eq_inv]
  constructor
  · intro x hx
    obtain ⟨hne_rep, hdeg_rep⟩ := wj hx
    have hden_eq : M 1 0 * x + M 1 1 = M 1 0 * (x - rep) := by
      simp only [rep]
      field_simp [hc]
      ring
    have hden_ne : M 1 0 * x + M 1 1 ≠ 0 := by
      rw [hden_eq]
      exact mul_ne_zero hc (sub_ne_zero.mpr hne_rep)
    refine ⟨hden_ne, Or.inr ?_⟩
    have hdiff : qt M x - att = -M.det / (M 1 0 * M 1 0 * (x - rep)) := by
      simp only [qt, att, Matrix.det_fin_two]
      rw [div_sub_div _ _ hden_ne hc, div_eq_div_iff (mul_ne_zero hden_ne hc)
        (mul_ne_zero (mul_ne_zero hc hc) (sub_ne_zero.mpr hne_rep))]
      have hden_eq' : M 1 0 * M 1 0 * (x - rep) = M 1 0 * (M 1 0 * x + M 1 1) := by
        rw [mul_assoc, ← hden_eq]
      rw [hden_eq']
      ring
    rw [hdiff, RatFunc.intDegree_div (neg_ne_zero.mpr hdet)
      (mul_ne_zero (mul_ne_zero hc hc) (sub_ne_zero.mpr hne_rep)),
      RatFunc.intDegree_neg,
      RatFunc.intDegree_mul (mul_ne_zero hc hc) (sub_ne_zero.mpr hne_rep),
      RatFunc.intDegree_mul hc hc]
    omega
  · intro y hy
    obtain ⟨hne_att, hdeg_att⟩ := wj hy
    have hM10 : M⁻¹ 1 0 = -(M.det)⁻¹ * M 1 0 := by
      rw [hMinv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
      simp [neg_mul]
    have hM11 : M⁻¹ 1 1 = (M.det)⁻¹ * M 0 0 := by
      rw [hMinv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
      simp
    have hM00 : M⁻¹ 0 0 = (M.det)⁻¹ * M 1 1 := by
      rw [hMinv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
      simp
    have hM01 : M⁻¹ 0 1 = -(M.det)⁻¹ * M 0 1 := by
      rw [hMinv, Matrix.smul_apply, smul_eq_mul, Matrix.adjugate_fin_two]
      simp [neg_mul]
    have hden_eq : M⁻¹ 1 0 * y + M⁻¹ 1 1 = -(M.det)⁻¹ * M 1 0 * (y - att) := by
      rw [hM10, hM11]
      simp only [att]
      field_simp [hc, hdet]
      ring
    have hden_ne : M⁻¹ 1 0 * y + M⁻¹ 1 1 ≠ 0 := by
      rw [hden_eq]
      exact mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (inv_ne_zero hdet)) hc)
        (sub_ne_zero.mpr hne_att)
    refine ⟨hden_ne, Or.inr ?_⟩
    have hdiff : qt M⁻¹ y - rep = -M.det / (M 1 0 * M 1 0 * (y - att)) := by
      simp only [qt, rep]
      rw [sub_neg_eq_add, div_add_div _ _ hden_ne hc, div_eq_div_iff (mul_ne_zero hden_ne hc)
        (mul_ne_zero (mul_ne_zero hc hc) (sub_ne_zero.mpr hne_att))]
      have hden_eq' : M 1 0 * M 1 0 * (y - att) = -M.det * M 1 0 * (M⁻¹ 1 0 * y + M⁻¹ 1 1) := by
        rw [hden_eq]
        calc M 1 0 * M 1 0 * (y - att)
            = (M.det * M.det⁻¹) * (M 1 0 * M 1 0 * (y - att)) := by
                rw [mul_inv_cancel₀ hdet, one_mul]
          _ = -M.det * M 1 0 * (-M.det⁻¹ * M 1 0 * (y - att)) := by ring
      rw [hden_eq', hM00, hM01, hM10, hM11]
      field_simp [hdet]
      rw [Matrix.det_fin_two]
      ring
    rw [hdiff, RatFunc.intDegree_div (neg_ne_zero.mpr hdet)
      (mul_ne_zero (mul_ne_zero hc hc) (sub_ne_zero.mpr hne_att)),
      RatFunc.intDegree_neg,
      RatFunc.intDegree_mul (mul_ne_zero hc hc) (sub_ne_zero.mpr hne_att),
      RatFunc.intDegree_mul hc hc]
    omega

private lemma wo :
    (wg (K := K) 0 0 / wg (K := K) 1 0) = o ^ 10 + 1 ∧
    (wg (K := K) 0 0 / wg (K := K) 1 0).intDegree = 10 ∧
    (wg (K := K) 1 0).intDegree = 0 := by
  have hc : wg (K := K) 1 0 = 1 := by simp [wl]
  have ha : wg (K := K) 0 0 = o ^ 10 + 1 := by simp [wl]
  have h10 : (o (K := K) ^ 10).intDegree = 10 := q 10
  have hadd := qe (x := (o (K := K) ^ 10)) (y := 1)
    (pow_ne_zero 10 qq) (Or.inr (by rw [RatFunc.intDegree_one, h10]; omega))
  refine ⟨by rw [ha, hc, div_one], ?_, by rw [hc, RatFunc.intDegree_one]⟩
  rw [ha, hc, div_one, hadd.2, h10]

private lemma ei :
    -(wg (K := K) 1 1 / wg (K := K) 1 0) = -1 ∧
    (-(wg (K := K) 1 1 / wg (K := K) 1 0)).intDegree = 0 := by
  have hc : wg (K := K) 1 0 = 1 := by simp [wl]
  have hd : wg (K := K) 1 1 = 1 := by simp [wl]
  refine ⟨by simp [hc, hd], ?_⟩
  simp [hc, hd, RatFunc.intDegree_neg, RatFunc.intDegree_one]

private lemma we :
    qb (K := K) 1 0 = o ^ 12 ∧ qb (K := K) 1 0 ≠ 0 ∧ (qb (K := K) 1 0).intDegree = 12 := by
  have hc : qb (K := K) 1 0 = o ^ 12 := by simp [wk]
  refine ⟨hc, by rw [hc]; exact pow_ne_zero 12 qq, by rw [hc, q]; norm_num⟩

private lemma ww :
    qc (K := K) 1 0 = o ^ 12 + 1 ∧ qc (K := K) 1 0 ≠ 0 ∧ (qc (K := K) 1 0).intDegree = 12 := by
  have hc : qc (K := K) 1 0 = o ^ 12 + 1 := by simp [wp]
  have hadd := qe (x := (o (K := K) ^ 12)) (y := 1)
    (pow_ne_zero 12 qq) (Or.inr (by rw [RatFunc.intDegree_one, q]; omega))
  refine ⟨hc, by rw [hc]; exact hadd.1, by rw [hc, hadd.2, q]; norm_num⟩

private lemma ek :
    (qb (K := K) 0 0) ≠ 0 ∧ (qb (K := K) 0 0).intDegree = 32 := by
  have ha : qb (K := K) 0 0 = -o ^ 32 + (o ^ 22 - o ^ 20 + 1) := by
    simp [wk]; ring
  have h32 : (-o (K := K) ^ 32) ≠ 0 ∧ (-o (K := K) ^ 32).intDegree = 32 :=
    ⟨neg_ne_zero.mpr (pow_ne_zero 32 qq),
      by rw [RatFunc.intDegree_neg, q]; norm_num⟩
  have h22 : (o (K := K) ^ 22) ≠ 0 ∧ (o (K := K) ^ 22).intDegree = 22 :=
    ⟨pow_ne_zero 22 qq, q 22⟩
  have h20 : (o (K := K) ^ 20 - 1 : RatFunc K).intDegree ≤ 20 := by
    by_cases h0 : (o (K := K) ^ 20 - 1 : RatFunc K) = 0
    · rw [h0, RatFunc.intDegree_zero]; omega
    · rw [sub_eq_add_neg]
      have := RatFunc.intDegree_add_le (neg_ne_zero.mpr (one_ne_zero (α := RatFunc K)))
        (by rwa [← sub_eq_add_neg])
      rw [RatFunc.intDegree_neg, RatFunc.intDegree_one, q] at this
      exact this.trans (max_le le_rfl (by omega))
  have h22' : (o (K := K) ^ 22 - o ^ 20 + 1 : RatFunc K).intDegree ≤ 22 := by
    have heq : o (K := K) ^ 22 - o ^ 20 + 1 = o ^ 22 - (o ^ 20 - 1) := by ring
    by_cases h0 : (o (K := K) ^ 22 - o ^ 20 + 1 : RatFunc K) = 0
    · rw [h0, RatFunc.intDegree_zero]; omega
    · rw [heq, sub_eq_add_neg]
      by_cases hsub : (o (K := K) ^ 20 - 1 : RatFunc K) = 0
      · simp [hsub, q]
      · have := RatFunc.intDegree_add_le (neg_ne_zero.mpr hsub) (by rwa [← sub_eq_add_neg, ← heq])
        rw [RatFunc.intDegree_neg, q] at this
        exact this.trans (max_le le_rfl (h20.trans (by omega)))
  have hres := qe h32.1
    (by
      by_cases h0 : (o (K := K) ^ 22 - o ^ 20 + 1 : RatFunc K) = 0
      · exact Or.inl h0
      · right; rw [h32.2]; exact lt_of_le_of_lt h22' (by omega))
  rw [ha]
  exact ⟨hres.1, hres.2.trans h32.2⟩

private lemma ej :
    (qc (K := K) 0 0) ≠ 0 ∧ (qc (K := K) 0 0).intDegree = 32 := by
  have ha : qc (K := K) 0 0 = -o ^ 32 + (o ^ 22 - o ^ 20 + o ^ 10 + 1) := by
    simp [wp]; ring
  have h32 : (-o (K := K) ^ 32) ≠ 0 ∧ (-o (K := K) ^ 32).intDegree = 32 :=
    ⟨neg_ne_zero.mpr (pow_ne_zero 32 qq),
      by rw [RatFunc.intDegree_neg, q]; norm_num⟩
  have h10 : (o (K := K) ^ 10 + 1 : RatFunc K).intDegree ≤ 10 := by
    by_cases h0 : (o (K := K) ^ 10 + 1 : RatFunc K) = 0
    · rw [h0, RatFunc.intDegree_zero]; omega
    · have := RatFunc.intDegree_add_le (one_ne_zero (α := RatFunc K)) h0
      rw [RatFunc.intDegree_one, q] at this
      exact this.trans (max_le le_rfl (by omega))
  have h20 : (o (K := K) ^ 20 - (o ^ 10 + 1) : RatFunc K).intDegree ≤ 20 := by
    by_cases h0 : (o (K := K) ^ 20 - (o ^ 10 + 1) : RatFunc K) = 0
    · rw [h0, RatFunc.intDegree_zero]; omega
    · rw [sub_eq_add_neg]
      by_cases h1 : (o (K := K) ^ 10 + 1 : RatFunc K) = 0
      · simp [h1, q]
      · have := RatFunc.intDegree_add_le (neg_ne_zero.mpr h1) (by rwa [← sub_eq_add_neg])
        rw [RatFunc.intDegree_neg, q] at this
        exact this.trans (max_le le_rfl (h10.trans (by omega)))
  have h22' : (o (K := K) ^ 22 - o ^ 20 + o ^ 10 + 1 : RatFunc K).intDegree ≤ 22 := by
    have heq : o (K := K) ^ 22 - o ^ 20 + o ^ 10 + 1 =
        o ^ 22 - (o ^ 20 - (o ^ 10 + 1)) := by ring
    by_cases h0 : (o (K := K) ^ 22 - o ^ 20 + o ^ 10 + 1 : RatFunc K) = 0
    · rw [h0, RatFunc.intDegree_zero]; omega
    · rw [heq, sub_eq_add_neg]
      by_cases hsub : (o (K := K) ^ 20 - (o ^ 10 + 1) : RatFunc K) = 0
      · simp [hsub, q]
      · have := RatFunc.intDegree_add_le (neg_ne_zero.mpr hsub) (by rwa [← sub_eq_add_neg, ← heq])
        rw [RatFunc.intDegree_neg, q] at this
        exact this.trans (max_le le_rfl (h20.trans (by omega)))
  have hres := qe h32.1
    (by
      by_cases h0 : (o (K := K) ^ 22 - o ^ 20 + o ^ 10 + 1 : RatFunc K) = 0
      · exact Or.inl h0
      · right; rw [h32.2]; exact lt_of_le_of_lt h22' (by omega))
  rw [ha]
  exact ⟨hres.1, hres.2.trans h32.2⟩

private lemma ep :
    (qb (K := K) 0 0 / qb (K := K) 1 0) ≠ 0 ∧
    (qb (K := K) 0 0 / qb (K := K) 1 0).intDegree = 20 := by
  obtain ⟨ha0, had⟩ := ek (K := K)
  obtain ⟨_, hc0, hcd⟩ := we (K := K)
  refine ⟨div_ne_zero ha0 hc0, ?_⟩
  rw [RatFunc.intDegree_div ha0 hc0, had, hcd]; norm_num

private lemma eo :
    (qc (K := K) 0 0 / qc (K := K) 1 0) ≠ 0 ∧
    (qc (K := K) 0 0 / qc (K := K) 1 0).intDegree = 20 := by
  obtain ⟨ha0, had⟩ := ej (K := K)
  obtain ⟨_, hc0, hcd⟩ := ww (K := K)
  refine ⟨div_ne_zero ha0 hc0, ?_⟩
  rw [RatFunc.intDegree_div ha0 hc0, had, hcd]; norm_num

private lemma eu :
    -(qb (K := K) 1 1 / qb (K := K) 1 0) ≠ 0 ∧
    (-(qb (K := K) 1 1 / qb (K := K) 1 0)).intDegree = -10 := by
  have hd : qb (K := K) 1 1 = o ^ 2 := by simp [wk]
  obtain ⟨_, hc0, hcd⟩ := we (K := K)
  have hd0 : qb (K := K) 1 1 ≠ 0 := by rw [hd]; exact pow_ne_zero 2 qq
  refine ⟨neg_ne_zero.mpr (div_ne_zero hd0 hc0), ?_⟩
  rw [RatFunc.intDegree_neg, RatFunc.intDegree_div hd0 hc0, hd, q, hcd]; norm_num

private lemma ey :
    -(qc (K := K) 1 1 / qc (K := K) 1 0) ≠ 0 ∧
    (-(qc (K := K) 1 1 / qc (K := K) 1 0)).intDegree = -10 := by
  have hd : qc (K := K) 1 1 = o ^ 2 := by simp [wp]
  obtain ⟨_, hc0, hcd⟩ := ww (K := K)
  have hd0 : qc (K := K) 1 1 ≠ 0 := by rw [hd]; exact pow_ne_zero 2 qq
  refine ⟨neg_ne_zero.mpr (div_ne_zero hd0 hc0), ?_⟩
  rw [RatFunc.intDegree_neg, RatFunc.intDegree_div hd0 hc0, hd, q, hcd]; norm_num

private lemma wy :
    let att2 := qb (K := K) 0 0 / qb (K := K) 1 0
    let att3 := qc (K := K) 0 0 / qc (K := K) 1 0
    att2 ≠ att3 ∧ (att2 - att3).intDegree = 8 := by
  intro att2 att3
  obtain ⟨hc2_eq, hc2_ne, hc2_deg⟩ := we (K := K)
  obtain ⟨hc3_eq, hc3_ne, hc3_deg⟩ := ww (K := K)
  have hnum_eq : qb (K := K) 0 0 * qc (K := K) 1 0 - qc (K := K) 0 0 * qb (K := K) 1 0 =
      -o ^ 32 - o ^ 20 + 1 := by
    simp only [wk, wp, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have h20 : (o (K := K) ^ 20 - 1 : RatFunc K).intDegree ≤ 20 := by
    by_cases h0 : (o (K := K) ^ 20 - 1 : RatFunc K) = 0
    · rw [h0, RatFunc.intDegree_zero]; omega
    · rw [sub_eq_add_neg]
      have := RatFunc.intDegree_add_le (neg_ne_zero.mpr (one_ne_zero (α := RatFunc K)))
        (by rwa [← sub_eq_add_neg])
      rw [RatFunc.intDegree_neg, RatFunc.intDegree_one, q] at this
      exact this.trans (max_le le_rfl (by omega))
  have hnum_deg : (-o (K := K) ^ 32 - o ^ 20 + 1 : RatFunc K) ≠ 0 ∧
      (-o (K := K) ^ 32 - o ^ 20 + 1 : RatFunc K).intDegree = 32 := by
    have heq : (-o (K := K) ^ 32 - o ^ 20 + 1 : RatFunc K) =
        -o ^ 32 - (o ^ 20 - 1) := by ring
    rw [heq]
    have hsub := qo (x := -(o (K := K) ^ 32)) (y := o ^ 20 - 1)
      (neg_ne_zero.mpr (pow_ne_zero 32 qq)) (by
        by_cases h0 : (o (K := K) ^ 20 - 1 : RatFunc K) = 0
        · exact Or.inl h0
        · right
          rw [RatFunc.intDegree_neg, q]
          exact lt_of_le_of_lt h20 (by omega))
    refine ⟨hsub.1, ?_⟩
    rw [hsub.2, RatFunc.intDegree_neg, q]; norm_num
  have hdiff : att2 - att3 =
      (-o ^ 32 - o ^ 20 + 1) / (qb (K := K) 1 0 * qc (K := K) 1 0) := by
    simp only [att2, att3]
    rw [← hnum_eq]
    field_simp [hc2_ne, hc3_ne]
  have hden_ne : qb (K := K) 1 0 * qc (K := K) 1 0 ≠ 0 := mul_ne_zero hc2_ne hc3_ne
  refine ⟨sub_ne_zero.mp (by rw [hdiff]; exact div_ne_zero hnum_deg.1 hden_ne), ?_⟩
  rw [hdiff, RatFunc.intDegree_div hnum_deg.1 hden_ne, hnum_deg.2,
    RatFunc.intDegree_mul hc2_ne hc3_ne, hc2_deg, hc3_deg]; norm_num

private lemma wt :
    let rep2 := -(qb (K := K) 1 1 / qb (K := K) 1 0)
    let rep3 := -(qc (K := K) 1 1 / qc (K := K) 1 0)
    rep2 ≠ rep3 ∧ (rep2 - rep3).intDegree = -22 := by
  intro rep2 rep3
  obtain ⟨hc2_eq, hc2_ne, hc2_deg⟩ := we (K := K)
  obtain ⟨hc3_eq, hc3_ne, hc3_deg⟩ := ww (K := K)
  have hdiff : rep2 - rep3 = -(o ^ 2) / (qb (K := K) 1 0 * qc (K := K) 1 0) := by
    simp only [rep2, rep3, wk, wp, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    have hc2' : (o (K := K) ^ 12) ≠ 0 := pow_ne_zero 12 qq
    have hc3' : (o (K := K) ^ 12 + 1) ≠ 0 := by simpa [wp] using hc3_ne
    field_simp [hc2', hc3']
    ring
  have hnum_ne : -(o (K := K) ^ 2) ≠ 0 := neg_ne_zero.mpr (pow_ne_zero 2 qq)
  have hden_ne : qb (K := K) 1 0 * qc (K := K) 1 0 ≠ 0 := mul_ne_zero hc2_ne hc3_ne
  refine ⟨sub_ne_zero.mp (by rw [hdiff]; exact div_ne_zero hnum_ne hden_ne), ?_⟩
  rw [hdiff, RatFunc.intDegree_div hnum_ne hden_ne, RatFunc.intDegree_neg, q,
    RatFunc.intDegree_mul hc2_ne hc3_ne, hc2_deg, hc3_deg]; norm_num

private noncomputable def p (K : Type*) [Field K] : Fin 3 × Bool → RatFunc K
  | (0, true) => wg 0 0 / wg 1 0
  | (0, false) => -(wg 1 1 / wg 1 0)
  | (1, true) => qb 0 0 / qb 1 0
  | (1, false) => -(qb 1 1 / qb 1 0)
  | (2, true) => qc 0 0 / qc 1 0
  | (2, false) => -(qc 1 1 / qc 1 0)

private def qi : Fin 3 × Bool → ℤ
  | (0, true) => 5
  | (0, false) => -2
  | (1, true) => 7
  | (1, false) => -23
  | (2, true) => 7
  | (2, false) => -23

private lemma qp (g : Fin 3 × Bool) :
    p K g ≠ 0 ∧ (p K g).intDegree =
      if g.2 then (if g.1 = 0 then 10 else 20) else (if g.1 = 0 then 0 else -10) := by
  rcases g with ⟨i, b⟩
  fin_cases i <;> cases b
  · exact ⟨by simp only [p]; rw [ei.1]; exact neg_ne_zero.mpr one_ne_zero,
      by simp [p, ei.2]⟩
  · exact ⟨by simp only [p]; intro h0; have := wo (K := K).2.1; rw [h0, RatFunc.intDegree_zero] at this; omega,
      by simp [p, wo.2.1]⟩
  · exact ⟨eu.1, by simp [p, eu.2]⟩
  · exact ⟨ep.1, by simp [p, ep.2]⟩
  · exact ⟨ey.1, by simp [p, ey.2]⟩
  · exact ⟨eo.1, by simp [p, eo.2]⟩

private lemma qj (g : Fin 3 × Bool) :
    qi g = if g.2 then (if g.1 = 0 then 5 else 7) else (if g.1 = 0 then -2 else -23) := by
  rcases g with ⟨i, b⟩; fin_cases i <;> cases b <;> rfl

private lemma wf (g : Fin 3 × Bool) :
    qi g < (p K g).intDegree := by
  have hd := qp (K := K) g
  rw [qj, hd.2]
  rcases g with ⟨i, b⟩
  fin_cases i <;> cases b <;> decide

private lemma qm {g₁ g₂ : Fin 3 × Bool}
    (hlt : (p K g₂).intDegree < (p K g₁).intDegree) :
    qi g₂ < (p K g₁).intDegree := by
  have hd1 := qp (K := K) g₁
  have hd2 := qp (K := K) g₂
  rw [qj, hd1.2]
  rw [hd1.2, hd2.2] at hlt
  rcases g₁ with ⟨i₁, b₁⟩
  rcases g₂ with ⟨i₂, b₂⟩
  fin_cases i₁ <;> cases b₁ <;> fin_cases i₂ <;> cases b₂ <;> revert hlt <;> decide

private lemma es {g₁ g₂ : Fin 3 × Bool} (hne : g₁ ≠ g₂) (x : RatFunc K) :
    ¬ (qa (p K g₁) (qi g₁) x ∧ qa (p K g₂) (qi g₂) x) := by
  have hsep : p K g₁ ≠ p K g₂ ∧
      qi g₁ < (p K g₁ - p K g₂).intDegree ∧
      qi g₂ < (p K g₁ - p K g₂).intDegree := by
    have hd1 := qp (K := K) g₁
    have hd2 := qp (K := K) g₂
    by_cases h12 : (p K g₂).intDegree < (p K g₁).intDegree
    · have hsub := qo hd1.1 (Or.inr h12)
      refine ⟨sub_ne_zero.mp hsub.1, ?_, ?_⟩
      · rw [hsub.2]; exact wf g₁
      · rw [hsub.2]; exact qm h12
    · by_cases h21 : (p K g₁).intDegree < (p K g₂).intDegree
      · have hsub := qo hd2.1 (Or.inr h21)
        refine ⟨(sub_ne_zero.mp hsub.1).symm, ?_, ?_⟩
        · rw [← RatFunc.intDegree_neg, neg_sub, hsub.2]; exact qm h21
        · rw [← RatFunc.intDegree_neg, neg_sub, hsub.2]; exact wf g₂
      · have heq_deg : (p K g₁).intDegree = (p K g₂).intDegree := by omega
        rw [hd1.2, hd2.2] at heq_deg
        rcases g₁ with ⟨i₁, b₁⟩
        rcases g₂ with ⟨i₂, b₂⟩
        fin_cases i₁ <;> cases b₁ <;> fin_cases i₂ <;> cases b₂
        all_goals try exact absurd rfl hne
        all_goals try (exfalso; revert heq_deg; decide)
        · obtain ⟨hneq, hdeg⟩ := wt (K := K)
          refine ⟨hneq, ?_, ?_⟩ <;> · simp only [p, qj]; rw [hdeg]; decide
        · obtain ⟨hneq, hdeg⟩ := wy (K := K)
          refine ⟨hneq, ?_, ?_⟩ <;> · simp only [p, qj]; rw [hdeg]; decide
        · obtain ⟨hneq, hdeg⟩ := wt (K := K)
          refine ⟨hneq.symm, ?_, ?_⟩ <;>
            · simp only [p, qj]
              rw [← RatFunc.intDegree_neg, neg_sub, hdeg]; decide
        · obtain ⟨hneq, hdeg⟩ := wy (K := K)
          refine ⟨hneq.symm, ?_, ?_⟩ <;>
            · simp only [p, qj]
              rw [← RatFunc.intDegree_neg, neg_sub, hdeg]; decide
  exact et hsep.1 hsep.2.1 hsep.2.2 x

private noncomputable def wn (K : Type*) [Field K] : Fin 3 → Matrix (Fin 2) (Fin 2) (RatFunc K)
  | 0 => wg
  | 1 => qb
  | 2 => qc

private noncomputable def l (K : Type*) [Field K] (i : Fin 3) :
    (Matrix (Fin 2) (Fin 2) (RatFunc K))ˣ :=
  Matrix.nonsingInvUnit (wn K i) (by
    fin_cases i
    · exact isUnit_iff_ne_zero.mpr qn
    · exact isUnit_iff_ne_zero.mpr qv
    · exact isUnit_iff_ne_zero.mpr qx)

private noncomputable def ql (K : Type*) [Field K] (g : Fin 3 × Bool) :
    Matrix (Fin 2) (Fin 2) (RatFunc K) :=
  if g.2 then wn K g.1 else (wn K g.1)⁻¹

private lemma wi (g : Fin 3 × Bool) :
    ql K g = (if g.2 then (l K g.1 : Matrix (Fin 2) (Fin 2) (RatFunc K))
      else ((l K g.1)⁻¹ : (Matrix (Fin 2) (Fin 2) (RatFunc K))ˣ)) := by
  rcases g with ⟨i, b⟩
  cases b
  · simp only [ql, Bool.false_eq_true, ↓reduceIte, Matrix.coe_units_inv]; rfl
  · rfl

private lemma qr {α G : Type*} [Group G] (f : α → G) (g : α × Bool) :
    FreeGroup.lift f (FreeGroup.mk [g]) = if g.2 then f g.1 else (f g.1)⁻¹ := by
  rcases g with ⟨a, b⟩
  cases b <;> simp

private lemma wd (g : Fin 3 × Bool) (x : RatFunc K)
    (hx : ¬ qa (p K (g.1, !g.2)) (qi (g.1, !g.2)) x) :
    (ql K g) 1 0 * x + (ql K g) 1 1 ≠ 0 ∧
    qa (p K g) (qi g) (qt (ql K g) x) := by
  rcases g with ⟨i, b⟩
  fin_cases i
  · have hpp := qk (wg (K := K)) (by simp [wl]) qn 5 (-2)
      (by rw [ee, RatFunc.intDegree_one, wo.2.2]; omega)
      (by rw [ee, RatFunc.intDegree_one, wo.2.2]; omega)
    cases b
    · exact hpp.2 x hx
    · exact hpp.1 x hx
  · have hpp := qk (qb (K := K)) we.2.1 qv 7 (-23)
      (by rw [ew, q, we.2.2]; omega)
      (by rw [ew, q, we.2.2]; omega)
    cases b
    · exact hpp.2 x hx
    · exact hpp.1 x hx
  · have hpp := qk (qc (K := K)) ww.2.1 qx 7 (-23)
      (by rw [eq, q, ww.2.2]; omega)
      (by rw [eq, q, ww.2.2]; omega)
    cases b
    · exact hpp.2 x hx
    · exact hpp.1 x hx

private lemma wh (g : Fin 3 × Bool) :
    ¬ qa (p K g) (qi g) (o ^ 100) := by
  intro h
  have hd := qp (K := K) g
  have h100 : (o (K := K) ^ 100).intDegree = 100 := q 100
  have hsub := qo (x := o (K := K) ^ 100) (y := p K g)
    (pow_ne_zero 100 qq) (Or.inr (by
      rcases g with ⟨i, b⟩
      fin_cases i <;> cases b <;>
        · simp only [hd.2, h100, Fin.ext_iff]; norm_num))
  rcases h with h0 | hle
  · have := congrArg RatFunc.intDegree h0
    rcases g with ⟨i, b⟩
    fin_cases i <;> cases b <;>
      · simp only [h100, hd.2, Fin.ext_iff] at this; norm_num at this
  · have hrad : qi g ≤ 7 := by
      rcases g with ⟨i, b⟩
      fin_cases i <;> cases b <;> simp [qi]
    omega

private lemma wm (w : List (Fin 3 × Bool)) (hw_red : FreeGroup.IsReduced w)
    (hw_ne : w ≠ []) :
    (FreeGroup.lift (l K) (FreeGroup.mk w) : Matrix (Fin 2) (Fin 2) (RatFunc K)) ≠ 1 := by
  let x0 : RatFunc K := o ^ 100
  have hind : ∀ L : List (Fin 3 × Bool), FreeGroup.IsReduced L → L ≠ [] →
      ∃ g : Fin 3 × Bool, L.head? = some g ∧
        let M : Matrix (Fin 2) (Fin 2) (RatFunc K) := FreeGroup.lift (l K) (FreeGroup.mk L)
        M 1 0 * x0 + M 1 1 ≠ 0 ∧
        qa (p K g) (qi g) (qt M x0) := by
    intro L
    induction L with
    | nil => intro _ h; exact absurd rfl h
    | cons g gs ih =>
      intro hred _
      cases gs with
      | nil =>
        refine ⟨g, rfl, ?_⟩
        have hM : (FreeGroup.lift (l K) (FreeGroup.mk [g]) :
            Matrix (Fin 2) (Fin 2) (RatFunc K)) = ql K g := by
          rw [qr, wi]
          cases g.2 <;> simp
        rw [hM]
        exact wd g x0 (wh (g.1, !g.2))
      | cons g' gs' =>
        have hred_gs : FreeGroup.IsReduced (g' :: gs') := List.isChain_cons_cons.mp hred |>.2
        obtain ⟨g0, hg0, hden_gs, hball_gs⟩ := ih hred_gs (List.cons_ne_nil _ _)
        simp only [List.head?_cons, Option.some.injEq] at hg0
        subst hg0
        have hneq_opp : g' ≠ (g.1, !g.2) := by
          have hrel := (List.isChain_cons_cons.mp hred).1
          intro heq
          rw [heq] at hrel
          simp at hrel
        have hnot_opp : ¬ qa (p K (g.1, !g.2)) (qi (g.1, !g.2))
            (qt (FreeGroup.lift (l K) (FreeGroup.mk (g' :: gs'))) x0) := by
          intro hopp
          exact es hneq_opp _ ⟨hball_gs, hopp⟩
        have hstep := wd g
          (qt (FreeGroup.lift (l K) (FreeGroup.mk (g' :: gs'))) x0) hnot_opp
        have hM_mul : (FreeGroup.lift (l K) (FreeGroup.mk (g :: g' :: gs')) :
            Matrix (Fin 2) (Fin 2) (RatFunc K)) =
            ql K g * (FreeGroup.lift (l K) (FreeGroup.mk (g' :: gs')) :
              Matrix (Fin 2) (Fin 2) (RatFunc K)) := by
          have hsplit : FreeGroup.mk (g :: g' :: gs') =
              FreeGroup.mk [g] * FreeGroup.mk (g' :: gs') := by
            rw [FreeGroup.mul_mk]; rfl
          rw [hsplit, map_mul, Units.val_mul, qr, wi]
          cases g.2 <;> simp
        obtain ⟨hmob, hden⟩ := ef (ql K g)
          (FreeGroup.lift (l K) (FreeGroup.mk (g' :: gs'))) x0 hden_gs hstep.1
        refine ⟨g, rfl, ?_⟩
        rw [hM_mul]
        dsimp only
        rw [hmob]
        exact ⟨hden, hstep.2⟩
  obtain ⟨g, _, _, hball⟩ := hind w hw_red hw_ne
  intro h1
  rw [h1, ed] at hball
  exact wh g hball

end RatFuncPingPong

end OMA.P_mo_23126

section MainProof

open OMA.S_mo_23126 OMA.P_mo_23126

theorem OMA.solution : type_of% @OMA.S_mo_23126.main := by
  intro K _
  dsimp only
  let X₁ : NoncommPowerSeries K 2 := NoncommPowerSeries.var 0
  let X₂ : NoncommPowerSeries K 2 := NoncommPowerSeries.var 1
  have hX₁0 : X₁.coeff [] = 0 := by simp [X₁, NoncommPowerSeries.var]
  have hX₂0 : X₂.coeff [] = 0 := by simp [X₂, NoncommPowerSeries.var]
  have hX₁₂0 : (X₁ + X₂).coeff [] = 0 := by
    change X₁.coeff [] + X₂.coeff [] = 0
    simp [hX₁0, hX₂0]
  let u₁ : (NoncommPowerSeries K 2)ˣ := ws X₁ hX₁0
  let u₂ : (NoncommPowerSeries K 2)ˣ := ws X₂ hX₂0
  let u₃ : (NoncommPowerSeries K 2)ˣ := ws (X₁ + X₂) hX₁₂0
  have hinj : Function.Injective (FreeGroup.lift ![u₁, u₂, u₃]) := by
    rw [injective_iff_map_eq_one]
    intro g hg
    by_contra hg1
    have hw_ne : g.toWord ≠ [] := by
      intro h0
      exact hg1 (FreeGroup.toWord_eq_nil_iff.mp h0)
    have hred : FreeGroup.IsReduced g.toWord := FreeGroup.isReduced_toWord
    have hmk : FreeGroup.mk g.toWord = g := FreeGroup.mk_toWord
    let R := RatFunc K
    let Φ : NoncommPowerSeries K 2 →+* Matrix (Fin 2) (Fin 2) (PowerSeries R) :=
      qz (eh (K := K)) (eg (K := K))
    let Mt1 : Matrix (Fin 2) (Fin 2) (Polynomial R) := qs (eh (K := K))
    let Mt2 : Matrix (Fin 2) (Fin 2) (Polynomial R) := qs (eg (K := K))
    let Mt3 : Matrix (Fin 2) (Fin 2) (Polynomial R) := qs (el (K := K))
    let detProd : Polynomial R := Mt1.det * Mt2.det * Mt3.det
    let coePS : Polynomial R →+* PowerSeries R := Polynomial.coeToPowerSeries.ringHom
    let ev1 : Polynomial R →+* R := Polynomial.evalRingHom 1
    have hΦu : ∀ i : Fin 3,
        Φ (![u₁, u₂, u₃] i : NoncommPowerSeries K 2) =
          (match i with | 0 => Mt1 | 1 => Mt2 | 2 => Mt3).map coePS := by
      intro i
      fin_cases i
      · change Φ (1 + X₁) = Mt1.map coePS
        rw [map_add, map_one, wq, qh]
      · change Φ (1 + X₂) = Mt2.map coePS
        rw [map_add, map_one, wr, qh]
      · change Φ (1 + (X₁ + X₂)) = Mt3.map coePS
        rw [map_add, map_one, map_add, wq, wr,
          qh]
        apply Matrix.ext
        intro a b
        simp only [Matrix.add_apply, Matrix.one_apply, Matrix.of_apply, el, map_add]
        ring
    have hev1 : ∀ i : Fin 3,
        (match i with | 0 => Mt1 | 1 => Mt2 | 2 => Mt3).map ev1 =
          (l K i : Matrix (Fin 2) (Fin 2) R) := by
      intro i
      fin_cases i
      · exact (qf _).trans rfl
      · exact (qf _).trans rfl
      · exact (qf _).trans rfl
    have hlift_word : ∀ L : List (Fin 3 × Bool),
        ∃ (P : Matrix (Fin 2) (Fin 2) (Polynomial R)) (k : ℕ),
          P.map coePS =
            (coePS (detProd ^ k)) •
              Φ (FreeGroup.lift ![u₁, u₂, u₃] (FreeGroup.mk L) : NoncommPowerSeries K 2) ∧
          P.map ev1 =
            (ev1 (detProd ^ k)) •
              (FreeGroup.lift (l K) (FreeGroup.mk L) : Matrix (Fin 2) (Fin 2) R) := by
      intro L
      induction L with
      | nil =>
        refine ⟨1, 0, ?_, ?_⟩
        · change (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)).map coePS =
              coePS (detProd ^ 0) • Φ ↑((FreeGroup.lift ![u₁, u₂, u₃]) (1 : FreeGroup (Fin 3)))
          rw [pow_zero, map_one, one_smul, map_one, Units.val_one, map_one]
          apply Matrix.ext
          intro i j
          simp only [Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
        · change (1 : Matrix (Fin 2) (Fin 2) (Polynomial R)).map ev1 =
              ev1 (detProd ^ 0) • ↑((FreeGroup.lift (l K)) (1 : FreeGroup (Fin 3)))
          rw [pow_zero, map_one, one_smul, map_one, Units.val_one]
          apply Matrix.ext
          intro i j
          simp only [Matrix.map_apply, Matrix.one_apply]
          split_ifs <;> simp
      | cons a L ih =>
        obtain ⟨P, k, hPps, hPev⟩ := ih
        have hsplit1 : FreeGroup.mk (a :: L) = FreeGroup.mk [a] * FreeGroup.mk L := by
          rw [FreeGroup.mul_mk]; rfl
        rw [hsplit1, map_mul, map_mul, Units.val_mul, map_mul, Units.val_mul]
        rcases a with ⟨idx, b⟩
        cases b
        · -- b = false (inverse)
          let Mt := match idx with | 0 => Mt1 | 1 => Mt2 | 2 => Mt3
          let otherDet : Polynomial R := match idx with
            | 0 => Mt2.det * Mt3.det
            | 1 => Mt1.det * Mt3.det
            | 2 => Mt1.det * Mt2.det
          have hdet_eq : otherDet * Mt.det = detProd := by
            fin_cases idx <;> simp [otherDet, Mt, detProd] <;> ring
          have hgen_ps : (FreeGroup.lift ![u₁, u₂, u₃] (FreeGroup.mk [(idx, false)]) :
              NoncommPowerSeries K 2) =
              ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ) := by
            rw [qr]; rfl
          have hgen_ev : (FreeGroup.lift (l K) (FreeGroup.mk [(idx, false)]) :
              Matrix (Fin 2) (Fin 2) R) =
              ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) := by
            rw [qr]; rfl
          refine ⟨(otherDet • Mt.adjugate) * P, k + 1, ?_, ?_⟩
          · rw [Matrix.map_mul, hPps, hgen_ps]
            have hmul_ps : (otherDet • Mt.adjugate).map coePS *
                Φ ((![u₁, u₂, u₃] idx) : NoncommPowerSeries K 2) = (coePS detProd) • 1 := by
              rw [hΦu idx]
              have hsm : (otherDet • Mt.adjugate).map coePS =
                  (coePS otherDet) • (Mt.map coePS).adjugate := by
                apply Matrix.ext
                intro x y
                fin_cases x <;> fin_cases y <;> simp [Matrix.adjugate_fin_two] <;> ring
              have hdet_coe : (Mt.map coePS).det = coePS Mt.det := by
                simpa using (RingHom.map_det coePS Mt).symm
              rw [hsm, Matrix.smul_mul, Matrix.adjugate_mul, hdet_coe, smul_smul, ← map_mul, hdet_eq]
            have hinv_ps : Φ ((![u₁, u₂, u₃] idx) : NoncommPowerSeries K 2) *
                Φ ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ) = 1 := by
              rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
            have hadj_ps : (otherDet • Mt.adjugate).map coePS =
                (coePS detProd) • Φ ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ) := by
              calc
                (otherDet • Mt.adjugate).map coePS
                  = (otherDet • Mt.adjugate).map coePS * 1 := (mul_one _).symm
                _ = (otherDet • Mt.adjugate).map coePS *
                      (Φ ((![u₁, u₂, u₃] idx) : NoncommPowerSeries K 2) *
                        Φ ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ)) := by
                      rw [hinv_ps]
                _ = ((otherDet • Mt.adjugate).map coePS *
                      Φ ((![u₁, u₂, u₃] idx) : NoncommPowerSeries K 2)) *
                      Φ ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ) :=
                      (mul_assoc _ _ _).symm
                _ = ((coePS detProd) • 1) *
                      Φ ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ) := by rw [hmul_ps]
                _ = (coePS detProd) •
                      Φ ((![u₁, u₂, u₃] idx)⁻¹ : (NoncommPowerSeries K 2)ˣ) := by
                      rw [Matrix.smul_mul, one_mul]
            rw [hadj_ps, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ',
              map_mul coePS detProd (detProd ^ k)]
          · rw [Matrix.map_mul, hPev, hgen_ev]
            have hmul_ev : (otherDet • Mt.adjugate).map ev1 *
                (l K idx : Matrix (Fin 2) (Fin 2) R) = (ev1 detProd) • 1 := by
              rw [← hev1 idx]
              have hsm : (otherDet • Mt.adjugate).map ev1 =
                  (ev1 otherDet) • (Mt.map ev1).adjugate := by
                apply Matrix.ext
                intro x y
                fin_cases x <;> fin_cases y <;> simp [Matrix.adjugate_fin_two] <;> ring
              have hdet_ev : (Mt.map ev1).det = ev1 Mt.det := by
                simpa using (RingHom.map_det ev1 Mt).symm
              rw [hsm, Matrix.smul_mul, Matrix.adjugate_mul, hdet_ev, smul_smul, ← map_mul, hdet_eq]
            have hinv_ev : (l K idx : Matrix (Fin 2) (Fin 2) R) *
                ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) = 1 := by
              rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
            have hadj_ev : (otherDet • Mt.adjugate).map ev1 =
                (ev1 detProd) • ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) := by
              calc
                (otherDet • Mt.adjugate).map ev1
                  = (otherDet • Mt.adjugate).map ev1 * 1 := (mul_one _).symm
                _ = (otherDet • Mt.adjugate).map ev1 *
                      ((l K idx : Matrix (Fin 2) (Fin 2) R) *
                        ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ)) := by
                      rw [hinv_ev]
                _ = ((otherDet • Mt.adjugate).map ev1 *
                      (l K idx : Matrix (Fin 2) (Fin 2) R)) *
                      ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) :=
                      (mul_assoc _ _ _).symm
                _ = ((ev1 detProd) • 1) *
                      ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) := by rw [hmul_ev]
                _ = (ev1 detProd) • ((l K idx)⁻¹ : (Matrix (Fin 2) (Fin 2) R)ˣ) := by
                      rw [Matrix.smul_mul, one_mul]
            rw [hadj_ev, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ',
              map_mul ev1 detProd (detProd ^ k)]
        · -- b = true (generator)
          let Mt := match idx with | 0 => Mt1 | 1 => Mt2 | 2 => Mt3
          refine ⟨Mt * P, k, ?_, ?_⟩
          · rw [Matrix.map_mul, hPps, Matrix.mul_smul]
            congr 1
            have hgen : (FreeGroup.lift ![u₁, u₂, u₃] (FreeGroup.mk [(idx, true)]) :
                NoncommPowerSeries K 2) = ![u₁, u₂, u₃] idx := by
              rw [qr]; rfl
            rw [hgen, hΦu idx]
          · rw [Matrix.map_mul, hPev, Matrix.mul_smul]
            congr 1
            have hgen : (FreeGroup.lift (l K) (FreeGroup.mk [(idx, true)]) :
                Matrix (Fin 2) (Fin 2) R) = l K idx := by
              rw [qr]; rfl
            rw [hgen, hev1 idx]
    obtain ⟨P, k, hPps, hPev⟩ := hlift_word g.toWord
    rw [hmk, hg, Units.val_one, map_one] at hPps
    have hP_eq : P = (detProd ^ k) • 1 := by
      have hinj_coe : Function.Injective (fun M : Matrix (Fin 2) (Fin 2) (Polynomial R) => M.map coePS) := by
        intro A B hAB
        apply Matrix.ext
        intro x y
        exact Polynomial.coe_injective R (by
          simpa [coePS, Polynomial.coeToPowerSeries.ringHom_apply] using congrFun (congrFun hAB x) y)
      apply hinj_coe
      dsimp only
      rw [hPps]
      ext x y
      simp [Matrix.one_apply]
      split_ifs <;> simp
    rw [hP_eq, hmk] at hPev
    have hdetProd_ne : ev1 (detProd ^ k) ≠ 0 := by
      rw [map_pow]
      refine pow_ne_zero k ?_
      have h1 : ev1 Mt1.det = wg.det := by
        calc ev1 Mt1.det = (Mt1.map ev1).det := by simpa using (RingHom.map_det ev1 Mt1)
          _ = (l K 0 : Matrix (Fin 2) (Fin 2) R).det := congrArg Matrix.det (hev1 0)
          _ = wg.det := rfl
      have h2 : ev1 Mt2.det = qb.det := by
        calc ev1 Mt2.det = (Mt2.map ev1).det := by simpa using (RingHom.map_det ev1 Mt2)
          _ = (l K 1 : Matrix (Fin 2) (Fin 2) R).det := congrArg Matrix.det (hev1 1)
          _ = qb.det := rfl
      have h3 : ev1 Mt3.det = qc.det := by
        calc ev1 Mt3.det = (Mt3.map ev1).det := by simpa using (RingHom.map_det ev1 Mt3)
          _ = (l K 2 : Matrix (Fin 2) (Fin 2) R).det := congrArg Matrix.det (hev1 2)
          _ = qc.det := rfl
      simp only [detProd, map_mul, h1, h2, h3]
      exact mul_ne_zero (mul_ne_zero qn qv) qx
    have hmat_one :
        (FreeGroup.lift (l K) (FreeGroup.mk g.toWord) : Matrix (Fin 2) (Fin 2) R) = 1 := by
      have hleft : ((detProd ^ k) • (1 : Matrix (Fin 2) (Fin 2) (Polynomial R))).map ev1 =
          (ev1 (detProd ^ k)) • (1 : Matrix (Fin 2) (Fin 2) R) := by
        ext x y; simp [Matrix.one_apply]; split_ifs <;> simp
      rw [hleft, ← hmk] at hPev
      have hscaled := congrArg ((ev1 (detProd ^ k))⁻¹ • ·) hPev
      simp only [smul_smul, inv_mul_cancel₀ hdetProd_ne, one_smul] at hscaled
      exact hscaled.symm
    exact wm g.toWord hred hw_ne hmat_one
  refine ⟨u₁, u₂, u₃, rfl, rfl, (add_assoc (1 : NoncommPowerSeries K 2) X₁ X₂).symm, hinj, ?_⟩
  exact wu u₁ u₂ u₃ hinj

end MainProof
