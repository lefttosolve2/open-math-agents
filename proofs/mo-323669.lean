import OMAStatements.S_mo_323669
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

/-!
# Proof of MathOverflow 323669: Growth of the number of fixed points of a p-adic group under natural filtrations

We prove all three parts of `OMA.S_mo_323669.main`:
1. Congruence-subgroup invariance characterization for arbitrary rank `n ≥ 1`,
   prime `p`, and levels `1 ≤ m ≤ M`, using elementary transvections and nilpotent
   diagonal perturbations in `Γ(p^m) ≤ GL_n(ZMod (p^M))`.
2. Exact Bruhat–Tits fixed-point bijection between primitive submodules of
   `(ZMod (p^m))^2` and `BTIndex p m = {base} ⊔ ⨆_{k < m} (Fin (p^{k+1}) ⊔ Fin (p^k))`,
   yielding `fixedPointCount p m = 1 + ∑ k ∈ range m, (p + 1) * p ^ k` and
   `(p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2`.
3. Exponential growth bounds `p ^ m < fixedPointCount p m ≤ 3 * p ^ m` and
   `fixedPointCount 2 m = 3 * 2 ^ m - 2`.
-/

namespace OMA.P_mo_323669

open OMA.S_mo_323669

/-! ### Section 1: Congruence-subgroup invariance characterization -/

private lemma geom_series_inv {R : Type*} [CommRing R] (x : R) (M : ℕ) (hx : x ^ M = 0) :
    (1 + x) * (∑ k ∈ Finset.range M, (-x) ^ k) = 1 := by
  have h1 : ∀ N : ℕ, (1 - (-x)) * (∑ k ∈ Finset.range N, (-x) ^ k) = 1 - (-x) ^ N := by
    intro N
    induction N with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      ring
  have h2 : 1 - (-x) = 1 + x := by ring
  have h3 : (-x) ^ M = 0 := by
    rw [neg_pow, hx, mul_zero]
  rw [← h2, h1 M, h3, sub_zero]

private lemma zmod_pow_mul_eq_zero {p m M : ℕ} (hm : 1 ≤ m) :
    ((p ^ m : ZMod (p ^ M)) ^ M) = 0 := by
  have hdvd : p ^ M ∣ (p ^ m) ^ M := by
    rw [← pow_mul]
    exact Nat.pow_dvd_pow p (Nat.le_mul_of_pos_left M hm)
  have hcast : (((p ^ m) ^ M : ℕ) : ZMod (p ^ M)) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
  simpa [Nat.cast_pow] using hcast

private lemma elem_perturbation_in_congr {n p m M : ℕ} (hm : 1 ≤ m) (i j : Fin n) :
    let E : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) :=
      Matrix.of fun r c => if r = i ∧ c = j then 1 else 0
    InCongruenceSubgroup n p m M (1 + (p ^ m : ZMod (p ^ M)) • E) := by
  intro E
  refine ⟨?_, E, rfl⟩
  let x : ZMod (p ^ M) := (p ^ m : ZMod (p ^ M))
  by_cases hij : i = j
  · subst hij
    have hE2 : E * E = E := by
      ext r c
      simp only [Matrix.mul_apply, E, Matrix.of_apply]
      by_cases hri : r = i
      · subst r
        rw [Finset.sum_eq_single i]
        · simp
        · intro k _ hki; simp [hki]
        · intro hi; exact False.elim (hi (Finset.mem_univ i))
      · rw [Finset.sum_eq_zero]
        · simp [hri]
        · intro k _; simp [hri]
    let s : ZMod (p ^ M) := ∑ k ∈ Finset.range M, (-x) ^ k
    have hs : (1 + x) * s = 1 := geom_series_inv x M (zmod_pow_mul_eq_zero hm)
    let g' : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) := 1 + (s - 1) • E
    have hmul : (1 + x • E) * g' = 1 := by
      dsimp only [g']
      simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hE2, smul_smul]
      have hcoef : x + (s - 1 + (s - 1) * x) = 0 := by
        have : x + (s - 1 + (s - 1) * x) = (1 + x) * s - 1 := by ring
        rw [this, hs, sub_self]
      rw [add_assoc, ← add_smul, ← add_smul, hcoef, zero_smul, add_zero]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨g'.det, hdet⟩
  · have hE2 : E * E = 0 := by
      ext r c
      simp only [Matrix.mul_apply, E, Matrix.of_apply, Matrix.zero_apply]
      rw [Finset.sum_eq_zero]
      intro k _
      by_cases hkj : k = j
      · subst hkj; simp [Ne.symm hij]
      · simp [hkj]
    have hmul : (1 + x • E) * (1 - x • E) = 1 := by
      simp only [mul_sub, add_mul, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, hE2,
        smul_zero, add_zero, add_sub_cancel_right]
    have hdet := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    exact isUnit_iff_exists_inv.mpr ⟨(1 - x • E).det, hdet⟩

private lemma congruence_invariance_iff (n p m M : ℕ) (_hp : Nat.Prime p) (_hn : 1 ≤ n)
    (hm : 1 ≤ m) (_hmM : m ≤ M)
    (W : Submodule (ZMod (p ^ M)) (Fin n → ZMod (p ^ M)))
    (hprim : IsPrimitiveSubmodule W) :
    (∀ g : Matrix (Fin n) (Fin n) (ZMod (p ^ M)),
      InCongruenceSubgroup n p m M g → ∀ v ∈ W, g.mulVec v ∈ W) ↔
    (∀ v : Fin n → ZMod (p ^ M), (p ^ m : ZMod (p ^ M)) • v ∈ W) := by
  constructor
  · intro hinv
    rcases hprim with ⟨w, hwW, j, hwj⟩
    have hbasis : ∀ i : Fin n,
        (p ^ m : ZMod (p ^ M)) • (fun k : Fin n => if k = i then (1 : ZMod (p ^ M)) else 0) ∈ W := by
      intro i
      let E : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) :=
        Matrix.of fun r c => if r = i ∧ c = j then 1 else 0
      let g : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) := 1 + (p ^ m : ZMod (p ^ M)) • E
      have hg : InCongruenceSubgroup n p m M g := elem_perturbation_in_congr hm i j
      have hgw : g.mulVec w ∈ W := hinv g hg w hwW
      have hdiff : g.mulVec w - w ∈ W := W.sub_mem hgw hwW
      have heq : g.mulVec w - w =
          w j • ((p ^ m : ZMod (p ^ M)) • (fun k : Fin n => if k = i then (1 : ZMod (p ^ M)) else 0)) := by
        ext r
        simp only [g, E, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.add_mulVec,
          Matrix.one_mulVec, Matrix.smul_mulVec, Pi.add_apply, add_sub_cancel_left,
          Matrix.mulVec, dotProduct]
        by_cases hri : r = i
        · subst hri
          rw [Finset.sum_eq_single j]
          · simp; ring
          · intro k _ hkj; simp [hkj]
          · intro hj; exact False.elim (hj (Finset.mem_univ j))
        · rw [Finset.sum_eq_zero]
          · simp [hri]
          · intro k _; simp [hri]
      rw [heq] at hdiff
      rcases hwj with ⟨u, hu⟩
      have hscaled := W.smul_mem (((u⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))) hdiff
      rw [smul_smul, ← hu, Units.inv_mul, one_smul] at hscaled
      exact hscaled
    intro v
    have hv_sum : (p ^ m : ZMod (p ^ M)) • v =
        ∑ i : Fin n, v i • ((p ^ m : ZMod (p ^ M)) •
          (fun k : Fin n => if k = i then (1 : ZMod (p ^ M)) else 0)) := by
      ext r
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single r]
      · simp; ring
      · intro i _ hir; simp [Ne.symm hir]
      · intro hr; exact False.elim (hr (Finset.mem_univ r))
    rw [hv_sum]
    exact W.sum_mem fun i _ => W.smul_mem (v i) (hbasis i)
  · intro hpm g ⟨_, A, hA⟩ v hvW
    subst hA
    rw [Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec]
    exact W.add_mem hvW (hpm (A.mulVec v))

/-! ### Section 2: Bruhat–Tits classification of primitive submodules of `(ZMod (p^m))^2` -/

private inductive BTIndex (p m : ℕ) : Type
  | base : BTIndex p m
  | typeA (k : Fin m) (a : Fin (p ^ (k.val + 1))) : BTIndex p m
  | typeB (k : Fin m) (b : Fin (p ^ k.val)) : BTIndex p m

private lemma btIndex_equiv (p m : ℕ) :
    Nonempty (BTIndex p m ≃
      Unit ⊕ ((k : Fin m) × Fin (p ^ (k.val + 1))) ⊕ ((k : Fin m) × Fin (p ^ k.val))) :=
  ⟨{ toFun := fun
      | .base => Sum.inl ()
      | .typeA k a => Sum.inr (Sum.inl ⟨k, a⟩)
      | .typeB k b => Sum.inr (Sum.inr ⟨k, b⟩)
     invFun := fun
      | Sum.inl () => .base
      | Sum.inr (Sum.inl ⟨k, a⟩) => .typeA k a
      | Sum.inr (Sum.inr ⟨k, b⟩) => .typeB k b
     left_inv := fun x => by cases x <;> rfl
     right_inv := fun x => by rcases x with ⟨⟩ | ⟨⟨_, _⟩⟩ | ⟨⟨_, _⟩⟩ <;> rfl }⟩

private lemma btIndex_card (p m : ℕ) :
    Nat.card (BTIndex p m) = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k := by
  rcases btIndex_equiv p m with ⟨e⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_sum,
    Fintype.card_unit, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun k => p ^ (k + 1)),
    Fin.sum_univ_eq_sum_range (fun k => p ^ k), ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [pow_succ']
  ring

private lemma zmod_isUnit_iff_not_dvd {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (x : ZMod (p ^ m)) : IsUnit x ↔ ¬ p ∣ x.val := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  conv_lhs => rw [← ZMod.natCast_zmod_val x]
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < m),
    Nat.coprime_comm, hp.coprime_iff_not_dvd]

private lemma zmod_pow_dvd_val_iff {p m d : ℕ} (hp : Nat.Prime p) (hd : d ≤ m)
    (x : ZMod (p ^ m)) :
    (∃ c : ZMod (p ^ m), x = c * (p ^ d : ZMod (p ^ m))) ↔ p ^ d ∣ x.val := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hpm : p ^ d ∣ p ^ m := Nat.pow_dvd_pow p hd
  constructor
  · rintro ⟨c, rfl⟩
    rw [ZMod.val_mul]
    have hcast : ((p ^ d : ZMod (p ^ m))).val = p ^ d % p ^ m := by
      simpa [Nat.cast_pow] using ZMod.val_natCast (p ^ d) (n := p ^ m)
    rw [hcast]
    have h1 : p ^ d ∣ c.val * (p ^ d % p ^ m) := by
      have : p ^ d ∣ p ^ d % p ^ m := (Nat.dvd_mod_iff hpm).mpr (dvd_refl _)
      exact dvd_mul_of_dvd_right this c.val
    exact (Nat.dvd_mod_iff hpm).mpr h1
  · rintro ⟨k, hk⟩
    refine ⟨(k : ZMod (p ^ m)), ?_⟩
    have hx : x = (x.val : ZMod (p ^ m)) := (ZMod.natCast_zmod_val x).symm
    rw [hx, hk, Nat.cast_mul, Nat.cast_pow, mul_comm]

private lemma zmod_pow_val_dvd_iff {p m d r : ℕ} (hp : Nat.Prime p) (hd : d ≤ m) (_hr : r ≤ m) :
    p ^ d ∣ ((p ^ r : ZMod (p ^ m))).val ↔ d ≤ r := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hcast : ((p ^ r : ZMod (p ^ m))).val = p ^ r % p ^ m := by
    simpa [Nat.cast_pow] using ZMod.val_natCast (p ^ r) (n := p ^ m)
  rw [hcast, Nat.dvd_mod_iff (Nat.pow_dvd_pow p hd)]
  constructor
  · intro hdvd
    by_contra hlt
    have h1 : p ^ (r + 1) ∣ p ^ d := Nat.pow_dvd_pow p (by omega)
    have h2 : p ^ (r + 1) ∣ p ^ r := dvd_trans h1 hdvd
    have hle : p ^ (r + 1) ≤ p ^ r := Nat.le_of_dvd (pow_pos hp.pos r) h2
    have hgt : p ^ r < p ^ (r + 1) := Nat.pow_lt_pow_right hp.one_lt (Nat.lt_succ_self r)
    omega
  · exact Nat.pow_dvd_pow p

private def subA (p m : ℕ) (k : Fin m) (a : Fin (p ^ (k.val + 1))) :
    Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m)) :=
  Submodule.span (ZMod (p ^ m))
    {![(1 : ZMod (p ^ m)), (a.val : ZMod (p ^ m))], ![(0 : ZMod (p ^ m)), (p ^ (k.val + 1) : ZMod (p ^ m))]}

private def subB (p m : ℕ) (k : Fin m) (b : Fin (p ^ k.val)) :
    Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m)) :=
  Submodule.span (ZMod (p ^ m))
    {![((p * b.val : ℕ) : ZMod (p ^ m)), (1 : ZMod (p ^ m))], ![(p ^ (k.val + 1) : ZMod (p ^ m)), (0 : ZMod (p ^ m))]}

private lemma mem_subA_iff {p m : ℕ} (hp : Nat.Prime p) (k : Fin m) (a : Fin (p ^ (k.val + 1)))
    (v : Fin 2 → ZMod (p ^ m)) :
    v ∈ subA p m k a ↔ p ^ (k.val + 1) ∣ (v 1 - (a.val : ZMod (p ^ m)) * v 0).val := by
  let R := ZMod (p ^ m)
  rw [← zmod_pow_dvd_val_iff hp (by omega : k.val + 1 ≤ m)]
  constructor
  · intro hv
    rw [subA, Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, hcomb⟩
    have h0 : c₁ = v 0 := by
      have := congrFun hcomb 0
      simpa using this
    have h1 : c₁ * (a.val : R) + c₂ * (p ^ (k.val + 1) : R) = v 1 := by
      have := congrFun hcomb 1
      simpa using this
    refine ⟨c₂, ?_⟩
    rw [← h1, h0]
    ring
  · rintro ⟨c, hc⟩
    rw [subA, Submodule.mem_span_pair]
    refine ⟨v 0, c, ?_⟩
    ext i
    fin_cases i
    · simp
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h1 : v 1 = v 0 * (a.val : R) + c * (p ^ (k.val + 1) : R) := by
        have := eq_add_of_sub_eq hc
        rw [this]; ring
      exact h1.symm

private lemma mem_subB_iff {p m : ℕ} (hp : Nat.Prime p) (k : Fin m) (b : Fin (p ^ k.val))
    (v : Fin 2 → ZMod (p ^ m)) :
    v ∈ subB p m k b ↔ p ^ (k.val + 1) ∣ (v 0 - ((p * b.val : ℕ) : ZMod (p ^ m)) * v 1).val := by
  let R := ZMod (p ^ m)
  rw [← zmod_pow_dvd_val_iff hp (by omega : k.val + 1 ≤ m)]
  constructor
  · intro hv
    rw [subB, Submodule.mem_span_pair] at hv
    rcases hv with ⟨c₁, c₂, hcomb⟩
    have h1 : c₁ = v 1 := by
      have := congrFun hcomb 1
      simpa using this
    have h0 : c₁ * ((p * b.val : ℕ) : R) + c₂ * (p ^ (k.val + 1) : R) = v 0 := by
      have := congrFun hcomb 0
      simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero] using this
    refine ⟨c₂, ?_⟩
    rw [← h0, h1]
    ring
  · rintro ⟨c, hc⟩
    rw [subB, Submodule.mem_span_pair]
    refine ⟨v 1, c, ?_⟩
    ext i
    fin_cases i
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have h0 : v 0 = v 1 * ((p * b.val : ℕ) : R) + c * (p ^ (k.val + 1) : R) := by
        have := eq_add_of_sub_eq hc
        rw [this]; ring
      exact h0.symm
    · simp

private def btToSub {p m : ℕ} (x : BTIndex p m) :
    { W : Submodule (ZMod (p ^ m)) (Fin 2 → ZMod (p ^ m)) // IsPrimitiveSubmodule W } :=
  match x with
  | .base =>
    ⟨⊤, ![1, 0], Submodule.mem_top, 0, by simp⟩
  | .typeA k a =>
    ⟨subA p m k a, ![(1 : ZMod (p ^ m)), (a.val : ZMod (p ^ m))],
      Submodule.subset_span (by simp), 0, by simp⟩
  | .typeB k b =>
    ⟨subB p m k b, ![((p * b.val : ℕ) : ZMod (p ^ m)), (1 : ZMod (p ^ m))],
      Submodule.subset_span (by simp), 1, by simp⟩

private lemma subB_no_unit0 {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (k : Fin m) (b : Fin (p ^ k.val)) (v : Fin 2 → ZMod (p ^ m))
    (hv : v ∈ subB p m k b) : ¬ IsUnit (v 0) := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  rw [zmod_isUnit_iff_not_dvd hp hm, not_not]
  rw [mem_subB_iff hp] at hv
  have h1 : ∃ c : ZMod (p ^ m), v 0 - ((p * b.val : ℕ) : ZMod (p ^ m)) * v 1 =
      c * (p ^ (k.val + 1) : ZMod (p ^ m)) :=
    (zmod_pow_dvd_val_iff hp (by omega : k.val + 1 ≤ m) _).mpr hv
  rcases h1 with ⟨c, hc⟩
  have hv0 : v 0 = ((b.val : ZMod (p ^ m)) * v 1 + c * (p ^ k.val : ZMod (p ^ m))) *
      (p ^ 1 : ZMod (p ^ m)) := by
    have h2 : v 0 = ((p * b.val : ℕ) : ZMod (p ^ m)) * v 1 + c * (p ^ (k.val + 1) : ZMod (p ^ m)) := by
      rw [eq_add_of_sub_eq hc]
      ring
    rw [h2, Nat.cast_mul, pow_succ, pow_one]
    ring
  exact (zmod_pow_dvd_val_iff hp hm (v 0)).mp ⟨_, hv0⟩ |> (by simpa using ·)

private lemma btToSub_injective {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    Function.Injective (btToSub (p := p) (m := m)) := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  intro x y hxy
  have hW : (btToSub x).val = (btToSub y).val := congrArg Subtype.val hxy
  cases x with
  | base =>
    cases y with
    | base => rfl
    | typeA k a =>
      dsimp only [btToSub] at hW
      have h01 : ![(0 : ZMod (p ^ m)), 1] ∈ subA p m k a := by
        rw [← hW]; exact Submodule.mem_top
      rw [mem_subA_iff hp] at h01
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero] at h01
      have h1 : p ^ (k.val + 1) ∣ ((p ^ 0 : ZMod (p ^ m))).val := by simpa using h01
      have hle := (zmod_pow_val_dvd_iff hp (by omega) (by omega)).mp h1
      omega
    | typeB k b =>
      dsimp only [btToSub] at hW
      have h10 : ![(1 : ZMod (p ^ m)), 0] ∈ subB p m k b := by
        rw [← hW]; exact Submodule.mem_top
      exact False.elim (subB_no_unit0 hp hm k b _ h10 (by simp))
  | typeA k₁ a₁ =>
    cases y with
    | base =>
      dsimp only [btToSub] at hW
      have h01 : ![(0 : ZMod (p ^ m)), 1] ∈ subA p m k₁ a₁ := by
        rw [hW]; exact Submodule.mem_top
      rw [mem_subA_iff hp] at h01
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero] at h01
      have h1 : p ^ (k₁.val + 1) ∣ ((p ^ 0 : ZMod (p ^ m))).val := by simpa using h01
      have hle := (zmod_pow_val_dvd_iff hp (by omega) (by omega)).mp h1
      omega
    | typeA k₂ a₂ =>
      dsimp only [btToSub] at hW
      have h12 : ![(0 : ZMod (p ^ m)), (p ^ (k₁.val + 1) : ZMod (p ^ m))] ∈ subA p m k₂ a₂ := by
        rw [← hW]; exact Submodule.subset_span (by simp)
      have h21 : ![(0 : ZMod (p ^ m)), (p ^ (k₂.val + 1) : ZMod (p ^ m))] ∈ subA p m k₁ a₁ := by
        rw [hW]; exact Submodule.subset_span (by simp)
      rw [mem_subA_iff hp] at h12 h21
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero] at h12 h21
      have hle1 := (zmod_pow_val_dvd_iff hp (by omega) (by omega)).mp h12
      have hle2 := (zmod_pow_val_dvd_iff hp (by omega) (by omega)).mp h21
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      have ha_mem : ![(1 : ZMod (p ^ m)), (a₁.val : ZMod (p ^ m))] ∈ subA p m k₁ a₂ := by
        rw [← hW]; exact Submodule.subset_span (by simp)
      rw [mem_subA_iff hp] at ha_mem
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at ha_mem
      have ha_eq : a₁.val = a₂.val := by
        have hpm_le : p ^ (k₁.val + 1) ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
        have h1lt : a₁.val < p ^ m := lt_of_lt_of_le a₁.isLt hpm_le
        have h2lt : a₂.val < p ^ m := lt_of_lt_of_le a₂.isLt hpm_le
        by_cases hle : a₂.val ≤ a₁.val
        · have hsub : ((a₁.val : ZMod (p ^ m)) - (a₂.val : ZMod (p ^ m))).val = a₁.val - a₂.val := by
            rw [← Nat.cast_sub hle, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at ha_mem
          have hlt : a₁.val - a₂.val < p ^ (k₁.val + 1) := by omega
          have hz := Nat.eq_zero_of_dvd_of_lt ha_mem hlt
          omega
        · have hle' : a₁.val ≤ a₂.val := by omega
          have hneg : ![(1 : ZMod (p ^ m)), (a₂.val : ZMod (p ^ m))] ∈ subA p m k₁ a₁ := by
            rw [hW]; exact Submodule.subset_span (by simp)
          rw [mem_subA_iff hp] at hneg
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at hneg
          have hsub : ((a₂.val : ZMod (p ^ m)) - (a₁.val : ZMod (p ^ m))).val = a₂.val - a₁.val := by
            rw [← Nat.cast_sub hle', ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hneg
          have hlt : a₂.val - a₁.val < p ^ (k₁.val + 1) := by omega
          have hz := Nat.eq_zero_of_dvd_of_lt hneg hlt
          omega
      have ha : a₁ = a₂ := Fin.ext ha_eq
      subst ha
      rfl
    | typeB k₂ b₂ =>
      dsimp only [btToSub] at hW
      have h1 : ![(1 : ZMod (p ^ m)), (a₁.val : ZMod (p ^ m))] ∈ subB p m k₂ b₂ := by
        rw [← hW]; exact Submodule.subset_span (by simp)
      exact False.elim (subB_no_unit0 hp hm k₂ b₂ _ h1 (by simp))
  | typeB k₁ b₁ =>
    cases y with
    | base =>
      dsimp only [btToSub] at hW
      have h10 : ![(1 : ZMod (p ^ m)), 0] ∈ subB p m k₁ b₁ := by
        rw [hW]; exact Submodule.mem_top
      exact False.elim (subB_no_unit0 hp hm k₁ b₁ _ h10 (by simp))
    | typeA k₂ a₂ =>
      dsimp only [btToSub] at hW
      have h1 : ![(1 : ZMod (p ^ m)), (a₂.val : ZMod (p ^ m))] ∈ subB p m k₁ b₁ := by
        rw [hW]; exact Submodule.subset_span (by simp)
      exact False.elim (subB_no_unit0 hp hm k₁ b₁ _ h1 (by simp))
    | typeB k₂ b₂ =>
      dsimp only [btToSub] at hW
      have h12 : ![(p ^ (k₁.val + 1) : ZMod (p ^ m)), 0] ∈ subB p m k₂ b₂ := by
        rw [← hW]; exact Submodule.subset_span (by simp)
      have h21 : ![(p ^ (k₂.val + 1) : ZMod (p ^ m)), 0] ∈ subB p m k₁ b₁ := by
        rw [hW]; exact Submodule.subset_span (by simp)
      rw [mem_subB_iff hp] at h12 h21
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero, sub_zero] at h12 h21
      have hle1 := (zmod_pow_val_dvd_iff hp (by omega) (by omega)).mp h12
      have hle2 := (zmod_pow_val_dvd_iff hp (by omega) (by omega)).mp h21
      have hk : k₁ = k₂ := Fin.ext (by omega)
      subst hk
      have hb_mem : ![((p * b₁.val : ℕ) : ZMod (p ^ m)), 1] ∈ subB p m k₁ b₂ := by
        rw [← hW]; exact Submodule.subset_span (by simp)
      rw [mem_subB_iff hp] at hb_mem
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at hb_mem
      have hpm_le : p ^ (k₁.val + 1) ≤ p ^ m := Nat.pow_le_pow_right hp.pos (by omega)
      have h1lt : p * b₁.val < p ^ (k₁.val + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left b₁.isLt hp.pos
      have h2lt : p * b₂.val < p ^ (k₁.val + 1) := by
        rw [pow_succ']; exact Nat.mul_lt_mul_of_pos_left b₂.isLt hp.pos
      have hb_eq : b₁.val = b₂.val := by
        by_cases hle : b₂.val ≤ b₁.val
        · have hple : p * b₂.val ≤ p * b₁.val := Nat.mul_le_mul_left p hle
          have hsub : (((p * b₁.val : ℕ) : ZMod (p ^ m)) - ((p * b₂.val : ℕ) : ZMod (p ^ m))).val =
              p * b₁.val - p * b₂.val := by
            rw [← Nat.cast_sub hple, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hb_mem
          have hz := Nat.eq_zero_of_dvd_of_lt hb_mem (by omega)
          have hpeq : p * b₁.val = p * b₂.val := by omega
          exact Nat.eq_of_mul_eq_mul_left hp.pos hpeq
        · have hle' : b₁.val ≤ b₂.val := by omega
          have hple : p * b₁.val ≤ p * b₂.val := Nat.mul_le_mul_left p hle'
          have hneg : ![((p * b₂.val : ℕ) : ZMod (p ^ m)), 1] ∈ subB p m k₁ b₁ := by
            rw [hW]; exact Submodule.subset_span (by simp)
          rw [mem_subB_iff hp] at hneg
          simp only [Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at hneg
          have hsub : (((p * b₂.val : ℕ) : ZMod (p ^ m)) - ((p * b₁.val : ℕ) : ZMod (p ^ m))).val =
              p * b₂.val - p * b₁.val := by
            rw [← Nat.cast_sub hple, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
          rw [hsub] at hneg
          have hz := Nat.eq_zero_of_dvd_of_lt hneg (by omega)
          have hpeq : p * b₂.val = p * b₁.val := by omega
          exact (Nat.eq_of_mul_eq_mul_left hp.pos hpeq).symm
      have hb : b₁ = b₂ := Fin.ext hb_eq
      subst hb
      rfl

private lemma ideal_zmod_pow_char {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m)
    (I : Submodule (ZMod (p ^ m)) (ZMod (p ^ m))) (h1 : (1 : ZMod (p ^ m)) ∉ I) :
    ∃ k : Fin m, ∀ x : ZMod (p ^ m), x ∈ I ↔ p ^ (k.val + 1) ∣ x.val := by
  classical
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  have hpm_zero : (p ^ m : ZMod (p ^ m)) = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have hex : ∃ d : ℕ, (p ^ d : ZMod (p ^ m)) ∈ I :=
    ⟨m, by rw [hpm_zero]; exact I.zero_mem⟩
  let d := Nat.find hex
  have hd_mem : (p ^ d : ZMod (p ^ m)) ∈ I := Nat.find_spec hex
  have hd_le : d ≤ m := Nat.find_min' hex (by rw [hpm_zero]; exact I.zero_mem)
  have hd_pos : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    rw [hd0, pow_zero] at hd_mem
    exact h1 hd_mem
  refine ⟨⟨d - 1, by omega⟩, fun x => ?_⟩
  have hdk : d - 1 + 1 = d := by omega
  rw [hdk]
  constructor
  · intro hxI
    by_cases hx0 : x.val = 0
    · rw [hx0]; exact dvd_zero _
    · let r := x.val.factorization p
      have hr_dvd : p ^ r ∣ x.val := Nat.ordProj_dvd x.val p
      rcases hr_dvd with ⟨u, hu⟩
      have hpu : ¬ p ∣ u := by
        intro hdu
        have hd1 : p ^ (r + 1) ∣ x.val := by
          rcases hdu with ⟨t, rfl⟩
          exact ⟨t, by rw [hu, pow_succ]; ring⟩
        have hle := (hp.pow_dvd_iff_le_factorization hx0).mp hd1
        omega
      have hu_unit : IsUnit (u : ZMod (p ^ m)) := by
        rw [ZMod.isUnit_iff_coprime, Nat.coprime_pow_right_iff (by omega : 0 < m),
          Nat.coprime_comm, hp.coprime_iff_not_dvd]
        exact hpu
      have hpr_mem : (p ^ r : ZMod (p ^ m)) ∈ I := by
        rcases hu_unit with ⟨v, hv⟩
        have hxcast : x = (u : ZMod (p ^ m)) * (p ^ r : ZMod (p ^ m)) := by
          have := (ZMod.natCast_zmod_val x).symm
          rw [this, hu, Nat.cast_mul, Nat.cast_pow, mul_comm]
        rw [hxcast] at hxI
        have hsc := I.smul_mem (((v⁻¹ : (ZMod (p ^ m))ˣ) : ZMod (p ^ m))) hxI
        rw [smul_eq_mul, ← mul_assoc, ← hv, Units.inv_mul, one_mul] at hsc
        exact hsc
      have hdr : d ≤ r := Nat.find_min' hex hpr_mem
      exact dvd_trans (Nat.pow_dvd_pow p hdr) ⟨u, hu⟩
  · intro hdvd
    rcases (zmod_pow_dvd_val_iff hp hd_le x).mpr hdvd with ⟨c, rfl⟩
    exact I.smul_mem c hd_mem

private lemma btToSub_surjective {p m : ℕ} (hp : Nat.Prime p) (hm : 1 ≤ m) :
    Function.Surjective (btToSub (p := p) (m := m)) := by
  have : NeZero (p ^ m) := ⟨(pow_pos hp.pos m).ne'⟩
  let R := ZMod (p ^ m)
  rintro ⟨W, hprim⟩
  by_cases hu0 : ∃ v ∈ W, IsUnit (v 0)
  · rcases hu0 with ⟨v, hvW, ⟨u, hu⟩⟩
    let uinv : R := ((u⁻¹ : Rˣ) : R)
    let y : R := uinv * v 1
    have h1y : ![(1 : R), y] ∈ W := by
      have hsc := W.smul_mem uinv hvW
      have heq : uinv • v = ![(1 : R), y] := by
        ext i; fin_cases i
        · simp [uinv, ← hu]
        · simp [y]
      rwa [heq] at hsc
    let I : Submodule R R :=
      { carrier := { x : R | ![(0 : R), x] ∈ W }
        add_mem' := fun {x₁ x₂} h1 h2 => by
          show ![(0 : R), x₁ + x₂] ∈ W
          have heq : ![(0 : R), x₁ + x₂] = ![(0 : R), x₁] + ![(0 : R), x₂] := by
            ext i; fin_cases i <;> simp
          rw [heq]; exact W.add_mem h1 h2
        zero_mem' := by
          show ![(0 : R), 0] ∈ W
          have heq : ![(0 : R), 0] = (0 : Fin 2 → R) := by
            ext i; fin_cases i <;> simp
          rw [heq]; exact W.zero_mem
        smul_mem' := fun c {x} hx => by
          show ![(0 : R), c • x] ∈ W
          have heq : ![(0 : R), c • x] = c • ![(0 : R), x] := by
            ext i; fin_cases i <;> simp
          rw [heq]; exact W.smul_mem c hx }
    by_cases h1I : (1 : R) ∈ I
    · refine ⟨.base, Subtype.ext ?_⟩
      change ⊤ = W
      ext w
      simp only [Submodule.mem_top, true_iff]
      have h01 : ![(0 : R), 1] ∈ W := h1I
      have hcomb : w = w 0 • ![(1 : R), y] + (w 1 - y * w 0) • ![(0 : R), 1] := by
        ext i; fin_cases i <;> simp; ring
      rw [hcomb]
      exact W.add_mem (W.smul_mem _ h1y) (W.smul_mem _ h01)
    · rcases ideal_zmod_pow_char hp hm I h1I with ⟨k, hkI⟩
      let a : Fin (p ^ (k.val + 1)) := ⟨y.val % p ^ (k.val + 1),
        Nat.mod_lt _ (pow_pos hp.pos _)⟩
      refine ⟨.typeA k a, Subtype.ext ?_⟩
      change subA p m k a = W
      have hya_dvd : p ^ (k.val + 1) ∣ (y - (a.val : R)).val := by
        have hle : a.val ≤ y.val := Nat.mod_le y.val _
        have hlt : y.val - a.val < p ^ m := lt_of_le_of_lt (Nat.sub_le _ _) y.val_lt
        have hsub : (y - (a.val : R)).val = y.val - a.val := by
          have hyc : y = (y.val : R) := (ZMod.natCast_zmod_val y).symm
          conv_lhs => rw [hyc, ← Nat.cast_sub hle]
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
        rw [hsub]
        have hdm := Nat.div_add_mod y.val (p ^ (k.val + 1))
        refine ⟨y.val / p ^ (k.val + 1), ?_⟩
        dsimp only [a]; omega
      have hya_I : y - (a.val : R) ∈ I := (hkI _).mpr hya_dvd
      have h1a : ![(1 : R), (a.val : R)] ∈ W := by
        have heq : ![(1 : R), (a.val : R)] = ![(1 : R), y] - ![(0 : R), y - (a.val : R)] := by
          ext i; fin_cases i <;> simp
        rw [heq]; exact W.sub_mem h1y hya_I
      ext w
      rw [mem_subA_iff hp]
      have hdecomp : w = w 0 • ![(1 : R), (a.val : R)] +
          ![(0 : R), w 1 - (a.val : R) * w 0] := by
        ext i; fin_cases i <;> simp; ring
      constructor
      · intro hdvd
        have h0w : ![(0 : R), w 1 - (a.val : R) * w 0] ∈ W := (hkI _).mpr hdvd
        rw [hdecomp]
        exact W.add_mem (W.smul_mem _ h1a) h0w
      · intro hwW
        have h0w : ![(0 : R), w 1 - (a.val : R) * w 0] ∈ W := by
          have heq : ![(0 : R), w 1 - (a.val : R) * w 0] = w - w 0 • ![(1 : R), (a.val : R)] := by
            ext i; fin_cases i <;> simp; ring
          rw [heq]; exact W.sub_mem hwW (W.smul_mem (w 0) h1a)
        exact (hkI _).mp h0w
  · push Not at hu0
    rcases hprim with ⟨v, hvW, i, hvi⟩
    have hv1 : IsUnit (v 1) := by
      fin_cases i
      · exact False.elim (hu0 v hvW hvi)
      · exact hvi
    rcases hv1 with ⟨u, hu⟩
    let uinv : R := ((u⁻¹ : Rˣ) : R)
    let z : R := uinv * v 0
    have hz1 : ![z, (1 : R)] ∈ W := by
      have hsc := W.smul_mem uinv hvW
      have heq : uinv • v = ![z, (1 : R)] := by
        ext i; fin_cases i
        · simp [z]
        · simp [uinv, ← hu]
      rwa [heq] at hsc
    have hpz : p ∣ z.val := by
      have hnu : ¬ IsUnit z := hu0 ![z, 1] hz1
      rwa [zmod_isUnit_iff_not_dvd hp hm, not_not] at hnu
    rcases hpz with ⟨t, ht⟩
    let J : Submodule R R :=
      { carrier := { x : R | ![x, (0 : R)] ∈ W }
        add_mem' := fun {x₁ x₂} h1 h2 => by
          show ![x₁ + x₂, (0 : R)] ∈ W
          have heq : ![x₁ + x₂, (0 : R)] = ![x₁, (0 : R)] + ![x₂, (0 : R)] := by
            ext i; fin_cases i <;> simp
          rw [heq]; exact W.add_mem h1 h2
        zero_mem' := by
          show ![(0 : R), (0 : R)] ∈ W
          have heq : ![(0 : R), (0 : R)] = (0 : Fin 2 → R) := by
            ext i; fin_cases i <;> simp
          rw [heq]; exact W.zero_mem
        smul_mem' := fun c {x} hx => by
          show ![c • x, (0 : R)] ∈ W
          have heq : ![c • x, (0 : R)] = c • ![x, (0 : R)] := by
            ext i; fin_cases i <;> simp
          rw [heq]; exact W.smul_mem c hx }
    have h1J : (1 : R) ∉ J := fun h => hu0 ![1, 0] h (by simp)
    rcases ideal_zmod_pow_char hp hm J h1J with ⟨k, hkJ⟩
    let b : Fin (p ^ k.val) := ⟨t % p ^ k.val, Nat.mod_lt _ (pow_pos hp.pos _)⟩
    refine ⟨.typeB k b, Subtype.ext ?_⟩
    change subB p m k b = W
    have hzb_dvd : p ^ (k.val + 1) ∣ (z - ((p * b.val : ℕ) : R)).val := by
      have hle : p * b.val ≤ z.val := by
        rw [ht]; exact Nat.mul_le_mul_left p (Nat.mod_le t _)
      have hlt : z.val - p * b.val < p ^ m := lt_of_le_of_lt (Nat.sub_le _ _) z.val_lt
      have hsub : (z - ((p * b.val : ℕ) : R)).val = z.val - p * b.val := by
        have hzc : z = (z.val : R) := (ZMod.natCast_zmod_val z).symm
        conv_lhs => rw [hzc, ← Nat.cast_sub hle]
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hlt]
      rw [hsub, ht, ← Nat.mul_sub_left_distrib, pow_succ']
      apply Nat.mul_dvd_mul_left p
      have hdm := Nat.div_add_mod t (p ^ k.val)
      refine ⟨t / p ^ k.val, ?_⟩
      dsimp only [b]; omega
    have hzb_J : z - ((p * b.val : ℕ) : R) ∈ J := (hkJ _).mpr hzb_dvd
    have hb1 : ![((p * b.val : ℕ) : R), (1 : R)] ∈ W := by
      have heq : ![((p * b.val : ℕ) : R), (1 : R)] = ![z, (1 : R)] - ![z - ((p * b.val : ℕ) : R), (0 : R)] := by
        ext i; fin_cases i <;> simp
      rw [heq]; exact W.sub_mem hz1 hzb_J
    ext w
    rw [mem_subB_iff hp]
    have hdecomp : w = w 1 • ![((p * b.val : ℕ) : R), (1 : R)] +
        ![w 0 - ((p * b.val : ℕ) : R) * w 1, (0 : R)] := by
      ext i; fin_cases i <;> simp; ring
    constructor
    · intro hdvd
      have hw0 : ![w 0 - ((p * b.val : ℕ) : R) * w 1, (0 : R)] ∈ W := (hkJ _).mpr hdvd
      rw [hdecomp]
      exact W.add_mem (W.smul_mem _ hb1) hw0
    · intro hwW
      have hw0 : ![w 0 - ((p * b.val : ℕ) : R) * w 1, (0 : R)] ∈ W := by
        have heq : ![w 0 - ((p * b.val : ℕ) : R) * w 1, (0 : R)] =
            w - w 1 • ![((p * b.val : ℕ) : R), (1 : R)] := by
          ext i; fin_cases i <;> simp; ring
        rw [heq]; exact W.sub_mem hwW (W.smul_mem (w 1) hb1)
      exact (hkJ _).mp hw0

private lemma fixedPointCount_eq_sum (p m : ℕ) (hp : Nat.Prime p) (hm : 1 ≤ m) :
    fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k := by
  have hbij : Function.Bijective (btToSub (p := p) (m := m)) :=
    ⟨btToSub_injective hp hm, btToSub_surjective hp hm⟩
  rw [fixedPointCount, ← Nat.card_congr (Equiv.ofBijective _ hbij), btIndex_card]

private lemma geom_sum_formula (p m : ℕ) (hp : 2 ≤ p) :
    (p - 1) * (1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k) = p ^ (m + 1) + p ^ m - 2 := by
  have hp1 : 1 ≤ p := by omega
  induction m with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, add_zero, mul_one, zero_add, pow_one, pow_zero]
    omega
  | succ k ih =>
    rw [Finset.sum_range_succ, ← add_assoc, mul_add, ih]
    have h2 : 2 ≤ p ^ (k + 1) + p ^ k := by
      have : 1 ≤ p ^ k := Nat.one_le_pow k p (by omega)
      have : 2 ≤ p ^ (k + 1) := by rw [pow_succ]; nlinarith
      omega
    have h2' : 2 ≤ p ^ (k + 2) + p ^ (k + 1) := by
      have : 1 ≤ p ^ (k + 1) := Nat.one_le_pow (k + 1) p (by omega)
      have : 2 ≤ p ^ (k + 2) := by rw [pow_succ]; nlinarith
      omega
    zify [hp1, h2, h2']
    ring

private lemma fixedPointCount_props (p m : ℕ) (hp : Nat.Prime p) (hm : 1 ≤ m) :
    fixedPointCount p m = 1 + ∑ k ∈ Finset.range m, (p + 1) * p ^ k ∧
    (p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2 ∧
    p ^ m < fixedPointCount p m ∧
    fixedPointCount p m ≤ 3 * p ^ m := by
  have hp1 : 1 ≤ p := hp.one_le
  have hsum := fixedPointCount_eq_sum p m hp hm
  have hgeom : (p - 1) * fixedPointCount p m = p ^ (m + 1) + p ^ m - 2 := by
    rw [hsum]
    exact geom_sum_formula p m hp.two_le
  have hpm_ge2 : 2 ≤ p ^ m := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp.pos hm
  have hlt : p ^ m < fixedPointCount p m := by
    have hmul_lt : (p - 1) * p ^ m < (p - 1) * fixedPointCount p m := by
      rw [hgeom]
      have hpm1 : p ^ (m + 1) = p * p ^ m := pow_succ' p m
      have hsub : (p - 1) * p ^ m + p ^ m = p * p ^ m := by
        zify [hp1]; ring
      omega
    exact Nat.lt_of_mul_lt_mul_left hmul_lt
  have hle : fixedPointCount p m ≤ 3 * p ^ m := by
    have hmul_le : (p - 1) * fixedPointCount p m ≤ (p - 1) * (3 * p ^ m) := by
      rw [hgeom]
      have hpm1 : p ^ (m + 1) = p * p ^ m := pow_succ' p m
      have hp2 : 2 ≤ p := hp.two_le
      have hcmp : p * p ^ m + p ^ m ≤ (p - 1) * (3 * p ^ m) := by
        zify [hp1]
        have hpz : (2 : ℤ) ≤ p := by exact_mod_cast hp2
        have hpmz : (2 : ℤ) ≤ (p : ℤ) ^ m := by exact_mod_cast hpm_ge2
        nlinarith
      omega
    exact Nat.le_of_mul_le_mul_left hmul_le (by have := hp.two_le; omega)
  exact ⟨hsum, hgeom, hlt, hle⟩

private lemma fixedPointCount_two (m : ℕ) (hm : 1 ≤ m) :
    fixedPointCount 2 m = 3 * 2 ^ m - 2 := by
  have h := (fixedPointCount_props 2 m Nat.prime_two hm).2.1
  have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := pow_succ' 2 m
  omega

end OMA.P_mo_323669

theorem OMA.solution : type_of% @OMA.S_mo_323669.main :=
  ⟨OMA.P_mo_323669.congruence_invariance_iff,
   OMA.P_mo_323669.fixedPointCount_props,
   OMA.P_mo_323669.fixedPointCount_two⟩
