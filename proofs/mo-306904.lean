import OMAStatements.S_mo_306904
import Mathlib

/-!
# Proof for mo-306904: Absolute power-sum generating function for monomial-to-power-sum transition

For `σ : Equiv.Perm (Fin m)`, all parts of `mergedParts a σ` are positive when `∀ i, 0 < a i`,
and their sum equals `∑ i, a i`, so `mergedParts a σ` defines a `Nat.Partition (∑ i, a i)` of
card `Nat.card (Cycles σ)`. Every permutation `σ` contributing to a given `b` therefore has the
same sign `(-1)^(m - b.parts.card)`, eliminating all cancellation inside `|coefficient a b.parts|`.
Summing over `b` collapses via `Finset.sum_fiberwise` to `(∑ σ, z ^ Nat.card (Cycles σ)) / labelingFactor a`,
which evaluates to `(∏ i : Fin m, (z + i.val)) / labelingFactor a` by induction via `Equiv.Perm.decomposeFin`.
-/

namespace OMA.P_mo_306904

open scoped BigOperators
open OMA.S_mo_306904

private lemma mergedParts_card {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (mergedParts a σ).card = Nat.card (Cycles σ) := by
  classical
  letI := Fintype.ofFinite (Cycles σ)
  simp only [mergedParts, Multiset.card_map, Finset.card_val]
  exact (Nat.card_eq_fintype_card).symm

private lemma mergedParts_pos {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin m)) :
    ∀ x ∈ mergedParts a σ, 0 < x := by
  classical
  letI := Fintype.ofFinite (Cycles σ)
  intro x hx
  simp only [mergedParts, Multiset.mem_map, Finset.mem_val, Finset.mem_univ, true_and] at hx
  rcases hx with ⟨c, rfl⟩
  obtain ⟨i, rfl⟩ := Quotient.exists_rep c
  have hle : a i ≤ ∑ j : Fin m, if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) j =
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i then a j else 0 := by
    refine (Finset.single_le_sum (fun j _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq' ?_
    simp
  exact lt_of_lt_of_le (ha i) hle

private lemma mergedParts_sum {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (mergedParts a σ).sum = ∑ i : Fin m, a i := by
  classical
  letI := Fintype.ofFinite (Cycles σ)
  have hsum : (mergedParts a σ).sum =
      ∑ c : Cycles σ, ∑ i : Fin m,
        if Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c then a i else 0 := by
    change (Finset.univ.val.map _).sum = _
    exact (Finset.sum_eq_multiset_sum _ _).symm
  rw [hsum, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

private noncomputable def partOf {m : ℕ} {a : Fin m → ℕ} (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin m)) : Nat.Partition (∑ i, a i) where
  parts := mergedParts a σ
  parts_pos hx := mergedParts_pos ha σ _ hx
  parts_sum := mergedParts_sum a σ

private lemma sameCycle_of_iterate {α : Type*} (σ : Equiv.Perm α) (k : ℕ) (x : α) :
    σ.SameCycle x ((σ^[k]) x) :=
  ⟨(k : ℤ), by rw [zpow_natCast, Equiv.Perm.coe_pow]⟩

private lemma card_cycles_decompose_zero {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Nat.card (Cycles (Equiv.Perm.decomposeFin.symm (0, e))) = Nat.card (Cycles e) + 1 := by
  let σ := Equiv.Perm.decomposeFin.symm ((0 : Fin (m + 1)), e)
  have h0 : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hsucc : ∀ x : Fin m, σ x.succ = (e x).succ := by
    intro x
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  have hpow0 : ∀ k : ℕ, (σ^[k]) 0 = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', ih, h0]
  have hpow_succ : ∀ (k : ℕ) (x : Fin m), (σ^[k]) x.succ = ((e^[k]) x).succ := by
    intro k x
    induction k generalizing x with
    | zero => rfl
    | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hsucc]
  have he_same : ∀ x y : Fin m, σ.SameCycle x.succ y.succ ↔ e.SameCycle x y := by
    intro x y
    constructor
    · intro hsc
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      rw [Equiv.Perm.coe_pow, hpow_succ] at hk
      have hxy : (e^[k]) x = y := Fin.succ_injective _ hk
      exact hxy ▸ sameCycle_of_iterate e k x
    · intro hsc
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      rw [Equiv.Perm.coe_pow] at hk
      have hxy : (σ^[k]) x.succ = y.succ := by rw [hpow_succ, hk]
      exact hxy ▸ sameCycle_of_iterate σ k x.succ
  have hzero_same : ∀ u : Fin (m + 1), σ.SameCycle 0 u ↔ u = 0 := by
    intro u
    constructor
    · intro hsc
      obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hsc
      rw [Equiv.Perm.coe_pow, hpow0] at hk
      exact hk.symm
    · rintro rfl
      exact Equiv.Perm.SameCycle.rfl
  let g : Fin (m + 1) → Option (Cycles e) :=
    Fin.cases none (fun x => some (Quotient.mk _ x))
  have hg_well : ∀ u v : Fin (m + 1), σ.SameCycle u v → g u = g v := by
    intro u v huv
    cases u using Fin.cases with
    | zero =>
      obtain rfl := (hzero_same v).mp huv
      rfl
    | succ x =>
      cases v using Fin.cases with
      | zero =>
        obtain hx0 := (hzero_same x.succ).mp huv.symm
        exact absurd hx0 (Fin.succ_ne_zero x)
      | succ y =>
        simp only [g, Fin.cases_succ]
        exact congrArg some (Quotient.sound ((he_same x y).mp huv))
  let equ : Cycles σ ≃ Option (Cycles e) :=
    { toFun := Quotient.lift g hg_well
      invFun := fun
        | none => Quotient.mk _ (0 : Fin (m + 1))
        | some c => Quotient.lift (fun x : Fin m => Quotient.mk _ x.succ)
            (fun _ _ h => Quotient.sound ((he_same _ _).mpr h)) c
      left_inv := by
        intro c
        induction c using Quotient.ind with
        | _ u =>
          cases u using Fin.cases with
          | zero => rfl
          | succ x => rfl
      right_inv := by
        intro o
        rcases o with _ | c
        · rfl
        · induction c using Quotient.ind with
          | _ x => rfl }
  classical
  letI := Fintype.ofFinite (Cycles σ)
  letI := Fintype.ofFinite (Cycles e)
  rw [Nat.card_congr equ, Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card]

private lemma card_cycles_decompose_succ {m : ℕ} (q : Fin m) (e : Equiv.Perm (Fin m)) :
    Nat.card (Cycles (Equiv.Perm.decomposeFin.symm (q.succ, e))) = Nat.card (Cycles e) := by
  let σ := Equiv.Perm.decomposeFin.symm (q.succ, e)
  have h0 : σ 0 = q.succ := Equiv.Perm.decomposeFin_symm_apply_zero q.succ e
  have hsucc_eq : ∀ x : Fin m, e x = q → σ x.succ = 0 := by
    intro x hx
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, hx, Equiv.swap_apply_right]
  have hsucc_ne : ∀ x : Fin m, e x ≠ q → σ x.succ = (e x).succ := by
    intro x hx
    rw [Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hx (Fin.succ_injective _ h))]
  let f : Fin (m + 1) → Fin m := Fin.cases q id
  have hf_step : ∀ u : Fin (m + 1), e.SameCycle (f u) (f (σ u)) := by
    intro u
    cases u using Fin.cases with
    | zero =>
      rw [h0]
      exact Equiv.Perm.SameCycle.rfl
    | succ x =>
      by_cases hx : e x = q
      · rw [hsucc_eq x hx]
        dsimp [f]
        rw [← hx]
        exact sameCycle_of_iterate e 1 x
      · rw [hsucc_ne x hx]
        exact sameCycle_of_iterate e 1 x
  have hfwd : ∀ u v : Fin (m + 1), σ.SameCycle u v → e.SameCycle (f u) (f v) := by
    intro u v huv
    obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq huv
    rw [Equiv.Perm.coe_pow] at hk
    rw [← hk]
    clear hk huv v
    induction k generalizing u with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (hf_step u).trans (ih (σ u))
  have hσ_step : ∀ x : Fin m, σ.SameCycle x.succ (e x).succ := by
    intro x
    by_cases hx : e x = q
    · have h2 : (σ^[2]) x.succ = (e x).succ := by
        rw [Function.iterate_succ_apply', Function.iterate_one, hsucc_eq x hx, h0, hx]
      exact h2 ▸ sameCycle_of_iterate σ 2 x.succ
    · have h1 : (σ^[1]) x.succ = (e x).succ := by
        rw [Function.iterate_one, hsucc_ne x hx]
      exact h1 ▸ sameCycle_of_iterate σ 1 x.succ
  have hbwd : ∀ x y : Fin m, e.SameCycle x y → σ.SameCycle x.succ y.succ := by
    intro x y hxy
    obtain ⟨k, hk⟩ := Equiv.Perm.SameCycle.exists_nat_pow_eq hxy
    rw [Equiv.Perm.coe_pow] at hk
    rw [← hk]
    clear hk hxy y
    induction k generalizing x with
    | zero => exact Equiv.Perm.SameCycle.rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply]
      exact (hσ_step x).trans (ih (e x))
  let equ : Cycles σ ≃ Cycles e :=
    { toFun := Quotient.lift (fun u => Quotient.mk _ (f u)) (fun _ _ h => Quotient.sound (hfwd _ _ h))
      invFun := Quotient.lift (fun x : Fin m => Quotient.mk _ x.succ)
        (fun _ _ h => Quotient.sound (hbwd _ _ h))
      left_inv := by
        intro c
        induction c using Quotient.ind with
        | _ u =>
          cases u using Fin.cases with
          | zero =>
            apply Quotient.sound
            have h1 : σ.SameCycle 0 (σ 0) := by simpa using sameCycle_of_iterate σ 1 0
            rw [h0] at h1
            exact h1.symm
          | succ x => rfl
      right_inv := by
        intro c
        induction c using Quotient.ind with
        | _ x => rfl }
  exact Nat.card_congr equ

private lemma sum_z_pow_cycles : ∀ (m : ℕ) (z : ℝ),
    (∑ σ : Equiv.Perm (Fin m), z ^ Nat.card (Cycles σ)) = ∏ i : Fin m, (z + i.val)
  | 0, z => by
    have hcard : ∀ σ : Equiv.Perm (Fin 0), Nat.card (Cycles σ) = 0 := by
      intro σ
      haveI : IsEmpty (Cycles σ) := ⟨fun c => Quotient.inductionOn c (fun x => x.elim0)⟩
      exact Nat.card_of_isEmpty
    simp_rw [hcard]
    simp
  | m + 1, z => by
    have ih := sum_z_pow_cycles m z
    rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm]
    rw [Fintype.sum_prod_type]
    rw [Fin.sum_univ_succ]
    have h0 : (∑ e : Equiv.Perm (Fin m),
        z ^ Nat.card (Cycles (Equiv.Perm.decomposeFin.symm (0, e)))) =
        z * ∑ e : Equiv.Perm (Fin m), z ^ Nat.card (Cycles e) := by
      simp_rw [card_cycles_decompose_zero, pow_succ', ← Finset.mul_sum]
    have hs : (∑ q : Fin m, ∑ e : Equiv.Perm (Fin m),
        z ^ Nat.card (Cycles (Equiv.Perm.decomposeFin.symm (q.succ, e)))) =
        (m : ℝ) * ∑ e : Equiv.Perm (Fin m), z ^ Nat.card (Cycles e) := by
      simp_rw [card_cycles_decompose_succ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    rw [h0, hs, ih, Fin.prod_univ_castSucc]
    simp only [Fin.val_last, Fin.val_castSucc]
    ring

end OMA.P_mo_306904

/-- Complete proof of `OMA.S_mo_306904.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z _hz
  open OMA.P_mo_306904 OMA.S_mo_306904 in
  have hterm : ∀ b : Nat.Partition (∑ i, a i),
      |coefficient a b.parts| * z ^ b.parts.card =
        (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b),
          z ^ Nat.card (Cycles σ)) / (labelingFactor a : ℝ) := by
    intro b
    have hfilt : Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => mergedParts a σ = b.parts) =
        Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b) := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => Nat.Partition.ext h, fun h => congrArg Nat.Partition.parts h⟩
    have hnum : (∑ σ : Equiv.Perm (Fin m),
          if mergedParts a σ = b.parts then (-1 : ℝ) ^ (m - Nat.card (Cycles σ)) else 0) =
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b)).card : ℝ) *
          (-1 : ℝ) ^ (m - b.parts.card) := by
      rw [← Finset.sum_filter, hfilt]
      have hcongr : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b),
            (-1 : ℝ) ^ (m - Nat.card (Cycles σ))) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b),
            (-1 : ℝ) ^ (m - b.parts.card) := by
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rw [Finset.mem_filter] at hσ
        have hc : Nat.card (Cycles σ) = b.parts.card := by
          rw [← mergedParts_card a σ, ← hσ.2]
          rfl
        rw [hc]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [coefficient, hnum, abs_div, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow,
      abs_neg, abs_one, one_pow, mul_one, abs_of_nonneg (Nat.cast_nonneg _), div_mul_eq_mul_div]
    congr 1
    have hsum_z : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b),
          z ^ Nat.card (Cycles σ)) =
        ((Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b)).card : ℝ) *
          z ^ b.parts.card := by
      have hcongr : (∑ σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b),
            z ^ Nat.card (Cycles σ)) =
          ∑ _σ ∈ Finset.univ.filter (fun σ : Equiv.Perm (Fin m) => partOf ha σ = b),
            z ^ b.parts.card := by
        refine Finset.sum_congr rfl (fun σ hσ => ?_)
        rw [Finset.mem_filter] at hσ
        have hc : Nat.card (Cycles σ) = b.parts.card := by
          rw [← mergedParts_card a σ, ← hσ.2]
          rfl
        rw [hc]
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    exact hsum_z.symm
  simp_rw [hterm, ← Finset.sum_div]
  congr 1
  rw [Finset.sum_fiberwise Finset.univ (partOf ha) (fun σ => z ^ Nat.card (Cycles σ))]
  exact sum_z_pow_cycles m z
