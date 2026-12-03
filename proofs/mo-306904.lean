import OMAStatements.S_mo_306904
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `mo-306904`: Absolute power-sum coefficients of a monomial symmetric function

For every permutation `σ : Equiv.Perm (Fin m)`, the multiset `mergedParts a σ` has cardinality
equal to `Nat.card (Cycles σ)`, positive parts (since every `a i > 0` and each cycle is
nonempty), and sum equal to `∑ i, a i`, so it defines a partition in `Nat.Partition (∑ i, a i)`.
Consequently, every permutation contributing to `coefficient a b` carries the same sign
`(-1) ^ (m - b.card)`, so taking absolute values cancels all signs:
`|coefficient a b| = (∑ σ, if mergedParts a σ = b then 1 else 0) / labelingFactor a`.
Summing `|coefficient a b.parts| * z ^ b.parts.card` over all `b : Nat.Partition (∑ i, a i)`
and swapping the finite sums reduces the left-hand side to
`(∑ σ : Equiv.Perm (Fin m), z ^ Nat.card (Cycles σ)) / labelingFactor a`.
Finally, decomposing `Equiv.Perm (Fin (m + 1)) ≃ Fin (m + 1) × Equiv.Perm (Fin m)` via
`Equiv.Perm.decomposeFin` shows that `0 ↦ 0` adds one cycle while `0 ↦ q.succ` preserves the
number of cycles, yielding the rising-factorial identity
`∑ σ : Equiv.Perm (Fin m), z ^ Nat.card (Cycles σ) = ∏ i : Fin m, (z + i.val)`.
-/

open scoped Classical

private lemma pow_of_step {α : Type*} {f : Equiv.Perm α} {P : α → α → Prop}
    (hrefl : ∀ x, P x x) (htrans : ∀ x y z, P x y → P y z → P x z)
    (hstep : ∀ x, P x (f x)) (x : α) (n : ℕ) : P x ((f ^ n) x) := by
  induction n with
  | zero => exact hrefl x
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact htrans _ _ _ ih (hstep _)

private lemma sameCycle_of_step {α : Type*} {f : Equiv.Perm α} {P : α → α → Prop}
    (hrefl : ∀ x, P x x) (hsym : ∀ x y, P x y → P y x)
    (htrans : ∀ x y z, P x y → P y z → P x z)
    (hstep : ∀ x, P x (f x)) {x y : α} (h : f.SameCycle x y) : P x y := by
  obtain ⟨k, rfl⟩ := h
  cases k with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast]
    exact pow_of_step hrefl htrans hstep x n
  | negSucc n =>
    rw [zpow_negSucc, ← inv_pow]
    refine pow_of_step hrefl htrans (fun a => ?_) x (n + 1)
    have h1 := hstep (f⁻¹ a)
    have hinv : f (f⁻¹ a) = a := f.apply_symm_apply a
    rw [hinv] at h1
    exact hsym _ _ h1

private lemma card_cycles_decomposeFin_zero {m : ℕ} (e : Equiv.Perm (Fin m)) :
    Nat.card (OMA.S_mo_306904.Cycles (Equiv.Perm.decomposeFin.symm (0, e))) =
      Nat.card (OMA.S_mo_306904.Cycles e) + 1 := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (0, e)
  have hσ0 : σ 0 = 0 := Equiv.Perm.decomposeFin_symm_apply_zero 0 e
  have hσs : ∀ x : Fin m, σ x.succ = (e x).succ := fun x => by
    dsimp only [σ]
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_self, Equiv.refl_apply]
  let f₀ : Fin (m + 1) → Option (OMA.S_mo_306904.Cycles e) :=
    Fin.cases none fun x => some (Quotient.mk (Equiv.Perm.SameCycle.setoid e) x)
  have hf₀ : ∀ a b : Fin (m + 1), σ.SameCycle a b → f₀ a = f₀ b := by
    intro a b hab
    refine sameCycle_of_step (P := fun x y => f₀ x = f₀ y) (fun _ => rfl) (fun _ _ h => h.symm)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun u => ?_) hab
    refine Fin.cases ?_ (fun x => ?_) u
    · rw [hσ0]
    · rw [hσs x]
      dsimp only [f₀]
      rw [Fin.cases_succ, Fin.cases_succ]
      exact congrArg some (Quotient.sound (s := Equiv.Perm.SameCycle.setoid e) ⟨1, by rw [zpow_one]⟩)
  have hg₀ : ∀ x y : Fin m, e.SameCycle x y →
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.succ =
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y.succ := by
    intro x y hxy
    refine sameCycle_of_step
      (P := fun (a b : Fin m) =>
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a.succ =
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) b.succ)
      (fun _ => rfl) (fun _ _ h => h.symm)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun u => ?_) hxy
    exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) ⟨1, by rw [zpow_one, hσs u]⟩
  let eqv : OMA.S_mo_306904.Cycles σ ≃ Option (OMA.S_mo_306904.Cycles e) :=
    { toFun := Quotient.lift f₀ hf₀
      invFun := fun o =>
        match o with
        | none => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) 0
        | some c => Quotient.lift (fun x : Fin m => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.succ) hg₀ c
      left_inv := Quotient.ind fun a => by
        refine Fin.cases ?_ (fun x => ?_) a
        · rfl
        · rfl
      right_inv := fun o => by
        cases o with
        | none => rfl
        | some c =>
          induction c using Quotient.ind with
          | _ x => rfl }
  have : Fintype (OMA.S_mo_306904.Cycles e) := Fintype.ofFinite _
  rw [Nat.card_congr eqv, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_option]

private lemma card_cycles_decomposeFin_succ {m : ℕ} (q : Fin m) (e : Equiv.Perm (Fin m)) :
    Nat.card (OMA.S_mo_306904.Cycles (Equiv.Perm.decomposeFin.symm (q.succ, e))) =
      Nat.card (OMA.S_mo_306904.Cycles e) := by
  let σ : Equiv.Perm (Fin (m + 1)) := Equiv.Perm.decomposeFin.symm (q.succ, e)
  have hσ0 : σ 0 = q.succ := Equiv.Perm.decomposeFin_symm_apply_zero q.succ e
  have hσs_eq : ∀ x : Fin m, e x = q → σ x.succ = 0 := fun x hx => by
    dsimp only [σ]
    rw [Equiv.Perm.decomposeFin_symm_apply_succ, hx, Equiv.swap_apply_right]
  have hσs_ne : ∀ x : Fin m, e x ≠ q → σ x.succ = (e x).succ := fun x hx => by
    dsimp only [σ]
    rw [Equiv.Perm.decomposeFin_symm_apply_succ]
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _) (fun h => hx (Fin.succ_injective _ h))
  let f₁ : Fin (m + 1) → OMA.S_mo_306904.Cycles e :=
    Fin.cases (Quotient.mk (Equiv.Perm.SameCycle.setoid e) q)
      (fun x => Quotient.mk (Equiv.Perm.SameCycle.setoid e) x)
  have hf₁ : ∀ a b : Fin (m + 1), σ.SameCycle a b → f₁ a = f₁ b := by
    intro a b hab
    refine sameCycle_of_step (P := fun x y => f₁ x = f₁ y) (fun _ => rfl) (fun _ _ h => h.symm)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun u => ?_) hab
    refine Fin.cases ?_ (fun x => ?_) u
    · rw [hσ0]
      rfl
    · by_cases hx : e x = q
      · rw [hσs_eq x hx]
        dsimp only [f₁]
        rw [Fin.cases_succ, Fin.cases_zero, ← hx]
        exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid e) ⟨1, by rw [zpow_one]⟩
      · rw [hσs_ne x hx]
        dsimp only [f₁]
        rw [Fin.cases_succ, Fin.cases_succ]
        exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid e) ⟨1, by rw [zpow_one]⟩
  have hg₁ : ∀ x y : Fin m, e.SameCycle x y →
      Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.succ =
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) y.succ := by
    intro x y hxy
    refine sameCycle_of_step
      (P := fun (a b : Fin m) =>
        Quotient.mk (Equiv.Perm.SameCycle.setoid σ) a.succ =
          Quotient.mk (Equiv.Perm.SameCycle.setoid σ) b.succ)
      (fun _ => rfl) (fun _ _ h => h.symm)
      (fun _ _ _ h1 h2 => h1.trans h2) (fun u => ?_) hxy
    by_cases hu : e u = q
    · refine Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) ⟨(2 : ℕ), ?_⟩
      rw [zpow_natCast, sq, Equiv.Perm.mul_apply, hσs_eq u hu, hσ0, hu]
    · exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ) ⟨1, by rw [zpow_one, hσs_ne u hu]⟩
  let eqv : OMA.S_mo_306904.Cycles σ ≃ OMA.S_mo_306904.Cycles e :=
    { toFun := Quotient.lift f₁ hf₁
      invFun := Quotient.lift
        (fun x : Fin m => Quotient.mk (Equiv.Perm.SameCycle.setoid σ) x.succ) hg₁
      left_inv := Quotient.ind fun a => by
        refine Fin.cases ?_ (fun x => ?_) a
        · change Quotient.mk (Equiv.Perm.SameCycle.setoid σ) q.succ =
            Quotient.mk (Equiv.Perm.SameCycle.setoid σ) 0
          exact Quotient.sound (s := Equiv.Perm.SameCycle.setoid σ)
            (Equiv.Perm.SameCycle.symm ⟨1, by rw [zpow_one, hσ0]⟩)
        · rfl
      right_inv := Quotient.ind fun _ => rfl }
  exact Nat.card_congr eqv

private lemma sum_z_pow_card_cycles (m : ℕ) (z : ℝ) :
    (∑ σ : Equiv.Perm (Fin m), z ^ Nat.card (OMA.S_mo_306904.Cycles σ)) =
      ∏ i : Fin m, (z + (i.val : ℝ)) := by
  induction m with
  | zero =>
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin 0))]
    · have hempty : IsEmpty (OMA.S_mo_306904.Cycles (1 : Equiv.Perm (Fin 0))) :=
        ⟨Quotient.lift (fun x : Fin 0 => x.elim0) (fun x _ _ => x.elim0)⟩
      have : Fintype (OMA.S_mo_306904.Cycles (1 : Equiv.Perm (Fin 0))) := Fintype.ofFinite _
      rw [Nat.card_eq_fintype_card, Fintype.card_eq_zero, pow_zero]
      simp only [Finset.univ_eq_empty, Finset.prod_empty]
    · intro σ _ hσ
      exfalso
      apply hσ
      ext x
      exact x.elim0
    · intro h
      exact False.elim (h (Finset.mem_univ _))
  | succ m ih =>
    calc
      ∑ σ : Equiv.Perm (Fin (m + 1)), z ^ Nat.card (OMA.S_mo_306904.Cycles σ)
        = ∑ pe : Fin (m + 1) × Equiv.Perm (Fin m),
            z ^ Nat.card (OMA.S_mo_306904.Cycles (Equiv.Perm.decomposeFin.symm pe)) := by
          refine Fintype.sum_equiv Equiv.Perm.decomposeFin _ _ fun σ => ?_
          rw [Equiv.symm_apply_apply]
      _ = ∑ p : Fin (m + 1), ∑ e : Equiv.Perm (Fin m),
            z ^ Nat.card (OMA.S_mo_306904.Cycles (Equiv.Perm.decomposeFin.symm (p, e))) :=
          Fintype.sum_prod_type _
      _ = (∑ e : Equiv.Perm (Fin m),
            z ^ Nat.card (OMA.S_mo_306904.Cycles (Equiv.Perm.decomposeFin.symm (0, e)))) +
          ∑ q : Fin m, ∑ e : Equiv.Perm (Fin m),
            z ^ Nat.card (OMA.S_mo_306904.Cycles (Equiv.Perm.decomposeFin.symm (q.succ, e))) :=
          Fin.sum_univ_succ _
      _ = (∑ e : Equiv.Perm (Fin m), z ^ (Nat.card (OMA.S_mo_306904.Cycles e) + 1)) +
          ∑ _q : Fin m, ∑ e : Equiv.Perm (Fin m), z ^ Nat.card (OMA.S_mo_306904.Cycles e) := by
          congr 1
          · refine Finset.sum_congr rfl fun e _ => ?_
            rw [card_cycles_decomposeFin_zero]
          · refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun e _ => ?_
            rw [card_cycles_decomposeFin_succ]
      _ = z * (∑ e : Equiv.Perm (Fin m), z ^ Nat.card (OMA.S_mo_306904.Cycles e)) +
          (m : ℝ) * (∑ e : Equiv.Perm (Fin m), z ^ Nat.card (OMA.S_mo_306904.Cycles e)) := by
          congr 1
          · simp_rw [pow_succ', ← Finset.mul_sum]
          · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      _ = (∏ i : Fin m, (z + (i.val : ℝ))) * (z + (m : ℝ)) := by
          rw [ih]
          ring
      _ = ∏ i : Fin (m + 1), (z + (i.val : ℝ)) := by
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]

private lemma mergedParts_card {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (OMA.S_mo_306904.mergedParts a σ).card = Nat.card (OMA.S_mo_306904.Cycles σ) := by
  dsimp only [OMA.S_mo_306904.mergedParts]
  have hgen :
      ∀ (inst : Fintype (OMA.S_mo_306904.Cycles σ)) (f : OMA.S_mo_306904.Cycles σ → ℕ),
        ((@Finset.univ _ inst).val.map f).card = Nat.card (OMA.S_mo_306904.Cycles σ) := by
    intro inst f
    simp only [Multiset.card_map, Finset.card_val, Finset.card_univ]
    exact (@Nat.card_eq_fintype_card (OMA.S_mo_306904.Cycles σ) inst).symm
  exact hgen _ _

private lemma mergedParts_sum {m : ℕ} (a : Fin m → ℕ) (σ : Equiv.Perm (Fin m)) :
    (OMA.S_mo_306904.mergedParts a σ).sum = ∑ i : Fin m, a i := by
  dsimp only [OMA.S_mo_306904.mergedParts]
  have hgen :
      ∀ (inst : Fintype (OMA.S_mo_306904.Cycles σ))
        (d : ∀ (i : Fin m) (c : OMA.S_mo_306904.Cycles σ),
          Decidable (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c)),
        ((@Finset.univ _ inst).val.map fun c =>
          ∑ i : Fin m, @ite ℕ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c) (d i c) (a i) 0).sum =
          ∑ i : Fin m, a i := by
    intro inst d
    change ∑ c ∈ @Finset.univ _ inst,
        ∑ i : Fin m, @ite ℕ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c) (d i c) (a i) 0 = _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i)]
    · rw [if_pos rfl]
    · intro c _ hc
      rw [if_neg (Ne.symm hc)]
    · intro h
      exact False.elim (h (@Finset.mem_univ _ inst _))
  exact hgen _ _

private lemma mergedParts_pos {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin m)) {p : ℕ} (hp : p ∈ OMA.S_mo_306904.mergedParts a σ) : 0 < p := by
  dsimp only [OMA.S_mo_306904.mergedParts] at hp
  rw [Multiset.mem_map] at hp
  obtain ⟨c, _, rfl⟩ := hp
  obtain ⟨i₀, hi₀⟩ := Quotient.exists_rep c
  refine lt_of_lt_of_le (ha i₀) ?_
  have hgen :
      ∀ (d : ∀ i : Fin m, Decidable (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c)),
        a i₀ ≤ ∑ i : Fin m,
          @ite ℕ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c) (d i) (a i) 0 := by
    intro d
    have h0 : a i₀ = @ite ℕ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i₀ = c) (d i₀) (a i₀) 0 :=
      (if_pos hi₀).symm
    rw [h0]
    exact Finset.single_le_sum
      (f := fun i => @ite ℕ (Quotient.mk (Equiv.Perm.SameCycle.setoid σ) i = c) (d i) (a i) 0)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i₀)
  exact hgen _

private noncomputable def partOf {m : ℕ} (a : Fin m → ℕ) (ha : ∀ i, 0 < a i)
    (σ : Equiv.Perm (Fin m)) : Nat.Partition (∑ i, a i) where
  parts := OMA.S_mo_306904.mergedParts a σ
  parts_pos := fun hp => mergedParts_pos a ha σ hp
  parts_sum := mergedParts_sum a σ

private lemma abs_coefficient_eq {m : ℕ} (a : Fin m → ℕ) (b : Multiset ℕ) :
    |OMA.S_mo_306904.coefficient a b| =
      (∑ σ : Equiv.Perm (Fin m), if OMA.S_mo_306904.mergedParts a σ = b then (1 : ℝ) else 0) /
        (OMA.S_mo_306904.labelingFactor a : ℝ) := by
  dsimp only [OMA.S_mo_306904.coefficient]
  have hsum_eq :
      ∀ (d : ∀ σ : Equiv.Perm (Fin m), Decidable (OMA.S_mo_306904.mergedParts a σ = b)),
        (∑ σ : Equiv.Perm (Fin m),
          @ite ℝ (OMA.S_mo_306904.mergedParts a σ = b) (d σ)
            ((-1 : ℝ) ^ (m - Nat.card (OMA.S_mo_306904.Cycles σ))) 0) =
        (-1 : ℝ) ^ (m - b.card) *
          ∑ σ : Equiv.Perm (Fin m),
            if OMA.S_mo_306904.mergedParts a σ = b then (1 : ℝ) else 0 := by
    intro d
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases h : OMA.S_mo_306904.mergedParts a σ = b
    · rw [if_pos h, if_pos h, mul_one, ← mergedParts_card a σ, h]
    · rw [if_neg h, if_neg h, mul_zero]
  rw [hsum_eq, mul_div_assoc, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  refine abs_of_nonneg (div_nonneg ?_ (Nat.cast_nonneg _))
  refine Finset.sum_nonneg fun σ _ => ?_
  split_ifs <;> norm_num

theorem OMA.solution : type_of% @OMA.S_mo_306904.main := by
  intro m a ha z _hz
  calc
    ∑ b : Nat.Partition (∑ i, a i), |OMA.S_mo_306904.coefficient a b.parts| * z ^ b.parts.card
      = ∑ b : Nat.Partition (∑ i, a i),
          ((∑ σ : Equiv.Perm (Fin m),
              if OMA.S_mo_306904.mergedParts a σ = b.parts then (1 : ℝ) else 0) /
            (OMA.S_mo_306904.labelingFactor a : ℝ)) * z ^ b.parts.card := by
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [abs_coefficient_eq]
    _ = (∑ b : Nat.Partition (∑ i, a i),
          ∑ σ : Equiv.Perm (Fin m),
            if OMA.S_mo_306904.mergedParts a σ = b.parts then
              z ^ Nat.card (OMA.S_mo_306904.Cycles σ)
            else 0) / (OMA.S_mo_306904.labelingFactor a : ℝ) := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [div_mul_eq_mul_div]
        congr 1
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        by_cases h : OMA.S_mo_306904.mergedParts a σ = b.parts
        · rw [if_pos h, if_pos h, one_mul, ← mergedParts_card a σ, h]
        · rw [if_neg h, if_neg h, zero_mul]
    _ = (∑ σ : Equiv.Perm (Fin m),
          ∑ b : Nat.Partition (∑ i, a i),
            if OMA.S_mo_306904.mergedParts a σ = b.parts then
              z ^ Nat.card (OMA.S_mo_306904.Cycles σ)
            else 0) / (OMA.S_mo_306904.labelingFactor a : ℝ) := by
        rw [Finset.sum_comm]
    _ = (∑ σ : Equiv.Perm (Fin m), z ^ Nat.card (OMA.S_mo_306904.Cycles σ)) /
          (OMA.S_mo_306904.labelingFactor a : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.sum_eq_single (partOf a ha σ)]
        · exact if_pos rfl
        · intro b _ hb
          have hne : OMA.S_mo_306904.mergedParts a σ ≠ b.parts := fun h =>
            hb (Nat.Partition.ext h.symm)
          rw [if_neg hne]
        · intro h
          exact False.elim (h (Finset.mem_univ _))
    _ = (∏ i : Fin m, (z + (i.val : ℝ))) / (OMA.S_mo_306904.labelingFactor a : ℝ) := by
        rw [sum_z_pow_card_cycles]
