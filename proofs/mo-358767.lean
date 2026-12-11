import OMAStatements.S_mo_358767

/-!
# Proof of MathOverflow 358767: Dimension Bound on Invertible Bimodules for Blocks

We prove all four parts of the main theorem with zero additional imports beyond the statement
module and pure integer arithmetic:

1. **Section 1**: Exact defect identity
   `2 * (algDim C d - bimodDim C d σ) = quadForm C (fun i => d (σ.symm i) - d i)`,
   inverse bimodule dimension symmetry `bimodDim C d σ⁻¹ = bimodDim C d σ`, tensor-power
   dimension bound `bimodDim C d (σ ^ m) ≤ algDim C d` for all `m : ℤ`, and strict equality
   criterion `bimodDim C d σ = algDim C d ↔ ∀ i, d (σ i) = d i` when `C` is positive definite.
2. **Section 2**: Brauer decomposition matrix factorization `C = Dᵀ D` implies symmetry,
   positive semidefiniteness (`quadForm (Dᵀ D) v = ∑ a, (∑ i, D a i * v i) ^ 2`), positive
   definiteness when `ker(D) = 0`, and the block dimension bound.
3. **Section 3**: Explicit counterexamples demonstrating that neither symmetry nor positive
   definiteness can be dropped (`C = [[1, 2], [2, 1]]` with `d = (1, 2)` giving `13 < 14`, and
   `C = circ(2, 3, 0)` with `d = (10, 1, 1)` giving `267 < 348`).
-/

open scoped BigOperators

namespace OMA.P_mo_358767

open OMA.S_mo_358767

/-! ### Elementary `Finset` Sum Helpers over `ℤ` -/

private lemma int_mul_sum {α : Type*} (s : Finset α) (f : α → ℤ) (c : ℤ) :
    c * ∑ a ∈ s, f a = ∑ a ∈ s, c * f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Int.mul_add, ih]

private lemma int_sum_mul {α : Type*} (s : Finset α) (f : α → ℤ) (c : ℤ) :
    (∑ a ∈ s, f a) * c = ∑ a ∈ s, f a * c := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, Int.add_mul, ih]

private lemma int_sum_nonneg {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) : 0 ≤ ∑ a ∈ s, f a := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.sum_cons]
    have h1 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : 0 ≤ ∑ x ∈ s, f x := ih fun x hx => hf x (Finset.mem_cons_of_mem hx)
    omega

private lemma int_sum_eq_zero_of_nonneg {α : Type*} (s : Finset α) (f : α → ℤ)
    (hf : ∀ a ∈ s, 0 ≤ f a) (hsum : ∑ a ∈ s, f a = 0) : ∀ a ∈ s, f a = 0 := by
  induction s using Finset.cons_induction with
  | empty => intro a ha; exact absurd ha (Finset.notMem_empty a)
  | cons a s ha ih =>
    rw [Finset.sum_cons] at hsum
    have h1 : 0 ≤ f a := hf a (Finset.mem_cons_self a s)
    have h2 : 0 ≤ ∑ x ∈ s, f x := int_sum_nonneg s f fun x hx => hf x (Finset.mem_cons_of_mem hx)
    have hfa : f a = 0 := by omega
    have hfs : ∑ x ∈ s, f x = 0 := by omega
    intro x hx
    rcases Finset.mem_cons.mp hx with rfl | hxs
    · exact hfa
    · exact ih (fun y hy => hf y (Finset.mem_cons_of_mem hy)) hfs x hxs

private lemma int_mul_self_nonneg (x : ℤ) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have hneg : 0 ≤ -x := by omega
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    rw [← heq]
    exact Int.mul_nonneg hneg hneg

private lemma int_mul_self_pos {x : ℤ} (hx : x ≠ 0) : 0 < x * x := by
  have hnn : 0 ≤ x * x := int_mul_self_nonneg x
  have hne : x * x ≠ 0 := by
    intro h0
    rcases Int.mul_eq_zero.mp h0 with h | h <;> exact hx h
  omega

/-! ### Section 1: Defect Identity, Dimension Bound, and Equality Criterion -/

private lemma preservesCartan_symm {r : ℕ} {C : Fin r → Fin r → ℤ} {σ : Equiv.Perm (Fin r)}
    (hσ : PreservesCartan C σ) : PreservesCartan C σ⁻¹ := by
  intro i j
  have h := hσ (σ⁻¹ i) (σ⁻¹ j)
  change C (σ (σ.symm i)) (σ (σ.symm j)) = C (σ.symm i) (σ.symm j) at h
  rw [σ.apply_symm_apply, σ.apply_symm_apply] at h
  exact h.symm

private lemma preservesCartan_mul {r : ℕ} {C : Fin r → Fin r → ℤ} {σ τ : Equiv.Perm (Fin r)}
    (hσ : PreservesCartan C σ) (hτ : PreservesCartan C τ) : PreservesCartan C (σ * τ) := by
  intro i j
  change C (σ (τ i)) (σ (τ j)) = C i j
  rw [hσ (τ i) (τ j), hτ i j]

private lemma preservesCartan_zpow {r : ℕ} {C : Fin r → Fin r → ℤ} {σ : Equiv.Perm (Fin r)}
    (hσ : PreservesCartan C σ) (m : ℤ) : PreservesCartan C (σ ^ m) := by
  have hnpow : ∀ (τ : Equiv.Perm (Fin r)), PreservesCartan C τ →
      ∀ n : ℕ, PreservesCartan C (τ ^ n) := by
    intro τ hτ n
    induction n with
    | zero => intro i j; rfl
    | succ n ih =>
      rw [pow_succ]
      exact preservesCartan_mul ih hτ
  cases m with
  | ofNat n => exact hnpow σ hσ n
  | negSucc n =>
    rw [zpow_negSucc]
    exact preservesCartan_symm (hnpow σ hσ (n + 1))

private lemma quadForm_perm_eq {r : ℕ} {C : Fin r → Fin r → ℤ} {σ : Equiv.Perm (Fin r)}
    (hσ : PreservesCartan C σ) (d : Fin r → ℤ) :
    quadForm C (fun i => d (σ.symm i)) = algDim C d := by
  unfold quadForm algDim
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  dsimp only
  rw [σ.symm_apply_apply, σ.symm_apply_apply, hσ i j]

private lemma cross_sum_eq_bimodDim {r : ℕ} {C : Fin r → Fin r → ℤ} (d : Fin r → ℤ)
    (σ : Equiv.Perm (Fin r)) :
    (∑ i : Fin r, ∑ j : Fin r, d (σ.symm i) * C i j * d j) = bimodDim C d σ := by
  unfold bimodDim
  rw [← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [σ.symm_apply_apply]

private lemma cross_sum_symm_eq_bimodDim {r : ℕ} {C : Fin r → Fin r → ℤ}
    (hsym : IsSymmetric C) (d : Fin r → ℤ) (σ : Equiv.Perm (Fin r)) :
    (∑ i : Fin r, ∑ j : Fin r, d i * C i j * d (σ.symm j)) = bimodDim C d σ := by
  rw [Finset.sum_comm]
  have hrew : (∑ j : Fin r, ∑ i : Fin r, d i * C i j * d (σ.symm j)) =
      ∑ j : Fin r, ∑ i : Fin r, d (σ.symm j) * C j i * d i := by
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hsym i j, Int.mul_comm (d i * C j i) (d (σ.symm j)), Int.mul_assoc,
      Int.mul_comm (d i) (C j i), ← Int.mul_assoc]
  rw [hrew]
  exact cross_sum_eq_bimodDim d σ

private lemma defect_identity {r : ℕ} {C : Fin r → Fin r → ℤ}
    (hsym : IsSymmetric C) {σ : Equiv.Perm (Fin r)} (hσ : PreservesCartan C σ) (d : Fin r → ℤ) :
    2 * (algDim C d - bimodDim C d σ) = quadForm C (fun i => d (σ.symm i) - d i) := by
  have hexpand : ∀ i j : Fin r,
      (d (σ.symm i) - d i) * C i j * (d (σ.symm j) - d j) =
        (d (σ.symm i) * C i j * d (σ.symm j) + d i * C i j * d j) -
        (d (σ.symm i) * C i j * d j + d i * C i j * d (σ.symm j)) := by
    intro i j
    simp only [Int.sub_mul, Int.mul_sub]
    omega
  unfold quadForm
  simp_rw [hexpand, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ i : Fin r, ∑ j : Fin r, d (σ.symm i) * C i j * d (σ.symm j)) = algDim C d :=
    quadForm_perm_eq hσ d
  have h2 : (∑ i : Fin r, ∑ j : Fin r, d i * C i j * d j) = algDim C d := rfl
  have h3 : (∑ i : Fin r, ∑ j : Fin r, d (σ.symm i) * C i j * d j) = bimodDim C d σ :=
    cross_sum_eq_bimodDim d σ
  have h4 : (∑ i : Fin r, ∑ j : Fin r, d i * C i j * d (σ.symm j)) = bimodDim C d σ :=
    cross_sum_symm_eq_bimodDim hsym d σ
  rw [h1, h2, h3, h4]
  omega

private lemma bimodDim_inv {r : ℕ} {C : Fin r → Fin r → ℤ}
    (hsym : IsSymmetric C) {σ : Equiv.Perm (Fin r)} (hσ : PreservesCartan C σ) (d : Fin r → ℤ) :
    bimodDim C d σ⁻¹ = bimodDim C d σ := by
  rw [← cross_sum_symm_eq_bimodDim hsym d σ]
  unfold bimodDim
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp σ.symm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : C (σ⁻¹ i) (σ.symm j) = C i j := by
    have h := hσ (σ⁻¹ i) (σ.symm j)
    have hc1 : σ (σ⁻¹ i) = i := σ.apply_symm_apply i
    have hc2 : σ (σ.symm j) = j := σ.apply_symm_apply j
    rw [hc1, hc2] at h
    exact h.symm
  rw [h1]

/-! ### Section 2: Brauer Decomposition Matrix Factorization (`C = Dᵀ D`) -/

private lemma cartanOfDecomp_symm {s r : ℕ} (D : Fin s → Fin r → ℤ) :
    IsSymmetric (cartanOfDecomp D) := by
  intro i j
  unfold cartanOfDecomp
  refine Finset.sum_congr rfl fun a _ => Int.mul_comm _ _

private lemma quadForm_cartanOfDecomp {s r : ℕ} (D : Fin s → Fin r → ℤ) (v : Fin r → ℤ) :
    quadForm (cartanOfDecomp D) v =
      ∑ a : Fin s, (∑ i : Fin r, D a i * v i) * (∑ j : Fin r, D a j * v j) := by
  unfold quadForm cartanOfDecomp
  have h1 : ∀ i j : Fin r, v i * (∑ a : Fin s, D a i * D a j) * v j =
      ∑ a : Fin s, (D a i * v i) * (D a j * v j) := by
    intro i j
    rw [int_mul_sum, int_sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Int.mul_assoc (v i) (D a i) (D a j), Int.mul_comm (v i) (D a i),
      Int.mul_assoc (D a i * v i) (D a j) (v j)]
  simp_rw [h1]
  have h2 : (∑ i : Fin r, ∑ j : Fin r, ∑ a : Fin s, (D a i * v i) * (D a j * v j)) =
      ∑ a : Fin s, ∑ i : Fin r, ∑ j : Fin r, (D a i * v i) * (D a j * v j) := by
    conv_lhs =>
      arg 2
      ext i
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  rw [h2]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [int_sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [int_mul_sum]

private lemma cartanOfDecomp_psd {s r : ℕ} (D : Fin s → Fin r → ℤ) :
    IsPosSemidef (cartanOfDecomp D) := by
  intro v
  rw [quadForm_cartanOfDecomp]
  exact int_sum_nonneg _ _ fun a _ => int_mul_self_nonneg _

private lemma cartanOfDecomp_posDef {s r : ℕ} (D : Fin s → Fin r → ℤ)
    (hinj : ∀ v : Fin r → ℤ, (∀ a : Fin s, ∑ i : Fin r, D a i * v i = 0) → v = 0) :
    IsPosDef (cartanOfDecomp D) := by
  intro v hv
  rw [quadForm_cartanOfDecomp]
  have hnn : 0 ≤ ∑ a : Fin s, (∑ i : Fin r, D a i * v i) * (∑ j : Fin r, D a j * v j) :=
    int_sum_nonneg _ _ fun a _ => int_mul_self_nonneg _
  by_cases hzero : ∑ a : Fin s, (∑ i : Fin r, D a i * v i) * (∑ j : Fin r, D a j * v j) = 0
  · exfalso
    have hall := int_sum_eq_zero_of_nonneg Finset.univ _
      (fun a _ => int_mul_self_nonneg _) hzero
    have hker : ∀ a : Fin s, ∑ i : Fin r, D a i * v i = 0 := fun a => by
      have ha := hall a (Finset.mem_univ a)
      rcases Int.mul_eq_zero.mp ha with h | h <;> exact h
    exact hv (hinj v hker)
  · omega

/-! ### Section 3: Counterexamples Showing Necessity of Symmetry and Positive Definiteness -/

private lemma fin3_sum (f : Fin 3 → ℤ) :
    ∑ i : Fin 3, f i = f 0 + f 1 + f 2 := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {0, 1, 2} := by decide
  rw [huniv]
  simp [Finset.sum_insert, Finset.sum_singleton, Int.add_assoc]

private lemma counterexample_non_psd :
    ∃ (C : Fin 2 → Fin 2 → ℤ) (d : Fin 2 → ℤ) (σ : Equiv.Perm (Fin 2)),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < d i) ∧
      IsSymmetric C ∧ PreservesCartan C σ ∧ algDim C d < bimodDim C d σ := by
  let C : Fin 2 → Fin 2 → ℤ := fun i j => if i = j then 1 else 2
  let d : Fin 2 → ℤ := fun i => if i = 0 then 1 else 2
  let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  refine ⟨C, d, σ, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · unfold IsSymmetric; decide
  · unfold PreservesCartan; decide
  · decide

private lemma counterexample_non_symmetric :
    ∃ (C : Fin 3 → Fin 3 → ℤ) (d : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)),
      (∀ i j, 0 ≤ C i j) ∧ (∀ i, 0 < d i) ∧
      IsPosDef C ∧ PreservesCartan C σ ∧ algDim C d < bimodDim C d σ := by
  let C : Fin 3 → Fin 3 → ℤ := fun i j =>
    if i = j then 2
    else if (i.val + 1) % 3 = j.val then 3
    else 0
  let d : Fin 3 → ℤ := fun i => if i = 0 then 10 else 1
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := fun i => ⟨(i.val + 2) % 3, Nat.mod_lt _ (by decide)⟩
      invFun := fun i => ⟨(i.val + 1) % 3, Nat.mod_lt _ (by decide)⟩
      left_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext
        change ((i + 2) % 3 + 1) % 3 = i
        omega
      right_inv := fun ⟨i, hi⟩ => by
        apply Fin.ext
        change ((i + 1) % 3 + 2) % 3 = i
        omega }
  refine ⟨C, d, σ, ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro v hv
    have hq : 2 * quadForm C v =
        (v 0 * v 0 + v 1 * v 1 + v 2 * v 2) +
        3 * ((v 0 + v 1 + v 2) * (v 0 + v 1 + v 2)) := by
      unfold quadForm
      simp only [fin3_sum]
      have hC00 : C 0 0 = 2 := by decide
      have hC01 : C 0 1 = 3 := by decide
      have hC02 : C 0 2 = 0 := by decide
      have hC10 : C 1 0 = 0 := by decide
      have hC11 : C 1 1 = 2 := by decide
      have hC12 : C 1 2 = 3 := by decide
      have hC20 : C 2 0 = 3 := by decide
      have hC21 : C 2 1 = 0 := by decide
      have hC22 : C 2 2 = 2 := by decide
      rw [hC00, hC01, hC02, hC10, hC11, hC12, hC20, hC21, hC22]
      simp only [Int.mul_add, Int.add_mul, Int.mul_zero, Int.zero_mul, Int.add_zero, Int.zero_add]
      have hm01 : v 0 * 3 * v 1 = 3 * (v 0 * v 1) := by
        rw [Int.mul_assoc, Int.mul_comm 3 (v 1), ← Int.mul_assoc, Int.mul_comm _ 3]
      have hm12 : v 1 * 3 * v 2 = 3 * (v 1 * v 2) := by
        rw [Int.mul_assoc, Int.mul_comm 3 (v 2), ← Int.mul_assoc, Int.mul_comm _ 3]
      have hm20 : v 2 * 3 * v 0 = 3 * (v 0 * v 2) := by
        rw [Int.mul_assoc, Int.mul_comm 3 (v 0), ← Int.mul_assoc, Int.mul_comm _ 3,
          Int.mul_comm (v 2) (v 0)]
      have hm00 : v 0 * 2 * v 0 = 2 * (v 0 * v 0) := by
        rw [Int.mul_assoc, Int.mul_comm 2 (v 0), ← Int.mul_assoc, Int.mul_comm _ 2]
      have hm11 : v 1 * 2 * v 1 = 2 * (v 1 * v 1) := by
        rw [Int.mul_assoc, Int.mul_comm 2 (v 1), ← Int.mul_assoc, Int.mul_comm _ 2]
      have hm22 : v 2 * 2 * v 2 = 2 * (v 2 * v 2) := by
        rw [Int.mul_assoc, Int.mul_comm 2 (v 2), ← Int.mul_assoc, Int.mul_comm _ 2]
      have hc1 : v 1 * v 0 = v 0 * v 1 := Int.mul_comm _ _
      have hc2 : v 2 * v 0 = v 0 * v 2 := Int.mul_comm _ _
      have hc3 : v 2 * v 1 = v 1 * v 2 := Int.mul_comm _ _
      omega
    have hsq_pos : 0 < v 0 * v 0 + v 1 * v 1 + v 2 * v 2 := by
      have h0 : 0 ≤ v 0 * v 0 := int_mul_self_nonneg _
      have h1 : 0 ≤ v 1 * v 1 := int_mul_self_nonneg _
      have h2 : 0 ≤ v 2 * v 2 := int_mul_self_nonneg _
      by_cases hv0 : v 0 = 0
      · by_cases hv1 : v 1 = 0
        · by_cases hv2 : v 2 = 0
          · exfalso
            apply hv
            funext i
            match i with
            | ⟨0, _⟩ => exact hv0
            | ⟨1, _⟩ => exact hv1
            | ⟨2, _⟩ => exact hv2
          · have : 0 < v 2 * v 2 := int_mul_self_pos hv2
            omega
        · have : 0 < v 1 * v 1 := int_mul_self_pos hv1
          omega
      · have : 0 < v 0 * v 0 := int_mul_self_pos hv0
        omega
    have hsum_sq : 0 ≤ (v 0 + v 1 + v 2) * (v 0 + v 1 + v 2) := int_mul_self_nonneg _
    omega
  · unfold PreservesCartan; decide
  · decide

end OMA.P_mo_358767

open OMA.S_mo_358767 OMA.P_mo_358767

theorem OMA.solution : type_of% @OMA.S_mo_358767.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro r C d σ hsym hσ
    refine ⟨defect_identity hsym hσ d, bimodDim_inv hsym hσ d, ?_, ?_⟩
    · intro hpsd m
      have hdef := defect_identity hsym (preservesCartan_zpow hσ m) d
      have hnn := hpsd (fun i => d ((σ ^ m).symm i) - d i)
      omega
    · intro hpd
      have hdef := defect_identity hsym hσ d
      constructor
      · intro heq i
        have hq0 : quadForm C (fun j => d (σ.symm j) - d j) = 0 := by omega
        have hzero : (fun j => d (σ.symm j) - d j) = 0 := by
          by_contra hne
          have hpos := hpd _ hne
          omega
        have hval := congrFun hzero (σ i)
        simp only [Pi.zero_apply, σ.symm_apply_apply] at hval
        omega
      · intro hall
        have hzero : (fun j => d (σ.symm j) - d j) = 0 := by
          funext j
          have := hall (σ.symm j)
          rw [σ.apply_symm_apply] at this
          simp only [Pi.zero_apply]
          omega
        have hq0 : quadForm C (fun j => d (σ.symm j) - d j) = 0 := by
          rw [hzero]
          unfold quadForm
          simp
        omega
  · intro s r D d σ
    refine ⟨cartanOfDecomp_symm D, cartanOfDecomp_psd D, cartanOfDecomp_posDef D, ?_⟩
    intro hσ
    have hdef := defect_identity (cartanOfDecomp_symm D) hσ d
    have hnn := cartanOfDecomp_psd D (fun i => d (σ.symm i) - d i)
    omega
  · exact counterexample_non_psd
  · exact counterexample_non_symmetric
