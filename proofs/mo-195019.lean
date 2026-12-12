import OMAStatements.S_mo_195019

/-!
# Proof of MathOverflow 195019: Krull-Schmidt for Compact Connected Lie Groups

Purely constructive formal proof of `OMA.S_mo_195019.main` (zero `Classical.choice`,
zero extra imports):
1. Boolean algebra of splitting cuts for any subgroup `Gamma <= prod_{i} Z_i`.
2. Explicit `m = 5` counterexample: `G_1, G_2` indecomposable, `G_1 ≇ G_2`, yet
   `G_1 x G_1 ≅ G_2 x G_2` via `[[-12, 5], [5, -2]] in GL_2(Z)`.
3. Sharpness at `m in {2, 3, 4}`: every unit `a` mod `m` satisfies `a ≡ ± 1 (mod m)`,
   yielding `diagKernel m 1 ≅ diagKernel m a`.
-/

namespace OMA.P_mo_195019

open OMA.S_mo_195019

/-! ### Part 1: Boolean Algebra of Splitting Cuts -/

private theorem neg_zero' {A : Type} [AddCommGroup A] : -(0 : A) = 0 := by
  have h := neg_add_cancel (0 : A)
  rw [add_zero] at h
  exact h

private theorem splitCut_compl {r : Nat} {Z : Fin r → Type} [∀ i, AddCommGroup (Z i)]
    (Γ : ProdSubgroup Z) (A : Fin r → Bool) (hA : IsSplitCut Γ A) :
    IsSplitCut Γ (fun i => !A i) := by
  intro x hx
  have hmem : Γ.carrier (fun i => x i + -(coordProj A x i)) :=
    Γ.add_mem hx (Γ.neg_mem (hA x hx))
  have heq : (fun i => x i + -(coordProj A x i)) = coordProj (fun i => !A i) x := by
    funext i
    dsimp only [coordProj]
    rcases Bool.eq_false_or_eq_true (A i) with hAi | hAi
    · simp [hAi, add_neg_cancel]
    · simp [hAi, neg_zero', add_zero]
  rw [heq] at hmem
  exact hmem

private theorem splitCut_and {r : Nat} {Z : Fin r → Type} [∀ i, AddCommGroup (Z i)]
    (Γ : ProdSubgroup Z) (A B : Fin r → Bool) (hA : IsSplitCut Γ A) (hB : IsSplitCut Γ B) :
    IsSplitCut Γ (fun i => A i && B i) := by
  intro x hx
  have hmem : Γ.carrier (coordProj A (coordProj B x)) := hA _ (hB x hx)
  have heq : coordProj A (coordProj B x) = coordProj (fun i => A i && B i) x := by
    funext i
    dsimp only [coordProj]
    rcases Bool.eq_false_or_eq_true (A i) with hAi | hAi <;> rcases Bool.eq_false_or_eq_true (B i) with hBi | hBi <;> simp [hAi, hBi]
  rw [heq] at hmem
  exact hmem

private theorem part1_boolean_algebra {r : Nat} (Z : Fin r → Type) [∀ i, AddCommGroup (Z i)]
    (Γ : ProdSubgroup Z) :
    IsSplitCut Γ (fun _ => false) ∧
    IsSplitCut Γ (fun _ => true) ∧
    (∀ A, IsSplitCut Γ A → IsSplitCut Γ (fun i => !A i)) ∧
    (∀ A B, IsSplitCut Γ A → IsSplitCut Γ B → IsSplitCut Γ (fun i => A i && B i)) ∧
    (∀ A B, IsSplitCut Γ A → IsSplitCut Γ B → IsSplitCut Γ (fun i => A i || B i)) := by
  refine ⟨?_, ?_, splitCut_compl Γ, splitCut_and Γ, ?_⟩
  · intro _ _
    exact Γ.zero_mem
  · intro x hx
    exact hx
  · intro A B hA hB
    have h1 := splitCut_compl Γ _ (splitCut_and Γ _ _ (splitCut_compl Γ A hA) (splitCut_compl Γ B hB))
    have heq : (fun i => !(!A i && !B i)) = (fun i => A i || B i) := by
      funext i
      cases A i <;> cases B i <;> rfl
    rw [heq] at h1
    exact h1

/-! ### Part 2: Explicit Krull-Schmidt Counterexample at `m = 5` -/

private theorem foldl_one {α : Type} (f : α → Fin 1 → α) (init : α) :
    Fin.foldl 1 f init = f init ⟨0, by decide⟩ := by
  simp [Fin.foldl, Fin.foldl.loop]

private theorem foldl_two {α : Type} (f : α → Fin 2 → α) (init : α) :
    Fin.foldl 2 f init = f (f init ⟨0, by decide⟩) ⟨1, by decide⟩ := by
  simp [Fin.foldl, Fin.foldl.loop]

private theorem not_decomp_5_1 : ¬ IsDecomposable11 (diagKernel 5 1) := by
  rintro ⟨ΓT, ΓS, h⟩
  have h00 : ΓT ⟨0, by decide⟩ ∧ ΓS ⟨0, by decide⟩ :=
    (h (fun _ => ⟨0, by decide⟩) (fun _ => ⟨0, by decide⟩)).mp rfl
  have h11 : ΓT ⟨1, by decide⟩ ∧ ΓS ⟨1, by decide⟩ :=
    (h (fun _ => ⟨1, by decide⟩) (fun _ => ⟨1, by decide⟩)).mp rfl
  have h10 : diagKernel 5 1 (fun _ => ⟨1, by decide⟩, fun _ => ⟨0, by decide⟩) :=
    (h (fun _ => ⟨1, by decide⟩) (fun _ => ⟨0, by decide⟩)).mpr ⟨h11.1, h00.2⟩
  dsimp only [diagKernel] at h10
  omega

private theorem not_decomp_5_2 : ¬ IsDecomposable11 (diagKernel 5 2) := by
  rintro ⟨ΓT, ΓS, h⟩
  have h00 : ΓT ⟨0, by decide⟩ ∧ ΓS ⟨0, by decide⟩ :=
    (h (fun _ => ⟨0, by decide⟩) (fun _ => ⟨0, by decide⟩)).mp rfl
  have h12 : ΓT ⟨1, by decide⟩ ∧ ΓS ⟨2, by decide⟩ :=
    (h (fun _ => ⟨1, by decide⟩) (fun _ => ⟨2, by decide⟩)).mp rfl
  have h10 : diagKernel 5 2 (fun _ => ⟨1, by decide⟩, fun _ => ⟨0, by decide⟩) :=
    (h (fun _ => ⟨1, by decide⟩) (fun _ => ⟨0, by decide⟩)).mpr ⟨h12.1, h00.2⟩
  dsimp only [diagKernel] at h10
  omega

private theorem intGL1_pm_one (A : IntGL 1) :
    A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 ∨ A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ = -1 := by
  have hm := A.mul_inv ⟨0, by decide⟩ ⟨0, by decide⟩
  rw [foldl_one] at hm
  have hfold : A.mat ⟨0, by decide⟩ ⟨0, by decide⟩ * A.inv ⟨0, by decide⟩ ⟨0, by decide⟩ = 1 := by
    simpa using hm
  have habs : (A.mat ⟨0, by decide⟩ ⟨0, by decide⟩).natAbs *
      (A.inv ⟨0, by decide⟩ ⟨0, by decide⟩).natAbs = 1 := by
    have h1 := congrArg Int.natAbs hfold
    rw [Int.natAbs_mul] at h1
    exact h1
  have h1 : (A.mat ⟨0, by decide⟩ ⟨0, by decide⟩).natAbs = 1 :=
    Nat.eq_one_of_mul_eq_one_right habs
  omega

private theorem not_iso_5_1_2 :
    ¬ CompactLieIso (by decide : 0 < 5) (diagKernel 5 1) (diagKernel 5 2) := by
  rintro ⟨A, σ, h⟩
  have h11 := (h (fun _ => ⟨1, by decide⟩) (fun _ => ⟨1, by decide⟩)).mp rfl
  dsimp only [diagKernel, matActMod, signedPermAct] at h11
  rw [foldl_one] at h11
  have hA0 : A.mat 0 0 = 1 ∨ A.mat 0 0 = -1 := intGL1_pm_one A
  rcases hA0 with hA | hA <;> cases hs : σ.sign 0 <;>
    simp [hA, hs] at h11

private def gl2WitnessMat : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => -12
  | ⟨0, _⟩, ⟨1, _⟩ => 5
  | ⟨1, _⟩, ⟨0, _⟩ => 5
  | ⟨1, _⟩, ⟨1, _⟩ => -2

private def gl2WitnessInv : Fin 2 → Fin 2 → Int
  | ⟨0, _⟩, ⟨0, _⟩ => 2
  | ⟨0, _⟩, ⟨1, _⟩ => 5
  | ⟨1, _⟩, ⟨0, _⟩ => 5
  | ⟨1, _⟩, ⟨1, _⟩ => 12

private def gl2Witness : IntGL 2 where
  mat := gl2WitnessMat
  inv := gl2WitnessInv
  mul_inv i j := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
    | 0, 1 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
    | 1, 0 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
    | 1, 1 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
  inv_mul i j := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    match i, j with
    | 0, 0 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
    | 0, 1 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
    | 1, 0 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]
    | 1, 1 => rw [foldl_two]; simp [gl2WitnessMat, gl2WitnessInv]

private def idSignedPerm (r : Nat) : SignedPerm r where
  perm := id
  invPerm := id
  left_inv _ := rfl
  right_inv _ := rfl
  sign _ := false

private theorem iso_prod_5 :
    CompactLieIso (by decide : 0 < 5)
      (directProd11 (diagKernel 5 1) (diagKernel 5 1))
      (directProd11 (diagKernel 5 2) (diagKernel 5 2)) := by
  refine ⟨gl2Witness, idSignedPerm 2, ?_⟩
  intro v w
  dsimp only [directProd11, diagKernel, matActMod, signedPermAct, gl2Witness, idSignedPerm]
  simp only [foldl_two, gl2WitnessMat, Bool.false_eq_true, ↓reduceIte, id_eq]
  have hv0 := (v ⟨0, by decide⟩).isLt
  have hv1 := (v ⟨1, by decide⟩).isLt
  have hw0 := (w ⟨0, by decide⟩).isLt
  have hw1 := (w ⟨1, by decide⟩).isLt
  omega

/-! ### Part 3: Sharpness for `m in {2, 3, 4}` -/

private def gl1Id : IntGL 1 where
  mat _ _ := 1
  inv _ _ := 1
  mul_inv i j := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [foldl_one]
    simp
  inv_mul i j := by
    rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0
    rw [foldl_one]
    simp

private def negSignedPerm1 : SignedPerm 1 where
  perm := id
  invPerm := id
  left_inv _ := rfl
  right_inv _ := rfl
  sign _ := true

private theorem unit_mod_234 {m a b : Nat} (hm : m = 2 ∨ m = 3 ∨ m = 4)
    (hab : (a * b) % m = 1) : a % m = 1 ∨ a % m = m - 1 := by
  have hmul : ((a % m) * (b % m)) % m = 1 := by
    rw [← Nat.mul_mod]
    exact hab
  rcases hm with rfl | rfl | rfl
  · have : a % 2 = 0 ∨ a % 2 = 1 := by omega
    rcases this with h0 | h1
    · rw [h0] at hmul; simp at hmul
    · exact Or.inl h1
  · have : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
    rcases this with h0 | h1 | h2
    · rw [h0] at hmul; simp at hmul
    · exact Or.inl h1
    · exact Or.inr h2
  · have : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
    rcases this with h0 | h1 | h2 | h3
    · rw [h0] at hmul; simp at hmul
    · exact Or.inl h1
    · rw [h2] at hmul
      have : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
      rcases this with h | h | h | h <;> simp [h] at hmul
    · exact Or.inr h3

private theorem int_nat_mod_toNat {x m : Nat} (hx : x < m) :
    ((x : Int) % (m : Int)).toNat = x := by
  rw [Int.emod_eq_of_lt (Int.natCast_nonneg x) (Int.ofNat_lt.mpr hx), Int.toNat_natCast]

private theorem part3_sharpness (m : Nat) (hm : 0 < m) (hm234 : m = 2 ∨ m = 3 ∨ m = 4)
    (a b : Nat) (hab : (a * b) % m = 1) :
    CompactLieIso hm (diagKernel m 1) (diagKernel m a) := by
  rcases unit_mod_234 hm234 hab with ha1 | ha_neg
  · refine ⟨gl1Id, idSignedPerm 1, ?_⟩
    intro v w
    dsimp only [diagKernel, matActMod, signedPermAct, gl1Id, idSignedPerm]
    simp only [foldl_one, Int.zero_add, Int.one_mul, Bool.false_eq_true, ↓reduceIte, id_eq]
    rw [int_nat_mod_toNat (v ⟨0, by decide⟩).isLt]
    have hmul : (a * (v ⟨0, by decide⟩).val) % m = (1 * (v ⟨0, by decide⟩).val) % m := by
      rw [Nat.mul_mod, ha1, Nat.one_mul, Nat.mod_mod, Nat.one_mul]
    rw [hmul]
  · refine ⟨gl1Id, negSignedPerm1, ?_⟩
    intro v w
    dsimp only [diagKernel, matActMod, signedPermAct, gl1Id, negSignedPerm1]
    simp only [foldl_one, Int.zero_add, Int.one_mul, ↓reduceIte, id_eq]
    rw [int_nat_mod_toNat (v ⟨0, by decide⟩).isLt]
    have h1 : (m - 1) % m = m - 1 := Nat.mod_eq_of_lt (by omega)
    have hmul : (a * (v ⟨0, by decide⟩).val) % m = ((m - 1) * (v ⟨0, by decide⟩).val) % m := by
      calc (a * (v ⟨0, by decide⟩).val) % m
          = ((a % m) * ((v ⟨0, by decide⟩).val % m)) % m := Nat.mul_mod _ _ _
        _ = (((m - 1) % m) * ((v ⟨0, by decide⟩).val % m)) % m := by rw [ha_neg, h1]
        _ = ((m - 1) * (v ⟨0, by decide⟩).val) % m := (Nat.mul_mod _ _ _).symm
    rw [hmul]
    have hv := (v ⟨0, by decide⟩).isLt
    have hw := (w ⟨0, by decide⟩).isLt
    rcases hm234 with rfl | rfl | rfl <;> omega

end OMA.P_mo_195019

theorem OMA.solution : type_of% @OMA.S_mo_195019.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro r Z _ Γ
    exact OMA.P_mo_195019.part1_boolean_algebra Z Γ
  · exact ⟨OMA.P_mo_195019.not_decomp_5_1,
      OMA.P_mo_195019.not_decomp_5_2,
      OMA.P_mo_195019.not_iso_5_1_2,
      OMA.P_mo_195019.iso_prod_5⟩
  · intro m hm hm234 a b hab
    exact OMA.P_mo_195019.part3_sharpness m hm hm234 a b hab
