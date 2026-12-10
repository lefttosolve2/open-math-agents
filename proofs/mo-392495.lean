import OMAStatements.S_mo_392495

/-!
# Proof of MO 392495: Borel–Weil–Bott theorem and tensor product

Proves `OMA.S_mo_392495.main`:
- `V k n` is `(n + 1)`-dimensional and irreducible as an `sl_2`-module;
- `ceDiffRaw` squares to `0` on invariant cochains;
- Borel–Weil–Bott: `Module.finrank k (GrCohom k i n) = if n = 2 * i then 1 else 0`;
- `cupRaw` descends to a bilinear product `μ` on cohomology;
- For all `m > 0` and `n > 0`, `μ = 0` (by pure loop-rotation weight `w(i) = i(i+1)/2`);
- For `(m = 0, i = 0, n = 2 * j)` or `(n = 0, j = 0, m = 2 * i)`, `μ ≠ 0`.
-/

namespace OMA.P_mo_392495

open OMA.S_mo_392495

/-! ### Section 1: Finite `Sl2Gen` identities (checked by `decide`) -/

def bCoeff (a b c : Sl2Gen) : ℤ :=
  match a, b, c with
  | .e, .f, .h => 2
  | .f, .e, .h => -2
  | .h, .e, .e => 1
  | .e, .h, .e => -1
  | .h, .f, .f => -1
  | .f, .h, .f => 1
  | _, _, _ => 0

def sl2Wt (a : Sl2Gen) : ℤ :=
  match a with
  | .e => 2
  | .h => 0
  | .f => -2

/-- Double of the 2-body Casimir coefficient (all values in `ℤ` so `decide` works). -/
def cas2Int (a1 a2 b1 b2 : Sl2Gen) : ℤ :=
  sl2Coeff .h a1 b1 * sl2Coeff .h a2 b2 +
  2 * sl2Coeff .e a1 b1 * sl2Coeff .f a2 b2 +
  2 * sl2Coeff .f a1 b1 * sl2Coeff .e a2 b2

lemma sum_sl2Gen {M : Type*} [AddCommMonoid M] (f : Sl2Gen → M) :
    ∑ a : Sl2Gen, f a = f .e + f .h + f .f := by
  change ∑ a ∈ Finset.univ.map sl2GenEquivFin3.toEmbedding, f a = _
  rw [Finset.sum_map]
  simp [Fin.sum_univ_three, sl2GenEquivFin3, add_assoc]

lemma sl2Coeff_antisymm (a b c : Sl2Gen) : sl2Coeff a b c = -sl2Coeff b a c := by
  cases a <;> cases b <;> cases c <;> decide

lemma bCoeff_antisymm (a b c : Sl2Gen) : bCoeff a b c = -bCoeff b a c := by
  cases a <;> cases b <;> cases c <;> decide

lemma sl2Coeff_h (a c : Sl2Gen) : sl2Coeff .h a c = if a = c then sl2Wt a else 0 := by
  cases a <;> cases c <;> decide

lemma sl2Coeff_jacobi (a b c g : Sl2Gen) :
    ∑ d : Sl2Gen, (sl2Coeff a b d * sl2Coeff d c g +
      sl2Coeff b c d * sl2Coeff d a g +
      sl2Coeff c a d * sl2Coeff d b g) = 0 := by
  simp only [sum_sl2Gen]
  cases a <;> cases b <;> cases c <;> cases g <;> decide

lemma oneBody_id (a0 c : Sl2Gen) :
    ∑ u : Sl2Gen, ∑ v : Sl2Gen, bCoeff u v a0 * sl2Coeff u v c = if a0 = c then 4 else 0 := by
  simp only [sum_sl2Gen]
  cases a0 <;> cases c <;> decide

lemma cas1Int_id (a0 c : Sl2Gen) :
    ∑ d : Sl2Gen, (sl2Coeff .h a0 d * sl2Coeff .h d c +
      2 * sl2Coeff .e a0 d * sl2Coeff .f d c +
      2 * sl2Coeff .f a0 d * sl2Coeff .e d c) = if a0 = c then 8 else 0 := by
  simp only [sum_sl2Gen]
  cases a0 <;> cases c <;> decide

lemma cb_eq_cas2 (a1 a2 b1 b2 : Sl2Gen) :
    2 * ∑ u : Sl2Gen, bCoeff u b1 a1 * sl2Coeff u a2 b2 = cas2Int a1 a2 b1 b2 := by
  simp only [sum_sl2Gen, cas2Int]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

lemma cas2Int_symm (a1 a2 b1 b2 : Sl2Gen) :
    cas2Int a1 a2 b1 b2 = cas2Int a2 a1 b2 b1 := by
  simp only [cas2Int]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

lemma ca_eq_cas2_diff (a1 a2 b1 b2 : Sl2Gen) :
    2 * ∑ c : Sl2Gen, sl2Coeff a1 a2 c * bCoeff b1 b2 c =
      cas2Int a1 a2 b2 b1 - cas2Int a1 a2 b1 b2 := by
  simp only [sum_sl2Gen, cas2Int]
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> decide

/-! ### Section 2: Representation `V k n` and `symProd` -/

section RepV

variable {k : Type} [Field k]

lemma vAct_zero (n : ℕ) (X : Sl2Gen) : vAct k n X 0 = 0 := by
  cases X <;> ext j <;> simp [vAct]

lemma vAct_add (n : ℕ) (X : Sl2Gen) (u v : V k n) :
    vAct k n X (u + v) = vAct k n X u + vAct k n X v := by
  cases X <;> ext j <;> simp only [vAct, Pi.add_apply]
  · split_ifs <;> ring
  · ring
  · split_ifs <;> ring

lemma vAct_smul (n : ℕ) (X : Sl2Gen) (c : k) (u : V k n) :
    vAct k n X (c • u) = c • vAct k n X u := by
  cases X <;> ext j <;> simp only [vAct, Pi.smul_apply, smul_eq_mul]
  · split_ifs <;> ring
  · ring
  · split_ifs <;> ring

lemma vAct_sum {ι : Type*} (s : Finset ι) (n : ℕ) (X : Sl2Gen) (f : ι → V k n) :
    vAct k n X (∑ a ∈ s, f a) = ∑ a ∈ s, vAct k n X (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [vAct_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, vAct_add, ih, Finset.sum_insert ha]

lemma vAct_ef_eval (n : ℕ) (u : V k n) (j : Fin (n + 1)) :
    vAct k n .e (vAct k n .f u) j =
      ((j.1 + 1 : ℕ) : k) * ((n - j.1 : ℕ) : k) * u j := by
  simp only [vAct]
  by_cases h1 : j.1 + 1 < n + 1
  · have h3 : 0 < j.1 + 1 := Nat.succ_pos _
    rw [dif_pos h1, dif_pos h3]
    have heq : (⟨j.1 + 1 - 1, Nat.lt_trans (Nat.sub_lt h3 Nat.one_pos) h1⟩ : Fin (n + 1)) = j :=
      Fin.ext (by dsimp)
    rw [heq]
    have hsub : n + 1 - (j.1 + 1) = n - j.1 := by omega
    rw [hsub]; ring
  · rw [dif_neg h1]
    have hjn : n - j.1 = 0 := by omega
    rw [hjn]; simp

lemma vAct_fe_eval (n : ℕ) (u : V k n) (j : Fin (n + 1)) :
    vAct k n .f (vAct k n .e u) j =
      ((n + 1 - j.1 : ℕ) : k) * ((j.1 : ℕ) : k) * u j := by
  simp only [vAct]
  by_cases h2 : 0 < j.1
  · have h4 : j.1 - 1 + 1 < n + 1 := by omega
    rw [dif_pos h2, dif_pos h4]
    have heq : (⟨j.1 - 1 + 1, h4⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp; omega)
    rw [heq]
    have hadd : j.1 - 1 + 1 = j.1 := by omega
    rw [hadd]; ring
  · rw [dif_neg h2]
    have hj0 : j.1 = 0 := by omega
    rw [hj0]; simp

lemma vAct_bracket (n : ℕ) (X Y : Sl2Gen) (u : V k n) :
    vAct k n X (vAct k n Y u) - vAct k n Y (vAct k n X u) =
      ∑ Z : Sl2Gen, (sl2Coeff X Y Z : k) • vAct k n Z u := by
  rw [sum_sl2Gen]
  cases X <;> cases Y <;> ext j
  · simp [sl2Coeff]
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2Coeff, Int.cast_zero,
      Int.cast_neg, Int.cast_ofNat, zero_mul, add_zero, vAct]
    split_ifs
    · push_cast; ring
    · ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2Coeff, Int.cast_zero,
      Int.cast_one, zero_mul, zero_add, add_zero, one_mul]
    rw [vAct_ef_eval, vAct_fe_eval]
    simp only [vAct]
    have h1 : ((n - j.1 : ℕ) : k) = (n : k) - (j.1 : k) := by
      rw [Nat.cast_sub (by omega)]
    have h2 : ((n + 1 - j.1 : ℕ) : k) = (n : k) + 1 - (j.1 : k) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2]; push_cast; ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2Coeff, Int.cast_zero,
      Int.cast_ofNat, zero_mul, add_zero, vAct]
    split_ifs
    · push_cast; ring
    · ring
  · simp [sl2Coeff]
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2Coeff, Int.cast_zero,
      Int.cast_neg, Int.cast_ofNat, zero_mul, zero_add, vAct]
    split_ifs with h
    · push_cast
      rw [show ((j.1 - 1 : ℕ) : k) = (j.1 : k) - 1 by rw [Nat.cast_sub (by omega)]; simp]
      ring
    · ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2Coeff, Int.cast_zero,
      Int.cast_neg, Int.cast_one, zero_mul, zero_add, add_zero, neg_one_mul]
    rw [vAct_fe_eval, vAct_ef_eval]
    simp only [vAct]
    have h1 : ((n - j.1 : ℕ) : k) = (n : k) - (j.1 : k) := by
      rw [Nat.cast_sub (by omega)]
    have h2 : ((n + 1 - j.1 : ℕ) : k) = (n : k) + 1 - (j.1 : k) := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [h1, h2]; push_cast; ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sl2Coeff, Int.cast_zero,
      Int.cast_ofNat, zero_mul, zero_add, vAct]
    split_ifs with h
    · push_cast
      rw [show ((j.1 - 1 : ℕ) : k) = (j.1 : k) - 1 by rw [Nat.cast_sub (by omega)]; simp]
      ring
    · ring
  · simp [sl2Coeff]

lemma vCasimir_eq (n : ℕ) (u : V k n) :
    vAct k n .h (vAct k n .h u) +
      (2 : k) • vAct k n .e (vAct k n .f u) +
      (2 : k) • vAct k n .f (vAct k n .e u) =
        ((n * (n + 2) : ℕ) : k) • u := by
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [vAct_ef_eval, vAct_fe_eval]
  simp only [vAct]
  have h1 : ((n - j.1 : ℕ) : k) = (n : k) - (j.1 : k) := by
    rw [Nat.cast_sub (by omega)]
  have h2 : ((n + 1 - j.1 : ℕ) : k) = (n : k) + 1 - (j.1 : k) := by
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  rw [h1, h2]; push_cast; ring

lemma vAct_e_iter (n r : ℕ) (u : V k n) (j : Fin (n + 1)) :
    ((vAct k n .e)^[r] u) j =
      if h : j.1 + r < n + 1 then
        (((j.1 + r).factorial / j.1.factorial : ℕ) : k) * u ⟨j.1 + r, h⟩
      else 0 := by
  induction r generalizing j with
  | zero =>
    have hlt : j.1 + 0 < n + 1 := by omega
    rw [Function.iterate_zero_apply, dif_pos hlt]
    have heq : (⟨j.1 + 0, hlt⟩ : Fin (n + 1)) = j := Fin.ext (by dsimp)
    rw [heq]
    simp [Nat.div_self (Nat.factorial_pos _)]
  | succ r ih =>
    rw [Function.iterate_succ_apply']
    simp only [vAct]
    by_cases h1 : j.1 + 1 < n + 1
    · rw [dif_pos h1, ih ⟨j.1 + 1, h1⟩]
      by_cases h2 : j.1 + 1 + r < n + 1
      · have h3 : j.1 + (r + 1) < n + 1 := by omega
        rw [dif_pos h2, dif_pos h3]
        have heq : (⟨j.1 + 1 + r, h2⟩ : Fin (n + 1)) = ⟨j.1 + (r + 1), h3⟩ :=
          Fin.ext (by dsimp; omega)
        rw [heq, ← mul_assoc]
        congr 1
        have hdvd1 : (j.1 + 1).factorial ∣ (j.1 + 1 + r).factorial :=
          Nat.factorial_dvd_factorial (by omega)
        have hnat : (j.1 + 1) * ((j.1 + 1 + r).factorial / (j.1 + 1).factorial) =
            (j.1 + (r + 1)).factorial / j.1.factorial := by
          have hmul : j.1.factorial *
              ((j.1 + 1) * ((j.1 + 1 + r).factorial / (j.1 + 1).factorial)) =
              (j.1 + (r + 1)).factorial := by
            calc j.1.factorial * ((j.1 + 1) * ((j.1 + 1 + r).factorial / (j.1 + 1).factorial))
                = (j.1 + 1).factorial * ((j.1 + 1 + r).factorial / (j.1 + 1).factorial) := by
                  rw [Nat.factorial_succ]; ring
              _ = (j.1 + 1 + r).factorial := Nat.mul_div_cancel' hdvd1
              _ = (j.1 + (r + 1)).factorial := by congr 1; omega
          exact Nat.eq_div_of_mul_eq_right (Nat.factorial_ne_zero _) hmul
        change ((j.1 + 1 : ℕ) : k) * (((j.1 + 1 + r).factorial / (j.1 + 1).factorial : ℕ) : k) = _
        rw [← Nat.cast_mul, hnat]
      · have h3 : ¬ (j.1 + (r + 1) < n + 1) := by omega
        rw [dif_neg h2, dif_neg h3, mul_zero]
    · have h3 : ¬ (j.1 + (r + 1) < n + 1) := by omega
      rw [dif_neg h1, dif_neg h3]

lemma isSimpleSl2 [CharZero k] (n : ℕ) : IsSimpleSl2 k n := by
  classical
  intro S hS
  by_cases hbot : S = ⊥
  · exact Or.inl hbot
  · right
    have hex : ∃ u ∈ S, u ≠ 0 := by
      by_contra h
      push Not at h
      apply hbot
      ext u
      simp only [Submodule.mem_bot]
      exact ⟨h u, fun hu => hu ▸ S.zero_mem⟩
    rcases hex with ⟨u, huS, hu0⟩
    have hne : (Finset.univ.filter (fun j : Fin (n + 1) => u j ≠ 0)).Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      apply hu0
      ext j
      by_contra hj
      have : j ∈ Finset.univ.filter (fun j : Fin (n + 1) => u j ≠ 0) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      rw [hempty] at this
      exact Finset.notMem_empty _ this
    set j0 := (Finset.univ.filter (fun j : Fin (n + 1) => u j ≠ 0)).max' hne
    have hj0_mem : u j0 ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem _ hne)).2
    have hj0_max : ∀ j : Fin (n + 1), j0 < j → u j = 0 := by
      intro j hj
      by_contra hne'
      have hmem : j ∈ Finset.univ.filter (fun j : Fin (n + 1) => u j ≠ 0) := by simp [hne']
      exact not_lt_of_ge (Finset.le_max' _ _ hmem) hj
    have hiter_mem : ∀ r : ℕ, (vAct k n .e)^[r] u ∈ S := by
      intro r
      induction r with
      | zero => simpa using huS
      | succ r ih => rw [Function.iterate_succ_apply']; exact hS .e _ ih
    have he0 : (vAct k n .e)^[j0.1] u =
        (((j0.1.factorial : ℕ) : k) * u j0) • Pi.single (0 : Fin (n + 1)) (1 : k) := by
      ext j
      rw [vAct_e_iter]
      by_cases hj : j = 0
      · subst hj
        simp only [Fin.val_zero, zero_add]
        have hlt : j0.1 < n + 1 := j0.2
        rw [dif_pos hlt]
        have heq : (⟨j0.1, hlt⟩ : Fin (n + 1)) = j0 := Fin.ext rfl
        rw [heq]
        simp [Nat.factorial_zero]
      · simp only [Pi.smul_apply, Pi.single_eq_of_ne hj, smul_zero]
        by_cases hlt : j.1 + j0.1 < n + 1
        · rw [dif_pos hlt]
          have hgt : j0 < ⟨j.1 + j0.1, hlt⟩ := by
            show j0.1 < j.1 + j0.1
            have : 0 < j.1 := Nat.pos_of_ne_zero (fun h0 => hj (Fin.ext h0))
            omega
          rw [hj0_max _ hgt, mul_zero]
        · rw [dif_neg hlt]
    have hcoeff_ne : (((j0.1.factorial : ℕ) : k) * u j0) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)) hj0_mem
    have hsingle0 : Pi.single (0 : Fin (n + 1)) (1 : k) ∈ S := by
      have hm := hiter_mem j0.1
      rw [he0] at hm
      have := S.smul_mem (((j0.1.factorial : ℕ) : k) * u j0)⁻¹ hm
      rwa [inv_smul_smul₀ hcoeff_ne] at this
    have hsingle : ∀ j : Fin (n + 1), Pi.single j (1 : k) ∈ S := by
      intro ⟨jv, hjv⟩
      induction jv with
      | zero => exact hsingle0
      | succ m ih =>
        have hmS : Pi.single (⟨m, by omega⟩ : Fin (n + 1)) (1 : k) ∈ S := ih (by omega)
        have hfS := hS .f _ hmS
        have hfeq : vAct k n .f (Pi.single (⟨m, by omega⟩ : Fin (n + 1)) (1 : k)) =
            ((n - m : ℕ) : k) • Pi.single (⟨m + 1, hjv⟩ : Fin (n + 1)) (1 : k) := by
          ext t
          simp only [vAct, Pi.smul_apply, smul_eq_mul]
          by_cases ht : t = ⟨m + 1, hjv⟩
          · subst ht
            have hpos : 0 < m + 1 := Nat.succ_pos _
            rw [dif_pos hpos]
            have heq : (⟨m + 1 - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos) hjv⟩ :
                Fin (n + 1)) = ⟨m, by omega⟩ := Fin.ext (by dsimp)
            rw [heq, Pi.single_eq_same, Pi.single_eq_same]
            have : n + 1 - (m + 1) = n - m := by omega
            rw [this]
          · rw [Pi.single_eq_of_ne ht, mul_zero]
            split_ifs with hpos
            · have hne' : (⟨t.1 - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos) t.2⟩ :
                  Fin (n + 1)) ≠ ⟨m, by omega⟩ := by
                intro heq
                apply ht
                apply Fin.ext
                have hval : t.1 - 1 = m := congrArg Fin.val heq
                show t.1 = m + 1
                omega
              rw [Pi.single_eq_of_ne hne', mul_zero]
            · rfl
        rw [hfeq] at hfS
        have hnm : ((n - m : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have := S.smul_mem ((n - m : ℕ) : k)⁻¹ hfS
        rwa [inv_smul_smul₀ hnm] at this
    rw [eq_top_iff]
    intro v _
    have hv : v = ∑ j : Fin (n + 1), v j • Pi.single j (1 : k) := by
      ext t
      simp [Finset.sum_apply, Pi.single_apply]
    rw [hv]
    exact S.sum_mem (fun j _ => S.smul_mem (v j) (hsingle j))

lemma symProd_add_left (m n : ℕ) (u₁ u₂ : V k m) (v : V k n) :
    symProd k m n (u₁ + u₂) v = symProd k m n u₁ v + symProd k m n u₂ v := by
  ext c
  simp only [symProd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma symProd_add_right (m n : ℕ) (u : V k m) (v₁ v₂ : V k n) :
    symProd k m n u (v₁ + v₂) = symProd k m n u v₁ + symProd k m n u v₂ := by
  ext c
  simp only [symProd, Pi.add_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma symProd_smul_left (m n : ℕ) (r : k) (u : V k m) (v : V k n) :
    symProd k m n (r • u) v = r • symProd k m n u v := by
  ext c
  simp only [symProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma symProd_smul_right (m n : ℕ) (r : k) (u : V k m) (v : V k n) :
    symProd k m n u (r • v) = r • symProd k m n u v := by
  ext c
  simp only [symProd, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  split_ifs <;> ring

lemma symProd_zero_left (m n : ℕ) (v : V k n) : symProd k m n 0 v = 0 := by
  ext c; simp [symProd]

lemma symProd_zero_right (m n : ℕ) (u : V k m) : symProd k m n u 0 = 0 := by
  ext c; simp [symProd]

lemma symProd_equivariant (m n : ℕ) (X : Sl2Gen) (u : V k m) (v : V k n) :
    vAct k (m + n) X (symProd k m n u v) =
      symProd k m n (vAct k m X u) v + symProd k m n u (vAct k n X v) := by
  cases X
  · ext c
    simp only [vAct, symProd, Pi.add_apply]
    by_cases hc : c.1 + 1 < m + n + 1
    · rw [dif_pos hc, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hL : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          ((c.1 + 1 : ℕ) : k) * (if a.1 + b.1 = c.1 + 1 then u a * v b else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 + 1 then ((a.1 : ℕ) : k) * (u a * v b) else 0) +
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 + 1 then ((b.1 : ℕ) : k) * (u a * v b) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · rw [← h, Nat.cast_add]; ring
        · ring
      rw [hL]
      have h1 : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 + 1 then ((a.1 : ℕ) : k) * (u a * v b) else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          if a.1 + b.1 = c.1 then
            (if h : a.1 + 1 < m + 1 then ((a.1 + 1 : ℕ) : k) * u ⟨a.1 + 1, h⟩ else 0) * v b
          else 0 := by
        rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, ite_self, zero_add]
        have hlast : (if (Fin.last m).1 + b.1 = c.1 then
            (if h : (Fin.last m).1 + 1 < m + 1 then
              (((Fin.last m).1 + 1 : ℕ) : k) * u ⟨(Fin.last m).1 + 1, h⟩ else 0) * v b
          else 0) = 0 := by simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hlt : a.castSucc.1 + 1 < m + 1 := by simp [a.2]
        rw [dif_pos hlt]
        have heq : (⟨a.castSucc.1 + 1, hlt⟩ : Fin (m + 1)) = a.succ := Fin.ext (by simp)
        rw [heq]
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h : a.1 + 1 + b.1 = c.1 + 1
        · have h' : a.1 + b.1 = c.1 := by omega
          rw [if_pos h, if_pos h']; ring
        · have h' : a.1 + b.1 ≠ c.1 := by omega
          rw [if_neg h, if_neg h']
      have h2 : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 + 1 then ((b.1 : ℕ) : k) * (u a * v b) else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          if a.1 + b.1 = c.1 then
            u a * (if h : b.1 + 1 < n + 1 then ((b.1 + 1 : ℕ) : k) * v ⟨b.1 + 1, h⟩ else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
        simp only [Fin.val_zero, Nat.cast_zero, zero_mul, ite_self, zero_add]
        have hlast : (if a.1 + (Fin.last n).1 = c.1 then
            u a * (if h : (Fin.last n).1 + 1 < n + 1 then
              (((Fin.last n).1 + 1 : ℕ) : k) * v ⟨(Fin.last n).1 + 1, h⟩ else 0)
          else 0) = 0 := by simp
        rw [hlast, add_zero]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hlt : b.castSucc.1 + 1 < n + 1 := by simp [b.2]
        rw [dif_pos hlt]
        have heq : (⟨b.castSucc.1 + 1, hlt⟩ : Fin (n + 1)) = b.succ := Fin.ext (by simp)
        rw [heq]
        simp only [Fin.val_succ, Fin.val_castSucc]
        by_cases h : a.1 + (b.1 + 1) = c.1 + 1
        · have h' : a.1 + b.1 = c.1 := by omega
          rw [if_pos h, if_pos h']; ring
        · have h' : a.1 + b.1 ≠ c.1 := by omega
          rw [if_neg h, if_neg h']
      rw [h1, h2]
    · rw [dif_neg hc]
      have hcm : c.1 = m + n := by omega
      symm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h : a.1 + b.1 = c.1
      · have ham : ¬ (a.1 + 1 < m + 1) := by omega
        have hbn : ¬ (b.1 + 1 < n + 1) := by omega
        rw [if_pos h, if_pos h, dif_neg ham, dif_neg hbn]; ring
      · rw [if_neg h, if_neg h, add_zero]
  · ext c
    simp only [vAct, symProd, Pi.add_apply, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    split_ifs with h
    · have : (((m + n : ℕ) : ℤ) - 2 * (c.1 : ℤ) : k) =
          (((m : ℤ) - 2 * (a.1 : ℤ)) : k) + (((n : ℤ) - 2 * (b.1 : ℤ)) : k) := by
        push_cast
        rw [← h, Nat.cast_add]; ring
      rw [this]; ring
    · ring
  · ext c
    simp only [vAct, symProd, Pi.add_apply]
    by_cases hc : 0 < c.1
    · rw [dif_pos hc, Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      have hL : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          ((m + n + 1 - c.1 : ℕ) : k) * (if a.1 + b.1 = c.1 - 1 then u a * v b else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 - 1 then ((m - a.1 : ℕ) : k) * (u a * v b) else 0) +
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 - 1 then ((n - b.1 : ℕ) : k) * (u a * v b) else 0) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with h
        · have hnat : m + n + 1 - c.1 = (m - a.1) + (n - b.1) := by omega
          rw [hnat, Nat.cast_add]; ring
        · ring
      rw [hL]
      have h1 : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 - 1 then ((m - a.1 : ℕ) : k) * (u a * v b) else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          if a.1 + b.1 = c.1 then
            (if h : 0 < a.1 then
              ((m + 1 - a.1 : ℕ) : k) *
                u ⟨a.1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) a.2⟩
            else 0) * v b
          else 0 := by
        rw [Finset.sum_comm]; symm; rw [Finset.sum_comm]; symm
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : (if (Fin.last m).1 + b.1 = c.1 - 1 then
            ((m - (Fin.last m).1 : ℕ) : k) * (u (Fin.last m) * v b) else 0) = 0 := by simp
        have hzero : (if (0 : Fin (m + 1)).1 + b.1 = c.1 then
            (if h : 0 < (0 : Fin (m + 1)).1 then
              ((m + 1 - (0 : Fin (m + 1)).1 : ℕ) : k) *
                u ⟨(0 : Fin (m + 1)).1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) (0 : Fin (m +
                  1)).2⟩
            else 0) * v b
          else 0) = 0 := by simp
        rw [hlast, add_zero, hzero, zero_add]
        refine Finset.sum_congr rfl fun a _ => ?_
        have hpos : 0 < a.succ.1 := Nat.succ_pos _
        rw [dif_pos hpos]
        have heq : (⟨a.succ.1 - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos) a.succ.2⟩ :
            Fin (m + 1)) = a.castSucc := Fin.ext (by simp)
        rw [heq]
        simp only [Fin.val_castSucc, Fin.val_succ]
        have hsub : m + 1 - (a.1 + 1) = m - a.1 := by omega
        rw [hsub]
        by_cases h : a.1 + b.1 = c.1 - 1
        · have h' : a.1 + 1 + b.1 = c.1 := by omega
          rw [if_pos h, if_pos h']; ring
        · have h' : a.1 + 1 + b.1 ≠ c.1 := by omega
          rw [if_neg h, if_neg h']
      have h2 : ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          (if a.1 + b.1 = c.1 - 1 then ((n - b.1 : ℕ) : k) * (u a * v b) else 0) =
        ∑ a : Fin (m + 1), ∑ b : Fin (n + 1),
          if a.1 + b.1 = c.1 then
            u a * (if h : 0 < b.1 then
              ((n + 1 - b.1 : ℕ) : k) *
                v ⟨b.1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) b.2⟩
            else 0)
          else 0 := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Fin.sum_univ_castSucc, Fin.sum_univ_succ]
        have hlast : (if a.1 + (Fin.last n).1 = c.1 - 1 then
            ((n - (Fin.last n).1 : ℕ) : k) * (u a * v (Fin.last n)) else 0) = 0 := by simp
        have hzero : (if a.1 + (0 : Fin (n + 1)).1 = c.1 then
            u a * (if h : 0 < (0 : Fin (n + 1)).1 then
              ((n + 1 - (0 : Fin (n + 1)).1 : ℕ) : k) *
                v ⟨(0 : Fin (n + 1)).1 - 1, Nat.lt_trans (Nat.sub_lt h Nat.one_pos) (0 : Fin (n +
                  1)).2⟩
            else 0)
          else 0) = 0 := by simp
        rw [hlast, add_zero, hzero, zero_add]
        refine Finset.sum_congr rfl fun b _ => ?_
        have hpos : 0 < b.succ.1 := Nat.succ_pos _
        rw [dif_pos hpos]
        have heq : (⟨b.succ.1 - 1, Nat.lt_trans (Nat.sub_lt hpos Nat.one_pos) b.succ.2⟩ :
            Fin (n + 1)) = b.castSucc := Fin.ext (by simp)
        rw [heq]
        simp only [Fin.val_castSucc, Fin.val_succ]
        have hsub : n + 1 - (b.1 + 1) = n - b.1 := by omega
        rw [hsub]
        by_cases h : a.1 + b.1 = c.1 - 1
        · have h' : a.1 + (b.1 + 1) = c.1 := by omega
          rw [if_pos h, if_pos h']; ring
        · have h' : a.1 + (b.1 + 1) ≠ c.1 := by omega
          rw [if_neg h, if_neg h']
      rw [h1, h2]
    · rw [dif_neg hc]
      have hc0 : c.1 = 0 := by omega
      symm
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ => ?_
      by_cases h : a.1 + b.1 = c.1
      · have ha0 : ¬ (0 < a.1) := by omega
        have hb0 : ¬ (0 < b.1) := by omega
        rw [if_pos h, if_pos h, dif_neg ha0, dif_neg hb0]; ring
      · rw [if_neg h, if_neg h, add_zero]

lemma symProd_one_left (n : ℕ) (v : V k n) (c : Fin (0 + n + 1)) :
    symProd k 0 n (fun _ => 1) v c = v (Fin.cast (congrArg (· + 1) (Nat.zero_add n)) c) := by
  unfold symProd
  rw [Fin.sum_univ_one]
  simp only [Fin.val_zero, zero_add, one_mul]
  rw [Finset.sum_eq_single ⟨c.1, by omega⟩]
  · simp
    exact congrArg v (Fin.ext rfl)
  · intro b _ hb
    rw [if_neg]
    intro heq
    exact hb (Fin.ext heq)
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma symProd_one_right (m : ℕ) (u : V k m) (c : Fin (m + 0 + 1)) :
    symProd k m 0 u (fun _ => 1) c = u c := by
  unfold symProd
  rw [Finset.sum_eq_single c]
  · rw [Fin.sum_univ_one]; simp
  · intro a _ ha
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, add_zero, mul_one]
    rw [if_neg]
    intro heq
    exact ha (Fin.ext heq)
  · intro h; exact (h (Finset.mem_univ _)).elim

end RepV

/-! ### Section 3: Permutation-Averaged Operators -/

section PermAvg

variable {k : Type} [Field k]

/-- Helper: `sign σ` as a scalar in `k`. -/
abbrev signK {n : ℕ} (σ : Equiv.Perm (Fin n)) : k :=
  ((Equiv.Perm.sign σ : ℤ) : k)

lemma signK_mul {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    (signK (k := k) (σ * τ)) = signK σ * signK τ := by
  simp [signK, map_mul]

lemma signK_inv {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (signK (k := k) σ⁻¹) = signK σ := by
  simp [signK]

lemma signK_mul_self {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (signK (k := k) σ) * signK σ = 1 := by
  rw [← signK_mul]
  simp [signK]

/-- Auxiliary structural recursion for `shiftPerm`. -/
def shiftPermAux (m : ℕ) : (r : ℕ) → r < m + 1 → Equiv.Perm (Fin (m + 1))
  | 0, _ => 1
  | r + 1, hr => Equiv.swap ⟨r, by omega⟩ ⟨r + 1, hr⟩ * shiftPermAux m r (by omega)

/-- The permutation sending `0 ↦ p` and `t.succ ↦ p.succAbove t`. -/
def shiftPerm {m : ℕ} (p : Fin (m + 1)) : Equiv.Perm (Fin (m + 1)) :=
  shiftPermAux m p.1 p.2

lemma shiftPerm_zero {m : ℕ} (p : Fin (m + 1)) : shiftPerm p 0 = p := by
  rcases p with ⟨r, hr⟩
  induction r with
  | zero => rfl
  | succ r ih =>
    simp only [shiftPerm, shiftPermAux, Equiv.Perm.coe_mul, Function.comp_apply]
    have hprev : shiftPermAux m r (by omega) 0 = ⟨r, by omega⟩ := ih (by omega)
    rw [hprev]
    exact Equiv.swap_apply_left _ _

lemma shiftPerm_succ {m : ℕ} (p : Fin (m + 1)) (t : Fin m) :
    shiftPerm p t.succ = p.succAbove t := by
  rcases p with ⟨r, hr⟩
  induction r with
  | zero =>
    change (1 : Equiv.Perm (Fin (m + 1))) t.succ = (0 : Fin (m + 1)).succAbove t
    simp
  | succ r ih =>
    simp only [shiftPerm, shiftPermAux, Equiv.Perm.coe_mul, Function.comp_apply]
    have hprev : shiftPermAux m r (by omega) t.succ = (⟨r, by omega⟩ : Fin (m + 1)).succAbove t :=
      ih (by omega)
    rw [hprev]
    apply Fin.ext
    by_cases ht : t.1 < r
    · have h1 : (⟨r, by omega⟩ : Fin (m + 1)).succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def, ht])
      have h2 : (⟨r + 1, hr⟩ : Fin (m + 1)).succAbove t = t.castSucc :=
        Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)
      rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
      · intro h; have := congrArg Fin.val h; simp at this; omega
      · intro h; have := congrArg Fin.val h; simp at this; omega
    · by_cases hteq : t.1 = r
      · have h1 : (⟨r, by omega⟩ : Fin (m + 1)).succAbove t = ⟨r + 1, hr⟩ := by
          rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]
          exact Fin.ext (by simp [hteq])
        have h2 : (⟨r + 1, hr⟩ : Fin (m + 1)).succAbove t = ⟨r, by omega⟩ := by
          rw [Fin.succAbove_of_castSucc_lt _ _ (by simp [Fin.lt_def]; omega)]
          exact Fin.ext (by simp [hteq])
        rw [h1, h2, Equiv.swap_apply_right]
      · have h1 : (⟨r, by omega⟩ : Fin (m + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
        have h2 : (⟨r + 1, hr⟩ : Fin (m + 1)).succAbove t = t.succ :=
          Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)
        rw [h1, h2, Equiv.swap_apply_of_ne_of_ne]
        · intro h; have := congrArg Fin.val h; simp at this; omega
        · intro h; have := congrArg Fin.val h; simp at this; omega

lemma sign_shiftPerm {m : ℕ} (p : Fin (m + 1)) :
    (signK (k := k) (shiftPerm p)) = (-1 : k) ^ p.1 := by
  rcases p with ⟨r, hr⟩
  induction r with
  | zero =>
    change signK (k := k) (1 : Equiv.Perm (Fin (m + 1))) = (-1 : k) ^ 0
    simp [signK]
  | succ r ih =>
    simp only [shiftPerm, shiftPermAux, signK_mul]
    have hprev : signK (k := k) (shiftPermAux m r (by omega)) = (-1 : k) ^ r := ih (by omega)
    rw [hprev]
    have hne : (⟨r, by omega⟩ : Fin (m + 1)) ≠ ⟨r + 1, hr⟩ := by
      intro h; have := congrArg Fin.val h; dsimp at this; omega
    simp only [signK, Equiv.Perm.sign_swap hne, Units.val_neg, Units.val_one, Int.cast_neg,
      Int.cast_one]
    rw [pow_succ]; ring

/-- Lift `τ : Perm (Fin m)` to `Perm (Fin (m + 1))` fixing `0`. -/
def liftPerm0 {m : ℕ} (τ : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.Perm.decomposeFin.symm (0, τ)

lemma liftPerm0_zero {m : ℕ} (τ : Equiv.Perm (Fin m)) : liftPerm0 τ 0 = 0 :=
  Equiv.Perm.decomposeFin_symm_apply_zero 0 τ

lemma liftPerm0_succ {m : ℕ} (τ : Equiv.Perm (Fin m)) (t : Fin m) :
    liftPerm0 τ t.succ = (τ t).succ := by
  simp [liftPerm0, Equiv.Perm.decomposeFin_symm_apply_succ]

lemma sign_liftPerm0 {m : ℕ} (τ : Equiv.Perm (Fin m)) :
    (signK (k := k) (liftPerm0 τ)) = signK τ := by
  simp [liftPerm0, signK]

/-- Bijection `Fin (m + 1) × Perm (Fin m) ≃ Perm (Fin (m + 1))` preserving `succAbove` order
with exact sign `(-1)^p * sign τ`. -/
def insertZeroEquiv (m : ℕ) : Fin (m + 1) × Equiv.Perm (Fin m) ≃ Equiv.Perm (Fin (m + 1)) where
  toFun := fun ⟨p, τ⟩ => shiftPerm p * liftPerm0 τ
  invFun := fun σ => (σ 0, (Equiv.Perm.decomposeFin ((shiftPerm (σ 0))⁻¹ * σ)).2)
  left_inv := by
    intro ⟨p, τ⟩
    have h0 : (shiftPerm p * liftPerm0 τ) 0 = p := by
      simp [liftPerm0_zero, shiftPerm_zero]
    dsimp only
    refine Prod.ext h0 ?_
    rw [h0, inv_mul_cancel_left]
    simp [liftPerm0]
  right_inv := by
    intro σ
    set p := σ 0
    have hfix : ((shiftPerm p)⁻¹ * σ) 0 = 0 := by
      simp only [Equiv.Perm.coe_mul, Function.comp_apply]
      exact (Equiv.symm_apply_eq (shiftPerm p)).mpr (shiftPerm_zero p).symm
    have hdec : Equiv.Perm.decomposeFin ((shiftPerm p)⁻¹ * σ) =
        (0, (Equiv.Perm.decomposeFin ((shiftPerm p)⁻¹ * σ)).2) := by
      refine Prod.ext ?_ rfl
      simpa [Equiv.Perm.decomposeFin] using hfix
    change shiftPerm p * Equiv.Perm.decomposeFin.symm
      (0, (Equiv.Perm.decomposeFin ((shiftPerm p)⁻¹ * σ)).2) = σ
    rw [← hdec, Equiv.Perm.decomposeFin.symm_apply_apply, mul_inv_cancel_left]

lemma insertZeroEquiv_zero {m : ℕ} (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    insertZeroEquiv m (p, τ) 0 = p := by
  simp [insertZeroEquiv, liftPerm0_zero, shiftPerm_zero]

lemma insertZeroEquiv_succ {m : ℕ} (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) (t : Fin m) :
    insertZeroEquiv m (p, τ) t.succ = p.succAbove (τ t) := by
  simp [insertZeroEquiv, liftPerm0_succ, shiftPerm_succ]

lemma sign_insertZeroEquiv {m : ℕ} (p : Fin (m + 1)) (τ : Equiv.Perm (Fin m)) :
    (signK (k := k) (insertZeroEquiv m (p, τ))) = (-1 : k) ^ p.1 * signK τ := by
  simp [insertZeroEquiv, signK_mul, sign_shiftPerm, sign_liftPerm0]

/-- Permutation-averaged `argAct`. -/
def argActPerm {m n : ℕ} (X : Sl2Gen) (ω : RawCochain k (m + 1) n) : RawCochain k (m + 1) n :=
  fun x => ((m.factorial : ℕ) : k)⁻¹ •
    ∑ σ : Equiv.Perm (Fin (m + 1)),
      signK (k := k) σ •
        ∑ c : Sl2Gen, (sl2Coeff X (x (σ 0)).1 c : k) •
          ω (Fin.cons (c, (x (σ 0)).2) (fun t => x (σ t.succ)))

lemma argAct_eq_perm [CharZero k] {m n : ℕ} (X : Sl2Gen)
    (ω : RawCochain k (m + 1) n) (hω : IsAlternating ω) :
    argAct X ω = argActPerm X ω := by
  ext x j
  symm
  unfold argActPerm
  rw [← Equiv.sum_comp (insertZeroEquiv m), Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hinner : ∀ p : Fin (m + 1),
      ∑ τ : Equiv.Perm (Fin m),
        signK (k := k) (insertZeroEquiv m (p, τ)) *
          ∑ c : Sl2Gen, (sl2Coeff X (x (insertZeroEquiv m (p, τ) 0)).1 c : k) *
            ω (Fin.cons (c, (x (insertZeroEquiv m (p, τ) 0)).2)
              (fun t => x (insertZeroEquiv m (p, τ) t.succ))) j =
      ((m.factorial : ℕ) : k) *
        ∑ c : Sl2Gen, (sl2Coeff X (x p).1 c : k) *
          ω (Function.update x p (c, (x p).2)) j := by
    intro p
    have hterm : ∀ τ : Equiv.Perm (Fin m),
        signK (k := k) (insertZeroEquiv m (p, τ)) *
          ∑ c : Sl2Gen, (sl2Coeff X (x (insertZeroEquiv m (p, τ) 0)).1 c : k) *
            ω (Fin.cons (c, (x (insertZeroEquiv m (p, τ) 0)).2)
              (fun t => x (insertZeroEquiv m (p, τ) t.succ))) j =
        ∑ c : Sl2Gen, (sl2Coeff X (x p).1 c : k) *
          ω (Function.update x p (c, (x p).2)) j := by
      intro τ
      simp only [insertZeroEquiv_zero, insertZeroEquiv_succ, sign_insertZeroEquiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      set σ0 := insertZeroEquiv m (p, τ)
      have hcomp : Fin.cons (c, (x p).2) (fun t => x (p.succAbove (τ t))) =
          (Function.update x p (c, (x p).2)) ∘ σ0 := by
        funext t
        refine Fin.cases ?_ ?_ t
        · simp [σ0, insertZeroEquiv_zero]
        · intro s
          simp only [Fin.cons_succ, Function.comp_apply, σ0, insertZeroEquiv_succ]
          rw [Function.update_of_ne (Fin.succAbove_ne p (τ s))]
      rw [hcomp, hω.1 _ σ0]
      simp only [Pi.smul_apply, smul_eq_mul, σ0, sign_insertZeroEquiv]
      have hsq : ((-1 : k) ^ p.1 * signK τ) * ((-1 : k) ^ p.1 * signK τ) = 1 := by
        calc ((-1 : k) ^ p.1 * signK τ) * ((-1 : k) ^ p.1 * signK τ)
            = ((-1 : k) ^ p.1 * (-1 : k) ^ p.1) * (signK τ * signK τ) := by ring
          _ = ((-1 : k) * (-1 : k)) ^ p.1 * 1 := by rw [← mul_pow, signK_mul_self]
          _ = 1 := by norm_num
      calc (-1 : k) ^ p.1 * signK τ *
            ((sl2Coeff X (x p).1 c : k) * ((-1 : k) ^ p.1 * signK τ *
              ω (Function.update x p (c, (x p).2)) j))
          = (((-1 : k) ^ p.1 * signK τ) * ((-1 : k) ^ p.1 * signK τ)) *
              ((sl2Coeff X (x p).1 c : k) * ω (Function.update x p (c, (x p).2)) j) := by ring
        _ = (sl2Coeff X (x p).1 c : k) * ω (Function.update x p (c, (x p).2)) j := by
          rw [hsq, one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  have hfac : ((m.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [inv_mul_cancel_left₀ hfac]
  simp [argAct, Finset.sum_apply]

/-- Permutation-averaged `ceDiffRaw` for `i = m + 1`. -/
def ceDiffPerm {m n : ℕ} (ω : RawCochain k (m + 1) n) : RawCochain k (m + 2) n :=
  fun x => (-(2 * (m.factorial : k))⁻¹) •
    ∑ σ : Equiv.Perm (Fin (m + 2)),
      signK (k := k) σ •
        ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) •
          ω (Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
            (fun t : Fin m => x (σ t.succ.succ)))

lemma ceDiffRaw_eq_perm [CharZero k] {m n : ℕ}
    (ω : RawCochain k (m + 1) n) (hω : IsAlternating ω) :
    ceDiffRaw ω = ceDiffPerm ω := by
  ext x j
  symm
  unfold ceDiffPerm
  rw [← Equiv.sum_comp (insertZeroEquiv (m + 1)), Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hstep1 : ∀ p : Fin (m + 2),
      ∑ σ1 : Equiv.Perm (Fin (m + 1)),
        signK (k := k) (insertZeroEquiv (m + 1) (p, σ1)) *
          ∑ c : Sl2Gen,
            (sl2Coeff (x (insertZeroEquiv (m + 1) (p, σ1) 0)).1
              (x (insertZeroEquiv (m + 1) (p, σ1) 1)).1 c : k) *
            ω (Fin.cons (c, (x (insertZeroEquiv (m + 1) (p, σ1) 0)).2 +
                (x (insertZeroEquiv (m + 1) (p, σ1) 1)).2 + 1)
              (fun t : Fin m => x (insertZeroEquiv (m + 1) (p, σ1) t.succ.succ))) j =
      ((m.factorial : ℕ) : k) *
        ∑ q' : Fin (m + 1), (-1 : k) ^ (p.1 + q'.1) *
          ∑ c : Sl2Gen, (sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) *
            ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
              (fun t : Fin m => x (p.succAbove (q'.succAbove t)))) j := by
    intro p
    rw [← Equiv.sum_comp (insertZeroEquiv m), Fintype.sum_prod_type]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have hinner : ∀ τ : Equiv.Perm (Fin m),
        signK (k := k) (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ))) *
          ∑ c : Sl2Gen,
            (sl2Coeff (x (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 0)).1
              (x (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 1)).1 c : k) *
            ω (Fin.cons (c,
                (x (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 0)).2 +
                (x (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 1)).2 + 1)
              (fun t : Fin m =>
                x (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) t.succ.succ))) j =
        (-1 : k) ^ (p.1 + q'.1) *
          ∑ c : Sl2Gen, (sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) *
            ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
              (fun t : Fin m => x (p.succAbove (q'.succAbove t)))) j := by
      intro τ
      have h1 : insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 1 = p.succAbove q' := by
        change insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) (0 : Fin (m + 1)).succ = _
        rw [insertZeroEquiv_succ, insertZeroEquiv_zero]
      simp only [insertZeroEquiv_zero, h1, insertZeroEquiv_succ, sign_insertZeroEquiv,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      set τ0 : Equiv.Perm (Fin (m + 1)) := liftPerm0 τ
      have hcomp : Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
            (fun t : Fin m => x (p.succAbove (q'.succAbove (τ t)))) =
          (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
            (fun t : Fin m => x (p.succAbove (q'.succAbove t)))) ∘ τ0 := by
        funext t
        refine Fin.cases ?_ ?_ t
        · simp [τ0, liftPerm0_zero]
        · intro s
          simp [τ0, liftPerm0_succ]
      rw [hcomp, hω.1 _ τ0]
      simp only [Pi.smul_apply, smul_eq_mul, τ0, sign_liftPerm0]
      have hsq : signK (k := k) τ * signK τ = 1 := signK_mul_self τ
      rw [pow_add]
      calc (-1 : k) ^ p.1 * ((-1 : k) ^ q'.1 * signK τ) *
            ((sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) *
              (signK τ * ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
                (fun t => x (p.succAbove (q'.succAbove t)))) j))
          = (-1 : k) ^ p.1 * (-1 : k) ^ q'.1 * (signK τ * signK τ) *
              ((sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) *
                ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
                  (fun t => x (p.succAbove (q'.succAbove t)))) j) := by ring
        _ = (-1 : k) ^ p.1 * (-1 : k) ^ q'.1 *
              ((sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) *
                ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
                  (fun t => x (p.succAbove (q'.succAbove t)))) j) := by rw [hsq, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hstep1, ← Finset.mul_sum]
  set F : Fin (m + 2) → Fin (m + 1) → k := fun p q' =>
    (-1 : k) ^ (p.1 + q'.1) *
      ∑ c : Sl2Gen, (sl2Coeff (x p).1 (x (p.succAbove q')).1 c : k) *
        ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
          (fun t : Fin m => x (p.succAbove (q'.succAbove t)))) j
  have hsplit : ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), F p q' =
      2 * ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), if p.1 ≤ q'.1 then F p q' else 0 := by
    have hpart : ∀ p q', F p q' = (if p.1 ≤ q'.1 then F p q' else 0) +
        (if ¬ p.1 ≤ q'.1 then F p q' else 0) := by
      intro p q'; split_ifs <;> ring
    have hsplit1 : ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), F p q' =
        (∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), if p.1 ≤ q'.1 then F p q' else 0) +
        (∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), if ¬ p.1 ≤ q'.1 then F p q' else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q' _ => hpart p q'
    rw [hsplit1]
    suffices hlt : ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), (if ¬ p.1 ≤ q'.1 then F p q' else 0) =
        ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), (if p.1 ≤ q'.1 then F p q' else 0) by
      rw [hlt]; ring
    rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
    refine Finset.sum_bij (fun (pq : Fin (m + 2) × Fin (m + 1)) _ =>
      if h : pq.2.1 < pq.1.1 then
        (pq.2.castSucc, ⟨pq.1.1 - 1, by omega⟩)
      else (⟨pq.2.1 + 1, by omega⟩, ⟨pq.1.1, by omega⟩)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro ⟨p1, q1⟩ _ ⟨p2, q2⟩ _ heq
      dsimp only at heq
      split_ifs at heq with h1 h2
      · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at heq
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
      · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at heq; omega
      · simp only [Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at heq; omega
      · simp only [Prod.mk.injEq, Fin.ext_iff] at heq
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega))
    · intro ⟨p, q'⟩ _
      by_cases h : p.1 ≤ q'.1
      · refine ⟨(q'.succ, ⟨p.1, by omega⟩), Finset.mem_univ _, ?_⟩
        have hlt' : p.1 < q'.succ.1 := by simp; omega
        dsimp only
        rw [dif_pos hlt']
        exact Prod.ext (Fin.ext (by simp)) (Fin.ext (by simp))
      · refine ⟨(⟨q'.1, by omega⟩, ⟨p.1 - 1, by omega⟩), Finset.mem_univ _, ?_⟩
        have hlt' : ¬ (p.1 - 1 < q'.1) := by omega
        dsimp only
        rw [dif_neg hlt']
        exact Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp))
    · intro ⟨p, q'⟩ _
      dsimp only
      by_cases h : q'.1 < p.1
      · rw [dif_pos h, if_pos (by omega), if_pos (by simp; omega)]
        dsimp only [F]
        have hp_succ : p.succAbove q' = q'.castSucc :=
          Fin.succAbove_of_castSucc_lt p q' (Fin.lt_def.mpr (by dsimp; exact h))
        have hq_succ : q'.castSucc.succAbove ⟨p.1 - 1, by omega⟩ = p := by
          rw [Fin.succAbove_of_le_castSucc]
          · apply Fin.ext; dsimp; omega
          · exact Fin.le_def.mpr (by dsimp; omega)
        have hcomp2 : (fun t : Fin m => x (p.succAbove (q'.succAbove t))) =
            (fun t : Fin m =>
              x (q'.castSucc.succAbove ((⟨p.1 - 1, by omega⟩ : Fin (m + 1)).succAbove t))) := by
          funext t
          congr 1
          apply Fin.ext
          simp only [Fin.succAbove]
          split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
        rw [hp_succ, hq_succ, hcomp2]
        have hsgn : (-1 : k) ^ (p.1 + q'.1) = -((-1 : k) ^ (q'.1 + (p.1 - 1))) := by
          have : p.1 + q'.1 = (q'.1 + (p.1 - 1)) + 1 := by omega
          rw [this, pow_succ]; ring
        rw [hsgn, neg_mul, Fin.val_castSucc, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sl2Coeff_antisymm (x p).1 (x q'.castSucc).1 c, add_comm (x p).2 (x q'.castSucc).2]
        push_cast; ring
      · rw [dif_neg h, if_neg (by omega), if_neg (by dsimp; omega)]
  rw [hsplit]
  have hfac : ((m.factorial : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  have h2fac : (2 * (m.factorial : k)) ≠ 0 := mul_ne_zero h2 hfac
  calc -(2 * (m.factorial : k))⁻¹ *
        ((m.factorial : k) *
          (2 * ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), if p.1 ≤ q'.1 then F p q' else 0))
      = -((2 * (m.factorial : k))⁻¹ * (2 * (m.factorial : k))) *
          ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), if p.1 ≤ q'.1 then F p q' else 0 := by ring
    _ = -∑ p : Fin (m + 2), ∑ q' : Fin (m + 1), if p.1 ≤ q'.1 then F p q' else 0 := by
        rw [inv_mul_cancel₀ h2fac, neg_one_mul]
    _ = ceDiffRaw ω x j := by
        simp only [ceDiffRaw, Finset.sum_apply, F]
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun q' _ => ?_
        split_ifs
        · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, pow_succ]
          ring
        · simp

end PermAvg

/-! ### Section 4: Cochain Complex Structure, `ceDiffStar`, `d ∘ d = 0`, `cupRaw` & Leibniz -/

section Complex

variable {k : Type} [Field k]

lemma isAlternating_of_permAvg [CharZero k] {L n : ℕ} (c : k)
    (G : (Fin L → LoopGen) → V k n) :
    IsAlternating (fun x => c • ∑ σ : Equiv.Perm (Fin L), signK (k := k) σ • G (x ∘ σ)) := by
  constructor
  · intro x τ
    dsimp only
    rw [smul_comm]
    congr 1
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.mulLeft τ⁻¹)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    change signK (k := k) (τ⁻¹ * σ) • G (x ∘ τ ∘ ⇑(τ⁻¹ * σ)) = _
    have hcomp : x ∘ τ ∘ ⇑(τ⁻¹ * σ) = x ∘ σ := by
      funext t
      simp [Function.comp_apply]
    rw [hcomp, signK_mul, signK_inv, smul_smul]
  · intro x a b hab hxa
    set S : V k n := ∑ σ : Equiv.Perm (Fin L), signK (k := k) σ • G (x ∘ σ)
    have hneg : S = -S := by
      change ∑ σ : Equiv.Perm (Fin L), signK (k := k) σ • G (x ∘ σ) = -S
      rw [← Equiv.sum_comp (Equiv.mulLeft (Equiv.swap a b))]
      rw [show -S = ∑ σ : Equiv.Perm (Fin L), -(signK (k := k) σ • G (x ∘ σ)) by
        simp [S, Finset.sum_neg_distrib]]
      refine Finset.sum_congr rfl fun σ _ => ?_
      change signK (k := k) (Equiv.swap a b * σ) • G (x ∘ ⇑(Equiv.swap a b * σ)) = _
      have hcomp : x ∘ ⇑(Equiv.swap a b * σ) = x ∘ σ := by
        funext t
        simp only [Function.comp_apply, Equiv.Perm.coe_mul]
        by_cases h1 : σ t = a
        · rw [h1, Equiv.swap_apply_left, hxa]
        · by_cases h2 : σ t = b
          · rw [h2, Equiv.swap_apply_right, ← hxa]
          · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [hcomp, signK_mul]
      simp [signK, Equiv.Perm.sign_swap hab]
    have hS0 : S = 0 := by
      ext j
      have h0 : S j = -S j := congrFun hneg j
      have h2 : (2 : k) * S j = 0 := by
        calc (2 : k) * S j = S j + S j := by ring
          _ = S j + -S j := by conv_lhs => arg 2; rw [h0]
          _ = 0 := add_neg_cancel _
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    simp [S, hS0]

lemma IsAlternating.zero {i n : ℕ} : IsAlternating (0 : RawCochain k i n) := by
  refine ⟨fun _ _ => by simp, fun _ _ _ _ _ => rfl⟩

lemma IsAlternating.add {i n : ℕ} {ω₁ ω₂ : RawCochain k i n}
    (h₁ : IsAlternating ω₁) (h₂ : IsAlternating ω₂) : IsAlternating (ω₁ + ω₂) := by
  refine ⟨fun x σ => ?_, fun x a b hab h => ?_⟩
  · simp [Pi.add_apply, h₁.1, h₂.1, smul_add]
  · simp [Pi.add_apply, h₁.2 x a b hab h, h₂.2 x a b hab h]

lemma IsAlternating.smul {i n : ℕ} (c : k) {ω : RawCochain k i n} (h : IsAlternating ω) :
    IsAlternating (c • ω) := by
  refine ⟨fun x σ => ?_, fun x a b hab hx => ?_⟩
  · simp only [Pi.smul_apply, h.1]; rw [smul_comm]
  · simp [Pi.smul_apply, h.2 x a b hab hx]

lemma IsAlternating.cons_swap {m n : ℕ} {ω : RawCochain k (m + 2) n} (hω : IsAlternating ω)
    (a b : LoopGen) (z : Fin m → LoopGen) :
    ω (Fin.cons a (Fin.cons b z)) = -ω (Fin.cons b (Fin.cons a z)) := by
  have hcomp : Fin.cons a (Fin.cons b z) =
      (Fin.cons b (Fin.cons a z)) ∘ ⇑(Equiv.swap (0 : Fin (m + 2)) 1) := by
    funext t
    refine Fin.cases ?_ (fun s => Fin.cases ?_ ?_ s) t
    · simp
    · simp
    · intro u
      simp only [Fin.cons_succ, Function.comp_apply]
      rw [Equiv.swap_apply_of_ne_of_ne
        (by intro h; have := congrArg Fin.val h; simp at this)
        (by intro h; have := congrArg Fin.val h; simp at this)]
      rfl
  rw [hcomp, hω.1]
  have hne : (0 : Fin (m + 2)) ≠ 1 := by
    intro h; have := congrArg Fin.val h; simp at this
  simp [Equiv.Perm.sign_swap hne]

lemma IsAlternating.perm_cons_tail {m n : ℕ} {ω : RawCochain k (m + 1) n} (hω : IsAlternating ω)
    (a : LoopGen) (z : Fin m → LoopGen) (τ : Equiv.Perm (Fin m)) :
    ω (Fin.cons a (z ∘ τ)) = signK (k := k) τ • ω (Fin.cons a z) := by
  have hcomp : Fin.cons a (z ∘ τ) = (Fin.cons a z) ∘ ⇑(liftPerm0 τ) := by
    funext t
    refine Fin.cases ?_ ?_ t
    · simp [liftPerm0_zero]
    · intro s; simp [liftPerm0_succ]
  rw [hcomp, hω.1]
  change signK (k := k) (liftPerm0 τ) • _ = _
  rw [sign_liftPerm0]

lemma IsAlternating.perm_cons2_tail {m n : ℕ} {ω : RawCochain k (m + 2) n} (hω : IsAlternating ω)
    (a b : LoopGen) (z : Fin m → LoopGen) (τ : Equiv.Perm (Fin m)) :
    ω (Fin.cons a (Fin.cons b (z ∘ τ))) = signK (k := k) τ • ω (Fin.cons a (Fin.cons b z)) := by
  have hcomp : Fin.cons a (Fin.cons b (z ∘ τ)) =
      (Fin.cons a (Fin.cons b z)) ∘ ⇑(liftPerm0 (liftPerm0 τ)) := by
    funext t
    refine Fin.cases ?_ (fun s => Fin.cases ?_ ?_ s) t
    · simp [liftPerm0_zero]
    · have h1 : liftPerm0 (liftPerm0 τ) (1 : Fin (m + 2)) = 1 := by
        change liftPerm0 (liftPerm0 τ) (0 : Fin (m + 1)).succ = (0 : Fin (m + 1)).succ
        rw [liftPerm0_succ, liftPerm0_zero]
      simp [h1]
    · intro u; simp [liftPerm0_succ]
  rw [hcomp, hω.1]
  change signK (k := k) (liftPerm0 (liftPerm0 τ)) • _ = _
  rw [sign_liftPerm0, sign_liftPerm0]

lemma IsContinuous.zero {i n : ℕ} : IsContinuous (0 : RawCochain k i n) :=
  ⟨0, fun _ _ => rfl⟩

lemma IsContinuous.add {i n : ℕ} {ω₁ ω₂ : RawCochain k i n}
    (h₁ : IsContinuous ω₁) (h₂ : IsContinuous ω₂) : IsContinuous (ω₁ + ω₂) := by
  rcases h₁ with ⟨N₁, hN₁⟩
  rcases h₂ with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun x ⟨p, hp⟩ => ?_⟩
  simp [Pi.add_apply, hN₁ x ⟨p, le_trans (le_max_left _ _) hp⟩,
    hN₂ x ⟨p, le_trans (le_max_right _ _) hp⟩]

lemma IsContinuous.smul {i n : ℕ} (c : k) {ω : RawCochain k i n}
    (h : IsContinuous ω) : IsContinuous (c • ω) := by
  rcases h with ⟨N, hN⟩
  exact ⟨N, fun x hx => by simp [Pi.smul_apply, hN x hx]⟩

lemma argAct_zero {i n : ℕ} (X : Sl2Gen) : argAct X (0 : RawCochain k i n) = 0 := by
  ext x j; simp [argAct]

lemma argAct_add {i n : ℕ} (X : Sl2Gen) (ω₁ ω₂ : RawCochain k i n) :
    argAct X (ω₁ + ω₂) = argAct X ω₁ + argAct X ω₂ := by
  ext x j
  simp only [argAct, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma argAct_smul {i n : ℕ} (X : Sl2Gen) (r : k) (ω : RawCochain k i n) :
    argAct X (r • ω) = r • argAct X ω := by
  ext x j
  simp only [argAct, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  refine Finset.sum_congr rfl fun c _ => by ring

lemma IsSl2Invariant.zero {i n : ℕ} : IsSl2Invariant (0 : RawCochain k i n) := by
  intro X x; simp [vAct_zero, argAct_zero]

lemma IsSl2Invariant.add {i n : ℕ} {ω₁ ω₂ : RawCochain k i n}
    (h₁ : IsSl2Invariant ω₁) (h₂ : IsSl2Invariant ω₂) : IsSl2Invariant (ω₁ + ω₂) := by
  intro X x
  simp only [Pi.add_apply, vAct_add, h₁ X x, h₂ X x, argAct_add]

lemma IsSl2Invariant.smul {i n : ℕ} (r : k) {ω : RawCochain k i n}
    (h : IsSl2Invariant ω) : IsSl2Invariant (r • ω) := by
  intro X x
  simp only [Pi.smul_apply, vAct_smul, h X x, argAct_smul]

lemma IsInvCochain.zero {i n : ℕ} : IsInvCochain (0 : RawCochain k i n) :=
  ⟨IsAlternating.zero, IsContinuous.zero, IsSl2Invariant.zero⟩

lemma IsInvCochain.add {i n : ℕ} {ω₁ ω₂ : RawCochain k i n}
    (h₁ : IsInvCochain ω₁) (h₂ : IsInvCochain ω₂) : IsInvCochain (ω₁ + ω₂) :=
  ⟨IsAlternating.add h₁.1 h₂.1, IsContinuous.add h₁.2.1 h₂.2.1, IsSl2Invariant.add h₁.2.2 h₂.2.2⟩

lemma IsInvCochain.smul {i n : ℕ} (r : k) {ω : RawCochain k i n}
    (h : IsInvCochain ω) : IsInvCochain (r • ω) :=
  ⟨IsAlternating.smul r h.1, IsContinuous.smul r h.2.1, IsSl2Invariant.smul r h.2.2⟩

lemma ceDiffRaw_zero {i n : ℕ} : ceDiffRaw (0 : RawCochain k i n) = 0 := by
  cases i with
  | zero => rfl
  | succ m => ext x j; simp [ceDiffRaw]

lemma ceDiffRaw_add {i n : ℕ} (ω₁ ω₂ : RawCochain k i n) :
    ceDiffRaw (ω₁ + ω₂) = ceDiffRaw ω₁ + ceDiffRaw ω₂ := by
  cases i with
  | zero => ext x j; simp [ceDiffRaw]
  | succ m =>
    ext x j
    simp only [ceDiffRaw, Pi.add_apply, Finset.sum_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q' _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, Pi.add_apply, Finset.sum_apply, smul_eq_mul, ← mul_add,
        ← Finset.sum_add_distrib]
    · simp

lemma ceDiffRaw_smul {i n : ℕ} (r : k) (ω : RawCochain k i n) :
    ceDiffRaw (r • ω) = r • ceDiffRaw ω := by
  cases i with
  | zero => ext x j; simp [ceDiffRaw]
  | succ m =>
    ext x j
    simp only [ceDiffRaw, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun q' _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => by ring
    · simp

lemma ceDiffRaw_isAlternating [CharZero k] {i n : ℕ} {ω : RawCochain k i n}
    (hω : IsAlternating ω) : IsAlternating (ceDiffRaw ω) := by
  cases i with
  | zero => exact IsAlternating.zero
  | succ m =>
    rw [ceDiffRaw_eq_perm ω hω]
    exact isAlternating_of_permAvg (-(2 * (m.factorial : k))⁻¹)
      (fun y => ∑ c : Sl2Gen, (sl2Coeff (y 0).1 (y 1).1 c : k) •
        ω (Fin.cons (c, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ)))

lemma ceDiffRaw_isContinuous {i n : ℕ} {ω : RawCochain k i n}
    (hω : IsContinuous ω) : IsContinuous (ceDiffRaw ω) := by
  cases i with
  | zero => exact IsContinuous.zero
  | succ m =>
    rcases hω with ⟨N, hN⟩
    refine ⟨N, fun x ⟨r, hr⟩ => ?_⟩
    ext j
    simp only [ceDiffRaw, Finset.sum_apply, Pi.zero_apply]
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q' _ => ?_
    split_ifs
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => ?_)
      have hzero : ω (Fin.cons (c, (x p).2 + (x (p.succAbove q')).2 + 1)
          (fun t => x (p.succAbove (q'.succAbove t)))) = 0 := by
        apply hN
        by_cases hrp : r = p
        · subst hrp; exact ⟨0, by simp; omega⟩
        · have hr1 : ∃ s : Fin (m + 1), p.succAbove s = r := Fin.exists_succAbove_eq hrp
          rcases hr1 with ⟨s, hs⟩
          by_cases hsq : s = q'
          · exact ⟨0, by simp [← hsq, hs]; omega⟩
          · rcases Fin.exists_succAbove_eq hsq with ⟨t, ht⟩
            exact ⟨t.succ, by simp [ht, hs, hr]⟩
      simp [hzero]
    · rfl

lemma ceDiffRaw_isSl2Invariant [CharZero k] {i n : ℕ} {ω : RawCochain k i n}
    (halt : IsAlternating ω) (hinv : IsSl2Invariant ω) :
    IsSl2Invariant (ceDiffRaw ω) := by
  cases i with
  | zero => exact IsSl2Invariant.zero
  | succ m =>
    intro X x
    rw [ceDiffRaw_eq_perm ω halt]
    simp only [argAct, ceDiffPerm]
    rw [vAct_smul, vAct_sum]
    simp_rw [vAct_smul, vAct_sum, vAct_smul, hinv X]
    -- Move `∑ p : Fin (m + 2)` inside `∑ σ : Perm (Fin (m + 2))` by reindexing `p = σ s`!
    have hRHS : ∑ p : Fin (m + 2), ∑ g : Sl2Gen,
        (sl2Coeff X (x p).1 g : k) •
          (-(2 * (m.factorial : k))⁻¹) •
            ∑ σ : Equiv.Perm (Fin (m + 2)), signK (k := k) σ •
              ∑ c : Sl2Gen,
                (sl2Coeff (Function.update x p (g, (x p).2) (σ 0)).1
                  (Function.update x p (g, (x p).2) (σ 1)).1 c : k) •
                ω (Fin.cons (c, (Function.update x p (g, (x p).2) (σ 0)).2 +
                    (Function.update x p (g, (x p).2) (σ 1)).2 + 1)
                  (fun t : Fin m => Function.update x p (g, (x p).2) (σ t.succ.succ))) =
      (-(2 * (m.factorial : k))⁻¹) •
        ∑ σ : Equiv.Perm (Fin (m + 2)), signK (k := k) σ •
          ∑ s : Fin (m + 2), ∑ g : Sl2Gen, (sl2Coeff X (x (σ s)).1 g : k) •
            ∑ c : Sl2Gen,
              (sl2Coeff (Function.update (x ∘ σ) s (g, (x (σ s)).2) 0).1
                (Function.update (x ∘ σ) s (g, (x (σ s)).2) 1).1 c : k) •
              ω (Fin.cons (c, (Function.update (x ∘ σ) s (g, (x (σ s)).2) 0).2 +
                  (Function.update (x ∘ σ) s (g, (x (σ s)).2) 1).2 + 1)
                (fun t : Fin m => Function.update (x ∘ σ) s (g, (x (σ s)).2) t.succ.succ)) := by
      simp_rw [smul_comm _ (-(2 * (m.factorial : k))⁻¹), ← Finset.smul_sum]
      congr 1
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun g _ => ?_
      have hupd : ∀ u : Fin (m + 2),
          Function.update x (σ s) (g, (x (σ s)).2) (σ u) =
            Function.update (x ∘ σ) s (g, (x (σ s)).2) u := by
        intro u
        by_cases h : u = s
        · subst h; simp
        · rw [Function.update_of_ne (fun heq => h (σ.injective heq)), Function.update_of_ne h]
          rfl
      simp_rw [hupd, smul_comm _ (signK (k := k) σ)]
    rw [hRHS]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    -- Now compare for FIXED `σ` (setting `y := x ∘ σ`)!
    set y : Fin (m + 2) → LoopGen := x ∘ σ
    -- Split `s : Fin (m + 2)` into `s = 0`, `s = 1`, and `s = t.succ.succ`!
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    -- On LHS: expand `argAct X ω (Fin.cons (c, ...) (fun t => y t.succ.succ))` into `p = 0` and `p
    -- = t.succ`!
    have hLHS : ∑ c : Sl2Gen, (sl2Coeff (y 0).1 (y 1).1 c : k) •
          argAct X ω (Fin.cons (c, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ)) =
        (∑ c : Sl2Gen, (sl2Coeff (y 0).1 (y 1).1 c : k) •
          ∑ d : Sl2Gen, (sl2Coeff X c d : k) •
            ω (Fin.cons (d, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ))) +
        (∑ c : Sl2Gen, (sl2Coeff (y 0).1 (y 1).1 c : k) •
          ∑ t : Fin m, ∑ g : Sl2Gen, (sl2Coeff X (y t.succ.succ).1 g : k) •
            ω (Fin.cons (c, (y 0).2 + (y 1).2 + 1)
              (Function.update (fun u : Fin m => y u.succ.succ) t (g, (y t.succ.succ).2)))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [← smul_add]
      congr 1
      simp only [argAct]
      rw [Fin.sum_univ_succ]
      congr 1
      · refine Finset.sum_congr rfl fun d _ => ?_
        congr 1
        have : Function.update (Fin.cons (α := fun _ => LoopGen) (c, (y 0).2 + (y 1).2 + 1)
            (fun t : Fin m => y t.succ.succ)) 0 (d, (y 0).2 + (y 1).2 + 1) =
            Fin.cons (α := fun _ => LoopGen) (d, (y 0).2 + (y 1).2 + 1)
              (fun t : Fin m => y t.succ.succ) := by
          funext u; refine Fin.cases (by simp) (fun _ => by simp) u
        simp only [Fin.cons_zero]
        rw [this]
      · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => ?_
        congr 1
        have : Function.update (Fin.cons (α := fun _ => LoopGen) (c, (y 0).2 + (y 1).2 + 1)
            (fun u : Fin m => y u.succ.succ)) t.succ (g, (y t.succ.succ).2) =
            Fin.cons (α := fun _ => LoopGen) (c, (y 0).2 + (y 1).2 + 1)
              (Function.update (fun u : Fin m => y u.succ.succ) t (g, (y t.succ.succ).2)) := by
          funext u
          refine Fin.cases (by rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl)
            (fun v => ?_) u
          by_cases hv : v = t
          · subst hv; simp
          · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne hv), Fin.cons_succ,
              Fin.cons_succ, Function.update_of_ne hv]
        simp only [Fin.cons_succ]
        rw [this]
    simp only [y, Function.comp_apply] at hLHS
    rw [hLHS, ← add_assoc]
    congr 1
    · -- Match `s = 0` + `s = 1` with `p = 0` via Jacobi!
      have hs0 : ∑ g : Sl2Gen, (sl2Coeff X (y 0).1 g : k) •
          ∑ d : Sl2Gen,
            (sl2Coeff (Function.update y 0 (g, (y 0).2) 0).1
              (Function.update y 0 (g, (y 0).2) 1).1 d : k) •
            ω (Fin.cons (d, (Function.update y 0 (g, (y 0).2) 0).2 +
                (Function.update y 0 (g, (y 0).2) 1).2 + 1)
              (fun t : Fin m => Function.update y 0 (g, (y 0).2) t.succ.succ)) =
        ∑ d : Sl2Gen, (∑ g : Sl2Gen, (sl2Coeff X (y 0).1 g : k) * (sl2Coeff g (y 1).1 d : k)) •
          ω (Fin.cons (d, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ)) := by
        have h1ne0 : (1 : Fin (m + 2)) ≠ 0 := Fin.zero_ne_one.symm
        have hsucc2 : ∀ t : Fin m, t.succ.succ ≠ (0 : Fin (m + 2)) := fun t => Fin.succ_ne_zero _
        simp_rw [Function.update_self, Function.update_of_ne h1ne0,
          Function.update_of_ne (hsucc2 _)]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_smul]
      have hs1 : ∑ g : Sl2Gen, (sl2Coeff X (y 1).1 g : k) •
          ∑ d : Sl2Gen,
            (sl2Coeff (Function.update y 1 (g, (y 1).2) 0).1
              (Function.update y 1 (g, (y 1).2) 1).1 d : k) •
            ω (Fin.cons (d, (Function.update y 1 (g, (y 1).2) 0).2 +
                (Function.update y 1 (g, (y 1).2) 1).2 + 1)
              (fun t : Fin m => Function.update y 1 (g, (y 1).2) t.succ.succ)) =
        ∑ d : Sl2Gen, (∑ g : Sl2Gen, (sl2Coeff X (y 1).1 g : k) * (sl2Coeff (y 0).1 g d : k)) •
          ω (Fin.cons (d, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ)) := by
        have h0ne1 : (0 : Fin (m + 2)) ≠ 1 := Fin.zero_ne_one
        have hsucc2 : ∀ t : Fin m, t.succ.succ ≠ (1 : Fin (m + 2)) := by
          intro t h; have := congrArg Fin.val h; simp at this
        simp_rw [Function.update_self, Function.update_of_ne h0ne1,
          Function.update_of_ne (hsucc2 _)]
        simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d _ => by rw [Finset.sum_smul]
      simp only [Fin.succ_zero_eq_one]
      have hs0' : ∑ g : Sl2Gen, (sl2Coeff X (x (σ 0)).1 g : k) •
          ∑ c : Sl2Gen,
            (sl2Coeff (Function.update y 0 (g, (x (σ 0)).2) 0).1
              (Function.update y 0 (g, (x (σ 0)).2) 1).1 c : k) •
            ω (Fin.cons (c, (Function.update y 0 (g, (x (σ 0)).2) 0).2 +
                (Function.update y 0 (g, (x (σ 0)).2) 1).2 + 1)
              (fun t : Fin m => Function.update y 0 (g, (x (σ 0)).2) t.succ.succ)) =
        ∑ d : Sl2Gen, (∑ g : Sl2Gen, (sl2Coeff X (y 0).1 g : k) * (sl2Coeff g (y 1).1 d : k)) •
          ω (Fin.cons (d, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ)) := hs0
      have hs1' : ∑ g : Sl2Gen, (sl2Coeff X (x (σ 1)).1 g : k) •
          ∑ c : Sl2Gen,
            (sl2Coeff (Function.update y 1 (g, (x (σ 1)).2) 0).1
              (Function.update y 1 (g, (x (σ 1)).2) 1).1 c : k) •
            ω (Fin.cons (c, (Function.update y 1 (g, (x (σ 1)).2) 0).2 +
                (Function.update y 1 (g, (x (σ 1)).2) 1).2 + 1)
              (fun t : Fin m => Function.update y 1 (g, (x (σ 1)).2) t.succ.succ)) =
        ∑ d : Sl2Gen, (∑ g : Sl2Gen, (sl2Coeff X (y 1).1 g : k) * (sl2Coeff (y 0).1 g d : k)) •
          ω (Fin.cons (d, (y 0).2 + (y 1).2 + 1) (fun t : Fin m => y t.succ.succ)) := hs1
      rw [hs0', hs1', ← Finset.sum_add_distrib]
      simp_rw [Finset.smul_sum, smul_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← add_smul, ← Finset.sum_smul]
      congr 1
      have hjac := sl2Coeff_jacobi (y 0).1 (y 1).1 X d
      have hjacK : (∑ c : Sl2Gen, ((sl2Coeff (y 0).1 (y 1).1 c : k) * (sl2Coeff c X d : k) +
          (sl2Coeff (y 1).1 X c : k) * (sl2Coeff c (y 0).1 d : k) +
          (sl2Coeff X (y 0).1 c : k) * (sl2Coeff c (y 1).1 d : k))) = 0 := by
        exact_mod_cast hjac
      -- Rewrite sl2Coeff c X d = -sl2Coeff X c d and sl2Coeff (y 1).1 X c * sl2Coeff c (y 0).1 d =
      -- ...
      have hEq : ∑ c : Sl2Gen, (sl2Coeff (y 0).1 (y 1).1 c : k) * (sl2Coeff X c d : k) -
          (∑ g : Sl2Gen, (sl2Coeff X (y 0).1 g : k) * (sl2Coeff g (y 1).1 d : k) +
            ∑ g : Sl2Gen, (sl2Coeff X (y 1).1 g : k) * (sl2Coeff (y 0).1 g d : k)) = 0 := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        rw [show (0 : k) = -0 from neg_zero.symm, ← hjacK, ← Finset.sum_neg_distrib]
        -- Directly show each term equals negative of Jacobi term!
        refine Finset.sum_congr rfl fun g _ => ?_
        rw [sl2Coeff_antisymm g X d, sl2Coeff_antisymm (y 1).1 X g,
          sl2Coeff_antisymm g (y 0).1 d]
        push_cast; ring
      exact sub_eq_zero.mp hEq
    · -- Match `s = t.succ.succ` with `p = t.succ`!
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun g _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      have h0ne : (0 : Fin (m + 2)) ≠ t.succ.succ := (Fin.succ_ne_zero _).symm
      have h1ne : (1 : Fin (m + 2)) ≠ t.succ.succ := by
        intro h; have := congrArg Fin.val h; simp at this
      rw [Function.update_of_ne h0ne, Function.update_of_ne h1ne, smul_comm]
      congr 2
      have hupd2 : (fun u : Fin m =>
        Function.update y t.succ.succ (g, (y t.succ.succ).2) u.succ.succ) =
          Function.update (fun u : Fin m => y u.succ.succ) t (g, (y t.succ.succ).2) := by
        funext u
        by_cases hu : u = t
        · subst hu; simp
        · rw [Function.update_of_ne (fun h => hu (Fin.succ_injective _ (Fin.succ_injective _ h))),
            Function.update_of_ne hu]
      congr 2; exact hupd2.symm

lemma ceDiffRaw_isInvCochain [CharZero k] {i n : ℕ} {ω : RawCochain k i n}
    (hω : IsInvCochain ω) : IsInvCochain (ceDiffRaw ω) :=
  ⟨ceDiffRaw_isAlternating hω.1, ceDiffRaw_isContinuous hω.2.1,
    ceDiffRaw_isSl2Invariant hω.1 hω.2.2⟩

/-- `d ∘ d = 0` on alternating cochains! -/
lemma ceDiffRaw_ceDiffRaw [CharZero k] {i n : ℕ} (ω : RawCochain k i n)
    (hω : IsAlternating ω) : ceDiffRaw (ceDiffRaw ω) = 0 := by
  cases i with
  | zero => exact ceDiffRaw_zero
  | succ m =>
    have hd_alt : IsAlternating (ceDiffRaw ω) := ceDiffRaw_isAlternating hω
    rw [ceDiffRaw_eq_perm (ceDiffRaw ω) hd_alt, ceDiffRaw_eq_perm ω hω]
    ext x j
    simp only [ceDiffPerm, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    refine mul_eq_zero_of_right _ ?_
    -- Pull inner constant factor `-(2 * m!)⁻¹` out of the outer sum!
    have hpull : ∑ σ : Equiv.Perm (Fin (m + 3)),
        signK (k := k) σ *
          ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
            (-(2 * (m.factorial : k))⁻¹ *
              ∑ τ : Equiv.Perm (Fin (m + 2)), signK (k := k) τ *
                ∑ d : Sl2Gen,
                  (sl2Coeff (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 0)).1
                    (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 1)).1 d : k) *
                  ω (Fin.cons (α := fun _ => LoopGen) (d,
                      (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 0)).2 +
                      (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 1)).2 + 1)
                    (fun u : Fin m =>
                      Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ u.succ.succ))) j) =
      (-(2 * (m.factorial : k))⁻¹) *
        ∑ τ : Equiv.Perm (Fin (m + 2)),
          ∑ σ : Equiv.Perm (Fin (m + 3)),
            signK (k := k) σ * signK (k := k) τ *
              ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                ∑ d : Sl2Gen,
                  (sl2Coeff (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 0)).1
                    (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 1)).1 d : k) *
                  ω (Fin.cons (α := fun _ => LoopGen) (d,
                      (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 0)).2 +
                      (Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ 1)).2 + 1)
                    (fun u : Fin m =>
                      Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ u.succ.succ))) j := by
      simp_rw [Finset.mul_sum]
      conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun τ _ => Finset.sum_congr rfl fun σ _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hpull]
    refine mul_eq_zero_of_right _ ?_
    -- Show EVERY fixed `τ : Perm (Fin (m + 2))` gives sum `0` over `σ : Perm (Fin (m + 3))`!
    refine Finset.sum_eq_zero fun τ _ => ?_
    set yσ : Equiv.Perm (Fin (m + 3)) → Sl2Gen → Fin (m + 2) → LoopGen :=
      fun σ c => Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
        (fun t : Fin (m + 1) => x (σ t.succ.succ))
    by_cases h0 : τ 0 = 0
    · -- Case A: `τ 0 = 0`, so `τ 1 = s.succ` for some `s : Fin (m + 1)`!
      have h1ne : τ 1 ≠ 0 := fun h =>
        Fin.zero_ne_one.symm (τ.injective (h.trans h0.symm))
      obtain ⟨s, hs⟩ := Fin.eq_succ_of_ne_zero h1ne
      -- Build the 3-cycle on `(0, 1, s.succ.succ)` in `Fin (m + 3)`!
      set p2 : Fin (m + 3) := s.succ.succ
      have hp2_0 : p2 ≠ 0 := Fin.succ_ne_zero _
      have hp2_1 : p2 ≠ 1 := by intro h; have := congrArg Fin.val h; simp [p2] at this
      have h01 : (0 : Fin (m + 3)) ≠ 1 := Fin.zero_ne_one
      set cyc : Equiv.Perm (Fin (m + 3)) := Equiv.swap 0 1 * Equiv.swap 1 p2
      have hcyc_sign : signK (k := k) cyc = 1 := by
        simp [cyc, signK, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap hp2_1.symm]
      have hcyc0 : cyc 0 = 1 := by
        simp [cyc, Equiv.swap_apply_of_ne_of_ne h01 hp2_0.symm]
      have hcyc1 : cyc 1 = p2 := by
        simp [cyc, Equiv.swap_apply_of_ne_of_ne hp2_0 hp2_1]
      have hcycp2 : cyc p2 = 0 := by
        simp [cyc]
      have hcycp2' : cyc s.succ.succ = 0 := hcycp2
      have hcyc_other : ∀ u : Fin m, cyc ((τ u.succ.succ).succ) = (τ u.succ.succ).succ := by
        intro u
        have hne0 : τ u.succ.succ ≠ 0 := fun h => by
          have := τ.injective (h.trans h0.symm)
          exact (Fin.succ_ne_zero _ : u.succ.succ ≠ 0) this
        have hne1 : τ u.succ.succ ≠ s.succ := fun h => by
          have := τ.injective (h.trans hs.symm)
          have hval := congrArg Fin.val this; simp at hval
        have ha : (τ u.succ.succ).succ ≠ 0 := Fin.succ_ne_zero _
        have hb : (τ u.succ.succ).succ ≠ 1 := by
          intro h; apply hne0; exact Fin.succ_injective _ h
        have hc : (τ u.succ.succ).succ ≠ p2 := by
          intro h; apply hne1; exact Fin.succ_injective _ h
        simp [cyc, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hb hc]
      -- Define `F σ` and show `∑ σ, (F σ + F (σ * cyc) + F (σ * cyc * cyc)) = 0`!
      set F : Equiv.Perm (Fin (m + 3)) → k := fun σ =>
        signK (k := k) σ * signK (k := k) τ *
          ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
            ∑ d : Sl2Gen,
              (sl2Coeff (yσ σ c (τ 0)).1 (yσ σ c (τ 1)).1 d : k) *
              ω (Fin.cons (d, (yσ σ c (τ 0)).2 + (yσ σ c (τ 1)).2 + 1)
                (fun u : Fin m => yσ σ c (τ u.succ.succ))) j
      suffices h3 : (3 : k) * ∑ σ : Equiv.Perm (Fin (m + 3)), F σ = 0 by
        exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
      have hS1 : ∑ σ : Equiv.Perm (Fin (m + 3)), F (σ * cyc) = ∑ σ, F σ :=
        Equiv.sum_comp (Equiv.mulRight cyc) F
      have hS2 : ∑ σ : Equiv.Perm (Fin (m + 3)), F (σ * (cyc * cyc)) = ∑ σ, F σ :=
        Equiv.sum_comp (Equiv.mulRight (cyc * cyc)) F
      calc (3 : k) * ∑ σ, F σ
          = ∑ σ, F σ + ∑ σ, F (σ * cyc) + ∑ σ, F (σ * (cyc * cyc)) := by
            rw [hS1, hS2]; ring
        _ = ∑ σ, (F σ + F (σ * cyc) + F (σ * (cyc * cyc))) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        _ = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            have htail_any : ∀ (σ' : Equiv.Perm (Fin (m + 3))) (c : Sl2Gen),
                (fun u : Fin m => yσ σ' c (τ u.succ.succ)) =
                  fun u : Fin m => x (σ' (τ u.succ.succ).succ) := by
              intro σ' c; funext u
              have hne : τ u.succ.succ ≠ 0 := fun h => by
                have := τ.injective (h.trans h0.symm); exact Fin.succ_ne_zero _ this
              obtain ⟨v, hv⟩ := Fin.eq_succ_of_ne_zero hne
              simp [yσ, hv]
            simp only [F, h0, hs, yσ, Fin.cons_zero, Fin.cons_succ, htail_any,
              signK_mul, hcyc_sign, mul_one, Equiv.Perm.coe_mul, Function.comp_apply,
              hcyc0, hcyc1, hcycp2, hcycp2', hcyc_other]
            -- Align degree sums `(x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2`!
            have hd0 : (x (σ 0)).2 + (x (σ 1)).2 + 1 + (x (σ p2)).2 + 1 =
                (x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2 := by omega
            have hd1 : (x (σ 1)).2 + (x (σ p2)).2 + 1 + (x (σ 0)).2 + 1 =
                (x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2 := by omega
            have hd2 : (x (σ p2)).2 + (x (σ 0)).2 + 1 + (x (σ 1)).2 + 1 =
                (x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2 := by omega
            simp only [p2] at hd0 hd1 hd2 ⊢
            rw [hd0, hd1, hd2]
            -- Factor out `signK σ * signK τ` and sum over `d` first!
            rw [← mul_add, ← mul_add]
            refine mul_eq_zero_of_right _ ?_
            simp_rw [Finset.mul_sum]
            conv_lhs => arg 1; arg 1; rw [Finset.sum_comm]
            conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
            conv_lhs => arg 2; rw [Finset.sum_comm]
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_eq_zero fun d _ => ?_
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            have hfact : ∑ c : Sl2Gen,
                ((sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                    ((sl2Coeff c (x (σ s.succ.succ)).1 d : k) *
                      ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                        (fun u => x (σ (τ u.succ.succ).succ))) j) +
                  (sl2Coeff (x (σ 1)).1 (x (σ s.succ.succ)).1 c : k) *
                    ((sl2Coeff c (x (σ 0)).1 d : k) *
                      ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                        (fun u => x (σ (τ u.succ.succ).succ))) j) +
                  (sl2Coeff (x (σ s.succ.succ)).1 (x (σ 0)).1 c : k) *
                    ((sl2Coeff c (x (σ 1)).1 d : k) *
                      ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                        (fun u => x (σ (τ u.succ.succ).succ))) j)) =
              (∑ c : Sl2Gen,
                ((sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                  (sl2Coeff c (x (σ s.succ.succ)).1 d : k) +
                 (sl2Coeff (x (σ 1)).1 (x (σ s.succ.succ)).1 c : k) *
                   (sl2Coeff c (x (σ 0)).1 d : k) +
                 (sl2Coeff (x (σ s.succ.succ)).1 (x (σ 0)).1 c : k) *
                   (sl2Coeff c (x (σ 1)).1 d : k))) *
                ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                  (fun u => x (σ (τ u.succ.succ).succ))) j := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun c _ => by ring
            rw [hfact]
            have hjac : (∑ c : Sl2Gen,
                ((sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                  (sl2Coeff c (x (σ s.succ.succ)).1 d : k) +
                 (sl2Coeff (x (σ 1)).1 (x (σ s.succ.succ)).1 c : k) *
                   (sl2Coeff c (x (σ 0)).1 d : k) +
                 (sl2Coeff (x (σ s.succ.succ)).1 (x (σ 0)).1 c : k) *
                   (sl2Coeff c (x (σ 1)).1 d : k))) = 0 := by
              exact_mod_cast sl2Coeff_jacobi (x (σ 0)).1 (x (σ 1)).1 (x (σ s.succ.succ)).1 d
            rw [hjac, zero_mul]
    · by_cases h1 : τ 1 = 0
      · -- Case B: `τ 1 = 0`, identical to Case A via antisymmetry `sl2(a, b, d) = -sl2(b, a, d)`!
        obtain ⟨s, hs⟩ := Fin.eq_succ_of_ne_zero h0
        set p2 : Fin (m + 3) := s.succ.succ
        have hp2_0 : p2 ≠ 0 := Fin.succ_ne_zero _
        have hp2_1 : p2 ≠ 1 := by intro h; have := congrArg Fin.val h; simp [p2] at this
        have h01 : (0 : Fin (m + 3)) ≠ 1 := Fin.zero_ne_one
        set cyc : Equiv.Perm (Fin (m + 3)) := Equiv.swap 0 1 * Equiv.swap 1 p2
        have hcyc_sign : signK (k := k) cyc = 1 := by
          simp [cyc, signK, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap hp2_1.symm]
        have hcyc0 : cyc 0 = 1 := by
          simp [cyc, Equiv.swap_apply_of_ne_of_ne h01 hp2_0.symm]
        have hcyc1 : cyc 1 = p2 := by
          simp [cyc, Equiv.swap_apply_of_ne_of_ne hp2_0 hp2_1]
        have hcycp2 : cyc p2 = 0 := by simp [cyc]
        have hcycp2' : cyc s.succ.succ = 0 := hcycp2
        have hcyc_other : ∀ u : Fin m, cyc ((τ u.succ.succ).succ) = (τ u.succ.succ).succ := by
          intro u
          have hne0 : τ u.succ.succ ≠ 0 := fun h => by
            have := τ.injective (h.trans h1.symm)
            have hval := congrArg Fin.val this; simp at hval
          have hne1 : τ u.succ.succ ≠ s.succ := fun h => by
            have := τ.injective (h.trans hs.symm)
            exact (Fin.succ_ne_zero _ : u.succ.succ ≠ 0) this
          have ha : (τ u.succ.succ).succ ≠ 0 := Fin.succ_ne_zero _
          have hb : (τ u.succ.succ).succ ≠ 1 := fun h => hne0 (Fin.succ_injective _ h)
          have hc : (τ u.succ.succ).succ ≠ p2 := fun h => hne1 (Fin.succ_injective _ h)
          simp [cyc, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hb hc]
        set F : Equiv.Perm (Fin (m + 3)) → k := fun σ =>
          signK (k := k) σ * signK (k := k) τ *
            ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
              ∑ d : Sl2Gen,
                (sl2Coeff (yσ σ c (τ 0)).1 (yσ σ c (τ 1)).1 d : k) *
                ω (Fin.cons (d, (yσ σ c (τ 0)).2 + (yσ σ c (τ 1)).2 + 1)
                  (fun u : Fin m => yσ σ c (τ u.succ.succ))) j
        suffices h3 : (3 : k) * ∑ σ : Equiv.Perm (Fin (m + 3)), F σ = 0 by
          exact (mul_eq_zero.mp h3).resolve_left (by norm_num)
        have hS1 : ∑ σ : Equiv.Perm (Fin (m + 3)), F (σ * cyc) = ∑ σ, F σ :=
          Equiv.sum_comp (Equiv.mulRight cyc) F
        have hS2 : ∑ σ : Equiv.Perm (Fin (m + 3)), F (σ * (cyc * cyc)) = ∑ σ, F σ :=
          Equiv.sum_comp (Equiv.mulRight (cyc * cyc)) F
        calc (3 : k) * ∑ σ, F σ
            = ∑ σ, F σ + ∑ σ, F (σ * cyc) + ∑ σ, F (σ * (cyc * cyc)) := by
              rw [hS1, hS2]; ring
          _ = ∑ σ, (F σ + F (σ * cyc) + F (σ * (cyc * cyc))) := by
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
          _ = 0 := by
              refine Finset.sum_eq_zero fun σ _ => ?_
              have htail_any : ∀ (σ' : Equiv.Perm (Fin (m + 3))) (c : Sl2Gen),
                  (fun u : Fin m => yσ σ' c (τ u.succ.succ)) =
                    fun u : Fin m => x (σ' (τ u.succ.succ).succ) := by
                intro σ' c; funext u
                have hne : τ u.succ.succ ≠ 0 := fun h => by
                  have := τ.injective (h.trans h1.symm)
                  have hval := congrArg Fin.val this; simp at hval
                obtain ⟨v, hv⟩ := Fin.eq_succ_of_ne_zero hne
                simp [yσ, hv]
              simp only [F, h1, hs, yσ, Fin.cons_zero, Fin.cons_succ, htail_any,
                signK_mul, hcyc_sign, mul_one, Equiv.Perm.coe_mul, Function.comp_apply,
                hcyc0, hcyc1, hcycp2, hcycp2', hcyc_other]
              have hd0 : (x (σ p2)).2 + ((x (σ 0)).2 + (x (σ 1)).2 + 1) + 1 =
                  (x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2 := by omega
              have hd1 : (x (σ 0)).2 + ((x (σ 1)).2 + (x (σ p2)).2 + 1) + 1 =
                  (x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2 := by omega
              have hd2 : (x (σ 1)).2 + ((x (σ p2)).2 + (x (σ 0)).2 + 1) + 1 =
                  (x (σ 0)).2 + (x (σ 1)).2 + (x (σ p2)).2 + 2 := by omega
              simp only [p2] at hd0 hd1 hd2 ⊢
              rw [hd0, hd1, hd2, ← mul_add, ← mul_add]
              refine mul_eq_zero_of_right _ ?_
              simp_rw [Finset.mul_sum]
              conv_lhs => arg 1; arg 1; rw [Finset.sum_comm]
              conv_lhs => arg 1; arg 2; rw [Finset.sum_comm]
              conv_lhs => arg 2; rw [Finset.sum_comm]
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_eq_zero fun d _ => ?_
              rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
              have hfact : ∑ c : Sl2Gen,
                  ((sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                      ((sl2Coeff (x (σ s.succ.succ)).1 c d : k) *
                        ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                          (fun u => x (σ (τ u.succ.succ).succ))) j) +
                    (sl2Coeff (x (σ 1)).1 (x (σ s.succ.succ)).1 c : k) *
                      ((sl2Coeff (x (σ 0)).1 c d : k) *
                        ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                          (fun u => x (σ (τ u.succ.succ).succ))) j) +
                    (sl2Coeff (x (σ s.succ.succ)).1 (x (σ 0)).1 c : k) *
                      ((sl2Coeff (x (σ 1)).1 c d : k) *
                        ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                          (fun u => x (σ (τ u.succ.succ).succ))) j)) =
                -(∑ c : Sl2Gen,
                  ((sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                    (sl2Coeff c (x (σ s.succ.succ)).1 d : k) +
                   (sl2Coeff (x (σ 1)).1 (x (σ s.succ.succ)).1 c : k) *
                     (sl2Coeff c (x (σ 0)).1 d : k) +
                   (sl2Coeff (x (σ s.succ.succ)).1 (x (σ 0)).1 c : k) *
                     (sl2Coeff c (x (σ 1)).1 d : k))) *
                  ω (Fin.cons (d, (x (σ 0)).2 + (x (σ 1)).2 + (x (σ s.succ.succ)).2 + 2)
                    (fun u => x (σ (τ u.succ.succ).succ))) j := by
                rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun c _ => ?_
                rw [sl2Coeff_antisymm (x (σ s.succ.succ)).1 c d,
                  sl2Coeff_antisymm (x (σ 0)).1 c d,
                  sl2Coeff_antisymm (x (σ 1)).1 c d]
                push_cast; ring
              rw [hfact]
              have hjac : (∑ c : Sl2Gen,
                  ((sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                    (sl2Coeff c (x (σ s.succ.succ)).1 d : k) +
                   (sl2Coeff (x (σ 1)).1 (x (σ s.succ.succ)).1 c : k) *
                     (sl2Coeff c (x (σ 0)).1 d : k) +
                   (sl2Coeff (x (σ s.succ.succ)).1 (x (σ 0)).1 c : k) *
                     (sl2Coeff c (x (σ 1)).1 d : k))) = 0 := by
                exact_mod_cast sl2Coeff_jacobi (x (σ 0)).1 (x (σ 1)).1 (x (σ s.succ.succ)).1 d
              rw [hjac, neg_zero, zero_mul]
      · -- Case C: `τ 0 ≠ 0` and `τ 1 ≠ 0`, so `τ u0.succ.succ = 0` for some unique `u0 : Fin m`!
        obtain ⟨s0, hs0⟩ := Fin.eq_succ_of_ne_zero h0
        obtain ⟨s1, hs1⟩ := Fin.eq_succ_of_ne_zero h1
        have hs01 : s0 ≠ s1 := fun h =>
          Fin.zero_ne_one (τ.injective (hs0.trans (h ▸ hs1.symm)))
        have hinv0 : τ.symm 0 ≠ 0 :=
          fun h => h0 (by conv_lhs => rw [← h]; exact Equiv.apply_symm_apply τ 0)
        have hinv1 : τ.symm 0 ≠ 1 :=
          fun h => h1 (by conv_lhs => rw [← h]; exact Equiv.apply_symm_apply τ 0)
        obtain ⟨v0, hv0⟩ := Fin.eq_succ_of_ne_zero hinv0
        have hv0_ne : v0 ≠ 0 := fun h => hinv1 (by rw [hv0, h]; rfl)
        obtain ⟨u0, hu0⟩ := Fin.eq_succ_of_ne_zero hv0_ne
        have hτu0 : τ u0.succ.succ = 0 := by
          rw [← hu0, ← hv0, Equiv.apply_symm_apply]
        -- Even involution `sw : Perm (Fin (m + 3))` swapping `0 ↔ s0.succ.succ` and `1 ↔
        -- s1.succ.succ`!
        set p2 : Fin (m + 3) := s0.succ.succ
        set p3 : Fin (m + 3) := s1.succ.succ
        have hp2_0 : p2 ≠ 0 := Fin.succ_ne_zero _
        have hp2_1 : p2 ≠ 1 := by intro h; have := congrArg Fin.val h; simp [p2] at this
        have hp3_0 : p3 ≠ 0 := Fin.succ_ne_zero _
        have hp3_1 : p3 ≠ 1 := by intro h; have := congrArg Fin.val h; simp [p3] at this
        have hp23 : p2 ≠ p3 := fun h => hs01 (Fin.succ_injective _ (Fin.succ_injective _ h))
        set sw : Equiv.Perm (Fin (m + 3)) := Equiv.swap 0 p2 * Equiv.swap 1 p3
        have hsw_sign : signK (k := k) sw = 1 := by
          simp [sw, signK, Equiv.Perm.sign_swap hp2_0.symm,
            Equiv.Perm.sign_swap hp3_1.symm]
        have hsw0 : sw 0 = p2 := by
          simp [sw, Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one : (0 : Fin (m +
            3)) ≠ 1) hp3_0.symm]
        have hsw1 : sw 1 = p3 := by
          simp [sw, Equiv.swap_apply_of_ne_of_ne hp3_0 hp23.symm]
        have hswp2 : sw p2 = 0 := by
          simp [sw, Equiv.swap_apply_of_ne_of_ne hp2_1 hp23]
        have hswp3 : sw p3 = 1 := by
          simp [sw, Equiv.swap_apply_of_ne_of_ne (Fin.zero_ne_one.symm : (1 : Fin (m +
            3)) ≠ 0) hp2_1.symm]
        have hswp2' : sw s0.succ.succ = 0 := hswp2
        have hswp3' : sw s1.succ.succ = 1 := hswp3
        have hsw_other : ∀ u : Fin m, u ≠ u0 → sw ((τ u.succ.succ).succ) = (τ u.succ.succ).succ
          := by
          intro u hu
          have hne0 : τ u.succ.succ ≠ 0 := fun h => hu (Fin.succ_injective _ (Fin.succ_injective _
            (τ.injective (h.trans hτu0.symm))))
          have hne_s0 : τ u.succ.succ ≠ s0.succ := fun h => by
            have := τ.injective (h.trans hs0.symm); exact Fin.succ_ne_zero _ this
          have hne_s1 : τ u.succ.succ ≠ s1.succ := fun h => by
            have := τ.injective (h.trans hs1.symm)
            have hv := congrArg Fin.val this; simp at hv
          have ha : (τ u.succ.succ).succ ≠ 0 := Fin.succ_ne_zero _
          have hb : (τ u.succ.succ).succ ≠ 1 := fun h => hne0 (Fin.succ_injective _ h)
          have hc : (τ u.succ.succ).succ ≠ p2 := fun h => hne_s0 (Fin.succ_injective _ h)
          have hd : (τ u.succ.succ).succ ≠ p3 := fun h => hne_s1 (Fin.succ_injective _ h)
          simp [sw, Equiv.swap_apply_of_ne_of_ne hb hd, Equiv.swap_apply_of_ne_of_ne ha hc]
        set F : Equiv.Perm (Fin (m + 3)) → k := fun σ =>
          signK (k := k) σ * signK (k := k) τ *
            ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
              ∑ d : Sl2Gen,
                (sl2Coeff (yσ σ c (τ 0)).1 (yσ σ c (τ 1)).1 d : k) *
                ω (Fin.cons (d, (yσ σ c (τ 0)).2 + (yσ σ c (τ 1)).2 + 1)
                  (fun u : Fin m => yσ σ c (τ u.succ.succ))) j
        suffices hneg : ∀ σ, F (σ * sw) = -F σ by
          have hsum : ∑ σ : Equiv.Perm (Fin (m + 3)), F σ = -∑ σ, F σ := by
            conv_lhs => rw [← Equiv.sum_comp (Equiv.mulRight sw) F]
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun σ _ => hneg σ
          have h2 : (2 : k) * ∑ σ, F σ = 0 := by
            calc (2 : k) * ∑ σ, F σ = (∑ σ, F σ) + (∑ σ, F σ) := by ring
              _ = (∑ σ, F σ) + -(∑ σ, F σ) := by conv_lhs => arg 2; rw [hsum]
              _ = 0 := add_neg_cancel _
          exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
        intro σ
        simp only [F, hs0, hs1, yσ, Fin.cons_succ, signK_mul, hsw_sign, mul_one,
          Equiv.Perm.coe_mul, Function.comp_apply, hsw0, hsw1, hswp2', hswp3']
        rw [← mul_neg]
        congr 1
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun d _ => ?_
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => ?_
        -- Swap position `0` and position `u0.succ` in `ω` (using `Equiv.swap 0 u0.succ`)!
        have hωswap :
            ω (Fin.cons (α := fun _ => LoopGen) (d, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                (fun u : Fin m =>
                  Fin.cons (α := fun _ => LoopGen) (c, (x (σ p2)).2 + (x (σ p3)).2 + 1)
                    (fun t : Fin (m + 1) => x (σ (sw t.succ.succ))) (τ u.succ.succ))) =
            -ω (Fin.cons (α := fun _ => LoopGen) (c, (x (σ p2)).2 + (x (σ p3)).2 + 1)
                (fun u : Fin m =>
                  Fin.cons (α := fun _ => LoopGen) (d, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                    (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ u.succ.succ))) := by
          have hcomp :
              Fin.cons (α := fun _ => LoopGen) (d, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                (fun u : Fin m =>
                  Fin.cons (α := fun _ => LoopGen) (c, (x (σ p2)).2 + (x (σ p3)).2 + 1)
                    (fun t : Fin (m + 1) => x (σ (sw t.succ.succ))) (τ u.succ.succ)) =
              (Fin.cons (α := fun _ => LoopGen) (c, (x (σ p2)).2 + (x (σ p3)).2 + 1)
                (fun u : Fin m =>
                  Fin.cons (α := fun _ => LoopGen) (d, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                    (fun t : Fin (m + 1) => x (σ t.succ.succ)) (τ u.succ.succ))) ∘
                ⇑(Equiv.swap (0 : Fin (m + 1)) u0.succ) := by
            funext t
            refine Fin.cases ?_ (fun u => ?_) t
            · simp [hτu0]
            · by_cases hu : u = u0
              · subst hu; simp [hτu0]
              · have hne_u : u.succ ≠ (0 : Fin (m + 1)) := Fin.succ_ne_zero _
                have hne_u0 : u.succ ≠ u0.succ := Fin.succ_injective _ |>.ne hu
                simp only [Fin.cons_succ, Function.comp_apply,
                  Equiv.swap_apply_of_ne_of_ne hne_u hne_u0]
                have hτne : τ u.succ.succ ≠ 0 := fun h => hu (Fin.succ_injective _
                  (Fin.succ_injective _ (τ.injective (h.trans hτu0.symm))))
                obtain ⟨v, hv⟩ := Fin.eq_succ_of_ne_zero hτne
                have hswv : sw v.succ.succ = v.succ.succ := by
                  have := hsw_other u hu
                  rwa [hv] at this
                simp [hv, hswv]
          rw [hcomp, hω.1]
          simp [Equiv.Perm.sign_swap (Fin.succ_ne_zero u0).symm]
        rw [hωswap]
        simp only [Pi.neg_apply]
        ring

/-- Adjoint differential `d^* : C^{m + 1} → C^m` (defined via `Perm`-average). -/
def ceDiffStar {m n : ℕ} (η : RawCochain k (m + 1) n) : RawCochain k m n :=
  match m with
  | 0 => 0
  | r + 1 => fun y => (-(2 * (r.factorial : k))⁻¹) •
      ∑ σ : Equiv.Perm (Fin (r + 1)),
        signK (k := k) σ •
          ∑ r1 ∈ Finset.range (y (σ 0)).2,
            ∑ a : Sl2Gen, ∑ b : Sl2Gen,
              (bCoeff a b (y (σ 0)).1 : k) •
                η (Fin.cons (a, r1) (Fin.cons (b, (y (σ 0)).2 - 1 - r1)
                  (fun t : Fin r => y (σ t.succ))))

lemma ceDiffStar_isAlternating [CharZero k] {m n : ℕ} (η : RawCochain k (m + 1) n) :
    IsAlternating (ceDiffStar η) := by
  cases m with
  | zero => exact IsAlternating.zero
  | succ r =>
    exact isAlternating_of_permAvg (-(2 * (r.factorial : k))⁻¹)
      (fun y => ∑ r1 ∈ Finset.range (y 0).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
        (bCoeff a b (y 0).1 : k) •
          η (Fin.cons (a, r1) (Fin.cons (b, (y 0).2 - 1 - r1) (fun t : Fin r => y t.succ))))

lemma ceDiffStar_isContinuous {m n : ℕ} {η : RawCochain k (m + 1) n}
    (hη : IsContinuous η) : IsContinuous (ceDiffStar η) := by
  cases m with
  | zero => exact IsContinuous.zero
  | succ r =>
    rcases hη with ⟨N, hN⟩
    refine ⟨2 * N + 1, fun y ⟨p0, hp0⟩ => ?_⟩
    ext j
    simp only [ceDiffStar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => mul_eq_zero_of_right _ ?_)
    refine Finset.sum_eq_zero fun r1 hr1 => Finset.sum_eq_zero fun a _ =>
      Finset.sum_eq_zero fun b _ => mul_eq_zero_of_right _ ?_
    have hr1_lt : r1 < (y (σ 0)).2 := Finset.mem_range.mp hr1
    have hzero : η (Fin.cons (a, r1) (Fin.cons (b, (y (σ 0)).2 - 1 - r1)
        (fun t : Fin r => y (σ t.succ)))) = 0 := by
      apply hN
      by_cases h0 : σ 0 = p0
      · by_cases hbig : N ≤ r1
        · exact ⟨0, by simp [hbig]⟩
        · exact ⟨1, by simp [h0]; omega⟩
      · have hne : σ.symm p0 ≠ 0 := fun h => h0 (by rw [← h, Equiv.apply_symm_apply])
        obtain ⟨t, ht⟩ := Fin.eq_succ_of_ne_zero hne
        exact ⟨t.succ.succ, by
          simp only [Fin.cons_succ]
          have : σ t.succ = p0 := by rw [← ht, Equiv.apply_symm_apply]
          rw [this]; omega⟩
    simp [hzero]

lemma bCoeff_jacobi (X a0 a b : Sl2Gen) :
    ∑ c : Sl2Gen, (sl2Coeff X a0 c * bCoeff a b c -
      bCoeff c b a0 * sl2Coeff X c a -
      bCoeff a c a0 * sl2Coeff X c b) = 0 := by
  simp only [sum_sl2Gen]
  cases X <;> cases a0 <;> cases a <;> cases b <;> decide

lemma ceDiffStar_isSl2Invariant [CharZero k] {m n : ℕ} {η : RawCochain k (m + 1) n}
    (hinv : IsSl2Invariant η) : IsSl2Invariant (ceDiffStar η) := by
  cases m with
  | zero => exact IsSl2Invariant.zero
  | succ r =>
    intro X y
    simp only [ceDiffStar]
    rw [vAct_smul, vAct_sum]
    simp_rw [vAct_smul, vAct_sum, vAct_smul, hinv X]
    -- Rewrite `argAct X (ceDiffStar η) y` by moving `p = σ s` inside `∑ σ`!
    have hRHS : argAct X (ceDiffStar η) y =
        (-(2 * (r.factorial : k))⁻¹) •
          ∑ σ : Equiv.Perm (Fin (r + 1)), signK (k := k) σ •
            ∑ s : Fin (r + 1), ∑ g : Sl2Gen, (sl2Coeff X (y (σ s)).1 g : k) •
              ∑ r1 ∈ Finset.range (Function.update (y ∘ σ) s (g, (y (σ s)).2) 0).2,
                ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                  (bCoeff a b (Function.update (y ∘ σ) s (g, (y (σ s)).2) 0).1 : k) •
                  η (Fin.cons (a, r1)
                    (Fin.cons (b, (Function.update (y ∘ σ) s (g, (y (σ s)).2) 0).2 - 1 - r1)
                      (fun t : Fin r => Function.update (y ∘ σ) s (g, (y (σ s)).2) t.succ))) := by
      simp only [argAct, ceDiffStar]
      simp_rw [smul_comm _ (-(2 * (r.factorial : k))⁻¹), ← Finset.smul_sum]
      congr 1
      simp_rw [Finset.smul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [Finset.sum_comm, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun g _ => ?_
      have hupd : ∀ u : Fin (r + 1),
          Function.update y (σ s) (g, (y (σ s)).2) (σ u) =
            Function.update (y ∘ σ) s (g, (y (σ s)).2) u := by
        intro u
        by_cases h : u = s
        · subst h; simp
        · rw [Function.update_of_ne (fun heq => h (σ.injective heq)), Function.update_of_ne h]
          rfl
      simp_rw [hupd, smul_comm _ (signK (k := k) σ)]
    change _ = argAct X (ceDiffStar η) y
    rw [hRHS]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    set z : Fin (r + 1) → LoopGen := y ∘ σ
    rw [Fin.sum_univ_succ]
    -- Expand `s = 0` and `s = t.succ` on RHS, and `p = 0, 1, t.succ.succ` inside `argAct X η` on
    -- LHS!
    have hLHS : ∑ r1 ∈ Finset.range (z 0).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b (z 0).1 : k) •
            argAct X η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1)
              (fun t : Fin r => z t.succ))) =
        (∑ r1 ∈ Finset.range (z 0).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (∑ c : Sl2Gen, ((bCoeff c b (z 0).1 : k) * (sl2Coeff X c a : k) +
            (bCoeff a c (z 0).1 : k) * (sl2Coeff X c b : k))) •
            η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1)
              (fun t : Fin r => z t.succ)))) +
        (∑ t : Fin r, ∑ g : Sl2Gen, (sl2Coeff X (z t.succ).1 g : k) •
          ∑ r1 ∈ Finset.range (z 0).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b (z 0).1 : k) •
              η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1)
                (Function.update (fun u : Fin r => z u.succ) t (g, (z t.succ).2))))) := by
      -- Expand `argAct X η` into `p = 0`, `p = 1`, `p = t.succ.succ`!
      have harg : ∀ (r1 : ℕ) (a b : Sl2Gen),
          argAct X η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1)
              (fun t : Fin r => z t.succ))) =
          (∑ c : Sl2Gen, (sl2Coeff X a c : k) •
              η (Fin.cons (c, r1) (Fin.cons (b, (z 0).2 - 1 - r1) (fun t : Fin r => z t.succ)))) +
          (∑ c : Sl2Gen, (sl2Coeff X b c : k) •
              η (Fin.cons (a, r1) (Fin.cons (c, (z 0).2 - 1 - r1) (fun t : Fin r => z t.succ)))) +
          (∑ t : Fin r, ∑ g : Sl2Gen, (sl2Coeff X (z t.succ).1 g : k) •
              η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1)
                (Function.update (fun u : Fin r => z u.succ) t (g, (z t.succ).2))))) := by
        intro r1 a b
        simp only [argAct]
        rw [Fin.sum_univ_succ, Fin.sum_univ_succ, ← add_assoc]
        congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            have : Function.update (Fin.cons (α := fun _ => LoopGen) (a, r1)
                (Fin.cons (α := fun _ => LoopGen) (b, (z 0).2 - 1 - r1)
                (fun t : Fin r => z t.succ))) 0 (c, r1) =
                Fin.cons (α := fun _ => LoopGen) (c, r1)
                  (Fin.cons (α := fun _ => LoopGen) (b, (z 0).2 - 1 - r1)
                    (fun t : Fin r => z t.succ)) := by
              funext u; refine Fin.cases (by simp) (fun _ => by simp) u
            simp only [Fin.cons_zero]
            rw [this]
          · refine Finset.sum_congr rfl fun c _ => ?_
            congr 1
            have : Function.update (Fin.cons (α := fun _ => LoopGen) (a, r1)
                (Fin.cons (α := fun _ => LoopGen) (b, (z 0).2 - 1 - r1)
                (fun t : Fin r => z t.succ))) 1 (c, (z 0).2 - 1 - r1) =
                Fin.cons (α := fun _ => LoopGen) (a, r1)
                  (Fin.cons (α := fun _ => LoopGen) (c, (z 0).2 - 1 - r1)
                    (fun t : Fin r => z t.succ)) := by
              funext u
              refine Fin.cases (by rw [Function.update_of_ne Fin.zero_ne_one]; rfl)
                (fun v => Fin.cases (by simp)
                  (fun w => by
                    rw [Function.update_of_ne (by
                      intro h; have := congrArg Fin.val h; simp at this)]
                    rfl) v) u
            simp only [Fin.cons_succ, Fin.cons_zero]
            rw [Fin.succ_zero_eq_one, this]
        · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => ?_
          congr 1
          have : Function.update (Fin.cons (α := fun _ => LoopGen) (a, r1)
              (Fin.cons (α := fun _ => LoopGen) (b, (z 0).2 - 1 - r1)
              (fun u : Fin r => z u.succ))) t.succ.succ (g, (z t.succ).2) =
              Fin.cons (α := fun _ => LoopGen) (a, r1)
                (Fin.cons (α := fun _ => LoopGen) (b, (z 0).2 - 1 - r1)
                  (Function.update (fun u : Fin r => z u.succ) t (g, (z t.succ).2))) := by
            funext u
            refine Fin.cases (by rw [Function.update_of_ne (Fin.succ_ne_zero _).symm]; rfl)
              (fun v => Fin.cases
                (by
                  rw [Function.update_of_ne (by intro h; have := congrArg Fin.val h; simp at this)]
                  rfl)
                (fun w => ?_) v) u
            by_cases hw : w = t
            · subst hw; simp
            · rw [Function.update_of_ne (Fin.succ_injective _ |>.ne
              (Fin.succ_injective _ |>.ne hw)),
                Fin.cons_succ, Fin.cons_succ, Fin.cons_succ, Fin.cons_succ,
                Function.update_of_ne hw]
          simp only [Fin.cons_succ]
          rw [this]
      simp_rw [harg, smul_add, Finset.sum_add_distrib]
      congr 1
      · rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun r1 _ => ?_
        -- Reindex `(a, c) ↦ (c, a)` in first sum and `(b, c) ↦ (c, b)` in second sum!
        have hA : ∑ a : Sl2Gen, ∑ b : Sl2Gen, (bCoeff a b (z 0).1 : k) •
            ∑ c : Sl2Gen, (sl2Coeff X a c : k) •
              η (Fin.cons (c, r1) (Fin.cons (b, (z 0).2 - 1 - r1) (fun t : Fin r => z t.succ))) =
          ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (∑ c : Sl2Gen, (bCoeff c b (z 0).1 : k) * (sl2Coeff X c a : k)) •
              η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1) (fun t : Fin r => z t.succ)))
                := by
          simp_rw [Finset.smul_sum, smul_smul]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_smul]
        have hB : ∑ a : Sl2Gen, ∑ b : Sl2Gen, (bCoeff a b (z 0).1 : k) •
            ∑ c : Sl2Gen, (sl2Coeff X b c : k) •
              η (Fin.cons (a, r1) (Fin.cons (c, (z 0).2 - 1 - r1) (fun t : Fin r => z t.succ))) =
          ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (∑ c : Sl2Gen, (bCoeff a c (z 0).1 : k) * (sl2Coeff X c b : k)) •
              η (Fin.cons (a, r1) (Fin.cons (b, (z 0).2 - 1 - r1) (fun t : Fin r => z t.succ)))
                := by
          simp_rw [Finset.smul_sum, smul_smul]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [Finset.sum_smul]
        rw [hA, hB, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [← add_smul, ← Finset.sum_add_distrib]
      · -- Move `∑ t, ∑ g` outside `∑ r1, ∑ a, ∑ b` pointwise at `j`!
        ext j
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        conv_rhs => arg 2; ext t; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r1 _ => ?_
        conv_rhs => arg 2; ext t; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => arg 2; ext t; rw [Finset.sum_comm]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => by ring
    simp only [z, Function.comp_apply] at hLHS
    rw [hLHS]
    apply congrArg₂ (· + ·)
    · -- Match `s = 0` via `bCoeff_jacobi`!
      have hsucc : ∀ t : Fin r, t.succ ≠ (0 : Fin (r + 1)) := Fin.succ_ne_zero
      simp_rw [Function.update_self, Function.update_of_ne (hsucc _)]
      simp_rw [Finset.smul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r1 _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp_rw [smul_smul]
      rw [← Finset.sum_smul]
      congr 1
      have hbj : (∑ c : Sl2Gen, ((sl2Coeff X (z 0).1 c : k) * (bCoeff a b c : k) -
          (bCoeff c b (z 0).1 : k) * (sl2Coeff X c a : k) -
          (bCoeff a c (z 0).1 : k) * (sl2Coeff X c b : k))) = 0 := by
        exact_mod_cast bCoeff_jacobi X (z 0).1 a b
      have hEq : ∑ c : Sl2Gen, ((bCoeff c b (z 0).1 : k) * (sl2Coeff X c a : k) +
            (bCoeff a c (z 0).1 : k) * (sl2Coeff X c b : k)) -
          ∑ c : Sl2Gen, (sl2Coeff X (z 0).1 c : k) * (bCoeff a b c : k) = 0 := by
        rw [← Finset.sum_sub_distrib, show (0 : k) = -0 from neg_zero.symm, ← hbj,
          ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun c _ => by ring
      exact sub_eq_zero.mp hEq
    · -- Match `s = t.succ`!
      refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun g _ => ?_
      have h0ne : (0 : Fin (r + 1)) ≠ t.succ := (Fin.succ_ne_zero t).symm
      rw [Function.update_of_ne h0ne]
      congr 1
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      congr 4
      funext u
      by_cases hu : u = t
      · subst hu; simp
      · rw [Function.update_of_ne hu, Function.update_of_ne (Fin.succ_injective _ |>.ne hu)]
        rfl

lemma ceDiffStar_isInvCochain [CharZero k] {m n : ℕ} {η : RawCochain k (m + 1) n}
    (hη : IsInvCochain η) : IsInvCochain (ceDiffStar η) :=
  ⟨ceDiffStar_isAlternating η, ceDiffStar_isContinuous hη.2.1, ceDiffStar_isSl2Invariant hη.2.2⟩

/-- Combine `τ₁ : Perm (Fin i)` and `τ₂ : Perm (Fin j)` into `Perm (Fin (i + j))`. -/
def sumPerm {i j : ℕ} (τ₁ : Equiv.Perm (Fin i)) (τ₂ : Equiv.Perm (Fin j)) :
    Equiv.Perm (Fin (i + j)) :=
  finSumFinEquiv.symm.trans ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)

lemma sumPerm_castAdd {i j : ℕ} (τ₁ : Equiv.Perm (Fin i)) (τ₂ : Equiv.Perm (Fin j)) (a : Fin i) :
    sumPerm τ₁ τ₂ (Fin.castAdd j a) = Fin.castAdd j (τ₁ a) := by
  simp [sumPerm]

lemma sumPerm_natAdd {i j : ℕ} (τ₁ : Equiv.Perm (Fin i)) (τ₂ : Equiv.Perm (Fin j)) (b : Fin j) :
    sumPerm τ₁ τ₂ (Fin.natAdd i b) = Fin.natAdd i (τ₂ b) := by
  simp [sumPerm]

lemma sign_sumPerm {i j : ℕ} (τ₁ : Equiv.Perm (Fin i)) (τ₂ : Equiv.Perm (Fin j)) :
    (signK (k := k) (sumPerm τ₁ τ₂)) = signK τ₁ * signK τ₂ := by
  unfold sumPerm signK
  have h1 : Equiv.Perm.sign (finSumFinEquiv.symm.trans
    ((Equiv.sumCongr τ₁ τ₂).trans finSumFinEquiv)) =
      Equiv.Perm.sign (Equiv.sumCongr τ₁ τ₂) := by
    have := Equiv.Perm.sign_permCongr finSumFinEquiv (Equiv.sumCongr τ₁ τ₂)
    exact this
  rw [h1, Equiv.Perm.sign_sumCongr]
  simp

/-- Permutation-averaged `cupRaw`. -/
def cupPerm {i j m n : ℕ} (ω : RawCochain k i m) (η : RawCochain k j n) :
    RawCochain k (i + j) (m + n) :=
  fun x => ((i.factorial * j.factorial : ℕ) : k)⁻¹ •
    ∑ σ : Equiv.Perm (Fin (i + j)), signK (k := k) σ •
      symProd k m n (ω (fun a => x (σ (Fin.castAdd j a))))
        (η (fun b => x (σ (Fin.natAdd i b))))

/-- Every permutation of `Fin (i + j)` factors uniquely as `σ_sh * sumPerm τ₁ τ₂`
with `IsShuffle i j σ_sh`. -/
private lemma shuffleEquiv_bijective (i j : ℕ) :
    Function.Bijective
      (fun (p : {σ : Equiv.Perm (Fin (i + j)) // IsShuffle i j σ} ×
        (Equiv.Perm (Fin i) × Equiv.Perm (Fin j))) => p.1.1 * sumPerm p.2.1 p.2.2) := by
  classical
  constructor
  · -- Injectivity
    rintro ⟨⟨σ₁, hσ₁⟩, ⟨τ₁, ρ₁⟩⟩ ⟨⟨σ₂, hσ₂⟩, ⟨τ₂, ρ₂⟩⟩ heq
    have hS1 : Finset.univ.image (fun a : Fin i => σ₁ (Fin.castAdd j a)) =
        Finset.univ.image (fun a : Fin i => σ₂ (Fin.castAdd j a)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        refine ⟨τ₂ (τ₁.symm a), ?_⟩
        have h := Equiv.Perm.congr_fun heq (Fin.castAdd j (τ₁.symm a))
        simpa [sumPerm_castAdd] using h.symm
      · rintro ⟨a, rfl⟩
        refine ⟨τ₁ (τ₂.symm a), ?_⟩
        have h := Equiv.Perm.congr_fun heq (Fin.castAdd j (τ₂.symm a))
        simpa [sumPerm_castAdd] using h
    have hS2 : Finset.univ.image (fun b : Fin j => σ₁ (Fin.natAdd i b)) =
        Finset.univ.image (fun b : Fin j => σ₂ (Fin.natAdd i b)) := by
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨b, rfl⟩
        refine ⟨ρ₂ (ρ₁.symm b), ?_⟩
        have h := Equiv.Perm.congr_fun heq (Fin.natAdd i (ρ₁.symm b))
        simpa [sumPerm_natAdd] using h.symm
      · rintro ⟨b, rfl⟩
        refine ⟨ρ₁ (ρ₂.symm b), ?_⟩
        have h := Equiv.Perm.congr_fun heq (Fin.natAdd i (ρ₂.symm b))
        simpa [sumPerm_natAdd] using h
    -- Two strictly increasing functions `Fin i → Fin (i + j)` with the same range are equal!
    have hstrict_eq : ∀ {r : ℕ} (f g : Fin r → Fin (i + j)),
        StrictMono f → StrictMono g →
        Finset.univ.image f = Finset.univ.image g → f = g := by
      intro r f g hf hg himg
      have hcard : (Finset.univ.image f).card = r := by
        rw [Finset.card_image_of_injective _ hf.injective, Finset.card_univ, Fintype.card_fin]
      have hf_iso : f = ⇑((Finset.univ.image f).orderEmbOfFin hcard) :=
        Finset.orderEmbOfFin_unique hcard
          (fun x => Finset.mem_image_of_mem f (Finset.mem_univ x)) hf
      have hg_iso : g = ⇑((Finset.univ.image f).orderEmbOfFin hcard) :=
        Finset.orderEmbOfFin_unique hcard
          (fun x => by rw [himg]; exact Finset.mem_image_of_mem g (Finset.mem_univ x)) hg
      exact hf_iso.trans hg_iso.symm
    have hσ_left : (fun a : Fin i => σ₁ (Fin.castAdd j a)) =
        (fun a : Fin i => σ₂ (Fin.castAdd j a)) :=
      hstrict_eq _ _ hσ₁.1 hσ₂.1 hS1
    have hσ_right : (fun b : Fin j => σ₁ (Fin.natAdd i b)) =
        (fun b : Fin j => σ₂ (Fin.natAdd i b)) :=
      hstrict_eq _ _ hσ₁.2 hσ₂.2 hS2
    have hσeq : σ₁ = σ₂ :=
      Equiv.ext fun t =>
        Fin.addCases (fun a => congrFun hσ_left a) (fun b => congrFun hσ_right b) t
    subst hσeq
    have hsum : sumPerm τ₁ ρ₁ = sumPerm τ₂ ρ₂ := mul_left_cancel heq
    have hτ : τ₁ = τ₂ := by
      ext a
      have := Equiv.Perm.congr_fun hsum (Fin.castAdd j a)
      simp only [sumPerm_castAdd] at this
      exact congrArg Fin.val (Fin.castAdd_injective i j this)
    have hρ : ρ₁ = ρ₂ := by
      ext b
      have := Equiv.Perm.congr_fun hsum (Fin.natAdd i b)
      simp only [sumPerm_natAdd] at this
      exact congrArg Fin.val (Fin.natAdd_injective j i this)
    subst hτ; subst hρ; rfl
  · -- Surjectivity
    intro σ
    set S₁ : Finset (Fin (i + j)) := Finset.univ.image (fun a : Fin i => σ (Fin.castAdd j a))
    set S₂ : Finset (Fin (i + j)) := Finset.univ.image (fun b : Fin j => σ (Fin.natAdd i b))
    have hc1 : S₁.card = i := by
      change (Finset.univ.image (fun a : Fin i => σ (Fin.castAdd j a))).card = i
      rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.castAdd_injective i j (σ.injective h)),
        Finset.card_univ, Fintype.card_fin]
    have hc2 : S₂.card = j := by
      change (Finset.univ.image (fun b : Fin j => σ (Fin.natAdd i b))).card = j
      rw [Finset.card_image_of_injective _ (fun _ _ h => Fin.natAdd_injective j i (σ.injective h)),
        Finset.card_univ, Fintype.card_fin]
    set e1 := S₁.orderEmbOfFin hc1
    set e2 := S₂.orderEmbOfFin hc2
    have hdisj : Disjoint S₁ S₂ := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      rcases Finset.mem_image.mp hy1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hy2 with ⟨b, _, hab⟩
      have := σ.injective hab
      have hval := congrArg Fin.val this
      simp at hval; omega
    set f : Fin (i + j) → Fin (i + j) := Fin.addCases (fun a => e1 a) (fun b => e2 b)
    have hfinj : Function.Injective f := by
      intro x y
      refine Fin.addCases
        (fun a1 => Fin.addCases (fun a2 hxy => ?_) (fun b2 hxy => ?_) y)
        (fun b1 => Fin.addCases (fun a2 hxy => ?_) (fun b2 hxy => ?_) y) x
      · simp only [f, Fin.addCases_left] at hxy
        rw [e1.injective hxy]
      · simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy
        exfalso
        have h1 : e1 a1 ∈ S₁ := Finset.orderEmbOfFin_mem S₁ hc1 a1
        have h2 : e2 b2 ∈ S₂ := Finset.orderEmbOfFin_mem S₂ hc2 b2
        rw [hxy] at h1
        exact Finset.disjoint_left.mp hdisj h1 h2
      · simp only [f, Fin.addCases_left, Fin.addCases_right] at hxy
        exfalso
        have h1 : e1 a2 ∈ S₁ := Finset.orderEmbOfFin_mem S₁ hc1 a2
        have h2 : e2 b1 ∈ S₂ := Finset.orderEmbOfFin_mem S₂ hc2 b1
        rw [← hxy] at h1
        exact Finset.disjoint_left.mp hdisj h1 h2
      · simp only [f, Fin.addCases_right] at hxy
        rw [e2.injective hxy]
    set σ_sh : Equiv.Perm (Fin (i + j)) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
    have hsh : IsShuffle i j σ_sh := by
      constructor
      · intro a b hab; simp only [σ_sh, Equiv.ofBijective_apply, f, Fin.addCases_left]
        exact e1.strictMono hab
      · intro a b hab; simp only [σ_sh, Equiv.ofBijective_apply, f, Fin.addCases_right]
        exact e2.strictMono hab
    -- Build τ₁ and τ₂ from `σ_sh⁻¹ * σ`!
    set ρ := σ_sh⁻¹ * σ
    have hρ1 : ∀ a : Fin i, ∃ a' : Fin i, ρ (Fin.castAdd j a) = Fin.castAdd j a' := by
      intro a
      have hm : σ (Fin.castAdd j a) ∈ S₁ := Finset.mem_image_of_mem _ (Finset.mem_univ a)
      have hr : σ (Fin.castAdd j a) ∈ Set.range e1 := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      rcases hr with ⟨a', ha'⟩
      refine ⟨a', ?_⟩
      change σ_sh.symm (σ (Fin.castAdd j a)) = Fin.castAdd j a'
      rw [Equiv.symm_apply_eq]
      simp [σ_sh, f, ha']
    have hρ2 : ∀ b : Fin j, ∃ b' : Fin j, ρ (Fin.natAdd i b) = Fin.natAdd i b' := by
      intro b
      have hm : σ (Fin.natAdd i b) ∈ S₂ := Finset.mem_image_of_mem _ (Finset.mem_univ b)
      have hr : σ (Fin.natAdd i b) ∈ Set.range e2 := by
        rw [Finset.range_orderEmbOfFin]; exact hm
      rcases hr with ⟨b', hb'⟩
      refine ⟨b', ?_⟩
      change σ_sh.symm (σ (Fin.natAdd i b)) = Fin.natAdd i b'
      rw [Equiv.symm_apply_eq]
      simp [σ_sh, f, hb']
    set g1 : Fin i → Fin i := fun a => Classical.choose (hρ1 a)
    set g2 : Fin j → Fin j := fun b => Classical.choose (hρ2 b)
    have hg1 : Function.Injective g1 := by
      intro a1 a2 h
      dsimp only [g1] at h
      have h1 := Classical.choose_spec (hρ1 a1)
      have h2 := Classical.choose_spec (hρ1 a2)
      rw [h] at h1
      exact Fin.castAdd_injective i j (ρ.injective (h1.trans h2.symm))
    have hg2 : Function.Injective g2 := by
      intro b1 b2 h
      dsimp only [g2] at h
      have h1 := Classical.choose_spec (hρ2 b1)
      have h2 := Classical.choose_spec (hρ2 b2)
      rw [h] at h1
      exact Fin.natAdd_injective j i (ρ.injective (h1.trans h2.symm))
    set τ₁ : Equiv.Perm (Fin i) := Equiv.ofBijective g1 (Finite.injective_iff_bijective.mp hg1)
    set τ₂ : Equiv.Perm (Fin j) := Equiv.ofBijective g2 (Finite.injective_iff_bijective.mp hg2)
    refine ⟨⟨⟨σ_sh, hsh⟩, ⟨τ₁, τ₂⟩⟩, ?_⟩
    have hsum : sumPerm τ₁ τ₂ = ρ := by
      refine Equiv.ext fun t => ?_
      refine Fin.addCases (fun a => ?_) (fun b => ?_) t
      · rw [sumPerm_castAdd]
        exact (Classical.choose_spec (hρ1 a)).symm
      · rw [sumPerm_natAdd]
        exact (Classical.choose_spec (hρ2 b)).symm
    dsimp only
    rw [hsum]
    simp [ρ]

noncomputable def shuffleEquiv (i j : ℕ) :
    {σ : Equiv.Perm (Fin (i + j)) // IsShuffle i j σ} ×
      (Equiv.Perm (Fin i) × Equiv.Perm (Fin j)) ≃ Equiv.Perm (Fin (i + j)) :=
  Equiv.ofBijective (fun p => p.1.1 * sumPerm p.2.1 p.2.2) (shuffleEquiv_bijective i j)

lemma cupRaw_eq_perm [CharZero k] {i j m n : ℕ}
    (ω : RawCochain k i m) (η : RawCochain k j n)
    (hω : IsAlternating ω) (hη : IsAlternating η) :
    cupRaw ω η = cupPerm ω η := by
  ext x c
  symm
  unfold cupPerm
  rw [← Equiv.sum_comp (shuffleEquiv i j), Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hinner : ∀ s : {σ : Equiv.Perm (Fin (i + j)) // IsShuffle i j σ},
      ∑ p : Equiv.Perm (Fin i) × Equiv.Perm (Fin j),
        signK (k := k) (shuffleEquiv i j (s, p)) *
          symProd k m n (ω (fun a => x (shuffleEquiv i j (s, p) (Fin.castAdd j a))))
            (η (fun b => x (shuffleEquiv i j (s, p) (Fin.natAdd i b)))) c =
      ((i.factorial * j.factorial : ℕ) : k) *
        (signK (k := k) s.1 *
          symProd k m n (ω (fun a => x (s.1 (Fin.castAdd j a))))
            (η (fun b => x (s.1 (Fin.natAdd i b)))) c) := by
    intro ⟨σ_sh, hsh⟩
    have hterm : ∀ p : Equiv.Perm (Fin i) × Equiv.Perm (Fin j),
        signK (k := k) (shuffleEquiv i j (⟨σ_sh, hsh⟩, p)) *
          symProd k m n (ω (fun a => x (shuffleEquiv i j (⟨σ_sh, hsh⟩, p) (Fin.castAdd j a))))
            (η (fun b => x (shuffleEquiv i j (⟨σ_sh, hsh⟩, p) (Fin.natAdd i b)))) c =
        signK (k := k) σ_sh *
          symProd k m n (ω (fun a => x (σ_sh (Fin.castAdd j a))))
            (η (fun b => x (σ_sh (Fin.natAdd i b)))) c := by
      intro ⟨τ₁, τ₂⟩
      have heval : shuffleEquiv i j (⟨σ_sh, hsh⟩, (τ₁, τ₂)) = σ_sh * sumPerm τ₁ τ₂ := rfl
      rw [heval, signK_mul, sign_sumPerm]
      have h1 : (fun a : Fin i => x ((σ_sh * sumPerm τ₁ τ₂) (Fin.castAdd j a))) =
          (fun a : Fin i => x (σ_sh (Fin.castAdd j a))) ∘ τ₁ := by
        funext a; simp [sumPerm_castAdd]
      have h2 : (fun b : Fin j => x ((σ_sh * sumPerm τ₁ τ₂) (Fin.natAdd i b))) =
          (fun b : Fin j => x (σ_sh (Fin.natAdd i b))) ∘ τ₂ := by
        funext b; simp [sumPerm_natAdd]
      rw [h1, h2, hω.1, hη.1, symProd_smul_left, symProd_smul_right]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hs1 : signK (k := k) τ₁ * signK τ₁ = 1 := signK_mul_self τ₁
      have hs2 : signK (k := k) τ₂ * signK τ₂ = 1 := signK_mul_self τ₂
      calc signK (k := k) σ_sh * (signK τ₁ * signK τ₂) *
            (signK τ₁ * (signK τ₂ * symProd k m n (ω (fun a => x (σ_sh (Fin.castAdd j a))))
              (η (fun b => x (σ_sh (Fin.natAdd i b)))) c))
          = signK σ_sh * ((signK τ₁ * signK τ₁) * (signK τ₂ * signK τ₂)) *
              symProd k m n (ω (fun a => x (σ_sh (Fin.castAdd j a))))
                (η (fun b => x (σ_sh (Fin.natAdd i b)))) c := by ring
        _ = signK σ_sh * symProd k m n (ω (fun a => x (σ_sh (Fin.castAdd j a))))
              (η (fun b => x (σ_sh (Fin.natAdd i b)))) c := by rw [hs1, hs2]; ring
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
  simp_rw [hinner, ← Finset.mul_sum]
  have hfac : ((i.factorial * j.factorial : ℕ) : k) ≠ 0 :=
    Nat.cast_ne_zero.mpr (mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero j))
  rw [inv_mul_cancel_left₀ hfac]
  simp only [cupRaw, Finset.sum_apply]
  have hsub :
      ∑ s : {σ : Equiv.Perm (Fin (i + j)) // IsShuffle i j σ},
        signK (k := k) s.1 *
          symProd k m n (ω (fun a => x (s.1 (Fin.castAdd j a))))
            (η (fun b => x (s.1 (Fin.natAdd i b)))) c =
      ∑ σ ∈ Finset.univ.filter (IsShuffle i j),
        signK (k := k) σ *
          symProd k m n (ω (fun a => x (σ (Fin.castAdd j a))))
            (η (fun b => x (σ (Fin.natAdd i b)))) c := by
    rw [Finset.sum_subtype (Finset.univ.filter (IsShuffle i j)) (p := IsShuffle i j)
      (fun _ => by simp)]
  rw [hsub, Finset.sum_filter]
  refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [signK]

lemma cupRaw_isAlternating [CharZero k] {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsAlternating ω) (hη : IsAlternating η) :
    IsAlternating (cupRaw ω η) := by
  rw [cupRaw_eq_perm ω η hω hη]
  exact isAlternating_of_permAvg ((i.factorial * j.factorial : ℕ) : k)⁻¹
    (fun y => symProd k m n (ω (fun a => y (Fin.castAdd j a))) (η (fun b => y (Fin.natAdd i b))))

lemma cupRaw_isContinuous {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsContinuous ω) (hη : IsContinuous η) :
    IsContinuous (cupRaw ω η) := by
  rcases hω with ⟨N₁, hN₁⟩
  rcases hη with ⟨N₂, hN₂⟩
  refine ⟨max N₁ N₂, fun x ⟨p, hp⟩ => ?_⟩
  ext c
  simp only [cupRaw, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    have := Fin.addCases (motive := fun q => σ.symm p = q →
        symProd k m n (ω (fun a => x (σ (Fin.castAdd j a))))
          (η (fun b => x (σ (Fin.natAdd i b)))) c = 0)
      (fun a ha => by
        have h0 : ω (fun a => x (σ (Fin.castAdd j a))) = 0 :=
          hN₁ _ ⟨a, by
            have : σ (Fin.castAdd j a) = p := by rw [← ha, Equiv.apply_symm_apply]
            rw [this]; exact le_trans (le_max_left _ _) hp⟩
        simp [h0, symProd_zero_left])
      (fun b hb => by
        have h0 : η (fun b => x (σ (Fin.natAdd i b))) = 0 :=
          hN₂ _ ⟨b, by
            have : σ (Fin.natAdd i b) = p := by rw [← hb, Equiv.apply_symm_apply]
            rw [this]; exact le_trans (le_max_right _ _) hp⟩
        simp [h0, symProd_zero_right])
      (σ.symm p) rfl
    exact this
  · rfl

lemma cupRaw_isSl2Invariant {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsSl2Invariant ω) (hη : IsSl2Invariant η) :
    IsSl2Invariant (cupRaw ω η) := by
  intro X x
  simp only [cupRaw]
  rw [vAct_sum]
  have hL : ∑ σ : Equiv.Perm (Fin (i + j)),
        vAct k (m + n) X (if IsShuffle i j σ then
          signK (k := k) σ • symProd k m n (ω (fun a => x (σ (Fin.castAdd j a))))
            (η (fun b => x (σ (Fin.natAdd i b))))
        else 0) =
      ∑ σ : Equiv.Perm (Fin (i + j)),
        if IsShuffle i j σ then
          signK (k := k) σ •
            (symProd k m n (argAct X ω (fun a => x (σ (Fin.castAdd j a))))
              (η (fun b => x (σ (Fin.natAdd i b)))) +
             symProd k m n (ω (fun a => x (σ (Fin.castAdd j a))))
              (argAct X η (fun b => x (σ (Fin.natAdd i b)))))
        else 0 := by
    refine Finset.sum_congr rfl fun σ _ => ?_
    split_ifs
    · rw [vAct_smul, symProd_equivariant, hω X, hη X]
    · exact vAct_zero _ _
  rw [hL]
  -- Expand `argAct X (cupRaw ω η) x` and reindex `p = σ s` inside `∑ σ`!
  symm
  simp only [argAct, cupRaw]
  have hR : ∑ p : Fin (i + j), ∑ c : Sl2Gen, (sl2Coeff X (x p).1 c : k) •
        ∑ σ : Equiv.Perm (Fin (i + j)),
          (if IsShuffle i j σ then
            signK (k := k) σ •
              symProd k m n
                (ω (fun a => Function.update x p (c, (x p).2) (σ (Fin.castAdd j a))))
                (η (fun b => Function.update x p (c, (x p).2) (σ (Fin.natAdd i b))))
          else 0) =
      ∑ σ : Equiv.Perm (Fin (i + j)),
        if IsShuffle i j σ then
          signK (k := k) σ •
            ∑ s : Fin (i + j), ∑ c : Sl2Gen, (sl2Coeff X (x (σ s)).1 c : k) •
              symProd k m n
                (ω (fun a => Function.update (x ∘ σ) s (c, (x (σ s)).2) (Fin.castAdd j a)))
                (η (fun b => Function.update (x ∘ σ) s (c, (x (σ s)).2) (Fin.natAdd i b)))
        else 0 := by
    simp_rw [Finset.smul_sum]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ => ?_
    by_cases hsh : IsShuffle i j σ
    · simp_rw [if_pos hsh]
      rw [Finset.sum_comm, ← Equiv.sum_comp σ]
      refine Finset.sum_congr rfl fun s _ => ?_
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_comm]
      congr 1
      have hupd : ∀ u : Fin (i + j),
          Function.update x (σ s) (c, (x (σ s)).2) (σ u) =
            Function.update (x ∘ σ) s (c, (x (σ s)).2) u := by
        intro u
        by_cases h : u = s
        · subst h; simp
        · rw [Function.update_of_ne (fun heq => h (σ.injective heq)), Function.update_of_ne h]; rfl
      simp_rw [hupd]
    · simp_rw [if_neg hsh]; simp
  rw [hR]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · congr 1
    rw [Fin.sum_univ_add]
    congr 1
    · -- First `i` indices `s = Fin.castAdd j a0`
      -- Pull sums out of `symProd` on left!
      have hleft : ∀ (f : Fin i → V k m) (v : V k n),
          symProd k m n (∑ a0 : Fin i, f a0) v = ∑ a0 : Fin i, symProd k m n (f a0) v := by
        intro f v; ext t
        simp only [symProd, Finset.sum_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
        · simp
      have hleft3 : ∀ (f : Sl2Gen → V k m) (v : V k n),
          symProd k m n (∑ c : Sl2Gen, f c) v = ∑ c : Sl2Gen, symProd k m n (f c) v := by
        intro f v; ext t
        simp only [symProd, Finset.sum_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [Finset.sum_mul]
        · simp
      rw [hleft]
      refine Finset.sum_congr rfl fun a0 _ => ?_
      rw [hleft3]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [symProd_smul_left]
      congr 1
      have h1 : (fun a : Fin i => Function.update (x ∘ σ) (Fin.castAdd j a0)
            (c, (x (σ (Fin.castAdd j a0))).2) (Fin.castAdd j a)) =
          Function.update (fun a : Fin i => x (σ (Fin.castAdd j a))) a0
            (c, (x (σ (Fin.castAdd j a0))).2) := by
        funext a
        by_cases h : a = a0
        · subst h; simp
        · rw [Function.update_of_ne (Fin.castAdd_injective i j |>.ne h),
            Function.update_of_ne h]; rfl
      have h2 : (fun b : Fin j => Function.update (x ∘ σ) (Fin.castAdd j a0)
            (c, (x (σ (Fin.castAdd j a0))).2) (Fin.natAdd i b)) =
          fun b : Fin j => x (σ (Fin.natAdd i b)) := by
        funext b
        rw [Function.update_of_ne]
        · rfl
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
      rw [h1, h2]
    · -- Last `j` indices `s = Fin.natAdd i b0`
      have hright : ∀ (u : V k m) (f : Fin j → V k n),
          symProd k m n u (∑ b0 : Fin j, f b0) = ∑ b0 : Fin j, symProd k m n u (f b0) := by
        intro u f; ext t
        simp only [symProd, Finset.sum_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      have hright3 : ∀ (u : V k m) (f : Sl2Gen → V k n),
          symProd k m n u (∑ c : Sl2Gen, f c) = ∑ c : Sl2Gen, symProd k m n u (f c) := by
        intro u f; ext t
        simp only [symProd, Finset.sum_apply]
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs
        · rw [Finset.mul_sum]
        · simp
      rw [hright]
      refine Finset.sum_congr rfl fun b0 _ => ?_
      rw [hright3]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [symProd_smul_right]
      congr 1
      have h1 : (fun a : Fin i => Function.update (x ∘ σ) (Fin.natAdd i b0)
            (c, (x (σ (Fin.natAdd i b0))).2) (Fin.castAdd j a)) =
          fun a : Fin i => x (σ (Fin.castAdd j a)) := by
        funext a
        rw [Function.update_of_ne]
        · rfl
        · intro heq; have := congrArg Fin.val heq; simp at this; omega
      have h2 : (fun b : Fin j => Function.update (x ∘ σ) (Fin.natAdd i b0)
            (c, (x (σ (Fin.natAdd i b0))).2) (Fin.natAdd i b)) =
          Function.update (fun b : Fin j => x (σ (Fin.natAdd i b))) b0
            (c, (x (σ (Fin.natAdd i b0))).2) := by
        funext b
        by_cases h : b = b0
        · subst h; simp
        · rw [Function.update_of_ne (Fin.natAdd_injective j i |>.ne h),
            Function.update_of_ne h]; rfl
      rw [h1, h2]
  · rfl

lemma cupRaw_isInvCochain [CharZero k] {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsInvCochain ω) (hη : IsInvCochain η) :
    IsInvCochain (cupRaw ω η) :=
  ⟨cupRaw_isAlternating hω.1 hη.1, cupRaw_isContinuous hω.2.1 hη.2.1,
    cupRaw_isSl2Invariant hω.2.2 hη.2.2⟩

lemma cupRaw_add_left {i j m n : ℕ} (ω₁ ω₂ : RawCochain k i m) (η : RawCochain k j n) :
    cupRaw (ω₁ + ω₂) η = cupRaw ω₁ η + cupRaw ω₂ η := by
  ext x c
  simp only [cupRaw, Pi.add_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [symProd_add_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp

lemma cupRaw_add_right {i j m n : ℕ} (ω : RawCochain k i m) (η₁ η₂ : RawCochain k j n) :
    cupRaw ω (η₁ + η₂) = cupRaw ω η₁ + cupRaw ω η₂ := by
  ext x c
  simp only [cupRaw, Pi.add_apply, Finset.sum_apply]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [symProd_add_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  · simp

lemma cupRaw_smul_left {i j m n : ℕ} (r : k) (ω : RawCochain k i m) (η : RawCochain k j n) :
    cupRaw (r • ω) η = r • cupRaw ω η := by
  ext x c
  simp only [cupRaw, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [symProd_smul_left, Pi.smul_apply, smul_eq_mul]; ring
  · simp

lemma cupRaw_smul_right {i j m n : ℕ} (r : k) (ω : RawCochain k i m) (η : RawCochain k j n) :
    cupRaw ω (r • η) = r • cupRaw ω η := by
  ext x c
  simp only [cupRaw, Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  split_ifs
  · simp only [symProd_smul_right, Pi.smul_apply, smul_eq_mul]; ring
  · simp

/-- Cast a cochain along a degree equality `a = b`. -/
def castCochain {a b n : ℕ} (h : a = b) (ω : RawCochain k a n) : RawCochain k b n :=
  fun x => ω (x ∘ Fin.cast h)

lemma castCochain_zero {a b n : ℕ} (h : a = b) :
    castCochain h (0 : RawCochain k a n) = 0 := by
  subst h; rfl

lemma castCochain_isInvCochain {a b n : ℕ} (h : a = b) {ω : RawCochain k a n}
    (hω : IsInvCochain ω) : IsInvCochain (castCochain h ω) := by
  subst h; exact hω

lemma ceDiffRaw_castCochain {a b n : ℕ} (h : a = b) (ω : RawCochain k a n) :
    ceDiffRaw (castCochain h ω) = castCochain (congrArg (· + 1) h) (ceDiffRaw ω) := by
  subst h; rfl

omit [Field k] in
lemma castCochain_symm_cancel {a b n : ℕ} (h : a = b) (ω : RawCochain k a n) :
    castCochain h.symm (castCochain h ω) = ω := by
  subst h; rfl

lemma isShuffle_zero_left (j : ℕ) (σ : Equiv.Perm (Fin (0 + j))) :
    IsShuffle 0 j σ ↔ σ = 1 := by
  constructor
  · rintro ⟨_, h2⟩
    have hsm : StrictMono σ := fun a b hab => by
      have ha : (Fin.natAdd 0 (⟨a.1, by omega⟩ : Fin j)) = a := Fin.ext (by simp)
      have hb : (Fin.natAdd 0 (⟨b.1, by omega⟩ : Fin j)) = b := Fin.ext (by simp)
      rw [← ha, ← hb]
      exact h2 ⟨a.1, by omega⟩ ⟨b.1, by omega⟩ hab
    have hcard : (Finset.univ : Finset (Fin (0 + j))).card = 0 + j := by simp
    have h1 := Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) hsm
    have h2' := Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) strictMono_id
    exact Equiv.ext fun t => congrFun (h1.trans h2'.symm) t
  · rintro rfl
    exact ⟨fun a => Fin.elim0 a, fun a b hab => by
      simp only [Equiv.Perm.coe_one, id_eq]
      exact Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hab)⟩

lemma isShuffle_zero_right (i : ℕ) (σ : Equiv.Perm (Fin (i + 0))) :
    IsShuffle i 0 σ ↔ σ = 1 := by
  constructor
  · rintro ⟨h1, _⟩
    have hsm : StrictMono σ := fun a b hab => h1 a b hab
    have hcard : (Finset.univ : Finset (Fin (i + 0))).card = i + 0 := by simp
    have h1' := Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) hsm
    have h2' := Finset.orderEmbOfFin_unique hcard (fun _ => Finset.mem_univ _) strictMono_id
    exact Equiv.ext fun t => congrFun (h1'.trans h2'.symm) t
  · rintro rfl
    exact ⟨fun _ _ hab => hab, fun a => Fin.elim0 a⟩

lemma cupRaw_zero_left {j m n : ℕ} (ω : RawCochain k 0 m) (η : RawCochain k j n)
    (x : Fin (0 + j) → LoopGen) :
    cupRaw ω η x = symProd k m n (ω Fin.elim0) (η (fun b => x (Fin.natAdd 0 b))) := by
  unfold cupRaw
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (0 + j)))]
  · rw [if_pos ((isShuffle_zero_left j 1).mpr rfl)]
    simp only [map_one, Units.val_one, Int.cast_one, one_smul, Equiv.Perm.coe_one, id_eq]
    congr 1
    congr 1
    funext a; exact Fin.elim0 a
  · intro σ _ hσ
    rw [if_neg (by rw [isShuffle_zero_left]; exact hσ)]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma cupRaw_zero_right {i m n : ℕ} (ω : RawCochain k i m) (η : RawCochain k 0 n)
    (x : Fin (i + 0) → LoopGen) :
    cupRaw ω η x = symProd k m n (ω (fun a => x (Fin.castAdd 0 a))) (η Fin.elim0) := by
  unfold cupRaw
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin (i + 0)))]
  · rw [if_pos ((isShuffle_zero_right i 1).mpr rfl)]
    simp only [map_one, Units.val_one, Int.cast_one, one_smul, Equiv.Perm.coe_one, id_eq]
    congr 1
    congr 1
    funext b; exact Fin.elim0 b
  · intro σ _ hσ
    rw [if_neg (by rw [isShuffle_zero_right]; exact hσ)]
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma symProd_sum_left {α : Type*} (s : Finset α) {m n : ℕ} (f : α → V k m) (v : V k n) :
    symProd k m n (∑ a ∈ s, f a) v = ∑ a ∈ s, symProd k m n (f a) v := by
  ext c
  simp only [symProd, Finset.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [Finset.sum_mul]
  · simp

lemma symProd_sum_right {α : Type*} (s : Finset α) {m n : ℕ} (u : V k m) (f : α → V k n) :
    symProd k m n u (∑ a ∈ s, f a) = ∑ a ∈ s, symProd k m n u (f a) := by
  ext c
  simp only [symProd, Finset.sum_apply]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  split_ifs
  · rw [Finset.mul_sum]
  · simp

/-- Graded Leibniz rule for the Chevalley–Eilenberg cup product on alternating cochains. -/
lemma ceDiffRaw_cupRaw [CharZero k] {i j m n : ℕ}
    (ω : RawCochain k i m) (η : RawCochain k j n)
    (hω : IsAlternating ω) (hη : IsAlternating η) :
    ceDiffRaw (cupRaw ω η) =
      castCochain (Nat.succ_add i j) (cupRaw (ceDiffRaw ω) η) +
      (-1 : k) ^ i • cupRaw ω (ceDiffRaw η) := by
  cases i with
  | zero =>
    cases j with
    | zero =>
      ext x c; simp [ceDiffRaw, castCochain, cupRaw, symProd_zero_left, symProd_zero_right]
    | succ j' =>
      ext x c
      have hd0 : ceDiffRaw ω = 0 := rfl
      have hcup0 : cupRaw (0 : RawCochain k 1 m) η = 0 := by
        ext y t; simp [cupRaw, symProd_zero_left]
      simp only [hd0, hcup0, castCochain_zero, Pi.add_apply, Pi.zero_apply, Pi.smul_apply,
        smul_eq_mul, pow_zero, one_mul, zero_add]
      rw [cupRaw_zero_left]
      have hcup_fn : cupRaw ω η = fun y : Fin (0 + (j' + 1)) → LoopGen =>
          symProd k m n (ω Fin.elim0) (η (fun b => y (Fin.natAdd 0 b))) :=
        funext (cupRaw_zero_left ω η)
      rw [hcup_fn]
      have hce_lin : ∀ (u : V k m),
          ceDiffRaw (fun y : Fin (0 + (j' + 1)) → LoopGen =>
              symProd k m n u (η (fun b => y (Fin.natAdd 0 b)))) x =
            symProd k m n u (ceDiffRaw η (fun b => x (Fin.natAdd 0 b))) := by
        intro u
        simp only [ceDiffRaw]
        rw [symProd_sum_right]
        refine Finset.sum_equiv (finCongr (by rw [Nat.add_eq, Nat.zero_add])) (by simp) fun p _ =>
          ?_
        rw [symProd_sum_right]
        refine Finset.sum_equiv (finCongr (by rw [Nat.add_eq, Nat.zero_add])) (by simp) fun q' _ =>
          ?_
        have hp_val : (finCongr (by rw [Nat.add_eq, Nat.zero_add] : Nat.add 0 j' + 2 =
          j' + 2) p).1 = p.1 := rfl
        have hq_val : (finCongr (by rw [Nat.add_eq, Nat.zero_add] : Nat.add 0 j' + 1 =
          j' + 1) q').1 = q'.1 := rfl
        simp only [hp_val, hq_val]
        split_ifs
        · rw [symProd_smul_right, symProd_sum_right]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [symProd_smul_right]
          have hp_eq : x p =
            x (Fin.natAdd 0 (finCongr (by rw [Nat.add_eq, Nat.zero_add] : Nat.add 0 j' + 2 =
              j' + 2) p)) := by
            congr 1; exact Fin.ext (by simp)
          have hq_eq : x (p.succAbove q') =
              x (Fin.natAdd 0 ((finCongr (by rw [Nat.add_eq, Nat.zero_add] : Nat.add 0 j' + 2 =
                j' + 2) p).succAbove
                (finCongr (by rw [Nat.add_eq, Nat.zero_add] : Nat.add 0 j' + 1 = j' + 1) q'))) := by
            congr 1; apply Fin.ext
            simp only [Fin.succAbove, Fin.val_natAdd, zero_add]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, finCongr_apply,
              Fin.val_cast, Nat.add_eq] at * <;> omega
          rw [hp_eq, hq_eq]
          congr 1; congr 1; congr 1
          funext t
          refine Fin.cases ?_ (fun s => ?_) t
          · simp
          · simp only [Fin.cons_succ]
            have hs : Fin.natAdd 0 s.succ = (Fin.natAdd 0 s).succ := Fin.ext (by simp)
            rw [hs, Fin.cons_succ]
            congr 1; apply Fin.ext
            simp only [Fin.succAbove, Fin.val_natAdd, zero_add]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ, finCongr_apply,
              Fin.val_cast, Fin.val_natAdd, zero_add, Nat.add_eq] at * <;> omega
        · simp [symProd_zero_right]
      exact congrFun (hce_lin (ω Fin.elim0)) c
  | succ i' =>
    cases j with
    | zero =>
      ext x c
      have hd0 : ceDiffRaw η = 0 := rfl
      have hcup0 : cupRaw ω (0 : RawCochain k 1 n) = 0 := by
        ext y t; simp [cupRaw, symProd_zero_right]
      simp only [hd0, hcup0, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, mul_zero,
        add_zero]
      have hcast_rfl : castCochain (by omega : i' + 1 + 1 + 0 = i' + 1 + 0 + 1)
          (cupRaw (ceDiffRaw ω) η) x = cupRaw (ceDiffRaw ω) η x := rfl
      rw [hcast_rfl, cupRaw_zero_right]
      have hcup_fn : cupRaw ω η = fun y : Fin (i' + 1 + 0) → LoopGen =>
          symProd k m n (ω (fun a => y (Fin.castAdd 0 a))) (η Fin.elim0) :=
        funext (cupRaw_zero_right ω η)
      rw [hcup_fn]
      have hce_lin : ∀ (v : V k n),
          ceDiffRaw (fun y : Fin (i' + 1 + 0) → LoopGen =>
              symProd k m n (ω (fun a => y (Fin.castAdd 0 a))) v) x =
            symProd k m n (ceDiffRaw ω (fun a => x (Fin.castAdd 0 a))) v := by
        intro v
        simp only [ceDiffRaw]
        rw [symProd_sum_left]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [symProd_sum_left]
        refine Finset.sum_congr rfl fun q' _ => ?_
        split_ifs
        · rw [symProd_smul_left, symProd_sum_left]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [symProd_smul_left]
          congr 2
        · simp [symProd_zero_left]
      exact congrFun (hce_lin (η Fin.elim0)) c
    | succ j' =>
      -- General case `i = i' + 1`, `j = j' + 1`!
      let M : ℕ := (i' + 1) + j'
      -- Note: `(i' + 1) + (j' + 1)` is defeq to `M + 1`, and `(i' + 1) + (j' + 1) + 1 = M + 2`!
      have hcup_alt : IsAlternating (cupRaw ω η) := cupRaw_isAlternating hω hη
      have hdω_alt : IsAlternating (ceDiffRaw ω) := ceDiffRaw_isAlternating hω
      have hdη_alt : IsAlternating (ceDiffRaw η) := ceDiffRaw_isAlternating hη
      let θ : RawCochain k (M + 1) (m + n) := @cupRaw k _ (i' + 1) (j' + 1) m n ω η
      have hce1 : ceDiffRaw θ = ceDiffPerm θ := ceDiffRaw_eq_perm θ hcup_alt
      let θp : RawCochain k (M + 1) (m + n) := @cupPerm k _ (i' + 1) (j' + 1) m n ω η
      have hθ : θ = θp := cupRaw_eq_perm ω η hω hη
      change ceDiffRaw θ = _
      rw [hce1, hθ,
        cupRaw_eq_perm (ceDiffRaw ω) η hdω_alt hη, ceDiffRaw_eq_perm ω hω,
        cupRaw_eq_perm ω (ceDiffRaw η) hω hdη_alt, ceDiffRaw_eq_perm η hη]
      ext x col
      -- Define the two target `∑ σ : Perm (Fin (M + 2))` sums `SA` and `SB`!
      set SA : k :=
        ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
          ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
            symProd k m n
              (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                (fun a' : Fin i' => x (σ (⟨a'.1, by omega⟩ : Fin M).succ.succ))))
              (η (fun b : Fin (j' + 1) => x (σ (⟨i' + b.1, by omega⟩ : Fin M).succ.succ))) col
      set SB : k :=
        ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
          ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
            symProd k m n
              (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd j' a).succ.succ)))
              (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) b').succ.succ)))) col
      -- Step 1: Show LHS `ceDiffPerm θp x col = -(2 * i'! * (j'+1)!)⁻¹ * SA + (-1)^(i'+1) * (-(2 *
      -- (i'+1)! * j'!)⁻¹) * SB`!
      have hLHS : ceDiffPerm θp x col =
          -(2 * (i'.factorial : k) * ((j' + 1).factorial : k))⁻¹ * SA +
          (-1 : k) ^ (i' + 1) * (-(2 * ((i' + 1).factorial : k) * (j'.factorial : k))⁻¹ * SB) := by
        dsimp only [θp]
        unfold ceDiffPerm cupPerm
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        -- Pull `((i'+1)! * (j'+1)!)⁻¹` out of the outer sums!
        have hpull :
            ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
              ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                ((((i' + 1).factorial * (j' + 1).factorial : ℕ) : k)⁻¹ *
                  ∑ τ : Equiv.Perm (Fin (M + 1)), signK (k := k) τ *
                    symProd k m n
                      (ω (fun a => Fin.cons (α := fun _ => LoopGen)
                        (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin M => x (σ t.succ.succ)) (τ (Fin.castAdd (j' + 1) a))))
                      (η (fun b => Fin.cons (α := fun _ => LoopGen)
                        (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin M => x (σ t.succ.succ)) (τ (Fin.natAdd (i' + 1) b)))) col) =
            (((i' + 1).factorial * (j' + 1).factorial : ℕ) : k)⁻¹ *
              ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
                ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                  ∑ τ : Equiv.Perm (Fin (M + 1)), signK (k := k) τ *
                    symProd k m n
                      (ω (fun a => Fin.cons (α := fun _ => LoopGen)
                        (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin M => x (σ t.succ.succ)) (τ (Fin.castAdd (j' + 1) a))))
                      (η (fun b => Fin.cons (α := fun _ => LoopGen)
                        (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun t : Fin M => x (σ t.succ.succ)) (τ (Fin.natAdd (i' + 1) b)))) col := by
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun g _ => by ring
        rw [show (∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
            ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
              ((((i' + 1).factorial * (j' + 1).factorial : ℕ) : k)⁻¹ *
                ∑ τ : Equiv.Perm (Fin ((i' + 1) + (j' + 1))), signK (k := k) τ *
                  symProd k m n
                    (ω (fun a => Fin.cons (α := fun _ => LoopGen)
                      (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun t : Fin M => x (σ t.succ.succ)) (τ (Fin.castAdd (j' + 1) a))))
                    (η (fun b => Fin.cons (α := fun _ => LoopGen)
                      (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun t : Fin M => x (σ t.succ.succ)) (τ (Fin.natAdd (i' + 1) b)))) col)) = _
          from hpull]
        -- For fixed `σ` and `g`, split `∑ τ : Perm (Fin (M + 1))` by `τ.symm 0 : Fin (M + 1)`!
        have hsplit_τ : ∀ (σ : Equiv.Perm (Fin (M + 2))) (g : Sl2Gen),
            let y : Fin (M + 1) → LoopGen :=
              Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1) (fun t : Fin M => x (σ t.succ.succ))
            ∑ τ : Equiv.Perm (Fin (M + 1)), signK (k := k) τ *
              symProd k m n (ω (fun a => y (τ (Fin.castAdd (j' + 1) a))))
                (η (fun b => y (τ (Fin.natAdd (i' + 1) b)))) col =
            ((i' + 1 : ℕ) : k) *
              ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                symProd k m n
                  (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                    (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ))))
                  (η (fun b : Fin (j' + 1) => x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ))) col +
            (-1 : k) ^ (i' + 1) * ((j' + 1 : ℕ) : k) *
              ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                symProd k m n
                  (ω (fun a : Fin (i' + 1) => x (σ (ρ (Fin.castAdd j' a)).succ.succ)))
                  (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                    (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)))) col := by
          intro σ g y
          set G : Equiv.Perm (Fin (M + 1)) → k := fun τ =>
            signK (k := k) τ *
              symProd k m n (ω (fun a => y (τ (Fin.castAdd (j' + 1) a))))
                (η (fun b => y (τ (Fin.natAdd (i' + 1) b)))) col
          have hpart : ∑ τ : Equiv.Perm (Fin (M + 1)), G τ =
              ∑ q : Fin (M + 1), ∑ τ : Equiv.Perm (Fin (M + 1)), if τ q = 0 then G τ else 0 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun τ _ => ?_
            rw [Finset.sum_eq_single (τ.symm 0)]
            · rw [if_pos (Equiv.apply_symm_apply τ 0)]
            · intro q _ hq
              rw [if_neg (fun h => hq ((Equiv.eq_symm_apply τ).mpr h))]
            · intro h; exact (h (Finset.mem_univ _)).elim
          rw [hpart]
          change (∑ q : Fin ((i' + 1) + (j' + 1)), ∑ τ, if τ q = 0 then G τ else 0) = _
          rw [Fin.sum_univ_add]
          apply congrArg₂ (· + ·)
          · -- Left part: `q = Fin.castAdd (j' + 1) a`
            have hA : ∀ a : Fin (i' + 1),
                (∑ τ : Equiv.Perm (Fin (M + 1)),
                  if τ (Fin.castAdd (j' + 1) a) = 0 then G τ else 0) =
                ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                  symProd k m n
                    (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ))))
                    (η (fun b : Fin (j' + 1) => x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ))) col := by
              intro a
              -- Reindex `τ ↦ τ * sumPerm (shiftPerm a)⁻¹ 1`
              let pA : Equiv.Perm (Fin (M + 1)) :=
                @sumPerm (i' + 1) (j' + 1) (shiftPerm a)⁻¹ (1 : Equiv.Perm (Fin (j' + 1)))
              rw [← Equiv.sum_comp (Equiv.mulRight pA)]
              have hzero_cond : ∀ τ : Equiv.Perm (Fin (M + 1)),
                  (if (τ * pA) (Fin.castAdd (j' + 1) a) = 0 then
                    G (τ * pA) else 0) =
                  if τ 0 = 0 then G τ else 0 := by
                intro τ
                have hpt : (τ * pA) (Fin.castAdd (j' + 1) a) = τ 0 := by
                  simp only [Equiv.Perm.coe_mul, Function.comp_apply, pA, sumPerm_castAdd]
                  have : (shiftPerm a)⁻¹ a = 0 :=
                    (Equiv.symm_apply_eq (shiftPerm a)).mpr (shiftPerm_zero a).symm
                  rw [this]; rfl
                rw [hpt]
                have hGeq : G (τ * pA) = G τ := by
                  simp only [G, pA, signK_mul, sign_sumPerm, signK_inv]
                  have h1 : (fun a1 : Fin (i' + 1) =>
                        y ((τ * sumPerm (shiftPerm a)⁻¹ (1 : Equiv.Perm (Fin (j' + 1))))
                          (Fin.castAdd (j' + 1) a1))) =
                      (fun a1 => y (τ (Fin.castAdd (j' + 1) a1))) ∘ ⇑((shiftPerm a)⁻¹) := by
                    funext a1; simp [sumPerm_castAdd]
                  have h2 : (fun b : Fin (j' + 1) =>
                        y ((τ * sumPerm (shiftPerm a)⁻¹ (1 : Equiv.Perm (Fin (j' + 1))))
                          (Fin.natAdd (i' + 1) b))) =
                      fun b => y (τ (Fin.natAdd (i' + 1) b)) := by
                    funext b; simp [sumPerm_natAdd]
                  rw [h1, h2, hω.1, symProd_smul_left]
                  simp only [Pi.smul_apply, smul_eq_mul]
                  have h1s : signK (k := k) (1 : Equiv.Perm (Fin (j' + 1))) = 1 := by simp [signK]
                  have hinv_s : ((Equiv.Perm.sign (shiftPerm a)⁻¹ : ℤ) : k) =
                      signK (k := k) (shiftPerm a) := by
                    change signK (k := k) (shiftPerm a)⁻¹ = _; exact signK_inv _
                  rw [h1s, mul_one, hinv_s]
                  have hs := signK_mul_self (k := k) (shiftPerm a)
                  calc signK (k := k) τ * signK (k := k) (shiftPerm a) *
                        (signK (k := k) (shiftPerm a) *
                          symProd k m n (ω fun a1 => y (τ (Fin.castAdd (j' + 1) a1)))
                            (η fun b => y (τ (Fin.natAdd (i' + 1) b))) col)
                      = signK (k := k) τ *
                          (signK (k := k) (shiftPerm a) * signK (k := k) (shiftPerm a)) *
                          symProd k m n (ω fun a1 => y (τ (Fin.castAdd (j' + 1) a1)))
                            (η fun b => y (τ (Fin.natAdd (i' + 1) b))) col := by ring
                    _ = signK (k := k) τ *
                          symProd k m n (ω fun a1 => y (τ (Fin.castAdd (j' + 1) a1)))
                            (η fun b => y (τ (Fin.natAdd (i' + 1) b))) col := by
                        rw [hs, mul_one]
                rw [hGeq]
              have hstep1 : ∑ τ : Equiv.Perm (Fin (M + 1)),
                  (if (Equiv.mulRight pA τ) (Fin.castAdd (j' + 1) a) = 0 then
                    G (Equiv.mulRight pA τ) else 0) =
                  ∑ τ : Equiv.Perm (Fin (M + 1)), if τ 0 = 0 then G τ else 0 :=
                Finset.sum_congr rfl fun τ _ => hzero_cond τ
              rw [hstep1, ← Equiv.sum_comp (insertZeroEquiv M), Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (0 : Fin (M + 1))]
              · refine Finset.sum_congr rfl fun ρ _ => ?_
                rw [insertZeroEquiv_zero, if_pos rfl]
                have hlift : insertZeroEquiv M (0, ρ) = liftPerm0 ρ := by
                  have hsh0 : shiftPerm (0 : Fin (M + 1)) = 1 := rfl
                  change shiftPerm (0 : Fin (M + 1)) * liftPerm0 ρ = liftPerm0 ρ
                  rw [hsh0, one_mul]
                rw [hlift]
                simp only [G, sign_liftPerm0]
                congr 1
                have hw : (fun a1 : Fin (i' + 1) => y (liftPerm0 ρ (Fin.castAdd (j' + 1) a1))) =
                    Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ)) := by
                  funext a1
                  refine Fin.cases ?_ (fun a' => ?_) a1
                  · change y (liftPerm0 ρ 0) = _; rw [liftPerm0_zero]; rfl
                  · have hc : Fin.castAdd (j' + 1) a'.succ = (⟨a'.1, by omega⟩ : Fin M).succ :=
                      Fin.ext (by simp)
                    rw [hc, liftPerm0_succ]; rfl
                have hh : (fun b : Fin (j' + 1) => y (liftPerm0 ρ (Fin.natAdd (i' + 1) b))) =
                    fun b : Fin (j' + 1) => x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ) := by
                  funext b
                  have hc : Fin.natAdd (i' + 1) b = (⟨i' + b.1, by omega⟩ : Fin M).succ :=
                    Fin.ext (by simp; omega)
                  rw [hc, liftPerm0_succ]; rfl
                rw [hw, hh]
              · intro p _ hp
                refine Finset.sum_eq_zero fun ρ _ => ?_
                rw [insertZeroEquiv_zero, if_neg hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [Finset.sum_congr rfl fun a _ => hA a]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          · -- Right part: `q = Fin.natAdd (i' + 1) b`
            have hB : ∀ b : Fin (j' + 1),
                (∑ τ : Equiv.Perm (Fin (M + 1)),
                  if τ (Fin.natAdd (i' + 1) b) = 0 then G τ else 0) =
                (-1 : k) ^ (i' + 1) *
                  ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                    symProd k m n
                      (ω (fun a : Fin (i' + 1) => x (σ (ρ (Fin.castAdd j' a)).succ.succ)))
                      (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)))) col
                          := by
              intro b
              -- First reindex `τ ↦ τ * sumPerm 1 (shiftPerm b)⁻¹` to reduce to `b = 0`!
              let pB : Equiv.Perm (Fin (M + 1)) :=
                @sumPerm (i' + 1) (j' + 1) (1 : Equiv.Perm (Fin (i' + 1))) (shiftPerm b)⁻¹
              rw [← Equiv.sum_comp (Equiv.mulRight pB)]
              have hb0 : ∀ τ : Equiv.Perm (Fin (M + 1)),
                  (if (τ * pB) (Fin.natAdd (i' + 1) b) = 0 then
                    G (τ * pB) else 0) =
                  if τ (Fin.natAdd (i' + 1) (0 : Fin (j' + 1))) = 0 then G τ else 0 := by
                intro τ
                have hpt : (τ * pB) (Fin.natAdd (i' + 1) b) =
                    τ (Fin.natAdd (i' + 1) (0 : Fin (j' + 1))) := by
                  simp only [Equiv.Perm.coe_mul, Function.comp_apply, pB, sumPerm_natAdd]
                  have : (shiftPerm b)⁻¹ b = 0 :=
                    (Equiv.symm_apply_eq (shiftPerm b)).mpr (shiftPerm_zero b).symm
                  rw [this]
                rw [hpt]
                have hGeq : G (τ * pB) = G τ := by
                  simp only [G, pB, signK_mul, sign_sumPerm, signK_inv]
                  have h1 : (fun a : Fin (i' + 1) =>
                        y ((τ * sumPerm (1 : Equiv.Perm (Fin (i' + 1))) (shiftPerm b)⁻¹)
                          (Fin.castAdd (j' + 1) a))) =
                      fun a => y (τ (Fin.castAdd (j' + 1) a)) := by
                    funext a; simp [sumPerm_castAdd]
                  have h2 : (fun b1 : Fin (j' + 1) =>
                        y ((τ * sumPerm (1 : Equiv.Perm (Fin (i' + 1))) (shiftPerm b)⁻¹)
                          (Fin.natAdd (i' + 1) b1))) =
                      (fun b1 => y (τ (Fin.natAdd (i' + 1) b1))) ∘ ⇑((shiftPerm b)⁻¹) := by
                    funext b1; simp [sumPerm_natAdd]
                  rw [h1, h2, hη.1, symProd_smul_right]
                  simp only [Pi.smul_apply, smul_eq_mul]
                  have h1s : signK (k := k) (1 : Equiv.Perm (Fin (i' + 1))) = 1 := by simp [signK]
                  have hinv_s : ((Equiv.Perm.sign (shiftPerm b)⁻¹ : ℤ) : k) =
                      signK (k := k) (shiftPerm b) := by
                    change signK (k := k) (shiftPerm b)⁻¹ = _; exact signK_inv _
                  rw [h1s, one_mul, hinv_s]
                  have hs := signK_mul_self (k := k) (shiftPerm b)
                  calc signK (k := k) τ * signK (k := k) (shiftPerm b) *
                        (signK (k := k) (shiftPerm b) *
                          symProd k m n (ω fun a => y (τ (Fin.castAdd (j' + 1) a)))
                            (η fun b1 => y (τ (Fin.natAdd (i' + 1) b1))) col)
                      = signK (k := k) τ *
                          (signK (k := k) (shiftPerm b) * signK (k := k) (shiftPerm b)) *
                          symProd k m n (ω fun a => y (τ (Fin.castAdd (j' + 1) a)))
                            (η fun b1 => y (τ (Fin.natAdd (i' + 1) b1))) col := by ring
                    _ = signK (k := k) τ *
                          symProd k m n (ω fun a => y (τ (Fin.castAdd (j' + 1) a)))
                            (η fun b1 => y (τ (Fin.natAdd (i' + 1) b1))) col := by
                        rw [hs, mul_one]
                rw [hGeq]
              have hstep1 : ∑ τ : Equiv.Perm (Fin (M + 1)),
                  (if (Equiv.mulRight pB τ) (Fin.natAdd (i' + 1) b) = 0 then
                    G (Equiv.mulRight pB τ) else 0) =
                  ∑ τ : Equiv.Perm (Fin (M + 1)),
                    if τ (Fin.natAdd (i' + 1) (0 : Fin (j' + 1))) = 0 then G τ else 0 :=
                Finset.sum_congr rfl fun τ _ => hb0 τ
              rw [hstep1]
              -- Now reindex `τ ↦ τ * (shiftPerm (Fin.natAdd (i' + 1) 0))⁻¹`!
              set sh : Equiv.Perm (Fin (M + 1)) :=
                shiftPerm (Fin.natAdd (i' + 1) (0 : Fin (j' + 1)))
              rw [← Equiv.sum_comp (Equiv.mulRight sh⁻¹)]
              have hsh_pt : ∀ τ : Equiv.Perm (Fin (M + 1)),
                  (τ * sh⁻¹) (Fin.natAdd (i' + 1) (0 : Fin (j' + 1))) = τ 0 := by
                intro τ
                simp only [Equiv.Perm.coe_mul, Function.comp_apply]
                have : sh⁻¹ (Fin.natAdd (i' + 1) (0 : Fin (j' + 1))) = 0 :=
                  (Equiv.symm_apply_eq sh).mpr (shiftPerm_zero _).symm
                rw [this]
              have hsh_cast : ∀ a : Fin (i' + 1),
                  sh⁻¹ (Fin.castAdd (j' + 1) a) = (Fin.castAdd j' a).succ := by
                intro a
                refine (Equiv.symm_apply_eq sh).mpr ?_
                symm
                change sh (Fin.castAdd j' a).succ = Fin.castAdd (j' + 1) a
                dsimp only [sh]
                rw [shiftPerm_succ, Fin.succAbove_of_castSucc_lt]
                · exact Fin.ext (by simp)
                · rw [Fin.lt_def]; simp; omega
              have hsh_nat : ∀ b' : Fin j',
                  sh⁻¹ (Fin.natAdd (i' + 1) b'.succ) = (Fin.natAdd (i' + 1) b').succ := by
                intro b'
                refine (Equiv.symm_apply_eq sh).mpr ?_
                symm
                change sh (Fin.natAdd (i' + 1) b').succ = Fin.natAdd (i' + 1) b'.succ
                dsimp only [sh]
                rw [shiftPerm_succ, Fin.succAbove_of_le_castSucc]
                · exact Fin.ext (by simp; omega)
                · rw [Fin.le_def]; simp
              have hstep2 : ∑ τ : Equiv.Perm (Fin (M + 1)),
                  (if (Equiv.mulRight sh⁻¹ τ) (Fin.natAdd (i' + 1) (0 : Fin (j' + 1))) = 0 then
                    G (Equiv.mulRight sh⁻¹ τ) else 0) =
                  ∑ τ : Equiv.Perm (Fin (M + 1)), if τ 0 = 0 then G (τ * sh⁻¹) else 0 :=
                Finset.sum_congr rfl fun τ _ => by
                  change (if (τ * sh⁻¹) _ = 0 then G (τ * sh⁻¹) else 0) = _
                  rw [hsh_pt]
              rw [hstep2, ← Equiv.sum_comp (insertZeroEquiv M), Fintype.sum_prod_type]
              rw [Finset.sum_eq_single (0 : Fin (M + 1))]
              · rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun ρ _ => ?_
                rw [insertZeroEquiv_zero, if_pos rfl]
                have hlift : insertZeroEquiv M (0, ρ) = liftPerm0 ρ := by
                  have hsh0 : shiftPerm (0 : Fin (M + 1)) = 1 := rfl
                  change shiftPerm (0 : Fin (M + 1)) * liftPerm0 ρ = liftPerm0 ρ
                  rw [hsh0, one_mul]
                rw [hlift]
                simp only [G, signK_mul, sign_liftPerm0, signK_inv]
                have hsh_sgn : signK (k := k) sh = (-1 : k) ^ (i' + 1) := by
                  simp [sh, sign_shiftPerm]
                rw [hsh_sgn, mul_comm (signK ρ) ((-1 : k) ^ (i' + 1)), mul_assoc]
                congr 1; congr 1
                have hw : (fun a : Fin (i' + 1) =>
                      y ((liftPerm0 ρ * sh⁻¹) (Fin.castAdd (j' + 1) a))) =
                    fun a => x (σ (ρ (Fin.castAdd j' a)).succ.succ) := by
                  funext a
                  simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsh_cast, liftPerm0_succ]; rfl
                have hh : (fun b1 : Fin (j' + 1) =>
                      y ((liftPerm0 ρ * sh⁻¹) (Fin.natAdd (i' + 1) b1))) =
                    Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)) := by
                  funext b1
                  refine Fin.cases ?_ (fun b' => ?_) b1
                  · rw [hsh_pt, liftPerm0_zero]; rfl
                  · simp only [Equiv.Perm.coe_mul, Function.comp_apply, hsh_nat,
                    liftPerm0_succ]; rfl
                rw [hw, hh]
              · intro p _ hp
                refine Finset.sum_eq_zero fun ρ _ => ?_
                rw [insertZeroEquiv_zero, if_neg hp]
              · intro h; exact (h (Finset.mem_univ _)).elim
            rw [Finset.sum_congr rfl fun b _ => hB b]
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            ring
        simp_rw [hsplit_τ, mul_add, Finset.sum_add_distrib, mul_add, Finset.sum_add_distrib]
        -- Reindex `σ ↦ σ * liftPerm0 (liftPerm0 ρ⁻¹)` in both sums so all `M!` values of `ρ`
        -- coincide!
        have hcolA :
            ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
              ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                (((i' + 1 : ℕ) : k) *
                  ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                    symProd k m n
                      (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ))))
                      (η (fun b : Fin (j' + 1) => x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ))) col) =
            ((i' + 1 : ℕ) : k) * (M.factorial : k) * SA := by
          have hpull1 :
              ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
                ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                  (((i' + 1 : ℕ) : k) *
                    ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                      symProd k m n
                        (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ))))
                        (η (fun b : Fin (j' + 1) =>
                          x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ))) col) =
              ((i' + 1 : ℕ) : k) *
                ∑ ρ : Equiv.Perm (Fin M),
                  ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ * signK (k := k) ρ *
                    ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                      symProd k m n
                        (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ))))
                        (η (fun b : Fin (j' + 1) => x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ))) col
                          := by
            simp_rw [Finset.mul_sum]
            conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun g _ => by ring
          rw [hpull1]
          have hρ : ∀ ρ : Equiv.Perm (Fin M),
              ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ * signK (k := k) ρ *
                ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                  symProd k m n
                    (ω (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun a' : Fin i' => x (σ (ρ ⟨a'.1, by omega⟩).succ.succ))))
                    (η (fun b : Fin (j' + 1) => x (σ (ρ ⟨i' + b.1, by omega⟩).succ.succ))) col = SA
                      := by
            intro ρ
            rw [← Equiv.sum_comp (Equiv.mulRight (liftPerm0 (liftPerm0 ρ⁻¹)))]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have h0 : liftPerm0 (liftPerm0 ρ⁻¹) (0 : Fin (M + 2)) = 0 := liftPerm0_zero _
            have h1 : liftPerm0 (liftPerm0 ρ⁻¹) (1 : Fin (M + 2)) = 1 := by
              change liftPerm0 (liftPerm0 ρ⁻¹) (0 : Fin (M + 1)).succ = (0 : Fin (M + 1)).succ
              rw [liftPerm0_succ, liftPerm0_zero]
            have hss : ∀ t : Fin M, liftPerm0 (liftPerm0 ρ⁻¹) (ρ t).succ.succ = t.succ.succ := by
              intro t; simp [liftPerm0_succ]
            have hmr : ∀ t, (Equiv.mulRight (liftPerm0 (liftPerm0 ρ⁻¹)) σ) t =
                σ (liftPerm0 (liftPerm0 ρ⁻¹) t) := fun _ => rfl
            simp_rw [hmr, h0, h1, hss]
            have hsgn : signK (k := k) (Equiv.mulRight (liftPerm0 (liftPerm0 ρ⁻¹)) σ) *
                signK (k := k) ρ = signK σ := by
              change signK (k := k) (σ * liftPerm0 (liftPerm0 ρ⁻¹)) * signK ρ = signK σ
              rw [signK_mul, sign_liftPerm0, sign_liftPerm0, signK_inv, mul_assoc, signK_mul_self,
                mul_one]
            rw [hsgn]
          simp_rw [hρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        have hcolB :
            ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
              ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                ((-1 : k) ^ (i' + 1) * ((j' + 1 : ℕ) : k) *
                  ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                    symProd k m n
                      (ω (fun a : Fin (i' + 1) => x (σ (ρ (Fin.castAdd j' a)).succ.succ)))
                      (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                        (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)))) col) =
            (-1 : k) ^ (i' + 1) * ((j' + 1 : ℕ) : k) * (M.factorial : k) * SB := by
          have hpull1 :
              ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
                ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                  ((-1 : k) ^ (i' + 1) * ((j' + 1 : ℕ) : k) *
                    ∑ ρ : Equiv.Perm (Fin M), signK (k := k) ρ *
                      symProd k m n
                        (ω (fun a : Fin (i' + 1) => x (σ (ρ (Fin.castAdd j' a)).succ.succ)))
                        (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)))) col) =
              (-1 : k) ^ (i' + 1) * ((j' + 1 : ℕ) : k) *
                ∑ ρ : Equiv.Perm (Fin M),
                  ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ * signK (k := k) ρ *
                    ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                      symProd k m n
                        (ω (fun a : Fin (i' + 1) => x (σ (ρ (Fin.castAdd j' a)).succ.succ)))
                        (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)))) col
                            := by
            simp_rw [Finset.mul_sum]
            conv_lhs => arg 2; ext σ; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ρ _ => Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun g _ => by ring
          rw [hpull1]
          have hρ : ∀ ρ : Equiv.Perm (Fin M),
              ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ * signK (k := k) ρ *
                ∑ g : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 g : k) *
                  symProd k m n
                    (ω (fun a : Fin (i' + 1) => x (σ (ρ (Fin.castAdd j' a)).succ.succ)))
                    (η (Fin.cons (g, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                      (fun b' : Fin j' => x (σ (ρ (Fin.natAdd (i' + 1) b')).succ.succ)))) col = SB
                        := by
            intro ρ
            rw [← Equiv.sum_comp (Equiv.mulRight (liftPerm0 (liftPerm0 ρ⁻¹)))]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have h0 : liftPerm0 (liftPerm0 ρ⁻¹) (0 : Fin (M + 2)) = 0 := liftPerm0_zero _
            have h1 : liftPerm0 (liftPerm0 ρ⁻¹) (1 : Fin (M + 2)) = 1 := by
              change liftPerm0 (liftPerm0 ρ⁻¹) (0 : Fin (M + 1)).succ = (0 : Fin (M + 1)).succ
              rw [liftPerm0_succ, liftPerm0_zero]
            have hss : ∀ t : Fin M, liftPerm0 (liftPerm0 ρ⁻¹) (ρ t).succ.succ = t.succ.succ := by
              intro t; simp [liftPerm0_succ]
            have hmr : ∀ t, (Equiv.mulRight (liftPerm0 (liftPerm0 ρ⁻¹)) σ) t =
                σ (liftPerm0 (liftPerm0 ρ⁻¹) t) := fun _ => rfl
            simp_rw [hmr, h0, h1, hss]
            have hsgn : signK (k := k) (Equiv.mulRight (liftPerm0 (liftPerm0 ρ⁻¹)) σ) *
                signK (k := k) ρ = signK σ := by
              change signK (k := k) (σ * liftPerm0 (liftPerm0 ρ⁻¹)) * signK ρ = signK σ
              rw [signK_mul, sign_liftPerm0, sign_liftPerm0, signK_inv, mul_assoc, signK_mul_self,
                mul_one]
            rw [hsgn]
          simp_rw [hρ, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        rw [hcolA, hcolB]
        have hMfac : (M.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
        have hifac : (i'.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i')
        have hjfac : (j'.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j')
        have hi1 : ((i' + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i')
        have hj1 : ((j' + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j')
        have hifac1 : ((i' + 1).factorial : k) = ((i' + 1 : ℕ) : k) * (i'.factorial : k) := by
          exact_mod_cast Nat.factorial_succ i'
        have hjfac1 : ((j' + 1).factorial : k) = ((j' + 1 : ℕ) : k) * (j'.factorial : k) := by
          exact_mod_cast Nat.factorial_succ j'
        have h2ne : (2 : k) ≠ 0 := two_ne_zero
        push_cast
        rw [hifac1, hjfac1]
        field_simp [hMfac, hifac, hjfac, hi1, hj1, h2ne]
        push_cast; ring
      -- Step 2: Match first RHS term `castCochain _ (cupPerm (ceDiffPerm ω) η) x col` with `-(2 *
      -- i'! * (j'+1)!)⁻¹ * SA`!
      have hRHSA : castCochain (by omega : i' + 1 + 1 + (j' + 1) = M + 2)
          (cupPerm (ceDiffPerm ω) η) x col =
          -(2 * (i'.factorial : k) * ((j' + 1).factorial : k))⁻¹ * SA := by
        unfold castCochain cupPerm ceDiffPerm
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        -- Transport `σ : Perm (Fin (i' + 2 + (j' + 1)))` to `Perm (Fin (M + 2))` via `finCongr`!
        set eCast : Fin (i' + 1 + 1 + (j' + 1)) ≃ Fin (M + 2) := finCongr (by omega)
        -- First cancel `α : Perm (Fin (i' + 2))` inside `cupPerm (ceDiffPerm ω) η` BEFORE casting
        -- `σ`!
        have hinner : ∀ (y : Fin (i' + 1 + 1 + (j' + 1)) → LoopGen),
            ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ *
              symProd k m n
                (-(2 * (i'.factorial : k))⁻¹ •
                  ∑ α : Equiv.Perm (Fin (i' + 2)), signK (k := k) α •
                    ∑ g : Sl2Gen,
                      (sl2Coeff (y (σ (Fin.castAdd (j' + 1) (α 0)))).1
                        (y (σ (Fin.castAdd (j' + 1) (α 1)))).1 g : k) •
                      ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) (α 0)))).2 +
                          (y (σ (Fin.castAdd (j' + 1) (α 1)))).2 + 1)
                        (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) (α a'.succ.succ))))))
                (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col =
            -(2 * (i'.factorial : k))⁻¹ * ((i' + 2).factorial : k) *
              ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ *
                ∑ g : Sl2Gen,
                  (sl2Coeff (y (σ (Fin.castAdd (j' + 1) 0))).1
                    (y (σ (Fin.castAdd (j' + 1) 1))).1 g : k) *
                  symProd k m n
                    (ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) 0))).2 +
                        (y (σ (Fin.castAdd (j' + 1) 1))).2 + 1)
                      (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) a'.succ.succ)))))
                    (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col := by
          intro y
          have hlin : ∀ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))),
              symProd k m n
                (-(2 * (i'.factorial : k))⁻¹ •
                  ∑ α : Equiv.Perm (Fin (i' + 2)), signK (k := k) α •
                    ∑ g : Sl2Gen,
                      (sl2Coeff (y (σ (Fin.castAdd (j' + 1) (α 0)))).1
                        (y (σ (Fin.castAdd (j' + 1) (α 1)))).1 g : k) •
                      ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) (α 0)))).2 +
                          (y (σ (Fin.castAdd (j' + 1) (α 1)))).2 + 1)
                        (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) (α a'.succ.succ))))))
                (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col =
              -(2 * (i'.factorial : k))⁻¹ *
                ∑ α : Equiv.Perm (Fin (i' + 2)), signK (k := k) α *
                  ∑ g : Sl2Gen,
                    (sl2Coeff (y (σ (Fin.castAdd (j' + 1) (α 0)))).1
                      (y (σ (Fin.castAdd (j' + 1) (α 1)))).1 g : k) *
                    symProd k m n
                      (ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) (α 0)))).2 +
                          (y (σ (Fin.castAdd (j' + 1) (α 1)))).2 + 1)
                        (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) (α a'.succ.succ))))))
                      (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col := by
            intro σ
            rw [symProd_smul_left, symProd_sum_left]
            simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun α _ => ?_
            rw [symProd_smul_left, symProd_sum_left]
            simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
            congr 1
            refine Finset.sum_congr rfl fun g _ => ?_
            rw [symProd_smul_left]; rfl
          simp_rw [hlin]
          have hswap :
              ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ *
                (-(2 * (i'.factorial : k))⁻¹ *
                  ∑ α : Equiv.Perm (Fin (i' + 2)), signK (k := k) α *
                    ∑ g : Sl2Gen,
                      (sl2Coeff (y (σ (Fin.castAdd (j' + 1) (α 0)))).1
                        (y (σ (Fin.castAdd (j' + 1) (α 1)))).1 g : k) *
                      symProd k m n
                        (ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) (α 0)))).2 +
                            (y (σ (Fin.castAdd (j' + 1) (α 1)))).2 + 1)
                          (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) (α a'.succ.succ))))))
                        (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col) =
              -(2 * (i'.factorial : k))⁻¹ *
                ∑ α : Equiv.Perm (Fin (i' + 2)),
                  ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ * signK (k :=
                    k) α *
                    ∑ g : Sl2Gen,
                      (sl2Coeff (y (σ (Fin.castAdd (j' + 1) (α 0)))).1
                        (y (σ (Fin.castAdd (j' + 1) (α 1)))).1 g : k) *
                      symProd k m n
                        (ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) (α 0)))).2 +
                            (y (σ (Fin.castAdd (j' + 1) (α 1)))).2 + 1)
                          (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) (α a'.succ.succ))))))
                        (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col := by
            simp_rw [Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
              Finset.sum_congr rfl fun g _ => by ring
          rw [hswap]
          have hα : ∀ α : Equiv.Perm (Fin (i' + 2)),
              ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ * signK (k := k) α *
                ∑ g : Sl2Gen,
                  (sl2Coeff (y (σ (Fin.castAdd (j' + 1) (α 0)))).1
                    (y (σ (Fin.castAdd (j' + 1) (α 1)))).1 g : k) *
                  symProd k m n
                    (ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) (α 0)))).2 +
                        (y (σ (Fin.castAdd (j' + 1) (α 1)))).2 + 1)
                      (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) (α a'.succ.succ))))))
                    (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col =
              ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ *
                ∑ g : Sl2Gen,
                  (sl2Coeff (y (σ (Fin.castAdd (j' + 1) 0))).1
                    (y (σ (Fin.castAdd (j' + 1) 1))).1 g : k) *
                  symProd k m n
                    (ω (Fin.cons (g, (y (σ (Fin.castAdd (j' + 1) 0))).2 +
                        (y (σ (Fin.castAdd (j' + 1) 1))).2 + 1)
                      (fun a' : Fin i' => y (σ (Fin.castAdd (j' + 1) a'.succ.succ)))))
                    (η (fun b : Fin (j' + 1) => y (σ (Fin.natAdd (i' + 2) b)))) col := by
            intro α
            rw [← Equiv.sum_comp (Equiv.mulRight (sumPerm α⁻¹ (1 : Equiv.Perm (Fin (j' + 1)))))]
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hmr : ∀ t, (Equiv.mulRight (sumPerm α⁻¹ (1 : Equiv.Perm (Fin (j' + 1)))) σ) t =
                σ (sumPerm α⁻¹ (1 : Equiv.Perm (Fin (j' + 1))) t) := fun _ => rfl
            have hinv : ∀ t : Fin (i' + 2), α⁻¹ (α t) = t := fun t => Equiv.symm_apply_apply α t
            simp_rw [hmr, sumPerm_castAdd, sumPerm_natAdd, hinv]
            simp only [Equiv.Perm.coe_one, id_eq]
            have hsgn : signK (k := k)
                (Equiv.mulRight (sumPerm α⁻¹ (1 : Equiv.Perm (Fin (j' + 1)))) σ) *
                signK (k := k) α = signK σ := by
              change signK (k := k) (σ * sumPerm α⁻¹ 1) * signK α = signK σ
              rw [signK_mul, sign_sumPerm, signK_inv]
              have h1s : signK (k := k) (1 : Equiv.Perm (Fin (j' + 1))) = 1 := by simp [signK]
              rw [h1s, mul_one, mul_assoc, signK_mul_self, mul_one]
            rw [hsgn]
          simp_rw [hα, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
            nsmul_eq_mul]
          ring
        rw [hinner]
        -- Reindex `σ : Perm (Fin (i'+2+(j'+1)))` to `Perm (Fin (M+2))` via `Equiv.permCongr eCast`!
        have hcastSA :
            ∑ σ : Equiv.Perm (Fin (i' + 1 + 1 + (j' + 1))), signK (k := k) σ *
              ∑ g : Sl2Gen,
                (sl2Coeff (x (Fin.cast (by omega) (σ (Fin.castAdd (j' + 1) 0)))).1
                  (x (Fin.cast (by omega) (σ (Fin.castAdd (j' + 1) 1)))).1 g : k) *
                symProd k m n
                  (ω (Fin.cons (g, (x (Fin.cast (by omega) (σ (Fin.castAdd (j' + 1) 0)))).2 +
                      (x (Fin.cast (by omega) (σ (Fin.castAdd (j' + 1) 1)))).2 + 1)
                    (fun a' : Fin i' =>
                      x (Fin.cast (by omega) (σ (Fin.castAdd (j' + 1) a'.succ.succ))))))
                  (η (fun b : Fin (j' + 1) =>
                    x (Fin.cast (by omega) (σ (Fin.natAdd (i' + 2) b))))) col =
            SA := by
          rw [← Equiv.sum_comp (Equiv.permCongr eCast).symm]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hsgn : signK (k := k) ((Equiv.permCongr eCast).symm σ) = signK σ := by
            simp [signK, Equiv.Perm.sign_permCongr]
          rw [hsgn]
          have hpt : ∀ t : Fin (i' + 1 + 1 + (j' + 1)),
              Fin.cast (by omega : i' + 1 + 1 + (j' + 1) = M + 2)
                (((Equiv.permCongr eCast).symm σ) t) = σ (eCast t) := by
            intro t
            change eCast (eCast.symm (σ (eCast t))) = σ (eCast t)
            exact eCast.apply_symm_apply _
          have he0 : eCast (Fin.castAdd (j' + 1) 0) = (0 : Fin (M + 2)) := Fin.ext (by simp [eCast])
          have he1 : eCast (Fin.castAdd (j' + 1) 1) = (1 : Fin (M + 2)) := Fin.ext (by simp [eCast])
          have hea : ∀ a' : Fin i', eCast (Fin.castAdd (j' + 1) a'.succ.succ) =
              (⟨a'.1, by omega⟩ : Fin M).succ.succ := fun a' => Fin.ext (by simp [eCast])
          have heb : ∀ b : Fin (j' + 1), eCast (Fin.natAdd (i' + 2) b) =
              (⟨i' + b.1, by omega⟩ : Fin M).succ.succ := fun b => Fin.ext (by simp [eCast]; omega)
          simp_rw [hpt, he0, he1, hea, heb]
        simp only [Function.comp_apply]
        rw [hcastSA]
        have hi2 : ((i' + 2).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hifac : (i'.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hj1fac : ((j' + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2ne : (2 : k) ≠ 0 := two_ne_zero
        push_cast
        field_simp [hi2, hifac, hj1fac, h2ne]
      -- Step 3: Match second RHS term `cupPerm ω (ceDiffPerm η) x col` with `-(2 * (i'+1)! * j'!)⁻¹
      -- * SB`!
      have hRHSB : cupPerm ω (ceDiffPerm η) x col =
          -(2 * ((i' + 1).factorial : k) * (j'.factorial : k))⁻¹ * SB := by
        unfold cupPerm ceDiffPerm
        simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
        -- First cancel `α : Perm (Fin (j' + 2))`!
        have hlin : ∀ σ : Equiv.Perm (Fin (M + 2)),
            symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
              (-(2 * (j'.factorial : k))⁻¹ •
                ∑ α : Equiv.Perm (Fin (j' + 2)), signK (k := k) α •
                  ∑ g : Sl2Gen,
                    (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (α 0)))).1
                      (x (σ (Fin.natAdd (i' + 1) (α 1)))).1 g : k) •
                    η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (α 0)))).2 +
                        (x (σ (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                      (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col =
            -(2 * (j'.factorial : k))⁻¹ *
              ∑ α : Equiv.Perm (Fin (j' + 2)), signK (k := k) α *
                ∑ g : Sl2Gen,
                  (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (α 0)))).1
                    (x (σ (Fin.natAdd (i' + 1) (α 1)))).1 g : k) *
                  symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
                    (η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (α 0)))).2 +
                        (x (σ (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                      (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col := by
          intro σ
          rw [symProd_smul_right, symProd_sum_right]
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun α _ => ?_
          rw [symProd_smul_right, symProd_sum_right]
          simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
          congr 1
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [symProd_smul_right]; rfl
        simp_rw [hlin]
        have hswap :
            ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
              (-(2 * (j'.factorial : k))⁻¹ *
                ∑ α : Equiv.Perm (Fin (j' + 2)), signK (k := k) α *
                  ∑ g : Sl2Gen,
                    (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (α 0)))).1
                      (x (σ (Fin.natAdd (i' + 1) (α 1)))).1 g : k) *
                    symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
                      (η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (α 0)))).2 +
                          (x (σ (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                        (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col) =
            -(2 * (j'.factorial : k))⁻¹ *
              ∑ α : Equiv.Perm (Fin (j' + 2)),
                ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ * signK (k := k) α *
                  ∑ g : Sl2Gen,
                    (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (α 0)))).1
                      (x (σ (Fin.natAdd (i' + 1) (α 1)))).1 g : k) *
                    symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
                      (η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (α 0)))).2 +
                          (x (σ (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                        (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col
                          := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun σ _ =>
            Finset.sum_congr rfl fun g _ => by ring
        rw [show (∑ σ : Equiv.Perm (Fin ((i' + 1) + (j' + 2))), signK (k := k) σ *
            (-(2 * (j'.factorial : k))⁻¹ *
              ∑ α : Equiv.Perm (Fin (j' + 2)), signK (k := k) α *
                ∑ g : Sl2Gen,
                  (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (α 0)))).1
                    (x (σ (Fin.natAdd (i' + 1) (α 1)))).1 g : k) *
                  symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
                    (η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (α 0)))).2 +
                        (x (σ (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                      (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col)) = _
          from hswap]
        -- Reindex `σ ↦ σ * sumPerm 1 α⁻¹` and THEN `σ ↦ σ * (π * π)` with `π = shiftPerm ⟨i' + 2,
        -- _⟩`!
        have hα : ∀ α : Equiv.Perm (Fin (j' + 2)),
            ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ * signK (k := k) α *
              ∑ g : Sl2Gen,
                (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (α 0)))).1
                  (x (σ (Fin.natAdd (i' + 1) (α 1)))).1 g : k) *
                symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
                  (η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (α 0)))).2 +
                      (x (σ (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                    (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col = SB
                      := by
          intro α
          let pα : Equiv.Perm (Fin (M + 2)) :=
            @sumPerm (i' + 1) (j' + 2) (1 : Equiv.Perm (Fin (i' + 1))) α⁻¹
          rw [← Equiv.sum_comp (Equiv.mulRight pα)]
          have h1 :
              ∑ σ : Equiv.Perm (Fin (M + 2)),
                signK (k := k) (Equiv.mulRight pα σ) *
                  signK (k := k) α *
                ∑ g : Sl2Gen,
                  (sl2Coeff (x ((Equiv.mulRight pα σ) (Fin.natAdd (i' + 1) (α 0)))).1
                    (x ((Equiv.mulRight pα σ) (Fin.natAdd (i' + 1) (α 1)))).1 g : k) *
                  symProd k m n
                    (ω (fun a : Fin (i' + 1) => x ((Equiv.mulRight pα σ) (Fin.castAdd (j' + 2) a))))
                    (η (Fin.cons (g, (x ((Equiv.mulRight pα σ) (Fin.natAdd (i' + 1) (α 0)))).2 +
                        (x ((Equiv.mulRight pα σ) (Fin.natAdd (i' + 1) (α 1)))).2 + 1)
                      (fun b' : Fin j' => x ((Equiv.mulRight pα σ)
                        (Fin.natAdd (i' + 1) (α b'.succ.succ)))))) col =
              ∑ σ : Equiv.Perm (Fin (M + 2)), signK (k := k) σ *
                ∑ g : Sl2Gen,
                  (sl2Coeff (x (σ (Fin.natAdd (i' + 1) (0 : Fin (j' + 2))))).1
                    (x (σ (Fin.natAdd (i' + 1) (1 : Fin (j' + 2))))).1 g : k) *
                  symProd k m n (ω (fun a : Fin (i' + 1) => x (σ (Fin.castAdd (j' + 2) a))))
                    (η (Fin.cons (g, (x (σ (Fin.natAdd (i' + 1) (0 : Fin (j' + 2))))).2 +
                        (x (σ (Fin.natAdd (i' + 1) (1 : Fin (j' + 2))))).2 + 1)
                      (fun b' : Fin j' => x (σ (Fin.natAdd (i' + 1) b'.succ.succ))))) col := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            have hmr : ∀ t, (Equiv.mulRight pα σ) t =
                σ (sumPerm (1 : Equiv.Perm (Fin (i' + 1))) α⁻¹ t) := fun _ => rfl
            have hinv : ∀ t : Fin (j' + 2), α⁻¹ (α t) = t := fun t => Equiv.symm_apply_apply α t
            simp_rw [hmr, sumPerm_castAdd, sumPerm_natAdd, hinv]
            simp only [Equiv.Perm.coe_one, id_eq]
            have hsgn : signK (k := k) (Equiv.mulRight pα σ) * signK (k := k) α = signK σ := by
              change signK (k := k) (σ * sumPerm 1 α⁻¹) * signK α = signK σ
              rw [signK_mul, sign_sumPerm, signK_inv]
              have h1s : signK (k := k) (1 : Equiv.Perm (Fin (i' + 1))) = 1 := by simp [signK]
              rw [h1s, one_mul, mul_assoc, signK_mul_self, mul_one]
            rw [hsgn]
          rw [h1]
          -- Now reindex `σ ↦ σ * (π * π)⁻¹` where `π := shiftPerm ⟨i' + 2, by omega⟩`!
          set π : Equiv.Perm (Fin (M + 2)) := shiftPerm (⟨i' + 2, by omega⟩ : Fin (M + 2))
          have hπ_lt : ∀ t : Fin (M + 1), t.1 ≤ i' + 1 → π t.succ = t.castSucc := by
            intro t ht
            rw [shiftPerm_succ, Fin.succAbove_of_castSucc_lt]
            simp [Fin.lt_def]; omega
          have hπ_gt : ∀ t : Fin (M + 1), i' + 1 < t.1 → π t.succ = t.succ := by
            intro t ht
            rw [shiftPerm_succ, Fin.succAbove_of_le_castSucc]
            simp [Fin.le_def]; omega
          have hππ0 : (π * π) (0 : Fin (M + 2)) = Fin.natAdd (i' + 1) (0 : Fin (j' + 2)) := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            have hπ0 : π (0 : Fin (M + 2)) = ⟨i' + 2, by omega⟩ := shiftPerm_zero _
            have heq : (⟨i' + 2, by omega⟩ : Fin (M + 2)) =
              (⟨i' + 1, by omega⟩ : Fin (M + 1)).succ :=
              Fin.ext (by simp)
            rw [hπ0, heq, hπ_lt ⟨i' + 1, by omega⟩ (le_refl _)]
            exact Fin.ext (by simp)
          have hππ1 : (π * π) (1 : Fin (M + 2)) = Fin.natAdd (i' + 1) (1 : Fin (j' + 2)) := by
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            have h1s : (1 : Fin (M + 2)) = (0 : Fin (M + 1)).succ := rfl
            rw [h1s, hπ_lt 0 (by simp)]
            change π 0 = Fin.natAdd (i' + 1) (1 : Fin (j' + 2))
            rw [shiftPerm_zero]
            exact Fin.ext (by simp)
          have hππa : ∀ a : Fin (i' + 1),
              (π * π) (Fin.castAdd j' a).succ.succ = Fin.castAdd (j' + 2) a := by
            intro a
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            rw [hπ_lt (Fin.castAdd j' a).succ (by simp; omega)]
            have hc : (Fin.castAdd j' a).succ.castSucc = (Fin.castAdd (j' + 1) a).succ :=
              Fin.ext (by simp)
            rw [hc, hπ_lt (Fin.castAdd (j' + 1) a) (by simp)]
            exact Fin.ext (by simp)
          have hππb : ∀ b' : Fin j',
              (π * π) (Fin.natAdd (i' + 1) b').succ.succ = Fin.natAdd (i' + 1) b'.succ.succ := by
            intro b'
            simp only [Equiv.Perm.coe_mul, Function.comp_apply]
            have h1 : π (Fin.natAdd (i' + 1) b').succ.succ = (Fin.natAdd (i' + 1) b').succ.succ :=
              hπ_gt (Fin.natAdd (i' + 1) b').succ (by simp)
            rw [h1, h1]
            exact Fin.ext (by simp; omega)
          rw [← Equiv.sum_comp (Equiv.mulRight (π * π)⁻¹)]
          refine Finset.sum_congr rfl fun σ _ => ?_
          change signK (k := k) (σ * (π * π)⁻¹) * _ = _
          have hsgn : signK (k := k) (σ * (π * π)⁻¹) = signK σ := by
            rw [signK_mul, signK_inv, signK_mul, signK_mul_self, mul_one]
          rw [hsgn]
          have hinv0 : (π * π)⁻¹ (Fin.natAdd (i' + 1) (0 : Fin (j' + 2))) = 0 :=
            (Equiv.symm_apply_eq (π * π)).mpr hππ0.symm
          have hinv1 : (π * π)⁻¹ (Fin.natAdd (i' + 1) (1 : Fin (j' + 2))) = 1 :=
            (Equiv.symm_apply_eq (π * π)).mpr hππ1.symm
          have hinva : ∀ a : Fin (i' + 1),
              (π * π)⁻¹ (Fin.castAdd (j' + 2) a) = (Fin.castAdd j' a).succ.succ := fun a =>
            (Equiv.symm_apply_eq (π * π)).mpr (hππa a).symm
          have hinvb : ∀ b' : Fin j',
              (π * π)⁻¹ (Fin.natAdd (i' + 1) b'.succ.succ) = (Fin.natAdd (i' + 1) b').succ.succ :=
            fun b' => (Equiv.symm_apply_eq (π * π)).mpr (hππb b').symm
          have hmr : ∀ p, (Equiv.mulRight (π * π)⁻¹ σ) p = σ ((π * π)⁻¹ p) := fun _ => rfl
          simp_rw [hmr, hinv0, hinv1, hinva, hinvb]
        simp_rw [hα, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
          nsmul_eq_mul]
        have hj2 : ((j' + 2).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hjfac : (j'.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hi1fac : ((i' + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h2ne : (2 : k) ≠ 0 := two_ne_zero
        push_cast
        field_simp [hj2, hjfac, hi1fac, h2ne]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hLHS, hRHSA, hRHSB]

lemma cupRaw_isCocycle [CharZero k] {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsCocycle ω) (hη : IsCocycle η) :
    IsCocycle (cupRaw ω η) := by
  refine ⟨cupRaw_isInvCochain hω.1 hη.1, ?_⟩
  rw [ceDiffRaw_cupRaw ω η hω.1.1 hη.1.1, hω.2, hη.2]
  have h1 : cupRaw (0 : RawCochain k (i + 1) m) η = 0 := by
    ext x c; simp [cupRaw, symProd_zero_left]
  have h2 : cupRaw ω (0 : RawCochain k (j + 1) n) = 0 := by
    ext x c; simp [cupRaw, symProd_zero_right]
  rw [h1, h2, castCochain_zero, smul_zero, add_zero]

lemma cupRaw_isCoboundary_left [CharZero k] {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsCoboundary ω) (hη : IsCocycle η) :
    IsCoboundary (cupRaw ω η) := by
  cases i with
  | zero =>
    have h0 : ω = 0 := hω
    subst h0
    have hcup0 : cupRaw (0 : RawCochain k 0 m) η = 0 := by
      ext x c; simp [cupRaw, symProd_zero_left]
    rw [hcup0]
    cases j with
    | zero => rfl
    | succ j' => exact ⟨0, IsInvCochain.zero, ceDiffRaw_zero⟩
  | succ i' =>
    rcases hω with ⟨θ, hθ, rfl⟩
    have hleib := ceDiffRaw_cupRaw θ η hθ.1 hη.1.1
    rw [hη.2] at hleib
    have h2 : cupRaw θ (0 : RawCochain k (j + 1) n) = 0 := by
      ext x c; simp [cupRaw, symProd_zero_right]
    rw [h2, smul_zero, add_zero] at hleib
    have hcast : cupRaw (ceDiffRaw θ) η =
        castCochain (by omega : i' + j + 1 = i' + 1 + j) (ceDiffRaw (cupRaw θ η)) := by
      rw [hleib, castCochain_symm_cancel]
    cases j with
    | zero =>
      refine ⟨cupRaw θ η, cupRaw_isInvCochain hθ hη.1, ?_⟩
      have hcast0 : castCochain (by omega : i' + 0 + 1 = i' + 1 + 0)
          (ceDiffRaw (cupRaw θ η)) = ceDiffRaw (cupRaw θ η) := rfl
      rw [← hcast0]
      exact hcast.symm
    | succ j' =>
      refine ⟨castCochain (by omega : i' + (j' + 1) = i' + 1 + j') (cupRaw θ η),
        castCochain_isInvCochain _ (cupRaw_isInvCochain hθ hη.1), ?_⟩
      rw [ceDiffRaw_castCochain]
      exact hcast.symm

lemma cupRaw_isCoboundary_right [CharZero k] {i j m n : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsCocycle ω) (hη : IsCoboundary η) :
    IsCoboundary (cupRaw ω η) := by
  cases j with
  | zero =>
    have h0 : η = 0 := hη
    subst h0
    have hcup0 : cupRaw ω (0 : RawCochain k 0 n) = 0 := by
      ext x c; simp [cupRaw, symProd_zero_right]
    rw [hcup0]
    cases i with
    | zero => rfl
    | succ i' => exact ⟨0, IsInvCochain.zero, ceDiffRaw_zero⟩
  | succ j' =>
    rcases hη with ⟨θ, hθ, rfl⟩
    have hleib := ceDiffRaw_cupRaw ω θ hω.1.1 hθ.1
    rw [hω.2] at hleib
    have h1 : cupRaw (0 : RawCochain k (i + 1) m) θ = 0 := by
      ext x c; simp [cupRaw, symProd_zero_left]
    rw [h1, castCochain_zero, zero_add] at hleib
    refine ⟨(-1 : k) ^ i • cupRaw ω θ,
      IsInvCochain.smul _ (cupRaw_isInvCochain hω.1 hθ), ?_⟩
    rw [ceDiffRaw_smul, hleib, smul_smul, ← pow_add, ← two_mul, pow_mul]
    simp

end Complex

/-! ### Section 5: Loop-Degree Grading, `argCasimir`, and Garland–Lepowsky Laplacian -/

section Laplacian

variable {k : Type} [Field k]

/-- Total loop-rotation degree of a tuple `x : Fin i → LoopGen`, where `(a, r)` has degree `r +
1`. -/
def loopDegTuple {i : ℕ} (x : Fin i → LoopGen) : ℕ :=
  ∑ p : Fin i, ((x p).2 + 1)

/-- Predicate that a raw cochain is homogeneous of loop-rotation degree `d`. -/
def IsHomogDeg {i n : ℕ} (d : ℕ) (ω : RawCochain k i n) : Prop :=
  ∀ x : Fin i → LoopGen, loopDegTuple x ≠ d → ω x = 0

/-- Projection of a raw cochain onto loop-rotation degree `d`. -/
def projDeg {i n : ℕ} (d : ℕ) (ω : RawCochain k i n) : RawCochain k i n :=
  fun x => if loopDegTuple x = d then ω x else 0

lemma loopDegTuple_comp_perm {i : ℕ} (x : Fin i → LoopGen) (σ : Equiv.Perm (Fin i)) :
    loopDegTuple (x ∘ σ) = loopDegTuple x := by
  unfold loopDegTuple
  exact Equiv.sum_comp σ (fun p => (x p).2 + 1)

lemma loopDegTuple_update_fst {i : ℕ} (x : Fin i → LoopGen) (p : Fin i) (c : Sl2Gen) :
    loopDegTuple (Function.update x p (c, (x p).2)) = loopDegTuple x := by
  unfold loopDegTuple
  refine Finset.sum_congr rfl fun q _ => ?_
  by_cases h : q = p
  · subst h; simp
  · rw [Function.update_of_ne h]

lemma loopDegTuple_cons_bracket {m : ℕ} (y : Fin (m + 2) → LoopGen) (c : Sl2Gen) :
    loopDegTuple (Fin.cons (α := fun _ => LoopGen) (c, (y 0).2 + (y 1).2 + 1)
      (fun t : Fin m => y t.succ.succ)) = loopDegTuple y := by
  unfold loopDegTuple
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, Fin.succ_zero_eq_one]
  omega

lemma loopDegTuple_cons_split {r : ℕ} (y : Fin (r + 1) → LoopGen)
    (a b : Sl2Gen) {r1 : ℕ} (hr1 : r1 < (y 0).2) :
    loopDegTuple (Fin.cons (α := fun _ => LoopGen) (a, r1)
      (Fin.cons (α := fun _ => LoopGen) (b, (y 0).2 - 1 - r1)
        (fun t : Fin r => y t.succ))) = loopDegTuple y := by
  unfold loopDegTuple
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]
  omega

omit [Field k] in
lemma loopDegTuple_zero (x : Fin 0 → LoopGen) : loopDegTuple x = 0 := by
  simp [loopDegTuple]

lemma projDeg_isHomogDeg {i n : ℕ} (d : ℕ) (ω : RawCochain k i n) :
    IsHomogDeg d (projDeg d ω) := by
  intro x hx; simp [projDeg, hx]

lemma projDeg_of_isHomogDeg {i n : ℕ} {d : ℕ} {ω : RawCochain k i n} (hω : IsHomogDeg d ω) :
    projDeg d ω = ω := by
  ext x j
  unfold projDeg
  split_ifs with h
  · rfl
  · simp [hω x h]

lemma projDeg_zero {i n : ℕ} (d : ℕ) : projDeg d (0 : RawCochain k i n) = 0 := by
  ext x j; simp [projDeg]

lemma projDeg_add {i n : ℕ} (d : ℕ) (ω₁ ω₂ : RawCochain k i n) :
    projDeg d (ω₁ + ω₂) = projDeg d ω₁ + projDeg d ω₂ := by
  ext x j; simp only [projDeg, Pi.add_apply]; split_ifs <;> simp

lemma projDeg_smul {i n : ℕ} (d : ℕ) (r : k) (ω : RawCochain k i n) :
    projDeg d (r • ω) = r • projDeg d ω := by
  ext x j; simp only [projDeg, Pi.smul_apply]; split_ifs <;> simp

lemma projDeg_isAlternating {i n : ℕ} (d : ℕ) {ω : RawCochain k i n} (hω : IsAlternating ω) :
    IsAlternating (projDeg d ω) := by
  refine ⟨fun x σ => ?_, fun x a b hab hxa => ?_⟩
  · simp only [projDeg, loopDegTuple_comp_perm]
    split_ifs
    · exact hω.1 x σ
    · simp
  · simp only [projDeg, hω.2 x a b hab hxa, ite_self]

lemma projDeg_isContinuous {i n : ℕ} (d : ℕ) (ω : RawCochain k i n) :
    IsContinuous (projDeg d ω) := by
  refine ⟨d, fun x ⟨p, hp⟩ => ?_⟩
  unfold projDeg
  rw [if_neg]
  have hge : (x p).2 + 1 ≤ loopDegTuple x :=
    Finset.single_le_sum (f := fun q : Fin i => (x q).2 + 1) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ p)
  omega

lemma projDeg_isSl2Invariant {i n : ℕ} (d : ℕ) {ω : RawCochain k i n} (hω : IsSl2Invariant ω) :
    IsSl2Invariant (projDeg d ω) := by
  intro X x
  simp only [projDeg, argAct]
  split_ifs with hd
  · rw [hω X x]
    unfold argAct
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => ?_
    rw [if_pos (by rw [loopDegTuple_update_fst, hd])]
  · rw [vAct_zero]
    symm
    refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun c _ => ?_
    rw [if_neg (by rw [loopDegTuple_update_fst]; exact hd), smul_zero]

lemma projDeg_isInvCochain {i n : ℕ} (d : ℕ) {ω : RawCochain k i n} (hω : IsInvCochain ω) :
    IsInvCochain (projDeg d ω) :=
  ⟨projDeg_isAlternating d hω.1, projDeg_isContinuous d ω, projDeg_isSl2Invariant d hω.2.2⟩

lemma ceDiffRaw_projDeg [CharZero k] {i n : ℕ} (d : ℕ) {ω : RawCochain k i n}
    (hω : IsAlternating ω) :
    ceDiffRaw (projDeg d ω) = projDeg d (ceDiffRaw ω) := by
  cases i with
  | zero => ext x j; simp [ceDiffRaw, projDeg]
  | succ m =>
    rw [ceDiffRaw_eq_perm (projDeg d ω) (projDeg_isAlternating d hω), ceDiffRaw_eq_perm ω hω]
    ext x j
    simp only [ceDiffPerm, projDeg]
    split_ifs with hd
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have hdeg : loopDegTuple (Fin.cons (α := fun _ => LoopGen)
          (c, (x (σ 0)).2 + (x (σ 1)).2 + 1) (fun t : Fin m => x (σ t.succ.succ))) = d := by
        have := loopDegTuple_cons_bracket (x ∘ σ) c
        rwa [loopDegTuple_comp_perm, hd] at this
      rw [if_pos hdeg]
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun c _ => ?_))
      have hdeg : loopDegTuple (Fin.cons (α := fun _ => LoopGen)
          (c, (x (σ 0)).2 + (x (σ 1)).2 + 1) (fun t : Fin m => x (σ t.succ.succ))) ≠ d := by
        have := loopDegTuple_cons_bracket (x ∘ σ) c
        simp only [Function.comp_apply, loopDegTuple_comp_perm] at this
        rwa [this]
      rw [if_neg hdeg]; simp

lemma ceDiffStar_projDeg {m n : ℕ} (d : ℕ) (η : RawCochain k (m + 1) n) :
    ceDiffStar (projDeg d η) = projDeg d (ceDiffStar η) := by
  cases m with
  | zero => ext x j; simp [ceDiffStar, projDeg]
  | succ r =>
    ext x j
    simp only [ceDiffStar, projDeg]
    split_ifs with hd
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      congr 1
      refine Finset.sum_congr rfl fun σ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun r1 hr1 => ?_
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      have hdeg : loopDegTuple (Fin.cons (α := fun _ => LoopGen) (a, r1)
          (Fin.cons (α := fun _ => LoopGen) (b, (x (σ 0)).2 - 1 - r1)
            (fun t : Fin r => x (σ t.succ)))) = d := by
        have := loopDegTuple_cons_split (x ∘ σ) a b (Finset.mem_range.mp hr1)
        rwa [loopDegTuple_comp_perm, hd] at this
      rw [if_pos hdeg]
    · simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul, Pi.zero_apply]
      refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ =>
        mul_eq_zero_of_right _ (Finset.sum_eq_zero fun r1 hr1 =>
          Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_))
      have hdeg : loopDegTuple (Fin.cons (α := fun _ => LoopGen) (a, r1)
          (Fin.cons (α := fun _ => LoopGen) (b, (x (σ 0)).2 - 1 - r1)
            (fun t : Fin r => x (σ t.succ)))) ≠ d := by
        have := loopDegTuple_cons_split (x ∘ σ) a b (Finset.mem_range.mp hr1)
        simp only [Function.comp_apply, loopDegTuple_comp_perm] at this
        rwa [this]
      rw [if_neg hdeg]; simp

lemma sum_projDeg_eq {i n : ℕ} {ω : RawCochain k i n} {N : ℕ}
    (hN : ∀ x : Fin i → LoopGen, (∃ p : Fin i, N ≤ (x p).2) → ω x = 0) :
    ω = ∑ d ∈ Finset.range (i * (N + 1) + 1), projDeg d ω := by
  ext x j
  simp only [Finset.sum_apply, projDeg]
  by_cases hlt : ∀ p : Fin i, (x p).2 < N
  · have hbound : loopDegTuple x < i * (N + 1) + 1 := by
      have hle : loopDegTuple x ≤ ∑ _p : Fin i, (N + 1) :=
        Finset.sum_le_sum fun p _ => by have := hlt p; omega
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
      omega
    rw [Finset.sum_eq_single (loopDegTuple x)]
    · rw [if_pos rfl]
    · intro d _ hd; rw [if_neg (Ne.symm hd)]; rfl
    · intro h; exact (h (Finset.mem_range.mpr hbound)).elim
  · push Not at hlt
    have h0 : ω x = 0 := hN x hlt
    simp [h0]

lemma cupRaw_isHomogDeg {i j m n d₁ d₂ : ℕ}
    {ω : RawCochain k i m} {η : RawCochain k j n}
    (hω : IsHomogDeg d₁ ω) (hη : IsHomogDeg d₂ η) :
    IsHomogDeg (d₁ + d₂) (cupRaw ω η) := by
  intro x hdeg
  ext c
  simp only [cupRaw, Finset.sum_apply, Pi.zero_apply]
  refine Finset.sum_eq_zero fun σ _ => ?_
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    have hsum : loopDegTuple (fun a : Fin i => x (σ (Fin.castAdd j a))) +
        loopDegTuple (fun b : Fin j => x (σ (Fin.natAdd i b))) = loopDegTuple x := by
      unfold loopDegTuple
      dsimp only
      rw [← Fin.sum_univ_add (f := fun p : Fin (i + j) => (x (σ p)).2 + 1)]
      exact loopDegTuple_comp_perm x σ
    by_cases h1 : loopDegTuple (fun a : Fin i => x (σ (Fin.castAdd j a))) = d₁
    · have h2 : loopDegTuple (fun b : Fin j => x (σ (Fin.natAdd i b))) ≠ d₂ := by omega
      rw [hη _ h2, symProd_zero_right]; rfl
    · rw [hω _ h1, symProd_zero_left]; rfl
  · rfl

/-- Adjoint `sl_2` Casimir operator acting on the arguments of a raw cochain. -/
def argCasimir {i n : ℕ} (ω : RawCochain k i n) : RawCochain k i n :=
  argAct .h (argAct .h ω) + (2 : k) • argAct .e (argAct .f ω) +
    (2 : k) • argAct .f (argAct .e ω)

lemma vAct_argAct_comm {i n : ℕ} (X Y : Sl2Gen) (ω : RawCochain k i n) (x : Fin i → LoopGen) :
    vAct k n X (argAct Y ω x) = argAct Y (fun y => vAct k n X (ω y)) x := by
  simp only [argAct, vAct_sum, vAct_smul]

lemma argCasimir_of_isSl2Invariant {i n : ℕ} {ω : RawCochain k i n} (hω : IsSl2Invariant ω) :
    argCasimir ω = ((n * (n + 2) : ℕ) : k) • ω := by
  ext x j
  have hcomp : ∀ X Y : Sl2Gen,
      argAct X (argAct Y ω) x = vAct k n Y (vAct k n X (ω x)) := by
    intro X Y
    have h1 : argAct Y ω = fun y => vAct k n Y (ω y) := funext fun y => (hω Y y).symm
    rw [h1, ← vAct_argAct_comm, ← hω X x]
  simp only [argCasimir, Pi.add_apply, Pi.smul_apply, hcomp]
  have hcas := vCasimir_eq n (ω x)
  have hval := congrFun hcas j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hval ⊢
  rw [← hval]; ring

lemma argCasimir_expand {i n : ℕ} (ω : RawCochain k i n) (x : Fin i → LoopGen) :
    argCasimir ω x =
      (8 * (i : k)) • ω x +
      ∑ p : Fin i, ∑ q : Fin i,
        if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            (cas2Int (x p).1 (x q).1 c1 c2 : k) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0 := by
  have hexp : ∀ X Y : Sl2Gen,
      argAct X (argAct Y ω) x =
        (∑ p : Fin i, ∑ c : Sl2Gen,
          (∑ d : Sl2Gen, (sl2Coeff X (x p).1 d : k) * (sl2Coeff Y d c : k)) •
            ω (Function.update x p (c, (x p).2))) +
        (∑ p : Fin i, ∑ q : Fin i,
          if p ≠ q then
            ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
              ((sl2Coeff X (x p).1 c1 : k) * (sl2Coeff Y (x q).1 c2 : k)) •
                ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
          else 0) := by
    intro X Y
    simp only [argAct]
    -- Split `q = p` vs `q ≠ p` inside `argAct Y ω (update x p (d, ...))`!
    have hsplit : ∀ p : Fin i,
        (∑ d : Sl2Gen, (sl2Coeff X (x p).1 d : k) •
          ∑ q : Fin i, ∑ c2 : Sl2Gen,
            (sl2Coeff Y (Function.update x p (d, (x p).2) q).1 c2 : k) •
              ω (Function.update (Function.update x p (d, (x p).2)) q
                (c2, (Function.update x p (d, (x p).2) q).2))) =
        (∑ c : Sl2Gen,
          (∑ d : Sl2Gen, (sl2Coeff X (x p).1 d : k) * (sl2Coeff Y d c : k)) •
            ω (Function.update x p (c, (x p).2))) +
        (∑ q : Fin i,
          if p ≠ q then
            ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
              ((sl2Coeff X (x p).1 c1 : k) * (sl2Coeff Y (x q).1 c2 : k)) •
                ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
          else 0) := by
      intro p
      have hinner : ∀ d : Sl2Gen,
          (∑ q : Fin i, ∑ c2 : Sl2Gen,
            (sl2Coeff Y (Function.update x p (d, (x p).2) q).1 c2 : k) •
              ω (Function.update (Function.update x p (d, (x p).2)) q
                (c2, (Function.update x p (d, (x p).2) q).2))) =
          (∑ c : Sl2Gen, (sl2Coeff Y d c : k) • ω (Function.update x p (c, (x p).2))) +
          (∑ q : Fin i,
            if p ≠ q then
              ∑ c2 : Sl2Gen, (sl2Coeff Y (x q).1 c2 : k) •
                ω (Function.update (Function.update x p (d, (x p).2)) q (c2, (x q).2))
            else 0) := by
        intro d
        have hpart : ∀ q : Fin i,
            (∑ c2 : Sl2Gen,
              (sl2Coeff Y (Function.update x p (d, (x p).2) q).1 c2 : k) •
                ω (Function.update (Function.update x p (d, (x p).2)) q
                  (c2, (Function.update x p (d, (x p).2) q).2))) =
            (if q = p then
              ∑ c : Sl2Gen, (sl2Coeff Y d c : k) • ω (Function.update x p (c, (x p).2))
            else 0) +
            (if p ≠ q then
              ∑ c2 : Sl2Gen, (sl2Coeff Y (x q).1 c2 : k) •
                ω (Function.update (Function.update x p (d, (x p).2)) q (c2, (x q).2))
            else 0) := by
          intro q
          by_cases hqp : q = p
          · subst hqp
            rw [if_pos rfl, if_neg (not_not.mpr rfl), add_zero]
            refine Finset.sum_congr rfl fun c _ => ?_
            simp [Function.update_idem]
          · rw [if_neg hqp, if_pos (Ne.symm hqp), zero_add]
            simp [Function.update_of_ne hqp]
        simp_rw [hpart, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single p]
        · rw [if_pos rfl]
        · intro q _ hq; rw [if_neg hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, smul_add, Finset.sum_add_distrib]
      apply congrArg₂ (· + ·)
      · simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => by rw [Finset.sum_smul]
      · simp_rw [Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun c1 _ => ?_
          simp_rw [Finset.smul_sum, smul_smul]
        · simp
    simp_rw [hsplit, Finset.sum_add_distrib]
  simp only [argCasimir, Pi.add_apply, Pi.smul_apply, hexp]
  -- Combine 1-body via `cas1Int_id` and 2-body via `cas2Int`!
  ext j
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have h1 :
      (∑ p : Fin i, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff .h (x p).1 d : k) * (sl2Coeff .h d c : k)) *
          ω (Function.update x p (c, (x p).2)) j) +
      2 * (∑ p : Fin i, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff .e (x p).1 d : k) * (sl2Coeff .f d c : k)) *
          ω (Function.update x p (c, (x p).2)) j) +
      2 * (∑ p : Fin i, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff .f (x p).1 d : k) * (sl2Coeff .e d c : k)) *
          ω (Function.update x p (c, (x p).2)) j) =
      8 * (i : k) * ω x j := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    have hp : ∀ p : Fin i,
        (∑ c : Sl2Gen, (∑ d : Sl2Gen, (sl2Coeff .h (x p).1 d : k) * (sl2Coeff .h d c : k)) *
            ω (Function.update x p (c, (x p).2)) j) +
        (∑ c : Sl2Gen, 2 * ((∑ d : Sl2Gen, (sl2Coeff .e (x p).1 d : k) * (sl2Coeff .f d c : k)) *
            ω (Function.update x p (c, (x p).2)) j)) +
        (∑ c : Sl2Gen, 2 * ((∑ d : Sl2Gen, (sl2Coeff .f (x p).1 d : k) * (sl2Coeff .e d c : k)) *
            ω (Function.update x p (c, (x p).2)) j)) =
        8 * ω x j := by
      intro p
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hterm : ∀ c : Sl2Gen,
          (∑ d : Sl2Gen, (sl2Coeff .h (x p).1 d : k) * (sl2Coeff .h d c : k)) *
              ω (Function.update x p (c, (x p).2)) j +
          2 * ((∑ d : Sl2Gen, (sl2Coeff .e (x p).1 d : k) * (sl2Coeff .f d c : k)) *
              ω (Function.update x p (c, (x p).2)) j) +
          2 * ((∑ d : Sl2Gen, (sl2Coeff .f (x p).1 d : k) * (sl2Coeff .e d c : k)) *
              ω (Function.update x p (c, (x p).2)) j) =
          (if (x p).1 = c then (8 : k) else 0) * ω (Function.update x p (c, (x p).2)) j := by
        intro c
        have hid : (∑ d : Sl2Gen,
            ((sl2Coeff .h (x p).1 d : k) * (sl2Coeff .h d c : k) +
              2 * (sl2Coeff .e (x p).1 d : k) * (sl2Coeff .f d c : k) +
              2 * (sl2Coeff .f (x p).1 d : k) * (sl2Coeff .e d c : k))) =
            if (x p).1 = c then (8 : k) else 0 := by
          have hcast : ((∑ d : Sl2Gen,
              (sl2Coeff .h (x p).1 d * sl2Coeff .h d c +
                2 * sl2Coeff .e (x p).1 d * sl2Coeff .f d c +
                2 * sl2Coeff .f (x p).1 d * sl2Coeff .e d c) : ℤ) : k) =
              if (x p).1 = c then (8 : k) else 0 := by
            rw [cas1Int_id]; split_ifs <;> simp
          simpa [Int.cast_sum, Int.cast_add, Int.cast_mul, Int.cast_ofNat] using hcast
        rw [← hid, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun d _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single (x p).1]
      · rw [if_pos rfl]
        have : Function.update x p ((x p).1, (x p).2) = x := by simp
        rw [this]
      · intro c _ hc; rw [if_neg (Ne.symm hc), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp_rw [hp, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have h2 :
      (∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            ((sl2Coeff .h (x p).1 c1 : k) * (sl2Coeff .h (x q).1 c2 : k)) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j) +
      2 * (∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            ((sl2Coeff .e (x p).1 c1 : k) * (sl2Coeff .f (x q).1 c2 : k)) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j) +
      2 * (∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            ((sl2Coeff .f (x p).1 c1 : k) * (sl2Coeff .e (x q).1 c2 : k)) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j) =
      ∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            (cas2Int (x p).1 (x q).1 c1 c2 : k) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j := by
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    split_ifs
    · simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun c2 _ => ?_
      simp only [cas2Int]; push_cast; ring
    · simp
  calc _ = ((∑ p : Fin i, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff .h (x p).1 d : k) * (sl2Coeff .h d c : k)) *
          ω (Function.update x p (c, (x p).2)) j) +
      2 * (∑ p : Fin i, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff .e (x p).1 d : k) * (sl2Coeff .f d c : k)) *
          ω (Function.update x p (c, (x p).2)) j) +
      2 * (∑ p : Fin i, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff .f (x p).1 d : k) * (sl2Coeff .e d c : k)) *
          ω (Function.update x p (c, (x p).2)) j)) +
      ((∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            ((sl2Coeff .h (x p).1 c1 : k) * (sl2Coeff .h (x q).1 c2 : k)) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j) +
      2 * (∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            ((sl2Coeff .e (x p).1 c1 : k) * (sl2Coeff .f (x q).1 c2 : k)) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j) +
      2 * (∑ p : Fin i, ∑ q : Fin i,
        (if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            ((sl2Coeff .f (x p).1 c1 : k) * (sl2Coeff .e (x q).1 c2 : k)) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) j)) := by ring
    _ = 8 * (i : k) * ω x j +
        ∑ p : Fin i, ∑ q : Fin i,
          (if p ≠ q then
            ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
              (cas2Int (x p).1 (x q).1 c1 c2 : k) •
                ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
          else 0) j := by rw [h1, h2]

lemma argCasimir_deg_succ2 [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) :
    argCasimir ω x =
      (8 * ((r + 2 : ℕ) : k)) • ω x +
      (r.factorial : k)⁻¹ •
        ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ •
          ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
            (cas2Int (x (σ 0)).1 (x (σ 1)).1 c0 c1 : k) •
              ω (Fin.cons (c0, (x (σ 0)).2)
                (Fin.cons (c1, (x (σ 1)).2) (fun t : Fin r => x (σ t.succ.succ)))) := by
  rw [argCasimir_expand]
  congr 1
  ext j
  symm
  rw [← Equiv.sum_comp (insertZeroEquiv (r + 1)), Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hstep : ∀ p : Fin (r + 2),
      ∑ σ1 : Equiv.Perm (Fin (r + 1)),
        signK (k := k) (insertZeroEquiv (r + 1) (p, σ1)) *
          ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
            (cas2Int (x (insertZeroEquiv (r + 1) (p, σ1) 0)).1
              (x (insertZeroEquiv (r + 1) (p, σ1) 1)).1 c0 c1 : k) *
              ω (Fin.cons (c0, (x (insertZeroEquiv (r + 1) (p, σ1) 0)).2)
                (Fin.cons (c1, (x (insertZeroEquiv (r + 1) (p, σ1) 1)).2)
                  (fun t : Fin r => x (insertZeroEquiv (r + 1) (p, σ1) t.succ.succ)))) j =
      (r.factorial : k) *
        ∑ q : Fin (r + 2),
          (if p ≠ q then
            ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
              (cas2Int (x p).1 (x q).1 c0 c1 : k) •
                ω (Function.update (Function.update x p (c0, (x p).2)) q (c1, (x q).2))
          else 0) j := by
    intro p
    rw [← Equiv.sum_comp (insertZeroEquiv r), Fintype.sum_prod_type]
    have hinner : ∀ (q' : Fin (r + 1)) (τ : Equiv.Perm (Fin r)),
        signK (k := k) (insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ))) *
          ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
            (cas2Int (x (insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ)) 0)).1
              (x (insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ)) 1)).1 c0 c1 : k) *
              ω (Fin.cons (c0, (x (insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ)) 0)).2)
                (Fin.cons (c1, (x (insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ)) 1)).2)
                  (fun t : Fin r =>
                    x (insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ)) t.succ.succ)))) j =
        ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
          (cas2Int (x p).1 (x (p.succAbove q')).1 c0 c1 : k) *
            ω (Function.update (Function.update x p (c0, (x p).2)) (p.succAbove q')
              (c1, (x (p.succAbove q')).2)) j := by
      intro q' τ
      set σ0 : Equiv.Perm (Fin (r + 2)) := insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ))
      have h0 : σ0 0 = p := insertZeroEquiv_zero p _
      have h1 : σ0 1 = p.succAbove q' := by
        change insertZeroEquiv (r + 1) (p, insertZeroEquiv r (q', τ)) (0 : Fin (r + 1)).succ = _
        rw [insertZeroEquiv_succ, insertZeroEquiv_zero]
      rw [h0, h1, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c0 _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c1 _ => ?_
      have hcomp :
          Fin.cons (α := fun _ => LoopGen) (c0, (x p).2)
            (Fin.cons (α := fun _ => LoopGen) (c1, (x (p.succAbove q')).2)
              (fun t : Fin r => x (σ0 t.succ.succ))) =
          (Function.update (Function.update x p (c0, (x p).2)) (p.succAbove q')
            (c1, (x (p.succAbove q')).2)) ∘ ⇑σ0 := by
        funext u
        refine Fin.cases ?_ (fun v => Fin.cases ?_ (fun t => ?_) v) u
        · simp only [Fin.cons_zero, Function.comp_apply, h0]
          rw [Function.update_of_ne (Fin.succAbove_ne p q').symm, Function.update_self]
        · simp only [Fin.cons_succ, Fin.cons_zero, Function.comp_apply]
          have h1' : σ0 (0 : Fin (r + 1)).succ = p.succAbove q' := h1
          rw [h1', Function.update_self]
        · simp only [Fin.cons_succ, Function.comp_apply]
          have hne_p : σ0 t.succ.succ ≠ p := by
            rw [← h0]; exact σ0.injective.ne (Fin.succ_ne_zero _)
          have hne_q : σ0 t.succ.succ ≠ p.succAbove q' := by
            rw [← h1]
            exact σ0.injective.ne (by intro h; have := congrArg Fin.val h; simp at this)
          rw [Function.update_of_ne hne_q, Function.update_of_ne hne_p]
      rw [hcomp, hω.1]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hs := signK_mul_self (k := k) σ0
      simp only [signK] at hs ⊢
      calc ((Equiv.Perm.sign σ0 : ℤ) : k) *
            ((cas2Int (x p).1 (x (p.succAbove q')).1 c0 c1 : k) *
              (((Equiv.Perm.sign σ0 : ℤ) : k) *
                ω (Function.update (Function.update x p (c0, (x p).2)) (p.succAbove q')
                  (c1, (x (p.succAbove q')).2)) j))
          = (((Equiv.Perm.sign σ0 : ℤ) : k) * ((Equiv.Perm.sign σ0 : ℤ) : k)) *
              ((cas2Int (x p).1 (x (p.succAbove q')).1 c0 c1 : k) *
                ω (Function.update (Function.update x p (c0, (x p).2)) (p.succAbove q')
                  (c1, (x (p.succAbove q')).2)) j) := by ring
        _ = (cas2Int (x p).1 (x (p.succAbove q')).1 c0 c1 : k) *
              ω (Function.update (Function.update x p (c0, (x p).2)) (p.succAbove q')
                (c1, (x (p.succAbove q')).2)) j := by rw [hs, one_mul]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum]
    congr 1
    -- Match `∑ q' : Fin (r + 1), F (p.succAbove q')` with `∑ q : Fin (r + 2), if p ≠ q then F q
    -- else 0`!
    rw [Fin.sum_univ_succAbove _ p]
    rw [if_neg (not_not.mpr rfl), Pi.zero_apply, zero_add]
    refine Finset.sum_congr rfl fun q' _ => ?_
    rw [if_pos (Fin.succAbove_ne p q').symm]
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [hstep, ← Finset.mul_sum]
  have hfac : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  rw [inv_mul_cancel_left₀ hfac]

/-- Collapsed full-pair formula for `ceDiffRaw` on alternating cochains. -/
lemma ceDiffRaw_eq_full_pairs [CharZero k] {m n : ℕ} (ω : RawCochain k (m + 1) n)
    (hω : IsAlternating ω) (u : Fin (m + 2) → LoopGen) :
    ceDiffRaw ω u =
      (-(2 : k)⁻¹) •
        ∑ p : Fin (m + 2), ∑ q' : Fin (m + 1),
          ((-1 : k) ^ (p.1 + q'.1)) •
            ∑ c : Sl2Gen, (sl2Coeff (u p).1 (u (p.succAbove q')).1 c : k) •
              ω (Fin.cons (c, (u p).2 + (u (p.succAbove q')).2 + 1)
                (fun t : Fin m => u (p.succAbove (q'.succAbove t)))) := by
  rw [ceDiffRaw_eq_perm ω hω]
  ext j
  unfold ceDiffPerm
  rw [← Equiv.sum_comp (insertZeroEquiv (m + 1)), Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hstep : ∀ p : Fin (m + 2),
      ∑ σ1 : Equiv.Perm (Fin (m + 1)),
        signK (k := k) (insertZeroEquiv (m + 1) (p, σ1)) *
          ∑ c : Sl2Gen,
            (sl2Coeff (u (insertZeroEquiv (m + 1) (p, σ1) 0)).1
              (u (insertZeroEquiv (m + 1) (p, σ1) 1)).1 c : k) *
              ω (Fin.cons (c, (u (insertZeroEquiv (m + 1) (p, σ1) 0)).2 +
                  (u (insertZeroEquiv (m + 1) (p, σ1) 1)).2 + 1)
                (fun t : Fin m => u (insertZeroEquiv (m + 1) (p, σ1) t.succ.succ))) j =
      (m.factorial : k) *
        ∑ q' : Fin (m + 1), (-1 : k) ^ (p.1 + q'.1) *
          ∑ c : Sl2Gen, (sl2Coeff (u p).1 (u (p.succAbove q')).1 c : k) *
            ω (Fin.cons (c, (u p).2 + (u (p.succAbove q')).2 + 1)
              (fun t : Fin m => u (p.succAbove (q'.succAbove t)))) j := by
    intro p
    rw [← Equiv.sum_comp (insertZeroEquiv m), Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q' _ => ?_
    have hinner : ∀ τ : Equiv.Perm (Fin m),
        signK (k := k) (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ))) *
          ∑ c : Sl2Gen,
            (sl2Coeff (u (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 0)).1
              (u (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 1)).1 c : k) *
              ω (Fin.cons (c, (u (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 0)).2 +
                  (u (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 1)).2 + 1)
                (fun t : Fin m =>
                  u (insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) t.succ.succ))) j =
        (-1 : k) ^ (p.1 + q'.1) *
          ∑ c : Sl2Gen, (sl2Coeff (u p).1 (u (p.succAbove q')).1 c : k) *
            ω (Fin.cons (c, (u p).2 + (u (p.succAbove q')).2 + 1)
              (fun t : Fin m => u (p.succAbove (q'.succAbove t)))) j := by
      intro τ
      have h1 : insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) 1 = p.succAbove q' := by
        change insertZeroEquiv (m + 1) (p, insertZeroEquiv m (q', τ)) (0 : Fin (m + 1)).succ = _
        rw [insertZeroEquiv_succ, insertZeroEquiv_zero]
      simp only [insertZeroEquiv_zero, h1, insertZeroEquiv_succ, sign_insertZeroEquiv,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      have htail : (fun t : Fin m => u (p.succAbove (q'.succAbove (τ t)))) =
          (fun t : Fin m => u (p.succAbove (q'.succAbove t))) ∘ ⇑τ := rfl
      rw [htail, IsAlternating.perm_cons_tail hω]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hs := signK_mul_self (k := k) τ
      rw [pow_add]
      calc (-1 : k) ^ p.1 * ((-1 : k) ^ q'.1 * signK τ) *
            ((sl2Coeff (u p).1 (u (p.succAbove q')).1 c : k) *
              (signK τ * ω (Fin.cons (c, (u p).2 + (u (p.succAbove q')).2 + 1)
                (fun t => u (p.succAbove (q'.succAbove t)))) j))
          = (-1 : k) ^ p.1 * (-1 : k) ^ q'.1 * (signK τ * signK τ) *
              ((sl2Coeff (u p).1 (u (p.succAbove q')).1 c : k) *
                ω (Fin.cons (c, (u p).2 + (u (p.succAbove q')).2 + 1)
                  (fun t => u (p.succAbove (q'.succAbove t)))) j) := by ring
        _ = (-1 : k) ^ p.1 * (-1 : k) ^ q'.1 *
              ((sl2Coeff (u p).1 (u (p.succAbove q')).1 c : k) *
                ω (Fin.cons (c, (u p).2 + (u (p.succAbove q')).2 + 1)
                  (fun t => u (p.succAbove (q'.succAbove t)))) j) := by rw [hs, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hstep, ← Finset.mul_sum]
  have hfac : (m.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  field_simp [hfac, h2]

/-- Collapsed single-index formula for `ceDiffStar` on alternating cochains. -/
lemma ceDiffStar_eq_single_idx [CharZero k] {r n : ℕ} (η : RawCochain k (r + 2) n)
    (hη : IsAlternating η) (y : Fin (r + 1) → LoopGen) :
    ceDiffStar η y =
      (-(2 : k)⁻¹) •
        ∑ s : Fin (r + 1), ((-1 : k) ^ s.1) •
          ∑ r1 ∈ Finset.range (y s).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b (y s).1 : k) •
              η (Fin.cons (a, r1) (Fin.cons (b, (y s).2 - 1 - r1)
                (fun t : Fin r => y (s.succAbove t)))) := by
  ext j
  simp only [ceDiffStar]
  rw [← Equiv.sum_comp (insertZeroEquiv r), Fintype.sum_prod_type]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hstep : ∀ s : Fin (r + 1),
      ∑ τ : Equiv.Perm (Fin r),
        signK (k := k) (insertZeroEquiv r (s, τ)) *
          ∑ r1 ∈ Finset.range (y (insertZeroEquiv r (s, τ) 0)).2,
            ∑ a : Sl2Gen, ∑ b : Sl2Gen,
              (bCoeff a b (y (insertZeroEquiv r (s, τ) 0)).1 : k) *
                η (Fin.cons (a, r1)
                  (Fin.cons (b, (y (insertZeroEquiv r (s, τ) 0)).2 - 1 - r1)
                    (fun t : Fin r => y (insertZeroEquiv r (s, τ) t.succ)))) j =
      (r.factorial : k) * ((-1 : k) ^ s.1 *
        ∑ r1 ∈ Finset.range (y s).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b (y s).1 : k) *
            η (Fin.cons (a, r1) (Fin.cons (b, (y s).2 - 1 - r1)
              (fun t : Fin r => y (s.succAbove t)))) j) := by
    intro s
    have hinner : ∀ τ : Equiv.Perm (Fin r),
        signK (k := k) (insertZeroEquiv r (s, τ)) *
          ∑ r1 ∈ Finset.range (y (insertZeroEquiv r (s, τ) 0)).2,
            ∑ a : Sl2Gen, ∑ b : Sl2Gen,
              (bCoeff a b (y (insertZeroEquiv r (s, τ) 0)).1 : k) *
                η (Fin.cons (a, r1)
                  (Fin.cons (b, (y (insertZeroEquiv r (s, τ) 0)).2 - 1 - r1)
                    (fun t : Fin r => y (insertZeroEquiv r (s, τ) t.succ)))) j =
        (-1 : k) ^ s.1 *
          ∑ r1 ∈ Finset.range (y s).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b (y s).1 : k) *
              η (Fin.cons (a, r1) (Fin.cons (b, (y s).2 - 1 - r1)
                (fun t : Fin r => y (s.succAbove t)))) j := by
      intro τ
      simp only [insertZeroEquiv_zero, insertZeroEquiv_succ, sign_insertZeroEquiv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      have htail : (fun t : Fin r => y (s.succAbove (τ t))) =
          (fun t : Fin r => y (s.succAbove t)) ∘ ⇑τ := rfl
      rw [htail, IsAlternating.perm_cons2_tail hη]
      simp only [Pi.smul_apply, smul_eq_mul]
      have hs := signK_mul_self (k := k) τ
      calc (-1 : k) ^ s.1 * signK τ *
            ((bCoeff a b (y s).1 : k) *
              (signK τ * η (Fin.cons (a, r1) (Fin.cons (b, (y s).2 - 1 - r1)
                (fun t => y (s.succAbove t)))) j))
          = (-1 : k) ^ s.1 * (signK τ * signK τ) *
              ((bCoeff a b (y s).1 : k) *
                η (Fin.cons (a, r1) (Fin.cons (b, (y s).2 - 1 - r1)
                  (fun t => y (s.succAbove t)))) j) := by ring
        _ = (-1 : k) ^ s.1 *
              ((bCoeff a b (y s).1 : k) *
                η (Fin.cons (a, r1) (Fin.cons (b, (y s).2 - 1 - r1)
                  (fun t => y (s.succAbove t)))) j) := by rw [hs, mul_one]
    simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
      nsmul_eq_mul]
  simp_rw [hstep, ← Finset.mul_sum]
  have hfac : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  field_simp [hfac, h2]

/-- Garland–Lepowsky Laplacian in degree `i = 1`. -/
lemma laplacian_deg1 [CharZero k] {n d : ℕ} (ω : RawCochain k 1 n)
    (hω : IsAlternating ω) (hd : IsHomogDeg d ω) :
    ceDiffRaw (ceDiffStar ω) + ceDiffStar (ceDiffRaw ω) =
      (2 * (d : k)) • ω - (4 : k)⁻¹ • argCasimir ω := by
  have hdstar0 : ceDiffRaw (ceDiffStar ω) = 0 := rfl
  ext x j
  simp only [Pi.add_apply, hdstar0, Pi.zero_apply, zero_add]
  have hcas1 : argCasimir ω x = (8 : k) • ω x := by
    rw [argCasimir_expand]
    have h20 : (∑ p : Fin 1, ∑ q : Fin 1,
        if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            (cas2Int (x p).1 (x q).1 c1 c2 : k) •
              ω (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) = 0 := by
      refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun q _ => ?_
      rw [if_neg (not_not.mpr (Subsingleton.elim p q))]
    rw [h20, add_zero]
    simp
  rw [Pi.sub_apply, Pi.smul_apply, Pi.smul_apply, hcas1]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [ceDiffStar_eq_single_idx (ceDiffRaw ω) (ceDiffRaw_isAlternating hω)]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [Fin.val_zero, pow_zero, one_mul]
  have hinner : ∀ r1 ∈ Finset.range (x 0).2, ∀ a b : Sl2Gen,
      ceDiffRaw ω (Fin.cons (a, r1) (Fin.cons (b, (x 0).2 - 1 - r1)
        (fun t : Fin 0 => x ((0 : Fin 1).succAbove t)))) j =
      -∑ c : Sl2Gen, (sl2Coeff a b c : k) * ω (fun _ => (c, (x 0).2)) j := by
    intro r1 hr1 a b
    have hr1' : r1 < (x 0).2 := Finset.mem_range.mp hr1
    rw [ceDiffRaw_eq_full_pairs ω hω]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    rw [Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_one]
    have h10 : (1 : Fin 2).succAbove (0 : Fin 1) = 0 := by
      rw [Fin.succAbove_of_castSucc_lt]; rfl; decide
    rw [h10]
    simp only [Fin.val_zero, Fin.val_one, add_zero, pow_zero, pow_one, one_mul, neg_one_mul,
      Fin.succAbove_zero, Fin.cons_zero, Fin.cons_one, Fin.cons_succ]
    have hdeg1 : r1 + ((x 0).2 - 1 - r1) + 1 = (x 0).2 := by omega
    have hdeg2 : (x 0).2 - 1 - r1 + r1 + 1 = (x 0).2 := by omega
    have hfn : ∀ (c : Sl2Gen) (z : Fin 0 → LoopGen),
        Fin.cons (α := fun _ => LoopGen) (c, (x 0).2) z = fun _ : Fin 1 => (c, (x 0).2) := by
      intro c z; funext t; exact Fin.cases rfl (fun s => Fin.elim0 s) t
    simp_rw [hdeg1, hdeg2, hfn]
    have hanti : ∑ c : Sl2Gen, (sl2Coeff b a c : k) * ω (fun _ => (c, (x 0).2)) j =
        -∑ c : Sl2Gen, (sl2Coeff a b c : k) * ω (fun _ => (c, (x 0).2)) j := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sl2Coeff_antisymm b a c]; push_cast; ring
    rw [hanti]; ring
  have hsum :
      ∑ r1 ∈ Finset.range (x 0).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
        (bCoeff a b (x 0).1 : k) *
          ceDiffRaw ω (Fin.cons (a, r1) (Fin.cons (b, (x 0).2 - 1 - r1)
            (fun t : Fin 0 => x ((0 : Fin 1).succAbove t)))) j =
      -4 * ((x 0).2 : k) * ω x j := by
    have hr : ∀ r1 ∈ Finset.range (x 0).2,
        ∑ a : Sl2Gen, ∑ b : Sl2Gen, (bCoeff a b (x 0).1 : k) *
          ceDiffRaw ω (Fin.cons (a, r1) (Fin.cons (b, (x 0).2 - 1 - r1)
            (fun t : Fin 0 => x ((0 : Fin 1).succAbove t)))) j = -4 * ω x j := by
      intro r1 hr1
      simp_rw [hinner r1 hr1, mul_neg, Finset.sum_neg_distrib, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 1; arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      have hterm : ∀ c : Sl2Gen,
          ∑ b : Sl2Gen, ∑ a : Sl2Gen,
            (bCoeff a b (x 0).1 : k) * ((sl2Coeff a b c : k) * ω (fun _ => (c, (x 0).2)) j) =
          (if (x 0).1 = c then (4 : k) else 0) * ω (fun _ => (c, (x 0).2)) j := by
        intro c
        rw [Finset.sum_comm]
        have hid : (∑ a : Sl2Gen, ∑ b : Sl2Gen, (bCoeff a b (x 0).1 : k) * (sl2Coeff a b c : k)) =
            if (x 0).1 = c then (4 : k) else 0 := by
          have hcast : ((∑ a : Sl2Gen, ∑ b : Sl2Gen,
              bCoeff a b (x 0).1 * sl2Coeff a b c : ℤ) : k) =
              if (x 0).1 = c then (4 : k) else 0 := by
            rw [oneBody_id]; split_ifs <;> simp
          simpa [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using hcast
        rw [← hid, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_eq_single (x 0).1]
      · rw [if_pos rfl]
        have hx : (fun _ : Fin 1 => ((x 0).1, (x 0).2)) = x := by
          funext t; rw [Subsingleton.elim t 0]
        rw [hx]; ring
      · intro c _ hc; rw [if_neg (Ne.symm hc), zero_mul]
      · intro h; exact (h (Finset.mem_univ _)).elim
    rw [Finset.sum_congr rfl hr, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    ring
  rw [hsum]
  by_cases hdeg : loopDegTuple x = d
  · have hd_eq : (d : k) = ((x 0).2 : k) + 1 := by
      rw [← hdeg]
      simp only [loopDegTuple, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
      push_cast; ring
    rw [hd_eq]
    ring
  · rw [hd x hdeg]
    simp

/-- Pointwise 2-body cancellation identity for any alternating bilinear form `F`. -/
lemma twoBody_pointwise [CharZero k] (F : LoopGen → LoopGen → k)
    (hF : ∀ p q, F p q = -F q p) (a0 a1 : Sl2Gen) (m0 m1 : ℕ) :
    -(2 : k)⁻¹ * (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
        (bCoeff a b a0 : k) * (sl2Coeff a a1 c : k) * F (c, r1 + m1 + 1) (b, m0 - 1 - r1)) +
    (2 : k)⁻¹ * (∑ r1 ∈ Finset.range m1, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
        (bCoeff a b a1 : k) * (sl2Coeff a a0 c : k) * F (c, r1 + m0 + 1) (b, m1 - 1 - r1)) +
    (4 : k)⁻¹ * (∑ u ∈ Finset.range (m0 + m1 + 1), ∑ c : Sl2Gen, ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
        (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k) * F (b1, u) (b2, m0 + m1 - u)) =
    -(4 : k)⁻¹ * (∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
        (cas2Int a0 a1 b1 b2 : k) * F (b1, m0) (b2, m1)) := by
  have h2 : (2 : k) ≠ 0 := two_ne_zero
  set G : ℕ → k := fun u =>
    ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen, (cas2Int a0 a1 b1 b2 : k) * F (b1, u) (b2, m0 + m1 - u)
  have hcb_cast : ∀ (p1 p2 q1 q2 : Sl2Gen),
      ∑ a : Sl2Gen, (bCoeff a q1 p1 : k) * (sl2Coeff a p2 q2 : k) =
        (2 : k)⁻¹ * (cas2Int p1 p2 q1 q2 : k) := by
    intro p1 p2 q1 q2
    have hcast : ((2 * ∑ a : Sl2Gen, bCoeff a q1 p1 * sl2Coeff a p2 q2 : ℤ) : k) =
        (cas2Int p1 p2 q1 q2 : k) := by
      rw [cb_eq_cas2]
    have hmul : (2 : k) * ∑ a : Sl2Gen, (bCoeff a q1 p1 : k) * (sl2Coeff a p2 q2 : k) =
        (cas2Int p1 p2 q1 q2 : k) := by
      simpa [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using hcast
    calc ∑ a : Sl2Gen, (bCoeff a q1 p1 : k) * (sl2Coeff a p2 q2 : k)
        = (2 : k)⁻¹ * ((2 : k) * ∑ a : Sl2Gen, (bCoeff a q1 p1 : k) * (sl2Coeff a p2 q2 : k)) := by
          rw [inv_mul_cancel_left₀ h2]
      _ = (2 : k)⁻¹ * (cas2Int p1 p2 q1 q2 : k) := by rw [hmul]
  have hca_cast : ∀ (b1 b2 : Sl2Gen),
      ∑ c : Sl2Gen, (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k) =
        (2 : k)⁻¹ * ((cas2Int a0 a1 b2 b1 : k) - (cas2Int a0 a1 b1 b2 : k)) := by
    intro b1 b2
    have hcast : ((2 * ∑ c : Sl2Gen, sl2Coeff a0 a1 c * bCoeff b1 b2 c : ℤ) : k) =
        ((cas2Int a0 a1 b2 b1 - cas2Int a0 a1 b1 b2 : ℤ) : k) := by
      rw [ca_eq_cas2_diff]
    have hmul : (2 : k) * ∑ c : Sl2Gen, (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k) =
        (cas2Int a0 a1 b2 b1 : k) - (cas2Int a0 a1 b1 b2 : k) := by
      simpa [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_ofNat] using hcast
    calc ∑ c : Sl2Gen, (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k)
        = (2 : k)⁻¹ * ((2 : k) * ∑ c : Sl2Gen, (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k)) := by
          rw [inv_mul_cancel_left₀ h2]
      _ = (2 : k)⁻¹ * ((cas2Int a0 a1 b2 b1 : k) - (cas2Int a0 a1 b1 b2 : k)) := by rw [hmul]
  have hT1a :
      -(2 : k)⁻¹ * (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
          (bCoeff a b a0 : k) * (sl2Coeff a a1 c : k) * F (c, r1 + m1 + 1) (b, m0 - 1 - r1)) =
      (4 : k)⁻¹ * ∑ u ∈ Finset.range m0, G u := by
    rw [← Finset.sum_range_reflect (fun r1 =>
      ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
        (bCoeff a b a0 : k) * (sl2Coeff a a1 c : k) * F (c, r1 + m1 + 1) (b, m0 - 1 - r1)) m0]
    have hterm : ∀ u ∈ Finset.range m0,
        (∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
          (bCoeff a b a0 : k) * (sl2Coeff a a1 c : k) *
            F (c, (m0 - 1 - u) + m1 + 1) (b, m0 - 1 - (m0 - 1 - u))) =
        -(2 : k)⁻¹ * G u := by
      intro u hu
      have hu' : u < m0 := Finset.mem_range.mp hu
      have hd1 : (m0 - 1 - u) + m1 + 1 = m0 + m1 - u := by omega
      have hd2 : m0 - 1 - (m0 - 1 - u) = u := by omega
      simp_rw [hd1, hd2, hF (_, m0 + m1 - u) (_, u)]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
      have hpull : ∑ a : Sl2Gen, (bCoeff a b a0 : k) * (sl2Coeff a a1 c : k) *
            (-F (b, u) (c, m0 + m1 - u)) =
          (∑ a : Sl2Gen, (bCoeff a b a0 : k) * (sl2Coeff a a1 c : k)) *
            (-F (b, u) (c, m0 + m1 - u)) := by
        rw [Finset.sum_mul]
      rw [hpull, hcb_cast a0 a1 b c]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
  have hT1b :
      (2 : k)⁻¹ * (∑ r1 ∈ Finset.range m1, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
          (bCoeff a b a1 : k) * (sl2Coeff a a0 c : k) * F (c, r1 + m0 + 1) (b, m1 - 1 - r1)) =
      (4 : k)⁻¹ * ∑ r1 ∈ Finset.range m1, G (m0 + 1 + r1) := by
    have hterm : ∀ r1 ∈ Finset.range m1,
        (∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
          (bCoeff a b a1 : k) * (sl2Coeff a a0 c : k) * F (c, r1 + m0 + 1) (b, m1 - 1 - r1)) =
        (2 : k)⁻¹ * G (m0 + 1 + r1) := by
      intro r1 hr1
      have hr1' : r1 < m1 := Finset.mem_range.mp hr1
      have hd1 : r1 + m0 + 1 = m0 + 1 + r1 := by omega
      have hd2 : m1 - 1 - r1 = m0 + m1 - (m0 + 1 + r1) := by omega
      simp_rw [hd1, hd2]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      simp only [G, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => ?_
      have hpull : ∑ a : Sl2Gen, (bCoeff a b a1 : k) * (sl2Coeff a a0 c : k) *
            F (c, m0 + 1 + r1) (b, m0 + m1 - (m0 + 1 + r1)) =
          (∑ a : Sl2Gen, (bCoeff a b a1 : k) * (sl2Coeff a a0 c : k)) *
            F (c, m0 + 1 + r1) (b, m0 + m1 - (m0 + 1 + r1)) := by
        rw [Finset.sum_mul]
      rw [hpull, hcb_cast a1 a0 b c, cas2Int_symm a1 a0 b c]; ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]; ring
  have hT2 :
      (4 : k)⁻¹ * (∑ u ∈ Finset.range (m0 + m1 + 1), ∑ c : Sl2Gen, ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
          (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k) * F (b1, u) (b2, m0 + m1 - u)) =
      -(4 : k)⁻¹ * ∑ u ∈ Finset.range (m0 + m1 + 1), G u := by
    have hinner : ∀ u ∈ Finset.range (m0 + m1 + 1),
        (∑ c : Sl2Gen, ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
          (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k) * F (b1, u) (b2, m0 + m1 - u)) =
        (2 : k)⁻¹ *
          ((∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
              (cas2Int a0 a1 b2 b1 : k) * F (b1, u) (b2, m0 + m1 - u)) - G u) := by
      intro u _
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext b1; rw [Finset.sum_comm]
      have hstep : ∀ b1 b2 : Sl2Gen,
          ∑ c : Sl2Gen, (sl2Coeff a0 a1 c : k) * (bCoeff b1 b2 c : k) *
              F (b1, u) (b2, m0 + m1 - u) =
            (2 : k)⁻¹ * ((cas2Int a0 a1 b2 b1 : k) * F (b1, u) (b2, m0 + m1 - u) -
              (cas2Int a0 a1 b1 b2 : k) * F (b1, u) (b2, m0 + m1 - u)) := by
        intro b1 b2
        rw [← Finset.sum_mul, hca_cast b1 b2]; ring
      simp_rw [hstep, ← Finset.mul_sum, Finset.sum_sub_distrib, G]
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, Finset.sum_sub_distrib]
    have hrefl :
        ∑ u ∈ Finset.range (m0 + m1 + 1), ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
          (cas2Int a0 a1 b2 b1 : k) * F (b1, u) (b2, m0 + m1 - u) =
        -∑ u ∈ Finset.range (m0 + m1 + 1), G u := by
      rw [← Finset.sum_range_reflect (fun u =>
        ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
          (cas2Int a0 a1 b2 b1 : k) * F (b1, u) (b2, m0 + m1 - u)) (m0 + m1 + 1)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hu' : u < m0 + m1 + 1 := Finset.mem_range.mp hu
      have hd1 : m0 + m1 + 1 - 1 - u = m0 + m1 - u := by omega
      have hd2 : m0 + m1 - (m0 + m1 - u) = u := by omega
      simp_rw [hd1, hd2, hF (_, m0 + m1 - u) (_, u)]
      rw [Finset.sum_comm]
      simp only [G, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
    rw [hrefl]; ring
  have hsplit : ∑ u ∈ Finset.range (m0 + m1 + 1), G u =
      (∑ u ∈ Finset.range m0, G u) + G m0 + (∑ r1 ∈ Finset.range m1, G (m0 + 1 + r1)) := by
    have hnat : m0 + m1 + 1 = (m0 + 1) + m1 := by omega
    rw [hnat, Finset.sum_range_add, Finset.sum_range_succ]
  have hGm0 : G m0 = ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
      (cas2Int a0 a1 b1 b2 : k) * F (b1, m0) (b2, m1) := by
    simp only [G]
    have hsub : m0 + m1 - m0 = m1 := by omega
    simp_rw [hsub]
  rw [hT1a, hT1b, hT2, hsplit, ← hGm0]; ring

lemma ceDiffStar_zero {m n : ℕ} :
    ceDiffStar (0 : RawCochain k (m + 1) n) = 0 := by
  cases m with
  | zero => rfl
  | succ r => ext y j; simp [ceDiffStar]

def lapOneB {r n : ℕ} (ω : RawCochain k (r + 2) n) (x : Fin (r + 2) → LoopGen)
    (j : Fin (n + 1)) : k :=
  2 * (∑ p : Fin (r + 2), ((x p).2 : k)) * ω x j

def lapTwoB1 {r n : ℕ} (ω : RawCochain k (r + 2) n) (x : Fin (r + 2) → LoopGen)
    (j : Fin (n + 1)) : k :=
  -((r.factorial : k)⁻¹) *
    ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
      ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
        (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ 1)).1 c : k) *
          ω (Fin.cons (c, r1 + (x (σ 1)).2 + 1)
            (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
              (fun t : Fin r => x (σ t.succ.succ)))) j

def lapTwoB2 {r n : ℕ} (ω : RawCochain k (r + 2) n) (x : Fin (r + 2) → LoopGen)
    (j : Fin (n + 1)) : k :=
  (4 * (r.factorial : k))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
      ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
        ∑ r1 ∈ Finset.range ((x (σ 0)).2 + (x (σ 1)).2 + 1),
          ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
            (bCoeff b1 b2 c : k) *
              ω (Fin.cons (b1, r1)
                (Fin.cons (b2, (x (σ 0)).2 + (x (σ 1)).2 - r1)
                  (fun t : Fin r => x (σ t.succ.succ)))) j

def lapThreeB1 {r n : ℕ} (ω : RawCochain k (r + 2) n) (x : Fin (r + 2) → LoopGen)
    (j : Fin (n + 1)) : k :=
  (4 * ((r + 1).factorial : k))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
      ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
        (bCoeff a b (x (σ 0)).1 : k) *
          ∑ s0 : Fin (r + 1), ∑ s1' : Fin r,
            (-1 : k) ^ (s0.1 + s1'.1) *
              ∑ c : Sl2Gen,
                (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                  ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                    (fun t : Fin (r + 1) =>
                      Fin.cons (α := fun _ => LoopGen) (a, r1)
                        (Fin.cons (α := fun _ => LoopGen) (b, (x (σ 0)).2 - 1 - r1)
                          (fun s : Fin (r + 1) => x (σ s.succ)))
                        (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t)))) j

def lapThreeB2 {r n : ℕ} (ω : RawCochain k (r + 2) n) (x : Fin (r + 2) → LoopGen)
    (j : Fin (n + 1)) : k :=
  (4 * (r.factorial : k))⁻¹ *
    ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
      ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
        ∑ t : Fin r, (-1 : k) ^ (t.1 + 1) *
          ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b (x (σ t.succ.succ)).1 : k) *
              ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                (fun v : Fin r =>
                  Fin.cons (α := fun _ => LoopGen)
                    (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                    (fun u : Fin r => x (σ u.succ.succ)) (t.succ.succAbove v)))) j

lemma lapT1_u_split [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) (j : Fin (n + 1))
    (σ : Equiv.Perm (Fin (r + 2))) (r1 : ℕ) (hr1 : r1 < (x (σ 0)).2) (a b : Sl2Gen) :
    let m0 := (x (σ 0)).2
    let u : Fin (r + 3) → LoopGen :=
      Fin.cons (a, r1) (Fin.cons (b, m0 - 1 - r1) (fun s : Fin (r + 1) => x (σ s.succ)))
    ceDiffRaw ω u j =
      -(2 : k)⁻¹ * (
        (2 * ∑ c : Sl2Gen, (sl2Coeff a b c : k) *
          ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j) +
        (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
          ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
            ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
              (Fin.cons (b, m0 - 1 - r1)
                (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) +
        (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 2) *
          ∑ c : Sl2Gen, (sl2Coeff b (x (σ s.succ)).1 c : k) *
            ω (Fin.cons (c, (m0 - 1 - r1) + (x (σ s.succ)).2 + 1)
              (Fin.cons (a, r1)
                (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) +
        (∑ s0 : Fin (r + 1), ∑ s1' : Fin r,
          (-1 : k) ^ (s0.1 + s1'.1) *
            ∑ c : Sl2Gen,
              (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                  (fun t : Fin (r + 1) =>
                    u (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t)))) j)) := by
  intro m0 u
  have hdeg_m0 : r1 + (m0 - 1 - r1) + 1 = m0 := by omega
  have hdeg_m0' : m0 - 1 - r1 + r1 + 1 = m0 := by omega
  have hu0 : u 0 = (a, r1) := rfl
  have hu1 : u 1 = (b, m0 - 1 - r1) := rfl
  have hus : ∀ s : Fin (r + 1), u s.succ.succ = x (σ s.succ) := fun _ => rfl
  rw [ceDiffRaw_eq_full_pairs ω hω]
  simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  rw [Fin.sum_univ_succ]
  conv_lhs => arg 2; rw [Fin.sum_univ_succ]
  have h10 : (1 : Fin (r + 3)).succAbove (0 : Fin (r + 2)) = 0 :=
    Fin.succAbove_of_castSucc_lt 1 0 (by rw [Fin.lt_def]; simp)
  have h1s : ∀ s : Fin (r + 1), (1 : Fin (r + 3)).succAbove s.succ = s.succ.succ := fun s =>
    Fin.succAbove_of_le_castSucc 1 s.succ (by rw [Fin.le_def]; simp)
  have hs0 : ∀ s : Fin (r + 1), s.succ.succ.succAbove (0 : Fin (r + 2)) = 0 := fun s =>
    Fin.succAbove_of_castSucc_lt s.succ.succ 0 (by rw [Fin.lt_def]; simp)
  have hs1 : ∀ s : Fin (r + 1), s.succ.succ.succAbove (1 : Fin (r + 2)) = 1 := fun s =>
    Fin.succAbove_of_castSucc_lt s.succ.succ 1 (by rw [Fin.lt_def]; simp)
  have hss : ∀ (s0 : Fin (r + 1)) (s1' : Fin r),
      s0.succ.succ.succAbove s1'.succ.succ = (s0.succAbove s1').succ.succ := by
    intro s0 s1'
    apply Fin.ext
    simp only [Fin.succAbove]
    split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
  have hp0 :
      ∑ q' : Fin (r + 2), (-1 : k) ^ ((0 : Fin (r + 3)).1 + q'.1) *
        ∑ c : Sl2Gen,
          (sl2Coeff (u 0).1 (u ((0 : Fin (r + 3)).succAbove q')).1 c : k) *
            ω (Fin.cons (c, (u 0).2 + (u ((0 : Fin (r + 3)).succAbove q')).2 + 1)
              (fun t : Fin (r + 1) => u ((0 : Fin (r + 3)).succAbove (q'.succAbove t)))) j =
      (∑ c : Sl2Gen, (sl2Coeff a b c : k) *
        ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j) +
      (∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
        ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
          ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
            (Fin.cons (b, m0 - 1 - r1)
              (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) := by
    rw [Fin.sum_univ_succ]
    apply congrArg₂ (· + ·)
    · simp only [Fin.val_zero, add_zero, pow_zero, one_mul, Fin.succAbove_zero,
        Fin.succ_zero_eq_one, hu0, hu1, hdeg_m0]; rfl
    · refine Finset.sum_congr rfl fun s _ => ?_
      simp only [Fin.val_zero, zero_add, Fin.val_succ, Fin.succAbove_zero, hu0, hus]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have htail : (fun t : Fin (r + 1) => u (s.succ.succAbove t).succ) =
          Fin.cons (b, m0 - 1 - r1) (fun v : Fin r => x (σ (s.succAbove v).succ)) := by
        funext t
        refine Fin.cases ?_ (fun v => ?_) t
        · have : s.succ.succAbove (0 : Fin (r + 1)) = 0 :=
            Fin.succAbove_of_castSucc_lt s.succ 0 (by rw [Fin.lt_def]; simp)
          rw [this]; exact hu1
        · have : s.succ.succAbove v.succ = (s.succAbove v).succ := by
            apply Fin.ext; simp only [Fin.succAbove]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
          rw [this]; rfl
      rw [htail]
  have hp1 :
      ∑ q' : Fin (r + 2), (-1 : k) ^ ((0 : Fin (r + 2)).succ.1 + q'.1) *
        ∑ c : Sl2Gen,
          (sl2Coeff (u (0 : Fin (r + 2)).succ).1
            (u ((0 : Fin (r + 2)).succ.succAbove q')).1 c : k) *
            ω (Fin.cons (c, (u (0 : Fin (r + 2)).succ).2 +
                (u ((0 : Fin (r + 2)).succ.succAbove q')).2 + 1)
              (fun t : Fin (r + 1) =>
                u ((0 : Fin (r + 2)).succ.succAbove (q'.succAbove t)))) j =
      (∑ c : Sl2Gen, (sl2Coeff a b c : k) *
        ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j) +
      (∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 2) *
        ∑ c : Sl2Gen, (sl2Coeff b (x (σ s.succ)).1 c : k) *
          ω (Fin.cons (c, (m0 - 1 - r1) + (x (σ s.succ)).2 + 1)
            (Fin.cons (a, r1)
              (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) := by
    rw [Fin.sum_univ_succ]
    apply congrArg₂ (· + ·)
    · have h1eq : (0 : Fin (r + 2)).succ = (1 : Fin (r + 3)) := rfl
      rw [h1eq, h10, hu0, hu1]
      simp only [Fin.val_one, Fin.val_zero, add_zero, pow_one, neg_one_mul,
        Fin.succAbove_zero, hdeg_m0']
      have htail : (fun t : Fin (r + 1) => u ((1 : Fin (r + 3)).succAbove t.succ)) =
          fun t : Fin (r + 1) => x (σ t.succ) := by
        funext t; rw [h1s t]; rfl
      rw [htail, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [sl2Coeff_antisymm b a c]; push_cast; ring
    · refine Finset.sum_congr rfl fun s _ => ?_
      have h1eq : (0 : Fin (r + 2)).succ = (1 : Fin (r + 3)) := rfl
      rw [h1eq, h1s s, hu1, hus]
      have hexp : (1 : Fin (r + 3)).1 + s.succ.1 = s.1 + 2 := by simp; omega
      rw [hexp]
      congr 1
      refine Finset.sum_congr rfl fun c _ => ?_
      have htail : (fun t : Fin (r + 1) =>
          u ((1 : Fin (r + 3)).succAbove (s.succ.succAbove t))) =
          Fin.cons (a, r1) (fun v : Fin r => x (σ (s.succAbove v).succ)) := by
        funext t
        refine Fin.cases ?_ (fun v => ?_) t
        · have : s.succ.succAbove (0 : Fin (r + 1)) = 0 :=
            Fin.succAbove_of_castSucc_lt s.succ 0 (by rw [Fin.lt_def]; simp)
          rw [this, h10]; exact hu0
        · have : s.succ.succAbove v.succ = (s.succAbove v).succ := by
            apply Fin.ext; simp only [Fin.succAbove]
            split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
          rw [this, h1s]; rfl
      rw [htail]
  have hps : ∀ s0 : Fin (r + 1),
      ∑ q' : Fin (r + 2), (-1 : k) ^ (s0.succ.succ.1 + q'.1) *
        ∑ c : Sl2Gen,
          (sl2Coeff (u s0.succ.succ).1 (u (s0.succ.succ.succAbove q')).1 c : k) *
            ω (Fin.cons (c, (u s0.succ.succ).2 + (u (s0.succ.succ.succAbove q')).2 + 1)
              (fun t : Fin (r + 1) => u (s0.succ.succ.succAbove (q'.succAbove t)))) j =
      ((-1 : k) ^ (s0.1 + 1) *
        ∑ c : Sl2Gen, (sl2Coeff a (x (σ s0.succ)).1 c : k) *
          ω (Fin.cons (c, r1 + (x (σ s0.succ)).2 + 1)
            (Fin.cons (b, m0 - 1 - r1)
              (fun v : Fin r => x (σ (s0.succAbove v).succ)))) j) +
      ((-1 : k) ^ (s0.1 + 2) *
        ∑ c : Sl2Gen, (sl2Coeff b (x (σ s0.succ)).1 c : k) *
          ω (Fin.cons (c, (m0 - 1 - r1) + (x (σ s0.succ)).2 + 1)
            (Fin.cons (a, r1)
              (fun v : Fin r => x (σ (s0.succAbove v).succ)))) j) +
      (∑ s1' : Fin r, (-1 : k) ^ (s0.1 + s1'.1) *
        ∑ c : Sl2Gen,
          (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
            ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
              (fun t : Fin (r + 1) =>
                u (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t)))) j) := by
    intro s0
    rw [Fin.sum_univ_succ]
    conv_lhs => arg 2; rw [Fin.sum_univ_succ]
    rw [← add_assoc]
    apply congrArg₂ (· + ·)
    · apply congrArg₂ (· + ·)
      · rw [hs0 s0, hu0, hus]
        have htail : (fun t : Fin (r + 1) =>
            u (s0.succ.succ.succAbove ((0 : Fin (r + 2)).succAbove t))) =
            Fin.cons (b, m0 - 1 - r1) (fun v : Fin r => x (σ (s0.succAbove v).succ)) := by
          funext t
          refine Fin.cases ?_ (fun v => ?_) t
          · rw [Fin.succAbove_zero, Fin.succ_zero_eq_one, hs1 s0]; exact hu1
          · rw [Fin.succAbove_zero, hss s0 v]; rfl
        rw [htail]
        have hexp : (-1 : k) ^ (s0.succ.succ.1 + (0 : Fin (r + 2)).1) =
            -((-1 : k) ^ (s0.1 + 1)) := by
          have : s0.succ.succ.1 + (0 : Fin (r + 2)).1 = (s0.1 + 1) + 1 := by simp
          rw [this, pow_succ]; ring
        rw [hexp, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sl2Coeff_antisymm (x (σ s0.succ)).1 a c, add_comm (x (σ s0.succ)).2 r1]
        push_cast; ring
      · have h1eq : (0 : Fin (r + 1)).succ = (1 : Fin (r + 2)) := rfl
        rw [h1eq, hs1 s0, hu1, hus]
        have htail : (fun t : Fin (r + 1) =>
            u (s0.succ.succ.succAbove ((1 : Fin (r + 2)).succAbove t))) =
            Fin.cons (a, r1) (fun v : Fin r => x (σ (s0.succAbove v).succ)) := by
          funext t
          refine Fin.cases ?_ (fun v => ?_) t
          · have h10' : (1 : Fin (r + 2)).succAbove (0 : Fin (r + 1)) = 0 :=
              Fin.succAbove_of_castSucc_lt 1 0 (by rw [Fin.lt_def]; simp)
            rw [h10', hs0 s0]; exact hu0
          · have h1s' : (1 : Fin (r + 2)).succAbove v.succ = v.succ.succ :=
              Fin.succAbove_of_le_castSucc 1 v.succ (by rw [Fin.le_def]; simp)
            rw [h1s', hss s0 v]; rfl
        rw [htail]
        have hexp : (-1 : k) ^ (s0.succ.succ.1 + (1 : Fin (r + 2)).1) =
            -((-1 : k) ^ (s0.1 + 2)) := by
          have : s0.succ.succ.1 + (1 : Fin (r + 2)).1 = (s0.1 + 2) + 1 := by simp
          rw [this, pow_succ]; ring
        rw [hexp, neg_mul, ← mul_neg, ← Finset.sum_neg_distrib]
        congr 1
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [sl2Coeff_antisymm (x (σ s0.succ)).1 b c, add_comm (x (σ s0.succ)).2 (m0 - 1 - r1)]
        push_cast; ring
    · refine Finset.sum_congr rfl fun s1' _ => ?_
      rw [hss s0 s1', hus, hus]
      have hexp : (-1 : k) ^ (s0.succ.succ.1 + s1'.succ.succ.1) =
          (-1 : k) ^ (s0.1 + s1'.1) := by
        have : s0.succ.succ.1 + s1'.succ.succ.1 = (s0.1 + s1'.1) + 4 := by simp; omega
        rw [this, pow_add]; norm_num
      rw [hexp]
  rw [hp0, hp1]
  simp_rw [hps, Finset.sum_add_distrib]
  ring

lemma ceDiffStar_ceDiffRaw_split [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) (j : Fin (n + 1)) :
    ceDiffStar (ceDiffRaw ω) x j = lapOneB ω x j + lapTwoB1 ω x j + lapThreeB1 ω x j := by
  have hfac_r : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have hfac_r1 : ((r + 1).factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  simp only [ceDiffStar, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hexpand : ∀ (σ : Equiv.Perm (Fin (r + 2))),
      ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
        (bCoeff a b (x (σ 0)).1 : k) *
          ceDiffRaw ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
            (fun s : Fin (r + 1) => x (σ s.succ)))) j =
      -(2 : k)⁻¹ * (
        (8 * ((x (σ 0)).2 : k) * signK (k := k) σ * ω x j) +
        (4 * ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b (x (σ 0)).1 : k) *
            ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
              ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                  (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                    (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) +
        (∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b (x (σ 0)).1 : k) *
            ∑ s0 : Fin (r + 1), ∑ s1' : Fin r,
              (-1 : k) ^ (s0.1 + s1'.1) *
                ∑ c : Sl2Gen,
                  (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                    ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                      (fun t : Fin (r + 1) =>
                        Fin.cons (α := fun _ => LoopGen) (a, r1)
                          (Fin.cons (α := fun _ => LoopGen) (b, (x (σ 0)).2 - 1 - r1)
                            (fun s : Fin (r + 1) => x (σ s.succ)))
                          (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t)))) j)) := by
    intro σ
    set m0 : ℕ := (x (σ 0)).2
    set a0 : Sl2Gen := (x (σ 0)).1
    have hsum_split :
        ∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            ceDiffRaw ω (Fin.cons (a, r1) (Fin.cons (b, m0 - 1 - r1)
              (fun s : Fin (r + 1) => x (σ s.succ)))) j =
        -(2 : k)⁻¹ * (
          (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b a0 : k) *
              (2 * ∑ c : Sl2Gen, (sl2Coeff a b c : k) *
                ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j)) +
          (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b a0 : k) *
              (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
                ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                  ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                    (Fin.cons (b, m0 - 1 - r1)
                      (fun v : Fin r => x (σ (s.succAbove v).succ)))) j)) +
          (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b a0 : k) *
              (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 2) *
                ∑ c : Sl2Gen, (sl2Coeff b (x (σ s.succ)).1 c : k) *
                  ω (Fin.cons (c, (m0 - 1 - r1) + (x (σ s.succ)).2 + 1)
                    (Fin.cons (a, r1)
                      (fun v : Fin r => x (σ (s.succAbove v).succ)))) j)) +
          (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b a0 : k) *
              ∑ s0 : Fin (r + 1), ∑ s1' : Fin r,
                (-1 : k) ^ (s0.1 + s1'.1) *
                  ∑ c : Sl2Gen,
                    (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                      ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                        (fun t : Fin (r + 1) =>
                          Fin.cons (α := fun _ => LoopGen) (a, r1)
                            (Fin.cons (α := fun _ => LoopGen) (b, m0 - 1 - r1)
                              (fun s : Fin (r + 1) => x (σ s.succ)))
                            (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t)))) j)) := by
      have hmul4 : ∀ (A B C D : ℕ → Sl2Gen → Sl2Gen → k),
          -(2 : k)⁻¹ * ((∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen, A r1 a b) +
            (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen, B r1 a b) +
            (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen, C r1 a b) +
            (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen, D r1 a b)) =
          ∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            -(2 : k)⁻¹ * (A r1 a b + B r1 a b + C r1 a b + D r1 a b) := by
        intro A B C D
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
      rw [hmul4]
      refine Finset.sum_congr rfl fun r1 hr1 => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => ?_
      rw [lapT1_u_split ω hω x j σ r1 (Finset.mem_range.mp hr1) a b]
      dsimp only [m0]; ring
    rw [hsum_split]
    congr 1
    have h1b :
        ∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            (2 * ∑ c : Sl2Gen, (sl2Coeff a b c : k) *
              ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j) =
        8 * (m0 : k) * signK (k := k) σ * ω x j := by
      have hconst : ∀ r1 ∈ Finset.range m0,
          ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b a0 : k) *
              (2 * ∑ c : Sl2Gen, (sl2Coeff a b c : k) *
                ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j) =
          8 * signK (k := k) σ * ω x j := by
        intro r1 _
        have hpull :
            ∑ a : Sl2Gen, ∑ b : Sl2Gen,
              (bCoeff a b a0 : k) *
                (2 * ∑ c : Sl2Gen, (sl2Coeff a b c : k) *
                  ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j) =
            2 * ∑ c : Sl2Gen,
              (∑ a : Sl2Gen, ∑ b : Sl2Gen, (bCoeff a b a0 : k) * (sl2Coeff a b c : k)) *
                ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_comm]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
        rw [hpull]
        have hterm : ∀ c : Sl2Gen,
            (∑ a : Sl2Gen, ∑ b : Sl2Gen, (bCoeff a b a0 : k) * (sl2Coeff a b c : k)) *
              ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j =
            (if a0 = c then (4 : k) else 0) *
              ω (Fin.cons (c, m0) (fun t : Fin (r + 1) => x (σ t.succ))) j := by
          intro c
          congr 1
          have hcast : ((∑ a : Sl2Gen, ∑ b : Sl2Gen, bCoeff a b a0 * sl2Coeff a b c : ℤ) : k) =
              if a0 = c then (4 : k) else 0 := by
            rw [oneBody_id]; split_ifs <;> simp
          simpa [Int.cast_sum, Int.cast_mul, Int.cast_ofNat] using hcast
        simp_rw [hterm]
        rw [Finset.sum_eq_single a0]
        · rw [if_pos rfl]
          have hcomp : Fin.cons (α := fun _ => LoopGen) (a0, m0)
              (fun t : Fin (r + 1) => x (σ t.succ)) = x ∘ ⇑σ := by
            funext t; exact Fin.cases rfl (fun _ => rfl) t
          rw [hcomp, hω.1]
          simp only [Pi.smul_apply, smul_eq_mul, signK]; ring
        · intro c _ hc; rw [if_neg (Ne.symm hc), zero_mul]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
    have h2b_eq :
        (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 2) *
              ∑ c : Sl2Gen, (sl2Coeff b (x (σ s.succ)).1 c : k) *
                ω (Fin.cons (c, (m0 - 1 - r1) + (x (σ s.succ)).2 + 1)
                  (Fin.cons (a, r1)
                    (fun v : Fin r => x (σ (s.succAbove v).succ)))) j)) =
        (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
              ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                  (Fin.cons (b, m0 - 1 - r1)
                    (fun v : Fin r => x (σ (s.succAbove v).succ)))) j)) := by
      rw [← Finset.sum_range_reflect (fun r1 =>
        ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 2) *
              ∑ c : Sl2Gen, (sl2Coeff b (x (σ s.succ)).1 c : k) *
                ω (Fin.cons (c, (m0 - 1 - r1) + (x (σ s.succ)).2 + 1)
                  (Fin.cons (a, r1)
                    (fun v : Fin r => x (σ (s.succAbove v).succ)))) j)) m0]
      refine Finset.sum_congr rfl fun r1 hr1 => ?_
      have hr1' : r1 < m0 := Finset.mem_range.mp hr1
      have hd : m0 - 1 - (m0 - 1 - r1) = r1 := by omega
      simp_rw [hd]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      rw [bCoeff_antisymm b a a0]
      push_cast
      have hpow : ∀ s : Fin (r + 1), (-1 : k) ^ (s.1 + 2) = -((-1 : k) ^ (s.1 + 1)) := by
        intro s; rw [show s.1 + 2 = (s.1 + 1) + 1 by omega, pow_succ]; ring
      simp_rw [hpow, neg_mul, Finset.sum_neg_distrib]; ring
    rw [h1b, h2b_eq]
    have h4 :
        (∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            (2 * ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
              ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                  (Fin.cons (b, m0 - 1 - r1)
                    (fun v : Fin r => x (σ (s.succAbove v).succ)))) j)) =
        2 * ∑ r1 ∈ Finset.range m0, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
          (bCoeff a b a0 : k) *
            ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
              ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                  (Fin.cons (b, m0 - 1 - r1)
                    (fun v : Fin r => x (σ (s.succAbove v).succ)))) j := by
      simp_rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ =>
        Finset.sum_congr rfl fun b _ => by ring
    rw [h4]; ring
  simp_rw [hexpand]
  have hpull_neg : ∀ (f : Equiv.Perm (Fin (r + 2)) → k),
      ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * (-(2 : k)⁻¹ * f σ) =
        -(2 : k)⁻¹ * ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * f σ := by
    intro f
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [hpull_neg, ← mul_assoc]
  have hcoeff : -((2 * ((r + 1).factorial : k))⁻¹) * -(2 : k)⁻¹ =
      (4 * ((r + 1).factorial : k))⁻¹ := by
    field_simp [h2ne, hfac_r1]; ring
  rw [hcoeff]
  simp_rw [mul_add, Finset.sum_add_distrib, mul_add]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· + ·)
    · have h1sum :
          ∑ σ : Equiv.Perm (Fin (r + 2)),
            signK (k := k) σ * (8 * ((x (σ 0)).2 : k) * signK (k := k) σ * ω x j) =
          8 * ((r + 1).factorial : k) * (∑ p : Fin (r + 2), ((x p).2 : k)) * ω x j := by
        have hsimp : ∀ σ : Equiv.Perm (Fin (r + 2)),
            signK (k := k) σ * (8 * ((x (σ 0)).2 : k) * signK (k := k) σ * ω x j) =
            8 * ((x (σ 0)).2 : k) * ω x j := by
          intro σ
          have hs := signK_mul_self (k := k) σ
          calc signK (k := k) σ * (8 * ((x (σ 0)).2 : k) * signK (k := k) σ * ω x j)
              = (signK (k := k) σ * signK (k := k) σ) * (8 * ((x (σ 0)).2 : k) * ω x j) := by ring
            _ = 8 * ((x (σ 0)).2 : k) * ω x j := by rw [hs, one_mul]
        simp_rw [hsimp]
        rw [← Equiv.sum_comp (insertZeroEquiv (r + 1)), Fintype.sum_prod_type]
        simp_rw [insertZeroEquiv_zero, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
          Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
        rw [← Finset.mul_sum]; ring
      rw [h1sum]
      simp only [lapOneB]
      field_simp [h2ne, hfac_r1]; ring
    · have h2sum :
          ∑ σ : Equiv.Perm (Fin (r + 2)),
            signK (k := k) σ *
              (4 * ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                (bCoeff a b (x (σ 0)).1 : k) *
                  ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
                    ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                      ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                        (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                          (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) =
          -4 * ((r + 1 : ℕ) : k) *
            ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
              ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ 1)).1 c : k) *
                  ω (Fin.cons (c, r1 + (x (σ 1)).2 + 1)
                    (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                      (fun t : Fin r => x (σ t.succ.succ)))) j := by
        have hswap_s :
            ∑ σ : Equiv.Perm (Fin (r + 2)),
              signK (k := k) σ *
                (4 * ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                  (bCoeff a b (x (σ 0)).1 : k) *
                    ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
                      ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                        ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                          (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                            (fun v : Fin r => x (σ (s.succAbove v).succ)))) j) =
            4 * ∑ s : Fin (r + 1), ∑ σ : Equiv.Perm (Fin (r + 2)),
              signK (k := k) σ * (-1 : k) ^ (s.1 + 1) *
                ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ s.succ)).1 c : k) *
                    ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                      (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                        (fun v : Fin r => x (σ (s.succAbove v).succ)))) j := by
          conv_rhs => rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hinner_s :
              ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                (bCoeff a b (x (σ 0)).1 : k) *
                  ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
                    ∑ c : Sl2Gen, (sl2Coeff a (x (σ s.succ)).1 c : k) *
                      ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                        (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                          (fun v : Fin r => x (σ (s.succAbove v).succ)))) j =
              ∑ s : Fin (r + 1), (-1 : k) ^ (s.1 + 1) *
                ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ s.succ)).1 c : k) *
                    ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                      (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                        (fun v : Fin r => x (σ (s.succAbove v).succ)))) j := by
            conv_lhs =>
              arg 2; ext r1; arg 2; ext a; arg 2; ext b; rw [Finset.mul_sum]
            conv_lhs => arg 2; ext r1; arg 2; ext a; rw [Finset.sum_comm]
            conv_lhs => arg 2; ext r1; rw [Finset.sum_comm]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun s _ => ?_
            simp_rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
          rw [hinner_s, ← mul_assoc, Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => by ring
        rw [hswap_s]
        have hs_eq : ∀ s : Fin (r + 1),
            ∑ σ : Equiv.Perm (Fin (r + 2)),
              signK (k := k) σ * (-1 : k) ^ (s.1 + 1) *
                ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ s.succ)).1 c : k) *
                    ω (Fin.cons (c, r1 + (x (σ s.succ)).2 + 1)
                      (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                        (fun v : Fin r => x (σ (s.succAbove v).succ)))) j =
            -∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
              ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ 1)).1 c : k) *
                  ω (Fin.cons (c, r1 + (x (σ 1)).2 + 1)
                    (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                      (fun t : Fin r => x (σ t.succ.succ)))) j := by
          intro s
          set ps : Equiv.Perm (Fin (r + 2)) := liftPerm0 (shiftPerm s)
          rw [← Equiv.sum_comp (Equiv.mulRight ps⁻¹), ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun σ _ => ?_
          have hmr : ∀ t, (Equiv.mulRight ps⁻¹ σ) t = σ (ps⁻¹ t) := fun _ => rfl
          have hp0 : ps⁻¹ 0 = 0 := (Equiv.symm_apply_eq ps).mpr (liftPerm0_zero _).symm
          have hps1 : ps⁻¹ s.succ = 1 :=
            (Equiv.symm_apply_eq ps).mpr (by
              symm; change liftPerm0 (shiftPerm s) (0 : Fin (r + 1)).succ = s.succ
              rw [liftPerm0_succ, shiftPerm_zero])
          have hpsv : ∀ v : Fin r, ps⁻¹ (s.succAbove v).succ = v.succ.succ := fun v =>
            (Equiv.symm_apply_eq ps).mpr (by
              symm; change liftPerm0 (shiftPerm s) v.succ.succ = (s.succAbove v).succ
              rw [liftPerm0_succ, shiftPerm_succ])
          have hsgn : signK (k := k) (σ * ps⁻¹) * (-1 : k) ^ (s.1 + 1) = -signK (k := k) σ := by
            rw [signK_mul, signK_inv, sign_liftPerm0, sign_shiftPerm, pow_succ]
            have hsq : ((-1 : k) ^ s.1) * ((-1 : k) ^ s.1) = 1 := by
              rw [← pow_add, ← two_mul, pow_mul]; norm_num
            calc signK (k := k) σ * (-1 : k) ^ s.1 * ((-1 : k) ^ s.1 * -1)
                = -signK (k := k) σ * (((-1 : k) ^ s.1) * ((-1 : k) ^ s.1)) := by ring
              _ = -signK (k := k) σ := by rw [hsq, mul_one]
          change (signK (k := k) (σ * ps⁻¹) * (-1 : k) ^ (s.1 + 1)) * _ = _
          simp_rw [hmr, hp0, hps1, hpsv]
          rw [hsgn]; ring
        simp_rw [hs_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      rw [h2sum]
      simp only [lapTwoB1]
      have hfac_eq : ((r + 1).factorial : k) = ((r + 1 : ℕ) : k) * (r.factorial : k) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac_eq]
      have hr1ne : ((r + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero r)
      field_simp [h2ne, hfac_r, hr1ne]
  · rfl

lemma ceDiffRaw_ceDiffStar_split [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) (j : Fin (n + 1)) :
    ceDiffRaw (ceDiffStar ω) x j = lapTwoB2 ω x j + lapThreeB2 ω x j := by
  have hfac_r : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  rw [ceDiffRaw_eq_perm (ceDiffStar ω) (ceDiffStar_isAlternating ω)]
  simp only [ceDiffPerm, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hinner : ∀ (σ : Equiv.Perm (Fin (r + 2))) (c : Sl2Gen),
      ceDiffStar ω (Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
        (fun u : Fin r => x (σ u.succ.succ))) j =
      -(2 : k)⁻¹ * (
        (∑ r1 ∈ Finset.range ((x (σ 0)).2 + (x (σ 1)).2 + 1),
          ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
            (bCoeff b1 b2 c : k) *
              ω (Fin.cons (b1, r1)
                (Fin.cons (b2, (x (σ 0)).2 + (x (σ 1)).2 - r1)
                  (fun t : Fin r => x (σ t.succ.succ)))) j) +
        (∑ t : Fin r, (-1 : k) ^ (t.1 + 1) *
          ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
            (bCoeff a b (x (σ t.succ.succ)).1 : k) *
              ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                (fun v : Fin r =>
                  Fin.cons (α := fun _ => LoopGen)
                    (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                    (fun u : Fin r => x (σ u.succ.succ)) (t.succ.succAbove v)))) j)) := by
    intro σ c
    rw [ceDiffStar_eq_single_idx ω hω]
    simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
    congr 1
    rw [Fin.sum_univ_succ]
    apply congrArg₂ (· + ·)
    · simp only [Fin.val_zero, pow_zero, one_mul, Fin.cons_zero, Fin.succAbove_zero,
        Fin.cons_succ]
      have hsub : (x (σ 0)).2 + (x (σ 1)).2 + 1 - 1 = (x (σ 0)).2 + (x (σ 1)).2 := by omega
      simp_rw [hsub]
    · refine Finset.sum_congr rfl fun t _ => by simp only [Fin.val_succ, Fin.cons_succ]
  simp_rw [hinner]
  have hcoeff : -((2 * (r.factorial : k))⁻¹) * -(2 : k)⁻¹ = (4 * (r.factorial : k))⁻¹ := by
    field_simp [h2ne, hfac_r]; ring
  simp only [lapTwoB2, lapThreeB2]
  rw [← mul_add, ← hcoeff, mul_assoc]
  congr 1
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [← mul_add, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => by ring

lemma lapThreeB_cancel [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) (j : Fin (n + 1)) :
    lapThreeB1 ω x j + lapThreeB2 ω x j = 0 := by
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  cases r with
  | zero =>
    simp only [lapThreeB1, lapThreeB2, Fin.sum_univ_zero, mul_zero, Finset.sum_const_zero, add_zero]
  | succ r' =>
    set S3 : k :=
      ∑ σ : Equiv.Perm (Fin (r' + 3)), signK (k := k) σ *
        ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
          (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff (x (σ 1)).1 (x (σ 2)).1 c : k) *
            ω (Fin.cons (c, (x (σ 1)).2 + (x (σ 2)).2 + 1)
              (Fin.cons (a, r1)
                (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                  (fun v : Fin r' => x (σ v.succ.succ.succ))))) j
    have hfac_r' : (r'.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r')
    have h31 : lapThreeB1 ω x j = (4 * (r'.factorial : k))⁻¹ * S3 := by
      simp only [lapThreeB1]
      have hswap :
          ∑ σ : Equiv.Perm (Fin (r' + 3)), signK (k := k) σ *
            ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
              (bCoeff a b (x (σ 0)).1 : k) *
                ∑ s0 : Fin (r' + 2), ∑ s1' : Fin (r' + 1),
                  (-1 : k) ^ (s0.1 + s1'.1) *
                    ∑ c : Sl2Gen,
                      (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                        ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                          (fun t : Fin (r' + 2) =>
                            Fin.cons (α := fun _ => LoopGen) (a, r1)
                              (Fin.cons (α := fun _ => LoopGen) (b, (x (σ 0)).2 - 1 - r1)
                                (fun s : Fin (r' + 2) => x (σ s.succ)))
                              (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t)))) j =
          ∑ s0 : Fin (r' + 2), ∑ s1' : Fin (r' + 1),
            ∑ σ : Equiv.Perm (Fin (r' + 3)),
              signK (k := k) σ * (-1 : k) ^ (s0.1 + s1'.1) *
                ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ 0)).1 : k) *
                    (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                      ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                        (Fin.cons (a, r1)
                          (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                            (fun v : Fin r' => x (σ (s0.succAbove (s1'.succAbove v)).succ))))) j
                              := by
        have htail : ∀ (σ : Equiv.Perm (Fin (r' + 3))) (r1 : ℕ) (a b : Sl2Gen)
            (s0 : Fin (r' + 2)) (s1' : Fin (r' + 1)),
            (fun t : Fin (r' + 2) =>
              Fin.cons (α := fun _ => LoopGen) (a, r1)
                (Fin.cons (α := fun _ => LoopGen) (b, (x (σ 0)).2 - 1 - r1)
                  (fun s : Fin (r' + 2) => x (σ s.succ)))
                (s0.succ.succ.succAbove (s1'.succ.succ.succAbove t))) =
            Fin.cons (a, r1) (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
              (fun v : Fin r' => x (σ (s0.succAbove (s1'.succAbove v)).succ))) := by
          intro σ r1 a b s0 s1'
          funext t
          refine Fin.cases ?_ (fun u => Fin.cases ?_ (fun v => ?_) u) t
          · have h1 : s1'.succ.succ.succAbove (0 : Fin (r' + 2)) = 0 :=
              Fin.succAbove_of_castSucc_lt s1'.succ.succ 0 (by rw [Fin.lt_def]; simp)
            have h2 : s0.succ.succ.succAbove (0 : Fin (r' + 3)) = 0 :=
              Fin.succAbove_of_castSucc_lt s0.succ.succ 0 (by rw [Fin.lt_def]; simp)
            rw [h1, h2]; rfl
          · have h1 : s1'.succ.succ.succAbove (1 : Fin (r' + 2)) = 1 :=
              Fin.succAbove_of_castSucc_lt s1'.succ.succ 1 (by rw [Fin.lt_def]; simp)
            have h2 : s0.succ.succ.succAbove (1 : Fin (r' + 3)) = 1 :=
              Fin.succAbove_of_castSucc_lt s0.succ.succ 1 (by rw [Fin.lt_def]; simp)
            rw [Fin.succ_zero_eq_one, h1, h2]; rfl
          · have h1 : s1'.succ.succ.succAbove v.succ.succ = (s1'.succAbove v).succ.succ := by
              apply Fin.ext; simp only [Fin.succAbove]
              split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
            have h2 : s0.succ.succ.succAbove (s1'.succAbove v).succ.succ =
                (s0.succAbove (s1'.succAbove v)).succ.succ := by
              apply Fin.ext; simp only [Fin.succAbove]
              split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
            rw [h1, h2]; rfl
        simp_rw [htail]
        have hpull_σ : ∀ σ : Equiv.Perm (Fin (r' + 3)),
            signK (k := k) σ *
              ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                (bCoeff a b (x (σ 0)).1 : k) *
                  ∑ s0 : Fin (r' + 2), ∑ s1' : Fin (r' + 1),
                    (-1 : k) ^ (s0.1 + s1'.1) *
                      ∑ c : Sl2Gen,
                        (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                          ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                            (Fin.cons (a, r1)
                              (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                                (fun v : Fin r' =>
                                  x (σ (s0.succAbove (s1'.succAbove v)).succ))))) j =
            ∑ s0 : Fin (r' + 2), ∑ s1' : Fin (r' + 1),
              signK (k := k) σ * (-1 : k) ^ (s0.1 + s1'.1) *
                ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ 0)).1 : k) *
                    (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                      ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                        (Fin.cons (a, r1)
                          (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                            (fun v : Fin r' => x (σ (s0.succAbove (s1'.succAbove v)).succ))))) j
                              := by
          intro σ
          conv_lhs => arg 2; arg 2; ext r1; arg 2; ext a; arg 2; ext b; rw [Finset.mul_sum]
          conv_lhs => arg 2; arg 2; ext r1; arg 2; ext a; rw [Finset.sum_comm]
          conv_lhs => arg 2; arg 2; ext r1; rw [Finset.sum_comm]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s0 _ => ?_
          conv_lhs => arg 2; arg 2; ext r1; arg 2; ext a; arg 2; ext b; rw [Finset.mul_sum]
          conv_lhs => arg 2; arg 2; ext r1; arg 2; ext a; rw [Finset.sum_comm]
          conv_lhs => arg 2; arg 2; ext r1; rw [Finset.sum_comm]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun s1' _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hpull_σ]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s0 _ => Finset.sum_comm
      rw [hswap]
      have hs01 : ∀ (s0 : Fin (r' + 2)) (s1' : Fin (r' + 1)),
          ∑ σ : Equiv.Perm (Fin (r' + 3)),
            signK (k := k) σ * (-1 : k) ^ (s0.1 + s1'.1) *
              ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
                (bCoeff a b (x (σ 0)).1 : k) *
                  (sl2Coeff (x (σ s0.succ)).1 (x (σ (s0.succAbove s1').succ)).1 c : k) *
                    ω (Fin.cons (c, (x (σ s0.succ)).2 + (x (σ (s0.succAbove s1').succ)).2 + 1)
                      (Fin.cons (a, r1)
                        (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
                          (fun v : Fin r' => x (σ (s0.succAbove (s1'.succAbove v)).succ))))) j =
          S3 := by
        intro s0 s1'
        set p3 : Equiv.Perm (Fin (r' + 3)) :=
          liftPerm0 (insertZeroEquiv (r' + 1) (s0, shiftPerm s1'))
        rw [← Equiv.sum_comp (Equiv.mulRight p3⁻¹)]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hmr : ∀ t, (Equiv.mulRight p3⁻¹ σ) t = σ (p3⁻¹ t) := fun _ => rfl
        have hp0 : p3⁻¹ 0 = 0 := (Equiv.symm_apply_eq p3).mpr (liftPerm0_zero _).symm
        have hp1 : p3⁻¹ s0.succ = 1 :=
          (Equiv.symm_apply_eq p3).mpr (by
            symm; change liftPerm0 (insertZeroEquiv (r' + 1) (s0, shiftPerm s1'))
              (0 : Fin (r' + 2)).succ = s0.succ
            rw [liftPerm0_succ, insertZeroEquiv_zero])
        have hp2 : p3⁻¹ (s0.succAbove s1').succ = 2 :=
          (Equiv.symm_apply_eq p3).mpr (by
            symm; change liftPerm0 (insertZeroEquiv (r' + 1) (s0, shiftPerm s1'))
              (0 : Fin (r' + 1)).succ.succ = (s0.succAbove s1').succ
            rw [liftPerm0_succ, insertZeroEquiv_succ, shiftPerm_zero])
        have hpv : ∀ v : Fin r', p3⁻¹ (s0.succAbove (s1'.succAbove v)).succ = v.succ.succ.succ :=
          fun v => (Equiv.symm_apply_eq p3).mpr (by
            symm; change liftPerm0 (insertZeroEquiv (r' + 1) (s0, shiftPerm s1'))
              v.succ.succ.succ = (s0.succAbove (s1'.succAbove v)).succ
            rw [liftPerm0_succ, insertZeroEquiv_succ, shiftPerm_succ])
        have hsgn : signK (k := k) (σ * p3⁻¹) * (-1 : k) ^ (s0.1 + s1'.1) = signK σ := by
          rw [signK_mul, signK_inv, sign_liftPerm0, sign_insertZeroEquiv, sign_shiftPerm,
            ← pow_add]
          have hsq : ((-1 : k) ^ (s0.1 + s1'.1)) * ((-1 : k) ^ (s0.1 + s1'.1)) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          rw [mul_assoc, hsq, mul_one]
        change (signK (k := k) (σ * p3⁻¹) * (-1 : k) ^ (s0.1 + s1'.1)) * _ = _
        simp_rw [hmr, hp0, hp1, hp2, hpv]
        rw [hsgn]
      simp_rw [hs01, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfac_eq : ((r' + 2).factorial : k) =
          ((r' + 2 : ℕ) : k) * (((r' + 1 : ℕ) : k) * (r'.factorial : k)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      rw [hfac_eq]
      have h1ne : ((r' + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      have h2'ne : ((r' + 2 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [h2ne, hfac_r', h1ne, h2'ne]
    have h32 : lapThreeB2 ω x j = -(4 * (r'.factorial : k))⁻¹ * S3 := by
      simp only [lapThreeB2]
      have hswap :
          ∑ σ : Equiv.Perm (Fin (r' + 3)), signK (k := k) σ *
            ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
              ∑ t : Fin (r' + 1), (-1 : k) ^ (t.1 + 1) *
                ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                  (bCoeff a b (x (σ t.succ.succ)).1 : k) *
                    ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                      (fun v : Fin (r' + 1) =>
                        Fin.cons (α := fun _ => LoopGen)
                          (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun u : Fin (r' + 1) => x (σ u.succ.succ)) (t.succ.succAbove v)))) j =
          ∑ t : Fin (r' + 1), ∑ σ : Equiv.Perm (Fin (r' + 3)),
            signK (k := k) σ * (-1 : k) ^ (t.1 + 1) *
              ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ t.succ.succ)).1 : k) *
                    (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                      ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                        (Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun u : Fin r' => x (σ (t.succAbove u).succ.succ))))) j := by
        have htail : ∀ (σ : Equiv.Perm (Fin (r' + 3))) (c : Sl2Gen) (t : Fin (r' + 1)),
            (fun v : Fin (r' + 1) =>
              Fin.cons (α := fun _ => LoopGen) (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                (fun u : Fin (r' + 1) => x (σ u.succ.succ)) (t.succ.succAbove v)) =
            Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
              (fun u : Fin r' => x (σ (t.succAbove u).succ.succ)) := by
          intro σ c t
          funext v
          refine Fin.cases ?_ (fun u => ?_) v
          · have : t.succ.succAbove (0 : Fin (r' + 1)) = 0 :=
              Fin.succAbove_of_castSucc_lt t.succ 0 (by rw [Fin.lt_def]; simp)
            rw [this]; rfl
          · have : t.succ.succAbove u.succ = (t.succAbove u).succ := by
              apply Fin.ext; simp only [Fin.succAbove]
              split_ifs <;> simp only [Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at * <;> omega
            rw [this]; rfl
        simp_rw [htail]
        have hpull_σ : ∀ σ : Equiv.Perm (Fin (r' + 3)),
            signK (k := k) σ *
              ∑ c : Sl2Gen, (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                ∑ t : Fin (r' + 1), (-1 : k) ^ (t.1 + 1) *
                  ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                    (bCoeff a b (x (σ t.succ.succ)).1 : k) *
                      ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                        (Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun u : Fin r' => x (σ (t.succAbove u).succ.succ))))) j =
            ∑ t : Fin (r' + 1), signK (k := k) σ * (-1 : k) ^ (t.1 + 1) *
              ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ t.succ.succ)).1 : k) *
                    (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                      ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                        (Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun u : Fin r' => x (σ (t.succAbove u).succ.succ))))) j := by
          intro σ
          conv_lhs => arg 2; arg 2; ext c; rw [Finset.mul_sum]
          conv_lhs => arg 2; rw [Finset.sum_comm]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun t _ => ?_
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun r1 _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun a _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
        simp_rw [hpull_σ]
        exact Finset.sum_comm
      rw [hswap]
      have h01 : (0 : Fin (r' + 3)) ≠ 1 := Fin.zero_ne_one
      have h2eq : (2 : Fin (r' + 3)) = (1 : Fin (r' + 2)).succ := rfl
      have h12 : (1 : Fin (r' + 3)) ≠ 2 := by
        rw [h2eq, ← Fin.succ_zero_eq_one]
        exact (Fin.succ_injective _).ne Fin.zero_ne_one
      have h02 : (0 : Fin (r' + 3)) ≠ 2 := by
        rw [h2eq]; exact (Fin.succ_ne_zero _).symm
      set cyc : Equiv.Perm (Fin (r' + 3)) := Equiv.swap 0 1 * Equiv.swap 1 2
      have hcyc_sgn : signK (k := k) cyc = 1 := by
        simp [cyc, signK, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]
      have hcyc0 : cyc 0 = 1 := by
        simp [cyc, Equiv.swap_apply_of_ne_of_ne h01 h02]
      have hcyc1 : cyc 1 = 2 := by
        simp [cyc, Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm]
      have hcyc2 : cyc 2 = 0 := by simp [cyc]
      have hcycu : ∀ u : Fin r', cyc u.succ.succ.succ = u.succ.succ.succ := by
        intro u
        have ha : u.succ.succ.succ ≠ (0 : Fin (r' + 3)) := Fin.succ_ne_zero _
        have hb : u.succ.succ.succ ≠ (1 : Fin (r' + 3)) := by
          rw [← Fin.succ_zero_eq_one]
          exact (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
        have hc : u.succ.succ.succ ≠ (2 : Fin (r' + 3)) := by
          rw [h2eq, ← Fin.succ_zero_eq_one]
          exact (Fin.succ_injective _).ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))
        simp [cyc, Equiv.swap_apply_of_ne_of_ne ha hb, Equiv.swap_apply_of_ne_of_ne hb hc]
      have hω_cyc : ∀ (A B C : LoopGen) (z : Fin r' → LoopGen),
          ω (Fin.cons A (Fin.cons B (Fin.cons C z))) j =
            ω (Fin.cons C (Fin.cons A (Fin.cons B z))) j := by
        intro A B C z
        have hcomp : Fin.cons A (Fin.cons B (Fin.cons C z)) =
            Fin.cons C (Fin.cons A (Fin.cons B z)) ∘ ⇑cyc := by
          funext p
          refine Fin.cases ?_ (fun q => Fin.cases ?_ (fun s => Fin.cases ?_ (fun u => ?_) s) q) p
          · simp only [Fin.cons_zero, Function.comp_apply, hcyc0]; rfl
          · change B = Fin.cons (α := fun _ => LoopGen) C
                (Fin.cons (α := fun _ => LoopGen) A (Fin.cons (α := fun _ => LoopGen) B z)) (cyc 1)
            rw [hcyc1]; rfl
          · change C = Fin.cons (α := fun _ => LoopGen) C
                (Fin.cons (α := fun _ => LoopGen) A (Fin.cons (α := fun _ => LoopGen) B z)) (cyc 2)
            rw [hcyc2]; rfl
          · simp only [Fin.cons_succ, Function.comp_apply, hcycu]
        rw [hcomp, hω.1]
        simp only [Pi.smul_apply, smul_eq_mul]
        change signK (k := k) cyc * _ = _
        rw [hcyc_sgn, one_mul]
      have ht_eq : ∀ t : Fin (r' + 1),
          ∑ σ : Equiv.Perm (Fin (r' + 3)),
            signK (k := k) σ * (-1 : k) ^ (t.1 + 1) *
              ∑ r1 ∈ Finset.range (x (σ t.succ.succ)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen,
                ∑ c : Sl2Gen,
                  (bCoeff a b (x (σ t.succ.succ)).1 : k) *
                    (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) *
                      ω (Fin.cons (a, r1) (Fin.cons (b, (x (σ t.succ.succ)).2 - 1 - r1)
                        (Fin.cons (c, (x (σ 0)).2 + (x (σ 1)).2 + 1)
                          (fun u : Fin r' => x (σ (t.succAbove u).succ.succ))))) j =
          -S3 := by
        intro t
        set pt : Equiv.Perm (Fin (r' + 3)) := liftPerm0 (liftPerm0 (shiftPerm t)) * cyc⁻¹
        rw [← Equiv.sum_comp (Equiv.mulRight pt⁻¹), ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hmr : ∀ p, (Equiv.mulRight pt⁻¹ σ) p = σ (pt⁻¹ p) := fun _ => rfl
        have hpt0 : pt⁻¹ 0 = 1 :=
          (Equiv.symm_apply_eq pt).mpr (by
            symm; simp only [pt, Equiv.Perm.coe_mul, Function.comp_apply]
            have h1 : cyc⁻¹ 1 = 0 := (Equiv.symm_apply_eq cyc).mpr hcyc0.symm
            rw [h1, liftPerm0_zero])
        have hpt1 : pt⁻¹ 1 = 2 :=
          (Equiv.symm_apply_eq pt).mpr (by
            symm; simp only [pt, Equiv.Perm.coe_mul, Function.comp_apply]
            have h2 : cyc⁻¹ 2 = 1 := (Equiv.symm_apply_eq cyc).mpr hcyc1.symm
            rw [h2]
            change liftPerm0 (liftPerm0 (shiftPerm t)) (0 : Fin (r' + 2)).succ = 1
            rw [liftPerm0_succ, liftPerm0_zero]; rfl)
        have hpt_t : pt⁻¹ t.succ.succ = 0 :=
          (Equiv.symm_apply_eq pt).mpr (by
            symm; simp only [pt, Equiv.Perm.coe_mul, Function.comp_apply]
            have h0 : cyc⁻¹ 0 = 2 := (Equiv.symm_apply_eq cyc).mpr hcyc2.symm
            rw [h0]
            change liftPerm0 (liftPerm0 (shiftPerm t)) (0 : Fin (r' + 1)).succ.succ = t.succ.succ
            rw [liftPerm0_succ, liftPerm0_succ, shiftPerm_zero])
        have hpt_u : ∀ u : Fin r', pt⁻¹ (t.succAbove u).succ.succ = u.succ.succ.succ := fun u =>
          (Equiv.symm_apply_eq pt).mpr (by
            symm; simp only [pt, Equiv.Perm.coe_mul, Function.comp_apply]
            have hu : cyc⁻¹ u.succ.succ.succ = u.succ.succ.succ :=
              (Equiv.symm_apply_eq cyc).mpr (hcycu u).symm
            rw [hu, liftPerm0_succ, liftPerm0_succ, shiftPerm_succ])
        have hsgn : signK (k := k) (σ * pt⁻¹) * (-1 : k) ^ (t.1 + 1) = -signK σ := by
          rw [signK_mul, signK_inv]
          simp only [pt, signK_mul, sign_liftPerm0, sign_shiftPerm, signK_inv, hcyc_sgn, mul_one,
            pow_succ]
          have hsq : ((-1 : k) ^ t.1) * ((-1 : k) ^ t.1) = 1 := by
            rw [← pow_add, ← two_mul, pow_mul]; norm_num
          calc signK (k := k) σ * (-1 : k) ^ t.1 * ((-1 : k) ^ t.1 * -1)
              = -signK (k := k) σ * (((-1 : k) ^ t.1) * ((-1 : k) ^ t.1)) := by ring
            _ = -signK (k := k) σ := by rw [hsq, mul_one]
        change (signK (k := k) (σ * pt⁻¹) * (-1 : k) ^ (t.1 + 1)) * _ = _
        simp_rw [hmr, hpt0, hpt1, hpt_t, hpt_u]
        rw [hsgn, neg_mul]
        congr 1
        congr 1
        refine Finset.sum_congr rfl fun r1 _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
        rw [hω_cyc]
      simp_rw [ht_eq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hfac_eq : ((r' + 1).factorial : k) = ((r' + 1 : ℕ) : k) * (r'.factorial : k) := by
        rw [Nat.factorial_succ, Nat.cast_mul]
      rw [hfac_eq]
      have h1ne : ((r' + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      field_simp [h2ne, hfac_r', h1ne]
    rw [h31, h32]; ring

lemma lapTwoB_combine [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) (j : Fin (n + 1)) :
    lapTwoB1 ω x j + lapTwoB2 ω x j =
      -(4 : k)⁻¹ * ((r.factorial : k)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
          ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
            (cas2Int (x (σ 0)).1 (x (σ 1)).1 c0 c1 : k) *
              ω (Fin.cons (c0, (x (σ 0)).2)
                (Fin.cons (c1, (x (σ 1)).2) (fun t : Fin r => x (σ t.succ.succ)))) j) := by
  have hfac_r : (r.factorial : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero r)
  have h2ne : (2 : k) ≠ 0 := two_ne_zero
  have h01 : (0 : Fin (r + 2)) ≠ 1 := Fin.zero_ne_one
  set sw : Equiv.Perm (Fin (r + 2)) := Equiv.swap 0 1
  have hsw_sgn : signK (k := k) sw = -1 := by
    simp [sw, signK, Equiv.Perm.sign_swap h01]
  have hsw_tail : ∀ t : Fin r, sw t.succ.succ = t.succ.succ := by
    intro t
    exact Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
      (by intro h; have := congrArg Fin.val h; simp at this)
  set g01 : Equiv.Perm (Fin (r + 2)) → k := fun σ =>
    ∑ r1 ∈ Finset.range (x (σ 0)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
      (bCoeff a b (x (σ 0)).1 : k) * (sl2Coeff a (x (σ 1)).1 c : k) *
        ω (Fin.cons (c, r1 + (x (σ 1)).2 + 1)
          (Fin.cons (b, (x (σ 0)).2 - 1 - r1)
            (fun t : Fin r => x (σ t.succ.succ)))) j
  set g10 : Equiv.Perm (Fin (r + 2)) → k := fun σ =>
    ∑ r1 ∈ Finset.range (x (σ 1)).2, ∑ a : Sl2Gen, ∑ b : Sl2Gen, ∑ c : Sl2Gen,
      (bCoeff a b (x (σ 1)).1 : k) * (sl2Coeff a (x (σ 0)).1 c : k) *
        ω (Fin.cons (c, r1 + (x (σ 0)).2 + 1)
          (Fin.cons (b, (x (σ 1)).2 - 1 - r1)
            (fun t : Fin r => x (σ t.succ.succ)))) j
  have hsw_sum :
      ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * g01 σ =
      -∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * g10 σ := by
    rw [← Equiv.sum_comp (Equiv.mulRight sw), ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hmr : ∀ p, (Equiv.mulRight sw σ) p = σ (sw p) := fun _ => rfl
    have h0 : sw 0 = 1 := Equiv.swap_apply_left 0 1
    have h1 : sw 1 = 0 := Equiv.swap_apply_right 0 1
    have hsgn : signK (k := k) (σ * sw) = -signK (k := k) σ := by
      rw [signK_mul, hsw_sgn]; ring
    change signK (k := k) (σ * sw) * g01 (Equiv.mulRight sw σ) = _
    simp only [g01, g10, hmr, h0, h1, hsw_tail, hsgn]; ring
  have hTwoB1_sym :
      lapTwoB1 ω x j = (r.factorial : k)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
          (-(2 : k)⁻¹ * g01 σ + (2 : k)⁻¹ * g10 σ) := by
    have hhalf :
        ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
            (-(2 : k)⁻¹ * g01 σ + (2 : k)⁻¹ * g10 σ) =
        -∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * g01 σ := by
      simp_rw [mul_add, Finset.sum_add_distrib]
      have ha : (∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * (-(2 : k)⁻¹ * g01 σ)) =
          -(2 : k)⁻¹ * ∑ σ, signK (k := k) σ * g01 σ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      have hb : (∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ * ((2 : k)⁻¹ * g10 σ)) =
          (2 : k)⁻¹ * ∑ σ, signK (k := k) σ * g10 σ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun σ _ => by ring
      rw [ha, hb, hsw_sum]; ring
    rw [hhalf]; simp only [lapTwoB1, g01]; ring
  have hTwoB2_pull :
      lapTwoB2 ω x j = (r.factorial : k)⁻¹ *
        ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
          ((4 : k)⁻¹ *
            ∑ u ∈ Finset.range ((x (σ 0)).2 + (x (σ 1)).2 + 1),
              ∑ c : Sl2Gen, ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
                (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) * (bCoeff b1 b2 c : k) *
                  ω (Fin.cons (b1, u)
                    (Fin.cons (b2, (x (σ 0)).2 + (x (σ 1)).2 - u)
                      (fun t : Fin r => x (σ t.succ.succ)))) j) := by
    simp only [lapTwoB2]
    have h4f : (4 * (r.factorial : k))⁻¹ = (r.factorial : k)⁻¹ * (4 : k)⁻¹ := by
      field_simp [h2ne, hfac_r]
    rw [h4f, mul_assoc, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [← mul_assoc, mul_comm (4 : k)⁻¹ (signK σ), mul_assoc]
    congr 1; congr 1
    conv_lhs => arg 2; ext c; rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun c _ => ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b1 _ => Finset.sum_congr rfl fun b2 _ => by ring
  rw [hTwoB1_sym, hTwoB2_pull, ← mul_add, ← Finset.sum_add_distrib]
  have hpt : ∀ σ : Equiv.Perm (Fin (r + 2)),
      signK (k := k) σ * (-(2 : k)⁻¹ * g01 σ + (2 : k)⁻¹ * g10 σ) +
      signK (k := k) σ * ((4 : k)⁻¹ *
        ∑ u ∈ Finset.range ((x (σ 0)).2 + (x (σ 1)).2 + 1),
          ∑ c : Sl2Gen, ∑ b1 : Sl2Gen, ∑ b2 : Sl2Gen,
            (sl2Coeff (x (σ 0)).1 (x (σ 1)).1 c : k) * (bCoeff b1 b2 c : k) *
              ω (Fin.cons (b1, u)
                (Fin.cons (b2, (x (σ 0)).2 + (x (σ 1)).2 - u)
                  (fun t : Fin r => x (σ t.succ.succ)))) j) =
      -(4 : k)⁻¹ * (signK (k := k) σ *
        ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
          (cas2Int (x (σ 0)).1 (x (σ 1)).1 c0 c1 : k) *
            ω (Fin.cons (c0, (x (σ 0)).2)
              (Fin.cons (c1, (x (σ 1)).2) (fun t : Fin r => x (σ t.succ.succ)))) j) := by
    intro σ
    rw [← mul_add]
    have hFalt : ∀ p q : LoopGen,
        ω (Fin.cons p (Fin.cons q (fun t : Fin r => x (σ t.succ.succ)))) j =
          -ω (Fin.cons q (Fin.cons p (fun t : Fin r => x (σ t.succ.succ)))) j := by
      intro p q
      exact congrFun (IsAlternating.cons_swap hω p q (fun t : Fin r => x (σ t.succ.succ))) j
    have hpw := twoBody_pointwise
      (fun p q => ω (Fin.cons p (Fin.cons q (fun t : Fin r => x (σ t.succ.succ)))) j)
      hFalt (x (σ 0)).1 (x (σ 1)).1 (x (σ 0)).2 (x (σ 1)).2
    simp only [g01, g10]
    rw [hpw]; ring
  simp_rw [hpt, ← Finset.mul_sum]; ring

/-- Garland–Lepowsky Laplacian in degree `i = r + 2` (pointwise formula). -/
lemma laplacian_deg_succ2_raw [CharZero k] {r n : ℕ} (ω : RawCochain k (r + 2) n)
    (hω : IsAlternating ω) (x : Fin (r + 2) → LoopGen) :
    ceDiffRaw (ceDiffStar ω) x + ceDiffStar (ceDiffRaw ω) x =
      (2 * (loopDegTuple x : k)) • ω x - (4 : k)⁻¹ • argCasimir ω x := by
  ext j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  rw [argCasimir_deg_succ2 ω hω x, ceDiffRaw_ceDiffStar_split ω hω x j,
    ceDiffStar_ceDiffRaw_split ω hω x j]
  simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  have hdeg : (loopDegTuple x : k) =
      (∑ p : Fin (r + 2), ((x p).2 : k)) + ((r + 2 : ℕ) : k) := by
    simp only [loopDegTuple, Nat.cast_sum, Nat.cast_add, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    push_cast; rfl
  calc (lapTwoB2 ω x j + lapThreeB2 ω x j) +
          (lapOneB ω x j + lapTwoB1 ω x j + lapThreeB1 ω x j)
      = lapOneB ω x j + (lapTwoB1 ω x j + lapTwoB2 ω x j) +
          (lapThreeB1 ω x j + lapThreeB2 ω x j) := by ring
    _ = lapOneB ω x j +
          (-(4 : k)⁻¹ * ((r.factorial : k)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
              ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
                (cas2Int (x (σ 0)).1 (x (σ 1)).1 c0 c1 : k) *
                  ω (Fin.cons (c0, (x (σ 0)).2)
                    (Fin.cons (c1, (x (σ 1)).2) (fun t : Fin r => x (σ t.succ.succ)))) j)) +
          0 := by
        rw [lapTwoB_combine ω hω x j, lapThreeB_cancel ω hω x j]
    _ = 2 * (loopDegTuple x : k) * ω x j -
        4⁻¹ * (8 * ((r + 2 : ℕ) : k) * ω x j +
          (r.factorial : k)⁻¹ *
            ∑ σ : Equiv.Perm (Fin (r + 2)), signK (k := k) σ *
              ∑ c0 : Sl2Gen, ∑ c1 : Sl2Gen,
                (cas2Int (x (σ 0)).1 (x (σ 1)).1 c0 c1 : k) *
                  ω (Fin.cons (c0, (x (σ 0)).2)
                    (Fin.cons (c1, (x (σ 1)).2) (fun t : Fin r => x (σ t.succ.succ)))) j) := by
        simp only [lapOneB, hdeg]; ring

lemma argAct_isHomogDeg {i n d : ℕ} (X : Sl2Gen) {ω : RawCochain k i n}
    (hd : IsHomogDeg d ω) : IsHomogDeg d (argAct X ω) := by
  intro x hx
  ext j
  simp only [argAct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun c _ => ?_
  have hdeg : loopDegTuple (Function.update x p (c, (x p).2)) = loopDegTuple x := by
    simp only [loopDegTuple]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hqp : q = p
    · subst hqp; simp
    · simp [Function.update_of_ne hqp]
  rw [hd _ (hdeg.symm ▸ hx), Pi.zero_apply, mul_zero]

lemma argCasimir_isHomogDeg {i n d : ℕ} {ω : RawCochain k i n} (hd : IsHomogDeg d ω) :
    IsHomogDeg d (argCasimir ω) := by
  intro x hx
  simp only [argCasimir, Pi.add_apply, Pi.smul_apply]
  rw [argAct_isHomogDeg .h (argAct_isHomogDeg .h hd) x hx,
      argAct_isHomogDeg .e (argAct_isHomogDeg .f hd) x hx,
      argAct_isHomogDeg .f (argAct_isHomogDeg .e hd) x hx]
  simp

/-- Garland–Lepowsky Laplacian on homogeneous invariant cochains of degree `m + 1`. -/
lemma laplacian_inv [CharZero k] {m n d : ℕ} (ω : RawCochain k (m + 1) n)
    (hω : IsInvCochain ω) (hd : IsHomogDeg d ω) :
    ceDiffRaw (ceDiffStar ω) + ceDiffStar (ceDiffRaw ω) =
      (2 * (d : k) - (4 : k)⁻¹ * ((n * (n + 2) : ℕ) : k)) • ω := by
  have hraw : ceDiffRaw (ceDiffStar ω) + ceDiffStar (ceDiffRaw ω) =
      (2 * (d : k)) • ω - (4 : k)⁻¹ • argCasimir ω := by
    cases m with
    | zero => exact laplacian_deg1 ω hω.1 hd
    | succ r =>
      ext x j
      have hpt := congrFun (laplacian_deg_succ2_raw ω hω.1 x) j
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hpt ⊢
      rw [hpt]
      by_cases hx : loopDegTuple x = d
      · rw [hx]
      · rw [hd x hx, argCasimir_isHomogDeg hd x hx]; simp
  rw [hraw, argCasimir_of_isSl2Invariant hω.2.2]
  ext x j
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Any homogeneous invariant cocycle whose loop-degree `d` violates `8 * d = n * (n + 2)`
is a coboundary! -/
lemma isCoboundary_of_homog_ne [CharZero k] {i n d : ℕ} {ω : RawCochain k i n}
    (hω : IsCocycle ω) (hd : IsHomogDeg d ω) (hne : 8 * d ≠ n * (n + 2)) :
    IsCoboundary ω := by
  cases i with
  | zero =>
    change ω = 0
    ext x j
    by_cases hd0 : d = 0
    · subst hd0
      have hn0 : n * (n + 2) ≠ 0 := by omega
      have hcas : argCasimir ω x = ((n * (n + 2) : ℕ) : k) • ω x :=
        congrFun (argCasimir_of_isSl2Invariant hω.1.2.2) x
      have hcas0 : argCasimir ω x = 0 := by
        simp [argCasimir, argAct]
      have hmul : ((n * (n + 2) : ℕ) : k) * ω x j = 0 := by
        have := congrFun (hcas.symm.trans hcas0) j
        simpa [Pi.smul_apply, smul_eq_mul] using this
      exact (mul_eq_zero.mp hmul).resolve_left (Nat.cast_ne_zero.mpr hn0)
    · have hloop : loopDegTuple x = 0 := by simp [loopDegTuple]
      rw [hd x (by omega)]; rfl
  | succ m =>
    set c : k := 2 * (d : k) - (4 : k)⁻¹ * ((n * (n + 2) : ℕ) : k)
    have hc : c ≠ 0 := by
      intro h0
      have h4 : (4 : k) * c = 0 := by rw [h0, mul_zero]
      have h4' : (4 : k) * c = ((8 * d : ℕ) : k) - ((n * (n + 2) : ℕ) : k) := by
        simp only [c, Nat.cast_mul, Nat.cast_ofNat]; ring
      rw [h4'] at h4
      have heq : ((8 * d : ℕ) : k) = ((n * (n + 2) : ℕ) : k) := sub_eq_zero.mp h4
      exact hne (Nat.cast_injective heq)
    refine ⟨c⁻¹ • ceDiffStar ω, IsInvCochain.smul c⁻¹ (ceDiffStar_isInvCochain hω.1), ?_⟩
    have hlap := laplacian_inv ω hω.1 hd
    rw [hω.2, ceDiffStar_zero, add_zero] at hlap
    rw [ceDiffRaw_smul, hlap, smul_smul, inv_mul_cancel₀ hc, one_smul]

end Laplacian

/-! ### Section 6: Weight-Degree Uniqueness, `OmegaGen`, Borel–Weil–Bott, and Cup Product -/

section Cohomology

variable {k : Type} [Field k]

lemma eight_mul_eq_mul_add_two {d n : ℕ} (h : 8 * d = n * (n + 2)) :
    ∃ r : ℕ, n = 2 * r ∧ d = r * (r + 1) / 2 := by
  have heven : n % 2 = 0 := by
    by_contra hodd
    have h1 : n % 2 = 1 := by omega
    have hmod : (n * (n + 2)) % 2 = 1 := by
      rw [Nat.mul_mod, Nat.add_mod, h1]
    omega
  refine ⟨n / 2, by omega, ?_⟩
  have h2 : n = 2 * (n / 2) := by omega
  have hmul : 8 * d = 4 * ((n / 2) * (n / 2 + 1)) := by
    calc 8 * d = (2 * (n / 2)) * (2 * (n / 2) + 2) := by rw [h, ← h2]
      _ = 4 * ((n / 2) * (n / 2 + 1)) := by ring
  have hd2 : 2 * d = (n / 2) * (n / 2 + 1) := by omega
  rw [← hd2, Nat.mul_div_cancel_left d (by norm_num)]

lemma two_mul_tri_div (r : ℕ) : 2 * (r * (r + 1) / 2) = r * (r + 1) := by
  have heven : 2 ∣ r * (r + 1) := by
    rcases Nat.even_or_odd r with ⟨t, rfl⟩ | ⟨t, rfl⟩
    · exact ⟨t * (t + t + 1), by ring⟩
    · exact ⟨(2 * t + 1) * (t + 1), by ring⟩
  exact Nat.mul_div_cancel' heven

lemma sum_succ_tri_aux : ∀ (c : ℕ) (S : Finset ℕ), S.card = c →
    c * (c + 1) ≤ 2 * ∑ m ∈ S, (m + 1) ∧
    (2 * ∑ m ∈ S, (m + 1) = c * (c + 1) → S = Finset.range c) := by
  intro c
  induction c with
  | zero =>
    intro S hS
    have h0 : S = ∅ := Finset.card_eq_zero.mp hS
    subst h0
    exact ⟨by simp, fun _ => rfl⟩
  | succ m ih =>
    intro S hS
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set M : ℕ := S.max' hne
    have hM_mem : M ∈ S := Finset.max'_mem S hne
    set S' : Finset ℕ := S.erase M
    have hS'_card : S'.card = m := by
      rw [Finset.card_erase_of_mem hM_mem, hS]; omega
    have hS'_sub : S' ⊆ Finset.range M := by
      intro a ha
      rw [Finset.mem_range]
      have ha_ne : a ≠ M := (Finset.mem_erase.mp ha).1
      have ha_le : a ≤ M := Finset.le_max' S a (Finset.mem_erase.mp ha).2
      omega
    have hm_le_M : m ≤ M := by
      have := Finset.card_le_card hS'_sub
      rwa [hS'_card, Finset.card_range] at this
    have hsum : ∑ a ∈ S, (a + 1) = (∑ a ∈ S', (a + 1)) + (M + 1) := by
      have h1 : (M + 1) + ∑ a ∈ S', (a + 1) = ∑ a ∈ S, (a + 1) :=
        Finset.add_sum_erase S (fun a => a + 1) hM_mem
      omega
    obtain ⟨hih_le, hih_eq⟩ := ih S' hS'_card
    have h1 : (m + 1) * (m + 2) = m * (m + 1) + 2 * (m + 1) := by ring
    have hle : (m + 1) * (m + 2) ≤ 2 * ∑ a ∈ S, (a + 1) := by
      rw [h1, hsum]; omega
    refine ⟨hle, fun heq => ?_⟩
    have hM_eq : M = m := by rw [h1, hsum] at heq; omega
    have hS'_sum : 2 * ∑ a ∈ S', (a + 1) = m * (m + 1) := by rw [h1, hsum, hM_eq] at heq; omega
    have hS'_range : S' = Finset.range m := hih_eq hS'_sum
    have hS_ins : S = insert M S' := (Finset.insert_erase hM_mem).symm
    rw [hS_ins, hM_eq, hS'_range, Finset.range_add_one]

/-- Canonical target basis tuple `((e, 0), (e, 1), ..., (e, r - 1))`. -/
def targetTuple (r : ℕ) : Fin r → LoopGen := fun t => (.e, t.1)

lemma targetTuple_injective (r : ℕ) : Function.Injective (targetTuple r) := by
  intro a b h
  apply Fin.ext
  exact congrArg Prod.snd h

lemma two_mul_loopDegTuple_target (r : ℕ) :
    2 * loopDegTuple (targetTuple r) = r * (r + 1) := by
  induction r with
  | zero => simp [loopDegTuple]
  | succ m ih =>
    unfold loopDegTuple targetTuple at ih ⊢
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    have : 2 * ∑ x : Fin m, (x.1 + 1) = m * (m + 1) := ih
    calc 2 * ((∑ x : Fin m, (x.1 + 1)) + (m + 1))
        = 2 * (∑ x : Fin m, (x.1 + 1)) + 2 * (m + 1) := by ring
      _ = m * (m + 1) + 2 * (m + 1) := by rw [this]
      _ = (m + 1) * (m + 1 + 1) := by ring

lemma loopDegTuple_targetTuple (r : ℕ) :
    loopDegTuple (targetTuple r) = r * (r + 1) / 2 := by
  have h := two_mul_loopDegTuple_target r
  rw [← h, Nat.mul_div_cancel_left _ (by norm_num)]

lemma argAct_h {i n : ℕ} (ω : RawCochain k i n) (x : Fin i → LoopGen) :
    argAct .h ω x = ((∑ p : Fin i, sl2Wt (x p).1 : ℤ) : k) • ω x := by
  simp only [argAct, sl2Coeff_h]
  have hterm : ∀ p : Fin i,
      ∑ c : Sl2Gen, ((if (x p).1 = c then sl2Wt (x p).1 else 0 : ℤ) : k) •
          ω (Function.update x p (c, (x p).2)) =
        (sl2Wt (x p).1 : k) • ω x := by
    intro p
    rw [Finset.sum_eq_single (x p).1]
    · rw [if_pos rfl]
      have : Function.update x p ((x p).1, (x p).2) = x := by simp
      rw [this]
    · intro c _ hc; rw [if_neg (Ne.symm hc), Int.cast_zero, zero_smul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm, ← Finset.sum_smul, Int.cast_sum]

lemma head_weight_eq [CharZero k] {i n : ℕ} {ω : RawCochain k i n}
    (hω : IsSl2Invariant ω) (x : Fin i → LoopGen) (h0 : ω x 0 ≠ 0) :
    ∑ p : Fin i, sl2Wt (x p).1 = (n : ℤ) := by
  have hh := congrFun (hω .h x) 0
  rw [argAct_h] at hh
  simp only [vAct, Fin.val_zero, Nat.cast_zero, Int.cast_zero, mul_zero, sub_zero,
    Pi.smul_apply, smul_eq_mul] at hh
  have hcast : ((n : ℤ) : k) = ((∑ p : Fin i, sl2Wt (x p).1 : ℤ) : k) :=
    mul_right_cancel₀ h0 hh
  exact (Int.cast_injective hcast).symm

lemma isSl2Invariant_zero_of_head_zero [CharZero k] {i n : ℕ} {ω : RawCochain k i n}
    (hω : IsSl2Invariant ω) (h0 : ∀ x : Fin i → LoopGen, ω x 0 = 0) : ω = 0 := by
  have hall : ∀ (m : ℕ) (hm : m < n + 1) (x : Fin i → LoopGen), ω x ⟨m, hm⟩ = 0 := by
    intro m
    induction m with
    | zero => intro _ x; exact h0 x
    | succ m ih =>
      intro hm x
      have he := congrFun (hω .e x) ⟨m, by omega⟩
      simp only [vAct, dif_pos hm, argAct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at he
      have hrhs : (∑ p : Fin i, ∑ c : Sl2Gen,
          (sl2Coeff .e (x p).1 c : k) * ω (Function.update x p (c, (x p).2)) ⟨m, by omega⟩) = 0 :=
        Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun c _ => by
          rw [ih (by omega), mul_zero]
      rw [hrhs] at he
      have hne : ((m + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
      exact (mul_eq_zero.mp he).resolve_left hne
  ext x j
  exact hall j.1 j.2 x

lemma sl2Wt_le_ite (a : Sl2Gen) : sl2Wt a ≤ if a = .e then 2 else 0 := by
  cases a <;> decide

lemma sl2Wt_ge_neg_two (a : Sl2Gen) : (-2 : ℤ) ≤ sl2Wt a := by
  cases a <;> decide

/-- Core weight-degree uniqueness: any alternating `sl_2`-invariant cochain of degree `i`,
coefficient `V_{2r}`, and loop-degree `r(r+1)/2` with `ω x 0 ≠ 0` forces `i = r` and
`x` to be a permutation of `targetTuple r`. -/
lemma head_ne_zero_forces_target [CharZero k] {i r : ℕ} {ω : RawCochain k i (2 * r)}
    (halt : IsAlternating ω) (hinv : IsSl2Invariant ω)
    (hd : IsHomogDeg (r * (r + 1) / 2) ω) (x : Fin i → LoopGen) (hx : ω x 0 ≠ 0) :
    i = r ∧ (∀ p : Fin i, (x p).1 = .e) ∧
      (Finset.univ.image (fun p : Fin i => (x p).2) = Finset.range r) ∧
      Function.Injective (fun p : Fin i => (x p).2) := by
  have hdeg : loopDegTuple x = r * (r + 1) / 2 := by
    by_contra hne
    exact hx (congrFun (hd x hne) 0)
  have h2deg : 2 * loopDegTuple x = r * (r + 1) := by
    rw [hdeg, two_mul_tri_div]
  have hwt : ∑ p : Fin i, sl2Wt (x p).1 = (2 * r : ℤ) := by
    have := head_weight_eq hinv x hx
    simpa [Nat.cast_mul, Nat.cast_ofNat] using this
  set P : Finset (Fin i) := Finset.univ.filter (fun p => (x p).1 = .e)
  have hwt_le : (∑ p : Fin i, sl2Wt (x p).1) ≤ 2 * (P.card : ℤ) := by
    calc ∑ p : Fin i, sl2Wt (x p).1
        ≤ ∑ p : Fin i, (if (x p).1 = .e then (2 : ℤ) else 0) :=
          Finset.sum_le_sum fun p _ => sl2Wt_le_ite (x p).1
      _ = 2 * (P.card : ℤ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]; ring
  have hr_le_P : r ≤ P.card := by omega
  have hinjP : Set.InjOn (fun p : Fin i => (x p).2) (P : Set (Fin i)) := by
    intro a ha b hb hab
    by_contra hne
    have ha' : (x a).1 = .e := (Finset.mem_filter.mp ha).2
    have hb' : (x b).1 = .e := (Finset.mem_filter.mp hb).2
    have hxa : x a = x b := Prod.ext (ha'.trans hb'.symm) hab
    exact hx (congrFun (halt.2 x a b hne hxa) 0)
  set S : Finset ℕ := P.image (fun p => (x p).2)
  have hS_card : S.card = P.card := Finset.card_image_of_injOn hinjP
  have hS_sum : ∑ m ∈ S, (m + 1) = ∑ p ∈ P, ((x p).2 + 1) := Finset.sum_image hinjP
  have hP_le_deg : ∑ p ∈ P, ((x p).2 + 1) ≤ loopDegTuple x :=
    Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  obtain ⟨hS_tri, hS_eq⟩ := sum_succ_tri_aux S.card S rfl
  have hP_tri : P.card * (P.card + 1) ≤ r * (r + 1) := by
    rw [← hS_card]
    calc S.card * (S.card + 1) ≤ 2 * ∑ m ∈ S, (m + 1) := hS_tri
      _ = 2 * ∑ p ∈ P, ((x p).2 + 1) := by rw [hS_sum]
      _ ≤ 2 * loopDegTuple x := Nat.mul_le_mul_left 2 hP_le_deg
      _ = r * (r + 1) := h2deg
  have hP_eq_r : P.card = r := by
    by_contra hne
    have hgt : r + 1 ≤ P.card := by omega
    have : (r + 1) * (r + 2) ≤ P.card * (P.card + 1) := Nat.mul_le_mul hgt (by omega)
    nlinarith
  have hS_eq_tri : 2 * ∑ m ∈ S, (m + 1) = S.card * (S.card + 1) := by
    rw [hS_card, hP_eq_r]
    have hle1 : 2 * ∑ m ∈ S, (m + 1) ≤ r * (r + 1) := by omega
    have hge1 : r * (r + 1) ≤ 2 * ∑ m ∈ S, (m + 1) := by rw [← hP_eq_r, ← hS_card]; exact hS_tri
    omega
  have hS_range : S = Finset.range r := by
    have := hS_eq hS_eq_tri
    rwa [hS_card, hP_eq_r] at this
  have hsum_eq : ∑ p ∈ P, ((x p).2 + 1) = ∑ p : Fin i, ((x p).2 + 1) := by
    change ∑ p ∈ P, ((x p).2 + 1) = loopDegTuple x
    have h2eq : 2 * ∑ p ∈ P, ((x p).2 + 1) = 2 * loopDegTuple x := by
      rw [← hS_sum, hS_eq_tri, hS_card, hP_eq_r, h2deg]
    omega
  have hP_univ : P = Finset.univ := by
    ext q
    simp only [Finset.mem_univ, iff_true]
    by_contra hq
    have hlt : ∑ p ∈ P, ((x p).2 + 1) < ∑ p : Fin i, ((x p).2 + 1) := by
      have hsub : insert q P ⊆ Finset.univ := Finset.subset_univ _
      have h1 : ∑ p ∈ insert q P, ((x p).2 + 1) ≤ ∑ p : Fin i, ((x p).2 + 1) :=
        Finset.sum_le_sum_of_subset hsub
      rw [Finset.sum_insert hq] at h1
      omega
    omega
  have hi_eq : i = r := by
    calc i = (Finset.univ : Finset (Fin i)).card := by simp
      _ = P.card := by rw [hP_univ]
      _ = r := hP_eq_r
  have hall_e : ∀ p : Fin i, (x p).1 = .e := fun p => by
    have hp : p ∈ P := by rw [hP_univ]; exact Finset.mem_univ p
    exact (Finset.mem_filter.mp hp).2
  have himg : Finset.univ.image (fun p : Fin i => (x p).2) = Finset.range r := by
    rw [← hP_univ]; exact hS_range
  have hinj : Function.Injective (fun p : Fin i => (x p).2) := fun a b hab =>
    hinjP (by rw [hP_univ]; exact Finset.mem_univ a)
      (by rw [hP_univ]; exact Finset.mem_univ b) hab
  exact ⟨hi_eq, hall_e, himg, hinj⟩

lemma homog_tri_eq_zero_of_ne [CharZero k] {i r : ℕ} {ω : RawCochain k i (2 * r)}
    (halt : IsAlternating ω) (hinv : IsSl2Invariant ω)
    (hd : IsHomogDeg (r * (r + 1) / 2) ω) (hne : i ≠ r) : ω = 0 := by
  apply isSl2Invariant_zero_of_head_zero hinv
  intro x
  by_contra hx
  exact hne (head_ne_zero_forces_target halt hinv hd x hx).1

lemma homog_tri_eq_zero_of_target_zero [CharZero k] {r : ℕ} {ω : RawCochain k r (2 * r)}
    (halt : IsAlternating ω) (hinv : IsSl2Invariant ω)
    (hd : IsHomogDeg (r * (r + 1) / 2) ω) (ht : ω (targetTuple r) 0 = 0) : ω = 0 := by
  apply isSl2Invariant_zero_of_head_zero hinv
  intro x
  by_contra hx
  obtain ⟨_, hall_e, himg, hinj⟩ := head_ne_zero_forces_target halt hinv hd x hx
  have hlt : ∀ p : Fin r, (x p).2 < r := fun p => by
    have hmem : (x p).2 ∈ Finset.range r := by
      rw [← himg]; exact Finset.mem_image_of_mem _ (Finset.mem_univ p)
    exact Finset.mem_range.mp hmem
  let f : Fin r → Fin r := fun p => ⟨(x p).2, hlt p⟩
  have hfinj : Function.Injective f := fun a b h => hinj (congrArg Fin.val h)
  let σ : Equiv.Perm (Fin r) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hfinj)
  have hcomp : x = targetTuple r ∘ ⇑σ := by
    funext p
    exact Prod.ext (hall_e p) rfl
  rw [hcomp, halt.1] at hx
  simp only [Pi.smul_apply, smul_eq_mul, ht, mul_zero] at hx
  exact hx trivial

/-- Scalar adjoint `sl_2`-action on scalar-valued cochains `(Fin r → LoopGen) → k`. -/
def argActS {r : ℕ} (X : Sl2Gen) (f : (Fin r → LoopGen) → k) : (Fin r → LoopGen) → k :=
  fun x => ∑ p : Fin r, ∑ c : Sl2Gen,
    (sl2Coeff X (x p).1 c : k) * f (Function.update x p (c, (x p).2))

lemma argActS_zero {r : ℕ} (X : Sl2Gen) : argActS (k := k) (r := r) X 0 = 0 := by
  ext x; simp [argActS]

lemma argActS_smul {r : ℕ} (X : Sl2Gen) (a : k) (f : (Fin r → LoopGen) → k) :
    argActS X (a • f) = a • argActS X f := by
  ext x
  simp only [argActS, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun c _ => by ring

lemma argActS_h {r : ℕ} (f : (Fin r → LoopGen) → k) (x : Fin r → LoopGen) :
    argActS .h f x = ((∑ p : Fin r, sl2Wt (x p).1 : ℤ) : k) * f x := by
  simp only [argActS, sl2Coeff_h]
  have hterm : ∀ p : Fin r,
      ∑ c : Sl2Gen, ((if (x p).1 = c then sl2Wt (x p).1 else 0 : ℤ) : k) *
          f (Function.update x p (c, (x p).2)) =
        (sl2Wt (x p).1 : k) * f x := by
    intro p
    rw [Finset.sum_eq_single (x p).1]
    · rw [if_pos rfl]
      have : Function.update x p ((x p).1, (x p).2) = x := by simp
      rw [this]
    · intro c _ hc; rw [if_neg (Ne.symm hc), Int.cast_zero, zero_mul]
    · intro h; exact (h (Finset.mem_univ _)).elim
  simp_rw [hterm, ← Finset.sum_mul, Int.cast_sum]

/-- `argActS` is an anti-homomorphism of `sl_2`: `[argActS X, argActS Y] = -argActS [X, Y]`. -/
lemma argActS_comm {r : ℕ} (X Y : Sl2Gen) (f : (Fin r → LoopGen) → k) :
    argActS X (argActS Y f) - argActS Y (argActS X f) =
      -∑ Z : Sl2Gen, (sl2Coeff X Y Z : k) • argActS Z f := by
  have hexp : ∀ (A B : Sl2Gen) (x : Fin r → LoopGen),
      argActS A (argActS B f) x =
        (∑ p : Fin r, ∑ c : Sl2Gen,
          (∑ d : Sl2Gen, (sl2Coeff A (x p).1 d : k) * (sl2Coeff B d c : k)) *
            f (Function.update x p (c, (x p).2))) +
        (∑ p : Fin r, ∑ q : Fin r,
          if p ≠ q then
            ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
              (sl2Coeff A (x p).1 c1 : k) * (sl2Coeff B (x q).1 c2 : k) *
                f (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
          else 0) := by
    intro A B x
    simp only [argActS]
    have hsplit : ∀ p : Fin r,
        (∑ d : Sl2Gen, (sl2Coeff A (x p).1 d : k) *
          ∑ q : Fin r, ∑ c2 : Sl2Gen,
            (sl2Coeff B (Function.update x p (d, (x p).2) q).1 c2 : k) *
              f (Function.update (Function.update x p (d, (x p).2)) q
                (c2, (Function.update x p (d, (x p).2) q).2))) =
        (∑ c : Sl2Gen,
          (∑ d : Sl2Gen, (sl2Coeff A (x p).1 d : k) * (sl2Coeff B d c : k)) *
            f (Function.update x p (c, (x p).2))) +
        (∑ q : Fin r,
          if p ≠ q then
            ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
              (sl2Coeff A (x p).1 c1 : k) * (sl2Coeff B (x q).1 c2 : k) *
                f (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
          else 0) := by
      intro p
      have hinner : ∀ d : Sl2Gen,
          (∑ q : Fin r, ∑ c2 : Sl2Gen,
            (sl2Coeff B (Function.update x p (d, (x p).2) q).1 c2 : k) *
              f (Function.update (Function.update x p (d, (x p).2)) q
                (c2, (Function.update x p (d, (x p).2) q).2))) =
          (∑ c : Sl2Gen, (sl2Coeff B d c : k) * f (Function.update x p (c, (x p).2))) +
          (∑ q : Fin r,
            if p ≠ q then
              ∑ c2 : Sl2Gen, (sl2Coeff B (x q).1 c2 : k) *
                f (Function.update (Function.update x p (d, (x p).2)) q (c2, (x q).2))
            else 0) := by
        intro d
        have hpart : ∀ q : Fin r,
            (∑ c2 : Sl2Gen,
              (sl2Coeff B (Function.update x p (d, (x p).2) q).1 c2 : k) *
                f (Function.update (Function.update x p (d, (x p).2)) q
                  (c2, (Function.update x p (d, (x p).2) q).2))) =
            (if q = p then
              ∑ c : Sl2Gen, (sl2Coeff B d c : k) * f (Function.update x p (c, (x p).2))
            else 0) +
            (if p ≠ q then
              ∑ c2 : Sl2Gen, (sl2Coeff B (x q).1 c2 : k) *
                f (Function.update (Function.update x p (d, (x p).2)) q (c2, (x q).2))
            else 0) := by
          intro q
          by_cases hqp : q = p
          · subst hqp
            rw [if_pos rfl, if_neg (not_not.mpr rfl), add_zero]
            refine Finset.sum_congr rfl fun c _ => by simp [Function.update_idem]
          · rw [if_neg hqp, if_pos (Ne.symm hqp), zero_add]
            simp [Function.update_of_ne hqp]
        simp_rw [hpart, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_eq_single p]
        · rw [if_pos rfl]
        · intro q _ hq; rw [if_neg hq]
        · intro h; exact (h (Finset.mem_univ _)).elim
      simp_rw [hinner, mul_add, Finset.sum_add_distrib]
      apply congrArg₂ (· + ·)
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun c _ => by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun d _ => by ring
      · simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs
        · refine Finset.sum_congr rfl fun c1 _ => ?_
          simp_rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c2 _ => by ring
        · simp
    simp_rw [hsplit, Finset.sum_add_distrib]
  ext x
  simp only [Pi.sub_apply, Pi.neg_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hexp]
  -- Cancel the 2-body off-diagonal sums by swapping `(p, q) ↔ (q, p)` and `(c1, c2) ↔ (c2, c1)`!
  have h2cancel :
      (∑ p : Fin r, ∑ q : Fin r,
        if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            (sl2Coeff Y (x p).1 c1 : k) * (sl2Coeff X (x q).1 c2 : k) *
              f (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) =
      (∑ p : Fin r, ∑ q : Fin r,
        if p ≠ q then
          ∑ c1 : Sl2Gen, ∑ c2 : Sl2Gen,
            (sl2Coeff X (x p).1 c1 : k) * (sl2Coeff Y (x q).1 c2 : k) *
              f (Function.update (Function.update x p (c1, (x p).2)) q (c2, (x q).2))
        else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    by_cases hpq : p ≠ q
    · rw [if_pos hpq, if_pos hpq.symm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
      rw [Function.update_comm hpq]; ring
    · rw [if_neg hpq, if_neg (fun h => hpq h.symm)]
  rw [h2cancel]
  have h1 :
      (∑ p : Fin r, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff X (x p).1 d : k) * (sl2Coeff Y d c : k)) *
          f (Function.update x p (c, (x p).2))) -
      (∑ p : Fin r, ∑ c : Sl2Gen,
        (∑ d : Sl2Gen, (sl2Coeff Y (x p).1 d : k) * (sl2Coeff X d c : k)) *
          f (Function.update x p (c, (x p).2))) =
      -∑ Z : Sl2Gen, (sl2Coeff X Y Z : k) * argActS Z f x := by
    simp only [argActS, Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [← sub_mul, ← Finset.sum_sub_distrib]
    conv_rhs => arg 2; ext Z; rw [← mul_assoc, ← neg_mul]
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
    congr 1
    -- Jacobi identity: `∑ d, (sl2 X a d * sl2 Y d c - sl2 Y a d * sl2 X d c) = -∑ Z, sl2 X Y Z *
    -- sl2 Z a c`!
    have hjac : ((∑ d : Sl2Gen, (sl2Coeff X Y d * sl2Coeff d (x p).1 c +
        sl2Coeff Y (x p).1 d * sl2Coeff d X c +
        sl2Coeff (x p).1 X d * sl2Coeff d Y c) : ℤ) : k) = 0 := by
      rw [sl2Coeff_jacobi]; simp
    have hjac' : ∑ d : Sl2Gen, ((sl2Coeff X Y d : k) * (sl2Coeff d (x p).1 c : k) +
        (sl2Coeff Y (x p).1 d : k) * (sl2Coeff d X c : k) +
        (sl2Coeff (x p).1 X d : k) * (sl2Coeff d Y c : k)) = 0 := by
      simpa [Int.cast_sum, Int.cast_add, Int.cast_mul] using hjac
    have hrewrite : ∀ d : Sl2Gen,
        (sl2Coeff X (x p).1 d : k) * (sl2Coeff Y d c : k) -
          (sl2Coeff Y (x p).1 d : k) * (sl2Coeff X d c : k) +
          (sl2Coeff X Y d : k) * (sl2Coeff d (x p).1 c : k) =
        (sl2Coeff X Y d : k) * (sl2Coeff d (x p).1 c : k) +
          (sl2Coeff Y (x p).1 d : k) * (sl2Coeff d X c : k) +
          (sl2Coeff (x p).1 X d : k) * (sl2Coeff d Y c : k) := by
      intro d
      rw [sl2Coeff_antisymm (x p).1 X d, sl2Coeff_antisymm d Y c, sl2Coeff_antisymm d X c]
      push_cast; ring
    have hsum0 : (∑ d : Sl2Gen,
        ((sl2Coeff X (x p).1 d : k) * (sl2Coeff Y d c : k) -
          (sl2Coeff Y (x p).1 d : k) * (sl2Coeff X d c : k))) +
        ∑ d : Sl2Gen, (sl2Coeff X Y d : k) * (sl2Coeff d (x p).1 c : k) = 0 := by
      rw [← Finset.sum_add_distrib]
      simpa only [hrewrite] using hjac'
    exact eq_neg_of_add_eq_zero_left hsum0
  linear_combination h1

/-- Scalar alternating predicate for `(Fin r → LoopGen) → k`. -/
def IsAltS {r : ℕ} (f : (Fin r → LoopGen) → k) : Prop :=
  (∀ (x : Fin r → LoopGen) (σ : Equiv.Perm (Fin r)), f (x ∘ ⇑σ) = signK (k := k) σ * f x) ∧
  (∀ (x : Fin r → LoopGen) (a b : Fin r), a ≠ b → x a = x b → f x = 0)

lemma argActS_isAltS {r : ℕ} (X : Sl2Gen) {f : (Fin r → LoopGen) → k} (hf : IsAltS f) :
    IsAltS (argActS X f) := by
  constructor
  · intro x σ
    simp only [argActS, Finset.mul_sum]
    conv_rhs => rw [← Equiv.sum_comp σ]
    refine Finset.sum_congr rfl fun p _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    have hupd : Function.update (x ∘ ⇑σ) p (c, (x (σ p)).2) =
        Function.update x (σ p) (c, (x (σ p)).2) ∘ ⇑σ := by
      funext u
      by_cases h : u = p
      · subst h; simp
      · simp only [Function.comp_apply, Function.update_of_ne h,
          Function.update_of_ne (fun heq => h (σ.injective heq))]
    rw [Function.comp_apply, hupd, hf.1]; ring
  · intro x a b hab hxa
    simp only [argActS]
    have hrest : ∀ p : Fin r, p ≠ a → p ≠ b →
        ∑ c : Sl2Gen, (sl2Coeff X (x p).1 c : k) * f (Function.update x p (c, (x p).2)) = 0 := by
      intro p hpa hpb
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [hf.2 _ a b hab (by rw [Function.update_of_ne hpa.symm, Function.update_of_ne hpb.symm,
        hxa]),
        mul_zero]
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
    have hb_mem : b ∈ Finset.univ.erase a := Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩
    rw [← Finset.add_sum_erase _ _ hb_mem]
    have hzero_tail : ∑ p ∈ (Finset.univ.erase a).erase b,
        ∑ c : Sl2Gen, (sl2Coeff X (x p).1 c : k) * f (Function.update x p (c, (x p).2)) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      have hpb : p ≠ b := (Finset.mem_erase.mp hp).1
      have hpa : p ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      exact hrest p hpa hpb
    rw [hzero_tail, add_zero, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun c _ => ?_
    have hswap : Function.update x b (c, (x b).2) =
        Function.update x a (c, (x a).2) ∘ ⇑(Equiv.swap a b) := by
      funext t
      simp only [Function.comp_apply]
      by_cases h1 : t = a
      · subst h1
        rw [Equiv.swap_apply_left, Function.update_of_ne hab, Function.update_of_ne hab.symm, hxa]
      · by_cases h2 : t = b
        · subst h2
          rw [Equiv.swap_apply_right, Function.update_self, Function.update_self, hxa]
        · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Function.update_of_ne h2,
            Function.update_of_ne h1]
    rw [hswap, hf.1, hxa]
    have hs : signK (k := k) (Equiv.swap a b) = -1 := by
      simp [signK, Equiv.Perm.sign_swap hab]
    rw [hs]; ring

lemma argActS_isHomog {r d : ℕ} (X : Sl2Gen) {f : (Fin r → LoopGen) → k}
    (hf : ∀ x, loopDegTuple x ≠ d → f x = 0) :
    ∀ x, loopDegTuple x ≠ d → argActS X f x = 0 := by
  intro x hx
  simp only [argActS]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun c _ => ?_
  rw [hf _ (by rw [loopDegTuple_update_fst]; exact hx), mul_zero]

/-- Scalar components `α_j` of the canonical generator `OmegaGen k r`. -/
def omegaAlpha (k : Type) [Field k] (r : ℕ) : ℕ → (Fin r → LoopGen) → k
  | 0 => fun x =>
      ∑ σ : Equiv.Perm (Fin r), if x = targetTuple r ∘ ⇑σ then signK (k := k) σ else 0
  | j + 1 => ((j + 1 : ℕ) : k)⁻¹ • argActS .e (omegaAlpha k r j)

lemma omegaAlpha_zero_target (r : ℕ) : omegaAlpha k r 0 (targetTuple r) = 1 := by
  simp only [omegaAlpha]
  rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin r))]
  · rw [if_pos (by simp)]; simp [signK]
  · intro σ _ hσ
    rw [if_neg]
    intro heq
    apply hσ
    exact Equiv.ext fun t => targetTuple_injective r (congrFun heq t).symm
  · intro h; exact (h (Finset.mem_univ _)).elim

lemma omegaAlpha_zero_isAltS (r : ℕ) : IsAltS (omegaAlpha k r 0) := by
  constructor
  · intro x τ
    simp only [omegaAlpha, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.mulRight τ)]
    refine Finset.sum_congr rfl fun σ _ => ?_
    have hiff : (x ∘ ⇑τ = targetTuple r ∘ ⇑(σ * τ)) ↔ (x = targetTuple r ∘ ⇑σ) := by
      constructor
      · intro h; funext t
        have := congrFun h (τ⁻¹ t)
        simpa [Function.comp_apply] using this
      · intro h; rw [h]; rfl
    change (if x ∘ ⇑τ = targetTuple r ∘ ⇑(σ * τ) then signK (σ * τ) else 0) = _
    by_cases h : x = targetTuple r ∘ ⇑σ
    · rw [if_pos (hiff.mpr h), if_pos h, signK_mul, mul_comm]
    · rw [if_neg (fun h' => h (hiff.mp h')), if_neg h, mul_zero]
  · intro x a b hab hxa
    simp only [omegaAlpha]
    refine Finset.sum_eq_zero fun σ _ => ?_
    rw [if_neg]
    intro heq
    have ha : x a = targetTuple r (σ a) := congrFun heq a
    have hb : x b = targetTuple r (σ b) := congrFun heq b
    have h1 : targetTuple r (σ a) = targetTuple r (σ b) := by rw [← ha, ← hb, hxa]
    exact hab (σ.injective (targetTuple_injective r h1))

lemma omegaAlpha_zero_homog (r : ℕ) (x : Fin r → LoopGen)
    (hx : loopDegTuple x ≠ r * (r + 1) / 2) : omegaAlpha k r 0 x = 0 := by
  simp only [omegaAlpha]
  refine Finset.sum_eq_zero fun σ _ => ?_
  rw [if_neg]
  intro heq
  apply hx
  rw [heq, loopDegTuple_comp_perm, loopDegTuple_targetTuple]

lemma omegaAlpha_isAltS (r j : ℕ) : IsAltS (omegaAlpha k r j) := by
  induction j with
  | zero => exact omegaAlpha_zero_isAltS r
  | succ j ih =>
    have h := argActS_isAltS .e ih
    refine ⟨fun x σ => ?_, fun x a b hab hxa => ?_⟩
    · simp only [omegaAlpha, Pi.smul_apply, smul_eq_mul, h.1]; ring
    · simp only [omegaAlpha, Pi.smul_apply, smul_eq_mul, h.2 x a b hab hxa, mul_zero]

lemma omegaAlpha_homog (r j : ℕ) :
    ∀ x, loopDegTuple x ≠ r * (r + 1) / 2 → omegaAlpha k r j x = 0 := by
  induction j with
  | zero => exact omegaAlpha_zero_homog r
  | succ j ih =>
    intro x hx
    simp only [omegaAlpha, Pi.smul_apply, smul_eq_mul, argActS_isHomog .e ih x hx, mul_zero]

lemma omegaAlpha_zero_f (r : ℕ) : argActS .f (omegaAlpha k r 0) = 0 := by
  ext x
  simp only [argActS, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p _ => Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : c = .e
  · subst hc
    have h0 : sl2Coeff .f (x p).1 .e = 0 := by cases (x p).1 <;> rfl
    simp [h0]
  · have hα0 : omegaAlpha k r 0 (Function.update x p (c, (x p).2)) = 0 := by
      simp only [omegaAlpha]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [if_neg]
      intro heq
      have hp := congrArg Prod.fst (congrFun heq p)
      simp only [Function.update_self, Function.comp_apply, targetTuple] at hp
      exact hc hp
    rw [hα0, mul_zero]

lemma omegaAlpha_zero_h (r : ℕ) :
    argActS .h (omegaAlpha k r 0) = ((2 * (r : ℤ)) : k) • omegaAlpha k r 0 := by
  ext x
  rw [argActS_h]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hx : ∃ σ : Equiv.Perm (Fin r), x = targetTuple r ∘ ⇑σ
  · rcases hx with ⟨σ, rfl⟩
    have hwt : ∑ p : Fin r, sl2Wt ((targetTuple r ∘ ⇑σ) p).1 = 2 * (r : ℤ) := by
      simp only [Function.comp_apply, targetTuple, sl2Wt, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hwt]; push_cast; rfl
  · have h0 : omegaAlpha k r 0 x = 0 := by
      simp only [omegaAlpha]
      refine Finset.sum_eq_zero fun σ _ => ?_
      rw [if_neg (fun h => hx ⟨σ, h⟩)]
    rw [h0, mul_zero, mul_zero]

lemma omegaAlpha_h [CharZero k] (r j : ℕ) :
    argActS .h (omegaAlpha k r j) =
      (((2 * (r : ℤ) - 2 * (j : ℤ)) : ℤ) : k) • omegaAlpha k r j := by
  induction j with
  | zero => simpa using omegaAlpha_zero_h r
  | succ j ih =>
    have hcomm := argActS_comm (k := k) .h .e (omegaAlpha k r j)
    rw [sum_sl2Gen] at hcomm
    have hhe : argActS .h (argActS .e (omegaAlpha k r j)) =
        argActS .e (argActS .h (omegaAlpha k r j)) - (2 : k) • argActS .e (omegaAlpha k r j) := by
      ext x
      have := congrFun hcomm x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sl2Coeff, Int.cast_ofNat, Int.cast_zero, zero_mul, add_zero] at this ⊢
      linear_combination this
    simp only [omegaAlpha, argActS_smul, hhe, ih, argActS_smul]
    ext x
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring

lemma omegaAlpha_f [CharZero k] (r j : ℕ) :
    argActS .f (omegaAlpha k r (j + 1)) =
      (((2 * (r : ℤ) - (j : ℤ)) : ℤ) : k) • omegaAlpha k r j := by
  induction j with
  | zero =>
    have hcomm := argActS_comm (k := k) .f .e (omegaAlpha k r 0)
    rw [sum_sl2Gen] at hcomm
    have hfe : argActS .f (argActS .e (omegaAlpha k r 0)) =
        argActS .e (argActS .f (omegaAlpha k r 0)) + argActS .h (omegaAlpha k r 0) := by
      ext x
      have := congrFun hcomm x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sl2Coeff, Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, zero_add, add_zero] at this ⊢
      linear_combination this
    change argActS .f (((1 : ℕ) : k)⁻¹ • argActS .e (omegaAlpha k r 0)) = _
    rw [argActS_smul, hfe, omegaAlpha_zero_f, argActS_zero, zero_add, omegaAlpha_zero_h]
    ext x
    simp only [Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  | succ j ih =>
    have hcomm := argActS_comm (k := k) .f .e (omegaAlpha k r (j + 1))
    rw [sum_sl2Gen] at hcomm
    have hfe : argActS .f (argActS .e (omegaAlpha k r (j + 1))) =
        argActS .e (argActS .f (omegaAlpha k r (j + 1))) + argActS .h (omegaAlpha k r (j + 1)) := by
      ext x
      have := congrFun hcomm x
      simp only [Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        sl2Coeff, Int.cast_neg, Int.cast_one, Int.cast_zero, zero_mul, zero_add, add_zero] at this ⊢
      linear_combination this
    have hstep_e : argActS .e (omegaAlpha k r j) =
        ((j + 1 : ℕ) : k) • omegaAlpha k r (j + 1) := by
      have hj1 : ((j + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero j)
      simp only [omegaAlpha, smul_smul, mul_inv_cancel₀ hj1, one_smul]
    change argActS .f (((j + 2 : ℕ) : k)⁻¹ • argActS .e (omegaAlpha k r (j + 1))) = _
    rw [argActS_smul, hfe, ih, argActS_smul, hstep_e, omegaAlpha_h]
    have hj2 : ((j + 2 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
    ext x
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    push_cast at hj2 ⊢
    field_simp [hj2]
    ring

lemma omegaAlpha_vanish [CharZero k] (r : ℕ) : omegaAlpha k r (2 * r + 1) = 0 := by
  ext x
  have h1 := congrFun (omegaAlpha_h (k := k) r (2 * r + 1)) x
  rw [argActS_h] at h1
  simp only [Pi.smul_apply, smul_eq_mul] at h1
  have hne : ((∑ p : Fin r, sl2Wt (x p).1 : ℤ) : k) ≠
      (((2 * (r : ℤ) - 2 * ((2 * r + 1 : ℕ) : ℤ)) : ℤ) : k) := by
    intro heq
    have hint : ∑ p : Fin r, sl2Wt (x p).1 = 2 * (r : ℤ) - 2 * ((2 * r + 1 : ℕ) : ℤ) :=
      Int.cast_injective heq
    have hge : (-2 : ℤ) * (r : ℤ) ≤ ∑ p : Fin r, sl2Wt (x p).1 := by
      calc (-2 : ℤ) * (r : ℤ) = ∑ _p : Fin r, (-2 : ℤ) := by
            simp [Finset.sum_const]; ring
        _ ≤ ∑ p : Fin r, sl2Wt (x p).1 := Finset.sum_le_sum fun p _ => sl2Wt_ge_neg_two _
    omega
  by_contra hnz
  exact hne (mul_right_cancel₀ hnz h1)

/-- Canonical cohomology generator `Ω_r ∈ Z^r_cont(u_O, V_{2r})^{sl_2}`. -/
def OmegaGen (k : Type) [Field k] (r : ℕ) : RawCochain k r (2 * r) :=
  fun x j => omegaAlpha k r j.1 x

lemma OmegaGen_isHomogDeg (r : ℕ) : IsHomogDeg (r * (r + 1) / 2) (OmegaGen k r) := by
  intro x hx
  ext j
  exact omegaAlpha_homog r j.1 x hx

lemma OmegaGen_isAlternating (r : ℕ) : IsAlternating (OmegaGen k r) := by
  refine ⟨fun x σ => ?_, fun x a b hab hxa => ?_⟩
  · ext j
    simp only [OmegaGen, Pi.smul_apply, smul_eq_mul]
    exact (omegaAlpha_isAltS r j.1).1 x σ
  · ext j
    exact (omegaAlpha_isAltS r j.1).2 x a b hab hxa

lemma OmegaGen_isContinuous (r : ℕ) : IsContinuous (OmegaGen k r) := by
  rw [← projDeg_of_isHomogDeg (OmegaGen_isHomogDeg (k := k) r)]
  exact projDeg_isContinuous _ _

lemma OmegaGen_isSl2Invariant [CharZero k] (r : ℕ) : IsSl2Invariant (OmegaGen k r) := by
  intro X x
  ext j
  have harg : argAct X (OmegaGen k r) x j = argActS X (omegaAlpha k r j.1) x := by
    simp only [argAct, argActS, OmegaGen, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [harg]
  cases X with
  | e =>
    simp only [vAct]
    by_cases hlt : j.1 + 1 < 2 * r + 1
    · rw [dif_pos hlt]
      simp only [OmegaGen, omegaAlpha, Pi.smul_apply, smul_eq_mul]
      have hj1 : ((j.1 + 1 : ℕ) : k) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
      rw [← mul_assoc, mul_inv_cancel₀ hj1, one_mul]
    · rw [dif_neg hlt]
      have hj : j.1 = 2 * r := by omega
      have hv := congrFun (omegaAlpha_vanish (k := k) r) x
      simp only [omegaAlpha, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hv
      have hne : ((2 * r + 1 : ℕ) : k)⁻¹ ≠ 0 :=
        inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
      have h0 : argActS .e (omegaAlpha k r (2 * r)) x = 0 :=
        (mul_eq_zero.mp hv).resolve_left hne
      rw [hj, h0]
  | h =>
    simp only [vAct, OmegaGen]
    have hh := congrFun (omegaAlpha_h (k := k) r j.1) x
    simpa [Pi.smul_apply, smul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] using hh.symm
  | f =>
    simp only [vAct]
    by_cases hpos : 0 < j.1
    · rw [dif_pos hpos]
      have hj : j.1 = (j.1 - 1) + 1 := by omega
      have hf := congrFun (omegaAlpha_f (k := k) r (j.1 - 1)) x
      rw [← hj] at hf
      simp only [Pi.smul_apply, smul_eq_mul] at hf
      rw [hf]
      simp only [OmegaGen]
      congr 1
      have hsub : (2 * r + 1 - j.1 : ℕ) = 2 * r - (j.1 - 1) := by omega
      rw [hsub, Nat.cast_sub (by omega)]
      push_cast; ring
    · rw [dif_neg hpos]
      have hj0 : j.1 = 0 := by omega
      rw [hj0, omegaAlpha_zero_f]; rfl

lemma OmegaGen_isInvCochain [CharZero k] (r : ℕ) : IsInvCochain (OmegaGen k r) :=
  ⟨OmegaGen_isAlternating r, OmegaGen_isContinuous r, OmegaGen_isSl2Invariant r⟩

lemma OmegaGen_target_zero (r : ℕ) : OmegaGen k r (targetTuple r) 0 = 1 :=
  omegaAlpha_zero_target r

lemma OmegaGen_isCocycle [CharZero k] (r : ℕ) : IsCocycle (OmegaGen k r) := by
  have hinv := OmegaGen_isInvCochain (k := k) r
  refine ⟨hinv, ?_⟩
  have hd_inv := ceDiffRaw_isInvCochain hinv
  have hd_homog : IsHomogDeg (r * (r + 1) / 2) (ceDiffRaw (OmegaGen k r)) := by
    have h1 := ceDiffRaw_projDeg (r * (r + 1) / 2) hinv.1
    rw [projDeg_of_isHomogDeg (OmegaGen_isHomogDeg r)] at h1
    rw [h1]
    exact projDeg_isHomogDeg _ _
  exact homog_tri_eq_zero_of_ne hd_inv.1 hd_inv.2.2 hd_homog (by omega)

lemma projDeg_tri_of_isCoboundary [CharZero k] {i : ℕ} {ω : RawCochain k i (2 * i)}
    (hω : IsCoboundary ω) : projDeg (i * (i + 1) / 2) ω = 0 := by
  cases i with
  | zero =>
    have h0 : ω = 0 := hω
    subst h0; exact projDeg_zero 0
  | succ r' =>
    rcases hω with ⟨η, hη, rfl⟩
    rw [← ceDiffRaw_projDeg _ hη.1]
    have hp_inv := projDeg_isInvCochain ((r' + 1) * (r' + 1 + 1) / 2) hη
    have hp0 : projDeg ((r' + 1) * (r' + 1 + 1) / 2) η = 0 :=
      homog_tri_eq_zero_of_ne hp_inv.1 hp_inv.2.2 (projDeg_isHomogDeg _ _) (by omega)
    rw [hp0, ceDiffRaw_zero]

lemma OmegaGen_not_isCoboundary [CharZero k] (r : ℕ) : ¬ IsCoboundary (OmegaGen k r) := by
  intro hcb
  have h0 := projDeg_tri_of_isCoboundary hcb
  rw [projDeg_of_isHomogDeg (OmegaGen_isHomogDeg r)] at h0
  have h1 : OmegaGen k r (targetTuple r) 0 = 0 := by rw [h0]; rfl
  rw [OmegaGen_target_zero] at h1
  exact one_ne_zero h1

lemma IsCocycle.zero {i n : ℕ} : IsCocycle (0 : RawCochain k i n) :=
  ⟨IsInvCochain.zero, ceDiffRaw_zero⟩

lemma IsCocycle.add {i n : ℕ} {ω₁ ω₂ : RawCochain k i n}
    (h₁ : IsCocycle ω₁) (h₂ : IsCocycle ω₂) : IsCocycle (ω₁ + ω₂) :=
  ⟨IsInvCochain.add h₁.1 h₂.1, by rw [ceDiffRaw_add, h₁.2, h₂.2, add_zero]⟩

lemma IsCocycle.smul {i n : ℕ} (c : k) {ω : RawCochain k i n} (h : IsCocycle ω) :
    IsCocycle (c • ω) :=
  ⟨IsInvCochain.smul c h.1, by rw [ceDiffRaw_smul, h.2, smul_zero]⟩

lemma IsCoboundary.zero {i n : ℕ} : IsCoboundary (0 : RawCochain k i n) := by
  cases i with
  | zero => rfl
  | succ m => exact ⟨0, IsInvCochain.zero, ceDiffRaw_zero⟩

lemma IsCoboundary.add {i n : ℕ} {ω₁ ω₂ : RawCochain k i n}
    (h₁ : IsCoboundary ω₁) (h₂ : IsCoboundary ω₂) : IsCoboundary (ω₁ + ω₂) := by
  cases i with
  | zero =>
    have h1 : ω₁ = 0 := h₁
    have h2 : ω₂ = 0 := h₂
    simp [IsCoboundary, h1, h2]
  | succ m =>
    rcases h₁ with ⟨η₁, hη₁, rfl⟩
    rcases h₂ with ⟨η₂, hη₂, rfl⟩
    exact ⟨η₁ + η₂, IsInvCochain.add hη₁ hη₂, ceDiffRaw_add η₁ η₂⟩

lemma IsCoboundary.smul {i n : ℕ} (c : k) {ω : RawCochain k i n} (h : IsCoboundary ω) :
    IsCoboundary (c • ω) := by
  cases i with
  | zero =>
    have h0 : ω = 0 := h
    simp [IsCoboundary, h0]
  | succ m =>
    rcases h with ⟨η, hη, rfl⟩
    exact ⟨c • η, IsInvCochain.smul c hη, ceDiffRaw_smul c η⟩

lemma IsCoboundary.sum {α : Type*} (s : Finset α) {i n : ℕ} (f : α → RawCochain k i n)
    (hf : ∀ a ∈ s, IsCoboundary (f a)) : IsCoboundary (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsCoboundary.zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact IsCoboundary.add (hf a (Finset.mem_insert_self _ _))
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

lemma mem_cocycleSpace_iff {i n : ℕ} (ω : RawCochain k i n) :
    ω ∈ cocycleSpace k i n ↔ IsCocycle ω := by
  let S : Submodule k (RawCochain k i n) :=
    { carrier := {ω | IsCocycle ω}
      zero_mem' := IsCocycle.zero
      add_mem' := fun h₁ h₂ => IsCocycle.add h₁ h₂
      smul_mem' := fun c _ h => IsCocycle.smul c h }
  have hEq : cocycleSpace k i n = S :=
    le_antisymm (Submodule.span_le.mpr fun _ h => h) (fun _ h => Submodule.subset_span h)
  rw [hEq]; rfl

lemma mem_coboundarySpace_iff {i n : ℕ} (ω : RawCochain k i n) :
    ω ∈ coboundarySpace k i n ↔ IsCoboundary ω := by
  let S : Submodule k (RawCochain k i n) :=
    { carrier := {ω | IsCoboundary ω}
      zero_mem' := IsCoboundary.zero
      add_mem' := fun h₁ h₂ => IsCoboundary.add h₁ h₂
      smul_mem' := fun c _ h => IsCoboundary.smul c h }
  have hEq : coboundarySpace k i n = S :=
    le_antisymm (Submodule.span_le.mpr fun _ h => h) (fun _ h => Submodule.subset_span h)
  rw [hEq]; rfl

lemma projDeg_isCocycle [CharZero k] {i n : ℕ} (d : ℕ) {ω : RawCochain k i n}
    (hω : IsCocycle ω) : IsCocycle (projDeg d ω) :=
  ⟨projDeg_isInvCochain d hω.1, by rw [ceDiffRaw_projDeg d hω.1.1, hω.2, projDeg_zero]⟩

lemma isCoboundary_of_ne_two_mul [CharZero k] {i n : ℕ} {ω : RawCochain k i n}
    (hω : IsCocycle ω) (hne : n ≠ 2 * i) : IsCoboundary ω := by
  rcases hω.1.2.1 with ⟨N, hN⟩
  rw [sum_projDeg_eq hN]
  refine IsCoboundary.sum _ _ fun d _ => ?_
  by_cases h8 : 8 * d = n * (n + 2)
  · obtain ⟨r, rfl, rfl⟩ := eight_mul_eq_mul_add_two h8
    have hir : i ≠ r := fun h => hne (by omega)
    have h0 : projDeg (r * (r + 1) / 2) ω = 0 :=
      homog_tri_eq_zero_of_ne (projDeg_isAlternating _ hω.1.1)
        (projDeg_isSl2Invariant _ hω.1.2.2) (projDeg_isHomogDeg _ _) hir
    rw [h0]; exact IsCoboundary.zero
  · exact isCoboundary_of_homog_ne (projDeg_isCocycle d hω) (projDeg_isHomogDeg d ω) h8

lemma isCoboundary_sub_projDeg_tri [CharZero k] {i : ℕ} {ω : RawCochain k i (2 * i)}
    (hω : IsCocycle ω) : IsCoboundary (ω - projDeg (i * (i + 1) / 2) ω) := by
  rcases hω.1.2.1 with ⟨N, hN⟩
  set d0 : ℕ := i * (i + 1) / 2
  have hsum : ω - projDeg d0 ω =
      ∑ d ∈ Finset.range (i * (N + 1) + 1), if d = d0 then 0 else projDeg d ω := by
    ext x j
    have hfull := congrFun (congrFun (sum_projDeg_eq hN) x) j
    simp only [Pi.sub_apply, Finset.sum_apply] at hfull ⊢
    by_cases hmem : d0 ∈ Finset.range (i * (N + 1) + 1)
    · rw [hfull, ← Finset.add_sum_erase _ _ hmem]
      rw [← Finset.add_sum_erase _ _ hmem, if_pos rfl, Pi.zero_apply, Pi.zero_apply, zero_add]
      have hrest : ∑ d ∈ (Finset.range (i * (N + 1) + 1)).erase d0,
          (if d = d0 then (0 : RawCochain k i (2 * i)) else projDeg d ω) x j =
          ∑ d ∈ (Finset.range (i * (N + 1) + 1)).erase d0, projDeg d ω x j :=
        Finset.sum_congr rfl fun d hd => by rw [if_neg (Finset.mem_erase.mp hd).1]
      rw [hrest]; ring
    · have hproj0 : projDeg d0 ω x j = 0 := by
        simp only [projDeg]
        split_ifs with hx
        · have hlt : ∃ p : Fin i, N ≤ (x p).2 := by
            by_contra hall
            push Not at hall
            have hbound : loopDegTuple x < i * (N + 1) + 1 := by
              have hle : loopDegTuple x ≤ ∑ _p : Fin i, (N + 1) :=
                Finset.sum_le_sum fun p _ => by have := hall p; omega
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hle
              omega
            exact hmem (Finset.mem_range.mpr (hx ▸ hbound))
          rw [hN x hlt]; rfl
        · rfl
      rw [hfull, hproj0, sub_zero]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hne : d ≠ d0 := fun h => hmem (h ▸ hd)
      rw [if_neg hne]
  rw [hsum]
  refine IsCoboundary.sum _ _ fun d _ => ?_
  split_ifs with hd
  · exact IsCoboundary.zero
  · apply isCoboundary_of_homog_ne (projDeg_isCocycle d hω) (projDeg_isHomogDeg d ω)
    intro h8
    obtain ⟨r, hr1, hr2⟩ := eight_mul_eq_mul_add_two h8
    have hir : r = i := by omega
    subst hir
    exact hd hr2

/-- Linear functional `GrCohom k i (2 * i) →ₗ[k] k` sending `[ω] ↦ (projDeg d0 ω)(targetTuple i)
0`. -/
noncomputable def grCohomEval [CharZero k] (i : ℕ) : GrCohom k i (2 * i) →ₗ[k] k :=
  Submodule.liftQ
    ((coboundarySpace k i (2 * i)).comap (cocycleSpace k i (2 * i)).subtype)
    { toFun := fun ω => projDeg (i * (i + 1) / 2) ω.1 (targetTuple i) 0
      map_add' := fun ω₁ ω₂ => by simp [projDeg_add]
      map_smul' := fun c ω => by simp [projDeg_smul] }
    (by
      intro ω hω
      simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_coboundarySpace_iff] at hω
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk]
      rw [projDeg_tri_of_isCoboundary hω]; rfl)

lemma grCohomEval_cohomClass [CharZero k] (i : ℕ) (ω : RawCochain k i (2 * i)) (hω : IsCocycle ω) :
    grCohomEval (k := k) i (cohomClass ω hω) = projDeg (i * (i + 1) / 2) ω (targetTuple i) 0 := rfl

/-- Explicit linear equivalence `GrCohom k i (2 * i) ≃ₗ[k] k` for Borel–Weil–Bott. -/
noncomputable def grCohomEquiv [CharZero k] (i : ℕ) : GrCohom k i (2 * i) ≃ₗ[k] k :=
  LinearEquiv.ofBijective (grCohomEval (k := k) i)
    ⟨by
      rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
      intro q hq
      refine Submodule.Quotient.induction_on _ q (fun ω hω_ker => ?_) hq
      have hω_coc : IsCocycle ω.1 := (mem_cocycleSpace_iff ω.1).mp ω.2
      have hval : projDeg (i * (i + 1) / 2) ω.1 (targetTuple i) 0 = 0 := hω_ker
      have hp0 : projDeg (i * (i + 1) / 2) ω.1 = 0 :=
        homog_tri_eq_zero_of_target_zero (projDeg_isAlternating _ hω_coc.1.1)
          (projDeg_isSl2Invariant _ hω_coc.1.2.2) (projDeg_isHomogDeg _ _) hval
      have hcb : IsCoboundary ω.1 := by
        have := isCoboundary_sub_projDeg_tri hω_coc
        rwa [hp0, sub_zero] at this
      rw [Submodule.Quotient.mk_eq_zero]
      exact (mem_coboundarySpace_iff ω.1).mpr hcb,
     by
      intro c
      refine ⟨c • cohomClass (OmegaGen k i) (OmegaGen_isCocycle i), ?_⟩
      rw [map_smul, grCohomEval_cohomClass, projDeg_of_isHomogDeg (OmegaGen_isHomogDeg i),
        OmegaGen_target_zero, smul_eq_mul, mul_one]⟩

/-- Borel–Weil–Bott theorem for `Gr_{SL_2}`: `dim_k H^i(Gr_G, E_n) = 1` if `n = 2i` else `0`. -/
lemma finrank_grCohom [CharZero k] (i n : ℕ) :
    Module.finrank k (GrCohom k i n) = if n = 2 * i then 1 else 0 := by
  split_ifs with h
  · subst h
    rw [(grCohomEquiv (k := k) i).finrank_eq, Module.finrank_self]
  · have hsub : Subsingleton (GrCohom k i n) := by
      refine ⟨fun a b => ?_⟩
      have h0 : ∀ q : GrCohom k i n, q = 0 := fun q =>
        Submodule.Quotient.induction_on _ q fun ω => by
          rw [Submodule.Quotient.mk_eq_zero]
          exact (mem_coboundarySpace_iff ω.1).mpr
            (isCoboundary_of_ne_two_mul ((mem_cocycleSpace_iff ω.1).mp ω.2) h)
      rw [h0 a, h0 b]
    exact Module.finrank_zero_of_subsingleton

/-- Helper: for a fixed cocycle `ω`, left cup multiplication descends to `GrCohom k j n`. -/
noncomputable def cupCohomLeft [CharZero k] (i j m n : ℕ) (ω : cocycleSpace k i m) :
    GrCohom k j n →ₗ[k] GrCohom k (i + j) (m + n) :=
  Submodule.liftQ
    ((coboundarySpace k j n).comap (cocycleSpace k j n).subtype)
    { toFun := fun η =>
        cohomClass (cupRaw ω.1 η.1)
          (cupRaw_isCocycle ((mem_cocycleSpace_iff ω.1).mp ω.2)
            ((mem_cocycleSpace_iff η.1).mp η.2))
      map_add' := fun η₁ η₂ => by
        simp only [cohomClass, ← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact cupRaw_add_right ω.1 η₁.1 η₂.1
      map_smul' := fun c η => by
        simp only [cohomClass, RingHom.id_apply, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact cupRaw_smul_right c ω.1 η.1 }
    (by
      intro η hη
      simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_coboundarySpace_iff] at hη
      simp only [LinearMap.mem_ker, LinearMap.coe_mk, AddHom.coe_mk, cohomClass,
        Submodule.Quotient.mk_eq_zero, Submodule.mem_comap, Submodule.subtype_apply,
        mem_coboundarySpace_iff]
      exact cupRaw_isCoboundary_right ((mem_cocycleSpace_iff ω.1).mp ω.2) hη)

lemma cupCohomLeft_mk [CharZero k] {i j m n : ℕ} (ω : cocycleSpace k i m)
    (η : cocycleSpace k j n) :
    cupCohomLeft i j m n ω (Submodule.Quotient.mk η) =
      cohomClass (cupRaw ω.1 η.1)
        (cupRaw_isCocycle ((mem_cocycleSpace_iff ω.1).mp ω.2)
          ((mem_cocycleSpace_iff η.1).mp η.2)) := rfl

/-- Induced cup product `μ : H^i(Gr_G, E_m) →ₗ H^j(Gr_G, E_n) →ₗ H^{i+j}(Gr_G, E_{m+n})`. -/
noncomputable def cupCohom [CharZero k] (i j m n : ℕ) :
    GrCohom k i m →ₗ[k] GrCohom k j n →ₗ[k] GrCohom k (i + j) (m + n) :=
  Submodule.liftQ
    ((coboundarySpace k i m).comap (cocycleSpace k i m).subtype)
    { toFun := fun ω => cupCohomLeft i j m n ω
      map_add' := fun ω₁ ω₂ => by
        apply LinearMap.ext; intro q
        refine Submodule.Quotient.induction_on _ q fun η => ?_
        rw [LinearMap.add_apply, cupCohomLeft_mk, cupCohomLeft_mk, cupCohomLeft_mk]
        simp only [cohomClass, ← Submodule.Quotient.mk_add]
        congr 1; apply Subtype.ext; exact cupRaw_add_left ω₁.1 ω₂.1 η.1
      map_smul' := fun c ω => by
        apply LinearMap.ext; intro q
        refine Submodule.Quotient.induction_on _ q fun η => ?_
        rw [LinearMap.smul_apply, RingHom.id_apply, cupCohomLeft_mk, cupCohomLeft_mk]
        simp only [cohomClass, ← Submodule.Quotient.mk_smul]
        congr 1; apply Subtype.ext; exact cupRaw_smul_left c ω.1 η.1 }
    (by
      intro ω hω
      simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_coboundarySpace_iff] at hω
      rw [LinearMap.mem_ker]
      apply LinearMap.ext; intro q
      refine Submodule.Quotient.induction_on _ q fun η => ?_
      change cupCohomLeft i j m n ω (Submodule.Quotient.mk η) = 0
      rw [cupCohomLeft_mk, cohomClass, Submodule.Quotient.mk_eq_zero]
      exact (mem_coboundarySpace_iff _).mpr
        (cupRaw_isCoboundary_left hω ((mem_cocycleSpace_iff η.1).mp η.2)))

lemma cupCohom_cohomClass [CharZero k] {i j m n : ℕ}
    (ω : RawCochain k i m) (hω : IsCocycle ω) (η : RawCochain k j n) (hη : IsCocycle η) :
    cupCohom (k := k) i j m n (cohomClass ω hω) (cohomClass η hη) =
      cohomClass (cupRaw ω η) (cupRaw_isCocycle hω hη) := rfl

/-- Affirmative answer to MO 392495: for all `m > 0` and `n > 0`, the cup product
`μ : H^i(Gr_G, E_m) ⊗ H^j(Gr_G, E_n) → H^{i+j}(Gr_G, E_{m+n})` is identically zero. -/
lemma cupCohom_eq_zero_of_pos [CharZero k] {i j m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    cupCohom (k := k) i j m n = 0 := by
  apply LinearMap.ext; intro q₁
  apply LinearMap.ext; intro q₂
  simp only [LinearMap.zero_apply]
  refine Submodule.Quotient.induction_on _ q₁ fun ω => ?_
  refine Submodule.Quotient.induction_on _ q₂ fun η => ?_
  have hω : IsCocycle ω.1 := (mem_cocycleSpace_iff ω.1).mp ω.2
  have hη : IsCocycle η.1 := (mem_cocycleSpace_iff η.1).mp η.2
  by_cases hmi : m = 2 * i
  · by_cases hnj : n = 2 * j
    · subst hmi; subst hnj
      have hi : 0 < i := by omega
      have hj : 0 < j := by omega
      set d1 : ℕ := i * (i + 1) / 2
      set d2 : ℕ := j * (j + 1) / 2
      have hq1 : (Submodule.Quotient.mk ω : GrCohom k i (2 * i)) =
          cohomClass (projDeg d1 ω.1) (projDeg_isCocycle d1 hω) := by
        rw [cohomClass, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_eq_zero]
        simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          mem_coboundarySpace_iff]
        have := isCoboundary_sub_projDeg_tri hω
        have hneg : projDeg d1 ω.1 - ω.1 = (-1 : k) • (ω.1 - projDeg d1 ω.1) := by
          ext x t; simp [Pi.sub_apply, Pi.smul_apply]
        rw [hneg]; exact IsCoboundary.smul (-1) this
      have hq2 : (Submodule.Quotient.mk η : GrCohom k j (2 * j)) =
          cohomClass (projDeg d2 η.1) (projDeg_isCocycle d2 hη) := by
        rw [cohomClass, eq_comm, ← sub_eq_zero, ← Submodule.Quotient.mk_sub,
          Submodule.Quotient.mk_eq_zero]
        simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.coe_sub,
          mem_coboundarySpace_iff]
        have := isCoboundary_sub_projDeg_tri hη
        have hneg : projDeg d2 η.1 - η.1 = (-1 : k) • (η.1 - projDeg d2 η.1) := by
          ext x t; simp [Pi.sub_apply, Pi.smul_apply]
        rw [hneg]; exact IsCoboundary.smul (-1) this
      rw [hq1, hq2, cupCohom_cohomClass, cohomClass, Submodule.Quotient.mk_eq_zero]
      simp only [Submodule.mem_comap, Submodule.subtype_apply, mem_coboundarySpace_iff]
      have hhom := cupRaw_isHomogDeg (projDeg_isHomogDeg d1 ω.1) (projDeg_isHomogDeg d2 η.1)
      have hne : 8 * (d1 + d2) ≠ (2 * i + 2 * j) * (2 * i + 2 * j + 2) := by
        have hd1 : 2 * d1 = i * (i + 1) := two_mul_tri_div i
        have hd2 : 2 * d2 = j * (j + 1) := two_mul_tri_div j
        have h1 : 8 * (d1 + d2) = 4 * (i * (i + 1)) + 4 * (j * (j + 1)) := by omega
        have h2 : (2 * i + 2 * j) * (2 * i + 2 * j + 2) =
            4 * (i * (i + 1)) + 4 * (j * (j + 1)) + 8 * (i * j) := by ring
        have hij : 0 < i * j := Nat.mul_pos hi hj
        omega
      exact isCoboundary_of_homog_ne
        (cupRaw_isCocycle (projDeg_isCocycle d1 hω) (projDeg_isCocycle d2 hη)) hhom hne
    · have hcb : IsCoboundary η.1 := isCoboundary_of_ne_two_mul hη hnj
      change cupCohom (k := k) i j m n (cohomClass ω.1 hω) (cohomClass η.1 hη) = 0
      rw [cupCohom_cohomClass, cohomClass, Submodule.Quotient.mk_eq_zero]
      exact (mem_coboundarySpace_iff _).mpr (cupRaw_isCoboundary_right hω hcb)
  · have hcb : IsCoboundary ω.1 := isCoboundary_of_ne_two_mul hω hmi
    change cupCohom (k := k) i j m n (cohomClass ω.1 hω) (cohomClass η.1 hη) = 0
    rw [cupCohom_cohomClass, cohomClass, Submodule.Quotient.mk_eq_zero]
    exact (mem_coboundarySpace_iff _).mpr (cupRaw_isCoboundary_left hcb hη)

lemma isCoboundary_cast {i₁ i₂ n₁ n₂ : ℕ} (hi : i₁ = i₂) (hn : n₁ = n₂)
    {ω : RawCochain k i₁ n₁} (h : IsCoboundary ω) :
    IsCoboundary (fun (x : Fin i₂ → LoopGen) (c : Fin (n₂ + 1)) =>
      ω (x ∘ Fin.cast hi) (Fin.cast (congrArg (· + 1) hn.symm) c)) := by
  subst hi; subst hn; exact h

/-- Non-vacuity contrast on the `m = 0` or `n = 0` boundary. -/
lemma cupCohom_ne_zero_boundary [CharZero k] {i j m n : ℕ}
    (h : (m = 0 ∧ i = 0 ∧ n = 2 * j) ∨ (n = 0 ∧ j = 0 ∧ m = 2 * i)) :
    cupCohom (k := k) i j m n ≠ 0 := by
  have hΩ0 : OmegaGen k 0 Fin.elim0 = fun _ => 1 := by
    ext t
    have ht : t = 0 := Fin.ext (by omega)
    rw [ht]
    have htar : Fin.elim0 = targetTuple 0 := funext fun a => Fin.elim0 a
    rw [htar, OmegaGen_target_zero]
  rcases h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · intro h0
    have hval : cupCohom (k := k) 0 j 0 (2 * j)
        (cohomClass (OmegaGen k 0) (OmegaGen_isCocycle 0))
        (cohomClass (OmegaGen k j) (OmegaGen_isCocycle j)) = 0 := by
      rw [h0]; rfl
    rw [cupCohom_cohomClass, cohomClass, Submodule.Quotient.mk_eq_zero] at hval
    have hcb : IsCoboundary (cupRaw (OmegaGen k 0) (OmegaGen k j)) :=
      (mem_coboundarySpace_iff _).mp hval
    have hcb' := isCoboundary_cast (Nat.zero_add j) (Nat.zero_add (2 * j)) hcb
    have heq : (fun (x : Fin j → LoopGen) (c : Fin (2 * j + 1)) =>
        cupRaw (OmegaGen k 0) (OmegaGen k j) (x ∘ Fin.cast (Nat.zero_add j))
          (Fin.cast (congrArg (· + 1) (Nat.zero_add (2 * j)).symm) c)) = OmegaGen k j := by
      ext x c
      rw [cupRaw_zero_left, hΩ0, symProd_one_left]
      have hx : (fun b : Fin j => (x ∘ Fin.cast (Nat.zero_add j)) (Fin.natAdd 0 b)) = x := by
        funext b; exact congrArg x (Fin.ext (by simp))
      rw [hx]
      exact congrArg (OmegaGen k j x) (Fin.ext (by simp))
    rw [heq] at hcb'
    exact OmegaGen_not_isCoboundary j hcb'
  · intro h0
    have hval : cupCohom (k := k) i 0 (2 * i) 0
        (cohomClass (OmegaGen k i) (OmegaGen_isCocycle i))
        (cohomClass (OmegaGen k 0) (OmegaGen_isCocycle 0)) = 0 := by
      rw [h0]; rfl
    rw [cupCohom_cohomClass, cohomClass, Submodule.Quotient.mk_eq_zero] at hval
    have hcb : IsCoboundary (cupRaw (OmegaGen k i) (OmegaGen k 0)) :=
      (mem_coboundarySpace_iff _).mp hval
    have heq : cupRaw (OmegaGen k i) (OmegaGen k 0) = OmegaGen k i := by
      ext x c
      rw [cupRaw_zero_right, hΩ0, symProd_one_right]
      have hx : (fun a : Fin i => x (Fin.castAdd 0 a)) = x := by
        funext a; exact congrArg x (Fin.ext (by simp))
      rw [hx]
    rw [heq] at hcb
    exact OmegaGen_not_isCoboundary i hcb

theorem main_proved :
    ∀ (k : Type) [Field k] [CharZero k],
      (∀ n : ℕ, Module.finrank k (V k n) = n + 1 ∧ IsSimpleSl2 k n) ∧
      (∀ (i n : ℕ) (ω : RawCochain k i n), IsInvCochain ω → ceDiffRaw (ceDiffRaw ω) = 0) ∧
      (∀ i n : ℕ, Module.finrank k (GrCohom k i n) = if n = 2 * i then 1 else 0) ∧
      (∀ i j m n : ℕ,
        ∃ μ : GrCohom k i m →ₗ[k] GrCohom k j n →ₗ[k] GrCohom k (i + j) (m + n),
          (∀ (ω : RawCochain k i m) (hω : IsCocycle ω)
             (η : RawCochain k j n) (hη : IsCocycle η),
            ∃ hcup : IsCocycle (cupRaw ω η),
              μ (cohomClass ω hω) (cohomClass η hη) = cohomClass (cupRaw ω η) hcup) ∧
          (0 < m → 0 < n → μ = 0) ∧
          (((m = 0 ∧ i = 0 ∧ n = 2 * j) ∨ (n = 0 ∧ j = 0 ∧ m = 2 * i)) → μ ≠ 0)) := by
  intro k _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n
    exact ⟨by simp [V], isSimpleSl2 n⟩
  · intro i n ω hω
    exact ceDiffRaw_ceDiffRaw ω hω.1
  · intro i n
    exact finrank_grCohom i n
  · intro i j m n
    refine ⟨cupCohom i j m n, ?_, cupCohom_eq_zero_of_pos, cupCohom_ne_zero_boundary⟩
    intro ω hω η hη
    exact ⟨cupRaw_isCocycle hω hη, cupCohom_cohomClass ω hω η hη⟩

end Cohomology

end OMA.P_mo_392495

theorem OMA.solution : type_of% @OMA.S_mo_392495.main :=
  OMA.P_mo_392495.main_proved
