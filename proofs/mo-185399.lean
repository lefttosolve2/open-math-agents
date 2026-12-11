import OMAStatements.S_mo_185399
import Mathlib

-- Problem: mo-185399
-- Upstream: https://mathoverflow.net/questions/185399
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_185399
open OMA.S_mo_185399
open Finset
variable {R : Type*} [CommRing R] {r : ℕ}

theorem diag_recover (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) (a : Fin (r + 1)) :
    diagWeight (fun i => corootDual i X) a = X a a := by
  let H (n : ℕ) : R := ∑ t : Fin (r + 1), if t.val < n then X t t else 0
  have hh (i : Fin r) : corootDual i X = H (i.val + 1) := by
    unfold corootDual H
    apply sum_congr rfl
    intro t _
    have ht : (t.val ≤ i.val) ↔ t.val < i.val + 1 := by omega
    simp only [ht]
  have hz : H 0 = 0 := by simp [H]
  have hr : H (r+1) = 0 := by
    simp only [H, Fin.isLt, if_true]
    exact hX
  have hstep : H (a.val + 1) - H a.val = X a a := by
    unfold H
    rw [← sum_sub_distrib]
    rw [sum_eq_single a]
    · simp
    · intro b _ hb
      have hv : b.val ≠ a.val := fun e => hb (Fin.ext e)
      by_cases h : b.val < a.val
      · have h' : b.val < a.val + 1 := by omega
        simp [h,h']
      · have h' : ¬ b.val < a.val + 1 := by omega
        simp [h,h']
    · simp
  rw [diagWeight]
  have h1 : (if ha : a.val < r then corootDual ⟨a.val, ha⟩ X else 0) = H (a.val + 1) := by
    split
    · exact hh _
    · rename_i ha
      have : a.val + 1 = r + 1 := by omega
      rw [this, hr]
  have h2 : (if ha : 0 < a.val then corootDual ⟨a.val-1, by omega⟩ X else 0) = H a.val := by
    split
    · rename_i ha
      rw [hh]
      congr 1
      change a.val - 1 + 1 = a.val
      omega
    · rename_i ha
      have : a.val = 0 := by omega
      rw [this,hz]
  rw [h1,h2,hstep]

theorem coord_recover (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    X = coordMatrix (fun i => corootDual i X) (fun a b => rootDual a b X) := by
  ext a b
  by_cases hab : a = b
  · subst b
    simp [coordMatrix, diag_recover X hX]
  · simp [coordMatrix, rootDual, hab]

theorem sum_diag_basis (h : Fin r → R) (a : Fin (r+1)) :
    (∑ i : Fin r, h i * simpleCoroot i a a) = diagWeight h a := by
  simp only [simpleCoroot, rootVec, Matrix.sub_apply, Matrix.single_apply, and_self, mul_sub,
    mul_ite, mul_one, mul_zero, sum_sub_distrib]
  unfold diagWeight
  congr 1
  · split
    · rename_i ha
      rw [sum_eq_single ⟨a.val, ha⟩]
      · simp
      · intro i _ hi
        have : i.castSucc ≠ a := fun e => hi (Fin.ext (congrArg (fun t : Fin (r+1) => t.val) e))
        simp [this]
      · simp
    · rename_i ha
      apply sum_eq_zero
      intro i _
      have : i.castSucc ≠ a := by
        intro e
        have he := congrArg Fin.val e
        simp at he
        omega
      simp [this]
  · split
    · rename_i ha
      rw [sum_eq_single ⟨a.val-1, by omega⟩]
      · simp [Fin.ext_iff]
        omega
      · intro i _ hi
        have : i.succ ≠ a := by
          intro e
          apply hi
          apply Fin.ext
          have he := congrArg Fin.val e
          simp at he ⊢
          omega
        simp [this]
      · simp
    · rename_i ha
      apply sum_eq_zero
      intro i _
      have : i.succ ≠ a := by
        intro e
        have he := congrArg Fin.val e
        simp at he
        omega
      simp [this]

theorem coroot_off (i : Fin r) (a b : Fin (r+1)) (hab : a ≠ b) :
    simpleCoroot (R := R) i a b = 0 := by
  simp only [simpleCoroot, rootVec, Matrix.sub_apply, Matrix.single_apply]
  have h (c : Fin (r+1)) : ¬ (c = a ∧ c = b) := by
    rintro ⟨ha,hb⟩
    exact hab (ha.symm.trans hb)
  simp [h]

theorem root_sum (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (a b : Fin (r+1)) :
    (∑ c : Fin (r+1), ∑ d : Fin (r+1),
      (if c ≠ d then rootDual c d X • rootVec c d else 0) a b) =
    if a ≠ b then X a b else 0 := by
  rw [sum_eq_single a]
  · rw [sum_eq_single b]
    · by_cases hab : a ≠ b <;> simp [hab, rootDual, rootVec]
    · intro d _ hd
      by_cases had : a ≠ d <;> simp [had, rootDual, rootVec, hd]
    · simp
  · intro c _ hc
    apply sum_eq_zero
    intro d _
    by_cases hcd : c ≠ d <;> simp [hcd, rootDual, rootVec, hc]
  · simp

theorem expansion (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    X = (∑ i : Fin r, corootDual i X • simpleCoroot i) +
        ∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
          if a ≠ b then rootDual a b X • rootVec a b else 0 := by
  ext a b
  simp only [Matrix.add_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [root_sum]
  by_cases hab : a = b
  · subst b
    rw [sum_diag_basis, diag_recover X hX]
    simp
  · simp [hab, coroot_off _ _ _ hab]
  
theorem coroot_pair (i j : Fin r) :
    corootDual i (simpleCoroot (R := R) j) = if i = j then 1 else 0 := by

  simp only [corootDual, simpleCoroot, rootVec, Matrix.sub_apply, Matrix.single_apply, and_self]
  have h (a : Fin (r+1)) : (∑ t : Fin (r+1), if t.val ≤ i.val then
    (if a = t then (1 : R) else 0) else 0) = if a.val ≤ i.val then 1 else 0 := by
    rw [sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  simp_rw [show ∀ t : Fin (r+1), (if t.val ≤ i.val then
      (if j.castSucc = t then (1 : R) else 0) - (if j.succ = t then 1 else 0) else 0) =
      (if t.val ≤ i.val then (if j.castSucc = t then 1 else 0) else 0) -
      (if t.val ≤ i.val then (if j.succ = t then 1 else 0) else 0) from
        fun t => by split <;> simp]
  rw [sum_sub_distrib, h, h]
  simp only [Fin.val_castSucc, Fin.val_succ]
  by_cases hij : i = j
  · subst j
    simp
  · have hv : i.val ≠ j.val := fun e => hij (Fin.ext e)
    by_cases hle : j.val ≤ i.val
    · have hle' : j.val + 1 ≤ i.val := by omega
      simp [hij, hle, hle']
    · have hle' : ¬ j.val + 1 ≤ i.val := by omega
      simp [hij, hle, hle']

theorem cartan_gram (i j : Fin r) :
    (∑ a : Fin (r+1), simpleCoroot (R := R) i a a * simpleCoroot j a a) =
      cartanEntry i j := by
  simp only [simpleCoroot, rootVec, Matrix.sub_apply, Matrix.single_apply, and_self, sub_mul,
    ite_mul, one_mul, zero_mul, sum_sub_distrib, Finset.sum_ite_eq, mem_univ, if_true]
  unfold cartanEntry
  have hcc : (j.castSucc = i.castSucc) ↔ i = j := by simp [eq_comm]
  have hss : (j.succ = i.succ) ↔ i = j := by simp [eq_comm]
  have hcs : (j.castSucc = i.succ) ↔ i.val + 1 = j.val := by
    simp [Fin.ext_iff, eq_comm]
  have hsc : (j.succ = i.castSucc) ↔ j.val + 1 = i.val := by
    simp [Fin.ext_iff]
  simp only [hcc,hss,hcs,hsc]
  by_cases hij : i = j
  · subst j
    simp
    ring
  · by_cases h1 : i.val + 1 = j.val <;> by_cases h2 : j.val + 1 = i.val
    · omega
    · simp [hij,h1,h2]
    · simp [hij,h1,h2]
    · simp [hij,h1,h2]

theorem diag_square (h : Fin r → R) :
    (∑ a : Fin (r+1), diagWeight h a ^ 2) =
      ∑ i : Fin r, ∑ j : Fin r, cartanEntry i j * h i * h j := by
  simp_rw [← sum_diag_basis h, pow_two, sum_mul, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  calc
    _ = (∑ a : Fin (r+1), simpleCoroot (R := R) i a a * simpleCoroot j a a) * h i * h j := by
      simp only [sum_mul]
      apply sum_congr rfl
      intro a _
      ring
    _ = _ := by rw [cartan_gram]

theorem quadratic (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    Matrix.trace (X ^ 2) =
      (∑ i : Fin r, ∑ j : Fin r, cartanEntry (R := R) i j * corootDual i X * corootDual j X) +
      ∑ a : Fin (r+1), ∑ b : Fin (r+1), if a ≠ b then X a b * X b a else 0 := by
  rw [← diag_square]
  simp_rw [diag_recover X hX, pow_two]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro a _
  have ha : (∑ b : Fin (r+1), if b = a then X a b * X b a else 0) = X a a * X a a := by simp
  rw [← ha]
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro b _
  by_cases hab : a = b <;> simp [hab, eq_comm]

section Walk
variable {α : Type*} [Fintype α] [DecidableEq α]

def pathWeight (X : Matrix α α R) {k : ℕ} (w : Fin (k+1) → α) (b : α) : R :=
  (∏ t : Fin k, X (w t.castSucc) (w t.succ)) * X (w (Fin.last k)) b

omit [DecidableEq α] in
theorem sum_cons (k : ℕ) (f : (Fin (k+1) → α) → R) :
    ∑ w, f w = ∑ a : α, ∑ w : Fin k → α, f (Fin.cons a w) := by
  calc
    _ = ∑ p : α × (Fin k → α), f (Fin.cons p.1 p.2) :=
      ((Fin.consEquiv (fun _ : Fin (k+1) => α)).sum_comp f).symm
    _ = _ := Fintype.sum_prod_type _

omit [DecidableEq α] [Fintype α] in
theorem path_step (X : Matrix α α R) (k : ℕ) (a c b : α) (w : Fin k → α) :
    pathWeight X (Fin.cons a (Fin.cons c w)) b =
      X a c * pathWeight X (Fin.cons c w) b := by
  simp [pathWeight, Fin.prod_univ_succ, ← Fin.succ_last, mul_assoc]

theorem pow_path (X : Matrix α α R) (k : ℕ) (a b : α) :
    (X ^ (k+1)) a b = ∑ w : Fin k → α, pathWeight X (Fin.cons a w) b := by
  induction k generalizing a b with
  | zero => simp [pathWeight]
  | succ k ih =>
    rw [pow_succ', Matrix.mul_apply, sum_cons]
    apply sum_congr rfl
    intro c _
    rw [ih, mul_sum]
    apply sum_congr rfl
    intro w _
    exact (path_step X k a c b w).symm

omit [Fintype α] [DecidableEq α] in
theorem path_cycle (X : Matrix α α R) (k : ℕ) (w : Fin (k+1) → α) :
    pathWeight X w (w 0) =
      ∏ t : Fin (k+1), X (w t) (w ⟨(t.val+1) % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  rw [Fin.prod_univ_castSucc]
  unfold pathWeight
  congr 1
  · apply prod_congr rfl
    intro t _
    congr 2
    apply Fin.ext
    exact (Nat.mod_eq_of_lt (by omega)).symm
  · simp

theorem trace_walk (X : Matrix α α R) (k : ℕ) :
    Matrix.trace (X ^ (k+1)) =
      ∑ w : Fin (k+1) → α, ∏ t : Fin (k+1),
        X (w t) (w ⟨(t.val+1) % (k+1), Nat.mod_lt _ (Nat.succ_pos k)⟩) := by
  simp only [Matrix.trace, Matrix.diag, pow_path]
  rw [sum_cons]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro w _
  simpa only [Fin.cons_zero] using path_cycle X k (Fin.cons a w)

end Walk

theorem trace_conj {α : Type*} [Fintype α] [DecidableEq α]
    (A B X : Matrix α α R) (hAB : A * B = 1) (hBA : B * A = 1) (k : ℕ) :
    Matrix.trace ((A * X * B) ^ k) = Matrix.trace (X ^ k) := by
  have hpow : (A * X * B) ^ k = A * X ^ k * B := by
    induction k with
    | zero => simp [hAB]
    | succ k ih =>
      rw [pow_succ, ih, pow_succ]
      calc
        _ = A * X ^ k * (B * A) * X * B := by noncomm_ring
        _ = _ := by rw [hBA, mul_one, mul_assoc A]
  rw [hpow, Matrix.trace_mul_comm (A * X ^ k) B, ← mul_assoc, hBA, one_mul]

theorem trace_ad {α : Type*} [Fintype α] [DecidableEq α]
    (X Y : Matrix α α R) (k : ℕ) :
      Matrix.trace (∑ j : Fin (k + 1),
        X ^ j.val * (Y * X - X * Y) * X ^ (k - j.val)) = 0 := by
  rw [Matrix.trace_sum]
  apply sum_eq_zero
  intro j _
  rw [mul_sub, sub_mul, Matrix.trace_sub]
  have hk : j.val ≤ k := by omega
  have hp : k - j.val + j.val = k := by omega
  have h1 : Matrix.trace (X ^ j.val * (Y * X) * X ^ (k - j.val)) =
      Matrix.trace (Y * X ^ (k+1)) := by
    rw [Matrix.trace_mul_cycle, ← pow_add, hp, Matrix.trace_mul_comm (X ^ k) (Y * X),
      mul_assoc, ← pow_succ']
  have h2 : Matrix.trace (X ^ j.val * (X * Y) * X ^ (k - j.val)) =
      Matrix.trace (Y * X ^ (k+1)) := by
    rw [← mul_assoc, ← pow_succ, Matrix.trace_mul_cycle, ← pow_add]
    rw [show k - j.val + (j.val + 1) = k+1 by omega, Matrix.trace_mul_comm]
  rw [h1,h2,sub_self]

theorem cycle_sum {α : Type*} [Fintype α] (f : α → α → α → R) :
    (∑ a, ∑ b, ∑ c, f b c a) = ∑ a, ∑ b, ∑ c, f a b c := by
  rw [sum_comm]
  exact sum_congr rfl (fun _ _ => sum_comm)

theorem cubic_general {α : Type*} [Fintype α] [DecidableEq α] (X : Matrix α α R) :
    Matrix.trace (X ^ 3) =
      (∑ a, X a a ^ 3) +
      3 * (∑ a, ∑ b, if a ≠ b then X a a * X a b * X b a else 0) +
      ∑ a, ∑ b, ∑ c, if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0 := by
  let D (a b c : α) : R := if a = b ∧ b = c then X a a ^ 3 else 0
  let P (a b c : α) : R := if a = b ∧ b ≠ c then X a a * X a c * X c a else 0
  let T (a b c : α) : R := if a ≠ b ∧ b ≠ c ∧ c ≠ a then X a b * X b c * X c a else 0
  have he (a b c : α) : X a b * X b c * X c a =
      D a b c + P a b c + P b c a + P c a b + T a b c := by
    by_cases hab : a = b
    · subst b
      by_cases hac : a = c
      · subst c
        simp [D,P,T,pow_succ]
      · simp [D,P,T,hac,Ne.symm hac]
    · by_cases hbc : b = c
      · subst c
        simp [D,P,T,hab,Ne.symm hab]
        ring
      · by_cases hca : c = a
        · subst c
          simp [D,P,T,hab,Ne.symm hab]
          ring
        · simp [D,P,T,hab,hbc,hca]
  have hd : (∑ a, ∑ b, ∑ c, D a b c) = ∑ a, X a a ^ 3 := by
    apply sum_congr rfl
    intro a _
    unfold D
    rw [sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hp : (∑ a, ∑ b, ∑ c, P a b c) =
      ∑ a, ∑ b, if a ≠ b then X a a * X a b * X b a else 0 := by
    apply sum_congr rfl
    intro a _
    unfold P
    rw [sum_eq_single a]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  have hc : (∑ a, ∑ b, ∑ c, P c a b) = ∑ a, ∑ b, ∑ c, P a b c := by
    calc
      _ = ∑ a, ∑ b, ∑ c, P b c a := cycle_sum (fun a b c => P b c a)
      _ = _ := cycle_sum P
  rw [show (3 : ℕ) = 2 + 1 by rfl, pow_succ', pow_two]
  conv_lhs => simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, mul_sum, ← mul_assoc]
  conv_lhs => simp only [he, sum_add_distrib]
  rw [cycle_sum P, hc, hd, hp]
  dsimp [T]
  generalize (∑ a : α, ∑ b : α, if a ≠ b then X a a * X a b * X b a else 0) = p
  ring

theorem cubic (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) :
    Matrix.trace (X ^ 3) =
      (∑ j : Fin (r + 1), diagWeight (fun i => corootDual i X) j ^ 3) +
      3 * (∑ a : Fin (r + 1), ∑ b : Fin (r + 1),
        if a ≠ b then diagWeight (fun i => corootDual i X) a * rootDual a b X * rootDual b a X else 0) +
      ∑ a : Fin (r + 1), ∑ b : Fin (r + 1), ∑ c : Fin (r + 1),
        if a ≠ b ∧ b ≠ c ∧ c ≠ a then rootDual a b X * rootDual b c X * rootDual c a X else 0 := by
  simp only [diag_recover X hX, rootDual]
  exact cubic_general X

theorem restrict_diag (X : Matrix (Fin (r + 1)) (Fin (r + 1)) R)
    (hX : Matrix.trace X = 0) (hoff : ∀ a b : Fin (r+1), a ≠ b → rootDual a b X = 0)
    (k : ℕ) :
    Matrix.trace (X ^ (k+1)) = powerSum (k+1) (diagWeight (fun i => corootDual i X)) := by
  have he : X = Matrix.diagonal (diagWeight (fun i => corootDual i X)) := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [diag_recover X hX]
    · rw [Matrix.diagonal_apply_ne _ h]
      exact hoff a b h
  conv_lhs => rw [he, Matrix.diagonal_pow, Matrix.trace_diagonal]
  rfl

theorem perm_inv (σ : Equiv.Perm (Fin (r+1))) :
    (permMatrix (R := R) σ) * permMatrix σ⁻¹ = 1 := by
  ext a b
  simp only [permMatrix, Matrix.mul_apply, Matrix.of_apply, Equiv.Perm.coe_inv, Matrix.one_apply]
  rw [sum_eq_single (σ.symm b)]
  · simp [eq_comm]
  · intro c _ hc
    simp [Ne.symm hc]
  · simp

theorem elem_perm (σ : Equiv.Perm (Fin (r+1))) (d : Fin (r+1) → R) (k : ℕ) :
    elemSym k (d ∘ σ) = elemSym k d := by
  unfold elemSym
  have h : (univ : Finset (Fin (r+1))).map σ.toEmbedding = univ := by
    ext a
    simp
  conv_rhs => rw [← h, powersetCard_map, sum_map]
  simp [Finset.prod_map]

theorem newton (d : Fin (r+1) → R) (k : ℕ) :
    (k : R) * elemSym k d =
      ∑ m : Fin k, (-1 : R) ^ m.val * elemSym (k - 1 - m.val) d * powerSum (m.val+1) d := by
  classical
  have hh := congrArg (MvPolynomial.eval d) (MvPolynomial.mul_esymm_eq_sum (Fin (r+1)) R k)
  simp only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.esymm, MvPolynomial.psum, map_prod, MvPolynomial.eval_X] at hh
  change (k : R) * elemSym k d =
    (-1 : R) ^ (k+1) * ∑ a ∈ (Finset.HasAntidiagonal.antidiagonal k).filter (fun a => a.1 < k),
      (-1 : R) ^ a.1 * elemSym a.1 d * powerSum a.2 d at hh
  rw [hh, mul_sum]
  refine sum_bij' (fun a ha => (⟨a.2-1, by
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp ha).1
    have := (mem_filter.mp ha).2
    omega⟩ : Fin k)) (fun m _ => (k-1-m.val,m.val+1)) ?_ ?_ ?_ ?_ ?_
  · simp
  · intro m _
    simp only [mem_filter, Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  · intro a ha
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp ha).1
    have := (mem_filter.mp ha).2
    apply Prod.ext <;> simp <;> omega
  · intro m _
    apply Fin.ext
    simp
  · intro a ha
    have h := Finset.HasAntidiagonal.mem_antidiagonal.mp (mem_filter.mp ha).1
    have := (mem_filter.mp ha).2
    dsimp
    have he : k - 1 - (a.2 - 1) = a.1 := by omega
    have hp : a.2 - 1 + 1 = a.2 := by omega
    rw [he,hp]
    have hsign : (-1 : R) ^ (k+1) * (-1 : R) ^ a.1 = (-1 : R) ^ (a.2-1) := by
      rw [← pow_add, show k+1+a.1 = (a.2-1) + 2*(a.1+1) by omega, pow_add, pow_mul]
      simp
    rw [← mul_assoc, ← mul_assoc, hsign]
end OMA.Aux_mo_185399

theorem OMA.solution : type_of% @OMA.S_mo_185399.main := by
  intro R _ r
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro i
    simp [OMA.S_mo_185399.simpleCoroot, OMA.S_mo_185399.rootVec]
  · exact OMA.Aux_mo_185399.coroot_pair
  · intro i a b hab
    unfold OMA.S_mo_185399.corootDual
    apply Finset.sum_eq_zero
    intro t _
    have h : ¬ (a = t ∧ b = t) := by
      rintro ⟨ha,hb⟩
      exact hab (ha.trans hb.symm)
    simp [OMA.S_mo_185399.rootVec, h]
  · exact fun a b j hab => OMA.Aux_mo_185399.coroot_off j a b hab
  · intro a b c d
    simp [OMA.S_mo_185399.rootDual, OMA.S_mo_185399.rootVec, Matrix.single_apply, eq_comm]
  · exact OMA.Aux_mo_185399.expansion
  · exact OMA.Aux_mo_185399.coord_recover
  · intro X hX k
    rw [OMA.Aux_mo_185399.trace_walk]
    unfold OMA.S_mo_185399.closedWalkPoly
    simp only [← OMA.Aux_mo_185399.coord_recover X hX]
  · intro g X k
    exact OMA.Aux_mo_185399.trace_conj g.val g.inv X g.val_inv g.inv_val k
  · exact OMA.Aux_mo_185399.trace_ad
  · exact OMA.Aux_mo_185399.quadratic
  · exact OMA.Aux_mo_185399.cubic
  · exact OMA.Aux_mo_185399.restrict_diag
  · intro σ
    refine ⟨OMA.Aux_mo_185399.perm_inv σ, ?_, ?_⟩
    · intro X k
      exact OMA.Aux_mo_185399.trace_conj _ _ X (OMA.Aux_mo_185399.perm_inv σ)
        (by simpa using OMA.Aux_mo_185399.perm_inv (R := R) σ⁻¹) k
    · intro d k
      refine ⟨?_, OMA.Aux_mo_185399.elem_perm σ d k⟩
      exact Equiv.sum_comp σ (fun j => d j ^ k)
  · exact OMA.Aux_mo_185399.newton
