import OMAStatements.S_mo_387194

/-!
# Proof of MathOverflow 387194: Derivative of a representation (Maass-Shimura operators)
-/

namespace OMA.P_mo_387194

open OMA.S_mo_387194

/-! ### Section 1: Elementary `CRing` and `finSum` lemmas -/

private theorem add_zero {R : Type} (cR : CRing R) (a : R) : cR.add a cR.zero = a := by
  rw [cR.add_comm, cR.zero_add]

private theorem mul_one {R : Type} (cR : CRing R) (a : R) : cR.mul a cR.one = a := by
  rw [cR.mul_comm, cR.one_mul]

private theorem right_distrib {R : Type} (cR : CRing R) (a b c : R) :
    cR.mul (cR.add a b) c = cR.add (cR.mul a c) (cR.mul b c) := by
  rw [cR.mul_comm, cR.left_distrib, cR.mul_comm c a, cR.mul_comm c b]

private theorem add_left_cancel {R : Type} (cR : CRing R) (a b c : R)
    (h : cR.add a b = cR.add a c) : b = c := by
  have h1 := congrArg (fun x => cR.add (cR.neg a) x) h
  rw [← cR.add_assoc, ← cR.add_assoc, cR.add_comm (cR.neg a) a, cR.add_neg,
      cR.zero_add, cR.zero_add] at h1
  exact h1

private theorem mul_zero {R : Type} (cR : CRing R) (a : R) : cR.mul a cR.zero = cR.zero := by
  apply add_left_cancel cR (cR.mul a cR.zero)
  rw [← cR.left_distrib, cR.zero_add, add_zero]

private theorem zero_mul {R : Type} (cR : CRing R) (a : R) : cR.mul cR.zero a = cR.zero := by
  rw [cR.mul_comm, mul_zero]

private theorem add_four {R : Type} (cR : CRing R) (a b c d : R) :
    cR.add (cR.add a b) (cR.add c d) = cR.add (cR.add a c) (cR.add b d) := by
  rw [cR.add_assoc, ← cR.add_assoc b c d, cR.add_comm b c, cR.add_assoc c b d, ← cR.add_assoc]

private theorem finSum_congr {R : Type} (cR : CRing R) {n : Nat} {f g : Fin n → R}
    (h : ∀ i, f i = g i) : finSum cR f = finSum cR g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [finSum]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

private theorem finSum_zero {R : Type} (cR : CRing R) {n : Nat} :
    finSum cR (fun _ : Fin n => cR.zero) = cR.zero := by
  induction n with
  | zero => rfl
  | succ m ih =>
    dsimp [finSum]
    rw [ih, cR.zero_add]

private theorem finSum_add {R : Type} (cR : CRing R) {n : Nat} (f g : Fin n → R) :
    finSum cR (fun i => cR.add (f i) (g i)) = cR.add (finSum cR f) (finSum cR g) := by
  induction n with
  | zero =>
    dsimp [finSum]
    exact (cR.zero_add cR.zero).symm
  | succ m ih =>
    dsimp [finSum]
    rw [ih, add_four]

private theorem finSum_mul_left {R : Type} (cR : CRing R) {n : Nat} (c : R) (f : Fin n → R) :
    cR.mul c (finSum cR f) = finSum cR (fun i => cR.mul c (f i)) := by
  induction n with
  | zero =>
    dsimp [finSum]
    exact mul_zero cR c
  | succ m ih =>
    dsimp [finSum]
    rw [cR.left_distrib, ih]

private theorem finSum_mul_right {R : Type} (cR : CRing R) {n : Nat} (f : Fin n → R) (c : R) :
    cR.mul (finSum cR f) c = finSum cR (fun i => cR.mul (f i) c) := by
  rw [cR.mul_comm, finSum_mul_left]
  exact finSum_congr cR (fun i => cR.mul_comm c (f i))

private theorem finSum_comm {R : Type} (cR : CRing R) {m n : Nat} (f : Fin m → Fin n → R) :
    finSum cR (fun i => finSum cR (fun j => f i j)) =
      finSum cR (fun j => finSum cR (fun i => f i j)) := by
  induction m with
  | zero =>
    dsimp [finSum]
    exact (finSum_zero cR).symm
  | succ k ih =>
    dsimp [finSum]
    rw [ih, ← finSum_add]

private theorem finSum_ite_eq {R : Type} (cR : CRing R) {n : Nat} (k : Fin n) (c : R) :
    finSum cR (fun i : Fin n => if i = k then c else cR.zero) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    dsimp [finSum]
    by_cases hk : k.1 = m
    · have hk_eq : k = Fin.last m := Fin.ext hk
      subst hk_eq
      have hne : ∀ i : Fin m, i.castSucc ≠ Fin.last m := by
        intro i h
        have h1 : i.1 = m := congrArg Fin.val h
        omega
      have hsum : finSum cR (fun i : Fin m => if i.castSucc = Fin.last m then c else cR.zero) = cR.zero := by
        rw [finSum_congr cR (fun i => if_neg (hne i)), finSum_zero]
      rw [hsum, if_pos rfl, cR.zero_add]
    · have hk_lt : k.1 < m := by omega
      let k' : Fin m := ⟨k.1, hk_lt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      rw [hk_eq]
      have hne_last : Fin.last m ≠ k'.castSucc := by
        intro h
        have h1 : m = k'.1 := congrArg Fin.val h
        omega
      have hcast : ∀ i : Fin m, (if i.castSucc = k'.castSucc then c else cR.zero) =
          (if i = k' then c else cR.zero) := by
        intro i
        by_cases hi : i = k'
        · subst hi; simp
        · have hi' : i.castSucc ≠ k'.castSucc := fun h => hi (Fin.ext (congrArg (fun x : Fin (m + 1) => x.1) h))
          rw [if_neg hi', if_neg hi]
      rw [finSum_congr cR hcast, ih k', if_neg hne_last, add_zero]

private theorem finSum_ite_eq' {R : Type} (cR : CRing R) {n : Nat} (k : Fin n) (c : R) :
    finSum cR (fun i : Fin n => if k = i then c else cR.zero) = c := by
  have h : ∀ i : Fin n, (if k = i then c else cR.zero) = (if i = k then c else cR.zero) := by
    intro i
    by_cases hi : i = k
    · subst hi; simp
    · have hi' : k ≠ i := fun h => hi h.symm
      rw [if_neg hi', if_neg hi]
  rw [finSum_congr cR h, finSum_ite_eq]

/-! ### Section 2: Matrix and matrix-vector algebra lemmas -/

private theorem matAdd_zero_left {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) :
    matAdd cR (matZero cR) A = A := by
  funext i j; exact cR.zero_add (A i j)

private theorem matAdd_zero_right {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) :
    matAdd cR A (matZero cR) = A := by
  funext i j; exact add_zero cR (A i j)

private theorem matMul_one_left {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) :
    matMul cR (matOne cR) A = A := by
  funext i j
  dsimp [matMul, matOne]
  have h : ∀ k : Fin n, cR.mul (if i = k then cR.one else cR.zero) (A k j) =
      if k = i then A i j else cR.zero := by
    intro k
    by_cases hk : k = i
    · subst hk; rw [if_pos rfl, if_pos rfl, cR.one_mul]
    · have hk' : i ≠ k := fun h => hk h.symm
      rw [if_neg hk', if_neg hk, zero_mul]
  rw [finSum_congr cR h, finSum_ite_eq]

private theorem matMul_one_right {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) :
    matMul cR A (matOne cR) = A := by
  funext i j
  dsimp [matMul, matOne]
  have h : ∀ k : Fin n, cR.mul (A i k) (if k = j then cR.one else cR.zero) =
      if k = j then A i j else cR.zero := by
    intro k
    by_cases hk : k = j
    · subst hk; rw [if_pos rfl, if_pos rfl, mul_one]
    · rw [if_neg hk, if_neg hk, mul_zero]
  rw [finSum_congr cR h, finSum_ite_eq]

private theorem matMul_zero_left {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) :
    matMul cR (matZero cR) A = matZero cR := by
  funext i j
  dsimp [matMul, matZero]
  rw [finSum_congr cR (fun k => zero_mul cR (A k j)), finSum_zero]

private theorem matMul_zero_right {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) :
    matMul cR A (matZero cR) = matZero cR := by
  funext i j
  dsimp [matMul, matZero]
  rw [finSum_congr cR (fun k => mul_zero cR (A i k)), finSum_zero]

private theorem matMul_assoc {n : Nat} {R : Type} (cR : CRing R) (A B C : Mat n R) :
    matMul cR (matMul cR A B) C = matMul cR A (matMul cR B C) := by
  funext i j
  dsimp [matMul]
  rw [finSum_congr cR (fun k => finSum_mul_right cR _ (C k j))]
  rw [finSum_comm cR]
  apply finSum_congr cR
  intro r
  rw [finSum_mul_left cR]
  exact finSum_congr cR (fun k => cR.mul_assoc (A i r) (B r k) (C k j))

private theorem matMul_add_left {n : Nat} {R : Type} (cR : CRing R) (A B C : Mat n R) :
    matMul cR A (matAdd cR B C) = matAdd cR (matMul cR A B) (matMul cR A C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [finSum_congr cR (fun k => cR.left_distrib (A i k) (B k j) (C k j)), finSum_add]

private theorem matMul_add_right {n : Nat} {R : Type} (cR : CRing R) (A B C : Mat n R) :
    matMul cR (matAdd cR A B) C = matAdd cR (matMul cR A C) (matMul cR B C) := by
  funext i j
  dsimp [matMul, matAdd]
  rw [finSum_congr cR (fun k => right_distrib cR (A i k) (B i k) (C k j)), finSum_add]

private theorem matVec_one {n : Nat} {R : Type} (cR : CRing R) (v : Fin n → R) :
    matVec cR (matOne cR) v = v := by
  funext i
  dsimp [matVec, matOne]
  have h : ∀ j : Fin n, cR.mul (if i = j then cR.one else cR.zero) (v j) =
      if j = i then v i else cR.zero := by
    intro j
    by_cases hj : j = i
    · subst hj; rw [if_pos rfl, if_pos rfl, cR.one_mul]
    · have hj' : i ≠ j := fun h => hj h.symm
      rw [if_neg hj', if_neg hj, zero_mul]
  rw [finSum_congr cR h, finSum_ite_eq]

private theorem matVec_add {n : Nat} {R : Type} (cR : CRing R) (A : Mat n R) (u v : Fin n → R) :
    matVec cR A (vecAdd cR u v) = vecAdd cR (matVec cR A u) (matVec cR A v) := by
  funext i
  dsimp [matVec, vecAdd]
  rw [finSum_congr cR (fun j => cR.left_distrib (A i j) (u j) (v j)), finSum_add]

private theorem matVec_mul {n : Nat} {R : Type} (cR : CRing R) (A B : Mat n R) (v : Fin n → R) :
    matVec cR A (matVec cR B v) = matVec cR (matMul cR A B) v := by
  funext i
  dsimp [matVec, matMul]
  rw [finSum_congr cR (fun k => finSum_mul_left cR (A i k) _)]
  rw [finSum_comm cR]
  apply finSum_congr cR
  intro j
  rw [finSum_mul_right cR]
  exact finSum_congr cR (fun k => (cR.mul_assoc (A i k) (B k j) (v j)).symm)

private theorem isMatInv_one {n : Nat} {R : Type} (cR : CRing R) :
    @IsMatInv n R cR (matOne cR) (matOne cR) :=
  ⟨matMul_one_left cR (matOne cR), matMul_one_left cR (matOne cR)⟩

private theorem isMatInv_symm {n : Nat} {R : Type} {cR : CRing R} {A B : Mat n R}
    (h : IsMatInv cR A B) : IsMatInv cR B A :=
  ⟨h.2, h.1⟩

private theorem matMul_E_left {n : Nat} {R : Type} (cR : CRing R) (s0 : Mat n R) (i j : Fin n) :
    matMul cR s0 (matE cR i j) =
      matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (matE cR l j)) := by
  funext p q
  dsimp [matMul, matE, matFinSum, matScale]
  have hL : ∀ k : Fin n, cR.mul (s0 p k) (if k = i ∧ q = j then cR.one else cR.zero) =
      if k = i then (if q = j then s0 p i else cR.zero) else cR.zero := by
    intro k
    by_cases hk : k = i
    · subst hk
      by_cases hq : q = j
      · subst hq; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg (fun h => hq h.2), if_pos rfl, if_neg hq, mul_zero]
    · rw [if_neg (fun h => hk h.1), if_neg hk, mul_zero]
  have hR : ∀ l : Fin n, cR.mul (s0 l i) (if p = l ∧ q = j then cR.one else cR.zero) =
      if l = p then (if q = j then s0 p i else cR.zero) else cR.zero := by
    intro l
    by_cases hl : l = p
    · subst hl
      by_cases hq : q = j
      · subst hq; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg (fun h => hq h.2), if_pos rfl, if_neg hq, mul_zero]
    · have hl' : p ≠ l := fun h => hl h.symm
      rw [if_neg (fun h => hl' h.1), if_neg hl, mul_zero]
  rw [finSum_congr cR hL, finSum_ite_eq, finSum_congr cR hR, finSum_ite_eq]

private theorem matMul_E_right {n : Nat} {R : Type} (cR : CRing R) (s0 : Mat n R) (i j : Fin n) :
    matMul cR (matE cR i j) s0 =
      matFinSum cR (fun l : Fin n => matScale cR (s0 j l) (matE cR i l)) := by
  funext p q
  dsimp [matMul, matE, matFinSum, matScale]
  have hL : ∀ k : Fin n, cR.mul (if p = i ∧ k = j then cR.one else cR.zero) (s0 k q) =
      if k = j then (if p = i then s0 j q else cR.zero) else cR.zero := by
    intro k
    by_cases hk : k = j
    · subst hk
      by_cases hp : p = i
      · subst hp; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, cR.one_mul]
      · rw [if_neg (fun h => hp h.1), if_pos rfl, if_neg hp, zero_mul]
    · rw [if_neg (fun h => hk h.2), if_neg hk, zero_mul]
  have hR : ∀ l : Fin n, cR.mul (s0 j l) (if p = i ∧ q = l then cR.one else cR.zero) =
      if l = q then (if p = i then s0 j q else cR.zero) else cR.zero := by
    intro l
    by_cases hl : l = q
    · subst hl
      by_cases hp : p = i
      · subst hp; rw [if_pos ⟨rfl, rfl⟩, if_pos rfl, if_pos rfl, mul_one]
      · rw [if_neg (fun h => hp h.1), if_pos rfl, if_neg hp, mul_zero]
    · have hl' : q ≠ l := fun h => hl h.symm
      rw [if_neg (fun h => hl' h.2), if_neg hl, mul_zero]
  rw [finSum_congr cR hL, finSum_ite_eq, finSum_congr cR hR, finSum_ite_eq]

/-! ### Section 3: Part 1 — Linearity of `dRep`, Maurer-Cartan & Maass-Shimura -/

private theorem dRep_add {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (X Y : Mat n R) :
    dRep rho (matAdd cR X Y) = matAdd cR (dRep rho X) (dRep rho Y) := by
  have hmul : (⟨matOne cR, matAdd cR X Y⟩ : DualMat n R) =
      dualMatMul cR ⟨matOne cR, X⟩ ⟨matOne cR, Y⟩ := by
    dsimp [dualMatMul]
    rw [matMul_one_left, matMul_one_left, matMul_one_right]
    congr 1
    funext i j; exact cR.add_comm (X i j) (Y i j)
  have h1 := congrArg DualMat.eps (rho.mapDual_mul ⟨matOne cR, X⟩ ⟨matOne cR, Y⟩
    ⟨matOne cR, isMatInv_one cR⟩ ⟨matOne cR, isMatInv_one cR⟩)
  rw [← hmul] at h1
  dsimp [dRep, dualMatMul] at h1 ⊢
  rw [rho.mapDual_val ⟨matOne cR, X⟩ ⟨matOne cR, isMatInv_one cR⟩,
      rho.mapDual_val ⟨matOne cR, Y⟩ ⟨matOne cR, isMatInv_one cR⟩,
      rho.map0_one, matMul_one_left, matMul_one_right] at h1
  rw [h1]
  funext i j; exact cR.add_comm _ _

private theorem dRep_scale {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (c : R) (X : Mat n R) :
    dRep rho (matScale cR c X) = matScale cR c (dRep rho X) := by
  have h := congrArg DualMat.eps (rho.mapDual_scale c ⟨matOne cR, X⟩ ⟨matOne cR, isMatInv_one cR⟩)
  exact h

private theorem dRep_zero {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d) :
    dRep rho (matZero cR) = matZero cR := by
  have h := congrArg DualMat.eps (rho.mapDual_const (matOne cR) ⟨matOne cR, isMatInv_one cR⟩)
  exact h

private theorem dRep_finSum {R : Type} {cR : CRing R} {n d m : Nat} (rho : GLRep cR n d)
    (F : Fin m → Mat n R) :
    dRep rho (matFinSum cR F) = matFinSum cR (fun l => dRep rho (F l)) := by
  induction m with
  | zero =>
    have h0 : matFinSum cR F = matZero cR := rfl
    have h1 : matFinSum cR (fun l : Fin 0 => dRep rho (F l)) = matZero cR := rfl
    rw [h0, h1, dRep_zero]
  | succ k ih =>
    have hsplit : matFinSum cR F =
        matAdd cR (matFinSum cR (fun i : Fin k => F i.castSucc)) (F (Fin.last k)) := rfl
    have hsplit' : matFinSum cR (fun l : Fin (k + 1) => dRep rho (F l)) =
        matAdd cR (matFinSum cR (fun i : Fin k => dRep rho (F i.castSucc)))
          (dRep rho (F (Fin.last k))) := rfl
    rw [hsplit, dRep_add, ih, hsplit']

private theorem left_log_deriv {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (g0 g1 s0 : Mat n R) (hinv : IsMatInv cR g0 s0) :
    matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).eps = dRep rho (matMul cR s0 g1) := by
  have hfac : (⟨g0, g1⟩ : DualMat n R) =
      dualMatMul cR ⟨g0, matZero cR⟩ ⟨matOne cR, matMul cR s0 g1⟩ := by
    dsimp [dualMatMul]
    rw [matMul_one_right, matMul_zero_left, matAdd_zero_right, ← matMul_assoc, hinv.1, matMul_one_left]
  have h1 := congrArg DualMat.eps (rho.mapDual_mul ⟨g0, matZero cR⟩ ⟨matOne cR, matMul cR s0 g1⟩
    ⟨s0, hinv⟩ ⟨matOne cR, isMatInv_one cR⟩)
  rw [← hfac] at h1
  dsimp [dualMatMul] at h1
  rw [rho.mapDual_const g0 ⟨s0, hinv⟩, matMul_zero_left, matAdd_zero_right] at h1
  rw [h1, ← matMul_assoc, ← rho.map0_mul s0 g0 ⟨g0, isMatInv_symm hinv⟩ ⟨s0, hinv⟩,
      hinv.2, rho.map0_one, matMul_one_left]
  rfl

private theorem right_log_deriv {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (g0 g1 s0 : Mat n R) (hinv : IsMatInv cR g0 s0) :
    matMul cR (rho.mapDual ⟨g0, g1⟩).eps (rho.map0 s0) = dRep rho (matMul cR g1 s0) := by
  have hfac : (⟨g0, g1⟩ : DualMat n R) =
      dualMatMul cR ⟨matOne cR, matMul cR g1 s0⟩ ⟨g0, matZero cR⟩ := by
    dsimp [dualMatMul]
    rw [matMul_one_left, matMul_zero_right, matAdd_zero_left, matMul_assoc, hinv.2, matMul_one_right]
  have h1 := congrArg DualMat.eps (rho.mapDual_mul ⟨matOne cR, matMul cR g1 s0⟩ ⟨g0, matZero cR⟩
    ⟨matOne cR, isMatInv_one cR⟩ ⟨s0, hinv⟩)
  rw [← hfac] at h1
  dsimp [dualMatMul] at h1
  rw [rho.mapDual_const g0 ⟨s0, hinv⟩, matMul_zero_right, matAdd_zero_left] at h1
  rw [h1, matMul_assoc, ← rho.map0_mul g0 s0 ⟨s0, hinv⟩ ⟨g0, isMatInv_symm hinv⟩,
      hinv.1, rho.map0_one, matMul_one_right]
  rfl

private theorem maassShimura_eq {R : Type} {cR : CRing R} {n d : Nat} (rho : GLRep cR n d)
    (g0 g1 s0 : Mat n R) (hinv : IsMatInv cR g0 s0) (f0 f1 : Fin d → R) :
    maassShimura rho g0 g1 s0 f0 f1 =
      vecAdd cR f1 (matVec cR (dRep rho (matMul cR s0 g1)) f0) := by
  dsimp [maassShimura]
  rw [matVec_add, matVec_mul, matVec_mul]
  rw [rho.mapDual_val ⟨g0, g1⟩ ⟨s0, hinv⟩]
  rw [← rho.map0_mul s0 g0 ⟨g0, isMatInv_symm hinv⟩ ⟨s0, hinv⟩, hinv.2, rho.map0_one, matVec_one]
  rw [left_log_deriv rho g0 g1 s0 hinv]

private theorem part1 :
    ∀ (R : Type) (cR : CRing R) (n d : Nat) (rho : GLRep cR n d),
      (∀ X Y : Mat n R, dRep rho (matAdd cR X Y) = matAdd cR (dRep rho X) (dRep rho Y)) ∧
      (∀ (c : R) (X : Mat n R), dRep rho (matScale cR c X) = matScale cR c (dRep rho X)) ∧
      (∀ (g0 g1 s0 : Mat n R), IsMatInv cR g0 s0 →
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, g1⟩).eps = dRep rho (matMul cR s0 g1) ∧
        matMul cR (rho.mapDual ⟨g0, g1⟩).eps (rho.map0 s0) = dRep rho (matMul cR g1 s0) ∧
        ∀ (f0 f1 : Fin d → R),
          maassShimura rho g0 g1 s0 f0 f1 =
            vecAdd cR f1 (matVec cR (dRep rho (matMul cR s0 g1)) f0)) := by
  intro R cR n d rho
  refine ⟨dRep_add rho, dRep_scale rho, fun g0 g1 s0 hinv => ?_⟩
  exact ⟨left_log_deriv rho g0 g1 s0 hinv,
         right_log_deriv rho g0 g1 s0 hinv,
         maassShimura_eq rho g0 g1 s0 hinv⟩

/-! ### Section 4: Part 2 — Basis expansions (Unitary/General vs. Siegel/Symmetric) -/

private theorem matFinSum_add {m n : Nat} {R : Type} (cR : CRing R) (F G : Fin m → Mat n R) :
    matAdd cR (matFinSum cR F) (matFinSum cR G) =
      matFinSum cR (fun l => matAdd cR (F l) (G l)) := by
  funext i j
  dsimp [matAdd, matFinSum]
  exact (finSum_add cR (fun l => F l i j) (fun l => G l i j)).symm

private theorem part2 :
    ∀ (R : Type) (cR : CRing R) (n d : Nat) (rho : GLRep cR n d)
        (g0 s0 : Mat n R), IsMatInv cR g0 s0 →
      (∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i j⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l j)))) ∧
      (∀ i : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i i⟩).eps =
          matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l i)))) ∧
      (∀ i j : Fin n,
        matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matAdd cR (matE cR i j) (matE cR j i)⟩).eps =
          matFinSum cR (fun l : Fin n =>
            matAdd cR (matScale cR (s0 l i) (dRep rho (matE cR l j)))
                      (matScale cR (s0 l j) (dRep rho (matE cR l i))))) ∧
      ((∀ p q : Fin n, s0 p q = s0 q p) →
        ∀ i j : Fin n,
          matMul cR (rho.mapDual ⟨g0, matAdd cR (matE cR i j) (matE cR j i)⟩).eps (rho.map0 s0) =
            matFinSum cR (fun l : Fin n =>
              matAdd cR (matScale cR (s0 l j) (dRep rho (matE cR i l)))
                        (matScale cR (s0 l i) (dRep rho (matE cR j l))))) := by
  intro R cR n d rho g0 s0 hinv
  have hgen : ∀ i j : Fin n,
      matMul cR (rho.map0 s0) (rho.mapDual ⟨g0, matE cR i j⟩).eps =
        matFinSum cR (fun l : Fin n => matScale cR (s0 l i) (dRep rho (matE cR l j))) := by
    intro i j
    rw [left_log_deriv rho g0 (matE cR i j) s0 hinv, matMul_E_left, dRep_finSum]
    funext p q
    dsimp [matFinSum]
    exact finSum_congr cR (fun l => congrFun (congrFun (dRep_scale rho (s0 l i) (matE cR l j)) p) q)
  refine ⟨hgen, fun i => hgen i i, ?_, ?_⟩
  · intro i j
    rw [left_log_deriv rho g0 _ s0 hinv, matMul_add_left, dRep_add,
        matMul_E_left, matMul_E_left, dRep_finSum, dRep_finSum, matFinSum_add]
    funext p q
    dsimp [matFinSum, matAdd]
    apply finSum_congr cR
    intro l
    rw [dRep_scale, dRep_scale]
  · intro hsym i j
    rw [right_log_deriv rho g0 _ s0 hinv, matMul_add_right, dRep_add,
        matMul_E_right, matMul_E_right, dRep_finSum, dRep_finSum, matFinSum_add]
    funext p q
    dsimp [matFinSum, matAdd]
    apply finSum_congr cR
    intro l
    rw [dRep_scale, dRep_scale, hsym j l, hsym i l]

/-! ### Section 5: Part 3 — External tensor product on `GL_m x GL_n` -/

private theorem kronMul_kronMat {d1 d2 : Nat} {R : Type} (cR : CRing R)
    (A C : Mat d1 R) (B D : Mat d2 R) :
    kronMul cR (kronMat cR A B) (kronMat cR C D) =
      kronMat cR (matMul cR A C) (matMul cR B D) := by
  funext p q
  dsimp [kronMul, kronMat, matMul]
  rw [finSum_mul_right cR]
  apply finSum_congr cR
  intro a
  rw [finSum_mul_left cR]
  apply finSum_congr cR
  intro b
  rw [cR.mul_assoc, ← cR.mul_assoc (B p.2 b) (C a q.1) (D b q.2),
      cR.mul_comm (B p.2 b) (C a q.1), cR.mul_assoc (C a q.1) (B p.2 b) (D b q.2),
      ← cR.mul_assoc]

private theorem kronMul_add_right {d1 d2 : Nat} {R : Type} (cR : CRing R)
    (M N1 N2 : (Fin d1 × Fin d2) → (Fin d1 × Fin d2) → R) :
    kronMul cR M (kronAdd cR N1 N2) = kronAdd cR (kronMul cR M N1) (kronMul cR M N2) := by
  funext p q
  dsimp [kronMul, kronAdd]
  have h : ∀ a : Fin d1,
      finSum cR (fun b : Fin d2 => cR.mul (M p (a, b)) (cR.add (N1 (a, b) q) (N2 (a, b) q))) =
      cR.add (finSum cR (fun b : Fin d2 => cR.mul (M p (a, b)) (N1 (a, b) q)))
             (finSum cR (fun b : Fin d2 => cR.mul (M p (a, b)) (N2 (a, b) q))) := by
    intro a
    rw [finSum_congr cR (fun b => cR.left_distrib (M p (a, b)) (N1 (a, b) q) (N2 (a, b) q)), finSum_add]
  rw [finSum_congr cR h, finSum_add]

private theorem part3 :
    ∀ (R : Type) (cR : CRing R) (m n d1 d2 : Nat)
        (rho1 : GLRep cR m d1) (rho2 : GLRep cR n d2)
        (g1 g1' s1 : Mat m R) (g2 g2' s2 : Mat n R),
      IsMatInv cR g1 s1 → IsMatInv cR g2 s2 →
      kronMul cR (kronMat cR (rho1.map0 s1) (rho2.map0 s2))
        (kronDualEps cR (rho1.mapDual ⟨g1, g1'⟩) (rho2.mapDual ⟨g2, g2'⟩)) =
      kronAdd cR
        (kronMat cR (dRep rho1 (matMul cR s1 g1')) (matOne cR))
        (kronMat cR (matOne cR) (dRep rho2 (matMul cR s2 g2'))) := by
  intro R cR m n d1 d2 rho1 rho2 g1 g1' s1 g2 g2' s2 hinv1 hinv2
  dsimp [kronDualEps]
  rw [kronMul_add_right, kronMul_kronMat, kronMul_kronMat]
  rw [rho1.mapDual_val ⟨g1, g1'⟩ ⟨s1, hinv1⟩, rho2.mapDual_val ⟨g2, g2'⟩ ⟨s2, hinv2⟩]
  rw [← rho1.map0_mul s1 g1 ⟨g1, isMatInv_symm hinv1⟩ ⟨s1, hinv1⟩, hinv1.2, rho1.map0_one]
  rw [← rho2.map0_mul s2 g2 ⟨g2, isMatInv_symm hinv2⟩ ⟨s2, hinv2⟩, hinv2.2, rho2.map0_one]
  rw [left_log_deriv rho1 g1 g1' s1 hinv1, left_log_deriv rho2 g2 g2' s2 hinv2]

/-! ### Section 6: Part 4 — Concrete witnesses over `Int` -/

private theorem natPow_int_one (m : Nat) : natPow intRing 1 m = 1 := by
  induction m with
  | zero => rfl
  | succ r ih =>
    show natPow intRing 1 r * 1 = 1
    rw [ih]; rfl

private theorem part4 :
    (∀ (k : Nat) (X : Mat 1 Int),
      dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0) ∧
    (∀ (k : Nat) (g0 s0 : Mat 1 Int) (f0 f1 : Fin 1 → Int),
      IsMatInv intRing g0 s0 →
      maassShimura (weightKRep k) g0 (matOne intRing) s0 f0 f1 0 =
        f1 0 + Int.ofNat k * s0 0 0 * f0 0) ∧
    IsMatInv intRing witnessG0 witnessS0 ∧
    matMul intRing ((stdRep intRing 2).map0 witnessS0)
      ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps ≠
    matMul intRing ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps
      ((stdRep intRing 2).map0 witnessS0) := by
  have hdrep : ∀ (k : Nat) (X : Mat 1 Int), dRep (weightKRep k) X 0 0 = Int.ofNat k * X 0 0 := by
    intro k X
    cases k with
    | zero =>
      show (0 : Int) = Int.ofNat 0 * X 0 0
      exact (Int.zero_mul (X 0 0)).symm
    | succ m =>
      show Int.ofNat (m + 1) * natPow intRing 1 m * X 0 0 = Int.ofNat (m + 1) * X 0 0
      rw [natPow_int_one m, Int.mul_one]
  have hms : ∀ (k : Nat) (g0 s0 : Mat 1 Int) (f0 f1 : Fin 1 → Int),
      IsMatInv intRing g0 s0 →
      maassShimura (weightKRep k) g0 (matOne intRing) s0 f0 f1 0 =
        f1 0 + Int.ofNat k * s0 0 0 * f0 0 := by
    intro k g0 s0 f0 f1 hinv
    have h1 := congrFun (maassShimura_eq (weightKRep k) g0 (matOne intRing) s0 hinv f0 f1) 0
    rw [h1, matMul_one_right]
    change f1 0 + (0 + dRep (weightKRep k) s0 0 0 * f0 0) = f1 0 + Int.ofNat k * s0 0 0 * f0 0
    rw [Int.zero_add, hdrep k s0]
  have hinv2 : IsMatInv intRing witnessG0 witnessS0 := by
    constructor <;> funext i j
    · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have h1 : i = 0 ∨ i = 1 := by omega
      have h2 : j = 0 ∨ j = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
    · rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
      have h1 : i = 0 ∨ i = 1 := by omega
      have h2 : j = 0 ∨ j = 1 := by omega
      rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl
  have hne2 : matMul intRing ((stdRep intRing 2).map0 witnessS0)
      ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps ≠
      matMul intRing ((stdRep intRing 2).mapDual ⟨witnessG0, matE intRing 1 0⟩).eps
      ((stdRep intRing 2).map0 witnessS0) := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    revert h00
    decide
  exact ⟨hdrep, hms, hinv2, hne2⟩

end OMA.P_mo_387194

theorem OMA.solution : type_of% @OMA.S_mo_387194.main := by
  exact ⟨OMA.P_mo_387194.part1, OMA.P_mo_387194.part2, OMA.P_mo_387194.part3, OMA.P_mo_387194.part4⟩
