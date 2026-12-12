import OMAStatements.S_mo_401946

namespace OMA.P_mo_401946

open OMA.S_mo_401946

/-! ### Section 1: Basic Algebra for `G := ℚ × ℚ`, Finite Sums, and Matrix Ops -/

private theorem g_ext {x y : G} (h1 : x.1 = y.1) (h2 : x.2 = y.2) : x = y :=
  Prod.ext h1 h2

private theorem gAdd_zero (x : G) : gAdd x (0, 0) = x := by
  apply g_ext <;> unfold gAdd <;> dsimp <;> ring

private theorem gZero_add (x : G) : gAdd (0, 0) x = x := by
  apply g_ext <;> unfold gAdd <;> dsimp <;> ring

private theorem gAdd_comm (x y : G) : gAdd x y = gAdd y x := by
  apply g_ext <;> unfold gAdd <;> dsimp <;> ring

private theorem gAdd_assoc (x y z : G) : gAdd (gAdd x y) z = gAdd x (gAdd y z) := by
  apply g_ext <;> unfold gAdd <;> dsimp <;> ring

private theorem gMul_zero (x : G) : gMul x (0, 0) = (0, 0) := by
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem gZero_mul (x : G) : gMul (0, 0) x = (0, 0) := by
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem gMul_one (x : G) : gMul x (1, 0) = x := by
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem gOne_mul (x : G) : gMul (1, 0) x = x := by
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem gMul_comm (x y : G) : gMul x y = gMul y x := by
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem gMul_assoc (x y z : G) : gMul (gMul x y) z = gMul x (gMul y z) := by
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem gMul_add (x y z : G) : gMul x (gAdd y z) = gAdd (gMul x y) (gMul x z) := by
  apply g_ext <;> unfold gMul gAdd <;> dsimp <;> ring

private theorem gAdd_mul (x y z : G) : gMul (gAdd x y) z = gAdd (gMul x z) (gMul y z) := by
  apply g_ext <;> unfold gMul gAdd <;> dsimp <;> ring

private theorem gSub_eq_add_neg (x y : G) : gSub x y = gAdd x (gNeg y) := by
  apply g_ext <;> unfold gSub gAdd gNeg <;> dsimp <;> ring

private theorem gNeg_add (x y : G) : gNeg (gAdd x y) = gAdd (gNeg x) (gNeg y) := by
  apply g_ext <;> unfold gNeg gAdd <;> dsimp <;> ring

private theorem gMul_neg_left (x y : G) : gMul (gNeg x) y = gNeg (gMul x y) := by
  apply g_ext <;> unfold gMul gNeg <;> dsimp <;> ring

private theorem gMul_neg_right (x y : G) : gMul x (gNeg y) = gNeg (gMul x y) := by
  apply g_ext <;> unfold gMul gNeg <;> dsimp <;> ring

private theorem gOfRat_mul (a b : ℚ) : gMul (gOfRat a) (gOfRat b) = gOfRat (a * b) := by
  unfold gMul gOfRat; apply g_ext <;> dsimp <;> ring

private theorem gOfRat_add (a b : ℚ) : gAdd (gOfRat a) (gOfRat b) = gOfRat (a + b) := by
  unfold gAdd gOfRat; apply g_ext <;> (dsimp; try ring)

private theorem gOfRat_neg (a : ℚ) : gNeg (gOfRat a) = gOfRat (-a) := by
  unfold gNeg gOfRat; apply g_ext <;> (dsimp; try ring)

private theorem qSum_ext {n : ℕ} {f g : Fin n → ℚ} (h : ∀ i, f i = g i) :
    qSum n f = qSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold qSum
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem qSum_zero (n : ℕ) : qSum n (fun _ => 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => unfold qSum; rw [ih]; ring

private theorem qSum_neg {n : ℕ} (f : Fin n → ℚ) : qSum n (fun i => -f i) = -qSum n f := by
  induction n with
  | zero => unfold qSum; ring
  | succ n ih =>
    unfold qSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]; ring

private theorem qSum_add {n : ℕ} (f g : Fin n → ℚ) :
    qSum n (fun i => f i + g i) = qSum n f + qSum n g := by
  induction n with
  | zero => unfold qSum; ring
  | succ n ih =>
    unfold qSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]; ring

private theorem qSum_single {n : ℕ} (k : Fin n) (f : Fin n → ℚ) :
    qSum n (fun i => if i = k then f i else 0) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold qSum; dsimp only
    by_cases hk : k.1 = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      rw [if_pos hkeq.symm]
      have h0 : qSum n (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = k then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) = 0 := by
        rw [qSum_ext (g := fun _ => 0) (fun i => by
          rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])]
        exact qSum_zero n
      rw [h0, hkeq]; ring
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := fun h => hk (congrArg Fin.val h).symm
      rw [if_neg hne]
      let k' : Fin n := ⟨k.1, by have := k.2; omega⟩
      have h1 : qSum n (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = k then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) =
          qSum n (fun i : Fin n => if i = k' then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else 0) := by
        apply qSum_ext; intro i
        by_cases hi : i = k'
        · rw [if_pos (Fin.ext (by have := congrArg Fin.val hi; exact this)), if_pos hi]
        · rw [if_neg (fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))), if_neg hi]
      rw [h1, ih k' (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
      have hkeq : (⟨k'.1, Nat.lt_succ_of_lt k'.2⟩ : Fin (n + 1)) = k := Fin.ext rfl
      rw [hkeq]; ring

private theorem qSum_10_split (f : Fin 10 → ℚ) :
    qSum 10 f = qSum 5 (fun p => f ⟨2 * p.1, by omega⟩ + f ⟨2 * p.1 + 1, by omega⟩) := by
  simp only [qSum]; ring

private theorem gSum_ext {n : ℕ} {f g : Fin n → G} (h : ∀ i, f i = g i) :
    gSum n f = gSum n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold gSum
    rw [ih (fun i => h ⟨i.1, Nat.lt_succ_of_lt i.2⟩), h ⟨n, Nat.lt_succ_self n⟩]

private theorem gSum_zero (n : ℕ) : gSum n (fun _ => (0, 0)) = (0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih => unfold gSum; rw [ih, gAdd_zero]

private theorem gSum_add {n : ℕ} (f g : Fin n → G) :
    gSum n (fun i => gAdd (f i) (g i)) = gAdd (gSum n f) (gSum n g) := by
  induction n with
  | zero => unfold gSum; rw [gAdd_zero]
  | succ n ih =>
    unfold gSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
    apply g_ext <;> unfold gAdd <;> dsimp <;> ring

private theorem gSum_neg {n : ℕ} (f : Fin n → G) :
    gSum n (fun i => gNeg (f i)) = gNeg (gSum n f) := by
  induction n with
  | zero => unfold gSum gNeg; apply g_ext <;> (dsimp; try ring)
  | succ n ih =>
    unfold gSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), gNeg_add]

private theorem gSum_mul_left {n : ℕ} (c : G) (f : Fin n → G) :
    gSum n (fun i => gMul c (f i)) = gMul c (gSum n f) := by
  induction n with
  | zero => unfold gSum; rw [gMul_zero]
  | succ n ih =>
    unfold gSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), gMul_add]

private theorem gSum_mul_right {n : ℕ} (f : Fin n → G) (c : G) :
    gSum n (fun i => gMul (f i) c) = gMul (gSum n f) c := by
  induction n with
  | zero => unfold gSum; rw [gZero_mul]
  | succ n ih =>
    unfold gSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), gAdd_mul]

private theorem gSum_swap {m n : ℕ} (f : Fin m → Fin n → G) :
    gSum m (fun i => gSum n (fun j => f i j)) =
      gSum n (fun j => gSum m (fun i => f i j)) := by
  induction m with
  | zero =>
    change (0, 0) = gSum n (fun j => (0, 0))
    rw [gSum_zero]
  | succ m ih =>
    conv_lhs => unfold gSum
    rw [ih (fun i j => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ j), ← gSum_add]
    apply gSum_ext; intro j; rfl

private theorem gSum_single {n : ℕ} (k : Fin n) (f : Fin n → G) :
    gSum n (fun i => if i = k then f i else (0, 0)) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    unfold gSum; dsimp only
    by_cases hk : k.1 = n
    · have hkeq : k = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext hk
      rw [if_pos hkeq.symm]
      have h0 : gSum n (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = k then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else (0, 0)) = (0, 0) := by
        rw [gSum_ext (g := fun _ => (0, 0)) (fun i => by
          rw [if_neg (fun h => by have := congrArg Fin.val h; dsimp at this; omega)])]
        exact gSum_zero n
      rw [h0, gZero_add, hkeq]
    · have hne : (⟨n, Nat.lt_succ_self n⟩ : Fin (n + 1)) ≠ k := fun h => hk (congrArg Fin.val h).symm
      rw [if_neg hne, gAdd_zero]
      let k' : Fin n := ⟨k.1, by have := k.2; omega⟩
      have h1 : gSum n (fun i : Fin n =>
          if (⟨i.1, Nat.lt_succ_of_lt i.2⟩ : Fin (n + 1)) = k then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else (0, 0)) =
          gSum n (fun i : Fin n => if i = k' then f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ else (0, 0)) := by
        apply gSum_ext; intro i
        by_cases hi : i = k'
        · rw [if_pos (Fin.ext (by have := congrArg Fin.val hi; exact this)), if_pos hi]
        · rw [if_neg (fun h => hi (Fin.ext (by have := congrArg Fin.val h; exact this))), if_neg hi]
      exact (h1.trans (ih k' (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)))

private theorem gSum_single_symm {n : ℕ} (k : Fin n) (f : Fin n → G) :
    gSum n (fun i => if k = i then f i else (0, 0)) = f k := by
  rw [gSum_ext (g := fun i => if i = k then f i else (0, 0)) (fun i => by
    by_cases h : i = k
    · rw [if_pos h.symm, if_pos h]
    · rw [if_neg (Ne.symm h), if_neg h])]
  exact gSum_single k f

private theorem gSum_gOfRat {n : ℕ} (f : Fin n → ℚ) :
    gSum n (fun i => gOfRat (f i)) = gOfRat (qSum n f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold gSum qSum
    rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩), gOfRat_add]

private theorem gSum_10_split (f : Fin 10 → G) :
    gSum 10 f = gSum 5 (fun p => gAdd (f ⟨2 * p.1, by omega⟩) (f ⟨2 * p.1 + 1, by omega⟩)) := by
  simp only [gSum, gAdd]
  apply g_ext <;> dsimp <;> ring

private theorem sMatMul_assoc (A B C : SMat) :
    sMatMul (sMatMul A B) C = sMatMul A (sMatMul B C) := by
  funext s t
  unfold sMatMul
  calc gSum 32 (fun u => gMul (gSum 32 (fun v => gMul (A s v) (B v u))) (C u t))
      = gSum 32 (fun u => gSum 32 (fun v => gMul (gMul (A s v) (B v u)) (C u t))) := by
        apply gSum_ext; intro u; rw [← gSum_mul_right]
    _ = gSum 32 (fun v => gSum 32 (fun u => gMul (A s v) (gMul (B v u) (C u t)))) := by
        rw [gSum_swap]; apply gSum_ext; intro v; apply gSum_ext; intro u; exact gMul_assoc _ _ _
    _ = gSum 32 (fun v => gMul (A s v) (gSum 32 (fun u => gMul (B v u) (C u t)))) := by
        apply gSum_ext; intro v; rw [gSum_mul_left]

private theorem sMatMul_id_left (M : SMat) : sMatMul sMatId M = M := by
  funext s t; unfold sMatMul sMatId
  rw [gSum_ext (g := fun u => if s = u then M u t else (0, 0)) (fun u => by
    by_cases h : s = u
    · rw [if_pos h, if_pos h, gOne_mul]
    · rw [if_neg h, if_neg h, gZero_mul])]
  exact gSum_single_symm s (fun u => M u t)

private theorem sMatMul_id_right (M : SMat) : sMatMul M sMatId = M := by
  funext s t; unfold sMatMul sMatId
  rw [gSum_ext (g := fun u => if u = t then M s u else (0, 0)) (fun u => by
    by_cases h : u = t
    · rw [if_pos h, if_pos h, gMul_one]
    · rw [if_neg h, if_neg h, gMul_zero])]
  exact gSum_single t (fun u => M s u)

private theorem sMatMul_sub_left (A B C : SMat) (s t : Fin 32) :
    sMatMul (fun u v => gSub (A u v) (B u v)) C s t =
      gSub (sMatMul A C s t) (sMatMul B C s t) := by
  unfold sMatMul
  have h : (fun u => gMul (gSub (A s u) (B s u)) (C u t)) =
      (fun u => gAdd (gMul (A s u) (C u t)) (gNeg (gMul (B s u) (C u t)))) := by
    funext u; rw [gSub_eq_add_neg, gAdd_mul, gMul_neg_left]
  rw [h, gSum_add, gSum_neg, ← gSub_eq_add_neg]

private theorem sMatMul_sub_right (A B C : SMat) (s t : Fin 32) :
    sMatMul A (fun u v => gSub (B u v) (C u v)) s t =
      gSub (sMatMul A B s t) (sMatMul A C s t) := by
  unfold sMatMul
  have h : (fun u => gMul (A s u) (gSub (B u t) (C u t))) =
      (fun u => gAdd (gMul (A s u) (B u t)) (gNeg (gMul (A s u) (C u t)))) := by
    funext u; rw [gSub_eq_add_neg, gMul_add, gMul_neg_right]
  rw [h, gSum_add, gSum_neg, ← gSub_eq_add_neg]

private theorem sMatMul_smul_left (c : G) (A B : SMat) (s t : Fin 32) :
    sMatMul (fun u v => gMul c (A u v)) B s t = gMul c (sMatMul A B s t) := by
  unfold sMatMul
  rw [← gSum_mul_left]
  apply gSum_ext; intro u; exact gMul_assoc _ _ _

private theorem sMatMul_smul_right (c : G) (A B : SMat) (s t : Fin 32) :
    sMatMul A (fun u v => gMul c (B u v)) s t = gMul c (sMatMul A B s t) := by
  unfold sMatMul
  rw [← gSum_mul_left]
  apply gSum_ext; intro u
  rw [← gMul_assoc, gMul_comm (A s u) c, gMul_assoc]

private theorem sMatMul_smul_left_mat (c : G) (A B : SMat) :
    sMatMul (fun u v => gMul c (A u v)) B = fun s t => gMul c (sMatMul A B s t) :=
  funext fun s => funext fun t => sMatMul_smul_left c A B s t

private theorem sMatMul_smul_right_mat (c : G) (A B : SMat) :
    sMatMul A (fun u v => gMul c (B u v)) = fun s t => gMul c (sMatMul A B s t) :=
  funext fun s => funext fun t => sMatMul_smul_right c A B s t

/-! ### Section 2: Clifford Algebra Exact 1-Term Formulas & Relations -/

private theorem toggleBit_invol (s : Fin 32) (k : Fin 5) :
    toggleBit (toggleBit s k) k = s := by
  revert s k; decide

private theorem bitCount_toggleBit_parity (s : Fin 32) (k : Fin 5) :
    (bitCount (toggleBit s k) % 2 = 0) ↔ ¬(bitCount s % 2 = 0) := by
  revert s k; decide

private def jwSignInt (s : Fin 32) (k : Fin 5) : ℤ :=
  if bitsBelow s k % 2 = 0 then 1 else -1

private theorem jwSign_eq_int (s : Fin 32) (k : Fin 5) :
    jwSign s k = (jwSignInt s k : ℚ) := by
  unfold jwSign jwSignInt
  by_cases h : bitsBelow s k % 2 = 0
  · rw [if_pos h, if_pos h]; rfl
  · rw [if_neg h, if_neg h]; rfl

private def gammaCoeffInt (μ : Fin 10) (t : Fin 32) : ℤ × ℤ :=
  let k : Fin 5 := ⟨μ.1 / 2, by omega⟩
  if μ.1 % 2 = 0 then
    (jwSignInt t k, 0)
  else
    (0, if hasBit t k then -jwSignInt t k else jwSignInt t k)

private def intPairToG (z : ℤ × ℤ) : G := ((z.1 : ℚ), (z.2 : ℚ))

private def intPairMul (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 * y.1 - x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private def intPairAdd (x y : ℤ × ℤ) : ℤ × ℤ :=
  (x.1 + y.1, x.2 + y.2)

private theorem intPairToG_mul (x y : ℤ × ℤ) :
    intPairToG (intPairMul x y) = gMul (intPairToG x) (intPairToG y) := by
  unfold intPairToG intPairMul gMul
  apply g_ext <;> dsimp <;> push_cast <;> ring

private theorem intPairToG_add (x y : ℤ × ℤ) :
    intPairToG (intPairAdd x y) = gAdd (intPairToG x) (intPairToG y) := by
  unfold intPairToG intPairAdd gAdd
  apply g_ext <;> dsimp <;> push_cast <;> ring

private theorem gammaMat_eq_single (μ : Fin 10) (s t : Fin 32) :
    gammaMat μ s t =
      if s = toggleBit t ⟨μ.1 / 2, by omega⟩ then intPairToG (gammaCoeffInt μ t) else (0, 0) := by
  let k : Fin 5 := ⟨μ.1 / 2, by omega⟩
  unfold gammaMat aDag aAnn
  by_cases hpar : μ.1 % 2 = 0
  · rw [if_pos hpar]
    by_cases hst : s = toggleBit t k
    · rw [if_pos hst]
      unfold gammaCoeffInt intPairToG
      dsimp only
      rw [if_pos hpar, jwSign_eq_int]
      dsimp only [k] at hst ⊢
      cases hb : hasBit t ⟨μ.1 / 2, by omega⟩
      · simp [hst, gAdd, gOfRat]
      · simp [hst, gAdd, gOfRat]
    · rw [if_neg hst]
      have h1 : ¬(hasBit t k = false ∧ s = toggleBit t k) := fun h => hst h.2
      have h2 : ¬(hasBit t k = true ∧ s = toggleBit t k) := fun h => hst h.2
      rw [if_neg h1, if_neg h2, gAdd_zero]
  · rw [if_neg hpar]
    by_cases hst : s = toggleBit t k
    · rw [if_pos hst]
      unfold gammaCoeffInt intPairToG
      dsimp only
      rw [if_neg hpar, jwSign_eq_int]
      dsimp only [k] at hst ⊢
      cases hb : hasBit t ⟨μ.1 / 2, by omega⟩
      · simp [hst, gMul, gI, gSub, gOfRat]
      · simp [hst, gMul, gI, gSub, gOfRat]
    · rw [if_neg hst]
      have h1 : ¬(hasBit t k = false ∧ s = toggleBit t k) := fun h => hst h.2
      have h2 : ¬(hasBit t k = true ∧ s = toggleBit t k) := fun h => hst h.2
      rw [if_neg h1, if_neg h2]
      unfold gMul gSub gI; apply g_ext <;> dsimp <;> ring

private theorem sMatMul_gamma_left (μ : Fin 10) (M : SMat) (s t : Fin 32) :
    sMatMul (gammaMat μ) M s t =
      gMul (intPairToG (gammaCoeffInt μ (toggleBit s ⟨μ.1 / 2, by omega⟩)))
           (M (toggleBit s ⟨μ.1 / 2, by omega⟩) t) := by
  let k : Fin 5 := ⟨μ.1 / 2, by omega⟩
  unfold sMatMul
  rw [gSum_ext (g := fun u => if u = toggleBit s k then
      gMul (intPairToG (gammaCoeffInt μ u)) (M u t) else (0, 0)) (fun u => by
    rw [gammaMat_eq_single]
    by_cases hu : u = toggleBit s k
    · have hsu : s = toggleBit u k := by rw [hu, toggleBit_invol]
      rw [if_pos hsu, if_pos hu]
    · have hsu : s ≠ toggleBit u k := fun h => hu (by rw [h, toggleBit_invol])
      rw [if_neg hsu, if_neg hu, gZero_mul])]
  exact gSum_single (toggleBit s k) (fun u => gMul (intPairToG (gammaCoeffInt μ u)) (M u t))

private theorem sMatMul_gamma_right (M : SMat) (μ : Fin 10) (s t : Fin 32) :
    sMatMul M (gammaMat μ) s t =
      gMul (M s (toggleBit t ⟨μ.1 / 2, by omega⟩)) (intPairToG (gammaCoeffInt μ t)) := by
  let k : Fin 5 := ⟨μ.1 / 2, by omega⟩
  unfold sMatMul
  rw [gSum_ext (g := fun u => if u = toggleBit t k then
      gMul (M s u) (intPairToG (gammaCoeffInt μ t)) else (0, 0)) (fun u => by
    rw [gammaMat_eq_single]
    by_cases hu : u = toggleBit t k
    · rw [if_pos hu, if_pos hu]
    · rw [if_neg hu, if_neg hu, gMul_zero])]
  exact gSum_single (toggleBit t k) (fun u => gMul (M s u) (intPairToG (gammaCoeffInt μ t)))

private theorem gamma_pair_entry (μ ν : Fin 10) (s t : Fin 32) :
    sMatMul (gammaMat μ) (gammaMat ν) s t =
      if s = toggleBit (toggleBit t ⟨ν.1 / 2, by omega⟩) ⟨μ.1 / 2, by omega⟩ then
        intPairToG (intPairMul (gammaCoeffInt μ (toggleBit t ⟨ν.1 / 2, by omega⟩)) (gammaCoeffInt ν t))
      else (0, 0) := by
  rw [sMatMul_gamma_right, gammaMat_eq_single]
  by_cases h : s = toggleBit (toggleBit t ⟨ν.1 / 2, by omega⟩) ⟨μ.1 / 2, by omega⟩
  · rw [if_pos h, if_pos h, intPairToG_mul]
  · rw [if_neg h, if_neg h, gZero_mul]

private theorem toggleBit_comm (t : Fin 32) (k1 k2 : Fin 5) :
    toggleBit (toggleBit t k2) k1 = toggleBit (toggleBit t k1) k2 := by
  revert t k1 k2; decide

private theorem hasBit_toggleBit_eq (t : Fin 32) (k1 k2 : Fin 5) :
    hasBit (toggleBit t k2) k1 = if k1 = k2 then !hasBit t k1 else hasBit t k1 := by
  revert t k1 k2; decide

private theorem jwSignInt_toggleBit (t : Fin 32) (k1 k2 : Fin 5) :
    jwSignInt (toggleBit t k2) k1 = if k2.1 < k1.1 then -jwSignInt t k1 else jwSignInt t k1 := by
  revert t k1 k2; decide

private theorem jwSignInt_sq (t : Fin 32) (k : Fin 5) :
    jwSignInt t k * jwSignInt t k = 1 := by
  unfold jwSignInt; split_ifs <;> ring

private theorem gamma_anticomm_int :
    ∀ (μ ν : Fin 10) (t : Fin 32),
      intPairAdd
        (intPairMul (gammaCoeffInt μ (toggleBit t ⟨ν.1 / 2, by omega⟩)) (gammaCoeffInt ν t))
        (intPairMul (gammaCoeffInt ν (toggleBit t ⟨μ.1 / 2, by omega⟩)) (gammaCoeffInt μ t)) =
      if μ = ν then (2, 0) else (0, 0) := by
  intro μ ν t
  let k1 : Fin 5 := ⟨μ.1 / 2, by omega⟩
  let k2 : Fin 5 := ⟨ν.1 / 2, by omega⟩
  unfold gammaCoeffInt intPairAdd intPairMul
  dsimp only
  change intPairAdd
    (intPairMul
      (if μ.1 % 2 = 0 then (jwSignInt (toggleBit t k2) k1, 0)
       else (0, if hasBit (toggleBit t k2) k1 then -jwSignInt (toggleBit t k2) k1 else jwSignInt (toggleBit t k2) k1))
      (if ν.1 % 2 = 0 then (jwSignInt t k2, 0)
       else (0, if hasBit t k2 then -jwSignInt t k2 else jwSignInt t k2)))
    (intPairMul
      (if ν.1 % 2 = 0 then (jwSignInt (toggleBit t k1) k2, 0)
       else (0, if hasBit (toggleBit t k1) k2 then -jwSignInt (toggleBit t k1) k2 else jwSignInt (toggleBit t k1) k2))
      (if μ.1 % 2 = 0 then (jwSignInt t k1, 0)
       else (0, if hasBit t k1 then -jwSignInt t k1 else jwSignInt t k1))) =
    if μ = ν then (2, 0) else (0, 0)
  rw [jwSignInt_toggleBit t k1 k2, jwSignInt_toggleBit t k2 k1,
      hasBit_toggleBit_eq t k1 k2, hasBit_toggleBit_eq t k2 k1]
  unfold intPairAdd intPairMul
  by_cases hk : k1 = k2
  · have hlt : ¬(k2.1 < k2.1) := Nat.lt_irrefl _
    have hsq := jwSignInt_sq t k2
    by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0
    · have heq : μ = ν := Fin.ext (by have := congrArg Fin.val hk; dsimp [k1, k2] at this; omega)
      simp only [hk, hlt, hν, heq, ite_true, ite_false]
      apply Prod.ext <;> dsimp
      · rw [hsq]; ring
      · ring
    · have hne : μ ≠ ν := fun h => hν (by rw [← h]; exact hμ)
      simp only [hk, hlt, hμ, hν, hne, ite_true, ite_false]
      cases hasBit t k2 <;> (apply Prod.ext <;> dsimp <;> ring)
    · have hne : μ ≠ ν := fun h => hμ (by rw [h]; exact hν)
      simp only [hk, hlt, hμ, hν, hne, ite_true, ite_false]
      cases hasBit t k2 <;> (apply Prod.ext <;> dsimp <;> ring)
    · have heq : μ = ν := Fin.ext (by have := congrArg Fin.val hk; dsimp [k1, k2] at this; omega)
      simp only [hk, hlt, hν, heq, ite_true, ite_false]
      cases hasBit t k2 <;> (apply Prod.ext <;> dsimp)
      · calc (0 : ℤ) - -jwSignInt t k2 * jwSignInt t k2 + (0 - -jwSignInt t k2 * jwSignInt t k2)
            = 2 * (jwSignInt t k2 * jwSignInt t k2) := by ring
          _ = 2 := by rw [hsq]; ring
      · ring
      · calc (0 : ℤ) - jwSignInt t k2 * -jwSignInt t k2 + (0 - jwSignInt t k2 * -jwSignInt t k2)
            = 2 * (jwSignInt t k2 * jwSignInt t k2) := by ring
          _ = 2 := by rw [hsq]; ring
      · ring
  · have hne : μ ≠ ν := fun h => hk (Fin.ext (by dsimp [k1, k2]; rw [h]))
    have hk' : k2 ≠ k1 := Ne.symm hk
    have hlt_or : k2.1 < k1.1 ∨ k1.1 < k2.1 := by
      have : k1.1 ≠ k2.1 := fun h => hk (Fin.ext h); omega
    rcases hlt_or with hlt | hlt
    · have hnot : ¬(k1.1 < k2.1) := by omega
      by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0 <;>
        simp only [hk, hk', hne, hlt, hnot, hμ, hν, ite_true, ite_false]
      · apply Prod.ext <;> dsimp <;> ring
      · cases hasBit t k2 <;> (apply Prod.ext <;> dsimp <;> ring)
      · cases hasBit t k1 <;> (apply Prod.ext <;> dsimp <;> ring)
      · cases hasBit t k1 <;> cases hasBit t k2 <;> (apply Prod.ext <;> dsimp <;> ring)
    · have hnot : ¬(k2.1 < k1.1) := by omega
      by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0 <;>
        simp only [hk, hk', hne, hlt, hnot, hμ, hν, ite_true, ite_false]
      · apply Prod.ext <;> dsimp <;> ring
      · cases hasBit t k2 <;> (apply Prod.ext <;> dsimp <;> ring)
      · cases hasBit t k1 <;> (apply Prod.ext <;> dsimp <;> ring)
      · cases hasBit t k1 <;> cases hasBit t k2 <;> (apply Prod.ext <;> dsimp <;> ring)

private theorem gamma_anticomm (μ ν : Fin 10) (s t : Fin 32) :
    gAdd (sMatMul (gammaMat μ) (gammaMat ν) s t) (sMatMul (gammaMat ν) (gammaMat μ) s t) =
      if μ = ν then gMul (2, 0) (sMatId s t) else (0, 0) := by
  rw [gamma_pair_entry, gamma_pair_entry]
  rw [toggleBit_comm t ⟨ν.1 / 2, by omega⟩ ⟨μ.1 / 2, by omega⟩]
  by_cases hst : s = toggleBit (toggleBit t ⟨ν.1 / 2, by omega⟩) ⟨μ.1 / 2, by omega⟩
  · rw [if_pos hst, if_pos hst, ← intPairToG_add, gamma_anticomm_int μ ν t]
    by_cases hμν : μ = ν
    · rw [if_pos hμν, if_pos hμν]
      have hst' : s = t := by
        rw [hst, hμν, toggleBit_invol]
      unfold sMatId; rw [if_pos hst', gMul_one]; rfl
    · rw [if_neg hμν, if_neg hμν]; rfl
  · rw [if_neg hst, if_neg hst, gAdd_zero]
    by_cases hμν : μ = ν
    · rw [if_pos hμν]
      have hne : s ≠ t := by
        intro h; apply hst; rw [h, hμν, toggleBit_invol]
      unfold sMatId; rw [if_neg hne, gMul_zero]
    · rw [if_neg hμν]

private theorem gamma_sq (μ : Fin 10) :
    sMatMul (gammaMat μ) (gammaMat μ) = sMatId := by
  funext s t
  have h := gamma_anticomm μ μ s t
  rw [if_pos rfl] at h
  apply g_ext
  · have h1 := congrArg Prod.fst h; unfold gAdd gMul at h1; dsimp at h1
    calc (sMatMul (gammaMat μ) (gammaMat μ) s t).1
        = ((sMatMul (gammaMat μ) (gammaMat μ) s t).1 + (sMatMul (gammaMat μ) (gammaMat μ) s t).1) / 2 := by ring
      _ = (2 * (sMatId s t).1 - 0 * (sMatId s t).2) / 2 := by rw [h1]
      _ = (sMatId s t).1 := by ring
  · have h2 := congrArg Prod.snd h; unfold gAdd gMul at h2; dsimp at h2
    calc (sMatMul (gammaMat μ) (gammaMat μ) s t).2
        = ((sMatMul (gammaMat μ) (gammaMat μ) s t).2 + (sMatMul (gammaMat μ) (gammaMat μ) s t).2) / 2 := by ring
      _ = (2 * (sMatId s t).2 + 0 * (sMatId s t).1) / 2 := by rw [h2]
      _ = (sMatId s t).2 := by ring

private theorem gamma_anticomm_ne {μ ν : Fin 10} (hne : μ ≠ ν) :
    sMatMul (gammaMat μ) (gammaMat ν) = fun s t => gNeg (sMatMul (gammaMat ν) (gammaMat μ) s t) := by
  funext s t
  have h := gamma_anticomm μ ν s t
  rw [if_neg hne] at h
  apply g_ext
  · have h1 := congrArg Prod.fst h; unfold gAdd at h1; unfold gNeg; dsimp at h1 ⊢
    calc (sMatMul (gammaMat μ) (gammaMat ν) s t).1
        = ((sMatMul (gammaMat μ) (gammaMat ν) s t).1 + (sMatMul (gammaMat ν) (gammaMat μ) s t).1) -
          (sMatMul (gammaMat ν) (gammaMat μ) s t).1 := by ring
      _ = 0 - (sMatMul (gammaMat ν) (gammaMat μ) s t).1 := by rw [h1]
      _ = -(sMatMul (gammaMat ν) (gammaMat μ) s t).1 := by ring
  · have h2 := congrArg Prod.snd h; unfold gAdd at h2; unfold gNeg; dsimp at h2 ⊢
    calc (sMatMul (gammaMat μ) (gammaMat ν) s t).2
        = ((sMatMul (gammaMat μ) (gammaMat ν) s t).2 + (sMatMul (gammaMat ν) (gammaMat μ) s t).2) -
          (sMatMul (gammaMat ν) (gammaMat μ) s t).2 := by ring
      _ = 0 - (sMatMul (gammaMat ν) (gammaMat μ) s t).2 := by rw [h2]
      _ = -(sMatMul (gammaMat ν) (gammaMat μ) s t).2 := by ring

private theorem gamma_swap_eq (μ ν : Fin 10) (s t : Fin 32) :
    sMatMul (gammaMat ν) (gammaMat μ) s t =
      gSub (if μ = ν then gMul (2, 0) (sMatId s t) else (0, 0))
           (sMatMul (gammaMat μ) (gammaMat ν) s t) := by
  have h := gamma_anticomm μ ν s t
  apply g_ext
  · have h1 := congrArg Prod.fst h; unfold gAdd at h1; unfold gSub; dsimp at h1 ⊢
    calc (sMatMul (gammaMat ν) (gammaMat μ) s t).1
        = ((sMatMul (gammaMat μ) (gammaMat ν) s t).1 + (sMatMul (gammaMat ν) (gammaMat μ) s t).1) -
          (sMatMul (gammaMat μ) (gammaMat ν) s t).1 := by ring
      _ = (if μ = ν then gMul (2, 0) (sMatId s t) else (0, 0)).1 -
          (sMatMul (gammaMat μ) (gammaMat ν) s t).1 := by rw [h1]
  · have h2 := congrArg Prod.snd h; unfold gAdd at h2; unfold gSub; dsimp at h2 ⊢
    calc (sMatMul (gammaMat ν) (gammaMat μ) s t).2
        = ((sMatMul (gammaMat μ) (gammaMat ν) s t).2 + (sMatMul (gammaMat ν) (gammaMat μ) s t).2) -
          (sMatMul (gammaMat μ) (gammaMat ν) s t).2 := by ring
      _ = (if μ = ν then gMul (2, 0) (sMatId s t) else (0, 0)).2 -
          (sMatMul (gammaMat μ) (gammaMat ν) s t).2 := by rw [h2]

private theorem gamma_comm_triple (a b c : Fin 10) :
    sMatBracket (sMatMul (gammaMat a) (gammaMat b)) (gammaMat c) =
      fun s t => gSub
        (if b = c then gMul (2, 0) (gammaMat a s t) else (0, 0))
        (if a = c then gMul (2, 0) (gammaMat b s t) else (0, 0)) := by
  funext s t
  unfold sMatBracket
  have h1 : sMatMul (sMatMul (gammaMat a) (gammaMat b)) (gammaMat c) s t =
      sMatMul (gammaMat a) (sMatMul (gammaMat b) (gammaMat c)) s t := by
    rw [sMatMul_assoc]
  have h2 : sMatMul (gammaMat c) (sMatMul (gammaMat a) (gammaMat b)) s t =
      sMatMul (sMatMul (gammaMat c) (gammaMat a)) (gammaMat b) s t := by
    rw [sMatMul_assoc]
  have hbc : sMatMul (gammaMat b) (gammaMat c) =
      fun u v => gSub (if b = c then gMul (2, 0) (sMatId u v) else (0, 0))
                      (sMatMul (gammaMat c) (gammaMat b) u v) := by
    funext u v
    have h := gamma_swap_eq c b u v
    by_cases h' : b = c
    · rw [if_pos h'.symm] at h; rw [if_pos h']; exact h
    · rw [if_neg (Ne.symm h')] at h; rw [if_neg h']; exact h
  have hca : sMatMul (gammaMat c) (gammaMat a) =
      fun u v => gSub (if a = c then gMul (2, 0) (sMatId u v) else (0, 0))
                      (sMatMul (gammaMat a) (gammaMat c) u v) := by
    funext u v; exact gamma_swap_eq a c u v
  rw [h1, h2, hbc, hca, sMatMul_sub_right, sMatMul_sub_left]
  have hmid : sMatMul (gammaMat a) (sMatMul (gammaMat c) (gammaMat b)) s t =
      sMatMul (sMatMul (gammaMat a) (gammaMat c)) (gammaMat b) s t := by
    rw [sMatMul_assoc]
  rw [hmid]
  have hL : sMatMul (gammaMat a) (fun u v => if b = c then gMul (2, 0) (sMatId u v) else (0, 0)) s t =
      if b = c then gMul (2, 0) (gammaMat a s t) else (0, 0) := by
    by_cases h : b = c
    · rw [if_pos h]
      have heq : (fun u v => if b = c then gMul (2, 0) (sMatId u v) else (0, 0)) =
          (fun u v => gMul (2, 0) (sMatId u v)) := by funext u v; rw [if_pos h]
      rw [heq, sMatMul_smul_right, sMatMul_id_right]
    · rw [if_neg h]
      unfold sMatMul
      rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by dsimp only; rw [if_neg h, gMul_zero]), gSum_zero]
  have hR : sMatMul (fun u v => if a = c then gMul (2, 0) (sMatId u v) else (0, 0)) (gammaMat b) s t =
      if a = c then gMul (2, 0) (gammaMat b s t) else (0, 0) := by
    by_cases h : a = c
    · rw [if_pos h]
      have heq : (fun u v => if a = c then gMul (2, 0) (sMatId u v) else (0, 0)) =
          (fun u v => gMul (2, 0) (sMatId u v)) := by funext u v; rw [if_pos h]
      rw [heq, sMatMul_smul_left, sMatMul_id_left]
    · rw [if_neg h]
      unfold sMatMul
      rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by dsimp only; rw [if_neg h, gZero_mul]), gSum_zero]
  rw [hL, hR]
  apply g_ext <;> unfold gSub <;> dsimp <;> ring

private theorem gamma_comm_quad (a b c d : Fin 10) (s t : Fin 32) :
    sMatBracket (sMatMul (gammaMat a) (gammaMat b)) (sMatMul (gammaMat c) (gammaMat d)) s t =
      gMul (2, 0) (gSub
        (gAdd (if b = c then sMatMul (gammaMat a) (gammaMat d) s t else (0, 0))
              (if b = d then sMatMul (gammaMat c) (gammaMat a) s t else (0, 0)))
        (gAdd (if a = c then sMatMul (gammaMat b) (gammaMat d) s t else (0, 0))
              (if a = d then sMatMul (gammaMat c) (gammaMat b) s t else (0, 0)))) := by
  have hleib : sMatBracket (sMatMul (gammaMat a) (gammaMat b)) (sMatMul (gammaMat c) (gammaMat d)) s t =
      gAdd (sMatMul (sMatBracket (sMatMul (gammaMat a) (gammaMat b)) (gammaMat c)) (gammaMat d) s t)
           (sMatMul (gammaMat c) (sMatBracket (sMatMul (gammaMat a) (gammaMat b)) (gammaMat d)) s t) := by
    unfold sMatBracket
    rw [sMatMul_sub_left, sMatMul_sub_right]; simp only [sMatMul_assoc]
    apply g_ext <;> unfold gAdd gSub <;> dsimp <;> ring
  rw [hleib, gamma_comm_triple a b c, gamma_comm_triple a b d, sMatMul_sub_left, sMatMul_sub_right]
  have h1 : sMatMul (fun u v => if b = c then gMul (2, 0) (gammaMat a u v) else (0, 0)) (gammaMat d) s t =
      gMul (2, 0) (if b = c then sMatMul (gammaMat a) (gammaMat d) s t else (0, 0)) := by
    by_cases h : b = c
    · rw [if_pos h]
      have heq : (fun u v => if b = c then gMul (2, 0) (gammaMat a u v) else (0, 0)) =
          (fun u v => gMul (2, 0) (gammaMat a u v)) := by funext u v; rw [if_pos h]
      rw [heq, sMatMul_smul_left]
    · rw [if_neg h, gMul_zero]
      unfold sMatMul
      rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by dsimp only; rw [if_neg h, gZero_mul]), gSum_zero]
  have h2 : sMatMul (fun u v => if a = c then gMul (2, 0) (gammaMat b u v) else (0, 0)) (gammaMat d) s t =
      gMul (2, 0) (if a = c then sMatMul (gammaMat b) (gammaMat d) s t else (0, 0)) := by
    by_cases h : a = c
    · rw [if_pos h]
      have heq : (fun u v => if a = c then gMul (2, 0) (gammaMat b u v) else (0, 0)) =
          (fun u v => gMul (2, 0) (gammaMat b u v)) := by funext u v; rw [if_pos h]
      rw [heq, sMatMul_smul_left]
    · rw [if_neg h, gMul_zero]
      unfold sMatMul
      rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by dsimp only; rw [if_neg h, gZero_mul]), gSum_zero]
  have h3 : sMatMul (gammaMat c) (fun u v => if b = d then gMul (2, 0) (gammaMat a u v) else (0, 0)) s t =
      gMul (2, 0) (if b = d then sMatMul (gammaMat c) (gammaMat a) s t else (0, 0)) := by
    by_cases h : b = d
    · rw [if_pos h]
      have heq : (fun u v => if b = d then gMul (2, 0) (gammaMat a u v) else (0, 0)) =
          (fun u v => gMul (2, 0) (gammaMat a u v)) := by funext u v; rw [if_pos h]
      rw [heq, sMatMul_smul_right]
    · rw [if_neg h, gMul_zero]
      unfold sMatMul
      rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by dsimp only; rw [if_neg h, gMul_zero]), gSum_zero]
  have h4 : sMatMul (gammaMat c) (fun u v => if a = d then gMul (2, 0) (gammaMat b u v) else (0, 0)) s t =
      gMul (2, 0) (if a = d then sMatMul (gammaMat c) (gammaMat b) s t else (0, 0)) := by
    by_cases h : a = d
    · rw [if_pos h]
      have heq : (fun u v => if a = d then gMul (2, 0) (gammaMat b u v) else (0, 0)) =
          (fun u v => gMul (2, 0) (gammaMat b u v)) := by funext u v; rw [if_pos h]
      rw [heq, sMatMul_smul_right]
    · rw [if_neg h, gMul_zero]
      unfold sMatMul
      rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by dsimp only; rw [if_neg h, gMul_zero]), gSum_zero]
  rw [h1, h2, h3, h4]
  apply g_ext <;> unfold gMul gAdd gSub <;> dsimp <;> ring

/-! ### Section 3: Proof of `Part1` -/

private theorem rhoSpin_preservesChirality (A : Mat10) :
    PreservesChirality (rhoSpin A) := by
  intro s t hpar
  unfold rhoSpin
  have h0 : ∀ μ ν : Fin 10, sMatMul (gammaMat μ) (gammaMat ν) s t = (0, 0) := by
    intro μ ν
    rw [gamma_pair_entry]
    rw [if_neg]
    intro hst
    have hp1 := bitCount_toggleBit_parity t ⟨ν.1 / 2, by omega⟩
    have hp2 := bitCount_toggleBit_parity (toggleBit t ⟨ν.1 / 2, by omega⟩) ⟨μ.1 / 2, by omega⟩
    rw [← hst] at hp2
    unfold isEvenSpinor at hpar
    by_cases ht : bitCount t % 2 = 0
    · have h1 : ¬(bitCount (toggleBit t ⟨ν.1 / 2, by omega⟩) % 2 = 0) := fun hc => hp1.mp hc ht
      have h2 : bitCount s % 2 = 0 := hp2.mpr h1
      exact hpar.mp h2 ht
    · have h1 : bitCount (toggleBit t ⟨ν.1 / 2, by omega⟩) % 2 = 0 := hp1.mpr ht
      have h2 : ¬(bitCount s % 2 = 0) := fun hc => hp2.mp hc h1
      exact h2 (hpar.mpr ht)
  rw [gSum_ext (g := fun _ => (0, 0)) (fun μ => by
    rw [gSum_ext (g := fun _ => (0, 0)) (fun ν => by rw [h0 μ ν, gMul_zero]), gSum_zero])]
  rw [gSum_zero, gMul_zero]

private theorem sMatBracket_rhoSpin (A B : Mat10) (hA : IsSo10 A) (_hB : IsSo10 B) :
    sMatBracket (rhoSpin A) (rhoSpin B) = rhoSpin (mat10Bracket A B) := by
  funext s t
  have hmul_ab : ∀ (M N : Mat10), sMatMul (rhoSpin M) (rhoSpin N) s t =
      gMul (1 / 16, 0)
        (gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
          gMul (gOfRat (M a b * N c d))
            (sMatMul (sMatMul (gammaMat a) (gammaMat b))
                     (sMatMul (gammaMat c) (gammaMat d)) s t)))))) := by
    intro M N
    change gSum 32 (fun u => gMul (rhoSpin M s u) (rhoSpin N u t)) = _
    unfold rhoSpin
    have hfactor : ∀ u,
        gMul (gMul (1 / 4, 0) (gSum 10 (fun a => gSum 10 (fun b =>
            gMul (gOfRat (M a b)) (sMatMul (gammaMat a) (gammaMat b) s u)))))
             (gMul (1 / 4, 0) (gSum 10 (fun c => gSum 10 (fun d =>
            gMul (gOfRat (N c d)) (sMatMul (gammaMat c) (gammaMat d) u t))))) =
        gMul (1 / 16, 0)
          (gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
            gMul (gOfRat (M a b * N c d))
              (gMul (sMatMul (gammaMat a) (gammaMat b) s u)
                    (sMatMul (gammaMat c) (gammaMat d) u t))))))) := by
      intro u
      have h16 : gMul (1 / 4, 0) (1 / 4, 0) = (1 / 16, 0) := by
        apply g_ext <;> unfold gMul <;> dsimp <;> ring
      rw [← gMul_assoc, gMul_assoc (1 / 4, 0), gMul_comm _ (1 / 4, 0), ← gMul_assoc (1 / 4, 0), h16, gMul_assoc]
      apply congrArg (gMul (1 / 16, 0))
      rw [← gSum_mul_right]
      apply gSum_ext; intro a
      rw [← gSum_mul_right]
      apply gSum_ext; intro b
      rw [← gSum_mul_left]
      apply gSum_ext; intro c
      rw [← gSum_mul_left]
      apply gSum_ext; intro d
      rw [← gOfRat_mul]
      apply g_ext <;> unfold gMul <;> dsimp <;> ring
    rw [gSum_ext hfactor, gSum_mul_left]
    apply congrArg (gMul (1 / 16, 0))
    rw [gSum_swap]
    apply gSum_ext; intro a
    rw [gSum_swap]
    apply gSum_ext; intro b
    rw [gSum_swap]
    apply gSum_ext; intro c
    rw [gSum_swap]
    apply gSum_ext; intro d
    rw [gSum_mul_left]; rfl
  have hexp : sMatBracket (rhoSpin A) (rhoSpin B) s t =
      gMul (1 / 16, 0)
        (gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
          gMul (gOfRat (A a b * B c d))
            (sMatBracket (sMatMul (gammaMat a) (gammaMat b))
                         (sMatMul (gammaMat c) (gammaMat d)) s t)))))) := by
    unfold sMatBracket
    rw [hmul_ab A B, hmul_ab B A]
    have hswap :
        gSum 10 (fun c => gSum 10 (fun d => gSum 10 (fun a => gSum 10 (fun b =>
          gMul (gOfRat (B c d * A a b))
            (sMatMul (sMatMul (gammaMat c) (gammaMat d))
                     (sMatMul (gammaMat a) (gammaMat b)) s t))))) =
        gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
          gMul (gOfRat (A a b * B c d))
            (sMatMul (sMatMul (gammaMat c) (gammaMat d))
                     (sMatMul (gammaMat a) (gammaMat b)) s t))))) := by
      rw [gSum_swap]
      conv_lhs =>
        arg 2; ext d
        rw [gSum_swap]
      rw [gSum_swap]
      apply gSum_ext; intro a
      conv_lhs =>
        arg 2; ext d
        rw [gSum_swap]
      rw [gSum_swap]
      apply gSum_ext; intro b
      rw [gSum_swap]
      apply gSum_ext; intro c
      apply gSum_ext; intro d
      rw [mul_comm]
    rw [hswap, gSub_eq_add_neg, ← gMul_neg_right, ← gMul_add, ← gSum_neg, ← gSum_add]
    apply congrArg (gMul (1 / 16, 0))
    apply gSum_ext; intro a
    rw [← gSum_neg, ← gSum_add]
    apply gSum_ext; intro b
    rw [← gSum_neg, ← gSum_add]
    apply gSum_ext; intro c
    rw [← gSum_neg, ← gSum_add]
    apply gSum_ext; intro d
    rw [← gMul_neg_right, ← gMul_add, ← gSub_eq_add_neg]
  rw [hexp]
  have hratSum : ∀ (f : Fin 10 → ℚ), gSum 10 (fun i => gOfRat (f i)) = gOfRat (qSum 10 f) := gSum_gOfRat
  have hstep : ∀ a b c d,
      gMul (gOfRat (A a b * B c d))
        (sMatBracket (sMatMul (gammaMat a) (gammaMat b))
                     (sMatMul (gammaMat c) (gammaMat d)) s t) =
      gMul (2, 0)
        (gAdd
          (gAdd
            (if b = c then gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat a) (gammaMat d) s t) else (0, 0))
            (if b = d then gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat c) (gammaMat a) s t) else (0, 0)))
          (gAdd
            (if a = c then gNeg (gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat b) (gammaMat d) s t)) else (0, 0))
            (if a = d then gNeg (gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat c) (gammaMat b) s t)) else (0, 0)))) := by
    intro a b c d
    rw [gamma_comm_quad]
    have hite : ∀ (P : Prop) [Decidable P] (x y : G),
        gMul x (if P then y else (0, 0)) = if P then gMul x y else (0, 0) := by
      intro P _ x y; by_cases h : P <;> [rw [if_pos h, if_pos h]; rw [if_neg h, if_neg h, gMul_zero]]
    have hneg_ite : ∀ (P : Prop) [Decidable P] (x : G),
        gNeg (if P then x else (0, 0)) = if P then gNeg x else (0, 0) := by
      intro P _ x; by_cases h : P
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; rfl
    rw [← gMul_assoc, gMul_comm _ (2, 0), gMul_assoc]
    congr 1
    rw [gSub_eq_add_neg, gNeg_add, gMul_add, gMul_add, gMul_add, gMul_neg_right, gMul_neg_right]
    rw [hite, hite, hite, hite, hneg_ite, hneg_ite]
  rw [gSum_ext (fun a => gSum_ext (fun b => gSum_ext (fun c => gSum_ext (fun d => hstep a b c d))))]
  rw [gSum_ext (fun a => gSum_ext (fun b => gSum_ext (fun c => gSum_mul_left _ _)))]
  rw [gSum_ext (fun a => gSum_ext (fun b => gSum_mul_left _ _))]
  rw [gSum_ext (fun a => gSum_mul_left _ _)]
  rw [gSum_mul_left]
  simp only [gSum_add]
  have hT1 :
      gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
        if b = c then gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat a) (gammaMat d) s t) else (0, 0))))) =
      gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (mat10Mul A B μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t))) := by
    apply gSum_ext; intro a
    conv_lhs =>
      arg 2; ext b
      rw [gSum_swap]
      arg 2; ext d
      rw [gSum_single_symm b (fun c => gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat a) (gammaMat d) s t))]
    rw [gSum_swap]
    apply gSum_ext; intro d
    rw [gSum_mul_right, hratSum]; rfl
  have hT2 :
      gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
        if b = d then gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat c) (gammaMat a) s t) else (0, 0))))) =
      gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (-(mat10Mul B A μ ν))) (sMatMul (gammaMat μ) (gammaMat ν) s t))) := by
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext c
      rw [gSum_single_symm b (fun d => gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat c) (gammaMat a) s t))]
    conv_lhs =>
      arg 2; ext a
      rw [gSum_swap]
    rw [gSum_swap]
    apply gSum_ext; intro c
    apply gSum_ext; intro a
    have hrew : ∀ b, gMul (gOfRat (A a b * B c b)) (sMatMul (gammaMat c) (gammaMat a) s t) =
        gMul (gOfRat (-(B c b * A b a))) (sMatMul (gammaMat c) (gammaMat a) s t) := by
      intro b; rw [hA b a]; congr 1; unfold gOfRat; exact Prod.ext (by dsimp; ring) rfl
    rw [gSum_ext hrew, gSum_mul_right, hratSum]
    congr 1
    unfold gOfRat mat10Mul
    rw [qSum_neg]
  have hT3 :
      gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
        if a = c then gNeg (gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat b) (gammaMat d) s t)) else (0, 0))))) =
      gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (mat10Mul A B μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t))) := by
    conv_lhs =>
      arg 2; ext a; arg 2; ext b
      rw [gSum_swap]
      arg 2; ext d
      rw [gSum_single_symm a (fun c => gNeg (gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat b) (gammaMat d) s t)))]
    rw [gSum_swap]
    apply gSum_ext; intro b
    rw [gSum_swap]
    apply gSum_ext; intro d
    have hrew : ∀ a, gNeg (gMul (gOfRat (A a b * B a d)) (sMatMul (gammaMat b) (gammaMat d) s t)) =
        gMul (gOfRat (A b a * B a d)) (sMatMul (gammaMat b) (gammaMat d) s t) := by
      intro a
      rw [← gMul_neg_left, gOfRat_neg, hA b a]
      congr 1; unfold gOfRat; apply g_ext <;> (dsimp; try ring)
    rw [gSum_ext hrew, gSum_mul_right, hratSum]; rfl
  have hT4 :
      gSum 10 (fun a => gSum 10 (fun b => gSum 10 (fun c => gSum 10 (fun d =>
        if a = d then gNeg (gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat c) (gammaMat b) s t)) else (0, 0))))) =
      gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (-(mat10Mul B A μ ν))) (sMatMul (gammaMat μ) (gammaMat ν) s t))) := by
    conv_lhs =>
      arg 2; ext a; arg 2; ext b; arg 2; ext c
      rw [gSum_single_symm a (fun d => gNeg (gMul (gOfRat (A a b * B c d)) (sMatMul (gammaMat c) (gammaMat b) s t)))]
    conv_lhs =>
      arg 2; ext a
      rw [gSum_swap]
    rw [gSum_swap]
    apply gSum_ext; intro c
    rw [gSum_swap]
    apply gSum_ext; intro b
    have hrew : ∀ a, gNeg (gMul (gOfRat (A a b * B c a)) (sMatMul (gammaMat c) (gammaMat b) s t)) =
        gMul (gOfRat (-(B c a * A a b))) (sMatMul (gammaMat c) (gammaMat b) s t) := by
      intro a
      rw [← gMul_neg_left, gOfRat_neg]
      congr 1; unfold gOfRat; apply g_ext <;> (dsimp; try ring)
    rw [gSum_ext hrew, gSum_mul_right, hratSum]
    congr 1
    unfold gOfRat mat10Mul
    rw [qSum_neg]
  rw [hT1, hT2, hT3, hT4]
  have hcombine :
      gAdd
        (gSum 10 (fun μ => gSum 10 (fun ν => gMul (gOfRat (mat10Mul A B μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t))))
        (gSum 10 (fun μ => gSum 10 (fun ν => gMul (gOfRat (-(mat10Mul B A μ ν))) (sMatMul (gammaMat μ) (gammaMat ν) s t)))) =
      gSum 10 (fun μ => gSum 10 (fun ν => gMul (gOfRat (mat10Bracket A B μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t))) := by
    rw [← gSum_add]
    apply gSum_ext; intro μ
    rw [← gSum_add]
    apply gSum_ext; intro ν
    rw [← gAdd_mul, gOfRat_add]
    congr 1; unfold gOfRat mat10Bracket; exact Prod.ext (by dsimp; ring) rfl
  rw [hcombine]
  unfold rhoSpin
  apply g_ext <;> unfold gMul gAdd <;> dsimp <;> ring

/-! #### Faithfulness of `rhoSpin` on `16_+` -/

private theorem rhoSpin_sub (A B : Mat10) (s t : Fin 32) :
    rhoSpin (fun μ ν => A μ ν - B μ ν) s t = gSub (rhoSpin A s t) (rhoSpin B s t) := by
  unfold rhoSpin
  rw [gSub_eq_add_neg, ← gMul_neg_right, ← gMul_add, ← gSum_neg, ← gSum_add]
  apply congrArg (gMul (1 / 4, 0))
  apply gSum_ext; intro μ
  rw [← gSum_neg, ← gSum_add]
  apply gSum_ext; intro ν
  rw [← gMul_neg_left, ← gAdd_mul, gOfRat_neg, gOfRat_add]
  congr 1; unfold gOfRat; apply g_ext <;> (dsimp; try ring)

private theorem rhoSpin_even_diag_entry (D : Mat10) (hD : IsSo10 D) (s : Fin 32) :
    rhoSpin D s s =
      gMul (0, 1 / 2)
        (gSum 5 (fun k => gOfRat ((if hasBit s k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩))) := by
  unfold rhoSpin
  rw [gSum_10_split]
  have hinner : ∀ p : Fin 5,
      gAdd
        (gSum 10 (fun ν => gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ν) s s)))
        (gSum 10 (fun ν => gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ν) s s))) =
      gMul (0, 2) (gOfRat ((if hasBit s p then -1 else 1) * D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩)) := by
    intro p
    have hdiag0 : ∀ μ : Fin 10, D μ μ = 0 := by
      intro μ; have h := hD μ μ
      calc D μ μ = (D μ μ + D μ μ) / 2 := by ring
        _ = (D μ μ + -D μ μ) / 2 := by rw [← h]
        _ = 0 := by ring
    have hkill : ∀ (μ ν : Fin 10), μ.1 / 2 ≠ ν.1 / 2 →
        sMatMul (gammaMat μ) (gammaMat ν) s s = (0, 0) := by
      intro μ ν hne
      rw [gamma_pair_entry, if_neg]
      have hdiff : ∀ (a : Fin 32) (k1 k2 : Fin 5), k1 ≠ k2 → toggleBit (toggleBit a k2) k1 ≠ a := by
        decide
      intro heq
      exact hdiff s ⟨μ.1 / 2, by omega⟩ ⟨ν.1 / 2, by omega⟩ (fun h => hne (congrArg Fin.val h)) heq.symm
    have hval01 : ∀ (a : Fin 32) (k : Fin 5),
        sMatMul (gammaMat ⟨2 * k.1, by omega⟩) (gammaMat ⟨2 * k.1 + 1, by omega⟩) a a =
          (0, if hasBit a k then -1 else 1) := by
      intro a k
      rw [gamma_pair_entry]
      have hint : ∀ (a : Fin 32) (k : Fin 5),
          (if a = toggleBit (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩) ⟨(2 * k.1) / 2, by omega⟩ then
            intPairMul (gammaCoeffInt ⟨2 * k.1, by omega⟩ (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩))
                       (gammaCoeffInt ⟨2 * k.1 + 1, by omega⟩ a)
          else (0, 0)) = (0, if hasBit a k then -1 else 1) := by decide
      have hc := congrArg intPairToG (hint a k)
      have hl : (if a = toggleBit (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩) ⟨(2 * k.1) / 2, by omega⟩ then
          intPairToG (intPairMul (gammaCoeffInt ⟨2 * k.1, by omega⟩ (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩))
                     (gammaCoeffInt ⟨2 * k.1 + 1, by omega⟩ a))
        else (0, 0)) =
        intPairToG (if a = toggleBit (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩) ⟨(2 * k.1) / 2, by omega⟩ then
          intPairMul (gammaCoeffInt ⟨2 * k.1, by omega⟩ (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩))
                     (gammaCoeffInt ⟨2 * k.1 + 1, by omega⟩ a)
        else (0, 0)) := by
        by_cases h1 : a = toggleBit (toggleBit a ⟨(2 * k.1 + 1) / 2, by omega⟩) ⟨(2 * k.1) / 2, by omega⟩ <;>
          [rw [if_pos h1, if_pos h1]; (rw [if_neg h1, if_neg h1]; rfl)]
      rw [hl, hc]
      unfold intPairToG
      cases hasBit a k <;> rfl
    have hval10 : sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * p.1, by omega⟩) s s =
        (0, if hasBit s p then 1 else -1) := by
      have hne : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ≠ ⟨2 * p.1, by omega⟩ := by
        intro h; have := congrArg Fin.val h; dsimp at this; omega
      rw [congrFun (congrFun (gamma_anticomm_ne hne) s) s, hval01]
      cases hasBit s p <;> (unfold gNeg; apply g_ext <;> dsimp <;> ring)
    have hsum_even :
        gSum 10 (fun ν => gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ν) s s)) =
        gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩)) (0, if hasBit s p then -1 else 1) := by
      rw [gSum_ext (g := fun ν => if ν = ⟨2 * p.1 + 1, by omega⟩ then
          gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ν) s s) else (0, 0)) (fun ν => by
        by_cases h1 : ν = ⟨2 * p.1 + 1, by omega⟩
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : ν = ⟨2 * p.1, by omega⟩
          · rw [h2, hdiag0]; unfold gOfRat; rw [gZero_mul]
          · rw [hkill ⟨2 * p.1, by omega⟩ ν (by
              intro heq; dsimp at heq
              have hν := ν.2
              have : ν.1 = 2 * p.1 ∨ ν.1 = 2 * p.1 + 1 := by omega
              rcases this with h' | h'
              · exact h2 (Fin.ext h')
              · exact h1 (Fin.ext h')), gMul_zero])]
      rw [gSum_single, hval01]
    have hsum_odd :
        gSum 10 (fun ν => gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ν) s s)) =
        gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩)) (0, if hasBit s p then 1 else -1) := by
      rw [gSum_ext (g := fun ν => if ν = ⟨2 * p.1, by omega⟩ then
          gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ν) s s) else (0, 0)) (fun ν => by
        by_cases h1 : ν = ⟨2 * p.1, by omega⟩
        · rw [if_pos h1]
        · rw [if_neg h1]
          by_cases h2 : ν = ⟨2 * p.1 + 1, by omega⟩
          · rw [h2, hdiag0]; unfold gOfRat; rw [gZero_mul]
          · rw [hkill ⟨2 * p.1 + 1, by omega⟩ ν (by
              intro heq; dsimp at heq
              have hν := ν.2
              have : ν.1 = 2 * p.1 ∨ ν.1 = 2 * p.1 + 1 := by omega
              rcases this with h' | h'
              · exact h1 (Fin.ext h')
              · exact h2 (Fin.ext h')), gMul_zero])]
      rw [gSum_single, hval10]
    rw [hsum_even, hsum_odd, hD ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩]
    cases hasBit s p <;> (apply g_ext <;> unfold gAdd gMul gOfRat <;> dsimp <;> ring)
  rw [gSum_ext hinner, gSum_mul_left, ← gMul_assoc]
  congr 1
  apply g_ext <;> unfold gMul <;> dsimp <;> ring

private theorem rhoSpin_offdiag_2bits (D : Mat10) (hD : IsSo10 D)
    (p q : Fin 5) (hpq : p ≠ q) (t : Fin 32) :
    let s := toggleBit (toggleBit t q) p
    rhoSpin D s t =
      gMul (1 / 2, 0)
        (gAdd
          (gAdd
            (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
            (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
          (gAdd
            (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
            (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))) := by
  intro s
  have hmatch : ∀ (a : Fin 32) (p q k1 k2 : Fin 5),
      p ≠ q → toggleBit (toggleBit a k2) k1 = toggleBit (toggleBit a q) p →
      (k1 = p ∧ k2 = q) ∨ (k1 = q ∧ k2 = p) := by
    intro a p q k1 k2 hpq heq
    have hbit : ∀ r : Fin 5, hasBit (toggleBit (toggleBit a k2) k1) r = hasBit (toggleBit (toggleBit a q) p) r :=
      fun r => congrArg (fun x => hasBit x r) heq
    have hp := hbit p
    have hq := hbit q
    rw [hasBit_toggleBit_eq, hasBit_toggleBit_eq, hasBit_toggleBit_eq, hasBit_toggleBit_eq,
        if_pos rfl, if_neg hpq] at hp
    rw [hasBit_toggleBit_eq, hasBit_toggleBit_eq, hasBit_toggleBit_eq, hasBit_toggleBit_eq,
        if_neg hpq.symm, if_pos rfl] at hq
    have hnot_eq : ∀ b : Bool, b ≠ !b := by decide
    by_cases h1 : p = k1
    · by_cases h2 : q = k2
      · exact Or.inl ⟨h1.symm, h2.symm⟩
      · exfalso
        rw [if_neg (fun h => hpq (h1.trans h.symm)), if_neg h2] at hq
        exact hnot_eq (hasBit a q) hq
    · by_cases h2 : p = k2
      · by_cases h3 : q = k1
        · exact Or.inr ⟨h3.symm, h2.symm⟩
        · exfalso
          rw [if_neg h3, if_neg (fun h => hpq (h2.trans h.symm))] at hq
          exact hnot_eq (hasBit a q) hq
      · exfalso
        rw [if_neg h1, if_neg h2] at hp
        exact hnot_eq (hasBit a p) hp
  have hzero : ∀ (μ ν : Fin 10),
      ¬((⟨μ.1 / 2, by omega⟩ = p ∧ ⟨ν.1 / 2, by omega⟩ = q) ∨
        (⟨μ.1 / 2, by omega⟩ = q ∧ ⟨ν.1 / 2, by omega⟩ = p)) →
      sMatMul (gammaMat μ) (gammaMat ν) s t = (0, 0) := by
    intro μ ν hne
    rw [gamma_pair_entry, if_neg]
    intro heq
    exact hne (hmatch t p q ⟨μ.1 / 2, by omega⟩ ⟨ν.1 / 2, by omega⟩ hpq heq.symm)
  unfold rhoSpin
  rw [gSum_10_split]
  have houter : ∀ r : Fin 5,
      gAdd
        (gSum 10 (fun ν => gMul (gOfRat (D ⟨2 * r.1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * r.1, by omega⟩) (gammaMat ν) s t)))
        (gSum 10 (fun ν => gMul (gOfRat (D ⟨2 * r.1 + 1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * r.1 + 1, by omega⟩) (gammaMat ν) s t))) =
      if r = p then
        gAdd
          (gAdd
            (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
            (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
          (gAdd
            (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
            (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
      else if r = q then
        gAdd
          (gAdd
            (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
            (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
          (gAdd
            (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
            (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
                  (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
      else (0, 0) := by
    intro r
    have hsplit_inner : ∀ (μ : Fin 10) (target : Fin 5),
        (∀ ν : Fin 10, (⟨ν.1 / 2, by omega⟩ : Fin 5) ≠ target →
          sMatMul (gammaMat μ) (gammaMat ν) s t = (0, 0)) →
        gSum 10 (fun ν => gMul (gOfRat (D μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t)) =
        gAdd
          (gMul (gOfRat (D μ ⟨2 * target.1, by omega⟩)) (sMatMul (gammaMat μ) (gammaMat ⟨2 * target.1, by omega⟩) s t))
          (gMul (gOfRat (D μ ⟨2 * target.1 + 1, by omega⟩)) (sMatMul (gammaMat μ) (gammaMat ⟨2 * target.1 + 1, by omega⟩) s t)) := by
      intro μ target hkill
      rw [gSum_10_split]
      rw [gSum_ext (g := fun u => if u = target then
          gAdd (gMul (gOfRat (D μ ⟨2 * u.1, by omega⟩)) (sMatMul (gammaMat μ) (gammaMat ⟨2 * u.1, by omega⟩) s t))
               (gMul (gOfRat (D μ ⟨2 * u.1 + 1, by omega⟩)) (sMatMul (gammaMat μ) (gammaMat ⟨2 * u.1 + 1, by omega⟩) s t))
          else (0, 0)) (fun u => by
        by_cases hu : u = target
        · rw [if_pos hu]
        · rw [if_neg hu]
          have h1 : (⟨(2 * u.1) / 2, by omega⟩ : Fin 5) ≠ target := by
            intro h; exact hu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          have h2 : (⟨(2 * u.1 + 1) / 2, by omega⟩ : Fin 5) ≠ target := by
            intro h; exact hu (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          rw [hkill _ h1, hkill _ h2, gMul_zero, gMul_zero, gAdd_zero])]
      exact gSum_single target _
    by_cases hrp : r = p
    · rw [if_pos hrp, hrp]
      rw [hsplit_inner ⟨2 * p.1, by omega⟩ q (fun ν hν => hzero _ _ (by
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hν h2
            · exact hpq (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)))),
          hsplit_inner ⟨2 * p.1 + 1, by omega⟩ q (fun ν hν => hzero _ _ (by
            rintro (⟨_, h2⟩ | ⟨h1, _⟩)
            · exact hν h2
            · exact hpq (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega))))]
    · rw [if_neg hrp]
      by_cases hrq : r = q
      · rw [if_pos hrq, hrq]
        rw [hsplit_inner ⟨2 * q.1, by omega⟩ p (fun ν hν => hzero _ _ (by
              rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hpq (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)).symm
              · exact hν h2)),
            hsplit_inner ⟨2 * q.1 + 1, by omega⟩ p (fun ν hν => hzero _ _ (by
              rintro (⟨h1, _⟩ | ⟨_, h2⟩)
              · exact hpq (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)).symm
              · exact hν h2))]
        have hflip : ∀ (μ ν : Fin 10), μ ≠ ν →
            gMul (gOfRat (D ν μ)) (sMatMul (gammaMat ν) (gammaMat μ) s t) =
            gMul (gOfRat (D μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s t) := by
          intro μ ν hne
          rw [hD μ ν, gamma_anticomm_ne (Ne.symm hne), ← gOfRat_neg, gMul_neg_left, gMul_neg_right]
          apply g_ext <;> unfold gNeg <;> dsimp <;> ring
        have hne00 : (⟨2 * p.1, by omega⟩ : Fin 10) ≠ ⟨2 * q.1, by omega⟩ := by
          intro h; exact hpq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hne01 : (⟨2 * p.1, by omega⟩ : Fin 10) ≠ ⟨2 * q.1 + 1, by omega⟩ := by
          intro h; exact hpq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hne10 : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ≠ ⟨2 * q.1, by omega⟩ := by
          intro h; exact hpq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        have hne11 : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) ≠ ⟨2 * q.1 + 1, by omega⟩ := by
          intro h; exact hpq (Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        rw [hflip _ _ hne00, hflip _ _ hne10, hflip _ _ hne01, hflip _ _ hne11]
        apply g_ext <;> unfold gAdd <;> dsimp <;> ring
      · rw [if_neg hrq]
        have hkill1 : ∀ ν : Fin 10, sMatMul (gammaMat ⟨2 * r.1, by omega⟩) (gammaMat ν) s t = (0, 0) :=
          fun ν => hzero _ _ (by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hrp (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega))
            · exact hrq (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)))
        have hkill2 : ∀ ν : Fin 10, sMatMul (gammaMat ⟨2 * r.1 + 1, by omega⟩) (gammaMat ν) s t = (0, 0) :=
          fun ν => hzero _ _ (by
            rintro (⟨h1, _⟩ | ⟨h1, _⟩)
            · exact hrp (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega))
            · exact hrq (Fin.ext (by have := congrArg Fin.val h1; dsimp at this; omega)))
        rw [gSum_ext (g := fun _ => (0, 0)) (fun ν => by rw [hkill1 ν, gMul_zero]), gSum_zero,
            gSum_ext (g := fun _ => (0, 0)) (fun ν => by rw [hkill2 ν, gMul_zero]), gSum_zero, gAdd_zero]
  rw [gSum_ext houter]
  -- Sum over r : Fin 5 has exactly two terms: r = p and r = q
  let B := gAdd
    (gAdd
      (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩))
            (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
      (gMul (gOfRat (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
            (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
    (gAdd
      (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩))
            (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
      (gMul (gOfRat (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩))
            (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
  have hsum2 : gSum 5 (fun r => if r = p then B else if r = q then B else (0, 0)) = gAdd B B := by
    have hsplit : ∀ r : Fin 5,
        (if r = p then B else if r = q then B else (0, 0)) =
        gAdd (if r = p then B else (0, 0)) (if r = q then B else (0, 0)) := by
      intro r
      by_cases h1 : r = p
      · have h2 : r ≠ q := fun h => hpq (h1.symm.trans h)
        rw [if_pos h1, if_pos h1, if_neg h2, gAdd_zero]
      · rw [if_neg h1, if_neg h1, gZero_add]
    rw [gSum_ext hsplit, gSum_add, gSum_single p (fun _ => B), gSum_single q (fun _ => B)]
  change gMul (1 / 4, 0) (gSum 5 (fun r => if r = p then B else if r = q then B else (0, 0))) = gMul (1 / 2, 0) B
  rw [hsum2]
  apply g_ext <;> unfold gMul gAdd <;> dsimp <;> ring

private theorem rhoSpin_even_inj (A B : Mat10) (hA : IsSo10 A) (hB : IsSo10 B)
    (heq : EqOnEven (rhoSpin A) (rhoSpin B)) : A = B := by
  let D : Mat10 := fun μ ν => A μ ν - B μ ν
  have hD : IsSo10 D := by
    intro μ ν; dsimp only [D]; rw [hA μ ν, hB μ ν]; ring
  have hD0 : EqOnEven (rhoSpin D) (fun _ _ => (0, 0)) := by
    intro s t hs ht
    rw [rhoSpin_sub, heq s t hs ht]
    apply g_ext <;> unfold gSub <;> dsimp <;> ring
  -- Step 1: Diagonal 2x2 blocks D (2p) (2p+1) = 0
  have hdiag_block : ∀ p : Fin 5, D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ = 0 := by
    have hpair : ∀ p q : Fin 5, p ≠ q →
        D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ +
        D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = 0 := by
      intro p q hpq
      let s0 : Fin 32 := 0
      let s1 : Fin 32 := toggleBit (toggleBit 0 q) p
      have hs0 : isEvenSpinor s0 := by unfold isEvenSpinor; decide
      have hs1 : isEvenSpinor s1 := by
        unfold isEvenSpinor
        have h := bitCount_toggleBit_parity 0 q
        have h' := bitCount_toggleBit_parity (toggleBit 0 q) p
        have h0 : bitCount 0 % 2 = 0 := rfl
        exact h'.mpr (fun hneg => h.mp hneg h0)
      have h0 := hD0 s0 s0 hs0 hs0
      have h1 := hD0 s1 s1 hs1 hs1
      rw [rhoSpin_even_diag_entry D hD s0] at h0
      rw [rhoSpin_even_diag_entry D hD s1] at h1
      have hsub : gSub (gSum 5 (fun k => gOfRat ((if hasBit s0 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)))
                       (gSum 5 (fun k => gOfRat ((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩))) = (0, 0) := by
        have hm0 : gSum 5 (fun k => gOfRat ((if hasBit s0 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)) = (0, 0) := by
          have := congrArg (gMul (0, -2)) h0
          rw [← gMul_assoc, gMul_zero] at this
          have h1 : gMul (0, -2) (0, 1 / 2) = (1, 0) := by apply g_ext <;> unfold gMul <;> dsimp <;> ring
          rw [h1, gOne_mul] at this
          exact this
        have hm1 : gSum 5 (fun k => gOfRat ((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)) = (0, 0) := by
          have := congrArg (gMul (0, -2)) h1
          rw [← gMul_assoc, gMul_zero] at this
          have h1' : gMul (0, -2) (0, 1 / 2) = (1, 0) := by apply g_ext <;> unfold gMul <;> dsimp <;> ring
          rw [h1', gOne_mul] at this
          exact this
        rw [hm0, hm1]; unfold gSub; apply g_ext <;> dsimp <;> ring
      have hdiff_bit : ∀ k : Fin 5,
          (if hasBit s0 k then (-1 : ℚ) else 1) - (if hasBit s1 k then -1 else 1) =
          if k = p ∨ k = q then 2 else 0 := by
        intro k
        have hb0 : hasBit s0 k = false := by revert k; decide
        have hb1 : ∀ (a b c : Fin 5), a ≠ b →
            hasBit (toggleBit (toggleBit 0 b) a) c = decide (c = a ∨ c = b) := by decide
        rw [hb0, hb1 p q k hpq]
        by_cases hk : k = p ∨ k = q
        · rw [if_pos hk, decide_eq_true hk]; dsimp; ring
        · rw [if_neg hk, decide_eq_false hk]; dsimp; ring
      have hsum_val :
          (gSub (gSum 5 (fun k => gOfRat ((if hasBit s0 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)))
                (gSum 5 (fun k => gOfRat ((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)))).1 =
          2 * (D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ + D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) := by
        rw [gSub_eq_add_neg, ← gSum_neg, ← gSum_add]
        have hterm : ∀ k : Fin 5,
            gAdd (gOfRat ((if hasBit s0 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩))
                 (gNeg (gOfRat ((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩))) =
            gAdd (if k = p then gOfRat (2 * D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩) else (0, 0))
                 (if k = q then gOfRat (2 * D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) else (0, 0)) := by
          intro k
          rw [gOfRat_neg, gOfRat_add]
          have hsub_k := hdiff_bit k
          by_cases hkp : k = p
          · have hkq : k ≠ q := fun h => hpq (hkp.symm.trans h)
            rw [if_pos (Or.inl hkp)] at hsub_k
            rw [if_pos hkp, if_neg hkq, gAdd_zero]
            subst hkp
            unfold gOfRat; apply g_ext
            · dsimp
              calc (if hasBit s0 k then (-1 : ℚ) else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ +
                   -((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)
                  = ((if hasBit s0 k then (-1 : ℚ) else 1) - (if hasBit s1 k then -1 else 1)) *
                    D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by ring
                _ = 2 * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by rw [hsub_k]
            · dsimp
          · by_cases hkq : k = q
            · rw [if_pos (Or.inr hkq)] at hsub_k
              rw [if_neg hkp, if_pos hkq, gZero_add]
              subst hkq
              unfold gOfRat; apply g_ext
              · dsimp
                calc (if hasBit s0 k then (-1 : ℚ) else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ +
                     -((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)
                    = ((if hasBit s0 k then (-1 : ℚ) else 1) - (if hasBit s1 k then -1 else 1)) *
                      D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by ring
                  _ = 2 * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by rw [hsub_k]
              · dsimp
            · rw [if_neg hkp, if_neg hkq, gAdd_zero]
              have hne : ¬(k = p ∨ k = q) := fun h => h.elim hkp hkq
              rw [if_neg hne] at hsub_k
              unfold gOfRat; apply g_ext <;> dsimp
              · calc (if hasBit s0 k then (-1 : ℚ) else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ +
                     -((if hasBit s1 k then -1 else 1) * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩)
                    = ((if hasBit s0 k then (-1 : ℚ) else 1) - (if hasBit s1 k then -1 else 1)) *
                      D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by ring
                  _ = 0 * D ⟨2 * k.1, by omega⟩ ⟨2 * k.1 + 1, by omega⟩ := by rw [hsub_k]
                  _ = 0 := by ring
        rw [gSum_ext hterm, gSum_add, gSum_single p _, gSum_single q _]
        unfold gAdd gOfRat; dsimp; ring
      have h0' := congrArg Prod.fst hsub
      rw [hsum_val] at h0'
      calc D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ + D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
          = (2 * (D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ + D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩)) / 2 := by ring
        _ = 0 / 2 := by rw [h0']
        _ = 0 := by ring
    intro p
    -- Pick two distinct indices q, r distinct from p
    let q : Fin 5 := ⟨(p.1 + 1) % 5, Nat.mod_lt _ (by omega)⟩
    let r : Fin 5 := ⟨(p.1 + 2) % 5, Nat.mod_lt _ (by omega)⟩
    have hpq : p ≠ q := fun h => by have := congrArg Fin.val h; dsimp [q] at this; have := p.2; omega
    have hpr : p ≠ r := fun h => by have := congrArg Fin.val h; dsimp [r] at this; have := p.2; omega
    have hqr : q ≠ r := fun h => by have := congrArg Fin.val h; dsimp [q, r] at this; have := p.2; omega
    have h1 := hpair p q hpq
    have h2 := hpair p r hpr
    have h3 := hpair q r hqr
    calc D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩
        = ((D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ + D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) +
           (D ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩ + D ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩) -
           (D ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ + D ⟨2 * r.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩)) / 2 := by ring
      _ = (0 + 0 - 0) / 2 := by rw [h1, h2, h3]
      _ = 0 := by ring
  -- Step 2: Off-diagonal 2x2 blocks for p ≠ q
  have hoff_block : ∀ p q : Fin 5, p ≠ q →
      D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩ = 0 ∧
      D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = 0 ∧
      D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩ = 0 ∧
      D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = 0 := by
    intro p q hpq
    -- Pick t1 = 0 (both p,q unset) and t2 = toggleBit (toggleBit 0 r) q (p unset, q set)
    let r : Fin 5 := ⟨if p.1 ≠ 0 ∧ q.1 ≠ 0 then 0 else if p.1 ≠ 1 ∧ q.1 ≠ 1 then 1 else 2, by split_ifs <;> omega⟩
    have hrp : r ≠ p := by
      intro h; have := congrArg Fin.val h; dsimp [r] at this
      split_ifs at this <;> omega
    have hrq : r ≠ q := by
      intro h; have := congrArg Fin.val h; dsimp [r] at this
      split_ifs at this <;> omega
    let t1 : Fin 32 := 0
    let s1 : Fin 32 := toggleBit (toggleBit t1 q) p
    let t2 : Fin 32 := toggleBit (toggleBit 0 r) q
    let s2 : Fin 32 := toggleBit (toggleBit t2 q) p
    have ht1 : isEvenSpinor t1 := by unfold isEvenSpinor; decide
    have hs1 : isEvenSpinor s1 := by
      unfold isEvenSpinor
      have h1 := bitCount_toggleBit_parity t1 q
      have h2 := bitCount_toggleBit_parity (toggleBit t1 q) p
      exact h2.mpr (fun hn => h1.mp hn ht1)
    have ht2 : isEvenSpinor t2 := by
      unfold isEvenSpinor
      have h1 := bitCount_toggleBit_parity 0 r
      have h2 := bitCount_toggleBit_parity (toggleBit 0 r) q
      exact h2.mpr (fun hn => h1.mp hn ht1)
    have hs2 : isEvenSpinor s2 := by
      unfold isEvenSpinor
      have h1 := bitCount_toggleBit_parity t2 q
      have h2 := bitCount_toggleBit_parity (toggleBit t2 q) p
      exact h2.mpr (fun hn => h1.mp hn ht2)
    have hE1 := hD0 s1 t1 hs1 ht1
    have hE2 := hD0 s2 t2 hs2 ht2
    rw [rhoSpin_offdiag_2bits D hD p q hpq t1] at hE1
    rw [rhoSpin_offdiag_2bits D hD p q hpq t2] at hE2
    -- Express the 4 gamma pair matrix elements at (s, t) via a common sign σ = ±1
    have hgamma_rel : ∀ (a : Fin 32) (p q : Fin 5), p ≠ q →
        let s := toggleBit (toggleBit a q) p
        let σ : ℚ := jwSign (toggleBit a q) p * jwSign a q
        let bp : ℚ := if hasBit a p then -1 else 1
        let bq : ℚ := if hasBit a q then -1 else 1
        sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s a = (σ, 0) ∧
        sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s a = (0, σ * bq) ∧
        sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s a = (0, σ * bp) ∧
        sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s a = (-(σ * bp * bq), 0) := by
      intro a p q hpq
      dsimp only
      have hbit_pq : ∀ (a : Fin 32) (p q : Fin 5), p ≠ q → hasBit (toggleBit a q) p = hasBit a p := fun a p q hpq => by rw [hasBit_toggleBit_eq, if_neg hpq]
      have h1 : sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) (toggleBit (toggleBit a q) p) a =
          (jwSign (toggleBit a q) p * jwSign a q, 0) := by
        rw [gamma_pair_entry]
        have hidx1 : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2, if_pos rfl]
        unfold intPairToG intPairMul gammaCoeffInt; dsimp only
        rw [if_pos (by omega), if_pos (by omega), jwSign_eq_int, jwSign_eq_int]
        have hidx3 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        have hidx4 : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        rw [hidx3, hidx4]; apply g_ext <;> dsimp <;> push_cast <;> ring
      have h2 : sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) (toggleBit (toggleBit a q) p) a =
          (0, jwSign (toggleBit a q) p * jwSign a q * (if hasBit a q then -1 else 1)) := by
        rw [gamma_pair_entry]
        have hidx1 : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2, if_pos rfl]
        unfold intPairToG intPairMul gammaCoeffInt; dsimp only
        rw [if_pos (by omega), if_neg (by omega), jwSign_eq_int, jwSign_eq_int]
        have hidx3 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        have hidx4 : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        rw [hidx3, hidx4]
        cases hasBit a q <;> (apply g_ext <;> dsimp <;> push_cast <;> ring)
      have h3 : sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) (toggleBit (toggleBit a q) p) a =
          (0, jwSign (toggleBit a q) p * jwSign a q * (if hasBit a p then -1 else 1)) := by
        rw [gamma_pair_entry]
        have hidx1 : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2, if_pos rfl]
        unfold intPairToG intPairMul gammaCoeffInt; dsimp only
        have hmod1 : (2 * p.1 + 1) % 2 ≠ 0 := by omega
        have hmod2 : (2 * q.1) % 2 = 0 := by omega
        rw [if_neg hmod1, if_pos hmod2, jwSign_eq_int, jwSign_eq_int]
        have hidx3 : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        have hidx4 : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        rw [hidx3, hidx4, hbit_pq a p q hpq]
        cases hasBit a p <;> (apply g_ext <;> dsimp <;> push_cast <;> ring)
      have h4 : sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) (toggleBit (toggleBit a q) p) a =
          (-(jwSign (toggleBit a q) p * jwSign a q * (if hasBit a p then -1 else 1) * (if hasBit a q then -1 else 1)), 0) := by
        rw [gamma_pair_entry]
        have hidx1 : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        have hidx2 : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        rw [hidx1, hidx2, if_pos rfl]
        unfold intPairToG intPairMul gammaCoeffInt; dsimp only
        have hmod1 : ¬(2 * p.1 + 1) % 2 = 0 := by omega
        have hmod2 : ¬(2 * q.1 + 1) % 2 = 0 := by omega
        rw [if_neg hmod1, if_neg hmod2, jwSign_eq_int, jwSign_eq_int]
        have hidx3 : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
        have hidx4 : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
        rw [hidx3, hidx4, hbit_pq a p q hpq]
        cases hasBit a p <;> cases hasBit a q <;> (apply g_ext <;> dsimp <;> push_cast <;> ring)
      exact ⟨h1, h2, h3, h4⟩
    have hg1 := hgamma_rel t1 p q hpq
    have hg2 := hgamma_rel t2 p q hpq
    rw [hg1.1, hg1.2.1, hg1.2.2.1, hg1.2.2.2] at hE1
    rw [hg2.1, hg2.2.1, hg2.2.2.1, hg2.2.2.2] at hE2
    have hb1p : hasBit t1 p = false := (by decide : ∀ k : Fin 5, hasBit 0 k = false) p
    have hb1q : hasBit t1 q = false := (by decide : ∀ k : Fin 5, hasBit 0 k = false) q
    have hb2p : hasBit t2 p = false := by
      have h : ∀ (p q r : Fin 5), p ≠ q → r ≠ p → hasBit (toggleBit (toggleBit 0 r) q) p = false := by decide
      exact h p q r hpq hrp
    have hb2q : hasBit t2 q = true := by
      have h : ∀ (q r : Fin 5), r ≠ q → hasBit (toggleBit (toggleBit 0 r) q) q = true := by decide
      exact h q r hrq
    rw [hb1p, hb1q] at hE1
    rw [hb2p, hb2q] at hE2
    have hσ_sq : ∀ (a : Fin 32) (k : Fin 5), jwSign a k * jwSign a k = 1 := by
      intro a k; unfold jwSign; split_ifs <;> ring
    let σ1 := jwSign (toggleBit t1 q) p * jwSign t1 q
    let σ2 := jwSign (toggleBit t2 q) p * jwSign t2 q
    have hσ1_sq : σ1 * σ1 = 1 := by
      dsimp only [σ1]
      calc (jwSign (toggleBit t1 q) p * jwSign t1 q) * (jwSign (toggleBit t1 q) p * jwSign t1 q)
          = (jwSign (toggleBit t1 q) p * jwSign (toggleBit t1 q) p) * (jwSign t1 q * jwSign t1 q) := by ring
        _ = 1 * 1 := by rw [hσ_sq, hσ_sq]
        _ = 1 := by ring
    have hσ2_sq : σ2 * σ2 = 1 := by
      dsimp only [σ2]
      calc (jwSign (toggleBit t2 q) p * jwSign t2 q) * (jwSign (toggleBit t2 q) p * jwSign t2 q)
          = (jwSign (toggleBit t2 q) p * jwSign (toggleBit t2 q) p) * (jwSign t2 q * jwSign t2 q) := by ring
        _ = 1 * 1 := by rw [hσ_sq, hσ_sq]
        _ = 1 := by ring
    have hlin1 : ∀ (a b c d σ : ℚ), σ * σ = 1 →
        gMul (1 / 2, 0)
          (gAdd
            (gAdd (gMul (gOfRat a) (σ, 0)) (gMul (gOfRat b) (0, σ * 1)))
            (gAdd (gMul (gOfRat c) (0, σ * 1)) (gMul (gOfRat d) (-(σ * 1 * 1), 0)))) = (0, 0) →
        a - d = 0 ∧ b + c = 0 := by
      intro a b c d σ hσ h
      have hre := congrArg Prod.fst h
      have him := congrArg Prod.snd h
      unfold gMul gAdd gOfRat at hre him; dsimp at hre him
      constructor
      · have h1 : σ * (a - d) = 0 := by
          calc σ * (a - d) = 2 * (1 / 2 * (a * σ - 0 * 0 + (b * 0 - 0 * (σ * 1)) +
              (c * 0 - 0 * (σ * 1) + (d * -(σ * 1 * 1) - 0 * 0))) -
              0 * (a * 0 + 0 * σ + (b * (σ * 1) + 0 * 0) +
              (c * (σ * 1) + 0 * 0 + (d * 0 + 0 * -(σ * 1 * 1))))) := by ring
            _ = 2 * 0 := by rw [hre]
            _ = 0 := by ring
        calc a - d = (σ * σ) * (a - d) := by rw [hσ]; ring
          _ = σ * (σ * (a - d)) := by ring
          _ = σ * 0 := by rw [h1]
          _ = 0 := by ring
      · have h1 : σ * (b + c) = 0 := by
          calc σ * (b + c) = 2 * (1 / 2 * (a * 0 + 0 * σ + (b * (σ * 1) + 0 * 0) +
              (c * (σ * 1) + 0 * 0 + (d * 0 + 0 * -(σ * 1 * 1)))) +
              0 * (a * σ - 0 * 0 + (b * 0 - 0 * (σ * 1)) +
              (c * 0 - 0 * (σ * 1) + (d * -(σ * 1 * 1) - 0 * 0)))) := by ring
            _ = 2 * 0 := by rw [him]
            _ = 0 := by ring
        calc b + c = (σ * σ) * (b + c) := by rw [hσ]; ring
          _ = σ * (σ * (b + c)) := by ring
          _ = σ * 0 := by rw [h1]
          _ = 0 := by ring
    have hlin2 : ∀ (a b c d σ : ℚ), σ * σ = 1 →
        gMul (1 / 2, 0)
          (gAdd
            (gAdd (gMul (gOfRat a) (σ, 0)) (gMul (gOfRat b) (0, σ * -1)))
            (gAdd (gMul (gOfRat c) (0, σ * 1)) (gMul (gOfRat d) (-(σ * 1 * -1), 0)))) = (0, 0) →
        a + d = 0 ∧ c - b = 0 := by
      intro a b c d σ hσ h
      have hre := congrArg Prod.fst h
      have him := congrArg Prod.snd h
      unfold gMul gAdd gOfRat at hre him; dsimp at hre him
      constructor
      · have h1 : σ * (a + d) = 0 := by
          calc σ * (a + d) = 2 * (1 / 2 * (a * σ - 0 * 0 + (b * 0 - 0 * (σ * -1)) +
              (c * 0 - 0 * (σ * 1) + (d * -(σ * 1 * -1) - 0 * 0))) -
              0 * (a * 0 + 0 * σ + (b * (σ * -1) + 0 * 0) +
              (c * (σ * 1) + 0 * 0 + (d * 0 + 0 * -(σ * 1 * -1))))) := by ring
            _ = 2 * 0 := by rw [hre]
            _ = 0 := by ring
        calc a + d = (σ * σ) * (a + d) := by rw [hσ]; ring
          _ = σ * (σ * (a + d)) := by ring
          _ = σ * 0 := by rw [h1]
          _ = 0 := by ring
      · have h1 : σ * (c - b) = 0 := by
          calc σ * (c - b) = 2 * (1 / 2 * (a * 0 + 0 * σ + (b * (σ * -1) + 0 * 0) +
              (c * (σ * 1) + 0 * 0 + (d * 0 + 0 * -(σ * 1 * -1)))) +
              0 * (a * σ - 0 * 0 + (b * 0 - 0 * (σ * -1)) +
              (c * 0 - 0 * (σ * 1) + (d * -(σ * 1 * -1) - 0 * 0)))) := by ring
            _ = 2 * 0 := by rw [him]
            _ = 0 := by ring
        calc c - b = (σ * σ) * (c - b) := by rw [hσ]; ring
          _ = σ * (σ * (c - b)) := by ring
          _ = σ * 0 := by rw [h1]
          _ = 0 := by ring
    have ⟨h1re, h1im⟩ := hlin1 _ _ _ _ σ1 hσ1_sq hE1
    have ⟨h2re, h2im⟩ := hlin2 _ _ _ _ σ2 hσ2_sq hE2
    refine ⟨?_, ?_, ?_, ?_⟩
    · calc D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩
          = ((D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩ - D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) +
             (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩ + D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩)) / 2 := by ring
        _ = (0 + 0) / 2 := by rw [h1re, h2re]
        _ = 0 := by ring
    · calc D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
          = ((D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ + D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩) -
             (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩ - D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩)) / 2 := by ring
        _ = (0 - 0) / 2 := by rw [h1im, h2im]
        _ = 0 := by ring
    · calc D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩
          = ((D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ + D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩) +
             (D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩ - D ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩)) / 2 := by ring
        _ = (0 + 0) / 2 := by rw [h1im, h2im]
        _ = 0 := by ring
    · calc D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
          = ((D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩ + D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) -
             (D ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩ - D ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩)) / 2 := by ring
        _ = (0 - 0) / 2 := by rw [h2re, h1re]
        _ = 0 := by ring
  -- Step 3: Conclude D μ ν = 0 for all μ, ν, hence A = B
  funext μ ν
  have hDμν : D μ ν = 0 := by
    obtain ⟨p, hp⟩ : ∃ p : Fin 5, p.1 = μ.1 / 2 := ⟨⟨μ.1 / 2, by omega⟩, rfl⟩
    obtain ⟨q, hq⟩ : ∃ q : Fin 5, q.1 = ν.1 / 2 := ⟨⟨ν.1 / 2, by omega⟩, rfl⟩
    have hμ_cases : μ = ⟨2 * p.1, by omega⟩ ∨ μ = ⟨2 * p.1 + 1, by omega⟩ := by
      have := μ.2; by_cases h : μ.1 % 2 = 0
      · left; exact Fin.ext (by dsimp; omega)
      · right; exact Fin.ext (by dsimp; omega)
    have hν_cases : ν = ⟨2 * q.1, by omega⟩ ∨ ν = ⟨2 * q.1 + 1, by omega⟩ := by
      have := ν.2; by_cases h : ν.1 % 2 = 0
      · left; exact Fin.ext (by dsimp; omega)
      · right; exact Fin.ext (by dsimp; omega)
    by_cases hpq : p = q
    · subst p
      rcases hμ_cases with hμ | hμ <;> rcases hν_cases with hν | hν <;> rw [hμ, hν]
      · have h := hD ⟨2 * q.1, by omega⟩ ⟨2 * q.1, by omega⟩
        calc D ⟨2 * q.1, by omega⟩ ⟨2 * q.1, by omega⟩
            = (D ⟨2 * q.1, by omega⟩ ⟨2 * q.1, by omega⟩ + D ⟨2 * q.1, by omega⟩ ⟨2 * q.1, by omega⟩) / 2 := by ring
          _ = (D ⟨2 * q.1, by omega⟩ ⟨2 * q.1, by omega⟩ + -D ⟨2 * q.1, by omega⟩ ⟨2 * q.1, by omega⟩) / 2 := by rw [← h]
          _ = 0 := by ring
      · exact hdiag_block q
      · rw [hD ⟨2 * q.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩, hdiag_block q]; ring
      · have h := hD ⟨2 * q.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
        calc D ⟨2 * q.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩
            = (D ⟨2 * q.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ + D ⟨2 * q.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) / 2 := by ring
          _ = (D ⟨2 * q.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ + -D ⟨2 * q.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩) / 2 := by rw [← h]
          _ = 0 := by ring
    · have ho := hoff_block p q hpq
      rcases hμ_cases with hμ | hμ <;> rcases hν_cases with hν | hν <;> rw [hμ, hν]
      · exact ho.1
      · exact ho.2.1
      · exact ho.2.2.1
      · exact ho.2.2.2
  dsimp only [D] at hDμν
  calc A μ ν = (A μ ν - B μ ν) + B μ ν := by ring
    _ = 0 + B μ ν := by rw [hDμν]
    _ = B μ ν := by ring

/-! #### `iotaB` and `iotaA` Embed `su(5)` into `so(10)` and Equal `extDeriv` on Spinors -/

private theorem isSu5_cmat5Conj {X : CMat5} (hX : IsSu5 X) : IsSu5 (cmat5Conj X) := by
  constructor
  · intro p q
    have h := hX.1 p q
    have h1 := congrArg Prod.fst h
    have h2 := congrArg Prod.snd h
    unfold gNeg gConj at h1 h2; dsimp at h1 h2
    unfold cmat5Conj gNeg gConj
    apply g_ext
    · dsimp; exact h1
    · dsimp; rw [h2]
  · have htr := hX.2
    have hconj_sum : ∀ (n : ℕ) (f : Fin n → G), gSum n (fun p => gConj (f p)) = gConj (gSum n f) := by
      intro n f
      induction n with
      | zero => unfold gSum gConj; apply g_ext <;> (dsimp; try ring)
      | succ n ih =>
        unfold gSum
        rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
        unfold gConj gAdd; exact Prod.ext rfl (by dsimp; ring)
    unfold cmat5Conj
    rw [hconj_sum 5 (fun p => X p p), htr]
    unfold gConj; apply g_ext <;> (dsimp; try ring)

private theorem isSo10_iotaB {X : CMat5} (hX : IsSu5 X) : IsSo10 (iotaB X) := by
  intro μ ν
  unfold iotaB
  have h := hX.1 ⟨μ.1 / 2, by omega⟩ ⟨ν.1 / 2, by omega⟩
  have hre := congrArg Prod.fst h
  have him := congrArg Prod.snd h
  unfold gNeg gConj at hre him; dsimp at hre him
  by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0
  · rw [if_pos hν, if_pos hμ, if_pos hμ, if_pos hν, hre]
  · rw [if_neg hν, if_pos hμ, if_pos hμ, if_neg hν, him]; try ring
  · rw [if_pos hν, if_neg hμ, if_neg hμ, if_pos hν, him]; try ring
  · rw [if_neg hν, if_neg hμ, if_neg hμ, if_neg hν, hre]

private theorem gamma_block_to_aDag_aAnn (p q : Fin 5) (s t : Fin 32) :
    gAdd (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t)
         (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t) =
      gMul (2, 0) (gAdd (sMatMul (aDag p) (aAnn q) s t) (sMatMul (aAnn p) (aDag q) s t)) ∧
    gSub (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t)
         (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t) =
      gMul (0, 2) (gSub (sMatMul (aDag p) (aAnn q) s t) (sMatMul (aAnn p) (aDag q) s t)) := by
  have haDag_single : ∀ (k : Fin 5) (u v : Fin 32),
      aDag k u v = if u = toggleBit v k then
        intPairToG (if hasBit v k = false then (jwSignInt v k, 0) else (0, 0)) else (0, 0) := by
    intro k u v; unfold aDag intPairToG gOfRat
    by_cases h1 : u = toggleBit v k
    · rw [if_pos h1]
      cases hb : hasBit v k
      · rw [if_pos ⟨rfl, h1⟩, if_pos rfl, jwSign_eq_int]; apply g_ext <;> dsimp
      · rw [if_neg (by simp), if_neg (by simp)]; rfl
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
  have haAnn_single : ∀ (k : Fin 5) (u v : Fin 32),
      aAnn k u v = if u = toggleBit v k then
        intPairToG (if hasBit v k = true then (jwSignInt v k, 0) else (0, 0)) else (0, 0) := by
    intro k u v; unfold aAnn intPairToG gOfRat
    by_cases h1 : u = toggleBit v k
    · rw [if_pos h1]
      cases hb : hasBit v k
      · rw [if_neg (by simp), if_neg (by simp)]; rfl
      · rw [if_pos ⟨rfl, h1⟩, if_pos rfl, jwSign_eq_int]; apply g_ext <;> dsimp
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
  have haDag_aAnn : ∀ (p q : Fin 5) (s t : Fin 32),
      sMatMul (aDag p) (aAnn q) s t =
        if s = toggleBit (toggleBit t q) p then
          intPairToG (intPairMul
            (if hasBit (toggleBit t q) p = false then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
            (if hasBit t q = true then (jwSignInt t q, 0) else (0, 0)))
        else (0, 0) := by
    intro p q s t; unfold sMatMul
    rw [gSum_ext (g := fun u => if u = toggleBit t q then
        gMul (aDag p s u) (intPairToG (if hasBit t q = true then (jwSignInt t q, 0) else (0, 0))) else (0, 0)) (fun u => by
      rw [haAnn_single]
      by_cases hu : u = toggleBit t q
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu, gMul_zero])]
    rw [gSum_single, haDag_single]
    by_cases h : s = toggleBit (toggleBit t q) p
    · rw [if_pos h, if_pos h, intPairToG_mul]
    · rw [if_neg h, if_neg h, gZero_mul]
  have haAnn_aDag : ∀ (p q : Fin 5) (s t : Fin 32),
      sMatMul (aAnn p) (aDag q) s t =
        if s = toggleBit (toggleBit t q) p then
          intPairToG (intPairMul
            (if hasBit (toggleBit t q) p = true then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
            (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0)))
        else (0, 0) := by
    intro p q s t; unfold sMatMul
    rw [gSum_ext (g := fun u => if u = toggleBit t q then
        gMul (aAnn p s u) (intPairToG (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0))) else (0, 0)) (fun u => by
      rw [haDag_single]
      by_cases hu : u = toggleBit t q
      · rw [if_pos hu, if_pos hu]
      · rw [if_neg hu, if_neg hu, gMul_zero])]
    rw [gSum_single, haAnn_single]
    by_cases h : s = toggleBit (toggleBit t q) p
    · rw [if_pos h, if_pos h, intPairToG_mul]
    · rw [if_neg h, if_neg h, gZero_mul]
  have h1_int : ∀ (p q : Fin 5) (t : Fin 32),
      intPairAdd
        (intPairMul (gammaCoeffInt ⟨2 * p.1, by omega⟩ (toggleBit t q)) (gammaCoeffInt ⟨2 * q.1, by omega⟩ t))
        (intPairMul (gammaCoeffInt ⟨2 * p.1 + 1, by omega⟩ (toggleBit t q)) (gammaCoeffInt ⟨2 * q.1 + 1, by omega⟩ t)) =
      intPairMul (2, 0) (intPairAdd
        (intPairMul
          (if hasBit (toggleBit t q) p = false then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
          (if hasBit t q = true then (jwSignInt t q, 0) else (0, 0)))
        (intPairMul
          (if hasBit (toggleBit t q) p = true then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
          (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0)))) := by decide
  have h2_int : ∀ (p q : Fin 5) (t : Fin 32),
      let z1 := intPairMul (gammaCoeffInt ⟨2 * p.1 + 1, by omega⟩ (toggleBit t q)) (gammaCoeffInt ⟨2 * q.1, by omega⟩ t)
      let z2 := intPairMul (gammaCoeffInt ⟨2 * p.1, by omega⟩ (toggleBit t q)) (gammaCoeffInt ⟨2 * q.1 + 1, by omega⟩ t)
      let d1 := intPairMul
        (if hasBit (toggleBit t q) p = false then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
        (if hasBit t q = true then (jwSignInt t q, 0) else (0, 0))
      let d2 := intPairMul
        (if hasBit (toggleBit t q) p = true then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
        (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0))
      (z1.1 - z2.1, z1.2 - z2.2) = intPairMul (0, 2) (d1.1 - d2.1, d1.2 - d2.2) := by decide
  have hidx_e : ∀ r : Fin 5, (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := fun r => Fin.ext (by dsimp; omega)
  have hidx_o : ∀ r : Fin 5, (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := fun r => Fin.ext (by dsimp; omega)
  constructor
  · rw [gamma_pair_entry, gamma_pair_entry, haDag_aAnn, haAnn_aDag,
        hidx_e p, hidx_e q, hidx_o p, hidx_o q]
    by_cases h : s = toggleBit (toggleBit t q) p
    · rw [if_pos h, if_pos h, if_pos h, if_pos h, ← intPairToG_add, h1_int p q t,
          intPairToG_mul, intPairToG_add]; rfl
    · rw [if_neg h, if_neg h, if_neg h, if_neg h, gAdd_zero, gMul_zero]
  · rw [gamma_pair_entry, gamma_pair_entry, haDag_aAnn, haAnn_aDag,
        hidx_e p, hidx_e q, hidx_o p, hidx_o q]
    by_cases h : s = toggleBit (toggleBit t q) p
    · rw [if_pos h, if_pos h, if_pos h, if_pos h]
      have hc := congrArg intPairToG (h2_int p q t)
      rw [intPairToG_mul] at hc
      unfold intPairToG gMul at hc ⊢; unfold gSub
      have hc1 := congrArg Prod.fst hc
      have hc2 := congrArg Prod.snd hc
      dsimp at hc1 hc2
      apply g_ext <;> dsimp
      · push_cast at hc1; exact hc1
      · push_cast at hc2; exact hc2
    · rw [if_neg h, if_neg h, if_neg h, if_neg h]
      apply g_ext <;> unfold gSub gMul <;> dsimp <;> ring

private theorem aAnn_aDag_swap (p q : Fin 5) (s t : Fin 32) :
    sMatMul (aAnn p) (aDag q) s t =
      gSub (if p = q then sMatId s t else (0, 0)) (sMatMul (aDag q) (aAnn p) s t) := by
  -- Use gamma_block_to_aDag_aAnn? Even faster: direct 1-term decide on Int!
  have haDag_single : ∀ (k : Fin 5) (u v : Fin 32),
      aDag k u v = if u = toggleBit v k then
        intPairToG (if hasBit v k = false then (jwSignInt v k, 0) else (0, 0)) else (0, 0) := by
    intro k u v; unfold aDag intPairToG gOfRat
    by_cases h1 : u = toggleBit v k
    · rw [if_pos h1]
      cases hb : hasBit v k
      · rw [if_pos ⟨rfl, h1⟩, if_pos rfl, jwSign_eq_int]; apply g_ext <;> dsimp
      · rw [if_neg (by simp), if_neg (by simp)]; rfl
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
  have haAnn_single : ∀ (k : Fin 5) (u v : Fin 32),
      aAnn k u v = if u = toggleBit v k then
        intPairToG (if hasBit v k = true then (jwSignInt v k, 0) else (0, 0)) else (0, 0) := by
    intro k u v; unfold aAnn intPairToG gOfRat
    by_cases h1 : u = toggleBit v k
    · rw [if_pos h1]
      cases hb : hasBit v k
      · rw [if_neg (by simp), if_neg (by simp)]; rfl
      · rw [if_pos ⟨rfl, h1⟩, if_pos rfl, jwSign_eq_int]; apply g_ext <;> dsimp
    · rw [if_neg h1, if_neg (fun h => h1 h.2)]
  have h1 : sMatMul (aAnn p) (aDag q) s t =
      if s = toggleBit (toggleBit t q) p then
        intPairToG (intPairMul
          (if hasBit (toggleBit t q) p = true then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
          (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0)))
      else (0, 0) := by
    unfold sMatMul
    rw [gSum_ext (g := fun u => if u = toggleBit t q then
        gMul (aAnn p s u) (intPairToG (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0))) else (0, 0)) (fun u => by
      rw [haDag_single]
      by_cases hu : u = toggleBit t q <;> [rw [if_pos hu, if_pos hu]; rw [if_neg hu, if_neg hu, gMul_zero]])]
    rw [gSum_single, haAnn_single]
    by_cases h : s = toggleBit (toggleBit t q) p
    · rw [if_pos h, if_pos h, intPairToG_mul]
    · rw [if_neg h, if_neg h, gZero_mul]
  have h2 : sMatMul (aDag q) (aAnn p) s t =
      if s = toggleBit (toggleBit t p) q then
        intPairToG (intPairMul
          (if hasBit (toggleBit t p) q = false then (jwSignInt (toggleBit t p) q, 0) else (0, 0))
          (if hasBit t p = true then (jwSignInt t p, 0) else (0, 0)))
      else (0, 0) := by
    unfold sMatMul
    rw [gSum_ext (g := fun u => if u = toggleBit t p then
        gMul (aDag q s u) (intPairToG (if hasBit t p = true then (jwSignInt t p, 0) else (0, 0))) else (0, 0)) (fun u => by
      rw [haAnn_single]
      by_cases hu : u = toggleBit t p <;> [rw [if_pos hu, if_pos hu]; rw [if_neg hu, if_neg hu, gMul_zero]])]
    rw [gSum_single, haDag_single]
    by_cases h : s = toggleBit (toggleBit t p) q
    · rw [if_pos h, if_pos h, intPairToG_mul]
    · rw [if_neg h, if_neg h, gZero_mul]
  have hint : ∀ (p q : Fin 5) (t : Fin 32),
      intPairAdd
        (intPairMul
          (if hasBit (toggleBit t q) p = true then (jwSignInt (toggleBit t q) p, 0) else (0, 0))
          (if hasBit t q = false then (jwSignInt t q, 0) else (0, 0)))
        (intPairMul
          (if hasBit (toggleBit t p) q = false then (jwSignInt (toggleBit t p) q, 0) else (0, 0))
          (if hasBit t p = true then (jwSignInt t p, 0) else (0, 0))) =
      if p = q then (1, 0) else (0, 0) := by decide
  have hsum : gAdd (sMatMul (aAnn p) (aDag q) s t) (sMatMul (aDag q) (aAnn p) s t) =
      if p = q then sMatId s t else (0, 0) := by
    rw [h1, h2, toggleBit_comm t q p]
    by_cases hst : s = toggleBit (toggleBit t q) p
    · rw [if_pos hst, if_pos hst, ← intPairToG_add, hint p q t]
      by_cases hpq : p = q
      · rw [if_pos hpq, if_pos hpq]
        have hst' : s = t := by rw [hst, hpq, toggleBit_invol]
        unfold sMatId; rw [if_pos hst']; rfl
      · rw [if_neg hpq, if_neg hpq]; rfl
    · rw [if_neg hst, if_neg hst, gAdd_zero]
      by_cases hpq : p = q
      · rw [if_pos hpq]
        have hne : s ≠ t := by intro h; apply hst; rw [h, hpq, toggleBit_invol]
        unfold sMatId; rw [if_neg hne]
      · rw [if_neg hpq]
  apply g_ext
  · have ha := congrArg Prod.fst hsum; unfold gAdd at ha; unfold gSub; dsimp at ha ⊢
    calc (sMatMul (aAnn p) (aDag q) s t).1
        = ((sMatMul (aAnn p) (aDag q) s t).1 + (sMatMul (aDag q) (aAnn p) s t).1) - (sMatMul (aDag q) (aAnn p) s t).1 := by ring
      _ = (if p = q then sMatId s t else (0, 0)).1 - (sMatMul (aDag q) (aAnn p) s t).1 := by rw [ha]
  · have ha := congrArg Prod.snd hsum; unfold gAdd at ha; unfold gSub; dsimp at ha ⊢
    calc (sMatMul (aAnn p) (aDag q) s t).2
        = ((sMatMul (aAnn p) (aDag q) s t).2 + (sMatMul (aDag q) (aAnn p) s t).2) - (sMatMul (aDag q) (aAnn p) s t).2 := by ring
      _ = (if p = q then sMatId s t else (0, 0)).2 - (sMatMul (aDag q) (aAnn p) s t).2 := by rw [ha]

private theorem rhoSpin_iotaB_eq_extDeriv {X : CMat5} (hX : IsSu5 X) :
    rhoSpin (iotaB X) = extDeriv X := by
  funext s t
  unfold rhoSpin extDeriv
  rw [gSum_10_split]
  have hblock : ∀ p : Fin 5,
      gAdd
        (gSum 10 (fun ν => gMul (gOfRat (iotaB X ⟨2 * p.1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ν) s t)))
        (gSum 10 (fun ν => gMul (gOfRat (iotaB X ⟨2 * p.1 + 1, by omega⟩ ν)) (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ν) s t))) =
      gSum 5 (fun q => gMul (2, 0)
        (gAdd (gMul (X p q) (sMatMul (aDag p) (aAnn q) s t))
              (gMul (gConj (X p q)) (sMatMul (aAnn p) (aDag q) s t)))) := by
    intro p
    rw [gSum_10_split, gSum_10_split, ← gSum_add]
    apply gSum_ext; intro q
    have h00 : iotaB X ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩ = (X p q).1 := by
      unfold iotaB; dsimp only
      rw [if_pos (by omega), if_pos (by omega)]
      have hp : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
      have hq : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
      rw [hp, hq]
    have h01 : iotaB X ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = -(X p q).2 := by
      unfold iotaB; dsimp only
      rw [if_pos (by omega), if_neg (by omega)]
      have hp : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
      have hq : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
      rw [hp, hq]
    have h10 : iotaB X ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩ = (X p q).2 := by
      unfold iotaB; dsimp only
      rw [if_neg (by omega), if_pos (by omega)]
      have hp : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
      have hq : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
      rw [hp, hq]
    have h11 : iotaB X ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩ = (X p q).1 := by
      unfold iotaB; dsimp only
      rw [if_neg (by omega), if_neg (by omega)]
      have hp : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
      have hq : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
      rw [hp, hq]
    rw [h00, h01, h10, h11]
    have hg := gamma_block_to_aDag_aAnn p q s t
    have hcomb :
        gAdd (gAdd (gMul (gOfRat (X p q).1) (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
                   (gMul (gOfRat (-(X p q).2)) (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
             (gAdd (gMul (gOfRat (X p q).2) (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t))
                   (gMul (gOfRat (X p q).1) (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t))) =
        gAdd (gMul (gOfRat (X p q).1)
                (gAdd (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t)
                      (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t)))
             (gMul (gOfRat (X p q).2)
                (gSub (sMatMul (gammaMat ⟨2 * p.1 + 1, by omega⟩) (gammaMat ⟨2 * q.1, by omega⟩) s t)
                      (sMatMul (gammaMat ⟨2 * p.1, by omega⟩) (gammaMat ⟨2 * q.1 + 1, by omega⟩) s t))) := by
      apply g_ext <;> unfold gAdd gSub gMul gOfRat <;> dsimp <;> ring
    rw [hcomb, hg.1, hg.2]
    apply g_ext <;> unfold gAdd gSub gMul gOfRat gConj <;> dsimp <;> ring
  rw [gSum_ext hblock]
  rw [gSum_ext (fun p => gSum_mul_left (2, 0) _), gSum_mul_left, ← gMul_assoc]
  have hhalf : gMul (1 / 4, 0) (2, 0) = (1 / 2, 0) := by
    apply g_ext <;> unfold gMul <;> dsimp <;> ring
  rw [hhalf]
  simp only [gSum_add]
  -- Second double sum: ∑_{p,q} conj(X p q) a_p a_q† = ∑_{p,q} (-X q p) (δ_{pq} I - a_q† a_p)
  -- = -(tr X) I + ∑_{q,p} X q p a_q† a_p = extDeriv X!
  have hsecond :
      gSum 5 (fun p => gSum 5 (fun q => gMul (gConj (X p q)) (sMatMul (aAnn p) (aDag q) s t))) =
      gSum 5 (fun p => gSum 5 (fun q => gMul (X p q) (sMatMul (aDag p) (aAnn q) s t))) := by
    have hrew : ∀ p q,
        gMul (gConj (X p q)) (sMatMul (aAnn p) (aDag q) s t) =
        gAdd (if p = q then gMul (gNeg (X q p)) (sMatId s t) else (0, 0))
             (gMul (X q p) (sMatMul (aDag q) (aAnn p) s t)) := by
      intro p q
      have hskew : gConj (X p q) = gNeg (X q p) := by
        have h := hX.1 p q
        rw [h]; apply g_ext <;> unfold gNeg <;> dsimp <;> ring
      rw [hskew, aAnn_aDag_swap p q s t]
      by_cases hpq : p = q
      · rw [if_pos hpq, if_pos hpq]
        apply g_ext <;> unfold gMul gSub gAdd gNeg <;> dsimp <;> ring
      · rw [if_neg hpq, if_neg hpq, gZero_add]
        apply g_ext <;> unfold gMul gSub gNeg <;> dsimp <;> ring
    rw [gSum_ext (fun p => gSum_ext (fun q => hrew p q))]
    simp only [gSum_add]
    have htr0 :
        gSum 5 (fun p => gSum 5 (fun q => if p = q then gMul (gNeg (X q p)) (sMatId s t) else (0, 0))) = (0, 0) := by
      rw [gSum_ext (fun p => gSum_single_symm p (fun q => gMul (gNeg (X q p)) (sMatId s t)))]
      rw [gSum_mul_right, gSum_neg, hX.2]
      unfold gNeg gMul; apply g_ext <;> dsimp <;> ring
    rw [htr0, gZero_add, gSum_swap]
  rw [hsecond]
  apply g_ext <;> unfold gMul gAdd <;> dsimp <;> ring

private theorem extDeriv_preserves_bitCount (X : CMat5) (s t : Fin 32)
    (hne : bitCount s ≠ bitCount t) : extDeriv X s t = (0, 0) := by
  unfold extDeriv
  have h0 : ∀ p q : Fin 5, sMatMul (aDag p) (aAnn q) s t = (0, 0) := by
    intro p q
    unfold sMatMul
    rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by
      unfold aDag aAnn
      by_cases h1 : hasBit t q = true ∧ u = toggleBit t q
      · by_cases h2 : hasBit u p = false ∧ s = toggleBit u p
        · exfalso
          have hbc : ∀ (v : Fin 32) (p q : Fin 5),
              hasBit v q = true → hasBit (toggleBit v q) p = false →
              bitCount (toggleBit (toggleBit v q) p) = bitCount v := by decide
          rw [h2.2, h1.2] at hne
          exact hne (hbc t p q h1.1 (by rw [← h1.2]; exact h2.1))
        · rw [if_neg h2, gZero_mul]
      · rw [if_neg h1, gMul_zero]), gSum_zero]
  rw [gSum_ext (g := fun _ => (0, 0)) (fun p => by
    rw [gSum_ext (g := fun _ => (0, 0)) (fun q => by rw [h0 p q, gMul_zero]), gSum_zero]), gSum_zero]

private theorem part1_proof : Part1 := by
  refine ⟨fun A _ => rhoSpin_preservesChirality A,
          fun A B hA hB => sMatBracket_rhoSpin A B hA hB,
          fun A B hA hB heq => rhoSpin_even_inj A B hA hB heq,
          fun X hX => ⟨isSo10_iotaB hX, isSo10_iotaB (isSu5_cmat5Conj hX)⟩,
          ?_⟩
  intro X hX
  have hB := rhoSpin_iotaB_eq_extDeriv hX
  have hA : rhoSpin (iotaA X) = extDeriv (cmat5Conj X) :=
    rhoSpin_iotaB_eq_extDeriv (isSu5_cmat5Conj hX)
  refine ⟨hB, hA, fun s t hne => ?_⟩
  rw [hB, hA]
  exact ⟨extDeriv_preserves_bitCount X s t hne, extDeriv_preserves_bitCount (cmat5Conj X) s t hne⟩

/-! ### Section 4: Proof of `Part2` (Non-uniqueness & Exact Moduli) -/

private def diagSu5 (d : Fin 5 → ℚ) : CMat5 :=
  fun p q => if p = q then (0, d p) else (0, 0)

private theorem isSu5_diagSu5 {d : Fin 5 → ℚ} (htr : d 0 + d 1 + d 2 + d 3 + d 4 = 0) :
    IsSu5 (diagSu5 d) := by
  constructor
  · intro p q
    unfold diagSu5
    by_cases h : p = q
    · rw [if_pos h.symm, if_pos h, h]; exact Prod.ext rfl (by unfold gNeg gConj; dsimp; ring)
    · rw [if_neg (Ne.symm h), if_neg h]; rfl
  · simp only [gSum, diagSu5, gAdd, ite_true]
    apply g_ext <;> dsimp
    · ring
    · calc 0 + d 0 + d 1 + d 2 + d 3 + d 4 = d 0 + d 1 + d 2 + d 3 + d 4 := by ring
        _ = 0 := htr

private def realSkewSu5 (p0 q0 : Fin 5) : CMat5 :=
  fun p q =>
    if p = p0 ∧ q = q0 then (1, 0)
    else if p = q0 ∧ q = p0 then (-1, 0)
    else (0, 0)

private theorem isSu5_realSkewSu5 {p0 q0 : Fin 5} (hne : p0 ≠ q0) :
    IsSu5 (realSkewSu5 p0 q0) := by
  constructor
  · intro p q
    unfold realSkewSu5
    by_cases h1 : p = p0 ∧ q = q0
    · have h2 : ¬(q = p0 ∧ p = q0) := fun h => hne (h1.1.symm.trans h.2)
      rw [if_pos h1, if_neg h2, if_pos ⟨h1.2, h1.1⟩]
      rfl
    · by_cases h2 : p = q0 ∧ q = p0
      · rw [if_neg h1, if_pos h2, if_pos ⟨h2.2, h2.1⟩]
        exact Prod.ext (by unfold gNeg gConj; dsimp; ring) rfl
      · have h3 : ¬(q = p0 ∧ p = q0) := fun h => h2 ⟨h.2, h.1⟩
        have h4 : ¬(q = q0 ∧ p = p0) := fun h => h1 ⟨h.2, h.1⟩
        rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
        rfl
  · have hdiag : ∀ p : Fin 5, realSkewSu5 p0 q0 p p = (0, 0) := by
      intro p; unfold realSkewSu5
      rw [if_neg (fun h => hne (h.1.symm.trans h.2)), if_neg (fun h => hne (h.2.symm.trans h.1))]
    rw [gSum_ext hdiag, gSum_zero]

private theorem diagMat10_conj (d : Fin 10 → ℚ) (A : Mat10) (μ ν : Fin 10) :
    mat10Mul (diagMat10 d) (mat10Mul A (diagMat10 d)) μ ν = d μ * A μ ν * d ν := by
  unfold mat10Mul diagMat10
  rw [qSum_ext (g := fun κ => if κ = μ then d μ * qSum 10 (fun τ => A κ τ * (if τ = ν then d τ else 0)) else 0) (fun κ => by
    by_cases h : μ = κ
    · rw [if_pos h, if_pos h.symm, h]
    · rw [if_neg h, if_neg (Ne.symm h)]; ring)]
  rw [qSum_single]
  rw [qSum_ext (g := fun τ => if τ = ν then A μ τ * d τ else 0) (fun τ => by
    by_cases h : τ = ν
    · rw [if_pos h, if_pos h]
    · rw [if_neg h, if_neg h]; ring)]
  rw [qSum_single]; ring

private theorem matG1_orth : mat10Mul (mat10Transpose matG1) matG1 = mat10Id := by
  let σ : Fin 10 → Fin 10 := fun μ =>
    if μ.1 = 0 then 2 else if μ.1 = 1 then 3 else if μ.1 = 2 then 0 else if μ.1 = 3 then 1 else μ
  let sgn : Fin 10 → ℚ := fun μ => if μ.1 = 0 ∨ μ.1 = 1 then -1 else 1
  have hG1 : ∀ κ ν : Fin 10, matG1 κ ν = if κ = σ ν then sgn ν else 0 := by
    intro κ ν
    have hfin : ∀ a b : Fin 10,
        (if a.1 = 0 ∧ b.1 = 2 then (1 : ℤ)
         else if a.1 = 1 ∧ b.1 = 3 then 1
         else if a.1 = 2 ∧ b.1 = 0 then -1
         else if a.1 = 3 ∧ b.1 = 1 then -1
         else if 4 ≤ a.1 ∧ a = b then 1
         else 0) =
        (if a = σ b then (if b.1 = 0 ∨ b.1 = 1 then (-1 : ℤ) else 1) else 0) := by decide
    have hc := congrArg (fun z : ℤ => (z : ℚ)) (hfin κ ν)
    unfold matG1
    dsimp only [sgn]
    split_ifs at hc ⊢ <;> (try norm_num at hc ⊢) <;> exact hc
  funext μ ν
  unfold mat10Mul mat10Transpose mat10Id
  rw [qSum_ext (g := fun κ => if κ = σ μ then sgn μ * matG1 κ ν else 0) (fun κ => by
    rw [hG1 κ μ]
    by_cases h : κ = σ μ <;> [rw [if_pos h, if_pos h]; (rw [if_neg h, if_neg h]; ring)])]
  rw [qSum_single, hG1 (σ μ) ν]
  have hσ_inj : ∀ a b : Fin 10, σ a = σ b ↔ a = b := by decide
  by_cases h : μ = ν
  · rw [if_pos ((hσ_inj μ ν).mpr h), if_pos h, h]; dsimp only [sgn]; split_ifs <;> ring
  · rw [if_neg (fun heq => h ((hσ_inj μ ν).mp heq)), if_neg h]; ring

private theorem matG2_orth : mat10Mul (mat10Transpose matG2) matG2 = mat10Id := by
  funext μ ν
  unfold mat10Mul mat10Transpose matG2 diagMat10 mat10Id
  rw [qSum_ext (g := fun κ => if κ = μ then (if κ.1 = 1 ∨ κ.1 = 3 then (-1 : ℚ) else 1) *
      (if κ = ν then (if κ.1 = 1 ∨ κ.1 = 3 then -1 else 1) else 0) else 0) (fun κ => by
    dsimp only
    by_cases h : κ = μ
    · subst h; simp
    · simp [h])]
  rw [qSum_single]
  by_cases h : μ = ν
  · rw [if_pos h, if_pos h]; split_ifs <;> ring
  · rw [if_neg h, if_neg h]; ring

private theorem spinG2_preservesChirality : PreservesChirality spinG2 := by
  intro s t hpar
  unfold spinG2
  rw [gamma_pair_entry, if_neg]
  intro hst
  have hp1 := bitCount_toggleBit_parity t ⟨(3 : Fin 10).1 / 2, by omega⟩
  have hp2 := bitCount_toggleBit_parity (toggleBit t ⟨(3 : Fin 10).1 / 2, by omega⟩) ⟨(1 : Fin 10).1 / 2, by omega⟩
  rw [← hst] at hp2
  unfold isEvenSpinor at hpar
  by_cases ht : bitCount t % 2 = 0
  · have h1 : ¬(bitCount (toggleBit t ⟨3 / 2, by omega⟩) % 2 = 0) := fun hc => hp1.mp hc ht
    have h2 : bitCount s % 2 = 0 := hp2.mpr h1
    exact hpar.mp h2 ht
  · have h1 : bitCount (toggleBit t ⟨3 / 2, by omega⟩) % 2 = 0 := hp1.mpr ht
    have h2 : ¬(bitCount s % 2 = 0) := fun hc => hp2.mp hc h1
    exact h2 (hpar.mpr ht)

private theorem spinG2_sq : sMatMul spinG2 spinG2 = fun s t => gNeg (sMatId s t) := by
  unfold spinG2
  have h13 : (1 : Fin 10) ≠ 3 := by decide
  calc sMatMul (sMatMul (gammaMat 1) (gammaMat 3)) (sMatMul (gammaMat 1) (gammaMat 3))
      = sMatMul (gammaMat 1) (sMatMul (sMatMul (gammaMat 3) (gammaMat 1)) (gammaMat 3)) := by
        rw [sMatMul_assoc, ← sMatMul_assoc (gammaMat 3)]
    _ = sMatMul (gammaMat 1) (sMatMul (fun u v => gNeg (sMatMul (gammaMat 1) (gammaMat 3) u v)) (gammaMat 3)) := by
        rw [gamma_anticomm_ne h13.symm]
    _ = fun s t => gNeg (sMatMul (gammaMat 1) (sMatMul (gammaMat 1) (sMatMul (gammaMat 3) (gammaMat 3))) s t) := by
        funext s t
        have hneg_smul : ∀ (M : SMat), (fun u v => gNeg (M u v)) = (fun u v => gMul (-1, 0) (M u v)) := by
          intro M; funext u v; apply g_ext <;> unfold gNeg gMul <;> dsimp <;> ring
        rw [hneg_smul, sMatMul_smul_left_mat, sMatMul_smul_right, sMatMul_assoc]
        apply g_ext <;> unfold gNeg gMul <;> dsimp <;> ring
    _ = fun s t => gNeg (sMatId s t) := by
        funext s t
        rw [gamma_sq 3, sMatMul_id_right, gamma_sq 1]

private theorem spinG2_gamma_comm (μ : Fin 10) :
    sMatMul spinG2 (gammaMat μ) =
      fun s t => gMul (gOfRat (if μ.1 = 1 ∨ μ.1 = 3 then -1 else 1)) (sMatMul (gammaMat μ) spinG2 s t) := by
  unfold spinG2
  have hneg_smul : ∀ (M : SMat), (fun u v => gNeg (M u v)) = (fun u v => gMul (-1, 0) (M u v)) := by
    intro M; funext u v; apply g_ext <;> unfold gNeg gMul <;> dsimp <;> ring
  by_cases h1 : μ.1 = 1
  · have hμ : μ = 1 := Fin.ext h1
    rw [if_pos (Or.inl h1), hμ]
    have h13 : (3 : Fin 10) ≠ 1 := by decide
    funext s t
    rw [sMatMul_assoc, gamma_anticomm_ne h13, hneg_smul, sMatMul_smul_right, ← sMatMul_assoc]
    rfl
  · by_cases h3 : μ.1 = 3
    · have hμ : μ = 3 := Fin.ext h3
      rw [if_pos (Or.inr h3), hμ]
      have h13 : (1 : Fin 10) ≠ 3 := by decide
      funext s t
      rw [sMatMul_assoc, gamma_sq 3, sMatMul_id_right, ← sMatMul_assoc,
          gamma_anticomm_ne h13.symm, hneg_smul, sMatMul_smul_left, sMatMul_assoc,
          gamma_sq 3, sMatMul_id_right]
      apply g_ext <;> unfold gMul gOfRat <;> dsimp <;> ring
    · rw [if_neg (fun h => h.elim h1 h3)]
      have hne1 : μ ≠ 1 := fun h => h1 (congrArg Fin.val h)
      have hne3 : μ ≠ 3 := fun h => h3 (congrArg Fin.val h)
      funext s t
      rw [sMatMul_assoc, gamma_anticomm_ne hne3.symm, hneg_smul, sMatMul_smul_right,
          ← sMatMul_assoc, gamma_anticomm_ne hne1.symm, hneg_smul, sMatMul_smul_left,
          sMatMul_assoc]
      apply g_ext <;> unfold gMul gOfRat <;> dsimp <;> ring

private theorem sMatMul_rhoSpin_left (M : SMat) (A : Mat10) (s t : Fin 32) :
    sMatMul M (rhoSpin A) s t =
      gMul (1 / 4, 0) (gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (A μ ν)) (sMatMul M (sMatMul (gammaMat μ) (gammaMat ν)) s t)))) := by
  change gSum 32 (fun u => gMul (M s u) (gMul (1 / 4, 0) (gSum 10 (fun μ => gSum 10 (fun ν =>
    gMul (gOfRat (A μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) u t)))))) = _
  conv_lhs =>
    arg 2; ext u
    rw [← gMul_assoc, gMul_comm (M s u) (1 / 4, 0), gMul_assoc, ← gSum_mul_left]
  rw [gSum_mul_left]; apply congrArg (gMul (1 / 4, 0))
  rw [gSum_swap]; apply gSum_ext; intro μ
  conv_lhs => arg 2; ext u; rw [← gSum_mul_left]
  rw [gSum_swap]; apply gSum_ext; intro ν
  change gSum 32 (fun u => gMul (M s u) (gMul (gOfRat (A μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) u t))) =
    gMul (gOfRat (A μ ν)) (gSum 32 (fun u => gMul (M s u) (sMatMul (gammaMat μ) (gammaMat ν) u t)))
  rw [← gSum_mul_left]
  apply gSum_ext; intro u
  rw [← gMul_assoc, gMul_comm (M s u) (gOfRat (A μ ν)), gMul_assoc]

private theorem sMatMul_rhoSpin_right (A : Mat10) (M : SMat) (s t : Fin 32) :
    sMatMul (rhoSpin A) M s t =
      gMul (1 / 4, 0) (gSum 10 (fun μ => gSum 10 (fun ν =>
        gMul (gOfRat (A μ ν)) (sMatMul (sMatMul (gammaMat μ) (gammaMat ν)) M s t)))) := by
  change gSum 32 (fun u => gMul (gMul (1 / 4, 0) (gSum 10 (fun μ => gSum 10 (fun ν =>
    gMul (gOfRat (A μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s u))))) (M u t)) = _
  conv_lhs =>
    arg 2; ext u
    rw [gMul_assoc, ← gSum_mul_right]
  rw [gSum_mul_left]; apply congrArg (gMul (1 / 4, 0))
  rw [gSum_swap]; apply gSum_ext; intro μ
  conv_lhs => arg 2; ext u; rw [← gSum_mul_right]
  rw [gSum_swap]; apply gSum_ext; intro ν
  change gSum 32 (fun u => gMul (gMul (gOfRat (A μ ν)) (sMatMul (gammaMat μ) (gammaMat ν) s u)) (M u t)) =
    gMul (gOfRat (A μ ν)) (gSum 32 (fun u => gMul (sMatMul (gammaMat μ) (gammaMat ν) s u) (M u t)))
  rw [← gSum_mul_left]
  apply gSum_ext; intro u
  exact gMul_assoc _ _ _

private theorem spinG2_intertwines (A : Mat10) :
    sMatMul spinG2 (rhoSpin A) =
      sMatMul (rhoSpin (mat10Mul matG2 (mat10Mul A matG2))) spinG2 := by
  funext s t
  let d : Fin 10 → ℚ := fun μ => if μ.1 = 1 ∨ μ.1 = 3 then -1 else 1
  have hstep : ∀ μ ν : Fin 10,
      sMatMul spinG2 (sMatMul (gammaMat μ) (gammaMat ν)) s t =
      gMul (gOfRat (d μ * d ν)) (sMatMul (sMatMul (gammaMat μ) (gammaMat ν)) spinG2 s t) := by
    intro μ ν
    rw [← sMatMul_assoc, spinG2_gamma_comm μ, sMatMul_smul_left,
        sMatMul_assoc, spinG2_gamma_comm ν, sMatMul_smul_right,
        ← gMul_assoc, gOfRat_mul, ← sMatMul_assoc]
  rw [sMatMul_rhoSpin_left, sMatMul_rhoSpin_right]
  apply congrArg (gMul (1 / 4, 0)); apply gSum_ext; intro μ; apply gSum_ext; intro ν
  rw [hstep μ ν, ← gMul_assoc, gOfRat_mul]
  unfold matG2; rw [diagMat10_conj]
  apply congrArg (fun x => gMul x _); unfold gOfRat; apply g_ext <;> (dsimp [d]; try ring)

/-! #### Centralizer and Normalizer of `iotaB(su(5))` in `so(10)` -/

private theorem mat10Bracket_matJ_iotaB (X : CMat5) :
    mat10Bracket matJ (iotaB X) = fun _ _ => 0 := by
  funext μ ν
  unfold mat10Bracket mat10Mul matJ
  let p : Fin 5 := ⟨μ.1 / 2, by omega⟩
  let q : Fin 5 := ⟨ν.1 / 2, by omega⟩
  have h1 : qSum 10 (fun κ =>
      (if μ.1 / 2 = κ.1 / 2 then if μ.1 % 2 = 0 ∧ κ.1 % 2 = 1 then -1
       else if μ.1 % 2 = 1 ∧ κ.1 % 2 = 0 then 1 else 0 else 0) * iotaB X κ ν) =
      (if μ.1 % 2 = 0 then -iotaB X ⟨2 * p.1 + 1, by omega⟩ ν else iotaB X ⟨2 * p.1, by omega⟩ ν) := by
    by_cases hμ : μ.1 % 2 = 0
    · rw [if_pos hμ]
      rw [qSum_ext (g := fun κ => if κ = ⟨2 * p.1 + 1, by omega⟩ then -iotaB X κ ν else 0) (fun κ => by
        by_cases hκ : κ = ⟨2 * p.1 + 1, by omega⟩
        · rw [if_pos hκ]
          have hd : μ.1 / 2 = κ.1 / 2 := by rw [hκ]; dsimp [p]; omega
          have hm : κ.1 % 2 = 1 := by rw [hκ]; dsimp [p]; omega
          rw [if_pos hd, if_pos ⟨hμ, hm⟩]; ring
        · rw [if_neg hκ]
          split_ifs with hd h1' h2'
          · exfalso; apply hκ; apply Fin.ext; dsimp [p]; omega
          · omega
          · ring
          · ring)]
      exact qSum_single _ _
    · rw [if_neg hμ]
      rw [qSum_ext (g := fun κ => if κ = ⟨2 * p.1, by omega⟩ then iotaB X κ ν else 0) (fun κ => by
        by_cases hκ : κ = ⟨2 * p.1, by omega⟩
        · rw [if_pos hκ]
          have hd : μ.1 / 2 = κ.1 / 2 := by rw [hκ]; dsimp [p]; omega
          have hm : κ.1 % 2 = 0 := by rw [hκ]; dsimp [p]; omega
          rw [if_pos hd, if_neg (by omega), if_pos ⟨by omega, hm⟩]; ring
        · rw [if_neg hκ]
          split_ifs with hd h1' h2'
          · omega
          · exfalso; apply hκ; apply Fin.ext; dsimp [p]; omega
          · ring
          · ring)]
      exact qSum_single _ _
  have h2 : qSum 10 (fun κ => iotaB X μ κ *
      (if κ.1 / 2 = ν.1 / 2 then if κ.1 % 2 = 0 ∧ ν.1 % 2 = 1 then -1
       else if κ.1 % 2 = 1 ∧ ν.1 % 2 = 0 then 1 else 0 else 0)) =
      (if ν.1 % 2 = 0 then iotaB X μ ⟨2 * q.1 + 1, by omega⟩ else -iotaB X μ ⟨2 * q.1, by omega⟩) := by
    by_cases hν : ν.1 % 2 = 0
    · rw [if_pos hν]
      rw [qSum_ext (g := fun κ => if κ = ⟨2 * q.1 + 1, by omega⟩ then iotaB X μ κ else 0) (fun κ => by
        by_cases hκ : κ = ⟨2 * q.1 + 1, by omega⟩
        · rw [if_pos hκ]
          have hd : κ.1 / 2 = ν.1 / 2 := by rw [hκ]; dsimp [q]; omega
          have hm : κ.1 % 2 = 1 := by rw [hκ]; dsimp [q]; omega
          rw [if_pos hd, if_neg (by omega), if_pos ⟨hm, hν⟩]; ring
        · rw [if_neg hκ]
          split_ifs with hd h1' h2'
          · omega
          · exfalso; apply hκ; apply Fin.ext; dsimp [q]; omega
          · ring
          · ring)]
      exact qSum_single _ _
    · rw [if_neg hν]
      rw [qSum_ext (g := fun κ => if κ = ⟨2 * q.1, by omega⟩ then -iotaB X μ κ else 0) (fun κ => by
        by_cases hκ : κ = ⟨2 * q.1, by omega⟩
        · rw [if_pos hκ]
          have hd : κ.1 / 2 = ν.1 / 2 := by rw [hκ]; dsimp [q]; omega
          have hm : κ.1 % 2 = 0 := by rw [hκ]; dsimp [q]; omega
          rw [if_pos hd, if_pos ⟨hm, by omega⟩]; ring
        · rw [if_neg hκ]
          split_ifs with hd h1' h2'
          · exfalso; apply hκ; apply Fin.ext; dsimp [q]; omega
          · omega
          · ring
          · ring)]
      exact qSum_single _ _
  rw [h1, h2]
  unfold iotaB
  by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0
  · rw [if_pos hμ, if_pos hν, if_neg (by dsimp [p]; omega), if_pos hν, if_pos hμ, if_neg (by dsimp [q]; omega)]
    have hp : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = ⟨μ.1 / 2, by omega⟩ := Fin.ext (by dsimp [p]; omega)
    have hq : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = ⟨ν.1 / 2, by omega⟩ := Fin.ext (by dsimp [q]; omega)
    rw [hp, hq]; ring
  · rw [if_pos hμ, if_neg hν, if_neg (by dsimp [p]; omega), if_neg hν, if_pos hμ, if_pos (by dsimp [q]; omega)]
    have hp : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = ⟨μ.1 / 2, by omega⟩ := Fin.ext (by dsimp [p]; omega)
    have hq : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = ⟨ν.1 / 2, by omega⟩ := Fin.ext (by dsimp [q]; omega)
    rw [hp, hq]; ring
  · rw [if_neg hμ, if_pos hν, if_pos (by dsimp [p]; omega), if_pos hν, if_neg hμ, if_neg (by dsimp [q]; omega)]
    have hp : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = ⟨μ.1 / 2, by omega⟩ := Fin.ext (by dsimp [p]; omega)
    have hq : (⟨(2 * q.1 + 1) / 2, by omega⟩ : Fin 5) = ⟨ν.1 / 2, by omega⟩ := Fin.ext (by dsimp [q]; omega)
    rw [hp, hq]; ring
  · rw [if_neg hμ, if_neg hν, if_pos (by dsimp [p]; omega), if_neg hν, if_neg hμ, if_pos (by dsimp [q]; omega)]
    have hp : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = ⟨μ.1 / 2, by omega⟩ := Fin.ext (by dsimp [p]; omega)
    have hq : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = ⟨ν.1 / 2, by omega⟩ := Fin.ext (by dsimp [q]; omega)
    rw [hp, hq]; ring

private def cmat5Mul (X Y : CMat5) : CMat5 :=
  fun p q => gSum 5 (fun r => gMul (X p r) (Y r q))

private def cmat5Bracket (X Y : CMat5) : CMat5 :=
  fun p q => gSub (cmat5Mul X Y p q) (cmat5Mul Y X p q)

private theorem isSu5_cmat5Bracket {X Y : CMat5} (hX : IsSu5 X) (hY : IsSu5 Y) :
    IsSu5 (cmat5Bracket X Y) := by
  constructor
  · intro p q
    unfold cmat5Bracket cmat5Mul
    have h1 : ∀ r : Fin 5, gMul (X q r) (Y r p) = gConj (gMul (Y p r) (X r q)) := by
      intro r
      have hx := hX.1 r q
      have hy := hY.1 p r
      rw [hx, hy]; apply g_ext <;> unfold gMul gNeg gConj <;> dsimp <;> ring
    have h2 : ∀ r : Fin 5, gMul (Y q r) (X r p) = gConj (gMul (X p r) (Y r q)) := by
      intro r
      have hx := hX.1 p r
      have hy := hY.1 r q
      rw [hx, hy]; apply g_ext <;> unfold gMul gNeg gConj <;> dsimp <;> ring
    rw [gSum_ext h1, gSum_ext h2]
    have hcsum : ∀ f : Fin 5 → G, gSum 5 (fun r => gConj (f r)) = gConj (gSum 5 f) := by
      intro f; simp only [gSum, gConj, gAdd]; exact Prod.ext rfl (by dsimp; ring)
    rw [hcsum, hcsum]
    apply g_ext <;> unfold gSub gNeg gConj <;> dsimp <;> ring
  · unfold cmat5Bracket cmat5Mul
    have hsplit : gSum 5 (fun p => gSub (gSum 5 (fun r => gMul (X p r) (Y r p)))
                                        (gSum 5 (fun r => gMul (Y p r) (X r p)))) =
        gSub (gSum 5 (fun p => gSum 5 (fun r => gMul (X p r) (Y r p))))
             (gSum 5 (fun p => gSum 5 (fun r => gMul (Y p r) (X r p)))) := by
      rw [gSub_eq_add_neg, ← gSum_neg, ← gSum_add]
      apply gSum_ext; intro p; exact gSub_eq_add_neg _ _
    rw [hsplit]
    have hswap : gSum 5 (fun p => gSum 5 (fun r => gMul (Y p r) (X r p))) =
        gSum 5 (fun p => gSum 5 (fun r => gMul (X p r) (Y r p))) := by
      rw [gSum_swap]
      apply gSum_ext; intro p; apply gSum_ext; intro r; exact gMul_comm _ _
    rw [hswap]; apply g_ext <;> unfold gSub <;> dsimp <;> ring

private theorem iotaB_mul (X Y : CMat5) :
    mat10Mul (iotaB X) (iotaB Y) = iotaB (cmat5Mul X Y) := by
  funext μ ν
  unfold mat10Mul
  rw [qSum_10_split]
  let p : Fin 5 := ⟨μ.1 / 2, by omega⟩
  let q : Fin 5 := ⟨ν.1 / 2, by omega⟩
  have hre_sum : ∀ f : Fin 5 → G, (gSum 5 f).1 = qSum 5 (fun r => (f r).1) := by
    intro f; simp only [gSum, qSum, gAdd]
  have him_sum : ∀ f : Fin 5 → G, (gSum 5 f).2 = qSum 5 (fun r => (f r).2) := by
    intro f; simp only [gSum, qSum, gAdd]
  have hneg_sum : ∀ f : Fin 5 → ℚ, -qSum 5 f = qSum 5 (fun r => -f r) := by
    intro f; simp only [qSum]; ring
  unfold iotaB cmat5Mul
  by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0
  · rw [if_pos hμ, if_pos hν, hre_sum]
    apply qSum_ext; intro r
    rw [if_pos hμ, if_pos (by dsimp; omega), if_pos (by dsimp; omega), if_pos hν,
        if_pos hμ, if_neg (by dsimp; omega), if_neg (by dsimp; omega), if_pos hν]
    have hr1 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    have hr2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    rw [hr1, hr2]; unfold gMul; dsimp; ring
  · rw [if_pos hμ, if_neg hν, him_sum, hneg_sum]
    apply qSum_ext; intro r
    rw [if_pos hμ, if_pos (by dsimp; omega), if_pos (by dsimp; omega), if_neg hν,
        if_pos hμ, if_neg (by dsimp; omega), if_neg (by dsimp; omega), if_neg hν]
    have hr1 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    have hr2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    rw [hr1, hr2]; unfold gMul; dsimp; ring
  · rw [if_neg hμ, if_pos hν, him_sum]
    apply qSum_ext; intro r
    rw [if_neg hμ, if_pos (by dsimp; omega), if_pos (by dsimp; omega), if_pos hν,
        if_neg hμ, if_neg (by dsimp; omega), if_neg (by dsimp; omega), if_pos hν]
    have hr1 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    have hr2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    rw [hr1, hr2]; unfold gMul; dsimp; ring
  · rw [if_neg hμ, if_neg hν, hre_sum]
    apply qSum_ext; intro r
    rw [if_neg hμ, if_pos (by dsimp; omega), if_pos (by dsimp; omega), if_neg hν,
        if_neg hμ, if_neg (by dsimp; omega), if_neg (by dsimp; omega), if_neg hν]
    have hr1 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    have hr2 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = r := Fin.ext (by dsimp; omega)
    rw [hr1, hr2]; unfold gMul; dsimp; ring

private theorem iotaB_bracket (X Y : CMat5) :
    mat10Bracket (iotaB X) (iotaB Y) = iotaB (cmat5Bracket X Y) := by
  funext μ ν
  unfold mat10Bracket
  rw [iotaB_mul, iotaB_mul]
  unfold iotaB cmat5Bracket gSub
  by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0 <;>
    (simp only [hμ, hν, ↓reduceIte]; try ring)

private theorem mat10Bracket_add_smul (A B C : Mat10) (lam : ℚ) :
    mat10Bracket (mat10Add A (mat10Smul lam B)) C =
      mat10Add (mat10Bracket A C) (mat10Smul lam (mat10Bracket B C)) := by
  funext μ ν
  simp only [mat10Bracket, mat10Add, mat10Smul, mat10Mul, qSum]
  ring

private theorem normalizer_iff (A : Mat10) (hA : IsSo10 A) :
    (∀ X : CMat5, IsSu5 X → ∃ Y : CMat5, IsSu5 Y ∧ mat10Bracket A (iotaB X) = iotaB Y) ↔
      ∃ X0 : CMat5, IsSu5 X0 ∧ ∃ lam : ℚ, A = mat10Add (iotaB X0) (mat10Smul lam matJ) := by
  constructor
  · intro hnorm
    -- For every p ≠ r, show the (p, r) 2x2 block of A is complex-linear
    have hcl : ∀ p r : Fin 5, p ≠ r →
        A ⟨2 * p.1, by omega⟩ ⟨2 * r.1, by omega⟩ = A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ ∧
        A ⟨2 * p.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ = -A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1, by omega⟩ := by
      intro p r hpr
      -- Choose q distinct from p and r
      let q : Fin 5 := ⟨if p.1 ≠ 0 ∧ r.1 ≠ 0 then 0 else if p.1 ≠ 1 ∧ r.1 ≠ 1 then 1 else 2, by split_ifs <;> omega⟩
      have hqp : q ≠ p := by intro h; have := congrArg Fin.val h; dsimp [q] at this; split_ifs at this <;> omega
      have hqr : q ≠ r := by intro h; have := congrArg Fin.val h; dsimp [q] at this; split_ifs at this <;> omega
      let d : Fin 5 → ℚ := fun k => if k = p then 1 else if k = q then -1 else 0
      have hd_tr : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
        have h : ∀ k : Fin 5, d k = (if k = p then 1 else 0) + (if k = q then -1 else 0) := by
          intro k; dsimp only [d]
          by_cases h1 : k = p
          · have h2 : k ≠ q := fun h => hqp (h.symm.trans h1)
            rw [if_pos h1, if_pos h1, if_neg h2]; ring
          · rw [if_neg h1, if_neg h1]; ring
        have hs : qSum 5 d = 0 := by
          rw [qSum_ext h, qSum_add, qSum_single p (fun _ => (1 : ℚ)), qSum_single q (fun _ => (-1 : ℚ))]; ring
        simp only [qSum] at hs
        calc d 0 + d 1 + d 2 + d 3 + d 4 = 0 + d 0 + d 1 + d 2 + d 3 + d 4 := by ring
          _ = 0 := hs
      rcases hnorm (diagSu5 d) (isSu5_diagSu5 hd_tr) with ⟨Y, _, hY⟩
      -- Compute [A, iotaB (diagSu5 d)] at the (p, r) 2x2 block: since d r = 0, (A * B)_{p,r} = 0!
      have hB_entry : ∀ μ ν : Fin 10,
          iotaB (diagSu5 d) μ ν =
            if μ.1 / 2 = ν.1 / 2 then
              if μ.1 % 2 = 0 ∧ ν.1 % 2 = 1 then -d ⟨μ.1 / 2, by omega⟩
              else if μ.1 % 2 = 1 ∧ ν.1 % 2 = 0 then d ⟨μ.1 / 2, by omega⟩
              else 0
            else 0 := by
        intro μ ν; unfold iotaB diagSu5; dsimp only
        by_cases hdiv : μ.1 / 2 = ν.1 / 2
        · have heq : (⟨μ.1 / 2, by omega⟩ : Fin 5) = ⟨ν.1 / 2, by omega⟩ := Fin.ext hdiv
          rw [if_pos hdiv, if_pos heq]
          by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0
          · rw [if_pos hμ, if_pos hν, if_neg (by omega), if_neg (by omega)]
          · rw [if_pos hμ, if_neg hν, if_pos ⟨hμ, by omega⟩]
          · rw [if_neg hμ, if_pos hν, if_neg (by omega), if_pos ⟨by omega, hν⟩]
          · rw [if_neg hμ, if_neg hν, if_neg (by omega), if_neg (by omega)]
        · have hne : (⟨μ.1 / 2, by omega⟩ : Fin 5) ≠ ⟨ν.1 / 2, by omega⟩ := fun h => hdiv (congrArg Fin.val h)
          rw [if_neg hdiv, if_neg hne]
          by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0 <;>
            simp only [hμ, hν, ↓reduceIte, neg_zero]
      have hdr0 : d r = 0 := by dsimp only [d]; rw [if_neg hpr.symm, if_neg hqr.symm]
      have hdp1 : d p = 1 := by dsimp only [d]; rw [if_pos rfl]
      have hAB0 : ∀ (μ ν : Fin 10), ν.1 / 2 = r.1 → mat10Mul A (iotaB (diagSu5 d)) μ ν = 0 := by
        intro μ ν hν; unfold mat10Mul
        rw [qSum_ext (g := fun _ => 0) (fun κ => by
          rw [hB_entry]
          by_cases hd : κ.1 / 2 = ν.1 / 2
          · have hκr : (⟨κ.1 / 2, by omega⟩ : Fin 5) = r := Fin.ext (hd.trans hν)
            rw [if_pos hd, hκr, hdr0]; split_ifs <;> ring
          · rw [if_neg hd]; ring), qSum_zero]
      have hBA_even : ∀ ν : Fin 10, mat10Mul (iotaB (diagSu5 d)) A ⟨2 * p.1, by omega⟩ ν = -A ⟨2 * p.1 + 1, by omega⟩ ν := by
        intro ν; unfold mat10Mul
        rw [qSum_ext (g := fun κ => if κ = ⟨2 * p.1 + 1, by omega⟩ then -A κ ν else 0) (fun κ => by
          rw [hB_entry]
          by_cases hκ : κ = ⟨2 * p.1 + 1, by omega⟩
          · rw [if_pos hκ, if_pos (by rw [hκ]; dsimp; omega),
                if_pos ⟨by dsimp; omega, by rw [hκ]; dsimp; omega⟩]
            have hp' : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
            rw [hp', hdp1]; ring
          · rw [if_neg hκ]
            split_ifs with hd h1' h2'
            · exfalso; apply hκ; apply Fin.ext; dsimp at hd h1' ⊢; omega
            · dsimp at h2'; omega
            · ring
            · ring)]
        exact qSum_single _ _
      have hBA_odd : ∀ ν : Fin 10, mat10Mul (iotaB (diagSu5 d)) A ⟨2 * p.1 + 1, by omega⟩ ν = A ⟨2 * p.1, by omega⟩ ν := by
        intro ν; unfold mat10Mul
        rw [qSum_ext (g := fun κ => if κ = ⟨2 * p.1, by omega⟩ then A κ ν else 0) (fun κ => by
          rw [hB_entry]
          by_cases hκ : κ = ⟨2 * p.1, by omega⟩
          · rw [if_pos hκ, if_pos (by rw [hκ]; dsimp; omega),
                if_neg (by dsimp; omega), if_pos ⟨by dsimp; omega, by rw [hκ]; dsimp; omega⟩]
            have hp' : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
            rw [hp', hdp1]; ring
          · rw [if_neg hκ]
            split_ifs with hd h1' h2'
            · dsimp at h1'; omega
            · exfalso; apply hκ; apply Fin.ext; dsimp at hd h2' ⊢; omega
            · ring
            · ring)]
        exact qSum_single _ _
      -- Now read off the 4 entries of [A, iotaB (diagSu5 d)] = iotaB Y on the (p, r) block
      have h00 := congrFun (congrFun hY ⟨2 * p.1, by omega⟩) ⟨2 * r.1, by omega⟩
      have h01 := congrFun (congrFun hY ⟨2 * p.1, by omega⟩) ⟨2 * r.1 + 1, by omega⟩
      have h10 := congrFun (congrFun hY ⟨2 * p.1 + 1, by omega⟩) ⟨2 * r.1, by omega⟩
      have h11 := congrFun (congrFun hY ⟨2 * p.1 + 1, by omega⟩) ⟨2 * r.1 + 1, by omega⟩
      unfold mat10Bracket at h00 h01 h10 h11
      rw [hAB0 _ _ (by dsimp; omega), hBA_even] at h00 h01
      rw [hAB0 _ _ (by dsimp; omega), hBA_odd] at h10 h11
      have hY00_11 : iotaB Y ⟨2 * p.1, by omega⟩ ⟨2 * r.1, by omega⟩ =
          iotaB Y ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ := by
        unfold iotaB; dsimp only
        rw [if_pos (by omega), if_pos (by omega), if_neg (by omega), if_neg (by omega)]
        have hp1 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = ⟨(2 * p.1 + 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hr1 : (⟨(2 * r.1) / 2, by omega⟩ : Fin 5) = ⟨(2 * r.1 + 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hp1, hr1]
      have hY01_10 : iotaB Y ⟨2 * p.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ =
          -iotaB Y ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1, by omega⟩ := by
        unfold iotaB; dsimp only
        rw [if_pos (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega)]
        have hp1 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = ⟨(2 * p.1 + 1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        have hr1 : (⟨(2 * r.1 + 1) / 2, by omega⟩ : Fin 5) = ⟨(2 * r.1) / 2, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hp1, hr1]
      constructor
      · calc A ⟨2 * p.1, by omega⟩ ⟨2 * r.1, by omega⟩
            = -(0 - A ⟨2 * p.1, by omega⟩ ⟨2 * r.1, by omega⟩) := by ring
          _ = -iotaB Y ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1, by omega⟩ := by rw [h10]
          _ = iotaB Y ⟨2 * p.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ := hY01_10.symm
          _ = 0 - -A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ := h01.symm
          _ = A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ := by ring
      · calc A ⟨2 * p.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩
            = -(0 - A ⟨2 * p.1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩) := by ring
          _ = -iotaB Y ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1 + 1, by omega⟩ := by rw [h11]
          _ = -iotaB Y ⟨2 * p.1, by omega⟩ ⟨2 * r.1, by omega⟩ := by rw [hY00_11]
          _ = -(0 - -A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1, by omega⟩) := by rw [← h00]
          _ = -A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * r.1, by omega⟩ := by ring
    -- Construct lam and X0 explicitly
    let lam : ℚ := (1 / 5) * qSum 5 (fun p => A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩)
    let X0 : CMat5 := fun p q =>
      if p = q then (0, A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩ - lam)
      else (A ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩, A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * q.1, by omega⟩)
    refine ⟨X0, ?_, lam, ?_⟩
    · constructor
      · intro p q
        dsimp only [X0]
        by_cases hpq : p = q
        · rw [if_pos hpq.symm, if_pos hpq, hpq]
          exact Prod.ext rfl (by unfold gNeg gConj; dsimp; ring)
        · rw [if_neg (Ne.symm hpq), if_neg hpq]
          have h1 := hcl p q hpq
          apply g_ext
          · unfold gNeg gConj; dsimp; exact hA ⟨2 * p.1, by omega⟩ ⟨2 * q.1, by omega⟩
          · unfold gNeg gConj; dsimp; rw [hA ⟨2 * p.1, by omega⟩ ⟨2 * q.1 + 1, by omega⟩, h1.2]
      · dsimp only [X0]
        have hdiag : ∀ p : Fin 5,
            (if p = p then ((0 : ℚ), A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩ - lam)
             else (A ⟨2 * p.1, by omega⟩ ⟨2 * p.1, by omega⟩, A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩)) =
            (0, A ⟨2 * p.1 + 1, by omega⟩ ⟨2 * p.1, by omega⟩ - lam) := fun p => if_pos rfl
        rw [gSum_ext hdiag]
        dsimp only [lam]
        simp only [gSum, qSum, gAdd]
        apply g_ext
        · dsimp; ring
        · dsimp; ring
    · funext μ ν
      unfold mat10Add mat10Smul iotaB matJ
      dsimp only [X0]
      let p : Fin 5 := ⟨μ.1 / 2, by omega⟩
      let q : Fin 5 := ⟨ν.1 / 2, by omega⟩
      have hμ_cases : μ = ⟨2 * p.1, by omega⟩ ∨ μ = ⟨2 * p.1 + 1, by omega⟩ := by
        have := μ.2; by_cases h : μ.1 % 2 = 0
        · left; exact Fin.ext (by dsimp [p]; omega)
        · right; exact Fin.ext (by dsimp [p]; omega)
      have hν_cases : ν = ⟨2 * q.1, by omega⟩ ∨ ν = ⟨2 * q.1 + 1, by omega⟩ := by
        have := ν.2; by_cases h : ν.1 % 2 = 0
        · left; exact Fin.ext (by dsimp [q]; omega)
        · right; exact Fin.ext (by dsimp [q]; omega)
      have hdiag0 : ∀ k : Fin 10, A k k = 0 := by
        intro k; have h := hA k k
        calc A k k = (A k k + A k k) / 2 := by ring
          _ = (A k k + -A k k) / 2 := by rw [← h]
          _ = 0 := by ring
      by_cases hpq : p = q
      · have hdiv : p.1 = q.1 := congrArg Fin.val hpq
        rcases hμ_cases with hμ | hμ <;> rcases hν_cases with hν | hν
        · rw [hμ, hν]
          have heq : (⟨2 * p.1, by omega⟩ : Fin 10) = ⟨2 * q.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hdiag0]
          simp only [show (2 * q.1) % 2 = 0 by omega, show (2 * q.1) / 2 = q.1 by omega, ↓reduceIte,
                     show (0 : ℕ) ≠ 1 by omega, and_false, false_and]
          ring
        · rw [hμ, hν]
          have heq : (⟨2 * q.1 + 1, by omega⟩ : Fin 10) = ⟨2 * p.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          simp only [show (2 * p.1) % 2 = 0 by omega, show (2 * p.1 + 1) % 2 = 1 by omega,
                     show (2 * p.1) / 2 = p.1 by omega, show (2 * p.1 + 1) / 2 = p.1 by omega,
                     show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, and_self]
          rw [hA ⟨2 * p.1, by omega⟩ ⟨2 * p.1 + 1, by omega⟩]; ring
        · rw [hμ, hν]
          have heq : (⟨2 * q.1, by omega⟩ : Fin 10) = ⟨2 * p.1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq]
          simp only [show (2 * p.1 + 1) % 2 = 1 by omega, show (2 * p.1) % 2 = 0 by omega,
                     show (2 * p.1 + 1) / 2 = p.1 by omega, show (2 * p.1) / 2 = p.1 by omega,
                     show (1 : ℕ) ≠ 0 by omega, show (0 : ℕ) ≠ 1 by omega,
                     ↓reduceIte, and_self]
          ring
        · rw [hμ, hν]
          have heq : (⟨2 * p.1 + 1, by omega⟩ : Fin 10) = ⟨2 * q.1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [heq, hdiag0]
          simp only [show (2 * q.1 + 1) % 2 = 1 by omega, show (2 * q.1 + 1) / 2 = q.1 by omega,
                     show (1 : ℕ) ≠ 0 by omega, ↓reduceIte, and_false, false_and]
          ring
      · have hdiv : p.1 ≠ q.1 := fun h => hpq (Fin.ext h)
        have hc := hcl p q hpq
        rcases hμ_cases with hμ | hμ <;> rcases hν_cases with hν | hν
        · rw [hμ, hν]
          simp only [show (2 * p.1) % 2 = 0 by omega, show (2 * q.1) % 2 = 0 by omega,
                     show (2 * p.1) / 2 = p.1 by omega, show (2 * q.1) / 2 = q.1 by omega,
                     hdiv, hpq, ↓reduceIte]
          ring
        · rw [hμ, hν]
          simp only [show (2 * p.1) % 2 = 0 by omega, show (2 * q.1 + 1) % 2 = 1 by omega,
                     show (1 : ℕ) ≠ 0 by omega,
                     show (2 * p.1) / 2 = p.1 by omega, show (2 * q.1 + 1) / 2 = q.1 by omega,
                     hdiv, hpq, ↓reduceIte]
          rw [hc.2]; ring
        · rw [hμ, hν]
          simp only [show (2 * p.1 + 1) % 2 = 1 by omega, show (2 * q.1) % 2 = 0 by omega,
                     show (1 : ℕ) ≠ 0 by omega,
                     show (2 * p.1 + 1) / 2 = p.1 by omega, show (2 * q.1) / 2 = q.1 by omega,
                     hdiv, hpq, ↓reduceIte]
          ring
        · rw [hμ, hν]
          simp only [show (2 * p.1 + 1) % 2 = 1 by omega, show (2 * q.1 + 1) % 2 = 1 by omega,
                     show (1 : ℕ) ≠ 0 by omega,
                     show (2 * p.1 + 1) / 2 = p.1 by omega, show (2 * q.1 + 1) / 2 = q.1 by omega,
                     hdiv, hpq, ↓reduceIte]
          rw [← hc.1]; ring
  · rintro ⟨X0, hX0, lam, hAeq⟩ X hX
    refine ⟨cmat5Bracket X0 X, isSu5_cmat5Bracket hX0 hX, ?_⟩
    rw [hAeq, mat10Bracket_add_smul, iotaB_bracket, mat10Bracket_matJ_iotaB]
    funext μ ν; unfold mat10Add mat10Smul; ring

private theorem centralizer_iff (A : Mat10) (hA : IsSo10 A) :
    (∀ X : CMat5, IsSu5 X → mat10Bracket A (iotaB X) = fun _ _ => 0) ↔
      ∃ lam : ℚ, A = mat10Smul lam matJ := by
  constructor
  · intro hcent
    have hnorm : ∀ X : CMat5, IsSu5 X → ∃ Y : CMat5, IsSu5 Y ∧ mat10Bracket A (iotaB X) = iotaB Y := by
      intro X hX
      refine ⟨fun _ _ => (0, 0), ⟨fun _ _ => rfl,
        by simp only [gSum, gAdd]; apply g_ext <;> dsimp <;> ring⟩, ?_⟩
      rw [hcent X hX]
      funext μ ν; unfold iotaB; split_ifs <;> rfl
    rcases (normalizer_iff A hA).mp hnorm with ⟨X0, hX0, lam, hAeq⟩
    -- Show [X0, X] = 0 for all X ∈ su(5), hence X0 = 0
    have hcomm : ∀ X : CMat5, IsSu5 X → cmat5Bracket X0 X = fun _ _ => (0, 0) := by
      intro X hX
      have h0 := hcent X hX
      rw [hAeq, mat10Bracket_add_smul, iotaB_bracket, mat10Bracket_matJ_iotaB] at h0
      funext p q
      have hre := congrFun (congrFun h0 ⟨2 * p.1, by omega⟩) ⟨2 * q.1, by omega⟩
      have him := congrFun (congrFun h0 ⟨2 * p.1 + 1, by omega⟩) ⟨2 * q.1, by omega⟩
      unfold mat10Add mat10Smul iotaB at hre him
      rw [if_pos (by dsimp; omega), if_pos (by dsimp; omega)] at hre
      rw [if_neg (by dsimp; omega), if_pos (by dsimp; omega)] at him
      have hp1 : (⟨(2 * p.1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
      have hp2 : (⟨(2 * p.1 + 1) / 2, by omega⟩ : Fin 5) = p := Fin.ext (by dsimp; omega)
      have hq1 : (⟨(2 * q.1) / 2, by omega⟩ : Fin 5) = q := Fin.ext (by dsimp; omega)
      rw [hp1, hq1] at hre; rw [hp2, hq1] at him
      apply g_ext <;> dsimp
      · calc (cmat5Bracket X0 X p q).1 = (cmat5Bracket X0 X p q).1 + lam * 0 := by ring
          _ = 0 := hre
      · calc (cmat5Bracket X0 X p q).2 = (cmat5Bracket X0 X p q).2 + lam * 0 := by ring
          _ = 0 := him
    -- Off-diagonal entries of X0 vanish by commuting with diag(i at p, -i at q)
    have hoff : ∀ p q : Fin 5, p ≠ q → X0 p q = (0, 0) := by
      intro p q hpq
      let d : Fin 5 → ℚ := fun k => if k = p then 1 else if k = q then -1 else 0
      have hd_tr : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by
        have h : ∀ k : Fin 5, d k = (if k = p then 1 else 0) + (if k = q then -1 else 0) := by
          intro k; dsimp only [d]
          by_cases h1 : k = p
          · have h2 : k ≠ q := fun h => hpq (h1.symm.trans h)
            rw [if_pos h1, if_pos h1, if_neg h2]; ring
          · rw [if_neg h1, if_neg h1]; ring
        have hs : qSum 5 d = 0 := by
          rw [qSum_ext h, qSum_add, qSum_single p (fun _ => (1 : ℚ)), qSum_single q (fun _ => (-1 : ℚ))]; ring
        simp only [qSum] at hs
        calc d 0 + d 1 + d 2 + d 3 + d 4 = 0 + d 0 + d 1 + d 2 + d 3 + d 4 := by ring
          _ = 0 := hs
      have h0 := congrFun (congrFun (hcomm (diagSu5 d) (isSu5_diagSu5 hd_tr)) p) q
      unfold cmat5Bracket cmat5Mul diagSu5 at h0
      have hsum1 : gSum 5 (fun r => gMul (X0 p r) (if r = q then (0, d r) else (0, 0))) = gMul (X0 p q) (0, d q) := by
        rw [gSum_ext (g := fun r => if r = q then gMul (X0 p r) (0, d r) else (0, 0)) (fun r => by
          by_cases hr : r = q
          · rw [if_pos hr, if_pos hr]
          · rw [if_neg hr, if_neg hr, gMul_zero])]
        exact gSum_single q _
      have hsum2 : gSum 5 (fun r => gMul (if p = r then (0, d p) else (0, 0)) (X0 r q)) = gMul (0, d p) (X0 p q) := by
        rw [gSum_ext (g := fun r => if r = p then gMul (0, d p) (X0 r q) else (0, 0)) (fun r => by
          by_cases hr : r = p
          · subst hr; rw [if_pos rfl, if_pos rfl]
          · rw [if_neg (Ne.symm hr), if_neg hr, gZero_mul])]
        exact gSum_single p _
      rw [hsum1, hsum2] at h0
      have hdp : d p = 1 := by dsimp only [d]; rw [if_pos rfl]
      have hdq : d q = -1 := by dsimp only [d]; rw [if_neg hpq.symm, if_pos rfl]
      rw [hdp, hdq] at h0
      apply g_ext
      · have h2 := congrArg Prod.snd h0; unfold gSub gMul at h2; dsimp at h2
        calc (X0 p q).1 = -((X0 p q).1 * -1 + (X0 p q).2 * 0 - (0 * (X0 p q).2 + 1 * (X0 p q).1)) / 2 := by ring
          _ = -0 / 2 := by rw [h2]
          _ = 0 := by ring
      · have h1 := congrArg Prod.fst h0; unfold gSub gMul at h1; dsimp at h1
        calc (X0 p q).2 = ((X0 p q).1 * 0 - (X0 p q).2 * -1 - (0 * (X0 p q).1 - 1 * (X0 p q).2)) / 2 := by ring
          _ = 0 / 2 := by rw [h1]
          _ = 0 := by ring
    -- Diagonal entries of X0 are all equal by commuting with realSkewSu5 p q
    have hdiag_eq : ∀ p q : Fin 5, X0 p p = X0 q q := by
      intro p q
      by_cases hpq : p = q
      · rw [hpq]
      · have h0 := congrFun (congrFun (hcomm (realSkewSu5 p q) (isSu5_realSkewSu5 hpq)) p) q
        unfold cmat5Bracket cmat5Mul at h0
        have h1 : gSum 5 (fun r => gMul (X0 p r) (realSkewSu5 p q r q)) = X0 p p := by
          rw [gSum_ext (g := fun r => if r = p then gMul (X0 p r) (1, 0) else (0, 0)) (fun r => by
            by_cases hr : r = p
            · rw [if_pos hr, hr]; unfold realSkewSu5; rw [if_pos ⟨rfl, rfl⟩]
            · rw [if_neg hr, hoff p r (Ne.symm hr), gZero_mul])]
          rw [gSum_single, gMul_one]
        have h2 : gSum 5 (fun r => gMul (realSkewSu5 p q p r) (X0 r q)) = X0 q q := by
          rw [gSum_ext (g := fun r => if r = q then gMul (1, 0) (X0 r q) else (0, 0)) (fun r => by
            by_cases hr : r = q
            · rw [if_pos hr, hr]; unfold realSkewSu5; rw [if_pos ⟨rfl, rfl⟩]
            · rw [if_neg hr, hoff r q hr, gMul_zero])]
          rw [gSum_single, gOne_mul]
        rw [h1, h2] at h0
        apply g_ext
        · have ha := congrArg Prod.fst h0; unfold gSub at ha; dsimp at ha
          calc (X0 p p).1 = ((X0 p p).1 - (X0 q q).1) + (X0 q q).1 := by ring
            _ = 0 + (X0 q q).1 := by rw [ha]
            _ = (X0 q q).1 := by ring
        · have hb := congrArg Prod.snd h0; unfold gSub at hb; dsimp at hb
          calc (X0 p p).2 = ((X0 p p).2 - (X0 q q).2) + (X0 q q).2 := by ring
            _ = 0 + (X0 q q).2 := by rw [hb]
            _ = (X0 q q).2 := by ring
    -- Since tr(X0) = 0 and all diagonal entries are equal, X0 = 0
    have hX0_zero : X0 = fun _ _ => (0, 0) := by
      funext p q
      by_cases hpq : p = q
      · rw [hpq]
        have htr := hX0.2
        have h5 : gSum 5 (fun r => X0 r r) = (5 * (X0 q q).1, 5 * (X0 q q).2) := by
          rw [gSum_ext (fun r => hdiag_eq r q)]
          simp only [gSum, gAdd]; apply g_ext <;> dsimp <;> ring
        rw [h5] at htr
        apply g_ext
        · have h1 := congrArg Prod.fst htr; dsimp at h1
          calc (X0 q q).1 = (5 * (X0 q q).1) / 5 := by ring
            _ = 0 / 5 := by rw [h1]
            _ = 0 := by ring
        · have h2 := congrArg Prod.snd htr; dsimp at h2
          calc (X0 q q).2 = (5 * (X0 q q).2) / 5 := by ring
            _ = 0 / 5 := by rw [h2]
            _ = 0 := by ring
      · exact hoff p q hpq
    refine ⟨lam, ?_⟩
    rw [hAeq, hX0_zero]
    funext μ ν; unfold mat10Add iotaB; split_ifs <;> ring
  · rintro ⟨lam, hAeq⟩ X _
    rw [hAeq]
    have h : mat10Bracket (mat10Smul lam matJ) (iotaB X) =
        mat10Smul lam (mat10Bracket matJ (iotaB X)) := by
      funext μ ν; simp only [mat10Bracket, mat10Smul, mat10Mul, qSum]; ring
    rw [h, mat10Bracket_matJ_iotaB]
    funext μ ν; unfold mat10Smul; ring

private theorem part2_proof : Part2 := by
  refine ⟨⟨matG1_orth, ?_⟩,
          ⟨matG2_orth, by change (1 : ℚ) * (-1) * 1 * (-1) * 1 * 1 * 1 * 1 * 1 * 1 = 1; norm_num, spinG2_preservesChirality, spinG2_sq,
           fun A _ => spinG2_intertwines A, ?_⟩,
          centralizer_iff, normalizer_iff⟩
  · -- Witness X = diag(i, -i, 0, 0, 0) for matG1 conjugating iotaB/iotaA to distinct homomorphisms
    let d : Fin 5 → ℚ := fun k => if k.1 = 0 then 1 else if k.1 = 1 then -1 else 0
    have hd : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by change (1 : ℚ) + (-1) + 0 + 0 + 0 = 0; norm_num
    have hG1_conj01 : ∀ A : Mat10,
        mat10Mul matG1 (mat10Mul A (mat10Transpose matG1)) 0 1 = A 2 3 := by
      intro A
      unfold mat10Mul mat10Transpose
      have hrow0 : ∀ κ : Fin 10, matG1 0 κ = if κ = 2 then 1 else 0 := by decide
      have hrow1 : ∀ τ : Fin 10, matG1 1 τ = if τ = 3 then 1 else 0 := by decide
      rw [qSum_ext (g := fun κ => if κ = 2 then (1 : ℚ) * qSum 10 (fun τ => A κ τ * matG1 1 τ) else 0) (fun κ => by
        rw [hrow0 κ]; split_ifs <;> ring)]
      rw [qSum_single]
      rw [qSum_ext (g := fun τ => if τ = 3 then A 2 τ * (1 : ℚ) else 0) (fun τ => by
        rw [hrow1 τ]; split_ifs <;> ring)]
      rw [qSum_single]; ring
    refine ⟨diagSu5 d, isSu5_diagSu5 hd, ?_, ?_⟩
    · intro heq
      have h01 := congrFun (congrFun heq 0) 1
      rw [hG1_conj01] at h01
      have hvalL : iotaB (diagSu5 d) 2 3 = 1 := by decide
      have hvalR : iotaB (diagSu5 d) 0 1 = -1 := by decide
      rw [hvalL, hvalR] at h01
      exact absurd h01 (by decide)
    · intro heq
      have h01 := congrFun (congrFun heq 0) 1
      rw [hG1_conj01] at h01
      have hvalL : iotaA (diagSu5 d) 2 3 = -1 := by decide
      have hvalR : iotaA (diagSu5 d) 0 1 = 1 := by decide
      rw [hvalL, hvalR] at h01
      exact absurd h01 (by decide)
  · -- Witness X = realSkewSu5 0 2: g2 flips (1,5) to -1 while keeping (0,4) = +1
    refine ⟨realSkewSu5 0 2, isSu5_realSkewSu5 (by decide), fun Y _ => ⟨?_, ?_⟩⟩
    · intro heq
      have h04 := congrFun (congrFun heq 0) 4
      have h15 := congrFun (congrFun heq 1) 5
      unfold matG2 at h04 h15
      rw [diagMat10_conj] at h04 h15
      have hYeq : iotaB Y 0 4 = iotaB Y 1 5 := rfl
      rw [hYeq] at h04
      have hval04 : (if (0 : Fin 10).1 = 1 ∨ (0 : Fin 10).1 = 3 then (-1 : ℚ) else 1) *
          iotaB (realSkewSu5 0 2) 0 4 *
          (if (4 : Fin 10).1 = 1 ∨ (4 : Fin 10).1 = 3 then (-1 : ℚ) else 1) = 1 := by
        change (1 : ℚ) * 1 * 1 = 1; norm_num
      have hval15 : (if (1 : Fin 10).1 = 1 ∨ (1 : Fin 10).1 = 3 then (-1 : ℚ) else 1) *
          iotaB (realSkewSu5 0 2) 1 5 *
          (if (5 : Fin 10).1 = 1 ∨ (5 : Fin 10).1 = 3 then (-1 : ℚ) else 1) = -1 := by
        change (-1 : ℚ) * 1 * 1 = -1; norm_num
      rw [hval04] at h04; rw [hval15] at h15
      exact absurd (h04.trans h15.symm) (by decide)
    · intro heq
      have h04 := congrFun (congrFun heq 0) 4
      have h15 := congrFun (congrFun heq 1) 5
      unfold matG2 at h04 h15
      rw [diagMat10_conj] at h04 h15
      have hYeq : iotaA Y 0 4 = iotaA Y 1 5 := rfl
      rw [hYeq] at h04
      have hval04 : (if (0 : Fin 10).1 = 1 ∨ (0 : Fin 10).1 = 3 then (-1 : ℚ) else 1) *
          iotaA (realSkewSu5 0 2) 0 4 *
          (if (4 : Fin 10).1 = 1 ∨ (4 : Fin 10).1 = 3 then (-1 : ℚ) else 1) = 1 := by
        change (1 : ℚ) * 1 * 1 = 1; norm_num
      have hval15 : (if (1 : Fin 10).1 = 1 ∨ (1 : Fin 10).1 = 3 then (-1 : ℚ) else 1) *
          iotaA (realSkewSu5 0 2) 1 5 *
          (if (5 : Fin 10).1 = 1 ∨ (5 : Fin 10).1 = 3 then (-1 : ℚ) else 1) = -1 := by
        change (-1 : ℚ) * 1 * 1 = -1; norm_num
      rw [hval04] at h04; rw [hval15] at h15
      exact absurd (h04.trans h15.symm) (by decide)

/-! ### Section 5: Proof of `Part3` (Outer Automorphism & Chiral Exchange `16_+ ↔ 16_-`) -/

private def evenTrace (M : SMat) : G :=
  gSum 32 (fun s => if bitCount s % 2 = 0 then M s s else (0, 0))

private def sMatPow (M : SMat) : ℕ → SMat
  | 0 => sMatId
  | k + 1 => sMatMul M (sMatPow M k)

private theorem evenTrace_eq_of_eqOnEven {M N : SMat} (h : EqOnEven M N) :
    evenTrace M = evenTrace N := by
  unfold evenTrace
  apply gSum_ext; intro s
  by_cases hs : bitCount s % 2 = 0
  · rw [if_pos hs, if_pos hs]; exact h s s hs hs
  · rw [if_neg hs, if_neg hs]

private theorem evenTrace_comm {A B : SMat}
    (hA : PreservesChirality A) (hB : PreservesChirality B) :
    evenTrace (sMatMul A B) = evenTrace (sMatMul B A) := by
  unfold evenTrace sMatMul
  have h1 : gSum 32 (fun s => if bitCount s % 2 = 0 then gSum 32 (fun u => gMul (A s u) (B u s)) else (0, 0)) =
      gSum 32 (fun s => gSum 32 (fun u => if bitCount s % 2 = 0 ∧ bitCount u % 2 = 0 then gMul (A s u) (B u s) else (0, 0))) := by
    apply gSum_ext; intro s
    by_cases hs : bitCount s % 2 = 0
    · rw [if_pos hs]
      apply gSum_ext; intro u
      by_cases hu : bitCount u % 2 = 0
      · rw [if_pos ⟨hs, hu⟩]
      · rw [if_neg (fun h => hu h.2), hA s u (by unfold isEvenSpinor; exact ⟨fun _ => hu, fun _ => hs⟩), gZero_mul]
    · rw [if_neg hs, gSum_ext (g := fun _ => (0, 0)) (fun u => if_neg (fun h => hs h.1)), gSum_zero]
  have h2 : gSum 32 (fun s => if bitCount s % 2 = 0 then gSum 32 (fun u => gMul (B s u) (A u s)) else (0, 0)) =
      gSum 32 (fun s => gSum 32 (fun u => if bitCount s % 2 = 0 ∧ bitCount u % 2 = 0 then gMul (B s u) (A u s) else (0, 0))) := by
    apply gSum_ext; intro s
    by_cases hs : bitCount s % 2 = 0
    · rw [if_pos hs]
      apply gSum_ext; intro u
      by_cases hu : bitCount u % 2 = 0
      · rw [if_pos ⟨hs, hu⟩]
      · rw [if_neg (fun h => hu h.2), hB s u (by unfold isEvenSpinor; exact ⟨fun _ => hu, fun _ => hs⟩), gZero_mul]
    · rw [if_neg hs, gSum_ext (g := fun _ => (0, 0)) (fun u => if_neg (fun h => hs h.1)), gSum_zero]
  rw [h1, h2, gSum_swap]
  apply gSum_ext; intro u; apply gSum_ext; intro s
  by_cases h : bitCount u % 2 = 0 ∧ bitCount s % 2 = 0
  · rw [if_pos ⟨h.2, h.1⟩, if_pos h, gMul_comm]
  · rw [if_neg (fun h' => h ⟨h'.2, h'.1⟩), if_neg h]

private theorem preservesChirality_mul {A B : SMat}
    (hA : PreservesChirality A) (hB : PreservesChirality B) :
    PreservesChirality (sMatMul A B) := by
  intro s t hpar
  unfold sMatMul
  rw [gSum_ext (g := fun _ => (0, 0)) (fun u => by
    by_cases hu : isEvenSpinor u
    · by_cases hs : isEvenSpinor s
      · rw [hB u t ⟨fun _ => hpar.mp hs, fun _ => hu⟩, gMul_zero]
      · rw [hA s u ⟨fun h => absurd h hs, fun h => absurd hu h⟩, gZero_mul]
    · by_cases hs : isEvenSpinor s
      · rw [hA s u ⟨fun _ => hu, fun _ => hs⟩, gZero_mul]
      · rw [hB u t ⟨fun h => absurd h hu, fun h => absurd (hpar.mpr h) hs⟩, gMul_zero]), gSum_zero]

private theorem eqOnEven_mul_congr {A A' B B' : SMat}
    (hA : PreservesChirality A) (hA' : PreservesChirality A')
    (heqA : EqOnEven A A') (heqB : EqOnEven B B') :
    EqOnEven (sMatMul A B) (sMatMul A' B') := by
  intro s t hs ht
  unfold sMatMul
  apply gSum_ext; intro u
  by_cases hu : isEvenSpinor u
  · rw [heqA s u hs hu, heqB u t hu ht]
  · rw [hA s u (by tauto), hA' s u (by tauto), gZero_mul, gZero_mul]

private theorem evenTrace_pow_intertwiner {P Pinv A B : SMat}
    (hP : PreservesChirality P) (hPinv : PreservesChirality Pinv)
    (hA : PreservesChirality A) (hB : PreservesChirality B)
    (hPPinv : EqOnEven (sMatMul P Pinv) sMatId)
    (hPinvP : EqOnEven (sMatMul Pinv P) sMatId)
    (hint : EqOnEven (sMatMul P A) (sMatMul B P)) :
    ∀ k : ℕ, evenTrace (sMatPow A k) = evenTrace (sMatPow B k) := by
  have hpow_chir : ∀ (M : SMat), PreservesChirality M → ∀ k, PreservesChirality (sMatPow M k) := by
    intro M hM k
    induction k with
    | zero =>
      intro s t hpar; unfold sMatPow sMatId
      rw [if_neg (fun h => by rw [h] at hpar; have hnp : ¬isEvenSpinor _ := fun hp => hpar.mp hp hp; exact hnp (hpar.mpr hnp))]
    | succ k ih => exact preservesChirality_mul hM ih
  have hpow_int : ∀ k, EqOnEven (sMatMul P (sMatPow A k)) (sMatMul (sMatPow B k) P) := by
    intro k
    induction k with
    | zero =>
      intro s t _ _
      unfold sMatPow; rw [sMatMul_id_right, sMatMul_id_left]
    | succ k ih =>
      unfold sMatPow
      intro s t hs ht
      calc sMatMul P (sMatMul A (sMatPow A k)) s t
          = sMatMul (sMatMul P A) (sMatPow A k) s t := by rw [sMatMul_assoc]
        _ = sMatMul (sMatMul B P) (sMatPow A k) s t :=
            eqOnEven_mul_congr (preservesChirality_mul hP hA) (preservesChirality_mul hB hP) hint (fun _ _ _ _ => rfl) s t hs ht
        _ = sMatMul B (sMatMul P (sMatPow A k)) s t := by rw [sMatMul_assoc]
        _ = sMatMul B (sMatMul (sMatPow B k) P) s t :=
            eqOnEven_mul_congr hB hB (fun _ _ _ _ => rfl) ih s t hs ht
        _ = sMatMul (sMatMul B (sMatPow B k)) P s t := by rw [sMatMul_assoc]
  intro k
  have h1 : EqOnEven (sMatMul (sMatMul (sMatPow B k) P) Pinv) (sMatPow B k) := by
    intro s t hs ht
    rw [sMatMul_assoc]
    calc sMatMul (sMatPow B k) (sMatMul P Pinv) s t
        = sMatMul (sMatPow B k) sMatId s t :=
          eqOnEven_mul_congr (hpow_chir B hB k) (hpow_chir B hB k) (fun _ _ _ _ => rfl) hPPinv s t hs ht
      _ = sMatPow B k s t := by rw [sMatMul_id_right]
  have h2 : EqOnEven (sMatMul (sMatMul P (sMatPow A k)) Pinv) (sMatPow B k) := by
    intro s t hs ht
    rw [← h1 s t hs ht]
    exact eqOnEven_mul_congr (preservesChirality_mul hP (hpow_chir A hA k))
      (preservesChirality_mul (hpow_chir B hB k) hP) (hpow_int k) (fun _ _ _ _ => rfl) s t hs ht
  have h3 : EqOnEven (sMatMul Pinv (sMatMul P (sMatPow A k))) (sMatPow A k) := by
    intro s t hs ht
    rw [← sMatMul_assoc]
    calc sMatMul (sMatMul Pinv P) (sMatPow A k) s t
        = sMatMul sMatId (sMatPow A k) s t :=
          eqOnEven_mul_congr (preservesChirality_mul hPinv hP)
            (fun u v hpar => by unfold sMatId; rw [if_neg (fun h => by rw [h] at hpar; have hnp : ¬isEvenSpinor _ := fun hp => hpar.mp hp hp; exact hnp (hpar.mpr hnp))])
            hPinvP (fun _ _ _ _ => rfl) s t hs ht
      _ = sMatPow A k s t := by rw [sMatMul_id_left]
  calc evenTrace (sMatPow A k)
      = evenTrace (sMatMul Pinv (sMatMul P (sMatPow A k))) := (evenTrace_eq_of_eqOnEven h3).symm
    _ = evenTrace (sMatMul (sMatMul P (sMatPow A k)) Pinv) :=
        evenTrace_comm hPinv (preservesChirality_mul hP (hpow_chir A hA k))
    _ = evenTrace (sMatPow B k) := evenTrace_eq_of_eqOnEven h2

private theorem extDeriv_diag (d : Fin 5 → ℚ) (s t : Fin 32) :
    extDeriv (diagSu5 d) s t =
      if s = t then
        (0, qSum 5 (fun k => if hasBit s k then d k else 0))
      else (0, 0) := by
  have haDag_aAnn_diag : ∀ (k : Fin 5) (s t : Fin 32),
      sMatMul (aDag k) (aAnn k) s t = if s = t ∧ hasBit s k = true then (1, 0) else (0, 0) := by
    intro k s t
    have haDag_single : ∀ (u v : Fin 32),
        aDag k u v = if u = toggleBit v k then
          intPairToG (if hasBit v k = false then (jwSignInt v k, 0) else (0, 0)) else (0, 0) := by
      intro u v; unfold aDag intPairToG gOfRat
      by_cases h1 : u = toggleBit v k
      · rw [if_pos h1]
        cases hb : hasBit v k
        · rw [if_pos ⟨rfl, h1⟩, if_pos rfl, jwSign_eq_int]; apply g_ext <;> dsimp
        · rw [if_neg (by simp), if_neg (by simp)]; rfl
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
    have haAnn_single : ∀ (u v : Fin 32),
        aAnn k u v = if u = toggleBit v k then
          intPairToG (if hasBit v k = true then (jwSignInt v k, 0) else (0, 0)) else (0, 0) := by
      intro u v; unfold aAnn intPairToG gOfRat
      by_cases h1 : u = toggleBit v k
      · rw [if_pos h1]
        cases hb : hasBit v k
        · rw [if_neg (by simp), if_neg (by simp)]; rfl
        · rw [if_pos ⟨rfl, h1⟩, if_pos rfl, jwSign_eq_int]; apply g_ext <;> dsimp
      · rw [if_neg h1, if_neg (fun h => h1 h.2)]
    unfold sMatMul
    rw [gSum_ext (g := fun u => if u = toggleBit t k then
        gMul (aDag k s u) (intPairToG (if hasBit t k = true then (jwSignInt t k, 0) else (0, 0))) else (0, 0)) (fun u => by
      rw [haAnn_single]
      by_cases hu : u = toggleBit t k <;> [rw [if_pos hu, if_pos hu]; rw [if_neg hu, if_neg hu, gMul_zero]])]
    rw [gSum_single, haDag_single, toggleBit_invol]
    have hint : ∀ (k : Fin 5) (t : Fin 32),
        intPairMul
          (if hasBit (toggleBit t k) k = false then (jwSignInt (toggleBit t k) k, 0) else (0, 0))
          (if hasBit t k = true then (jwSignInt t k, 0) else (0, 0)) =
        if hasBit t k = true then (1, 0) else (0, 0) := by decide
    by_cases hst : s = t
    · rw [if_pos hst, ← intPairToG_mul, hint k t, hst]
      by_cases hb : hasBit t k = true
      · rw [if_pos hb, if_pos ⟨rfl, hb⟩]; rfl
      · rw [if_neg hb, if_neg (fun h => hb h.2)]; rfl
    · rw [if_neg hst, gZero_mul, if_neg (fun h => hst h.1)]
  unfold extDeriv diagSu5
  have hinner : ∀ p : Fin 5,
      gSum 5 (fun q => gMul (if p = q then (0, d p) else (0, 0)) (sMatMul (aDag p) (aAnn q) s t)) =
      gMul (0, d p) (sMatMul (aDag p) (aAnn p) s t) := by
    intro p
    rw [gSum_ext (g := fun q => if q = p then gMul (0, d p) (sMatMul (aDag p) (aAnn q) s t) else (0, 0)) (fun q => by
      by_cases h : p = q
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), gZero_mul])]
    exact gSum_single p _
  rw [gSum_ext hinner]
  by_cases hst : s = t
  · rw [if_pos hst]
    have hterm : ∀ p : Fin 5,
        gMul (0, d p) (sMatMul (aDag p) (aAnn p) s t) = (0, if hasBit s p then d p else 0) := by
      intro p; rw [haDag_aAnn_diag]
      cases hb : hasBit s p
      · rw [if_neg (by simp), gMul_zero]; rfl
      · rw [if_pos ⟨hst, rfl⟩, gMul_one]; rfl
    rw [gSum_ext hterm]
    simp only [gSum, qSum, gAdd]
    exact Prod.ext (by dsimp; ring) rfl
  · rw [if_neg hst]
    have h0 : ∀ p : Fin 5, gMul (0, d p) (sMatMul (aDag p) (aAnn p) s t) = (0, 0) := by
      intro p; rw [haDag_aAnn_diag, if_neg (fun h => hst h.1), gMul_zero]
    rw [gSum_ext h0, gSum_zero]

private theorem sMatPow_diag_imag (w : Fin 32 → ℚ) :
    ∀ k (s t : Fin 32),
      sMatPow (fun u v => if u = v then (0, w u) else (0, 0)) k s t =
        if s = t then
          match k % 4 with
          | 0 => (w s ^ k, 0)
          | 1 => (0, w s ^ k)
          | 2 => (-(w s ^ k), 0)
          | _ => (0, -(w s ^ k))
        else (0, 0) := by
  intro k
  induction k with
  | zero =>
    intro s t; unfold sMatPow sMatId
    by_cases h : s = t <;> [rw [if_pos h, if_pos h]; rw [if_neg h, if_neg h]]
    · simp
  | succ k ih =>
    intro s t
    change gSum 32 (fun u => gMul (if s = u then (0, w s) else (0, 0)) (sMatPow (fun u v => if u = v then (0, w u) else (0, 0)) k u t)) = _
    rw [gSum_ext (g := fun u => if u = s then gMul (0, w s) (sMatPow (fun u v => if u = v then (0, w u) else (0, 0)) k u t) else (0, 0)) (fun u => by
      by_cases h : s = u
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (Ne.symm h), gZero_mul])]
    rw [gSum_single, ih s t]
    by_cases h : s = t
    · rw [if_pos h, if_pos h]
      have hmod : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
      rcases hmod with hm | hm | hm | hm
      · have hm1 : (k + 1) % 4 = 1 := by omega
        rw [hm, hm1]; simp only [gMul]; apply g_ext <;> (dsimp; ring)
      · have hm1 : (k + 1) % 4 = 2 := by omega
        rw [hm, hm1]; simp only [gMul]; apply g_ext <;> (dsimp; ring)
      · have hm1 : (k + 1) % 4 = 3 := by omega
        rw [hm, hm1]; simp only [gMul]; apply g_ext <;> (dsimp; ring)
      · have hm1 : (k + 1) % 4 = 0 := by omega
        rw [hm, hm1]; simp only [gMul]; apply g_ext <;> (dsimp; ring)
    · rw [if_neg h, if_neg h, gMul_zero]

private theorem no_even_intertwiner_B_A :
    ¬∃ P Pinv : SMat, IsEvenIntertwiner P Pinv (fun X => rhoSpin (iotaB X)) (fun X => rhoSpin (iotaA X)) := by
  rintro ⟨P, Pinv, hP, hPinv, hPPinv, hPinvP, hint⟩
  let d : Fin 5 → ℚ := fun k => if k.1 = 0 then 4 else -1
  have hd_tr : d 0 + d 1 + d 2 + d 3 + d 4 = 0 := by dsimp [d]; ring
  have hH : IsSu5 (diagSu5 d) := isSu5_diagSu5 hd_tr
  have htr_eq := evenTrace_pow_intertwiner hP hPinv
    (rhoSpin_preservesChirality (iotaB (diagSu5 d)))
    (rhoSpin_preservesChirality (iotaA (diagSu5 d)))
    hPPinv hPinvP (hint (diagSu5 d) hH) 5
  have hB_diag : rhoSpin (iotaB (diagSu5 d)) =
      fun s t => if s = t then (0, qSum 5 (fun k => if hasBit s k then d k else 0)) else (0, 0) := by
    rw [rhoSpin_iotaB_eq_extDeriv hH]
    funext s t; exact extDeriv_diag d s t
  have hA_diag : rhoSpin (iotaA (diagSu5 d)) =
      fun s t => if s = t then (0, qSum 5 (fun k => if hasBit s k then -d k else 0)) else (0, 0) := by
    have hconj : cmat5Conj (diagSu5 d) = diagSu5 (fun k => -d k) := by
      funext p q; unfold cmat5Conj diagSu5 gConj
      by_cases h : p = q
      · rw [if_pos h, if_pos h]
      · rw [if_neg h, if_neg h]; apply g_ext <;> (dsimp; try ring)
    unfold iotaA
    rw [hconj, rhoSpin_iotaB_eq_extDeriv (isSu5_diagSu5 (by dsimp [d]; ring))]
    funext s t; exact extDeriv_diag (fun k => -d k) s t
  rw [hB_diag, hA_diag] at htr_eq
  -- Compute the imaginary part of evenTrace of 5th powers on Fin 32 via fast ℤ arithmetic
  let intSum : (n : ℕ) → (Fin n → ℤ) → ℤ := fun n f =>
    Nat.rec (motive := fun m => (Fin m → ℤ) → ℤ)
      (fun _ => 0)
      (fun m ih g => ih (fun i => g ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + g ⟨m, Nat.lt_succ_self m⟩)
      n f
  have hqSum_int : ∀ (n : ℕ) (f : Fin n → ℤ), qSum n (fun i => (f i : ℚ)) = (intSum n f : ℚ) := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih =>
      change qSum n (fun i => (f ⟨i.1, Nat.lt_succ_of_lt i.2⟩ : ℚ)) + (f ⟨n, Nat.lt_succ_self n⟩ : ℚ) =
        ((intSum n (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩) + f ⟨n, Nat.lt_succ_self n⟩ : ℤ) : ℚ)
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]; push_cast; rfl
  have hgSum_snd : ∀ (n : ℕ) (f : Fin n → G), (gSum n f).2 = qSum n (fun i => (f i).2) := by
    intro n f
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold gSum qSum gAdd; dsimp only
      rw [ih (fun i => f ⟨i.1, Nat.lt_succ_of_lt i.2⟩)]
  let dInt : Fin 5 → ℤ := fun k => if k.1 = 0 then 4 else -1
  have hd_cast : ∀ k : Fin 5, d k = (dInt k : ℚ) := by
    intro k; dsimp only [d, dInt]; split_ifs <;> norm_num
  have hwt_B : ∀ s : Fin 32,
      qSum 5 (fun k => if hasBit s k then d k else 0) =
      (intSum 5 (fun k => if hasBit s k then dInt k else 0) : ℚ) := by
    intro s
    rw [← hqSum_int]
    apply qSum_ext; intro k
    cases hasBit s k
    · simp
    · simp [hd_cast]
  have hwt_A : ∀ s : Fin 32,
      qSum 5 (fun k => if hasBit s k then -d k else 0) =
      (-(intSum 5 (fun k => if hasBit s k then dInt k else 0) : ℚ)) := by
    intro s
    rw [← hwt_B s, ← qSum_neg]
    apply qSum_ext; intro k
    cases hasBit s k <;> simp
  have hint_val : intSum 32 (fun s => if bitCount s % 2 = 0 then (intSum 5 (fun k => if hasBit s k then dInt k else 0)) ^ 5 else 0) = -240 := by
    decide
  have hvalB : (evenTrace (sMatPow (fun s t => if s = t then (0, qSum 5 (fun k => if hasBit s k then d k else 0)) else (0, 0)) 5)).2 = -240 := by
    unfold evenTrace
    rw [hgSum_snd]
    have hterm : ∀ s : Fin 32,
        (if bitCount s % 2 = 0 then
          sMatPow (fun s t => if s = t then (0, qSum 5 (fun k => if hasBit s k then d k else 0)) else (0, 0)) 5 s s
         else (0, 0)).2 =
        ((if bitCount s % 2 = 0 then (intSum 5 (fun k => if hasBit s k then dInt k else 0)) ^ 5 else 0 : ℤ) : ℚ) := by
      intro s
      rw [sMatPow_diag_imag _ 5 s s, if_pos rfl, hwt_B s]
      by_cases hs : bitCount s % 2 = 0
      · rw [if_pos hs, if_pos hs]; dsimp; push_cast; rfl
      · rw [if_neg hs, if_neg hs]; dsimp; try norm_num
    rw [qSum_ext hterm, hqSum_int, hint_val]; norm_num
  have hvalA : (evenTrace (sMatPow (fun s t => if s = t then (0, qSum 5 (fun k => if hasBit s k then -d k else 0)) else (0, 0)) 5)).2 = 240 := by
    unfold evenTrace
    rw [hgSum_snd]
    have hterm : ∀ s : Fin 32,
        (if bitCount s % 2 = 0 then
          sMatPow (fun s t => if s = t then (0, qSum 5 (fun k => if hasBit s k then -d k else 0)) else (0, 0)) 5 s s
         else (0, 0)).2 =
        (-((if bitCount s % 2 = 0 then (intSum 5 (fun k => if hasBit s k then dInt k else 0)) ^ 5 else 0 : ℤ) : ℚ)) := by
      intro s
      rw [sMatPow_diag_imag _ 5 s s, if_pos rfl, hwt_A s]
      by_cases hs : bitCount s % 2 = 0
      · rw [if_pos hs, if_pos hs]; dsimp; push_cast; ring
      · rw [if_neg hs, if_neg hs]; dsimp; try norm_num
    rw [qSum_ext hterm, qSum_neg, hqSum_int, hint_val]; norm_num
  have him := congrArg Prod.snd htr_eq
  rw [hvalB, hvalA] at him
  exact absurd him (by decide)

/-! #### `matC` and `gammaC` Outer Automorphism Properties -/

private theorem matC_orth : mat10Mul (mat10Transpose matC) matC = mat10Id := by
  funext μ ν
  unfold mat10Mul mat10Transpose matC diagMat10 mat10Id
  rw [qSum_ext (g := fun κ => if κ = μ then (if κ.1 % 2 = 0 then (1 : ℚ) else -1) *
      (if κ = ν then (if κ.1 % 2 = 0 then 1 else -1) else 0) else 0) (fun κ => by
    dsimp only
    by_cases h : κ = μ
    · subst h; simp
    · simp [h])]
  rw [qSum_single]
  by_cases h : μ = ν
  · rw [if_pos h, if_pos h]; split_ifs <;> ring
  · rw [if_neg h, if_neg h]; ring

private theorem matC_sq : mat10Mul matC matC = mat10Id := by
  have hsym : mat10Transpose matC = matC := by
    funext μ ν; unfold mat10Transpose matC diagMat10
    by_cases h : μ = ν
    · rw [if_pos h.symm, if_pos h, h]
    · rw [if_neg (Ne.symm h), if_neg h]
  calc mat10Mul matC matC = mat10Mul (mat10Transpose matC) matC := by rw [hsym]
    _ = mat10Id := matC_orth

private theorem matC_conj_iotaB (X : CMat5) :
    mat10Mul matC (mat10Mul (iotaB X) matC) = iotaA X := by
  funext μ ν
  unfold matC
  rw [diagMat10_conj]
  unfold iotaA iotaB cmat5Conj gConj
  by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0 <;>
    (simp only [hμ, hν, ↓reduceIte]; ring)

private theorem gammaC_sq : sMatMul gammaC gammaC = sMatId := by
  unfold gammaC
  have hneg_smul : ∀ (M : SMat), (fun u v => gNeg (M u v)) = (fun u v => gMul (-1, 0) (M u v)) := by
    intro M; funext u v; apply g_ext <;> unfold gNeg gMul <;> dsimp <;> ring
  have hP1 : ∀ (a b c d e : Fin 10),
      a ≠ b → a ≠ c → a ≠ d → a ≠ e →
      b ≠ c → b ≠ d → b ≠ e →
      c ≠ d → c ≠ e → d ≠ e →
      sMatMul (sMatMul (gammaMat a) (sMatMul (gammaMat b) (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e)))))
              (sMatMul (gammaMat a) (sMatMul (gammaMat b) (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e))))) =
        sMatId := by
    intro a b c d e hab hac had hae hbc hbd hbe hcd hce hde
    have hswap1 : ∀ (x y : Fin 10), x ≠ y →
        sMatMul (gammaMat x) (gammaMat y) = fun s t => gMul (-1, 0) (sMatMul (gammaMat y) (gammaMat x) s t) := by
      intro x y hxy; rw [gamma_anticomm_ne hxy, hneg_smul]
    have hcancel_m1 : ∀ (M : SMat), (fun s t => gMul (-1, 0) (gMul (-1, 0) (M s t))) = M := by
      intro M; funext s t; apply g_ext <;> unfold gMul <;> dsimp <;> ring
    -- Push a through b, c, d, e (4 swaps = +1)
    have ha_push : sMatMul (sMatMul (gammaMat b) (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e)))) (gammaMat a) =
        sMatMul (gammaMat a) (sMatMul (gammaMat b) (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e)))) := by
      funext s t
      rw [sMatMul_assoc, sMatMul_assoc, sMatMul_assoc, hswap1 e a hae.symm, sMatMul_smul_right_mat, sMatMul_smul_right_mat, sMatMul_smul_right_mat,
          ← sMatMul_assoc (gammaMat d), hswap1 d a had.symm, sMatMul_smul_left_mat, sMatMul_smul_right_mat, sMatMul_smul_right_mat,
          ← sMatMul_assoc (gammaMat c), ← sMatMul_assoc (gammaMat c), hswap1 c a hac.symm, sMatMul_smul_left_mat, sMatMul_smul_left_mat, sMatMul_smul_right_mat,
          ← sMatMul_assoc (gammaMat b), ← sMatMul_assoc (gammaMat b), ← sMatMul_assoc (gammaMat b), hswap1 b a hab.symm,
          sMatMul_smul_left_mat, sMatMul_smul_left_mat, sMatMul_smul_left_mat, sMatMul_assoc, sMatMul_assoc, sMatMul_assoc]
      apply g_ext <;> unfold gMul <;> dsimp <;> ring
    -- Push b through c, d, e (3 swaps = -1)
    have hb_push : sMatMul (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e))) (gammaMat b) =
        fun s t => gMul (-1, 0) (sMatMul (gammaMat b) (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e))) s t) := by
      funext s t
      rw [sMatMul_assoc, sMatMul_assoc, hswap1 e b hbe.symm, sMatMul_smul_right_mat, sMatMul_smul_right_mat,
          ← sMatMul_assoc (gammaMat d), hswap1 d b hbd.symm, sMatMul_smul_left_mat, sMatMul_smul_right_mat,
          ← sMatMul_assoc (gammaMat c), ← sMatMul_assoc (gammaMat c), hswap1 c b hbc.symm, sMatMul_smul_left_mat, sMatMul_smul_left_mat,
          sMatMul_assoc, sMatMul_assoc]
      apply g_ext <;> unfold gMul <;> dsimp <;> ring
    -- Push c through d, e (2 swaps = +1)
    have hc_push : sMatMul (sMatMul (gammaMat d) (gammaMat e)) (gammaMat c) =
        sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e)) := by
      funext s t
      rw [sMatMul_assoc, hswap1 e c hce.symm, sMatMul_smul_right_mat,
          ← sMatMul_assoc (gammaMat d), hswap1 d c hcd.symm, sMatMul_smul_left_mat, sMatMul_assoc]
      apply g_ext <;> unfold gMul <;> dsimp <;> ring
    -- Push d through e (1 swap = -1)
    have hd_push : sMatMul (gammaMat e) (gammaMat d) =
        fun s t => gMul (-1, 0) (sMatMul (gammaMat d) (gammaMat e) s t) := hswap1 e d hde.symm
    let P4 := sMatMul (gammaMat b) (sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e)))
    let P3 := sMatMul (gammaMat c) (sMatMul (gammaMat d) (gammaMat e))
    let P2 := sMatMul (gammaMat d) (gammaMat e)
    have step1 : sMatMul (sMatMul (gammaMat a) P4) (sMatMul (gammaMat a) P4) = sMatMul P4 P4 := by
      rw [sMatMul_assoc, ← sMatMul_assoc P4 (gammaMat a) P4, ha_push,
          ← sMatMul_assoc (gammaMat a), ← sMatMul_assoc (gammaMat a), gamma_sq a, sMatMul_id_left]
    have step2 : sMatMul P4 P4 = fun s t => gMul (-1, 0) (sMatMul P3 P3 s t) := by
      dsimp only [P4]
      rw [sMatMul_assoc, ← sMatMul_assoc P3 (gammaMat b) P3, hb_push]
      funext s t
      rw [sMatMul_smul_left_mat, sMatMul_smul_right_mat, ← sMatMul_assoc (gammaMat b),
          ← sMatMul_assoc (gammaMat b), gamma_sq b, sMatMul_id_left]
    have step3 : sMatMul P3 P3 = sMatMul P2 P2 := by
      dsimp only [P3]
      rw [sMatMul_assoc, ← sMatMul_assoc P2 (gammaMat c) P2, hc_push,
          ← sMatMul_assoc (gammaMat c), ← sMatMul_assoc (gammaMat c), gamma_sq c, sMatMul_id_left]
    have step4 : sMatMul P2 P2 = fun s t => gMul (-1, 0) (sMatId s t) := by
      dsimp only [P2]
      rw [sMatMul_assoc, ← sMatMul_assoc (gammaMat e) (gammaMat d) (gammaMat e), hd_push]
      funext s t
      rw [sMatMul_smul_left_mat, sMatMul_smul_right_mat, ← sMatMul_assoc (gammaMat d),
          ← sMatMul_assoc (gammaMat d), gamma_sq d, sMatMul_id_left, gamma_sq e]
    rw [step1, step2, step3, step4, hcancel_m1]
  exact hP1 1 3 5 7 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem gammaC_swaps_chirality :
    ∀ s t : Fin 32, (isEvenSpinor s ↔ isEvenSpinor t) → gammaC s t = (0, 0) := by
  intro s t hsame
  unfold gammaC
  rw [sMatMul_gamma_left, sMatMul_gamma_left, sMatMul_gamma_left, sMatMul_gamma_left, gammaMat_eq_single]
  rw [if_neg]
  · rw [gMul_zero, gMul_zero, gMul_zero, gMul_zero]
  · intro heq
    have hflip : ∀ (a : Fin 32),
        (bitCount (toggleBit (toggleBit (toggleBit (toggleBit (toggleBit a 0) 1) 2) 3) 4) % 2 = 0) ↔
        ¬(bitCount a % 2 = 0) := by decide
    have ht : t = toggleBit (toggleBit (toggleBit (toggleBit (toggleBit s 0) 1) 2) 3) 4 := by
      have h0 : (⟨(1 : Fin 10).1 / 2, by omega⟩ : Fin 5) = 0 := rfl
      have h1 : (⟨(3 : Fin 10).1 / 2, by omega⟩ : Fin 5) = 1 := rfl
      have h2 : (⟨(5 : Fin 10).1 / 2, by omega⟩ : Fin 5) = 2 := rfl
      have h3 : (⟨(7 : Fin 10).1 / 2, by omega⟩ : Fin 5) = 3 := rfl
      have h4 : (⟨(9 : Fin 10).1 / 2, by omega⟩ : Fin 5) = 4 := rfl
      rw [h0, h1, h2, h3, h4] at heq
      rw [heq, toggleBit_invol]
    have hf := hflip s
    rw [← ht] at hf
    unfold isEvenSpinor at hsame
    by_cases hs : bitCount s % 2 = 0
    · exact hf.mp (hsame.mp hs) hs
    · exact hs (hsame.mpr (hf.mpr hs))

private theorem gammaC_gamma_comm (μ : Fin 10) :
    sMatMul gammaC (gammaMat μ) =
      fun s t => gMul (gOfRat (if μ.1 % 2 = 0 then -1 else 1)) (sMatMul (gammaMat μ) gammaC s t) := by
  unfold gammaC
  have hneg_smul : ∀ (M : SMat), (fun u v => gNeg (M u v)) = (fun u v => gMul (-1, 0) (M u v)) := by
    intro M; funext u v; apply g_ext <;> unfold gNeg gMul <;> dsimp <;> ring
  have hstep : ∀ (a : Fin 10) (M : SMat) (c : ℚ),
      (sMatMul M (gammaMat μ) = fun s t => gMul (gOfRat c) (sMatMul (gammaMat μ) M s t)) →
      sMatMul (sMatMul (gammaMat a) M) (gammaMat μ) =
        fun s t => gMul (gOfRat (if a = μ then c else -c))
          (sMatMul (gammaMat μ) (sMatMul (gammaMat a) M) s t) := by
    intro a M c hM
    funext s t
    rw [sMatMul_assoc, hM, sMatMul_smul_right, ← sMatMul_assoc]
    by_cases h : a = μ
    · rw [if_pos h, h, sMatMul_assoc]
    · rw [if_neg h, gamma_anticomm_ne h, hneg_smul, sMatMul_smul_left, ← gMul_assoc, sMatMul_assoc]
      apply congrArg (fun x => gMul x _); unfold gOfRat gMul; exact Prod.ext (by dsimp; ring) (by dsimp; ring)
  have h9 : sMatMul (gammaMat 9) (gammaMat μ) =
      fun s t => gMul (gOfRat (if (9 : Fin 10) = μ then 1 else -1))
        (sMatMul (gammaMat μ) (gammaMat 9) s t) := by
    funext s t
    by_cases h : (9 : Fin 10) = μ
    · rw [if_pos h, h]; unfold gOfRat; rw [gOne_mul]
    · rw [if_neg h, gamma_anticomm_ne h, hneg_smul]; rfl
  have h7 := hstep 7 _ _ h9
  have h5 := hstep 5 _ _ h7
  have h3 := hstep 3 _ _ h5
  have h1 := hstep 1 _ _ h3
  rw [h1]
  funext s t
  apply congrArg (fun c : ℚ => gMul (gOfRat c) (sMatMul (gammaMat μ) gammaC s t))
  clear h1 h3 h5 h7 h9 hstep hneg_smul s t
  match μ with
  | ⟨0, _⟩ | ⟨1, _⟩ | ⟨2, _⟩ | ⟨3, _⟩ | ⟨4, _⟩ | ⟨5, _⟩ | ⟨6, _⟩ | ⟨7, _⟩ | ⟨8, _⟩ | ⟨9, _⟩ => simp

private theorem gammaC_intertwines (A : Mat10) :
    sMatMul gammaC (sMatMul (rhoSpin A) gammaC) =
      rhoSpin (mat10Mul matC (mat10Mul A matC)) := by
  have hmul : sMatMul gammaC (rhoSpin A) =
      sMatMul (rhoSpin (mat10Mul matC (mat10Mul A matC))) gammaC := by
    funext s t
    let c : Fin 10 → ℚ := fun μ => if μ.1 % 2 = 0 then -1 else 1
    have hstep : ∀ μ ν : Fin 10,
        sMatMul gammaC (sMatMul (gammaMat μ) (gammaMat ν)) s t =
        gMul (gOfRat (c μ * c ν)) (sMatMul (sMatMul (gammaMat μ) (gammaMat ν)) gammaC s t) := by
      intro μ ν
      rw [← sMatMul_assoc, gammaC_gamma_comm μ, sMatMul_smul_left,
          sMatMul_assoc, gammaC_gamma_comm ν, sMatMul_smul_right,
          ← gMul_assoc, gOfRat_mul, ← sMatMul_assoc]
    rw [sMatMul_rhoSpin_left, sMatMul_rhoSpin_right]
    apply congrArg (gMul (1 / 4, 0)); apply gSum_ext; intro μ; apply gSum_ext; intro ν
    rw [hstep μ ν, ← gMul_assoc, gOfRat_mul]
    unfold matC; rw [diagMat10_conj]
    apply congrArg (fun x => gMul x _); unfold gOfRat; apply g_ext
    · dsimp [c]
      by_cases hμ : μ.1 % 2 = 0 <;> by_cases hν : ν.1 % 2 = 0 <;>
        (simp only [hμ, hν, ↓reduceIte]; ring)
    · dsimp
  rw [← sMatMul_assoc, hmul, sMatMul_assoc, gammaC_sq, sMatMul_id_right]

private theorem part3_proof : Part3 := by
  refine ⟨no_even_intertwiner_B_A,
          ⟨matC_orth, matC_sq, by change (1 : ℚ) * (-1) * 1 * (-1) * 1 * (-1) * 1 * (-1) * 1 * (-1) = -1; norm_num, matC_conj_iotaB⟩,
          ⟨gammaC_sq, gammaC_swaps_chirality, fun A _ => gammaC_intertwines A, fun X _ => ?_⟩⟩
  rw [gammaC_intertwines, matC_conj_iotaB]

end OMA.P_mo_401946

theorem OMA.solution : type_of% @OMA.S_mo_401946.main :=
  ⟨OMA.P_mo_401946.part1_proof, OMA.P_mo_401946.part2_proof, OMA.P_mo_401946.part3_proof⟩
