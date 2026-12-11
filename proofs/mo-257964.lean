import OMAStatements.S_mo_257964

namespace OMA.P_mo_257964

open OMA.S_mo_257964

private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by
  match a with
  | ⟨0, _⟩ => rfl
  | ⟨1, _⟩ => rfl

private lemma zmod2_sub_eq_add (a b : ZMod 2) : a - b = a + b := by
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => rfl
  | ⟨0, _⟩, ⟨1, _⟩ => rfl
  | ⟨1, _⟩, ⟨0, _⟩ => rfl
  | ⟨1, _⟩, ⟨1, _⟩ => rfl

private lemma zmod2_val_eq (a : ZMod 2) : a = 0 ∨ a = 1 := by
  match a with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

private lemma zmod2_solve_mid {a b c : ZMod 2} (h : a + b + c = 0) : b = c + a := by
  rcases zmod2_val_eq a with rfl | rfl <;>
  rcases zmod2_val_eq b with rfl | rfl <;>
  rcases zmod2_val_eq c with rfl | rfl <;>
  revert h <;> decide

private lemma zmod2_add_cancel_right (a b : ZMod 2) : a + b + a = b := by
  rcases zmod2_val_eq a with rfl | rfl <;>
  rcases zmod2_val_eq b with rfl | rfl <;> decide

private lemma zmod2_natCast_eq_iff (k : ℕ) :
    (k : ZMod 2) = if k % 2 = 0 then 0 else 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Nat.cast_succ, ih]
    by_cases h : k % 2 = 0
    · have h1 : (k + 1) % 2 ≠ 0 := by omega
      simp [h, h1]
    · have h1 : (k + 1) % 2 = 0 := by omega
      simp [h, h1]
      rfl

private lemma zmod2_cast_val (a : ZMod 2) : ((a.val : ℕ) : ZMod 2) = a := by
  rcases zmod2_val_eq a with rfl | rfl <;> rfl

private lemma zmod2_intCast_eq_iff (k : ℤ) :
    (k : ZMod 2) = if k % 2 = 0 then 0 else 1 := by
  cases k with
  | ofNat m =>
    have h1 : (Int.ofNat m : ZMod 2) = (m : ZMod 2) := rfl
    have hcoe : Int.ofNat m = (m : ℤ) := rfl
    rw [h1, hcoe, zmod2_natCast_eq_iff]
    by_cases h : m % 2 = 0
    · have h2 : (m : ℤ) % 2 = 0 := by omega
      rw [if_pos h, if_pos h2]
    · have h2 : (m : ℤ) % 2 ≠ 0 := by omega
      rw [if_neg h, if_neg h2]
  | negSucc m =>
    have h1 : (Int.negSucc m : ZMod 2) = -((m + 1 : ℕ) : ZMod 2) := Int.cast_negSucc m
    have hneg : Int.negSucc m = -((m + 1 : ℕ) : ℤ) := rfl
    rw [h1, zmod2_natCast_eq_iff, hneg]
    by_cases h : (m + 1) % 2 = 0
    · have h2 : (-((m + 1 : ℕ) : ℤ)) % 2 = 0 := by omega
      rw [if_pos h, if_pos h2]
      rfl
    · have h2 : (-((m + 1 : ℕ) : ℤ)) % 2 ≠ 0 := by omega
      rw [if_neg h, if_neg h2]
      rfl

private lemma dihedral_ext {n : ℕ} {g₁ g₂ : Dihedral n}
    (hrot : g₁.rot.val = g₂.rot.val) (hrefl : g₁.refl = g₂.refl) : g₁ = g₂ := by
  cases g₁
  cases g₂
  simp only at hrot hrefl
  subst hrefl
  congr
  exact Fin.ext hrot

private lemma mulD_assoc {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    mulD (mulD g₁ g₂) g₃ = mulD g₁ (mulD g₂ g₃) := by
  have h1 := g₁.rot.isLt
  have h2 := g₂.rot.isLt
  have h3 := g₃.rot.isLt
  apply dihedral_ext
  · cases hr1 : g₁.refl <;> cases hr2 : g₂.refl
    · simp only [mulD, hr1, hr2, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [mulD, hr1, hr2, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
    · simp only [mulD, hr1, hr2, Bool.false_eq_true, ↓reduceIte, Bool.not_false]
      rw [Nat.mod_add_mod]
      by_cases h23 : g₂.rot.val + g₃.rot.val < n
      · have hmod : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val :=
          Nat.mod_eq_of_lt h23
        rw [hmod]
        have heq : g₁.rot.val + (n - g₂.rot.val) + (n - g₃.rot.val) =
            (g₁.rot.val + (n - (g₂.rot.val + g₃.rot.val))) + n := by omega
        rw [heq, Nat.add_mod_right]
      · have hmod : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val - n := by
          have hlt : g₂.rot.val + g₃.rot.val - n < n := by omega
          conv_lhs => rw [show g₂.rot.val + g₃.rot.val = (g₂.rot.val + g₃.rot.val - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hmod]
        have heq : g₁.rot.val + (n - g₂.rot.val) + (n - g₃.rot.val) =
            g₁.rot.val + (n - (g₂.rot.val + g₃.rot.val - n)) := by omega
        rw [heq]
    · simp only [mulD, hr1, hr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_add_mod]
      by_cases h32 : g₃.rot.val ≤ g₂.rot.val
      · have hmod : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val - g₃.rot.val := by
          have hlt : g₂.rot.val - g₃.rot.val < n := by omega
          conv_lhs => rw [show g₂.rot.val + (n - g₃.rot.val) = (g₂.rot.val - g₃.rot.val) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
        rw [hmod]
        have heq : g₁.rot.val + (n - g₂.rot.val) + g₃.rot.val =
            g₁.rot.val + (n - (g₂.rot.val - g₃.rot.val)) := by omega
        rw [heq]
      · have hmod : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val + (n - g₃.rot.val) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have heq : g₁.rot.val + (n - g₂.rot.val) + g₃.rot.val =
            (g₁.rot.val + (n - (g₂.rot.val + (n - g₃.rot.val)))) + n := by omega
        rw [heq, Nat.add_mod_right]
  · cases hr1 : g₁.refl <;> cases hr2 : g₂.refl <;> cases hr3 : g₃.refl <;>
      simp [mulD, hr1, hr2, hr3]

private lemma mulD_unit_inv {n : ℕ} (hn : 0 < n) (g : Dihedral n) :
    mulD (oneD hn) g = g ∧ mulD g (oneD hn) = g ∧
      mulD (invD g) g = oneD hn ∧ mulD g (invD g) = oneD hn := by
  have hg := g.rot.isLt
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply dihedral_ext
    · simp only [mulD, oneD, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      exact Nat.mod_eq_of_lt hg
    · simp [mulD, oneD]
  · apply dihedral_ext
    · cases hr : g.refl
      · simp only [mulD, oneD, hr, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        exact Nat.mod_eq_of_lt hg
      · simp only [mulD, oneD, hr, ↓reduceIte, Nat.sub_zero, Nat.add_mod_right]
        exact Nat.mod_eq_of_lt hg
    · cases hr : g.refl <;> simp [mulD, oneD, hr]
  · apply dihedral_ext
    · cases hr : g.refl
      · simp only [mulD, invD, oneD, hr, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_add_mod]
        have heq : n - g.rot.val + g.rot.val = n := by omega
        rw [heq, Nat.mod_self]
      · simp only [mulD, invD, oneD, hr, ↓reduceIte]
        have heq : g.rot.val + (n - g.rot.val) = n := by omega
        rw [heq, Nat.mod_self]
    · cases hr : g.refl <;> simp [mulD, invD, oneD, hr]
  · apply dihedral_ext
    · cases hr : g.refl
      · simp only [mulD, invD, oneD, hr, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_mod_mod]
        have heq : g.rot.val + (n - g.rot.val) = n := by omega
        rw [heq, Nat.mod_self]
      · simp only [mulD, invD, oneD, hr, ↓reduceIte]
        have heq : g.rot.val + (n - g.rot.val) = n := by omega
        rw [heq, Nat.mod_self]
    · cases hr : g.refl <;> simp [mulD, invD, oneD, hr]

private lemma powD_genR {n : ℕ} (hn : 0 < n) (k : ℕ) :
    powD hn (genR hn) k = ⟨⟨k % n, Nat.mod_lt k hn⟩, false⟩ := by
  induction k with
  | zero =>
    apply dihedral_ext
    · simp [powD, oneD]
    · rfl
  | succ k ih =>
    rw [powD, ih]
    apply dihedral_ext
    · simp only [mulD, genR, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_add_mod, Nat.add_mod_mod]
    · rfl

private lemma dihedral_presentation {n : ℕ} (hn : 0 < n) :
    powD hn (genR hn) n = oneD hn ∧
      mulD (genS hn) (genS hn) = oneD hn ∧
      mulD (mulD (genR hn) (genS hn)) (genR hn) = genS hn := by
  refine ⟨?_, ?_, ?_⟩
  · rw [powD_genR]
    apply dihedral_ext
    · simp [oneD]
    · rfl
  · apply dihedral_ext
    · simp [mulD, genS, oneD]
    · simp [mulD, genS, oneD]
  · apply dihedral_ext
    · simp only [mulD, genR, genS, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      rw [Nat.mod_add_mod]
      have hlt : 1 % n < n := Nat.mod_lt 1 hn
      have heq : 1 % n + (n - 1 % n) = n := by omega
      rw [heq, Nat.mod_self]
    · simp [mulD, genR, genS]

private lemma projD_mulD {n : ℕ} (hn : 0 < n) (g₁ g₂ : Dihedral (2 * n)) :
    projD hn (mulD g₁ g₂) = mulD (projD hn g₁) (projD hn g₂) := by
  have h1 := g₁.rot.isLt
  have h2 := g₂.rot.isLt
  have hdvd : n ∣ 2 * n := ⟨2, by omega⟩
  apply dihedral_ext
  · cases hr1 : g₁.refl
    · simp only [projD, mulD, hr1, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ hdvd, Nat.add_mod]
    · simp only [projD, mulD, hr1, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ hdvd]
      by_cases hg2 : g₂.rot.val < n
      · have hm2 : g₂.rot.val % n = g₂.rot.val := Nat.mod_eq_of_lt hg2
        rw [hm2]
        have heq : g₁.rot.val + (2 * n - g₂.rot.val) = (g₁.rot.val + (n - g₂.rot.val)) + n := by omega
        rw [heq, Nat.add_mod_right, Nat.mod_add_mod]
      · have hm2 : g₂.rot.val % n = g₂.rot.val - n := by
          conv_lhs => rw [show g₂.rot.val = (g₂.rot.val - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hm2]
        have heq : 2 * n - g₂.rot.val = n - (g₂.rot.val - n) := by omega
        rw [heq, Nat.mod_add_mod]
  · cases hr1 : g₁.refl <;> simp [projD, mulD, hr1]

private lemma inclD_central_ker {n : ℕ} (hn : 0 < n) (a : ZMod 2) (g : Dihedral (2 * n)) :
    mulD (inclD hn a) g = mulD g (inclD hn a) ∧ projD hn (inclD hn a) = oneD hn := by
  have hg := g.rot.isLt
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  refine ⟨?_, ?_⟩
  · apply dihedral_ext
    · rcases zmod2_val_eq a with rfl | rfl
      · cases hr : g.refl
        · simp [mulD, inclD, hr, hv0, Nat.mod_eq_of_lt hg]
        · simp [mulD, inclD, hr, hv0, Nat.mod_eq_of_lt hg]
      · cases hr : g.refl
        · simp only [mulD, inclD, hr, Bool.false_eq_true, ↓reduceIte, hv1, Nat.one_mul]
          rw [Nat.add_comm]
        · simp only [mulD, inclD, hr, Bool.false_eq_true, ↓reduceIte, hv1, Nat.one_mul]
          have heq : 2 * n - n = n := by omega
          rw [heq, Nat.add_comm]
    · cases hr : g.refl <;> simp [mulD, inclD, hr]
  · apply dihedral_ext
    · simp only [projD, inclD, oneD]
      exact Nat.mul_mod_left a.val n
    · rfl

private lemma projD_secD {n : ℕ} (hn : 0 < n) (g : Dihedral n) :
    projD hn (secD g) = g := by
  apply dihedral_ext
  · simp only [projD, secD]
    exact Nat.mod_eq_of_lt g.rot.isLt
  · rfl

private lemma secD_factor_set {n : ℕ} (hn : 0 < n) (g₁ g₂ : Dihedral n) :
    mulD (secD g₁) (secD g₂) = mulD (inclD hn (wClass g₁ g₂)) (secD (mulD g₁ g₂)) := by
  have h1 := g₁.rot.isLt
  have h2 := g₂.rot.isLt
  have hv0 : (0 : ZMod 2).val = 0 := rfl
  have hv1 : (1 : ZMod 2).val = 1 := rfl
  apply dihedral_ext
  · cases hr1 : g₁.refl
    · simp only [mulD, secD, inclD, wClass, hr1, Bool.false_eq_true, ↓reduceIte]
      by_cases hsum : n ≤ g₁.rot.val + g₂.rot.val
      · simp only [hsum, ↓reduceIte, hv1, Nat.one_mul]
        have hmod1 : (g₁.rot.val + g₂.rot.val) % (2 * n) = g₁.rot.val + g₂.rot.val :=
          Nat.mod_eq_of_lt (by omega)
        have hmod2 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
          conv_lhs => rw [show g₁.rot.val + g₂.rot.val = (g₁.rot.val + g₂.rot.val - n) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2]
        have heq : n + (g₁.rot.val + g₂.rot.val - n) = g₁.rot.val + g₂.rot.val := by omega
        rw [heq, hmod1]
      · simp only [hsum, ↓reduceIte, hv0, Nat.zero_mul, Nat.zero_add]
        have hmod1 : (g₁.rot.val + g₂.rot.val) % (2 * n) = g₁.rot.val + g₂.rot.val :=
          Nat.mod_eq_of_lt (by omega)
        have hmod2 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod1, hmod2, hmod1]
    · simp only [mulD, secD, inclD, wClass, hr1, Bool.false_eq_true, ↓reduceIte]
      by_cases hlt : g₁.rot.val < g₂.rot.val
      · simp only [hlt, ↓reduceIte, hv1, Nat.one_mul]
        have hmod1 : (g₁.rot.val + (2 * n - g₂.rot.val)) % (2 * n) =
            g₁.rot.val + (2 * n - g₂.rot.val) := Nat.mod_eq_of_lt (by omega)
        have hmod2 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val + (n - g₂.rot.val) :=
          Nat.mod_eq_of_lt (by omega)
        rw [hmod1, hmod2]
        have heq : n + (g₁.rot.val + (n - g₂.rot.val)) = g₁.rot.val + (2 * n - g₂.rot.val) := by
          omega
        rw [heq, hmod1]
      · simp only [hlt, ↓reduceIte, hv0, Nat.zero_mul, Nat.zero_add]
        have hmod1 : (g₁.rot.val + (2 * n - g₂.rot.val)) % (2 * n) = g₁.rot.val - g₂.rot.val := by
          conv_lhs =>
            rw [show g₁.rot.val + (2 * n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + 2 * n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        have hmod2 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val - g₂.rot.val := by
          conv_lhs =>
            rw [show g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n by omega]
          rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        rw [hmod1, hmod2, Nat.mod_eq_of_lt (by omega)]
  · cases hr1 : g₁.refl <;> simp [mulD, secD, inclD, hr1]

private lemma xClass_cocycle {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    IsCocycle1 (@mulD n) xClass ∧ xClass (genR hn) = 1 ∧ xClass (genS hn) = 0 := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have h2dvd : 2 ∣ 4 * m := ⟨2 * m, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · intro g₁ g₂
    have h1 := g₁.rot.isLt
    have h2 := g₂.rot.isLt
    simp only [d1, xClass, zmod2_sub_eq_add]
    rw [zmod2_natCast_eq_iff, zmod2_natCast_eq_iff, zmod2_natCast_eq_iff]
    cases hr1 : g₁.refl
    · simp only [mulD, hr1, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ h2dvd]
      by_cases p1 : g₁.rot.val % 2 = 0 <;> by_cases p2 : g₂.rot.val % 2 = 0
      · have p12 : (g₁.rot.val + g₂.rot.val) % 2 = 0 := by omega
        simp [p1, p2, p12]
      · have p12 : (g₁.rot.val + g₂.rot.val) % 2 ≠ 0 := by omega
        simp [p1, p2, p12, zmod2_add_self]
      · have p12 : (g₁.rot.val + g₂.rot.val) % 2 ≠ 0 := by omega
        simp [p1, p2, p12, zmod2_add_self]
      · have p12 : (g₁.rot.val + g₂.rot.val) % 2 = 0 := by omega
        simp [p1, p2, p12, zmod2_add_self]
    · simp only [mulD, hr1, ↓reduceIte]
      rw [Nat.mod_mod_of_dvd _ h2dvd]
      by_cases p1 : g₁.rot.val % 2 = 0 <;> by_cases p2 : g₂.rot.val % 2 = 0
      · have p12 : (g₁.rot.val + (4 * m - g₂.rot.val)) % 2 = 0 := by omega
        simp [p1, p2, p12]
      · have p12 : (g₁.rot.val + (4 * m - g₂.rot.val)) % 2 ≠ 0 := by omega
        simp [p1, p2, p12, zmod2_add_self]
      · have p12 : (g₁.rot.val + (4 * m - g₂.rot.val)) % 2 ≠ 0 := by omega
        simp [p1, p2, p12, zmod2_add_self]
      · have p12 : (g₁.rot.val + (4 * m - g₂.rot.val)) % 2 = 0 := by omega
        simp [p1, p2, p12, zmod2_add_self]
  · simp only [xClass, genR]
    have h1lt : 1 < 4 * m := by omega
    rw [Nat.mod_eq_of_lt h1lt]
    rfl
  · rfl

private lemma yClass_cocycle {n : ℕ} (hn : 0 < n) :
    IsCocycle1 (@mulD n) yClass ∧ yClass (genR hn) = 0 ∧ yClass (genS hn) = 1 := by
  refine ⟨?_, rfl, rfl⟩
  intro g₁ g₂
  cases hr1 : g₁.refl <;> cases hr2 : g₂.refl
  · simp [d1, yClass, mulD, hr1, hr2]
  · simp [d1, yClass, mulD, hr1, hr2]
  · simp [d1, yClass, mulD, hr1, hr2]
  · simp [d1, yClass, mulD, hr1, hr2, zmod2_add_self]

/-- Signed integer lift `wHat` of `wClass` coming from the twisted `Z/4`-extension `D_{8n} -> D_{2n}`. -/
private def wHat {n : ℕ} (g₁ g₂ : Dihedral n) : ℤ :=
  if g₁.refl then
    if g₁.rot.val < g₂.rot.val then -1 else 0
  else
    if n ≤ g₁.rot.val + g₂.rot.val then 1 else 0

private def signD {n : ℕ} (g : Dihedral n) : ℤ :=
  if g.refl then -1 else 1

private lemma wHat_twisted_cocycle {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    signD g₁ * wHat g₂ g₃ - wHat (mulD g₁ g₂) g₃ + wHat g₁ (mulD g₂ g₃) - wHat g₁ g₂ = 0 := by
  have h1 := g₁.rot.isLt
  have h2 := g₂.rot.isLt
  have h3 := g₃.rot.isLt
  cases hr1 : g₁.refl <;> cases hr2 : g₂.refl
  · simp only [signD, wHat, mulD, hr1, hr2, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : n ≤ g₁.rot.val + g₂.rot.val <;> by_cases h23 : n ≤ g₂.rot.val + g₃.rot.val
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
        conv_lhs => rw [show g₁.rot.val + g₂.rot.val = (g₁.rot.val + g₂.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val - n := by
        conv_lhs => rw [show g₂.rot.val + g₃.rot.val = (g₂.rot.val + g₃.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
        conv_lhs => rw [show g₁.rot.val + g₂.rot.val = (g₁.rot.val + g₂.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val - n := by
        conv_lhs => rw [show g₂.rot.val + g₃.rot.val = (g₂.rot.val + g₃.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
  · simp only [signD, wHat, mulD, hr1, hr2, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : n ≤ g₁.rot.val + g₂.rot.val <;> by_cases h23 : g₂.rot.val < g₃.rot.val
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
        conv_lhs => rw [show g₁.rot.val + g₂.rot.val = (g₁.rot.val + g₂.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val + (n - g₃.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val - n := by
        conv_lhs => rw [show g₁.rot.val + g₂.rot.val = (g₁.rot.val + g₂.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val - g₃.rot.val := by
        conv_lhs => rw [show g₂.rot.val + (n - g₃.rot.val) = (g₂.rot.val - g₃.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val + (n - g₃.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + g₂.rot.val) % n = g₁.rot.val + g₂.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val - g₃.rot.val := by
        conv_lhs => rw [show g₂.rot.val + (n - g₃.rot.val) = (g₂.rot.val - g₃.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
  · simp only [signD, wHat, mulD, hr1, hr2, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : g₁.rot.val < g₂.rot.val <;> by_cases h23 : n ≤ g₂.rot.val + g₃.rot.val
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val + (n - g₂.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val - n := by
        conv_lhs => rw [show g₂.rot.val + g₃.rot.val = (g₂.rot.val + g₃.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val + (n - g₂.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val - g₂.rot.val := by
        conv_lhs => rw [show g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val - n := by
        conv_lhs => rw [show g₂.rot.val + g₃.rot.val = (g₂.rot.val + g₃.rot.val - n) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val - g₂.rot.val := by
        conv_lhs => rw [show g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + g₃.rot.val) % n = g₂.rot.val + g₃.rot.val :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
  · simp only [signD, wHat, mulD, hr1, hr2, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases h12 : g₁.rot.val < g₂.rot.val <;> by_cases h23 : g₂.rot.val < g₃.rot.val
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val + (n - g₂.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val + (n - g₃.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val + (n - g₂.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val - g₃.rot.val := by
        conv_lhs => rw [show g₂.rot.val + (n - g₃.rot.val) = (g₂.rot.val - g₃.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val - g₂.rot.val := by
        conv_lhs => rw [show g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val + (n - g₃.rot.val) :=
        Nat.mod_eq_of_lt (by omega)
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega
    · have hm12 : (g₁.rot.val + (n - g₂.rot.val)) % n = g₁.rot.val - g₂.rot.val := by
        conv_lhs => rw [show g₁.rot.val + (n - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      have hm23 : (g₂.rot.val + (n - g₃.rot.val)) % n = g₂.rot.val - g₃.rot.val := by
        conv_lhs => rw [show g₂.rot.val + (n - g₃.rot.val) = (g₂.rot.val - g₃.rot.val) + n by omega]
        rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      simp only [h12, h23, hm12, hm23, ↓reduceIte]
      split_ifs <;> omega

private def eta1Int {n : ℕ} (g₁ g₂ : Dihedral n) : ℤ :=
  if g₁.refl then (if g₁.rot.val < g₂.rot.val then 1 else 0) else 0

private lemma wClass_val_eq_wHat_add_two_eta1 {n : ℕ} (g₁ g₂ : Dihedral n) :
    ((wClass g₁ g₂).val : ℤ) = wHat g₁ g₂ + 2 * eta1Int g₁ g₂ := by
  cases hr1 : g₁.refl <;> simp only [wClass, wHat, eta1Int, hr1, Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> rfl
  · split_ifs <;> rfl

private lemma d2Int_wClass_eq_two_mul {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    d2Int (@mulD n) wClass g₁ g₂ g₃ =
      2 * ((if g₁.refl then 1 else 0) * wHat g₂ g₃ +
        (eta1Int g₂ g₃ - eta1Int (mulD g₁ g₂) g₃ + eta1Int g₁ (mulD g₂ g₃) - eta1Int g₁ g₂)) := by
  have htw := wHat_twisted_cocycle g₁ g₂ g₃
  unfold d2Int
  rw [wClass_val_eq_wHat_add_two_eta1 g₂ g₃,
      wClass_val_eq_wHat_add_two_eta1 (mulD g₁ g₂) g₃,
      wClass_val_eq_wHat_add_two_eta1 g₁ (mulD g₂ g₃),
      wClass_val_eq_wHat_add_two_eta1 g₁ g₂]
  unfold signD at htw
  cases hr1 : g₁.refl <;> simp only [hr1, Bool.false_eq_true, ↓reduceIte] at htw ⊢ <;> omega

private lemma d2Int_wClass_even {n : ℕ} (g₁ g₂ g₃ : Dihedral n) :
    2 ∣ d2Int (@mulD n) wClass g₁ g₂ g₃ := by
  rw [d2Int_wClass_eq_two_mul]
  exact dvd_mul_right 2 _

private lemma wClass_isCocycle2 {n : ℕ} : IsCocycle2 (@mulD n) wClass := by
  intro g₁ g₂ g₃
  have h := d2Int_wClass_even g₁ g₂ g₃
  obtain ⟨k, hk⟩ := h
  have hcast : d2 (@mulD n) wClass g₁ g₂ g₃ = (d2Int (@mulD n) wClass g₁ g₂ g₃ : ZMod 2) := by
    unfold d2 d2Int
    push_cast
    simp only [zmod2_cast_val]
  rw [hcast, hk, zmod2_intCast_eq_iff]
  have hmod : (2 * k) % 2 = 0 := by omega
  simp [hmod]

private lemma eta1Int_cast {n : ℕ} (g₁ g₂ : Dihedral n) :
    (eta1Int g₁ g₂ : ZMod 2) = yClass g₁ * wClass g₁ g₂ := by
  cases hr1 : g₁.refl <;> simp only [eta1Int, yClass, wClass, hr1, Bool.false_eq_true, ↓reduceIte]
  · simp
  · split_ifs <;> rfl

private lemma wHat_cast {n : ℕ} (g₁ g₂ : Dihedral n) :
    (wHat g₁ g₂ : ZMod 2) = wClass g₁ g₂ := by
  cases hr1 : g₁.refl <;> simp only [wHat, wClass, hr1, Bool.false_eq_true, ↓reduceIte]
  · split_ifs <;> rfl
  · split_ifs <;> rfl

private lemma sq1_wClass_cohom_cup12 {n : ℕ} :
    Cohom3 (@mulD n) (sq1 (@mulD n) wClass) (cup12 yClass wClass) := by
  refine ⟨fun u v => yClass u * wClass u v, ?_⟩
  intro g₁ g₂ g₃
  unfold sq1
  rw [d2Int_wClass_eq_two_mul, Int.mul_ediv_cancel_left _ (by decide : (2 : ℤ) ≠ 0)]
  push_cast
  rw [wHat_cast, eta1Int_cast, eta1Int_cast, eta1Int_cast, eta1Int_cast]
  have hy : (if g₁.refl = true then (1 : ZMod 2) else 0) = yClass g₁ := rfl
  rw [hy]
  unfold cup12 d2
  simp only [zmod2_sub_eq_add]
  exact zmod2_add_cancel_right (yClass g₁ * wClass g₂ g₃) _

private lemma cup12_cohom_cup21 {n : ℕ} (hn : 0 < n) :
    Cohom3 (@mulD n) (cup12 yClass wClass) (cup21 wClass yClass) := by
  refine ⟨fun u v => wClass u v * (yClass u + yClass v), ?_⟩
  intro g₁ g₂ g₃
  have hw := wClass_isCocycle2 g₁ g₂ g₃
  have hy := (yClass_cocycle hn).1 g₁ g₂
  have hy2 := (yClass_cocycle hn).1 g₂ g₃
  simp only [d1, zmod2_sub_eq_add] at hy hy2
  simp only [d2, zmod2_sub_eq_add] at hw ⊢
  simp only [cup12, cup21]
  have hy12 : yClass (mulD g₁ g₂) = yClass g₁ + yClass g₂ := zmod2_solve_mid hy
  have hy23 : yClass (mulD g₂ g₃) = yClass g₂ + yClass g₃ := zmod2_solve_mid hy2
  rw [hy12, hy23]
  generalize wClass g₂ g₃ = a at hw ⊢
  generalize wClass (mulD g₁ g₂) g₃ = b at hw ⊢
  generalize wClass g₁ (mulD g₂ g₃) = c at hw ⊢
  generalize wClass g₁ g₂ = d at hw ⊢
  generalize yClass g₁ = p
  generalize yClass g₂ = q
  generalize yClass g₃ = r
  rcases zmod2_val_eq a with rfl | rfl <;>
  rcases zmod2_val_eq b with rfl | rfl <;>
  rcases zmod2_val_eq c with rfl | rfl <;>
  rcases zmod2_val_eq d with rfl | rfl <;>
  rcases zmod2_val_eq p with rfl | rfl <;>
  rcases zmod2_val_eq q with rfl | rfl <;>
  rcases zmod2_val_eq r with rfl | rfl <;>
  revert hw <;> decide

private lemma cohom3_trans {G : Type} {mul : G → G → G} {φ₁ φ₂ φ₃ : G → G → G → ZMod 2}
    (h12 : Cohom3 mul φ₁ φ₂) (h23 : Cohom3 mul φ₂ φ₃) : Cohom3 mul φ₁ φ₃ := by
  obtain ⟨η₁, h₁⟩ := h12
  obtain ⟨η₂, h₂⟩ := h23
  refine ⟨fun u v => η₁ u v + η₂ u v, ?_⟩
  intro g₁ g₂ g₃
  have e1 := h₁ g₁ g₂ g₃
  have e2 := h₂ g₁ g₂ g₃
  simp only [d2, zmod2_sub_eq_add] at e1 e2 ⊢
  have hsum := congrArg₂ (· + ·) e1 e2
  have hlhs : (φ₁ g₁ g₂ g₃ + φ₂ g₁ g₂ g₃) + (φ₂ g₁ g₂ g₃ + φ₃ g₁ g₂ g₃) =
      φ₁ g₁ g₂ g₃ + φ₃ g₁ g₂ g₃ := by
    rw [add_assoc, ← add_assoc (φ₂ g₁ g₂ g₃), zmod2_add_self, zero_add]
  rw [hlhs] at hsum
  rw [hsum]
  generalize η₁ g₂ g₃ = a₁; generalize η₁ (mul g₁ g₂) g₃ = b₁
  generalize η₁ g₁ (mul g₂ g₃) = c₁; generalize η₁ g₁ g₂ = d₁
  generalize η₂ g₂ g₃ = a₂; generalize η₂ (mul g₁ g₂) g₃ = b₂
  generalize η₂ g₁ (mul g₂ g₃) = c₂; generalize η₂ g₁ g₂ = d₂
  ac_rfl

private lemma d3_d2_zero {G : Type} (mul : G → G → G)
    (hassoc : ∀ a b c, mul (mul a b) c = mul a (mul b c))
    (η : G → G → ZMod 2) (g₁ g₂ g₃ g₄ : G) :
    d3 mul (d2 mul η) g₁ g₂ g₃ g₄ = 0 := by
  simp only [d3, d2, zmod2_sub_eq_add, hassoc]
  generalize η g₃ g₄ = a
  generalize η (mul g₂ g₃) g₄ = b
  generalize η g₂ (mul g₃ g₄) = c
  generalize η g₂ g₃ = d
  generalize η (mul g₁ (mul g₂ g₃)) g₄ = e
  generalize η (mul g₁ g₂) (mul g₃ g₄) = f
  generalize η (mul g₁ g₂) g₃ = g
  generalize η g₁ (mul g₂ (mul g₃ g₄)) = h
  generalize η g₁ (mul g₂ g₃) = i
  generalize η g₁ g₂ = j
  calc
    (a + b + c + d) + (a + e + f + g) + (b + e + h + i) + (c + f + h + j) + (d + g + i + j)
        = (a + a) + (b + b) + (c + c) + (d + d) + (e + e) + (f + f) + (g + g) + (h + h) +
            (i + i) + (j + j) := by ac_rfl
    _ = 0 := by simp [zmod2_add_self]

private lemma d3_cup12_zero {G : Type} (mul : G → G → G)
    (f : G → ZMod 2) (c : G → G → ZMod 2)
    (hf : IsCocycle1 mul f) (hc : IsCocycle2 mul c) (g₁ g₂ g₃ g₄ : G) :
    d3 mul (cup12 f c) g₁ g₂ g₃ g₄ = 0 := by
  have hf12 := hf g₁ g₂
  have hc234 := hc g₂ g₃ g₄
  simp only [d1, zmod2_sub_eq_add] at hf12
  simp only [d2, zmod2_sub_eq_add] at hc234
  simp only [d3, cup12, zmod2_sub_eq_add]
  have hf12' : f (mul g₁ g₂) = f g₁ + f g₂ := zmod2_solve_mid hf12
  rw [hf12']
  generalize f g₁ = p
  generalize f g₂ = q
  generalize c g₃ g₄ = a at hc234 ⊢
  generalize c (mul g₂ g₃) g₄ = b at hc234 ⊢
  generalize c g₂ (mul g₃ g₄) = d at hc234 ⊢
  generalize c g₂ g₃ = e at hc234 ⊢
  rcases zmod2_val_eq p with rfl | rfl <;>
  rcases zmod2_val_eq q with rfl | rfl <;>
  rcases zmod2_val_eq a with rfl | rfl <;>
  rcases zmod2_val_eq b with rfl | rfl <;>
  rcases zmod2_val_eq d with rfl | rfl <;>
  rcases zmod2_val_eq e with rfl | rfl <;>
  revert hc234 <;> decide

private lemma sq1_wClass_isCocycle3 {n : ℕ} (hn : 0 < n) :
    IsCocycle3 (@mulD n) (sq1 (@mulD n) wClass) := by
  obtain ⟨η, hη⟩ := sq1_wClass_cohom_cup12 (n := n)
  intro g₁ g₂ g₃ g₄
  have hsq : ∀ a b c : Dihedral n,
      sq1 (@mulD n) wClass a b c = cup12 yClass wClass a b c + d2 (@mulD n) η a b c := by
    intro a b c
    have e := hη a b c
    rw [zmod2_sub_eq_add] at e
    have h := congrArg (· + cup12 yClass wClass a b c) e
    rw [add_assoc, zmod2_add_self, add_zero, add_comm] at h
    exact h
  have hd3_add :
      d3 (@mulD n) (sq1 (@mulD n) wClass) g₁ g₂ g₃ g₄ =
        d3 (@mulD n) (cup12 yClass wClass) g₁ g₂ g₃ g₄ +
          d3 (@mulD n) (d2 (@mulD n) η) g₁ g₂ g₃ g₄ := by
    simp only [d3, hsq, zmod2_sub_eq_add]
    ac_rfl
  rw [hd3_add,
      d3_cup12_zero (@mulD n) yClass wClass (yClass_cocycle hn).1 wClass_isCocycle2,
      d3_d2_zero (@mulD n) mulD_assoc η,
      add_zero]

private lemma ring_relation_cohom2 {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    Cohom2 (@mulD n) (fun g₁ g₂ => cup11 xClass yClass g₁ g₂ + cup11 xClass xClass g₁ g₂)
      (fun _ _ => 0) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  have hx := (xClass_cocycle hn ⟨m, rfl⟩).1
  have hy := (yClass_cocycle hn).1
  refine ⟨fun g => ((g.rot.val / 2 : ℕ) : ZMod 2) + xClass g * yClass g, ?_⟩
  intro g₁ g₂
  have h1 := g₁.rot.isLt
  have h2 := g₂.rot.isLt
  have hpart1 :
      d1 (@mulD (4 * m)) (fun g => ((g.rot.val / 2 : ℕ) : ZMod 2)) g₁ g₂ =
        cup11 xClass xClass g₁ g₂ + cup11 yClass xClass g₁ g₂ := by
    simp only [d1, cup11, xClass, yClass, zmod2_sub_eq_add]
    rw [zmod2_natCast_eq_iff, zmod2_natCast_eq_iff, zmod2_natCast_eq_iff,
        zmod2_natCast_eq_iff, zmod2_natCast_eq_iff]
    cases hr1 : g₁.refl
    · simp only [mulD, hr1, Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      have hmod_cases :
          ((g₁.rot.val + g₂.rot.val) % (4 * m)) / 2 % 2 =
            (g₁.rot.val + g₂.rot.val) / 2 % 2 := by
        by_cases hsum : g₁.rot.val + g₂.rot.val < 4 * m
        · rw [Nat.mod_eq_of_lt hsum]
        · have hmod : (g₁.rot.val + g₂.rot.val) % (4 * m) = g₁.rot.val + g₂.rot.val - 4 * m := by
            conv_lhs =>
              rw [show g₁.rot.val + g₂.rot.val = (g₁.rot.val + g₂.rot.val - 4 * m) + 4 * m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          omega
      rw [hmod_cases]
      by_cases q1 : g₁.rot.val / 2 % 2 = 0 <;>
      by_cases q2 : g₂.rot.val / 2 % 2 = 0 <;>
      by_cases r1 : g₁.rot.val % 2 = 0 <;>
      by_cases r2 : g₂.rot.val % 2 = 0
      all_goals
        first
        | (have hq : (g₁.rot.val + g₂.rot.val) / 2 % 2 = 0 := by omega
           simp only [q1, q2, r1, r2, hq, ↓reduceIte]; decide)
        | (have hq : (g₁.rot.val + g₂.rot.val) / 2 % 2 ≠ 0 := by omega
           simp only [q1, q2, r1, r2, hq, ↓reduceIte]; decide)
    · simp only [mulD, hr1, ↓reduceIte, one_mul]
      have hmod_cases :
          ((g₁.rot.val + (4 * m - g₂.rot.val)) % (4 * m)) / 2 % 2 =
            (g₁.rot.val + (4 * m - g₂.rot.val)) / 2 % 2 := by
        by_cases hlt : g₁.rot.val < g₂.rot.val
        · have hmod : (g₁.rot.val + (4 * m - g₂.rot.val)) % (4 * m) =
              g₁.rot.val + (4 * m - g₂.rot.val) := Nat.mod_eq_of_lt (by omega)
          rw [hmod]
        · have hmod : (g₁.rot.val + (4 * m - g₂.rot.val)) % (4 * m) = g₁.rot.val - g₂.rot.val := by
            conv_lhs =>
              rw [show g₁.rot.val + (4 * m - g₂.rot.val) = (g₁.rot.val - g₂.rot.val) + 4 * m by omega]
            rw [Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [hmod]
          omega
      rw [hmod_cases]
      by_cases q1 : g₁.rot.val / 2 % 2 = 0 <;>
      by_cases q2 : g₂.rot.val / 2 % 2 = 0 <;>
      by_cases r1 : g₁.rot.val % 2 = 0 <;>
      by_cases r2 : g₂.rot.val % 2 = 0
      all_goals
        first
        | (have hq : (g₁.rot.val + (4 * m - g₂.rot.val)) / 2 % 2 = 0 := by omega
           simp only [q1, q2, r1, r2, hq, ↓reduceIte]; decide)
        | (have hq : (g₁.rot.val + (4 * m - g₂.rot.val)) / 2 % 2 ≠ 0 := by omega
           simp only [q1, q2, r1, r2, hq, ↓reduceIte]; decide)
  have hpart2 :
      d1 (@mulD (4 * m)) (fun g => xClass g * yClass g) g₁ g₂ =
        cup11 xClass yClass g₁ g₂ + cup11 yClass xClass g₁ g₂ := by
    have hx12 := hx g₁ g₂
    have hy12 := hy g₁ g₂
    simp only [d1, zmod2_sub_eq_add] at hx12 hy12 ⊢
    simp only [cup11]
    have hx' : xClass (mulD g₁ g₂) = xClass g₁ + xClass g₂ := zmod2_solve_mid hx12
    have hy' : yClass (mulD g₁ g₂) = yClass g₁ + yClass g₂ := zmod2_solve_mid hy12
    rw [hx', hy']
    generalize xClass g₁ = a; generalize xClass g₂ = b
    generalize yClass g₁ = c; generalize yClass g₂ = d
    rcases zmod2_val_eq a with rfl | rfl <;>
    rcases zmod2_val_eq b with rfl | rfl <;>
    rcases zmod2_val_eq c with rfl | rfl <;>
    rcases zmod2_val_eq d with rfl | rfl <;> decide
  have hd1_add :
      d1 (@mulD (4 * m)) (fun g => ((g.rot.val / 2 : ℕ) : ZMod 2) + xClass g * yClass g) g₁ g₂ =
        d1 (@mulD (4 * m)) (fun g => ((g.rot.val / 2 : ℕ) : ZMod 2)) g₁ g₂ +
          d1 (@mulD (4 * m)) (fun g => xClass g * yClass g) g₁ g₂ := by
    simp only [d1, zmod2_sub_eq_add]
    ac_rfl
  rw [hd1_add, hpart1, hpart2, sub_zero]
  dsimp only
  generalize cup11 xClass xClass g₁ g₂ = u
  generalize cup11 yClass xClass g₁ g₂ = v
  generalize cup11 xClass yClass g₁ g₂ = w
  rcases zmod2_val_eq u with rfl | rfl <;>
  rcases zmod2_val_eq v with rfl | rfl <;>
  rcases zmod2_val_eq w with rfl | rfl <;> decide

private lemma cup21_wy_not_coboundary {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ¬ Cohom3 (@mulD n) (cup21 wClass yClass) (fun _ _ _ => 0) := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  rintro ⟨η, hη⟩
  let t : Dihedral (4 * m) := ⟨⟨2 * m, by omega⟩, false⟩
  let s : Dihedral (4 * m) := genS hn
  let e : Dihedral (4 * m) := oneD hn
  have htt : mulD t t = e := by
    apply dihedral_ext
    · simp only [mulD, t, e, oneD, Bool.false_eq_true, ↓reduceIte]
      have heq : 2 * m + 2 * m = 4 * m := by omega
      rw [heq, Nat.mod_self]
    · rfl
  have hts : mulD t s = ⟨⟨2 * m, by omega⟩, true⟩ := by
    apply dihedral_ext
    · simp only [mulD, t, s, genS, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    · rfl
  have hst : mulD s t = ⟨⟨2 * m, by omega⟩, true⟩ := by
    apply dihedral_ext
    · simp only [mulD, t, s, genS, ↓reduceIte, Nat.zero_add]
      have heq : 4 * m - 2 * m = 2 * m := by omega
      rw [heq]
      exact Nat.mod_eq_of_lt (by omega)
    · rfl
  have hee : mulD e e = e := (mulD_unit_inv hn e).1
  have hes : mulD e s = s := (mulD_unit_inv hn s).1
  have hse : mulD s e = s := (mulD_unit_inv hn s).2.1
  have h1 := hη t t s
  have h2 := hη t s t
  have h3 := hη s t t
  have h4' := hη e e s
  have h5 := hη s e e
  have eval_sum :
      (cup21 wClass yClass t t s - 0) + (cup21 wClass yClass t s t - 0) +
        (cup21 wClass yClass s t t - 0) + (cup21 wClass yClass e e s - 0) +
        (cup21 wClass yClass s e e - 0) = 1 := by
    have c1 : cup21 wClass yClass t t s = 1 := by
      have hge : 4 * m ≤ 2 * m + 2 * m := by omega
      simp [cup21, wClass, yClass, t, s, genS, hge]
    have c2 : cup21 wClass yClass t s t = 0 := by
      simp [cup21, yClass, t]
    have c3 : cup21 wClass yClass s t t = 0 := by
      simp [cup21, yClass, t]
    have c4 : cup21 wClass yClass e e s = 0 := by
      have hnot : ¬ (4 * m ≤ 0 + 0) := by omega
      simp [cup21, wClass, e, oneD, hnot]
    have c5 : cup21 wClass yClass s e e = 0 := by
      simp [cup21, yClass, e, oneD]
    rw [c1, c2, c3, c4, c5]
    rfl
  rw [h1, h2, h3, h4', h5] at eval_sum
  simp only [d2, zmod2_sub_eq_add, htt, hts, hst, hee, hes, hse] at eval_sum
  have hzero :
      (η t s + η e s + η t ⟨⟨2 * m, by omega⟩, true⟩ + η t t) +
        (η s t + η ⟨⟨2 * m, by omega⟩, true⟩ t + η t ⟨⟨2 * m, by omega⟩, true⟩ + η t s) +
        (η t t + η ⟨⟨2 * m, by omega⟩, true⟩ t + η s e + η s t) +
        (η e s + η e s + η e s + η e e) +
        (η e e + η s e + η s e + η s e) = 0 := by
    generalize η t s = a
    generalize η e s = b
    generalize η t ⟨⟨2 * m, by omega⟩, true⟩ = c
    generalize η t t = d
    generalize η s t = f
    generalize η ⟨⟨2 * m, by omega⟩, true⟩ t = g
    generalize η s e = h
    generalize η e e = i
    calc
      (a + b + c + d) + (f + g + c + a) + (d + g + h + f) + (b + b + b + i) + (i + h + h + h)
          = (a + a) + (b + b) + (b + b) + (c + c) + (d + d) + (f + f) + (g + g) + (h + h) +
              (h + h) + (i + i) := by ac_rfl
      _ = 0 := by simp [zmod2_add_self]
  rw [hzero] at eval_sum
  exact (by decide : (0 : ZMod 2) ≠ 1) eval_sum

private def sumCycle (f : ℕ → ZMod 2) : ℕ → ZMod 2
  | 0 => 0
  | k + 1 => sumCycle f k + f k

private lemma sumCycle_step (f : ℕ → ZMod 2) (n : ℕ) (hn : 0 < n) :
    sumCycle f n = sumCycle f (n - 1) + f (n - 1) := by
  cases n with
  | zero => omega
  | succ k => rfl

private lemma sumCycle_d2_telescope {n : ℕ} (hn : 0 < n) (η : Dihedral n → Dihedral n → ZMod 2)
    (k : ℕ) (hk : k ≤ n) :
    sumCycle
      (fun a =>
        if ha : a < n then
          d2 (@mulD n) η (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
        else 0)
      k =
      η (oneD hn) (genR hn) + η (genR hn) (oneD hn) +
        η ⟨⟨k % n, Nat.mod_lt k hn⟩, false⟩ (genR hn) +
        η (genR hn) ⟨⟨k % n, Nat.mod_lt k hn⟩, false⟩ := by
  induction k with
  | zero =>
    simp only [sumCycle, Nat.zero_mod]
    have h0 : (⟨⟨0, Nat.mod_lt 0 hn⟩, false⟩ : Dihedral n) = oneD hn := rfl
    rw [h0]
    generalize η (oneD hn) (genR hn) = a
    generalize η (genR hn) (oneD hn) = b
    calc
      (0 : ZMod 2) = (a + a) + (b + b) := by simp [zmod2_add_self]
      _ = a + b + a + b := by ac_rfl
  | succ k ih =>
    have hklt : k < n := by omega
    have hkle : k ≤ n := by omega
    rw [sumCycle, ih hkle, dif_pos hklt]
    have hmk : k % n = k := Nat.mod_eq_of_lt hklt
    have heq1 : mulD (genR hn) ⟨⟨k, hklt⟩, false⟩ =
        ⟨⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩, false⟩ := by
      apply dihedral_ext
      · simp only [mulD, genR, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.mod_add_mod, Nat.add_comm]
      · rfl
    have heq2 : mulD ⟨⟨k, hklt⟩, false⟩ (genR hn) =
        ⟨⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩, false⟩ := by
      apply dihedral_ext
      · simp only [mulD, genR, Bool.false_eq_true, ↓reduceIte]
        rw [Nat.add_mod_mod]
      · rfl
    have hfk : (⟨⟨k % n, Nat.mod_lt k hn⟩, false⟩ : Dihedral n) = ⟨⟨k, hklt⟩, false⟩ := by
      apply dihedral_ext
      · exact hmk
      · rfl
    rw [hfk]
    simp only [d2, zmod2_sub_eq_add, heq1, heq2]
    generalize η (oneD hn) (genR hn) = a
    generalize η (genR hn) (oneD hn) = b
    generalize η ⟨⟨k, hklt⟩, false⟩ (genR hn) = c
    generalize η (genR hn) ⟨⟨k, hklt⟩, false⟩ = d
    generalize η ⟨⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩, false⟩ (genR hn) = e
    generalize η (genR hn) ⟨⟨(k + 1) % n, Nat.mod_lt (k + 1) hn⟩, false⟩ = f
    calc
      (a + b + c + d) + (c + e + f + d)
          = (a + b + e + f) + (c + c) + (d + d) := by ac_rfl
      _ = a + b + e + f := by simp [zmod2_add_self]

private lemma sumCycle_cup21_wx_lt {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n)
    (k : ℕ) (hk : k < n) :
    sumCycle
      (fun a =>
        if ha : a < n then
          cup21 wClass xClass (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
        else 0)
      k = 0 := by
  obtain ⟨m, rfl⟩ := h4
  have hm : 0 < m := by omega
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [sumCycle, ih (by omega), zero_add, dif_pos (by omega)]
    have h1lt : 1 < 4 * m := by omega
    have hnot : ¬ (4 * m ≤ 1 % (4 * m) + k) := by
      rw [Nat.mod_eq_of_lt h1lt]
      omega
    simp [cup21, wClass, genR, hnot]

private lemma cup21_wx_not_coboundary {n : ℕ} (hn : 0 < n) (h4 : 4 ∣ n) :
    ¬ Cohom3 (@mulD n) (cup21 wClass xClass) (fun _ _ _ => 0) := by
  rintro ⟨η, hη⟩
  have h1lt : 1 < n := by
    obtain ⟨m, rfl⟩ := h4
    omega
  have hsum_eq :
      sumCycle
        (fun a =>
          if ha : a < n then
            cup21 wClass xClass (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
          else 0)
        n =
      sumCycle
        (fun a =>
          if ha : a < n then
            d2 (@mulD n) η (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
          else 0)
        n := by
    have hcongr : ∀ k,
        sumCycle
          (fun a =>
            if ha : a < n then
              cup21 wClass xClass (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
            else 0)
          k =
        sumCycle
          (fun a =>
            if ha : a < n then
              d2 (@mulD n) η (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
            else 0)
          k := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [sumCycle, sumCycle, ih]
        by_cases ha : k < n
        · rw [dif_pos ha, dif_pos ha]
          have e := hη (genR hn) ⟨⟨k, ha⟩, false⟩ (genR hn)
          rw [sub_zero] at e
          rw [e]
        · rw [dif_neg ha, dif_neg ha]
    exact hcongr n
  have hrhs :
      sumCycle
        (fun a =>
          if ha : a < n then
            d2 (@mulD n) η (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
          else 0)
        n = 0 := by
    rw [sumCycle_d2_telescope hn η n (le_refl n)]
    have h0 : (⟨⟨n % n, Nat.mod_lt n hn⟩, false⟩ : Dihedral n) = oneD hn := by
      apply dihedral_ext
      · simp [oneD]
      · rfl
    rw [h0]
    generalize η (oneD hn) (genR hn) = a
    generalize η (genR hn) (oneD hn) = b
    calc
      a + b + a + b = (a + a) + (b + b) := by ac_rfl
      _ = 0 := by simp [zmod2_add_self]
  have hlhs :
      sumCycle
        (fun a =>
          if ha : a < n then
            cup21 wClass xClass (genR hn) ⟨⟨a, ha⟩, false⟩ (genR hn)
          else 0)
        n = 1 := by
    rw [sumCycle_step _ n hn, sumCycle_cup21_wx_lt hn h4 (n - 1) (by omega), zero_add,
        dif_pos (by omega)]
    have hge : n ≤ 1 % n + (n - 1) := by
      rw [Nat.mod_eq_of_lt h1lt]
      omega
    have hx1 : xClass (genR hn) = 1 := (xClass_cocycle hn h4).2.1
    unfold cup21
    rw [hx1, mul_one]
    simp [wClass, genR, hge]
  rw [hlhs, hrhs] at hsum_eq
  exact (by decide : (1 : ZMod 2) ≠ 0) hsum_eq

private lemma cohom3_symm {G : Type} {mul : G → G → G} {φ₁ φ₂ : G → G → G → ZMod 2}
    (h : Cohom3 mul φ₁ φ₂) : Cohom3 mul φ₂ φ₁ := by
  obtain ⟨η, hη⟩ := h
  refine ⟨η, ?_⟩
  intro g₁ g₂ g₃
  have e := hη g₁ g₂ g₃
  rw [zmod2_sub_eq_add] at e ⊢
  rw [add_comm]
  exact e

end OMA.P_mo_257964

theorem OMA.solution : type_of% @OMA.S_mo_257964.main := by
  intro n hn h4
  have hsq12 := OMA.P_mo_257964.sq1_wClass_cohom_cup12 (n := n)
  have h1221 := OMA.P_mo_257964.cup12_cohom_cup21 hn
  have hsq21 := OMA.P_mo_257964.cohom3_trans hsq12 h1221
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OMA.P_mo_257964.mulD_assoc
  · exact OMA.P_mo_257964.mulD_unit_inv hn
  · exact OMA.P_mo_257964.dihedral_presentation hn
  · exact OMA.P_mo_257964.projD_mulD hn
  · exact OMA.P_mo_257964.inclD_central_ker hn
  · exact OMA.P_mo_257964.projD_secD hn
  · exact OMA.P_mo_257964.secD_factor_set hn
  · exact OMA.P_mo_257964.xClass_cocycle hn h4
  · exact OMA.P_mo_257964.yClass_cocycle hn
  · exact ⟨OMA.P_mo_257964.wClass_isCocycle2, OMA.P_mo_257964.sq1_wClass_isCocycle3 hn⟩
  · exact OMA.P_mo_257964.d2Int_wClass_even
  · exact OMA.P_mo_257964.ring_relation_cohom2 hn h4
  · exact hsq21
  · exact hsq12
  · intro h0
    exact OMA.P_mo_257964.cup21_wy_not_coboundary hn h4
      (OMA.P_mo_257964.cohom3_trans (OMA.P_mo_257964.cohom3_symm hsq21) h0)
  · intro hguess
    have hwy_wxy := OMA.P_mo_257964.cohom3_trans (OMA.P_mo_257964.cohom3_symm hsq21) hguess
    obtain ⟨η, hη⟩ := hwy_wxy
    apply OMA.P_mo_257964.cup21_wx_not_coboundary hn h4
    refine ⟨η, ?_⟩
    intro g₁ g₂ g₃
    have e := hη g₁ g₂ g₃
    rw [OMA.P_mo_257964.zmod2_sub_eq_add] at e
    rw [sub_zero]
    rw [← add_assoc, add_comm (OMA.S_mo_257964.cup21 OMA.S_mo_257964.wClass OMA.S_mo_257964.yClass g₁ g₂ g₃),
        add_assoc, OMA.P_mo_257964.zmod2_add_self, add_zero] at e
    exact e
