import OMAStatements.S_mo_61300

namespace OMA.P_mo_61300

open OMA.S_mo_61300

private instance instDecidableIsNegBasis (d m : Nat) (a : Fin (d + 1) → Nat) :
    Decidable (IsNegBasis d m a) :=
  inferInstanceAs (Decidable ((∀ i, 1 ≤ a i) ∧ sumNat a = m))

/-! ### Section 1: Basic `sumNat`, `sumFin`, and reduced-ring lemmas -/

private theorem sumNat_congr {n : Nat} {f g : Fin n → Nat} (h : ∀ j, f j = g j) :
    sumNat f = sumNat g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumNat]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun j => h j.succ)]

private theorem sumNat_mul_left {n : Nat} (q : Nat) (f : Fin n → Nat) :
    q * sumNat f = sumNat (fun j => q * f j) := by
  induction n with
  | zero => simp [sumNat]
  | succ n ih =>
    simp only [sumNat, Nat.mul_add]
    rw [ih (fun j => f j.succ)]

private theorem pow_pow_eq_zero_imp {R : Type} [CommRing R] {p : Nat}
    (hred : ∀ x : R, x ^ p = 0 → x = 0) :
    ∀ (e : Nat) (x : R), x ^ (p ^ e) = 0 → x = 0 := by
  intro e
  induction e with
  | zero =>
    intro x hx
    simpa [Nat.pow_zero, pow_one] using hx
  | succ e ih =>
    intro x hx
    have hpow : x ^ (p ^ (e + 1)) = (x ^ (p ^ e)) ^ p := by
      rw [Nat.pow_succ, pow_mul]
    rw [hpow] at hx
    exact ih x (hred (x ^ (p ^ e)) hx)

private theorem sumFin_congr {R : Type} [AddCommMonoid R] {n : Nat} {f g : Fin n → R}
    (h : ∀ j, f j = g j) : sumFin f = sumFin g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin]
    rw [h ⟨0, Nat.zero_lt_succ n⟩, ih (fun j => h j.succ)]

private theorem sumFin_zero {R : Type} [AddCommMonoid R] {n : Nat} :
    sumFin (fun _ : Fin n => (0 : R)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [sumFin, zero_add]
    exact ih

private theorem sumFin_add {R : Type} [AddCommMonoid R] {n : Nat} (f g : Fin n → R) :
    sumFin (fun j => f j + g j) = sumFin f + sumFin g := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ) (fun j => g j.succ)]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, add_comm (g ⟨0, Nat.zero_lt_succ n⟩), add_assoc]

private theorem sumFin_mul_left {R : Type} [CommRing R] {n : Nat} (c : R) (f : Fin n → R) :
    sumFin (fun j => c * f j) = c * sumFin f := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ), mul_add]

private theorem sumFin_mul_right {R : Type} [CommRing R] {n : Nat} (f : Fin n → R) (c : R) :
    sumFin (fun j => f j * c) = sumFin f * c := by
  induction n with
  | zero => simp [sumFin]
  | succ n ih =>
    simp only [sumFin]
    rw [ih (fun j => f j.succ), add_mul]

private theorem sumFin_comm {R : Type} [AddCommMonoid R] {m n : Nat}
    (f : Fin m → Fin n → R) :
    sumFin (fun i => sumFin (fun j => f i j)) = sumFin (fun j => sumFin (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [sumFin]
    exact sumFin_zero.symm
  | succ m ih =>
    simp only [sumFin]
    rw [ih (fun i j => f i.succ j), ← sumFin_add]

private theorem sumFin_single_val {R : Type} [AddCommMonoid R] {n : Nat}
    (k : Fin n) (c : R) :
    sumFin (fun j : Fin n => if j = k then c else 0) = c := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    simp only [sumFin]
    cases k using Fin.cases with
    | zero =>
      have h0 : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) = 0 := rfl
      simp only [h0, ↓reduceIte]
      have hrest : sumFin (fun j : Fin n => if j.succ = 0 then c else 0) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun j => by simp [Fin.succ_ne_zero])]
        exact sumFin_zero
      rw [hrest, add_zero]
    | succ k' =>
      have hne : (⟨0, Nat.zero_lt_succ n⟩ : Fin (n + 1)) ≠ k'.succ := by
        intro h
        exact absurd (congrArg Fin.val h) (Nat.succ_ne_zero k'.val).symm
      simp only [hne, ↓reduceIte, zero_add]
      have hrest : sumFin (fun j : Fin n => if j.succ = k'.succ then c else 0) =
          sumFin (fun j : Fin n => if j = k' then c else 0) :=
        sumFin_congr (fun j => by
          if hj : j = k' then
            subst hj; simp
          else
            have hjs : j.succ ≠ k'.succ := fun h => hj (Fin.succ_inj.mp h)
            simp [hj, hjs])
      rw [hrest]
      exact ih k'

/-! ### Section 2: Part 1 — Frobenius injectivity on `H^d(P^d, O(-m))` with `Q`-divisor shift -/

private theorem part1_proj_space_frob :
    ∀ (R : Type) [CommRing R] (d p e m Δ : Nat)
      (_hp : 2 ≤ p) (_hΔ : Δ < p ^ e)
      (_hred : ∀ x : R, x ^ p = 0 → x = 0)
      (ξ : (Fin (d + 1) → Nat) → R),
      IsTopCechClass d m ξ →
      IsTopCechClass d (p ^ e * m - Δ) (frobShiftTopCech d p e Δ ξ) ∧
      ((∀ b, frobShiftTopCech d p e Δ ξ b = 0) → ∀ a, ξ a = 0) := by
  intro R _ d p e m Δ hp hΔ hred ξ hξ
  have hqpos : 0 < p ^ e := Nat.pos_of_ne_zero (by
    intro h0
    have := Nat.pow_pos (show 0 < p by omega) (n := e)
    omega)
  constructor
  · intro b hbnot
    simp only [frobShiftTopCech]
    split
    · rename_i hdiv
      rcases hdiv with ⟨hdiv0, hdivS⟩
      let a : Fin (d + 1) → Nat := fun i =>
        if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e else b i / p ^ e
      have hanot : ¬ IsNegBasis d m a := by
        intro ha
        apply hbnot
        rcases ha with ⟨hage1, hasum⟩
        constructor
        · intro i
          cases i using Fin.cases with
          | zero =>
            have ha0 : 1 ≤ (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e := hage1 ⟨0, Nat.zero_lt_succ d⟩
            have hmul : p ^ e * ((b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e) =
                b ⟨0, Nat.zero_lt_succ d⟩ + Δ := by
              have hdm := Nat.div_add_mod (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) (p ^ e)
              rw [hdiv0, Nat.add_zero] at hdm
              exact hdm
            have hge : p ^ e ≤ b ⟨0, Nat.zero_lt_succ d⟩ + Δ := by
              have h1 := Nat.mul_le_mul_left (p ^ e) ha0
              rw [Nat.mul_one, hmul] at h1
              exact h1
            have h0eq : (0 : Fin (d + 1)) = ⟨0, Nat.zero_lt_succ d⟩ := rfl
            rw [h0eq]
            omega
          | succ i' =>
            have hai : 1 ≤ b i'.succ / p ^ e := by
              have h := hage1 i'.succ
              simp only [a, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte] at h
              exact h
            have hmul : p ^ e * (b i'.succ / p ^ e) = b i'.succ := by
              have hdm := Nat.div_add_mod (b i'.succ) (p ^ e)
              rw [hdivS i', Nat.add_zero] at hdm
              exact hdm
            have hge : p ^ e ≤ b i'.succ := by
              have h1 := Nat.mul_le_mul_left (p ^ e) hai
              rw [Nat.mul_one, hmul] at h1
              exact h1
            omega
        · have hqm : p ^ e * m = sumNat b + Δ := by
            rw [← hasum, sumNat_mul_left]
            simp only [sumNat]
            have h0 : p ^ e * a ⟨0, Nat.zero_lt_succ d⟩ = b ⟨0, Nat.zero_lt_succ d⟩ + Δ := by
              simp only [a, ↓reduceIte]
              have hdm := Nat.div_add_mod (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) (p ^ e)
              rw [hdiv0, Nat.add_zero] at hdm
              exact hdm
            have hrest : sumNat (fun j : Fin d => p ^ e * a j.succ) =
                sumNat (fun j : Fin d => b j.succ) := by
              apply sumNat_congr
              intro j
              simp only [a, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
              have hdm := Nat.div_add_mod (b j.succ) (p ^ e)
              rw [hdivS j, Nat.add_zero] at hdm
              exact hdm
            rw [h0, hrest]
            omega
          omega
      have hξa : ξ a = 0 := hξ a hanot
      change (ξ a) ^ (p ^ e) = 0
      rw [hξa]
      cases hq : p ^ e with
      | zero => omega
      | succ q' => simp [pow_succ]
    · rfl
  · intro hzero a
    match instDecidableIsNegBasis d m a with
    | isTrue ha =>
      rcases ha with ⟨hage1, _⟩
      let b : Fin (d + 1) → Nat := fun i =>
        if i.val = 0 then p ^ e * a ⟨0, Nat.zero_lt_succ d⟩ - Δ else p ^ e * a i
      have hb0add : b ⟨0, Nat.zero_lt_succ d⟩ + Δ = p ^ e * a ⟨0, Nat.zero_lt_succ d⟩ := by
        simp only [b, ↓reduceIte]
        have ha0 : 1 ≤ a ⟨0, Nat.zero_lt_succ d⟩ := hage1 ⟨0, Nat.zero_lt_succ d⟩
        have hge : p ^ e ≤ p ^ e * a ⟨0, Nat.zero_lt_succ d⟩ := by
          have h1 := Nat.mul_le_mul_left (p ^ e) ha0
          rw [Nat.mul_one] at h1
          exact h1
        omega
      have hcond0 : (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) % p ^ e = 0 := by
        rw [hb0add]
        exact Nat.mul_mod_right (p ^ e) (a ⟨0, Nat.zero_lt_succ d⟩)
      have hcondS : ∀ i : Fin d, b i.succ % p ^ e = 0 := by
        intro i
        simp only [b, Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte]
        exact Nat.mul_mod_right (p ^ e) (a i.succ)
      have haeq : (fun i : Fin (d + 1) =>
          if i.val = 0 then (b ⟨0, Nat.zero_lt_succ d⟩ + Δ) / p ^ e else b i / p ^ e) = a := by
        funext i
        cases i using Fin.cases with
        | zero =>
          simp only [Fin.val_zero, ↓reduceIte, hb0add]
          exact Nat.mul_div_cancel_left (a ⟨0, Nat.zero_lt_succ d⟩) hqpos
        | succ i' =>
          simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceIte, b]
          exact Nat.mul_div_cancel_left (a i'.succ) hqpos
      have hzb := hzero b
      simp only [frobShiftTopCech] at hzb
      rw [if_pos ⟨hcond0, hcondS⟩, haeq] at hzb
      exact pow_pow_eq_zero_imp hred e (ξ a) hzb
    | isFalse ha => exact hξ a ha

/-! ### Section 3: Part 2 — Smooth Fermat quintic `x^5 + y^5 + z^5 = 0` in char `2` -/

private theorem char2_five_eq_one {R : Type} [CommRing R] (h2 : (2 : R) = 0) :
    (5 : R) = 1 := by
  have h5 : (5 : R) = 2 + 2 + 1 := by
    have h2' : (2 : R) = (2 : Nat) := rfl
    have h5' : (5 : R) = (5 : Nat) := rfl
    rw [h5', h2']
    have hnat : (5 : Nat) = 2 + 2 + 1 := rfl
    rw [hnat, Nat.cast_add, Nat.cast_add, Nat.cast_one]
  rw [h5, h2, add_zero, zero_add]

private theorem isNegBasis_three {m : Nat} (a : Fin 3 → Nat) :
    IsNegBasis 2 m a ↔
    1 ≤ a ⟨0, by decide⟩ ∧ 1 ≤ a ⟨1, by decide⟩ ∧ 1 ≤ a ⟨2, by decide⟩ ∧
    a ⟨0, by decide⟩ + a ⟨1, by decide⟩ + a ⟨2, by decide⟩ = m := by
  constructor
  · intro ⟨hge, hsum⟩
    refine ⟨hge ⟨0, by decide⟩, hge ⟨1, by decide⟩, hge ⟨2, by decide⟩, ?_⟩
    change a ⟨0, by decide⟩ + (a ⟨1, by decide⟩ + (a ⟨2, by decide⟩ + 0)) = m at hsum
    omega
  · intro ⟨h0, h1, h2, hsum⟩
    constructor
    · intro ⟨i, hi⟩
      match i, hi with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
    · change a ⟨0, by decide⟩ + (a ⟨1, by decide⟩ + (a ⟨2, by decide⟩ + 0)) = m
      omega

private theorem tripleNat_eta (a : Fin 3 → Nat) :
    tripleNat (a ⟨0, by decide⟩) (a ⟨1, by decide⟩) (a ⟨2, by decide⟩) = a := by
  funext ⟨i, hi⟩
  match i, hi with
  | 0, _ => rfl
  | 1, _ => rfl
  | 2, _ => rfl

private theorem tripleNat_0 (x y z : Nat) : tripleNat x y z ⟨0, by decide⟩ = x := rfl
private theorem tripleNat_1 (x y z : Nat) : tripleNat x y z ⟨1, by decide⟩ = y := rfl
private theorem tripleNat_2 (x y z : Nat) : tripleNat x y z ⟨2, by decide⟩ = z := rfl

private theorem frobQuintic_kills_ge3 {R : Type} [CommRing R]
    (hred : ∀ x : R, x ^ 2 = 0 → x = 0)
    {m : Nat} (ξ : (Fin 3 → Nat) → R)
    (hzero : ∀ b, frobFermatQuintic m ξ b = 0)
    (a : Fin 3 → Nat) (ha : IsNegBasis 2 (m + 5) a)
    (hmax : 3 ≤ a ⟨0, by decide⟩ ∨ 3 ≤ a ⟨1, by decide⟩ ∨ 3 ≤ a ⟨2, by decide⟩) :
    ξ a = 0 := by
  rcases (isNegBasis_three a).mp ha with ⟨ha0, ha1, ha2, hasum⟩
  rcases hmax with h0 | h1 | h2
  · let b := tripleNat (2 * a ⟨0, by decide⟩ - 5) (2 * a ⟨1, by decide⟩) (2 * a ⟨2, by decide⟩)
    have hb0 : b ⟨0, by decide⟩ = 2 * a ⟨0, by decide⟩ - 5 := tripleNat_0 _ _ _
    have hb1 : b ⟨1, by decide⟩ = 2 * a ⟨1, by decide⟩ := tripleNat_1 _ _ _
    have hb2 : b ⟨2, by decide⟩ = 2 * a ⟨2, by decide⟩ := tripleNat_2 _ _ _
    have hzb := hzero b
    have hcond : 1 ≤ b ⟨0, by decide⟩ ∧ 1 ≤ b ⟨1, by decide⟩ ∧ 1 ≤ b ⟨2, by decide⟩ ∧
        b ⟨0, by decide⟩ + b ⟨1, by decide⟩ + b ⟨2, by decide⟩ = 2 * m + 5 := by omega
    have hpx : b ⟨0, by decide⟩ % 2 = 1 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 0 := by omega
    have hpy : ¬ (b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 1 ∧ b ⟨2, by decide⟩ % 2 = 0) := by omega
    have hpz : ¬ (b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 1) := by omega
    have hrec : tripleNat ((b ⟨0, by decide⟩ + 5) / 2) (b ⟨1, by decide⟩ / 2) (b ⟨2, by decide⟩ / 2) = a := by
      have h0' : (b ⟨0, by decide⟩ + 5) / 2 = a ⟨0, by decide⟩ := by omega
      have h1' : b ⟨1, by decide⟩ / 2 = a ⟨1, by decide⟩ := by omega
      have h2' : b ⟨2, by decide⟩ / 2 = a ⟨2, by decide⟩ := by omega
      rw [h0', h1', h2', tripleNat_eta]
    simp only [frobFermatQuintic] at hzb
    rw [if_pos hcond, if_pos hpx, if_neg hpy, if_neg hpz, add_zero, add_zero, hrec] at hzb
    exact hred (ξ a) hzb
  · let b := tripleNat (2 * a ⟨0, by decide⟩) (2 * a ⟨1, by decide⟩ - 5) (2 * a ⟨2, by decide⟩)
    have hb0 : b ⟨0, by decide⟩ = 2 * a ⟨0, by decide⟩ := tripleNat_0 _ _ _
    have hb1 : b ⟨1, by decide⟩ = 2 * a ⟨1, by decide⟩ - 5 := tripleNat_1 _ _ _
    have hb2 : b ⟨2, by decide⟩ = 2 * a ⟨2, by decide⟩ := tripleNat_2 _ _ _
    have hzb := hzero b
    have hcond : 1 ≤ b ⟨0, by decide⟩ ∧ 1 ≤ b ⟨1, by decide⟩ ∧ 1 ≤ b ⟨2, by decide⟩ ∧
        b ⟨0, by decide⟩ + b ⟨1, by decide⟩ + b ⟨2, by decide⟩ = 2 * m + 5 := by omega
    have hpx : ¬ (b ⟨0, by decide⟩ % 2 = 1 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 0) := by omega
    have hpy : b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 1 ∧ b ⟨2, by decide⟩ % 2 = 0 := by omega
    have hpz : ¬ (b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 1) := by omega
    have hrec : tripleNat (b ⟨0, by decide⟩ / 2) ((b ⟨1, by decide⟩ + 5) / 2) (b ⟨2, by decide⟩ / 2) = a := by
      have h0' : b ⟨0, by decide⟩ / 2 = a ⟨0, by decide⟩ := by omega
      have h1' : (b ⟨1, by decide⟩ + 5) / 2 = a ⟨1, by decide⟩ := by omega
      have h2' : b ⟨2, by decide⟩ / 2 = a ⟨2, by decide⟩ := by omega
      rw [h0', h1', h2', tripleNat_eta]
    simp only [frobFermatQuintic] at hzb
    rw [if_pos hcond, if_neg hpx, if_pos hpy, if_neg hpz, zero_add, add_zero, hrec] at hzb
    exact hred (ξ a) hzb
  · let b := tripleNat (2 * a ⟨0, by decide⟩) (2 * a ⟨1, by decide⟩) (2 * a ⟨2, by decide⟩ - 5)
    have hb0 : b ⟨0, by decide⟩ = 2 * a ⟨0, by decide⟩ := tripleNat_0 _ _ _
    have hb1 : b ⟨1, by decide⟩ = 2 * a ⟨1, by decide⟩ := tripleNat_1 _ _ _
    have hb2 : b ⟨2, by decide⟩ = 2 * a ⟨2, by decide⟩ - 5 := tripleNat_2 _ _ _
    have hzb := hzero b
    have hcond : 1 ≤ b ⟨0, by decide⟩ ∧ 1 ≤ b ⟨1, by decide⟩ ∧ 1 ≤ b ⟨2, by decide⟩ ∧
        b ⟨0, by decide⟩ + b ⟨1, by decide⟩ + b ⟨2, by decide⟩ = 2 * m + 5 := by omega
    have hpx : ¬ (b ⟨0, by decide⟩ % 2 = 1 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 0) := by omega
    have hpy : ¬ (b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 1 ∧ b ⟨2, by decide⟩ % 2 = 0) := by omega
    have hpz : b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 1 := by omega
    have hrec : tripleNat (b ⟨0, by decide⟩ / 2) (b ⟨1, by decide⟩ / 2) ((b ⟨2, by decide⟩ + 5) / 2) = a := by
      have h0' : b ⟨0, by decide⟩ / 2 = a ⟨0, by decide⟩ := by omega
      have h1' : b ⟨1, by decide⟩ / 2 = a ⟨1, by decide⟩ := by omega
      have h2' : (b ⟨2, by decide⟩ + 5) / 2 = a ⟨2, by decide⟩ := by omega
      rw [h0', h1', h2', tripleNat_eta]
    simp only [frobFermatQuintic] at hzb
    rw [if_pos hcond, if_neg hpx, if_neg hpy, if_pos hpz, zero_add, zero_add, hrec] at hzb
    exact hred (ξ a) hzb

private def quinticKerGen {R : Type} [CommRing R] : (Fin 3 → Nat) → R :=
  fun a => if a ⟨0, by decide⟩ = 2 ∧ a ⟨1, by decide⟩ = 2 ∧ a ⟨2, by decide⟩ = 2 then 1 else 0

private theorem part2_fermat_quintic :
    ∀ (R : Type) [CommRing R] (_h2 : (2 : R) = 0) (_h01 : (1 : R) ≠ 0)
      (_hred : ∀ x : R, x ^ 2 = 0 → x = 0),
      (∀ x y z : R, 5 * x ^ 4 = 0 → 5 * y ^ 4 = 0 → 5 * z ^ 4 = 0 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      (∃ ξ0 : (Fin 3 → Nat) → R,
        IsTopCechClass 2 6 ξ0 ∧
        (∃ a, ξ0 a ≠ 0) ∧
        (∀ b, frobFermatQuintic 1 ξ0 b = 0) ∧
        (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 6 ξ →
          ((∀ b, frobFermatQuintic 1 ξ b = 0) ↔
            ∃ c : R, ∀ a, ξ a = c * ξ0 a))) ∧
      (∀ m : Nat, 2 ≤ m → ∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 (m + 5) ξ →
        (∀ b, frobFermatQuintic m ξ b = 0) → ∀ a, ξ a = 0) := by
  intro R _ h2 h01 hred
  have h51 : (5 : R) = 1 := char2_five_eq_one h2
  have hpow4 : ∀ x : R, x ^ 4 = 0 → x = 0 := by
    intro x hx
    have h4 : x ^ 4 = (x ^ 2) ^ 2 := by
      have : (4 : Nat) = 2 * 2 := rfl
      rw [this, pow_mul]
    rw [h4] at hx
    exact hred x (hred (x ^ 2) hx)
  refine ⟨?_, ?_, ?_⟩
  · intro x y z hx hy hz
    rw [h51, one_mul] at hx hy hz
    exact ⟨hpow4 x hx, hpow4 y hy, hpow4 z hz⟩
  · refine ⟨quinticKerGen, ?_, ?_, ?_, ?_⟩
    · intro a ha
      simp only [quinticKerGen]
      split
      · rename_i h222
        exfalso
        apply ha
        exact (isNegBasis_three a).mpr (by omega)
      · rfl
    · refine ⟨tripleNat 2 2 2, ?_⟩
      simp only [quinticKerGen, tripleNat, ↓reduceIte]
      exact h01
    · intro b
      simp only [frobFermatQuintic]
      split
      · rename_i hcond
        have hkg : ∀ x y z : Nat, ¬ (x = 2 ∧ y = 2 ∧ z = 2) → quinticKerGen (R := R) (tripleNat x y z) = 0 := by
          intro x y z hne
          simp only [quinticKerGen, tripleNat, ↓reduceIte]
          have h10 : (1 : Nat) ≠ 0 := by decide
          have h20 : (2 : Nat) ≠ 0 := by decide
          have h21 : (2 : Nat) ≠ 1 := by decide
          simp only [h10, h20, h21, ↓reduceIte, hne]
        have htx : (if b ⟨0, by decide⟩ % 2 = 1 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 0 then
            (quinticKerGen (tripleNat ((b ⟨0, by decide⟩ + 5) / 2) (b ⟨1, by decide⟩ / 2) (b ⟨2, by decide⟩ / 2))) ^ 2 else (0 : R)) = 0 := by
          split
          · rw [hkg _ _ _ (by omega)]; simp [pow_succ]
          · rfl
        have hty : (if b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 1 ∧ b ⟨2, by decide⟩ % 2 = 0 then
            (quinticKerGen (tripleNat (b ⟨0, by decide⟩ / 2) ((b ⟨1, by decide⟩ + 5) / 2) (b ⟨2, by decide⟩ / 2))) ^ 2 else (0 : R)) = 0 := by
          split
          · rw [hkg _ _ _ (by omega)]; simp [pow_succ]
          · rfl
        have htz : (if b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 1 then
            (quinticKerGen (tripleNat (b ⟨0, by decide⟩ / 2) (b ⟨1, by decide⟩ / 2) ((b ⟨2, by decide⟩ + 5) / 2))) ^ 2 else (0 : R)) = 0 := by
          split
          · rw [hkg _ _ _ (by omega)]; simp [pow_succ]
          · rfl
        rw [htx, hty, htz, add_zero, add_zero]
      · rfl
    · intro ξ hξ
      constructor
      · intro hzero
        refine ⟨ξ (tripleNat 2 2 2), ?_⟩
        intro a
        if h222 : a ⟨0, by decide⟩ = 2 ∧ a ⟨1, by decide⟩ = 2 ∧ a ⟨2, by decide⟩ = 2 then
          have haeq : a = tripleNat 2 2 2 := by
            rw [← tripleNat_eta a, h222.1, h222.2.1, h222.2.2]
          rw [haeq]
          simp [quinticKerGen, tripleNat]
        else
          simp only [quinticKerGen, h222, ↓reduceIte, mul_zero]
          match instDecidableIsNegBasis 2 6 a with
          | isTrue ha =>
            rcases (isNegBasis_three a).mp ha with ⟨ha0, ha1, ha2, hasum⟩
            have hmax : 3 ≤ a ⟨0, by decide⟩ ∨ 3 ≤ a ⟨1, by decide⟩ ∨ 3 ≤ a ⟨2, by decide⟩ := by omega
            exact frobQuintic_kills_ge3 hred ξ hzero a ha hmax
          | isFalse ha => exact hξ a ha
      · rintro ⟨c, hc⟩ b
        simp only [frobFermatQuintic]
        split
        · rename_i hcond
          have hkg : ∀ x y z : Nat, ¬ (x = 2 ∧ y = 2 ∧ z = 2) → quinticKerGen (R := R) (tripleNat x y z) = 0 := by
            intro x y z hne
            simp only [quinticKerGen, tripleNat, ↓reduceIte]
            have h10 : (1 : Nat) ≠ 0 := by decide
            have h20 : (2 : Nat) ≠ 0 := by decide
            have h21 : (2 : Nat) ≠ 1 := by decide
            simp only [h10, h20, h21, ↓reduceIte, hne]
          have htx : (if b ⟨0, by decide⟩ % 2 = 1 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 0 then
              (ξ (tripleNat ((b ⟨0, by decide⟩ + 5) / 2) (b ⟨1, by decide⟩ / 2) (b ⟨2, by decide⟩ / 2))) ^ 2 else (0 : R)) = 0 := by
            split
            · rw [hc, hkg _ _ _ (by omega)]; simp [pow_succ]
            · rfl
          have hty : (if b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 1 ∧ b ⟨2, by decide⟩ % 2 = 0 then
              (ξ (tripleNat (b ⟨0, by decide⟩ / 2) ((b ⟨1, by decide⟩ + 5) / 2) (b ⟨2, by decide⟩ / 2))) ^ 2 else (0 : R)) = 0 := by
            split
            · rw [hc, hkg _ _ _ (by omega)]; simp [pow_succ]
            · rfl
          have htz : (if b ⟨0, by decide⟩ % 2 = 0 ∧ b ⟨1, by decide⟩ % 2 = 0 ∧ b ⟨2, by decide⟩ % 2 = 1 then
              (ξ (tripleNat (b ⟨0, by decide⟩ / 2) (b ⟨1, by decide⟩ / 2) ((b ⟨2, by decide⟩ + 5) / 2))) ^ 2 else (0 : R)) = 0 := by
            split
            · rw [hc, hkg _ _ _ (by omega)]; simp [pow_succ]
            · rfl
          rw [htx, hty, htz, add_zero, add_zero]
        · rfl
  · intro m hm ξ hξ hzero a
    match instDecidableIsNegBasis 2 (m + 5) a with
    | isTrue ha =>
      rcases (isNegBasis_three a).mp ha with ⟨ha0, ha1, ha2, hasum⟩
      have hmax : 3 ≤ a ⟨0, by decide⟩ ∨ 3 ≤ a ⟨1, by decide⟩ ∨ 3 ≤ a ⟨2, by decide⟩ := by omega
      exact frobQuintic_kills_ge3 hred ξ hzero a ha hmax
    | isFalse ha => exact hξ a ha

/-! ### Section 4: Part 3 — Hasse invariant dichotomy on plane cubics -/

private theorem part3_plane_cubics :
    ∀ (R : Type) [CommRing R] (_hred : ∀ x : R, x ^ 2 = 0 → x = 0),
      (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 3 ξ →
        ∀ b, frobPlaneCubic (1 : R) 1 1 0 ξ b = 0) ∧
      (∀ ξ : (Fin 3 → Nat) → R, IsTopCechClass 2 3 ξ →
        (∀ b, frobPlaneCubic (1 : R) 1 1 1 ξ b = 0) → ∀ a, ξ a = 0) := by
  intro R _ hred
  constructor
  · intro ξ _ b
    simp only [frobPlaneCubic]
    split
    · rename_i hcond
      have hb0 : b ⟨0, by decide⟩ = 1 := by omega
      have hb1 : b ⟨1, by decide⟩ = 1 := by omega
      have hb2 : b ⟨2, by decide⟩ = 1 := by omega
      rw [hb0, hb1, hb2]
      simp
    · rfl
  · intro ξ hξ hzero a
    match instDecidableIsNegBasis 2 3 a with
    | isTrue ha =>
      rcases (isNegBasis_three a).mp ha with ⟨ha0, ha1, ha2, hasum⟩
      have ha111 : a ⟨0, by decide⟩ = 1 ∧ a ⟨1, by decide⟩ = 1 ∧ a ⟨2, by decide⟩ = 1 := by omega
      have haeq : a = tripleNat 1 1 1 := by
        rw [← tripleNat_eta a, ha111.1, ha111.2.1, ha111.2.2]
      have hzb := hzero (tripleNat 1 1 1)
      have h0 : tripleNat 1 1 1 ⟨0, by decide⟩ = 1 := rfl
      have h1 : tripleNat 1 1 1 ⟨1, by decide⟩ = 1 := rfl
      have h2 : tripleNat 1 1 1 ⟨2, by decide⟩ = 1 := rfl
      simp only [frobPlaneCubic, h0, h1, h2] at hzb
      have hsq : (ξ (tripleNat 1 1 1)) ^ 2 = 0 := by simpa using hzb
      rw [haeq]
      exact hred (ξ (tripleNat 1 1 1)) hsq
    | isFalse ha => exact hξ a ha

/-! ### Section 5: Part 4 — Iterated Frobenius kernel monotonicity & Serre–Cartier duality -/

private theorem part4_monotonicity_and_duality :
    ((∀ (V : Nat → Type) (z : ∀ k, V k) (F : ∀ k, V k → V (k + 1)),
        (∀ k, F k (z k) = z (k + 1)) →
        ∀ e1 e2 : Nat, e1 ≤ e2 → ∀ x : V 0,
          iterMap V F e1 x = z e1 → iterMap V F e2 x = z e2) ∧
      (∀ (R : Type) [CommRing R] (n m : Nat) (M : Fin m → Fin n → R) (φ : R → R),
        (∀ η : Fin m → R, ∀ ξ : Fin n → R,
          sumFin (fun i => η i * semilinearFrob M φ ξ i) =
          sumFin (fun j => cartierTrace M η j * φ (ξ j))) ∧
        ((∀ x : R, φ x = 0 → x = 0) →
          (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w) →
          ∀ ξ : Fin n → R, (∀ i, semilinearFrob M φ ξ i = 0) → ∀ j, ξ j = 0) ∧
        ((1 : R) ≠ 0 →
          (∀ x : R, φ x = 0 → x = 0) →
          (∃ ξ : Fin n → R, (∃ j, ξ j ≠ 0) ∧ ∀ i, semilinearFrob M φ ξ i = 0) →
          ¬ (∀ w : Fin n → R, ∃ η : Fin m → R, cartierTrace M η = w)))) := by
  constructor
  · intro V z F hFz e1 e2 hle x hx
    induction hle with
    | refl => exact hx
    | step _ ih =>
      simp only [iterMap]
      rw [ih, hFz]
  · intro R _ n m M φ
    have hadj : ∀ η : Fin m → R, ∀ ξ : Fin n → R,
        sumFin (fun i => η i * semilinearFrob M φ ξ i) =
        sumFin (fun j => cartierTrace M η j * φ (ξ j)) := by
      intro η ξ
      simp only [semilinearFrob, cartierTrace]
      rw [sumFin_congr (fun i => (sumFin_mul_left (η i) _).symm)]
      rw [sumFin_comm]
      apply sumFin_congr
      intro j
      rw [← sumFin_mul_right]
      apply sumFin_congr
      intro i
      rw [← mul_assoc, mul_comm (η i) (M i j), mul_assoc]
    refine ⟨hadj, ?_, ?_⟩
    · intro hφinj hsurj ξ hF0 j0
      let ej : Fin n → R := fun j => if j = j0 then 1 else 0
      rcases hsurj ej with ⟨η, hη⟩
      have hpair := hadj η ξ
      have hlhs : sumFin (fun i => η i * semilinearFrob M φ ξ i) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun i => by rw [hF0 i, mul_zero])]
        exact sumFin_zero
      have hrhs : sumFin (fun j => cartierTrace M η j * φ (ξ j)) = φ (ξ j0) := by
        rw [hη]
        have hf : (fun j : Fin n => ej j * φ (ξ j)) =
            (fun j : Fin n => if j = j0 then φ (ξ j0) else 0) := by
          funext j
          if hj : j = j0 then
            subst hj; simp [ej]
          else
            simp [ej, hj]
        rw [hf]
        exact sumFin_single_val j0 (φ (ξ j0))
      rw [hlhs, hrhs] at hpair
      exact hφinj (ξ j0) hpair.symm
    · intro _ hφinj ⟨ξ, ⟨j0, hj0⟩, hF0⟩ hsurj
      let ej : Fin n → R := fun j => if j = j0 then 1 else 0
      rcases hsurj ej with ⟨η, hη⟩
      have hpair := hadj η ξ
      have hlhs : sumFin (fun i => η i * semilinearFrob M φ ξ i) = 0 := by
        rw [sumFin_congr (g := fun _ => 0) (fun i => by rw [hF0 i, mul_zero])]
        exact sumFin_zero
      have hrhs : sumFin (fun j => cartierTrace M η j * φ (ξ j)) = φ (ξ j0) := by
        rw [hη]
        have hf : (fun j : Fin n => ej j * φ (ξ j)) =
            (fun j : Fin n => if j = j0 then φ (ξ j0) else 0) := by
          funext j
          if hj : j = j0 then
            subst hj; simp [ej]
          else
            simp [ej, hj]
        rw [hf]
        exact sumFin_single_val j0 (φ (ξ j0))
      rw [hlhs, hrhs] at hpair
      exact hj0 (hφinj (ξ j0) hpair.symm)

/-! ### Main Theorem -/

private theorem main_proof : type_of% @OMA.S_mo_61300.main :=
  ⟨part1_proj_space_frob, part2_fermat_quintic, part3_plane_cubics, part4_monotonicity_and_duality⟩

end OMA.P_mo_61300

theorem OMA.solution : type_of% @OMA.S_mo_61300.main :=
  OMA.P_mo_61300.main_proof
