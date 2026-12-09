import FormalConjectures.Wikipedia.DiophantineTuple
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.NormNum.Prime
import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Tactic.Ring
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum.LegendreSymbol

/-! Baker-Davenport theorem for `{1, 3, 8}` via Kedlaya's constrained Pell method. -/

namespace OMA.Tuple138

open DiophantineTuple

def coeff : Nat → Int × Int
  | 0 => (1, 0)
  | n + 1 => let (u, v) := coeff n; (2 * u + 3 * v, u + 2 * v)

def U (n : Nat) : Int := (coeff n).1
def V (n : Nat) : Int := (coeff n).2

def shift (n : Nat) (A B : Int) : Int × Int :=
  (U n * A + 3 * V n * B, V n * A + U n * B)

@[simp] theorem U_zero : U 0 = 1 := rfl
@[simp] theorem V_zero : V 0 = 0 := rfl

theorem U_succ (n : Nat) : U (n + 1) = 2 * U n + 3 * V n := by simp [U, V, coeff]
theorem V_succ (n : Nat) : V (n + 1) = U n + 2 * V n := by simp [U, V, coeff]

theorem coeff_nonneg (n : Nat) : 0 < U n ∧ 0 ≤ V n := by
  induction n with
  | zero => simp
  | succ n ih => rw [U_succ, V_succ]; omega

theorem coeff_add (m n : Nat) :
    U (m + n) = U m * U n + 3 * V m * V n ∧ V (m + n) = U m * V n + V m * U n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.add_succ, U_succ, V_succ, ih.1, ih.2, U_succ, V_succ]
    constructor <;> grind

theorem shift_succ (n : Nat) (A B : Int) :
    shift (n + 1) A B = (2 * (shift n A B).1 + 3 * (shift n A B).2,
      (shift n A B).1 + 2 * (shift n A B).2) := by
  unfold shift; rw [U_succ, V_succ]; congr 1 <;> grind

theorem shift_add (m n : Nat) (A B : Int) :
    shift (m + n) A B = shift m (shift n A B).1 (shift n A B).2 := by
  unfold shift; rw [(coeff_add m n).1, (coeff_add m n).2]; congr 1 <;> grind

theorem unit_norm (n : Nat) : U n * U n - 3 * V n * V n = 1 := by
  induction n with
  | zero => decide
  | succ n ih => rw [U_succ, V_succ]; grind

theorem odd_even_dvd (r k : Nat) :
    U r ∣ U (r * (2 * k + 1)) ∧ U r ∣ V (r * (2 * k)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : r * (2 * (k + 1)) = r * (2 * k + 1) + r := by rw [← Nat.mul_succ]; congr 1
    have ho : r * (2 * (k + 1) + 1) = r * (2 * (k + 1)) + r := Nat.mul_succ _ _
    have hEven : U r ∣ V (r * (2 * (k + 1))) := by
      rw [he, (coeff_add _ _).2]
      exact Int.dvd_add (Int.dvd_mul_of_dvd_left ih.1) (Int.dvd_mul_left _ _)
    refine ⟨?_, hEven⟩
    rw [ho, (coeff_add _ _).1]
    exact Int.dvd_add (Int.dvd_mul_left _ _)
      (Int.dvd_mul_of_dvd_left (Int.dvd_mul_of_dvd_right hEven))

theorem odd_shift_dvd (r k : Nat) (A B : Int) :
    U r ∣ (shift (r * (2 * k + 1)) A B).1 * (shift (r * (2 * k + 1)) A B).1 + 3 * B * B := by
  let n := r * (2 * k + 1)
  have hn : U n * U n = 3 * V n * V n + 1 := by have := unit_norm n; omega
  obtain ⟨t, ht⟩ := (odd_even_dvd r k).1
  refine ⟨t * (U n * (A * A + 3 * B * B) + 6 * A * V n * B), ?_⟩
  change (U n * A + 3 * V n * B) * (U n * A + 3 * V n * B) + 3 * B * B = _
  rw [← mul_assoc, ← ht]
  linear_combination -3 * B * B * hn

private theorem descend_three (x y : Int) (hx : 1 < x) (hy : 0 < y)
    (he : y * y - 3 * x * x = -2) :
    0 < 2 * x - y ∧ 2 * x - y < x ∧ 0 < 2 * y - 3 * x ∧
    (2 * y - 3 * x) * (2 * y - 3 * x) - 3 * (2 * x - y) * (2 * x - y) = -2 := by
  have h1 : y < 2 * x := Int.lt_of_not_ge fun _ => by nlinarith
  have h2 : x < y := Int.lt_of_not_ge fun _ => by nlinarith
  have h3 : 3 * x < 2 * y := Int.lt_of_not_ge fun _ => by nlinarith
  exact ⟨by omega, by omega, by omega, by grind⟩

def three : Nat → Int × Int
  | 0 => (1, 1)
  | n + 1 => let (x, y) := three n; (2 * x + y, 3 * x + 2 * y)

theorem three_complete (x y : Int) (hx : 0 < x) (hy : 0 < y)
    (he : y * y - 3 * x * x = -2) : ∃ n, three n = (x, y) := by
  if h : x = 1 then
    subst x
    have hyy : y = 1 := by
      have hh : (y - 1) * (y + 1) = 0 := by grind
      rcases Int.mul_eq_zero.mp hh with h | h <;> omega
    exact ⟨0, by simp [three, hyy]⟩
  else
    obtain ⟨hx', _, hy', he'⟩ := descend_three x y (by omega) hy he
    obtain ⟨n, hn⟩ := three_complete (2 * x - y) (2 * y - 3 * x) hx' hy' he'
    refine ⟨n + 1, ?_⟩
    simp only [three, hn, Prod.mk.injEq]; omega
termination_by x.toNat
decreasing_by omega

theorem U_mod_four (r : Nat) (hr : 4 ∣ r) : (U r).toNat % 4 = 1 := by
  obtain ⟨t, rfl⟩ := hr
  have h : U (4 * t) % 4 = 1 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [Nat.mul_succ, (coeff_add _ 4).1, show U 4 = 97 by decide, show V 4 = 56 by decide]
      omega
  have hp := (coeff_nonneg (4 * t)).1; omega

theorem standard_seed (n : Nat) : shift n 1 1 = ((three n).2, (three n).1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [shift_succ, ih]
    cases he : three n with
    | mk x y => simp [three, he]; omega

theorem minus_one_seed (n : Nat) : shift (n + 1) (-1) 1 = ((three n).2, (three n).1) := by
  rw [shift_add]; exact standard_seed n

theorem minus_three_seed (n : Nat) : shift (n + 3) (-19) 11 = ((three n).2, (three n).1) := by
  rw [shift_add]; exact standard_seed n

theorem plus_two_seed (n : Nat) (hn : 2 ≤ n) : shift (n - 2) 19 11 = ((three n).2, (three n).1) := by
  simpa [Nat.sub_add_cancel hn, standard_seed, three] using (shift_add (n - 2) 2 1 1).symm

private def residuePair (p : ℕ) : ℕ → ZMod p × ZMod p
  | 0 => (1, 1)
  | n + 1 => let (x, y) := residuePair p n; (2 * x + y, 3 * x + 2 * y)

private theorem residuePair_eq (p n : ℕ) :
    residuePair p n = (((three n).1 : ZMod p), ((three n).2 : ZMod p)) := by
  induction n with
  | zero => simp [residuePair, three]
  | succ n ih => simp [residuePair, three, ih]

private theorem periodic (p : ℕ) (h : residuePair p 120 = residuePair p 0) (n : ℕ) :
    residuePair p (n + 120) = residuePair p n := by
  induction n with
  | zero => exact h
  | succ n ih => rw [show n + 1 + 120 = (n + 120) + 1 by omega, residuePair, ih, residuePair]

private def powBits {R : Type} [Monoid R] : ℕ → R → ℕ → R
  | 0, _, _ => 1
  | fuel + 1, a, n =>
    let b := powBits fuel (a * a) (n / 2)
    if n % 2 = 0 then b else a * b

private theorem powBits_eq {R : Type} [Monoid R] (fuel : ℕ) (a : R) (n : ℕ)
    (hn : n < 2 ^ fuel) : powBits fuel a n = a ^ n := by
  induction fuel generalizing a n with
  | zero =>
    have : n = 0 := by simpa using hn
    subst n; simp [powBits]
  | succ fuel ih =>
    rw [pow_succ] at hn
    simp only [powBits, ih _ _ (by omega : n / 2 < 2 ^ fuel), ← pow_two a, ← pow_mul]
    split
    · congr 1; omega
    · rw [← pow_succ']; congr 1; omega

private def radicand (p n : ℕ) : ZMod p :=
  let x := (residuePair p n).1; 8 * x * x - 7

private def passes (p n : ℕ) : Prop :=
  radicand p n = 0 ∨ powBits 16 (radicand p n) ((p - 1) / 2) = 1

private instance (p n : ℕ) : Decidable (passes p n) := by unfold passes; infer_instance

private theorem square_passes (p n : ℕ) (z : ℤ) (hp : p.Prime)
    (hodd : (p - 1) % 2 = 0) (hsize : (p - 1) / 2 < 2 ^ 16)
    (he : 8 * (three n).1 * (three n).1 - 7 = z * z) : passes p n := by
  let : Fact p.Prime := ⟨hp⟩
  have hr : radicand p n = (z : ZMod p) * (z : ZMod p) := by
    rw [radicand, residuePair_eq]
    simpa only [Int.cast_mul, Int.cast_sub, Int.cast_ofNat] using congrArg (fun a : ℤ => (a : ZMod p)) he
  unfold passes
  by_cases hz : (z : ZMod p) = 0
  · left; simp [hr, hz]
  · right
    rw [powBits_eq _ _ _ hsize, hr, ← pow_two, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hz

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem check120 : ∀ r : Fin 120,
    passes 61 r.val → passes 241 r.val → passes 1201 r.val → passes 37441 r.val →
    r.val % 12 = 0 ∨ r.val % 12 = 11 ∨ r.val % 60 = 2 ∨ r.val % 60 = 57 := by
  decide +kernel

private theorem pass_of_square (p n : ℕ) (z : ℤ) (hp : p.Prime)
    (hodd : (p - 1) % 2 = 0) (hsize : (p - 1) / 2 < 2 ^ 16)
    (hperiod : residuePair p 120 = residuePair p 0)
    (he : 8 * (three n).1 * (three n).1 - 7 = z * z) : passes p (n % 120) := by
  have h := square_passes p n z hp hodd hsize he
  unfold passes radicand at h ⊢
  rwa [← (Function.Periodic.map_mod_nat (periodic p hperiod) n).symm]

theorem index_residues (n : ℕ) (z : ℤ)
    (he : 8 * (three n).1 * (three n).1 - 7 = z * z) :
    n % 12 = 0 ∨ n % 12 = 11 ∨ n % 60 = 2 ∨ n % 60 = 57 := by
  have h := check120 ⟨n % 120, by omega⟩
    (pass_of_square 61 n z (by norm_num) (by decide) (by decide) (by decide +kernel) he)
    (pass_of_square 241 n z (by norm_num) (by decide) (by decide) (by decide +kernel) he)
    (pass_of_square 1201 n z (by norm_num) (by decide) (by decide) (by decide +kernel) he)
    (pass_of_square 37441 n z (by norm_num) (by decide) (by decide) (by decide +kernel) he)
  simpa only [show n % 120 % 12 = n % 12 by omega, show n % 120 % 60 = n % 60 by omega] using h

theorem not_isSquare_of_jacobi {S : ℤ} {U β : ℕ}
    (hU : U % 4 = 1) (hβ : Odd β) (hS : S ≡ -(β : ℤ) [ZMOD (U : ℤ)])
    (hJ : jacobiSym (U : ℤ) β = -1) : ¬ IsSquare S := by
  have hUodd : Odd U := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hU)
  have hJ' : jacobiSym S U = -1 := by
    rwa [jacobiSym.mod_left' hS, jacobiSym.neg _ hUodd, ZMod.χ₄_nat_one_mod_four hU, one_mul,
      ← jacobiSym.quadratic_reciprocity_one_mod_four hU hβ]
  rintro ⟨t, rfl⟩
  rw [jacobiSym.mul_left] at hJ'
  exact (by decide : ¬ (0 : ℤ) ≤ -1) (hJ' ▸ mul_self_nonneg (jacobiSym t U))

private def state (b : Nat) (a : Int) : Nat → Int
  | 0 => a % b
  | k + 1 => (2 * state b a k ^ 2 - 1) % b

private theorem state_reduces (b : Nat) (a : Int) (t : Nat)
    (hclose : state b a (2 + t) = state b a 2) (k : Nat) :
    state b a (k + 2) = state b a (k % t + 2) := by
  have hshift : Function.Periodic (fun j => state b a (j + 2)) t := by
    intro j
    induction j with
    | zero => simpa [Nat.add_comm] using hclose
    | succ j ih =>
      dsimp only at ih ⊢
      rw [show j + 1 + t + 2 = j + t + 2 + 1 by omega, show j + 1 + 2 = j + 2 + 1 by omega, state, ih]
      rfl
  exact (hshift.map_mod_nat k).symm

private theorem coeff_double (r : Nat) : U (2 * r) = 2 * U r ^ 2 - 1 := by
  rw [show 2 * r = r + r by omega, (coeff_add r r).1]
  have h := unit_norm r; grind

private theorem state_of_coeff (b g k : Nat) : U (g * 2 ^ k) % b = state b (U g) k := by
  induction k with
  | zero => simp [state]
  | succ k ih =>
    have he : g * 2 ^ (k + 1) = 2 * (g * 2 ^ k) := by rw [pow_succ]; ring
    rw [he, coeff_double, state, ← ih]
    exact ((((Int.mod_modEq (U (g * 2 ^ k)) b).symm.pow 2).mul_left 2).sub_right 1)

private theorem table87 (r : Fin 4) :
    jacobiSym (state 87 2 (r.val + 2)) 87 = -1 ∨
    jacobiSym (state 87 26 (r.val + 2)) 87 = -1 := by
  fin_cases r <;> norm_num [state]

set_option maxHeartbeats 2000000 in
private theorem table8727 (r : Fin 48) :
    jacobiSym (state 8727 2 (r.val + 2)) 8727 = -1 ∨
    jacobiSym (state 8727 26 (r.val + 2)) 8727 = -1 ∨
    jacobiSym (state 8727 362 (r.val + 2)) 8727 = -1 ∨
    jacobiSym (state 8727 189750626 (r.val + 2)) 8727 = -1 := by
  fin_cases r <;> norm_num [state]

private theorem lift_choice (b g t j : Nat) (v : Int) (hv : U g = v)
    (hclose : state b v (2 + t) = state b v 2)
    (h : jacobiSym (state b v (j % t + 2)) b = -1) :
    jacobiSym (U (g * 2 ^ (j + 2))) b = -1 := by
  rwa [jacobiSym.mod_left, state_of_coeff b g (j + 2), hv, state_reduces b v t hclose]

private theorem four_dvd_index (g k : ℕ) (hk : 2 ≤ k) : 4 ∣ g * 2 ^ k := by
  obtain ⟨t, rfl⟩ : ∃ t, k = t + 2 := ⟨k - 2, by omega⟩
  exact ⟨g * 2 ^ t, by rw [pow_add]; ring⟩

private theorem exclude_seed (len j β : ℕ) (A B y : ℤ)
    (hseed : (shift len A B).1 = y) (hsquare : IsSquare (24 * y ^ 2 - 15))
    (hβ : Odd β) (hvalue : (β : ℤ) = 72 * B ^ 2 + 15)
    (hlen : 0 < len) (hoddj : Odd j) (hdiv : (4 * j) ∣ len)
    (htable : ∀ k : ℕ, 2 ≤ k → ∃ g : ℕ, g ∣ j ∧ jacobiSym (U (g * 2 ^ k)) β = -1) :
    False := by
  obtain ⟨q₀, hq₀⟩ := hdiv
  obtain ⟨e, h₀, hh₀, hq₀'⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.pos_of_mul_pos_left (hq₀ ▸ hlen)).ne'
  obtain ⟨g, hg, hJ⟩ := htable (e + 2) (by omega)
  obtain ⟨q, hq⟩ := hg
  have hqodd : q % 2 = 1 := Nat.odd_iff.mp (hoddj.of_dvd_nat ⟨g, by rw [hq, mul_comm]⟩)
  have hodd : (q * h₀) % 2 = 1 := by rw [Nat.mul_mod, hqodd, Nat.odd_iff.mp hh₀]
  have hrlen : len = g * 2 ^ (e + 2) * (q * h₀) := by
    rw [hq₀, hq₀', hq, pow_add]; ring
  let r := g * 2 ^ (e + 2)
  have hfour := U_mod_four r (four_dvd_index g (e + 2) (by omega))
  have hcast : ((U r).toNat : ℤ) = U r := Int.toNat_of_nonneg (coeff_nonneg r).1.le
  have hhe : r * (2 * ((q * h₀) / 2) + 1) = len := by
    rw [hrlen, show 2 * ((q * h₀) / 2) + 1 = q * h₀ by omega]
  have hdivU : U r ∣ y * y + 3 * B * B := by
    have hs := odd_shift_dvd r ((q * h₀) / 2) A B
    rwa [hhe, hseed] at hs
  have hc : 24 * y ^ 2 - 15 ≡ -(β : ℤ) [ZMOD ((U r).toNat : ℤ)] := by
    rw [hcast, Int.modEq_iff_dvd]
    have h2 := dvd_mul_of_dvd_right hdivU (-24 : ℤ)
    rwa [show (-24 : ℤ) * (y * y + 3 * B * B) = -(β : ℤ) - (24 * y ^ 2 - 15) by rw [hvalue]; ring] at h2
  exact not_isSquare_of_jacobi hfour hβ hc (hcast.symm ▸ hJ) hsquare

private theorem table_small (k : ℕ) (hk : 2 ≤ k) :
    ∃ g : ℕ, g ∣ 3 ∧ jacobiSym (U (g * 2 ^ k)) 87 = -1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases table87 ⟨j % 4, Nat.mod_lt _ (by decide)⟩ with h | h
  · exact ⟨1, by decide, lift_choice 87 1 4 j 2 (by decide) (by decide) h⟩
  · exact ⟨3, by decide, lift_choice 87 3 4 j 26 (by decide) (by decide) h⟩

set_option maxRecDepth 10000 in
private theorem table_large (k : ℕ) (hk : 2 ≤ k) :
    ∃ g : ℕ, g ∣ 15 ∧ jacobiSym (U (g * 2 ^ k)) 8727 = -1 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  rcases table8727 ⟨j % 48, Nat.mod_lt _ (by decide)⟩ with h | h | h | h
  · exact ⟨1, by decide, lift_choice 8727 1 48 j 2 (by decide) (by decide) h⟩
  · exact ⟨3, by decide, lift_choice 8727 3 48 j 26 (by decide) (by decide) h⟩
  · exact ⟨5, by decide, lift_choice 8727 5 48 j 362 (by decide) (by decide) h⟩
  · exact ⟨15, by decide, lift_choice 8727 15 48 j 189750626 (by decide) (by decide) h⟩

theorem unique_extension (d x y z : ℤ) (hx : 0 < x) (hy : 0 < y)
    (hdx : d + 1 = x * x) (hdy : 3 * d + 1 = y * y) (hdz : 8 * d + 1 = z * z) :
    d = 0 ∨ d = 120 := by
  have he : y * y - 3 * x * x = -2 := by linarith
  obtain ⟨n, hn⟩ := three_complete x y hx hy he
  have ho : n = 0 ∨ n = 2 := by
    have h8 : 8 * (three n).1 * (three n).1 - 7 = z * z := by rw [hn]; linarith
    have hs := index_residues n z h8
    by_contra! h
    have hsq : IsSquare (24 * y ^ 2 - 15) := ⟨3 * z, by nlinarith⟩
    rcases hs with hs | hs | hs | hs
    · exact exclude_seed n 3 87 1 1 y (by rw [standard_seed, hn]) hsq (by decide)
        (by decide) (by omega) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr hs) table_small
    · exact exclude_seed (n + 1) 3 87 (-1) 1 y (by rw [minus_one_seed, hn]) hsq (by decide)
        (by decide) (by omega) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) table_small
    · exact exclude_seed (n - 2) 15 8727 19 11 y (by rw [plus_two_seed n (by omega), hn]) hsq
        (by decide) (by decide) (by omega) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) table_large
    · exact exclude_seed (n + 3) 15 8727 (-19) 11 y (by rw [minus_three_seed, hn]) hsq
        (by decide) (by decide) (by omega) (by decide) (Nat.dvd_iff_mod_eq_zero.mpr (by omega)) table_large
  rcases ho with rfl | rfl <;> simp [three] at hn <;> obtain ⟨hx1, _⟩ := hn <;> rw [← hx1] at hdx <;> omega

end OMA.Tuple138

theorem OMA.solution : type_of% @DiophantineTuple.hasUniqueExtension_of_1_3_8 := by
  refine ⟨by norm_num [DiophantineTuple.IsIntegralDiophantineTuple, DiophantineTuple.IsDiophantineTuple], ?_⟩
  intro d htuple hd
  have hmem : d ∈ ({1, 3, 8, d} : Finset ℕ) := by simp
  obtain ⟨x, hx⟩ := show IsSquare (d + 1) from by simpa using htuple.2 1 (by simp) d hmem (by omega)
  obtain ⟨y, hy⟩ := htuple.2 3 (by simp) d hmem (by omega)
  obtain ⟨z, hz⟩ := htuple.2 8 (by simp) d hmem (by omega)
  have hxp : 0 < (x : ℤ) := by have : x ≠ 0 := (fun h => by simp [h] at hx); omega
  have hyp : 0 < (y : ℤ) := by have : y ≠ 0 := (fun h => by subst h; omega); omega
  have hu := OMA.Tuple138.unique_extension d x y z hxp hyp
    (by exact_mod_cast hx) (by exact_mod_cast hy) (by exact_mod_cast hz)
  have hreg : DiophantineTuple.regularExtension 1 3 8 = 120 := by
    unfold DiophantineTuple.regularExtension; decide +kernel
  rw [hreg]; omega
