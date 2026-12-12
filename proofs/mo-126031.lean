import OMAStatements.S_mo_126031
import Mathlib

namespace OMA.Sol126031
open OMA.S_mo_126031

theorem key (d x a : ℕ) (hd : 0 < d) (hx : x ≤ d * a) :
    (x % d = 0 → (d * a - x) % d = 0 ∧ (d * a - x) / d = a - x / d ∧ x / d ≤ a) ∧
    (x % d ≠ 0 → (d * a - x) % d = d - x % d ∧ (d * a - x) / d = a - x / d - 1 ∧ x / d < a) := by
  have hdm := Nat.mod_add_div x d
  have hlt := Nat.mod_lt x hd
  generalize x % d = r at *
  generalize x / d = q at *
  subst hdm
  have hqa : q ≤ a := by
    by_contra h
    have : d * (a + 1) ≤ d * q := Nat.mul_le_mul_left d (by omega)
    rw [mul_add] at this; omega
  constructor
  · intro hr; subst hr
    obtain ⟨t, rfl⟩ : ∃ t, a = q + t := ⟨a - q, by omega⟩
    have e : d * (q + t) - (0 + d * q) = 0 + d * t := by rw [mul_add]; omega
    rw [e, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left]
    refine ⟨by simp, by simp, by omega⟩
  · intro hr
    have hqa' : q < a := by
      by_contra h
      have : a = q := by omega
      subst this; omega
    obtain ⟨t, rfl⟩ : ∃ t, a = q + 1 + t := ⟨a - q - 1, by omega⟩
    have e : d * (q + 1 + t) - (r + d * q) = (d - r) + d * t := by
      rw [mul_add, mul_add, mul_one]; omega
    rw [e, Nat.add_mul_div_left _ _ hd, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (by omega : d - r < d), Nat.div_eq_of_lt (by omega : d - r < d)]
    omega

theorem adddiv (d x y : ℕ) (hd : 0 < d) : (x + y) / d = x / d + y / d + (x % d + y % d) / d := by
  have h1 := Nat.mod_add_div x d
  have h2 := Nat.mod_add_div y d
  have : x + y = (x % d + y % d) + d * (x / d + y / d) := by rw [mul_add]; omega
  rw [this, Nat.add_mul_div_left _ _ hd]; ring

theorem triple (d x y z : ℕ) (hd : 0 < d) :
    (x + y) / d + ((x + y) % d + z) / d = (x + (y + z) % d) / d + (y + z) / d := by
  have h1 := Nat.mod_add_div (x + y) d
  have h2 := Nat.mod_add_div (y + z) d
  have e1 : x + y + z = ((x + y) % d + z) + d * ((x + y) / d) := by omega
  have e2 : x + y + z = (x + (y + z) % d) + d * ((y + z) / d) := by omega
  have f1 := congrArg (· / d) e1
  have f2 := congrArg (· / d) e2
  simp only [Nat.add_mul_div_left _ _ hd] at f1 f2
  omega

theorem part1 (d i a : ℕ) (hd : 1 ≤ d) (hi1 : 1 ≤ i) (hid : i < d) :
    evRem d i a < d ∧
      d * evFloor d i a + evRem d i a = i * a ∧
      inPolarDiv d (d - i) a = inPolarDiv d i a ∧
      (evRem d i a ≠ 0 → evRem d i a + evRem d (d - i) a = d) ∧
      evFloor d i a + evFloor d (d - i) a + inPolarDiv d i a = a := by
  unfold inPolarDiv evRem evFloor
  have hx : i * a ≤ d * a := Nat.mul_le_mul_right a hid.le
  have hm : (d - i) * a = d * a - i * a := Nat.sub_mul d i a
  rw [hm]
  have K := key d (i * a) a (by omega) hx
  refine ⟨Nat.mod_lt _ (by omega), Nat.div_add_mod _ _, ?_, ?_, ?_⟩
  · by_cases h : i * a % d = 0
    · simp [h, (K.1 h).1]
    · have := (K.2 h).1
      have hl := Nat.mod_lt (i * a) (show 0 < d by omega)
      rw [if_neg h, this, if_neg (by omega)]
  · intro h; rw [(K.2 h).1]; have := Nat.mod_lt (i * a) (show 0 < d by omega); omega
  · by_cases h : i * a % d = 0
    · rw [(K.1 h).2.1, if_pos h]; have := (K.1 h).2.2; omega
    · rw [(K.2 h).2.1, if_neg h]; have := (K.2 h).2.2; omega

theorem carry_le (d x y : ℕ) (hd : 0 < d) : (x % d + y % d) / d ≤ 1 := by
  have := Nat.mod_lt x hd; have := Nat.mod_lt y hd
  have : (x % d + y % d) / d < 2 := by
    rw [Nat.div_lt_iff_lt_mul hd]; omega
  omega

end OMA.Sol126031

/-- Write `i·a = d·q + r`; all identities are division-with-remainder bookkeeping
(the carry is `(r_i + r_j) / d ≤ 1`, and both sides of the cocycle identity equal
`(r_i + r_j + r_m) / d`); the ℚ parts are `ring`/`nlinarith`. -/
theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  open OMA.S_mo_126031 OMA.Sol126031 in
  refine ⟨fun d i a hd hi hid => part1 d i a hd hi hid, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d i j m a hd hi hj hm
    have hd0 : 0 < d := by omega
    unfold evCocycle evFloor evRem
    refine ⟨carry_le d _ _ hd0, ?_, ?_, by rw [add_comm], ?_⟩
    · intro _; rw [add_mul]; exact adddiv d _ _ hd0
    · intro h
      have e : (i + j - d) * a = (i * a + j * a) - d * a := by
        rw [Nat.sub_mul, add_mul, mul_comm d a]
      have hle : d * a ≤ i * a + j * a := by rw [← add_mul]; exact Nat.mul_le_mul_right a h
      rw [e, Nat.sub_mul_div, ← adddiv d _ _ hd0]
      have : a ≤ (i * a + j * a) / d := by
        rw [Nat.le_div_iff_mul_le hd0]; rw [mul_comm]; exact hle
      omega
    · rw [Nat.mod_mul_mod, Nat.mod_mul_mod, add_mul, add_mul, Nat.add_mod (i * a),
        Nat.add_mod (j * a)]
      exact triple d _ _ _ hd0
  · intro d i a hd
    have hd0 : (0 : ℚ) < d := by exact_mod_cast hd
    have hl : evRem d i a < d := Nat.mod_lt _ (by omega)
    have hl' : (evRem d i a : ℚ) < d := by exact_mod_cast hl
    have hnn : (0 : ℚ) ≤ evRem d i a := by positivity
    unfold evResidue
    refine ⟨?_, ?_, ?_⟩
    · have : (evRem d i a : ℚ) / d < 1 := by rw [div_lt_one hd0]; exact hl'
      linarith
    · have : 0 ≤ (evRem d i a : ℚ) / d := by positivity
      linarith
    · rw [neg_eq_zero, div_eq_zero_iff, Nat.dvd_iff_mod_eq_zero]
      have : (d : ℚ) ≠ 0 := hd0.ne'
      simp only [this, or_false, Nat.cast_eq_zero, evRem]
  · intro res f g df dg; simp only [logCovDeriv]; ring
  · intro r₁ r₂ g dg₁ dg₂ d₂g; simp only [logCovDeriv]; ring
  · intro m e1 e2 hle
    induction m with
    | zero => simp [sumNat]
    | succ m ih =>
      have ih' := ih (fun t ht => hle t (by omega))
      have hs1 : sumNat e1 m ≤ sumNat e2 m := by
        clear ih ih'
        induction m with
        | zero => simp [sumNat]
        | succ k ihk =>
          simp only [sumNat]
          have := hle k (by omega)
          have := ihk (fun t ht => hle t (by omega))
          omega
      simp only [sumNat]
      constructor
      · intro h
        have hm := hle m (by omega)
        have h1 : sumNat e1 m = sumNat e2 m := by omega
        have h2 : e1 m = e2 m := by omega
        intro t ht
        rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht | ht
        · exact ih'.mp h1 t ht
        · subst ht; exact h2
      · intro h
        rw [ih'.mpr (fun t ht => h t (by omega)), h m (by omega)]
  · intro ζ
    constructor
    · intro h
      have : (ζ - 1) * (ζ ^ 2 + ζ + 1) = 0 := by ring_nf; linarith
      rcases mul_eq_zero.mp this with h1 | h1
      · linarith
      · nlinarith [sq_nonneg (ζ + 1 / 2)]
    · intro h; subst h; norm_num
