import OMAStatements.S_mo_126031
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Field.Rat

-- The crux is the cocycle identity.
-- ∀ (d i j m a : ℕ), 1 ≤ d → i < d → j < d → m < d →
--   evCocycle d i j a + evCocycle d ((i + j) % d) m a =
--     evCocycle d i ((j + m) % d) a + evCocycle d j m a.

open OMA.S_mo_126031

private theorem div_add_carry (d x y : ℕ) (hd : 0 < d) :
    (x + y) / d = x / d + y / d + (x % d + y % d) / d := by
  have h :
      d * (x / d + y / d) + (x % d + y % d) = x + y := by
    calc
      _ = (d * (x / d) + x % d) + (d * (y / d) + y % d) := by
        rw [Nat.mul_add]
        ac_rfl
      _ = _ := by rw [Nat.div_add_mod, Nat.div_add_mod]
  rw [← h, Nat.mul_add_div hd]

private theorem rem_add_indices (d i j a : ℕ) :
    evRem d ((i + j) % d) a = (evRem d i a + evRem d j a) % d := by
  unfold evRem
  calc
    ((i + j) % d * a) % d = ((i + j) * a) % d := by
      conv_lhs => rw [Nat.mul_mod, Nat.mod_mod]
      conv_rhs => rw [Nat.mul_mod]
    _ = _ := by rw [Nat.add_mul, Nat.add_mod]

private theorem carry_assoc (d i j m a : ℕ) (hd : 0 < d) :
    evCocycle d i j a + evCocycle d ((i + j) % d) m a =
      evCocycle d i ((j + m) % d) a + evCocycle d j m a := by
  unfold evCocycle
  rw [rem_add_indices d i j a, rem_add_indices d j m a]
  let x := evRem d i a
  let y := evRem d j a
  let z := evRem d m a
  change (x + y) / d + ((x + y) % d + z) / d =
    (x + (y + z) % d) / d + (y + z) / d
  have hx : x < d := Nat.mod_lt _ hd
  have hz : z < d := Nat.mod_lt _ hd
  have hl := div_add_carry d (x + y) z hd
  have hr := div_add_carry d x (y + z) hd
  rw [Nat.div_eq_of_lt hz, Nat.add_zero, Nat.mod_eq_of_lt hz] at hl
  rw [Nat.div_eq_of_lt hx, Nat.zero_add, Nat.mod_eq_of_lt hx] at hr
  calc
    _ = ((x + y) + z) / d := hl.symm
    _ = (x + (y + z)) / d := by rw [Nat.add_assoc]
    _ = _ := hr.trans (Nat.add_comm _ _)

private theorem carry_le_one (d x y : ℕ) (hd : 0 < d) (hx : x < d) (hy : y < d) :
    (x + y) / d ≤ 1 := by
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hd).mpr
  omega

private theorem floor_add (d i j a : ℕ) (hd : 0 < d) :
    evFloor d (i + j) a = evFloor d i a + evFloor d j a + evCocycle d i j a := by
  unfold evFloor evCocycle evRem
  rw [Nat.add_mul]
  exact div_add_carry d (i * a) (j * a) hd

private theorem sumNat_compare (f g : ℕ → ℕ) (m : ℕ)
    (h : ∀ t, t < m → f t ≤ g t) :
    sumNat f m ≤ sumNat g m ∧
      (sumNat f m = sumNat g m ↔ ∀ t, t < m → f t = g t) := by
  induction m with
  | zero => simp [sumNat]
  | succ m ih =>
    have hprefix : ∀ t, t < m → f t ≤ g t := fun t ht => h t (by omega)
    obtain ⟨hle, heq⟩ := ih hprefix
    have hlast := h m (Nat.lt_succ_self m)
    rw [sumNat, sumNat]
    refine ⟨Nat.add_le_add hle hlast, ?_⟩
    constructor
    · intro hsum t ht
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ ht) with ht' | rfl
      · exact heq.mp (by omega) t ht'
      · omega
    · intro hall
      have heqprefix := heq.mpr (fun t ht => hall t (by omega))
      rw [heqprefix, hall m (Nat.lt_succ_self m)]

theorem OMA.solution : type_of% @OMA.S_mo_126031.main := by
  refine ⟨?_, ?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro d i a hd _ hi
    have hiSum : i + (d - i) = d := by omega
    have hr : evRem d i a < d := Nat.mod_lt _ hd
    have hs : evRem d (d - i) a < d := Nat.mod_lt _ hd
    have hprod : i * a + (d - i) * a = d * a := by
      rw [← Nat.add_mul, hiSum]
    have hrmod : (evRem d i a + evRem d (d - i) a) % d = 0 := by
      unfold evRem
      rw [← Nat.add_mod, hprod, Nat.mul_mod_right]
    have hsum : evRem d i a + evRem d (d - i) a = 0 ∨
        evRem d i a + evRem d (d - i) a = d := by
      have hbound := carry_le_one d _ _ hd hr hs
      have hdec := Nat.div_add_mod (evRem d i a + evRem d (d - i) a) d
      rw [hrmod, Nat.add_zero] at hdec
      rcases Nat.eq_zero_or_pos ((evRem d i a + evRem d (d - i) a) / d) with h | h
      · left
        simpa [h] using hdec.symm
      · right
        have hone := Nat.le_antisymm hbound h
        simpa [hone] using hdec.symm
    have hfloor := floor_add d i (d - i) a hd
    rw [hiSum] at hfloor
    have hwhole : evFloor d d a = a := by
      unfold evFloor
      simpa using Nat.mul_add_div hd a 0
    rw [hwhole] at hfloor
    have hdiv := Nat.div_add_mod (i * a) d
    refine ⟨hr, hdiv, ?_, ?_, ?_⟩
    · unfold inPolarDiv
      by_cases h : evRem d i a = 0
      · have hs0 : evRem d (d - i) a = 0 := by omega
        simp [h, hs0]
      · have hs0 : evRem d (d - i) a ≠ 0 := by omega
        simp [h, hs0]
    · omega
    · suffices heq : inPolarDiv d i a = evCocycle d i (d - i) a by
        rw [heq]
        exact hfloor.symm
      unfold inPolarDiv evCocycle
      rcases hsum with h | h
      · have hr0 : evRem d i a = 0 := by omega
        rw [if_pos hr0, h, Nat.zero_div]
      · have hr0 : evRem d i a ≠ 0 := by omega
        rw [if_neg hr0, h, Nat.div_self hd]
  · intro d i j m a hd _ _ _
    refine ⟨?_, ?_, ?_, ?_, carry_assoc d i j m a hd⟩
    · exact carry_le_one d _ _ hd (Nat.mod_lt _ hd) (Nat.mod_lt _ hd)
    · intro _
      exact floor_add d i j a hd
    · intro hij
      have hprod : (i + j) * a = d * a + (i + j - d) * a := by
        rw [← Nat.add_mul, Nat.add_comm d, Nat.sub_add_cancel hij]
      have hwrap : evFloor d (i + j) a = a + evFloor d (i + j - d) a := by
        unfold evFloor
        rw [hprod, Nat.mul_add_div hd]
      rw [← hwrap]
      exact floor_add d i j a hd
    · unfold evCocycle
      rw [Nat.add_comm]
  · intro d i a hd
    have hdq : (0 : ℚ) < d := by exact_mod_cast hd
    have hr : evRem d i a < d := Nat.mod_lt _ hd
    have hrq : (evRem d i a : ℚ) < d := by exact_mod_cast hr
    have hr0 : (0 : ℚ) ≤ evRem d i a := Nat.cast_nonneg _
    unfold evResidue
    refine ⟨neg_lt_neg ((div_lt_one hdq).mpr hrq), neg_nonpos.mpr (div_nonneg hr0 hdq.le), ?_⟩
    rw [neg_eq_zero, div_eq_zero_iff, or_iff_left (ne_of_gt hdq), Nat.cast_eq_zero]
    exact Nat.dvd_iff_mod_eq_zero.symm
  · intro res f g df dg
    unfold logCovDeriv
    ring
  · intro r₁ r₂ g dg₁ dg₂ d₂g
    unfold logCovDeriv
    ring
  · intro m f g h
    exact (sumNat_compare f g m h).2
  · intro ζ
    have hodd : Odd (3 : ℕ) := ⟨1, rfl⟩
    simpa only [one_pow] using (hodd.pow_inj (a := ζ) (b := (1 : ℚ)))
