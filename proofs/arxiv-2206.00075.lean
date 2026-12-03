import OMAStatements.S_arxiv_2206_00075
import Mathlib

open OMA.S_arxiv_2206_00075

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  set k : ℕ := M.gcd N
  have hk_pos_nat : 0 < k := Nat.pos_of_ne_zero fun h0 => by
    have : M = 0 := (Int.gcd_eq_zero_iff.mp h0).1
    omega
  have hk_pos : (0 : ℤ) < (k : ℤ) := Nat.cast_pos.mpr hk_pos_nat
  have hkM : (k : ℤ) ∣ M := Int.gcd_dvd_left M N
  have hkN : (k : ℤ) ∣ N := Int.gcd_dvd_right M N
  set m : ℤ := M / (k : ℤ)
  set n : ℤ := N / (k : ℤ)
  have hM_eq : M = (k : ℤ) * m := (Int.mul_ediv_cancel' hkM).symm
  have hN_eq : N = (k : ℤ) * n := (Int.mul_ediv_cancel' hkN).symm
  have hn_pos : 0 < n := by nlinarith
  have hcop_mn : Int.gcd m n = 1 := by
    have hmul : k * Int.gcd m n = M.gcd N := by
      rw [hM_eq, hN_eq, Int.gcd_mul_left]
      simp [Int.natAbs_natCast]
    have hmul' : k * Int.gcd m n = k * 1 := by simpa [k] using hmul
    exact Nat.eq_of_mul_eq_mul_left hk_pos_nat hmul'
  constructor
  · rintro ⟨i1, ⟨y1, hy1l, hy1r⟩, x1⟩ ⟨i2, ⟨y2, hy2l, hy2r⟩, x2⟩ heq
    simp only [content] at heq
    have hmod : ((i1.val : ℤ) - (i2.val : ℤ)) =
        (k : ℤ) * (n * (x1 - x2) - m * (y1 - y2)) := by
      linear_combination heq - (y1 - y2) * hM_eq + (x1 - x2) * hN_eq
    have hi1 : (i1.val : ℤ) < (k : ℤ) := Nat.cast_lt.mpr i1.isLt
    have hi2 : (i2.val : ℤ) < (k : ℤ) := Nat.cast_lt.mpr i2.isLt
    have hi_eq : (i1.val : ℤ) = (i2.val : ℤ) := by
      have hmul0 : n * (x1 - x2) - m * (y1 - y2) = 0 := by nlinarith
      rw [hmul0, mul_zero] at hmod; linarith
    have hi : i1 = i2 := Fin.ext (by omega)
    have hmn_eq : m * (y1 - y2) = n * (x1 - x2) := by
      have : (k : ℤ) * (n * (x1 - x2) - m * (y1 - y2)) = 0 := by linarith
      nlinarith
    have hndvd : n ∣ (y1 - y2) := by
      have hcop : IsCoprime m n := Int.isCoprime_iff_gcd_eq_one.mpr hcop_mn
      exact hcop.symm.dvd_of_dvd_mul_left ⟨x1 - x2, hmn_eq⟩
    rcases hndvd with ⟨t, ht⟩
    have ht0 : t = 0 := by nlinarith
    have hy : y1 = y2 := by nlinarith
    have hx : x1 = x2 := by nlinarith
    subst hi; subst hy; subst hx; rfl
  · intro z
    let i_nat : ℕ := (z % (k : ℤ)).toNat
    have hi_lt : i_nat < k := by
      have h1 := Int.emod_nonneg z hk_pos.ne'
      have h2 := Int.emod_lt_of_pos z hk_pos
      omega
    have hi_cast : (i_nat : ℤ) = z % (k : ℤ) := by
      have h1 := Int.emod_nonneg z hk_pos.ne'
      omega
    let q : ℤ := z / (k : ℤ)
    have hz_eq : (i_nat : ℤ) + (k : ℤ) * q = z := by
      rw [hi_cast]; exact Int.emod_add_mul_ediv z (k : ℤ)
    have hbez : m * Int.gcdA m n + n * Int.gcdB m n = 1 := by
      have := (Int.gcd_eq_gcd_ab m n).symm
      rw [hcop_mn] at this
      exact_mod_cast this
    let y0 : ℤ := q * Int.gcdA m n
    let x0 : ℤ := -(q * Int.gcdB m n)
    have hxy0 : m * y0 - n * x0 = q := by
      dsimp only [y0, x0]; linear_combination q * hbez
    let t : ℤ := (y0 - b) / n
    let y : ℤ := b + (y0 - b) % n
    let x : ℤ := x0 - m * t
    have hy_mem : y ∈ Set.Ico b (b + N / (M.gcd N : ℤ)) := by
      have h1 := Int.emod_nonneg (y0 - b) hn_pos.ne'
      have h2 := Int.emod_lt_of_pos (y0 - b) hn_pos
      exact ⟨by linarith, by linarith⟩
    refine ⟨(⟨i_nat, hi_lt⟩, ⟨y, hy_mem⟩, x), ?_⟩
    simp only [content]
    have hy_rel : y = y0 - n * t := by
      have := Int.emod_add_mul_ediv (y0 - b) n
      dsimp only [y, t]; linarith
    linear_combination hz_eq + (k : ℤ) * hxy0 + (k : ℤ) * m * hy_rel + y * hM_eq - x * hN_eq
