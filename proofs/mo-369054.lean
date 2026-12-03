import OMAStatements.S_mo_369054
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

namespace OMA.P_mo_369054

open OMA.S_mo_369054

/-- Explicit inverse of `C n`: `1` on the diagonal, `-1` on the superdiagonal, `0` elsewhere. -/
private def B (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  fun i j => if i = j then 1 else if i.val + 1 = j.val then -1 else 0

private lemma C_mul_B (n : ℕ) : C n * B n = 1 := by
  ext i j
  simp only [Matrix.mul_apply, C, B, Matrix.one_apply]
  -- Split sum at j and (if j > 0) j - 1!
  by_cases hj0 : j.val = 0
  · rw [Finset.sum_eq_single j]
    · simp [hj0]
      split_ifs with hij <;> simp_all [Fin.ext_iff]
      omega
    · intro k _ hkj
      have hne : k.val + 1 ≠ j.val := by omega
      simp [hkj, hne]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  · let jm : Fin n := ⟨j.val - 1, by omega⟩
    have hjm_ne : jm ≠ j := by intro h; have := congrArg Fin.val h; dsimp [jm] at this; omega
    have hpair : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({j, jm} : Finset (Fin n)) →
        (if i ≤ k then (1 : ℤ) else 0) * (if k = j then 1 else if k.val + 1 = j.val then -1 else 0) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hk1 : k.val + 1 ≠ j.val := by
        intro h; apply hk.2; exact Fin.ext (by dsimp [jm]; omega)
      simp [hk.1, hk1]
    rw [← Finset.sum_subset (Finset.subset_univ {j, jm}) hpair,
      Finset.sum_pair hjm_ne.symm]
    have hjm1 : jm.val + 1 = j.val := by dsimp [jm]; omega
    simp only [↓reduceIte, hjm_ne, hjm1]
    by_cases hij : i = j
    · subst hij
      have hni : ¬ i ≤ jm := by
        intro hle
        have : i.val ≤ jm.val := hle
        dsimp [jm] at this; omega
      simp [hni]
    · by_cases hlt : i.val < j.val
      · have hle1 : i ≤ j := Fin.le_def.mpr (by omega)
        have hle2 : i ≤ jm := Fin.le_def.mpr (by dsimp [jm]; omega)
        simp [hij, hle1, hle2]
      · have hni1 : ¬ i ≤ j := by intro h; have := Fin.le_def.mp h; omega
        have hni2 : ¬ i ≤ jm := by intro h; have := Fin.le_def.mp h; dsimp [jm] at this; omega
        simp [hij, hni1, hni2]

private lemma C_inv_eq_B (n : ℕ) : (C n)⁻¹ = B n := by
  have hmul : C n * B n = 1 := C_mul_B n
  have hdet : IsUnit (C n).det := by
    have h := congrArg Matrix.det hmul
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact isUnit_iff_exists_inv.mpr ⟨(B n).det, h⟩
  calc (C n)⁻¹ = (C n)⁻¹ * (C n * B n) := by rw [hmul, Matrix.mul_one]
    _ = ((C n)⁻¹ * C n) * B n := (Matrix.mul_assoc _ _ _).symm
    _ = 1 * B n := by rw [Matrix.nonsing_inv_mul _ hdet]
    _ = B n := Matrix.one_mul _

/-- Explicit entries of `M n`: shift on rows `< n - 1`, all `-1` on row `n - 1`. -/
private lemma M_apply (n : ℕ) (i j : Fin n) :
    M n i j = if i.val + 1 = n then -1 else if i.val + 1 = j.val then 1 else 0 := by
  unfold M
  rw [C_inv_eq_B]
  simp only [Matrix.neg_apply, Matrix.mul_apply, Matrix.transpose_apply, B, C]
  by_cases hlast : i.val + 1 = n
  · -- Only k = i contributes in B i k!
    rw [Finset.sum_eq_single i]
    · have hjle : j ≤ i := Fin.le_def.mpr (by omega)
      simp [hlast, hjle]
    · intro k _ hki
      have hne : i.val + 1 ≠ k.val := by omega
      simp [Ne.symm hki, hne]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  · let ip : Fin n := ⟨i.val + 1, by omega⟩
    have hip_ne : i ≠ ip := by intro h; have := congrArg Fin.val h; dsimp [ip] at this; omega
    have hpair : ∀ k ∈ (Finset.univ : Finset (Fin n)), k ∉ ({i, ip} : Finset (Fin n)) →
        (if i = k then (1 : ℤ) else if i.val + 1 = k.val then -1 else 0) *
          (if j ≤ k then 1 else 0) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      have hne1 : i ≠ k := Ne.symm hk.1
      have hne2 : i.val + 1 ≠ k.val := by
        intro h; apply hk.2; exact Fin.ext (by dsimp [ip]; omega)
      simp [hne1, hne2]
    rw [← Finset.sum_subset (Finset.subset_univ {i, ip}) hpair,
      Finset.sum_pair hip_ne]
    have hip_eq : i.val + 1 = ip.val := rfl
    by_cases hij : i.val + 1 = j.val
    · have hj1 : ¬ j ≤ i := by intro h; have := Fin.le_def.mp h; omega
      have hj2 : j ≤ ip := Fin.le_def.mpr (by dsimp [ip]; omega)
      rw [if_neg hlast, if_pos hij, if_pos rfl, if_neg hip_ne, if_pos hip_eq, if_neg hj1, if_pos hj2]
      ring
    · by_cases hlt : j.val ≤ i.val
      · have hj1 : j ≤ i := Fin.le_def.mpr hlt
        have hj2 : j ≤ ip := Fin.le_def.mpr (by dsimp [ip]; omega)
        rw [if_neg hlast, if_neg hij, if_pos rfl, if_neg hip_ne, if_pos hip_eq, if_pos hj1, if_pos hj2]
        ring
      · have hj1 : ¬ j ≤ i := by intro h; have := Fin.le_def.mp h; omega
        have hj2 : ¬ j ≤ ip := by intro h; have := Fin.le_def.mp h; dsimp [ip] at this; omega
        simp [hlast, hij, hj1, hj2]

/-- Define `u : Fin (n + 1) → Fin n → ℤ` cyclically permuted by `M n`:
`u r = e_r - e_{r-1}` for `0 ≤ r < n` (with `e_{-1} = 0`), and `u n = -e_{n-1}`.
Wait: check `M n` acting on `u`:
For `M n` with `(M n v)_i = v_{i+1}` (for `i < n-1`) and `(M n v)_{n-1} = -∑_j v_j`:
Let `w : Fin (n + 1) → Fin n → ℤ` be:
`w r i = 1` if `i.val = r.val`, else `0` (for `r < n`), and `w n i = -1` for all `i`!
Wait: CHECK `M n *ᵥ w r`!!
- `r = 0`: `(w 0) = e_0`:
  `(M w_0)_i = (w_0)_{i+1} = 0` for `i < n - 1`, and `(M w_0)_{n-1} = -1`!
  Wait: that's `-e_{n-1}`, NOT `w n`!
Instead check `M n` on `v_r` where `(v_r)_i = (if i.val = r then 1 else 0) - (if i.val + 1 = r then 1 else 0)`?
Let's check `(M v)_i = v_{i+1}` (`i < n-1`) and `(M v)_{n-1} = -∑ v_j`!
That means `M` is the companion matrix! On a vector `v = (v_0, ..., v_{n-1})`:
- `v_0 = (1, 0, ..., 0)` → `M v_0 = (0, ..., 0, -1)`
- `M (0, ..., 0, -1) = (0, ..., -1, 1)`
- `M (0, ..., -1, 1) = (0, ..., -1, 1, 0)`
...
- `M (-1, 1, 0, ..., 0) = (1, 0, ..., 0) = v_0`!!
YES!! Define the `n + 1` vectors `u (r : ZMod (n + 1)) : Fin n → ℤ` as:
- `u 0 = e_0`
- `u 1 = -e_{n-1}`
- `u k = e_{n - k + 1} - e_{n - k}` for `2 ≤ k ≤ n`!
Even simpler: index by `s : Fin (n + 1)`:
`u s i := (if i.val = s.val then 1 else 0) - (if i.val + 1 = s.val then 1 else 0)`!
CHECK THAT FORMULA!!
- `s = 0`: `u 0 = e_0`!
- `s = 1`: `u 1 = e_1 - e_0`!
- `s = n - 1`: `u (n - 1) = e_{n-1} - e_{n-2}`!
- `s = n`: `u n = -e_{n-1}`!
NOW COMPUTE `(M n *ᵥ u s)_i`!!
- For `i < n - 1`: `(M n *ᵥ u s)_i = u s (i + 1) = [i + 1 = s] - [i + 2 = s]`:
  - If `s > 0`: `[i = s - 1] - [i + 1 = s - 1] = u (s - 1) i`!
  - If `s = 0`: `0 - 0 = 0 = u n i` (since `i + 1 ≤ n - 1 < n`)!
- For `i = n - 1`: `(M n *ᵥ u s)_{n-1} = -∑_{j=0}^{n-1} u s j`:
  - Telescopes! `∑_{j=0}^{n-1} ([j = s] - [j + 1 = s]) = [0 = s] - [n = s]`!
  - Negate: `[n = s] - [0 = s]`!
  - If `s = 0`: `-1 = u n (n - 1)`!
  - If `s = n`: `+1 = u (n - 1) (n - 1)`!
  - If `0 < s < n`: `0 = u (s - 1) (n - 1)`!
IT MATCHES IN EVERY SINGLE CASE: `M n *ᵥ u s = u (if s = 0 then n else s - 1)`!! -/
private def uVec (n : ℕ) (s : ZMod (n + 1)) (i : Fin n) : ℤ :=
  (if (i.val : ZMod (n + 1)) = s then 1 else 0) -
  (if ((i.val + 1 : ℕ) : ZMod (n + 1)) = s then 1 else 0)

private lemma natCast_eq_iff_of_lt {n a b : ℕ} (ha : a < n + 1) (hb : b < n + 1) :
    ((a : ZMod (n + 1)) = (b : ZMod (n + 1))) ↔ a = b := by
  constructor
  · intro h
    have hmod : a % (n + 1) = b % (n + 1) := (ZMod.natCast_eq_natCast_iff a b (n + 1)).mp h
    rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hmod
    exact hmod
  · intro h; subst h; rfl

private lemma M_mulVec_uVec (n : ℕ) (hn : 1 ≤ n) (s : ZMod (n + 1)) :
    (M n).mulVec (uVec n s) = uVec n (s - 1) := by
  ext i
  simp only [Matrix.mulVec, dotProduct, M_apply]
  by_cases hlast : i.val + 1 = n
  · -- Last row: sum is -∑ j, uVec n s j!
    simp only [hlast, ↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib]
    -- Compute ∑ j : Fin n, uVec n s j by telescoping!
    have htel : ∀ m : ℕ,
        (∑ j ∈ Finset.range m, ((if (j : ZMod (n + 1)) = s then (1 : ℤ) else 0) -
          (if ((j + 1 : ℕ) : ZMod (n + 1)) = s then 1 else 0))) =
        (if (0 : ZMod (n + 1)) = s then (1 : ℤ) else 0) -
        (if (m : ZMod (n + 1)) = s then 1 else 0) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        ring
    have hsum : (∑ j : Fin n, uVec n s j) =
        (if (0 : ZMod (n + 1)) = s then (1 : ℤ) else 0) -
        (if (n : ZMod (n + 1)) = s then 1 else 0) := by
      dsimp only [uVec]
      rw [Fin.sum_univ_eq_sum_range (fun j => (if (j : ZMod (n + 1)) = s then (1 : ℤ) else 0) -
        (if ((j + 1 : ℕ) : ZMod (n + 1)) = s then 1 else 0))]
      exact htel n
    rw [hsum]
    dsimp only [uVec]
    have hi1 : ((i.val + 1 : ℕ) : ZMod (n + 1)) = (n : ZMod (n + 1)) :=
      congrArg (Nat.cast (R := ZMod (n + 1))) hlast
    have hi0 : (i.val : ZMod (n + 1)) = (n : ZMod (n + 1)) - 1 := by
      have : (i.val : ZMod (n + 1)) + 1 = (n : ZMod (n + 1)) := by
        calc (i.val : ZMod (n + 1)) + 1
            = (i.val : ZMod (n + 1)) + ((1 : ℕ) : ZMod (n + 1)) := by simp
          _ = ((i.val + 1 : ℕ) : ZMod (n + 1)) := (Nat.cast_add _ _).symm
          _ = (n : ZMod (n + 1)) := hi1
      exact eq_sub_of_add_eq this
    have hn1 : (n : ZMod (n + 1)) + 1 = 0 := by
      have : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := (ZMod.natCast_eq_zero_iff (n + 1) (n + 1)).mpr dvd_rfl
      simpa using this
    have hcond1 : ((i.val : ZMod (n + 1)) = s - 1) ↔ ((n : ZMod (n + 1)) = s) := by
      rw [hi0]; constructor <;> intro h <;> linear_combination h
    have hcond2 : (((i.val + 1 : ℕ) : ZMod (n + 1)) = s - 1) ↔ ((0 : ZMod (n + 1)) = s) := by
      rw [hi1]
      constructor
      · intro h; linear_combination h - hn1
      · intro h; linear_combination hn1 + h
    simp only [hcond1, hcond2]
    ring
  · -- Non-last row: only j = i + 1 contributes!
    let ip : Fin n := ⟨i.val + 1, by omega⟩
    rw [Finset.sum_eq_single ip]
    · rw [if_neg hlast, if_pos rfl, one_mul]
      dsimp only [uVec, ip]
      have h1 : (((i.val + 1 : ℕ) : ZMod (n + 1)) = s) ↔ ((i.val : ZMod (n + 1)) = s - 1) := by
        push_cast; constructor <;> intro h <;> linear_combination h
      have h2 : (((i.val + 1 + 1 : ℕ) : ZMod (n + 1)) = s) ↔ (((i.val + 1 : ℕ) : ZMod (n + 1)) = s - 1) := by
        push_cast; constructor <;> intro h <;> linear_combination h
      simp only [h1, h2]
    · intro j _ hjip
      have hne : i.val + 1 ≠ j.val := by
        intro h; apply hjip; exact Fin.ext (by dsimp [ip]; omega)
      simp [hlast, hne]
    · intro hip; exact absurd (Finset.mem_univ ip) hip

private lemma M_pow_mulVec_uVec (n : ℕ) (hn : 1 ≤ n) (k : ℕ) (s : ZMod (n + 1)) :
    (M n ^ k).mulVec (uVec n s) = uVec n (s - (k : ZMod (n + 1))) := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, M_mulVec_uVec n hn]
    congr 1
    push_cast
    ring

theorem solution :
    ∀ n : ℕ, 1 ≤ n → M n ^ (n + 1) = 1 ∧ ∀ k : ℕ, 1 ≤ k → k ≤ n → M n ^ k ≠ 1 := by
  intro n hn
  constructor
  · -- For every j : Fin n, e_j = ∑_{r ≤ j} uVec n r, so M^(n+1) *ᵥ e_j = e_j!
    have hej : ∀ j : Fin n, (M n ^ (n + 1)).mulVec (Pi.single j 1) = Pi.single j 1 := by
      intro j
      have hdecomp : (Pi.single j (1 : ℤ) : Fin n → ℤ) =
          ∑ r ∈ Finset.range (j.val + 1), uVec n (r : ZMod (n + 1)) := by
        ext i
        rw [Finset.sum_apply]
        have htel : ∀ m : ℕ, m ≤ n →
            (∑ r ∈ Finset.range m, uVec n (r : ZMod (n + 1)) i) =
              if i.val + 1 = m then 1 else 0 := by
          intro m hm
          induction m with
          | zero => simp
          | succ m ih =>
            rw [Finset.sum_range_succ, ih (by omega)]
            dsimp only [uVec]
            have h1 : ((i.val : ZMod (n + 1)) = (m : ZMod (n + 1))) ↔ i.val = m :=
              natCast_eq_iff_of_lt (by omega) (by omega)
            have h2 : (((i.val + 1 : ℕ) : ZMod (n + 1)) = (m : ZMod (n + 1))) ↔ i.val + 1 = m :=
              natCast_eq_iff_of_lt (by omega) (by omega)
            simp only [h1, h2]
            split_ifs <;> omega
        rw [htel (j.val + 1) (by omega)]
        rw [Pi.single_apply]
        have hiff : i = j ↔ i.val + 1 = j.val + 1 := by
          constructor
          · intro h; subst h; rfl
          · intro h; exact Fin.ext (by omega)
        simp only [hiff]
      rw [hdecomp, Matrix.mulVec_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [M_pow_mulVec_uVec n hn (n + 1)]
      have h0 : ((n + 1 : ℕ) : ZMod (n + 1)) = 0 := (ZMod.natCast_eq_zero_iff (n + 1) (n + 1)).mpr dvd_rfl
      rw [h0, sub_zero]
    ext i j
    have := congrFun (hej j) i
    simpa [Matrix.mulVec_single, Matrix.one_apply, Pi.single_apply] using this
  · intro k hk1 hkn hpow
    have h1 := M_pow_mulVec_uVec n hn k 0
    rw [hpow, Matrix.one_mulVec] at h1
    -- Compare coordinate 0: uVec n 0 0 = 1, while uVec n (-k) 0 = [0 = -k] - [1 = -k]!
    have h0 := congrFun h1 ⟨0, by omega⟩
    dsimp only [uVec] at h0
    have h10 : (1 : ZMod (n + 1)) ≠ 0 := by
      intro h
      have h' : ((1 : ℕ) : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by simpa using h
      have := (natCast_eq_iff_of_lt (n := n) (by omega : 1 < n + 1) (by omega : 0 < n + 1)).mp h'
      omega
    have h0mk : (0 : ZMod (n + 1)) ≠ -(k : ZMod (n + 1)) := by
      intro h
      have hk0 : (k : ZMod (n + 1)) = ((0 : ℕ) : ZMod (n + 1)) := by linear_combination h
      have := (natCast_eq_iff_of_lt (n := n) (by omega : k < n + 1) (by omega : 0 < n + 1)).mp hk0
      omega
    simp [h10, h0mk] at h0
    split_ifs at h0 <;> omega

end OMA.P_mo_369054

theorem OMA.solution : type_of% @OMA.S_mo_369054.main :=
  OMA.P_mo_369054.solution
