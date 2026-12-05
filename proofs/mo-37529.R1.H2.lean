import OMAReductions.R_mo_37529_R1

-- Step mo-37529.R1.H2: hypothesis H2 of reduction mo-37529.R1
-- Credit: @ryanchard
-- H2: a 1-Lipschitz triangle wave of period 2N with values in [0, N] whose high and
-- low regions sit inside the strips [2Nk, 2N(k+1)) and [2Nk - N, 2Nk + N) respectively.

namespace OMAAux37529

/-- Triangle wave of period `2n`: distance to the nearest multiple of `2n`. -/
def tri (n x : ℤ) : ℤ := min (x % (2 * n)) (2 * n - x % (2 * n))

lemma tri_nonneg (n x : ℤ) (hn : 0 < n) : 0 ≤ tri n x := by
  have h1 := Int.emod_nonneg x (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  unfold tri
  exact le_min h1 (by linarith)

lemma tri_le_n (n x : ℤ) (_hn : 0 < n) : tri n x ≤ n := by
  unfold tri
  rcases le_total (x % (2 * n)) n with h | h
  · exact le_trans (min_le_left _ _) h
  · exact le_trans (min_le_right _ _) (by linarith)

lemma tri_le (n x m : ℤ) (hn : 0 < n) : tri n x ≤ |x - 2 * n * m| := by
  have h1 := Int.emod_nonneg x (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  have h3 := Int.mul_ediv_add_emod x (2 * n)
  unfold tri
  set q := x / (2 * n)
  set r := x % (2 * n)
  rcases le_or_gt m q with h | h
  · have : 0 ≤ 2 * n * (q - m) := mul_nonneg (by omega) (by omega)
    have hx : x - 2 * n * m = 2 * n * (q - m) + r := by linarith
    rw [hx, abs_of_nonneg (by linarith)]
    exact le_trans (min_le_left _ _) (by linarith)
  · have : 2 * n * (q - m) ≤ 2 * n * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    have hx : x - 2 * n * m = 2 * n * (q - m) + r := by linarith
    rw [hx, abs_of_neg (by linarith)]
    exact le_trans (min_le_right _ _) (by linarith)

lemma tri_eq (n x : ℤ) (hn : 0 < n) : ∃ m, |x - 2 * n * m| = tri n x := by
  have h1 := Int.emod_nonneg x (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  have h3 := Int.mul_ediv_add_emod x (2 * n)
  unfold tri
  set q := x / (2 * n)
  set r := x % (2 * n)
  rcases le_total r (2 * n - r) with h | h
  · refine ⟨q, ?_⟩
    rw [min_eq_left h, show x - 2 * n * q = r by linarith, abs_of_nonneg h1]
  · refine ⟨q + 1, ?_⟩
    rw [min_eq_right h, show x - 2 * n * (q + 1) = r - 2 * n by linarith,
      abs_of_neg (by linarith)]
    ring

lemma tri_lip (n x y : ℤ) (hn : 0 < n) : |tri n x - tri n y| ≤ |x - y| := by
  obtain ⟨my, hy⟩ := tri_eq n y hn
  obtain ⟨mx, hx⟩ := tri_eq n x hn
  have a := tri_le n x my hn
  have b := tri_le n y mx hn
  have c : |x - 2 * n * my| ≤ |x - y| + |y - 2 * n * my| := by
    have := abs_add_le (x - y) (y - 2 * n * my)
    rwa [show x - y + (y - 2 * n * my) = x - 2 * n * my by ring] at this
  have d : |y - 2 * n * mx| ≤ |y - x| + |x - 2 * n * mx| := by
    have := abs_add_le (y - x) (x - 2 * n * mx)
    rwa [show y - x + (x - 2 * n * mx) = y - 2 * n * mx by ring] at this
  rw [abs_sub_comm y x] at d
  rw [abs_le]
  constructor <;> linarith

lemma tri_shift (n x : ℤ) (hn : 0 < n) : |(x + n) % (2 * n) - n| ≤ tri n x := by
  have h1 := Int.emod_nonneg (x + n) (by omega : 2 * n ≠ 0)
  have h2 := Int.emod_lt_of_pos (x + n) (by omega : 0 < 2 * n)
  have h3 := Int.mul_ediv_add_emod (x + n) (2 * n)
  obtain ⟨m, hm⟩ := tri_eq n x hn
  rw [← hm]
  set t := (x + n) / (2 * n)
  set s := (x + n) % (2 * n)
  have hx : x - 2 * n * m = 2 * n * (t - m) + (s - n) := by linarith
  rw [hx]
  have hsn : |s - n| ≤ n := abs_le.mpr ⟨by linarith, by linarith⟩
  rcases lt_trichotomy (t - m) 0 with h | h | h
  · have : 2 * n * (t - m) ≤ 2 * n * (-1) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    refine le_trans hsn ?_
    rw [abs_of_neg (by linarith)]
    linarith
  · rw [h]; simp
  · have : 2 * n * 1 ≤ 2 * n * (t - m) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    refine le_trans hsn ?_
    rw [abs_of_nonneg (by linarith)]
    linarith

lemma same_block (n u v lam : ℤ) (hn : 0 < n) (hl : 0 < lam)
    (hu1 : lam ≤ u % (2 * n)) (hu2 : u % (2 * n) ≤ 2 * n - lam)
    (hv1 : lam ≤ v % (2 * n)) (hv2 : v % (2 * n) ≤ 2 * n - lam)
    (huv : |u - v| < lam) : u / (2 * n) = v / (2 * n) := by
  have hu := Int.mul_ediv_add_emod u (2 * n)
  have hv := Int.mul_ediv_add_emod v (2 * n)
  set a := u / (2 * n)
  set b := v / (2 * n)
  rw [abs_lt] at huv
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · have : 2 * n * 1 ≤ 2 * n * (b - a) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith
  · have : 2 * n * 1 ≤ 2 * n * (a - b) := mul_le_mul_of_nonneg_left (by omega) (by omega)
    nlinarith


end OMAAux37529

open OMAAux37529

theorem OMA.solution : OMA.R_mo_37529_R1.H2 := by
  intro lam N hlam hN
  have hn : (0 : ℤ) < N := by omega
  have hval : ∀ x, ((tri N x).toNat : ℤ) = tri N x := fun x => Int.toNat_of_nonneg (tri_nonneg _ _ hn)
  have hlt : ∀ x, (tri N x).toNat < N + 1 := by
    intro x
    have := tri_le_n N x hn
    have := hval x
    omega
  refine ⟨fun x => ⟨(tri N x).toNat, hlt x⟩, ?_, ?_⟩
  · intro x y
    simp only
    rw [← Int.ofNat_le, Int.natCast_natAbs, Int.natCast_natAbs, hval, hval]
    exact tri_lip N x y hn
  · intro x y hxy
    simp only
    have hxy' : |x - y| < (lam : ℤ) := by
      rw [← Int.natCast_natAbs]; exact_mod_cast hxy
    have hvx := hval x
    have hvy := hval y
    constructor
    · intro hx hy
      have ex : (lam : ℤ) ≤ tri N x := by omega
      have ey : (lam : ℤ) ≤ tri N y := by omega
      unfold tri at ex ey
      rw [le_min_iff] at ex ey
      exact same_block N x y lam hn (by omega) ex.1 (by linarith [ex.2]) ey.1
        (by linarith [ey.2]) hxy'
    · intro hx hy
      have ex : tri N x ≤ (N : ℤ) - lam := by omega
      have ey : tri N y ≤ (N : ℤ) - lam := by omega
      have sx := tri_shift N x hn
      have sy := tri_shift N y hn
      rw [abs_le] at sx sy
      apply same_block N (x + N) (y + N) lam hn (by omega) (by linarith) (by linarith)
        (by linarith) (by linarith)
      rw [show x + (N : ℤ) - (y + N) = x - y by ring]
      exact hxy'
