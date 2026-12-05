import OMAReductions.R_mo_37529_R1

/-- The distance to the nearest multiple of `2 * n`. -/
private def folded (n x : ℤ) : ℤ :=
  min (x % (2 * n)) (2 * n - x % (2 * n))

private lemma folded_bounds {n : ℤ} (hn : 0 < n) (x : ℤ) :
    0 ≤ folded n x ∧ folded n x ≤ n := by
  have hr₀ := Int.emod_nonneg x (by omega : 2 * n ≠ 0)
  have hr₁ := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  simp only [folded]
  omega

/-- Crossing a strip boundary costs at least the distance of either endpoint
from its nearest boundary. -/
private lemma distance_of_crossing {n x y : ℤ} (hn : 0 < n)
    (h : x / (2 * n) < y / (2 * n)) :
    folded n x ≤ y - x ∧ folded n y ≤ y - x := by
  have hx := Int.mul_ediv_add_emod x (2 * n)
  have hy := Int.mul_ediv_add_emod y (2 * n)
  have hr₀ := Int.emod_nonneg y (by omega : 2 * n ≠ 0)
  have hr₁ := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  have gap := mul_le_mul_of_nonneg_left
    (show (1 : ℤ) ≤ y / (2 * n) - x / (2 * n) by omega)
    (show 0 ≤ 2 * n by omega)
  rw [mul_sub, mul_one] at gap
  have cross : 2 * n - x % (2 * n) + y % (2 * n) ≤ y - x := by
    linarith only [hx, hy, gap]
  exact ⟨(min_le_right _ _).trans (by omega), (min_le_left _ _).trans (by omega)⟩

private lemma folded_contract {n : ℤ} (hn : 0 < n) (x y : ℤ) (hxy : x ≤ y) :
    (folded n x - folded n y).natAbs ≤ (x - y).natAbs := by
  have hx := Int.mul_ediv_add_emod x (2 * n)
  have hy := Int.mul_ediv_add_emod y (2 * n)
  have hq := Int.ediv_le_ediv (show 0 < 2 * n by omega) hxy
  rcases hq.eq_or_lt with hq | hq
  · rw [hq] at hx
    have hr : x % (2 * n) - y % (2 * n) = x - y := by linarith only [hx, hy]
    simp only [folded]
    omega
  · obtain ⟨ha, hb⟩ := distance_of_crossing hn hq
    have h₀ := (folded_bounds hn x).1
    have h₁ := (folded_bounds hn y).1
    omega

private lemma folded_shift {n : ℤ} (hn : 0 < n) (x : ℤ) :
    folded n (x + n) = n - folded n x := by
  let r := x % (2 * n)
  have hr₀ : 0 ≤ r := Int.emod_nonneg _ (by omega)
  have hr₁ : r < 2 * n := Int.emod_lt_of_pos _ (by omega)
  have hmod : (x + n) % (2 * n) = (r + n) % (2 * n) := by
    rw [Int.add_emod, Int.emod_eq_of_lt (show 0 ≤ n by omega) (show n < 2 * n by omega)]
  change min ((x + n) % (2 * n)) (2 * n - (x + n) % (2 * n)) = n - min r (2 * n - r)
  rw [hmod]
  by_cases h : r < n
  · rw [Int.emod_eq_of_lt (show 0 ≤ r + n by omega) (show r + n < 2 * n by omega)]
    omega
  · rw [show r + n = (r - n) + 2 * n by omega, Int.add_emod_right,
      Int.emod_eq_of_lt (show 0 ≤ r - n by omega) (show r - n < 2 * n by omega)]
    omega

private lemma same_strips {n d x y : ℤ} (hn : 0 < n)
    (hclose : (x - y).natAbs < d.toNat)
    (hx : d ≤ folded n x) (hy : d ≤ folded n y) :
    x / (2 * n) = y / (2 * n) := by
  rcases lt_trichotomy (x / (2 * n)) (y / (2 * n)) with hq | he | hq
  · have bound := (distance_of_crossing hn hq).1
    omega
  · exact he
  · have bound := (distance_of_crossing hn hq).1
    omega

theorem OMA.solution : OMA.R_mo_37529_R1.H2 := by
  intro lam N hlam hN
  have hn : (0 : ℤ) < N := by omega
  have hlo (x : ℤ) : 0 ≤ folded N x := (folded_bounds hn x).1
  have hhi (x : ℤ) : folded N x ≤ N := (folded_bounds hn x).2
  let f (x : ℤ) : Fin (N + 1) := ⟨(folded N x).toNat, by have := hhi x; omega⟩
  have hf (x : ℤ) : ((f x).val : ℤ) = folded N x := Int.toNat_of_nonneg (hlo x)
  refine ⟨f, ?_, ?_⟩
  · intro x y
    rw [hf, hf]
    rcases le_total x y with h | h
    · exact folded_contract hn x y h
    · have h := folded_contract hn y x h
      omega
  · intro x y hclose
    constructor
    · intro hx hy
      have hx' : (lam : ℤ) ≤ folded N x := by rw [← hf]; exact_mod_cast hx
      have hy' : (lam : ℤ) ≤ folded N y := by rw [← hf]; exact_mod_cast hy
      exact same_strips (d := (lam : ℤ)) hn (by simpa using hclose) hx' hy'
    · intro hx hy
      have hx' : (lam : ℤ) ≤ folded N (x + N) := by
        rw [folded_shift hn, ← hf]
        omega
      have hy' : (lam : ℤ) ≤ folded N (y + N) := by
        rw [folded_shift hn, ← hf]
        omega
      apply same_strips (d := (lam : ℤ)) hn ?_ hx' hy'
      have eq : (x + (N : ℤ)) - (y + (N : ℤ)) = x - y := by omega
      simpa only [eq, Int.toNat_natCast] using hclose
