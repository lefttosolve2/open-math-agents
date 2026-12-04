import OMAReductions.R_oeis_a227864_R1_H2_R1_H2_R1

-- Step oeis-a227864.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a227864.R1.H2.R1.H2.R1
-- Credit: @absane

/-!
Write `X j + Y j √2 = (3 + 2√2) ^ (2 ^ j)`, `q = X j`, `p = 2 Y j + 1`.

* `j = 4`: `q = 886731088897 = 257 * 3450315521`.
* `j ≡ 8 (mod 11)`: `u ^ 23 ≡ 1 (mod 47)`, `2 ^ 11 ≡ 1 (mod 23)` and `47 ∣ p` at `j = 8`.
* `j ≡ 20 (mod 260)`: `u ^ 11660 ≡ 1 (mod 81619)`, `2 ^ 280 ≡ 2 ^ 20 (mod 11660)`, `81619 ∣ p` at `j = 20`.
* `j ≡ 4 (mod 83232)`, `j ≠ 4`: `m = p(4) = 1254027132097`, `u ^ 104502261008 ≡ 1 (mod m)` and
  `2 ^ 83236 ≡ 2 ^ 4 (mod 104502261008)`, so `m ∣ p(j)` while `p(j) > p(4) = m`.

Then `j < 24` with `j % 20 ∈ {0, 4, 8}` forces `j ∈ {4, 8, 20}`, all excluded. Powers of the unit
modulo `m` are evaluated by a fuelled binary exponentiation `fpow`, proved correct against
`Pell.Solution₁.x_mul` / `y_mul`.
-/

namespace OMA.A227864H1

/-- The unit `3 + 2√2`. -/
def u : Pell.Solution₁ 2 := .mk 3 2 (by decide)

theorem u_x : u.x = 3 := Pell.Solution₁.x_mk _ _ _
theorem u_y : u.y = 2 := Pell.Solution₁.y_mk _ _ _

/-- Multiplication of `a.1 + a.2 √2` and `b.1 + b.2 √2` modulo `m`. -/
def mulM (m : ℕ) (a b : ℕ × ℕ) : ℕ × ℕ :=
  ((a.1 * b.1 + 2 * (a.2 * b.2)) % m, (a.1 * b.2 + a.2 * b.1) % m)

/-- `u ^ n` modulo `m`, valid for `n < 2 ^ f`. -/
def fpow (m : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1 % m, 0)
  | f + 1, n =>
    if n = 0 then (1 % m, 0)
    else if n % 2 = 0 then mulM m (fpow m f (n / 2)) (fpow m f (n / 2))
    else mulM m (mulM m (fpow m f (n / 2)) (fpow m f (n / 2))) (3 % m, 2 % m)

theorem mulM_spec (m : ℕ) (a b : ℕ × ℕ) (s t : Pell.Solution₁ 2)
    (ha : (a.1 : ℤ) ≡ s.x [ZMOD m] ∧ (a.2 : ℤ) ≡ s.y [ZMOD m])
    (hb : (b.1 : ℤ) ≡ t.x [ZMOD m] ∧ (b.2 : ℤ) ≡ t.y [ZMOD m]) :
    ((mulM m a b).1 : ℤ) ≡ (s * t).x [ZMOD m] ∧ ((mulM m a b).2 : ℤ) ≡ (s * t).y [ZMOD m] := by
  rw [Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]
  simp only [mulM]
  push_cast
  constructor
  · exact (Int.mod_modEq _ _).trans ((ha.1.mul hb.1).add ((ha.2.mul hb.2).mul_left 2))
  · exact (Int.mod_modEq _ _).trans ((ha.1.mul hb.2).add (ha.2.mul hb.1))

theorem one_spec (m : ℕ) :
    (((1 % m : ℕ) : ℤ) ≡ (u ^ 0).x [ZMOD m]) ∧ (((0 : ℕ) : ℤ) ≡ (u ^ 0).y [ZMOD m]) := by
  simp only [pow_zero, Pell.Solution₁.x_one, Pell.Solution₁.y_one]
  push_cast
  exact ⟨Int.mod_modEq _ _, Int.ModEq.refl _⟩

theorem fpow_spec (m : ℕ) : ∀ f n, n < 2 ^ f →
    ((fpow m f n).1 : ℤ) ≡ (u ^ n).x [ZMOD m] ∧ ((fpow m f n).2 : ℤ) ≡ (u ^ n).y [ZMOD m]
  | 0, n, h => by
    have : n = 0 := by simpa using h
    subst this
    exact one_spec m
  | f + 1, n, h => by
    have hlt : n / 2 < 2 ^ f := by rw [pow_succ] at h; omega
    have ih := fpow_spec m f (n / 2) hlt
    have hsq := mulM_spec m _ _ _ _ ih ih
    rw [fpow]
    split_ifs with h0 h2
    · subst h0
      exact one_spec m
    · have e : u ^ n = u ^ (n / 2) * u ^ (n / 2) := by rw [← pow_add]; congr 1; omega
      rw [e]
      exact hsq
    · have e : u ^ n = u ^ (n / 2) * u ^ (n / 2) * u := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      rw [e]
      refine mulM_spec m _ _ _ _ hsq ?_
      push_cast
      rw [u_x, u_y]
      exact ⟨Int.mod_modEq _ _, Int.mod_modEq _ _⟩

theorem per (m N : ℕ) (h1 : (u ^ N).x ≡ 1 [ZMOD m]) (h0 : (u ^ N).y ≡ 0 [ZMOD m]) :
    ∀ k r : ℕ, (u ^ (r + N * k)).x ≡ (u ^ r).x [ZMOD m] ∧
      (u ^ (r + N * k)).y ≡ (u ^ r).y [ZMOD m]
  | 0, r => by
    simp only [mul_zero, add_zero]
    exact ⟨Int.ModEq.refl _, Int.ModEq.refl _⟩
  | k + 1, r => by
    obtain ⟨hx, hy⟩ := per m N h1 h0 k r
    rw [show r + N * (k + 1) = (r + N * k) + N by ring, pow_add, Pell.Solution₁.x_mul,
      Pell.Solution₁.y_mul]
    constructor
    · have := (hx.mul h1).add ((hy.mul h0).mul_left 2)
      simpa using this
    · have := (hx.mul h0).add (hy.mul h1)
      simpa using this

theorem pow2_mod (N j0 P : ℕ) (h : 2 ^ (j0 + P) % N = 2 ^ j0 % N) :
    ∀ k, 2 ^ (j0 + P * k) % N = 2 ^ j0 % N
  | 0 => by simp
  | k + 1 => by
    rw [show j0 + P * (k + 1) = (j0 + P * k) + P by ring, pow_add, Nat.mul_mod,
      pow2_mod N j0 P h k, ← Nat.mul_mod, ← pow_add, h]

/-- `X j + Y j √2 = u ^ (2 ^ j)`. -/
def X (j : ℕ) : ℤ := (u ^ (2 ^ j)).x
def Y (j : ℕ) : ℤ := (u ^ (2 ^ j)).y

theorem XY_succ (j : ℕ) :
    X (j + 1) = X j * X j + 2 * (Y j * Y j) ∧ Y (j + 1) = X j * Y j + Y j * X j := by
  have e : u ^ (2 ^ (j + 1)) = u ^ (2 ^ j) * u ^ (2 ^ j) := by rw [pow_succ, pow_mul, sq]
  constructor <;> simp only [X, Y, e, Pell.Solution₁.x_mul, Pell.Solution₁.y_mul]

theorem X0 : X 0 = 3 := by simp [X, u_x]
theorem Y0 : Y 0 = 2 := by simp [Y, u_y]

theorem pos : ∀ j, 0 < X j ∧ 0 < Y j
  | 0 => by rw [X0, Y0]; norm_num
  | j + 1 => by
    obtain ⟨hx, hy⟩ := pos j
    obtain ⟨ex, ey⟩ := XY_succ j
    rw [ex, ey]
    constructor <;> positivity

theorem Y_strictMono : StrictMono Y := strictMono_nat_of_lt_succ fun j => by
  obtain ⟨hx, hy⟩ := pos j
  rw [(XY_succ j).2]
  nlinarith

theorem values : X 4 = 886731088897 ∧ Y 3 = 470832 ∧ Y 4 = 627013566048 := by
  obtain ⟨a1, b1⟩ := XY_succ 0
  obtain ⟨a2, b2⟩ := XY_succ 1
  obtain ⟨a3, b3⟩ := XY_succ 2
  obtain ⟨a4, b4⟩ := XY_succ 3
  rw [X0, Y0] at a1 b1
  norm_num at a1 b1
  rw [a1, b1] at a2 b2
  norm_num at a2 b2
  rw [a2, b2] at a3 b3
  norm_num at a3 b3
  rw [a3, b3] at a4 b4
  norm_num at a4 b4
  exact ⟨a4, b3, b4⟩

theorem not_p (m N F j0 P j : ℕ) (hm : 2 ≤ m) (hN1 : fpow m F N = (1, 0)) (hNF : N < 2 ^ F)
    (hcyc : 2 ^ (j0 + P) % N = 2 ^ j0 % N) (he : 2 ^ j0 % N < 2 ^ F)
    (hz : (2 * (fpow m F (2 ^ j0 % N)).2 + 1) % m = 0) (hj : j % P = j0)
    (hbig : (m : ℤ) < 2 * Y j + 1) : ¬ (2 * (Y j).toNat + 1).Prime := by
  intro hp
  have hspecN := fpow_spec m F N hNF
  rw [hN1] at hspecN
  have h1 : (u ^ N).x ≡ 1 [ZMOD m] := by exact_mod_cast hspecN.1.symm
  have h0 : (u ^ N).y ≡ 0 [ZMOD m] := by exact_mod_cast hspecN.2.symm
  have hjj : j = j0 + P * (j / P) := by rw [← hj]; exact (Nat.mod_add_div j P).symm
  have hpm : 2 ^ j % N = 2 ^ j0 % N := by rw [hjj]; exact pow2_mod N j0 P hcyc _
  have hper := (per m N h1 h0 (2 ^ j / N) (2 ^ j % N)).2
  rw [Nat.mod_add_div] at hper
  have hspec := (fpow_spec m F (2 ^ j0 % N) he).2
  rw [← hpm] at hspec
  have hY : Y j ≡ ((fpow m F (2 ^ j0 % N)).2 : ℤ) [ZMOD m] := by
    have := hper.trans hspec.symm
    rw [hpm] at this
    exact this
  have hz' : (m : ℤ) ∣ 2 * ((fpow m F (2 ^ j0 % N)).2 : ℤ) + 1 := by
    have := Nat.dvd_of_mod_eq_zero hz
    exact_mod_cast this
  have hdz : (m : ℤ) ∣ 2 * Y j + 1 := by
    have h2 := ((hY.mul_left 2).add_right 1).dvd
    have e : 2 * Y j + 1 = (2 * ((fpow m F (2 ^ j0 % N)).2 : ℤ) + 1) -
        ((2 * ((fpow m F (2 ^ j0 % N)).2 : ℤ) + 1) - (2 * Y j + 1)) := by ring
    rw [e]
    exact dvd_sub hz' h2
  have hYnn : 0 ≤ Y j := (pos j).2.le
  have hcast : (((2 * (Y j).toNat + 1 : ℕ)) : ℤ) = 2 * Y j + 1 := by
    push_cast [Int.toNat_of_nonneg hYnn]; ring
  have hdn : m ∣ 2 * (Y j).toNat + 1 := by
    rw [← Int.natCast_dvd_natCast, hcast]; exact hdz
  rcases hp.eq_one_or_self_of_dvd m hdn with h | h
  · omega
  · have : ((m : ℕ) : ℤ) = 2 * Y j + 1 := by rw [h, hcast]
    omega

theorem Y_ge3 {j : ℕ} (hj : 3 ≤ j) : 470832 ≤ Y j := by
  rw [← values.2.1]; exact Y_strictMono.monotone hj

end OMA.A227864H1

open OMA.A227864H1 in
theorem OMA.solution : OMA.R_oeis_a227864_R1_H2_R1_H2_R1.H1 := by
  intro j hj hmod
  change (X j).toNat.Prime → (2 * (Y j).toNat + 1).Prime → _
  intro hq hp
  have c4 : j ≠ 4 := by
    rintro rfl
    rw [values.1] at hq
    change Nat.Prime 886731088897 at hq
    norm_num at hq
  have c11 : j % 11 ≠ 8 := fun h =>
    not_p 47 23 5 8 11 j (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) h (by have := Y_ge3 (j := j) (by omega); omega) hp
  have c260 : j % 260 ≠ 20 := fun h =>
    not_p 81619 11660 14 20 260 j (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) h (by have := Y_ge3 (j := j) (by omega); omega) hp
  have c83232 : j % 83232 ≠ 4 := fun h =>
    not_p 1254027132097 104502261008 37 4 83232 j (by norm_num) (by decide +kernel)
      (by norm_num) (by decide +kernel) (by norm_num) (by decide +kernel) h
      (by
        have h5 : Y 4 < Y j := Y_strictMono (by omega)
        rw [values.2.2] at h5
        omega) hp
  refine ⟨?_, c11, c83232, c260⟩
  omega
