import OMAReductions.R_oeis_a074636_R1

namespace OMA.A074636Cert
open OMA.S_oeis_a074636

def stepZ (K : ℕ) : ℤ → ℤ
  | Int.ofNat m => Int.subNatNat m (K / m)
  | Int.negSucc n => Int.subNatNat ((K - 1) / (n + 1)) n

def iterZ : ℕ → ℕ → ℤ → ℕ × ℤ
  | 0, K, x => (K, x)
  | f + 1, K, x => iterZ f (K + 1) (stepZ K x)

def Good (K : ℕ) (x : ℤ) : Prop :=
  ∀ n : ℕ, b n K = x → ∃ k : ℕ, 1 ≤ k ∧ b n k = 0

theorem stepZ_eq (K : ℕ) (hK : 1 ≤ K) (x : ℤ) :
    stepZ K x = x - Int.fdiv (K : ℤ) x := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  cases x with
  | ofNat m =>
    simp only [stepZ, Int.subNatNat_eq_coe]
    cases m with
    | zero => simp [Int.fdiv]
    | succ m =>
      have : Int.fdiv ((k + 1 : ℕ) : ℤ) (Int.ofNat (m + 1)) = (((k + 1) / (m + 1) : ℕ) : ℤ) := rfl
      rw [this]; simp
  | negSucc n =>
    simp only [stepZ, Int.subNatNat_eq_coe]
    have : Int.fdiv ((k + 1 : ℕ) : ℤ) (Int.negSucc n) = Int.negSucc (k / (n + 1)) := rfl
    rw [this, Int.negSucc_eq, Int.negSucc_eq]
    simp only [Nat.add_sub_cancel]
    push_cast
    ring

theorem b_succ (n K : ℕ) (hK : 1 ≤ K) : b n (K + 1) = stepZ K (b n K) := by
  rw [stepZ_eq K hK]
  obtain ⟨k, rfl⟩ : ∃ k, K = k + 1 := ⟨K - 1, by omega⟩
  simp [b]

theorem good_zero (K : ℕ) (hK : 1 ≤ K) : Good K 0 := fun _ h => ⟨K, hK, h⟩

theorem good_of_iter (f K : ℕ) (x : ℤ) (hK : 1 ≤ K) (h : Good (iterZ f K x).1 (iterZ f K x).2) :
    Good K x := by
  induction f generalizing K x with
  | zero => exact h
  | succ f ih =>
    have h' := ih (K + 1) (stepZ K x) (by omega) h
    intro n hn
    exact h' n (by rw [b_succ n K hK, hn])

theorem jumpPos (J : ℕ) : ∀ (K m c : ℕ), c * J < m → c * m ≤ K →
    K + J < (c + 1) * (m - c * J) →
    iterZ J K (Int.ofNat m) = (K + J, Int.ofNat (m - c * J)) := by
  induction J with
  | zero => intro K m c _ _ _; simp [iterZ]
  | succ J ih =>
    intro K m c h1 h2 h3
    have hcm : c * J + c < m := by rw [Nat.mul_succ] at h1; exact h1
    have hle : m - c * (J + 1) ≤ m := Nat.sub_le _ _
    have hK : K < (c + 1) * m := by
      have := Nat.mul_le_mul_left (c + 1) hle
      omega
    have hdiv : K / m = c := Nat.div_eq_of_lt_le h2 hK
    have hstep : stepZ K (Int.ofNat m) = Int.ofNat (m - c) := by
      simp only [stepZ, hdiv]
      rw [Int.subNatNat_of_le (by omega)]
      rfl
    simp only [iterZ, hstep]
    have e1 : m - c - c * J = m - c * (J + 1) := by rw [Nat.mul_succ]; omega
    have := ih (K + 1) (m - c) c (by omega)
      (by have := Nat.mul_le_mul_left c (Nat.sub_le m c); omega)
      (by rw [e1]; omega)
    rw [this, e1]
    congr 1
    omega

theorem jumpNeg (J : ℕ) : ∀ (K n d : ℕ), 1 ≤ K → (d + 1) * (J + 1) ≤ n → d * (n + 1) ≤ K - 1 →
    K - 1 + J < (d + 1) * (n - (d + 1) * J + 1) →
    iterZ (J + 1) K (Int.negSucc n) = (K + (J + 1), Int.negSucc (n - (d + 1) * (J + 1))) := by
  induction J with
  | zero =>
    intro K n d hK h1 h2 h3
    simp only [Nat.mul_zero, Nat.sub_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one] at h1 h3 ⊢
    have hdiv : (K - 1) / (n + 1) = d := Nat.div_eq_of_lt_le h2 h3
    simp only [iterZ, stepZ, hdiv]
    rw [Int.subNatNat_of_lt (by omega)]
    simp only [Nat.pred_eq_sub_one]
    congr 2
  | succ J ih =>
    intro K n d hK h1 h2 h3
    have hle : n - (d + 1) * (J + 1) ≤ n := Nat.sub_le _ _
    have hK : K - 1 < (d + 1) * (n + 1) := by
      have := Nat.mul_le_mul_left (d + 1) (Nat.add_le_add_right hle 1)
      omega
    have hdiv : (K - 1) / (n + 1) = d := Nat.div_eq_of_lt_le h2 hK
    have hn : d + 1 ≤ n := by
      have : (d + 1) * 1 ≤ (d + 1) * (J + 1 + 1) := Nat.mul_le_mul_left _ (by omega)
      omega
    have hstep : stepZ K (Int.negSucc n) = Int.negSucc (n - (d + 1)) := by
      simp only [stepZ, hdiv]
      rw [Int.subNatNat_of_lt (by omega)]
      simp only [Nat.pred_eq_sub_one]
      congr 1
    rw [iterZ, hstep]
    have e1 : n - (d + 1) - (d + 1) * J = n - (d + 1) * (J + 1) := by
      rw [Nat.mul_succ]; omega
    have e2 : n - (d + 1) - (d + 1) * (J + 1) = n - (d + 1) * (J + 1 + 1) := by
      rw [Nat.mul_succ (d + 1) (J + 1)]; omega
    have := ih (K + 1) (n - (d + 1)) d (by omega)
      (by rw [Nat.mul_succ (d + 1) (J + 1)] at h1; omega)
      (by
        have := Nat.mul_le_mul_left d (Nat.add_le_add_right (Nat.sub_le n (d + 1)) 1)
        omega)
      (by rw [e1]; omega)
    rw [this, e2]
    congr 1
    omega

def jposLen (K m c : ℕ) : ℕ := min (((c + 1) * m - K - 1) / (1 + c * (c + 1))) ((m - 1) / max c 1)

def jnegLen (K n e : ℕ) : ℕ := min ((e * (n + 1) + e * e + 1 - K) / (1 + e * e)) (n / e)

def run : ℕ → ℕ → ℤ → Bool
  | 0, _, _ => false
  | _ + 1, _, Int.ofNat 0 => true
  | f + 1, K, Int.ofNat (m + 1) =>
    if _h : 0 < jposLen K (m + 1) (K / (m + 1)) ∧
        K / (m + 1) * jposLen K (m + 1) (K / (m + 1)) < m + 1 ∧ K / (m + 1) * (m + 1) ≤ K ∧
        K + jposLen K (m + 1) (K / (m + 1)) <
          (K / (m + 1) + 1) * (m + 1 - K / (m + 1) * jposLen K (m + 1) (K / (m + 1))) then
      run f (K + jposLen K (m + 1) (K / (m + 1)))
        (Int.ofNat (m + 1 - K / (m + 1) * jposLen K (m + 1) (K / (m + 1))))
    else run f (K + 1) (stepZ K (Int.ofNat (m + 1)))
  | f + 1, K, Int.negSucc n =>
    if _h : 1 ≤ K ∧ 0 < jnegLen K n ((K - 1) / (n + 1) + 1) ∧
        ((K - 1) / (n + 1) + 1) * jnegLen K n ((K - 1) / (n + 1) + 1) ≤ n ∧
        (K - 1) / (n + 1) * (n + 1) ≤ K - 1 ∧
        K - 1 + (jnegLen K n ((K - 1) / (n + 1) + 1) - 1) <
          ((K - 1) / (n + 1) + 1) * (n - ((K - 1) / (n + 1) + 1) *
            (jnegLen K n ((K - 1) / (n + 1) + 1) - 1) + 1) then
      run f (K + jnegLen K n ((K - 1) / (n + 1) + 1))
        (Int.negSucc (n - ((K - 1) / (n + 1) + 1) * jnegLen K n ((K - 1) / (n + 1) + 1)))
    else run f (K + 1) (stepZ K (Int.negSucc n))

theorem run_sound (f : ℕ) : ∀ (K : ℕ) (x : ℤ), 1 ≤ K → run f K x = true → Good K x := by
  induction f with
  | zero => intro K x _ h; simp [run] at h
  | succ f ih =>
    intro K x hK h
    match x with
    | Int.ofNat 0 => exact good_zero K hK
    | Int.ofNat (m + 1) =>
      simp only [run] at h
      split_ifs at h with hc
      · obtain ⟨h0, h1, h2, h3⟩ := hc
        have hj := jumpPos (jposLen K (m + 1) (K / (m + 1))) K (m + 1) (K / (m + 1)) h1 h2 h3
        apply good_of_iter (jposLen K (m + 1) (K / (m + 1))) K _ hK
        rw [hj]
        exact ih _ _ (by omega) h
      · apply good_of_iter 1 K _ hK
        exact ih (K + 1) _ (by omega) h
    | Int.negSucc n =>
      simp only [run] at h
      split_ifs at h with hc
      · obtain ⟨hK1, h0, h1, h2, h3⟩ := hc
        obtain ⟨J, hJ⟩ : ∃ J, jnegLen K n ((K - 1) / (n + 1) + 1) = J + 1 :=
          ⟨jnegLen K n ((K - 1) / (n + 1) + 1) - 1, by omega⟩
        rw [hJ] at h1 h3 h
        simp only [Nat.add_sub_cancel] at h3
        have hj := jumpNeg J K n ((K - 1) / (n + 1)) hK h1 h2 h3
        apply good_of_iter (J + 1) K _ hK
        rw [hj]
        exact ih _ _ (by omega) h
      · apply good_of_iter 1 K _ hK
        exact ih (K + 1) _ (by omega) h

theorem start (n : ℕ) (h : Good 1 (n : ℤ)) : ∃ k : ℕ, 1 ≤ k ∧ b n k = 0 :=
  h n (by simp [b])

set_option maxRecDepth 100000 in
theorem g1 : Good 1 1 := run_sound 2 1 1 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g2 : Good 1 2 := run_sound 5 1 2 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g3 : Good 1 3 := run_sound 5 1 3 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g4 : Good 1 4 := run_sound 70 1 4 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g5 : Good 1 5 := run_sound 13 1 5 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g6 : Good 1 6 := run_sound 9 1 6 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g7 : Good 1 7 := run_sound 66 1 7 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g8 : Good 1 8 := run_sound 95 1 8 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g9 : Good 1 9 := run_sound 65 1 9 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g10 : Good 1 10 := run_sound 23 1 10 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g11 : Good 1 11 := run_sound 32 1 11 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g12 : Good 1 12 := run_sound 8 1 12 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g13 : Good 1 13 := run_sound 90 1 13 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g14 : Good 1 14 := run_sound 80 1 14 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g15 : Good 1 15 := run_sound 42 1 15 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g16 : Good 1 16 := run_sound 40 1 16 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g17 : Good 1 17 := run_sound 109 1 17 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g18 : Good 1 18 := run_sound 9 1 18 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g19 : Good 1 19 := run_sound 9 1 19 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g20 : Good 1 20 := run_sound 119 1 20 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g21 : Good 1 21 := run_sound 23 1 21 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g22 : Good 1 22 := run_sound 53 1 22 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g23 : Good 1 23 := run_sound 82 1 23 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g24 : Good 1 24 := run_sound 29 1 24 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g25 : Good 1 25 := run_sound 49 1 25 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g26 : Good 1 26 := run_sound 27 1 26 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g27 : Good 1 27 := run_sound 46 1 27 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g28 : Good 1 28 := run_sound 15 1 28 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g29 : Good 1 29 := run_sound 159 1 29 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g30 : Good 1 30 := run_sound 49 1 30 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g31 : Good 1 31 := run_sound 28 1 31 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g32 : Good 1 32 := run_sound 97 1 32 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g33 : Good 1 33 := run_sound 10 1 33 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g34 : Good 1 34 := run_sound 610 1 34 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g35 : Good 1 35 := run_sound 49 1 35 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g36 : Good 1 36 := run_sound 34 1 36 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g37 : Good 1 37 := run_sound 48 1 37 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g38 : Good 1 38 := run_sound 312 1 38 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g39 : Good 1 39 := run_sound 60 1 39 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g40 : Good 1 40 := run_sound 297 1 40 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g41 : Good 1 41 := run_sound 31 1 41 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g42 : Good 1 42 := run_sound 69 1 42 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g43 : Good 1 43 := run_sound 39 1 43 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g44 : Good 1 44 := run_sound 66 1 44 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g45 : Good 1 45 := run_sound 151 1 45 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g46 : Good 1 46 := run_sound 81 1 46 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g47 : Good 1 47 := run_sound 13 1 47 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g48 : Good 1 48 := run_sound 5842 1 48 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g49 : Good 1 49 := run_sound 61 1 49 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g50 : Good 1 50 := run_sound 99 1 50 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g51 : Good 1 51 := run_sound 87 1 51 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g52 : Good 1 52 := run_sound 37 1 52 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g53 : Good 1 53 := run_sound 54 1 53 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g54 : Good 1 54 := run_sound 12 1 54 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g55 : Good 1 55 := run_sound 27 1 55 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g56 : Good 1 56 := run_sound 18 1 56 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g57 : Good 1 57 := run_sound 412 1 57 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g58 : Good 1 58 := run_sound 2203 1 58 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g59 : Good 1 59 := run_sound 5826 1 59 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g60 : Good 1 60 := run_sound 21 1 60 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g61 : Good 1 61 := run_sound 2200 1 61 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g62 : Good 1 62 := run_sound 288 1 62 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g63 : Good 1 63 := run_sound 292 1 63 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g64 : Good 1 64 := run_sound 297 1 64 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g65 : Good 1 65 := run_sound 14 1 65 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g66 : Good 1 66 := run_sound 13 1 66 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g67 : Good 1 67 := run_sound 18 1 67 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g68 : Good 1 68 := run_sound 137 1 68 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g69 : Good 1 69 := run_sound 585 1 69 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g70 : Good 1 70 := run_sound 380 1 70 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g71 : Good 1 71 := run_sound 27 1 71 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g72 : Good 1 72 := run_sound 13 1 72 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g73 : Good 1 73 := run_sound 26 1 73 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g74 : Good 1 74 := run_sound 899 1 74 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g75 : Good 1 75 := run_sound 107 1 75 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g76 : Good 1 76 := run_sound 16 1 76 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g77 : Good 1 77 := run_sound 89 1 77 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g78 : Good 1 78 := run_sound 49 1 78 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g79 : Good 1 79 := run_sound 33 1 79 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g80 : Good 1 80 := run_sound 400 1 80 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g81 : Good 1 81 := run_sound 19 1 81 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g82 : Good 1 82 := run_sound 373 1 82 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g83 : Good 1 83 := run_sound 79 1 83 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g84 : Good 1 84 := run_sound 109 1 84 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g85 : Good 1 85 := run_sound 14 1 85 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g86 : Good 1 86 := run_sound 2189 1 86 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g87 : Good 1 87 := run_sound 552 1 87 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g88 : Good 1 88 := run_sound 15 1 88 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g89 : Good 1 89 := run_sound 347 1 89 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g90 : Good 1 90 := run_sound 111 1 90 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g91 : Good 1 91 := run_sound 21 1 91 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g92 : Good 1 92 := run_sound 37 1 92 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g93 : Good 1 93 := run_sound 382 1 93 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g94 : Good 1 94 := run_sound 104 1 94 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g95 : Good 1 95 := run_sound 21 1 95 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g96 : Good 1 96 := run_sound 2176 1 96 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g97 : Good 1 97 := run_sound 3438 1 97 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g98 : Good 1 98 := run_sound 134 1 98 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g99 : Good 1 99 := run_sound 90 1 99 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g100 : Good 1 100 := run_sound 78 1 100 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g101 : Good 1 101 := run_sound 87 1 101 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g102 : Good 1 102 := run_sound 59 1 102 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g103 : Good 1 103 := run_sound 135 1 103 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g104 : Good 1 104 := run_sound 263 1 104 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g105 : Good 1 105 := run_sound 389 1 105 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g106 : Good 1 106 := run_sound 36 1 106 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g107 : Good 1 107 := run_sound 259 1 107 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g108 : Good 1 108 := run_sound 24 1 108 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g109 : Good 1 109 := run_sound 571 1 109 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g110 : Good 1 110 := run_sound 529 1 110 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g111 : Good 1 111 := run_sound 384 1 111 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g112 : Good 1 112 := run_sound 15 1 112 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g113 : Good 1 113 := run_sound 122 1 113 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g114 : Good 1 114 := run_sound 101 1 114 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g115 : Good 1 115 := run_sound 106 1 115 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g116 : Good 1 116 := run_sound 15 1 116 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g117 : Good 1 117 := run_sound 1736 1 117 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g118 : Good 1 118 := run_sound 1722 1 118 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g119 : Good 1 119 := run_sound 559 1 119 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g120 : Good 1 120 := run_sound 557 1 120 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g121 : Good 1 121 := run_sound 129 1 121 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g122 : Good 1 122 := run_sound 73 1 122 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g123 : Good 1 123 := run_sound 60 1 123 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g124 : Good 1 124 := run_sound 156 1 124 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g125 : Good 1 125 := run_sound 67 1 125 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g126 : Good 1 126 := run_sound 373 1 126 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g127 : Good 1 127 := run_sound 260 1 127 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g128 : Good 1 128 := run_sound 27 1 128 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g129 : Good 1 129 := run_sound 23 1 129 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g130 : Good 1 130 := run_sound 139 1 130 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g131 : Good 1 131 := run_sound 85 1 131 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g132 : Good 1 132 := run_sound 1523 1 132 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g133 : Good 1 133 := run_sound 540 1 133 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g134 : Good 1 134 := run_sound 20 1 134 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g135 : Good 1 135 := run_sound 149 1 135 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g136 : Good 1 136 := run_sound 61 1 136 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g137 : Good 1 137 := run_sound 244 1 137 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g138 : Good 1 138 := run_sound 21 1 138 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g139 : Good 1 139 := run_sound 44 1 139 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g140 : Good 1 140 := run_sound 374 1 140 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g141 : Good 1 141 := run_sound 647 1 141 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g142 : Good 1 142 := run_sound 22 1 142 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g143 : Good 1 143 := run_sound 62 1 143 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g144 : Good 1 144 := run_sound 54 1 144 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g145 : Good 1 145 := run_sound 63 1 145 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g146 : Good 1 146 := run_sound 360 1 146 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g147 : Good 1 147 := run_sound 55 1 147 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g148 : Good 1 148 := run_sound 2162 1 148 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g149 : Good 1 149 := run_sound 1455 1 149 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g150 : Good 1 150 := run_sound 3383 1 150 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g151 : Good 1 151 := run_sound 16 1 151 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g152 : Good 1 152 := run_sound 111 1 152 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g153 : Good 1 153 := run_sound 16 1 153 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g154 : Good 1 154 := run_sound 16 1 154 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g155 : Good 1 155 := run_sound 2546 1 155 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g156 : Good 1 156 := run_sound 2151 1 156 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g157 : Good 1 157 := run_sound 129 1 157 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g158 : Good 1 158 := run_sound 2151 1 158 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g159 : Good 1 159 := run_sound 112 1 159 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g160 : Good 1 160 := run_sound 50 1 160 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g161 : Good 1 161 := run_sound 188 1 161 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g162 : Good 1 162 := run_sound 67 1 162 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g163 : Good 1 163 := run_sound 246 1 163 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g164 : Good 1 164 := run_sound 93 1 164 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g165 : Good 1 165 := run_sound 93 1 165 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g166 : Good 1 166 := run_sound 333 1 166 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g167 : Good 1 167 := run_sound 13475 1 167 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g168 : Good 1 168 := run_sound 516 1 168 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g169 : Good 1 169 := run_sound 345 1 169 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g170 : Good 1 170 := run_sound 339 1 170 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g171 : Good 1 171 := run_sound 238 1 171 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g172 : Good 1 172 := run_sound 17 1 172 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g173 : Good 1 173 := run_sound 874 1 173 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g174 : Good 1 174 := run_sound 17 1 174 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g175 : Good 1 175 := run_sound 42 1 175 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g176 : Good 1 176 := run_sound 2141 1 176 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g177 : Good 1 177 := run_sound 92 1 177 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g178 : Good 1 178 := run_sound 855 1 178 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g179 : Good 1 179 := run_sound 24 1 179 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g180 : Good 1 180 := run_sound 78 1 180 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g181 : Good 1 181 := run_sound 27 1 181 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g182 : Good 1 182 := run_sound 94 1 182 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g183 : Good 1 183 := run_sound 544 1 183 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g184 : Good 1 184 := run_sound 486 1 184 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g185 : Good 1 185 := run_sound 71 1 185 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g186 : Good 1 186 := run_sound 259 1 186 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g187 : Good 1 187 := run_sound 48 1 187 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g188 : Good 1 188 := run_sound 331 1 188 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g189 : Good 1 189 := run_sound 331 1 189 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g190 : Good 1 190 := run_sound 2530 1 190 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g191 : Good 1 191 := run_sound 154 1 191 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g192 : Good 1 192 := run_sound 197 1 192 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g193 : Good 1 193 := run_sound 55 1 193 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g194 : Good 1 194 := run_sound 249 1 194 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g195 : Good 1 195 := run_sound 49 1 195 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g196 : Good 1 196 := run_sound 425 1 196 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g197 : Good 1 197 := run_sound 31 1 197 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g198 : Good 1 198 := run_sound 43 1 198 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g199 : Good 1 199 := run_sound 187 1 199 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g200 : Good 1 200 := run_sound 76 1 200 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g201 : Good 1 201 := run_sound 77 1 201 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g202 : Good 1 202 := run_sound 59 1 202 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g203 : Good 1 203 := run_sound 718 1 203 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g204 : Good 1 204 := run_sound 29 1 204 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g205 : Good 1 205 := run_sound 75 1 205 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g206 : Good 1 206 := run_sound 118 1 206 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g207 : Good 1 207 := run_sound 1767 1 207 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g208 : Good 1 208 := run_sound 434 1 208 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g209 : Good 1 209 := run_sound 138 1 209 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g210 : Good 1 210 := run_sound 66 1 210 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g211 : Good 1 211 := run_sound 1694 1 211 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g212 : Good 1 212 := run_sound 63 1 212 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g213 : Good 1 213 := run_sound 163 1 213 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g214 : Good 1 214 := run_sound 1465 1 214 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g215 : Good 1 215 := run_sound 276 1 215 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g216 : Good 1 216 := run_sound 323 1 216 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g217 : Good 1 217 := run_sound 103 1 217 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g218 : Good 1 218 := run_sound 53 1 218 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g219 : Good 1 219 := run_sound 220 1 219 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g220 : Good 1 220 := run_sound 22 1 220 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g221 : Good 1 221 := run_sound 49 1 221 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g222 : Good 1 222 := run_sound 6435 1 222 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g223 : Good 1 223 := run_sound 187 1 223 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g224 : Good 1 224 := run_sound 357 1 224 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g225 : Good 1 225 := run_sound 80 1 225 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g226 : Good 1 226 := run_sound 51 1 226 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g227 : Good 1 227 := run_sound 1296 1 227 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g228 : Good 1 228 := run_sound 39 1 228 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g229 : Good 1 229 := run_sound 266 1 229 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g230 : Good 1 230 := run_sound 310 1 230 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g231 : Good 1 231 := run_sound 146 1 231 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g232 : Good 1 232 := run_sound 991 1 232 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g233 : Good 1 233 := run_sound 84 1 233 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g234 : Good 1 234 := run_sound 1489 1 234 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g235 : Good 1 235 := run_sound 2623 1 235 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g236 : Good 1 236 := run_sound 164 1 236 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g237 : Good 1 237 := run_sound 402 1 237 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g238 : Good 1 238 := run_sound 90 1 238 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g239 : Good 1 239 := run_sound 37 1 239 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g240 : Good 1 240 := run_sound 29 1 240 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g241 : Good 1 241 := run_sound 213 1 241 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g242 : Good 1 242 := run_sound 1428 1 242 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g243 : Good 1 243 := run_sound 486 1 243 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g244 : Good 1 244 := run_sound 380 1 244 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g245 : Good 1 245 := run_sound 678 1 245 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g246 : Good 1 246 := run_sound 39 1 246 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g247 : Good 1 247 := run_sound 145 1 247 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g248 : Good 1 248 := run_sound 71 1 248 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g249 : Good 1 249 := run_sound 331 1 249 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g250 : Good 1 250 := run_sound 325 1 250 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g251 : Good 1 251 := run_sound 1500 1 251 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g252 : Good 1 252 := run_sound 202 1 252 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g253 : Good 1 253 := run_sound 318 1 253 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g254 : Good 1 254 := run_sound 2630 1 254 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g255 : Good 1 255 := run_sound 21 1 255 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g256 : Good 1 256 := run_sound 64 1 256 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g257 : Good 1 257 := run_sound 483 1 257 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g258 : Good 1 258 := run_sound 210 1 258 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g259 : Good 1 259 := run_sound 34 1 259 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g260 : Good 1 260 := run_sound 351 1 260 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g261 : Good 1 261 := run_sound 58 1 261 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g262 : Good 1 262 := run_sound 1372 1 262 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g263 : Good 1 263 := run_sound 78 1 263 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g264 : Good 1 264 := run_sound 1697 1 264 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g265 : Good 1 265 := run_sound 1466 1 265 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g266 : Good 1 266 := run_sound 755 1 266 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g267 : Good 1 267 := run_sound 28 1 267 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g268 : Good 1 268 := run_sound 70 1 268 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g269 : Good 1 269 := run_sound 1460 1 269 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g270 : Good 1 270 := run_sound 217 1 270 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g271 : Good 1 271 := run_sound 82 1 271 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g272 : Good 1 272 := run_sound 1507 1 272 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g273 : Good 1 273 := run_sound 60 1 273 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g274 : Good 1 274 := run_sound 341 1 274 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g275 : Good 1 275 := run_sound 99 1 275 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g276 : Good 1 276 := run_sound 1413 1 276 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g277 : Good 1 277 := run_sound 1446 1 277 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g278 : Good 1 278 := run_sound 1269 1 278 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g279 : Good 1 279 := run_sound 339 1 279 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g280 : Good 1 280 := run_sound 62 1 280 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g281 : Good 1 281 := run_sound 581 1 281 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g282 : Good 1 282 := run_sound 1440 1 282 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g283 : Good 1 283 := run_sound 180 1 283 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g284 : Good 1 284 := run_sound 90 1 284 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g285 : Good 1 285 := run_sound 40 1 285 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g286 : Good 1 286 := run_sound 351 1 286 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g287 : Good 1 287 := run_sound 64 1 287 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g288 : Good 1 288 := run_sound 560 1 288 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g289 : Good 1 289 := run_sound 881 1 289 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g290 : Good 1 290 := run_sound 401 1 290 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g291 : Good 1 291 := run_sound 1049 1 291 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g292 : Good 1 292 := run_sound 51 1 292 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g293 : Good 1 293 := run_sound 20 1 293 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g294 : Good 1 294 := run_sound 37 1 294 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g295 : Good 1 295 := run_sound 156 1 295 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g296 : Good 1 296 := run_sound 96 1 296 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g297 : Good 1 297 := run_sound 66 1 297 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g298 : Good 1 298 := run_sound 257 1 298 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g299 : Good 1 299 := run_sound 49 1 299 (by norm_num) (by decide +kernel)

set_option maxRecDepth 100000 in
theorem g300 : Good 1 300 := run_sound 85 1 300 (by norm_num) (by decide +kernel)

end OMA.A074636Cert

open OMA.A074636Cert in
theorem OMA.solution : OMA.R_oeis_a074636_R1.H1 := by
  intro n h1 h2
  interval_cases n
  · exact start 1 g1
  · exact start 2 g2
  · exact start 3 g3
  · exact start 4 g4
  · exact start 5 g5
  · exact start 6 g6
  · exact start 7 g7
  · exact start 8 g8
  · exact start 9 g9
  · exact start 10 g10
  · exact start 11 g11
  · exact start 12 g12
  · exact start 13 g13
  · exact start 14 g14
  · exact start 15 g15
  · exact start 16 g16
  · exact start 17 g17
  · exact start 18 g18
  · exact start 19 g19
  · exact start 20 g20
  · exact start 21 g21
  · exact start 22 g22
  · exact start 23 g23
  · exact start 24 g24
  · exact start 25 g25
  · exact start 26 g26
  · exact start 27 g27
  · exact start 28 g28
  · exact start 29 g29
  · exact start 30 g30
  · exact start 31 g31
  · exact start 32 g32
  · exact start 33 g33
  · exact start 34 g34
  · exact start 35 g35
  · exact start 36 g36
  · exact start 37 g37
  · exact start 38 g38
  · exact start 39 g39
  · exact start 40 g40
  · exact start 41 g41
  · exact start 42 g42
  · exact start 43 g43
  · exact start 44 g44
  · exact start 45 g45
  · exact start 46 g46
  · exact start 47 g47
  · exact start 48 g48
  · exact start 49 g49
  · exact start 50 g50
  · exact start 51 g51
  · exact start 52 g52
  · exact start 53 g53
  · exact start 54 g54
  · exact start 55 g55
  · exact start 56 g56
  · exact start 57 g57
  · exact start 58 g58
  · exact start 59 g59
  · exact start 60 g60
  · exact start 61 g61
  · exact start 62 g62
  · exact start 63 g63
  · exact start 64 g64
  · exact start 65 g65
  · exact start 66 g66
  · exact start 67 g67
  · exact start 68 g68
  · exact start 69 g69
  · exact start 70 g70
  · exact start 71 g71
  · exact start 72 g72
  · exact start 73 g73
  · exact start 74 g74
  · exact start 75 g75
  · exact start 76 g76
  · exact start 77 g77
  · exact start 78 g78
  · exact start 79 g79
  · exact start 80 g80
  · exact start 81 g81
  · exact start 82 g82
  · exact start 83 g83
  · exact start 84 g84
  · exact start 85 g85
  · exact start 86 g86
  · exact start 87 g87
  · exact start 88 g88
  · exact start 89 g89
  · exact start 90 g90
  · exact start 91 g91
  · exact start 92 g92
  · exact start 93 g93
  · exact start 94 g94
  · exact start 95 g95
  · exact start 96 g96
  · exact start 97 g97
  · exact start 98 g98
  · exact start 99 g99
  · exact start 100 g100
  · exact start 101 g101
  · exact start 102 g102
  · exact start 103 g103
  · exact start 104 g104
  · exact start 105 g105
  · exact start 106 g106
  · exact start 107 g107
  · exact start 108 g108
  · exact start 109 g109
  · exact start 110 g110
  · exact start 111 g111
  · exact start 112 g112
  · exact start 113 g113
  · exact start 114 g114
  · exact start 115 g115
  · exact start 116 g116
  · exact start 117 g117
  · exact start 118 g118
  · exact start 119 g119
  · exact start 120 g120
  · exact start 121 g121
  · exact start 122 g122
  · exact start 123 g123
  · exact start 124 g124
  · exact start 125 g125
  · exact start 126 g126
  · exact start 127 g127
  · exact start 128 g128
  · exact start 129 g129
  · exact start 130 g130
  · exact start 131 g131
  · exact start 132 g132
  · exact start 133 g133
  · exact start 134 g134
  · exact start 135 g135
  · exact start 136 g136
  · exact start 137 g137
  · exact start 138 g138
  · exact start 139 g139
  · exact start 140 g140
  · exact start 141 g141
  · exact start 142 g142
  · exact start 143 g143
  · exact start 144 g144
  · exact start 145 g145
  · exact start 146 g146
  · exact start 147 g147
  · exact start 148 g148
  · exact start 149 g149
  · exact start 150 g150
  · exact start 151 g151
  · exact start 152 g152
  · exact start 153 g153
  · exact start 154 g154
  · exact start 155 g155
  · exact start 156 g156
  · exact start 157 g157
  · exact start 158 g158
  · exact start 159 g159
  · exact start 160 g160
  · exact start 161 g161
  · exact start 162 g162
  · exact start 163 g163
  · exact start 164 g164
  · exact start 165 g165
  · exact start 166 g166
  · exact start 167 g167
  · exact start 168 g168
  · exact start 169 g169
  · exact start 170 g170
  · exact start 171 g171
  · exact start 172 g172
  · exact start 173 g173
  · exact start 174 g174
  · exact start 175 g175
  · exact start 176 g176
  · exact start 177 g177
  · exact start 178 g178
  · exact start 179 g179
  · exact start 180 g180
  · exact start 181 g181
  · exact start 182 g182
  · exact start 183 g183
  · exact start 184 g184
  · exact start 185 g185
  · exact start 186 g186
  · exact start 187 g187
  · exact start 188 g188
  · exact start 189 g189
  · exact start 190 g190
  · exact start 191 g191
  · exact start 192 g192
  · exact start 193 g193
  · exact start 194 g194
  · exact start 195 g195
  · exact start 196 g196
  · exact start 197 g197
  · exact start 198 g198
  · exact start 199 g199
  · exact start 200 g200
  · exact start 201 g201
  · exact start 202 g202
  · exact start 203 g203
  · exact start 204 g204
  · exact start 205 g205
  · exact start 206 g206
  · exact start 207 g207
  · exact start 208 g208
  · exact start 209 g209
  · exact start 210 g210
  · exact start 211 g211
  · exact start 212 g212
  · exact start 213 g213
  · exact start 214 g214
  · exact start 215 g215
  · exact start 216 g216
  · exact start 217 g217
  · exact start 218 g218
  · exact start 219 g219
  · exact start 220 g220
  · exact start 221 g221
  · exact start 222 g222
  · exact start 223 g223
  · exact start 224 g224
  · exact start 225 g225
  · exact start 226 g226
  · exact start 227 g227
  · exact start 228 g228
  · exact start 229 g229
  · exact start 230 g230
  · exact start 231 g231
  · exact start 232 g232
  · exact start 233 g233
  · exact start 234 g234
  · exact start 235 g235
  · exact start 236 g236
  · exact start 237 g237
  · exact start 238 g238
  · exact start 239 g239
  · exact start 240 g240
  · exact start 241 g241
  · exact start 242 g242
  · exact start 243 g243
  · exact start 244 g244
  · exact start 245 g245
  · exact start 246 g246
  · exact start 247 g247
  · exact start 248 g248
  · exact start 249 g249
  · exact start 250 g250
  · exact start 251 g251
  · exact start 252 g252
  · exact start 253 g253
  · exact start 254 g254
  · exact start 255 g255
  · exact start 256 g256
  · exact start 257 g257
  · exact start 258 g258
  · exact start 259 g259
  · exact start 260 g260
  · exact start 261 g261
  · exact start 262 g262
  · exact start 263 g263
  · exact start 264 g264
  · exact start 265 g265
  · exact start 266 g266
  · exact start 267 g267
  · exact start 268 g268
  · exact start 269 g269
  · exact start 270 g270
  · exact start 271 g271
  · exact start 272 g272
  · exact start 273 g273
  · exact start 274 g274
  · exact start 275 g275
  · exact start 276 g276
  · exact start 277 g277
  · exact start 278 g278
  · exact start 279 g279
  · exact start 280 g280
  · exact start 281 g281
  · exact start 282 g282
  · exact start 283 g283
  · exact start 284 g284
  · exact start 285 g285
  · exact start 286 g286
  · exact start 287 g287
  · exact start 288 g288
  · exact start 289 g289
  · exact start 290 g290
  · exact start 291 g291
  · exact start 292 g292
  · exact start 293 g293
  · exact start 294 g294
  · exact start 295 g295
  · exact start 296 g296
  · exact start 297 g297
  · exact start 298 g298
  · exact start 299 g299
  · exact start 300 g300
