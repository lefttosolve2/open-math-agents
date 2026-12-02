import OMAStatements.S_mo_277662

open OMA.S_mo_277662

namespace OMA.X_mo_277662

private lemma hasSum_product {a b : ℝ} {f g : ℕ → ℝ} (hf : HasSum f a) (hg : HasSum g b)
    (hf₀ : ∀ n, 0 ≤ f n) (hg₀ : ∀ n, 0 ≤ g n) :
    HasSum (fun x : ℕ × ℕ => f x.1 * g x.2) (a * b) := by
  have hs := hf.summable.mul_of_nonneg hg.summable hf₀ hg₀
  rw [← hf.tsum_eq, ← hg.tsum_eq, hf.summable.tsum_mul_tsum hg.summable hs]
  exact hs.hasSum

end OMA.X_mo_277662

open OMA.X_mo_277662

set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_277662.main := by
  intro p hp hpp
  let q := 1 - p
  let r := q ^ 2
  have hq : 0 < q := by dsimp [q]; linarith
  have hq' : q < 1 := by dsimp [q]; linarith
  have hr : 0 < r := by dsimp [r]; positivity
  have hr' : r < 1 := by dsimp [r]; nlinarith [mul_pos hq (sub_pos.mpr hq')]
  have geom (x : ℝ) (hx : 0 < x) (hx' : x < 1) :
      HasSum (fun n : ℕ => x ^ n) (1 - x)⁻¹ ∧
      HasSum (fun n : ℕ => (n : ℝ) * x ^ n) (x / (1 - x) ^ 2) :=
    ⟨hasSum_geometric_of_lt_one hx.le hx',
      hasSum_coe_mul_geometric_of_norm_lt_one (by simpa [Real.norm_eq_abs, abs_of_pos hx])⟩
  obtain ⟨gq, nq⟩ := geom q hq hq'
  obtain ⟨gr, nr⟩ := geom r hr hr'
  let L := Real.log p
  let K := Real.log q
  let T := Real.log 2 + 2 * L + K
  have power (n : ℕ) : r ^ n = (q ^ n) ^ 2 := by
    dsimp [r]
    rw [← pow_mul, Nat.mul_comm, pow_mul]
  have diag₀ (n : ℕ) : Pdiag p n = p ^ 2 * r ^ n := by
    change (q ^ n * p) ^ 2 = _
    rw [power, mul_pow, mul_comm]
  have diagLog (n : ℕ) : Real.log (Pdiag p n) = 2 * L + (n : ℝ) * (2 * K) := by
    rw [diag₀, power, Real.log_mul (by positivity) (by positivity)]
    simp only [Real.log_pow, L, K, Nat.cast_ofNat]
    ring
  have hoff (i j : ℕ) : Poff p (i,j) = (2 * p ^ 2 * q) * (r ^ i * q ^ j) := by
    change 2 * (q ^ i * p) * (q ^ (i + j + 1) * p) = _
    simp only [power, pow_add, pow_one]
    ring
  have offLog (i j : ℕ) :
      Real.log (Poff p (i,j)) = T + (i : ℝ) * (2 * K) + (j : ℝ) * K := by
    rw [hoff, Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), power]
    simp only [Real.log_pow, T, L, K, Nat.cast_ofNat]
    ring
  have hdiag :
      HasSum (fun n : ℕ => Pdiag p n * Real.log (Pdiag p n))
        (p ^ 2 * ((1 - r)⁻¹ * (2 * L) + r / (1 - r) ^ 2 * (2 * K))) := by
    refine (((gr.mul_right (2 * L)).add (nr.mul_right (2 * K))).mul_left (p ^ 2)).congr_fun ?_
    intro n
    rw [diagLog, diag₀]
    ring
  have p00 := hasSum_product gr gq (fun n => by positivity) (fun n => by positivity)
  have p10 := hasSum_product nr gq (fun n => by positivity) (fun n => by positivity)
  have p01 := hasSum_product gr nq (fun n => by positivity) (fun n => by positivity)
  have hoffSum :
      HasSum (fun ij : ℕ × ℕ => Poff p ij * Real.log (Poff p ij))
        (2 * p ^ 2 * q *
          ((1 - r)⁻¹ * (1 - q)⁻¹ * T +
            r / (1 - r) ^ 2 * (1 - q)⁻¹ * (2 * K) +
            (1 - r)⁻¹ * (q / (1 - q) ^ 2) * K)) := by
    refine ((((p00.mul_right T).add (p10.mul_right (2 * K))).add
      (p01.mul_right K)).mul_left (2 * p ^ 2 * q)).congr_fun ?_
    rintro ⟨i, j⟩
    rw [offLog, hoff]
    ring
  rw [entropy2, hdiag.tsum_eq, hoffSum.tsum_eq]
  have h₁ : 1 - q ≠ 0 := (sub_pos.mpr hq').ne'
  have h₂ : 1 - r ≠ 0 := (sub_pos.mpr hr').ne'
  have h₃ : 2 - p ≠ 0 := by linarith
  dsimp [T, L, K, r, q] at h₁ h₂ ⊢
  field_simp [h₁, h₂, h₃, hp.ne']
  ring
