import OMAStatements.S_mo_47675
import Mathlib

namespace OMA.P47675
open OMA.S_mo_47675 Finset Filter Matrix
open scoped Topology Matrix

noncomputable def r00 (x : ℝ) : ℝ := (8000000/3) + 4010000000*x + (6030025000000/3)*x^2 + 3004002000000*x^3
noncomputable def r0m (x : ℝ) : ℝ := (4004000/3) + 4006002000*x + (6030020002000/3)*x^2 + 3004002000000*x^3
noncomputable def rmm (x : ℝ) : ℝ := (8016008/3) + 4014008002*x + (6030019008001/3)*x^2 + 3004002000000*x^3
noncomputable def r0k (x : ℝ) : ℝ := 1000 + (12006500/3)*x + 5009501500*x^2 + (6030022501000/3)*x^3 + 3004002000000*x^4
noncomputable def rkm (x : ℝ) : ℝ := 1001 + (24035011/6)*x + 5011505501*x^2 + (12060039010001/6)*x^3 + 3004002000000*x^4
noncomputable def rkk (x : ℝ) : ℝ := (2/3) + 3335*x + 6673335*x^2 + (12024009335/2)*x^3 + (12060044008001/6)*x^4 + 3004002000000*x^5
noncomputable def rS2 (x : ℝ) : ℝ := 4 + 8004*x + 4004001*x^2
noncomputable def rden (x : ℝ) : ℝ := (16032016000000/3) + (32176192144064032/3)*x + (16240520592592224104/3)*x^2 + (96456825328836416132/3)*x^3 + 38807063398262458694*x^4 + 20153573221472718675*x^5 + 24056070056028008001*x^6

theorem sum_quad (α β γ : ℝ) (N : ℕ) :
    ∑ i ∈ range N, (α * (i : ℝ) ^ 2 + β * i + γ) = powerSum α β γ N := by
  induction N with
  | zero => simp [powerSum]
  | succ N ih => rw [Finset.sum_range_succ, ih]; simp only [powerSum]; push_cast; ring

theorem cov_fast (m k l : ℕ) (hkl : k ≤ l) (hlm : l ≤ m) : cov m k l = fast m k l := by
  have hS : (0 : ℝ) < m + L + R := by simp only [L, R]; positivity
  have hkl' : (k : ℝ) ≤ l := by exact_mod_cast hkl
  have hlm' : (l : ℝ) ≤ m := by exact_mod_cast hlm
  have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have p1 : ∑ i ∈ range (k + 1), G m k i * G m l i =
      (m + R - k) * (m + R - l) / (m + L + R) ^ 2 *
        ∑ i ∈ range (k + 1), (1 * (i : ℝ) ^ 2 + 2 * L * i + L ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    have hik : (i : ℝ) ≤ k := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    simp only [G, min_eq_right hik, max_eq_left hik, min_eq_right (hik.trans hkl'),
      max_eq_left (hik.trans hkl')]
    field_simp
    ring
  have p2 : ∑ i ∈ Ico (k + 1) (l + 1), G m k i * G m l i =
      (k + L) * (m + R - l) / (m + L + R) ^ 2 *
        ∑ i ∈ Ico (k + 1) (l + 1), (-1 * (i : ℝ) ^ 2 + (m + R - L) * i + (m + R) * L) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hki : (k : ℝ) ≤ i := by exact_mod_cast (by omega : k ≤ i)
    have hil : (i : ℝ) ≤ l := by exact_mod_cast (by omega : i ≤ l)
    simp only [G, min_eq_left hki, max_eq_right hki, min_eq_right hil, max_eq_left hil]
    field_simp
    ring
  have p3 : ∑ i ∈ Ico (l + 1) (m + 1), G m k i * G m l i =
      (k + L) * (l + L) / (m + L + R) ^ 2 *
        ∑ i ∈ Ico (l + 1) (m + 1), (1 * (i : ℝ) ^ 2 + (-2 * (m + R)) * i + (m + R) ^ 2) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    rw [Finset.mem_Ico] at hi
    have hli : (l : ℝ) ≤ i := by exact_mod_cast (by omega : l ≤ i)
    simp only [G, min_eq_left (hkl'.trans hli), max_eq_right (hkl'.trans hli), min_eq_left hli,
      max_eq_right hli]
    field_simp
    ring
  have hsplit : ∑ i ∈ range (m + 1), G m k i * G m l i =
      ∑ i ∈ range (k + 1), G m k i * G m l i + ∑ i ∈ Ico (k + 1) (l + 1), G m k i * G m l i +
        ∑ i ∈ Ico (l + 1) (m + 1), G m k i * G m l i := by
    rw [Finset.sum_range_add_sum_Ico _ (show k + 1 ≤ l + 1 by omega),
      Finset.sum_range_add_sum_Ico _ (show l + 1 ≤ m + 1 by omega)]
  have g0k : G m k 0 = L * (m + R - k) / (m + L + R) := by
    simp only [G, min_eq_right hk0, max_eq_left hk0, add_zero]
  have g0l : G m l 0 = L * (m + R - l) / (m + L + R) := by
    simp only [G, min_eq_right (hk0.trans hkl'), max_eq_left (hk0.trans hkl'), add_zero]
  have gmk : G m k m = (k + L) * R / (m + L + R) := by
    simp only [G, min_eq_left (hkl'.trans hlm'), max_eq_right (hkl'.trans hlm')]; ring_nf
  have gml : G m l m = (l + L) * R / (m + L + R) := by
    simp only [G, min_eq_left hlm', max_eq_right hlm']; ring_nf
  simp only [cov]
  rw [hsplit, p1, p2, p3, Finset.sum_Ico_eq_sub _ (show k + 1 ≤ l + 1 by omega),
    Finset.sum_Ico_eq_sub _ (show l + 1 ≤ m + 1 by omega), sum_quad, sum_quad, sum_quad,
    sum_quad, sum_quad, g0k, g0l, gmk, gml]
  simp only [fast]
  push_cast
  field_simp

theorem cf00 (n : ℝ) (hn : 0 < n) : fast (2 * n) 0 0 = r00 (1 / n) / ((1 / n) * rS2 (1 / n)) := by
  simp only [fast, powerSum, L, R, b, r00, rS2]; field_simp; ring
theorem cf0m (n : ℝ) (hn : 0 < n) :
    fast (2 * n) 0 (2 * n) = r0m (1 / n) / ((1 / n) * rS2 (1 / n)) := by
  simp only [fast, powerSum, L, R, b, r0m, rS2]; field_simp; ring
theorem cfmm (n : ℝ) (hn : 0 < n) :
    fast (2 * n) (2 * n) (2 * n) = rmm (1 / n) / ((1 / n) * rS2 (1 / n)) := by
  simp only [fast, powerSum, L, R, b, rmm, rS2]; field_simp; ring
theorem cf0k (n : ℝ) (hn : 0 < n) :
    fast (2 * n) 0 n = r0k (1 / n) / ((1 / n) ^ 2 * rS2 (1 / n)) := by
  simp only [fast, powerSum, L, R, b, r0k, rS2]; field_simp; ring
theorem cfkm (n : ℝ) (hn : 0 < n) :
    fast (2 * n) n (2 * n) = rkm (1 / n) / ((1 / n) ^ 2 * rS2 (1 / n)) := by
  simp only [fast, powerSum, L, R, b, rkm, rS2]; field_simp; ring
theorem cfkk (n : ℝ) (hn : 0 < n) :
    fast (2 * n) n n = rkk (1 / n) / ((1 / n) ^ 3 * rS2 (1 / n)) := by
  simp only [fast, powerSum, L, R, b, rkk, rS2]; field_simp; ring

theorem tend (g : ℕ → ℝ) (Nf Df : ℝ → ℝ) (hN : Continuous Nf) (hD : Continuous Df)
    (hD0 : Df 0 ≠ 0) (hg : ∀ n : ℕ, 1 ≤ n → g n = Nf (1 / (n : ℝ)) / Df (1 / (n : ℝ))) :
    Tendsto g atTop (𝓝 (Nf 0 / Df 0)) := by
  have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h2 : Tendsto (fun x => Nf x / Df x) (𝓝 0) (𝓝 (Nf 0 / Df 0)) :=
    (hN.tendsto 0).div (hD.tendsto 0) hD0
  exact (h2.comp h1).congr' (eventually_atTop.2 ⟨1, fun n hn => (hg n hn).symm⟩)

theorem npos (n : ℕ) (hn : 1 ≤ n) : (0 : ℝ) < n := Nat.cast_pos.2 (by omega)

theorem c00 (n : ℕ) (hn : 1 ≤ n) :
    cov (2 * n) 0 0 = r00 (1 / (n : ℝ)) / ((1 / (n : ℝ)) * rS2 (1 / (n : ℝ))) := by
  rw [cov_fast _ _ _ (by omega) (by omega)]; push_cast; exact cf00 n (npos n hn)
theorem c0m (n : ℕ) (hn : 1 ≤ n) :
    cov (2 * n) 0 (2 * n) = r0m (1 / (n : ℝ)) / ((1 / (n : ℝ)) * rS2 (1 / (n : ℝ))) := by
  rw [cov_fast _ _ _ (by omega) (by omega)]; push_cast; exact cf0m n (npos n hn)
theorem cmm (n : ℕ) (hn : 1 ≤ n) :
    cov (2 * n) (2 * n) (2 * n) = rmm (1 / (n : ℝ)) / ((1 / (n : ℝ)) * rS2 (1 / (n : ℝ))) := by
  rw [cov_fast _ _ _ (by omega) (by omega)]; push_cast; exact cfmm n (npos n hn)
theorem c0k (n : ℕ) (hn : 1 ≤ n) :
    cov (2 * n) 0 n = r0k (1 / (n : ℝ)) / ((1 / (n : ℝ)) ^ 2 * rS2 (1 / (n : ℝ))) := by
  rw [cov_fast _ _ _ (by omega) (by omega)]; push_cast; exact cf0k n (npos n hn)
theorem ckm (n : ℕ) (hn : 1 ≤ n) :
    cov (2 * n) n (2 * n) = rkm (1 / (n : ℝ)) / ((1 / (n : ℝ)) ^ 2 * rS2 (1 / (n : ℝ))) := by
  rw [cov_fast _ _ _ (by omega) (by omega)]; push_cast; exact cfkm n (npos n hn)
theorem ckk (n : ℕ) (hn : 1 ≤ n) :
    cov (2 * n) n n = rkk (1 / (n : ℝ)) / ((1 / (n : ℝ)) ^ 3 * rS2 (1 / (n : ℝ))) := by
  rw [cov_fast _ _ _ (by omega) (by omega)]; push_cast; exact cfkk n (npos n hn)

noncomputable def rPa (x : ℝ) : ℝ := r00 x + x * rS2 x
noncomputable def rPd (x : ℝ) : ℝ := rmm x + x * rS2 x

theorem hden_id (x : ℝ) : rden x = rPa x * rPd x - r0m x ^ 2 := by
  simp only [rden, rPa, rPd, r00, rmm, r0m, rS2]; ring

theorem key (x : ℝ) (hx : 0 < x) :
    (r00 x / (x * rS2 x) + 1) * (rmm x / (x * rS2 x) + 1) - (r0m x / (x * rS2 x)) ^ 2 =
      rden x / (x * rS2 x) ^ 2 := by
  have hS : 0 < rS2 x := by unfold rS2; positivity
  rw [hden_id]; unfold rPa rPd; field_simp

noncomputable def Nl0 (x : ℝ) : ℝ := (rPd x - r0m x) * r00 x + (rPa x - r0m x) * r0m x
noncomputable def Ns0 (x : ℝ) : ℝ :=
  x * (rPa x + rPd x - 2 * r0m x) * (r00 x * rPd x - r0m x ^ 2) * rS2 x
noncomputable def Nln (x : ℝ) : ℝ := (rPd x - r0m x) * r0k x + (rPa x - r0m x) * rkm x
noncomputable def Nsn (x : ℝ) : ℝ := (rPa x + rPd x - 2 * r0m x) *
  (rkk x * rden x - (rPd x * r0k x ^ 2 - 2 * r0m x * r0k x * rkm x + rPa x * rkm x ^ 2))

theorem id1 (n : ℕ) (hn : 1 ≤ n) :
    (parameters (2 * n) 0).1 = Nl0 (1 / (n : ℝ)) / rden (1 / (n : ℝ)) := by
  simp only [parameters, pointLocation]
  rw [c00 n hn, c0m n hn, cmm n hn, key _ (by have := npos n hn; positivity)]
  have hx : 0 < 1 / (n : ℝ) := by have := npos n hn; positivity
  have hS : 0 < rS2 (1 / (n : ℝ)) := by unfold rS2; positivity
  have hd : 0 < rden (1 / (n : ℝ)) := by unfold rden; positivity
  generalize 1 / (n : ℝ) = x at hx hS hd ⊢
  unfold Nl0 rPa rPd
  field_simp

theorem id2 (n : ℕ) (hn : 1 ≤ n) :
    (parameters (2 * n) 0).2 = Ns0 (1 / (n : ℝ)) / rden (1 / (n : ℝ)) ^ 2 := by
  simp only [parameters, pointScaleSq]
  rw [c00 n hn, c0m n hn, cmm n hn, key _ (by have := npos n hn; positivity)]
  have hx : 0 < 1 / (n : ℝ) := by have := npos n hn; positivity
  have hS : 0 < rS2 (1 / (n : ℝ)) := by unfold rS2; positivity
  have hd : 0 < rden (1 / (n : ℝ)) := by unfold rden; positivity
  generalize 1 / (n : ℝ) = x at hx hS hd ⊢
  have hd' : rPa x * rPd x - r0m x ^ 2 ≠ 0 := by rw [← hden_id]; exact hd.ne'
  rw [hden_id]
  unfold Ns0 rPa rPd at *
  field_simp
  ring

theorem id3 (n : ℕ) (hn : 1 ≤ n) :
    (parameters (2 * n) n).1 / (2 * n : ℝ) = Nln (1 / (n : ℝ)) / (2 * rden (1 / (n : ℝ))) := by
  simp only [parameters, pointLocation]
  rw [c00 n hn, c0m n hn, cmm n hn, c0k n hn, ckm n hn,
    key _ (by have := npos n hn; positivity)]
  have hn' := npos n hn
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hS : 0 < rS2 (1 / (n : ℝ)) := by unfold rS2; positivity
  have hd : 0 < rden (1 / (n : ℝ)) := by unfold rden; positivity
  have e : (n : ℝ) = 1 / (1 / (n : ℝ)) := by field_simp
  rw [e]
  generalize 1 / (n : ℝ) = x at hx hS hd ⊢
  unfold Nln rPa rPd
  field_simp

theorem id4 (n : ℕ) (hn : 1 ≤ n) :
    (parameters (2 * n) n).2 / (2 * n : ℝ) ^ 2 =
      Nsn (1 / (n : ℝ)) / (4 * rden (1 / (n : ℝ)) ^ 2) := by
  simp only [parameters, pointScaleSq]
  rw [c00 n hn, c0m n hn, cmm n hn, c0k n hn, ckm n hn, ckk n hn,
    key _ (by have := npos n hn; positivity)]
  have hn' := npos n hn
  have hx : 0 < 1 / (n : ℝ) := by positivity
  have hS : 0 < rS2 (1 / (n : ℝ)) := by unfold rS2; positivity
  have hd : 0 < rden (1 / (n : ℝ)) := by unfold rden; positivity
  have e : (n : ℝ) = 1 / (1 / (n : ℝ)) := by field_simp
  rw [e]
  generalize 1 / (n : ℝ) = x at hx hS hd ⊢
  have hd' : rPa x * rPd x - r0m x ^ 2 ≠ 0 := by rw [← hden_id]; exact hd.ne'
  unfold Nsn
  rw [hden_id]
  unfold rPa rPd at *
  field_simp
  ring

theorem G_left (m i : ℕ) : G m (-1) i - (999 / 1000) * G m 0 i = 0 := by
  have hi : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  have h1 : (-1 : ℝ) ≤ i := by linarith
  simp only [G, min_eq_left h1, max_eq_right h1, min_eq_left hi, max_eq_right hi, L]
  ring

theorem G_right (m i : ℕ) (hi : i ≤ m) : G m m i - b * G m (m + 1) i = 0 := by
  have h1 : (i : ℝ) ≤ m := by exact_mod_cast hi
  have h2 : (i : ℝ) ≤ m + 1 := by linarith
  simp only [G, min_eq_right h1, max_eq_left h1, min_eq_right h2, max_eq_left h2, b, R]
  ring

theorem G_diff (m k i : ℕ) :
    2 * G m k i - G m (k - 1) i - G m (k + 1) i = if k = i then 1 else 0 := by
  have hS : (0 : ℝ) < m + L + R := by simp only [L, R]; positivity
  rcases lt_trichotomy k i with h | rfl | h
  · have h1 : (k : ℝ) + 1 ≤ i := by exact_mod_cast h
    rw [if_neg (ne_of_lt h)]
    simp only [G, min_eq_left (by linarith : (k : ℝ) ≤ i), max_eq_right (by linarith : (k : ℝ) ≤ i),
      min_eq_left (by linarith : (k : ℝ) - 1 ≤ i), max_eq_right (by linarith : (k : ℝ) - 1 ≤ i),
      min_eq_left h1, max_eq_right h1]
    field_simp
    ring
  · rw [if_pos rfl]
    simp only [G, min_self, max_self, min_eq_left (by linarith : (k : ℝ) - 1 ≤ k),
      max_eq_right (by linarith : (k : ℝ) - 1 ≤ k), min_eq_right (by linarith : (k : ℝ) ≤ k + 1),
      max_eq_left (by linarith : (k : ℝ) ≤ k + 1)]
    field_simp
    ring
  · have h1 : (i : ℝ) + 1 ≤ k := by exact_mod_cast h
    rw [if_neg (ne_of_gt h)]
    simp only [G, min_eq_right (by linarith : (i : ℝ) ≤ k), max_eq_left (by linarith : (i : ℝ) ≤ k),
      min_eq_right (by linarith : (i : ℝ) ≤ k - 1), max_eq_left (by linarith : (i : ℝ) ≤ k - 1),
      min_eq_right (by linarith : (i : ℝ) ≤ k + 1), max_eq_left (by linarith : (i : ℝ) ≤ k + 1)]
    field_simp
    ring

theorem pot_left (m : ℕ) (w : ℕ → ℝ) :
    potential m w (-1) - (999 / 1000) * potential m w 0 = 0 := by
  simp only [potential, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i _
  linear_combination (w i) * G_left m i

theorem pot_right (m : ℕ) (w : ℕ → ℝ) :
    potential m w m - b * potential m w (m + 1) = 0 := by
  simp only [potential, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_eq_zero
  intro i hi
  linear_combination (w i) * G_right m i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

theorem pot_diff (m k : ℕ) (hk : k ≤ m) (w : ℕ → ℝ) :
    2 * potential m w k - potential m w (k - 1) - potential m w (k + 1) = w k := by
  have h : ∀ i ∈ range (m + 1), 2 * (G m k i * w i) - G m (k - 1) i * w i - G m (k + 1) i * w i =
      if k = i then w i else 0 := by
    intro i _
    have := G_diff m k i
    split_ifs at this ⊢
    · linear_combination (w i) * this
    · linear_combination (w i) * this
  simp only [potential, Finset.mul_sum, ← Finset.sum_sub_distrib]
  rw [Finset.sum_congr rfl h, Finset.sum_ite_eq]
  simp [Nat.lt_succ_iff.2 hk]

theorem part1 : ∀ (m : ℕ) (z : ℕ → ℝ) (left right : ℝ),
      let u := recover m z left right
      (u (-1) - (999/1000 : ℝ)*u 0 = left) ∧ (u m-b*u (m+1) = right) ∧
      ∀ k : ℕ, k ≤ m → 2*u k-u (k-1)-u (k+1) = z k := by
  intro m z left right
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hb : b ≠ 0 := by simp only [b]; norm_num
  refine ⟨?_, ?_, ?_⟩
  · have h1 : ¬ ((-1 : ℝ) = m + 1) := by intro h; linarith
    have h2 : ¬ ((0 : ℝ) = -1) := by norm_num
    have h3 : ¬ ((0 : ℝ) = m + 1) := by intro h; linarith
    simp only [recover, h1, h2, h3, if_true, if_false]
    linarith [pot_left m (fun i => z i + (if i = 0 then left else 0) - (if i = m then right / b else 0))]
  · have h1 : ¬ ((m : ℝ) = -1) := by intro h; linarith
    have h2 : ¬ ((m : ℝ) = m + 1) := by intro h; linarith
    have h3 : ¬ ((m : ℝ) + 1 = -1) := by intro h; linarith
    simp only [recover, h1, h2, h3, if_true, if_false]
    have := pot_right m (fun i => z i + (if i = 0 then left else 0) - (if i = m then right / b else 0))
    have hdiv : b * (right / b) = right := mul_div_cancel₀ right hb
    linear_combination this + hdiv
  · intro k hk
    have hk' : (k : ℝ) ≤ m := by exact_mod_cast hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    have e1 : ((k : ℝ) - 1 = -1) ↔ k = 0 := by
      constructor
      · intro h; exact_mod_cast (by linarith : (k : ℝ) = 0)
      · intro h; subst h; simp
    have e2 : ((k : ℝ) + 1 = m + 1) ↔ k = m := by
      constructor
      · intro h; exact_mod_cast (by linarith : (k : ℝ) = m)
      · intro h; subst h; rfl
    have f1 : ¬ ((k : ℝ) = -1) := by intro h; linarith
    have f2 : ¬ ((k : ℝ) = m + 1) := by intro h; linarith
    have f3 : ¬ ((k : ℝ) - 1 = m + 1) := by intro h; linarith
    have f4 : ¬ ((k : ℝ) + 1 = -1) := by intro h; linarith
    have hp := pot_diff m k hk
      (fun i => z i + (if i = 0 then left else 0) - (if i = m then right / b else 0))
    simp only [recover, e1, e2, f1, f2, f3, f4, if_false] at hp ⊢
    split_ifs at hp ⊢ <;> linarith

theorem part3 (m : ℕ) (u v : ℕ → ℝ) : blend m u v (cov m) =
      (∑ i ∈ range (m+1), filtered m u i * filtered m v i) +
        filtered m u 0 * filtered m v 0 + filtered m u m * filtered m v m / b^2 := by
  have e0 : blend m u v (cov m) = ∑ k ∈ range (m+1), ∑ l ∈ range (m+1), u k * v l * cov m k l := by
    simp only [blend, Finset.mul_sum, mul_assoc]
  have e1 : (∑ i ∈ range (m+1), filtered m u i * filtered m v i) =
      ∑ k ∈ range (m+1), ∑ l ∈ range (m+1), u k * v l *
        ∑ i ∈ range (m+1), G m k i * G m l i := by
    simp only [filtered, Finset.sum_mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro k _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro l _
    rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro i _; ring
  have e2 : filtered m u 0 * filtered m v 0 =
      ∑ k ∈ range (m+1), ∑ l ∈ range (m+1), u k * v l * (G m k 0 * G m l 0) := by
    simp only [filtered, Finset.sum_mul_sum, Nat.cast_zero]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _; ring
  have e3 : filtered m u m * filtered m v m =
      ∑ k ∈ range (m+1), ∑ l ∈ range (m+1), u k * v l * (G m k m * G m l m) := by
    simp only [filtered, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro l _; ring
  rw [e0, e1, e2, e3, Finset.sum_div]
  simp only [Finset.sum_div, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _
  apply Finset.sum_congr rfl; intro l _
  simp only [cov]
  ring

theorem part5 : ∀ (N : ℕ) (y c : Fin N → ℝ) (A : Matrix (Fin N) (Fin N) ℝ) (r j s : ℝ),
      0 < s → (A+r • (1 : Matrix (Fin N) (Fin N) ℝ)).det ≠ 0 →
      filterParameters y (s*r) (s • A) (s • c) (s*j) = filterParameters y r A c j := by
  intro N y c A r j s hs hdet
  have hM : s • A + (s * r) • (1 : Matrix (Fin N) (Fin N) ℝ) =
      (Units.mk0 s hs.ne') • (A + r • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
    rw [Units.smul_mk0, smul_add, smul_smul]
  have hinv : (s • A + (s * r) • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ =
      s⁻¹ • (A + r • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹ := by
    rw [hM, Matrix.inv_smul' (A + r • (1 : Matrix (Fin N) (Fin N) ℝ)) (Units.mk0 s hs.ne')
      (isUnit_iff_ne_zero.2 hdet), Units.smul_def, Units.val_inv_eq_inv_val, Units.val_mk0]
  simp only [filterParameters, hinv, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_dotProduct,
    dotProduct_smul, smul_eq_mul]
  have hs' : s ≠ 0 := hs.ne'
  ext
  · simp only; field_simp
  · simp only; field_simp

theorem part6 : ∀ (N : ℕ) (y : Fin N → ℝ) (η j : ℕ → ℝ) (A : ℕ → Matrix (Fin N) (Fin N) ℝ)
      (c : ℕ → Fin N → ℝ) (A₀ : Matrix (Fin N) (Fin N) ℝ) (c₀ : Fin N → ℝ) (j₀ : ℝ),
      Tendsto η atTop (𝓝 0) → Tendsto A atTop (𝓝 A₀) → Tendsto c atTop (𝓝 c₀) →
      Tendsto j atTop (𝓝 j₀) → A₀.det ≠ 0 →
      Tendsto (fun n => filterParameters y (η n) (A n) (c n) (j n)) atTop
        (𝓝 (filterParameters y 0 A₀ c₀ j₀)) := by
  intro N y η j A c A₀ c₀ j₀ hη hA hc hj hdet
  let Φ : Matrix (Fin N) (Fin N) ℝ × (Fin N → ℝ) × ℝ → ℝ × ℝ := fun q =>
    (q.2.1 ⬝ᵥ (q.1 *ᵥ y), (y ⬝ᵥ (q.1 *ᵥ y)) * (q.2.2 - q.2.1 ⬝ᵥ (q.1 *ᵥ q.2.1)) / ((N : ℝ) - 1))
  have hΦ : Continuous Φ := by
    refine Continuous.prodMk ?_ ?_
    · exact continuous_snd.fst.dotProduct (continuous_fst.matrix_mulVec continuous_const)
    · refine Continuous.div_const (Continuous.mul ?_ ?_) _
      · exact continuous_const.dotProduct (continuous_fst.matrix_mulVec continuous_const)
      · exact continuous_snd.snd.sub (continuous_snd.fst.dotProduct
          (continuous_fst.matrix_mulVec continuous_snd.fst))
  have hM : Tendsto (fun n => A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)) atTop (𝓝 A₀) := by
    have := hA.add (hη.smul_const (1 : Matrix (Fin N) (Fin N) ℝ))
    simpa using this
  have hinv : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ))⁻¹) atTop
      (𝓝 A₀⁻¹) := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv']
    have h1 : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)).det) atTop
        (𝓝 A₀.det) := ((continuous_id.matrix_det).tendsto A₀).comp hM
    have h2 : Tendsto (fun n => (A n + η n • (1 : Matrix (Fin N) (Fin N) ℝ)).adjugate) atTop
        (𝓝 A₀.adjugate) := ((continuous_id.matrix_adjugate).tendsto A₀).comp hM
    exact (h1.inv₀ hdet).smul h2
  have hall := (hΦ.tendsto _).comp (hinv.prodMk_nhds (hc.prodMk_nhds hj))
  have e : filterParameters y 0 A₀ c₀ j₀ = Φ (A₀⁻¹, c₀, j₀) := by
    simp only [filterParameters, zero_smul, add_zero, Φ]
  rw [e]
  exact hall

end OMA.P47675

open OMA.P47675 OMA.S_mo_47675 Filter Matrix in
open scoped Topology Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_47675.main := by
  refine ⟨part1, fun m k l hkl hlm => cov_fast m k l hkl hlm, part3, ⟨?_, ?_, ?_, ?_⟩, part5, part6⟩
  · have h := tend (fun n => (parameters (2 * n) 0).1) Nl0 rden
      (by unfold Nl0 rPa rPd r00 r0m rmm rS2; fun_prop) (by unfold rden; fun_prop)
      (by norm_num [rden]) (fun n hn => id1 n hn)
    convert h using 2
    norm_num [Nl0, rPa, rPd, r00, r0m, rmm, rS2, rden]
  · have h := tend (fun n => (parameters (2 * n) 0).2) Ns0 (fun x => rden x ^ 2)
      (by unfold Ns0 rPa rPd r00 r0m rmm rS2; fun_prop) (by unfold rden; fun_prop)
      (by norm_num [rden]) (fun n hn => id2 n hn)
    convert h using 2
    simp [Ns0]
  · have h := tend (fun n => (parameters (2 * n) n).1 / (2 * n : ℝ)) Nln (fun x => 2 * rden x)
      (by unfold Nln rPa rPd r00 r0m rmm r0k rkm rS2; fun_prop) (by unfold rden; fun_prop)
      (by norm_num [rden]) (fun n hn => id3 n hn)
    convert h using 2
    norm_num [Nln, rPa, rPd, r00, r0m, rmm, r0k, rkm, rS2, rden, L, R]
  · have h := tend (fun n => (parameters (2 * n) n).2 / (2 * n : ℝ) ^ 2) Nsn
      (fun x => 4 * rden x ^ 2)
      (by unfold Nsn rPa rPd r00 r0m rmm r0k rkm rkk rS2 rden; fun_prop) (by unfold rden; fun_prop)
      (by norm_num [rden]) (fun n hn => id4 n hn)
    convert h using 2
    norm_num [Nsn, rPa, rPd, r00, r0m, rmm, r0k, rkm, rkk, rS2, rden, L, R]
