import OMAReductions.R_oeis_a080262_R1_H1_R1_H2_R1

namespace OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H1

open Zsqrtd

private def gI : GaussianInt := ⟨0, 1⟩

private lemma re_gI_pow (k : ℕ) :
    (gI ^ k).re = if k % 4 = 0 then 1 else if k % 4 = 2 then -1 else 0 := by
  have h : gI ^ k = gI ^ (k % 4) := by
    conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, show gI ^ 4 = 1 by decide, one_pow, mul_one]
  rw [h]
  rcases (show k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 by omega) with h | h | h | h <;>
    rw [h] <;> decide

private lemma key_dvd (q j : ℕ) (hq : 3 ≤ q) (hj : 2 ≤ j) :
    2 ^ (padicValNat 2 (q.choose 2) + 1) ∣ 4 ^ (j - 1) * q.choose (2 * j) := by
  set v := padicValNat 2 (q.choose 2)
  obtain ⟨n, rfl⟩ : ∃ n, q = n + 2 := ⟨q - 2, by omega⟩
  obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
  have h1 := Nat.add_one_mul_choose_eq (n + 1) (2 * i + 1)
  have h2 := Nat.add_one_mul_choose_eq n (2 * i)
  have h3 := Nat.add_one_mul_choose_eq (n + 1) 1
  rw [Nat.choose_one_right] at h3
  have hid : (n + 2).choose (2 * i + 2) * (2 * i + 2) * (2 * i + 1) =
      2 * (n + 2).choose 2 * n.choose (2 * i) := by
    rw [← h1, mul_assoc, ← h2, ← mul_assoc, h3]; ring
  obtain ⟨s, o, ho, hso⟩ := Nat.exists_eq_two_pow_mul_odd (n := 2 * i + 2) (by omega)
  have hA : 2 ^ (v + 1) ∣ ((n + 2).choose (2 * i + 2) * 2 ^ s) * (o * (2 * i + 1)) := by
    rw [show ((n + 2).choose (2 * i + 2) * 2 ^ s) * (o * (2 * i + 1)) =
      (n + 2).choose (2 * i + 2) * (2 * i + 2) * (2 * i + 1) by rw [hso]; ring,
      hid, pow_succ', mul_assoc]
    exact mul_dvd_mul_left 2 (Dvd.dvd.mul_right pow_padicValNat_dvd _)
  have hC := (Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr (ho.mul ⟨i, rfl⟩))).dvd_of_dvd_mul_right hA
  have hlt : ∀ m, 2 ≤ m → 2 * m < 2 ^ (2 * m - 1) := fun m hm => by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ m _ ih => rw [show 2 * (m + 1) - 1 = (2 * m - 1) + 2 by omega, pow_add]; omega
  have hs : s ≤ 2 * i := by
    have := Nat.le_of_dvd (by omega) ⟨o, hso⟩
    have := hlt (i + 1) (by omega)
    by_contra hc
    have := Nat.pow_le_pow_right (by omega : 0 < 2) (show 2 * (i + 1) - 1 ≤ s by omega)
    omega
  rw [show 2 * (i + 1) = 2 * i + 2 by ring, mul_comm]
  exact hC.trans (mul_dvd_mul_left _ (by
    rw [show 4 ^ (i + 1 - 1) = 2 ^ (2 * i) by
      rw [show i + 1 - 1 = i by omega, show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
    exact pow_dvd_pow 2 hs))

theorem H1_holds : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H1 := by
  intro a c q hq hq2 ha2 ⟨k, hk⟩ _ hac
  have hq3 : 3 ≤ q := by have := hq.two_le; omega
  have hqo : Odd q := hq.odd_of_ne_two hq2
  set z : GaussianInt := ⟨a, 1⟩
  set zb : GaussianInt := ⟨a, -1⟩
  have hzz : z * zb = (c : GaussianInt) ^ q := by
    rw [← Nat.cast_pow, ← hac]; ext <;> simp [z, zb, sq]
  have hcop : IsCoprime z zb :=
    ⟨⟨a, -1 + 2 * (k : ℤ) ^ 2⟩, ⟨0, -2 * (k : ℤ) ^ 2⟩, by ext <;> simp [z, zb, hk] <;> ring⟩
  obtain ⟨d, u, hdu⟩ := exists_associated_pow_of_mul_eq_pow' hcop hzz
  have hu4 : (u : GaussianInt) ^ 4 = 1 := by
    have hn := (Zsqrtd.norm_eq_one_iff' (by norm_num) _).mpr u.isUnit
    generalize (u : GaussianInt) = x at hn ⊢
    rcases x with ⟨xr, xi⟩
    simp [Zsqrtd.norm_def] at hn
    have h1 : xr ≤ 1 ∧ -1 ≤ xr ∧ xi ≤ 1 ∧ -1 ≤ xi := by refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith
    rcases (show xr = -1 ∨ xr = 0 ∨ xr = 1 by omega) with rfl | rfl | rfl <;>
      rcases (show xi = -1 ∨ xi = 0 ∨ xi = 1 by omega) with rfl | rfl | rfl <;>
      first | decide | (exfalso; norm_num at hn)
  have hu : ((u : GaussianInt) ^ q) ^ q = u := by
    have hqq : (q * q) % 4 = 1 := by
      obtain ⟨r, rfl⟩ := hqo
      rcases (show (2 * r + 1) % 4 = 1 ∨ (2 * r + 1) % 4 = 3 by omega) with h | h <;>
        simp [Nat.mul_mod, h]
    rw [← pow_mul, ← Nat.mod_add_div (q * q) 4, hqq, pow_add, pow_mul, hu4, one_pow, mul_one, pow_one]
  set e := d * (u : GaussianInt) ^ q
  have hze : z = e ^ q := by rw [mul_pow, hu, hdu]
  have hdiv : e - star e ∣ z - zb := by
    rw [hze, show zb = (star e) ^ q by rw [← star_pow, ← hze]; ext <;> simp [z, zb]]
    exact sub_dvd_pow_sub_pow _ _ _
  obtain ⟨w, hw⟩ := hdiv
  have himw : e.im * w.re = 1 := by
    have := congrArg Zsqrtd.im hw
    simp [z, zb] at this; linarith
  have hβ : e.im = 1 ∨ e.im = -1 := Int.eq_one_or_neg_one_of_mul_eq_one himw
  have hb1 : e.im ^ 2 = 1 := by rcases hβ with h | h <;> rw [h] <;> norm_num
  have hnorm : (e.re ^ 2 + 1) ^ q = (a : ℤ) ^ 2 + 1 := by
    have h1 : Zsqrtd.norm z = (a : ℤ) ^ 2 + 1 := by simp [Zsqrtd.norm_def, z]; ring
    have h2 : Zsqrtd.norm e = e.re ^ 2 + 1 := by rw [Zsqrtd.norm_def]; nlinarith [hb1]
    rw [← h1, hze, ← h2]; exact (map_pow Zsqrtd.normMonoidHom e q).symm
  have hαe : Even e.re := by
    by_contra hodd
    obtain ⟨r, hr⟩ := Int.not_even_iff_odd.mp hodd
    have h2 : (2 : ℤ) ∣ (a : ℤ) ^ 2 + 1 :=
      hnorm ▸ Dvd.dvd.pow ⟨2 * r ^ 2 + 2 * r + 1, by rw [hr]; ring⟩ (by omega)
    obtain ⟨s, hs⟩ := h2
    have h1 : (2 : ℤ) ∣ 1 := ⟨s - 2 * (k : ℤ) ^ 2, by
      rw [show (a : ℤ) = k + k by exact_mod_cast hk] at hs; linarith⟩
    omega
  have hα0 : e.re ≠ 0 := by
    intro h0; rw [h0] at hnorm; simp at hnorm; nlinarith
  set t := -e.im * e.re
  obtain ⟨r, hr⟩ : Even t := hαe.mul_left (-e.im)
  have ht0 : t ≠ 0 := mul_ne_zero (by rcases hβ with h | h <;> rw [h] <;> norm_num) hα0
  have hz2 : z = ((e.im : GaussianInt) * gI) ^ q * (1 + (t : GaussianInt) * gI) ^ q := by
    rw [hze, ← mul_pow]; congr 1
    ext <;> simp [gI, t]
    linear_combination (-e.re) * hb1
  have hζ : (((e.im : GaussianInt) * gI) ^ q).re = 0 := by
    obtain ⟨m, hm⟩ := hqo
    have hsq : ((e.im : GaussianInt) * gI) ^ 2 = -1 := by
      rw [mul_pow, show gI ^ 2 = -1 by decide, ← Int.cast_pow, hb1]; simp
    rw [hm, pow_succ, pow_mul, hsq]
    rcases neg_one_pow_eq_or GaussianInt m with h | h <;> rw [h] <;> simp [gI]
  have him : z.im = 1 := rfl
  rw [hz2, Zsqrtd.im_mul, hζ, zero_mul, zero_add] at him
  set v := padicValNat 2 (q.choose 2)
  obtain ⟨m, rfl⟩ : ∃ m, q = m + 3 := ⟨q - 3, by omega⟩
  set S := ∑ i ∈ Finset.range (m + 1),
    t ^ (i + 3) * ((m + 3).choose (i + 3) : ℤ) * (gI ^ (i + 3)).re
  have hA : ((1 + (t : GaussianInt) * gI) ^ (m + 3)).re = S - t ^ 2 * ((m + 3).choose 2 : ℤ) + 1 := by
    rw [add_comm, add_pow]
    change (AddMonoidHom.mk' Zsqrtd.re Zsqrtd.re_add) _ = _
    rw [map_sum]
    simp only [AddMonoidHom.mk'_apply]
    have hterm : ∀ i, (((t : GaussianInt) * gI) ^ i * 1 ^ (m + 3 - i) * ((m + 3).choose i : GaussianInt)).re =
        t ^ i * ((m + 3).choose i : ℤ) * (gI ^ i).re := fun i => by
      rw [show ((t : GaussianInt) * gI) ^ i * 1 ^ (m + 3 - i) * ((m + 3).choose i : GaussianInt) =
        ((t ^ i * ((m + 3).choose i : ℤ) : ℤ) : GaussianInt) * gI ^ i by push_cast; ring, re_smul]
    rw [Finset.sum_congr rfl (fun i _ => hterm i),
      Finset.sum_range_succ', Finset.sum_range_succ', Finset.sum_range_succ']
    simp [re_gI_pow, S, show gI.re = 0 from rfl]; ring
  have hD : ((2 : ℤ) ^ (v + 1) * t ^ 2) ∣ S := by
    refine Finset.dvd_sum fun i _ => ?_
    set n := i + 3
    rcases Nat.even_or_odd n with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hkeyZ : ((2 : ℤ) ^ (v + 1)) ∣ (4 : ℤ) ^ (j - 1) * ((m + 3).choose (2 * j) : ℤ) := by
        exact_mod_cast key_dvd (m + 3) j (by omega) (by omega)
      have h5 := hkeyZ.trans (mul_dvd_mul_right (pow_dvd_pow_of_dvd (⟨r ^ 2, by rw [hr]; ring⟩ : (4 : ℤ) ∣ t ^ 2) (j - 1)) _)
      have e : t ^ n * ((m + 3).choose n : ℤ) * (gI ^ n).re =
          t ^ 2 * ((t ^ 2) ^ (j - 1) * ((m + 3).choose (2 * j) : ℤ)) * (gI ^ n).re := by
        have ht2j : t ^ (2 * j) = t ^ 2 * (t ^ 2) ^ (j - 1) := by
          rw [← pow_mul, ← pow_add]; congr 1; omega
        rw [show n = 2 * j by omega, ht2j]; ring
      rw [e, mul_comm ((2 : ℤ) ^ (v + 1)) (t ^ 2)]
      exact Dvd.dvd.mul_right (mul_dvd_mul_left _ h5) _
    · rw [re_gI_pow, if_neg (by omega), if_neg (by omega), mul_zero]
      exact dvd_zero _
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' him with ⟨_, h1⟩ | ⟨_, h1⟩
  · rw [hA] at h1
    rw [show S = t ^ 2 * ((m + 3).choose 2 : ℤ) by linarith, mul_comm ((2 : ℤ) ^ (v + 1)) (t ^ 2)] at hD
    exact pow_succ_padicValNat_not_dvd (n := (m + 3).choose 2) (Nat.choose_pos (by omega)).ne'
      (by exact_mod_cast (mul_dvd_mul_iff_left (pow_ne_zero 2 ht0)).mp hD)
  · rw [hA] at h1
    obtain ⟨w, hw⟩ := hD
    have : 4 ∣ S - t ^ 2 * ((m + 3).choose 2 : ℤ) :=
      ⟨2 ^ (v + 1) * r ^ 2 * w - r ^ 2 * ((m + 3).choose 2 : ℤ), by rw [hw, hr]; ring⟩
    omega

end OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a080262_R1_H1_R1_H2_R1.H1 :=
  OMA.P_oeis_a080262_R1_H1_R1_H2_R1_H1.H1_holds
