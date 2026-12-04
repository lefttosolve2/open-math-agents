import OMAStatements.S_arxiv_2206_00075
import Mathlib

lemma zero_of_mul_lt {G t : ℤ} (hG : 0 < G) (h1 : -G < G * t) (h2 : G * t < G) : t = 0 := by
  rcases lt_trichotomy t 0 with h | h | h
  · have : t ≤ -1 := by omega
    nlinarith
  · exact h
  · have : 1 ≤ t := by omega
    nlinarith

open OMA.S_arxiv_2206_00075 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  set g : ℕ := M.gcd N with hg
  have hgpos : 0 < g := Int.gcd_pos_of_ne_zero_left _ hM.ne'
  have hG : (0 : ℤ) < g := by exact_mod_cast hgpos
  obtain ⟨M', hM'⟩ : (g : ℤ) ∣ M := Int.gcd_dvd_left M N
  obtain ⟨N', hN'⟩ : (g : ℤ) ∣ N := Int.gcd_dvd_right M N
  have hNd : N / (g : ℤ) = N' := by rw [hN', Int.mul_ediv_cancel_left _ hG.ne']
  have hN'pos : 0 < N' := by
    by_contra h; push Not at h; nlinarith
  have hcop : Int.gcd M' N' = 1 := by
    have := Int.gcd_div_gcd_div_gcd (i := M) (j := N) hgpos
    rw [← hg, hM', hN', Int.mul_ediv_cancel_left _ hG.ne', Int.mul_ediv_cancel_left _ hG.ne'] at this
    exact this
  constructor
  · rintro ⟨r, ⟨s, hs⟩, k⟩ ⟨r', ⟨s', hs'⟩, k'⟩ h
    simp only [content] at h
    rw [hNd] at hs hs'
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨hs1', hs2'⟩ := hs'
    have hr : (r.val : ℤ) = r'.val := by
      have e : (r.val : ℤ) - r'.val = (g : ℤ) * (N' * (k - k') - M' * (s - s')) := by
        linear_combination h - (s - s') * hM' + (k - k') * hN'
      have hr1 : (r.val : ℤ) < g := by exact_mod_cast r.isLt
      have hr2 : (r'.val : ℤ) < g := by exact_mod_cast r'.isLt
      have := zero_of_mul_lt hG (by rw [← e]; omega) (by rw [← e]; omega)
      rw [this, mul_zero] at e
      linarith
    have hrr : r = r' := Fin.ext (by exact_mod_cast hr)
    subst hrr
    have e2 : M' * (s - s') = N' * (k - k') := by
      have : (g : ℤ) * (M' * (s - s')) = (g : ℤ) * (N' * (k - k')) := by
        linear_combination h - (s - s') * hM' + (k - k') * hN'
      exact mul_left_cancel₀ hG.ne' this
    have hdvd : N' ∣ s - s' := by
      have : N' ∣ M' * (s - s') := ⟨k - k', e2⟩
      exact Int.dvd_of_dvd_mul_right_of_gcd_one this (by rw [Int.gcd_comm]; exact hcop)
    obtain ⟨t, ht⟩ := hdvd
    have ht0 := zero_of_mul_lt hN'pos (by rw [← ht]; omega) (by rw [← ht]; omega)
    rw [ht0, mul_zero, sub_eq_zero] at ht
    subst ht
    have hk : k = k' := by
      rw [sub_self, mul_zero] at e2
      rcases mul_eq_zero.mp e2.symm with h0 | h0
      · omega
      · linarith
    subst hk
    rfl
  · intro z
    set r := z % (g : ℤ) with hr
    set q := z / (g : ℤ) with hq
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hG.ne'
    have hrg : r < g := Int.emod_lt_of_pos _ hG
    have hz : z = r + g * q := (Int.emod_add_mul_ediv z g).symm
    have hbez : (g : ℤ) = M * M.gcdA N + N * M.gcdB N := Int.gcd_eq_gcd_ab M N
    set s0 := M.gcdA N * q
    set k0 := -(M.gcdB N * q)
    set T := (s0 - b) / N'
    have hrnat : r.toNat < g := by omega
    refine ⟨⟨⟨r.toNat, hrnat⟩, ⟨s0 - N' * T, ?_⟩, k0 - M' * T⟩, ?_⟩
    · rw [hNd]
      have h1 := Int.emod_nonneg (s0 - b) hN'pos.ne'
      have h2 := Int.emod_lt_of_pos (s0 - b) hN'pos
      have h3 := Int.emod_add_mul_ediv (s0 - b) N'
      constructor <;> nlinarith
    · simp only [content]
      rw [Int.toNat_of_nonneg hr0]
      rw [hz]
      have : M * (s0 - N' * T) - N * (k0 - M' * T) = g * q := by
        simp only [s0, k0]
        linear_combination (-q) * hbez - N' * T * hM' + M' * T * hN'
      linarith
