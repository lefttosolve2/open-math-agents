import OMAStatements.S_arxiv_2206_00075

open OMA.S_arxiv_2206_00075 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  set g := M.gcd N with hgdef
  have hgpos : (0 : ℤ) < g := by
    have : 0 < M.gcd N := Int.gcd_pos_of_ne_zero_left N hM.ne'
    exact_mod_cast this
  obtain ⟨M', hMe⟩ : (g : ℤ) ∣ M := Int.gcd_dvd_left M N
  obtain ⟨N', hNe⟩ : (g : ℤ) ∣ N := Int.gcd_dvd_right M N
  have hNg : N / (g : ℤ) = N' := by rw [hNe, Int.mul_ediv_cancel_left _ hgpos.ne']
  have hN'pos : 0 < N' := by
    by_contra hc; push Not at hc; nlinarith
  have hbez := Int.gcd_eq_gcd_ab M N
  have hcop : IsCoprime M' N' := by
    refine ⟨Int.gcdA M N, Int.gcdB M N, ?_⟩
    have h1 : (g : ℤ) * (Int.gcdA M N * M' + Int.gcdB M N * N') = (g : ℤ) * 1 := by
      have : ((M.gcd N : ℕ) : ℤ) = (g : ℤ) := rfl
      rw [this] at hbez
      linear_combination -hbez - Int.gcdA M N * hMe - Int.gcdB M N * hNe
    exact mul_left_cancel₀ hgpos.ne' h1
  constructor
  · rintro ⟨r, ⟨s, hs⟩, t⟩ ⟨r', ⟨s', hs'⟩, t'⟩ h
    simp only [content] at h
    rw [hNg] at hs hs'
    obtain ⟨hs1, hs2⟩ := hs
    obtain ⟨hs1', hs2'⟩ := hs'
    have hrr : (r : ℤ) = r' := by
      have hd : (g : ℤ) ∣ (r : ℤ) - r' :=
        ⟨M' * (s' - s) - N' * (t' - t), by
          linear_combination h + (s' - s) * hMe + (t - t') * hNe⟩
      have hr1 := r.isLt
      have hr2 := r'.isLt
      have := Int.eq_zero_of_abs_lt_dvd hd (by rw [abs_lt]; constructor <;> omega)
      linarith
    have hr : r = r' := Fin.ext (by exact_mod_cast hrr)
    have hmain : M' * (s - s') = N' * (t - t') := by
      have : (g : ℤ) * (M' * (s - s')) = (g : ℤ) * (N' * (t - t')) := by
        linear_combination h - hrr - (s - s') * hMe + (t - t') * hNe
      exact mul_left_cancel₀ hgpos.ne' this
    have hdvd : N' ∣ s - s' := by
      have : N' ∣ (s - s') * M' := ⟨t - t', by rw [mul_comm, hmain]⟩
      exact hcop.symm.dvd_of_dvd_mul_right this
    have hss : s = s' := by
      have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_lt]; constructor <;> omega)
      linarith
    have htt : t = t' := by
      subst hss
      have : N' * (t - t') = 0 := by rw [← hmain]; ring
      rcases mul_eq_zero.1 this with h0 | h0
      · omega
      · linarith
    subst hr hss htt
    rfl
  · intro z
    set r := z % (g : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ hgpos.ne'
    have hr1 : r < g := Int.emod_lt_of_pos _ hgpos
    set w := z / (g : ℤ)
    have hz : z = g * w + r := by have := Int.emod_add_mul_ediv z g; linarith
    obtain ⟨u, v, huv⟩ := hcop
    set q := (w * u - b) / N'
    have hmod : (w * u - b) % N' = (w * u - b) - N' * q := Int.emod_def _ _
    have hm0 : 0 ≤ (w * u - b) % N' := Int.emod_nonneg _ hN'pos.ne'
    have hm1 : (w * u - b) % N' < N' := Int.emod_lt_of_pos _ hN'pos
    set s := b + (w * u - b) % N'
    have hs : s ∈ Set.Ico b (b + N / (g : ℤ)) := by
      rw [hNg]; constructor <;> simp only [s] <;> omega
    refine ⟨⟨⟨r.toNat, by omega⟩, ⟨s, hs⟩, -w * v - M' * q⟩, ?_⟩
    simp only [content]
    have hrt : ((r.toNat : ℕ) : ℤ) = r := Int.toNat_of_nonneg hr0
    simp only [hrt]
    have hsdef : s = w * u - N' * q := by simp only [s]; rw [hmod]; ring
    linear_combination ((g : ℤ) * M') * hsdef + ((g : ℤ) * w) * huv - hz + s * hMe -
      (-w * v - M' * q) * hNe
