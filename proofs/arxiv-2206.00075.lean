import OMAStatements.S_arxiv_2206_00075

namespace OMA.X_arxiv_2206_00075
open OMA.S_arxiv_2206_00075

theorem key (M N : ℤ) (hM : 0 < M) (hN : 0 < N) :
    0 < (M.gcd N : ℤ) ∧ M = (M.gcd N : ℤ) * (M / (M.gcd N : ℤ)) ∧
    N = (M.gcd N : ℤ) * (N / (M.gcd N : ℤ)) ∧ 0 < N / (M.gcd N : ℤ) ∧
    IsCoprime (M / (M.gcd N : ℤ)) (N / (M.gcd N : ℤ)) := by
  have hk : 0 < (M.gcd N : ℤ) := by
    have := Int.gcd_pos_of_ne_zero_left N hM.ne'
    exact_mod_cast this
  have hdM : (M.gcd N : ℤ) ∣ M := Int.gcd_dvd_left M N
  have hdN : (M.gcd N : ℤ) ∣ N := Int.gcd_dvd_right M N
  refine ⟨hk, (Int.mul_ediv_cancel' hdM).symm, (Int.mul_ediv_cancel' hdN).symm,
    Int.ediv_pos_of_pos_of_dvd hN hk.le hdN, ?_⟩
  rw [Int.isCoprime_iff_gcd_eq_one]
  exact Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left N hM.ne')

end OMA.X_arxiv_2206_00075

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hM hN
  obtain ⟨hk, hMk, hNk, hN', hcop⟩ := OMA.X_arxiv_2206_00075.key M N hM hN
  set k : ℤ := (M.gcd N : ℤ) with hkdef
  set M' := M / k
  set N' := N / k
  constructor
  · rintro ⟨i, ⟨y, hy⟩, x⟩ ⟨i', ⟨y', hy'⟩, x'⟩ h
    simp only [OMA.S_arxiv_2206_00075.content] at h
    have hi : (i : ℤ) = (i' : ℤ) := by
      have hd : k ∣ ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) := by
        refine ⟨-(M' * (y - y') - N' * (x - x')), ?_⟩
        have : ((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ) = -(M * (y - y') - N * (x - x')) := by linarith
        rw [this, hMk, hNk]; ring
      have hlt : |((i : ℕ) : ℤ) - ((i' : ℕ) : ℤ)| < k := by
        have h1 : ((i : ℕ) : ℤ) < k := by have := i.2; rw [hkdef]; exact_mod_cast this
        have h2 : ((i' : ℕ) : ℤ) < k := by have := i'.2; rw [hkdef]; exact_mod_cast this
        rw [abs_lt]; constructor <;> omega
      have := Int.eq_zero_of_abs_lt_dvd hd hlt
      omega
    have hii : i = i' := by
      apply Fin.ext; exact_mod_cast hi
    subst hii
    have h2 : M' * (y - y') = N' * (x - x') := by
      have h3 : k * (M' * (y - y')) = k * (N' * (x - x')) := by
        have : M * (y - y') = N * (x - x') := by linarith
        rw [hMk, hNk] at this; linarith
      exact mul_left_cancel₀ hk.ne' h3
    have hdy : N' ∣ y - y' := by
      have : N' ∣ M' * (y - y') := ⟨x - x', h2⟩
      exact hcop.symm.dvd_of_dvd_mul_left this
    have hyy : y = y' := by
      have hlt : |y - y'| < N' := by
        simp only [Set.mem_Ico] at hy hy'
        rw [abs_lt]; constructor <;> linarith
      have := Int.eq_zero_of_abs_lt_dvd hdy hlt
      omega
    subst hyy
    have hxx : x = x' := by
      have : N' * (x - x') = 0 := by rw [← h2]; ring
      rcases mul_eq_zero.mp this with h | h
      · omega
      · omega
    subst hxx
    rfl
  · intro z
    obtain ⟨u, v, huv⟩ := hcop
    have hkne : (M.gcd N) ≠ 0 := by
      intro h0; rw [hkdef, h0] at hk; simp at hk
    let i : Fin (M.gcd N) := ⟨(z % k).toNat, by
      have h1 : z % k < k := Int.emod_lt_of_pos z hk
      have h0 : 0 ≤ z % k := Int.emod_nonneg z hk.ne'
      have : ((z % k).toNat : ℤ) < (M.gcd N : ℤ) := by rw [Int.toNat_of_nonneg h0]; exact h1
      exact_mod_cast this⟩
    have hi : ((i : ℕ) : ℤ) = z % k := Int.toNat_of_nonneg (Int.emod_nonneg z hk.ne')
    set w := z / k with hw
    have hz : z = z % k + k * w := (Int.emod_add_mul_ediv z k).symm
    set y0 := w * u
    set y := b + (y0 - b) % N'
    have hyr : y ∈ Set.Ico b (b + N / k) := by
      have h0 : 0 ≤ (y0 - b) % N' := Int.emod_nonneg _ hN'.ne'
      have h1 : (y0 - b) % N' < N' := Int.emod_lt_of_pos _ hN'
      simp only [Set.mem_Ico]; constructor <;> linarith
    have hdiv : N' ∣ M' * y - w := by
      have e1 : y = y0 - N' * ((y0 - b) / N') := by
        have := Int.emod_add_mul_ediv (y0 - b) N'
        simp only [y]; linarith
      refine ⟨M' * (-((y0 - b) / N')) - w * v, ?_⟩
      rw [e1]
      have : M' * y0 - w = - (w * v * N') := by
        simp only [y0]
        have : u * M' = 1 - v * N' := by linarith
        linear_combination w * this
      linear_combination this
    obtain ⟨x, hx⟩ := hdiv
    refine ⟨(i, ⟨y, hyr⟩, x), ?_⟩
    simp only [OMA.S_arxiv_2206_00075.content]
    rw [hi]
    have : M * y - N * x = k * w := by
      rw [hMk, hNk]
      have : M' * y - N' * x = w := by linarith
      linear_combination k * this
    linarith
