import OMAStatements.S_arxiv_2206_00075
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2206_00075.main := by
  intro M N b hMpos hNpos
  have hgpos : 0 < M.gcd N := Int.gcd_pos_of_ne_zero_left N hMpos.ne'
  obtain ⟨G, hG⟩ : ∃ G : ℤ, G = (M.gcd N : ℤ) := ⟨_, rfl⟩
  have hGpos : 0 < G := by rw [hG]; exact_mod_cast hgpos
  obtain ⟨M', hM⟩ : G ∣ M := by rw [hG]; exact Int.gcd_dvd_left ..
  obtain ⟨N', hN⟩ : G ∣ N := by rw [hG]; exact Int.gcd_dvd_right ..
  have hNdiv : N / (M.gcd N : ℤ) = N' := by
    rw [← hG, hN, Int.mul_ediv_cancel_left _ hGpos.ne']
  have hN'pos : 0 < N' := by
    by_contra h
    have h' : N' ≤ 0 := not_lt.1 h
    nlinarith
  obtain ⟨u, v, hbez⟩ : ∃ u v : ℤ, M' * u + N' * v = 1 := by
    refine ⟨Int.gcdA M N, Int.gcdB M N, ?_⟩
    have h1 := Int.gcd_eq_gcd_ab M N
    rw [← hG] at h1
    have h2 : G * (M' * Int.gcdA M N + N' * Int.gcdB M N) = G * 1 := by
      linear_combination -h1 - Int.gcdA M N * hM - Int.gcdB M N * hN
    exact mul_left_cancel₀ hGpos.ne' h2
  constructor
  · rintro ⟨r, ⟨j, hj⟩, k⟩ ⟨r', ⟨j', hj'⟩, k'⟩ h
    simp only [OMA.S_arxiv_2206_00075.content] at h
    have hjb : b ≤ j ∧ j < b + N' := by rw [← hNdiv]; exact hj
    have hjb' : b ≤ j' ∧ j' < b + N' := by rw [← hNdiv]; exact hj'
    have hr : ((r : ℕ) : ℤ) < G := by rw [hG]; exact_mod_cast r.2
    have hr' : ((r' : ℕ) : ℤ) < G := by rw [hG]; exact_mod_cast r'.2
    have hr0 : (0 : ℤ) ≤ ((r : ℕ) : ℤ) := Int.natCast_nonneg _
    have hr0' : (0 : ℤ) ≤ ((r' : ℕ) : ℤ) := Int.natCast_nonneg _
    have e1 : ((r : ℕ) : ℤ) - ((r' : ℕ) : ℤ) = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := G)
      · exact ⟨N' * (k - k') - M' * (j - j'),
          by linear_combination h + (k - k') * hN - (j - j') * hM⟩
      · rw [abs_lt]; constructor <;> linarith
    have e2 : M' * (j - j') = N' * (k - k') := by
      apply mul_left_cancel₀ hGpos.ne'
      linear_combination h - e1 - (j - j') * hM + (k - k') * hN
    have e3 : j - j' = 0 := by
      apply Int.eq_zero_of_abs_lt_dvd (m := N')
      · have hc : IsCoprime N' M' := ⟨v, u, by linarith⟩
        exact hc.dvd_of_dvd_mul_left ⟨k - k', by linear_combination e2⟩
      · rw [abs_lt]; constructor <;> linarith [hjb.1, hjb.2, hjb'.1, hjb'.2]
    have e4 : k - k' = 0 := by
      have h5 : N' * (k - k') = 0 := by rw [← e2, e3, mul_zero]
      rcases mul_eq_zero.1 h5 with h0 | h0
      · exact absurd h0 hN'pos.ne'
      · exact h0
    have er : r = r' := Fin.ext (by exact_mod_cast sub_eq_zero.1 e1)
    have ej : j = j' := sub_eq_zero.1 e3
    have ek : k = k' := sub_eq_zero.1 e4
    subst er ej ek
    rfl
  · intro n
    have hr0 : 0 ≤ n % G := Int.emod_nonneg n hGpos.ne'
    have hr1 : n % G < G := Int.emod_lt_of_pos n hGpos
    obtain ⟨q, hq⟩ : ∃ q : ℤ, q = n / G := ⟨_, rfl⟩
    have hdiv : n % G + G * q = n := by rw [hq]; exact Int.emod_add_mul_ediv n G
    obtain ⟨t, ht⟩ : ∃ t : ℤ, t = (u * q - b) / N' := ⟨_, rfl⟩
    have hj0 : 0 ≤ (u * q - b) % N' := Int.emod_nonneg _ hN'pos.ne'
    have hj1 : (u * q - b) % N' < N' := Int.emod_lt_of_pos _ hN'pos
    have hjdiv : (u * q - b) % N' + N' * t = u * q - b := by
      rw [ht]; exact Int.emod_add_mul_ediv _ _
    have hjmem : u * q - N' * t ∈ Set.Ico b (b + N / (M.gcd N : ℤ)) := by
      rw [hNdiv, Set.mem_Ico]; constructor <;> linarith
    have hfin : (n % G).toNat < M.gcd N := by
      have h3 : ((n % G).toNat : ℤ) < (M.gcd N : ℤ) := by
        rw [Int.toNat_of_nonneg hr0, ← hG]; exact hr1
      exact_mod_cast h3
    refine ⟨((⟨(n % G).toNat, hfin⟩, ⟨u * q - N' * t, hjmem⟩, -(v * q) - M' * t) :
      Fin (M.gcd N) × Set.Ico b (b + N / (M.gcd N : ℤ)) × ℤ), ?_⟩
    simp only [OMA.S_arxiv_2206_00075.content]
    rw [Int.toNat_of_nonneg hr0]
    linear_combination hdiv + (G * q) * hbez + (u * q - N' * t) * hM + (v * q + M' * t) * hN
