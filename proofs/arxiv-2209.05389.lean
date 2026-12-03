import OMAStatements.S_arxiv_2209_05389
import Mathlib

/-!
Pure algebra. Subtracting `N` times the first identity from the Pohozaev identity gives (i);
substituting `A = λC + D - B` into (i) gives (ii). The numerator and denominator of `k` are
positive by the two bounds on `q`. Finally `1 + k = 2s(q-2)/den` with `den = 2N - (N-2s)q`,
and (ii) gives `D = q(2(1+s)B - 2sλC)/den`, which turns (iv) into a field identity; (v) follows.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2209_05389.main := by
  intro N s q lam A B C D hN hs _ h1 h2 _ hB hC hD0 H1 H2
  have hNr : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  have h4 : 0 < 4 * s / (N : ℝ) := by positivity
  have hq2 : 2 < q := by linarith
  have hq : 0 < q := by linarith
  have hqi : q * q⁻¹ = 1 := mul_inv_cancel₀ hq.ne'
  have hden : 0 < 2 * (N : ℝ) - (N - 2 * s) * q := by linarith
  have hden' : 2 * (N : ℝ) - (N - 2 * s) * q ≠ 0 := hden.ne'
  have hs' : s ≠ 0 := hs.ne'
  have hq' : q ≠ 0 := hq.ne'
  have hi : s * A = B + (q - 2) / (2 * q) * N * D := by
    linear_combination (-1 / 2 : ℝ) * H2 + ((N : ℝ) / 2) * H1 - ((N : ℝ) * D / 2) * hqi
  have hii : 2 * (1 + s) * B - 2 * s * lam * C = (2 * N / q - (N - 2 * s)) * D := by
    linear_combination (-2 : ℝ) * hi + 2 * s * H1 - (N : ℝ) * D * hqi
  have hnum : 0 < (q - 2) * N - 4 * s := by
    have := (div_lt_iff₀ hNpos).mp (show 4 * s / (N : ℝ) < q - 2 by linarith)
    linarith
  have hk : 0 < OMA.S_arxiv_2209_05389.kexp N s q := div_pos hnum hden
  have hk1 : 1 + OMA.S_arxiv_2209_05389.kexp N s q = 2 * s * (q - 2) / (2 * N - (N - 2 * s) * q) := by
    unfold OMA.S_arxiv_2209_05389.kexp
    rw [eq_div_iff hden', add_mul, div_mul_cancel₀ _ hden']
    ring
  have hD : D = q * (2 * (1 + s) * B - 2 * s * lam * C) / (2 * N - (N - 2 * s) * q) := by
    rw [eq_div_iff hden']
    linear_combination (-q) * hii - 2 * (N : ℝ) * D * hqi
  have hA : A = lam * C + D - B := by linarith
  have hiv : OMA.S_arxiv_2209_05389.Φ lam q A B C D = (1 + s) / (2 * s) * (1 + OMA.S_arxiv_2209_05389.kexp N s q) * B - (1 + OMA.S_arxiv_2209_05389.kexp N s q) * lam / 2 * C := by
    rw [hk1]
    unfold OMA.S_arxiv_2209_05389.Φ
    rw [hA, hD]
    field_simp
    ring
  refine ⟨hi, hii, hk, hiv, ?_⟩
  rw [hiv]
  have : 0 ≤ (1 + s) / (2 * s) * (1 + OMA.S_arxiv_2209_05389.kexp N s q) * B :=
    mul_nonneg (mul_nonneg (div_nonneg (by linarith) (by linarith)) (by linarith)) hB
  linarith
