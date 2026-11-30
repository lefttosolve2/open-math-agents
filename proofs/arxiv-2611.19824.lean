import OMAStatements.S_arxiv_2611_19824
import Mathlib

/-!
arxiv-2611.19824: comparable gaps stay comparable after taking `k`-th powers (Burgin–Yip,
arXiv 2611.19824, proof of Theorem 1.3): if `0 ≤ v ≤ u ≤ y ≤ x`, `0 ≤ C` and
`u - v ≤ C (x - y)`, then `u^k - v^k ≤ C (x^k - y^k)`.

Factor `a^k - b^k = S(a, b) (a - b)` with `S(a, b) = ∑_{i < k} a^i b^(k-1-i)`. Since
`0 ≤ u ≤ x` and `0 ≤ v ≤ y`, termwise `0 ≤ S(u, v) ≤ S(x, y)`, and `C (x - y) ≥ 0`, so
`u^k - v^k = S(u, v) (u - v) ≤ S(u, v) C (x - y) ≤ S(x, y) C (x - y) = C (x^k - y^k)`.

AI-assisted (Claude). Credit @timlantin.
-/

theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19824.main := by
  intro x y u v C k hv hvu huy hyx hC hgap
  have hu : 0 ≤ u := hv.trans hvu
  have hy : 0 ≤ y := hu.trans huy
  have hx : 0 ≤ x := hy.trans hyx
  have hS : ∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i) ≤
      ∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i) :=
    Finset.sum_le_sum fun i _ =>
      mul_le_mul (pow_le_pow_left₀ hu (huy.trans hyx) i)
        (pow_le_pow_left₀ hv (hvu.trans huy) _) (pow_nonneg hv _) (pow_nonneg hx _)
  have hS0 : 0 ≤ ∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i) :=
    Finset.sum_nonneg fun i _ => mul_nonneg (pow_nonneg hu _) (pow_nonneg hv _)
  have hD : 0 ≤ C * (x - y) := mul_nonneg hC (sub_nonneg.2 hyx)
  calc u ^ k - v ^ k
      = (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)) * (u - v) := (geom_sum₂_mul u v k).symm
    _ ≤ (∑ i ∈ Finset.range k, u ^ i * v ^ (k - 1 - i)) * (C * (x - y)) :=
        mul_le_mul_of_nonneg_left hgap hS0
    _ ≤ (∑ i ∈ Finset.range k, x ^ i * y ^ (k - 1 - i)) * (C * (x - y)) :=
        mul_le_mul_of_nonneg_right hS hD
    _ = C * (x ^ k - y ^ k) := by rw [← geom_sum₂_mul x y k]; ring
