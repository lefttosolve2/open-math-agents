import OMAStatements.S_arxiv_2306_09842
import Mathlib

/-! Split the divisors `d` of `n p` according to whether `p ∣ d`. Those with `p ∣ d` are
`d = p e` with `e ∣ n` and contribute `φ(p) p^(k-1) σ(n)` (complete multiplicativity of
`ψ`, `φ` and of `d ↦ d^(k-1)`); those with `p ∤ d` are the divisors of `n` prime to `p`, and
contribute `ψ(p)` times the part of `σ(n)` over divisors prime to `p`. The remaining part of
`σ(n)`, over divisors divisible by `p`, is `φ(p) p^(k-1) σ(n/p)` when `p ∣ n` and `0` otherwise. -/

open OMA.S_arxiv_2306_09842

private theorem filter_dvd_eq (p M : ℕ) (hp : 0 < p) (hM : 0 < M) :
    (M * p).divisors.filter (p ∣ ·) =
      M.divisors.map ⟨(p * ·), fun _ _ h => Nat.eq_of_mul_eq_mul_left hp h⟩ := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_map, Function.Embedding.coeFn_mk]
  constructor
  · rintro ⟨⟨hd, -⟩, ⟨e, rfl⟩⟩
    refine ⟨e, ⟨?_, hM.ne'⟩, rfl⟩
    rw [mul_comm M p] at hd
    exact Nat.dvd_of_mul_dvd_mul_left hp hd
  · rintro ⟨e, ⟨he, -⟩, rfl⟩
    refine ⟨⟨?_, by positivity⟩, dvd_mul_right p e⟩
    rw [mul_comm M p]
    exact Nat.mul_dvd_mul_left p he

private theorem filter_ndvd_eq (p n : ℕ) (hp : p.Prime) (hn : 0 < n) :
    (n * p).divisors.filter (¬ p ∣ ·) = n.divisors.filter (¬ p ∣ ·) := by
  ext d
  simp only [Finset.mem_filter, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hd, -⟩, hpd⟩
    have hcop : Nat.Coprime d p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpd))
    exact ⟨⟨hcop.dvd_of_dvd_mul_right hd, hn.ne'⟩, hpd⟩
  · rintro ⟨⟨hd, -⟩, hpd⟩
    exact ⟨⟨dvd_mul_of_dvd_left hd p, by have := hp.pos; positivity⟩, hpd⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_2306_09842.main := by
  intro R _ ψ φ k n p hp hn
  have hp0 := hp.pos
  set F : ℕ → ℕ → R := fun N d => ψ (N / d) * φ d * (d : R) ^ (k - 1) with hF
  have hsig : ∀ N, sigma ψ φ k N = ∑ d ∈ N.divisors, F N d := fun N => rfl
  -- divisors of n p divisible by p
  have part1 : ∑ d ∈ (n * p).divisors.filter (p ∣ ·), F (n * p) d =
      φ p * (p : R) ^ (k - 1) * sigma ψ φ k n := by
    rw [filter_dvd_eq p n hp0 hn, Finset.sum_map, hsig, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e he => ?_
    show ψ (n * p / (p * e)) * φ (p * e) * ((p * e : ℕ) : R) ^ (k - 1) =
      φ p * (p : R) ^ (k - 1) * (ψ (n / e) * φ e * (e : R) ^ (k - 1))
    rw [show n * p / (p * e) = n / e from by
      rw [mul_comm n p]; exact Nat.mul_div_mul_left n e hp0]
    rw [map_mul, Nat.cast_mul, mul_pow]
    ring
  -- divisors of n p prime to p
  have part2 : ∑ d ∈ (n * p).divisors.filter (¬ p ∣ ·), F (n * p) d =
      ψ p * ∑ d ∈ n.divisors.filter (¬ p ∣ ·), F n d := by
    rw [filter_ndvd_eq p n hp hn, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := (Nat.mem_divisors.1 (Finset.mem_filter.1 hd).1).1
    simp only [hF]
    rw [show n * p / d = p * (n / d) from by
      rw [mul_comm n p, Nat.mul_div_assoc p hdn], map_mul]
    ring
  -- the part of σ(n) over divisors divisible by p
  have part3 : ∑ d ∈ n.divisors.filter (p ∣ ·), F n d =
      if p ∣ n then φ p * (p : R) ^ (k - 1) * sigma ψ φ k (n / p) else 0 := by
    split_ifs with hpn
    · obtain ⟨m, rfl⟩ := hpn
      have hm : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h | h
        · subst h; simp at hn
        · exact h
      rw [Nat.mul_div_cancel_left m hp0, mul_comm p m, filter_dvd_eq p m hp0 hm, Finset.sum_map,
        hsig, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e he => ?_
      show ψ (m * p / (p * e)) * φ (p * e) * ((p * e : ℕ) : R) ^ (k - 1) =
        φ p * (p : R) ^ (k - 1) * (ψ (m / e) * φ e * (e : R) ^ (k - 1))
      rw [show m * p / (p * e) = m / e from by
        rw [mul_comm m p]; exact Nat.mul_div_mul_left m e hp0]
      rw [map_mul, Nat.cast_mul, mul_pow]
      ring
    · refine Finset.sum_eq_zero fun d hd => ?_
      exfalso
      obtain ⟨hd, hpd⟩ := Finset.mem_filter.1 hd
      exact hpn (dvd_trans hpd (Nat.mem_divisors.1 hd).1)
  have hnp : sigma ψ φ k (n * p) = φ p * (p : R) ^ (k - 1) * sigma ψ φ k n +
      ψ p * ∑ d ∈ n.divisors.filter (¬ p ∣ ·), F n d := by
    rw [hsig, ← Finset.sum_filter_add_sum_filter_not _ (p ∣ ·), part1, part2]
  have hn' : sigma ψ φ k n = ∑ d ∈ n.divisors.filter (p ∣ ·), F n d +
      ∑ d ∈ n.divisors.filter (¬ p ∣ ·), F n d := by
    rw [hsig, Finset.sum_filter_add_sum_filter_not]
  rw [part3] at hn'
  rw [hnp]
  split_ifs with hpn
  · rw [if_pos hpn] at hn'
    linear_combination (-(ψ p)) * hn'
  · rw [if_neg hpn] at hn'
    linear_combination (-(ψ p)) * hn'
