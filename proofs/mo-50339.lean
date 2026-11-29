import OMAStatements.S_mo_50339
import Mathlib

namespace OMA.P_mo_50339
open Polynomial Finset

/-- Split a sum over `range (2 * N)` into its even and odd terms. -/
lemma sum_parity {M : Type} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ k ∈ range (2 * N), f k = ∑ j ∈ range N, f (2 * j) + ∑ j ∈ range N, f (2 * j + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2 * (N + 1) = 2 * N + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih,
      sum_range_succ (fun j => f (2 * j)), sum_range_succ (fun j => f (2 * j + 1))]
    abel

/-- Binomial expansion of `(1 + t i) ^ n`, sorted into real and imaginary parts. -/
lemma expand (t : ℝ) (n : ℕ) :
    ((1 : ℂ) + (t : ℂ) * Complex.I) ^ n
      = ((∑ j ∈ range (n + 1), (-1) ^ j * (n.choose (2 * j) : ℝ) * (t ^ 2) ^ j : ℝ) : ℂ)
        + (((∑ j ∈ range (n + 1), (-1) ^ j * (n.choose (2 * j + 1) : ℝ) * (t ^ 2) ^ j) * t : ℝ) : ℂ)
          * Complex.I := by
  have hext : ∑ k ∈ range (n + 1), ((t : ℂ) * Complex.I) ^ k * 1 ^ (n - k) * (n.choose k : ℂ)
      = ∑ k ∈ range (2 * (n + 1)),
          ((t : ℂ) * Complex.I) ^ k * 1 ^ (n - k) * (n.choose k : ℂ) := by
    apply sum_subset
    · intro k hk
      simp only [mem_range] at hk ⊢
      omega
    · intro k _ hk
      simp only [mem_range, not_lt] at hk
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
  rw [add_comm, add_pow, hext, sum_parity]
  push_cast
  rw [sum_mul, sum_mul]
  congr 1
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, pow_mul Complex.I, Complex.I_sq, one_pow]
    ring
  · refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, pow_succ Complex.I, pow_mul Complex.I, Complex.I_sq, one_pow]
    ring

/-- De Moivre's formula, divided through by a power of the cosine. -/
lemma demoivre (θ : ℝ) (hc : Real.cos θ ≠ 0) (n : ℕ) :
    ((Real.cos θ ^ n : ℝ) : ℂ) * ((1 : ℂ) + (Real.tan θ : ℂ) * Complex.I) ^ n
      = ((Real.cos (n * θ) : ℝ) : ℂ) + ((Real.sin (n * θ) : ℝ) : ℂ) * Complex.I := by
  have hc' : (Real.cos θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hc
  have h1 : (Real.cos θ : ℂ) * ((1 : ℂ) + (Real.tan θ : ℂ) * Complex.I)
      = Complex.cos θ + Complex.sin θ * Complex.I := by
    rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    field_simp
  rw [Complex.ofReal_pow, ← mul_pow, h1, Complex.cos_add_sin_mul_I_pow]
  simp

lemma re_aux (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).re = a := by simp

lemma im_aux (a b : ℝ) : ((a : ℂ) + (b : ℂ) * Complex.I).im = b := by simp

/-- `cos (n θ)` as `cos θ ^ n` times a polynomial in `tan θ ^ 2`. -/
lemma cos_formula (θ : ℝ) (hc : Real.cos θ ≠ 0) (n : ℕ) :
    Real.cos θ ^ n *
        ∑ j ∈ range (n + 1), (-1) ^ j * (n.choose (2 * j) : ℝ) * (Real.tan θ ^ 2) ^ j
      = Real.cos (n * θ) := by
  have h := demoivre θ hc n
  rw [expand] at h
  have h2 := congrArg Complex.re h
  rw [Complex.re_ofReal_mul, re_aux, re_aux] at h2
  exact h2

/-- `sin (n θ)` as `cos θ ^ n * tan θ` times a polynomial in `tan θ ^ 2`. -/
lemma sin_formula (θ : ℝ) (hc : Real.cos θ ≠ 0) (n : ℕ) :
    Real.cos θ ^ n *
        ((∑ j ∈ range (n + 1), (-1) ^ j * (n.choose (2 * j + 1) : ℝ) * (Real.tan θ ^ 2) ^ j)
          * Real.tan θ)
      = Real.sin (n * θ) := by
  have h := demoivre θ hc n
  rw [expand] at h
  have h2 := congrArg Complex.im h
  rw [Complex.im_ofReal_mul, im_aux, im_aux] at h2
  exact h2

lemma esymm_cons_succ (a : ℝ) (s : Multiset ℝ) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  simp [Multiset.esymm, Multiset.powersetCard_cons, Multiset.sum_map_mul_left]

lemma esymm_one_eq (s : Multiset ℝ) : s.esymm 1 = s.sum := by
  simp [Multiset.esymm, Multiset.powersetCard_one]

/-- Newton's identity in degree two: the sum of squares is `e₁ ^ 2 - 2 e₂`. -/
lemma sq_sum (s : Multiset ℝ) :
    (s.map (fun x => x ^ 2)).sum = s.sum ^ 2 - 2 * s.esymm 2 := by
  induction s using Multiset.induction_on with
  | empty => simp [Multiset.esymm, Multiset.powersetCard_zero_right]
  | cons a s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.sum_cons, esymm_cons_succ a s 1,
      esymm_one_eq]
    ring

/-- A nonzero polynomial of degree `m` with `m` distinct known roots has exactly those roots. -/
lemma roots_eq (p : ℝ[X]) (hp : p ≠ 0) (m : ℕ) (hdeg : p.natDegree = m) (r : ℕ → ℝ)
    (hinj : ∀ x ∈ Icc 1 m, ∀ y ∈ Icc 1 m, r x = r y → x = y)
    (hroot : ∀ k ∈ Icc 1 m, p.eval (r k) = 0) :
    p.roots = (Icc 1 m).val.map r := by
  symm
  apply Multiset.eq_of_le_of_card_le
  · rw [Multiset.le_iff_subset (Multiset.Nodup.map_on
      (fun x hx y hy => hinj x (Finset.mem_def.2 hx) y (Finset.mem_def.2 hy)) (Icc 1 m).nodup)]
    intro x hx
    rw [Multiset.mem_map] at hx
    obtain ⟨k, hk, rfl⟩ := hx
    rw [mem_roots hp]
    exact hroot k (Finset.mem_def.2 hk)
  · calc Multiset.card p.roots ≤ p.natDegree := p.card_roots'
      _ = Multiset.card ((Icc 1 m).val.map r) := by simp [hdeg]

/-- Vieta for a polynomial `∑ a j X ^ j` of degree `m` whose roots are `r 1, ..., r m`. -/
lemma vieta (a : ℕ → ℝ) (N m : ℕ) (hmN : m ≤ N) (ham : a m ≠ 0) (hzero : ∀ i, m < i → a i = 0)
    (r : ℕ → ℝ) (hinj : ∀ x ∈ Icc 1 m, ∀ y ∈ Icc 1 m, r x = r y → x = y)
    (hroot : ∀ k ∈ Icc 1 m, ∑ j ∈ range (N + 1), a j * r k ^ j = 0) :
    (∀ m', m = m' + 1 → a m * ∑ k ∈ Icc 1 m, r k = - a m') ∧
    (∀ m', m = m' + 2 →
      a m * ∑ k ∈ Icc 1 m, r k ^ 2 = a m * (∑ k ∈ Icc 1 m, r k) ^ 2 - 2 * a m') := by
  obtain ⟨p, hp⟩ : ∃ p : ℝ[X], p = ∑ j ∈ range (N + 1), C (a j) * X ^ j := ⟨_, rfl⟩
  have hcoeff : ∀ i, p.coeff i = if i ≤ N then a i else 0 := by
    intro i
    simp [hp]
  have hcm : p.coeff m = a m := by rw [hcoeff, if_pos hmN]
  have hdeg : p.natDegree = m := by
    apply le_antisymm
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro i hi
      rw [hcoeff]
      split_ifs
      · exact hzero i hi
      · rfl
    · exact le_natDegree_of_ne_zero (by rw [hcm]; exact ham)
  have hp0 : p ≠ 0 := by
    intro h
    rw [h] at hcm
    simp at hcm
    exact ham hcm.symm
  have hlead : p.leadingCoeff = a m := by rw [leadingCoeff, hdeg, hcm]
  have hroots : p.roots = (Icc 1 m).val.map r := by
    apply roots_eq p hp0 m hdeg r hinj
    intro k hk
    rw [hp, eval_finsetSum]
    simpa using hroot k hk
  have hcard : Multiset.card p.roots = p.natDegree := by
    rw [hroots, hdeg]
    simp
  have hsum : p.roots.sum = ∑ k ∈ Icc 1 m, r k := by rw [hroots]; rfl
  have hsq : (p.roots.map (fun x => x ^ 2)).sum = ∑ k ∈ Icc 1 m, r k ^ 2 := by
    rw [hroots, Multiset.map_map]; rfl
  refine ⟨?_, ?_⟩
  · intro m' hm'
    subst hm'
    have h := coeff_eq_esymm_roots_of_card hcard (k := m') (by rw [hdeg]; omega)
    rw [hdeg, Nat.add_sub_cancel_left, hlead, hcoeff, if_pos (by omega), esymm_one_eq, hsum] at h
    rw [h]
    ring
  · intro m' hm'
    subst hm'
    have h := coeff_eq_esymm_roots_of_card hcard (k := m') (by rw [hdeg]; omega)
    rw [hdeg, Nat.add_sub_cancel_left, hlead, hcoeff, if_pos (by omega)] at h
    have h3 := sq_sum p.roots
    rw [hsq, hsum] at h3
    rw [h3, h]
    ring

/-- Squared tangents at increasing angles in `(0, π / 2)` are pairwise distinct. -/
lemma tan_sq_inj (θ : ℕ → ℝ) (m : ℕ) (hpos : ∀ k ∈ Icc 1 m, 0 < θ k)
    (hlt : ∀ k ∈ Icc 1 m, θ k < Real.pi / 2)
    (hmono : ∀ k ∈ Icc 1 m, ∀ k' ∈ Icc 1 m, k < k' → θ k < θ k') :
    ∀ x ∈ Icc 1 m, ∀ y ∈ Icc 1 m, Real.tan (θ x) ^ 2 = Real.tan (θ y) ^ 2 → x = y := by
  have key : ∀ k ∈ Icc 1 m, ∀ k' ∈ Icc 1 m, k < k' →
      Real.tan (θ k) ^ 2 < Real.tan (θ k') ^ 2 := by
    intro k hk k' hk' hkk'
    have h1 : Real.tan (θ k) < Real.tan (θ k') :=
      Real.tan_lt_tan_of_lt_of_lt_pi_div_two (by linarith [hpos k hk, Real.pi_pos]) (hlt k' hk')
        (hmono k hk k' hk' hkk')
    exact pow_lt_pow_left₀ h1 (Real.tan_pos_of_pos_of_lt_pi_div_two (hpos k hk) (hlt k hk)).le
      (by norm_num)
  intro x hx y hy hxy
  rcases lt_trichotomy x y with h | h | h
  · exact absurd hxy (key x hx y hy h).ne
  · exact h
  · exact absurd hxy (key y hy x hx h).ne'

lemma choose_four (n : ℕ) (hn : 4 ≤ n) :
    (n.choose 4 : ℝ) = (n : ℝ) * ((n : ℝ) - 1) * ((n : ℝ) - 2) * ((n : ℝ) - 3) / 24 := by
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 4 := ⟨n - 4, by omega⟩
  have h1 : ((M : ℝ) + 4) * ((M + 3).choose 3 : ℝ) = ((M + 4).choose 4 : ℝ) * 4 := by
    exact_mod_cast Nat.add_one_mul_choose_eq (M + 3) 3
  have h2 : ((M : ℝ) + 3) * ((M + 2).choose 2 : ℝ) = ((M + 3).choose 3 : ℝ) * 3 := by
    exact_mod_cast Nat.add_one_mul_choose_eq (M + 2) 2
  have h3 : ((M : ℝ) + 2) * ((M + 1).choose 1 : ℝ) = ((M + 2).choose 2 : ℝ) * 2 := by
    exact_mod_cast Nat.add_one_mul_choose_eq (M + 1) 1
  have h4 : ((M + 1).choose 1 : ℝ) = (M : ℝ) + 1 := by
    rw [Nat.choose_one_right]
    push_cast
    ring
  rw [eq_div_iff (by norm_num)]
  push_cast
  linear_combination (-6) * h1 + (-2) * ((M : ℝ) + 4) * h2 + (-(((M : ℝ) + 4) * ((M : ℝ) + 3))) * h3
    + ((M : ℝ) + 4) * ((M : ℝ) + 3) * ((M : ℝ) + 2) * h4

/-- The angles `π (2k - 1) / (4m)` lie in `(0, π / 2)` and `tan ^ 2` of them is a root. -/
lemma rootsA (m k : ℕ) (hk : k ∈ Icc 1 m) :
    0 < Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)) ∧
    Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)) < Real.pi / 2 ∧
    ∑ j ∈ range (2 * m + 1), ((-1) ^ j * ((2 * m).choose (2 * j) : ℝ)) *
      (Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2) ^ j = 0 := by
  rw [mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
  have hm : (0 : ℝ) < m := by linarith
  have hm' : (m : ℝ) ≠ 0 := hm.ne'
  have hpi := Real.pi_pos
  have h0 : 0 < Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)) :=
    div_pos (mul_pos hpi (by linarith)) (by linarith)
  have h1 : Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)) < Real.pi / 2 := by
    rw [div_lt_iff₀ (by linarith)]
    nlinarith [mul_pos hpi (show (0 : ℝ) < 2 * m - 2 * k + 1 by linarith)]
  refine ⟨h0, h1, ?_⟩
  have hc : Real.cos (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  have hf := cos_formula _ hc (2 * m)
  have hz : Real.cos (((2 * m : ℕ) : ℝ) * (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ)))) = 0 := by
    rw [Real.cos_eq_zero_iff]
    refine ⟨(k : ℤ) - 1, ?_⟩
    push_cast
    field_simp
    ring
  rw [hz] at hf
  exact (mul_eq_zero.1 hf).resolve_left (pow_ne_zero _ hc)

/-- The angles `π k / (2m + 1)` lie in `(0, π / 2)` and `tan ^ 2` of them is a root. -/
lemma rootsB (m k : ℕ) (hk : k ∈ Icc 1 m) :
    0 < Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1) ∧
    Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1) < Real.pi / 2 ∧
    ∑ j ∈ range (2 * m + 1 + 1), ((-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ)) *
      (Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2) ^ j = 0 := by
  rw [mem_Icc] at hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk.1
  have hkm : (k : ℝ) ≤ m := by exact_mod_cast hk.2
  have hm : (0 : ℝ) < 2 * (m : ℝ) + 1 := by linarith
  have hm' : 2 * (m : ℝ) + 1 ≠ 0 := hm.ne'
  have hpi := Real.pi_pos
  have h0 : 0 < Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1) :=
    div_pos (mul_pos hpi (by linarith)) hm
  have h1 : Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1) < Real.pi / 2 := by
    rw [div_lt_iff₀ hm]
    nlinarith [mul_pos hpi (show (0 : ℝ) < 2 * m - 2 * k + 1 by linarith)]
  refine ⟨h0, h1, ?_⟩
  have hc : Real.cos (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ≠ 0 :=
    (Real.cos_pos_of_mem_Ioo ⟨by linarith, h1⟩).ne'
  have ht : Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ≠ 0 :=
    (Real.tan_pos_of_pos_of_lt_pi_div_two h0 h1).ne'
  have hf := sin_formula _ hc (2 * m + 1)
  have hz : Real.sin (((2 * m + 1 : ℕ) : ℝ) * (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1))) = 0 := by
    have he : ((2 * m + 1 : ℕ) : ℝ) * (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) = (k : ℝ) * Real.pi := by
      push_cast
      field_simp
    rw [he]
    exact Real.sin_nat_mul_pi k
  rw [hz] at hf
  have hf2 := (mul_eq_zero.1 hf).resolve_left (pow_ne_zero _ hc)
  exact (mul_eq_zero.1 hf2).resolve_right ht

/-- The first and third identities: second and fourth powers at `π (2k - 1) / (4m)`. -/
lemma partA (m : ℕ) :
    (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2
        = (m : ℝ) * (2 * (m : ℝ) - 1)) ∧
    (∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 4
        = (m : ℝ) * (2 * (m : ℝ) - 1) * (4 * (m : ℝ) ^ 2 + 2 * (m : ℝ) - 3) / 3) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp
  have hinj := tan_sq_inj (fun k : ℕ => Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) m
    (fun k hk => (rootsA m k hk).1) (fun k hk => (rootsA m k hk).2.1) (by
      intro k hk k' hk' hkk'
      have hm : (0 : ℝ) < m := by exact_mod_cast hmpos
      have hkk : (k : ℝ) < k' := by exact_mod_cast hkk'
      exact (div_lt_div_iff_of_pos_right (by linarith)).2
        (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos))
  have ham : (-1 : ℝ) ^ m * ((2 * m).choose (2 * m) : ℝ) = (-1) ^ m := by simp
  have hv := vieta (fun j => (-1) ^ j * ((2 * m).choose (2 * j) : ℝ)) (2 * m) m (by omega)
    (by rw [ham]; exact pow_ne_zero _ (by norm_num))
    (by
      intro i hi
      show (-1 : ℝ) ^ i * ((2 * m).choose (2 * i) : ℝ) = 0
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp)
    (fun k => Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2) hinj
    (fun k hk => (rootsA m k hk).2.2)
  obtain ⟨hv1, hv2⟩ := hv
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have hS : ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (2 * (k : ℝ) - 1) / (4 * (m : ℝ))) ^ 2
      = (m : ℝ) * (2 * (m : ℝ) - 1) := by
    have h := hv1 m' hm'
    beta_reduce at h
    have ham' : (-1 : ℝ) ^ m' * ((2 * m).choose (2 * m') : ℝ)
        = -((-1) ^ m * ((m : ℝ) * (2 * (m : ℝ) - 1))) := by
      rw [Nat.choose_symm_of_eq_add (show 2 * m = 2 * m' + 2 by omega), Nat.cast_choose_two,
        hm', pow_succ]
      push_cast
      ring
    rw [ham, ham'] at h
    apply mul_left_cancel₀ hne
    linarith
  refine ⟨hS, ?_⟩
  have h4 : ∀ x : ℝ, x ^ 4 = (x ^ 2) ^ 2 := fun x => by ring
  simp_rw [h4]
  rcases Nat.eq_zero_or_pos m' with h0 | hpos'
  · have hm1 : m = 1 := by omega
    subst hm1
    rw [Finset.Icc_self, Finset.sum_singleton] at hS ⊢
    rw [hS]
    norm_num
  · obtain ⟨m'', hm''⟩ : ∃ m'', m = m'' + 2 := ⟨m - 2, by omega⟩
    have h := hv2 m'' hm''
    beta_reduce at h
    have ham'' : (-1 : ℝ) ^ m'' * ((2 * m).choose (2 * m'') : ℝ)
        = (-1) ^ m * ((2 * (m : ℝ)) * (2 * (m : ℝ) - 1) * (2 * (m : ℝ) - 2) * (2 * (m : ℝ) - 3) / 24) := by
      rw [Nat.choose_symm_of_eq_add (show 2 * m = 2 * m'' + 4 by omega),
        choose_four (2 * m) (by omega), hm'', pow_add]
      push_cast
      ring
    rw [ham, ham'', hS] at h
    apply mul_left_cancel₀ hne
    rw [h]
    ring

/-- The second identity: second powers at `π k / (2m + 1)`. -/
lemma partB (m : ℕ) :
    ∑ k ∈ Icc 1 m, Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2
      = (m : ℝ) * (2 * (m : ℝ) + 1) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hmpos
  · subst hm0
    simp
  have hinj := tan_sq_inj (fun k : ℕ => Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) m
    (fun k hk => (rootsB m k hk).1) (fun k hk => (rootsB m k hk).2.1) (by
      intro k hk k' hk' hkk'
      have hm : (0 : ℝ) < m := by exact_mod_cast hmpos
      have hkk : (k : ℝ) < k' := by exact_mod_cast hkk'
      exact (div_lt_div_iff_of_pos_right (by linarith)).2
        (mul_lt_mul_of_pos_left hkk Real.pi_pos))
  have ham : (-1 : ℝ) ^ m * ((2 * m + 1).choose (2 * m + 1) : ℝ) = (-1) ^ m := by simp
  have hv := vieta (fun j => (-1) ^ j * ((2 * m + 1).choose (2 * j + 1) : ℝ)) (2 * m + 1) m
    (by omega)
    (by rw [ham]; exact pow_ne_zero _ (by norm_num))
    (by
      intro i hi
      show (-1 : ℝ) ^ i * ((2 * m + 1).choose (2 * i + 1) : ℝ) = 0
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp)
    (fun k => Real.tan (Real.pi * (k : ℝ) / (2 * (m : ℝ) + 1)) ^ 2) hinj
    (fun k hk => (rootsB m k hk).2.2)
  obtain ⟨hv1, -⟩ := hv
  obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  have hne : (-1 : ℝ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
  have h := hv1 m' hm'
  beta_reduce at h
  have ham' : (-1 : ℝ) ^ m' * ((2 * m + 1).choose (2 * m' + 1) : ℝ)
      = -((-1) ^ m * ((m : ℝ) * (2 * (m : ℝ) + 1))) := by
    rw [Nat.choose_symm_of_eq_add (show 2 * m + 1 = 2 * m' + 1 + 2 by omega),
      Nat.cast_choose_two, hm', pow_succ]
    push_cast
    ring
  rw [ham, ham'] at h
  apply mul_left_cancel₀ hne
  linarith

end OMA.P_mo_50339

theorem OMA.solution : type_of% @OMA.S_mo_50339.main := by
  intro m
  exact ⟨(OMA.P_mo_50339.partA m).1, OMA.P_mo_50339.partB m, (OMA.P_mo_50339.partA m).2⟩
