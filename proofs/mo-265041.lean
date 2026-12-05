import OMAStatements.S_mo_265041
import Mathlib

open MeasureTheory OMA.S_mo_265041

private noncomputable def conv (a : ℕ → ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 1
  | n+1, l => ∑ i ∈ Finset.range (l+1), a i * conv a n (l-i)

private lemma box (Q : ℕ → ℝ →₀ ℝ) (s : Finset ℝ) : ∀ n l,
    (∑ x : Fin n → s, grid Q n l (fun j => x j)) =
      conv (fun i => ∑ x ∈ s, delta Q i x) n l := by
  classical
  intro n
  induction n with
  | zero => intro l; simp [grid, conv]
  | succ n ih =>
    intro l
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n+1) => ↥s)), Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, grid, Fin.cons_zero, Fin.cons_succ]
    simp_rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → s))), ← Finset.mul_sum, ih]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_mul, Finset.sum_coe_sort]
    rfl

private lemma mass (Q : ℕ → ℝ →₀ ℝ) (l : ℕ) (x : ℝ) :
    grid Q 1 l (fun _ => x) = Q l x := by
  simp only [grid, mul_one]
  induction l with
  | zero => simp [delta]
  | succ l ih => rw [Finset.sum_range_succ, ih]; simp [delta]

private lemma low (a : ℕ → ℝ) (k : ℕ) (h0 : a 0 = 1)
    (h : ∀ i, 0 < i → i < k → a i = 0) :
    ∀ n l, l < k → conv a n l = 1 := by
  intro n
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    intro l hl
    rw [conv, Finset.sum_eq_single 0]
    · simp [h0, ih l hl]
    · intro i hi hn
      rw [h i (Nat.pos_of_ne_zero hn) (by have := Finset.mem_range.mp hi; omega), zero_mul]
    · simp

private lemma at_level (a : ℕ → ℝ) (k : ℕ) (h0 : a 0 = 1) (hk : 0 < k)
    (h : ∀ i, 0 < i → i < k → a i = 0) :
    ∀ n, conv a n k = 1 + n * a k := by
  intro n
  induction n with
  | zero => simp [conv]
  | succ n ih =>
    rw [conv, Finset.sum_range_succ, Finset.sum_eq_single 0]
    · simp [h0, ih, low a k h0 h n 0 hk]; ring
    · intro i hi hn
      rw [h i (Nat.pos_of_ne_zero hn) (Finset.mem_range.mp hi), zero_mul]
    · simp [hk]

theorem OMA.solution : type_of% @OMA.S_mo_265041.main := by
  classical
  intro μ inst Q hna hint hc he
  by_contra! hg
  have hp (i : ℕ) (x : ℝ) : 0 ≤ Q i x := by rw [← mass Q i x]; exact hg 1 i _
  have hm (i : ℕ) : ∑ x ∈ (Q i).support, Q i x = 1 := by
    simpa [Finsupp.sum] using hc i 1 (by simp)
  let s := (Q 0).support
  let b : ℕ → ℝ := fun i => ∑ x ∈ s, Q i x
  have hb0 : b 0 = 1 := hm 0
  have hle (i : ℕ) (t : Finset ℝ) : (∑ x ∈ t, Q i x) ≤ 1 := by
    rw [← hm i]
    calc
      _ ≤ ∑ x ∈ t ∪ (Q i).support, Q i x := Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left (fun x _ _ => hp i x)
      _ = _ := (Finset.sum_subset Finset.subset_union_right (fun x _ hx => Finsupp.notMem_support_iff.mp hx)).symm
  have hb (i : ℕ) : b i ≤ 1 := hle i s
  have hex : ∃ i, b i < 1 := by
    let p : Polynomial ℝ := (∏ x ∈ s, (Polynomial.X - Polynomial.C x)) ^ 2
    have hv (x : ℝ) : p.eval x = (∏ y ∈ s, (x-y)) ^ 2 := by simp [p, Polynomial.eval_prod]
    have hz (x : ℝ) (hx : x ∈ s) : p.eval x = 0 := by
      rw [hv, Finset.prod_eq_zero hx (sub_self x)]; norm_num
    have hpos : 0 < ∫ x, p.eval x ∂μ := by
      apply lt_of_le_of_ne (integral_nonneg fun x => by rw [hv]; positivity)
      intro hh
      have ha := (integral_eq_zero_iff_of_nonneg (fun x => by rw [hv]; positivity) (hint p)).mp hh.symm
      have hs : ∀ᵐ x ∂μ, x ∉ (↑s : Set ℝ) := by
        exact ae_iff.mpr (by simpa using hna s)
      have hf : ∀ᵐ x ∂μ, False := by
        filter_upwards [ha, hs] with x hx hn
        have hh' : p.eval x ≠ 0 := by
          rw [hv]; exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun y hy => sub_ne_zero.mpr fun e => hn (e ▸ hy))
        exact hh' hx
      have hμ : μ = 0 := by simpa using hf
      have hu : μ Set.univ = 0 := by simp [hμ]
      exact zero_ne_one (hu.symm.trans measure_univ)
    obtain ⟨i, hi⟩ := he p.natDegree
    refine ⟨i, lt_of_le_of_ne (hb i) ?_⟩
    intro hbi
    have hout (x : ℝ) (hx : x ∉ s) : Q i x = 0 := by
      have h1 := hle i (insert x s)
      rw [Finset.sum_insert hx, show (∑ y ∈ s, Q i y) = 1 from hbi] at h1
      linarith [hp i x]
    have := hi p le_rfl
    have hzero : (Q i).sum (fun x w => w * p.eval x) = 0 := by
      apply Finset.sum_eq_zero
      intro x hx
      by_cases hs : x ∈ s
      · simp [hz x hs]
      · simp [hout x hs]
    linarith
  let k := Nat.find hex
  have hk' : b k < 1 := Nat.find_spec hex
  have hk : 0 < k := Nat.pos_of_ne_zero (fun e => by rw [e, hb0] at hk'; linarith)
  have hprev (i : ℕ) (hi : i < k) : b i = 1 := le_antisymm (hb i) (le_of_not_gt (Nat.find_min hex hi))
  let a : ℕ → ℝ := fun i => ∑ x ∈ s, delta Q i x
  have ha0 : a 0 = 1 := hb0
  have has (i : ℕ) : a (i+1) = b (i+1) - b i := by simp [a, b, delta, Finset.sum_sub_distrib]
  have haz (i : ℕ) (hi : 0 < i) (hik : i < k) : a i = 0 := by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [has, hprev (j+1) hik, hprev j (by omega), sub_self]
  have han : a k < 0 := by
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    rw [hj, has, hprev j (by omega)]
    exact sub_neg.mpr (hj ▸ hk' : b j.succ < 1)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / (-a k))
  have hn' := (div_lt_iff₀ (neg_pos.mpr han)).mp hn
  have hcub : conv a n k < 0 := by rw [at_level a k ha0 hk haz]; linarith
  have hnon : 0 ≤ conv a n k := by
    rw [← box Q s n k]
    exact Finset.sum_nonneg fun x _ => hg n k _
  linarith
