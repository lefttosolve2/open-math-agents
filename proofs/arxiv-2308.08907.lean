import OMAStatements.S_arxiv_2308_08907

open Polynomial
open scoped BigOperators
namespace D7Schur

noncomputable def coeffBound {K : Type*} [Field K] (f : Polynomial (Polynomial K)) : ℕ :=
  f.support.sup (fun i => (f.coeff i).natDegree)

lemma coeff_le {K : Type*} [Field K] (f : Polynomial (Polynomial K)) (i : ℕ) :
    (f.coeff i).natDegree ≤ coeffBound f := by
  classical
  by_cases h : f.coeff i = 0
  · simp only [h, natDegree_zero]
    exact Nat.zero_le _
  · exact Finset.le_sup (f := fun j : ℕ => (f.coeff j).natDegree) (mem_support_iff.mpr h)

lemma high_degree_eval {K : Type*} [Field K] (f : Polynomial (Polynomial K))
    (hf : 0 < f.natDegree) (a : Polynomial K) (ha : coeffBound f < a.natDegree) :
    (f.eval a).natDegree = (f.coeff f.natDegree).natDegree + f.natDegree*a.natDegree := by
  have hf0 : f ≠ 0 := by intro h; simp [h] at hf
  have ha0 : a ≠ 0 := by intro h; simp [h] at ha
  have hc : f.coeff f.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hf0
  have hd : 0 < a.natDegree := lt_of_le_of_lt (Nat.zero_le _) ha
  have hN : 0 < f.natDegree*a.natDegree := Nat.mul_pos hf hd
  have hlead : (f.coeff f.natDegree * a^f.natDegree).natDegree =
      (f.coeff f.natDegree).natDegree + f.natDegree*a.natDegree := by
    rw [natDegree_mul hc (pow_ne_zero _ ha0), natDegree_pow]
  have hpref : (∑ i ∈ Finset.range f.natDegree, f.coeff i*a^i).natDegree ≤
      f.natDegree*a.natDegree-1 := by
    apply natDegree_sum_le_of_forall_le
    intro i hi
    have hi1 : i+1 ≤ f.natDegree := Finset.mem_range.mp hi
    have hm := Nat.mul_le_mul_right a.natDegree hi1
    have hlt : coeffBound f + i*a.natDegree < f.natDegree*a.natDegree := by
      nlinarith
    have hi_bound : (f.coeff i*a^i).natDegree ≤ coeffBound f+i*a.natDegree := by
      calc
        _ ≤ (f.coeff i).natDegree+(a^i).natDegree := natDegree_mul_le
        _ = (f.coeff i).natDegree+i*a.natDegree := by rw [natDegree_pow]
        _ ≤ coeffBound f+i*a.natDegree := Nat.add_le_add_right (coeff_le f i) _
    omega
  rw [eval_eq_sum_range, Finset.sum_range_succ]
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hlead]; omega), hlead]

lemma schur {K : Type*} [Field K] (f : Polynomial (Polynomial K))
    (hf : 0 < f.natDegree) :
    Set.Infinite {p : Polynomial K | p.Monic ∧ Irreducible p ∧
      ∃ a : Polynomial K, p ∣ f.eval a} := by
  classical
  intro hfin
  let B := coeffBound f
  let a0 : Polynomial K := X^(B+1)
  have ha0B : coeffBound f < a0.natDegree := by
    simp only [a0, natDegree_pow, natDegree_X, mul_one]
    exact Nat.lt_succ_self B
  let c := f.eval a0
  have hcdeg : 0 < c.natDegree := by
    dsimp only [c]
    rw [high_degree_eval f hf a0 ha0B]
    have hpos : 0 < a0.natDegree := lt_of_le_of_lt (Nat.zero_le _) ha0B
    have hh := Nat.mul_pos hf hpos
    omega
  have hc : c ≠ 0 := by intro h; simp [h] at hcdeg
  let D : Polynomial K := ∏ p ∈ hfin.toFinset, p
  have hD : D ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro p hp
    exact (hfin.mem_toFinset.mp hp).2.1.ne_zero
  let N := a0.natDegree+B+c.natDegree+1
  let b : Polynomial K := c*D*X^N
  let a := a0+b
  have hbd : b.natDegree = c.natDegree+D.natDegree+N := by
    dsimp only [b]
    rw [natDegree_mul (mul_ne_zero hc hD) (pow_ne_zero _ X_ne_zero),
      natDegree_mul hc hD, natDegree_pow, natDegree_X, mul_one]
  have had : a.natDegree = c.natDegree+D.natDegree+N := by
    dsimp only [a]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hbd]; dsimp [N]; omega), hbd]
  have haB : coeffBound f < a.natDegree := by
    rw [had]
    change B < c.natDegree+D.natDegree+N
    dsimp only [N]
    omega
  have hca : c.natDegree < a.natDegree := by rw [had]; dsimp only [N]; omega
  have hbig : c.natDegree < (f.eval a).natDegree := by
    rw [high_degree_eval f hf a haB]
    have hm : a.natDegree ≤ f.natDegree*a.natDegree := by nlinarith
    omega
  obtain ⟨w, hw⟩ := sub_dvd_eval_sub a a0 f
  change f.eval a-c = (a-a0)*w at hw
  let q := 1+D*(X^N*w)
  have he : f.eval a = c*q := by
    calc
      _ = c+(f.eval a-c) := by ring
      _ = c+(a-a0)*w := by rw [hw]
      _ = c*q := by dsimp only [a, b, q]; ring
  have hq : ¬ IsUnit q := by
    intro h
    have hdeg : (f.eval a).natDegree = c.natDegree := by
      rw [he, natDegree_mul hc h.ne_zero, natDegree_eq_zero_of_isUnit h, add_zero]
    omega
  obtain ⟨p, hpm, hpi, hpq⟩ := Polynomial.exists_monic_irreducible_factor q hq
  have hpf : p ∣ f.eval a := by
    rw [he]
    exact dvd_mul_of_dvd_right hpq c
  have hps : p ∈ hfin.toFinset := hfin.mem_toFinset.mpr ⟨hpm,hpi,a,hpf⟩
  have hpD : p ∣ D := Finset.dvd_prod_of_mem (fun p : Polynomial K => p) hps
  have hpterm : p ∣ D*(X^N*w) := dvd_mul_of_dvd_left hpD _
  have hpone : p ∣ 1 := by
    have hh := dvd_sub hpq hpterm
    simpa only [q, add_sub_cancel_right] using hh
  exact hpi.not_isUnit (isUnit_of_dvd_one hpone)

lemma whole : type_of% @OMA.S_arxiv_2308_08907.main := by
  intro K _ f hf
  exact schur f hf

end D7Schur

theorem OMA.solution : type_of% @OMA.S_arxiv_2308_08907.main := D7Schur.whole
