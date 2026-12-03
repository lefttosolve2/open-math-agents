import OMAStatements.S_mo_196691
/- References:
subshift, Spectrum of primitive nonnegative integer matrices (2015), https://mathoverflow.net/questions/196691
Gabriel Cramer, Cramer's rule (1750), https://leanprover-community.github.io/mathlib4_docs/Mathlib/LinearAlgebra/Matrix/NonsingularInverse.html
-/

open Polynomial Matrix
open scoped BigOperators Matrix

namespace Mo196691

private lemma pow_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : ∀ i j, 0 ≤ A i j) (m : ℕ) (i j : ι) :
    0 ≤ (A ^ m) i j := by
  induction m generalizing i j with
  | zero => simp only [pow_zero, Matrix.one_apply]; split <;> norm_num
  | succ m ih =>
    rw [pow_succ', Matrix.mul_apply]
    exact Finset.sum_nonneg fun l _ => mul_nonneg (hA i l) (ih l j)

private lemma exists_out {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℤ) (hA : ∀ i j, 0 ≤ A i j)
    (hprim : ∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j) (i j : ι) (hij : i ≠ j) :
    ∃ l, l ≠ i ∧ 0 < A i l := by
  by_contra h
  have hzero : ∀ m : ℕ, (A ^ m) i j = 0 := by
    intro m
    induction m with
    | zero => simp [hij]
    | succ m ih =>
      rw [pow_succ', Matrix.mul_apply]
      apply Finset.sum_eq_zero
      intro l _
      by_cases he : l = i
      · subst l
        rw [ih, mul_zero]
      · have hl : ¬ 0 < A i l := fun hl => h ⟨l, he, hl⟩
        rw [le_antisymm (le_of_not_gt hl) (hA i l), zero_mul]
  obtain ⟨m, hm⟩ := hprim
  exact (hm i j).ne' (hzero m)

private lemma quadratic : OMA.S_mo_196691.QuadraticClassification := by
  intro T D
  constructor
  · rintro ⟨A, hA, hp, hc⟩
    rw [Matrix.charpoly_fin_two] at hc
    have hT : A 0 0 + A 1 1 = T := by
      have h := congrArg (fun p : ℤ[X] => p.coeff 1) hc
      simp only [Matrix.trace_fin_two, coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow,
        coeff_X, coeff_C] at h
      norm_num at h
      omega
    have hD : A 0 0 * A 1 1 - A 0 1 * A 1 0 = D := by
      have h := congrArg (fun p : ℤ[X] => p.eval 0) hc
      simpa [Matrix.det_fin_two] using h
    have hb : 0 < A 0 1 := by
      obtain ⟨l, hl, hpos⟩ := exists_out A hA hp 0 1 (by decide)
      fin_cases l
      · exact (hl rfl).elim
      · exact hpos
    have hc' : 0 < A 1 0 := by
      obtain ⟨l, hl, hpos⟩ := exists_out A hA hp 1 0 (by decide)
      fin_cases l
      · exact hpos
      · exact (hl rfl).elim
    have ht : 1 ≤ T := by
      by_contra! h
      have h0 := hA 0 0
      have h1 := hA 1 1
      have ha : A 0 0 = 0 := by omega
      have hd : A 1 1 = 0 := by omega
      have hzero (m : ℕ) :
          ((A ^ m) 0 1 = 0 ∧ (A ^ m) 1 0 = 0) ∨
          ((A ^ m) 0 0 = 0 ∧ (A ^ m) 1 1 = 0) := by
        induction m with
        | zero => left; simp
        | succ m ih =>
          rcases ih with ⟨h01, h10⟩ | ⟨h00, h11⟩
          · right
            simp [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, ha, hd, h01, h10]
          · left
            simp [pow_succ', Matrix.mul_apply, Fin.sum_univ_two, ha, hd, h00, h11]
      obtain ⟨m, hm⟩ := hp
      rcases hzero m with ⟨hh, _⟩ | ⟨hh, _⟩
      · exact (hm 0 1).ne' hh
      · exact (hm 0 0).ne' hh
    refine ⟨ht, ?_⟩
    have hprod : (A 0 0 - T / 2) * (A 1 1 - T / 2) ≤ 0 := by
      by_cases hh : A 0 0 ≤ T / 2
      · apply mul_nonpos_of_nonpos_of_nonneg <;> omega
      · apply mul_nonpos_of_nonneg_of_nonpos <;> omega
    have hp' := mul_pos hb hc'
    have hmul := congrArg (fun t : ℤ => T / 2 * t) hT
    change T / 2 * (A 0 0 + A 1 1) = T / 2 * T at hmul
    nlinarith only [hD, hprod, hp', hmul]
  · rintro ⟨hT, hD⟩
    let a := T / 2
    let d := T - a
    let c := a * d - D
    have ha : 0 ≤ a := by dsimp [a]; omega
    have hd : 0 ≤ d := by dsimp [d, a]; omega
    have hc : 0 < c := by dsimp [c, d, a]; linarith
    have hsum : a + d = T := by dsimp [d]; ring
    let A : Matrix (Fin 2) (Fin 2) ℤ := !![a, 1; c, d]
    refine ⟨A, ?_, ⟨2, ?_⟩, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [A] <;> omega
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp [A, pow_two, Matrix.mul_apply, Fin.sum_univ_two] <;>
        nlinarith [sq_nonneg a, sq_nonneg d, mul_pos hc (show 0 < a + d by omega)]
    · rw [Matrix.charpoly_fin_two]
      have ht : A.trace = T := by
        simpa [A, Matrix.trace, Matrix.diag, Fin.sum_univ_two] using hsum
      have he : A.det = D := by simp [A, Matrix.det_fin_two, c]
      rw [ht, he]


private lemma continuous_detEntries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : ℝ → Matrix ι ι ℝ) (hB : ∀ i j, Continuous fun t => B t i j) :
    Continuous fun t => (B t).det := by
  simp only [Matrix.det_apply]
  exact continuous_finsetSum _ fun σ _ =>
    (continuous_finsetProd _ fun i _ => hB (σ i) i).const_smul _

private lemma continuous_minEntries {ι : Type*} [DecidableEq ι]
    (v : ℝ → ι → ℝ) (hv : ∀ i, Continuous fun t => v t i)
    (s : Finset ι) (hs : s.Nonempty) :
    Continuous fun t => s.inf' hs (v t) := by
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | insert i s hi ih =>
    by_cases h : s.Nonempty
    · simp_rw [Finset.inf'_insert h]
      exact (hv i).min (ih h)
    · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp h
      have heq : (fun t => (insert i (∅ : Finset ι)).inf' hs (v t)) = fun t => v t i := by
        funext t
        exact Finset.inf'_singleton (b := i) (f := v t)
      rw [heq]
      exact hv i

private lemma scaling_vector {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hA : ∀ i j, 0 ≤ A i j)
    (hc : A.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k) :
    ∃ v : Fin (k + 3) → ℝ, (∀ i, 0 < v i) ∧
      ∀ i, (∑ j, (A i j : ℝ) * v j) < (4 / 3 : ℝ) * v i := by
  classical
  let B := A.map (Int.castRingHom ℝ)
  let M : ℝ → Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ := fun t => 1 - t • B
  have hBchar : B.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ k := by
    change (A.map (Int.castRingHom ℝ)).charpoly = _
    rw [Matrix.charpoly_map, hc]
    simp
  have hdet (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (3 / 4)) : 0 < (M t).det := by
    by_cases hz : t = 0
    · simp [hz, M]
    have ht0 : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm hz)
    have hbound : (4 / 3 : ℝ) ≤ t⁻¹ := by
      rw [inv_eq_one_div, le_div_iff₀ ht0]
      linarith [ht.2]
    have hcub : 0 < (t⁻¹ : ℝ) ^ 3 - t⁻¹ - 1 := by
      have hquad : 0 ≤ (t⁻¹ : ℝ)^2 + (4 / 3) * t⁻¹ + 7 / 9 := by
        nlinarith [sq_nonneg (t⁻¹ : ℝ)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hbound) hquad]
    have hcp : 0 < B.charpoly.eval t⁻¹ := by
      rw [hBchar]
      simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_one]
      exact mul_pos hcub (pow_pos (by linarith) _)
    have hscalar : Matrix.scalar (Fin (k + 3)) t⁻¹ =
        t⁻¹ • (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) := by
      ext i j
      by_cases h : i = j <;> simp [Matrix.scalar_apply, h, smul_eq_mul]
    have hscale : M t = t • (Matrix.scalar (Fin (k + 3)) t⁻¹ - B) := by
      rw [hscalar, smul_sub, smul_smul, mul_inv_cancel₀ hz, one_smul]
    rw [hscale, Matrix.det_smul, ← Matrix.eval_charpoly]
    exact mul_pos (pow_pos ht0 _) hcp
  let v (t : ℝ) := (M t).cramer (fun _ => (1 : ℝ))
  have hv_eq (t : ℝ) (i : Fin (k + 3)) :
      v t i = (M t).det + t * ∑ j, (A i j : ℝ) * v t j := by
    have hh := Matrix.mulVec_cramer (M t) (fun _ => (1 : ℝ))
    change (M t).mulVec (v t) = (M t).det • (fun _ => (1 : ℝ)) at hh
    change (1 - t • B).mulVec (v t) = _ at hh
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec] at hh
    have hi := congrFun hh i
    change v t i - t * (B.mulVec (v t)) i = (M t).det * 1 at hi
    simp only [Matrix.mulVec, dotProduct, B, Matrix.map_apply, Int.coe_castRingHom] at hi
    linarith
  have hM (i j : Fin (k + 3)) : Continuous fun t => M t i j := by
    change Continuous fun t : ℝ =>
      (1 : Matrix (Fin (k + 3)) (Fin (k + 3)) ℝ) i j - t * B i j
    fun_prop
  have hv_cont (i : Fin (k + 3)) : Continuous fun t => v t i := by
    simp only [v, Matrix.cramer_apply]
    apply continuous_detEntries
    intro p q
    by_cases h : q = i
    · subst q
      simpa [Matrix.updateCol_apply] using (continuous_const : Continuous fun _ : ℝ => (1 : ℝ))
    · simpa [Matrix.updateCol_apply, h, Ne.symm h] using hM p q
  let s : Finset (Fin (k + 3)) := Finset.univ
  have hs : s.Nonempty := Finset.univ_nonempty
  let f (t : ℝ) := s.inf' hs (v t)
  have hf : Continuous f := continuous_minEntries v hv_cont s hs
  have hle (t : ℝ) (i : Fin (k + 3)) : f t ≤ v t i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  have hf0 : f 0 = 1 := by
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hs (v 0)
    change f 0 = v 0 i at hi
    rw [hi, hv_eq]
    simp [M]
  have hf_ne (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) (3 / 4)) : f t ≠ 0 := by
    intro hz
    obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_inf' hs (v t)
    change f t = v t i at hi
    have hn (j : Fin (k + 3)) : 0 ≤ v t j := by rw [← hz]; exact hle t j
    have hsum : 0 ≤ ∑ j, (A i j : ℝ) * v t j :=
      Finset.sum_nonneg fun j _ => mul_nonneg (by exact_mod_cast hA i j) (hn j)
    have hi' := hv_eq t i
    rw [← hi, hz] at hi'
    linarith [hdet t ht, mul_nonneg ht.1 hsum]
  have hf_end : 0 < f (3 / 4) := by
    by_contra! hz
    obtain ⟨t, ht, he⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 3 / 4)
      hf.continuousOn (show 0 ∈ Set.Icc (f (3 / 4)) (f 0) from ⟨hz, by rw [hf0]; norm_num⟩)
    exact hf_ne t ht he
  refine ⟨v (3 / 4), fun i => hf_end.trans_le (hle _ _), fun i => ?_⟩
  have he := hv_eq (3 / 4) i
  have hp := hdet (3 / 4) (by norm_num [Set.mem_Icc])
  linarith

private lemma family_coeff (k : ℕ) :
    let p : ℤ[X] := (X ^ 3 - X - 1) * (X - 1) ^ k
    p.coeff (k + 2) = -(k : ℤ) ∧ p.coeff (k + 3) = 1 ∧
      ∀ n > k + 3, p.coeff n = 0 := by
  dsimp only
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · norm_num [coeff_X_pow, coeff_X, coeff_one]
    · norm_num [coeff_X_pow, coeff_X, coeff_one]
    · intro n hn
      have h3 : n ≠ 3 := by omega
      have h1 : n ≠ 1 := by omega
      have h0 : n ≠ 0 := by omega
      simp [coeff_X_pow, coeff_X, coeff_one, h3, h0, Ne.symm h1]
  | succ k ih =>
    let p : ℤ[X] := (X ^ 3 - X - 1) * (X - 1) ^ k
    change p.coeff (k + 2) = -(k : ℤ) ∧ p.coeff (k + 3) = 1 ∧
        (∀ n > k + 3, p.coeff n = 0) at ih
    have hstep : (X ^ 3 - X - 1) * (X - 1) ^ (k + 1) = X * p - p := by
      simp only [p, pow_succ]
      ring
    rw [hstep]
    have hshift (n : ℕ) : (X * p - p).coeff (n + 1) = p.coeff n - p.coeff (n + 1) := by
      rw [coeff_sub, coeff_X_mul]
    refine ⟨?_, ?_, ?_⟩
    · change (X * p - p).coeff ((k + 2) + 1) = -((k + 1 : ℕ) : ℤ)
      rw [hshift, ih.1]
      change -(k : ℤ) - p.coeff (k + 3) = -((k + 1 : ℕ) : ℤ)
      rw [ih.2.1, Nat.cast_succ]
      ring
    · change (X * p - p).coeff ((k + 3) + 1) = 1
      rw [hshift, ih.2.1, ih.2.2 _ (by omega), sub_zero]
    · intro n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
      rw [hshift, ih.2.2 _ (by omega), ih.2.2 _ (by omega), sub_zero]

private lemma no_family_loops {k : ℕ} (A : Matrix (Fin (k + 3)) (Fin (k + 3)) ℤ)
    (hA : ∀ i j, 0 ≤ A i j) (hp : ∃ m : ℕ, ∀ i j, 0 < (A ^ m) i j)
    (ht : A.trace = (k : ℤ)) (v : Fin (k + 3) → ℝ) (hv : ∀ i, 0 < v i)
    (hrow : ∀ i, (∑ j, (A i j : ℝ) * v j) < (4 / 3 : ℝ) * v i) : k = 0 := by
  classical
  have hterm (i j : Fin (k + 3)) : 0 ≤ (A i j : ℝ) * v j :=
    mul_nonneg (by exact_mod_cast hA i j) (hv j).le
  have hdiag (i : Fin (k + 3)) : A i i = 0 ∨ A i i = 1 := by
    have hsingle : (A i i : ℝ) * v i ≤ ∑ j, (A i j : ℝ) * v j :=
      Finset.single_le_sum (fun j _ => hterm i j) (Finset.mem_univ i)
    by_contra! h
    have hh : (2 : ℤ) ≤ A i i := by
      have hn := hA i i
      omega
    have hh' : (2 : ℝ) ≤ (A i i : ℝ) := by exact_mod_cast hh
    have hm := mul_le_mul_of_nonneg_right hh' (hv i).le
    linarith [hrow i, hv i]
  let L := Finset.univ.filter (fun i => A i i = 1)
  let Z := Finset.univ.filter (fun i => A i i = 0)
  have hL : L.card = k := by
    have ht' : (∑ i, A i i) = (k : ℤ) := ht
    have hsum : (∑ i, A i i) = (L.card : ℤ) := by
      calc
        _ = ∑ i, if A i i = 1 then (1 : ℤ) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          rcases hdiag i with hi | hi <;> simp [hi]
        _ = _ := by rw [← Finset.sum_filter]; simp [L]
    exact_mod_cast hsum.symm.trans ht'
  have hZ : Z.card = 3 := by
    have heq : Finset.univ.filter (fun i => ¬ A i i = 1) = Z := by
      ext i
      rcases hdiag i with hi | hi <;> simp [Z, hi]
    have hcard := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 3)))) (fun i => A i i = 1)
    change L.card + _ = _ at hcard
    rw [heq, hL, Finset.card_univ, Fintype.card_fin] at hcard
    omega
  by_contra hk
  have hne : L.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image L v hne
  have hi' : A i i = 1 := (Finset.mem_filter.mp hi).2
  have hzero (u : Fin (k + 3)) (hu : v u < v i) : u ∈ Z := by
    rcases hdiag u with h | h
    · simp [Z, h]
    · exact (not_lt_of_ge (hmin u (by simp [L, h])) hu).elim
  have hstep {u w : Fin (k + 3)} (hne' : w ≠ u) (he : 0 < A u w) :
      v w + (A u u : ℝ) * v u < (4 / 3 : ℝ) * v u := by
    have h1 : (1 : ℝ) ≤ (A u w : ℝ) := by
      exact_mod_cast (show (1 : ℤ) ≤ A u w by omega)
    have hsingle : (A u w : ℝ) * v w ≤
        ∑ j ∈ Finset.univ.erase u, (A u j : ℝ) * v j :=
      Finset.single_le_sum (fun j _ => hterm u j) (by simp [hne'])
    have hadd := Finset.sum_erase_add Finset.univ (fun j => (A u j : ℝ) * v j)
      (Finset.mem_univ u)
    have hm := mul_le_mul_of_nonneg_right h1 (hv w).le
    linarith [hrow u]
  obtain ⟨j, hj⟩ := exists_ne i
  obtain ⟨u, hui, heu⟩ := exists_out A hA hp i j hj.symm
  have hu : v u < v i / 3 := by
    have h := hstep hui heu
    simp [hi'] at h
    linarith
  obtain ⟨m, hm⟩ := hp
  have hex (w : Fin (k + 3)) : ∃ n : ℕ, 0 < (A ^ n) w i := ⟨m, hm w i⟩
  let d (w : Fin (k + 3)) := Nat.find (hex w)
  have hnext (w : Fin (k + 3)) (hw : v w < v i) :
      ∃ z, d z < d w ∧ v z < (4 / 3 : ℝ) * v w := by
    have hpos : 0 < (A ^ d w) w i := Nat.find_spec (hex w)
    have hn : d w ≠ 0 := by
      intro hz
      have hwi : w ≠ i := fun h => (lt_irrefl _) (h ▸ hw)
      simp [hz, Matrix.one_apply, hwi] at hpos
    obtain ⟨n, hn'⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [hn', pow_succ', Matrix.mul_apply] at hpos
    obtain ⟨z, hz, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero hpos.ne'
    have hApos : 0 < A w z :=
      lt_of_le_of_ne (hA w z) (fun he => hprod (by simp [← he]))
    have hp' : 0 < (A ^ n) z i :=
      lt_of_le_of_ne (pow_nonneg A hA n z i) (fun he => hprod (by simp [← he]))
    have hd : d z ≤ n := Nat.find_min' (hex z) hp'
    have hd' : d z < d w := by omega
    have hzw : z ≠ w := fun he => (lt_irrefl _) (he ▸ hd')
    have h := hstep hzw hApos
    exact ⟨z, hd', by linarith [hterm w w]⟩
  have hu' : v u < v i := by linarith [hv i]
  obtain ⟨w, hwu, hw⟩ := hnext u hu'
  have hw' : v w < v i := by linarith [hv i]
  obtain ⟨x, hxw, hx⟩ := hnext w hw'
  have hx' : v x < v i := by linarith [hv i]
  obtain ⟨y, hyx, hy⟩ := hnext x hx'
  have hy' : v y < v i := by linarith [hv i]
  have ne_of_dist {p q : Fin (k + 3)} (hh : d p < d q) : q ≠ p :=
    fun he => (lt_irrefl _) (he ▸ hh)
  have hfour : ({u, w, x, y} : Finset (Fin (k + 3))).card = 4 := by
    simp [ne_of_dist hwu, ne_of_dist hxw, ne_of_dist hyx, ne_of_dist (hxw.trans hwu),
      ne_of_dist (hyx.trans hxw), ne_of_dist ((hyx.trans hxw).trans hwu)]
  have hs : ({u, w, x, y} : Finset (Fin (k + 3))) ⊆ Z := by
    simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff]
    exact ⟨hzero u hu', hzero w hw', hzero x hx', hzero y hy'⟩
  have h := Finset.card_le_card hs
  omega

private def baseMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 1, 0; 1, 0, 1; 1, 0, 0]

private lemma realizes_zero : OMA.S_mo_196691.Realizes 0 := by
  refine ⟨baseMatrix, ?_, ⟨5, ?_⟩, ?_⟩
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · intro i j
    fin_cases i <;> fin_cases j <;> decide
  · change baseMatrix.charpoly = (X ^ 3 - X - 1) * (X - 1) ^ 0
    rw [pow_zero, mul_one, Matrix.charpoly, Matrix.det_fin_three]
    norm_num [baseMatrix, Matrix.charmatrix_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Fin.ext_iff, map_ofNat] <;> ring

private lemma family : OMA.S_mo_196691.ExampleClassification := by
  intro k
  constructor
  · rintro ⟨A, hA, hp, hc⟩
    have ht := Matrix.trace_eq_neg_charpoly_coeff A
    rw [hc, Fintype.card_fin] at ht
    change A.trace = -((X ^ 3 - X - 1) * (X - 1) ^ k : ℤ[X]).coeff (k + 2) at ht
    rw [(family_coeff k).1, neg_neg] at ht
    obtain ⟨v, hv, hrow⟩ := scaling_vector A hA hc
    exact no_family_loops A hA hp ht v hv hrow
  · rintro rfl
    exact realizes_zero

end Mo196691

theorem OMA.solution : type_of% @OMA.S_mo_196691.main := by
  exact ⟨Mo196691.family, Mo196691.quadratic⟩
