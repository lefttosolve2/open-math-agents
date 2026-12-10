import OMAStatements.S_mo_204138

open Polynomial Polynomial.Chebyshev

namespace OMA.S_mo_204138

private def vertex {m : ℕ} (i : Fin m) (j : Fin m) : ℝ :=
  if j = i then 1 else 0

private noncomputable def indicator {m : ℕ} (i : Fin m) : MvPolynomial (Fin m) ℝ :=
  ∏ j : Fin m, if j = i then MvPolynomial.X j else 1 - MvPolynomial.X j

private lemma eval_indicator_of_ne {m : ℕ} {i : Fin m} {x : Fin m → ℝ}
    (hx : x ∈ cube m) (hne : x ≠ vertex i) : MvPolynomial.eval x (indicator i) = 0 := by
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
  rw [indicator, map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  by_cases hji : j = i
  · have hz : x j = 0 := (hx j).resolve_right (by simpa [vertex, hji] using hj)
    subst j
    simp [hz]
  · have ho : x j = 1 := (hx j).resolve_left (by simpa [vertex, hji] using hj)
    simp [hji, ho]

private lemma eval_indicator_self {m : ℕ} (i : Fin m) :
    MvPolynomial.eval (vertex i) (indicator i) = 1 := by
  rw [indicator, map_prod]
  apply Finset.prod_eq_one
  intro j _
  by_cases hji : j = i <;> simp [hji, vertex]

private lemma vertex_mem_cube {m : ℕ} (i : Fin m) : vertex i ∈ cube m := by
  intro j
  by_cases hji : j = i <;> simp [vertex, hji]

private lemma vertex_injective {m : ℕ} : Function.Injective (@vertex m) := by
  intro i j h
  by_contra hij
  have hi := congrFun h i
  simp [vertex, hij] at hi

private lemma at_samples {flag : Bool} {a b c r : ℝ} {d m : ℕ}
    (hd : degreeSuffices flag a b c r d) (g : Fin m → ℝ)
    (hg : ∀ i, g i ∈ Set.Icc a b) (hne : ∃ i j, g i ≠ g j) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval 0 = 0 ∧
      ∀ i, p.eval (g i) ∈ Set.Icc c r := by
  let f : MvPolynomial (Fin m) ℝ :=
    ∑ i : Fin m, MvPolynomial.C (g i) * indicator i
  have hf (i : Fin m) : MvPolynomial.eval (vertex i) f = g i := by
    rw [show f = _ by rfl, map_sum, Finset.sum_eq_single i]
    · simp [eval_indicator_self]
    · intro j _ hji
      have hij : vertex i ≠ vertex j := fun heq => hji (vertex_injective heq).symm
      simp [eval_indicator_of_ne (vertex_mem_cube i) hij]
    · simp
  have hf0 (x : Fin m → ℝ) (hx : x ∈ cube m \ Set.range vertex) :
      MvPolynomial.eval x f = 0 := by
    rw [show f = _ by rfl, map_sum]
    apply Finset.sum_eq_zero
    intro j _
    have hj : x ≠ vertex j := fun he => hx.2 ⟨j, he.symm⟩
    simp [eval_indicator_of_ne hx.1 hj]
  have hsub : Set.range (@vertex m) ⊆ cube m := by
    rintro _ ⟨i, rfl⟩
    exact vertex_mem_cube i
  have hzero : (0 : Fin m → ℝ) ∈ cube m \ Set.range vertex := by
    refine ⟨fun _ => Or.inl rfl, ?_⟩
    rintro ⟨i, hi⟩
    have h := congrFun hi i
    simp [vertex] at h
  obtain ⟨p, hp, hp0, hp1⟩ :=
    hd m (cube m \ Set.range vertex) (Set.range vertex)
      (Set.sdiff_union_of_subset hsub) Set.disjoint_sdiff_left f hf0
      (by rintro _ ⟨i, rfl⟩; simpa only [hf] using hg i)
      (by
        intro _
        obtain ⟨i, j, hij⟩ := hne
        exact ⟨vertex i, ⟨i, rfl⟩, vertex j, ⟨j, rfl⟩, by simpa only [hf] using hij⟩)
  refine ⟨p, hp, ?_, ?_⟩
  · simpa only [hf0 0 hzero] using hp0 0 hzero
  · intro i
    simpa only [hf] using hp1 (vertex i) ⟨i, rfl⟩

private lemma node_eval_bound {d : ℕ} {p : ℝ[X]} (hp : p.natDegree ≤ d)
    (hn : ∀ i ≤ d, |p.eval (node d i)| ≤ 1) {x : ℝ} (hx : 1 ≤ x) :
    p.eval x ≤ (T ℝ (d : ℤ)).eval x := by
  let s := Finset.range (d + 1)
  have heval (q : ℝ[X]) (hq : q.natDegree ≤ d) :
      q.eval x =
        ∑ i ∈ s, (q.eval (node d i) / ∏ j ∈ s.erase i, (node d i - node d j)) *
          (∏ j ∈ s.erase i, (x - node d j)) := by
    have hdeg : q.degree < s.card := by
      simpa [s] using lt_of_le_of_lt (degree_le_of_natDegree_le hq)
        (show (d : WithBot ℕ) < ((d + 1 : ℕ) : WithBot ℕ) by exact_mod_cast Nat.lt_succ_self d)
    have he := Lagrange.eq_interpolate (strictAntiOn_node d).injOn hdeg
    nth_rw 1 [he]
    simp only [Lagrange.interpolate_eq_sum, eval_finsetSum, eval_mul, eval_C, eval_prod,
      eval_sub, eval_X, s]
  rw [heval p hp, heval _ (by simp [natDegree_T])]
  apply Finset.sum_le_sum
  intro i hi
  have hid : i ≤ d := Finset.mem_range_succ_iff.mp hi
  have hTi : (T ℝ (d : ℤ)).eval (node d i) = (-1) ^ i :=
    eval_T_real_node (Finset.mem_Iic.mpr hid)
  let w : ℝ := ∏ j ∈ s.erase i, (node d i - node d j)
  let v : ℝ := (-1) ^ i
  have hw : 0 < v * w := zero_lt_prod_node_sub_node hid
  have hv : v * v = 1 := by simp [v, ← mul_pow]
  have hv0 : v ≠ 0 := by positivity
  have hnum : v * p.eval (node d i) ≤ 1 := by
    apply le_of_abs_le
    simpa [v, abs_mul] using hn i hid
  have hdiv : p.eval (node d i) / w ≤ v / w := calc
    _ = (v * p.eval (node d i)) / (v * w) := (mul_div_mul_left _ _ hv0).symm
    _ ≤ (v * v) / (v * w) := by rw [hv]; exact div_le_div_of_nonneg_right hnum hw.le
    _ = _ := mul_div_mul_left _ _ hv0
  rw [hTi]
  exact mul_le_mul_of_nonneg_right hdiv
    (Finset.prod_nonneg fun j _ => sub_nonneg.mpr ((node_mem_Icc (n := d) (i := j)).2.trans hx))

private noncomputable def rescale (a b : ℝ) (p : ℝ[X]) : ℝ[X] := C a + C b * p

private lemma eval_rescale (a b x : ℝ) (p : ℝ[X]) :
    (rescale a b p).eval x = a + b * p.eval x := by simp [rescale]

private lemma degree_rescale (a b : ℝ) (p : ℝ[X]) :
    (rescale a b p).natDegree ≤ p.natDegree := by
  rw [rescale, natDegree_C_add]
  exact natDegree_mul_le.trans (by simp)

private lemma rescale_comp_le (a b c r : ℝ) (p : ℝ[X]) :
    (rescale c r (p.comp (rescale a b X))).natDegree ≤ p.natDegree := by
  apply (degree_rescale _ _ _).trans (natDegree_comp_le.trans _)
  exact (Nat.mul_le_mul_left p.natDegree ((degree_rescale _ _ _).trans natDegree_X_le)).trans_eq
    (Nat.mul_one _)

private lemma endpoint_bounds {e : ℝ} (he : (1 / 2 : ℝ) ≤ e) (he' : e < 1) :
    1 < endpoint e ∧ endpoint e ≤ 9 := by
  have hd : 0 < 3 * e - 1 := by linarith
  have hl : 1 < (1 + e) / (3 * e - 1) := (lt_div_iff₀ hd).mpr (by linarith)
  have hu : (1 + e) / (3 * e - 1) ≤ 3 := (div_le_iff₀ hd).mpr (by linarith)
  unfold endpoint
  constructor
  · simpa using pow_lt_pow_left₀ hl zero_le_one (by decide : 2 ≠ 0)
  · have hh := pow_le_pow_left₀ (by linarith : 0 ≤ (1 + e) / (3 * e - 1)) hu 2
    norm_num at hh
    exact hh

private lemma forward_iff {e R : ℝ} (he : 0 < e) (he' : e < 1) (hR : 1 < R) (d : ℕ) :
    degreeSuffices true (1 - e) (1 + e) 1 R d ↔
      R + 1 ≤ (R - 1) * (T ℝ (d : ℤ)).eval (1 / e) := by
  have hR' : 0 < R - 1 := sub_pos.mpr hR
  have hnum : 0 < R + 1 := by linarith
  have hx : 1 ≤ 1 / e := (le_div_iff₀ he).mpr (by linarith)
  constructor
  · intro hs
    let g : Fin (d + 3) → ℝ := fun i =>
      if i.val ≤ d then 1 - e * node d i.val
      else if i.val = d + 1 then 1 - e else 1 + e
    have hg (i : Fin (d + 3)) : g i ∈ Set.Icc (1 - e) (1 + e) := by
      unfold g
      split
      · have hn : node d i.val ∈ Set.Icc (-1) 1 := node_mem_Icc
        exact ⟨by nlinarith [mul_le_mul_of_nonneg_left hn.2 he.le],
          by nlinarith [mul_le_mul_of_nonneg_left hn.1 he.le]⟩
      · split <;> constructor <;> linarith
    have hne : ∃ i j, g i ≠ g j := by
      refine ⟨⟨d + 1, by omega⟩, ⟨d + 2, by omega⟩, ?_⟩
      simp only [g, show ¬ d + 1 ≤ d by omega, show ¬ d + 2 ≤ d by omega,
        show d + 2 ≠ d + 1 by omega, if_false, if_true]
      linarith
    obtain ⟨p, hp, hp0, hps⟩ := at_samples hs g hg hne
    let q := rescale ((R + 1) / (R - 1)) (-2 / (R - 1)) (p.comp (rescale 1 (-e) X))
    have hq : q.natDegree ≤ d := (rescale_comp_le _ _ _ _ _).trans hp
    have hqeval (t : ℝ) :
        q.eval t = (R + 1 - 2 * p.eval (1 - e * t)) / (R - 1) := by
      simp only [q, eval_rescale, eval_comp, eval_X, neg_mul, ← sub_eq_add_neg]
      field_simp [hR'.ne'] <;> ring
    have hnodes (i : ℕ) (hi : i ≤ d) : |q.eval (node d i)| ≤ 1 := by
      have hi' : i < d + 3 := by omega
      have hy := hps ⟨i, hi'⟩
      simp only [g, hi, if_true] at hy
      rw [hqeval, abs_le]
      constructor
      · rw [le_div_iff₀ hR']
        linarith [hy.2]
      · rw [div_le_iff₀ hR']
        linarith [hy.1]
    have hb := node_eval_bound hq hnodes hx
    have hzero : 1 - e * (1 / e) = 0 := by simp [he.ne']
    rw [hqeval, hzero, hp0] at hb
    rw [mul_comm (R - 1)]
    apply (div_le_iff₀ hR').mp
    simpa using hb
  · intro hd
    intro n S₀ S₁ _ _ f hf0 hf1 _
    let td := T ℝ (d : ℤ)
    let v := td.eval (1 / e)
    let k := (R + 1) / (2 * v)
    have hv : 0 < v := lt_of_lt_of_le zero_lt_one (one_le_eval_T_real _ hx)
    have hk : 0 ≤ k := by dsimp [k]; positivity
    have hk' : k ≤ (R - 1) / 2 := by
      apply (div_le_iff₀ (by positivity : 0 < 2 * v)).mpr
      calc
        R + 1 ≤ (R - 1) * v := hd
        _ = (R - 1) / 2 * (2 * v) := by ring
    let p := rescale ((R + 1) / 2) (-k) (td.comp (rescale (1 / e) (-1 / e) X))
    have hdeg : p.natDegree ≤ d :=
      (rescale_comp_le _ _ _ _ _).trans (by simp [td, natDegree_T])
    have hp0 : p.eval 0 = 0 := by
      simp only [p, eval_rescale, eval_comp, eval_X, mul_zero, add_zero]
      change (R + 1) / 2 + -( (R + 1) / (2 * v)) * v = 0
      field_simp [hv.ne'] <;> ring
    exact ⟨p, hdeg, fun x h => by rw [hf0 x h, hp0], fun x h => by
      let t := MvPolynomial.eval x f
      have ht : t ∈ Set.Icc (1 - e) (1 + e) := hf1 x h
      have ha : (1 - t) / e ∈ Set.Icc (-1) 1 := by
        exact ⟨(le_div_iff₀ he).mpr (by linarith [ht.2]),
          (div_le_iff₀ he).mpr (by linarith [ht.1])⟩
      have hs : td.eval ((1 - t) / e) ∈ Set.Icc (-1) 1 := eval_T_real_mem_Icc _ ha
      have hm₁ := mul_le_mul_of_nonneg_left hs.1 hk
      have hm₂ := mul_le_mul_of_nonneg_left hs.2 hk
      have hp : p.eval t = (R + 1) / 2 - k * td.eval ((1 - t) / e) := by
        have heq : 1 / e + (-1 / e) * t = (1 - t) / e := by rw [sub_div]; ring
        simp only [p, eval_rescale, eval_comp, eval_X]
        rw [heq, neg_mul]
        exact (sub_eq_add_neg _ _).symm
      change p.eval t ∈ Set.Icc 1 R
      rw [hp]
      exact ⟨by linarith, by linarith⟩⟩

private lemma linear_threshold {e : ℝ} (he : (1 / 2 : ℝ) ≤ e) :
    (1 - e) * endpoint e ≤ 1 + e ↔ (3 / 5 : ℝ) ≤ e := by
  have hd : 0 < 3 * e - 1 := by linarith
  have hpos : 0 < (1 + e) * (2 * e) := by positivity
  rw [endpoint, div_pow, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (3 * e - 1) ^ 2)]
  rw [← sub_nonneg]
  have h : (1 + e) * (3 * e - 1) ^ 2 - (1 - e) * (1 + e) ^ 2 =
      ((1 + e) * (2 * e)) * (5 * e - 3) := by ring
  rw [h, mul_nonneg_iff_of_pos_left hpos]
  constructor <;> intro h' <;> linarith

private lemma converse_least {e : ℝ} (he : (1 / 2 : ℝ) ≤ e) (he' : e < 1) :
    IsLeast {d : ℕ | degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) d}
      (if (3 / 5 : ℝ) ≤ e then 1 else 2) := by
  obtain ⟨hR, hR₉⟩ := endpoint_bounds he he'
  have get_samples (d : ℕ) (hd : degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) d) :
      ∃ p : ℝ[X], p.natDegree ≤ d ∧ p.eval 0 = 0 ∧
        p.eval 1 ∈ Set.Icc (1 - e) (1 + e) ∧ p.eval (endpoint e) ∈ Set.Icc (1 - e) (1 + e) := by
    let g : Fin 2 → ℝ := ![1, endpoint e]
    have hg (i : Fin 2) : g i ∈ Set.Icc 1 (endpoint e) := by
      fin_cases i <;> simp [g, hR.le]
    obtain ⟨p, hp, h0, h⟩ := at_samples hd g hg
      ⟨0, 1, by simpa [g] using ne_of_lt hR⟩
    exact ⟨p, hp, h0, h 0, h 1⟩
  have degree_one : degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) 1 ↔ (3 / 5 : ℝ) ≤ e := by
    constructor
    · intro hd
      obtain ⟨p, hp, h0, h1, hr⟩ := get_samples 1 hd
      obtain ⟨u, v, rfl⟩ := exists_eq_X_add_C_of_natDegree_le_one hp
      have hv : v = 0 := by simpa using h0
      have hu : 1 - e ≤ u := by simpa [hv] using h1.1
      have hur : u * endpoint e ≤ 1 + e := by simpa [hv] using hr.2
      exact (linear_threshold he).mp
        ((mul_le_mul_of_nonneg_right hu (by linarith)).trans hur)
    · intro hlin n S₀ S₁ _ _ f hf0 hf1 _
      have hl := (linear_threshold he).mpr hlin
      refine ⟨rescale 0 (1 - e) X, (degree_rescale _ _ _).trans natDegree_X_le,
        fun x hx => by simp [eval_rescale, hf0 x hx], ?_⟩
      intro x hx
      rw [eval_rescale, eval_X, zero_add]
      have hn : 0 ≤ 1 - e := by linarith
      exact ⟨by simpa using mul_le_mul_of_nonneg_left (hf1 x hx).1 hn,
        (mul_le_mul_of_nonneg_left (hf1 x hx).2 hn).trans hl⟩
  have degree_two : degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) 2 := by
    intro n S₀ S₁ _ _ f hf0 hf1 _
    let p : ℝ[X] := C (1 / 18) * X * rescale 10 (-1) X
    have hdeg : p.natDegree ≤ 2 := natDegree_mul_le.trans <|
      add_le_add (natDegree_mul_le.trans (by simp)) ((degree_rescale _ _ _).trans natDegree_X_le)
    refine ⟨p, hdeg, fun x hx => by simp [p, hf0 x hx], ?_⟩
    intro x hx
    let t := MvPolynomial.eval x f
    have ht : 1 ≤ t := (hf1 x hx).1
    have ht' : t ≤ 9 := (hf1 x hx).2.trans hR₉
    have hl := mul_nonneg (sub_nonneg.mpr ht) (sub_nonneg.mpr ht')
    have hu := sq_nonneg (t - 5)
    change p.eval t ∈ Set.Icc _ _
    simp only [p, eval_mul, eval_C, eval_X, eval_rescale]
    exact ⟨by nlinarith, by nlinarith⟩
  by_cases ht : (3 / 5 : ℝ) ≤ e
  · rw [if_pos ht]
    refine ⟨degree_one.mpr ht, ?_⟩
    intro d hd
    change degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) d at hd
    by_contra! hlt
    obtain ⟨p, hp, h0, h1, _⟩ := get_samples d hd
    have hp0 : p.natDegree ≤ 0 := by omega
    have hconst : p.eval 1 = p.eval 0 := by rw [eq_C_of_natDegree_le_zero hp0]; simp
    linarith [h1.1]
  · rw [if_neg ht]
    refine ⟨degree_two, ?_⟩
    intro d hd
    change degreeSuffices false 1 (endpoint e) (1 - e) (1 + e) d at hd
    by_contra! hlt
    apply ht (degree_one.mp ?_)
    intro n S₀ S₁ hun hdis f hf0 hf1 hnc
    obtain ⟨p, hp, hp0, hp1⟩ := hd n S₀ S₁ hun hdis f hf0 hf1 hnc
    exact ⟨p, by omega, hp0, hp1⟩

end OMA.S_mo_204138

open OMA.S_mo_204138 in
theorem OMA.solution : type_of% @OMA.S_mo_204138.main := by
  intro e he he'
  exact ⟨forward_iff (by linarith) he' (endpoint_bounds he he').1, converse_least he he'⟩
