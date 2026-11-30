import OMAStatements.S_arxiv_2508_17485

private lemma constant_of_cube_eq_one {x : RatFunc ℂ} (hx : x ^ 3 = 1) :
    ∃ z : ℂ, algebraMap ℂ (RatFunc ℂ) z = x := by
  let p : Polynomial ℂ := Polynomial.X ^ 3 - Polynomial.C 1
  have hp : p ≠ 0 := (Polynomial.monic_X_pow_sub_C 1 (by decide)).ne_zero
  apply (IsAlgClosed.splits p).mem_range_of_isRoot hp
  simp [p, Polynomial.IsRoot, hx]

theorem OMA.solution : type_of% @OMA.S_arxiv_2508_17485.main := by
  intro x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨b, hb⟩ := IsAlgClosed.exists_pow_nat_eq (1 - a ^ 3) (n := 3) (by decide)
    have h : a ^ 3 + b ^ 3 = 1 := by rw [hb]; ring
    refine ⟨algebraMap ℂ (RatFunc ℂ) b, ?_⟩
    simpa only [map_add, map_pow, map_one] using congrArg (algebraMap ℂ (RatFunc ℂ)) h
  · rintro ⟨y, hxy⟩
    by_cases hx : x = 0
    · exact ⟨0, by simpa using hx.symm⟩
    by_cases hy : y = 0
    · exact constant_of_cube_eq_one (by simpa [hy] using hxy)
    let a := x.num * y.denom
    let b := y.num * x.denom
    let c := x.denom * y.denom
    let f := algebraMap (Polynomial ℂ) (RatFunc ℂ)
    have ha : a ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hx) y.denom_ne_zero
    have hb : b ≠ 0 := mul_ne_zero (RatFunc.num_ne_zero hy) x.denom_ne_zero
    have hc : c ≠ 0 := mul_ne_zero x.denom_ne_zero y.denom_ne_zero
    have hxc : x = f a / f c := by
      calc
        x = f x.num / f x.denom := x.num_div_denom.symm
        _ = _ := by
          simp only [a, c, f, map_mul]
          rw [mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero y.denom_ne_zero)]
    have hyc : y = f b / f c := by
      calc
        y = f y.num / f y.denom := y.num_div_denom.symm
        _ = _ := by
          simp only [b, c, f, map_mul]
          rw [mul_comm (algebraMap (Polynomial ℂ) (RatFunc ℂ) x.denom),
            mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero x.denom_ne_zero)]
    have heq : a ^ 3 + b ^ 3 = c ^ 3 := by
      apply RatFunc.algebraMap_injective ℂ
      change f (a ^ 3 + b ^ 3) = f (c ^ 3)
      rw [map_add, map_pow, map_pow, map_pow]
      have h := (congrArg₂ (fun u v : RatFunc ℂ => u ^ 3 + v ^ 3) hxc hyc).symm.trans hxy
      rw [div_pow, div_pow, ← add_div] at h
      simpa using (div_eq_iff (pow_ne_zero _ (RatFunc.algebraMap_ne_zero hc))).mp h
    obtain ⟨d, a', _, c', ⟨hA, _, hC⟩, ⟨ua, _, uc⟩⟩ :=
      fermatLastTheoremWith'_polynomial (k := ℂ) (n := 3) (by decide) (by norm_num)
        a b c ha hb hc heq
    have hd : d ≠ 0 := by
      intro h
      exact hc (by simp [hC, h])
    obtain ⟨A, _, rfl⟩ := Polynomial.isUnit_iff.mp ua
    obtain ⟨C, _, rfl⟩ := Polynomial.isUnit_iff.mp uc
    refine ⟨A / C, ?_⟩
    rw [hxc, hA, hC, map_mul, map_mul,
      mul_div_mul_right _ _ (RatFunc.algebraMap_ne_zero hd), map_div₀]
    rfl
