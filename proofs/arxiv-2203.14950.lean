import OMAStatements.S_arxiv_2203_14950

open OMA.S_arxiv_2203_14950

private theorem gap_pos {positions : ℤ → ℝ} (h : StrictMono positions) (i : ℤ) : 0 < gap positions i :=
  lt_min (sub_pos.mpr (h (by omega))) (sub_pos.mpr (h (by omega)))

private theorem term_nonneg {n : ℕ} {positions : ℤ → ℝ} (h : StrictMono positions)
    {t : Fin n → ℝ} (ht : ∀ i, 0 ≤ t i) (a : ℝ) (p : Fin n × Fin n) :
    0 ≤ term positions t a p := by
  unfold term
  split
  · exact le_rfl
  · exact mul_nonneg
      (mul_nonneg (Real.rpow_nonneg (gap_pos h _).le _) (Real.rpow_nonneg (gap_pos h _).le _))
      (div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _))

private theorem reflect (n : ℕ) (a C : ℝ) (h : bound n a C) : bound n (2-a) C := by
  intro positions hpos t ht
  convert h positions hpos t ht using 1
  apply Fintype.sum_equiv (Equiv.prodComm (Fin n) (Fin n))
  rintro ⟨i, j⟩
  change term positions t (2-a) (i, j) = term positions t a (j, i)
  have he : 2 - (2 - a) = a := by ring
  by_cases hij : i = j
  · subst j
    simp [term]
  · simp only [term, Prod.fst, Prod.snd, if_neg hij, if_neg (Ne.symm hij), he]
    ring

private theorem weighted_product (x y z a b θ : ℝ) (hx : 0 < x) (hy : 0 < y) (hz : 0 ≤ z) :
    (x^(2-a)*y^a*z)^θ * (x^(2-b)*y^b*z)^(1-θ) =
      x^(2-(θ*a+(1-θ)*b))*y^(θ*a+(1-θ)*b)*z := by
  have hmul (c r : ℝ) :
      (x^(2-c)*y^c*z)^r = x^((2-c)*r)*y^(c*r)*z^r := by
    rw [Real.mul_rpow (by positivity) hz,
      Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg hy.le _),
      ← Real.rpow_mul hx.le, ← Real.rpow_mul hy.le]
  rw [hmul a θ, hmul b (1-θ)]
  calc
    _ = (x^((2-a)*θ) * x^((2-b)*(1-θ))) * (y^(a*θ) * y^(b*(1-θ))) *
        (z^θ * z^(1-θ)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hx, ← Real.rpow_add hy, ← Real.rpow_add' hz (by linarith : θ+(1-θ) ≠ 0)]
      rw [show θ+(1-θ) = 1 by ring, Real.rpow_one]
      congr 2 <;> ring

private theorem interpolate (n : ℕ) (a b θ C D : ℝ) (hθ : 0 < θ) (hθ' : θ < 1)
    (hC : 0 ≤ C) (hD : 0 ≤ D) (ha : bound n a C) (hb : bound n b D) :
    bound n (θ*a+(1-θ)*b) (C^θ * D^(1-θ)) := by
  intro positions hpos t ht
  let f := term positions t a
  let g := term positions t b
  have hfn p : 0 ≤ f p := term_nonneg hpos ht a p
  have hgn p : 0 ≤ g p := term_nonneg hpos ht b p
  have hθc : 0 < 1-θ := by linarith
  have heq p : term positions t (θ*a+(1-θ)*b) p = f p ^ θ * g p ^ (1-θ) := by
    rcases p with ⟨i, j⟩
    dsimp [f, g, term]
    by_cases hij : i = j
    · simp [hij, Real.zero_rpow hθ.ne', Real.zero_rpow hθc.ne']
    · simp only [if_neg hij]
      exact (weighted_product _ _ _ a b θ (gap_pos hpos _) (gap_pos hpos _)
        (div_nonneg (mul_nonneg (ht _) (ht _)) (sq_nonneg _))).symm
  simp_rw [heq]
  have hHolder := Real.inner_le_Lp_mul_Lq_of_nonneg
    (s := Finset.univ) (f := fun p => f p ^ θ) (g := fun p => g p ^ (1-θ))
    (Real.HolderConjugate.inv_one_sub_inv hθ hθ')
    (fun p _ => Real.rpow_nonneg (hfn p) _) (fun p _ => Real.rpow_nonneg (hgn p) _)
  simp only [one_div, inv_inv, Real.rpow_rpow_inv (hfn _) hθ.ne',
    Real.rpow_rpow_inv (hgn _) hθc.ne'] at hHolder
  let M := ∑ i, (t i)^2
  have hM : 0 ≤ M := Finset.sum_nonneg fun i _ => sq_nonneg (t i)
  refine hHolder.trans ?_
  calc
    _ ≤ ((C*M)^θ) * ((D*M)^(1-θ)) := by
      have hfSum : 0 ≤ ∑ p, f p := Finset.sum_nonneg fun p _ => hfn p
      have hgSum : 0 ≤ ∑ p, g p := Finset.sum_nonneg fun p _ => hgn p
      exact mul_le_mul
        (Real.rpow_le_rpow hfSum (ha positions hpos t ht) hθ.le)
        (Real.rpow_le_rpow hgSum (hb positions hpos t ht) hθc.le)
        (Real.rpow_nonneg hgSum _) (Real.rpow_nonneg (mul_nonneg hC hM) _)
    _ = C^θ * D^(1-θ) * M := by
      rw [Real.mul_rpow hC hM, Real.mul_rpow hD hM]
      calc
        _ = C^θ * D^(1-θ) * (M^θ * M^(1-θ)) := by ring
        _ = _ := by
          rw [← Real.rpow_add' hM (by linarith : θ+(1-θ) ≠ 0),
            show θ+(1-θ) = 1 by ring, Real.rpow_one]

theorem OMA.solution : type_of% @OMA.S_arxiv_2203_14950.main := by
  intro n
  refine ⟨fun a C => ⟨reflect n a C, ?_⟩, interpolate n, ?_⟩
  · intro h
    convert reflect n (2-a) C h using 2
    ring
  · intro a b C _ hab hb hC ha
    rcases hab.lt_or_eq with hab | rfl
    · let θ := (2-a-b)/(2*(1-a))
      have ha' : a < 1 := hab.trans_le hb
      have hz : 0 < 2*(1-a) := by linarith
      have hθ : 0 < θ := div_pos (by linarith) hz
      have hθ' : θ < 1 := (div_lt_one hz).mpr (by linarith)
      have he : θ*a+(1-θ)*(2-a) = b := by
        dsimp [θ]
        field_simp [show 1-a ≠ 0 by linarith]
        <;> ring
      have hpow : C^θ * C^(1-θ) = C := by
        rw [← Real.rpow_add' hC (by linarith : θ+(1-θ) ≠ 0),
          show θ+(1-θ) = 1 by ring, Real.rpow_one]
      simpa only [he, hpow] using interpolate n a (2-a) θ C C hθ hθ' hC hC ha (reflect n a C ha)
    · exact ha
