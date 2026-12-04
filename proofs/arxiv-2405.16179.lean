import OMAStatements.S_arxiv_2405_16179

open OMA.S_arxiv_2405_16179 Polynomial

private def c0 : Cpx 4 := 0
private def cX : Cpx 4 := intermediate 0
private def c2X : Cpx 4 := ![2, 0, 0, 0]
private def c3X : Cpx 4 := ![3, 0, 0, 0]
private def cXY : Cpx 4 := ![1, 1, 0, 0]
private def c2Y : Cpx 4 := ![0, 2, 0, 0]
private def cY : Cpx 4 := intermediate 1
private def cA : Cpx 4 := intermediate 2
private def cS : Cpx 4 := intermediate 3

private def e1 : Edge 4 := (c0, cX)
private def e2 : Edge 4 := (c2X, c3X)
private def e3 : Edge 4 := (cXY, c2Y)
private def e4 : Edge 4 := (cY, c0)
private def e5 : Edge 4 := (cA, cS)
private def e6 : Edge 4 := (cS, cA)
private def e7 : Edge 4 := (cS, c0)
private def e8 : Edge 4 := (c0, cS)

private def netG : List (Edge 4) := [e1, e2, e3, e4, e5, e6, e7, e8]

private def vN (e : Edge 4) : ℕ := if e = e3 ∨ e = e4 then 2 else 1
private def dvZ (e : Edge 4) : ℤ := if e = e1 then -1 else if e = e2 then 1 else 0
private def vFlux (e : Edge 4) : ℝ := (vN e : ℝ)
private def dvFlux (e : Edge 4) : ℝ := (dvZ e : ℝ)

private lemma hvN : vN e1 = 1 ∧ vN e2 = 1 ∧ vN e3 = 2 ∧ vN e4 = 2 ∧
    vN e5 = 1 ∧ vN e6 = 1 ∧ vN e7 = 1 ∧ vN e8 = 1 := by decide

private lemma hdvZ : dvZ e1 = -1 ∧ dvZ e2 = 1 ∧ dvZ e3 = 0 ∧ dvZ e4 = 0 ∧
    dvZ e5 = 0 ∧ dvZ e6 = 0 ∧ dvZ e7 = 0 ∧ dvZ e8 = 0 := by decide

private lemma det_block2x2 {K : Type*} [CommRing K] (a b c d p q r s : K) :
    Matrix.det !![a, b, 0, 0; c, d, 0, 0; 0, 0, p, q; 0, 0, r, s] =
      (a * d - b * c) * (p * s - q * r) := by
  rw [Matrix.det_succ_row_zero]
  simp [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix, Fin.succAbove]
  ring

private lemma char_eq (z : ℂ) :
    charValue netG (fun e => (vFlux e : ℂ)) (fun _ => (1 : ℂ)) z =
      (z ^ 2 + (2 : ℂ) ^ 2) * (X ^ 2 + 3 * X + 1 : ℂ[X]).eval z := by
  have hm : (fun i j : Fin 4 => (if i = j then z else 0) -
      (netG.map fun e => ((e.2 i : ℂ) - e.1 i) * (vFlux e : ℂ) * (e.1 j : ℂ)).sum * 1) =
      !![z, 2, 0, 0; -2, z, 0, 0; 0, 0, z + 1, -1; 0, 0, -1, z + 2] := by
    simp only [netG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vFlux,
      hvN.1, hvN.2.1, hvN.2.2.1, hvN.2.2.2.1, hvN.2.2.2.2.1, hvN.2.2.2.2.2.1,
      hvN.2.2.2.2.2.2.1, hvN.2.2.2.2.2.2.2]
    simp only [e1, e2, e3, e4, e5, e6, e7, e8,
      c0, cX, c2X, c3X, cXY, c2Y, cY, cA, cS, intermediate]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp <;> ring
  rw [charValue, hm, det_block2x2]
  simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat]
  ring

private lemma deriv_coeff_eq :
    (charValue netG
      (fun e => C (vFlux e : ℂ) + X * C (dvFlux e : ℂ))
      (fun _ => C (1 : ℂ) + X * C (0 : ℂ))
      (C ((2 : ℂ) * Complex.I) + X * C (1 : ℂ))).coeff 1 = 0 := by
  set z : ℂ[X] := C ((2 : ℂ) * Complex.I) + X * C (1 : ℂ)
  have hm : (fun i j : Fin 4 => (if i = j then z else 0) -
      (netG.map fun e => ((e.2 i : ℂ[X]) - (e.1 i : ℂ[X])) *
        (C (vFlux e : ℂ) + X * C (dvFlux e : ℂ)) * (e.1 j : ℂ[X])).sum *
        (C (1 : ℂ) + X * C (0 : ℂ))) =
      !![z - 2 * X, 2, 0, 0; -2, z, 0, 0; 0, 0, z + 1, -1; 0, 0, -1, z + 2] := by
    simp only [netG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vFlux, dvFlux,
      hvN.1, hvN.2.1, hvN.2.2.1, hvN.2.2.2.1, hvN.2.2.2.2.1, hvN.2.2.2.2.2.1,
      hvN.2.2.2.2.2.2.1, hvN.2.2.2.2.2.2.2,
      hdvZ.1, hdvZ.2.1, hdvZ.2.2.1, hdvZ.2.2.2.1, hdvZ.2.2.2.2.1, hdvZ.2.2.2.2.2.1,
      hdvZ.2.2.2.2.2.2.1, hdvZ.2.2.2.2.2.2.2]
    simp only [e1, e2, e3, e4, e5, e6, e7, e8,
      c0, cX, c2X, c3X, cXY, c2Y, cY, cA, cS, intermediate]
    refine Matrix.ext fun i j => ?_
    fin_cases i <;> fin_cases j <;> simp [map_ofNat] <;> ring
  have hI : (C ((2 : ℂ) * Complex.I)) ^ 2 = -4 := by
    rw [← map_pow]
    have : ((2 : ℂ) * Complex.I) ^ 2 = -4 := by
      rw [mul_pow, Complex.I_sq]
      norm_num
    rw [this, map_neg, map_ofNat]
  have htop : (z - 2 * X) * z - 2 * (-2) = -X ^ 2 := by
    dsimp [z]
    rw [map_one, mul_one]
    linear_combination hI
  rw [charValue, hm, det_block2x2, htop, neg_mul, coeff_neg, sq, mul_assoc,
    coeff_X_mul, coeff_X_mul_zero, neg_zero]

private lemma hopf_netG : simpleHopf netG := by
  refine ⟨vFlux, dvFlux, fun _ => 1, fun _ => 0, 2, 1, X ^ 2 + 3 * X + 1, ?_, ?_, ?_, ?_,
    by norm_num, by simp, char_eq, ?_, ?_, deriv_coeff_eq⟩
  · intro e _
    simp only [vFlux, vN]
    split_ifs <;> norm_num
  · intro _; norm_num
  · intro i
    simp only [balance, netG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, vFlux,
      hvN.1, hvN.2.1, hvN.2.2.1, hvN.2.2.2.1, hvN.2.2.2.2.1, hvN.2.2.2.2.2.1,
      hvN.2.2.2.2.2.2.1, hvN.2.2.2.2.2.2.2]
    simp only [e1, e2, e3, e4, e5, e6, e7, e8,
      c0, cX, c2X, c3X, cXY, c2Y, cY, cA, cS, intermediate]
    fin_cases i <;> simp <;> norm_num
  · intro i
    simp only [balance, netG, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dvFlux,
      hdvZ.1, hdvZ.2.1, hdvZ.2.2.1, hdvZ.2.2.2.1, hdvZ.2.2.2.2.1, hdvZ.2.2.2.2.2.1,
      hdvZ.2.2.2.2.2.2.1, hdvZ.2.2.2.2.2.2.2]
    simp only [e1, e2, e3, e4, e5, e6, e7, e8,
      c0, cX, c2X, c3X, cXY, c2Y, cY, cA, cS, intermediate]
    fin_cases i <;> simp
    norm_num
  · intro b hb
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_one, eval_ofNat] at hb
    have him := congr_arg Complex.im hb
    simp [pow_two] at him
    linarith
  · left
    simp

private lemma not_hopf_erased : ¬ simpleHopf (netG.erase e6) := by
  rintro ⟨v, _, _, _, _, _, _, hv, _, hbal, _⟩
  have hmem : e5 ∈ netG.erase e6 := by decide
  have hpos : 0 < v e5 := hv e5 hmem
  have hb2 := hbal 2
  have her : netG.erase e6 = [e1, e2, e3, e4, e5, e7, e8] := by decide
  rw [her] at hb2
  simp only [e5, cA, cS] at hpos
  simp [balance, e1, e2, e3, e4, e5, e7, e8,
    c0, cX, c2X, c3X, cXY, c2Y, cY, cA, cS, intermediate] at hb2
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_16179.main) := by
  intro hmain
  have hiff := hmain 4 netG 3 cA c0 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
  exact not_hopf_erased (hiff.mp hopf_netG)
