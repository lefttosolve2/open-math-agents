import OMAStatements.S_arxiv_2405_16179

open OMA.S_arxiv_2405_16179 Polynomial

namespace ReverseReaction

private abbrev zeroC : Cpx 3 := ![0, 0, 0]
private abbrev x : Cpx 3 := ![1, 0, 0]
private abbrev xz : Cpx 3 := ![1, 1, 0]
private abbrev xzzz : Cpx 3 := ![1, 3, 0]
private abbrev zzz : Cpx 3 := ![0, 3, 0]
private abbrev y : Cpx 3 := ![0, 0, 1]

private abbrev reduced : List (Edge 3) :=
  [(zeroC, x), (x, xz), (xzzz, zzz), (xz, y), (y, zeroC)]
private abbrev full : List (Edge 3) := (y, xz) :: reduced

private def amount (e : Edge 3) : ℕ :=
  if e = (zeroC, x) then 11 else if e = (xzzz, zzz) then 10 else
  if e = (xz, y) then 4 else if e = (y, xz) then 3 else 1

private abbrev flux (e : Edge 3) : ℝ := (amount e : ℝ)

private lemma atZero {K : Type*} (a b c : K) : ![a,b,c] (0 : Fin 3) = a := rfl
private lemma atOne {K : Type*} (a b c : K) : ![a,b,c] (1 : Fin 3) = b := rfl
private lemma atTwo {K : Type*} (a b c : K) : ![a,b,c] (2 : Fin 3) = c := rfl

private lemma intermediate_eq : intermediate (2 : Fin 3) = y := by decide

private lemma full_char {K : Type*} [CommRing K] (u z : K) :
    charValue full (fun e => (amount e : K))
      ![1, 1, u] z =
      z^3 + (18+4*u)*z^2 + (-46+48*u)*z + 44*u := by
  unfold charValue
  refine (Matrix.det_fin_three _).trans ?_
  norm_num +decide [full, reduced, amount, x, zzz, zeroC, xz, xzzz, y, atZero, atOne, atTwo, Matrix.cons_val] <;> ring

private lemma allow : simpleHopf full := by
  let w := Real.sqrt 2
  let a : ℂ := (w : ℂ) * Complex.I
  let s : ℂ := (-85 + 37*a)/81
  have hw : 0 < w := Real.sqrt_pos.2 (by norm_num)
  have hw2 : (w : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have ha : a^2 = -2 := by simp [a, mul_pow, hw2, Complex.I_sq]
  refine ⟨flux, fun _ => 0, (fun _ => 1), ![0,0,1], w, s, X + C 22, ?_, ?_, ?_, ?_, hw, ?_, ?_, ?_, ?_, ?_⟩
  · intro e _
    unfold flux amount
    split_ifs <;> norm_num
  · intro i
    norm_num
  · intro i
    fin_cases i <;> norm_num +decide [balance, full, reduced, flux, amount, x, zzz, zeroC, xz, xzzz, y, atZero, atOne, atTwo, Matrix.cons_val]
  · intro i
    simp [balance]
  · norm_num [s, a, Complex.div_re, Complex.mul_re, Complex.normSq_apply]
  · intro z
    have hone : (fun _ : Fin 3 => (1 : ℂ)) = ![1,1,1] := by
      funext i
      fin_cases i <;> rfl
    simp only [flux, Complex.ofReal_natCast, Complex.ofReal_one, hone]
    rw [full_char]
    simp [hw2]
    ring
  · intro b hb
    have h := congrArg Complex.re hb
    norm_num [Complex.mul_re] at h
  · left
    norm_num
  · change (charValue full _ _ (C a + X * C s)).coeff 1 = 0
    have hh : charValue full
        (fun e => C (flux e : ℂ) + X * C ((0 : ℝ) : ℂ))
        (fun i => C (((1 : ℝ) : ℂ)) + X * C ((![0,0,1] i : ℝ) : ℂ))
        (C a + X * C s) =
        (C a + X*C s)^3 + (18+4*(1+X))*(C a + X*C s)^2 +
        (-46+48*(1+X))*(C a + X*C s) + 44*(1+X) := by
      have hvec : (fun i : Fin 3 => C (1 : ℂ) + X * C ((![0,0,1] i : ℝ) : ℂ)) =
          ![1, 1, 1+X] := by
        funext i
        fin_cases i <;> norm_num [atZero, atOne, atTwo, Matrix.cons_val]
      simp only [Complex.ofReal_one, Complex.ofReal_zero, map_zero, mul_zero, add_zero,
        flux, Complex.ofReal_natCast, map_natCast, hvec]
      exact full_char (1 + X : ℂ[X]) (C a + X * C s)
    rw [hh]
    norm_num [pow_succ, Polynomial.mul_coeff_one, Polynomial.mul_coeff_zero, Polynomial.coeff_C, Polynomial.coeff_one]
    dsimp only [s]
    linear_combination ((3 * (-85+37*a)/81) + 4 + 44*37/81) * ha

private lemma reduced_char (v : Edge 3 → ℝ) (h : Fin 3 → ℝ) (a : ℂ)
    (hvz : v (x,xz) = v (xz,y)) : charValue reduced (fun e => (v e : ℂ)) (fun i => (h i : ℂ)) a =
      (a + ((v (xzzz,zzz) + v (xz,y)) * h 0 : ℝ)) *
      (a + (v (xz,y) * h 1 : ℝ)) * (a + (v (y,zeroC) * h 2 : ℝ)) := by
    unfold charValue
    refine (Matrix.det_fin_three _).trans ?_
    simp only [reduced, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Prod.fst, Prod.snd]
    simp only [hvz]
    norm_num +decide [x, zzz, zeroC, xz, xzzz, y, atZero, atOne, atTwo, Matrix.cons_val, Complex.ofReal_mul, Complex.ofReal_add]
    exact Or.inl (Or.inl (by ring))

private lemma prohibit : ¬ simpleHopf reduced := by
  rintro ⟨v, dv, h, dh, w, s, q, hv, hh, hb, _, hw, _, hp, _⟩
  have hz := hb (1 : Fin 3)
  norm_num [balance, reduced, x, zzz, zeroC, xz, xzzz, y, atZero, atOne, atTwo, Matrix.cons_val] at hz
  have hvz : v (x,xz) = v (xz,y) := by linarith
  let a : ℂ := (w : ℂ) * Complex.I
  have hroot := hp a
  have ha : a^2 + (w : ℂ)^2 = 0 := by simp [a, mul_pow, Complex.I_sq] <;> ring
  rw [ha, zero_mul] at hroot
  have hn (t : ℝ) : a + (t : ℂ) ≠ 0 := by
    intro ht
    have hi := congrArg Complex.im ht
    simp [a, Complex.mul_im] at hi
    linarith
  rw [reduced_char v h a hvz] at hroot
  exact (mul_ne_zero (mul_ne_zero (hn _) (hn _)) (hn _)) hroot

end ReverseReaction

open ReverseReaction in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_2405_16179.main) := by
  intro conjecture
  have h := conjecture 3 full 2 xz zeroC (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [intermediate_eq] at h
  exact prohibit (h.mp allow)
