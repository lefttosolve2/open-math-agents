import OMAReductions.R_mo_264127_R1
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic

namespace Mo264127H1

-- Computable exponential-polynomial engine for terms c * (t if b else 1) * exp(-mu * t)
private noncomputable def evalTerm (x : ℤ × Bool × ℕ) (t : ℝ) : ℝ :=
  (x.1 : ℝ) * (if x.2.1 then t else 1) * Real.exp (-(x.2.2 : ℝ) * t)

private noncomputable def evalEP : List (ℤ × Bool × ℕ) → ℝ → ℝ
  | [], _ => 0
  | x :: xs, t => evalTerm x t + evalEP xs t

private lemma evalEP_append (l₁ l₂ : List (ℤ × Bool × ℕ)) (t : ℝ) :
    evalEP (l₁ ++ l₂) t = evalEP l₁ t + evalEP l₂ t := by
  induction l₁ with
  | nil => simp [evalEP]
  | cons x xs ih => simp [evalEP, ih, add_assoc]

private def scaleEP (a : ℤ) (l : List (ℤ × Bool × ℕ)) : List (ℤ × Bool × ℕ) :=
  l.map fun x => (a * x.1, x.2.1, x.2.2)

private lemma evalEP_scaleEP (a : ℤ) (l : List (ℤ × Bool × ℕ)) (t : ℝ) :
    evalEP (scaleEP a l) t = (a : ℝ) * evalEP l t := by
  induction l with
  | nil => simp [scaleEP, evalEP]
  | cons x xs ih =>
    change evalTerm (a * x.1, x.2.1, x.2.2) t + evalEP (scaleEP a xs) t =
      (a : ℝ) * (evalTerm x t + evalEP xs t)
    rw [ih]
    simp only [evalTerm, Int.cast_mul]
    ring

private def derivTerm (x : ℤ × Bool × ℕ) : List (ℤ × Bool × ℕ) :=
  if x.2.1 then [(x.1, false, x.2.2), (-x.1 * (x.2.2 : ℤ), true, x.2.2)]
  else [(-x.1 * (x.2.2 : ℤ), false, x.2.2)]

private def derivEP : List (ℤ × Bool × ℕ) → List (ℤ × Bool × ℕ)
  | [] => []
  | x :: xs => derivTerm x ++ derivEP xs

private lemma hasDerivAt_evalTerm (x : ℤ × Bool × ℕ) (t : ℝ) :
    HasDerivAt (evalTerm x) (evalEP (derivTerm x) t) t := by
  rcases x with ⟨c, b, μ⟩
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-(μ : ℝ) * s))
      (Real.exp (-(μ : ℝ) * t) * (-(μ : ℝ))) t := by
    have hlin : HasDerivAt (fun s : ℝ => -(μ : ℝ) * s) (-(μ : ℝ)) t := by
      simpa using (hasDerivAt_id t).const_mul (-(μ : ℝ))
    exact hlin.exp
  cases b with
  | false =>
    have hfn : evalTerm (c, false, μ) = fun s : ℝ => ((c : ℝ) * 1) * Real.exp (-(μ : ℝ) * s) := by
      funext s; simp [evalTerm]
    rw [hfn]
    exact (hexp.const_mul ((c : ℝ) * 1)).congr_deriv (by
      simp only [derivTerm, Bool.false_eq_true, ↓reduceIte, evalEP, evalTerm,
        Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      ring)
  | true =>
    have hfn : evalTerm (c, true, μ) = fun s : ℝ => ((c : ℝ) * s) * Real.exp (-(μ : ℝ) * s) := by
      funext s; simp [evalTerm]
    rw [hfn]
    have h1 : HasDerivAt (fun s : ℝ => (c : ℝ) * s) (c : ℝ) t := by
      simpa using (hasDerivAt_id t).const_mul (c : ℝ)
    exact (h1.mul hexp).congr_deriv (by
      simp only [derivTerm, ↓reduceIte, evalEP, evalTerm, Bool.false_eq_true,
        Int.cast_mul, Int.cast_neg, Int.cast_natCast]
      ring)

private lemma hasDerivAt_evalEP (l : List (ℤ × Bool × ℕ)) (t : ℝ) :
    HasDerivAt (evalEP l) (evalEP (derivEP l) t) t := by
  induction l with
  | nil =>
    have hfn : evalEP [] = fun _ : ℝ => (0 : ℝ) := rfl
    rw [hfn]
    simpa [evalEP, derivEP] using hasDerivAt_const t (0 : ℝ)
  | cons x xs ih =>
    have hfn : evalEP (x :: xs) = fun s : ℝ => evalTerm x s + evalEP xs s := rfl
    rw [hfn]
    exact ((hasDerivAt_evalTerm x t).add ih).congr_deriv (by
      simp [derivEP, evalEP_append])

private def evalZero : List (ℤ × Bool × ℕ) → ℤ
  | [] => 0
  | x :: xs => (if x.2.1 then 0 else x.1) + evalZero xs

private lemma evalEP_zero (l : List (ℤ × Bool × ℕ)) :
    evalEP l 0 = (evalZero l : ℝ) := by
  induction l with
  | nil => simp [evalEP, evalZero]
  | cons x xs ih =>
    rcases x with ⟨c, b, μ⟩
    cases b <;> simp [evalEP, evalTerm, evalZero, ih]

private def insertTerm (x : ℤ × Bool × ℕ) : List (ℤ × Bool × ℕ) → List (ℤ × Bool × ℕ)
  | [] => if x.1 == 0 then [] else [x]
  | y :: ys =>
    if x.2 == y.2 then
      let c := x.1 + y.1
      if c == 0 then ys else (c, y.2) :: ys
    else y :: insertTerm x ys

private def normEP : List (ℤ × Bool × ℕ) → List (ℤ × Bool × ℕ)
  | [] => []
  | x :: xs => insertTerm x (normEP xs)

private lemma evalEP_insertTerm (x : ℤ × Bool × ℕ) (l : List (ℤ × Bool × ℕ)) (t : ℝ) :
    evalEP (insertTerm x l) t = evalTerm x t + evalEP l t := by
  induction l with
  | nil =>
    simp only [insertTerm]
    cases h0 : (x.1 == 0) with
    | true =>
      have hx : x.1 = 0 := beq_iff_eq.mp h0
      simp [evalEP, evalTerm, hx]
    | false =>
      simp [evalEP]
  | cons y ys ih =>
    simp only [insertTerm]
    cases hkey : (x.2 == y.2) with
    | true =>
      have hk : x.2 = y.2 := beq_iff_eq.mp hkey
      simp only [↓reduceIte]
      cases hsum : (x.1 + y.1 == 0) with
      | true =>
        have hs : x.1 + y.1 = 0 := beq_iff_eq.mp hsum
        have hsR : (x.1 : ℝ) + (y.1 : ℝ) = 0 := by exact_mod_cast hs
        simp only [↓reduceIte, evalEP, evalTerm, hk]
        have hcancel : (x.1 : ℝ) * (if y.2.1 then t else 1) * Real.exp (-(y.2.2 : ℝ) * t) +
            (y.1 : ℝ) * (if y.2.1 then t else 1) * Real.exp (-(y.2.2 : ℝ) * t) = 0 := by
          calc _ = ((x.1 : ℝ) + (y.1 : ℝ)) * (if y.2.1 then t else 1) * Real.exp (-(y.2.2 : ℝ) * t) := by ring
               _ = 0 := by rw [hsR]; ring
        linarith
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, evalEP, evalTerm, hk, Int.cast_add]
        ring
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, evalEP, ih]
      ring

private lemma evalEP_normEP (l : List (ℤ × Bool × ℕ)) (t : ℝ) :
    evalEP (normEP l) t = evalEP l t := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [normEP, evalEP_insertTerm, ih, evalEP]

private lemma ode_eq_of_hasDerivAt (lam : ℝ) (g h y : ℝ → ℝ)
    (hg0 : g 0 = 1) (hh0 : h 0 = 1)
    (hgd : ∀ t, HasDerivAt g (-lam * g t + y t) t)
    (hhd : ∀ t, HasDerivAt h (-lam * h t + y t) t) :
    ∀ t, g t = h t := by
  intro t
  let F : ℝ → ℝ := fun s => Real.exp (lam * s) * (g s - h s)
  have hFd : ∀ s, HasDerivAt F 0 s := by
    intro s
    have hexp : HasDerivAt (fun u => Real.exp (lam * u)) (Real.exp (lam * s) * lam) s := by
      simpa using ((hasDerivAt_id s).const_mul lam).exp
    have hdiff : HasDerivAt (fun u => g u - h u) ((-lam * g s + y s) - (-lam * h s + y s)) s :=
      (hgd s).sub (hhd s)
    exact (hexp.mul hdiff).congr_deriv (by ring)
  have hconst : F t = F 0 :=
    is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0
  have hF0 : F 0 = 0 := by simp [F, hg0, hh0]
  have hFt : Real.exp (lam * t) * (g t - h t) = 0 := hconst.trans hF0
  have hexp_ne : Real.exp (lam * t) ≠ 0 := (Real.exp_pos (lam * t)).ne'
  have hsub : g t - h t = 0 := (mul_eq_zero.mp hFt).resolve_left hexp_ne
  linarith

private lemma ode_cert (D : ℕ) (hD : (D : ℝ) ≠ 0) (lam : ℕ) (g : ℝ → ℝ)
    (ep rhs : List (ℤ × Bool × ℕ))
    (hg0 : g 0 = 1)
    (hgd : ∀ t, HasDerivAt g (-(lam : ℝ) * g t + evalEP rhs t / (D : ℝ)) t)
    (h0 : evalZero ep = (D : ℤ))
    (hres : normEP (derivEP ep ++ scaleEP (lam : ℤ) ep ++ scaleEP (-1) rhs) = []) :
    ∀ t, g t = evalEP ep t / (D : ℝ) := by
  apply ode_eq_of_hasDerivAt (lam : ℝ) g (fun t => evalEP ep t / (D : ℝ)) (fun t => evalEP rhs t / (D : ℝ)) hg0
  · rw [evalEP_zero, h0]; simp [hD]
  · exact hgd
  · intro t
    have hzero : evalEP (derivEP ep ++ scaleEP (lam : ℤ) ep ++ scaleEP (-1) rhs) t = 0 := by
      rw [← evalEP_normEP, hres]; rfl
    rw [evalEP_append, evalEP_append, evalEP_scaleEP, evalEP_scaleEP] at hzero
    have hde : evalEP (derivEP ep) t = -(lam : ℝ) * evalEP ep t + evalEP rhs t := by
      push_cast at hzero; linarith
    exact ((hasDerivAt_evalEP ep t).div_const (D : ℝ)).congr_deriv (by rw [hde]; ring)

-- Computable integer-polynomial Pade (1,1) positivity engine in u = exp(t) - 1
private def evalPoly : List ℤ → ℝ → ℝ
  | [], _ => 0
  | c :: cs, u => (c : ℝ) + u * evalPoly cs u

private def polyAdd : List ℤ → List ℤ → List ℤ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: polyAdd p q

private lemma evalPoly_polyAdd (p q : List ℤ) (u : ℝ) :
    evalPoly (polyAdd p q) u = evalPoly p u + evalPoly q u := by
  induction p generalizing q with
  | nil => simp [polyAdd, evalPoly]
  | cons a ps ih =>
    cases q with
    | nil => simp [polyAdd, evalPoly]
    | cons b qs =>
      simp only [polyAdd, evalPoly, ih qs, Int.cast_add]
      ring

private def polyScale (a : ℤ) (p : List ℤ) : List ℤ := p.map (a * ·)

private lemma evalPoly_polyScale (a : ℤ) (p : List ℤ) (u : ℝ) :
    evalPoly (polyScale a p) u = (a : ℝ) * evalPoly p u := by
  induction p with
  | nil => simp [polyScale, evalPoly]
  | cons c cs ih =>
    change ((a * c : ℤ) : ℝ) + u * evalPoly (polyScale a cs) u =
      (a : ℝ) * ((c : ℝ) + u * evalPoly cs u)
    rw [ih, Int.cast_mul]
    ring

private def mulOnePlusU (p : List ℤ) : List ℤ := polyAdd p (0 :: p)

private lemma evalPoly_mulOnePlusU (p : List ℤ) (u : ℝ) :
    evalPoly (mulOnePlusU p) u = (1 + u) * evalPoly p u := by
  simp only [mulOnePlusU, evalPoly_polyAdd, evalPoly, Int.cast_zero]
  ring

private def mulTwoPlusU (p : List ℤ) : List ℤ := polyAdd (polyScale 2 p) (0 :: p)

private lemma evalPoly_mulTwoPlusU (p : List ℤ) (u : ℝ) :
    evalPoly (mulTwoPlusU p) u = (2 + u) * evalPoly p u := by
  simp only [mulTwoPlusU, evalPoly_polyAdd, evalPoly_polyScale, evalPoly, Int.cast_ofNat, Int.cast_zero]
  ring

private def powOnePlusU : ℕ → List ℤ
  | 0 => [1]
  | n + 1 => mulOnePlusU (powOnePlusU n)

private lemma evalPoly_powOnePlusU (n : ℕ) (u : ℝ) :
    evalPoly (powOnePlusU n) u = (1 + u) ^ n := by
  induction n with
  | zero => simp [powOnePlusU, evalPoly]
  | succ k ih =>
    simp only [powOnePlusU, evalPoly_mulOnePlusU, ih, pow_succ]
    ring

private def intNonneg : ℤ → Bool
  | Int.ofNat _ => true
  | Int.negSucc _ => false

private lemma evalPoly_nonneg (p : List ℤ) (hp : p.all intNonneg = true)
    (u : ℝ) (hu : 0 ≤ u) : 0 ≤ evalPoly p u := by
  induction p with
  | nil => simp [evalPoly]
  | cons c cs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    have hc : (0 : ℝ) ≤ (c : ℝ) := by
      cases c with
      | ofNat n => exact Nat.cast_nonneg n
      | negSucc n => simp [intNonneg] at hp
    have hcs := ih hp.2
    simp only [evalPoly]
    nlinarith

private lemma pade_lo (t : ℝ) (ht : 0 ≤ t) :
    2 * (Real.exp t - 1) ≤ t * (Real.exp t + 1) := by
  let ψ : ℝ → ℝ := fun s => 1 + (s - 1) * Real.exp s
  have hψd : ∀ s, HasDerivAt ψ (s * Real.exp s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => u - 1) 1 s := (hasDerivAt_id s).sub_const 1
    have h2 : HasDerivAt (fun u : ℝ => (u - 1) * Real.exp u) (1 * Real.exp s + (s - 1) * Real.exp s) s :=
      h1.mul (Real.hasDerivAt_exp s)
    exact ((hasDerivAt_const s (1 : ℝ)).add h2).congr_deriv (by ring)
  have hψ_mono : MonotoneOn ψ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hψd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hψd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hψd s).deriv]
      have hs0 : 0 ≤ s := le_of_lt hs
      positivity
  have hψ_nonneg : ∀ s, 0 ≤ s → 0 ≤ ψ s := by
    intro s hs
    have h0 : ψ 0 = 0 := by simp [ψ]
    rw [← h0]
    exact hψ_mono (Set.mem_Ici.mpr le_rfl) hs hs
  let φ : ℝ → ℝ := fun s => s * (Real.exp s + 1) - 2 * (Real.exp s - 1)
  have hφd : ∀ s, HasDerivAt φ (ψ s) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => u * (Real.exp u + 1)) (1 * (Real.exp s + 1) + s * Real.exp s) s :=
      (hasDerivAt_id s).mul ((Real.hasDerivAt_exp s).add_const 1)
    have h2 : HasDerivAt (fun u : ℝ => 2 * (Real.exp u - 1)) (2 * Real.exp s) s :=
      ((Real.hasDerivAt_exp s).sub_const 1).const_mul 2
    exact (h1.sub h2).congr_deriv (by simp only [ψ]; ring)
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hφd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hφd s).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ici] at hs
      rw [(hφd s).deriv]
      exact hψ_nonneg s (le_of_lt hs)
  have h0 : φ 0 = 0 := by simp [φ]
  have hge : 0 ≤ φ t := by rw [← h0]; exact hφ_mono (Set.mem_Ici.mpr le_rfl) ht ht
  simp only [φ] at hge
  linarith

private lemma pade_hi (t : ℝ) (ht : 0 ≤ t) :
    2 * t * Real.exp t ≤ (Real.exp t - 1) * (Real.exp t + 1) := by
  let φ : ℝ → ℝ := fun s => Real.exp (2 * s) - 1 - 2 * s * Real.exp s
  have hφd : ∀ s, HasDerivAt φ (2 * Real.exp s * (Real.exp s - 1 - s)) s := by
    intro s
    have h1 : HasDerivAt (fun u : ℝ => Real.exp (2 * u)) (Real.exp (2 * s) * 2) s := by
      simpa using ((hasDerivAt_id s).const_mul (2 : ℝ)).exp
    have h2 : HasDerivAt (fun u : ℝ => 2 * u * Real.exp u) (2 * Real.exp s + 2 * s * Real.exp s) s := by
      have h2a : HasDerivAt (fun u : ℝ => 2 * u) 2 s := by simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      exact h2a.mul (Real.hasDerivAt_exp s)
    exact ((h1.sub_const 1).sub h2).congr_deriv (by
      have h2s : Real.exp (2 * s) = Real.exp s * Real.exp s := by rw [two_mul, Real.exp_add]
      rw [h2s]; ring)
  have hφ_mono : MonotoneOn φ (Set.Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun s _ => (hφd s).continuousAt.continuousWithinAt
    · exact fun s _ => (hφd s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hφd s).deriv]
      have hlin : s + 1 ≤ Real.exp s := Real.add_one_le_exp s
      have hexp : 0 ≤ Real.exp s := le_of_lt (Real.exp_pos s)
      nlinarith
  have h0 : φ 0 = 0 := by simp [φ]
  have hge : 0 ≤ φ t := by rw [← h0]; exact hφ_mono (Set.mem_Ici.mpr le_rfl) ht ht
  have h2t : Real.exp (2 * t) = Real.exp t * Real.exp t := by rw [two_mul, Real.exp_add]
  simp only [φ, h2t] at hge
  linarith

private def okPadeTerm (L : ℕ) (x : ℤ × Bool × ℕ) : Bool := decide (x.2.2 ≤ L)

private def boundTermPade (L : ℕ) (x : ℤ × Bool × ℕ) : List ℤ :=
  let deg := L - x.2.2
  match x.2.1, x.1 with
  | false, c => polyScale (2 * c) (mulTwoPlusU (powOnePlusU (deg + 1)))
  | true, Int.ofNat n => 0 :: polyScale (4 * (n : ℤ)) (powOnePlusU (deg + 1))
  | true, Int.negSucc n => 0 :: polyScale (Int.negSucc n) (mulTwoPlusU (mulTwoPlusU (powOnePlusU deg)))

private def boundPolyPade (L : ℕ) : List (ℤ × Bool × ℕ) → List ℤ
  | [] => []
  | x :: xs => polyAdd (boundTermPade L x) (boundPolyPade L xs)

private lemma evalPoly_boundTermPade_le (L : ℕ) (x : ℤ × Bool × ℕ)
    (hok : okPadeTerm L x = true) (t : ℝ) (ht : 0 ≤ t) :
    evalPoly (boundTermPade L x) (Real.exp t - 1) ≤
      2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) * evalTerm x t := by
  rcases x with ⟨c, b, μ⟩
  have hμL : μ ≤ L := by simpa [okPadeTerm] using hok
  set u : ℝ := Real.exp t - 1
  have h1u : 1 + u = Real.exp t := by ring
  have h2u : 2 + u = Real.exp t + 1 := by ring
  have h1u_pos : 0 < 1 + u := by rw [h1u]; exact Real.exp_pos t
  have h2u_pos : 0 < 2 + u := by linarith
  have hexp_diff : Real.exp ((L : ℝ) * t) * Real.exp (-(μ : ℝ) * t) = (1 + u) ^ (L - μ) := by
    rw [← Real.exp_add, ← add_mul]
    have hsub : (L : ℝ) + -(μ : ℝ) = ((L - μ : ℕ) : ℝ) := by
      rw [Nat.cast_sub hμL]; ring
    rw [hsub, Real.exp_nat_mul, h1u]
  cases b with
  | false =>
    simp only [boundTermPade, evalPoly_polyScale, evalPoly_mulTwoPlusU, evalPoly_powOnePlusU,
      evalTerm, Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_ofNat]
    apply le_of_eq
    have h0 : 2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) *
        ((c : ℝ) * 1 * Real.exp (-(μ : ℝ) * t)) =
        2 * (c : ℝ) * (2 + u) * (1 + u) * (Real.exp ((L : ℝ) * t) * Real.exp (-(μ : ℝ) * t)) := by
      rw [h1u, h2u]; ring
    rw [h0, hexp_diff, pow_succ]; ring
  | true =>
    cases c with
    | ofNat n =>
      simp only [boundTermPade, evalPoly, evalPoly_polyScale, evalPoly_powOnePlusU,
        evalTerm, ↓reduceIte, Int.cast_zero, zero_add, Int.cast_mul, Int.cast_ofNat,
        Int.ofNat_eq_natCast, Int.cast_natCast]
      have hlo : 2 * u ≤ t * (2 + u) := by
        have := pade_lo t ht; rw [h2u]; simpa [u] using this
      have hcoeff : 0 ≤ 2 * (n : ℝ) * (1 + u) ^ (L - μ + 1) := by positivity
      have hmul : 2 * (n : ℝ) * (1 + u) ^ (L - μ + 1) * (2 * u) ≤
          2 * (n : ℝ) * (1 + u) ^ (L - μ + 1) * (t * (2 + u)) :=
        mul_le_mul_of_nonneg_left hlo hcoeff
      have hlhs : u * (4 * (n : ℝ) * (1 + u) ^ (L - μ + 1)) =
          2 * (n : ℝ) * (1 + u) ^ (L - μ + 1) * (2 * u) := by ring
      have hrhs : 2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) *
          ((n : ℝ) * t * Real.exp (-(μ : ℝ) * t)) =
          2 * (n : ℝ) * (1 + u) ^ (L - μ + 1) * (t * (2 + u)) := by
        have h0 : 2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) *
            ((n : ℝ) * t * Real.exp (-(μ : ℝ) * t)) =
            2 * (n : ℝ) * (1 + u) * (Real.exp ((L : ℝ) * t) * Real.exp (-(μ : ℝ) * t)) * (t * (2 + u)) := by
          rw [h1u, h2u]; ring
        rw [h0, hexp_diff, pow_succ]; ring
      linarith
    | negSucc n =>
      simp only [boundTermPade, evalPoly, evalPoly_polyScale, evalPoly_mulTwoPlusU, evalPoly_powOnePlusU,
        evalTerm, ↓reduceIte, Int.cast_zero, zero_add]
      have hhi : 2 * t * (1 + u) ≤ u * (2 + u) := by
        have := pade_hi t ht; rw [h1u, h2u]; simpa [u] using this
      have hc_eq : ((Int.negSucc n : ℤ) : ℝ) = -((n : ℝ) + 1) := by
        simp [Int.cast_negSucc]
      have hcoeff : 0 ≤ ((n : ℝ) + 1) * (2 + u) * (1 + u) ^ (L - μ) := by positivity
      have hmul : ((n : ℝ) + 1) * (2 + u) * (1 + u) ^ (L - μ) * (2 * t * (1 + u)) ≤
          ((n : ℝ) + 1) * (2 + u) * (1 + u) ^ (L - μ) * (u * (2 + u)) :=
        mul_le_mul_of_nonneg_left hhi hcoeff
      have hlhs : u * (((Int.negSucc n : ℤ) : ℝ) * ((2 + u) * ((2 + u) * (1 + u) ^ (L - μ)))) =
          -(((n : ℝ) + 1) * (2 + u) * (1 + u) ^ (L - μ) * (u * (2 + u))) := by
        rw [hc_eq]; ring
      have hrhs : 2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) *
          (((Int.negSucc n : ℤ) : ℝ) * t * Real.exp (-(μ : ℝ) * t)) =
          -(((n : ℝ) + 1) * (2 + u) * (1 + u) ^ (L - μ) * (2 * t * (1 + u))) := by
        have h0 : 2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) *
            (((Int.negSucc n : ℤ) : ℝ) * t * Real.exp (-(μ : ℝ) * t)) =
            -((n : ℝ) + 1) * (2 + u) * (Real.exp ((L : ℝ) * t) * Real.exp (-(μ : ℝ) * t)) * (2 * t * (1 + u)) := by
          rw [hc_eq, h1u, h2u]; ring
        rw [h0, hexp_diff]; ring
      linarith

private lemma evalPoly_boundPolyPade_le (L : ℕ) (expr : List (ℤ × Bool × ℕ))
    (hok : expr.all (okPadeTerm L) = true) (t : ℝ) (ht : 0 ≤ t) :
    evalPoly (boundPolyPade L expr) (Real.exp t - 1) ≤
      2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) * evalEP expr t := by
  induction expr with
  | nil => simp [boundPolyPade, evalPoly, evalEP]
  | cons x xs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hok
    have h1 := evalPoly_boundTermPade_le L x hok.1 t ht
    have h2 := ih hok.2
    simp only [boundPolyPade, evalPoly_polyAdd, evalEP]
    linarith

private lemma evalEP_nonneg_of_pade (L : ℕ) (expr : List (ℤ × Bool × ℕ))
    (hok : expr.all (okPadeTerm L) = true)
    (hpos : (boundPolyPade L expr).all intNonneg = true)
    (t : ℝ) (ht : 0 ≤ t) : 0 ≤ evalEP expr t := by
  have hu : 0 ≤ Real.exp t - 1 := by linarith [Real.one_le_exp ht]
  have h1 : 0 ≤ evalPoly (boundPolyPade L expr) (Real.exp t - 1) :=
    evalPoly_nonneg _ hpos _ hu
  have h2 := evalPoly_boundPolyPade_le L expr hok t ht
  have hmult : 0 < 2 * Real.exp t * (Real.exp t + 1) * Real.exp ((L : ℝ) * t) := by positivity
  nlinarith

-- Exact integer-scaled exponential-polynomial closed forms for d = 6 (D = 6144) and d = 7 (D = 468750)
-- d = 6 (common denominator D = 6144)
private def f6_6 : List (ℤ × Bool × ℕ) := [(6144, false, 6)]
private def f6_5 : List (ℤ × Bool × ℕ) := [(7680, false, 6), (-1536, false, 10)]
private def f6_4 : List (ℤ × Bool × ℕ) := [(10240, false, 6), (-6144, false, 10), (2048, false, 12)]
private def f6_3 : List (ℤ × Bool × ℕ) := [(15360, false, 6), (-27648, false, 10), (18432, false, 12), (18432, true, 12)]
private def f6_2 : List (ℤ × Bool × ℕ) := [(30720, false, 6), (86016, false, 10), (-221184, true, 10), (-110592, false, 12), (-73728, true, 12)]
private def psi6_4 : List (ℤ × Bool × ℕ) := [(9600, false, 6), (-3840, false, 10), (384, false, 14)]
private def psi6_3 : List (ℤ × Bool × ℕ) := [(12000, false, 6), (-7200, false, 10), (1440, false, 14), (-96, false, 18)]
private def u6_4_0 : List (ℤ × Bool × ℕ) := [(9920, false, 6), (-4416, false, 10), (576, false, 14), (64, false, 18)]
private def u6_3_1 : List (ℤ × Bool × ℕ) := [(12600, false, 6), (-8460, false, 10), (2232, false, 14), (-228, false, 18), (-288, true, 18)]
private def u6_3_0 : List (ℤ × Bool × ℕ) := [(14310, false, 6), (-14166, false, 10), (5994, false, 14), (9648, true, 14), (6, false, 18), (144, true, 18)]
private def u6_2_1 : List (ℤ × Bool × ℕ) := [(18900, false, 6), (-25380, false, 10), (11724, false, 14), (26784, true, 14), (900, false, 18), (864, true, 18)]
private def u6_1_1 : List (ℤ × Bool × ℕ) := [(42525, false, 6), (6198, false, 10), (-228420, true, 10), (-41445, false, 14), (-60264, true, 14), (-1134, false, 18), (-972, true, 18)]
private def c6_1 : List (ℤ × Bool × ℕ) := [(73728, true, 12), (110592, false, 12), (-7236, true, 10), (-79818, false, 10), (11805, false, 6), (-972, true, 18), (-1134, false, 18), (-60264, true, 14), (-41445, false, 14)]
private def c6_2 : List (ℤ × Bool × ℕ) := [(-36864, true, 12), (-36864, false, 12), (15750, false, 10), (2490, false, 6), (1008, true, 18), (906, false, 18), (36432, true, 14), (17718, false, 14)]
private def c6_3 : List (ℤ × Bool × ℕ) := [(-6144, false, 12), (1140, false, 10), (1720, false, 6), (-288, true, 18), (-100, false, 18), (3384, false, 14)]
private def c6_4 : List (ℤ × Bool × ℕ) := [(-2304, false, 10), (1920, false, 6), (384, false, 14)]

-- d = 7 (common denominator D = 468750)
private def f7_7 : List (ℤ × Bool × ℕ) := [(468750, false, 7)]
private def f7_6 : List (ℤ × Bool × ℕ) := [(562500, false, 7), (-93750, false, 12)]
private def f7_5 : List (ℤ × Bool × ℕ) := [(703125, false, 7), (-312500, false, 12), (78125, false, 15)]
private def f7_4 : List (ℤ × Bool × ℕ) := [(937500, false, 7), (-937500, false, 12), (937500, false, 15), (-468750, false, 16)]
private def f7_3 : List (ℤ × Bool × ℕ) := [(1406250, false, 7), (-3750000, false, 12), (-2812500, false, 15), (11250000, true, 15), (5625000, false, 16)]
private def f7_2 : List (ℤ × Bool × ℕ) := [(2812500, false, 7), (14843750, false, 12), (-37500000, true, 12), (-3125000, false, 15), (-37500000, true, 15), (-14062500, false, 16)]
private def psi7_5 : List (ℤ × Bool × ℕ) := [(675000, false, 7), (-225000, false, 12), (18750, false, 17)]
private def psi7_4 : List (ℤ × Bool × ℕ) := [(810000, false, 7), (-405000, false, 12), (67500, false, 17), (-3750, false, 22)]
private def psi7_3 : List (ℤ × Bool × ℕ) := [(972000, false, 7), (-648000, false, 12), (162000, false, 17), (-18000, false, 22), (750, false, 27)]
private def u7_5_0 : List (ℤ × Bool × ℕ) := [(686250, false, 7), (-242500, false, 12), (22500, false, 17), (2500, false, 27)]
private def u7_4_1 : List (ℤ × Bool × ℕ) := [(830250, false, 7), (-441000, false, 12), (82125, false, 17), (-6000, false, 22), (3375, false, 27)]
private def u7_3_2 : List (ℤ × Bool × ℕ) := [(1004400, false, 7), (-712800, false, 12), (199800, false, 17), (-29400, false, 22), (6750, false, 27), (3000, true, 27)]
private def u7_4_0 : List (ℤ × Bool × ℕ) := [(881100, false, 7), (-555600, false, 12), (152550, false, 17), (750, false, 22), (-36000, true, 22), (-10050, false, 27)]
private def u7_3_1 : List (ℤ × Bool × ℕ) := [(1086480, false, 7), (-919440, false, 12), (382680, false, 17), (-65760, false, 22), (-184200, true, 22), (-15210, false, 27), (-1800, true, 27)]
private def u7_3_0 : List (ℤ × Bool × ℕ) := [(1274616, false, 7), (-1701216, false, 12), (823692, false, 17), (2595960, true, 17), (56520, false, 22), (160080, true, 22), (15138, false, 27), (360, true, 27)]
private def u7_2_1 : List (ℤ × Bool × ℕ) := [(1629720, false, 7), (-2758320, false, 12), (1266465, false, 17), (5740200, true, 17), (307800, false, 22), (552600, true, 22), (23085, false, 27), (2700, true, 27)]
private def u7_1_1 : List (ℤ × Bool × ℕ) := [(3585384, false, 7), (2611704, false, 12), (-30341520, true, 12), (-5311911, false, 17), (-12628440, true, 17), (-399366, false, 22), (-607860, true, 22), (-17061, false, 27), (-1980, true, 27)]
private def c7_1 : List (ℤ × Bool × ℕ) := [(14062500, false, 16), (37500000, true, 15), (3125000, false, 15), (7158480, true, 12), (-12232046, false, 12), (772884, false, 7), (-1980, true, 27), (-17061, false, 27), (-607860, true, 22), (-399366, false, 22), (-12628440, true, 17), (-5311911, false, 17)]
private def c7_2 : List (ℤ × Bool × ℕ) := [(-11250000, false, 16), (-22500000, true, 15), (5625000, false, 15), (3040464, false, 12), (91836, false, 7), (3060, true, 27), (38223, false, 27), (712680, true, 22), (364320, false, 22), (8336160, true, 17), (2090157, false, 17)]
private def c7_3 : List (ℤ × Bool × ℕ) := [(1406250, false, 16), (-2812500, false, 15), (781860, false, 12), (36180, false, 7), (-1800, true, 27), (-35310, false, 27), (-256200, true, 22), (-64260, false, 22), (687780, false, 17)]
private def c7_4 : List (ℤ × Bool × ℕ) := [(-312500, false, 15), (81500, false, 12), (76500, false, 7), (10875, false, 27), (-6000, false, 22), (149625, false, 17)]
private def c7_5 : List (ℤ × Bool × ℕ) := [(-131250, false, 12), (112500, false, 7), (18750, false, 17)]

private lemma solve_d6 (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (hf0 : ∀ m : ℕ, f m 0 = 1)
    (hfd : ∀ t : ℝ, HasDerivAt (f 6) (-(6 : ℝ) * f 6 t) t)
    (hfm : ∀ m : ℕ, m < 6 → ∀ t : ℝ, HasDerivAt (f m) (-(m : ℝ) * f m t + ((m : ℝ) * ((6 : ℝ) - (m : ℝ))) * (f (m + 1) t - f m t)) t)
    (hΨ0 : ∀ m : ℕ, Ψ m 0 = 1)
    (hΨd : ∀ t : ℝ, HasDerivAt (Ψ 6) (-(6 : ℝ) * Ψ 6 t) t)
    (hΨm : ∀ m : ℕ, m < 6 → ∀ t : ℝ, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + (((6 : ℝ) - 1) * ((6 : ℝ) - (m : ℝ))) * (Ψ (m + 1) t - Ψ m t)) t)
    (hUb : ∀ m w : ℕ, ∀ t : ℝ, 6 - 1 ≤ m + w ∨ m = 6 → U m w t = Ψ m t)
    (hU0 : ∀ m w : ℕ, m + w ≤ 6 - 2 → U m w 0 = 1)
    (hUm : ∀ m w : ℕ, 1 ≤ m → m + w ≤ 6 - 2 → ∀ t : ℝ,
      let k := m + w
      let rTot := k * (6 - 2) + 2 - m
      let r1 := min (k * (6 - m)) rTot
      let r0 := rTot - r1
      HasDerivAt (U m w)
        (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 6 - 2 → ∀ t : ℝ, 0 ≤ t →
      (m : ℝ) * f (m + 1) t ≤ ((m - 1 : ℕ) : ℝ) * U (m + 1) 0 t + U m 1 t := by
  have hD : ((6144 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hDpos : (0 : ℝ) < ((6144 : ℕ) : ℝ) := by norm_num
  have hf6 : ∀ t, f 6 t = evalEP f6_6 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 6 (f 6) f6_6 [] (hf0 6) (fun t => (hfd t).congr_deriv (by simp [evalEP])) rfl rfl
  have hf5 : ∀ t, f 5 t = evalEP f6_5 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 10 (f 5) f6_5 (scaleEP 5 f6_6) (hf0 5)
      (fun t => ((hfm 5 (by omega) t).congr_deriv (by
        rw [hf6 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf4 : ∀ t, f 4 t = evalEP f6_4 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 12 (f 4) f6_4 (scaleEP 8 f6_5) (hf0 4)
      (fun t => ((hfm 4 (by omega) t).congr_deriv (by
        rw [hf5 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf3 : ∀ t, f 3 t = evalEP f6_3 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 12 (f 3) f6_3 (scaleEP 9 f6_4) (hf0 3)
      (fun t => ((hfm 3 (by omega) t).congr_deriv (by
        rw [hf4 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf2 : ∀ t, f 2 t = evalEP f6_2 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 10 (f 2) f6_2 (scaleEP 8 f6_3) (hf0 2)
      (fun t => ((hfm 2 (by omega) t).congr_deriv (by
        rw [hf3 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ6 : ∀ t, Ψ 6 t = evalEP f6_6 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 6 (Ψ 6) f6_6 [] (hΨ0 6) (fun t => (hΨd t).congr_deriv (by simp [evalEP])) rfl rfl
  have hΨ5 : ∀ t, Ψ 5 t = evalEP f6_5 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 10 (Ψ 5) f6_5 (scaleEP 5 f6_6) (hΨ0 5)
      (fun t => ((hΨm 5 (by omega) t).congr_deriv (by
        rw [hΨ6 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ4 : ∀ t, Ψ 4 t = evalEP psi6_4 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 14 (Ψ 4) psi6_4 (scaleEP 10 f6_5) (hΨ0 4)
      (fun t => ((hΨm 4 (by omega) t).congr_deriv (by
        rw [hΨ5 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ3 : ∀ t, Ψ 3 t = evalEP psi6_3 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 18 (Ψ 3) psi6_3 (scaleEP 15 psi6_4) (hΨ0 3)
      (fun t => ((hΨm 3 (by omega) t).congr_deriv (by
        rw [hΨ4 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hu4_0 : ∀ t, U 4 0 t = evalEP u6_4_0 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 18 (U 4 0) u6_4_0 (scaleEP 8 f6_5 ++ scaleEP 6 psi6_4) (hU0 4 0 (by omega))
      (fun t => ((hUm 4 0 (by omega) (by omega) t).congr_deriv (by
        rw [hUb 5 0 t (by omega), hΨ5 t]
        rw [hUb 4 1 t (by omega), hΨ4 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu3_1 : ∀ t, U 3 1 t = evalEP u6_3_1 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 18 (U 3 1) u6_3_1 (scaleEP 12 psi6_4 ++ scaleEP 3 psi6_3) (hU0 3 1 (by omega))
      (fun t => ((hUm 3 1 (by omega) (by omega) t).congr_deriv (by
        rw [hUb 4 1 t (by omega), hΨ4 t]
        rw [hUb 3 2 t (by omega), hΨ3 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu3_0 : ∀ t, U 3 0 t = evalEP u6_3_0 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 14 (U 3 0) u6_3_0 (scaleEP 9 u6_4_0 ++ scaleEP 2 u6_3_1) (hU0 3 0 (by omega))
      (fun t => ((hUm 3 0 (by omega) (by omega) t).congr_deriv (by
        rw [hu4_0 t]
        rw [hu3_1 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu2_1 : ∀ t, U 2 1 t = evalEP u6_2_1 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 14 (U 2 1) u6_2_1 (scaleEP 12 u6_3_1) (hU0 2 1 (by omega))
      (fun t => ((hUm 2 1 (by omega) (by omega) t).congr_deriv (by
        rw [hu3_1 t]
        rw [evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu1_1 : ∀ t, U 1 1 t = evalEP u6_1_1 t / ((6144 : ℕ) : ℝ) :=
    ode_cert 6144 hD 10 (U 1 1) u6_1_1 (scaleEP 9 u6_2_1) (hU0 1 1 (by omega))
      (fun t => ((hUm 1 1 (by omega) (by omega) t).congr_deriv (by
        rw [hu2_1 t]
        rw [evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  intro m hm1 hm2 t ht
  interval_cases m
  · have hpos : 0 ≤ evalEP c6_1 t := evalEP_nonneg_of_pade 18 c6_1 rfl rfl t ht
    have heq : evalEP c6_1 t = evalEP (u6_1_1 ++ scaleEP (-1) f6_2) t := by
      have hnorm : normEP (u6_1_1 ++ scaleEP (-1) f6_2) = c6_1 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu1_1 t]
    rw [hf2 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_one] at hpos
    have hdiv : 0 ≤ (evalEP u6_1_1 t - evalEP f6_2 t) / ((6144 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c6_2 t := evalEP_nonneg_of_pade 18 c6_2 rfl rfl t ht
    have heq : evalEP c6_2 t = evalEP (scaleEP 1 u6_3_0 ++ u6_2_1 ++ scaleEP (-2) f6_3) t := by
      have hnorm : normEP (scaleEP 1 u6_3_0 ++ u6_2_1 ++ scaleEP (-2) f6_3) = c6_2 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu2_1 t]
    rw [hu3_0 t]
    rw [hf3 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((1 : ℝ) * evalEP u6_3_0 t + evalEP u6_2_1 t - (2 : ℝ) * evalEP f6_3 t) / ((6144 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c6_3 t := evalEP_nonneg_of_pade 18 c6_3 rfl rfl t ht
    have heq : evalEP c6_3 t = evalEP (scaleEP 2 u6_4_0 ++ u6_3_1 ++ scaleEP (-3) f6_4) t := by
      have hnorm : normEP (scaleEP 2 u6_4_0 ++ u6_3_1 ++ scaleEP (-3) f6_4) = c6_3 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu3_1 t]
    rw [hu4_0 t]
    rw [hf4 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((2 : ℝ) * evalEP u6_4_0 t + evalEP u6_3_1 t - (3 : ℝ) * evalEP f6_4 t) / ((6144 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c6_4 t := evalEP_nonneg_of_pade 14 c6_4 rfl rfl t ht
    have heq : evalEP c6_4 t = evalEP (scaleEP 3 f6_5 ++ psi6_4 ++ scaleEP (-4) f6_5) t := by
      have hnorm : normEP (scaleEP 3 f6_5 ++ psi6_4 ++ scaleEP (-4) f6_5) = c6_4 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hUb 4 1 t (by omega), hΨ4 t]
    rw [hUb 5 0 t (by omega), hΨ5 t]
    rw [hf5 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((3 : ℝ) * evalEP f6_5 t + evalEP psi6_4 t - (4 : ℝ) * evalEP f6_5 t) / ((6144 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith

private lemma solve_d7 (f Ψ : ℕ → ℝ → ℝ) (U : ℕ → ℕ → ℝ → ℝ)
    (hf0 : ∀ m : ℕ, f m 0 = 1)
    (hfd : ∀ t : ℝ, HasDerivAt (f 7) (-(7 : ℝ) * f 7 t) t)
    (hfm : ∀ m : ℕ, m < 7 → ∀ t : ℝ, HasDerivAt (f m) (-(m : ℝ) * f m t + ((m : ℝ) * ((7 : ℝ) - (m : ℝ))) * (f (m + 1) t - f m t)) t)
    (hΨ0 : ∀ m : ℕ, Ψ m 0 = 1)
    (hΨd : ∀ t : ℝ, HasDerivAt (Ψ 7) (-(7 : ℝ) * Ψ 7 t) t)
    (hΨm : ∀ m : ℕ, m < 7 → ∀ t : ℝ, HasDerivAt (Ψ m) (-(m : ℝ) * Ψ m t + (((7 : ℝ) - 1) * ((7 : ℝ) - (m : ℝ))) * (Ψ (m + 1) t - Ψ m t)) t)
    (hUb : ∀ m w : ℕ, ∀ t : ℝ, 7 - 1 ≤ m + w ∨ m = 7 → U m w t = Ψ m t)
    (hU0 : ∀ m w : ℕ, m + w ≤ 7 - 2 → U m w 0 = 1)
    (hUm : ∀ m w : ℕ, 1 ≤ m → m + w ≤ 7 - 2 → ∀ t : ℝ,
      let k := m + w
      let rTot := k * (7 - 2) + 2 - m
      let r1 := min (k * (7 - m)) rTot
      let r0 := rTot - r1
      HasDerivAt (U m w)
        (-(m : ℝ) * U m w t + (r1 : ℝ) * (U (m + 1) w t - U m w t) + (r0 : ℝ) * (U m (w + 1) t - U m w t)) t) :
    ∀ m : ℕ, 1 ≤ m → m ≤ 7 - 2 → ∀ t : ℝ, 0 ≤ t →
      (m : ℝ) * f (m + 1) t ≤ ((m - 1 : ℕ) : ℝ) * U (m + 1) 0 t + U m 1 t := by
  have hD : ((468750 : ℕ) : ℝ) ≠ 0 := by norm_num
  have hDpos : (0 : ℝ) < ((468750 : ℕ) : ℝ) := by norm_num
  have hf7 : ∀ t, f 7 t = evalEP f7_7 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 7 (f 7) f7_7 [] (hf0 7) (fun t => (hfd t).congr_deriv (by simp [evalEP])) rfl rfl
  have hf6 : ∀ t, f 6 t = evalEP f7_6 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 12 (f 6) f7_6 (scaleEP 6 f7_7) (hf0 6)
      (fun t => ((hfm 6 (by omega) t).congr_deriv (by
        rw [hf7 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf5 : ∀ t, f 5 t = evalEP f7_5 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 15 (f 5) f7_5 (scaleEP 10 f7_6) (hf0 5)
      (fun t => ((hfm 5 (by omega) t).congr_deriv (by
        rw [hf6 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf4 : ∀ t, f 4 t = evalEP f7_4 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 16 (f 4) f7_4 (scaleEP 12 f7_5) (hf0 4)
      (fun t => ((hfm 4 (by omega) t).congr_deriv (by
        rw [hf5 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf3 : ∀ t, f 3 t = evalEP f7_3 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 15 (f 3) f7_3 (scaleEP 12 f7_4) (hf0 3)
      (fun t => ((hfm 3 (by omega) t).congr_deriv (by
        rw [hf4 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hf2 : ∀ t, f 2 t = evalEP f7_2 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 12 (f 2) f7_2 (scaleEP 10 f7_3) (hf0 2)
      (fun t => ((hfm 2 (by omega) t).congr_deriv (by
        rw [hf3 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ7 : ∀ t, Ψ 7 t = evalEP f7_7 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 7 (Ψ 7) f7_7 [] (hΨ0 7) (fun t => (hΨd t).congr_deriv (by simp [evalEP])) rfl rfl
  have hΨ6 : ∀ t, Ψ 6 t = evalEP f7_6 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 12 (Ψ 6) f7_6 (scaleEP 6 f7_7) (hΨ0 6)
      (fun t => ((hΨm 6 (by omega) t).congr_deriv (by
        rw [hΨ7 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ5 : ∀ t, Ψ 5 t = evalEP psi7_5 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 17 (Ψ 5) psi7_5 (scaleEP 12 f7_6) (hΨ0 5)
      (fun t => ((hΨm 5 (by omega) t).congr_deriv (by
        rw [hΨ6 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ4 : ∀ t, Ψ 4 t = evalEP psi7_4 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 22 (Ψ 4) psi7_4 (scaleEP 18 psi7_5) (hΨ0 4)
      (fun t => ((hΨm 4 (by omega) t).congr_deriv (by
        rw [hΨ5 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hΨ3 : ∀ t, Ψ 3 t = evalEP psi7_3 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 27 (Ψ 3) psi7_3 (scaleEP 24 psi7_4) (hΨ0 3)
      (fun t => ((hΨm 3 (by omega) t).congr_deriv (by
        rw [hΨ4 t, evalEP_scaleEP]; push_cast; ring))) rfl rfl
  have hu5_0 : ∀ t, U 5 0 t = evalEP u7_5_0 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 27 (U 5 0) u7_5_0 (scaleEP 10 f7_6 ++ scaleEP 12 psi7_5) (hU0 5 0 (by omega))
      (fun t => ((hUm 5 0 (by omega) (by omega) t).congr_deriv (by
        rw [hUb 6 0 t (by omega), hΨ6 t]
        rw [hUb 5 1 t (by omega), hΨ5 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu4_1 : ∀ t, U 4 1 t = evalEP u7_4_1 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 27 (U 4 1) u7_4_1 (scaleEP 15 psi7_5 ++ scaleEP 8 psi7_4) (hU0 4 1 (by omega))
      (fun t => ((hUm 4 1 (by omega) (by omega) t).congr_deriv (by
        rw [hUb 5 1 t (by omega), hΨ5 t]
        rw [hUb 4 2 t (by omega), hΨ4 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu3_2 : ∀ t, U 3 2 t = evalEP u7_3_2 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 27 (U 3 2) u7_3_2 (scaleEP 20 psi7_4 ++ scaleEP 4 psi7_3) (hU0 3 2 (by omega))
      (fun t => ((hUm 3 2 (by omega) (by omega) t).congr_deriv (by
        rw [hUb 4 2 t (by omega), hΨ4 t]
        rw [hUb 3 3 t (by omega), hΨ3 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu4_0 : ∀ t, U 4 0 t = evalEP u7_4_0 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 22 (U 4 0) u7_4_0 (scaleEP 12 u7_5_0 ++ scaleEP 6 u7_4_1) (hU0 4 0 (by omega))
      (fun t => ((hUm 4 0 (by omega) (by omega) t).congr_deriv (by
        rw [hu5_0 t]
        rw [hu4_1 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu3_1 : ∀ t, U 3 1 t = evalEP u7_3_1 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 22 (U 3 1) u7_3_1 (scaleEP 16 u7_4_1 ++ scaleEP 3 u7_3_2) (hU0 3 1 (by omega))
      (fun t => ((hUm 3 1 (by omega) (by omega) t).congr_deriv (by
        rw [hu4_1 t]
        rw [hu3_2 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu3_0 : ∀ t, U 3 0 t = evalEP u7_3_0 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 17 (U 3 0) u7_3_0 (scaleEP 12 u7_4_0 ++ scaleEP 2 u7_3_1) (hU0 3 0 (by omega))
      (fun t => ((hUm 3 0 (by omega) (by omega) t).congr_deriv (by
        rw [hu4_0 t]
        rw [hu3_1 t]
        rw [evalEP_append, evalEP_scaleEP, evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu2_1 : ∀ t, U 2 1 t = evalEP u7_2_1 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 17 (U 2 1) u7_2_1 (scaleEP 15 u7_3_1) (hU0 2 1 (by omega))
      (fun t => ((hUm 2 1 (by omega) (by omega) t).congr_deriv (by
        rw [hu3_1 t]
        rw [evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  have hu1_1 : ∀ t, U 1 1 t = evalEP u7_1_1 t / ((468750 : ℕ) : ℝ) :=
    ode_cert 468750 hD 12 (U 1 1) u7_1_1 (scaleEP 11 u7_2_1) (hU0 1 1 (by omega))
      (fun t => ((hUm 1 1 (by omega) (by omega) t).congr_deriv (by
        rw [hu2_1 t]
        rw [evalEP_scaleEP]; norm_num [min_def]; ring
      ))) rfl rfl
  intro m hm1 hm2 t ht
  interval_cases m
  · have hpos : 0 ≤ evalEP c7_1 t := evalEP_nonneg_of_pade 27 c7_1 rfl rfl t ht
    have heq : evalEP c7_1 t = evalEP (u7_1_1 ++ scaleEP (-1) f7_2) t := by
      have hnorm : normEP (u7_1_1 ++ scaleEP (-1) f7_2) = c7_1 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu1_1 t]
    rw [hf2 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_one] at hpos
    have hdiv : 0 ≤ (evalEP u7_1_1 t - evalEP f7_2 t) / ((468750 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c7_2 t := evalEP_nonneg_of_pade 27 c7_2 rfl rfl t ht
    have heq : evalEP c7_2 t = evalEP (scaleEP 1 u7_3_0 ++ u7_2_1 ++ scaleEP (-2) f7_3) t := by
      have hnorm : normEP (scaleEP 1 u7_3_0 ++ u7_2_1 ++ scaleEP (-2) f7_3) = c7_2 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu2_1 t]
    rw [hu3_0 t]
    rw [hf3 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((1 : ℝ) * evalEP u7_3_0 t + evalEP u7_2_1 t - (2 : ℝ) * evalEP f7_3 t) / ((468750 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c7_3 t := evalEP_nonneg_of_pade 27 c7_3 rfl rfl t ht
    have heq : evalEP c7_3 t = evalEP (scaleEP 2 u7_4_0 ++ u7_3_1 ++ scaleEP (-3) f7_4) t := by
      have hnorm : normEP (scaleEP 2 u7_4_0 ++ u7_3_1 ++ scaleEP (-3) f7_4) = c7_3 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu3_1 t]
    rw [hu4_0 t]
    rw [hf4 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((2 : ℝ) * evalEP u7_4_0 t + evalEP u7_3_1 t - (3 : ℝ) * evalEP f7_4 t) / ((468750 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c7_4 t := evalEP_nonneg_of_pade 27 c7_4 rfl rfl t ht
    have heq : evalEP c7_4 t = evalEP (scaleEP 3 u7_5_0 ++ u7_4_1 ++ scaleEP (-4) f7_5) t := by
      have hnorm : normEP (scaleEP 3 u7_5_0 ++ u7_4_1 ++ scaleEP (-4) f7_5) = c7_4 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hu4_1 t]
    rw [hu5_0 t]
    rw [hf5 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((3 : ℝ) * evalEP u7_5_0 t + evalEP u7_4_1 t - (4 : ℝ) * evalEP f7_5 t) / ((468750 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith
  · have hpos : 0 ≤ evalEP c7_5 t := evalEP_nonneg_of_pade 17 c7_5 rfl rfl t ht
    have heq : evalEP c7_5 t = evalEP (scaleEP 4 f7_6 ++ psi7_5 ++ scaleEP (-5) f7_6) t := by
      have hnorm : normEP (scaleEP 4 f7_6 ++ psi7_5 ++ scaleEP (-5) f7_6) = c7_5 := rfl
      rw [← hnorm, evalEP_normEP]
    rw [hUb 5 1 t (by omega), hΨ5 t]
    rw [hUb 6 0 t (by omega), hΨ6 t]
    rw [hf6 t]
    rw [heq] at hpos
    simp only [evalEP_append, evalEP_scaleEP, Int.cast_neg, Int.cast_ofNat] at hpos
    have hdiv : 0 ≤ ((4 : ℝ) * evalEP f7_6 t + evalEP psi7_5 t - (5 : ℝ) * evalEP f7_6 t) / ((468750 : ℕ) : ℝ) :=
      div_nonneg (by linarith) (le_of_lt hDpos)
    norm_num at *; linarith

end Mo264127H1

theorem OMA.solution : OMA.R_mo_264127_R1.H1 := by
  intro d hd f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUb hU0 hUm
  rcases hd with rfl | rfl
  · exact Mo264127H1.solve_d6 f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUb hU0 hUm
  · exact Mo264127H1.solve_d7 f Ψ U hf0 hfd hfm hΨ0 hΨd hΨm hUb hU0 hUm
