import OMAStatements.S_mo_495145

-- Reduction mo-495145.R1 of Lower bounds on positive $\sin$-polynomials
-- Credit: @para1lel
-- The univariate case asks for a polynomial denominator. In higher dimensions
-- it suffices to estimate the minimum over integer-radius coordinate boxes.

namespace OMA.R_mo_495145_R1

open OMA.S_mo_495145

private theorem box_to_radius {n : ℕ} (p : MvPolynomial (Fin n ⊕ Fin n) ℤ)
    (d : ℕ → ℕ) (hd : Nat.Primrec d) (hpos : ∀ b, 0 < d b)
    (hbox : ∀ (b : ℕ) (x : EuclideanSpace ℝ (Fin n)),
      (∀ i, |x i| ≤ (b : ℝ)) → 1 / (d b : ℝ) < sineEval p x) :
    ∃ g : ℕ → ℕ, Nat.Primrec g ∧ (∀ r, 0 < g r) ∧
      ∀ x : EuclideanSpace ℝ (Fin n), 1 / (g (Nat.floor ‖x‖) : ℝ) < sineEval p x := by
  refine ⟨fun r => d (r + 1), hd.comp Nat.Primrec.succ, fun r => hpos (r + 1), ?_⟩
  intro x
  apply hbox
  intro i
  have hcoord : |x i| ≤ ‖x‖ := by
    simpa only [Real.norm_eq_abs] using PiLp.norm_apply_le x i
  exact hcoord.trans (Nat.lt_succ_floor ‖x‖).le

private theorem primrec_polynomial_denominator (M N : ℕ) :
    Nat.Primrec (fun b => M * (b + 1) ^ N) := by
  have hpow : Nat.Primrec (fun b => (b + 1) ^ N) := by
    simpa using Nat.Primrec.pow.comp (Nat.Primrec.succ.pair (Nat.Primrec.const N))
  simpa using Nat.Primrec.mul.comp ((Nat.Primrec.const M).pair hpow)

/-- The polynomial-denominator estimate in dimension one, as in Sorg's MathOverflow answer. -/
def H1 : Prop :=
  ∀ p : MvPolynomial (Fin 1 ⊕ Fin 1) ℤ,
    (∀ t : ℝ,
      0 < p.eval₂ (Int.castRingHom ℝ) (Sum.elim (fun _ => t) (fun _ => Real.sin t))) →
    ∃ M N : ℕ, 0 < M ∧ ∀ (b : ℕ) (t : ℝ), |t| ≤ (b : ℝ) →
      1 / ((M * (b + 1) ^ N : ℕ) : ℝ) <
        p.eval₂ (Int.castRingHom ℝ) (Sum.elim (fun _ => t) (fun _ => Real.sin t))

/-- A primitive recursive denominator for the minimum on each coordinate box in dimension ≥ 2. -/
def H2 : Prop :=
  ∀ (n : ℕ) (p : MvPolynomial (Fin (n + 2) ⊕ Fin (n + 2)) ℤ),
    (∀ x : Fin (n + 2) → ℝ,
      0 < p.eval₂ (Int.castRingHom ℝ) (Sum.elim x (fun i => Real.sin (x i)))) →
    ∃ d : ℕ → ℕ, Nat.Primrec d ∧ (∀ b, 0 < d b) ∧
      ∀ (b : ℕ) (x : Fin (n + 2) → ℝ), (∀ i, |x i| ≤ (b : ℝ)) →
        1 / (d b : ℝ) < p.eval₂ (Int.castRingHom ℝ) (Sum.elim x (fun i => Real.sin (x i)))

theorem main : H1 → H2 → type_of% @OMA.S_mo_495145.main := by
  intro h₁ h₂ n p hp
  cases n with
  | zero =>
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / sineEval p 0)
    have hvalue := hp 0
    have hMpos : (0 : ℝ) < M := (by positivity : (0 : ℝ) < 1 / sineEval p 0).trans hM
    refine ⟨fun _ => M, Nat.Primrec.const M, fun _ => by exact_mod_cast hMpos, ?_⟩
    intro x
    have hx : x = 0 := PiLp.ext fun i => Fin.elim0 i
    rw [hx, div_lt_iff₀ hMpos, mul_comm]
    exact (div_lt_iff₀ hvalue).mp hM
  | succ n =>
    cases n with
    | zero =>
      obtain ⟨M, N, hM, hb⟩ := h₁ p (fun t => hp (WithLp.toLp 2 fun _ => t))
      apply box_to_radius p (fun b => M * (b + 1) ^ N) (primrec_polynomial_denominator M N)
        (fun b => Nat.mul_pos hM (pow_pos (Nat.succ_pos b) N))
      intro b x hx
      have hcoord (i : Fin 1) : x i = x 0 :=
        congrArg (fun j => x j) (Subsingleton.elim i 0)
      simpa only [sineEval, hcoord] using hb b (x 0) (hx 0)
    | succ n =>
      obtain ⟨d, hd, hpos, hb⟩ := h₂ n p (fun x => hp (WithLp.toLp 2 x))
      exact box_to_radius p d hd hpos (fun b x hx => hb b (fun i => x i) hx)

end OMA.R_mo_495145_R1
