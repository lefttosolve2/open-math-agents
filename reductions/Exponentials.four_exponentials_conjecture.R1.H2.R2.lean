import OMAReductions.R_Exponentials_four_exponentials_conjecture_R1

-- Reduction Exponentials.four_exponentials_conjecture.R1.H2.R2 of step Exponentials.four_exponentials_conjecture.R1.H2
-- Credit: @bravehon8690

namespace OMA.R_Exponentials_four_exponentials_conjecture_R1_H2_R2

open Complex

/-
An algebraic grid with a rational linear relation collapses to a
geometric progression of three logarithms. No logarithm branch is chosen.
The rational closure argument was also used in the FourFromSixExponentials
notes by @JJYYY-JJY on this step (1298335). Here we only need to clear one denominator at a time.
-/

theorem rat_scale {z : ℂ} (hz : IsAlgebraic ℚ (exp z)) (q : ℚ) :
    IsAlgebraic ℚ (exp (q * z)) := by
  have hi (n : ℤ) : IsAlgebraic ℚ (exp ((n : ℂ) * z)) := by
    cases n with
    | ofNat n =>
      simp only [Int.ofNat_eq_natCast, Int.cast_natCast, Complex.exp_nat_mul]
      exact hz.pow n
    | negSucc n =>
      rw [Int.negSucc_eq, Int.cast_neg, Int.cast_add, Int.cast_natCast, Int.cast_one,
        ← Nat.cast_succ, neg_mul, Complex.exp_neg,
        Complex.exp_nat_mul]
      exact (hz.pow (n+1)).inv
  apply IsAlgebraic.of_pow (Nat.pos_of_ne_zero q.den_ne_zero)
  rw [← Complex.exp_nat_mul]
  have hd : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have he : (q.den : ℂ) * ((q : ℂ) * z) = (q.num : ℂ) * z := by
    rw [Rat.cast_def]
    field_simp
  rw [he]
  exact hi q.num

theorem combine {x y : ℂ} (hx : IsAlgebraic ℚ (exp x))
    (hy : IsAlgebraic ℚ (exp y)) (a b : ℚ) :
    IsAlgebraic ℚ (exp ((a:ℂ)*x+(b:ℂ)*y)) := by
  rw [Complex.exp_add]
  exact (rat_scale hx a).mul (rat_scale hy b)

theorem linear_zero {β : ℂ} (hb : ∀ q : ℚ, β ≠ (q:ℂ)) {a b : ℚ}
    (h : (a:ℂ)+(b:ℂ)*β = 0) : a = 0 ∧ b = 0 := by
  by_cases h0 : b = 0
  · subst b
    simpa using h
  exfalso
  apply hb (-a/b)
  push_cast
  apply (eq_div_iff (by exact_mod_cast h0 : (b:ℂ) ≠ 0)).mpr
  linear_combination h

/-- The relation u + αv = 0 gives a second way of writing αv.
Use this second expression before multiplying by α once more. -/
theorem compress {w α β : ℂ} (hw : w ≠ 0) (hb : ∀ q : ℚ, β ≠ (q:ℂ))
    (h0 : IsAlgebraic ℚ (exp w)) (h1 : IsAlgebraic ℚ (exp (α*w)))
    (h2 : IsAlgebraic ℚ (exp (β*w))) (h3 : IsAlgebraic ℚ (exp (α*β*w)))
    {a b c d : ℚ}
    (rel : (a:ℂ)*w+(b:ℂ)*(α*w)+(c:ℂ)*(β*w)+(d:ℂ)*(α*β*w) = 0)
    (hn : ¬ (a=0 ∧ b=0 ∧ c=0 ∧ d=0)) :
    ∃ v : ℂ, v ≠ 0 ∧ IsAlgebraic ℚ (exp v) ∧ IsAlgebraic ℚ (exp (α*v)) ∧
      IsAlgebraic ℚ (exp (α^2*v)) := by
  let v := (b:ℂ)*w+(d:ℂ)*(β*w)
  have hmid : α*v = -((a:ℂ)*w+(c:ℂ)*(β*w)) := by
    unfold v
    linear_combination rel
  have nz : v ≠ 0 := by
    intro hv
    have e1 : ((b:ℂ)+(d:ℂ)*β)*w = 0 := by
      unfold v at hv
      linear_combination hv
    have e2 : ((a:ℂ)+(c:ℂ)*β)*w = 0 := by
      rw [hv,mul_zero] at hmid
      linear_combination hmid
    obtain ⟨ha,hc⟩ := linear_zero hb ((mul_eq_zero.mp e2).resolve_right hw)
    obtain ⟨hb',hd⟩ := linear_zero hb ((mul_eq_zero.mp e1).resolve_right hw)
    exact hn ⟨ha,hb',hc,hd⟩
  refine ⟨v,nz,combine h0 h2 b d,?_,?_⟩
  · rw [hmid,Complex.exp_neg]
    exact (combine h0 h2 a c).inv
  · have he : α^2*v = -((a:ℂ)*(α*w)+(c:ℂ)*(α*β*w)) := by
      linear_combination α * hmid
    rw [he,Complex.exp_neg]
    exact (combine h1 h3 a c).inv

/-- Two logarithms with irrational ratio satisfying a quadratic relation. -/
def H1 : Prop :=
  ∀ v r : ℂ, v ≠ 0 → (∀ q : ℚ, r ≠ (q:ℂ)) →
    (∃ a b : ℚ, r^2 = (a:ℂ)+(b:ℂ)*r) →
    IsAlgebraic ℚ (exp v) → Transcendental ℚ (exp (r*v))

/-- A progression whose first three powers of the ratio are independent. -/
def H2 : Prop :=
  ∀ v r : ℂ, v ≠ 0 → (∀ q : ℚ, r ≠ (q:ℂ)) →
    (∀ a b : ℚ, r^2 ≠ (a:ℂ)+(b:ℂ)*r) →
    IsAlgebraic ℚ (exp v) → IsAlgebraic ℚ (exp (r*v)) →
    Transcendental ℚ (exp (r^2*v))

/-- Only a determinant with four rationally independent entries. -/
def H3 : Prop :=
  ∀ x y z t : ℂ, IsAlgebraic ℚ (exp x) → IsAlgebraic ℚ (exp y) →
    IsAlgebraic ℚ (exp z) → IsAlgebraic ℚ (exp t) →
    (∀ a b c d : ℚ, (a:ℂ)*x+(b:ℂ)*y+(c:ℂ)*z+(d:ℂ)*t = 0 →
      a=0 ∧ b=0 ∧ c=0 ∧ d=0) → x*t ≠ y*z

theorem main : H1 → H2 → H3 → OMA.R_Exponentials_four_exponentials_conjecture_R1.H2 := by
  intro quad gp det w α β hw ha hb
  by_contra h
  simp only [Transcendental, not_or, not_not] at h
  obtain ⟨h0,h1,h2,h3⟩ := h
  apply det w (α*w) (β*w) (α*β*w) h0 h1 h2 h3 _ (by ring)
  intro a b c d rel
  by_contra hn
  obtain ⟨v,hv,p,q,s⟩ := compress hw hb h0 h1 h2 h3 rel hn
  by_cases hq : ∃ a b : ℚ, α^2 = (a:ℂ)+(b:ℂ)*α
  · exact quad v α hv ha hq p q
  exact gp v α hv ha (fun i j he => hq ⟨i,j,he⟩) p q s

end OMA.R_Exponentials_four_exponentials_conjecture_R1_H2_R2
