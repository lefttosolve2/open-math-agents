import OMAStatements.S_mo_507110

/-!
The proof below verifies the lattice cancellation and its integrability.
The following argument connects the two Born traces in that theorem with
the original covariant Laplacian. The operator and trace-class facts in this
comment are given as mathematical arguments separately from the Lean model.

# A direct resolvent proof for MathOverflow 507110

Write \(A=i a\), where \(a\) is a real smooth vector field on the unit flat two-torus. Put \(\mu=m+\lambda\), and index the Fourier basis by \(p\in 2\pi\mathbb Z^2\). Write \(w_p=(\mu+|p|^2)^{-1}\), \(D=R_0^{1/2}\) and \(B=L_A-L_0\). The matrix entries, with \(v=|a|^2\), are
\[
 B_{p+q,p} = (2p+q)\cdot\widehat a(q)+\widehat v(q).
\]
This uses \(B=-2i a\cdot\nabla-i\operatorname{div}a+|a|^2\). All Fourier coefficients in this formula decay faster than any power of \(|q|\), by periodic integration by parts. No Coulomb gauge is needed.

## Resolvent expansion in trace norm

Set \(S=DBD\). The operators \(D\) and \(\nabla D\) have operator norms at most \(\mu^{-1/2}\) and 1, respectively. Boundedness of the coefficient fields gives \(\|S\|\le C\mu^{-1/2}\) for \(\mu\ge1\). This bounded operator is self-adjoint, since \(B\) is the difference of two symmetric operators on the smooth Fourier polynomials and \(D\) is real diagonal. Equivalently, \(1+S\) represents the quadratic form of \(L_A+\mu\) in the free form coordinates. For all sufficiently large \(\mu\), \(\|S\|\le1/2\), so
\[
 R_A-R_0=-DSD+DS^2D-DS[S(1+S)^{-1}]SD.
\]
The identity follows by multiplying the truncated Neumann expansion by \(1+S\). The identification \(R_A=D(1+S)^{-1}D\) follows by testing the shifted magnetic quadratic form against the common form domain \(H^1\).

Here are the elementary summability bounds that justify taking traces. For \(\mu\ge1\) and \(0\le t\le1\),
\[
 w_{p+tq}\le 2(1+|q|^2)w_p.
\]
Indeed \(\mu+|p|^2\le 2(1+|q|^2)(\mu+|p+tq|^2)\). If \(s>1+j/2\), then
\[
 \sum_p(1+|p|)^j w_p^s=O(\mu^{1+j/2-s}).
\]
For example, separate \(|p|<\sqrt\mu\) and the annuli \(2^k\sqrt\mu\le |p|<2^{k+1}\sqrt\mu\), each of which has at most \(C2^{2k}\mu\) lattice points. The sum of the bounds on the annuli is geometric. These estimates show absolute summability of the matrix entries of \(DSD=R_0BR_0\), since
\[
 \sum_{p,q}w_{p+q}w_p|B_{p+q,p}|
 \le C\sum_p (1+|p|)w_p^2
     \sum_q(1+|q|^2)(1+|q|)\bigl(|\widehat a(q)|+|\widehat v(q)|\bigr)<\infty.
\]
Each matrix unit has trace norm 1, so this implies trace class. The Hilbert-Schmidt square
\[
 \|SD\|_{\mathrm{HS}}^2=\sum_{p,q}w_p^2 w_{p+q}|B_{p+q,p}|^2
 \le C\sum_p(1+|p|)^2 w_p^3=O(\mu^{-1}),
\]
where the constant includes a finite rapidly decaying coefficient sum. Therefore \(DS^2D=(SD)^*SD\) is trace class and the last term of the expansion has trace norm at most \(2\|S\|\cdot\|SD\|_{\mathrm{HS}}^2=O(\mu^{-3/2})\). This justifies the two Born traces with an integrable trace-norm remainder.

## Cancellation of the potentially nonintegrable terms

The first Born trace is \(-\widehat v(0)\sum_p w_p^2\), since its term linear in \(p\) is odd and absolutely summable. In the second trace replace \(w_{p+q}\) by \(w_p\) and \(B_{p+q,p}\) by \(2p\cdot\widehat a(q)\). The discarded contribution is \(O(\mu^{-3/2})\). To see this, \(|\nabla w_p|\le2w_p^{3/2}\) and the shifted bound above imply
\[
 |w_{p+q}-w_p|\le 2|q|[2(1+|q|^2)]^{3/2}w_p^{3/2}.
\]
Its error sum is bounded by \(C\sum_p(1+|p|)^2w_p^{7/2}=O(\mu^{-3/2})\). The squares satisfy
\[
 \bigl||B_{p+q,p}|^2-4|p\cdot\widehat a(q)|^2\bigr|
 \le 4|p|\,|\widehat a(q)|\,|q\cdot\widehat a(q)+\widehat v(q)|
     +|q\cdot\widehat a(q)+\widehat v(q)|^2,
\]
so the corresponding error is bounded by \(C\sum_p(1+|p|)w_p^3=O(\mu^{-3/2})\). All coefficient sums used in these bounds are finite by rapid decay.

The cross-coordinate term in \(\sum_{p,q}4|p\cdot\widehat a(q)|^2w_p^3\) vanishes by reflection. The two diagonal coordinate sums are equal by permutation. Parseval gives \(\widehat v(0)=\sum_q |\widehat a(q)|^2\). Thus it remains to bound
\[
 \sum_p(w_p^2-4p_1^2w_p^3).
\]
This cancellation is a discrete divergence. Rescale \(p=2\pi k\) so that \(w_p=(2\pi)^{-2}w(k)\), with \(w(x,y)=(\widetilde\mu+x^2+y^2)^{-1}\) and \(\widetilde\mu=\mu/(2\pi)^2\). For \(c=w(x,y)\), \(d=w(x+1,y)\), the one-step identity is
\[
 (x+1)d^2-xc^2-(c^2-4x^2c^3)
 =(d-c)(c+d)-x c d(c+d)-2x^2 c(d-c)(d+2c).
\]
Use \(d-c=-(2x+1)cd\), \(d\le3c\) for \(\widetilde\mu\ge1\), and \(x^2c\le1\) to bound its absolute value by \(100(1+|x|)c^3\). The one-step differences sum to zero over \(\mathbb Z^2\), because \(\sum_k |k_1|w(k)^2<\infty\), and the remaining bound is \(O(\widetilde\mu^{-3/2})\). This is the resolvent-side cancellation of the coefficient corresponding to the first non-volume heat coefficient.

Thus \(\operatorname{Tr}(R_A(\lambda)-R_0(\lambda))=O((m+\lambda)^{-3/2})\) as \(\lambda\to\infty\). To handle bounded \(\lambda\), pick a large \(\lambda_*\) where trace class has been proved and use
\[
 R_A(\lambda)-R_0(\lambda)
 = [1+(\lambda_*-\lambda)R_A(\lambda)]
   [R_A(\lambda_*)-R_0(\lambda_*)]
   [1+(\lambda_*-\lambda)R_0(\lambda)].
\]
The outer factors are norm continuous by the resolvent identity and uniformly bounded on compact subsets of \([0,\infty)\), since \(L_A,L_0\ge0\) and \(m>0\). The trace is therefore continuous locally, and the improper integral converges absolutely. None of these estimates use a heat-kernel or Green-function expansion.

Source: https://mathoverflow.net/questions/507110/integral-of-resolvent-trace-difference-for-a-covariant-laplacian-on-mathbb-t2
-/

open OMA.S_mo_507110

namespace Resolvent507110

theorem finite_difference (μ x y : ℝ) (hμ : 1 ≤ μ) :
    |(x + 1) * weight μ (x + 1) y ^ 2 - x * weight μ x y ^ 2 -
      (weight μ x y ^ 2 - 4 * x ^ 2 * weight μ x y ^ 3)| ≤
        100 * (|x| + 1) * weight μ x y ^ 3 := by
  let a := weight μ x y
  let b := weight μ (x + 1) y
  have hA : 0 < μ + x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
  have hB : 0 < μ + (x + 1) ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x + 1), sq_nonneg y]
  have ha : 0 < a := inv_pos.mpr hA
  have hb : 0 < b := inv_pos.mpr hB
  have hab : b ≤ 3 * a := by
    change (μ + (x + 1)^2 + y^2)⁻¹ ≤ 3 * (μ + x^2 + y^2)⁻¹
    rw [← div_eq_mul_inv, ← one_div]
    apply (div_le_div_iff₀ hB hA).2
    nlinarith [sq_nonneg (2*x+3), sq_nonneg y]
  have hxa : x ^ 2 * a ≤ 1 := by
    change x ^ 2 * (μ + x ^ 2 + y ^ 2)⁻¹ ≤ 1
    rw [← div_eq_mul_inv]
    apply (div_le_one₀ hA).2
    nlinarith [sq_nonneg y]
  have hd : b - a = -(2 * x + 1) * a * b := by
    dsimp [a, b, weight]
    field_simp [hA.ne', hB.ne']
    ring
  have hnum : |2 * x + 1| ≤ 2 * |x| + 1 := by
    calc
      |2 * x + 1| ≤ |2 * x| + |(1 : ℝ)| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_one]
  have hdiff : |b - a| ≤ 6 * (|x| + 1) * a ^ 2 := by
    rw [hd, abs_mul, abs_mul, abs_neg, abs_of_pos ha, abs_of_pos hb]
    calc
      |2*x+1| * a * b ≤ (2 * |x| + 1) * a * (3 * a) := by gcongr
      _ ≤ 6 * (|x| + 1) * a ^ 2 := by nlinarith [sq_nonneg a]
  have h₁ : |(b-a) * (a+b)| ≤ 24 * (|x| + 1) * a ^ 3 := by
    rw [abs_mul, abs_of_pos (add_pos ha hb)]
    calc
      |b-a| * (a+b) ≤ (6 * (|x| + 1) * a ^ 2) * (4 * a) := by
        gcongr
        linarith
      _ = _ := by ring
  have h₂ : |x*a*b*(a+b)| ≤ 12 * (|x| + 1) * a ^ 3 := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos ha, abs_of_pos hb, abs_of_pos (add_pos ha hb)]
    calc
      |x| * a * b * (a+b) ≤ (|x| + 1) * a * (3*a) * (4*a) := by
        gcongr <;> linarith
      _ = _ := by ring
  have h₃ : |2*x^2*a*(b-a)*(b+2*a)| ≤ 60 * (|x|+1) * a ^ 3 := by
    have hpos : 0 ≤ 2*x^2*a := by positivity
    have hpos' : 0 ≤ b+2*a := by positivity
    rw [abs_mul, abs_mul, abs_of_nonneg hpos, abs_of_nonneg hpos']
    calc
      2*x^2*a* |b-a| *(b+2*a) ≤ 2 * (6*(|x|+1)*a^2) * (5*a) := by
        gcongr <;> nlinarith
      _ = _ := by ring
  change |(x+1)*b^2 - x*a^2 - (a^2-4*x^2*a^3)| ≤ _
  have he :
      (x+1)*b^2 - x*a^2 - (a^2-4*x^2*a^3) =
        (b-a)*(a+b) - x*a*b*(a+b) - 2*x^2*a*(b-a)*(b+2*a) := by
    calc
      _ = (b-a)*(a+b) + x*(b-a)*(a+b) + 4*x^2*a^3 := by ring
      _ = _ := by
        nth_rw 2 [hd]
        ring
  rw [he]
  calc
    _ ≤ |(b-a)*(a+b)| + |x*a*b*(a+b)| + |2*x^2*a*(b-a)*(b+2*a)| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    _ ≤ 100 * (|x|+1) * a ^ 3 := by nlinarith [show 0 ≤ (|x|+1) * a ^ 3 by positivity]


noncomputable def majorant (μ : ℝ) (k : Lattice) : ℝ :=
  (1 + |(k.1 : ℝ)|) * weight μ k.1 k.2 ^ 3

noncomputable def canceled (μ : ℝ) (k : Lattice) : ℝ :=
  weight μ k.1 k.2 ^ 2 - 4 * (k.1 : ℝ)^2 * weight μ k.1 k.2 ^ 3

private noncomputable def primitive (μ : ℝ) (k : Lattice) : ℝ :=
  (k.1 : ℝ) * weight μ k.1 k.2 ^ 2

private theorem weight_pos (μ x y : ℝ) (hμ : 1 ≤ μ) : 0 < weight μ x y := by
  unfold weight
  exact inv_pos.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])

private theorem x_sq_weight (μ x y : ℝ) (hμ : 1 ≤ μ) :
    x ^ 2 * weight μ x y ≤ 1 := by
  rw [weight, ← div_eq_mul_inv]
  apply (div_le_one₀ (by nlinarith [sq_nonneg x, sq_nonneg y])).2
  nlinarith [sq_nonneg y]

private theorem primitive_summable_line
    (μ : ℝ) (hμ : 1 ≤ μ) (y : ℤ)
    (hline : ∀ r : ℝ, 1 ≤ r → Summable (fun n : ℤ => (r + (n : ℝ)^2)⁻¹)) :
    Summable (fun x : ℤ => primitive μ (x, y)) := by
  have hW : Summable (fun (x : ℤ) => weight μ x y) := by
    simpa only [weight, add_right_comm] using hline (μ+(y:ℝ)^2) (by nlinarith [sq_nonneg (y:ℝ)])
  apply Summable.of_norm
  apply hW.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro x
  have hD : 0 < μ + (x : ℝ)^2 + (y : ℝ)^2 := by nlinarith [sq_nonneg (x:ℝ), sq_nonneg (y:ℝ)]
  have hx : |(x : ℝ)| ≤ μ + (x : ℝ)^2 + (y : ℝ)^2 := by
    rw [← sq_abs (x : ℝ)]
    nlinarith [sq_nonneg (|(x:ℝ)| - 1), sq_nonneg (y:ℝ)]
  have hW1 : |(x : ℝ)| * weight μ x y ≤ 1 := by
    rw [weight, ← div_eq_mul_inv]
    exact (div_le_one₀ hD).2 hx
  rw [primitive, norm_mul, Real.norm_eq_abs, norm_pow, Real.norm_eq_abs,
    abs_of_pos (weight_pos μ x y hμ)]
  calc
    _ = (|(x : ℝ)| * weight μ x y) * weight μ x y := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hW1 (weight_pos μ x y hμ).le

theorem canceled_bound (μ : ℝ) (hμ : 1 ≤ μ)
    (hs : Summable (fun k : Lattice => (weight μ k.1 k.2)^2))
    (hw : Summable (majorant μ))
    (hline : ∀ r : ℝ, 1 ≤ r → Summable (fun n : ℤ => (r + (n:ℝ)^2)⁻¹)) :
    Summable (canceled μ) ∧ |∑' k : Lattice, canceled μ k| ≤
      100 * ∑' k : Lattice, majorant μ k := by
  let increment (k : Lattice) := primitive μ (k.1 + 1, k.2) - primitive μ k
  have hC : Summable (canceled μ) := by
    unfold canceled
    apply hs.sub
    apply (hs.mul_left 4).of_nonneg_of_le
    · intro k
      have := weight_pos μ k.1 k.2 hμ
      positivity
    · intro k
      have he : 4 * (k.1 : ℝ)^2 * weight μ k.1 k.2 ^ 3 =
          ((k.1 : ℝ)^2 * weight μ k.1 k.2) * (4 * weight μ k.1 k.2 ^ 2) := by ring
      rw [he]
      exact mul_le_of_le_one_left (by positivity) (x_sq_weight μ k.1 k.2 hμ)
  have hErr (k : Lattice) : ‖increment k - canceled μ k‖ ≤ 100 * majorant μ k := by
    simpa only [Real.norm_eq_abs, increment, primitive, Int.cast_add, Int.cast_one,
      canceled, majorant, ← mul_assoc, add_comm (1 : ℝ)] using finite_difference μ k.1 k.2 hμ
  have hE : Summable (fun k => ‖increment k - canceled μ k‖) :=
    (hw.mul_left 100).of_nonneg_of_le (fun _ => norm_nonneg _) hErr
  have hI : Summable increment := by
    apply Summable.congr (hE.of_norm.add hC)
    intro k
    ring
  have hI0 : (∑' k, increment k) = 0 := by
    let swap := Equiv.prodComm ℤ ℤ
    have hswap : Summable (fun k : Lattice => increment (swap k)) := swap.summable_iff.mpr hI
    rw [← swap.tsum_eq increment, hswap.tsum_prod]
    calc
      _ = ∑' y : ℤ, (0 : ℝ) := by
        apply tsum_congr
        intro y
        change (∑' x : ℤ, (primitive μ (x+1,y) - primitive μ (x,y))) = 0
        let F (x : ℤ) := primitive μ (x,y)
        have hF : Summable F := primitive_summable_line μ hμ y hline
        let e := Equiv.addRight (1 : ℤ)
        have hFE : Summable (F ∘ e) := e.summable_iff.mpr hF
        change (∑' x : ℤ, ((F ∘ e) x - F x)) = 0
        rw [hFE.tsum_sub hF, show (∑' x : ℤ, (F ∘ e) x) = ∑' x, F x from e.tsum_eq F, sub_self]
      _ = 0 := by simp
  refine ⟨hC, ?_⟩
  have hnorm := norm_tsum_le_tsum_norm hE
  rw [hI.tsum_sub hC, hI0, zero_sub, norm_neg, Real.norm_eq_abs] at hnorm
  have he := hE.tsum_le_tsum hErr (hw.mul_left 100)
  rw [tsum_mul_left] at he
  exact hnorm.trans he

/-- Comparison with a telescoping difference, uniform as μ tends to infinity. -/
lemma lattice_line_bound (μ : ℝ) (hμ : 1 ≤ μ) :
    Summable (fun n : ℤ => (μ + (n : ℝ)^2)⁻¹) ∧
    (∑' n : ℤ, (μ + (n : ℝ)^2)⁻¹) ≤ 8 / Real.sqrt μ := by
  have hm : 0 < μ := by linarith
  let t := Real.sqrt μ
  have ht : 1 ≤ t := Real.one_le_sqrt.mpr hμ
  have ht' : 0 < t := by linarith
  have hs : t ^ 2 = μ := Real.sq_sqrt hm.le
  let f := fun n : ℤ => (μ + (n : ℝ)^2)⁻¹
  let g := fun n : ℕ => 4 / (t + (n : ℝ))
  have hn : ∀ n : ℕ, 0 ≤ f n := by intro n; unfold f; positivity
  have hb : ∀ n : ℕ, ∑ i ∈ Finset.range n, f i ≤ 4 / t := by
    intro n
    calc
      _ ≤ ∑ i ∈ Finset.range n, (g i - g (i+1)) := by
        apply Finset.sum_le_sum
        intro i _
        unfold f g
        push_cast
        have hi : 1 ≤ t + (i : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) i]
        field_simp
        nlinarith [sq_nonneg (t - i), mul_le_mul_of_nonneg_left hi (by linarith : 0 ≤ t + (i : ℝ))]
      _ = g 0 - g n := Finset.sum_range_sub' g n
      _ ≤ 4 / t := by
        have hgn : 0 ≤ g n := by unfold g; positivity
        simpa [g] using (sub_le_self (g 0) hgn)
  have hp := (summable_of_sum_range_le hn hb).hasSum
  have hq : HasSum (fun n : ℕ => f (-(n : ℤ))) (∑' n : ℕ, f n) := by
    simpa [f] using hp
  have hz := HasSum.of_nat_of_neg (f := f) hp hq
  refine ⟨hz.summable, ?_⟩
  change (∑' n, f n) ≤ 8 / t
  rw [hz.tsum_eq]
  have hz0 : 0 ≤ f 0 := by unfold f; positivity
  rw [show (8:ℝ) / t = 4 / t + 4 / t by ring]
  exact (sub_le_self _ hz0).trans (add_le_add (Real.tsum_le_of_sum_range_le hn hb)
    (Real.tsum_le_of_sum_range_le hn hb))

theorem lattice_one_line (μ : ℝ) (hμ : 1 ≤ μ) :
    Summable (fun n : ℤ => (μ + (n : ℝ)^2)⁻¹) :=
  (lattice_line_bound μ hμ).1

lemma lattice_majorant (μ : ℝ) (hμ : 1 ≤ μ) :
    Summable (fun k : ℤ × ℤ => (μ + (k.1 : ℝ)^2)⁻¹ * (μ + (k.2 : ℝ)^2)⁻¹) ∧
    (∑' k : ℤ × ℤ, (μ + (k.1 : ℝ)^2)⁻¹ * (μ + (k.2 : ℝ)^2)⁻¹) ≤ 64 / μ := by
  have hm : 0 < μ := by linarith
  let f := fun i : ℤ => (μ + (i : ℝ)^2)⁻¹
  have hn : ∀ i, 0 ≤ f i := by intro i; unfold f; positivity
  obtain ⟨hf, hb⟩ := lattice_line_bound μ hμ
  have hs := hf.mul_of_nonneg hf hn hn
  refine ⟨hs, ?_⟩
  rw [(hf.hasSum.mul hf.hasSum hs).tsum_eq]
  calc
    _ ≤ (8 / Real.sqrt μ) * (8 / Real.sqrt μ) :=
      mul_self_le_mul_self (tsum_nonneg hn) hb
    _ = 64 / μ := by rw [← sq, div_pow, Real.sq_sqrt hm.le]; norm_num

lemma weight_sq_bound (μ x y : ℝ) (hμ : 1 ≤ μ) :
    weight μ x y ^ 2 ≤ (μ + x^2)⁻¹ * (μ + y^2)⁻¹ := by
  have hm : 0 < μ := by linarith
  unfold weight
  rw [inv_pow, ← mul_inv, sq]
  apply inv_anti₀ (by positivity)
  exact mul_le_mul (by nlinarith [sq_nonneg y]) (by nlinarith [sq_nonneg x])
    (by positivity) (by positivity)

theorem lattice_square (μ : ℝ) (hμ : 1 ≤ μ) :
    Summable (fun k : ℤ × ℤ => (weight μ k.1 k.2)^2) :=
  Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun _ => weight_sq_bound _ _ _ hμ)
    (lattice_majorant μ hμ).1

lemma lattice_weight_product (μ x y : ℝ) (hμ : 1 ≤ μ) : (1 + |x|) * weight μ x y ^ 3 ≤
      2 / Real.sqrt μ * ((μ + x^2)⁻¹ * (μ + y^2)⁻¹) := by
    have hm : 0 < μ := by linarith
    have ht := Real.one_le_sqrt.mpr hμ
    have hp : 0 < Real.sqrt μ := by linarith
    have hx : (1 + |x|) * weight μ x y ≤ 2 / Real.sqrt μ := by
      unfold weight
      field_simp
      nlinarith [Real.sq_sqrt hm.le, sq_nonneg (Real.sqrt μ - |x|), sq_abs x,
        sq_nonneg y, sq_nonneg x]
    rw [show (3 : ℕ) = 1 + 2 by decide, pow_add, pow_one, ← mul_assoc]
    exact mul_le_mul hx (weight_sq_bound _ _ _ hμ) (sq_nonneg _) (by positivity)

lemma lattice_comparison {ι : Type} (f g : ι → ℝ) (c B : ℝ)
    (hc : 0 ≤ c) (h : ∀ i, 0 ≤ f i) (hle : ∀ i, f i ≤ c * g i)
    (hg : Summable g) (hb : ∑' i, g i ≤ B) :
    Summable f ∧ (∑' i, f i) ≤ c * B := by
  have hd : Summable (fun i => c * g i) := hg.mul_left c
  have hf := Summable.of_nonneg_of_le h hle hd
  refine ⟨hf, (hf.tsum_le_tsum hle hd).trans ?_⟩
  rw [tsum_mul_left]
  exact mul_le_mul_of_nonneg_left hb hc

theorem lattice_weighted (μ : ℝ) (hμ : 1 ≤ μ) :
    Summable (fun k : ℤ × ℤ => (1 + |(k.1 : ℝ)|) * (weight μ k.1 k.2)^3) ∧
    (∑' k : ℤ × ℤ, (1 + |(k.1 : ℝ)|) * (weight μ k.1 k.2)^3) ≤
        128 / (μ * Real.sqrt μ) := by
  have hm : 0 < μ := by linarith
  have ht := Real.one_le_sqrt.mpr hμ
  have hp : 0 < Real.sqrt μ := by linarith
  have hw : ∀ x y : ℝ, 0 < weight μ x y := by
    intro x y
    unfold weight
    positivity
  obtain ⟨ha, hb⟩ := lattice_majorant μ hμ
  rw [show (128 : ℝ) / (μ * Real.sqrt μ) = (2 / Real.sqrt μ) * (64 / μ) by ring]
  refine lattice_comparison _ (fun k : ℤ × ℤ =>
    (μ + (k.1 : ℝ)^2)⁻¹ * (μ + (k.2 : ℝ)^2)⁻¹) _ _ (by positivity) ?_ ?_ ha hb
  · intro k
    exact mul_nonneg (by positivity) (pow_nonneg (hw _ _).le _)
  · intro k
    exact lattice_weight_product μ k.1 k.2 hμ


private theorem weight_symm (μ x y : ℝ) : weight μ y x = weight μ x y := by
  simp [weight, add_right_comm]

noncomputable def directional (μ : ℝ) (k : Lattice) : ℝ :=
  (k.1 : ℝ)^2 * weight μ k.1 k.2 ^ 3

private theorem directional_summable (μ : ℝ) (hμ : 1 ≤ μ)
    (hs : Summable (fun k : Lattice => (weight μ k.1 k.2)^2)) :
    Summable (directional μ) := by
  apply hs.of_nonneg_of_le
  · intro k
    unfold directional
    have := weight_pos μ k.1 k.2 hμ
    positivity
  · intro k
    calc
      directional μ k = ((k.1 : ℝ)^2 * weight μ k.1 k.2) * weight μ k.1 k.2 ^ 2 := by
        unfold directional
        ring
      _ ≤ _ := mul_le_of_le_one_left (sq_nonneg _) (x_sq_weight μ k.1 k.2 hμ)

private noncomputable def cross (μ : ℝ) (k : Lattice) : ℝ :=
  (k.1 : ℝ) * (k.2 : ℝ) * weight μ k.1 k.2 ^ 3

private theorem cross_summable (μ : ℝ) (hμ : 1 ≤ μ)
    (hs : Summable (fun k : Lattice => (weight μ k.1 k.2)^2)) :
    Summable (cross μ) := by
  apply Summable.of_norm
  apply hs.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro k
  set x : ℝ := (k.1 : ℝ)
  set y : ℝ := (k.2 : ℝ)
  let w := weight μ x y
  have hw : 0 < w := weight_pos μ x y hμ
  have hxy : |x| * |y| * w ≤ 1 := by
    dsimp [w]
    rw [weight, ← div_eq_mul_inv]
    apply (div_le_one₀ (by nlinarith [sq_nonneg x, sq_nonneg y])).2
    rw [← sq_abs x, ← sq_abs y]
    nlinarith [sq_nonneg (|x|-|y|), sq_nonneg (|x|), sq_nonneg (|y|)]
  change ‖x*y*w^3‖ ≤ w^2
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (pow_pos hw _)]
  calc
    _ = (|x| * |y| * w) * w^2 := by ring
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hxy (sq_nonneg w)

private theorem cross_zero (μ : ℝ) : (∑' k : Lattice, cross μ k) = 0 := by
  let e := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  have he (k : Lattice) : cross μ (e k) = - cross μ k := by
    change cross μ (-k.1,k.2) = _
    simp [cross, weight, Int.cast_neg, neg_mul]
  have hh := e.tsum_eq (cross μ)
  simp_rw [he, tsum_neg] at hh
  linarith

theorem scalar_covariance (μ a b : ℝ) (hμ : 1 ≤ μ)
    (hs : Summable (fun k : Lattice => (weight μ k.1 k.2)^2)) :
    Summable (fun k : Lattice =>
      (a * (k.1:ℝ) + b * (k.2:ℝ)) ^ 2 * weight μ k.1 k.2 ^ 3) ∧
    (∑' k : Lattice, (a * (k.1:ℝ) + b * (k.2:ℝ)) ^ 2 * weight μ k.1 k.2 ^ 3) =
      (a^2+b^2) * (∑' k : Lattice, directional μ k) := by
  have hd := directional_summable μ hμ hs
  have hc := cross_summable μ hμ hs
  let e := Equiv.prodComm ℤ ℤ
  have hform : (fun k : Lattice =>
      (a * (k.1:ℝ) + b * (k.2:ℝ)) ^ 2 * weight μ k.1 k.2 ^ 3) =
      (fun k : Lattice => a^2 * directional μ k + (2*a*b) * cross μ k +
        b^2 * directional μ (e k)) := by
    funext k
    change _ = a^2 * directional μ k + (2*a*b) * cross μ k + b^2 * directional μ (k.2,k.1)
    simp only [directional, cross, weight_symm μ (k.1:ℝ) (k.2:ℝ)]
    ring
  rw [hform]
  have ha := hd.mul_left (a^2)
  have hx := hc.mul_left (2*a*b)
  have hy : Summable (fun k : Lattice => b^2 * directional μ (e k)) :=
    (e.summable_iff.mpr hd).mul_left (b^2)
  refine ⟨(ha.add hx).add hy, ?_⟩
  rw [(ha.add hx).tsum_add hy, ha.tsum_add hx, tsum_mul_left, tsum_mul_left, tsum_mul_left,
    cross_zero, mul_zero, add_zero, e.tsum_eq, ← add_mul]

theorem complex_covariance (μ : ℝ) (a b : ℂ) (hμ : 1 ≤ μ)
    (hs : Summable (fun k : Lattice => (weight μ k.1 k.2)^2)) :
    Summable (fun k : Lattice =>
      ‖a * (k.1:ℂ) + b * (k.2:ℂ)‖ ^ 2 * weight μ k.1 k.2 ^ 3) ∧
    (∑' k : Lattice, ‖a * (k.1:ℂ) + b * (k.2:ℂ)‖ ^ 2 * weight μ k.1 k.2 ^ 3) =
      (‖a‖^2+‖b‖^2) * (∑' k : Lattice, directional μ k) := by
  have hr := scalar_covariance μ a.re b.re hμ hs
  have hi := scalar_covariance μ a.im b.im hμ hs
  have hsplit : (fun k : Lattice =>
      ‖a * (k.1:ℂ) + b * (k.2:ℂ)‖ ^ 2 * weight μ k.1 k.2 ^ 3) =
      (fun k : Lattice =>
        (a.re * (k.1:ℝ) + b.re * (k.2:ℝ)) ^ 2 * weight μ k.1 k.2 ^ 3 +
        (a.im * (k.1:ℝ) + b.im * (k.2:ℝ)) ^ 2 * weight μ k.1 k.2 ^ 3) := by
    funext k
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.intCast_re, Complex.intCast_im, mul_zero, sub_zero, zero_add]
    ring
  rw [hsplit]
  refine ⟨hr.1.add hi.1, ?_⟩
  rw [hr.1.tsum_add hi.1, hr.2, hi.2, Complex.sq_norm, Complex.sq_norm,
    Complex.normSq_apply, Complex.normSq_apply]
  ring


open MeasureTheory

theorem born_summable (a : Lattice → ℂ × ℂ)
    (ha : Summable (fun q => ‖(a q).1‖ ^ 2 + ‖(a q).2‖ ^ 2))
    (μ : ℝ) (hμ : 1 ≤ μ) :
    Summable (fun k : Lattice => weight μ k.1 k.2 ^ 2) ∧
    Summable (fun z : Lattice × Lattice =>
      ‖(a z.1).1 * (z.2.1 : ℂ) + (a z.1).2 * (z.2.2 : ℂ)‖ ^ 2 *
        weight μ z.2.1 z.2.2 ^ 3) := by
  have hs := lattice_square μ hμ
  refine ⟨hs, ?_⟩
  apply (summable_prod_of_nonneg (fun z => ?_)).2
  · refine ⟨fun q => (complex_covariance μ (a q).1 (a q).2 hμ hs).1, ?_⟩
    simp_rw [(complex_covariance μ (a _).1 (a _).2 hμ hs).2]
    exact ha.mul_right _
  · have h := weight_pos μ z.2.1 z.2.2 hμ
    positivity

private theorem leadingBorn_eq (a : Lattice → ℂ × ℂ)
    (ha : Summable (fun q => ‖(a q).1‖ ^ 2 + ‖(a q).2‖ ^ 2))
    (μ : ℝ) (hμ : 1 ≤ μ) :
    leadingBornDifference a μ = coefficientMass a * ∑' k : Lattice, canceled μ k := by
  have hs := lattice_square μ hμ
  have hd := directional_summable μ hμ hs
  have hh (q : Lattice) := (complex_covariance μ (a q).1 (a q).2 hμ hs).2
  unfold leadingBornDifference
  simp_rw [hh]
  rw [ha.tsum_mul_right, ← mul_assoc]
  unfold coefficientMass canceled
  have hEq (k : Lattice) :
      weight μ k.1 k.2 ^ 2 - 4 * (k.1 : ℝ)^2 * weight μ k.1 k.2 ^ 3 =
        weight μ k.1 k.2 ^ 2 - 4 * directional μ k := by
    unfold directional
    ring
  simp_rw [hEq]
  rw [hs.tsum_sub (hd.mul_left _), tsum_mul_left]
  ring

theorem born_bound (a : Lattice → ℂ × ℂ)
    (ha : Summable (fun q => ‖(a q).1‖ ^ 2 + ‖(a q).2‖ ^ 2))
    (μ : ℝ) (hμ : 1 ≤ μ) :
    |leadingBornDifference a μ| ≤ 12800 * coefficientMass a / (μ * Real.sqrt μ) := by
  have hw := lattice_weighted μ hμ
  have hCan := canceled_bound μ hμ (lattice_square μ hμ) hw.1 lattice_one_line
  have hMass : 0 ≤ coefficientMass a := by
    unfold coefficientMass
    exact tsum_nonneg (fun _ => by positivity)
  rw [leadingBorn_eq a ha μ hμ, abs_mul, abs_of_nonneg hMass]
  calc
    _ ≤ coefficientMass a * (100 * ∑' k : Lattice, majorant μ k) :=
      mul_le_mul_of_nonneg_left hCan.2 hMass
    _ ≤ coefficientMass a * (100 * (128 / (μ * Real.sqrt μ))) := by
      gcongr
      exact hw.2
    _ = _ := by ring

private theorem leadingBorn_measurable (a : Lattice → ℂ × ℂ) :
    Measurable (leadingBornDifference a) := by
  have hw (k : Lattice) : Measurable (fun μ : ℝ => weight μ k.1 k.2) := by
    unfold weight
    fun_prop
  unfold leadingBornDifference
  apply Measurable.sub
  · exact measurable_const.mul (Measurable.tsum (fun k => (hw k).pow_const 2))
  · exact measurable_const.mul (Measurable.tsum (fun q => Measurable.tsum
      (fun k => measurable_const.mul ((hw k).pow_const 3))))

theorem born_integrable (a : Lattice → ℂ × ℂ)
    (ha : Summable (fun q => ‖(a q).1‖ ^ 2 + ‖(a q).2‖ ^ 2)) :
    IntegrableOn (leadingBornDifference a) (Set.Ioi (1 : ℝ)) := by
  have hU : IntegrableOn (fun μ : ℝ => (12800 * coefficientMass a) * μ ^ (-(3/2 : ℝ)))
      (Set.Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : -(3/2 : ℝ) < -1) (by norm_num : 0 < (1 : ℝ))).const_mul _
  apply hU.mono' (leadingBorn_measurable a).aestronglyMeasurable
  apply (ae_restrict_iff' measurableSet_Ioi).2
  apply Filter.Eventually.of_forall
  intro μ hμ
  have hμp : 0 < μ := zero_lt_one.trans hμ
  have he : μ ^ (-(3/2 : ℝ)) = (μ * Real.sqrt μ)⁻¹ := by
    have hh : μ * μ^(1/2 : ℝ) = μ^(3/2 : ℝ) := by
      calc
        _ = μ^(1 : ℝ) * μ^(1/2 : ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_add hμp]; norm_num
    rw [Real.sqrt_eq_rpow, hh, Real.rpow_neg hμp.le]
  rw [Real.norm_eq_abs, he, ← div_eq_mul_inv]
  exact born_bound a ha μ hμ.le


theorem first_order_odd (μ a b : ℝ) :
    (∑' k : Lattice, (a * (k.1 : ℝ) + b * (k.2 : ℝ)) * weight μ k.1 k.2 ^ 2) = 0 := by
  let e := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.neg ℤ)
  let f (k : Lattice) := (a * (k.1 : ℝ) + b * (k.2 : ℝ)) * weight μ k.1 k.2 ^ 2
  have he (k : Lattice) : f (e k) = - f k := by
    change f (-k.1,-k.2) = - f k
    unfold f
    simp only [Int.cast_neg, weight, even_two.neg_pow, mul_neg, ← neg_add, neg_mul]
  have hh := e.tsum_eq f
  simp_rw [he, tsum_neg] at hh
  change (∑' k, f k) = 0
  linarith

end Resolvent507110

theorem OMA.solution : type_of% @OMA.S_mo_507110.main := by
  refine ⟨Resolvent507110.first_order_odd, ?_⟩
  intro a ha
  refine ⟨?_, Resolvent507110.born_integrable a ha⟩
  intro μ hμ
  obtain ⟨hB₁, hB₂⟩ := Resolvent507110.born_summable a ha μ hμ
  exact ⟨hB₁, hB₂, Resolvent507110.born_bound a ha μ hμ⟩
