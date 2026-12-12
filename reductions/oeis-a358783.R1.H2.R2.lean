import OMAReductions.R_oeis_a358783_R1
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A358783
-- Use the shared-endpoint projection from the board, then take the
-- unique odd-order half-angle. The remaining obstruction is one
-- fixed four-variable trace test at all odd orders, including mixed orders.
-- Related work: https://github.com/lefttosolve2/open-math-agents/pull/206840
namespace OMA.R_oeis_a358783_R1_H2_R2
open OMA.S_oeis_a358783
open OMA.R_oeis_a358783_R1 (vunit circle_eq)
open scoped ComplexConjugate

/-- Recover the common endpoint. The third chord may meet b or c. -/
def H1 : Prop := ∀ {n : ℕ}, Odd n → 3 ≤ n → ∀ p q r : ℕ × ℕ,
  p.1 < p.2 → p.2 < n → q.1 < q.2 → q.2 < n → r.1 < r.2 → r.2 < n →
  p ≠ q → p ≠ r → q ≠ r →
  ¬ ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup →
  ∀ z : ℂ, (∀ j < n, z ≠ vertex n j) →
  OnCircle n p.1 p.2 z → OnCircle n q.1 q.2 z → OnCircle n r.1 r.2 z →
  ∃ a b c d e : ℂ, a^n=1 ∧ b^n=1 ∧ c^n=1 ∧ d^n=1 ∧ e^n=1 ∧
    a≠b ∧ a≠c ∧ b≠c ∧ a≠d ∧ a≠e ∧ d≠e ∧ z≠a ∧
    ((z-a).re*(z-b).re + (z-a).im*(z-b).im=0) ∧
    ((z-a).re*(z-c).re + (z-a).im*(z-c).im=0) ∧
    ((z-d).re*(z-e).re + (z-d).im*(z-e).im=0)

/-- Rotate b and c to conjugate roots. The intersection point is
    fixed by a real part and an imaginary part. -/
def H2 : Prop := ∀ {n : ℕ}, Odd n → 3 ≤ n → ∀ a b c d e z : ℂ,
  a^n=1 → b^n=1 → c^n=1 → d^n=1 → e^n=1 →
  a≠b → a≠c → b≠c → a≠d → a≠e → d≠e → z≠a →
  (z-a).re*(z-b).re + (z-a).im*(z-b).im=0 →
  (z-a).re*(z-c).re + (z-a).im*(z-c).im=0 →
  (z-d).re*(z-e).re + (z-d).im*(z-e).im=0 →
  ∃ x y u v : ℂ, x^n=1 ∧ y^n=1 ∧ u^n=1 ∧ v^n=1 ∧
    x ≠ conj x ∧ y ≠ x ∧ y ≠ conj x ∧ y ≠ u ∧ y ≠ v ∧ u ≠ v ∧
    4 + 2*(x.re^2 - x.im^2) - 2*(y.re^2 - y.im^2) +
      4*(u.re*v.re + u.im*v.im) - 4*x.re*(u.re+v.re) - 4*y.im*(u.im+v.im) = 0

/-- The remaining orders divisible by three. Expanding into pairs of conjugate
    monomials gives the trace test in the accompanying argument. -/
def H3 : Prop := ∀ {n : ℕ}, Odd n → 3 ≤ n → 3 ∣ n → ∀ x y u v : ℂ,
  x^n=1 → y^n=1 → u^n=1 → v^n=1 →
    x ≠ conj x → y ≠ x → y ≠ conj x → y ≠ u → y ≠ v → u ≠ v →
    4 + 2*(x.re^2 - x.im^2) - 2*(y.re^2 - y.im^2) +
      4*(u.re*v.re + u.im*v.im) - 4*x.re*(u.re+v.re) - 4*y.im*(u.im+v.im) ≠ 0

/-- Orders prime to three allow specialization at two primitive roots
    related by cubing, in characteristic two. -/
def H4 : Prop := ∀ {n : ℕ}, Odd n → 3 ≤ n → ¬ 3 ∣ n → ∀ x y u v : ℂ,
  x^n=1 → y^n=1 → u^n=1 → v^n=1 →
    x ≠ conj x → y ≠ x → y ≠ conj x → y ≠ u → y ≠ v → u ≠ v →
    4 + 2*(x.re^2 - x.im^2) - 2*(y.re^2 - y.im^2) +
      4*(u.re*v.re + u.im*v.im) - 4*x.re*(u.re+v.re) - 4*y.im*(u.im+v.im) ≠ 0

private theorem fromEq {n i j : ℕ} (z : ℂ)
    (h : let s := vertex n i + vertex n j
         (s.re-z.re)^2 + (s.im-z.im)^2 + z.re^2 + z.im^2 = 2) :
    OnCircle n i j z := by
  have hu := vunit n i
  have hv := vunit n j
  rw [Complex.normSq_apply] at hu hv
  unfold OnCircle
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  simp only [div_pow, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.add_re,Complex.add_im, Complex.div_ofNat_re,Complex.div_ofNat_im]
  simp only [Complex.add_re,Complex.add_im] at h
  nlinarith only [h,hu,hv]

private theorem recover (a b c : ℂ) :
    let u := b-a
    let v := c-a
    let h := Complex.normSq b - Complex.normSq a
    let k := Complex.normSq c - Complex.normSq a
    let D := 2*(u.re*v.im-u.im*v.re)
    let X := h*v.im-k*u.im
    let Y := u.re*k-v.re*h
    D ≠ 0 → (a.re-X/D)^2 + (a.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2 →
    ((b.re-X/D)^2 + (b.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2) ∧
    ((c.re-X/D)^2 + (c.im-Y/D)^2 + (X/D)^2 + (Y/D)^2 = 2) := by
  intro u v h k D X Y hD ha
  have hx : 2*(u.re*(X/D)+u.im*(Y/D))=h := by
    field_simp
    unfold X Y D
    ring
  have hy : 2*(v.re*(X/D)+v.im*(Y/D))=k := by
    field_simp
    unfold X Y D
    ring
  simp only [u, v, h, k, Complex.sub_re,Complex.sub_im,Complex.normSq_apply] at hx hy
  constructor
  · linarith only [hx,ha]
  · linarith only [hy,ha]

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a358783_R1.H2 := by
  intro fork projection test cubic n hn hn' p q r hp hpn hq hqn hr hrn hpq hpr hqr dup s a b c u v h k D X Y hD hpz
  by_contra! non
  let z : ℂ := ⟨X/D,Y/D⟩
  have hrz := recover a b c hD (circle_eq hpz)
  have cq : OnCircle n q.1 q.2 z := fromEq z hrz.1
  have cr : OnCircle n r.1 r.2 z := fromEq z hrz.2
  obtain ⟨A,B,C,E,F,hA,hB,hC,hE,hF,hAB,hAC,hBC,hAE,hAF,hEF,hz,h₁,h₂,h₃⟩ :=
    fork hn hn' p q r hp hpn hq hqn hr hrn hpq hpr hqr dup z non hpz cq cr
  obtain ⟨x,y,w,t,xx,yy,ww,tt,hx,hy,hy',hw,ht,hwt,van⟩ :=
    projection hn hn' A B C E F z hA hB hC hE hF hAB hAC hBC hAE hAF hEF hz h₁ h₂ h₃
  by_cases tri : 3 ∣ n
  · exact test hn hn' tri x y w t xx yy ww tt hx hy hy' hw ht hwt van
  · exact cubic hn hn' tri x y w t xx yy ww tt hx hy hy' hw ht hwt van

end OMA.R_oeis_a358783_R1_H2_R2
