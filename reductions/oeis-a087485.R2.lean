import OMAStatements.S_oeis_a087485
import Mathlib

-- Credit: @sunidhiashtekar
-- Extends thehalvo's prime-power divisor-sum method and the two-simple-prime reduction.
namespace OMA.R_oeis_a087485_R2
open OMA.S_oeis_a087485

/-- For two arbitrary new prime powers, their exponents must give a signed
factor pair of a single integer that is independent of both exponents. -/
def H1 : Prop := ∀ b p q a e : ℕ, p.Prime → q.Prime → p < q →
  b.Coprime p → b.Coprime q →
  let D := (sigma b : ℤ)*p*q - 2*b*((p:ℤ)-1)*((q:ℤ)-1)
  let K := (sigma b : ℤ)^2*p*q - D*((sigma b : ℤ)+6*((p:ℤ)-1)*((q:ℤ)-1))
  (2*(b*p^a*q^e) = sigma (b*p^a*q^e)+6 ↔
    (D*(p:ℤ)^a-(sigma b : ℤ)*q)*
    (D*(q:ℤ)^e-(sigma b : ℤ)*p) = K)

/-- Search a signed divisor pair and recover both prime powers from its factors. -/
def H2 : Prop := ∃ b p q a e : ℕ, ∃ u v : ℤ,
  let D := (sigma b : ℤ)*p*q - 2*b*((p:ℤ)-1)*((q:ℤ)-1)
  let K := (sigma b : ℤ)^2*p*q - D*((sigma b : ℤ)+6*((p:ℤ)-1)*((q:ℤ)-1))
  Odd b ∧ b.Coprime 5 ∧ p.Prime ∧ q.Prime ∧ 2<p ∧ p<q ∧
  p≠5 ∧ q≠5 ∧ b.Coprime p ∧ b.Coprime q ∧ 0<a ∧ 0<e ∧
  u*v=K ∧
  u+(sigma b : ℤ)*q=D*(p:ℤ)^a ∧
  v+(sigma b : ℤ)*p=D*(q:ℤ)^e

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a087485.main := by
  rintro identity ⟨b,p,q,a,e,u,v,ob,b5,pp,pq,hp,hq,p5,q5,bp,bq,ha,he,uv,hu,hv⟩
  have oddp := pp.odd_of_ne_two (by omega)
  have oddq := pq.odd_of_ne_two (by omega)
  have fivep := (Nat.coprime_primes pp (by decide : Nat.Prime 5)).mpr p5
  have fiveq := (Nat.coprime_primes pq (by decide : Nat.Prime 5)).mpr q5
  refine ⟨b*p^a*q^e,?_,(ob.mul oddp.pow).mul oddq.pow,?_,
    (b5.mul_left (fivep.pow_left _)).mul_left (fiveq.pow_left _)⟩
  · have hb : 0 < b := by obtain ⟨t,ht⟩ := ob; omega
    have pa := Nat.pow_le_pow_right pp.pos (show 1≤a by omega)
    have qe := Nat.pow_le_pow_right pq.pos (show 1≤e by omega)
    simp only [pow_one] at pa qe
    have A := Nat.mul_le_mul (show 1≤b by omega) (show 3≤p^a by omega)
    have B := Nat.mul_le_mul (show 3≤b*p^a by simpa using A)
      (show 4≤q^e by omega)
    omega
  · apply (identity b p q a e pp pq hq bp bq).mpr
    rw [← hu, ← hv]
    simpa using uv

end OMA.R_oeis_a087485_R2
