import OMAReductions.R_oeis_a358783_R1_H2_R2
import Mathlib

-- Credit: @DoyeonKim3604
-- Source: https://oeis.org/A358783
-- We use the vertex identities from the parent reduction
-- https://lefttosolve.com/r/19714 and the shared-endpoint
-- observation on the board. See also the different split in #206840.
open OMA.S_oeis_a358783 OMA.R_oeis_a358783_R1

namespace SharedH1
open scoped ComplexConjugate
private def perp (z a b : ℂ) : Prop :=
  (z-a).re*(z-b).re + (z-a).im*(z-b).im = 0

private theorem rootEq {n : ℕ} (h : n ≠ 0) (k : ℕ) :
    vertex n k ^ n = 1 := by
  rw [vertex_pow, ← pow_mul, Nat.mul_comm, pow_mul,
    (Complex.isPrimitiveRoot_exp n h).pow_eq_one, one_pow]

private theorem rootNe {n i j : ℕ} (hi : i < n) (hj : j < n) (ne : i ≠ j) :
    vertex n i ≠ vertex n j := by
  rw [vertex_pow, vertex_pow]
  exact fun e => ne ((Complex.isPrimitiveRoot_exp n (by omega)).pow_inj hi hj e)

private theorem unitRoot (n i : ℕ) : vertex n i * conj (vertex n i) = 1 := by
  rw [Complex.mul_conj, vunit, Complex.ofReal_one]

private theorem fromCircle {n i j : ℕ} {z : ℂ} (c : OnCircle n i j z) :
    perp z (vertex n i) (vertex n j) := by
  unfold OnCircle at c
  have h := congrArg (fun t : ℝ => t^2) c
  rw [Complex.sq_norm, div_pow, Complex.sq_norm] at h
  rw [show (2:ℂ) = ((2:ℝ):ℂ) by norm_num] at h
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.div_ofReal_re, Complex.div_ofReal_im] at h
  unfold perp
  simp only [Complex.sub_re, Complex.sub_im]
  linear_combination h

private theorem perp.swap {z a b : ℂ} (h : perp z a b) : perp z b a := by
  unfold perp at *
  rwa [mul_comm (z-b).re, mul_comm (z-b).im]

private theorem starPerp {z a b : ℂ} (h : perp z a b) :
    conj (z-a) * (z-b) + (z-a) * conj (z-b) = 0 := by
  unfold perp at h
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.zero_re, Complex.zero_im]
  · linear_combination 2 * h
  · ring

-- Two other endpoints of diameter circles through the shared vertex and z
-- determine their product. A third endpoint must agree with one of them.
private theorem productEq {z a b c : ℂ}
    (hb : b * conj b = 1) (hc : c * conj c = 1)
    (hne : b ≠ c) (pb : perp z a b) (pc : perp z a c) :
    conj (z-a) * b * c = z-a := by
  have eq : conj (z-a) * (b-c) + (z-a) * (conj b-conj c) = 0 := by
    have x := starPerp pb
    have y := starPerp pc
    rw [map_sub _ z b] at x
    rw [map_sub _ z c] at y
    linear_combination y - x
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  linear_combination b*c*eq - (z-a)*c*hb + (z-a)*b*hc

private theorem onlyTwo {n a b c d : ℕ} {z : ℂ} (nz : z ≠ vertex n a)
    (hb : b < n) (hc : c < n) (hd : d < n)
    (bc : b ≠ c) (bd : b ≠ d)
    (pb : perp z (vertex n a) (vertex n b)) (pc : perp z (vertex n a) (vertex n c))
    (pd : perp z (vertex n a) (vertex n d)) : c = d := by
  have hbc := productEq (unitRoot n b) (unitRoot n c) (rootNe hb hc bc) pb pc
  have hbd := productEq (unitRoot n b) (unitRoot n d) (rootNe hb hd bd) pb pd
  have tmp : conj (z-vertex n a) * vertex n b ≠ 0 := by
    intro h
    rw [h,zero_mul] at hbc
    exact sub_ne_zero.mpr nz hbc.symm
  exact by
    by_contra ne
    exact rootNe hc hd ne (mul_left_cancel₀ tmp (hbc.trans hbd.symm))

set_option maxHeartbeats 700000 in
theorem extractFork {n : ℕ} (hn : Odd n) (hn' : 3 ≤ n) (p q r : ℕ × ℕ)
    (hp : p.1 < p.2) (hpn : p.2 < n) (hq : q.1 < q.2) (hqn : q.2 < n)
    (hr : r.1 < r.2) (hrn : r.2 < n) (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
    (rep : ¬ ([p.1,p.2,q.1,q.2,r.1,r.2] : List ℕ).Nodup)
    (z : ℂ) (non : ∀ j < n, z ≠ vertex n j)
    (cp : OnCircle n p.1 p.2 z) (cq : OnCircle n q.1 q.2 z)
    (cr : OnCircle n r.1 r.2 z) :
    ∃ a b c d e : ℂ, a^n=1 ∧ b^n=1 ∧ c^n=1 ∧ d^n=1 ∧ e^n=1 ∧
      a≠b ∧ a≠c ∧ b≠c ∧ a≠d ∧ a≠e ∧ d≠e ∧ z≠a ∧
      ((z-a).re*(z-b).re + (z-a).im*(z-b).im=0) ∧
      ((z-a).re*(z-c).re + (z-a).im*(z-c).im=0) ∧
      ((z-d).re*(z-e).re + (z-d).im*(z-e).im=0) := by
  have hn0 := (lt_of_lt_of_le (by decide : 0 < 3) hn').ne'
  have build {a b aa c d e : ℕ}
      (pb : perp z (vertex n a) (vertex n b))
      (pc : perp z (vertex n aa) (vertex n c))
      (pd : perp z (vertex n d) (vertex n e))
      (h : a=aa ∧ a<n ∧ b<n ∧ c<n ∧ d<n ∧ e<n ∧
         a≠b ∧ a≠c ∧ b≠c ∧ d≠e ∧ (a=d → b≠e ∧ c≠e) ∧ (a=e → b≠d ∧ c≠d)) :
      ∃ a b c d e : ℂ, a^n=1 ∧ b^n=1 ∧ c^n=1 ∧ d^n=1 ∧ e^n=1 ∧
        a≠b ∧ a≠c ∧ b≠c ∧ a≠d ∧ a≠e ∧ d≠e ∧ z≠a ∧
        perp z a b ∧ perp z a c ∧ perp z d e := by
    obtain ⟨rfl, ha, hb, hc, hd, he, ab, ac, bc, de, ae, ad⟩ := h
    have nd : a ≠ d := by
      rintro rfl
      exact (ae rfl).2 (onlyTwo (non a ha) hb hc he bc (ae rfl).1 pb pc pd)
    have ne : a ≠ e := by
      rintro rfl
      exact (ad rfl).2 (onlyTwo (non a ha) hb hc hd bc (ad rfl).1 pb pc pd.swap)
    exact ⟨_, _, _, _, _, rootEq hn.pos.ne' a, rootEq hn0 b, rootEq hn0 c, rootEq hn0 d,
      rootEq hn0 e, rootNe ha hb ab, rootNe ha hc ac, rootNe hb hc bc,
      rootNe ha hd nd, rootNe ha he ne, rootNe hd he de, non a ha, pb, pc, pd⟩
  obtain ⟨p₁,p₂⟩ := p
  obtain ⟨q₁,q₂⟩ := q
  obtain ⟨r₁,r₂⟩ := r
  simp only [ne_eq, Prod.mk.injEq] at hpq hpr hqr
  change p₁ < p₂ at hp
  change q₁ < q₂ at hq
  change r₁ < r₂ at hr
  change p₂ < n at hpn
  change q₂ < n at hqn
  change r₂ < n at hrn
  have P := fromCircle cp
  have Q := fromCircle cq
  have R := fromCircle cr
  have cases' : p₁=q₁ ∨ p₁=q₂ ∨ p₂=q₁ ∨ p₂=q₂ ∨
      p₁=r₁ ∨ p₁=r₂ ∨ p₂=r₁ ∨ p₂=r₂ ∨
      q₁=r₁ ∨ q₁=r₂ ∨ q₂=r₁ ∨ q₂=r₂ := by
    simp [List.nodup_cons] at rep
    omega
  clear rep
  rcases cases' with h|h|h|h|h|h|h|h|h|h|h|h
  · exact build P Q R (by omega)
  · exact build P Q.swap R (by omega)
  · exact build P.swap Q R (by omega)
  · exact build P.swap Q.swap R (by omega)
  · exact build P R Q (by omega)
  · exact build P R.swap Q (by omega)
  · exact build P.swap R Q (by omega)
  · exact build P.swap R.swap Q (by omega)
  · exact build Q R P (by omega)
  · exact build Q R.swap P (by omega)
  · exact build Q.swap R P (by omega)
  · exact build Q.swap R.swap P (by omega)

end SharedH1

theorem OMA.solution : OMA.R_oeis_a358783_R1_H2_R2.H1 := @SharedH1.extractFork
