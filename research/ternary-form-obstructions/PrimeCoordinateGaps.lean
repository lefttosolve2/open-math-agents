import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic

/-!
# Prime inputs with no small third coordinate

For a positive shift s, choose a prime p ≡ 3 modulo 4 larger than s. The residue
n ≡ s + p modulo p² then forbids n − s from being a sum of two squares and is
coprime to p. The Chinese remainder theorem combines these exclusions in any
prescribed reduced arithmetic progression. Dirichlet's theorem provides prime
inputs in the combined progression.

Congruence obstructions to long blocks of sums of two squares are classical.
For quantitative bounds on gaps see I. Richards, *On the gaps between numbers
which are sums of two squares*, Adv. Math. 46 (1982), 1–2, DOI
10.1016/0001-8708(82)90051-2.
-/
namespace TernaryObstructions

private theorem local_exclusion {n s p : ℕ} (pp : p.Prime) (p3 : p%4=3)
    (h : n ≡ s+p [MOD p^2]) : ¬∃ x y : ℕ, n=x^2+y^2+s := by
  rintro ⟨x,y,rfl⟩
  have hr : x^2+y^2 ≡ p [MOD p^2] := Nat.ModEq.add_right_cancel' s (by simpa [Nat.add_comm s p] using h)
  have p2 : p < p^2 := by nlinarith [pp.two_le]
  have dvd : p ∣ x^2+y^2 := Nat.modEq_zero_iff_dvd.mp
    ((hr.of_dvd (dvd_pow_self _ (by decide : 2≠0))).trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl p)))
  have notsq : ¬ p^2 ∣ x^2+y^2 := by
    intro sq
    have impossible := hr.symm.trans (Nat.modEq_zero_iff_dvd.mpr sq)
    exact (Nat.not_dvd_of_pos_of_lt pp.pos p2) (Nat.modEq_zero_iff_dvd.mp impossible)
  have pos : x^2+y^2 ≠ 0 := by intro z; exact notsq (z ▸ dvd_zero _)
  have one : 1 ≤ (x^2+y^2).factorization p := (pp.pow_dvd_iff_le_factorization pos).mp (by simpa using dvd)
  have below : ¬ 2 ≤ (x^2+y^2).factorization p := fun high => notsq ((pp.pow_dvd_iff_le_factorization pos).mpr high)
  have even := Nat.eq_sq_add_sq_iff.mp ⟨x,y,rfl⟩ p (Nat.mem_primeFactors.mpr ⟨pp,dvd,pos⟩) p3
  rw [← Nat.factorization_def _ pp] at even
  obtain ⟨a,ha⟩ := even
  omega

/-- Every reduced residue class contains a reduced subprogression on which none of
a given finite set of positive shifts leaves a sum of two squares. -/
theorem exclude_finite_positive_shifts (S : Finset ℕ) (pos : ∀ s∈S, 0<s)
    {M r : ℕ} (hM : 0<M) (hr : r.Coprime M) :
    ∃ d a : ℕ, 0<d ∧ a.Coprime d ∧ ∀ n, n ≡ a [MOD d] →
      n ≡ r [MOD M] ∧ ∀ s∈S, ¬∃ x y : ℕ, n=x^2+y^2+s := by
  induction S using Finset.induction_on with
  | empty => exact ⟨M,r,hM,hr,fun n hn => ⟨hn,by simp⟩⟩
  | @insert s S fresh ih =>
    obtain ⟨d,a,hd,ha,old⟩ := ih (fun z hz => pos z (Finset.mem_insert_of_mem hz))
    have hs := pos s (Finset.mem_insert_self ..)
    obtain ⟨p,large,pp,p3⟩ := Nat.forall_exists_prime_gt_and_modEq (max s d)
      (by decide : 4≠0) (by decide : Nat.Coprime 3 4)
    have pd : ¬p∣d := Nat.not_dvd_of_pos_of_lt hd (lt_of_le_of_lt (le_max_right ..) large)
    have ps : ¬p∣s := Nat.not_dvd_of_pos_of_lt hs (lt_of_le_of_lt (le_max_left ..) large)
    have cp : d.Coprime (p^2) := (pp.coprime_iff_not_dvd.mpr pd).symm.pow_right 2
    obtain ⟨b,b1,b2⟩ := Nat.chineseRemainder cp a (s+p)
    have cb : b.Coprime d := b1.gcd_eq.trans ha
    have csp : (s+p).Coprime (p^2) := (Nat.coprime_add_self_left.mpr (pp.coprime_iff_not_dvd.mpr ps).symm).pow_right 2
    have cb2 : b.Coprime (p^2) := b2.gcd_eq.trans csp
    refine ⟨d*p^2,b,Nat.mul_pos hd (pow_pos pp.pos 2),Nat.coprime_mul_iff_right.mpr ⟨cb,cb2⟩,?_⟩
    intro n hn
    obtain ⟨res,forbid⟩ := old n ((hn.of_dvd (dvd_mul_right ..)).trans b1)
    refine ⟨res,?_⟩
    intro t ht
    rcases Finset.mem_insert.mp ht with rfl|ht
    · exact local_exclusion pp p3 ((hn.of_dvd (dvd_mul_left ..)).trans b2)
    · exact forbid t ht

private theorem no_two_squares_at_seven {n : ℕ} (h : n%8=7) : ¬∃ x y : ℕ, n=x^2+y^2 := by
  rintro ⟨x,y,rfl⟩
  have rem (t : ℕ) : t^2%4=t%2 := by
    rw [Nat.pow_mod,←Nat.mod_mod_of_dvd t (by decide : 2∣4)]
    have := Nat.mod_lt t (by decide : 0<4)
    interval_cases t%4 <;> decide
  have bad : (x^2+y^2)%4=3 := by omega
  rw [Nat.add_mod,rem,rem] at bad
  omega

/-- For every coordinate bound and every size bound, there is a prime n ≡ 7 mod 8
above both size thresholds such that each residual n − 125z² for 0 ≤ z ≤ B is
positive and fails the two-square criterion. -/
theorem arbitrarily_large_prime_coordinate_gaps (B N : ℕ) :
    ∃ n : ℕ, N<n ∧ 125*B^2<n ∧ n.Prime ∧ n%8=7 ∧ ∀ z≤B,
      ¬∃ x y : ℕ, n-125*z^2=x^2+y^2 := by
  let S := (Finset.Icc 1 B).image (fun z => 125*z^2)
  have pos (t : ℕ) (ht : t∈S) : 0<t := by
    obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp ht
    have hz := (Finset.mem_Icc.mp hz).1
    positivity
  obtain ⟨d,a,hd,cop,avoid⟩ := exclude_finite_positive_shifts S pos
    (by decide : 0<8) (by decide : Nat.Coprime 7 8)
  obtain ⟨n,large,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max N (125*B^2)) hd.ne' cop
  obtain ⟨mod8,forbid⟩ := avoid n cong
  have bound := lt_of_le_of_lt (le_max_right ..) large
  refine ⟨n,lt_of_le_of_lt (le_max_left ..) large,bound,prime,mod8,?_⟩
  intro z hz
  by_cases zero : z=0
  · simpa [zero] using no_two_squares_at_seven mod8
  · have mem : 125*z^2 ∈ S := Finset.mem_image.mpr ⟨z,Finset.mem_Icc.mpr ⟨by omega,hz⟩,rfl⟩
    have fits := (Nat.mul_le_mul_left 125 (Nat.pow_le_pow_left hz 2)).trans bound.le
    rintro ⟨x,y,eq⟩
    exact forbid _ mem ⟨x,y,by omega⟩

end TernaryObstructions
