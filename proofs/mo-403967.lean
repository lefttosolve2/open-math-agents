import OMAStatements.S_mo_403967
import Mathlib

/-!
# A one-dimensional Tate socle with unbounded good-reduction dimension

Apply Volkov's good-reduction criterion in the block form given in the
statement. Two Hensel lifts at 1 produce the factors of the Weil
polynomial. Taking determinants of the nth powers of the large blocks
on a stable k-plane forces n to divide k. For every possible submodule
we compute the dimension of the graph intersection by restriction to
its free coordinates and extension by zero. Only the four members of
a single flag have equal Hodge and Newton numbers.
-/

namespace OMA.P403967

lemma arch (z : ℂ) (a b : ℝ) (h : a^2 < 4*b) (hz : z^2 - a*z + b = 0) :
    ‖z‖^2 = b ∧ z.im ≠ 0 := by
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp [pow_two] at hre him
  have hi : z.im ≠ 0 := by
    intro he
    rw [he] at hre
    nlinarith [sq_nonneg (2*z.re-a)]
  have hv : 2*z.re = a := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (2*z.re-a)*z.im = 0 by linarith)).resolve_right hi
  refine ⟨?_,hi⟩
  rw [Complex.sq_norm,Complex.normSq_apply]
  rw [← hv] at hre
  linarith

lemma weil (p n : ℕ) [hp : Fact p.Prime] (hn : 3 ≤ n) (z : ℂ)
    (hz : z^2-z+p = 0 ∨ (z^n)^2-p*z^n+(p:ℂ)^n = 0) :
    ‖z‖^2 = (p:ℝ) ∧ z.im ≠ 0 := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp.out.two_le
  rcases hz with hz|hz
  · exact arch z 1 p (by linarith) (by simpa)
  · have hlt : (p:ℝ)^2 < 4*(p:ℝ)^n := by
      have hl : (p:ℝ)^2 ≤ (p:ℝ)^n := pow_le_pow_right₀ (by linarith) (by omega)
      nlinarith
    obtain ⟨hnorm,hi⟩ := arch (z^n) p ((p:ℝ)^n) hlt (by simpa using hz)
    rw [norm_pow,← pow_mul,mul_comm n, pow_mul] at hnorm
    refine ⟨(pow_left_inj₀ (by positivity) (by positivity) (by omega : n ≠ 0)).mp hnorm,?_⟩
    intro he
    have hr : z = (z.re:ℂ) := by apply Complex.ext <;> simp [he]
    apply hi
    rw [hr,← Complex.ofReal_pow]
    exact Complex.ofReal_im _

end OMA.P403967

namespace OMA.P403967
open Polynomial

variable {p : ℕ} [hp : Fact p.Prime]

lemma pair (r : ℕ) (hr : 0 < r) :
    ∃ a b : ℚ_[p], a+b = 1 ∧ a*b = (p:ℚ_[p])^r ∧
      a.valuation = 0 ∧ b.valuation = r := by
  let F : ℤ_[p][X] := X^2 - X + C ((p:ℤ_[p])^r)
  have hd : aeval (1:ℤ_[p]) (derivative F) = 1 := by
    unfold F
    rw [map_add,derivative_C]
    simp
  have hf : aeval (1:ℤ_[p]) F = (p:ℤ_[p])^r := by simp [F]
  have hs : ‖aeval (1:ℤ_[p]) F‖ < ‖aeval (1:ℤ_[p]) (derivative F)‖^2 := by
    rw [hf, hd, norm_one, one_pow, PadicInt.norm_lt_one_iff_dvd]
    exact dvd_pow_self _ hr.ne'
  obtain ⟨x,hx,hcl,_⟩ := hensels_lemma hs
  rw [hd,norm_one] at hcl
  have hu : ‖x‖ = 1 := by
    have hn : ‖x - 1‖ ≠ ‖(1:ℤ_[p])‖ := by rw [norm_one]; exact hcl.ne
    have q := PadicInt.norm_add_eq_max_of_ne hn
    rwa [sub_add_cancel,norm_one,max_eq_right hcl.le] at q
  have hunit := PadicInt.isUnit_iff.mpr hu
  have hval : x.valuation = 0 := by
    obtain ⟨y,hy⟩ := isUnit_iff_dvd_one.mp hunit
    have hy0 : y ≠ 0 := by intro he; simp [he] at hy
    have hh := PadicInt.valuation_mul hunit.ne_zero hy0
    rw [← hy,PadicInt.valuation_one] at hh
    omega
  have hprod : x*(1-x) = (p:ℤ_[p])^r := by
    simp [F] at hx
    linear_combination -hx
  have hp0 : (p:ℤ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hb : 1-x ≠ 0 := by
    intro he
    rw [he,mul_zero] at hprod
    exact pow_ne_zero r hp0 hprod.symm
  have hv := PadicInt.valuation_mul hunit.ne_zero hb
  rw [hprod,PadicInt.valuation_pow,PadicInt.valuation_p,hval,mul_one,zero_add] at hv
  refine ⟨x, ↑(1-x), ?_, ?_, ?_, ?_⟩
  · simp
  · rw [← PadicInt.coe_mul,hprod,PadicInt.coe_pow,PadicInt.coe_natCast]
  · simp [hval]
  · rw [PadicInt.valuation_coe, ← hv]

lemma noPiece {c d : ℚ_[p]} {n k : ℕ}
    (hc : c.valuation = 1) (hd : d.valuation = (n:ℤ)-1)
    (v : ℚ_[p]) (hk : k ≤ n) (he : v^n = c^k ∨ v^n = d^k) : k = 0 ∨ k = n := by
  have hdiv : n ∣ k := by
    rw [← Int.natCast_dvd_natCast]
    rcases he with he|he
    · have hi := congrArg Padic.valuation he
      rw [Padic.valuation_pow,Padic.valuation_pow,hc,mul_one] at hi
      exact ⟨_,hi.symm⟩
    · have hi := congrArg Padic.valuation he
      rw [Padic.valuation_pow,Padic.valuation_pow,hd] at hi
      refine ⟨(k:ℤ)-v.valuation,?_⟩
      linear_combination hi
  by_cases he : k = 0
  · exact Or.inl he
  · exact Or.inr (le_antisymm hk (Nat.le_of_dvd (Nat.pos_of_ne_zero he) hdiv))

end OMA.P403967

namespace OMA.P403967

lemma factors (p n : ℕ) [hp : Fact p.Prime] (hn : 3 ≤ n) :
    ∃ a b c d : ℚ_[p], a+b = 1 ∧ a*b = p ∧ c+d = p ∧ c*d = (p:ℚ_[p])^n ∧
      a.valuation = 0 ∧ b.valuation = 1 ∧ c.valuation = 1 ∧ d.valuation = (n:ℤ)-1 ∧
      ∀ (k : ℕ) (v : ℚ_[p]), k ≤ n → v^n = c^k ∨ v^n = d^k → k = 0 ∨ k = n := by
  obtain ⟨a,b,hs,hab,hav,hbv⟩ := pair (p:=p) 1 (by decide)
  obtain ⟨x,y,ht,hxy,hxv,hyv⟩ := pair (p:=p) (n-2) (by omega)
  have hp0 : (p:ℚ_[p]) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hxy0 : x*y ≠ 0 := hxy ▸ pow_ne_zero _ hp0
  have hc : ((p:ℚ_[p])*x).valuation = 1 := by
    rw [Padic.valuation_mul hp0 (left_ne_zero_of_mul hxy0), Padic.valuation_p, hxv, add_zero]
  have hd : ((p:ℚ_[p])*y).valuation = (n:ℤ)-1 := by
    rw [Padic.valuation_mul hp0 (right_ne_zero_of_mul hxy0), Padic.valuation_p, hyv]
    omega
  refine ⟨a,b,p*x,p*y,hs, by simpa using hab, ?_, ?_, hav, by simpa using hbv,
    hc, hd, fun k v => noPiece hc hd v⟩
  · rw [← mul_add,ht,mul_one]
  · calc
      _ = (p:ℚ_[p])^2 * (x*y) := by ring
      _ = (p:ℚ_[p])^n := by rw [hxy,← pow_add, show 2+(n-2)=n by omega]

end OMA.P403967

namespace OMA.P403967

open OMA.S_mo_403967

variable {n : ℕ} (K : Type) [Field K]

lemma symmetric (x y : Slot n → K) :
    (∑ i, x i * y (OMA.S_mo_403967.swap i)) =
      ∑ i, x (OMA.S_mo_403967.swap i) * y i := by
  simp only [Fintype.sum_option, OMA.S_mo_403967.swap]
  ac_rfl

def active (S : Blocks) (i : Slot n) : Bool :=
  leftSide S i && rightSide S (OMA.S_mo_403967.swap i)

lemma twice (i : Slot n) :
    OMA.S_mo_403967.swap (OMA.S_mo_403967.swap i) = i := by
  rcases i with _|(_|k) <;> rfl

lemma allowed (S : Blocks) (x : inside K n S) (i : Slot n)
    (hn : active S i ≠ true) : x.1 i = 0 := by
  by_cases h : leftSide S i = false
  · exact x.2.1 i h
  have hr : rightSide S (OMA.S_mo_403967.swap i) = false := by
    simp [active, Bool.eq_true_of_not_eq_false h] at hn
    exact hn
  simpa only [twice] using x.2.2 _ hr

lemma rank (n : ℕ) (S : Blocks) :
    Module.finrank K (inside K n S) =
      ∑ i : Slot n, if active S i then 1 else 0 := by
  let A := {i : Slot n // active S i}
  let f : inside K n S →ₗ[K] (A → K) :=
    { toFun := fun x i => x.1 i.1
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hi : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    by_cases h : active S i = true
    · exact congrFun he ⟨i,h⟩
    · rw [allowed K S x i h, allowed K S y i h]
  have hs : Function.Surjective f := by
    intro g
    let x := fun i : Slot n => if h : active S i then g ⟨i,h⟩ else 0
    have he : x ∈ inside K n S := by
      constructor
      · intro i h
        simp [x,active,h]
      · intro i h
        simp [x,active,twice,h]
    refine ⟨⟨x,he⟩,?_⟩
    funext i
    change x i.1 = g i
    simp [x,i.2]
  rw [(LinearEquiv.ofBijective f ⟨hi,hs⟩).finrank_eq, Module.finrank_pi]
  simp [A, Fintype.card_subtype]

lemma chain_check (n : ℕ) (hn : 3 ≤ n) (S : Blocks) :
    Module.finrank K (inside K n S) ≤ newton n S ∧
      (Module.finrank K (inside K n S) = newton n S ↔ chain S) := by
  rw [rank, Fintype.sum_option, Fintype.sum_option]
  rcases S with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [active, OMA.S_mo_403967.swap, leftSide, rightSide,
      newton, chain] <;> omega

end OMA.P403967

open OMA.S_mo_403967 OMA.P403967

theorem OMA.solution : type_of% @OMA.S_mo_403967.main := by
  intro p hp n hn
  refine ⟨weil p n hn, factors p n hn, ?_, symmetric ℚ_[p], chain_check ℚ_[p] n hn⟩
  simp [Slot]
  omega
