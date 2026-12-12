import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
import Mathlib

/-
# Rational irreducibility in the full-cycle branch of Sun's fourth conjecture

We prove the stronger statement for all positive degrees. The large-degree
argument is based on the mathematical proof by TheSil (mse_3218248,
proof.tex at 33580502795daaa3a29e382db60e3093c2c64bf0). The formalization
here uses our own local and trace arguments, the inertia and resultant
lemmas in the parent reduction and a column bound for the Vandermonde determinant.

For two nonconstant factors consider the product of differences of reciprocal
roots in opposite factors. At a prime p its exponent is at most n/(p-1).
It vanishes unless p divides the product of the neighbors n+1 and n+2 at
least twice. We prove this by counting the roots at each distance from
a lift of the residue class and using divisibility of inertia orbit sizes.
For the four innermost points at 2 we use the derivative directly.

The resulting upper bound contradicts the determinant lower bound and the
trace restriction once n+1 is at least 10000. Below that threshold the
trace and modular restrictions leave three pairs of leading coefficients.
All three fail the degree congruences.
-/

open private separable from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1
open private series_sparse series_coeff from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1

/- SunPowers -/
section
open NumberField
open scoped nonZeroDivisors
namespace SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hp : P.IsMaximal]
  {x y : R} {m n : ℕ}

def Exact (P : Ideal R) (x : R) (m : ℕ) : Prop := x ∈ P^m ∧ x ∉ P^(m+1)

noncomputable def ord (P : Ideal R) (x : R) : ℕ := multiplicity P (Ideal.span {x})

omit hp in
lemma Exact.eq (h : Exact P x m) : ord P x = m := by
  apply multiplicity_eq_of_dvd_of_not_dvd
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.1
  · rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact h.2

lemma exact_ord (P : Ideal R) [hP : P.IsMaximal] (hx : x ≠ 0) : Exact P x (ord P x) := by
  classical
  have h : ∃ n : ℕ, x ∉ P^n := by
    by_contra! he
    have ht : x ∈ ⨅ n : ℕ, P^n := Ideal.mem_iInf.mpr he
    rw [Ideal.iInf_pow_eq_bot_of_isDomain P hP.isPrime.ne_top,Ideal.mem_bot] at ht
    exact hx ht
  have h1 := Nat.find_spec h
  have h2 : Nat.find h ≠ 0 := fun hh => h1 (by simp [hh])
  have he : Exact P x (Nat.find h - 1) := by
    refine ⟨by_contradiction (Nat.find_min h (by omega)),?_⟩
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ Nat.find h)]
  rwa [he.eq]

omit hp in
lemma Exact.unique (h : Exact P x m) (g : Exact P x n) : m = n := h.eq.symm.trans g.eq

omit hp in
lemma Exact.emul (h : Exact P x m) : emultiplicity P (Ideal.span {x}) = ↑m := by
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact h

lemma Exact.mul (h : Exact P x m) (g : Exact P y n) (h0 : P ≠ ⊥) : Exact P (x*y) (m+n) := by
  have ht : emultiplicity P (Ideal.span {x*y}) = ↑(m+n) := by
    rw [← Ideal.span_singleton_mul_span_singleton,emultiplicity_mul (Ideal.prime_of_isPrime h0 hp.isPrime),
      h.emul,g.emul,Nat.cast_add]
  rw [emultiplicity_eq_coe, Ideal.dvd_iff_le, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem] at ht
  exact ht

omit [IsDedekindDomain R] hp in
lemma unit (hx : x ∉ P) : Exact P x 0 := ⟨by simp,by simpa using hx⟩

lemma Exact.pow (h : Exact P x m) (h0 : P ≠ ⊥) (k : ℕ) : Exact P (x^k) (k*m) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    exact unit (fun h => hp.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact ih.mul h h0

omit [IsDedekindDomain R] hp in
lemma Exact.pos (h : Exact P x m) : 0 < m ↔ x ∈ P := by
  constructor
  · exact fun he => Ideal.pow_le_self he.ne' h.1
  · intro he
    by_contra! hn
    exact h.2 (by simpa [show m = 0 by omega] using he)

omit [IsDedekindDomain R] hp in
lemma Exact.nz (h : Exact P x m) : x ≠ 0 := by
  rintro rfl
  exact h.2 (Ideal.zero_mem _)

omit [IsDedekindDomain R] hp in
lemma Exact.lower (h : Exact P x m) (hn : n ≤ m) : x ∈ P^n := Ideal.pow_le_pow_right hn h.1

omit [IsDedekindDomain R] hp in
lemma Exact.add_hi (h : Exact P x m) (hy : y ∈ P^(m+1)) : Exact P (x+y) m := by
  refine ⟨(P^m).add_mem h.1 (Ideal.pow_le_pow_right (by omega : m ≤ m+1) hy),fun he => h.2 ?_⟩
  simpa using (P^(m+1)).sub_mem he hy

lemma Exact.div (h : Exact P (x*y) n) (g : Exact P x m) (h0 : P ≠ ⊥) :
    m ≤ n ∧ Exact P y (n-m) := by
  have hy := exact_ord P (right_ne_zero_of_mul h.nz)
  rw [h.unique (g.mul hy h0),Nat.add_sub_cancel_left]
  exact ⟨Nat.le_add_right _ _,hy⟩
end SunNewton
namespace SunNewton
variable {p a M k i : ℕ}

lemma double_choose (hM : 2 ≤ M) (hk : 2 ≤ k) :
    M.choose k * (k*(k-1)) = M*(M-1)*(M-2).choose (k-2) := by
  obtain ⟨u,hu⟩ := Nat.exists_eq_add_of_le hM
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hk
  rw [hu,hv,add_comm 2 u,add_comm 2 v,Nat.add_sub_cancel,Nat.add_sub_cancel]
  rw [show v+2-1 = v+1 by omega,show u+2-1 = u+1 by omega]
  rw [← mul_assoc, ← Nat.add_one_mul_choose_eq (u+1) (v+1),mul_assoc,
    ← Nat.add_one_mul_choose_eq, mul_assoc]

lemma choose_prev (hp : p.Prime) (hd : p^i ∣ M) (hk : k < p^i) (hm : 0 < M) :
    ¬ p ∣ (M-1).choose k := by
  induction k with
  | zero => simpa using hp.not_dvd_one
  | succ k ih =>
    have hv : p ∣ M.choose (k+1) := by
      have h1 : p^i ∣ M.choose (k+1) * (k+1) := by
        have hh := Nat.add_one_mul_choose_eq (M-1) k
        rw [Nat.sub_add_cancel hm] at hh
        rw [← hh]
        exact dvd_mul_of_dvd_left hd _
      by_contra hn
      have hcop := (hp.coprime_iff_not_dvd.mpr hn).pow_left i
      exact Nat.not_dvd_of_pos_of_lt (by omega) hk (hcop.dvd_of_dvd_mul_left h1)
    have h2 := Nat.choose_succ_succ (M-1) k
    rw [Nat.succ_eq_add_one, Nat.succ_eq_add_one,Nat.sub_add_cancel hm] at h2
    rw [h2] at hv
    exact fun h => ih (by omega) ((Nat.dvd_add_left h).mp hv)

lemma choose_power (hp : p.Prime) (hd : p^i ∣ M) (hm : 0 < M) :
    (M.choose (p^i)).factorization p + i = M.factorization p := by
  have ht : 0 < p^i := pow_pos hp.pos _
  have he := Nat.add_one_mul_choose_eq (M-1) (p^i-1)
  rw [Nat.sub_add_cancel hm,Nat.sub_add_cancel ht] at he
  have h1 := choose_prev hp hd (by omega : p^i-1 < p^i) hm
  have h2 := Nat.le_of_dvd hm hd
  have h3 := congrArg (fun z : ℕ => z.factorization p) he

  rw [Nat.factorization_mul hm.ne' (Nat.choose_pos (by omega)).ne',
    Nat.factorization_mul (Nat.choose_pos h2).ne' ht.ne', Finsupp.add_apply,Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd h1, Nat.factorization_pow, Finsupp.smul_apply,
    hp.factorization_self, smul_eq_mul, mul_one,add_zero] at h3
  exact h3.symm

lemma choose_node (hp : p.Prime) (hi : 1 ≤ i) (hM : 2 ≤ M)
    (hd : p^i ∣ M ∨ p^i ∣ M-1) :
    (M.choose (p^i)).factorization p + i = (M*(M-1)).factorization p := by
  have ht := pow_dvd_pow p hi
  rw [pow_one] at ht
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hd with h|h
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub (ht.trans h) hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero]
    exact choose_power hp h (by omega)
  · have hn : ¬p ∣ M := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub hh (ht.trans h))
    have hlt := Nat.le_of_dvd (by omega : 0 < M-1) h
    have hn' : ¬p ∣ M-p^i := fun hh => hn (by
      simpa [Nat.sub_add_cancel (by omega : p^i ≤ M)] using dvd_add hh ht)
    have he := Nat.choose_mul_succ_eq (M-1) (p^i)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ M)] at he
    have hf := congrArg (fun z : ℕ => z.factorization p) he

    rw [Nat.factorization_mul (Nat.choose_pos hlt).ne' (by omega),
      Nat.factorization_mul (Nat.choose_pos (by omega)).ne' (by omega),Finsupp.add_apply,
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hn,
      Nat.factorization_eq_zero_of_not_dvd hn',add_zero,add_zero] at hf
    rw [Nat.factorization_eq_zero_of_not_dvd hn,zero_add,← hf]
    exact choose_power hp h (by omega)
end SunNewton
namespace SunNewton
variable {p a M i k : ℕ}

lemma split_pow (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    p^i ∣ M ∨ p^i ∣ M-1 := by
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply] at hi
  by_cases h : p ∣ M
  · have hn : ¬p ∣ M-1 := fun hh => hp.not_dvd_one (by
      simpa [Nat.sub_sub_self (by omega : 1 ≤ M)] using Nat.dvd_sub h hh)
    rw [Nat.factorization_eq_zero_of_not_dvd hn,add_zero] at hi
    exact Or.inl ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)
  · rw [Nat.factorization_eq_zero_of_not_dvd h,zero_add] at hi
    exact Or.inr ((hp.pow_dvd_iff_le_factorization (by omega)).mpr hi)

lemma split_bound (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : p^i ≤ M := by
  rcases split_pow hp hM hi with h|h
  · exact Nat.le_of_dvd (by omega) h
  · exact (Nat.le_of_dvd (by omega) h).trans (by omega)

lemma choose_lower (_hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    (M*(M-1)).factorization p ≤ (M.choose k).factorization p + (k*(k-1)).factorization p := by
  have hv := congrArg (fun z : ℕ => z.factorization p) (double_choose (by omega : 2 ≤ M) hk)
  rw [Nat.factorization_mul (Nat.choose_pos hk').ne' (Nat.mul_pos (by omega) (by omega)).ne',
    Nat.factorization_mul (Nat.mul_pos (by omega) (by omega)).ne' (Nat.choose_pos (by omega)).ne',
    Finsupp.add_apply,Finsupp.add_apply] at hv
  omega

def node (p i : ℕ) := if i = 0 then 2 else p^i

lemma node_pos (hp : 2 < p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_le (hp : p.Prime) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) : node p i ≤ M := by
  unfold node
  split
  · exact hM
  · exact split_bound hp hM hi

lemma node_eq (hp : p.Prime) (hp2 : 2 < p) (hM : 2 ≤ M)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  by_cases h : i = 0
  · subst i
    have he := double_choose hM (show 2 ≤ 2 from le_rfl)
    have he' : M.choose 2 * 2 = M*(M-1) := by simpa using he
    have hv := congrArg (fun z : ℕ => z.factorization p) he'
    rw [Nat.factorization_mul (Nat.choose_pos hM).ne' (by decide),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (Nat.not_dvd_of_pos_of_lt (by decide) hp2)] at hv
    exact hv
  rw [node,if_neg h]
  exact choose_node hp (by omega) hM (split_pow hp hM hi)

lemma dominates (hp : p.Prime) (hk : 2 ≤ k) (hk' : k ≤ M) :
    ∃ i ≤ (M*(M-1)).factorization p, node p i ≤ k ∧
      (M*(M-1)).factorization p - i ≤ (M.choose k).factorization p := by
  have := choose_lower hp hk hk'
  let i := (M*(M-1)).factorization p - (M.choose k).factorization p
  refine ⟨i, Nat.sub_le _ _,?_,by unfold i; omega⟩
  unfold node
  split
  · exact hk
  · exact split_bound hp hk (by unfold i; omega)
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

omit [NumberField L] hp in
lemma under_nat (P : Ideal (𝓞 L)) [P.LiesOver (Ideal.span {(p : ℤ)})] {n : ℕ} :
    (n : 𝓞 L) ∈ P ↔ p ∣ n := by
  have h := Ideal.mem_of_liesOver P (Ideal.span {(p : ℤ)}) (n : ℤ)
  rw [Ideal.mem_span_singleton, map_natCast] at h
  exact h.symm.trans (by exact_mod_cast Iff.rfl)

lemma ram_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    Exact P (p : 𝓞 L) (P.ramificationIdx ℤ) := by
  have he := exact_ord P (show (p : 𝓞 L) ≠ 0 by exact_mod_cast hp.out.ne_zero)
  let J := Ideal.span {(p : ℤ)}
  have hJ : J ≠ ⊥ := by simpa [J] using hp.out.ne_zero
  have hmap : J.map (algebraMap ℤ (𝓞 L)) = Ideal.span {(p : 𝓞 L)} := by
    rw [Ideal.map_span,Set.image_singleton,map_natCast]
  rw [← Ideal.ramificationIdx'_eq_ramificationIdx J P hJ]
  rwa [Ideal.ramificationIdx'_spec (n := ord P p)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.1)
    (by rw [hmap,Ideal.span_singleton_le_iff_mem];exact he.2)]

lemma over_ne (p : ℕ) [h : Fact p.Prime] (P : Ideal (𝓞 L))
    [P.LiesOver (Ideal.span {(p : ℤ)})] : P ≠ ⊥ := by
  have hh := (under_nat (p := p) P).mpr (dvd_refl p)
  intro he
  rw [he,Ideal.mem_bot] at hh
  exact h.out.ne_zero (by exact_mod_cast hh)

lemma nat_exact (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})]
    {n : ℕ} (hn : n ≠ 0) :
    Exact P (n : 𝓞 L) (n.factorization p * P.ramificationIdx ℤ) := by
  let m := n / p^(n.factorization p)
  have hm : ¬p ∣ m := Nat.not_dvd_ordCompl hp.out hn
  have he : p^(n.factorization p) * m = n := Nat.mul_div_cancel' (Nat.ordProj_dvd n p)
  have h := ((ram_exact (p := p) P).pow (over_ne p P) (n.factorization p)).mul
    (unit (mt (under_nat (p := p) P).mp hm)) (over_ne p P)
  rwa [← Nat.cast_pow,← Nat.cast_mul,he,add_zero] at h

omit hP in
lemma exact_smul (σ : P.inertia Gal(L/ℚ)) {x : 𝓞 L} {m : ℕ} (hx : Exact P x m) :
    Exact P (σ.val • x) m := by
  refine ⟨SunLift.preserves σ _ hx.1,fun h => hx.2 ?_⟩
  simpa using SunLift.preserves σ⁻¹ _ h
end SunNewton
namespace SunNewton
variable {p a e d i j w : ℕ}

def width (p i : ℕ) := if i = 0 then p-2 else p^i*(p-1)

def weight (p a e d i : ℕ) := (a-i)*e + node p i*d

def Low (p a e d i : ℕ) := i ≤ a ∧ ∀ j ≤ a, weight p a e d i ≤ weight p a e d j

lemma node_step (hp : 2 < p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 < p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 < p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma low_exists (p a e d : ℕ) : ∃ i, Low p a e d i := by
  obtain ⟨i,hi,h⟩ := Finset.exists_min_image (Finset.range (a+1)) (weight p a e d)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  exact ⟨i,Nat.le_of_lt_succ (Finset.mem_range.mp hi),
    fun j hj => h j (Finset.mem_range.mpr (by omega))⟩

lemma two_slopes (hp : 2 < p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩
end SunNewton
namespace SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

lemma term_exact (hx : x ∉ P) (ht : Exact P t d) (hk : k ≤ M) :
    Exact P (t^k*x^(M-k)*(M.choose k : 𝓞 L))
      ((M.choose k).factorization p * P.ramificationIdx ℤ + k*d) := by
  have h0 := over_ne p P
  have h := ((ht.pow h0 k).mul ((unit hx).pow h0 (M-k)) h0).mul
    (nat_exact (p := p) P (Nat.choose_pos hk).ne') h0
  rwa [mul_zero,add_zero,add_comm] at h

lemma taylor {R : Type} [CommRing R] (x t : R) {M : ℕ} (hM : 2 ≤ M) :
    (∑ k ∈ Icc 2 M, t^k*x^(M-k)*(M.choose k : R)) =
      (x+t)^M - x^M - M*x^(M-1)*t := by
  let f := fun k => t^k*x^(M-k)*(M.choose k : R)
  have h : range (M+1) = insert 0 (insert 1 (Icc 2 M)) := by
    ext k
    simp only [mem_range,mem_insert,mem_Icc]
    omega
  rw [add_comm x t,add_pow,h,sum_insert (by simp),sum_insert (by simp)]
  simp only [pow_zero,pow_one,one_mul, Nat.sub_zero,Nat.choose_zero_right,Nat.choose_one_right,
    Nat.cast_one,mul_one]
  ring

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 < p) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have heq := node_eq hp.out hp2 hM hi'
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))
end SunNewton
namespace SunNewton
open Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] {e u : ℕ}

lemma scaled_cost [DecidableEq A] (w : A → ℕ) (s : Finset A) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e =
      ∑ i : A, if i ∈ s then u*w i else e := by
  rw [← sum_add_sum_compl s, mul_sum]
  congr 1
  · exact sum_congr rfl fun i hi => (if_pos hi).symm
  · rw [← card_compl,← smul_eq_mul,← sum_const]
    exact sum_congr rfl fun i hi => (if_neg (mem_compl.mp hi)).symm

lemma cost_bound (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_le_sum
  intro i _
  split_ifs with h h' h''
  · exact le_rfl
  · exact ((hs i).mp h).le
  · exact le_of_not_gt (mt (hs i).mpr h)
  · exact le_rfl

lemma cost_strict (w : A → ℕ) (s t : Finset A)
    (hs : ∀ i, i ∈ s ↔ u*w i < e) (ht : ¬ s ⊆ t) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e <
    u*(∑ i ∈ t, w i) + (Fintype.card A - t.card)*e := by
  classical
  rw [scaled_cost,scaled_cost]
  apply sum_lt_sum
  · intro i _
    split_ifs with h h' h''
    · exact le_rfl
    · exact ((hs i).mp h).le
    · exact le_of_not_gt (mt (hs i).mpr h)
    · exact le_rfl
  · obtain ⟨i,h,h'⟩ := not_subset.mp ht
    exact ⟨i, mem_univ i, by rw [if_pos h,if_neg h']; exact (hs i).mp h⟩

omit [Fintype A] in
lemma exact_prod (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) : Exact P (∏ i ∈ s, x i) (∑ i ∈ s, w i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (hw i).mul ih h0

lemma threshold_exact (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) :
    Exact P ((∏ i, (X + C (x i))).coeff (Fintype.card A - s.card)) (∑ i ∈ s, w i) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rw [card_univ];omega),card_univ,
    Nat.sub_sub_self (card_le_univ s)]
  have hmem : s ∈ univ.powersetCard s.card := mem_powersetCard.mpr ⟨subset_univ _,rfl⟩
  rw [← add_sum_erase _ _ hmem]
  apply (exact_prod h0 x w hw s).add_hi
  apply Ideal.sum_mem
  intro t ht
  obtain ⟨hne,ht'⟩ := mem_erase.mp ht
  have he := (mem_powersetCard.mp ht').2
  have hlt := cost_strict w s t hs (fun h => hne (eq_of_subset_of_card_le h he.le).symm)
  rw [he] at hlt
  apply (exact_prod h0 x w hw t).lower
  by_contra! hn
  have := Nat.mul_le_mul_left u (show (∑ i ∈ t, w i) ≤ ∑ i ∈ s, w i by omega)
  omega

lemma threshold_bound (h0 : P ≠ ⊥) (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact P (x i) (w i))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ u*w i < e) {k v : ℕ} (hk : k ≤ Fintype.card A)
    (hv : Exact P ((∏ i, (X + C (x i))).coeff k) v) :
    u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e ≤ u*v + k*e ∧
    (Fintype.card A - s.card < k → u*(∑ i ∈ s, w i) + (Fintype.card A - s.card)*e < u*v + k*e) := by
  classical
  rw [Finset.prod_X_add_C_coeff _ _ (by rwa [card_univ]),card_univ] at hv
  obtain ⟨t,ht,hle⟩ : ∃ t ∈ univ.powersetCard (Fintype.card A - k), (∑ i ∈ t, w i) ≤ v := by
    by_contra! hn
    exact hv.2 (Ideal.sum_mem _ fun t ht => (exact_prod h0 x w hw t).lower (hn t ht))
  have he := (mem_powersetCard.mp ht).2
  have he' : Fintype.card A - t.card = k := by omega
  have hm := Nat.mul_le_mul_left u hle
  constructor
  · have h := cost_bound w s t hs
    rw [he'] at h
    exact h.trans (Nat.add_le_add_right hm _)
  · intro hlt
    have h := cost_strict w s t hs (fun h => by have := card_le_card h; omega)
    rw [he'] at h
    exact h.trans_le (Nat.add_le_add_right hm _)
end SunNewton
namespace SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 < p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 < p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 < p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 < p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp hp2 (by omega : 2 ≤ M) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunNewton
namespace SunNewton
open Finset Polynomial NumberField
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}

lemma binomial_coeff (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (k : ℕ) :
    (∏ i, (X + C (1-x i))).coeff k = ((n+2).choose (k+2) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + 1)) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,add_sub_cancel_right,pow_comp,
    add_comp] at h
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [← coeff_mul_X_pow _ 2 k,h,coeff_add,coeff_X_add_one_pow]
  rw [coeff_sub,coeff_C,if_neg (by omega),coeff_C_mul,coeff_add,coeff_X,coeff_one]
  simp

lemma count_at_vertex {b e u : ℕ} (he : 0 < e)
    (f : ℕ → ℕ) (hb : 2 ≤ b) (_hb' : b ≤ n+2)
    (h : ∀ k, 2 ≤ k → k ≤ n+2 → f b*u+b ≤ f k*u+k ∧ (b < k → f b*u+b < f k*u+k))
    {r : ℕ} (hr : r ≤ n)
    (hw : u*(f (r+2)*e) + r*e ≤ u*(f b*e) + (b-2)*e)
    (ht : r < b-2 → u*(f (r+2)*e) + r*e < u*(f b*e) + (b-2)*e) :
    r+2 = b := by
  obtain ⟨hle,hlt⟩ := h (r+2) (by omega) (by omega)
  have eq : u*(f b*e) + (b-2)*e + 2*e = (f b*u+b)*e := by
    rw [add_assoc,← add_mul,Nat.sub_add_cancel hb]; ring
  have eq' : u*(f (r+2)*e) + r*e + 2*e = (f (r+2)*u+(r+2))*e := by ring
  rcases lt_trichotomy (r+2) b with h'|h'|h'
  · have := Nat.mul_le_mul_right e hle
    have := ht (by omega)
    omega
  · exact h'
  · have := Nat.mul_lt_mul_of_pos_right (hlt h') he
    omega
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunNewton
namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {k : ℕ}

lemma fraction (hx : Exact P x k) (hy : Exact P y k) (h0 : P ≠ ⊥) :
    ∃ a b : R, a ∉ P ∧ b ∉ P ∧ x*a = y*b := by
  obtain ⟨J,hJ⟩ : P^k ∣ Ideal.span {y} := by
    rw [Ideal.dvd_iff_le,Ideal.span_singleton_le_iff_mem]
    exact hy.1
  have hnp : ¬ J ≤ P := by
    intro h
    apply hy.2
    rw [← Ideal.span_singleton_le_iff_mem,hJ,pow_succ]
    exact Ideal.mul_mono le_rfl h
  obtain ⟨a,ha,hap⟩ := SetLike.not_le_iff_exists.mp hnp
  have hh := Ideal.mul_mem_mul hx.1 ha
  rw [← hJ,Ideal.mem_span_singleton] at hh
  obtain ⟨b,hb⟩ := hh
  refine ⟨a,b,hap,fun h => ?_,hb⟩
  have hh := Ideal.mul_mem_mul hy.1 h
  rw [← pow_succ,← hb] at hh
  exact (hx.mul (unit hap) h0).2 hh
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma order_fixed (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    let M := IntermediateField.fixedField (Q.inertia Gal(L/ℚ))
    ∀ (z : 𝓞 M) (d : ℕ), Exact Q (algebraMap (𝓞 M) (𝓞 L) z) d →
      Q.ramificationIdx ℤ ∣ d := by
  intro M z d hz
  let J := Q.under (𝓞 M)
  let : J.IsMaximal := Ideal.IsMaximal.under _ Q
  have hpQ := (under_nat (p := p) Q).mpr (dvd_refl p)
  have h1 : (p : 𝓞 M) ∈ J := (Ideal.mem_under _ _).mpr (by simpa using hpQ)
  have h0 : J ≠ ⊥ := by
    intro h
    rw [h,Ideal.mem_bot] at h1
    exact hp.out.ne_zero (by exact_mod_cast h1)
  have ht : Exact J (p : 𝓞 M) 1 := ⟨by simpa using h1,SunTame.unramified (p := p) Q⟩
  have hz0 : z ≠ 0 := fun h => hz.nz (by rw [h,map_zero])
  let m := ord J z
  have hm := ht.pow h0 m
  rw [mul_one] at hm
  obtain ⟨a,b,ha,hb,he⟩ := fraction (exact_ord J hz0) hm h0
  let f := algebraMap (𝓞 M) (𝓞 L)
  have ha' : f a ∉ Q := mt (Ideal.mem_under _ _).mpr ha
  have hb' : f b ∉ Q := mt (Ideal.mem_under _ _).mpr hb
  have he' := congrArg f he
  rw [map_mul,map_mul,map_pow,map_natCast] at he'
  have h := hz.mul (unit ha') (over_ne p Q)
  rw [show algebraMap (𝓞 M) (𝓞 L) z * f a = _ from he'] at h
  have ht' := ((ram_exact (p := p) Q).pow (over_ne p Q) m).mul (unit hb') (over_ne p Q)
  exact ⟨m, (h.unique ht').trans (mul_comm _ _)⟩

lemma orbit_order {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    (p : ℕ) [hp : Fact p.Prime] (Q : Ideal (𝓞 L)) [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] (x : A → 𝓞 L)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (i : A) {d : ℕ} (hd : Exact Q (x i) d) :
    Q.ramificationIdx ℤ ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard * d := by
  classical
  let I := Q.inertia Gal(L/ℚ)
  let s := (orbit I i).toFinset
  have hi (σ : Gal(L/ℚ)) (hσ : σ ∈ I) (j : A) : σ • j ∈ s ↔ j ∈ s := by
    let u : I := ⟨σ,hσ⟩
    change u • j ∈ (orbit I i).toFinset ↔ j ∈ (orbit I i).toFinset
    simp only [Set.mem_toFinset,← orbit_eq_iff,orbit_smul]
  obtain ⟨z,hz⟩ := SunBlocks.fixed_product Q x he s hi
  apply order_fixed p Q z
  rw [hz,Set.ncard_eq_toFinset_card',← smul_eq_mul,← sum_const]
  have ht : ∀ j ∈ s, Exact Q (x j) d := by
    intro j hj
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hj
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact exact_smul σ hd
  change Exact Q (∏ j ∈ s, x j) (∑ _j ∈ s, d)
  suffices h : ∀ t ⊆ s, Exact Q (∏ j ∈ t, x j) (∑ _j ∈ t, d) from h _ (subset_refl _)
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro _
    rw [prod_empty,sum_empty]
    exact unit (fun he => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr he))
  | @insert j t hj ih =>
    intro h
    rw [prod_insert hj,sum_insert hj]
    exact (ht j (h (mem_insert_self _ _))).mul (ih (fun _ hu => h (mem_insert_of_mem hu))) (over_ne p Q)
end SunNewton
namespace SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 < p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]

lemma level_orbit (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order hp2 ha rfl (hr i) (hw i) h
  let S := univ.filter fun i => width p j*w i = e
  have hcard : S.card = width p j := by
    refine level_count hp2 hpos w hv ?_ hj
    intro r h
    let t := univ.filter fun i => e ≤ width p r*w i
    have hh := count_layers (P := P) hp2 ha hc x hx hu hr h tᶜ (by
      intro i; simp [t,w,e])
    rw [card_compl,← hc,Nat.sub_sub_self (card_le_univ t)] at hh
    exact hh
  have hw' : 0 < width p j := by
    unfold width
    split
    · omega
    · exact Nat.mul_pos (pow_pos (by omega) _) (by omega)
  obtain ⟨i,hi⟩ := card_pos.mp (hcard.symm ▸ hw' : 0 < S.card)
  have hei := (mem_filter.mp hi).2
  let I := P.inertia Gal(L/ℚ)
  let T := (orbit I i).toFinset
  have he' (σ : Gal(L/ℚ)) (k : A) : 1-x (σ • k) = σ • (1-x k) := by rw [he,smul_sub,smul_one]
  have hd : e ∣ (orbit I i).ncard * w i := orbit_order p P (fun i => 1-x i) he' i (hw i)
  have hwi : 0 < w i := Nat.pos_of_ne_zero (fun h => by simp [h] at hei;omega)
  have hs : T ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have ht : w (σ • i) = w i := by
      apply (hw _).unique
      rw [show 1-x (σ • i) = σ.val • (1-x i) from he' _ _]
      exact exact_smul σ (hw i)
    exact mem_filter.mpr ⟨mem_univ _,by rw [ht];exact hei⟩
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hwi) hd
  have hec : T.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have hle : S.card ≤ T.card := by
    rw [hec,hcard]
    exact Nat.le_of_mul_le_mul_right (hei.le.trans hl) hwi
  have ht := eq_of_subset_of_card_le hs hle
  refine ⟨i,hec.symm.trans ((congrArg Finset.card ht).trans hcard),fun k => ?_⟩
  change k ∈ orbit I i ↔ width p j*w k = e
  rw [← Set.mem_toFinset,show (orbit I i).toFinset = S from ht]
  simp [S]
end SunNewton
namespace SunNewton
open Finset NumberField
variable {R : Type} [CommRing R] {p : ℕ}

lemma expansion_p (hp : p.Prime) (t : R) :
    ∃ c : R, (t+1)^p - 1 = t^p + p*t*(1+t*c) := by
  let b (k : ℕ) := p.choose (k+2) / p
  have hb (k : ℕ) (hk : k < p-2) : p * b k = p.choose (k+2) :=
    Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) (by omega))
  let c := ∑ k ∈ range (p-2), t^k * (b k : R)
  have ht : (p : R)*(t^2*c) = ∑ k ∈ range (p-2), t^(k+2) * (p.choose (k+2) : R) := by
    unfold c
    rw [mul_sum,mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [← hb k (mem_range.mp hk),Nat.cast_mul,pow_add];ring
  refine ⟨c,?_⟩
  have hp2 := hp.two_le
  rw [add_pow,sum_range_succ,show p = p-2+1+1 by omega] 
  rw [sum_range_succ',sum_range_succ',show p-2+1+1=p by omega]
  simp only [one_pow, mul_one, Nat.choose_self, Nat.choose_zero_right,Nat.cast_one,
    pow_zero,zero_add,pow_one,Nat.choose_one_right,← ht]
  ring
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L} {d d' e : ℕ}

lemma raise_step (he : Q.ramificationIdx ℤ = e)
    (hx : Exact Q (x-1) d) (ht : 0 < d) (hy : Exact Q (x^p-1) d') :
    (p*d < d+e ∧ d' = p*d) ∨ (p*d = d+e ∧ d+e ≤ d') ∨ (d+e < p*d ∧ d' = d+e) := by
  obtain ⟨c,hc⟩ := expansion_p hp.out (x-1)
  rw [sub_add_cancel] at hc
  have hu : 1+(x-1)*c ∉ Q := by
    intro h
    have hh := Q.sub_mem h (Ideal.mul_mem_right c Q (hx.pos.mp ht))
    rw [add_sub_cancel_right] at hh
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hh)
  have h0 := over_ne p Q
  have h1 := hx.pow h0 p
  have h2 := ((ram_exact (p := p) Q).mul hx h0).mul (unit hu) h0
  rw [add_zero,he,add_comm e d] at h2
  rw [hc] at hy
  rcases lt_trichotomy (p*d) (d+e) with h|h|h
  · exact Or.inl ⟨h,hy.unique (h1.add_hi (h2.lower h))⟩
  · refine Or.inr (Or.inl ⟨h,?_⟩)
    by_contra! hl
    exact hy.2 (Ideal.add_mem _ (h1.lower (by omega)) (h2.lower hl))
  · rw [add_comm] at hy
    exact Or.inr (Or.inr ⟨h,hy.unique (h2.add_hi (h1.lower h))⟩)
end SunNewton
namespace SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x : 𝓞 L} {a d e k : ℕ}

lemma power_order (he : Q.ramificationIdx ℤ = e) (he' : 0 < e)
    (hx : Exact Q (x-1) d) (ht : 0 < d)
    (hy : Exact Q (x^(p^a)-1) ((a+k)*e)) :
    d = k*e ∨ (0 < k ∧ (p-1)*d = e) ∨ ∃ m, p ∣ m ∧ m*d = e := by
  induction a generalizing k x d with
  | zero =>
    rw [pow_zero,pow_one,zero_add] at hy
    exact Or.inl (hx.unique hy)
  | succ a ih =>
    rw [pow_succ' p,pow_mul,show a+1+k = a+(k+1) by omega] at hy
    have h0 : x^p - 1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
    have hw := exact_ord Q h0
    let b := ord Q (x^p-1)
    have hs := raise_step he hx ht hw
    have hb : 0 < b := by
      change 0 < ord Q (x^p-1)
      have := Nat.mul_pos hp.out.pos ht
      rcases hs with h|h|h <;> omega
    have hlarge (h : (p-1)*d ≤ e) : d ≤ e :=
      (Nat.le_mul_of_pos_left d (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    have ht' : (p-1)*d + d = p*d := by rw [← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel hp.out.pos]
    have hm (h : (p-1)*b ≤ e) : b ≤ e :=
      (Nat.le_mul_of_pos_left b (by have := hp.out.two_le;omega : 0 < p-1)).trans h
    rcases ih hw hb hy with hj|hj|⟨m,hpm,hm'⟩
    · rw [Nat.succ_mul] at hj
      rcases hs with ⟨hs,hts⟩|⟨hs,hts⟩|⟨hs,hts⟩
      · have := hlarge (by omega)
        have hh : k = 0 := by
          by_contra hn
          have := Nat.le_mul_of_pos_left e (Nat.pos_of_ne_zero hn)
          omega
        rw [hh,zero_mul] at hj
        exact Or.inr (Or.inr ⟨p,dvd_refl _,by omega⟩)
      · refine Or.inr (Or.inl ⟨?_,by omega⟩)
        by_contra! hn
        rw [Nat.eq_zero_of_le_zero hn,zero_mul] at hj
        omega
      · exact Or.inl (by omega)
    · have hle := hm hj.2.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨(p-1)*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hj.2⟩)
    · have hmpos : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm';omega)
      have hle := (Nat.le_mul_of_pos_left b hmpos).trans hm'.le
      change ord Q (x^p-1) ≤ e at hle
      have h' : ord Q (x^p-1) = p*d := by rcases hs with h|h|h <;> omega
      exact Or.inr (Or.inr ⟨m*p,dvd_mul_left _ _,by rw [mul_assoc,← h'];exact hm'⟩)
end SunNewton
namespace SunNewton
open NumberField MulAction
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {p n M : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [IsGalois ℚ L] in
lemma away_order {z : 𝓞 L} (hM : 0 < M) (hpM : p ∣ M)
    (hv : Exact Q (z^M-1) (M.factorization p * Q.ramificationIdx ℤ)) :
    ∃ m d l : ℕ, Exact Q (z^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
  let a := M.factorization p
  let m := M / p^a
  have hme : m*p^a = M := Nat.div_mul_cancel (Nat.ordProj_dvd M p)
  have ha : 0 < a := (hp.out.dvd_iff_one_le_factorization hM.ne').mp hpM
  have he := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hy : Exact Q ((z^m)^(p^a)-1) ((a+0)*Q.ramificationIdx ℤ) := by rw [← pow_mul,hme];exact hv
  have hz : z^m-1 ≠ 0 := fun h => hy.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self])
  have ht := exact_ord Q hz
  have hd : 0 < ord Q (z^m-1) := by
    apply ht.pos.mpr
    let : Fact p.Prime := hp
    let r := Ideal.Quotient.mk Q
    let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field Q
    have hpf : (p : 𝓞 L ⧸ Q) = 0 := by
      rw [← map_natCast r]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl p))
    let : CharP (𝓞 L ⧸ Q) p := (CharP.charP_iff_prime_eq_zero hp.out).mpr hpf
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,← map_pow,← map_one r,← map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (hy.pos.mp (by rw [add_zero];exact Nat.mul_pos ha he))
  rcases power_order rfl he ht hd hy with h|h|⟨l,hp',hl⟩
  · rw [zero_mul] at h
    omega
  · omega
  exact ⟨m,_,l,ht,hd,hp',hl⟩

lemma away (hN : p ∣ n+1 ∨ p ∣ n+2)
    (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i : A) (hx : x i ∉ Q) (hu : 1-x i ∉ Q) :
    p ∣ (orbit (Q.inertia Gal(L/ℚ)) i).ncard := by
  have hx1 : x i-1 ∉ Q := fun h => hu (by simpa using Q.neg_mem h)
  have hex : ∃ m d l : ℕ, Exact Q (x i^m-1) d ∧ 0 < d ∧ p ∣ l ∧ l*d = Q.ramificationIdx ℤ := by
    rcases hN with hN|hN
    · apply away_order (by omega : 0 < n+1) hN
      have ht := (nat_exact (p := p) Q (show n+1 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
      have heq : ((n+1 : ℕ) : 𝓞 L)*(x i-1) = x i*(x i^(n+1)-1) := by
        rw [mul_sub (x i),← pow_succ',hr];ring
      rw [heq,add_zero] at ht
      exact (ht.div (unit hx) (over_ne p Q)).2
    · apply away_order (by omega : 0 < n+2) hN
      rw [show x i^(n+2)-1 = ((n+2 : ℕ) : 𝓞 L)*(x i-1) by rw [hr];push_cast;ring]
      exact (nat_exact (p := p) Q (show n+2 ≠ 0 by omega)).mul (unit hx1) (over_ne p Q)
  obtain ⟨m,d,l,hd,hpos,hp',hl⟩ := hex
  have hh := orbit_order p Q (fun j => x j^m - 1) (by
    intro σ j;rw [he,smul_sub,smul_pow',smul_one]) i hd
  rw [← hl] at hh
  exact hp'.trans (Nat.dvd_of_mul_dvd_mul_right hpos hh)
end SunNewton
namespace SunDeep
open SunPartitions MulAction Equiv
open scoped Pointwise Classical
variable {G A : Type} [Group G] [Fintype A] [MulAction G A]

lemma count {p : ℕ} (s : Set A)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hc : ∀ i ∈ s, p ∣ (orbit G i).ncard) : p ∣ s.ncard := by
  classical
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub]
    apply dvd_add _ (hc a ha)
    apply ih _ (Set.ncard_lt_ncard hlt) _ (fun i hi => hc i hi.1)
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff, orbit_smul,orbit_eq_iff]
    rw [Set.mem_sdiff,Set.mem_sdiff,hinv,h]
end SunDeep
namespace SunBinary
open SunNewton
variable {p a M i k : ℕ}

lemma node_pos (hp : 2 ≤ p) (i : ℕ) : 2 ≤ node p i := by
  unfold node
  split
  · exact le_rfl
  · exact (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)

lemma node_eq (hp : p.Prime) (hM : 2 ≤ M) (hi0 : 0 < i)
    (hi : i ≤ (M*(M-1)).factorization p) :
    (M.choose (node p i)).factorization p + i = (M*(M-1)).factorization p := by
  rw [node,if_neg hi0.ne']
  exact choose_node hp hi0 hM (split_pow hp hM hi)
end SunBinary
namespace SunBinary
open SunNewton
variable {p a e d i j w : ℕ}

lemma node_step (hp : 2 ≤ p) (i : ℕ) : node p (i+1) = node p i + width p i := by
  simp only [node,width,Nat.succ_ne_zero,if_false,pow_succ]
  split
  · subst i
    simp only [pow_zero,one_mul]
    omega
  · rw [Nat.mul_sub,mul_one,Nat.add_sub_of_le (Nat.le_mul_of_pos_right _ (by omega))]

lemma width_mono (hp : 2 ≤ p) (h : i ≤ j) : width p i ≤ width p j := by
  unfold width
  split
  · split
    · exact le_rfl
    · exact (show p-2 ≤ p-1 by omega).trans (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · rw [if_neg (by omega : j ≠ 0)]
    exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma weight_step (hp : 2 ≤ p) (hi : i < a) :
    weight p a e d (i+1) + e = weight p a e d i + width p i*d := by
  unfold weight
  rw [node_step hp,add_mul,show a-i = a-(i+1)+1 by omega, add_mul,one_mul]
  omega

lemma two_low (hp : 2 ≤ p) (hi : Low p a e d i) (hj : Low p a e d j) (hij : i < j) :
    width p i*d = e := by
  have h₁ := hi.2 (i+1) (by have := hj.1; omega)
  have h₂ := hj.2 (j-1) (by have := hj.1; omega)
  have h₃ := weight_step (e := e) (d := d) hp (show i < a by have := hj.1; omega)
  have h₄ := weight_step (e := e) (d := d) hp (show j-1 < a by have := hj.1; omega)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ j)] at h₄
  have h₅ := Nat.mul_le_mul_right d (width_mono hp (by omega : i ≤ j-1))
  omega

lemma two_slopes (hp : 2 ≤ p) (hi : Low p a e d i) (hj : Low p a e d j) (h : i ≠ j) :
    ∃ t < a, width p t*d = e := by
  rcases lt_or_gt_of_ne h with h|h
  · exact ⟨i,lt_of_lt_of_le h hj.1,two_low hp hi hj h⟩
  · exact ⟨j,lt_of_lt_of_le h hi.1,two_low hp hj hi h⟩
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x t : 𝓞 L} {M a d e i k : ℕ}

lemma term_le (_hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hd : 0 < d) (hi : Low p a e d i) (hk : 2 ≤ k) (hk' : k ≤ M) :
    weight p a e d i ≤ (M.choose k).factorization p * e + k*d ∧
    ((M.choose k).factorization p * e + k*d = weight p a e d i →
      ∃ j, Low p a e d j ∧ k = node p j) := by
  obtain ⟨j,hj,hjk,hv⟩ := dominates hp.out hk hk'
  rw [ha] at hj hv
  have hle := hi.2 j hj
  have hm := Nat.mul_le_mul_right e hv
  have hm' := Nat.mul_le_mul_right d hjk
  have ht : weight p a e d j ≤ (M.choose k).factorization p * e + k*d :=
    Nat.add_le_add hm hm'
  refine ⟨hle.trans ht,fun he => ⟨j,⟨hj,fun r hr => ht.trans (he.symm ▸ hi.2 r hr)⟩,?_⟩⟩
  apply le_antisymm _ hjk
  by_contra! hn
  have hlt := Nat.mul_lt_mul_of_pos_right hn hd
  unfold weight at *
  omega

set_option maxHeartbeats 600000 in
lemma minimum_terms (hp2 : 2 ≤ p) (ha0 : 0 < a) (he0 : 0 < e) (hM : 2 ≤ M) (hx : x ∉ P)
    (ha : (M*(M-1)).factorization p = a) (he : P.ramificationIdx ℤ = e)
    (ht : Exact P t d) (hd : 0 < d) (hi : Low p a e d i) :
    let S := (x+t)^M - x^M - M*x^(M-1)*t
    S ∈ P^(weight p a e d i) ∧
      (Exact P S (weight p a e d i) ∨ ∃ r < a, width p r*d = e) := by
  intro S
  let f := fun k => t^k*x^(M-k)*(M.choose k : 𝓞 L)
  have hf (k : ℕ) (hk : k ∈ Icc 2 M) : Exact P (f k) ((M.choose k).factorization p * e + k*d) :=
    he ▸ term_exact (p := p) hx ht (mem_Icc.mp hk).2
  have hS : S = ∑ k ∈ Icc 2 M, f k := (taylor x t hM).symm
  rw [hS]
  refine ⟨Ideal.sum_mem _ fun k hk => (hf k hk).lower
    (term_le hp2 ha hd hi (mem_Icc.mp hk).1 (mem_Icc.mp hk).2).1,?_⟩
  by_cases hc : ∃ r < a, width p r*d = e
  · exact Or.inr hc
  left
  have hi' : i ≤ (M*(M-1)).factorization p := ha.symm ▸ hi.1
  have hmem := mem_Icc.mpr ⟨node_pos hp2 i,node_le hp.out hM hi'⟩
  have hi0 : 0 < i ∨ 2 < p := by
    by_contra! h
    have hi0 := Nat.eq_zero_of_le_zero h.1
    have hp' : p = 2 := by omega
    have hh := hi.2 1 ha0
    rw [hi0,hp'] at hh
    simp only [weight,node, ↓reduceIte, one_ne_zero, pow_one, Nat.sub_zero] at hh
    rw [Nat.sub_mul,one_mul] at hh
    have := Nat.le_mul_of_pos_left e ha0
    omega
  have heq := hi0.elim (fun h => node_eq hp.out hM h hi') (fun h => SunNewton.node_eq hp.out h hM hi')
  rw [ha] at heq
  have ht' : Exact P (f (node p i)) (weight p a e d i) := by
    unfold weight
    rw [show a-i = (M.choose (node p i)).factorization p by omega]
    exact hf _ hmem
  rw [← add_sum_erase _ f hmem]
  apply ht'.add_hi
  apply Ideal.sum_mem
  intro k hk
  obtain ⟨hne,hk'⟩ := mem_erase.mp hk
  obtain ⟨hle,hmin⟩ := term_le hp2 ha hd hi (mem_Icc.mp hk').1 (mem_Icc.mp hk').2
  apply (hf _ hk').lower
  by_contra! h
  obtain ⟨j,hj,rfl⟩ := hmin (by omega)
  exact hc (two_slopes hp2 hi hj (by rintro rfl; contradiction))
end SunBinary
namespace SunBinary
open SunNewton
variable {p a M j i k : ℕ}

lemma width_strict (hp : 2 ≤ p) (h : i < j) : width p i < width p j := by
  rw [width,width,if_neg (show j ≠ 0 by omega)]
  split
  · exact (show p-2 < p-1 by omega).trans_le (Nat.le_mul_of_pos_left _ (pow_pos (by omega) _))
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega : 1 < p) h) (by omega)

lemma node_mono (hp : 2 ≤ p) (h : i ≤ j) : node p i ≤ node p j := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [node_step hp]; exact ih.trans (Nat.le_add_right _ _)

lemma last_vertex (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ a) :
    weight p a (width p j) 1 (j+1) ≤ weight p a (width p j) 1 i ∧
    (j+1 < i → weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i) := by
  rcases le_or_gt i (j+1) with h|h
  · refine ⟨?_,fun ht => (not_lt_of_ge h ht).elim⟩
    suffices aux : ∀ r, i ≤ r → r ≤ j+1 →
        weight p a (width p j) 1 r ≤ weight p a (width p j) 1 i from aux _ h le_rfl
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ r _ ih =>
      intro hl
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_mono hp (show r ≤ j by omega)
      exact le_trans (by omega) (ih (by omega))
  · suffices aux : weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 i from
      ⟨aux.le,fun _ => aux⟩
    have hl : j+1 ≤ i := h.le
    suffices aux : ∀ r, j+1 ≤ r → r ≤ a → j+1 < r →
        weight p a (width p j) 1 (j+1) < weight p a (width p j) 1 r from aux _ hl hi (by omega)
    intro r hr
    induction r, hr using Nat.le_induction with
    | base => omega
    | succ r hr ih =>
      intro hle _
      have hs := weight_step (d := 1) (e := width p j) hp (show r < a by omega)
      rw [mul_one] at hs
      have hm := width_strict hp (show j < r by omega)
      rcases hr.eq_or_lt with he|he
      · rw [he]
        omega
      · exact (ih (by omega) he).trans (by omega)

lemma last_coeff (hp : p.Prime) (hp2 : 2 ≤ p) (ha : (M*(M-1)).factorization p = a)
    (hj : j < a) (hk : 2 ≤ k) (hk' : k ≤ M) :
    let f := fun t => (M.choose t).factorization p * width p j + t
    f (node p (j+1)) ≤ f k ∧ (node p (j+1) < k → f (node p (j+1)) < f k) := by
  let : Fact p.Prime := ⟨hp⟩
  intro f
  have hi : Low p a (width p j) 1 (j+1) := ⟨hj, fun i hi => (last_vertex hp2 hj hi).1⟩
  have heq := node_eq hp (by omega : 2 ≤ M) (by omega) (by rw [ha]; exact hj : j+1 ≤ (M*(M-1)).factorization p)
  rw [ha] at heq
  have h : f (node p (j+1)) = weight p a (width p j) 1 (j+1) := by
    unfold f weight
    rw [show a-(j+1) = (M.choose (node p (j+1))).factorization p by omega,mul_one]
  rw [h]
  obtain ⟨hle,hm⟩ := term_le hp2 ha (show 0 < 1 by decide) hi hk hk'
  rw [mul_one] at hle hm
  refine ⟨hle,fun ht => hle.lt_of_ne fun he => ?_⟩
  obtain ⟨i,hii,rfl⟩ := hm he.symm
  have hgt : j+1 < i := lt_of_not_ge fun h => ht.not_ge (node_mono hp2 h)
  exact ((last_vertex hp2 hj hii.1).2 hgt).not_ge (hii.2 _ hj)
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset Polynomial
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n p j a : ℕ}
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]

lemma count_layers (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj : j < a) (s : Finset A)
    (hs : ∀ i, i ∈ s ↔ width p j * ord P (1-x i) < P.ramificationIdx ℤ) :
    n-s.card+2 = p^(j+1) := by
  classical
  let w (i : A) := ord P (1-x i)
  let f (k : ℕ) := ((n+2).choose k).factorization p
  have hw (i : A) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have h0 := over_ne p P
  have he := ((ram_exact (p := p) P).pos).mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hcoeff (k : ℕ) (hk : k ≤ n) :
      Exact P ((∏ i, (X + C (1-x i))).coeff k) (f (k+2)*P.ramificationIdx ℤ) := by
    rw [binomial_coeff hc x hx hu hr]
    exact nat_exact P (Nat.choose_pos (by omega)).ne'
  have hsmall := card_le_univ s
  rw [hc] at hsmall
  have hsum := threshold_exact h0 _ w hw s hs
  rw [hc] at hsum
  have hval := hsum.unique (hcoeff (n-s.card) (by omega))
  let b := node p (j+1)
  have hb : 2 ≤ b := node_pos hp2 _
  have hb' : b ≤ n+2 := node_le hp.out (by omega) (by rw [ha];exact hj)
  have ht := threshold_bound h0 _ w hw s hs (by rw [hc];omega : b-2 ≤ Fintype.card A)
    (hcoeff (b-2) (by omega))
  rw [hc,hval,Nat.sub_add_cancel hb] at ht
  have hh := count_at_vertex he f hb hb' (fun _ => last_coeff hp.out hp2 ha hj)
    (Nat.sub_le _ _) ht.1 ht.2
  simpa [b,node] using hh
end SunBinary
namespace SunBinary
open SunNewton
open NumberField
variable {L : Type} [Field L] [NumberField L] {P : Ideal (𝓞 L)}
  [hP : P.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
  {x y : 𝓞 L} {n a d e w : ℕ}

lemma root_order (ha0 : 0 < a) (he0 : 0 < e) (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (ht : Exact P (1-x) d) (hd : 0 < d) :
    ∃ r < a, width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  have ht' : Exact P (x-1) d := by
    constructor
    · simpa using (P^d).neg_mem ht.1
    · exact fun h => ht.2 (by simpa using (P^(d+1)).neg_mem h)
  have h₁ : (1 : 𝓞 L) ∉ P := fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h := (minimum_terms hp2 ha0 he0 (by omega : 2 ≤ n+2) h₁ ha he ht' hd hi).2
  apply h.resolve_left
  intro h
  apply h.nz
  rw [add_sub_cancel,hr,one_pow,one_pow]
  push_cast
  ring
end SunBinary
namespace SunBinary
open SunNewton
open NumberField Finset MulAction
variable {p a j e n : ℕ} {A : Type} [Fintype A]

lemma level_count (hp : 2 ≤ p) (he : 0 < e) (w : A → ℕ)
    (hv : ∀ i, 0 < w i → ∃ r < a, width p r*w i = e)
    (hc : ∀ r < a, (univ.filter fun i => e ≤ width p r*w i).card + 2 = p^(r+1))
    (hj : j < a) :
    (univ.filter fun i => width p j*w i = e).card = width p j := by
  classical
  let S (r : ℕ) := univ.filter fun i => e ≤ width p r*w i
  have hm (r t : ℕ) (i : A) (h : r < t) (hi : 0 < w i) : width p r*w i < width p t*w i :=
    Nat.mul_lt_mul_of_pos_right (width_strict hp h) hi
  have hS (r i) : i ∈ S r ↔ e ≤ width p r*w i := by simp [S]
  have hC (r : ℕ) (h : r < a) : (S r).card + 2 = p^(r+1) := hc r h
  cases j with
  | zero =>
    have h : (univ.filter fun i => width p 0*w i = e) = S 0 := by
      ext i
      rw [hS,mem_filter]
      refine ⟨fun h => h.2.ge,fun h => ⟨mem_univ _,?_⟩⟩
      have hi : 0 < w i := by by_contra! ht; simp [Nat.eq_zero_of_le_zero ht] at h;omega
      obtain ⟨r,_,hr⟩ := hv i hi
      have hle := Nat.mul_le_mul_right (w i) (width_mono hp (Nat.zero_le r))
      omega
    have hh := hC 0 hj
    rw [pow_one] at hh
    rw [h,show width p 0 = p-2 from rfl]
    omega
  | succ j =>
    have hs : S j ⊆ S (j+1) := fun i hi =>
      (hS _ _).mpr (((hS _ _).mp hi).trans (Nat.mul_le_mul_right _ (width_mono hp (Nat.le_succ j))))
    have h : (univ.filter fun i => width p (j+1)*w i = e) = S (j+1) \ S j := by
      ext i
      rw [mem_sdiff,hS,hS,mem_filter]
      constructor
      · rintro ⟨_,ht⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        have := hm j (j+1) i (by omega) hi
        exact ⟨ht.ge,by omega⟩
      · rintro ⟨ht,ht'⟩
        have hi : 0 < w i := by by_contra! hn; simp [Nat.eq_zero_of_le_zero hn] at ht;omega
        obtain ⟨r,_,hr⟩ := hv i hi
        refine ⟨mem_univ _,le_antisymm ?_ ht⟩
        have hjr : j < r := by
          by_contra! h
          exact ht' (hr ▸ Nat.mul_le_mul_right _ (width_mono hp h))
        exact (Nat.mul_le_mul_right _ (width_mono hp hjr)).trans hr.le
    rw [h,card_sdiff_of_subset hs,width,if_neg (by omega : j+1 ≠ 0),Nat.mul_sub,mul_one]
    have h1 := hC j (by omega)
    have h2 := hC (j+1) hj
    rw [pow_succ p (j+1)] at h2
    omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {P : Ideal (𝓞 L)} [hP : P.IsMaximal] [hp : Fact p.Prime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    [MulAction Gal(L/ℚ) A]
end SunBinary
namespace SunShift
open Polynomial OeisA217785 SunResultantProof

lemma factor_pair {n : ℕ} (hn : 1 ≤ n)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ a b : ℤ[X], polyS n = a*b ∧ 0 < a.natDegree ∧ a.natDegree ≤ b.natDegree := by
  by_contra hex
  apply hi
  let f := polyS n
  have hd : f.natDegree = n := sunDegree n
  have hc : f.coeff 0 = 1 := by simp [f,polyS,finsetSum_coeff,coeff_X_pow]
  have hunit (a : ℤ[X]) (ha : a ∣ f) (h : a.natDegree = 0) : IsUnit a := by
    obtain ⟨b,hb⟩ := ha
    rw [eq_C_of_natDegree_eq_zero h]
    apply isUnit_C.mpr
    exact isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb,coeff_mul] using hc.symm⟩
  have hprim : f.IsPrimitive := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mpr
    intro r hr
    exact isUnit_C.mp (hunit _ hr (natDegree_C _))
  apply (IsPrimitive.Int.irreducible_iff_irreducible_map_cast hprim).mp
  refine ⟨fun hu => (show 0 < n from hn).ne' (hd ▸ natDegree_eq_zero_of_isUnit hu), ?_⟩
  intro a b hab
  by_contra! hu
  have ha := Nat.pos_of_ne_zero (fun h => hu.1 (hunit a ⟨b,hab⟩ h))
  have hb := Nat.pos_of_ne_zero (fun h => hu.2 (hunit b ⟨a,hab.trans (mul_comm ..)⟩ h))
  rcases le_total a.natDegree b.natDegree with he|he
  · exact hex ⟨a,b,hab,ha,he⟩
  · exact hex ⟨b,a,hab.trans (mul_comm ..),hb,he⟩
end SunShift
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof

lemma radial (t : ℝ) (ht : 0 ≤ t) (z : ℂ) (hz : ‖z‖ < 1) :
    t * ‖1-z‖ < ‖(t:ℂ)+1 - (t:ℂ)*z‖ := by
  have h : z.re < 1 := (Complex.re_le_norm z).trans_lt hz
  suffices (t * ‖1-z‖)^2 < ‖(t:ℂ)+1 - (t:ℂ)*z‖^2 by
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm]
  simp only [Complex.normSq_apply,Complex.sub_re,Complex.sub_im,Complex.one_re,
    Complex.one_im,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  nlinarith [mul_nonneg ht (sub_nonneg.mpr h.le)]

lemma root {n : ℕ} (z : ℂ) (hz : aeval z (polyS n) = 0) :
    ((n:ℝ)+1) * ‖1-z‖ * ‖z‖^(n+1) < 1 := by
  have hz' : aeval z ((polyS n).map (Int.castRingHom ℚ)) = 0 := by
    rw [aeval_def,eval₂_map,show (algebraMap ℚ ℂ).comp (Int.castRingHom ℚ) = Int.castRingHom ℂ by ext;simp]
    exact hz
  have he := SunBlocks.reciprocal_eq z hz'
  have hz0 : z ≠ 0 := by
    intro h
    rw [h,inv_zero,zero_pow (by omega : n+2 ≠ 0),mul_zero,zero_sub] at he
    exact (Nat.cast_ne_zero.mpr (by omega : n+1 ≠ 0)) (neg_eq_zero.mp he.symm)
  have h1 : (1 : ℂ) = ((n:ℂ)+1+1 - ((n:ℂ)+1)*z)*z^(n+1) := by
    push_cast at he
    rw [inv_pow] at he
    field_simp at he
    apply mul_left_cancel₀ hz0
    linear_combination he
  have h := congrArg norm h1
  rw [norm_one,norm_mul,norm_pow] at h
  apply lt_of_lt_of_eq _ h.symm
  apply mul_lt_mul_of_pos_right _ (pow_pos (norm_pos_iff.mpr hz0) _)
  simpa using radial ((n:ℝ)+1) (by positivity) z (root_norm_lt_one n z hz)

lemma product {n : ℕ} (s : Multiset ℂ) (hs : s ≠ 0)
    (h : ∀ z ∈ s, aeval z (polyS n) = 0) :
    ((n:ℝ)+1)^s.card * ‖(s.map (1 - ·)).prod‖ * ‖s.prod‖^(n+1) < 1 := by
  induction s using Multiset.induction_on with
  | empty => contradiction
  | cons z t ih =>
    have hz := root z (h z (Multiset.mem_cons_self _ _))
    have ht : ((n:ℝ)+1)^t.card * ‖(t.map (1 - ·)).prod‖ * ‖t.prod‖^(n+1) ≤ 1 := by
      by_cases h0 : t = 0
      · simp [h0]
      exact (ih h0 (fun x hx => h x (Multiset.mem_cons_of_mem hx))).le
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,Multiset.prod_cons,
      norm_mul,norm_mul,mul_pow ‖z‖,pow_succ _ t.card]
    have hu := mul_le_mul_of_nonneg_left ht
      (by positivity : 0 ≤ ((n:ℝ)+1) * ‖1-z‖ * ‖z‖^(n+1))
    rw [mul_one] at hu
    exact lt_of_eq_of_lt (by ring) (hu.trans_lt hz)
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof

theorem value {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hd : 0 < a.natDegree) :
    (n+1)^a.natDegree * (a.eval 1).natAbs < a.leadingCoeff.natAbs^(n+2) := by
  obtain ⟨b,hb⟩ := ha
  have hc0 : (polyS n).coeff 0 = 1 := by simp [polyS, finsetSum_coeff,coeff_X_pow]
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one ⟨b.coeff 0, by simpa [hb, coeff_mul] using hc0.symm⟩
  let j := Int.castRingHom ℂ
  let A := a.map j
  have hsplit : A.Splits := IsAlgClosed.splits _
  have had : A.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hsmall : ((n:ℝ)+1)^a.natDegree * ‖(A.roots.map (1 - ·)).prod‖ * ‖A.roots.prod‖^(n+1) < 1 := by
    rw [← had,hsplit.natDegree_eq_card_roots]
    apply product
    · intro hz
      rw [← had,hsplit.natDegree_eq_card_roots,hz,Multiset.card_zero] at hd
      omega
    intro z hz
    rw [hb,map_mul]
    have he := (mem_roots'.mp hz).2
    have hev : aeval z a = 0 := by simpa [A,j,IsRoot.def,eval_map,aeval_def] using he
    simp [hev]
  have habs : ‖j (a.coeff 0)‖ = 1 := by
    rcases Int.isUnit_iff.mp hunit with h | h <;> simp [j,h]
  have he := congrArg norm hsplit.coeff_zero_eq_leadingCoeff_mul_prod_roots
  have hlead : A.leadingCoeff = j a.leadingCoeff := leadingCoeff_map_of_injective Int.cast_injective a
  have hc : A.coeff 0 = j (a.coeff 0) := coeff_map ..
  rw [norm_mul,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,hlead,hc,habs] at he
  have hl : ‖j a.leadingCoeff‖ = (a.leadingCoeff.natAbs : ℝ) := by
    simp [j,Complex.norm_intCast]
  have hp : 0 < ‖j a.leadingCoeff‖ := by
    apply norm_pos_iff.mpr
    intro hz
    rw [hz,norm_zero,zero_mul] at he
    norm_num at he
  have hv : ((a.eval 1).natAbs : ℝ) = ‖j a.leadingCoeff‖ * ‖(A.roots.map (1 - ·)).prod‖ := by
    have ht := congrArg norm (hsplit.eval_eq_prod_roots 1)
    have hv : A.eval 1 = j (a.eval 1) := by simp [A,j,eval_map]
    rw [hv,norm_mul,hlead] at ht
    simpa [j,Complex.norm_intCast] using ht
  have hr : ((n:ℝ)+1)^a.natDegree * ((a.eval 1).natAbs : ℝ) < (a.leadingCoeff.natAbs : ℝ)^(n+2) := by
    rw [hv,← hl,pow_succ]
    have ht := mul_lt_mul_of_pos_right hsmall (mul_pos (pow_pos hp (n+1)) hp)
    rw [one_mul] at ht
    refine lt_of_eq_of_lt ?_ ht
    have ht1 : ‖A.roots.prod‖^(n+1)*‖j a.leadingCoeff‖^(n+1) = 1 := by
      rw [← mul_pow,mul_comm,← he,one_pow]
    conv_lhs => rw [← mul_one (((n:ℝ)+1)^a.natDegree * _)];rhs;rw [← ht1]
    ring
  exact_mod_cast hr

lemma lower {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) (hd : 0 < a.natDegree) :
    (n+1)^a.natDegree < a.leadingCoeff.natAbs^(n+2) := by
  have h : a.eval 1 ≠ 0 := by
    intro h0
    have hz : aeval (1:ℂ) (polyS n) = 0 := by
      obtain ⟨b,hb⟩ := ha
      have hv : aeval (1:ℂ) a = 0 := by
        have hh := congrArg (Int.castRingHom ℂ) h0
        simpa [aeval_def,← eval_map,eval_map_apply] using hh
      rw [hb,map_mul,hv,zero_mul]
    simpa using root_norm_lt_one n 1 hz
  exact (Nat.le_mul_of_pos_right _ (Int.natAbs_pos.mpr h)).trans_lt (value ha hd)
end SunWindow
namespace SunWindow
open Polynomial NumberField OeisA217785 SunNewton
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {p : ℕ} [Fact p.Prime]
    {Q : Ideal (𝓞 L)} [Q.LiesOver (Ideal.span {(p : ℤ)})]

omit [Fact p.Prime] in
lemma misses (a : ℤ[X]) (hl : ¬ p ∣ a.leadingCoeff.natAbs)
    (z : L) (hz : z ≠ 0) (ha : aeval z (a.map (Int.castRingHom ℚ)) = 0)
    (x : 𝓞 L) (hx : (x : L) = z⁻¹) : x ∉ Q := by
  have ha' : eval₂ (Int.castRingHom L) z a = 0 := by
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) = Int.castRingHom L by ext;simp] at ha
  let : Invertible z := invertibleOfNonzero hz
  have hv := (eval₂_reverse_eq_zero_iff _ _ _).mpr ha'
  rw [invOf_eq_inv,← hx] at hv
  have hr : aeval x a.reverse = 0 := by
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_zero,aeval_def,hom_eval₂]
    rw [show (algebraMap (𝓞 L) L).comp (algebraMap ℤ (𝓞 L)) = Int.castRingHom L by ext;simp]
    exact hv
  intro hq
  have ht := congrArg (Ideal.Quotient.mk Q) hr
  rw [map_zero,aeval_def,hom_eval₂,Ideal.Quotient.eq_zero_iff_mem.mpr hq,eval₂_at_zero,
    coeff_zero_reverse,RingHom.comp_apply,Ideal.Quotient.eq_zero_iff_mem] at ht
  apply hl
  apply (under_nat (p := p) Q).mp
  rcases Int.natAbs_eq a.leadingCoeff with h|h
  · rw [h] at ht
    simpa using ht
  · rw [h] at ht
    simpa using ht
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunNewton NumberField MulAction SunBlocks
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1

lemma divisor_set {f g : ℚ[X]} (hs : f.Separable) (hdv : g ∣ f) :
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ S : Finset A, S.card = g.natDegree ∧
      (∀ i ∈ S, aeval i.val g = 0) ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S) := by
  intro L A
  have hf := hs.ne_zero
  have hg := hs.of_dvd hdv
  have hsp : (g.map (algebraMap ℚ L)).Splits :=
    (SplittingField.splits f).of_dvd (Polynomial.map_ne_zero hf) (Polynomial.map_dvd _ hdv)

  let S := Finset.univ.filter (fun i : A => i.val ∈ g.rootSet L)
  have hs' (i : A) : i ∈ S ↔ i.val ∈ g.rootSet L := by simp [S]
  have heq : S.card = g.natDegree := by
    let e : ↑S → g.rootSet L := fun i => ⟨i.val.val,(hs' _).mp i.prop⟩
    have hinj : Function.Injective e := fun i j h =>
      Subtype.ext (Subtype.ext (congrArg (fun z : g.rootSet L => z.val) h))
    have hsur : Function.Surjective e := by
      intro z
      let u : A := ⟨z.val,mem_rootSet.mpr ⟨hf,by
        obtain ⟨q,hq⟩ := hdv
        exact (congrArg (aeval z.val) hq).trans (by rw [map_mul,(mem_rootSet.mp z.prop).2,zero_mul])⟩⟩
      exact ⟨⟨u,(hs' u).mpr z.prop⟩,rfl⟩
    have hh := Fintype.card_congr (Equiv.ofBijective e ⟨hinj,hsur⟩)
    rwa [Fintype.card_coe,card_rootSet_eq_natDegree hg hsp] at hh
  refine ⟨S,heq,fun i hi => (mem_rootSet.mp ((hs' i).mp hi)).2,?_⟩
  intro σ i
  rw [hs',hs',mem_rootSet,mem_rootSet]
  change (_ ∧ aeval (σ i.val) g = 0) ↔ _
  rw [aeval_algHom_apply,← map_zero σ,σ.injective.eq_iff,map_zero]

lemma reciprocal_identified (n : ℕ) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let L := f.SplittingField
    let A := f.rootSet L
    ∃ x : A → 𝓞 L, Function.Injective x ∧ (∀ i, (x i : L) = i.val⁻¹) ∧
      (∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i) ∧
      (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) ∧
      2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) := by
  classical
  intro f L A
  have he (i : A) := reciprocal_eq (n := n) i.val (mem_rootSet.mp i.prop).2
  let x (i : A) : 𝓞 L := ⟨i.val⁻¹, integral_recip _ (Nat.succ_pos n) (he i)⟩
  refine ⟨x,fun i j h => Subtype.ext (inv_injective (congrArg Subtype.val h)),fun _ => rfl,?_,?_,?_⟩
  · intro σ i
    apply Subtype.ext
    change (σ i.val)⁻¹ = σ i.val⁻¹
    exact (map_inv₀ σ i.val).symm
  · intro i
    apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
    exact he i
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_ofNat,map_prod,map_mul,map_natCast,map_natCast]
    simp only [map_sub,map_one]
    change 2 * (∏ i : A, (1 - i.val⁻¹)) = _
    rw [SunTame.translated_product n (SplittingField.splits f)]
    push_cast
    ring
end SunWindow
namespace SunWindow
open SunNewton NumberField MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p n : ℕ} [Fact p.Prime]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

lemma count_units (hp : p.Prime) (hp2 : 2 < p) (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (S : Set A) (hs : ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S)
    (hz : ∀ i ∈ S, x i ∉ Q) :
    p ∣ S.ncard ∨ p ∣ S.ncard+2 := by
  let I := Q.inertia Gal(L/ℚ)
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  have ho (i : A) (hi : i ∉ orbit I b) (hi' : i ∈ S) : p ∣ (orbit I i).ncard := by
    by_cases h : 1-x i ∈ Q
    · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
      obtain ⟨r,hr',hv⟩ := root_order hp2 ha rfl (hr i) hw (hw.pos.mpr h)
      have h0 : r ≠ 0 := by rintro rfl; exact hi ((hb' i).mpr hv)
      obtain ⟨j,hj,hj'⟩ := level_orbit hp2 ha hc x hx hu he hr hr' Q
      have hij : orbit I i = orbit I j := orbit_eq_iff.mpr ((hj' i).mpr hv)
      rw [hij,hj,width,if_neg h0]
      exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
    · exact away hN x he hr i (hz i hi') h
  by_cases h : b ∈ S
  · right
    have hsub : orbit I b ⊆ S := by
      rintro _ ⟨σ,rfl⟩
      exact (hs σ.val b).mpr h
    have hd : p ∣ (S \ orbit I b).ncard := by
      apply SunDeep.count (G := I) _ _ (fun i hi => ho i hi.2 hi.1)
      intro σ i
      have h' : σ • i ∈ orbit I b ↔ i ∈ orbit I b := by
        rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
      simp only [Set.mem_sdiff,h',show σ • i ∈ S ↔ i ∈ S from hs σ.val i]
    rw [← Set.ncard_sdiff_add_ncard_of_subset hsub,hb,show width p 0 = p-2 from rfl,
      add_assoc,Nat.sub_add_cancel (by omega : 2 ≤ p)]
    exact dvd_add hd (dvd_refl _)
  · left
    apply SunDeep.count (G := I) S (fun σ i => hs σ.val i)
    intro i hi
    apply ho i _ hi
    rintro ⟨σ,rfl⟩
    exact h ((hs σ.val b).mp hi)
end SunWindow
namespace SunWindow
open SunNewton NumberField MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {p n : ℕ} [Fact p.Prime]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

lemma count_all (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (S : Set A) (hs : ∀ (σ : Gal(L/ℚ)) (i : A), σ • i ∈ S ↔ i ∈ S)
    (hz : ∀ i ∈ S, x i ∉ Q) :
    p ∣ S.ncard ∨ p ∣ S.ncard+2 := by
  by_cases h : 2 < p
  · exact count_units hp h hN Q hc x hx hu he hr S hs hz
  have hp2 := hp.two_le
  let a := ((n+2)*(n+2-1)).factorization p
  have ha : ((n+2)*(n+2-1)).factorization p = a := rfl
  have ha' : 1 ≤ a := by
    unfold a
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  have hrm : 0 < Q.ramificationIdx ℤ :=
    (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  left
  apply SunDeep.count (G := Q.inertia Gal(L/ℚ)) S (fun σ i => hs σ.val i)
  intro i hi
  by_cases hv : 1-x i ∈ Q
  · have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    have hd := hw.pos.mpr hv
    obtain ⟨r,_,hr'⟩ := SunBinary.root_order ha' hrm hp2 ha rfl (hr i) hw hd
    have ho := orbit_order p Q (fun i => 1-x i) (by
      intro σ j;rw [he,smul_sub,smul_one]) i hw
    rw [← hr'] at ho
    apply dvd_trans _ (Nat.dvd_of_mul_dvd_mul_right hd ho)
    by_cases h0 : r = 0
    · rw [width,if_pos h0,Nat.sub_eq_zero_of_le (by omega)]
      exact dvd_zero _
    rw [width,if_neg h0]
    exact dvd_mul_of_dvd_left (dvd_pow_self p h0) _
  · exact away hN x he hr i (hz i hi) hv
end SunWindow
namespace SunWindow
open Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1

theorem residue {n p : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2) (hl : ¬ p ∣ a.leadingCoeff.natAbs) :
    p ∣ a.natDegree ∨ p ∣ a.natDegree+2 := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,hxi,he,hr,ho⟩ := reciprocal_identified n
  have hne (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨S,hcard,hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ ha)
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hcard
  have hn (i : A) : i.val ≠ 0 := by
    intro h
    have ht := (mem_rootSet.mp i.prop).2
    rw [h,SunTame.series_values n |>.1] at ht
    exact one_ne_zero ht
  have hz (i : A) (hi : i ∈ S) : x i ∉ Q :=
    misses a hl i.val (hn i) (hroot i hi) (x i) (hxi i)
  have ht := count_all hp hN Q hc x hx hne he hr (↑S : Set A) hstab hz
  rwa [Set.ncard_coe_finset,hcard] at ht
end SunWindow
namespace SunTower
open NumberField SunNewton MulAction Finset Polynomial
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R]

noncomputable def onRoots (y : A → R) (S : Set A) : R[X] :=
  ∏ i ∈ S.toFinset, (X - C (y i))

lemma onRoots_deriv (y : A → R) {S : Set A} {i : A} (hi : i ∈ S) :
    (derivative (onRoots y S)).eval (y i) = ∏ j ∈ S.toFinset.erase i, (y i-y j) := by
  rw [onRoots,derivative_prod_finset,eval_finsetSum,sum_eq_single i]
  · simp only [derivative_X_sub_C,mul_one,eval_prod,eval_sub,eval_X,eval_C]
  · intro j _ hj
    rw [eval_mul,eval_prod,prod_eq_zero (mem_erase.mpr ⟨Ne.symm hj,Set.mem_toFinset.mpr hi⟩),zero_mul]
    simp
  · simp [hi]
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
    [MulAction (Q.inertia Gal(L/ℚ)) A]
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w t : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

lemma exact_prod_on {B R : Type} [CommRing R] [IsDedekindDomain R]
    {P : Ideal R} [hP : P.IsMaximal] (h0 : P ≠ ⊥) {f : B → R} {g : B → ℕ}
    {s : Finset B} (ha : ∀ i ∈ s, Exact P (f i) (g i)) :
    Exact P (∏ i ∈ s, f i) (∑ i ∈ s, g i) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty,sum_empty]
    exact unit (fun h => hP.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h))
  | @insert i s hi ih =>
    rw [prod_insert hi,sum_insert hi]
    exact (ha i (mem_insert_self ..)).mul (ih (fun j hj => ha j (mem_insert_of_mem hj))) h0
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Polynomial Finset
open scoped Classical Pointwise
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R] {n : ℕ}

lemma identity (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A) :
    x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j)) = (((n+2)*(n+1) : ℕ) : R) := by
  have hf := SunResidue.sparse_factor hc x hx hu hr
  have he := congrArg (fun f : R[X] => (derivative f).eval (x i)) hf
  have hz : (∏ j, (X-C (x j))).eval (x i) = 0 := by
    rw [eval_prod,prod_eq_zero (mem_univ i)]
    simp
  have hd : (derivative (∏ j, (X-C (x j)))).eval (x i) = ∏ j ∈ univ.erase i, (x i-x j) := by
    simpa [onRoots] using onRoots_deriv x (Set.mem_univ i)
  simp only [derivative_mul,map_add,map_sub,derivative_C,derivative_X_pow,derivative_X,
    eval_add,eval_sub,eval_mul,eval_pow,eval_X,eval_C,eval_one,eval_zero,hz,hd,zero_mul,
    mul_one,add_zero,zero_add,show n+2-1 = n+1 by omega] at he
  apply mul_right_cancel₀ (sub_ne_zero.mpr (hu i))
  calc
    _ = x i * ((∏ j ∈ univ.erase i, (x i-x j))*(x i-1)^2) := by ring
    _ = _ := by
      rw [he]
      push_cast
      have h := hr i
      push_cast at h
      linear_combination ((n:R)+2)*h
end SunTower
namespace SunSimple
open SunTower SunNewton Finset
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p m e w : ℕ} {x y a : R}

lemma cancel (h0 : Q ≠ ⊥) (hx : Exact Q x e) (h : x*y ∈ Q^(e+w)) : y ∈ Q^w := by
  by_cases hy : y = 0
  · simp [hy]
  have hd := exact_ord Q hy
  apply hd.lower
  by_contra! hn
  exact (hx.mul hd h0).2 (Ideal.pow_le_pow_right (by omega : e+ord Q y+1 ≤ e+w) h)
end SunSimple
open SunResultantProof
namespace SunTrace
open Polynomial
variable {K : Type*} [Field K]

private theorem coeff_one_prod (s : Multiset K) (hn : ∀ z ∈ s, z ≠ 0) :
    ((s.map fun z => X-C z).prod : K[X]).coeff 1 =
      ((s.map fun z => X-C z).prod : K[X]).coeff 0 *
        (s.map fun z => -z⁻¹).sum := by
  induction s using Multiset.induction_on with
  | empty => simp [coeff_one]
  | cons z s ih =>
    have hz := hn z (Multiset.mem_cons_self _ _)
    have hs := ih (fun x hx => hn x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [mul_coeff_one, mul_coeff_zero]
    simp only [coeff_sub, coeff_X_one, coeff_C, one_ne_zero, ↓reduceIte, sub_zero,
      coeff_X_zero, zero_sub]
    rw [hs]
    have hh : -z * -z⁻¹ = 1 := by rw [neg_mul_neg, mul_inv_cancel₀ hz]
    linear_combination -(((s.map fun z => X-C z).prod : K[X]).coeff 0) * hh

theorem coeff_one_trace {f : K[X]} (hf : f.Splits) (hn : ∀ z ∈ f.roots, z ≠ 0) :
    f.coeff 1 = f.coeff 0 * (f.roots.map fun z => -z⁻¹).sum := by
  conv_lhs => rw [hf.eq_prod_roots]
  conv_rhs => lhs; rw [hf.eq_prod_roots]
  rw [coeff_C_mul, coeff_C_mul, coeff_one_prod _ hn, mul_assoc]
end SunTrace
namespace SunTrace
open Polynomial OeisA217785

private theorem root_bound (n : ℕ) (z : ℂ) (hz : aeval z (polyS n) = 0) :
    1 < ‖z‖^(n+1) * (2*(n:ℝ)+3) := by
  have heval : ((polyS n).map (Int.castRingHom ℂ)).eval z = 0 := by
    simpa [aeval_def, eval_map] using hz
  have hs := congrArg (eval z) (series_sparse ℂ n)
  simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_X, eval_C, heval, mul_zero] at hs
  have he : (1:ℂ) = ((n:ℂ)+2)*z^(n+1) - ((n:ℂ)+1)*z^(n+2) := by linear_combination -hs
  have hc (k : ℕ) : ‖((n:ℂ)+k)‖ = (n:ℝ)+k := by
    rw [← Nat.cast_add, Complex.norm_natCast, Nat.cast_add]
  have hle := norm_sub_le (((n:ℂ)+2)*z^(n+1)) (((n:ℂ)+1)*z^(n+2))
  rw [← he, norm_one, norm_mul, norm_mul, norm_pow, norm_pow,
    show ‖(n:ℂ)+2‖ = (n:ℝ)+2 by simpa using hc 2,
    show ‖(n:ℂ)+1‖ = (n:ℝ)+1 by simpa using hc 1, pow_succ ‖z‖ (n+1)] at hle
  have hu := SunResultantProof.root_norm_lt_one n z hz
  have hpos : 0 < ‖z‖^(n+1) := by
    by_contra! h
    have h0 := le_antisymm h (by positivity)
    norm_num [h0] at hle
  have ht := mul_lt_mul_of_pos_left hu
    (mul_pos (show (0:ℝ) < n+1 by positivity) hpos)
  nlinarith

def T (a : ℤ[X]) : ℤ :=
  a.coeff 0 * a.nextCoeff - a.leadingCoeff * a.coeff 1

private theorem trace_sums {K : Type} [Field K] (s : Multiset K) :
    s.sum + (s.map fun z => -z⁻¹).sum = - (s.map fun z => z⁻¹-z).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    linear_combination ih

theorem complex_trace_eq {K : Type} [Field K] {f : K[X]} (hf : f.Splits) (hn : ∀ z ∈ f.roots, z ≠ 0) :
    f.coeff 0 * f.nextCoeff - f.leadingCoeff * f.coeff 1 =
      (f.coeff 0 * f.leadingCoeff) * (f.roots.map fun z => z⁻¹-z).sum := by
  rw [hf.nextCoeff_eq_neg_sum_roots_mul_leadingCoeff, coeff_one_trace hf hn]
  have h := trace_sums f.roots
  linear_combination -f.coeff 0 * f.leadingCoeff * h

theorem real_trace_term_le {z : ℂ} (hz : z ≠ 0) (hr : ‖z‖ ≤ 1) :
    |(z⁻¹-z).re| ≤ ‖z‖⁻¹-‖z‖ := by
  have hp : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have hsq : 0 < ‖z‖^2 := by positivity
  rw [Complex.sub_re, Complex.inv_re, Complex.normSq_eq_norm_sq]
  have he : z.re / ‖z‖^2 - z.re = z.re * ((1-‖z‖^2)/‖z‖^2) := by
    field_simp
  have hn : 0 ≤ (1-‖z‖^2)/‖z‖^2 := by
    apply div_nonneg _ hsq.le
    nlinarith [sq_nonneg (1-‖z‖), mul_nonneg hp.le (sub_nonneg.mpr hr)]
  rw [he, abs_mul, abs_of_nonneg hn]
  calc
    _ ≤ ‖z‖ * ((1-‖z‖^2)/‖z‖^2) := mul_le_mul_of_nonneg_right (Complex.abs_re_le_norm z) hn
    _ = _ := by field_simp

private theorem real_sum (s : Multiset ℂ) (f : ℂ → ℂ) :
    ((s.map f).sum).re = (s.map (fun z => (f z).re)).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

private theorem abs_real_sum_le (s : Multiset ℂ) (f b : ℂ → ℝ)
    (h : ∀ z ∈ s, |f z| ≤ b z) : |(s.map f).sum| ≤ (s.map b).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add (h z (Multiset.mem_cons_self _ _))
      (ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))))

private theorem norm_prod (s : Multiset ℂ) :
    ‖s.prod‖ = (s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih => simp [ih]

theorem trace_setup {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    ∃ s : Multiset ℂ,
      (∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ < 1 ∧ 1 < ‖z‖^(n+1)*(2*(n:ℝ)+3)) ∧
      (a.leadingCoeff.natAbs : ℝ) * (s.map norm).prod = 1 ∧
      ((T a).natAbs : ℝ) ≤ (a.leadingCoeff.natAbs : ℝ) *
        (s.map fun z => ‖z‖⁻¹-‖z‖).sum := by
  obtain ⟨b,hb⟩ := ha
  let j := Int.castRingHom ℂ
  let f := a.map j
  have hs : f.Splits := IsAlgClosed.splits _
  have hc : (polyS n).coeff 0 = 1 := by simpa using series_coeff ℤ n 0
  have hunit : IsUnit (a.coeff 0) := isUnit_of_dvd_one
    ⟨b.coeff 0, by simpa [hb, coeff_mul] using hc.symm⟩
  have hu : |(a.coeff 0 : ℝ)| = 1 := by
    rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
  have hzero : ∀ z ∈ f.roots, aeval z (polyS n) = 0 := by
    intro z hz
    have he := (mem_roots'.mp hz).2
    have hav : aeval z a = 0 := by simpa [f,j,IsRoot.def,eval_map,aeval_def] using he
    simp [hb,hav]
  have hroot z (hz : z ∈ f.roots) : 1 < ‖z‖^(n+1)*(2*(n:ℝ)+3) :=
    root_bound n z (hzero z hz)
  have hnonzero z (hz : z ∈ f.roots) : z ≠ 0 := by
    intro h
    have hh := hroot z hz
    norm_num [h, pow_succ] at hh
  have hless z (hz : z ∈ f.roots) : ‖z‖ < 1 :=
    SunResultantProof.root_norm_lt_one n z (hzero z hz)
  have hm i : f.coeff i = (a.coeff i : ℂ) := by exact coeff_map ..
  have hl : f.leadingCoeff = (a.leadingCoeff : ℂ) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have ht : f.nextCoeff = (a.nextCoeff : ℂ) := by
    unfold nextCoeff
    rw [natDegree_map_eq_of_injective Int.cast_injective]
    split <;> simp [hm]
  have habs (x : ℤ) : |(x : ℝ)| = (x.natAbs : ℝ) := by
    rw [← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  refine ⟨f.roots, fun z hz => ⟨norm_pos_iff.mpr (hnonzero z hz),hless z hz,hroot z hz⟩, ?_, ?_⟩
  · have he := congrArg norm hs.coeff_zero_eq_leadingCoeff_mul_prod_roots
    have h0 : ‖(a.coeff 0 : ℂ)‖ = 1 := by
      rcases Int.isUnit_iff.mp hunit with h|h <;> simp [h]
    rw [hm, h0, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hl,
      Complex.norm_intCast, habs, norm_prod] at he
    exact he.symm
  · have he := congrArg Complex.re (complex_trace_eq hs hnonzero)
    rw [ht, hl, hm, hm] at he
    simp only [Complex.sub_re, Complex.mul_re, Complex.mul_im, Complex.intCast_re,
      Complex.intCast_im, mul_zero, zero_mul, sub_zero, zero_add] at he
    rw [real_sum] at he
    have he' : (T a : ℝ) = ((a.coeff 0 : ℝ)*a.leadingCoeff) *
        (f.roots.map fun z => (z⁻¹-z).re).sum := by
      rw [← he, T, Int.cast_sub, Int.cast_mul, Int.cast_mul]
    rw [← habs, he', abs_mul, abs_mul, hu, one_mul, habs]
    exact mul_le_mul_of_nonneg_left
      (abs_real_sum_le _ _ _ (fun z hz => real_trace_term_le (hnonzero z hz) (hless z hz).le))
      (by positivity)

private theorem norm_prod_bounds (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1) :
    0 < (s.map norm).prod ∧ (s.map norm).prod ≤ 1 := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.prod_cons]
    obtain ⟨h1,h2⟩ := h z (Multiset.mem_cons_self _ _)
    obtain ⟨h3,h4⟩ := ih (fun x hx => h x (Multiset.mem_cons_of_mem hx))
    exact ⟨mul_pos h1 h3, mul_le_one₀ h2 h3.le h4⟩

private theorem radial_add {r t : ℝ} (hr : 0 < r) (ht : 0 < t) (hr1 : r ≤ 1) (ht1 : t ≤ 1) :
    (r⁻¹-r)+(t⁻¹-t) ≤ (r*t)⁻¹-r*t := by
  have hir : 1 ≤ r⁻¹ := by rw [← one_div]; exact (le_div_iff₀ hr).2 (by simpa using hr1)
  have hit : 1 ≤ t⁻¹ := by rw [← one_div]; exact (le_div_iff₀ ht).2 (by simpa using ht1)
  have hh : (1-r)*(1-t) ≤ (r⁻¹-1)*(t⁻¹-1) := by
    by_cases! hr0 : r⁻¹-1 < 1-r
    · have hr2 : r⁻¹ + r < 2 := by linarith
      have h := mul_lt_mul_of_pos_right hr2 hr
      rw [add_mul, inv_mul_cancel₀ hr.ne'] at h
      nlinarith [sq_nonneg (r-1)]
    · by_cases! ht0 : t⁻¹-1 < 1-t
      · have ht2 : t⁻¹ + t < 2 := by linarith
        have h := mul_lt_mul_of_pos_right ht2 ht
        rw [add_mul, inv_mul_cancel₀ ht.ne'] at h
        nlinarith [sq_nonneg (t-1)]
      · exact mul_le_mul hr0 ht0 (by linarith) (by linarith)
  rw [mul_inv_rev, mul_comm t⁻¹ r⁻¹]
  nlinarith only [hh]

private theorem radial_sum_le_product (s : Multiset ℂ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1) :
    (s.map fun z => ‖z‖⁻¹-‖z‖).sum ≤ (s.map norm).prod⁻¹-(s.map norm).prod := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs x (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    have hp := norm_prod_bounds s hs
    exact (add_le_add_right (ih hs) _).trans (radial_add hz.1 hp.1 hz.2 hp.2)

theorem trace_natAbs_le {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n) :
    (T a).natAbs ≤ a.leadingCoeff.natAbs^2-1 := by
  obtain ⟨s, hs, hprod, hbound⟩ := trace_setup ha
  let A := (a.leadingCoeff.natAbs : ℝ)
  let P := (s.map norm).prod
  have hr := radial_sum_le_product s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)
  have hpp : 0 < P := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)).1
  have hAp : P⁻¹ = A := by
    apply (mul_eq_one_iff_inv_eq₀ hpp.ne').1
    rw [mul_comm]
    exact hprod
  have h := hbound.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ A by positivity))
  change ((T a).natAbs : ℝ) ≤ A*(P⁻¹-P) at h
  rw [hAp, mul_sub, hprod, ← sq] at h
  have hh : ((T a).natAbs : ℝ)+1 ≤ A^2 := by linarith
  have hnat : (T a).natAbs+1 ≤ a.leadingCoeff.natAbs^2 := by dsimp [A] at hh; exact_mod_cast hh
  omega

private theorem radial_log {r C : ℝ} (hr : 0 < r) (hr1 : r ≤ 1) (hc : r⁻¹ ≤ C) :
    r⁻¹-r ≤ (1+C)*(-Real.log r) := by
  have hl := Real.log_le_sub_one_of_pos hr
  have hn : 0 ≤ 1 + r⁻¹ := by positivity
  calc
    r⁻¹-r = (1+r⁻¹)*(1-r) := by field_simp; ring
    _ ≤ (1+C)*(-Real.log r) := by
      exact mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [inv_pos.mpr hr])

private theorem radial_sum_le_log (s : Multiset ℂ) (C : ℝ)
    (h : ∀ z ∈ s, 0 < ‖z‖ ∧ ‖z‖ ≤ 1 ∧ ‖z‖⁻¹ ≤ C) :
    (s.map fun z => ‖z‖⁻¹-‖z‖).sum ≤ (1+C)*(-Real.log (s.map norm).prod) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    rw [Multiset.map_cons, Multiset.map_cons, Multiset.sum_cons, Multiset.prod_cons]
    have hz := h z (Multiset.mem_cons_self _ _)
    have hs x (hx : x ∈ s) := h x (Multiset.mem_cons_of_mem hx)
    have ht := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1,(hs z hz).2.1⟩)).1
    rw [Real.log_mul hz.1.ne' ht.ne']
    have hh := add_le_add (radial_log hz.1 hz.2.1 hz.2.2) (ih hs)
    linarith only [hh]

theorem trace_natAbs_le_log {n : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (C : ℝ) (hC : 0 < C) (hsize : (C⁻¹)^(n+1)*(2*(n:ℝ)+3) ≤ 1) :
    ((T a).natAbs : ℝ) ≤ (1+C)*(a.leadingCoeff.natAbs : ℝ)*Real.log a.leadingCoeff.natAbs := by
  obtain ⟨s, hs, hprod, hbound⟩ := trace_setup ha
  let A := (a.leadingCoeff.natAbs : ℝ)
  let P := (s.map norm).prod
  have hrad z (hz : z ∈ s) : ‖z‖⁻¹ ≤ C := by
    have hh := hs z hz
    have hl : C⁻¹ ≤ ‖z‖ := by
      by_contra! h
      have h' := pow_le_pow_left₀ (norm_nonneg z) h.le (n+1)
      have h'' := mul_le_mul_of_nonneg_right h' (show 0 ≤ 2*(n:ℝ)+3 by positivity)
      exact (not_le_of_gt hh.2.2) (h''.trans hsize)
    simpa using inv_anti₀ (inv_pos.mpr hC) hl
  have hr := radial_sum_le_log s C (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le, hrad z hz⟩)
  have hpp : 0 < P := (norm_prod_bounds s (fun z hz => ⟨(hs z hz).1, (hs z hz).2.1.le⟩)).1
  have hAp : P⁻¹ = A := by
    apply (mul_eq_one_iff_inv_eq₀ hpp.ne').1
    rw [mul_comm]
    exact hprod
  have hl : -Real.log P = Real.log A := by rw [← hAp, Real.log_inv]
  have h := hbound.trans (mul_le_mul_of_nonneg_left hr (show 0 ≤ A by positivity))
  change ((T a).natAbs : ℝ) ≤ A*((1+C)*(-Real.log P)) at h
  rw [hl, mul_left_comm, ← mul_assoc] at h
  exact h

private theorem nextCoeff_mul_int (a b : ℤ[X]) :
    (a*b).nextCoeff = a.nextCoeff*b.leadingCoeff + a.leadingCoeff*b.nextCoeff := by
  rw [← coeff_one_reverse, reverse_mul_of_domain, mul_coeff_one,
    coeff_one_reverse, coeff_one_reverse, coeff_zero_reverse, coeff_zero_reverse, add_comm]

theorem trace_mul (a b : ℤ[X]) :
    SunTrace.T (a*b) =
      (b.coeff 0*b.leadingCoeff)*SunTrace.T a +
      (a.coeff 0*a.leadingCoeff)*SunTrace.T b := by
  simp only [SunTrace.T, mul_coeff_zero, nextCoeff_mul_int, leadingCoeff_mul, mul_coeff_one]
  ring

private theorem nextCoeff_sun {n : ℕ} (hn : 0 < n) : (polyS n).nextCoeff = n := by
  unfold nextCoeff
  rw [SunResultantProof.sunDegree, if_neg (by omega : n ≠ 0)]
  have hh := series_coeff ℤ n (n-1)
  rw [show Int.castRingHom ℤ = RingHom.id ℤ by ext i; simp, map_id,
    if_pos (by omega : n-1≤n)] at hh
  have he : ((n-1 : ℕ) : ℤ)+1=n := by omega
  rwa [he] at hh

theorem trace_sun {n : ℕ} (hn : 0 < n) : SunTrace.T (polyS n) = -((n:ℤ)+2) := by
  have hc (k : ℕ) (hk : k ≤ n) : (polyS n).coeff k = (k:ℤ)+1 := by
    have h := series_coeff ℤ n k
    rw [show Int.castRingHom ℤ = RingHom.id ℤ by ext i; simp, map_id, if_pos hk] at h
    exact h
  rw [SunTrace.T, hc 0 (Nat.zero_le _), hc 1 hn, nextCoeff_sun hn, leadingCoeff,
    SunResultantProof.sunDegree, hc n le_rfl]
  push_cast
  ring
end SunTrace
namespace SunTrace
open Polynomial NumberField
open scoped Classical
variable {A L : Type} [Field L] [NumberField L]

set_option maxHeartbeats 900000 in
lemma data (a : ℤ[X]) (ha : a ≠ 0) (s : Finset A) (hc : s.card = a.natDegree)
    (z : A → L) (hz : Function.Injective z) (hz' : ∀ i : A, z i ≠ 0)
    (h : ∀ i ∈ s, aeval (z i) (a.map (Int.castRingHom ℚ)) = 0)
    (x : A → 𝓞 L) (hxi : ∀ i, (x i : L) = (z i)⁻¹) :
    ∃ y : A → 𝓞 L, (∀ i ∈ s, x i*y i = a.leadingCoeff) ∧
      (T a : 𝓞 L) = (a.coeff 0 : 𝓞 L)*∑ i ∈ s, ((a.leadingCoeff : 𝓞 L)*x i-y i) := by
  have he (i : A) (hi : i ∈ s) : aeval (z i) a = 0 := by
    have hh := h i hi
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) =
      Int.castRingHom L by ext;simp] at hh
  let f := a.map (Int.castRingHom L)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ha
  have hd : f.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hh : s.val.map z = f.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map hz s.nodup)).mpr
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      apply (mem_roots hf).mpr
      simpa [IsRoot.def,f,eval_map,aeval_def] using he i hi
    · rw [Multiset.card_map,← Finset.card_def,hc,← hd]
      exact card_roots' _
  have hsp : f.Splits := splits_iff_card_roots.mpr (by
    rw [← hh,Multiset.card_map,← Finset.card_def,hc,hd])
  have hn : ∀ r ∈ f.roots, r ≠ 0 := by
    rw [← hh]
    intro r hr
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hr
    exact hz' i
  have hval : ∀ i : A, ∃ y : 𝓞 L, (y : L) = if i ∈ s then a.leadingCoeff * z i else 0 := by
    intro i
    by_cases hi : i ∈ s
    · exact ⟨⟨_,isIntegral_leadingCoeff_smul a (z i) (he i hi)⟩,by simp [hi,Algebra.smul_def]⟩
    exact ⟨0,by simp [hi]⟩
  choose y hy0 using hval
  have hy (i : A) (hi : i ∈ s) := (hy0 i).trans (if_pos hi)
  refine ⟨y,fun i hi => ?_,?_⟩
  · apply FaithfulSMul.algebraMap_injective (𝓞 L) L
    rw [map_mul,map_intCast]
    change (x i : L)*(y i : L) = _
    rw [hxi,hy i hi,mul_left_comm,inv_mul_cancel₀ (hz' i),mul_one]
  have hnext : f.nextCoeff = (a.nextCoeff : L) := by
    unfold nextCoeff
    rw [hd]
    split <;> simp [f,coeff_map]
  have ht := complex_trace_eq hsp hn
  have hlead : f.leadingCoeff = (a.leadingCoeff : L) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have hcoeff (k) : f.coeff k = (a.coeff k : L) := coeff_map ..
  rw [hcoeff,hnext,hlead,hcoeff,← hh,Multiset.map_map] at ht
  apply FaithfulSMul.algebraMap_injective (𝓞 L) L
  rw [map_intCast,map_mul,map_intCast,map_sum,T,Int.cast_sub,Int.cast_mul,Int.cast_mul,ht,mul_assoc]
  congr 1
  change (a.leadingCoeff : L) * (∑ i ∈ s, ((z i)⁻¹-z i)) = _
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [map_sub,map_mul,map_intCast]
  change _ = (a.leadingCoeff : L)*(x i : L)-(y i : L)
  rw [hxi,hy i hi,mul_sub]
end SunTrace
namespace SunTrace
open MulAction Finset
open scoped Classical
variable {G A K : Type} [Group G] [Fintype A] [MulAction G A] [Field K]
  {p : ℕ} [CharP K p]

lemma orbit_sum (s : Set A) (u : A → K)
    (hinv : ∀ (σ : G) (i : A), σ • i ∈ s ↔ i ∈ s)
    (hu : ∀ (σ : G) (i : A), u (σ • i) = u i)
    (hc : ∀ i ∈ s, u i ≠ 0 → p ∣ (orbit G i).ncard) :
    ∑ i ∈ s.toFinset, u i = 0 := by
  induction s using WellFounded.induction (measure (fun t : Set A => t.ncard)).wf with
  | h s ih =>
    rcases s.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · simp
    have hsub : orbit G a ⊆ s := by
      rintro _ ⟨σ,rfl⟩
      exact (hinv σ a).mpr ha
    have hlt : s \ orbit G a ⊂ s :=
      ⟨Set.sdiff_subset,fun h => (h ha).2 (mem_orbit_self _)⟩
    have h0 : ∑ i ∈ (orbit G a).toFinset, u i = 0 := by
      rw [sum_congr rfl (g := fun _ => u a) (by
        intro i hi
        obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hi
        exact hu σ a),sum_const,nsmul_eq_mul,← Set.ncard_eq_toFinset_card']
      by_cases hh : u a = 0
      · rw [hh,mul_zero]
      rw [(CharP.cast_eq_zero_iff K p _).mpr (hc a ha hh),zero_mul]
    have hs : (orbit G a).toFinset ⊆ s.toFinset := by simpa using hsub
    rw [← sum_sdiff hs,h0,add_zero]
    refine Eq.trans (sum_congr ?_ (fun i _ => rfl)) (ih _ (Set.ncard_lt_ncard hlt) ?_ (fun i hi => hc i hi.1))
    · ext;simp
    intro σ i
    have h : σ • i ∈ orbit G a ↔ i ∈ orbit G a := by
      rw [← orbit_eq_iff,orbit_smul,orbit_eq_iff]
    simp only [Set.mem_sdiff,hinv,h]
end SunTrace
namespace SunTrace
open SunNewton SunWindow Polynomial OeisA217785 SunResultantProof MulAction NumberField
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1

set_option maxHeartbeats 1400000 in
theorem local_dvd {n p : ℕ} {a : ℤ[X]} (ha : a ∣ polyS n)
    (hp : p.Prime) (hN : p ∣ n+1 ∨ p ∣ n+2) (hl : ¬ p ∣ a.leadingCoeff.natAbs) :
    p ∣ (T a).natAbs := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let A := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,_,hxi,he,hr,_⟩ := reciprocal_identified n
  obtain ⟨S,hcard,hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ ha)
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hcard
  have hn (i : A) : i.val ≠ 0 := by
    intro h
    have ht := (mem_rootSet.mp i.prop).2
    rw [h,SunTame.series_values n |>.1] at ht
    exact one_ne_zero ht
  have hz (i : A) (hi : i ∈ S) : x i ∉ Q :=
    misses a hl i.val (hn i) (hroot i hi) (x i) (hxi i)
  have ha0 : a ≠ 0 := by intro h;apply hl; simp [h]
  obtain ⟨y,hy,ht⟩ := data a ha0 S hcard (fun i : A => i.val) Subtype.val_injective hn hroot x hxi
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  let I := Q.inertia Gal(L/ℚ)
  let r (i : A) := q (x i)
  let u (i : A) := r i-(r i)⁻¹
  have hi (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hu (i : A) (his : i ∈ S) (hh : u i ≠ 0) : p ∣ (orbit I i).ncard := by
    apply away hN x he hr i (hz i his)
    intro hm
    have hr1 : r i = 1 := by
      have hx' := Ideal.Quotient.eq_zero_iff_mem.mpr hm
      rw [map_sub,map_one] at hx'
      exact (sub_eq_zero.mp hx').symm
    exact hh (by simp [u,hr1])
  have hsum : ∑ i ∈ S, u i = 0 := by
    have hs := orbit_sum (G := I) (p := p) (S : Set A) u (fun σ i => hstab σ.val i)
      (fun σ i => by simp only [u,hi]) hu
    simpa using hs
  have hq : (T a : K) = 0 := by
    have h := congrArg q ht
    rw [map_intCast,map_mul,map_sum] at h
    rw [h]
    suffices ∑ i ∈ S, q ((a.leadingCoeff : 𝓞 L)*x i-y i) = (a.leadingCoeff : K) * ∑ i ∈ S, u i by
      rw [this,hsum,mul_zero,mul_zero]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi' => ?_
    have hy' := congrArg q (hy i hi')
    rw [map_mul,map_intCast] at hy'
    have hne : q (x i) ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (hz i hi')
    unfold u r
    rw [map_sub,map_mul,map_intCast,mul_sub,← hy',mul_right_comm (q (x i)) (q (y i)) (q (x i))⁻¹,
      mul_inv_cancel₀ hne,one_mul]
  simpa using Int.natAbs_dvd_natAbs.mpr ((CharP.intCast_eq_zero_iff K p _).mp hq)
end SunTrace
namespace SunTrace
open Polynomial OeisA217785 SunResultantProof SunWindow
variable {n A B : ℕ}

lemma product_dvd {m t : ℕ} (h : ∀ p : ℕ, p.Prime → p ∣ m → p ∣ t) :
    (∏ p ∈ m.primeFactors, p) ∣ t := by
  apply Finset.prod_primes_dvd
  · exact fun p hp => (Nat.prime_of_mem_primeFactors hp).prime
  exact fun p hp => h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)

lemma trace_ne_zero {a b : ℤ[X]} (hn : 1 ≤ n) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1) :
    (T a).natAbs ≠ 0 := by
  intro ht
  have ht0 := Int.natAbs_eq_zero.mp ht
  have he := trace_sun hn
  rw [hab,trace_mul,ht0,mul_zero,zero_add] at he
  have h : a.leadingCoeff ∣ -((n:ℤ)+2) := by
    rw [← he,mul_assoc]
    exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have hd := Int.natAbs_dvd_natAbs.mpr h
  rw [Int.natAbs_neg,show (n:ℤ)+2 = ((n+2:ℕ):ℤ) by push_cast;rfl,Int.natAbs_natCast] at hd
  have h1 : a.leadingCoeff.natAbs ∣ n+1 := ⟨_,hAB.symm⟩
  have h2 := Nat.eq_one_of_dvd_one ((Nat.dvd_add_right h1).mp hd)
  omega

lemma two_bound (hn : 3 ≤ n) : (2:ℝ)⁻¹^(n+1)*(2*(n:ℝ)+3) ≤ 1 := by
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  induction n,hn using Nat.le_induction with
  | base => norm_num
  | succ n h ih =>
    rw [pow_succ,Nat.cast_add,Nat.cast_one]
    linarith

lemma necessary {a b : ℤ[X]} (hn : 1 ≤ n) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hb : 3 ≤ b.leadingCoeff.natAbs)
    (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1)
    (hc : a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs) :
    let A := a.leadingCoeff.natAbs
    let B := b.leadingCoeff.natAbs
    let R := (∏ p ∈ B.primeFactors, p) * ∏ p ∈ (n+2).primeFactors, p
    R ∣ (T a).natAbs ∧ 0 < (T a).natAbs ∧ (T a).natAbs < A^2 ∧
      ((T a).natAbs : ℝ) ≤ 3 * A * Real.log A := by
  intro A B R
  have had : a ∣ polyS n := ⟨b,hab⟩
  have hco : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hB : B ∣ n+1 := ⟨_,hAB.symm.trans (mul_comm ..)⟩
  have hA : A ∣ n+1 := ⟨_,hAB.symm⟩
  have hbm := hco.coprime_dvd_left hB
  have ham := hco.coprime_dvd_left hA
  have hr : R ∣ (T a).natAbs := by
    apply ((hbm.coprime_dvd_left (Nat.prod_primeFactors_dvd _)).coprime_dvd_right
      (Nat.prod_primeFactors_dvd _)).mul_dvd_of_dvd_of_dvd
    · apply product_dvd
      intro p hp hd
      exact local_dvd had hp (Or.inl (hd.trans hB)) (hp.coprime_iff_not_dvd.mp (hc.coprime_dvd_right hd).symm)
    · apply product_dvd
      intro p hp hd
      exact local_dvd had hp (Or.inr hd) (hp.coprime_iff_not_dvd.mp (ham.coprime_dvd_right hd).symm)
  have ht := Nat.pos_of_ne_zero (trace_ne_zero hn hab ha hAB)
  refine ⟨hr,ht,?_,?_⟩
  · have := trace_natAbs_le had
    unfold A
    omega
  have h3 : 3 ≤ n := by have := Nat.mul_le_mul ha hb;omega
  simpa only [show (1:ℝ)+2 = 3 by norm_num] using trace_natAbs_le_log had 2 (by norm_num) (two_bound h3)
end SunTrace
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}
open Finset

omit [IsGalois ℚ L] [NumberField L] hp in
lemma slope (hm : ¬ p ∣ m) (hx : x ∉ Q) (hy : x-y ∈ Q) :
    (∑ k ∈ range m, x^k * y^(m-1-k)) ∉ Q := by
  let f := Ideal.Quotient.mk Q
  have hx' : f x ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp hx
  have hm' : f m ≠ 0 := mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := p) Q).mp hm)
  intro h
  have h' : f (∑ k ∈ range m, x^k * y^(m-1-k)) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
  have he : f x = f y := Ideal.Quotient.eq.mpr hy
  simp only [map_sum,map_mul,map_pow,← he,geom_sum₂_self,← map_natCast f] at h'
  exact mul_ne_zero hm' (pow_ne_zero _ hx') h'
end SunLayer
namespace SunFull
open SunLayer SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w k j : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y : 𝓞 L}

omit [IsGalois ℚ L] [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p^k*m → x*((x^m)^(p^k)-1) = (p:𝓞 L)^k*m*(x-1)) ∧
    (n+2 = p^k*m → (x^m)^(p^k)-1 = (p:𝓞 L)^k*m*(x-1)) := by
  constructor <;> intro h <;> rw [← pow_mul,mul_comm m,← h,← Nat.cast_pow,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

omit [IsGalois ℚ L] in
lemma high_value (hN : n+1 = p^k*m ∨ n+2 = p^k*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) : (x^m)^(p^k)-1 ∈ Q^(k*Q.ramificationIdx ℤ) := by
  have h0 := over_ne p Q
  have hh := ((ram_exact (p := p) Q).pow h0 k).1
  have ht := Ideal.mul_mem_right (x-1) _ (Ideal.mul_mem_right (m:𝓞 L) _ hh)
  rcases hN with h|h
  · rw [← (SunFull.equations hr).1 h] at ht
    apply cancel h0 (unit hx)
    rw [zero_add]
    exact ht
  rw [(SunFull.equations hr).2 h]
  exact ht
end SunFull
end

/- Numeric -/
section
namespace SunGap
open Real

lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    log x ≤ log y + x / y - 1 := by
  have h := Real.log_le_sub_one_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne'] at h
  linarith

lemma log5 : 1.607 < log 5 ∧ log 5 < 1.613 := by
  have h1 := tangent (x := (2:ℝ)^4/3) (y := 5) (by positivity) (by norm_num)
  have h2 := tangent (x := 5) (y := (2:ℝ)^4/3) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

lemma log7 : 1.94 < log 7 ∧ log 7 < 1.948 := by
  have h1 := tangent (x := (3:ℝ)^3/2^2) (y := 7) (by positivity) (by norm_num)
  have h2 := tangent (x := 7) (y := (3:ℝ)^3/2^2) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h1 h2
  norm_num at h1 h2
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log_three_gt_d9,log_three_lt_d9]

lemma log11 : 2.39 < log 11 := by
  have h := tangent (x := (3:ℝ)^4/2^3) (y := 11) (by positivity) (by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow,Real.log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9,log_three_gt_d9]

lemma log10 : 2.30 < log 10 ∧ log 10 < 2.31 := by
  rw [show (10:ℝ)=2*5 by norm_num,Real.log_mul (by norm_num) (by norm_num)]
  constructor <;> linarith [log_two_gt_d9,log_two_lt_d9,log5.1,log5.2]

lemma logbig {N : ℝ} (hN : 10000 ≤ N) :
    9.2 < log N ∧ log (N+1) ≤ log N + 0.0001 ∧ 2*log (N+1) ≤ 0.0021*N ∧
    log (2*N+1) ≤ log N + 0.70 := by
  have h : 0 < N := by linarith
  have h10 := Real.log_le_log (by norm_num : (0:ℝ) < 10^4) (by linarith : (10:ℝ)^4 ≤ N)
  rw [Real.log_pow] at h10
  norm_num at h10
  have ht := tangent (y := 10000) (x := N+1) (by positivity) (by norm_num)
  rw [show (10000:ℝ)=10^4 by norm_num,Real.log_pow] at ht
  norm_num at ht
  have ht' := tangent (y := N) (x := N+1) (by positivity) h
  have h2 := tangent (y := 2*N) (x := 2*N+1) (by positivity) (by positivity)
  rw [Real.log_mul (by norm_num) h.ne'] at h2
  refine ⟨by linarith [log10.1],?_,by linarith [log10.2],?_⟩
  · have : (N+1)/N ≤ 1.0001 := (div_le_iff₀ h).mpr (by linarith)
    linarith
  · have : (2*N+1)/(2*N) ≤ 1.0001 := (div_le_iff₀ (by positivity)).mpr (by linarith)
    linarith [log_two_lt_d9]
end SunGap
end

/- Compare -/
section
namespace SunGap
open Real
variable {t x u r : ℝ}

noncomputable def G (t x : ℝ) := x*(t-log x-(t+0.70)*x)

lemma wide (ht : 9.2 ≤ t) (hx : 0.36 ≤ x) (hx' : x ≤ 0.5) :
    1.45 + 0.1*t < G t x := by
  have hx0 : 0 < x := by linarith
  have h := tangent hx0 (by norm_num : (0:ℝ)<1/2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  have hl : log x ≤ 2*x-1.69 := by linarith [log_two_gt_d9]
  have hp : 0 ≤ x*(1-x)-0.1 := by nlinarith
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hl hx0.le, mul_nonneg (sub_nonneg.mpr ht) hp,
    mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hx'),hx,hx']

lemma narrow (hx : 0 < x) (t : ℝ) :
    (t+0.70)*x*(1-x)+1.68*x-4*x^2 ≤ G t x := by
  have h := tangent hx (by norm_num : (0:ℝ)<1/2^2)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one,Real.log_pow] at h
  norm_num at h
  have hl : log x ≤ 4*x-2.38 := by linarith [log_two_gt_d9]
  unfold G
  linarith only [mul_le_mul_of_nonneg_left hl hx.le]

lemma substantial (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 2.39 ≤ (t+0.70)*x) :
    1.50 + 0.2*((t+0.70)*x) < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.24
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 0.8-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 0.8-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

lemma medium (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 1.94 ≤ (t+0.70)*x) : 1.66 < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.19
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

lemma modest (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.36)
    (hu : 1.60 ≤ (t+0.70)*x) : 1.26 < G t x := by
  have hl := narrow hx t
  by_cases h : x ≤ 0.16
  · have hp := mul_le_mul_of_nonneg_right hu (by linarith : 0 ≤ 1-x)
    linarith only [hl,hp,mul_nonneg hx.le (sub_nonneg.mpr h),h,hx]
  have h' : 9.9*x ≤ (t+0.70)*x := by nlinarith
  have hp := mul_le_mul_of_nonneg_right h' (by linarith : 0 ≤ 1-x)
  linarith only [hl,hp,mul_nonneg (sub_nonneg.mpr (le_of_not_ge h)) (sub_nonneg.mpr hx'),hx',h]

lemma incompatible {A : ℕ} (ht : 9.2 ≤ t) (hx : 0 < x) (hx' : x ≤ 0.5)
    (ha : 5 ≤ A) (hu : log A ≤ (t+0.70)*x)
    (hl : G t x ≤ r+0.0021) (hr : r ≤ 1.44+0.1*(t+0.0001))
    (hr' : r ≤ 1.44+0.1*(2*log A+0.51))
    (h6 : A ≤ 6 → r ≤ 1.25) (h10 : A ≤ 10 → r ≤ 1.65) : False := by
  rcases le_total 0.36 x with h|h
  · linarith [wide ht h hx']
  by_cases hh : A ≤ 6
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 5) (by exact_mod_cast ha : (5:ℝ) ≤ A)
    linarith [modest ht hx h (by linarith [log5.1]),h6 hh]
  by_cases hs : A ≤ 10
  · have hm := Real.log_le_log (by norm_num : (0:ℝ) < 7)
      (by exact_mod_cast (by omega : 7 ≤ A) : (7:ℝ) ≤ A)
    linarith [medium ht hx h (by linarith [log7.1]),h10 hs]
  have hm := Real.log_le_log (by norm_num : (0:ℝ) < 11)
    (by exact_mod_cast (by omega : 11 ≤ A) : (11:ℝ) ≤ A)
  linarith [substantial ht hx h (by linarith [log11])]
end SunGap
end

/- Cost -/
section
namespace SunGap
open Real Finset
variable {R p : ℕ}

noncomputable def price (p : ℕ) : ℝ := log p / (p-1 : ℝ)

lemma price_bound (hp : Nat.Prime p) :
    price p ≤ 0.1*log p +
      (if p=2 then 0.625 else 0) + (if p=3 then 0.44 else 0) +
      (if p=5 then 0.242 else 0) + (if p=7 then 0.130 else 0) := by
  unfold price
  by_cases h : p < 11
  · have he : p=2 ∨ p=3 ∨ p=5 ∨ p=7 := by
      interval_cases p <;> first | omega | norm_num at hp
    rcases he with rfl|rfl|rfl|rfl <;> norm_num <;>
      linarith [log_two_lt_d9,log_three_lt_d9,log5.2,log7.2]
  have h11 : (11:ℝ) ≤ p := by exact_mod_cast (by omega : 11 ≤ p)
  rw [if_neg (by omega : p≠2),if_neg (by omega : p≠3),if_neg (by omega : p≠5),
    if_neg (by omega : p≠7),add_zero,add_zero,add_zero,add_zero,div_le_iff₀ (by linarith)]
  nlinarith [log_nonneg (by linarith : (1:ℝ) ≤ p)]

lemma price_tiny (hp : Nat.Prime p) :
    price p ≤ 0.405 + (if p=2 then 0.289 else 0) + (if p=3 then 0.145 else 0) := by
  unfold price
  by_cases h : p < 5
  · have he : p=2 ∨ p=3 := by interval_cases p <;> first | omega | norm_num at hp
    rcases he with rfl|rfl <;> norm_num <;> linarith [log_two_lt_d9,log_three_lt_d9]
  have h5 : (5:ℝ) ≤ p := by exact_mod_cast (by omega : 5 ≤ p)
  rw [if_neg (by omega : p≠2),if_neg (by omega : p≠3),add_zero,add_zero,div_le_iff₀ (by linarith)]
  linarith [tangent (by linarith : 0 < (p:ℝ)) (by norm_num : (0:ℝ) < 5),log5.2]

lemma single (s : Finset ℕ) (k : ℕ) {c : ℝ} (hc : 0 ≤ c) :
    (∑ p ∈ s, if p=k then c else 0) ≤ c := by
  rw [sum_ite_eq']
  split <;> first | assumption | simp

lemma prices (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, price p) ≤ 1.44+0.1*log (∏ p ∈ s, p : ℕ) := by
  have h := sum_le_sum (s := s) (fun p h => price_bound (hp p h))
  simp only [sum_add_distrib,← mul_sum] at h
  rw [Nat.cast_prod,Real.log_prod (fun p h => by exact_mod_cast (hp p h).ne_zero)]
  linarith only [h,single s 2 (by norm_num : (0:ℝ) ≤ 0.625),
    single s 3 (by norm_num : (0:ℝ) ≤ 0.44),single s 5 (by norm_num : (0:ℝ) ≤ 0.242),
    single s 7 (by norm_num : (0:ℝ) ≤ 0.130)]

lemma tiny (s : Finset ℕ) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, price p) ≤ 0.405*s.card+0.434 := by
  have h := sum_le_sum (s := s) (fun p h => price_tiny (hp p h))
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul] at h
  linarith only [h,single s 2 (by norm_num : (0:ℝ) ≤ 0.289),
    single s 3 (by norm_num : (0:ℝ) ≤ 0.145)]

lemma sum_cost {N : ℕ} (h : ∀ p ∈ R.primeFactors, R.factorization p * (p-1) ≤ N) :
    log R ≤ (∑ p ∈ R.primeFactors, price p) * N := by
  rw [log_nat_eq_sum_factorization,Finsupp.sum,Finset.sum_mul]
  refine sum_le_sum fun p hp => ?_
  have h2 := (Nat.mem_primeFactors.mp hp).1.two_le
  have hh : (R.factorization p : ℝ) * ((p:ℝ)-1) ≤ N := by
    rw [← Nat.cast_one (R := ℝ),← Nat.cast_sub (by omega : 1 ≤ p)]
    exact_mod_cast h p hp
  have h2' : (2:ℝ) ≤ p := by exact_mod_cast h2
  rw [price,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
  nlinarith only [mul_le_mul_of_nonneg_left hh (log_nonneg (by linarith : 1 ≤ (p:ℝ)))]

set_option maxHeartbeats 6000000 in
lemma counts {q : ℕ} (hq : q < 210) :
    q.primeFactors.card ≤ 3 ∧ (q < 30 → q.primeFactors.card ≤ 2) := by
  have h : ∀ i : Fin 210, i.val.primeFactors.card ≤ 3 ∧
      (i.val < 30 → i.val.primeFactors.card ≤ 2) := by decide +kernel
  exact h ⟨q,hq⟩
end SunGap
end

/- Radical -/
section
namespace SunGap
open Finset Real
variable {A B M R W : ℕ}

def rad (n : ℕ) := ∏ p ∈ n.primeFactors, p

lemma rad_pos (n : ℕ) : 0 < rad n :=
  Finset.prod_pos fun _ h => (Nat.prime_of_mem_primeFactors h).pos

lemma rad_set (n : ℕ) : (rad n).primeFactors = n.primeFactors :=
  Nat.primeFactors_prod fun _ h => Nat.prime_of_mem_primeFactors h

lemma dvd_rad {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (hd : p ∣ n) : p ∣ rad n :=
  dvd_prod_of_mem (fun p => p) (Nat.mem_primeFactors.mpr ⟨hp,hd,hn.ne'⟩)

lemma rad_square (hw : 0 < W) (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ W) :
    rad R ^ 2 ∣ W := by
  have hrad : Squarefree (rad R) := by
    refine squarefree_prod_of_pairwise_isCoprime ?_ (fun p h => (Nat.prime_of_mem_primeFactors h).squarefree)
    intro p hp q hq hne
    change IsRelPrime p q
    rw [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne
  have hpos := rad_pos R
  rw [Nat.factorization_le_iff_dvd (by positivity : rad R ^ 2 ≠ 0) hw.ne' |>.symm]
  rw [Nat.factorization_pow]
  intro p
  simp only [Finsupp.coe_smul,Pi.smul_apply,smul_eq_mul]
  by_cases hp : p ∈ R.primeFactors
  · have hg := ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hw.ne').mp (hsq p hp)
    have := hrad.natFactorization_le_one p
    omega
  have hz : (rad R).factorization p = 0 := by
    by_contra hh
    have h : p ∈ (rad R).primeFactors := Finsupp.mem_support_iff.mpr hh
    exact hp (rad_set _ ▸ h)
  simp [hz]

lemma two_bounds (ha : 0 < A) (hb : 0 < B) (hm : 0 < M)
    (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ A*B*M) :
    rad R ^ 2 ≤ A*B*M ∧ rad R ^ 2 ≤ A*(rad B*rad M)^2 ∧
    (Squarefree A → rad R ≤ rad B*rad M) := by
  have h (p : ℕ) (hp : p ∈ R.primeFactors) : p^2 ∣ A ∨ p ∣ rad B*rad M := by
    have hpr := Nat.prime_of_mem_primeFactors hp
    by_cases hd : p ∣ B*M
    · right
      rcases hpr.dvd_mul.mp hd with h|h
      · exact dvd_mul_of_dvd_left (dvd_rad hpr hb h) _
      exact dvd_mul_of_dvd_right (dvd_rad hpr hm h) _
    have hh := hsq p hp
    rw [mul_assoc] at hh
    exact Or.inl (((hpr.coprime_iff_not_dvd.mpr hd).pow_left 2).dvd_of_dvd_mul_right hh)
  have hbp := rad_pos B
  have hmp := rad_pos M
  refine ⟨Nat.le_of_dvd (by positivity) (rad_square (by positivity) hsq),
    Nat.le_of_dvd (by positivity) (rad_square (by positivity) ?_),?_⟩
  · intro p hp
    rcases h p hp with h|h
    · exact dvd_mul_of_dvd_left h _
    exact dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd h 2) _
  intro hs
  apply Nat.le_of_dvd (by positivity)
  refine prod_primes_dvd _ (fun p hp => (Nat.prime_of_mem_primeFactors hp).prime) ?_
  intro p hp
  exact (h p hp).resolve_left fun hd => (Nat.squarefree_iff_prime_squarefree.mp hs p
    (Nat.prime_of_mem_primeFactors hp)) (by rwa [← sq])

lemma four (ha : 3 ≤ A) (hb : 3 ≤ B) (hm : 3 ≤ M) (hab : A.Coprime B)
    (ham : A.Coprime M) (hbm : B.Coprime M)
    (hr : ((rad B*rad M : ℕ) : ℝ) ≤ 2.25*A*log A) : 5 ≤ A := by
  let p := B.minFac
  let q := M.minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hq : q.Prime := Nat.minFac_prime (by omega)
  have hp' : p ∣ B := Nat.minFac_dvd _
  have hq' : q ∣ M := Nat.minFac_dvd _
  have hne := (Nat.coprime_primes hp hq).mp ((hbm.coprime_dvd_left hp').coprime_dvd_right hq')
  have hpr := Nat.le_of_dvd (rad_pos B) (dvd_rad hp (by omega) hp')
  have hqr := Nat.le_of_dvd (rad_pos M) (dvd_rad hq (by omega) hq')
  have ht : ((p*q:ℕ):ℝ) ≤ 2.25*A*log A := le_trans (by exact_mod_cast Nat.mul_le_mul hpr hqr) hr
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hpA := hp.coprime_iff_not_dvd.mp (hab.coprime_dvd_right hp').symm
  have hqA := hq.coprime_iff_not_dvd.mp (ham.coprime_dvd_right hq').symm
  by_contra! h
  have ht' (k : ℕ) (hk : 2.25*A*log A < k) : p*q < k := by exact_mod_cast lt_of_le_of_lt ht hk
  rcases (by omega : A=3 ∨ A=4) with rfl|rfl
  · have hl := ht' 10 (by norm_num;linarith [log_three_lt_d9])
    have f (r : ℕ) (h : r.Prime) (hd : ¬ r ∣ 3) : r = 2 ∨ 5 ≤ r := by
      by_cases he : r ≤ 4
      · interval_cases r <;> first | omega | (exfalso; revert h; decide)
      omega
    rcases f p hp hpA with hP|hP <;> rcases f q hq hqA with hQ|hQ <;> first | omega | nlinarith
  have hl := ht' 15 (by
    norm_num
    rw [show (4:ℝ) = 2^2 by norm_num, log_pow]
    norm_num
    linarith [log_two_lt_d9])
  have f (r : ℕ) (h : r.Prime) (hd : ¬ r ∣ 4) : r = 3 ∨ 5 ≤ r := by
    by_cases he : r ≤ 4
    · interval_cases r <;> first | omega | (exfalso; revert h; decide)
    omega
  rcases f p hp hpA with hP|hP <;> rcases f q hq hqA with hQ|hQ <;> first | omega | nlinarith
end SunGap
end

/- Budget -/
section
namespace SunGap
open Real Finset
variable {A B M N R : ℕ}

lemma logQ {V : ℕ} (hA : 5 ≤ A) (hV : 0 < V)
    (ht : (V:ℝ) ≤ 2.25*A*log A) (h : rad R ^ 2 ≤ A*V^2) :
    log (rad R) ≤ 2*log A + 0.51 := by
  have hA' : 0 < (A:ℝ) := by positivity
  have hpos : 0 < log A := Real.log_pos (by exact_mod_cast (by omega : 1 < A))
  have hq : 0 < (rad R : ℝ) := by exact_mod_cast rad_pos R
  have hh := Real.log_le_log (sq_pos_of_pos hq) (by exact_mod_cast h :
    (rad R : ℝ)^2 ≤ (A:ℝ)*V^2)
  rw [Real.log_pow, Real.log_mul hA'.ne' (by positivity), Real.log_pow] at hh
  norm_num at hh
  have hV' := Real.log_le_log (by positivity) ht
  rw [Real.log_mul (by positivity) hpos.ne',Real.log_mul (by norm_num) hA'.ne'] at hV'
  have h225 : log 2.25 = 2*log 3 - 2*log 2 := by
    rw [show (2.25:ℝ) = 3^2/2^2 by norm_num,Real.log_div (by norm_num) (by norm_num),
      Real.log_pow,Real.log_pow]
    norm_num
  linarith [tangent hpos (by norm_num : (0:ℝ) < 2),log_three_lt_d9,log_two_gt_d9]

lemma smallQ {V : ℕ} (hA : 5 ≤ A)
    (ht : (V:ℝ) ≤ 2.25*A*log A) (h : rad R ^ 2 ≤ A*V^2)
    (hs : Squarefree A → rad R ≤ V) :
    (A ≤ 6 → rad R < 30) ∧ (A ≤ 10 → rad R < 210) := by
  constructor
  · intro ha
    have hv : (V:ℝ) < 30 := by
      have hh : log A ≤ 2 := by
        have hle := Real.log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast ha : (A:ℝ) ≤ 6)
        rw [show (6:ℝ) = 2*3 by norm_num,Real.log_mul (by norm_num) (by norm_num)] at hle
        linarith [log_two_lt_d9,log_three_lt_d9]
      have ha' : (A:ℝ) ≤ 6 := by exact_mod_cast ha
      nlinarith
    exact lt_of_le_of_lt (hs (by interval_cases A <;> (rw [Nat.squarefree_iff_nodup_primeFactorsList (by decide)];decide +kernel))) (by exact_mod_cast hv)
  intro ha
  have hh := Real.log_le_log (by positivity : 0 < (A:ℝ)) (by exact_mod_cast ha : (A:ℝ) ≤ 10)
  have ha' : (A:ℝ) ≤ 10 := by exact_mod_cast ha
  have hv : V ≤ 52 := by
    have : (V:ℝ) < 53 := by nlinarith [log10.2]
    exact Nat.le_of_lt_succ (by exact_mod_cast this : V < 53)
  have hh' := h.trans (Nat.mul_le_mul ha (Nat.pow_le_pow_left hv 2))
  nlinarith

set_option maxHeartbeats 900000 in
lemma budget (hn : 10000 ≤ N) (ha : 3 ≤ A) (hb : 3 ≤ B) (hab : A.Coprime B) (he : A*B=N)
    (hm : M=N+1)
    (ht : ((rad B*rad M : ℕ) : ℝ) ≤ 2.25*A*log A)
    (hsq : ∀ p ∈ R.primeFactors, p^2 ∣ N*M)
    (hv : ∀ p ∈ R.primeFactors, R.factorization p * (p-1) ≤ N)
    (x : ℝ) (hx : 0 < x) (hx' : x ≤ 0.5) (hu : log A ≤ (log N+0.70)*x)
    (hl : G (log N) x * N ≤ log R + 2*log M) : False := by
  have hN : 0 < N := by omega
  have hp : (0:ℝ) < N := by positivity
  have hm' : 3 ≤ M := by omega
  have hco : N.Coprime M := by rw [hm];exact Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have ham := hco.coprime_dvd_left (show A ∣ N by rw [← he];exact dvd_mul_right _ _)
  have hbm := hco.coprime_dvd_left (show B ∣ N by rw [← he];exact dvd_mul_left _ _)
  have h5 := four ha hb hm' hab ham hbm ht
  obtain ⟨h1,h2,h3⟩ := two_bounds (R := R) (by omega : 0 < A) (by omega : 0 < B)
    (by omega : 0 < M) (by rw [he];exact hsq)
  rw [he] at h1
  have hs := smallQ h5 ht h2 h3
  have hq := logQ h5 (Nat.mul_pos (rad_pos _) (rad_pos _)) ht h2
  have hq' : rad R ≤ M := by nlinarith
  have hlog := Real.log_le_log (by exact_mod_cast rad_pos R : (0:ℝ) < rad R)
    (by exact_mod_cast hq' : (rad R:ℝ) ≤ M)
  have hfc := fun p (h : p ∈ R.primeFactors) => Nat.prime_of_mem_primeFactors h
  have hcost := prices _ hfc
  have htiny := tiny _ hfc
  change _ ≤ 1.44+0.1*log (rad R) at hcost
  obtain ⟨ht0,hM,hM',_⟩ := logbig (by exact_mod_cast hn : (10000:ℝ) ≤ N)
  have hM0 : log (M:ℝ) = log ((N:ℝ)+1) := by rw [hm,Nat.cast_add,Nat.cast_one]
  rw [← hM0] at hM hM'
  refine incompatible (r := ∑ p ∈ R.primeFactors, price p) ht0.le hx hx' h5 hu ?_ ?_ ?_ ?_ ?_
  · apply le_of_mul_le_mul_right _ hp
    linarith only [hl,hM',sum_cost hv]
  · linarith only [hcost,hlog,hM]
  · linarith only [hcost,hq]
  · intro h
    have hc := (counts (hs.2 (by omega))).2 (hs.1 h)
    rw [rad_set] at hc
    have hh : (R.primeFactors.card:ℝ) ≤ 2 := by exact_mod_cast hc
    linarith
  intro h
  have hc := (counts (hs.2 h)).1
  rw [rad_set] at hc
  have hh : (R.primeFactors.card:ℝ) ≤ 3 := by exact_mod_cast hc
  linarith
end SunGap
end

/- Column -/
section
namespace SunGap
open Matrix Real Finset
open scoped ComplexOrder
variable {d : ℕ}

lemma mean (hd : 0 < d) (f : Fin d → ℝ) (hf : ∀ i, 0 ≤ f i)
    (ht : ∑ i, f i ≤ (d:ℝ)^2) : ∏ i, f i ≤ (d:ℝ)^d := by
  have hd' : (0:ℝ) < d := by positivity
  have hi (i : Fin d) : f i ≤ exp (f i / d - 1)*d := by
    rw [← div_le_iff₀ hd']
    linarith [add_one_le_exp (f i / d - 1)]
  calc
    _ ≤ ∏ i : Fin d, exp (f i / d - 1)*d :=
      prod_le_prod (fun i _ => hf i) (fun i _ => hi i)
    _ = exp ((∑ i, f i) / d - d)*d^d := by
      rw [prod_mul_distrib,← exp_sum,sum_sub_distrib,← sum_div,sum_const,prod_const,card_univ,
        Fintype.card_fin,nsmul_eq_mul,mul_one]
    _ ≤ (d:ℝ)^d := by
      have ht' : (∑ i, f i) / d ≤ (d:ℝ) := (div_le_iff₀ hd').mpr (by rwa [← sq])
      exact mul_le_of_le_one_left (by positivity) (exp_le_one_iff.mpr (by linarith))

lemma column (hd : 0 < d) (V : Matrix (Fin d) (Fin d) ℂ) (hv : ∀ i j, ‖V i j‖ ≤ 1) :
    ‖V.det‖ ^ 2 ≤ (d:ℝ)^d := by
  have h := posSemidef_conjTranspose_mul_self V
  let f := h.isHermitian.eigenvalues
  have he : ‖V.det‖^2 = ∏ i, f i := by
    apply Complex.ofReal_injective
    rw [Complex.ofReal_prod,Complex.ofReal_pow,← Complex.conj_mul']
    have hd := h.isHermitian.det_eq_prod_eigenvalues
    rw [det_mul,det_conjTranspose] at hd
    exact hd
  rw [he]
  apply mean hd f h.eigenvalues_nonneg
  have ht : ∑ i, f i = ∑ i, ∑ j, ‖V j i‖^2 := by
    apply Complex.ofReal_injective
    simp only [Complex.ofReal_sum,Complex.ofReal_pow,← Complex.conj_mul']
    have ht := h.isHermitian.trace_eq_sum_eigenvalues
    simp only [Matrix.trace,diag_apply,Matrix.mul_apply,conjTranspose_apply] at ht
    exact ht.symm
  rw [ht]
  calc
    _ ≤ ∑ _i : Fin d, ∑ _j : Fin d, (1:ℝ) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        pow_le_one₀ (norm_nonneg _) (hv j i)
    _ = _ := by simp [sq]

lemma disk (hd : 0 < d) (v : Fin d → ℂ) {t : ℝ} (ht : 0 < t)
    (hv : ∀ i, ‖v i‖ ≤ t) : ‖(vandermonde v).det‖ ^ 2 ≤ (d:ℝ)^d * t^(d*(d-1)) := by
  let u (i) := v i / (t:ℂ)
  have he : vandermonde v = vandermonde u * diagonal (fun j : Fin d => (t:ℂ)^j.val) := by
    ext i j
    rw [mul_diagonal,vandermonde_apply,vandermonde_apply,← mul_pow]
    unfold u
    rw [div_mul_cancel₀ _ (by exact_mod_cast ht.ne')]
  have hu (i j) : ‖vandermonde u i j‖ ≤ 1 := by
    rw [vandermonde_apply,norm_pow]
    apply pow_le_one₀ (norm_nonneg _)
    unfold u
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,div_le_one ht]
    exact hv i
  rw [he,det_mul,det_diagonal,prod_pow_eq_pow_sum,norm_mul,norm_pow,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos ht,mul_pow,← pow_mul,← sum_range_id_mul_two]
  rw [← Finset.sum_range (f := fun k => k)]
  exact mul_le_mul_of_nonneg_right (column hd _ hu) (by positivity)
end SunGap
end

/- Energy -/
section
namespace SunGap
open Real Matrix
variable {d N M A R : ℕ}

noncomputable def radius (N : ℕ) := exp ((log N + 0.70) / N)

lemma bound_root (hn : 10000 ≤ N) (z : ℂ)
    (hz : z^(N+1) = ((N:ℂ)+1)*z - N) : ‖z‖ ≤ radius N := by
  have hp : (0:ℝ)<N := by positivity
  obtain ⟨ht,_,_,hl⟩ := logbig (by exact_mod_cast hn : (10000:ℝ) ≤ N)
  by_cases h : ‖z‖ ≤ 1
  · exact h.trans (one_le_exp_iff.mpr (div_nonneg (by linarith) hp.le))
  have hz' := norm_sub_le (((N:ℂ)+1)*z) (N:ℂ)
  rw [← hz,norm_pow,pow_succ,norm_mul,show (N:ℂ)+1=((N+1:ℕ):ℂ) by push_cast;rfl,
    Complex.norm_natCast,Complex.norm_natCast,Nat.cast_add,Nat.cast_one] at hz'
  have hu : ‖z‖^N ≤ 2*N+1 := by
    apply le_of_mul_le_mul_right _ (by linarith : 0 < ‖z‖)
    nlinarith
  apply le_of_not_gt
  intro hg
  have hh := pow_lt_pow_left₀ hg (le_of_lt (exp_pos _)) (by omega : N≠0)
  unfold radius at hh
  rw [← exp_nat_mul,mul_div_cancel₀ _ hp.ne'] at hh
  exact (not_lt_of_ge (exp_le_exp.mpr hl)) (by rw [exp_log (by positivity)];exact hh.trans_le hu)

lemma log_radius : log (radius N) = (log N+0.70)/N := log_exp _

set_option maxHeartbeats 900000 in
lemma energy (hn : 0 < N) (hm : M=N+1) (ha : 0 < A) (hd : 0 < d) (hr : 0 < R)
    (hu : (A:ℝ) ≤ radius N ^ d)
    (h : ((M:ℝ)*N)^d ≤ (A:ℝ)*((M:ℝ)*N)*R*((d:ℝ)^d * radius N ^ (d*(d-1)))) :
    log A ≤ (log N+0.70)*((d:ℝ)/N) ∧
    G (log N) ((d:ℝ)/N) * N ≤ log R + 2*log M := by
  have hmp : 0 < M := by omega
  have hp : (0:ℝ)<N := by positivity
  have ht : 0 < radius N := exp_pos _
  have hlu := log_le_log (by positivity) hu
  rw [log_pow,log_radius] at hlu
  refine ⟨by convert hlu using 1;ring,?_⟩
  have hl := log_le_log (by positivity) h
  rw [log_pow, log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (by positivity) (by positivity),log_pow,log_pow,log_radius,Nat.cast_mul,Nat.cast_sub hd,Nat.cast_one] at hl
  have hnm := log_le_log hp (by exact_mod_cast (by omega : N ≤ M) : (N:ℝ) ≤ M)
  have hG : G (log N) ((d:ℝ)/N) * N =
      d*(2*log N - log d - d*((log N+0.70)/N)) := by
    unfold G
    rw [log_div (by positivity) hp.ne']
    field_simp
    ring
  rw [hG]
  linarith only [hlu,hl,hnm,mul_le_mul_of_nonneg_left hnm (Nat.cast_nonneg (α := ℝ) d)]

lemma tighter (n : ℕ) (hn : 10000 ≤ n+1) :
    (1.25:ℝ)⁻¹^(n+1)*(2*(n:ℝ)+3) ≤ 1 := by
  rw [inv_pow,inv_mul_le_iff₀ (by positivity),mul_one]
  suffices he : ∀ k : ℕ, 30 ≤ k → 2*(k:ℝ)+3 ≤ (1.25:ℝ)^(k+1) from he n (by omega)
  intro k hk
  induction k,hk using Nat.le_induction with
  | base => norm_num
  | succ k h ih =>
    have h30 : (30:ℝ) ≤ k := by exact_mod_cast h
    rw [pow_succ]
    push_cast
    linarith
end SunGap
end

/- Cross -/
section
namespace SunGap
open NumberField Finset MulAction
open scoped Classical
variable {L I : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype I] [MulAction Gal(L/ℚ) I] {s : Finset I} {x : I → 𝓞 L}

noncomputable def cross {R : Type} [CommRing R] (x : I → R) (s : Finset I) :=
  ∏ i ∈ s, ∏ j ∈ sᶜ, (x i-x j)

def Stable (L : Type) [Field L] [NumberField L] [MulAction Gal(L/ℚ) I] (s : Finset I) :=
  ∀ (σ : Gal(L/ℚ)) i, σ • i ∈ s ↔ i ∈ s

omit [IsGalois ℚ L] in
lemma Stable.compl (hs : Stable L s) : Stable L sᶜ := by
  intro σ i
  rw [mem_compl,mem_compl,hs]

omit [Fintype I] in
lemma integer (hs : Stable L s) (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i) :
    ∃ z : ℤ, ∏ i ∈ s, x i = (z : 𝓞 L) := by
  let : IsGaloisGroup Gal(L/ℚ) ℤ (𝓞 L) :=
    IsGaloisGroup.of_isFractionRing _ _ _ ℚ L
  have h (σ : Gal(L/ℚ)) : σ • ∏ i ∈ s, x i = ∏ i ∈ s, x i := by
    rw [smul_prod']
    exact prod_equiv (toPerm σ) (fun i => (hs σ i).symm) (fun i _ => (he σ i).symm)
  obtain ⟨z,hz⟩ := Algebra.IsInvariant.isInvariant (A := ℤ) _ h
  exact ⟨z,by rw [← hz];simp⟩

lemma resultant (hs : Stable L s) (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i) :
    ∃ z : ℤ, cross x s = (z : 𝓞 L) := by
  apply integer hs (x := fun i => ∏ j ∈ sᶜ, (x i-x j))
  intro σ i
  rw [smul_prod']
  symm
  exact prod_equiv (toPerm σ) (fun j => (hs.compl σ j).symm)
    (fun j _ => by change σ • (x i-x j) = x (σ • i)-x (σ • j);rw [he,he,smul_sub])

omit [NumberField L] [IsGalois ℚ L] [MulAction Gal(L/ℚ) I] in
lemma cross_ne (hx : Function.Injective x) (s : Finset I) : cross x s ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro i hi
  apply prod_ne_zero_iff.mpr
  intro j hj
  exact sub_ne_zero.mpr (hx.ne (by rintro rfl;exact mem_compl.mp hj hi))

lemma at_one {n : ℕ} (hs : Stable L s)
    (he : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L)) :
    ∃ z : ℤ, (∏ i ∈ s, (1-x i)) = (z:𝓞 L) ∧ z.natAbs ≤ (n+2)*(n+1) := by
  have h (σ : Gal(L/ℚ)) (i : I) : 1-x (σ • i) = σ • (1-x i) := by rw [he,smul_sub,smul_one]
  obtain ⟨z,hz⟩ := integer (x := fun i => 1-x i) hs h
  obtain ⟨w,hw⟩ := integer (x := fun i => 1-x i) hs.compl h
  rw [← prod_mul_prod_compl s,hz,hw] at ho
  have ht : 2*(z*w) = ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by exact_mod_cast ho
  refine ⟨z,hz,Nat.le_of_dvd (by positivity) ?_⟩
  have hd : z ∣ ((n+1 : ℕ) : ℤ)*((n+2 : ℕ) : ℤ) := by
    rw [← ht];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  rw [mul_comm]
  simpa only [Int.natAbs_mul,Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd
end SunGap
end

/- Inner -/
section
namespace SunGap
open Finset Matrix
open scoped Classical
variable {I : Type} [Fintype I] {n d : ℕ} {s : Finset I}

omit [Fintype I] in
lemma internal (hc : s.card = d) (hd : 0 < d) {t : ℝ} (ht : 0 < t) (v : I → ℂ)
    (hv : ∀ i, ‖v i‖ ≤ t) :
    ‖∏ i ∈ s, ∏ j ∈ s.erase i, (v i - v j)‖ ≤ (d:ℝ)^d*t^(d*(d-1)) := by
  let e := (Fintype.equivFinOfCardEq ((Fintype.card_coe s).trans hc)).symm
  let r (i : Fin d) := v (e i)
  have h : ∏ i : Fin d, ∏ j ∈ ({i}ᶜ : Finset (Fin d)), (r i-r j) =
       ∏ i ∈ s, ∏ j ∈ s.erase i, (v i-v j) := by
    refine prod_bij (fun i _ => (e i).val) (fun i _ => (e i).prop)
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ ?_
    · intro i hi
      exact ⟨e.symm ⟨i,hi⟩,mem_univ _,congrArg Subtype.val (e.apply_symm_apply _)⟩
    intro i _
    refine prod_bij (fun j _ => (e j).val) ?_
      (fun _ _ _ _ he => e.injective (Subtype.ext he)) ?_ (fun _ _ => rfl)
    · intro j hj
      have hne : j ≠ i := by simpa using hj
      exact mem_erase.mpr ⟨fun he => hne (e.injective (Subtype.ext he)),(e j).prop⟩
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have he : e.symm ⟨j,hj⟩ ≠ i := fun ht => hne (by rw [← ht,e.apply_symm_apply])
    exact ⟨_,by simpa using he,congrArg Subtype.val (e.apply_symm_apply _)⟩
  have hh := congrArg norm (SunSign.vandermonde_square r)
  rw [norm_pow,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,h] at hh
  rw [← hh]
  exact disk hd r ht (fun i => hv (e i))

lemma derivative_product (hc : Fintype.card I = n) (v : I → ℂ)
    (hx : Function.Injective v) (hu : ∀ i, v i ≠ 1)
    (hr : ∀ i, v i ^ (n+2) = (((n+1 : ℕ) : ℂ)+1)*v i - ((n+1 : ℕ) : ℂ))
    (s : Finset I) :
    (((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ))^s.card =
    ‖∏ i ∈ s, v i‖ * ‖∏ i ∈ s, (1-v i)‖ * ‖cross v s‖ *
    ‖∏ i ∈ s, ∏ j ∈ s.erase i, (v i-v j)‖ := by
  have ht (i : I) (hi : i ∈ s) :
      ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ) = ‖v i‖*‖1-v i‖ *
        ‖∏ j ∈ sᶜ, (v i-v j)‖ * ‖∏ j ∈ s.erase i, (v i-v j)‖ := by
    have h := congrArg norm (SunTower.identity hc v hx hu hr i)
    have hu' : univ.erase i = sᶜ ∪ s.erase i := by
      ext j
      by_cases hj : j = i
      · simp [hj,hi]
      by_cases h : j ∈ s <;> simp [hj,h]
    have hdis : Disjoint sᶜ (s.erase i) := disjoint_left.mpr (fun j hj h =>
      mem_compl.mp hj (mem_erase.mp h).2)
    rw [hu',prod_union hdis,norm_mul,norm_mul,norm_mul,Complex.norm_natCast,Nat.cast_mul,
      norm_sub_rev (v i) 1,← mul_assoc] at h
    exact h.symm
  unfold cross
  rw [← prod_const,norm_prod,norm_prod,norm_prod,norm_prod,← prod_mul_distrib,
    ← prod_mul_distrib,← prod_mul_distrib]
  exact prod_congr rfl ht
end SunGap
end

/- Height -/
section
namespace SunGap
open NumberField Polynomial OeisA217785 Finset
open scoped Classical
variable {L I : Type} [Field L] [NumberField L]

lemma abs_cast (z : ℤ) : ‖(z:ℂ)‖ = (z.natAbs:ℝ) := by
  rw [Complex.norm_intCast,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]

def emb (φ : L →ₐ[ℚ] ℂ) : 𝓞 L →+* ℂ :=
  φ.toRingHom.comp (algebraMap (𝓞 L) L)

lemma emb_inj (φ : L →ₐ[ℚ] ℂ) : Function.Injective (emb φ) :=
  φ.injective.comp RingOfIntegers.coe_injective

lemma height (φ : L →ₐ[ℚ] ℂ) {a : ℤ[X]} (ha : a ≠ 0) (hu : IsUnit (a.coeff 0))
    (s : Finset I) (hc : s.card = a.natDegree)
    (z : I → L) (hz : Function.Injective z)
    (h : ∀ i ∈ s, aeval (z i) (a.map (Int.castRingHom ℚ)) = 0)
    (x : I → 𝓞 L) (hxi : ∀ i, (x i : L) = (z i)⁻¹) :
    ‖∏ i ∈ s, emb φ (x i)‖ = (a.leadingCoeff.natAbs:ℝ) := by
  have he (i : I) (hi : i ∈ s) : aeval (z i) a = 0 := by
    have hh := h i hi
    rwa [aeval_def,eval₂_map,show (algebraMap ℚ L).comp (Int.castRingHom ℚ) =
      Int.castRingHom L by ext;simp] at hh
  let f := a.map (Int.castRingHom L)
  have hf : f ≠ 0 := (Polynomial.map_ne_zero_iff Int.cast_injective).mpr ha
  have hd : f.natDegree = a.natDegree := natDegree_map_eq_of_injective Int.cast_injective a
  have hh : s.val.map z = f.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset (Multiset.Nodup.map hz s.nodup)).mpr
      intro u hu
      obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp hu
      apply (mem_roots hf).mpr
      simpa [IsRoot.def,f,eval_map,aeval_def] using he i hi
    · rw [Multiset.card_map,← Finset.card_def,hc,← hd]
      exact card_roots' _
  have hsp : f.Splits := splits_iff_card_roots.mpr (by
    rw [← hh,Multiset.card_map,← Finset.card_def,hc,hd])
  have hlead : f.leadingCoeff = (a.leadingCoeff : L) :=
    leadingCoeff_map_of_injective Int.cast_injective a
  have hcoeff (k) : f.coeff k = (a.coeff k : L) := coeff_map ..
  have hp := hsp.coeff_zero_eq_leadingCoeff_mul_prod_roots
  rw [hcoeff,hlead,← hh,show (s.val.map z).prod = ∏ i ∈ s, z i from rfl] at hp
  have ht := congrArg norm (congrArg φ hp)
  have h0 : ‖(a.coeff 0 : ℂ)‖ = 1 := by
    rcases Int.isUnit_iff.mp hu with h|h <;> simp [h]
  rw [map_intCast,h0,map_mul,map_mul,map_intCast,map_pow,map_neg,map_one,norm_mul,norm_mul,
    norm_pow,norm_neg,norm_one,one_pow,one_mul,abs_cast] at ht
  have hprod : (∏ i ∈ s, emb φ (x i)) = (φ (∏ i ∈ s, z i))⁻¹ := by
    rw [map_prod,← prod_inv_distrib]
    refine prod_congr rfl fun i _ => ?_
    change φ (x i : L) = _
    rw [hxi,map_inv₀]
  rw [hprod,norm_inv]
  exact (eq_inv_of_mul_eq_one_left ht.symm).symm
end SunGap
end

/- Measure -/
section
namespace SunGap
open Real NumberField Polynomial Finset OeisA217785
open scoped Classical
variable {I L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  [Fintype I] [MulAction Gal(L/ℚ) I] {n A : ℕ} {s : Finset I} {x : I → 𝓞 L}

set_option maxHeartbeats 1000000 in
theorem lower (φ : L →ₐ[ℚ] ℂ) (hs : Stable L s)
    (hc : Fintype.card I = n) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : I), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ho : 2 * (∏ i, (1 - x i)) = ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L))
    (hn : 10000 ≤ n+1) (hd : 0 < s.card) (ha : 0 < A)
    (ha' : ‖∏ i ∈ s, emb φ (x i)‖ = (A:ℝ))
    (z : ℤ) (hz : cross x s = (z : 𝓞 L)) :
    log A ≤ (log ((n+1:ℕ):ℝ)+0.70)*((s.card:ℝ)/((n+1:ℕ):ℝ)) ∧
    G (log ((n+1:ℕ):ℝ)) ((s.card:ℝ)/((n+1:ℕ):ℝ)) * ((n+1:ℕ):ℝ) ≤
      log z.natAbs + 2*log ((n+2:ℕ):ℝ) := by
  let v := emb φ ∘ x
  have hv (i : I) : v i ^ (n+2) = (((n+1 : ℕ) : ℂ)+1)*v i - ((n+1 : ℕ) : ℂ) := by
    simpa only [v,Function.comp_apply,map_pow,map_sub,map_mul,map_add,map_natCast,map_one]
      using congrArg (emb φ) (hr i)
  have hv' (i) : v i ≠ 1 := fun h => hu i ((emb_inj φ) (h.trans (map_one _).symm))
  have hb (i) := bound_root hn _ (hv i)
  have hw : ‖∏ i ∈ s, (1 - v i)‖ ≤ ((n+2:ℕ):ℝ)*((n+1:ℕ):ℝ) := by
    obtain ⟨w,hw,hw'⟩ := at_one hs he ho
    have h := congrArg (emb φ) hw
    simp only [map_prod,map_sub,map_one,map_intCast] at h
    unfold v
    simp only [Function.comp_apply,h,abs_cast]
    exact_mod_cast hw'
  have hcr : ‖cross v s‖ = (z.natAbs : ℝ) := by
    have h := congrArg (emb φ) hz
    simp only [cross,map_prod,map_sub,map_intCast] at h
    exact (congrArg norm h).trans (abs_cast z)
  have hz' : 0 < z.natAbs := Int.natAbs_pos.mpr fun h =>
    cross_ne hx s (by rw [hz,h,Int.cast_zero])
  apply energy (by positivity) rfl ha hd hz'
  · rw [← ha',norm_prod,← prod_const]
    exact prod_le_prod (fun _ _ => norm_nonneg _) (fun i _ => hb i)
  rw [derivative_product hc v ((emb_inj φ).comp hx) hv' hv s,hcr]
  change ‖∏ i ∈ s, emb φ (x i)‖ * _ * _ * _ ≤ _
  rw [ha']
  exact mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw
    (Nat.cast_nonneg _)) (Nat.cast_nonneg _)) (internal rfl hd (exp_pos _) v hb)
    (norm_nonneg _) (by positivity)
end SunGap
end

/- Exclude -/
section
namespace SunGap
open Real NumberField Polynomial Finset OeisA217785 SunWindow SunResultantProof
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open scoped Classical

def Local : Prop :=
  ∀ (n : ℕ) (I L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype I] [MulAction Gal(L/ℚ) I], Fintype.card I = n →
    ∀ (x : I → 𝓞 L), Function.Injective x → (∀ i, x i ≠ 1) →
    (∀ (σ : Gal(L/ℚ)) (i : I), x (σ • i) = σ • x i) →
    (∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) →
    ∀ (s : Finset I), Stable L s → ∀ z : ℤ, cross x s = (z : 𝓞 L) →
    ∀ p ∈ z.natAbs.primeFactors, p^2 ∣ (n+1)*(n+2) ∧ z.natAbs.factorization p * (p-1) ≤ n+1

lemma trace_limit {n : ℕ} {a b : ℤ[X]} (hn : 10000 ≤ n+1) (hab : polyS n = a*b)
    (ha : 3 ≤ a.leadingCoeff.natAbs) (hb : 3 ≤ b.leadingCoeff.natAbs)
    (hAB : a.leadingCoeff.natAbs*b.leadingCoeff.natAbs = n+1)
    (hc : a.leadingCoeff.natAbs.Coprime b.leadingCoeff.natAbs) :
    ((rad b.leadingCoeff.natAbs*rad (n+2):ℕ):ℝ) ≤ 2.25*a.leadingCoeff.natAbs*log a.leadingCoeff.natAbs := by
  obtain ⟨hd,hpos,_⟩ := SunTrace.necessary (by omega) hab ha hb hAB hc
  have h := Nat.le_of_dvd hpos hd
  have hl := SunTrace.trace_natAbs_le_log (a := a) (n := n) ⟨b,hab⟩ 1.25 (by norm_num) (tighter n hn)
  rw [show (1:ℝ)+1.25 = 2.25 by norm_num] at hl
  exact le_trans (by exact_mod_cast h) hl

set_option maxHeartbeats 2200000 in
theorem exclude (hlocal : Local) {n : ℕ} (hn : 10000 ≤ n+1) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  by_contra h
  obtain ⟨a,b,hab,ha,hdeg⟩ := SunShift.factor_pair (by omega : 1 ≤ n) h
  obtain ⟨hA,hB,hAB,hc,_⟩ := constraints n a b hab ha (ha.trans_le hdeg)
  have ht := trace_limit hn hab hA hB hAB hc
  let f := (polyS n).map (Int.castRingHom ℚ)
  let L := f.SplittingField
  let I := f.rootSet L
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let φ : L →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨x,hx,hxi,he,hr,ho⟩ := reciprocal_identified n
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (sunDegree n)
  have hcard : Fintype.card I = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  have hu (i : I) : x i ≠ 1 := by
    intro hi
    have hh : ∏ i, (1-x i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [hh,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h0 : (polyS n).coeff 0 = 1 := by simp [polyS,finsetSum_coeff,coeff_X_pow]
  have hu0 : IsUnit (a.coeff 0) := isUnit_of_dvd_one
    ⟨b.coeff 0, by simpa [hab, coeff_mul] using h0.symm⟩
  have ha0 : a ≠ 0 := fun h => by simp [h] at ha
  have hb0 : b ≠ 0 := fun h => by simp [h] at hdeg;omega
  obtain ⟨s,hc',hroot,hstab⟩ := divisor_set hs (Polynomial.map_dvd _ (show a ∣ polyS n from ⟨b,hab⟩))
  rw [natDegree_map_eq_of_injective Int.cast_injective] at hc'
  have hh := height φ ha0 hu0 s hc' (fun i : I => i.val) Subtype.val_injective hroot x hxi
  have hs' : Stable L s := hstab
  obtain ⟨z,hz⟩ := resultant hs' he
  have hv := hlocal n I L hcard x hx hu he hr s hs' z hz
  obtain ⟨hl,hg⟩ := lower φ hs' hcard hx hu he hr ho hn (by omega)
    (by omega : 0 < a.leadingCoeff.natAbs) hh z hz
  have hsum := sunDegree n
  rw [hab,natDegree_mul ha0 hb0] at hsum
  refine budget hn hA hB hc hAB rfl ht (R := z.natAbs)
    (fun p h => (hv p h).1) (fun p h => (hv p h).2) _ ?_ ?_ hl hg
  · exact div_pos (by exact_mod_cast (by omega : 0 < s.card)) (by positivity)
  rw [div_le_iff₀ (by positivity)]
  have hle : 2*(s.card:ℝ) ≤ ((n+1:ℕ):ℝ) := by exact_mod_cast (by omega : 2*s.card ≤ n+1)
  linarith
end SunGap
end

/- Knot -/
section
namespace SunPacket
open SunNewton
variable {p a i j k M : ℕ}

def size (p i : ℕ) := if i=0 then 0 else p^i

def span (p i : ℕ) := if i=0 then p else p^i*(p-1)

lemma step (hp : 2 ≤ p) (i : ℕ) : size p (i+1) = size p i + span p i := by
  by_cases h : i=0
  · simp [h,size,span]
  simp only [size,span,if_neg h,if_neg (Nat.succ_ne_zero i),pow_succ,Nat.mul_sub,mul_one]
  have h : p^i ≤ p^i*p := Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma span_pos (hp : 2 ≤ p) (j : ℕ) : 0 < span p j := by
  unfold span
  split
  · omega
  have : 0 < p-1 := by omega
  positivity

lemma mono (hp : 2 ≤ p) (h : i ≤ j) : span p i ≤ span p j := by
  unfold span
  by_cases hi : i=0
  · rw [if_pos hi]
    split
    · exact le_rfl
    exact le_trans (Nat.le_self_pow (by omega) _) (Nat.le_mul_of_pos_right _ (by omega))
  rw [if_neg hi,if_neg (by omega : j ≠ 0)]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) h)

lemma size_mono (hp : 2 ≤ p) : StrictMono (size p) := by
  apply strictMono_nat_of_lt_succ
  intro i
  rw [step hp]
  exact Nat.lt_add_of_pos_right (span_pos hp i)

lemma strict (hp : 2 ≤ p) (hj : 0 < j ∨ 2 < p) : span p j < span p (j+1) := by
  by_cases hz : j=0
  · simp [hz,span]
    exact lt_mul_of_one_lt_right (by omega) (by omega)
  rw [span,span,if_neg hz,if_neg (by omega : j+1 ≠ 0)]
  exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by omega) (by omega)) (by omega)

lemma left (hp : 2 ≤ p) (hj : j < a) (hi : i ≤ j+1) :
    (a-(j+1))*span p j+size p (j+1) ≤ (a-i)*span p j+size p i := by
  induction hi using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ i h ih =>
    rw [step hp i] at ih
    have h1 := mono hp (show i ≤ j by omega)
    rw [show a-i=a-(i+1)+1 by omega,add_mul,one_mul]
    omega

lemma right (hp : 2 ≤ p) (_hj : j < a) (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    (hi : j+1 < i) (hia : i ≤ a) :
    (a-(j+1))*span p j+size p (j+1) < (a-i)*span p j+size p i := by
  have hs := strict hp (show 0 < j ∨ 2 < p by omega)
  induction i,hi using Nat.le_induction with
  | base =>
    rw [step hp (j+1),show a-(j+1) = (a-(j+1+1))+1 by omega,add_mul,one_mul]
    rw [Nat.succ_eq_add_one]
    omega
  | succ i hi ih =>
    specialize ih (by omega)
    rw [step hp i]
    rw [show a-i = a-(i+1)+1 by omega,add_mul,one_mul] at ih
    have := mono hp (show j ≤ i by omega)
    omega

lemma vertex (hp : p.Prime) (ha : (M*(M-1)).factorization p = a) (hj : j < a)
    (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    {t : ℕ} (h : (k ≤ 1 → a ≤ t) ∧ (2 ≤ k → (M.choose k).factorization p ≤ t)) (hk : k ≤ M) :
    (a-(j+1))*span p j+p^(j+1) ≤ t*span p j+k ∧
    (p^(j+1) < k → (a-(j+1))*span p j+p^(j+1) < t*span p j+k) := by
  obtain ⟨i,hi,hi',hi''⟩ : ∃ i ≤ a, size p i ≤ k ∧ a-i ≤ t := by
    by_cases h2 : 2 ≤ k
    · obtain ⟨i,hi,hk,ht⟩ := dominates hp h2 hk
      rw [ha] at hi ht
      refine ⟨i,hi,?_,ht.trans (h.2 h2)⟩
      unfold size node at *
      split_ifs at * <;> omega
    exact ⟨0,by omega,by simp [size],by simpa using h.1 (by omega)⟩
  have h1 := Nat.mul_le_mul_right (span p j) hi''
  rw [← show size p (j+1) = p^(j+1) by simp [size]]
  rcases le_or_gt i (j+1) with h'|h'
  · have h2 := left hp.two_le hj h'
    have h3 := (size_mono hp.two_le).monotone h'
    by_cases he : i = j+1
    · subst i;omega
    have h4 := (size_mono hp.two_le) (lt_of_le_of_ne h' he)
    omega
  have h2 := right hp.two_le hj hj' h' hi
  omega
end SunPacket
end

/- Threshold -/
section
namespace SunPacket
open SunNewton Finset Polynomial
open scoped Classical
variable {I R : Type} [Fintype I] [CommRing R] [IsDedekindDomain R]
  {Q : Ideal R} [Q.IsMaximal] {M p a j e : ℕ}

lemma threshold (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card I = M)
    (hp : p.Prime) (hM : 2 ≤ M) (ha : (M*(M-1)).factorization p = a) (hj : j < a)
    (hj' : 0 < j ∨ 2 < p ∨ j+1=a)
    (x : I → R) (w : I → ℕ) (hw : ∀ i, Exact Q (x i) (w i))
    (hlo : ∀ k ≤ M, ∀ v, Exact Q ((∏ i, (X+C (x i))).coeff k) v →
      (k ≤ 1 → a*e ≤ v) ∧ (2 ≤ k → (M.choose k).factorization p*e ≤ v))
    (hv : Exact Q ((∏ i, (X+C (x i))).coeff (p^(j+1))) ((a-(j+1))*e))
    (s : Finset I) (hs : ∀ i, i ∈ s ↔ span p j * w i < e) :
    sᶜ.card = p^(j+1) ∧ (∑ i ∈ s, w i) = (a-(j+1))*e := by
  let b := p^(j+1)
  have ht : b ≤ M := split_bound hp hM (by rw [ha];exact hj)
  let k := Fintype.card I - s.card
  have hk : k ≤ M := hc ▸ Nat.sub_le _ _
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (ht.trans_eq hc.symm) hv
  have hc' := hlo k hk _ hv'
  let t := if k ≤ 1 then a else (M.choose k).factorization p
  have ht0 : t*e ≤ ∑ i ∈ s, w i := by
    unfold t
    split
    · exact hc'.1 (by assumption)
    exact hc'.2 (by omega)
  have hdom := vertex hp ha hj hj' (t := t)
    ⟨fun h => by simp [t,h],fun h => by simp [t,show ¬k ≤ 1 by omega]⟩ hk
  have his : (t*span p j+k)*e ≤ span p j*(∑ i ∈ s, w i) + k*e := by
    rw [add_mul,mul_right_comm t,mul_comm (t*e)]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ht0) _
  have hr : ((a-(j+1))*span p j+b)*e = span p j*((a-(j+1))*e)+b*e := by ring
  have hcard : k = b := by
    rcases lt_trichotomy k b with h|h|h
    · have hlt := lt_of_le_of_lt his (ht'.2 h)
      rw [← hr] at hlt
      exact ((Nat.mul_le_mul_right e hdom.1).not_gt hlt).elim
    · exact h
    have hle := his.trans ht'.1
    rw [← hr] at hle
    exact (hle.not_gt (Nat.mul_lt_mul_of_pos_right (hdom.2 h) he)).elim
  rw [card_compl]
  refine ⟨hcard,?_⟩
  change Exact Q _ (∑ i ∈ s, w i) at hv'
  rw [show Fintype.card I - s.card = p^(j+1) from hcard] at hv'
  exact hv'.unique hv
end SunPacket
end

/- Center -/
section
namespace SunPacket
open NumberField Finset SunNewton
variable {L : Type} [Field L] [NumberField L] {p m a n e : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {x y : 𝓞 L}

omit hp in
lemma exponents (hp : p.Prime) (hm : ¬p ∣ m) (a : ℕ) :
    ∃ u t : ℕ, p^(a+1)*u = m*t+1 := by
  have hm0 : 0 < m := Nat.pos_of_ne_zero (fun h => hm (h.symm ▸ dvd_zero _))
  have hpc := (hp.coprime_iff_not_dvd.mpr hm).pow_left (a+1)
  obtain ⟨b,hb⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.totient_pos.mpr hm0).ne'
  have hv : (p^(a+1))^m.totient ≡ 1 [MOD m] := Nat.ModEq.pow_totient hpc
  have h1 : 1 ≤ (p^(a+1))^m.totient :=
    (Nat.one_le_pow _ _ (Nat.pow_pos hp.pos))
  obtain ⟨t,ht⟩ := (Nat.modEq_iff_dvd' h1).mp hv.symm
  refine ⟨(p^(a+1))^b,t,?_⟩
  rw [hb,pow_succ'] at ht h1
  omega

omit [NumberField L] hp hQ in
lemma lift_power (he : 0 < e) (h : y-1 ∈ Q^e) : y^p-1 ∈ Q^(e+1) := by
  let f := Ideal.Quotient.mk Q
  have hy : Ideal.Quotient.mk Q y = 1 := by
    rw [← map_one f]
    exact Ideal.Quotient.eq.mpr (Ideal.pow_le_self he.ne' h)
  have hs : ∑ k ∈ range p, y^k ∈ Q := by
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    rw [map_sum]
    simp only [map_pow,hy,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one,← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  rw [← geom_sum_mul,pow_succ' Q]
  exact Ideal.mul_mem_mul hs h

omit [NumberField L] in
lemma lift_center (hm : ¬p ∣ m) (ha : 0 < a) (he : 0 < e)
    (h : (x^m)^(p^a)-1 ∈ Q^(a*e)) :
    ∃ c : 𝓞 L, c-x ∈ Q ∧ c^m-1 ∈ Q^(a*e+1) := by
  have hx : x^m-1 ∈ Q := by
    let K := 𝓞 L ⧸ Q
    let f := Ideal.Quotient.mk Q
    let : CharP K p := (CharP.charP_iff_prime_eq_zero hp.out).mpr (by
      rw [← map_natCast (Ideal.Quotient.mk Q)]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _)))
    apply hQ.isPrime.mem_of_pow_mem (p^a)
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : f ((x^m)^(p^a)-1) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.pow_le_self (by positivity) h)
    rw [map_sub,map_pow,map_one] at hh
    change f _ = _
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,hh]
  obtain ⟨u,t,ht⟩ := exponents hp.out hm a
  refine ⟨x^(p^(a+1)*u),?_,?_⟩
  · rw [ht,pow_succ,pow_mul,← sub_one_mul]
    apply Ideal.mul_mem_right
    simpa using Q.mem_of_dvd (sub_dvd_pow_sub_pow (x^m) 1 t) hx
  have h' := lift_power (p := p) (by positivity) h
  rw [← pow_mul,mul_comm _ m,pow_mul x,pow_mul (x^m),pow_succ p,pow_mul (x^m)]
  simpa using (Q^(a*e+1)).mem_of_dvd (sub_dvd_pow_sub_pow (((x^m)^(p^a))^p) 1 u) h'
end SunPacket
end

/- Taylor -/
section
namespace SunPacket
open NumberField Polynomial SunNewton Finset
variable {L : Type} [Field L] [NumberField L] {p m a n e k : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c : 𝓞 L}

lemma values (hm : ¬p ∣ m) (he : Q.ramificationIdx ℤ = e)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hc : 1-c ∉ Q) (ht : c^m-1 ∈ Q^(a*e+1)) :
    Exact Q (c^(n+2)+(((n+1:ℕ):𝓞 L)-((n+2:ℕ):𝓞 L)*c)) (a*e) ∧
    ((n+2:ℕ):𝓞 L)*(c^(n+1)-1) ∈ Q^(a*e) := by
  have h0 := over_ne p Q
  have hb := ((ram_exact (p := p) Q).pow h0 a).mul
    (unit (mt (under_nat (p := p) Q).mp hm)) h0
  rw [he,add_zero,← Nat.cast_pow,← Nat.cast_mul] at hb
  have h := hb.mul (unit hc) h0
  rw [add_zero] at h
  have hd : c^(p^a*m)-1 ∈ Q^(a*e+1) := by
    rw [mul_comm (p^a),pow_mul]
    simpa using (Q^(a*e+1)).mem_of_dvd (sub_dvd_pow_sub_pow (c^m) 1 (p^a)) ht
  rcases hN with hn|hn <;> rw [← hn] at h hd hb
  · refine ⟨?_,Ideal.mul_mem_left _ _ (Ideal.pow_le_pow_right (Nat.le_succ _) hd)⟩
    convert h.add_hi (Ideal.mul_mem_left _ c hd) using 1
    rw [pow_succ c (n+1)]
    push_cast
    ring
  refine ⟨?_,Ideal.mul_mem_right _ _ hb.1⟩
  convert h.add_hi hd using 1
  push_cast
  ring

def aug {A R : Type} [One R] (x : A → R) : Option (Option A) → R
  | some (some i) => x i
  | _ => 1
variable {A R : Type} [Fintype A] [CommRing R] [IsDomain R]

lemma taylor (hd : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (c : R) :
    ∏ i, (X+C (c-aug x i)) =
    (X+C c)^(n+2)+(C ((n+1:ℕ):R)-C ((n+2:ℕ):R)*(X+C c)) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C c)) (SunResidue.sparse_factor hd x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  rw [← h,Fintype.prod_option,Fintype.prod_option]
  simp only [aug,map_sub,map_one,← add_sub_assoc]
  ring

lemma coeffs (hc : c ∉ Q) (he : Q.ramificationIdx ℤ = e)
    (h : ((n+2:ℕ):𝓞 L)*(c^(n+1)-1) ∈ Q^(a*e)) :
    let f : (𝓞 L)[X] := (X+C c)^(n+2)+(C ((n+1:ℕ):𝓞 L)-C ((n+2:ℕ):𝓞 L)*(X+C c))
    f.coeff 1 ∈ Q^(a*e) ∧ ∀ k, 2 ≤ k → k ≤ n+2 →
      Exact Q (f.coeff k) (((n+2).choose k).factorization p*e) := by
  dsimp only
  constructor
  · rw [coeff_add,coeff_X_add_C_pow,coeff_sub,coeff_C,coeff_C_mul,coeff_add,coeff_X,coeff_C]
    simp only [Nat.choose_one_right,if_true,if_neg (by decide : (1:ℕ) ≠ 0),add_zero,mul_one,
      show n+2-1=n+1 by omega]
    convert h using 1
    ring
  intro k hk hk'
  rw [coeff_add,coeff_X_add_C_pow,coeff_sub,coeff_C,coeff_C_mul,coeff_add,coeff_X,coeff_C]
  simp only [if_neg (by omega : k ≠ 0),if_neg (by omega : 1 ≠ k),add_zero,mul_zero,sub_zero]
  have h0 := over_ne p Q
  have ht := ((unit hc).pow h0 (n+2-k)).mul
    (nat_exact (p := p) Q (Nat.choose_pos hk').ne') h0
  rwa [mul_zero,zero_add,he] at ht
end SunPacket
end

/- Shells -/
section
namespace SunPacket
open NumberField Polynomial SunNewton Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {p m a n e k : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c : 𝓞 L} {A : Type} [Fintype A]

def near (b e : ℕ) (v : A → ℕ) := univ.filter (fun i => e ≤ b*v i)

set_option maxHeartbeats 1300000 in
lemma shells (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : Q.ramificationIdx ℤ = e) (h0e : 0 < e)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hc : 1-c ∉ Q) (hc0 : c ∉ Q)
    (ht : c^m-1 ∈ Q^(a*e+1)) :
    ∃ v : A → ℕ, (∀ i, Exact Q (c-x i) (v i)) ∧ (∑ i, v i) = a*e ∧
      ∀ j < a, 0 < j ∨ 2 < p ∨ j+1 = a →
      (near (span p j) e v).card = p^(j+1) ∧
      ∑ i ∈ near (span p j) e v, v i = (j+1)*e := by
  obtain ⟨hval,hl⟩ := values hm he hN hc ht
  let d := fun i => c-aug x i
  let w := fun i => ord Q (d i)
  have hh : Exact Q (∏ i, d i) (a*e) := by
    have h := congrArg (eval (0:𝓞 L)) (taylor hd x hx hu hr c)
    simp only [eval_prod,eval_add,eval_X,eval_C,zero_add,eval_pow,eval_mul,eval_sub] at h
    unfold d
    rw [h]
    exact hval
  have hw (i) : Exact Q (d i) (w i) := by
    apply exact_ord
    intro hz
    exact hh.2 (by rw [prod_eq_zero (mem_univ i) hz]; exact Ideal.zero_mem _)
  have h0 := over_ne p Q
  have hsum := (exact_prod h0 d w hw univ).unique hh
  have h1 : c-1 ∉ Q := fun h => hc (by simpa using Q.neg_mem h)
  let v := fun i => ord Q (c-x i)
  have hsum' : (∑ i, v i) = a*e := by
    rw [Fintype.sum_option,Fintype.sum_option] at hsum
    simpa only [w,d,aug,(unit h1).eq,zero_add] using hsum
  refine ⟨v,fun i => hw (some (some i)),hsum',?_⟩
  intro j hj hj'
  have hp' := hp.out
  have hc' : Fintype.card (Option (Option A)) = n+2 := by simp [hd]
  have hl' := coeffs (p := p) hc0 he hl
  have hlo : ∀ k ≤ n+2, ∀ t, Exact Q ((∏ i, (X+C (d i))).coeff k) t →
      (k ≤ 1 → a*e ≤ t) ∧ (2 ≤ k → ((n+2).choose k).factorization p*e ≤ t) := by
    intro k hk t hg
    constructor
    · intro hk'
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hk' with rfl|rfl
      · rw [coeff_zero_eq_eval_zero,eval_prod] at hg
        simp only [eval_add,eval_X,eval_C,zero_add] at hg
        exact (hh.unique hg).le
      unfold d at hg
      rw [taylor hd x hx hu hr] at hg
      exact le_of_not_gt fun h => hg.2 (Ideal.pow_le_pow_right h hl'.1)
    intro hk'
    unfold d at hg
    rw [taylor hd x hx hu hr] at hg
    exact ((hl'.2 k hk' hk).unique hg).le
  have hm2 : 2 ≤ n+2 := by omega
  have hj'' : j+1 ≤ ((n+2)*(n+2-1)).factorization p := ha.symm ▸ hj
  have hv : Exact Q ((∏ i, (X+C (d i))).coeff (p^(j+1))) ((a-(j+1))*e) := by
    unfold d
    rw [taylor hd x hx hu hr]
    have h := choose_node hp' (by omega : 1 ≤ j+1) hm2 (split_pow hp' hm2 hj'')
    rw [ha] at h
    rw [show a-(j+1) = ((n+2).choose (p^(j+1))).factorization p by omega]
    exact hl'.2 _ (hp'.two_le.trans (Nat.le_self_pow (by omega) _)) (split_bound hp' hm2 hj'')
  let S := near (span p j) e w
  obtain ⟨hcard,hs⟩ := threshold h0 h0e hc' hp' hm2 ha hj hj' d w hw hlo hv Sᶜ
    (by simp [S,near])
  have hcard : S.card = p^(j+1) := by
    convert hcard using 2
    ext i; simp

  have hsub := sum_add_sum_compl S w
  rw [hsum,hs,Nat.sub_mul] at hsub
  have hh' : (∑ i ∈ S, w i) = (j+1)*e := by
    have : (j+1)*e ≤ a*e := Nat.mul_le_mul_right e hj
    omega
  have hEq : S = (near (span p j) e v).image (fun i => some (some i)) := by
    have hmem (k) : k ∈ S ↔ e ≤ span p j*w k := (mem_filter.trans (and_iff_right (mem_univ k)))
    ext i
    rcases i with _|(_|i) <;> simp [hmem,near,w,d,aug,v,(unit h1).eq,h0e.not_ge]
  have hi : Function.Injective (fun i : A => some (some i)) := by simp [Function.Injective]
  rw [hEq,card_image_of_injective _ hi] at hcard
  rw [hEq,sum_image hi.injOn] at hh'
  exact ⟨hcard,hh'⟩
end SunPacket
end

/- RingCount -/
section
namespace SunPacket
open Finset
open scoped Classical
variable {A : Type} [Fintype A] {p b e a : ℕ} {v : A → ℕ}

omit [Fintype A] in
lemma boundary {S T : Finset A} (ht : T ⊆ S)
    (h : ∀ i ∈ S, e ≤ b*v i)
    (heq : b*(∑ i ∈ S, v i) = b*(∑ i ∈ T, v i)+(S.card-T.card)*e) :
    ∀ i ∈ S \ T, b*v i = e := by
  have hsum := sum_sdiff ht (f := v)
  have hs : ∑ i ∈ S \ T, b*v i = ∑ _ ∈ S \ T, e := by
    rw [← mul_sum,sum_const,smul_eq_mul,card_sdiff_of_subset ht]
    rw [← hsum,mul_add] at heq
    omega
  intro i hi
  apply le_antisymm _ (h _ (mem_sdiff.mp hi).1)
  by_contra! hh
  exact (sum_lt_sum (fun j hj => h j (mem_sdiff.mp hj).1) ⟨i,hi,hh⟩).ne hs.symm

lemma inside {i : A} (hv : 0 < v i) (h : (∑ i, v i) = a*e)
    (hs : (∑ i ∈ near b e v, v i) = a*e) : i ∈ near b e v := by
  by_contra hi
  have hc := sum_add_sum_compl (near b e v) v
  have hl := single_le_sum (f := v) (fun j _ => Nat.zero_le _) (mem_compl.mpr hi)
  omega

lemma annulus (hp : 2 ≤ p) (ha : 0 < a) (_he : 0 < e)
    (h : (∑ i, v i) = a*e)
    (hs : ∀ j < a, 0 < j ∨ 2 < p ∨ j+1 = a →
      (near (span p j) e v).card = p^(j+1) ∧
      ∑ i ∈ near (span p j) e v, v i = (j+1)*e)
    (i : A) (hi : 0 < v i) :
    ∃ j < a, ∃ T : Finset A, let S := near (span p j) e v
      T ⊆ S ∧ i ∈ S \ T ∧ (∀ k ∈ S \ T, span p j*v k = e) ∧
      (∀ k ∈ T, v i < v k) ∧ T.card*(p-1) ≤ span p j ∧
      (T.Nonempty → 1 < a) ∧
      ((S \ T).card = span p j ∨ (p = 2 ∧ 1 < a ∧ 2*v i = e ∧ T = ∅)) := by
  have hex : ∃ j < a, (0 < j ∨ 2 < p ∨ j+1 = a) ∧ i ∈ near (span p j) e v := by
    refine ⟨a-1,by omega,by omega,inside hi h ?_⟩
    simpa only [Nat.sub_add_cancel ha] using (hs (a-1) (by omega) (by omega)).2
  let j := Nat.find hex
  obtain ⟨hj,hj',hij⟩ : j < a ∧ (0 < j ∨ 2 < p ∨ j+1 = a) ∧
      i ∈ near (span p j) e v := Nat.find_spec hex
  let S := near (span p j) e v
  have hS (k) (hk : k ∈ S) : e ≤ span p j*v k := (mem_filter.mp hk).2
  obtain ⟨hc,hw⟩ := hs j hj hj'
  change S.card = _ at hc
  change (∑ i ∈ S, v i) = _ at hw
  refine ⟨j,hj,?_⟩
  by_cases hbot : j = 0 ∨ (p = 2 ∧ j = 1)
  · have heq : span p j*(∑ k ∈ S, v k) = span p j*(∑ k ∈ (∅ : Finset A), v k) +
        (S.card-(∅ : Finset A).card)*e := by
      rw [hw,hc]
      rcases hbot with hh|⟨hp,hh⟩
      · simp [span,hh]
      · simp [span,hh,hp];ring
    have hB := boundary (empty_subset S) hS heq
    have hi' : i ∈ S \ ∅ := by simpa using hij
    refine ⟨∅,empty_subset S,hi',hB,by simp,by simp,by simp,?_⟩
    rcases hbot with hj|⟨hp,hj0⟩
    · left; simp [S,hj,span] at hc ⊢; exact hc
    right
    exact ⟨hp,by omega,by simpa [span,hp,hj0] using hB i hi',rfl⟩
  let T := near (span p (j-1)) e v
  have hj0 : 0 < j := by omega
  have hj1 : j-1+1 = j := by omega
  have hh := strict hp (show 0 < j-1 ∨ 2 < p by omega)
  rw [hj1] at hh
  obtain ⟨hc',hw'⟩ := hs (j-1) (by omega) (by omega)
  rw [hj1] at hc' hw'
  change T.card = _ at hc'
  change (∑ k ∈ T, v k) = _ at hw'
  have ht : T ⊆ S := fun k hk => mem_filter.mpr ⟨mem_univ _,le_trans (mem_filter.mp hk).2
    (Nat.mul_le_mul_right (v k) hh.le)⟩
  have hi' : i ∈ S \ T := mem_sdiff.mpr ⟨hij,fun hk =>
    Nat.find_min hex (show j-1 < j by omega) ⟨by omega,by omega,hk⟩⟩
  have hsp : span p j = p^j*(p-1) := if_neg hj0.ne'
  have hcT : S.card-T.card = span p j := by
    rw [hc,hc',hsp,pow_succ,Nat.mul_sub,mul_one]
  have hB := boundary ht hS (by rw [hw,hw',hcT]; ring)
  refine ⟨T,ht,hi',hB,?_,by rw [hc',hsp],fun _ => by omega,Or.inl ?_⟩
  · intro k hk
    by_contra! hki
    exact (mem_sdiff.mp hi').2 (mem_filter.mpr ⟨mem_univ _,
      le_trans (mem_filter.mp hk).2 (Nat.mul_le_mul_left _ hki)⟩)
  rw [card_sdiff_of_subset ht,hcT]
end SunPacket
end

/- Acute -/
section
namespace SunPacket
open NumberField SunNewton Finset
variable {R : Type} [CommRing R] {P : Ideal R} {x y z : R} {b d : ℕ}

lemma reverse (h : Exact P (x-y) b) : Exact P (y-x) b := by
  exact ⟨by simpa using (P^b).neg_mem h.1,fun hh => h.2 (by simpa using (P^(b+1)).neg_mem hh)⟩

lemma diff (h : Exact P (z-x) b) (h' : Exact P (z-y) d) (hlt : b < d) :
    Exact P (x-y) b := by
  simpa using (reverse h).add_hi (h'.lower hlt)

lemma trans {P : Ideal R} (h : x-y ∈ P) (hy : y-z ∈ P) : x-z ∈ P := by
  simpa using P.add_mem h hy

lemma nmem {P : Ideal R} (h : x-y ∈ P) (hy : y ∉ P) : x ∉ P :=
  fun hx => hy (by simpa using P.sub_mem hx h)
variable {L : Type} [Field L] [NumberField L] {p m w : ℕ} [hp : Fact p.Prime]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {c r : 𝓞 L}

lemma coordinate (hm : ¬p ∣ m) (hc : c ∉ Q) (h : c^m-1 ∈ Q^(w+1)) (hb : b ≤ w)
    (hr : Exact Q (c-r) b) (hr' : 0 < b) : Exact Q (r^m-1) b := by
  have hs := unit (SunLayer.slope hm hc (hr.pos.mp hr'))
  have hd := hs.mul hr (over_ne p Q)
  rw [zero_add,geom_sum₂_mul] at hd
  simpa using (reverse hd).add_hi (Ideal.pow_le_pow_right (Nat.succ_le_succ hb) h)

omit [NumberField L] in
lemma unique_zero {n : ℕ} {s : 𝓞 L}
    (hr : r ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*r - ((n+1 : ℕ) : 𝓞 L))
    (hs : s ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*s - ((n+1 : ℕ) : 𝓞 L))
    (h : r ∈ Q) (h' : s ∈ Q) : r = s := by
  by_contra hne
  have hh : ∑ k ∈ range (n+2), r^k*s^(n+2-1-k) = (((n+1:ℕ):𝓞 L)+1) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    rw [geom_sum₂_mul,hr,hs]; ring
  have hm : (((n+1:ℕ):𝓞 L)+1) ∈ Q := by
    rw [← hh]
    apply Ideal.sum_mem
    intro k hk
    by_cases h0 : k = 0
    · exact Ideal.mul_mem_left _ _ (Q.pow_mem_of_mem h' _ (by omega))
    exact Ideal.mul_mem_right _ _ (Q.pow_mem_of_mem h _ (by omega))
  have ht := Q.sub_mem (Ideal.mul_mem_right r _ hm) (Q.pow_mem_of_mem h (n+2) (by omega))
  rw [hr,sub_sub_cancel] at ht
  have h1 := Q.sub_mem hm ht
  rw [add_sub_cancel_left] at h1
  exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
end SunPacket
end

/- Orient -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a b : ℕ} [hp : Fact p.Prime] [hqp : Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s T : Finset A} {x : A → 𝓞 L} {v : A → ℕ}

noncomputable def charge (Q : Ideal (𝓞 L)) (m : ℕ) (x : A → 𝓞 L) (i k : A) :=
  let u := ord Q (x i^m-1)
  let w := ord Q (x k^m-1)
  if w < u then 0 else if w = u then ord Q (x i-x k) else 2*ord Q (x i-x k)

include hp hqp in
lemma together (he : Q.ramificationIdx ℤ = e)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hv : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hclass : ∀ k, x i-x k ∈ Q → 0 < v k)
    (hi : 0 < v i) (hb : b*v i = e) (hc : (univ.filter (fun k => v k = v i)).card ≤ b)
    (hs : Stable L s) (his : i ∈ s) : ∀ k, v k = v i → k ∈ s := by
  let I := Q.inertia Gal(L/ℚ)
  let B := (orbit I i).toFinset
  have hx (σ : Gal(L/ℚ)) (k : A) : x (σ • k)^m-1 = σ • (x k^m-1) := by
    rw [hg,smul_sub,smul_one,smul_pow']
  have hd : e ∣ (orbit I i).ncard * v i := by
    rw [← he]
    exact orbit_order p Q (fun k => x k^m-1) hx i (hv i hi)
  let S := univ.filter (fun k => v k = v i)
  have hsub : B ⊆ S := by
    intro k hk
    obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
    have h1 : x i-x (σ • i) ∈ Q := by
      change x i-x (σ.val • i) ∈ Q
      rw [hg]
      simpa using Q.neg_mem (σ.prop (x i))
    refine mem_filter.mpr ⟨mem_univ _,(hv _ (hclass _ h1)).unique ?_⟩
    rw [show x (σ • i)^m-1 = σ.val • (x i^m-1) from hx _ _]
    exact exact_smul σ (hv i hi)
  have hl := Nat.le_of_dvd (Nat.mul_pos ((Set.ncard_pos (Set.toFinite _)).mpr (show
      (orbit I i).Nonempty from ⟨i,mem_orbit_self i⟩)) hi) hd
  have hec : B.card = (orbit I i).ncard := (Set.ncard_eq_toFinset_card' _).symm
  have heq : B = S := eq_of_subset_of_card_le hsub (hc.trans (by
    rw [hec]; exact Nat.le_of_mul_le_mul_right (hb.le.trans hl) hi))
  intro k hk
  have hk' : k ∈ B := heq.symm ▸ (show k ∈ S from mem_filter.mpr ⟨mem_univ _,hk⟩)
  obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk'
  exact (hs σ.val i).mpr his

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hp hQ [Q.LiesOver (Ideal.span {(p : ℤ)})] in
lemma ordinary {c : 𝓞 L} (hv : ∀ k, Exact Q (c-x k) (v k))
    (hf : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hi : 0 < v i) (hb : b*v i = e) (hs : ∀ k, v k = v i → k ∈ s)
    (ht : ∀ k, v i < v k → k ∈ T) (hc : T.card*(p-1) ≤ b) (ha : T.Nonempty → 1 < a) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  have hle : ∑ k ∈ sᶜ, charge Q m x i k ≤ ∑ _ ∈ T, 2*v i := by
    have h : ∀ k ∈ sᶜ, charge Q m x i k ≤ if k ∈ T then 2*v i else 0 := by
      intro k hk
      have hne : v k ≠ v i := mt (hs k) (mem_compl.mp hk)
      unfold charge
      dsimp only
      rw [(hf i hi).eq]
      rcases lt_or_gt_of_ne hne with hk'|hk'
      · rw [(reverse (diff (hv k) (hv i) hk')).eq]
        by_cases h0 : 0 < v k
        · rw [(hf k h0).eq,if_pos hk'];omega
        have hz : v k = 0 := by omega
        simp [hz]
      rw [(hf k (hi.trans hk')).eq,(diff (hv i) (hv k) hk').eq,if_pos (ht k hk'),
        if_neg hk'.not_gt,if_neg hne]
    refine (sum_le_sum h).trans ?_
    rw [← sum_filter]
    exact sum_le_sum_of_subset (fun k hk => (mem_filter.mp hk).2)
  rw [sum_const,smul_eq_mul] at hle
  constructor
  · apply (Nat.mul_le_mul_right _ hle).trans
    rw [show T.card*(2*v i)*(p-1) = 2*(T.card*(p-1)*v i) by ring,← hb]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hc)
  intro h
  have hz := not_nonempty_iff_eq_empty.mp (mt ha h.not_gt)
  rw [hz,card_empty,zero_mul] at hle
  omega
end SunPacket
end

/- Central -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

lemma central (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hi : 1-x i ∈ Q) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  let v := fun k => ord Q (1-x k)
  have hv (k) : Exact Q (1-x k) (v k) := exact_ord _ (sub_ne_zero.mpr (hu k).symm)
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hf (k) (hk : 0 < v k) : Exact Q (x k^m-1) (v k) :=
    coordinate hm h1 (w := v k) (by simp) le_rfl (hv k) hk
  have hp2 := hp.out.two_le
  have hpos := (hv i).pos.mpr hi
  have hr' (k) (hk : 0 < v k) := SunBinary.root_order ha0 he0 hp2 ha he (hr k) (hv k) hk
  obtain ⟨j,hj,hb⟩ := hr' i hpos
  have hc (r : ℕ) (hr' : r < a) : (near (width p r) e v).card + 2 = p^(r+1) := by
    have h := SunBinary.count_layers hp2 ha hd x hx hu hr hr' (near (width p r) e v)ᶜ
      (P := Q) (by simp [near,v,he])
    rw [card_compl,hd,Nat.sub_sub_self (hd ▸ card_le_univ _)] at h
    exact h
  let B := univ.filter (fun k => width p j*v k = e)
  have hB : B.card = width p j := SunBinary.level_count hp2 he0 v hr' hc hj
  have hsize : (univ.filter fun k => v k = v i).card ≤ width p j := by
    rw [← hB]
    apply card_le_card
    intro k hk
    exact mem_filter.mpr ⟨mem_univ _,by rw [(mem_filter.mp hk).2,hb]⟩
  have hall := together (p := p) he hg hf (fun k hk => (hv k).pos.mpr (trans hi hk))
    hpos hb hsize hs his
  let T := near (width p j) e v \ B
  have hsub : B ⊆ near (width p j) e v :=
    fun k hk => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hk).2.ge⟩
  have ht : T.card + width p j + 2 = p^(j+1) := by
    unfold T
    rw [card_sdiff_of_subset hsub]
    have := card_le_card hsub
    have := hc j hj
    omega
  refine ordinary (T := T) hv hf hpos hb hall ?_ ?_ ?_
  · intro k hk
    have ht : e < width p j*v k := by
      rw [← hb]
      exact Nat.mul_lt_mul_of_pos_left hk (Nat.pos_of_ne_zero (fun h => by rw [h,zero_mul] at hb;omega))
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,ht.le⟩,
      fun h => ht.ne' (mem_filter.mp h).2⟩
  · by_cases hj0 : j = 0
    · simp [width,hj0] at ht
      rw [show T.card = 0 by omega,zero_mul];omega
    rw [width,if_neg hj0] at ht ⊢
    rw [pow_succ,Nat.mul_sub,mul_one] at ht
    exact Nat.mul_le_mul_right _ (by omega)
  intro h
  have := card_pos.mpr h
  by_contra! h'
  simp [width,show j = 0 by omega] at ht
  omega
end SunPacket
end

/- Quartet -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma derivative_sum (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization p = a) (he : Q.ramificationIdx ℤ = e)
    (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    ∑ k ∈ univ.erase i, ord Q (x i-x k) = a*e := by
  have h0 := over_ne p Q
  have h := SunTower.exact_prod_on h0 (s := univ.erase i) (f := fun k => x i-x k)
    (g := fun k => ord Q (x i-x k)) (fun k hk =>
      exact_ord _ (sub_ne_zero.mpr (hx.ne (mem_erase.mp hk).1.symm)))
  have hh := ((unit hi).mul (reverse (unit hi')) h0).mul h h0
  rw [zero_add,zero_add,SunTower.identity hd x hx hu hr] at hh
  have ht := nat_exact (p := p) Q (show (n+2)*(n+1) ≠ 0 by positivity)
  rw [show n+2-1 = n+1 by omega] at ha
  rw [ha,he] at ht
  exact hh.unique ht

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hQ in
lemma quartet {x : A → 𝓞 L} {v : A → ℕ} {c : 𝓞 L} {S : Finset A}
    (hv : ∀ k, Exact Q (c-x k) (v k))
    (hf : ∀ k, 0 < v k → Exact Q (x k^m-1) (v k))
    (hi : 0 < v i) (his : i ∈ s) (hiS : i ∈ S)
    (hS : ∀ k, k ∈ S ↔ v i ≤ v k) (hSame : ∀ k ∈ S, v k = v i)
    (hsum : (∑ k, v k) = a*e) (hin : (∑ k ∈ S, v k) = 2*e)
    (hd : ∑ k ∈ univ.erase i, ord Q (x i-x k) = a*e) :
    (∑ k ∈ sᶜ, charge Q m x i k) ≤ 2*e := by
  let D := fun k => ord Q (x i-x k)
  have hout (k) (hk : k ∉ S) : D k = v k ∧ charge Q m x i k = 0 := by
    have hk' := lt_of_not_ge (mt (hS k).mpr hk)
    have he := (reverse (diff (hv k) (hv i) hk')).eq
    refine ⟨he,?_⟩
    unfold charge
    dsimp only
    rw [he,(hf i hi).eq]
    by_cases h : 0 < v k
    · rw [(hf k h).eq,if_pos hk']
    simp [show v k = 0 by omega]
  have heq : (∑ k ∈ Sᶜ, D k) = ∑ k ∈ Sᶜ, v k := sum_congr rfl
    (fun k hk => (hout k (mem_compl.mp hk)).1)
  have hs := sum_add_sum_compl S v
  rw [hsum,hin,← heq] at hs
  have ht : Sᶜ ⊆ univ.erase i := fun k hk =>
    mem_erase.mpr ⟨fun h => mem_compl.mp hk (h.symm ▸ hiS),mem_univ _⟩
  have hh := sum_sdiff ht (f := D)
  have hle : (∑ k ∈ sᶜ, charge Q m x i k) ≤ ∑ k ∈ univ.erase i \ Sᶜ, D k := by
    rw [← sum_filter_of_ne (p := fun k => k ∈ S)
      (fun k _ hk => by_contra fun h => hk (hout k h).2)]
    apply le_trans _ (sum_le_sum_of_subset (show (sᶜ.filter fun k => k ∈ S) ⊆ univ.erase i \ Sᶜ from ?_))
    · apply sum_le_sum
      intro k hk
      have h := hSame k (mem_filter.mp hk).2
      simp [charge,D,(hf i hi).eq,(hf k (h.symm ▸ hi)).eq,h]
    intro k hk
    obtain ⟨h1,h2⟩ := mem_filter.mp hk
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun h => mem_compl.mp h1 (h.symm ▸ his),
      mem_univ _⟩,fun h => mem_compl.mp h h2⟩
  change (∑ k ∈ univ.erase i, D k) = _ at hd
  omega
end SunPacket
end

/- Peripheral -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

set_option maxHeartbeats 1400000 in
lemma peripheral (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  have hh := SunFull.high_value hN (hr i) hi
  rw [he] at hh
  obtain ⟨c,hci,ht⟩ := lift_center hm ha0 he0 hh
  have hc : c ∉ Q := nmem hci hi
  have hc1 : 1-c ∉ Q := fun h => hi' (trans h hci)
  obtain ⟨v,hv,hsum,hcount⟩ := shells hd x hx hu hr hm ha he he0 hN hc1 hc ht
  have hf (k) (hk : 0 < v k) : Exact Q (x k^m-1) (v k) :=
    coordinate hm hc ht ((single_le_sum (f := v) (fun k _ => Nat.zero_le _) (mem_univ k)).trans_eq
      hsum) (hv k) hk
  have hpos := (hv i).pos.mpr hci
  obtain ⟨j,hj,T,hsub,hij,hb,hT,hcT,haT,hdich⟩ := annulus hp.out.two_le ha0 he0 hsum hcount i hpos
  let S := near (span p j) e v
  have heq := hb i hij
  have hsp := span_pos hp.out.two_le j
  have hS (k) : k ∈ S ↔ v i ≤ v k := by
    simp only [S,near,mem_filter,mem_univ,true_and]
    rw [← heq, Nat.mul_le_mul_left_iff hsp]
  rcases hdich with hsiz | ⟨hp2,ha2,h2,hT0⟩
  · have hsize : (univ.filter (fun k => v k = v i)).card ≤ span p j := by
      rw [← hsiz]
      apply card_le_card
      intro k hk
      have hk' := (mem_filter.mp hk).2
      exact mem_sdiff.mpr ⟨(hS k).mpr hk'.ge,fun h => (hT k h).ne hk'.symm⟩
    have hall := together (p := p) he hg hf (fun k hk => (hv k).pos.mpr (trans hci hk))
      hpos heq hsize hs his
    refine ordinary hv hf hpos heq hall ?_ hcT haT
    intro k hk
    by_contra h
    have h' := hb k (mem_sdiff.mpr ⟨(hS k).mpr hk.le,h⟩)
    exact (Nat.mul_lt_mul_of_pos_left hk hsp).ne (heq.trans h'.symm)
  have hss : S = near (span p 1) e v := by
    have he' : span p j = span p 1 := by
      rw [show span p 1 = 2 by simp [span,hp2]]
      exact Nat.eq_of_mul_eq_mul_right hpos (heq.trans h2.symm)
    unfold S
    rw [he']
  have hin : ∑ k ∈ S, v k = 2*e := by
    rw [hss]
    exact (hcount 1 ha2 (by omega)).2
  have hsame (k) (hk : k ∈ S) : v k = v i :=
    Nat.eq_of_mul_eq_mul_left hsp ((hb k (mem_sdiff.mpr ⟨hk,by rw [hT0];simp⟩)).trans heq.symm)
  have hq := quartet hv hf hpos his (mem_sdiff.mp hij).1 hS hsame hsum hin
    (derivative_sum hd x hx hu hr ha he hi hi')
  exact ⟨by simpa [hp2] using hq,fun h => (ha2.not_ge h).elim⟩
end SunPacket
end

/- SumCut -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset MulAction
open scoped Classical
variable {A L : Type} [Fintype A] [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p m e a n : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {i : A} {s : Finset A}

lemma row (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e)
    (hs : Stable L s) (his : i ∈ s) (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    (∑ k ∈ sᶜ, charge Q m x i k)*(p-1) ≤ 2*e ∧
    (a ≤ 1 → (∑ k ∈ sᶜ, charge Q m x i k) = 0) := by
  by_cases hi : x i ∈ Q
  · have hz : ∑ k ∈ sᶜ, charge Q m x i k = 0 := by
      apply sum_eq_zero
      intro k hk
      have h : x i-x k ∉ Q := by
        intro h
        have h' : x k ∈ Q := by simpa using Q.sub_mem hi h
        exact mem_compl.mp hk ((hx (unique_zero (hr i) (hr k) hi h')) ▸ his)
      simp [charge,(unit h).eq]
    simp [hz]
  by_cases hi' : 1-x i ∈ Q
  · exact central hd x hx hu hg hr hm ha ha0 he he0 hs his hi'
  exact peripheral hd x hx hu hg hr hm ha ha0 he he0 hs his hN hi hi'

omit [Fintype A] [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] hQ hp in
lemma pair {x : A → 𝓞 L} (hx : Function.Injective x) (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    (m : ℕ) (i k : A) (h : i ≠ k) :
    charge Q m x i k + charge Q m x k i = 2*ord Q (x i-x k) := by
  have hh := exact_ord Q (sub_ne_zero.mpr (hx.ne h))
  unfold charge
  dsimp only
  rw [(reverse hh).eq]
  split_ifs <;> omega

lemma sum_cut (hd : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hg : ∀ (σ : Gal(L/ℚ)) i, x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hm : ¬p ∣ m) (ha : ((n+2)*(n+2-1)).factorization p = a) (ha0 : 0 < a)
    (he : Q.ramificationIdx ℤ = e) (he0 : 0 < e) (hs : Stable L s)
    (hN : n+1 = p^a*m ∨ n+2 = p^a*m) :
    let D := ∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)
    D*(p-1) ≤ n*e ∧ (a ≤ 1 → D = 0) := by
  let f := charge Q m x
  let D := ∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)
  let C := fun t : Finset A => ∑ i ∈ t, ∑ k ∈ tᶜ, f i k
  have hC (t : Finset A) (ht : Stable L t) :
      C t*(p-1) ≤ t.card*(2*e) ∧ (a ≤ 1 → C t = 0) := by
    have h (i) (hi : i ∈ t) := row hd x hx hu hg hr hm ha ha0 he he0 ht hi hN
    unfold C
    constructor
    · rw [sum_mul,← smul_eq_mul,← sum_const]
      exact sum_le_sum (fun i hi => (h i hi).1)
    intro h'
    exact sum_eq_zero (fun i hi => (h i hi).2 h')
  have heq : C s + C sᶜ = 2*D := by
    unfold C D
    rw [compl_compl, sum_comm (s := sᶜ),← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro i hi
    rw [← sum_add_distrib,mul_sum]
    exact sum_congr rfl (fun k hk => pair hx Q m i k (fun h => mem_compl.mp hk (h ▸ hi)))
  obtain ⟨h1,h1'⟩ := hC s hs
  obtain ⟨h2,h2'⟩ := hC sᶜ hs.compl
  constructor
  · have h := Nat.add_le_add h1 h2
    rw [← add_mul,heq,← add_mul,card_add_card_compl,hd] at h
    change D * _ ≤ _
    nlinarith
  intro h
  rw [h1' h,h2' h] at heq
  change D = 0
  omega
end SunPacket
end

/- Complete -/
section
namespace SunPacket
open SunGap SunNewton NumberField Finset
open scoped Classical

lemma decompose {p a n : ℕ} (hp : p.Prime) (ha : ((n+2)*(n+2-1)).factorization p = a) :
    ∃ m, ¬p ∣ m ∧ (n+1 = p^a*m ∨ n+2 = p^a*m) := by
  have h : ∃ m, n+1 = p^a*m ∨ n+2 = p^a*m := by
    rcases split_pow hp (by omega : 2 ≤ n+2) ha.ge with ⟨m,hm⟩|⟨m,hm⟩
    · exact ⟨m,Or.inr hm⟩
    exact ⟨m,Or.inl (by omega)⟩
  obtain ⟨m,hm⟩ := h
  refine ⟨m,?_,hm⟩
  intro h
  have ht : p^(a+1) ∣ (n+2)*(n+2-1) := by
    rw [pow_succ,show n+2-1=n+1 by omega]
    have hd := mul_dvd_mul_left (p^a) h
    rcases hm with hh|hh
    · exact dvd_mul_of_dvd_right (hh.symm ▸ hd) _
    exact dvd_mul_of_dvd_left (hh.symm ▸ hd) _
  have h' := (hp.pow_dvd_iff_le_factorization (by exact Nat.mul_ne_zero (by omega) (by omega))).mp ht
  omega
variable {A L : Type} [Fintype A] [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma exact_cut {x : A → 𝓞 L} (hx : Function.Injective x) (s : Finset A)
    {z : ℤ} (hz : cross x s = (z:𝓞 L)) (hz0 : z.natAbs ≠ 0) :
    Exact Q (cross x s) (z.natAbs.factorization p*Q.ramificationIdx ℤ) ∧
    (∑ i ∈ s, ∑ k ∈ sᶜ, ord Q (x i-x k)) = z.natAbs.factorization p*Q.ramificationIdx ℤ := by
  have hh : Exact Q (cross x s) (z.natAbs.factorization p*Q.ramificationIdx ℤ) := by
    have hn := nat_exact (p := p) Q hz0
    rw [hz]
    rcases Int.natAbs_eq z with h|h
    · exact (show (z:𝓞 L) = (z.natAbs:𝓞 L) by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun t : ℤ => (t:𝓞 L)) h).symm ▸ hn
    have h' : (z:𝓞 L) = -(z.natAbs:𝓞 L) := by simpa only [Int.cast_neg,Int.cast_natCast] using congrArg (fun t : ℤ => (t:𝓞 L)) h
    rw [h']
    exact ⟨(Q^_).neg_mem hn.1,fun ht => hn.2 (by simpa using (Q^_).neg_mem ht)⟩
  refine ⟨hh,Exact.unique ?_ hh⟩
  have h0 := over_ne p Q
  apply SunTower.exact_prod_on h0
  intro i hi
  apply SunTower.exact_prod_on h0
  intro k hk
  exact exact_ord Q (sub_ne_zero.mpr (hx.ne (fun h => mem_compl.mp hk (h ▸ hi))))

set_option maxHeartbeats 1500000 in
theorem local_estimate : Local := by
  intro n I L _ _ _ _ _ hd x hx hu hg hr s hs z hz p hp
  obtain ⟨hp,hpz,hz0⟩ := Nat.mem_primeFactors.mp hp
  let : Fact p.Prime := ⟨hp⟩
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let a := ((n+2)*(n+2-1)).factorization p
  let e := Q.ramificationIdx ℤ
  have he0 : 0 < e := Q.ramificationIdx_pos ℤ
  have hv : 0 < z.natAbs.factorization p := (hp.pow_dvd_iff_le_factorization hz0).mp
    (by simpa using hpz : p^1 ∣ z.natAbs)
  obtain ⟨hQz,hD⟩ := exact_cut (p := p) (Q := Q) hx s hz hz0
  have hpos := Nat.mul_pos hv he0
  have ha0 : 0 < a := by
    obtain ⟨i,hi,hh⟩ := Ideal.IsPrime.prod_mem_iff.mp (show (∏ i ∈ s, ∏ k ∈ sᶜ, (x i-x k)) ∈ Q from
      hQz.pos.mp hpos)
    obtain ⟨k,hk,hik⟩ := Ideal.IsPrime.prod_mem_iff.mp hh
    have hne : k ≠ i := fun h => mem_compl.mp hk (h.symm ▸ hi)
    have hm : (((n+2)*(n+1):ℕ):𝓞 L) ∈ Q := by
      rw [← SunTower.identity hd x hx hu hr i]
      apply Ideal.mul_mem_left
      exact Ideal.IsPrime.prod_mem_iff.mpr ⟨k,mem_erase.mpr ⟨hne,mem_univ _⟩,hik⟩
    have hp' := (under_nat (p := p) Q).mp hm
    apply (hp.pow_dvd_iff_le_factorization (by exact Nat.mul_ne_zero (by omega) (by omega))).mp
    simpa using hp'
  obtain ⟨m,hm,hN⟩ := decompose (n := n) hp (a := a) rfl
  obtain ⟨hcut,hzero⟩ := sum_cut hd x hx hu hg hr hm (a := a) rfl ha0 (Q := Q) rfl he0 hs hN
  rw [hD,mul_right_comm] at hcut
  rw [hD] at hzero
  have ha : 2 ≤ a := by_contradiction fun h => hpos.ne' (hzero (by omega))
  rw [mul_comm (n+1)]
  exact ⟨(hp.pow_dvd_iff_le_factorization (by positivity)).mpr ha,
    (Nat.le_of_mul_le_mul_right hcut he0).trans (Nat.le_succ n)⟩
end SunPacket
end

/- Filter -/
section
namespace SunGap
open Polynomial OeisA217785

def pm (a e u : ℕ) : Bool := a^e%u == 1 || a^e%u == u-1

lemma pm_of {a e u : ℕ} (hu : 1 < u)
    (h : (a:ZMod u)^e = 1 ∨ (a:ZMod u)^e = (-1)^e) : pm a e u = true := by
  let : Fact (1 < u) := ⟨hu⟩
  have h' : (a:ZMod u)^e = 1 ∨ (a:ZMod u)^e = -1 := by
    rcases h with h|h
    · exact Or.inl h
    rcases Nat.even_or_odd e with he|he
    · exact Or.inl (h.trans he.neg_one_pow)
    exact Or.inr (h.trans he.neg_one_pow)
  simp only [pm,Bool.or_eq_true,beq_iff_eq]
  rw [← ZMod.val_natCast, Nat.cast_pow]
  rcases h' with h|h
  · exact Or.inl (h ▸ ZMod.val_one u)
  right
  rw [h]
  obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : u ≠ 0)
  exact ZMod.val_neg_one v

def valid (a b : ℕ) : Bool :=
  pm a (a*b) b && pm b (a*b) a && pm a (a*b+1) (a*b+1) && pm b (a*b+1) (a*b+1)
    && decide (40 * (rad b * rad (a*b+1)) ≤ (15*a+132)*a)

def casesFrom (lo count : ℕ) : List (ℕ × ℕ) :=
  (List.range' lo count).flatMap fun a =>
    ((List.range' a (10000/a+1-a)).filter (valid a)).map (fun b => (a,b))

lemma found {A B : ℕ} (ha : 3 ≤ A) (hab : A ≤ B) (h : A*B ≤ 10000)
    (hv : valid A B = true) : (A,B) ∈ casesFrom 3 98 := by
  have hA := Nat.mul_le_mul_left A hab
  have hu : A ≤ 100 := by nlinarith
  have hd : B ≤ 10000/A := by rw [Nat.le_div_iff_mul_le (by omega),mul_comm];exact h
  apply List.mem_flatMap.mpr
  exact ⟨A,List.mem_range'.mpr ⟨A-3,by omega,by omega⟩,List.mem_map.mpr ⟨B,List.mem_filter.mpr
    ⟨List.mem_range'.mpr ⟨B-A,by omega,by omega⟩,hv⟩,rfl⟩⟩
end SunGap
end

/- Census -/
section
namespace SunGap

lemma append_cases (s m n : ℕ) :
    casesFrom s (m+n) = casesFrom s m ++ casesFrom (s+m) n := by
  unfold casesFrom
  rw [← List.range'_append_1,List.flatMap_append]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part0 : casesFrom 3 1 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part1 : casesFrom 4 2 = [(5, 16)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part2 : casesFrom 6 3 = [(7, 9)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part3 : casesFrom 9 5 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part4 : casesFrom 14 8 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part5 : casesFrom 22 13 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part6 : casesFrom 35 20 = [(41, 160)] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part7 : casesFrom 55 27 = [] := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma part8 : casesFrom 82 19 = [] := by decide +kernel

lemma census : casesFrom 3 98 = [(5,16),(7,9),(41,160)] := by
  rw [show 98 = 1+97 by decide,append_cases,part0,show 3+1 = 4 by decide]
  rw [show 97 = 2+95 by decide,append_cases,part1,show 4+2 = 6 by decide]
  rw [show 95 = 3+92 by decide,append_cases,part2,show 6+3 = 9 by decide]
  rw [show 92 = 5+87 by decide,append_cases,part3,show 9+5 = 14 by decide]
  rw [show 87 = 8+79 by decide,append_cases,part4,show 14+8 = 22 by decide]
  rw [show 79 = 13+66 by decide,append_cases,part5,show 22+13 = 35 by decide]
  rw [show 66 = 20+46 by decide,append_cases,part6,show 35+20 = 55 by decide]
  rw [show 46 = 27+19 by decide,append_cases,part7,show 55+27 = 82 by decide]
  rw [part8]
  rfl
end SunGap
end

/- Remaining -/
section
namespace SunGap
open Polynomial OeisA217785 SunResultantProof Real

lemma test_pair {n : ℕ} {a b : ℤ[X]} (hn : 1 ≤ n)
    (hab : polyS n = a*b) (ha : 0 < a.natDegree) (hb : 0 < b.natDegree) :
    3 ≤ a.leadingCoeff.natAbs ∧ a.leadingCoeff.natAbs * b.leadingCoeff.natAbs = n+1 ∧
      valid a.leadingCoeff.natAbs b.leadingCoeff.natAbs = true := by
  obtain ⟨ha',hb',hAB,hc,h⟩ := constraints n a b hab ha hb
  obtain ⟨hd,hpos,_,hl⟩ := SunTrace.necessary hn hab ha' hb' hAB hc
  let A := a.leadingCoeff.natAbs
  let B := b.leadingCoeff.natAbs
  have hr : ((rad B * rad (n+2) : ℕ) : ℝ) ≤ 3*A*log A :=
    le_trans (by exact_mod_cast Nat.le_of_dvd hpos hd) hl
  have h8 : log 8 < 2.1 := by
    rw [show (8:ℝ) = 2^3 by norm_num,log_pow]
    norm_num
    linarith [log_two_lt_d9]
  have ht : log A ≤ (A:ℝ)/8+1.1 := by
    have hp : 0 < (A:ℝ) := by exact_mod_cast (show 0 < A from lt_of_lt_of_le (by decide) ha')
    linarith [tangent hp (by norm_num : (0:ℝ) < 8)]
  have hv : 40 * (rad B * rad (n+2)) ≤ (15*A+132)*A := by
    have hr' := hr.trans (mul_le_mul_of_nonneg_left ht (by positivity))
    have hl' : (40:ℝ)*(rad B* (rad (n+2):ℝ)) ≤ (15*A+132)*A := by
      push_cast at hr'
      linarith
    exact_mod_cast hl'
  have hc2 : (n+1).Coprime (n+2) := Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)
  have hdA : A ∣ n+1 := ⟨B,hAB.symm⟩
  have hdB : B ∣ n+1 := ⟨A,hAB.symm.trans (mul_comm ..)⟩
  refine ⟨ha',hAB,?_⟩
  unfold valid
  rw [hAB]
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨⟨⟨pm_of (by omega) (h A (n+1) B (Or.inl rfl) (Or.inl rfl) hdB hc),
    pm_of (by omega) (h B (n+1) A (Or.inr rfl) (Or.inl rfl) hdA hc.symm)⟩,
    pm_of (by omega) (h A (n+2) (n+2) (Or.inl rfl) (Or.inr rfl) (dvd_refl _) (hc2.of_dvd_left hdA))⟩,
    pm_of (by omega) (h B (n+2) (n+2) (Or.inr rfl) (Or.inr rfl) (dvd_refl _) (hc2.of_dvd_left hdB))⟩,hv⟩

lemma small_data {n : ℕ} (hn : 1 ≤ n) (hle : n+1 ≤ 10000)
    (hi : ¬ Irreducible ((polyS n).map (Int.castRingHom ℚ))) :
    ∃ A B d e : ℕ, (A,B) ∈ casesFrom 3 98 ∧ A*B = n+1 ∧ d+e=n ∧
      (n+1)^d < A^(n+2) ∧ (n+1)^e < B^(n+2) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n+1 ∨ p ∣ n+2) → ¬p ∣ A → p ∣ d ∨ p ∣ d+2) ∧
      (∀ p : ℕ, p.Prime → (p ∣ n+1 ∨ p ∣ n+2) → ¬p ∣ B → p ∣ e ∨ p ∣ e+2) := by
  obtain ⟨a,b,hab,ha,hdeg⟩ := SunShift.factor_pair hn hi
  obtain ⟨a,b,hab,ha,hb,hle'⟩ : ∃ a b : ℤ[X], polyS n = a*b ∧ 0 < a.natDegree ∧
      0 < b.natDegree ∧ a.leadingCoeff.natAbs ≤ b.leadingCoeff.natAbs := by
    rcases le_total a.leadingCoeff.natAbs b.leadingCoeff.natAbs with h|h
    · exact ⟨a,b,hab,ha,ha.trans_le hdeg,h⟩
    exact ⟨b,a,hab.trans (mul_comm ..),ha.trans_le hdeg,ha,h⟩
  obtain ⟨hA,hAB,ht⟩ := test_pair hn hab ha hb
  have hd := sunDegree n
  have h0 (u : ℤ[X]) (hu : 0 < u.natDegree) : u ≠ 0 := fun h => by simp [h] at hu
  rw [hab,natDegree_mul (h0 a ha) (h0 b hb)] at hd
  have ad : a ∣ polyS n := ⟨b,hab⟩
  have bd : b ∣ polyS n := ⟨a,hab.trans (mul_comm ..)⟩
  exact ⟨_,_,_,_,found hA hle' (hAB.trans_le hle) ht,hAB,hd,
    SunWindow.lower ad ha,SunWindow.lower bd hb,fun _ => SunWindow.residue ad,fun _ => SunWindow.residue bd⟩
end SunGap
end

/- FiniteGap -/
section
namespace SunGap
open Polynomial OeisA217785

lemma cap {n d A b : ℕ} (h : (n+1)^d < A^(n+2)) (hb : A^(n+2) ≤ (n+1)^b) : d < b :=
  lt_of_not_ge fun hd => h.not_ge (hb.trans (Nat.pow_le_pow_right (by omega) hd))

theorem small {n : ℕ} (hn : 1 ≤ n) (hle : n+1 ≤ 10000) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  by_contra hi
  obtain ⟨A,B,d,e,h,hN,hd,hA,hB,ha,hb⟩ := small_data hn hle hi
  rw [census] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · have : n = 79 := by omega
    rw [this] at hd hA hB ha hb
    have hd' := cap (b := 30) hA (by decide +kernel)
    have he' := cap (b := 52) hB (by decide +kernel)
    have h1 := ha 2 (by decide) (by decide) (by decide)
    have h2 := hb 5 (by decide) (by decide) (by decide)
    omega
  · have : n = 62 := by omega
    rw [this] at hd hA hB ha hb
    have hd' := cap (b := 31) hA (by decide +kernel)
    have he' := cap (b := 34) hB (by decide +kernel)
    have h1 := ha 2 (by decide) (by decide) (by decide)
    have h2 := hb 7 (by decide) (by decide) (by decide)
    omega
  have : n = 6559 := by omega
  rw [this] at hd hA hB ha hb
  have hd' := cap (b := 2773) hA (by decide +kernel)
  have he' := cap (b := 3789) hB (by decide +kernel)
  have h2 := hb 41 (by decide) (by decide) (by decide)
  omega

theorem irreducible {n : ℕ} (hn : 1 ≤ n) :
    Irreducible ((polyS n).map (Int.castRingHom ℚ)) := by
  rcases le_total (n+1) 10000 with h|h
  · exact small hn h
  exact exclude SunPacket.local_estimate h
end SunGap
end

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.H1 := by
  intro n hn _ _ _ _
  exact SunGap.irreducible hn
