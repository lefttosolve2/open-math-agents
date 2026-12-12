import OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1
import Mathlib

/-
# Cycles for Sun's fourth conjecture

The proof of OMA.solution is at the end. For a prime p > 3 dividing
one of n+1 or n+2 properly, SunNewton.neighbor_cycle gives a cycle of
length p-2. The bound on its support is enough for the parent reduction.

The remaining case has n+1 prime and n+2 = 2^a * 3^b with a positive.
SunDispatch.smooth_cycle treats a = 1 by pairing and a = 2 by a
transposition. For a ≥ 3, SunLinear.cycle uses primitivity and an
(n-1)-cycle to turn a small support into a full cycle.

To produce the small support, take a prime over 2 and distinguish the
largest cluster of reciprocal roots near 1. In the pure case use a
power of an inertia element on this cluster. In the mixed case label
roots in a cyclotomic extension. The labels have fibers of size at most
two. A power of an inertia element preserves the labels and has both a
fixed and a moved root on the largest cluster. Commuting it with an
element that carries one of these roots to the other gives a nonidentity
element. The sign calculation rules out movement outside that cluster.
SunPairs.all_support collects the two bounds.
-/

open private separable exact_degree from OMAReductions.R_OeisA217785_conjecture_4_R1_H1_R1

/- SunPowers -/
section
open NumberField
open scoped nonZeroDivisors
namespace SunFamilies
open OeisA217785 Polynomial
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1

def Cycle (n : ℕ) : Prop :=
  let f := (polyS n).map (Int.castRingHom ℚ)
  ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y

def Primitive (n : ℕ) : Prop :=
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  MulAction.IsPreprimitive (MulAction.toPermHom f.Gal A).range A

def Nonexceptional (n : ℕ) : Prop := ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1)
end SunFamilies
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

lemma first_low (hp : 2 < p) (h : e ≤ (p-2)*d) : Low p a e d 0 := by
  refine ⟨Nat.zero_le _,?_⟩
  intro j hj
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    have he := weight_step (e := e) (d := d) hp (show j < a by omega)
    have hm := Nat.mul_le_mul_right d (width_mono hp (Nat.zero_le j))
    rw [show width p 0 = p-2 from rfl] at hm
    exact (ih (by omega)).trans (by omega)

lemma low_derivative (hp : 2 < p) (ha : 1 ≤ a) (he : 0 < e)
    (hw : (p-2)*w < e) (hi : Low p a e d i)
    (ht : weight p a e d i = a*e+w+d) :
    (p-1)*d = e+w := by
  have h1 := hi.2 1 ha
  have hu : weight p a e d 1 + e = a*e + p*d := by
    unfold weight
    rw [show node p 1 = p by simp [node],add_right_comm,← Nat.succ_mul,Nat.succ_eq_add_one,
      Nat.sub_add_cancel ha]
  have hd : e+w ≤ (p-1)*d := by rw [Nat.sub_mul,one_mul]; omega
  have hdp : w < d := by
    by_contra! h
    have hn := Nat.mul_le_mul_left (p-1) h
    rw [Nat.sub_mul,one_mul] at hd
    simp only [Nat.sub_mul,one_mul] at hn
    rw [Nat.sub_mul,two_mul] at hw
    omega
  rcases i with _|i
  · rw [weight,show node p 0 = 2 from rfl,Nat.sub_zero,two_mul] at ht
    omega
  rcases i with _|i
  · change weight p a e d 1 = a*e+w+d at ht
    rw [Nat.sub_mul,one_mul]
    omega
  have hv := hi.2 (i+1) (by have := hi.1; omega)
  have hs := weight_step (e := e) (d := d) hp (show i+1 < a from hi.1)
  have hh : p^(i+1) ≥ 2 := (show 2 ≤ p by omega).trans (Nat.le_self_pow (by omega) p)
  rw [width,if_neg (by omega : i+1 ≠ 0), mul_assoc (p^(i+1))] at hs
  have hm := Nat.mul_le_mul hh hd
  omega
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

lemma derivative_order (ha : ((n+2)*(n+2-1)).factorization p = a)
    (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d) :
    Exact P ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) (a*e+w+d) := by
  have h₀ := over_ne p P
  have h := nat_exact (p := p) P (Nat.mul_ne_zero (by omega) (by omega) : (n+2)*(n+2-1) ≠ 0)
  rw [ha,he] at h
  have h' := (h.mul hw h₀).mul hd h₀
  have heq : (((n+2)*(n+2-1) : ℕ) : 𝓞 L)*(1-x)*(y-x) =
      x * ((x+(y-x))^(n+2) - x^(n+2) - ((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) := by
    rw [add_sub_cancel,hy,hr,mul_sub x,show x*(((n+2 : ℕ) : 𝓞 L)*x^(n+2-1)*(y-x)) =
      ((n+2 : ℕ) : 𝓞 L)*x^(n+2)*(y-x) by rw [show n+2-1 = n+1 by omega,pow_succ' x (n+1)]; ring,hr]
    rw [show n+2-1 = n+1 by omega]
    push_cast
    ring
  rw [heq] at h'
  exact (h'.div (unit hx) h₀).2

lemma pair_order (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (he : P.ramificationIdx ℤ = e) (hx : x ∉ P)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hy : y ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact P (1-x) w) (hd : Exact P (y-x) d)
    (hw' : (p-2)*w < e) (hd' : 0 < d) :
    (p-1)*d = e+w ∨ ∃ r < a, 1 ≤ r ∧ width p r*d = e := by
  obtain ⟨i,hi⟩ := low_exists p a e d
  obtain ⟨hmem,h⟩ := minimum_terms hp2 (by omega : 2 ≤ n+2) hx ha he hd hd' hi
  have hder := derivative_order ha he hx hr hy hw hd
  rcases h with h|⟨r,hra,h⟩
  · exact Or.inl (low_derivative hp2 ha' (by omega) hw' hi (h.unique hder))
  by_cases hr0 : r = 0
  · subst r
    rw [show width p 0 = p-2 from rfl] at h
    have hz := first_low (a := a) hp2 h.ge
    have hv := hz.2 i hi.1
    change a*e+2*d ≤ weight p a e d i at hv
    rw [two_mul] at hv
    have hwd : w < d := lt_of_not_ge fun hn => by
      have := Nat.mul_le_mul_left (p-2) hn
      omega
    exact (hder.2 (Ideal.pow_le_pow_right (by omega : a*e+w+d+1 ≤ weight p a e d i) hmem)).elim
  exact Or.inr ⟨r,hra,by omega,h⟩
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
open NumberField IsDedekindDomain MulAction
variable {R : Type} [CommRing R] [IsDedekindDomain R] {P : Ideal R} [hP : P.IsMaximal]
    {x y : R} {d k : ℕ}

lemma expand (hx : Exact P x d) (hy : y ∈ P^d) (h0 : P ≠ ⊥) :
    ∃ c : R, y-c*x ∈ P^(d+1) := by
  have he := Ideal.irreducible_pow_sup_of_ge (show Ideal.span {x} ≠ ⊥ by
    rw [Ne,Ideal.span_singleton_eq_bot];exact hx.nz) (Ideal.prime_of_isPrime h0 hP.isPrime).irreducible
    (d+1) (by rw [hx.emul]; exact_mod_cast Nat.le_succ d)
  rw [show multiplicity P (Ideal.span {x}) = d from hx.eq] at he
  rw [← he,Submodule.mem_sup] at hy
  obtain ⟨z,hz,w,hw,rfl⟩ := hy
  obtain ⟨c,rfl⟩ := Ideal.mem_span_singleton'.mp hw
  exact ⟨c,by simpa using hz⟩

omit [IsDedekindDomain R] hP in
lemma pow_error (hx : x ∈ P^d) (hy : y ∈ P^d) (h : x-y ∈ P^(d+1)) (k : ℕ) :
    x^k-y^k ∈ P^(k*d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hh := Ideal.mul_mem_mul ih hx
    have hv := Ideal.mul_mem_mul (Ideal.pow_mem_pow hy k) h
    rw [← pow_mul,mul_comm d k,← pow_add] at hv
    rw [← pow_add] at hh
    rw [pow_succ x,pow_succ y,Nat.succ_mul,show x^k*x-y^k*y = (x^k-y^k)*x+y^k*(x-y) by ring]
    exact Ideal.add_mem _ (by rwa [show k*d+d+1=k*d+1+d by omega]) (by rwa [add_assoc])
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))

omit hQ in
lemma action_iter {z c : 𝓞 L} (hz : z ∈ Q^d) (h : σ.val • z-c*z ∈ Q^(d+1)) (k : ℕ) :
    (σ^k).val • z-c^k*z ∈ Q^(d+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ht := SunLift.preserves σ (d+1) ih
    rw [smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
    have hu := Ideal.mul_mem_mul (σ.prop (c^k)) hz
    rw [← pow_succ'] at hu
    have hs := (Q^(d+1)).add_mem ht ((Q^(d+1)).add_mem (Ideal.mul_mem_left _ (σ.val • c^k) h)
      (Ideal.mul_mem_left _ c hu))
    rw [pow_succ c]
    convert hs using 1
    ring

lemma fixed_order {z t : 𝓞 L} (h0 : Q ≠ ⊥) (ht : Exact Q t d)
    (hz : z ∈ Q^d) (hf : σ.val • t = t) :
    σ.val • z - z ∈ Q^(d+1) := by
  obtain ⟨b,hb⟩ := expand ht hz h0
  have hu := SunLift.preserves σ (d+1) hb
  rw [smul_sub,smul_mul',hf] at hu
  have hv := Ideal.mul_mem_mul (σ.prop b) ht.1
  rw [← pow_succ'] at hv
  have hs := (Q^(d+1)).add_mem ((Q^(d+1)).sub_mem hu hb) hv
  convert hs using 1
  ring

lemma denominator {z t : 𝓞 L} (h0 : Q ≠ ⊥) (hz : Exact Q z d)
    (ht : Exact Q t (k*d)) (hf : σ.val • t = t) :
    (σ^k).val • z-z ∈ Q^(d+1) := by
  obtain ⟨c,hc⟩ := expand hz (SunLift.preserves σ d hz.1) h0
  have hpow := pow_error (SunLift.preserves σ d hz.1) (Ideal.mul_mem_left _ _ hz.1) hc k
  rw [← smul_pow',mul_pow] at hpow
  have hpow' := hz.pow h0 k
  have hu := (Q^(k*d+1)).sub_mem (fixed_order σ h0 ht hpow'.1 hf) hpow
  have h1 : c^k-1 ∈ Q := by
    by_contra hn
    apply ((unit hn).mul hpow' h0).2
    rw [zero_add]
    convert hu using 1
    ring
  have hv := Ideal.mul_mem_mul h1 hz.1
  rw [← pow_succ'] at hv
  have hw := (Q^(d+1)).add_mem (action_iter σ hz.1 hc k) hv
  convert hw using 1
  ring
end SunNewton
namespace SunNewton
open NumberField IsDedekindDomain MulAction

lemma remove_primes {G : Type} [Group G] [Finite G] (m : ℕ) (g : G) (r : ℕ)
    (hr : orderOf g ≤ r) : m.Coprime (orderOf (g^(m^r))) := by
  induction r generalizing g with
  | zero => have := orderOf_pos g; omega
  | succ r ih =>
    by_cases hc : (orderOf g).Coprime m
    · exact hc.symm.coprime_dvd_right (orderOf_pow_dvd _)
    rw [pow_succ' m, pow_mul]
    apply ih
    rw [orderOf_pow]
    have hh := Nat.gcd_pos_of_pos_left m (orderOf_pos g)
    have ht : 1 < (orderOf g).gcd m := lt_of_le_of_ne hh (Ne.symm hc)
    exact Nat.le_of_lt_succ ((Nat.div_lt_self (orderOf_pos g) ht).trans_le hr)
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [hQ : Q.IsMaximal] {p : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})]
  {d k l w a n : ℕ} {x : 𝓞 L} (σ : Q.inertia Gal(L/ℚ))

lemma moved (h0 : Q ≠ ⊥) (hd : Exact Q (σ.val • x-x) d)
    (hm : (orderOf σ : 𝓞 L) ∉ Q) (hs : σ.val • (σ.val • x-x)-(σ.val • x-x) ∈ Q^(d+1)) :
    False := by
  let z := σ.val • x-x
  have hh (j : ℕ) : (σ^j).val • x - x - j*z ∈ Q^(d+1) := by
    induction j with
    | zero => simp
    | succ j hj =>
      have ht := SunLift.preserves σ (d+1) hj
      rw [smul_sub,smul_sub,smul_mul',← mul_smul,← Subgroup.coe_mul,← pow_succ'] at ht
      have hn : σ.val • (j : 𝓞 L) = (j : 𝓞 L) := map_natCast
        (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) j
      rw [hn] at ht
      have ht' := (Q^(d+1)).add_mem ht (Ideal.mul_mem_left _ (j : 𝓞 L) hs)
      convert ht' using 1
      unfold z
      push_cast
      ring
  have h := hh (orderOf σ)
  rw [pow_orderOf_eq_one,Subgroup.coe_one,one_smul,sub_self,zero_sub] at h
  apply ((unit hm).mul hd h0).2
  rw [zero_add]
  simpa [z] using (Q^(d+1)).neg_mem h

lemma cannot_move (hd : Exact Q (σ.val • x-x) d)
    (hc : p.Coprime (orderOf σ)) (hk : k.Coprime (orderOf σ))
    (he : k*d = l*Q.ramificationIdx ℤ) : False := by
  have h0 := over_ne p Q
  have ht := (ram_exact (p := p) Q).pow h0 l
  rw [← he] at ht
  have hf : σ.val • (p : 𝓞 L)^l = (p : 𝓞 L)^l := by
    rw [smul_pow',show σ.val • (p : 𝓞 L) = (p : 𝓞 L) from map_natCast
      (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) p]
  have hu := denominator σ h0 hd ht hf
  have hm : (orderOf σ : 𝓞 L) ∉ Q :=
    mt (under_nat (p := p) Q).mp (hp.out.coprime_iff_not_dvd.mp hc)
  apply moved σ h0 hd hm
  obtain ⟨m,he'⟩ := exists_pow_eq_self_of_coprime hk
  have h : (σ^k).val • (σ.val • x-x) - 1*(σ.val • x-x) ∈ Q^(d+1) := by rwa [one_mul]
  have hh := action_iter (σ^k) hd.1 h m
  rwa [he',one_pow,one_mul] at hh

lemma ordinary_fixed (hp2 : 2 < p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (ha' : 1 ≤ a) (hx : x ∉ Q)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hw : Exact Q (1-x) w) (hw' : (p-2)*w < Q.ramificationIdx ℤ)
    (hc : (p*(p-1)).Coprime (orderOf σ)) : σ.val • x = x := by
  by_contra h
  have hd := exact_ord Q (sub_ne_zero.mpr h)
  have hd' := hd.pos.mpr (σ.prop x)
  have hy := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at hy
  obtain ⟨hp',hp1⟩ := Nat.coprime_mul_iff_left.mp hc
  rcases pair_order (y := σ.val • x) hp2 ha ha' rfl hx hr hy hw hd hw' hd' with hδ|⟨r,_,hr',hδ⟩
  · by_cases h0 : w = 0
    · exact cannot_move σ hd hp' hp1 (l := 1) (by rw [one_mul,hδ,h0,add_zero])
    obtain ⟨r,_,hwid⟩ := root_order hp2 ha rfl hr hw (by omega)
    have hr0 : r ≠ 0 := by rintro rfl; exact hw'.ne hwid
    rw [width,if_neg hr0] at hwid
    apply cannot_move σ hd hp' (((hp'.pow_left r).mul_left hp1).mul_left hp1)
      (l := p^r*(p-1)+1)
    rw [mul_assoc (p^r*(p-1)),hδ,mul_add,hwid,add_mul,one_mul]
  · rw [width,if_neg (by omega : r ≠ 0)] at hδ
    exact cannot_move σ hd hp' ((hp'.pow_left r).mul_left hp1) (l := 1) (by rw [one_mul];exact hδ)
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
open NumberField MulAction Polynomial OeisA217785
open scoped Classical
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
variable {p a n : ℕ} {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]

omit [IsGalois ℚ L] in
lemma zero_fixed {Q : Ideal (𝓞 L)} [Q.IsMaximal] (σ : Q.inertia Gal(L/ℚ))
    (x : 𝓞 L) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∈ Q) : σ.val • x = x := by
  have hy : σ.val • x ∈ Q := by simpa using Q.add_mem (σ.prop x) hx
  have hn : ((n+1 : ℕ) : 𝓞 L) ∈ Q := by
    have hh := Q.sub_mem (Ideal.mul_mem_left _ (((n+1 : ℕ) : 𝓞 L)+1) hx)
      (Ideal.pow_mem_of_mem _ hx (n+2) (by omega))
    rw [hr,sub_sub_cancel] at hh
    exact hh
  apply SunBlocks.unique_zero Q (Nat.succ_pos n) hn _ _ hy hx _ hr
  have h := congrArg (MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val) hr
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one] at h
  exact h

set_option maxHeartbeats 800000 in
lemma isolate (hp : p.Prime) (hp3 : 3 < p) [Fact p.Prime]
    (ha : ((n+2)*(n+2-1)).factorization p = a) (ha' : 1 ≤ a)
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(p : ℤ)})]
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) :
    ∃ σ : Gal(L/ℚ), (toPermHom Gal(L/ℚ) A σ).IsCycle ∧
      orderOf (toPermHom Gal(L/ℚ) A σ) = p-2 := by
  let I := Q.inertia Gal(L/ℚ)
  have hp2 : 2 < p := by omega
  obtain ⟨b,hb,hb'⟩ := level_orbit hp2 ha hc x hx hu he hr (show 0 < a from ha') Q
  rw [show width p 0 = p-2 from rfl] at hb hb'
  let M := (p*(p-1))^(Nat.card I)
  have hM : M.Coprime (p-2) := by
    have h₁ : p.Coprime (p-2) := hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
    have h₂ : (p-1).Coprime (p-2) := by
      rw [show p-1 = p-2+1 by omega]
      simp [Nat.Coprime]
    exact (h₁.mul_left h₂).pow_left _
  have hk (σ : I) (i : A) (hi : i ∉ orbit I b) : (σ^M) • i = i := by
    apply hx
    rw [show x ((σ^M) • i) = (σ^M).val • x i from he _ _]
    by_cases h0 : x i ∈ Q
    · exact zero_fixed _ _ (hr i) h0
    have hw := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
    apply ordinary_fixed (σ^M) hp2 ha ha' h0 (hr i) hw _
      (remove_primes _ σ (Nat.card I) orderOf_le_card)
    apply lt_of_le_of_ne _ (mt (hb' i).mpr hi)
    by_cases hd : ord Q (1-x i) = 0
    · simp [hd]
    obtain ⟨r,_,hv⟩ := root_order hp2 ha rfl (hr i) hw (Nat.pos_of_ne_zero hd)
    exact (Nat.mul_le_mul_right _ (width_mono hp2 (Nat.zero_le r))).trans hv.le
  have hlt : Fintype.card (orbit I b) < p := by
    rw [Set.ncard_eq_toFinset_card',Set.toFinset_card] at hb
    exact hb.trans_lt (by omega)
  have ht := SunLift.small_orbit Q (over_ne p Q) hlt (fun j => x j.val)
    (hx.comp Subtype.val_injective) (fun τ j => he τ.val j.val)
  obtain ⟨σ,hσ,hcard⟩ := SunLift.isolate_long b (by omega) (hb.symm ▸ hM) ht hk
  exact ⟨σ.val,hσ,hσ.orderOf.trans (hcard.trans hb)⟩

theorem neighbor_cycle (hp : p.Prime) (hl : 3 < p) (hN : p ∣ n+1 ∨ p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    ∃ g ∈ (toPermHom f.Gal A).range, g.IsCycle ∧ g.support.card = p-2 := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h1 : 1 ≤ ((n+2)*(n+2-1)).factorization p := by
    rw [show n+2-1 = n+1 by omega,← hp.dvd_iff_one_le_factorization (by positivity)]
    exact hp.dvd_mul.mpr hN.symm
  obtain ⟨σ,hσ,hk⟩ := isolate hp hl rfl h1 Q hc x hx hu he hr
  refine ⟨_,⟨σ,rfl⟩,hσ,?_⟩
  rw [← Equiv.Perm.IsCycle.orderOf (show (toPermHom f.Gal A σ).IsCycle from hσ)]
  exact hk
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
namespace SunFrobBlocks
open Polynomial Finset NumberField MulAction
variable {A F : Type} [Fintype A] [Field F] {d p m : ℕ}
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

lemma lift_frob [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ σ : Gal(L/ℚ), ∀ x : 𝓞 L, Ideal.Quotient.mk Q (σ • x) = (Ideal.Quotient.mk Q x)^p := by
  have h : Nat.card (ℤ ⧸ Q.under ℤ) = p := by
    rw [← show Ideal.span {(p : ℤ)} = Q.under ℤ from Q.over_def _]
    rw [Nat.card_congr (Int.quotientSpanEquivZMod (p : ℤ)).toEquiv, Nat.card_eq_fintype_card,
      ZMod.card,Int.natAbs_natCast]
  obtain ⟨σ,hσ⟩ := IsArithFrobAt.exists_of_isInvariant ℤ Gal(L/ℚ) Q
  refine ⟨σ,fun x => ?_⟩
  rw [← map_pow,Ideal.Quotient.eq]
  have hh : σ • x - x ^ Nat.card (ℤ ⧸ Q.under ℤ) ∈ Q := hσ x
  rwa [h] at hh
end SunFrobBlocks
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

lemma level_orbit (hp2 : 2 ≤ p) (ha : ((n+2)*(n+2-1)).factorization p = a)
    (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hj0 : 0 < j) (hj : j < a) (P : Ideal (𝓞 L)) [P.IsMaximal] [P.LiesOver (Ideal.span {(p : ℤ)})] :
    ∃ i : A, (orbit (P.inertia Gal(L/ℚ)) i).ncard = width p j ∧
       ∀ k, k ∈ orbit (P.inertia Gal(L/ℚ)) i ↔ width p j * ord P (1-x k) = P.ramificationIdx ℤ := by
  classical
  let w (i : A) := ord P (1-x i)
  let e := P.ramificationIdx ℤ
  have hpos : 0 < e := (ram_exact (p := p) P).pos.mpr ((under_nat (p := p) P).mpr (dvd_refl _))
  have hw (i : A) : Exact P (1-x i) (w i) := exact_ord P (sub_ne_zero.mpr (hu i).symm)
  have hv (i : A) (h : 0 < w i) := root_order (by omega : 0 < a) hpos hp2 ha rfl (hr i) (hw i) h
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
end SunBinary
namespace SunIndex
variable {p a n : ℕ}

lemma three_neighbor (ha : 1 < a) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 3^a+1 := by
  have h8 : ¬ 8 ∣ 3^a+1 := by
    have h : 3^a % 8 = 1 ∨ 3^a % 8 = 3 := by
      clear ha
      induction a with
      | zero => decide
      | succ a ih =>
        rw [pow_succ,Nat.mul_mod]
        rcases ih with h|h <;> rw [h] <;> decide
    omega
  have h3 : ¬ 3 ∣ 3^a+1 := by
    intro h
    exact Nat.prime_three.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 3 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  have he : 3^a+1 = 2^(3^a+1).primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 3 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hl := Nat.pow_le_pow_right (by decide : 0 < 3) ha
  have hlt : 3 ≤ (3^a+1).primeFactorsList.length := by
    by_contra! hh
    interval_cases h : (3^a+1).primeFactorsList.length <;> norm_num at he <;> omega
  apply h8
  conv_rhs => rw [he]
  exact pow_dvd_pow 2 hlt

lemma two_neighbor (ha : 1 < a) (hne : a ≠ 3) :
    ∃ q : ℕ, q.Prime ∧ 3 < q ∧ q ∣ 2^a+1 := by
  have h2 : ¬ 2 ∣ 2^a+1 := by
    intro h
    exact Nat.prime_two.not_dvd_one ((Nat.dvd_add_right (dvd_pow_self 2 (by omega : a ≠ 0))).mp h)
  by_contra! hn
  let m := (2^a+1).primeFactorsList.length
  have he : 2^a+1 = 3^m := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by positivity)
    intro q hp hd
    have := hp.two_le
    have hh : q ≠ 2 := by rintro rfl; contradiction
    by_contra hh'
    exact hn q hp (by omega) hd
  have hm : 0 < m := by by_contra! h;rw [Nat.eq_zero_of_le_zero h,pow_zero] at he;have := Nat.two_pow_pos a;omega
  have hd : 3 ∣ 2^a+1 := by rw [he];exact dvd_pow_self _ hm.ne'
  have ho : Odd a := by
    rcases a.even_or_odd with h|h
    · rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat,
        show (2:ZMod 3) = -1 by decide,h.neg_one_pow] at hd
      exact ((by decide : (1:ZMod 3)+1 ≠ 0) hd).elim
    exact h
  have h5 : 5 ≤ a := by obtain ⟨l,hl⟩ := ho;omega
  have hbig : 3*a < 2^a+1 := by
    clear he hd ho hm hn h2 ha hne m
    induction a,h5 using Nat.le_induction with
    | base => decide
    | succ a h ih => rw [pow_succ];omega
  have hv := padicValNat.pow_add_pow (by decide : Odd 3) (by decide : 3 ∣ 2+1)
    (by decide : ¬3 ∣ 2) ho
  rw [one_pow,he,← Nat.factorization_def _ Nat.prime_three,Nat.prime_three.factorization_pow,
    Finsupp.single_eq_same,show 2+1 = 3 from rfl,padicValNat.self (by decide : 1 < 3)] at hv
  have hle : 3^padicValNat 3 a ≤ a :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  rw [he,hv,pow_add,pow_one] at hbig
  omega
end SunIndex
namespace SunFrob
open NumberField MulAction Polynomial OeisA217785 SunNewton Finset Equiv
open OMA.R_OeisA217785_conjecture_4_R1_H1_R1
open scoped Classical
variable {n p : ℕ} {A R K : Type} [CommRing R] [IsDomain R] [Field K]

lemma different (f : R →+* K) (x : A → R) (hx : Function.Injective x)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R))
    (hN : ((n+1 : ℕ) : K) ≠ 0) (hM : ((n+2 : ℕ) : K) ≠ 0)
    (hu : ∀ i, f (x i) ≠ 1) : Function.Injective (fun i => f (x i)) := by
  intro i j hij
  change f (x i) = f (x j) at hij
  by_contra h
  have hs : (∑ k ∈ range (n+2), x i^k * x j^(n+2-1-k)) = ((n+2 : ℕ) : R) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr (hx.ne h))
    rw [geom_sum₂_mul,hr,hr]
    push_cast;ring
  have ht := congrArg f hs
  simp only [map_sum,map_mul,map_pow,← hij,map_natCast,geom_sum₂_self] at ht
  have ht' : f (x i)^(n+1) = 1 := by
    apply mul_left_cancel₀ hM
    rwa [mul_one]
  have hv := congrArg f (hr i)
  rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,pow_succ,ht'] at hv
  apply hu i
  apply mul_left_cancel₀ hN
  linear_combination -hv

set_option maxHeartbeats 800000 in
theorem lift (hp : p.Prime) (hpN : ¬p ∣ n+1) (hpM : ¬p ∣ n+2) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    Fintype.card A = n ∧
    ∃ (σ : Perm A), σ ∈ (toPermHom f.Gal A).range ∧
    ∃ (K : Type) (_ : Field K) (_ : CharP K p) (r : A → K),
      Function.Injective r ∧ (∀ i, r i ≠ 1) ∧
      (∀ i, r i ^ (n+2) = ((n+2 : ℕ) : K)*r i - ((n+1 : ℕ) : K)) ∧
      ∀ d i, r ((σ^d) i) = r i ^ (p^d) := by
  intro f A
  let L := f.SplittingField
  have hs : f.Separable := separable n
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact p.Prime := ⟨hp⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (exact_degree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {(p : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let q := Ideal.Quotient.mk Q
  have hpf : (p : K) = 0 := by
    rw [← map_natCast q]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  let : CharP K p := (CharP.charP_iff_prime_eq_zero hp).mpr hpf
  have hN : ((n+1 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpN
  have hM : ((n+2 : ℕ) : K) ≠ 0 := mt (CharP.cast_eq_zero_iff K p _).mp hpM
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  let r (i : A) := q (x i)
  have hu (i : A) : r i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-r i) = 0 := prod_eq_zero (mem_univ i) (sub_eq_zero.mpr hi.symm)
    have h := congrArg q ho
    simp only [map_mul,map_prod,map_sub,map_one,map_natCast] at h
    rw [ht,mul_zero] at h
    exact mul_ne_zero hN hM h.symm
  obtain ⟨τ,hτ⟩ := SunFrobBlocks.lift_frob (p := p) Q
  let σ : Perm A := toPermHom f.Gal A τ
  refine ⟨hc,σ,⟨τ,rfl⟩,K,inferInstance,inferInstance,r,different q x hx hr hN hM hu,hu,?_,?_⟩
  · intro i
    have h := congrArg q (hr i)
    rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,← Nat.cast_succ] at h
    exact h
  · intro d i
    induction d with
    | zero => simp
    | succ d ih =>
      have h (j : A) : r (σ j) = r j ^ p := by
        change q (x (τ • j)) = _
        rw [he]; exact hτ _
      rw [pow_succ',Perm.mul_apply,h,ih,← pow_mul,pow_succ]
end SunFrob
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction SunFamilies
open scoped Classical

lemma six_root {K : Type} [Field K] [CharP K 3] (x : K)
    (hx : x ≠ 1) (he : x^8 = ((8 : ℕ) : K)*x - ((7 : ℕ) : K)) :
    x^9 ≠ x ∧ x^27 ≠ x := by
  have h3 : (3:K) = 0 := by simpa using CharP.cast_eq_zero K 3
  have hf : x^8 + x + 1 = 0 := by
    norm_num at he
    linear_combination he + (3*x-2)*h3
  have hn : x ≠ 0 := by rintro rfl;simp at hf
  constructor
  · intro h
    have h₁ : x^8 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    apply hx
    linear_combination hf - h₁ - h3
  · intro h
    have h₁ : x^26 = 1 := mul_right_cancel₀ hn (by rw [← pow_succ,one_mul,h])
    have ht : x^5+x^2+1 = 0 := by
      have h₂ : x^8 = -(x+1) := by linear_combination hf
      rw [show 26 = 8*3+2 by decide,pow_add,pow_mul,h₂,neg_pow,add_pow_char,one_pow] at h₁
      linear_combination -h₁
    apply hx
    linear_combination (x^2+x-1)*hf + (-x^5-x^4+x^3+x^2+x)*ht - (x^3+x^2)*h3

lemma six_perm {A : Type} [Fintype A] (hc : Fintype.card A = 6) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i ∧ (σ^3) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i).1 (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 4 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i).1 (by simpa [hn] using hv)
    · exact (h i).2 (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem six : Cycle 6 := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 6) (p := 3) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply six_perm hc
  intro i
  obtain ⟨h2,h3⟩ := six_root (x i) (hu i) (hx i)
  constructor
  · intro h;exact h2 ((hf 2 i).symm.trans (congrArg x h))
  · intro h;exact h3 ((hf 3 i).symm.trans (congrArg x h))
end SunFrob
namespace SunTower
open NumberField SunNewton MulAction
open scoped Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

lemma lift_residue (Q : Ideal (𝓞 L)) [Q.IsMaximal] (x : 𝓞 L) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ x-c ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  let q := Q.under (𝓞 M)
  let : q.IsMaximal := Ideal.IsMaximal.under _ Q
  let : Field (𝓞 M ⧸ q) := Ideal.Quotient.field _
  let : Field (𝓞 L ⧸ Q) := Ideal.Quotient.field _
  have htop : Q.inertia Gal(L/M) = ⊤ := by
    let e := IntermediateField.subgroupEquivAlgEquiv I
    apply top_unique
    intro g _
    obtain ⟨σ,rfl⟩ := e.surjective g
    intro y
    exact σ.prop y
  have hs : stabilizer Gal(L/M) Q = ⊤ := top_unique
    (htop ▸ (Ideal.inertia_le_stabilizer (M := Gal(L/M)) Q))
  have hc := Ideal.card_stabilizer_eq_card_inertia_mul_finrank q Q (G := Gal(L/M))
  rw [htop,hs,Subgroup.card_top] at hc
  have he : Q.inertiaDeg (𝓞 M) = 1 :=
    (mul_eq_left₀ (Nat.card_pos (α := Gal(L/M))).ne').mp hc.symm
  rw [Ideal.inertiaDeg_eq_of_isMaximal q Q] at he
  obtain ⟨y,hy⟩ := (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp he).2 (Ideal.Quotient.mk Q x)
  obtain ⟨z,rfl⟩ := Ideal.Quotient.mk_surjective y
  refine ⟨algebraMap (𝓞 M) (𝓞 L) z,?_,Ideal.Quotient.eq.mp hy.symm⟩
  intro σ
  exact Subtype.ext ((IntermediateField.mem_fixedField_iff I _).mp z.val.prop σ.val σ.prop)
end SunTower
namespace SunTower
open NumberField SunNewton MulAction Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p s d w : ℕ} [Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]

lemma fixed_dvd (p : ℕ) [Fact p.Prime] (Q : Ideal (𝓞 L)) [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})] {b : 𝓞 L}
    (hb : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • b = b) (hd : Exact Q b d) :
    Q.ramificationIdx ℤ ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let M := IntermediateField.fixedField I
  have h : (b : L) ∈ M := by
    apply (IntermediateField.mem_fixedField_iff I _).mpr
    intro σ hσ
    exact congrArg (fun y : 𝓞 L => (y : L)) (hb ⟨σ,hσ⟩)
  let m : M := ⟨b,h⟩
  have hm : IsIntegral ℤ m :=
    (isIntegral_algebraMap_iff (algebraMap M L).injective).mp b.prop
  exact order_fixed p Q ⟨m,hm⟩ d hd

include p in
lemma sub_order {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {C : A} {z : 𝓞 L}
    (hsize : (orbit (Q.inertia Gal(L/ℚ)) C).ncard = s)
    (hidx : s*w = Q.ramificationIdx ℤ) (hs : 0 < s)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • C = C → σ.val • z = z)
    (hd : Exact Q z d) : w ∣ d := by
  let I := Q.inertia Gal(L/ℚ)
  let B := orbit I C
  choose g hg using (show ∀ x : B, ∃ σ : I, σ • C = x.val from fun x => x.prop)
  let b (x : B) := (g x).val • z
  have he (σ : I) (x : B) : σ.val • b x = b (σ • x) := by
    have ht : ((g (σ • x))⁻¹ * (σ*g x)) • C = C := by
      rw [mul_smul,mul_smul,hg]
      exact inv_smul_eq_iff.mpr (hg (σ • x)).symm
    have hu := h _ ht
    rw [Subgroup.coe_mul,Subgroup.coe_inv,mul_smul,inv_smul_eq_iff,Subgroup.coe_mul,mul_smul] at hu
    exact hu
  let : Fintype B := Fintype.ofFinite _
  have hv : ∀ x : B, Exact Q (b x) d := fun x => exact_smul _ hd
  have hb : Exact Q (∏ x, b x) (s*d) := by
    have hcard : Fintype.card B = s := by
      rw [← Nat.card_eq_fintype_card]
      exact hsize
    rw [← hcard,← card_univ,← smul_eq_mul,← sum_const]
    exact exact_prod (over_ne p Q) b (fun _ => d) hv univ
  have hi (σ : I) : σ.val • (∏ x, b x) = ∏ x, b x := by
    rw [Finset.smul_prod']
    simp_rw [he]
    exact Equiv.prod_comp (MulAction.toPerm σ : Equiv.Perm B) b
  have hu := fixed_dvd p Q hi hb
  rw [← hidx] at hu
  exact Nat.dvd_of_mul_dvd_mul_left hs hu
end SunTower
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

omit [IsDomain R] in
lemma flip {P : Ideal R} {r : R} {d : ℕ} (h : Exact P (1-r) d) : Exact P (r-1) d := by
  rw [← neg_sub]
  simp only [Exact,neg_mem_iff]
  exact h
end SunTower
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDomain R] [Fintype A] {n : ℕ}

noncomputable def diff (x : A → R) (i : A) : Option A → R
  | none => x i - 1
  | some k => if k = i then x i - 1 else x i - x k

omit [IsDomain R] [Fintype A] in
lemma diff_ne (x : A → R) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (i : A) (k : Option A) : diff x i k ≠ 0 := by
  cases k with
  | none => exact sub_ne_zero.mpr (hu i)
  | some k =>
    by_cases h : k = i
    · simpa [diff,h] using sub_ne_zero.mpr (hu i)
    · simpa [diff,h] using sub_ne_zero.mpr (hx.ne (Ne.symm h))

omit [IsDomain R] in
lemma augmented (x : A → R) (i : A) {M : Type} [CommMonoid M] (g : R → M) :
    (∏ k, g (diff x i k)) = g (x i-1)^2 * ∏ k ∈ univ.erase i, g (x i-x k) := by
  rw [Fintype.prod_option,← mul_prod_erase _ _ (mem_univ i),pow_two,← mul_assoc]
  simp only [diff,if_true]
  congr 1
  exact prod_congr rfl (fun k hk => by rw [if_neg (mem_erase.mp hk).1])

lemma centered (hc : Fintype.card A = n) (x : A → R)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : R)+1)*x i - ((n+1 : ℕ) : R)) (i : A)
    (k : ℕ) (hk : 1 ≤ k) :
    (∏ j, (X + C (diff x i j))).coeff k =
      x i ^ (n+2-(k+1)) * ((n+2).choose (k+1) : R) := by
  have h := congrArg (fun f : R[X] => f.comp (X + C (x i))) (SunResidue.sparse_factor hc x hx hu hr)
  simp only [mul_comp,Polynomial.prod_comp,sub_comp,X_comp,C_comp,one_comp,pow_comp,add_comp] at h
  simp only [← add_sub_assoc] at h
  rw [← mul_prod_erase _ _ (mem_univ i),add_sub_cancel_right] at h
  rw [← coeff_mul_X,augmented x i (fun r => X+C r)]
  simp only [map_sub,map_one,← add_sub_assoc]
  rw [show (X + C (x i) - 1)^2 * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * X =
      X * (∏ j ∈ univ.erase i, (X + C (x i) - C (x j))) * (X + C (x i) - 1)^2 by ring,
      h,coeff_sub,coeff_add,coeff_X_add_C_pow,coeff_C,if_neg (by omega),coeff_C_mul,
      coeff_add,coeff_X,coeff_C]
  simp [show k ≠ 0 by omega]
end SunWild
namespace SunWild
open SunNewton Finset
variable {a l i M k u e : ℕ}

lemma convex (hl : l < a) (hi : i ≤ a)
    (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) :
    (a-(l+1))*u + 2^(l+1) ≤ (a-i)*u + 2^i ∧
      (u < 2^(l+1) → l+1 < i → (a-(l+1))*u + 2^(l+1) < (a-i)*u + 2^i) := by
  rcases le_or_gt i (l+1) with h|h
  · refine ⟨?_,by omega⟩
    suffices ∀ j, i ≤ j → j ≤ l+1 → (a-j)*u + 2^j ≤ (a-i)*u + 2^i from this _ h le_rfl
    intro j hj
    induction j,hj using Nat.le_induction with
    | base => exact fun _ => le_rfl
    | succ j _ ih =>
      intro hj
      have hh := (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ l)).trans hu
      specialize ih (by omega)
      rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul] at ih
      rw [pow_succ]
      omega
  have step (j : ℕ) (hj : l+1 ≤ j) (ha : j+1 ≤ a) :
      (a-j)*u + 2^j ≤ (a-(j+1))*u + 2^(j+1) ∧
      (u < 2^(l+1) → (a-j)*u + 2^j < (a-(j+1))*u + 2^(j+1)) := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hj
    rw [show a-j = a-(j+1)+1 by omega,add_mul,one_mul,pow_succ 2 j]
    omega
  have hh : l+1 ≤ i := h.le
  clear h
  induction i,hh using Nat.le_induction with
  | base => exact ⟨le_rfl,by omega⟩
  | succ i h ih =>
    have hle := (ih (by omega)).1
    exact ⟨hle.trans (step i h hi).1,fun h' _ => hle.trans_lt ((step i h hi).2 h')⟩

lemma vertex (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (hk : k+1 ≤ M) (hu : 2^l ≤ u) (hu' : u ≤ 2^(l+1)) (he : 0 < e)
    {v : ℕ} (hv : (k = 0 → a*e ≤ v) ∧
      (0 < k → (M.choose (k+1)).factorization 2 * e ≤ v)) :
    u*((a-(l+1))*e)+(2^(l+1)-1)*e ≤ u*v+k*e ∧
    (u < 2^(l+1) → 2^(l+1)-1 < k → u*((a-(l+1))*e)+(2^(l+1)-1)*e < u*v+k*e) := by
  obtain ⟨i,hi,hk',hv'⟩ : ∃ i ≤ a, 2^i ≤ k+1 ∧ (a-i)*e ≤ v := by
    by_cases h : k = 0
    · exact ⟨0,by omega,by simp,hv.1 h⟩
    obtain ⟨i,hi,hk',hv'⟩ := dominates Nat.prime_two (by omega : 2 ≤ k+1) hk
    rw [ha] at hi hv'
    refine ⟨i,hi,?_,(Nat.mul_le_mul_right _ hv').trans (hv.2 (by omega))⟩
    unfold node at hk'
    split at hk'
    · subst i; simp
    · exact hk'
  have hpos : 0 < 2^(l+1) := by positivity
  have h1 : u*((a-(l+1))*e)+(2^(l+1)-1)*e + e = ((a-(l+1))*u+2^(l+1))*e := by
    rw [add_assoc,← Nat.succ_mul,show Nat.succ (2^(l+1)-1) = 2^(l+1) by omega];ring
  have h2 : (a-i)*u*e ≤ u*v := by rw [mul_right_comm,mul_comm];exact Nat.mul_le_mul_left _ hv'
  have hh := convex hl hi hu hu'
  have h3 := Nat.mul_le_mul_right e hh.1
  rw [add_mul ((a-i)*u)] at h3
  have h4 := Nat.mul_le_mul_right e hk'
  rw [add_mul,one_mul] at h4
  constructor
  · omega
  intro h hlt
  rcases hk'.eq_or_lt with hh'|hh'
  · have hlt' : l+1 < i := lt_of_not_ge fun hn => by
      have := Nat.pow_le_pow_right (by decide : 0 < 2) hn
      omega
    have h5 := Nat.mul_lt_mul_of_pos_right (hh.2 h hlt') he
    rw [add_mul ((a-i)*u)] at h5
    omega
  have h5 := Nat.mul_lt_mul_of_pos_right hh' he
  rw [add_mul,one_mul] at h5
  omega
end SunWild
namespace SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {R A : Type} [CommRing R] [IsDedekindDomain R] [Fintype A]
    {Q : Ideal R} [Q.IsMaximal] {a l M e : ℕ}

set_option maxHeartbeats 700000 in
lemma closest (h0 : Q ≠ ⊥) (he : 0 < e) (hc : Fintype.card A + 1 = M)
    (ha : (M*(M-1)).factorization 2 = a) (hl : l < a)
    (x : A → R) (w : A → ℕ) (hw : ∀ i, Exact Q (x i) (w i))
    (hlo : ∀ k ≤ Fintype.card A, ∀ v, Exact Q ((∏ i, (X+C (x i))).coeff k) v →
      (k = 0 → a*e ≤ v) ∧ (0 < k → (M.choose (k+1)).factorization 2*e ≤ v))
    (hv : Exact Q ((∏ i, (X+C (x i))).coeff (2^(l+1)-1)) ((a-(l+1))*e))
    (s : Finset A) (hs : ∀ i, i ∈ s ↔ 2^l*w i < e) :
    Fintype.card A - s.card + 1 = 2^(l+1) ∧
    (∑ i ∈ s, w i) = (a-(l+1))*e ∧ (∀ i ∈ s, 2^(l+1)*w i ≤ e) := by
  have hM : 2 ≤ M := by
    by_contra! hh
    rw [show M = 1 by omega] at ha
    simp at ha
    omega
  have ht : 2^(l+1) ≤ M := by
    simpa only [node,if_neg (Nat.succ_ne_zero l)] using
      (node_le Nat.prime_two hM (by rw [ha];omega : l+1 ≤ _))
  have hv' := threshold_exact h0 x w hw s hs
  have ht' := threshold_bound h0 x w hw s hs (by omega : 2^(l+1)-1 ≤ Fintype.card A) hv
  have hu : 2^l < 2^(l+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  have hc' := vertex ha hl (by omega : Fintype.card A - s.card + 1 ≤ M) le_rfl hu.le he
    (hlo _ (Nat.sub_le _ _) _ hv')
  have hcard : Fintype.card A - s.card = 2^(l+1)-1 := by
    rcases lt_trichotomy (Fintype.card A - s.card) (2^(l+1)-1) with h|h|h
    · exact (hc'.1.not_gt (ht'.2 h)).elim
    · exact h
    · exact (ht'.1.not_gt (hc'.2 hu h)).elim
  rw [hcard] at hv'
  have heq := hv'.unique hv
  refine ⟨by omega,heq,?_⟩
  let t := univ.filter (fun i => 2^(l+1)*w i < e)
  have htf (i : A) : i ∈ t ↔ 2^(l+1)*w i < e := by simp [t]
  have hv'' := threshold_exact h0 x w hw t htf
  have hle := (vertex ha hl (by omega : Fintype.card A - t.card + 1 ≤ M) hu.le le_rfl he
    (hlo _ (Nat.sub_le _ _) _ hv'')).1
  rw [← heq,← hcard,scaled_cost,scaled_cost] at hle
  intro i hi
  by_contra! h
  apply hle.not_gt
  apply sum_lt_sum
  · intro k _
    split_ifs with hh hh' hh'
    · exact le_rfl
    · exact ((htf _).mp hh).le
    · exact le_of_not_gt (mt (htf _).mpr hh)
    · exact le_rfl
  · exact ⟨i,mem_univ i,by rw [if_pos hi,if_neg (mt (htf i).mp (by omega))];exact h⟩
end SunWild
namespace SunSimple
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical Pointwise
variable {R : Type} [CommRing R] {Q : Ideal R} {p m e w : ℕ} {x u v : R}

lemma mem_mul {r s : ℕ} (hu : u ∈ Q^r) (hv : v ∈ Q^s) :
    u*v ∈ Q^(r+s) := by rw [pow_add];exact Ideal.mul_mem_mul hu hv

lemma mem_pow (hu : u ∈ Q^w) (k : ℕ) : u^k ∈ Q^(k*w) := by
  rw [mul_comm,pow_mul]
  exact Ideal.pow_mem_pow hu k

lemma linear (x : R) (hu : u ∈ Q^w) (m : ℕ) :
    (x+u)^m-x^m-(m:R)*x^(m-1)*u ∈ Q^(2*w) := by
  by_cases hm : 2 ≤ m
  · rw [← taylor x u hm]
    apply Ideal.sum_mem
    intro k hk
    exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
      (Ideal.pow_le_pow_right (Nat.mul_le_mul_right _ (mem_Icc.mp hk).1) (mem_pow hu k)))
  · interval_cases m <;> simp

lemma raise (hp : p.Prime) (he : (p:R) ∈ Q^e) (hu : u ∈ Q^w) :
    ((u+1)^p-1)-(u^p+p*u) ∈ Q^(e+2*w) := by
  obtain ⟨c,hc⟩ := expansion_p hp u
  rw [hc,show u^p+(p:R)*u*(1+u*c)-(u^p+p*u) = p*(u^2*c) by ring]
  exact mem_mul he (Ideal.mul_mem_right _ _ (mem_pow hu 2))

lemma raise_error (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (h : u-v ∈ Q^(2*w)) : u^p-v^p ∈ Q^(e+2*w) := by
  let z := u-v
  have hz : z ∈ Q^(2*w) := h
  have hsum := taylor v z hp.two_le
  have hs : (∑ k ∈ Icc 2 p, z^k*v^(p-k)*(p.choose k : R)) ∈ Q^(e+2*w) := by
    apply Ideal.sum_mem
    intro k hk
    obtain ⟨hk,hk'⟩ := mem_Icc.mp hk
    rcases hk'.eq_or_lt with h'|h'
    · subst k
      have hle : e+2*w ≤ p*(2*w) := by
        rw [mul_left_comm,hw]
        have := Nat.mul_le_mul_right w hp.two_le
        omega
      exact Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _
        (Ideal.pow_le_pow_right hle (mem_pow hz p)))
    obtain ⟨b,hb⟩ := hp.dvd_choose_self (by omega) h'
    rw [hb,Nat.cast_mul,mul_comm _ ((p:R)*(b:R))]
    refine mem_mul (Ideal.mul_mem_right _ _ he) (Ideal.mul_mem_right _ _ ?_)
    exact Ideal.pow_mem_of_mem _ hz k (by omega)
  rw [hsum,show v+z=u by unfold z;ring] at hs
  have hl := mem_mul (Ideal.mul_mem_right (v^(p-1)) _ he) hz
  simpa using (Q^(e+2*w)).add_mem hs hl
end SunSimple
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

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma linear_x (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) : (m:R)*(x-a)-a*y ∈ Q^(2*w) := by
  have h := linear a hu m
  rw [add_sub_cancel] at h
  have hh := (Q^(2*w)).add_mem h ha
  have h1 := Ideal.mul_mem_left _ (-a) hh
  have h2 := Ideal.mul_mem_left _ (-(m:R)*(x-a)) ha
  convert (Q^(2*w)).add_mem h1 h2 using 1
  rw [hy]
  have he : a^m = a*a^(m-1) := by rw [← pow_succ',Nat.sub_add_cancel hm]
  linear_combination ((m:R)*(x-a))*he

lemma formula_left (h0 : Q ≠ ⊥) (hp : p.Prime) (he : (p:R) ∈ Q^e) (hw : p*w = e)
    (hm : 0 < m) (hm' : (m:R) ∉ Q) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : x*((y+1)^p-1) = p*m*(x-1)) :
    a*y^p - (p:R)*(a-1)*(m-y) ∈ Q^(e+2*w) := by
  let J := Q^(e+2*w)
  have ht := linear_x hm hu ha hy
  have ht' : (m:R)*(x-a)-x*y ∈ Q^(2*w) := by
    have h := mem_mul hu hy'
    rw [← two_mul] at h
    convert (Q^(2*w)).sub_mem ht h using 1
    ring
  have hr := Ideal.mul_mem_left _ x (raise hp he hy')
  rw [mul_sub, hx] at hr
  have h1 : x*y^p-(p:R)*m*(a-1) ∈ J := by
    convert J.sub_mem (mem_mul he ht') hr using 1
    ring
  have hpow := mem_pow hy' p
  rw [hw] at hpow
  apply cancel (w := e+2*w) h0 (unit hm')
  rw [zero_add]
  convert J.sub_mem (Ideal.mul_mem_left _ ((m:R)-y) h1) (mem_mul hpow ht') using 1
  ring

omit [IsDedekindDomain R] [Q.IsMaximal] in
lemma formula_right (hp : p.Prime) (he : (p:R) ∈ Q^e)
    (hm : 0 < m) (hu : x-a ∈ Q^w) (ha : a^m-1 ∈ Q^(2*w))
    (hy : y = x^m-1) (hy' : y ∈ Q^w)
    (hx : (y+1)^p-1 = p*m*(x-1)) :
    y^p - (p:R)*(a-1)*(m+y) ∈ Q^(e+2*w) := by
  have ht := linear_x hm hu ha hy
  have hr := raise hp he hy'
  rw [hx] at hr
  convert (Q^(e+2*w)).sub_mem (mem_mul he ht) hr using 1
  ring
end SunSimple
namespace SunSimple
open SunTower SunNewton
variable {R : Type} [CommRing R] [IsDedekindDomain R] {Q : Ideal R} [Q.IsMaximal]
    {p e w : ℕ} {x y u v b d c m ε : R}

lemma compare (h0 : Q ≠ ⊥) (hp : p.Prime) (he : Exact Q (p:R) e) (hw : p*w = e)
    (hm : m ∉ Q) (hε : ε ∉ Q) (hu : u ∉ Q) (hd : d ∉ Q)
    (hx : Exact Q x w) (hw' : 0 < w)
    (h1 : u*x^p-p*b*(m+ε*x) ∈ Q^(e+2*w))
    (h2 : v*y^p-p*d*(m+ε*y) ∈ Q^(e+2*w))
    (hc : y-c*x ∈ Q^(2*w))
    (hfix : v*c^p*b-u*d ∈ Q → v*c^p*b-u*d ∈ Q^e) : v*b-u*d ∈ Q := by
  let J := Q^(e+2*w)
  let K := Q^(2*w)
  let D := v*c^p*b-u*d
  have hpow := raise_error hp he.1 hw hc
  rw [mul_pow] at hpow
  have hlin : D*m+ε*((v*c^p*b)*x-(u*d)*y) ∈ K := by
    apply cancel h0 he
    have h := J.sub_mem (J.sub_mem (Ideal.mul_mem_left _ u h2)
      (Ideal.mul_mem_left _ (v*c^p) h1)) (Ideal.mul_mem_left _ (u*v) hpow)
    convert h using 1
    unfold D
    ring
  have hd' : D ∈ Q := by
    have hx' := hx.pos.mp hw'
    have hy : y ∈ Q := by
      have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hc
      rw [pow_one] at ht
      simpa using Q.add_mem ht (Ideal.mul_mem_left Q c hx')
    have ht := Ideal.pow_le_pow_right (show 1 ≤ 2*w by omega) hlin
    rw [pow_one] at ht
    have h' := Q.sub_mem ht (Ideal.mul_mem_left Q ε (Q.sub_mem
      (Ideal.mul_mem_left Q (v*c^p*b) hx') (Ideal.mul_mem_left Q (u*d) hy)))
    rw [add_sub_cancel_right] at h'
    exact (Ideal.IsPrime.mem_or_mem inferInstance h').resolve_right hm
  have hD : D ∈ K := Ideal.pow_le_pow_right
    (by rw [← hw];exact Nat.mul_le_mul_right _ hp.two_le : 2*w ≤ e) (hfix hd')
  have hlast : ε*(u*d)*(1-c)*x ∈ K := by
    have h3 := K.sub_mem hlin (Ideal.mul_mem_right (m+ε*x) K hD)
    convert K.add_mem h3 (Ideal.mul_mem_left K (ε*(u*d)) hc) using 1
    unfold D
    ring
  have hε' : ε*(u*d) ∉ Q := fun h => (Ideal.IsPrime.mem_or_mem inferInstance
    ((Ideal.IsPrime.mem_or_mem inferInstance h).resolve_left hε)).elim hu hd
  have hcx : (1-c)*x ∈ Q^(w+w) := by
    rw [mul_assoc] at hlast
    apply cancel h0 (unit hε')
    rw [zero_add,← two_mul];exact hlast
  rw [mul_comm] at hcx
  have h1c : 1-c ∈ Q := by
    have ht := Ideal.pow_le_pow_right (show 1 ≤ w from hw') (cancel h0 hx hcx)
    simpa using ht
  have hh := Ideal.mem_of_dvd Q (sub_dvd_pow_sub_pow 1 c p) h1c
  rw [one_pow] at hh
  convert Q.add_mem hd' (Ideal.mul_mem_left Q (v*b) hh) using 1
  ring
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m e w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Finite A] [MulAction (Q.inertia Gal(L/ℚ)) A]
    {i : A} {x y z : 𝓞 L}

include p in
lemma fixed_high (h : ∀ σ : Q.inertia Gal(L/ℚ), σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^(Q.ramificationIdx ℤ) := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (fixed_dvd p Q h hv))

lemma point_order (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hx : x ∈ Q) : x ∈ Q^w := by
  by_cases h0 : x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  exact hv.lower (Nat.le_of_dvd (hv.pos.mpr hx) (sub_order (p := p) hs hidx hp.out.pos h hv))

lemma ratio (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (h' : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • y = y)
    (hx : Exact Q x w) (hy : Exact Q y w) :
    ∃ c : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • c = c) ∧ y-c*x ∈ Q^(2*w) := by
  obtain ⟨b,hb⟩ := expand hx hy.1 (over_ne p Q)
  obtain ⟨c,hc,hbc⟩ := lift_residue Q b
  refine ⟨c,hc,?_⟩
  have hmem : y-c*x ∈ Q^(w+1) := by
    have hm := Ideal.mul_mem_mul hx.1 hbc
    rw [← pow_succ] at hm
    convert (Q^(w+1)).add_mem hb hm using 1
    ring
  by_cases h0 : y-c*x = 0
  · simp [h0]
  have hv := exact_ord Q h0
  obtain ⟨d,hd⟩ := sub_order (p := p) hs hidx hp.out.pos (by
    intro σ hσ
    rw [smul_sub,smul_mul',h σ hσ,h' σ hσ,hc σ]) hv
  have hlt : w < ord Q (y-c*x) :=
    lt_of_not_ge (fun hn => hv.2 (Ideal.pow_le_pow_right (Nat.succ_le_succ hn) hmem))
  have hd' : 2 ≤ d := by
    by_contra! hn
    have := Nat.mul_le_mul_left w (by omega : d ≤ 1)
    omega
  apply hv.lower
  rw [hd,mul_comm 2]
  exact Nat.mul_le_mul_left _ hd'

lemma constant (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hidx : p*w = Q.ramificationIdx ℤ)
    (h : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ.val • x = x)
    (hy : x^m-1 ∈ Q) :
    ∃ a : 𝓞 L, (∀ σ : Q.inertia Gal(L/ℚ), σ.val • a = a) ∧ x-a ∈ Q^w ∧
      a^m-1 ∈ Q^(2*w) := by
  obtain ⟨a,ha,hxa⟩ := lift_residue Q x
  refine ⟨a,ha,point_order hs hidx (fun σ hσ => by rw [smul_sub,h σ hσ,ha σ]) hxa,?_⟩
  have hm : a^m-1 ∈ Q := by
    have h1 := Ideal.mem_of_dvd _ (sub_dvd_pow_sub_pow x a m) hxa
    simpa using Q.sub_mem hy h1
  apply Ideal.pow_le_pow_right (show 2*w ≤ Q.ramificationIdx ℤ from
    hidx ▸ Nat.mul_le_mul_right w hp.out.two_le)
  exact fixed_high (p := p) (by intro σ;rw [smul_sub,smul_pow',smul_one,ha σ]) hm
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    {n p m : ℕ} [hp : Fact p.Prime] [Q.LiesOver (Ideal.span {(p : ℤ)})] {x : 𝓞 L}

omit [NumberField L] hp in
lemma equations (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    (n+1 = p*m → x*((x^m-1+1)^p-1) = p*m*(x-1)) ∧
    (n+2 = p*m → (x^m-1+1)^p-1 = p*m*(x-1)) := by
  constructor <;> intro h <;> rw [sub_add_cancel,← pow_mul,mul_comm m,← h,← Nat.cast_mul,← h]
  · rw [mul_sub,← pow_succ',hr];ring
  · rw [hr];push_cast;ring

lemma uniform (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (hx : x ∉ Q) (hx' : 1-x ∉ Q) :
    ∃ w, 0 < w ∧ p*w = Q.ramificationIdx ℤ ∧ Exact Q (x^m-1) w := by
  let e := Q.ramificationIdx ℤ
  have h0 := over_ne p Q
  have hxi : x-1 ∉ Q := fun h => hx' (by simpa using Q.neg_mem h)
  have ht := ((ram_exact (p := p) Q).mul
    (unit (show (m:𝓞 L) ∉ Q from mt (under_nat (p := p) Q).mp hm)) h0).mul (unit hxi) h0
  rw [add_zero,add_zero] at ht
  have hv : Exact Q ((x^m)^p-1) e := by
    rcases hN with h|h
    · rw [← (equations hr).1 h,sub_add_cancel] at ht
      exact (ht.div (unit hx) h0).2
    rw [← (equations hr).2 h,sub_add_cancel] at ht
    exact ht
  have hd := exact_ord Q (show x^m-1 ≠ 0 from fun h =>
    hv.nz (by rw [sub_eq_zero.mp h,one_pow,sub_self]))
  have hpos : 0 < e := (ram_exact (p := p) Q).pos.mpr ((under_nat (p := p) Q).mpr (dvd_refl _))
  have hw : 0 < ord Q (x^m-1) := by
    apply hd.pos.mpr
    obtain ⟨c,hc⟩ := expansion_p hp.out (x^m-1)
    rw [sub_add_cancel] at hc
    apply hQ.isPrime.mem_of_pow_mem p
    have hh := hv.pos.mp hpos
    rw [hc] at hh
    exact (Q.add_mem_iff_left (Ideal.mul_mem_right _ _
      (Ideal.mul_mem_right _ _ ((under_nat (p := p) Q).mpr (dvd_refl p))))).mp hh
  refine ⟨_,hw,?_,hd⟩
  rcases raise_step (p := p) (rfl : Q.ramificationIdx ℤ = e) hd hw hv with h|h|h <;>
    change p*ord Q (x^m-1) = e <;> omega
end SunSimple
namespace SunSimple
open SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p n m : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction (Q.inertia Gal(L/ℚ)) A]

set_option maxHeartbeats 1000000 in
lemma twins (hm : ¬ p ∣ m) (hN : n+1 = p*m ∨ n+2 = p*m)
    (x : A → 𝓞 L) (he : ∀ (σ : Q.inertia Gal(L/ℚ)) (i : A), x (σ • i) = σ.val • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (i j : A) (hi : x i ∉ Q) (hi' : 1-x i ∉ Q) (hj : x j ∉ Q) (hj' : 1-x j ∉ Q)
    (hs : (orbit (Q.inertia Gal(L/ℚ)) i).ncard = p)
    (hfix : ∀ σ : Q.inertia Gal(L/ℚ), σ • i = i → σ • j = j) :
    x i-x j ∈ Q := by
  let I := Q.inertia Gal(L/ℚ)
  obtain ⟨w,hw,hidx,hx⟩ := uniform hm hN (hr i) hi hi'
  obtain ⟨w',_,hidx',hy⟩ := uniform hm hN (hr j) hj hj'
  have hh := Nat.eq_of_mul_eq_mul_left hp.out.pos (hidx.trans hidx'.symm)
  subst w'
  have hmQ : (m:𝓞 L) ∉ Q := mt (under_nat (p := p) Q).mp hm
  have hm' : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; simp at hm)
  have hxi (σ : I) (h : σ • i = i) : σ.val • x i = x i := by rw [← he,h]
  have hxj (σ : I) (h : σ • i = i) : σ.val • x j = x j := by rw [← he,hfix σ h]
  obtain ⟨a,ha,hia,ha'⟩ := constant hs hidx hxi (hx.pos.mp hw)
  obtain ⟨b,hb,hjb,hb'⟩ := constant hs hidx hxj (hy.pos.mp hw)
  obtain ⟨c,hc,hc'⟩ := ratio hs hidx (fun σ h => by rw [smul_sub,smul_pow',hxi σ h,smul_one])
    (fun σ h => by rw [smul_sub,smul_pow',hxj σ h,smul_one]) hx hy
  have hia' : x i-a ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hia
  have hjb' : x j-b ∈ Q := by simpa using Ideal.pow_le_pow_right (show 1 ≤ w from hw) hjb
  have hau : a ∉ Q := fun h => hi (by simpa using Q.add_mem hia' h)
  have hbu : b-1 ∉ Q := fun h => hj' (by simpa using Q.neg_mem (Q.add_mem hjb' h))
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have h0 := over_ne p Q
  have hp' := ram_exact (p := p) Q
  have hab : a-b ∈ Q := by
    rcases hN with hn|hn
    · have h2 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hia ha' rfl hx.1 ((equations (hr i)).1 hn)
      have h3 := formula_left h0 hp.out hp'.1 hidx hm' hmQ hjb hb' rfl hy.1 ((equations (hr j)).1 hn)
      have h4 := SunSimple.compare (ε := -1) (v := b) (b := a-1) h0 hp.out hp' hidx hmQ (by simpa using h1) hau
        hbu hx hw (by simpa [sub_eq_add_neg] using h2) (by simpa [sub_eq_add_neg] using h3)
        hc' (fixed_high (p := p) (fun σ => by
          simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      convert h4 using 1
      ring
    · have h2 := formula_right hp.out hp'.1 hm' hia ha' rfl hx.1 ((equations (hr i)).2 hn)
      have h3 := formula_right hp.out hp'.1 hm' hjb hb' rfl hy.1 ((equations (hr j)).2 hn)
      have h4 := SunSimple.compare (ε := 1) (v := 1) (b := a-1) h0 hp.out hp' hidx hmQ h1 h1
        hbu hx hw (by simpa using h2) (by simpa using h3) hc'
        (fixed_high (p := p) (fun σ => by simp only [smul_sub,smul_mul',smul_pow',smul_one,ha σ,hb σ,hc σ]))
      simpa using h4
  convert Q.sub_mem (Q.add_mem hia' hab) hjb' using 1
  ring
end SunSimple
open SunResultantProof
namespace SunFrob
open Equiv Equiv.Perm Finset Polynomial OeisA217785 MulAction
open scoped Classical

lemma four_root {K : Type} [Field K] [CharP K 7] (x : K)
    (hx : x ≠ 1) (he : x^6 = ((6 : ℕ) : K)*x - ((5 : ℕ) : K)) : x^49 ≠ x := by
  intro h
  let : Fact (Nat.Prime 7) := ⟨by decide⟩
  have h7 : (7:K) = 0 := by simpa using CharP.cast_eq_zero K 7
  have hf : x^6 + x - 2 = 0 := by
    norm_num at he
    linear_combination he + (x-1)*h7
  have h₁ : x^7 = 2*x-x^2 := by linear_combination x*hf
  have ht : 2*(2*x-x^2)-(2*x-x^2)^2 = x := by
    rw [show 49=7*7 by decide,pow_mul,h₁,sub_pow_char,mul_pow,show (x^2)^7 = (x^7)^2 from
      by rw [← pow_mul,← pow_mul,mul_comm],h₁] at h
    linear_combination h - 18*(2*x-x^2)*h7
  apply hx
  linear_combination (x^2+4*x+4)*hf + (x^4+x^3+2*x^2+5*x+4)*ht -
    (x^7+x^4-x^3-x^2+x-1)*h7

lemma four_perm {A : Type} [Fintype A] (hc : Fintype.card A = 4) (σ : Perm A)
    (h : ∀ i, (σ^2) i ≠ i) :
    σ.IsCycleOn (univ : Finset A) := by
  have hf (i : A) : σ i ≠ i := fun e => (h i) (pow_apply_eq_self_of_apply_eq_self e 2)
  have hmem (i : A) : i ∈ (σ.cycleOf i).support :=
    (mem_support_cycleOf_iff' (hf i)).mpr (SameCycle.refl _ _)
  have hl (i : A) : 3 ≤ (σ.cycleOf i).support.card := by
    have hv := (σ.isCycleOn_support_cycleOf i).pow_card_apply (hmem i)
    have hh := card_pos.mpr (show (σ.cycleOf i).support.Nonempty from ⟨_,hmem i⟩)
    by_contra! ht
    interval_cases hn : (σ.cycleOf i).support.card
    · exact hf i (by simpa [hn] using hv)
    · exact (h i) (by simpa [hn] using hv)
  refine ⟨by simp,fun i _ j _ => ?_⟩
  have ha := card_union_add_card_inter (σ.cycleOf i).support (σ.cycleOf j).support
  have hb := card_le_univ ((σ.cycleOf i).support ∪ (σ.cycleOf j).support)
  obtain ⟨k,hk⟩ := card_pos.mp (show 0 < ((σ.cycleOf i).support ∩ (σ.cycleOf j).support).card
    by have := hl i;have := hl j;omega)
  exact ((mem_support_cycleOf_iff' (hf i)).mp (mem_inter.mp hk).1).trans
    ((mem_support_cycleOf_iff' (hf j)).mp (mem_inter.mp hk).2).symm

theorem four :
    let f := (polyS 4).map (Int.castRingHom ℚ)
    ∃ σ : f.Gal, ∀ x y : f.rootSet f.SplittingField, ∃ j : ℕ, (σ ^ j) • x = y := by
  obtain ⟨hc,σ,hσ,K,hK,hpK,x,_,hu,hx,hf⟩ := lift (n := 4) (p := 7) (by decide) (by decide) (by decide)
  apply SunCycles.lift_cycle hσ
  apply four_perm hc
  intro i h
  exact four_root (x i) (hu i) (hx i) ((hf 2 i).symm.trans (congrArg x h))
end SunFrob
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
namespace SunLayer
open SunSimple SunTower SunNewton NumberField MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {p m n w : ℕ} [hp : Fact p.Prime] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(p : ℤ)})]
    {A : Type} [Fintype A] [MulAction Gal(L/ℚ) A]
    {i : A} {x y : 𝓞 L}

lemma arithmetic (hm : ¬p ∣ m) (hN : n+1 = p^2*m ∨ n+2 = p^2*m) :
    (p ∣ n+1 ∨ p ∣ n+2) ∧ ((n+2)*(n+1)).factorization p = 2 := by
  have hd : p ∣ p^2*m := dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _
  have hf : (p^2*m).factorization p = 2 := by
    rw [Nat.factorization_mul (pow_ne_zero _ hp.out.ne_zero)
      (by rintro rfl;simp at hm),Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,
      add_zero,hp.out.factorization_pow,Finsupp.single_eq_same]
  rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply]
  rcases hN with h|h
  · have hd' : p ∣ n+1 := h ▸ hd
    have hnd : ¬p ∣ n+2 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right hd').mp ha)
    exact ⟨Or.inl hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,zero_add,h,hf]⟩
  have hd' : p ∣ n+2 := h ▸ hd
  have hnd : ¬p ∣ n+1 := fun ha => hp.out.not_dvd_one ((Nat.dvd_add_right ha).mp hd')
  exact ⟨Or.inr hd',by rw [Nat.factorization_eq_zero_of_not_dvd hnd,add_zero,h,hf]⟩
end SunLayer
namespace SunFull
open scoped Classical
open Polynomial OeisA217785 MulAction
variable {n p : ℕ}

lemma found (hn : 4 ≤ n) (ho : Odd n) (hc : ¬n.Prime) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  have h3 : ¬3 ∣ n+1 ∨ ¬3 ∣ n+2 := by omega
  have h2 : ¬2 ∣ n+2 := by obtain ⟨a,ha⟩ := ho;omega
  have ht : 3 ∣ n+2 := by
    have hp := Nat.minFac_prime (show n+2 ≠ 1 by omega)
    have hd := Nat.minFac_dvd (n+2)
    have hl := hp.two_le
    have hh : (n+2).minFac ≤ 3 := by
      by_contra! h'
      exact (h _ hp h').2 hd
    have he : (n+2).minFac = 3 := by
      by_contra h'
      rw [show (n+2).minFac = 2 by omega] at hd
      contradiction
    rwa [he] at hd
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 2^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hp hd
    have := hp.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hp h').1 hd
    have hh : q ≠ 3 := by rintro rfl; omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  have hne : a ≠ 3 := by
    intro hh
    rw [hh] at he
    apply hc
    rw [show n = 7 by omega]
    decide
  obtain ⟨q,hp,hq,hd⟩ := SunIndex.two_neighbor ha hne
  rw [← he] at hd
  exact (h q hp hq).2 hd
open SunFamilies
end SunFull
namespace SunFull
open SunFamilies Polynomial OeisA217785
open scoped Classical
variable {n : ℕ}

lemma even_prime (hn : 4 ≤ n) (ho : Even n) :
    ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) := by
  by_contra! h
  obtain ⟨b,hb⟩ := ho
  let a := (n+1).primeFactorsList.length
  have he : n+1 = 3^a := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro q hq hd
    have := hq.two_le
    have hl : q ≤ 3 := by by_contra! h'; exact (h q hq h').1 hd
    have h2 : q ≠ 2 := by rintro rfl;omega
    omega
  have ha : 1 < a := by
    by_contra! h'
    interval_cases a <;> norm_num at he <;> omega
  obtain ⟨q,hq,h3,hd⟩ := SunIndex.three_neighbor ha
  rw [← he] at hd
  exact (h q hq h3).2 hd
end SunFull
end

/- SunPairs -/
section
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

lemma two_order (a : ℕ) : orderOf (2 : ZMod (3^(a+1))) = 2 * 3^a := by
  let u : ZMod (3^(a+1)) := 2
  have h4 : orderOf (u^2) = 3^a := by
    have h := ZMod.orderOf_one_add_mul_prime Nat.prime_three (by decide) 1 (by norm_num) a
    norm_num [u] at h ⊢
    exact h
  have hd : 3^a ∣ orderOf u := h4 ▸ orderOf_pow_dvd 2
  have he : u^(2*3^a) = 1 := by rw [pow_mul,← h4,pow_orderOf_eq_one]
  apply Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one he)
  apply (show Nat.Coprime 2 (3^a) from (by decide : Nat.Coprime 2 3).pow_right a).mul_dvd_of_dvd_of_dvd _ hd
  have hu : (2 : ℕ)^orderOf u ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat]
    exact pow_orderOf_eq_one u
  have h3 := hu.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero a))
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_one,Nat.cast_ofNat] at h3
  have hh := orderOf_dvd_of_pow_eq_one h3
  rwa [show orderOf (2 : ZMod 3) = 2 by
    apply orderOf_eq_prime <;> decide] at hh

lemma rotation {A : Type} [Fintype A] [Zero A] (f : Perm A) (a : ℕ)
    (h : f^(3^(a+1)) = 1) (h0 : f 0 = 0) (h' : ∀ x, (f^(3^a)) x = x → x = 0) :
    3^(a+1) ∣ Fintype.card A - 1 := by
  have hs : f.support = univ.erase 0 := by
    ext x
    simp only [mem_support,mem_erase,mem_univ,and_true]
    constructor
    · rintro hx rfl;exact hx h0
    intro hx hy
    exact hx (h' x (pow_apply_eq_self_of_apply_eq_self hy _))
  rw [← card_univ,← card_erase_of_mem (mem_univ (0 : A)),← hs,← sum_cycleType]
  apply Multiset.dvd_sum
  intro n hn
  obtain ⟨i,hi,rfl⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp
    ((dvd_of_mem_cycleType hn).trans (orderOf_dvd_of_pow_eq_one h))
  by_cases hh : a+1 ≤ i
  · exact pow_dvd_pow _ hh
  rw [cycleType,Multiset.mem_map] at hn
  obtain ⟨c,hc,hcard⟩ := hn
  have hc' := (mem_cycleFactorsFinset_iff.mp hc).1
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < c.support.card from
    (two_le_card_support_of_ne_one hc'.ne_one).trans' (by decide : 0 < 2))
  have hcx := cycle_is_cycleOf hx hc
  have hf : c^(3^a) = 1 := by
    apply orderOf_dvd_iff_pow_eq_one.mp
    change c.support.card = 3^i at hcard
    rw [hc'.orderOf,hcard]
    exact pow_dvd_pow _ (by omega)
  have he : x = 0 := h' x (by rw [← cycleOf_pow_apply_self,← hcx,hf];rfl)
  subst x
  rw [hcx] at hc
  exact ((mem_support.mp (cycleOf_mem_cycleFactorsFinset_iff.mp hc)) h0).elim
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical

abbrev B := ZMod 2

abbrev Word := ℕ → B

def shift (u : Word) (k : ℕ) : Word := fun i => u (i+k)

def Rel (u : Word) (t : ℕ) : Prop := ∀ i, u i + u (i+t) = u (i+2*t)
variable {t a : ℕ} {u : Word}

lemma periodic (h : Rel u t) (i : ℕ) : u (i+3*t) = u i := by
  rw [show i+3*t = i+t+2*t by omega,← h,show i+t+t=i+2*t by omega,← h]
  exact (by decide : ∀ a b : B, b+(a+b)=a) _ _

lemma code {S : Submodule B Word} (ht : t = 3^a)
    (hr : ∀ u ∈ S, Rel u t) (hs : ∀ u ∈ S, shift u 1 ∈ S)
    (hu : u ∈ S) (hne : u ≠ 0) (w : Fin (2*t) → B) :
    ∃ v ∈ S, ∀ i : Fin (2*t), v i = w i := by
  have ht0 : 0 < t := ht ▸ by positivity
  let R : S → (Fin (2*t) → B) := fun v i => v.val i
  have hR : Function.Injective R := by
    intro x y he
    apply Subtype.ext
    funext i
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_cases hi : i < 2*t
      · exact congrFun he ⟨i,hi⟩
      let k := i-2*t
      have hx := hr _ x.prop k
      have hy := hr _ y.prop k
      rw [show k+2*t = i by omega] at hx hy
      rw [← hx,← hy,ih k (by omega),ih (k+t) (by omega)]
  let : Finite S := Finite.of_injective R hR
  let : Fintype S := Fintype.ofFinite _
  let f : S → S := fun v => ⟨shift v.val 1,hs _ v.prop⟩
  have hf : Function.Injective f := by
    intro x y he
    apply Subtype.ext
    funext i
    rw [← periodic (hr _ x.prop) i, ← periodic (hr _ y.prop) i,
      show i+3*t = (i+3*t-1)+1 by omega]
    exact congrFun (congrArg Subtype.val he) _
  let σ := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf)
  have hp (k : ℕ) (x : S) (i : ℕ) : ((σ^k) x).val i = x.val (i+k) := by
    induction k generalizing i with
    | zero => simp
    | succ k ih =>
      rw [pow_succ']
      change ((σ^k) x).val (i+1) = _
      rw [ih,show i+1+k = i+k.succ by omega]
  have h0 : σ^(3^(a+1)) = 1 := by
    apply Equiv.ext
    intro x
    apply Subtype.ext
    funext i
    rw [hp,pow_succ',← ht,periodic (hr _ x.prop)]
    rfl
  have h1 (x : S) (h : (σ^(3^a)) x = x) : x = 0 := by
    have eq (i : ℕ) : x.val (i+t) = x.val i := by rw [ht,← hp,h]
    apply Subtype.ext
    funext i
    have hx := hr _ x.prop i
    rw [show i+2*t=i+t+t by omega,eq (i+t),eq] at hx
    exact add_right_cancel (hx.trans (zero_add _).symm)
  let d := Module.finrank B S
  have hd : Fintype.card S = 2^d := by
    rw [Module.card_eq_pow_finrank (K := B),ZMod.card]
  have hp2 : 0 < d := by
    by_contra! hh
    have hc := Fintype.one_lt_card_iff_nontrivial.mpr (show Nontrivial S from
      ⟨⟨⟨u,hu⟩,0,fun h => hne (congrArg Subtype.val h)⟩⟩)
    rw [hd,show d = 0 by omega,pow_zero] at hc
    omega
  have hm := rotation σ a h0 rfl h1
  rw [hd,← Nat.modEq_iff_dvd' (Nat.one_le_pow d 2 (by decide)),← ZMod.natCast_eq_natCast_iff,
    Nat.cast_one,Nat.cast_pow,Nat.cast_ofNat] at hm
  have he := orderOf_dvd_of_pow_eq_one hm.symm
  rw [two_order,← ht] at he
  have he' := Nat.le_of_dvd hp2 he
  have hi := Fintype.card_le_of_injective R hR
  have hc : Fintype.card (Fin (2*t) → B) = 2^(2*t) := by
    rw [Fintype.card_fun,Fintype.card_fin,ZMod.card]
  have hsur := (Fintype.bijective_iff_injective_and_card R).mpr
    ⟨hR,hi.antisymm (by rw [hc,hd];exact Nat.pow_le_pow_right (by decide) he')⟩
  obtain ⟨v,hv⟩ := hsur.2 w
  exact ⟨v,v.prop,fun i => congrFun hv i⟩
end SunPair
namespace SunPair
open Finset
open scoped Classical
variable {t a : ℕ}

lemma add_self (b : B) : b+b=0 := (by decide : ∀ a : B, a+a=0) b

theorem sparse (ht : t = 3^a) {C : Submodule B Word}
    (hs : ∀ u ∈ C, shift u 1 ∈ C) {v : Word} (hv : v ∈ C)
    (hn : v ≠ 0) (he : ∀ i, v i + v (i+2*t) = v (i+4*t)) :
    ∃ u ∈ C, u 0 = 1 ∧ ∀ k < 6*t, u k ≠ 0 → k ∈ ({0,2*t,3*t,5*t} : Finset ℕ) := by
  have ht0 : 0 < t := ht ▸ by positivity
  let D : Submodule B Word := {
    carrier := {u | u ∈ C ∧ Rel u t}
    zero_mem' := ⟨C.zero_mem,by intro i;simp⟩
    add_mem' := by
      rintro x y ⟨hx,hx'⟩ ⟨hy,hy'⟩
      exact ⟨C.add_mem hx hy, fun i => by
        simp only [Pi.add_apply,← hx' i,← hy' i];abel⟩
    smul_mem' := by
      rintro c x ⟨hx,hx'⟩
      exact ⟨C.smul_mem c hx, fun i => by
        simp only [Pi.smul_apply,← hx' i,smul_add]⟩ }
  have hD (u : Word) (hu : u ∈ D) : Rel u t := hu.2
  have hS (u : Word) (hu : u ∈ D) : shift u 1 ∈ D := by
    refine ⟨hs _ hu.1,fun i => ?_⟩
    simp only [shift,show i+t+1=i+1+t by omega,show i+2*t+1=i+1+2*t by omega]
    exact hD u hu (i+1)
  have hne : ∃ u ∈ D, u ≠ 0 := by
    have hC (k : ℕ) : shift v k ∈ C := by
      induction k with
      | zero => exact hv
      | succ k ih =>
        convert hs _ ih using 1
        funext i
        unfold shift
        rw [show i+k.succ = i+1+k by omega]
    by_cases h : Rel v t
    · exact ⟨v,⟨hv,h⟩,hn⟩
    let u := v + shift v (3*t)
    have he' (i : ℕ) : v (i+6*t) = v i := by
      have h' := he (i+2*t)
      rw [show i+2*t+2*t=i+4*t by omega,show i+2*t+4*t=i+6*t by omega,← he i] at h'
      rw [← h']
      exact (by decide : ∀ a b : B,b+(a+b)=a) _ _
    have hu (i : ℕ) : u (i+3*t) = u i := by
      simp only [u,shift,Pi.add_apply,show i+3*t+3*t=i+6*t by omega,he']
      exact add_comm _ _
    have hu' (i : ℕ) : u i + u (i+2*t) = u (i+4*t) := by
      simp only [u,shift,Pi.add_apply,show i+2*t+3*t=i+3*t+2*t by omega,
        show i+4*t+3*t=i+3*t+4*t by omega,← he i,← he (i+3*t)]
      abel
    have hrel : Rel u t := by
      intro i
      have h' := hu' i
      rw [show i+4*t=i+t+3*t by omega,hu] at h'
      rw [← h',← add_assoc,add_self,zero_add]
    refine ⟨u,⟨C.add_mem hv (hC _),hrel⟩,fun hz => ?_⟩
    apply h
    intro i
    have h' := congrFun hz (i+t)
    change v (i+t)+v (i+t+3*t) = 0 at h'
    rw [show i+t+3*t=i+4*t by omega,← he i] at h'
    exact (by decide : ∀ a b c : B,b+(a+c)=0 → a+b=c) _ _ _ h'
  obtain ⟨x,hx,hx'⟩ := hne
  obtain ⟨u,hu,hw⟩ := code ht hD hS hx hx' (fun i => if i.val = 0 then 1 else 0)
  have low (k : ℕ) (hk : k < 2*t) : u k = if k = 0 then 1 else 0 := hw ⟨k,hk⟩
  have mid (k : ℕ) (hk : k < 3*t) (hn : u k ≠ 0) : k = 0 ∨ k = 2*t := by
    by_cases h : k < 2*t
    · exact Or.inl (by by_contra hh;exact hn ((low k h).trans (if_neg hh)))
    right
    by_contra hh
    apply hn
    have hl := hD _ hu (k-2*t)
    rw [low _ (by omega), low (k-2*t+t) (by omega), if_neg (by omega), if_neg (by omega),
      show k-2*t+2*t=k by omega,add_zero] at hl
    exact hl.symm
  refine ⟨u,hu.1,(low 0 (by omega)).trans (if_pos rfl),fun k hk hn => ?_⟩
  simp only [mem_insert,mem_singleton]
  by_cases hl : k < 3*t
  · have := mid k hl hn;omega
  have heq : u k = u (k-3*t) := by
    have hy := periodic (hD _ hu) (k-3*t)
    rwa [Nat.sub_add_cancel (by omega : 3*t ≤ k)] at hy
  have := mid (k-3*t) (by omega) (fun h => hn (heq.trans h))
  omega
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {f g h : Perm A} {i j : A}

def Pairs (r : A → F) := ∀ i, (univ.filter fun j => r j = r i).card = 2

def Holds (r : A → F) (g : Perm A) := ∀ i, r (g i) = r i

def bit (g : Perm A) (i : A) : B := if g i = i then 0 else 1

omit [Fintype A] in
lemma zero_bit : bit g i = 0 ↔ g i = i := by simp [bit]

lemma Pairs.third (hp : Pairs r) {x y z : A} (hy : r y = r x) (hz : r z = r x)
    (h1 : y ≠ x) (h2 : z ≠ x) : y = z := by
  by_contra h
  have he : ({x,y,z} : Finset A) ⊆ univ.filter fun i => r i = r x := by
    intro i hi
    simp only [mem_insert,mem_singleton] at hi
    rcases hi with rfl|rfl|rfl <;> simp_all
  have hl := card_le_card he
  rw [hp x] at hl
  simp [h1.symm,h2.symm,h] at hl

lemma same (hp : Pairs r) (hg : Holds r g) (hr : r j = r i) : bit g j = bit g i := by
  by_cases h : j = i
  · rw [h]
  have move {x y : A} (hxy : x ≠ y) (h' : r x = r y) (hy : g y = y) : g x = x := by
    by_contra hx
    have hh : g x = y := hp.third (hg x) h'.symm hx hxy.symm
    exact hxy (g.injective (hh.trans hy.symm))
  simp [bit,show g j = j ↔ g i = i from ⟨move (Ne.symm h) hr.symm,move h hr⟩]

lemma bit_mul (hp : Pairs r) (hg : Holds r g) (hh : Holds r h) (i : A) :
    bit (g*h) i = bit g i + bit h i := by
  by_cases hi : h i = i
  · simp [bit,hi]
  have hj : bit g (h i) = bit g i := same hp hg (hh i)
  by_cases hg' : g i = i
  · have hg'' := zero_bit.mp (hj.trans (zero_bit.mpr hg'))
    simp [bit,hg',hg'',hi]
  have hm : g (h i) = i := by
    by_contra ht
    have ha := hp.third ((hg _).trans (hh i)) (hh i) ht hi
    exact hg' (zero_bit.mp ((same hp hg (hh i)).symm.trans (zero_bit.mpr ha)))
  simp only [bit,mul_apply,hm,if_neg hi,if_neg hg']
  decide

def Rot (r : A → F) (f : Perm A) := ∀ i j, r (f i) = r (f j) ↔ r i = r j

omit [Fintype A] [DecidableEq A] in
lemma rot_pow (hf : Rot r f) (k : ℕ) : Rot r (f^k) := by
  induction k with
  | zero => simp [Rot]
  | succ k ih => intro i j;rw [pow_succ',mul_apply,mul_apply,hf,ih]

omit [Fintype A] [DecidableEq A] in
lemma rotate (hf : Rot r f) (hg : Holds r g) : Holds r (f⁻¹*g*f) := by
  intro i
  apply (hf _ _).mp
  simp [hg _]

omit [Fintype A] in
lemma bit_rotate (f g : Perm A) (i : A) : bit (f⁻¹*g*f) i = bit g (f i) := by
  simp only [bit,mul_apply,inv_eq_iff_eq]
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {b : A} {a t : ℕ}

set_option maxHeartbeats 850000 in
theorem four_pairs (ht : t = 3^a) (hp : Pairs r) (hf : f ∈ G) (hf' : Rot r f)
    (hc : r ((f^(6*t)) b) = r b)
    (hcover : ∀ i, r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b))
    (hg : g ∈ G) (hg' : Holds r g) (hb : g b = b) (hn : g ((f^(2*t)) b) ≠ (f^(2*t)) b) :
    ∃ u ∈ G, u ≠ 1 ∧ u.support.card ≤ 8 := by
  let low (i : A) := r ((f^(2*t)) i) = r i
  let seq (q : Perm A) : Word := fun k => bit q ((f^k) b)
  let C : Submodule B Word := {
    carrier := {v | ∃ q ∈ G, Holds r q ∧ (∀ i, low i → q i = i) ∧ seq q = v}
    zero_mem' := by
      refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
      funext k; exact zero_bit.mpr rfl
    add_mem' := by
      rintro x y ⟨p,hp',hpr,hpl,rfl⟩ ⟨q,hq,hqr,hql,rfl⟩
      refine ⟨p*q,G.mul_mem hp' hq,fun i => (hpr _).trans (hqr i),?_,?_⟩
      · intro i hi; rw [mul_apply,hql i hi,hpl i hi]
      funext i; exact bit_mul hp hpr hqr _
    smul_mem' := by
      intro c x hx
      rcases (by decide : ∀ c : B, c = 0 ∨ c = 1) c with rfl|rfl
      · rw [zero_smul]
        refine ⟨1,G.one_mem,fun i => rfl,fun i _ => rfl,?_⟩
        funext k; exact zero_bit.mpr rfl
      rwa [one_smul] }
  have hS (u : Word) (hu : u ∈ C) : shift u 1 ∈ C := by
    obtain ⟨q,hq,hqr,hql,rfl⟩ := hu
    refine ⟨f⁻¹*q*f,G.mul_mem (G.mul_mem (G.inv_mem hf) hq) hf,rotate hf' hqr,?_,?_⟩
    · intro i hi
      have hli : low (f i) := by
        unfold low
        rw [← mul_apply,← pow_succ,pow_succ',mul_apply,hf']
        exact hi
      simp [hql _ hli]
    funext k
    simp only [shift,seq,bit_rotate,pow_succ',mul_apply]
  let v := seq (g*((f^(2*t))⁻¹*g*f^(2*t)))
  have hv : v ∈ C := by
    have hft := G.pow_mem hf (2*t)
    have hr := rotate (rot_pow hf' (2*t)) hg'
    refine ⟨_,G.mul_mem hg (G.mul_mem (G.mul_mem (G.inv_mem hft) hg) hft),
      fun i => (hg' _).trans (hr i),fun i hi => zero_bit.mp ?_,rfl⟩
    rw [bit_mul hp hg' hr,bit_rotate,same hp hg' (show r ((f^(2*t)) i) = r i from hi),add_self]
  have hv' (i : ℕ) : v i = seq g i + seq g (i+2*t) := by
    unfold v seq
    rw [bit_mul hp hg' (rotate (rot_pow hf' _) hg'),bit_rotate,← mul_apply,← pow_add,add_comm (2*t)]
  have hn' : v ≠ 0 := by
    intro h
    have h' := hv' 0
    rw [h,Pi.zero_apply,zero_add] at h'
    simp only [seq,pow_zero,one_apply,zero_bit.mpr hb,zero_add] at h'
    exact hn (zero_bit.mp h'.symm)
  have he (i : ℕ) : v i + v (i+2*t) = v (i+4*t) := by
    have hh : seq g (i+6*t) = seq g i := by
      unfold seq
      apply same hp hg'
      rw [pow_add,mul_apply]
      exact (rot_pow hf' i _ _).mpr hc
    rw [hv',hv',hv',show i+2*t+2*t=i+4*t by omega,show i+4*t+2*t=i+6*t by omega,hh]
    exact (by decide : ∀ x y z : B, x+y+(y+z)=z+x) _ _ _
  obtain ⟨w,hw,hw',htop⟩ := sparse ht hS hv hn' he
  obtain ⟨q,hq,hqr,hql,rfl⟩ := hw
  refine ⟨q,hq,?_,?_⟩
  · rintro rfl
    exact zero_ne_one ((zero_bit.mpr (by rfl : (1 : Perm A) ((f^0) b) = _)).symm.trans hw')
  let T : Finset ℕ := {0,2*t,3*t,5*t}
  let U (k : ℕ) := univ.filter fun i => r i = r ((f^k) b)
  have hsub : q.support ⊆ T.biUnion U := by
    intro i hi
    have hnq := mem_support.mp hi
    obtain ⟨k,hk,hki⟩ := (hcover i).resolve_left (fun h => hnq (hql i h))
    have hwk : seq q k ≠ 0 := fun h => hnq (zero_bit.mp ((same hp hqr hki).trans h))
    exact mem_biUnion.mpr ⟨k,htop k hk hwk,mem_filter.mpr ⟨mem_univ _,hki⟩⟩
  have hcT : T.card ≤ 4 := by
    have hp0 : 0 < t := ht ▸ by positivity
    simp [T,show 2*t ≠ 3*t by omega,show 2*t ≠ 5*t by omega,show 3*t ≠ 5*t by omega,hp0.ne']
  exact (card_le_card hsub).trans ((card_biUnion_le_card_mul T U 2 (fun k _ =>
    (hp ((f^k) b)).le)).trans (by omega))
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

lemma separate (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support)
    (hc : T.card * T.card < f.support.card) :
    ∃ k : ℕ, ∀ i ∈ T, (f^k) i ∉ T := by
  by_contra! hx
  choose y hy h using hx
  let F (i : Fin f.support.card) : T × T := (⟨_,hy i⟩,⟨_,h i⟩)
  have hi : Function.Injective F := by
    intro i j hij
    have he : y i = y j := congrArg (fun u => u.1.val) hij
    have he' : (f^(i:ℕ)) (y i) = (f^(j:ℕ)) (y j) := congrArg (fun u => u.2.val) hij
    rw [← he] at he'
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),he'⟩
    have hm := (pow_eq_pow_iff_modEq.mp hp)
    rw [hf.orderOf] at hm
    exact Fin.ext (hm.eq_of_lt_of_lt i.isLt j.isLt)
  have hl := Fintype.card_le_of_injective F hi
  rw [Fintype.card_fin,Fintype.card_prod,Fintype.card_coe] at hl
  exact hc.not_ge hl

theorem three_cycle (hg : g ∈ G) (hh : h ∈ G) (ha : g a ≠ a) (hb : h a ≠ a)
    (hi : ∀ i, g i ≠ i → h i ≠ i → i = a) :
    ∃ k ∈ G, IsThreeCycle k := by
  have ga : h (g a) = g a := by
    by_contra h'
    exact ha (hi _ (fun e => ha (g.injective e)) h')
  have ha' : g (h a) = h a := by
    by_contra h'
    exact hb (hi _ h' (fun e => hb (h.injective e)))
  have hab : g a ≠ h a := by intro he;rw [he] at ga;exact hb (h.injective ga)
  let k := (h*g)⁻¹*(g*h)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),?_⟩
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  let b := g⁻¹ a
  let c := h⁻¹ a
  have hba : b ≠ a := fun he => ha ((congrArg g he.symm).trans (by simp [b]))
  have hca : c ≠ a := fun he => hb ((congrArg h he.symm).trans (by simp [c]))
  have hgb : g b = a := by simp [b]
  have hhc : h c = a := by simp [c]
  have hhb : h b = b := by
    by_contra h'
    exact hba (hi _ (hgb ▸ hba.symm) h')
  have hgc : g c = c := by
    by_contra h'
    exact hca (hi _ h' (hhc ▸ hca.symm))
  have hbc : b ≠ c := by intro he;rw [he,hgc] at hgb;contradiction
  have heq : k.support = {a,b,c} := by
    ext i
    rw [hm,mem_insert,mem_insert,mem_singleton]
    constructor
    · intro he
      by_cases gi : g i = i
      · rw [gi] at he
        have hne : h i ≠ i := fun e => he (by rw [e,gi])
        have ht := hi (h i) he (fun e => hne (h.injective e))
        exact Or.inr (Or.inr (h.injective (ht.trans hhc.symm)))
      by_cases hj : h i = i
      · rw [hj] at he
        have ht := hi (g i) (fun e => gi (g.injective e)) (Ne.symm he)
        exact Or.inr (Or.inl (g.injective (ht.trans hgb.symm)))
      exact Or.inl (hi i gi hj)
    rintro (rfl|rfl|rfl)
    · rw [ha',ga];exact hab.symm
    · rw [hhb,hgb];exact hb.symm
    · rw [hgc,hhc];exact ha
  rw [← card_support_eq_three_iff,heq]
  simp [hba.symm,hca.symm,hbc]

theorem small (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : (g.support.card - 1) * (g.support.card - 1) < f.support.card) :
    alternatingGroup A ≤ G := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_support_of_ne_one hne))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  have hb' : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb];simp))
  obtain ⟨s,he⟩ := exists_smul_eq G a b
  have hsa : s.val a = b := he
  let T := (g.support.erase a).image s.val
  have ht : T ⊆ f.support := by
    intro i hi
    by_contra h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm := mem_compl.mpr h
    rw [hb,mem_singleton,← hsa] at hm
    exact (mem_erase.mp hj).1 (s.val.injective hm)
  have hc : T.card = g.support.card - 1 :=
    (card_image_of_injective _ s.val.injective).trans (card_erase_of_mem ha)
  obtain ⟨k,hk⟩ := separate hcy T ht (by rwa [hc])
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have ha' := mem_support.mp ha
  obtain ⟨v,hv,h3⟩ := three_cycle hg hu ha' ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))
    (by
      intro i hi hi'
      by_contra hia
      have hxi : q⁻¹ i ≠ a := fun h => hia ((inv_eq_iff_eq.mp h).trans hqa)
      have hmem : s.val (q⁻¹ i) ∈ T :=
        mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hi')⟩)
      apply hk _ hmem
      have heq : (f^k) (s.val (q⁻¹ i)) = s.val i := by
        have hiq := q.apply_symm_apply i
        change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
        exact inv_eq_iff_eq.mp hiq
      rw [heq]
      exact mem_image_of_mem _ (mem_erase.mpr ⟨hia,mem_support.mpr hi⟩))
  exact alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hpr h3 hv
end SunPair
namespace SunPair
open Equiv Finset Polynomial
open scoped Classical
variable {F : Type} [Field F] {t a : ℕ}

lemma period (a : ℕ) {z : F} (hz : z^(3^(a+1)) = 1) :
    z^(2^(2*3^a)) = z := by
  have he : (2:ℕ)^(2*3^a) ≡ 1 [MOD 3^(a+1)] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,
      ← two_order a,pow_orderOf_eq_one]
  exact (pow_eq_pow_of_modEq he hz).trans (pow_one z)

lemma distinct {z : F} (hz : IsPrimitiveRoot z (3^(a+1)))
    {i j : ℕ} (hi : i < 2*3^a) (hj : j < 2*3^a) (h : z^(2^i) = z^(2^j)) : i = j := by
  have hz' := isOfFinOrder_iff_pow_eq_one.mpr ⟨_,by positivity,hz.pow_eq_one⟩
  rw [hz'.pow_eq_pow_iff_modEq,← hz.eq_orderOf,← ZMod.natCast_eq_natCast_iff,
    Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat] at h
  have h2 : IsOfFinOrder (2:ZMod (3^(a+1))) := orderOf_pos_iff.mp (by rw [two_order];positivity)
  rw [h2.pow_eq_pow_iff_modEq,two_order] at h
  exact h.eq_of_lt_of_lt hi hj

lemma cover {z y : F} (hz : IsPrimitiveRoot z (3^(a+1))) (hy : IsPrimitiveRoot y (3^(a+1))) :
    ∃ k < 2*3^a, y = z^(2^k) := by
  let T := range (2*3^a)
  let f (i : ℕ) := z^(2^i)
  have hs : T.image f ⊆ primitiveRoots (3^(a+1)) F := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact (mem_primitiveRoots (by positivity)).mpr (hz.pow_of_coprime _
      (((by decide : Nat.Coprime 2 3).pow_right _).pow_left _))
  have he := eq_of_subset_of_card_le hs (by
    rw [hz.card_primitiveRoots,Nat.totient_prime_pow_succ Nat.prime_three,card_image_of_injOn]
    · simp [T,mul_comm]
    intro i hi j hj
    exact distinct hz (mem_range.mp hi) (mem_range.mp hj))
  have hmem := (mem_primitiveRoots (by positivity)).mpr hy
  rw [← he] at hmem
  obtain ⟨k,hk,he⟩ := mem_image.mp hmem
  exact ⟨k,mem_range.mp hk,he.symm⟩

lemma top {z : F} (h : z^(3^(a+1)) = 1) (hn : z^(3^a) ≠ 1) :
    IsPrimitiveRoot z (3^(a+1)) := by
  obtain ⟨i,hi,he⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp (orderOf_dvd_of_pow_eq_one h)
  have hh : i = a+1 := by
    by_contra h'
    exact hn (orderOf_dvd_iff_pow_eq_one.mp (he ▸ pow_dvd_pow _ (by omega : i ≤ a)))
  rw [hh] at he
  exact he ▸ IsPrimitiveRoot.orderOf z
variable {A : Type} [Fintype A] [DecidableEq A] {r : A → F} {f : Perm A}

lemma primitive_point (ht : t = 3^a) (hp : Pairs r) (hn : 6*t < Fintype.card A) :
    ∃ i, r i ^ (3*t) ≠ 1 := by
  by_contra! h
  let S := univ.image r
  have hsub : S ⊆ nthRootsFinset (3*t) (1:F) := by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (mem_nthRootsFinset (ht ▸ by positivity) _).mpr (h i)
  have hc : S.card ≤ 3*t :=
    (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_nthRoots _ _))
  let U (z : F) := univ.filter fun i => r i = z
  have hh : (univ : Finset A) ⊆ S.biUnion U := by
    intro i hi
    exact mem_biUnion.mpr ⟨r i,mem_image_of_mem _ hi,mem_filter.mpr ⟨hi,rfl⟩⟩
  have hl := (card_le_card hh).trans (card_biUnion_le_card_mul _ _ 2 (by
    intro z hz
    obtain ⟨i,_,rfl⟩ := mem_image.mp hz
    exact (hp i).le))
  rw [card_univ] at hl
  omega
end SunPair
namespace SunPair
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [DecidableEq A] [Field F] [CharP F 2]
    {r : A → F} {G : Subgroup (Perm A)} {f g : Perm A} {a t : ℕ}

theorem alternating (ht : t = 3^a) (hp : Pairs r) (hn : Fintype.card A + 2 = 18*t)
    (hl : 3 ≤ t) (hr : ∀ i, r i ^ (9*t) = 1)
    (hf : f ∈ G) (hf' : ∀ i, r (f i) = (r i)^2)
    (hd : ∀ i j, r i ≠ r j → ∃ q ∈ G, Holds r q ∧ q i = i ∧ q j ≠ j)
    (hpr : IsPreprimitive G A) (hg : g ∈ G) (hcy : g.IsCycle)
    (hcard : g.support.card + 1 = Fintype.card A) : alternatingGroup A ≤ G := by
  obtain ⟨b,hb⟩ := primitive_point ht hp (by omega)
  have h1 : 3*t = 3^(a+1) := by rw [pow_succ',ht]
  have h2 : 9*t = 3^(a+1+1) := by rw [pow_succ',← h1];ring
  have h3 : 6*t = 2*3^(a+1) := by rw [← h1];ring
  rw [h1] at hb
  simp only [h2] at hr
  have hz := top (hr b) hb
  have hrot : Rot r f := by
    intro i j
    rw [hf',hf']
    exact (frobenius_inj F 2).eq_iff
  have hit (k : ℕ) (i : A) : r ((f^k) i) = (r i)^(2^k) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ',mul_apply,hf',ih,← pow_mul,pow_succ]
  have hc : r ((f^(6*t)) b) = r b := by rw [hit,h3];exact period _ (hr b)
  have hne : r b ≠ r ((f^(2*t)) b) := by
    rw [hit]
    intro h
    have he : (r b)^(2^0) = (r b)^(2^(2*t)) := by simpa using h
    have := distinct hz (by omega : 0 < 2*3^(a+1)) (by omega : 2*t < 2*3^(a+1)) he
    omega
  have hcov (i : A) : r ((f^(2*t)) i) = r i ∨ ∃ k < 6*t, r i = r ((f^k) b) := by
    by_cases hi : r i ^ (3^(a+1)) = 1
    · left
      rw [hit,ht]
      exact period a hi
    obtain ⟨k,hk,he⟩ := cover hz (top (hr i) hi)
    exact Or.inr ⟨k,h3 ▸ hk,he.trans (hit k b).symm⟩
  obtain ⟨q,hq,hq',hx,hy⟩ := hd _ _ hne
  obtain ⟨u,hu,hu',hu8⟩ := four_pairs ht hp hf hrot hc hcov hq hq' hx hy
  apply small hpr hg hcy hcard hu hu'
  have hle : u.support.card-1 ≤ 7 := by omega
  exact lt_of_le_of_lt (Nat.mul_le_mul hle hle) (by omega)
end SunPair
namespace SunPair
open SunResidue SunNewton SunTower SunSimple NumberField Polynomial Finset MulAction
open scoped Classical
variable {A F : Type} [Fintype A] [Field F]

lemma cluster [DecidableEq F] {p m d : ℕ} (hp : 2 ≤ p) (hm : (m : F) ≠ 0)
    (x : A → F) (h : (∏ i, (X - C (x i))) * (X - 1)^2 =
      X^d * ((X : F[X])^m - 1)^p) (b : F) (hb : b ≠ 0) (hr : b^m = 1) :
    (univ.filter fun i => x i = b).card = if b = 1 then p-2 else p := by
  have hm0 : m ≠ 0 := by intro he; simp [he] at hm
  have hne : (X : F[X])^m - 1 ≠ 0 := by
    intro hz
    have ht := congrArg (eval 0) hz
    simp [zero_pow hm0] at ht
  have hsep : ((X : F[X])^m - 1).Separable := by
    simpa using separable_X_pow_sub_C (1 : F) hm one_ne_zero
  have hrt : IsRoot ((X : F[X])^m - 1) b := by simp [IsRoot.def,hr]
  have h1 : rootMultiplicity b ((X : F[X])^m - 1) = 1 :=
    (rootMultiplicity_le_one_of_separable hsep b).antisymm (rootMultiplicity_pos hne |>.mpr hrt)
  have hzero : rootMultiplicity b X = 0 := rootMultiplicity_eq_zero (by simpa [IsRoot.def])
  have hn : (∏ i, (X - C (x i))) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i _ => X_sub_C_ne_zero _
  have hx : (X : F[X])-1 ≠ 0 := by simpa using X_sub_C_ne_zero (1 : F)
  have hc := congrArg (rootMultiplicity b) h
  rw [rootMultiplicity_mul (mul_ne_zero hn (pow_ne_zero _ hx)),fiber_card,
    rootMultiplicity_mul (mul_ne_zero (pow_ne_zero d X_ne_zero) (pow_ne_zero _ hne)),
    power_count b X_ne_zero,hzero,mul_zero,
    power_count b hne, h1, zero_add, mul_one, power_count b hx] at hc
  have hv : rootMultiplicity b (X - 1) = if b = 1 then 1 else 0 := by
    rw [← C_1, rootMultiplicity_X_sub_C]
  rw [hv] at hc
  by_cases he : b = 1
  · rw [if_pos he] at hc ⊢; omega
  · rw [if_neg he] at hc ⊢; omega
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [MulAction Gal(L/ℚ) A] {m n : ℕ}

set_option maxHeartbeats 1100000 in
theorem paired [Fact (Nat.Prime 2)] (hm : ¬ 2 ∣ m) (hN : n+2 = 2*m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    let r (i : A) := Ideal.Quotient.mk Q (x i)
    let G := (toPermHom Gal(L/ℚ) A).range
    Pairs r ∧ (∀ i, r i ^ m = 1) ∧
      ∀ i j, r i ≠ r j → ∃ q ∈ G, Holds r q ∧ q i = i ∧ q j ≠ j := by
  intro r G
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field Q
  let f := Ideal.Quotient.mk Q
  let I := Q.inertia Gal(L/ℚ)
  have hpf : ((2:ℕ) : K) = 0 := by
    rw [← map_natCast f]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hmf : (m : K) ≠ 0 := by
    rw [← map_natCast f]
    exact mt Ideal.Quotient.eq_zero_iff_mem.mp (mt (under_nat (p := 2) Q).mp hm)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr hpf
  obtain ⟨d,hfac⟩ := mod_factor f hpf (Or.inr hN) hc x hx hu hr
  have hr' (i : A) : r i^m = 1 := by
    have heq : r i^(n+2) = 1 := by
      have h := congrArg f (hr i)
      have h0 : (((n+1 : ℕ) : K)+1) = 0 := by
        rw [← Nat.cast_succ,show (n+1).succ = n+2 from rfl,hN,Nat.cast_mul,hpf,zero_mul]
      rw [map_pow,map_sub,map_mul,map_add,map_natCast,map_one,h0,zero_mul] at h
      change f (x i) ^ (n+2) = _
      linear_combination h - h0
    have hz : (r i^m-1)^2 = 0 := by
      rw [sub_pow_char,one_pow,← pow_mul,mul_comm m 2,← hN,heq,sub_self]
    exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hz)
  have hne (i : A) : r i ≠ 0 := by
    intro h
    have h' := hr' i
    rw [h,zero_pow (show m ≠ 0 by rintro rfl;simp at hm)] at h'
    exact zero_ne_one h'
  have hnr (i : A) : r i ≠ 1 := by
    intro h
    have h1 := cluster le_rfl hmf r hfac 1 one_ne_zero (one_pow _)
    have h2 := card_pos.mpr (show (univ.filter fun j => r j = 1).Nonempty from
      ⟨i,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    rw [h1,if_pos rfl] at h2
    omega
  have hp : Pairs r := fun i => (cluster le_rfl hmf r hfac _ (hne i) (hr' i)).trans (if_neg (hnr i))
  have hinv (σ : I) (i : A) : r (σ • i) = r i := by
    unfold r
    rw [show x (σ • i) = σ.val • x i from he _ _]
    exact Ideal.Quotient.eq.mpr (σ.prop _)
  have hx0 (i : A) : x i ∉ Q := mt Ideal.Quotient.eq_zero_iff_mem.mpr (hne i)
  have hx1 (i : A) : 1-x i ∉ Q := mt Ideal.Quotient.eq.mpr
    (show Ideal.Quotient.mk Q 1 ≠ Ideal.Quotient.mk Q (x i) by rw [map_one];exact (hnr i).symm)
  refine ⟨hp,hr',fun i j hij => ?_⟩
  have hs : (orbit I i).ncard = 2 := by
    have hsub : (orbit I i).toFinset ⊆ univ.filter fun k => r k = r i := by
      intro k hk
      obtain ⟨σ,rfl⟩ := Set.mem_toFinset.mp hk
      exact mem_filter.mpr ⟨mem_univ _,hinv σ i⟩
    have hle := card_le_card hsub
    rw [hp i,← Set.ncard_eq_toFinset_card'] at hle
    by_contra h
    have hss := Set.ncard_le_one_iff_subsingleton.mp (show (orbit I i).ncard ≤ 1 by omega)
    have hfix (σ : I) : σ.val • x i = x i := by
      rw [← he]
      exact congrArg x (hss (mem_orbit i σ) (mem_orbit_self _))
    obtain ⟨w,hw,he',hd⟩ := uniform hm (Or.inr hN) (hr i) (hx0 i) (hx1 i)
    have hl := fixed_dvd 2 Q (fun σ => by rw [smul_sub,smul_one,smul_pow',hfix σ]) hd
    have := Nat.le_of_dvd hw hl
    omega
  by_contra! hh
  have he' := twins hm (Or.inr hN) x (fun σ i => he σ.val i) hr i j
    (hx0 i) (hx1 i) (hx0 j) (hx1 j) hs (fun σ hσ =>
      hh _ ⟨σ.val,rfl⟩ (hinv σ) hσ)
  exact hij (Ideal.Quotient.eq.mpr he')
end SunPair
namespace SunPair
open Polynomial NumberField MulAction OeisA217785 SunFamilies
open scoped Classical
variable {n a t : ℕ}

set_option maxHeartbeats 1200000 in
theorem cycle (ht : t = 3^a) (hl : 3 ≤ t) (hm : n+2 = 18*t)
    (hN : (n+1).Prime) (h : Nonexceptional n)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hprim : Primitive n) : Cycle n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have h2 : ¬ 2 ∣ 9*t := by
    have ho : Odd (9*t) := (by decide : Odd 9).mul (by rw [ht];exact (by decide : Odd 3).pow)
    exact ho.not_two_dvd_nat
  have heq : n+2 = 2*(9*t) := by omega
  obtain ⟨hp,hu',hd⟩ := paired h2 heq hc x hx he hr hu Q
  let K := 𝓞 L ⧸ Q
  let : Field K := Ideal.Quotient.field _
  let r (i : A) := Ideal.Quotient.mk Q (x i)
  let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
    rw [← map_natCast (Ideal.Quotient.mk Q)]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr ((SunNewton.under_nat (p := 2) Q).mpr (dvd_refl _)))
  obtain ⟨σ,hσ⟩ := SunFrobBlocks.lift_frob (p := 2) Q
  have hr' (i : A) : r (σ • i) = (r i)^2 := by unfold r;rw [he];exact hσ _
  obtain ⟨g,hg,hcy,hcard⟩ := SunNewton.neighbor_cycle (n := n) hN (by omega) (Or.inl (dvd_refl _))
  have halt := alternating (G := G) (r := r) ht hp (by omega) hl hu' (f := toPermHom f.Gal A σ)
    ⟨σ,rfl⟩ hr' hd hprim hg hcy (by omega)
  have hsign := OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.sign_obstruction
    (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) h
  obtain ⟨g,hg,hcy⟩ := SunCycles.full_cycle halt (by omega) (fun _ => hsign)
  exact SunCycles.lift_cycle hg hcy

theorem smooth (_hn : 1 ≤ n) (h4 : 4 ∣ n)
    (hs : ∀ p : ℕ, p.Prime → p ∣ n+2 → p = 2 ∨ p = 3) :
    ∃ b : ℕ, n+2 = 2*3^b := by
  obtain ⟨m,hm⟩ := (show 2 ∣ n+2 by omega)
  have he : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by omega)
    intro p hp hd
    have hh := hs p hp (by rw [hm];exact dvd_mul_of_dvd_right hd _)
    rcases hh with rfl | rfl
    · omega
    rfl
  exact ⟨_,hm.trans (congrArg (2*·) he)⟩
end SunPair
end

/- SunQuart -/
section
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

lemma coeff_orders (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w) (hxi : x i ∉ Q) :
    let F := ∏ j, (X+C (diff x i j))
    Exact Q (∏ j, diff x i j) (a*e+w) ∧
      ∀ k, 0 < k → k ≤ n+1 → Exact Q (F.coeff k) (((n+2).choose (k+1)).factorization 2*e) := by
  intro F
  have h0 := over_ne 2 Q
  constructor
  · have hn := nat_exact (p := 2) Q (by positivity : (n+2)*(n+1) ≠ 0)
    rw [show n+2-1 = n+1 by omega] at ha
    rw [ha,he,← identity hc x hx hu hr i] at hn
    have hh := hn.mul (flip hi) h0
    rw [show x i*(x i-1)*(∏ j ∈ univ.erase i, (x i-x j))*(x i-1) =
        x i * ∏ j, diff x i j by
      rw [augmented x i (fun r => r)]
      ring] at hh
    exact (hh.div (unit hxi) h0).2
  · intro k hk hk'
    have hh := ((unit hxi).pow h0 (n+2-(k+1))).mul
      (nat_exact (p := 2) Q (Nat.choose_pos (by omega : k+1 ≤ n+2)).ne') h0
    rw [he,mul_zero,zero_add,← centered hc x hx hu hr i k hk] at hh
    exact hh

set_option maxHeartbeats 650000 in
lemma ball_stats (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w) (hxi : x i ∉ Q)
    (s : Finset (Option A)) (hs : ∀ k, k ∈ s ↔ 2^l*ord Q (diff x i k) < e) :
    sᶜ.card+1 = 2^(l+1) ∧
    Exact Q (∏ k ∈ sᶜ, diff x i k) ((l+1)*e+w) ∧
    ∀ k ∈ s, 2^(l+1)*ord Q (diff x i k) ≤ e := by
  obtain ⟨ht,hk⟩ := coeff_orders hc x hx hu hr ha he i hi hxi
  have hw' (k : Option A) := exact_ord Q (diff_ne x hx hu i k)
  have he' : 0 < e := he ▸ (ram_exact (p := 2) Q).pos.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  have hp := Nat.prime_two
  have hnode : node 2 (l+1) = 2^(l+1) := by simp [node]
  have hbound := node_le hp (by omega : 2 ≤ n+2) (by rw [ha];omega : l+1 ≤ _)
  have hv := SunBinary.node_eq hp (by omega : 2 ≤ n+2) (Nat.succ_pos l)
    (by rw [ha];omega)
  rw [ha,hnode] at hv
  rw [hnode] at hbound
  have hpos : 1 < 2^(l+1) := one_lt_pow₀ (by decide) (by omega)
  have hm := hk (2^(l+1)-1) (by omega) (by omega)
  rw [Nat.sub_add_cancel hpos.le,show ((n+2).choose (2^(l+1))).factorization 2 = a-(l+1) by omega] at hm
  have hc' : Fintype.card (Option A) = n+1 := by simp [hc]
  have h0 := over_ne 2 Q
  obtain ⟨hc'',hv',hout⟩ := closest h0 he' (by rw [hc'] : Fintype.card (Option A)+1 = n+2)
    ha hl (diff x i) (fun k => ord Q (diff x i k)) hw' (by
      intro k hnk v hv
      constructor
      · rintro rfl
        rw [coeff_zero_eq_eval_zero,eval_prod] at hv
        simp only [eval_add,eval_X,eval_C,zero_add] at hv
        rw [hv.unique ht]
        omega
      · intro hk'
        exact (hv.unique (hk k hk' (by omega))).symm.le) hm s hs
  rw [← card_compl] at hc''
  refine ⟨hc'',?_,hout⟩
  have hprod := exact_prod h0 (diff x i) _ hw' s
  rw [hv'] at hprod
  rw [← prod_mul_prod_compl s] at ht
  have hh := (ht.div hprod h0).2
  rw [show a*e+w-(a-(l+1))*e = (l+1)*e+w by
    have h := congrArg (· * e) (Nat.sub_add_cancel hl : a-(l+1)+(l+1) = a)
    rw [add_mul] at h
    omega] at hh
  exact hh
end SunQuart
namespace SunQuart
open SunWild
open SunTower SunNewton NumberField Polynomial Finset MulAction
open scoped Classical Pointwise
variable {L : Type} [Field L] [NumberField L] {A : Type} [Fintype A]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})]
    {n a w l e : ℕ}

set_option maxHeartbeats 650000 in
lemma ball (hc : Fintype.card A = n) (x : A → 𝓞 L)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = a) (hl : l < a)
    (he : Q.ramificationIdx ℤ = e) (i : A) (hi : Exact Q (1-x i) w)
    (hxi : x i ∉ Q) (hlt : 2^l*w < e) :
    ∃ B : Finset A, i ∈ B ∧ B.card = 2^(l+1) ∧
      Exact Q (∏ k ∈ B.erase i, (x i-x k)) ((l+1)*e+w) ∧
      (∀ k, k ∈ B ↔ k = i ∨ e ≤ 2^l*ord Q (x i-x k)) ∧
      (∀ k ∉ B, 2^(l+1)*ord Q (x i-x k) ≤ e) ∧
      ∀ k ∈ B, ord Q (1-x k) = w := by
  let s := univ.filter fun k => 2^l*ord Q (diff x i k) < e
  have hs (k : Option A) : k ∈ s ↔ 2^l*ord Q (diff x i k) < e := by simp [s]
  obtain ⟨hcard,ht,hout⟩ := ball_stats hc x hx hu hr ha hl he i hi hxi s hs
  let B := univ.filter fun k => k = i ∨ e ≤ 2^l*ord Q (x i-x k)
  have hB (k : A) : k ∈ B ↔ k = i ∨ e ≤ 2^l*ord Q (x i-x k) := by simp [B]
  have hBi := (hB i).mpr (Or.inl rfl)
  have heq : sᶜ = (B.erase i).image some := by
    ext k
    cases k with
    | none => simp [hs,diff,(flip hi).eq,hlt]
    | some k =>
      by_cases h : k = i
      · subst k; simp [hs,diff,(flip hi).eq,hlt]
      · simp [hs,hB,diff,h]
  rw [heq,card_image_of_injective _ (Option.some_injective A),card_erase_add_one hBi] at hcard
  rw [heq,prod_image (Option.some_injective A).injOn] at ht
  refine ⟨B,hBi,hcard,?_,hB,?_,?_⟩
  · convert ht using 1
    apply prod_congr rfl
    intro k hk
    simp [diff,(mem_erase.mp hk).1]
  · intro k hk
    have hne : k ≠ i := fun h => hk (h.symm ▸ hBi)
    have hm : some k ∈ s := by
      rw [hs]
      simpa [diff,hne] using lt_of_not_ge (fun h => hk ((hB k).mpr (Or.inr h)))
    simpa [diff,hne] using hout (some k) hm
  · intro k hk
    rcases (hB k).mp hk with rfl|hk
    · exact hi.eq
    by_cases h : k = i
    · rw [h];exact hi.eq
    have hlt' : w < ord Q (x i-x k) := by
      exact lt_of_not_ge fun h => hlt.not_ge (hk.trans (Nat.mul_le_mul_left _ h))
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm h)))
    have h1 := hi.add_hi (hd.lower hlt')
    rw [sub_add_sub_cancel] at h1
    exact h1.eq
end SunQuart
namespace SunQuart
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {m n e : ℕ} {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2:ℤ)})] {x : 𝓞 L}

omit [IsGalois ℚ L] in
lemma high (he : Q.ramificationIdx ℤ = e) (h : x^2-1 ∈ Q^(2*e)) : x-1 ∈ Q^e := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  by_contra hn
  have hx := exact_ord Q (show x-1 ≠ 0 by intro hz;rw [hz] at hn;simp at hn)
  have hl : ord Q (x-1) < e := lt_of_not_ge fun h' => hn (hx.lower h')
  have h0 := over_ne 2 Q
  have h2 := (hx.pow h0 2).add_hi ((hh.mul hx h0).lower (by omega))
  rw [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2
  exact h2.2 (Ideal.pow_le_pow_right (by omega : 2*ord Q (x-1)+1 ≤ 2*e) h)

omit [IsGalois ℚ L] in
lemma deeper (he : Q.ramificationIdx ℤ = e) (h : x ∈ Q^e)
    (σ : Q.inertia Gal(L/ℚ)) : σ.val • x - x ∈ Q^(e+1) := by
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  obtain ⟨c,hc⟩ := expand hh h (over_ne 2 Q)
  have ht := SunLift.preserves σ _ hc
  rw [smul_sub,smul_mul',show σ.val • (2:𝓞 L) = 2 by rw [one_add_one_eq_two.symm,smul_add,smul_one]] at ht
  have hm := Ideal.mul_mem_mul hh.1 (σ.prop c)
  rw [← pow_succ] at hm
  convert (Q^(e+1)).add_mem ((Q^(e+1)).sub_mem ht hc) hm using 1
  ring

omit [IsGalois ℚ L] in
lemma close (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hn : n+2 = 4*m)
    (hx : x ∉ Q) (hr : x ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L))
    (σ : Q.inertia Gal(L/ℚ)) (hne : σ.val • x ≠ x) :
    e < 2*ord Q (σ.val • x - x) := by
  have h0 := over_ne 2 Q
  have hh := ram_exact (p := 2) Q
  rw [he,Nat.cast_ofNat] at hh
  have hsq : (x^m)^2-1 ∈ Q^e := by
    apply high he
    rw [← pow_mul,← pow_mul,show m*(2*2) = n+2 by omega,hr,
      show (((n+1:ℕ):𝓞 L)+1)*x-((n+1:ℕ):𝓞 L)-1 = (2:𝓞 L)^2 * (m*(x-1)) by
        have h : ((n+2:ℕ):𝓞 L) = 4*m := by exact_mod_cast hn
        push_cast at h ⊢
        linear_combination (x-1)*h]
    exact Ideal.mul_mem_right _ _ (hh.pow h0 2).1
  have h := deeper he hsq σ
  rw [smul_sub,smul_one,smul_pow',smul_pow',sub_sub_sub_cancel_right] at h
  have ht : (σ.val • x)^m-x^m ∈ Q := by rw [← smul_pow'];exact σ.prop _
  have hm' := Ideal.mul_mem_mul hh.1 ht
  rw [← pow_succ] at hm'
  have hs : ((σ.val • x)^m-x^m)^2 ∈ Q^(e+1) := by
    convert (Q^(e+1)).sub_mem h (Ideal.mul_mem_right (x^m) _ hm') using 1
    ring
  have hx' : σ.val • x ∉ Q := by
    intro h'
    exact hx (by simpa using Q.sub_mem h' (σ.prop x))
  have hd := SunLayer.slope (p := 2) hm hx' (σ.prop x)
  have hm2 : (σ.val • x-x)^2 ∈ Q^(e+1) := by
    apply SunSimple.cancel h0 ((unit hd).pow h0 2)
    rw [mul_zero,zero_add,← mul_pow,geom_sum₂_mul]
    exact hs
  exact lt_of_not_ge (fun h' => ((exact_ord Q (sub_ne_zero.mpr hne)).pow h0 2).2
    (Ideal.pow_le_pow_right (Nat.succ_le_succ h') hm2))
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

def Eigen (Q : Ideal (𝓞 L)) (y : 𝓞 L) :=
  ∀ σ : Q.inertia Gal(L/ℚ), σ.val • y = y ∨ σ.val • y = -y

lemma separate {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, Exact Q (z i) (Q.ramificationIdx ℤ)) (hz : ∀ i ∈ S, Eigen Q (z i))
    {d : ℕ} {y : 𝓞 L} (he : Exact Q y d) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : Eigen Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    have ht := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : Eigen Q (y*z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 (he.mul ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_refl (Q.ramificationIdx ℤ)))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A]
    {m n w : ℕ} {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

set_option maxHeartbeats 950000 in
omit [IsGalois ℚ L] in
theorem mate (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (i : A) (hi : Exact Q (1-x i) w)
    (hlt : w < Q.ramificationIdx ℤ) (hxi : x i ∉ Q) :
    ∃ z, Exact Q z (Q.ramificationIdx ℤ + w) ∧ Eigen Q z ∧
      ∀ σ : Q.inertia Gal(L/ℚ), σ.val • z = z ↔ σ.val • i = i := by
  let e := Q.ramificationIdx ℤ
  obtain ⟨T,hiT,hcT,ht,hT,hout,_⟩ := ball hc x hx hu hr ha (by decide : 0 < 2)
    rfl i hi hxi (by simpa using hlt)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (T.erase i).card = 1 by rw [card_erase_of_mem hiT,hcT];decide)
  have hij : i ≠ j := (mem_erase.mp (show j ∈ T.erase i by rw [hj];simp)).1.symm
  have heT : T = {i,j} := by rw [← insert_erase hiT,hj]
  rw [hj,prod_singleton,zero_add,one_mul] at ht
  let I := Q.inertia Gal(L/ℚ)
  have hc' (σ : I) : σ.val • i ∈ T := by
    by_contra h
    have hne : σ.val • i ≠ i := fun h' => h (h'.symm ▸ hiT)
    have h' := close rfl hm hn hxi (hr i) σ (by rw [← he];exact hx.ne hne)
    have hh := hout _ h
    have hd := exact_ord Q (sub_ne_zero.mpr (hx.ne hne))
    have hh' : ord Q (x i-x (σ.val • i)) = ord Q (x (σ.val • i)-x i) := by
      apply Exact.eq
      constructor
      · simpa using (Q^_).neg_mem hd.1
      intro h''
      exact hd.2 (by simpa using (Q^_).neg_mem h'')
    rw [hh',he] at hh
    norm_num at hh
    omega
  have hmem (l : A) (h : x i-x l ∈ Q^e) : l ∈ T := by
    apply (hT l).mpr
    by_cases hl : l = i
    · exact Or.inl hl
    right
    rw [pow_zero,one_mul]
    exact le_of_not_gt (fun h' => (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).2
      (Ideal.pow_le_pow_right h' h))
  have hd (σ : I) : σ.val • j ∈ T := by
    have hx' : x i-x (σ.val • i) ∈ Q^e := by
      rcases (hT _).mp (hc' σ) with h|h
      · rw [h,sub_self];exact Ideal.zero_mem _
      rw [pow_zero,one_mul] at h
      by_cases hl : σ.val • i = i
      · simp [hl]
      exact (exact_ord Q (sub_ne_zero.mpr (hx.ne (Ne.symm hl)))).lower h
    have hxy := SunLift.preserves σ e (ht.lower (Nat.le_add_right _ _))
    rw [smul_sub,← he,← he] at hxy
    apply hmem
    simpa using (Q^e).add_mem hx' hxy
  have hnz : x j-x i ≠ x i-x j := by
    intro hh
    have h2 : (2 : 𝓞 L)*(x i-x j) = 0 := by linear_combination -hh
    exact ht.nz ((mul_eq_zero.mp h2).resolve_left (by norm_num))
  refine ⟨_,ht,?_,?_⟩
  all_goals
    intro σ
    have hh := hc' σ
    have hk := hd σ
    have hn' := (MulAction.injective σ.val).ne hij
    rw [heT,mem_insert,mem_singleton] at hh hk
    rw [smul_sub,← he,← he]
    rcases hh with hi'|hi' <;> rcases hk with hj'|hj' <;>
      simp [hi',hj',hnz,hij.symm] at hn' ⊢
end SunQuart
namespace SunQuart
open SunTower SunNewton NumberField Finset MulAction Equiv Equiv.Perm
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [Fintype A] [MulAction Gal(L/ℚ) A] {n m : ℕ}

set_option maxHeartbeats 1200000 in
theorem transposition (hm : ¬ 2 ∣ m) (hn : n+2 = 4*m)
    (ha : ((n+2)*(n+2-1)).factorization 2 = 2)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hu : ∀ i, x i ≠ 1) (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] :
    ∃ g ∈ (toPermHom Gal(L/ℚ) A).range, g.IsSwap := by
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hx0 (i : A) : x i ∉ Q := by
    intro h
    have h' := Q.sub_mem (Ideal.mul_mem_left _ (((n+1:ℕ):𝓞 L)+1) h)
      (Ideal.mem_of_dvd Q (dvd_pow_self _ (by omega : n+2 ≠ 0)) h)
    rw [hr,sub_sub_cancel] at h'
    have := (under_nat (p := 2) Q).mp h'
    omega
  have he0 : 0 < e := (ram_exact (p := 2) Q).pos.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _))
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr
    (by decide : 0 < 1) (by decide) Q
  change (orbit I b).ncard = 2 at hb
  change ∀ i, i ∈ orbit I b ↔ 2*ord Q (1-x i) = e at hb'
  have hb0 := (hb' b).mp (mem_orbit_self _)
  have hval (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hlt : ord Q (1-x b) < e := by omega
  obtain ⟨y,hy,hy',hby⟩ := mate hm hn ha hc x hx he hr hu b (hval b) hlt (hx0 b)
  let S := (orbit I b).toFinsetᶜ
  have hall (i : A) (hi : i ∈ S) :
      ∃ z, Exact Q z e ∧ Eigen Q z ∧ ∀ σ : I, σ.val • z = z ↔ σ.val • i = i := by
    have hn0 : i ∉ orbit I b := fun h => (mem_compl.mp hi) (Set.mem_toFinset.mpr h)
    have hz : ord Q (1-x i) = 0 := by
      by_contra! h'
      obtain ⟨j,hj,hj'⟩ := SunBinary.root_order (p := 2) (by decide : 0 < 2) he0
        le_rfl ha rfl (hr i) (hval i) (Nat.pos_of_ne_zero h')
      interval_cases j
      · change 0*ord Q (1-x i) = e at hj';omega
      exact hn0 ((hb' i).mpr hj')
    have hv := hval i
    rw [hz] at hv
    simpa only [add_zero] using mate hm hn ha hc x hx he hr hu i hv he0 (hx0 i)
  choose! z hz using hall
  have hnd : ¬ e ∣ e + ord Q (1-x b) := by
    intro h
    have hd : e ∣ ord Q (1-x b) := by simpa using Nat.dvd_sub h (dvd_refl e)
    have := Nat.le_of_dvd (by omega : 0 < ord Q (1-x b)) hd
    omega
  obtain ⟨σ,hσ,hfix⟩ := separate S z (fun i h => (hz i h).1)
    (fun i h => (hz i h).2.1) hy hnd hy'
  let g := toPermHom Gal(L/ℚ) A σ.val
  have hg : g b ≠ b := fun h => hσ ((hby σ).mpr h)
  have hsub : g.support ⊆ (orbit I b).toFinset := by
    intro i hi
    by_contra h
    have hh : i ∈ S := mem_compl.mpr h
    exact mem_support.mp hi (((hz i hh).2.2 σ).mp (hfix i hh))
  refine ⟨g,⟨σ.val,rfl⟩,card_support_eq_two.mp ?_⟩
  have h2 := two_le_card_support_of_ne_one (show g ≠ 1 by rintro h;exact hg (by rw [h];rfl))
  exact le_antisymm ((card_le_card hsub).trans (by rw [← Set.ncard_eq_toFinset_card',hb])) h2
end SunQuart
end

/- SunSupport -/
section
namespace SunLinear
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {G : Subgroup (Perm A)}
    {f g h : Perm A} {a : A}

lemma visits (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support) (x : A) :
    (∑ k ∈ range f.support.card, if x ∈ T.image (⇑(f^k)) then 1 else 0) ≤ T.card := by
  let S := (range f.support.card).filter fun k => x ∈ T.image (⇑(f^k))
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
  have hit (k : S) : ∃ y ∈ T, (f^k.val) y = x :=
    mem_image.mp (mem_filter.mp k.prop).2
  choose y hy he using hit
  let F : S → T := fun k => ⟨y k,hy k⟩
  have hi : Function.Injective F := by
    intro i j hij
    have h : y i = y j := congrArg Subtype.val hij
    have hp := hf.pow_eq_pow_iff.mpr ⟨y i,mem_support.mp (ht (hy _)),
      (he i).trans (by rw [h];exact (he j).symm)⟩
    have hm := pow_eq_pow_iff_modEq.mp hp
    rw [hf.orderOf] at hm
    exact Subtype.ext (hm.eq_of_lt_of_lt (mem_range.mp (mem_filter.mp i.prop).1)
      (mem_range.mp (mem_filter.mp j.prop).1))
  simpa [S] using Fintype.card_le_of_injective F hi

lemma shift (hf : f.IsCycle) (T : Finset A) (ht : T ⊆ f.support) (hy : a ∈ T)
    (hs : 6 ≤ T.card) (hl : 4*T.card+1 ≤ f.support.card)
    (hmul : 3 ∣ T.card+1 → 4*T.card+5 ≤ f.support.card) :
    ∃ k : ℕ, a ∉ T.image (⇑(f^k)) ∧
      3*((T ∩ T.image (⇑(f^k))).card+1) < T.card+1 := by
  let R := range f.support.card
  let w (x : A) (k : ℕ) : ℕ := if x ∈ T.image (⇑(f^k)) then 1 else 0
  let u (k : ℕ) := ∑ x ∈ T.erase a, w x k
  have hu : ∑ k ∈ R, u k ≤ (T.card-1)*T.card := by
    unfold u
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ T.erase a, T.card := sum_le_sum fun x _ => visits hf T ht x
      _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem hy]
  have hw : ∑ k ∈ R, w a k ≤ T.card := visits hf T ht a
  by_contra! h
  let c := 3*(T.card/3)
  have low (k : ℕ) : c ≤ c*w a k + 3*u k := by
    by_cases hk : a ∈ T.image (⇑(f^k))
    · simp only [w,if_pos hk,mul_one];omega
    have he : u k = (T ∩ T.image (⇑(f^k))).card := by
      unfold u w
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      congr 1
      ext x
      simp only [mem_filter,mem_erase,mem_inter]
      grind
    rw [he]
    have := h k hk
    unfold c
    omega
  have hh := sum_le_sum (s := R) (fun k _ => low k)
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,← mul_sum] at hh
  have hr : R.card = f.support.card := card_range _
  rw [hr] at hh
  have hm := hh.trans (Nat.add_le_add (Nat.mul_le_mul_left _ hw) (Nat.mul_le_mul_left _ hu))
  have h1 : T.card-1+1 = T.card := by omega
  by_cases h3 : 3 ∣ T.card+1
  · have h2 : c+2 = T.card := by unfold c;omega
    have hm' := (Nat.mul_le_mul_right c (hmul h3)).trans hm
    nlinarith
  have h2 : T.card ≤ c+1 := by unfold c;omega
  have hm' := (Nat.mul_le_mul_right c hl).trans hm
  nlinarith [Nat.mul_le_mul_right T.card h2]

lemma comm (hg : g ∈ G) (hh : h ∈ G) (ha : h a ≠ a) (hb : h (g a) = g a) :
    ∃ k ∈ G, k ≠ 1 ∧ k.support.card ≤ 3*(g.support ∩ h.support).card := by
  let k := (h*g)⁻¹*(g*h)
  have hm (i : A) : i ∈ k.support ↔ g (h i) ≠ h (g i) := by
    rw [mem_support,show k = _ from rfl,mul_apply,Ne,inv_eq_iff_eq]
    rfl
  have hk : a ∈ k.support := (hm a).mpr (by rw [hb]; exact g.injective.ne ha)
  refine ⟨k,G.mul_mem (G.inv_mem (G.mul_mem hh hg)) (G.mul_mem hg hh),
    fun e => by rw [e] at hk;simp at hk,?_⟩
  let D := g.support ∩ h.support
  have hs : k.support ⊆ D ∪ (D.image (⇑g⁻¹) ∪ D.image (⇑h⁻¹)) := by
    intro i hi
    have he := (hm i).mp hi
    by_cases hgi : g i = i
    · rw [hgi] at he
      have hhi : h i ≠ i := fun e => he (by rw [e,hgi])
      have hd : h i ∈ D := mem_inter.mpr ⟨mem_support.mpr he,mem_support.mpr (h.injective.ne hhi)⟩
      exact mem_union_right _ (mem_union_right _ (mem_image.mpr ⟨_,hd,h.symm_apply_apply i⟩))
    by_cases hhi : h i = i
    · rw [hhi] at he
      have hd : g i ∈ D := mem_inter.mpr ⟨mem_support.mpr (g.injective.ne hgi),mem_support.mpr he.symm⟩
      exact mem_union_right _ (mem_union_left _ (mem_image.mpr ⟨_,hd,g.symm_apply_apply i⟩))
    exact mem_union_left _ (mem_inter.mpr ⟨mem_support.mpr hgi,mem_support.mpr hhi⟩)
  have hcard := (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _))
  exact hcard.trans (by unfold D;omega)

lemma shrink (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hs : 7 ≤ g.support.card) (hd : 4*g.support.card ≤ Fintype.card A + 2)
    (hmul : 3 ∣ g.support.card → 4*g.support.card+2 ≤ Fintype.card A) :
    ∃ k ∈ G, k ≠ 1 ∧ k.support.card < g.support.card := by
  obtain ⟨a,ha⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) (two_le_card_support_of_ne_one hne))
  obtain ⟨b,hb⟩ := card_eq_one.mp (show f.supportᶜ.card = 1 by rw [card_compl];omega)
  have hb' : f b = b := notMem_support.mp (mem_compl.mp (by rw [hb];simp))
  obtain ⟨s,he⟩ := exists_smul_eq G a b
  have hsa : s.val a = b := he
  let T := (g.support.erase a).image s.val
  have ht : T ⊆ f.support := by
    intro i hi
    by_contra h
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
    have hm := mem_compl.mpr h
    rw [hb,mem_singleton,← hsa] at hm
    exact (mem_erase.mp hj).1 (s.val.injective hm)
  have hc : T.card = g.support.card - 1 :=
    (card_image_of_injective _ s.val.injective).trans (card_erase_of_mem ha)
  have ha' := mem_support.mp ha
  have hga : s.val (g a) ∈ T :=
    mem_image_of_mem _ (mem_erase.mpr ⟨ha',mem_support.mpr (g.injective.ne ha')⟩)
  obtain ⟨k,hk,hk'⟩ := shift hcy T ht hga (by omega) (by omega) (by omega)
  let q := s.val⁻¹ * f^k * s.val
  have hq : q ∈ G := G.mul_mem (G.mul_mem (G.inv_mem s.prop) (G.pow_mem hf k)) s.prop
  have hqa : q a = a := by
    simp only [q,mul_apply,hsa,pow_apply_eq_self_of_apply_eq_self hb']
    rw [← hsa];exact s.val.symm_apply_apply a
  have hu := G.mul_mem (G.mul_mem hq hg) (G.inv_mem hq)
  have hmov (i : A) : (q*g*q⁻¹) i ≠ i ↔ g (q⁻¹ i) ≠ q⁻¹ i := by
    rw [mul_apply,mul_apply,Ne,eq_inv_iff_eq.symm]
  have hit (i : A) (hi : i ≠ a) (hm : (q*g*q⁻¹) i ≠ i) :
      s.val i ∈ T.image (⇑(f^k)) := by
    have hxi : q⁻¹ i ≠ a := fun h => hi ((inv_eq_iff_eq.mp h).trans hqa)
    have hmem : s.val (q⁻¹ i) ∈ T :=
      mem_image_of_mem _ (mem_erase.mpr ⟨hxi,mem_support.mpr ((hmov i).mp hm)⟩)
    refine mem_image.mpr ⟨_,hmem,?_⟩
    have hiq := q.apply_symm_apply i
    change s.val⁻¹ ((f^k) (s.val (q⁻¹ i))) = i at hiq
    exact inv_eq_iff_eq.mp hiq
  have hfix : (q*g*q⁻¹) (g a) = g a := by
    by_contra hn
    exact hk (hit _ ha' hn)
  obtain ⟨v,hv,hv',hv''⟩ := comm hg hu ((hmov a).mpr
    (by rwa [inv_eq_iff_eq.mpr hqa.symm])) hfix
  refine ⟨v,hv,hv',hv''.trans_lt ?_⟩
  let D := g.support ∩ (q*g*q⁻¹).support
  have sub : (D.erase a).image s.val ⊆ T ∩ T.image (⇑(f^k)) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨hne,hd⟩ := mem_erase.mp hi
    obtain ⟨gi,qi⟩ := mem_inter.mp hd
    exact mem_inter.mpr ⟨mem_image_of_mem _ (mem_erase.mpr ⟨hne,gi⟩),
      hit i hne (mem_support.mp qi)⟩
  have haD : a ∈ D := mem_inter.mpr ⟨ha,mem_support.mpr
    ((hmov a).mpr (by rwa [inv_eq_iff_eq.mpr hqa.symm]))⟩
  have hc' := card_le_card sub
  rw [card_image_of_injective _ s.val.injective,card_erase_of_mem haD] at hc'
  change 3*D.card < _
  omega

theorem sharp {g : Perm A} (hn : 30 ≤ Fintype.card A) (hpr : IsPreprimitive G A) (hf : f ∈ G) (hcy : f.IsCycle)
    (hl : f.support.card + 1 = Fintype.card A) (hg : g ∈ G) (hne : g ≠ 1)
    (hd : 4*g.support.card ≤ Fintype.card A + 2)
    (hmul : 3 ∣ g.support.card → 4*g.support.card+2 ≤ Fintype.card A) :
    alternatingGroup A ≤ G := by
  by_cases hs : 7 ≤ g.support.card
  · obtain ⟨v,hv,hv',hv''⟩ := shrink hpr hf hcy hl hg hne hs hd hmul
    exact sharp (g := v) hn hpr hf hcy hl hv hv' (by omega) (by omega)
  apply SunPair.small hpr hf hcy hl hg hne
  have h := two_le_card_support_of_ne_one hne
  have hb := Nat.mul_le_mul (show g.support.card - 1 ≤ 5 by omega)
    (show g.support.card - 1 ≤ 5 by omega)
  omega
termination_by g.support.card
decreasing_by exact hv''
end SunLinear
namespace SunLinear
open OeisA217785 Polynomial MulAction
open scoped Classical

theorem cycle {n : ℕ} (hn22 : 22 ≤ n) (h8 : 8 ∣ n+2) (hp : (n+1).Prime) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    (∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card ≤ n+2 ∧
      (3 ∣ g.support.card → 4*g.support.card+2 ≤ n)) →
    ∃ σ : f.Gal, ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y := by
  intro f A G hi hpr hs
  obtain ⟨g,hg,hn,hg',h3⟩ := hs
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans hd
  obtain ⟨q,hq,hcy,hcard⟩ :=
    SunNewton.neighbor_cycle (n := n) hp (by omega) (Or.inl (dvd_refl _))
  have halt : alternatingGroup A ≤ G := by
    by_cases h30 : 30 ≤ n
    · exact sharp (by omega) hpr hq hcy (by omega) hg hn (by omega) (by omega)
    apply SunPair.small hpr hq hcy (by omega) hg hn
    have hs : g.support.card ≤ 5 := by omega
    have hle := Nat.mul_le_mul (show g.support.card-1 ≤ 4 by omega)
      (show g.support.card-1 ≤ 4 by omega)
    omega
  have hx : ¬ ∃ k : ℕ, 0 < k ∧ n = 8*k*(k+1) := by
    rintro ⟨k,_,he⟩
    rw [mul_assoc] at he
    omega
  have ho := OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.sign_obstruction (by omega : 1 ≤ n) (even_iff_two_dvd.mpr (by omega)) hx
  obtain ⟨v,hv,hv'⟩ := SunCycles.full_cycle halt (by omega) (fun _ => ho)
  exact SunCycles.lift_cycle hv hv'
end SunLinear
namespace SunLinear
open Polynomial OeisA217785 MulAction
open scoped Classical
open SunFamilies

def Pure : Prop :=
  ∀ n a : ℕ, 5 ≤ a → a.Prime → n+2 = 2^a → (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    ∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card ≤ n+2

def Mixed : Prop :=
  ∀ n a b : ℕ, 3 ≤ a → 0 < b → a.Coprime b → n+2 = 2^a*3^b → (n+1).Prime →
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    let G := (toPermHom f.Gal A).range
    Irreducible f → IsPreprimitive G A →
    ∃ g ∈ G, g ≠ 1 ∧ 4*g.support.card < n+2

def Support : Prop := Pure ∧ Mixed
end SunLinear
end

/- SunRemainder -/
section
namespace SunMirror
open Polynomial OeisA217785 SunFamilies
variable {n a b : ℕ}

theorem exponents (hp : (n+1).Prime) (ha : 2 ≤ a) (he : n+2 = 2^a*3^b) :
    (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b) := by
  have h : (2^a*3^b-1).Prime := by rw [← he,show n+2-1=n+1 by omega];exact hp
  by_cases hb : b = 0
  · rw [hb,pow_zero,mul_one] at h
    exact Or.inl ⟨hb,(Nat.prime_of_pow_sub_one_prime (by omega) h).2⟩
  refine Or.inr ⟨by omega,?_⟩
  let d := a.gcd b
  change d = 1
  by_contra hd
  obtain ⟨i,hi⟩ := (show d ∣ a from Nat.gcd_dvd_left a b)
  obtain ⟨j,hj⟩ := (show d ∣ b from Nat.gcd_dvd_right a b)
  have h' : ((2^i*3^j)^d-1).Prime := by
    rw [mul_pow,← pow_mul,← pow_mul,mul_comm i,mul_comm j,← hi,← hj];exact h
  have he' := (Nat.prime_of_pow_sub_one_prime hd h').1
  have hj' : j ≠ 0 := fun hz => hb (by rw [hj,hz,mul_zero])
  have h3 := Nat.le_self_pow hj' 3
  have hle := Nat.le_mul_of_pos_left (3^j) (by positivity : 0 < 2^i)
  omega
end SunMirror
end

/- Spiral -/
section
namespace SunSpiral
open SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e w h : ℕ} {x y z : 𝓞 L}

lemma two (he : Q.ramificationIdx ℤ = e) : Exact Q 2 e := by
  have h := ram_exact (p := 2) Q
  rwa [he,Nat.cast_ofNat] at h

lemma extend (he : Q.ramificationIdx ℤ = e) (hw : w ≤ e)
    (hx : x-1 ∈ Q^w) : x^2-1 ∈ Q^(2*w) := by
  have hsq := Ideal.mul_mem_mul hx hx
  have ht := Ideal.mul_mem_mul ((two he).lower hw) hx
  rw [two_mul, pow_add]
  convert (Q^w * Q^w).add_mem hsq ht using 1
  ring

lemma exactly (he : Q.ramificationIdx ℤ = e) (hw : w < e)
    (hx : Exact Q (x-1) w) : Exact Q (x^2-1) (2*w) := by
  have h0 := over_ne 2 Q
  have h2 := (hx.pow h0 2).add_hi (((two he).mul hx h0).lower (by omega))
  rwa [show (x-1)^2+(2:𝓞 L)*(x-1) = x^2-1 by ring] at h2

lemma climb (he : Q.ramificationIdx ℤ = e) (hlo : 0 < w) (hx : Exact Q (x-1) w)
    (hle : 2^h*w ≤ e) : Exact Q (x^(2^h)-1) (2^h*w) := by
  induction h with
  | zero => simpa using hx
  | succ h ih =>
    rw [pow_succ',mul_assoc, mul_comm 2 (2^h),pow_mul] at *
    have ht : 0 < 2^h*w := by positivity
    exact exactly he (by omega) (ih (by omega))

lemma split (he : Q.ramificationIdx ℤ = e) (hy : y ∉ Q)
    (_hw : e ≤ w) (ht : x^2-y^2 ∈ Q^(e+w+1)) :
    x-y ∈ Q^(w+1) ∨ x+y ∈ Q^(w+1) := by
  by_contra! ht'
  obtain ⟨h1,h2⟩ := ht'
  have hx := exact_ord Q (show x-y ≠ 0 by intro hz;rw [hz] at h1;simp at h1)
  have hz := exact_ord Q (show x+y ≠ 0 by intro hz;rw [hz] at h2;simp at h2)
  have h0 := over_ne 2 Q
  have hs := hx.mul hz h0
  rw [mul_comm,← sq_sub_sq] at hs
  have hm : e+w+1 ≤ ord Q (x-y)+ord Q (x+y) := by
    by_contra! h
    exact hs.2 (Ideal.pow_le_pow_right h ht)
  have hi : ord Q (x-y) ≤ w := le_of_not_gt fun h => h1 (hx.lower h)
  have hj : ord Q (x+y) ≤ w := le_of_not_gt fun h => h2 (hz.lower h)
  have hu := (Q^(e+1)).sub_mem (hz.lower (by omega)) (hx.lower (by omega))
  rw [show x+y-(x-y)=2*y by ring] at hu
  exact ((two he).mul (unit hy) h0).2 hu

lemma digits (he : Q.ramificationIdx ℤ = e) (hpos : 0 < h)
    (hx : x ∉ Q) (hx' : x^(2^h)+1 ∈ Q^(h*e+1))
    (hy' : y^(2^(h+1))-1 ∈ Q^((h+1)*e+1)) :
    ∃ k : ℕ, y^2-(x^k)^2 ∈ Q^(e+1) := by
  have aux (j : ℕ) (hj : j ≤ h) (hj0 : 0 < j) :
      ∃ k : ℕ, y^(2^j)-(x^k)^(2^j) ∈ Q^(j*e+1) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [pow_succ 2 h,pow_mul y,add_mul,one_mul,add_comm (h*e)] at hy'
      rcases split he (show (1:𝓞 L) ∉ Q from
        fun hs => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs))
        (Nat.le_mul_of_pos_left _ hpos) (by simpa using hy' : (y^(2^h))^2 - 1^2 ∈ _) with g|g
      · exact ⟨0,by simpa using g⟩
      refine ⟨1,?_⟩
      rw [pow_one]
      convert (Q^(h*e+1)).sub_mem g hx' using 1
      ring
    | of_succ j hj ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      rw [pow_succ 2 j,pow_mul y,pow_mul (x^k),add_mul,one_mul,add_comm (j*e)] at hk
      have hk0 : (x^k)^(2^j) ∉ Q := fun hs =>
        hx (hQ.isPrime.mem_of_pow_mem _ (hQ.isPrime.mem_of_pow_mem _ hs))
      rcases split he hk0 (Nat.le_mul_of_pos_left _ hj0) hk with g|g
      · exact ⟨k,g⟩
      refine ⟨k+2^(h-j),?_⟩
      rw [pow_add x,mul_pow,← pow_mul x (2^(h-j)),← pow_add 2,Nat.sub_add_cancel (by omega : j ≤ h)]
      have hu : x^(2^h)+1 ∈ Q^(j*e+1) :=
        Ideal.pow_le_pow_right (Nat.add_le_add_right (Nat.mul_le_mul_right e (by omega)) _) hx'
      convert (Q^(j*e+1)).sub_mem g (Ideal.mul_mem_left _ ((x^k)^(2^j)) hu) using 1
      ring
  simpa using aux 1 hpos (by decide)
end SunSpiral
end

/- Labels -/
section
namespace SunSpiral
open SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e n w h : ℕ} {x y : 𝓞 L}

lemma near (he : Q.ramificationIdx ℤ = e) (hn : n+2 = 2^(h+1))
    (hr : x^(n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x - ((n+1 : ℕ) : 𝓞 L)) :
    x-1 ∈ Q ∧ x ∉ Q ∧ x^(2^(h+1))-1 ∈ Q^((h+1)*e+1) := by
  have H : x^(2^(h+1))-1 = (2:𝓞 L)^(h+1)*(x-1) := by
    have hcast : (((n+2:ℕ):𝓞 L)) = (2:𝓞 L)^(h+1) := by exact_mod_cast hn
    rw [← hn,hr,← hcast]
    push_cast
    ring
  have hm : x^(2^(h+1))-1 ∈ Q := by
    rw [H]
    apply Ideal.mul_mem_right
    exact Q.pow_mem_of_mem (by simpa using (under_nat (p := 2) Q).mpr (dvd_refl 2)) _ (by omega)
  have hx : x-1 ∈ Q := by
    let K := 𝓞 L ⧸ Q
    let f := Ideal.Quotient.mk Q
    let : CharP K 2 := (CharP.charP_iff_prime_eq_zero Nat.prime_two).mpr (by
      rw [← map_natCast f]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr ((under_nat (p := 2) Q).mpr (dvd_refl _)))
    apply hQ.isPrime.mem_of_pow_mem (2^(h+1))
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    have hh : f (x^(2^(h+1))-1) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hm
    rw [map_sub,map_pow,map_one] at hh
    change f _ = _
    rw [map_pow,map_sub,map_one,sub_pow_char_pow,one_pow,hh]
  have hu : x ∉ Q := by
    intro hh
    have h1 := Q.sub_mem hh hx
    rw [sub_sub_cancel] at h1
    exact hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  refine ⟨hx,hu,?_⟩
  rw [H,pow_succ Q]
  exact Ideal.mul_mem_mul (((two he).pow (over_ne 2 Q) _).1) hx

lemma top (he : Q.ramificationIdx ℤ = e) (hh : 0 < h)
    (hw : 2^h*w = e) (hw0 : 0 < w) (hx : Exact Q (1-x) w)
    (hp : x^(2^(h+1))-1 ∈ Q^((h+1)*e+1)) :
    x^(2^h)+1 ∈ Q^(h*e+1) ∧
    orderOf (Ideal.Quotient.mk (Q^(e+1)) (x^2)) = 2^h := by
  have ht := climb he hw0 (flip hx) hw.le
  rw [hw] at ht
  have hE : 0 < e := by rw [← hw];positivity
  have hle := Nat.le_mul_of_pos_left e hh
  have h1 : (1:𝓞 L) ∉ Q := fun h => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h)
  have hplus : x^(2^h)+1 ∈ Q^(h*e+1) := by
    rw [pow_succ 2 h,pow_mul x,add_mul,one_mul,add_comm (h*e)] at hp
    exact (split he h1 hle (by simpa using hp : (x^(2^h))^2 - 1^2 ∈ _)).resolve_left
      (fun h' => ht.2 (Ideal.pow_le_pow_right (by omega) h'))
  refine ⟨hplus,?_⟩
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  apply orderOf_eq_prime_pow
  · rw [← map_pow,← pow_mul,← pow_succ']
    intro hz
    exact ht.2 (Ideal.Quotient.eq.mp (hz.trans (map_one _).symm))
  rw [← map_pow,← pow_mul,← pow_succ']
  rw [← map_one (Ideal.Quotient.mk (Q^(e+1)))]
  exact Ideal.Quotient.eq.mpr (Ideal.pow_le_pow_right (by rw [Nat.succ_mul];omega) hp)

lemma lower (he : Q.ramificationIdx ℤ = e)
    (hw : e < 2^h*w) (hx : Exact Q (1-x) w) :
    x^(2^h)-1 ∈ Q^(e+1) := by
  have step (j : ℕ) : x^(2^j)-1 ∈ Q^(min (2^j*w) (e+1)) := by
    induction j with
    | zero => simp only [pow_zero,one_mul,pow_one]; exact (flip hx).lower (min_le_left _ _)
    | succ j ih =>
      rw [pow_succ 2 j,pow_mul x,mul_comm (2^j),mul_assoc]
      by_cases hm : 2^j*w ≤ e
      · rw [min_eq_left (by omega : 2^j*w ≤ e+1)] at ih
        exact Ideal.pow_le_pow_right (min_le_left _ _) (extend he hm ih)
      rw [min_eq_right (by omega : e+1 ≤ 2^j*w)] at ih
      rw [min_eq_right (by omega : e+1 ≤ 2*(2^j*w))]
      convert Ideal.mul_mem_left _ (x^(2^j)+1) ih using 1
      ring
  simpa only [min_eq_right (show e+1 ≤ 2^h*w by omega)] using step h
variable {A : Type} [Fintype A]

lemma fiber (he : Q.ramificationIdx ℤ = e)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1)
    (i : A) (hi : Exact Q (1-x i) w) (hxi : ∀ k, x k ∉ Q)
    (hl : w < e) :
    (univ.filter fun k => Ideal.Quotient.mk (Q^(e+1)) ((x k)^2) =
      Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)).card ≤ 2 := by
  obtain ⟨B,hB,hc',_,_,hout,_⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : 0 < h+1) he i hi (hxi i) (by simpa using hl)
  apply le_trans _ hc'.le
  apply card_le_card
  intro k hk
  by_contra hd
  have h1 := hout k hd
  norm_num at h1
  have ht := exact_ord Q (sub_ne_zero.mpr (hx.ne (show i ≠ k by rintro rfl;contradiction)))
  have hz := (two he).mul (unit (hxi k)) (over_ne 2 Q)
  have hh := ht.add_hi (hz.lower (by omega))
  rw [show x i-x k+2*x k = x i+x k by ring] at hh
  have hsq := hh.mul ht (over_ne 2 Q)
  rw [← sq_sub_sq] at hsq
  exact hsq.2 (Ideal.pow_le_pow_right (by omega : ord Q (x i-x k)+ord Q (x i-x k)+1 ≤ e+1) (Ideal.Quotient.eq.mp (mem_filter.mp hk).2.symm))
end SunSpiral
end

/- Det -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset Matrix MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] {q e h w : ℕ}

lemma square {R : Type} [CommRing R] (r : Fin q → R) :
    (vandermonde r).det ^ 2 = (-1 : R)^(q * (q-1) / 2) *
      ∏ i, ∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j) := by
  have hsum : ∑ i : Fin q, (Ioi i).card = q * (q-1) / 2 := by
    simp_rw [Fin.card_Ioi]
    rw [← Finset.sum_range (f := fun i => q - 1 - i), ← sum_range_id]
    exact sum_range_reflect (fun i => i) q
  rw [det_vandermonde, ← hsum, ← prod_pow_eq_pow_sum,
    ← prod_prod_Ioi_mul_eq_prod_prod_off_diag (fun i j => r j - r i), ← prod_mul_distrib,
    ← prod_pow]
  refine prod_congr rfl fun i _ => ?_
  rw [← prod_const, ← prod_mul_distrib, ← prod_pow]
  refine prod_congr rfl fun j _ => ?_
  ring

set_option maxHeartbeats 800000 in
lemma odd_action (he : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (hq : Even q) (hw : q*w = e)
    (r : Fin q → 𝓞 L)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin q))
    (hπ : ∀ σ i, r (π σ i) = σ.val • r i)
    (hd : ∀ i, Exact Q (∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j)) (h*e+w)) :
    ∃ σ, sign (π σ) ≠ 1 := by
  by_contra! hsign
  let V := vandermonde r
  have fixed (σ : Q.inertia Gal(L/ℚ)) : σ.val • V.det = V.det := by
    let F := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hmat : V.map F = V.submatrix (π σ) id := by
      ext i j
      simp only [V,Matrix.map_apply,vandermonde_apply,submatrix_apply,id_eq,hπ,map_pow]
      rfl
    change F V.det = V.det
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hmat,det_permute,hsign]
    simp
  have h0 := over_ne 2 Q
  have hp := exact_prod h0 _ (fun _ => h*e+w) hd univ
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have hu : (-1:𝓞 L) ∉ Q := fun h' => (Ideal.IsPrime.ne_top (I := Q) inferInstance)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem h'))
  have hs := ((unit hu).pow h0 (q*(q-1)/2)).mul hp h0
  rw [← square,mul_zero,zero_add] at hs
  have hn : V.det ≠ 0 := fun h' => hs.nz (by change V.det^2 = _;simp [h'])
  have hx := exact_ord Q hn
  have hdiv := fixed_dvd 2 Q fixed hx
  rw [he] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have heq := hs.unique (hx.pow h0 2)
  rw [mul_add,hw,hb] at heq
  obtain ⟨k,hk⟩ := hq
  have heq' : (q*h+1)*e = (2*b)*e := by
    rw [add_mul,one_mul,mul_assoc,heq]
    ring
  have ht := Nat.eq_of_mul_eq_mul_right hpos heq'
  rw [hk,add_mul] at ht
  omega
end SunSpiral
end

/- Pattern -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset
open scoped Classical
variable {A : Type} [Fintype A] [DecidableEq A] {f : Perm A} {D d : ℕ}

lemma sizes (hD : D = 2^d) (hno : ∀ i, (f^D) i ≠ i) (hfour : f^(4*D) = 1)
    (g : Perm A) (hg : g ∈ f.cycleFactorsFinset) :
    g.support.card = 2*D ∨ g.support.card = 4*D := by
  have hcy := (mem_cycleFactorsFinset_iff.mp hg).1
  obtain ⟨i,hi⟩ := hcy.nonempty_support
  have hc := cycle_is_cycleOf hi hg
  have hd := (f.orderOf_cycleOf_dvd_orderOf i).trans (orderOf_dvd_of_pow_eq_one hfour)
  rw [← hc,hcy.orderOf,hD,show 4*2^d = 2^(d+2) by ring] at hd
  obtain ⟨k,hk,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have hl : d < k := by
    by_contra! h
    have hd' : orderOf g ∣ D := by rw [hcy.orderOf,he,hD];exact pow_dvd_pow _ h
    apply hno i
    rw [← cycleOf_pow_apply_self,← hc]
    obtain ⟨r,hr⟩ := hd'
    rw [hr,pow_mul,pow_orderOf_eq_one,one_pow,one_apply]
  rw [he,hD]
  rcases (by omega : k = d+1 ∨ k = d+2) with rfl|rfl
  · left;ring
  · right;ring

lemma pattern (hD : D = 2^d) (hc : Fintype.card A = 8*D) (hs : sign f ≠ 1)
    (hno : ∀ i, (f^D) i ≠ i) (hfour : f^(4*D) = 1) :
    f^(2*D) ≠ 1 ∧ (f^(2*D)).support.card ≤ 4*D := by
  have hpos : 0 < D := hD ▸ (by positivity : 0 < 2^d)
  have hfull : f.support = univ := eq_univ_of_forall fun i =>
    mem_support.mpr fun h => hno i (pow_apply_eq_self_of_apply_eq_self h D)
  have ht := sum_cycleType f
  rw [hfull,card_univ,hc] at ht
  have hsum : ∑ g ∈ f.cycleFactorsFinset, g.support.card = 8*D := ht
  have hf := sizes hD hno hfour
  let S := f.cycleFactorsFinset
  have hlo : 2 ≤ S.card := by
    have hle : 8*D ≤ ∑ _g ∈ S, 4*D := hsum ▸ sum_le_sum fun g hg =>
      (hf g hg).elim (fun he => by omega) le_of_eq
    rw [sum_const,smul_eq_mul] at hle
    by_contra! hh
    nlinarith
  have hhi : S.card ≤ 4 := by
    have hle : ∑ _g ∈ S, 2*D ≤ 8*D := hsum ▸ sum_le_sum fun g hg =>
      (hf g hg).elim (fun he => he.ge) (fun he => by omega)
    rw [sum_const,smul_eq_mul] at hle
    by_contra! hh
    nlinarith
  have hcard : S.card = 3 := by
    by_contra hh
    apply hs
    rw [sign_of_cycleType,ht,cycleType_def,Multiset.card_map]
    change (-1:ℤˣ)^(8*D+S.card) = 1
    exact Even.neg_one_pow (even_iff_two_dvd.mpr (by omega))
  obtain ⟨u,v,z,huv,huz,hvz,he⟩ := card_eq_three.mp hcard
  have hu := hf u (by change u ∈ S;rw [he];simp)
  have hv := hf v (by change v ∈ S;rw [he];simp)
  have hz := hf z (by change z ∈ S;rw [he];simp)
  change (∑ g ∈ S, g.support.card) = _ at hsum
  rw [he,sum_insert (by simp [huv,huz]),sum_insert (by simp [hvz]),sum_singleton] at hsum
  have hex : ∃ g ∈ S, g.support.card = 4*D ∧ ∀ t ∈ S, t ≠ g → t.support.card = 2*D := by
    rw [he]
    simp only [mem_insert,mem_singleton]
    rcases hu with hu|hu
    · rcases hv with hv|hv
      · refine ⟨z,by simp,by omega,?_⟩
        rintro t (rfl|rfl|rfl) hne <;> first | assumption | contradiction
      · refine ⟨v,by simp,hv,?_⟩
        rintro t (rfl|rfl|rfl) hne <;> first | assumption | contradiction | omega
    · refine ⟨u,by simp,hu,?_⟩
      rintro t (rfl|rfl|rfl) hne <;> first | contradiction | omega
  obtain ⟨g,hg,hg',hrest⟩ := hex
  have hcy := (mem_cycleFactorsFinset_iff.mp hg).1
  constructor
  · intro h
    have hd : orderOf g ∣ 2*D := by
      obtain ⟨x,hx⟩ := hcy.nonempty_support
      rw [cycle_is_cycleOf hx hg]
      exact (f.orderOf_cycleOf_dvd_orderOf x).trans (orderOf_dvd_of_pow_eq_one h)
    rw [hcy.orderOf,hg'] at hd
    have := Nat.le_of_dvd (by omega : 0 < 2*D) hd
    omega
  rw [← hg']
  apply card_le_card
  intro i hi
  have hfi := support_pow_le f _ hi
  have hmem := cycleOf_mem_cycleFactorsFinset_iff.mpr hfi
  by_cases heq : f.cycleOf i = g
  · rw [← heq,mem_support,cycleOf_apply_self]
    exact mem_support.mp hfi
  have hc' := hrest _ hmem heq
  have hord := (isCycle_cycleOf _ (mem_support.mp hfi)).orderOf.trans hc'
  apply False.elim
  apply mem_support.mp hi
  rw [← cycleOf_pow_apply_self,← hord,pow_orderOf_eq_one,one_apply]
end SunSpiral
end

/- Powers -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A B R I : Type} [Monoid R] [Group I] {u d q D : ℕ}

lemma power_lift (hu : Odd u) (d : ℕ) :
    ∃ t, u^(2^(d+1)) = 1+2^(d+3)*t := by
  induction d with
  | zero =>
    obtain ⟨k,rfl⟩ := hu
    rcases Nat.even_or_odd k with h|h
    · obtain ⟨m,rfl⟩ := h
      exact ⟨2*m^2+m,by ring⟩
    obtain ⟨m,rfl⟩ := h
    exact ⟨2*m^2+3*m+1,by ring⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+2)*t^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

lemma five (d : ℕ) : ∃ t : ℕ, 5^(2^(d+1)) = 1+2^(d+3)*(2*t+1) := by
  induction d with
  | zero => exact ⟨1,rfl⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+1)*(2*t+1)^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

lemma four_five {x : R} (ho : orderOf x = 2^(d+4)) : x^(5^(2^(d+1))) ≠ x := by
  intro he
  obtain ⟨k,hk⟩ := five d
  have ht : x^(2^(d+3)*(2*k+1)) = 1 := by
    have hp := pow_orderOf_eq_one x
    rw [ho] at hp
    rw [hk,pow_add,pow_one] at he
    have hne : 1 ≤ 2^(d+4) := Nat.succ_le_of_lt (by positivity)
    have hl := congrArg (fun z => x^(2^(d+4)-1)*z) he
    rwa [← mul_assoc,← pow_succ, Nat.sub_add_cancel hne,hp,one_mul] at hl
  have hd := orderOf_dvd_of_pow_eq_one ht
  rw [ho,pow_succ 2 (d+3),Nat.mul_dvd_mul_iff_left (by positivity)] at hd
  omega

lemma by_power {z : B → R} [MulAction I B] {σ : I} (hs : ∀ i, z (σ • i) = z i ^ u)
    (k : ℕ) (i : B) : z (σ^k • i) = z i ^ (u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ',mul_smul,hs,ih,← pow_mul,pow_succ]

lemma close_power {x : R} (hu : Odd u) (hx : x^(2^(d+3)) = 1) :
    x^(u^(2^(d+1))) = x := by
  obtain ⟨t,ht⟩ := power_lift hu d
  rw [ht,pow_add,pow_mul,hx,one_pow,pow_one,mul_one]

lemma full_power {x : R} (hu : Odd u) (hx : x^(2^(d+4)) = 1) :
    x^(u^(2*2^(d+1))) = x := by
  rw [← pow_succ']
  exact close_power hu hx

lemma odd_mul {x : R} (hx : orderOf x = 2^(d+4)) (hu : orderOf (x^u) = 2^(d+4)) :
    Odd u := by
  rcases Nat.even_or_odd u with h|h
  · obtain ⟨k,rfl⟩ := h
    have ht : (x^(k+k))^(2^(d+3)) = 1 := by
      rw [← pow_mul,show (k+k)*2^(d+3) = 2^(d+4)*k by ring,pow_mul,← hx,pow_orderOf_eq_one,one_pow]
    have hd := orderOf_dvd_of_pow_eq_one ht
    rw [hu,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hd
    omega
  exact h

lemma five_exists [Fintype A] {r : A → R} {x : R}
    (hc : Fintype.card A = 2^(d+4)) (hord : orderOf x = 2^(d+4))
    (ho : ∀ i, orderOf (r i) = 2^(d+4))
    (hp : ∀ i, ∃ k : ℕ, r i = x^k)
    (hf : ∀ i, (univ.filter fun j => r j = r i).card ≤ 2) :
    ∃ i, r i = x^5 := by
  let T := (range (2^(d+3))).image fun k => x^(2*k+1)
  have hsub : univ.image r ⊆ T := by
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    obtain ⟨k,hk⟩ := hp i
    obtain ⟨l,rfl⟩ := odd_mul hord (hk ▸ ho i)
    refine mem_image.mpr ⟨l % 2^(d+3),mem_range.mpr (Nat.mod_lt _ (by positivity)),?_⟩
    rw [hk]
    conv_rhs =>
      rw [← Nat.mod_add_div l (2^(d+3)),mul_add,← mul_assoc,← pow_succ',add_right_comm,
        pow_add,pow_mul,← hord,pow_orderOf_eq_one,one_pow,mul_one]
  have hb : (univ : Finset A).card ≤ 2 * (univ.image r).card := by
    apply card_le_mul_card_image_of_maps_to (f := r) (fun i hi => mem_image_of_mem _ hi)
    intro y hy
    obtain ⟨i,_,rfl⟩ := mem_image.mp hy
    exact hf i
  have hm : T.card ≤ 2^(d+3) := card_image_le.trans (card_range _).le
  rw [card_univ,hc,pow_succ 2 (d+3)] at hb
  have heq := eq_of_subset_of_card_le hsub (by omega)
  have ht : x^5 ∈ T := mem_image.mpr ⟨2,mem_range.mpr
    (lt_of_lt_of_le (by decide : 2 < 2^3) (Nat.pow_le_pow_right (by decide) (by omega))),rfl⟩
  rw [← heq] at ht
  obtain ⟨i,_,hi⟩ := mem_image.mp ht
  exact ⟨i,hi⟩
end SunSpiral
end

/- Action -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {A B R I : Type} [Monoid R] [Group I] [MulAction I B]
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {d : ℕ}

omit [Fintype B] [DecidableEq B] in
lemma choose_odd (π : I →* Perm A) (o : B) (z : B → R)
    (hodd : ∃ σ, sign (π σ) ≠ 1)
    (ho : orderOf (z o) = 2^(d+4))
    (h5 : ∃ σ : I, z (σ • o) = z o ^ 5)
    (hp : ∀ σ : I, ∃ u : ℕ, z (σ • o) = z o ^ u)
    (he : ∀ (σ : I) (u : ℕ), z (σ • o) = z o ^ u → ∀ i, z (σ • i) = z i ^ u) :
    ∃ σ : I, sign (π σ) ≠ 1 ∧ z (σ^(2^(d+1)) • o) ≠ z o := by
  obtain ⟨σ,hσ⟩ := hodd
  obtain ⟨τ,hτ⟩ := h5
  let D := 2^(d+1)
  have ht : z (τ^D • o) ≠ z o := by rw [by_power (he τ _ hτ)];exact four_five ho
  by_cases h : sign (π τ) = 1
  · by_cases hs : z (σ^D • o) = z o
    · refine ⟨τ*σ,by rwa [map_mul,map_mul,h,one_mul],?_⟩
      obtain ⟨u,hu⟩ := hp σ
      have hm (i : B) : z ((τ*σ) • i) = z i ^ (u*5) := by
        rw [mul_smul,he τ _ hτ,he σ _ hu,pow_mul]
      rw [by_power hm,mul_pow,pow_mul,← by_power (he σ _ hu)]
      change z (σ^D • o)^(5^D) ≠ z o
      rw [hs]
      exact four_five ho
    exact ⟨σ,hσ,hs⟩
  exact ⟨τ,h,ht⟩

omit [Monoid R] in
lemma twice {z : B → R} (hf : ∀ i, (univ.filter fun j => z j = z i).card ≤ 2)
    (τ : I) (i : B) (h : z (τ • i) = z i) (h' : z (τ • τ • i) = z i) :
    τ • τ • i = i := by
  by_cases hh : τ • i = i
  · rw [hh,hh]
  by_contra hn
  have hne : τ • τ • i ≠ τ • i := fun ht => hh (MulAction.injective τ ht)
  have ht : ({τ • τ • i,τ • i,i} : Finset B) ⊆ univ.filter fun j => z j = z i := by
    simp [insert_subset_iff,h,h']
  have hc := (card_le_card ht).trans (hf i)
  simp [hne,hn,hh] at hc

set_option maxHeartbeats 1200000 in
lemma isolate (π : I →* Perm A) (f : A → B) (hinj : Function.Injective f)
    (heq : ∀ σ i, f (π σ i) = σ • f i)
    (htr : ∀ i j, ∃ σ : I, σ • f i = f j)
    (ha : Fintype.card A = 2^(d+4))
    (hodd : ∃ σ, sign (π σ) ≠ 1)
    (o : A) (z : B → R)
    (ho : ∀ i, orderOf (z (f i)) = 2^(d+4))
    (hl : ∀ j, j ∉ Set.range f → z j ^ (2^(d+3)) = 1)
    (hf : ∀ i, (univ.filter fun j => z j = z i).card ≤ 2)
    (hp : ∀ i, ∃ k : ℕ, z i = z (f o) ^ k)
    (he : ∀ (σ : I) (u : ℕ), z (σ • f o) = z (f o) ^ u → ∀ i, z (σ • i) = z i ^ u) :
    ∃ σ : I, (∃ j : B, σ • j ≠ j) ∧ (univ.filter fun j : B => σ • j ≠ j).card ≤ 2^(d+3) := by
  have hf' (i : A) : (univ.filter fun j => z (f j) = z (f i)).card ≤ 2 := by
    apply le_trans _ (hf (f i))
    apply card_le_card_of_injOn f _ hinj.injOn
    intro j hj
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩
  obtain ⟨i,hi⟩ := five_exists (r := fun i => z (f i)) ha (ho o) ho (fun i => hp _) hf'
  obtain ⟨τ,hτ⟩ := htr o i
  obtain ⟨σ,hσ,hs⟩ := choose_odd π (f o) z hodd (ho o) ⟨τ,by rw [hτ];exact hi⟩
    (fun σ => hp _) he
  obtain ⟨u,hu⟩ := hp (σ • f o)
  have huo : Odd u := odd_mul (ho o) (by rw [← hu,← heq,ho])
  let D := 2^(d+1)
  have hno (j : A) : (π σ ^ D) j ≠ j := by
    intro h
    obtain ⟨γ,hγ⟩ := htr j o
    obtain ⟨v,hv⟩ := hp (γ • f o)
    have hx := congrArg f h
    rw [← map_pow,heq] at hx
    apply hs
    rw [by_power (he σ _ hu),← hγ,he γ _ hv,← pow_mul,mul_comm,pow_mul,← by_power (he σ _ hu)]
    rw [show σ ^ (2^(d+1)) • f j = _ from hx]
  have close (j : B) : z (σ^(2*D) • j) = z j := by
    rw [by_power (he σ _ hu)]
    refine full_power huo ?_
    obtain ⟨t,ht⟩ := hp j
    rw [ht,← pow_mul,mul_comm,pow_mul,← ho o,pow_orderOf_eq_one,one_pow]
  have hfour : π σ ^ (4*D) = 1 := by
    ext j
    apply hinj
    rw [← map_pow,heq,one_apply,show 4*D=2*D+2*D by omega,pow_add,mul_smul]
    exact twice hf _ _ (close _) ((close _).trans (close _))
  have hlow (j : B) (hj : j ∉ Set.range f) : σ^(2*D) • j = j := by
    have hm : z (σ^D • j) = z j := by rw [by_power (he σ _ hu)];exact close_power huo (hl j hj)
    have hq := close j
    rw [two_mul,pow_add,mul_smul] at hq ⊢
    exact twice hf _ _ hm hq
  have hcard : Fintype.card A = 8*D := by rw [ha];unfold D;ring
  obtain ⟨hne,hsize⟩ := pattern (show D = 2^(d+1) from rfl) hcard hσ hno hfour
  refine ⟨σ^(2*D),?_,?_⟩
  · by_contra! h
    apply hne
    ext j
    apply hinj
    rw [← map_pow,heq,h,one_apply]
  have hsub : (univ.filter fun j => σ^(2*D) • j ≠ j) ⊆ (π σ^(2*D)).support.image f := by
    intro j hj
    have hm := (mem_filter.mp hj).2
    obtain ⟨t,rfl⟩ := (by_contra fun h => hm (hlow _ h) : j ∈ Set.range f)
    refine mem_image.mpr ⟨t,mem_support.mpr ?_,rfl⟩
    intro h
    apply hm
    rw [← heq, map_pow,h]
  exact (card_le_card hsub).trans (card_image_le.trans (hsize.trans (by unfold D;exact le_of_eq (by ring))))
end SunSpiral
end

/- Greatest -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] {n d e h : ℕ}

set_option maxHeartbeats 1000000 in
lemma layer_sign (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1) (hh : 0 < h)
    (heq : Q.ramificationIdx ℤ = e) (hpos : 0 < e) (hxi : ∀ i, x i ∉ Q)
    (f : Fin (2^h) → A) (hinj : Function.Injective f)
    (hf : ∀ i, i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^h))) (hπ : ∀ σ i, f (π σ i) = σ • f i) :
    ∃ σ, sign (π σ) ≠ 1 := by
  let o : Fin (2^h) := ⟨0,by positivity⟩
  let w := ord Q (1-x (f o))
  have hw : 2^h*w = e := (hf _).mp ⟨o,rfl⟩
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw.symm ▸ hpos)
  have hqi : 0 < 2^h := by positivity
  have hiff (i : A) : i ∈ Set.range f ↔ ord Q (1-x i) = w := by
    rw [hf,← hw,mul_right_inj' hqi.ne']
  apply odd_action (h := h) heq hpos (even_iff_two_dvd.mpr (dvd_pow_self _ hh.ne'))
    hw (fun i => x (f i)) π (fun σ i => by rw [hπ];exact he σ.val _)
  intro i
  have hi : Exact Q (1-x (f i)) w := by
    rw [← (hiff _).mp ⟨i,rfl⟩]
    exact exact_ord Q (sub_ne_zero.mpr (hu _).symm)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hlt : 2^l*w < e := by
    rw [← hw,pow_succ,mul_right_comm]
    have : 0 < 2^l*w := by positivity
    omega
  obtain ⟨B,_,hB,ht,_,_,hval⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : l < l+1+1) heq (f i) hi (hxi _) hlt
  have heB : B = univ.image f := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨t,rfl⟩ := (hiff j).mpr (hval j hj)
    exact mem_image_of_mem _ (mem_univ t))
    (by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,hB])
  rw [heB] at ht
  have hp : (∏ j ∈ ({i}ᶜ : Finset _), (x (f i) - x (f j))) =
      ∏ j ∈ (univ.image f).erase (f i), (x (f i)-x j) := by
    refine prod_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_erase.mpr ⟨hinj.ne (by simpa using hj),mem_image_of_mem _ (mem_univ _)⟩
    intro j hj
    obtain ⟨hj',hm⟩ := mem_erase.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact ⟨k,by simpa using (show k ≠ i from fun h => hj' (congrArg f h)),rfl⟩
  rwa [hp]
end SunSpiral
end

/- Orbit -/
section
namespace SunSpiral
open Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {Q : Ideal (𝓞 L)} [Q.IsMaximal]
    [Q.LiesOver (Ideal.span {(2 : ℤ)})] {n d e h : ℕ}

omit [IsGalois ℚ L] [Fintype A] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2 : ℤ)})] in
lemma transport (x : A → 𝓞 L) (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (o : A) (e : ℕ) (σ : Q.inertia Gal(L/ℚ)) (u : ℕ) :
    let z (i : A) := Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)
    (∀ i, ∃ k : ℕ, z i = z o ^ k) → z (σ • o) = z o ^ u → ∀ i, z (σ • i) = z i ^ u := by
  intro z hz hu i
  obtain ⟨k,hk⟩ := hz i
  rw [hk,← pow_mul,mul_comm,pow_mul,← hu]
  unfold z at hk ⊢
  rw [← map_pow] at hk ⊢
  have h := SunLift.preserves σ _ (Ideal.Quotient.eq.mp hk)
  rw [smul_sub,smul_pow',smul_pow',smul_pow',← he,← he] at h
  exact Ideal.Quotient.eq.mpr h

set_option maxHeartbeats 1800000 in
theorem small (hn : n+2 = 2^(d+5)) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    ∃ σ : Q.inertia Gal(L/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+3) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa using (inferInstance : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}))
  let h := d+4
  have hh : 0 < h := by unfold h;omega
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hpos : 0 < e := (two rfl).pos.mpr (by
    simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
  have ha : ((n+2)*(n+2-1)).factorization 2 = h+1 := by
    have h2 : 2 ∣ n+2 := by rw [hn];exact dvd_pow_self _ (by omega)
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n+2-1),add_zero,hn,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr hh
    (by omega : h < h+1) Q
  simp only [width,if_neg hh.ne',show 2-1=1 by decide,mul_one] at hb hb'
  let O := orbit I b
  let t : Fin (2^h) ≃ O := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard O).trans hb)).symm
  let f (i : Fin (2^h)) := (t i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp t.injective
  have hf (i : A) : i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e := by
    rw [← hb' i]
    constructor
    · rintro ⟨j,rfl⟩;exact (t j).prop
    intro hi
    exact ⟨t.symm ⟨i,hi⟩,congrArg Subtype.val (t.apply_symm_apply ⟨i,hi⟩)⟩
  let π := t.symm.permCongrHom.toMonoidHom.comp (toPermHom I O)
  have hπ (σ : I) (i : Fin (2^h)) : f (π σ i) = σ • f i := by
    change (t (t.symm ((toPermHom I O σ) (t i)))).val = _
    rw [t.apply_symm_apply]
    rfl
  have htr (i j : Fin (2^h)) : ∃ σ : I, σ • f i = f j := by
    change f j ∈ orbit I (f i)
    rw [orbit_eq_iff.mpr (show f i ∈ orbit I b from (t i).prop)]
    exact (t j).prop
  have hn' : n+2 = 2^(h+1) := hn
  have hy (i : A) := near (Q := Q) rfl hn' (hr i)
  have hxi (i : A) := (hy i).2.1
  have hodd := layer_sign hc x hx hu hr he ha hh rfl hpos hxi f hinj hf π hπ
  let z (i : A) := Ideal.Quotient.mk (Q^(e+1)) ((x i)^2)
  have hi (i : A) := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  have hw (i : A) : 0 < ord Q (1-x i) := (hi i).pos.mpr (by simpa [neg_sub] using Q.neg_mem (hy i).1)
  have bounds (i : A) : ord Q (1-x i) < e ∧ e ≤ 2^h*ord Q (1-x i) := by
    obtain ⟨r,hr',hr''⟩ := SunBinary.root_order (by omega) hpos le_rfl ha rfl (hr i) (hi i) (hw i)
    by_cases hz : r = 0
    · simp [width,hz] at hr''
      omega
    simp only [width,if_neg hz,show 2-1=1 by decide,mul_one] at hr''
    exact ⟨hr'' ▸ lt_mul_of_one_lt_left (hw i) (one_lt_pow₀ (by decide) hz),
      hr'' ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))⟩
  have htop (i : Fin (2^h)) :=
    top (Q := Q) rfl hh ((hf _).mp ⟨i,rfl⟩) (hw _) (hi _) (hy (f i)).2.2
  let o : Fin (2^h) := ⟨0,by positivity⟩
  have hp (i : A) : ∃ k : ℕ, z i = z (f o)^k := by
    obtain ⟨k,hk⟩ := digits (Q := Q) rfl hh (hxi _) (htop o).1 (hy i).2.2
    refine ⟨k,?_⟩
    unfold z
    rw [← map_pow,← pow_mul,mul_comm, pow_mul]
    exact Ideal.Quotient.eq.mpr hk
  have hl (j : A) (hj : j ∉ Set.range f) : z j ^ (2^(d+3)) = 1 := by
    have hd := lt_of_le_of_ne (bounds j).2 (Ne.symm (mt (hf j).mpr hj))
    unfold z
    rw [← map_pow,← pow_mul,← pow_succ',← map_one (Ideal.Quotient.mk (Q^(e+1)))]
    exact Ideal.Quotient.eq.mpr (lower rfl hd (hi j))
  exact isolate (d := d) π f hinj hπ htr (Fintype.card_fin _) hodd o z
    (fun i => (htop i).2) hl
    (fun i => fiber rfl hc x hx hu hr ha i (hi i) hxi (bounds i).1)
    hp (fun σ u => transport x he (f o) e σ u hp)
end SunSpiral
end

/- Pure -/
section
namespace SunSpiral
open Polynomial OeisA217785 SunFamilies NumberField MulAction
open scoped Classical

theorem pure : SunLinear.Pure := by
  intro n a ha _ hn _ f A G hi _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' ha
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  obtain ⟨σ,⟨j,hj⟩,hm⟩ := small hn hc x hx hu he hr Q
  let g := toPermHom f.Gal A σ.val
  have hne : g ≠ 1 := fun h => hj (show g j = j by rw [h];rfl)
  refine ⟨g,⟨σ.val,rfl⟩,hne,?_⟩
  rw [hn, show 2^(d+5) = 4*2^(d+3) by ring]
  have hsupport : g.support = Finset.univ.filter (fun j : A => σ • j ≠ j) := by
    ext j
    rw [Equiv.Perm.mem_support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl
  rw [hsupport]
  apply Nat.mul_le_mul_left
  convert hm using 2
  ext j
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
end SunSpiral
end

/- Pairs -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A B I : Type} [Group I] [MulAction I A] {K d : ℕ}

structure Labels (I : Type) [Group I] [MulAction I A] (f : A → B) : Prop where
  eqv : ∀ (ρ : I) {i j}, f i = f j → f (ρ • i) = f (ρ • j)
  commute : ∀ (ρ τ : I) i, f (ρ • τ • i) = f (τ • ρ • i)
  pair : ∀ {i j k}, f j = f i → f k = f i → j ≠ i → k ≠ i → j = k
variable {f : A → B} (F : Labels I f) {σ τ : I} {i j : A}

include F
lemma backward (ρ : I) (h : f (ρ • i) = f (ρ • j)) : f i = f j := by
  simpa using F.eqv ρ⁻¹ h

lemma flip (h : f (σ • i) = f i) : σ • σ • i = i := by
  by_cases hh : σ • i = i
  · rw [hh,hh]
  by_contra hn
  exact hh (MulAction.injective σ (F.pair ((F.eqv σ h).trans h) h hn hh))

lemma same (hc : ∀ i, f (σ • i) = f i) (h : f i = f j) (hj : σ • j = j) :
    σ • i = i := by
  by_cases he : i = j
  · rwa [he]
  by_contra hn
  exact he (MulAction.injective σ ((F.pair (hc i) h.symm hn (Ne.symm he)).trans hj.symm))

lemma either_way (hc : ∀ i, f (σ • i) = f i) (hn : τ • σ • i ≠ σ • τ • i) :
    (σ • i ≠ i ∧ σ • τ • i = τ • i) ∨ (σ • τ • i ≠ τ • i ∧ σ • i = i) := by
  by_cases h : σ • i = i
  · exact Or.inr ⟨fun h' => hn (by rw [h,h']),h⟩
  exact Or.inl ⟨h,by_contra fun hh =>
    hn (F.pair (F.eqv τ (hc i)) (hc _) (fun h' => h (MulAction.injective τ h')) hh)⟩

lemma distinct (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i) (hi : σ^K • i ≠ i) :
    Injective (fun k : Fin K => f (σ^k.val • i)) := by
  let g := fun i : A => σ • i
  have hg (k : ℕ) : g^[k] i = σ^k • i := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,pow_succ',mul_smul]
  have hper (k : ℕ) : minimalPeriod g i ∣ k ↔ σ^k • i = i := by
    rw [← isPeriodicPt_iff_minimalPeriod_dvd]
    exact (congrArg (fun z => z = i) (hg k)).to_iff
  have hd : minimalPeriod g i ∣ 2^(d+1) := by
    rw [hper,pow_succ',← hK,two_mul,pow_add,mul_smul]
    exact flip F (hc _)
  obtain ⟨l,hl,he⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
  have he' : minimalPeriod g i = 2*K := by
    by_cases hh : l ≤ d
    · exact False.elim (hi ((hper _).mp (by rw [he,hK]; exact pow_dvd_pow _ hh)))
    rw [he, show l=d+1 by omega, pow_succ',hK]
  have small (a b : Fin K) (hab : a ≤ b)
      (h : f (σ^a.val • i) = f (σ^b.val • i)) : a = b := by
    have ht : f (σ^(b.val-a.val) • i) = f i := by
      apply backward F (σ^a.val)
      rw [← mul_smul,← pow_add,Nat.add_sub_of_le hab]
      exact h.symm
    have hdiv : minimalPeriod g i ∣ 2*(b.val-a.val) := by
      rw [hper,two_mul,pow_add,mul_smul]
      exact flip F ht
    rw [he'] at hdiv
    apply Fin.ext
    change a.val ≤ b.val at hab
    by_contra hh
    have := Nat.le_of_dvd (by omega : 0 < 2*(b.val-a.val)) hdiv
    omega
  intro a b hab
  exact (le_total a b).elim (fun h => small a b h hab) (fun h => (small b a h hab.symm).symm)

def steps (σ τ : I) (i : A) : Fin K ⊕ Fin K → A :=
  Sum.elim (fun k => σ^k.val • i) (fun k => σ^k.val • τ • i)

lemma two_runs (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i) :
    Injective (f ∘ steps (K := K) σ τ i) := by
  have hd := distinct F hK hc hi
  have move (k : Fin K) (a : A) :
      σ^K • σ^k.val • a = σ^k.val • σ^K • a := by
    rw [← mul_smul,← mul_smul,← pow_add,← pow_add,add_comm]
  have hne (k l : Fin K) : f (σ^k.val • i) ≠ f (σ^l.val • τ • i) := by
    intro he
    have h' := same F hc he (by rw [move,hj])
    rw [move] at h'
    exact hi (MulAction.injective _ h')
  rintro (a|a) (b|b) h
  · exact congrArg Sum.inl (hd h)
  · exact (hne a b h).elim
  · exact (hne b a h.symm).elim
  · change f (σ^a.val • τ • i) = f (σ^b.val • τ • i) at h
    rw [F.commute,F.commute (σ^b.val)] at h
    exact congrArg Sum.inr (hd (backward F τ h))
end SunPairs
end

/- Fill -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A B I : Type} [Group I] [MulAction I A] {K d : ℕ}
  {f : A → B} (F : Labels I f) {σ τ : I} {i j : A}

lemma on_run (k : Fin K ⊕ Fin K) : ∃ ρ : I, ∀ i : A, steps σ τ i k = ρ • i := by
  cases k with
  | inl k => exact ⟨σ^k.val,fun _ => rfl⟩
  | inr k => exact ⟨σ^k.val*τ,fun _ => (mul_smul ..).symm⟩

def Bound (I : Type) [Group I] [MulAction I A] (f : A → B) (i : A) (n : ℕ) :=
  ∃ S : Finset B, S.card ≤ n ∧ ∀ ρ : I, f (ρ • i) ∈ S

lemma Bound.move {r : ℕ} (h : Bound I f i r) (τ : I) : Bound I f (τ • i) r := by
  obtain ⟨S,hS,h'⟩ := h
  exact ⟨S,hS,fun ρ => by rw [← mul_smul];exact h' _⟩

include F in
lemma fill (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i)
    {r : ℕ} (hb : Bound I f i r) :
    2*K ≤ r ∧ (r ≤ 2*K → ∀ ρ : I, ∃ k : Fin K ⊕ Fin K, f (ρ • i) = f (steps σ τ i k)) := by
  obtain ⟨S,hS,h'⟩ := hb
  let U := univ.image (f ∘ steps (K := K) σ τ i)
  have hcard : U.card = 2*K := by
    unfold U
    rw [card_image_of_injective _ (two_runs F hK hc hi hj),card_univ,
      Fintype.card_sum,Fintype.card_fin,two_mul]
  have hs : U ⊆ S := by
    intro y hy
    obtain ⟨k,_,rfl⟩ := mem_image.mp hy
    obtain ⟨ρ,hρ⟩ := on_run (σ := σ) (τ := τ) (A := A) k
    simp only [comp_apply,hρ,h']
  refine ⟨hcard ▸ (card_le_card hs).trans hS,?_⟩
  intro hr ρ
  have hmem := h' ρ
  rw [← eq_of_subset_of_card_le hs (by omega)] at hmem
  obtain ⟨k,_,hk⟩ := mem_image.mp hmem
  exact ⟨k,hk.symm⟩
variable {R T : Type} [CommRing R] [IsDomain R] [MulSemiringAction I R] [Fintype T]

noncomputable def diff (x : A → R) (a b : T → A) : R :=
  ∏ k : T, (x (a k) - x (b k))

include F in
lemma stable (x : A → R) (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    {a b : T → A} (hin : Injective (f ∘ a)) (hp : ∀ k, f (b k) = f (a k))
    (hn : ∀ k, b k ≠ a k) (hs : ∀ (ρ : I) k, ∃ l, f (ρ • a k) = f (a l)) (ρ : I) :
    ρ • diff x a b = diff x a b ∨ ρ • diff x a b = -diff x a b := by
  choose p h using hs ρ
  have hpi : Injective p := by
    intro j k hj
    apply hin
    apply backward F ρ
    rw [h,h,hj]
  let e := Equiv.ofBijective p ((Fintype.bijective_iff_injective_and_card _).mpr ⟨hpi,rfl⟩)
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  unfold diff
  rw [smul_prod',← prod_pow,← prod_pow]
  refine Fintype.prod_equiv e _ _ fun k => ?_
  rw [smul_sub,← he,← he]
  change _ = (x (a (p k)) - x (b (p k))) ^ 2
  have h1 := h k
  have h2 := (F.eqv ρ (hp k)).trans h1
  have hne := (MulAction.injective ρ).ne (hn k)
  by_cases ht : ρ • a k = a (p k)
  · rw [ht,F.pair h2 (hp _) (ht ▸ hne) (hn _)]
  have h3 := F.pair h1 (hp _) ht (hn _)
  have h4 : ρ • b k = a (p k) := by_contra fun hh =>
    hne ((F.pair h2 (hp _) hh (hn _)).trans h3.symm)
  rw [h3,h4]
  ring
end SunPairs
end

/- Turn -/
section
namespace SunPairs
open Finset MulAction Function
open scoped Classical
variable {A I B R : Type} [Group I] [MulAction I A] {K d : ℕ} {σ τ : I}
  [CommRing R] [IsDomain R] [MulSemiringAction I R]

omit [IsDomain R] in
lemma rotate {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (i j : A) (hK : 0 < K) :
    σ • (∏ k : Fin K, (x (σ^k.val • i) - x (σ^k.val • j))) =
      (∏ k : Fin (K-1), (x (σ^(k.val+1) • i) - x (σ^(k.val+1) • j))) *
        (x (σ^K • i) - x (σ^K • j)) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [smul_prod',Fin.prod_univ_castSucc]
  simp only [smul_sub,← he,← mul_smul,← pow_succ',Fin.val_castSucc,Fin.val_last]
  rfl

omit [IsDomain R] [MulSemiringAction I R] in
lemma start (x : A → R) (i j : A) (σ : I) (hK : 0 < K) :
    (∏ k : Fin K, (x (σ^k.val • i) - x (σ^k.val • j))) =
      (∏ k : Fin (K-1), (x (σ^(k.val+1) • i) - x (σ^(k.val+1) • j))) *
        (x i - x j) := by
  obtain ⟨K,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hK.ne'
  rw [Fin.prod_univ_succ,mul_comm]
  simp
variable {f : A → B} (F : Labels I f) {i : A}

include F
omit [IsDomain R] in
lemma change_sign {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (hK : 0 < K) (hc : ∀ i, f (σ^K • i) = f i)
    (hj : σ^K • τ • i = τ • i) :
    σ • diff x (steps (K := K) σ τ i) (steps σ τ (σ^K • i)) =
      -diff x (steps (K := K) σ τ i) (steps σ τ (σ^K • i)) := by
  have h1 := flip F (hc i)
  have h2 := same F hc (F.eqv τ (hc i)) hj
  unfold diff
  rw [Fintype.prod_sum_type,smul_mul']
  simp only [steps,Sum.elim_inl,Sum.elim_inr]
  rw [rotate he _ _ hK,rotate he _ _ hK,start _ _ _ _ hK,start _ _ _ _ hK,h1,h2,hj]
  ring

lemma witness {x : A → R} (he : ∀ (ρ : I) i, x (ρ • i) = ρ • x i)
    (hK : K = 2^d) (hc : ∀ i, f (σ^K • i) = f i)
    (hi : σ^K • i ≠ i) (hj : σ^K • τ • i = τ • i) (hb : Bound I f i (2*K)) :
    ∃ a b : Fin K ⊕ Fin K → A,
      (∀ k, ∃ ρ : I, a k = ρ • i) ∧ (∀ k, f (b k) = f (a k)) ∧ (∀ k, b k ≠ a k) ∧
      (∀ ρ : I, ρ • diff x a b = diff x a b ∨ ρ • diff x a b = -diff x a b) ∧
      σ • diff x a b = -diff x a b := by
  let a := steps (K := K) σ τ i
  let b := steps (K := K) σ τ (σ^K • i)
  have hr (k : Fin K ⊕ Fin K) := on_run (σ := σ) (τ := τ) (A := A) k
  have ha (k) : ∃ ρ : I, a k = ρ • i := by
    obtain ⟨ρ,hρ⟩ := hr k
    exact ⟨ρ,hρ i⟩
  have hp (k) : f (b k) = f (a k) := by
    obtain ⟨ρ,hρ⟩ := hr k
    unfold a b
    rw [hρ,hρ]
    exact F.eqv ρ (hc _)
  have hn (k) : b k ≠ a k := by
    obtain ⟨ρ,hρ⟩ := hr k
    unfold a b
    rw [hρ,hρ]
    exact (MulAction.injective _).ne hi
  refine ⟨a,b,ha,hp,hn,stable F x he (two_runs F hK hc hi hj) hp hn ?_,
    change_sign F he (by rw [hK];positivity) hc hj⟩
  intro ρ k
  obtain ⟨γ,hγ⟩ := ha k
  rw [hγ,← mul_smul]
  exact (fill F hK hc hi hj hb).2 le_rfl _
end SunPairs
end

/- Kernel -/
section
namespace SunPairs
open SunNewton SunTower NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]

def Kernel (Q : Ideal (𝓞 L)) (σ : Q.inertia Gal(L/ℚ)) :=
  ∀ y : 𝓞 L, Eigen Q y → ∀ k, Exact Q y (k*Q.ramificationIdx ℤ) → σ.val • y = y

def Half (Q : Ideal (𝓞 L)) (y : 𝓞 L) :=
  Eigen Q y ∧ ∃ d, Exact Q y d ∧ ¬Q.ramificationIdx ℤ ∣ d

lemma distinguish {A : Type} (S : Finset A) (z : A → 𝓞 L)
    (hv : ∀ i ∈ S, ∃ k, Exact Q (z i) (k*Q.ramificationIdx ℤ)) (hz : ∀ i ∈ S, Eigen Q (z i))
    {d : ℕ} {y : 𝓞 L} (he : Exact Q y d) (hd : ¬Q.ramificationIdx ℤ ∣ d)
    (hy : Eigen Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), σ.val • y ≠ y ∧ ∀ i ∈ S, σ.val • z i = z i := by
  induction S using Finset.induction_on generalizing d y with
  | empty =>
    by_contra! h
    apply hd (fixed_dvd 2 Q _ he)
    intro σ
    by_contra hh
    simpa using h σ hh
  | @insert i S hi ih =>
    have hz' := hz i (mem_insert_self i _)
    obtain ⟨k,ht⟩ := hv i (mem_insert_self i _)
    have hv0 (j) (hj : j ∈ S) := hv j (mem_insert_of_mem hj)
    have hz0 (j) (hj : j ∈ S) := hz j (mem_insert_of_mem hj)
    obtain ⟨σ,hσ,hσ'⟩ := ih hv0 hz0 he hd hy
    by_cases hs : σ.val • z i = z i
    · exact ⟨σ,hσ,by simpa only [forall_mem_insert] using And.intro hs hσ'⟩
    have hp : Eigen Q (y*z i) := by
      intro τ
      rw [smul_mul']
      rcases hy τ with h|h <;> rcases hz' τ with h'|h' <;> simp [h,h']
    obtain ⟨τ,hτ,hτ'⟩ := ih hv0 hz0 (he.mul ht (over_ne 2 Q))
      (fun h => hd (by simpa using Nat.dvd_sub h (dvd_mul_left (Q.ramificationIdx ℤ) k))) hp
    by_cases ht' : τ.val • z i = z i
    · refine ⟨τ,fun h => hτ (by rw [smul_mul',h,ht']),?_⟩
      simpa only [forall_mem_insert] using And.intro ht' hτ'
    have hty : τ.val • y = y := (hy τ).resolve_right (fun h =>
      hτ (by rw [smul_mul',h,(hz' τ).resolve_left ht',neg_mul_neg]))
    refine ⟨σ*τ,?_,?_⟩
    · rw [Subgroup.coe_mul,mul_smul,hty];exact hσ
    rw [forall_mem_insert]
    constructor
    · rw [Subgroup.coe_mul,mul_smul,(hz' τ).resolve_left ht',smul_neg,
        (hz' σ).resolve_left hs,neg_neg]
    intro j hj
    rw [Subgroup.coe_mul,mul_smul,hτ' j hj,hσ' j hj]

lemma select {y : 𝓞 L} (hy : Half Q y) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y := by
  obtain ⟨hy',d,he,hd⟩ := hy
  by_contra! h
  let I := Q.inertia Gal(L/ℚ)
  let S := univ.filter fun σ : I => σ.val • y ≠ y
  have ht (σ : I) (hs : σ ∈ S) :
      ∃ z : 𝓞 L, Eigen Q z ∧ (∃ k, Exact Q z (k*Q.ramificationIdx ℤ)) ∧ σ.val • z ≠ z := by
    have hk : ¬ Kernel Q σ := fun hh => (mem_filter.mp hs).2 (h σ hh)
    unfold Kernel at hk
    push Not at hk
    obtain ⟨z,hz,k,hk,hne⟩ := hk
    exact ⟨z,hz,⟨k,hk⟩,hne⟩
  choose! z hz hv hn using ht
  obtain ⟨σ,hs,hσ⟩ := distinguish S z hv hz he hd hy'
  have hm : σ ∈ S := mem_filter.mpr ⟨mem_univ _,hs⟩
  exact hn σ hm (hσ σ hm)

lemma select_two {y z : 𝓞 L} (hy : Half Q y) (hz : Half Q z) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y ∧ σ.val • z ≠ z := by
  obtain ⟨σ,hσ,hsy⟩ := select hy
  obtain ⟨τ,hτ,htz⟩ := select hz
  by_cases hs : σ.val • z = z
  · by_cases ht : τ.val • y = y
    · refine ⟨τ*σ,?_,?_,?_⟩
      · intro v hv k hk
        rw [Subgroup.coe_mul,mul_smul,hσ v hv k hk,hτ v hv k hk]
      · rw [Subgroup.coe_mul,mul_smul]
        exact fun h => hsy (MulAction.injective τ.val (h.trans ht.symm))
      rw [Subgroup.coe_mul,mul_smul,hs]
      exact htz
    exact ⟨τ,hτ,ht,htz⟩
  exact ⟨σ,hσ,hsy,hs⟩
end SunPairs
end

/- Cancel -/
section
namespace SunPairs
open SunNewton SunTower NumberField SunQuart Finset MulAction
open scoped Classical
variable {L A B : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    [MulAction Gal(L/ℚ) A] {K d : ℕ} {f : A → B} {x : A → 𝓞 L}

def Outside (Q : Ideal (𝓞 L)) (x : A → 𝓞 L) (f : A → B) (K : ℕ) (i : A) :=
  Bound (Q.inertia Gal(L/ℚ)) f i K ∨
    Bound (Q.inertia Gal(L/ℚ)) f i (2*K) ∧
    ∀ (ρ : Q.inertia Gal(L/ℚ)) j, f j = f (ρ • i) → j ≠ ρ • i →
      Exact Q (x (ρ • i) - x j) (Q.ramificationIdx ℤ)

omit [IsGalois ℚ L] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma Outside.move {i : A} (h : Outside Q x f K i) (τ : Q.inertia Gal(L/ℚ)) :
    Outside Q x f K (τ • i) := by
  rcases h with h|⟨h,h'⟩
  · exact Or.inl (h.move τ)
  exact Or.inr ⟨h.move τ,fun ρ j => by rw [← mul_smul];exact h' _ j⟩

set_option maxHeartbeats 900000 in
omit [IsGalois ℚ L] in
lemma cancel (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (F : Labels (Q.inertia Gal(L/ℚ)) f)
    (hK : K = 2^d) {σ : Q.inertia Gal(L/ℚ)} (hk : Kernel Q σ)
    (hc : ∀ i, f (σ^K • i) = f i)
    (τ : Q.inertia Gal(L/ℚ)) (i : A) (hi : Outside Q x f K i) :
    τ • σ^K • i = σ^K • τ • i := by
  have same_flip (γ : Q.inertia Gal(L/ℚ)) (j : A) (h : Outside Q x f K j)
      (h1 : σ^K • j ≠ j) (h2 : σ^K • γ • j = γ • j) : False := by
    rcases h with h|⟨h,h'⟩
    · have := (fill F hK hc h1 h2 h).1
      have hk' : 0 < K := by rw [hK];positivity
      omega
    obtain ⟨a,b,ha,hf,hn,hz,hs⟩ := witness F
      (fun (ρ : Q.inertia Gal(L/ℚ)) j => he ρ.val j) hK hc h1 h2 h
    let e := Q.ramificationIdx ℤ
    have ht (k) : Exact Q (x (a k)-x (b k)) e := by
      obtain ⟨ρ,hρ⟩ := ha k
      rw [hρ]
      exact h' ρ _ (hρ ▸ hf k) (hρ ▸ hn k)
    have hd := exact_prod (over_ne 2 Q) _ (fun _ => e) ht univ
    rw [sum_const,smul_eq_mul] at hd
    have hfixed := hk (diff x a b) hz _ hd
    have hh : diff x a b = -diff x a b := hfixed.symm.trans hs
    have hz : (2 : 𝓞 L) * diff x a b = 0 := by rw [two_mul,add_eq_zero_iff_eq_neg];exact hh
    exact hd.nz ((mul_eq_zero.mp hz).resolve_left (by norm_num))
  by_contra hn
  rcases either_way F hc hn with ⟨h1,h2⟩|⟨h1,h2⟩
  · exact same_flip τ i hi h1 h2
  exact same_flip τ⁻¹ (τ • i) (hi.move τ) h1 (by simpa using h2)
end SunPairs
end

/- Representative -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset Matrix MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {Q : Ideal (𝓞 L)}
    [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] {q e h w : ℕ}

set_option maxHeartbeats 800000 in
omit [IsGalois ℚ L] in
lemma representative (he : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (hq : Even q) (hw : q*w = e)
    (r : Fin q → 𝓞 L)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin q))
    (hπ : ∀ σ i, r (π σ i) = σ.val • r i)
    (hd : ∀ i, Exact Q (∏ j ∈ ({i}ᶜ : Finset (Fin q)), (r i - r j)) (h*e+w)) :
    ∃ y : 𝓞 L, Half Q y ∧ ∀ σ, σ.val • y ≠ y → sign (π σ) ≠ 1 := by
  let V := vandermonde r
  have transform (σ : Q.inertia Gal(L/ℚ)) :
      σ.val • V.det = ((sign (π σ) : ℤ) : 𝓞 L) * V.det := by
    let F := MulSemiringAction.toRingHom Gal(L/ℚ) (𝓞 L) σ.val
    have hmat : V.map F = V.submatrix (π σ) id := by
      ext i j
      simp only [V,Matrix.map_apply,vandermonde_apply,submatrix_apply,id_eq,hπ,map_pow]
      rfl
    change F V.det = _
    rw [RingHom.map_det,RingHom.mapMatrix_apply]
    rw [hmat,det_permute]
  refine ⟨V.det,⟨?_,?_⟩,?_⟩
  · intro σ
    rw [transform]
    rcases Int.units_eq_one_or (sign (π σ)) with hs|hs <;> simp [hs]
  case refine_3 =>
    intro σ hn hs
    apply hn
    rw [transform,hs]
    simp
  have h0 := over_ne 2 Q
  have hp := exact_prod h0 _ (fun _ => h*e+w) hd univ
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at hp
  have hu : (-1:𝓞 L) ∉ Q := fun h' => (Ideal.IsPrime.ne_top (I := Q) inferInstance)
    ((Ideal.eq_top_iff_one _).mpr (by simpa using Q.neg_mem h'))
  have hs := ((unit hu).pow h0 (q*(q-1)/2)).mul hp h0
  rw [← square,mul_zero,zero_add] at hs
  have hn : V.det ≠ 0 := fun h' => hs.nz (by change V.det^2 = _;simp [h'])
  have hx := exact_ord Q hn
  refine ⟨_,hx,?_⟩
  intro hdiv
  rw [he] at hdiv
  obtain ⟨b,hb⟩ := hdiv
  have heq := hs.unique (hx.pow h0 2)
  rw [mul_add,hw,hb] at heq
  obtain ⟨k,hk⟩ := hq
  have heq' : (q*h+1)*e = (2*b)*e := by
    rw [add_mul,one_mul,mul_assoc,heq]
    ring
  have ht := Nat.eq_of_mul_eq_mul_right hpos heq'
  rw [hk,add_mul] at ht
  omega
variable {A : Type} [Fintype A]
    [MulAction Gal(L/ℚ) A] {n : ℕ}

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
lemma layer_rep (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1) (hh : 0 < h)
    (heq : Q.ramificationIdx ℤ = e) (hpos : 0 < e) (hxi : ∀ i, x i ∉ Q)
    (f : Fin (2^h) → A) (hinj : Function.Injective f)
    (hf : ∀ i, i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^h))) (hπ : ∀ σ i, f (π σ i) = σ • f i) :
    ∃ y : 𝓞 L, Half Q y ∧ ∀ σ, σ.val • y ≠ y → sign (π σ) ≠ 1 := by
  let o : Fin (2^h) := ⟨0,by positivity⟩
  let w := ord Q (1-x (f o))
  have hw : 2^h*w = e := (hf _).mp ⟨o,rfl⟩
  have hw0 : 0 < w := Nat.pos_of_mul_pos_left (hw.symm ▸ hpos)
  have hqi : 0 < 2^h := by positivity
  have hiff (i : A) : i ∈ Set.range f ↔ ord Q (1-x i) = w := by
    rw [hf,← hw,mul_right_inj' hqi.ne']
  apply representative (h := h) heq hpos (even_iff_two_dvd.mpr (dvd_pow_self _ hh.ne'))
    hw (fun i => x (f i)) π (fun σ i => by rw [hπ];exact he σ.val _)
  intro i
  have hi : Exact Q (1-x (f i)) w := by
    rw [← (hiff _).mp ⟨i,rfl⟩]
    exact exact_ord Q (sub_ne_zero.mpr (hu _).symm)
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hh.ne'
  have hlt : 2^l*w < e := by
    rw [← hw,pow_succ,mul_right_comm]
    have : 0 < 2^l*w := by positivity
    omega
  obtain ⟨B,_,hB,ht,_,_,hval⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : l < l+1+1) heq (f i) hi (hxi _) hlt
  have heB : B = univ.image f := eq_of_subset_of_card_le (fun j hj => by
    obtain ⟨t,rfl⟩ := (hiff j).mpr (hval j hj)
    exact mem_image_of_mem _ (mem_univ t))
    (by rw [card_image_of_injective _ hinj,card_univ,Fintype.card_fin,hB])
  rw [heB] at ht
  have hp : (∏ j ∈ ({i}ᶜ : Finset _), (x (f i) - x (f j))) =
      ∏ j ∈ (univ.image f).erase (f i), (x (f i)-x j) := by
    refine prod_bij (fun j _ => f j) ?_ (fun _ _ _ _ h => hinj h) ?_ (fun _ _ => rfl)
    · intro j hj
      exact mem_erase.mpr ⟨hinj.ne (by simpa using hj),mem_image_of_mem _ (mem_univ _)⟩
    intro j hj
    obtain ⟨hj',hm⟩ := mem_erase.mp hj
    obtain ⟨k,_,rfl⟩ := mem_image.mp hm
    exact ⟨k,by simpa using (show k ≠ i from fun h => hj' (congrArg f h)),rfl⟩
  rwa [hp]
end SunPairs
end

/- Orders -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {R : Type} [Monoid R] {u d : ℕ}

lemma strong_lift (hu : u % 8 = 3 ∨ u % 8 = 5) (d : ℕ) :
    ∃ t : ℕ, u^(2^(d+1)) = 1+2^(d+3)*(2*t+1) := by
  induction d with
  | zero =>
    let m := u / 8
    rcases hu with h|h
    · have hm : u = 8*m+3 := by unfold m;omega
      exact ⟨4*m^2+3*m,by rw [hm]; ring⟩
    have hm : u = 8*m+5 := by unfold m;omega
    exact ⟨4*m^2+5*m+1,by rw [hm]; ring⟩
  | succ d ih =>
    obtain ⟨t,ht⟩ := ih
    refine ⟨t+2^(d+1)*(2*t+1)^2,?_⟩
    rw [pow_succ 2 (d+1),pow_mul,ht]
    ring

lemma half_period {x : R} (ho : orderOf x = 2^(d+3))
    (hu : u % 8 = 3 ∨ u % 8 = 5) : x^(u^(2^d)) ≠ x := by
  intro he
  have hd : 2^(d+3) ∣ u^(2^d)-1 := by
    have hp := pow_orderOf_eq_one x
    rw [ho] at hp
    have hn : 1 ≤ 2^(d+3) := Nat.succ_le_of_lt (by positivity)
    have h0 : 0 < u := by omega
    have h1 : 1 ≤ u^(2^d) := by exact Nat.succ_le_of_lt (by positivity)
    rw [← Nat.add_sub_of_le h1,pow_add,pow_one] at he
    have hl := congrArg (fun z => x^(2^(d+3)-1)*z) he
    rw [← mul_assoc,← pow_succ, Nat.sub_add_cancel hn,hp,one_mul] at hl
    rw [← ho]
    exact orderOf_dvd_of_pow_eq_one hl
  cases d with
  | zero => norm_num at hd; omega
  | succ d =>
    obtain ⟨k,hk⟩ := strong_lift hu d
    rw [hk,Nat.add_sub_cancel_left, pow_succ 2 (d+3),Nat.mul_dvd_mul_iff_left (by positivity)] at hd
    omega
variable {A : Type} [Fintype A] [DecidableEq A] {π : Perm A} {K : ℕ}

lemma uneven (hK : K = 2^d) (ha : Fintype.card A = 4*K)
    (hs : sign π ≠ 1) (hno : ∀ l, K = 2^(l+1) → ∀ i, (π^(2^l)) i ≠ i)
    (h2 : π^(2*K) = 1) : ∃ i j, (π^K) i ≠ i ∧ (π^K) j = j := by
  cases d with
  | zero =>
    rw [hK,pow_zero] at ha h2 ⊢
    rw [pow_one]
    have hm : ∃ i, π i ≠ i := by
      by_contra! h
      exact hs (by rw [show π = 1 by ext i;exact h i,map_one])
    obtain ⟨i,hi⟩ := hm
    have hj : ∃ j, π j = j := by
      by_contra! he
      have : IsEmpty (Function.fixedPoints π) := ⟨fun j => he j.val j.prop⟩
      apply hs
      rw [sign_of_pow_two_eq_one (show π^2 = 1 by simpa using h2),ha,
        Fintype.card_eq_zero]
      decide
    obtain ⟨j,hj⟩ := hj
    exact ⟨i,j,hi,hj⟩
  | succ d =>
    let D := 2^d
    have h : K = 2*D := hK.trans (pow_succ' _ _)
    obtain ⟨hne,hc⟩ := pattern (show D = 2^d by rfl) (by omega : Fintype.card A = 8*D)
      hs (hno d hK) (by rw [show 4*D = 2*K by omega];exact h2)
    rw [← h] at hne hc
    have hm : ∃ i, (π^K) i ≠ i := by
      by_contra! he
      exact hne (by ext i;exact he i)
    obtain ⟨i,hi⟩ := hm
    have hj : ∃ j, (π^K) j = j := by
      by_contra! he
      have hfull : (π^K).support = univ := eq_univ_of_forall fun i => mem_support.mpr (he i)
      rw [hfull,card_univ] at hc
      have : 0 < D := by unfold D;positivity
      omega
    obtain ⟨j,hj⟩ := hj
    exact ⟨i,j,hi,hj⟩
end SunPairs
end

/- Eighth -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {ζ t y : 𝓞 L} {d : ℕ}

omit [NumberField L] in
lemma minus_one (hz : IsPrimitiveRoot ζ (2^(d+1))) : ζ^(2^d) = -1 := by
  have hs : (ζ^(2^d))^2 = 1^2 := by rw [← pow_mul,← pow_succ,hz.pow_eq_one,one_pow]
  refine (sq_eq_sq_iff_eq_or_eq_neg.mp hs).resolve_left fun h => ?_
  have hdiv := orderOf_dvd_of_pow_eq_one h
  rw [IsPrimitiveRoot.iff_orderOf.mp hz,Nat.pow_dvd_pow_iff_le_right (by decide : 1 < 2)] at hdiv
  omega

lemma action (hz : IsPrimitiveRoot ζ (2^(d+1))) (ρ : Gal(L/ℚ)) :
    ∃ u : ℕ, Odd u ∧ ρ • ζ = ζ^u := by
  have h1 : (ρ • ζ)^(2^(d+1)) = 1 := by rw [← smul_pow',hz.pow_eq_one,smul_one]
  obtain ⟨u,_,hu⟩ := hz.eq_pow_of_pow_eq_one h1
  refine ⟨u,?_,hu.symm⟩
  rcases Nat.even_or_odd u with h|h
  · obtain ⟨k,hk⟩ := h
    have he : (ρ • ζ)^(2^d) = 1 := by
      rw [← hu,hk,← pow_mul,show (k+k)*2^d = 2^(d+1)*k by ring,pow_mul,hz.pow_eq_one,one_pow]
    rw [← smul_pow',minus_one hz,smul_neg,smul_one] at he
    norm_num at he
  exact h

lemma beta_half (ht : t^4 = -1) (hpos : 0 < Q.ramificationIdx ℤ) :
    Half Q (t-t^3) := by
  let b := t-t^3
  have h2 : b^2 = 2 := by
    unfold b
    linear_combination (t^2-2)*ht
  constructor
  · intro ρ
    apply sq_eq_sq_iff_eq_or_eq_neg.mp
    change (ρ.val • b)^2 = b^2
    rw [← smul_pow',h2,show (2:𝓞 L) = 1+1 by norm_num,smul_add,smul_one]
  have hb : b ≠ 0 := by intro h;rw [h] at h2;norm_num at h2
  have ho := exact_ord Q hb
  refine ⟨_,ho,?_⟩
  have hx := ho.pow (over_ne 2 Q) 2
  rw [h2] at hx
  have he := hx.unique (two rfl)
  intro hd
  have := Nat.le_of_dvd (by omega : 0 < ord Q b) hd
  omega

lemma detect (ht : t^4 = -1) (ρ : Gal(L/ℚ)) {u : ℕ}
    (hu : Odd u) (hm : ρ • t = t^u) (hn : ρ • (t-t^3) ≠ t-t^3) :
    u % 8 = 3 ∨ u % 8 = 5 := by
  have he : t^8 = 1 := by rw [show 8 = 4*2 by decide,pow_mul,ht];norm_num
  have he' : t^u = t^(u%8) := by
    conv_lhs => rw [← Nat.mod_add_div u 8,pow_add,pow_mul,he,one_pow,mul_one]
  by_contra hh
  apply hn
  rw [smul_sub,smul_pow',hm,he']
  obtain ⟨k,hk⟩ := hu
  rcases (by omega : u%8 = 1 ∨ u%8 = 7) with h|h
  · rw [h,pow_one]
  rw [h,← pow_mul,show 7*3=8*2+5 by decide,pow_add t (8*2),pow_mul,he,one_pow,one_mul]
  rw [show 7=4+3 by decide,pow_add,show 5=4+1 by decide,pow_add,ht]
  ring
end SunPairs
end

/- Choose -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField SunQuart Finset MulAction
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {ζ t y : 𝓞 L} {d : ℕ}

omit [NumberField L] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma root_unit (hz : IsPrimitiveRoot ζ (2^(d+1))) : ζ ∉ Q := by
  intro h
  have hp := Q.pow_mem_of_mem h (2^(d+1)) (by positivity)
  rw [hz.pow_eq_one] at hp
  exact (Ideal.IsPrime.ne_top (I := Q) inferInstance) ((Ideal.eq_top_iff_one _).mpr hp)

omit [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma fourth (hz : IsPrimitiveRoot ζ (2^3))
    (σ : Q.inertia Gal(L/ℚ)) (hk : Kernel Q σ) : σ.val • ζ^2 = ζ^2 := by
  have ht : (ζ^2)^2 = -1 := by rw [← pow_mul]; exact minus_one hz
  apply hk _ _ 0
  · rw [zero_mul]
    exact unit (fun hh => root_unit hz (Ideal.IsPrime.mem_of_pow_mem
      (I := Q) inferInstance 2 hh))
  intro ρ
  apply sq_eq_sq_iff_eq_or_eq_neg.mp
  rw [← smul_pow',ht,smul_neg,smul_one]

lemma iterate {ρ : Gal(L/ℚ)} {u : ℕ} (hu : ρ • t = t^u) (k : ℕ) :
    ρ^k • t = t^(u^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ,mul_smul,hu,smul_pow',ih,← pow_mul,pow_succ]
variable [IsGalois ℚ L]

lemma choose (hpos : 0 < Q.ramificationIdx ℤ) (hy : Half Q y)
    (hz : IsPrimitiveRoot ζ (2^(d+3))) :
    ∃ σ : Q.inertia Gal(L/ℚ), Kernel Q σ ∧ σ.val • y ≠ y ∧
      (σ^(2^d)).val • ζ^2 = ζ^2 ∧
      (∀ l : ℕ, d = l+1 → ∃ u : ℕ, σ.val • ζ^2 = (ζ^2)^u ∧
         (u % 8 = 3 ∨ u % 8 = 5)) := by
  cases d with
  | zero =>
    obtain ⟨σ,hk,hm⟩ := select hy
    refine ⟨σ,hk,hm,?_,fun l h => by omega⟩
    rw [pow_zero,pow_one]
    exact fourth hz σ hk
  | succ d =>
    let t := ζ^(2^(d+1))
    have ht : t^4 = -1 := by
      unfold t
      rw [← pow_mul,show 2^(d+1)*4 = 2^(d+1+2) by ring]
      exact minus_one hz
    obtain ⟨σ,hk,hm,ht'⟩ := select_two hy (beta_half ht hpos)
    obtain ⟨u,hu,hσ⟩ := action hz σ.val
    have hv (k : ℕ) : σ.val • ζ^k = (ζ^k)^u := by
      rw [smul_pow',hσ,← pow_mul,mul_comm,pow_mul]
    refine ⟨σ,hk,hm,?_,fun _ _ => ⟨u,hv _,detect ht σ.val hu (hv _) ht'⟩⟩
    rw [Subgroup.coe_pow,iterate (hv 2)]
    apply close_power hu
    rw [← pow_mul,← pow_succ']
    exact hz.pow_eq_one
end SunPairs
end

/- Confine -/
section
namespace SunPairs
open SunNewton SunTower NumberField Equiv Equiv.Perm Finset MulAction
open scoped Classical
variable {L A B : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
    [MulAction Gal(L/ℚ) A] [Fintype A] {d : ℕ} {f : A → B} {x : A → 𝓞 L}

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
theorem confine (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (F : Labels (Q.inertia Gal(L/ℚ)) f)
    (v : Fin (2^(d+2)) → A) (hv : Function.Injective v)
    (π : Q.inertia Gal(L/ℚ) →* Perm (Fin (2^(d+2))))
    (hπ : ∀ σ i, v (π σ i) = σ • v i)
    (htr : ∀ i j, ∃ σ : Q.inertia Gal(L/ℚ), σ • v i = v j)
    (hout : ∀ i, i ∉ Set.range v → Outside Q x f (2^d) i)
    {σ : Q.inertia Gal(L/ℚ)} (hk : Kernel Q σ)
    (hc : ∀ i, f (σ^(2^d) • i) = f i) (hs : sign (π σ) ≠ 1)
    (hno : ∀ l, d = l+1 → ∀ i, (π σ ^ (2^l)) i ≠ i) :
    ∃ ρ : Q.inertia Gal(L/ℚ), (∃ j : A, ρ • j ≠ j) ∧
      (univ.filter fun j : A => ρ • j ≠ j).card ≤ 2^(d+2) := by
  let K := 2^d
  have htwo : π σ ^ (2*K) = 1 := by
    ext i : 1
    apply hv
    rw [← map_pow,hπ,one_apply,two_mul,pow_add,mul_smul]
    exact flip F (hc _)
  have hcard : Fintype.card (Fin (2^(d+2))) = 4*K := by rw [Fintype.card_fin]; unfold K;ring
  obtain ⟨i,j,hi,hj⟩ := uneven (show K = 2^d from rfl) hcard hs
    (fun l h => hno l ((Nat.pow_right_injective (by decide : 2 ≤ (2:ℕ))) h)) htwo
  obtain ⟨τ,hτ⟩ := htr i j
  let ρ := (τ*σ^K)⁻¹ * (σ^K*τ)
  have heq (a : A) : ρ • a = a ↔ τ • σ^K • a = σ^K • τ • a := by
    unfold ρ
    rw [mul_smul,inv_smul_eq_iff,mul_smul,mul_smul,eq_comm]
  refine ⟨ρ,⟨v i,?_⟩,?_⟩
  · intro hm
    have ht := (heq _).mp hm
    rw [hτ,← hπ (σ^K),← hπ (σ^K),map_pow,hj,← hτ] at ht
    exact hi (hv (MulAction.injective τ ht))
  have hsub : (univ.filter fun j : A => ρ • j ≠ j) ⊆ univ.image v := by
    intro j hj
    have hm := (mem_filter.mp hj).2
    by_contra hh
    apply hm
    apply (heq _).mpr
    apply cancel he F rfl hk hc τ j
    apply hout
    rintro ⟨k,rfl⟩
    exact hh (mem_image_of_mem _ (mem_univ _))
  exact (card_le_card hsub).trans (card_image_le.trans (by rw [card_univ,Fintype.card_fin]))
end SunPairs
end

/- Coordinates -/
section
namespace SunPairs
open SunNewton SunTower SunSpiral NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)}
  [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  {m n h w e : ℕ} {x y : 𝓞 L}

noncomputable def tag (Q : Ideal (𝓞 L)) (e m : ℕ) (x : A → 𝓞 L) (i : A) :=
  (Ideal.Quotient.mk Q (x i),Ideal.Quotient.mk (Q^(e+1)) ((x i ^ m)^2))

lemma odd_power (hm : ¬2 ∣ m) (hx : x ∉ Q) (hy : x-y ∈ Q)
    (h : Exact Q (x-y) w) : Exact Q (x^m-y^m) w := by
  have hp := (unit (SunLayer.slope hm hx hy)).mul h (over_ne 2 Q)
  rwa [zero_add,geom_sum₂_mul] at hp

lemma apart (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m) (hx : x ∉ Q) (hy : y ∉ Q)
    (h : x-y ∈ Q) (hxy : Exact Q (x-y) w) (hw : 2*w ≤ e)
    (hs : (x^m)^2 - (y^m)^2 ∈ Q^(e+1)) : False := by
  have hw' : 0 < w := hxy.pos.mpr h
  have ht := odd_power hm hx h hxy
  have hz := (two he).mul (unit (show y^m ∉ Q from
    fun hh => hy (Ideal.IsPrime.mem_of_pow_mem (I := Q) inferInstance m hh))) (over_ne 2 Q)
  have hh := ht.add_hi (hz.lower (by omega))
  rw [show x^m-y^m+2*y^m = x^m+y^m by ring] at hh
  have hsq := hh.mul ht (over_ne 2 Q)
  rw [← sq_sub_sq] at hsq
  exact hsq.2 (Ideal.pow_le_pow_right (by omega : w+w+1 ≤ e+1) hs)
variable [Fintype A]

lemma unique_mate (he : Q.ramificationIdx ℤ = e) (hm : ¬2 ∣ m)
    (hc : Fintype.card A = n) (x : A → 𝓞 L) (hx : Function.Injective x)
    (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (ha : ((n+2)*(n+2-1)).factorization 2 = h+1)
    (hxi : ∀ i, x i ∉ Q) (i : A) (hi : Exact Q (1-x i) w)
    (hl : w < e) :
    ∃ j, Exact Q (x i-x j) (e+w) ∧
      ∀ k, tag Q e m x k = tag Q e m x i → k ≠ i → k = j := by
  obtain ⟨B,hB,hc',ht,_,hout,_⟩ := SunQuart.ball hc x hx hu hr ha
    (by omega : 0 < h+1) he i hi (hxi i) (by simpa using hl)
  obtain ⟨j,hj⟩ := card_eq_one.mp (show (B.erase i).card = 1 by rw [card_erase_of_mem hB,hc']; decide)
  rw [hj,prod_singleton] at ht
  refine ⟨j,by simpa using ht,?_⟩
  intro k hk hki
  have hmem : k ∈ B := by
    by_contra hh
    have h1 := hout k hh
    norm_num at h1
    have hz := Prod.mk.inj (show _ = _ from (show tag Q e m x i = tag Q e m x k from hk.symm))
    exact apart he hm (hxi i) (hxi k) (Ideal.Quotient.eq.mp hz.1)
      (exact_ord Q (sub_ne_zero.mpr (hx.ne hki.symm))) h1 (Ideal.Quotient.eq.mp hz.2)
  have hmem' := mem_erase.mpr ⟨hki,hmem⟩
  rwa [hj,mem_singleton] at hmem'
end SunPairs
end

/- Weak -/
section
namespace SunPairs
open SunSpiral  SunNewton SunTower NumberField
open scoped Classical
variable {L : Type} [Field L] [NumberField L] {Q : Ideal (𝓞 L)} [hQ : Q.IsMaximal]
  [Q.LiesOver (Ideal.span {(2:ℤ)})] {e w h : ℕ} {x y z : 𝓞 L}

lemma split_weak (he : Q.ramificationIdx ℤ = e) (hy : y ∉ Q)
    (ht : x^2-y^2 ∈ Q^(e+w)) :
    x-y ∈ Q^(w) ∨ x+y ∈ Q^(w) := by
  by_contra! ht'
  obtain ⟨h1,h2⟩ := ht'
  have hx := exact_ord Q (show x-y ≠ 0 by intro hz;rw [hz] at h1;simp at h1)
  have hz := exact_ord Q (show x+y ≠ 0 by intro hz;rw [hz] at h2;simp at h2)
  have h0 := over_ne 2 Q
  have hs := hx.mul hz h0
  rw [mul_comm,← sq_sub_sq] at hs
  have hm : e+w ≤ ord Q (x-y)+ord Q (x+y) := by
    by_contra! h
    exact hs.2 (Ideal.pow_le_pow_right h ht)
  have hi : ord Q (x-y) < w := lt_of_not_ge fun h => h1 (hx.lower h)
  have hj : ord Q (x+y) < w := lt_of_not_ge fun h => h2 (hz.lower h)
  have hu := (Q^(e+1)).sub_mem (hz.lower (by omega)) (hx.lower (by omega))
  rw [show x+y-(x-y)=2*y by ring] at hu
  exact ((two he).mul (unit hy) h0).2 hu

lemma weak_digits (he : Q.ramificationIdx ℤ = e) (hpos : 0 < h)
    (hx : x ∉ Q) (hx' : x^(2^h)+1 ∈ Q^(h*e))
    (hy' : y^(2^(h+1))-1 ∈ Q^((h+1)*e)) :
    ∃ k : ℕ, y^2-(x^k)^2 ∈ Q^e := by
  have aux (j : ℕ) (hj : j ≤ h) (hj0 : 0 < j) :
      ∃ k : ℕ, y^(2^j)-(x^k)^(2^j) ∈ Q^(j*e) := by
    induction hj using Nat.decreasingInduction with
    | self =>
      rw [pow_succ 2 h,pow_mul y,add_mul,one_mul,add_comm (h*e)] at hy'
      rcases split_weak he (show (1:𝓞 L) ∉ Q from
        fun hs => hQ.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr hs))
        (by simpa using hy' : (y^(2^h))^2 - 1^2 ∈ _) with g|g
      · exact ⟨0,by simpa using g⟩
      refine ⟨1,?_⟩
      rw [pow_one]
      convert (Q^(h*e)).sub_mem g hx' using 1
      ring
    | of_succ j hj ih =>
      obtain ⟨k,hk⟩ := ih (by omega)
      rw [pow_succ 2 j,pow_mul y,pow_mul (x^k),add_mul,one_mul,add_comm (j*e)] at hk
      have hk0 : (x^k)^(2^j) ∉ Q := fun hs =>
        hx (hQ.isPrime.mem_of_pow_mem _ (hQ.isPrime.mem_of_pow_mem _ hs))
      rcases split_weak he hk0 hk with g|g
      · exact ⟨k,g⟩
      refine ⟨k+2^(h-j),?_⟩
      rw [pow_add x,mul_pow,← pow_mul x (2^(h-j)),← pow_add 2,Nat.sub_add_cancel (by omega : j ≤ h)]
      have hu : x^(2^h)+1 ∈ Q^(j*e) :=
        Ideal.pow_le_pow_right (Nat.mul_le_mul_right e (by omega)) hx'
      convert (Q^(j*e)).sub_mem g (Ideal.mul_mem_left _ ((x^k)^(2^j)) hu) using 1
      ring
  simpa using aux 1 hpos (by decide)
end SunPairs
end

/- Formula -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma accuracy (hn : n+2 = 2^(d+3)*m) (he : Q.ramificationIdx ℤ = e)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L)) (i : A) :
    x i ∉ Q ∧ (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e) ∧
      (1-x i ∈ Q → (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e+1)) := by
  have H : (x i^m)^(2^(d+3))-1 = (2:𝓞 L)^(d+3)*(m:𝓞 L)*(x i-1) := by
    have hcast : (((n+2:ℕ):𝓞 L)) = (2:𝓞 L)^(d+3)*m := by exact_mod_cast hn
    rw [← pow_mul,mul_comm m,← hn,hr,← hcast]
    push_cast
    ring
  have hp := (two he).pow (over_ne 2 Q) (d+3)
  have ht := Ideal.mul_mem_right (m : 𝓞 L) _ hp.1
  have hq : (x i^m)^(2^(d+3))-1 ∈ Q^((d+3)*e) := by
    rw [H]
    exact Ideal.mul_mem_right _ _ ht
  refine ⟨?_,hq,?_⟩
  · intro hi
    have h0 : 0 < m := by by_contra! h;rw [show m = 0 by omega,mul_zero] at hn;omega
    have hpos : 0 < e := (two he).pos.mpr (by
      simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
    have h1 := Q.sub_mem (Q.pow_mem_of_mem (Q.pow_mem_of_mem hi _ h0) (2^(d+3)) (by positivity))
      (Ideal.pow_le_self (by positivity : (d+3)*e ≠ 0) hq)
    rw [sub_sub_cancel] at h1
    exact (Ideal.IsPrime.ne_top (I := Q) inferInstance) ((Ideal.eq_top_iff_one _).mpr h1)
  intro hi
  rw [H,pow_succ Q]
  exact Ideal.mul_mem_mul ht (by simpa using Q.neg_mem hi)

omit [IsGalois ℚ L] [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})] in
lemma eqv (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (ρ : Q.inertia Gal(L/ℚ)) {i j : A} (h : tag Q e m x i = tag Q e m x j) :
    tag Q e m x (ρ • i) = tag Q e m x (ρ • j) := by
  obtain ⟨h1,h2⟩ := Prod.mk.inj h
  have ht := SunLift.preserves ρ _ (Ideal.Quotient.eq.mp h2)
  rw [smul_sub,smul_pow',smul_pow',smul_pow',smul_pow',← he,← he] at ht
  have hf (i : A) : Ideal.Quotient.mk Q (x (ρ • i)) = Ideal.Quotient.mk Q (x i) := by
    rw [show ρ • i = ρ.val • i from rfl,he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  exact Prod.ext ((hf i).trans (h1.trans (hf j).symm)) (Ideal.Quotient.eq.mpr ht)

omit [IsGalois ℚ L] in
lemma formula (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (i : A) :
    ∃ (c : 𝓞 L ⧸ Q^(e+1)) (k : ℕ), ∀ ρ : Q.inertia Gal(L/ℚ),
      tag Q e m x (ρ • i) = (Ideal.Quotient.mk Q (x i),
        c + Ideal.Quotient.mk (Q^(e+1)) ((ρ.val • ζ^2)^k)) := by
  have hp := (accuracy hn hq hr i).2.1
  obtain ⟨k,hk⟩ := weak_digits hq (by omega : 0 < d+2) (root_unit hz)
    (by rw [minus_one hz,neg_add_cancel]; exact Ideal.zero_mem _) hp
  rw [← pow_mul ζ,mul_comm k,pow_mul ζ] at hk
  let F := Ideal.Quotient.mk (Q^(e+1))
  refine ⟨F ((x i^m)^2-(ζ^2)^k),k,?_⟩
  intro ρ
  have h := SunQuart.deeper hq hk ρ
  rw [smul_sub,smul_pow',smul_pow',smul_pow',← he] at h
  have h' := Ideal.Quotient.eq.mpr h
  rw [map_sub] at h'
  apply Prod.ext
  · change Ideal.Quotient.mk Q (x (ρ.val • i)) = _
    rw [he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  exact sub_eq_iff_eq_add.mp h'
end SunPairs
end

/- Ranges -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {A : Type}

lemma bounded {B R I : Type} [Group I] [MulAction I A] [Monoid R] {i : A}
    {f : A → B} (g : R → B) {w : R} {K : ℕ} (hk : 0 < K) (hw : w^(2*K) = 1)
    (h : ∀ ρ : I, ∃ u : ℕ, Odd u ∧ f (ρ • i) = g (w^u)) : Bound I f i K := by
  refine ⟨(range K).image (fun k => g (w^(2*k+1))),card_image_le.trans (card_range K).le,?_⟩
  intro ρ
  obtain ⟨u,⟨k,rfl⟩,hu⟩ := h ρ
  refine mem_image.mpr ⟨k%K,mem_range.mpr (Nat.mod_lt k hk),?_⟩
  rw [hu]
  conv_rhs =>
    rw [← Nat.mod_add_div k K,mul_add,← mul_assoc,add_right_comm,pow_add,pow_mul w (2*K),
      hw,one_pow,mul_one]
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] in
lemma rules (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (i : A) :
    (∀ ρ τ : Q.inertia Gal(L/ℚ), tag Q e m x (ρ • τ • i) = tag Q e m x (τ • ρ • i)) ∧
    (∀ ρ : Q.inertia Gal(L/ℚ), ρ.val • ζ^2 = ζ^2 → tag Q e m x (ρ • i) = tag Q e m x i) ∧
    Bound (Q.inertia Gal(L/ℚ)) (tag Q e m x) i (2*2^d) := by
  obtain ⟨c,k,hk⟩ := formula hz hr he hn hq i
  constructor
  · intro ρ τ
    obtain ⟨u,_,hu⟩ := action hz ρ.val
    obtain ⟨v,_,hv⟩ := action hz τ.val
    rw [← mul_smul,← mul_smul,hk,hk,Subgroup.coe_mul,Subgroup.coe_mul,mul_smul,mul_smul]
    simp only [smul_pow',hu,hv,← pow_mul]
    rw [mul_left_comm u v]
  constructor
  · intro ρ hρ
    have h := hk 1
    rw [one_smul,Subgroup.coe_one,one_smul] at h
    rw [hk,hρ,h]
  let F := Ideal.Quotient.mk (Q^(e+1))
  have hZ : F (ζ^2)^(2*(2*2^d)) = 1 := by
    rw [← map_pow,← pow_mul,show 2*(2*(2*2^d))=2^(d+3) by ring,hz.pow_eq_one,map_one]
  apply bounded (fun t => (Ideal.Quotient.mk Q (x i), c+t^k)) (by positivity) hZ
  intro ρ
  obtain ⟨u,hu,hρ⟩ := action hz ρ.val
  refine ⟨u,hu,?_⟩
  rw [hk,smul_pow',hρ,← pow_mul ζ u,mul_comm u,pow_mul ζ 2]
  simp only [F,map_pow]

omit [IsGalois ℚ L] in
lemma central (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e)
    {i : A} (hi : 1-x i ∈ Q) {ρ : Q.inertia Gal(L/ℚ)} {u : ℕ} (hu : ρ.val • ζ^2 = (ζ^2)^u) :
    tag Q e m x (ρ • i) = ((tag Q e m x i).1,(tag Q e m x i).2^u) := by
  obtain ⟨k,hk⟩ := digits hq (by omega : 0 < d+2) (root_unit hz)
    (by rw [minus_one hz,neg_add_cancel]; exact Ideal.zero_mem _) ((accuracy hn hq hr i).2.2 hi)
  rw [← pow_mul ζ,mul_comm k,pow_mul ζ] at hk
  have ht := SunLift.preserves ρ _ hk
  rw [smul_sub,smul_pow',smul_pow',smul_pow',hu,← he,← pow_mul (ζ^2),mul_comm u,pow_mul (ζ^2)] at ht
  unfold tag
  apply Prod.ext
  · change Ideal.Quotient.mk Q (x (ρ.val • i)) = _
    rw [he]
    exact Ideal.Quotient.eq.mpr (ρ.prop _)
  change Ideal.Quotient.mk (Q^(e+1)) ((x (ρ.val • i)^m)^2) = Ideal.Quotient.mk (Q^(e+1)) ((x i^m)^2)^u
  rw [Ideal.Quotient.eq.mpr ht,map_pow _ _ u,← Ideal.Quotient.eq.mpr hk]
end SunPairs
end

/- Strata -/
section
namespace SunPairs
open SunSpiral SunNewton SunTower NumberField Finset MulAction
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L]
  {Q : Ideal (𝓞 L)} [Q.IsMaximal] [Q.LiesOver (Ideal.span {(2:ℤ)})]
  [MulAction Gal(L/ℚ) A] {m n e d : ℕ} {ζ : 𝓞 L}
  {x : A → 𝓞 L}

omit [IsGalois ℚ L] [MulAction Gal(L/ℚ) A] in
lemma levels (hm : ¬2 ∣ m) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (ha : ((n+2)*(n+2-1)).factorization 2 = d+3) (i : A) :
    ord Q (1-x i) < e ∧
    (2^(d+2)*ord Q (1-x i) = e → 1-x i ∈ Q ∧ orderOf (tag Q e m x i).2 = 2^(d+2)) ∧
    (2^(d+2)*ord Q (1-x i) ≠ e → 1-x i ∈ Q → (tag Q e m x i).2^(2*2^d) = 1) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hi := exact_ord Q (sub_ne_zero.mpr (hu i).symm)
  by_cases hx : 1-x i ∈ Q
  · have hw := hi.pos.mpr hx
    obtain ⟨r,hr',hr''⟩ := SunBinary.root_order (by omega) hpos le_rfl ha hq (hr i) hi hw
    have hz : r ≠ 0 := by
      rintro rfl
      simp [width] at hr''
      omega
    simp only [width,if_neg hz,show 2-1=1 by decide,mul_one] at hr''
    have hb : e ≤ 2^(d+2)*ord Q (1-x i) :=
      hr'' ▸ Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))
    have hpow : Exact Q (1-x i^m) (ord Q (1-x i)) := by
      have h := odd_power hm (accuracy hn hq hr i).1 (by simpa using Q.neg_mem hx) (SunTower.flip hi)
      rw [one_pow] at h
      rw [← neg_sub]
      simp only [Exact,neg_mem_iff]
      exact h
    refine ⟨hr'' ▸ lt_mul_of_one_lt_left hw (one_lt_pow₀ (by decide) hz),?_,?_⟩
    · intro h
      exact ⟨hx,(top hq (by omega : 0 < d+2) h hw hpow ((accuracy hn hq hr i).2.2 hx)).2⟩
    intro h _
    change Ideal.Quotient.mk (Q^(e+1)) ((x i^m)^2) ^ (2*2^d) = 1
    rw [← map_pow,← pow_mul,show 2*(2*2^d)=2^(d+2) by ring,
      ← map_one (Ideal.Quotient.mk (Q^(e+1)))]
    exact Ideal.Quotient.eq.mpr (lower hq (lt_of_le_of_ne hb (Ne.symm h)) hpow)
  have h0 := hi.unique (unit hx)
  rw [h0,mul_zero]
  exact ⟨hpos,fun h => (hpos.ne h).elim,fun _ h => (hx h).elim⟩
variable [Fintype A]

set_option maxHeartbeats 1000000 in
omit [IsGalois ℚ L] in
lemma partition (hz : IsPrimitiveRoot ζ (2^(d+3)))
    (hm : ¬2 ∣ m) (hc : Fintype.card A = n)
    (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (he : ∀ (ρ : Gal(L/ℚ)) i, x (ρ • i) = ρ • x i)
    (hn : n+2 = 2^(d+3)*m) (hq : Q.ramificationIdx ℤ = e) (hpos : 0 < e)
    (ha : ((n+2)*(n+2-1)).factorization 2 = d+3) :
    Labels (Q.inertia Gal(L/ℚ)) (tag Q e m x) ∧
    ∀ i, 2^(d+2)*ord Q (1-x i) ≠ e → Outside Q x (tag Q e m x) (2^d) i := by
  have hxi (i) := (accuracy hn hq hr i).1
  have hm' (i) := unique_mate hq hm hc x hx hu hr ha hxi i
    (exact_ord Q (sub_ne_zero.mpr (hu i).symm)) (levels hm hu hr hn hq hpos ha i).1
  constructor
  · refine ⟨fun ρ _ _ h => eqv he ρ h,fun ρ τ i => (rules hz hr he hn hq i).1 ρ τ,?_⟩
    intro i j k hj hk hj' hk'
    obtain ⟨t,_,ht⟩ := hm' i
    exact (ht j hj hj').trans (ht k hk hk').symm
  intro i hi
  by_cases h : 1-x i ∈ Q
  · left
    apply bounded (fun y => ((tag Q e m x i).1,y)) (by positivity)
      ((levels hm hu hr hn hq hpos ha i).2.2 hi h)
    intro ρ
    obtain ⟨u,hu,hρ⟩ := action hz ρ.val
    refine ⟨u,hu,central hz hr he hn hq h ?_⟩
    rw [smul_pow',hρ,← pow_mul,mul_comm u,pow_mul]
  right
  refine ⟨(rules hz hr he hn hq i).2.2,?_⟩
  intro ρ j hj hj'
  have hne : 1-x (ρ • i) ∉ Q := by
    intro h'
    apply h
    have hh : x (ρ • i)-x i ∈ Q := by
      rw [show ρ • i = ρ.val • i from rfl,he]
      exact ρ.prop _
    simpa using Q.add_mem h' hh
  obtain ⟨k,hk,hunique⟩ := hm' (ρ • i)
  have h0 := (exact_ord Q (sub_ne_zero.mpr (hu (ρ • i)).symm)).unique (unit hne)
  rw [h0,add_zero] at hk
  rw [hunique j hj hj',hq]
  exact hk
end SunPairs
end

/- Local -/
section
namespace SunPairs
open SunSpiral Equiv Equiv.Perm Finset MulAction SunNewton SunTower NumberField
open scoped Classical
variable {L A : Type} [Field L] [NumberField L] [IsGalois ℚ L] [Fintype A]
    [MulAction Gal(L/ℚ) A] {n d m : ℕ} {ζ : 𝓞 L}

set_option maxHeartbeats 1800000 in
theorem small (hn : n+2 = 2^(d+3)*m) (hm : ¬2 ∣ m)
    (hz : IsPrimitiveRoot ζ (2^(d+3))) (hc : Fintype.card A = n)
    (x : A → 𝓞 L) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(L/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*x i - ((n+1 : ℕ) : 𝓞 L))
    (Q : Ideal (𝓞 L)) [Q.IsMaximal] [Q.LiesOver (Ideal.span {((2:ℕ):ℤ)})] :
    ∃ σ : Q.inertia Gal(L/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+2) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by
    simpa using (inferInstance : Q.LiesOver (Ideal.span {((2 : ℕ) : ℤ)}))
  let h := d+2
  have hh : 0 < h := by unfold h;omega
  let e := Q.ramificationIdx ℤ
  let I := Q.inertia Gal(L/ℚ)
  have hpos : 0 < e := (two rfl).pos.mpr (by
    simpa using (under_nat (p := 2) Q).mpr (dvd_refl _))
  have ha : ((n+2)*(n+2-1)).factorization 2 = h+1 := by
    have h2 : 2 ∣ n+2 := by rw [hn];exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
    rw [Nat.factorization_mul (by omega) (by omega),Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ n+2-1),add_zero,hn,
      Nat.factorization_mul (by positivity) (by intro h;exact hm (h ▸ dvd_zero 2)),
      Finsupp.add_apply,Nat.factorization_eq_zero_of_not_dvd hm,add_zero,
      Nat.prime_two.factorization_pow,Finsupp.single_eq_same]
  obtain ⟨b,hb,hb'⟩ := SunBinary.level_orbit (p := 2) le_rfl ha hc x hx hu he hr hh
    (by omega : h < h+1) Q
  simp only [width,if_neg hh.ne',show 2-1=1 by decide,mul_one] at hb hb'
  let O := orbit I b
  let t : Fin (2^h) ≃ O := (Fintype.equivFinOfCardEq ((Set.fintypeCard_eq_ncard O).trans hb)).symm
  let f (i : Fin (2^h)) := (t i).val
  have hinj : Function.Injective f := Subtype.val_injective.comp t.injective
  have hf (i : A) : i ∈ Set.range f ↔ 2^h*ord Q (1-x i) = e := by
    rw [← hb' i]
    constructor
    · rintro ⟨j,rfl⟩;exact (t j).prop
    intro hi
    exact ⟨t.symm ⟨i,hi⟩,congrArg Subtype.val (t.apply_symm_apply ⟨i,hi⟩)⟩
  let π := t.symm.permCongrHom.toMonoidHom.comp (toPermHom I O)
  have hπ (σ : I) (i : Fin (2^h)) : f (π σ i) = σ • f i := by
    change (t (t.symm ((toPermHom I O σ) (t i)))).val = _
    rw [t.apply_symm_apply]
    rfl
  have htr (i j : Fin (2^h)) : ∃ σ : I, σ • f i = f j := by
    change f j ∈ orbit I (f i)
    rw [orbit_eq_iff.mpr (show f i ∈ orbit I b from (t i).prop)]
    exact (t j).prop
  have hxi (i : A) := (accuracy hn (Q := Q) rfl hr i).1
  obtain ⟨y,hy,hs⟩ := layer_rep hc x hx hu hr he ha hh rfl hpos hxi f hinj hf π hπ
  obtain ⟨σ,hk,hsy,hclose,hmax⟩ := SunPairs.choose hpos hy hz
  obtain ⟨F,ho⟩ := partition hz hm hc hx hu hr he hn rfl hpos ha
  refine confine he F f hinj π hπ htr
    (fun i hi => ho i (mt (hf i).mpr hi)) hk
    (fun i => (rules hz hr he hn rfl i).2.1 _ hclose) (hs σ hsy) ?_
  intro l hl i hi
  obtain ⟨u,hσu,hu'⟩ := hmax l hl
  obtain ⟨hc',ht⟩ := (levels hm hu hr hn rfl hpos ha (f i)).2.1 ((hf _).mp ⟨i,rfl⟩)
  have hπi := congrArg f hi
  rw [← map_pow,hπ] at hπi
  have hm' : (σ^(2^l)).val • ζ^2 = (ζ^2)^(u^(2^l)) := by
    rw [Subgroup.coe_pow,SunPairs.iterate hσu]
  have ht' := central hz hr he hn rfl hc' hm'
  rw [hπi] at ht'
  have horder : orderOf (tag Q e m x (f i)).2 = 2^(l+3) := by rw [ht,hl]
  exact half_period horder hu' (congrArg Prod.snd ht'.symm)
end SunPairs
end

/- Descend -/
section
namespace SunPairs
open NumberField Polynomial MulAction Finset
open scoped Classical
variable {K L A : Type} [Field K] [Field L] [NumberField K] [NumberField L]
  [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L] [IsScalarTower ℚ K L]
  [Fintype A] [MulAction Gal(K/ℚ) A] {m n d : ℕ}

set_option maxHeartbeats 1300000 in
lemma descend (hn : n+2 = 2^(d+3)*m) (hm : ¬2 ∣ m)
    {ζ : 𝓞 L} (hz : IsPrimitiveRoot ζ (2^(d+3))) (hc : Fintype.card A = n)
    (x : A → 𝓞 K) (hx : Function.Injective x) (hu : ∀ i, x i ≠ 1)
    (he : ∀ (σ : Gal(K/ℚ)) (i : A), x (σ • i) = σ • x i)
    (hr : ∀ i, x i ^ (n+2) = (((n+1 : ℕ) : 𝓞 K)+1)*x i - ((n+1 : ℕ) : 𝓞 K)) :
    ∃ σ : Gal(K/ℚ), (∃ j : A, σ • j ≠ j) ∧
      (univ.filter fun j : A => σ • j ≠ j).card ≤ 2^(d+2) := by
  let R : Gal(L/ℚ) →* Gal(K/ℚ) := AlgEquiv.restrictNormalHom K
  let : MulAction Gal(L/ℚ) A := MulAction.compHom A R
  let F := algebraMap (𝓞 K) (𝓞 L)
  let y := F ∘ x
  have hf : Function.Injective F := by
    intro i j h
    apply RingOfIntegers.coe_injective
    apply (algebraMap K L).injective
    exact congrArg (algebraMap (𝓞 L) L) h
  have hy (i : A) : y i ≠ 1 := by
    intro h
    exact hu i (hf (h.trans (map_one F).symm))
  have ye (σ : Gal(L/ℚ)) (i : A) : y (σ • i) = σ • y i := by
    change F (x (R σ • i)) = σ • F (x i)
    rw [he]
    apply RingOfIntegers.coe_injective
    exact σ.restrictNormal_commutes K (x i)
  have yr (i) : y i ^ (n+2) = (((n+1 : ℕ) : 𝓞 L)+1)*y i - ((n+1 : ℕ) : 𝓞 L) := by
    simpa only [y,Function.comp_apply,map_pow,map_sub,map_mul,map_add,map_natCast,map_one] using congrArg F (hr i)
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨σ,hσ,hσ'⟩ := small hn hm hz hc y (hf.comp hx) hy ye yr Q
  exact ⟨R σ.val,hσ,hσ'⟩

omit [NumberField K] [IsGalois ℚ K] [IsGalois ℚ L] [Algebra K L] [IsScalarTower ℚ K L] in
lemma primitive {q : ℕ} (hq : 0 < q) (hs : (cyclotomic q L).Splits) :
    ∃ ζ : 𝓞 L, IsPrimitiveRoot ζ q := by
  have hd : 0 < (cyclotomic q L).natDegree := by rw [natDegree_cyclotomic];exact Nat.totient_pos.mpr hq
  obtain ⟨z,hz⟩ := hs.exists_eval_eq_zero ((natDegree_pos_iff_degree_pos.mp hd).ne')
  let : NeZero q := ⟨hq.ne'⟩
  have hp : IsPrimitiveRoot z q := isRoot_cyclotomic_iff.mp hz
  let ζ : 𝓞 L := ⟨z,hp.isIntegral hq⟩
  exact ⟨ζ,IsPrimitiveRoot.of_map_of_injective (ζ := ζ) hp RingOfIntegers.coe_injective⟩
end SunPairs
end

/- Mixed -/
section
namespace SunPairs
open Polynomial OeisA217785 SunFamilies NumberField MulAction
open scoped Classical

set_option maxHeartbeats 2000000 in
theorem mixed : SunLinear.Mixed := by
  intro n a b ha hb _ hn _ f A G hi _
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le' ha
  let K := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField K := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ K :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 K) * ((n+2 : ℕ) : 𝓞 K) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm

  let q := 2^(d+3)
  let g := f * cyclotomic q ℚ
  let L := g.SplittingField
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : Normal ℚ L := Polynomial.SplittingField.instNormal g
  let : IsGalois ℚ L := IsGalois.mk
  have hsplit : (g.map (algebraMap ℚ L)).Splits := SplittingField.splits g
  have hg : g.map (algebraMap ℚ L) ≠ 0 :=
    (Polynomial.map_ne_zero_iff (algebraMap ℚ L).injective).mpr (mul_ne_zero hi.ne_zero (cyclotomic_ne_zero q ℚ))
  unfold g at hsplit hg
  rw [Polynomial.map_mul,map_cyclotomic] at hsplit hg
  have hf := hsplit.of_dvd hg (dvd_mul_right _ _)
  have hcy := hsplit.of_dvd hg (dvd_mul_left _ _)
  obtain ⟨ζ,hζ⟩ := primitive (by unfold q;positivity : 0 < q) hcy
  let φ := SplittingField.lift f hf
  let : Algebra K L := φ.toAlgebra
  let : IsScalarTower ℚ K L := IsScalarTower.of_algebraMap_eq fun r => (φ.commutes r).symm
  have hm : ¬2 ∣ 3^b := fun h => (show ¬2 ∣ 3 by decide) (Nat.prime_two.dvd_of_dvd_pow h)
  obtain ⟨σ,⟨j,hj⟩,hsup⟩ := descend hn hm hζ hc x hx hu he hr
  let g := toPermHom f.Gal A σ
  have hne : g ≠ 1 := fun h => hj (show g j = j by rw [h];rfl)
  refine ⟨g,⟨σ,rfl⟩,hne,?_⟩
  have hsupport : g.support = Finset.univ.filter (fun j : A => σ • j ≠ j) := by
    ext j
    rw [Equiv.Perm.mem_support,Finset.mem_filter,and_iff_right (Finset.mem_univ _)]
    rfl

  rw [hsupport,hn]
  have hsize : 3 ≤ 3^b := by simpa using (Nat.pow_le_pow_right (by decide : 0 < 3) hb)
  calc
    4*(Finset.univ.filter (fun j : A => σ • j ≠ j)).card ≤ 4*2^(d+2) := by
      apply Nat.mul_le_mul_left
      convert hsup using 2
      ext j
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    _ = 2^(d+3)*2 := by ring
    _ < 2^(d+3)*3^b := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)

theorem all_support : SunLinear.Support := ⟨SunSpiral.pure,mixed⟩
end SunPairs
end

namespace SunQuart
open Polynomial NumberField MulAction OeisA217785 SunFamilies Equiv Equiv.Perm
open scoped Classical
variable {n : ℕ}

lemma force {A : Type} [Fintype A] (G : Subgroup (Perm A))
    (h : IsPreprimitive G A) (g : Perm A) (hs : g.IsSwap) (hg : g ∈ G) : G = ⊤ :=
  subgroup_eq_top_of_isPreprimitive_of_isSwap_mem h g hs hg

set_option maxHeartbeats 1100000 in
theorem symmetric (h8 : n % 8 = 2) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hpr : Primitive n) :
    let f := (polyS n).map (Int.castRingHom ℚ)
    let A := f.rootSet f.SplittingField
    (toPermHom f.Gal A).range = ⊤ := by
  obtain ⟨m,hm⟩ := (show 4 ∣ n+2 by omega)
  have hmo : ¬ 2 ∣ m := by omega
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  let G := (toPermHom f.Gal A).range
  let L := f.SplittingField
  have hs : f.Separable := hi.separable
  let : NumberField L := { to_charZero := inferInstance, to_finiteDimensional := inferInstance }
  let : IsGalois ℚ L :=
    let : IsSplittingField ℚ f.SplittingField f := IsSplittingField.splittingField f
    IsGalois.of_separable_splitting_field (p := f) (E := f.SplittingField) hs
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hd : f.natDegree = n :=
    (natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n)
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hs (SplittingField.splits f)).trans hd
  let P := Ideal.span {((2 : ℕ) : ℤ)}
  obtain ⟨Q,hQ,hQP⟩ := Ideal.exists_maximal_ideal_liesOver_of_isIntegral (S := 𝓞 L) P
  obtain ⟨x,hx,he,hr,_,ho⟩ := SunBlocks.reciprocal_data n
  have hu (i : A) : x i ≠ 1 := by
    intro hi
    have ht : ∏ i, (1-x i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_eq_zero.mpr hi.symm)
    rw [ht,mul_zero] at ho
    exact (show ((n+1 : ℕ) : 𝓞 L) * ((n+2 : ℕ) : 𝓞 L) ≠ 0 by
      exact_mod_cast (show (n+1)*(n+2) ≠ 0 by positivity)) ho.symm
  have ha : ((n+2)*(n+2-1)).factorization 2 = 2 := by
    rw [show n+2-1 = n+1 by omega]
    exact (SunLayer.arithmetic (n := n) hmo (Or.inr hm)).2
  have hQ2 : Q.LiesOver (Ideal.span {(2 : ℤ)}) := by simpa [P] using hQP
  let : Q.LiesOver (Ideal.span {(2 : ℤ)}) := hQ2
  obtain ⟨g,hg,hg'⟩ := transposition hmo hm ha hc x hx he hr hu Q
  exact force G hpr g hg' hg

theorem quart_cycle (h8 : n % 8 = 2) (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ)))
    (hpr : Primitive n) :
    Cycle n := by
  let f := (polyS n).map (Int.castRingHom ℚ)
  let A := f.rootSet f.SplittingField
  have h := symmetric h8 hi hpr
  obtain ⟨g,hg,_⟩ := Finset.exists_cycleOn (Finset.univ : Finset A)
  exact SunCycles.lift_cycle (B := f.Gal) (by rw [h];trivial) hg

end SunQuart

namespace SunLinear
open Polynomial OeisA217785 MulAction SunFamilies
open scoped Classical

theorem pure (hs : Pure) (n a : ℕ) (ha : 5 ≤ a) (hpa : a.Prime)
    (he : n+2 = 2^a) (hp : (n+1).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hpr : Primitive n) : Cycle n := by
  have hd : 32 ∣ n+2 := he.symm ▸ (pow_dvd_pow 2 ha)
  have hn := Nat.le_of_dvd (by omega : 0 < n+2) hd
  obtain ⟨g,hg,hne,hb⟩ := hs n a ha hpa he hp hi hpr
  refine cycle (by omega) (by omega) hp hi hpr ⟨g,hg,hne,hb,?_⟩
  intro h3
  by_contra! h
  have heq : n+2 = 4*g.support.card := by omega
  have hpow : 3 ∣ 2^a := he ▸ (heq.symm ▸ dvd_mul_of_dvd_right h3 4)
  exact (by decide : ¬ (3:ℕ) ∣ 2) (Nat.prime_three.dvd_of_dvd_pow hpow)

theorem mixed (hs : Mixed) (n a b : ℕ) (ha : 3 ≤ a) (hb : 0 < b) (hcop : a.Coprime b)
    (he : n+2 = 2^a*3^b) (hp : (n+1).Prime)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hpr : Primitive n) : Cycle n := by
  have hd : 24 ∣ n+2 := by
    rw [he]
    exact mul_dvd_mul (pow_dvd_pow 2 ha) (dvd_pow_self 3 hb.ne')
  have hn := Nat.le_of_dvd (by omega : 0 < n+2) hd
  obtain ⟨g,hg,hne,hg'⟩ := hs n a b ha hb hcop he hp hi hpr
  exact cycle (by omega) (by omega) hp hi hpr ⟨g,hg,hne,by omega,by omega⟩

theorem last (hs : Support) (n a b : ℕ) (ha : 3 ≤ a) (he : n+2 = 2^a*3^b)
    (hp : (n+1).Prime) (hc : (b = 0 ∧ a.Prime) ∨ (0 < b ∧ a.Coprime b))
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hpr : Primitive n) : Cycle n := by
  rcases hc with ⟨rfl,hpa⟩ | ⟨hb,hcop⟩
  · rw [pow_zero,mul_one] at he
    by_cases h5 : 5 ≤ a
    · exact pure hs.1 n a h5 hpa he hp hi hpr
    have h3 : a = 3 := by
      have h4 : a ≠ 4 := by rintro rfl;exact (by decide : ¬Nat.Prime 4) hpa
      omega
    subst a
    rw [show n = 6 by norm_num at he;omega]
    exact SunFrob.six
  exact mixed hs.2 n a b ha hb hcop he hp hi hpr

end SunLinear

namespace SunDispatch
open Polynomial OeisA217785 MulAction SunFamilies
open scoped Classical
variable {n : ℕ}

lemma smooth (he' : 2 ∣ n+2)
    (hh : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2) :
    ∃ a b : ℕ, 0 < a ∧ n+2 = 2^a*3^b := by
  let a := (n+2).factorization 2
  let m := (n+2)/2^a
  have hm : ¬2 ∣ m := Nat.not_dvd_ordCompl Nat.prime_two (by omega : n+2 ≠ 0)
  have he : n+2 = 2^a*m := (Nat.mul_div_cancel' (Nat.ordProj_dvd _ _)).symm
  have ha : 0 < a := (Nat.prime_two.dvd_iff_one_le_factorization (by omega : n+2 ≠ 0)).mp he'
  refine ⟨a,m.primeFactorsList.length,ha,?_⟩
  have h : m = 3^m.primeFactorsList.length := by
    apply Nat.eq_prime_pow_of_unique_prime_dvd (by intro h;rw [h,mul_zero] at he;omega)
    intro q hq hd
    have := hq.two_le
    have hq2 : q ≠ 2 := by rintro rfl; contradiction
    by_contra h
    exact hh ⟨q,hq,by omega,by rw [he];exact dvd_mul_of_dvd_right hd _⟩
  rw [he,← h]

/- The 2,3-smooth case. Separate the simple and double factors of two
   before using the small-support argument at higher powers. -/
theorem smooth_cycle (hn : 4 ≤ n) (hx : Nonexceptional n) (hp : (n+1).Prime)
    (hh : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2)
    (hi : Irreducible ((polyS n).map (Int.castRingHom ℚ))) (hpr : Primitive n) : Cycle n := by
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two (by omega))
  obtain ⟨a,b,ha,he⟩ := smooth (by omega) hh
  by_cases h1 : a = 1
  · subst a
    rw [pow_one] at he
    by_cases hsmall : b ≤ 2
    · interval_cases b <;> norm_num at he
      · omega
      · rw [show n = 4 by omega];exact SunFrob.four
      exact (hx ⟨1,by decide,by omega⟩).elim
    have hb : n+2 = 18*3^(b-2) := by
      rw [he,show 18*3^(b-2) = 2*(3^2 * 3^(b-2)) by ring,← pow_add,show 2+(b-2) = b by omega]
    exact SunPair.cycle rfl (Nat.le_self_pow (by omega : b-2 ≠ 0) 3) hb hp hx hi hpr
  by_cases h2 : a = 2
  · subst a
    norm_num at he
    have := Nat.odd_iff.mp ((by decide : Odd 3).pow (n := b))
    exact SunQuart.quart_cycle (by omega) hi hpr
  exact SunLinear.last SunPairs.all_support n a b (by omega) he hp
    (SunMirror.exponents hp (by omega) he) hi hpr

lemma as_perm {A B : Type} [Fintype A] [DecidableEq A] [Group B] [MulAction B A]
    (hc : 1 < Fintype.card A) (σ : B) (hs : ∀ x y : A, ∃ j : ℕ, (σ ^ j) • x = y) :
    ∃ g ∈ (toPermHom B A).range, g.IsCycle ∧ g.support.card = Fintype.card A := by
  let g := toPermHom B A σ
  have hpow (x y : A) : ∃ j : ℕ, (g ^ j) x = y := by
    obtain ⟨j,hj⟩ := hs x y
    refine ⟨j,?_⟩
    unfold g
    rw [← map_pow]
    exact hj
  let := Fintype.one_lt_card_iff_nontrivial.mp hc
  have hmove (x : A) : g x ≠ x := by
    intro h
    obtain ⟨y,hy⟩ := exists_ne x
    obtain ⟨j,hj⟩ := hpow x y
    apply hy
    rw [← hj]
    clear hj
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ',Equiv.Perm.mul_apply,ih,h]
  obtain ⟨x⟩ := (inferInstance : Nonempty A)
  refine ⟨g,⟨σ,rfl⟩,⟨x,hmove x,?_⟩,?_⟩
  · intro y _
    obtain ⟨j,hj⟩ := hpow x y
    exact ⟨(j : ℤ),by rw [zpow_natCast];exact hj⟩
  have he : g.support = Finset.univ := by
    ext y
    simp [Equiv.Perm.mem_support,hmove]
  rw [he,Finset.card_univ]

lemma twice {p t : ℕ} (hp : p.Prime) (ht : 1 ≤ t) (h : p ∣ t) (hp' : ¬t.Prime) : 2*p ≤ t := by
  obtain ⟨m,rfl⟩ := h
  have hl : 2 ≤ m := by
    by_contra! hl
    interval_cases m <;> simp_all
  simpa [mul_comm] using Nat.mul_le_mul_right p hl

end SunDispatch

open SunDispatch Polynomial MulAction OeisA217785
open scoped Classical

theorem OMA.solution : OMA.R_OeisA217785_conjecture_4_R1_H1_R1_H1_R1.H3 := by
  intro n hn hx hm hnp _ f A G hi hpr
  have hn4 : 4 ≤ n := by
    by_contra! hh
    interval_cases n <;> norm_num at *
  by_cases h : ∃ p : ℕ, p.Prime ∧ 3 < p ∧ (p ∣ n+1 ∨ p ∣ n+2) ∧ 2*p ≤ n+2
  · obtain ⟨p,hp,h3,hd,hb⟩ := h
    obtain ⟨g,hg,hcy,hs⟩ := SunNewton.neighbor_cycle (n := n) hp h3 hd
    exact ⟨g,hg,hcy,Or.inr (Or.inl (by omega))⟩
  have hp : (n+1).Prime := by
    by_contra hc
    have hv := n.even_or_odd.elim (SunFull.even_prime hn4) (fun ho => SunFull.found hn4 ho hnp)
    obtain ⟨p,hp,h3,hd⟩ := hv
    apply h
    refine ⟨p,hp,h3,hd,?_⟩
    rcases hd with hd|hd
    · exact (twice hp (by omega) hd hc).trans (by omega)
    exact twice hp (by omega) hd hm
  have hh : ¬ ∃ p : ℕ, p.Prime ∧ 3 < p ∧ p ∣ n+2 := by
    rintro ⟨p,hp,h3,hd⟩
    exact h ⟨p,hp,h3,Or.inr hd,twice hp (by omega) hd hm⟩
  obtain ⟨σ,hσ⟩ := smooth_cycle hn4 hx hp hh hi hpr
  have hc : Fintype.card A = n :=
    (card_rootSet_eq_natDegree hi.separable (SplittingField.splits f)).trans
      ((natDegree_map_eq_of_injective Int.cast_injective (polyS n)).trans (SunResultantProof.sunDegree n))
  obtain ⟨g,hg,hcy,hs⟩ := as_perm (A := A) (by omega) σ hσ
  exact ⟨g,hg,hcy,Or.inr (Or.inr (hs.trans hc))⟩
