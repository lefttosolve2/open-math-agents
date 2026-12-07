import OMAStatements.S_oeis_a241023
import Mathlib

-- p-local toolkit and unit reindexings adapted from the accepted A241023 proof
-- (@Volkopat, shortened by @yongukpark), with a new signed block estimate.
open scoped BigOperators
namespace LtsJacobsthal
open Finset

variable {p : ℕ} [hp : Fact p.Prime]

/-- `D p e x` : the rational `x` lies in `p^e * ℤ_(p)`. -/
def D (p e : ℕ) (x : ℚ) : Prop :=
  ∃ a : ℤ, ∃ b : ℕ, ¬ p ∣ b ∧ x * (b : ℚ) = (p : ℚ) ^ e * (a : ℚ)

lemma D.zero (e : ℕ) : D p e 0 := ⟨0, 1, hp.out.not_dvd_one, by simp⟩

omit hp in
lemma D.neg {e : ℕ} {x : ℚ} (hx : D p e x) : D p e (-x) := by
  obtain ⟨a, b, hb, h⟩ := hx
  exact ⟨-a, b, hb, by push_cast; linear_combination -h⟩

lemma D.add {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x + y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * b' + a' * b, b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    linear_combination (b' : ℚ) * h + (b : ℚ) * h'

lemma D.sub {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p e y) : D p e (x - y) := by
  rw [sub_eq_add_neg]; exact hx.add hy.neg

lemma D.mul {e f : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p f y) : D p (e + f) (x * y) := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨a', b', hb', h'⟩ := hy
  refine ⟨a * a', b * b', ?_, ?_⟩
  · intro hd
    rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
    · exact hb h1
    · exact hb' h1
  · push_cast
    rw [pow_add]
    linear_combination (y * (b' : ℚ)) * h + ((p : ℚ) ^ e * (a : ℚ)) * h'

omit hp in
lemma D.le {e f : ℕ} {x : ℚ} (hx : D p e x) (hfe : f ≤ e) : D p f x := by
  obtain ⟨a, b, hb, h⟩ := hx
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hfe
  exact ⟨(p : ℤ) ^ c * a, b, hb, by push_cast; rw [h, pow_add]; ring⟩

lemma D.int (z : ℤ) : D p 0 (z : ℚ) := ⟨z, 1, hp.out.not_dvd_one, by simp⟩

lemma D.nat (n : ℕ) : D p 0 (n : ℚ) := ⟨(n : ℤ), 1, hp.out.not_dvd_one, by simp⟩

lemma D.one : D p 0 (1 : ℚ) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.ppow (e : ℕ) : D p e ((p : ℚ) ^ e) := ⟨1, 1, hp.out.not_dvd_one, by simp⟩

lemma D.mul0 {e : ℕ} {x y : ℚ} (hx : D p e x) (hy : D p 0 y) : D p e (x * y) :=
  (hx.mul hy).le (by omega)

lemma D.mul0' {e : ℕ} {x y : ℚ} (hy : D p 0 y) (hx : D p e x) : D p e (y * x) :=
  (hy.mul hx).le (by omega)

omit hp in
lemma D.inv {u : ℕ} (hu : ¬ p ∣ u) : D p 0 ((u : ℚ)⁻¹) := by
  have hu0 : (u : ℚ) ≠ 0 := by
    intro h
    apply hu
    have h0 : u = 0 := by exact_mod_cast h
    rw [h0]; exact dvd_zero p
  exact ⟨1, u, hu, by rw [inv_mul_cancel₀ hu0]; simp⟩

lemma D.sum {ι : Type*} {e : ℕ} (s : Finset ι) (f : ι → ℚ) (h : ∀ i ∈ s, D p e (f i)) :
    D p e (∑ i ∈ s, f i) :=
  Finset.sum_induction f (D p e) (fun _ _ ha hb => ha.add hb) (D.zero e) h

lemma D.pow {e : ℕ} {x : ℚ} (hx : D p e x) (n : ℕ) : D p (e * n) (x ^ n) := by
  induction n with
  | zero => simpa using (D.one (p := p))
  | succ n ih => rw [pow_succ, Nat.mul_succ]; exact ih.mul hx

lemma D.cancel {e c : ℕ} {x : ℚ} (h : D p (e + c) ((p : ℚ) ^ c * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, b, hb, ?_⟩
  have hpc : ((p : ℚ) ^ c) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  apply mul_left_cancel₀ hpc
  rw [pow_add] at h
  linear_combination h

lemma D.ucancel {e u : ℕ} {x : ℚ} (hu : ¬ p ∣ u) (h : D p e ((u : ℚ) * x)) : D p e x := by
  obtain ⟨a, b, hb, h⟩ := h
  refine ⟨a, u * b, ?_, by push_cast; linear_combination h⟩
  intro hd
  rcases (Nat.Prime.dvd_mul hp.out).mp hd with h1 | h1
  · exact hu h1
  · exact hb h1


/-! ### index sets -/

/-- the integers `0 < i < L` prime to `p` -/
def U (p L : ℕ) : Finset ℕ := (Finset.range L).filter (fun i => ¬ p ∣ i)

lemma mem_U {p L i : ℕ} : i ∈ U p L ↔ i < L ∧ ¬ p ∣ i := by
  simp [U]

omit hp in
lemma sum_U_blocks {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) (t : ℕ) :
    ∑ i ∈ U p (t * q), f i = ∑ h ∈ Finset.range t, ∑ u ∈ U p q, f (h * q + u) := by
  induction t with
  | zero => simp [U]
  | succ t ih =>
    rw [Finset.sum_range_succ, ← ih]
    unfold U
    rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, add_one_mul,
      Finset.sum_range_add]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have h1 : p ∣ t * q + x ↔ p ∣ x := Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)
    simp only [h1]
lemma D.pow0 {x : ℚ} (hx : D p 0 x) (n : ℕ) : D p 0 (x ^ n) :=
  (hx.pow n).le (Nat.zero_le _)
omit hp in
lemma sum_U_reflect {q : ℕ} (hpq : p ∣ q) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f u = ∑ u ∈ U p q, f (q - u) := by
  symm
  have hmem : ∀ u ∈ U p q, q - u ∈ U p q := by
    intro u hu
    obtain ⟨hlt, hnd⟩ := mem_U.mp hu
    have hu0 : u ≠ 0 := by
      rintro rfl
      exact hnd (dvd_zero p)
    refine mem_U.mpr ⟨by omega, ?_⟩
    intro hd
    have h1 : q - u + u = q := Nat.sub_add_cancel (le_of_lt hlt)
    have h2 : p ∣ q - u + u := by rw [h1]; exact hpq
    exact hnd ((Nat.dvd_add_right hd).mp h2)
  have hinv : ∀ u ∈ U p q, q - (q - u) = u := by
    intro u hu
    obtain ⟨hlt, _⟩ := mem_U.mp hu
    omega
  exact Finset.sum_nbij' (fun u => q - u) (fun u => q - u) hmem hmem hinv hinv
    (fun u _ => rfl)

omit hp in
lemma sum_U_double {q : ℕ} (hp' : p.Prime) (hp2 : ¬ p ∣ 2) (hpq : p ∣ q)
    (hq : Nat.Coprime q 2) (f : ℕ → ℚ) :
    ∑ u ∈ U p q, f (2 * u % q) = ∑ u ∈ U p q, f u := by
  have hinj : Set.InjOn (fun u => 2 * u % q) (U p q : Set ℕ) := by
    intro u hu v hv h
    have hu' := mem_U.mp (Finset.mem_coe.mp hu)
    have hv' := mem_U.mp (Finset.mem_coe.mp hv)
    have h1 : 2 * u ≡ 2 * v [MOD q] := h
    have h2 : u ≡ v [MOD q] := Nat.ModEq.cancel_left_of_coprime hq h1
    exact Nat.ModEq.eq_of_lt_of_lt h2 hu'.1 hv'.1
  have himg : (U p q).image (fun u => 2 * u % q) = U p q := by
    apply Finset.eq_of_subset_of_card_le
    · intro w hw
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hw
      have hu' := mem_U.mp hu
      have hq0 : 0 < q := by omega
      refine mem_U.mpr ⟨Nat.mod_lt _ hq0, ?_⟩
      intro hd
      have h3 : p ∣ 2 * u := (Nat.dvd_mod_iff hpq).mp hd
      rcases (Nat.Prime.dvd_mul hp').mp h3 with h4 | h4
      · exact hp2 h4
      · exact hu'.2 h4
    · rw [Finset.card_image_of_injOn hinj]
  calc ∑ u ∈ U p q, f (2 * u % q)
      = ∑ w ∈ (U p q).image (fun u => 2 * u % q), f w := by
        rw [Finset.sum_image hinj]
    _ = ∑ u ∈ U p q, f u := by rw [himg]

lemma D_inv_pow_congr {s x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : D p s ((x : ℚ) - (y : ℚ))) (j : ℕ) :
    D p s (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) := by
  have hx0 : (x : ℚ) ≠ 0 := by
    intro h0
    apply hx
    have h1 : x = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hy0 : (y : ℚ) ≠ 0 := by
    intro h0
    apply hy
    have h1 : y = 0 := by exact_mod_cast h0
    rw [h1]; exact dvd_zero p
  have hxx : (x : ℚ) * (x : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hx0
  have hyy : (y : ℚ) * (y : ℚ)⁻¹ = 1 := mul_inv_cancel₀ hy0
  have h1 : D p s ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) := by
    have h2 : (x : ℚ)⁻¹ - (y : ℚ)⁻¹ = -(((x : ℚ) - (y : ℚ)) * ((x : ℚ)⁻¹ * (y : ℚ)⁻¹)) := by
      linear_combination (y : ℚ)⁻¹ * hxx - (x : ℚ)⁻¹ * hyy
    rw [h2]
    exact (h.mul0 (((D.inv hx).mul (D.inv hy)).le (by omega))).neg
  induction j with
  | zero => simpa using D.zero (p := p) s
  | succ j ih =>
    have h3 : ((x : ℚ)⁻¹) ^ (j + 1) - ((y : ℚ)⁻¹) ^ (j + 1) =
        (x : ℚ)⁻¹ * (((x : ℚ)⁻¹) ^ j - ((y : ℚ)⁻¹) ^ j) +
          ((x : ℚ)⁻¹ - (y : ℚ)⁻¹) * ((y : ℚ)⁻¹) ^ j := by ring
    rw [h3]
    exact ((D.inv hx).mul0' ih).add (h1.mul0 ((D.inv hy).pow0 j))

/-! ### power sums over the units below `p^s` -/

lemma D.sq_inv_neg_congr {r x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : D p r ((x : ℚ) + (y : ℚ))) :
    D p r (((x : ℚ)⁻¹)^2 - ((y : ℚ)⁻¹)^2) := by
  have hx0 : (x : ℚ) ≠ 0 := by
    exact_mod_cast (show x ≠ 0 from fun e => hx (e ▸ dvd_zero p))
  have hy0 : (y : ℚ) ≠ 0 := by
    exact_mod_cast (show y ≠ 0 from fun e => hy (e ▸ dvd_zero p))
  have E : ((x : ℚ)⁻¹)^2 - ((y : ℚ)⁻¹)^2 =
      (((x : ℚ)+(y : ℚ))*((y : ℚ)-(x : ℚ))) * (((x : ℚ)⁻¹)*((y : ℚ)⁻¹))^2 := by
    field_simp [hx0,hy0]
    ring
  rw [E]
  exact (h.mul0 ((D.nat y).sub (D.nat x))).mul0 (((D.inv hx).mul0 (D.inv hy)).pow0 2)

def signedInvSquare (n : ℕ) : ℚ := (-1 : ℚ)^n * ((n : ℚ)⁻¹)^2

lemma sign_cancel (x y : ℕ) (h : Odd (x+y)) : (-1 : ℚ)^y = -((-1 : ℚ)^x) := by
  have hxy : (-1 : ℚ)^x * (-1 : ℚ)^y = -1 := by rw [← pow_add]; exact h.neg_one_pow
  have hx : ((-1 : ℚ)^x)^2 = 1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  linear_combination ((-1 : ℚ)^x) * hxy - ((-1 : ℚ)^y) * hx

lemma D.sign (n : ℕ) : D p 0 ((-1 : ℚ)^n) := by
  simpa using ((D.int (p:=p) (-1)).pow0 n)

lemma D.signed_pair {r x y : ℕ} (hx : ¬ p ∣ x) (hy : ¬ p ∣ y)
    (h : D p r ((x : ℚ)+(y : ℚ))) (hodd : Odd (x+y)) :
    D p r (signedInvSquare x + signedInvSquare y) := by
  unfold signedInvSquare
  rw [sign_cancel x y hodd, neg_mul, ← sub_eq_add_neg, ← mul_sub]
  exact D.mul0' (D.sign x) (D.sq_inv_neg_congr hx hy h)

lemma signed_inv_sq_block (hp2 : ¬ p ∣ 2) (hodd : Odd p) {r : ℕ} (hr : 0 < r)
    (t : ℕ) : D p r (∑ u ∈ U p (p^r), signedInvSquare (t*p^r+u)) := by
  let q := p^r
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  let f := fun u => signedInvSquare (t*q+u)
  change D p r (∑ u ∈ U p q, f u)
  apply D.ucancel (u:=2) hp2
  push_cast
  rw [two_mul]
  nth_rw 2 [sum_U_reflect hpq f]
  rw [← sum_add_distrib]
  apply D.sum
  intro u hu
  obtain ⟨hul, hup⟩ := mem_U.mp hu
  have hu0 : 0 < u := Nat.pos_of_ne_zero (fun e => hup (e ▸ dvd_zero p))
  have hqu : ¬ p ∣ q-u := by
    intro hd
    exact hup ((Nat.dvd_add_right hd).mp (by rwa [Nat.sub_add_cancel hul.le]))
  have hpT : p ∣ t*q := dvd_mul_of_dvd_right hpq _
  have hx : ¬ p ∣ t*q+u := fun h => hup ((Nat.dvd_add_right hpT).mp h)
  have hy : ¬ p ∣ t*q+(q-u) := fun h => hqu ((Nat.dvd_add_right hpT).mp h)
  have E : (t*q+u)+(t*q+(q-u))=(2*t+1)*q := by
    calc
      _ = 2*(t*q)+(q-u+u) := by ring
      _ = _ := by rw [Nat.sub_add_cancel hul.le]; ring
  have hodd' : Odd ((t*q+u)+(t*q+(q-u))) := by
    rw [E]
    exact (show Odd (2*t+1) from ⟨t,rfl⟩).mul (hodd.pow)
  have hE := congrArg (fun a : ℕ => (a : ℚ)) E
  push_cast at hE
  have hdiv : D p r (((t*q+u : ℕ) : ℚ)+((t*q+(q-u) : ℕ) : ℚ)) := by
    push_cast
    rw [hE]
    simpa [q, mul_comm] using ((D.ppow (p:=p) r).mul0 (D.nat (2*t+1)))
  exact D.signed_pair hx hy hdiv hodd'

lemma mod_diff_local (x r : ℕ) :
    D p r ((x : ℚ)-((x % p^r : ℕ) : ℚ)) := by
  refine ⟨Int.ofNat (x / p^r), 1, hp.out.not_dvd_one, ?_⟩
  have E := congrArg (fun a : ℕ => (a : ℚ)) (Nat.mod_add_div x (p^r))
  push_cast at E ⊢
  linear_combination -E

def invSquare (n : ℕ) : ℚ := ((n : ℚ)⁻¹)^2

lemma inv_sq_double (n : ℕ) : invSquare (2*n) = invSquare n / 4 := by
  by_cases hn : n=0
  · subst n; norm_num [invSquare]
  have hnq : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  unfold invSquare
  push_cast
  field_simp [hnq]
  ring

lemma unsigned_inv_sq_three (hp2 : ¬ p ∣ 2) {r : ℕ} (hr : 0 < r) :
    D p r (3 * ∑ u ∈ U p (p^r), invSquare u) := by
  let q := p^r
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  have hc : Nat.Coprime q 2 := (hp.out.coprime_iff_not_dvd.mpr hp2).pow_left r
  change D p r (3 * ∑ u ∈ U p q, invSquare u)
  have H := D.sum (p:=p) (e:=r) (U p q)
    (fun u => invSquare (2*u%q)-invSquare (2*u)) (by
      intro u hu
      have ha : ¬ p ∣ 2*u := by
        intro h
        exact ((hp.out.dvd_mul.mp h).elim hp2 (mem_U.mp hu).2)
      have hb : ¬ p ∣ 2*u%q := fun h => ha ((Nat.dvd_mod_iff hpq).mp h)
      exact D_inv_pow_congr hb ha (by simpa [q, neg_sub] using (mod_diff_local (p:=p) (2*u) r).neg) 2)
  rw [sum_sub_distrib, sum_U_double hp.out hp2 hpq hc] at H
  simp_rw [inv_sq_double] at H
  simp only [div_eq_mul_inv, ← Finset.sum_mul] at H
  have H4 := D.mul0' (D.nat (p:=p) 4) H
  convert H4 using 1
  push_cast
  ring

lemma unsigned_inv_sq_block_three (hp2 : ¬ p ∣ 2) {r : ℕ} (hr : 0 < r)
    (t : ℕ) : D p r (3 * ∑ u ∈ U p (p^r), invSquare (t*p^r+u)) := by
  let q := p^r
  have hpq : p ∣ q := dvd_pow_self p (by omega)
  change D p r (3 * ∑ u ∈ U p q, invSquare (t*q+u))
  have HE := D.sum (p:=p) (e:=r) (U p q)
    (fun u => invSquare (t*q+u)-invSquare u) (by
      intro u hu
      have hu0 := (mem_U.mp hu).2
      have hu1 : ¬ p ∣ t*q+u :=
        fun h => hu0 ((Nat.dvd_add_right (dvd_mul_of_dvd_right hpq t)).mp h)
      apply D_inv_pow_congr hu1 hu0 _ 2
      push_cast
      rw [add_sub_cancel_right]
      simpa [q] using (D.mul0' (D.nat t) (D.ppow (p:=p) r)))
  rw [sum_sub_distrib] at HE
  have H := (D.mul0' (D.nat (p:=p) 3) HE).add (unsigned_inv_sq_three hp2 hr)
  convert H using 1
  push_cast
  ring

lemma unsigned_inv_sq_total (hp2 : ¬ p ∣ 2) (hp3 : ¬ p ∣ 3) {r : ℕ} (hr : 0 < r)
    (t : ℕ) : D p r (∑ u ∈ U p (t*p^r), invSquare u) := by
  rw [sum_U_blocks (dvd_pow_self p (by omega))]
  exact D.sum _ _ fun h _ => D.ucancel (u:=3) hp3 (unsigned_inv_sq_block_three hp2 hr h)

lemma signed_inv_sq_total (hp2 : ¬ p ∣ 2) (hodd : Odd p) {r : ℕ} (hr : 0 < r)
    (t : ℕ) : D p r (∑ u ∈ U p (t*p^r), signedInvSquare u) := by
  rw [sum_U_blocks (dvd_pow_self p (by omega))]
  exact D.sum _ _ fun h _ => signed_inv_sq_block hp2 hodd hr h

lemma unsigned_inv_sq_total_p3 {r : ℕ} (hr : 0 < r) (t : ℕ) :
    D 3 (r-1) (∑ u ∈ U 3 (t*3^r), invSquare u) := by
  let _ : Fact (Nat.Prime 3) := ⟨by decide⟩
  rw [sum_U_blocks (dvd_pow_self 3 (by omega))]
  refine D.sum _ _ fun h _ => D.cancel (c:=1) ?_
  simpa [Nat.sub_add_cancel (by omega : 1 ≤ r)] using
    (unsigned_inv_sq_block_three (p:=3) (by decide) hr h)

end LtsJacobsthal





open scoped BigOperators

namespace A241023ValuationBlocks

theorem prod_linear {ι R : Type*} [CommRing R] (s : Finset ι) (d : R) (f : ι → R) :
    ∃ z, (∏ i ∈ s, (1 + d * f i)) = 1 + d * (∑ i ∈ s, f i) + d^2 * z := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s ha ih =>
    obtain ⟨z, hz⟩ := ih
    refine ⟨z + f a * (∑ i ∈ s, f i) + d * f a * z, ?_⟩
    rw [Finset.prod_insert ha, Finset.sum_insert ha, hz]
    ring

def binomTerm (N k : ℕ) : ℚ := (N.choose k : ℚ) * ((N+k-1).choose k : ℚ)

theorem term_recur (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    binomTerm N (k+1) * (k+1 : ℚ)^2 =
       binomTerm N k * ((N : ℚ)^2 - (k : ℚ)^2) := by
  have hn := Nat.choose_succ_right_eq N k
  have hm := Nat.add_one_mul_choose_eq (N+k-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N+k)] at hm
  have hn' := congrArg (fun x : ℕ => (x : ℚ)) hn
  have hm' := congrArg (fun x : ℕ => (x : ℚ)) hm
  push_cast [Nat.cast_sub hk] at hn' hm'
  have hu : N+(k+1)-1=N+k := by omega
  unfold binomTerm
  rw [hu]
  calc
    _ = (((N.choose (k+1) : ℕ) : ℚ) * (k+1)) *
        ((((N+k).choose (k+1) : ℕ) : ℚ) * (k+1)) := by ring
    _ = _ := by rw [hn', ← hm']; ring

theorem term_product (N k : ℕ) (hN : 0 < N) (hk : k+1 ≤ N) :
    binomTerm N (k+1) =
      (-1 : ℚ)^k * (N : ℚ)^2 / (k+1 : ℚ)^2 *
        ∏ j ∈ Finset.range k, (1 - (N : ℚ)^2/(j+1 : ℚ)^2) := by
  induction k with
  | zero =>
    unfold binomTerm
    have e : N+1-1=N := by omega
    simp [e, pow_two]
  | succ k ih =>
    have H := term_recur N (k+1) hN (by omega)
    rw [ih (by omega)] at H
    rw [Finset.prod_range_succ, pow_succ]
    have h1 : (k : ℚ)+1 ≠ 0 := by positivity
    have h2 : (k : ℚ)+1+1 ≠ 0 := by positivity
    push_cast at H ⊢
    field_simp [h1,h2] at H ⊢
    linear_combination H

def dTerm (N k : ℕ) : ℚ := (N.choose k : ℚ) * ((N+k).choose k : ℚ)

theorem term_adjacent (N k : ℕ) (hN : 0 < N) (hk : k ≤ N) :
    dTerm N k + dTerm (N-1) k = 2 * binomTerm N k := by
  have hn := Nat.choose_mul_succ_eq (N-1) k
  have hm := Nat.choose_mul_succ_eq (N+k-1) k
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at hn
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N+k), Nat.add_sub_cancel] at hm
  have hn' := congrArg (fun x : ℕ => (x : ℚ)) hn
  have hm' := congrArg (fun x : ℕ => (x : ℚ)) hm
  push_cast [Nat.cast_sub hk] at hn' hm'
  have hu : N-1+k=N+k-1 := by omega
  unfold dTerm binomTerm
  rw [hu]
  apply mul_left_cancel₀ (show (N : ℚ) ≠ 0 by exact_mod_cast (Nat.ne_of_gt hN))
  linear_combination ((N+k-1).choose k : ℚ) * hn' - (N.choose k : ℚ) * hm'

def cDelannoy (N : ℕ) : ℚ := ∑ k ∈ Finset.range (N+1), dTerm N k

theorem adjacent_sum (N : ℕ) (hN : 0 < N) :
    cDelannoy N + cDelannoy (N-1) =
      2 * ∑ k ∈ Finset.range (N+1), binomTerm N k := by
  have hcut : (N-1)+1=N := Nat.sub_add_cancel (by omega)
  have hext : cDelannoy (N-1) = ∑ k ∈ Finset.range (N+1), dTerm (N-1) k := by
    rw [cDelannoy, hcut, Finset.sum_range_succ]
    simp [dTerm, Nat.choose_eq_zero_of_lt (by omega : N-1 < N)]
  rw [cDelannoy, hext, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k hk => term_adjacent N k hN (by have := Finset.mem_range.mp hk; omega)

end A241023ValuationBlocks




open scoped BigOperators
open Finset
open A241023ValuationBlocks

namespace LtsJacobsthal

variable {p : ℕ} [hp : Fact p.Prime]

lemma D.product {ι : Type*} (s : Finset ι) (f : ι → ℚ)
    (hf : ∀ i ∈ s, D p 0 (f i)) : D p 0 (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (D.one (p:=p))
  | @insert a s hi ih =>
    rw [prod_insert hi]
    exact (hf a (mem_insert_self ..)).mul0 (ih fun i hi' => hf i (mem_insert_of_mem hi'))

lemma D.prod_one_add {ι : Type*} (s : Finset ι) (f : ι → ℚ) (e : ℕ)
    (hf : ∀ i ∈ s, D p e (f i)) : D p e ((∏ i ∈ s, (1 + f i))-1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using D.zero (p:=p) e
  | @insert a s hi ih =>
    have H := ih fun i hi' => hf i (mem_insert_of_mem hi')
    have A := hf a (mem_insert_self ..)
    rw [prod_insert hi]
    have HE : (1+f a)*(∏ i ∈ s, (1+f i))-1 =
        ((∏ i ∈ s, (1+f i))-1) + f a * (∏ i ∈ s, (1+f i)) := by ring
    rw [HE]
    exact H.add (A.mul0 (D.product s _ fun i hi' =>
      (D.one (p:=p)).add ((hf i (mem_insert_of_mem hi')).le (Nat.zero_le _))))

lemma local_ratio {N j r v : ℕ} (hN : p^r ∣ N) (hv : v ≤ r)
    (hj : p^v ∣ j) (hju : ¬ p^(v+1) ∣ j) : D p (r-v) ((N : ℚ)/(j : ℚ)) := by
  obtain ⟨a, ha⟩ := hN
  obtain ⟨b, hb⟩ := hj
  have hbu : ¬ p ∣ b := by
    intro h
    obtain ⟨c, hc⟩ := h
    exact hju ⟨c, by rw [hb,hc,pow_succ]; ring⟩
  have hb0 : (b : ℚ) ≠ 0 := by
    exact_mod_cast (show b ≠ 0 from fun e => hbu (e ▸ dvd_zero p))
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hpow : (p : ℚ)^r = (p : ℚ)^v * (p : ℚ)^(r-v) := by rw [← pow_add]; congr 1; omega
  have E : (N : ℚ)/(j : ℚ) = (p : ℚ)^(r-v) * ((a : ℚ)*(b : ℚ)⁻¹) := by
    rw [ha,hb]
    push_cast
    rw [hpow]
    field_simp [hp0,hb0]
  rw [E]
  exact (D.ppow (p:=p) (r-v)).mul0 ((D.nat a).mul0 (D.inv hbu))

lemma local_factor_minus_one {N j r v : ℕ} (hN : p^r ∣ N) (hv : v ≤ r)
    (hj : p^v ∣ j) (hju : ¬ p^(v+1) ∣ j) :
    D p (2*(r-v)) (-((N : ℚ)^2/(j : ℚ)^2)) := by
  simpa [div_pow, Nat.mul_comm] using ((local_ratio hN hv hj hju).pow 2).neg

end LtsJacobsthal

namespace A241023ValuationBlocks

theorem top_product (N m : ℕ) (hN : 0 < N) (hm : m < N) :
    (∏ j ∈ Finset.range m, (1 - (N : ℚ)^2/(j+1 : ℚ)^2)) =
       (-1 : ℚ)^m * (((N-1).choose m : ℕ) : ℚ) * (((N+m).choose m : ℕ) : ℚ) := by
  have c1 := Nat.add_one_mul_choose_eq (N-1) m
  rw [Nat.sub_add_cancel (by omega : 1 ≤ N)] at c1
  have c2 := Nat.choose_succ_right_eq (N+m) m
  rw [Nat.add_sub_cancel] at c2
  have c1q := congrArg (fun x : ℕ => (x : ℚ)) c1
  have c2q := congrArg (fun x : ℕ => (x : ℚ)) c2
  push_cast at c1q c2q
  have E : binomTerm N (m+1) * (m+1 : ℚ)^2 =
       (N : ℚ)^2 * (((N-1).choose m : ℕ) : ℚ) * (((N+m).choose m : ℕ) : ℚ) := by
    unfold binomTerm
    rw [show N+(m+1)-1=N+m by omega]
    calc
      _ = ((N.choose (m+1) : ℚ)*(m+1)) * (((N+m).choose (m+1) : ℚ)*(m+1)) := by ring
      _ = _ := by rw [← c1q, c2q]; ring
  rw [term_product N m hN (by omega)] at E
  have h0 : (N : ℚ)≠0 := by exact_mod_cast (Nat.ne_of_gt hN)
  have h1 : (m : ℚ)+1 ≠0 := by positivity
  have hsign : ((-1 : ℚ)^m)^2=1 := by rw [← pow_mul, Nat.mul_comm, pow_mul]; norm_num
  let P := ∏ j ∈ Finset.range m, (1 - (N : ℚ)^2/(j+1 : ℚ)^2)
  change (((-1 : ℚ)^m * (N : ℚ)^2 / (m+1 : ℚ)^2) * P) * (m+1 : ℚ)^2 =
    (N : ℚ)^2 * (((N-1).choose m : ℕ) : ℚ) * (((N+m).choose m : ℕ) : ℚ) at E
  have E' : (((-1 : ℚ)^m * (N : ℚ)^2 / (m+1 : ℚ)^2) * P) * (m+1 : ℚ)^2 =
      (N : ℚ)^2 * ((-1 : ℚ)^m * P) := by
    field_simp [h1]
  rw [E'] at E
  have G : (-1 : ℚ)^m * P =
       (((N-1).choose m : ℕ) : ℚ) * (((N+m).choose m : ℕ) : ℚ) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 h0)
    linear_combination E
  change P = _
  linear_combination ((-1 : ℚ)^m) * G - P * hsign

end A241023ValuationBlocks


namespace A241023ValuationBlocks

def cutProduct (N q k : ℕ) : ℚ :=
  ∏ j ∈ (Finset.range k).filter (q ∣ ·), (1 - (N : ℚ)^2/(j : ℚ)^2)

theorem cut_reindex (N q k : ℕ) (hq : 0 < q) (hk : 0 < k) :
    cutProduct (q*N) q k =
      ∏ j ∈ Finset.range ((k-1)/q), (1 - (N : ℚ)^2/(j+1 : ℚ)^2) := by
  unfold cutProduct
  rw [← show (∏ j ∈ Finset.range ((k-1)/q+1), (1 - (N : ℚ)^2/(j : ℚ)^2)) =
       (∏ j ∈ Finset.range ((k-1)/q), (1 - (N : ℚ)^2/(j+1 : ℚ)^2)) by
         rw [Finset.prod_range_succ']; simp only [Nat.cast_add, Nat.cast_one, Nat.cast_zero,
           ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, sub_zero, mul_one]]
  refine Finset.prod_nbij' (· / q) (q * ·) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    exact Finset.mem_range.mpr (by
      have := Nat.div_le_div_right (show j ≤ k-1 from by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
        omega) (c:=q)
      omega)
  · intro j hj
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, dvd_mul_right q j⟩
    have H := (Nat.le_div_iff_mul_le hq).mp (show j ≤ (k-1)/q from by
      have := Finset.mem_range.mp hj
      omega)
    rw [Nat.mul_comm] at H
    omega
  · intro j hj
    exact Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
  · intro j _
    exact Nat.mul_div_cancel_left j hq
  · intro j hj
    have E := Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
    nth_rw 1 [← E]
    push_cast
    by_cases hz : j/q=0
    · simp [hz]
    · have hq0 : (q : ℚ) ≠ 0 := by exact_mod_cast hq.ne'
      have hz0 : ((j/q : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hz
      field_simp [hq0,hz0]

end A241023ValuationBlocks


namespace LtsJacobsthal

variable {p : ℕ} [hp : Fact p.Prime]

def layerSet (p v k : ℕ) : Finset ℕ :=
  ((Finset.range k).filter (p^v ∣ ·)).filter (fun j => ¬ p^(v+1) ∣ j)

lemma layer_split (p v N k : ℕ) :
    cutProduct N (p^v) k = cutProduct N (p^(v+1)) k *
      ∏ j ∈ layerSet p v k, (1 - (N : ℚ)^2/(j : ℚ)^2) := by
  let S := (Finset.range k).filter (p^v ∣ ·)
  have E : S.filter (p^(v+1) ∣ ·) = (Finset.range k).filter (p^(v+1) ∣ ·) := by
    ext j
    simp only [S, Finset.mem_filter]
    constructor
    · rintro ⟨⟨a,_⟩,b⟩; exact ⟨a,b⟩
    · rintro ⟨a,b⟩
      exact ⟨⟨a, (dvd_mul_right (p^v) p).trans (by rwa [← pow_succ])⟩, b⟩
  change _ = _ * ∏ j ∈ S.filter (fun j => ¬ p^(v+1) ∣ j), _
  unfold cutProduct
  rw [← E, Finset.prod_filter_mul_prod_filter_not]

lemma top_cut_integral {N k r : ℕ} (hN : p^r ∣ N) (hk : 0 < k) (hle : k ≤ N) :
    D p 0 (cutProduct N (p^r) k) := by
  obtain ⟨m, hm⟩ := hN
  have hp0 : 0 < p^r := pow_pos hp.out.pos _
  have hx : (k-1)/p^r < m := (Nat.div_lt_iff_lt_mul hp0).mpr (by
    rw [Nat.mul_comm, ← hm]; omega)
  rw [hm, cut_reindex m _ _ hp0 hk, top_product m _ (Nat.zero_lt_of_lt hx) hx]
  exact ((D.sign _).mul0 (D.nat _)).mul0 (D.nat _)

lemma layer_difference {N k r v : ℕ} (hN : p^r ∣ N) (hv : v ≤ r)
    (hi : D p 0 (cutProduct N (p^(v+1)) k)) :
    D p (2*(r-v)) (cutProduct N (p^v) k - cutProduct N (p^(v+1)) k) := by
  rw [layer_split p v N k, ← mul_sub_one]
  apply D.mul0' hi
  have H := D.prod_one_add (p:=p) (layerSet p v k)
    (fun j : ℕ => -((N : ℚ)^2/(j : ℚ)^2)) (2*(r-v)) (by
      intro j hj
      have h := Finset.mem_filter.mp hj
      exact local_factor_minus_one hN hv (Finset.mem_filter.mp h.1).2 h.2)
  simpa only [sub_eq_add_neg] using H

lemma cut_integral {N k r v : ℕ} (hN : p^r ∣ N) (hk : 0 < k) (hle : k ≤ N)
    (hv : v ≤ r) : D p 0 (cutProduct N (p^v) k) := by
  induction h : r-v generalizing v with
  | zero =>
    have E : v=r := by omega
    subst v
    exact top_cut_integral hN hk hle
  | succ a ih =>
    have hv' : v+1 ≤ r := by omega
    have H := ih (v:=v+1) hv' (by omega)
    have A := ((layer_difference hN hv H).le (Nat.zero_le _)).add H
    simpa only [sub_add_cancel] using A

end LtsJacobsthal



namespace A241023ValuationBlocks

theorem cut_block_const {q d t u : ℕ} (hqd : q ∣ d) (hu : 0 < u) (hqu : u ≤ q) (N : ℕ) :
    cutProduct N d (t*q+u) = cutProduct N d (t*q+1) := by
  unfold cutProduct
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range]
  by_cases hd : d ∣ j
  · have H : q ∣ j := hqd.trans hd
    obtain ⟨l,rfl⟩ := H
    constructor
    · rintro ⟨hj,hj'⟩
      refine ⟨?_,hj'⟩
      have hlt : l ≤ t := by
        by_contra hn
        have hmul := Nat.mul_le_mul_right q (show t+1 ≤ l by omega)
        rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm l q] at hmul
        omega
      have hl := Nat.mul_le_mul_right q hlt
      rw [Nat.mul_comm l q] at hl
      omega
    · omega
  · simp [hd]

end A241023ValuationBlocks



open scoped BigOperators
open Finset
open A241023ValuationBlocks

namespace LtsJacobsthal

variable {p : ℕ} [hp : Fact p.Prime]

def unitLayer (p N v : ℕ) : ℚ :=
  ∑ k ∈ U p N, signedInvSquare k * cutProduct N (p^v) k

lemma block_point_le {q t a u : ℕ} (ha : a < t) (hu : u ≤ q) :
    a*q+u ≤ t*q := by
  have H := Nat.mul_le_mul_right q (show a+1 ≤ t by omega)
  rw [Nat.add_mul, Nat.one_mul] at H
  omega

lemma top_unit_layer {N r : ℕ} (hN : p^r ∣ N) (hr : 0 < r)
    (hp2 : ¬ p ∣ 2) (hodd : Odd p) :
    D p r (unitLayer p N r) := by
  obtain ⟨t,ht⟩ := hN
  have E := sum_U_blocks (p:=p) (q:=p^r) (dvd_pow_self p (by omega))
    (fun k => signedInvSquare k * cutProduct N (p^r) k) t
  rw [show t*p^r=N from (Nat.mul_comm ..).trans ht.symm] at E
  rw [unitLayer,E]
  apply D.sum
  intro a ha
  have hal := Finset.mem_range.mp ha
  have hp0 : 0 < p^r := pow_pos hp.out.pos _
  have K : a*p^r+1 ≤ N := by
    rw [ht, Nat.mul_comm (p^r) t]
    exact block_point_le hal hp0
  have H : (∑ u ∈ U p (p^r), signedInvSquare (a*p^r+u) * cutProduct N (p^r) (a*p^r+u)) =
      (∑ u ∈ U p (p^r), signedInvSquare (a*p^r+u)) * cutProduct N (p^r) (a*p^r+1) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hul := (mem_U.mp hu).1
    have hu0 : 0 < u := Nat.pos_of_ne_zero (fun e => (mem_U.mp hu).2 (e ▸ dvd_zero p))
    rw [cut_block_const dvd_rfl hu0 hul.le]
  rw [H]
  exact (signed_inv_sq_block hp2 hodd hr a).mul0 (top_cut_integral ⟨t,ht⟩ (by omega) K)

lemma unit_layer_difference {N r v : ℕ} (hN : p^r ∣ N) (hv : v < r)
    (hp2 : ¬ p ∣ 2) (hodd : Odd p) :
    D p r (unitLayer p N v - unitLayer p N (v+1)) := by
  unfold unitLayer
  rw [← Finset.sum_sub_distrib]
  simp_rw [← mul_sub]
  by_cases hv0 : v=0
  · subst v
    refine D.sum _ _ fun k hk => ?_
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => (mem_U.mp hk).2 (e ▸ dvd_zero p)
    have hku := (mem_U.mp hk).1.le
    have H := layer_difference (v:=0) hN (Nat.zero_le _) (cut_integral hN hk0 hku (by omega))
    exact (D.mul0' ((D.sign k).mul0 ((D.inv (mem_U.mp hk).2).pow0 2)) H).le (by omega)
  · have hdiv : p^v ∣ N := (pow_dvd_pow p hv.le).trans hN
    obtain ⟨t,ht⟩ := hdiv
    have E := sum_U_blocks (p:=p) (q:=p^v) (dvd_pow_self p (by omega))
      (fun k => signedInvSquare k * (cutProduct N (p^v) k - cutProduct N (p^(v+1)) k)) t
    rw [show t*p^v=N from (Nat.mul_comm ..).trans ht.symm] at E
    rw [E]
    apply D.sum
    intro a ha
    let B := a*p^v+1
    have hp0 : 0 < p^v := pow_pos hp.out.pos _
    have KB : B ≤ N := by
      dsimp [B]
      rw [ht,Nat.mul_comm (p^v) t]
      exact block_point_le (Finset.mem_range.mp ha) hp0
    have H : (∑ u ∈ U p (p^v), signedInvSquare (a*p^v+u) *
        (cutProduct N (p^v) (a*p^v+u)-cutProduct N (p^(v+1)) (a*p^v+u))) =
          (∑ u ∈ U p (p^v), signedInvSquare (a*p^v+u)) *
          (cutProduct N (p^v) B-cutProduct N (p^(v+1)) B) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u hu => ?_
      have hul := (mem_U.mp hu).1
      have hu0 : 0 < u := Nat.pos_of_ne_zero (fun e => (mem_U.mp hu).2 (e ▸ dvd_zero p))
      rw [cut_block_const dvd_rfl hu0 hul.le, cut_block_const (pow_dvd_pow p (by omega)) hu0 hul.le]
    rw [H]
    have HB : 0 < B := by dsimp [B]; omega
    exact ((signed_inv_sq_block hp2 hodd (by omega) a).mul
      (layer_difference hN hv.le (cut_integral hN HB KB (by omega)))).le (by omega)

lemma unit_layer_bound {N r v : ℕ} (hN : p^r ∣ N) (hr : 0 < r)
    (hp2 : ¬ p ∣ 2) (hodd : Odd p) (hv : v ≤ r) :
    D p r (unitLayer p N v) := by
  induction h : r-v generalizing v with
  | zero =>
    have E : v=r := by omega
    subst v
    exact top_unit_layer hN hr hp2 hodd
  | succ a ih =>
    have H := ih (v:=v+1) (by omega) (by omega)
    simpa only [sub_add_cancel] using
      ((unit_layer_difference hN (by omega : v<r) hp2 hodd).add H)

lemma binomTerm_cut (N k : ℕ) (hk : 0 < k) (hle : k ≤ N) :
    binomTerm N k = -((N : ℚ)^2) * (signedInvSquare k * cutProduct N 1 k) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1, by omega⟩
  have E := cut_reindex N 1 (j+1) (by decide) (by omega)
  simp only [one_mul, Nat.add_sub_cancel, Nat.div_one] at E
  rw [E,term_product N j (by omega) hle]
  simp only [signedInvSquare, Nat.cast_add, Nat.cast_one, pow_succ (-1 : ℚ) j]
  have H : (j : ℚ)+1 ≠0 := by positivity
  field_simp [H]

lemma unit_contribution {N r : ℕ} (hN : p^r ∣ N) (hr : 0 < r)
    (hp2 : ¬ p ∣ 2) (hodd : Odd p) :
    D p (3*r) (∑ k ∈ U p N, binomTerm N k) := by
  obtain ⟨a,ha⟩ := hN
  have HA : D p r (N : ℚ) := by
    rw [ha]
    push_cast
    exact (D.ppow (p:=p) r).mul0 (D.nat a)
  have E : (∑ k ∈ U p N, binomTerm N k) = -((N : ℚ)^2) * unitLayer p N 0 := by
    rw [unitLayer, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : 0 < k := Nat.pos_of_ne_zero fun e => (mem_U.mp hk).2 (e ▸ dvd_zero p)
    simpa only [pow_zero] using binomTerm_cut N k hk0 (mem_U.mp hk).1.le
  rw [E]
  exact ((HA.pow 2).neg.mul (unit_layer_bound ⟨a,ha⟩ hr hp2 hodd (Nat.zero_le _))).le (by omega)

end LtsJacobsthal




open scoped BigOperators
open Finset
open A241023ValuationBlocks

namespace LtsJacobsthal

variable {p : ℕ} [hp : Fact p.Prime]

def unitProduct (p N k : ℕ) : ℚ :=
  ∏ j ∈ U p k, (1 - (N : ℚ)^2 / (j : ℚ)^2)

lemma D.prod_linear_error {ι : Type*} (S : Finset ι) (f : ι → ℚ) (e : ℕ)
    (hf : ∀ i ∈ S, D p e (f i)) :
    D p (2*e) ((∏ i ∈ S, (1+f i))-1-∑ i ∈ S, f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simpa using D.zero (p:=p) (2*e)
  | @insert a S ha ih =>
    have H := ih fun i hi => hf i (mem_insert_of_mem hi)
    have A := hf a (mem_insert_self ..)
    have P := D.prod_one_add (p:=p) S f e fun i hi => hf i (mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have E : (1+f a)*(∏ i ∈ S, (1+f i))-1-(f a+∑ i ∈ S, f i) =
        ((∏ i ∈ S, (1+f i))-1-∑ i ∈ S, f i) + f a*((∏ i ∈ S, (1+f i))-1) := by ring
    rw [E]
    exact H.add ((A.mul P).le (by omega))

lemma unit_product_error {N k r : ℕ} (hN : p^r ∣ N) :
    D p (4*r) (unitProduct p N k - 1 + (N : ℚ)^2 * ∑ j ∈ U p k, invSquare j) := by
  obtain ⟨a,ha⟩ := hN
  have HN : D p r (N : ℚ) := by
    rw [ha]
    push_cast
    exact (D.ppow (p:=p) r).mul0 (D.nat a)
  have H := D.prod_linear_error (p:=p) (U p k) (fun j => -((N : ℚ)^2 * invSquare j)) (2*r)
    (by intro j hj
        exact ((HN.pow 2).mul0 ((D.inv (mem_U.mp hj).2).pow0 2)).neg.le (by omega))
  simp only [Finset.sum_neg_distrib, ← Finset.mul_sum, sub_neg_eq_add] at H
  have E : unitProduct p N k =
      ∏ j ∈ U p k, (1 + -((N : ℚ)^2 * invSquare j)) := by
    unfold unitProduct
    refine Finset.prod_congr rfl fun j _ => ?_
    simp only [invSquare, sub_eq_add_neg, div_eq_mul_inv, inv_pow]
  rw [E]
  exact H.le (by omega)

omit hp in
lemma p_mul_pow_parity (hodd : Odd p) (m : ℕ) : (-1 : ℚ)^(p*m)=(-1 : ℚ)^m := by
  rw [pow_mul,hodd.neg_one_pow]

lemma binomTerm_multiple (M m : ℕ) (hm : 0 < m) (hle : m ≤ M) (hodd : Odd p) :
    binomTerm (p*M) (p*m) = binomTerm M m * unitProduct p (p*M) (p*m) := by
  have H := layer_split p 0 (p*M) (p*m)
  simp only [Nat.zero_add,pow_zero,pow_one] at H
  have HU : layerSet p 0 (p*m) = U p (p*m) := by simp [layerSet,U]
  rw [HU] at H
  change cutProduct (p*M) 1 (p*m) = cutProduct (p*M) p (p*m) * unitProduct p (p*M) (p*m) at H
  have hp0 : 0 < p := hp.out.pos
  have hm0 : 0 < p*m := Nat.mul_pos hp0 hm
  have hidx : (p*m-1)/p = m-1 := by
    apply Nat.div_eq_of_lt_le
    · have h := Nat.mul_le_mul_right p (show m-1 ≤ m from Nat.sub_le ..)
      have e : (m-1)*p+p=m*p := by
        calc
          _ = (m-1+1)*p := by ring
          _ = _ := by rw [Nat.sub_add_cancel (by omega)]
      rw [Nat.mul_comm p m]
      omega
    · rw [Nat.sub_add_cancel (by omega : 1 ≤ m),Nat.mul_comm m p]
      omega
  have Hcut : cutProduct (p*M) p (p*m) = cutProduct M 1 m := by
    rw [cut_reindex M p (p*m) hp0 hm0, hidx]
    simpa using (cut_reindex M 1 m (by decide) hm).symm
  rw [Hcut] at H
  rw [binomTerm_cut (p*M) (p*m) hm0 (Nat.mul_le_mul_left p hle),
    binomTerm_cut M m hm hle, H]
  simp only [signedInvSquare,p_mul_pow_parity hodd]
  push_cast
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.out.ne_zero
  have hmq : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  field_simp [hpq,hmq]

lemma local_binom_term {M m s v : ℕ} (hm : 0 < m) (hle : m ≤ M)
    (hM : p^s ∣ M) (hdiv : p^v ∣ m) (hnd : ¬ p^(v+1) ∣ m) :
    D p (2*(s-v)) (binomTerm M m) := by
  by_cases hv : v ≤ s
  · have Hcut := cut_integral hM hm hle (Nat.zero_le s)
    rw [pow_zero] at Hcut
    have H := ((local_ratio hM hv hdiv hnd).pow 2).mul0 ((D.sign m).mul0 Hcut)
    convert H.neg.le (by omega : 2*(s-v) ≤ (s-v)*2) using 1
    rw [binomTerm_cut M m hm hle]
    unfold signedInvSquare
    rw [div_eq_mul_inv]
    ring
  · have hz : s-v=0 := by omega
    rw [hz, Nat.mul_zero]
    unfold binomTerm
    exact (D.nat _).mul0 (D.nat _)

lemma multiple_pair_bound {M m r : ℕ} (hm : 0 < m) (hle : m ≤ M) (hr : 0<r)
    (hN : p^r ∣ p*M) (hp2 : ¬ p ∣ 2) (hp3 : ¬ p ∣ 3) (hodd : Odd p) :
    D p (3*r) (binomTerm (p*M) (p*m)-binomTerm M m) := by
  obtain ⟨v,u,hu,huv⟩ := Nat.exists_eq_pow_mul_and_not_dvd hm.ne' p hp.out.one_lt.ne'
  have hv : p^v ∣ m := ⟨u,huv⟩
  have hn : ¬ p^(v+1) ∣ m := by
    intro hd
    apply hu
    apply Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.out.pos v)
    rwa [← pow_succ,← huv]
  have hM : p^(r-1) ∣ M := by
    apply Nat.dvd_of_mul_dvd_mul_left hp.out.pos
    rwa [← pow_succ',Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have he : p*m = u*p^(v+1) := by rw [huv,pow_succ]; ring
  have HS : D p (v+1) (∑ j ∈ U p (p*m), invSquare j) := by
    rw [he]
    exact unsigned_inv_sq_total hp2 hp3 (Nat.succ_pos v) u
  obtain ⟨a,ha⟩ := hN
  have HA : D p r ((p*M : ℕ) : ℚ) := by
    rw [ha]
    push_cast
    exact (D.ppow (p:=p) r).mul0 (D.nat a)
  have HB := local_binom_term hm hle hM hv hn
  have HC := (HA.pow 2).mul HS
  have HD := unit_product_error (k:=p*m) (show p^r ∣ p*M from ⟨a,ha⟩)
  have E : binomTerm (p*M) (p*m)-binomTerm M m =
      binomTerm M m * (unitProduct p (p*M) (p*m)-1) := by
    rw [binomTerm_multiple M m hm hle hodd]
    ring
  rw [E]
  have H1 := (HB.mul HD).le (show 3*r ≤ 2*(r-1-v)+4*r by omega)
  have H2 := (HB.mul HC).le (show 3*r ≤ 2*(r-1-v)+(r*2+(v+1)) by omega)
  convert H1.sub H2 using 1
  ring

end LtsJacobsthal




open scoped BigOperators
open Finset
open A241023ValuationBlocks

namespace LtsJacobsthal

variable {p : ℕ} [hp : Fact p.Prime]

lemma D.dvd {e : ℕ} {z : ℤ} (h : D p e (z : ℚ)) : (p : ℤ) ^ e ∣ z := by
  obtain ⟨a, b, hb, H⟩ := h
  have E : z * (b : ℤ) = (p : ℤ) ^ e * a := by exact_mod_cast H
  have hc : IsCoprime ((p : ℤ)^e) (b : ℤ) := by
    exact_mod_cast ((hp.out.coprime_iff_not_dvd.mpr hb).pow_left e).isCoprime
  exact hc.dvd_of_dvd_mul_right ⟨a,E⟩

omit hp in
lemma upper_units (M : ℕ) : U p (p*M+1) = U p (p*M) := by
  ext j
  simp only [mem_U]
  constructor
  · intro ⟨hj,hn⟩
    refine ⟨?_,hn⟩
    by_contra ht
    have E : j=p*M := by omega
    exact hn (E ▸ dvd_mul_right p M)
  · omega

lemma sum_multiples (f : ℕ → ℚ) (M : ℕ) :
    (∑ j ∈ (Finset.range (p*M+1)).filter (p ∣ ·), f j) =
       ∑ j ∈ Finset.range (M+1), f (p*j) := by
  refine Finset.sum_nbij' (· / p) (p * ·) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    have h := Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have H := Nat.div_le_div_right (show j ≤ p*M by omega) (c:=p)
    rw [Nat.mul_div_cancel_left M hp.out.pos] at H
    exact Finset.mem_range.mpr (by omega)
  · intro j hj
    have h := Finset.mem_range.mp hj
    have H := Nat.mul_le_mul_left p (show j ≤ M by omega)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),dvd_mul_right p j⟩
  · exact fun j hj => Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2
  · exact fun j _ => Nat.mul_div_cancel_left j hp.out.pos
  · exact fun j hj => congrArg f (Nat.mul_div_cancel' (Finset.mem_filter.mp hj).2).symm

lemma whole_sum_split (f : ℕ → ℚ) (M : ℕ) :
    (∑ j ∈ Finset.range (p*M+1), f j) =
      (∑ j ∈ U p (p*M),f j)+(∑ j ∈ Finset.range (M+1), f (p*j)) := by
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (p*M+1)) (p ∣ ·) f,
    sum_multiples]
  change _ + (∑ j ∈ U p (p*M+1), f j) = _
  rw [upper_units,add_comm]

lemma a_as_sum (N : ℕ) (hN : 0 < N) : (OMA.S_oeis_a241023.a N : ℚ) =
    2 * ∑ k ∈ Finset.range (N+1), binomTerm N k := by
  have E : ∀ M, (OMA.S_oeis_a241023.D M : ℚ) = cDelannoy M := by
    intro M
    unfold OMA.S_oeis_a241023.D cDelannoy dTerm
    push_cast
    rfl
  have H := adjacent_sum N hN
  obtain ⟨n,rfl⟩ : ∃ n, N=n+1 := ⟨N-1, by omega⟩
  simpa only [OMA.S_oeis_a241023.a,Int.cast_add,Nat.add_sub_cancel,E] using H

lemma main_local {M r : ℕ} (hm : 0 < M) (hr : 0 < r)
    (hN : p^r ∣ p*M) (hp2 : ¬ p ∣ 2) (hp3 : ¬ p ∣ 3) (hodd : Odd p) :
    D p (3*r) ((OMA.S_oeis_a241023.a (p*M) : ℚ) - OMA.S_oeis_a241023.a M) := by
  rw [a_as_sum _ (Nat.mul_pos hp.out.pos hm), a_as_sum _ hm, ← mul_sub, whole_sum_split]
  apply D.mul0' (D.nat 2)
  rw [add_sub_assoc, ← Finset.sum_sub_distrib]
  apply (unit_contribution hN hr hp2 hodd).add
  apply D.sum
  intro m hmR
  by_cases hm0 : m=0
  · subst m
    simpa [binomTerm] using D.zero (p:=p) (3*r)
  exact multiple_pair_bound (Nat.pos_of_ne_zero hm0) (by have := Finset.mem_range.mp hmR; omega)
    hr hN hp2 hp3 hodd

end LtsJacobsthal

theorem OMA.solution : type_of% @OMA.S_oeis_a241023.main := by
  intro p n r hp h5 hn hr
  let _ : Fact p.Prime := ⟨hp⟩
  let M := n*p^(r-1)
  have HM : 0 < M := Nat.mul_pos hn (pow_pos hp.pos _)
  have E : p*M = n*p^r := by
    dsimp [M]
    calc
      _ = n*(p^(r-1)*p) := by ring
      _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ r)]
  have H := LtsJacobsthal.main_local HM hr (by rw [E]; exact dvd_mul_left _ _)
    (fun h => by have := Nat.le_of_dvd (by decide : 0<2) h; omega)
    (fun h => by have := Nat.le_of_dvd (by decide : 0<3) h; omega)
    (hp.odd_of_ne_two (by omega))
  rw [E] at H
  have D := LtsJacobsthal.D.dvd (z:=OMA.S_oeis_a241023.a (n*p^r) - OMA.S_oeis_a241023.a M)
    (by simpa only [Int.cast_sub] using H)
  exact Int.modEq_iff_dvd.mpr (by simpa only [neg_sub] using (dvd_neg.mpr D))

