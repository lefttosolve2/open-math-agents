import OMAReductions.R_Erdos929_erdos_929_parts_ii_R1
import Mathlib.NumberTheory.Chebyshev

/-!
# Irredundant interval coverings above the quadratic Jacobsthal range

The quadratic theorem for the number of primes used, combined with Chebyshev's
bound, excludes any fixed multiple of the square-root cutoff for all sufficiently
long intervals. In the remaining regime only inclusion-minimal covers matter.
Each prime in such a cover has a private position, which specifies its residue.
-/
-- Credit: @magnusbjorklof

namespace OMA.R_Erdos929_erdos_929_parts_ii_R1_H2_R1

open Filter Finset

private theorem sparse_primes (A : ℕ) :
    ∀ᶠ x : ℕ in atTop, A * (Nat.primesLE x).card ≤ x := by
  have pi := tendsto_natCast_atTop_atTop.eventually
    (Chebyshev.eventually_primeCounting_le (show (0:ℝ) < 1 by norm_num))
  have logs := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    ((A:ℝ) * (Real.log 4 + 1))
  filter_upwards [pi, logs, eventually_ge_atTop 2] with x hx hlog hx2
  simp only [Function.comp_apply, Nat.floor_natCast] at hx hlog
  rw [Nat.primesLE_card_eq_primeCounting]
  have logpos : 0 < Real.log (x:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have bound : (A:ℝ) * (Nat.primeCounting x : ℝ) ≤ x := calc
    _ ≤ A * ((Real.log 4 + 1) * (x:ℝ) / Real.log x) := by gcongr
    _ ≤ _ := by
      rw [← mul_div_assoc, div_le_iff₀ logpos]
      nlinarith [mul_le_mul_of_nonneg_right hlog (show 0 ≤ (x:ℝ) by positivity)]
  exact_mod_cast bound

private theorem anchors (U : Finset ℕ) (n k : ℕ)
    (covered : ∀ i ∈ Icc 1 k, ∃ p ∈ U, p ∣ n+i) :
    ∃ (P : Finset ℕ) (a : ℕ → ℕ), P ⊆ U ∧ (∀ i ∈ Icc 1 k, ∃ p ∈ P, p ∣ n+i) ∧
      (∀ p ∈ P, a p ∈ Icc 1 k ∧ ∀ q ∈ P, p ≠ q → ¬ a p ≡ a q [MOD q]) ∧
      (∀ i ∈ Icc 1 k, ∃ p ∈ P, i ≡ a p [MOD p]) := by
  classical
  let covers := fun (S : Finset ℕ) => ∀ i ∈ Icc 1 k, ∃ p ∈ S, p ∣ n+i
  let family := U.powerset.filter covers
  have hu : U ∈ family := mem_filter.mpr ⟨mem_powerset.mpr (by rfl), covered⟩
  obtain ⟨P,hP,hmin⟩ := Finset.exists_min_image family Finset.card ⟨_,hu⟩
  obtain ⟨hsub,hcovers⟩ := mem_filter.mp hP
  have sub := mem_powerset.mp hsub
  have priv (p : ℕ) (hp : p ∈ P) : ∃ i ∈ Icc 1 k, p ∣ n+i ∧
      ∀ q ∈ P, p ≠ q → ¬ q ∣ n+i := by
    have no : ¬ covers (P.erase p) := by
      intro h
      have h' := hmin _ (mem_filter.mpr ⟨mem_powerset.mpr ((erase_subset _ _).trans sub), h⟩)
      exact (card_erase_lt_of_mem hp).not_ge h'
    change ¬ (∀ i ∈ Icc 1 k, ∃ q ∈ P.erase p, q ∣ n+i) at no
    push Not at no
    obtain ⟨i,hi,avoid⟩ := no
    obtain ⟨q,hq,dvd⟩ := hcovers i hi
    have eq : q = p := by
      by_contra ne
      exact avoid q (mem_erase.mpr ⟨ne,hq⟩) dvd
    exact ⟨i,hi,eq ▸ dvd, fun q hq h => avoid q (mem_erase.mpr ⟨h.symm,hq⟩)⟩
  let a (p : ℕ) := if hp : p ∈ P then (priv p hp).choose else 0
  have spec p (hp : p ∈ P) : a p ∈ Icc 1 k ∧ p ∣ n+a p ∧
      ∀ q ∈ P, p ≠ q → ¬ q ∣ n+a p := by
    simpa [a,hp] using (priv p hp).choose_spec
  refine ⟨P,a,sub,hcovers,?_,?_⟩
  · intro p hp
    refine ⟨(spec p hp).1, ?_⟩
    intro q hq ne same
    exact (spec p hp).2.2 q hq ne (Nat.modEq_zero_iff_dvd.mp
      ((same.add_left n).trans (Nat.modEq_zero_iff_dvd.mpr (spec q hq).2.1)))
  · intro i hi
    obtain ⟨p,hp,dvd⟩ := hcovers i hi
    exact ⟨p,hp,Nat.ModEq.add_left_cancel' n
      ((Nat.modEq_zero_iff_dvd.mpr dvd).trans (Nat.modEq_zero_iff_dvd.mpr (spec p hp).2.1).symm)⟩

/-- Finite-prime-set form of the quadratic Jacobsthal theorem (OpenAI, 2026).
Apply its uniform bound to the product of the primes of P, starting at n+1.
https://github.com/openai/math/blob/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/NumberTheory/Jacobsthal/Conclusions/QuadraticBound.lean -/
def H1 : Prop := ∃ C : ℕ, ∀ P : Finset ℕ, P.Nonempty → (∀ p ∈ P, Nat.Prime p) →
  ∀ n : ℕ, ∃ i : ℕ, 1 ≤ i ∧ i ≤ C * P.card^2 ∧ ∀ p ∈ P, ¬ p ∣ n+i

/-- A near-linear bound for long intervals covered by residue classes, each having
a private representative. Any fixed multiple of the square-root cutoff may be discarded. -/
def H2 : Prop := ∀ m : ℕ, 3 ≤ m → ∀ C : ℕ, ∃ D : ℕ, 1 ≤ D ∧ ∃ K : ℕ,
  ∀ k ≥ K, ∀ x : ℕ, D*k ≤ x^2 → ∀ (P : Finset ℕ) (a : ℕ → ℕ), P ⊆ Nat.primesLE x →
  x ∈ P → k < C * P.card^2 →
  (∀ p ∈ P, a p ∈ Icc 1 k ∧ ∀ q ∈ P, p ≠ q → ¬ a p ≡ a q [MOD q]) →
  (∀ i ∈ Icc 1 k, ∃ p ∈ P, i ≡ a p [MOD p]) → k^(m-1) ≤ x^m

theorem main : H1 → H2 → OMA.R_Erdos929_erdos_929_parts_ii_R1.H2 := by
  classical
  rintro ⟨C,jac⟩ core m hm
  obtain ⟨D,hD,K,hK⟩ := core (max 3 m) (le_max_left _ _) C
  let A := (D+1)*(C+1)
  obtain ⟨X,hX⟩ := eventually_atTop.1 (sparse_primes A)
  let Z := max X 2
  refine ⟨max (max K 2) (C*(Nat.primesLE Z).card^2), ?_⟩
  intro k hk x hx n
  by_contra! no
  have cover : ∀ i ∈ Icc 1 k, ∃ p ∈ Nat.primesLE x, p ∣ n + i := by
    intro i hi
    obtain ⟨p,hp,hle,dvd⟩ := no i (mem_Icc.mp hi).1 (mem_Icc.mp hi).2
    exact ⟨p,Nat.mem_primesLE.mpr ⟨hle,hp⟩,dvd⟩
  have hk2 : 2 ≤ k := by omega
  obtain ⟨P,a,hP,hcover,hprivate,hall⟩ := anchors _ n k cover
  obtain ⟨p,hp,_⟩ := hcover 1 (mem_Icc.mpr ⟨by omega,by omega⟩)
  have nonempty : P.Nonempty := ⟨p,hp⟩
  let y := P.max' nonempty
  have ymax : y ∈ P := P.max'_mem nonempty
  have yx := Nat.le_of_mem_primesLE (hP ymax)
  have sub : P ⊆ Nat.primesLE y := fun q hq =>
    Nat.mem_primesLE.mpr ⟨P.le_max' q hq,Nat.prime_of_mem_primesLE (hP hq)⟩
  have rank : k < C * P.card^2 := by
    obtain ⟨i,hi,upper,avoid⟩ := jac P nonempty (fun _ h => Nat.prime_of_mem_primesLE (hP h)) n
    by_contra! h
    obtain ⟨q,hq,dvd⟩ := hcover i (mem_Icc.mpr ⟨hi,upper.trans h⟩)
    exact avoid q hq dvd
  have threshold (z : ℕ) (hyz : y ≤ z) : k < C*(Nat.primesLE z).card^2 := by
    apply rank.trans_le
    gcongr
    exact sub.trans (Nat.primesLE_mono hyz)
  have hbig : X ≤ y := by
    by_contra! h
    have := threshold Z (h.le.trans (le_max_left _ _))
    omega
  have density := hX y hbig
  have hdc : D*C ≤ A^2 := by dsimp [A]; nlinarith
  have scale : D*k ≤ y^2 := calc
    _ ≤ D*(C*(Nat.primesLE y).card^2) := Nat.mul_le_mul_left _ (threshold y le_rfl).le
    _ = (D*C)*(Nat.primesLE y).card^2 := by ring
    _ ≤ A^2*(Nat.primesLE y).card^2 := Nat.mul_le_mul_right _ hdc
    _ = (A*(Nat.primesLE y).card)^2 := by ring
    _ ≤ _ := Nat.pow_le_pow_left density 2
  have kx : k ≤ x^2 := ((Nat.le_mul_of_pos_left k hD).trans scale).trans (Nat.pow_le_pow_left yx 2)
  by_cases hm3 : 3 ≤ m
  · have h := hK k (by omega) y scale P a sub ymax rank hprivate hall
    rw [max_eq_right hm3] at h
    exact hx.not_ge (h.trans (Nat.pow_le_pow_left yx m))
  · interval_cases m <;> simp_all <;> omega

end OMA.R_Erdos929_erdos_929_parts_ii_R1_H2_R1
