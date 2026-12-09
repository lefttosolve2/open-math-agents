import OMAStatements.S_mo_374240

open OMA.S_mo_374240
open MvPolynomial

namespace OMA.P_mo_374240

lemma diff_all {n k : ℕ} (I : Ideal (Jet n k)) (f g : Jet n k ≃ₐ[ℂ] Jet n k)
    (h : ∀ m, f (xJ n k m) - g (xJ n k m) ∈ I) :
    ∀ a, f a - g a ∈ I := by
  intro a
  obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective a
  let q : MvPolynomial (Fin n) ℂ →+* Jet n k := Ideal.Quotient.mk _
  change f (q p) - g (q p) ∈ I
  induction p using MvPolynomial.induction_on with
  | C c =>
    change f (algebraMap ℂ (Jet n k) c) - g (algebraMap ℂ (Jet n k) c) ∈ I
    rw [f.commutes, g.commutes, sub_self]
    exact I.zero_mem
  | add p p' hp hp' =>
    simp only [map_add]
    rw [show f (q p) + f (q p') - (g (q p) + g (q p')) =
      (f (q p) - g (q p)) + (f (q p') - g (q p')) by ring]
    exact I.add_mem hp hp'
  | mul_X p m hp =>
    simp only [map_mul]
    rw [show f (q p) * f (q (X m)) - g (q p) * g (q (X m)) =
      f (q p) * (f (q (X m)) - g (q (X m))) +
      g (q (X m)) * (f (q p) - g (q p)) by ring]
    exact I.add_mem (I.mul_mem_left _ (h m)) (I.mul_mem_left _ hp)

lemma diff_pow {R : Type*} [CommRing R] (I : Ideal R) (f : R →+* R)
    (i : ℕ) (hi : 1 ≤ i) (h : ∀ a, f a - a ∈ I ^ i) :
    ∀ d a, a ∈ I ^ (d + 1) → f a - a ∈ I ^ (i + d) := by
  have hp : ∀ a ∈ I, f a ∈ I := by
    intro a ha
    have hh : f a - a ∈ I := Ideal.pow_le_self (by omega) (h a)
    have hh' := I.add_mem hh ha
    simpa using hh'
  intro d
  induction d with
  | zero =>
    intro a ha
    simpa using h a
  | succ d ih =>
    intro a ha
    rw [pow_succ'] at ha
    refine Submodule.mul_induction_on (C := fun x => f x - x ∈ I ^ (i + (d + 1))) ha ?_ ?_
    · intro x hx y hy
      have a1 : f x * (f y - y) ∈ I ^ (i + (d + 1)) := by
        rw [show i + (d + 1) = 1 + (i + d) by omega, pow_add, pow_one]
        exact Ideal.mul_mem_mul (hp x hx) (ih y hy)
      have a2 : (f x - x) * y ∈ I ^ (i + (d + 1)) := by
        rw [pow_add]
        exact Ideal.mul_mem_mul (h x) hy
      rw [map_mul, show f x * f y - x * y =
        f x * (f y - y) + (f x - x) * y by ring]
      exact Ideal.add_mem _ a1 a2
    · intro x y hx hy
      rw [map_add, show f x + f y - (x + y) = (f x - x) + (f y - y) by ring]
      exact Ideal.add_mem _ hx hy

end OMA.P_mo_374240

open OMA.P_mo_374240

theorem OMA.solution : type_of% @OMA.S_mo_374240.main := by
  intro n k i j φ ψ hi hj hφ hψ m
  let I := mJ n k
  have hf : ∀ a, φ a - a ∈ I ^ i := by
    intro a
    simpa using diff_all (I ^ i) φ 1 (by simpa using hφ) a
  have hg : ∀ a, ψ a - a ∈ I ^ j := by
    intro a
    simpa using diff_all (I ^ j) ψ 1 (by simpa using hψ) a
  have hc : ∀ l, (φ * ψ) (xJ n k l) - (ψ * φ) (xJ n k l) ∈ I ^ (i + j - 1) := by
    intro l
    let x := xJ n k l
    have h1 : φ (ψ x - x) - (ψ x - x) ∈ I ^ (i + j - 1) := by
      have ha : ψ x - x ∈ I ^ ((j - 1) + 1) := by
        rw [show j - 1 + 1 = j by omega]
        exact hg x
      have hh := diff_pow I φ.toRingHom i hi hf (j - 1) (ψ x - x) ha
      rw [show i + (j - 1) = i + j - 1 by omega] at hh
      exact hh
    have h2 : ψ (φ x - x) - (φ x - x) ∈ I ^ (i + j - 1) := by
      have ha : φ x - x ∈ I ^ ((i - 1) + 1) := by
        rw [show i - 1 + 1 = i by omega]
        exact hf x
      have hh := diff_pow I ψ.toRingHom j hj hg (i - 1) (φ x - x) ha
      rw [show j + (i - 1) = i + j - 1 by omega] at hh
      exact hh
    change φ (ψ x) - ψ (φ x) ∈ I ^ (i + j - 1)
    rw [map_sub] at h1 h2
    convert Ideal.sub_mem _ h1 h2 using 1 <;> ring
  have h := diff_all (I ^ (i + j - 1)) (φ * ψ) (ψ * φ) hc
    ((φ⁻¹ * ψ⁻¹) (xJ n k m))
  simpa [AlgEquiv.mul_apply] using h
