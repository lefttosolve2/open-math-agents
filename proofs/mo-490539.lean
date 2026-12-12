import OMAStatements.S_mo_490539
import Mathlib

/-!
# Invariant interpolation with all residue factors retained

Use one orbit product to enforce all boundary conditions and two
more to obtain an invariant pencil. Cancelling the common factor
and successively evaluating and dividing proves independence in
the full polynomial ring. In particular no general-position
hypothesis on the boundary hyperplanes is required.
-/

namespace OMA.P490539
open MvPolynomial OMA.S_mo_490539
variable {σ : Type}

lemma independentPowers (A B : MvPolynomial σ ℂ) (x : σ → ℂ)
    (ha : A ≠ 0) (hx : aeval x A = 0) (hb : aeval x B ≠ 0)
    (s : ℕ) (c : Fin (s+1) → ℂ)
    (he : (∑ i, c i • (A^i.val * B^(s-i.val))) = 0) : ∀ i, c i = 0 := by
  induction s with
  | zero =>
    intro i
    have h := congrArg (aeval x) he
    fin_cases i
    simpa using h
  | succ s ih =>
    rw [Fin.sum_univ_succ] at he
    have h0 : c 0 = 0 := by
      have h := congrArg (aeval x) he
      simp only [map_add, map_sum, map_smul, map_mul, map_pow, map_zero,
        Fin.val_zero, Fin.val_succ, hx] at h
      have hb' : eval x B ≠ 0 := by simpa using hb
      simpa [hb'] using h
    rw [h0,zero_smul,zero_add] at he
    have ht : ∑ j : Fin (s+1), c j.succ • (A ^ j.val * B ^ (s-j.val)) = 0 := by
      apply mul_left_cancel₀ ha
      rw [mul_zero, Finset.mul_sum]
      convert he using 1
      apply Finset.sum_congr rfl
      intro j _
      rw [Algebra.mul_smul_comm, Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ',mul_assoc]
    intro i
    exact Fin.cases h0 (ih (fun j => c j.succ) ht) i

lemma commonFactor {P A B : MvPolynomial σ ℂ} {x : σ → ℂ}
    (hp : P ≠ 0) (ha : A ≠ 0) (hx : aeval x A = 0) (hb : aeval x B ≠ 0) (s : ℕ) :
    LinearIndependent ℂ (fun i : Fin (s+1) => P * (A^i.val * B^(s-i.val))) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  apply independentPowers A B x ha hx hb s c
  apply mul_left_cancel₀ hp
  rw [Finset.mul_sum,mul_zero]
  simp_rw [Algebra.mul_smul_comm]
  exact h

end OMA.P490539

namespace OMA.P490539
open MvPolynomial OMA.S_mo_490539

variable {G σ : Type} [Group G] [Fintype G] (ρ : G →* (MvPolynomial σ ℂ ≃ₐ[ℂ] MvPolynomial σ ℂ))

lemma invariant (p : MvPolynomial σ ℂ) (h : ℕ) (k : G) :
    ρ k (orbit ρ p h) = orbit ρ p h := by
  unfold orbit
  rw [map_pow,map_prod]
  congr 1
  apply Fintype.prod_equiv (Equiv.mulLeft k)
  intro a
  rw [Equiv.coe_mulLeft,map_mul]
  rfl

lemma divisible (p : MvPolynomial σ ℂ) (h : ℕ) (hh : 0 < h) : p ∣ orbit ρ p h := by
  apply dvd_trans _ (dvd_pow_self _ hh.ne')
  simpa only [map_one,AlgEquiv.one_apply] using
    Finset.dvd_prod_of_mem (fun g : G => ρ g p) (Finset.mem_univ (1:G))

lemma nonzero (p : MvPolynomial σ ℂ) (hp : p ≠ 0) (h : ℕ) : orbit ρ p h ≠ 0 := by
  apply pow_ne_zero
  exact Finset.prod_ne_zero_iff.mpr (fun i _ => (map_ne_zero_iff _ (ρ i).injective).mpr hp)

lemma homogeneous (p : MvPolynomial σ ℂ) (m h : ℕ)
    (hp : ∀ g, IsHomogeneous (ρ g p) m) :
    IsHomogeneous (orbit ρ p h) (m*(Fintype.card G*h)) := by
  have hprod := IsHomogeneous.prod Finset.univ (fun g => ρ g p) (fun _ => m)
    (fun g _ => hp g)
  simpa [orbit,mul_comm, mul_left_comm,mul_assoc] using hprod.pow h

end OMA.P490539

open MvPolynomial OMA.S_mo_490539 OMA.P490539

theorem OMA.solution : type_of% @OMA.S_mo_490539.main := by
  intro G σ _ _ _ ρ P A B x r s h hh hp ha hd hx hb F
  have he : aeval x (orbit ρ A h) = 0 := by
    obtain ⟨y,hy⟩ := divisible ρ A h hh
    rw [hy,map_mul,hx,zero_mul]
  have ho : aeval x (orbit ρ B h) ≠ 0 := by
    unfold orbit
    rw [map_pow,map_prod]
    exact pow_ne_zero h (Finset.prod_ne_zero_iff.mpr (fun g _ => hb g))
  refine ⟨commonFactor (nonzero ρ P hp h) (nonzero ρ A ha h) he ho s,?_⟩
  intro i
  refine ⟨?_,dvd_mul_of_dvd_left (divisible ρ P h hh) _,?_⟩
  · have hP := homogeneous ρ P r h (fun g => (hd g).1)
    have hA := (homogeneous ρ A 1 h (fun g => (hd g).2.1)).pow i.val
    have hB := (homogeneous ρ B 1 h (fun g => (hd g).2.2)).pow (s-i.val)
    have hl := hP.mul (hA.mul hB)
    rw [← Nat.mul_add, Nat.add_sub_of_le (Nat.le_of_lt_succ i.isLt),one_mul,
      mul_comm _ s,← Nat.add_mul] at hl
    exact hl
  · intro g
    dsimp only [F]
    simp only [map_mul,map_pow,invariant]
