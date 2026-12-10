import OMAStatements.S_mo_360017
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.LinearCombination

open OMA.S_mo_360017
open BigOperators

namespace OMA.P_mo_360017

variable {R : Type} [CommRing R] {g : Nat}

lemma om_skew (u v : SurfaceH1 R g) : omega u v = -omega v u := by
  unfold omega
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma om_self (u : SurfaceH1 R g) : omega u u = 0 := by
  simp [omega, mul_comm]

def omL (v : SurfaceH1 R g) : SurfaceH1 R g →ₗ[R] R where
  toFun u := omega u v
  map_add' u w := by
    unfold omega
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    change (_ + _) * _ - (_ + _) * _ = _
    ring
  map_smul' c u := by
    unfold omega
    change (∑ i : Fin g, ((c * (u i).1) * (v i).2 - (c * (u i).2) * (v i).1)) = c * _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def omR (v : SurfaceH1 R g) : SurfaceH1 R g →ₗ[R] R := -omL v

lemma omR_apply (v u : SurfaceH1 R g) : omR v u = omega v u := by
  change -omega u v = omega v u
  exact (om_skew v u).symm

lemma omL_apply (v u : SurfaceH1 R g) : omL v u = omega u v := rfl

lemma lc_eq {k : Nat} (c : Fin k → R) (v : Fin k → SurfaceH1 R g) :
    h1LinComb c v = Fintype.linearCombination R v c := by
  funext i
  apply Prod.ext <;> simp [h1LinComb, Fintype.linearCombination_apply, Finset.sum_apply,
    Prod.fst_sum, Prod.snd_sum]

lemma afst (i j : Fin g) : (basisA (R := R) i j).1 = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [basisA, h]

lemma asnd (i j : Fin g) : (basisA (R := R) i j).2 = 0 := by
  by_cases h : j = i <;> simp [basisA, h]

lemma bfst (i j : Fin g) : (basisB (R := R) i j).1 = 0 := by
  by_cases h : j = i <;> simp [basisB, h]

lemma bsnd (i j : Fin g) : (basisB (R := R) i j).2 = if j = i then 1 else 0 := by
  by_cases h : j = i <;> simp [basisB, h]

lemma coord_expand (u : SurfaceH1 R g) :
    u = ∑ i : Fin g, ((u i).1 • basisA i + (u i).2 • basisB i) := by
  funext j
  apply Prod.ext <;> simp [Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, afst, asnd, bfst, bsnd, mul_ite]

def badEval (hg : 2 ≤ g) (i : Fin g) (u : SurfaceH1 R g) : R :=
  match hi : i.val with
  | 0 => (u ⟨0, by omega⟩).1
  | 1 => (u ⟨0, by omega⟩).2
  | n + 2 => (u ⟨n + 1, by have := i.isLt; omega⟩).1

lemma bad_eval (hg : 2 ≤ g) (i j : Fin g) :
    badEval hg i (badHalfBasis (R := R) hg j) = if i = j then 1 else 0 := by
  obtain ⟨i, hi⟩ := i
  obtain ⟨j, hj⟩ := j
  rcases i with _ | _ | i <;> rcases j with _ | _ | j <;>
    simp [badEval, badHalfBasis, afst, asnd, bfst, bsnd, Fin.ext_iff]

lemma bad_lc {c : Fin g → R} (hg : 2 ≤ g) (h : h1LinComb c (badHalfBasis hg) = 0)
    (i : Fin g) : c i = 0 := by
  have eq := congrArg (badEval hg i) h
  have ev : badEval hg i (h1LinComb c (badHalfBasis hg)) =
      ∑ j : Fin g, c j * badEval hg i (badHalfBasis hg j) := by
    obtain ⟨i, hi⟩ := i
    rcases i with _ | _ | i <;> rfl
  have ez : badEval hg i (0 : SurfaceH1 R g) = 0 := by
    obtain ⟨i, hi⟩ := i
    rcases i with _ | _ | i <;> rfl
  rw [ev, ez] at eq
  simpa [bad_eval, mul_ite] using eq

lemma extend {F : Type} [Field F] (v : Fin g → SurfaceH1 F g)
    (hv : ∀ c : Fin g → F, h1LinComb c v = (fun _ => (0, 0)) → ∀ i : Fin g, c i = 0)
    (hi : ∀ i j : Fin g, omega (v i) (v j) = 0) :
    ∃ w : Fin g → SurfaceH1 F g,
      (∀ i j : Fin g, omega (w i) (w j) = 0) ∧
      (∀ i j : Fin g, omega (v i) (w j) = if i = j then 1 else 0) ∧
      (∀ u : SurfaceH1 F g, ∃ a b : Fin g → F,
        u = h1Add (h1LinComb a v) (h1LinComb b w)) := by
  classical
  let C := Fintype.linearCombination F v
  have hC : Function.Injective C := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro c hc
    exact funext (hv c (by rw [lc_eq]; exact hc))
  obtain ⟨L, hL⟩ := C.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hC)
  let z : Fin g → SurfaceH1 F g := fun j i => (-L (basisB i) j, L (basisA i) j)
  have hz0 (u : SurfaceH1 F g) (j : Fin g) : omega u (z j) = L u j := by
    conv_rhs => rw [coord_expand u]
    simp only [map_sum, map_add, map_smul, Finset.sum_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, omega, z, Prod.fst, Prod.snd]
    apply Finset.sum_congr rfl
    intro i _
    ring
  have hz (i j : Fin g) : omega (v i) (z j) = if i = j then 1 else 0 := by
    rw [hz0]
    have e := LinearMap.congr_fun hL (Pi.single i (1 : F))
    simp [C, Fintype.linearCombination_apply_single] at e
    rw [e]
    simp [Pi.single_apply, eq_comm]
  let t : Fin g → Fin g → F := fun i j => if i < j then omega (z i) (z j) else 0
  let w : Fin g → SurfaceH1 F g := fun j => z j + Fintype.linearCombination F v (fun i => t i j)
  have vlin (i : Fin g) (a : Fin g → F) : omR (v i) (C a) = 0 := by
    simp [C, Fintype.linearCombination_apply, map_sum, omR_apply, hi]
  have zlin (i : Fin g) (a : Fin g → F) : omR (z i) (C a) = -a i := by
    simp [C, Fintype.linearCombination_apply, map_sum, omR_apply, om_skew (z i), hz, mul_ite, eq_comm]
  have vlinL (i : Fin g) (a : Fin g → F) : omL (v i) (C a) = 0 := by
    simpa [omL_apply, omR_apply, om_skew (C a)] using vlin i a
  have zlinL (i : Fin g) (a : Fin g → F) : omL (z i) (C a) = a i := by
    simp [C, Fintype.linearCombination_apply, map_sum, omL_apply, hz, mul_ite, eq_comm]
  have vvlin (a b : Fin g → F) : omL (C b) (C a) = 0 := by
    change omL (C b) (∑ i, a i • v i) = 0
    simp only [map_sum, map_smul, omL_apply, ← omR_apply, vlin, smul_zero, Finset.sum_const_zero]
  have hwv (i j : Fin g) : omega (v i) (w j) = if i = j then 1 else 0 := by
    rw [← omR_apply]
    change omR (v i) (z j + C _) = _
    rw [map_add, vlin, add_zero, omR_apply, hz]
  have hww (i j : Fin g) : omega (w i) (w j) = 0 := by
    rw [← omL_apply]
    change omL (w j) (z i + C _) = 0
    rw [map_add, omL_apply, omL_apply, ← omR_apply (z i), ← omR_apply (C _)]
    change omR (z i) (z j + C _) + omR (C _) (z j + C _) = 0
    rw [map_add, map_add, zlin, omR_apply, omR_apply, omR_apply]
    change omega (z i) (z j) + -t i j +
      (omega (C fun k => t k i) (z j) + omega (C fun k => t k i) (C fun k => t k j)) = 0
    rw [show omega (C fun k => t k i) (z j) = t j i from zlinL j _,
      show omega (C fun k => t k i) (C fun k => t k j) = 0 from vvlin _ _, add_zero]
    rcases lt_trichotomy i j with h | h | h
    · simp [t, h, not_lt_of_ge h.le]
    · subst j
      simp [t, om_self]
    · simp [t, h, not_lt_of_ge h.le, om_skew (z i) (z j)]
  let D := Fintype.linearCombination F w
  let B : ((Fin g → F) × (Fin g → F)) →ₗ[F] SurfaceH1 F g :=
    C.comp (LinearMap.fst F _ _) + D.comp (LinearMap.snd F _ _)
  have hB : Function.Injective B := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    rintro ⟨a,b⟩ hab
    change C a + D b = 0 at hab
    have hb (i : Fin g) : b i = 0 := by
      have e := congrArg (omR (v i)) hab
      rw [map_add, vlin, zero_add, map_zero] at e
      simpa [D, Fintype.linearCombination_apply, map_sum, omR_apply, hwv, mul_ite, eq_comm] using e
    have hb0 : b = 0 := funext hb
    subst b
    rw [map_zero, add_zero] at hab
    have ha : a = 0 := hC (hab.trans (map_zero C).symm)
    simp [ha]
  have hd : Module.finrank F ((Fin g → F) × (Fin g → F)) =
      Module.finrank F (SurfaceH1 F g) := by
    simp [Module.finrank_prod, Module.finrank_pi, Module.finrank_pi_fintype, Nat.mul_comm, Nat.mul_two]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hB
  refine ⟨w, hww, hwv, fun u => ?_⟩
  obtain ⟨⟨a,b⟩, hab⟩ := hs u
  refine ⟨a,b,?_⟩
  rw [lc_eq, lc_eq]
  exact hab.symm

end OMA.P_mo_360017

open OMA.P_mo_360017

theorem OMA.solution : type_of% @OMA.S_mo_360017.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro R _ g u v
    exact ⟨om_self u, om_skew u v, by funext i; simp [sympJ, h1Smul]⟩
  · intro R _ g X a b
    rw [X.pl_duality, X.exact_im_ker, X.pl_zero_right]
  · intro F _ u v _ hv
    obtain ⟨c, hc⟩ := hv
    rw [hc]
    change omega u (c • u) = 0
    rw [← omR_apply, map_smul, omR_apply, om_self, smul_zero]
  · intro R _ g hg
    refine ⟨fun _ c h i => bad_lc hg h i, ?_⟩
    intro hn X hx
    obtain ⟨a,ha⟩ := hx ⟨0, by omega⟩
    obtain ⟨b,hb⟩ := hx ⟨1, by omega⟩
    have e := X.pl_duality a (X.bdry b)
    rw [X.exact_im_ker, X.pl_zero_right, ha, hb] at e
    apply hn
    simpa [badHalfBasis, omega, afst, asnd, bfst, bsnd, mul_ite] using e
  · intro R _ g
    refine ⟨{
      H1X := Fin g → R
      H2rel := Fin g → R
      bdry := fun a i => (a i, 0)
      incl := fun u i => (u i).2
      zeroX := 0
      addX := (· + ·)
      smulX := (· • ·)
      incl_add := by intros; rfl
      incl_smul := by intros; rfl
      exact_im_ker := by intros; rfl
      plPairing := fun a b => ∑ i, a i * b i
      pl_zero_right := by intro a; simp
      pl_duality := by intros; simp [omega]
    }, ?_⟩
    intro i
    refine ⟨fun j => if j = i then 1 else 0, ?_⟩
    funext j
    by_cases h : j = i <;> simp [basisA, h]
  · exact fun F _ g v => extend v
