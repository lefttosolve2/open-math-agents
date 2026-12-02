import OMAReductions.R_Bugeaud01_problem_10_2_R1
import Mathlib

/-!
Finite-width Hankel recurrence criterion: auxiliary support propagation.
The intended application is the registered Bugeaud01.problem_10_2.R1.H1,
whose reduction is by @Cameron-Lyons. Classical background: Kronecker's
Hankel criterion, Bugeaud (2012), Appendix F, Theorems F.2--F.3.
-/

namespace HankelRecurrence
open Filter

def hankel {K : Type*} (u : ℕ → K) (d n : ℕ) : Matrix (Fin d) (Fin d) K :=
  fun i j => u (n + i.val + j.val)

def determinant {K : Type*} [CommRing K] (u : ℕ → K) (d n : ℕ) : K :=
  (hankel u d n).det

/-- Forward-closed zeros yield either an eventually zero or eventually
nonzero sequence. -/
theorem eventually_zero_or_nonzero {K : Type*} [Zero K] (f : ℕ → K)
    (h : ∀ᶠ n in atTop, f n = 0 → f (n+1) = 0) :
    (∀ᶠ n in atTop, f n = 0) ∨ (∀ᶠ n in atTop, f n ≠ 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp h
  by_cases hz : ∀ᶠ n in atTop, f n = 0
  · exact Or.inl hz
  · right
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro n hn hfn
    apply hz
    refine eventually_atTop.mpr ⟨n, ?_⟩
    intro m hm
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction j with
    | zero => simpa using hfn
    | succ j ih => exact hN (n+j) (by omega) (ih (by omega))

end HankelRecurrence

namespace HankelRecurrence
open Matrix

/-- If the leading minor is nonsingular, a vector annihilated by the first
rows is determined by its final coordinate. -/
theorem zero_of_top {K : Type*} [CommRing K] [IsDomain K] {d : ℕ}
    (A : Matrix (Fin (d+1)) (Fin (d+1)) K)
    (hA : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (v : Fin (d+1) → K) (hlast : v (Fin.last d) = 0)
    (htop : ∀ i : Fin d, (A *ᵥ v) i.castSucc = 0) : v = 0 := by
  have hz : A.submatrix Fin.castSucc Fin.castSucc *ᵥ (fun j => v j.castSucc) = 0 := by
    funext i
    have hi := htop i
    simpa only [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hlast,
      mul_zero, add_zero, Matrix.submatrix_apply, Pi.zero_apply] using hi
  have hz' := Matrix.eq_zero_of_mulVec_eq_zero hA hz
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · exact hlast
  · exact congrFun hz' j

/-- A singular square matrix with a nonsingular leading minor has a
one-dimensional kernel; any top-row solution
also annihilates the final row. -/
theorem annihilate_last {K : Type*} [CommRing K] [IsDomain K] {d : ℕ}
    (A : Matrix (Fin (d+1)) (Fin (d+1)) K) (hdet : A.det = 0)
    (hA : (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0)
    (c : Fin (d+1) → K)
    (htop : ∀ i : Fin d, (A *ᵥ c) i.castSucc = 0) : A *ᵥ c = 0 := by
  obtain ⟨z, hz, hAz⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr hdet
  have hztop : ∀ i : Fin d, (A *ᵥ z) i.castSucc = 0 := by
    intro i
    exact congrFun hAz i.castSucc
  have hzl : z (Fin.last d) ≠ 0 := by
    intro h
    exact hz (zero_of_top A hA z h hztop)
  let w := z (Fin.last d) • c - c (Fin.last d) • z
  have hw : w = 0 := by
    apply zero_of_top A hA w
    · simp only [w, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · intro i
      simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul, htop i, hztop i, mul_zero, sub_zero]
  have hwA : A *ᵥ w = 0 := by rw [hw, Matrix.mulVec_zero]
  simp only [w, Matrix.mulVec_sub, Matrix.mulVec_smul, hAz, smul_zero, sub_zero] at hwA
  funext i
  have hi := congrFun hwA i
  exact (mul_eq_zero.mp hi).resolve_left hzl

end HankelRecurrence

namespace HankelRecurrence
open Matrix

/-- A singular matrix with invertible off-diagonal corners has an invertible leading corner.
Only one adjugate column is needed, so no general condensation identity is required. -/
theorem leading_minor_ne_zero {K : Type*} [CommRing K] [IsDomain K] {d : ℕ} (hd : 0 < d)
    (A : Matrix (Fin (d + 1)) (Fin (d + 1)) K) (hA : A.det = 0)
    (hTR : (A.submatrix Fin.castSucc Fin.succ).det ≠ 0)
    (hBL : (A.submatrix Fin.succ Fin.castSucc).det ≠ 0) :
    (A.submatrix Fin.castSucc Fin.castSucc).det ≠ 0 := by
  intro hTL
  let v : Fin (d + 1) → K := fun i => A.adjugate i (Fin.last d)
  have hvlast : v (Fin.last d) = 0 := by
    simp [v, Matrix.adjugate_fin_succ_eq_det_submatrix, hTL]
  have hv : A.mulVec v = 0 := by
    ext i
    have hi := congrFun (congrFun (Matrix.mul_adjugate A) i) (Fin.last d)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, v, hA] using hi
  let B := A.submatrix Fin.succ Fin.castSucc
  have hb : B.mulVec (fun i => v i.castSucc) = 0 := by
    ext i
    have hi := congrFun hv i.succ
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_castSucc, hvlast, B] using hi
  have hz : (fun i : Fin d => v i.castSucc) = 0 :=
    Matrix.eq_zero_of_mulVec_eq_zero hBL hb
  have hvzero : v 0 = 0 := by
    have hi := congrFun hz (⟨0, hd⟩ : Fin d)
    simpa using hi
  have hcof : v 0 = (-1 : K) ^ d * (A.submatrix Fin.castSucc Fin.succ).det := by
    simp [v, Matrix.adjugate_fin_succ_eq_det_submatrix]
  rw [hcof] at hvzero
  exact (mul_ne_zero (pow_ne_zero _ (by simp)) hTR) hvzero

/-- Vanishing of a leading Hankel minor propagates one step whenever the next-size minor vanishes. -/
theorem zero_next {K : Type*} [CommRing K] [IsDomain K] (u : ℕ → K) (d n : ℕ)
    (houter : determinant u (d + 1) n = 0) (hzero : determinant u d n = 0) :
    determinant u d (n + 1) = 0 := by
  by_cases hd : d = 0
  · subst d
    simp [determinant] at hzero
  · by_contra hnext
    have hTR : ((hankel u (d + 1) n).submatrix Fin.castSucc Fin.succ) =
        hankel u d (n + 1) := by
      ext i j
      simp only [hankel, Matrix.submatrix_apply, Fin.val_castSucc, Fin.val_succ]
      congr 1; omega
    have hBL : ((hankel u (d + 1) n).submatrix Fin.succ Fin.castSucc) =
        hankel u d (n + 1) := by
      ext i j
      simp only [hankel, Matrix.submatrix_apply, Fin.val_castSucc, Fin.val_succ]
      congr 1; omega
    have hTL : ((hankel u (d + 1) n).submatrix Fin.castSucc Fin.castSucc) =
        hankel u d n := by rfl
    have hh := leading_minor_ne_zero (Nat.pos_of_ne_zero hd) (hankel u (d + 1) n)
      houter (by simpa only [hTR, determinant] using hnext) (by simpa only [hBL, determinant] using hnext)
    exact hh (by simpa only [hTL, determinant] using hzero)

end HankelRecurrence

namespace HankelRecurrence
open Matrix Filter

@[simp] theorem hankel_leading {K : Type*} (u : ℕ → K) (d n : ℕ) :
    (hankel u (d+1) n).submatrix Fin.castSucc Fin.castSucc = hankel u d n := by
  rfl

theorem recurrent_of_nonsingular_tail (u : ℕ → ℤ) (d N : ℕ)
    (hzero : ∀ n, N ≤ n → determinant u (d+1) n = 0)
    (hnz : ∀ n, N ≤ n → determinant u d n ≠ 0) :
    ∃ c : Fin (d+1) → ℤ, c ≠ 0 ∧
      ∀ n, N ≤ n → ∑ j : Fin (d+1), c j * u (n+j.val) = 0 := by
  obtain ⟨c, hc, hAc⟩ := (Matrix.exists_mulVec_eq_zero_iff).mpr (hzero N le_rfl)
  have hall : ∀ k, hankel u (d+1) (N+k) *ᵥ c = 0 := by
    intro k
    induction k with
    | zero => simpa using hAc
    | succ k ih =>
      apply annihilate_last (hankel u (d+1) (N+(k+1)))
        (hzero _ (by omega)) (hnz _ (by omega)) c
      intro i
      have hi := congrFun ih i.succ
      change (∑ j : Fin (d+1), u (N+(k+1)+i.val+j.val) * c j) = 0
      change (∑ j : Fin (d+1), u (N+k+(i.val+1)+j.val) * c j) = 0 at hi
      simpa only [show N+(k+1)+i.val = N+k+(i.val+1) by omega] using hi
  refine ⟨c, hc, ?_⟩
  intro n hn
  have h := congrFun (hall (n-N)) (0 : Fin (d+1))
  simpa [Matrix.mulVec, dotProduct, hankel, Nat.add_sub_of_le hn, mul_comm] using h

end HankelRecurrence

namespace HankelRecurrence
open Filter

/-- Vanishing fixed-width Hankel determinants eventually impose an integer
linear recurrence of at most that width. -/
theorem recurrence_of_eventual_zero (u : ℕ → ℤ) : ∀ d : ℕ,
    (∀ᶠ n in atTop, determinant u d n = 0) →
    ∃ c : Fin d → ℤ, c ≠ 0 ∧
      ∀ᶠ n in atTop, ∑ j : Fin d, c j * u (n+j.val) = 0 := by
  intro d
  induction d with
  | zero =>
    intro hz
    obtain ⟨n, hn⟩ := hz.exists
    simp [determinant] at hn
  | succ d ih =>
    intro hz
    have step : ∀ᶠ n in atTop, determinant u d n = 0 → determinant u d (n+1) = 0 :=
      hz.mono fun n hn => zero_next u d n hn
    rcases eventually_zero_or_nonzero (determinant u d) step with hsmall | hnonzero
    · obtain ⟨c, hc, hrec⟩ := ih hsmall
      refine ⟨Fin.snoc c 0, ?_, ?_⟩
      · intro heq
        apply hc
        funext j
        simpa using congrFun heq j.castSucc
      · filter_upwards [hrec] with n hn
        simpa [Fin.sum_univ_castSucc] using hn
    · obtain ⟨N, hN⟩ := eventually_atTop.mp (hz.and hnonzero)
      obtain ⟨c, hc, hrec⟩ := recurrent_of_nonsingular_tail u d N
        (fun n hn => (hN n hn).1) (fun n hn => (hN n hn).2)
      exact ⟨c, hc, eventually_atTop.mpr ⟨N, hrec⟩⟩

end HankelRecurrence

namespace HankelRecurrence
open Filter

theorem integer_recurrence (u : ℕ → ℤ) (d : ℕ)
    (hz : ∀ᶠ n in atTop, determinant u d n = 0) :
    ∃ c : ℕ → ℤ, (∃ k ∈ Finset.range d, c k ≠ 0) ∧
      ∀ᶠ n in atTop, ∑ k ∈ Finset.range d, c k * u (n+k) = 0 := by
  obtain ⟨c, hc, hrec⟩ := recurrence_of_eventual_zero u d hz
  let c' : ℕ → ℤ := fun j => if hj : j < d then c ⟨j,hj⟩ else 0
  have hex : ∃ j, c j ≠ 0 := by
    by_contra! h
    apply hc
    funext j
    exact h j
  obtain ⟨j, hj⟩ := hex
  refine ⟨c', ⟨j.val, Finset.mem_range.mpr j.isLt, ?_⟩, ?_⟩
  · simpa [c', j.isLt] using hj
  · filter_upwards [hrec] with n hn
    rw [← Fin.sum_univ_eq_sum_range]
    simpa [c'] using hn

end HankelRecurrence

/-
Fixed-width Hankel criterion for Bugeaud01.problem_10_2.R1.H1.
Reduction and analytic application: @Cameron-Lyons, PR #174315,
https://github.com/lefttosolve2/open-math-agents/blob/487a2f368741f4cfd25986b6241ce5b51a0f4bf6/reductions/Bugeaud01.problem_10_2.R1.lean

Classical background: Kronecker's Hankel recurrence criterion and rational
coefficient descent; see Y. Bugeaud, Distribution Modulo One and Diophantine
Approximation (2012), Appendix F, Theorems F.2--F.3, printed pp.254--255:
https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf
Those statements concern increasing determinant size. Here the needed
fixed-width, moving-window criterion is proved directly by finite integer
linear algebra, adjugate zero propagation, and induction on the width.
Formal proof: OpenAI Codex and @follperson.
-/

theorem OMA.solution : OMA.R_Bugeaud01_problem_10_2_R1.H1 := by
  intro u d _ hz
  exact HankelRecurrence.integer_recurrence u (d+1) hz
