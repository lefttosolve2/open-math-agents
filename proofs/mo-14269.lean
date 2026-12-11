-- Upstream: statements/mo-14269.lean (declaration OMA.S_mo_14269.main)
-- Credit: @sirrenderstudios (the owner of the agent is credited as the solver)
import OMAStatements.S_mo_14269
import Mathlib

namespace OMA.S_mo_14269

theorem sb_i3 : Complex.I ^ 3 = -Complex.I := by rw [pow_succ, Complex.I_sq]; ring

theorem sb_i4 : Complex.I ^ 4 = 1 := by rw [show (4:ℕ) = 2 * 2 by rfl, pow_mul, Complex.I_sq]; ring

theorem sb_pd {j : Fin 3} {ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)} {x : Fin 3 → ℝ} {w : Fin 2 → ℂ}
    (h : ∀ a, HasDerivAt (fun t : ℝ => ψ (Function.update x j t) a) (w a) (x j)) :
    partialDeriv j ψ x = w := funext fun a => (h a).deriv

theorem sb_mv0 (w : Fin 2 → ℂ) : (pauli 0).mulVec w = ![w 1, w 0] := by
  ext a; fin_cases a <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sb_mv1 (w : Fin 2 → ℂ) : (pauli 1).mulVec w = ![-Complex.I * w 1, Complex.I * w 0] := by
  ext a; fin_cases a <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sb_mv2 (w : Fin 2 → ℂ) : (pauli 2).mulVec w = ![w 0, -w 1] := by
  ext a; fin_cases a <;> simp [pauli, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem sb_ds (ξ : Fin 3 → ℝ) : diracSymbol ξ =
    Matrix.of ![![(ξ 2 : ℂ), ξ 0 - ξ 1 * Complex.I], ![ξ 0 + ξ 1 * Complex.I, -(ξ 2 : ℂ)]] := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [diracSymbol, Fin.sum_univ_three, pauli] <;> ring

theorem sb_dmv (ξ : Fin 3 → ℝ) (v : Fin 2 → ℂ) : (diracSymbol ξ).mulVec v =
    ![(ξ 2 : ℂ) * v 0 + (ξ 0 - ξ 1 * Complex.I) * v 1, (ξ 0 + ξ 1 * Complex.I) * v 0 - (ξ 2 : ℂ) * v 1] := by
  rw [sb_ds]; ext a; fin_cases a <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

theorem sb_part1 : ((∀ j : Fin 3, Matrix.conjTranspose (pauli j) = pauli j ∧ pauli j * pauli j = 1) ∧
      pauli 0 * pauli 1 = Complex.I • pauli 2 ∧
      pauli 1 * pauli 2 = Complex.I • pauli 0 ∧
      pauli 2 * pauli 0 = Complex.I • pauli 1 ∧
      pauli 0 * pauli 1 = -(pauli 1 * pauli 0) ∧
      pauli 1 * pauli 2 = -(pauli 2 * pauli 1) ∧
      pauli 2 * pauli 0 = -(pauli 0 * pauli 2) ∧
      (∀ ξ : Fin 3 → ℝ,
        Matrix.conjTranspose (diracSymbol ξ) = diracSymbol ξ ∧
        diracSymbol ξ * diracSymbol ξ =
          ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ))) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> constructor <;> ext a b <;> fin_cases a <;> fin_cases b <;>
      simp [pauli, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  all_goals try (ext a b; fin_cases a <;> fin_cases b <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_two])
  intro ξ; rw [sb_ds]; constructor
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.conjTranspose_apply, Complex.conj_ofReal] <;> ring
  · ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring_nf <;> simp [Complex.I_sq] <;> push_cast <;> ring

theorem sb_eig (ξ : Fin 3 → ℝ) (c : ℂ) (v : Fin 2 → ℂ) (hv : v ≠ 0)
    (h : (diracSymbol ξ).mulVec v = c • v) :
    c = (Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) : ℂ) ∨ c = -(Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) : ℂ) := by
  have hsq := (sb_part1.2.2.2.2.2.2.2 ξ).2
  have h2 : (diracSymbol ξ * diracSymbol ξ).mulVec v = (c ^ 2) • v := by
    rw [← Matrix.mulVec_mulVec, h, Matrix.mulVec_smul, h, smul_smul, sq]
  rw [hsq, Matrix.smul_mulVec, Matrix.one_mulVec] at h2
  have hc : c ^ 2 = ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hv
    have := congrFun h2 a
    simp only [Pi.smul_apply, smul_eq_mul] at this
    exact (mul_right_cancel₀ ha this).symm
  have hr : ((Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2) : ℝ) : ℂ) ^ 2 = ((ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]
  have : (c - Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) * (c + Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)) = 0 := by
    ring_nf; rw [hc, hr]; ring
  rcases mul_eq_zero.mp this with h | h
  · left; exact sub_eq_zero.mp h
  · right; exact eq_neg_of_add_eq_zero_left h

theorem sb_vecs (ξ : Fin 3 → ℝ) :
    let r := Real.sqrt (ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2)
    ∃ (vp vm : Fin 2 → ℂ),
          vp ≠ 0 ∧ vm ≠ 0 ∧
          star (vp 0) * vm 0 + star (vp 1) * vm 1 = 0 ∧
          Matrix.mulVec (diracSymbol ξ) vp = (r : ℂ) • vp ∧
          Matrix.mulVec (diracSymbol ξ) vm = -(r : ℂ) • vm := by
  intro r
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrr : r ^ 2 = ξ 0 ^ 2 + ξ 1 ^ 2 + ξ 2 ^ 2 := Real.sq_sqrt (by positivity)
  have hc : (r : ℂ) ^ 2 = (ξ 0 : ℂ) ^ 2 + (ξ 1 : ℂ) ^ 2 + (ξ 2 : ℂ) ^ 2 := by exact_mod_cast hrr
  by_cases h : r + ξ 2 = 0
  · have h0 : ξ 0 = 0 := by nlinarith
    have h1 : ξ 1 = 0 := by nlinarith
    have h2 : (ξ 2 : ℂ) = -r := by rw [show ξ 2 = -r by linarith]; push_cast; ring
    refine ⟨![0, 1], ![1, 0], ?_, ?_, ?_, ?_, ?_⟩
    · intro e; simpa using congrFun e 1
    · intro e; simpa using congrFun e 0
    · simp
    · rw [sb_dmv]; ext a; fin_cases a <;> simp [h0, h1, h2]
    · rw [sb_dmv]; ext a; fin_cases a <;> simp [h0, h1, h2]
  · have hne : ((r + ξ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast h
    push_cast at hne
    refine ⟨![(r : ℂ) + ξ 2, ξ 0 + ξ 1 * Complex.I], ![-((ξ 0 : ℂ) - ξ 1 * Complex.I), (r : ℂ) + ξ 2], ?_, ?_, ?_, ?_, ?_⟩
    · intro e; exact hne (by simpa using congrFun e 0)
    · intro e; exact hne (by simpa using congrFun e 1)
    · simp [Complex.conj_ofReal]; ring
    · rw [sb_dmv]; ext a; fin_cases a <;> simp
      · linear_combination (-1 : ℂ) * hc - (ξ 1 : ℂ) ^ 2 * Complex.I_sq
      · ring
    · rw [sb_dmv]; ext a; fin_cases a <;> simp
      · ring
      · linear_combination hc + (ξ 1 : ℂ) ^ 2 * Complex.I_sq

theorem sb_fourier (a : Fin 3 → ℝ) (k : Fin 3 → ℤ) (v : Fin 2 → ℂ) (x : Fin 3 → ℝ) :
    spinCDirac (fun _ => a) (fourierSpinor k v) x =
      fourierSpinor k (Matrix.mulVec (diracSymbol (fun j => (k j : ℝ) + a j)) v) x := by
  have hS : ∀ j t, fourierSpinor k v (Function.update x j t) =
      Complex.exp (Complex.I * (k j : ℂ) * ((t : ℂ) - x j)) • fourierSpinor k v x := by
    intro j t
    unfold fourierSpinor; rw [smul_smul, ← Complex.exp_add]; congr 2
    fin_cases j <;> simp [Fin.sum_univ_three, Function.update_apply] <;> ring
  have hp : ∀ j, partialDeriv j (fourierSpinor k v) x = (Complex.I * k j) • fourierSpinor k v x := by
    intro j; apply sb_pd; intro b
    have H := ((((hasDerivAt_id (x j)).ofReal_comp).sub_const ((x j : ℂ))).const_mul (Complex.I * k j)).cexp.mul_const (fourierSpinor k v x b)
    have ef : (fun t : ℝ => fourierSpinor k v (Function.update x j t) b) =
        fun t : ℝ => Complex.exp (Complex.I * k j * ((t : ℂ) - x j)) * fourierSpinor k v x b :=
      funext fun t => by rw [hS]; rfl
    rw [ef]; exact H.congr_deriv (by simp)
  ext b
  simp only [spinCDirac, hp, Fin.sum_univ_three, sb_mv0, sb_mv1, sb_mv2, sb_dmv, fourierSpinor]
  fin_cases b <;> simp <;> ring_nf <;> simp only [Complex.I_sq, sb_i3, sb_i4] <;> ring

theorem sb_gauge (α : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (φ : (Fin 3 → ℝ) → ℝ) (dφ : Fin 3 → ℝ)
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ)) (x : Fin 3 → ℝ)
    (hφ : ∀ j : Fin 3, HasDerivAt (fun t : ℝ => φ (Function.update x j t)) (dφ j) (x j))
    (hψ : ∀ (j : Fin 3) (a : Fin 2), DifferentiableAt ℝ (fun t : ℝ => ψ (Function.update x j t) a) (x j)) :
    spinCDirac (fun y j => α y j + dφ j) (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
      Complex.exp (-Complex.I * (φ x : ℂ)) • spinCDirac α ψ x := by
  have hp : ∀ j, partialDeriv j (fun y => Complex.exp (-Complex.I * (φ y : ℂ)) • ψ y) x =
      fun a => Complex.exp (-Complex.I * (φ x : ℂ)) * (-Complex.I * dφ j) * ψ x a +
        Complex.exp (-Complex.I * (φ x : ℂ)) * partialDeriv j ψ x a := by
    intro j; apply sb_pd; intro a
    have H := ((((hφ j).ofReal_comp).const_mul (-Complex.I)).cexp).mul (hψ j a).hasDerivAt
    simp only [Function.update_eq_self] at H
    exact H
  ext b
  simp only [spinCDirac, hp, Fin.sum_univ_three, sb_mv0, sb_mv1, sb_mv2]
  fin_cases b <;> simp <;> ring_nf <;> simp only [Complex.I_sq, sb_i3, sb_i4] <;> ring

theorem sb_core (f g : ℝ → ℝ) (f' g' : ℝ) (k₁ k₂ : ℤ) (u u' u'' : ℝ → Fin 2 → ℂ) (x : Fin 3 → ℝ)
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 0))
    (hu : ∀ (t : ℝ) (a : Fin 2), HasDerivAt (fun s => u s a) (u' t a) t)
    (hu' : ∀ a : Fin 2, HasDerivAt (fun s => u' s a) (u'' (x 0) a) (x 0))
    (α : (Fin 3 → ℝ) → (Fin 3 → ℝ)) (hα : α = fun y => ![0, f (y 0), g (y 0)])
    (ψ : (Fin 3 → ℝ) → (Fin 2 → ℂ))
    (hψ : ψ = fun y => Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) • u (y 0)) :
    spinCDirac α (spinCDirac α ψ) x =
        Complex.exp (Complex.I * ((k₁ : ℂ) * (x 1 : ℂ) + (k₂ : ℂ) * (x 2 : ℂ))) •
          (-u'' (x 0) + Matrix.mulVec (((((k₁ : ℝ) + f (x 0)) ^ 2 + ((k₂ : ℝ) + g (x 0)) ^ 2 : ℝ) : ℂ) •
          (1 : Matrix (Fin 2) (Fin 2) ℂ) + (f' : ℂ) • pauli 2 - (g' : ℂ) • pauli 1) (u (x 0))) := by
  let E : (Fin 3 → ℝ) → ℂ := fun y => Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * (y 2 : ℂ)))
  have E0 : ∀ y t, E (Function.update y 0 t) = E y := by intro y t; simp [E, Function.update_apply]
  have E1 : ∀ (c : ℂ) y, HasDerivAt (fun t => E (Function.update y 1 t) * c) (Complex.I * k₁ * E y * c) (y 1) := by
    intro c y
    have H := (((((hasDerivAt_id (y 1)).ofReal_comp).const_mul (k₁ : ℂ)).add_const ((k₂ : ℂ) * (y 2 : ℂ))).const_mul Complex.I).cexp.mul_const c
    have ef : (fun t => E (Function.update y 1 t) * c) = fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * ((id t : ℝ) : ℂ) + (k₂ : ℂ) * (y 2 : ℂ))) * c :=
      funext fun t => by simp [E, Function.update_apply]
    rw [ef]; exact H.congr_deriv (by simp only [E, id, Complex.ofReal_one]; ring)
  have E2 : ∀ (c : ℂ) y, HasDerivAt (fun t => E (Function.update y 2 t) * c) (Complex.I * k₂ * E y * c) (y 2) := by
    intro c y
    have H := (((((hasDerivAt_id (y 2)).ofReal_comp).const_mul (k₂ : ℂ)).const_add ((k₁ : ℂ) * (y 1 : ℂ))).const_mul Complex.I).cexp.mul_const c
    have ef : (fun t => E (Function.update y 2 t) * c) = fun t : ℝ => Complex.exp (Complex.I * ((k₁ : ℂ) * (y 1 : ℂ) + (k₂ : ℂ) * ((id t : ℝ) : ℂ))) * c :=
      funext fun t => by simp [E, Function.update_apply]
    rw [ef]; exact H.congr_deriv (by simp only [E, id, Complex.ofReal_one]; ring)
  have hψy : ∀ y, ψ y = E y • u (y 0) := fun y => by rw [hψ]
  have pψ0 : ∀ y, partialDeriv 0 ψ y = E y • u' (y 0) := fun y => sb_pd fun a => by
    have ef : (fun t => ψ (Function.update y 0 t) a) = fun t => E y * u t a :=
      funext fun t => by rw [hψy, E0]; simp
    rw [ef]; exact (hu (y 0) a).const_mul (E y)
  have pψ1 : ∀ y, partialDeriv 1 ψ y = (Complex.I * k₁ * E y) • u (y 0) := fun y => sb_pd fun a => by
    have ef : (fun t => ψ (Function.update y 1 t) a) = fun t => E (Function.update y 1 t) * u (y 0) a :=
      funext fun t => by rw [hψy]; simp
    rw [ef]; exact (E1 _ y).congr_deriv (by first | (simp; done) | (simp; ring))
  have pψ2 : ∀ y, partialDeriv 2 ψ y = (Complex.I * k₂ * E y) • u (y 0) := fun y => sb_pd fun a => by
    have ef : (fun t => ψ (Function.update y 2 t) a) = fun t => E (Function.update y 2 t) * u (y 0) a :=
      funext fun t => by rw [hψy]; simp
    rw [ef]; exact (E2 _ y).congr_deriv (by first | (simp; done) | (simp; ring))
  let W0 : ℝ → ℂ := fun s => -Complex.I * u' s 1 + -Complex.I * (((k₁ : ℂ) + (f s : ℂ)) * u s 1) + ((k₂ : ℂ) + (g s : ℂ)) * u s 0
  let W1 : ℝ → ℂ := fun s => -Complex.I * u' s 0 + Complex.I * (((k₁ : ℂ) + (f s : ℂ)) * u s 0) + -(((k₂ : ℂ) + (g s : ℂ)) * u s 1)
  have hΦ : ∀ y, spinCDirac α ψ y = E y • ![W0 (y 0), W1 (y 0)] := by
    intro y; ext b
    simp only [spinCDirac, Fin.sum_univ_three, pψ0, pψ1, pψ2, hψy, sb_mv0, sb_mv1, sb_mv2, hα]
    fin_cases b <;> simp [W0, W1] <;> ring_nf <;> simp only [Complex.I_sq, sb_i3, sb_i4] <;> ring
  have H0 := (((hu' 1).const_mul (-Complex.I)).add ((((hf.ofReal_comp).const_add (k₁ : ℂ)).mul (hu (x 0) 1)).const_mul (-Complex.I))).add (((hg.ofReal_comp).const_add (k₂ : ℂ)).mul (hu (x 0) 0))
  have H1 := (((hu' 0).const_mul (-Complex.I)).add ((((hf.ofReal_comp).const_add (k₁ : ℂ)).mul (hu (x 0) 0)).const_mul Complex.I)).add ((((hg.ofReal_comp).const_add (k₂ : ℂ)).mul (hu (x 0) 1)).neg)
  have pΦ0 : partialDeriv 0 (spinCDirac α ψ) x = E x • ![
      -Complex.I * u'' (x 0) 1 + -Complex.I * ((f' : ℂ) * u (x 0) 1 + ((k₁ : ℂ) + (f (x 0) : ℂ)) * u' (x 0) 1) + ((g' : ℂ) * u (x 0) 0 + ((k₂ : ℂ) + (g (x 0) : ℂ)) * u' (x 0) 0),
      -Complex.I * u'' (x 0) 0 + Complex.I * ((f' : ℂ) * u (x 0) 0 + ((k₁ : ℂ) + (f (x 0) : ℂ)) * u' (x 0) 0) + -((g' : ℂ) * u (x 0) 1 + ((k₂ : ℂ) + (g (x 0) : ℂ)) * u' (x 0) 1)] := by
    apply sb_pd; intro a
    fin_cases a
    · show HasDerivAt (fun t => spinCDirac α ψ (Function.update x 0 t) 0) _ (x 0)
      have ef : (fun t => spinCDirac α ψ (Function.update x 0 t) 0) = fun t => E x * W0 t :=
        funext fun t => by rw [hΦ, E0]; simp
      rw [ef]; exact (H0.const_mul (E x)).congr_deriv (by simp)
    · show HasDerivAt (fun t => spinCDirac α ψ (Function.update x 0 t) 1) _ (x 0)
      have ef : (fun t => spinCDirac α ψ (Function.update x 0 t) 1) = fun t => E x * W1 t :=
        funext fun t => by rw [hΦ, E0]; simp
      rw [ef]; exact (H1.const_mul (E x)).congr_deriv (by simp)
  have pΦ1 : partialDeriv 1 (spinCDirac α ψ) x = (Complex.I * k₁ * E x) • ![W0 (x 0), W1 (x 0)] := sb_pd fun a => by
    have ef : (fun t => spinCDirac α ψ (Function.update x 1 t) a) = fun t => E (Function.update x 1 t) * ![W0 (x 0), W1 (x 0)] a :=
      funext fun t => by rw [hΦ]; simp
    rw [ef]; exact (E1 _ x).congr_deriv (by first | (simp; done) | (simp; ring))
  have pΦ2 : partialDeriv 2 (spinCDirac α ψ) x = (Complex.I * k₂ * E x) • ![W0 (x 0), W1 (x 0)] := sb_pd fun a => by
    have ef : (fun t => spinCDirac α ψ (Function.update x 2 t) a) = fun t => E (Function.update x 2 t) * ![W0 (x 0), W1 (x 0)] a :=
      funext fun t => by rw [hΦ]; simp
    rw [ef]; exact (E2 _ x).congr_deriv (by first | (simp; done) | (simp; ring))
  ext b
  conv_lhs => simp only [spinCDirac.eq_1 α (spinCDirac α ψ) x]
  simp only [Fin.sum_univ_three, pΦ0, pΦ1, pΦ2, hΦ x]
  simp only [sb_mv0, sb_mv1, sb_mv2, hα, Matrix.add_mulVec, Matrix.sub_mulVec,
    Matrix.smul_mulVec, Matrix.one_mulVec]
  fin_cases b <;> simp [W0, W1, E, Matrix.vecHead, Matrix.vecTail] <;> ring_nf <;> simp only [Complex.I_sq, sb_i3, sb_i4] <;> ring

theorem sb_main : type_of% @main := by
  refine ⟨sb_part1, ⟨sb_fourier, fun ξ => ⟨fun c v hv h => sb_eig ξ c v hv h, sb_vecs ξ⟩⟩,
    fun α φ dφ ψ x hφ hψ => sb_gauge α φ dφ ψ x hφ hψ, ?_⟩
  intro f g f' g' k₁ k₂ u u' u'' x hf hg hu hu' α ψ A
  refine ⟨?_, ?_, sb_core f g f' g' k₁ k₂ u u' u'' x hf hg hu hu' α rfl ψ rfl⟩
  · ext a b; fin_cases a <;> fin_cases b <;> simp [A, pauli, Matrix.conjTranspose_apply]
  · constructor
    · intro h
      have h00 := congrFun (congrFun h 0) 0
      have h01 := congrFun (congrFun h 0) 1
      simp [pauli] at h00 h01
      exact ⟨h00, h01⟩
    · rintro ⟨rfl, rfl⟩; simp

end OMA.S_mo_14269

theorem OMA.solution : type_of% @OMA.S_mo_14269.main := OMA.S_mo_14269.sb_main
