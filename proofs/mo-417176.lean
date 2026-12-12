import OMAStatements.S_mo_417176
import Mathlib

open Matrix OMA.S_mo_417176
open scoped Kronecker

namespace OMA

lemma su_add {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} (hA : IsSu A) (hB : IsSu B) :
    IsSu (A + B) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_add, hA.1, hB.1, neg_add]
  · rw [trace_add, hA.2, hB.2, add_zero]

lemma su_smul {ι : Type} [Fintype ι] (r : ℝ) {A : Matrix ι ι ℂ} (hA : IsSu A) :
    IsSu ((r:ℂ) • A) := by
  refine ⟨?_, ?_⟩
  · rw [conjTranspose_smul, hA.1]; simp
  · rw [trace_smul, hA.2, smul_zero]

lemma su_zero {ι : Type} [Fintype ι] : IsSu (0 : Matrix ι ι ℂ) := ⟨by simp, by simp⟩

lemma su_comm {ι : Type} [Fintype ι] {A B : Matrix ι ι ℂ} (hA : IsSu A) (hB : IsSu B) :
    IsSu (matComm A B) := by
  refine ⟨?_, ?_⟩
  · unfold matComm
    rw [conjTranspose_sub, conjTranspose_mul, conjTranspose_mul, hA.1, hB.1]; noncomm_ring
  · unfold matComm; rw [trace_sub, trace_mul_comm]; simp

lemma su_lie (ι : Type) [Fintype ι] : IsRealLieSubalgebraSu (IsSu (ι := ι)) :=
  ⟨fun _ h => h, su_zero, fun _ _ => su_add, fun r _ => su_smul r, fun _ _ => su_comm⟩

lemma diag_eq {ι : Type} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (h : ∀ i j, i ≠ j → A i j = 0) : A = diagonal (fun i => A i i) := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp
  · simp [diagonal_apply_ne _ hij, h i j hij]

lemma cartan_comm {ι : Type} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}
    (hA : IsCartanSu A) (hB : IsCartanSu B) : matComm A B = 0 := by
  unfold matComm
  rw [diag_eq hA.2, diag_eq hB.2, diagonal_mul_diagonal, diagonal_mul_diagonal]
  rw [show (fun i => B i i * A i i) = fun i => A i i * B i i from funext fun i => mul_comm _ _,
    sub_self]

lemma cartan_lie (ι : Type) [Fintype ι] [DecidableEq ι] :
    IsRealLieSubalgebraSu (IsCartanSu (ι := ι)) := by
  refine ⟨fun _ h => h.1, ⟨su_zero, fun i j _ => rfl⟩, ?_, ?_, ?_⟩
  · intro A B hA hB; exact ⟨su_add hA.1 hB.1, fun i j h => by simp [hA.2 i j h, hB.2 i j h]⟩
  · intro r A hA; exact ⟨su_smul r hA.1, fun i j h => by simp [hA.2 i j h]⟩
  · intro A B hA hB; rw [cartan_comm hA hB]; exact ⟨su_zero, fun i j _ => rfl⟩

lemma cartan_max {ι : Type} [Fintype ι] [DecidableEq ι] (B : Matrix ι ι ℂ) (hB : IsSu B)
    (h : ∀ A : Matrix ι ι ℂ, IsCartanSu A → matComm A B = 0) : IsCartanSu B := by
  refine ⟨hB, fun i j hij => ?_⟩
  let d : ι → ℂ := Pi.single i Complex.I - Pi.single j Complex.I
  have hA : IsCartanSu (diagonal d) := by
    refine ⟨⟨?_, ?_⟩, fun k l hkl => diagonal_apply_ne _ hkl⟩
    · rw [diagonal_conjTranspose]
      ext k l
      by_cases hkl : k = l
      · subst hkl
        simp only [diagonal_apply_eq, neg_apply, Pi.star_apply, d, Pi.sub_apply]
        by_cases hki : k = i
        · subst hki; simp [Pi.single_apply, hij]
        · by_cases hkj : k = j
          · subst hkj; simp [Pi.single_apply, hki]
          · simp [Pi.single_apply, hki, hkj]
      · simp [diagonal_apply_ne _ hkl]
    · rw [trace_diagonal]; simp [d, Finset.sum_sub_distrib]
  have := congrFun (congrFun (h _ hA) i) j
  simp [matComm, diagonal_mul, mul_diagonal, d, Pi.single_apply, hij, Ne.symm hij] at this
  have h2 : (2 * Complex.I) * B i j = 0 := by linear_combination this
  rcases mul_eq_zero.1 h2 with h3 | h3
  · simp at h3
  · exact h3

lemma so_lie (ι : Type) [Fintype ι] : IsRealLieSubalgebraSu (IsSo (ι := ι)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro A hA
    have hent : ∀ i j, A j i = -A i j := fun i j => by
      have := congrFun (congrFun hA.1 i) j; simpa using this
    have hst : ∀ i j, star (A i j) = A i j := fun i j =>
      Complex.ext (by simp) (by simp [hA.2 i j])
    refine ⟨?_, ?_⟩
    · ext i j; rw [conjTranspose_apply, hst, hent]; rfl
    · have h0 : ∀ i, A i i = 0 := fun i => by
        have := hent i i; linear_combination this / 2
      simp [trace, h0]
  · exact ⟨by simp, fun i j => by simp⟩
  · intro A B hA hB
    exact ⟨by rw [transpose_add, hA.1, hB.1, neg_add], fun i j => by simp [hA.2 i j, hB.2 i j]⟩
  · intro r A hA; exact ⟨by rw [transpose_smul, hA.1, smul_neg], fun i j => by simp [hA.2 i j]⟩
  · intro A B hA hB
    refine ⟨?_, fun i j => ?_⟩
    · unfold matComm; rw [transpose_sub, transpose_mul, transpose_mul, hA.1, hB.1]; noncomm_ring
    · simp [matComm, Matrix.mul_apply, Complex.im_sum, hA.2, hB.2]


lemma real_core (a b c d e f r s : ℝ)
    (hind : ∀ r s : ℝ, r*a + s*d = 0 → r*b + s*e = 0 → r*c + s*f = 0 → r = 0 ∧ s = 0)
    (h1 : b*f - c*e = r*a + s*d) (h2 : c*d - a*f = r*b + s*e) (h3 : a*e - b*d = r*c + s*f) :
    False := by
  have hr : r*(a^2+b^2+c^2) + s*(a*d+b*e+c*f) = 0 := by linear_combination -(a*h1+b*h2+c*h3)
  have hs : r*(a*d+b*e+c*f) + s*(d^2+e^2+f^2) = 0 := by linear_combination -(d*h1+e*h2+f*h3)
  by_cases hu : a^2+b^2+c^2 = 0
  · have ha : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    subst ha hb hc
    have := hind 1 0 (by ring) (by ring) (by ring)
    norm_num at this
  · have hx : b*f - c*e = 0 ∧ c*d - a*f = 0 ∧ a*e - b*d = 0 := by
      have hDe : (a^2+b^2+c^2)*(d^2+e^2+f^2) - (a*d+b*e+c*f)^2
          = (b*f-c*e)^2 + (c*d-a*f)^2 + (a*e-b*d)^2 := by ring
      by_cases hD : (a^2+b^2+c^2)*(d^2+e^2+f^2) - (a*d+b*e+c*f)^2 = 0
      · rw [hDe] at hD
        refine ⟨?_, ?_, ?_⟩ <;>
          nlinarith [sq_nonneg (b*f-c*e), sq_nonneg (c*d-a*f), sq_nonneg (a*e-b*d)]
      · have hrD : r * ((a^2+b^2+c^2)*(d^2+e^2+f^2) - (a*d+b*e+c*f)^2) = 0 := by
          linear_combination (d^2+e^2+f^2)*hr - (a*d+b*e+c*f)*hs
        have hsD : s * ((a^2+b^2+c^2)*(d^2+e^2+f^2) - (a*d+b*e+c*f)^2) = 0 := by
          linear_combination (a^2+b^2+c^2)*hs - (a*d+b*e+c*f)*hr
        have hr0 : r = 0 := (mul_eq_zero.1 hrD).resolve_right hD
        have hs0 : s = 0 := (mul_eq_zero.1 hsD).resolve_right hD
        subst hr0 hs0
        refine ⟨?_, ?_, ?_⟩ <;> linarith
    obtain ⟨x1, x2, x3⟩ := hx
    have := hind (a*d+b*e+c*f) (-(a^2+b^2+c^2)) (by linear_combination b*x3 - c*x2)
      (by linear_combination c*x1 - a*x3) (by linear_combination a*x2 - b*x1)
    exact hu (by linarith [this.2])

lemma su2_facts {A : Matrix (Fin 2) (Fin 2) ℂ} (hA : IsSu A) :
    (A 0 0).re = 0 ∧ (A 1 1).re = 0 ∧ (A 1 1).im = -(A 0 0).im ∧
      (A 1 0).re = -(A 0 1).re ∧ (A 1 0).im = (A 0 1).im := by
  have e00 := congrFun (congrFun hA.1 0) 0
  have e11 := congrFun (congrFun hA.1 1) 1
  have e10 := congrFun (congrFun hA.1 1) 0
  have tr := hA.2
  simp [trace, Fin.sum_univ_two, Complex.ext_iff] at tr
  simp [conjTranspose_apply, Complex.ext_iff] at e00 e11 e10
  refine ⟨by linarith, by linarith, by linarith, by linarith, by linarith⟩

lemma part2 : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ, IsSu A → IsSu B →
      (∀ r s : ℝ, (r : ℂ) • A + (s : ℂ) • B = 0 → r = 0 ∧ s = 0) →
      ∀ r s : ℝ, matComm A B ≠ (r : ℂ) • A + (s : ℂ) • B := by
  intro A B hA hB hind r s hc
  obtain ⟨a1, a2, a3, a4, a5⟩ := su2_facts hA
  obtain ⟨b1, b2, b3, b4, b5⟩ := su2_facts hB
  have h00 := congrFun (congrFun hc 0) 0
  have h01 := congrFun (congrFun hc 0) 1
  simp [matComm, Matrix.mul_apply, Fin.sum_univ_two, Complex.ext_iff] at h00 h01
  simp only [a1, a2, a3, a4, a5, b1, b2, b3, b4, b5] at h00 h01
  apply real_core (A 0 0).im (A 0 1).re (A 0 1).im (B 0 0).im (B 0 1).re (B 0 1).im (r/2) (s/2)
  · intro r' s' e1 e2 e3
    apply hind r' s'
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Complex.ext_iff, a1, a2, a3, a4, a5, b1, b2, b3, b4, b5]
    all_goals (try refine ⟨?_, ?_⟩)
    all_goals first
      | linear_combination e1
      | linear_combination e2
      | linear_combination e3
      | linear_combination -e1
      | linear_combination -e2
      | linear_combination -e3
  · linear_combination h00.2 / 2
  · linear_combination h01.1 / 2
  · linear_combination h01.2 / 2

section K
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

lemma kl_def (A : Matrix ι ι ℂ) : kronLeft (κ := κ) A = A ⊗ₖ (1 : Matrix κ κ ℂ) := rfl
lemma kr_def (B : Matrix κ κ ℂ) : kronRight (ι := ι) B = (1 : Matrix ι ι ℂ) ⊗ₖ B := rfl

lemma neg_kron' {m n : Type} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]
lemma kron_neg' {m n : Type} (A : Matrix m m ℂ) (B : Matrix n n ℂ) :
    A ⊗ₖ (-B) = -(A ⊗ₖ B) := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]
lemma sub_kron' {m n : Type} (A A' : Matrix m m ℂ) (B : Matrix n n ℂ) :
    (A - A') ⊗ₖ B = A ⊗ₖ B - A' ⊗ₖ B := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply, sub_mul]
lemma kron_sub' {m n : Type} (A : Matrix m m ℂ) (B B' : Matrix n n ℂ) :
    A ⊗ₖ (B - B') = A ⊗ₖ B - A ⊗ₖ B' := by
  ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply, mul_sub]

lemma kl_su {A : Matrix ι ι ℂ} (hA : IsSu A) : IsSu (kronLeft (κ := κ) A) := by
  rw [kl_def]; refine ⟨?_, ?_⟩
  · rw [conjTranspose_kronecker, hA.1, conjTranspose_one, neg_kron']
  · rw [trace_kronecker, hA.2, zero_mul]
lemma kr_su {B : Matrix κ κ ℂ} (hB : IsSu B) : IsSu (kronRight (ι := ι) B) := by
  rw [kr_def]; refine ⟨?_, ?_⟩
  · rw [conjTranspose_kronecker, hB.1, conjTranspose_one, kron_neg']
  · rw [trace_kronecker, hB.2, mul_zero]

lemma kl_comm (A₁ A₂ : Matrix ι ι ℂ) :
    kronLeft (κ := κ) (matComm A₁ A₂) = matComm (kronLeft A₁) (kronLeft A₂) := by
  simp only [kl_def, matComm, ← mul_kronecker_mul, mul_one, sub_kron']
lemma kr_comm (B₁ B₂ : Matrix κ κ ℂ) :
    kronRight (ι := ι) (matComm B₁ B₂) = matComm (kronRight B₁) (kronRight B₂) := by
  simp only [kr_def, matComm, ← mul_kronecker_mul, mul_one, kron_sub']

lemma kl_inj [Nonempty κ] : Function.Injective (kronLeft (ι := ι) (κ := κ)) := by
  intro A A' h; ext i j
  obtain ⟨k⟩ := ‹Nonempty κ›
  have := congrFun (congrFun h (i, k)) (j, k)
  simpa [kronLeft] using this
lemma kr_inj [Nonempty ι] : Function.Injective (kronRight (ι := ι) (κ := κ)) := by
  intro B B' h; ext k l
  obtain ⟨i⟩ := ‹Nonempty ι›
  have := congrFun (congrFun h (i, k)) (i, l)
  simpa [kronRight] using this

lemma klr_comm (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    matComm (kronLeft A) (kronRight B) = 0 := by
  rw [kl_def, kr_def, matComm, ← mul_kronecker_mul, ← mul_kronecker_mul]; simp

lemma klr_inter [Nonempty ι] [Nonempty κ] (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ)
    (hA : IsSu A) (hB : IsSu B) (h : kronLeft A = kronRight B) : A = 0 ∧ B = 0 := by
  have e : ∀ i j k l, A i j * (1 : Matrix κ κ ℂ) k l = (1 : Matrix ι ι ℂ) i j * B k l :=
    fun i j k l => congrFun (congrFun h (i, k)) (j, l)
  obtain ⟨i0⟩ := ‹Nonempty ι›
  obtain ⟨k0⟩ := ‹Nonempty κ›
  have hdiag : ∀ i k, A i i = B k k := fun i k => by simpa using e i i k k
  have hB0 : ∀ k, B k k = 0 := by
    intro k
    have := hA.2
    simp only [trace, diag] at this
    rw [Finset.sum_congr rfl (fun i _ => hdiag i k)] at this
    simpa [Fintype.card_ne_zero] using this
  refine ⟨?_, ?_⟩
  · ext i j
    by_cases hij : i = j
    · subst hij; simp [hdiag i k0, hB0]
    · have := e i j k0 k0; simpa [hij] using this
  · ext k l
    by_cases hkl : k = l
    · subst hkl; simp [hB0]
    · have := e i0 i0 k l; simp [hkl] at this; exact this.symm

lemma sum_lie : IsRealLieSubalgebraSu (fun M : Matrix (ι × κ) (ι × κ) ℂ =>
    ∃ (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ), IsSu A ∧ IsSu B ∧ M = kronLeft A + kronRight B) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨A, B, hA, hB, rfl⟩; exact su_add (kl_su hA) (kr_su hB)
  · exact ⟨0, 0, su_zero, su_zero, by rw [kl_def, kr_def, zero_kronecker, kronecker_zero, add_zero]⟩
  · rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
    exact ⟨A + A', B + B', su_add hA hA', su_add hB hB', by
      simp only [kl_def, kr_def, add_kronecker, kronecker_add]; abel⟩
  · rintro r _ ⟨A, B, hA, hB, rfl⟩
    exact ⟨(r:ℂ) • A, (r:ℂ) • B, su_smul r hA, su_smul r hB, by
      simp only [kl_def, kr_def, smul_kronecker, kronecker_smul, smul_add]⟩
  · rintro _ _ ⟨A, B, hA, hB, rfl⟩ ⟨A', B', hA', hB', rfl⟩
    refine ⟨matComm A A', matComm B B', su_comm hA hA', su_comm hB hB', ?_⟩
    have c1 := klr_comm A B'
    have c2 := klr_comm A' B
    rw [kl_comm, kr_comm]
    unfold matComm at c1 c2 ⊢
    rw [sub_eq_zero] at c1 c2
    simp only [add_mul, mul_add]
    rw [c1, c2]; abel

end K

end OMA

theorem OMA.solution : type_of% @OMA.S_mo_417176.main := by
  refine ⟨fun ι _ _ => ⟨OMA.su_lie ι, OMA.cartan_lie ι, fun A B => OMA.cartan_comm,
    OMA.cartan_max, OMA.so_lie ι⟩, OMA.part2, ?_⟩
  intro ι κ _ _ _ _ _ _
  exact ⟨fun A => OMA.kl_su, fun B => OMA.kr_su, OMA.kl_comm, OMA.kr_comm, OMA.kl_inj,
    OMA.kr_inj, OMA.klr_comm, OMA.klr_inter, OMA.sum_lie⟩
