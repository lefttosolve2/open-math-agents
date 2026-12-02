import OMAStatements.S_mo_314403
import Mathlib

open scoped BigOperators
open OMA.S_mo_314403

namespace Mo314403Proof

private lemma cpow_half_mul_self (r : ℝ) :
    ((r : ℂ) ^ (1 / 2 : ℂ)) * ((r : ℂ) ^ (1 / 2 : ℂ)) = (r : ℂ) := by
  by_cases hr : r = 0
  · subst hr; simp
  · rw [← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hr)]
    norm_num

private lemma Q_eq_of_I_eq {n : ℕ} {c : ℝ} {x y x' y' : Fin (n + 1) → ℝ}
    (h : I n c x y = I n c x' y') : Q n c (x - y) = Q n c (x' - y') := by
  have hmul : I n c x y * I n c x y = I n c x' y' * I n c x' y' := by rw [h]
  unfold I at hmul
  rw [cpow_half_mul_self, cpow_half_mul_self] at hmul
  exact Complex.ofReal_injective hmul

private def B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) - c ^ 2 * u (Fin.last n) * v (Fin.last n)

private lemma B_symm (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c u v = B n c v u := by
  unfold B
  congr 1
  · refine Finset.sum_congr rfl fun i _ => mul_comm _ _
  · ring

private lemma B_zero_right (n : ℕ) (c : ℝ) (u : Fin (n + 1) → ℝ) : B n c u 0 = 0 := by
  simp [B]

private lemma B_add_right (n : ℕ) (c : ℝ) (u v₁ v₂ : Fin (n + 1) → ℝ) :
    B n c u (v₁ + v₂) = B n c u v₁ + B n c u v₂ := by
  unfold B
  simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  ring

private lemma B_sub_left (n : ℕ) (c : ℝ) (u₁ u₂ v : Fin (n + 1) → ℝ) :
    B n c (u₁ - u₂) v = B n c u₁ v - B n c u₂ v := by
  unfold B
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  ring

private lemma B_add_left (n : ℕ) (c : ℝ) (u₁ u₂ v : Fin (n + 1) → ℝ) :
    B n c (u₁ + u₂) v = B n c u₁ v + B n c u₂ v := by
  unfold B
  simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

private lemma B_smul_right (n : ℕ) (c r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c u (r • v) = r * B n c u v := by
  unfold B
  simp only [Pi.smul_apply, smul_eq_mul, mul_sub]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  · ring

private lemma B_smul_left (n : ℕ) (c r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c (r • u) v = r * B n c u v := by
  rw [B_symm, B_smul_right, B_symm]

private lemma B_sum_left {ι : Type*} (s : Finset ι) (n : ℕ) (c : ℝ)
    (g : ι → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    B n c (∑ i ∈ s, g i) v = ∑ i ∈ s, B n c (g i) v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [B]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, B_add_left, ih]

private lemma two_mul_B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    2 * B n c u v = Q n c u + Q n c v - Q n c (u - v) := by
  unfold B Q
  have hsum :
      2 * ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) =
        ∑ i : Fin n, u (Fin.castSucc i) ^ 2 + ∑ i : Fin n, v (Fin.castSucc i) ^ 2 -
          ∑ i : Fin n, (u (Fin.castSucc i) - v (Fin.castSucc i)) ^ 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => by ring
  simp only [Pi.sub_apply]
  linarith

private lemma B_single_castSucc (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) (i : Fin n) :
    B n c w (Pi.single (M := fun _ => ℝ) (Fin.castSucc i) 1) = w (Fin.castSucc i) := by
  unfold B
  have hlast : Pi.single (M := fun _ => ℝ) (Fin.castSucc i) (1 : ℝ) (Fin.last n) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last i).symm _
  rw [hlast, mul_zero, sub_zero]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    have hne : Fin.castSucc j ≠ Fin.castSucc i := fun h => hji (Fin.castSucc_inj.mp h)
    rw [Pi.single_eq_of_ne (M := fun _ => ℝ) hne, mul_zero]
  · intro hi; exact absurd (Finset.mem_univ i) hi

private lemma B_single_last (n : ℕ) (c : ℝ) (w : Fin (n + 1) → ℝ) :
    B n c w (Pi.single (M := fun _ => ℝ) (Fin.last n) 1) = -(c ^ 2 * w (Fin.last n)) := by
  unfold B
  have hsum : ∑ i : Fin n, w (Fin.castSucc i) *
      Pi.single (M := fun _ => ℝ) (Fin.last n) (1 : ℝ) (Fin.castSucc i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Pi.single_eq_of_ne (M := fun _ => ℝ) (Fin.castSucc_ne_last i), mul_zero]
  rw [hsum, Pi.single_eq_same, mul_one, zero_sub]

private lemma eq_zero_of_B_eq_zero {n : ℕ} {c : ℝ} (hc : 0 < c) {w : Fin (n + 1) → ℝ}
    (hw : ∀ u, B n c w u = 0) : w = 0 := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · have h := hw (Pi.single (Fin.last n) 1)
    rw [B_single_last] at h
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 hc.ne'
    have hmul : c ^ 2 * w (Fin.last n) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hc2
  · intro i
    have h := hw (Pi.single (Fin.castSucc i) 1)
    rwa [B_single_castSucc] at h

end Mo314403Proof

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  have hQ_sub : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := fun x y =>
    Mo314403Proof.Q_eq_of_I_eq (hφ x y)
  let a : Fin (n + 1) → ℝ := φ 0
  let ψ₀ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - a
  have hψ₀_zero : ψ₀ 0 = 0 := sub_self a
  have hψ₀_Q_sub : ∀ x y, Q n c (ψ₀ x - ψ₀ y) = Q n c (x - y) := by
    intro x y
    have hsub : ψ₀ x - ψ₀ y = φ x - φ y := by dsimp [ψ₀]; abel
    rw [hsub, hQ_sub]
  have hψ₀_Q : ∀ x, Q n c (ψ₀ x) = Q n c x := by
    intro x
    simpa [hψ₀_zero] using hψ₀_Q_sub x 0
  have hψ₀_B : ∀ x y, Mo314403Proof.B n c (ψ₀ x) (ψ₀ y) = Mo314403Proof.B n c x y := by
    intro x y
    have h1 := Mo314403Proof.two_mul_B n c (ψ₀ x) (ψ₀ y)
    have h2 := Mo314403Proof.two_mul_B n c x y
    rw [hψ₀_Q, hψ₀_Q, hψ₀_Q_sub] at h1
    linarith
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j => Pi.single j 1
  let f : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j => ψ₀ (e j)
  have hf_indep : LinearIndependent ℝ f := by
    rw [Fintype.linearIndependent_iff]
    intro α hα k
    have hBk : Mo314403Proof.B n c (∑ j, α j • f j) (f k) = 0 := by
      rw [hα, Mo314403Proof.B_symm, Mo314403Proof.B_zero_right]
    rw [Mo314403Proof.B_sum_left] at hBk
    have hterm : ∑ j : Fin (n + 1), Mo314403Proof.B n c (α j • f j) (f k) =
        ∑ j : Fin (n + 1), α j * Mo314403Proof.B n c (e j) (e k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Mo314403Proof.B_smul_left, hψ₀_B]
    rw [hterm] at hBk
    have hdiag : ∀ j : Fin (n + 1), j ≠ k → Mo314403Proof.B n c (e j) (e k) = 0 := by
      intro j hjk
      revert hjk
      refine Fin.lastCases ?_ ?_ k
      · intro hjk
        rw [show e (Fin.last n) = Pi.single (M := fun _ => ℝ) (Fin.last n) 1 from rfl,
            Mo314403Proof.B_single_last]
        have : e j (Fin.last n) = 0 := Pi.single_eq_of_ne (M := fun _ => ℝ) (Ne.symm hjk) _
        rw [this, mul_zero, neg_zero]
      · intro i hjk
        rw [show e (Fin.castSucc i) = Pi.single (M := fun _ => ℝ) (Fin.castSucc i) 1 from rfl,
            Mo314403Proof.B_single_castSucc]
        exact Pi.single_eq_of_ne (M := fun _ => ℝ) (Ne.symm hjk) _
    rw [Finset.sum_eq_single k (fun j _ hjk => by rw [hdiag j hjk, mul_zero])
      (fun hk => absurd (Finset.mem_univ k) hk)] at hBk
    have hself_ne : Mo314403Proof.B n c (e k) (e k) ≠ 0 := by
      refine Fin.lastCases ?_ ?_ k
      · rw [show e (Fin.last n) = Pi.single (M := fun _ => ℝ) (Fin.last n) 1 from rfl,
            Mo314403Proof.B_single_last]
        simp only [Pi.single_eq_same, mul_one, neg_ne_zero]
        exact pow_ne_zero 2 hc.ne'
      · intro i
        rw [show e (Fin.castSucc i) = Pi.single (M := fun _ => ℝ) (Fin.castSucc i) 1 from rfl,
            Mo314403Proof.B_single_castSucc]
        simp
    exact (mul_eq_zero.mp hBk).resolve_right hself_ne
  have hf_span : Submodule.span ℝ (Set.range f) = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [finrank_span_eq_card hf_indep, Module.finrank_pi, Fintype.card_fin]
  have hzero_of_orth : ∀ w, (∀ j, Mo314403Proof.B n c w (f j) = 0) → w = 0 := by
    intro w hw
    refine Mo314403Proof.eq_zero_of_B_eq_zero hc fun u => ?_
    have hu : u ∈ Submodule.span ℝ (Set.range f) := by rw [hf_span]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨j, rfl⟩; exact hw j
    · exact Mo314403Proof.B_zero_right n c w
    · intro u₁ u₂ _ _ h1 h2; rw [Mo314403Proof.B_add_right, h1, h2, add_zero]
    · intro r u₁ _ h1; rw [Mo314403Proof.B_smul_right, h1, mul_zero]
  have hψ₀_add : ∀ x y, ψ₀ (x + y) = ψ₀ x + ψ₀ y := by
    intro x y
    have h0 : ψ₀ (x + y) - (ψ₀ x + ψ₀ y) = 0 := by
      refine hzero_of_orth _ fun j => ?_
      rw [Mo314403Proof.B_sub_left, Mo314403Proof.B_add_left,
          hψ₀_B, hψ₀_B, hψ₀_B, Mo314403Proof.B_add_left, sub_self]
    exact sub_eq_zero.mp h0
  have hψ₀_smul : ∀ (r : ℝ) x, ψ₀ (r • x) = r • ψ₀ x := by
    intro r x
    have h0 : ψ₀ (r • x) - r • ψ₀ x = 0 := by
      refine hzero_of_orth _ fun j => ?_
      rw [Mo314403Proof.B_sub_left, Mo314403Proof.B_smul_left,
          hψ₀_B, hψ₀_B, Mo314403Proof.B_smul_left, sub_self]
    exact sub_eq_zero.mp h0
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := ψ₀
      map_add' := hψ₀_add
      map_smul' := hψ₀_smul }
  refine ⟨a, ψ, fun x => ?_, hψ₀_Q, fun a' ψ' h' => ?_⟩
  · change φ x = (φ x - a) + a; abel
  · have ha' : a' = a := by
      have h0 := h' 0
      rw [map_zero, zero_add] at h0
      exact h0.symm
    refine ⟨ha', ?_⟩
    apply LinearMap.ext
    intro x
    have hx := h' x
    rw [ha'] at hx
    change ψ' x = φ x - a
    rw [hx]; abel
