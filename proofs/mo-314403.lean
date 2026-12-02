import OMAStatements.S_mo_314403

namespace OMA.S_mo_314403

private lemma cpow_half_sq (z : ℂ) : (z ^ (1 / 2 : ℂ)) ^ 2 = z := by
  by_cases hz : z = 0
  · subst hz
    rw [Complex.zero_cpow (by norm_num)]
    norm_num
  · rw [Complex.cpow_def_of_ne_zero hz, ← Complex.exp_nat_mul]
    have hmul : (2 : ℕ) * (Complex.log z * (1 / 2 : ℂ)) = Complex.log z := by
      push_cast
      ring
    rw [hmul, Complex.exp_log hz]

private noncomputable def B (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i) - c ^ 2 * u (Fin.last n) * v (Fin.last n)

private lemma polar (n : ℕ) (c : ℝ) (u v : Fin (n + 1) → ℝ) :
    Q n c u + Q n c v - Q n c (u - v) = 2 * B n c u v := by
  unfold Q B
  rw [mul_sub, Finset.mul_sum]
  have hsum :
      ∑ i : Fin n, u (Fin.castSucc i) ^ 2 + ∑ i : Fin n, v (Fin.castSucc i) ^ 2 -
        ∑ i : Fin n, (u - v) (Fin.castSucc i) ^ 2 =
      ∑ i : Fin n, 2 * (u (Fin.castSucc i) * v (Fin.castSucc i)) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  simp only [Pi.sub_apply] at hsum ⊢
  linarith

private lemma B_zero_left (n : ℕ) (c : ℝ) (v : Fin (n + 1) → ℝ) :
    B n c 0 v = 0 := by
  simp [B]

private lemma B_zero_right (n : ℕ) (c : ℝ) (u : Fin (n + 1) → ℝ) :
    B n c u 0 = 0 := by
  simp [B]

private lemma B_add_left (n : ℕ) (c : ℝ) (u₁ u₂ v : Fin (n + 1) → ℝ) :
    B n c (u₁ + u₂) v = B n c u₁ v + B n c u₂ v := by
  unfold B
  have hsum : ∑ i : Fin n, (u₁ + u₂) (Fin.castSucc i) * v (Fin.castSucc i) =
      ∑ i : Fin n, u₁ (Fin.castSucc i) * v (Fin.castSucc i) +
      ∑ i : Fin n, u₂ (Fin.castSucc i) * v (Fin.castSucc i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply] at hsum ⊢
  linarith

private lemma B_add_right (n : ℕ) (c : ℝ) (u v₁ v₂ : Fin (n + 1) → ℝ) :
    B n c u (v₁ + v₂) = B n c u v₁ + B n c u v₂ := by
  unfold B
  have hsum : ∑ i : Fin n, u (Fin.castSucc i) * (v₁ + v₂) (Fin.castSucc i) =
      ∑ i : Fin n, u (Fin.castSucc i) * v₁ (Fin.castSucc i) +
      ∑ i : Fin n, u (Fin.castSucc i) * v₂ (Fin.castSucc i) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply]
    ring
  simp only [Pi.add_apply] at hsum ⊢
  linarith

private lemma B_sub_left (n : ℕ) (c : ℝ) (u₁ u₂ v : Fin (n + 1) → ℝ) :
    B n c (u₁ - u₂) v = B n c u₁ v - B n c u₂ v := by
  unfold B
  have hsum : ∑ i : Fin n, (u₁ - u₂) (Fin.castSucc i) * v (Fin.castSucc i) =
      ∑ i : Fin n, u₁ (Fin.castSucc i) * v (Fin.castSucc i) -
      ∑ i : Fin n, u₂ (Fin.castSucc i) * v (Fin.castSucc i) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.sub_apply]
    ring
  simp only [Pi.sub_apply] at hsum ⊢
  linarith

private lemma B_smul_left (n : ℕ) (c r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c (r • u) v = r * B n c u v := by
  unfold B
  rw [mul_sub, Finset.mul_sum]
  have hsum : ∑ i : Fin n, (r • u) (Fin.castSucc i) * v (Fin.castSucc i) =
      ∑ i : Fin n, r * (u (Fin.castSucc i) * v (Fin.castSucc i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Pi.smul_apply, smul_eq_mul] at hsum ⊢
  linarith

private lemma B_smul_right (n : ℕ) (c r : ℝ) (u v : Fin (n + 1) → ℝ) :
    B n c u (r • v) = r * B n c u v := by
  unfold B
  rw [mul_sub, Finset.mul_sum]
  have hsum : ∑ i : Fin n, u (Fin.castSucc i) * (r • v) (Fin.castSucc i) =
      ∑ i : Fin n, r * (u (Fin.castSucc i) * v (Fin.castSucc i)) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  simp only [Pi.smul_apply, smul_eq_mul] at hsum ⊢
  linarith

private lemma B_sum_left {ι : Type*} (n : ℕ) (c : ℝ) (s : Finset ι)
    (g : ι → Fin (n + 1) → ℝ) (v : Fin (n + 1) → ℝ) :
    B n c (∑ j ∈ s, g j) v = ∑ j ∈ s, B n c (g j) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [B_zero_left]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, B_add_left, ih, Finset.sum_insert ha]

private lemma B_single_castSucc (n : ℕ) (c : ℝ) (u : Fin (n + 1) → ℝ) (k : Fin n) :
    B n c u (Pi.single (Fin.castSucc k) (1 : ℝ)) = u (Fin.castSucc k) := by
  unfold B
  have hlast : (Pi.single (Fin.castSucc k) (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.last n) = 0 :=
    Pi.single_eq_of_ne (Fin.castSucc_ne_last k).symm _
  rw [hlast, mul_zero, sub_zero]
  rw [Finset.sum_eq_single k]
  · simp
  · intro i _ hik
    have hne : Fin.castSucc i ≠ Fin.castSucc k := fun h => hik (Fin.castSucc_injective n h)
    have h0 : (Pi.single (Fin.castSucc k) (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.castSucc i) = 0 :=
      Pi.single_eq_of_ne hne _
    rw [h0, mul_zero]
  · intro hk; exact absurd (Finset.mem_univ k) hk

private lemma B_single_last (n : ℕ) (c : ℝ) (u : Fin (n + 1) → ℝ) :
    B n c u (Pi.single (Fin.last n) (1 : ℝ)) = -(c ^ 2 * u (Fin.last n)) := by
  unfold B
  have hsum : ∑ i : Fin n, u (Fin.castSucc i) *
      (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.castSucc i) = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have h0 : (Pi.single (Fin.last n) (1 : ℝ) : Fin (n + 1) → ℝ) (Fin.castSucc i) = 0 :=
      Pi.single_eq_of_ne (Fin.castSucc_ne_last i) _
    rw [h0, mul_zero]
  rw [hsum, zero_sub, Pi.single_eq_same, mul_one]

private lemma B_nondeg (n : ℕ) (c : ℝ) (hc : 0 < c) (u : Fin (n + 1) → ℝ)
    (h : ∀ j : Fin (n + 1), B n c u (Pi.single j (1 : ℝ)) = 0) : u = 0 := by
  ext j
  refine Fin.lastCases ?_ ?_ j
  · have hlast := h (Fin.last n)
    rw [B_single_last] at hlast
    have hc2 : c ^ 2 ≠ 0 := pow_ne_zero 2 (ne_of_gt hc)
    have hmul : c ^ 2 * u (Fin.last n) = 0 := by linarith
    exact (mul_eq_zero.mp hmul).resolve_left hc2
  · intro k
    have hk := h (Fin.castSucc k)
    rwa [B_single_castSucc] at hk

private lemma pi_eq_sum_single (n : ℕ) (g : Fin (n + 1) → ℝ) :
    ∑ j : Fin (n + 1), g j • Pi.single j (1 : ℝ) = g := by
  ext k
  simp [Finset.sum_apply, Pi.single_apply]

private lemma w_main : ∀ (n : ℕ) (c : ℝ), 0 < c →
    ∀ φ : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ),
      (∀ x y, I n c (φ x) (φ y) = I n c x y) →
      ∃ (a : Fin (n + 1) → ℝ) (ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
        (∀ x, φ x = ψ x + a) ∧
        (∀ v, Q n c (ψ v) = Q n c v) ∧
        (∀ (a' : Fin (n + 1) → ℝ) (ψ' : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ)),
          (∀ x, φ x = ψ' x + a') → a' = a ∧ ψ' = ψ) := by
  intro n c hc φ hI
  have hQdiff : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have h1 := congrArg (fun z : ℂ => z ^ 2) (hI x y)
    dsimp only [I] at h1
    rw [cpow_half_sq, cpow_half_sq] at h1
    exact Complex.ofReal_injective h1
  let a : Fin (n + 1) → ℝ := φ 0
  let f : (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) := fun x => φ x - a
  have hf0 : f 0 = 0 := sub_self (φ 0)
  have hfQdiff : ∀ x y, Q n c (f x - f y) = Q n c (x - y) := by
    intro x y
    have : f x - f y = φ x - φ y := sub_sub_sub_cancel_right (φ x) (φ y) a
    rw [this]
    exact hQdiff x y
  have hfQ : ∀ x, Q n c (f x) = Q n c x := by
    intro x
    simpa [hf0] using hfQdiff x 0
  have hfB : ∀ x y, B n c (f x) (f y) = B n c x y := by
    intro x y
    have h1 := polar n c (f x) (f y)
    have h2 := polar n c x y
    rw [hfQ x, hfQ y, hfQdiff x y] at h1
    linarith
  let e : Fin (n + 1) → (Fin (n + 1) → ℝ) := fun j => Pi.single j (1 : ℝ)
  have hli : LinearIndependent ℝ (fun j => f (e j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hBg : ∀ k : Fin (n + 1), B n c g (e k) = 0 := by
      intro k
      have h0 : B n c (∑ j : Fin (n + 1), g j • f (e j)) (f (e k)) = 0 := by
        rw [hg, B_zero_left]
      rw [B_sum_left] at h0
      have hrewrite : ∑ j : Fin (n + 1), B n c (g j • f (e j)) (f (e k)) = B n c g (e k) := by
        calc
          ∑ j : Fin (n + 1), B n c (g j • f (e j)) (f (e k))
              = ∑ j : Fin (n + 1), g j * B n c (f (e j)) (f (e k)) := by
                refine Finset.sum_congr rfl fun j _ => B_smul_left n c (g j) (f (e j)) (f (e k))
          _ = ∑ j : Fin (n + 1), g j * B n c (e j) (e k) := by
                refine Finset.sum_congr rfl fun j _ => by rw [hfB]
          _ = ∑ j : Fin (n + 1), B n c (g j • e j) (e k) := by
                refine Finset.sum_congr rfl fun j _ => (B_smul_left n c (g j) (e j) (e k)).symm
          _ = B n c (∑ j : Fin (n + 1), g j • e j) (e k) := (B_sum_left n c Finset.univ _ _).symm
          _ = B n c g (e k) := by rw [pi_eq_sum_single]
      rw [hrewrite] at h0
      exact h0
    have hg0 : g = 0 := B_nondeg n c hc g hBg
    intro j
    exact congrFun hg0 j
  have hspan : Submodule.span ℝ (Set.range (fun j => f (e j))) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank (by simp)
  have hzero_of_orth : ∀ w, (∀ j, B n c w (f (e j)) = 0) → w = 0 := by
    intro w hw
    have hall : ∀ v, B n c w v = 0 := by
      intro v
      have hv : v ∈ Submodule.span ℝ (Set.range (fun j => f (e j))) := by
        rw [hspan]; trivial
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨j, rfl⟩
        exact hw j
      · exact B_zero_right n c w
      · intro x y _ _ hx hy
        rw [B_add_right, hx, hy, add_zero]
      · intro r x _ hx
        rw [B_smul_right, hx, mul_zero]
    exact B_nondeg n c hc w (fun j => hall (e j))
  have hf_add : ∀ x y, f (x + y) = f x + f y := by
    intro x y
    have hw : f (x + y) - (f x + f y) = 0 := by
      apply hzero_of_orth
      intro j
      rw [B_sub_left, B_add_left, hfB, hfB, hfB, B_add_left, sub_self]
    exact sub_eq_zero.mp hw
  have hf_smul : ∀ (r : ℝ) x, f (r • x) = r • f x := by
    intro r x
    have hw : f (r • x) - r • f x = 0 := by
      apply hzero_of_orth
      intro j
      rw [B_sub_left, B_smul_left, hfB, hfB, B_smul_left, sub_self]
    exact sub_eq_zero.mp hw
  let ψ : (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) :=
    { toFun := f
      map_add' := hf_add
      map_smul' := hf_smul }
  refine ⟨a, ψ, ?_, hfQ, ?_⟩
  · intro x
    change φ x = (φ x - a) + a
    exact (sub_add_cancel (φ x) a).symm
  · intro a' ψ' h'
    have ha' : a' = a := by
      have h0 := h' 0
      rw [map_zero, zero_add] at h0
      exact h0.symm
    refine ⟨ha', ?_⟩
    apply LinearMap.ext
    intro x
    have hx := h' x
    rw [ha'] at hx
    change ψ' x = φ x - a
    rw [hx, add_sub_cancel_right]

end OMA.S_mo_314403

theorem OMA.solution : type_of% @OMA.S_mo_314403.main := OMA.S_mo_314403.w_main
