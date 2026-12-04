import OMAStatements.S_mo_314403
open OMA.S_mo_314403

namespace OMA.X_mo_314403

abbrev V (n : ℕ) := Fin (n + 1) → ℝ

noncomputable def Bl (n : ℕ) (c : ℝ) : V n →ₗ[ℝ] V n →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun u v => ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i)
      - c ^ 2 * u (Fin.last n) * v (Fin.last n))
    (fun a b w => by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]; ring)
    (fun t a w => by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_sub, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl (fun i _ => by ring)
      · ring)
    (fun a b w => by simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]; ring)
    (fun t a w => by
      simp only [Pi.smul_apply, smul_eq_mul]; rw [mul_sub, Finset.mul_sum]; congr 1
      · exact Finset.sum_congr rfl (fun i _ => by ring)
      · ring)

lemma Bl_apply (n : ℕ) (c : ℝ) (u v : V n) : Bl n c u v = ∑ i : Fin n, u (Fin.castSucc i) * v (Fin.castSucc i)
      - c ^ 2 * u (Fin.last n) * v (Fin.last n) := rfl

lemma Bl_symm (n : ℕ) (c : ℝ) (u v : V n) : Bl n c u v = Bl n c v u := by
  simp only [Bl_apply, mul_comm]; ring

lemma Q_eq (n : ℕ) (c : ℝ) (v : V n) : Q n c v = Bl n c v v := by
  simp only [Q, Bl_apply, sq]; ring

lemma Q_sub (n : ℕ) (c : ℝ) (u v : V n) : Q n c (u - v) = Q n c u + Q n c v - 2 * Bl n c u v := by
  simp only [Q_eq, map_sub, LinearMap.sub_apply, Bl_symm n c v u]; ring

lemma nondeg (n : ℕ) (c : ℝ) (hc : 0 < c) (w : V n) (h : ∀ j, Bl n c w (Pi.single j 1) = 0) : w = 0 := by
  funext j
  induction j using Fin.lastCases with
  | last =>
    have := h (Fin.last n)
    simp only [Bl_apply, Pi.single_apply, Fin.castSucc_ne_last, if_false, mul_zero,
      Finset.sum_const_zero, if_true, mul_one, zero_sub, neg_eq_zero] at this
    have hc2 : c ^ 2 ≠ 0 := by positivity
    simpa [hc2] using this
  | cast i =>
    have := h (Fin.castSucc i)
    simp only [Bl_apply, Pi.single_apply, (Fin.castSucc_ne_last i).symm, if_false, mul_zero, sub_zero,
      Fin.castSucc_inj, mul_ite, mul_one] at this
    simpa using this

lemma cpow_inj (a b : ℝ) (h : ((a : ℂ)) ^ (1 / 2 : ℂ) = ((b : ℂ)) ^ (1 / 2 : ℂ)) : a = b := by
  have h2 := congrArg (fun z : ℂ => z ^ 2) h
  have e : (1 / 2 : ℂ) = ((2 : ℕ) : ℂ)⁻¹ := by norm_num
  simp only [e] at h2
  rw [Complex.cpow_nat_inv_pow _ (by norm_num), Complex.cpow_nat_inv_pow _ (by norm_num)] at h2
  exact_mod_cast h2

end OMA.X_mo_314403

open OMA.X_mo_314403 in
theorem OMA.solution : type_of% @OMA.S_mo_314403.main := by
  intro n c hc φ hφ
  have hQ : ∀ x y, Q n c (φ x - φ y) = Q n c (x - y) := by
    intro x y
    have := hφ x y
    unfold I at this
    exact cpow_inj _ _ this
  obtain ⟨ψ, hψ⟩ : ∃ ψ : V n → V n, ∀ x, ψ x = φ x - φ 0 := ⟨_, fun _ => rfl⟩
  have hQψ : ∀ x y, Q n c (ψ x - ψ y) = Q n c (x - y) := by
    intro x y
    rw [hψ, hψ, sub_sub_sub_cancel_right]
    exact hQ x y
  have hψ0 : ψ 0 = 0 := by rw [hψ, sub_self]
  have hQ0 : ∀ x, Q n c (ψ x) = Q n c x := by
    intro x
    have := hQψ x 0
    rwa [hψ0, sub_zero, sub_zero] at this
  have hB : ∀ x y, Bl n c (ψ x) (ψ y) = Bl n c x y := by
    intro x y
    have h1 := hQψ x y
    rw [Q_sub, Q_sub, hQ0, hQ0] at h1
    linarith
  set e := Pi.basisFun ℝ (Fin (n + 1)) with he
  have hind : LinearIndependent ℝ (fun j => ψ (e j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have : g = 0 := by
      apply nondeg n c hc g
      intro j
      have hej : (Pi.single j 1 : V n) = e j := by simp [he]
      rw [hej]
      calc Bl n c g (e j) = Bl n c (∑ i, g i • e i) (e j) := by
            congr 2
            conv_lhs => rw [← e.sum_repr g]
            simp [he]
        _ = ∑ i, g i * Bl n c (e i) (e j) := by
            simp [map_sum, LinearMap.sum_apply]
        _ = ∑ i, g i * Bl n c (ψ (e i)) (ψ (e j)) := by simp only [hB]
        _ = Bl n c (∑ i, g i • ψ (e i)) (ψ (e j)) := by
            simp [map_sum, LinearMap.sum_apply]
        _ = 0 := by rw [hg]; simp
    intro i; rw [this]; rfl
  have hspan : Submodule.span ℝ (Set.range (fun j => ψ (e j))) = ⊤ :=
    hind.span_eq_top_of_card_eq_finrank (by simp)
  have hkill : ∀ w, (∀ z, Bl n c w (ψ z) = 0) → w = 0 := by
    intro w hw
    apply nondeg n c hc
    intro j
    have hle : Submodule.span ℝ (Set.range (fun j => ψ (e j))) ≤ LinearMap.ker (Bl n c w) :=
      Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hw _)
    rw [hspan] at hle
    exact hle Submodule.mem_top
  have hadd : ∀ x y, ψ (x + y) = ψ x + ψ y := by
    intro x y
    have h := hkill (ψ (x + y) - ψ x - ψ y) (fun z => by
      simp only [map_sub, LinearMap.sub_apply, hB, map_add, LinearMap.add_apply]; ring)
    rw [sub_sub, sub_eq_zero] at h
    exact h
  have hsmul : ∀ (t : ℝ) x, ψ (t • x) = t • ψ x := by
    intro t x
    have h := hkill (ψ (t • x) - t • ψ x) (fun z => by
      simp only [map_sub, LinearMap.sub_apply, hB, map_smul, LinearMap.smul_apply, smul_eq_mul]; ring)
    rw [sub_eq_zero] at h
    exact h
  let ψL : V n →ₗ[ℝ] V n := { toFun := ψ, map_add' := hadd, map_smul' := hsmul }
  refine ⟨φ 0, ψL, fun x => ?_, fun v => hQ0 v, ?_⟩
  · show φ x = ψ x + φ 0
    rw [hψ]; abel
  · intro a' ψ' h'
    have ha : a' = φ 0 := by
      have := h' 0
      rw [map_zero, zero_add] at this
      exact this.symm
    refine ⟨ha, LinearMap.ext fun x => ?_⟩
    show ψ' x = ψ x
    rw [hψ, h' x, ha]; abel
