import OMAStatements.S_mo_101867

open MeasureTheory

theorem OMA.solution : type_of% @OMA.S_mo_101867.main := by
  intro X A _ μ _ L hL hL2 hpos ⟨a₀, ha₀⟩ hconst
  let M : A → ℝ := fun a => ∫ x, L a x ∂μ
  let Q : A → ℝ := fun a => ∫ x, L a x ^ 2 ∂μ
  have hM (a : A) : 0 ≤ M a := integral_nonneg_of_ae (hpos a)
  have hJ (a : A) : M a ^ 2 ≤ Q a := by
    have h : 0 ≤ ∫ x, (L a x - M a) ^ 2 ∂μ :=
      integral_nonneg (fun x => sq_nonneg (L a x - M a))
    have heq (x : X) :
        (L a x - M a)^2 = L a x ^ 2 - (2 * M a) * L a x + M a ^ 2 := by ring
    simp only [heq] at h
    have hmul : Integrable (fun x => (2 * M a) * L a x) μ := (hL a).const_mul _
    have hsub : Integrable (fun x => L a x ^ 2 - (2 * M a) * L a x) μ :=
      (hL2 a).sub hmul
    rw [integral_add hsub (integrable_const (M a ^ 2)),
        integral_sub (hL2 a) hmul, integral_const_mul, integral_const] at h
    simp only [probReal_univ, one_smul] at h
    change 0 ≤ Q a - (2 * M a) * M a + M a ^ 2 at h
    linarith
  have hQ (a : A) (ha : ∀ b, M a ≤ M b) : Q a = M a ^ 2 := by
    obtain ⟨c, hc⟩ := hconst a ha
    have hm : M a = c := by
      dsimp [M]
      rw [integral_congr_ae hc, integral_const]
      simp
    have hp : (fun x => L a x ^ 2) =ᵐ[μ] fun _ => c ^ 2 :=
      hc.mono fun _ hx => congrArg (fun y : ℝ => y ^ 2) hx
    rw [hm]
    dsimp [Q]
    rw [integral_congr_ae hp, integral_const]
    simp
  intro a
  change (∀ b, M a ≤ M b) ↔ (∀ b, Q a ≤ Q b)
  constructor
  · intro ha b
    rw [hQ a ha]
    exact (by gcongr; exacts [hM a, ha b] : M a ^ 2 ≤ M b ^ 2).trans (hJ b)
  · intro ha b
    have h := (hJ a).trans ((ha a₀).trans_eq (hQ a₀ ha₀))
    have ha' : M a ≤ M a₀ := by nlinarith [hM a, hM a₀]
    exact ha'.trans (ha₀ b)
