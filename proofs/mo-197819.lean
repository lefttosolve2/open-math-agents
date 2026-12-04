import OMAStatements.S_mo_197819
import Mathlib

namespace OMA.MO197819
open OMA.S_mo_197819

abbrev E2 := Fin 2 → ℝ

theorem diff (f : Cinf 2) : Differentiable ℝ (f : E2 → ℝ) :=
  (show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (f : E2 → ℝ) from f.2).differentiable (by simp)

theorem pd_add (f g : E2 → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin 2)
    (x : E2) : pd j (f + g) x = pd j f x + pd j g x := by
  simp [pd, fderiv_add (hf x) (hg x)]

theorem pd_mul (f g : E2 → ℝ) (hf : Differentiable ℝ f) (hg : Differentiable ℝ g) (j : Fin 2)
    (x : E2) : pd j (f * g) x = f x * pd j g x + g x * pd j f x := by
  simp [pd, fderiv_mul (hf x) (hg x), smul_eq_mul]

theorem pd_zero (j : Fin 2) (x : E2) : pd j (0 : E2 → ℝ) x = 0 := by
  simp [pd]

noncomputable def I0 : Ideal (Cinf 2) where
  carrier := {f | (f : E2 → ℝ) 0 = 0 ∧ pd 0 (f : E2 → ℝ) 0 = pd 1 (f : E2 → ℝ) 0}
  add_mem' := by
    rintro a b ⟨ha0, ha1⟩ ⟨hb0, hb1⟩
    refine ⟨?_, ?_⟩
    · show (a : E2 → ℝ) 0 + (b : E2 → ℝ) 0 = 0
      rw [ha0, hb0, add_zero]
    · show pd 0 ((a : E2 → ℝ) + (b : E2 → ℝ)) 0 = pd 1 ((a : E2 → ℝ) + (b : E2 → ℝ)) 0
      rw [pd_add _ _ (diff a) (diff b), pd_add _ _ (diff a) (diff b), ha1, hb1]
  zero_mem' := by
    refine ⟨rfl, ?_⟩
    show pd 0 (0 : E2 → ℝ) 0 = pd 1 (0 : E2 → ℝ) 0
    rw [pd_zero, pd_zero]
  smul_mem' := by
    rintro c a ⟨ha0, ha1⟩
    refine ⟨?_, ?_⟩
    · show (c : E2 → ℝ) 0 * (a : E2 → ℝ) 0 = 0
      rw [ha0, mul_zero]
    · show pd 0 ((c : E2 → ℝ) * (a : E2 → ℝ)) 0 = pd 1 ((c : E2 → ℝ) * (a : E2 → ℝ)) 0
      rw [pd_mul _ _ (diff c) (diff a), pd_mul _ _ (diff c) (diff a), ha1, ha0]
      ring

theorem pd_bound (f g : Cinf 2) (j : Fin 2) (x : E2) :
    |pd j (g : E2 → ℝ) x - pd j (f : E2 → ℝ) x| ≤
      ‖iteratedFDeriv ℝ 1 (fun y => (g : E2 → ℝ) y - (f : E2 → ℝ) y) x‖ := by
  rw [norm_iteratedFDeriv_one]
  have h : (fun y => (g : E2 → ℝ) y - (f : E2 → ℝ) y) = (g : E2 → ℝ) - (f : E2 → ℝ) := rfl
  rw [h, fderiv_sub (diff g x) (diff f x)]
  have := ContinuousLinearMap.le_opNorm (fderiv ℝ (g : E2 → ℝ) x - fderiv ℝ (f : E2 → ℝ) x)
    (Pi.single j (1 : ℝ))
  rw [Pi.norm_single, norm_one, mul_one] at this
  simpa [pd, Real.norm_eq_abs] using this

theorem I0_closed : @IsClosed _ (whitney 2) (I0 : Set (Cinf 2)) := by
  apply (@isOpen_compl_iff _ _ (whitney 2)).mp
  rw [@isOpen_iff_forall_mem_open _ (whitney 2)]
  intro f hf
  set a := (f : E2 → ℝ) 0
  set d := pd 0 (f : E2 → ℝ) 0 - pd 1 (f : E2 → ℝ) 0
  have hδ : 0 < |a| + |d| := by
    by_contra hcon
    have ha : a = 0 := by
      have := abs_nonneg a; have := abs_nonneg d
      exact abs_eq_zero.mp (by linarith)
    have hd : d = 0 := by
      have := abs_nonneg a; have := abs_nonneg d
      exact abs_eq_zero.mp (by linarith)
    exact hf ⟨ha, sub_eq_zero.mp hd⟩
  set ε := (|a| + |d|) / 3
  have hε : 0 < ε := by positivity
  refine ⟨{g | ∀ x, ∀ k ≤ 1, ‖iteratedFDeriv ℝ k
      (fun y => (g : E2 → ℝ) y - (f : E2 → ℝ) y) x‖ < (fun _ => ε) x}, ?_, ?_, ?_⟩
  · intro g hg hgI
    obtain ⟨hg0, hg1⟩ := hgI
    have h0 := hg 0 0 (Nat.zero_le _)
    rw [norm_iteratedFDeriv_zero] at h0
    simp only [Real.norm_eq_abs] at h0
    rw [hg0] at h0
    have hb0 := (pd_bound f g 0 0).trans_lt (hg 0 1 le_rfl)
    have hb1 := (pd_bound f g 1 0).trans_lt (hg 0 1 le_rfl)
    simp only at h0 hb0 hb1
    have e1 : |a| < ε := by rw [abs_sub_comm, sub_zero] at h0; exact h0
    have e2 : |d| < 2 * ε := by
      have : d = (pd 0 (f : E2 → ℝ) 0 - pd 0 (g : E2 → ℝ) 0) +
          (pd 1 (g : E2 → ℝ) 0 - pd 1 (f : E2 → ℝ) 0) := by
        simp only [d]; rw [hg1]; ring
      rw [this]
      calc _ ≤ |pd 0 (f : E2 → ℝ) 0 - pd 0 (g : E2 → ℝ) 0| +
            |pd 1 (g : E2 → ℝ) 0 - pd 1 (f : E2 → ℝ) 0| := abs_add_le _ _
        _ < ε + ε := by rw [abs_sub_comm]; exact add_lt_add hb0 hb1
        _ = 2 * ε := by ring
    have : |a| + |d| < 3 * ε := by linarith
    have h3 : 3 * ε = |a| + |d| := by simp only [ε]; ring
    linarith
  · apply TopologicalSpace.isOpen_generateFrom_of_mem
    exact ⟨f, 1, fun _ => ε, continuous_const, fun _ => hε, rfl⟩
  · intro x k _
    simp only [sub_self, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero]
    exact hε

/-- coordinate functions -/
def Xc (j : Fin 2) : Cinf 2 := ⟨fun x => x j, by
  show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E2 => x j)
  exact contDiff_apply ℝ ℝ j⟩

theorem pd_coord (i j : Fin 2) (x : E2) :
    pd j (fun y : E2 => y i) x = (Pi.single j (1 : ℝ) : Fin 2 → ℝ) i := by
  simp only [pd]
  rw [(hasFDerivAt_apply (𝕜 := ℝ) i x).fderiv]
  rfl

theorem prod_mem (a b : Cinf 2) (ha : (a : E2 → ℝ) 0 = 0) (hb : (b : E2 → ℝ) 0 = 0) :
    a * b ∈ I0 := by
  refine ⟨?_, ?_⟩
  · show (a : E2 → ℝ) 0 * (b : E2 → ℝ) 0 = 0
    rw [ha, zero_mul]
  · show pd 0 ((a : E2 → ℝ) * (b : E2 → ℝ)) 0 = pd 1 ((a : E2 → ℝ) * (b : E2 → ℝ)) 0
    rw [pd_mul _ _ (diff a) (diff b), pd_mul _ _ (diff a) (diff b), ha, hb]
    ring

theorem X0_not_mem : Xc 0 ∉ I0 := by
  rintro ⟨_, h⟩
  have h1 : pd 0 (fun y : E2 => y 0) 0 = pd 1 (fun y : E2 => y 0) 0 := h
  rw [pd_coord, pd_coord] at h1
  simp at h1

noncomputable def Ex : E2 → ℝ := fun x => Real.exp (x 0 + x 1)

theorem hasFDeriv_lin (x : E2) :
    HasFDerivAt (fun y : E2 => y 0 + y 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0 +
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) x :=
  (hasFDerivAt_apply 0 x).add (hasFDerivAt_apply 1 x)

theorem pd_Ex (j : Fin 2) : pd j Ex = Ex := by
  funext x
  have h : fderiv ℝ (fun x : E2 => Real.exp (x 0 + x 1)) x = _ := ((hasFDeriv_lin x).exp).fderiv
  show fderiv ℝ (fun x : E2 => Real.exp (x 0 + x 1)) x (Pi.single j 1) = Real.exp (x 0 + x 1)
  rw [h]
  fin_cases j <;> simp

noncomputable def W : Cinf 2 := ⟨fun x => Real.exp (x 0 + x 1) - 1, by
  show ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : E2 => Real.exp (x 0 + x 1) - 1)
  fun_prop⟩

theorem pd_W (j : Fin 2) : pd j (W : E2 → ℝ) = Ex := by
  funext x
  have h : fderiv ℝ (fun x : E2 => Real.exp (x 0 + x 1) - 1) x = _ :=
    (((hasFDeriv_lin x).exp).sub_const 1).fderiv
  show fderiv ℝ (fun x : E2 => Real.exp (x 0 + x 1) - 1) x (Pi.single j 1) =
    Real.exp (x 0 + x 1)
  rw [h]
  fin_cases j <;> simp

theorem W_mem : W ∈ I0 := by
  refine ⟨?_, ?_⟩
  · show Real.exp ((0 : E2) 0 + (0 : E2) 1) - 1 = 0
    simp
  · rw [pd_W, pd_W]

theorem iter_Ex (j : Fin 2) (k : ℕ) : (pd j)^[k] Ex = Ex := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, pd_Ex]

theorem iter_W (j : Fin 2) (k : ℕ) (hk : k ≠ 0) : (pd j)^[k] (W : E2 → ℝ) = Ex := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  rw [Function.iterate_succ_apply, pd_W, iter_Ex]

theorem pdMulti_two (β : Fin 2 → ℕ) (f : E2 → ℝ) :
    pdMulti β f = (pd 0)^[β 0] ((pd 1)^[β 1] f) := rfl

theorem pdMulti_W (β : Fin 2 → ℕ) (hβ : β ≠ 0) : pdMulti β (W : E2 → ℝ) = Ex := by
  rw [pdMulti_two]
  by_cases h1 : β 1 = 0
  · have h0 : β 0 ≠ 0 := by
      intro h0; apply hβ; funext i; fin_cases i <;> simp [h0, h1]
    rw [h1, Function.iterate_zero_apply, iter_W 0 _ h0]
  · rw [iter_W 1 _ h1, iter_Ex]

end OMA.MO197819

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_197819.main) := by
  intro h
  obtain ⟨F, hF⟩ := h 2 OMA.MO197819.I0 OMA.MO197819.I0_closed
  apply OMA.MO197819.X0_not_mem
  have hmem : (OMA.MO197819.Xc 0 : OMA.S_mo_197819.Cinf 2) ∈
      ⋂ q ∈ F, OMA.S_mo_197819.VanSet q.1 q.2 := by
    rw [Set.mem_iInter₂]
    intro q hq
    have hsub : (OMA.MO197819.I0 : Set (OMA.S_mo_197819.Cinf 2)) ⊆
        OMA.S_mo_197819.VanSet q.1 q.2 := by
      rw [hF]; exact Set.biInter_subset_of_mem hq
    have hp : q.1 = 0 := by
      by_contra hne
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
      have hm := (hsub (OMA.MO197819.prod_mem (OMA.MO197819.Xc j) (OMA.MO197819.Xc j) rfl rfl)).1
      have : q.1 j * q.1 j = 0 := hm
      exact hj (by simpa using mul_self_eq_zero.mp this)
    refine ⟨?_, ?_⟩
    · show q.1 0 = 0
      rw [hp]; rfl
    · intro β hβ
      by_cases hβ0 : β = 0
      · subst hβ0
        rw [OMA.MO197819.pdMulti_two, hp]
        show (0 : Fin 2 → ℝ) 0 = 0
        rfl
      · exfalso
        have hm := (hsub OMA.MO197819.W_mem).2 β hβ
        rw [hp, OMA.MO197819.pdMulti_W β hβ0] at hm
        simp [OMA.MO197819.Ex] at hm
  rw [← hF] at hmem
  exact hmem
