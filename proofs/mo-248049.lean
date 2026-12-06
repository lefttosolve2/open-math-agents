import OMAStatements.S_mo_248049
import Mathlib

theorem Yfe (x y u : Bool) :
    (OMA.S_mo_248049.binary u ≤ OMA.S_mo_248049.binary x ∧
      OMA.S_mo_248049.binary u ≤ OMA.S_mo_248049.binary y ∧
      OMA.S_mo_248049.binary x + OMA.S_mo_248049.binary y - 1 ≤ OMA.S_mo_248049.binary u) ↔
    u = (x && y) := by
  cases x <;> cases y <;> cases u <;> norm_num [OMA.S_mo_248049.binary]

theorem Yfeas {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    OMA.S_mo_248049.feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
  unfold OMA.S_mo_248049.feasible
  exact forall_congr' (fun i => forall_congr' (fun j => Yfe _ _ _))

theorem Ylin {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) :
    OMA.S_mo_248049.linear a (fun i j => z i && z j) = OMA.S_mo_248049.quadratic a z := by
  unfold OMA.S_mo_248049.linear OMA.S_mo_248049.quadratic
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  show a i j * OMA.S_mo_248049.binary (z i && z j) =
    a i j * OMA.S_mo_248049.binary (z i) * OMA.S_mo_248049.binary (z j)
  generalize z i = x
  generalize z j = y
  cases x <;> cases y <;> simp [OMA.S_mo_248049.binary]

theorem Ylinw {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) (w : Fin m → Fin m → Bool)
    (h : OMA.S_mo_248049.feasible z w) :
    OMA.S_mo_248049.linear a w = OMA.S_mo_248049.quadratic a z := by
  have : w = fun i j => z i && z j := funext (fun i => funext (fun j => (Yfeas z w).1 h i j))
  rw [this, Ylin]

theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  classical
  intro m a b _ _ h₀
  refine ⟨Yfeas, ?_⟩
  let S := Finset.univ.filter (fun z : Fin m → Bool =>
    0 < OMA.S_mo_248049.quadratic a z ∧ 0 < OMA.S_mo_248049.quadratic b z)
  obtain ⟨z0, hz0⟩ := h₀
  have hS : S.Nonempty := ⟨z0, by simp [S, hz0]⟩
  obtain ⟨zo, hzoS, hmax⟩ := S.exists_max_image
    (fun z => OMA.S_mo_248049.quadratic a z / OMA.S_mo_248049.quadratic b z) hS
  have hzo : 0 < OMA.S_mo_248049.quadratic a zo ∧ 0 < OMA.S_mo_248049.quadratic b zo := by
    simpa [S] using hzoS
  have hle : ∀ z, 0 < OMA.S_mo_248049.quadratic a z → 0 < OMA.S_mo_248049.quadratic b z →
      OMA.S_mo_248049.quadratic a z / OMA.S_mo_248049.quadratic b z ≤
        OMA.S_mo_248049.quadratic a zo / OMA.S_mo_248049.quadratic b zo :=
    fun z h1 h2 => hmax z (by simp [S, h1, h2])
  refine ⟨zo, hzo, ?_⟩
  intro optimum t
  have hopt : optimum = OMA.S_mo_248049.quadratic a zo / OMA.S_mo_248049.quadratic b zo := rfl
  set A := OMA.S_mo_248049.quadratic a zo
  set B := OMA.S_mo_248049.quadratic b zo
  have hfz : OMA.S_mo_248049.feasible zo (fun i j => zo i && zo j) := (Yfeas _ _).2 (fun _ _ => rfl)
  have hB := hzo.2
  have hAopt : A - optimum * B = 0 := by rw [hopt]; field_simp; ring
  constructor
  · constructor
    · intro ht
      refine ⟨zo, _, hfz, ?_, ?_, ?_⟩
      · rw [Ylin]; exact hzo.1
      · rw [Ylin]; exact hzo.2
      · rw [Ylin, Ylin]; nlinarith
    · rintro ⟨z, w, hf, h1, h2, h3⟩
      rw [Ylinw a z w hf] at h1 h3
      rw [Ylinw b z w hf] at h2 h3
      have := hle z h1 h2
      rw [← hopt] at this
      have h4 : t < OMA.S_mo_248049.quadratic a z / OMA.S_mo_248049.quadratic b z := by
        rw [lt_div_iff₀ h2]; linarith
      linarith
  · constructor
    · intro ht
      refine ⟨⟨zo, _, hfz, by rw [Ylin]; exact hzo.1, by rw [Ylin]; exact hzo.2, ?_⟩, ?_⟩
      · rw [Ylin, Ylin, ht]; exact hAopt
      · intro z w hf h1 h2
        rw [Ylinw a z w hf] at h1 ⊢
        rw [Ylinw b z w hf] at h2 ⊢
        have := hle z h1 h2
        rw [← hopt, ← ht, div_le_iff₀ h2] at this
        linarith
    · rintro ⟨⟨z, w, hf, h1, h2, h3⟩, hall⟩
      rw [Ylinw a z w hf] at h1 h3
      rw [Ylinw b z w hf] at h2 h3
      have e1 : t = OMA.S_mo_248049.quadratic a z / OMA.S_mo_248049.quadratic b z := by
        field_simp; linarith
      have := hle z h1 h2
      rw [← hopt, ← e1] at this
      have h5 := hall zo _ hfz (by rw [Ylin]; exact hzo.1) (by rw [Ylin]; exact hzo.2)
      rw [Ylin, Ylin] at h5
      have h6 : optimum ≤ t := by
        rw [hopt, div_le_iff₀ hB]; linarith
      linarith
