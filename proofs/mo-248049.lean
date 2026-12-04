import OMAStatements.S_mo_248049
import Mathlib

open OMA.S_mo_248049

namespace OMA.X_mo_248049

theorem feas_iff {m : ℕ} (z : Fin m → Bool) (w : Fin m → Fin m → Bool) :
    feasible z w ↔ ∀ i j, w i j = (z i && z j) := by
  unfold feasible
  refine forall_congr' fun i => forall_congr' fun j => ?_
  cases z i <;> cases z j <;> cases w i j <;> norm_num [binary]

theorem lin_eq {m : ℕ} (a : Fin m → Fin m → ℝ) (z : Fin m → Bool) :
    linear a (fun i j => z i && z j) = quadratic a z := by
  unfold linear quadratic
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rcases h : z i <;> rcases h' : z j <;> simp [binary, h, h']

theorem ex_iff {m : ℕ} (a b : Fin m → Fin m → ℝ) (P : ℝ → ℝ → Prop) :
    (∃ z w, feasible z w ∧ P (linear a w) (linear b w)) ↔ ∃ z, P (quadratic a z) (quadratic b z) := by
  constructor
  · rintro ⟨z, w, hf, hP⟩
    have : w = fun i j => z i && z j := funext fun i => funext fun j => (feas_iff z w).mp hf i j
    subst this
    exact ⟨z, by rwa [lin_eq, lin_eq] at hP⟩
  · rintro ⟨z, hP⟩
    exact ⟨z, _, (feas_iff z _).mpr fun _ _ => rfl, by rwa [lin_eq, lin_eq]⟩

theorem all_iff {m : ℕ} (a b : Fin m → Fin m → ℝ) (P : ℝ → ℝ → Prop) :
    (∀ z w, feasible z w → P (linear a w) (linear b w)) ↔ ∀ z, P (quadratic a z) (quadratic b z) := by
  constructor
  · intro h z
    have := h z _ ((feas_iff z _).mpr fun _ _ => rfl)
    rwa [lin_eq, lin_eq] at this
  · intro h z w hf
    have : w = fun i j => z i && z j := funext fun i => funext fun j => (feas_iff z w).mp hf i j
    subst this
    rw [lin_eq, lin_eq]; exact h z

end OMA.X_mo_248049

open OMA.X_mo_248049 in
theorem OMA.solution : type_of% @OMA.S_mo_248049.main := by
  intro m a b _ _ h₀
  classical
  refine ⟨feas_iff, ?_⟩
  set S := Finset.univ.filter fun z : Fin m → Bool => 0 < quadratic a z ∧ 0 < quadratic b z
  have hS : S.Nonempty := by
    obtain ⟨z, hz⟩ := h₀; exact ⟨z, by simpa [S] using hz⟩
  obtain ⟨zOpt, hzS, hmax⟩ := Finset.exists_max_image S
    (fun z => quadratic a z / quadratic b z) hS
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hzS hmax
  refine ⟨zOpt, hzS, fun t => ?_⟩
  set opt := quadratic a zOpt / quadratic b zOpt with hopt
  have hqa : quadratic a zOpt = opt * quadratic b zOpt := by
    rw [hopt]; field_simp [hzS.2.ne']
  have hle : ∀ z, 0 < quadratic a z → 0 < quadratic b z →
      quadratic a z ≤ opt * quadratic b z := by
    intro z h1 h2
    have := hmax z ⟨h1, h2⟩
    rwa [div_le_iff₀ h2] at this
  rw [ex_iff a b (fun x y => 0 < x ∧ 0 < y ∧ 0 < x - t * y),
    ex_iff a b (fun x y => 0 < x ∧ 0 < y ∧ x - t * y = 0),
    all_iff a b (fun x y => 0 < x → 0 < y → x - t * y ≤ 0)]
  refine ⟨⟨fun ht => ⟨zOpt, hzS.1, hzS.2, ?_⟩, fun ⟨z, h1, h2, h3⟩ => ?_⟩,
    ⟨fun ht => ⟨⟨zOpt, hzS.1, hzS.2, ?_⟩, fun z h1 h2 => ?_⟩, fun ⟨⟨z, h1, h2, h3⟩, hall⟩ => ?_⟩⟩
  · rw [hqa]; nlinarith [hzS.2]
  · have := hle z h1 h2
    by_contra hc; push Not at hc
    nlinarith
  · rw [hqa, ht]; ring
  · rw [ht]; linarith [hle z h1 h2]
  · have h4 := hall zOpt hzS.1 hzS.2
    rw [hqa] at h4
    have h5 : opt ≤ t := by nlinarith [hzS.2]
    have h6 := hle z h1 h2
    have h7 : t ≤ opt := by nlinarith
    linarith
