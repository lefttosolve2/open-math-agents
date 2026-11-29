import OMAStatements.S_mo_227865
import Mathlib

theorem OMA.dense227865 (a b : ℝ) (hab : Irrational (a / b)) :
    Dense (AddSubgroup.closure ({a, b} : Set ℝ) : Set ℝ) := by
  have hb : b ≠ 0 := by
    rintro rfl
    simp at hab
  rcases AddSubgroup.dense_or_cyclic (AddSubgroup.closure ({a, b} : Set ℝ)) with h | ⟨c, hc⟩
  · exact h
  · exfalso
    have ha : a ∈ AddSubgroup.closure ({c} : Set ℝ) :=
      hc ▸ AddSubgroup.subset_closure (by simp)
    have hb' : b ∈ AddSubgroup.closure ({c} : Set ℝ) :=
      hc ▸ AddSubgroup.subset_closure (by simp)
    obtain ⟨m, hm⟩ := AddSubgroup.mem_closure_singleton.mp ha
    obtain ⟨k, hk⟩ := AddSubgroup.mem_closure_singleton.mp hb'
    rw [zsmul_eq_mul] at hm hk
    have hk0 : (k : ℝ) ≠ 0 := by
      intro h0
      apply hb
      rw [← hk, h0, zero_mul]
    have hc0 : c ≠ 0 := by
      intro h0
      apply hb
      rw [← hk, h0, mul_zero]
    apply hab
    refine ⟨(m : ℚ) / k, ?_⟩
    push_cast
    rw [← hm, ← hk]
    field_simp

theorem OMA.int227865 (n : ℕ) (S : Finset (Fin n → ℚ)) :
    ∀ x ∈ AddSubgroup.closure ((fun v : Fin n → ℚ => fun i => (v i : ℝ)) '' (S : Set (Fin n → ℚ))),
      ∀ i, ∃ z : ℤ, ((∏ v ∈ S, ∏ j, (v j).den : ℕ) : ℝ) * x i = z := by
  set D : ℕ := ∏ v ∈ S, ∏ j, (v j).den with hD
  intro x hx
  induction hx using AddSubgroup.closure_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    intro i
    have hdvd : (v i).den ∣ D :=
      (Finset.dvd_prod_of_mem (fun j => (v j).den) (Finset.mem_univ i)).trans
        (Finset.dvd_prod_of_mem (fun w => ∏ j, (w j).den) hv)
    obtain ⟨t, ht⟩ := hdvd
    refine ⟨t * (v i).num, ?_⟩
    have h1 : ((v i : ℚ) : ℝ) * ((v i).den : ℝ) = ((v i).num : ℝ) := by
      exact_mod_cast Rat.mul_den_eq_num (v i)
    rw [ht]
    push_cast
    rw [← h1]
    ring
  | zero =>
    intro i
    exact ⟨0, by simp⟩
  | add y z _ _ hy hz =>
    intro i
    obtain ⟨a, ha⟩ := hy i
    obtain ⟨b, hb⟩ := hz i
    exact ⟨a + b, by simp only [Pi.add_apply, mul_add, ha, hb, Int.cast_add]⟩
  | neg y _ hy =>
    intro i
    obtain ⟨a, ha⟩ := hy i
    exact ⟨-a, by simp only [Pi.neg_apply, mul_neg, ha, Int.cast_neg]⟩

theorem OMA.solution : type_of% @OMA.S_mo_227865.main := by
  refine ⟨OMA.dense227865, fun n S => ?_⟩
  set D : ℕ := ∏ v ∈ S, ∏ j, (v j).den with hD
  have hDpos : 0 < D := Finset.prod_pos fun v _ => Finset.prod_pos fun j _ => (v j).den_pos
  have hDr : (0 : ℝ) < D := by exact_mod_cast hDpos
  apply discreteTopology_of_isOpen_singleton_zero
  rw [Metric.isOpen_singleton_iff]
  refine ⟨1 / D, by positivity, fun y hy => ?_⟩
  ext i
  simp only [AddSubgroup.coe_zero, Pi.zero_apply]
  obtain ⟨z, hz⟩ := OMA.int227865 n S y.1 y.2 i
  have hyi : |(y : Fin n → ℝ) i| < 1 / D := by
    have h1 : dist y 0 = ‖(y : Fin n → ℝ)‖ := by
      rw [dist_zero_right]
      rfl
    rw [h1] at hy
    exact lt_of_le_of_lt (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y : Fin n → ℝ) i) hy
  have hzlt : |(z : ℝ)| < 1 := by
    rw [← hz, abs_mul, abs_of_pos hDr]
    calc (D : ℝ) * |(y : Fin n → ℝ) i| < D * (1 / D) := mul_lt_mul_of_pos_left hyi hDr
      _ = 1 := by field_simp
  have hz0 : z = 0 := by
    have : |z| < 1 := by exact_mod_cast hzlt
    rw [abs_lt] at this
    omega
  rw [hz0, Int.cast_zero] at hz
  rcases mul_eq_zero.mp hz with h | h
  · exact absurd h hDr.ne'
  · exact h
