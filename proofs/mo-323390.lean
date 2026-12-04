import OMAStatements.S_mo_323390
import Mathlib

theorem OMA.aux_mo_323390 (M : Circle → ℝ) (hM : Continuous M) (u v : Circle)
    (huv : M u < M v) :
    Set.Ioo (M u) (M v) ⊆ {p : ℝ | OMA.S_mo_323390.IsDoublePoint M p} := by
  intro c hc
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  obtain ⟨a, ha⟩ := Circle.exp_surjective u
  obtain ⟨b', hb'⟩ := Circle.exp_surjective v
  have hbv : Circle.exp (toIocMod h2pi a b') = v := by
    rw [← self_sub_toIocDiv_zsmul, Circle.periodic_exp.sub_zsmul_eq]
    exact hb'
  have hmem := toIocMod_mem_Ioc h2pi a b'
  generalize toIocMod h2pi a b' = b at hbv hmem
  have hab : a < b := hmem.1
  have hb2 : b ≤ a + 2 * Real.pi := hmem.2
  have hg : Continuous (fun t : ℝ => M (Circle.exp t)) := hM.comp Circle.exp.continuous
  have ha2 : M (Circle.exp (a + 2 * Real.pi)) = M u := by rw [Circle.exp_add_two_pi, ha]
  have hga : M (Circle.exp a) = M u := by rw [ha]
  have hgb : M (Circle.exp b) = M v := by rw [hbv]
  obtain ⟨s, hs, hsc⟩ : c ∈ (fun t : ℝ => M (Circle.exp t)) '' Set.Ioo a b := by
    apply intermediate_value_Ioo hab.le hg.continuousOn
    show M (Circle.exp a) < c ∧ c < M (Circle.exp b)
    rw [hga, hgb]
    exact hc
  obtain ⟨t, ht, htc⟩ : c ∈ (fun t : ℝ => M (Circle.exp t)) '' Set.Ioo b (a + 2 * Real.pi) := by
    apply intermediate_value_Ioo' hb2 hg.continuousOn
    show M (Circle.exp (a + 2 * Real.pi)) < c ∧ c < M (Circle.exp b)
    rw [ha2, hgb]
    exact hc
  refine ⟨Circle.exp s, Circle.exp t, ?_, hsc, htc⟩
  intro heq
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 heq
  have hs1 := hs.1
  have hs2 := hs.2
  have ht1 := ht.1
  have ht2 := ht.2
  have h1 : (m : ℝ) * (2 * Real.pi) < 0 := by linarith
  have h2 : -(2 * Real.pi) < (m : ℝ) * (2 * Real.pi) := by linarith
  have h3 : (m : ℝ) < 0 := by nlinarith
  have h4 : (-1 : ℝ) < m := by nlinarith
  have h5 : m < 0 := by exact_mod_cast h3
  have h6 : -1 < m := by exact_mod_cast h4
  omega

theorem OMA.solution : type_of% @OMA.S_mo_323390.main := by
  intro M hM ⟨u, v, huv⟩
  rcases lt_or_gt_of_ne huv with hlt | hlt
  · exact Set.Infinite.mono (OMA.aux_mo_323390 M hM u v hlt) (Set.Ioo_infinite hlt)
  · exact Set.Infinite.mono (OMA.aux_mo_323390 M hM v u hlt) (Set.Ioo_infinite hlt)
