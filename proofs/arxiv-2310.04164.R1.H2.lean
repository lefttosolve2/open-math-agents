import OMAReductions.R_arxiv_2310_04164_R1

open Polynomial

theorem OMA.solution : OMA.R_arxiv_2310_04164_R1.H2 := by
  intro F _ f hs
  obtain ⟨forms, hf⟩ := hs
  let w : Polynomial F × Polynomial F × Polynomial F → ℕ :=
    fun a => a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree
  refine ⟨f.leadingCoeff.natDegree + (forms.map w).sum, by omega, ?_⟩
  intro n u v p hu hv hp hdeg hpu hpv
  have h : p ∣ f.eval u - f.eval v := dvd_sub hpu hpv
  rw [hf u v] at h
  obtain ⟨y, hy, hpy⟩ := (Prime.dvd_prod_iff hp).mp h
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
  have hw : a.1.natDegree + a.2.1.natDegree + a.2.2.natDegree ≤ (forms.map w).sum := List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)
  have hd : (a.1 * u + a.2.1 * v + a.2.2).natDegree < p.natDegree := by
    have h1 : (a.1 * u).natDegree ≤ a.1.natDegree + n :=
      natDegree_mul_le.trans (by omega)
    have h2 : (a.2.1 * v).natDegree ≤ a.2.1.natDegree + n :=
      natDegree_mul_le.trans (by omega)
    have h3 : (a.1 * u + a.2.1 * v + a.2.2).natDegree ≤ n + (forms.map w).sum :=
      natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (h1.trans (by omega)) (h2.trans (by omega))) (by omega)
    omega
  have hz : a.1 * u + a.2.1 * v + a.2.2 = 0 := eq_zero_of_dvd_of_natDegree_lt hpy hd
  have : f.eval u - f.eval v = 0 := by
    rw [hf u v]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨a, ha, hz⟩)
  exact sub_eq_zero.mp this
