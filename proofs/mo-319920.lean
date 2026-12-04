import OMAStatements.S_mo_319920

namespace OMA.P_mo_319920

open OMA.S_mo_319920 Set Filter Topology

theorem solution : type_of% @OMA.S_mo_319920.main := by
  intro hpc
  let _ : TopologicalSpace (ℕ → ℝ) := boxTopology
  -- S = {x : ℕ → ℝ | Tendsto x atTop (nhds 0)} is clopen in boxTopology!
  let S : Set (ℕ → ℝ) := {x | Tendsto x atTop (nhds (0 : ℝ))}
  have hnbhd : ∀ x : ℕ → ℝ,
      let U : Set (ℕ → ℝ) := Set.pi Set.univ fun i : ℕ => Ioo (x i - 1 / ((i : ℝ) + 1)) (x i + 1 / ((i : ℝ) + 1))
      IsOpen U ∧ x ∈ U ∧ ∀ y ∈ U, (y ∈ S ↔ x ∈ S) := by
    intro x
    let V : ℕ → Set ℝ := fun i => Ioo (x i - 1 / ((i : ℝ) + 1)) (x i + 1 / ((i : ℝ) + 1))
    let U : Set (ℕ → ℝ) := Set.pi Set.univ V
    have hU_open : IsOpen U := TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨V, fun i => isOpen_Ioo, rfl⟩
    have hxU : x ∈ U := fun i _ => by
      have hpos : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
      exact ⟨by linarith, by linarith⟩
    refine ⟨hU_open, hxU, fun y hy => ?_⟩
    have hdiff : Tendsto (fun i : ℕ => y i - x i) atTop (nhds (0 : ℝ)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
      refine ⟨N, fun n hn => ?_⟩
      rw [Real.dist_eq, sub_zero]
      have hyn := hy n (Set.mem_univ n)
      have h1 : |y n - x n| < 1 / ((n : ℝ) + 1) := by
        rw [abs_lt]
        exact ⟨by linarith [hyn.1], by linarith [hyn.2]⟩
      have h2 : 1 / ((n : ℝ) + 1) < ε := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
        have hN' : 1 / ε < (n : ℝ) + 1 := hN.trans_le (by exact_mod_cast (by omega : N ≤ n + 1))
        have hN'' : 1 < ((n : ℝ) + 1) * ε := (div_lt_iff₀ hε).mp hN'
        linarith
      exact h1.trans h2
    constructor
    · intro hyS
      have hsub := hyS.sub hdiff
      simp only [sub_zero] at hsub
      exact hsub.congr fun i => by ring
    · intro hxS
      have hadd := hxS.add hdiff
      simp only [add_zero] at hadd
      exact hadd.congr fun i => by ring
  have hS_open : IsOpen S := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨hUo, hxU, hiff⟩ := hnbhd x
    exact ⟨_, fun y hy => (hiff y hy).mpr hx, hUo, hxU⟩
  have hSc_open : IsOpen Sᶜ := by
    rw [isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨hUo, hxU, hiff⟩ := hnbhd x
    exact ⟨_, fun y hy hyS => hx ((hiff y hy).mp hyS), hUo, hxU⟩
  have hS_clopen : IsClopen S := ⟨isOpen_compl_iff.mp hSc_open, hS_open⟩
  let _ : ConnectedSpace (ℕ → ℝ) := PathConnectedSpace.connectedSpace
  have h0_mem : (0 : ℕ → ℝ) ∈ S := tendsto_const_nhds
  have h1_nmem : (fun _ : ℕ => (1 : ℝ)) ∉ S := by
    intro h
    change Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (nhds (0 : ℝ)) at h
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) h
    norm_num at h10
  rcases isClopen_iff.mp hS_clopen with hempty | huniv
  · rw [hempty] at h0_mem
    exact h0_mem
  · exact h1_nmem (huniv ▸ Set.mem_univ _)

end OMA.P_mo_319920

theorem OMA.solution : type_of% @OMA.S_mo_319920.main :=
  OMA.P_mo_319920.solution
