import OMAStatements.S_mo_214596
import Mathlib

open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_214596.main := by
  intro n m K H G Hn Gn x xlim hKcomp hKconv hHcont _ hGcont hGconv hSlater hHunif hGunif hxFeas hxMin hsub
  rcases hsub with ⟨φ, hφmono, hφtend⟩
  have hφtop : Tendsto φ atTop atTop := hφmono.tendsto_atTop
  have hxK : ∀ N, x N ∈ K := fun N => (hxFeas N).1
  have hxlimK : xlim ∈ K :=
    hKcomp.isClosed.mem_of_tendsto hφtend (Eventually.of_forall fun k => hxK (φ k))
  -- uniform convergence + continuity gives convergence along the subsequence of minimizers
  have key : ∀ (F : ℕ → OMA.S_mo_214596.E n → ℝ) (f : OMA.S_mo_214596.E n → ℝ),
      TendstoUniformlyOn F f atTop K → ContinuousOn f K →
      Tendsto (fun k => F (φ k) (x (φ k))) atTop (𝓝 (f xlim)) := by
    intro F f hF hf
    have hsubU : TendstoUniformlyOn (fun k => F (φ k)) f atTop K := by
      intro u hu
      exact hφtop.eventually (hF u hu)
    have hg : Tendsto (fun k => x (φ k)) atTop (𝓝[K] xlim) :=
      tendsto_nhdsWithin_iff.mpr ⟨hφtend, Eventually.of_forall fun k => hxK (φ k)⟩
    exact hsubU.tendsto_comp (hf xlim hxlimK) hg
  have hGle : ∀ i, G i xlim ≤ 0 := by
    intro i
    have hlim := key (fun N => Gn N i) (G i) (hGunif i) (hGcont i)
    exact le_of_tendsto hlim (Eventually.of_forall fun k => Set.mem_iInter.mp (hxFeas (φ k)).2 i)
  have hOpt : ∀ z ∈ K, (∀ i, G i z ≤ 0) → H xlim ≤ H z := by
    intro z hzK hzG
    rcases hSlater with ⟨y, hyK, hyG⟩
    let ε : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 1)
    let zk : ℕ → OMA.S_mo_214596.E n := fun k => (1 - ε k) • z + ε k • y
    have hεpos : ∀ k, 0 < ε k := by
      intro k
      show 0 < 1 / ((k : ℝ) + 1)
      positivity
    have hεle1 : ∀ k, ε k ≤ 1 := by
      intro k
      show 1 / ((k : ℝ) + 1) ≤ 1
      have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rw [div_le_one (by positivity)]
      linarith
    have hzkK : ∀ k, zk k ∈ K := by
      intro k
      have h1mε : 0 ≤ 1 - ε k := by linarith [hεle1 k]
      exact hKconv hzK hyK h1mε (le_of_lt (hεpos k)) (by ring)
    have hzkG : ∀ k i, G i (zk k) < 0 := by
      intro k i
      have h1mε : 0 ≤ 1 - ε k := by linarith [hεle1 k]
      have hc := (hGconv i).2 hzK hyK h1mε (le_of_lt (hεpos k)) (by ring)
      have hc' : G i (zk k) ≤ (1 - ε k) * G i z + ε k * G i y := hc
      have h1 : (1 - ε k) * G i z ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h1mε (hzG i)
      have h2 : ε k * G i y < 0 := mul_neg_of_pos_of_neg (hεpos k) (hyG i)
      linarith
    have hzkFeas : ∀ k, ∀ᶠ N in atTop, zk k ∈ OMA.S_mo_214596.FeasN Gn K N := by
      intro k
      have hEach : ∀ i, ∀ᶠ N in atTop, Gn N i (zk k) ≤ 0 := by
        intro i
        have hlim : Tendsto (fun N => Gn N i (zk k)) atTop (𝓝 (G i (zk k))) :=
          (hGunif i).tendsto_at (hzkK k)
        exact (hlim.eventually (gt_mem_nhds (hzkG k i))).mono fun N hN => le_of_lt hN
      have hAll : ∀ᶠ N in atTop, ∀ i, Gn N i (zk k) ≤ 0 := Filter.eventually_all.mpr hEach
      filter_upwards [hAll] with N hN
      exact ⟨hzkK k, Set.mem_iInter.mpr hN⟩
    have hineq : ∀ k, H xlim ≤ H (zk k) := by
      intro k
      have hEvN : ∀ᶠ N in atTop, Hn N (x N) ≤ Hn N (zk k) := by
        filter_upwards [hzkFeas k] with N hN
        exact hxMin N (zk k) hN
      have hEv : ∀ᶠ j in atTop, Hn (φ j) (x (φ j)) ≤ Hn (φ j) (zk k) := hφtop.eventually hEvN
      have hHx : Tendsto (fun j => Hn (φ j) (x (φ j))) atTop (𝓝 (H xlim)) := key Hn H hHunif hHcont
      have hHz : Tendsto (fun j => Hn (φ j) (zk k)) atTop (𝓝 (H (zk k))) :=
        (hHunif.tendsto_at (hzkK k)).comp hφtop
      exact le_of_tendsto_of_tendsto hHx hHz hEv
    have hε_tendsto : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hzk_tendsto : Tendsto zk atTop (𝓝 z) := by
      have hc1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
      have hcz : Tendsto (fun _ : ℕ => z) atTop (𝓝 z) := tendsto_const_nhds
      have hcy : Tendsto (fun _ : ℕ => y) atTop (𝓝 y) := tendsto_const_nhds
      have h1 : Tendsto (fun k => (1 - ε k) • z) atTop (𝓝 (((1 : ℝ) - 0) • z)) :=
        (hc1.sub hε_tendsto).smul hcz
      have h2 : Tendsto (fun k => ε k • y) atTop (𝓝 ((0 : ℝ) • y)) :=
        hε_tendsto.smul hcy
      have hsum := h1.add h2
      have e : (1 - (0 : ℝ)) • z + (0 : ℝ) • y = z := by
        rw [sub_zero, one_smul, zero_smul, add_zero]
      rw [e] at hsum
      exact hsum
    have hHz_tendsto : Tendsto (fun k => H (zk k)) atTop (𝓝 (H z)) :=
      (hHcont z hzK).tendsto.comp
        (tendsto_nhdsWithin_iff.mpr ⟨hzk_tendsto, Eventually.of_forall hzkK⟩)
    exact ge_of_tendsto hHz_tendsto (Eventually.of_forall hineq)
  exact ⟨hxlimK, hGle, hOpt⟩
