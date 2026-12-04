import OMAStatements.S_mo_293366
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_293366.main := by
  classical
  intro k A M N hk hA hAlgebra hAddM hModuleAM hModulekM hTowerM hAddN hModuleAN hModulekN hTowerN hNontrivM hNontrivN hSimpleM hSimpleN e he h hM hN

  have exists_smul_eq_M : ∀ {x y : M}, x ≠ 0 → ∃ a : A, a • x = y := by
    intro x y hx
    let P : Submodule A M := Submodule.span A ({x} : Set M)
    have hxP : x ∈ P := by
      dsimp [P]
      exact Submodule.subset_span (by simp)
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hxbot : x ∈ (⊥ : Submodule A M) := by
        rw [hbot] at hxP
        exact hxP
      have hx0 : x = 0 := by simpa using hxbot
      exact hx hx0
    have hP_top : P = ⊤ := by
      rcases hSimpleM.eq_bot_or_eq_top P with hbot | htop
      · exact (hP_ne_bot hbot).elim
      · exact htop
    have hy : y ∈ P := by
      simp [hP_top]
    have hy_span : y ∈ Submodule.span A ({x} : Set M) := by
      simpa [P] using hy
    exact Submodule.mem_span_singleton.mp hy_span

  have exists_smul_eq_N : ∀ {x y : N}, x ≠ 0 → ∃ a : A, a • x = y := by
    intro x y hx
    let P : Submodule A N := Submodule.span A ({x} : Set N)
    have hxP : x ∈ P := by
      dsimp [P]
      exact Submodule.subset_span (by simp)
    have hP_ne_bot : P ≠ ⊥ := by
      intro hbot
      have hxbot : x ∈ (⊥ : Submodule A N) := by
        rw [hbot] at hxP
        exact hxP
      have hx0 : x = 0 := by simpa using hxbot
      exact hx hx0
    have hP_top : P = ⊤ := by
      rcases hSimpleN.eq_bot_or_eq_top P with hbot | htop
      · exact (hP_ne_bot hbot).elim
      · exact htop
    have hy : y ∈ P := by
      simp [hP_top]
    have hy_span : y ∈ Submodule.span A ({x} : Set N) := by
      simpa [P] using hy
    exact Submodule.mem_span_singleton.mp hy_span

  obtain ⟨m0, hm0⟩ := hM
  let m : M := e • m0
  have hm : e • m = m := by
    dsimp [m]
    rw [← mul_smul, he]
  have hm_ne : m ≠ 0 := by
    intro hzero
    exact hm0 (by simpa [m] using hzero)

  obtain ⟨n0, hn0⟩ := hN
  let n : N := e • n0
  have hn : e • n = n := by
    dsimp [n]
    rw [← mul_smul, he]
  have hn_ne : n ≠ 0 := by
    intro hzero
    exact hn0 (by simpa [n] using hzero)

  have hmn : ∀ a : A, a • m = 0 → a • n = 0 := by
    intro a ha
    by_contra han
    obtain ⟨c, hc⟩ := exists_smul_eq_N (x := a • n) (y := n) han
    let d : A := c * a
    have hdn : d • n = n := by
      dsimp [d]
      rw [mul_smul]
      exact hc
    obtain ⟨mu, hmu⟩ := h d
    have hleft : (e * d * e) • m = 0 := by
      dsimp [d]
      calc
        (e * (c * a) * e) • m = e • ((c * a) • (e • m)) := by rw [mul_smul, mul_smul]
        _ = e • ((c * a) • m) := by rw [hm]
        _ = e • (c • (a • m)) := by rw [mul_smul]
        _ = 0 := by rw [ha]; simp
    have hright : (algebraMap k A mu * e) • m = mu • m := by
      rw [mul_smul, hm]
      simp
    have h_eval : mu • m = 0 := by
      have hcongr := congrArg (fun x : A => x • m) hmu
      rw [hleft, hright] at hcongr
      exact hcongr.symm
    have hmu0 : mu = 0 := by
      rcases smul_eq_zero.mp h_eval with hmu_zero | hm_zero
      · exact hmu_zero
      · exact (hm_ne hm_zero).elim
    have hd_zero : e * d * e = 0 := by
      rw [hmu, hmu0]
      simp
    have hneval : (e * d * e) • n = n := by
      calc
        (e * d * e) • n = e • (d • (e • n)) := by rw [mul_smul, mul_smul]
        _ = e • (d • n) := by rw [hn]
        _ = e • n := by rw [hdn]
        _ = n := hn
    have hn_zero : n = 0 := by
      simpa [hd_zero] using hneval.symm
    exact hn_ne hn_zero

  have hnm : ∀ a : A, a • n = 0 → a • m = 0 := by
    intro a ha
    by_contra ham
    obtain ⟨c, hc⟩ := exists_smul_eq_M (x := a • m) (y := m) ham
    let d : A := c * a
    have hdm : d • m = m := by
      dsimp [d]
      rw [mul_smul]
      exact hc
    obtain ⟨mu, hmu⟩ := h d
    have hleft : (e * d * e) • n = 0 := by
      dsimp [d]
      calc
        (e * (c * a) * e) • n = e • ((c * a) • (e • n)) := by rw [mul_smul, mul_smul]
        _ = e • ((c * a) • n) := by rw [hn]
        _ = e • (c • (a • n)) := by rw [mul_smul]
        _ = 0 := by rw [ha]; simp
    have hright : (algebraMap k A mu * e) • n = mu • n := by
      rw [mul_smul, hn]
      simp
    have h_eval : mu • n = 0 := by
      have hcongr := congrArg (fun x : A => x • n) hmu
      rw [hleft, hright] at hcongr
      exact hcongr.symm
    have hmu0 : mu = 0 := by
      rcases smul_eq_zero.mp h_eval with hmu_zero | hn_zero
      · exact hmu_zero
      · exact (hn_ne hn_zero).elim
    have hd_zero : e * d * e = 0 := by
      rw [hmu, hmu0]
      simp
    have hmeval : (e * d * e) • m = m := by
      calc
        (e * d * e) • m = e • (d • (e • m)) := by rw [mul_smul, mul_smul]
        _ = e • (d • m) := by rw [hm]
        _ = e • m := by rw [hdm]
        _ = m := hm
    have hm_zero : m = 0 := by
      simpa [hd_zero] using hmeval.symm
    exact hm_ne hm_zero

  have ann_eq : ∀ a : A, a • m = 0 ↔ a • n = 0 := by
    intro a
    exact ⟨hmn a, hnm a⟩

  let f : A →ₗ[A] M :=
    { toFun := fun a => a • m
      map_add' := by
        intro a b
        exact add_smul a b m
      map_smul' := by
        intro c a
        change (c * a) • m = c • (a • m)
        exact mul_smul c a m }
  let g : A →ₗ[A] N :=
    { toFun := fun a => a • n
      map_add' := by
        intro a b
        exact add_smul a b n
      map_smul' := by
        intro c a
        change (c * a) • n = c • (a • n)
        exact mul_smul c a n }

  have hf_surj : Function.Surjective f := by
    intro x
    obtain ⟨a, ha⟩ := exists_smul_eq_M (x := m) (y := x) hm_ne
    refine ⟨a, ?_⟩
    simpa [f] using ha

  have hg_surj : Function.Surjective g := by
    intro x
    obtain ⟨a, ha⟩ := exists_smul_eq_N (x := n) (y := x) hn_ne
    refine ⟨a, ?_⟩
    simpa [g] using ha

  have hker : LinearMap.ker f = LinearMap.ker g := by
    ext a
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    dsimp [f, g]
    exact ann_eq a

  let ef : (A ⧸ LinearMap.ker f) ≃ₗ[A] M :=
    LinearMap.quotKerEquivOfSurjective f hf_surj
  let eg : (A ⧸ LinearMap.ker g) ≃ₗ[A] N :=
    LinearMap.quotKerEquivOfSurjective g hg_surj
  let eqq : (A ⧸ LinearMap.ker f) ≃ₗ[A] (A ⧸ LinearMap.ker g) :=
    Submodule.quotEquivOfEq (LinearMap.ker f) (LinearMap.ker g) hker
  exact ⟨ef.symm.trans (eqq.trans eg)⟩
