import OMAStatements.S_mo_401976
import Mathlib

-- Problem: mo-401976
-- Upstream: https://mathoverflow.net/questions/401976
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux401976

open OMA.S_mo_401976 Projectivization

def i0 {n : ℕ} : Fin (n + 2 + 1) := ⟨0, by omega⟩
def i1 {n : ℕ} : Fin (n + 2 + 1) := ⟨1, by omega⟩
def i2 {n : ℕ} : Fin (n + 2 + 1) := ⟨2, by omega⟩
def j0 {m : ℕ} : Fin (m + 1 + 1) := ⟨0, by omega⟩
def j1 {m : ℕ} : Fin (m + 1 + 1) := ⟨1, by omega⟩

theorem i10 {n : ℕ} : (i1 : Fin (n + 2 + 1)) ≠ i0 := by simp [i0, i1]
theorem i20 {n : ℕ} : (i2 : Fin (n + 2 + 1)) ≠ i0 := by simp [i0, i2]
theorem i21 {n : ℕ} : (i2 : Fin (n + 2 + 1)) ≠ i1 := by simp [i1, i2]
theorem j10 {m : ℕ} : (j1 : Fin (m + 1 + 1)) ≠ j0 := by simp [j0, j1]

noncomputable def F (n m : ℕ) : Fin (m + 1 + 1) → MvPolynomial (Fin (n + 2 + 1)) ℂ :=
  fun i => if i = j0 then MvPolynomial.X i0 else if i = j1 then MvPolynomial.X i1 else 0

noncomputable def pr {n : ℕ} (m : ℕ) (v : Fin (n + 2 + 1) → ℂ) : Fin (m + 1 + 1) → ℂ :=
  fun i => MvPolynomial.eval v (F n m i)

theorem pr_apply {n : ℕ} (m : ℕ) (v : Fin (n + 2 + 1) → ℂ) (i : Fin (m + 1 + 1)) :
    pr m v i = if i = j0 then v i0 else if i = j1 then v i1 else 0 := by
  unfold pr F
  split_ifs <;> simp

theorem pr_smul {n : ℕ} (m : ℕ) (a : ℂ) (v : Fin (n + 2 + 1) → ℂ) :
    pr m (a • v) = a • pr m v := by
  funext i
  simp only [pr_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem pr_ne_iff {n : ℕ} (m : ℕ) (v : Fin (n + 2 + 1) → ℂ) :
    pr m v ≠ 0 ↔ v i0 ≠ 0 ∨ v i1 ≠ 0 := by
  constructor
  · intro h
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    apply h
    funext i
    rw [pr_apply]
    split_ifs <;> simp [hc.1, hc.2]
  · rintro (h | h) e
    · have := congrFun e j0
      rw [pr_apply, if_pos rfl] at this
      exact h this
    · have := congrFun e j1
      rw [pr_apply, if_neg j10, if_pos rfl] at this
      exact h this

def U (n m : ℕ) : Set (CP (n + 2)) := {q | pr m q.rep ≠ 0}

theorem mem_U {n : ℕ} (m : ℕ) (v : Fin (n + 2 + 1) → ℂ) (hv : v ≠ 0) :
    Projectivization.mk ℂ v hv ∈ U n m ↔ pr m v ≠ 0 := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  show pr m (Projectivization.mk ℂ v hv).rep ≠ 0 ↔ _
  rw [← ha, Units.smul_def, pr_smul, Ne, Ne, smul_eq_zero_iff_right a.ne_zero]

theorem single_ne {m : ℕ} : (Pi.single j0 1 : Fin (m + 1 + 1) → ℂ) ≠ 0 :=
  fun e => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun e j0)

noncomputable def f (n m : ℕ) : CP (n + 2) → CP (m + 1) :=
  fun q => if h : pr m q.rep ≠ 0 then Projectivization.mk ℂ (pr m q.rep) h
    else Projectivization.mk ℂ (Pi.single j0 1) single_ne

theorem f_mk {n : ℕ} (m : ℕ) (v : Fin (n + 2 + 1) → ℂ) (hv : v ≠ 0) (hF : pr m v ≠ 0) :
    f n m (Projectivization.mk ℂ v hv) = Projectivization.mk ℂ (pr m v) hF := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep ℂ v hv
  have h : pr m (Projectivization.mk ℂ v hv).rep ≠ 0 := (mem_U m v hv).mpr hF
  unfold f
  rw [dif_pos h, Projectivization.mk_eq_mk_iff]
  exact ⟨a, by rw [← ha, Units.smul_def, Units.smul_def, pr_smul]⟩

def Cset {m : ℕ} (j : Fin (m + 1 + 1)) : Set (CP (m + 1)) :=
  {q | ∀ (w : Fin (m + 1 + 1) → ℂ) (hw : w ≠ 0), q = Projectivization.mk ℂ w hw →
    ∀ i, i ≠ j → w i = 0}

theorem Cset_closed {m : ℕ} (j : Fin (m + 1 + 1)) : IsClosed (Cset j) := by
  refine isClosed_coinduced.mpr ?_
  have : (Projectivization.mk' ℂ : {v : Fin (m + 1 + 1) → ℂ // v ≠ 0} → CP (m + 1)) ⁻¹' Cset j
      = ⋂ i, ⋂ (_ : i ≠ j), {v : {v : Fin (m + 1 + 1) → ℂ // v ≠ 0} | v.1 i = 0} := by
    ext v
    simp only [Set.mem_preimage, Set.mem_iInter, Set.mem_ofPred_eq, Cset]
    constructor
    · intro h i hi
      exact h v.1 v.2 rfl i hi
    · intro h w hw e i hi
      rw [show Projectivization.mk' ℂ v = Projectivization.mk ℂ v.1 v.2 from rfl,
        Projectivization.mk_eq_mk_iff] at e
      obtain ⟨a, ha⟩ := e
      have := congrFun ha i
      simpa [h i hi, Units.smul_def] using this
  rw [this]
  exact isClosed_iInter fun i => isClosed_iInter fun _ =>
    isClosed_eq ((continuous_apply i).comp continuous_subtype_val) continuous_const

theorem single2_ne {n : ℕ} (s : Fin (n + 2 + 1)) (hs : s ≠ i2) (t : ℂ) :
    (Pi.single s t + Pi.single i2 1 : Fin (n + 2 + 1) → ℂ) ≠ 0 := by
  intro e
  have := congrFun e i2
  simp [hs.symm] at this

theorem key {n m : ℕ} (g : CP (n + 2) → CP (m + 1)) (hg : Continuous g)
    (s : Fin (n + 2 + 1)) (hs : s ≠ i2) (j : Fin (m + 1 + 1))
    (hval : ∀ t : ℂ, t ≠ 0 →
      g (Projectivization.mk ℂ (Pi.single s t + Pi.single i2 1) (single2_ne s hs t)) ∈ Cset j) :
    g (Projectivization.mk ℂ (Pi.single s 0 + Pi.single i2 1) (single2_ne s hs 0)) ∈ Cset j := by
  let c : ℂ → {v : Fin (n + 2 + 1) → ℂ // v ≠ 0} :=
    fun t => ⟨Pi.single s t + Pi.single i2 1, single2_ne s hs t⟩
  have hc : Continuous c := by
    apply Continuous.subtype_mk
    have h1 : Continuous (fun t : ℂ => (Pi.single s t : Fin (n + 2 + 1) → ℂ)) := by
      refine continuous_pi fun i => ?_
      by_cases h : i = s
      · subst h
        simp only [Pi.single_eq_same]
        exact continuous_id'
      · simpa [Pi.single_apply, h] using (continuous_const : Continuous fun _ : ℂ => (0 : ℂ))
    exact h1.add continuous_const
  have hmk : Continuous (Projectivization.mk' ℂ :
      {v : Fin (n + 2 + 1) → ℂ // v ≠ 0} → CP (n + 2)) := continuous_coinduced_rng
  have hh : Continuous (fun t => g (Projectivization.mk' ℂ (c t))) := hg.comp (hmk.comp hc)
  have hcl : IsClosed ((fun t => g (Projectivization.mk' ℂ (c t))) ⁻¹' Cset j) :=
    (Cset_closed j).preimage hh
  have hsub : ({0}ᶜ : Set ℂ) ⊆ (fun t => g (Projectivization.mk' ℂ (c t))) ⁻¹' Cset j :=
    fun t ht => hval t ht
  have := hcl.closure_subset_iff.mpr hsub
  rw [(dense_compl_singleton (0 : ℂ)).closure_eq] at this
  exact this (Set.mem_univ 0)

end OMA.Aux401976

open OMA.S_mo_401976 OMA.Aux401976 in
theorem OMA.solution : type_of% @OMA.S_mo_401976.main := by
  intro n m
  refine ⟨U n m, f n m, ?_, ?_, ?_, ?_⟩
  · refine ⟨{MvPolynomial.X i0, MvPolynomial.X i1}, ?_, ?_⟩
    · rintro P (rfl | rfl)
      · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
      · exact ⟨1, MvPolynomial.isHomogeneous_X _ _⟩
    · intro v hv
      rw [mem_U, pr_ne_iff]
      simp
  · have h : (Pi.single i0 1 : Fin (n + 2 + 1) → ℂ) ≠ 0 :=
      fun e => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun e i0)
    exact ⟨Projectivization.mk ℂ _ h, (mem_U m _ h).mpr ((pr_ne_iff m _).mpr (Or.inl (by simp)))⟩
  · intro p hp
    refine ⟨1, F n m, ?_, ?_, ?_⟩
    · intro i
      unfold F
      split_ifs
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact MvPolynomial.isHomogeneous_X _ _
      · exact MvPolynomial.isHomogeneous_zero _ _ _
    · intro v hv e
      rw [← e] at hp
      exact (mem_U m v hv).mp hp
    · intro v hv _ hF
      exact f_mk m v hv hF
  · rintro ⟨g, hg, hgf⟩
    have A0 := key g hg i0 i20.symm j0 (by
      intro t ht
      have hU : Projectivization.mk ℂ (Pi.single i0 t + Pi.single i2 1) (single2_ne i0 i20.symm t)
          ∈ U n m := (mem_U m _ _).mpr ((pr_ne_iff m _).mpr
            (Or.inl (by simp [i20.symm, ht])))
      rw [hgf _ hU, f_mk m _ _ ((mem_U m _ _).mp hU)]
      intro w hw e i hi
      rw [Projectivization.mk_eq_mk_iff] at e
      obtain ⟨a, ha⟩ := e
      have := congrFun ha i
      rw [pr_apply, if_neg hi] at this
      simpa [Pi.single_apply, Units.smul_def, i10, i10.symm, i21, i21.symm] using this)
    have A1 := key g hg i1 i21.symm j1 (by
      intro t ht
      have hU : Projectivization.mk ℂ (Pi.single i1 t + Pi.single i2 1) (single2_ne i1 i21.symm t)
          ∈ U n m := (mem_U m _ _).mpr ((pr_ne_iff m _).mpr
            (Or.inr (by simp [i21.symm, ht])))
      rw [hgf _ hU, f_mk m _ _ ((mem_U m _ _).mp hU)]
      intro w hw e i hi
      rw [Projectivization.mk_eq_mk_iff] at e
      obtain ⟨a, ha⟩ := e
      have := congrFun ha i
      rw [pr_apply] at this
      simpa [Pi.single_apply, Units.smul_def, hi, i10, i10.symm, i20, i20.symm] using this)
    have e0 : (Pi.single i0 0 + Pi.single i2 1 : Fin (n + 2 + 1) → ℂ)
        = Pi.single i1 0 + Pi.single i2 1 := by simp
    set q := g (Projectivization.mk ℂ (Pi.single i0 0 + Pi.single i2 1) (single2_ne i0 i20.symm 0))
      with hq
    have hq' : q = g (Projectivization.mk ℂ (Pi.single i1 0 + Pi.single i2 1)
        (single2_ne i1 i21.symm 0)) := by
      rw [hq]; congr 2
    rw [← hq'] at A1
    apply q.rep_nonzero
    funext i
    by_cases hi : i = j0
    · exact A1 q.rep q.rep_nonzero q.mk_rep.symm i (by rw [hi]; exact j10.symm)
    · exact A0 q.rep q.rep_nonzero q.mk_rep.symm i hi
