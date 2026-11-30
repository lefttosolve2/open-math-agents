import OMAStatements.S_arxiv_2101_04517

open OMA.S_arxiv_2101_04517

private def shear {V : Type*} (potential : V → ℚ) :
    (Option V → ℚ) →ₗ[ℚ] (Option V → ℚ) :=
  LinearMap.pi fun j => match j with
    | none => liftCoordinate none
    | some v => liftCoordinate (some v) - potential v • liftCoordinate none

private lemma switch_independent {V E : Type*} (src dst : E → V) (gain : E → ℚ)
    (potential : V → ℚ) (S : Set (Option E))
    (h : LinearIndepOn ℚ (liftNormal src dst gain) S) :
    LinearIndepOn ℚ
      (liftNormal src dst (fun e => -potential (src e) + gain e + potential (dst e))) S := by
  let F := (shear potential).lcomp ℚ ℚ
  have hg : Function.Surjective (shear potential) := by
    intro x
    refine ⟨shear (-potential) x, ?_⟩
    funext j
    cases j <;> simp [shear, liftCoordinate]
  have hF : Function.Injective F := by
    intro f g hfg
    ext x
    obtain ⟨y, rfl⟩ := hg x
    exact DFunLike.congr_fun hfg y
  have he (e : Option E) :
      F (liftNormal src dst gain e) =
        liftNormal src dst (fun i => -potential (src i) + gain i + potential (dst i)) e := by
    ext x
    cases e <;> simp [F, shear, liftNormal, liftCoordinate]
    ring
  change LinearIndependent ℚ _ at h ⊢
  simpa [Function.comp_def, he] using h.map' F (LinearMap.ker_eq_bot.mpr hF)

theorem OMA.solution : type_of% @OMA.S_arxiv_2101_04517.main := by
  intro V E _ _ src dst gain potential S
  refine ⟨switch_independent src dst gain potential S, fun h => ?_⟩
  have hg : (fun e => -(-potential) (src e) +
      (-potential (src e) + gain e + potential (dst e)) + (-potential) (dst e)) = gain := by
    funext e
    simp
    ring
  simpa only [hg] using switch_independent src dst _ (-potential) S h
