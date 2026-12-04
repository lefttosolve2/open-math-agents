import OMAStatements.S_mo_374823

open Bundle OMA.S_mo_374823
open scoped ContDiff Manifold

theorem OMA.solution : type_of% @OMA.S_mo_374823.main := by
  intro B H E F _ _ _ _ _ _ _ I V _ _ _ _ _ _ _ _ f s y hf hs v
  let J := I.prod 𝓘(ℝ,F)
  let p : TotalSpace F V := TotalSpace.mk' F y (s y)
  let S (q : ℝ × TotalSpace F V) := scale q.1 q.2
  let q : ℝ × TotalSpace F V := (f y,p)
  let e := trivializationAt F V p.proj
  have hp : ContMDiffAt (𝓘(ℝ).prod J) J ∞ (Prod.snd : ℝ × TotalSpace F V → TotalSpace F V) q :=
    contMDiffAt_snd
  have hcoord := Bundle.contMDiffAt_totalSpace.mp hp
  have hS : ContMDiffAt (𝓘(ℝ).prod J) J ∞ S q := by
    apply Bundle.contMDiffAt_totalSpace.mpr
    refine ⟨hcoord.1,?_⟩
    have hm : ContMDiffAt (𝓘(ℝ).prod J) 𝓘(ℝ,F) ∞
        (fun z : ℝ × TotalSpace F V => z.1 • (e z.2).2) q :=
      contMDiffAt_fst.smul hcoord.2
    apply hm.congr_of_eventuallyEq
    have hmem : ∀ᶠ z : ℝ × TotalSpace F V in nhds q, z.2.proj ∈ e.baseSet :=
      hcoord.1.continuousAt.eventually
        (e.open_baseSet.mem_nhds (mem_baseSet_trivializationAt F V p.proj))
    filter_upwards [hmem] with z hz
    exact (e.linear ℝ hz).2 _ _
  let P (x : B) := TotalSpace.mk' F x (s x)
  have hdf := hf.mdifferentiableAt (by norm_num)
  have hds := hs.mdifferentiableAt (by norm_num)
  have hdS := hS.mdifferentiableAt (by norm_num)
  have hc := mfderiv_comp y hdS (hdf.prodMk hds)
  change mfderiv I J (S ∘ fun x => (f x,P x)) y v = _
  rw [hc,mfderiv_prodMk hdf hds]
  change mfderiv (𝓘(ℝ).prod J) J S q (mfderiv I 𝓘(ℝ) f y v, mfderiv I J P y v) = _
  let hw : TangentSpace (𝓘(ℝ).prod J) q := (mfderiv I 𝓘(ℝ) f y v, mfderiv I J P y v)
  have hh := mfderiv_prod_eq_add_apply (I := 𝓘(ℝ)) (I' := J) (I'' := J)
    (v := hw) hdS
  change mfderiv (𝓘(ℝ).prod J) J S q hw = _
  apply hh.trans
  let L := mfderiv 𝓘(ℝ) J (fun a => scale a p) (f y)
  let a := mfderiv I 𝓘(ℝ) f y v
  let b := NormedSpace.fromTangentSpace (𝕜 := ℝ) (f y)
  change L a + mfderiv J J (scale (f y)) p (mfderiv I J P y v) =
    b a • L (b.symm 1) + mfderiv J J (scale (f y)) p (mfderiv I J P y v)
  have ha : a = b a • b.symm 1 := by
    apply b.injective
    simp
  exact congrArg (fun z => z + _) ((congrArg L ha).trans (L.map_smul _ _))
