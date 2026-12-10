import OMAStatements.S_mo_450034

open OMA.S_mo_450034
open Bundle Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_450034.main := by
  classical
  intro G _ _ _ H hsec F E _ _ _ _ hproj hinc A hA1 hAmul hAcont hAlin
  let o : G ⧸ H := (1 : G)
  let i : E o → TotalSpace F E := fun v => ⟨o, v⟩
  have hii : Function.Injective i := TotalSpace.mk_injective o
  have hio : Topology.IsInducing i := hinc o
  have hbase (g : G) : g • o = (g : G ⧸ H) := by
    simp [o, smul_eq_mul]
  have hfix (h : H) : (h : G) • o = o := by
    rw [hbase]
    apply QuotientGroup.eq.mpr
    simpa [o] using H.inv_mem h.property
  have hlin (g : G) (x y : G ⧸ H) (he : g • x = y) :
      ∃ L : E x →ₗ[ℝ] E y, ∀ v, A g ⟨x, v⟩ = ⟨y, L v⟩ := by
    subst y
    exact hAlin g x
  choose L hL using fun h : H => hlin h o o (hfix h)
  have hL' (h : H) (v : E o) : A h (i v) = i (L h v) := hL h v
  let ρ : H →* Module.End ℝ (E o) := {
    toFun := L
    map_one' := by
      ext v
      apply hii
      change i (L 1 v) = i v
      rw [← hL']
      exact hA1 _
    map_mul' := by
      intro h k
      ext v
      apply hii
      change i (L (h*k) v) = i (L h (L k v))
      rw [← hL', ← hL', ← hL']
      exact hAmul h k _ }
  have hρ (h : H) (v : E o) : A h (i v) = i (ρ h v) := hL' h v
  refine ⟨ρ, hρ, ?_⟩
  have hAp (g : G) (e : TotalSpace F E) : (A g e).proj = g • e.proj := by
    obtain ⟨x,v⟩ := e
    obtain ⟨l, hl⟩ := hAlin g x
    rw [hl]
  have hcancel (g : G) (e : TotalSpace F E) : A g⁻¹ (A g e) = e := by
    rw [← hAmul, inv_mul_cancel, hA1]
  have hcancel' (g : G) (e : TotalSpace F E) : A g (A g⁻¹ e) = e := by
    rw [← hAmul, mul_inv_cancel, hA1]
  have hAi (g : G) : Function.Injective (A g) := by
    intro x y he
    simpa only [hcancel] using congrArg (A g⁻¹) he
  let f : G × E o → TotalSpace F E := fun p => A p.1 (i p.2)
  have hfrel (p q : G × E o) (hr : AssocRel H ρ p q) : f p = f q := by
    obtain ⟨h, h1, h2⟩ := hr
    change A p.1 (i p.2) = A q.1 (i q.2)
    rw [h1, h2, hAmul, hρ]
  let φ : Quot (AssocRel H ρ) → TotalSpace F E := Quot.lift f hfrel
  have hφ (g : G) (v : E o) : φ (Quot.mk _ (g,v)) = A g (i v) := rfl
  let extract (e : TotalSpace F E) : E o :=
    if h : e.proj = o then cast (congrArg E h) e.snd else 0
  have hextract (e : TotalSpace F E) (h : e.proj = o) : i (extract e) = e := by
    unfold extract
    rw [dif_pos h]
    exact TotalSpace.mk_cast h e.snd
  have hlocal (e : TotalSpace F E) (g : G) (hg : (g : G ⧸ H) = e.proj) :
      φ (Quot.mk _ (g, extract (A g⁻¹ e))) = e := by
    rw [hφ, hextract, hcancel']
    rw [hAp, ← hg, ← hbase, inv_smul_smul]
  have hbij : Function.Bijective φ := by
    constructor
    · intro p q hpq
      revert hpq
      refine Quot.inductionOn p ?_
      intro a
      refine Quot.inductionOn q ?_
      rintro b hab
      obtain ⟨g,v⟩ := a
      obtain ⟨k,w⟩ := b
      change A g (i v) = A k (i w) at hab
      have hcos : (g : G ⧸ H) = (k : G ⧸ H) := by
        have hh := congrArg TotalSpace.proj hab
        rw [hAp, hAp] at hh
        change g • o = k • o at hh
        simpa only [hbase] using hh
      let h : H := ⟨g⁻¹ * k, QuotientGroup.eq.mp hcos⟩
      have hk : k = g * (h : G) := by simp [h]
      apply Quot.sound
      refine ⟨h, hk, hii ?_⟩
      apply hAi g
      rw [← hρ, ← hAmul, ← hk]
      exact hab
    · intro e
      obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective e.proj
      exact ⟨Quot.mk _ (g, extract (A g⁻¹ e)), hlocal e g hg⟩
  let eqv := Equiv.ofBijective φ hbij
  have hcont : Continuous φ :=
    continuous_quot_lift hfrel (hAcont.comp
      (continuous_fst.prodMk (hio.continuous.comp continuous_snd)))
  have hinvcont : Continuous eqv.symm := by
    rw [continuous_iff_continuousAt]
    intro e
    obtain ⟨U,hU,s,hs,hsec'⟩ := hsec e.proj
    let t : TotalSpace F E → G := s ∘ TotalSpace.proj
    have ht : ContinuousAt t e := (hs.continuousAt hU).comp hproj.continuousAt
    have hev : ∀ᶠ p in nhds e, p.proj ∈ U := hproj.continuousAt.preimage_mem_nhds hU
    let w : TotalSpace F E → E o := fun p => extract (A (t p)⁻¹ p)
    have hwa : ContinuousAt (fun p => A (t p)⁻¹ p) e :=
      hAcont.continuousAt.comp (ht.inv.prodMk continuousAt_id)
    have hw : ContinuousAt w e := by
      apply hio.continuousAt_iff.mpr
      apply hwa.congr
      filter_upwards [hev] with p hp
      symm
      change i (extract (A (t p)⁻¹ p)) = A (t p)⁻¹ p
      apply hextract
      rw [hAp, ← hsec' p.proj hp, ← hbase]
      exact inv_smul_smul (t p) o
    have hlocalcont : ContinuousAt (fun p => Quot.mk (AssocRel H ρ) (t p, w p)) e :=
      continuous_quot_mk.continuousAt.comp (ht.prodMk hw)
    apply hlocalcont.congr
    filter_upwards [hev] with p hp
    apply eqv.injective
    change φ (Quot.mk _ (t p, w p)) = eqv (eqv.symm p)
    rw [Equiv.apply_symm_apply]
    exact hlocal p (t p) (hsec' p.proj hp)
  exact ⟨{ toEquiv := eqv, continuous_toFun := hcont, continuous_invFun := hinvcont }, hφ⟩
