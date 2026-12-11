import OMAStatements.S_mo_491969

open OMA.S_mo_491969

theorem OMA.solution : type_of% @OMA.S_mo_491969.main := by
  intro X Y _ _ _ Ω hΩ hdense g
  constructor
  · rintro ⟨f, hflc, hfcpt, hfg⟩
    refine ⟨?_, ?_, ?_⟩
    · have hcomp : IsLocallyConstant (f ∘ (Subtype.val : Ω → X)) :=
        hflc.comp_continuous continuous_subtype_val
      have heq : g = f ∘ (Subtype.val : Ω → X) := funext fun x => (hfg x).symm
      rwa [heq]
    · have hsub : (Subtype.val : Ω → X) '' Function.support g ⊆ Function.support f := by
        rintro _ ⟨y, hy, rfl⟩
        change f y ≠ 0
        rw [hfg y]
        exact hy
      have hclos : closure ((Subtype.val : Ω → X) '' Function.support g) ⊆ tsupport f :=
        closure_mono hsub
      exact hfcpt.of_isClosed_subset isClosed_closure hclos
    · intro x _
      refine ⟨f ⁻¹' {f x}, hflc {f x}, rfl, f x, ?_⟩
      intro y hy
      rw [← hfg y]
      exact hy
  · rintro ⟨hglc, hcpt, hext⟩
    classical
    let f : X → Y := fun x =>
      if hx : x ∈ Ω then g ⟨x, hx⟩
      else (hext x hx).choose_spec.2.2.choose
    have hfg : ∀ x : Ω, f x = g x := by
      intro x
      simp [f, x.2]
    have hflc : IsLocallyConstant f := by
      intro s
      rw [isOpen_iff_mem_nhds]
      intro x hx
      by_cases hxΩ : x ∈ Ω
      · have hopen_sub : IsOpen (g ⁻¹' {g ⟨x, hxΩ⟩}) := hglc {g ⟨x, hxΩ⟩}
        obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp hopen_sub
        refine Filter.mem_of_superset ((hVopen.inter hΩ).mem_nhds ⟨?_, hxΩ⟩) ?_
        · have : (⟨x, hxΩ⟩ : Ω) ∈ (Subtype.val : Ω → X) ⁻¹' V := by
            rw [hVeq]; rfl
          exact this
        · intro z ⟨hzV, hzΩ⟩
          have hgz : g ⟨z, hzΩ⟩ = g ⟨x, hxΩ⟩ := by
            have : (⟨z, hzΩ⟩ : Ω) ∈ g ⁻¹' {g ⟨x, hxΩ⟩} := by
              rw [← hVeq]; exact hzV
            exact this
          change f z ∈ s
          have hfz : f z = f x := by
            simp only [f, dif_pos hzΩ, dif_pos hxΩ, hgz]
          rw [hfz]
          exact hx
      · let U := (hext x hxΩ).choose
        have hUspec := (hext x hxΩ).choose_spec
        have hUopen : IsOpen U := hUspec.1
        have hxU : x ∈ U := hUspec.2.1
        let c := hUspec.2.2.choose
        have hc : ∀ y : Ω, (y : X) ∈ U → g y = c := hUspec.2.2.choose_spec
        have hfx : f x = c := by simp [f, hxΩ, c]
        refine Filter.mem_of_superset (hUopen.mem_nhds hxU) ?_
        intro z hzU
        have hfz : f z = c := by
          by_cases hzΩ : z ∈ Ω
          · simp only [f, dif_pos hzΩ]
            exact hc ⟨z, hzΩ⟩ hzU
          · let V := (hext z hzΩ).choose
            have hVspec := (hext z hzΩ).choose_spec
            have hVopen : IsOpen V := hVspec.1
            have hzV : z ∈ V := hVspec.2.1
            let cz := hVspec.2.2.choose
            have hcz : ∀ y : Ω, (y : X) ∈ V → g y = cz := hVspec.2.2.choose_spec
            have hfz_eq : f z = cz := by simp [f, hzΩ, cz]
            rw [hfz_eq]
            obtain ⟨w, hwUV, hwΩ⟩ := hdense.inter_open_nonempty (U ∩ V) (hUopen.inter hVopen) ⟨z, hzU, hzV⟩
            rw [← hcz ⟨w, hwΩ⟩ hwUV.2, hc ⟨w, hwΩ⟩ hwUV.1]
        change f z ∈ s
        rw [hfz, ← hfx]
        exact hx
    have hfcpt : HasCompactSupport f := by
      have hsub : Function.support f ⊆ closure ((Subtype.val : Ω → X) '' Function.support g) := by
        intro x hx
        rw [mem_closure_iff]
        intro W hWopen hxW
        have hUopen : IsOpen (f ⁻¹' {f x}) := hflc {f x}
        obtain ⟨w, hwWU, hwΩ⟩ := hdense.inter_open_nonempty (W ∩ f ⁻¹' {f x}) (hWopen.inter hUopen) ⟨x, hxW, rfl⟩
        refine ⟨w, hwWU.1, ⟨⟨w, hwΩ⟩, ?_, rfl⟩⟩
        change g ⟨w, hwΩ⟩ ≠ 0
        rw [← hfg ⟨w, hwΩ⟩]
        have hfw : f w = f x := hwWU.2
        rw [hfw]
        exact hx
      have hclos : tsupport f ⊆ closure ((Subtype.val : Ω → X) '' Function.support g) :=
        closure_minimal hsub isClosed_closure
      exact hcpt.of_isClosed_subset isClosed_closure hclos
    exact ⟨f, hflc, hfcpt, hfg⟩
