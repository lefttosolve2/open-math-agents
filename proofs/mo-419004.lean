import OMAStatements.S_mo_419004

open OMA.S_mo_419004 Diffeology Set Topology
namespace OMA.X_mo_419004
private abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

private def locally {X : Type*} [TopologicalSpace X] (u : Set X) (p : X → Bool) : Prop :=
  ∀ x ∈ u, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧ ∃ b : Bool, ∃ O : Set X,
    IsOpen O ∧ ∀ y ∈ V, y ∈ u → (p y = b ↔ y ∈ O)

private def broad : DiffeologicalSpace Bool where
  plots _ := univ
  constant_plots _ := trivial
  plot_reparam _ _ := trivial
  locality _ := trivial

private noncomputable def fine : DiffeologicalSpace Bool :=
  DiffeologicalSpace.ofCorePlotsOn {
    isPlotOn := fun {_ u} _ p => locally u p
    isPlotOn_congr := by
      intro n u hu p q he
      unfold locally
      constructor <;> intro h x hx <;>
        obtain ⟨V,hV,hxV,b,O,hO,h⟩ := h x hx <;>
        refine ⟨V,hV,hxV,b,O,hO,?_⟩ <;> intro y hy hyu
      · rw [← he hyu]; exact h y hy hyu
      · rw [he hyu]; exact h y hy hyu
    isPlot_const := by
      intro n b x hx
      exact ⟨univ,isOpen_univ,trivial,b,univ,isOpen_univ,by simp⟩
    isPlotOn_reparam := by
      intro n m u v hu hv p f hm hp hf x hx
      obtain ⟨V,hV,hmV,b,O,hO,he⟩ := hp (f x) (hm hx)
      refine ⟨v ∩ f ⁻¹' V,hf.continuousOn.isOpen_inter_preimage hv hV,⟨hx,hmV⟩,
        b,v ∩ f ⁻¹' O,hf.continuousOn.isOpen_inter_preimage hv hO,?_⟩
      intro y hy hyv
      simpa [Function.comp,hyv] using he (f y) hy.2 (hm hyv)
    locality := by
      intro n u hu p hp x hx
      obtain ⟨v,hv,hxv,hp⟩ := hp x hx
      obtain ⟨V,hV,hxV,b,O,hO,he⟩ := hp x hxv
      exact ⟨V ∩ v,hV.inter hv,⟨hxV,hxv⟩,b,O,hO,fun y hy _ => he y hy.1 hy.2⟩ }

private noncomputable def spike (a b : Bool) (x : E 1) : Bool := by
  classical
  exact if x = 0 then a else b

private theorem fineSpike (a b : Bool) : spike a b ∈ fine.plots 1 := by
  classical
  intro x hx
  by_cases he : a = b
  · subst b
    exact ⟨univ,isOpen_univ,trivial,a,univ,isOpen_univ,by simp [spike]⟩
  · refine ⟨univ,isOpen_univ,trivial,b,({0} : Set (E 1))ᶜ,isClosed_singleton.isOpen_compl,?_⟩
    intro y hy hy'
    by_cases h : y = 0 <;> simp [spike,h,he]

private theorem topology (d : DiffeologicalSpace Bool) (hp : ∀ a b, spike a b ∈ d.plots 1) :
    d.dTopology = ⊤ := by
  classical
  apply top_unique
  intro u hu
  apply (TopologicalSpace.isOpen_top_iff _).2
  rcases u.eq_empty_or_nonempty with he | ⟨a,ha⟩
  · exact Or.inl he
  · right
    apply Set.eq_univ_of_forall
    intro b
    by_contra hb
    have ho := d.isOpen_iff_preimages_plots.mp hu (spike a b) (hp a b)
    have he : (spike a b) ⁻¹' u = ({0} : Set (E 1)) := by
      ext x
      by_cases h : x = 0 <;> simp [spike,h,ha,hb]
    exact not_isOpen_singleton (0 : E 1) (he ▸ ho)

private theorem constants (d : DiffeologicalSpace Bool) (ht : d.dTopology = ⊤)
    (f : Bool → ℝ) : @DSmooth Bool ℝ d _ f ↔ f false = f true := by
  letI : DiffeologicalSpace Bool := d
  letI : TopologicalSpace Bool := d.dTopology
  constructor
  · intro hf
    have hc : Continuous[d.dTopology, inferInstance] f := hf.continuous
    by_contra h
    have ho := (isClosed_singleton (x := f true)).isOpen_compl.preimage hc
    rw [ht] at ho
    rcases (TopologicalSpace.isOpen_top_iff _).mp ho with he | he
    · have : false ∈ f ⁻¹' ({f true} : Set ℝ)ᶜ := h
      simpa [he] using this
    · have : true ∈ f ⁻¹' ({f true} : Set ℝ)ᶜ := he.symm ▸ Set.mem_univ _
      simpa using this
  · intro h
    have he : f = fun _ => f true := by funext b; cases b <;> simp [h]
    rw [he]
    exact dSmooth_const
end OMA.X_mo_419004
open OMA.X_mo_419004
theorem OMA.solution : type_of% @OMA.S_mo_419004.main := by
  classical
  have bt : broad.dTopology = ⊤ := topology _ (fun _ _ => trivial)
  have ft : fine.dTopology = ⊤ := topology _ fineSpike
  refine ⟨broad, fine, bt, ft, constants _ bt, constants _ ft, ?_⟩
  let e : E 1 ≃ₜ ℝ := (EuclideanSpace.equiv (ι := Fin 1) (𝕜 := ℝ)).toHomeomorph.trans
    (Homeomorph.funUnique (Fin 1) ℝ)
  let p : E 1 → Bool := fun x => decide (Irrational (e x))
  have hd (b : Bool) : Dense {x | p x = b} := by
    cases b with
    | true => simpa [p] using (e.isOpenQuotientMap.dense_preimage_iff.mpr dense_irrational)
    | false =>
      simpa [p, Irrational, Set.preimage, Set.range] using
        (e.isOpenQuotientMap.dense_preimage_iff.mpr
          (show Dense (Set.range ((↑) : ℚ → ℝ)) from Rat.denseRange_cast))
  intro hs
  have h : locally (Set.univ : Set (E 1)) p := hs 1 p trivial
  obtain ⟨V,hV,h0,b,O,hO,he⟩ := h 0 trivial
  obtain ⟨x,hx⟩ := (hd b).inter_open_nonempty V hV ⟨0,h0⟩
  have hxO := (he x hx.1 trivial).mp hx.2
  obtain ⟨y,hy⟩ := (hd (!b)).inter_open_nonempty (V ∩ O) (hV.inter hO) ⟨x,hx.1,hxO⟩
  have hby := (he y hy.1.1 trivial).mpr hy.1.2
  have hne : p y = !b := hy.2
  cases b <;> simp_all
