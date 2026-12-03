import OMAStatements.S_arxiv_1804_10183

open MeasureTheory ProbabilityTheory Set OMA.S_arxiv_1804_10183

theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  classical
  intro Ω _ μ _ x hx hind hid j n hjn
  let r (i : Fin j) := i.rev.val
  let s (i : Fin (n-j)) := j+i.val
  let m {k : ℕ} (u : Fin k → ℕ) (ω : Ω) (i : Fin k) := x (u i) ω
  let P (k : ℕ) : Set (Fin k → ℤ) := {a | ∀ i, 0 ≤ prefixSum a i}
  let N (k : ℕ) : Set (Fin k → ℤ) := {a | ∀ i, prefixSum a i < 0}
  have hr : Function.Injective r := Fin.val_injective.comp Fin.rev_injective
  have hs : Function.Injective s := fun i l h => Fin.ext (Nat.add_left_cancel h)
  have hv (k : ℕ) : Function.Injective (Fin.val : Fin k → ℕ) := Fin.val_injective
  have hmeas {k : ℕ} (f : Fin k → ℕ) : Measurable (m f) :=
    measurable_pi_lambda _ (fun i => hx (f i))
  have hP (k : ℕ) : MeasurableSet (P k) := (to_countable _).measurableSet
  have hN (k : ℕ) : MeasurableSet (N k) := (to_countable _).measurableSet
  have he {k : ℕ} (f g : Fin k → ℕ) (hf : Function.Injective f) (hg : Function.Injective g) :
      μ.map (m f) = μ.map (m g) := by
    have hp (v : Fin k → ℕ) (hv : Function.Injective v) :
        μ.map (m v) = Measure.pi (fun _ : Fin k => μ.map (x 0)) := by
      rw [iIndepFun.map_fun_eq_pi_map (fun i => (hx (v i)).aemeasurable) (hind.precomp hv)]
      congr 1
      funext i
      exact (hid (v i)).map_eq
    rw [hp f hf,hp g hg]
  let R := Finset.univ.image r
  let S := Finset.univ.image s
  have hdisj : Disjoint R S := by
    apply Finset.disjoint_left.mpr
    intro i hi hi'
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨b,hb,heq⟩ := Finset.mem_image.mp hi'
    have ha' := a.rev.isLt
    dsimp [r,s] at heq
    omega
  let evalR (a : (↥R) → ℤ) (i : Fin j) := a ⟨r i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  let evalS (a : (↥S) → ℤ) (i : Fin (n-j)) := a ⟨s i,Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  have hR : Measurable evalR := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hS : Measurable evalS := measurable_pi_lambda _ fun _ => measurable_pi_apply _
  have hI : IndepFun (m r) (m s) μ := (hind.indepFun_finset R S hdisj hx).comp hR hS
  change μ ((m r) ⁻¹' P j ∩ (m s) ⁻¹' N (n-j)) =
      μ ((m r) ⁻¹' P j)*μ ((m Fin.val) ⁻¹' N (n-j)) ∧
    μ ((m r) ⁻¹' P j)*μ ((m Fin.val) ⁻¹' N (n-j)) =
      μ ((m Fin.val) ⁻¹' P j)*μ ((m Fin.val) ⁻¹' N (n-j))
  have hr' : μ ((m r) ⁻¹' P j) = μ ((m Fin.val) ⁻¹' P j) := by
    rw [← Measure.map_apply (hmeas r) (hP j), he r Fin.val hr (hv j),
      Measure.map_apply (hmeas Fin.val) (hP j)]
  have hs' : μ ((m s) ⁻¹' N (n-j)) = μ ((m Fin.val) ⁻¹' N (n-j)) := by
    rw [← Measure.map_apply (hmeas s) (hN _), he s Fin.val hs (hv _),
      Measure.map_apply (hmeas Fin.val) (hN _)]
  exact ⟨(hI.measure_inter_preimage_eq_mul _ _ (hP _) (hN _)).trans (by rw [hs']),by rw [hr']⟩
