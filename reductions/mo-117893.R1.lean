import OMAStatements.S_mo_117893

open Set Metric TopologicalSpace Bornology Cardinal
open scoped Cardinal
open OMA.S_mo_117893
namespace OMA.R_mo_117893_R1
noncomputable section

/-- Two uses of Curtis's hyperspace classification in positive Euclidean
dimension. The second use applies to the proper metric on the first stage. -/
def H1 : Prop := ∀ (n : ℕ) (j : Fin 2),
  Nonempty ((stages (EuclideanSpace ℝ (Fin (n+1))) (j.val+1)).space ≃ₜ CubeStar)

/-- The geometric input for a non-second-countable Hilbert space. An infinite
equilateral family indexed by a topological basis, or by a larger set, suffices. -/
def H2 : Prop := ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E],
  ¬ FiniteDimensional ℝ E → ¬ SecondCountableTopology E →
  ∃ (I : Type) (_ : Infinite I) (B : Set (Set E)), IsTopologicalBasis B ∧ #B ≤ #I ∧
    ∃ d : ℝ, 0 < d ∧ ∃ f : I → E, Equilateral f d

theorem carrier_inj {X : Type} [MetricSpace X] : Function.Injective (@carrier X _) := by
  intro a b h
  exact Subtype.ext (Closeds.ext h)

theorem amp {I X : Type} [Infinite I] [MetricSpace X] {d : ℝ} (hd : 0 < d)
    {f : I → X} (hf : Equilateral f d) :
    ∃ g : Set I → H X, Equilateral g d := by
  classical
  have hc : #(Option I) = #I := by
    rw [Cardinal.mk_option, Cardinal.add_eq_max (Cardinal.aleph0_le_mk I),
      max_eq_left (Cardinal.one_le_aleph0.trans (Cardinal.aleph0_le_mk I))]
  obtain ⟨e⟩ := Cardinal.eq.mp hc
  let idx (s : Set I) : Set (Option I) := insert none (some '' s)
  let raw (s : Set I) : Set X := (f ∘ e) '' idx s
  have hn (s) : (raw s).Nonempty := ⟨_, ⟨none, Or.inl rfl, rfl⟩⟩
  have hub (i j : Option I) : dist (f (e i)) (f (e j)) ≤ d := by
    by_cases h : i = j
    · simpa [h] using hd.le
    · exact (hf _ _ (e.injective.ne h)).le
  have hb (s) : IsBounded (raw s) := by
    refine Metric.isBounded_iff.mpr ⟨d, ?_⟩
    rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩
    exact hub i j
  let g (s : Set I) : H X := ⟨⟨closure (raw s), isClosed_closure⟩,
    (hn s).mono subset_closure, (hb s).closure⟩
  refine ⟨g, ?_⟩
  intro s t hst
  change hausdorffDist (closure (raw s)) (closure (raw t)) = d
  rw [hausdorffDist_closure]
  have near (a b : Set I) : ∀ x ∈ raw a, ∃ y ∈ raw b, dist x y ≤ d := by
    rintro _ ⟨i, _, rfl⟩
    exact ⟨_, ⟨none, Or.inl rfl, rfl⟩, hub i none⟩
  apply le_antisymm (hausdorffDist_le_of_mem_dist hd.le (near s t) (near t s))
  by_contra! h
  have subset_of_near (a b : Set I) (hab : hausdorffDist (raw a) (raw b) < d) : a ⊆ b := by
    intro i hi
    have hx : f (e (some i)) ∈ raw a := ⟨some i, Or.inr ⟨i, hi, rfl⟩, rfl⟩
    obtain ⟨_, ⟨j, hj, rfl⟩, hdist⟩ := exists_dist_lt_of_hausdorffDist_lt hx hab
      (hausdorffEDist_ne_top_of_nonempty_of_bounded (hn a) (hn b) (hb a) (hb b))
    have hij : some i = j := by
      by_contra hij
      exact (not_lt_of_ge (hf _ _ (e.injective.ne hij)).ge) hdist
    subst j
    simpa [idx] using hj
  exact hst (Subset.antisymm (subset_of_near s t h)
    (subset_of_near t s (by rwa [hausdorffDist_comm])))

theorem equi_inj {I X : Type} [MetricSpace X] {d : ℝ} (hd : 0 < d)
    {f : I → X} (hf : Equilateral f d) : Function.Injective f := by
  intro i j hij
  by_contra h
  have z := hf i j h
  rw [hij, dist_self] at z
  linarith

theorem index_bound {I X : Type} [MetricSpace X] {B : Set (Set X)}
    (basis : IsTopologicalBasis B) {d : ℝ} (hd : 0 < d) {f : I → X}
    (hf : Equilateral f d) : #I ≤ #B := by
  have h (i : I) : ∃ b : B, f i ∈ b.val ∧ b.val ⊆ ball (f i) d := by
    obtain ⟨b, hb, hx, hs⟩ := basis.exists_subset_of_mem_open
      (mem_ball_self hd : f i ∈ ball (f i) d) isOpen_ball
    exact ⟨⟨b,hb⟩, hx, hs⟩
  choose b hx hs using h
  apply Cardinal.mk_le_of_injective (f := b)
  intro i j he
  by_contra hn
  have hm := hx i
  rw [he] at hm
  exact (not_lt_of_ge (hf i j hn).ge) (hs j hm)

theorem closed_code {I X : Type} [MetricSpace X] {B : Set (Set X)}
    (basis : IsTopologicalBasis B) (size : #B ≤ #I) :
    ∃ code : H X → Set I, Function.Injective code := by
  classical
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp size
  let c (s : H X) : Set B := { b | b.val ⊆ (carrier s)ᶜ }
  have hc : Function.Injective c := by
    intro s t h
    apply carrier_inj
    apply compl_injective
    have sub (a b : H X) (hab : c a = c b) : (carrier a)ᶜ ⊆ (carrier b)ᶜ := by
      intro x hx
      obtain ⟨u, hu, hxu, hua⟩ := basis.exists_subset_of_mem_open hx a.val.isClosed.isOpen_compl
      have hmem : (⟨u,hu⟩ : B) ∈ c a := hua
      rw [hab] at hmem
      exact hmem hxu
    exact Subset.antisymm (sub s t h) (sub t s h.symm)
  exact ⟨fun s => e '' c s, e.injective.image_injective.comp hc⟩

theorem grow (Z : Stage) {d : ℝ} (hd : 0 < d) (hr : Rich Z d) :
    Rich ⟨H Z.space,hypMetric _⟩ d ∧ #Z.space < #(H Z.space) := by
  obtain ⟨hi, f, hf⟩ := hr
  let := hi
  obtain ⟨g,hg⟩ := amp hd hf
  have hc := Cardinal.mk_le_of_injective (equi_inj hd hg)
  rw [Cardinal.mk_set] at hc
  have hlt := (Cardinal.cantor #Z.space).trans_le hc
  refine ⟨⟨Cardinal.aleph0_le_mk_iff.mp ((Cardinal.aleph0_le_mk Z.space).trans hlt.le),
    g ∘ carrier, ?_⟩, hlt⟩
  intro a b hab
  exact hg _ _ (carrier_inj.ne hab)

theorem hierarchy_basis (X I : Type) [MetricSpace X] [Infinite I] {B : Set (Set X)}
    (basis : IsTopologicalBasis B) (size : #B ≤ #I) {d : ℝ}
    (hd : 0 < d) {f : I → X} (hf : Equilateral f d) :
    (∀ k, ¬ Nonempty ((stages X k).space ≃ₜ (stages X (k+1)).space)) ∧
    (∀ k, #((stages X (k+1)).space) < #((stages X (k+2)).space)) := by
  obtain ⟨g,hg⟩ := amp hd hf
  obtain ⟨c,hc⟩ := closed_code basis size
  have rich1 : Rich (stages X 1) d :=
    ⟨Infinite.of_injective g (equi_inj hd hg), g ∘ c, fun _ _ h => hg _ _ (hc.ne h)⟩
  have rich (k : ℕ) : Rich (stages X (k+1)) d := by
    induction k with
    | zero => exact rich1
    | succ k ih => exact (grow _ hd ih).1
  have step (k : ℕ) := (grow _ hd (rich k)).2
  refine ⟨?_,step⟩
  intro k ⟨e⟩
  cases k with
  | zero =>
    change X ≃ₜ H X at e
    let B' := (fun u : Set X => e '' u) '' B
    have hb' : IsTopologicalBasis B' := basis.isQuotientMap e.isQuotientMap e.isOpenMap
    have hle : #B' ≤ #B := Cardinal.mk_image_le
    have bad := (index_bound hb' hd hg).trans (hle.trans size)
    rw [Cardinal.mk_set] at bad
    exact (not_le_of_gt (Cardinal.cantor _)) bad
  | succ k => exact (step k).ne (Cardinal.mk_congr e.toEquiv)

theorem hilbert (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [SecondCountableTopology E] (hi : ¬ FiniteDimensional ℝ E) :
    ∀ k, ¬ Nonempty ((stages E k).space ≃ₜ (stages E (k+1)).space) := by
  classical
  have hr : ℵ₀ ≤ Module.rank ℝ E := not_lt.mp (fun h => hi (Module.rank_lt_aleph0_iff.mp h))
  rw [Module.Free.rank_eq_card_chooseBasisIndex] at hr
  have hn : #ℕ ≤ #(Module.Free.ChooseBasisIndex ℝ E) := by simpa using hr
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hn
  let b := Module.Free.chooseBasis ℝ E
  let v := InnerProductSpace.gramSchmidtNormed ℝ (b ∘ e)
  have hv : Orthonormal ℝ v :=
    InnerProductSpace.gramSchmidtNormed_orthonormal (b.linearIndependent.comp _ e.injective)
  have sz : #(countableBasis E) ≤ #ℕ := by simp
  apply (hierarchy_basis E ℕ (isBasis_countableBasis E) sz (d := Real.sqrt 2) (by positivity) (f := v) ?_).1
  intro i j hij
  rw [dist_eq_norm, ← Real.sqrt_sq (norm_nonneg _), norm_sub_sq_real, hv.norm_eq_one,
    hv.norm_eq_one, hv.inner_eq_zero hij]
  norm_num

theorem single_iso {X : Type} [MetricSpace X] : Isometry (@single X _) :=
  Isometry.of_dist_eq fun _ _ => hausdorffDist_singleton

theorem at_omega (X : Type) [MetricSpace X] :
    ∃ (L : Stage) (j : (n : ℕ) → (stages X n).space → L.space),
      (∀ n, Isometry (j n)) ∧
      (∀ n, ∀ x, j (n+1) (single x) = j n x) ∧
      (⋃ n, Set.range (j n)) = Set.univ := by
  let f (n : ℕ) : (stages X n).space → (stages X (n+1)).space := single
  have hf (n : ℕ) : Isometry (f n) := single_iso
  refine ⟨⟨Metric.InductiveLimit hf, inferInstance⟩, Metric.toInductiveLimit hf,
    Metric.toInductiveLimit_isometry hf, fun n => congrFun (Metric.toInductiveLimit_commute hf n),
    ?_⟩
  apply Set.eq_univ_of_forall
  rintro ⟨n, x⟩
  exact Set.mem_iUnion.mpr ⟨n, Set.mem_range_self x⟩

theorem main : H1 → H2 → type_of% @OMA.S_mo_117893.main := by
  intro he hu
  refine ⟨?_, ?_, at_omega⟩
  · intro n
    cases n with
    | zero =>
      let X := EuclideanSpace ℝ (Fin 0)
      have hs : Function.Surjective (@single X _) := by
        intro s
        obtain ⟨x,hx⟩ := s.2.1
        refine ⟨x, carrier_inj ?_⟩
        change ({x} : Set X) = carrier s
        ext y
        have hy : y = x := Subsingleton.elim _ _
        simpa [hy] using (show x ∈ carrier s from hx)
      let e : X ≃ᵢ H X := ⟨Equiv.ofBijective single ⟨single_iso.injective,hs⟩, single_iso⟩
      exact ⟨0, ⟨e.toHomeomorph⟩⟩
    | succ n =>
      obtain ⟨a⟩ := he n 0
      obtain ⟨b⟩ := he n 1
      exact ⟨1, ⟨a.trans b.symm⟩⟩
  · intro E _ _ _ hi
    by_cases h : SecondCountableTopology E
    · exact hilbert E hi
    · obtain ⟨I, hI, B, hb, hc, d, hd, f, hf⟩ := hu E hi h
      exact (hierarchy_basis E I hb hc hd hf).1

end
end OMA.R_mo_117893_R1
