import OMAStatements.S_mo_377974


namespace MO377974

open Topology Filter

abbrev K := ZMod 2
abbrev Index := ℕ → Bool
abbrev V := Index →₀ K
abbrev W := ℕ →₀ K
abbrev Dual := V →ₗ[K] K
abbrev Test := V →ₗ[K] W

noncomputable def q3 {ι M : Type} [AddCommGroup M] [Module K M] (v : ι → M) :
    (ι →₀ K) →ₗ[K] M :=
  Finsupp.linearCombination K v

theorem q2 {ι M : Type} [AddCommGroup M] [Module K M]
    (v : ι → M) (i : ι) (c : K) :
    q3 v (Finsupp.single i c) = c • v i := by
  simp [q3]

theorem q8 {ι M : Type} [AddCommGroup M] [Module K M]
    {f g : (ι →₀ K) →ₗ[K] M}
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) : f = g := by
  apply Finsupp.lhom_ext
  intro i c
  have hs : Finsupp.single i c = c • Finsupp.single i (1 : K) := by simp
  rw [hs, map_smul, map_smul, h]

theorem qn {ι M N : Type} [AddCommGroup M] [Module K M]
    [AddCommGroup N] [Module K N] (g : M →ₗ[K] N) (v : ι → M) :
    g.comp (q3 v) = q3 (fun i => g (v i)) := by
  apply q8
  intro i
  simp only [LinearMap.comp_apply, q2, map_smul]

noncomputable def q4 (f : Index → K) (s : Set Index) : Dual := by
  classical
  exact q3 (fun i => if i ∈ s then f i else 0)

noncomputable def pack (f : Index → K) (label : Index → ℕ) : Test :=
  q3 (fun i => Finsupp.single (label i) (f i))

theorem qo (f : Index → K) (label : Index → ℕ) (u : ℕ → K) :
    (q3 u).comp (pack f label) = q3 (fun i => f i * u (label i)) := by
  rw [pack, qn]
  congr 1
  funext i
  rw [q2, smul_eq_mul]

def q7 (v : Dual →ₗ[K] K) : Prop :=
  ∀ p : Test, ∃ w : W, ∀ g : W →ₗ[K] K, v (g.comp p) = g w

theorem qs (v : Dual →ₗ[K] K) (hv : q7 v) :
    {a : Index | v (Finsupp.lapply a) ≠ 0}.Finite := by
  classical
  by_contra hn
  let e := Set.Infinite.natEmbedding _ hn
  let a : ℕ → Index := fun n => (e n).val
  have ha : Function.Injective a := Subtype.val_injective.comp e.injective
  let label (i : Index) := if i ∈ Set.range a then Function.invFun a i + 1 else 0
  have hlabel (i : Index) (n : ℕ) : label i = n + 1 ↔ i = a n := by
    by_cases hi : i ∈ Set.range a
    · obtain ⟨j, rfl⟩ := hi
      simp [label, Function.leftInverse_invFun ha j, ha.eq_iff]
    · have hne : i ≠ a n := fun h => hi ⟨n, h.symm⟩
      rw [show label i = 0 from if_neg hi]
      simp [hne]
  obtain ⟨w, hw⟩ := hv (pack (fun _ => 1) label)
  have heval (n : ℕ) :
      (Finsupp.lapply (n + 1)).comp (pack (fun _ => 1) label) = Finsupp.lapply (a n) := by
    apply q8
    intro i
    rw [LinearMap.comp_apply, pack, q2, one_smul]
    simp [Finsupp.single_apply, hlabel]
  have hnz (n : ℕ) : w (n + 1) ≠ 0 := by
    have h := hw (Finsupp.lapply (n + 1))
    rw [heval] at h
    exact h ▸ (e n).property
  let j : ℕ → w.support := fun n => ⟨n + 1, Finsupp.mem_support_iff.mpr (hnz n)⟩
  have hj : Function.Injective j := fun m n h => Nat.succ.inj (congrArg Subtype.val h)
  let : Finite ℕ := Finite.of_injective j hj
  exact not_finite ℕ

theorem qj (v : Dual →ₗ[K] K) (hv : q7 v)
    (f : Index → K) (s : ℕ → Set Index) (hs : Antitone s) :
    ∃ N, ∀ n ≥ N, v (q4 f (s n)) = v (q4 f (⋂ k, s k)) := by
  classical
  
  let label (i : Index) := if h : ∃ n, i ∉ s n then Nat.find h + 1 else 0
  have hzero (i : Index) : label i = 0 ↔ i ∈ ⋂ k, s k := by
    by_cases hi : ∃ n, i ∉ s n
    · simp [label, hi, Set.mem_iInter, not_forall.mpr hi]
    · have hall : ∀ n, i ∈ s n := fun n => not_not.mp (not_exists.mp hi n)
      simp [label, Set.mem_iInter, hall]
  have hmem (i : Index) (n : ℕ) : i ∈ s n ↔ label i = 0 ∨ n + 1 < label i := by
    by_cases hi : ∃ k, i ∉ s k
    · simp only [label, dif_pos hi, Nat.add_one_ne_zero, false_or, Nat.succ_lt_succ_iff]
      refine ⟨fun h => ?_, fun h => not_not.mp (Nat.find_min hi h)⟩
      by_contra! h'
      exact (Nat.find_spec hi) (hs h' h)
    · have hm : i ∈ s n := not_not.mp (not_exists.mp hi n)
      simp [label, hi, hm]
  obtain ⟨w, hw⟩ := hv (pack f label)
  let tail (n j : ℕ) : K := if j = 0 ∨ n + 1 < j then 1 else 0
  let never (j : ℕ) : K := if j = 0 then 1 else 0
  have htail (n : ℕ) : (q3 (tail n)).comp (pack f label) = q4 f (s n) := by
    rw [qo]
    congr 1
    funext i
    by_cases h : i ∈ s n <;> simp [tail, h, ← hmem]
  have hnever : (q3 never).comp (pack f label) = q4 f (⋂ k, s k) := by
    rw [qo]
    congr 1
    funext i
    by_cases h : i ∈ ⋂ k, s k <;> simp [never, h, hzero]
  refine ⟨w.support.sup id, fun n hn => ?_⟩
  rw [← htail, ← hnever, hw, hw]
  simp only [q3, Finsupp.linearCombination_apply]
  apply Finsupp.sum_congr
  intro j hj
  have hjn : j ≤ n := (Finset.le_sup (f := id) hj).trans hn
  simp [tail, never, show ¬ n + 1 < j by omega]

theorem qp (f : Index → K) (s : Set Index) (n : ℕ) :
    q4 f (s ∩ {a | a n = false}) + q4 f (s ∩ {a | a n = true}) = q4 f s := by
  classical
  apply q8
  intro i
  cases hi : i n <;> by_cases hs : i ∈ s <;>
    simp [q4, q2, hi, hs]

noncomputable def q1 (v : Dual →ₗ[K] K) (f : Index → K) : ℕ → Set Index
  | 0 => Set.univ
  | n + 1 =>
    let s := q1 v f n
    let l := s ∩ {a | a n = false}
    if v (q4 f l) ≠ 0 then l else s ∩ {a | a n = true}

theorem qh (v : Dual →ₗ[K] K) (f : Index → K) :
    Antitone (q1 v f) := by
  apply antitone_nat_of_succ_le
  intro n
  simp only [q1]
  split <;> exact Set.inter_subset_left

theorem qi (v : Dual →ₗ[K] K) (f : Index → K)
    (h : v (q3 f) ≠ 0) (n : ℕ) :
    v (q4 f (q1 v f n)) ≠ 0 := by
  classical
  induction n with
  | zero => simpa [q1, q4] using h
  | succ n ih =>
    simp only [q1]
    split
    · assumption
    · rename_i hleft
      intro hright
      have eq := congrArg v (qp f (q1 v f n) n)
      rw [map_add, not_ne_iff.mp hleft, hright, add_zero] at eq
      exact ih eq.symm

theorem qa (v : Dual →ₗ[K] K) (f : Index → K) :
    (⋂ n, q1 v f n).Subsingleton := by
  intro a ha b hb
  rw [Set.mem_iInter] at ha hb
  funext n
  specialize ha (n + 1)
  specialize hb (n + 1)
  simp only [q1] at ha hb
  by_cases h : v (q4 f (q1 v f n ∩ {a | a n = false})) ≠ 0
  · rw [if_pos h] at ha hb
    exact ha.2.trans hb.2.symm
  · rw [if_neg h] at ha hb
    exact ha.2.trans hb.2.symm

theorem qd (v : Dual →ₗ[K] K)
    (hv : ∀ a, v (Finsupp.lapply a) = 0) (f : Index → K) (s : Set Index)
    (hs : s.Subsingleton) : v (q4 f s) = 0 := by
  classical
  by_cases h : s.Nonempty
  · obtain ⟨a, ha⟩ := h
    have heq : q4 f s = f a • Finsupp.lapply a := by
      apply q8
      intro i
      have hi : i ∈ s ↔ i = a := ⟨fun h => hs h ha, fun h => h ▸ ha⟩
      by_cases hia : i = a
      · subst i
        simp [q4, q2, ha]
      · simp [q4, q2, hi, hia]
    rw [heq, map_smul, hv, smul_zero]
  · have heq : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    rw [heq]
    have hz : q4 f ∅ = 0 := by
      apply q8
      intro i
      simp [q4, q2]
    rw [hz, map_zero]

theorem qt (v : Dual →ₗ[K] K) (hv : q7 v)
    (ha : ∀ a, v (Finsupp.lapply a) = 0) : v = 0 := by
  classical
  ext g
  change v g = 0
  let f : Index → K := fun i => g (Finsupp.single i 1)
  have hg : g = q3 f := by
    apply q8
    intro i
    simp [q2, f]
  rw [hg]
  by_contra hn
  obtain ⟨N, hN⟩ := qj v hv f (q1 v f) (qh v f)
  exact qi v f hn N
    ((hN N le_rfl).trans (qd v ha f _ (qa v f)))

theorem qu (v : Dual →ₗ[K] K) (hv : q7 v) : ∃ x : V, ∀ g, v g = g x := by
  classical
  let x : V := Finsupp.ofSupportFinite (fun a => v (Finsupp.lapply a)) (qs v hv)
  let ev : Dual →ₗ[K] K :=
    { toFun := fun g => g x
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hr : q7 (v - ev) := by
    intro p
    obtain ⟨w, hw⟩ := hv p
    exact ⟨w - p x, fun g => by simp [ev, hw, map_sub]⟩
  have hz : v - ev = 0 := qt _ hr (by
    intro a
    change v (Finsupp.lapply a) - v (Finsupp.lapply a) = 0
    exact sub_self _)
  refine ⟨x, fun g => ?_⟩
  have h := LinearMap.congr_fun hz g
  exact sub_eq_zero.mp h

instance : UniformSpace W := ⊥
instance : DiscreteUniformity W := ⟨rfl⟩
instance : IsUniformAddGroup W := ⟨DiscreteUniformity.uniformContinuous (W × W) _⟩

abbrev qc := Test → W

noncomputable def q5 : V →ₗ[K] qc := LinearMap.pi fun p => p

abbrev Model := ↥(LinearMap.range q5)

instance : IsUniformAddGroup Model :=
  IsUniformAddGroup.comap (LinearMap.range q5).subtype.toAddMonoidHom

noncomputable def q0 (g : Dual) : Test :=
  (Finsupp.lsingle (R := K) (M := K) 0).comp g

theorem q6 (g : Dual) (x : V) : q0 g x 0 = g x := by
  simp [q0]

theorem q9 : Function.Injective q5 := by
  intro x y h
  apply Finsupp.ext
  intro i
  have eq := congrFun h (q0 (Finsupp.lapply i))
  have h' : q0 (Finsupp.lapply i) x 0 = q0 (Finsupp.lapply i) y 0 :=
    congrArg (fun w : W => w 0) eq
  simpa only [q6, Finsupp.lapply_apply] using h'

noncomputable def coord (p : Test) : Model →ₗ[K] W :=
  (LinearMap.proj p).comp (LinearMap.range q5).subtype

theorem qf (p : Test) : Continuous (coord p) :=
  (continuous_apply p).comp continuous_subtype_val

theorem fit (y : qc) (hy : y ∈ closure (Set.range q5)) (s : Finset Test) :
    ∃ x : V, ∀ p ∈ s, p x = y p := by
  let U : Set qc := {z | ∀ p ∈ s, z p = y p}
  have hU : U ∈ 𝓝 y := by
    rw [nhds_pi, Filter.mem_pi']
    exact ⟨s, fun p => {y p}, fun p => (isOpen_discrete _).mem_nhds rfl, fun z hz => hz⟩
  obtain ⟨z, hz, ⟨x, rfl⟩⟩ := (mem_closure_iff_nhds.mp hy) U hU
  exact ⟨x, hz⟩

noncomputable def qm (y : qc) (hy : y ∈ closure (Set.range q5)) :
    Dual →ₗ[K] K where
  toFun g := y (q0 g) 0
  map_add' := by
    classical
    intro f g
    obtain ⟨x, hx⟩ := fit y hy {q0 f, q0 g, q0 (f + g)}
    have hf := congrArg (fun w : W => w 0) (hx (q0 f) (by simp))
    have hg := congrArg (fun w : W => w 0) (hx (q0 g) (by simp))
    have hfg := congrArg (fun w : W => w 0) (hx (q0 (f + g)) (by simp))
    rw [← hf, ← hg, ← hfg]
    simp only [q6, LinearMap.add_apply]
  map_smul' := by
    classical
    intro c g
    obtain ⟨x, hx⟩ := fit y hy {q0 g, q0 (c • g)}
    have hg := congrArg (fun w : W => w 0) (hx (q0 g) (by simp))
    have hcg := congrArg (fun w : W => w 0) (hx (q0 (c • g)) (by simp))
    simp only [RingHom.id_apply]
    rw [← hg, ← hcg]
    simp only [q6, LinearMap.smul_apply]

theorem qb (y : qc) (hy : y ∈ closure (Set.range q5))
    (p : Test) (g : W →ₗ[K] K) : qm y hy (g.comp p) = g (y p) := by
  classical
  obtain ⟨x, hx⟩ := fit y hy {p, q0 (g.comp p)}
  have hp := hx p (by simp)
  have hg := congrArg (fun w : W => w 0) (hx (q0 (g.comp p)) (by simp))
  change y (q0 (g.comp p)) 0 = g (y p)
  rw [← hg, ← hp]
  rw [q6, LinearMap.comp_apply]

theorem qq : IsClosed (Set.range q5) := by
  apply isClosed_of_closure_subset
  intro y hy
  have hr : q7 (qm y hy) := fun p => ⟨y p, qb y hy p⟩
  obtain ⟨x, hx⟩ := qu (qm y hy) hr
  refine ⟨x, ?_⟩
  funext p
  apply Finsupp.ext
  intro n
  exact (hx ((Finsupp.lapply n).comp p)).symm.trans
    (qb y hy p (Finsupp.lapply n))

theorem ql :
    @CompleteSpace Model (IsTopologicalAddGroup.rightUniformSpace Model) := by
  rw [IsUniformAddGroup.rightUniformSpace_eq]
  have hc : IsClosed ((LinearMap.range q5 : Submodule K qc) : Set qc) := by
    rw [LinearMap.coe_range]
    exact qq
  exact hc.isComplete.completeSpace_coe

theorem qk (s : Set Model) (hs : s ∈ 𝓝 0) :
    ∃ I : Finset Test, ∀ x : Model, (∀ p ∈ I, coord p x = 0) → x ∈ s := by
  classical
  rw [(IsInducing.subtypeVal : IsInducing (Subtype.val : Model → qc)).nhds_eq_comap,
    Filter.mem_comap] at hs
  obtain ⟨t, ht, hts⟩ := hs
  rw [nhds_pi, Filter.mem_pi'] at ht
  obtain ⟨I, P, hP, hIt⟩ := ht
  refine ⟨I, fun x hx => hts (hIt fun p hp => ?_)⟩
  have hp0 : (x.val p) = 0 := hx p hp
  rw [hp0]
  exact mem_of_mem_nhds (hP p)

theorem qg (s : Set Model) (hs : s ∈ 𝓝 0) :
    ∃ P : Submodule K Model, IsOpen (P : Set Model) ∧ (P : Set Model) ⊆ s := by
  obtain ⟨I, hI⟩ := qk s hs
  let P : Submodule K Model := ⨅ p : I, LinearMap.ker (coord p.1)
  have hP (x : Model) : x ∈ P ↔ ∀ p : I, coord p.1 x = 0 := by
    simp [P, Submodule.mem_iInf]
  refine ⟨P, ?_, fun x hx => hI x fun p hp => (hP x).mp hx ⟨p, hp⟩⟩
  have heq : (P : Set Model) = ⋂ p : I, coord p.1 ⁻¹' ({0} : Set W) := by
    ext x
    change x ∈ P ↔ _
    simpa only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff] using hP x
  rw [heq]
  exact isOpen_iInter_of_finite fun p => (isOpen_discrete _).preimage (qf p.1)

theorem qr : ¬ DiscreteTopology Model := by
  classical
  intro h
  let := h
  obtain ⟨I, hI⟩ := qk {0} ((isOpen_discrete _).mem_nhds rfl)
  let F : Model →ₗ[K] (I → W) := LinearMap.pi fun p => coord p.1
  have hF : Function.Injective F := by
    intro x y eq
    apply sub_eq_zero.mp
    have hz : F (x - y) = 0 := (map_sub F x y).trans (sub_eq_zero.mpr eq)
    exact hI (x - y) fun p hp => congrFun hz ⟨p, hp⟩
  let e : V →ₗ[K] Model := q5.rangeRestrict
  have he : Function.Injective e := fun x y hxy => q9 (congrArg Subtype.val hxy)
  let j : Index → V := fun i => Finsupp.single i 1
  have hj : Function.Injective j := by
    intro i k hik
    by_contra hne
    have hh := congrArg (fun x : V => x i) hik
    simp [j, hne] at hh
  have hc : Countable Index := (hF.comp (he.comp hj)).countable
  let := hc
  obtain ⟨u, hu⟩ := exists_injective_nat Index
  let d : Index := fun n => !(Function.invFun u n n)
  have hd := congrFun (Function.leftInverse_invFun hu d) (u d)
  change Function.invFun u (u d) (u d) = !(Function.invFun u (u d) (u d)) at hd
  have hbool (b : Bool) : b ≠ !b := by cases b <;> simp
  exact hbool _ hd

theorem qe (P : Submodule K Model) : IsClosed (P : Set Model) := by
  classical
  let e : V ≃ₗ[K] Model := LinearEquiv.ofInjective q5 q9
  have hk (g : Model →ₗ[K] K) :
      IsClosed {x : Model | g x = 0} := by
    let p : Test := q0 (g.comp e.toLinearMap)
    have hp (x : Model) : coord p x = Finsupp.single 0 (g x) := by
      obtain ⟨z, rfl⟩ := e.surjective x
      rfl
    have heq : {x : Model | g x = 0} = coord p ⁻¹' ({0} : Set W) := by
      ext x
      change g x = 0 ↔ coord p x = 0
      rw [hp]
      constructor
      · intro h
        simp [h]
      · intro h
        have he := congrArg (fun w : W => w 0) h
        simpa using he
    rw [heq]
    exact (isClosed_discrete _).preimage (qf p)
  have heq : (P : Set Model) = ⋂ g : P.dualAnnihilator, {x | g.val x = 0} := by
    ext x
    change x ∈ P ↔ _
    rw [Set.mem_iInter]
    have he : x ∈ P ↔ x ∈ P.dualAnnihilator.dualCoannihilator := by
      rw [Subspace.dualAnnihilator_dualCoannihilator_eq]
    exact he.trans ((Submodule.mem_dualCoannihilator x).trans
      ⟨fun h g => h g g.property, fun h g hg => h ⟨g, hg⟩⟩)
  rw [heq]
  exact isClosed_iInter fun g => hk g.val

end MO377974

open MO377974 Topology

theorem OMA.solution : type_of% @OMA.S_mo_377974.main := by
  refine ⟨Model, inferInstance, inferInstance, inferInstance, inferInstance,
    ql, inferInstance, qr, ?_, ?_, ?_, qg, qe⟩
  · intro c
    have hc : c = 0 ∨ c = 1 := by
      have h := ZMod.val_lt c
      have he := ZMod.natCast_zmod_val c
      interval_cases hv : c.val <;> simp_all
    rcases hc with rfl | rfl
    · simpa only [zero_smul] using (continuous_const : Continuous fun _ : Model => (0 : Model))
    · have hfun : (fun x : Model => (1 : K) • x) = id := by
        funext x
        exact one_smul K x
      rw [hfun]
      exact continuous_id
  · intro s hs
    obtain ⟨P, hP, hPs⟩ := qg s hs
    exact ⟨P.toAddSubgroup, hP, hPs⟩
  · intro H
    exact qe (AddSubgroup.toZModSubmodule 2 H)
