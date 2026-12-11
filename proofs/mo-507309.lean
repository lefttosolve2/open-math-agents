import OMAStatements.S_mo_507309
import Mathlib

/-!
Pick `g ≠ 1`. If the extension attached to `g` had finitely many nonsplit places, weak
approximation and openness of norm cosets would make every idele a principal idele plus a
norm (local norms are onto at split places, with unit preimages for units), so its class
cokernel would be trivial, contradicting the bijection with the nontrivial group generated
by `g`. Hence that extension, and so `E` (finite fibers), has infinitely many nonsplit places,
and infinitely many places `v` of residue degree `f v ≠ 1`. For such `v` take an idele `a v`
supported at `v` with valuation `1`. If `a v - a w` is a norm (or the divisors differ by a
divisor norm) with `v ≠ w`, taking valuations at one place gives `f * k = 1`, impossible.
So the `a v` are distinct in the idele and divisor cokernels. Finiteness of the class
cokernel puts infinitely many `a v` in one class; their principal parts are then pairwise
distinct modulo principal norms.
-/

theorem OMA.solution : type_of% @OMA.S_mo_507309.main := by
  intro G _ _ _ E P M hfin hM
  classical
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have step : ∀ (X : OMA.S_mo_507309.NormData) (PX : X.Principal),
      PX.WeakApproximation → X.OpenNormCosets → X.nonsplit.Finite →
      ∀ x : X.LowerIdele, x ∈ PX.lower ⊔ X.ideleNorm.range := by
    intro X PX happ hopen hXfin x
    obtain ⟨y, hy⟩ := happ hXfin.toFinset
      (fun v => {b | x.1 v - b ∈ (X.norm v).range})
      (fun v _ => hopen v (x.1 v))
      (fun v _ => ⟨x.1 v, by
        change x.1 v - x.1 v ∈ (X.norm v).range
        rw [sub_self]
        exact zero_mem _⟩)
    have H : ∀ v, ∃ u : X.Upper v,
        X.norm v u = x.1 v - y.1.1 v ∧
        (v ∉ X.nonsplit → x.1 v - y.1.1 v ∈ X.lowerUnit v → u ∈ X.upperUnit v) := by
      intro v
      by_cases hv : v ∈ X.nonsplit
      · have hyv : x.1 v - y.1.1 v ∈ (X.norm v).range := hy v (hXfin.mem_toFinset.mpr hv)
        obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp hyv
        exact ⟨u, hu, fun h => absurd hv h⟩
      · have hv1 : v ∉ X.ramified := fun h => hv (Or.inl h)
        have hv2 : X.residueDegree v = 1 := by
          by_contra h
          exact hv (Or.inr h)
        by_cases hz : x.1 v - y.1.1 v ∈ X.lowerUnit v
        · obtain ⟨u, hu1, hu2⟩ := X.unitNorm_split v hv1 hv2 _ hz
          exact ⟨u, hu2, fun _ _ => hu1⟩
        · obtain ⟨u, hu⟩ := X.localNorm_split v hv1 hv2 (x.1 v - y.1.1 v)
          exact ⟨u, hu, fun _ h => absurd h hz⟩
    choose w hw1 hw2 using H
    have hzfin : {v | (x - y.1).1 v ∉ X.lowerUnit v}.Finite := (x - y.1).2
    have hwfin : {v | w v ∉ X.upperUnit v}.Finite := by
      refine (hXfin.union hzfin).subset ?_
      intro v hv
      by_contra hcon
      rw [Set.mem_union, not_or] at hcon
      have hv' : w v ∉ X.upperUnit v := hv
      have h3 : x.1 v - y.1.1 v ∈ X.lowerUnit v := not_not.mp hcon.2
      exact hv' (hw2 v hcon.1 h3)
    have hnorm : X.ideleNorm ⟨w, hwfin⟩ = x - y.1 := by
      apply Subtype.ext
      funext v
      exact hw1 v
    have hmem := AddSubgroup.add_mem_sup y.2 (AddMonoidHom.mem_range.mpr ⟨_, hnorm⟩)
    rw [add_sub_cancel] at hmem
    exact hmem
  have hX : (M g).extension.nonsplit.Infinite := by
    intro hXfin
    obtain ⟨e⟩ := hM g
    have htop := step (M g).extension (M g).principal (M g).approximation (M g).open_norm hXfin
    have hsub : ∀ q r : (M g).principal.ClassCokernel, q = r := by
      intro q r
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective q
      obtain ⟨x', rfl⟩ := QuotientAddGroup.mk_surjective r
      exact ((QuotientAddGroup.eq_zero_iff x).mpr (htop x)).trans
        ((QuotientAddGroup.eq_zero_iff x').mpr (htop x')).symm
    have h1 := hsub (e.symm ⟨g, Subgroup.mem_zpowers g⟩) (e.symm ⟨1, one_mem _⟩)
    have h2 := e.symm.injective h1
    exact hg (congrArg Subtype.val h2)
  have hE : E.nonsplit.Infinite := by
    intro hEfin
    exact hX ((hEfin.preimage' (fun v _ => (M g).finite_fiber v)).subset
      (fun v hv => (M g).nonsplit_below v hv))
  have hT : {v | E.residueDegree v ≠ 1}.Infinite := by
    intro hTfin
    exact hE ((E.ramified_finite.union hTfin).subset (fun v hv => hv))
  have hTi : Infinite ↥{v | E.residueDegree v ≠ 1} := Set.infinite_coe_iff.mpr hT
  have hdeg : ∀ v, E.residueDegree v ≠ 1 → ∀ k : ℤ, (E.residueDegree v : ℤ) * k ≠ 1 := by
    intro v hv k hk
    have hd : (E.residueDegree v : ℤ) ∣ 1 := Dvd.intro k hk
    have hd' : E.residueDegree v ∣ 1 := by exact_mod_cast hd
    exact hv (Nat.dvd_one.mp hd')
  have hπ : ∀ v, ∃ c : E.Lower v, E.lowerVal v c = 1 := fun v => E.lowerVal_surjective v 1
  choose π hπ using hπ
  have ha : ∀ v, ∃ x : E.LowerIdele, x.1 v = π v ∧ ∀ u, u ≠ v → x.1 u = 0 := by
    intro v
    have hsfin : {u | (Pi.single v (π v) : ∀ u, E.Lower u) u ∉ E.lowerUnit u}.Finite := by
      refine (Set.finite_singleton v).subset ?_
      intro u hu
      by_contra huv
      have hu' : (Pi.single v (π v) : ∀ u, E.Lower u) u ∉ E.lowerUnit u := hu
      rw [Pi.single_eq_of_ne huv] at hu'
      exact hu' (zero_mem _)
    exact ⟨⟨Pi.single v (π v), hsfin⟩, Pi.single_eq_same v (π v),
      fun u hu => Pi.single_eq_of_ne hu _⟩
  choose a ha1 ha2 using ha
  have hK : ∀ v, E.residueDegree v ≠ 1 → ∀ w, a v - a w ∈ E.ideleNorm.range → w = v := by
    intro v hv w hmem
    by_contra hwv
    obtain ⟨u, hu⟩ := AddMonoidHom.mem_range.mp hmem
    have h1 : E.norm v (u.1 v) = (a v).1 v - (a w).1 v := congrFun (congrArg Subtype.val hu) v
    rw [ha1 v, ha2 w v (Ne.symm hwv), sub_zero] at h1
    have h2 := congrArg (E.lowerVal v) h1
    rw [E.norm_valuation, hπ] at h2
    exact hdeg v hv _ h2
  have hI : Infinite E.IdeleCokernel := by
    refine Infinite.of_injective (fun v : {v | E.residueDegree v ≠ 1} =>
      (QuotientAddGroup.mk (a v.1) : E.IdeleCokernel)) ?_
    intro v w hvw
    have hvw' : (QuotientAddGroup.mk (a v.1) : E.IdeleCokernel) = QuotientAddGroup.mk (a w.1) :=
      hvw
    have h := QuotientAddGroup.eq.mp hvw'
    rw [neg_add_eq_sub] at h
    exact Subtype.ext (hK w.1 w.2 v.1 h)
  have hD : Infinite E.DivisorCokernel := by
    refine Infinite.of_injective (fun v : {v | E.residueDegree v ≠ 1} =>
      (QuotientAddGroup.mk (E.lowerDivisor (a v.1)) : E.DivisorCokernel)) ?_
    intro v w hvw
    have hvw' : (QuotientAddGroup.mk (E.lowerDivisor (a v.1)) : E.DivisorCokernel) =
        QuotientAddGroup.mk (E.lowerDivisor (a w.1)) := hvw
    have h := QuotientAddGroup.eq.mp hvw'
    by_contra hne
    obtain ⟨d, hd⟩ := AddMonoidHom.mem_range.mp h
    have h1 : (E.residueDegree w.1 : ℤ) * d.1 w.1 =
        -(E.lowerVal w.1 ((a v.1).1 w.1)) + E.lowerVal w.1 ((a w.1).1 w.1) :=
      congrFun (congrArg Subtype.val hd) w.1
    have hwv : w.1 ≠ v.1 := fun h => hne (Subtype.ext h.symm)
    rw [ha2 v.1 w.1 hwv, ha1, map_zero, hπ, neg_zero, zero_add] at h1
    exact hdeg w.1 w.2 _ h1
  have hPc : Infinite P.PrincipalCokernel := by
    have hFin : Finite P.ClassCokernel := hfin
    obtain ⟨f, hf⟩ : ∃ f : {v | E.residueDegree v ≠ 1} → P.ClassCokernel,
        ∀ v, f v = QuotientAddGroup.mk (a v.1) := ⟨_, fun _ => rfl⟩
    obtain ⟨c, hc⟩ := Finite.exists_infinite_fiber f
    obtain ⟨v0⟩ : Nonempty ↥(f ⁻¹' {c}) := inferInstance
    have H : ∀ v : ↥(f ⁻¹' {c}), ∃ l ∈ P.lower, ∃ u : E.UpperIdele,
        l + E.ideleNorm u = -a v0.1.1 + a v.1.1 := by
      intro v
      have e1 : f v.1 = c := v.2
      have e0 : f v0.1 = c := v0.2
      have h1 : f v0.1 = f v.1 := e0.trans e1.symm
      rw [hf, hf] at h1
      have h2 := QuotientAddGroup.eq.mp h1
      obtain ⟨l, hl, z, hz, hsum⟩ := AddSubgroup.mem_sup.mp h2
      obtain ⟨u, rfl⟩ := AddMonoidHom.mem_range.mp hz
      exact ⟨l, hl, u, hsum⟩
    choose l hl u hu using H
    refine Infinite.of_injective (fun v : ↥(f ⁻¹' {c}) =>
      (QuotientAddGroup.mk (⟨l v, hl v⟩ : P.lower) : P.PrincipalCokernel)) ?_
    intro v w hvw
    have hvw' : (QuotientAddGroup.mk (⟨l v, hl v⟩ : P.lower) : P.PrincipalCokernel) =
        QuotientAddGroup.mk (⟨l w, hl w⟩ : P.lower) := hvw
    have h := QuotientAddGroup.eq.mp hvw'
    obtain ⟨t, ht⟩ := AddMonoidHom.mem_range.mp h
    have ht' : E.ideleNorm t.1 = -l v + l w := congrArg Subtype.val ht
    have e1 : E.ideleNorm (u w) = -a v0.1.1 + a w.1.1 - l w := by
      rw [← hu w]
      abel
    have e2 : E.ideleNorm (u v) = -a v0.1.1 + a v.1.1 - l v := by
      rw [← hu v]
      abel
    have hmem : a w.1.1 - a v.1.1 ∈ E.ideleNorm.range := by
      refine AddMonoidHom.mem_range.mpr ⟨t.1 + u w - u v, ?_⟩
      rw [map_sub, map_add, ht', e1, e2]
      abel
    have hfin2 := hK w.1.1 w.1.2 v.1.1 hmem
    exact Subtype.ext (Subtype.ext hfin2)
  exact ⟨hE, hD, hI, hPc⟩
