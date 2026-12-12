import OMAStatements.S_mo_142413

open OMA.S_mo_142413

namespace OMA.P_mo_142413

lemma map_incl {N i j : ℕ} (h : i ≤ j) (X : Stage N i) :
    incl N j (stageMap N i j h X) = incl N i X :=
  DirectLimit.Algebra.of_f h X

lemma mem_rel {N : ℕ} (P : Code N) (i : ℕ) (X : Stage N i) :
    incl N i X ∈ relations P ↔ X * P.projector i = X := by
  constructor
  · rintro ⟨j, Y, h, hY⟩
    change (⟦⟨j, Y⟩⟧ : Limit N) = ⟦⟨i, X⟩⟧ at h
    obtain ⟨k, hj, hi, he⟩ := Quotient.eq.mp h
    apply (P.compatible i k hi X).mp
    rw [← he]
    exact (P.compatible j k hj Y).mpr hY
  · intro h
    exact ⟨i, X, rfl, h⟩

lemma one_not_rel {N : ℕ} (P : Code N) : (1 : Limit N) ∉ relations P := by
  rw [← map_one (incl N 0), mem_rel, one_mul]
  exact P.proper 0

lemma rel_max {N : ℕ} (P : Code N) : (relations P).IsMaximal := by
  refine Ideal.isMaximal_iff.mpr ⟨one_not_rel P, ?_⟩
  intro J x hJ hx hxJ
  obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) x
  change incl N i X ∈ J at hxJ
  change incl N i X ∉ relations P at hx
  obtain ⟨j, h, Y, hY⟩ := P.generates i X (fun e => hx ((mem_rel P i X).mpr e))
  have hD := hJ ((mem_rel P j _).mpr hY)
  rw [map_sub, map_mul, map_one, map_incl h] at hD
  have hM := J.mul_mem_left (incl N j Y) hxJ
  exact (J.sub_mem_iff_right hM).mp hD

lemma code_of_max {N : ℕ} (I : Ideal (Limit N)) (hI : I.IsMaximal) :
    ∃ P : Code N, relations P = I := by
  classical
  have hp (n : ℕ) : ∃ e : Stage N n, e * e = e ∧
      ∀ X : Stage N n, incl N n X ∈ I ↔ X * e = X := by
    obtain ⟨e, he, hspan⟩ := IsSemisimpleRing.ideal_eq_span_idempotent (I.comap (incl N n))
    refine ⟨e, he, fun X => ?_⟩
    change X ∈ I.comap (incl N n) ↔ _
    rw [hspan, Ideal.mem_span_singleton']
    constructor
    · rintro ⟨a, rfl⟩
      rw [mul_assoc, he.eq]
    · intro h
      exact ⟨X, h⟩
  choose p hp hmem using hp
  have hn : (1 : Limit N) ∉ I := (Ideal.isMaximal_iff.mp hI).1
  let P : Code N :=
    { projector := p
      idempotent := hp
      proper := fun n h => hn (by
        rw [← map_one (incl N n), hmem, h, mul_one])
      compatible := fun i j h X => by rw [← hmem, ← hmem, map_incl h]
      generates := fun i X hx => by
        have hx' : incl N i X ∉ I := fun h => hx ((hmem i X).mp h)
        have htop : (1 : Limit N) ∈ Ideal.span {incl N i X} ⊔ I :=
          (Ideal.isMaximal_iff.mp hI).2 _ _ le_sup_right hx'
            ((le_sup_left : Ideal.span {incl N i X} ≤ Ideal.span {incl N i X} ⊔ I)
              (Ideal.mem_span_singleton_self _))
        obtain ⟨a, b, hb, hab⟩ := Ideal.mem_span_singleton_sup.mp htop
        obtain ⟨l, A, ha⟩ := DirectLimit.exists_eq_mk (stageMap N) a
        change a = incl N l A at ha
        let j := max i l
        refine ⟨j, le_max_left _ _, stageMap N l j (le_max_right _ _) A, ?_⟩
        apply (hmem j _).mp
        rw [map_sub, map_mul, map_one, map_incl, map_incl, ← ha]
        have he : a * incl N i X - 1 = -b := by
          rw [← hab, sub_add_eq_sub_sub, sub_self, zero_sub]
        rw [he]
        exact I.neg_mem hb }
  refine ⟨P, ?_⟩
  ext x
  obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) x
  change incl N i X ∈ relations P ↔ incl N i X ∈ I
  rw [mem_rel]
  exact (hmem i X).symm

lemma change_ker {N : ℕ} (P Q : Code N) (j : ℕ) (B : Stage N j) :
    (∀ i (X : Stage N i), X * P.projector i = X ↔
      let k := max i j
      let Z := stageMap N i k (le_max_left i j) X * stageMap N j k (le_max_right i j) B
      Z * Q.projector k = Z) ↔
    LinearMap.ker (LinearMap.toSpanSingleton (Limit N) (Representation Q)
      ((relations Q).mkQ (incl N j B))) = relations P := by
  have h (i : ℕ) (X : Stage N i) :
      incl N i X ∈ LinearMap.ker (LinearMap.toSpanSingleton (Limit N) (Representation Q)
        ((relations Q).mkQ (incl N j B))) ↔
      let k := max i j
      let Z := stageMap N i k (le_max_left i j) X * stageMap N j k (le_max_right i j) B
      Z * Q.projector k = Z := by
    simp only [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, Submodule.mkQ_apply]
    rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, smul_eq_mul,
      ← map_incl (le_max_left i j) X, ← map_incl (le_max_right i j) B, ← map_mul, mem_rel]
  constructor
  · intro hh
    ext x
    obtain ⟨i, X, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) x
    change incl N i X ∈ _ ↔ incl N i X ∈ relations P
    rw [h, mem_rel]
    exact (hh i X).symm
  · intro hh i X
    rw [← h, hh, mem_rel]

end OMA.P_mo_142413

open OMA.P_mo_142413

theorem OMA.solution : type_of% @OMA.S_mo_142413.main := by
  intro N _
  constructor
  · intro M _ _
    rw [isSimpleModule_iff_quot_maximal]
    constructor
    · rintro ⟨I, hI, e⟩
      obtain ⟨P, rfl⟩ := code_of_max I hI
      exact ⟨P, e⟩
    · rintro ⟨P, e⟩
      exact ⟨relations P, rel_max P, e⟩
  · intro P Q
    constructor
    · rintro ⟨e⟩
      obtain ⟨b, hb⟩ := (relations Q).mkQ_surjective (e ((relations P).mkQ 1))
      obtain ⟨j, B, rfl⟩ := DirectLimit.exists_eq_mk (stageMap N) b
      change (relations Q).mkQ (incl N j B) = _ at hb
      have hb' : (relations Q).mkQ (incl N j B) ≠ 0 := by
        rw [hb, ne_eq, map_eq_zero_iff e e.injective, Submodule.mkQ_apply,
          Submodule.Quotient.mk_eq_zero]
        exact one_not_rel P
      refine ⟨j, B, fun h => hb' (by simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_rel] using h), ?_⟩
      apply (change_ker P Q j B).mpr
      ext x
      rw [LinearMap.mem_ker, LinearMap.toSpanSingleton_apply, hb, ← map_smul,
        ← map_smul, smul_eq_mul, mul_one, map_eq_zero_iff e e.injective,
        Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    · rintro ⟨j, B, hB, h⟩
      have hs : IsSimpleModule (Limit N) (Representation Q) :=
        isSimpleModule_iff_isCoatom.mpr (Ideal.isMaximal_def.mp (rel_max Q))
      have hn : (relations Q).mkQ (incl N j B) ≠ 0 := by
        simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, mem_rel] using hB
      let f := LinearMap.toSpanSingleton (Limit N) (Representation Q) ((relations Q).mkQ (incl N j B))
      have hf : Function.Surjective f := IsSimpleModule.toSpanSingleton_surjective _ hn
      have hk : LinearMap.ker f = relations P := (change_ker P Q j B).mp h
      have e := f.quotKerEquivOfSurjective hf
      rw [hk] at e
      exact ⟨e⟩
