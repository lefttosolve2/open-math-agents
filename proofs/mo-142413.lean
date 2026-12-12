import OMAStatements.S_mo_142413

namespace OMA.S_mo_142413

noncomputable section

private theorem incl_stage {N i j : ℕ} (h : i ≤ j) (X : Stage N i) :
    incl N j (stageMap N i j h X) = incl N i X :=
  DirectLimit.Algebra.of_f h X

private theorem exists_stage {N : ℕ} (a : Limit N) :
    ∃ (i : ℕ) (X : Stage N i), a = incl N i X :=
  DirectLimit.exists_eq_mk (stageMap N) a

private theorem mem_relations {N : ℕ} (P : Code N) {i : ℕ} (X : Stage N i) :
    incl N i X ∈ relations P ↔ X * P.projector i = X := by
  constructor
  · rintro ⟨j, Y, h, hY⟩
    change (⟦⟨j, Y⟩⟧ : Limit N) = ⟦⟨i, X⟩⟧ at h
    obtain ⟨k, hj, hi, he⟩ := Quotient.exact h
    exact (P.compatible i k hi X).mp
      (he ▸ (P.compatible j k hj Y).mpr hY)
  · intro hX
    exact ⟨i, X, rfl, hX⟩

private theorem quotient_simple {R : Type*} [Ring R] (I : Ideal R)
    (hI : I.IsMaximal) : IsSimpleModule R (R ⧸ I) :=
  isSimpleModule_iff_isCoatom.mpr hI.out

/-- A nonzero quotient class can be sent to the class of the identity. -/
private theorem inverse_mod_ideal {R : Type*} [Ring R] (I : Ideal R)
    (hI : I.IsMaximal) {a : R} (ha : a ∉ I) :
    ∃ b : R, b * a - 1 ∈ I := by
  let := quotient_simple I hI
  have hn : I.mkQ a ≠ 0 := by simpa using ha
  obtain ⟨b, hb⟩ := IsSimpleModule.toSpanSingleton_surjective R hn (I.mkQ 1)
  refine ⟨b, ?_⟩
  have hba : I.mkQ (b * a) = I.mkQ 1 := by
    change b • I.mkQ a = I.mkQ 1
    exact hb
  apply (Submodule.Quotient.mk_eq_zero I).mp
  change I.mkQ (b * a - 1) = 0
  rw [map_sub, hba, sub_self]

private theorem relations_maximal {N : ℕ} (P : Code N) : (relations P).IsMaximal := by
  let I := relations P
  have h1 : (1 : Limit N) ∉ I := by
    rw [← map_one (incl N 0), mem_relations, one_mul]
    exact P.proper 0
  rw [Ideal.isMaximal_def]
  refine ⟨fun he => h1 (by
    change 1 ∈ relations P
    rw [he]
    exact Submodule.mem_top), ?_⟩
  intro J hJ
  obtain ⟨a, haJ, haI⟩ : ∃ a : Limit N, a ∈ J ∧ a ∉ I := by
    by_contra! h
    exact (not_le_of_gt hJ) h
  obtain ⟨i, X, rfl⟩ := exists_stage a
  obtain ⟨j, hij, Y, hY⟩ := P.generates i X
    (fun hX => haI ((mem_relations P X).mpr hX))
  have hz := (mem_relations P _).mpr hY
  rw [map_sub, map_mul, incl_stage, map_one] at hz
  apply (Ideal.eq_top_iff_one J).mpr
  have hm := J.mul_mem_left (incl N j Y) haJ
  have hd := J.sub_mem hm (hJ.le hz)
  simpa using hd

/-- In a semisimple ring each left ideal is the fixed space of a right
multiplication by an idempotent. -/
private theorem exists_projector {R : Type*} [Ring R] [IsSemisimpleRing R]
    (I : Ideal R) :
    ∃ e : R, e * e = e ∧ ∀ x : R, x ∈ I ↔ x * e = x := by
  obtain ⟨f, hf⟩ := IsSemisimpleModule.extension_property
    I.subtype I.subtype_injective (LinearMap.id : I →ₗ[R] I)
  let e : R := (f 1 : I)
  have hmul (x : R) : (f x : R) = x * e := by
    simpa [e, smul_eq_mul] using
      congrArg (fun z : I => (z : R)) (f.map_smul x (1 : R))
  have heq (x : R) : x ∈ I ↔ x * e = x := by
    rw [← hmul]
    constructor
    · intro hx
      exact congrArg (fun z : I => (z : R)) (LinearMap.congr_fun hf ⟨x, hx⟩)
    · intro hx
      exact hx ▸ (f x).property
  exact ⟨e, (heq e).mp (f 1).property, heq⟩

private theorem code_of_maximal {N : ℕ} (I : Ideal (Limit N))
    (hI : I.IsMaximal) : ∃ P : Code N, relations P = I := by
  choose e he hed using fun n : ℕ => exists_projector (I.comap (incl N n).toRingHom)
  change ∀ (n : ℕ) (X : Stage N n), incl N n X ∈ I ↔ X * e n = X at hed
  have h1 : (1 : Limit N) ∉ I := fun h => hI.out.1 ((Ideal.eq_top_iff_one I).mpr h)
  let P : Code N :=
    { projector := e
      idempotent := he
      proper := fun n hn => h1 (by
        rw [← map_one (incl N n)]
        exact (hed n 1).mpr (by rw [hn, mul_one]))
      compatible := fun i j hij X => by
        rw [← hed j, ← hed i, incl_stage]
      generates := fun i X hX => by
        obtain ⟨b, hb⟩ := inverse_mod_ideal I hI (fun h => hX ((hed i X).mp h))
        obtain ⟨j, Y, rfl⟩ := exists_stage b
        let k := max i j
        refine ⟨k, le_max_left i j, stageMap N j k (le_max_right i j) Y, (hed k _).mp ?_⟩
        rwa [map_sub, map_mul, incl_stage, incl_stage, map_one] }
  refine ⟨P, ?_⟩
  ext a
  obtain ⟨i, X, rfl⟩ := exists_stage a
  rw [mem_relations]
  exact (hed i X).symm

private theorem equivalence_iff_generator {R : Type*} [Ring R] (I J : Ideal R)
    (hI : I.IsMaximal) (hJ : J.IsMaximal) :
    Nonempty ((R ⧸ I) ≃ₗ[R] (R ⧸ J)) ↔
      ∃ b : R, b ∉ J ∧ ∀ a : R, a ∈ I ↔ a * b ∈ J := by
  let := quotient_simple I hI
  let := quotient_simple J hJ
  have h1 : I.mkQ 1 ≠ 0 := by
    intro h
    exact hI.out.1 ((Ideal.eq_top_iff_one I).mpr (by simpa using h))
  have hsmul (a b : R) : a • J.mkQ b = J.mkQ (a * b) :=
    (J.mkQ.map_smul a b).symm
  constructor
  · rintro ⟨e⟩
    obtain ⟨b, hb⟩ := J.mkQ_surjective (e (I.mkQ 1))
    refine ⟨b, ?_, fun a => ?_⟩
    · intro h
      have hz : J.mkQ b = 0 := by simpa using h
      exact h1 (e.injective (hb.symm.trans (hz.trans e.map_zero.symm)))
    · have hmap : e (I.mkQ a) = J.mkQ (a * b) := by
        have ha1 : I.mkQ a = a • I.mkQ 1 := by
          simpa only [smul_eq_mul, mul_one] using I.mkQ.map_smul a (1 : R)
        rw [← hsmul, hb, ← map_smul, ← ha1]
      have hzero : I.mkQ a = 0 ↔ J.mkQ (a * b) = 0 :=
        ⟨fun h => hmap ▸ (h ▸ e.map_zero), fun h => e.injective (hmap.trans (h.trans e.map_zero.symm))⟩
      simpa using hzero
  · rintro ⟨b, hb, h⟩
    let f := LinearMap.toSpanSingleton R (R ⧸ J) (J.mkQ b)
    have hf : I ≤ LinearMap.ker f := fun a ha => by
      change a • J.mkQ b = 0
      rw [hsmul]
      simpa using (h a).mp ha
    let g := I.liftQ f hf
    have hg : g ≠ 0 := by
      intro hz
      have hc := LinearMap.congr_fun hz (I.mkQ 1)
      exact hb (by simpa [g, f] using hc)
    exact ⟨LinearEquiv.ofBijective g (LinearMap.bijective_of_ne_zero hg)⟩

private theorem codes_equiv {N : ℕ} (P Q : Code N) :
    Nonempty (Representation P ≃ₗ[Limit N] Representation Q) ↔ SameRepresentation P Q := by
  rw [equivalence_iff_generator (relations P) (relations Q)
    (relations_maximal P) (relations_maximal Q)]
  have htest (i j : ℕ) (X : Stage N i) (B : Stage N j) :
      incl N i X * incl N j B ∈ relations Q ↔
        let k := max i j
        let Z := stageMap N i k (le_max_left i j) X * stageMap N j k (le_max_right i j) B
        Z * Q.projector k = Z := by
    let k := max i j
    let Z := stageMap N i k (le_max_left i j) X * stageMap N j k (le_max_right i j) B
    have hZ : incl N k Z = incl N i X * incl N j B := by
      dsimp [Z]
      rw [map_mul, incl_stage, incl_stage]
    rw [← hZ, mem_relations]
  constructor
  · rintro ⟨b, hb, h⟩
    obtain ⟨j, B, rfl⟩ := exists_stage b
    refine ⟨j, B, ?_, fun i X => ?_⟩
    · simpa only [mem_relations] using hb
    · simpa only [mem_relations, htest] using h (incl N i X)
  · rintro ⟨j, B, hb, h⟩
    refine ⟨incl N j B, ?_, fun a => ?_⟩
    · simpa only [mem_relations] using hb
    · obtain ⟨i, X, rfl⟩ := exists_stage a
      simpa only [mem_relations, htest] using h i X

end

end OMA.S_mo_142413

open OMA.S_mo_142413 in
theorem OMA.solution : type_of% @OMA.S_mo_142413.main := by
  intro N _
  refine ⟨?_, codes_equiv⟩
  intro M _ _
  rw [isSimpleModule_iff_quot_maximal]
  constructor
  · rintro ⟨I, hI, e⟩
    obtain ⟨P, rfl⟩ := code_of_maximal I hI
    exact ⟨P, e⟩
  · rintro ⟨P, e⟩
    exact ⟨relations P, relations_maximal P, e⟩
