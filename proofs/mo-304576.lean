import OMAStatements.S_mo_304576

open CategoryTheory OMA.S_mo_304576

namespace OMA.P_mo_304576

variable {C : Type*} [Category C]

theorem factor (F : CategoryOfFibrantObjects C) {A B : C} (f : A ⟶ B) :
    ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
      j ≫ q = 𝟙 A ∧ isTrivFib F q ∧ F.isWeq j ∧ F.isFib p ∧
      j ≫ p = f ∧ RightHomotopic F (q ≫ f) p := by
  let P := F.pathObject B
  let V := F.binProd A B
  let m := P.prodXX.lift (V.fst ≫ f) V.snd
  have hid (X : C) : F.isWeq (𝟙 X) := F.isWeq_iso (Iso.refl X)
  have hd : F.isWeq P.d₀ :=
    F.twoOutOfThree_left P.refl_weq (P.refl_d₀.symm ▸ hid B)
  obtain ⟨D, hD, _⟩ := F.pullbackAlongFib m (P.prodXX.lift P.d₀ P.d₁) P.pair_fib
  obtain ⟨T, _, hT⟩ := F.pullbackAlongFib f P.d₀ P.d₀_fib
  let q := D.fst ≫ V.fst
  let p := D.fst ≫ V.snd
  have h₀ : q ≫ f = D.snd ≫ P.d₀ := by
    have h := congrArg (fun k => k ≫ P.prodXX.fst) D.comm
    simpa only [Category.assoc, q, m, BinProdData.lift_fst] using h
  have h₁ : p = D.snd ≫ P.d₁ := by
    have h := congrArg (fun k => k ≫ P.prodXX.snd) D.comm
    simpa only [Category.assoc, p, m, BinProdData.lift_snd] using h
  let a := T.lift q D.snd h₀
  have ha₀ : a ≫ T.fst = q := T.lift_fst _ _ _
  have ha₁ : a ≫ T.snd = D.snd := T.lift_snd _ _ _
  let v := V.lift T.fst (T.snd ≫ P.d₁)
  have hv : v ≫ m = T.snd ≫ P.prodXX.lift P.d₀ P.d₁ := by
    apply P.prodXX.lift_uniq
    · simp only [Category.assoc, m, BinProdData.lift_fst]
      rw [← Category.assoc, BinProdData.lift_fst, T.comm]
    · simp only [Category.assoc, m, v, BinProdData.lift_snd]
  let b := D.lift v T.snd hv
  have hb : b ≫ D.fst = v := D.lift_fst _ _ _
  have hb₀ : b ≫ q = T.fst := by
    rw [show q = D.fst ≫ V.fst from rfl, ← Category.assoc, hb]
    exact V.lift_fst _ _
  have hb₁ : b ≫ p = T.snd ≫ P.d₁ := by
    rw [show p = D.fst ≫ V.snd from rfl, ← Category.assoc, hb]
    exact V.lift_snd _ _
  have hb₂ : b ≫ D.snd = T.snd := D.lift_snd _ _ _
  let e : D.obj ≅ T.obj :=
    { hom := a
      inv := b
      hom_inv_id := by
        apply D.lift_uniq
        · apply V.lift_uniq
          · rw [Category.assoc (a ≫ b), Category.id_comp]
            change (a ≫ b) ≫ q = q
            rw [Category.assoc, hb₀, ha₀]
          · rw [Category.assoc (a ≫ b), Category.id_comp]
            change (a ≫ b) ≫ p = p
            rw [Category.assoc, hb₁, ← Category.assoc, ha₁, ← h₁]
        · simp only [Category.assoc, hb₂, ha₁, Category.id_comp]
      inv_hom_id := by
        apply T.lift_uniq
        · simp only [Category.assoc, ha₀, hb₀, Category.id_comp]
        · simp only [Category.assoc, ha₁, hb₂, Category.id_comp] }
  have hq : F.isWeq q := ha₀ ▸ F.twoOutOfThree_comp (F.isWeq_iso e) (hT hd)
  let u := V.lift (𝟙 A) f
  have hu : u ≫ m = (f ≫ P.refl) ≫ P.prodXX.lift P.d₀ P.d₁ := by
    apply P.prodXX.lift_uniq
    · simp only [Category.assoc, m, BinProdData.lift_fst, P.refl_d₀, Category.comp_id]
      rw [← Category.assoc, BinProdData.lift_fst, Category.id_comp]
    · simp only [Category.assoc, m, u, BinProdData.lift_snd, P.refl_d₁, Category.comp_id]
  let j := D.lift u (f ≫ P.refl) hu
  have hj : j ≫ D.fst = u := D.lift_fst _ _ _
  have hjq : j ≫ q = 𝟙 A := by
    rw [show q = D.fst ≫ V.fst from rfl, ← Category.assoc, hj]
    exact V.lift_fst _ _
  have hjp : j ≫ p = f := by
    rw [show p = D.fst ≫ V.snd from rfl, ← Category.assoc, hj]
    exact V.lift_snd _ _
  exact ⟨D.obj, j, q, p, hjq, ⟨F.isFib_comp hD (F.binProd_fst_fib A B), hq⟩,
    F.twoOutOfThree_right hq (hjq.symm ▸ hid A), F.isFib_comp hD (F.binProd_snd_fib A B),
    hjp, D.snd, h₀.symm, h₁.symm⟩

end OMA.P_mo_304576

theorem OMA.solution : type_of% @OMA.S_mo_304576.main := by
  refine ⟨?_, OMA.P_mo_304576.factor, ?_, ?_⟩
  · intro C inst F A
    constructor
    · constructor
      · intro h E p hp
        exact h p hp (𝟙 A)
      · intro h E B p hp f
        obtain ⟨pb, hfib, hweq⟩ := F.pullbackAlongFib f p hp.1
        obtain ⟨s, hs⟩ := h pb.fst ⟨hfib, hweq hp.2⟩
        refine ⟨s ≫ pb.snd, ?_⟩
        rw [Category.assoc, ← pb.comm, ← Category.assoc, hs, Category.id_comp]
    · intro bot init uniq
      constructor
      · intro h E Y p hp u v _
        obtain ⟨l, hl⟩ := h p hp v
        exact ⟨l, uniq _ _, hl⟩
      · intro h E B p hp f
        obtain ⟨l, _, hl⟩ := h p hp (init E) f (uniq _ _)
        exact ⟨l, hl⟩
  · intro C inst F A X Y hA w hw g
    obtain ⟨E, j, q, p, _, _, hj, hp, hcomp, hhom⟩ := OMA.P_mo_304576.factor F w
    have hwp : F.isWeq (j ≫ p) := hcomp.symm ▸ hw
    obtain ⟨l, hl⟩ := hA p ⟨hp, F.twoOutOfThree_left hj hwp⟩ g
    obtain ⟨H, H₀, H₁⟩ := hhom
    refine ⟨l ≫ q, l ≫ H, ?_, ?_⟩
    · rw [Category.assoc, H₀, Category.assoc]
    · rw [Category.assoc, H₁, hl]
  · intro C inst cyl A X i
    constructor
    · intro h Y f H hH
      exact h.2 H f hH
    · intro h
      refine ⟨?_, ?_⟩
      · simpa only [Functor.id_map] using (cyl.e₀.naturality i).symm
      · intro Y u v huv
        exact h v u huv
