import OMAStatements.S_mo_304576

open CategoryTheory OMA.S_mo_304576

private lemma brownFactorization :
    ∀ {C : Type*} [Category C] (F : CategoryOfFibrantObjects C) {A B : C} (f : A ⟶ B),
      ∃ (E : C) (j : A ⟶ E) (q : E ⟶ A) (p : E ⟶ B),
        j ≫ q = 𝟙 A ∧
        isTrivFib F q ∧
        F.isWeq j ∧
        F.isFib p ∧
        j ≫ p = f ∧
        RightHomotopic F (q ≫ f) p := by
  intro C _ F A B f
  let PB := F.pathObject B
  let prodAB := F.binProd A B
  let prodBB := PB.prodXX
  let k : prodAB.obj ⟶ prodBB.obj := prodBB.lift (prodAB.fst ≫ f) prodAB.snd
  let pair : PB.obj ⟶ prodBB.obj := prodBB.lift PB.d₀ PB.d₁
  rcases F.pullbackAlongFib k pair PB.pair_fib with ⟨pb, hpb_fib, _⟩
  let q : pb.obj ⟶ A := pb.fst ≫ prodAB.fst
  let p : pb.obj ⟶ B := pb.fst ≫ prodAB.snd
  have hq_fib : F.isFib q := F.isFib_comp hpb_fib (F.binProd_fst_fib A B)
  have hp_fib : F.isFib p := F.isFib_comp hpb_fib (F.binProd_snd_fib A B)
  have hcomm_j : prodAB.lift (𝟙 A) f ≫ k = (f ≫ PB.refl) ≫ pair := by
    apply prodBB.lift_uniq
    · calc (prodAB.lift (𝟙 A) f ≫ k) ≫ prodBB.fst
          = prodAB.lift (𝟙 A) f ≫ (k ≫ prodBB.fst) := Category.assoc _ _ _
        _ = prodAB.lift (𝟙 A) f ≫ (prodAB.fst ≫ f) := by rw [prodBB.lift_fst]
        _ = (prodAB.lift (𝟙 A) f ≫ prodAB.fst) ≫ f := (Category.assoc _ _ _).symm
        _ = 𝟙 A ≫ f := by rw [prodAB.lift_fst]
        _ = f := Category.id_comp _
        _ = f ≫ 𝟙 B := (Category.comp_id _).symm
        _ = f ≫ (PB.refl ≫ PB.d₀) := by rw [PB.refl_d₀]
        _ = (f ≫ PB.refl) ≫ PB.d₀ := (Category.assoc _ _ _).symm
        _ = (f ≫ PB.refl) ≫ (pair ≫ prodBB.fst) := by rw [prodBB.lift_fst]
        _ = ((f ≫ PB.refl) ≫ pair) ≫ prodBB.fst := (Category.assoc _ _ _).symm
    · calc (prodAB.lift (𝟙 A) f ≫ k) ≫ prodBB.snd
          = prodAB.lift (𝟙 A) f ≫ (k ≫ prodBB.snd) := Category.assoc _ _ _
        _ = prodAB.lift (𝟙 A) f ≫ prodAB.snd := by rw [prodBB.lift_snd]
        _ = f := prodAB.lift_snd _ _
        _ = f ≫ 𝟙 B := (Category.comp_id _).symm
        _ = f ≫ (PB.refl ≫ PB.d₁) := by rw [PB.refl_d₁]
        _ = (f ≫ PB.refl) ≫ PB.d₁ := (Category.assoc _ _ _).symm
        _ = (f ≫ PB.refl) ≫ (pair ≫ prodBB.snd) := by rw [prodBB.lift_snd]
        _ = ((f ≫ PB.refl) ≫ pair) ≫ prodBB.snd := (Category.assoc _ _ _).symm
  let j : A ⟶ pb.obj := pb.lift (prodAB.lift (𝟙 A) f) (f ≫ PB.refl) hcomm_j
  have hj_q : j ≫ q = 𝟙 A := by
    calc j ≫ (pb.fst ≫ prodAB.fst) = (j ≫ pb.fst) ≫ prodAB.fst := (Category.assoc _ _ _).symm
      _ = prodAB.lift (𝟙 A) f ≫ prodAB.fst := by rw [pb.lift_fst]
      _ = 𝟙 A := prodAB.lift_fst _ _
  have hj_p : j ≫ p = f := by
    calc j ≫ (pb.fst ≫ prodAB.snd) = (j ≫ pb.fst) ≫ prodAB.snd := (Category.assoc _ _ _).symm
      _ = prodAB.lift (𝟙 A) f ≫ prodAB.snd := by rw [pb.lift_fst]
      _ = f := prodAB.lift_snd _ _
  have hpb_d₀ : pb.snd ≫ PB.d₀ = q ≫ f := by
    calc pb.snd ≫ PB.d₀ = pb.snd ≫ (pair ≫ prodBB.fst) := by rw [prodBB.lift_fst]
      _ = (pb.snd ≫ pair) ≫ prodBB.fst := (Category.assoc _ _ _).symm
      _ = (pb.fst ≫ k) ≫ prodBB.fst := by rw [pb.comm]
      _ = pb.fst ≫ (k ≫ prodBB.fst) := Category.assoc _ _ _
      _ = pb.fst ≫ (prodAB.fst ≫ f) := by rw [prodBB.lift_fst]
      _ = q ≫ f := (Category.assoc _ _ _).symm
  have hpb_d₁ : pb.snd ≫ PB.d₁ = p := by
    calc pb.snd ≫ PB.d₁ = pb.snd ≫ (pair ≫ prodBB.snd) := by rw [prodBB.lift_snd]
      _ = (pb.snd ≫ pair) ≫ prodBB.snd := (Category.assoc _ _ _).symm
      _ = (pb.fst ≫ k) ≫ prodBB.snd := by rw [pb.comm]
      _ = pb.fst ≫ (k ≫ prodBB.snd) := Category.assoc _ _ _
      _ = pb.fst ≫ prodAB.snd := by rw [prodBB.lift_snd]
  have hd₀_weq : F.isWeq PB.d₀ := by
    apply F.twoOutOfThree_left PB.refl_weq
    rw [PB.refl_d₀]
    exact F.isWeq_iso (Iso.refl B)
  rcases F.pullbackAlongFib f PB.d₀ PB.d₀_fib with ⟨pb₀, _, hpb₀_weq⟩
  have hpb₀_fst_weq : F.isWeq pb₀.fst := hpb₀_weq hd₀_weq
  have hcomm₀ : q ≫ f = pb.snd ≫ PB.d₀ := hpb_d₀.symm
  have hcomm₁ : prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ k = pb₀.snd ≫ pair := by
    apply prodBB.lift_uniq
    · calc (prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ k) ≫ prodBB.fst
          = prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ (k ≫ prodBB.fst) := Category.assoc _ _ _
        _ = prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ (prodAB.fst ≫ f) := by rw [prodBB.lift_fst]
        _ = (prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ prodAB.fst) ≫ f := (Category.assoc _ _ _).symm
        _ = pb₀.fst ≫ f := by rw [prodAB.lift_fst]
        _ = pb₀.snd ≫ PB.d₀ := pb₀.comm
        _ = pb₀.snd ≫ (pair ≫ prodBB.fst) := by rw [prodBB.lift_fst]
        _ = (pb₀.snd ≫ pair) ≫ prodBB.fst := (Category.assoc _ _ _).symm
    · calc (prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ k) ≫ prodBB.snd
          = prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ (k ≫ prodBB.snd) := Category.assoc _ _ _
        _ = prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ prodAB.snd := by rw [prodBB.lift_snd]
        _ = pb₀.snd ≫ PB.d₁ := prodAB.lift_snd _ _
        _ = pb₀.snd ≫ (pair ≫ prodBB.snd) := by rw [prodBB.lift_snd]
        _ = (pb₀.snd ≫ pair) ≫ prodBB.snd := (Category.assoc _ _ _).symm
  let φ : pb.obj ⟶ pb₀.obj := pb₀.lift q pb.snd hcomm₀
  let ψ : pb₀.obj ⟶ pb.obj := pb.lift (prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁)) pb₀.snd hcomm₁
  have hφψ : φ ≫ ψ = 𝟙 pb.obj := by
    apply pb.lift_uniq
    · apply prodAB.lift_uniq
      · calc ((φ ≫ ψ) ≫ pb.fst) ≫ prodAB.fst
            = φ ≫ (ψ ≫ pb.fst) ≫ prodAB.fst := by simp only [Category.assoc]
          _ = φ ≫ prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ prodAB.fst := by rw [pb.lift_fst]
          _ = φ ≫ pb₀.fst := by rw [prodAB.lift_fst]
          _ = q := pb₀.lift_fst _ _ _
          _ = 𝟙 pb.obj ≫ (pb.fst ≫ prodAB.fst) := (Category.id_comp _).symm
          _ = (𝟙 pb.obj ≫ pb.fst) ≫ prodAB.fst := (Category.assoc _ _ _).symm
      · calc ((φ ≫ ψ) ≫ pb.fst) ≫ prodAB.snd
            = φ ≫ (ψ ≫ pb.fst) ≫ prodAB.snd := by simp only [Category.assoc]
          _ = φ ≫ prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ prodAB.snd := by rw [pb.lift_fst]
          _ = φ ≫ (pb₀.snd ≫ PB.d₁) := by rw [prodAB.lift_snd]
          _ = (φ ≫ pb₀.snd) ≫ PB.d₁ := (Category.assoc _ _ _).symm
          _ = pb.snd ≫ PB.d₁ := by rw [pb₀.lift_snd]
          _ = p := hpb_d₁
          _ = 𝟙 pb.obj ≫ (pb.fst ≫ prodAB.snd) := (Category.id_comp _).symm
          _ = (𝟙 pb.obj ≫ pb.fst) ≫ prodAB.snd := (Category.assoc _ _ _).symm
    · calc (φ ≫ ψ) ≫ pb.snd = φ ≫ (ψ ≫ pb.snd) := Category.assoc _ _ _
        _ = φ ≫ pb₀.snd := by rw [pb.lift_snd]
        _ = pb.snd := pb₀.lift_snd _ _ _
        _ = 𝟙 pb.obj ≫ pb.snd := (Category.id_comp _).symm
  have hψφ : ψ ≫ φ = 𝟙 pb₀.obj := by
    apply pb₀.lift_uniq
    · calc (ψ ≫ φ) ≫ pb₀.fst = ψ ≫ (φ ≫ pb₀.fst) := Category.assoc _ _ _
        _ = ψ ≫ (pb.fst ≫ prodAB.fst) := by rw [pb₀.lift_fst]
        _ = (ψ ≫ pb.fst) ≫ prodAB.fst := (Category.assoc _ _ _).symm
        _ = prodAB.lift pb₀.fst (pb₀.snd ≫ PB.d₁) ≫ prodAB.fst := by rw [pb.lift_fst]
        _ = pb₀.fst := prodAB.lift_fst _ _
        _ = 𝟙 pb₀.obj ≫ pb₀.fst := (Category.id_comp _).symm
    · calc (ψ ≫ φ) ≫ pb₀.snd = ψ ≫ (φ ≫ pb₀.snd) := Category.assoc _ _ _
        _ = ψ ≫ pb.snd := by rw [pb₀.lift_snd]
        _ = pb₀.snd := pb.lift_snd _ _ _
        _ = 𝟙 pb₀.obj ≫ pb₀.snd := (Category.id_comp _).symm
  let e : pb.obj ≅ pb₀.obj := ⟨φ, ψ, hφψ, hψφ⟩
  have hq_weq : F.isWeq q := by
    have hq_eq : e.hom ≫ pb₀.fst = q := pb₀.lift_fst q pb.snd hcomm₀
    rw [← hq_eq]
    exact F.twoOutOfThree_comp (F.isWeq_iso e) hpb₀_fst_weq
  have hj_weq : F.isWeq j := by
    apply F.twoOutOfThree_right hq_weq
    rw [hj_q]
    exact F.isWeq_iso (Iso.refl A)
  exact ⟨pb.obj, j, q, p, hj_q, ⟨hq_fib, hq_weq⟩, hj_weq, hp_fib, hj_p, ⟨pb.snd, hpb_d₀, hpb_d₁⟩⟩

theorem OMA.solution : type_of% @OMA.S_mo_304576.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part 1: Equivalence of cofibrant projectivity, sections of trivial fibrations, and initial-object LLP
    intro C _ F A
    refine ⟨?_, ?_⟩
    · constructor
      · intro hA E p hp
        exact hA p hp (𝟙 A)
      · intro hSec E B p hp f
        rcases F.pullbackAlongFib f p hp.1 with ⟨pb, hpb_fib, hpb_weq⟩
        have hpb_triv : isTrivFib F pb.fst := ⟨hpb_fib, hpb_weq hp.2⟩
        rcases hSec pb.fst hpb_triv with ⟨s, hs⟩
        refine ⟨s ≫ pb.snd, ?_⟩
        calc (s ≫ pb.snd) ≫ p = s ≫ (pb.snd ≫ p) := Category.assoc _ _ _
          _ = s ≫ (pb.fst ≫ f) := by rw [pb.comm]
          _ = (s ≫ pb.fst) ≫ f := (Category.assoc _ _ _).symm
          _ = 𝟙 A ≫ f := by rw [hs]
          _ = f := Category.id_comp _
    · intro bot init huniq
      constructor
      · intro hA E Y p hp u v huv
        rcases hA p hp v with ⟨l, hl⟩
        exact ⟨l, huniq (init A ≫ l) u, hl⟩
      · intro hCof E B p hp f
        have hcomm : init E ≫ p = init A ≫ f := huniq _ _
        rcases hCof p hp (init E) f hcomm with ⟨l, _, hl⟩
        exact ⟨l, hl⟩
  · -- Part 2: Brown's Factorization Lemma
    exact @brownFactorization
  · -- Part 3: Homotopy surjectivity of Hom(A, -) along weak equivalences for cofibrant A
    intro C _ F A X Y hA w hw g
    rcases brownFactorization F w with ⟨E, j, q, p, hj_q, _, hj_weq, hp_fib, hj_p, hR⟩
    have hp_weq : F.isWeq p := by
      apply F.twoOutOfThree_left hj_weq
      rw [hj_p]
      exact hw
    rcases hA p ⟨hp_fib, hp_weq⟩ g with ⟨g', hg'⟩
    rcases hR with ⟨h, hd₀, hd₁⟩
    refine ⟨g' ≫ q, g' ≫ h, ?_, ?_⟩
    · calc (g' ≫ h) ≫ (F.pathObject Y).d₀
          = g' ≫ (h ≫ (F.pathObject Y).d₀) := Category.assoc _ _ _
        _ = g' ≫ (q ≫ w) := by rw [hd₀]
        _ = (g' ≫ q) ≫ w := (Category.assoc _ _ _).symm
    · calc (g' ≫ h) ≫ (F.pathObject Y).d₁
          = g' ≫ (h ≫ (F.pathObject Y).d₁) := Category.assoc _ _ _
        _ = g' ≫ p := by rw [hd₁]
        _ = g := hg'
  · -- Part 4: Kamps–Porter Cylinder Characterization: weak pushout iff HEP
    intro C _ cyl A X i
    constructor
    · intro hWP Y f H hcomm
      exact hWP.2 H f hcomm
    · intro hHEP
      refine ⟨(cyl.e₀.naturality i).symm, ?_⟩
      intro Y u v huv
      exact hHEP v u huv
