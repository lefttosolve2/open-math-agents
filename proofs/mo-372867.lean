import OMAStatements.S_mo_372867

namespace OMA.P_mo_372867

open OMA.S_mo_372867 CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open scoped Classical

private abbrev X : TopCat.{0} := TopCat.of ℚ

private abbrev JIdx : Type := { p : ℚ × ℚ // p.1 < p.2 }

private noncomputable def beta (j : JIdx) : ℝ :=
  (j.1.1 : ℝ) + ((j.1.2 : ℝ) - (j.1.1 : ℝ)) / Real.sqrt 2

private lemma beta_irrational (j : JIdx) : Irrational (beta j) := by
  have hsub : ((j.1.2 - j.1.1 : ℚ) : ℝ) = (j.1.2 : ℝ) - (j.1.1 : ℝ) := by push_cast; rfl
  have hne : (j.1.2 - j.1.1 : ℚ) ≠ 0 := sub_ne_zero.mpr j.2.ne'
  have h1 : Irrational (((j.1.2 - j.1.1 : ℚ) : ℝ) / Real.sqrt 2) :=
    irrational_sqrt_two.ratCast_div hne
  have h2 : Irrational ((j.1.1 : ℝ) + ((j.1.2 - j.1.1 : ℚ) : ℝ) / Real.sqrt 2) :=
    h1.ratCast_add j.1.1
  simpa [beta, hsub] using h2

private lemma beta_mem_Ioo (j : JIdx) : (j.1.1 : ℝ) < beta j ∧ beta j < (j.1.2 : ℝ) := by
  have hlt : (j.1.1 : ℝ) < (j.1.2 : ℝ) := by exact_mod_cast j.2
  have hdiff : (0 : ℝ) < (j.1.2 : ℝ) - (j.1.1 : ℝ) := sub_pos.mpr hlt
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hsqrt_pos : (0 : ℝ) < Real.sqrt 2 := by positivity
  unfold beta
  refine ⟨by linarith [div_pos hdiff hsqrt_pos], ?_⟩
  have hdiv_lt : ((j.1.2 : ℝ) - (j.1.1 : ℝ)) / Real.sqrt 2 < (j.1.2 : ℝ) - (j.1.1 : ℝ) := by
    rw [div_lt_iff₀ hsqrt_pos]
    nlinarith
  linarith

private def K (j : JIdx) (n : ℕ) : Set ℚ :=
  { q : ℚ | (q : ℝ) < beta j - 1 / ((n : ℝ) + 1) ∨ beta j + 1 / ((n : ℝ) + 1) < (q : ℝ) }

private lemma Ko (j : JIdx) (n : ℕ) : IsOpen (K j n) := by
  have h1 : IsOpen (Set.Iio (beta j - 1 / ((n : ℝ) + 1)) ∪ Set.Ioi (beta j + 1 / ((n : ℝ) + 1))) :=
    isOpen_Iio.union isOpen_Ioi
  exact h1.preimage Rat.continuous_coe_real

private abbrev KO (j : JIdx) (n : ℕ) : Opens X := ⟨K j n, Ko j n⟩

private lemma Km (j : JIdx) {n m : ℕ} (h : n ≤ m) : K j n ⊆ K j m := by
  intro q hq
  have hle : 1 / ((m : ℝ) + 1) ≤ 1 / ((n : ℝ) + 1) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (n : ℝ) ≤ (m : ℝ) := by exact_mod_cast h
    linarith
  rcases hq with hlt | hgt
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

private lemma Ku (j : JIdx) : ⋃ n : ℕ, K j n = Set.univ := by
  ext q
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  have hne : (q : ℝ) ≠ beta j := (beta_irrational j).ne_rat q |>.symm
  have hpos : 0 < |(q : ℝ) - beta j| := abs_pos.mpr (sub_ne_zero.mpr hne)
  obtain ⟨n, hn⟩ := exists_nat_gt (1 / |(q : ℝ) - beta j|)
  refine ⟨n, ?_⟩
  have hinv : 1 / ((n : ℝ) + 1) < |(q : ℝ) - beta j| := by
    have hn1 : 1 / |(q : ℝ) - beta j| < (n : ℝ) + 1 := by linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have h1 := (div_lt_iff₀ hpos).mp hn1
    linarith
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [abs_of_neg (sub_neg.mpr hlt)] at hinv
    exact Or.inl (by linarith)
  · rw [abs_of_pos (sub_pos.mpr hgt)] at hinv
    exact Or.inr (by linarith)

private lemma exists_notMem_K_of_open_nhds_zero {U : Set ℚ} (hU : IsOpen U)
    (h0 : (0 : ℚ) ∈ U) (α : JIdx → ℕ) :
    ∃ (j : JIdx) (q : ℚ), q ∈ U ∧ q ∉ K j (α j) := by
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU 0 h0
  obtain ⟨b, hb0, hbε⟩ := exists_rat_btwn hε
  have hb_pos : (0 : ℚ) < b := by exact_mod_cast hb0
  set j : JIdx := ⟨(-b, b), by linarith⟩
  have hbeta := beta_mem_Ioo j
  have hlo_lt_hi : max ((-b : ℚ) : ℝ) (beta j - 1 / ((α j : ℝ) + 1)) <
      min (b : ℝ) (beta j + 1 / ((α j : ℝ) + 1)) := by
    have hr : (0 : ℝ) < 1 / ((α j : ℝ) + 1) := by positivity
    simp only [lt_min_iff, max_lt_iff]
    exact ⟨⟨by exact_mod_cast j.2, by linarith [hbeta.2]⟩,
      ⟨by linarith [hbeta.1], by linarith⟩⟩
  obtain ⟨q, hq_lo, hq_hi⟩ := exists_rat_btwn hlo_lt_hi
  have hq_gt_negb : ((-b : ℚ) : ℝ) < (q : ℝ) := lt_of_le_of_lt (le_max_left _ _) hq_lo
  have hq_lt_b : (q : ℝ) < (b : ℝ) := lt_of_lt_of_le hq_hi (min_le_left _ _)
  have hq_ball : q ∈ Metric.ball (0 : ℚ) ε := by
    rw [Metric.mem_ball, Rat.dist_eq, Rat.cast_zero, sub_zero, abs_lt]
    push_cast at hq_gt_negb
    exact ⟨by linarith, by linarith⟩
  have hq_notK : q ∉ K j (α j) := by
    have h1 : beta j - 1 / ((α j : ℝ) + 1) < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq_lo
    have h2 : (q : ℝ) < beta j + 1 / ((α j : ℝ) + 1) := lt_of_lt_of_le hq_hi (min_le_right _ _)
    intro hmem
    rcases hmem with hlt | hgt <;> linarith
  exact ⟨j, q, hball hq_ball, hq_notK⟩

/-- Subgroup of locally constant `ℤ`-valued functions on `U` vanishing outside `K`. -/
private def sG (K : Set ℚ) (U : Opens X) : AddSubgroup (LocallyConstant U ℤ) where
  carrier := { f | ∀ x : U, x.1 ∉ K → f x = 0 }
  zero_mem' _ _ := rfl
  add_mem' := fun {f g} hf hg x hx => by
    change f x + g x = 0
    rw [hf x hx, hg x hx, add_zero]
  neg_mem' := fun {f} hf x hx => by
    change -(f x) = 0
    rw [hf x hx, neg_zero]

private def restrictSubGroup (K : Set ℚ) {U V : Opens X} (h : V ≤ U) :
    sG K U →+ sG K V where
  toFun f :=
    ⟨⟨fun x => f.1 ⟨x.1, h x.2⟩, f.1.isLocallyConstant.comp_continuous (continuous_inclusion h)⟩,
      fun x hx => f.2 ⟨x.1, h x.2⟩ hx⟩
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

private def sP (K : Set ℚ) : TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of (sG K U.unop)
  map i := AddCommGrpCat.ofHom (restrictSubGroup K i.unop.le)
  map_id U := by ext f x; rfl
  map_comp f g := by ext s x; rfl

private lemma sP_isSheaf (K : Set ℚ) : (sP K).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  have hagree : ∀ (i j : ι) (x : ℚ) (hi : x ∈ U i) (hj : x ∈ U j),
      (sf i).1 ⟨x, hi⟩ = (sf j).1 ⟨x, hj⟩ := by
    intro i j x hi hj
    exact congrArg (fun f : sG K (U i ⊓ U j) => f.1 ⟨x, ⟨hi, hj⟩⟩) (hcomp i j)
  let gfun : ↥(iSup U) → ℤ := fun x =>
    let i := (Opens.mem_iSup.mp x.2).choose
    (sf i).1 ⟨x.1, (Opens.mem_iSup.mp x.2).choose_spec⟩
  have hgfun_eq : ∀ (i : ι) (x : ↥(iSup U)) (hx : x.1 ∈ U i),
      gfun x = (sf i).1 ⟨x.1, hx⟩ := fun i x hx =>
    hagree _ i x.1 (Opens.mem_iSup.mp x.2).choose_spec hx
  have hg_lc : IsLocallyConstant gfun := by
    rw [IsLocallyConstant.iff_exists_open]
    intro x
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    obtain ⟨W, hW_open, hxW, hW_const⟩ :=
      (IsLocallyConstant.iff_exists_open _).mp (sf i).1.isLocallyConstant ⟨x.1, hi⟩
    obtain ⟨V, hV_open, rfl⟩ := isOpen_induced_iff.mp hW_open
    refine ⟨((Subtype.val : ↥(iSup U) → ℚ) ⁻¹' (V ∩ (U i : Set ℚ))),
      (hV_open.inter (U i).isOpen).preimage continuous_subtype_val, ⟨hxW, hi⟩, ?_⟩
    intro y hy
    rw [hgfun_eq i y hy.2, hgfun_eq i x hi]
    exact hW_const ⟨y.1, hy.2⟩ hy.1
  have hg_mem : (⟨gfun, hg_lc⟩ : LocallyConstant ↥(iSup U) ℤ) ∈ sG K (iSup U) := by
    intro x hx
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp x.2
    change gfun x = 0
    rw [hgfun_eq i x hi]
    exact (sf i).2 ⟨x.1, hi⟩ hx
  let g : sG K (iSup U) := ⟨⟨gfun, hg_lc⟩, hg_mem⟩
  refine ⟨g, fun i => ?_, fun g' hg' => ?_⟩
  · apply Subtype.ext
    ext ⟨x, hx⟩
    exact hgfun_eq i ⟨x, (Opens.leSupr U i).le hx⟩ hx
  · apply Subtype.ext
    ext ⟨x, hx⟩
    obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
    have h1 := congrArg (fun f : sG K (U i) => f.1 ⟨x, hi⟩) (hg' i)
    exact h1.trans (hgfun_eq i ⟨x, hx⟩ hi).symm

private noncomputable def sS (K : Set ℚ) : TopCat.Sheaf AddCommGrpCat.{0} X :=
  ⟨sP K, sP_isSheaf K⟩

private noncomputable abbrev ZS : TopCat.Sheaf AddCommGrpCat.{0} X :=
  sS Set.univ

private noncomputable def sI {K₁ K₂ : Set ℚ} (h : K₁ ⊆ K₂) :
    sS K₁ ⟶ sS K₂ where
  hom :=
    { app := fun U =>
        AddCommGrpCat.ofHom
          { toFun := fun f => ⟨f.1, fun x hx => f.2 x fun hx1 => hx (h hx1)⟩
            map_zero' := rfl
            map_add' := fun _ _ => rfl }
      naturality := fun _ _ _ => by ext; rfl }

private lemma mono_sI {K₁ K₂ : Set ℚ} (h : K₁ ⊆ K₂) : Mono (sI h) where
  right_cancellation {Z} f g hfg := by
    apply Sheaf.hom_ext
    ext U s
    have hU := congrArg (fun k : Z ⟶ sS K₂ => (k.hom.app U s).1) hfg
    exact Subtype.ext hU

private noncomputable def Fd (j : JIdx) : ℕ ⥤ TopCat.Sheaf AddCommGrpCat.{0} X where
  obj n := sS (K j n)
  map h := sI (Km j (leOfHom h))
  map_id _ := by apply Sheaf.hom_ext; ext; rfl
  map_comp _ _ := by apply Sheaf.hom_ext; ext; rfl

private noncomputable abbrev iK (j : JIdx) (n : ℕ) : (Fd j).obj n ⟶ ZS := sI (Set.subset_univ (K j n))

private noncomputable def cZ (j : JIdx) : Cocone (Fd j) where
  pt := ZS
  ι :=
    { app := fun _ => sI (Set.subset_univ _)
      naturality := fun _ _ _ => by apply Sheaf.hom_ext; ext; rfl }

private def rK (j : JIdx) (n : ℕ) (U : Opens X)
    (s : sG Set.univ U) : sG (K j n) (U ⊓ (KO j n)) :=
  ⟨⟨fun x => s.1 ⟨x.1, x.2.1⟩,
      s.1.isLocallyConstant.comp_continuous (continuous_inclusion (Opens.infLELeft _ _).le)⟩,
    fun x hx => (hx x.2.2).elim⟩

private lemma rK_zero (j : JIdx) (n : ℕ) (U : Opens X) :
    rK j n U 0 = 0 := by
  ext; rfl

private lemma rK_add (j : JIdx) (n : ℕ) (U : Opens X)
    (s₁ s₂ : sG Set.univ U) :
    rK j n U (s₁ + s₂) = rK j n U s₁ + rK j n U s₂ := by
  ext; rfl

private noncomputable def iC (j : JIdx) : IsColimit (cZ j) := by
  let V : Opens X → ℕ → Opens X := fun U n => U ⊓ (KO j n)
  have hcover : ∀ U : Opens X, U ≤ iSup (V U) := by
    intro U q hq
    have hmem : q ∈ ⋃ n : ℕ, K j n := by rw [Ku]; trivial
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hmem
    exact Opens.mem_iSup.mpr ⟨n, ⟨hq, hn⟩⟩
  have hcomp_aux : ∀ (c : Cocone (Fd j)) (U : Opens X) (s : sG Set.univ U),
      TopCat.Presheaf.IsCompatible c.pt.1 (V U)
        (fun n => (c.ι.app n).hom.app (op (V U n)) (rK j n U s)) := by
    intro c U s n m
    set k := max n m
    have hnk : n ≤ k := le_max_left n m
    have hmk : m ≤ k := le_max_right n m
    have h1 : c.pt.1.map (Opens.infLELeft (V U n) (V U m)).op
        ((c.ι.app n).hom.app (op (V U n)) (rK j n U s)) =
        (c.ι.app k).hom.app (op (V U n ⊓ V U m))
          (((Fd j).map (homOfLE hnk)).hom.app (op (V U n ⊓ V U m))
            (((Fd j).obj n).1.map (Opens.infLELeft (V U n) (V U m)).op
              (rK j n U s))) := by
      have hnat := ConcreteCategory.congr_hom
        ((c.ι.app n).hom.naturality (Opens.infLELeft (V U n) (V U m)).op)
        (rK j n U s)
      have hw := ConcreteCategory.congr_hom
        (congrArg (fun f : (Fd j).obj n ⟶ c.pt => f.hom.app (op (V U n ⊓ V U m)))
          (c.w (homOfLE hnk)))
        (((Fd j).obj n).1.map (Opens.infLELeft (V U n) (V U m)).op (rK j n U s))
      exact hnat.symm.trans hw.symm
    have h2 : c.pt.1.map (Opens.infLERight (V U n) (V U m)).op
        ((c.ι.app m).hom.app (op (V U m)) (rK j m U s)) =
        (c.ι.app k).hom.app (op (V U n ⊓ V U m))
          (((Fd j).map (homOfLE hmk)).hom.app (op (V U n ⊓ V U m))
            (((Fd j).obj m).1.map (Opens.infLERight (V U n) (V U m)).op
              (rK j m U s))) := by
      have hnat := ConcreteCategory.congr_hom
        ((c.ι.app m).hom.naturality (Opens.infLERight (V U n) (V U m)).op)
        (rK j m U s)
      have hw := ConcreteCategory.congr_hom
        (congrArg (fun f : (Fd j).obj m ⟶ c.pt => f.hom.app (op (V U n ⊓ V U m)))
          (c.w (homOfLE hmk)))
        (((Fd j).obj m).1.map (Opens.infLERight (V U n) (V U m)).op (rK j m U s))
      exact hnat.symm.trans hw.symm
    rw [h1, h2]
    congr 1
  let descFun : (c : Cocone (Fd j)) → (U : Opens X) →
      sG Set.univ U → c.pt.1.obj (op U) :=
    fun c U s =>
      (c.pt.existsUnique_gluing' (V U) U (fun n => Opens.infLELeft _ _) (hcover U)
        (fun n => (c.ι.app n).hom.app (op (V U n)) (rK j n U s))
        (hcomp_aux c U s)).choose
  have hdesc_spec : ∀ (c : Cocone (Fd j)) (U : Opens X) (s : sG Set.univ U) (n : ℕ),
      c.pt.1.map (Opens.infLELeft U (KO j n)).op (descFun c U s) =
        (c.ι.app n).hom.app (op (V U n)) (rK j n U s) :=
    fun c U s =>
      (c.pt.existsUnique_gluing' (V U) U (fun n => Opens.infLELeft _ _) (hcover U)
        (fun n => (c.ι.app n).hom.app (op (V U n)) (rK j n U s))
        (hcomp_aux c U s)).choose_spec.1
  let descHom : (c : Cocone (Fd j)) → ZS ⟶ c.pt := fun c =>
    { hom :=
        { app := fun U =>
            AddCommGrpCat.ofHom
              { toFun := descFun c U.unop
                map_zero' := by
                  apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
                    (fun n => Opens.infLELeft _ _) (hcover U.unop)
                  intro n
                  exact (hdesc_spec c U.unop 0 n).trans
                    ((congrArg ((c.ι.app n).hom.app (op (V U.unop n)))
                        (rK_zero j n U.unop)).trans
                      ((map_zero _).trans (map_zero _).symm))
                map_add' := fun s₁ s₂ => by
                  apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
                    (fun n => Opens.infLELeft _ _) (hcover U.unop)
                  intro n
                  exact (hdesc_spec c U.unop (s₁ + s₂) n).trans
                    ((congrArg ((c.ι.app n).hom.app (op (V U.unop n)))
                        (rK_add j n U.unop s₁ s₂)).trans
                      ((map_add _ _ _).trans
                        ((congrArg₂ (· + ·) (hdesc_spec c U.unop s₁ n).symm
                            (hdesc_spec c U.unop s₂ n).symm).trans
                          (map_add _ _ _).symm))) }
          naturality := fun U U' i => by
            ext s
            change descFun c U'.unop (ZS.1.map i s) =
              c.pt.1.map i (descFun c U.unop s)
            apply c.pt.eq_of_locally_eq' (V U'.unop) U'.unop
              (fun n => Opens.infLELeft _ _) (hcover U'.unop)
            intro n
            have hle : V U'.unop n ≤ V U.unop n :=
              fun q hq => ⟨i.unop.le hq.1, hq.2⟩
            have hfac : i ≫ (Opens.infLELeft U'.unop (KO j n)).op =
                (Opens.infLELeft U.unop (KO j n)).op ≫ (homOfLE hle).op := rfl
            symm
            calc c.pt.1.map (Opens.infLELeft U'.unop _).op (c.pt.1.map i (descFun c U.unop s))
                = c.pt.1.map (i ≫ (Opens.infLELeft U'.unop _).op) (descFun c U.unop s) := by
                    rw [Functor.map_comp]; rfl
              _ = c.pt.1.map (homOfLE hle).op
                    (c.pt.1.map (Opens.infLELeft U.unop _).op (descFun c U.unop s)) := by
                    rw [hfac, Functor.map_comp]; rfl
              _ = c.pt.1.map (homOfLE hle).op
                    ((c.ι.app n).hom.app (op (V U.unop n)) (rK j n U.unop s)) :=
                    congrArg (c.pt.1.map (homOfLE hle).op) (hdesc_spec c U.unop s n)
              _ = (c.ι.app n).hom.app (op (V U'.unop n))
                    (((Fd j).obj n).1.map (homOfLE hle).op (rK j n U.unop s)) := by
                    exact (ConcreteCategory.congr_hom ((c.ι.app n).hom.naturality (homOfLE hle).op)
                      (rK j n U.unop s)).symm
              _ = (c.ι.app n).hom.app (op (V U'.unop n))
                    (rK j n U'.unop (ZS.1.map i s)) := by
                    congr 1
              _ = c.pt.1.map (Opens.infLELeft U'.unop _).op
                    (descFun c U'.unop (ZS.1.map i s)) := (hdesc_spec _ _ _ _).symm } }
  refine
    { desc := descHom
      fac := fun c n => by
        apply Sheaf.hom_ext
        ext U s
        change descFun c U.unop ((sI (Set.subset_univ _)).hom.app U s) =
          (c.ι.app n).hom.app U s
        apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
          (fun m => Opens.infLELeft _ _) (hcover U.unop)
        intro m
        set k := max n m
        have hnk : n ≤ k := le_max_left n m
        have hmk : m ≤ k := le_max_right n m
        have hnat := ConcreteCategory.congr_hom
          ((c.ι.app n).hom.naturality (Opens.infLELeft U.unop ⟨K j m, Ko j m⟩).op) s
        have hwn := ConcreteCategory.congr_hom
          (congrArg (fun f : (Fd j).obj n ⟶ c.pt => f.hom.app (op (V U.unop m)))
            (c.w (homOfLE hnk)))
          (((Fd j).obj n).1.map (Opens.infLELeft U.unop _).op s)
        have hwm := ConcreteCategory.congr_hom
          (congrArg (fun f : (Fd j).obj m ⟶ c.pt => f.hom.app (op (V U.unop m)))
            (c.w (homOfLE hmk)))
          (rK j m U.unop ((sI (Set.subset_univ _)).hom.app U s))
        have hsec : ((Fd j).map (homOfLE hmk)).hom.app (op (V U.unop m))
              (rK j m U.unop ((sI (Set.subset_univ _)).hom.app U s)) =
            ((Fd j).map (homOfLE hnk)).hom.app (op (V U.unop m))
              (((Fd j).obj n).1.map (Opens.infLELeft U.unop ⟨K j m, Ko j m⟩).op s) := by
          apply Subtype.ext
          ext ⟨q, hq⟩
          rfl
        exact (hdesc_spec c U.unop _ m).trans
          (hwm.symm.trans ((congrArg ((c.ι.app k).hom.app (op (V U.unop m))) hsec).trans
            (hwn.trans hnat)))
      uniq := fun c g hg => by
        apply Sheaf.hom_ext
        ext U s
        change g.hom.app U s = descFun c U.unop s
        apply c.pt.eq_of_locally_eq' (V U.unop) U.unop
          (fun n => Opens.infLELeft _ _) (hcover U.unop)
        intro n
        have hnat := ConcreteCategory.congr_hom
          (g.hom.naturality (Opens.infLELeft U.unop (KO j n)).op) s
        have hgn := ConcreteCategory.congr_hom
          (congrArg (fun f : (Fd j).obj n ⟶ c.pt => f.hom.app (op (V U.unop n))) (hg n))
          (rK j n U.unop s)
        have hsec : ZS.1.map (Opens.infLELeft U.unop (KO j n)).op s =
            ((cZ j).ι.app n).hom.app (op (V U.unop n)) (rK j n U.unop s) := by
          apply Subtype.ext
          ext ⟨q, hq⟩
          rfl
        have hstep1 : c.pt.1.map (Opens.infLELeft U.unop (KO j n)).op
              (g.hom.app U s) =
            g.hom.app (op (V U.unop n))
              (ZS.1.map (Opens.infLELeft U.unop (KO j n)).op s) :=
          hnat.symm
        have hstep2 : g.hom.app (op (V U.unop n))
              (ZS.1.map (Opens.infLELeft U.unop (KO j n)).op s) =
            g.hom.app (op (V U.unop n))
              (((cZ j).ι.app n).hom.app (op (V U.unop n)) (rK j n U.unop s)) :=
          congrArg (g.hom.app (op (V U.unop n))) hsec
        exact (hstep1.trans (hstep2.trans hgn)).trans (hdesc_spec c U.unop s n).symm }

private noncomputable def cI (j : JIdx) : colimit (Fd j) ≅ ZS :=
  colimit.isoColimitCocone ⟨cZ j, iC j⟩

private lemma colimit_ι_comp_cI (j : JIdx) (n : ℕ) :
    colimit.ι (Fd j) n ≫ (cI j).hom = sI (Set.subset_univ _) :=
  colimit.isoColimitCocone_ι_hom ⟨cZ j, iC j⟩ n

/-- The subgroup of functions `ℚ → JIdx → ℤ` vanishing outside `K j (α j)` on some open
neighborhood of `0` for some `α : JIdx → ℕ`. -/
private def vS : AddSubgroup (ℚ → JIdx → ℤ) where
  carrier :=
    { f | ∃ (U : Set ℚ) (α : JIdx → ℕ), IsOpen U ∧ (0 : ℚ) ∈ U ∧
      ∀ (q : ℚ), q ∈ U → ∀ (j : JIdx), q ∉ K j (α j) → f q j = 0 }
  zero_mem' := ⟨Set.univ, fun _ => 0, isOpen_univ, trivial, fun _ _ _ _ => rfl⟩
  add_mem' := by
    rintro f g ⟨U₁, α₁, hU₁, h0₁, hf⟩ ⟨U₂, α₂, hU₂, h0₂, hg⟩
    refine ⟨U₁ ∩ U₂, fun j => max (α₁ j) (α₂ j), hU₁.inter hU₂, ⟨h0₁, h0₂⟩, ?_⟩
    intro q hq j hnotK
    have hnot1 : q ∉ K j (α₁ j) := fun h => hnotK (Km j (le_max_left _ _) h)
    have hnot2 : q ∉ K j (α₂ j) := fun h => hnotK (Km j (le_max_right _ _) h)
    change f q j + g q j = 0
    rw [hf q hq.1 j hnot1, hg q hq.2 j hnot2, add_zero]
  neg_mem' := by
    rintro f ⟨U, α, hU, h0, hf⟩
    refine ⟨U, α, hU, h0, fun q hq j hnotK => ?_⟩
    change -(f q j) = 0
    rw [hf q hq j hnotK, neg_zero]

private lemma const_one_notMem_vS :
    (fun (_ : ℚ) (_ : JIdx) => (1 : ℤ)) ∉ vS := by
  rintro ⟨U, α, hU, h0, hvan⟩
  obtain ⟨j, q, hqU, hqNotK⟩ := exists_notMem_K_of_open_nhds_zero hU h0 α
  have h10 : (1 : ℤ) = 0 := hvan q hqU j hqNotK
  omega

/-- Direct skyscraper sheaf at `0 : ℚ` sending `U ↦ (PLift ((0 : ℚ) ∈ U) → A)`. -/
private noncomputable def zP (A : Type) [AddCommGroup A] :
    TopCat.Presheaf AddCommGrpCat.{0} X where
  obj U := AddCommGrpCat.of (PLift ((0 : ℚ) ∈ U.unop) → A)
  map i := AddCommGrpCat.ofHom
    { toFun := fun f hV => f ⟨i.unop.le hV.down⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

private lemma zP_isSheaf (A : Type) [AddCommGroup A] :
    (zP A).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcomp
  let g : PLift ((0 : ℚ) ∈ (iSup U : Opens X)) → A := fun h0 =>
    let i := (Opens.mem_iSup.mp h0.down).choose
    sf i ⟨(Opens.mem_iSup.mp h0.down).choose_spec⟩
  have hg_eq : ∀ (i : ι) (hi : (0 : ℚ) ∈ U i),
      g ⟨(Opens.leSupr U i).le hi⟩ = sf i ⟨hi⟩ := by
    intro i hi
    have h0 : (0 : ℚ) ∈ (iSup U : Opens X) := (Opens.leSupr U i).le hi
    have h := congrFun (hcomp (Opens.mem_iSup.mp h0).choose i)
      ⟨⟨(Opens.mem_iSup.mp h0).choose_spec, hi⟩⟩
    exact h
  refine ⟨g, fun i => funext fun hi => hg_eq i hi.down, fun g' hg' => funext fun h0 => ?_⟩
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp h0.down
  exact (congrFun (hg' i) ⟨hi⟩).trans (hg_eq i hi).symm

private noncomputable def zS (A : Type) [AddCommGroup A] :
    TopCat.Sheaf AddCommGrpCat.{0} X :=
  ⟨zP A, zP_isSheaf A⟩

private noncomputable abbrev pZ : TopCat.Sheaf AddCommGrpCat.{0} X :=
  ∏ᶜ fun _ : JIdx => ZS

private noncomputable abbrev πZ (j : JIdx) : pZ ⟶ ZS := Limits.Pi.π (fun _ : JIdx => ZS) j

private noncomputable def eS (U : Opens X) :
    pZ.1.obj (op U) →+ (ℚ → JIdx → ℤ) where
  toFun s q j :=
    if hq : q ∈ U then
      ((πZ j).hom.app (op U) s).1 ⟨q, hq⟩
    else 0
  map_zero' := by
    funext q j
    by_cases hq : q ∈ U
    · simp only [dif_pos hq, map_zero]
      rfl
    · simp only [dif_neg hq]
      rfl
  map_add' s₁ s₂ := by
    funext q j
    dsimp only [Pi.add_apply]
    by_cases hq : q ∈ U
    · simp only [dif_pos hq, map_add]
      rfl
    · simp only [dif_neg hq, add_zero]

private noncomputable def tM :
    pZ ⟶ zS ((ℚ → JIdx → ℤ) ⧸ vS) where
  hom :=
    { app := fun U =>
        AddCommGrpCat.ofHom
          { toFun := fun s _h0 => QuotientAddGroup.mk (eS U.unop s)
            map_zero' := by funext _; simp
            map_add' := fun s₁ s₂ => by funext _; simp }
      naturality := fun U V i => by
        ext s
        funext hV
        change QuotientAddGroup.mk (eS V.unop (pZ.1.map i s)) =
          QuotientAddGroup.mk (eS U.unop s)
        rw [QuotientAddGroup.eq]
        refine ⟨V.unop.1, fun _ => 0, V.unop.isOpen, hV.down, fun q hq j _ => ?_⟩
        have hqV : q ∈ V.unop := hq
        have hqU : q ∈ U.unop := i.unop.le hqV
        change -(eS V.unop (pZ.1.map i s) q j) + eS U.unop s q j = 0
        have hevV : eS V.unop (pZ.1.map i s) q j =
            ((πZ j).hom.app V (pZ.1.map i s)).1 ⟨q, hqV⟩ :=
          dif_pos hqV
        have hevU : eS U.unop s q j =
            ((πZ j).hom.app U s).1 ⟨q, hqU⟩ :=
          dif_pos hqU
        rw [hevV, hevU]
        have hnat := ConcreteCategory.congr_hom
          ((πZ j).hom.naturality i) s
        have hpt : ((πZ j).hom.app V (pZ.1.map i s)).1
              ⟨q, hqV⟩ =
            ((πZ j).hom.app U s).1 ⟨q, hqU⟩ :=
          congrArg (fun f : sG Set.univ V.unop => f.1 ⟨q, hqV⟩) hnat
        exact (congrArg (fun z : ℤ =>
            -z + ((πZ j).hom.app U s).1 ⟨q, hqU⟩) hpt).trans
          (neg_add_cancel _) }

private lemma tM_ne_zero : tM ≠ 0 := by
  intro hzero
  let diag : ZS ⟶ pZ := Limits.Pi.lift fun _ : JIdx => 𝟙 ZS
  let oneZ : ZS.1.obj (op (⊤ : Opens X)) :=
    ⟨LocallyConstant.const _ (1 : ℤ), fun _ h => (h trivial).elim⟩
  let oneDiag : pZ.1.obj (op (⊤ : Opens X)) := diag.hom.app (op ⊤) oneZ
  have heval : eS ⊤ oneDiag = fun (_ : ℚ) (_ : JIdx) => (1 : ℤ) := by
    funext q j
    have hqt : q ∈ (⊤ : Opens X) := trivial
    have hev : eS ⊤ oneDiag q j =
        ((πZ j).hom.app (op ⊤) oneDiag).1 ⟨q, hqt⟩ :=
      dif_pos hqt
    rw [hev]
    have hπ : diag ≫ πZ j = 𝟙 ZS :=
      Limits.Pi.lift_π (fun _ : JIdx => 𝟙 ZS) j
    have hπ_app := ConcreteCategory.congr_hom
      (congrArg (fun k : ZS ⟶ ZS => k.hom.app (op (⊤ : Opens X))) hπ) oneZ
    exact congrArg (fun f : sG Set.univ (⊤ : Opens X) => f.1 ⟨q, trivial⟩) hπ_app
  have happ : tM.hom.app (op (⊤ : Opens X)) oneDiag ⟨trivial⟩ =
      (0 : (ℚ → JIdx → ℤ) ⧸ vS) := by
    rw [hzero]
    rfl
  change QuotientAddGroup.mk (eS ⊤ oneDiag) = 0 at happ
  rw [heval, QuotientAddGroup.eq_zero_iff] at happ
  exact const_one_notMem_vS happ

private lemma piMap_incl_comp_tM (α : JIdx → ℕ) :
    (Limits.Pi.map fun j : JIdx =>
      (iK j (α j) : (Fd j).obj (α j) ⟶ ZS)) ≫
      tM = 0 := by
  apply Sheaf.hom_ext
  ext U t
  funext h0
  change QuotientAddGroup.mk (eS U.unop
      ((Limits.Pi.map fun j : JIdx =>
        (iK j (α j) :
          (Fd j).obj (α j) ⟶ ZS)).hom.app U t)) = 0
  rw [QuotientAddGroup.eq_zero_iff]
  refine ⟨U.unop.1, α, U.unop.isOpen, h0.down, fun q hq j hnotK => ?_⟩
  have hq' : q ∈ U.unop := hq
  have hev : eS U.unop
      ((Limits.Pi.map fun j : JIdx =>
        (iK j (α j) :
          (Fd j).obj (α j) ⟶ ZS)).hom.app U t) q j =
      ((πZ j).hom.app (op U.unop)
        ((Limits.Pi.map fun j : JIdx =>
          (iK j (α j) :
            (Fd j).obj (α j) ⟶ ZS)).hom.app U t)).1 ⟨q, hq'⟩ :=
    dif_pos hq'
  rw [hev]
  have hπ : (Limits.Pi.map fun j : JIdx =>
        (iK j (α j) : (Fd j).obj (α j) ⟶ ZS)) ≫
      πZ j =
      Limits.Pi.π (fun j : JIdx => (Fd j).obj (α j)) j ≫
        (iK j (α j) : (Fd j).obj (α j) ⟶ ZS) :=
    Limits.Pi.map_π _ _
  have hπ_app := ConcreteCategory.congr_hom
    (congrArg (fun k : (∏ᶜ fun j : JIdx => (Fd j).obj (α j)) ⟶ ZS =>
      k.hom.app U) hπ) t
  have hval := congrArg (fun f : sG Set.univ U.unop => f.1 ⟨q, hq'⟩) hπ_app
  exact hval.trans
    (((Limits.Pi.π (fun j : JIdx => (Fd j).obj (α j)) j).hom.app U t).2 ⟨q, hq'⟩ hnotK)

private lemma not_epi_ab6Comparison_Fd :
    ¬ Epi (ab6Comparison JIdx (fun _ => ℕ) Fd) := by
  intro hepi
  let prodIso : (∏ᶜ fun j : JIdx => colimit (Fd j)) ≅ pZ :=
    Limits.Pi.mapIso cI
  have hcomp_zero :
      (ab6Comparison JIdx (fun _ => ℕ) Fd ≫ prodIso.hom) ≫ tM = 0 := by
    apply colimit.hom_ext
    intro α
    rw [Category.assoc, ← Category.assoc (colimit.ι _ α), ab6Comparison, colimit.ι_desc]
    have hpi : (Limits.Pi.map fun j : JIdx => colimit.ι (Fd j) (α j)) ≫ prodIso.hom =
        Limits.Pi.map fun j : JIdx =>
          (iK j (α j) : (Fd j).obj (α j) ⟶ ZS) := by
      apply Limits.Pi.hom_ext
      intro j
      change ((Limits.Pi.map fun j : JIdx => colimit.ι (Fd j) (α j)) ≫
          (Limits.Pi.map fun j : JIdx => (cI j).hom)) ≫
          πZ j =
        (Limits.Pi.map fun j : JIdx =>
          (iK j (α j) : (Fd j).obj (α j) ⟶ ZS)) ≫
          πZ j
      rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, Limits.Pi.map_π,
        Category.assoc, colimit_ι_comp_cI]
      exact (Limits.Pi.map_π
        (fun j : JIdx =>
          (iK j (α j) : (Fd j).obj (α j) ⟶ ZS)) j).symm
    have h1 : (Limits.Pi.map fun j : JIdx => colimit.ι (Fd j) (α j)) ≫
          (prodIso.hom ≫ tM) =
        ((Limits.Pi.map fun j : JIdx => colimit.ι (Fd j) (α j)) ≫ prodIso.hom) ≫
          tM := (Category.assoc _ _ _).symm
    have h2 : ((Limits.Pi.map fun j : JIdx => colimit.ι (Fd j) (α j)) ≫ prodIso.hom) ≫
          tM = 0 :=
      (congrArg (· ≫ tM) hpi).trans (piMap_incl_comp_tM α)
    exact (h1.trans h2).trans comp_zero.symm
  have hepi_comp : Epi (ab6Comparison JIdx (fun _ => ℕ) Fd ≫ prodIso.hom) :=
    epi_comp _ _
  have hθ0 : tM = 0 := by
    apply (cancel_epi (ab6Comparison JIdx (fun _ => ℕ) Fd ≫ prodIso.hom)).mp
    rw [hcomp_zero, comp_zero]
  exact tM_ne_zero hθ0

theorem main_aux : type_of% @OMA.S_mo_372867.main := by
  have hpart2 :
      ∃ (J : Type) (F : J → (ℕ ⥤ TopCat.Sheaf AddCommGrpCat.{0} (TopCat.of ℚ))),
        (∀ (j : J) (n m : ℕ) (h : n ≤ m), Mono ((F j).map (homOfLE h))) ∧
        ¬ Epi (ab6Comparison J (fun _ => ℕ) F) :=
    ⟨JIdx, Fd, fun j _ _ h => mono_sI (Km j h), not_epi_ab6Comparison_Fd⟩
  refine ⟨?_, hpart2⟩
  intro hall
  have hab6 : SatisfiesAB6 (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) :=
    hall (Opens X) (Opens.grothendieckTopology X)
  have hiso : IsIso (ab6Comparison JIdx (fun _ => ℕ) Fd) :=
    hab6 JIdx (fun _ => ℕ) Fd
  exact not_epi_ab6Comparison_Fd inferInstance

end OMA.P_mo_372867

theorem OMA.solution : type_of% @OMA.S_mo_372867.main :=
  OMA.P_mo_372867.main_aux
