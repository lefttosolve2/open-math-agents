import OMAStatements.S_mo_374403

noncomputable section

namespace OMA.X_mo_374403
universe u v

def E (G : Type u) [AddCommGroup G] : Type u := ℕ →₀ G

instance (G : Type u) [AddCommGroup G] : AddCommGroup (E G) :=
  inferInstanceAs (AddCommGroup (ℕ →₀ G))

variable {G : Type u} [AddCommGroup G] [TopologicalSpace G]

def sgl (n : ℕ) : G →+ E G := Finsupp.singleAddHom n

def gtop (G : Type u) [AddCommGroup G] [TopologicalSpace G] : AddGroupTopology (E G) :=
  sInf {t | ∀ n, @Continuous _ _ _ t.toTopologicalSpace (sgl (G := G) n)}

instance : TopologicalSpace (E G) := (gtop G).toTopologicalSpace
instance : IsTopologicalAddGroup (E G) := (gtop G).toIsTopologicalAddGroup

lemma cont_sgl (n : ℕ) : Continuous (sgl (G := G) n) := by
  change @Continuous _ _ _ (gtop G).toTopologicalSpace _
  rw [gtop, AddGroupTopology.toTopologicalSpace_sInf, continuous_sInf_rng]
  rintro _ ⟨t, ht, rfl⟩
  exact ht n

lemma cont_of {H : Type*} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
    (g : E G →+ H) (h : ∀ n, Continuous (g.comp (sgl n))) : Continuous g := by
  let t : AddGroupTopology (E G) := ⟨TopologicalSpace.induced g ‹_›, topologicalAddGroup_induced g⟩
  have ht : t ∈ {t : AddGroupTopology (E G) | ∀ n, @Continuous _ _ _ t.toTopologicalSpace (sgl (G := G) n)} :=
    fun n => continuous_induced_rng.2 (h n)
  have : gtop G ≤ t := sInf_le ht
  exact continuous_iff_le_induced.2 this


variable (φ : G →+ G)

def K : AddSubgroup (E G) :=
  AddSubgroup.closure (Set.range fun p : ℕ × G => sgl p.1 p.2 - sgl (p.1 + 1) (φ p.2))

def Kc : AddSubgroup (E G) := (K φ).topologicalClosure

instance : IsClosed ((Kc φ : AddSubgroup (E G)) : Set (E G)) :=
  AddSubgroup.isClosed_topologicalClosure _

lemma gen_mem (n : ℕ) (x : G) : sgl n x - sgl (n + 1) (φ x) ∈ K φ :=
  AddSubgroup.subset_closure ⟨(n, x), rfl⟩

def Sm : E G →+ E G := Finsupp.mapRange.addMonoidHom φ
def Tm : E G →+ E G := Finsupp.mapDomain.addMonoidHom Nat.succ

lemma Sm_sgl (n : ℕ) (x : G) : Sm φ (sgl n x) = sgl n (φ x) := by
  change Finsupp.mapRange φ (map_zero φ) (Finsupp.single n x) = Finsupp.single n (φ x)
  exact Finsupp.mapRange_single

lemma Tm_sgl (n : ℕ) (x : G) : Tm (sgl n x) = sgl (n + 1) x := by
  change Finsupp.mapDomain Nat.succ (Finsupp.single n x) = Finsupp.single (n + 1) x
  exact Finsupp.mapDomain_single

lemma cont_Sm (hφ : Continuous φ) : Continuous (Sm φ) := by
  apply cont_of
  intro n
  have : (Sm φ).comp (sgl n) = (sgl n).comp φ := by
    ext x; simp [Sm_sgl]
  rw [this]
  exact (cont_sgl n).comp hφ


lemma cont_Tm : Continuous (Tm (G := G)) := by
  apply cont_of
  intro n
  have : (Tm (G := G)).comp (sgl n) = sgl (n + 1) := by
    ext x; simp [Tm_sgl]
  rw [this]
  exact cont_sgl (n + 1)

lemma K_le_Sm : K φ ≤ (K φ).comap (Sm φ) := by
  rw [K, AddSubgroup.closure_le]
  rintro _ ⟨⟨n, x⟩, rfl⟩
  simp only [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, Sm_sgl]
  exact gen_mem φ n (φ x)

lemma K_le_Tm : K φ ≤ (K φ).comap Tm := by
  rw [K, AddSubgroup.closure_le]
  rintro _ ⟨⟨n, x⟩, rfl⟩
  simp only [SetLike.mem_coe, AddSubgroup.mem_comap, map_sub, Tm_sgl]
  exact gen_mem φ (n + 1) x

lemma Kc_le_comap (F : E G →+ E G) (hF : Continuous F) (h : K φ ≤ (K φ).comap F) :
    Kc φ ≤ (Kc φ).comap F := by
  apply AddSubgroup.topologicalClosure_minimal
  · exact h.trans (AddSubgroup.comap_mono (AddSubgroup.le_topologicalClosure _))
  · exact (AddSubgroup.isClosed_topologicalClosure _).preimage hF

lemma gen_mem_c (n : ℕ) (x : G) : sgl n x - sgl (n + 1) (φ x) ∈ Kc φ :=
  AddSubgroup.le_topologicalClosure _ (gen_mem φ n x)

lemma ST_q : (QuotientAddGroup.mk' (Kc φ)).comp ((Sm φ).comp Tm) = QuotientAddGroup.mk' (Kc φ) := by
  refine Finsupp.addHom_ext (fun n x => ?_)
  change (QuotientAddGroup.mk (Sm φ (Tm (sgl n x))) : E G ⧸ Kc φ) = QuotientAddGroup.mk (sgl n x)
  rw [Tm_sgl, Sm_sgl, QuotientAddGroup.eq]
  have := gen_mem_c φ n x
  convert this using 1; abel

lemma TS_q : (QuotientAddGroup.mk' (Kc φ)).comp (Tm.comp (Sm φ)) = QuotientAddGroup.mk' (Kc φ) := by
  refine Finsupp.addHom_ext (fun n x => ?_)
  change (QuotientAddGroup.mk (Tm (Sm φ (sgl n x))) : E G ⧸ Kc φ) = QuotientAddGroup.mk (sgl n x)
  rw [Sm_sgl, Tm_sgl, QuotientAddGroup.eq]
  have := gen_mem_c φ n x
  convert this using 1; abel


lemma cont_q {F : E G →+ E G} (hF : Continuous F) (h : Kc φ ≤ (Kc φ).comap F) :
    Continuous (QuotientAddGroup.map (Kc φ) (Kc φ) F h) := by
  rw [(QuotientAddGroup.isQuotientMap_mk (Kc φ)).continuous_iff]
  exact QuotientAddGroup.continuous_mk.comp hF

variable {φ}

def SmQ (hφ : Continuous φ) : E G ⧸ Kc φ →+ E G ⧸ Kc φ :=
  QuotientAddGroup.map (Kc φ) (Kc φ) (Sm φ) (Kc_le_comap φ _ (cont_Sm φ hφ) (K_le_Sm φ))

variable (φ) in
def TmQ : E G ⧸ Kc φ →+ E G ⧸ Kc φ :=
  QuotientAddGroup.map (Kc φ) (Kc φ) Tm (Kc_le_comap φ _ cont_Tm (K_le_Tm φ))

def σL (hφ : Continuous φ) : (E G ⧸ Kc φ) ≃+ (E G ⧸ Kc φ) where
  toFun := SmQ hφ
  invFun := TmQ φ
  left_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H e => exact DFunLike.congr_fun (TS_q φ) e
  right_inv q := by
    induction q using QuotientAddGroup.induction_on with
    | H e => exact DFunLike.congr_fun (ST_q φ) e
  map_add' := map_add _

lemma cont_σL (hφ : Continuous φ) : Continuous (σL hφ) :=
  cont_q φ (cont_Sm φ hφ) (Kc_le_comap φ _ (cont_Sm φ hφ) (K_le_Sm φ))
lemma cont_σL_symm (hφ : Continuous φ) : Continuous (σL hφ).symm :=
  cont_q φ cont_Tm (Kc_le_comap φ _ cont_Tm (K_le_Tm φ))

variable (φ) in
def ιL : G →+ E G ⧸ Kc φ := (QuotientAddGroup.mk' (Kc φ)).comp (sgl 0)

lemma cont_ιL : Continuous (ιL φ) := QuotientAddGroup.continuous_mk.comp (cont_sgl 0)

lemma ιL_comm (hφ : Continuous φ) (x : G) : ιL φ (φ x) = σL hφ (ιL φ x) := by
  change (QuotientAddGroup.mk (sgl 0 (φ x)) : E G ⧸ Kc φ) = QuotientAddGroup.mk (Sm φ (sgl 0 x))
  rw [Sm_sgl]

lemma σL_symm_mk (hφ : Continuous φ) (n : ℕ) (x : G) :
    (σL hφ).symm (QuotientAddGroup.mk (sgl n x)) = (QuotientAddGroup.mk (sgl (n + 1) x) : E G ⧸ Kc φ) := by
  change (QuotientAddGroup.mk (Tm (sgl n x)) : E G ⧸ Kc φ) = _
  rw [Tm_sgl]


section univ
variable {H : Type*} [AddCommGroup H] [TopologicalSpace H] [IsTopologicalAddGroup H]
  (τ : H ≃+ H) (f : G →+ H)

def uE : AddMonoid.End H := τ.symm.toAddMonoidHom

lemma uE_τ (y : H) : uE τ (τ y) = y := τ.symm_apply_apply y

lemma uEn_τ (n : ℕ) (y : H) : (uE τ ^ n) (τ y) = τ ((uE τ ^ n) y) := by
  change (⇑τ.symm)^[n] (τ y) = τ ((⇑τ.symm)^[n] y)
  induction n generalizing y with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, τ.symm_apply_apply, ← ih,
      τ.apply_symm_apply]

lemma uE_symm (z : H) : τ.symm z = uE τ z := rfl

def gt : E G →+ H := Finsupp.liftAddHom (fun n => (uE τ ^ n).comp f)

lemma gt_sgl (n : ℕ) (x : G) : gt τ f (sgl n x) = (uE τ ^ n) (f x) := by
  change Finsupp.liftAddHom (fun n => (uE τ ^ n).comp f) (Finsupp.single n x) = _
  rw [Finsupp.liftAddHom_apply_single]; rfl

lemma cont_gt (hτs : Continuous τ.symm) (hf : Continuous f) : Continuous (gt τ f) := by
  apply cont_of
  intro n
  have : (gt τ f).comp (sgl n) = (uE τ ^ n).comp f := by
    ext x; rw [AddMonoidHom.comp_apply, gt_sgl]; rfl
  rw [this]
  exact (Continuous.iterate hτs n).comp hf

lemma Kc_le_ker [T2Space H] (hτs : Continuous τ.symm) (hf : Continuous f)
    (hfc : ∀ x, f (φ x) = τ (f x)) : Kc φ ≤ (gt τ f).ker := by
  apply AddSubgroup.topologicalClosure_minimal
  · rw [K, AddSubgroup.closure_le]
    rintro _ ⟨⟨n, x⟩, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, gt_sgl, hfc]
    change (⇑τ.symm)^[n] (f x) - (⇑τ.symm)^[n + 1] (τ (f x)) = 0
    rw [Function.iterate_succ_apply, τ.symm_apply_apply, sub_self]
  · exact isClosed_singleton.preimage (cont_gt τ f hτs hf)

def gL [T2Space H] (hτs : Continuous τ.symm) (hf : Continuous f)
    (hfc : ∀ x, f (φ x) = τ (f x)) : E G ⧸ Kc φ →+ H :=
  QuotientAddGroup.lift (Kc φ) (gt τ f) (Kc_le_ker τ f hτs hf hfc)

lemma uniq_val (hφ : Continuous φ) (g : E G ⧸ Kc φ →+ H) (h1 : ∀ x, g (ιL φ x) = f x)
    (h2 : ∀ q, g (σL hφ q) = τ (g q)) (n : ℕ) (x : G) :
    g (QuotientAddGroup.mk (sgl n x)) = (uE τ ^ n) (f x) := by
  induction n with
  | zero => exact h1 x
  | succ n ih =>
    change _ = (⇑τ.symm)^[n + 1] (f x)
    rw [Function.iterate_succ_apply']
    change _ = τ.symm ((uE τ ^ n) (f x))
    rw [← σL_symm_mk hφ, ← ih, AddEquiv.eq_symm_apply, ← h2, AddEquiv.apply_symm_apply]

end univ

end OMA.X_mo_374403

open OMA.X_mo_374403 in
theorem OMA.solution : type_of% @OMA.S_mo_374403.main := by
  intro G _ _ _ _ _ φ hφ
  refine ⟨E G ⧸ Kc φ, inferInstance, inferInstance, inferInstance, inferInstance, σL hφ, ιL φ,
    cont_σL hφ, cont_σL_symm hφ, cont_ιL, ιL_comm hφ, ?_⟩
  intro H _ _ _ _ τ hτ hτs f hf hfc
  refine ⟨gL τ f hτs hf hfc, ⟨?_, ?_, ?_⟩, ?_⟩
  · rw [(QuotientAddGroup.isQuotientMap_mk (Kc φ)).continuous_iff]
    exact cont_gt τ f hτs hf
  · intro x
    change gt τ f (sgl 0 x) = f x
    rw [gt_sgl]; rfl
  · intro q
    induction q using QuotientAddGroup.induction_on with
    | H e =>
      change gt τ f (Sm φ e) = τ (gt τ f e)
      have : (gt τ f).comp (Sm φ) = (τ.toAddMonoidHom).comp (gt τ f) := by
        refine Finsupp.addHom_ext (fun n x => ?_)
        change gt τ f (Sm φ (sgl n x)) = τ (gt τ f (sgl n x))
        rw [Sm_sgl, gt_sgl, gt_sgl, hfc, uEn_τ]
      exact DFunLike.congr_fun this e
  · rintro g ⟨_, h1, h2⟩
    refine QuotientAddGroup.addMonoidHom_ext _ (Finsupp.addHom_ext (fun n x => ?_))
    change g (QuotientAddGroup.mk (sgl n x)) = gt τ f (sgl n x)
    rw [gt_sgl]
    exact uniq_val τ f hφ g h1 h2 n x

end
