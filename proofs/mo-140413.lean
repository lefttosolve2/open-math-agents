import OMAStatements.S_mo_140413

open OMA.S_mo_140413 Set Submodule Filter Topology NormedSpace
namespace ConePartition
abbrev V := Ambient
abbrev flip (S : Set V) := (fun x : V => -x) ⁻¹' S
abbrev sym (S : Set V) := S ∪ flip S
abbrev Acute (S : Set V) := ∀ x ∈ S, ∀ y ∈ S, 0 ≤ inner ℝ x y
abbrev Pos (S : Set V) := ∀ ⦃x⦄, x ∈ S → ∀ ⦃y⦄, y ∈ S → 0 ≤ inner ℝ x y
abbrev Triple (S : Set V) := ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, 0 ≤ inner ℝ x y * inner ℝ x z * inner ℝ y z

lemma tri_of_distinct (c : UnitSphere → Fin 4) (h : ∀ i x y z, c x = i → c y = i → c z = i → DifferentLines x y → DifferentLines x z → DifferentLines y z → 0 ≤ inner ℝ x.val y.val * inner ℝ x.val z.val * inner ℝ y.val z.val) : ∀ i x y z, c x = i → c y = i → c z = i → 0 ≤ inner ℝ x.val y.val * inner ℝ x.val z.val * inner ℝ y.val z.val := by
  intro i x y z hx hy hz
  have self (a : UnitSphere) : inner ℝ a.val a.val = 1 := by rw [real_inner_self_eq_norm_sq,show ‖a.val‖ = 1 by simpa using a.2,one_pow]
  by_cases h1 : DifferentLines x y
  · by_cases h2 : DifferentLines x z
    · by_cases h3 : DifferentLines y z
      · exact h i x y z hx hy hz h1 h2 h3
      · simp only [DifferentLines,not_and_or,not_not] at h3
        rcases h3 with rfl | rfl <;> simp [inner_neg_left,inner_neg_right,mul_self_nonneg]
    · simp only [DifferentLines,not_and_or,not_not] at h2
      rcases h2 with rfl | rfl
      · rw [real_inner_comm y.val x.val, self, mul_one]; exact mul_self_nonneg _
      · simp only [coe_neg_sphere,inner_neg_left,self,neg_mul_neg,mul_one]
        rw [real_inner_comm y.val z.val]; exact mul_self_nonneg _
  · simp only [DifferentLines,not_and_or,not_not] at h1
    rcases h1 with rfl | rfl <;> simp [inner_neg_left,mul_self_nonneg]

lemma extension {S : Set V} (h : Triple S) : Triple (closure S) := by
  intro x hx y hy z hz
  let f (p : V × V × V) := inner ℝ p.1 p.2.1 * inner ℝ p.1 p.2.2 * inner ℝ p.2.1 p.2.2
  exact closure_minimal (t := {p | 0 ≤ f p}) (s := S ×ˢ S ×ˢ S) (fun ⟨a,b,c⟩ ⟨ha,hb,hc⟩ => h a ha b hb c hc) (isClosed_le continuous_const (by dsimp [f]; fun_prop)) (show (x,y,z) ∈ closure (S ×ˢ S ×ˢ S) by simp [closure_prod_eq,hx,hy,hz])

lemma classes (c : UnitSphere → Fin 4) (hn : ∀ i x y z, c x = i → c y = i → c z = i → 0 ≤ inner ℝ x.val y.val * inner ℝ x.val z.val * inner ℝ y.val z.val) : ∃ S : Fin 4 → Set V, (∀ i, IsClosed (S i)) ∧ (∀ i, Triple (S i)) ∧ (⋃ i, S i) = univ ∧ (∀ i, ∀ x ∈ S i, -x ∈ S i) ∧ ∀ x : UnitSphere, x.val ∈ S (c x) := by
  let T (i : Fin 4) : Set V := {v | ∃ x : UnitSphere, c x = i ∧ ∃ t : ℝ, t • x.val = v}
  have ht (i : Fin 4) : Triple (T i) := by
    rintro _ ⟨x,hx,r,rfl⟩ _ ⟨y,hy,s,rfl⟩ _ ⟨z,hz,t,rfl⟩
    simp only [real_inner_smul_left,real_inner_smul_right]
    nlinarith only [mul_nonneg (sq_nonneg (r*s*t)) (hn i x y z hx hy hz)]
  refine ⟨fun i => closure (T i),fun i => isClosed_closure,fun i => extension (ht i), ?_,?_,fun x => subset_closure ⟨x,rfl,1,one_smul _ _⟩⟩
  · apply eq_univ_of_forall
    intro v
    apply mem_iUnion.mpr
    by_cases hv : v = 0
    · let x : UnitSphere := ⟨EuclideanSpace.single 0 1,by simp⟩
      exact ⟨c x, subset_closure ⟨x,rfl,0,by simp [hv]⟩⟩
    · let x : UnitSphere := ⟨NormedSpace.normalize v,by simpa using norm_normalize hv⟩
      exact ⟨c x,subset_closure ⟨x,rfl,‖v‖,norm_smul_normalize v⟩⟩
  · intro i x hx
    apply closure_minimal (t := (fun t : V => -t) ⁻¹' closure (T i)) _ (isClosed_closure.preimage continuous_neg) hx
    rintro _ ⟨y,hy,t,rfl⟩
    exact subset_closure ⟨y,hy,-t,neg_smul ..⟩

structure Body where
  s : Set V
  cv : Convex ℝ s
  cl : IsClosed s
  solid : (interior s).Nonempty
  dual : ∀ x, x ∈ s ↔ ∀ y ∈ s, 0 ≤ inner ℝ x y

lemma completeAcute {S : Set V} (hS : Acute S) : ∃ C : ProperCone ℝ V,
    S ⊆ C ∧ ProperCone.innerDual (C : Set V) = C := by
  classical
  have hchain : ∀ c ⊆ {A : Set V | Acute A}, IsChain (· ⊆ ·) c → c.Nonempty → ∃ U ∈ {A : Set V | Acute A}, ∀ A ∈ c, A ⊆ U := by
    intro c hc hcc _
    refine ⟨⋃₀ c, ?_, fun A hA => subset_sUnion_of_mem hA⟩
    rintro x ⟨A,hA,hx⟩ y ⟨B,hB,hy⟩
    rcases hcc.total hA hB with hab | hba
    · exact hc hB x (hab hx) y hy
    · exact hc hA x hx y (hba hy)
  obtain ⟨M,hSM,hm⟩ := zorn_subset_nonempty _ hchain S hS
  have heq : (ProperCone.innerDual M : Set V) = M := by
    apply Subset.antisymm _ (fun x hx => ProperCone.mem_innerDual.mpr fun y hy => hm.1 y hy x hx)
    intro x hx
    have hin : Acute (insert x M) := by
      rintro a (rfl | ha) b (rfl | hb)
      · exact real_inner_self_nonneg
      · rw [real_inner_comm]; exact ProperCone.mem_innerDual.mp hx hb
      · exact ProperCone.mem_innerDual.mp hx ha
      · exact hm.1 a ha b hb
    exact hm.2 hin (subset_insert x M) (mem_insert x M)
  exact ⟨ProperCone.innerDual M, by rwa [heq], by rw [heq]⟩

lemma shift (x a : V) : Tendsto (fun t : ℝ => x + t • a) (𝓝[>] 0) (𝓝 x) := by
  simpa using ((show Continuous (fun t : ℝ => x + t • a) by fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
lemma anchor {S : Set V} (hS : Triple S) {a x : V} (ha : a ∈ interior S) (ha0 : a ≠ 0) (hx : x ∈ S) (hx0 : x ≠ 0) : inner ℝ a x ≠ 0 := by
  intro haz
  have hxa : inner ℝ x a = 0 := (real_inner_comm ..).trans haz
  let p (t : ℝ) := a + t • x
  let q (t : ℝ) := a - t • x
  have hp : Tendsto p (𝓝[>] 0) (𝓝 a) := shift a x
  have hq : Tendsto q (𝓝[>] 0) (𝓝 a) := by
    simpa [q] using ((show Continuous q by dsimp [q]; fun_prop).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  have hpos := (hp.inner hq).eventually (lt_mem_nhds (real_inner_self_pos.mpr ha0))
  have hpt : ∀ᶠ t in 𝓝[>] 0, p t ∈ S := hp (mem_interior_iff_mem_nhds.mp ha)
  have hqt : ∀ᶠ t in 𝓝[>] 0, q t ∈ S := hq (mem_interior_iff_mem_nhds.mp ha)
  have htpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hp',hq',ht0⟩ := (hpos.and (hpt.and (hqt.and htpos))).exists
  have hn := hS x hx (p t) hp' (q t) hq'
  have hxx := real_inner_self_pos.mpr hx0
  have hp1 : 0 < inner ℝ x (p t) := by simpa [p, inner_add_right, inner_smul_right, hxa] using mul_pos ht0 hxx
  have hq1 : inner ℝ x (q t) < 0 := by simpa [q, inner_sub_right, inner_smul_right, hxa] using neg_lt_zero.mpr (mul_pos ht0 hxx)
  exact (not_lt_of_ge hn) (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hp1 hq1) ht)

lemma liftThick {S : Set V} (hS : Triple S) (hneg : ∀ x ∈ S, -x ∈ S) (hS0 : (interior S).Nonempty) : ∃ C : Body, S ⊆ sym C.s := by
  obtain ⟨a,ha,ha0⟩ := (dense_compl_singleton (0 : V)).inter_open_nonempty _ isOpen_interior hS0
  let A := {x ∈ S | 0 < inner ℝ a x}
  have hac : Acute A := by
    intro x hx y hy
    exact nonneg_of_mul_nonneg_right (hS a (interior_subset ha) x hx.1 y hy.1) (mul_pos hx.2 hy.2)
  obtain ⟨C,hC,hsd⟩ := completeAcute hac
  have hi : a ∈ interior (C : Set V) := by
    apply interior_maximal (t := interior S ∩ {x | 0 < inner ℝ a x}) (fun x hx => hC ⟨interior_subset hx.1,hx.2⟩) (isOpen_interior.inter (isOpen_lt continuous_const (by fun_prop)))
    exact ⟨ha,real_inner_self_pos.mpr ha0⟩
  let B : Body := ⟨C,C.convex,C.isClosed,⟨a,hi⟩,by
    intro x
    conv_lhs => rw [←hsd]
    change x ∈ ProperCone.innerDual (C : Set V) ↔ _
    rw [ProperCone.mem_innerDual]
    constructor
    · intro h y hy; exact (real_inner_comm ..).ge.trans' (h hy)
    · intro h y hy; exact (real_inner_comm ..).ge.trans' (h y hy)⟩
  refine ⟨B,fun x hx => ?_⟩
  by_cases h : x = 0
  · exact Or.inl (h ▸ C.zero_mem)
  rcases lt_or_gt_of_ne (anchor hS ha ha0 hx h) with hn | hp
  · exact Or.inr (hC ⟨hneg x hx, by simpa only [inner_neg_right, neg_pos] using hn⟩)
  · exact Or.inl (hC ⟨hx,hp⟩)

lemma Body.ac (C : Body) : Pos C.s := fun x hx y hy => (C.dual x).mp hx y hy
lemma Body.z (C : Body) : (0 : V) ∈ C.s := (C.dual _).2 (by simp)
lemma Body.pos (C : Body) {a n : V} (ha : a ∈ interior C.s) (hn : n ∈ C.s) (hn0 : n ≠ 0) : 0 < inner ℝ n a := by
  let f := (InnerProductSpace.toDual ℝ V) n
  have hf : f ≠ 0 := by simpa [f] using hn0
  have h := interior_maximal (s := Ici (0 : ℝ)) (t := f '' interior C.s) (image_subset_iff.mpr fun x hx => C.ac hn (interior_subset hx)) (f.isOpenMap_of_ne_zero hf _ isOpen_interior) (mem_image_of_mem f ha)
  simpa [interior_Ici,f] using h
lemma int_flip (S : Set V) : interior (flip S) = flip (interior S) := (Homeomorph.neg V).preimage_interior S |>.symm

def Body.opp (C : Body) : Body where
  s := flip C.s
  cv := C.cv.linear_preimage (-LinearMap.id : V →ₗ[ℝ] V)
  cl := C.cl.preimage continuous_neg
  solid := by obtain ⟨a,ha⟩ := C.solid; refine ⟨-a,?_⟩; rw [int_flip]; change - -a ∈ interior C.s; simpa
  dual := by
    intro x
    change -x ∈ C.s ↔ _
    rw [C.dual]
    constructor
    · intro h y hy; simpa using h (-y) hy
    · intro h y hy; have hh := h (-y) (show -y ∈ flip C.s by simpa [flip] using hy); simpa using hh

lemma separator (C D : Body) (hd : Disjoint (interior C.s) (interior D.s)) : ∃ x ∈ C.s ∩ flip D.s, x ≠ 0 := by
  have hd' : Disjoint (interior D.s) C.s := by
    rw [← C.cl.closure_eq, ← C.cv.closure_interior_eq_closure_of_nonempty_interior C.solid]
    refine Set.disjoint_left.mpr (fun x hx hx' => ?_)
    obtain ⟨a,ha,hb⟩ := mem_closure_iff.mp hx' (interior D.s) isOpen_interior hx
    exact Set.disjoint_left.mp hd hb ha
  obtain ⟨f,t,hf,hdf,hcf⟩ := geometric_hahn_banach_of_nonempty_interior D.cv C.cv hd' D.solid ⟨0,C.z⟩
  have ht : t = 0 := by have := hdf 0 D.z; have := hcf 0 C.z; simpa using le_antisymm ‹t ≤ f 0› ‹f 0 ≤ t›
  subst t
  let x := (InnerProductSpace.toDual ℝ V).symm f
  refine ⟨x,⟨(C.dual _).mpr (fun y hy => by simpa [x] using hcf y hy), (D.dual _).mpr (fun y hy => by simpa [x, inner_neg_left] using hdf y hy)⟩, ?_⟩
  simpa [x] using hf

lemma acute_pointed {A : Set V} (h : Pos A) {x : V} (hp : x ∈ A) (hn : -x ∈ A) : x = 0 := by
  by_contra h0
  have h' := h hp hn
  rw [inner_neg_right] at h'
  linarith [real_inner_self_pos.mpr h0]
lemma ortho_small {P Q : Set V} (hpq : ∀ x ∈ P, ∀ y ∈ Q, inner ℝ x y = 0) : Module.finrank ℝ (span ℝ P) ≤ 1 ∨ Module.finrank ℝ (span ℝ Q) ≤ 1 := by
  have hle : span ℝ Q ≤ (span ℝ P)ᗮ := (Submodule.isOrtho_span.mpr (fun x hx y hy => hpq x hx y hy)).symm
  have hd := Submodule.finrank_mono hle
  have hs := Submodule.finrank_add_finrank_orthogonal (span ℝ P)
  have hv : Module.finrank ℝ V = 3 := by simp [V, Ambient]
  omega
lemma small_line {P : Set V} (h : Module.finrank ℝ (span ℝ P) ≤ 1) {u : V} (hu : u ∈ P) (hu0 : u ≠ 0) : P ⊆ (ℝ ∙ u : Submodule ℝ V) := by
  have hl : ℝ ∙ u ≤ span ℝ P := span_le.mpr (singleton_subset_iff.mpr (subset_span hu))
  have he := Submodule.eq_of_le_of_finrank_le hl (show Module.finrank ℝ (span ℝ P) ≤ Module.finrank ℝ (ℝ ∙ u) by simpa [finrank_span_singleton hu0] using h)
  rw [he]; exact subset_span
lemma collision {A B : Set V} (ha : Pos A) (hb : Pos B) {x y : V} (hx : x ∈ A ∩ B) (hy : y ∈ A ∩ flip B) : inner ℝ x y = 0 := by
  apply le_antisymm _ (ha hx.1 hy.1)
  simpa [inner_neg_right] using hb hx.2 hy.2
lemma contact {A B : Set V} (ha : Pos A) (hb : Pos B) (hp : ∃ p ∈ A ∩ B, p ≠ 0) (hq : ∃ q ∈ A ∩ flip B, q ≠ 0) : ∃ n ∈ A, n ≠ 0 ∧ ∀ x ∈ A, (x ∈ sym B) → inner ℝ n x = 0 ∨ x ∈ (ℝ ∙ n : Submodule ℝ V) := by
  rcases ortho_small (fun _ hx _ hy => collision ha hb hx hy) with h | h
  · obtain ⟨n,hn,hn0⟩ := hp
    refine ⟨n, hn.1, hn0, fun x hx h' => ?_⟩
    rcases h' with h' | h'
    · exact Or.inr (small_line h hn hn0 ⟨hx,h'⟩)
    · exact Or.inl (collision ha hb hn ⟨hx,h'⟩)
  · obtain ⟨n,hn,hn0⟩ := hq
    refine ⟨n, hn.1, hn0, fun x hx h' => ?_⟩
    rcases h' with h' | h'
    · exact Or.inl ((real_inner_comm ..).trans (collision ha hb ⟨hx,h'⟩ hn))
    · exact Or.inr (small_line h hn hn0 ⟨hx,h'⟩)

lemma meetOnPlane (M : Submodule ℝ V) (hM : 1 < Module.finrank ℝ M) (A B : Set V) (hA : IsClosed A) (hB : IsClosed B) (ha : Pos A) (hb : Pos B) (hc : ∀ x ∈ M, x ∈ A ∨ -x ∈ A ∨ x ∈ B ∨ -x ∈ B) : ∃ x ∈ A ∩ B, x ≠ 0 ∧ x ∈ M := by
  let U : Set M := M.subtype ⁻¹' (A ∪ flip B)
  let W : Set M := M.subtype ⁻¹' (flip A ∪ B)
  have hU : IsClosed U := (hA.union (hB.preimage continuous_neg)).preimage continuous_subtype_val
  have hW : IsClosed W := ((hA.preimage continuous_neg).union hB).preimage continuous_subtype_val
  let T : Set M := {0}ᶜ
  have hr : 1 < Module.rank ℝ M := by rw [← Module.finrank_eq_rank]; exact_mod_cast hM
  have hcon := isConnected_compl_singleton_of_one_lt_rank hr (0 : M)
  have cover : T ⊆ U ∪ W := by
    intro x _
    rcases hc x x.2 with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  obtain ⟨v,hv⟩ := hcon.1
  have hvn : -v ∈ T := by simpa [T] using hv
  have flipU (x : M) : -x ∈ U ↔ x ∈ W := by change ((-(x : V)) ∈ A ∨ - -(x : V) ∈ B) ↔ (_ ∨ _); simp [flip]
  have flipW (x : M) : -x ∈ W ↔ x ∈ U := by simpa using (flipU (-x)).symm
  have hbth : (T ∩ U).Nonempty ∧ (T ∩ W).Nonempty := by
    rcases cover hv with h | h
    · exact ⟨⟨v,hv,h⟩, ⟨-v,hvn,(flipW v).2 h⟩⟩
    · exact ⟨⟨-v,hvn,(flipU v).2 h⟩, ⟨v,hv,h⟩⟩
  obtain ⟨x,hxt,hux,hwx⟩ := isPreconnected_closed_iff.mp hcon.2 U W hU hW cover hbth.1 hbth.2
  have hx0 : (x : V) ≠ 0 := fun h => hxt (show x = 0 from Subtype.ext h)
  rcases hux with h | h <;> rcases hwx with k | k
  · exact (hx0 (acute_pointed ha h k)).elim
  · exact ⟨x,⟨h,k⟩, hx0, x.2⟩
  · exact ⟨-(x : V),⟨k,h⟩,neg_ne_zero.mpr hx0,M.neg_mem x.2⟩
  · exact (hx0 (acute_pointed hb k h)).elim

lemma no_open_subspace (M : Submodule ℝ V) (hM : M ≠ ⊤) : interior (M : Set V) = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro a ha
  apply hM
  apply eq_top_iff.mpr
  intro x _
  have ev : ∀ᶠ t : ℝ in 𝓝[>] 0, a + t • x ∈ M := shift a x (mem_interior_iff_mem_nhds.mp ha)
  obtain ⟨t,ht,hpos⟩ := (ev.and (show ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t from self_mem_nhdsWithin)).exists
  have ht' : t • x ∈ M := by simpa using M.sub_mem ht (interior_subset ha)
  simpa [hpos.ne'] using M.smul_mem t⁻¹ ht'
lemma plane_rank (v : V) : 1 < Module.finrank ℝ ((ℝ ∙ v)ᗮ : Submodule ℝ V) := by
  classical
  have hd := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ v)
  have hle := finrank_span_finset_le_card (R := ℝ) ({v} : Finset V)
  change Module.finrank ℝ (span ℝ (({v} : Finset V) : Set V)) ≤ _ at hle
  rw [Finset.coe_singleton,Finset.card_singleton] at hle
  have hi : Module.finrank ℝ V = 3 := by simp [V, Ambient]
  omega
lemma no_double_slice {U A B : Set V} (ho : IsOpen U) (hu : U.Nonempty) (hac : IsClosed A) (hbc : IsClosed B) (ha : Pos A) (hb : Pos B) (hc : ∀ u ∈ U, ∀ x ∈ (ℝ ∙ u)ᗮ, x ∈ sym A ∨ x ∈ sym B) : False := by
  have hm (u : V) (hu' : u ∈ U) : (∃ x ∈ A ∩ B, x ≠ 0 ∧ inner ℝ u x = 0) ∧ (∃ x ∈ A ∩ flip B, x ≠ 0 ∧ inner ℝ u x = 0) := by
    let M := (ℝ ∙ u)ᗮ
    have hb' : Pos (flip B) := fun x hx y hy => by simpa using hb hx hy
    have hgen (D : Set V) (hD : IsClosed D) (hd : Pos D) (hs : sym B ⊆ sym D) : ∃ x ∈ A ∩ D, x ≠ 0 ∧ inner ℝ u x = 0 := by
      obtain ⟨x,hx,h0,hp⟩ := meetOnPlane M (plane_rank u) A D hac hD ha hd (fun x hx => by
        rcases hc u hu' x hx with (h | h) | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr (hs h)))
      exact ⟨x,hx,h0,hp u (mem_span_singleton_self _)⟩
    exact ⟨hgen B hbc hb Subset.rfl, hgen _ (hbc.preimage continuous_neg) hb' (fun x hx => by rcases hx with h | h; exact Or.inr (by simpa [flip] using h); exact Or.inl h)⟩
  have impossible (P : Set V) (hp : Module.finrank ℝ (span ℝ P) ≤ 1) (hit : ∀ u ∈ U, ∃ x ∈ P, x ≠ 0 ∧ inner ℝ u x = 0) : False := by
    obtain ⟨u,hu'⟩ := hu
    obtain ⟨x,hx,h0,_⟩ := hit u hu'
    have incl : U ⊆ ((ℝ ∙ x)ᗮ : Submodule ℝ V) := by
      intro v hv
      obtain ⟨y,hy,hy0,hvy⟩ := hit v hv
      obtain ⟨r,hr⟩ := mem_span_singleton.mp (small_line hp hx h0 hy)
      have hr0 : r ≠ 0 := fun he => hy0 (by rw [←hr, he, zero_smul])
      rw [←hr,real_inner_smul_right] at hvy
      have hvx := (mul_eq_zero.mp hvy).resolve_left hr0
      intro z hz
      obtain ⟨s,rfl⟩ := mem_span_singleton.mp hz
      rw [real_inner_smul_left, show inner ℝ x v = 0 from (real_inner_comm ..).trans hvx, mul_zero]
    have hproper : (ℝ ∙ x)ᗮ ≠ ⊤ := by
      intro he
      have hmem : x ∈ (ℝ ∙ x)ᗮ := he ▸ mem_top
      exact (real_inner_self_pos.mpr h0).ne' (hmem x (mem_span_singleton_self _))
    exact (no_open_subspace _ hproper ▸ interior_maximal incl ho hu' : u ∈ (∅ : Set V))
  rcases ortho_small (fun x hx y hy => collision ha hb hx hy) with h | h
  · exact impossible _ h (fun u hu' => (hm u hu').1)
  · exact impossible _ h (fun u hu' => (hm u hu').2)

lemma apart (C : Fin 4 → Body) (hc : ∀ x, ∃ i, x ∈ sym (C i).s) {i j : Fin 4} (hij : i ≠ j) (D : Body) (hD : sym (C j).s ⊆ sym D.s) : Disjoint (interior (C i).s) (interior D.s) := by
  obtain ⟨k,l,hkl⟩ : ∃ k l : Fin 4, ∀ m : Fin 4, m = i ∨ m = j ∨ m = k ∨ m = l := by fin_cases i <;> fin_cases j <;> first | contradiction | decide
  apply Set.disjoint_left.mpr
  intro a h1 h2
  apply no_double_slice (isOpen_interior.inter isOpen_interior) ⟨a,h1,h2⟩ (C k).cl (C l).cl (C k).ac (C l).ac
  intro u hu x hx
  by_cases hz : x = 0
  · exact Or.inl (Or.inl (hz ▸ (C k).z))
  have huper := hx u (mem_span_singleton_self _)
  have hxu : inner ℝ x u = 0 := (real_inner_comm ..).trans huper
  have exclude (T : Body) (ht : u ∈ interior T.s) : x ∉ sym T.s := by
    rintro (h | h)
    · exact (T.pos ht h hz).ne' hxu
    · have he := T.pos ht h (neg_ne_zero.mpr hz)
      rw [inner_neg_left,hxu,neg_zero] at he
      exact he.false
  obtain ⟨m,hm⟩ := hc x
  rcases hkl m with rfl | rfl | rfl | rfl
  · exact (exclude _ hu.1 hm).elim
  · exact (exclude _ hu.2 (hD hm)).elim
  · exact Or.inl hm
  · exact Or.inr hm

lemma chooseBodies (S : Fin 4 → Set V) (ht : ∀ i, Triple (S i)) (hn : ∀ i, ∀ x ∈ S i, -x ∈ S i) (hcl : ∀ i, IsClosed (S i)) (hcov : (⋃ i,S i) = univ) : ∃ C : Fin 4 → Body, (∀ i, S i ⊆ sym (C i).s) ∧ ∀ x, ∃ i, x ∈ sym (C i).s := by
  classical
  obtain ⟨j,hj⟩ := nonempty_interior_of_iUnion_of_closed hcl hcov
  let J := {i : Fin 4 // (interior (S i)).Nonempty}
  choose D hD using fun i : J => liftThick (ht i) (hn i) i.2
  let g (i : Fin 4) : J := if h : (interior (S i)).Nonempty then ⟨i,h⟩ else ⟨j,hj⟩
  let C (i : Fin 4) := D (g i)
  have hcl' : IsClosed (⋃ i,sym (C i).s) := isClosed_iUnion_of_finite fun i => (C i).cl.union ((C i).cl.preimage continuous_neg)
  have hSub (i : Fin 4) (h : (interior (S i)).Nonempty) : S i ⊆ sym (C i).s := by simpa [C,g,h] using hD ⟨i,h⟩
  have hd := dense_iUnion_interior_of_closed hcl hcov
  have hc (x : V) : ∃ i, x ∈ sym (C i).s := by
    apply mem_iUnion.mp
    apply closure_minimal (s := ⋃ i, interior (S i)) _ hcl' (hd x)
    rintro y hy; obtain ⟨i,hi⟩ := mem_iUnion.mp hy
    exact mem_iUnion.mpr ⟨i,hSub i ⟨y,hi⟩ (interior_subset hi)⟩
  refine ⟨C,fun i => hSub i (by
    by_contra h
    have hne : i ≠ j := fun he => h (he ▸ hj)
    have heq : C i = C j := by simp [C,g,h,hj]
    have hdis := apart C hc hne (C j) Subset.rfl
    rw [heq] at hdis
    obtain ⟨a,ha⟩ := (C j).solid
    exact disjoint_left.mp hdis ha ha),hc⟩

lemma avoid_planes (M : Fin 3 → Submodule ℝ V) (hM : ∀ i, M i ≠ ⊤) {U : Set V} (ho : IsOpen U) (hu : U.Nonempty) : ∃ x ∈ U, ∀ i, x ∉ M i := by
  have hc : ∀ i, IsOpen ((M i : Set V)ᶜ) := fun i => (M i).closed_of_finiteDimensional.isOpen_compl
  have hd : ∀ i, Dense ((M i : Set V)ᶜ) := fun i => interior_eq_empty_iff_dense_compl.mp (no_open_subspace _ (hM i))
  obtain ⟨x, hx, hx'⟩ := (dense_iInter_of_isOpen hc hd).inter_open_nonempty U ho hu
  exact ⟨x,hx,mem_iInter.mp hx'⟩
lemma pair_plane (y v : V) : span ℝ ({y,v} : Set V) ≠ ⊤ := by
  classical
  intro he
  have hd := finrank_span_finset_le_card (R := ℝ) ({y,v} : Finset V)
  have hh : (({y,v} : Finset V) : Set V) = {y,v} := by ext; simp
  change Module.finrank ℝ (span ℝ (({y,v} : Finset V) : Set V)) ≤ _ at hd
  rw [hh,he,finrank_top] at hd
  have h3 : Module.finrank ℝ V = 3 := by simp [V,Ambient]
  have := Finset.card_insert_le y {v}
  simp at this
  omega
lemma filled {A B : Set V} (hA : IsClosed A) (hB : IsClosed B) (hcover : ∀ x, x ∈ A ∨ x ∈ B) (n : Fin 3 → V) (hcont : ∀ x ∈ A, x ∈ B → ∃ j, inner ℝ (n j) x = 0 ∨ x ∈ (ℝ ∙ n j : Submodule ℝ V)) (hsolid : ∃ U : Set V, IsOpen U ∧ U.Nonempty ∧ U ⊆ A ∧ ∀ a ∈ U, ∀ j, 0 < inner ℝ (n j) a) : ∀ y, (∀ j, 0 ≤ inner ℝ (n j) y) → y ∈ A := by
  classical
  obtain ⟨U,ho,hu,hus,hup⟩ := hsolid
  have strict (y : V) (hy : ∀ j, 0 < inner ℝ (n j) y) : y ∈ A := by
    by_contra hyout
    let M (j : Fin 3) := span ℝ ({y,n j} : Set V)
    obtain ⟨a,ha,haM⟩ := avoid_planes M (fun j => pair_plane y (n j)) ho hu
    obtain ⟨z,hz,hza,hzb⟩ := isPreconnected_closed_iff.mp (convex_segment a y).isPreconnected A B hA hB (fun w _ => hcover w) ⟨a,left_mem_segment ..,hus ha⟩ ⟨y,right_mem_segment ..,(hcover y).resolve_left hyout⟩
    obtain ⟨j,hj⟩ := hcont z hza hzb
    obtain ⟨s,t,hs,ht,hst,rfl⟩ := hz
    have hs' : 0 < s := by
      rcases hs.eq_or_lt with he | he
      · have h1 : t = 1 := by linarith
        exfalso; apply hyout; simpa [←he,h1] using hza
      · exact he
    rcases hj with hj | hj
    · rw [inner_add_right, real_inner_smul_right, real_inner_smul_right] at hj
      nlinarith [mul_pos hs' (hup a ha j), mul_nonneg ht (hy j).le]
    · apply haM j
      have hn : n j ∈ M j := subset_span (by simp)
      have hyM : y ∈ M j := subset_span (by simp)
      have hsm := (M j).sub_mem ((span_le.mpr (singleton_subset_iff.mpr hn)) hj) ((M j).smul_mem t hyM)
      simpa [hs'.ne'] using (M j).smul_mem s⁻¹ hsm
  intro y hy
  obtain ⟨a,ha⟩ := hu
  apply hA.mem_of_tendsto (shift y a)
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  exact strict _ (fun j => by rw [inner_add_right, real_inner_smul_right]; exact add_pos_of_nonneg_of_pos (hy _) (mul_pos ht (hup _ ha _)))

lemma ortho (n : Fin 3 → V) (S : Set V) (hmem : ∀ i, n i ∈ S) (hpos : Acute S) (hf : ∀ x, (∀ i, 0 ≤ inner ℝ (n i) x) → x ∈ S) : ∀ i j, i ≠ j → inner ℝ (n i) (n j) = 0 := by
  classical
  let L : V →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi fun i => innerₛₗ ℝ (n i)
  have hL (x : V) (i : Fin 3) : L x i = inner ℝ (n i) x := rfl
  have hker : LinearMap.ker L = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    have hz : ∀ i, inner ℝ (n i) x = 0 := fun i => congrFun (LinearMap.mem_ker.mp hx) i
    have h1 := hf x (fun i => (hz i).ge)
    have h2 := hf (-x) (by simp [inner_neg_right,hz])
    exact acute_pointed (fun a ha b hb => hpos a ha b hb) h1 h2
  have hinj := LinearMap.ker_eq_bot.mp hker
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L) (by simp [V, Ambient])).mp hinj
  let B := LinearEquiv.ofBijective L ⟨hinj,hsurj⟩
  let f (i : Fin 3) := B.symm (Pi.single i 1)
  have hd (i j : Fin 3) : inner ℝ (n i) (f j) = if j = i then 1 else 0 := by
    change B (B.symm _) i = _
    simp [Pi.single_apply,eq_comm]
  have hfm (j : Fin 3) : f j ∈ S := hf _ (fun i => by rw [hd]; split <;> norm_num)
  have hex (x : V) : ∑ i, inner ℝ (n i) x • f i = x := by
    apply hinj
    ext j
    simp [hL,inner_sum,inner_smul_right,hd]
  intro i j hij
  have he : ∑ k, inner ℝ (n k) (n i) * inner ℝ (f k) (f j) = 0 := by
    simpa [sum_inner,real_inner_smul_left,hd,hij.symm] using congrArg (fun x : V => inner ℝ x (f j)) (hex (n i))
  have ht := (Finset.sum_eq_zero_iff_of_nonneg (fun k (_ : k ∈ Finset.univ) => mul_nonneg (hpos _ (hmem k) _ (hmem i)) (hpos _ (hfm k) _ (hfm j)))).mp he j (Finset.mem_univ _)
  have hn : f j ≠ 0 := by intro heq; simpa [heq] using hd j j
  rw [real_inner_comm]
  exact (mul_eq_zero.mp ht).resolve_right (real_inner_self_pos.mpr hn).ne'

lemma final_geom (C : Fin 4 → Body) (hc : ∀ x, ∃ i, x ∈ sym (C i).s) (i : Fin 4) : ∃ b : OrthonormalBasis (Fin 3) ℝ V, ∀ x ∈ (C i).s, ∀ j, 0 ≤ b.repr x j := by
  classical
  have ct (j : Fin 4) (hij : i ≠ j) : ∃ n ∈ (C i).s, n ≠ 0 ∧ ∀ x ∈ (C i).s, (x ∈ sym (C j).s) → inner ℝ n x = 0 ∨ x ∈ (ℝ ∙ n : Submodule ℝ V) := by
    apply contact (C i).ac (C j).ac _ (separator _ _ (apart C hc hij (C j) Subset.rfl))
    have hh : sym (C j).s ⊆ sym (C j).opp.s := by
      intro x hx; rcases hx with h | h
      · exact Or.inr (by change - -x ∈ (C j).s; simpa)
      · exact Or.inl h
    obtain ⟨x,hx,hx0⟩ := separator _ _ (apart C hc hij _ hh)
    exact ⟨x,⟨hx.1,by have h := hx.2; change - -x ∈ (C j).s at h; simpa using h⟩,hx0⟩
  let f := finSuccAboveEquiv i
  choose n hn hn0 hnct using fun j : Fin 3 => ct (f j).val (f j).2.symm
  let B := flip (C i).s ∪ ⋃ j : Fin 3, sym (C (f j)).s
  have hcl : IsClosed B := ((C i).cl.preimage continuous_neg).union (isClosed_iUnion_of_finite fun j => (C (f j)).cl.union ((C (f j)).cl.preimage continuous_neg))
  have hc' (x : V) : x ∈ (C i).s ∨ x ∈ B := by
    obtain ⟨j,hj⟩ := hc x
    by_cases h : j = i
    · subst j; exact hj.imp_right Or.inl
    · obtain ⟨k,hk⟩ := f.surjective ⟨j,h⟩
      exact Or.inr (Or.inr (mem_iUnion.mpr ⟨k,by simpa [hk] using hj⟩))
  have hct (x : V) (hx : x ∈ (C i).s) (hb : x ∈ B) : ∃ j, inner ℝ (n j) x = 0 ∨ x ∈ (ℝ ∙ n j : Submodule ℝ V) := by
    rcases hb with hneg | ho
    · exact ⟨0,Or.inl (by simp [acute_pointed (C i).ac hx hneg])⟩
    · obtain ⟨j,hj⟩ := mem_iUnion.mp ho
      exact ⟨j,hnct j x hx hj⟩
  have hall := filled (C i).cl hcl hc' n hct ⟨_,isOpen_interior,(C i).solid,interior_subset,fun a ha j => (C i).pos ha (hn j) (hn0 j)⟩
  have hor := ortho n _ hn (fun x hx y hy => (C i).ac hx hy) hall
  let w (j : Fin 3) := NormedSpace.normalize (n j)
  have hw : Orthonormal ℝ w := ⟨fun j => norm_normalize (hn0 j), fun {j k} hjk => by simp [w,NormedSpace.normalize,real_inner_smul_left,real_inner_smul_right,hor j k hjk]⟩
  let b := basisOfOrthonormalOfCardEqFinrank hw (by simp [V,Ambient])
  let o := b.toOrthonormalBasis (by simpa [b,coe_basisOfOrthonormalOfCardEqFinrank] using hw)
  refine ⟨o,fun x hx j => ?_⟩
  rw [o.repr_apply_apply]
  have hoj : o j = w j := by simp [o,b,coe_basisOfOrthonormalOfCardEqFinrank]
  rw [hoj]
  simp only [w,NormedSpace.normalize,real_inner_smul_left]
  exact mul_nonneg (by positivity) ((C i).ac (hn j) hx)
end ConePartition

open ConePartition

theorem OMA.solution : type_of% @OMA.S_mo_140413.main := by
  intro c _ _ hw i
  obtain ⟨S,hcl,ht,hcov,hn,hs⟩ := classes c (tri_of_distinct c hw)
  obtain ⟨C,hsub,hc⟩ := chooseBodies S ht hn hcl hcov
  obtain ⟨b,hb⟩ := final_geom C hc i
  refine ⟨b,fun x hx => ?_⟩
  rcases hsub i (hx ▸ hs x) with hp | hm
  · exact Or.inl (hb x.val hp)
  · exact Or.inr (fun j => by simpa using hb (-x.val) hm j)