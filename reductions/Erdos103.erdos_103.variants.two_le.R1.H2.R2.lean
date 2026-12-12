import OMAReductions.R_Erdos103_erdos_103_variants_two_le_R1

-- Reduction Erdos103.erdos_103.variants.two_le.R1.H2.R2 of step Erdos103.erdos_103.variants.two_le.R1.H2
-- Credit: @connoranderson

/-! First variations, redundant rigidity and positive contact stresses. -/

open EuclideanGeometry Filter Finset Erdos103
open scoped Classical ENNReal Topology RealInnerProductSpace

namespace OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2

/-- The exact quadratic term is favorable on a lower distance constraint. -/
lemma along (x y v w : ℝ²) (t : ℝ) :
    dist (x+t • v) (y+t • w) ^ 2 =
      dist x y ^ 2 + t * (2 * inner ℝ (x-y) (v-w) + t * ‖v-w‖^2) := by
  rw [dist_eq_norm,dist_eq_norm,show x+t • v-(y+t • w) = (x-y)+t • (v-w) by
    rw [smul_sub]; abel]
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

lemma noEqual (x y v w : ℝ²) (h : v ≠ w) (d : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, dist (x+t • v) (y+t • w) ≠ d := by
  by_cases eq : dist x y = d
  · have hn : 0 < ‖v-w‖ := norm_pos_iff.mpr (sub_ne_zero.mpr h)
    have aux : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * inner ℝ (x-y) (v-w) + t * ‖v-w‖^2 ≠ 0 := by
      by_cases h₀ : inner ℝ (x-y) (v-w) = 0
      · filter_upwards [self_mem_nhdsWithin] with t ht
        have ht' : 0 < t := ht
        rw [h₀]
        positivity
      · have hc : Continuous fun t : ℝ => 2 * inner ℝ (x-y) (v-w) + t * ‖v-w‖^2 :=
          by fun_prop
        exact (hc.continuousWithinAt).eventually (eventually_ne_nhds (by simp [h₀]))
    filter_upwards [aux, self_mem_nhdsWithin] with t ht hp
    intro he
    have he' := along x y v w t
    rw [he,eq] at he'
    exact (mul_ne_zero (ne_of_gt (show 0 < t from hp)) ht) (by linarith)
  · have hc : Continuous fun t : ℝ => dist (x+t • v) (y+t • w) := by fun_prop
    exact hc.continuousWithinAt.eventually (eventually_ne_nhds (by simpa using eq))

lemma stayInRange {x y v w : ℝ²} {D : ℝ} (lo : 1 ≤ dist x y) (hi : dist x y ≤ D)
    (u : dist x y = 1 → 0 ≤ inner ℝ (x-y) (v-w))
    (d : dist x y = D → v = w ∨ inner ℝ (x-y) (v-w) < 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, 1 ≤ dist (x+t • v) (y+t • w) ∧ dist (x+t • v) (y+t • w) ≤ D := by
  have hc : Continuous fun t : ℝ => dist (x+t • v) (y+t • w) := by fun_prop
  apply Filter.Eventually.and
  · rcases lo.eq_or_lt with he|hl
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have hp : 0 < t := ht
      have h₁ := u he.symm
      have h₂ := along x y v w t
      have h₃ : 0 ≤ t * (2 * inner ℝ (x-y) (v-w) + t * ‖v-w‖ ^ 2) := by positivity
      nlinarith [show 0 ≤ dist (x+t • v) (y+t • w) from dist_nonneg]
    · exact (hc.continuousWithinAt.eventually (eventually_gt_nhds (by simpa using hl))).mono
        fun _ h => h.le
  · rcases hi.eq_or_lt with he|hl
    · rcases d he with rfl|hd
      · exact Eventually.of_forall fun t => by simpa using he.le
      · have ha : Continuous fun t : ℝ => 2 * inner ℝ (x-y) (v-w) + t * ‖v-w‖^2 :=
          by fun_prop
        have hb : ∀ᶠ t : ℝ in 𝓝[>] 0, 2 * inner ℝ (x-y) (v-w) + t * ‖v-w‖^2 < 0 :=
          ha.continuousWithinAt.eventually (eventually_lt_nhds (by simp; linarith))
        filter_upwards [hb,self_mem_nhdsWithin] with t ht hp
        have hm := mul_neg_of_pos_of_neg (show 0 < t from hp) ht
        nlinarith [along x y v w t,show 0 ≤ dist x y from dist_nonneg]
    · exact (hc.continuousWithinAt.eventually (eventually_lt_nhds (by simpa using hl))).mono
        fun _ h => h.le

/-- Simultaneous straight-line motion. The chosen pair can be made
to avoid any prescribed finite distance spectrum. -/
lemma motion {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A)
    (v : ℝ² → ℝ²)
    (hu : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y))
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      v x = v y ∨ inner ℝ (x-y) (v x-v y) < 0)
    {a b : ℝ²} (ha : a ∈ A) (hb : b ∈ A) (hab : v a ≠ v b) (S : Finset ℝ) :
    ∃ B : Finset ℝ², IsMinimiser n B ∧ ∃ p ∈ B, ∃ q ∈ B, dist p q ∉ S := by
  let D := Metric.diam (A : Set ℝ²)
  let f := fun (t : ℝ) (x : ℝ²) => x+t • v x
  have hmove : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ x ∈ A, ∀ y ∈ A, x ≠ y →
      1 ≤ dist (f t x) (f t y) ∧ dist (f t x) (f t y) ≤ D := by
    apply (eventually_all_finite A.finite_toSet).mpr
    intro x hx
    apply (eventually_all_finite A.finite_toSet).mpr
    intro y hy
    by_cases he : x = y
    · exact Eventually.of_forall fun _ h => (h he).elim
    have hlo := hA.1.2 hx hy he
    change (1 : ℝ≥0∞) ≤ edist x y at hlo
    rw [edist_dist,← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg] at hlo
    have hhi := Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    exact (stayInRange hlo hhi (hu x hx y hy) (hd x hx y hy)).mono fun _ h _ => h
  have hnew : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ s ∈ S, dist (f t a) (f t b) ≠ s :=
    (eventually_all_finite S.finite_toSet).mpr fun s _ => noEqual _ _ _ _ hab s
  obtain ⟨t,ht,hs⟩ := (hmove.and hnew).exists
  have hinj : Set.InjOn (f t) (A : Set ℝ²) := by
    intro x hx y hy he
    by_contra hn
    have h := (ht x hx y hy hn).1
    rw [he,dist_self] at h
    norm_num at h
  let B := A.image (f t)
  have pair (x : ℝ²) (hx : x ∈ B) (y : ℝ²) (hy : y ∈ B) (ne : x ≠ y) :
      1 ≤ dist x y ∧ dist x y ≤ D := by
    obtain ⟨x,hxa,rfl⟩ := mem_image.mp hx
    obtain ⟨y,hya,rfl⟩ := mem_image.mp hy
    exact ht x hxa y hya fun h => ne (congrArg _ h)
  have sep : B ∈ separatedSets n := by
    refine ⟨(card_image_iff.mpr hinj).trans hA.1.1,?_⟩
    intro x hx y hy ne
    change (1 : ℝ≥0∞) ≤ edist x y
    rw [edist_dist,← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff dist_nonneg]
    exact (pair x hx y hy ne).1
  have diam : Metric.diam (B : Set ℝ²) ≤ D := by
    apply Metric.diam_le_of_forall_dist_le Metric.diam_nonneg
    intro x hx y hy
    by_cases he : x = y
    · rw [he,dist_self]
      exact Metric.diam_nonneg
    exact (pair x hx y hy he).2
  exact ⟨B,⟨sep,fun _ h => diam.trans (hA.2 h)⟩,f t a,mem_image_of_mem _ ha,
    f t b,mem_image_of_mem _ hb,fun h => hs _ h rfl⟩

lemma transferDistance {A B : Finset ℝ²} (h : Congruent A B)
    {p q : ℝ²} (hp : p ∈ B) (hq : q ∈ B) :
    dist p q ∈ (A ×ˢ A).image (fun xy => dist xy.1 xy.2) := by
  obtain ⟨e,he⟩ := h
  obtain ⟨x,hx,rfl⟩ := show p ∈ e '' (A : Set ℝ²) by rw [he]; exact hp
  obtain ⟨y,hy,rfl⟩ := show q ∈ e '' (A : Set ℝ²) by rw [he]; exact hq
  exact mem_image.mpr ⟨(x,y),mem_product.mpr ⟨hx,hy⟩,(e.dist_eq x y).symm⟩

lemma flipCongr {A B : Finset ℝ²} (h : Congruent A B) : Congruent B A := by
  obtain ⟨e,rfl'⟩ := h
  refine ⟨e.symm,?_⟩
  rw [← rfl', Set.image_image]
  simp

/-- Each new pair distance may avoid the entire spectrum of a finite family. -/
lemma infinitelyMany {n : ℕ} (h : ∀ S : Finset ℝ,
    ∃ B : Finset ℝ², IsMinimiser n B ∧ ∃ p ∈ B, ∃ q ∈ B, dist p q ∉ S) :
    Erdos103.h n = ⊤ := by
  have aux (k : ℕ) : ∃ F : Finset (Finset ℝ²), F.card = k ∧
      (∀ A ∈ F, IsMinimiser n A) ∧ ∀ A ∈ F, ∀ B ∈ F, A ≠ B → ¬ Congruent A B := by
    induction k with
    | zero => exact ⟨∅,by simp⟩
    | succ k ih =>
      obtain ⟨F,hc,hm,hn⟩ := ih
      obtain ⟨B,hB,p,hp,q,hq,fresh⟩ := h
        (F.biUnion fun A => (A ×ˢ A).image (fun xy => dist xy.1 xy.2))
      have newB (A) (ha : A ∈ F) : ¬ Congruent A B := fun he =>
        fresh (mem_biUnion.mpr ⟨A,ha,transferDistance he hp hq⟩)
      have ne : B ∉ F := fun hb =>
        fresh (mem_biUnion.mpr ⟨B,hb,mem_image.mpr ⟨(p,q),mem_product.mpr ⟨hp,hq⟩,rfl⟩⟩)
      refine ⟨insert B F,by rw [card_insert_of_notMem ne,hc],?_,?_⟩
      · intro A ha
        rcases mem_insert.mp ha with rfl|he
        · exact hB
        · exact hm A he
      · intro X hx Y hy hne
        rcases mem_insert.mp hx with rfl|hxF <;> rcases mem_insert.mp hy with rfl|hyF
        · exact (hne rfl).elim
        · exact fun c => newB Y hyF (flipCongr c)
        · exact newB X hxF
        · exact hn _ hxF _ hyF hne
  apply ENat.eq_top_iff_forall_ge.mpr
  intro k
  obtain ⟨F,hF,hgood⟩ := aux k
  rw [← hF]
  exact le_iSup_of_le F (le_iSup_of_le hgood le_rfl)

lemma locked {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A) (hf : Erdos103.h n ≠ ⊤)
    (v : ℝ² → ℝ²)
    (hu : ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y))
    (hd : ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      v x = v y ∨ inner ℝ (x-y) (v x-v y) < 0) :
    ∀ a ∈ A, ∀ b ∈ A, v a = v b :=
  fun _ ha _ hb => by
    by_contra h
    exact hf (infinitelyMany (motion hA v hu hd ha hb h))

/-- The range avoids the compact probability simplex. Strict separation
gives a stress positive on every row at once. -/
lemma positiveStress {I W : Type} [Fintype I] [AddCommGroup W] [Module ℝ W]
    (L : W →ₗ[ℝ] (I → ℝ)) (block : ∀ w, (∀ i, 0 ≤ L w i) → w = 0) :
    ∃ c : I → ℝ, (∀ i, 0 < c i) ∧ ∀ w, ∑ i, c i * L w i = 0 := by
  have disj : Disjoint (L.range : Set (I → ℝ)) (stdSimplex ℝ I) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨w,rfl⟩ ⟨hw,hs⟩
    rw [block w hw] at hs
    simp at hs
  obtain ⟨f,a,b,ha,hab,hb⟩ := geometric_hahn_banach_closed_compact
    L.range.convex L.range.closed_of_finiteDimensional
    (convex_stdSimplex ℝ I) (isCompact_stdSimplex ℝ I) disj
  have hz : 0 < a := by simpa using ha 0 L.range.zero_mem
  have ortho (w : W) : f (L w) = 0 := by
    by_contra hn
    have h := ha _ (show L ((a / f (L w)) • w) ∈ L.range from ⟨_,rfl⟩)
    rw [map_smul,map_smul,smul_eq_mul,div_mul_cancel₀ _ hn] at h
    exact lt_irrefl _ h
  let e : I → I → ℝ := fun i => Pi.single i 1
  refine ⟨fun i => f (e i),?_,?_⟩
  · intro i
    have hm : e i ∈ stdSimplex ℝ I := by
      refine ⟨fun j => ?_,?_⟩
      · simp only [e,Pi.single_apply]
        split <;> norm_num
      · simp [e,Pi.single_apply]
    exact (hz.trans hab).trans (hb _ hm)
  · intro w
    have expand : ∑ i, L w i • e i = L w := by
      ext j
      simp [Finset.sum_apply,Pi.smul_apply,e,Pi.single_apply]
    have eq := congrArg f expand
    rw [map_sum,ortho] at eq
    simpa only [map_smul,smul_eq_mul,mul_comm] using eq

lemma redundant {I W : Type} [AddCommGroup W] [Module ℝ W]
    (L : W →ₗ[ℝ] (I → ℝ)) (block : ∀ w, (∀ i, 0 ≤ L w i) → w = 0)
    (a : I) (w : W) (h : ∀ i, i ≠ a → L w i = 0) : w = 0 := by
  rcases le_total 0 (L w a) with ha|ha
  · apply block
    intro i
    by_cases hi : i = a
    · exact hi.symm ▸ ha
    · exact (h i hi).ge
  · apply neg_eq_zero.mp
    apply block
    intro i
    rw [map_neg,Pi.neg_apply,neg_nonneg]
    by_cases hi : i = a
    · exact hi.symm ▸ ha
    · exact (h i hi).le

lemma rowBound {I W : Type} [Fintype I] [AddCommGroup W] [Module ℝ W]
    (L : W →ₗ[ℝ] (I → ℝ)) (block : ∀ w, (∀ i, 0 ≤ L w i) → w = 0)
    (hn : ∃ w : W, w ≠ 0) : Module.finrank ℝ W < Fintype.card I := by
  obtain ⟨w,hw⟩ := hn
  obtain ⟨a,_⟩ := not_forall.mp (show ¬ ∀ i, 0 ≤ L w i from fun h => hw (block w h))
  let T : W →ₗ[ℝ] ({i : I // i ≠ a} → ℝ) :=
    { toFun := fun v i => L v i.val
      map_add' := by intro x y; ext i; simp
      map_smul' := by intro r x; ext i; simp }
  have inj : Function.Injective T := by
    intro x y h
    apply sub_eq_zero.mp
    apply redundant L block a
    intro i hi
    have e : L x i = L y i := congrFun h ⟨i,hi⟩
    rw [map_sub, Pi.sub_apply,e,sub_self]
  have k := LinearMap.finrank_le_finrank_of_injective inj
  rw [Module.finrank_pi] at k
  have hc : Fintype.card {i : I // i ≠ a} = Fintype.card I - 1 := by
    simp [Fintype.card_subtype_compl]
  have hi : 0 < Fintype.card I := Fintype.card_pos_iff.mpr ⟨a⟩
  omega

/-- Test any space of motions modulo translations. A list of contacts
may use either orientation, and omit rows identically zero on that space.
With finitely many classes it has redundant rank and positive stress. -/
lemma modeTest {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A) (hf : Erdos103.h n ≠ ⊤) :
    ∀ (W : Type) [AddCommGroup W] [Module ℝ W] [Nontrivial W],
    ∀ (v : W →ₗ[ℝ] (ℝ² → ℝ²)) (E : Finset (ℝ² × ℝ²)),
    (∀ w, (∀ x ∈ A, ∀ y ∈ A, v w x = v w y) → w = 0) →
    (∀ w, ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v w x = v w y) →
    (let L := fun w (e : ℝ² × ℝ²) => inner ℝ (e.1-e.2) (v w e.1-v w e.2)
     (∀ w, ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
        (x,y) ∈ E ∨ (y,x) ∈ E ∨ L w (x,y) = 0) →
     Module.finrank ℝ W < E.card ∧
     (∀ a ∈ E, ∀ w, (∀ e ∈ E, e ≠ a → L w e = 0) → w = 0) ∧
     ∃ c : ↥E → ℝ, (∀ e, 0 < c e) ∧ ∀ w, ∑ e : ↥E, c e * L w e.val = 0) := by
  intro W _ _ _ v E nontriv pin L cover
  let T : W →ₗ[ℝ] (↥E → ℝ) :=
    { toFun := fun w e => L w e.val
      map_add' := by
        intro a b
        ext e
        simp only [L,map_add,Pi.add_apply,add_sub_add_comm,inner_add_right]
      map_smul' := by
        intro r a
        ext e
        simp only [L,map_smul,Pi.smul_apply,← smul_sub,real_inner_smul_right,
          RingHom.id_apply, smul_eq_mul] }
  have block (w : W) (h : ∀ i, 0 ≤ T w i) : w = 0 := by
    apply nontriv
    apply locked hA hf (v w) _ (fun x hx y hy he => Or.inl (pin w x hx y hy he))
    intro x hx y hy he
    rcases cover w x hx y hy he with hxy|hyx|hz
    · exact h ⟨(x,y),hxy⟩
    · have hp : 0 ≤ inner ℝ (y-x) (v w y-v w x) := h ⟨(y,x),hyx⟩
      rw [← neg_sub x y, ← neg_sub (v w x) (v w y),inner_neg_left,inner_neg_right,
        neg_neg] at hp
      exact hp
    · exact hz.ge
  refine ⟨?_,?_,positiveStress T block⟩
  · simpa only [Fintype.card_coe] using rowBound T block (exists_ne 0)
  · intro a ha w h
    exact redundant T block ⟨a,ha⟩ w fun e ne => h e.val e.property (fun eq => ne (Subtype.ext eq))

lemma quarterTurn :
    ∃ J : ℝ² → ℝ², Function.Injective J ∧ ∀ x y, inner ℝ (x-y) (J x-J y) = 0 := by
  let J := fun x : ℝ² =>
    (EuclideanSpace.single 0 (-x 1) + EuclideanSpace.single 1 (x 0) : ℝ²)
  have fst (x) : J x 0 = -x 1 := by simp [J]
  have snd (x) : J x 1 = x 0 := by simp [J]
  refine ⟨J,?_,?_⟩
  · intro x y h
    ext i
    fin_cases i
    · exact (snd x).symm.trans ((congrArg (fun z : ℝ² => z 1) h).trans (snd y))
    · exact neg_injective ((fst x).symm.trans
        ((congrArg (fun z : ℝ² => z 0) h).trans (fst y)))
  · intro x y
    rw [EuclideanSpace.inner_eq_star_dotProduct,dotProduct,Fin.sum_univ_two]
    simp only [Pi.star_apply,PiLp.sub_apply,fst,snd,star_trivial]
    ring

/- One fixed block and k moving blocks. Every moving block has two
translations. Members of R also have a rotation. Diametral pairs may
translate together. Count only contacts between different blocks. -/
set_option maxHeartbeats 900000 in
lemma mixedBound {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A) (hf : Erdos103.h n ≠ ⊤) :
    ∀ (k : ℕ), 0 < k → ∀ (c : ℝ² → Option (Fin k)) (R : Finset (Fin k)),
    (∃ b ∈ A, c b = none) → (∀ i, ∃ x ∈ A, c x = some i) →
    (∀ i ∈ R, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c x = some i ∧ c y = some i) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      c x = c y ∧ ∀ i ∈ R, c x ≠ some i) →
    ∀ E : Finset (ℝ² × ℝ²), (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      c x ≠ c y → (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * k + R.card < E.card := by
  intro k hk c R outside each two pin E cover
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨J,hJ,perp⟩ := quarterTurn
  let W := (Fin k → ℝ²) × (↥R → ℝ)
  let spin : W →ₗ[ℝ] (Fin k → ℝ) :=
    { toFun := fun w i => if h : i ∈ R then w.2 ⟨i,h⟩ else 0
      map_add' := by
        intro a b
        funext i
        by_cases h : i ∈ R <;> simp [W,h]
      map_smul' := by
        intro a b
        funext i
        by_cases h : i ∈ R <;> simp [W,h] }
  let v : W →ₗ[ℝ] (ℝ² → ℝ²) :=
    { toFun := fun w x => (c x).elim 0 fun i => w.1 i + spin w i • J x
      map_add' := by
        intro a b
        funext x
        cases h : c x <;> simp [W,h,add_smul]
        abel
      map_smul' := by
        intro a b
        funext x
        cases h : c x <;> simp [W,h,smul_add,mul_smul] }
  have zero (w : W) (x) (h : c x = none) : v w x = 0 := by simp [v,h]
  have act (w : W) (x i) (h : c x = some i) : v w x = w.1 i + spin w i • J x :=
    by simp [v,h]
  obtain ⟨b,hb,hout⟩ := outside
  have strict (w : W) (h : ∀ x ∈ A, ∀ y ∈ A, v w x = v w y) : w = 0 := by
    have hz (i : Fin k) : spin w i = 0 := by
      by_cases hi : i ∈ R
      · obtain ⟨x,hx,y,hy,ne,hc,he⟩ := two i hi
        have eq := h x hx y hy
        rw [act w x i hc,act w y i he,add_right_inj] at eq
        have hh := sub_eq_zero.mpr eq
        rw [← smul_sub,smul_eq_zero] at hh
        exact hh.resolve_right (fun e => ne (hJ (sub_eq_zero.mp e)))
      · simp [spin,hi]
    apply Prod.ext
    · funext i
      obtain ⟨x,hx,hc⟩ := each i
      have hh := h x hx b hb
      rw [act w x i hc,zero w b hout,hz,zero_smul,add_zero] at hh
      exact hh
    · funext i
      simpa [spin] using hz i.val
  have fixed (w : W) (x) (hx : x ∈ A) (y) (hy : y ∈ A)
      (eq : dist x y = Metric.diam (A : Set ℝ²)) : v w x = v w y := by
    obtain ⟨he,hn⟩ := pin x hx y hy eq
    cases h : c x with
    | none => rw [zero w x h,zero w y (he.symm.trans h)]
    | some i =>
      have hi : i ∉ R := fun hi => hn i hi h
      rw [act w x i h,act w y i (he.symm.trans h)]
      simp [spin,hi]
  have result := modeTest hA hf W v E strict fixed
  have hr : Module.finrank ℝ W < E.card := by
    refine (result ?_).1
    intro w x hx y hy he
    by_cases hxy : c x = c y
    · right
      right
      change inner ℝ (x-y) (v w x-v w y) = 0
      cases h : c y with
      | none => rw [zero w y h,zero w x (hxy.trans h),sub_self,inner_zero_right]
      | some i =>
        rw [act w x i (hxy.trans h),act w y i h,add_sub_add_left_eq_sub,
          ← smul_sub,real_inner_smul_right,perp,mul_zero]
    · exact (cover x hx y hy he hxy).elim Or.inl (fun e => Or.inr (Or.inl e))
  simpa [W,Module.finrank_prod,Module.finrank_pi_fintype,
    finrank_euclideanSpace,Nat.mul_comm] using hr

/-- Count undirected contacts once each. The loss of one in the lower
bound allows for translations and the gain from redundant rank. -/
lemma totalBound {n : ℕ} {A : Finset ℝ²} (hA : IsMinimiser n A) (hf : Erdos103.h n ≠ ⊤)
    (hn : 1 < n) :
    ∀ E D : Finset (ℝ² × ℝ²), (∀ x ∈ A, ∀ y ∈ A,
      (dist x y = 1 → (x,y) ∈ E ∨ (y,x) ∈ E) ∧
      (dist x y = Metric.diam (A : Set ℝ²) → (x,y) ∈ D ∨ (y,x) ∈ D)) →
    2*n < E.card + 2*D.card + 2 := by
  intro E D cover
  have card : A.card = n := hA.1.1
  obtain ⟨p,hp,q,hq,ne⟩ := one_lt_card.mp (card.symm ▸ hn : 1 < A.card)
  have pos : 0 < E.card := by
    by_contra! h
    have he := card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
    have hlock := locked hA hf (fun x => -x)
    apply ne
    apply neg_injective
    refine hlock ?_ ?_ p hp q hq
    · intro x hx y hy hu
      have hh := (cover x hx y hy).1 hu
      simp [he] at hh
    · intro x _ y _ _
      by_cases hxy : x = y
      · exact Or.inl (congrArg Neg.neg hxy)
      right
      rw [show -x - -y = -(x-y) by abel,inner_neg_right,neg_lt_zero]
      exact real_inner_self_pos.mpr (sub_ne_zero.mpr hxy)
  let v : (↥A → ℝ²) →ₗ[ℝ] (ℝ² → ℝ²) :=
    { toFun := fun w x => if h : x ∈ A then w ⟨x,h⟩ else 0
      map_add' := by
        intro r s
        funext x
        by_cases hx : x ∈ A <;> simp [hx]
      map_smul' := by
        intro r s
        funext x
        by_cases hx : x ∈ A <;> simp [hx] }
  let T : (↥A → ℝ²) →ₗ[ℝ] (ℝ² × (↥D → ℝ²)) :=
    { toFun := fun w => (v w p,fun d => v w d.val.1-v w d.val.2)
      map_add' := by
        intro x y
        apply Prod.ext
        · simp
        · funext d
          simp [add_sub_add_comm]
      map_smul' := by
        intro r x
        apply Prod.ext
        · simp
        · funext d
          simp [smul_sub] }
  have hr : Module.finrank ℝ (LinearMap.ker T) < E.card := by
    cases subsingleton_or_nontrivial (LinearMap.ker T) with
    | inl h => rwa [Module.finrank_zero_of_subsingleton]
    | inr h =>
      let u := v.comp (LinearMap.ker T).subtype
      have eq (w : LinearMap.ker T) : T w.val = 0 := w.property
      refine (modeTest hA hf _ u E ?_ ?_ ?_).1
      · intro w hw
        apply Subtype.ext
        funext a
        have hz : v w.val p = 0 := congrArg Prod.fst (eq w)
        have h1 : v w.val a.val = v w.val p := hw _ a.property _ hp
        simpa [v] using h1.trans hz
      · intro w x hx y hy hd
        have hh (d : ↥D) : v w.val d.val.1 = v w.val d.val.2 :=
          sub_eq_zero.mp (congrFun (congrArg Prod.snd (eq w)) d)
        rcases (cover x hx y hy).2 hd with he|he
        · exact hh ⟨(x,y),he⟩
        · exact (hh ⟨(y,x),he⟩).symm
      · intro w x hx y hy hu
        exact ((cover x hx y hy).1 hu).elim Or.inl (fun h => Or.inr (Or.inl h))
  have dim := T.finrank_range_add_finrank_ker
  have bd := (LinearMap.range T).finrank_le
  simp [Module.finrank_prod,Module.finrank_pi_fintype,finrank_euclideanSpace,card] at dim bd
  omega

/-- Diameter graph a matching. Each diameter can be one independent translating block. -/
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (¬ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧
      dist x y = Metric.diam (A : Set ℝ²) ∧ dist x z = Metric.diam (A : Set ℝ²)) →
    (∀ v : ℝ² → ℝ²,
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y)) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      v x = v y ∨ inner ℝ (x-y) (v x-v y) < 0) →
    ∀ a ∈ A, ∀ b ∈ A, v a = v b) →
    (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [Nontrivial W],
    ∀ (v : W →ₗ[ℝ] (ℝ² → ℝ²)) (E : Finset (ℝ² × ℝ²)),
    (∀ w, (∀ x ∈ A, ∀ y ∈ A, v w x = v w y) → w = 0) →
    (∀ w, ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v w x = v w y) →
    (let L := fun w (e : ℝ² × ℝ²) => inner ℝ (e.1-e.2) (v w e.1-v w e.2)
     (∀ w, ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
        (x,y) ∈ E ∨ (y,x) ∈ E ∨ L w (x,y) = 0) →
     Module.finrank ℝ W < E.card ∧
     (∀ a ∈ E, ∀ w, (∀ e ∈ E, e ≠ a → L w e = 0) → w = 0) ∧
     ∃ c : ↥E → ℝ, (∀ e, 0 < c e) ∧ ∀ w, ∑ e : ↥E, c e * L w e.val = 0)) →
    (∀ (k : ℕ), 0 < k → ∀ (c : ℝ² → Option (Fin k)) (R : Finset (Fin k)),
    (∃ b ∈ A, c b = none) → (∀ i, ∃ x ∈ A, c x = some i) →
    (∀ i ∈ R, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c x = some i ∧ c y = some i) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      c x = c y ∧ ∀ i ∈ R, c x ≠ some i) →
    ∀ E : Finset (ℝ² × ℝ²), (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      c x ≠ c y → (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * k + R.card < E.card) →
    (∀ E D : Finset (ℝ² × ℝ²), (∀ x ∈ A, ∀ y ∈ A,
      (dist x y = 1 → (x,y) ∈ E ∨ (y,x) ∈ E) ∧
      (dist x y = Metric.diam (A : Set ℝ²) → (x,y) ∈ D ∨ (y,x) ∈ D)) →
    2*n < E.card + 2*D.card + 2) →
    ∃ B : Finset ℝ², IsMinimiser n B ∧ ¬ Congruent A B

/-- At least two diameters through one site. The whole connected fan
must translate together for the contact rank test. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², IsMinimiser n A →
    (∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧
      dist x y = Metric.diam (A : Set ℝ²) ∧ dist x z = Metric.diam (A : Set ℝ²)) →
    (∀ v : ℝ² → ℝ²,
    (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 → 0 ≤ inner ℝ (x-y) (v x-v y)) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      v x = v y ∨ inner ℝ (x-y) (v x-v y) < 0) →
    ∀ a ∈ A, ∀ b ∈ A, v a = v b) →
    (∀ (W : Type) [AddCommGroup W] [Module ℝ W] [Nontrivial W],
    ∀ (v : W →ₗ[ℝ] (ℝ² → ℝ²)) (E : Finset (ℝ² × ℝ²)),
    (∀ w, (∀ x ∈ A, ∀ y ∈ A, v w x = v w y) → w = 0) →
    (∀ w, ∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) → v w x = v w y) →
    (let L := fun w (e : ℝ² × ℝ²) => inner ℝ (e.1-e.2) (v w e.1-v w e.2)
     (∀ w, ∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
        (x,y) ∈ E ∨ (y,x) ∈ E ∨ L w (x,y) = 0) →
     Module.finrank ℝ W < E.card ∧
     (∀ a ∈ E, ∀ w, (∀ e ∈ E, e ≠ a → L w e = 0) → w = 0) ∧
     ∃ c : ↥E → ℝ, (∀ e, 0 < c e) ∧ ∀ w, ∑ e : ↥E, c e * L w e.val = 0)) →
    (∀ (k : ℕ), 0 < k → ∀ (c : ℝ² → Option (Fin k)) (R : Finset (Fin k)),
    (∃ b ∈ A, c b = none) → (∀ i, ∃ x ∈ A, c x = some i) →
    (∀ i ∈ R, ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ c x = some i ∧ c y = some i) →
    (∀ x ∈ A, ∀ y ∈ A, dist x y = Metric.diam (A : Set ℝ²) →
      c x = c y ∧ ∀ i ∈ R, c x ≠ some i) →
    ∀ E : Finset (ℝ² × ℝ²), (∀ x ∈ A, ∀ y ∈ A, dist x y = 1 →
      c x ≠ c y → (x,y) ∈ E ∨ (y,x) ∈ E) → 2 * k + R.card < E.card) →
    (∀ E D : Finset (ℝ² × ℝ²), (∀ x ∈ A, ∀ y ∈ A,
      (dist x y = 1 → (x,y) ∈ E ∨ (y,x) ∈ E) ∧
      (dist x y = Metric.diam (A : Set ℝ²) → (x,y) ∈ D ∨ (y,x) ∈ D)) →
    2*n < E.card + 2*D.card + 2) →
    ∃ B : Finset ℝ², IsMinimiser n B ∧ ¬ Congruent A B

theorem main : H1 → H2 → OMA.R_Erdos103_erdos_103_variants_two_le_R1.H2 := by
  intro matching fan
  filter_upwards [matching,fan,eventually_ge_atTop 2] with n m f hn
  rintro ⟨A,hA⟩ _
  by_cases hf : Erdos103.h n = ⊤
  · by_contra no
    have small : Erdos103.h n ≤ 1 := by
      apply iSup_le
      intro F
      apply iSup_le
      intro good
      have card : F.card ≤ 1 := by
        apply card_le_one.mpr
        intro X hx Y hy
        by_contra hne
        exact no ⟨X,Y,good.1 X hx,good.1 Y hy,good.2 X hx Y hy hne⟩
      exact_mod_cast card
    rw [hf] at small
    simp at small
  have pair : ∃ B : Finset ℝ², IsMinimiser n B ∧ ¬ Congruent A B := by
    by_cases hs : ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, y ≠ z ∧
      dist x y = Metric.diam (A : Set ℝ²) ∧ dist x z = Metric.diam (A : Set ℝ²)
    · exact f A hA hs (locked hA hf) (modeTest hA hf) (mixedBound hA hf) (totalBound hA hf hn)
    · exact m A hA hs (locked hA hf) (modeTest hA hf) (mixedBound hA hf) (totalBound hA hf hn)
  obtain ⟨B,hB,hne⟩ := pair
  exact ⟨A,B,hA,hB,hne⟩

end OMA.R_Erdos103_erdos_103_variants_two_le_R1_H2_R2
