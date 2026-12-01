import OMAStatements.S_mo_254963

-- Problem: Bound on chromatic number for a class of graphs
-- Upstream: formal-conjectures statements/mo-254963.lean:0 (declaration OMA.S_mo_254963.main)
-- A family of layered triangle-free graphs refutes the uniform bound.


namespace OMA.Mo254963

open Function
open scoped Classical

private def NoTriangle {V : Type} (G : SimpleGraph V) : Prop :=
  ∀ ⦃x y z⦄, G.Adj x y → G.Adj y z → G.Adj z x → False

private def Proper {V C : Type} (G : SimpleGraph V) (f : V → C) : Prop :=
  ∀ ⦃v w⦄, G.Adj v w → f v ≠ f w

private def LayerBound {V : Type} {k : ℕ} (G : SimpleGraph V)
    (level : V → Fin k) (d m : ℕ) : Prop :=
  ∀ v j, level v ≤ j →
    {w | G.Adj v w ∧ level w = j}.ncard ≤ if level v = j then d else m

-- Each slot belongs to one new vertex and one color. Its old copy is used
-- by no other slot of this attachment.
private abbrev Attachment (A B I : Type) (m : ℕ) :=
  ((A × Fin m) ↪ I) × ((A × Fin m) → Option B)

private abbrev StepVertices (A B I : Type) (m : ℕ) :=
  (Attachment A B I m × A) ⊕ (I × B)

private def attached {A B I : Type} {m : ℕ} (p : Attachment A B I m) (x : A)
    (y : I × B) : Prop :=
  ∃ c : Fin m, p.1 (x, c) = y.1 ∧ p.2 (x, c) = some y.2

private def stepRel {A B I : Type} {m : ℕ} (H : SimpleGraph A) (G : SimpleGraph B) :
    StepVertices A B I m → StepVertices A B I m → Prop
  | .inl (p, x), .inl (q, y) => p = q ∧ H.Adj x y
  | .inl (p, x), .inr y => attached p x y
  | .inr x, .inl (p, y) => attached p y x
  | .inr (i, x), .inr (j, y) => i = j ∧ G.Adj x y

private def stepGraph {A B I : Type} {m : ℕ} (H : SimpleGraph A) (G : SimpleGraph B) :
    SimpleGraph (StepVertices A B I m) where
  Adj := stepRel H G
  symm := ⟨by
    rintro (⟨p,x⟩ | ⟨i,x⟩) (⟨q,y⟩ | ⟨j,y⟩) h
    · exact ⟨h.1.symm, h.2.symm⟩
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (⟨p,x⟩ | ⟨i,x⟩) h
    · exact H.loopless.irrefl x h.2
    · exact G.loopless.irrefl x h.2⟩

private lemma attached_eq_vertex {A B I : Type} {m : ℕ} {p : Attachment A B I m}
    {x y : A} {u : I × B} (hx : attached p x u) (hy : attached p y u) : x = y := by
  obtain ⟨a, ha, _⟩ := hx
  obtain ⟨b, hb, _⟩ := hy
  exact congrArg Prod.fst (p.1.injective (ha.trans hb.symm))

private lemma attached_eq_neighbor {A B I : Type} {m : ℕ} {p : Attachment A B I m}
    {x : A} {u v : I × B} (hu : attached p x u) (hv : attached p x v)
    (h : u.1 = v.1) : u.2 = v.2 := by
  obtain ⟨a, ha, hu⟩ := hu
  obtain ⟨b, hb, hv⟩ := hv
  have he : a = b := congrArg Prod.snd (p.1.injective (ha.trans (h.trans hb.symm)))
  cases he
  exact Option.some.inj (hu.symm.trans hv)

private lemma step_noTriangle {A B I : Type} {m : ℕ}
    {H : SimpleGraph A} {G : SimpleGraph B} (hH : NoTriangle H) (hG : NoTriangle G) :
    NoTriangle (stepGraph (I := I) (m := m) H G) := by
  have llr (p q : Attachment A B I m) (x y : A) (z : I × B)
      (hxy : p = q ∧ H.Adj x y) (hyz : attached q y z) (hzx : attached p x z) : False := by
    rcases hxy with ⟨rfl, hxy⟩
    exact hxy.ne (attached_eq_vertex hzx hyz)
  have lrr (p : Attachment A B I m) (x : A) (i j : I) (y z : B)
      (hxy : attached p x (i,y)) (hyz : i = j ∧ G.Adj y z) (hzx : attached p x (j,z)) :
      False :=
    hyz.2.ne (attached_eq_neighbor hxy hzx hyz.1)
  rintro (⟨p,x⟩ | ⟨i,x⟩) (⟨q,y⟩ | ⟨j,y⟩) (⟨r,z⟩ | ⟨l,z⟩) hxy hyz hzx
  · exact hH hxy.2 hyz.2 hzx.2
  · exact llr p q x y (l,z) hxy hyz hzx
  · exact llr r p z x (j,y) hzx hxy hyz
  · exact lrr p x j l y z hxy hyz hzx
  · exact llr q r y z (i,x) hyz hzx hxy
  · exact lrr q y l i z x hyz hzx hxy
  · exact lrr r z i j x y hzx hxy hyz
  · exact hG hxy.2 hyz.2 hzx.2

private lemma attached_ncard {A B I : Type} [Finite I] [Finite B] {m : ℕ}
    (p : Attachment A B I m) (x : A) :
    {y | attached p x y}.ncard ≤ m := by
  classical
  let c (y : {y | attached p x y}) : Fin m := y.property.choose
  have hc (y : {y | attached p x y}) :
      p.1 (x, c y) = y.val.1 ∧ p.2 (x, c y) = some y.val.2 := y.property.choose_spec
  have inj : Injective c := by
    intro u v huv
    apply Subtype.ext
    apply Prod.ext
    · exact (hc u).1.symm.trans ((congrArg (fun a => p.1 (x,a)) huv).trans (hc v).1)
    · exact Option.some.inj
        ((hc u).2.symm.trans ((congrArg (fun a => p.2 (x,a)) huv).trans (hc v).2))
  simpa [Set.ncard] using Nat.card_le_card_of_injective c inj

private def stepLevel {A B I : Type} {m k : ℕ} (b : B → Fin k) :
    StepVertices A B I m → Fin (k+1)
  | .inl _ => 0
  | .inr (_,y) => (b y).succ

private lemma step_layerBound {A B I : Type} [Finite A] [Finite B] [Finite I] {m k d : ℕ}
    (H : SimpleGraph A) (G : SimpleGraph B) (b : B → Fin k)
    (hH : ∀ x, (H.neighborSet x).ncard ≤ d) (hG : LayerBound G b d m) :
    LayerBound (stepGraph H G) (stepLevel (I := I) (m := m) b) d m := by
  classical
  intro v j hv
  cases v with
  | inl u =>
    obtain ⟨p,x⟩ := u
    refine Fin.cases ?_ (fun j => ?_) j
    · change _ ≤ if (0 : Fin (k+1)) = 0 then d else m
      rw [if_pos rfl]
      have he :
          {w | (stepGraph H G).Adj (.inl (p,x)) w ∧ stepLevel b w = 0} =
          (fun y => (Sum.inl (p,y) : StepVertices A B I m)) '' H.neighborSet x := by
        ext w
        cases w with
        | inl u =>
          obtain ⟨q,y⟩ := u
          simp [stepGraph, stepRel, stepLevel, eq_comm (a := p), and_comm]
        | inr u => simp [stepLevel]
      rw [he, Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inl.inj h))]
      exact hH x
    · change _ ≤ if (0 : Fin (k+1)) = j.succ then d else m
      rw [if_neg (Fin.succ_ne_zero j).symm]
      have he :
          {w | (stepGraph H G).Adj (.inl (p,x)) w ∧ stepLevel b w = j.succ} ⊆
          Sum.inr '' {y | attached p x y} := by
        rintro (⟨q,y⟩ | ⟨i,y⟩) h
        · exact ((Fin.succ_ne_zero j).symm h.2).elim
        · exact ⟨(i,y), h.1, rfl⟩
      exact (Set.ncard_le_ncard he).trans
        ((Set.ncard_image_le (f := Sum.inr)).trans (attached_ncard p x))
  | inr u =>
    obtain ⟨i,x⟩ := u
    revert hv
    refine Fin.cases ?_ (fun j => ?_) j
    · intro hv
      simp [stepLevel] at hv
    · intro hv
      have hb : b x ≤ j := Fin.succ_le_succ_iff.mp hv
      have he :
          {w | (stepGraph H G).Adj (.inr (i,x)) w ∧ stepLevel b w = j.succ} =
          (fun y => (Sum.inr (i,y) : StepVertices A B I m)) ''
            {y | G.Adj x y ∧ b y = j} := by
        ext w
        cases w with
        | inl u => simp [stepLevel, (Fin.succ_ne_zero j).symm]
        | inr u =>
          obtain ⟨l,y⟩ := u
          simp [stepGraph, stepRel, stepLevel, eq_comm (a := i), and_assoc, and_left_comm, and_comm]
      rw [he, Set.ncard_image_of_injective _ (fun _ _ h => congrArg Prod.snd (Sum.inr.inj h))]
      change _ ≤ if (b x).succ = j.succ then d else m
      simpa only [Fin.succ_inj] using hG x j hb

-- The pigeonholes are the full colorings of an old copy.
private lemma repeated {S P : Type} [Fintype S] [Fintype P]
    (f : Fin (Fintype.card P * Fintype.card S + 1) → P) :
    ∃ (g : P) (i : Fin (Fintype.card P * Fintype.card S + 1))
      (e : S ↪ Fin (Fintype.card P * Fintype.card S + 1)),
      f i = g ∧ ∀ s, f (e s) = g := by
  classical
  have hcard : Fintype.card P * Fintype.card S <
      Fintype.card (Fin (Fintype.card P * Fintype.card S + 1)) := by simp
  obtain ⟨g, hg⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f hcard
  let T := Finset.univ.filter (fun i => f i = g)
  have hT : 0 < T.card := Nat.zero_lt_of_lt hg
  obtain ⟨i, hi⟩ := Finset.card_pos.mp hT
  have he : Fintype.card S ≤ Fintype.card T := by
    rw [Fintype.card_coe]
    exact hg.le
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  exact ⟨g, i, e.trans (Embedding.subtype (· ∈ T)),
    (Finset.mem_filter.mp hi).2, fun s => (Finset.mem_filter.mp (e s).property).2⟩

private lemma step_uses_colors {A B : Type} [Fintype A] [Fintype B] {m h r : ℕ}
    (H : SimpleGraph A) (G : SimpleGraph B)
    (hH : ∀ f : A → Fin m, Proper H f → r ≤ (Set.range f).ncard)
    (hG : ∀ f : B → Fin m, Proper G f → h ≤ (Set.range f).ncard)
    {f : StepVertices A B (Fin (Fintype.card (B → Fin m) * Fintype.card (A × Fin m) + 1)) m →
      Fin m} (hf : Proper (stepGraph H G) f) :
    h + r ≤ (Set.range f).ncard := by
  classical
  obtain ⟨g, i, e, hi, he⟩ := repeated (S := A × Fin m) (fun i y => f (.inr (i,y)))
  have hproper : Proper G g := by
    intro y z hyz
    rw [← hi]
    exact hf (v := .inr (i,y)) (w := .inr (i,z)) ⟨rfl, hyz⟩
  -- One witness for each color of the common coloring gives a new copy
  -- whose entire color range must be disjoint from that common range.
  let w (c : Fin m) : Option B :=
    if hc : c ∈ Set.range g then some hc.choose else none
  have hw (c : Fin m) (hc : c ∈ Set.range g) :
      ∃ y, w c = some y ∧ g y = c := by
    exact ⟨hc.choose, dif_pos hc, hc.choose_spec⟩
  let p := (e, fun xc : A × Fin m => w xc.2)
  let u (x : A) := f (.inl (p,x))
  have hu : Proper H u := by
    intro x y hxy
    exact hf (v := .inl (p,x)) (w := .inl (p,y)) ⟨rfl, hxy⟩
  have hdis : Disjoint (Set.range g) (Set.range u) := by
    apply Set.disjoint_left.mpr
    rintro c hcg ⟨x, hxc⟩
    obtain ⟨y, hwc, hyc⟩ := hw c hcg
    have hedge : (stepGraph H G).Adj (.inl (p,x)) (.inr (e (x,c),y)) :=
      ⟨c, rfl, hwc⟩
    have hc' : f (.inr (e (x,c),y)) = c := (congrFun (he (x,c)) y).trans hyc
    exact hf hedge (hxc.trans hc'.symm)
  have hsub : Set.range g ∪ Set.range u ⊆ Set.range f := by
    rintro c (⟨y, rfl⟩ | ⟨x, rfl⟩)
    · exact ⟨.inr (i,y), congrFun hi y⟩
    · exact ⟨.inl (p,x), rfl⟩
  calc
    h + r ≤ (Set.range g).ncard + (Set.range u).ncard :=
      Nat.add_le_add (hG _ hproper) (hH _ hu)
    _ = (Set.range g ∪ Set.range u).ncard := (Set.ncard_union_eq hdis).symm
    _ ≤ (Set.range f).ncard := Set.ncard_le_ncard hsub

private lemma amplify {A : Type} [Fintype A] (H : SimpleGraph A) {d m r : ℕ}
    (hH : NoTriangle H) (hdeg : ∀ x, (H.neighborSet x).ncard ≤ d)
    (hcolor : ∀ f : A → Fin m, Proper H f → r ≤ (Set.range f).ncard) :
    ∀ k : ℕ, ∃ (B : Type) (_ : Fintype B) (G : SimpleGraph B) (b : B → Fin k),
      NoTriangle G ∧ LayerBound G b d m ∧
        ∀ f : B → Fin m, Proper G f → k * r ≤ (Set.range f).ncard := by
  classical
  intro k
  induction k with
  | zero =>
    refine ⟨Empty, inferInstance, ⊥, Empty.elim, ?_, ?_, ?_⟩
    · intro x
      exact x.elim
    · intro x
      exact x.elim
    · simp
  | succ k ih =>
    obtain ⟨B, _, G, b, hG, hb, hc⟩ := ih
    let I := Fin (Fintype.card (B → Fin m) * Fintype.card (A × Fin m) + 1)
    refine ⟨StepVertices A B I m, inferInstance, stepGraph H G, stepLevel b,
      step_noTriangle hH hG, step_layerBound H G b hdeg hb, ?_⟩
    intro f hf
    rw [Nat.succ_mul]
    exact step_uses_colors H G hcolor hc hf

end OMA.Mo254963

namespace OMA.Mo254963.Seed

open Function Finset
open scoped BigOperators Classical Sym2

private noncomputable def average {Ω : Type} [Fintype Ω] (f : Ω → ℝ) : ℝ :=
  (∑ a, f a) / Fintype.card Ω

private noncomputable def indicator (P : Prop) : ℝ := if P then 1 else 0

private noncomputable def probability {Ω : Type} [Fintype Ω] (P : Ω → Prop) : ℝ :=
  average (fun a => indicator (P a))

private lemma average_mono {Ω : Type} [Fintype Ω] {f g : Ω → ℝ}
    (h : ∀ a, f a ≤ g a) : average f ≤ average g := by
  exact div_le_div_of_nonneg_right (sum_le_sum fun a _ => h a) (by positivity)

private lemma average_const {Ω : Type} [Fintype Ω] [Nonempty Ω] (x : ℝ) :
    average (fun _ : Ω => x) = x := by
  have h : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [average, h]

private lemma average_sum {Ω ι : Type} [Fintype Ω] [Fintype ι] (f : Ω → ι → ℝ) :
    average (fun a => ∑ i, f a i) = ∑ i, average (fun a => f a i) := by
  unfold average
  rw [← Finset.sum_div, Finset.sum_comm]

private lemma average_add {Ω : Type} [Fintype Ω] (f g : Ω → ℝ) :
    average (fun a => f a + g a) = average f + average g := by
  unfold average
  rw [Finset.sum_add_distrib, add_div]

private lemma average_mul {Ω : Type} [Fintype Ω] (c : ℝ) (f : Ω → ℝ) :
    average (fun a => c * f a) = c * average f := by
  simp [average, ← Finset.mul_sum, mul_div_assoc]

private lemma indicator_nonneg (P : Prop) : 0 ≤ indicator P := by
  by_cases h : P <;> simp [indicator, h]

private lemma indicator_mono {P Q : Prop} (h : P → Q) : indicator P ≤ indicator Q := by
  by_cases hp : P
  · simp [indicator, hp, h hp]
  · simpa [indicator, hp] using indicator_nonneg Q

private lemma probability_mono {Ω : Type} [Fintype Ω] {P Q : Ω → Prop}
    (h : ∀ a, P a → Q a) : probability P ≤ probability Q :=
  average_mono fun a => indicator_mono (h a)

private lemma probability_exists {Ω ι : Type} [Fintype Ω] [Fintype ι]
    (P : ι → Ω → Prop) : probability (fun a => ∃ i, P i a) ≤ ∑ i, probability (P i) := by
  classical
  change average _ ≤ ∑ i, average _
  rw [← average_sum]
  apply average_mono
  intro a
  by_cases he : ∃ i, P i a
  · obtain ⟨i, hi⟩ := he
    calc
      _ = indicator (P i a) := by simp [indicator, hi, show ∃ j, P j a from ⟨i,hi⟩]
      _ ≤ _ := Finset.single_le_sum (fun j _ => indicator_nonneg (P j a)) (mem_univ i)
  · simp only [indicator, he, if_false]
    exact sum_nonneg (fun j _ => indicator_nonneg (P j a))

private lemma sum_indicator {Ω : Type} [Fintype Ω] (P : Ω → Prop) :
    (∑ a, indicator (P a)) = (univ.filter P).card := by
  classical
  simp only [indicator, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]

private lemma average_count {Ω ι : Type} [Fintype Ω] [Fintype ι] (P : ι → Ω → Prop) :
    average (fun a => ((univ.filter fun i => P i a).card : ℝ)) =
      ∑ i, probability (P i) := by
  simp_rw [← sum_indicator, average_sum, probability]

private lemma probability_mem {Ω : Type} [Fintype Ω] (S : Finset Ω) :
    probability (fun a => a ∈ S) = (S.card : ℝ) / Fintype.card Ω := by
  unfold probability average
  congr 1
  rw [sum_indicator]
  simp

private lemma probability_rect {ι X : Type} [Fintype ι] [Fintype X] [DecidableEq ι]
    (T : ι → Finset X) :
    probability (fun f : ι → X => ∀ i, f i ∈ T i) =
      ∏ i, ((T i).card : ℝ) / Fintype.card X := by
  classical
  have he : (fun f : ι → X => ∀ i, f i ∈ T i) =
      fun f => f ∈ Fintype.piFinset T := by
    funext f
    apply propext
    simp
  rw [he, probability_mem, Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod,
    Nat.cast_pow, Finset.prod_div_distrib]
  simp

private lemma probability_rect_on {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (S : Finset ι) (T : ι → Finset X) :
    probability (fun f : ι → X => ∀ i ∈ S, f i ∈ T i) =
      ∏ i ∈ S, ((T i).card : ℝ) / Fintype.card X := by
  classical
  let U (i : ι) := if i ∈ S then T i else univ
  have he : (fun f : ι → X => ∀ i ∈ S, f i ∈ T i) =
      fun f => ∀ i, f i ∈ U i := by
    funext f
    apply propext
    constructor
    · intro h i
      by_cases hi : i ∈ S <;> simp [U, hi, h]
    · intro h i hi
      simpa [U, hi] using h i
  rw [he, probability_rect]
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [← Finset.prod_subset (Finset.subset_univ S)
    (fun i _ hi => by simp [U, hi, hX])]
  exact prod_congr rfl (fun i hi => by simp [U, hi])

private lemma probability_single {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    (i : ι) (T : Finset X) :
    probability (fun f : ι → X => f i ∈ T) = (T.card : ℝ) / Fintype.card X := by
  classical
  simpa using probability_rect_on ({i} : Finset ι) (fun _ => T)

private lemma probability_three {ι X : Type} [Fintype ι] [DecidableEq ι] [Fintype X] [Nonempty X]
    {i j k : ι} (hij : i ≠ j) (hjk : j ≠ k) (hki : k ≠ i) (A B C : Finset X) :
    probability (fun f : ι → X => f i ∈ A ∧ f j ∈ B ∧ f k ∈ C) =
      ((A.card : ℝ) / Fintype.card X) * ((B.card : ℝ) / Fintype.card X) *
        ((C.card : ℝ) / Fintype.card X) := by
  classical
  let T (l : ι) := if l = i then A else if l = j then B else C
  have he : (fun f : ι → X => f i ∈ A ∧ f j ∈ B ∧ f k ∈ C) =
      fun f => ∀ l ∈ ({i,j,k} : Finset ι), f l ∈ T l := by
    funext f
    apply propext
    simp [T, hij.symm, hjk.symm, hki, forall_eq_or_imp]
  rw [he, probability_rect_on]
  simp [T, hij, hjk, hki, hij.symm, hjk.symm, hki.symm, mul_assoc]
  have hX : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

-- A sample is a list of ordered pairs. Repetitions count as one edge and
-- loops are discarded by the simple graph constructor.
private def sampleGraph {ι V : Type} (f : ι → V × V) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (Set.range fun i => s((f i).1,(f i).2))

private noncomputable def edgeChoices {V : Type} (x y : V) : Finset (V × V) := {(x,y), (y,x)}

private lemma sample_adj {ι V : Type} {f : ι → V × V} {x y : V} :
    (sampleGraph f).Adj x y ↔ x ≠ y ∧ ∃ i, f i ∈ edgeChoices x y := by
  rw [sampleGraph, SimpleGraph.fromEdgeSet_adj, and_comm]
  simp only [Set.mem_range, Sym2.eq_iff, edgeChoices, mem_insert, mem_singleton,
    Prod.ext_iff]

private lemma card_edgeChoices_le {V : Type} (x y : V) :
    (edgeChoices x y).card ≤ 2 := by
  exact (card_insert_le _ _).trans (by simp)

private lemma sample_edges_le {ι V : Type} [Fintype ι] [Fintype V] (f : ι → V × V) :
    (sampleGraph f).edgeFinset.card ≤ Fintype.card ι := by
  classical
  rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset, sampleGraph, SimpleGraph.edgeSet_fromEdgeSet]
  exact (Set.ncard_le_ncard Set.sdiff_subset).trans (by
    rw [← Set.image_univ]
    exact (Set.ncard_image_le).trans_eq (by simp [Nat.card_eq_fintype_card]))

private lemma distinct_edge_indices {ι V : Type} {f : ι → V × V} {i j : ι} {x y z : V}
    (hi : f i ∈ edgeChoices x y) (hj : f j ∈ edgeChoices y z)
    (hxy : x ≠ y) (hyz : y ≠ z) (hzx : z ≠ x) : i ≠ j := by
  intro he
  subst j
  simp only [edgeChoices, mem_insert, mem_singleton] at hi hj
  rcases hi with hi|hi <;> rcases hj with hj|hj <;>
    have he := hi.symm.trans hj <;> simp only [Prod.mk.injEq] at he <;> grind

private def loopAt {ι V : Type} (f : ι → V × V) (v : V) : Prop :=
  ∃ i, f i = (v,v)

private def triangleAt {V : Type} (G : SimpleGraph V) (v : V) : Prop :=
  ∃ y z, G.Adj v y ∧ G.Adj y z ∧ G.Adj z v

private lemma probability_loop {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (v : V) :
    probability (fun f : ι → V × V => loopAt f v) ≤
      (Fintype.card ι : ℝ) / (Fintype.card V : ℝ)^2 := by
  classical
  refine (probability_exists (fun (i : ι) (f : ι → V × V) => f i = (v,v))).trans_eq ?_
  have he (i : ι) : probability (fun f : ι → V × V => f i = (v,v)) =
      1 / (Fintype.card V : ℝ)^2 := by
    simpa [Fintype.card_prod, pow_two] using probability_single i ({(v,v)} : Finset (V × V))
  simp [he, div_eq_mul_inv]

private lemma probability_triangle {ι V : Type} [Fintype ι] [DecidableEq ι] [Fintype V] [Nonempty V] (x : V) :
    probability (fun f : ι → V × V => triangleAt (sampleGraph f) x) ≤
      (Fintype.card V : ℝ)^2 * (Fintype.card ι : ℝ)^3 * (2 / (Fintype.card V : ℝ)^2)^3 := by
  classical
  let E (w : (V × V) × (ι × ι × ι)) (f : ι → V × V) : Prop :=
    w.2.1 ≠ w.2.2.1 ∧ w.2.2.1 ≠ w.2.2.2 ∧ w.2.2.2 ≠ w.2.1 ∧
      f w.2.1 ∈ edgeChoices x w.1.1 ∧ f w.2.2.1 ∈ edgeChoices w.1.1 w.1.2 ∧
        f w.2.2.2 ∈ edgeChoices w.1.2 x
  have hcover : ∀ f, triangleAt (sampleGraph f) x → ∃ w, E w f := by
    rintro f ⟨y,z,hxy,hyz,hzx⟩
    obtain ⟨hxy, i, hi⟩ := sample_adj.mp hxy
    obtain ⟨hyz, j, hj⟩ := sample_adj.mp hyz
    obtain ⟨hzx, k, hk⟩ := sample_adj.mp hzx
    exact ⟨((y,z),(i,j,k)), distinct_edge_indices hi hj hxy hyz hzx,
      distinct_edge_indices hj hk hyz hzx hxy, distinct_edge_indices hk hi hzx hxy hyz,
      hi, hj, hk⟩
  have hbound (w) : probability (E w) ≤ (2 / (Fintype.card V : ℝ)^2)^3 := by
    rcases w with ⟨⟨y,z⟩,i,j,k⟩
    by_cases h : i ≠ j ∧ j ≠ k ∧ k ≠ i
    · have hd (a b : V) : ((edgeChoices a b).card : ℝ) / Fintype.card (V × V) ≤
          2 / (Fintype.card V : ℝ)^2 := by
        simp only [Fintype.card_prod, Nat.cast_mul, pow_two]
        gcongr
        exact_mod_cast card_edgeChoices_le a b
      have hmono : probability (E ((y,z),(i,j,k))) ≤
          probability (fun f : ι → V × V => f i ∈ edgeChoices x y ∧
            f j ∈ edgeChoices y z ∧ f k ∈ edgeChoices z x) :=
        probability_mono (fun _ hf => hf.2.2.2)
      refine hmono.trans ?_
      rw [probability_three h.1 h.2.1 h.2.2]
      calc
        _ ≤ (2 / (Fintype.card V : ℝ)^2) * (2 / (Fintype.card V : ℝ)^2) *
            (2 / (Fintype.card V : ℝ)^2) :=
          mul_le_mul (mul_le_mul (hd x y) (hd y z) (by positivity) (by positivity))
            (hd z x) (by positivity) (by positivity)
        _ = _ := by ring
    · have hE : E ((y,z),(i,j,k)) = fun _ => False := by
        funext f
        apply propext
        exact ⟨fun hf => h ⟨hf.1, hf.2.1, hf.2.2.1⟩, False.elim⟩
      rw [hE]
      simp [probability, average, indicator]
      positivity
  calc
    _ ≤ probability (fun f => ∃ w, E w f) := probability_mono hcover
    _ ≤ ∑ w, probability (E w) := probability_exists E
    _ ≤ ∑ _w : (V × V) × (ι × ι × ι), (2 / (Fintype.card V : ℝ)^2)^3 :=
      sum_le_sum (fun w _ => hbound w)
    _ = _ := by simp [Fintype.card_prod, pow_succ]; ring

private lemma sample_high_degree {N D : ℕ} (hD : 0 < D)
    (f : Fin (N*D) → Fin N × Fin N) :
    ((univ.filter fun v => 16*D < (sampleGraph f).degree v).card : ℝ) ≤ (N : ℝ) / 8 := by
  classical
  let G := sampleGraph f
  let S := univ.filter fun v => 16*D < G.degree v
  have hsum : S.card * (16*D) ≤ 2*(N*D) := calc
    _ = ∑ _v ∈ S, 16*D := by simp
    _ ≤ ∑ v ∈ S, G.degree v := sum_le_sum fun v hv => (mem_filter.mp hv).2.le
    _ ≤ ∑ v, G.degree v := sum_le_sum_of_subset S.subset_univ
    _ = 2 * G.edgeFinset.card := G.sum_degrees_eq_twice_card_edges
    _ ≤ _ := Nat.mul_le_mul_left _ (by simpa [G] using sample_edges_le f)
  have hreal : (S.card : ℝ) * (16*(D:ℝ)) ≤ 2*((N:ℝ)*(D:ℝ)) := by exact_mod_cast hsum
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  have hc : (S.card : ℝ) * 16 ≤ 2*(N:ℝ) := by
    apply (mul_le_mul_iff_right₀ hd).mp
    linarith only [hreal]
  change (S.card : ℝ) ≤ (N : ℝ) / 8
  linarith only [hc]

private def noHit {N J : ℕ} (S : Finset (Fin N)) (f : Fin J → Fin N × Fin N) : Prop :=
  ∀ i, f i ∉ S ×ˢ S

private abbrev SubsetsOfSize (N a : ℕ) :=
  ↥((univ : Finset (Fin N)).powersetCard a)

private def largeIndependent {N J : ℕ} (a : ℕ) (f : Fin J → Fin N × Fin N) : Prop :=
  ∃ S : SubsetsOfSize N a, noHit S.val f

private lemma probability_noHit {N J : ℕ} (hN : 0 < N) (S : Finset (Fin N)) :
    probability (fun f : Fin J → Fin N × Fin N => noHit S f) ≤
      Real.exp (-(J : ℝ) * ((S.card : ℝ)^2 / (N : ℝ)^2)) := by
  classical
  let T := (S ×ˢ S)ᶜ
  have he : (fun f : Fin J → Fin N × Fin N => noHit S f) =
      fun f => ∀ i, f i ∈ T := by
    funext f
    apply propext
    simp [T, noHit]
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hle : (S ×ˢ S).card ≤ Fintype.card (Fin N × Fin N) :=
    card_le_univ _
  have hT : ((T.card : ℝ) / Fintype.card (Fin N × Fin N)) =
      1 - (S.card : ℝ)^2 / (N : ℝ)^2 := by
    rw [Finset.card_compl, Nat.cast_sub hle, sub_div]
    simp [Fintype.card_prod, Nat.cast_mul, pow_two, hN'.ne']
  rw [he, probability_rect]
  simp only [prod_const, card_univ, Fintype.card_fin]
  rw [neg_mul, ← mul_neg, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (by positivity)
  rw [hT]
  linarith only [Real.add_one_le_exp (-((S.card : ℝ)^2 / (N : ℝ)^2))]

private lemma probability_large {N J a : ℕ} (hN : 0 < N) :
    probability (fun f : Fin J → Fin N × Fin N => largeIndependent a f) ≤
      Real.exp ((a : ℝ) * Real.log N - (J : ℝ) * ((a : ℝ)^2 / (N : ℝ)^2)) := by
  classical
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hcount : Fintype.card (SubsetsOfSize N a) ≤ N^a := by
    simpa [SubsetsOfSize, Fintype.card_coe] using Nat.choose_le_pow N a
  have hexp : 0 ≤ Real.exp (-(J : ℝ) * ((a : ℝ)^2 / (N : ℝ)^2)) := by positivity
  calc
    _ ≤ ∑ S : SubsetsOfSize N a, probability (fun f : Fin J → Fin N × Fin N =>
      noHit S.val f) := probability_exists _
    _ ≤ ∑ _ : SubsetsOfSize N a, Real.exp (-(J : ℝ) * ((a : ℝ)^2 / (N : ℝ)^2)) := by
      apply sum_le_sum
      intro S _
      have hs : S.val.card = a := (mem_powersetCard.mp S.property).2
      simpa only [hs] using probability_noHit (J := J) hN S.val
    _ ≤ (N : ℝ)^a * Real.exp (-(J : ℝ) * ((a : ℝ)^2 / (N : ℝ)^2)) := by
      simp only [sum_const, card_univ, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) hexp
    _ = _ := by
      nth_rw 1 [← Real.exp_log hN']
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1
      ring

private lemma average_loops {N D : ℕ} (hN : 0 < N) :
    average (fun f : Fin (N*D) → Fin N × Fin N =>
        ((univ.filter fun v => loopAt f v).card : ℝ)) ≤ D := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [average_count]
  calc
    _ ≤ ∑ _v : Fin N, ((N*D : ℕ) : ℝ) / (N : ℝ)^2 := by
      apply sum_le_sum
      intro v _
      simpa only [Fintype.card_fin] using probability_loop (ι := Fin (N*D)) v
    _ = D := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp [hN'.ne']

private lemma average_triangles {N D : ℕ} (hN : 0 < N) :
    average (fun f : Fin (N*D) → Fin N × Fin N =>
        ((univ.filter fun v => triangleAt (sampleGraph f) v).card : ℝ)) ≤ 8 * (D : ℝ)^3 := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [average_count]
  calc
    _ ≤ ∑ _v : Fin N, (N : ℝ)^2 * ((N*D : ℕ) : ℝ)^3 * (2 / (N : ℝ)^2)^3 := by
      apply sum_le_sum
      intro v _
      simpa only [Fintype.card_fin] using probability_triangle (ι := Fin (N*D)) v
    _ = _ := by
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp <;> ring

private lemma ncard_range_eq_card_image {V C : Type} [Fintype V] [DecidableEq C] (f : V → C) :
    (Set.range f).ncard = (univ.image f).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext c
  simp

private lemma exists_seed_aux {N D a : ℕ} (hN : 0 < N) (hD : 0 < D)
    (hbad : (D : ℝ) + 8 * (D : ℝ)^3 ≤ (N : ℝ) / 8)
    (hchance : (a : ℝ) * Real.log N + 7 ≤ (D : ℝ)*(a : ℝ)^2 / (N : ℝ)) :
    ∃ (V : Type) (_ : Fintype V) (H : SimpleGraph V),
      (∀ ⦃x y z⦄, H.Adj x y → H.Adj y z → H.Adj z x → False) ∧
      (∀ v, (H.neighborSet v).ncard ≤ 16*D) ∧
      ∀ (m : ℕ) (c : V → Fin m),
        (∀ ⦃v w⦄, H.Adj v w → c v ≠ c w) → N ≤ 2*a*(Set.range c).ncard := by
  classical
  letI : NeZero N := ⟨Nat.ne_of_gt hN⟩
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  let Ω := Fin (N*D) → Fin N × Fin N
  let high (f : Ω) := univ.filter fun v => 16*D < (sampleGraph f).degree v
  let loops (f : Ω) := univ.filter fun v => loopAt f v
  let tris (f : Ω) := univ.filter fun v => triangleAt (sampleGraph f) v
  -- The first three terms bound the number of deleted vertices. The last
  -- term rules out any large set containing no sampled pair.
  let score (f : Ω) : ℝ :=
    (high f).card + (loops f).card + (tris f).card + (N : ℝ) * indicator (largeIndependent a f)
  have hP : probability (fun f : Ω => largeIndependent a f) ≤ 1 / 8 := by
    refine (probability_large (J := N*D) (a := a) hN).trans ?_
    have heq : ((N*D : ℕ) : ℝ) * ((a : ℝ)^2 / (N : ℝ)^2) =
        (D : ℝ)*(a : ℝ)^2 / (N : ℝ) := by
      push_cast
      field_simp <;> ring
    rw [heq]
    refine (Real.exp_le_exp.mpr (show (a : ℝ) * Real.log N -
      (D : ℝ)*(a : ℝ)^2 / (N : ℝ) ≤ -7 by linarith only [hchance])).trans ?_
    rw [Real.exp_neg]
    exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
      (by linarith only [Real.add_one_le_exp (7 : ℝ)])
  have hscore : average score < (N : ℝ) / 2 := by
    have hh : average (fun f => ((high f).card : ℝ)) ≤ (N : ℝ) / 8 := by
      refine (average_mono (fun f => sample_high_degree hD f)).trans_eq (average_const _)
    dsimp only [score]
    rw [average_add, average_add, average_add, average_mul]
    change average (fun f => ((high f).card : ℝ)) + average (fun f => ((loops f).card : ℝ)) +
      average (fun f => ((tris f).card : ℝ)) +
      (N : ℝ) * probability (fun f : Ω => largeIndependent a f) < _
    linarith only [hh, average_loops (D := D) hN, average_triangles (D := D) hN, hbad,
      mul_le_mul_of_nonneg_left hP hN'.le, hN']
  have hchoose : ∃ f : Ω, score f < (N : ℝ) / 2 := by
    by_contra! h
    have hb := average_mono h
    rw [average_const] at hb
    exact (not_le_of_gt hscore) hb
  obtain ⟨f, hf⟩ := hchoose
  have hno : ¬largeIndependent a f := by
    intro h
    have he : (N : ℝ) ≤ score f := by
      dsimp only [score]
      rw [show indicator (largeIndependent a f) = 1 by simp [indicator, h], mul_one]
      exact le_add_of_nonneg_left (by positivity)
    linarith only [he, hf, hN']
  have hf' : ((high f).card + (loops f).card + (tris f).card : ℝ) < (N : ℝ) / 2 := by
    simpa only [score, indicator, if_neg hno, mul_zero, add_zero] using hf
  let bad := (high f ∪ loops f) ∪ tris f
  let S := badᶜ
  let H := (sampleGraph f).induce (S : Set (Fin N))
  have hbadcard : bad.card ≤ (high f).card + (loops f).card + (tris f).card :=
    (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
  have hsize : N ≤ 2*S.card := by
    have hc : ((bad.card : ℝ) + (S.card : ℝ)) = N := by
      exact_mod_cast (show bad.card + S.card = N by
        simp [S, Finset.card_compl, Nat.add_sub_of_le (show bad.card ≤ N by simpa using card_le_univ bad)])
    have hb : (bad.card : ℝ) ≤ (high f).card + (loops f).card + (tris f).card := by
      exact_mod_cast hbadcard
    exact_mod_cast (show (N : ℝ) ≤ 2*(S.card : ℝ) by linarith only [hc, hb, hf'])
  have hclean (v : ↥S) : (sampleGraph f).degree v.val ≤ 16*D ∧
      ¬loopAt f v.val ∧ ¬triangleAt (sampleGraph f) v.val := by
    have hv := v.property
    simpa [S, bad, high, loops, tris, not_or, not_lt, and_assoc] using hv
  refine ⟨↥S, inferInstance, H, ?_, ?_, ?_⟩
  · intro x y z hxy hyz hzx
    exact (hclean x).2.2 ⟨y.val,z.val,hxy,hyz,hzx⟩
  · intro v
    refine le_trans ?_ (hclean v).1
    rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
      SimpleGraph.coe_neighborFinset]
    exact Set.ncard_le_ncard_of_injOn Subtype.val (fun _ h => h) Subtype.val_injective.injOn
  · intro m c hc
    let colors := univ.image c
    have hcount : S.card ≤ colors.card * a := by
      by_contra! hh
      have hfiber := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
        (f := c) (s := univ) (t := colors) (fun v hv => mem_image.mpr ⟨v,hv,rfl⟩)
        (by simpa only [card_univ, Fintype.card_coe] using hh)
      obtain ⟨color, _, hcolor⟩ := hfiber
      let U := (univ.filter fun x => c x = color)
      obtain ⟨W, hWU, hW⟩ := exists_subset_card_eq (Nat.le_of_lt hcolor)
      let Z := W.image (Subtype.val : ↥S → Fin N)
      have hzcard : Z.card = a := (card_image_of_injective _ Subtype.val_injective).trans hW
      have hz : Z ∈ (univ : Finset (Fin N)).powersetCard a :=
        mem_powersetCard.mpr ⟨subset_univ _, hzcard⟩
      apply hno
      refine ⟨⟨Z,hz⟩, ?_⟩
      intro i hi
      obtain ⟨hi₁, hi₂⟩ := mem_product.mp hi
      obtain ⟨x, hx, hx'⟩ := mem_image.mp hi₁
      obtain ⟨y, hy, hy'⟩ := mem_image.mp hi₂
      have he : f i = (x.val,y.val) := Prod.ext hx'.symm hy'.symm
      have hxy : x.val ≠ y.val := by
        intro h
        rw [← h] at he
        exact (hclean x).2.1 ⟨i,he⟩
      have hadj : H.Adj x y := sample_adj.mpr ⟨hxy, i, by simp [edgeChoices, he]⟩
      exact hc hadj ((mem_filter.mp (hWU hx)).2.trans (mem_filter.mp (hWU hy)).2.symm)
    rw [ncard_range_eq_card_image]
    exact hsize.trans (by
      simpa [colors, mul_assoc, mul_comm a] using Nat.mul_le_mul_left 2 hcount)

end OMA.Mo254963.Seed
namespace OMA.Mo254963

open Function
open scoped Classical

private def sampleScale (t : ℕ) : ℕ := 128 * (t+1) * 2^t

private lemma sampleScale_pos (t : ℕ) : 0 < sampleScale t := by
  unfold sampleScale
  positivity

private lemma log_two_lower : (1 : ℝ) / 2 ≤ Real.log 2 := by
  linarith only [Real.log_two_gt_d9]

private lemma log_two_upper : Real.log 2 ≤ 1 := by
  linarith only [Real.log_two_lt_d9]

private lemma seed (t : ℕ) :
    ∃ (A : Type) (_ : Fintype A) (H : SimpleGraph A),
      NoTriangle H ∧ (∀ v, (H.neighborSet v).ncard ≤ 16 * sampleScale t) ∧
        ∀ (m : ℕ) (c : A → Fin m), Proper H c → 2^t ≤ (Set.range c).ncard := by
  classical
  let D := sampleScale t
  let N := 128 * D^4
  let a := 64 * (t+1) * 128 * D^3
  have hd : 0 < D := sampleScale_pos t
  have hn : 0 < N := by dsimp [N]; positivity
  have ha : 0 < a := by dsimp [a]; positivity
  have hD : 0 < (D : ℝ) := by exact_mod_cast hd
  have hN : 0 < (N : ℝ) := by exact_mod_cast hn
  have hA : 1 ≤ (a : ℝ) := by exact_mod_cast ha
  have hD1 : 1 ≤ (D : ℝ) := by exact_mod_cast hd
  have hpow : (t : ℝ) + 1 ≤ (2 : ℝ)^t := by
    exact_mod_cast (Nat.succ_le_of_lt (show t < (2 : ℕ)^t from Nat.lt_two_pow_self))
  have hDle : (D : ℝ) ≤ (2 : ℝ)^(7+2*t) := calc
    _ = (2 : ℝ)^7 * ((t : ℝ)+1) * 2^t := by
      norm_num [D, sampleScale, Nat.cast_mul, Nat.cast_add, Nat.cast_pow]
    _ ≤ (2 : ℝ)^7 * 2^t * 2^t := by gcongr
    _ = _ := by rw [← pow_add, ← pow_add]; congr 1; omega
  have hlogD := Real.log_le_log hD hDle
  rw [Real.log_pow] at hlogD
  have hlogD' : Real.log (D : ℝ) ≤ 7+2*(t : ℝ) := by
    push_cast at hlogD
    exact hlogD.trans (mul_le_of_le_one_right (by positivity) log_two_upper)
  have hNe : (N : ℝ) = (2 : ℝ)^7 * (D : ℝ)^4 := by norm_num [N, Nat.cast_mul, Nat.cast_pow]
  have hlogN : Real.log (N : ℝ) ≤ 35+8*(t : ℝ) := by
    rw [hNe, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    push_cast
    linarith only [hlogD', log_two_upper]
  have hbad : (D : ℝ) + 8 * (D : ℝ)^3 ≤ (N : ℝ) / 8 := by
    have h₃ : (D : ℝ) ≤ (D : ℝ)^3 := by
      simpa only [pow_one] using (pow_le_pow_right₀ hD1 (show 1 ≤ 3 by decide))
    have h₄ : (D : ℝ)^3 ≤ (D : ℝ)^4 := pow_le_pow_right₀ hD1 (by decide)
    rw [hNe]
    norm_num
    linarith only [h₃, h₄, hD]
  have hprod : (D : ℝ) * (a : ℝ) = (64*((t : ℝ)+1)) * (N : ℝ) := by
    dsimp [a, N]
    push_cast
    ring
  have hdiv : (D : ℝ)*(a : ℝ)^2 / (N : ℝ) = (64*((t : ℝ)+1)) * (a : ℝ) := by
    apply (div_eq_iff hN.ne').mpr
    linear_combination (a : ℝ) * hprod
  have hchance : (a : ℝ) * Real.log N + 7 ≤ (D : ℝ)*(a : ℝ)^2 / (N : ℝ) := by
    rw [hdiv]
    have hgap : 7 ≤ 64*((t : ℝ)+1) - Real.log N := by
      linarith only [hlogN, (Nat.cast_nonneg t : (0 : ℝ) ≤ t)]
    nlinarith only [mul_le_mul_of_nonneg_right hgap (Nat.cast_nonneg a), hA]
  obtain ⟨A, _, H, hT, hdeg, hcolor⟩ := Seed.exists_seed_aux hn hd hbad hchance
  refine ⟨A, inferInstance, H, hT, hdeg, ?_⟩
  intro m c hc
  have heq : 2*a*2^t = N := by
    have he : D = 128*(t+1)*2^t := rfl
    dsimp only [a,N]
    calc
      _ = 128 * (128*(t+1)*2^t) * D^3 := by ring
      _ = _ := by rw [← he]; ring
  exact Nat.le_of_mul_le_mul_left (by rw [heq]; exact hcolor m c hc)
    (show 0 < 2*a by positivity)

private lemma noTriangle_cliqueFree {V : Type} {G : SimpleGraph V} (h : NoTriangle G) :
    G.CliqueFree 3 := by
  rw [SimpleGraph.cliqueFree_iff]
  refine ⟨fun f => ?_⟩
  exact h (f.toHom.map_adj (show (SimpleGraph.completeGraph (Fin 3)).Adj 0 1 by decide))
    (f.toHom.map_adj (show (SimpleGraph.completeGraph (Fin 3)).Adj 1 2 by decide))
    (f.toHom.map_adj (show (SimpleGraph.completeGraph (Fin 3)).Adj 2 0 by decide))

private lemma bound_fin {B : Type} [Fintype B] {k d m : ℕ} (G : SimpleGraph B)
    (b : B → Fin k) (hb : LayerBound G b d m) (hm : m * 2^k ≤ d)
    {n : ℕ} (e : Fin n ≃ B) :
    OMA.S_mo_254963.DecayingDegrees (G.comap e) (b ∘ e) (d : ℝ) := by
  classical
  intro v j hv
  have h := Set.ncard_le_ncard_of_injOn e
    (s := {w | (G.comap e).Adj v w ∧ (b ∘ e) w = j})
    (t := {w | G.Adj (e v) w ∧ b w = j}) (fun _ h => h) e.injective.injOn
  have hh := h.trans (hb (e v) j hv)
  by_cases he : b (e v) = j
  · rw [if_pos he] at hh
    simpa [Function.comp_apply, he] using (Nat.cast_le.mpr hh : (_ : ℝ) ≤ d)
  · rw [if_neg he] at hh
    have hh' : (↑({w | (G.comap e).Adj v w ∧ (b ∘ e) w = j}.ncard) : ℝ) ≤ m :=
      Nat.cast_le.mpr hh
    refine hh'.trans ((le_div_iff₀ (by positivity)).mpr ?_)
    have hk : j.val - ((b ∘ e) v).val ≤ k := by omega
    have hpow : (2 : ℝ)^(j.val - ((b ∘ e) v).val) ≤ (2 : ℝ)^k :=
      pow_le_pow_right₀ (by norm_num) hk
    exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg m)).trans (by exact_mod_cast hm)

private lemma degree_log_bound {t : ℕ} (ht : 1 ≤ t) :
    ((16 * sampleScale t : ℕ) : ℝ) / Real.log ((16 * sampleScale t : ℕ) : ℝ) ≤
      8192 * (((2 : ℕ)^t : ℕ) : ℝ) := by
  let d : ℕ := 16 * sampleScale t
  have hdt : (2 : ℝ)^t ≤ (d : ℝ) := by
    have h : 1 * 2^t ≤ 16 * (128 * (t+1)) * 2^t := by
      exact Nat.mul_le_mul_right _ (by omega)
    simp only [one_mul] at h
    have h' : 2^t ≤ d := by
      simpa [d, sampleScale, mul_assoc] using h
    exact_mod_cast h'
  have hlog := Real.log_le_log (show 0 < (2 : ℝ)^t by positivity) hdt
  rw [Real.log_pow] at hlog
  have ht' : 1 ≤ (t : ℝ) := by exact_mod_cast ht
  have hlower : ((t : ℝ)+1)/4 ≤ Real.log (d : ℝ) := by
    have h₀ := mul_le_mul_of_nonneg_left log_two_lower (Nat.cast_nonneg t)
    linarith only [hlog, ht', h₀]
  have hlpos : 0 < Real.log (d : ℝ) := by linarith only [hlower, ht']
  change (d : ℝ) / Real.log (d : ℝ) ≤ 8192 * ((2 : ℕ)^t : ℕ)
  apply (div_le_iff₀ hlpos).mpr
  have he : (d : ℝ) = 8192 * (((2 : ℕ)^t : ℕ) : ℝ) * (((t : ℝ)+1)/4) := by
    dsimp [d, sampleScale]
    push_cast
    ring
  calc
    _ = 8192 * (((2 : ℕ)^t : ℕ) : ℝ) * (((t : ℝ)+1)/4) := he
    _ ≤ _ := mul_le_mul_of_nonneg_left hlower (by positivity)

private lemma counterexample {C d₀ : ℝ} (hC : 0 < C) :
    ∃ (d : ℝ) (_ : d₀ ≤ d) (n k : ℕ) (G : SimpleGraph (Fin n)) (b : Fin n → Fin k),
      G.CliqueFree 3 ∧ OMA.S_mo_254963.DecayingDegrees G b d ∧
        ∀ m : ℕ, (m : ℝ) ≤ C * d / Real.log d → ¬G.Colorable m := by
  obtain ⟨k, hk⟩ := exists_nat_gt (8192*C)
  obtain ⟨t, ht⟩ := exists_nat_gt (max d₀ (max 1 ((k*2^k : ℕ) : ℝ)))
  have ht₀ : d₀ < (t : ℝ) := (le_max_left _ _).trans_lt ht
  have ht₁' : (1 : ℝ) < t := (le_max_left _ _).trans_lt ((le_max_right _ _).trans_lt ht)
  have ht₁ : 1 ≤ t := by exact_mod_cast ht₁'.le
  have htk' : ((k*2^k : ℕ) : ℝ) < t :=
    (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt ht)
  have htk : k*2^k ≤ t := by exact_mod_cast htk'.le
  -- For a fixed number of blocks, increasing t makes every cross-block
  -- budget at least as large as the whole color palette.
  let r := 2^t
  let d := 16 * sampleScale t
  let m := k*r-1
  have hr : 0 < r := by dsimp [r]; positivity
  have hkpos : 0 < k := by
    have h : (0 : ℝ) < k := (by positivity : (0 : ℝ) < 8192*C).trans hk
    exact_mod_cast h
  have hkr : 0 < k*r := Nat.mul_pos hkpos hr
  have htr : t ≤ r := (show t < (2 : ℕ)^t from Nat.lt_two_pow_self).le
  have hd : 2048 * (t+1) * r = d := by dsimp [d, r, sampleScale]; ring
  have hrd : r ≤ d := calc
    r = 1*r := (one_mul r).symm
    _ ≤ 2048 * (t+1) * r := Nat.mul_le_mul_right _ (by omega)
    _ = d := hd
  have hdecay : m * 2^k ≤ d := calc
    _ ≤ (k*r)*2^k := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = (k*2^k)*r := by ring
    _ ≤ t*r := Nat.mul_le_mul_right _ htk
    _ ≤ 2048*(t+1)*r := Nat.mul_le_mul_right _ (by omega)
    _ = _ := hd
  obtain ⟨A, _, H, hNT, hdeg, hc⟩ := seed t
  obtain ⟨B, _, G, b, hG, hb, hcol⟩ := amplify H hNT hdeg (hc m) k
  let n := Fintype.card B
  let e : Fin n ≃ B := (Fintype.equivFin B).symm
  have htd : (t : ℝ) ≤ d := by exact_mod_cast htr.trans hrd
  refine ⟨d, ht₀.le.trans htd, n, k, G.comap e, b ∘ e,
    noTriangle_cliqueFree (by intro x y z hxy hyz hzx; exact hG hxy hyz hzx), bound_fin G b hb hdecay e, ?_⟩
  intro q hq hqcol
  have hq' : (q : ℝ) < (k : ℝ)*(r : ℝ) := calc
    _ ≤ C * (d : ℝ) / Real.log d := hq
    _ = C * ((d : ℝ) / Real.log d) := by ring
    _ ≤ C * (8192 * (r : ℝ)) :=
      mul_le_mul_of_nonneg_left (degree_log_bound ht₁) hC.le
    _ < _ := by
      have h := mul_lt_mul_of_pos_right hk (show 0 < (r : ℝ) by exact_mod_cast hr)
      linarith only [h]
  have hqk : q < k*r := by exact_mod_cast hq'
  obtain ⟨color⟩ := hqcol.mono (show q ≤ m by dsimp [m]; omega)
  let f (x : B) : Fin m := color (e.symm x)
  have hf : Proper G f := by
    intro x y hxy
    apply color.valid
    change G.Adj (e (e.symm x)) (e (e.symm y))
    simpa only [Equiv.apply_symm_apply] using hxy
  have hmc : (Set.range f).ncard ≤ m := by simpa using Set.ncard_le_card (Set.range f)
  have hlarge : k*r ≤ (Set.range f).ncard := hcol f hf
  dsimp [m] at hmc
  omega

end OMA.Mo254963

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254963.main) := by
  rintro ⟨C, hC, d₀, _, h⟩
  obtain ⟨d, hd, n, k, G, b, hT, hD, hc⟩ := OMA.Mo254963.counterexample (d₀ := d₀) hC
  obtain ⟨m, hm, hbound⟩ := h d hd n k G b hT hD
  exact hc m hbound hm
