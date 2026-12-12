import OMAReductions.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1

/-!
## A bounded-degree side with exceptional vertices

The d vertices sampled in dependent random choice can themselves host
up to d exceptional vertices of unbounded degree. To keep them distinct,
charge n for each collision and inject each colliding tuple with a marked
extra vertex into all tuples. Hall then handles the two sorts of lists:
ordinary vertices have long lists, exceptional vertices have d common
options. The argument works for every positive d, without regularity.

This extends the triple-counting and embedding arguments of the parent
reduction. For the version allowing exceptions see Y. Wigderson, Dependent
random choice, 2023, after Theorem 2.2.
https://ywigderson.math.ethz.ch/math/static/DependentRandomChoice.pdf
The remaining cases are organized
by the smaller of the two degree h-indices. In the presence of a balanced
biclique at that index it suffices to rule out strictly smaller powers
in the balanced Zarankiewicz problem.
-/

-- Reduction Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H2.R1.H2.R1 of step Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H2.R1.H2
-- Credit: @vovakirdan

namespace OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos713.erdos_713.parts.ii.R1.H2.R1.H2.R1.H2.R1.lean (via LTS Wiki)
open SimpleGraph Finset Filter Asymptotics
open scoped Classical


/-- A weak balanced Zarankiewicz lower bound. No uniform constant
times the conjectured power is required. -/
def H1 : Prop :=
  ∀ d : ℕ, 4 ≤ d → ∀ β : ℝ, 5/3 < β → β < 2 - 1/(d:ℝ) →
    ¬ (fun n : ℕ =>
        (extremalNumber n (completeBipartiteGraph (Fin d) (Fin d)) : ℝ))
      =O[atTop] (fun n : ℕ => (n : ℝ)^β)

/-- Both sides have d vertices of degree at least d, at least one side
has at most d of degree above d, and there is no d-by-d biclique.
Only the open exponent interval below 2-1/d is left. -/
def H2 : Prop :=
  ∀ (q : ℕ) (G : SimpleGraph (Fin q)), G.Connected → G.IsBipartite →
    (∀ v, 2 ≤ G.degree v) → ∀ d : ℕ, 4 ≤ d →
    (∀ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) →
      d ≤ (Rᶜ.filter fun v => d ≤ G.degree v).card) →
    (∃ R : Finset (Fin q), (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) ∧
      (Rᶜ.filter fun v => d < G.degree v).card ≤ d) →
    ¬ (completeBipartiteGraph (Fin d) (Fin d) ⊑ G) →
    ∀ α : ℝ, α ∈ Set.Ioo (5/3 : ℝ) (2 - 1/(d:ℝ)) →
      (fun n : ℕ => (extremalNumber n G : ℝ)) =O[atTop] (fun n : ℕ => (n : ℝ)^α) →
      ¬ (fun n : ℕ => (extremalNumber n G : ℝ)) =o[atTop] (fun n : ℕ => (n : ℝ)^α) →
      α ∈ Set.range ((↑) : ℚ → ℝ)

lemma charge_pair {W : Type*} [Fintype W] {d : ℕ} (i j : Fin d) :
    (∑ t : Fin d → W, if i ≠ j ∧ t i = t j then Fintype.card W else 0) ≤
      (Fintype.card W)^d := by
  let T := (univ : Finset (Fin d → W)).filter (fun t => i ≠ j ∧ t i = t j)
  let upd (p : (Fin d → W) × W) := Function.update p.1 i p.2
  have inj : Set.InjOn upd (↑(T ×ˢ (univ : Finset W))) := by
    rintro ⟨t,x⟩ ht ⟨u,y⟩ hu h
    obtain ⟨hne,het⟩ := (mem_filter.mp (mem_product.mp ht).1).2
    have heu := (mem_filter.mp (mem_product.mp hu).1).2.2
    change Function.update t i x = Function.update u i y at h
    have same (k : Fin d) (hk : k ≠ i) : t k = u k := by
      simpa only [Function.update_of_ne hk] using congrFun h k
    have at_i : t i = u i := het.trans ((same j hne.symm).trans heu.symm)
    refine Prod.ext (funext fun k => ?_) ?_
    · by_cases hk : k = i
      · subst k; exact at_i
      · exact same k hk
    · simpa only [Function.update_self] using congrFun h i
  have lim := card_le_card_of_injOn (s := T ×ˢ (univ : Finset W))
    (t := (univ : Finset (Fin d → W))) upd (fun _ _ => mem_univ _) inj
  rw [card_product,card_univ,card_univ,Fintype.card_fun,Fintype.card_fin] at lim
  rw [← sum_filter,sum_const,smul_eq_mul]
  exact lim

/-- An elementary power-mean bound by splitting at half the average degree. -/
lemma degree_moment {W : Type*} [Fintype W] (X : SimpleGraph W) (d : ℕ) (hd : 0 < d) :
    Fintype.card W * X.edgeFinset.card ^ d ≤
      (Fintype.card W)^d * ∑ v : W, (X.degree v)^d := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
  let n := Fintype.card W
  let e := X.edgeFinset.card
  have pt (v : W) (_ : v ∈ (univ : Finset W)) :
      n * e^k * X.degree v ≤ n^(k+1) * (X.degree v)^(k+1) + e^(k+1) := by
    rcases le_total (n * X.degree v) e with h|h
    · apply le_add_left
      rw [pow_succ]
      nlinarith [Nat.mul_le_mul_left (e^k) h]
    · apply le_add_right
      rw [← mul_pow,pow_succ]
      nlinarith [Nat.mul_le_mul_right (n * X.degree v) (Nat.pow_le_pow_left h k)]
  have total := sum_le_sum pt
  rw [← mul_sum, X.sum_degrees_eq_twice_card_edges, sum_add_distrib, ← mul_sum,
    sum_const,card_univ,smul_eq_mul] at total
  have lhs : n * e^k * (2 * X.edgeFinset.card) = n * e^(k+1) + n * e^(k+1) := by
    change n * e^k * (2*e) = _
    ring
  rw [lhs] at total
  exact Nat.le_of_add_le_add_right total

/-- A rich set with d distinct reserved common neighbors. Tuples on the
rich side may repeat, to allow degrees below d. -/
theorem rich_with_reserve {W : Type*} [Fintype W] (X : SimpleGraph W)
    (s d : ℕ) (hd : 0 < d)
    (dense : (Fintype.card W)^d * ((Fintype.card W)^d * (s^d + d*d + s)) <
      Fintype.card W * X.edgeFinset.card^d) :
    ∃ (A : Finset W) (t : Fin d → W), Function.Injective t ∧ s ≤ A.card ∧
      (∀ a ∈ A, ∀ i, X.Adj a (t i)) ∧
      ∀ b : Fin d → W, (∀ i, b i ∈ A) →
        s ≤ (univ.filter (fun v => ∀ i, X.Adj (b i) v)).card := by
  let n := Fintype.card W
  let common (t : Fin d → W) := univ.filter (fun v => ∀ i, X.Adj (t i) v)
  let bad := univ.filter (fun b => (common b).card < s)
  let inside (t : Fin d → W) := bad.filter (fun b => ∀ i, b i ∈ common t)
  let cost (t : Fin d → W) := ∑ i : Fin d, ∑ j : Fin d,
    if i ≠ j ∧ t i = t j then n else 0
  have cnt : Fintype.card (Fin d → W) = n^d := by rw [Fintype.card_fun,Fintype.card_fin]
  have aux (b : Fin d → W) :
      univ.filter (fun t => ∀ i, b i ∈ common t) =
        Fintype.piFinset (fun _ : Fin d => common b) := by
    ext t
    simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,common]
    exact ⟨fun h i j => (h j i).symm,fun h i j => (h j i).symm⟩
  have total_bad : ∑ t, (inside t).card ≤ n^d * s^d := by
    simp only [inside,card_filter]
    rw [sum_comm]
    have per (b) (hb : b ∈ bad) :
        (∑ t, if ∀ i, b i ∈ common t then 1 else 0) ≤ s^d := by
      rw [← card_filter,aux,Fintype.card_piFinset_const]
      exact Nat.pow_le_pow_left (mem_filter.mp hb).2.le d
    apply (sum_le_sum per).trans
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_univ bad).trans_eq cnt)
  have total_cost : ∑ t, cost t ≤ n^d * (d*d) := by
    dsimp [cost]
    rw [sum_comm]
    have each (i : Fin d) (_ : i ∈ univ) :
        (∑ t : Fin d → W, ∑ j : Fin d, if i ≠ j ∧ t i = t j then n else 0) ≤ d * n^d := by
      rw [sum_comm]
      have h := sum_le_sum (s := univ) (fun j _ => charge_pair (W := W) i j)
      rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin] at h
      exact h
    apply (sum_le_sum each).trans
    rw [sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
    exact le_of_eq (by ring)
  have total : (∑ t, (common t).card) = ∑ v : W, (X.degree v)^d := by
    have fiber (v : W) :
        univ.filter (fun t : Fin d → W => ∀ i, X.Adj (t i) v) =
          Fintype.piFinset (fun _ : Fin d => X.neighborFinset v) := by
      ext t
      simp only [mem_filter,mem_univ,true_and,Fintype.mem_piFinset,mem_neighborFinset]
      exact ⟨fun h i => (h i).symm, fun h i => (h i).symm⟩
    simp only [common,card_filter]
    rw [sum_comm]
    refine sum_congr rfl fun v _ => ?_
    rw [← card_filter,fiber,Fintype.card_piFinset_const,card_neighborFinset_eq_degree]
  have good : ∃ t, (inside t).card + cost t + s < (common t).card := by
    by_contra! h
    have cap := sum_le_sum (s := univ) (fun t _ => h t)
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,card_univ,cnt] at cap
    have lim : (∑ t, (common t).card) ≤ n^d * (s^d + d*d + s) := by
      rw [mul_add,mul_add]
      exact cap.trans (Nat.add_le_add_right (Nat.add_le_add total_bad total_cost) _)
    have lower := degree_moment X d hd
    rw [← total] at lower
    exact dense.not_ge (lower.trans (Nat.mul_le_mul_left _ lim))
  obtain ⟨t,ht⟩ := good
  have inj : Function.Injective t := by
    intro i j h
    by_contra hne
    let row (a b : Fin d) := if a ≠ b ∧ t a = t b then n else 0
    have h1 : row i j ≤ ∑ b, row i b := single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ _)
    have h2 : (∑ b, row i b) ≤ cost t := by
      exact single_le_sum (f := fun a => ∑ b, row a b) (fun _ _ => Nat.zero_le _) (mem_univ i)
    have he : row i j = n := if_pos ⟨hne,h⟩
    have sz : (common t).card ≤ n := card_le_univ _
    omega
  let i₀ : Fin d := ⟨0,hd⟩
  let D := (inside t).image (fun b => b i₀)
  let A := common t \ D
  have fit : s ≤ A.card := by
    have hD : D.card ≤ (inside t).card := card_image_le
    have h := le_card_sdiff D (common t)
    dsimp [A]
    omega
  refine ⟨A,t,inj,fit,?_,?_⟩
  · intro a ha i
    exact ((mem_filter.mp (mem_sdiff.mp ha).1).2 i).symm
  · intro b hb
    change s ≤ (common b).card
    by_contra! h
    have hi : b ∈ inside t := mem_filter.mpr
      ⟨mem_filter.mpr ⟨mem_univ _,h⟩,fun i => (mem_sdiff.mp (hb i)).1⟩
    exact (mem_sdiff.mp (hb i₀)).2 (mem_image_of_mem _ hi)

/-- Use a common pool of d neighbors for the exceptional vertices.
Hall's inequality for every other subset follows from one long list. -/
theorem embed_with_reserve {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    (F : SimpleGraph V) (X : SimpleGraph W) (R : Finset V) (A : Finset W)
    (colors : ∀ u v, F.Adj u v → (u ∈ R ↔ v ∉ R))
    (d : ℕ) (few : (Rᶜ.filter fun v => d < F.degree v).card ≤ d)
    (hne : A.Nonempty) (fit : Fintype.card V ≤ A.card)
    (t : Fin d → W) (inj_t : Function.Injective t)
    (pool : ∀ a ∈ A, ∀ i, X.Adj a (t i))
    (rich : ∀ b : Fin d → W, (∀ i, b i ∈ A) →
      Fintype.card V ≤ (univ.filter (fun v => ∀ i, X.Adj (b i) v)).card) :
    F ⊑ X := by
  let L := Rᶜ
  let inj : R ↪ A := R.equivFin.toEmbedding.trans
    ((Fin.castLEEmb ((card_le_univ R).trans fit)).trans A.equivFin.symm.toEmbedding)
  let f : R ↪ W := inj.trans (Function.Embedding.subtype _)
  let D := univ.map f
  let opts (v : L) := (univ.filter (fun w : W => ∀ i : R, F.Adj v.val i.val → X.Adj (f i) w)) \ D
  have large (v : L) (hv : F.degree v.val ≤ d) : Fintype.card L ≤ (opts v).card := by
    let N := univ.filter (fun i : R => F.Adj v.val i.val)
    have sub : N.map (Function.Embedding.subtype _) ⊆ F.neighborFinset v.val := by
      intro u hu
      obtain ⟨i,hi,rfl⟩ := mem_map.mp hu
      exact (F.mem_neighborFinset _ _).mpr (mem_filter.mp hi).2
    have size := card_le_card sub
    rw [card_map,F.card_neighborFinset_eq_degree] at size
    let e : N ↪ Fin d := N.equivFin.toEmbedding.trans (Fin.castLEEmb (size.trans hv))
    obtain ⟨a,ha⟩ := hne
    let extend := Function.extend e (fun i : N => inj i.val) (fun _ => (⟨a,ha⟩ : A))
    let b := fun i : Fin d => (extend i).val
    let C := univ.filter (fun w : W => ∀ i, X.Adj (b i) w)
    have inc : C \ D ⊆ opts v := by
      intro w hw
      obtain ⟨hc,ho⟩ := mem_sdiff.mp hw
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,?_⟩,ho⟩
      intro i hi
      let j : N := ⟨i,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
      have he : b (e j) = f i := by
        dsimp only [b,extend]
        rw [e.injective.extend_apply]
        rfl
      rw [← he]
      exact (mem_filter.mp hc).2 _
    have total : D.card + Fintype.card L = Fintype.card V := by
      simp [D,L,Nat.add_sub_of_le (card_le_univ R)]
    have low : Fintype.card V ≤ C.card := rich b (fun i => (extend i).property)
    have left := le_card_sdiff D C
    exact le_trans (by omega : Fintype.card L ≤ (C \ D).card) (card_le_card inc)
  have every (v : L) : d ≤ (opts v).card := by
    have hit : univ.image t ⊆ opts v := by
      intro w hw
      obtain ⟨i,_,rfl⟩ := mem_image.mp hw
      refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun j _ => pool _ (inj j).property i⟩,?_⟩
      intro hm
      obtain ⟨j,_,hj⟩ := mem_map.mp hm
      exact (pool _ (inj j).property i).ne hj
    have := card_le_card hit
    rwa [card_image_of_injective _ inj_t,card_univ,Fintype.card_fin] at this
  have hall (B : Finset L) : B.card ≤ (B.biUnion opts).card := by
    by_cases ok : ∃ v ∈ B, F.degree v.val ≤ d
    · obtain ⟨v,hv,hl⟩ := ok
      exact (card_le_univ B).trans ((large v hl).trans (card_le_card (subset_biUnion_of_mem opts hv)))
    push Not at ok
    have sub : B.map (Function.Embedding.subtype _) ⊆ Rᶜ.filter (fun v => d < F.degree v) := by
      intro u hu
      obtain ⟨v,hv,rfl⟩ := mem_map.mp hu
      exact mem_filter.mpr ⟨v.property,ok v hv⟩
    have small := (card_le_card sub).trans few
    rw [card_map] at small
    rcases B.eq_empty_or_nonempty with h|⟨v,hv⟩
    · simp [h]
    exact small.trans ((every v).trans (card_le_card (subset_biUnion_of_mem opts hv)))
  obtain ⟨g,ginj,valid⟩ := (all_card_le_biUnion_card_iff_existsInjective' opts).mp hall
  have link (u : L) (v : R) (h : F.Adj u.val v.val) : X.Adj (g u) (f v) :=
    ((mem_filter.mp (mem_sdiff.mp (valid u)).1).2 v h).symm
  let h (v : V) := if mem : v ∈ R then f ⟨v,mem⟩ else g ⟨v,mem_compl.mpr mem⟩
  refine ⟨⟨⟨h,?_⟩,?_⟩⟩
  · intro u v edge
    by_cases hu : u ∈ R
    · have hv := (colors u v edge).mp hu
      simpa [h,hu,hv] using (link ⟨v,mem_compl.mpr hv⟩ ⟨u,hu⟩ edge.symm).symm
    · have hv := (colors v u edge.symm).mpr hu
      simpa [h,hu,hv] using link ⟨u,mem_compl.mpr hu⟩ ⟨v,hv⟩ edge
  · intro u v eq
    change h u = h v at eq
    have apart (x : R) (y : L) : f x ≠ g y :=
      fun he => (mem_sdiff.mp (valid y)).2 (mem_map.mpr ⟨x,mem_univ _,he⟩)
    by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
    · exact congrArg Subtype.val (f.injective (by simpa [h,hu,hv] using eq : f ⟨u,hu⟩ = f ⟨v,hv⟩))
    · exact (apart ⟨u,hu⟩ ⟨v,mem_compl.mpr hv⟩ (by simpa [h,hu,hv] using eq)).elim
    · exact (apart ⟨v,hv⟩ ⟨u,mem_compl.mpr hu⟩ (by simpa [h,hu,hv] using eq.symm)).elim
    · exact congrArg Subtype.val (ginj (by simpa [h,hu,hv] using eq :
        g ⟨u,mem_compl.mpr hu⟩ = g ⟨v,mem_compl.mpr hv⟩))

theorem degree_bound {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (R : Finset V) (colors : ∀ u v, F.Adj u v → (u ∈ R ↔ v ∉ R))
    (d : ℕ) (hd : 0 < d) (few : (Rᶜ.filter fun v => d < F.degree v).card ≤ d)
    (n : ℕ) (nb : F ≠ ⊥) :
    n * (extremalNumber n F)^d ≤
      n^d * (n^d * ((Fintype.card V)^d + d*d + Fintype.card V)) := by
  have witness : ∃ X : SimpleGraph (Fin n), F.Free X ∧ X.edgeFinset.card = extremalNumber n F := by
    obtain ⟨X,_,ext⟩ := exists_isExtremal_free (V := Fin n) nb
    obtain ⟨avoid,h⟩ := isExtremal_free_iff.mp ext
    refine ⟨X,avoid,?_⟩
    convert! h using 1
    · congr! 2
    · rw [Fintype.card_fin]
  obtain ⟨X,avoid,edges⟩ := witness
  by_contra! dense
  rw [← edges] at dense
  obtain ⟨A,t,inj,fit,pool,rich⟩ := rich_with_reserve X (Fintype.card V) d hd
    (by simpa only [Fintype.card_fin] using dense)
  obtain ⟨u,v,e⟩ := ne_bot_iff_exists_adj.mp nb
  have hp := Fintype.card_pos_iff.mpr (show Nonempty V from ⟨u⟩)
  exact avoid (embed_with_reserve F X R A colors d few (card_pos.mp (hp.trans_le fit))
    fit t inj pool rich)

/-- The Turán upper bound when at most d vertices on one side have
degree greater than d. No assumption on the degrees on the other side. -/
theorem degree_upper {V : Type*} [Fintype V] [DecidableEq V] (F : SimpleGraph V)
    (R : Finset V) (colors : ∀ u v, F.Adj u v → (u ∈ R ↔ v ∉ R))
    (d : ℕ) (hd : 0 < d) (few : (Rᶜ.filter fun v => d < F.degree v).card ≤ d)
    (nb : F ≠ ⊥) :
    (fun n : ℕ => (extremalNumber n F : ℝ)) =O[atTop]
      (fun n : ℕ => (n : ℝ) ^ (2 - 1 / (d:ℝ))) := by
  let C := (Fintype.card V : ℝ)^d + (d:ℝ)*d + (Fintype.card V:ℝ)
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd
  have hd1 : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hC : 1 ≤ C := by
    have := pow_nonneg (by positivity : 0 ≤ (Fintype.card V:ℝ)) d
    dsimp [C]; nlinarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  have cp : C ≤ C^d := by
    simpa using pow_le_pow_right₀ hC (show 1 ≤ d from hd)
  apply isBigO_iff.mpr
  refine ⟨C,?_⟩
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  have pn : (0 : ℝ) < n := by exact_mod_cast hn
  have power : (n:ℝ) * ((n:ℝ) ^ (2-1/(d:ℝ)))^d = (n:ℝ)^d * (n:ℝ)^d := by
    rw [← Real.rpow_mul_natCast pn.le,← Real.rpow_natCast (n:ℝ) d,
      ← Real.rpow_add pn]
    nth_rw 1 [← Real.rpow_one (n:ℝ)]
    rw [← Real.rpow_add pn]
    congr 1
    field_simp
    ring
  have cap : (n:ℝ) * (extremalNumber n F : ℝ)^d ≤ (n:ℝ)^d * ((n:ℝ)^d * C) := by
    dsimp [C]
    exact_mod_cast degree_bound F R colors d hd few n nb
  have bound : (extremalNumber n F : ℝ) ≤ C * (n:ℝ) ^ (2-1/(d:ℝ)) := by
    apply le_of_pow_le_pow_left₀ hd.ne' (mul_nonneg (by linarith : 0 ≤ C) (by positivity))
    apply le_of_mul_le_mul_left _ pn
    rw [mul_pow]
    calc
      _ ≤ (n:ℝ)^d * ((n:ℝ)^d * C) := cap
      _ = ((n:ℝ)^d * (n:ℝ)^d) * C := by ring
      _ ≤ ((n:ℝ)^d * (n:ℝ)^d) * C^d := mul_le_mul_of_nonneg_left cp (by positivity)
      _ = _ := by rw [← power]; ring
  simpa only [Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (extremalNumber n F)),
    abs_of_pos (Real.rpow_pos_of_pos pn _)] using bound

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro bicliques residual q G conn bip minDeg _ α range big sharp
  have nb : G ≠ ⊥ := by
    obtain ⟨v⟩ := conn.nonempty
    rintro rfl
    have h := minDeg v
    simp at h
  let P (k : ℕ) := 3 ≤ k ∧ ∃ R : Finset (Fin q),
    (∀ u v, G.Adj u v → (u ∈ R ↔ v ∉ R)) ∧
    (Rᶜ.filter fun v => k < G.degree v).card ≤ k
  have possible : ∃ k, P k := by
    obtain ⟨c⟩ := bip
    let R := univ.filter (fun v => c v = 0)
    refine ⟨q+3,by omega,R,?_,?_⟩
    · intro u v huv
      simp only [R,mem_filter,mem_univ,true_and]
      have h := c.valid huv
      omega
    · apply (card_le_univ _).trans
      rw [Fintype.card_fin]; omega
  let d := Nat.find possible
  have chosen : P d := Nat.find_spec possible
  obtain ⟨h3,R,colors,few⟩ := chosen
  have hd : 0 < d := by omega
  have cap : α ≤ 2 - 1/(d:ℝ) := by
    by_contra! h
    exact sharp ((degree_upper G R colors d hd few nb).trans_isLittleO (E713Exponents.smaller h))
  have h4 : 4 ≤ d := by
    by_contra! h
    rw [show d = 3 by omega] at cap
    norm_num at cap
    linarith [range.1]
  rcases cap.eq_or_lt with he|hl
  · exact ⟨2 - 1/(d:ℚ),by push_cast; exact he.symm⟩
  have many (S : Finset (Fin q)) (hs : ∀ u v, G.Adj u v → (u ∈ S ↔ v ∉ S)) :
      d ≤ (Sᶜ.filter fun v => d ≤ G.degree v).card := by
    by_contra! small
    have eq : Sᶜ.filter (fun v => d-1 < G.degree v) = Sᶜ.filter (fun v => d ≤ G.degree v) := by
      exact filter_congr (fun _ _ => by omega)
    have earlier : P (d-1) := ⟨by omega,S,hs,by rw [eq]; omega⟩
    exact Nat.find_min possible (show d-1 < d by omega) earlier
  apply residual q G conn bip minDeg d h4 many ⟨R,colors,few⟩ _ α ⟨range.1,hl⟩ big sharp
  intro sub
  apply bicliques d h4 α range.1 hl
  refine IsBigO.trans ?_ big
  refine isBigO_iff.mpr ⟨1,Eventually.of_forall fun n => ?_⟩
  simp only [Real.norm_eq_abs, Nat.abs_cast, one_mul]
  exact_mod_cast E713Exponents.mono_ex sub n

end OMA.R_Erdos713_erdos_713_parts_ii_R1_H2_R1_H2_R1_H2_R1_H2_R1
