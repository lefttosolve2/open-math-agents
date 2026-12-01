import OMAStatements.S_mo_468398

-- Problem: mo-468398 (statement written in this run, statements/mo-468398.lean)
-- Credit: @julianibarz

namespace RankCounterexample

open Set OMA.S_mo_468398
open scoped unitInterval

abbrev Space := Fin 3 × unitInterval
abbrev E := C(Space, ℝ)

/-- The intersection of all closed vector sublattices containing the given set. -/
def generated (G : Set E) : ClosedSublattice E where
  carrier := ⋂ (H : ClosedSublattice E) (_ : G ⊆ H.carrier), H.carrier
  isClosed' := isClosed_iInter fun H => isClosed_iInter fun _ => H.isClosed'
  zero_mem' := by simp [Set.mem_iInter, ClosedSublattice.zero_mem']
  add_mem' := by
    simp only [Set.mem_iInter]
    exact fun hx hy H hh => H.add_mem' (hx H hh) (hy H hh)
  smul_mem' := by
    intro c x hx
    simp only [Set.mem_iInter] at hx ⊢
    exact fun H hh => H.smul_mem' c (hx H hh)
  sup_mem' := by
    simp only [Set.mem_iInter]
    exact fun hx hy H hh => H.sup_mem' (hx H hh) (hy H hh)
  inf_mem' := by
    simp only [Set.mem_iInter]
    exact fun hx hy H hh => H.inf_mem' (hx H hh) (hy H hh)

lemma mem_generated {G : Set E} {x : E} (hx : x ∈ G) : x ∈ (generated G).carrier := by
  simp only [generated, Set.mem_iInter]
  exact fun _ hh => hh hx

lemma generated_isGenerator (G : Set E) : IsGenerator (generated G) G :=
  ⟨fun _ => mem_generated, rfl⟩

lemma generator_le {F H : ClosedSublattice E} {G : Set E}
    (h : IsGenerator F G) (hG : G ⊆ H.carrier) : F.carrier ⊆ H.carrier := by
  rw [h.2]
  intro x hx
  simpa only [Set.mem_iInter] using (Set.mem_iInter.mp (Set.mem_iInter.mp hx H) hG)

/-- A nonnegative evaluation proportionality is preserved by the lattice operations. -/
def paired (x y : Space) (c : ℝ) (hc : 0 ≤ c) : ClosedSublattice E where
  carrier := {f | f x = c * f y}
  isClosed' := isClosed_eq (continuous_eval_const x) (continuous_const.mul (continuous_eval_const y))
  zero_mem' := by simp
  add_mem' := by
    intro f g hf hg
    change f x = c * f y at hf
    change g x = c * g y at hg
    change f x + g x = c * (f y + g y)
    rw [hf, hg, mul_add]
  smul_mem' := by
    intro d f hf
    change f x = c * f y at hf
    change d * f x = c * (d * f y)
    rw [hf]
    ring
  sup_mem' := by
    intro f g hf hg
    change f x = c * f y at hf
    change g x = c * g y at hg
    change max (f x) (g x) = c * max (f y) (g y)
    rw [hf, hg, mul_max_of_nonneg _ _ hc]
  inf_mem' := by
    intro f g hf hg
    change f x = c * f y at hf
    change g x = c * g y at hg
    change min (f x) (g x) = c * min (f y) (g y)
    rw [hf, hg, mul_min_of_nonneg _ _ hc]

/-- The coordinate on one interval, extended by zero on the other two. -/
def branch (i : Fin 3) : E where
  toFun x := (if x.1 = i then 1 else 0) * (x.2 : ℝ)
  continuous_toFun :=
    ((continuous_of_discreteTopology : Continuous (fun j : Fin 3 => if j = i then (1 : ℝ) else 0)).comp
      continuous_fst).mul (continuous_subtype_val.comp continuous_snd)

noncomputable def smallGenerators : Finset E := by
  classical
  exact insert 1 (Finset.univ.image branch)

noncomputable def smaller : ClosedSublattice E := generated (↑smallGenerators)

lemma one_mem_smaller : (1 : E) ∈ smaller.carrier := by
  apply mem_generated
  classical
  simp [smallGenerators]

lemma branch_mem_smaller (i : Fin 3) : branch i ∈ smaller.carrier := by
  apply mem_generated
  classical
  simp [smallGenerators]

lemma origins_agree {f : E} (hf : f ∈ smaller.carrier) (i : Fin 3) :
    f (i, 0) = f (0, 0) := by
  have h := generator_le (generated_isGenerator (↑smallGenerators))
    (H := paired (i, 0) (0, 0) 1 zero_le_one) ?_ hf
  · change f (i, 0) = 1 * f (0, 0) at h
    simpa using h
  · classical
    intro g hg
    simp only [smallGenerators, Finset.coe_insert, Finset.coe_image, Finset.coe_univ,
      Set.mem_insert_iff, Set.mem_image, Set.mem_univ, true_and] at hg
    rcases hg with rfl | ⟨j, rfl⟩ <;>
      simp [paired, branch]

def coordinate : E where
  toFun x := 2 * (x.1.val : ℝ) + (x.2 : ℝ)
  continuous_toFun := (continuous_const.mul
    ((continuous_of_discreteTopology : Continuous (fun i : Fin 3 => (i.val : ℝ))).comp
      continuous_fst)).add (continuous_subtype_val.comp continuous_snd)

lemma coordinate_injective : Function.Injective coordinate := by
  rintro ⟨i, s⟩ ⟨j, t⟩ h
  change 2 * (i.val : ℝ) + (s : ℝ) = 2 * (j.val : ℝ) + (t : ℝ) at h
  have hs := s.2
  have ht := t.2
  have ij : i.val = j.val := by
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · have hn : i.val + 1 ≤ j.val := hij
      have hr : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast hn
      linarith [hs.2, ht.1]
    · exact hij
    · have hn : j.val + 1 ≤ i.val := hij
      have hr : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast hn
      linarith [hs.1, ht.2]
  have he : i = j := Fin.ext ij
  subst j
  have hst : s = t := Subtype.ext (by linarith)
  subst t
  rfl

noncomputable def largeGenerators : Finset E := by
  classical
  exact {1, coordinate}

noncomputable def larger : ClosedSublattice E := generated (↑largeGenerators)

lemma larger_univ : larger.carrier = Set.univ := by
  classical
  have h₁ : (1 : E) ∈ larger.carrier := mem_generated (by simp [largeGenerators])
  have ht : coordinate ∈ larger.carrier := mem_generated (by simp [largeGenerators])
  rw [← larger.isClosed'.closure_eq]
  apply ContinuousMap.sublattice_closure_eq_top _ ⟨1, h₁⟩
    (fun _ hf _ hg => larger.inf_mem' hf hg) (fun _ hf _ hg => larger.sup_mem' hf hg)
  intro f x y
  by_cases hxy : x = y
  · subst y
    refine ⟨f x • (1 : E), larger.smul_mem' _ h₁, ?_, ?_⟩ <;> simp
  · have hne : coordinate y - coordinate x ≠ 0 :=
      sub_ne_zero.mpr (fun he => hxy (coordinate_injective he.symm))
    let a := (f y - f x) / (coordinate y - coordinate x)
    let b := f x - a * coordinate x
    refine ⟨a • coordinate + b • (1 : E),
      larger.add_mem' (larger.smul_mem' _ ht) (larger.smul_mem' _ h₁), ?_, ?_⟩
    · simp [b]
    · have ha : a * (coordinate y - coordinate x) = f y - f x :=
        (div_mul_cancel₀ _ hne)
      simp only [ContinuousMap.add_apply, ContinuousMap.smul_apply, ContinuousMap.one_apply,
        smul_eq_mul, mul_one]
      dsimp only [b]
      nlinarith

lemma monotone_norm (f g : E) (h : f ⊔ -f ≤ g ⊔ -g) : ‖f‖ ≤ ‖g‖ := by
  apply (ContinuousMap.norm_le f (norm_nonneg g)).mpr
  intro x
  apply le_trans _ (ContinuousMap.norm_coe_le_norm g x)
  have hx : max (f x) (-f x) ≤ max (g x) (-g x) := h x
  simpa only [Real.norm_eq_abs, ← abs_eq_max_neg] using hx

lemma initial_positive (f : E) (a : ℝ) (i : Fin 3) (ha : f (i, 0) / a = 1) :
    ∃ b : unitInterval, b ≠ 0 ∧ ∀ t ≤ b, 0 < f (i, t) / a := by
  have hf : Continuous (fun t : unitInterval => f (i, t) / a) :=
    (f.continuous.comp (continuous_const.prodMk continuous_id)).div_const a
  obtain ⟨δ, hδ, hclose⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := 0)) 1 zero_lt_one
  let b : unitInterval := ⟨min (δ / 2) 1, le_min (by positivity) zero_le_one, min_le_right _ _⟩
  have hb : 0 < (b : ℝ) := lt_min (by positivity) zero_lt_one
  refine ⟨b, fun h => hb.ne' (congrArg Subtype.val h), ?_⟩
  intro t ht
  have hdist : dist t 0 < δ := by
    change dist (t : ℝ) 0 < δ
    rw [Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
    have ht' : (t : ℝ) ≤ min (δ / 2) 1 := ht
    exact lt_of_le_of_lt (ht'.trans (min_le_left _ _)) (by linarith)
  have hnear := hclose hdist
  change dist (f (i, t) / a) (f (i, 0) / a) < 1 at hnear
  rw [ha, Real.dist_eq] at hnear
  linarith [(abs_lt.mp hnear).1]

/-- Two of three real-valued paths leaving the same value must share another value. -/
lemma paths_collide {q : Fin 3 → unitInterval → ℝ} {b : Fin 3 → unitInterval} {r : ℝ}
    (hzero : ∀ i, q i 0 = r) (hend : ∀ i, q i (b i) ≠ r)
    (hcont : ∀ i, ContinuousOn (q i) (Icc 0 (b i))) :
    ∃ i j, i ≠ j ∧ ∃ s ∈ Icc 0 (b i), ∃ t ∈ Icc 0 (b j), s ≠ 0 ∧ q i s = q j t := by
  classical
  let p (i : Fin 3) := q i (b i)
  let side (i : Fin 3) : Bool := decide (r < p i)
  have hside : ¬ Function.Injective side := by
    intro h
    have hcard := Fintype.card_le_of_injective side h
    simp at hcard
  obtain ⟨i, j, hsame, hij⟩ := Function.not_injective_iff.mp hside
  have habove : (r < p i) ↔ (r < p j) := by
    change decide (r < p i) = decide (r < p j) at hsame
    exact decide_eq_decide.mp hsame
  have hz : ∃ z : ℝ, z ≠ r ∧ z ∈ uIcc r (p i) ∧ z ∈ uIcc r (p j) := by
    by_cases hi : r < p i
    · have hj := habove.mp hi
      refine ⟨min (p i) (p j), (lt_min hi hj).ne', ?_, ?_⟩
      · rw [uIcc_of_le hi.le]
        exact ⟨(lt_min hi hj).le, min_le_left _ _⟩
      · rw [uIcc_of_le hj.le]
        exact ⟨(lt_min hi hj).le, min_le_right _ _⟩
    · have hi' : p i < r := lt_of_le_of_ne (le_of_not_gt hi) (hend i)
      have hj' : p j < r := lt_of_le_of_ne (le_of_not_gt (fun hj => hi (habove.mpr hj))) (hend j)
      refine ⟨max (p i) (p j), (max_lt hi' hj').ne, ?_, ?_⟩
      · rw [uIcc_of_ge hi'.le]
        exact ⟨le_max_left _ _, (max_lt hi' hj').le⟩
      · rw [uIcc_of_ge hj'.le]
        exact ⟨le_max_right _ _, (max_lt hi' hj').le⟩
  obtain ⟨z, hz, hzi, hzj⟩ := hz
  have preimage (k : Fin 3) (hk : z ∈ uIcc r (p k)) : ∃ t ∈ Icc 0 (b k), q k t = z := by
    have hb : (0 : unitInterval) ≤ b k := (b k).2.1
    have hq : ContinuousOn (q k) (uIcc 0 (b k)) := by simpa only [uIcc_of_le hb] using hcont k
    have hm : z ∈ uIcc (q k 0) (q k (b k)) := by simpa only [hzero k, p] using hk
    have hz' := intermediate_value_uIcc hq hm
    rw [uIcc_of_le hb] at hz'
    exact hz'
  obtain ⟨s, hs, hs'⟩ := preimage i hzi
  obtain ⟨t, ht, ht'⟩ := preimage j hzj
  refine ⟨i, j, hij, s, hs, t, ht, ?_, hs'.trans ht'.symm⟩
  intro he
  exact hz (hs'.symm.trans (he ▸ hzero i))

/-- Equal ratios on the same denominator sign force every generated function to agree. -/
lemma ratio_fiber {G : Set E} (hG : IsGenerator smaller G)
    {f g : E} (hcover : ∀ k ∈ G, k = f ∨ k = g)
    {a : ℝ} (ha : a ≠ 0) {x y : Space}
    (hx : 0 < f x / a) (hy : 0 < f y / a)
    (he : g x / f x = g y / f y) :
    ∀ k ∈ smaller.carrier, k x = k y := by
  have hfx : f x ≠ 0 := by
    intro hn
    simp [hn] at hx
  have hfy : f y ≠ 0 := by
    intro hn
    simp [hn] at hy
  let c := (f x / a) / (f y / a)
  have hc : 0 ≤ c := (div_pos hx hy).le
  have hf : f x = c * f y := by
    dsimp only [c]
    field_simp
  have hg : g x = c * g y := calc
    g x = (g x / f x) * f x := (div_mul_cancel₀ _ hfx).symm
    _ = (g y / f y) * (c * f y) := by rw [he, ← hf]
    _ = c * g y := by rw [mul_left_comm, div_mul_cancel₀ _ hfy]
  have hsplit : G ⊆ (paired x y c hc).carrier := by
    intro k hk
    rcases hcover k hk with rfl | rfl
    · exact hf
    · exact hg
  have hmem := generator_le hG hsplit
  have hone : (1 : E) x = c * (1 : E) y := hmem one_mem_smaller
  have hc1 : c = 1 := by simpa using hone.symm
  intro k hk
  have hk' : k x = c * k y := hmem hk
  simpa [hc1] using hk'

lemma no_two_generators (G : Finset E) (hcard : G.card ≤ 2) :
    ¬ IsGenerator smaller (↑G) := by
  classical
  intro hG
  let o : Space := (0, 0)
  have hex : ∃ f ∈ G, f o ≠ 0 := by
    by_contra! h
    have hsub : (↑G : Set E) ⊆ (paired o o 0 le_rfl).carrier := by
      intro k hk
      change k o = 0 * k o
      simpa using h k hk
    have hone : (1 : E) o = 0 * (1 : E) o := generator_le hG hsub one_mem_smaller
    simp at hone
  obtain ⟨f, hf, ha⟩ := hex
  have herase : (G.erase f).card ≤ 1 := by
    rw [Finset.card_erase_of_mem hf]
    omega
  obtain ⟨g₀, hg₀⟩ := Finset.card_le_one_iff_subset_singleton.mp herase
  let g := if g₀ ∈ G then g₀ else 0
  have hg : g ∈ smaller.carrier := by
    by_cases hm : g₀ ∈ G
    · simpa only [g, if_pos hm] using hG.1 hm
    · simpa only [g, if_neg hm] using smaller.zero_mem'
  have hcover : ∀ k ∈ (↑G : Set E), k = f ∨ k = g := by
    intro k hk
    by_cases he : k = f
    · exact Or.inl he
    · have heq := Finset.mem_singleton.mp (hg₀ (Finset.mem_erase.mpr ⟨he, hk⟩))
      have hm : g₀ ∈ G := heq ▸ hk
      exact Or.inr (by simpa only [g, if_pos hm] using heq)
  let a := f o
  let q (i : Fin 3) (t : unitInterval) := g (i, t) / f (i, t)
  have hfo (i : Fin 3) : f (i, 0) = a := origins_agree (hG.1 hf) i
  have horigin (i : Fin 3) : f (i, 0) / a = 1 := by rw [hfo, div_self ha]
  choose b hb hpos using fun i => initial_positive f a i (horigin i)
  have hq0 (i : Fin 3) : q i 0 = q 0 0 := by
    change g (i, 0) / f (i, 0) = g o / f o
    rw [hfo, origins_agree hg i]
  have hcont (i : Fin 3) : ContinuousOn (q i) (Icc 0 (b i)) := by
    have hi : Continuous (fun t : unitInterval => (i, t)) :=
      continuous_const.prodMk continuous_id
    refine (g.continuous.comp hi).continuousOn.div (f.continuous.comp hi).continuousOn ?_
    intro t ht he
    have hp := hpos i t ht.2
    rw [he, zero_div] at hp
    exact (lt_irrefl _ hp)
  have hend (i : Fin 3) : q i (b i) ≠ q 0 0 := by
    intro he
    have hs := ratio_fiber hG hcover ha (hpos i (b i) le_rfl)
      (by rw [horigin 0]; norm_num) he (branch i) (branch_mem_smaller i)
    have hval : (b i : ℝ) = 0 := by simpa [branch] using hs
    exact hb i (Subtype.ext hval)
  obtain ⟨i, j, hij, s, hs, t, ht, hs0, he⟩ := paths_collide hq0 hend hcont
  have hs' := ratio_fiber hG hcover ha (hpos i s hs.2) (hpos j t ht.2)
    he (branch i) (branch_mem_smaller i)
  have hval : (s : ℝ) = 0 := by simpa [branch, hij.symm] using hs'
  exact hs0 (Subtype.ext hval)

end RankCounterexample

open OMA.S_mo_468398 RankCounterexample

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_468398.main) := by
  intro h
  have hsmall : IsFinitelyGenerated smaller :=
    ⟨smallGenerators, generated_isGenerator _⟩
  have hlarge : IsFinitelyGenerated larger :=
    ⟨largeGenerators, generated_isGenerator _⟩
  have hsubset : smaller.carrier ⊆ larger.carrier := by
    rw [larger_univ]
    exact Set.subset_univ _
  have hmon := h E monotone_norm smaller larger hsmall hlarge hsubset
  have hlargecard : largeGenerators.card ≤ 2 := by
    classical
    unfold largeGenerators
    exact (Finset.card_insert_le _ _).trans (by simp)
  have hlarge_rank : rank larger ≤ largeGenerators.card :=
    Nat.sInf_le ⟨largeGenerators, rfl, generated_isGenerator _⟩
  have hnonempty :
      {k : ℕ | ∃ G : Finset E, G.card = k ∧ IsGenerator smaller (↑G : Set E)}.Nonempty :=
    ⟨smallGenerators.card, smallGenerators, rfl, generated_isGenerator _⟩
  have hmin : ∃ G : Finset E, G.card = rank smaller ∧ IsGenerator smaller (↑G : Set E) := by
    exact Nat.sInf_mem hnonempty
  obtain ⟨G, hGcard, hG⟩ := hmin
  exact no_two_generators G (by omega) hG
