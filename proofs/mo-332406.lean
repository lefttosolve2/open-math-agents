import OMAStatements.S_mo_332406
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

open OMA.S_mo_332406 Finset
namespace Clips
variable {n : ℕ}

lemma nested (m : ℕ) (A B : Set (Space m)) (h : B ⊆ A) :
    B.extremePoints ℝ ∩ A.extremePoints ℝ = B ∩ A.extremePoints ℝ := by
  ext x
  exact ⟨fun hx => ⟨hx.1.1,hx.2⟩,fun hx =>
    ⟨⟨hx.1,fun {_} hy {_} hz => hx.2.2 (h hy) (h hz)⟩,hx.2⟩⟩

lemma prodHull (n : ℕ) : P n = convexHull ℝ (Set.range v) := by
  have h : Set.range (v (n := n)) = Set.range unitAt ×ˢ Set.range unitAt := by
    ext x
    constructor
    · rintro ⟨⟨i,j⟩,rfl⟩
      exact ⟨⟨i,rfl⟩,⟨j,rfl⟩⟩
    rintro ⟨⟨i,hi⟩,⟨j,hj⟩⟩
    exact ⟨(i,j),Prod.ext hi hj⟩
  rw [h,convexHull_prod]
  unfold P unitAt
  rw [convexHull_basis_eq_stdSimplex]

lemma unitExtreme (i : Ix n) :
    unitAt i ∈ (stdSimplex ℝ (Ix n)).extremePoints ℝ := by
  refine ⟨ite_eq_mem_stdSimplex ℝ i,?_⟩
  rintro x hx y hy ⟨a,b,ha,hb,hab,he⟩
  have h0 (j : Ix n) (h : i ≠ j) : x j = 0 := by
    have eq := congrFun he j
    simp [unitAt,h] at eq
    have hn := mul_nonneg hb.le (hy.1 j)
    have hw : a*x j ≤ 0 := by linarith
    exact le_antisymm (nonpos_of_mul_nonpos_right hw ha) (hx.1 j)
  ext j
  by_cases h : i = j
  · subst j
    simp only [unitAt,if_true]
    rw [← hx.2]
    exact (sum_eq_single i (fun j _ h => h0 j (Ne.symm h)) (by simp)).symm
  simp [unitAt,h,h0 j h]

lemma vExtreme (a : Pair n) : v a ∈ (P n).extremePoints ℝ := by
  rw [P,extremePoints_prod]
  exact ⟨unitExtreme _,unitExtreme _⟩

lemma inside (a : Pair n) : v a ∈ Q n ↔ good a := by
  constructor
  · intro h
    rcases a with ⟨_|i,_|j⟩
    · exact Or.inl rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    by_cases e : i = j
    · simp [good,e]
    have := h.2 i j e
    norm_num [v,unitAt] at this
  intro h
  refine ⟨(vExtreme a).1,?_⟩
  intro i j hij
  change (if a.1 = some i then (1:ℝ) else 0) + (if a.2 = some j then 1 else 0) ≤ 3/2
  split_ifs with hi hj
  · simp [good,hi,hj,hij] at h
  all_goals norm_num

lemma shared (n : ℕ) : common n = kept n := by
  unfold common
  rw [nested n _ _ (fun _ hx => hx.1)]
  ext x
  constructor
  · rintro ⟨h,h'⟩
    rw [prodHull] at h'
    obtain ⟨a,rfl⟩ := extremePoints_convexHull_subset h'
    exact ⟨a,(inside a).mp h,rfl⟩
  rintro ⟨a,h,rfl⟩
  exact ⟨(inside a).mpr h,vExtreme a⟩

lemma convexQ (n : ℕ) : Convex ℝ (Q n) := by
  intro x hx y hy a b ha hb he
  refine ⟨((convex_stdSimplex ℝ _).prod (convex_stdSimplex ℝ _)) hx.1 hy.1 ha hb he,?_⟩
  intro i j hij
  simp only [Prod.fst_add,Prod.smul_fst,Prod.snd_add,Prod.smul_snd,Pi.add_apply,
    Pi.smul_apply,smul_eq_mul]
  linarith [mul_le_mul_of_nonneg_left (hx.2 i j hij) ha,
    mul_le_mul_of_nonneg_left (hy.2 i j hij) hb]

lemma genQ (n : ℕ) : gen n ⊆ Q n := by
  rintro x (⟨a,h,rfl⟩ | ⟨⟨a,b⟩,h,rfl⟩)
  · exact (inside a).mpr h
  change a ≠ b at h
  have hv : mid a b ∈ P n := by
    unfold mid
    rw [smul_add]
    exact ((convex_stdSimplex ℝ _).prod (convex_stdSimplex ℝ _))
      (vExtreme a).1 (vExtreme b).1 (by norm_num) (by norm_num) (by norm_num)
  refine ⟨hv,?_⟩
  intro i j _
  simp only [mid,v,Prod.smul_fst,Prod.fst_add,Prod.smul_snd,Prod.snd_add,Pi.smul_apply,
    Pi.add_apply,smul_eq_mul,unitAt]
  split_ifs with hi hi' hj hj' <;> try norm_num
  exact h (Prod.ext (hi.trans hi'.symm) (hj.trans hj'.symm))

lemma finiteGen (n : ℕ) : (gen n).Finite :=
  (Set.toFinite _).image v |>.union ((Set.toFinite _).image _)

lemma decompose (x : Side n) :
    (∑ i, x i • unitAt i : Side n) = x := by
  ext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,unitAt,mul_ite,mul_one,mul_zero,
    sum_ite_eq',mem_univ,if_true]

lemma splitVal (L : Space n →ₗ[ℝ] ℝ) (x y : Side n) :
    L (x,y) = (∑ i, x i * L (unitAt i,0)) + ∑ j, y j * L (0,unitAt j) := by
  have hx : (∑ i, x i • ((unitAt i,0) : Space n)) = (x,0) := by
    apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      smul_zero,sum_const_zero,decompose]
  have hy : (∑ j, y j • ((0,unitAt j) : Space n)) = (0,y) := by
    apply Prod.ext <;> simp only [Prod.fst_sum,Prod.snd_sum,Prod.smul_fst,Prod.smul_snd,
      smul_zero,sum_const_zero,decompose]
  rw [show (x,y) = ((x,0) : Space n) + (0,y) by simp,← hx,← hy]
  simp only [map_add,map_sum,map_smul,smul_eq_mul]

lemma weighted (x : Side n) (hx : x ∈ stdSimplex ℝ (Ix n)) (a : Ix n → ℝ)
    (i : Ix n) (D : ℝ) (h : ∀ j, j ≠ i → a j ≤ a i - D) :
    ∑ j, x j * a j ≤ a i - (1 - x i) * D := by
  calc
    _ ≤ ∑ j, x j * (a i - D + if j = i then D else 0) := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (hx.1 j)
      by_cases e : j = i
      · simp [e]
      simp [e,h j e]
    _ = _ := by
      simp only [mul_add,sum_add_distrib,← sum_mul,hx.2,one_mul,mul_ite,mul_zero,
        sum_ite_eq',mem_univ,if_true]
      ring


lemma support (x y : Side n) (hz : (x,y) ∈ Q n)
    (L : Space n →ₗ[ℝ] ℝ) (c : ℝ) (hl : ∀ z ∈ gen n, L z ≤ c) :
    L (x,y) ≤ c := by
  by_contra! bad
  have hex : ∃ a : Pair n, c < L (v a) := by
    by_contra! h
    have hx := hz.1
    rw [prodHull] at hx
    have hs : Set.range (v (n := n)) ⊆ {z | L z ≤ c} := by
      rintro _ ⟨a,rfl⟩
      exact h a
    exact bad.not_ge (convexHull_min hs (convex_halfSpace_le L.isLinear c) hx)
  obtain ⟨⟨i,j⟩,hc⟩ := hex
  have notGood : ¬good (i,j) :=
    fun h => hc.not_ge (hl _ (Or.inl ⟨(i,j),h,rfl⟩))
  have hcut : x i + y j ≤ 3/2 := by
    cases i <;> cases j <;> simp [good] at notGood
    exact hz.2 _ _ notGood
  let a := fun i => L (unitAt i,0)
  let b := fun j => L (0,unitAt j)
  have val (s t : Ix n) : L (v (s,t)) = a s + b t := by
    unfold a b
    rw [← map_add]
    simp [v]
  have hh (s t : Ix n) (hne : (s,t) ≠ (i,j)) :
      a s + b t + (a i + b j) ≤ 2*c := by
    have ht := hl (mid (s,t) (i,j)) (Or.inr ⟨((s,t),(i,j)),hne,rfl⟩)
    rw [mid,map_smul,map_add,smul_eq_mul,val,val] at ht
    linarith
  let D := 2*(a i+b j-c)
  have h1 := weighted x hz.1.1 a i D (by
    intro s h
    have := hh s j (fun e => h (congrArg Prod.fst e))
    unfold D
    linarith)
  have h2 := weighted y hz.1.2 b j D (by
    intro t h
    have := hh i t (fun e => h (congrArg Prod.snd e))
    unfold D
    linarith)
  rw [val] at hc
  have hD : 0 ≤ D := by unfold D; linarith
  have h3 := mul_le_mul_of_nonneg_right hcut hD
  have h4 : L (x,y) ≤ a i - (1-x i)*D + (b j - (1-y j)*D) := by
    rw [splitVal]
    exact add_le_add h1 h2
  have hd : D = 2*(a i+b j-c) := rfl
  linarith only [h3,h4,hd,bad]

lemma clippedHull (n : ℕ) : Q n = convexHull ℝ (gen n) := by
  refine Set.Subset.antisymm ?_ (convexHull_min (genQ n) (convexQ n))
  rintro ⟨x,y⟩ hx
  by_contra hh
  obtain ⟨L,c,hl,hc⟩ := geometric_hahn_banach_closed_point (convex_convexHull ℝ _)
    ((finiteGen n).isClosed_convexHull ℝ) hh
  exact hc.not_ge (support x y hx L.toLinearMap c
    (fun z hz => (hl z (subset_convexHull ℝ _ hz)).le))


noncomputable def base (n : ℕ) : Space n := v (none,none)
noncomputable def arm (i : Fin n) (b : Bool) : Space n :=
  if b then v (some i,none) else v (none,some i)

lemma base_in (n : ℕ) : base n ∈ kept n :=
  ⟨(none,none),Or.inl rfl,rfl⟩

lemma arm_in (i : Fin n) (b : Bool) : arm i b ∈ kept n := by
  cases b
  · exact ⟨(none,some i),Or.inl rfl,rfl⟩
  exact ⟨(some i,none),Or.inr (Or.inl rfl),rfl⟩

noncomputable def readout (s : Fin n → Bool) : Space n →ₗ[ℝ] ℝ where
  toFun z := ∑ i : Fin n, if s i then z.1 (some i) else z.2 (some i)
  map_add' x y := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    cases e : s i <;> simp
  map_smul' c x := by
    simp only [RingHom.id_apply,smul_eq_mul,mul_sum]
    apply sum_congr rfl
    intro i _
    cases e : s i <;> simp

lemma read_base (s : Fin n → Bool) : readout s (base n) = 0 := by
  simp [readout,base,v,unitAt]

lemma read_arm (s : Fin n → Bool) (i : Fin n) : readout s (arm i (s i)) = 1 := by
  change (∑ j : Fin n, if s j then (arm i (s i)).1 (some j) else
    (arm i (s i)).2 (some j)) = 1
  rw [sum_eq_single i]
  · cases h : s i <;> simp [arm,v,unitAt]
  · intro j _ h
    cases e : s i <;> simp [arm,v,unitAt,Ne.symm h]
  simp

lemma read_kept (s : Fin n → Bool) : kept n ⊆ {x | readout s x ≤ 1} := by
  rintro _ ⟨⟨a,b⟩,h,rfl⟩
  change good (a,b) at h
  cases a with
  | none =>
    cases b with
    | none => exact (read_base s).le.trans zero_le_one
    | some i =>
      change (∑ j : Fin n, if s j then unitAt none (some j) else unitAt (some i) (some j)) ≤ 1
      rw [sum_eq_single i]
      · cases e : s i <;> simp [unitAt]
      · intro j _ h
        simp [unitAt,Ne.symm h]
      simp
  | some i =>
    change (∑ j : Fin n, if s j then unitAt (some i) (some j) else unitAt b (some j)) ≤ 1
    rw [sum_eq_single i]
    · simp only [unitAt]
      split_ifs <;> norm_num
    · intro j _ hj
      have hb : b ≠ some j := by
        intro he
        simp [good,he,Ne.symm hj] at h
      simp [unitAt,hb,Ne.symm hj]
    simp

noncomputable def witness (s : Fin n → Bool) : Space n :=
  (2*(n:ℝ)-1)⁻¹ • ((2:ℝ) • ∑ i, arm i (s i) - base n)

lemma posD (hn : 1 ≤ n) : 0 < 2*(n:ℝ)-1 := by
  have : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  linarith

lemma outside (hn : 1 ≤ n) (s : Fin n → Bool) :
    witness s ∉ convexHull ℝ (kept n) := by
  intro h
  have hi : readout s (witness s) ≤ 1 :=
    convexHull_min (read_kept s) (convex_halfSpace_le (readout s).isLinear 1) h
  simp only [witness,map_smul,map_sub,map_sum,read_arm,read_base,sub_zero,
    smul_eq_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one] at hi
  have := (inv_mul_le_iff₀ (posD hn)).mp hi
  linarith


lemma apart (hn : 1 ≤ n) (L : Space n →ₗ[ℝ] ℝ) (c : ℝ)
    (h : ∀ z ∈ kept n, L z ≤ c)
    (s t : Fin n → Bool) (hs : c < L (witness s)) (ht : c < L (witness t)) : s = t := by
  by_contra ne
  obtain ⟨i,hi⟩ := Function.ne_iff.mp ne
  have e : arm i (s i) + arm i (t i) = v (some i,some i) + base n := by
    cases a : s i <;> cases b : t i <;> simp [a,b] at hi
    all_goals simp [arm,base,v,Prod.mk_add_mk,add_comm]
  have hsum :
      (∑ j, L (arm j (s j))) + (∑ j, L (arm j (t j))) ≤
        ∑ j : Fin n, (2*c - if j = i then c - L (base n) else 0) := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro j _
    by_cases he : j = i
    · subst j
      rw [if_pos rfl,← map_add,e,map_add]
      have hv : v (some i,some i) ∈ kept n :=
        ⟨(some i,some i),Or.inr (Or.inr rfl),rfl⟩
      linarith [h _ hv]
    rw [if_neg he]
    linarith [h _ (arm_in j (s j)),h _ (arm_in j (t j))]
  simp only [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    sum_ite_eq',mem_univ,if_true] at hsum
  simp only [witness,map_smul,map_sub,map_sum,smul_eq_mul] at hs ht
  have hs' := (lt_inv_mul_iff₀ (posD hn)).mp hs
  have ht' := (lt_inv_mul_iff₀ (posD hn)).mp ht
  linarith

lemma many (hn : 1 ≤ n) (k : ℕ) (L : Fin k → Space n →ₗ[ℝ] ℝ) (b : Fin k → ℝ)
    (h : convexHull ℝ (kept n) = {x | ∀ j, L j x ≤ b j}) : 2 ^ n ≤ k := by
  have valid (j : Fin k) (z : Space n) (hz : z ∈ kept n) : L j z ≤ b j := by
    have hy := subset_convexHull ℝ _ hz
    rw [h] at hy
    exact hy j
  have pick (s : Fin n → Bool) : ∃ j, b j < L j (witness s) := by
    by_contra! hall
    exact outside hn s (by rw [h]; exact hall)
  choose a ha using pick
  have hinj : Function.Injective a := by
    intro s t he
    apply apart hn (L (a t)) (b (a t)) (valid (a t)) s t _ (ha t)
    rw [← he]
    exact ha s
  simpa using Fintype.card_le_of_injective a hinj

end Clips

theorem OMA.solution : type_of% @OMA.S_mo_332406.main := by
  refine ⟨Clips.nested,?_⟩
  intro m hm
  refine ⟨Clips.prodHull m,Clips.clippedHull m,fun _ hx => hx.1,?_,Clips.shared m,?_⟩
  · rw [Clips.shared]
    exact ⟨_,Clips.base_in m⟩
  rw [Clips.shared]
  exact Clips.many hm

