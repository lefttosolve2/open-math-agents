import OMAStatements.S_mo_195557
-- Credit: @hooplajoop (thanking @seionwon for formalizing the problem statement and proof strategy)

namespace MO195557

open OMA.S_mo_195557
open Filter Topology Set

/-! ### Part 1: Free resistance exhaustion by word balls (Clause 1) -/

open Classical in
lemma ball_step {G : Type} [Group G] (S : Finset G) (r : ℕ) :
    ball S (r + 1) = ball S r ∪ (ball S r).biUnion (fun x => S.image (x * ·)) := by
  simp only [ball]

lemma ball_mono {G : Type} [Group G] (S : Finset G) : Monotone (ball S) := by
  classical
  apply monotone_nat_of_le_succ
  intro r
  rw [ball_step]
  exact Finset.subset_union_left

lemma one_mem_ball {G : Type} [Group G] (S : Finset G) (r : ℕ) : (1 : G) ∈ ball S r := by
  have h0 : (1 : G) ∈ ball S 0 := by
    classical
    simp [ball]
  exact ball_mono S (Nat.zero_le r) h0

lemma mem_ball_one {G : Type} [Group G] {S : Finset G} {s : G} (hs : s ∈ S) :
    s ∈ ball S 1 := by
  classical
  rw [ball_step]
  refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨1, one_mem_ball S 0, ?_⟩)
  exact Finset.mem_image.mpr ⟨s, hs, one_mul s⟩

lemma fits_mono {G : Type} {f : Current G} {B1 B2 : Finset G}
    (hf : fits f B1) (hsub : B1 ⊆ B2) : fits f B2 :=
  fun e he => ⟨hsub (hf e he).1, hsub (hf e he).2⟩

lemma exists_ball_fits {G : Type} [Group G] {S : Finset G} (hmark : marking S) (f : Current G) :
    ∃ R : ℕ, fits f (ball S R) := by
  classical
  have h1 : ∀ x : G, ∃ r : ℕ, x ∈ ball S r := hmark.2.2
  choose rad hrad using h1
  let R : ℕ := f.support.sup (fun e => max (rad e.1) (rad e.2))
  refine ⟨R, fun e he => ?_⟩
  have hle : max (rad e.1) (rad e.2) ≤ R := Finset.le_sup (f := fun e => max (rad e.1) (rad e.2)) he
  exact ⟨ball_mono S ((le_max_left _ _).trans hle) (hrad e.1),
    ball_mono S ((le_max_right _ _).trans hle) (hrad e.2)⟩

lemma energy_nonneg {G : Type} (f : Current G) : 0 ≤ energy f := by
  unfold energy
  apply div_nonneg _ (by norm_num)
  exact Finsupp.sum_nonneg fun _ _ => sq_nonneg _

lemma energies_bddBelow {G : Type} [Group G] (S : Finset G) (x y : G) (allow : Current G → Prop) :
    BddBelow (energies S x y allow) :=
  ⟨0, by rintro _ ⟨f, _, _, rfl⟩; exact energy_nonneg f⟩

lemma freeR_le_energy {G : Type} [Group G] {S : Finset G} {x y : G} {f : Current G}
    (hf : unitFlow S x y f) : freeR S x y ≤ energy f :=
  csInf_le (energies_bddBelow S x y _) ⟨f, hf, trivial, rfl⟩

lemma clause1 (G : Type) [Group G] (S : Finset G) (x y : G)
    (hmark : marking S) (hex : ∃ f, unitFlow S x y f) :
    Tendsto (finiteR S x y) atTop (𝓝 (freeR S x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  have hne_free : (energies S x y (fun _ => True)).Nonempty := by
    rcases hex with ⟨f0, hf0⟩
    exact ⟨energy f0, f0, hf0, trivial, rfl⟩
  have hlt : freeR S x y < freeR S x y + ε / 2 := by linarith
  obtain ⟨t, ⟨f, hf, _, rfl⟩, hft⟩ := exists_lt_of_csInf_lt hne_free hlt
  obtain ⟨R, hR⟩ := exists_ball_fits hmark f
  refine ⟨R, fun r hr => ?_⟩
  have hfr : fits f (ball S r) := fits_mono hR (ball_mono S hr)
  have hne_r : (energies S x y (fun g => fits g (ball S r))).Nonempty :=
    ⟨energy f, f, hf, hfr, rfl⟩
  have hge : freeR S x y ≤ finiteR S x y r :=
    csInf_le_csInf (energies_bddBelow S x y _) hne_r (by
      rintro _ ⟨g, hg, _, rfl⟩; exact ⟨g, hg, trivial, rfl⟩)
  have hle : finiteR S x y r ≤ energy f :=
    csInf_le (energies_bddBelow S x y _) ⟨f, hf, hfr, rfl⟩
  rw [Real.dist_eq, abs_of_nonneg (by linarith)]
  linarith

/-! ### Part 2: Cut-edge lemma (`finiteR S 1 s r = 1` when `ball S r` has girth `> 2r + 1`) -/

lemma single_edge_flow {G : Type} [Group G] {S : Finset G} {s : G}
    (hmark : marking S) (hs : s ∈ S) :
    ∃ f : Current G, unitFlow S 1 s f ∧
      (∀ r : ℕ, 1 ≤ r → fits f (ball S r)) ∧
      energy f = 1 := by
  classical
  have hs_ne : s ≠ 1 := fun h => hmark.1 (h ▸ hs)
  have hs_inv : s⁻¹ ∈ S := hmark.2.1 s hs
  let f : Current G := Finsupp.single (1, s) (1 : ℝ) + Finsupp.single (s, 1) (-1 : ℝ)
  have hf_apply : ∀ a b : G,
      f (a, b) = (if (a, b) = (1, s) then (1 : ℝ) else 0) +
        (if (a, b) = (s, 1) then (-1 : ℝ) else 0) := by
    intro a b
    simp [f, Finsupp.single_apply, eq_comm]
    split_ifs <;> ring
  have hsupp : f.support = {(1, s), (s, 1)} := by
    ext ⟨a, b⟩
    simp only [Finsupp.mem_support_iff, Finset.mem_insert, Finset.mem_singleton, hf_apply]
    constructor
    · intro h
      by_contra hnot
      push Not at hnot
      rw [if_neg hnot.1, if_neg hnot.2] at h
      norm_num at h
    · rintro (h | h)
      · rw [h, if_pos rfl]
        have hne : ((1 : G), s) ≠ (s, (1 : G)) := fun he => hs_ne (congrArg Prod.fst he).symm
        rw [if_neg hne]; norm_num
      · rw [h, if_pos rfl]
        have hne : (s, (1 : G)) ≠ ((1 : G), s) := fun he => hs_ne (congrArg Prod.fst he)
        rw [if_neg hne]; norm_num
  have hne_pair : ((1 : G), s) ≠ (s, (1 : G)) := fun he => hs_ne (congrArg Prod.fst he).symm
  have hflow : unitFlow S 1 s f := by
    refine ⟨?_, ?_, ?_⟩
    · intro a b
      rw [hf_apply a b, hf_apply b a]
      by_cases h1 : (a, b) = (1, s)
      · have h2 : (b, a) = (s, 1) := by rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩; rfl
        have h3 : (a, b) ≠ (s, 1) := h1 ▸ hne_pair
        have h4 : (b, a) ≠ (1, s) := h2 ▸ hne_pair.symm
        rw [if_pos h1, if_neg h3, if_neg h4, if_pos h2]; ring
      · by_cases h2 : (a, b) = (s, 1)
        · have h3 : (b, a) = (1, s) := by rcases Prod.mk.inj h2 with ⟨rfl, rfl⟩; rfl
          have h4 : (b, a) ≠ (s, 1) := h3 ▸ hne_pair
          rw [if_neg h1, if_pos h2, if_pos h3, if_neg h4]; ring
        · have h3 : (b, a) ≠ (1, s) := fun he => h2 (by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; rfl)
          have h4 : (b, a) ≠ (s, 1) := fun he => h1 (by rcases Prod.mk.inj he with ⟨rfl, rfl⟩; rfl)
          rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]; ring
    · intro e he
      rw [hsupp] at he
      rcases Finset.mem_insert.mp he with rfl | he'
      · simpa using hs
      · rw [Finset.mem_singleton.mp he']; simpa using hs_inv
    · intro v
      unfold net
      rw [Finsupp.sum, hsupp, Finset.sum_pair hne_pair]
      rw [hf_apply 1 s, hf_apply s 1, if_pos rfl, if_neg hne_pair, if_neg hne_pair.symm, if_pos rfl]
      simp only [add_zero, zero_add]
      by_cases hv1 : v = 1
      · subst hv1; simp [hs_ne, hs_ne.symm]
      · by_cases hvs : v = s
        · subst hvs; simp [hs_ne, hs_ne.symm]
        · simp [hv1, hvs, Ne.symm hv1, Ne.symm hvs]
  have hfits : ∀ r : ℕ, 1 ≤ r → fits f (ball S r) := by
    intro r hr e he
    rw [hsupp] at he
    have h1 : (1 : G) ∈ ball S r := one_mem_ball S r
    have hs_b : s ∈ ball S r := ball_mono S hr (mem_ball_one hs)
    rcases Finset.mem_insert.mp he with rfl | he'
    · exact ⟨h1, hs_b⟩
    · rw [Finset.mem_singleton.mp he']; exact ⟨hs_b, h1⟩
  have henergy : energy f = 1 := by
    unfold energy
    rw [Finsupp.sum, hsupp, Finset.sum_pair hne_pair]
    rw [hf_apply 1 s, hf_apply s 1, if_pos rfl, if_neg hne_pair, if_neg hne_pair.symm, if_pos rfl]
    norm_num
  exact ⟨f, hflow, hfits, henergy⟩

/-- Cut lemma: if `U ⊆ ball S r` contains `1`, excludes `s`, and `(1, s)` is the unique directed
Cayley edge inside `ball S r` exiting `U`, then `finiteR S 1 s r = 1`. -/
lemma finiteR_eq_one_of_bridge_cut {G : Type} [Group G] {S : Finset G} {s : G} {r : ℕ}
    (hmark : marking S) (hs : s ∈ S) (hr : 1 ≤ r) (U : Finset G)
    (_hU_sub : U ⊆ ball S r) (h1U : (1 : G) ∈ U) (hsU : s ∉ U)
    (hbridge : ∀ u v : G, u ∈ U → v ∈ ball S r → v ∉ U → u⁻¹ * v ∈ S → u = 1 ∧ v = s) :
    finiteR S 1 s r = 1 := by
  classical
  obtain ⟨f0, hf0, hf0_fits, hf0_en⟩ := single_edge_flow hmark hs
  have hne : (energies S 1 s (fun f => fits f (ball S r))).Nonempty :=
    ⟨1, f0, hf0, hf0_fits r hr, hf0_en⟩
  apply le_antisymm
  · exact csInf_le (energies_bddBelow S 1 s _) ⟨f0, hf0, hf0_fits r hr, hf0_en⟩
  · apply le_csInf hne
    rintro _ ⟨f, hf, hfits, rfl⟩
    -- Sum `net f u` over `u ∈ U`
    have hsum_lhs : ∑ u ∈ U, net f u = 1 := by
      have hnet : ∀ u ∈ U, net f u = if u = 1 then 1 else 0 := by
        intro u hu
        rw [hf.2.2 u]
        have hus : u ≠ s := fun h => hsU (h ▸ hu)
        simp [hus]
      rw [Finset.sum_congr rfl hnet, Finset.sum_ite_eq' U (1 : G), if_pos h1U]
    have hsum_rhs : ∑ u ∈ U, net f u = f (1, s) := by
      -- Expand ∑ u ∈ U, ∑ e ∈ f.support, if e.1 = u then f e else 0
      have hswap : ∑ u ∈ U, net f u = ∑ e ∈ f.support, if e.1 ∈ U then f e else 0 := by
        unfold net
        simp only [Finsupp.sum]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro e _
        have heq : (∑ u ∈ U, if e.1 = u then f e else 0) = if e.1 ∈ U then f e else 0 := by
          rw [Finset.sum_ite_eq U e.1]
        exact heq
      rw [hswap]
      -- Split f.support into internal (e.1 ∈ U ∧ e.2 ∈ U) and crossing (e.1 ∈ U ∧ e.2 ∉ U)
      let Sint : Finset (G × G) := f.support.filter (fun e => e.1 ∈ U ∧ e.2 ∈ U)
      let Scross : Finset (G × G) := f.support.filter (fun e => e.1 ∈ U ∧ e.2 ∉ U)
      have hsplit : (∑ e ∈ f.support, if e.1 ∈ U then f e else 0) =
          (∑ e ∈ Sint, f e) + (∑ e ∈ Scross, f e) := by
        rw [← Finset.sum_filter (p := fun e : G × G => e.1 ∈ U)]
        have hdisj : Disjoint Sint Scross := by
          rw [Finset.disjoint_left]
          intro e he1 he2
          exact (Finset.mem_filter.mp he2).2.2 (Finset.mem_filter.mp he1).2.2
        rw [← Finset.sum_union hdisj]
        congr 1
        ext e
        simp only [Sint, Scross, Finset.mem_union, Finset.mem_filter]
        tauto
      rw [hsplit]
      -- Internal sum vanishes by antisymmetry f (a, b) = - f (b, a)
      have hint_zero : ∑ e ∈ Sint, f e = 0 := by
        have hneg : ∑ e ∈ Sint, f e = - ∑ e ∈ Sint, f e := by
          have hbij : ∑ e ∈ Sint, f e = ∑ e ∈ Sint, f (e.2, e.1) := by
            refine Finset.sum_nbij (fun e => (e.2, e.1)) ?_ ?_ ?_ (fun _ _ => rfl)
            · intro e he
              simp only [Sint, Finset.mem_filter, Finsupp.mem_support_iff] at he ⊢
              refine ⟨?_, he.2.2, he.2.1⟩
              rw [hf.1 e.2 e.1]; exact neg_ne_zero.mpr he.1
            · intro e1 _ e2 _ h
              exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
            · intro e he
              refine ⟨(e.2, e.1), ?_, rfl⟩
              simp only [Sint, Finset.mem_coe, Finset.mem_filter, Finsupp.mem_support_iff] at he ⊢
              refine ⟨?_, he.2.2, he.2.1⟩
              rw [hf.1 e.2 e.1]; exact neg_ne_zero.mpr he.1
          conv_lhs => rw [hbij]
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro e _
          rw [hf.1 e.2 e.1]
        linarith
      -- Crossing set is ⊆ {(1, s)}
      have hcross_sub : Scross ⊆ {(1, s)} := by
        intro e he
        simp only [Scross, Finset.mem_filter] at he
        have he_edge : e.1⁻¹ * e.2 ∈ S := hf.2.1 e he.1
        have he_ball : e.2 ∈ ball S r := (hfits e he.1).2
        obtain ⟨h1, h2⟩ := hbridge e.1 e.2 he.2.1 he_ball he.2.2 he_edge
        rw [Finset.mem_singleton]
        exact Prod.ext h1 h2
      have hcross_val : ∑ e ∈ Scross, f e = f (1, s) := by
        by_cases hmem : ((1 : G), s) ∈ Scross
        · have heq : Scross = {(1, s)} :=
            Finset.Subset.antisymm hcross_sub (Finset.singleton_subset_iff.mpr hmem)
          rw [heq, Finset.sum_singleton]
        · have hempty : Scross = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro e he
            exact hmem (Finset.mem_singleton.mp (hcross_sub he) ▸ he)
          rw [hempty, Finset.sum_empty]
          by_contra hf_ne
          have hsupp_in : ((1 : G), s) ∈ f.support := Finsupp.mem_support_iff.mpr (Ne.symm hf_ne)
          exact hmem (Finset.mem_filter.mpr ⟨hsupp_in, h1U, hsU⟩)
      rw [hint_zero, zero_add, hcross_val]
    have hf1s : f (1, s) = 1 := hsum_rhs.symm.trans hsum_lhs
    have hfs1 : f (s, 1) = -1 := by rw [hf.1 s 1, hf1s]
    have hne_pair : ((1 : G), s) ≠ (s, (1 : G)) := fun he =>
      (fun h : s = 1 => hmark.1 (h ▸ hs)) (congrArg Prod.fst he).symm
    have hsub_supp : ({(1, s), (s, 1)} : Finset (G × G)) ⊆ f.support := by
      intro e he
      rcases Finset.mem_insert.mp he with rfl | he'
      · exact Finsupp.mem_support_iff.mpr (by rw [hf1s]; norm_num)
      · rw [Finset.mem_singleton.mp he']
        exact Finsupp.mem_support_iff.mpr (by rw [hfs1]; norm_num)
    unfold energy
    have hsum_ge : 2 ≤ ∑ e ∈ f.support, (f e) ^ 2 := by
      calc (2 : ℝ) = (f (1, s)) ^ 2 + (f (s, 1)) ^ 2 := by rw [hf1s, hfs1]; norm_num
        _ = ∑ e ∈ ({(1, s), (s, 1)} : Finset (G × G)), (f e) ^ 2 :=
            (Finset.sum_pair (f := fun e => (f e) ^ 2) hne_pair).symm
        _ ≤ ∑ e ∈ f.support, (f e) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_supp (fun _ _ _ => sq_nonneg _)
    change 1 ≤ (∑ e ∈ f.support, (f e) ^ 2) / 2
    linarith

/-! ### Part 3: Free-word reduction & girth condition → bridge cut -/

/-- A list of generators in `S` is reduced if no two adjacent entries are inverses. -/
def IsReduced {G : Type} [Group G] : List G → Prop
  | [] => True
  | [_] => True
  | a :: b :: l => a * b ≠ 1 ∧ IsReduced (b :: l)

/-- Reduce a word by repeatedly canceling adjacent inverse pairs. -/
noncomputable def reduceStep {G : Type} [Group G] (a : G) : List G → List G
  | [] => [a]
  | b :: l => by
    classical
    exact if a * b = 1 then l else a :: b :: l

noncomputable def reduceWord {G : Type} [Group G] : List G → List G
  | [] => []
  | a :: l => reduceStep a (reduceWord l)

lemma reduceStep_prod {G : Type} [Group G] (a : G) (l : List G) :
    (reduceStep a l).prod = a * l.prod := by
  classical
  cases l with
  | nil => simp [reduceStep]
  | cons b l =>
    simp only [reduceStep]
    split_ifs with h
    · rw [List.prod_cons, ← mul_assoc, h, one_mul]
    · simp [List.prod_cons]

lemma reduceWord_prod {G : Type} [Group G] (l : List G) :
    (reduceWord l).prod = l.prod := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [reduceWord, reduceStep_prod, ih]

lemma reduceStep_length {G : Type} [Group G] (a : G) (l : List G) :
    (reduceStep a l).length ≤ l.length + 1 := by
  classical
  cases l with
  | nil => simp [reduceStep]
  | cons b l =>
    simp only [reduceStep]
    split_ifs <;> (simp; try omega)

lemma reduceWord_length {G : Type} [Group G] (l : List G) :
    (reduceWord l).length ≤ l.length := by
  induction l with
  | nil => simp [reduceWord]
  | cons a l ih =>
    simp only [reduceWord]
    exact (reduceStep_length a _).trans (by simp; omega)

lemma reduceStep_reduced {G : Type} [Group G] (a : G) {l : List G} (hl : IsReduced l) :
    IsReduced (reduceStep a l) := by
  classical
  cases l with
  | nil => simp [reduceStep, IsReduced]
  | cons b l =>
    simp only [reduceStep]
    split_ifs with h
    · cases l with
      | nil => trivial
      | cons c l' => exact hl.2
    · exact ⟨h, hl⟩

lemma reduceWord_reduced {G : Type} [Group G] (l : List G) : IsReduced (reduceWord l) := by
  induction l with
  | nil => trivial
  | cons a l ih => exact reduceStep_reduced a ih

lemma reduceStep_mem {G : Type} [Group G] {S : Finset G} {a : G} {l : List G}
    (ha : a ∈ S) (hl : ∀ x ∈ l, x ∈ S) : ∀ x ∈ reduceStep a l, x ∈ S := by
  classical
  cases l with
  | nil =>
    intro x hx
    simp only [reduceStep, List.mem_singleton] at hx
    exact hx ▸ ha
  | cons b l =>
    simp only [reduceStep]
    split_ifs with h
    · intro x hx; exact hl x (List.mem_cons_of_mem b hx)
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact ha
      · exact hl x hx'

lemma reduceWord_mem {G : Type} [Group G] {S : Finset G} {l : List G}
    (hl : ∀ x ∈ l, x ∈ S) : ∀ x ∈ reduceWord l, x ∈ S := by
  induction l with
  | nil => intro _ hx; cases hx
  | cons a l ih =>
    exact reduceStep_mem (hl a (by simp)) (ih fun x hx => hl x (by simp [hx]))

lemma mem_ball_iff_word {G : Type} [Group G] (S : Finset G) (r : ℕ) (x : G) :
    x ∈ ball S r ↔ ∃ l : List G, l.length ≤ r ∧ (∀ t ∈ l, t ∈ S) ∧ l.prod = x := by
  classical
  induction r generalizing x with
  | zero =>
    have h0 : ball S 0 = {1} := by classical simp [ball]
    rw [h0, Finset.mem_singleton]
    constructor
    · rintro rfl; exact ⟨[], le_rfl, by simp, rfl⟩
    · rintro ⟨l, hl, _, rfl⟩
      cases l with
      | nil => rfl
      | cons _ _ => simp at hl
  | succ r ih =>
    rw [ball_step, Finset.mem_union, Finset.mem_biUnion]
    constructor
    · rintro (hx | ⟨y, hy, hxy⟩)
      · obtain ⟨l, hlen, hmem, hprod⟩ := (ih x).mp hx
        exact ⟨l, hlen.trans (Nat.le_succ r), hmem, hprod⟩
      · obtain ⟨t, htS, rfl⟩ := Finset.mem_image.mp hxy
        obtain ⟨l, hlen, hmem, hprod⟩ := (ih y).mp hy
        refine ⟨l ++ [t], by simp; omega, ?_, by simp [hprod]⟩
        intro z hz
        rcases List.mem_append.mp hz with hz1 | hz2
        · exact hmem z hz1
        · exact (List.mem_singleton.mp hz2) ▸ htS
    · rintro ⟨l, hlen, hmem, rfl⟩
      by_cases hlr : l.length ≤ r
      · exact Or.inl ((ih l.prod).mpr ⟨l, hlr, hmem, rfl⟩)
      · have hne : l ≠ [] := by intro h; subst h; simp at hlr
        let init := l.dropLast
        let last := l.getLast hne
        have hl_eq : init ++ [last] = l := List.dropLast_append_getLast hne
        rw [← hl_eq] at hlen hmem ⊢
        refine Or.inr ⟨init.prod, (ih init.prod).mpr ⟨init, by simp at hlen; omega,
          fun z hz => hmem z (by simp [hz]), rfl⟩, ?_⟩
        exact Finset.mem_image.mpr ⟨last, hmem last (by simp), by simp⟩

lemma isReduced_append_singleton_or_drop {G : Type} [Group G] {w : List G} (hw : IsReduced w)
    (t : G) :
    (IsReduced (w ++ [t]) ∧ (w ++ [t]).prod = w.prod * t) ∨
    (∃ w' last, w = w' ++ [last] ∧ last * t = 1 ∧ IsReduced w' ∧ w'.prod = w.prod * t) := by
  induction w with
  | nil => exact Or.inl ⟨trivial, by simp⟩
  | cons a l ih =>
    cases l with
    | nil =>
      by_cases hat : a * t = 1
      · exact Or.inr ⟨[], a, rfl, hat, trivial, by simp [hat]⟩
      · exact Or.inl ⟨⟨hat, trivial⟩, by simp⟩
    | cons b l' =>
      rcases ih hw.2 with ⟨hred, _⟩ | ⟨w', last, hl_eq, hlt, hw'red, _⟩
      · exact Or.inl ⟨⟨hw.1, hred⟩, by simp [mul_assoc]⟩
      · refine Or.inr ⟨a :: w', last, ?_, hlt, ?_, ?_⟩
        · simp [hl_eq]
        · cases w' with
          | nil => trivial
          | cons c w'' =>
            have hbc : b = c := by
              have := congrArg List.head? hl_eq
              simpa using this
            exact ⟨hbc ▸ hw.1, hw'red⟩
        · rw [hl_eq]; simp [mul_assoc, hlt]

lemma invWord_prod {G : Type} [Group G] (l : List G) :
    (l.reverse.map (·⁻¹)).prod = l.prod⁻¹ := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, List.prod_cons, mul_inv_rev, ih]

/-- If every nonempty reduced word in `S` of length `≤ 2 * r + 1` has product `≠ 1`, then
`finiteR S 1 s r = 1` for every `s ∈ S` (when `r ≥ 1`). -/
lemma finiteR_eq_one_of_girth {G : Type} [Group G] {S : Finset G} {s : G} {r : ℕ}
    (hmark : marking S) (hs : s ∈ S) (hr : 1 ≤ r)
    (hgirth : ∀ l : List G, l ≠ [] → l.length ≤ 2 * r + 1 → (∀ t ∈ l, t ∈ S) →
      IsReduced l → l.prod ≠ 1) :
    finiteR S 1 s r = 1 := by
  classical
  have hunique : ∀ l1 l2 : List G, l1.length ≤ r → l2.length ≤ r →
      (∀ t ∈ l1, t ∈ S) → (∀ t ∈ l2, t ∈ S) →
      IsReduced l1 → IsReduced l2 → l1.prod = l2.prod → l1 = l2 := by
    intro l1 l2 h1 h2 hm1 hm2 hr1 hr2 hprod
    -- Induct on l1.length + l2.length? Even easier: reduce l1 ++ l2.reverse.map (·⁻¹)!
    -- Actually prove by induction on l1 generalizing l2!
    induction l1 generalizing l2 with
    | nil =>
      cases l2 with
      | nil => rfl
      | cons b l2' =>
        exfalso
        exact hgirth (b :: l2') (List.cons_ne_nil _ _) (by omega) hm2 hr2 hprod.symm
    | cons a l1' ih =>
      cases l2 with
      | nil =>
        exfalso
        exact hgirth (a :: l1') (List.cons_ne_nil _ _) (by omega) hm1 hr1 hprod
      | cons b l2' =>
        have hab : a = b := by
          by_contra hne
          let l2inv := (b :: l2').reverse.map (·⁻¹)
          let comb := reduceWord ((a :: l1').reverse.map (·⁻¹) ++ (b :: l2'))
          -- Wait: if a ≠ b, then a⁻¹ * b ≠ 1, so (a :: l1')⁻¹ ++ (b :: l2') has NO cancellation at the seam!
          -- Wait: (a :: l1').reverse.map (·⁻¹) ends with a⁻¹, and b :: l2' starts with b!
          -- Let's check: is `l1_rev_inv ++ (b :: l2')` ALREADY reduced?!
          -- YES! Because `l1_rev_inv` is reduced, `b :: l2'` is reduced, and the seam is `a⁻¹ * b ≠ 1`!
          have hred_inv : ∀ w : List G, IsReduced w → IsReduced (w.reverse.map (·⁻¹)) := by
            intro w
            induction w with
            | nil => intro _; trivial
            | cons x xs ihx =>
              cases xs with
              | nil => intro _; trivial
              | cons y ys =>
                intro hxy
                have htail := ihx hxy.2
                -- (x :: y :: ys).reverse.map (·⁻¹) = (y :: ys).reverse.map (·⁻¹) ++ [x⁻¹]
                have hrew : (x :: y :: ys).reverse.map (·⁻¹) =
                    (y :: ys).reverse.map (·⁻¹) ++ [x⁻¹] := by simp
                rw [hrew]
                rcases isReduced_append_singleton_or_drop htail x⁻¹ with ⟨hok, _⟩ | ⟨_, last, hlast, hcancel, _, _⟩
                · exact hok
                · exfalso
                  have hlast_eq : last = y⁻¹ := by
                    have h1' : ((y :: ys).reverse.map (·⁻¹)).getLast? = some last := by
                      rw [hlast]; simp
                    have h2' : ((y :: ys).reverse.map (·⁻¹)).getLast? = some y⁻¹ := by
                      simp
                    exact Option.some.inj (h1'.symm.trans h2')
                  rw [hlast_eq] at hcancel
                  have : x * y = 1 := by
                    have := congrArg (·⁻¹) hcancel
                    simpa using this
                  exact hxy.1 this
          have hred_join : ∀ u v : List G, IsReduced u → IsReduced v →
              (∀ x y, u.getLast? = some x → v.head? = some y → x * y ≠ 1) →
              IsReduced (u ++ v) := by
            intro u v
            induction u with
            | nil => intro _ hv _; exact hv
            | cons x xs ihu =>
              cases xs with
              | nil =>
                intro _ hv hseam
                cases v with
                | nil => trivial
                | cons y ys => exact ⟨hseam x y (by simp) (by simp), hv⟩
              | cons x2 xs' =>
                intro hu hv hseam
                exact ⟨hu.1, ihu hu.2 hv (fun a' b' ha' hb' => hseam a' b' (by simpa using ha') hb')⟩
          let u := (a :: l1').reverse.map (·⁻¹)
          let v := b :: l2'
          have hu_red : IsReduced u := hred_inv (a :: l1') hr1
          have hseam : ∀ x y, u.getLast? = some x → v.head? = some y → x * y ≠ 1 := by
            intro x y hx hy
            have hx' : x = a⁻¹ := Option.some.inj (by simpa [u] using hx.symm)
            have hy' : y = b := Option.some.inj (by simpa [v] using hy.symm)
            rw [hx', hy']
            intro h1'
            exact hne (by simpa using (congrArg (a * ·) h1').symm)
          have huv_red : IsReduced (u ++ v) := hred_join u v hu_red hr2 hseam
          have huv_prod : (u ++ v).prod = 1 := by
            simp only [List.prod_append, u, v, invWord_prod, hprod, inv_mul_cancel]
          have huv_mem : ∀ t ∈ u ++ v, t ∈ S := by
            intro t ht
            rcases List.mem_append.mp ht with ht1 | ht2
            · simp only [u, List.mem_map, List.mem_reverse] at ht1
              rcases ht1 with ⟨z, hz, rfl⟩
              exact hmark.2.1 z (hm1 z hz)
            · exact hm2 t ht2
          have huv_len : (u ++ v).length ≤ 2 * r + 1 := by
            simp only [u, v, List.length_append, List.length_map, List.length_reverse]
            omega
          have huv_ne : u ++ v ≠ [] := by simp [v]
          exact hgirth (u ++ v) huv_ne huv_len huv_mem huv_red huv_prod
        subst hab
        have hprod' : l1'.prod = l2'.prod := mul_left_cancel hprod
        have hr1' : IsReduced l1' := by cases l1' <;> [trivial; exact hr1.2]
        have hr2' : IsReduced l2' := by cases l2' <;> [trivial; exact hr2.2]
        have heq' := ih l2' (by simp at h1; omega) (by simp at h2; omega)
          (fun z hz => hm1 z (by simp [hz])) (fun z hz => hm2 z (by simp [hz])) hr1' hr2' hprod'
        rw [heq']
  -- Every x ∈ ball S r has a reduced word w x of length ≤ r
  have hex_red : ∀ x ∈ ball S r, ∃ w : List G, w.length ≤ r ∧ (∀ t ∈ w, t ∈ S) ∧
      IsReduced w ∧ w.prod = x := by
    intro x hx
    obtain ⟨l, hlen, hmem, hprod⟩ := (mem_ball_iff_word S r x).mp hx
    exact ⟨reduceWord l, (reduceWord_length l).trans hlen, reduceWord_mem hmem,
      reduceWord_reduced l, by rw [reduceWord_prod, hprod]⟩
  let U : Finset G := (ball S r).filter fun x =>
    ∀ w : List G, w.length ≤ r → (∀ t ∈ w, t ∈ S) → IsReduced w → w.prod = x → w.head? ≠ some s
  apply finiteR_eq_one_of_bridge_cut hmark hs hr U (Finset.filter_subset _ _)
  · rw [Finset.mem_filter]
    refine ⟨one_mem_ball S r, fun w hw_len hw_mem hw_red hw_prod => ?_⟩
    have hw_nil : w = [] := hunique w [] hw_len (Nat.zero_le r) hw_mem (by simp) hw_red trivial hw_prod
    simp [hw_nil]
  · rw [Finset.mem_filter]
    intro h
    exact h.2 [s] (by simpa using hr) (by simp [hs]) trivial (by simp) rfl
  · intro u v hu hv hvU huvS
    rw [Finset.mem_filter] at hu hvU
    obtain ⟨wu, hwu_len, hwu_mem, hwu_red, hwu_prod⟩ := hex_red u hu.1
    obtain ⟨wv, hwv_len, hwv_mem, hwv_red, hwv_prod⟩ := hex_red v hv
    have hwu_head : wu.head? ≠ some s := hu.2 wu hwu_len hwu_mem hwu_red hwu_prod
    have hwv_head : wv.head? = some s := by
      by_contra hne
      apply hvU
      refine ⟨hv, fun w hw_len hw_mem hw_red hw_prod => ?_⟩
      have heq := hunique w wv hw_len hwv_len hw_mem hwv_mem hw_red hwv_red (hw_prod.trans hwv_prod.symm)
      rw [heq]; exact hne
    let t : G := u⁻¹ * v
    have hvt : u * t = v := mul_inv_cancel_left u v
    -- Compare wu ++ [t] (reduced) with wv!
    rcases isReduced_append_singleton_or_drop hwu_red t with ⟨hred_ut, hprod_ut⟩ | ⟨w', last, hwu_eq, hlt, hw'red, hprod_w'⟩
    · -- wu ++ [t] is reduced and has length ≤ r + 1; wv is reduced of length ≤ r; same prod!
      have heq_words : wu ++ [t] = wv := by
        -- Prove directly using hgirth (length ≤ (r+1) + r = 2r + 1!)
        have hlen1 : (wu ++ [t]).length ≤ r + 1 := by simp; omega
        -- Same uniqueness proof works up to sum of lengths ≤ 2r + 1!
        by_contra hne
        -- Let's check first common prefix? Simpler: induct via hunique_sum!
        have hunique_sum : ∀ l1 l2 : List G, l1.length + l2.length ≤ 2 * r + 1 →
            (∀ z ∈ l1, z ∈ S) → (∀ z ∈ l2, z ∈ S) →
            IsReduced l1 → IsReduced l2 → l1.prod = l2.prod → l1 = l2 := by
          intro l1 l2
          induction l1 generalizing l2 with
          | nil =>
            intro hlen _ hm2 _ hr2 hp
            cases l2 with
            | nil => rfl
            | cons b l2' => exact absurd hp.symm (hgirth (b :: l2') (by simp) (by simpa using hlen) hm2 hr2)
          | cons a l1' ih =>
            intro hlen hm1 hm2 hr1 hr2 hp
            cases l2 with
            | nil => exact absurd hp (hgirth (a :: l1') (by simp) (by simpa using hlen) hm1 hr1)
            | cons b l2' =>
              have hab : a = b := by
                by_contra hab_ne
                have hred_inv : ∀ w : List G, IsReduced w → IsReduced (w.reverse.map (·⁻¹)) := by
                  intro w
                  induction w with
                  | nil => intro _; trivial
                  | cons x xs ihx =>
                    cases xs with
                    | nil => intro _; trivial
                    | cons y ys =>
                      intro hxy
                      have htail := ihx hxy.2
                      have hrew : (x :: y :: ys).reverse.map (·⁻¹) =
                          (y :: ys).reverse.map (·⁻¹) ++ [x⁻¹] := by simp
                      rw [hrew]
                      rcases isReduced_append_singleton_or_drop htail x⁻¹ with ⟨hok, _⟩ | ⟨_, last', hlast', hcancel', _, _⟩
                      · exact hok
                      · exfalso
                        have hlast_eq : last' = y⁻¹ := by
                          have h1' : ((y :: ys).reverse.map (·⁻¹)).getLast? = some last' := by
                            rw [hlast']; simp
                          have h2' : ((y :: ys).reverse.map (·⁻¹)).getLast? = some y⁻¹ := by simp
                          exact Option.some.inj (h1'.symm.trans h2')
                        rw [hlast_eq] at hcancel'
                        exact hxy.1 (by simpa using congrArg (·⁻¹) hcancel')
                have hred_join : ∀ u' v' : List G, IsReduced u' → IsReduced v' →
                    (∀ x y, u'.getLast? = some x → v'.head? = some y → x * y ≠ 1) →
                    IsReduced (u' ++ v') := by
                  intro u' v'
                  induction u' with
                  | nil => intro _ hv' _; exact hv'
                  | cons x xs ihu =>
                    cases xs with
                    | nil =>
                      intro _ hv' hseam
                      cases v' with
                      | nil => trivial
                      | cons y ys => exact ⟨hseam x y (by simp) (by simp), hv'⟩
                    | cons x2 xs' =>
                      intro hu' hv' hseam
                      exact ⟨hu'.1, ihu hu'.2 hv' (fun a' b' ha' hb' => hseam a' b' (by simpa using ha') hb')⟩
                let uu := (a :: l1').reverse.map (·⁻¹)
                let vv := b :: l2'
                have huv_red : IsReduced (uu ++ vv) := hred_join uu vv (hred_inv _ hr1) hr2 (by
                  intro x y hx hy
                  have hx' : x = a⁻¹ := Option.some.inj (by simpa [uu] using hx.symm)
                  have hy' : y = b := Option.some.inj (by simpa [vv] using hy.symm)
                  rw [hx', hy']
                  intro h1'
                  exact hab_ne (by simpa using (congrArg (a * ·) h1').symm))
                have huv_prod : (uu ++ vv).prod = 1 := by
                  simp only [List.prod_append, uu, vv, invWord_prod, hp, inv_mul_cancel]
                have huv_mem : ∀ z ∈ uu ++ vv, z ∈ S := by
                  intro z hz
                  rcases List.mem_append.mp hz with hz1 | hz2
                  · simp only [uu, List.mem_map, List.mem_reverse] at hz1
                    rcases hz1 with ⟨q, hq, rfl⟩
                    exact hmark.2.1 q (hm1 q hq)
                  · exact hm2 z hz2
                exact hgirth (uu ++ vv) (by simp [vv]) (by simp only [uu, vv, List.length_append,
                  List.length_map, List.length_reverse] at hlen ⊢; omega) huv_mem huv_red huv_prod
              subst hab
              have hr1' : IsReduced l1' := by cases l1' <;> [trivial; exact hr1.2]
              have hr2' : IsReduced l2' := by cases l2' <;> [trivial; exact hr2.2]
              rw [ih l2' (by simp at hlen; omega) (fun z hz => hm1 z (by simp [hz]))
                (fun z hz => hm2 z (by simp [hz])) hr1' hr2' (mul_left_cancel hp)]
        have hmem_ut : ∀ z ∈ wu ++ [t], z ∈ S := by
          intro z hz
          rcases List.mem_append.mp hz with hz1 | hz2
          · exact hwu_mem z hz1
          · exact (List.mem_singleton.mp hz2) ▸ huvS
        exact hne (hunique_sum (wu ++ [t]) wv (by omega) hmem_ut hwv_mem hred_ut hwv_red
          (by rw [hprod_ut, hwu_prod, hvt, hwv_prod]))
      cases wu with
      | nil =>
        have hu1 : u = 1 := hwu_prod.symm
        have hv_eq : v = s := by
          rw [← hwv_prod, ← heq_words]
          simp only [List.nil_append, List.prod_singleton]
          have : [t].head? = some s := by rw [← List.nil_append [t], heq_words]; exact hwv_head
          exact Option.some.inj (by simpa using this)
        exact ⟨hu1, hv_eq⟩
      | cons a wu' =>
        exfalso
        have : (a :: wu').head? = wv.head? := by rw [← heq_words]; simp
        exact hwu_head (this.trans hwv_head)
    · -- w' is reduced of length < r and w'.prod = v = wv.prod ⇒ w' = wv, contradicting hwu_head!
      exfalso
      have hw'_len : w'.length ≤ r := by rw [hwu_eq] at hwu_len; simp at hwu_len; omega
      have hw'_mem : ∀ z ∈ w', z ∈ S := fun z hz => hwu_mem z (by rw [hwu_eq]; simp [hz])
      have hw'_eq : w' = wv := hunique w' wv hw'_len hwv_len hw'_mem hwv_mem hw'red hwv_red
        (by rw [hprod_w', hwu_prod, hvt, hwv_prod])
      cases w' with
      | nil => rw [← hw'_eq] at hwv_head; simp at hwv_head
      | cons a w'' =>
        have ha_eq : a = s := by
          rw [← hw'_eq] at hwv_head; exact Option.some.inj (by simpa using hwv_head)
        apply hwu_head
        rw [hwu_eq, ha_eq]; simp

/-! ### Part 4: Concrete large-girth `finiteByZ` group `SL(2, ZMod p) × Multiplicative ℤ` -/

abbrev SL2Z := Matrix.SpecialLinearGroup (Fin 2) ℤ
abbrev SL2 (p : ℕ) := Matrix.SpecialLinearGroup (Fin 2) (ZMod p)

def matA_Z : SL2Z := ⟨!![1, 2; 0, 1], by decide⟩
def matB_Z : SL2Z := ⟨!![1, 0; 2, 1], by decide⟩

lemma matA_Z_inv : (matA_Z⁻¹ : SL2Z).1 = !![1, -2; 0, 1] := by
  let M : SL2Z := ⟨!![1, -2; 0, 1], by simp [Matrix.det_fin_two]⟩
  have h1 : matA_Z * M = 1 := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h3 : M = matA_Z⁻¹ := eq_inv_of_mul_eq_one_right h1
  exact congrArg Subtype.val h3.symm

lemma matB_Z_inv : (matB_Z⁻¹ : SL2Z).1 = !![1, 0; -2, 1] := by
  let M : SL2Z := ⟨!![1, 0; -2, 1], by simp [Matrix.det_fin_two]⟩
  have h1 : matB_Z * M = 1 := by
    apply Subtype.ext
    ext i j; fin_cases i <;> fin_cases j <;> decide
  have h3 : M = matB_Z⁻¹ := eq_inv_of_mul_eq_one_right h1
  exact congrArg Subtype.val h3.symm

/-- Ping-pong lemma on `SL(2, ℤ)` for `matA_Z` and `matB_Z`: any nonempty reduced word in
`{matA_Z, matA_Z⁻¹, matB_Z, matB_Z⁻¹}` has product `≠ 1`. -/
lemma ping_pong_SL2Z (l : List SL2Z) (hne : l ≠ [])
    (hmem : ∀ t ∈ l, t = matA_Z ∨ t = matA_Z⁻¹ ∨ t = matB_Z ∨ t = matB_Z⁻¹)
    (hred : IsReduced l) : l.prod ≠ 1 := by
  -- Track the action of `M : SL2Z` on `(x, y) : ℤ × ℤ`: `(M 0 0 * x + M 0 1 * y, M 1 0 * x + M 1 1 * y)`
  let act : SL2Z → ℤ × ℤ → ℤ × ℤ := fun M v =>
    (M.1 0 0 * v.1 + M.1 0 1 * v.2, M.1 1 0 * v.1 + M.1 1 1 * v.2)
  have hact_mul : ∀ M N : SL2Z, ∀ v : ℤ × ℤ, act (M * N) v = act M (act N v) := by
    intro M N v
    dsimp only [act]
    simp only [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    ext <;> ring
  have hact_one : ∀ v : ℤ × ℤ, act 1 v = v := by
    intro v; dsimp only [act]; simp
  have hact_A : ∀ v : ℤ × ℤ, act matA_Z v = (v.1 + 2 * v.2, v.2) := fun v => by
    dsimp only [act, matA_Z]; simp
  have hact_Ainv : ∀ v : ℤ × ℤ, act matA_Z⁻¹ v = (v.1 - 2 * v.2, v.2) := fun v => by
    dsimp only [act]; rw [matA_Z_inv]; simp; ring
  have hact_B : ∀ v : ℤ × ℤ, act matB_Z v = (v.1, 2 * v.1 + v.2) := fun v => by
    dsimp only [act, matB_Z]; simp
  have hact_Binv : ∀ v : ℤ × ℤ, act matB_Z⁻¹ v = (v.1, -2 * v.1 + v.2) := fun v => by
    dsimp only [act]; rw [matB_Z_inv]; simp
  -- Helper: classify a generator as A-type (`true`) or B-type (`false`)
  let isA : SL2Z → Bool := fun t => decide (t = matA_Z ∨ t = matA_Z⁻¹)
  -- Stronger invariant by induction on reduced list `l`:
  -- Wait: if `l` is a nonempty reduced word, write `l` acting on a starting vector `v0`:
  -- Actually `A^{±1}` can repeat (e.g. `A, A, A`), and `A^k` sends `Y` into `X` while keeping `|x| > |y|`!
  -- Check: if `l = a :: rest` with `isA a = true`, does `act l.prod` keep `|x| > |y|` when `a` repeats?!
  -- CAREFUL! If `l = [A, A]` and `v = (0, 1)`, `A (0, 1) = (2, 1)`, `A (2, 1) = (4, 1)` (STILL grows because SAME sign!).
  -- Because `l` is REDUCED, consecutive A-type letters MUST BE IDENTICAL (either all `A` or all `A⁻¹`)!!
  -- So prove by induction on `l` that for ANY `v = (x, y)` with `|x| ≠ |y|` (or starting `(0,1)` / `(1,0)`):
  -- Even cleaner! Track the sign of `x` and `y`? No, just track:
  -- For a reduced nonempty list `l`:
  -- - if `l.head = A` (resp. `A⁻¹`), and we apply `l.prod` to `v` with `|v.2| ≥ |v.1|` and `v ≠ (0,0)`:
  --   wait: if `l = [A, A]` and `v = (0, 1)`: step 1 gives `(2, 1)` (`x*y > 0`, `|x| > |y|`); step 2 gives `(4, 1)` (`x*y > 0`, `|x| > |y|`)!
  --   YES!! Track BOTH `|x| > |y|` AND the sign `x * y > 0` (for `A`) / `x * y < 0` (for `A⁻¹`)!!
  -- CHECK ALL 4 INVARIANT SETS:
  --   `P_A    := { (x, y) | |x| > |y| ∧ 0 < x * y }`  (WAIT: what if `y = 0`? Just `|x| > |y|` AND `x * (2*y)` same sign — NO, if `v = (0, 1)`, `y = 1 ≠ 0` so `x * y = 2 > 0`!)
  --   Let's check ALL 4 sets with `|x|, |y| ≥ 1`:
  --   - `Q(A)    := { (x, y) | |x| > |y| ∧ 0 < x * y }`
  --   - `Q(A⁻¹)  := { (x, y) | |x| > |y| ∧ x * y < 0 }`
  --   - `Q(B)    := { (x, y) | |y| > |x| ∧ 0 < x * y }`
  --   - `Q(B⁻¹)  := { (x, y) | |y| > |x| ∧ x * y < 0 }`
  --   CHECK EVERY ALLOWED TRANSITION `a :: b :: ...` (where `a * b ≠ 1`):
  --   1. `A` on `Q(A)`: `|x| > |y|, xy > 0` → `x' = x + 2y, y' = y`: since `x, y` have SAME sign, `|x + 2y| = |x| + 2|y| > |y|` AND `(x+2y)y = xy + 2y² > 0` → STILL IN `Q(A)`!!
  --   2. `A` on `Q(B)` or `Q(B⁻¹)`: `|y| > |x|`: `|x + 2y| ≥ 2|y| - |x| > |y|` AND `(x+2y)y = xy + 2y² ≥ 2y² - |x||y| > y² > 0` → LANDS IN `Q(A)`!!
  --   3. `A⁻¹` on `Q(A⁻¹)`: `|x| > |y|, xy < 0` → `x' = x - 2y`: `x` and `-2y` have SAME sign, so `|x - 2y| = |x| + 2|y| > |y|` AND `(x-2y)y = xy - 2y² < 0` → STILL IN `Q(A⁻¹)`!!
  --   4. `A⁻¹` on `Q(B)` or `Q(B⁻¹)`: `|y| > |x|`: `|x - 2y| ≥ 2|y| - |x| > |y|` AND `(x-2y)y = xy - 2y² ≤ |x||y| - 2y² < 0` → LANDS IN `Q(A⁻¹)`!!
  --   5. Symmetrically for `B` and `B⁻¹`!!
  --   6. AND AT THE START `v₀ = (1, 1)`? Wait: `A(1, 1) = (3, 1) ∈ Q(A)`, `A⁻¹(1, 1) = (-1, 1)` (has `|x| = |y|`!).
  --      Instead start at `v₀ = (1, 0)` or `(0, 1)`?
  --      - `A(0, 1) = (2, 1) ∈ Q(A)`, `A⁻¹(0, 1) = (-2, 1) ∈ Q(A⁻¹)`!
  --      - `B(1, 0) = (1, 2) ∈ Q(B)`, `B⁻¹(1, 0) = (1, -2) ∈ Q(B⁻¹)`!
  --      AND in ALL 4 sets `Q(*)`, we have `|x| ≥ 1 ∧ |y| ≥ 1`, so NEITHER `(0, 1)` NOR `(1, 0)` IS IN ANY `Q(*)`!!
  --      Wait: THAT'S **100% AIRTIGHT**!! Start at `(0, 1)` if `l.getLast` is `A^{±1}`, and at `(1, 0)` if `l.getLast` is `B^{±1}`!
  --      Then `act l.prod v₀ ∈ Q(l.head)` has BOTH coordinates nonzero (`|x| ≥ 1 ∧ |y| ≥ 1`), whereas `v₀` has a ZERO coordinate (`0`), so `act l.prod v₀ ≠ v₀`, so `l.prod ≠ 1`!!
  let inQ : SL2Z → ℤ × ℤ → Prop := fun t v =>
    (t = matA_Z ∧ |v.2| < |v.1| ∧ 0 < v.1 * v.2) ∨
    (t = matA_Z⁻¹ ∧ |v.2| < |v.1| ∧ v.1 * v.2 < 0) ∨
    (t = matB_Z ∧ |v.1| < |v.2| ∧ 0 < v.1 * v.2) ∨
    (t = matB_Z⁻¹ ∧ |v.1| < |v.2| ∧ v.1 * v.2 < 0)
  have hstep : ∀ a b : SL2Z, ∀ v : ℤ × ℤ,
      (a = matA_Z ∨ a = matA_Z⁻¹ ∨ a = matB_Z ∨ a = matB_Z⁻¹) →
      a * b ≠ 1 → inQ b v → inQ a (act a v) := by
    intro a b ⟨x, y⟩ ha hab hbv
    dsimp only [inQ] at hbv
    have hA_ne_inv : matA_Z * matA_Z⁻¹ = 1 := mul_inv_cancel matA_Z
    have hAinv_ne : matA_Z⁻¹ * matA_Z = 1 := inv_mul_cancel matA_Z
    have hB_ne_inv : matB_Z * matB_Z⁻¹ = 1 := mul_inv_cancel matB_Z
    have hBinv_ne : matB_Z⁻¹ * matB_Z = 1 := inv_mul_cancel matB_Z
    rcases ha with rfl | rfl | rfl | rfl
    · left; refine ⟨rfl, ?_⟩
      rw [hact_A]
      rcases hbv with ⟨rfl, h1, h2⟩ | ⟨rfl, _, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩
      · have hmul : 0 < (x + 2 * y) * y := by nlinarith [sq_nonneg y]
        have hlt : |y| < |x + 2 * y| := by
          rcases lt_or_gt_of_ne (show y ≠ 0 by intro hy; rw [hy, mul_zero] at h2; exact lt_irrefl _ h2) with hy | hy
          · have hx : x < 0 := by nlinarith
            rw [abs_of_neg hy, abs_of_neg (by linarith)]; linarith [abs_of_neg hx]
          · have hx : 0 < x := by nlinarith
            rw [abs_of_pos hy, abs_of_pos (by linarith)]; linarith [abs_of_pos hx]
        exact ⟨hlt, hmul⟩
      · exact absurd hA_ne_inv hab
      · have hxy : |x * y| < y * y := by
          have hsq : |y| * |y| = y * y := by rw [← sq, ← sq, sq_abs]
          have hypos : 0 < |y| := lt_of_le_of_lt (abs_nonneg x) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_right h1 hypos
        have hmul : 0 < (x + 2 * y) * y := by
          have := neg_abs_le (x * y); nlinarith [sq_abs y]
        have hlt : |y| < |x + 2 * y| := by
          have := abs_sub_abs_le_abs_sub (2 * y) (-x)
          rw [sub_neg_eq_add, abs_neg, abs_mul, add_comm] at this
          norm_num at this; linarith
        exact ⟨hlt, hmul⟩
      · have hxy : |x * y| < y * y := by
          have hsq : |y| * |y| = y * y := by rw [← sq, ← sq, sq_abs]
          have hypos : 0 < |y| := lt_of_le_of_lt (abs_nonneg x) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_right h1 hypos
        have hmul : 0 < (x + 2 * y) * y := by
          have := neg_abs_le (x * y); nlinarith [sq_abs y]
        have hlt : |y| < |x + 2 * y| := by
          have := abs_sub_abs_le_abs_sub (2 * y) (-x)
          rw [sub_neg_eq_add, abs_neg, abs_mul, add_comm] at this
          norm_num at this; linarith
        exact ⟨hlt, hmul⟩
    · right; left; refine ⟨rfl, ?_⟩
      rw [hact_Ainv]
      rcases hbv with ⟨rfl, _, _⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩
      · exact absurd hAinv_ne hab
      · have hmul : (x - 2 * y) * y < 0 := by nlinarith [sq_nonneg y]
        have hlt : |y| < |x - 2 * y| := by
          rcases lt_or_gt_of_ne (show y ≠ 0 by intro hy; rw [hy, mul_zero] at h2; exact lt_irrefl _ h2) with hy | hy
          · have hx : 0 < x := by nlinarith
            rw [abs_of_neg hy, abs_of_pos (by linarith)]; linarith [abs_of_pos hx]
          · have hx : x < 0 := by nlinarith
            rw [abs_of_pos hy, abs_of_neg (by linarith)]; linarith [abs_of_neg hx]
        exact ⟨hlt, hmul⟩
      · have hxy : |x * y| < y * y := by
          have hsq : |y| * |y| = y * y := by rw [← sq, ← sq, sq_abs]
          have hypos : 0 < |y| := lt_of_le_of_lt (abs_nonneg x) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_right h1 hypos
        have hmul : (x - 2 * y) * y < 0 := by
          have := le_abs_self (x * y); nlinarith [sq_abs y]
        have hlt : |y| < |x - 2 * y| := by
          have := abs_sub_abs_le_abs_sub (2 * y) x
          rw [abs_mul, abs_sub_comm] at this
          norm_num at this; linarith
        exact ⟨hlt, hmul⟩
      · have hxy : |x * y| < y * y := by
          have hsq : |y| * |y| = y * y := by rw [← sq, ← sq, sq_abs]
          have hypos : 0 < |y| := lt_of_le_of_lt (abs_nonneg x) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_right h1 hypos
        have hmul : (x - 2 * y) * y < 0 := by
          have := le_abs_self (x * y); nlinarith [sq_abs y]
        have hlt : |y| < |x - 2 * y| := by
          have := abs_sub_abs_le_abs_sub (2 * y) x
          rw [abs_mul, abs_sub_comm] at this
          norm_num at this; linarith
        exact ⟨hlt, hmul⟩
    · right; right; left; refine ⟨rfl, ?_⟩
      rw [hact_B]
      rcases hbv with ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, h1, h2⟩ | ⟨rfl, _, _⟩
      · have hxy : |x * y| < x * x := by
          have hsq : |x| * |x| = x * x := by rw [← sq, ← sq, sq_abs]
          have hxpos : 0 < |x| := lt_of_le_of_lt (abs_nonneg y) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_left h1 hxpos
        have hmul : 0 < x * (2 * x + y) := by
          have := neg_abs_le (x * y); nlinarith [sq_abs x]
        have hlt : |x| < |2 * x + y| := by
          have := abs_sub_abs_le_abs_sub (2 * x) (-y)
          rw [sub_neg_eq_add, abs_neg, abs_mul] at this
          norm_num at this; linarith
        exact ⟨hlt, hmul⟩
      · have hxy : |x * y| < x * x := by
          have hsq : |x| * |x| = x * x := by rw [← sq, ← sq, sq_abs]
          have hxpos : 0 < |x| := lt_of_le_of_lt (abs_nonneg y) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_left h1 hxpos
        have hmul : 0 < x * (2 * x + y) := by
          have := neg_abs_le (x * y); nlinarith [sq_abs x]
        have hlt : |x| < |2 * x + y| := by
          have := abs_sub_abs_le_abs_sub (2 * x) (-y)
          rw [sub_neg_eq_add, abs_neg, abs_mul] at this
          norm_num at this; linarith
        exact ⟨hlt, hmul⟩
      · have hmul : 0 < x * (2 * x + y) := by nlinarith [sq_nonneg x]
        have hlt : |x| < |2 * x + y| := by
          rcases lt_or_gt_of_ne (show x ≠ 0 by intro hx; rw [hx, zero_mul] at h2; exact lt_irrefl _ h2) with hx | hx
          · have hy : y < 0 := by nlinarith
            rw [abs_of_neg hx, abs_of_neg (by linarith)]; linarith [abs_of_neg hy]
          · have hy : 0 < y := by nlinarith
            rw [abs_of_pos hx, abs_of_pos (by linarith)]; linarith [abs_of_pos hy]
        exact ⟨hlt, hmul⟩
      · exact absurd hB_ne_inv hab
    · right; right; right; refine ⟨rfl, ?_⟩
      rw [hact_Binv]
      rcases hbv with ⟨rfl, h1, _⟩ | ⟨rfl, h1, _⟩ | ⟨rfl, _, _⟩ | ⟨rfl, h1, h2⟩
      · have hxy : |x * y| < x * x := by
          have hsq : |x| * |x| = x * x := by rw [← sq, ← sq, sq_abs]
          have hxpos : 0 < |x| := lt_of_le_of_lt (abs_nonneg y) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_left h1 hxpos
        have hmul : x * (-2 * x + y) < 0 := by
          have := le_abs_self (x * y); nlinarith [sq_abs x]
        have hlt : |x| < |-2 * x + y| := by
          have := abs_sub_abs_le_abs_sub (2 * x) y
          rw [abs_mul] at this
          have heq : |-2 * x + y| = |2 * x - y| := by
            rw [← abs_neg (-2 * x + y)]; congr 1; ring
          rw [heq]; norm_num at this; linarith
        exact ⟨hlt, hmul⟩
      · have hxy : |x * y| < x * x := by
          have hsq : |x| * |x| = x * x := by rw [← sq, ← sq, sq_abs]
          have hxpos : 0 < |x| := lt_of_le_of_lt (abs_nonneg y) h1
          rw [abs_mul, ← hsq]; exact mul_lt_mul_of_pos_left h1 hxpos
        have hmul : x * (-2 * x + y) < 0 := by
          have := le_abs_self (x * y); nlinarith [sq_abs x]
        have hlt : |x| < |-2 * x + y| := by
          have := abs_sub_abs_le_abs_sub (2 * x) y
          rw [abs_mul] at this
          have heq : |-2 * x + y| = |2 * x - y| := by
            rw [← abs_neg (-2 * x + y)]; congr 1; ring
          rw [heq]; norm_num at this; linarith
        exact ⟨hlt, hmul⟩
      · exact absurd hBinv_ne hab
      · have hmul : x * (-2 * x + y) < 0 := by nlinarith [sq_nonneg x]
        have hlt : |x| < |-2 * x + y| := by
          rcases lt_or_gt_of_ne (show x ≠ 0 by intro hx; rw [hx, zero_mul] at h2; exact lt_irrefl _ h2) with hx | hx
          · have hy : 0 < y := by nlinarith
            rw [abs_of_neg hx, abs_of_pos (by linarith)]; linarith [abs_of_pos hy]
          · have hy : y < 0 := by nlinarith
            rw [abs_of_pos hx, abs_of_neg (by linarith)]; linarith [abs_of_neg hy]
        exact ⟨hlt, hmul⟩
  -- Prove by induction on l: ∃ v0, (v0.1 = 0 ∨ v0.2 = 0) ∧ inQ l.head (act l.prod v0)
  have hmain : ∀ w : List SL2Z, (hw : w ≠ []) →
      (∀ t ∈ w, t = matA_Z ∨ t = matA_Z⁻¹ ∨ t = matB_Z ∨ t = matB_Z⁻¹) →
      IsReduced w →
      ∃ v0 : ℤ × ℤ, (v0.1 = 0 ∨ v0.2 = 0) ∧ inQ (w.head hw) (act w.prod v0) := by
    intro w
    induction w with
    | nil => intro hw; exact absurd rfl hw
    | cons a ws ih =>
      intro _ hw_mem hw_red
      cases ws with
      | nil =>
        rcases hw_mem a (by simp) with rfl | rfl | rfl | rfl
        · exact ⟨(0, 1), Or.inl rfl, Or.inl ⟨rfl, by simp [hact_A]⟩⟩
        · exact ⟨(0, 1), Or.inl rfl, Or.inr (Or.inl ⟨rfl, by simp [hact_Ainv]⟩)⟩
        · exact ⟨(1, 0), Or.inr rfl, Or.inr (Or.inr (Or.inl ⟨rfl, by simp [hact_B]⟩))⟩
        · exact ⟨(1, 0), Or.inr rfl, Or.inr (Or.inr (Or.inr ⟨rfl, by simp [hact_Binv]⟩))⟩
      | cons b ws' =>
        obtain ⟨v0, hv0, hbv⟩ := ih (List.cons_ne_nil b ws')
          (fun t ht => hw_mem t (List.mem_cons_of_mem a ht)) hw_red.2
        refine ⟨v0, hv0, ?_⟩
        rw [List.prod_cons, hact_mul]
        exact hstep a b _ (hw_mem a (by simp)) hw_red.1 hbv
  obtain ⟨v0, hv0, hQ⟩ := hmain l hne hmem hred
  intro h1
  rw [h1, hact_one] at hQ
  have hmul_nz : v0.1 * v0.2 ≠ 0 := by
    rcases hQ with ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩ | ⟨_, _, h⟩
    · exact ne_of_gt h
    · exact ne_of_lt h
    · exact ne_of_gt h
    · exact ne_of_lt h
  rcases hv0 with h0 | h0 <;> simp [h0] at hmul_nz

lemma entry_bound_SL2Z (l : List SL2Z)
    (hmem : ∀ t ∈ l, t = matA_Z ∨ t = matA_Z⁻¹ ∨ t = matB_Z ∨ t = matB_Z⁻¹) :
    ∀ i j : Fin 2, |(l.prod.1 i j : ℤ)| ≤ 3 ^ l.length := by
  induction l with
  | nil =>
    intro i j
    fin_cases i <;> fin_cases j <;> simp
  | cons a l ih =>
    intro i j
    have ha := hmem a (by simp)
    have hih := ih (fun t ht => hmem t (by simp [ht]))
    rw [List.prod_cons, Matrix.SpecialLinearGroup.coe_mul, List.length_cons, pow_succ']
    have h3 : (3 : ℤ) ^ l.length ≥ 0 := by positivity
    rcases ha with rfl | rfl | rfl | rfl
    · fin_cases i <;> fin_cases j <;>
        simp [matA_Z, Matrix.mul_apply, Fin.sum_univ_two]
      · calc |l.prod.1 0 0 + 2 * l.prod.1 1 0|
            ≤ |l.prod.1 0 0| + |2 * l.prod.1 1 0| := abs_add_le _ _
          _ = |l.prod.1 0 0| + 2 * |l.prod.1 1 0| := by rw [abs_mul]; norm_num
          _ ≤ 3 ^ l.length + 2 * 3 ^ l.length := by linarith [hih 0 0, hih 1 0]
          _ = 3 * 3 ^ l.length := by ring
      · calc |l.prod.1 0 1 + 2 * l.prod.1 1 1|
            ≤ |l.prod.1 0 1| + |2 * l.prod.1 1 1| := abs_add_le _ _
          _ = |l.prod.1 0 1| + 2 * |l.prod.1 1 1| := by rw [abs_mul]; norm_num
          _ ≤ 3 ^ l.length + 2 * 3 ^ l.length := by linarith [hih 0 1, hih 1 1]
          _ = 3 * 3 ^ l.length := by ring
      · linarith [hih 1 0]
      · linarith [hih 1 1]
    · rw [matA_Z_inv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · calc |l.prod.1 0 0 + -(2 * l.prod.1 1 0)|
            ≤ |l.prod.1 0 0| + |-(2 * l.prod.1 1 0)| := abs_add_le _ _
          _ = |l.prod.1 0 0| + 2 * |l.prod.1 1 0| := by rw [abs_neg, abs_mul]; norm_num
          _ ≤ 3 ^ l.length + 2 * 3 ^ l.length := by linarith [hih 0 0, hih 1 0]
          _ = 3 * 3 ^ l.length := by ring
      · calc |l.prod.1 0 1 + -(2 * l.prod.1 1 1)|
            ≤ |l.prod.1 0 1| + |-(2 * l.prod.1 1 1)| := abs_add_le _ _
          _ = |l.prod.1 0 1| + 2 * |l.prod.1 1 1| := by rw [abs_neg, abs_mul]; norm_num
          _ ≤ 3 ^ l.length + 2 * 3 ^ l.length := by linarith [hih 0 1, hih 1 1]
          _ = 3 * 3 ^ l.length := by ring
      · linarith [hih 1 0]
      · linarith [hih 1 1]
    · fin_cases i <;> fin_cases j <;>
        simp [matB_Z, Matrix.mul_apply, Fin.sum_univ_two]
      · linarith [hih 0 0]
      · linarith [hih 0 1]
      · calc |2 * l.prod.1 0 0 + l.prod.1 1 0|
            ≤ |2 * l.prod.1 0 0| + |l.prod.1 1 0| := abs_add_le _ _
          _ = 2 * |l.prod.1 0 0| + |l.prod.1 1 0| := by rw [abs_mul]; norm_num
          _ ≤ 2 * 3 ^ l.length + 3 ^ l.length := by linarith [hih 0 0, hih 1 0]
          _ = 3 * 3 ^ l.length := by ring
      · calc |2 * l.prod.1 0 1 + l.prod.1 1 1|
            ≤ |2 * l.prod.1 0 1| + |l.prod.1 1 1| := abs_add_le _ _
          _ = 2 * |l.prod.1 0 1| + |l.prod.1 1 1| := by rw [abs_mul]; norm_num
          _ ≤ 2 * 3 ^ l.length + 3 ^ l.length := by linarith [hih 0 1, hih 1 1]
          _ = 3 * 3 ^ l.length := by ring
    · rw [matB_Z_inv]
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.mul_apply, Fin.sum_univ_two]
      · linarith [hih 0 0]
      · linarith [hih 0 1]
      · calc |-(2 * l.prod.1 0 0) + l.prod.1 1 0|
            ≤ |-(2 * l.prod.1 0 0)| + |l.prod.1 1 0| := abs_add_le _ _
          _ = 2 * |l.prod.1 0 0| + |l.prod.1 1 0| := by rw [abs_neg, abs_mul]; norm_num
          _ ≤ 2 * 3 ^ l.length + 3 ^ l.length := by linarith [hih 0 0, hih 1 0]
          _ = 3 * 3 ^ l.length := by ring
      · calc |-(2 * l.prod.1 0 1) + l.prod.1 1 1|
            ≤ |-(2 * l.prod.1 0 1)| + |l.prod.1 1 1| := abs_add_le _ _
          _ = 2 * |l.prod.1 0 1| + |l.prod.1 1 1| := by rw [abs_neg, abs_mul]; norm_num
          _ ≤ 2 * 3 ^ l.length + 3 ^ l.length := by linarith [hih 0 1, hih 1 1]
          _ = 3 * 3 ^ l.length := by ring

/-! ### Part 5: Generating `SL(2, ZMod p) × Multiplicative ℤ` and symmetry -/

def E12 {p : ℕ} (x : ZMod p) : SL2 p :=
  ⟨!![1, x; 0, 1], by simp [Matrix.det_fin_two]⟩

def E21 {p : ℕ} (y : ZMod p) : SL2 p :=
  ⟨!![1, 0; y, 1], by simp [Matrix.det_fin_two]⟩

lemma SL2_mul_val {p : ℕ} (A B : SL2 p) : (A * B).1 = A.1 * B.1 := rfl
lemma SL2_one_val {p : ℕ} : (1 : SL2 p).1 = 1 := rfl

lemma SL2_mul_apply {p : ℕ} (A B : SL2 p) (i j : Fin 2) :
    (A * B).1 i j = A.1 i 0 * B.1 0 j + A.1 i 1 * B.1 1 j := by
  change (A.1 * B.1) i j = _
  simp [Matrix.mul_apply, Fin.sum_univ_two]

def diagSL {p : ℕ} [Fact p.Prime] (u : ZMod p) (hu : u ≠ 0) : SL2 p :=
  ⟨!![u, 0; 0, u⁻¹], by simp [Matrix.det_fin_two, mul_inv_cancel₀ hu]⟩

def weylSL {p : ℕ} [Fact p.Prime] (t : ZMod p) (ht : t ≠ 0) : SL2 p :=
  ⟨!![0, t; -t⁻¹, 0], by simp [Matrix.det_fin_two, mul_inv_cancel₀ ht]⟩

lemma E12_add {p : ℕ} (x y : ZMod p) : E12 x * E12 y = E12 (x + y) := by
  apply Subtype.ext; ext i j
  rw [SL2_mul_val]; fin_cases i <;> fin_cases j <;>
    simp [E12, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma E21_add {p : ℕ} (x y : ZMod p) : E21 x * E21 y = E21 (x + y) := by
  apply Subtype.ext; ext i j
  rw [SL2_mul_val]; fin_cases i <;> fin_cases j <;>
    simp [E21, Matrix.mul_apply, Fin.sum_univ_two, add_comm]

lemma E12_pow_nat {p : ℕ} (x : ZMod p) (k : ℕ) : (E12 x) ^ k = E12 ((k : ZMod p) * x) := by
  induction k with
  | zero =>
    rw [pow_zero]; apply Subtype.ext; ext i j
    rw [SL2_one_val]; fin_cases i <;> fin_cases j <;> simp [E12]
  | succ k ih =>
    rw [pow_succ, ih, E12_add]
    congr 1; push_cast; ring

lemma E21_pow_nat {p : ℕ} (y : ZMod p) (k : ℕ) : (E21 y) ^ k = E21 ((k : ZMod p) * y) := by
  induction k with
  | zero =>
    rw [pow_zero]; apply Subtype.ext; ext i j
    rw [SL2_one_val]; fin_cases i <;> fin_cases j <;> simp [E21]
  | succ k ih =>
    rw [pow_succ, ih, E21_add]
    congr 1; push_cast; ring

/-- Every element of `SL(2, ZMod p)` (`p` prime) lies in the subgroup generated by `E12 x` and `E21 y`. -/
lemma mem_closure_E12_E21 {p : ℕ} [Fact p.Prime] (K : Subgroup (SL2 p))
    (h12 : ∀ x : ZMod p, E12 x ∈ K) (h21 : ∀ y : ZMod p, E21 y ∈ K) (M : SL2 p) : M ∈ K := by
  have hD : ∀ (u : ZMod p) (hu : u ≠ 0), diagSL u hu ∈ K := by
    intro u hu
    have hW : ∀ (t : ZMod p) (ht : t ≠ 0), weylSL t ht ∈ K := by
      intro t ht
      have heq : weylSL t ht = E12 t * E21 (-t⁻¹) * E12 t := by
        apply Subtype.ext; ext i j
        simp only [SL2_mul_apply]
        fin_cases i <;> fin_cases j <;>
          simp [weylSL, E12, E21, mul_inv_cancel₀ ht, inv_mul_cancel₀ ht]
      rw [heq]
      exact K.mul_mem (K.mul_mem (h12 t) (h21 (-t⁻¹))) (h12 t)
    have hm1 : (-1 : ZMod p) ≠ 0 := by norm_num
    have heq : diagSL u hu = weylSL u hu * weylSL (-1 : ZMod p) hm1 := by
      apply Subtype.ext; ext i j
      rw [SL2_mul_apply]; fin_cases i <;> fin_cases j <;> simp [diagSL, weylSL]
    rw [heq]
    exact K.mul_mem (hW u hu) (hW (-1) hm1)
  -- Gaussian elimination on M = [[a, b], [c, d]] with a*d - b*c = 1
  let a := M.1 0 0; let b := M.1 0 1; let c := M.1 1 0; let d := M.1 1 1
  have hdet : a * d - b * c = 1 := by
    have := M.2; rw [Matrix.det_fin_two] at this; exact this
  by_cases ha : a ≠ 0
  · have heq : M = E21 (c * a⁻¹) * diagSL a ha * E12 (a⁻¹ * b) := by
      apply Subtype.ext; ext i j
      simp only [SL2_mul_apply]
      fin_cases i <;> fin_cases j
      · simp [E21, E12, diagSL, a]
      · simp [E21, E12, diagSL, b, ← mul_assoc, mul_inv_cancel₀ ha]
      · simp [E21, E12, diagSL, c, mul_assoc, inv_mul_cancel₀ ha]
      · simp only [E21, E12, diagSL, Matrix.of_apply,
          Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
          mul_zero, add_zero, zero_add, mul_one, one_mul, Fin.mk_one]
        change d = c * a⁻¹ * a * (a⁻¹ * b) + a⁻¹
        field_simp [ha]
        linear_combination hdet
    rw [heq]
    exact K.mul_mem (K.mul_mem (h21 _) (hD a ha)) (h12 _)
  · push Not at ha
    have hc : c ≠ 0 := by intro hc0; rw [ha, hc0] at hdet; simp at hdet
    have hM' : E12 1 * M ∈ K := by
      let M' := E12 1 * M
      have ha' : M'.1 0 0 ≠ 0 := by
        change (E12 (1 : ZMod p) * M).1 0 0 ≠ 0
        rw [SL2_mul_apply]
        simp only [E12, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, one_mul]
        change a + c ≠ 0
        rw [ha, zero_add]; exact hc
      let a' := M'.1 0 0; let b' := M'.1 0 1; let c' := M'.1 1 0; let d' := M'.1 1 1
      have ha'' : a' ≠ 0 := ha'
      have hdet' : a' * d' - b' * c' = 1 := by
        have := M'.2; rw [Matrix.det_fin_two] at this; exact this
      have heq' : M' = E21 (c' * a'⁻¹) * diagSL a' ha'' * E12 (a'⁻¹ * b') := by
        apply Subtype.ext; ext i j
        simp only [SL2_mul_apply]
        fin_cases i <;> fin_cases j
        · simp [E21, E12, diagSL, a']
        · simp [E21, E12, diagSL, b', ← mul_assoc, mul_inv_cancel₀ ha'']
        · simp [E21, E12, diagSL, c', mul_assoc, inv_mul_cancel₀ ha'']
        · simp only [E21, E12, diagSL, Matrix.of_apply,
            Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
            mul_zero, add_zero, zero_add, mul_one, one_mul, Fin.mk_one]
          change d' = c' * a'⁻¹ * a' * (a'⁻¹ * b') + a'⁻¹
          field_simp [ha'']
          linear_combination hdet'
      rw [show E12 (1 : ZMod p) * M = M' from rfl, heq']
      exact K.mul_mem (K.mul_mem (h21 _) (hD a' ha'')) (h12 _)
    have hinv : E12 (-1) * (E12 1 * M) = M := by
      rw [← mul_assoc, E12_add, neg_add_cancel]
      have : E12 (0 : ZMod p) = 1 := by
        apply Subtype.ext; ext i j; rw [SL2_one_val]; fin_cases i <;> fin_cases j <;> simp [E12]
      rw [this, one_mul]
    rw [← hinv]
    exact K.mul_mem (h12 (-1)) hM'

/-- Swap automorphism `σ : SL2 p ≃* SL2 p` conjugating `E12 x ↔ E21 x`. -/
def swapAut (p : ℕ) : SL2 p ≃* SL2 p where
  toFun M := ⟨!![M.1 1 1, M.1 1 0; M.1 0 1, M.1 0 0], by
    have h := M.2; rw [Matrix.det_fin_two] at h ⊢; simp; linear_combination h⟩
  invFun M := ⟨!![M.1 1 1, M.1 1 0; M.1 0 1, M.1 0 0], by
    have h := M.2; rw [Matrix.det_fin_two] at h ⊢; simp; linear_combination h⟩
  left_inv M := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  right_inv M := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' M N := by
    apply Subtype.ext; ext i j
    change (!![(M * N).1 1 1, (M * N).1 1 0; (M * N).1 0 1, (M * N).1 0 0] : Matrix (Fin 2) (Fin 2) (ZMod p)) i j =
      (!![M.1 1 1, M.1 1 0; M.1 0 1, M.1 0 0] * !![N.1 1 1, N.1 1 0; N.1 0 1, N.1 0 0]) i j
    fin_cases i <;> fin_cases j <;>
      simp [SL2_mul_apply, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

lemma swapAut_E12 (p : ℕ) (x : ZMod p) : swapAut p (E12 x) = E21 x := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl

lemma swapAut_E21 (p : ℕ) (x : ZMod p) : swapAut p (E21 x) = E12 x := by
  apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl

/-! ### Part 6: Foster trace inequality on any finite subgraph (ZERO connectivity needed!) -/

/-- For any finite type `V` (nonempty) and finite set of directed edges `E` (`src, dst : E → V`)
inside a Cayley graph `(G, S)`, the sum over `e : E` of `freeR S (src e) (dst e)` is at most
`Fintype.card V - 1`. -/
lemma foster_strip_bound {G : Type} [Group G] (S : Finset G)
    {V E : Type} [Fintype V] [DecidableEq V] [Nonempty V] [Fintype E] [DecidableEq E]
    (vMap : V → G) (hv_inj : Function.Injective vMap)
    (src dst : E → V)
    (hedge : ∀ e : E, (vMap (src e))⁻¹ * vMap (dst e) ∈ S)
    (hS_sym : ∀ s ∈ S, s⁻¹ ∈ S)
    (he_inj : ∀ e1 e2 : E, (src e1, dst e1) = (src e2, dst e2) → e1 = e2)
    (he_no_rev : ∀ e1 e2 : E, (src e1, dst e1) ≠ (dst e2, src e2)) :
    ∑ e : E, freeR S (vMap (src e)) (vMap (dst e)) ≤ (Fintype.card V : ℝ) - 1 := by
  classical
  let B : EuclideanSpace ℝ E →ₗ[ℝ] (V → ℝ) :=
    { toFun := fun f v => ∑ e : E, ((if src e = v then f e else 0) - (if dst e = v then f e else 0))
      map_add' := fun f g => by
        ext v
        simp only [Pi.add_apply, PiLp.add_apply, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring
      map_smul' := fun c f => by
        ext v
        simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro e _; split_ifs <;> ring }
  let sumMap : (V → ℝ) →ₗ[ℝ] ℝ :=
    { toFun := fun x => ∑ v : V, x v
      map_add' := fun x y => by simp [Finset.sum_add_distrib]
      map_smul' := fun c x => by simp [Finset.mul_sum] }
  let ZeroSum : Submodule ℝ (V → ℝ) := LinearMap.ker sumMap
  have hrange_le : LinearMap.range B ≤ ZeroSum := by
    rintro _ ⟨f, rfl⟩
    change ∑ v : V, B f v = 0
    simp only [B, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero; intro e _
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.sum_ite_eq]
    simp
  have hdim_zero : Module.finrank ℝ ZeroSum ≤ Fintype.card V - 1 := by
    have hsurj : Function.Surjective sumMap := by
      obtain ⟨v0⟩ := ‹Nonempty V›
      intro c
      refine ⟨fun v => if v = v0 then c else 0, ?_⟩
      change ∑ v : V, (if v = v0 then c else 0) = c
      rw [Finset.sum_ite_eq' Finset.univ v0]; simp
    have hrank := LinearMap.finrank_range_add_finrank_ker sumMap
    have hrange_top : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr hsurj
    rw [hrange_top, finrank_top, Module.finrank_self, Module.finrank_pi] at hrank
    change 1 + Module.finrank ℝ ZeroSum = Fintype.card V at hrank
    omega
  let W : Submodule ℝ (EuclideanSpace ℝ E) := (LinearMap.ker B)ᗮ
  have hdim_W : Module.finrank ℝ W ≤ Fintype.card V - 1 := by
    have hker_W : LinearMap.ker (B.domRestrict W) = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro ⟨x, hxW⟩ hxker
      have hxK : x ∈ LinearMap.ker B := hxker
      have h0 : x = 0 := inner_self_eq_zero.mp (hxW x hxK)
      exact Subtype.ext h0
    have h1 : Module.finrank ℝ W = Module.finrank ℝ (LinearMap.range (B.domRestrict W)) := by
      have := LinearMap.finrank_range_add_finrank_ker (B.domRestrict W)
      rw [hker_W, finrank_bot, add_zero] at this
      exact this.symm
    have hsub : LinearMap.range (B.domRestrict W) ≤ ZeroSum := by
      rintro _ ⟨⟨x, _⟩, rfl⟩
      exact hrange_le ⟨x, rfl⟩
    have h2 : Module.finrank ℝ (LinearMap.range (B.domRestrict W)) ≤ Module.finrank ℝ ZeroSum :=
      Submodule.finrank_mono hsub
    omega
  let P : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
    W.subtypeL.comp W.orthogonalProjectionOnto
  have hflow_bound : ∀ e : E,
      freeR S (vMap (src e)) (vMap (dst e)) ≤ ‖P (EuclideanSpace.single e 1)‖ ^ 2 := by
    intro e0
    let w : EuclideanSpace ℝ E := P (EuclideanSpace.single e0 1)
    have hdiff_ker : EuclideanSpace.single e0 1 - w ∈ LinearMap.ker B := by
      have h1 : EuclideanSpace.single e0 1 - w ∈ Wᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (EuclideanSpace.single e0 1)
      have h2 : Wᗮ = LinearMap.ker B := Submodule.orthogonal_orthogonal (LinearMap.ker B)
      rwa [h2] at h1
    have hBw : B w = B (EuclideanSpace.single e0 1) := by
      have : B (EuclideanSpace.single e0 1 - w) = 0 := hdiff_ker
      rw [map_sub, sub_eq_zero] at this
      exact this.symm
    let cur : Current G :=
      ∑ e : E, w e • (Finsupp.single (vMap (src e), vMap (dst e)) (1 : ℝ) -
        Finsupp.single (vMap (dst e), vMap (src e)) (1 : ℝ))
    have hcur_apply : ∀ a b : G,
        cur (a, b) = ∑ e : E,
          ((if vMap (src e) = a ∧ vMap (dst e) = b then w e else 0) -
           (if vMap (dst e) = a ∧ vMap (src e) = b then w e else 0)) := by
      intro a b
      simp only [cur, Finsupp.finsetSum_apply, Finsupp.smul_apply, Finsupp.sub_apply,
        Finsupp.single_apply, smul_eq_mul, Prod.mk.injEq]
      apply Finset.sum_congr rfl; intro e _
      split_ifs <;> ring
    have hanti : ∀ a b : G, cur (a, b) = -cur (b, a) := by
      intro a b
      rw [hcur_apply a b, hcur_apply b a, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro e _
      have h1' : (vMap (dst e) = b ∧ vMap (src e) = a) ↔ (vMap (src e) = a ∧ vMap (dst e) = b) := and_comm
      have h2' : (vMap (src e) = b ∧ vMap (dst e) = a) ↔ (vMap (dst e) = a ∧ vMap (src e) = b) := and_comm
      simp only [h1', h2']
      ring
    have hsupp_S : ∀ p ∈ cur.support, p.1⁻¹ * p.2 ∈ S := by
      intro ⟨a, b⟩ hp
      rw [Finsupp.mem_support_iff, hcur_apply a b] at hp
      have hex : ∃ e : E, (vMap (src e) = a ∧ vMap (dst e) = b) ∨
          (vMap (dst e) = a ∧ vMap (src e) = b) := by
        by_contra hno; push Not at hno
        apply hp
        apply Finset.sum_eq_zero; intro e _
        rw [if_neg (not_and.mpr (hno e).1), if_neg (not_and.mpr (hno e).2), sub_zero]
      rcases hex with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
      · exact hedge e
      · have h1 := hS_sym _ (hedge e)
        simpa using h1
    have hnet_cur : ∀ g : G, net cur g =
        (if g = vMap (src e0) then (1 : ℝ) else 0) - (if g = vMap (dst e0) then 1 else 0) := by
      intro g
      have hnet_sum : net cur g =
          ∑ e : E, ((if vMap (src e) = g then w e else 0) - (if vMap (dst e) = g then w e else 0)) := by
        unfold net
        let F : Current G →ₗ[ℝ] ℝ :=
          { toFun := fun c => c.sum (fun p i => if p.1 = g then i else 0)
            map_add' := fun c1 c2 =>
              Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)
            map_smul' := fun r c => by
              simp only [RingHom.id_apply, smul_eq_mul]
              rw [Finsupp.sum_smul_index' (fun _ => by simp)]
              simp only [Finsupp.sum, Finset.mul_sum]
              apply Finset.sum_congr rfl; intro p _; split_ifs <;> ring }
        change F cur = _
        simp only [cur, map_sum, map_smul, map_sub, smul_eq_mul]
        apply Finset.sum_congr rfl; intro e _
        have hs_f : ∀ a b : G, F (Finsupp.single (a, b) (1 : ℝ)) = if a = g then 1 else 0 := by
          intro a b
          change (Finsupp.single (a, b) (1 : ℝ)).sum (fun p i => if p.1 = g then i else 0) = _
          rw [Finsupp.sum_single_index (by simp)]
        rw [hs_f, hs_f]
        split_ifs <;> ring
      rw [hnet_sum]
      by_cases hg : ∃ v : V, vMap v = g
      · rcases hg with ⟨v, rfl⟩
        have heq1 : (∑ e : E, ((if vMap (src e) = vMap v then w e else 0) -
            (if vMap (dst e) = vMap v then w e else 0))) = B w v := by
          apply Finset.sum_congr rfl; intro e _
          simp [hv_inj.eq_iff]
        rw [heq1, hBw]
        change (∑ e : E, ((if src e = v then (EuclideanSpace.single e0 (1 : ℝ)) e else 0) -
          (if dst e = v then (EuclideanSpace.single e0 (1 : ℝ)) e else 0))) = _
        rw [Finset.sum_sub_distrib]
        have hs1 : (∑ e : E, if src e = v then (EuclideanSpace.single e0 (1 : ℝ)) e else 0) =
            if src e0 = v then 1 else 0 := by
          rw [Finset.sum_eq_single e0]
          · simp
          · intro e _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ e0) h
        have hs2 : (∑ e : E, if dst e = v then (EuclideanSpace.single e0 (1 : ℝ)) e else 0) =
            if dst e0 = v then 1 else 0 := by
          rw [Finset.sum_eq_single e0]
          · simp
          · intro e _ hne; simp [hne]
          · intro h; exact absurd (Finset.mem_univ e0) h
        rw [hs1, hs2]
        simp [hv_inj.eq_iff, eq_comm]
      · push Not at hg
        have h0 : ∑ e : E, ((if vMap (src e) = g then w e else 0) -
            (if vMap (dst e) = g then w e else 0)) = 0 := by
          apply Finset.sum_eq_zero; intro e _
          rw [if_neg (hg (src e)), if_neg (hg (dst e)), sub_self]
        rw [h0, if_neg (Ne.symm (hg (src e0))), if_neg (Ne.symm (hg (dst e0))), sub_self]
    -- Compute energy cur = ‖w‖^2!
    have henergy_eq : energy cur = ‖w‖ ^ 2 := by
      let fwdImg : Finset (G × G) := Finset.univ.image (fun e : E => (vMap (src e), vMap (dst e)))
      let bwdImg : Finset (G × G) := Finset.univ.image (fun e : E => (vMap (dst e), vMap (src e)))
      have hdisj : Disjoint fwdImg bwdImg := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rcases Finset.mem_image.mp hp1 with ⟨e1, _, rfl⟩
        rcases Finset.mem_image.mp hp2 with ⟨e2, _, h⟩
        exact he_no_rev e1 e2 (Prod.ext (hv_inj (congrArg Prod.fst h).symm)
          (hv_inj (congrArg Prod.snd h).symm))
      have hsupp_sub : cur.support ⊆ fwdImg ∪ bwdImg := by
        intro ⟨a, b⟩ hp
        rw [Finsupp.mem_support_iff, hcur_apply a b] at hp
        have hex : ∃ e : E, (vMap (src e) = a ∧ vMap (dst e) = b) ∨
            (vMap (dst e) = a ∧ vMap (src e) = b) := by
          by_contra hno; push Not at hno
          apply hp; apply Finset.sum_eq_zero; intro e _
          rw [if_neg (not_and.mpr (hno e).1), if_neg (not_and.mpr (hno e).2), sub_zero]
        rcases hex with ⟨e, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨e, Finset.mem_univ _, rfl⟩)
      have hval_fwd : ∀ e : E, cur (vMap (src e), vMap (dst e)) = w e := by
        intro e
        rw [hcur_apply, Finset.sum_eq_single e]
        · have hne : ¬ (vMap (dst e) = vMap (src e) ∧ vMap (src e) = vMap (dst e)) := by
            intro h; exact he_no_rev e e (Prod.ext (hv_inj h.2) (hv_inj h.1))
          rw [if_pos ⟨rfl, rfl⟩, if_neg hne, sub_zero]
        · intro e' _ hne
          have h1 : ¬ (vMap (src e') = vMap (src e) ∧ vMap (dst e') = vMap (dst e)) := fun h =>
            hne (he_inj e' e (Prod.ext (hv_inj h.1) (hv_inj h.2)))
          have h2 : ¬ (vMap (dst e') = vMap (src e) ∧ vMap (src e') = vMap (dst e)) := fun h =>
            he_no_rev e e' (Prod.ext (hv_inj h.1.symm) (hv_inj h.2.symm))
          rw [if_neg h1, if_neg h2, sub_self]
        · intro h; exact absurd (Finset.mem_univ e) h
      have hval_bwd : ∀ e : E, cur (vMap (dst e), vMap (src e)) = -w e := fun e => by
        rw [hanti, hval_fwd]
      have hsum_eq : ∑ p ∈ cur.support, (cur p) ^ 2 = ∑ p ∈ fwdImg ∪ bwdImg, (cur p) ^ 2 := by
        refine Finset.sum_subset hsupp_sub ?_
        intro p _ hp
        rw [Finsupp.notMem_support_iff.mp hp]; ring
      unfold energy
      rw [Finsupp.sum, hsum_eq, Finset.sum_union hdisj]
      have hf_inj : Function.Injective (fun e : E => (vMap (src e), vMap (dst e))) := fun e1 e2 h =>
        he_inj e1 e2 (Prod.ext (hv_inj (congrArg Prod.fst h)) (hv_inj (congrArg Prod.snd h)))
      have hb_inj : Function.Injective (fun e : E => (vMap (dst e), vMap (src e))) := fun e1 e2 h =>
        he_inj e1 e2 (Prod.ext (hv_inj (congrArg Prod.snd h)) (hv_inj (congrArg Prod.fst h)))
      have hs_fwd : ∑ p ∈ fwdImg, (cur p) ^ 2 = ∑ e : E, (w e) ^ 2 := by
        rw [Finset.sum_image (fun e1 _ e2 _ h => hf_inj h)]
        exact Finset.sum_congr rfl fun e _ => by rw [hval_fwd]
      have hs_bwd : ∑ p ∈ bwdImg, (cur p) ^ 2 = ∑ e : E, (w e) ^ 2 := by
        rw [Finset.sum_image (fun e1 _ e2 _ h => hb_inj h)]
        exact Finset.sum_congr rfl fun e _ => by rw [hval_bwd, neg_sq]
      rw [hs_fwd, hs_bwd, EuclideanSpace.norm_sq_eq]
      simp only [Real.norm_eq_abs, sq_abs]
      ring
    calc freeR S (vMap (src e0)) (vMap (dst e0))
        ≤ energy cur := freeR_le_energy ⟨hanti, hsupp_S, hnet_cur⟩
      _ = ‖w‖ ^ 2 := henergy_eq
  -- Now sum ‖P (single e 1)‖^2 = Trace(P) = finrank W ≤ card V - 1!
  have htrace_eq : ∑ e : E, ‖P (EuclideanSpace.single e 1)‖ ^ 2 = (Module.finrank ℝ W : ℝ) := by
    let bW : OrthonormalBasis (Fin (Module.finrank ℝ W)) ℝ W := stdOrthonormalBasis ℝ W
    have hnorm_P : ∀ e : E,
        ‖P (EuclideanSpace.single e 1)‖ ^ 2 =
          ∑ i : Fin (Module.finrank ℝ W), (@inner ℝ (EuclideanSpace ℝ E) _ (bW i : EuclideanSpace ℝ E) (EuclideanSpace.single e 1)) ^ 2 := by
      intro e
      have h1 : ‖P (EuclideanSpace.single e 1)‖ ^ 2 = ‖W.orthogonalProjectionOnto (EuclideanSpace.single e 1)‖ ^ 2 := rfl
      rw [h1, ← bW.sum_sq_norm_inner_right (W.orthogonalProjectionOnto (EuclideanSpace.single e 1))]
      apply Finset.sum_congr rfl
      intro i _
      rw [Real.norm_eq_abs, sq_abs]
      congr 1
      have hdiff : EuclideanSpace.single e 1 -
          (W.orthogonalProjectionOnto (EuclideanSpace.single e 1) : EuclideanSpace ℝ E) ∈ Wᗮ :=
        Submodule.sub_starProjection_mem_orthogonal (EuclideanSpace.single e 1)
      have horth : @inner ℝ (EuclideanSpace ℝ E) _ (bW i : EuclideanSpace ℝ E)
          (EuclideanSpace.single e 1 -
            (W.orthogonalProjectionOnto (EuclideanSpace.single e 1) : EuclideanSpace ℝ E)) = 0 :=
        hdiff (bW i : EuclideanSpace ℝ E) (bW i).2
      rw [inner_sub_right, sub_eq_zero] at horth
      exact horth.symm
    simp_rw [hnorm_P]
    rw [Finset.sum_comm]
    have hunit : ∀ i : Fin (Module.finrank ℝ W),
        ∑ e : E, (@inner ℝ (EuclideanSpace ℝ E) _ (bW i : EuclideanSpace ℝ E) (EuclideanSpace.single e 1)) ^ 2 = 1 := by
      intro i
      have hinner : ∀ e : E,
          @inner ℝ (EuclideanSpace ℝ E) _ (bW i : EuclideanSpace ℝ E) (EuclideanSpace.single e 1) =
            (bW i : EuclideanSpace ℝ E) e := fun e => by
        rw [EuclideanSpace.inner_single_right]; simp
      simp_rw [hinner]
      have hnorm1 : ‖(bW i : EuclideanSpace ℝ E)‖ = 1 := bW.orthonormal.1 i
      have hsq : ‖(bW i : EuclideanSpace ℝ E)‖ ^ 2 = 1 := by rw [hnorm1]; norm_num
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp [hunit]
  calc ∑ e : E, freeR S (vMap (src e)) (vMap (dst e))
      ≤ ∑ e : E, ‖P (EuclideanSpace.single e 1)‖ ^ 2 := Finset.sum_le_sum fun e _ => hflow_bound e
    _ = (Module.finrank ℝ W : ℝ) := htrace_eq
    _ ≤ ((Fintype.card V - 1 : ℕ) : ℝ) := by exact_mod_cast hdim_W
    _ = (Fintype.card V : ℝ) - 1 := by
        rw [Nat.cast_sub Fintype.card_pos, Nat.cast_one]

/-! ### Part 7: Equivariance of `freeR` under group automorphisms & left translation -/

lemma freeR_left_mul {G : Type} [Group G] (S : Finset G) (u x y : G) :
    freeR S (u * x) (u * y) = freeR S x y := by
  classical
  have hmem : ∀ (v a b : G) (t : ℝ), t ∈ energies S a b (fun _ => True) →
      t ∈ energies S (v * a) (v * b) (fun _ => True) := by
    rintro v a b _ ⟨f, hf, _, rfl⟩
    let eProd : (G × G) ≃ (G × G) := (Equiv.mulLeft v).prodCongr (Equiv.mulLeft v)
    let g : Current G := f.mapDomain eProd
    have hg_apply : ∀ p1 p2 : G, g (p1, p2) = f (v⁻¹ * p1, v⁻¹ * p2) := by
      intro p1 p2
      have : (p1, p2) = eProd (v⁻¹ * p1, v⁻¹ * p2) := by simp [eProd]
      conv_lhs => rw [this]
      exact Finsupp.mapDomain_apply eProd.injective f _
    refine ⟨g, ⟨?_, ?_, ?_⟩, trivial, ?_⟩
    · intro p1 p2; rw [hg_apply, hg_apply, hf.1]
    · intro p hp
      have hp' : (v⁻¹ * p.1, v⁻¹ * p.2) ∈ f.support := by
        rw [Finsupp.mem_support_iff] at hp ⊢; rwa [← hg_apply p.1 p.2]
      have h1 := hf.2.1 _ hp'
      simpa [mul_assoc] using h1
    · intro w
      unfold net
      rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)]
      have heq : f.sum (fun p i => if (eProd p).1 = w then i else 0) = net f (v⁻¹ * w) := by
        unfold net
        apply Finset.sum_congr rfl; intro p _
        have : (eProd p).1 = w ↔ p.1 = v⁻¹ * w := by
          change v * p.1 = w ↔ p.1 = v⁻¹ * w
          exact ⟨fun h => by rw [← h, inv_mul_cancel_left], fun h => by rw [h, mul_inv_cancel_left]⟩
        simp [this]
      rw [heq, hf.2.2 (v⁻¹ * w)]
      have h1 : v⁻¹ * w = a ↔ w = v * a := ⟨fun h => by rw [← h, mul_inv_cancel_left], fun h => by rw [h, inv_mul_cancel_left]⟩
      have h2 : v⁻¹ * w = b ↔ w = v * b := ⟨fun h => by rw [← h, mul_inv_cancel_left], fun h => by rw [h, inv_mul_cancel_left]⟩
      simp [h1, h2]
    · unfold energy; congr 1
      exact Finsupp.sum_mapDomain_index_inj eProd.injective
  unfold freeR
  congr 1
  ext t
  constructor
  · intro ht; simpa using hmem u⁻¹ (u * x) (u * y) t ht
  · exact hmem u x y t

/-! ### Part 8: Assembly of Clause 2 and Final Theorem -/

lemma clause2 (r : ℕ) (hr : 0 < r) :
    ∃ (G : Type) (_ : Group G) (S : Finset G),
      marking S ∧ S.card = 4 ∧ finiteByZ G ∧
      ∃ s ∈ S, finiteR S 1 s r = 1 ∧ freeR S 1 s ≤ 1 / 2 := by
  classical
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (2 * 3 ^ (2 * r + 2) + 5)
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp5 : 5 ≤ p := by omega
  have hp2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have : p ≤ 2 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  have hp3_ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using h)
    have : p ≤ 3 := Nat.le_of_dvd (by norm_num) hdvd
    omega
  let H := SL2 p
  let G := H × Multiplicative ℤ
  let a : H := E12 (2 : ZMod p)
  let b : H := E21 (2 : ZMod p)
  let z1 : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
  let s1 : G := (a, z1)
  let s2 : G := (b, z1)
  let S : Finset G := {s1, s1⁻¹, s2, s2⁻¹}
  have hz1_ne : z1 ≠ 1 := by decide
  have hz1_ne_inv : z1 ≠ z1⁻¹ := by decide
  have ha_ne_b : a ≠ b := by
    intro h
    have h01 := congrArg (fun M : SL2 p => M.1 0 1) h
    simp [a, b, E12, E21] at h01
    exact hp2_ne h01
  have hS_card : S.card = 4 := by
    have h12 : s1 ≠ s1⁻¹ := fun h => hz1_ne_inv (congrArg Prod.snd h)
    have h13 : s1 ≠ s2 := fun h => ha_ne_b (congrArg Prod.fst h)
    have h14 : s1 ≠ s2⁻¹ := fun h => hz1_ne_inv (congrArg Prod.snd h)
    have h23 : s1⁻¹ ≠ s2 := fun h => hz1_ne_inv (congrArg Prod.snd h).symm
    have h24 : s1⁻¹ ≠ s2⁻¹ := fun h => ha_ne_b (inv_injective (congrArg Prod.fst h))
    have h34 : s2 ≠ s2⁻¹ := fun h => hz1_ne_inv (congrArg Prod.snd h)
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp [h12, h13, h14, h23, h24, h34]
  have hS_no1 : (1 : G) ∉ S := by
    simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h; exact hz1_ne (congrArg Prod.snd h).symm
    · intro h; exact hz1_ne (inv_eq_one.mp (congrArg Prod.snd h).symm)
    · intro h; exact hz1_ne (congrArg Prod.snd h).symm
    · intro h; exact hz1_ne (inv_eq_one.mp (congrArg Prod.snd h).symm)
  have hS_sym : ∀ s ∈ S, s⁻¹ ∈ S := by
    intro s hs
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
    rcases hs with rfl | rfl | rfl | rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl (inv_inv s1)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inl (inv_inv s2)))
  -- Show Subgroup.closure S = ⊤ so ∀ x, ∃ k, x ∈ ball S k
  have hclosure : Subgroup.closure (S : Set G) = ⊤ := by
    let K : Subgroup G := Subgroup.closure (S : Set G)
    have hs1K : s1 ∈ K := Subgroup.subset_closure (by simp [S])
    have hs2K : s2 ∈ K := Subgroup.subset_closure (by simp [S])
    -- Projection of K to H contains a = E12 2 and b = E21 2, hence all E12 x and E21 y, hence all of H!
    let projK : Subgroup H := K.map (MonoidHom.fst H (Multiplicative ℤ))
    have hE12_proj : ∀ x : ZMod p, E12 x ∈ projK := by
      intro x
      let k : ℕ := (x * (2 : ZMod p)⁻¹).val
      have hk : (k : ZMod p) * 2 = x := by
        dsimp only [k]; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hp2_ne, mul_one]
      refine ⟨s1 ^ k, K.pow_mem hs1K k, ?_⟩
      change a ^ k = E12 x
      rw [E12_pow_nat, hk]
    have hE21_proj : ∀ y : ZMod p, E21 y ∈ projK := by
      intro y
      let k : ℕ := (y * (2 : ZMod p)⁻¹).val
      have hk : (k : ZMod p) * 2 = y := by
        dsimp only [k]; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hp2_ne, mul_one]
      refine ⟨s2 ^ k, K.pow_mem hs2K k, ?_⟩
      change b ^ k = E21 y
      rw [E21_pow_nat, hk]
    have hproj_top : ∀ M : H, ∃ z : Multiplicative ℤ, (M, z) ∈ K := by
      intro M
      have hM : M ∈ projK := mem_closure_E12_E21 projK hE12_proj hE21_proj M
      rcases hM with ⟨⟨M', z⟩, hK, rfl⟩
      exact ⟨z, hK⟩
    -- Commutators of elements in K kill the ℤ coordinate!
    have hcomm_in : ∀ g h : H, (g * h * g⁻¹ * h⁻¹, (1 : Multiplicative ℤ)) ∈ K := by
      intro g h
      obtain ⟨zg, hzg⟩ := hproj_top g
      obtain ⟨zh, hzh⟩ := hproj_top h
      have hprod := K.mul_mem (K.mul_mem (K.mul_mem hzg hzh) (K.inv_mem hzg)) (K.inv_mem hzh)
      have hz_eq : zg * zh * zg⁻¹ * zh⁻¹ = 1 := by
        rw [mul_comm zg zh, mul_assoc zh, mul_inv_cancel, mul_one, mul_inv_cancel]
      have hpair : (g, zg) * (h, zh) * (g, zg)⁻¹ * (h, zh)⁻¹ = (g * h * g⁻¹ * h⁻¹, 1) := by
        exact Prod.ext rfl hz_eq
      rwa [hpair] at hprod
    -- Use D(2) to get (E12 x, 1) ∈ K and (E21 y, 1) ∈ K!
    let D2 : SL2 p := diagSL (2 : ZMod p) hp2_ne
    let D2i : SL2 p := diagSL (2 : ZMod p)⁻¹ (inv_ne_zero hp2_ne)
    have hD2_inv : D2⁻¹ = D2i := by
      symm; apply eq_inv_of_mul_eq_one_right
      apply Subtype.ext; ext i j
      rw [SL2_mul_apply, SL2_one_val]
      fin_cases i <;> fin_cases j <;> simp [D2, D2i, diagSL, mul_inv_cancel₀ hp2_ne, inv_mul_cancel₀ hp2_ne]
    have hD2i_inv : D2i⁻¹ = D2 := by
      symm; apply eq_inv_of_mul_eq_one_right
      apply Subtype.ext; ext i j
      rw [SL2_mul_apply, SL2_one_val]
      fin_cases i <;> fin_cases j <;> simp [D2, D2i, diagSL, mul_inv_cancel₀ hp2_ne, inv_mul_cancel₀ hp2_ne]
    have hE12_inv : ∀ t : ZMod p, (E12 t)⁻¹ = E12 (-t) := fun t => by
      symm; apply eq_inv_of_mul_eq_one_right
      rw [E12_add, add_neg_cancel]
      apply Subtype.ext; ext i j; rw [SL2_one_val]; fin_cases i <;> fin_cases j <;> simp [E12]
    have hE21_inv : ∀ t : ZMod p, (E21 t)⁻¹ = E21 (-t) := fun t => by
      symm; apply eq_inv_of_mul_eq_one_right
      rw [E21_add, add_neg_cancel]
      apply Subtype.ext; ext i j; rw [SL2_one_val]; fin_cases i <;> fin_cases j <;> simp [E21]
    have hE12_K0 : ∀ x : ZMod p, (E12 x, (1 : Multiplicative ℤ)) ∈ K := by
      intro x
      have heq : D2 * E12 (x * (3 : ZMod p)⁻¹) * D2⁻¹ * (E12 (x * (3 : ZMod p)⁻¹))⁻¹ = E12 x := by
        rw [hD2_inv, hE12_inv]
        apply Subtype.ext; ext i j
        change (((D2 : SL2 p) * E12 (x * (3 : ZMod p)⁻¹) * D2i * E12 (-(x * (3 : ZMod p)⁻¹))).1 i j) =
          (E12 x).1 i j
        simp only [SL2_mul_apply]
        fin_cases i <;> fin_cases j
        · simp [D2, D2i, diagSL, E12, mul_inv_cancel₀ hp2_ne]
        · simp only [D2, D2i, diagSL, E12, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one,
            inv_inv, Fin.mk_zero, Fin.mk_one]
          have h3 : ((2 : ZMod p) * 2 - 1) * (3 : ZMod p)⁻¹ = 1 := by
            have : (2 : ZMod p) * 2 - 1 = 3 := by norm_num
            rw [this, mul_inv_cancel₀ hp3_ne]
          calc 2 * 2⁻¹ * -(x * 3⁻¹) + 2 * (x * 3⁻¹) * 2
              = x * ((2 * 2 - 1) * 3⁻¹) := by rw [mul_inv_cancel₀ hp2_ne]; ring
            _ = x := by rw [h3, mul_one]
        · simp [D2, D2i, diagSL, E12]
        · simp [D2, D2i, diagSL, E12, inv_mul_cancel₀ hp2_ne]
      rw [← heq]
      exact hcomm_in D2 (E12 (x * (3 : ZMod p)⁻¹))
    have hE21_K0 : ∀ y : ZMod p, (E21 y, (1 : Multiplicative ℤ)) ∈ K := by
      intro y
      have heq : D2i * E21 (y * (3 : ZMod p)⁻¹) * D2i⁻¹ * (E21 (y * (3 : ZMod p)⁻¹))⁻¹ = E21 y := by
        rw [hD2i_inv, hE21_inv]
        apply Subtype.ext; ext i j
        change (((D2i : SL2 p) * E21 (y * (3 : ZMod p)⁻¹) * D2 * E21 (-(y * (3 : ZMod p)⁻¹))).1 i j) =
          (E21 y).1 i j
        simp only [SL2_mul_apply]
        fin_cases i <;> fin_cases j
        · simp [D2i, D2, diagSL, E21, inv_mul_cancel₀ hp2_ne]
        · simp [D2i, D2, diagSL, E21]
        · simp only [D2i, D2, diagSL, E21, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero,
            Matrix.cons_val_one, mul_zero, add_zero, zero_add, mul_one,
            inv_inv, Fin.mk_zero, Fin.mk_one]
          have h3 : ((2 : ZMod p) * 2 - 1) * (3 : ZMod p)⁻¹ = 1 := by
            have : (2 : ZMod p) * 2 - 1 = 3 := by norm_num
            rw [this, mul_inv_cancel₀ hp3_ne]
          calc 2 * (y * 3⁻¹) * 2 + 2 * 2⁻¹ * -(y * 3⁻¹)
              = y * ((2 * 2 - 1) * 3⁻¹) := by rw [mul_inv_cancel₀ hp2_ne]; ring
            _ = y := by rw [h3, mul_one]
        · simp [D2i, D2, diagSL, E21, mul_inv_cancel₀ hp2_ne]
      rw [← heq]
      exact hcomm_in D2i (E21 (y * (3 : ZMod p)⁻¹))
    -- Thus H × {1} ≤ K
    let K0 : Subgroup H := K.comap (MonoidHom.inl H (Multiplicative ℤ))
    have hH_K : ∀ M : H, (M, (1 : Multiplicative ℤ)) ∈ K := fun M =>
      mem_closure_E12_E21 K0 hE12_K0 hE21_K0 M
    -- And (1, z1) = (a⁻¹, 1) * (a, z1) ∈ K
    have hz1_K : ((1 : H), z1) ∈ K := by
      have heq : ((1 : H), z1) = (a⁻¹, 1) * s1 := by
        apply Prod.ext
        · change (1 : H) = a⁻¹ * a; exact (inv_mul_cancel a).symm
        · change z1 = 1 * z1; exact (one_mul z1).symm
      rw [heq]; exact K.mul_mem (hH_K a⁻¹) hs1K
    rw [eq_top_iff]
    rintro ⟨M, z⟩ _
    have h1 : (M, z) = (M, 1) * (1, z) := by simp
    rw [h1]
    refine K.mul_mem (hH_K M) ?_
    have hz_pow : ((1 : H), z) = ((1 : H), z1) ^ (Multiplicative.toAdd z) := by
      ext
      · simp
      · simp [z1]
    rw [hz_pow]
    exact K.zpow_mem hz1_K _
  have hmark : marking S := by
    refine ⟨hS_no1, hS_sym, fun x => ?_⟩
    have hx : x ∈ Subgroup.closure (S : Set G) := hclosure ▸ Subgroup.mem_top x
    refine Subgroup.closure_induction (p := fun y _ => ∃ k, y ∈ ball S k) ?_ ?_ ?_ ?_ hx
    · intro y hy; exact ⟨1, mem_ball_one hy⟩
    · exact ⟨0, one_mem_ball S 0⟩
    · rintro y1 y2 _ _ ⟨k1, hk1⟩ ⟨k2, hk2⟩
      obtain ⟨l1, hl1, hm1, rfl⟩ := (mem_ball_iff_word S k1 y1).mp hk1
      obtain ⟨l2, hl2, hm2, rfl⟩ := (mem_ball_iff_word S k2 y2).mp hk2
      refine ⟨k1 + k2, (mem_ball_iff_word S (k1 + k2) _).mpr ⟨l1 ++ l2, by simp; omega, ?_, by simp⟩⟩
      intro t ht
      rcases List.mem_append.mp ht with ht1 | ht2
      · exact hm1 t ht1
      · exact hm2 t ht2
    · rintro y _ ⟨k, hk⟩
      obtain ⟨l, hl, hm, rfl⟩ := (mem_ball_iff_word S k y).mp hk
      refine ⟨k, (mem_ball_iff_word S k _).mpr ⟨l.reverse.map (·⁻¹), by simp; omega, ?_, invWord_prod l⟩⟩
      intro t ht
      simp only [List.mem_map, List.mem_reverse] at ht
      rcases ht with ⟨z, hz, rfl⟩
      exact hS_sym z (hm z hz)
  have hfinZ : finiteByZ G :=
    ⟨MonoidHom.snd H (Multiplicative ℤ), Prod.snd_surjective, by
      have hker : ((MonoidHom.snd H (Multiplicative ℤ)).ker : Set G) =
          (fun h : H => (h, (1 : Multiplicative ℤ))) '' Set.univ := by
        ext ⟨h, z⟩
        constructor
        · intro hz
          exact ⟨h, Set.mem_univ _, Prod.ext rfl hz.symm⟩
        · rintro ⟨y, _, hy⟩
          exact (congrArg Prod.snd hy).symm
      rw [hker]
      exact Set.finite_univ.image _⟩
  -- Girth > 2*r + 1 via lifting words in S to SL2Z!
  let castHom : SL2Z →* H := Matrix.SpecialLinearGroup.map (Int.castRingHom (ZMod p))
  have hcast_A : castHom matA_Z = a := by
    apply Subtype.ext; ext i j
    change ((Int.castRingHom (ZMod p)) (matA_Z.1 i j)) = a.1 i j
    fin_cases i <;> fin_cases j <;> simp [matA_Z, a, E12]
  have hcast_B : castHom matB_Z = b := by
    apply Subtype.ext; ext i j
    change ((Int.castRingHom (ZMod p)) (matB_Z.1 i j)) = b.1 i j
    fin_cases i <;> fin_cases j <;> simp [matB_Z, b, E21]
  have hgirth : ∀ l : List G, l ≠ [] → l.length ≤ 2 * r + 1 → (∀ t ∈ l, t ∈ S) →
      IsReduced l → l.prod ≠ 1 := by
    intro l hne hlen hmem hred hprod
    let liftGen : G → SL2Z := fun t =>
      if t = s1 then matA_Z
      else if t = s1⁻¹ then matA_Z⁻¹
      else if t = s2 then matB_Z
      else matB_Z⁻¹
    have hlift_mem : ∀ t ∈ l, liftGen t = matA_Z ∨ liftGen t = matA_Z⁻¹ ∨
        liftGen t = matB_Z ∨ liftGen t = matB_Z⁻¹ := fun t _ => by
      dsimp only [liftGen]; split_ifs <;> simp
    have h12 : s1 ≠ s1⁻¹ := fun h => hz1_ne_inv (congrArg Prod.snd h)
    have h13 : s1 ≠ s2 := fun h => ha_ne_b (congrArg Prod.fst h)
    have h14 : s1 ≠ s2⁻¹ := fun h => hz1_ne_inv (congrArg Prod.snd h)
    have h23 : s1⁻¹ ≠ s2 := fun h => hz1_ne_inv (congrArg Prod.snd h).symm
    have h24 : s1⁻¹ ≠ s2⁻¹ := fun h => ha_ne_b (inv_injective (congrArg Prod.fst h))
    have h34 : s2 ≠ s2⁻¹ := fun h => hz1_ne_inv (congrArg Prod.snd h)
    have hlift_s1 : liftGen s1 = matA_Z := by simp [liftGen]
    have hlift_s1i : liftGen s1⁻¹ = matA_Z⁻¹ := by simp [liftGen, h12.symm]
    have hlift_s2 : liftGen s2 = matB_Z := by simp [liftGen, h13.symm, h23.symm]
    have hlift_s2i : liftGen s2⁻¹ = matB_Z⁻¹ := by simp [liftGen, h14.symm, h24.symm, h34.symm]
    have hlift_cast : ∀ t ∈ l, castHom (liftGen t) = t.1 := by
      intro t ht
      have htS := hmem t ht
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at htS
      rcases htS with rfl | rfl | rfl | rfl
      · rw [hlift_s1, hcast_A]
      · rw [hlift_s1i, map_inv, hcast_A]; rfl
      · rw [hlift_s2, hcast_B]
      · rw [hlift_s2i, map_inv, hcast_B]; rfl
    have hlift_inv : ∀ t ∈ S, liftGen t⁻¹ = (liftGen t)⁻¹ := by
      intro t ht
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · rw [hlift_s1, hlift_s1i]
      · rw [inv_inv, hlift_s1, hlift_s1i, inv_inv]
      · rw [hlift_s2, hlift_s2i]
      · rw [inv_inv, hlift_s2, hlift_s2i, inv_inv]
    have hlift_inj : ∀ x ∈ S, ∀ y ∈ S, liftGen x = liftGen y → x = y := by
      have hA_ne_Ai : matA_Z ≠ matA_Z⁻¹ := fun h => by
        have := congrArg (fun M : SL2Z => M.1 0 1) h
        rw [matA_Z_inv] at this; simp [matA_Z] at this
      have hA_ne_B : matA_Z ≠ matB_Z := fun h => by
        have := congrArg (fun M : SL2Z => M.1 0 1) h
        simp [matA_Z, matB_Z] at this
      have hA_ne_Bi : matA_Z ≠ matB_Z⁻¹ := fun h => by
        have := congrArg (fun M : SL2Z => M.1 0 1) h
        rw [matB_Z_inv] at this; simp [matA_Z] at this
      have hAi_ne_B : matA_Z⁻¹ ≠ matB_Z := fun h => by
        have := congrArg (fun M : SL2Z => M.1 0 1) h
        rw [matA_Z_inv] at this; simp [matB_Z] at this
      have hAi_ne_Bi : matA_Z⁻¹ ≠ matB_Z⁻¹ := fun h => by
        have := congrArg (fun M : SL2Z => M.1 0 1) h
        rw [matA_Z_inv, matB_Z_inv] at this; simp at this
      have hB_ne_Bi : matB_Z ≠ matB_Z⁻¹ := fun h => by
        have := congrArg (fun M : SL2Z => M.1 1 0) h
        rw [matB_Z_inv] at this; simp [matB_Z] at this
      intro x hx y hy hxy
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl
      · rfl
      · rw [hlift_s1, hlift_s1i] at hxy; exact absurd hxy hA_ne_Ai
      · rw [hlift_s1, hlift_s2] at hxy; exact absurd hxy hA_ne_B
      · rw [hlift_s1, hlift_s2i] at hxy; exact absurd hxy hA_ne_Bi
      · rw [hlift_s1i, hlift_s1] at hxy; exact absurd hxy.symm hA_ne_Ai
      · rfl
      · rw [hlift_s1i, hlift_s2] at hxy; exact absurd hxy hAi_ne_B
      · rw [hlift_s1i, hlift_s2i] at hxy; exact absurd hxy hAi_ne_Bi
      · rw [hlift_s2, hlift_s1] at hxy; exact absurd hxy.symm hA_ne_B
      · rw [hlift_s2, hlift_s1i] at hxy; exact absurd hxy.symm hAi_ne_B
      · rfl
      · rw [hlift_s2, hlift_s2i] at hxy; exact absurd hxy hB_ne_Bi
      · rw [hlift_s2i, hlift_s1] at hxy; exact absurd hxy.symm hA_ne_Bi
      · rw [hlift_s2i, hlift_s1i] at hxy; exact absurd hxy.symm hAi_ne_Bi
      · rw [hlift_s2i, hlift_s2] at hxy; exact absurd hxy.symm hB_ne_Bi
      · rfl
    let lZ : List SL2Z := l.map liftGen
    have hlZ_red : IsReduced lZ := by
      have haux : ∀ w : List G, (∀ t ∈ w, t ∈ S) → IsReduced w → IsReduced (w.map liftGen) := by
        intro w
        induction w with
        | nil => intros; trivial
        | cons x xs ih =>
          cases xs with
          | nil => intros; trivial
          | cons y ys =>
            intro hm hr'
            refine ⟨?_, ih (fun t ht => hm t (by simp [ht])) hr'.2⟩
            intro h1
            have hxS : x ∈ S := hm x (by simp)
            have hyS : y ∈ S := hm y (by simp)
            have hly : liftGen y = liftGen x⁻¹ := by
              rw [hlift_inv x hxS]
              exact eq_inv_of_mul_eq_one_right h1
            have hy_eq : y = x⁻¹ := hlift_inj y hyS x⁻¹ (hS_sym x hxS) hly
            exact hr'.1 (by rw [hy_eq, mul_inv_cancel])
      exact haux l hmem hred
    have hlZ_ne_one : lZ.prod ≠ 1 :=
      ping_pong_SL2Z lZ (by simp [lZ, hne]) (fun u hu => by
        rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩; exact hlift_mem t ht) hlZ_red
    have hcast_prod : castHom lZ.prod = l.prod.1 := by
      have haux : ∀ w : List G, (∀ t ∈ w, castHom (liftGen t) = t.1) →
          castHom (w.map liftGen).prod = w.prod.1 := by
        intro w
        induction w with
        | nil => intro _; simp
        | cons x xs ih =>
          intro h
          rw [List.map_cons, List.prod_cons, map_mul, h x (by simp),
            ih (fun t ht => h t (by simp [ht])), List.prod_cons, Prod.fst_mul]
      exact haux l hlift_cast
    have hcast_eq1 : castHom lZ.prod = 1 := by rw [hcast_prod, hprod]; rfl
    -- Some entry of lZ.prod - 1 is nonzero in ℤ with abs < p, contradiction!
    have hex_ij : ∃ i j : Fin 2, lZ.prod.1 i j ≠ (1 : Matrix (Fin 2) (Fin 2) ℤ) i j := by
      by_contra hall; push Not at hall
      exact hlZ_ne_one (Subtype.ext (Matrix.ext hall))
    obtain ⟨i, j, hij⟩ := hex_ij
    have hmod0 : ((lZ.prod.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ℤ) : ZMod p) = 0 := by
      have h1 : ((lZ.prod.1 i j : ℤ) : ZMod p) = ((1 : Matrix (Fin 2) (Fin 2) ℤ) i j : ZMod p) := by
        have h2 := congrArg (fun M : H => M.1 i j) hcast_eq1
        change ((lZ.prod.1 i j : ℤ) : ZMod p) = (1 : Matrix (Fin 2) (Fin 2) (ZMod p)) i j at h2
        fin_cases i <;> fin_cases j <;> simpa using h2
      simp [h1]
    have hdvd : (p : ℤ) ∣ lZ.prod.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mp hmod0
    have hne0 : lZ.prod.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j ≠ 0 := sub_ne_zero.mpr hij
    have hp_le_abs : (p : ℤ) ≤ |lZ.prod.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := by
      rcases hdvd with ⟨k, hk⟩
      have hk_ne : k ≠ 0 := fun hk0 => hne0 (by rw [hk, hk0, mul_zero])
      rw [hk, abs_mul, abs_of_nonneg (Nat.cast_nonneg p)]
      have hk1 : (1 : ℤ) ≤ |k| := Int.one_le_abs hk_ne
      nlinarith
    have hbd := entry_bound_SL2Z lZ (fun u hu => by
      rcases List.mem_map.mp hu with ⟨t, ht, rfl⟩; exact hlift_mem t ht) i j
    have hlen_lZ : lZ.length ≤ 2 * r + 1 := by simpa [lZ] using hlen
    have hpow_le : (3 : ℤ) ^ lZ.length ≤ 3 ^ (2 * r + 2) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have h1_le : |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 1 := by
      fin_cases i <;> fin_cases j <;> simp
    have habs_le : |lZ.prod.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j| ≤ 3 ^ (2 * r + 2) + 1 := by
      calc |lZ.prod.1 i j - (1 : Matrix (Fin 2) (Fin 2) ℤ) i j|
          ≤ |lZ.prod.1 i j| + |(1 : Matrix (Fin 2) (Fin 2) ℤ) i j| := abs_sub _ _
        _ ≤ 3 ^ lZ.length + 1 := add_le_add hbd h1_le
        _ ≤ 3 ^ (2 * r + 2) + 1 := by linarith
    have hp_gt : (3 : ℤ) ^ (2 * r + 2) + 1 < (p : ℤ) := by
      have : (2 * 3 ^ (2 * r + 2) + 5 : ℕ) ≤ p := hp_ge
      have hcast : ((2 * 3 ^ (2 * r + 2) + 5 : ℕ) : ℤ) ≤ (p : ℤ) := by exact_mod_cast this
      push_cast at hcast
      have : (0 : ℤ) ≤ 3 ^ (2 * r + 2) := by positivity
      linarith
    linarith
  have hfinR : finiteR S 1 s1 r = 1 :=
    finiteR_eq_one_of_girth hmark (by simp [S]) hr hgirth
  -- Now prove freeR S 1 s1 ≤ 1 / 2 via Foster on strip H × Fin (M + 1)!
  have hfree_eq : freeR S 1 s2 = freeR S 1 s1 := by
    let φ : G ≃* G := (swapAut p).prodCongr (MulEquiv.refl (Multiplicative ℤ))
    have hφ_s1 : φ s1 = s2 := Prod.ext (swapAut_E12 p 2) rfl
    have hφ_s2 : φ s2 = s1 := Prod.ext (swapAut_E21 p 2) rfl
    have hφS : ∀ s ∈ S, φ s ∈ S := by
      intro s hs
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
      rcases hs with rfl | rfl | rfl | rfl
      · rw [hφ_s1]; simp
      · rw [map_inv, hφ_s1]; simp
      · rw [hφ_s2]; simp
      · rw [map_inv, hφ_s2]; simp
    have hφ_eq : freeR S (φ 1) (φ s1) = freeR S 1 s1 := by
      have hmem : ∀ (a b : G) (t : ℝ), t ∈ energies S a b (fun _ => True) →
          t ∈ energies S (φ a) (φ b) (fun _ => True) := by
        rintro a b _ ⟨f, hf, _, rfl⟩
        let eProd : (G × G) ≃ (G × G) := φ.toEquiv.prodCongr φ.toEquiv
        let g : Current G := f.mapDomain eProd
        have hg_apply : ∀ p1 p2 : G, g (p1, p2) = f (φ.symm p1, φ.symm p2) := by
          intro p1 p2
          have : (p1, p2) = eProd (φ.symm p1, φ.symm p2) := by simp [eProd]
          conv_lhs => rw [this]
          exact Finsupp.mapDomain_apply eProd.injective f _
        refine ⟨g, ⟨?_, ?_, ?_⟩, trivial, ?_⟩
        · intro p1 p2; rw [hg_apply, hg_apply, hf.1]
        · intro q hq
          have hq' : (φ.symm q.1, φ.symm q.2) ∈ f.support := by
            rw [Finsupp.mem_support_iff] at hq ⊢; rwa [← hg_apply q.1 q.2]
          have h1 := hφS _ (hf.2.1 _ hq')
          simpa [map_mul, map_inv] using h1
        · intro w
          unfold net
          rw [Finsupp.sum_mapDomain_index (fun _ => by simp) (fun _ _ _ => by split_ifs <;> ring)]
          trans net f (φ.symm w)
          · unfold net
            simp only [Finsupp.sum]
            apply Finset.sum_congr rfl; intro q _
            have hiff : (eProd q).1 = w ↔ q.1 = φ.symm w := by
              change φ q.1 = w ↔ q.1 = φ.symm w
              exact ⟨fun h => by rw [← h, φ.symm_apply_apply], fun h => by rw [h, φ.apply_symm_apply]⟩
            simp [hiff]
          rw [hf.2.2 (φ.symm w)]
          have h1 : φ.symm w = a ↔ w = φ a := ⟨fun h => by rw [← h, φ.apply_symm_apply], fun h => by rw [h, φ.symm_apply_apply]⟩
          have h2 : φ.symm w = b ↔ w = φ b := ⟨fun h => by rw [← h, φ.apply_symm_apply], fun h => by rw [h, φ.symm_apply_apply]⟩
          simp only [h1, h2]
          split_ifs <;> rfl
        · unfold energy; congr 1
          exact Finsupp.sum_mapDomain_index_inj eProd.injective
      unfold freeR
      congr 1; ext t
      constructor
      · intro ht
        have := hmem (φ 1) (φ s1) t ht
        have h1 : φ (φ 1) = 1 := by simp
        have h2 : φ (φ s1) = s1 := by rw [hφ_s1, hφ_s2]
        rwa [h1, h2] at this
      · exact hmem 1 s1 t
    simpa [hφ_s1] using hφ_eq
  have hfree_le : freeR S 1 s1 ≤ 1 / 2 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt (1 / (2 * ε))
    let M1 : ℕ := M + 1
    have hM1_pos : (0 : ℝ) < M1 := Nat.cast_pos.mpr (Nat.succ_pos M)
    let V := H × Fin (M1 + 1)
    let E := H × Fin M1 × Bool
    let vMap : V → G := fun v => (v.1, Multiplicative.ofAdd (v.2.val : ℤ))
    have hv_inj : Function.Injective vMap := by
      rintro ⟨h1, k1⟩ ⟨h2, k2⟩ heq
      have hfst : h1 = h2 := congrArg Prod.fst heq
      have hsnd : (k1.val : ℤ) = (k2.val : ℤ) := by
        have := congrArg (fun g : G => Multiplicative.toAdd g.2) heq
        simpa [vMap] using this
      exact Prod.ext hfst (Fin.ext (by exact_mod_cast hsnd))
    let src : E → V := fun e => (e.1, e.2.1.castSucc)
    let dst : E → V := fun e => (if e.2.2 then e.1 * b else e.1 * a, e.2.1.succ)
    have hstep_edge : ∀ (h : H) (k : Fin M1) (flag : Bool),
        (vMap (src (h, k, flag)))⁻¹ * vMap (dst (h, k, flag)) = if flag then s2 else s1 := by
      intro h k flag
      apply Prod.ext
      · change h⁻¹ * (if flag then h * b else h * a) = (if flag then s2 else s1).1
        cases flag
        · exact inv_mul_cancel_left h a
        · exact inv_mul_cancel_left h b
      · change (Multiplicative.ofAdd (k.val : ℤ))⁻¹ * Multiplicative.ofAdd ((k.val + 1 : ℕ) : ℤ) =
          (if flag then s2 else s1).2
        have hz_eq : (Multiplicative.ofAdd (k.val : ℤ))⁻¹ *
            Multiplicative.ofAdd ((k.val + 1 : ℕ) : ℤ) = z1 := by
          rw [← ofAdd_neg, ← ofAdd_add]
          dsimp only [z1]; congr 1; push_cast; ring
        cases flag <;> simpa [s1, s2] using hz_eq
    have hedge : ∀ e : E, (vMap (src e))⁻¹ * vMap (dst e) ∈ S := by
      rintro ⟨h, k, flag⟩
      rw [hstep_edge h k flag]
      cases flag <;> simp [S]
    have he_inj : ∀ e1 e2 : E, (src e1, dst e1) = (src e2, dst e2) → e1 = e2 := by
      rintro ⟨h1, k1, f1⟩ ⟨h2, k2, f2⟩ heq
      have hsrc : (h1, k1.castSucc) = (h2, k2.castSucc) := congrArg Prod.fst heq
      have hdst : dst (h1, k1, f1) = dst (h2, k2, f2) := congrArg Prod.snd heq
      have hh : h1 = h2 := congrArg Prod.fst hsrc
      have hk : k1 = k2 := Fin.castSucc_injective M1 (congrArg Prod.snd hsrc)
      subst hh; subst hk
      have hf : f1 = f2 := by
        have hd1 := congrArg Prod.fst hdst
        cases f1 <;> cases f2
        · rfl
        · exfalso; exact ha_ne_b (mul_left_cancel hd1)
        · exfalso; exact ha_ne_b (mul_left_cancel hd1.symm)
        · rfl
      rw [hf]
    have he_no_rev : ∀ e1 e2 : E, (src e1, dst e1) ≠ (dst e2, src e2) := by
      rintro ⟨h1, k1, f1⟩ ⟨h2, k2, f2⟩ heq
      have h1 : k1.castSucc = k2.succ := congrArg (fun p : V × V => p.1.2) heq
      have h2 : k1.succ = k2.castSucc := congrArg (fun p : V × V => p.2.2) heq
      have hv1 : k1.val = k2.val + 1 := congrArg Fin.val h1
      have hv2 : k1.val + 1 = k2.val := congrArg Fin.val h2
      omega
    have hfoster := foster_strip_bound S vMap hv_inj src dst hedge hS_sym he_inj he_no_rev
    -- Every edge has freeR = freeR S 1 s1!
    have hedge_val : ∀ e : E, freeR S (vMap (src e)) (vMap (dst e)) = freeR S 1 s1 := by
      rintro ⟨h, k, flag⟩
      have htr : freeR S (vMap (src (h, k, flag))) (vMap (dst (h, k, flag))) =
          freeR S 1 ((vMap (src (h, k, flag)))⁻¹ * vMap (dst (h, k, flag))) := by
        have h1 := freeR_left_mul S (vMap (src (h, k, flag))) 1
          ((vMap (src (h, k, flag)))⁻¹ * vMap (dst (h, k, flag)))
        rw [mul_one, mul_inv_cancel_left] at h1
        exact h1
      rw [htr, hstep_edge h k flag]
      cases flag
      · rfl
      · exact hfree_eq
    simp_rw [hedge_val] at hfoster
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hfoster
    have hcardE : (Fintype.card E : ℝ) = (Fintype.card H : ℝ) * (M1 : ℝ) * 2 := by
      simp [E]; ring
    have hcardV : (Fintype.card V : ℝ) = (Fintype.card H : ℝ) * ((M1 : ℝ) + 1) := by
      simp [V]
    rw [hcardE, hcardV] at hfoster
    have hH_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hden_pos : (0 : ℝ) < (Fintype.card H : ℝ) * (M1 : ℝ) * 2 := by positivity
    have hle1 : freeR S 1 s1 ≤ ((M1 : ℝ) + 1) / (2 * (M1 : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      have h1 : freeR S 1 s1 * ((Fintype.card H : ℝ) * (M1 : ℝ) * 2) ≤
          (Fintype.card H : ℝ) * ((M1 : ℝ) + 1) := by linarith
      have h2 : (Fintype.card H : ℝ) * (freeR S 1 s1 * (2 * (M1 : ℝ))) ≤
          (Fintype.card H : ℝ) * ((M1 : ℝ) + 1) := by linarith
      exact le_of_mul_le_mul_left h2 hH_pos
    have hle2 : ((M1 : ℝ) + 1) / (2 * (M1 : ℝ)) = 1 / 2 + 1 / (2 * (M1 : ℝ)) := by
      field_simp [hM1_pos.ne']
    have hle3 : 1 / (2 * (M1 : ℝ)) ≤ ε := by
      have h1 : 1 / (2 * ε) < (M1 : ℝ) := lt_of_lt_of_le hM (by exact_mod_cast Nat.le_succ M)
      rw [div_lt_iff₀ (by positivity)] at h1
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  exact ⟨G, inferInstance, S, hmark, hS_card, hfinZ, s1, by simp [S], hfinR, hfree_le⟩

end MO195557

theorem OMA.solution : type_of% @OMA.S_mo_195557.main :=
  ⟨MO195557.clause1, MO195557.clause2⟩
