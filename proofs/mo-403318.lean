import OMAStatements.S_mo_403318
open Set Filter Function
open scoped Topology unitInterval

namespace DendriteConstruction

private abbrev Cube := ℕ → I

private def start : ℕ → ℕ
  | 0 => 1
  | n+1 => start n + (n+1)

private theorem q0 (n : ℕ) : start (n+1) = start n + n + 1 := by
  simp only [start]
  omega

private theorem q1 : StrictMono start :=
  strictMono_nat_of_lt_succ fun n => by rw [q0]; omega

private theorem q2 (n : ℕ) : n < start n := by
  induction n with
  | zero => decide
  | succ n ih => rw [q0]; omega

private theorem q3 (i : ℕ) : ∃ n, i < start (n+1) :=
  ⟨i, (q2 i).trans (q1 (Nat.lt_succ_self i))⟩

private def born (i : ℕ) : ℕ := Nat.find (q3 i)

private theorem q4 (i : ℕ) : i < start (born i + 1) :=
  Nat.find_spec (q3 i)

private theorem q5 {i : ℕ} (hi : 0 < i) : start (born i) ≤ i := by
  cases hn : born i with
  | zero => change 1 ≤ i; omega
  | succ n =>
    have h : n < Nat.find (q3 i) := by
      change n < born i
      rw [hn]
      omega
    exact Nat.le_of_not_gt (Nat.find_min (q3 i) h)

private theorem q6 {i n : ℕ} (hl : start n ≤ i) (hu : i < start (n+1)) :
    born i = n := by
  have hle : born i ≤ n := Nat.find_min' (q3 i) hu
  apply le_antisymm hle
  by_contra! h
  exact (not_lt_of_ge ((q1.monotone (by omega : born i + 1 ≤ n)).trans hl))
    (q4 i)

private abbrev q7 := Ioo (0 : ℚ) 1

private noncomputable def q8 : ℕ ≃ q7 := by
  letI : Infinite q7 := Ioo.infinite zero_lt_one
  exact Classical.choice inferInstance

private noncomputable def q (j : ℕ) : I :=
  ⟨(q8 j : ℚ), by
    constructor
    · exact_mod_cast (q8 j).2.1.le
    · exact_mod_cast (q8 j).2.2.le⟩

private theorem q_pos (j : ℕ) : 0 < q j := by
  change (0 : ℝ) < (q8 j : ℚ)
  exact_mod_cast (q8 j).2.1

private theorem q9 (j : ℕ) : q j < 1 := by
  change ((q8 j : ℚ) : ℝ) < 1
  exact_mod_cast (q8 j).2.2

private theorem q_inj : Injective q := by
  intro i j h
  apply q8.injective
  apply Subtype.ext
  exact Rat.cast_injective (congrArg Subtype.val h)

private theorem qa : DenseRange q := by
  apply dense_of_exists_between
  intro a b hab
  change (a : ℝ) < (b : ℝ) at hab
  obtain ⟨r, har, hrb⟩ := exists_rat_btwn hab
  have hr : r ∈ q7 := by
    constructor
    · exact_mod_cast a.2.1.trans_lt har
    · exact_mod_cast hrb.trans_le b.2.2
  obtain ⟨j, hj⟩ := q8.surjective ⟨r, hr⟩
  refine ⟨q j, mem_range_self j, ?_⟩
  change (a : ℝ) < (q8 j : ℚ) ∧ ((q8 j : ℚ) : ℝ) < (b : ℝ)
  simpa only [hj] using And.intro har hrb

private def qb (n : ℕ) : ℕ := (Nat.unpair n).1
private def qc (n : ℕ) : ℕ := (Nat.unpair n).2

private theorem qd (n : ℕ) : qb n < start n :=
  (Nat.unpair_left_le n).trans_lt (q2 n)

private theorem qe (i : ℕ) (hi : i ≠ 0) : qb (born i) < i :=
  (qd (born i)).trans_le (q5 (Nat.pos_of_ne_zero hi))

private noncomputable def base (i : ℕ) : Cube :=
  if _hi : i = 0 then ⊥
  else Function.update (base (qb (born i))) (qb (born i)) (q (qc (born i)))
termination_by i
decreasing_by exact qe i _hi

private noncomputable def arm (i : ℕ) (t : I) : Cube := Function.update (base i) i t

private noncomputable def site (n : ℕ) : Cube := arm (qb n) (q (qc n))

private theorem qf : base 0 = ⊥ := by rw [base]; simp

private theorem qg {i : ℕ} (hi : i ≠ 0) : base i = site (born i) := by
  rw [base, dif_neg hi]
  rfl

private theorem qh (i : ℕ) (t : I) : arm i t i = t := Function.update_self _ _ _

private theorem qi {i j : ℕ} (h : j ≠ i) (t : I) : arm i t j = base i j :=
  Function.update_of_ne h _ _

private theorem qj {i j : ℕ} (h : i ≤ j) : base i j = 0 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · subst i
      rw [qf]
      rfl
    · have hp := qe i hi
      rw [qg hi, site, qi (by omega : j ≠ qb (born i))]
      exact ih _ hp (by omega)

private theorem qk {i j : ℕ} (h : i < j) (t : I) : arm i t j = 0 :=
  (qi (Nat.ne_of_gt h) t).trans (qj h.le)

private theorem ql (i : ℕ) : arm i 0 = base i := by
  conv_lhs => rw [← qj (le_refl i)]
  exact Function.update_eq_self i (base i)

private theorem qm : Injective site := by
  intro n m h
  have hp : qb n = qb m := by
    rcases lt_trichotomy (qb n) (qb m) with hlt | heq | hgt
    · have hc := congrFun h (qb m)
      rw [site, qk hlt, site, qh] at hc
      exact ((q_pos _).ne hc).elim
    · exact heq
    · have hc := congrFun h (qb n)
      rw [site, qh, site, qk hgt] at hc
      exact ((q_pos _).ne' hc).elim
  have hs : qc n = qc m := by
    apply q_inj
    have hc := congrFun h (qb n)
    change arm (qb n) (q (qc n)) (qb n) =
      arm (qb m) (q (qc m)) (qb n) at hc
    simpa only [← hp, qh] using hc
  calc
    n = Nat.pair (qb n) (qc n) := (Nat.pair_unpair n).symm
    _ = Nat.pair (qb m) (qc m) := by rw [hp, hs]
    _ = m := Nat.pair_unpair m

private def cut (i : ℕ) (x : Cube) : Cube := fun j => if j < i then x j else 0

private theorem qn {i j : ℕ} (h : j < i) (x : Cube) : cut i x j = x j := if_pos h
private theorem qo {i j : ℕ} (h : i ≤ j) (x : Cube) : cut i x j = 0 :=
  if_neg (not_lt_of_ge h)

private theorem qp {i : ℕ} {x : Cube} (h : ∀ j, i ≤ j → x j = 0) :
    cut i x = x := by
  funext j
  by_cases hj : j < i
  · exact qn hj x
  · rw [qo (Nat.le_of_not_gt hj), h j (Nat.le_of_not_gt hj)]

private def tree : Set Cube := {x | ∀ i, 0 < x i → cut i x = base i}

private theorem qq {x : Cube} : x ∈ tree ↔ ∀ i, 0 < x i → cut i x = base i := Iff.rfl

private theorem qr : (⊥ : Cube) ∈ tree := fun _ h => (lt_irrefl _ h).elim

private theorem qs (i : ℕ) (t : I) : cut i (arm i t) = base i := by
  funext j
  by_cases hj : j < i
  · rw [qn hj, qi hj.ne]
  · rw [qo (Nat.le_of_not_gt hj), qj (Nat.le_of_not_gt hj)]

private theorem qt {i : ℕ} (hi : base i ∈ tree) (t : I) : arm i t ∈ tree := by
  intro j hj
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · have heb : cut j (arm i t) = cut j (base i) := by
      funext k
      by_cases hk : k < j
      · simp only [qn hk, qi (hk.trans hlt).ne]
      · simp only [qo (Nat.le_of_not_gt hk)]
    rw [heb]
    exact hi j (qi hlt.ne t ▸ hj)
  · exact qs _ _
  · exact (lt_irrefl _ (qk hgt t ▸ hj)).elim

private theorem qu (i : ℕ) : base i ∈ tree := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases hi : i = 0
    · simpa only [hi, qf] using qr
    · rw [qg hi]
      exact qt (ih _ (qe i hi)) _

private theorem qv (i : ℕ) (t : I) : arm i t ∈ tree :=
  qt (qu i) t

private theorem qw {x : Cube} (hx : x ∈ tree) {i : ℕ} (hi : 0 < x i) :
    cut (i+1) x = arm i (x i) := by
  funext j
  rcases lt_trichotomy j i with hlt | rfl | hgt
  · rw [qn (by omega), qi hlt.ne, ← hx i hi, qn hlt]
  · rw [qn (Nat.lt_succ_self _), qh]
  · rw [qo (by omega), qk hgt]

private theorem qx {x : Cube} (hx : x ∈ tree) (n : ℕ) : cut n x ∈ tree := by
  intro i hi
  have hin : i < n := by
    by_contra! h
    rw [qo h] at hi
    exact lt_irrefl _ hi
  have he : cut i (cut n x) = cut i x := by
    funext j
    by_cases hj : j < i
    · rw [qn hj, qn (hj.trans hin), qn hj]
    · simp only [qo (Nat.le_of_not_gt hj)]
  rw [he]
  exact hx i (qn hin x ▸ hi)

private theorem qy (n : ℕ) : Continuous (cut n) := by
  apply continuous_pi
  intro i
  by_cases hi : i < n
  · simpa only [cut, if_pos hi] using (continuous_apply i : Continuous fun x : Cube => x i)
  · simpa only [cut, if_neg hi] using (continuous_const : Continuous fun _ : Cube => (0 : I))

private theorem qz : IsClosed tree := by
  have he : tree = ⋂ i : ℕ, {x : Cube | x i = 0} ∪ {x : Cube | cut i x = base i} := by
    ext x
    simp only [qq, mem_iInter, mem_union, mem_ofPred_eq]
    exact forall_congr' fun i => Iff.intro
      (fun h => (eq_or_ne (x i) 0).imp_right fun hi => h (bot_lt_iff_ne_bot.mpr hi))
      (fun h hi => h.resolve_left hi.ne')
  rw [he]
  exact isClosed_iInter fun i => (isClosed_eq (continuous_apply i) continuous_const).union
    (isClosed_eq (qy i) continuous_const)

private theorem qA (i : ℕ) : Continuous (arm i) := by
  exact (continuous_const : Continuous fun _ : I => base i).update i continuous_id

private theorem qB (x : Cube) : Tendsto (fun n => cut n x) atTop (𝓝 x) := by
  apply tendsto_pi_nhds.mpr
  intro i
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_gt_atTop i] with n hn
  exact qn hn x

private def level (n : ℕ) : Set Cube := {x ∈ tree | ∀ j, n ≤ j → x j = 0}

private theorem qC (n : ℕ) : base n ∈ level n := ⟨qu n, fun _ => qj⟩

private theorem qD (n : ℕ) : (⊥ : Cube) ∈ level n := ⟨qr, fun _ _ => rfl⟩

private theorem qE : level 0 = {(⊥ : Cube)} := by
  ext x
  constructor
  · intro hx
    exact mem_singleton_iff.mpr (funext fun j => hx.2 j (Nat.zero_le j))
  · rintro rfl
    exact qD 0

private theorem qF (n : ℕ) : level (n+1) = level n ∪ range (arm n) := by
  ext x
  constructor
  · intro hx
    by_cases hn : x n = 0
    · exact Or.inl ⟨hx.1, fun j hj => by
        rcases eq_or_lt_of_le hj with rfl | hj
        · exact hn
        · exact hx.2 j hj⟩
    · exact Or.inr ⟨x n, (qw hx.1 (bot_lt_iff_ne_bot.mpr hn)).symm.trans
        (qp hx.2)⟩
  · rintro (hx | ⟨t, rfl⟩)
    · exact ⟨hx.1, fun j hj => hx.2 j (by omega)⟩
    · exact ⟨qv n t, fun j hj => qk hj t⟩

private theorem qG (n : ℕ) : IsPreconnected (level n) := by
  induction n with
  | zero => rw [qE]; exact isPreconnected_singleton
  | succ n ih =>
    rw [qF]
    exact ih.union (base n) (qC n) ⟨0, ql n⟩
      (isPreconnected_range (qA n))

private theorem qH : tree = closure (⋃ n, level n) := by
  apply Subset.antisymm
  · intro x hx
    apply mem_closure_of_tendsto (qB x)
    exact Eventually.of_forall fun n => mem_iUnion.mpr
      ⟨n, qx hx n, fun _ h => qo h x⟩
  · exact closure_minimal (iUnion_subset fun n x hx => hx.1) qz

private theorem qI : IsPreconnected tree := by
  rw [qH]
  exact (isPreconnected_iUnion ⟨⊥, mem_iInter.mpr qD⟩ qG).closure

private abbrev X := ↥tree

private def root : X := ⟨⊥, qr⟩

private noncomputable def qJ (i : ℕ) (t : I) : X := ⟨arm i t, qv i t⟩

private noncomputable def qK (n : ℕ) : X := qJ (qb n) (q (qc n))

private theorem qL : PreconnectedSpace X :=
  isPreconnected_iff_preconnectedSpace.mp qI

private theorem qM {x y : Cube} (hx : x ∈ tree) (hy : y ∈ tree) : x ⊓ y ∈ tree := by
  intro i hi
  have hxi : 0 < x i := hi.trans_le (min_le_left _ _)
  have hyi : 0 < y i := hi.trans_le (min_le_right _ _)
  funext j
  by_cases hj : j < i
  · have hxe := congrFun (hx i hxi) j
    have hye := congrFun (hy i hyi) j
    rw [qn hj] at hxe hye ⊢
    change min (x j) (y j) = base i j
    rw [hxe, hye, min_self]
  · rw [qo (Nat.le_of_not_gt hj), qj (Nat.le_of_not_gt hj)]

private def meet (x y : X) : X := ⟨x.1 ⊓ y.1, qM x.2 y.2⟩

private theorem qN (x y : X) (i : ℕ) : (meet x y).1 i = min (x.1 i) (y.1 i) := rfl

private theorem qO (x y : X) : meet x y ≤ x :=
  fun _ => min_le_left _ _

private theorem qP (x y : X) : meet x y ≤ y :=
  fun _ => min_le_right _ _

private theorem qQ (x : X) : root ≤ x := fun _ => bot_le

private theorem qR {x y z : X} (hy : y ≤ x) (hz : z ≤ x) :
    y ≤ z ∨ z ≤ y := by
  by_cases h : y ≤ z
  · exact Or.inl h
  · right
    change ¬ (∀ i, y.1 i ≤ z.1 i) at h
    simp only [not_forall, not_le] at h
    obtain ⟨i, hi⟩ := h
    intro j
    by_contra! hj
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hzp : 0 < z.1 j := bot_le.trans_lt hj
      have hxp : 0 < x.1 j := hzp.trans_le (hz j)
      have he := congrFun ((z.2 j hzp).trans (x.2 j hxp).symm) i
      simp only [qn hij] at he
      exact (not_lt_of_ge (hy i)) (he ▸ hi)
    · exact lt_asymm hi hj
    · have hyp : 0 < y.1 i := bot_le.trans_lt hi
      have hxp : 0 < x.1 i := hyp.trans_le (hy i)
      have he := congrFun ((y.2 i hyp).trans (x.2 i hxp).symm) j
      simp only [qn hji] at he
      exact (not_lt_of_ge (hz j)) (he ▸ hj)

private theorem qS {a b : X} (hab : a ≤ b) : IsPreconnected (Icc a b) := by
  let := qL
  let clamp : X → X := fun x => ⟨a.1 ⊔ (meet x b).1, by
    rcases qR hab (qP x b) with h | h
    · rw [sup_eq_right.mpr h]
      exact (meet x b).2
    · rw [sup_eq_left.mpr h]
      exact a.2⟩
  have hc : Continuous clamp := by
    apply Continuous.subtype_mk
    apply continuous_pi
    intro i
    change Continuous (fun x : X => max (a.1 i) (min (x.1 i) (b.1 i)))
    exact continuous_const.max (((continuous_apply i).comp continuous_subtype_val).min continuous_const)
  have hr : range clamp = Icc a b := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      change a.1 ≤ a.1 ⊔ (meet y b).1 ∧ a.1 ⊔ (meet y b).1 ≤ b.1
      exact ⟨le_sup_left, sup_le hab (qP y b)⟩
    · intro hx
      refine ⟨x, Subtype.ext ?_⟩
      change a.1 ⊔ (x.1 ⊓ b.1) = x.1
      rw [inf_eq_left.mpr hx.2, sup_eq_right.mpr hx.1]
  rw [← hr]
  exact isPreconnected_range hc

private theorem qT {S : Set X}
    (h : ∀ x ∈ S, ∀ y ∈ S, Icc (meet x y) x ∪ Icc (meet x y) y ⊆ S) :
    IsPreconnected S := by
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  have hx' := qO x y
  have hy' := qP x y
  exact ⟨_, h x hx y hy, Or.inl ⟨hx', le_rfl⟩, Or.inr ⟨hy', le_rfl⟩,
    (qS hx').union _ ⟨le_rfl, hx'⟩ ⟨le_rfl, hy'⟩ (qS hy')⟩

private theorem qU (i : ℕ) : Continuous (fun x : X => x.1 i) :=
  (continuous_apply i).comp continuous_subtype_val

private theorem qV {a b c p : I} {r : ℝ} (hab : a ≤ b) (hbc : b ≤ c)
    (ha : a ∈ Metric.ball p r) (hc : c ∈ Metric.ball p r) : b ∈ Metric.ball p r := by
  change (a : ℝ) ≤ b at hab
  change (b : ℝ) ≤ c at hbc
  change |(a : ℝ) - p| < r at ha
  change |(c : ℝ) - p| < r at hc
  change |(b : ℝ) - p| < r
  exact abs_lt.mpr ⟨(abs_lt.mp ha).1.trans_le (sub_le_sub_right hab _),
    (sub_le_sub_right hbc _).trans_lt (abs_lt.mp hc).2⟩

private theorem qW : LocallyConnectedSpace X := by
  rw [locallyConnectedSpace_iff_connected_subsets]
  intro x U hU
  have hb := (Filter.hasBasis_pi fun i : ℕ => Metric.nhds_basis_ball (x := x.1 i)).comap
    (Subtype.val : X → Cube)
  rw [← nhds_pi, ← nhds_subtype_eq_comap (h := x.2)] at hb
  obtain ⟨⟨A,r⟩, hAr, hsub⟩ := hb.mem_iff.mp hU
  refine ⟨_, hb.mem_of_mem hAr, ?_, hsub⟩
  apply qT
  intro y hy z hz u hu
  have hm (i : ℕ) (hi : i ∈ A) : (meet y z).1 i ∈ Metric.ball (x.1 i) (r i) := by
    rw [qN]
    rcases le_total (y.1 i) (z.1 i) with h | h
    · rw [min_eq_left h]
      exact hy i hi
    · rw [min_eq_right h]
      exact hz i hi
  rcases hu with hu | hu <;> intro i hi
  · exact qV (hu.1 i) (hu.2 i) (hm i hi) (hy i hi)
  · exact qV (hu.1 i) (hu.2 i) (hm i hi) (hz i hi)

private def rises (z : X) : Set ℕ :=
  {i | cut i z.1 = base i ∧ (∀ j, i < j → z.1 j = 0) ∧ z.1 i < 1}

private theorem qX {z x : X} {i : ℕ} (hi : i ∈ rises z) (hx : z.1 i < x.1 i) :
    z ≤ x := by
  intro j
  rcases lt_trichotomy j i with hj | rfl | hj
  · have h := congrFun (hi.1.trans (x.2 i (bot_le.trans_lt hx)).symm) j
    simpa only [qn hj] using h.le
  · exact hx.le
  · rw [hi.2.1 j hj]
    exact bot_le

private theorem qY {z x : X} {i j : ℕ} (hi : i ∈ rises z) (hj : j ∈ rises z)
    (hxi : z.1 i < x.1 i) (hxj : z.1 j < x.1 j) : i = j := by
  suffices h : ∀ {a b}, a ∈ rises z → b ∈ rises z →
      z.1 a < x.1 a → z.1 b < x.1 b → ¬ a < b by
    exact Nat.le_antisymm (Nat.le_of_not_gt (h hj hi hxj hxi))
      (Nat.le_of_not_gt (h hi hj hxi hxj))
  intro a b _ hb hxa hxb hab
  have he := congrFun (hb.1.trans (x.2 b (bot_le.trans_lt hxb)).symm) a
  simp only [qn hab] at he
  exact hxa.ne he

private theorem qZ {z x : X} (hle : z ≤ x) (hne : x ≠ z) :
    ∃ i ∈ rises z, z.1 i < x.1 i := by
  classical
  have hex : ∃ i, z.1 i < x.1 i := by
    by_contra! h
    exact hne (le_antisymm h hle)
  let i := Nat.find hex
  have hi : z.1 i < x.1 i := Nat.find_spec hex
  refine ⟨i, ⟨?_, ?_, hi.trans_le le_top⟩, hi⟩
  · rw [← x.2 i (bot_le.trans_lt hi)]
    funext j
    by_cases hj : j < i
    · rw [qn hj, qn hj]
      exact le_antisymm (hle j) (le_of_not_gt (Nat.find_min hex hj))
    · simp only [qo (Nat.le_of_not_gt hj)]
  · intro j hj
    by_contra h
    have hzj : 0 < z.1 j := bot_lt_iff_ne_bot.mpr h
    have he := congrFun ((z.2 j hzj).trans (x.2 j (hzj.trans_le (hle j))).symm) i
    simp only [qn hj] at he
    exact hi.ne he

private abbrev z0 (z : X) := {_u : Unit // z ≠ root} ⊕ ↥(rises z)

private def z1 (z : X) : z0 z → Set X
  | .inl _ => {x | ¬ z ≤ x}
  | .inr i => {x | z.1 i < x.1 i}

private abbrev z2 (z : X) := ↥({x : X | x ≠ z} : Set X)

private theorem z3 (z : X) (d : z0 z) : IsOpen (z1 z d) := by
  cases d with
  | inl h =>
    change IsOpen ({x : X | z ≤ x}ᶜ)
    have he : {x : X | z ≤ x} = ⋂ i, {x : X | z.1 i ≤ x.1 i} := by
      ext x
      simp only [mem_iInter, mem_ofPred_eq]
      rfl
    rw [he]
    exact (isClosed_iInter fun i => isClosed_le continuous_const (qU i)).isOpen_compl
  | inr i => exact isOpen_lt continuous_const (qU i)

private theorem z4 (z : X) (d : z0 z) : z ∉ z1 z d := by
  cases d with
  | inl h => exact fun hn => hn le_rfl
  | inr i => exact lt_irrefl (z.1 i)

private theorem z5 (z : X) (d : z0 z) : IsPreconnected (z1 z d) := by
  apply qT
  intro x hx y hy u hu
  cases d with
  | inl h =>
    rcases hu with hu | hu
    · exact fun hz => hx (hz.trans hu.2)
    · exact fun hz => hy (hz.trans hu.2)
  | inr i =>
    have hm : z.1 i < (meet x y).1 i := by
      rw [qN]
      exact lt_min hx hy
    rcases hu with hu | hu <;> exact hm.trans_le (hu.1 i)

private theorem z6 (z : X) (d : z0 z) : (z1 z d).Nonempty := by
  cases d with
  | inl h => exact ⟨root, fun h' => h.2 (le_antisymm h' (qQ z))⟩
  | inr i => exact ⟨qJ i 1, by change z.1 i < arm i 1 i; rw [qh]; exact i.2.2.2⟩

private theorem z7 (z : X) {x : X} (hx : x ≠ z) : ∃! d, x ∈ z1 z d := by
  classical
  by_cases h : z ≤ x
  · obtain ⟨i, hi, hxi⟩ := qZ h hx
    refine ⟨Sum.inr ⟨i, hi⟩, hxi, ?_⟩
    rintro (j | j) hj
    · exact (hj h).elim
    · exact congrArg Sum.inr (Subtype.ext (qY j.2 hi hj hxi))
  · have hz : z ≠ root := fun he => h (he ▸ qQ x)
    refine ⟨Sum.inl ⟨(), hz⟩, h, ?_⟩
    rintro (j | j) hj
    · exact congrArg Sum.inl (Subtype.ext (Subsingleton.elim _ _))
    · exact (h (qX j.2 hj)).elim

private theorem z8 {A L : Type*} [TopologicalSpace A] (r : L → Set A)
    (ho : ∀ l, IsOpen (r l)) (hu : ∀ a, ∃! l, a ∈ r l) (l : L) : IsClopen (r l) := by
  classical
  choose label hm he using hu
  refine ⟨?_, ho l⟩
  apply isOpen_compl_iff.mp
  have hh : (r l)ᶜ = ⋃ j : {j : L // j ≠ l}, r j := by
    ext a
    simp only [mem_compl_iff, mem_iUnion, Subtype.exists]
    exact ⟨fun h => ⟨label a, fun e => h (e ▸ hm a), hm a⟩,
      fun ⟨j, hj, h⟩ ha => hj ((he a j h).trans (he a l ha).symm)⟩
  rw [hh]
  exact isOpen_iUnion fun j => ho j

private theorem z9 {A L : Type*} [TopologicalSpace A] (r : L → Set A)
    (ho : ∀ l, IsOpen (r l)) (hc : ∀ l, IsPreconnected (r l))
    (hn : ∀ l, (r l).Nonempty) (hu : ∀ a, ∃! l, a ∈ r l) :
    Nonempty (ConnectedComponents A ≃ L) := by
  classical
  have hcl := z8 r ho hu
  choose label hm he using hu
  have hsame {a b : A} :
      ConnectedComponents.mk a = ConnectedComponents.mk b ↔ label a = label b := by
    rw [ConnectedComponents.coe_eq_coe']
    constructor
    · intro hab
      exact he a _ ((hcl (label b)).connectedComponent_subset (hm b) hab) |>.symm
    · intro hab
      exact (hc (label b)).subset_connectedComponent (hm b) (hab ▸ hm a)
  let f : ConnectedComponents A → L :=
    Quotient.lift label (fun a b hab => hsame.mp (Quotient.sound hab))
  refine ⟨Equiv.ofBijective f ⟨?_, ?_⟩⟩
  · intro c d
    obtain ⟨a, rfl⟩ := ConnectedComponents.surjective_coe c
    obtain ⟨b, rfl⟩ := ConnectedComponents.surjective_coe d
    exact hsame.mpr
  · intro l
    obtain ⟨a, ha⟩ := hn l
    exact ⟨ConnectedComponents.mk a, (he a l ha).symm⟩

private theorem za (z : X) :
    Nonempty (ConnectedComponents (z2 z) ≃ z0 z) := by
  apply z9 (fun d => Subtype.val ⁻¹' z1 z d)
  · exact fun d => (z3 z d).preimage continuous_subtype_val
  · intro d
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    have he : Subtype.val '' (Subtype.val ⁻¹' z1 z d : Set (z2 z)) = z1 z d := by
      apply image_preimage_eq_of_subset
      intro x hx
      exact ⟨⟨x, fun h => z4 z d (h ▸ hx)⟩, rfl⟩
    rw [he]
    exact z5 z d
  · intro d
    obtain ⟨x, hx⟩ := z6 z d
    exact ⟨⟨x, fun h => z4 z d (h ▸ hx)⟩, hx⟩
  · exact fun x => z7 z x.2

private theorem zb (n : ℕ) : 0 < (qK n).1 (qb n) := by
  change 0 < arm (qb n) (q (qc n)) (qb n)
  rw [qh]
  exact q_pos _

private theorem zc (n : ℕ) : qK n ≠ root := by
  intro h
  have hp := zb n
  rw [h] at hp
  exact (lt_irrefl (0 : I)) hp

private theorem zd {z : X} {i : ℕ} (hi : i ∈ rises z) (hz : z.1 i = 0) :
    base i = z.1 := by
  rw [← hi.1]
  exact qp (fun j hj => (eq_or_lt_of_le hj).elim (fun h => h ▸ hz) (hi.2.1 j))

private theorem ze (n : ℕ) :
    rises (qK n) = insert (qb n) (Ico (start n) (start (n+1))) := by
  ext i
  have hp : qb n < start n := qd n
  constructor
  · intro hi
    by_cases hz : (qK n).1 i = 0
    · have hbase := zd hi hz
      have hi0 : i ≠ 0 := by
        intro he
        rw [he, qf] at hbase
        exact zc n (Subtype.ext hbase.symm)
      have hb : born i = n := qm ((qg hi0).symm.trans hbase)
      exact Or.inr ⟨hb ▸ q5 (Nat.pos_of_ne_zero hi0), hb ▸ q4 i⟩
    · apply Or.inl
      rcases lt_trichotomy i (qb n) with h | h | h
      · exact (ne_of_gt (zb n) (hi.2.1 _ h)).elim
      · exact h
      · exact (hz (qk h _)).elim
  · rintro (rfl | hi)
    · exact ⟨qs _ _, fun j hj => qk hj _, by
        change arm (qb n) (q (qc n)) (qb n) < 1
        rw [qh]
        exact q9 _⟩
    · have hpi := hp.trans_le hi.1
      rw [mem_Ico] at hi
      have hi0 : i ≠ 0 := by omega
      refine ⟨?_, fun j hj => qk (hpi.trans hj) _, ?_⟩
      · rw [qg hi0, q6 hi.1 hi.2]
        exact qp fun j hj => qk (hpi.trans_le hj) _
      · change arm (qb n) (q (qc n)) i < 1
        rw [qk hpi]
        exact zero_lt_one

private theorem zf (n : ℕ) : (rises (qK n)).encard = (n : ℕ∞) + 2 := by
  rw [ze, encard_insert_of_notMem (fun h => (qd n).not_ge h.1)]
  have hf : (Ico (start n) (start (n+1))).Finite := Set.finite_Ico _ _
  rw [← hf.cast_ncard_eq, ncard_Ico_nat, show start (n+1) - start n = n+1 by rw [q0]; omega]
  simp [add_assoc]; norm_num

private theorem zg {z : X} (hz : z ∉ range qK) :
    (rises z).encard ≤ 1 := by
  apply (ENat.card_le_one_iff_subsingleton _).mpr
  constructor
  intro i j
  apply Subtype.ext
  by_cases hroot : z = root
  · subst z
    have only_zero (k : ↥(rises root)) : k.1 = 0 := by
      by_contra h
      have hb := (qg h).symm.trans (zd k.2 rfl)
      exact zc (born k) (Subtype.ext hb)
    exact (only_zero i).trans (only_zero j).symm
  · have hpos (k : ↥(rises z)) : z.1 k ≠ 0 := by
      intro hk
      have hb := zd k.2 hk
      by_cases hk0 : k.1 = 0
      · exact hroot (Subtype.ext (hb.symm.trans (hk0 ▸ qf)))
      · exact hz ⟨born k, Subtype.ext ((qg hk0).symm.trans hb)⟩
    rcases lt_trichotomy i.1 j.1 with h | h | h
    · exact (hpos j (i.2.2.1 _ h)).elim
    · exact h
    · exact (hpos i (j.2.2.1 _ h)).elim

private noncomputable def zh (z : X) : ℕ∞ := ENat.card (ConnectedComponents (z2 z))

private theorem zi (n : ℕ) : zh (qK n) = ↑(n+3 : ℕ) := by
  obtain ⟨e⟩ := za (qK n)
  have hone : ENat.card {_u : Unit // qK n ≠ root} = 1 := by
    exact (ENat.card_congr (Equiv.subtypeUnivEquiv fun _ => zc n)).trans (by simp)
  change ENat.card (ConnectedComponents (z2 (qK n))) = _
  rw [ENat.card_congr e, ENat.card_sum, hone]
  change 1 + (rises (qK n)).encard = _
  rw [zf]
  simp [add_left_comm]; norm_num

private theorem zj {z : X} (hz : z ∉ range qK) : zh z ≤ 2 := by
  obtain ⟨e⟩ := za z
  change ENat.card (ConnectedComponents (z2 z)) ≤ _
  rw [ENat.card_congr e, ENat.card_sum]
  exact add_le_add ENat.card_le_one (zg hz)

private theorem zk : DenseRange qK := by
  have hArm (i : ℕ) (t : I) : arm i t ∈ closure (range site) := by
    have hclosed : IsClosed (arm i ⁻¹' closure (range site)) :=
      isClosed_closure.preimage (qA i)
    apply isClosed_property qa hclosed (fun j => ?_) t
    apply subset_closure
    exact ⟨Nat.pair i j, by simp [site, qb, qc]⟩
  have hLev : ∀ n, level n ⊆ closure (range site) := by
    intro n
    induction n with
    | zero =>
      rw [qE, singleton_subset_iff]
      simpa only [ql, qf] using hArm 0 0
    | succ n ih =>
      rw [qF]
      exact union_subset ih (fun _ ⟨t, ht⟩ => ht ▸ hArm n t)
  intro x
  rw [Topology.IsEmbedding.subtypeVal.closure_eq_preimage_closure_image, ← range_comp]
  change x.1 ∈ closure (range site)
  apply closure_minimal (iUnion_subset hLev) isClosed_closure
  rw [← qH]
  exact x.2

private abbrev zl := ↥(Metric.sphere (0 : ℂ) 1)

private theorem zm (p : zl) :
    IsPreconnected ({p}ᶜ : Set zl) := by
  have hp : ‖p.1‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using p.2
  let e := stereographic hp
  have he : range e.symm = ({p}ᶜ : Set zl) := by
    rw [← stereographic_source hp]
    change range e.symm = e.source
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact e.map_target (by trivial)
    · intro hx
      exact ⟨e x, e.left_inv hx⟩
  rw [← he]
  exact isPreconnected_range (continuous_stereoInvFun hp)

private theorem zn {z x y : X} {i : ℕ} (hi : i ∈ rises z)
    (hx : x ≠ z) (hy : z.1 i < y.1 i) (hx' : x.1 i ≤ z.1 i)
    {S : Set X} (hS : IsPreconnected S) (hxs : x ∈ S) (hys : y ∈ S) :
    z ∈ S := by
  by_contra hz
  let d : z0 z := .inr ⟨i, hi⟩
  have hcl : IsClopen (Subtype.val ⁻¹' z1 z d : Set (z2 z)) :=
    z8 (fun d => Subtype.val ⁻¹' z1 z d)
      (fun d => (z3 z d).preimage continuous_subtype_val)
      (fun a => z7 z a.2) d
  have hpre : IsPreconnected (Subtype.val ⁻¹' S : Set (z2 z)) := by
    apply Topology.IsInducing.subtypeVal.isPreconnected_image.mp
    rw [image_preimage_eq_of_subset]
    · exact hS
    · intro a ha
      exact ⟨⟨a, fun h => hz (h ▸ ha)⟩, rfl⟩
  have hne : y ≠ z := fun e => hy.ne (congrArg (fun s : X => s.1 i) e).symm
  have hs := hpre.subset_isClopen hcl ⟨⟨y, hne⟩, hys, hy⟩
  exact not_lt_of_ge hx' (hs (show (⟨x, hx⟩ : z2 z) ∈ Subtype.val ⁻¹' S from hxs))

private theorem zo : ¬ ∃ f : zl → X, Continuous f ∧ Injective f := by
  rintro ⟨f, hfc, hfi⟩
  let a : zl := ⟨1, by simp⟩
  let b : zl := ⟨-1, by simp⟩
  have hab : a ≠ b := by
    intro h
    have h' : (1 : ℂ) = -1 := congrArg Subtype.val h
    norm_num at h'
  have hdiff : ∃ i, (f a).1 i ≠ (f b).1 i := by
    by_contra! h
    exact hab (hfi (Subtype.ext (funext h)))
  obtain ⟨i, hi⟩ := hdiff
  suffices h : ∀ a b : zl, (f a).1 i < (f b).1 i → False by
    rcases lt_or_gt_of_ne hi with hh | hh
    · exact h a b hh
    · exact h b a hh
  intro u v huv
  obtain ⟨t, hut, htv⟩ := exists_between huv
  let z := qJ i t
  have hzi : z.1 i = t := qh _ _
  have hz : i ∈ rises z :=
    ⟨qs _ _, fun _ hj => qk hj _, hzi.symm ▸ htv.trans_le le_top⟩
  have hne : f u ≠ z := fun h => hut.ne (congrArg (fun w : X => w.1 i) h |>.trans hzi)
  have hne' : f v ≠ z := fun h => htv.ne (hzi.symm.trans (congrArg (fun w : X => w.1 i) h).symm)
  have hsep {S : Set X} (hs : IsPreconnected S) (hu : f u ∈ S) (hv : f v ∈ S) : z ∈ S :=
    zn hz hne (hzi.symm ▸ htv) (hzi.symm ▸ hut.le) hs hu hv
  by_cases hmem : z ∈ range f
  · obtain ⟨p, hp⟩ := hmem
    have hnot : z ∉ f '' ({p}ᶜ : Set zl) := by
      rintro ⟨w, hw, hw'⟩
      exact hw (hfi (hw'.trans hp.symm))
    exact hnot (hsep ((zm p).image f hfc.continuousOn)
      ⟨u, fun e => hne (e ▸ hp), rfl⟩ ⟨v, fun e => hne' (e ▸ hp), rfl⟩)
  · let : PreconnectedSpace zl := by
      apply isPreconnected_iff_preconnectedSpace.mp
      exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
    exact hmem (hsep (isPreconnected_range hfc) (mem_range_self u) (mem_range_self v))

private theorem zp (n : ℕ) (hn : 2 < n) : ∃! z : X, zh z = (n : ℕ∞) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 3 := ⟨n - 3, by omega⟩
  refine ⟨qK m, zi m, ?_⟩
  intro z hz
  have hmem : z ∈ range qK := by
    by_contra h
    have hle := zj h
    rw [hz] at hle
    norm_cast at hle
  obtain ⟨k, rfl⟩ := hmem
  rw [zi] at hz
  norm_cast at hz
  exact congrArg qK (by omega : k = m)

end DendriteConstruction

open DendriteConstruction in
theorem OMA.solution : type_of% @OMA.S_mo_403318.main := by
  let : PreconnectedSpace X := qL
  have hc : ConnectedSpace X := ⟨⟨root⟩⟩
  refine ⟨X, inferInstance, ⟨?_, inferInstance, hc,
    qW, inferInstance, zo⟩, zp, ?_⟩
  · exact isCompact_iff_compactSpace.mp qz.isCompact
  · refine Dense.mono ?_ (show Dense (range qK) from zk)
    rintro _ ⟨n, rfl⟩
    exact ⟨n+3, by omega, zi n⟩
