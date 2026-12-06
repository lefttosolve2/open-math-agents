import OMAReductions.R_wp_kusner_conjecture_R2

-- Proof of wp-kusner-conjecture.R2.H1
-- Credit: @nanami233333

open OMA.S_wp_kusner_conjecture
open scoped Classical

private noncomputable def cutWt (T : Finset ℝ) (k : Fin (T.card - 1)) : ℝ :=
  let a := T.orderEmbOfFin rfl
  a ⟨k.1 + 1, by omega⟩ - a ⟨k.1, by omega⟩

private noncomputable def cutInd (T : Finset ℝ) (k : Fin (T.card - 1)) (t : ℝ) : ℝ :=
  let a := T.orderEmbOfFin rfl
  if a ⟨k.1 + 1, by omega⟩ ≤ t then 1 else 0

private lemma cut_prefix_sum (T : Finset ℝ) (p : Fin T.card) :
    ∀ m (hm : m < T.card), p.1 ≤ m →
      (∑ k : Fin (T.card - 1),
        (if p.1 ≤ k.1 ∧ k.1 < m then cutWt T k else 0)) =
      T.orderEmbOfFin rfl ⟨m, hm⟩ - T.orderEmbOfFin rfl p := by
  intro m
  induction m with
  | zero =>
    intro hm hp
    have hp0 : p = ⟨0, hm⟩ := Fin.ext (Nat.le_zero.mp hp)
    subst hp0
    simp
  | succ m ih =>
    intro hm hp
    rcases eq_or_lt_of_le hp with hpm | hpm
    · have hp' : p = ⟨m + 1, hm⟩ := Fin.ext hpm
      subst hp'
      have hs0 : (∑ k : Fin (T.card - 1),
          if (m + 1) ≤ k.1 ∧ k.1 < m + 1 then cutWt T k else 0) = 0 :=
        Finset.sum_eq_zero fun k _ => if_neg (by omega)
      rw [hs0]
      ring
    · have hm' : m < T.card := by omega
      have hpm' : p.1 ≤ m := by omega
      have hsplit : ∀ k : Fin (T.card - 1),
          (if p.1 ≤ k.1 ∧ k.1 < m + 1 then cutWt T k else 0) =
          (if p.1 ≤ k.1 ∧ k.1 < m then cutWt T k else 0) +
          (if k.1 = m then cutWt T k else 0) := by
        intro k
        by_cases h1 : p.1 ≤ k.1 ∧ k.1 < m <;> by_cases h2 : k.1 = m <;>
          simp [h1, h2] <;> omega
      simp_rw [hsplit, Finset.sum_add_distrib, ih hm' hpm']
      have hk : m < T.card - 1 := by omega
      let km : Fin (T.card - 1) := ⟨m, hk⟩
      have hsingle : (∑ k : Fin (T.card - 1), if k.1 = m then cutWt T k else 0) = cutWt T km := by
        have : ∀ k : Fin (T.card - 1),
            (if k.1 = m then cutWt T k else 0) = (if k = km then cutWt T k else 0) := by
          intro k
          have : k.1 = m ↔ k = km := by
            constructor
            · intro h; ext; exact h
            · intro h; subst h; rfl
          simp [this]
        simp_rw [this, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hsingle]
      dsimp [cutWt, km]
      ring

private lemma abs_sub_eq_cut_sum_le (T : Finset ℝ) {u v : ℝ} (hu : u ∈ T) (hv : v ∈ T)
    (huv : u ≤ v) :
    |u - v| = ∑ k : Fin (T.card - 1), cutWt T k * (cutInd T k u - cutInd T k v) ^ 2 := by
  let a := T.orderEmbOfFin rfl
  have hu_mem : u ∈ Set.range a := by
    rw [Finset.range_orderEmbOfFin]
    exact hu
  have hv_mem : v ∈ Set.range a := by
    rw [Finset.range_orderEmbOfFin]
    exact hv
  rcases hu_mem with ⟨p, rfl⟩
  rcases hv_mem with ⟨q, rfl⟩
  have hpq : p ≤ q := a.le_iff_le.mp huv
  rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
  have hterm : ∀ k : Fin (T.card - 1),
      cutWt T k * (cutInd T k (a p) - cutInd T k (a q)) ^ 2 =
      if p.1 ≤ k.1 ∧ k.1 < q.1 then cutWt T k else 0 := by
    intro k
    dsimp only [cutInd]
    have h1 : a ⟨k.1 + 1, by omega⟩ ≤ a p ↔ k.1 + 1 ≤ p.1 :=
      a.le_iff_le.trans Fin.le_def
    have h2 : a ⟨k.1 + 1, by omega⟩ ≤ a q ↔ k.1 + 1 ≤ q.1 :=
      a.le_iff_le.trans Fin.le_def
    change cutWt T k *
        ((if a ⟨k.1 + 1, by omega⟩ ≤ a p then (1 : ℝ) else 0) -
          (if a ⟨k.1 + 1, by omega⟩ ≤ a q then (1 : ℝ) else 0)) ^ 2 =
        if p.1 ≤ k.1 ∧ k.1 < q.1 then cutWt T k else 0
    simp only [h1, h2]
    have hpq1 : p.1 ≤ q.1 := hpq
    by_cases hk1 : k.1 + 1 ≤ p.1 <;> by_cases hk2 : k.1 + 1 ≤ q.1
    · have hcond : ¬ (p.1 ≤ k.1 ∧ k.1 < q.1) := by omega
      simp [hk1, hk2, hcond]
    · omega
    · have hcond : p.1 ≤ k.1 ∧ k.1 < q.1 := by omega
      simp [hk1, hk2, hcond]
    · have hcond : ¬ (p.1 ≤ k.1 ∧ k.1 < q.1) := by omega
      simp [hk1, hk2, hcond]
  simp_rw [hterm]
  exact (cut_prefix_sum T p q.1 q.2 hpq).symm

private lemma abs_sub_eq_cut_sum (T : Finset ℝ) {u v : ℝ} (hu : u ∈ T) (hv : v ∈ T) :
    |u - v| = ∑ k : Fin (T.card - 1), cutWt T k * (cutInd T k u - cutInd T k v) ^ 2 := by
  rcases le_total u v with huv | hvu
  · exact abs_sub_eq_cut_sum_le T hu hv huv
  · rw [abs_sub_comm]
    have h := abs_sub_eq_cut_sum_le T hv hu hvu
    refine h.trans (Finset.sum_congr rfl fun k _ => ?_)
    ring

private lemma sum_abs_coord_const {d : ℕ} (S : Finset (Fin d → ℝ)) (j : Fin d)
    (z : S → ℝ) (hsum : ∑ y : S, z y = 0)
    (hcut : ∀ k : Fin ((S.image (fun x => x j)).card - 1),
      ∑ y : S, cutInd (S.image (fun x => x j)) k (y.1 j) * z y = 0)
    (x : S) :
    ∑ y : S, |x.1 j - y.1 j| * z y =
      ∑ k : Fin ((S.image (fun x => x j)).card - 1),
        cutWt (S.image (fun x => x j)) k *
          ∑ y : S, (cutInd (S.image (fun x => x j)) k (y.1 j)) ^ 2 * z y := by
  let T := S.image (fun x => x j)
  have hmem : ∀ w : S, w.1 j ∈ T := fun w => Finset.mem_image_of_mem _ w.2
  have hrew : ∀ y : S, |x.1 j - y.1 j| * z y =
      ∑ k : Fin (T.card - 1),
        cutWt T k * (cutInd T k (x.1 j) - cutInd T k (y.1 j)) ^ 2 * z y := by
    intro y
    rw [abs_sub_eq_cut_sum T (hmem x) (hmem y), Finset.sum_mul]
  simp_rw [hrew]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hexp : ∀ y : S,
      cutWt T k * (cutInd T k (x.1 j) - cutInd T k (y.1 j)) ^ 2 * z y =
        cutWt T k * ((cutInd T k (x.1 j)) ^ 2 * z y -
          (2 * cutInd T k (x.1 j)) * (cutInd T k (y.1 j) * z y) +
          (cutInd T k (y.1 j)) ^ 2 * z y) := by
    intro y; ring
  simp_rw [hexp]
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    hsum, hcut k]
  ring

private lemma ker_eq_zero {d : ℕ} (S : Finset (Fin d → ℝ)) (r : ℝ) (hr : 0 < r)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → l1dist x y = r)
    (i : Fin d) (x0 : S) (hx0min : ∀ y : S, x0.1 i ≤ y.1 i)
    (z : S → ℝ) (hsum : ∑ y : S, z y = 0) (hx0 : z x0 = 0)
    (hother : ∀ j : {j : Fin d // j ≠ i},
      ∀ k : Fin ((S.image (fun x => x j.1)).card - 1),
        ∑ y : S, cutInd (S.image (fun x => x j.1)) k (y.1 j.1) * z y = 0) :
    z = 0 := by
  let C : ℝ := ∑ j ∈ Finset.univ.erase i,
    ∑ k : Fin ((S.image (fun x => x j)).card - 1),
      cutWt (S.image (fun x => x j)) k *
        ∑ y : S, (cutInd (S.image (fun x => x j)) k (y.1 j)) ^ 2 * z y
  have hmain : ∀ x : S, -r * z x = ∑ y : S, |x.1 i - y.1 i| * z y + C := by
    intro x
    have hlhs : ∑ y : S, l1dist x.1 y.1 * z y = -r * z x := by
      have hterm : ∀ y : S, l1dist x.1 y.1 * z y = r * z y + if y = x then -r * z x else 0 := by
        intro y
        by_cases hyx : y = x
        · subst hyx
          have hd0 : l1dist y.1 y.1 = 0 := by simp [l1dist]
          simp [hd0]
        · have hne : x.1 ≠ y.1 := fun h => hyx (Subtype.ext h.symm)
          rw [hdist x.1 x.2 y.1 y.2 hne]
          simp [hyx]
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hsum, mul_zero, zero_add,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    have hrhs : ∑ y : S, l1dist x.1 y.1 * z y = ∑ y : S, |x.1 i - y.1 i| * z y + C := by
      simp_rw [l1dist, Finset.sum_mul]
      rw [Finset.sum_comm, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i)]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      have hji : j ≠ i := (Finset.mem_erase.mp hj).1
      exact sum_abs_coord_const S j z hsum (fun k => hother ⟨j, hji⟩ k) x
    linarith
  have hind : ∀ n : ℕ, ∀ x : S,
      (Finset.univ.filter (fun y : S => y.1 i < x.1 i)).card = n → z x = 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro x hcard
      let below := Finset.univ.filter (fun y : S => y.1 i < x.1 i)
      have hz_below : ∀ y ∈ below, z y = 0 := by
        intro y hy
        have hy_lt : y.1 i < x.1 i := (Finset.mem_filter.mp hy).2
        let ybelow := Finset.univ.filter (fun w : S => w.1 i < y.1 i)
        have hsub : ybelow ⊂ below := by
          rw [Finset.ssubset_iff_of_subset]
          · exact ⟨y, hy, fun h => by
              have := (Finset.mem_filter.mp h).2
              linarith⟩
          · intro w hw
            rw [Finset.mem_filter] at hw ⊢
            exact ⟨hw.1, lt_trans hw.2 hy_lt⟩
        have hlt_card : ybelow.card < n := by
          rw [← hcard]
          exact Finset.card_lt_card hsub
        exact ih ybelow.card hlt_card y rfl
      by_cases hne : below.Nonempty
      · obtain ⟨xp, hxp_mem, hxp_max⟩ := Finset.exists_max_image below (fun y : S => y.1 i) hne
        have hxp_lt : xp.1 i < x.1 i := (Finset.mem_filter.mp hxp_mem).2
        have hz_xp : z xp = 0 := hz_below xp hxp_mem
        have hx_eq := hmain x
        have hxp_eq := hmain xp
        rw [hz_xp, mul_zero] at hxp_eq
        have hsum_above : ∑ y ∈ Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i), z y = 0 := by
          have hpart : Finset.univ = below ∪ Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i) := by
            ext y
            simp only [below, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using lt_or_ge (y.1 i) (x.1 i)
          have hdisj : Disjoint below (Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i)) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            rw [Finset.mem_filter] at hy1 hy2
            linarith
          have hs := hsum
          rw [hpart, Finset.sum_union hdisj, Finset.sum_eq_zero hz_below, zero_add] at hs
          exact hs
        have hdiff : ∑ y : S, (|x.1 i - y.1 i| - |xp.1 i - y.1 i|) * z y = 0 := by
          have hpart : Finset.univ = below ∪ Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i) := by
            ext y
            simp only [below, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
            simpa using lt_or_ge (y.1 i) (x.1 i)
          have hdisj : Disjoint below (Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i)) := by
            rw [Finset.disjoint_left]
            intro y hy1 hy2
            rw [Finset.mem_filter] at hy1 hy2
            linarith
          rw [hpart, Finset.sum_union hdisj]
          have h1 : ∑ y ∈ below, (|x.1 i - y.1 i| - |xp.1 i - y.1 i|) * z y = 0 :=
            Finset.sum_eq_zero fun y hy => by rw [hz_below y hy, mul_zero]
          have h2 : ∑ y ∈ Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i),
              (|x.1 i - y.1 i| - |xp.1 i - y.1 i|) * z y =
              -(x.1 i - xp.1 i) * ∑ y ∈ Finset.univ.filter (fun y : S => x.1 i ≤ y.1 i), z y := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y hy => ?_
            have hyx : x.1 i ≤ y.1 i := (Finset.mem_filter.mp hy).2
            have hyxp : xp.1 i ≤ y.1 i := le_trans (le_of_lt hxp_lt) hyx
            rw [abs_of_nonpos (sub_nonpos.mpr hyx), abs_of_nonpos (sub_nonpos.mpr hyxp)]
            ring
          rw [h1, h2, hsum_above, mul_zero, zero_add]
        have hcomb : -r * z x = ∑ y : S, (|x.1 i - y.1 i| - |xp.1 i - y.1 i|) * z y := by
          have : ∑ y : S, (|x.1 i - y.1 i| - |xp.1 i - y.1 i|) * z y =
              (∑ y : S, |x.1 i - y.1 i| * z y) - (∑ y : S, |xp.1 i - y.1 i| * z y) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ => by ring
          linarith
        rw [hdiff] at hcomb
        exact eq_zero_of_ne_zero_of_mul_left_eq_zero (neg_ne_zero.mpr (ne_of_gt hr)) hcomb
      · rw [Finset.not_nonempty_iff_eq_empty] at hne
        have hall : ∀ y : S, x.1 i ≤ y.1 i := by
          intro y
          by_contra! hlt
          have hy : y ∈ below := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hlt⟩
          rw [hne] at hy
          exact Finset.notMem_empty y hy
        have hxeq : x.1 i = x0.1 i := le_antisymm (hall x0) (hx0min x)
        have hx_eq := hmain x
        have hx0_eq := hmain x0
        rw [hx0, mul_zero] at hx0_eq
        have hsum_eq : ∑ y : S, |x.1 i - y.1 i| * z y = ∑ y : S, |x0.1 i - y.1 i| * z y := by
          refine Finset.sum_congr rfl fun y _ => by rw [hxeq]
        have hz_neg : -r * z x = 0 := by linarith
        exact eq_zero_of_ne_zero_of_mul_left_eq_zero (neg_ne_zero.mpr (ne_of_gt hr)) hz_neg
  funext x
  exact hind _ x rfl

theorem OMA.solution : OMA.R_wp_kusner_conjecture_R2.H1 := by
  intro d S ⟨r, hdist⟩ i
  by_cases hcard : S.card ≤ 2
  · omega
  · have h1lt : 1 < S.card := by omega
    obtain ⟨x1, hx1, x2, hx2, hx12⟩ := Finset.one_lt_card.mp h1lt
    have hr : 0 < r := by
      obtain ⟨j0, hj0⟩ := Function.ne_iff.mp hx12
      have hterm : 0 < |x1 j0 - x2 j0| := abs_pos.mpr (sub_ne_zero.mpr hj0)
      have hle : |x1 j0 - x2 j0| ≤ l1dist x1 x2 :=
        Finset.single_le_sum (fun j _ => abs_nonneg (x1 j - x2 j)) (Finset.mem_univ j0)
      rw [hdist x1 hx1 x2 hx2 hx12] at hle
      exact lt_of_lt_of_le hterm hle
    have hSne : (Finset.univ : Finset S).Nonempty := by
      have : 0 < S.card := by omega
      obtain ⟨x, hx⟩ := Finset.card_pos.mp this
      exact ⟨⟨x, hx⟩, Finset.mem_univ _⟩
    obtain ⟨x0, _, hx0min⟩ := Finset.exists_min_image Finset.univ (fun x : S => x.1 i) hSne
    let Idx := (j : {j : Fin d // j ≠ i}) × Fin ((S.image (fun x => x j.1)).card - 1)
    let Φ : (S → ℝ) →ₗ[ℝ] (ℝ × ℝ × (Idx → ℝ)) :=
      { toFun := fun z =>
          (∑ y : S, z y, z x0,
            fun p => ∑ y : S, cutInd (S.image (fun x => x p.1.1)) p.2 (y.1 p.1.1) * z y)
        map_add' := by
          intro z1 z2
          ext
          · simp [Finset.sum_add_distrib]
          · rfl
          · simp [mul_add, Finset.sum_add_distrib]
        map_smul' := by
          intro c z
          ext
          · simp [Finset.mul_sum]
          · rfl
          · simp [Finset.mul_sum, mul_left_comm] }
    have hinj : Function.Injective Φ := by
      intro z1 z2 hz12
      have hz : Φ (z1 - z2) = 0 := by rw [map_sub, hz12, sub_self]
      have hsum : ∑ y : S, (z1 - z2) y = 0 := congrArg Prod.fst hz
      have hx0 : (z1 - z2) x0 = 0 := congrArg (fun t => t.2.1) hz
      have hother : ∀ j : {j : Fin d // j ≠ i},
          ∀ k : Fin ((S.image (fun x => x j.1)).card - 1),
            ∑ y : S, cutInd (S.image (fun x => x j.1)) k (y.1 j.1) * (z1 - z2) y = 0 := by
        intro j k
        exact congrFun (congrArg (fun t => t.2.2) hz) ⟨j, k⟩
      exact sub_eq_zero.mp (ker_eq_zero S r hr hdist i x0
        (fun y => hx0min y (Finset.mem_univ y)) (z1 - z2) hsum hx0 hother)
    have hrank := LinearMap.finrank_le_finrank_of_injective hinj
    rw [Module.finrank_pi_fintype, Module.finrank_prod, Module.finrank_prod,
      Module.finrank_self, Module.finrank_pi_fintype] at hrank
    simp only [Module.finrank_self, Finset.sum_const, Finset.card_univ, smul_eq_mul,
      mul_one, Fintype.card_coe] at hrank
    have hidx : Fintype.card Idx =
        ∑ j ∈ Finset.univ.erase i, ((S.image (fun x => x j)).card - 1) := by
      dsimp only [Idx]
      rw [Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      exact (Finset.sum_subtype (Finset.univ.erase i) (fun j => by simp)
        (fun j => (S.image (fun x => x j)).card - 1)).symm
    rw [hidx] at hrank
    omega
