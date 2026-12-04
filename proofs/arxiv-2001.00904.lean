import OMAStatements.S_arxiv_2001_00904

namespace OMA.P_arxiv_2001_00904

open OMA.S_arxiv_2001_00904 Set
open scoped Topology

theorem solution : type_of% @OMA.S_arxiv_2001_00904.main := by
  intro γ hrc
  classical
  let S : Set ℝ := {x ∈ Ico (0 : ℝ) 1 | 0 < γ x}
  have hS_right : ∀ x ∈ S, ∃ δ : ℝ, 0 < δ ∧ Ico x (x + δ) ⊆ S := by
    intro x hx
    have hx_mem : x ∈ Ico (0 : ℝ) 1 := hx.1
    have hγx : 0 < γ x := hx.2
    have hcont := hrc x hx_mem
    have hnhds : Ioi (0 : ℝ) ∈ 𝓝 (γ x) := Ioi_mem_nhds hγx
    have hpre : γ ⁻¹' Ioi (0 : ℝ) ∈ 𝓝[≥] x := hcont hnhds
    rw [Metric.mem_nhdsWithin_iff] at hpre
    obtain ⟨ε, hε_pos, hε_sub⟩ := hpre
    let δ : ℝ := min ε (1 - x)
    have hδ_pos : 0 < δ := lt_min hε_pos (by linarith [hx_mem.2])
    refine ⟨δ, hδ_pos, fun y hy => ?_⟩
    have hy0 : 0 ≤ y := le_trans hx_mem.1 hy.1
    have hy1 : y < 1 := lt_of_lt_of_le hy.2 (by linarith [min_le_right ε (1 - x)])
    have hy_ball : y ∈ Metric.ball x ε := by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hy.1])]
      exact lt_of_lt_of_le (by linarith [hy.2]) (min_le_left ε (1 - x))
    exact ⟨⟨hy0, hy1⟩, hε_sub ⟨hy_ball, hy.1⟩⟩
  let C : ℝ → Set ℝ := fun x => {y ∈ S | uIcc x y ⊆ S}
  have hC_sub : ∀ x, C x ⊆ S := fun x _ hy => hy.1
  have hC_self : ∀ x ∈ S, x ∈ C x := fun x hx => ⟨hx, by simpa using hx⟩
  have hC_bddBelow : ∀ x, BddBelow (C x) := fun x => ⟨0, fun y hy => hy.1.1.1⟩
  have hC_bddAbove : ∀ x, BddAbove (C x) := fun x => ⟨1, fun y hy => le_of_lt hy.1.1.2⟩
  have huIcc_trans : ∀ {x y z : ℝ}, uIcc x y ⊆ S → uIcc y z ⊆ S → uIcc x z ⊆ S := by
    intro x y z hxy hyz w hw
    have hmem : w ∈ uIcc x y ∪ uIcc y z := uIcc_subset_uIcc_union_uIcc hw
    rcases hmem with h1 | h2
    · exact hxy h1
    · exact hyz h2
  have hC_symm : ∀ {x y : ℝ}, y ∈ C x → x ∈ S → x ∈ C y := fun hy hx =>
    ⟨hx, by rw [uIcc_comm]; exact hy.2⟩
  have hC_eq_of_mem : ∀ {x y : ℝ}, x ∈ S → y ∈ C x → C y = C x := by
    intro x y hx hy
    ext z
    constructor
    · intro hz
      exact ⟨hz.1, huIcc_trans hy.2 hz.2⟩
    · intro hz
      have hxy : uIcc y x ⊆ S := by rw [uIcc_comm]; exact hy.2
      exact ⟨hz.1, huIcc_trans hxy hz.2⟩
  have hC_interval : ∀ x ∈ S,
      let a := sInf (C x)
      let b := sSup (C x)
      a < b ∧ (C x = Ioo a b ∨ C x = Ico a b) := by
    intro x hx
    dsimp only
    set a := sInf (C x)
    set b := sSup (C x)
    have hne : (C x).Nonempty := ⟨x, hC_self x hx⟩
    have hax : a ≤ x := csInf_le (hC_bddBelow x) (hC_self x hx)
    obtain ⟨δ, hδ_pos, hδ_sub⟩ := hS_right x hx
    have hxd_mem : x + δ / 2 ∈ C x := by
      refine ⟨hδ_sub ⟨by linarith, by linarith⟩, fun w hw => ?_⟩
      rw [uIcc_of_le (by linarith)] at hw
      exact hδ_sub ⟨hw.1, by linarith [hw.2]⟩
    have hxb : x + δ / 2 ≤ b := le_csSup (hC_bddAbove x) hxd_mem
    have hab : a < b := by linarith
    have hIoo_sub : Ioo a b ⊆ C x := by
      intro z ⟨haz, hzb⟩
      obtain ⟨u, hu, huz⟩ := exists_lt_of_csInf_lt hne haz
      obtain ⟨v, hv, hzv⟩ := exists_lt_of_lt_csSup hne hzb
      have huv : uIcc u v ⊆ S := huIcc_trans (by rw [uIcc_comm]; exact hu.2) hv.2
      have hzu : uIcc u z ⊆ uIcc u v := by
        intro w hw
        rw [uIcc_of_le huz.le] at hw
        rw [uIcc_of_le (huz.trans hzv).le]
        exact ⟨hw.1, hw.2.trans hzv.le⟩
      have hzS : z ∈ S := huv (hzu (right_mem_uIcc))
      exact ⟨hzS, huIcc_trans hu.2 (hzu.trans huv)⟩
    have hb_not_mem : b ∉ C x := by
      intro hbC
      obtain ⟨δ', hδ'_pos, hδ'_sub⟩ := hS_right b hbC.1
      have hbd_mem : b + δ' / 2 ∈ C x := by
        have hbdS : b + δ' / 2 ∈ S := hδ'_sub ⟨by linarith, by linarith⟩
        refine ⟨hbdS, huIcc_trans hbC.2 fun w hw => ?_⟩
        rw [uIcc_of_le (by linarith)] at hw
        exact hδ'_sub ⟨hw.1, by linarith [hw.2]⟩
      have hle := le_csSup (hC_bddAbove x) hbd_mem
      linarith
    have hC_sub_Ico : C x ⊆ Ico a b := fun z hz =>
      ⟨csInf_le (hC_bddBelow x) hz,
        lt_of_le_of_ne (le_csSup (hC_bddAbove x) hz) fun hzb => hb_not_mem (hzb ▸ hz)⟩
    refine ⟨hab, ?_⟩
    by_cases ha_mem : a ∈ C x
    · right
      refine Subset.antisymm hC_sub_Ico fun z hz => ?_
      rcases eq_or_lt_of_le hz.1 with rfl | hlt
      · exact ha_mem
      · exact hIoo_sub ⟨hlt, hz.2⟩
    · left
      refine Subset.antisymm (fun z hz => ?_) hIoo_sub
      have hco := hC_sub_Ico hz
      exact ⟨lt_of_le_of_ne hco.1 fun hza => ha_mem (hza ▸ hz), hco.2⟩
  -- Index components by their left endpoints A = {sInf (C x) | x ∈ S}!
  let A : Set ℝ := {a : ℝ | ∃ x ∈ S, sInf (C x) = a}
  have hJ_uniq : ∀ x ∈ S, ∀ y ∈ S, sInf (C x) = sInf (C y) → C x = C y := by
    intro x hx y hy hinf
    obtain ⟨habx, hCx⟩ := hC_interval x hx
    obtain ⟨haby, hCy⟩ := hC_interval y hy
    let m := min (sSup (C x)) (sSup (C y))
    have hm_gt : sInf (C x) < m := lt_min habx (hinf ▸ haby)
    let mid := (sInf (C x) + m) / 2
    have hmid_x : mid ∈ C x := by
      have h1 : mid ∈ Ioo (sInf (C x)) (sSup (C x)) := by
        dsimp only [mid]
        exact ⟨by linarith, by linarith [min_le_left (sSup (C x)) (sSup (C y))]⟩
      rcases hCx with hCx | hCx
      · rwa [hCx]
      · rw [hCx]; exact ⟨h1.1.le, h1.2⟩
    have hmid_y : mid ∈ C y := by
      have h1 : mid ∈ Ioo (sInf (C y)) (sSup (C y)) := by
        dsimp only [mid]
        exact ⟨by linarith [hinf], by linarith [min_le_right (sSup (C x)) (sSup (C y))]⟩
      rcases hCy with hCy | hCy
      · rwa [hCy]
      · rw [hCy]; exact ⟨h1.1.le, h1.2⟩
    calc C x = C mid := (hC_eq_of_mem hx hmid_x).symm
      _ = C y := hC_eq_of_mem hy hmid_y
  let J : A → Set ℝ := fun i => C i.2.choose
  have hJ_spec : ∀ i : A, i.2.choose ∈ S ∧ sInf (C i.2.choose) = i.1 := fun i => i.2.choose_spec
  have hJ_disj : Pairwise fun i j : A => Disjoint (J i) (J j) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro z hzi hzj
    have h1 : C i.2.choose = C z := (hC_eq_of_mem (hJ_spec i).1 hzi).symm
    have h2 : C j.2.choose = C z := (hC_eq_of_mem (hJ_spec j).1 hzj).symm
    have hinf : i.1 = j.1 := by
      rw [← (hJ_spec i).2, ← (hJ_spec j).2, h1, h2]
    exact hij (Subtype.ext hinf)
  have hA_count : Countable A := by
    have hexQ : ∀ i : A, ∃ q : ℚ, (q : ℝ) ∈ J i := by
      intro i
      obtain ⟨hab, hJi⟩ := hC_interval i.2.choose (hJ_spec i).1
      obtain ⟨q, hqa, hqb⟩ := exists_rat_btwn hab
      refine ⟨q, ?_⟩
      dsimp only [J]
      rcases hJi with hJi | hJi
      · rw [hJi]; exact ⟨hqa, hqb⟩
      · rw [hJi]; exact ⟨hqa.le, hqb⟩
    choose q hq using hexQ
    have hq_inj : Function.Injective q := by
      intro i j heq
      by_contra hne
      have hdisj := hJ_disj hne
      have hmemj : (q i : ℝ) ∈ J j := heq ▸ hq j
      exact Set.disjoint_left.mp hdisj (hq i) hmemj
    exact Function.Injective.countable hq_inj
  refine ⟨A, hA_count, J, hJ_disj, ?_, ?_⟩
  · intro i
    obtain ⟨hab, hJi⟩ := hC_interval i.2.choose (hJ_spec i).1
    exact ⟨sInf (C i.2.choose), sSup (C i.2.choose), hab, hJi⟩
  · ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      let i : A := ⟨sInf (C x), ⟨x, hx, rfl⟩⟩
      refine ⟨i, ?_⟩
      have hEq : J i = C x := hJ_uniq i.2.choose (hJ_spec i).1 x hx (hJ_spec i).2
      rw [hEq]
      exact hC_self x hx
    · rintro ⟨i, hxi⟩
      exact hC_sub i.2.choose hxi

end OMA.P_arxiv_2001_00904

theorem OMA.solution : type_of% @OMA.S_arxiv_2001_00904.main :=
  OMA.P_arxiv_2001_00904.solution
