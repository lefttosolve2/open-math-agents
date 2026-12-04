import OMAReductions.R_KotzigConjecture_kotzig_conjecture_R2
import Mathlib

-- Credit: @Oceanswave

/-!
# Proof of `KotzigConjecture.kotzig_conjecture.R2.H1`

Any finite tree `C` with `k` edges ordered consecutively so that adjacent edges share a vertex
admits a graceful labeling `g : U ↪ Fin (k + 1)` realizing every difference `1 ≤ r ≤ k`.

Because every edge of a tree is a bridge, the edges incident to any fixed vertex `x` form a
contiguous interval in the ordering `e 0, …, e (k - 1)`. Using the canonical `2`-coloring
`col : U → Bool` of the tree (parity of distance from a root), write `e i = s(a i, b i)` with
`col (a i) = false` and `col (b i) = true`. Letting `cntA i` and `cntB i` count the distinct
`A`- and `B`-vertices appearing in `{e 0, …, e i}` minus `1`, consecutive incidence and the
interval property show that advancing `i` by `1` keeps one endpoint fixed and introduces a brand-new
other endpoint, so `cntA i + cntB i = i.val` and `cntA i = cntA j ↔ a i = a j` (and likewise for
`b`). Assigning `g (a i) = cntA i` and `g (b i) = k - cntB i` yields an injection into `Fin (k + 1)`
with `g (a i) + (k - i.val) = g (b i)` for every `i : Fin k`, hitting all differences `1 ≤ r ≤ k`.
-/

open SimpleGraph
open scoped Finset

theorem OMA.solution : OMA.R_KotzigConjecture_kotzig_conjecture_R2.H1 := by
  intro U _ C hT k hk hord
  classical
  let : Fintype U := Fintype.ofFinite U
  have hcardU : Fintype.card U = k + 1 := by
    have h1 := hT.card_edgeFinset
    have h2 : C.edgeFinset.card = k := by
      rw [← hk, Set.ncard_eq_toFinset_card']
      congr 1
    omega
  by_cases hk0 : k = 0
  · subst hk0
    let eqv : U ≃ Fin 1 := Fintype.equivFinOfCardEq hcardU
    exact ⟨eqv.toEmbedding, fun r hr hle => by omega⟩
  have hkpos : 0 < k := by omega
  obtain ⟨edge, hadj_ord⟩ := hord
  let e : Fin k → Sym2 U := fun i => (edge i).val
  have he_mem : ∀ i : Fin k, e i ∈ C.edgeSet := fun i => (edge i).property
  have he_inj : Function.Injective e := fun i j h => edge.injective (Subtype.ext h)
  have hsym2_eq : ∀ {s : Sym2 U} {x y : U}, x ≠ y → x ∈ s → y ∈ s → s = s(x, y) := by
    intro s x y hxy hx hy
    induction s using Sym2.ind with
    | h u v =>
      simp only [Sym2.mem_iff] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact absurd rfl hxy
      · rfl
      · exact Sym2.eq_swap
      · exact absurd rfl hxy
  obtain ⟨r₀⟩ := hT.connected.nonempty
  have hpath_ex : ∀ u : U, ∃ p : C.Walk r₀ u, p.IsPath := fun u =>
    let ⟨p, hp, _⟩ := hT.existsUnique_path r₀ u
    ⟨p, hp⟩
  choose p hp using hpath_ex
  let col : U → Bool := fun u => decide ((p u).length % 2 = 1)
  have hcol_adj : ∀ {u v : U}, C.Adj u v → col u ≠ col v := by
    intro u v huv
    have hlen : (p u).length = (p v).length + 1 ∨ (p v).length = (p u).length + 1 := by
      by_cases hv : v ∈ (p u).support
      · left
        have hEq := hT.isAcyclic.path_concat (hp v) (hp u) huv.symm hv
        rw [hEq, Walk.length_concat]
      · right
        have hu :=
          hT.isAcyclic.mem_support_of_ne_mem_support_of_adj_of_isPath (hp v) (hp u) huv.symm hv
        have hEq := hT.isAcyclic.path_concat (hp u) (hp v) huv hu
        rw [hEq, Walk.length_concat]
    dsimp only [col]
    rcases hlen with h | h <;> rw [h]
    · rcases Nat.mod_two_eq_zero_or_one (p v).length with h0 | h0 <;> simp [Nat.add_mod, h0]
    · rcases Nat.mod_two_eq_zero_or_one (p u).length with h0 | h0 <;> simp [Nat.add_mod, h0]
  have hinterval : ∀ (x : U) (i j l : Fin k), i < j → j < l → x ∈ e i → x ∈ e l → x ∈ e j := by
    intro x i j l hij hjl hxi hxl
    by_contra hxj
    let Sleft : Finset (Fin k) := Finset.univ.filter (fun m => m.val < j.val ∧ x ∈ e m)
    have hi_mem : i ∈ Sleft :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hij, hxi⟩
    let s : Fin k := Sleft.max' ⟨i, hi_mem⟩
    have hs_prop := (Finset.mem_filter.mp (Finset.max'_mem Sleft ⟨i, hi_mem⟩)).2
    have hs_lt_j : s.val < j.val := hs_prop.1
    have hxs : x ∈ e s := hs_prop.2
    let Sright : Finset (Fin k) := Finset.univ.filter (fun m => j.val < m.val ∧ x ∈ e m)
    have hl_mem : l ∈ Sright :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mp hjl, hxl⟩
    let t : Fin k := Sright.min' ⟨l, hl_mem⟩
    have ht_prop := (Finset.mem_filter.mp (Finset.min'_mem Sright ⟨l, hl_mem⟩)).2
    have hj_lt_t : j.val < t.val := ht_prop.1
    have hxt : x ∈ e t := ht_prop.2
    have hnot_between : ∀ m : Fin k, s.val < m.val → m.val < t.val → x ∉ e m := by
      intro m hsm hmt hxm
      rcases lt_trichotomy m.val j.val with hmj | hmj | hmj
      · have hmS : m ∈ Sleft := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hxm⟩
        have hle : m.val ≤ s.val := Fin.le_def.mp (Finset.le_max' Sleft m hmS)
        omega
      · exact hxj (Fin.ext hmj ▸ hxm)
      · have hmS : m ∈ Sright := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmj, hxm⟩
        have hle : t.val ≤ m.val := Fin.le_def.mp (Finset.min'_le Sright m hmS)
        omega
    have hs1_lt : s.val + 1 < k := by have := t.isLt; omega
    let s₁ : Fin k := ⟨s.val + 1, hs1_lt⟩
    obtain ⟨y, hys, hys₁⟩ := hadj_ord s s₁ rfl
    have hyx : y ≠ x := fun h =>
      hnot_between s₁ (by dsimp only [s₁]; omega) (by dsimp only [s₁]; omega) (h ▸ hys₁)
    have hes_eq : e s = s(y, x) := hsym2_eq hyx hys hxs
    have hadj_yx : C.Adj y x := by
      have hm := he_mem s
      rw [hes_eq] at hm
      exact C.mem_edgeSet.mp hm
    have hwalk : ∀ d : ℕ, (hd : s.val + 1 + d ≤ t.val) →
        ∀ z ∈ e ⟨s.val + 1 + d, by have := t.isLt; omega⟩,
        ∃ w : C.Walk y z, e s ∉ w.edges := by
      intro d
      induction d with
      | zero =>
        intro _ z hz
        by_cases hzy : z = y
        · subst hzy
          exact ⟨Walk.nil, by simp⟩
        · have he1 : e s₁ = s(y, z) := hsym2_eq (Ne.symm hzy) hys₁ hz
          have hadj_yz : C.Adj y z := by
            have hm := he_mem s₁
            rw [he1] at hm
            exact C.mem_edgeSet.mp hm
          refine ⟨Walk.cons hadj_yz Walk.nil, ?_⟩
          simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton]
          intro hEq
          rw [← he1] at hEq
          have hss₁ : s.val = s₁.val := congrArg Fin.val (he_inj hEq)
          dsimp only [s₁] at hss₁
          omega
      | succ d ih =>
        intro hd z hz
        let m : Fin k := ⟨s.val + 1 + d, by have := t.isLt; omega⟩
        let m' : Fin k := ⟨s.val + 1 + (d + 1), by have := t.isLt; omega⟩
        obtain ⟨v, hvm, hvm'⟩ := hadj_ord m m' (by dsimp only [m, m']; omega)
        obtain ⟨w₁, hw₁⟩ := ih (by omega) v hvm
        by_cases hzv : z = v
        · subst hzv
          exact ⟨w₁, hw₁⟩
        · have hem' : e m' = s(v, z) := hsym2_eq (Ne.symm hzv) hvm' hz
          have hadj_vz : C.Adj v z := by
            have hm := he_mem m'
            rw [hem'] at hm
            exact C.mem_edgeSet.mp hm
          refine ⟨w₁.concat hadj_vz, ?_⟩
          rw [Walk.edges_concat, List.concat_eq_append, List.mem_append, List.mem_singleton]
          rintro (hmem | hEq)
          · exact hw₁ hmem
          · rw [← hem'] at hEq
            have hsm' : s.val = m'.val := congrArg Fin.val (he_inj hEq)
            dsimp only [m'] at hsm'
            omega
    have hdt : s.val + 1 + (t.val - (s.val + 1)) = t.val := by omega
    have hxt' : x ∈ e ⟨s.val + 1 + (t.val - (s.val + 1)), by have := t.isLt; omega⟩ := by
      have : (⟨s.val + 1 + (t.val - (s.val + 1)), by have := t.isLt; omega⟩ : Fin k) = t :=
        Fin.ext hdt
      rw [this]
      exact hxt
    obtain ⟨w, hw⟩ := hwalk (t.val - (s.val + 1)) (by omega) x hxt'
    have hbridge : C.IsBridge s(y, x) :=
      (isAcyclic_iff_forall_adj_isBridge.mp hT.isAcyclic) hadj_yx
    have hmem_w : s(y, x) ∈ w.edges := (isBridge_iff_forall_walk_mem_edges.mp hbridge) w
    exact hw (hes_eq ▸ hmem_w)
  have horient : ∀ i : Fin k, ∃ ab : U × U, e i = s(ab.1, ab.2) ∧
      col ab.1 = false ∧ col ab.2 = true := by
    intro i
    have hm := he_mem i
    generalize hEi : e i = s at hm ⊢
    induction s using Sym2.ind with
    | h u v =>
      have huv : C.Adj u v := C.mem_edgeSet.mp hm
      have hne := hcol_adj huv
      cases hu : col u <;> cases hv : col v
      · exact absurd (hu.trans hv.symm) hne
      · exact ⟨(u, v), rfl, hu, hv⟩
      · exact ⟨(v, u), Sym2.eq_swap, hv, hu⟩
      · exact absurd (hu.trans hv.symm) hne
  choose ab hab using horient
  let a : Fin k → U := fun i => (ab i).1
  let b : Fin k → U := fun i => (ab i).2
  have he_ab : ∀ i : Fin k, e i = s(a i, b i) := fun i => (hab i).1
  have ha_col : ∀ i : Fin k, col (a i) = false := fun i => (hab i).2.1
  have hb_col : ∀ i : Fin k, col (b i) = true := fun i => (hab i).2.2
  have hadj_ab : ∀ i : Fin k, C.Adj (a i) (b i) := by
    intro i
    have hm := he_mem i
    rw [he_ab i] at hm
    exact C.mem_edgeSet.mp hm
  have hmem_e_eq : ∀ {i : Fin k} {u : U}, u ∈ e i →
      (col u = false → u = a i) ∧ (col u = true → u = b i) := by
    intro i u hu
    rw [he_ab i, Sym2.mem_iff] at hu
    constructor <;> intro hcu <;> rcases hu with rfl | rfl
    · rfl
    · rw [hb_col i] at hcu; simp at hcu
    · rw [ha_col i] at hcu; simp at hcu
    · rfl
  have hcover : ∀ u : U, ∃ i : Fin k, u ∈ e i := by
    intro u
    let i₀ : Fin k := ⟨0, hkpos⟩
    have hne_ab : a i₀ ≠ b i₀ := by
      intro hEq
      have h1 := ha_col i₀
      rw [hEq, hb_col i₀] at h1
      simp at h1
    obtain ⟨v, huv⟩ : ∃ v : U, u ≠ v := by
      by_cases h : u = a i₀
      · exact ⟨b i₀, h ▸ hne_ab⟩
      · exact ⟨a i₀, h⟩
    obtain ⟨w⟩ := hT.connected u v
    cases w with
    | nil => exact absurd rfl huv
    | @cons _ w₁ _ hstep _ =>
      obtain ⟨i, hi⟩ := edge.surjective ⟨s(u, w₁), C.mem_edgeSet.mpr hstep⟩
      refine ⟨i, ?_⟩
      change u ∈ (edge i).val
      rw [hi]
      simp
  let pref (i : Fin k) : Finset (Fin k) := Finset.univ.filter (fun j => j ≤ i)
  let cntA (i : Fin k) : ℕ := #((pref i).image a) - 1
  let cntB (i : Fin k) : ℕ := #((pref i).image b) - 1
  have hpref_posA : ∀ i : Fin k, 1 ≤ #((pref i).image a) := by
    intro i
    exact Finset.card_pos.mpr ⟨a i, Finset.mem_image_of_mem a
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl i⟩)⟩
  have hpref_posB : ∀ i : Fin k, 1 ≤ #((pref i).image b) := by
    intro i
    exact Finset.card_pos.mpr ⟨b i, Finset.mem_image_of_mem b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl i⟩)⟩
  have hstep : ∀ i i' : Fin k, i'.val = i.val + 1 →
      (a i' = a i ∧ cntA i' = cntA i ∧ cntB i' = cntB i + 1) ∨
      (b i' = b i ∧ cntA i' = cntA i + 1 ∧ cntB i' = cntB i) := by
    intro i i' hstep
    have hpref_eq : pref i' = insert i' (pref i) := by
      ext j
      simp only [pref, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
      constructor
      · intro hle
        rcases eq_or_lt_of_le hle with hEq | hlt
        · exact Or.inl (Fin.ext hEq)
        · exact Or.inr (by omega)
      · rintro (rfl | hle)
        · exact le_refl _
        · omega
    have himgA : (pref i').image a = insert (a i') ((pref i).image a) := by
      rw [hpref_eq, Finset.image_insert]
    have himgB : (pref i').image b = insert (b i') ((pref i).image b) := by
      rw [hpref_eq, Finset.image_insert]
    obtain ⟨u, hui, hui'⟩ := hadj_ord i i' hstep
    cases hcu : col u
    · left
      have hu1 : u = a i := (hmem_e_eq hui).1 hcu
      have hu2 : u = a i' := (hmem_e_eq hui').1 hcu
      have haeq : a i' = a i := hu2.symm.trans hu1
      have ha_mem : a i' ∈ (pref i).image a := by
        rw [haeq]
        exact Finset.mem_image_of_mem a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl i⟩)
      have hcntA : cntA i' = cntA i := by
        dsimp only [cntA]
        rw [himgA, Finset.insert_eq_of_mem ha_mem]
      have hb_notMem : b i' ∉ (pref i).image b := by
        intro hmem
        obtain ⟨j, hj_pref, hbj⟩ := Finset.mem_image.mp hmem
        have hji : j ≤ i := (Finset.mem_filter.mp hj_pref).2
        have hbne : b i' ≠ b i := by
          intro hbeq
          have heeq : e i' = e i := by rw [he_ab i', he_ab i, haeq, hbeq]
          have : i'.val = i.val := congrArg Fin.val (he_inj heeq)
          omega
        have hjlt : j < i := lt_of_le_of_ne hji (fun h => hbne (h ▸ hbj.symm))
        have hilt : i < i' := Fin.lt_def.mpr (by omega)
        have hbj_mem : b i' ∈ e j := by rw [he_ab j, hbj]; simp
        have hbi'_mem : b i' ∈ e i' := by rw [he_ab i']; simp
        have hbi_mem : b i' ∈ e i := hinterval (b i') j i i' hjlt hilt hbj_mem hbi'_mem
        exact hbne ((hmem_e_eq hbi_mem).2 (hb_col i'))
      have hcntB : cntB i' = cntB i + 1 := by
        dsimp only [cntB]
        rw [himgB, Finset.card_insert_of_notMem hb_notMem]
        have := hpref_posB i
        omega
      exact ⟨haeq, hcntA, hcntB⟩
    · right
      have hu1 : u = b i := (hmem_e_eq hui).2 hcu
      have hu2 : u = b i' := (hmem_e_eq hui').2 hcu
      have hbeq : b i' = b i := hu2.symm.trans hu1
      have hb_mem : b i' ∈ (pref i).image b := by
        rw [hbeq]
        exact Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_refl i⟩)
      have hcntB : cntB i' = cntB i := by
        dsimp only [cntB]
        rw [himgB, Finset.insert_eq_of_mem hb_mem]
      have ha_notMem : a i' ∉ (pref i).image a := by
        intro hmem
        obtain ⟨j, hj_pref, haj⟩ := Finset.mem_image.mp hmem
        have hji : j ≤ i := (Finset.mem_filter.mp hj_pref).2
        have hane : a i' ≠ a i := by
          intro haeq
          have heeq : e i' = e i := by rw [he_ab i', he_ab i, haeq, hbeq]
          have : i'.val = i.val := congrArg Fin.val (he_inj heeq)
          omega
        have hjlt : j < i := lt_of_le_of_ne hji (fun h => hane (h ▸ haj.symm))
        have hilt : i < i' := Fin.lt_def.mpr (by omega)
        have haj_mem : a i' ∈ e j := by rw [he_ab j, haj]; simp
        have hai'_mem : a i' ∈ e i' := by rw [he_ab i']; simp
        have hai_mem : a i' ∈ e i := hinterval (a i') j i i' hjlt hilt haj_mem hai'_mem
        exact hane ((hmem_e_eq hai_mem).1 (ha_col i'))
      have hcntA : cntA i' = cntA i + 1 := by
        dsimp only [cntA]
        rw [himgA, Finset.card_insert_of_notMem ha_notMem]
        have := hpref_posA i
        omega
      exact ⟨hbeq, hcntA, hcntB⟩
  have hsum_val : ∀ n : ℕ, (hn : n < k) → cntA ⟨n, hn⟩ + cntB ⟨n, hn⟩ = n := by
    intro n
    induction n with
    | zero =>
      intro hn
      have hp0 : pref ⟨0, hn⟩ = {⟨0, hn⟩} := by
        ext j
        simp only [pref, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          Fin.le_def, Fin.ext_iff]
        omega
      dsimp only [cntA, cntB]
      rw [hp0, Finset.image_singleton, Finset.image_singleton, Finset.card_singleton,
        Finset.card_singleton]
    | succ n ih =>
      intro hn
      have hprev := ih (by omega)
      rcases hstep ⟨n, by omega⟩ ⟨n + 1, hn⟩ rfl with ⟨_, hA, hB⟩ | ⟨_, hA, hB⟩ <;> omega
  have hmonoA : ∀ {i j : Fin k}, i ≤ j → cntA i ≤ cntA j := by
    intro i j hij
    have hsub : pref i ⊆ pref j := by
      intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hm).2 hij⟩
    have hle := Finset.card_le_card (Finset.image_subset_image (f := a) hsub)
    dsimp only [cntA]
    omega
  have hmonoB : ∀ {i j : Fin k}, i ≤ j → cntB i ≤ cntB j := by
    intro i j hij
    have hsub : pref i ⊆ pref j := by
      intro m hm
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_trans (Finset.mem_filter.mp hm).2 hij⟩
    have hle := Finset.card_le_card (Finset.image_subset_image (f := b) hsub)
    dsimp only [cntB]
    omega
  have ha_eq_of_le : ∀ {i j : Fin k}, i ≤ j → (cntA i = cntA j ↔ a i = a j) := by
    intro i j hij
    constructor
    · intro hcnt
      by_contra hne
      let Bad : Finset (Fin k) :=
        Finset.univ.filter (fun m => i.val < m.val ∧ m.val ≤ j.val ∧ a m ≠ a i)
      have hj_bad : j ∈ Bad := by
        have hilt : i.val < j.val := by
          have hle := Fin.le_def.mp hij
          by_cases hEq : i.val = j.val
          · exact absurd (congrArg a (Fin.ext hEq)) hne
          · omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, le_refl _, Ne.symm hne⟩
      let m : Fin k := Bad.min' ⟨j, hj_bad⟩
      have hm_prop := (Finset.mem_filter.mp (Finset.min'_mem Bad ⟨j, hj_bad⟩)).2
      let m₀ : Fin k := ⟨m.val - 1, by have := m.isLt; omega⟩
      have ham₀ : a m₀ = a i := by
        by_cases hm₀i : m₀ = i
        · rw [hm₀i]
        · by_contra hne'
          have hm₀_bad : m₀ ∈ Bad := by
            have : i.val < m₀.val := by
              have hne_val : m₀.val ≠ i.val := fun h => hm₀i (Fin.ext h)
              dsimp only [m₀] at hne_val ⊢
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this, by dsimp only [m₀]; omega, hne'⟩
          have hle : m.val ≤ m₀.val := Fin.le_def.mp (Finset.min'_le Bad m₀ hm₀_bad)
          dsimp only [m₀] at hle
          omega
      have hst := hstep m₀ m (by dsimp only [m₀]; omega)
      have hinc : cntA m = cntA m₀ + 1 := by
        rcases hst with ⟨haeq, _, _⟩ | ⟨_, hinc, _⟩
        · exact absurd (haeq.trans ham₀) hm_prop.2.2
        · exact hinc
      have h1 : cntA i ≤ cntA m₀ := hmonoA (Fin.le_def.mpr (by dsimp only [m₀]; omega))
      have h2 : cntA m ≤ cntA j := hmonoA (Fin.le_def.mpr hm_prop.2.1)
      omega
    · intro haeq
      have hconst : ∀ d : ℕ, (hd : i.val + d ≤ j.val) →
          cntA ⟨i.val + d, by have := j.isLt; omega⟩ = cntA i := by
        intro d
        induction d with
        | zero =>
          intro _
          congr 1
        | succ d ih =>
          intro hd
          let m : Fin k := ⟨i.val + d, by have := j.isLt; omega⟩
          let m' : Fin k := ⟨i.val + (d + 1), by have := j.isLt; omega⟩
          have hprev := ih (by omega)
          have hai_e : a i ∈ e i := by rw [he_ab i]; simp
          have haj_e : a i ∈ e j := by rw [haeq, he_ab j]; simp
          have ham : a m = a i := by
            by_cases hmi : m = i
            · rw [hmi]
            · have hne_val : m.val ≠ i.val := fun h => hmi (Fin.ext h)
              have him : i < m := Fin.lt_def.mpr (by dsimp only [m] at hne_val ⊢; omega)
              have hmj : m < j := Fin.lt_def.mpr (by dsimp only [m]; omega)
              exact ((hmem_e_eq (hinterval (a i) i m j him hmj hai_e haj_e)).1 (ha_col i)).symm
          have ham' : a m' = a i := by
            by_cases hm'j : m' = j
            · rw [hm'j, haeq]
            · have him' : i < m' := Fin.lt_def.mpr (by dsimp only [m']; omega)
              have hm'j' : m' < j := Fin.lt_def.mpr (by
                have hne_val : m'.val ≠ j.val := fun h => hm'j (Fin.ext h)
                dsimp only [m'] at hne_val ⊢
                omega)
              exact ((hmem_e_eq (hinterval (a i) i m' j him' hm'j' hai_e haj_e)).1 (ha_col i)).symm
          rcases hstep m m' (by dsimp only [m, m']; omega) with ⟨_, hEq, _⟩ | ⟨hbeq, _, _⟩
          · exact hEq.trans hprev
          · exfalso
            have heeq : e m' = e m := by rw [he_ab m', he_ab m, ham', ham, hbeq]
            have : m'.val = m.val := congrArg Fin.val (he_inj heeq)
            dsimp only [m, m'] at this
            omega
      have hfin : (⟨i.val + (j.val - i.val), by have := j.isLt; have := Fin.le_def.mp hij; omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp only; have := Fin.le_def.mp hij; omega)
      have hres := hconst (j.val - i.val) (by have := Fin.le_def.mp hij; omega)
      rw [hfin] at hres
      exact hres.symm
  have hb_eq_of_le : ∀ {i j : Fin k}, i ≤ j → (cntB i = cntB j ↔ b i = b j) := by
    intro i j hij
    constructor
    · intro hcnt
      by_contra hne
      let Bad : Finset (Fin k) :=
        Finset.univ.filter (fun m => i.val < m.val ∧ m.val ≤ j.val ∧ b m ≠ b i)
      have hj_bad : j ∈ Bad := by
        have hilt : i.val < j.val := by
          have hle := Fin.le_def.mp hij
          by_cases hEq : i.val = j.val
          · exact absurd (congrArg b (Fin.ext hEq)) hne
          · omega
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hilt, le_refl _, Ne.symm hne⟩
      let m : Fin k := Bad.min' ⟨j, hj_bad⟩
      have hm_prop := (Finset.mem_filter.mp (Finset.min'_mem Bad ⟨j, hj_bad⟩)).2
      let m₀ : Fin k := ⟨m.val - 1, by have := m.isLt; omega⟩
      have hbm₀ : b m₀ = b i := by
        by_cases hm₀i : m₀ = i
        · rw [hm₀i]
        · by_contra hne'
          have hm₀_bad : m₀ ∈ Bad := by
            have : i.val < m₀.val := by
              have hne_val : m₀.val ≠ i.val := fun h => hm₀i (Fin.ext h)
              dsimp only [m₀] at hne_val ⊢
              omega
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, this, by dsimp only [m₀]; omega, hne'⟩
          have hle : m.val ≤ m₀.val := Fin.le_def.mp (Finset.min'_le Bad m₀ hm₀_bad)
          dsimp only [m₀] at hle
          omega
      have hst := hstep m₀ m (by dsimp only [m₀]; omega)
      have hinc : cntB m = cntB m₀ + 1 := by
        rcases hst with ⟨_, _, hinc⟩ | ⟨hbeq, _, _⟩
        · exact hinc
        · exact absurd (hbeq.trans hbm₀) hm_prop.2.2
      have h1 : cntB i ≤ cntB m₀ := hmonoB (Fin.le_def.mpr (by dsimp only [m₀]; omega))
      have h2 : cntB m ≤ cntB j := hmonoB (Fin.le_def.mpr hm_prop.2.1)
      omega
    · intro hbeq
      have hconst : ∀ d : ℕ, (hd : i.val + d ≤ j.val) →
          cntB ⟨i.val + d, by have := j.isLt; omega⟩ = cntB i := by
        intro d
        induction d with
        | zero =>
          intro _
          congr 1
        | succ d ih =>
          intro hd
          let m : Fin k := ⟨i.val + d, by have := j.isLt; omega⟩
          let m' : Fin k := ⟨i.val + (d + 1), by have := j.isLt; omega⟩
          have hprev := ih (by omega)
          have hbi_e : b i ∈ e i := by rw [he_ab i]; simp
          have hbj_e : b i ∈ e j := by rw [hbeq, he_ab j]; simp
          have hbm : b m = b i := by
            by_cases hmi : m = i
            · rw [hmi]
            · have hne_val : m.val ≠ i.val := fun h => hmi (Fin.ext h)
              have him : i < m := Fin.lt_def.mpr (by dsimp only [m] at hne_val ⊢; omega)
              have hmj : m < j := Fin.lt_def.mpr (by dsimp only [m]; omega)
              exact ((hmem_e_eq (hinterval (b i) i m j him hmj hbi_e hbj_e)).2 (hb_col i)).symm
          have hbm' : b m' = b i := by
            by_cases hm'j : m' = j
            · rw [hm'j, hbeq]
            · have him' : i < m' := Fin.lt_def.mpr (by dsimp only [m']; omega)
              have hm'j' : m' < j := Fin.lt_def.mpr (by
                have hne_val : m'.val ≠ j.val := fun h => hm'j (Fin.ext h)
                dsimp only [m'] at hne_val ⊢
                omega)
              exact ((hmem_e_eq (hinterval (b i) i m' j him' hm'j' hbi_e hbj_e)).2 (hb_col i)).symm
          rcases hstep m m' (by dsimp only [m, m']; omega) with ⟨haeq, _, _⟩ | ⟨_, _, hEq⟩
          · exfalso
            have heeq : e m' = e m := by rw [he_ab m', he_ab m, haeq, hbm', hbm]
            have : m'.val = m.val := congrArg Fin.val (he_inj heeq)
            dsimp only [m, m'] at this
            omega
          · exact hEq.trans hprev
      have hfin : (⟨i.val + (j.val - i.val), by have := j.isLt; have := Fin.le_def.mp hij; omega⟩ : Fin k) = j :=
        Fin.ext (by dsimp only; have := Fin.le_def.mp hij; omega)
      have hres := hconst (j.val - i.val) (by have := Fin.le_def.mp hij; omega)
      rw [hfin] at hres
      exact hres.symm
  have ha_iff : ∀ i j : Fin k, cntA i = cntA j ↔ a i = a j := by
    intro i j
    rcases le_total i j with hij | hji
    · exact ha_eq_of_le hij
    · rw [eq_comm, eq_comm (a := a i)]
      exact ha_eq_of_le hji
  have hb_iff : ∀ i j : Fin k, cntB i = cntB j ↔ b i = b j := by
    intro i j
    rcases le_total i j with hij | hji
    · exact hb_eq_of_le hij
    · rw [eq_comm, eq_comm (a := b i)]
      exact hb_eq_of_le hji
  let Atot : ℕ := #(Finset.univ.image a)
  let Btot : ℕ := #(Finset.univ.image b)
  have hAB_tot : Atot + Btot = k + 1 := by
    have hdisj : Disjoint (Finset.univ.image a) (Finset.univ.image b) := by
      rw [Finset.disjoint_left]
      intro u huA huB
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp huA
      obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huB
      have h1 := ha_col i
      rw [← hj, hb_col j] at h1
      simp at h1
    have hunion : Finset.univ.image a ∪ Finset.univ.image b = Finset.univ := by
      ext u
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      obtain ⟨i, hi⟩ := hcover u
      cases hcu : col u
      · exact Or.inl ⟨i, ((hmem_e_eq hi).1 hcu).symm⟩
      · exact Or.inr ⟨i, ((hmem_e_eq hi).2 hcu).symm⟩
    dsimp only [Atot, Btot]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, hcardU]
  have hcntA_lt : ∀ i : Fin k, cntA i < Atot := by
    intro i
    have hle : #((pref i).image a) ≤ Atot := by
      dsimp only [Atot]
      exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    have hpos := hpref_posA i
    dsimp only [cntA]
    omega
  have hcntB_lt : ∀ i : Fin k, cntB i < Btot := by
    intro i
    have hle : #((pref i).image b) ≤ Btot := by
      dsimp only [Btot]
      exact Finset.card_le_card (Finset.image_subset_image (Finset.subset_univ _))
    have hpos := hpref_posB i
    dsimp only [cntB]
    omega
  choose idx hidx using hcover
  let gVal : U → ℕ := fun u => if col u = false then cntA (idx u) else k - cntB (idx u)
  have hgVal_lt : ∀ u : U, gVal u < k + 1 := by
    intro u
    dsimp only [gVal]
    split_ifs
    · have := hcntA_lt (idx u)
      have := hcntB_lt (idx u)
      omega
    · omega
  have hgVal_a : ∀ i : Fin k, gVal (a i) = cntA i := by
    intro i
    dsimp only [gVal]
    rw [if_pos (ha_col i)]
    have haeq : a (idx (a i)) = a i := ((hmem_e_eq (hidx (a i))).1 (ha_col i)).symm
    exact (ha_iff (idx (a i)) i).mpr haeq
  have hgVal_b : ∀ i : Fin k, gVal (b i) = k - cntB i := by
    intro i
    dsimp only [gVal]
    rw [if_neg (by rw [hb_col i]; decide)]
    have hbeq : b (idx (b i)) = b i := ((hmem_e_eq (hidx (b i))).2 (hb_col i)).symm
    rw [(hb_iff (idx (b i)) i).mpr hbeq]
  have hgVal_inj : Function.Injective gVal := by
    intro u v huv
    cases hcu : col u <;> cases hcv : col v
    · have hu_eq : u = a (idx u) := (hmem_e_eq (hidx u)).1 hcu
      have hv_eq : v = a (idx v) := (hmem_e_eq (hidx v)).1 hcv
      dsimp only [gVal] at huv
      rw [if_pos hcu, if_pos hcv] at huv
      rw [hu_eq, hv_eq]
      exact (ha_iff (idx u) (idx v)).mp huv
    · exfalso
      dsimp only [gVal] at huv
      rw [if_pos hcu, if_neg (by rw [hcv]; decide)] at huv
      have := hcntA_lt (idx u)
      have := hcntB_lt (idx v)
      omega
    · exfalso
      dsimp only [gVal] at huv
      rw [if_neg (by rw [hcu]; decide), if_pos hcv] at huv
      have := hcntB_lt (idx u)
      have := hcntA_lt (idx v)
      omega
    · have hu_eq : u = b (idx u) := (hmem_e_eq (hidx u)).2 hcu
      have hv_eq : v = b (idx v) := (hmem_e_eq (hidx v)).2 hcv
      dsimp only [gVal] at huv
      rw [if_neg (by rw [hcu]; decide), if_neg (by rw [hcv]; decide)] at huv
      have h1 := hcntA_lt (idx u)
      have h2 := hcntB_lt (idx u)
      have h3 := hcntA_lt (idx v)
      have h4 := hcntB_lt (idx v)
      have hBeq : cntB (idx u) = cntB (idx v) := by omega
      rw [hu_eq, hv_eq]
      exact (hb_iff (idx u) (idx v)).mp hBeq
  let g : U ↪ Fin (k + 1) :=
    ⟨fun u => ⟨gVal u, hgVal_lt u⟩, fun _ _ h => hgVal_inj (congrArg Fin.val h)⟩
  refine ⟨g, fun r hr hrk => ?_⟩
  let i : Fin k := ⟨k - r, by omega⟩
  refine ⟨a i, b i, hadj_ab i, ?_⟩
  change gVal (a i) + r = gVal (b i)
  rw [hgVal_a i, hgVal_b i]
  have hsi := hsum_val i.val i.isLt
  have hfi : (⟨i.val, i.isLt⟩ : Fin k) = i := rfl
  rw [hfi] at hsi
  have hival : i.val = k - r := rfl
  rw [hival] at hsi
  omega
