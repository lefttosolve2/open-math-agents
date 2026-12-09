import OMAStatements.S_mo_288787

open Set TopologicalSpace
namespace OMA.S_mo_288787

lemma fresh_interval {L : Type} [LinearOrder L] [NoMinOrder L] [NoMaxOrder L]
    [TopologicalSpace L] [OrderTopology L] (h : ¬ SeparableSpace L)
    {s : Set L} (hs : s.Countable) : ∃ a b c : L, a < b ∧ b < c ∧ Disjoint (Ioo a c) s := by
  classical
  have hn : ¬ Dense s := fun hd => h ⟨⟨s, hs, hd⟩⟩
  obtain ⟨b, hb⟩ : ∃ b, b ∉ closure s := by simpa only [Dense, not_forall] using hn
  obtain ⟨a, c, ⟨hab, hbc⟩, hac⟩ := mem_nhds_iff_exists_Ioo_subset.mp (isClosed_closure.isOpen_compl.mem_nhds hb)
  exact ⟨a, b, c, hab, hbc, disjoint_left.mpr fun x hx hxs => (hac hx) (subset_closure hxs)⟩

structure Split (L : Type) [LT L] where
  a : L
  b : L
  c : L
  ab : a < b
  bc : b < c

def Split.box {L : Type} [Preorder L] (p : Split L) : Set (L × L) := Ioo p.a p.b ×ˢ Ioo p.b p.c

lemma Split.box_disjoint {L : Type} [LinearOrder L] {p q : Split L}
    (h : p.b ∉ Ioo q.a q.c) : Disjoint p.box q.box := by
  refine disjoint_left.mpr ?_
  intro x hp hq
  exact h ⟨lt_trans hq.1.1 hp.1.2, lt_trans hp.2.1 hq.2.2⟩

lemma square_failure {L : Type} [LinearOrder L] [DenselyOrdered L] [NoMinOrder L]
    [NoMaxOrder L] [TopologicalSpace L] [OrderTopology L] (h : ¬ SeparableSpace L) : ¬ Ccc (L × L) := by
  classical
  intro hccc
  let S : Set (Set (Split L)) := {s | s.PairwiseDisjoint Split.box}
  obtain ⟨s, hs⟩ := zorn_subset S (by
    intro C hC hc
    refine ⟨⋃₀ C, ?_, fun t ht => subset_sUnion_of_mem ht⟩
    intro p hp q hq hpq
    obtain ⟨A, hA, hpA⟩ := mem_sUnion.mp hp
    obtain ⟨B, hB, hqB⟩ := mem_sUnion.mp hq
    rcases hc.total hA hB with hab | hba
    · exact hC hB (hab hpA) hqB hpq
    · exact hC hA hpA (hba hqB) hpq)
  have hsct : Countable s := hccc s (fun p => p.val.box)
    (fun p => isOpen_Ioo.prod isOpen_Ioo)
    (fun p => (nonempty_Ioo.mpr p.val.ab).prod (nonempty_Ioo.mpr p.val.bc))
    (fun p q hpq => hs.prop p.property q.property (fun e => hpq (Subtype.ext e)))
  have him : (Split.b '' s).Countable := (show s.Countable from hsct).image _
  obtain ⟨a, b, c, hab, hbc, hd⟩ := fresh_interval h him
  let p : Split L := ⟨a, b, c, hab, hbc⟩
  have hdis (q : Split L) (hq : q ∈ s) : Disjoint q.box p.box :=
    Split.box_disjoint (fun hbq => disjoint_left.mp hd hbq (mem_image_of_mem _ hq))
  have hins : insert p s ∈ S := by
    intro x hx y hy hxy
    rcases mem_insert_iff.mp hx with rfl | hx
    · rcases mem_insert_iff.mp hy with rfl | hy
      · exact (hxy rfl).elim
      · exact (hdis y hy).symm
    · rcases mem_insert_iff.mp hy with rfl | hy
      · exact hdis x hx
      · exact hs.prop hx hy hxy
  have hps : p ∈ s := hs.le_of_ge hins (subset_insert p s) (mem_insert p s)
  exact disjoint_left.mp hd (show p.b ∈ Ioo a c from ⟨hab, hbc⟩) (mem_image_of_mem _ hps)

lemma ccc_with_separable {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    [SeparableSpace B] (h : Ccc A) : Ccc (A × B) := by
  classical
  intro I U ho hn hd
  obtain ⟨D, hD, hDense⟩ := exists_countable_dense B
  let V (b : B) (i : I) : Set A := (fun a => (a, b)) ⁻¹' U i
  have hV (b : B) : {i | (V b i).Nonempty}.Countable := by
    apply h {i | (V b i).Nonempty} (fun i => V b i.val)
    · intro i
      exact (ho i.val).preimage (continuous_id.prodMk continuous_const)
    · exact fun i => i.property
    · intro i j hij
      exact (hd (fun e => hij (Subtype.ext e))).preimage _
  have hcover : (univ : Set I) ⊆ ⋃ b : D, {i | (V b.val i).Nonempty} := by
    intro i _
    obtain ⟨⟨a, b⟩, hab⟩ := hn i
    let W : Set B := (fun y => (a, y)) ⁻¹' U i
    have hW : IsOpen W := (ho i).preimage (continuous_const.prodMk continuous_id)
    obtain ⟨y, hyD, hyW⟩ := hDense.exists_mem_open hW ⟨b, hab⟩
    exact mem_iUnion.mpr ⟨⟨y, hyD⟩, ⟨a, hyW⟩⟩
  letI : Countable D := hD
  exact countable_univ_iff.mp ((countable_iUnion fun b : D => hV b.val).mono hcover)

lemma ccc_dense_subtype {A : Type} [TopologicalSpace A] {s : Set A}
    (hs : Dense s) (h : Ccc A) : Ccc s := by
  classical
  intro I U ho hn hd
  have hv (i : I) : ∃ V : Set A, IsOpen V ∧ Subtype.val ⁻¹' V = U i :=
    isOpen_induced_iff.mp (ho i)
  choose V hVo hVe using hv
  apply h I V hVo
  · intro i
    obtain ⟨x, hx⟩ := hn i
    rw [← hVe i] at hx
    exact ⟨x.val, hx⟩
  · intro i j hij
    by_contra hh
    obtain ⟨x, hxs, hx⟩ := hs.exists_mem_open ((hVo i).inter (hVo j)) (not_disjoint_iff_nonempty_inter.mp hh)
    have hi : (⟨x, hxs⟩ : s) ∈ U i := by rw [← hVe i]; exact hx.1
    have hj : (⟨x, hxs⟩ : s) ∈ U j := by rw [← hVe j]; exact hx.2
    exact disjoint_left.mp (hd hij) hi hj

lemma ccc_of_surj {A B : Type} [TopologicalSpace A] [TopologicalSpace B]
    {g : A → B} (hc : Continuous g) (hs : Function.Surjective g) (h : Ccc A) : Ccc B := by
  intro I U ho hn hd
  apply h I (fun i => g ⁻¹' U i) (fun i => (ho i).preimage hc)
  · intro i
    obtain ⟨b, hb⟩ := hn i
    obtain ⟨a, rfl⟩ := hs b
    exact ⟨a, hb⟩
  · intro i j hij
    exact (hd hij).preimage _

def coded {L : Type} (f : L ↪ ℝ) : Set (L × (ℕ → ℝ)) :=
  {p | ∃ N : ℕ, ∀ n ≥ N, p.2 n = f p.1}

lemma coded_dense {L : Type} [TopologicalSpace L] (f : L ↪ ℝ) : Dense (coded f) := by
  classical
  rw [dense_iff_inter_open]
  intro U ho hn
  obtain ⟨⟨a, b⟩, hab⟩ := hn
  let W : Set (ℕ → ℝ) := (fun y => (a, y)) ⁻¹' U
  have hW : IsOpen W := ho.preimage (continuous_const.prodMk continuous_id)
  obtain ⟨F, V, hV, hsub⟩ := isOpen_pi_iff.mp hW b (show b ∈ W from hab)
  let y (n : ℕ) := if n ∈ F then b n else f a
  have hy : y ∈ W := hsub (fun n hn => by
    change y n ∈ V n
    have hn' : n ∈ F := hn
    rw [show y n = b n from if_pos hn']
    exact (hV n hn).2)
  refine ⟨(a, y), hy, ⟨F.sup id + 1, ?_⟩⟩
  intro n hn
  have hnF : n ∉ F := by
    intro hm
    have hle : n ≤ F.sup id := Finset.le_sup (f := id) hm
    omega
  exact if_neg hnF

lemma coded_diag {L : Type} [TopologicalSpace L] (f : L ↪ ℝ) : IsGδ (diagonal (coded f)) := by
  let g (p : coded f) : ℕ → ℝ := p.val.2
  have hg : Continuous g := continuous_snd.comp continuous_subtype_val
  have hi : Function.Injective g := by
    intro p q he
    obtain ⟨n, hn⟩ := p.property
    obtain ⟨m, hm⟩ := q.property
    apply Subtype.ext
    refine Prod.ext (f.injective ?_) he
    calc
      f p.val.1 = g p (max n m) := (hn _ (le_max_left _ _)).symm
      _ = g q (max n m) := congrFun he _
      _ = f q.val.1 := hm _ (le_max_right _ _)
  let k (p : coded f × coded f) := (g p.1, g p.2)
  have hk : Continuous k := (hg.comp continuous_fst).prodMk (hg.comp continuous_snd)
  have heq : k ⁻¹' diagonal (ℕ → ℝ) = diagonal (coded f) := by
    ext p
    change g p.1 = g p.2 ↔ p.1 = p.2
    exact hi.eq_iff
  rw [← heq]
  exact IsGδ.preimage hk isClosed_diagonal.isGδ

end OMA.S_mo_288787

open OMA.S_mo_288787

theorem OMA.solution : type_of% @OMA.S_mo_288787.main := by
  intro L _ _ _ _ _ _ _ hccc hsep f
  refine ⟨coded f, inferInstance, inferInstance, inferInstance,
    ccc_dense_subtype (coded_dense f) (ccc_with_separable hccc), coded_diag f, ?_⟩
  intro hc
  let g (x : coded f) : L := x.val.1
  have hg : Continuous g := continuous_fst.comp continuous_subtype_val
  have hs : Function.Surjective g := fun x => ⟨⟨(x, fun _ => f x), ⟨0, fun _ _ => rfl⟩⟩, rfl⟩
  have hL : Ccc (L × L) := ccc_of_surj ((hg.comp continuous_fst).prodMk (hg.comp continuous_snd)) (hs.prodMap hs) hc
  exact square_failure hsep hL
