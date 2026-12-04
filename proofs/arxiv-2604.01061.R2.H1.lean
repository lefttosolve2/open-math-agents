import OMAReductions.R_arxiv_2604_01061_R2

-- Step arxiv-2604.01061.R2.H1: hypothesis H1 of reduction arxiv-2604.01061.R2
-- Credit: @para1lel
-- H1 := ∀ (d n : ℕ), 1 ≤ d → n = d+1 →     ∀ (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ), GeneralPosition normal offset →       ∀ S : Finset (Fin n → Bool), S ⊆ chambers normal offset →         2*S.card ≤ (chambers normal offset).card → Missing (chambers normal offset) S →         ∀ k : ℝ, (d : ℝ)-1 ≤ k → (S.card : ℝ) = binomialSum k (d+1) →           binomialSum k d ≤ (boundaryCard (chambers normal offset) S : ℝ)

open OMA.S_arxiv_2604_01061

private theorem chambers_complement_subsingleton {d n : ℕ} (hn : n = d + 1)
    (normal : Fin n → Fin d → ℝ) (offset : Fin n → ℝ)
    (hg : GeneralPosition normal offset) :
    ∀ u v : Fin n → Bool, u ∉ chambers normal offset → v ∉ chambers normal offset → u = v := by
  classical
  intro u v hu hv
  funext i
  let I : Finset (Fin n) := Finset.univ.erase i
  have hI : I.card ≤ d := by
    simp [I, Finset.card_erase_of_mem, hn]
  let M : Matrix ↥I (Fin d) ℝ := fun j k => normal j k
  have hM : LinearIndependent ℝ M.row := hg.1 I hI
  have hs : Function.Surjective M.mulVecLin := by
    apply LinearMap.range_eq_top.mp
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using hM.rank_matrix
  obtain ⟨x, hx⟩ := hs fun j => offset j
  have hzero (j : Fin n) (hj : j ≠ i) : affineForm normal offset j x = 0 := by
    have h := congrFun hx ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
    exact sub_eq_zero.mpr h
  have hnonzero : affineForm normal offset i x ≠ 0 := by
    intro hi
    apply hg.2 Finset.univ (by simpa using hn)
    refine ⟨x, fun j _ => ?_⟩
    rcases eq_or_ne j i with rfl | hj
    · exact hi
    · exact hzero j hj
  let b : Bool := decide (0 < affineForm normal offset i x)
  have realize (s : Fin n → Bool) (hsi : s i = b) : s ∈ chambers normal offset := by
    obtain ⟨y, hy⟩ := hs (fun j => if s j then 1 else -1)
    have hline (j : Fin n) (t : ℝ) :
        affineForm normal offset j (fun k => x k + t * y k) =
          affineForm normal offset j x + t * ∑ k, normal j k * y k := by
      unfold affineForm
      calc
        _ = (∑ k, (normal j k * x k + t * (normal j k * y k))) - offset j := by
          congr 1
          exact Finset.sum_congr rfl (fun k _ => by ring)
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum]; ring
    let f (t : ℝ) := affineForm normal offset i x + t * ∑ k, normal i k * y k
    have hf : Continuous f := continuous_const.add (continuous_id.mul continuous_const)
    let good : Set ℝ := if s i then {t | 0 < f t} else {t | f t < 0}
    have hopen : IsOpen good := by
      dsimp only [good]
      split
      · exact isOpen_lt continuous_const hf
      · exact isOpen_lt hf continuous_const
    have hmem : (0 : ℝ) ∈ good := by
      by_cases hp : 0 < affineForm normal offset i x
      · have hb : s i = true := by simp [hsi, b, hp]
        simpa [good, hb, f] using hp
      · have hb : s i = false := by simp [hsi, b, hp]
        have hm : affineForm normal offset i x < 0 := lt_of_le_of_ne (le_of_not_gt hp) hnonzero
        simpa [good, hb, f] using hm
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen 0 hmem
    let t : ℝ := ε / 2
    have ht : 0 < t := by dsimp [t]; positivity
    have htgood : t ∈ good := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos ht]
      dsimp [t]
      linarith)
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ⟨fun k => x k + t * y k, ?_⟩⟩
    intro j
    rw [hline]
    rcases eq_or_ne j i with hji | hj
    · subst j
      change if s i then 0 < f t else f t < 0
      cases h : s i <;> simpa [good, h] using htgood
    · have hyj := congrFun hy ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩⟩
      change (∑ k, normal j k * y k) = (if s j then 1 else -1) at hyj
      rw [hzero j hj, hyj]
      cases s j <;> simp [ht]
  have missing (s : Fin n → Bool) (hs : s ∉ chambers normal offset) : s i = !b := by
    have hne : s i ≠ b := fun h => hs (realize s h)
    cases hsi : s i <;> cases hb : b <;> simp [hsi, hb] at hne ⊢
  rw [missing u hu, missing v hv]

private abbrev PuncturedVertex (n : ℕ) := Fin n → Bool

open Classical in
private noncomputable def puncturedEdges {n : ℕ} (U S : Finset (PuncturedVertex n)) :
    Finset (PuncturedVertex n × PuncturedVertex n) :=
  (S ×ˢ (U \ S)).filter fun p => ∃! i, p.1 i ≠ p.2 i

private theorem mem_puncturedEdges {n : ℕ} {U S : Finset (PuncturedVertex n)}
    {p : PuncturedVertex n × PuncturedVertex n} :
    p ∈ puncturedEdges U S ↔ p.1 ∈ S ∧ p.2 ∈ U ∧ p.2 ∉ S ∧ ∃! i, p.1 i ≠ p.2 i := by
  simp only [puncturedEdges, Finset.mem_filter, Finset.mem_product, Finset.mem_sdiff, and_assoc]

private theorem punctured_boundary_symm {n : ℕ} {U S : Finset (PuncturedVertex n)}
    (hs : S ⊆ U) : boundaryCard U (U \ S) = boundaryCard U S := by
  classical
  change (puncturedEdges U (U \ S)).card = (puncturedEdges U S).card
  apply Finset.card_bijective (Equiv.prodComm _ _) (Equiv.prodComm _ _).bijective
  rintro ⟨p,q⟩
  simp only [mem_puncturedEdges, Finset.mem_sdiff, Equiv.prodComm_apply, Prod.swap_prod_mk]
  constructor
  · rintro ⟨⟨hp,hp'⟩,hq,hq',he⟩
    exact ⟨by by_contra h; exact hq' ⟨hq,h⟩,hp,hp',by simpa only [ne_comm] using he⟩
  · rintro ⟨hq,hp,hp',he⟩
    exact ⟨⟨hp,hp'⟩,hs hq,fun h => h.2 hq,by simpa only [ne_comm] using he⟩

private theorem punctured_min_boundary {n : ℕ} {U S : Finset (PuncturedVertex n)}
    (hs : S ⊆ U)
    (expand : ∀ T ⊆ U, 2 * T.card ≤ U.card → T.card ≤ boundaryCard U T) :
    min S.card (U.card - S.card) ≤ boundaryCard U S := by
  classical
  by_cases h : 2 * S.card ≤ U.card
  · exact (min_le_left _ _).trans (expand S hs h)
  · have hc := Finset.card_sdiff_of_subset hs
    have h' : 2 * (U \ S).card ≤ U.card := by omega
    exact (min_le_right _ _).trans ((hc ▸ expand (U \ S) Finset.sdiff_subset h').trans_eq
      (punctured_boundary_symm hs))

private def puncturedCons {n : ℕ} (b : Bool) : PuncturedVertex n ↪ PuncturedVertex (n+1) :=
  ⟨fun p => Fin.cons (α := fun _ => Bool) b p, by
    intro p q h
    simpa only [Fin.tail_cons] using congrArg (fun r : PuncturedVertex (n+1) => Fin.tail r) h⟩

open Classical in
private noncomputable def puncturedSlice {n : ℕ} (b : Bool) (S : Finset (PuncturedVertex (n+1))) :
    Finset (PuncturedVertex n) := Finset.univ.filter fun p => Fin.cons b p ∈ S

private theorem mem_puncturedSlice {n : ℕ} {b : Bool} {S : Finset (PuncturedVertex (n+1))}
    {p : PuncturedVertex n} : p ∈ puncturedSlice b S ↔ Fin.cons b p ∈ S := by
  simp [puncturedSlice]

open Classical in
private noncomputable def puncturedFilter {α : Type*} (key : α → Bool) (b : Bool) (S : Finset α) :=
  S.filter fun p => key p = b

private theorem mem_puncturedFilter {α : Type*} {key : α → Bool} {b : Bool} {S : Finset α} {p : α} :
    p ∈ puncturedFilter key b S ↔ p ∈ S ∧ key p = b := Finset.mem_filter

private theorem punctured_filter_card {α : Type*} (key : α → Bool) (b : Bool) (S : Finset α) :
    (puncturedFilter key b S).card + (puncturedFilter key (!b) S).card = S.card := by
  classical
  cases b
  · simpa [puncturedFilter] using
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => key p = false))
  · simpa [puncturedFilter] using
      (Finset.card_filter_add_card_filter_not (s := S) (p := fun p => key p = true))

private theorem punctured_slice_card {n : ℕ} (b : Bool) (S : Finset (PuncturedVertex (n+1))) :
    (puncturedSlice b S).card = (puncturedFilter (fun p => p 0) b S).card := by
  classical
  rw [← Finset.card_map (puncturedCons b)]
  congr 1
  ext p
  simp only [Finset.mem_map, mem_puncturedSlice, mem_puncturedFilter]
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨hq,rfl⟩
  · rintro ⟨hp,hb⟩
    refine ⟨Fin.tail p, ?_, ?_⟩
    · rwa [← hb, Fin.cons_self_tail]
    · change Fin.cons b (Fin.tail p) = p
      rw [← hb, Fin.cons_self_tail]

private theorem punctured_cons_adj {n : ℕ} (b : Bool) {p q : PuncturedVertex n}
    (h : ∃! i, p i ≠ q i) : ∃! j, puncturedCons b p j ≠ puncturedCons b q j := by
  obtain ⟨i,hi,hu⟩ := h
  refine ⟨i.succ, hi, ?_⟩
  intro j
  exact Fin.cases (fun hn => (hn rfl).elim) (fun k hk => congrArg Fin.succ (hu k hk)) j

private theorem punctured_cross_adj {n : ℕ} {b c : Bool} (h : b ≠ c) (p : PuncturedVertex n) :
    ∃! j, puncturedCons b p j ≠ puncturedCons c p j := by
  refine ⟨0, h, ?_⟩
  intro j
  exact Fin.cases (fun _ => rfl) (fun _ hn => (hn rfl).elim) j

private noncomputable def puncturedEdgeSlice {n : ℕ} (b c : Bool)
    (T : Finset (PuncturedVertex (n+1) × PuncturedVertex (n+1))) :=
  puncturedFilter (fun p => p.2 0) c (puncturedFilter (fun p => p.1 0) b T)

private theorem punctured_edge_slice_card {n : ℕ} (b : Bool)
    (T : Finset (PuncturedVertex (n+1) × PuncturedVertex (n+1))) :
    (puncturedEdgeSlice b b T).card + (puncturedEdgeSlice (!b) (!b) T).card +
      ((puncturedEdgeSlice b (!b) T).card + (puncturedEdgeSlice (!b) b T).card) = T.card := by
  have h := punctured_filter_card (fun (p : PuncturedVertex (n+1) × PuncturedVertex (n+1)) => p.1 0) b T
  have hb := punctured_filter_card (fun p => p.2 0) b (puncturedFilter (fun p => p.1 0) b T)
  have hc := punctured_filter_card (fun p => p.2 0) (!b) (puncturedFilter (fun p => p.1 0) (!b) T)
  simp only [Bool.not_not] at hc
  unfold puncturedEdgeSlice
  omega

private theorem punctured_internal_edges {n : ℕ} (b : Bool)
    (U S : Finset (PuncturedVertex (n+1))) :
    boundaryCard (puncturedSlice b U) (puncturedSlice b S) ≤
      (puncturedEdgeSlice b b (puncturedEdges U S)).card := by
  classical
  change (puncturedEdges (puncturedSlice b U) (puncturedSlice b S)).card ≤ _
  apply Finset.card_le_card_of_injOn (fun p => (puncturedCons b p.1, puncturedCons b p.2))
  · intro p hp
    obtain ⟨h₁,h₂,h₃,h₄⟩ := mem_puncturedEdges.mp hp
    exact mem_puncturedFilter.mpr ⟨mem_puncturedFilter.mpr ⟨mem_puncturedEdges.mpr
      ⟨mem_puncturedSlice.mp h₁,mem_puncturedSlice.mp h₂,
        fun h => h₃ (mem_puncturedSlice.mpr h),punctured_cons_adj b h₄⟩,
      rfl⟩,rfl⟩
  · intro p _ q _ h
    exact Prod.ext ((puncturedCons b).injective (congrArg Prod.fst h))
      ((puncturedCons b).injective (congrArg Prod.snd h))

private theorem punctured_cross_edges {n : ℕ} {b c : Bool} (h : b ≠ c)
    (U S : Finset (PuncturedVertex (n+1))) :
    ((puncturedSlice b S ∩ puncturedSlice c U) \ puncturedSlice c S).card ≤
      (puncturedEdgeSlice b c (puncturedEdges U S)).card := by
  classical
  apply Finset.card_le_card_of_injOn (fun p => (puncturedCons b p, puncturedCons c p))
  · intro p hp
    obtain ⟨⟨h₁,h₂⟩,h₃⟩ := Finset.mem_sdiff.mp hp |>.imp_left Finset.mem_inter.mp
    exact mem_puncturedFilter.mpr ⟨mem_puncturedFilter.mpr ⟨mem_puncturedEdges.mpr
      ⟨mem_puncturedSlice.mp h₁,mem_puncturedSlice.mp h₂,
        fun hm => h₃ (mem_puncturedSlice.mpr hm),punctured_cross_adj h p⟩,
      rfl⟩,rfl⟩
  · intro p _ q _ he
    exact (puncturedCons b).injective (congrArg Prod.fst he)

private theorem punctured_count_bound (B x y cross : ℕ) (hhalf : x+y < B)
    (hp : x ≤ y+cross) (hq : y ≤ x+cross+1) :
    x+y ≤ min x (B-1-x) + min y (B-y) + cross := by omega

private theorem punctured_expansion {n : ℕ} (v : Fin n → Bool) (S : Finset (Fin n → Bool))
    (hs : S ⊆ Finset.univ.erase v) (hh : 2*S.card ≤ (Finset.univ.erase v).card) :
    S.card ≤ boundaryCard (Finset.univ.erase v) S := by
  classical
  induction n with
  | zero =>
    have hU : ((Finset.univ : Finset (PuncturedVertex 0)).erase v).card = 0 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _)]
      simp [PuncturedVertex]
    omega
  | succ n ih =>
    let b := v 0
    let w := Fin.tail v
    let U := Finset.univ.erase v
    let X := puncturedSlice b S
    let Y := puncturedSlice (!b) S
    let T := puncturedEdges U S
    let B := (Finset.univ : Finset (PuncturedVertex n)).card
    -- Only the slice sharing the deleted vertex's first bit loses a vertex.
    have h₁ : puncturedSlice b U = Finset.univ.erase w := by
      ext p
      simp only [U, mem_puncturedSlice, Finset.mem_erase, Finset.mem_univ, and_true]
      rw [← Fin.cons_self_tail v]
      exact not_congr (puncturedCons b).injective.eq_iff
    have h₂ : puncturedSlice (!b) U = Finset.univ := by
      ext p
      simp only [U, mem_puncturedSlice, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
      intro he
      have he' := congrFun he 0
      simp [b] at he'
    have hX : X ⊆ Finset.univ.erase w := by
      rw [← h₁]
      exact fun _ hp => mem_puncturedSlice.mpr (hs (mem_puncturedSlice.mp hp))
    have hXcard : (Finset.univ.erase w).card = B - 1 := Finset.card_erase_of_mem (Finset.mem_univ w)
    have hScard : X.card + Y.card = S.card := by
      dsimp only [X,Y]
      rw [punctured_slice_card, punctured_slice_card, punctured_filter_card]
    have hUcard : U.card = (B - 1) + B := by
      rw [← punctured_filter_card (fun p => p 0) b U, ← punctured_slice_card, ← punctured_slice_card,
        h₁,h₂,hXcard]
    have hB : 0 < B := by simp [B, PuncturedVertex]
    have hhalf : X.card + Y.card < B := by
      change 2 * S.card ≤ U.card at hh
      omega
    have hXcut := punctured_internal_edges b U S
    rw [h₁] at hXcut
    have hxx := (punctured_min_boundary hX (fun W hW hW' => ih w W hW hW')).trans hXcut
    rw [hXcard] at hxx
    have hYcut := punctured_internal_edges (!b) U S
    rw [h₂] at hYcut
    have hyy := (punctured_min_boundary (Finset.subset_univ Y)
      (fun W _ hW => OMA.R_arxiv_2604_01061_R2.cube_expansion W hW)).trans hYcut
    let P := puncturedEdgeSlice b (!b) T
    let Q := puncturedEdgeSlice (!b) b T
    have hP := punctured_cross_edges (by cases b <;> decide : b ≠ (!b)) U S
    rw [h₂, Finset.inter_univ] at hP
    have hQ := punctured_cross_edges (by cases b <;> decide : (!b) ≠ b) U S
    rw [h₁] at hQ
    change (X \ Y).card ≤ P.card at hP
    change ((Y ∩ Finset.univ.erase w) \ X).card ≤ Q.card at hQ
    rw [Finset.card_sdiff] at hP hQ
    -- In either direction, the matching loses the tails selected in the target slice.
    -- The full-to-punctured direction can also lose the single deleted tail.
    have hxy : X.card ≤ Y.card + P.card := by
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Y) (s₂ := X))
      omega
    have hyx : Y.card ≤ X.card + Q.card + 1 := by
      have he : Y ∩ Finset.univ.erase w = Y.erase w := by ext p; simp [and_comm]
      rw [he] at hQ
      have hle := Finset.card_le_card (Finset.inter_subset_left (s₁ := X) (s₂ := Y.erase w))
      have he' := Finset.pred_card_le_card_erase (s := Y) (a := w)
      omega
    have hslices := punctured_edge_slice_card b T
    change min X.card (B - 1 - X.card) ≤ (puncturedEdgeSlice b b T).card at hxx
    change min Y.card (B - Y.card) ≤ (puncturedEdgeSlice (!b) (!b) T).card at hyy
    change (puncturedEdgeSlice b b T).card + (puncturedEdgeSlice (!b) (!b) T).card +
      (P.card + Q.card) = T.card at hslices
    change S.card ≤ T.card
    have hcount := punctured_count_bound B X.card Y.card (P.card + Q.card) hhalf (by omega) (by omega)
    omega

theorem OMA.solution : OMA.R_arxiv_2604_01061_R2.H1 := by
  classical
  intro d n _ hn normal offset hg S hs hhalf hmissing k hk hsize
  obtain ⟨_, _, v, hv, _⟩ := hmissing
  have hU : chambers normal offset = Finset.univ.erase v := by
    ext w
    simp only [Finset.mem_erase, Finset.mem_univ, and_true]
    exact ⟨fun hw e => hv (e ▸ hw), fun hne => by
      by_contra hw
      exact hne (chambers_complement_subsingleton hn normal offset hg w v hw hv)⟩
  rw [hU] at hs hhalf ⊢
  have hlower : binomialSum k d ≤ binomialSum k (d+1) := by
    rw [binomialSum, binomialSum, Finset.sum_range_succ]
    apply le_add_of_nonneg_right
    apply div_nonneg _ (by positivity)
    apply Finset.prod_nonneg
    intro i hi
    have hi' : (i : ℝ)+1 ≤ d := by exact_mod_cast Finset.mem_range.mp hi
    linarith
  exact hlower.trans (hsize ▸ (by exact_mod_cast punctured_expansion v S hs hhalf : (S.card : ℝ) ≤ _))

