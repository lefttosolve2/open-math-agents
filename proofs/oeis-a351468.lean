import OMAStatements.S_oeis_a351468
namespace A351468Proof
open OMA.S_oeis_a351468
alias _L0 := List.append_assoc
alias _L1 := Finset.mem_sdiff
alias _L2 := List.count_append
alias _L3 := List.mem_cons
alias _L4 := Finset.mem_erase
alias _L5 := List.length_append
alias _L6 := List.singleton_sublist
alias _L7 := List.nil_sublist
alias _L8 := List.mem_append
alias _L9 := List.count_eq_zero
alias _L10 := Finset.card_erase_of_mem
alias _L11 := List.mem_singleton
alias _L12 := List.mem_cons_self
alias _L13 := List.count_pos_iff
alias _L14 := List.not_mem_nil
alias _L15 := List.length_singleton
alias _L16 := List.nodup_cons
alias _L17 := Finset.mem_singleton
alias _L18 := List.filter_append
alias _L19 := Nat.mod_eq_of_lt
alias _L20 := Finset.mem_filter
alias _L21 := Finset.mem_of_mem_erase
alias _L22 := List.nodup_singleton
alias _L23 := List.nil_append
alias _L24 := List.mem_toFinset
alias _L25 := List.append_nil
alias _L26 := Finset.mem_insert
alias _L27 := List.reverse_append
alias _L28 := List.singleton_append
alias _L29 := List.nodup_append
alias _L30 := Finset.card_pair
alias _L31 := List.cons_append
alias _L32 := List.getElem_map
alias _L33 := Finset.card_sdiff_of_subset
alias _L34 := List.length_cons
alias _L35 := Finset.sum_le_sum
alias _L36 := Finset.card_le_card
alias _L37 := List.mem_filter
alias _L38 := Finset.mem_range
alias _L39 := Nat.le_antisymm
alias _L40 := List.sublist_append_iff
alias _L41 := List.length_map
alias _L42 := List.mem_reverse
alias _L43 := List.getElem_append_left
alias _L44 := Finset.add_sum_erase
alias _L45 := Nat.add_mod
alias _L46 := Nat.zero_add
alias _L47 := List.map_append
alias _L48 := Nat.mod_self
alias _L49 := List.flatMap_append
alias _L50 := List.mem_map
alias _L51 := List.count_singleton
alias _L52 := Finset.sdiff_subset
alias _L53 := Nat.mod_mod
alias _L54 := List.getElem_range'
alias _L55 := Finset.sum_pair
alias _L56 := Finset.card_pos
alias _L57 := List.reverse_sublist
alias _L58 := List.map_cons
alias _L59 := List.range'_succ
alias _L60 := Finset.sdiff_singleton_eq_erase
alias _L61 := List.flatten_cons
alias _L62 := List.reverse_cons
alias _L63 := List.filter_eq_self
alias _L64 := List.count_cons
alias _L65 := List.mem_append_left
alias _L66 := List.getElem_cons_succ
alias _L67 := List.mem_cons_of_mem
alias _L68 := List.dropLast_append_getLast
alias _L69 := List.map_nil
alias _L70 := List.length_pos_iff_ne_nil
alias _L71 := List.length_reverse
alias _L72 := Finset.card_insert_of_notMem
alias _L73 := List.getElem_append_right
alias _L74 := List.length_range'
alias _L75 := List.sublist_append_left
alias _L76 := List.mem_append_right
alias _L77 := List.reverse_nil
alias _L78 := List.length_nil
alias _L79 := List.range'_one
alias _L80 := Nat.mod_lt
alias _L81 := List.ext_getElem
alias _L82 := List.flatMap_cons
alias _L83 := List.append_inj
alias _L84 := List.getElem_cons_zero
alias _L85 := List.flatMap_nil
alias _L86 := List.count_filter
alias _L87 := Finset.eq_of_subset_of_card_le
alias _L88 := List.take_append_of_le_length
alias _L89 := Finset.sum_congr
alias _L90 := Finset.filter_subset
alias _L91 := List.filter_cons
alias _L92 := List.toFinset_card_of_nodup
alias _L93 := List.sublist_append_right
alias _L94 := List.range_succ
alias _L95 := Finset.sum_insert
alias _L96 := List.length_filter_le
alias _L97 := Finset.erase_subset
alias _L98 := List.length_take
alias _L99 := List.take_append_drop
alias _L100 := Nat.lt_irrefl
alias _L101 := List.mem_range'
alias _L102 := Finset.sum_const
alias _L103 := Bool.false_eq_true
alias _L104 := List.toFinset_cons
alias _L105 := Finset.sum_Ico_succ_top
alias _L106 := Nat.add_assoc
alias _L107 := List.filter_sublist
alias _L108 := Finset.one_lt_card
alias _L109 := Finset.disjoint_left
alias _L110 := List.map_map
alias _L111 := List.flatten_append
alias _L112 := List.flatten_nil
alias _L113 := List.getElem_mem
alias _L114 := List.getElem_range
alias _L115 := List.count_cons_self
alias _L116 := Finset.sum_union
alias _L117 := Finset.mem_Icc
alias _L118 := List.take_sublist
alias _L119 := List.nodup_reverse
alias _L120 := List.filter_cons_of_pos
alias _L121 := List.filter_cons_of_neg
alias _L122 := List.eq_nil_of_length_eq_zero
alias _L123 := List.take_succ_eq_append_getElem
alias _L124 := List.length_dropLast
alias _L125 := Finset.range_add_one
alias _L126 := List.sublist_append_of_sublist_right
alias _L127 := List.length_eq_two
alias _L128 := Finset.exists_max_image
alias _L129 := Finset.mem_union
alias _L130 := Finset.union_subset
alias _L131 := Finset.card_union_of_disjoint
alias _L132 := List.filter_nil
alias _L133 := List.mem_range'_1
alias _L134 := Finset.mem_image
alias _L135 := List.map_congr_left
alias _L136 := List.sublist_cons_self
alias _L137 := List.getElem_reverse
alias _L138 := List.mem_nil_iff
alias _L139 := List.range'_eq_nil_iff
alias _L140 := List.length_flatMap
alias _L141 := List.sum_replicate
alias _L142 := List.sublist_singleton
alias _L143 := List.append_of_mem
alias _L144 := List.toFinset_card_le
alias _L145 := List.length_eq_one_iff
alias _L146 := List.dedup_sublist
alias _L147 := List.card_toFinset
alias _L148 := List.dedup_eq_self
alias _L149 := Finset.sum_add_distrib
alias _L150 := Finset.disjoint_right
alias _L151 := List.count_reverse
alias _L152 := List.nodup_iff_count_le_one
alias _L153 := List.mem_of_mem_take
alias _L154 := List.drop_eq_nil_of_le
alias _L155 := List.drop_append_of_le_length
alias _L156 := Nat.add_lt_add_right
alias _L157 := Finset.card_eq_zero
alias _L158 := Finset.erase_insert
alias _L159 := Finset.range_eq_Ico
alias _L160 := Finset.sum_Ico_consecutive
alias _L161 := List.range_eq_range'
alias _L162 := List.reverse_reverse
alias _L163 := List.dropLast_sublist
alias _L164 := List.dropLast_append_of_ne_nil
alias _L165 := Finset.sum_singleton
alias _L166 := List.append_cancel_right
alias _L167 := Finset.union_sdiff_of_subset
alias _L168 := Finset.sum_le_sum_of_subset
alias _L169 := List.sublist_append_of_sublist_left
def Complete (A : Finset ℕ) (s : List ℕ) : Prop :=
 ∀ σ : List ℕ, σ.Nodup → (∀ x, x ∈ σ ↔ x ∈ A) → σ.Sublist s
def KComplete (A : Finset ℕ) (k : ℕ) (s : List ℕ) : Prop :=
 ∀ σ : List ℕ, σ.Nodup → σ.length = k → (∀ x ∈ σ, x ∈ A) → σ.Sublist s
def GoodA (A : Finset ℕ) (s : List ℕ) : Prop :=
 (∀ x ∈ s, x ∈ A) ∧ Complete A s
theorem _d0 {n x : ℕ} :
 x ∈ Finset.Icc 1 n ↔ x ∈ List.range' 1 n := by
 simp only [_L117, _L133]
 omega
theorem goodA_iff_good {n : ℕ} {s : List ℕ} :
 GoodA (Finset.Icc 1 n) s ↔ Good n s := by
 constructor
 · rintro ⟨hs, hc⟩
   refine ⟨fun x hx => _L117.mp (hs x hx), fun σ h1 => ?_⟩
   apply hc σ (h1.nodup_iff.mpr List.nodup_range')
   intro x; rw [h1.mem_iff, _d0]
 · rintro ⟨hs, hc⟩
   refine ⟨fun x hx => _L117.mpr (hs x hx), fun σ h0 h2 => ?_⟩
   apply hc
   rw [List.perm_iff_count]
   intro x
   by_cases hx : x ∈ List.range' 1 n
   · have hx' : x ∈ σ := (h2 x).mpr (_d0.mpr hx)
     have c1 : σ.count x = 1 :=
      _L39 (_L152.mp h0 x) (_L13.mpr hx')
     have c2 : (List.range' 1 n).count x = 1 :=
      _L39 (_L152.mp List.nodup_range' x)
       (_L13.mpr hx)
     rw [c1, c2]
   · have hx1 : x ∉ σ := fun h => hx (_d0.mp ((h2 x).mp h))
     rw [_L9.mpr hx1, _L9.mpr hx]
theorem _d1 {A : Finset ℕ} {s t : List ℕ}
 (hs : Complete A s) (hst : s.Sublist t) : Complete A t :=
 fun σ hnd hmem => (hs σ hnd hmem).trans hst
theorem _d2 {A : Finset ℕ} {k : ℕ} {s t : List ℕ}
 (hs : KComplete A k s) (hst : s.Sublist t) : KComplete A k t :=
 fun σ hnd hlen hmem => (hs σ hnd hlen hmem).trans hst
theorem _d3 {A : Finset ℕ} {s : List ℕ} :
 Complete A s ↔ KComplete A A.card s := by
 constructor
 · intro hc σ hnd hlen h1
   apply hc σ hnd
   intro x
   constructor
   · exact h1 x
   · intro hx
     by_contra hnx
     have h2 : σ.toFinset ⊆ A.erase x := by
      intro y hy; rw [_L24] at hy
      exact _L4.mpr ⟨fun he => hnx (he ▸ hy), h1 y hy⟩
     have h0 := _L36 h2; rw [_L92 hnd, hlen, _L10 hx] at h0; have := _L56.mpr ⟨x, hx⟩; omega
 · intro hk σ hnd h1
   apply hk σ hnd _ (fun x hx => (h1 x).mp hx)
   have heq : σ.toFinset = A := by
    ext x
    rw [_L24, h1 x]
   rw [← heq, _L92 hnd]
theorem _d4 {A : Finset ℕ} {k' k : ℕ} {s : List ℕ}
 (hk' : k' ≤ k) (hkA : k ≤ A.card) (hs : KComplete A k s) : KComplete A k' s := by
 intro σ hnd hlen hmem; let B := A \ σ.toFinset
 have h4 : σ.toFinset ⊆ A := fun x hx => hmem x (_L24.mp hx)
 have h3 : B.card = A.card - k' := by
  dsimp [B]; rw [_L33 h4, _L92 hnd, hlen]
 let τ := B.toList.take (k - k'); have hτnd : τ.Nodup := (Finset.nodup_toList B).sublist (_L118 _ _)
 have hτlen : τ.length = k - k' := by
  dsimp [τ]; rw [_L98, Finset.length_toList, h3]; omega
 have hτB : ∀ x ∈ τ, x ∈ B := fun x hx =>
  Finset.mem_toList.mp (_L153 hx)
 have h2 : (σ ++ τ).Nodup := by
  rw [_L29]
  refine ⟨hnd, hτnd, fun a ha b hb he => ?_⟩
  have hb' := _L1.mp (hτB b hb); exact hb'.2 (_L24.mpr (he ▸ ha))
 have h0 : (σ ++ τ).length = k := by
  rw [_L5, hlen, hτlen]
  omega
 have h1 : ∀ x ∈ σ ++ τ, x ∈ A := by
  intro x hx
  rcases _L8.mp hx with hx | hx
  · exact hmem x hx
  · exact (_L1.mp (hτB x hx)).1
 exact (_L75 σ τ).trans (hs (σ ++ τ) h2 h0 h1)
theorem _d5 {A : Finset ℕ} {k : ℕ} {s : List ℕ}
 (h : KComplete A k s) : KComplete A k s.reverse := by
 intro σ hnd hlen hmem
 have hr : σ.reverse.Sublist s := h σ.reverse (_L119.mpr hnd)
  (by simpa using hlen) (fun x hx => hmem x (_L42.mp hx))
 simpa using _L57.mpr hr
theorem _d6 {A : Finset ℕ} {s : List ℕ}
 (h : Complete A s) : Complete A s.reverse := by
 rw [_d3] at h ⊢
 exact _d5 h
theorem _d7 {A : Finset ℕ} {s : List ℕ} :
 Complete A s.reverse ↔ Complete A s :=
 ⟨fun h => by simpa using _d6 h, _d6⟩
theorem _d8 {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) : GoodA A s.reverse :=
 ⟨fun x hx => h.1 x (_L42.mp hx), _d6 h.2⟩
theorem _d9 {A : Finset ℕ} {k : ℕ} {s : List ℕ} {f : ℕ → ℕ}
 (hs : KComplete A k s) :
 KComplete (A.image f) k (s.map f) := by
 intro σ hnd h0 h4
 have h5 : ∀ y ∈ σ, ∃ x ∈ A, f x = y := fun y hy => by
  simpa [_L134] using h4 y hy
 classical
 choose g hgA hgf using fun (y : {y // y ∈ σ}) => h5 y.1 y.2
 let σ' : List ℕ := σ.attach.map (fun y => g y)
 have hnd' : σ'.Nodup := by
  rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd)]
  rintro ⟨y₁, hy₁⟩ _ ⟨y₂, hy₂⟩ _ heq; have h1 := hgf ⟨y₁, hy₁⟩; have h2 := hgf ⟨y₂, hy₂⟩; rw [heq] at h1; exact Subtype.ext (h1.symm.trans h2)
 have hlen' : σ'.length = k := by simpa [σ'] using h0
 have hmem' : ∀ x ∈ σ', x ∈ A := by
  intro x hx
  rcases _L50.mp hx with ⟨y, _, rfl⟩
  exact hgA y
 have h6 := hs σ' hnd' hlen' hmem'
 have h3 : σ'.map f = σ := by
  dsimp [σ']; rw [_L110]
  conv_rhs => rw [← List.map_id σ, ← List.attach_map_val (l := σ) (f := id)]
  apply _L135
  intro y _; exact hgf y
 rw [← h3]
 exact h6.map f
theorem _d10 {A : Finset ℕ} {s : List ℕ} {f : ℕ → ℕ}
 (h0 : Set.InjOn f A) (hs : Complete A s) :
 Complete (A.image f) (s.map f) := by
 rw [_d3] at hs ⊢
 rw [Finset.card_image_of_injOn h0]
 exact _d9 hs
theorem _d11 {A : Finset ℕ} {s : List ℕ} {f : ℕ → ℕ}
 (h0 : Set.InjOn f A) (hs : GoodA A s) :
 GoodA (A.image f) (s.map f) :=
 ⟨fun y hy => by
  rcases _L50.mp hy with ⟨x, hx, rfl⟩
  exact Finset.mem_image_of_mem f (hs.1 x hx),
  _d10 h0 hs.2⟩
theorem _d12 {σ s : List ℕ} {P : ℕ → Bool}
 (h0 : σ.Sublist s) (hP : ∀ x ∈ σ, P x = true) :
 σ.Sublist (s.filter P) := by
 induction h0 with
 | slnil => simp
 | cons a h ih =>
  by_cases ha : P a = true
  · rw [_L120 ha]
    exact List.Sublist.cons a (ih hP)
  · have ha' : P a = false := Bool.eq_false_iff.mpr ha
    rw [_L121 (by simp [ha'])]
    exact ih hP
 | cons_cons a h ih =>
  have ha : P a = true := hP a _L12; rw [_L120 ha]
  exact List.Sublist.cons_cons a (ih fun x hx => hP x (_L67 a hx))
theorem _d13 {A : Finset ℕ} {k l : ℕ} {s₁ s₂ : List ℕ}
 (h1 : KComplete A k s₁) (h2 : KComplete A l s₂) :
 KComplete A (k + l) (s₁ ++ s₂) := by
 intro σ hnd hlen hmem
 have h3 : (σ.take k).length = k := by rw [_L98]; omega
 have h4 : (σ.drop k).length = l := by rw [List.length_drop]; omega
 have h0 : σ = σ.take k ++ σ.drop k := (_L99 k σ).symm; have h5 : (σ.take k).Nodup := hnd.sublist (_L118 _ _); have h6 : (σ.drop k).Nodup := hnd.sublist (List.drop_sublist _ _)
 have hs1 := h1 (σ.take k) h5 h3 fun x hx => hmem x (_L153 hx)
 have hs2 := h2 (σ.drop k) h6 h4 fun x hx => hmem x (List.mem_of_mem_drop hx)
 rw [h0]
 exact hs1.append hs2
theorem _d14 {A : Finset ℕ} {k l : ℕ} {s₁ s₂ : List ℕ}
 (hk : k ≤ A.card) (hl : l ≤ A.card) (hkl : A.card ≤ k + l)
 (h1 : KComplete A k s₁) (h2 : KComplete A l s₂) :
 Complete A (s₁ ++ s₂) := by
 have h2' : KComplete A (A.card - k) s₂ := _d4 (by omega) hl h2
 have h0 := _d13 h1 h2'
 rw [show k + (A.card - k) = A.card by omega] at h0
 exact _d3.mpr h0
theorem _d15 {p σ pre suf : List ℕ}
 (h4 : (p ++ σ).Sublist (pre ++ suf)) (h3 : ¬ p.Sublist pre) :
 σ.Sublist suf := by
 rw [_L40] at h4
 rcases h4 with ⟨u, v, huv, hup, hvs⟩
 have hle : u.length < p.length := by
  by_contra! hge
  have h1 : (p ++ σ).take u.length = u := by
   have := congrArg (List.take u.length) huv; simpa [_L88 (le_refl u.length)] using this
  have hpu : p.Sublist u := by
   have hpt : (p ++ σ).take p.length = p := by simp
   rw [← hpt, ← h1]
   exact List.take_sublist_take_left hge
  exact h3 (hpu.trans hup)
 have h2 : u.length ≤ p.length := hle.le; have h0 := congrArg (List.drop p.length) huv; simp only [List.drop_left] at h0; rw [List.drop_append, _L154 h2, _L23] at h0; have hdv : (v.drop (p.length - u.length)).Sublist v := List.drop_sublist _ _; rw [← h0] at hdv; exact hdv.trans hvs
theorem _d16 {q σ pre suf : List ℕ}
 (h4 : (σ ++ q).Sublist (pre ++ suf)) (h0 : ¬ q.Sublist suf) :
 σ.Sublist pre := by
 have h1 : (q.reverse ++ σ.reverse).Sublist (suf.reverse ++ pre.reverse) := by
  have := _L57.mpr h4; simpa [_L27] using this
 have h2 : ¬ q.reverse.Sublist suf.reverse :=
  fun h => h0 (by simpa using _L57.mpr h)
 have h3 := _d15 h1 h2; simpa using _L57.mpr h3
theorem _d17 {A : Finset ℕ} {pre mid suf p q : List ℕ}
 (hs : GoodA A (pre ++ mid ++ suf))
 (h8 : p.Nodup) (h9 : q.Nodup)
 (hpA : ∀ x ∈ p, x ∈ A) (hqA : ∀ x ∈ q, x ∈ A)
 (h4 : ∀ x, x ∈ p → x ∉ q)
 (hnp : ¬ p.Sublist pre) (hnq : ¬ q.Sublist suf) :
 GoodA (A \ (p.toFinset ∪ q.toFinset))
  (mid.filter (fun x => decide (x ∉ p.toFinset ∪ q.toFinset))) := by
 let S := p.toFinset ∪ q.toFinset
 refine ⟨fun x hx => ?_, fun σ hnd h7 => ?_⟩
 · simp only [_L37, decide_eq_true_eq] at hx
   have h6 : x ∈ A := hs.1 x (by simp [hx.1])
   exact _L1.mpr ⟨h6, hx.2⟩
 · have hS : ∀ x ∈ σ, x ∈ A ∧ x ∉ S := fun x hx =>
    _L1.mp ((h7 x).mp hx)
   have h3 : (p ++ σ ++ q).Nodup := by
    rw [_L29]
    refine ⟨?_, h9, ?_⟩
    · rw [_L29]
      refine ⟨h8, hnd, fun x hx1 y hx2 he =>
       (hS y hx2).2 (he ▸ Finset.mem_union_left _ (_L24.mpr hx1))⟩
    · intro x hx1 y hx2 he
      rcases _L8.mp hx1 with hx1 | hx1
      · exact h4 x hx1 (he ▸ hx2)
      · exact (hS x hx1).2 (he ▸ Finset.mem_union_right _ (_L24.mpr hx2))
   have h0 : ∀ x, x ∈ p ++ σ ++ q ↔ x ∈ A := by
    intro x
    constructor
    · intro hx
      rcases _L8.mp hx with hx | hx
      · rcases _L8.mp hx with hx | hx
        · exact hpA x hx
        · exact (hS x hx).1
      · exact hqA x hx
    · intro hx
      by_cases hp : x ∈ p
      · exact _L65 _ (_L65 _ hp)
      · by_cases hq : x ∈ q
        · exact _L76 _ hq
        · have hxs : x ∉ S := by simp [S, hp, hq]
          exact _L65 _
           (_L76 _ ((h7 x).mpr (_L1.mpr ⟨hx, hxs⟩)))
   have h5 : (p ++ σ ++ q).Sublist (pre ++ (mid ++ suf)) := by simpa [_L0] using hs.2 (p ++ σ ++ q) h3 h0
   have h1 : (σ ++ q).Sublist (mid ++ suf) := by
    rw [show p ++ σ ++ q = p ++ (σ ++ q) by simp [_L0]] at h5
    exact _d15 h5 hnp
   have h2 : σ.Sublist mid := _d16 h1 hnq
   exact _d12 h2 (fun x hx => decide_eq_true (hS x hx).2)
theorem _d18 (l : List ℕ) (S : Finset ℕ) :
 l.length = (l.filter (fun x => decide (x ∉ S))).length + ∑ z ∈ S, l.count z := by
 induction l with
 | nil => simp
 | cons a l ih =>
  by_cases ha : a ∈ S
  · have hfl : ((a :: l).filter (fun x => decide (x ∉ S))) =
     l.filter (fun x => decide (x ∉ S)) :=
     _L121 (by simp [ha])
    have hc : ∑ z ∈ S, (a :: l).count z = (∑ z ∈ S, l.count z) + 1 := by
     rw [← _L44 S (fun z => (a :: l).count z) ha]
     rw [← _L44 S (fun z => l.count z) ha]
     have h1 : (a :: l).count a = l.count a + 1 := by simp
     have h2 : ∑ z ∈ S.erase a, (a :: l).count z = ∑ z ∈ S.erase a, l.count z := by
      apply _L89 rfl
      intro z hz; have hne : z ≠ a := (_L4.mp hz).1; simp [hne.symm]
     rw [h1, h2]
     omega
    rw [_L34, hfl, hc, ih]
    omega
  · have hfl : ((a :: l).filter (fun x => decide (x ∉ S))) =
     a :: l.filter (fun x => decide (x ∉ S)) :=
     _L120 (by simp [ha])
    have hc : ∑ z ∈ S, (a :: l).count z = ∑ z ∈ S, l.count z := by
     apply _L89 rfl
     intro z hz
     have hne : z ≠ a := fun h => ha (h ▸ hz)
     simp [hne.symm]
    rw [_L34, hfl, _L34, hc, ih]
    omega
end A351468Proof
namespace A351468Rad
open OMA.S_oeis_a351468 A351468Proof
theorem sublist_of_sublist_cons_of_not_mem {a : ℕ} {l t : List ℕ}
 (h : l.Sublist (a :: t)) (hna : a ∉ l) : l.Sublist t := by
 cases h with
 | cons _ h' => exact h'
 | cons_cons _ _ => exact False.elim (hna _L12)
theorem _d19 {σ A B : List ℕ} {c : ℕ}
 (h3 : (σ ++ [c]).Sublist (A ++ B)) (hc : c ∉ B) :
 (σ ++ [c]).Sublist A := by
 rw [_L40] at h3
 rcases h3 with ⟨u, v, huv, huA, hvB⟩
 have hv : v = [] := by
  by_contra hne
  have h0 : v.getLast hne ∈ B := hvB.subset (List.getLast_mem hne); have huv' := congrArg List.reverse huv
  have h1 : c = v.getLast hne := by
   have h2 : v.reverse = v.getLast hne :: v.dropLast.reverse := by
    conv_lhs => rw [← _L68 hne]
    simp
   simp only [_L27, List.reverse_singleton, _L28] at huv'
   rw [h2, _L31] at huv'
   exact (List.cons.inj huv').1
  exact hc (h1 ▸ h0)
 subst hv; simp at huv
 rwa [huv]
theorem _d20 {A : Finset ℕ} {c : ℕ} {pre suf : List ℕ}
 (hc : c ∈ A) (h2 : c ∉ pre) (hs : Complete A (pre ++ [c] ++ suf)) :
 Complete (A.erase c) suf := by
 intro σ hnd h0
 have hcσ : c ∉ σ := fun h => (_L4.mp ((h0 c).mp h)).1 rfl
 have hnd' : (c :: σ).Nodup := _L16.mpr ⟨hcσ, hnd⟩
 have hmem' : ∀ x, x ∈ c :: σ ↔ x ∈ A := by
  intro x; rw [_L3]
  constructor
  · rintro (rfl | hx)
    · exact hc
    · exact (_L4.mp ((h0 x).mp hx)).2
  · intro hx
    by_cases hxc : x = c
    · exact Or.inl hxc
    · exact Or.inr ((h0 x).mpr (_L4.mpr ⟨hxc, hx⟩))
 have h3 : ([c] ++ σ).Sublist (pre ++ ([c] ++ suf)) := by simpa [_L0] using hs (c :: σ) hnd' hmem'
 have hnp : ¬ ([c] : List ℕ).Sublist pre := fun h => h2 (h.subset _L12)
 have h1 : σ.Sublist ([c] ++ suf) := _d15 h3 hnp; exact sublist_of_sublist_cons_of_not_mem h1 hcσ
theorem _d21 {A : Finset ℕ} {c : ℕ} {pre suf : List ℕ}
 (hc : c ∈ A) (h2 : c ∉ pre) (hs : GoodA A (pre ++ [c] ++ suf)) :
 GoodA (A.erase c) (suf.filter (fun z => decide (z ≠ c))) := by
 refine ⟨fun z hz => ?_, fun σ hnd h1 => ?_⟩
 · simp only [_L37, decide_eq_true_eq] at hz
   have hzA : z ∈ A := hs.1 z (by simp [hz.1])
   exact _L4.mpr ⟨hz.2, hzA⟩
 · have h0 := _d20 hc h2 hs.2 σ hnd h1
   refine _d12 h0 (fun z hz => decide_eq_true ?_)
   exact (_L4.mp ((h1 z).mp hz)).1
theorem split_first_mem {y : ℕ} {l : List ℕ} (hy : y ∈ l) :
 ∃ a b : List ℕ, l = a ++ [y] ++ b ∧ y ∉ a := by
 induction l with
 | nil => simp at hy
 | cons h t ih =>
  by_cases hhy : h = y
  · subst hhy
    exact ⟨[], t, rfl, by simp⟩
  · have hyt : y ∈ t := (_L3.mp hy).resolve_left (Ne.symm hhy)
    rcases ih hyt with ⟨a, b, rfl, hna⟩
    exact ⟨h :: a, b, by simp [_L0], by simp [Ne.symm hhy, hna]⟩
theorem split_last_mem {y : ℕ} {l : List ℕ} (hy : y ∈ l) :
 ∃ a b : List ℕ, l = a ++ [y] ++ b ∧ y ∉ b := by
 have hy' : y ∈ l.reverse := _L42.mpr hy
 rcases split_first_mem hy' with ⟨a, b, hab, hna⟩
 refine ⟨b.reverse, a.reverse, ?_, ?_⟩
 · have := congrArg List.reverse hab
   simpa [_L27, _L0] using this
 · simpa [_L42] using hna
theorem _d22 {A : Finset ℕ} {y : ℕ} {s : List ℕ}
 (hy : y ∈ A)
 (h28 : ∃ pre suf, s = pre ++ [y] ++ suf ∧ y ∉ pre ∧ Complete (A.erase y) suf)
 (h41 : ∃ pre suf, s = pre ++ [y] ++ suf ∧ y ∉ suf ∧ Complete (A.erase y) pre)
 (h52 : ∀ pre mid suf, s = pre ++ [y] ++ mid ++ [y] ++ suf → y ∉ mid →
  ∀ ρ : List ℕ, ρ.Nodup → (∀ z, z ∈ ρ ↔ z ∈ mid) → Complete (A.erase y) (pre ++ ρ ++ suf)) :
 Complete A s := by
 intro φ hnd h51; have hyφ : y ∈ φ := (h51 y).mpr hy
 rcases split_first_mem hyφ with ⟨p, q, rfl, hyp⟩
 have hyq : y ∉ q := by
  intro h; have hnd' := hnd; rw [_L29] at hnd'
  exact hnd'.2.2 y (by simp) y h rfl
 have h31 : (p ++ q).Nodup := by
  have h54 : (p ++ q).Sublist (p ++ [y] ++ q) := by
   rw [_L0]
   exact (List.Sublist.refl p).append (_L136 y q)
  exact hnd.sublist h54
 have h25 : ∀ z, z ∈ p ++ q ↔ z ∈ A.erase y := by
  intro z
  constructor
  · intro hz
    rcases _L8.mp hz with hz | hz
    · have hne : z ≠ y := fun h => hyp (h ▸ hz)
      exact _L4.mpr ⟨hne, (h51 z).mp (by simp [hz])⟩
    · have hne : z ≠ y := fun h => hyq (h ▸ hz)
      exact _L4.mpr ⟨hne, (h51 z).mp (by simp [hz])⟩
  · intro hz
    rcases _L4.mp hz with ⟨hne, hzA⟩
    have hzφ := (h51 z).mpr hzA
    rcases _L8.mp hzφ with hzp_y | hzq
    · rcases _L8.mp hzp_y with hzp | hzy
      · exact _L65 _ hzp
      · simp only [_L11] at hzy
        exact False.elim (hne hzy)
    · exact _L76 _ hzq
 rcases h28 with ⟨preF, sufF, hsF, h38, hcF⟩
 rcases h41 with ⟨preL, sufL, hsL, h39, hcL⟩
 by_cases hp : p = []
 · subst hp
   have h32 : q.Sublist sufF := hcF q (by simpa using h31) (by simpa using h25)
   rw [hsF]
   simpa [_L0] using
    (_L7 preF).append ((List.Sublist.refl [y]).append h32)
 · by_cases hq : q = []
   · subst hq
     have h30 : p.Sublist preL := hcL p (by simpa using h31) (by simpa using h25)
     rw [hsL]
     simpa [_L0] using
      h30.append ((List.Sublist.refl [y]).append (_L7 sufL))
   · have h10 : (p ++ q).Sublist preL := hcL (p ++ q) h31 h25
     have h15 : p.Sublist preL := (_L75 p q).trans h10
     have h5 : s.take preL.length = preL := by
      rw [hsL, _L0, _L88 (le_refl _)]
      simp
     have h3 : p.Sublist (s.take preL.length) := by
      rw [h5]
      exact h15
     have hex : ∃ m, p.Sublist (s.take m) := ⟨preL.length, h3⟩
     classical
     let k₀ := Nat.find hex; have h23 : p.Sublist (s.take k₀) := Nat.find_spec hex; have h13 : k₀ ≤ preL.length := Nat.find_min' hex h3
     have h22 : 0 < k₀ := by
      by_contra! h0
      have hk0 : k₀ = 0 := Nat.eq_zero_of_le_zero h0; rw [hk0, List.take_zero] at h23; exact hp (List.eq_nil_of_sublist_nil h23)
     let s₁ := s.take k₀; let s₂ := s.drop k₀; have h53 : s = s₁ ++ s₂ := (_L99 k₀ s).symm
     by_cases h55 : y ∈ s₁
     · rcases split_last_mem h55 with ⟨pre₁, mid₁, h34, h36⟩
       have h48 : y ∈ s₂ := by
        have h19 : s₂ = preL.drop k₀ ++ [y] ++ sufL := by
         dsimp [s₂]
         conv_lhs => rw [hsL, _L0]
         rw [_L155 h13, ← _L0]
        rw [h19]
        simp
       rcases split_first_mem h48 with ⟨mid₂, suf₂, h35, h37⟩
       have h16 : pre₁.length < k₀ := by
        have h42 : s₁.length = k₀ := by
         dsimp [s₁]; rw [_L98]
         have : preL.length ≤ s.length := by rw [hsL]; simp
         omega
        rw [h34] at h42
        simp at h42
        omega
       have h7 : ¬ p.Sublist pre₁ := by
        have h46 : pre₁ = s.take pre₁.length := by
         have h2 : s₁.take pre₁.length = pre₁ := by
          rw [h34, _L0, _L88 (le_refl _)]
          simp
         dsimp [s₁] at h2; rw [List.take_take, Nat.min_eq_left h16.le] at h2; exact h2.symm
        rw [h46]
        exact Nat.find_min hex h16
       let c := p.getLast hp; have h24 : p.dropLast ++ [c] = p := _L68 hp; have h11 : c ∈ p := List.getLast_mem hp
       have h21 : c ≠ y := fun h => hyp (h ▸ h11)
       have h20 : c ∈ mid₁ := by
        by_contra hnc
        have h14 : c ∉ [y] ++ mid₁ := by simp [h21, hnc]
        have h8 : (p.dropLast ++ [c]).Sublist (pre₁ ++ ([y] ++ mid₁)) := by
         rw [h24, ← _L0, ← h34]
         exact h23
        exact h7 (h24 ▸ _d19 h8 h14)
       have h49 : y ∉ mid₁ ++ mid₂ := by simp [h36, h37]
       have h33 : s = pre₁ ++ [y] ++ (mid₁ ++ mid₂) ++ [y] ++ suf₂ := by
        rw [h53, h34, h35]
        simp [_L0]
       let R := (mid₁ ++ mid₂).toFinset.erase c; let ρ := R.toList ++ [c]
       have hρ_nd : ρ.Nodup := by
        rw [_L29]
        refine ⟨Finset.nodup_toList R, _L22 c, fun a ha b hb he => ?_⟩
        simp only [_L11] at hb
        subst hb; rw [Finset.mem_toList] at ha; exact (_L4.mp (he ▸ ha)).1 rfl
       have hρ_mem : ∀ z, z ∈ ρ ↔ z ∈ mid₁ ++ mid₂ := by
        intro z
        simp only [ρ, _L8, Finset.mem_toList, _L11, R,
         _L4, _L24]
        constructor
        · rintro (⟨_, hz⟩ | rfl)
          · exact hz
          · exact Or.inl h20
        · intro hz
          by_cases hzc : z = c
          · exact Or.inr hzc
          · exact Or.inl ⟨hzc, hz⟩
       have h27 := h52 pre₁ (mid₁ ++ mid₂) suf₂ h33 h49 ρ hρ_nd hρ_mem
       have h4 : (p ++ q).Sublist ((pre₁ ++ R.toList) ++ ([c] ++ suf₂)) := by simpa [ρ, _L0] using h27 (p ++ q) h31 h25
       have h29 : ¬ p.Sublist (pre₁ ++ R.toList) := by
        intro h54
        have hcR : c ∉ R.toList := by simp [R]
        have hsub' : (p.dropLast ++ [c]).Sublist (pre₁ ++ R.toList) := by
         rw [h24]
         exact h54
        exact h7 (h24 ▸ _d19 hsub' hcR)
       have h18 : q.Sublist ([c] ++ suf₂) :=
        _d15 h4 h29
       have hcq : c ∉ q := by
        rw [_L29] at h31
        exact fun h => h31.2.2 c h11 c h rfl
       have h32 : q.Sublist suf₂ :=
        sublist_of_sublist_cons_of_not_mem h18 hcq
       rw [h53, h35]
       have h45 : (p ++ [y]).Sublist (s₁ ++ mid₂ ++ [y]) := by
        simpa [_L0] using
         (h23.trans (_L75 s₁ mid₂)).append (List.Sublist.refl [y])
       simpa [_L0] using h45.append h32
     · have h12 : k₀ ≤ preF.length := by
        by_contra! hgt
        have h43 : preF.length < s.length := by rw [hsF]; simp
        have h26 : s[preF.length] ∈ s₁ := by
         dsimp [s₁]; rw [List.mem_iff_getElem]
         refine ⟨preF.length, by rw [_L98]; exact Nat.lt_min.mpr ⟨hgt, h43⟩, ?_⟩
         simp
        have h47 : s[preF.length] = y := by
         have h50 : (preF ++ [y] ++ sufF)[preF.length]'(by simp) = y := by simp [_L0]
         simp only [hsF]
         exact h50
        rw [h47] at h26
        exact h55 h26
       have h6 : s = s₁ ++ (preF.drop k₀) ++ [y] ++ sufF := by
        have h44 : s₁ = preF.take k₀ := by
         dsimp [s₁]
         conv_lhs => rw [hsF, _L0]
         rw [_L88 h12]
        have h40 : preF = preF.take k₀ ++ preF.drop k₀ := (_L99 k₀ preF).symm; rw [hsF]
        conv_lhs => rw [h40, ← h44]
       have h9 : (p ++ q).Sublist sufF := hcF (p ++ q) h31 h25; have h17 : q.Sublist sufF := (_L93 p q).trans h9; rw [h6]
       have h1 : (p ++ [y]).Sublist (s₁ ++ preF.drop k₀ ++ [y]) := by
        simpa [_L0] using
         (h23.trans (_L75 s₁ (preF.drop k₀))).append (List.Sublist.refl [y])
       simpa [_L0] using h1.append h17
theorem _d23 {φ pre suf : List ℕ} {a : ℕ}
 (hnd : φ.Nodup) (h0 : φ.Sublist (pre ++ a :: a :: suf)) :
 φ.Sublist (pre ++ a :: suf) := by
 rw [_L40] at h0
 rcases h0 with ⟨u, v, rfl, hup, h1⟩
 have h2 : v.Nodup := hnd.sublist (_L93 u v)
 have hva : v.Sublist (a :: suf) := by
  cases h1 with
  | cons _ h => exact h
  | cons_cons _ h =>
   have hav : a ∉ _ := (_L16.mp h2).1; exact List.Sublist.cons_cons a (sublist_of_sublist_cons_of_not_mem h hav)
 exact hup.append hva
theorem _d24 {A : Finset ℕ} {s : List ℕ}
 (hs : ∀ a ∈ A, a ∈ s) : KComplete A 1 s := by
 intro σ hnd hlen hmem
 cases σ with
 | nil => simp at hlen
 | cons x t =>
  simp only [_L34] at hlen
  have ht : t = [] := _L122 (by omega)
  subst ht; have hx : x ∈ s := hs x (hmem x _L12); exact _L6.mpr hx
private def _d25 : Option ℕ → List (List ℕ) → List (List ℕ)
 | _, [] => []
 | prev, s :: rest => (prev.toList ++ s) :: _d25 s.getLast? rest
private theorem _d26 {A : Finset ℕ} (prev : Option ℕ) (segs : List (List ℕ))
 (h1 : ∀ s ∈ segs.head?, ∀ a ∈ A, a ∈ prev.toList ++ s)
 (h2 : ∀ (i : ℕ) (hi : i + 1 < segs.length), ∀ a ∈ A,
  a ∈ (segs[i]'(by omega)).getLast?.toList ++ segs[i + 1]'hi) :
 KComplete A segs.length (_d25 prev segs).flatten := by
 induction segs generalizing prev with
 | nil =>
  intro σ _ hlen _; simp at hlen; subst hlen; exact _L7 _
 | cons s rest ih =>
  simp only [_d25, _L61, _L34]
  have hs1 : KComplete A 1 (prev.toList ++ s) :=
   _d24 (h1 s (by simp))
  have h0 : KComplete A rest.length (_d25 s.getLast? rest).flatten := by
   apply ih s.getLast?
   · intro s' hs' a ha
     cases rest with
     | nil => simp at hs'
     | cons s1 rest1 =>
      simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hs'
      subst hs'
      exact h2 0 (by simp) a ha
   · intro i hi a ha
     exact h2 (i + 1) (by simpa using _L156 hi 1) a ha
  rw [Nat.add_comm]
  exact _d13 hs1 h0
private theorem _d27 {φ : List ℕ} (hnd : φ.Nodup) (segs : List (List ℕ))
 (hne : ∀ s ∈ segs, s ≠ [])
 (h8 : φ.Sublist (_d25 none segs).flatten) :
 φ.Sublist segs.flatten := by
 induction segs generalizing φ with
 | nil => simpa [_d25] using h8
 | cons s1 rest ih =>
  cases rest with
  | nil => simpa [_d25] using h8
  | cons s2 rest2 =>
   have h4 : s1 ≠ [] := hne s1 (by simp)
   have h0 := _L68 h4; let a := s1.getLast h4; have h1 : s1.getLast? = some a := List.getLast?_eq_some_getLast h4
   have h6 : (_d25 none (s1 :: s2 :: rest2)).flatten =
    s1.dropLast ++ a :: a :: (s2 ++ (_d25 s2.getLast? rest2).flatten) := by
    simp [_d25, h1]
    rw [← h0]
    simp [a, _L0]
   rw [h6] at h8
   have h2 := _d23 hnd h8
   have h3 : s1.dropLast ++ a :: (s2 ++ (_d25 s2.getLast? rest2).flatten) =
    s1 ++ (_d25 none (s2 :: rest2)).flatten := by
    simp [_d25]
    conv_rhs => rw [← h0]
    simp [a, _L0]
   rw [h3] at h2
   rw [_L40] at h2
   rcases h2 with ⟨u, v, rfl, h9, h5⟩
   have h10 : v.Nodup := hnd.sublist (_L93 u v)
   have h7 := ih h10 (fun x hx => hne x (_L67 s1 hx)) h5
   simpa [_L61] using h9.append h7
theorem _d28 {A : Finset ℕ} {segs : List (List ℕ)}
 (hne : ∀ s ∈ segs, s ≠ [])
 (h0 : ∀ s ∈ segs.head?, ∀ a ∈ A, a ∈ s)
 (h1 : ∀ (i : ℕ) (hi : i + 1 < segs.length), ∀ a ∈ A,
  a ∈ (segs[i]'(by omega)).getLast?.toList ++ segs[i + 1]'hi) :
 KComplete A segs.length segs.flatten := by
 intro σ hnd hlen hmem
 have hdj := _d26 (A := A) none segs (by simpa using h0) h1 σ hnd hlen hmem
 exact _d27 hnd segs hne hdj
private theorem getLast?_reverse_eq_head? {α : Type*} (l : List α) :
 l.reverse.getLast? = l.head? := by
 cases l <;> simp
private theorem _d29 {α : Type*} (segs : List (List α)) :
 (segs.reverse.map List.reverse).flatten = segs.flatten.reverse := by
 induction segs with
 | nil => simp
 | cons s rest ih =>
  simp only [_L62, _L47, _L58, _L69,
   _L111, _L61, _L112, _L25, ih,
   _L27]
theorem _d30 {A : Finset ℕ} {segs : List (List ℕ)}
 (hne : ∀ s ∈ segs, s ≠ [])
 (h3 : ∀ s ∈ segs.getLast?, ∀ a ∈ A, a ∈ s)
 (h7 : ∀ (i : ℕ) (hi : i + 1 < segs.length), ∀ a ∈ A,
  a ∈ (segs[i + 1]'hi).head?.toList ++ segs[i]'(by omega)) :
 KComplete A segs.length segs.flatten := by
 let rsegs := segs.reverse.map List.reverse
 have h12 : ∀ s ∈ rsegs, s ≠ [] := by
  intro s hs
  rcases _L50.mp hs with ⟨t, ht, rfl⟩
  simpa using hne t (_L42.mp ht)
 have h0 : ∀ s ∈ rsegs.head?, ∀ a ∈ A, a ∈ s := by
  intro s hs a ha
  have h1 : rsegs.head? = segs.getLast?.map List.reverse := by
   dsimp [rsegs]; rw [List.head?_map, List.head?_reverse]
  rw [h1] at hs
  rcases Option.mem_map.mp hs with ⟨t, ht, rfl⟩
  exact _L42.mpr (h3 t ht a ha)
 have h5 : ∀ (i : ℕ) (hi : i + 1 < rsegs.length), ∀ a ∈ A,
  a ∈ (rsegs[i]'(by omega)).getLast?.toList ++ rsegs[i + 1]'hi := by
  intro i hi a ha
  have h9 : rsegs.length = segs.length := by simp [rsegs]
  have hi' : i + 1 < segs.length := h9 ▸ hi; let j := segs.length - 1 - (i + 1)
  have h2 : j + 1 < segs.length := by omega
  have h11 : rsegs[i]'(by omega) = (segs[j + 1]'h2).reverse := by
   dsimp [rsegs]; rw [_L32, _L137]
   have h8 : segs.length - 1 - i = j + 1 := by dsimp [j]; omega
   simp only [h8]
  have h4 : rsegs[i + 1]'hi = (segs[j]'(by omega)).reverse := by
   dsimp [rsegs, j]; rw [_L32, _L137]
  rw [h11, h4, getLast?_reverse_eq_head?]
  have h10 := h7 j h2 a ha; simp only [_L8, Option.mem_toList] at h10 ⊢
  rcases h10 with h | h
  · exact Or.inl h
  · exact Or.inr (_L42.mpr h)
 have hk := _d28 h12 h0 h5
 have h6 : rsegs.length = segs.length := by simp [rsegs]
 rw [h6, _d29] at hk
 simpa using _d5 hk
def _d31 : List (List ℕ) → List ℕ
 | [] => []
 | [b] => b
 | b :: rest => b.dropLast ++ _d31 rest
theorem _d32 {φ : List ℕ} (hnd : φ.Nodup) (blocks : List (List ℕ))
 (h5 : ∀ (i : ℕ) (hi : i + 1 < blocks.length),
  ∃ a, (blocks[i]'(by omega)).getLast? = some a ∧ (blocks[i + 1]'hi).head? = some a)
 (h10 : φ.Sublist blocks.flatten) :
 φ.Sublist (_d31 blocks) := by
 induction blocks generalizing φ with
 | nil => simpa [_d31] using h10
 | cons b1 rest ih =>
  cases rest with
  | nil => simpa [_d31] using h10
  | cons b2 rest2 =>
   rcases h5 0 (by simp) with ⟨a, hb1, hb2⟩
   have h1 : b1 ≠ [] := by
    intro he; rw [he] at hb1; simp at hb1
   have h0 : b1.dropLast ++ [a] = b1 := by
    have h8 := _L68 h1
    have ha : b1.getLast h1 = a :=
     Option.some.inj ((List.getLast?_eq_some_getLast h1).symm.trans hb1)
    rwa [ha] at h8
   have h2 : a :: b2.tail = b2 := by
    simp only [_L66, _L84] at hb2
    cases b2 with
    | nil => simp at hb2
    | cons x t =>
     simp only [List.head?_cons, Option.some.injEq] at hb2
     subst hb2; rfl
   have h7 : (b1 :: b2 :: rest2).flatten =
    b1.dropLast ++ a :: a :: (b2.tail ++ rest2.flatten) := by
    simp only [_L61]
    conv_lhs => rw [← h0, ← h2]
    simp [_L0]
   rw [h7] at h10
   have h3 := _d23 hnd h10
   have h4 : b1.dropLast ++ a :: (b2.tail ++ rest2.flatten) =
    b1.dropLast ++ (b2 :: rest2).flatten := by
    simp only [_L61]
    conv_rhs => rw [← h2]
    simp
   rw [h4] at h3
   rw [_L40] at h3
   rcases h3 with ⟨u, v, rfl, h11, h6⟩
   have h12 : v.Nodup := hnd.sublist (_L93 u v)
   have h9 := ih h12 (fun i hi => h5 (i + 1) (by simpa using _L156 hi 1)) h6
   simpa [_d31] using h11.append h9
def _d33 (y : ℕ) : List (List ℕ) → List ℕ
 | [] => []
 | [s] => s
 | s :: t :: rest => s ++ [y] ++ _d33 y (t :: rest)
@[simp]
theorem _d34 (y : ℕ) : _d33 y [] = [] := rfl
@[simp]
theorem _d35 (y : ℕ) (s : List ℕ) : _d33 y [s] = s := rfl
@[simp]
theorem _d36 (y : ℕ) (s t : List ℕ) (rest : List (List ℕ)) :
 _d33 y (s :: t :: rest) = s ++ [y] ++ _d33 y (t :: rest) := rfl
theorem _d37 (y : ℕ) (segs : List (List ℕ)) (hge : 2 ≤ segs.length) (z : ℕ) :
 z ∈ _d33 y segs ↔ z = y ∨ ∃ s ∈ segs, z ∈ s := by
 induction segs with
 | nil => simp at hge
 | cons s rest ih =>
  cases rest with
  | nil => simp at hge
  | cons t rest2 =>
   rw [_d36]
   by_cases hr : rest2 = []
   · subst hr
     simp [or_comm, or_left_comm]
   · have h0 : 2 ≤ (t :: rest2).length := by
      cases rest2 with
      | nil => contradiction
      | cons _ _ => simp
     simp only [_L8, _L3, _L14, or_false, ih h0]
     constructor
     · rintro ((hz | rfl) | rfl | ⟨u, hu, hzu⟩)
       · exact Or.inr ⟨s, Or.inl rfl, hz⟩
       · exact Or.inl rfl
       · exact Or.inl rfl
       · exact Or.inr ⟨u, Or.inr hu, hzu⟩
     · rintro (rfl | ⟨u, rfl | hu, hzu⟩)
       · exact Or.inl (Or.inr rfl)
       · exact Or.inl (Or.inl hzu)
       · exact Or.inr (Or.inr ⟨u, hu, hzu⟩)
theorem _d38 (y : ℕ) (segs : List (List ℕ))
 (hy : ∀ s ∈ segs, y ∉ s) :
 (_d33 y segs).filter (fun z => decide (z ≠ y)) = segs.flatten := by
 induction segs with
 | nil => simp
 | cons s rest ih =>
  have hsf : s.filter (fun z => decide (z ≠ y)) = s := by
   rw [_L63]
   intro z hz
   exact decide_eq_true (fun he => hy s _L12 (he ▸ hz))
  cases rest with
  | nil => simpa using hsf
  | cons t rest2 =>
   rw [_d36, _L18, _L18]
   have hyf : ([y] : List ℕ).filter (fun z => decide (z ≠ y)) = [] := by simp
   rw [hsf, hyf, ih (fun u hu => hy u (_L67 s hu))]
   simp
theorem _d39 (y : ℕ) (u v : List (List ℕ)) (hu : u ≠ []) (hv : v ≠ []) :
 _d33 y (u ++ v) = _d33 y u ++ [y] ++ _d33 y v := by
 induction u with
 | nil => contradiction
 | cons x xs ih =>
  cases xs with
  | nil =>
   cases v with
   | nil => contradiction
   | cons w ws => simp [_L0]
  | cons x2 xs2 =>
   rw [_L31]
   have hxs : (x2 :: xs2) ≠ [] := by simp
   have ih' := ih hxs; rw [show _d33 y (x :: (x2 :: xs2 ++ v)) = x ++ [y] ++ _d33 y (x2 :: (xs2 ++ v)) from rfl]; rw [show x2 :: (xs2 ++ v) = x2 :: xs2 ++ v from rfl, ih']; simp [_L0]
theorem _d40 (y : ℕ) (f : ℕ → ℕ) (hf : f y = y) (segs : List (List ℕ)) :
 (_d33 y segs).reverse.map f =
  _d33 y (segs.reverse.map (fun s => s.reverse.map f)) := by
 induction segs with
 | nil => simp
 | cons s rest ih =>
  cases rest with
  | nil => simp
  | cons t rest2 =>
   rw [_d36]
   simp only [_L27, _L47, _L62, _L77,
    _L23, _L58, _L69, hf, ih]
   have h1 : List.map (fun s => List.map f s.reverse) rest2.reverse ++ [List.map f t.reverse] ≠ [] := by simp
   have h2 : [s.reverse.map f] ≠ [] := by simp
   rw [_d39 y _ [s.reverse.map f] h1 h2]
   simp [_L0]
theorem _d41 (y : ℕ) (segs : List (List ℕ)) (hne : segs ≠ []) :
 (_d33 y segs).length = (segs.map List.length).sum + (segs.length - 1) := by
 induction segs with
 | nil => contradiction
 | cons s rest ih =>
  cases rest with
  | nil => simp
  | cons t rest2 =>
   rw [_d36, _L5, _L5, _L15]
   rw [ih (by simp)]
   simp
   omega
theorem _d42 {y : ℕ} {segs : List (List ℕ)}
 (hy : ∀ s ∈ segs, y ∉ s) {pre mid suf : List ℕ}
 (heq : _d33 y segs = pre ++ [y] ++ mid ++ [y] ++ suf) (h7 : y ∉ mid) :
 ∃ (i : ℕ) (hi : i + 2 < segs.length),
  pre = _d33 y (segs.take (i + 1)) ∧
  mid = segs[i + 1]'(by omega) ∧
  suf = _d33 y (segs.drop (i + 2)) := by
 induction segs generalizing pre with
 | nil => simp at heq
 | cons s0 rest ih =>
  cases rest with
  | nil =>
   simp only [_d35] at heq
   have h12 : y ∈ s0 := by rw [heq]; simp
   exact False.elim (hy s0 _L12 h12)
  | cons s1 rest2 =>
   rw [_d36] at heq
   have h15 : y ∉ s0 := hy s0 _L12
   have h2 : pre.length < s0.length ∨ pre.length = s0.length ∨ s0.length < pre.length := by omega
   rcases h2 with hlt | heql | hgt
   · have h11 := congrArg (fun l : List ℕ => l[pre.length]?) heq
     have hL : (s0 ++ [y] ++ _d33 y (s1 :: rest2))[pre.length]? = some s0[pre.length] := by rw [_L0, List.getElem?_append_left hlt, List.getElem?_eq_getElem hlt]
     have hR : (pre ++ [y] ++ mid ++ [y] ++ suf)[pre.length]? = some y := by
      rw [_L0, _L0, _L0,
       List.getElem?_append_right (le_refl _)]
      simp
     rw [hL, hR] at h11
     exact False.elim (h15 (Option.some.inj h11 ▸ _L113 hlt))
   · have h14 : pre = s0 := by
      have h1 := congrArg (List.take s0.length) heq
      have hL : (s0 ++ [y] ++ _d33 y (s1 :: rest2)).take s0.length = s0 := by simp [_L0]
      have hR : (pre ++ [y] ++ mid ++ [y] ++ suf).take s0.length = pre := by
       rw [← heql, _L0, _L0, _L0,
        _L88 (le_refl _)]
       simp
      rw [hL, hR] at h1
      exact h1.symm
     subst h14; simp only [_L0, List.append_cancel_left_eq] at heq
     have h8 : [y] ++ _d33 y (s1 :: rest2) = [y] ++ (mid ++ [y] ++ suf) := by simpa [_L0] using heq
     have h9 : _d33 y (s1 :: rest2) = mid ++ [y] ++ suf := by simpa using List.append_cancel_left h8
     cases rest2 with
     | nil =>
      simp only [_d35] at h9
      have h6 : y ∈ s1 := by rw [h9]; simp
      exact False.elim (hy s1 (by simp) h6)
     | cons s2 rest3 =>
      rw [_d36] at h9
      have h16 : y ∉ s1 := hy s1 (by simp)
      have h5 : mid.length = s1.length := by
       by_contra hne
       have h3 : mid.length < s1.length ∨ s1.length < mid.length := by omega
       rcases h3 with hm1 | hm2
       · have h11 := congrArg (fun l : List ℕ => l[mid.length]?) h9
         have hL : (s1 ++ [y] ++ _d33 y (s2 :: rest3))[mid.length]? = some s1[mid.length] := by rw [_L0, List.getElem?_append_left hm1, List.getElem?_eq_getElem hm1]
         have hR : (mid ++ [y] ++ suf)[mid.length]? = some y := by
          rw [_L0, List.getElem?_append_right (le_refl _)]
          simp
         rw [hL, hR] at h11
         exact h16 (Option.some.inj h11 ▸ _L113 hm1)
       · have h11 := congrArg (fun l : List ℕ => l[s1.length]?) h9
         have hL : (s1 ++ [y] ++ _d33 y (s2 :: rest3))[s1.length]? = some y := by simp [_L0]
         have hR : (mid ++ [y] ++ suf)[s1.length]? = some mid[s1.length] := by rw [_L0, List.getElem?_append_left hm2, List.getElem?_eq_getElem hm2]
         rw [hL, hR] at h11
         exact h7 (Option.some.inj h11 ▸ _L113 hm2)
      have h13 : mid = s1 := by
       have h1 := congrArg (List.take s1.length) h9
       have hL : (s1 ++ [y] ++ _d33 y (s2 :: rest3)).take s1.length = s1 := by simp [_L0]
       have hR : (mid ++ [y] ++ suf).take s1.length = mid := by
        rw [← h5, _L0, _L88 (le_refl _)]
        simp
       rw [hL, hR] at h1
       exact h1.symm
      subst h13
      have h10 : _d33 y (s2 :: rest3) = suf := by simpa [_L0] using h9
      exact ⟨0, by simp, by simp, by simp, h10.symm⟩
   · have h11 := congrArg (fun l : List ℕ => l[s0.length]?) heq
     have hL : (s0 ++ [y] ++ _d33 y (s1 :: rest2))[s0.length]? = some y := by simp [_L0]
     have hR : (pre ++ [y] ++ mid ++ [y] ++ suf)[s0.length]? = some pre[s0.length] := by
      rw [_L0, _L0, _L0,
       List.getElem?_append_left hgt, List.getElem?_eq_getElem hgt]
     rw [hL, hR] at h11
     have hpy : pre[s0.length] = y := (Option.some.inj h11).symm
     have h0 : pre = s0 ++ [y] ++ pre.drop (s0.length + 1) := by
      have h4 : pre.take s0.length = s0 := by
       have h1 := congrArg (List.take s0.length) heq
       have hL1 : (s0 ++ [y] ++ _d33 y (s1 :: rest2)).take s0.length = s0 := by simp [_L0]
       have hR1 : (pre ++ [y] ++ mid ++ [y] ++ suf).take s0.length = pre.take s0.length := by
        rw [_L0, _L0, _L0,
         _L88 hgt.le]
       rw [hL1, hR1] at h1
       exact h1.symm
      conv_lhs => rw [← _L99 (s0.length + 1) pre]
      rw [_L123 hgt, h4, hpy]
     let pre' := pre.drop (s0.length + 1)
     have heq' : _d33 y (s1 :: rest2) = pre' ++ [y] ++ mid ++ [y] ++ suf := by
      rw [h0] at heq
      simpa [pre', _L0] using heq
     rcases ih (fun u hu => hy u (_L67 s0 hu)) heq' with ⟨i, hi, hp', hm', hs'⟩
     refine ⟨i + 1, by simpa using _L156 hi 1, ?_, ?_, ?_⟩
     · simp only [List.take_succ_cons, _d36]
       rw [h0]
       change s0 ++ [y] ++ pre' = s0 ++ [y] ++ _d33 y (s1 :: List.take i rest2); rw [hp']
       simp
     · simpa using hm'
     · simpa using hs'
theorem _d43 (y : ℕ) (segs : List (List ℕ)) :
 segs.flatten.Sublist (_d33 y segs) := by
 induction segs with
 | nil => simp
 | cons s rest ih =>
  cases rest with
  | nil => simp
  | cons t rest2 =>
   rw [_L61, _d36]
   simpa [_L0] using
    (List.Sublist.refl s).append ((_L7 [y]).append ih)
theorem _d44 (y : ℕ) (segs : List (List ℕ)) :
 segs.flatten.Sublist (_d33 y ([] :: segs)) := by
 cases segs with
 | nil => simp
 | cons s rest =>
  rw [_d36, _L23]
  exact (_d43 y (s :: rest)).trans (_L93 [y] _)
theorem _d45 (y : ℕ) (segs : List (List ℕ)) (hne : segs ≠ []) :
 segs.flatten.Sublist (_d33 y (segs ++ [[]])) := by
 rw [_d39 y segs [[]] hne (by simp)]
 simpa [_L0] using (_d43 y segs).trans (_L75 _ _)
private theorem getLast?_drop_lt {α : Type*} {l : List α} {k : ℕ} (hk : k < l.length) :
 (l.drop k).getLast? = l.getLast? := by
 rw [List.getLast?_eq_getElem?, List.getLast?_eq_getElem?]
 simp only [List.length_drop]
 have h1 : k + (l.length - k - 1) = l.length - 1 := by omega
 rw [List.getElem?_drop, h1]
def _d46 (x : ℕ) (segs : List (List ℕ)) : List ℕ :=
 _d33 x ([] :: (segs ++ [[]]))
theorem _d47 {A : Finset ℕ} {x : ℕ} {segs : List (List ℕ)}
 (hx : x ∉ A)
 (h37 : segs.length = A.card)
 (hne : ∀ s ∈ segs, s ≠ [])
 (h35 : ∀ s ∈ segs, x ∉ s)
 (h20 : ∀ s ∈ segs.head?, ∀ a ∈ A, a ∈ s)
 (h31 : ∀ s ∈ segs.getLast?, ∀ a ∈ A, a ∈ s)
 (h24 : ∀ (i : ℕ) (hi : i + 1 < segs.length), ∀ a ∈ A,
  a ∈ (segs[i]'(by omega)).getLast?.toList ++ segs[i + 1]'hi)
 (h25 : ∀ (i : ℕ) (hi : i + 1 < segs.length), ∀ a ∈ A,
  a ∈ (segs[i + 1]'hi).head?.toList ++ segs[i]'(by omega)) :
 Complete (insert x A) (_d46 x segs) := by
 by_cases hA0 : A.card = 0
 · have h11 : A = ∅ := _L157.mp hA0
   have h18 : segs = [] := List.length_eq_zero_iff.mp (h37.trans hA0); subst h11 h18; intro σ hnd hmem
   have h32 : σ.length = 1 := by
    have h26 := _L92 hnd
    have h44 : σ.toFinset = ({x} : Finset ℕ) := by
     ext z
     rw [_L24, hmem z]
     simp
    rw [h44, Finset.card_singleton] at h26
    exact h26.symm
   cases σ with
   | nil => simp at h32
   | cons a t =>
    simp only [_L34] at h32
    have ht : t = [] := _L122 (by omega)
    subst ht
    have hax : a = x := by
     have := (hmem a).mp _L12; simpa using this
    subst hax; simp [_d46]
 · have h23 : 0 < A.card := Nat.pos_of_ne_zero hA0
   have h45 : segs ≠ [] := List.ne_nil_of_length_pos (h37 ▸ h23); have h19 : (insert x A).erase x = A := _L158 hx; apply _d22 (Finset.mem_insert_self x A)
   · refine ⟨[], _d33 x (segs ++ [[]]), ?_, by simp, ?_⟩
     · cases segs with
       | nil => contradiction
       | cons s rest => simp [_d46]
     · rw [h19]
       have h27 : Complete A segs.flatten := by
        rw [_d3, ← h37]
        exact _d30 hne h31 h25
       exact _d1 h27 (_d45 x segs h45)
   · refine ⟨_d33 x ([] :: segs), [], ?_, by simp, ?_⟩
     · have h1 : ([] :: segs) ≠ [] := by simp
       have h2 : ([[]] : List (List ℕ)) ≠ [] := by simp
       dsimp [_d46]
       rw [show [] :: (segs ++ [[]]) = ([] :: segs) ++ [[]] from rfl,
        _d39 x ([] :: segs) [[]] h1 h2]
       simp
     · rw [h19]
       have h27 : Complete A segs.flatten := by
        rw [_d3, ← h37]
        exact _d28 hne h20 h24
       exact _d1 h27 (_d44 x segs)
   · intro pre mid suf heq hxmid ρ hρnd hρmem
     rw [h19]
     have h34 : ∀ s ∈ ([] :: (segs ++ [[]])), x ∉ s := by
      intro s hs
      rcases _L3.mp hs with rfl | h
      · simp
      · rcases _L8.mp h with h | h
        · exact h35 s h
        · simp only [_L11] at h
          subst h
          simp
     rcases _d42 h34 heq hxmid with ⟨i, h21, h41, h39, h46⟩
     have h30 : i < segs.length := by
      simp at h21
      omega
     have h16 : mid = segs[i]'h30 := by
      rw [h39]
      simp only [_L66]
      rw [_L43 h30]
     have h7 : (segs.take i).flatten.Sublist pre := by
      rw [h41]
      have h33 : (([] :: (segs ++ [[]])).take (i + 1)) = [] :: segs.take i := by rw [List.take_succ_cons, _L88 h30.le]
      rw [h33]
      exact _d44 x (segs.take i)
     have h9 : (segs.drop (i + 1)).flatten.Sublist suf := by
      rw [h46]
      have h28 : (([] :: (segs ++ [[]])).drop (i + 2)) = segs.drop (i + 1) ++ [[]] := by
       simp only [List.drop_succ_cons]
       rw [_L155 h30]
      rw [h28]
      by_cases h14 : segs.drop (i + 1) = []
      · simp [h14]
      · exact _d45 x (segs.drop (i + 1)) h14
     have h17 : segs[i]'h30 ≠ [] := hne _ (_L113 h30)
     have hρ_ne : ρ ≠ [] := by
      intro he
      rcases List.exists_mem_of_ne_nil _ h17 with ⟨z, hz⟩
      have := (hρmem z).mpr (h16 ▸ hz); simp [he] at this
     let leftSegs := segs.take i ++ [ρ]; let rightSegs := segs.drop (i + 1)
     have h5 : leftSegs.length = i + 1 := by simp [leftSegs, Nat.min_eq_left h30.le]
     have h3 : rightSegs.length = segs.length - (i + 1) := by simp [rightSegs]
     have h15 : KComplete A (i + 1) leftSegs.flatten := by
      rw [← h5]
      apply _d28
      · intro s hs
        simp only [leftSegs, _L8, _L11] at hs
        rcases hs with hs | rfl
        · exact hne s (_L153 hs)
        · exact hρ_ne
      · intro s hs a ha
        by_cases hi0 : i = 0
        · subst hi0
          simp only [leftSegs, List.take_zero, _L23, List.head?_cons,
           Option.mem_def, Option.some.injEq] at hs
          subst hs
          have h0 : segs[0]'(by omega) ∈ segs.head? := by
           cases segs with
           | nil => contradiction
           | cons u us => simp
          exact (hρmem a).mpr (h16 ▸ h20 _ h0 a ha)
        · have h29 : leftSegs.head? = segs.head? := by
           cases segs with
           | nil => contradiction
           | cons u us =>
            have h10 : ((u :: us).take i) ≠ [] := by simp [List.take_eq_nil_iff, hi0]
            dsimp [leftSegs]; rw [List.head?_append_of_ne_nil _ h10]
            cases i with
            | zero => contradiction
            | succ i' => simp
          rw [h29] at hs
          exact h20 s hs a ha
      · intro j hj a ha
        have hj' : j + 1 < i + 1 := h5 ▸ hj
        have h13 : j < i := by omega
        have h22 : (segs.take i).length = i := by simp [h30.le]
        have hlj : leftSegs[j]'(by omega) = segs[j]'(by omega) := by
         dsimp [leftSegs]
         rw [_L43 (by omega), List.getElem_take]
        rw [hlj]
        by_cases hj1 : j + 1 < i
        · have h38 : leftSegs[j + 1]'hj = segs[j + 1]'(by omega) := by
           dsimp [leftSegs]
           rw [_L43 (by omega), List.getElem_take]
          rw [h38]
          exact h24 j (by omega) a ha
        · have hji : j + 1 = i := by omega
          have h38 : leftSegs[j + 1]'hj = ρ := by
           dsimp [leftSegs]
           rw [_L73 (by omega)]
           simp [h22, hji]
          rw [h38]
          have h36 := h24 j (by omega) a ha
          simp only [_L8, Option.mem_toList] at h36 ⊢
          rcases h36 with h | h
          · exact Or.inl h
          · have h_eq : segs[j + 1]'(by omega) = segs[i]'h30 := by
             congr 1
            exact Or.inr ((hρmem a).mpr (h16 ▸ h_eq ▸ h))
     have h8 : KComplete A (A.card - (i + 1)) rightSegs.flatten := by
      rw [← h37, ← h3]
      apply _d30
      · intro s hs
        exact hne s (List.mem_of_mem_drop hs)
      · intro s hs a ha
        have h6 : rightSegs.getLast? = segs.getLast? := by
         dsimp [rightSegs]
         by_cases h42 : i + 1 < segs.length
         · exact getLast?_drop_lt h42
         · have h12 : segs.length ≤ i + 1 := by omega
           have h40 : segs.drop (i + 1) = [] := _L154 h12; dsimp [rightSegs] at hs; rw [h40] at hs; simp at hs
        rw [h6] at hs
        exact h31 s hs a ha
      · intro j hj a ha
        have hj' : j + 1 < segs.length - (i + 1) := h3 ▸ hj
        have hrj : rightSegs[j]'(by omega) = segs[i + 1 + j]'(by omega) := by
         dsimp [rightSegs]; rw [List.getElem_drop]
        have h43 : rightSegs[j + 1]'hj = segs[i + 1 + j + 1]'(by omega) := by
         dsimp [rightSegs]; rw [List.getElem_drop]
         congr 1
        rw [hrj, h43]
        exact h25 (i + 1 + j) (by omega) a ha
     have h27 := _d14 (by omega) (Nat.sub_le _ _) (by omega) h15 h8
     have h4 : (leftSegs.flatten ++ rightSegs.flatten).Sublist (pre ++ ρ ++ suf) := by
      have hlf : leftSegs.flatten = (segs.take i).flatten ++ ρ := by simp [leftSegs, _L111]
      rw [hlf]
      dsimp [rightSegs]; simpa [_L0] using h7.append ((List.Sublist.refl ρ).append h9)
     exact _d1 h27 h4
private theorem _d48 {n x : ℕ} (h : n ≤ x) : x % n = (x - n) % n := by
 conv_lhs => rw [show x = n + (x - n) by omega]
 rw [_L45, _L48, _L46, _L53]
def cyc (n a len : ℕ) : List ℕ :=
 (List.range len).map (fun t => (a + t) % n)
@[simp]
theorem _d49 (n a len : ℕ) : (cyc n a len).length = len := by simp [cyc]
theorem _d50 {n a len z : ℕ} (hn : 0 < n) (hz : z ∈ cyc n a len) : z < n := by
 simp only [cyc, _L50, List.mem_range] at hz
 rcases hz with ⟨t, _, rfl⟩
 exact _L80 _ hn
theorem _d51 {n a len z : ℕ} (hn : 0 < n) (h0 : len ≤ n) :
 z ∈ cyc n a len ↔ z < n ∧ (n + z - a % n) % n < len := by
 simp only [cyc, _L50, List.mem_range]
 constructor
 · rintro ⟨t, ht, rfl⟩
   refine ⟨_L80 _ hn, ?_⟩
   have htn : t < n := lt_of_lt_of_le ht h0; have ham : a % n < n := _L80 _ hn
   have h1 : (a + t) % n = (a % n + t) % n := by rw [_L45, _L19 htn]
   rw [h1]
   by_cases h2 : a % n + t < n
   · rw [_L19 h2]
     have heq : n + (a % n + t) - a % n = n + t := by omega
     rw [heq, _L45, _L48, _L46, _L53, _L19 htn]
     exact ht
   · have hsum' : (a % n + t) % n = a % n + t - n := by
      rw [_d48 (by omega : n ≤ a % n + t)]
      exact _L19 (by omega)
     rw [hsum']
     have heq : n + (a % n + t - n) - a % n = t := by omega
     rw [heq, _L19 htn]
     exact ht
 · rintro ⟨hz, ht⟩
   refine ⟨(n + z - a % n) % n, ht, ?_⟩
   have ham : a % n < n := _L80 _ hn; rw [Nat.add_mod_mod, ← Nat.mod_add_mod]
   have heq : a % n + (n + z - a % n) = n + z := by omega
   rw [heq, _L45, _L48, _L46, _L53, _L19 hz]
theorem _d52 {n a len : ℕ} (hn : 0 < n) (h4 : len ≤ n) : (cyc n a len).Nodup := by
 dsimp [cyc]; rw [List.nodup_map_iff_inj_on List.nodup_range]; intro t1 ht1 t2 ht2 heq; simp only [List.mem_range] at ht1 ht2; have h1 : t1 < n := lt_of_lt_of_le ht1 h4; have h2 : t2 < n := lt_of_lt_of_le ht2 h4
 have h0 : (a + t1) % n = (a % n + t1) % n := by rw [_L45, _L19 h1]
 have h3 : (a + t2) % n = (a % n + t2) % n := by rw [_L45, _L19 h2]
 rw [h0, h3] at heq
 have ham : a % n < n := _L80 _ hn
 by_cases c1 : a % n + t1 < n <;> by_cases c2 : a % n + t2 < n
 · rw [_L19 c1, _L19 c2] at heq; omega
 · have h2m : (a % n + t2) % n = a % n + t2 - n := by
    rw [_d48 (by omega : n ≤ a % n + t2)]
    exact _L19 (by omega)
   rw [_L19 c1, h2m] at heq; omega
 · have h1m : (a % n + t1) % n = a % n + t1 - n := by
    rw [_d48 (by omega : n ≤ a % n + t1)]
    exact _L19 (by omega)
   rw [h1m, _L19 c2] at heq; omega
 · have h1m : (a % n + t1) % n = a % n + t1 - n := by
    rw [_d48 (by omega : n ≤ a % n + t1)]
    exact _L19 (by omega)
   have h2m : (a % n + t2) % n = a % n + t2 - n := by
    rw [_d48 (by omega : n ≤ a % n + t2)]
    exact _L19 (by omega)
   rw [h1m, h2m] at heq; omega
theorem _d53? {n a len : ℕ} (h0 : 0 < len) : (cyc n a len).head? = some (a % n) := by
 cases len with
 | zero => contradiction
 | succ m => simp [cyc, List.range_succ_eq_map]
theorem _d54? {n a len : ℕ} (h0 : 0 < len) :
 (cyc n a len).getLast? = some ((a + len - 1) % n) := by
 cases len with
 | zero => contradiction
 | succ m =>
  simp only [cyc, _L94, _L47, _L58, _L69]
  rw [List.getLast?_append_of_ne_nil _ (by simp)]
  simp
theorem _d55 {n a len : ℕ} (h0 : 0 < len) :
 (cyc n a len).dropLast = cyc n a (len - 1) := by
 cases len with
 | zero => contradiction
 | succ m =>
  simp [cyc, _L94]
theorem _d56 {n a len : ℕ} (h0 : 0 < len) :
 (cyc n a len).tail = cyc n (a + 1) (len - 1) := by
 cases len with
 | zero => contradiction
 | succ m =>
  simp only [cyc, List.range_succ_eq_map, _L58, List.tail_cons, _L110]
  apply _L135
  intro t _; simp only [Function.comp_def]
  congr 1
  omega
def _d57 (n z : ℕ) : ℕ :=
 if z < n then (n + 2 - z) % n else z
theorem _d58 {n z : ℕ} (hn : 1 ≤ n) (hz : z < n) : _d57 n z < n := by
 simp only [_d57, hz, ↓reduceIte]
 exact _L80 _ hn
theorem _d59 {n z : ℕ} (hz : n ≤ z) : _d57 n z = z := by
 have h0 : ¬ z < n := Nat.not_lt.mpr hz; simp [_d57, h0]
theorem _d60 {n : ℕ} (hn : 3 ≤ n) (z : ℕ) : _d57 n (_d57 n z) = z := by
 by_cases hz : z < n
 · have hlt := _d58 (by omega) hz
   dsimp only [_d57] at hlt ⊢; rw [if_pos hz] at hlt ⊢; rw [if_pos hlt]
   by_cases hz2 : z ≤ 2
   · have h0 : (n + 2 - z) % n = 2 - z := by
      rw [_d48 (by omega : n ≤ n + 2 - z)]
      have : n + 2 - z - n = 2 - z := by omega
      rw [this]
      exact _L19 (by omega)
     rw [h0]
     rw [_d48 (by omega : n ≤ n + 2 - (2 - z))]
     have heq : n + 2 - (2 - z) - n = z := by omega
     rw [heq]
     exact _L19 hz
   · have h0 : (n + 2 - z) % n = n + 2 - z := _L19 (by omega)
     rw [h0]
     have heq : n + 2 - (n + 2 - z) = z := by omega
     rw [heq]
     exact _L19 hz
 · have hge : n ≤ z := Nat.not_lt.mp hz
   rw [_d59 hge, _d59 hge]
theorem _d61 {n : ℕ} (hn : 3 ≤ n) : Function.Injective (_d57 n) :=
 Function.Involutive.injective (_d60 hn)
theorem _d62 {n a len : ℕ} (hn : 1 ≤ n) (_hlen_pos : 0 < len) (h5 : len ≤ n) :
 (cyc n a len).reverse.map (_d57 n) = cyc n (2 * n + 2 - (a + len - 1) % n) len := by
 apply _L81
 · simp [cyc]
 · intro t ht1 ht2
   simp only [_d49] at ht2
   rw [_L32, _L137]
   simp only [cyc, _L32, _L114, _L41, List.length_range]
   have h3 : len - 1 - t < len := by omega
   have h4 : (a + (len - 1 - t)) % n < n := _L80 _ hn; simp only [_d57]; rw [if_pos h4]; let b := a + (len - 1 - t)
   have h0 : a + len - 1 = b + t := by
    dsimp [b]; omega
   rw [h0]
   have htn : t < n := lt_of_lt_of_le ht2 h5; have hbm : b % n < n := _L80 _ hn
   have hbt : (b + t) % n = (b % n + t) % n := by rw [_L45, _L19 htn]
   change (n + 2 - b % n) % n = (2 * n + 2 - (b + t) % n + t) % n; rw [hbt]
   by_cases h1 : b % n + t < n
   · rw [_L19 h1]
     have heq : 2 * n + 2 - (b % n + t) + t = n + (n + 2 - b % n) := by omega
     rw [heq, _L45 n (n + 2 - b % n) n, _L48, _L46, _L53]
   · have h6 : (b % n + t) % n = b % n + t - n := by
      rw [_d48 (by omega : n ≤ b % n + t)]
      exact _L19 (by omega)
     rw [h6]
     have heq : 2 * n + 2 - (b % n + t - n) + t = 2 * n + (n + 2 - b % n) := by omega
     have h2n : (2 * n) % n = 0 := by rw [Nat.mul_mod, _L48, Nat.mul_zero, Nat.zero_mod]
     rw [heq, _L45 (2 * n) (n + 2 - b % n) n, h2n, _L46, _L53]
def miss (n i : ℕ) : ℕ :=
 (2 * n + 2 - i) % n
theorem _d63 {n i : ℕ} (hn : 0 < n) : miss n i < n :=
 _L80 _ hn
theorem _d64 {n i : ℕ} (hn : 5 ≤ n) (hi : i ≤ n + 2) :
 _d57 n (miss n i) = miss n (n + 2 - i) := by
 have hm : miss n i < n := _d63 (by omega)
 rw [_d57, if_pos hm]
 dsimp only [miss]
 have h1 : (2 * n + 2 - i) % n =
  if i ≤ 2 then 2 - i
  else if i ≤ n + 2 then n + 2 - i
  else 0 := by
  by_cases h1a : i ≤ 2
  · rw [if_pos h1a]
    rw [_d48 (by omega : n ≤ 2 * n + 2 - i)]
    rw [_d48 (by omega : n ≤ 2 * n + 2 - i - n)]
    have heq : 2 * n + 2 - i - n - n = 2 - i := by omega
    rw [heq]
    exact _L19 (by omega)
  · rw [if_neg h1a, if_pos hi]
    rw [_d48 (by omega : n ≤ 2 * n + 2 - i)]
    have heq : 2 * n + 2 - i - n = n + 2 - i := by omega
    rw [heq]
    exact _L19 (by omega)
 rw [h1]
 by_cases h1a : i ≤ 2
 · rw [if_pos h1a]
   have h0 : n + 2 - (2 - i) = n + i := by omega
   have h2 : 2 * n + 2 - (n + 2 - i) = n + i := by omega
   rw [h0, h2]
 · rw [if_neg h1a, if_pos hi]
   have h0 : n + 2 - (n + 2 - i) = i := by omega
   have h2 : 2 * n + 2 - (n + 2 - i) = n + i := by omega
   rw [h0, h2, _L45, _L48, _L46, _L53]
def sig (n i : ℕ) : List ℕ :=
 if i ≤ 2 then cyc n 0 n
 else if i < n then cyc n (n + 3 - i) (n - 1)
 else cyc n 3 n
theorem _d65 {n i z : ℕ} (hn : 5 ≤ n) (hz : z ∈ sig n i) : z < n := by
 dsimp [sig] at hz
 split_ifs at hz <;> exact _d50 (by omega) hz
theorem _d66 {n i : ℕ} :
 (sig n i).length = if i ≤ 2 ∨ n ≤ i then n else n - 1 := by
 dsimp [sig]
 by_cases h1 : i ≤ 2
 · simp [h1]
 · by_cases h2 : i < n
   · simp [h1, h2]
   · have hle : n ≤ i := Nat.not_lt.mp h2
     simp [h1, h2, hle]
theorem _d67 {n i : ℕ} (hn : 5 ≤ n) : sig n i ≠ [] := by
 rw [← _L70, _d66]
 split_ifs <;> omega
theorem _d68 {n i : ℕ} (hn : 5 ≤ n) : (sig n i).Nodup := by
 dsimp [sig]
 split_ifs <;> exact _d52 (by omega) (by omega)
theorem _d69 {n i z : ℕ} (hn : 5 ≤ n) (hi : i ≤ 2 ∨ n ≤ i) (hz : z < n) :
 z ∈ sig n i := by
 dsimp [sig]
 rcases hi with h | h
 · rw [if_pos h, _d51 (by omega) (le_refl _)]
   refine ⟨hz, _L80 _ (by omega)⟩
 · have h1 : ¬ i ≤ 2 := by omega
   have h2 : ¬ i < n := by omega
   rw [if_neg h1, if_neg h2, _d51 (by omega) (le_refl _)]
   refine ⟨hz, _L80 _ (by omega)⟩
theorem _d70 {n i z : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i < n) :
 z ∈ sig n i ↔ z < n ∧ z ≠ miss n i := by
 have h6 : ¬ i ≤ 2 := by omega
 dsimp [sig]
 rw [if_neg h6, if_pos hi, _d51 (by omega) (by omega)]
 by_cases hi3 : i = 3
 · subst hi3
   have h5 : (n + 3 - 3) % n = 0 := by
    have : n + 3 - 3 = n := by omega
    rw [this, _L48]
   have h0 : miss n 3 = n - 1 := by
    dsimp [miss]
    rw [_d48 (by omega : n ≤ 2 * n + 2 - 3)]
    have : 2 * n + 2 - 3 - n = n - 1 := by omega
    rw [this]
    exact _L19 (by omega)
   rw [h5, h0]
   constructor
   · rintro ⟨hz, ht⟩
     rw [Nat.sub_zero, _L45, _L48, _L46, _L53,
      _L19 hz] at ht
     exact ⟨hz, by omega⟩
   · rintro ⟨hz, hne⟩
     refine ⟨hz, ?_⟩
     rw [Nat.sub_zero, _L45, _L48, _L46, _L53,
      _L19 hz]
     omega
 · have h4 : 4 ≤ i := by omega
   have ham : (n + 3 - i) % n = n + 3 - i := _L19 (by omega)
   have h2 : miss n i = n + 2 - i := by
    dsimp [miss]
    rw [_d48 (by omega : n ≤ 2 * n + 2 - i)]
    have heq' : 2 * n + 2 - i - n = n + 2 - i := by omega
    rw [heq']
    exact _L19 (by omega)
   rw [ham, h2]
   constructor
   · rintro ⟨hz, ht⟩
     refine ⟨hz, ?_⟩
     intro heq; subst heq
     have h7 : n + (n + 2 - i) - (n + 3 - i) = n - 1 := by omega
     rw [h7, _L19 (by omega)] at ht
     omega
   · rintro ⟨hz, hne⟩
     refine ⟨hz, ?_⟩
     have hlt : (n + z - (n + 3 - i)) % n < n := _L80 _ (by omega)
     suffices hne' : (n + z - (n + 3 - i)) % n ≠ n - 1 by omega
     intro heq; apply hne
     by_cases hge : n + 3 - i ≤ z
     · have h1 : n + z - (n + 3 - i) = n + (z - (n + 3 - i)) := by omega
       rw [h1, _L45, _L48, _L46, _L53,
        _L19 (by omega)] at heq
       omega
     · have h1 : (n + z - (n + 3 - i)) % n = n + z - (n + 3 - i) := _L19 (by omega)
       rw [h1] at heq
       omega
theorem _d71? {n i : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n) :
 (sig n i).head? = some (miss n (i - 1)) := by
 dsimp [sig]
 have h0 : ¬ i ≤ 2 := by omega
 rw [if_neg h0]
 by_cases hlt : i < n
 · rw [if_pos hlt, _d53? (by omega)]
   congr 1
   dsimp [miss]
   have : 2 * n + 2 - (i - 1) = n + (n + 3 - i) := by omega
   rw [this, _L45, _L48, _L46, _L53]
 · have h1 : i = n := by omega
   rw [h1, if_neg (_L100 n), _d53? (by omega)]
   congr 1
   dsimp [miss]
   have : 2 * n + 2 - (n - 1) = n + 3 := by omega
   rw [this, _L45, _L48, _L46, _L53]
theorem _d72? {n i : ℕ} (hn : 5 ≤ n) (h2 : 2 ≤ i) (hi : i ≤ n - 1) :
 (sig n i).getLast? = some (miss n (i + 1)) := by
 dsimp [sig]
 by_cases hi2 : i = 2
 · subst hi2
   rw [if_pos (le_refl _), _d54? (by omega)]
   congr 1
   dsimp [miss]
   have h1 : 0 + n - 1 = n - 1 := by omega
   have h2' : 2 * n + 2 - (2 + 1) = n + (n - 1) := by omega
   rw [h1, h2', _L45, _L48, _L46, _L53]
 · have h0 : ¬ i ≤ 2 := by omega
   have hlt : i < n := by omega
   rw [if_neg h0, if_pos hlt, _d54? (by omega)]
   congr 1
   dsimp [miss]
   have h1 : n + 3 - i + (n - 1) - 1 = 2 * n + 2 - (i + 1) := by omega
   rw [h1]
theorem _d73? {n i : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n - 1) :
 ((sig n i).dropLast).getLast? = some (miss n (i + 2)) := by
 have h0 : ¬ i ≤ 2 := by omega
 have hlt : i < n := by omega
 dsimp [sig]
 rw [if_neg h0, if_pos hlt, _d55 (by omega), _d54? (by omega)]
 congr 1
 dsimp [miss]
 have h1 : n + 3 - i + (n - 1 - 1) - 1 = 2 * n + 2 - (i + 2) := by omega
 rw [h1]
theorem _d74? {n i : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n - 1) :
 ((sig n i).tail).head? = some (miss n (i - 2)) := by
 have h0 : ¬ i ≤ 2 := by omega
 have hlt : i < n := by omega
 dsimp [sig]
 rw [if_neg h0, if_pos hlt, _d56 (by omega), _d53? (by omega)]
 congr 1
 dsimp [miss]
 have h1 : 2 * n + 2 - (i - 2) = n + (n + 3 - i + 1) := by omega
 rw [h1, _L45 (n) (n + 3 - i + 1) n, _L48, _L46, _L53]
theorem _d75 {n i : ℕ} (hn : 5 ≤ n) (h1 : 1 ≤ i) (hi : i ≤ n + 1) :
 (sig n i).reverse.map (_d57 n) = sig n (n + 2 - i) := by
 dsimp [sig]
 by_cases hi2 : i ≤ 2
 · rw [if_pos hi2]
   have h3 : ¬ n + 2 - i ≤ 2 := by omega
   have h0 : ¬ n + 2 - i < n := by omega
   rw [if_neg h3, if_neg h0, _d62 (by omega) (by omega) (le_refl _)]
   have h5 : (0 + n - 1) % n = n - 1 := by
    have : 0 + n - 1 = n - 1 := by omega
    rw [this, _L19 (by omega)]
   rw [h5]
   have heq : 2 * n + 2 - (n - 1) = n + 3 := by omega
   rw [heq]
   apply _L81
   · simp
   · intro t ht1 ht2
     simp only [cyc, _L32, _L114]
     have : n + 3 + t = n + (3 + t) := by omega
     rw [this, _L45, _L48, _L46, _L53]
 · by_cases hlt : i < n
   · rw [if_neg hi2, if_pos hlt]
     have hnot2' : ¬ n + 2 - i ≤ 2 := by omega
     have hlt' : n + 2 - i < n := by omega
     rw [if_neg hnot2', if_pos hlt', _d62 (by omega) (by omega) (by omega)]
     have h1' : n + 3 - i + (n - 1) - 1 = 2 * n + 1 - i := by omega
     rw [h1']
     have h5 : (2 * n + 1 - i) % n = n + 1 - i := by
      rw [_d48 (by omega : n ≤ 2 * n + 1 - i)]
      have : 2 * n + 1 - i - n = n + 1 - i := by omega
      rw [this]
      exact _L19 (by omega)
     rw [h5]
     have heq : 2 * n + 2 - (n + 1 - i) = n + i + 1 := by omega
     have h4 : n + 3 - (n + 2 - i) = i + 1 := by omega
     rw [heq, h4]
     apply _L81
     · simp
     · intro t ht1 ht2
       simp only [cyc, _L32, _L114]
       have : n + i + 1 + t = n + (i + 1 + t) := by omega
       rw [this, _L45, _L48, _L46, _L53]
   · rw [if_neg hi2, if_neg hlt]
     have hi2' : n + 2 - i ≤ 2 := by omega
     rw [if_pos hi2', _d62 (by omega) (by omega) (le_refl _)]
     have h1' : 3 + n - 1 = n + 2 := by omega
     rw [h1']
     have h5 : (n + 2) % n = 2 := by
      rw [_d48 (by omega : n ≤ n + 2)]
      have : n + 2 - n = 2 := by omega
      rw [this]
      exact _L19 (by omega)
     rw [h5]
     have heq : 2 * n + 2 - 2 = 2 * n := by omega
     rw [heq]
     apply _L81
     · simp
     · intro t ht1 ht2
       simp only [cyc, _L32, _L114]
       rw [_L46, _L45]
       have h2n : (2 * n) % n = 0 := by rw [Nat.mul_mod, _L48, Nat.mul_zero, Nat.zero_mod]
       rw [h2n, _L46, _L53]
theorem _d76 {n i : ℕ} (hn : 5 ≤ n) (h1 : 1 ≤ i) (hi : i ≤ n) :
 ∀ a < n, a ∈ (sig n i).getLast?.toList ++ sig n (i + 1) := by
 intro a ha; rw [_L8]
 by_cases hi1 : i = 1 ∨ n - 1 ≤ i
 · right
   apply _d69 hn _ ha
   omega
 · have h2 : 2 ≤ i := by omega
   have h3 : 3 ≤ i + 1 := by omega
   have h0 : i + 1 < n := by omega
   have hgl := _d72? hn h2 (by omega : i ≤ n - 1)
   by_cases heq : a = miss n (i + 1)
   · left
     rw [hgl]
     simp [heq]
   · right
     exact (_d70 hn h3 h0).mpr ⟨ha, heq⟩
theorem _d77 {n i : ℕ} (hn : 5 ≤ n) (_h1 : 1 ≤ i) (hi : i ≤ n) :
 ∀ a < n, a ∈ (sig n (i + 1)).head?.toList ++ sig n i := by
 intro a ha; rw [_L8]
 by_cases hi1 : i ≤ 2 ∨ i = n
 · right
   exact _d69 hn (by omega) ha
 · have h3 : 3 ≤ i := by omega
   have hlt : i < n := by omega
   have hhd := _d71? hn (by omega : 3 ≤ i + 1) (by omega : i + 1 ≤ n)
   by_cases heq : a = miss n i
   · left
     rw [hhd]
     simp [heq]
   · right
     exact (_d70 hn h3 hlt).mpr ⟨ha, heq⟩
def _d78 (k r : ℕ) : List ℕ :=
 let n := 3 * k - 1
 if r = 0 then [n] ++ sig n 1
 else if r = 1 then [n] ++ sig n 2 ++ [n]
 else if r = 2 * k - 1 then [n] ++ sig n n ++ [n]
 else if r = 2 * k then sig n (n + 1) ++ [n]
 else if r % 2 = 0 then
  let j := r / 2; let leftPart := if r = 2 then sig n 3 else (sig n (3 * j)).tail; let rightPart := if r = 2 * k - 2 then sig n (n - 1) else (sig n (3 * j + 1)).dropLast
  leftPart ++ [n] ++ rightPart
 else
  let j := (r + 1) / 2
  [miss n (3 * j - 1), n] ++ sig n (3 * j - 1) ++ [n, miss n (3 * j - 1)]
def _d79 (k : ℕ) : List (List ℕ) :=
 (List.range (2 * k + 1)).map (_d78 k)
def _d80 (k : ℕ) : List ℕ :=
 _d33 (3 * k) (_d79 k)
theorem _d81 {k r z : ℕ} (hk : 3 ≤ k) (hz : z ∈ _d78 k r) : z < 3 * k := by
 set n := 3 * k - 1
 have hn : 5 ≤ n := by omega
 dsimp only [_d78] at hz
 by_cases hr0 : r = 0
 · rw [if_pos hr0] at hz
   simp only [_L8, _L11] at hz
   rcases hz with rfl | hz
   · omega
   · exact lt_trans (_d65 hn hz) (by omega)
 · rw [if_neg hr0] at hz
   by_cases hr1 : r = 1
   · rw [if_pos hr1] at hz
     simp only [_L8, _L11] at hz
     rcases hz with (rfl | hz) | rfl
     · omega
     · exact lt_trans (_d65 hn hz) (by omega)
     · omega
   · rw [if_neg hr1] at hz
     by_cases h0 : r = 2 * k - 1
     · rw [if_pos h0] at hz
       simp only [_L8, _L11] at hz
       rcases hz with (rfl | hz) | rfl
       · omega
       · exact lt_trans (_d65 hn hz) (by omega)
       · omega
     · rw [if_neg h0] at hz
       by_cases h1 : r = 2 * k
       · rw [if_pos h1] at hz
         simp only [_L8, _L11] at hz
         rcases hz with hz | rfl
         · exact lt_trans (_d65 hn hz) (by omega)
         · omega
       · rw [if_neg h1] at hz
         by_cases hev : r % 2 = 0
         · rw [if_pos hev] at hz
           simp only [_L8, _L11] at hz
           rcases hz with (hz | rfl) | hz
           · by_cases hr2 : r = 2
             · rw [if_pos hr2] at hz; exact lt_trans (_d65 hn hz) (by omega)
             · rw [if_neg hr2] at hz; exact lt_trans (_d65 hn (List.mem_of_mem_tail hz)) (by omega)
           · omega
           · by_cases h2 : r = 2 * k - 2
             · rw [if_pos h2] at hz; exact lt_trans (_d65 hn hz) (by omega)
             · rw [if_neg h2] at hz; exact lt_trans (_d65 hn (List.mem_of_mem_dropLast hz)) (by omega)
         · rw [if_neg hev] at hz
           simp only [_L8, _L3, _L138, or_false] at hz
           rcases hz with ((rfl | rfl) | hz) | rfl | rfl
           · exact lt_trans (_d63 (by omega)) (by omega)
           · omega
           · exact lt_trans (_d65 hn hz) (by omega)
           · omega
           · exact lt_trans (_d63 (by omega)) (by omega)
theorem _d82 {k : ℕ} (hk : 3 ≤ k) : ∀ s ∈ _d79 k, 3 * k ∉ s := by
 intro s hs hmem
 rcases _L50.mp hs with ⟨r, _, rfl⟩
 exact (_L100 (3 * k)) (_d81 hk hmem)
theorem _d83 {k z : ℕ} (hk : 3 ≤ k) (hz : z ∈ _d80 k) : z < 3 * k + 1 := by
 dsimp [_d80] at hz
 have hge : 2 ≤ (_d79 k).length := by
  simp [_d79]
  omega
 rw [_d37 (3 * k) (_d79 k) hge] at hz
 rcases hz with rfl | ⟨s, hs, hzs⟩
 · omega
 · rcases _L50.mp hs with ⟨r, _, rfl⟩
   exact lt_trans (_d81 hk hzs) (by omega)
private theorem _d84 {α : Type*} (f : α → α) (l : List α) :
 l.tail.reverse.map f = (l.reverse.map f).dropLast := by
 cases l with
 | nil => simp
 | cons a t => simp
private theorem _d85 {α : Type*} (f : α → α) (l : List α) :
 l.dropLast.reverse.map f = (l.reverse.map f).tail := by
 cases l using List.reverseRecOn with
 | nil => simp
 | append_singleton l a => simp
theorem _d86 {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ 2 * k) :
 (_d78 k r).reverse.map (_d57 (3 * k - 1)) = _d78 k (2 * k - r) := by
 set n := 3 * k - 1
 have h3 : 3 * k - 1 = n := rfl
 have hn : 5 ≤ n := by omega
 have h6 : _d57 n n = n := _d59 (le_refl n); simp only [_d78, h3]
 by_cases hr0 : r = 0
 · subst hr0
   have h8 : ¬ 2 * k = 0 := by omega
   have h9 : ¬ 2 * k = 1 := by omega
   have h4 : ¬ 2 * k = 2 * k - 1 := by omega
   simp only [Nat.sub_zero, ↓reduceIte, h8, h9, h4, _L28,
    _L62, _L47, _L58, _L69, h6]
   rw [_d75 hn (by omega) (by omega), show n + 2 - 1 = n + 1 by omega]
 · by_cases hr1 : r = 1
   · subst hr1
     have h0 : ¬ 2 * k - 1 = 0 := by omega
     have h1 : ¬ 2 * k - 1 = 1 := by omega
     simp only [hr0, ↓reduceIte, h0, h1, _L27, _L62, _L77,
      _L23, _L47, _L58, _L69, h6, _L0]
     rw [_d75 hn (by omega) (by omega), show n + 2 - 2 = n by omega]
   · by_cases h7 : r = 2 * k - 1
     · subst h7
       have h14 : 2 * k - (2 * k - 1) = 1 := by omega
       rw [if_neg hr0, if_neg hr1, if_pos rfl, h14]
       have h10 : ¬ (1 : ℕ) = 0 := by omega
       rw [if_neg h10, if_pos rfl]
       simp only [_L27, _L62, _L77, _L23,
        _L47, _L58, _L69, h6, _L0]
       rw [_d75 hn (by omega) (by omega), show n + 2 - n = 2 by omega]
     · by_cases h11 : r = 2 * k
       · subst h11
         have h14 : 2 * k - 2 * k = 0 := by omega
         rw [if_neg hr0, if_neg hr1, if_neg h7, if_pos rfl, h14, if_pos rfl]
         simp only [_L27, _L62, _L77, _L23,
          _L47, _L58, _L69, h6]
         rw [_d75 hn (by omega) (by omega), show n + 2 - (n + 1) = 1 by omega]
       · have h0' : ¬ 2 * k - r = 0 := by omega
         have h1' : ¬ 2 * k - r = 1 := by omega
         have h2k1' : ¬ 2 * k - r = 2 * k - 1 := by omega
         have h2k' : ¬ 2 * k - r = 2 * k := by omega
         rw [if_neg hr0, if_neg hr1, if_neg h7, if_neg h11,
          if_neg h0', if_neg h1', if_neg h2k1', if_neg h2k']
         by_cases hev : r % 2 = 0
         · have hev' : (2 * k - r) % 2 = 0 := by omega
           rw [if_pos hev, if_pos hev']
           simp only [_L27, _L62, _L77, _L23,
            _L47, _L58, _L69, h6, _L0]
           have hL : (if r = 2 * k - 2 then sig n (n - 1) else (sig n (3 * (r / 2) + 1)).dropLast).reverse.map (_d57 n) =
            if 2 * k - r = 2 then sig n 3 else (sig n (3 * ((2 * k - r) / 2))).tail := by
            by_cases h12 : r = 2 * k - 2
            · have hr2' : 2 * k - r = 2 := by omega
              rw [if_pos h12, if_pos hr2', _d75 hn (by omega) (by omega),
               show n + 2 - (n - 1) = 3 by omega]
            · have hr2' : ¬ 2 * k - r = 2 := by omega
              rw [if_neg h12, if_neg hr2', _d85,
               _d75 hn (by omega) (by omega),
               show n + 2 - (3 * (r / 2) + 1) = 3 * ((2 * k - r) / 2) by omega]
           have hR : (if r = 2 then sig n 3 else (sig n (3 * (r / 2))).tail).reverse.map (_d57 n) =
            if 2 * k - r = 2 * k - 2 then sig n (n - 1) else (sig n (3 * ((2 * k - r) / 2) + 1)).dropLast := by
            by_cases hr2 : r = 2
            · have hr2m' : 2 * k - r = 2 * k - 2 := by omega
              rw [if_pos hr2, if_pos hr2m', _d75 hn (by omega) (by omega),
               show n + 2 - 3 = n - 1 by omega]
            · have hr2m' : ¬ 2 * k - r = 2 * k - 2 := by omega
              rw [if_neg hr2, if_neg hr2m', _d84,
               _d75 hn (by omega) (by omega),
               show n + 2 - 3 * (r / 2) = 3 * ((2 * k - r) / 2) + 1 by omega]
           rw [hL, hR]
         · have hev' : ¬ (2 * k - r) % 2 = 0 := by omega
           rw [if_neg hev, if_neg hev']
           simp only [_L27, _L62, _L77, _L23,
            _L47, _L58, _L69, h6, _L0]
           set j := (r + 1) / 2
           set j' := (2 * k - r + 1) / 2
           have h5 : n + 2 - (3 * j - 1) = 3 * j' - 1 := by omega
           have hpm : _d57 n (miss n (3 * j - 1)) = miss n (3 * j' - 1) := by rw [_d64 hn (by omega), h5]
           have h13 : (sig n (3 * j - 1)).reverse.map (_d57 n) = sig n (3 * j' - 1) := by rw [_d75 hn (by omega) (by omega), h5]
           rw [hpm, h13]
           simp
theorem _d87 {k : ℕ} (hk : 3 ≤ k) :
 (_d80 k).reverse.map (_d57 (3 * k - 1)) = _d80 k := by
 dsimp [_d80]
 have h0 : _d57 (3 * k - 1) (3 * k) = 3 * k := _d59 (by omega)
 rw [_d40 (3 * k) (_d57 (3 * k - 1)) h0 (_d79 k)]
 congr 1
 apply _L81
 · simp [_d79]
 · intro r hr1 hr2
   simp only [_d79, _L41, List.length_range, _L71] at hr1 hr2
   rw [_L32, _L137]
   simp only [_d79, _L32, _L114, _L41, List.length_range]
   rw [_d86 hk (by omega)]
   congr 1
   omega
private theorem _d88 {k r : ℕ} (hk : 3 ≤ k) (hr : r ≤ 2 * k) :
 (_d78 k r).length =
  if r = 0 ∨ r = 2 * k then (3 * k - 1) + 1
  else if r = 1 ∨ r = 2 * k - 1 then (3 * k - 1) + 2
  else if r = 2 ∨ r = 2 * k - 2 then 2 * (3 * k - 1) - 2
  else if r % 2 = 0 then 2 * (3 * k - 1) - 3
  else (3 * k - 1) + 3 := by
 set n := 3 * k - 1
 have h3 : 3 * k - 1 = n := rfl
 have hn : 5 ≤ n := by omega
 simp only [_d78, h3]
 by_cases hr0 : r = 0
 · subst hr0; simp [_d66]
 · by_cases hr1 : r = 1
   · subst hr1
     have h0 : ¬ (1 : ℕ) = 2 * k := by omega
     simp [_d66, h0]
   · by_cases h8 : r = 2 * k - 1
     · subst h8
       conv_lhs => rw [if_neg hr0, if_neg hr1, if_pos rfl]
       conv_rhs => rw [if_neg (by omega), if_pos (Or.inr rfl)]
       simp only [_L5, _L15, _d66]
       split_ifs <;> omega
     · by_cases h10 : r = 2 * k
       · subst h10
         conv_lhs => rw [if_neg hr0, if_neg hr1, if_neg h8, if_pos rfl]
         conv_rhs => rw [if_pos (Or.inr rfl)]
         simp only [_L5, _L15, _d66]
         split_ifs <;> omega
       · conv_lhs => rw [if_neg hr0, if_neg hr1, if_neg h8, if_neg h10]
         conv_rhs => rw [if_neg (by omega), if_neg (by omega)]
         by_cases hev : r % 2 = 0
         · conv_lhs => rw [if_pos hev]
           have h4 : 2 ≤ r := by omega
           have h9 : r ≤ 2 * k - 2 := by omega
           have h7 : 3 ≤ 3 * (r / 2) ∧ 3 * (r / 2) < n := by omega
           have h1 : 3 ≤ 3 * (r / 2) + 1 ∧ 3 * (r / 2) + 1 < n := by omega
           have h5 : (if r = 2 then sig n 3 else (sig n (3 * (r / 2))).tail).length =
            if r = 2 then n - 1 else n - 2 := by
            by_cases hr2 : r = 2
            · rw [if_pos hr2, if_pos hr2, _d66, if_neg (by omega)]
            · rw [if_neg hr2, if_neg hr2, List.length_tail, _d66, if_neg (by omega)]
              omega
           have h6 : (if r = 2 * k - 2 then sig n (n - 1) else (sig n (3 * (r / 2) + 1)).dropLast).length =
            if r = 2 * k - 2 then n - 1 else n - 2 := by
            by_cases h11 : r = 2 * k - 2
            · rw [if_pos h11, if_pos h11, _d66, if_neg (by omega)]
            · rw [if_neg h11, if_neg h11, _L124, _d66, if_neg (by omega)]
              omega
           rw [_L5, _L5, _L15, h5, h6]
           by_cases hr2 : r = 2
           · have h2m : ¬ r = 2 * k - 2 := by omega
             rw [if_pos hr2, if_neg h2m, if_pos (Or.inl hr2)]
             omega
           · by_cases h11 : r = 2 * k - 2
             · rw [if_neg hr2, if_pos h11, if_pos (Or.inr h11)]
               omega
             · rw [if_neg hr2, if_neg h11, if_neg (by omega), if_pos hev]
               omega
         · conv_lhs => rw [if_neg hev]
           conv_rhs => rw [if_neg (by omega), if_neg hev]
           simp only [_L5, _L34, _L78]
           have h7 : 3 ≤ 3 * ((r + 1) / 2) - 1 ∧ 3 * ((r + 1) / 2) - 1 < n := by omega
           rw [_d66, if_neg (by omega)]
           omega
private theorem _d89 (E O : ℕ) (a b : ℕ) (hab : a ≤ b) :
 ∑ r ∈ Finset.Ico (2 * a + 3) (2 * b + 3), (if r % 2 = 0 then E else O) = (b - a) * (E + O) := by
 induction b with
 | zero =>
  have ha : a = 0 := by omega
  subst ha
  simp
 | succ b ih =>
  by_cases h0 : a ≤ b
  · have hle : 2 * a + 3 ≤ 2 * b + 3 := by omega
    have h1 : 2 * (b + 1) + 3 = (2 * b + 3) + 1 + 1 := by omega
    rw [h1, _L105 (by omega), _L105 hle]
    have he1 : (2 * b + 3 + 1) % 2 = 0 := by omega
    have ho1 : ¬ (2 * b + 3) % 2 = 0 := by omega
    rw [if_pos he1, if_neg ho1, ih h0]
    have h2 : b + 1 - a = (b - a) + 1 := by omega
    rw [h2]
    ring
  · have ha : a = b + 1 := by omega
    subst ha
    simp
private theorem _d90 (f : ℕ → ℕ) (m : ℕ) :
 (List.map f (List.range m)).sum = ∑ r ∈ Finset.range m, f r := by
 induction m with
 | zero => simp
 | succ m ih =>
  rw [_L94, _L47, List.sum_append, _L58, _L69,
   List.sum_cons, List.sum_nil, ih, Finset.sum_range_succ]
  simp
theorem _d91 {k : ℕ} (hk : 3 ≤ k) :
 (_d80 k).length = 9 * k ^ 2 - k + 5 := by
 set n := 3 * k - 1
 have hn : 5 ≤ n := by omega
 dsimp [_d80]
 have hne : _d79 k ≠ [] := by simp [_d79]
 rw [_d41 (3 * k) (_d79 k) hne]
 simp only [_d79, _L110, _L41, List.length_range, Nat.add_sub_cancel]
 rw [_d90 (List.length ∘ _d78 k) (2 * k + 1)]
 simp only [Function.comp_def]
 have h5 : ∑ r ∈ Finset.range (2 * k + 1), (_d78 k r).length =
  (_d78 k 0).length + (_d78 k 1).length + (_d78 k 2).length +
  (∑ r ∈ Finset.Ico 3 (2 * k - 3), (_d78 k r).length) +
  (_d78 k (2 * k - 3)).length + (_d78 k (2 * k - 2)).length +
  (_d78 k (2 * k - 1)).length + (_d78 k (2 * k)).length := by
  rw [_L159, ← _L160 _ (by omega : 0 ≤ 2 * k - 2) (by omega : 2 * k - 2 ≤ 2 * k + 1)]
  rw [← _L160 _ (by omega : 0 ≤ 3) (by omega : 3 ≤ 2 * k - 2)]
  have h03 : ∑ r ∈ Finset.Ico 0 3, (_d78 k r).length =
   (_d78 k 0).length + (_d78 k 1).length + (_d78 k 2).length := by
   rw [← _L159]
   simp [Finset.sum_range_succ, _L106]
  have h8 : ∑ r ∈ Finset.Ico 3 (2 * k - 2), (_d78 k r).length =
   (∑ r ∈ Finset.Ico 3 (2 * k - 3), (_d78 k r).length) + (_d78 k (2 * k - 3)).length := by
   have h6 : 2 * k - 2 = (2 * k - 3) + 1 := by omega
   rw [h6, _L105 (by omega)]
  have h9 : ∑ r ∈ Finset.Ico (2 * k - 2) (2 * k + 1), (_d78 k r).length =
   (_d78 k (2 * k - 2)).length + (_d78 k (2 * k - 1)).length + (_d78 k (2 * k)).length := by
   have h1 : 2 * k + 1 = (2 * k) + 1 := rfl
   have h2 : 2 * k = (2 * k - 1) + 1 := by omega
   have h3 : 2 * k - 1 = (2 * k - 2) + 1 := by omega
   rw [h1, _L105 (by omega), h2, _L105 (by omega),
    h3, _L105 (by omega)]
   simp [_L106]
  rw [h03, h8, h9]
  omega
 rw [h5]
 have h0 : (_d78 k 0).length = n + 1 := by rw [_d88 hk (by omega), if_pos (Or.inl rfl)]
 have h1 : (_d78 k 1).length = n + 2 := by rw [_d88 hk (by omega), if_neg (by omega), if_pos (Or.inl rfl)]
 have h2 : (_d78 k 2).length = 2 * n - 2 := by rw [_d88 hk (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inl rfl)]
 have h3m : (_d78 k (2 * k - 3)).length = n + 3 := by
  rw [_d88 hk (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
   if_neg (by omega)]
 have h2m : (_d78 k (2 * k - 2)).length = 2 * n - 2 := by rw [_d88 hk (by omega), if_neg (by omega), if_neg (by omega), if_pos (Or.inr rfl)]
 have h1m : (_d78 k (2 * k - 1)).length = n + 2 := by rw [_d88 hk (by omega), if_neg (by omega), if_pos (Or.inr rfl)]
 have h0m : (_d78 k (2 * k)).length = n + 1 := by rw [_d88 hk (by omega), if_pos (Or.inr rfl)]
 have h7 : ∑ r ∈ Finset.Ico 3 (2 * k - 3), (_d78 k r).length = (k - 3) * (3 * n) := by
  have h4 : ∑ r ∈ Finset.Ico 3 (2 * k - 3), (_d78 k r).length =
   ∑ r ∈ Finset.Ico 3 (2 * k - 3), (if r % 2 = 0 then 2 * n - 3 else n + 3) := by
   apply _L89 rfl
   intro r hr; rw [Finset.mem_Ico] at hr
   rw [_d88 hk (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  rw [h4]
  have hlo : (3 : ℕ) = 2 * 0 + 3 := rfl
  have hhi : 2 * k - 3 = 2 * (k - 3) + 3 := by omega
  rw [hlo, hhi, _d89 (2 * n - 3) (n + 3) 0 (k - 3) (by omega), Nat.sub_zero]
  congr 1
  omega
 rw [h0, h1, h2, h7, h3m, h2m, h1m, h0m]
 zify [show 1 ≤ k by omega, show 3 ≤ k by omega, show 1 ≤ 3 * k by omega,
  show 2 ≤ 2 * n by omega, show 3 ≤ 2 * n by omega, show 9 * k ^ 2 ≥ k by nlinarith]
 have hnz : (n : ℤ) = 3 * k - 1 := by omega
 rw [hnz]
 ring
private theorem _d92 (x : ℕ) (segs : List (List ℕ)) :
 _d33 x (segs ++ [[]]) = segs.flatMap (fun s => s ++ [x]) := by
 induction segs with
 | nil => simp
 | cons s rest ih =>
  cases rest with
  | nil => simp
  | cons t rest' =>
   rw [_L31, _L31, _d36, ← _L31, ih]
   simp [_L0]
theorem _d93 (x : ℕ) (segs : List (List ℕ)) :
 _d46 x segs = x :: segs.flatMap (fun s => s ++ [x]) := by
 dsimp [_d46]
 cases segs with
 | nil => simp
 | cons s rest =>
  rw [_L31, _d36, _L23, ← _L31,
   _d92]
  simp
private theorem _d94 {n i : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n - 1) :
 (sig n i).dropLast ++ [miss n (i + 1)] = sig n i := by
 have hne : sig n i ≠ [] := _d67 hn
 have hgl := _d72? hn (by omega) hi
 have h0 := _L68 hne
 have heq : (sig n i).getLast hne = miss n (i + 1) :=
  Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hgl)
 rwa [heq] at h0
private theorem _d95 {n i : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n) :
 miss n (i - 1) :: (sig n i).tail = sig n i := by
 have hhd := _d71? hn h3 hi
 cases h : sig n i with
 | nil => exact False.elim (_d67 hn h)
 | cons a t =>
  rw [h] at hhd
  simp only [List.head?_cons, Option.some.injEq] at hhd
  subst hhd; rfl
private theorem _d96 (s a b : ℕ) :
 List.range' s (a + b) = List.range' s a ++ List.range' (s + a) b := by
 induction a generalizing s with
 | zero => simp
 | succ a ih =>
  rw [Nat.add_right_comm, _L59, _L59, _L31,
   show s + (a + 1) = (s + 1) + a by omega, ih (s + 1)]
private theorem _d97 (m : ℕ) :
 List.range' 3 (2 * m) = (List.range' 2 m).flatMap (fun j => [2 * j - 1, 2 * j]) := by
 induction m with
 | zero => simp
 | succ m ih =>
  have h1 : 2 * (m + 1) = 2 * m + 2 := by omega
  rw [h1, _d96, ih, _d96 2 m 1, _L49]
  simp only [_L79, _L82, _L85, _L25]
  congr 1
  rw [_L59, _L79, show 3 + 2 * m = 2 * (2 + m) - 1 by omega,
   show 2 * (2 + m) - 1 + 1 = 2 * (2 + m) by omega]
private theorem _d98 (k : ℕ) (hk : 3 ≤ k) :
 List.range (2 * k + 1) =
  [0, 1, 2] ++ (List.range' 2 (k - 3)).flatMap (fun j => [2 * j - 1, 2 * j]) ++
  [2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k] := by
 rw [_L161, show 2 * k + 1 = 3 + (2 * (k - 3) + 4) by omega]
 rw [_d96 0 3, _d96 3 (2 * (k - 3)) 4, _d97]
 have h03 : List.range' 0 3 = [0, 1, 2] := rfl
 have h4 : List.range' (3 + 2 * (k - 3)) 4 = [2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k] := by
  rw [show 3 + 2 * (k - 3) = 2 * k - 3 by omega,
   _L59, _L59, _L59, _L79,
   show 2 * k - 3 + 1 = 2 * k - 2 by omega,
   show 2 * k - 2 + 1 = 2 * k - 1 by omega,
   show 2 * k - 1 + 1 = 2 * k by omega]
 rw [h03, h4]
 simp
private def _d99 (k a b : ℕ) : List (List ℕ) :=
 (List.range' a (b - a)).flatMap (fun j => [_d78 k (2 * j - 1), _d78 k (2 * j)])
private theorem _d100 {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) :
 _d78 k (2 * j - 1) =
  [miss (3 * k - 1) (3 * j - 1), 3 * k - 1] ++ sig (3 * k - 1) (3 * j - 1) ++
   [3 * k - 1, miss (3 * k - 1) (3 * j - 1)] := by
 dsimp only [_d78]
 have h0 : ¬ 2 * j - 1 = 0 := by omega
 have h1 : ¬ 2 * j - 1 = 1 := by omega
 have h3 : ¬ 2 * j - 1 = 2 * k - 1 := by omega
 have h2k : ¬ 2 * j - 1 = 2 * k := by omega
 have hev : ¬ (2 * j - 1) % 2 = 0 := by omega
 rw [if_neg h0, if_neg h1, if_neg h3, if_neg h2k, if_neg hev]
 rw [show (2 * j - 1 + 1) / 2 = j by omega]
private theorem _d101 {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 2) :
 _d78 k (2 * j) =
  (sig (3 * k - 1) (3 * j)).tail ++ [3 * k - 1] ++ (sig (3 * k - 1) (3 * j + 1)).dropLast := by
 dsimp only [_d78]
 have h0 : ¬ 2 * j = 0 := by omega
 have h1 : ¬ 2 * j = 1 := by omega
 have h3 : ¬ 2 * j = 2 * k - 1 := by omega
 have h2k : ¬ 2 * j = 2 * k := by omega
 have hev : (2 * j) % 2 = 0 := by omega
 have h2 : ¬ 2 * j = 2 := by omega
 have h2m : ¬ 2 * j = 2 * k - 2 := by omega
 rw [if_neg h0, if_neg h1, if_neg h3, if_neg h2k, if_pos hev, if_neg h2, if_neg h2m]
 rw [show (2 * j) / 2 = j by omega]
private theorem _d102 {k a b : ℕ} (hk : 3 ≤ k) (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ k - 1) :
 (sig (3 * k - 1) (3 * a - 2)).dropLast ++ (_d99 k a b).flatten =
  (List.range' (3 * a - 2) (3 * (b - a))).flatMap (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) ++
  (sig (3 * k - 1) (3 * b - 2)).dropLast := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h2 : 0 < n := by omega
 have h8 : ∃ d, b = a + d := ⟨b - a, by omega⟩
 rcases h8 with ⟨d, rfl⟩
 clear hab
 induction d with
 | zero => simp [_d99]
 | succ d ih =>
  have hbd : a + d ≤ k - 1 := by omega
  have ih' := ih hbd
  have h5 : a + (d + 1) - a = (a + d - a) + 1 := by omega
  dsimp [_d99]
  rw [h5, _d96 a (a + d - a) 1, _L49, _L111,
   ← _L0]
  change (sig n (3 * a - 2)).dropLast ++ (_d99 k a (a + d)).flatten ++ _ = _; rw [ih']
  simp only [Nat.add_sub_cancel_left, _L79, _L82, _L85,
   _L25, _L61, _L112]
  have h4 := _d100 hk (by omega : 2 ≤ a + d) (by omega : a + d ≤ k - 1)
  have h1 := _d101 hk (by omega : 2 ≤ a + d) (by omega : a + d ≤ k - 2)
  rw [← hn_eq] at h4 h1
  rw [h4, h1]
  have h6 : (sig n (3 * (a + d) - 2)).dropLast ++ [miss n (3 * (a + d) - 1)] =
   sig n (3 * (a + d) - 2) := by
   have := _d94 hn (by omega : 3 ≤ 3 * (a + d) - 2) (by omega : 3 * (a + d) - 2 ≤ n - 1)
   rwa [show 3 * (a + d) - 2 + 1 = 3 * (a + d) - 1 by omega] at this
  have h7 : miss n (3 * (a + d) - 1) :: (sig n (3 * (a + d))).tail =
   sig n (3 * (a + d)) :=
   _d95 hn (by omega : 3 ≤ 3 * (a + d)) (by omega : 3 * (a + d) ≤ n)
  have h0 :
   (List.range' (3 * a - 2) (3 * (d + 1))).flatMap (fun idx => sig n idx ++ [n]) =
   (List.range' (3 * a - 2) (3 * d)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * (a + d) - 2) ++ [n] ++ sig n (3 * (a + d) - 1) ++ [n] ++
     sig n (3 * (a + d)) ++ [n]) := by
   have h3 : 3 * (d + 1) = 3 * d + 3 := by omega
   rw [h3, _d96 (3 * a - 2) (3 * d) 3, _L49]
   congr 1
   rw [show 3 * a - 2 + 3 * d = 3 * (a + d) - 2 by omega]
   simp only [_L59, List.range'_zero, _L82, _L85,
    _L25]
   rw [show 3 * (a + d) - 2 + 1 = 3 * (a + d) - 1 by omega,
    show 3 * (a + d) - 1 + 1 = 3 * (a + d) by omega]
   simp [_L0]
  rw [h0, show 3 * (a + (d + 1)) - 2 = 3 * (a + d) + 1 by omega,
   ← h6, ← h7]
  simp [_L0]
private theorem _d103 (k : ℕ) (hk : 3 ≤ k) :
 (_d79 k).drop 2 =
  [_d78 k 2] ++ _d99 k 2 (k - 1) ++
   [_d78 k (2 * k - 3), _d78 k (2 * k - 2), _d78 k (2 * k - 1), _d78 k (2 * k)] := by
 dsimp [_d79, _d99]
 rw [_d98 k hk, show k - 1 - 2 = k - 3 by omega]
 simp [List.map_flatMap]
private theorem _d104 (k : ℕ) (hk : 3 ≤ k) :
 ((sig (3 * k - 1) (3 * k - 5)).dropLast ++
  (_d78 k (2 * k - 3) ++ (_d78 k (2 * k - 2) ++ (_d78 k (2 * k - 1) ++ _d78 k (2 * k))))) =
  let n := 3 * k - 1
  sig n (n - 4) ++ [n] ++ sig n (n - 3) ++ [n] ++ sig n (n - 2) ++ [n] ++ sig n (n - 1) ++ [n] ++
   sig n n ++ [n] ++ sig n (n + 1) ++ [n] := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h1 : 0 < n := by omega
 have h54 : 3 * k - 5 = n - 4 := by omega
 dsimp only; rw [h54]
 have h4 : 3 * (k - 1) = n - 2 := by omega
 have h3 := _d100 hk (by omega : 2 ≤ k - 1) (le_refl _)
 rw [← hn_eq, show 2 * (k - 1) - 1 = 2 * k - 3 by omega,
  show 3 * (k - 1) - 1 = n - 3 by omega] at h3
 have h0 : _d78 k (2 * k - 2) = (sig n (n - 2)).tail ++ [n] ++ sig n (n - 1) := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
   if_pos (by omega), if_neg (by omega), if_pos rfl,
   show (2 * k - 2) / 2 = k - 1 by omega, h4]
 have h6 : _d78 k (2 * k - 1) = [n] ++ sig n n ++ [n] := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
 have h2k : _d78 k (2 * k) = sig n (n + 1) ++ [n] := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
 rw [h3, h0, h6, h2k]
 have h7 := _d94 hn (by omega : 3 ≤ n - 4) (by omega : n - 4 ≤ n - 1)
 have h8 := _d95 hn (by omega : 3 ≤ n - 2) (by omega : n - 2 ≤ n)
 rw [show n - 4 + 1 = n - 3 by omega] at h7
 rw [show n - 2 - 1 = n - 3 by omega] at h8
 rw [← h7, ← h8]
 simp [_L0]
private theorem _d105 (k : ℕ) (hk : 3 ≤ k) :
 ((_d79 k).drop 2).flatten =
  (List.range' 3 (3 * k - 2)).flatMap (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) := by
 set n := 3 * k - 1 with hn_eq
 rw [_d103 k hk]
 simp only [_L111, _L61, _L112, _L25]
 have h2 : _d78 k 2 = sig n 3 ++ [n] ++ (sig n 4).dropLast := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
   if_pos (by omega), if_pos rfl, if_neg (by omega)]
 rw [h2]
 have hmt := _d102 hk (le_refl 2) (by omega : 2 ≤ k - 1) (le_refl _)
 rw [← hn_eq] at hmt
 simp only [show 3 * 2 - 2 = 4 by rfl, show 3 * (k - 1) - 2 = n - 4 by omega] at hmt
 have h4 := _d104 k hk; dsimp only at h4
 rw [← hn_eq, show 3 * k - 5 = n - 4 by omega] at h4
 have h0 :
  (List.range' 3 (3 * k - 2)).flatMap (fun idx => sig n idx ++ [n]) =
  (sig n 3 ++ [n]) ++ (List.range' 4 (3 * (k - 1 - 2))).flatMap (fun idx => sig n idx ++ [n]) ++
   (sig n (n - 4) ++ [n] ++ sig n (n - 3) ++ [n] ++ sig n (n - 2) ++ [n] ++ sig n (n - 1) ++ [n] ++
    sig n n ++ [n] ++ sig n (n + 1) ++ [n]) := by
  have h1 : 3 * k - 2 = 1 + (3 * (k - 1 - 2) + 6) := by omega
  rw [h1, _d96 3 1, _d96 4 (3 * (k - 1 - 2)) 6,
   _L49, _L49]
  have h31 : (List.range' 3 1).flatMap (fun idx => sig n idx ++ [n]) = sig n 3 ++ [n] := by simp
  have h5 : (List.range' (4 + 3 * (k - 1 - 2)) 6).flatMap (fun idx => sig n idx ++ [n]) =
   sig n (n - 4) ++ [n] ++ sig n (n - 3) ++ [n] ++ sig n (n - 2) ++ [n] ++ sig n (n - 1) ++ [n] ++
    sig n n ++ [n] ++ sig n (n + 1) ++ [n] := by
   rw [show 4 + 3 * (k - 1 - 2) = n - 4 by omega]
   simp only [_L59, List.range'_zero, _L82, _L85,
    _L25]
   rw [show n - 4 + 1 = n - 3 by omega, show n - 3 + 1 = n - 2 by omega,
    show n - 2 + 1 = n - 1 by omega, show n - 1 + 1 = n by omega]
   simp [_L0]
  rw [h31, h5]
  simp [_L0]
 rw [_L0 (sig n 3 ++ [n]) (sig n 4).dropLast (_d99 k 2 (k - 1)).flatten, hmt,
  _L0 (sig n 3 ++ [n])
   ((List.range' 4 (3 * (k - 1 - 2))).flatMap (fun idx => sig n idx ++ [n]) ++ (sig n (n - 4)).dropLast),
  _L0 ((List.range' 4 (3 * (k - 1 - 2))).flatMap (fun idx => sig n idx ++ [n]))
   (sig n (n - 4)).dropLast,
  h4, h0]
 simp [_L0]
private theorem _d106 (k : ℕ) (hk : 3 ≤ k) (segs : List (List ℕ))
 (h4 : segs = [sig (3 * k - 1) 2] ++ (List.range' 3 (3 * k - 2)).map (sig (3 * k - 1)) ∨
  segs = [sig (3 * k - 1) 1] ++ (List.range' 3 (3 * k - 2)).map (sig (3 * k - 1))) :
 Complete (Finset.range (3 * k)) (_d46 (3 * k - 1) segs) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h3 : 0 < n := by omega
 have hA : Finset.range (3 * k) = insert n (Finset.range n) := by rw [show 3 * k = n + 1 by omega, _L125]
 rw [hA]
 refine _d47 (by simp : n ∉ Finset.range n) ?_ ?_ ?_ ?_ ?_ ?_ ?_
 · rcases h4 with rfl | rfl <;>
   · simp only [_L5, _L15, _L41, _L74,
      Finset.card_range]
     omega
 · intro s hs
   rcases h4 with rfl | rfl <;>
   · simp only [_L8, _L11, _L50, _L101] at hs
     rcases hs with rfl | ⟨idx, _, rfl⟩ <;> exact _d67 hn
 · intro s hs hmem
   rcases h4 with rfl | rfl <;>
   · simp only [_L8, _L11, _L50, _L101] at hs
     rcases hs with rfl | ⟨idx, _, rfl⟩ <;> exact (_L100 n) (_d65 hn hmem)
 · intro s hs a ha
   rw [_L38] at ha
   rcases h4 with rfl | rfl <;>
   · simp only [_L31, _L23, List.head?_cons, Option.mem_def,
      Option.some.injEq] at hs
     subst hs
     exact _d69 hn (Or.inl (by omega)) ha
 · intro s hs a ha
   rw [_L38] at ha
   have h1 : (List.range' 3 (3 * k - 2)).map (sig n) ≠ [] := by simp [_L139]; omega
   have hgl : ((List.range' 3 (3 * k - 2)).map (sig n)).getLast? = some (sig n (n + 1)) := by
    rw [List.getLast?_eq_getElem?]
    simp only [_L41, _L74]
    rw [List.getElem?_eq_getElem (by simp; omega), _L32, _L54]
    congr 2
    omega
   have h0 : segs.getLast? = some (sig n (n + 1)) := by
    rcases h4 with rfl | rfl
    · rw [List.getLast?_append_of_ne_nil [sig n 2] h1, hgl]
    · rw [List.getLast?_append_of_ne_nil [sig n 1] h1, hgl]
   rw [h0] at hs
   simp only [Option.mem_def, Option.some.injEq] at hs
   subst hs
   exact _d69 hn (Or.inr (by omega)) ha
 · intro i hi a ha
   rw [_L38] at ha
   cases i with
   | zero =>
    rcases h4 with rfl | rfl
    · simp only [_L28, _L84, _L66,
       _L32, _L54]
      exact _d76 hn (by omega) (by omega) a ha
    · simp only [_L28, _L84, _L66,
       _L32, _L54]
      have hgl : (sig n 1).getLast? = some (n - 1) := by
       dsimp [sig]
       rw [_d54? (by omega)]
       simp [_L19 (by omega : n - 1 < n)]
      have h2 : miss n 3 = n - 1 := by
       dsimp [miss]
       rw [_d48 (by omega : n ≤ 2 * n + 2 - 3), show 2 * n + 2 - 3 - n = n - 1 by omega,
        _L19 (by omega)]
      rw [_L8]
      by_cases heq : a = n - 1
      · left; rw [hgl]; simp [heq]
      · right
        rw [← h2] at heq
        exact (_d70 hn (by omega) (by omega)).mpr ⟨ha, heq⟩
   | succ i =>
    rcases h4 with rfl | rfl <;>
    · simp only [_L28, _L34, _L41, _L74] at hi
      simp only [_L28, _L66, _L32,
       _L54, Nat.one_mul, ← _L106]
      exact _d76 hn (by omega) (by omega) a ha
 · intro i hi a ha
   rw [_L38] at ha
   cases i with
   | zero =>
    rcases h4 with rfl | rfl <;>
    · simp only [_L28, _L84, _L8]
      right
      exact _d69 hn (Or.inl (by omega)) ha
   | succ i =>
    rcases h4 with rfl | rfl <;>
    · simp only [_L28, _L34, _L41, _L74] at hi
      simp only [_L28, _L66, _L32,
       _L54, Nat.one_mul, ← _L106]
      exact _d77 hn (by omega) (by omega) a ha
private theorem _d107 {k : ℕ} (hk : 3 ≤ k) :
 (Finset.range (3 * k)).image (_d57 (3 * k - 1)) = Finset.range (3 * k) := by
 set n := 3 * k - 1
 ext z
 simp only [_L134, _L38]
 constructor
 · rintro ⟨w, hw, rfl⟩
   by_cases hwn : w < n
   · exact lt_trans (_d58 (by omega) hwn) (by omega)
   · rw [_d59 (Nat.not_lt.mp hwn)]; exact hw
 · intro hz
   refine ⟨_d57 n z, ?_, _d60 (by omega) z⟩
   by_cases hzn : z < n
   · exact lt_trans (_d58 (by omega) hzn) (by omega)
   · rw [_d59 (Nat.not_lt.mp hzn)]; exact hz
private theorem _d108 (k : ℕ) (hk : 3 ≤ k) :
 ((_d79 k).drop 1).flatten =
  _d46 (3 * k - 1) ([sig (3 * k - 1) 2] ++ (List.range' 3 (3 * k - 2)).map (sig (3 * k - 1))) := by
 set n := 3 * k - 1 with hn_eq
 have h0 : (_d79 k).drop 1 = _d78 k 1 :: (_d79 k).drop 2 := by
  dsimp [_d79]; rw [_d98 k hk]
  simp
 rw [h0, _L61, _d105 k hk, _d93, ← hn_eq]
 have h1 : _d78 k 1 = [n] ++ sig n 2 ++ [n] := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_pos rfl]
 rw [h1]
 simp [List.flatMap_map, _L0]
private theorem _d109 {k : ℕ} (hk : 3 ≤ k) :
 ∃ pre suf, _d80 k = pre ++ [3 * k] ++ suf ∧ 3 * k ∉ pre ∧
  Complete ((Finset.range (3 * k + 1)).erase (3 * k)) suf := by
 have h1 : _d79 k = _d78 k 0 :: (_d79 k).drop 1 := by
  dsimp [_d79]; rw [_d98 k hk]
  simp
 have h0 : (_d79 k).drop 1 ≠ [] := by
  rw [← _L70, List.length_drop]
  simp [_d79]
  omega
 have h4 : _d80 k = _d78 k 0 ++ [3 * k] ++ _d33 (3 * k) ((_d79 k).drop 1) := by
  dsimp [_d80]
  conv_lhs => rw [h1]
  cases h : (_d79 k).drop 1 with
  | nil => exact False.elim (h0 h)
  | cons s rest => simp [_d36]
 refine ⟨_d78 k 0, _d33 (3 * k) ((_d79 k).drop 1), h4, ?_, ?_⟩
 · intro h2
   exact (_L100 (3 * k)) (_d81 hk h2)
 · rw [_L125, _L158 (by simp : 3 * k ∉ Finset.range (3 * k))]
   have h3 := _d43 (3 * k) ((_d79 k).drop 1); rw [_d108 k hk] at h3; exact _d1 (_d106 k hk _ (Or.inl rfl)) h3
private theorem _d110 {k : ℕ} (hk : 3 ≤ k) :
 ∃ pre suf, _d80 k = pre ++ [3 * k] ++ suf ∧ 3 * k ∉ suf ∧
  Complete ((Finset.range (3 * k + 1)).erase (3 * k)) pre := by
 set n := 3 * k - 1 with hn_eq
 rcases _d109 hk with ⟨preF, sufF, h6, h4, h0⟩
 have h5 := congrArg (fun l : List ℕ => l.reverse.map (_d57 n)) h6
 rw [_d87 hk] at h5
 have h1 : _d57 n (3 * k) = 3 * k := _d59 (by omega)
 simp only [_L27, _L62, _L77, _L23,
  _L47, _L58, _L69, h1] at h5
 refine ⟨sufF.reverse.map (_d57 n), preF.reverse.map (_d57 n), ?_, ?_, ?_⟩
 · simpa [_L0] using h5
 · intro h3
   rcases _L50.mp h3 with ⟨z, hz, heq⟩
   have h2 : z = 3 * k := _d61 (n := n) (by omega) (heq.trans h1.symm)
   exact h4 (h2 ▸ _L42.mp hz)
 · rw [_L125, _L158 (by simp : 3 * k ∉ Finset.range (3 * k))] at h0 ⊢
   rw [hn_eq, ← _d107 hk]
   exact _d10 (_d61 (n := 3 * k - 1) (by omega)).injOn (_d6 h0)
private theorem _d111 {k g : ℕ} (hk : 3 ≤ k) (hg : g ≤ 2 * k + 1) :
 ((_d79 k).take g).reverse.map (fun s => s.reverse.map (_d57 (3 * k - 1))) =
  (_d79 k).drop (2 * k + 1 - g) := by
 apply _L81
 · simp [_d79, hg]
   omega
 · intro t ht1 ht2
   have h0 : (_d79 k).length = 2 * k + 1 := by simp [_d79]
   simp only [_L41, _L71, _L98, h0, Nat.min_eq_left hg] at ht1
   simp only [List.length_drop, h0] at ht2
   rw [_L32, _L137, List.getElem_take, List.getElem_drop]
   simp only [_L98, h0, Nat.min_eq_left hg]
   simp only [_d79, _L32, _L114]
   rw [_d86 hk (by omega)]
   congr 1
   omega
private theorem _d112 {k g : ℕ} (hk : 3 ≤ k) (hg : g ≤ 2 * k + 1) :
 ((_d79 k).drop g).reverse.map (fun s => s.reverse.map (_d57 (3 * k - 1))) =
  (_d79 k).take (2 * k + 1 - g) := by
 have h1 := _d111 hk (by omega : 2 * k + 1 - g ≤ 2 * k + 1)
 have h2 := congrArg (fun l : List (List ℕ) => l.reverse.map (fun s => s.reverse.map (_d57 (3 * k - 1)))) h1
 have h0 : ∀ l : List (List ℕ),
  (l.reverse.map (fun s => s.reverse.map (_d57 (3 * k - 1)))).reverse.map
   (fun s => s.reverse.map (_d57 (3 * k - 1))) = l := by
  intro l; simp only [List.map_reverse, _L162, _L110]
  conv_rhs => rw [← List.map_id l]
  apply _L135
  intro s _; simp only [Function.comp_def, List.map_reverse, _L162, _L110]
  conv_rhs => rw [← List.map_id s]
  apply _L135
  intro z _
  exact _d60 (by omega) z
 rw [h0] at h2
 rw [show 2 * k + 1 - (2 * k + 1 - g) = g by omega] at h2
 exact h2.symm
private theorem _d113 {k g : ℕ} (hk : 3 ≤ k) (hg1 : 1 ≤ g) (hg2 : g ≤ 2 * k - 1)
 (h4 : ∀ ρ' : List ℕ, ρ'.Nodup → (∀ z, z ∈ ρ' ↔ z ∈ _d78 k (2 * k - g)) →
  Complete (Finset.range (3 * k))
   (_d33 (3 * k) ((_d79 k).take (2 * k - g)) ++ ρ' ++
    _d33 (3 * k) ((_d79 k).drop (2 * k - g + 1)))) :
 ∀ ρ : List ℕ, ρ.Nodup → (∀ z, z ∈ ρ ↔ z ∈ _d78 k g) →
  Complete (Finset.range (3 * k))
   (_d33 (3 * k) ((_d79 k).take g) ++ ρ ++
    _d33 (3 * k) ((_d79 k).drop (g + 1))) := by
 intro ρ hρnd hρmem
 set n := 3 * k - 1 with hn_eq
 let ρ' := ρ.reverse.map (_d57 n)
 have hρ'nd : ρ'.Nodup :=
  List.Nodup.map (_d61 (n := n) (by omega)) (_L119.mpr hρnd)
 have hρ'mem : ∀ z, z ∈ ρ' ↔ z ∈ _d78 k (2 * k - g) := by
  intro z
  rw [← _d86 hk (by omega : g ≤ 2 * k), ← hn_eq]
  simp only [ρ', _L50, _L42]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hρmem w).mp hw, rfl⟩
  · rintro ⟨w, hw, rfl⟩
    exact ⟨w, (hρmem w).mpr hw, rfl⟩
 have hcomp' := h4 ρ' hρ'nd hρ'mem
 have h0 := _d10 (_d61 (n := n) (by omega)).injOn (_d6 hcomp')
 rw [hn_eq, _d107 hk, ← hn_eq] at h0
 have h3 : _d57 n (3 * k) = 3 * k := _d59 (by omega)
 have h1 :
  (_d33 (3 * k) ((_d79 k).take (2 * k - g)) ++ ρ' ++
   _d33 (3 * k) ((_d79 k).drop (2 * k - g + 1))).reverse.map (_d57 n) =
   _d33 (3 * k) ((_d79 k).take g) ++ ρ ++
    _d33 (3 * k) ((_d79 k).drop (g + 1)) := by
  simp only [_L27, _L47]
  rw [_d40 (3 * k) (_d57 n) h3,
   _d40 (3 * k) (_d57 n) h3,
   hn_eq, _d112 hk (by omega : 2 * k - g + 1 ≤ 2 * k + 1),
   _d111 hk (by omega : 2 * k - g ≤ 2 * k + 1), ← hn_eq]
  rw [show 2 * k + 1 - (2 * k - g + 1) = g by omega,
   show 2 * k + 1 - (2 * k - g) = g + 1 by omega]
  have hρ_back : ρ'.reverse.map (_d57 n) = ρ := by
   simp only [ρ', List.map_reverse, _L162, _L110]
   conv_rhs => rw [← List.map_id ρ]
   apply _L135
   intro z _
   exact _d60 (by omega) z
  rw [hρ_back, _L0]
 rwa [h1] at h0
private theorem _d114 {k : ℕ} (hk : 3 ≤ k)
 (ρ : List ℕ) (hρmem : ∀ z, z ∈ ρ ↔ z ∈ _d78 k 1) :
 Complete (Finset.range (3 * k))
  (_d33 (3 * k) ((_d79 k).take 1) ++ ρ ++
   _d33 (3 * k) ((_d79 k).drop 2)) := by
 set n := 3 * k - 1 with hn_eq
 have h4 : (_d79 k).take 1 = [_d78 k 0] := by
  dsimp [_d79]; rw [_d98 k hk]
  simp
 have h3 : _d78 k 0 = [n] ++ sig n 1 := by
  dsimp only [_d78]; rw [if_pos rfl]
 have h1 : n ∈ ρ := by
  rw [hρmem]
  dsimp only [_d78]
  rw [if_neg (by omega), if_pos rfl]
  simp [n]
 have h2 : [n].Sublist ρ := _L6.mpr h1
 have h0 : ((_d79 k).drop 2).flatten.Sublist (_d33 (3 * k) ((_d79 k).drop 2)) :=
  _d43 (3 * k) ((_d79 k).drop 2)
 have h5 : ([n] ++ sig n 1 ++ ([n] ++ ((_d79 k).drop 2).flatten)).Sublist
  (_d33 (3 * k) ((_d79 k).take 1) ++ ρ ++ _d33 (3 * k) ((_d79 k).drop 2)) := by
  rw [h4, _d35, h3, _L0 ([n] ++ sig n 1)]
  exact (List.Sublist.refl _).append (h2.append h0)
 have hxb : [n] ++ sig n 1 ++ ([n] ++ ((_d79 k).drop 2).flatten) =
  _d46 n ([sig n 1] ++ (List.range' 3 (3 * k - 2)).map (sig n)) := by
  rw [_d105 k hk, _d93, ← hn_eq]
  simp [List.flatMap_map, _L0]
 rw [hxb] at h5
 exact _d1 (_d106 k hk _ (Or.inr rfl)) h5
private theorem _d115 {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2) :
 ((_d79 k).drop (2 * i + 1)).flatten =
  [miss (3 * k - 1) (3 * i + 2), 3 * k - 1] ++
   (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap
    (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h6 : 0 < n := by omega
 have h3 : List.range' 2 (k - 3) = List.range' 2 (i - 1) ++ List.range' (i + 1) (k - 2 - i) := by
  have h12 : k - 3 = (i - 1) + (k - 2 - i) := by omega
  rw [h12, _d96 2 (i - 1)]
  congr 2
  omega
 let pref := [_d78 k 0, _d78 k 1, _d78 k 2] ++ _d99 k 2 (i + 1)
 let suff :=
  (List.range' (i + 1) (k - 2 - i)).flatMap (fun j => [_d78 k (2 * j - 1), _d78 k (2 * j)]) ++
   [_d78 k (2 * k - 3), _d78 k (2 * k - 2), _d78 k (2 * k - 1), _d78 k (2 * k)]
 have h4 : (_d99 k 2 (i + 1)).length = 2 * (i - 1) := by
  dsimp [_d99]
  rw [show i + 1 - 2 = i - 1 by omega, _L140]
  have hc : (List.range' 2 (i - 1)).map (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)].length) =
   List.replicate (i - 1) 2 := by
   apply _L81 <;> simp
  rw [hc, _L141, smul_eq_mul]
  omega
 have h1 : pref.length = 2 * i + 1 := by
  simp only [pref, _L5, _L34, _L78, h4]
  omega
 have h5 : _d79 k = pref ++ suff := by
  dsimp [_d79, pref, suff, _d99]
  rw [_d98 k hk, h3, show i + 1 - 2 = i - 1 by omega]
  simp [List.map_flatMap, _L0]
 have h2 : (_d79 k).drop (2 * i + 1) = suff := by
  rw [h5, _L155 h1.ge, ← h1, List.drop_length,
   _L23]
 have h7 : (_d79 k).drop 2 =
  [_d78 k 2] ++ _d99 k 2 (i + 1) ++ (_d79 k).drop (2 * i + 1) := by
  rw [h2, h5]
  dsimp only [pref]
  simp
 have h8 := congrArg List.flatten h7; rw [_d105 k hk, ← hn_eq] at h8; simp only [_L111, _L61, _L112, _L25] at h8
 have h9 : _d78 k 2 = sig n 3 ++ [n] ++ (sig n 4).dropLast := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
   if_pos (by omega), if_pos rfl, if_neg (by omega)]
 have hmt := _d102 hk (le_refl 2) (by omega : 2 ≤ i + 1) (by omega : i + 1 ≤ k - 1)
 rw [← hn_eq] at hmt
 simp only [show 3 * 2 - 2 = 4 by rfl, show 3 * (i + 1) - 2 = 3 * i + 1 by omega,
  show i + 1 - 2 = i - 1 by omega] at hmt
 rw [h9] at h8
 rw [_L0 (sig n 3 ++ [n]) (sig n 4).dropLast (_d99 k 2 (i + 1)).flatten, hmt,
  ← _L0 (sig n 3 ++ [n])] at h8
 have h11 := _d94 hn (by omega : 3 ≤ 3 * i + 1) (by omega : 3 * i + 1 ≤ n - 1)
 rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega] at h11
 have h0 :
  (List.range' 3 (3 * k - 2)).flatMap (fun idx => sig n idx ++ [n]) =
  ((sig n 3 ++ [n]) ++ (List.range' 4 (3 * (i - 1))).flatMap (fun idx => sig n idx ++ [n]) ++
   (sig n (3 * i + 1)).dropLast) ++
   ([miss n (3 * i + 2), n] ++
    (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap (fun idx => sig n idx ++ [n])) := by
  have h10 : 3 * k - 2 = (1 + (3 * (i - 1) + 1)) + (3 * k - 3 * i - 1) := by omega
  rw [h10, _d96 3 (1 + (3 * (i - 1) + 1)), _d96 3 1 (3 * (i - 1) + 1),
   _d96 (3 + 1) (3 * (i - 1)) 1, _L49, _L49,
   _L49]
  have hs1 : 3 + 1 = 4 := rfl
  have hs2 : 4 + 3 * (i - 1) = 3 * i + 1 := by omega
  have hs3 : 3 + (1 + (3 * (i - 1) + 1)) = 3 * i + 2 := by omega
  rw [hs1, hs2, hs3]
  simp only [_L79, _L82, _L85, _L25]
  rw [← h11]
  simp [_L0]
 rw [h0] at h8
 exact (List.append_cancel_left h8.symm)
private theorem _d116 {k i : ℕ} (hk : 3 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k - 2) :
 ((_d79 k).take (2 * i)).flatten =
  [3 * k - 1] ++
   (List.range' 1 (3 * i - 1)).flatMap (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) ++
   [miss (3 * k - 1) (3 * i - 1)] := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h7 : 0 < n := by omega
 have h15 : (_d79 k).take (2 * i) =
  [_d78 k 0, _d78 k 1, _d78 k 2] ++ _d99 k 2 i ++ [_d78 k (2 * i - 1)] := by
  have h5 : List.range' 2 (k - 3) = List.range' 2 (i - 2) ++ [i] ++ List.range' (i + 1) (k - 2 - i) := by
   have h17 : k - 3 = (i - 2) + (1 + (k - 2 - i)) := by omega
   rw [h17, _d96 2 (i - 2), _d96 (2 + (i - 2)) 1]
   simp [show 2 + (i - 2) = i by omega, _L0]
  let pref := _d78 k 0 :: _d78 k 1 :: _d78 k 2 ::
   ((List.range' 2 (i - 2)).flatMap (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)]) ++
    [_d78 k (2 * i - 1)])
  let suff := [_d78 k (2 * i)] ++
   ((List.range' (i + 1) (k - 2 - i)).flatMap (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)]) ++
    [_d78 k (2 * k - 3), _d78 k (2 * k - 2), _d78 k (2 * k - 1), _d78 k (2 * k)])
  have h0 : pref.length = 2 * i := by
   have hc : (List.range' 2 (i - 2)).map (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)].length) =
    List.replicate (i - 2) 2 := by
    apply _L81 <;> simp
   have hfm : ((List.range' 2 (i - 2)).flatMap
    (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)])).length = 2 * (i - 2) := by
    rw [_L140, hc, _L141, smul_eq_mul]
    omega
   simp only [pref, _L34, _L5, _L78, hfm]
   omega
  have h6 : _d79 k = pref ++ suff := by
   dsimp [_d79, pref, suff]; rw [_d98 k hk, h5]; simp [List.map_flatMap, _L0]
  rw [h6, _L88 h0.ge, List.take_of_length_le h0.le]
  dsimp only [pref, _d99]
  simp
 rw [h15]
 simp only [_L111, _L61, _L112, _L25]
 have h11 : _d78 k 0 = [n] ++ sig n 1 := by dsimp only [_d78]; rw [if_pos rfl]
 have h12 : _d78 k 1 = [n] ++ sig n 2 ++ [n] := by dsimp only [_d78]; rw [if_neg (by omega), if_pos rfl]
 have h14 : _d78 k 2 = sig n 3 ++ [n] ++ (sig n 4).dropLast := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
   if_pos (by omega), if_pos rfl, if_neg (by omega)]
 have h9 := _d100 hk hi2 (by omega : i ≤ k - 1)
 rw [← hn_eq] at h9
 have hmt := _d102 hk (le_refl 2) hi2 (by omega : i ≤ k - 1)
 rw [← hn_eq] at hmt
 simp only [show 3 * 2 - 2 = 4 by rfl] at hmt
 have h16 := _d94 hn (by omega : 3 ≤ 3 * i - 2) (by omega : 3 * i - 2 ≤ n - 1)
 rw [show 3 * i - 2 + 1 = 3 * i - 1 by omega] at h16
 have h3 :
  [n] ++ (List.range' 1 (3 * i - 1)).flatMap (fun idx => sig n idx ++ [n]) ++ [miss n (3 * i - 1)] =
  [n] ++ (sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n]) ++
   (List.range' 4 (3 * (i - 2))).flatMap (fun idx => sig n idx ++ [n]) ++
   (sig n (3 * i - 2) ++ [n]) ++ (sig n (3 * i - 1) ++ [n]) ++ [miss n (3 * i - 1)] := by
  have hr1 : List.range' 1 (3 * i - 1) = List.range' 1 (3 + 3 * (i - 2) + 2) :=
   congrArg (List.range' 1) (by omega)
  rw [hr1, _d96 1 (3 + 3 * (i - 2)) 2, _d96 1 3 (3 * (i - 2)),
   show 1 + 3 = 4 from rfl, _L49, _L49]
  have h13 : (List.range' 1 3).flatMap (fun idx => sig n idx ++ [n]) =
   sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n] := by
   simp [_L59, _L0]
  have h8 : (List.range' (1 + (3 + 3 * (i - 2))) 2).flatMap (fun idx => sig n idx ++ [n]) =
   (sig n (3 * i - 2) ++ [n]) ++ (sig n (3 * i - 1) ++ [n]) := by
   rw [show 1 + (3 + 3 * (i - 2)) = 3 * i - 2 by omega, _L59, _L79,
    show 3 * i - 2 + 1 = 3 * i - 1 by omega]
   simp [_L0]
  rw [h13, h8]
  simp [_L0]
 have h4 :
  [n] ++ (sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n]) ++
   (List.range' 4 (3 * (i - 2))).flatMap (fun idx => sig n idx ++ [n]) ++
   (sig n (3 * i - 2) ++ [n]) ++ (sig n (3 * i - 1) ++ [n]) ++ [miss n (3 * i - 1)] =
  [n] ++ (sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n]) ++
   ((sig n 4).dropLast ++ (_d99 k 2 i).flatten) ++
   ([miss n (3 * i - 1), n] ++ sig n (3 * i - 1) ++ [n, miss n (3 * i - 1)]) := by
  rw [← h16]
  have h10 :
   [n] ++ (sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n]) ++
    (List.range' 4 (3 * (i - 2))).flatMap (fun idx => sig n idx ++ [n]) ++
    (((sig n (3 * i - 2)).dropLast ++ [miss n (3 * i - 1)]) ++ [n]) ++
    (sig n (3 * i - 1) ++ [n]) ++ [miss n (3 * i - 1)] =
   [n] ++ (sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n]) ++
    ((List.range' 4 (3 * (i - 2))).flatMap (fun idx => sig n idx ++ [n]) ++
     (sig n (3 * i - 2)).dropLast) ++
    ([miss n (3 * i - 1), n] ++ sig n (3 * i - 1) ++ [n, miss n (3 * i - 1)]) := by
   simp [_L0]
  rw [h10, ← hmt]
 rw [h3, h4, h11, h12, h14, h9]
 simp [_L0]
private theorem _d117 {k i z : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2)
 (hz : z < 3 * k - 1) : z ∈ _d78 k (2 * i) := by
 set n := 3 * k - 1
 have hn : 5 ≤ n := by omega
 dsimp only [_d78]
 rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
  if_pos (by omega)]
 have h8 : (2 * i) / 2 = i := by omega
 rw [h8]
 by_cases h0 : i = 1
 · subst h0
   rw [if_pos rfl, if_neg (by omega)]
   simp only [_L8, _L11]
   by_cases h2 : z = miss n 3
   · right
     have h4 : sig n 4 = cyc n (n - 1) (n - 1) := by
      dsimp [sig]
      rw [if_pos (by omega), show n + 3 - 4 = n - 1 by omega]
     rw [h4, _d55 (by omega), _d51 (by omega) (by omega)]
     have hm3 : miss n 3 = n - 1 := by
      dsimp [miss]
      rw [_d48 (by omega : n ≤ 2 * n + 2 - 3), show 2 * n + 2 - 3 - n = n - 1 by omega,
       _L19 (by omega)]
     rw [h2, hm3]
     refine ⟨by omega, ?_⟩
     rw [_L19 (show n - 1 < n by omega),
      show n + (n - 1) - (n - 1) = n by omega, _L48]
     omega
   · left; left
     exact (_d70 hn (by omega) (by omega)).mpr ⟨hz, h2⟩
 · have hi2' : 2 ≤ i := by omega
   rw [if_neg (by omega), if_neg (by omega)]
   simp only [_L8, _L11]
   have h6 : (sig n (3 * i)).tail = cyc n (n + 4 - 3 * i) (n - 2) := by
    dsimp [sig]
    rw [if_neg (by omega), if_pos (by omega), _d56 (by omega),
     show n + 3 - 3 * i + 1 = n + 4 - 3 * i by omega, show n - 1 - 1 = n - 2 by omega]
   have h1 : (sig n (3 * i + 1)).dropLast = cyc n (n + 2 - 3 * i) (n - 2) := by
    dsimp [sig]
    rw [if_neg (by omega), if_pos (by omega), _d55 (by omega),
     show n + 3 - (3 * i + 1) = n + 2 - 3 * i by omega, show n - 1 - 1 = n - 2 by omega]
   rw [h6, h1, _d51 (by omega) (by omega), _d51 (by omega) (by omega)]
   have hm1 : (n + 4 - 3 * i) % n = n + 4 - 3 * i := _L19 (by omega)
   have hm2 : (n + 2 - 3 * i) % n = n + 2 - 3 * i := _L19 (by omega)
   rw [hm1, hm2]
   by_cases h7 : (n + z - (n + 4 - 3 * i)) % n < n - 2
   · left; left; exact ⟨hz, h7⟩
   · right
     refine ⟨hz, ?_⟩
     by_cases hge : n + 4 - 3 * i ≤ z
     · have h9 : n + z - (n + 4 - 3 * i) = n + (z - (n + 4 - 3 * i)) := by omega
       rw [h9, _L45, _L48, _L46, _L53,
        _L19 (by omega)] at h7
       have h10 : n + z - (n + 2 - 3 * i) = n + (z - (n + 2 - 3 * i)) := by omega
       rw [h10, _L45, _L48, _L46, _L53,
        _L19 (by omega)]
       omega
     · have h3 : (n + z - (n + 4 - 3 * i)) % n = n + z - (n + 4 - 3 * i) :=
        _L19 (by omega)
       rw [h3] at h7
       by_cases h11 : n + 2 - 3 * i ≤ z
       · have h10 : n + z - (n + 2 - 3 * i) = n + (z - (n + 2 - 3 * i)) := by omega
         rw [h10, _L45, _L48, _L46, _L53,
          _L19 (by omega)]
         omega
       · have h5 : (n + z - (n + 2 - 3 * i)) % n = n + z - (n + 2 - 3 * i) :=
          _L19 (by omega)
         rw [h5]
         omega
private theorem _d118 {k i : ℕ} (hk : 3 ≤ k) (hi1 : 1 ≤ i) (hi2 : i ≤ k - 2)
 (ρ : List ℕ) (hρmem : ∀ z, z ∈ ρ ↔ z ∈ _d78 k (2 * i)) :
 Complete (Finset.range (3 * k))
  (_d33 (3 * k) ((_d79 k).take (2 * i)) ++ ρ ++
   _d33 (3 * k) ((_d79 k).drop (2 * i + 1))) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h11 : 0 < n := by omega
 let ρ' := ρ.filter (fun z => decide (z ≠ n))
 have hρ'_sub : ρ'.Sublist ρ := _L107
 have hρ'_mem : ∀ z < n, z ∈ ρ' := by
  intro z hz; rw [_L37]
  exact ⟨(hρmem z).mpr (_d117 hk hi1 hi2 hz), decide_eq_true (by omega)⟩
 have hρ'_not_n : n ∉ ρ' := by simp [ρ']
 have h6 : ((_d79 k).take (2 * i)).flatten.Sublist
  (_d33 (3 * k) ((_d79 k).take (2 * i))) :=
  _d43 (3 * k) _
 have h7 : ((_d79 k).drop (2 * i + 1)).flatten.Sublist
  (_d33 (3 * k) ((_d79 k).drop (2 * i + 1))) :=
  _d43 (3 * k) _
 have h3 := _d115 hk hi1 hi2; rw [← hn_eq] at h3
 by_cases h10 : i = 1
 · subst h10
   let B := ρ' ++ [miss n 5]
   have h2 : ((_d79 k).take 2).flatten = [n] ++ sig n 1 ++ [n] ++ sig n 2 ++ [n] := by
    have htk : (_d79 k).take 2 = [_d78 k 0, _d78 k 1] := by dsimp [_d79]; rw [_d98 k hk]; simp
    have h0 : _d78 k 0 = [n] ++ sig n 1 := by dsimp only [_d78]; rw [if_pos rfl]
    have h1 : _d78 k 1 = [n] ++ sig n 2 ++ [n] := by dsimp only [_d78]; rw [if_neg (by omega), if_pos rfl]
    rw [htk, _L61, _L61, _L112, _L25, h0, h1]
    simp
   let segs : List (List ℕ) := [sig n 1, sig n 2, B] ++ (List.range' 5 (3 * k - 4)).map (sig n)
   have hxb : _d46 n segs =
    ((_d79 k).take 2).flatten ++ ρ' ++ ((_d79 k).drop 3).flatten := by
    rw [show 3 * k - 3 * 1 - 1 = 3 * k - 4 by omega] at h3
    rw [_d93, h2, h3]
    simp only [segs, _L49, _L82, _L85, _L25,
     List.flatMap_map, B]
    simp [_L0]
   have h20 : (_d46 n segs).Sublist
    (_d33 (3 * k) ((_d79 k).take 2) ++ ρ ++ _d33 (3 * k) ((_d79 k).drop 3)) := by
    rw [hxb]
    exact (h6.append hρ'_sub).append h7
   refine _d1 ?_ h20
   have hA : Finset.range (3 * k) = insert n (Finset.range n) := by rw [show 3 * k = n + 1 by omega, _L125]
   rw [hA]
   refine _d47 (by simp : n ∉ Finset.range n) ?_ ?_ ?_ ?_ ?_ ?_ ?_
   · simp only [segs, _L5, _L34, _L78, _L41,
      _L74, Finset.card_range]
     omega
   · intro s hs
     simp only [segs, _L8, _L3, _L138, or_false, _L50,
      _L101] at hs
     rcases hs with (rfl | rfl | rfl) | ⟨idx, _, rfl⟩
     · exact _d67 hn
     · exact _d67 hn
     · simp [B]
     · exact _d67 hn
   · intro s hs hmem
     simp only [segs, _L8, _L3, _L138, or_false, _L50,
      _L101] at hs
     rcases hs with (rfl | rfl | rfl) | ⟨idx, _, rfl⟩
     · exact (_L100 n) (_d65 hn hmem)
     · exact (_L100 n) (_d65 hn hmem)
     · simp only [B, _L8, _L11] at hmem
       rcases hmem with hmem | hmem
       · exact hρ'_not_n hmem
       · exact (_d63 h11).ne' hmem
     · exact (_L100 n) (_d65 hn hmem)
   · intro s hs a ha
     rw [_L38] at ha
     simp only [segs, _L31, List.head?_cons, Option.mem_def, Option.some.injEq] at hs
     subst hs
     exact _d69 hn (Or.inl (by omega)) ha
   · intro s hs a ha
     rw [_L38] at ha
     have h8 : (List.range' 5 (3 * k - 4)).map (sig n) ≠ [] := by simp [_L139]; omega
     have hgl : segs.getLast? = some (sig n (n + 1)) := by
      dsimp only [segs]; rw [List.getLast?_append_of_ne_nil _ h8, List.getLast?_eq_getElem?]; simp only [_L41, _L74]
      rw [List.getElem?_eq_getElem (by simp; omega), _L32, _L54]
      congr 2; omega
     rw [hgl] at hs
     simp only [Option.mem_def, Option.some.injEq] at hs
     subst hs
     exact _d69 hn (Or.inr (by omega)) ha
   · intro j hj a ha
     rw [_L38] at ha
     simp only [segs, _L31, _L23, _L34, _L41,
      _L74] at hj
     match j with
     | 0 =>
      simp only [segs, _L31, _L84, _L66]
      exact _d76 hn (by omega) (by omega) a ha
     | 1 =>
      simp only [segs, _L31, _L66, _L84,
       _L8]
      right
      exact _L65 _ (hρ'_mem a ha)
     | 2 =>
      simp only [segs, _L31, _L23, _L66,
       _L84, _L32, _L54, Nat.mul_zero, Nat.add_zero]
      have h17 : B.getLast? = some (miss n 5) := by
       dsimp [B]
       rw [List.getLast?_append_of_ne_nil _ (by simp)]
       simp
      rw [_L8]
      by_cases h5 : a = miss n 5
      · left; rw [h17]; simp [h5]
      · right; exact (_d70 hn (by omega) (by omega)).mpr ⟨ha, h5⟩
     | j + 3 =>
      simp only [segs, _L31, _L23, _L66,
       _L32, _L54, Nat.one_mul, ← _L106]
      exact _d76 hn (by omega) (by omega) a ha
   · intro j hj a ha
     rw [_L38] at ha
     simp only [segs, _L31, _L23, _L34, _L41,
      _L74] at hj
     match j with
     | 0 =>
      simp only [segs, _L31, _L84, _L8]
      right; exact _d69 hn (Or.inl (by omega)) ha
     | 1 =>
      simp only [segs, _L31, _L66, _L84,
       _L8]
      right; exact _d69 hn (Or.inl (by omega)) ha
     | 2 =>
      simp only [segs, _L31, _L66, _L84,
       _L8]
      right; exact _L65 _ (hρ'_mem a ha)
     | j + 3 =>
      simp only [segs, _L31, _L23, _L66,
       _L32, _L54, Nat.one_mul]
      rw [show 5 + (j + 1) = 5 + j + 1 by omega]
      exact _d77 hn (by omega) (by omega) a ha
 · have hi2' : 2 ≤ i := by omega
   have h2 := _d116 hk hi2' hi2; rw [← hn_eq] at h2; let B := [miss n (3 * i - 1)] ++ ρ' ++ [miss n (3 * i + 2)]; let leftSigs := (List.range' 1 (3 * i - 1)).map (sig n); let rightSigs := (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).map (sig n); let segs : List (List ℕ) := leftSigs ++ [B] ++ rightSigs
   have hxb : _d46 n segs =
    ((_d79 k).take (2 * i)).flatten ++ ρ' ++ ((_d79 k).drop (2 * i + 1)).flatten := by
    rw [_d93, h2, h3]
    simp only [segs, leftSigs, rightSigs, _L49, _L82, _L85,
     _L25, List.flatMap_map, B]
    simp [_L0]
   have h20 : (_d46 n segs).Sublist
    (_d33 (3 * k) ((_d79 k).take (2 * i)) ++ ρ ++
     _d33 (3 * k) ((_d79 k).drop (2 * i + 1))) := by
    rw [hxb]
    exact (h6.append hρ'_sub).append h7
   refine _d1 ?_ h20
   have hA : Finset.range (3 * k) = insert n (Finset.range n) := by rw [show 3 * k = n + 1 by omega, _L125]
   rw [hA]
   refine _d47 (by simp : n ∉ Finset.range n) ?_ ?_ ?_ ?_ ?_ ?_ ?_
   · simp only [segs, leftSigs, rightSigs, _L5, _L41, _L74,
      _L15, Finset.card_range]
     omega
   · intro s hs
     simp only [segs, leftSigs, rightSigs, _L8, _L50, _L101,
      _L11] at hs
     rcases hs with (⟨idx, _, rfl⟩ | rfl) | ⟨idx, _, rfl⟩
     · exact _d67 hn
     · simp [B]
     · exact _d67 hn
   · intro s hs hmem
     simp only [segs, leftSigs, rightSigs, _L8, _L50, _L101,
      _L11] at hs
     rcases hs with (⟨idx, _, rfl⟩ | rfl) | ⟨idx, _, rfl⟩
     · exact (_L100 n) (_d65 hn hmem)
     · simp only [B, _L8, _L11] at hmem
       rcases hmem with (hmem | hmem) | hmem
       · exact (_d63 h11).ne' hmem
       · exact hρ'_not_n hmem
       · exact (_d63 h11).ne' hmem
     · exact (_L100 n) (_d65 hn hmem)
   · intro s hs a ha
     rw [_L38] at ha
     have h4 : segs.head? = some (sig n 1) := by
      dsimp only [segs, leftSigs]
      rw [show 3 * i - 1 = (3 * i - 2) + 1 by omega, _L59]
      simp
     rw [h4] at hs
     simp only [Option.mem_def, Option.some.injEq] at hs
     subst hs
     exact _d69 hn (Or.inl (by omega)) ha
   · intro s hs a ha
     rw [_L38] at ha
     have h18 : rightSigs ≠ [] := by
      dsimp [rightSigs]; simp [_L139]; omega
     have hgl : segs.getLast? = some (sig n (n + 1)) := by
      dsimp only [segs]; rw [List.getLast?_append_of_ne_nil _ h18]; dsimp only [rightSigs]; rw [List.getLast?_eq_getElem?]; simp only [_L41, _L74]
      rw [List.getElem?_eq_getElem (by simp; omega), _L32, _L54]
      congr 2; omega
     rw [hgl] at hs
     simp only [Option.mem_def, Option.some.injEq] at hs
     subst hs
     exact _d69 hn (Or.inr (by omega)) ha
   · intro j hj a ha
     rw [_L38] at ha
     have h13 : leftSigs.length = 3 * i - 1 := by simp [leftSigs]
     have h15 : rightSigs.length = 3 * k - 3 * i - 1 := by simp [rightSigs]
     have h12 : j + 1 < 3 * k - 1 := by
      simp only [segs, _L5, h13, h15, _L15] at hj
      omega
     by_cases hj1 : j + 1 < 3 * i - 1
     · have hsj : segs[j]'(by omega) = sig n (1 + j) := by
        dsimp only [segs]
        rw [_L43 (by simp only [_L5, _L15, h13]; omega),
         _L43 (by rw [h13]; omega)]
        simp [leftSigs]
       have h19 : segs[j + 1]'hj = sig n (1 + j + 1) := by
        dsimp only [segs]
        rw [_L43 (by simp only [_L5, _L15, h13]; omega),
         _L43 (by rw [h13]; omega)]
        simp [leftSigs, _L106]
       rw [hsj, h19]
       exact _d76 hn (by omega) (by omega) a ha
     · by_cases hj2 : j + 1 = 3 * i - 1
       · have h19 : segs[j + 1]'hj = B := by
          dsimp only [segs]
          rw [_L43 (by rw [_L5, h13]; simp; omega)]
          rw [_L73 (by rw [h13]; omega)]
          simp [h13, hj2]
         rw [h19, _L8]
         right
         simp only [B, _L8, _L11]
         left; right; exact hρ'_mem a ha
       · by_cases hj3 : j = 3 * i - 1
         · have hsj : segs[j]'(by omega) = B := by
            dsimp only [segs]
            rw [_L43 (by rw [_L5, h13]; simp; omega)]
            rw [_L73 (by rw [h13]; omega)]
            simp [h13, hj3]
           have h19 : segs[j + 1]'hj = sig n (3 * i + 2) := by
            dsimp only [segs]
            rw [_L73 (by rw [_L5, h13]; simp; omega)]
            simp only [rightSigs, _L5, h13, _L15, hj3]
            rw [_L32, _L54]
            congr 1; omega
           rw [hsj, h19, _L8]
           have h17 : B.getLast? = some (miss n (3 * i + 2)) := by
            have h16 : B = (miss n (3 * i - 1) :: ρ') ++ [miss n (3 * i + 2)] := by simp [B, _L0]
            rw [h16, List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
           by_cases h14 : a = miss n (3 * i + 2)
           · left; rw [h17]; simp [h14]
           · right; exact (_d70 hn (by omega) (by omega)).mpr ⟨ha, h14⟩
         · have hsj : segs[j]'(by omega) = sig n (j + 2) := by
            dsimp only [segs]
            rw [_L73 (by rw [_L5, h13]; simp; omega)]
            simp only [rightSigs, _L5, h13, _L15]
            rw [_L32, _L54]
            congr 1; omega
           have h19 : segs[j + 1]'hj = sig n (j + 3) := by
            dsimp only [segs]
            rw [_L73 (by rw [_L5, h13]; simp; omega)]
            simp only [rightSigs, _L5, h13, _L15]
            rw [_L32, _L54]
            congr 1; omega
           rw [hsj, h19, show j + 3 = (j + 2) + 1 by omega]
           exact _d76 hn (by omega) (by omega) a ha
   · intro j hj a ha
     rw [_L38] at ha
     have h13 : leftSigs.length = 3 * i - 1 := by simp [leftSigs]
     have h15 : rightSigs.length = 3 * k - 3 * i - 1 := by simp [rightSigs]
     have h12 : j + 1 < 3 * k - 1 := by
      simp only [segs, _L5, h13, h15, _L15] at hj
      omega
     by_cases hj1 : j + 1 < 3 * i - 1
     · have hsj : segs[j]'(by omega) = sig n (1 + j) := by
        dsimp only [segs]
        rw [_L43 (by simp only [_L5, _L15, h13]; omega),
         _L43 (by rw [h13]; omega)]
        simp [leftSigs]
       have h19 : segs[j + 1]'hj = sig n (1 + j + 1) := by
        dsimp only [segs]
        rw [_L43 (by simp only [_L5, _L15, h13]; omega),
         _L43 (by rw [h13]; omega)]
        simp [leftSigs, _L106]
       rw [hsj, h19]
       exact _d77 hn (by omega) (by omega) a ha
     · by_cases hj2 : j + 1 = 3 * i - 1
       · have hsj : segs[j]'(by omega) = sig n (3 * i - 1) := by
          dsimp only [segs]
          rw [_L43 (by simp only [_L5, _L15, h13]; omega),
           _L43 (by rw [h13]; omega)]
          simp [leftSigs, show 1 + j = 3 * i - 1 by omega]
         have h19 : segs[j + 1]'hj = B := by
          dsimp only [segs]
          rw [_L43 (by rw [_L5, h13]; simp; omega)]
          rw [_L73 (by rw [h13]; omega)]
          simp [h13, hj2]
         rw [hsj, h19, _L8]
         have h9 : B.head? = some (miss n (3 * i - 1)) := by simp [B]
         by_cases h14 : a = miss n (3 * i - 1)
         · left; rw [h9]; simp [h14]
         · right; exact (_d70 hn (by omega) (by omega)).mpr ⟨ha, h14⟩
       · by_cases hj3 : j = 3 * i - 1
         · have hsj : segs[j]'(by omega) = B := by
            dsimp only [segs]
            rw [_L43 (by rw [_L5, h13]; simp; omega)]
            rw [_L73 (by rw [h13]; omega)]
            simp [h13, hj3]
           rw [hsj, _L8]
           right
           simp only [B, _L8, _L11]
           left; right; exact hρ'_mem a ha
         · have hsj : segs[j]'(by omega) = sig n (j + 2) := by
            dsimp only [segs]
            rw [_L73 (by rw [_L5, h13]; simp; omega)]
            simp only [rightSigs, _L5, h13, _L15]
            rw [_L32, _L54]
            congr 1; omega
           have h19 : segs[j + 1]'hj = sig n (j + 3) := by
            dsimp only [segs]
            rw [_L73 (by rw [_L5, h13]; simp; omega)]
            simp only [rightSigs, _L5, h13, _L15]
            rw [_L32, _L54]
            congr 1; omega
           rw [hsj, h19, show j + 3 = (j + 2) + 1 by omega]
           exact _d77 hn (by omega) (by omega) a ha
private theorem _d119 {n i : ℕ} (_hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n + 2) :
 miss n i = n + 2 - i := by
 dsimp [miss]
 rw [_d48 (by omega : n ≤ 2 * n + 2 - i), show 2 * n + 2 - i - n = n + 2 - i by omega,
  _L19 (by omega)]
private theorem _d120 {n i : ℕ} (hn : 5 ≤ n) : (sig n i).dropLast ≠ [] := by
 rw [← _L70, _L124, _d66]
 split_ifs <;> omega
private theorem _d121 {n i : ℕ} (hn : 5 ≤ n) : (sig n i).tail ≠ [] := by
 rw [← _L70, List.length_tail, _d66]
 split_ifs <;> omega
private theorem _d122 {n i z : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n - 1) :
 z ∈ (sig n i).dropLast ↔ z < n ∧ z ≠ miss n i ∧ z ≠ miss n (i + 1) := by
 have hdl := _d94 hn h3 hi; have hnd : (sig n i).Nodup := _d68 hn; rw [← hdl, _L29] at hnd
 constructor
 · intro hz
   have h0 : z ∈ sig n i := by
    rw [← hdl]
    exact _L65 _ hz
   have hms := (_d70 hn h3 (by omega)).mp h0
   refine ⟨hms.1, hms.2, ?_⟩
   intro heq; rw [heq] at hz; exact hnd.2.2 (miss n (i + 1)) hz (miss n (i + 1)) _L12 rfl
 · rintro ⟨hz, hm1, hm2⟩
   have h0 : z ∈ sig n i := (_d70 hn h3 (by omega)).mpr ⟨hz, hm1⟩
   rw [← hdl, _L8, _L11] at h0
   rcases h0 with h | heq
   · exact h
   · exact False.elim (hm2 heq)
private theorem _d123 {n i z : ℕ} (hn : 5 ≤ n) (h3 : 3 ≤ i) (hi : i ≤ n - 1) :
 z ∈ (sig n i).tail ↔ z < n ∧ z ≠ miss n i ∧ z ≠ miss n (i - 1) := by
 have htl := _d95 hn h3 (by omega)
 have hnd : (sig n i).Nodup := _d68 hn; rw [← htl, _L16] at hnd
 constructor
 · intro hz
   have h0 : z ∈ sig n i := by
    rw [← htl]
    exact _L67 _ hz
   have hms := (_d70 hn h3 (by omega)).mp h0
   refine ⟨hms.1, hms.2, ?_⟩
   intro heq; subst heq; exact hnd.1 hz
 · rintro ⟨hz, hm1, hm2⟩
   have h0 : z ∈ sig n i := (_d70 hn h3 (by omega)).mpr ⟨hz, hm1⟩
   rw [← htl, _L3] at h0
   rcases h0 with heq | h
   · exact False.elim (hm2 heq)
   · exact h
private theorem _d124 {l : List ℕ} {a b : ℕ}
 (hne : l ≠ []) (hgl : l.getLast? = some b) (ha : a ∈ l) (h1 : a ≠ b) :
 [a, b].Sublist l := by
 have hl := _L68 hne
 have h0 : l.getLast hne = b :=
  Option.some.inj ((List.getLast?_eq_some_getLast hne).symm.trans hgl)
 rw [h0] at hl
 have had : a ∈ l.dropLast := by
  have ha' := ha; rw [← hl, _L8, _L11] at ha'
  rcases ha' with h | h
  · exact h
  · exact False.elim (h1 h)
 rw [← hl]
 exact (_L6.mpr had).append (List.Sublist.refl [b])
private theorem _d125 {l : List ℕ} {a b : ℕ}
 (hhd : l.head? = some a) (hb : b ∈ l) (h0 : b ≠ a) :
 [a, b].Sublist l := by
 cases l with
 | nil => simp at hhd
 | cons x t =>
  simp only [List.head?_cons, Option.some.injEq] at hhd
  subst hhd
  have hbt : b ∈ t := by
   rcases _L3.mp hb with h | ht
   · exact False.elim (h0 h)
   · exact ht
  exact (List.Sublist.refl [x]).append (_L6.mpr hbt)
private theorem sub5 {u1 u2 u3 u4 u5 s1 s2 s3 s4 s5 : List ℕ}
 (h1 : u1.Sublist s1) (h2 : u2.Sublist s2) (h3 : u3.Sublist s3)
 (h4 : u4.Sublist s4) (h5 : u5.Sublist s5) :
 (u1 ++ u2 ++ u3 ++ u4 ++ u5).Sublist (s1 ++ s2 ++ s3 ++ s4 ++ s5) :=
 (((h1.append h2).append h3).append h4).append h5
private theorem sub6 {u1 u2 u3 u4 u5 u6 s1 s2 s3 s4 s5 s6 : List ℕ}
 (h1 : u1.Sublist s1) (h2 : u2.Sublist s2) (h3 : u3.Sublist s3)
 (h4 : u4.Sublist s4) (h5 : u5.Sublist s5) (h6 : u6.Sublist s6) :
 (u1 ++ u2 ++ u3 ++ u4 ++ u5 ++ u6).Sublist (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6) :=
 ((((h1.append h2).append h3).append h4).append h5).append h6
private theorem sub7 {u1 u2 u3 u4 u5 u6 u7 s1 s2 s3 s4 s5 s6 s7 : List ℕ}
 (h1 : u1.Sublist s1) (h2 : u2.Sublist s2) (h3 : u3.Sublist s3)
 (h4 : u4.Sublist s4) (h5 : u5.Sublist s5) (h6 : u6.Sublist s6)
 (h7 : u7.Sublist s7) :
 (u1 ++ u2 ++ u3 ++ u4 ++ u5 ++ u6 ++ u7).Sublist
  (s1 ++ s2 ++ s3 ++ s4 ++ s5 ++ s6 ++ s7) :=
 (((((h1.append h2).append h3).append h4).append h5).append h6).append h7
private theorem _d126 {α : Type*} (l : List α) :
 l.dropLast.reverse = l.reverse.tail := by
 cases l using List.reverseRecOn with
 | nil => simp
 | append_singleton a x => simp
private def lam1 (k : ℕ) : List ℕ :=
 let n := 3 * k - 1
 [n] ++ sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ (sig n 3).dropLast
private def lam (k j : ℕ) : List ℕ :=
 let n := 3 * k - 1
 [miss n (3 * j - 1), miss n (3 * j - 2), n] ++
  sig n (3 * j - 2) ++ [n] ++ sig n (3 * j - 1) ++ [n] ++ (sig n (3 * j)).dropLast
private def _d127 (k i : ℕ) (ρ : List ℕ) : List ℕ :=
 let n := 3 * k - 1
 [miss n (3 * i - 1), miss n (3 * i - 2), n] ++ (sig n (3 * i - 2)).dropLast ++
  ρ ++ (sig n (3 * i)).tail ++ [n, miss n (3 * i), miss n (3 * i - 1)]
private theorem _d128 {k : ℕ} (_hk : 3 ≤ k) : 2 ≤ (lam1 k).length := by
 dsimp [lam1]
 have h1 : (sig (3 * k - 1) 1).length = 3 * k - 1 := by rw [_d66, if_pos (Or.inl (by omega))]
 simp only [_L5, _L15, h1]
 omega
private theorem _d129 {k j : ℕ} (_hk : 3 ≤ k) : 2 ≤ (lam k j).length := by
 dsimp [lam]; simp only [_L5, _L34, _L78]; omega
private theorem _d130 {k i : ℕ} (ρ : List ℕ) : 2 ≤ (_d127 k i ρ).length := by
 dsimp [_d127]; simp only [_L5, _L34, _L78]; omega
private theorem _d131? {k : ℕ} (hk : 3 ≤ k) :
 (lam1 k).getLast? = some (miss (3 * k - 1) 5) := by
 set n := 3 * k - 1
 have hn : 5 ≤ n := by omega
 have heq : lam1 k = ([n] ++ sig n 1 ++ [n] ++ sig n 2 ++ [n]) ++ (sig n 3).dropLast := rfl; rw [heq, List.getLast?_append_of_ne_nil _ (_d120 hn)]
 exact _d73? hn (le_refl 3) (by omega)
private theorem _d132? (k j : ℕ) :
 (lam k j).head? = some (miss (3 * k - 1) (3 * j - 1)) := by
 dsimp [lam]
private theorem _d133? {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) :
 (lam k j).getLast? = some (miss (3 * k - 1) (3 * j + 2)) := by
 set n := 3 * k - 1
 have hn : 5 ≤ n := by omega
 have heq : lam k j = ([miss n (3 * j - 1), miss n (3 * j - 2), n] ++
  sig n (3 * j - 2) ++ [n] ++ sig n (3 * j - 1) ++ [n]) ++ (sig n (3 * j)).dropLast := rfl
 rw [heq, List.getLast?_append_of_ne_nil _ (_d120 hn)]
 exact _d73? hn (by omega) (by omega)
private theorem _d134? (k i : ℕ) (ρ : List ℕ) :
 (_d127 k i ρ).head? = some (miss (3 * k - 1) (3 * i - 1)) := by
 dsimp [_d127, _L0]
private theorem _d135? (k i : ℕ) (ρ : List ℕ) :
 (_d127 k i ρ).getLast? = some (miss (3 * k - 1) (3 * i - 1)) := by
 dsimp only [_d127]
 rw [show ([miss (3 * k - 1) (3 * i - 1), miss (3 * k - 1) (3 * i - 2), 3 * k - 1] ++
  (sig (3 * k - 1) (3 * i - 2)).dropLast ++ ρ ++ (sig (3 * k - 1) (3 * i)).tail ++
  [3 * k - 1, miss (3 * k - 1) (3 * i), miss (3 * k - 1) (3 * i - 1)]) =
  ([miss (3 * k - 1) (3 * i - 1), miss (3 * k - 1) (3 * i - 2), 3 * k - 1] ++
   (sig (3 * k - 1) (3 * i - 2)).dropLast ++ ρ ++ (sig (3 * k - 1) (3 * i)).tail ++
   [3 * k - 1, miss (3 * k - 1) (3 * i)]) ++ [miss (3 * k - 1) (3 * i - 1)] by
  simp [_L0]]
 rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton]
private theorem _d136 {k : ℕ} (hk : 3 ≤ k) :
 KComplete (Finset.range (3 * k)) 3 (lam1 k) := by
 set n := 3 * k - 1
 have hn : 5 ≤ n := by omega
 intro σ hnd hlen h21
 have hn3 : 3 * k = n + 1 := by omega
 have hmem' : ∀ z ∈ σ, z < n + 1 := fun z hz => by
  have := h21 z hz; rw [_L38, hn3] at this; exact this
 have h18 : ∀ z < n, z ∈ sig n 1 := fun z hz => _d69 hn (Or.inl (by omega)) hz
 have h19 : ∀ z < n, z ∈ sig n 2 := fun z hz => _d69 hn (Or.inl (by omega)) hz
 have h7 : (sig n 2).getLast? = some (n - 1) := by
  dsimp [sig]
  rw [_d54? (by omega), show 0 + n - 1 = n - 1 by omega,
   _L19 (by omega)]
 have h6 : (sig n 1).getLast? = some (n - 1) := by
  dsimp [sig]
  rw [_d54? (by omega), show 0 + n - 1 = n - 1 by omega,
   _L19 (by omega)]
 have h3 : (sig n 2).dropLast.getLast? = some (n - 2) := by
  dsimp [sig]
  rw [_d55 (by omega), _d54? (by omega),
   show 0 + (n - 1) - 1 = n - 2 by omega, _L19 (by omega)]
 have h0 : ∀ z < n - 1, z ∈ (sig n 2).dropLast := by
  intro z hz; dsimp [sig]
  rw [_d55 (by omega), _d51 (by omega) (by omega)]
  refine ⟨by omega, ?_⟩
  rw [Nat.zero_mod, Nat.sub_zero, _L45, _L48, _L46, _L53,
   _L19 (by omega)]
  exact hz
 have h4 : ∀ z < n - 2, z ∈ (sig n 3).dropLast := by
  intro z hz
  rw [_d122 hn (le_refl 3) (by omega),
   _d119 hn (le_refl 3) (by omega), _d119 hn (by omega) (by omega)]
  omega
 have h20 : ∀ z < n + 1, [z].Sublist ([n] ++ sig n 1) := by
  intro z hz
  by_cases hzn : z = n
  · subst hzn; exact _L75 [n] (sig n 1)
  · exact _L126 (_L6.mpr (h18 z (by omega)))
 have h5 : lam1 k = ([n] ++ sig n 1) ++ [n] ++ sig n 2 ++ [n] ++ (sig n 3).dropLast := rfl; rw [h5]
 match σ with
 | [] => exact _L7 _
 | [p1] =>
  have hp1 := hmem' p1 (by simp)
  simpa [_L0] using
   sub5 (h20 p1 hp1) (_L7 [n]) (_L7 (sig n 2))
    (_L7 [n]) (_L7 (sig n 3).dropLast)
 | [p1, p2] =>
  have hp1 := hmem' p1 (by simp)
  have hp2 := hmem' p2 (by simp)
  by_cases h24 : p2 = n
  · subst h24
    simpa [_L0] using
     sub5 (h20 p1 hp1) (List.Sublist.refl [n]) (_L7 (sig n 2))
      (_L7 [n]) (_L7 (sig n 3).dropLast)
  · simpa [_L0] using
     sub5 (h20 p1 hp1) (_L7 [n])
      (_L6.mpr (h19 p2 (by omega)))
      (_L7 [n]) (_L7 (sig n 3).dropLast)
 | [p1, p2, p3] =>
  simp only [_L16, _L3, not_or, _L14,
   not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h12, h13⟩, h23, -⟩
  have hp1 := hmem' p1 (by simp)
  have hp2 := hmem' p2 (by simp)
  have hp3 := hmem' p3 (by simp)
  by_cases h25 : p3 = n
  · subst h25
    have h16 : p2 < n := by omega
    simpa [_L0] using
     sub5 (h20 p1 hp1) (_L7 [n])
      (_L6.mpr (h19 p2 h16)) (List.Sublist.refl [n])
      (_L7 (sig n 3).dropLast)
  · by_cases h17 : p3 < n - 2
    · by_cases h24 : p2 = n
      · subst h24
        simpa [_L0] using
         sub5 (h20 p1 hp1) (List.Sublist.refl [n]) (_L7 (sig n 2))
          (_L7 [n]) (_L6.mpr (h4 p3 h17))
      · simpa [_L0] using
         sub5 (h20 p1 hp1) (_L7 [n])
          (_L6.mpr (h19 p2 (by omega))) (_L7 [n])
          (_L6.mpr (h4 p3 h17))
    · by_cases h24 : p2 = n
      · subst h24
        simpa [_L0] using
         sub5 (h20 p1 hp1) (List.Sublist.refl [n])
          (_L6.mpr (h19 p3 (by omega))) (_L7 [n])
          (_L7 (sig n 3).dropLast)
      · by_cases h14 : p3 = n - 1
        · subst h14
          have h9 : [p2, n - 1].Sublist (sig n 2) :=
           _d124 (_d67 hn) h7 (h19 p2 (by omega)) h23
          simpa [_L0] using
           sub5 (h20 p1 hp1) (_L7 [n])
            h9 (_L7 [n]) (_L7 (sig n 3).dropLast)
        · have h11 : p3 = n - 2 := by omega
          subst h11
          by_cases h10 : p2 = n - 1
          · subst h10
            have h8 : [p1, n - 1].Sublist ([n] ++ sig n 1) := by
             by_cases h22 : p1 = n
             · subst h22
               exact (List.Sublist.refl [n]).append (_L6.mpr (h18 (n - 1) (by omega)))
             · exact _L126
                (_d124 (_d67 hn) h6 (h18 p1 (by omega)) h12)
            simpa [_L0] using
             sub5 h8 (_L7 [n])
              (_L6.mpr (h19 (n - 2) (by omega))) (_L7 [n])
              (_L7 (sig n 3).dropLast)
          · have h15 : [p2, n - 2].Sublist ((sig n 2).dropLast) :=
             _d124 (_d120 hn) h3
              (h0 p2 (by omega)) h23
            have h9 : [p2, n - 2].Sublist (sig n 2) := h15.trans (_L163 _)
            simpa [_L0] using
             sub5 (h20 p1 hp1) (_L7 [n])
              h9 (_L7 [n]) (_L7 (sig n 3).dropLast)
 | _ :: _ :: _ :: _ :: _ =>
  simp at hlen
private theorem _d137 {k j : ℕ} (hk : 3 ≤ k) (hj2 : 2 ≤ j) (hjk : j ≤ k - 1) :
 KComplete (Finset.range (3 * k)) 3 (lam k j) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 let a := miss n (3 * j - 2); let b := miss n (3 * j - 1); let c := miss n (3 * j); let d := miss n (3 * j + 1)
 have h33 : a = n + 4 - 3 * j := by
  simpa [a, show n + 2 - (3 * j - 2) = n + 4 - 3 * j by omega] using
   _d119 hn (by omega : 3 ≤ 3 * j - 2) (by omega : 3 * j - 2 ≤ n + 2)
 have h34 : b = n + 3 - 3 * j := by
  simpa [b, show n + 2 - (3 * j - 1) = n + 3 - 3 * j by omega] using
   _d119 hn (by omega : 3 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ n + 2)
 have h35 : c = n + 2 - 3 * j := _d119 hn (by omega : 3 ≤ 3 * j) (by omega : 3 * j ≤ n + 2)
 have h36 : d = n + 1 - 3 * j := by
  simpa [d, show n + 2 - (3 * j + 1) = n + 1 - 3 * j by omega] using
   _d119 hn (by omega : 3 ≤ 3 * j + 1) (by omega : 3 * j + 1 ≤ n + 2)
 have h37 : a < n := _d63 (by omega)
 have h38 : b < n := _d63 (by omega)
 have h39 : c < n := _d63 (by omega)
 have h40 : d < n := _d63 (by omega)
 have h20 : a ≠ b := by omega
 have h21 : a ≠ c := by omega
 have h22 : a ≠ d := by omega
 have h24 : b ≠ c := by omega
 have h25 : b ≠ d := by omega
 have h26 : c ≠ d := by omega
 have h15 : ∀ z, z ∈ sig n (3 * j - 2) ↔ z < n ∧ z ≠ a :=
  fun z => _d70 hn (by omega) (by omega)
 have h16 : ∀ z, z ∈ sig n (3 * j - 1) ↔ z < n ∧ z ≠ b :=
  fun z => _d70 hn (by omega) (by omega)
 have h17 : ∀ z, z ∈ (sig n (3 * j)).dropLast ↔ z < n ∧ z ≠ c ∧ z ≠ d :=
  fun z => _d122 hn (by omega) (by omega)
 have h28 : (sig n (3 * j - 2)).getLast? = some b := by
  simpa [b, show 3 * j - 2 + 1 = 3 * j - 1 by omega] using
   _d72? hn (by omega : 2 ≤ 3 * j - 2) (by omega : 3 * j - 2 ≤ n - 1)
 have h6 : (sig n (3 * j - 2)).dropLast.getLast? = some c := by
  simpa [c, show 3 * j - 2 + 2 = 3 * j by omega] using
   _d73? hn (by omega : 3 ≤ 3 * j - 2) (by omega : 3 * j - 2 ≤ n - 1)
 have h30 : (sig n (3 * j - 1)).head? = some a := by
  simpa [a, show 3 * j - 1 - 1 = 3 * j - 2 by omega] using
   _d71? hn (by omega : 3 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ n)
 have h29 : (sig n (3 * j - 1)).getLast? = some c := by
  simpa [c, show 3 * j - 1 + 1 = 3 * j by omega] using
   _d72? hn (by omega : 2 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ n - 1)
 have h7 : (sig n (3 * j - 1)).dropLast.getLast? = some d := by
  simpa [d, show 3 * j - 1 + 2 = 3 * j + 1 by omega] using
   _d73? hn (by omega : 3 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ n - 1)
 have h4 : ∀ z, z ∈ (sig n (3 * j - 1)).dropLast ↔ z < n ∧ z ≠ b ∧ z ≠ c :=
  fun z => by
   simpa [b, c, show 3 * j - 1 + 1 = 3 * j by omega] using
    _d122 hn (by omega : 3 ≤ 3 * j - 1) (by omega : 3 * j - 1 ≤ n - 1)
 have h0 : ∀ z, z ∈ (sig n (3 * j - 2)).dropLast ↔ z < n ∧ z ≠ a ∧ z ≠ b :=
  fun z => by
   simpa [a, b, show 3 * j - 2 + 1 = 3 * j - 1 by omega] using
    _d122 hn (by omega : 3 ≤ 3 * j - 2) (by omega : 3 * j - 2 ≤ n - 1)
 have h5 : ∀ z < n + 1, [z].Sublist ([a, n] ++ sig n (3 * j - 2)) := by
  intro z hz
  by_cases hza : z = a
  · subst hza; exact _L169 (by simp)
  · by_cases hzn : z = n
    · subst hzn; exact _L169 (by simp)
    · exact _L126
       (_L6.mpr ((h15 z).mpr ⟨by omega, hza⟩))
 have h14 : lam k j =
  [b] ++ [a, n] ++ sig n (3 * j - 2) ++ [n] ++ sig n (3 * j - 1) ++ [n] ++
   (sig n (3 * j)).dropLast := by
  simp [lam, a, b, ← hn_eq, _L0]
 intro σ hnd hlen h47
 have hmem' : ∀ z ∈ σ, z < n + 1 := fun z hz => by
  have := h47 z hz
  rw [_L38, show 3 * k = n + 1 by omega] at this
  exact this
 rw [h14]
 match σ with
 | [] => exact _L7 _
 | [p1] =>
  have hp1 := hmem' p1 (by simp)
  rcases _L40.mp (h5 p1 hp1) with ⟨u1, u2, heq, hu1, hu2⟩
  simpa [← heq, _L0] using
   sub7 (_L7 [b]) hu1 hu2 (_L7 [n])
    (_L7 (sig n (3 * j - 1))) (_L7 [n])
    (_L7 (sig n (3 * j)).dropLast)
 | [p1, p2] =>
  have h48 := hnd; simp only [_L16, _L11, _L14, not_false_eq_true] at h48; have h12 : p1 ≠ p2 := h48.1
  have hp1 := hmem' p1 (by simp)
  have hp2 := hmem' p2 (by simp)
  rcases _L40.mp (h5 p1 hp1) with ⟨u1, u2, heq, hu1, hu2⟩
  by_cases h52 : p2 = b
  · subst h52
    simpa [← heq, _L0] using
     sub7 (_L7 [b]) hu1 hu2 (_L7 [n])
      (_L7 (sig n (3 * j - 1))) (_L7 [n])
      (_L6.mpr ((h17 b).mpr ⟨h38, h24, h25⟩))
  · by_cases h54 : p2 = n
    · subst h54
      simpa [← heq, _L0] using
       sub7 (_L7 [b]) hu1 hu2 (List.Sublist.refl [n])
        (_L7 (sig n (3 * j - 1))) (_L7 [n])
        (_L7 (sig n (3 * j)).dropLast)
    · simpa [← heq, _L0] using
       sub7 (_L7 [b]) hu1 hu2 (_L7 [n])
        (_L6.mpr ((h16 p2).mpr ⟨by omega, h52⟩))
        (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
 | [p1, p2, p3] =>
  simp only [_L16, _L3, not_or, _L14,
   not_false_eq_true, and_true] at hnd
  rcases hnd with ⟨⟨h12, h13⟩, h23, -⟩
  have hp1 := hmem' p1 (by simp)
  have hp2 := hmem' p2 (by simp)
  have hp3 := hmem' p3 (by simp)
  by_cases h49 : p1 = b
  · subst h49
    rcases _L40.mp (h5 p2 hp2) with ⟨u1, u2, h46, hu1, hu2⟩
    by_cases h56 : p3 = n
    · subst h56
      simpa [← h46, _L0] using
       sub7 (List.Sublist.refl [b]) hu1 hu2 (List.Sublist.refl [n])
        (_L7 (sig n (3 * j - 1))) (_L7 [n])
        (_L7 (sig n (3 * j)).dropLast)
    · simpa [← h46, _L0] using
       sub7 (List.Sublist.refl [b]) hu1 hu2 (_L7 [n])
        (_L6.mpr ((h16 p3).mpr ⟨by omega, Ne.symm h13⟩))
        (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
  · by_cases h52 : p2 = b
    · subst h52
      have h10 : [p3].Sublist ([n] ++ sig n (3 * j - 1)) := by
       by_cases h56 : p3 = n
       · subst h56; exact _L75 [n] _
       · exact _L126
          (_L6.mpr ((h16 p3).mpr ⟨by omega, Ne.symm h23⟩))
      rcases _L40.mp h10 with ⟨v1, v2, hv, hv1, hv2⟩
      by_cases h41 : p1 = a ∨ p1 = n
      · have hu1 : [p1].Sublist [a, n] := by
         rcases h41 with rfl | rfl <;> simp
        simpa [← hv, _L0] using
         sub7 (_L7 [b]) hu1
          (_L6.mpr ((h15 b).mpr ⟨h38, h20.symm⟩))
          hv1 hv2 (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
      · have h43 : p1 ≠ a ∧ p1 ≠ n := not_or.mp h41
        have h11 : [p1, b].Sublist (sig n (3 * j - 2)) :=
         _d124 (_d67 hn) h28
          ((h15 p1).mpr ⟨by omega, h43.1⟩) h49
        simpa [← hv, _L0] using
         sub7 (_L7 [b]) (_L7 [a, n]) h11
          hv1 hv2 (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
    · by_cases h55 : p3 = b
      · subst h55
        rcases _L40.mp (h5 p1 hp1) with ⟨u1, u2, h45, hu1, hu2⟩
        have h9 : [p2].Sublist ([n] ++ sig n (3 * j - 1)) := by
         by_cases h54 : p2 = n
         · subst h54; exact _L75 [n] _
         · exact _L126
            (_L6.mpr ((h16 p2).mpr ⟨by omega, h52⟩))
        rcases _L40.mp h9 with ⟨v1, v2, hv, hv1, hv2⟩
        simpa [← h45, ← hv, _L0] using
         sub7 (_L7 [b]) hu1 hu2 hv1 hv2 (_L7 [n])
          (_L6.mpr ((h17 b).mpr ⟨h38, h24, h25⟩))
      · by_cases h56 : p3 = n
        · subst h56
          rcases _L40.mp (h5 p1 hp1) with ⟨u1, u2, h45, hu1, hu2⟩
          simpa [← h45, _L0] using
           sub7 (_L7 [b]) hu1 hu2 (_L7 [n])
            (_L6.mpr ((h16 p2).mpr ⟨by omega, h52⟩))
            (List.Sublist.refl [n]) (_L7 (sig n (3 * j)).dropLast)
        · by_cases h42 : p3 = c ∨ p3 = d
          · have h27 : p3 < n := by omega
            by_cases h54 : p2 = n
            · subst h54
              rcases _L40.mp (h5 p1 hp1) with ⟨u1, u2, h45, hu1, hu2⟩
              simpa [← h45, _L0] using
               sub7 (_L7 [b]) hu1 hu2 (List.Sublist.refl [n])
                (_L6.mpr ((h16 p3).mpr ⟨h27, h55⟩))
                (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
            · by_cases h51 : p2 = a
              · subst h51
                have h8 : [p1].Sublist (sig n (3 * j - 2) ++ [n]) := by
                 by_cases h50 : p1 = n
                 · subst h50; exact _L93 _ [n]
                 · exact _L169
                    (_L6.mpr ((h15 p1).mpr ⟨by omega, h12⟩))
                rcases _L40.mp h8 with ⟨v1, v2, hv, hv1, hv2⟩
                have h19 : [a, p3].Sublist (sig n (3 * j - 1)) :=
                 _d125 h30 ((h16 p3).mpr ⟨h27, h55⟩)
                  (Ne.symm h23)
                simpa [← hv, _L0] using
                 sub7 (_L7 [b]) (_L7 [a, n]) hv1 hv2 h19
                  (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
              · by_cases h41 : p1 = a ∨ p1 = n
                · have hu1 : [p1].Sublist [a, n] := by
                   rcases h41 with rfl | rfl <;> simp
                  simpa [_L0] using
                   sub7 (_L7 [b]) hu1
                    (_L6.mpr ((h15 p2).mpr ⟨by omega, h51⟩))
                    (_L7 [n])
                    (_L6.mpr ((h16 p3).mpr ⟨h27, h55⟩))
                    (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
                · have h43 : p1 ≠ a ∧ p1 ≠ n := not_or.mp h41
                  rcases h42 with rfl | rfl
                  · have h19 : [p2, c].Sublist (sig n (3 * j - 1)) :=
                     _d124 (_d67 hn) h29
                      ((h16 p2).mpr ⟨by omega, h52⟩) h23
                    simpa [_L0] using
                     sub7 (_L7 [b]) (_L7 [a, n])
                      (_L6.mpr ((h15 p1).mpr ⟨by omega, h43.1⟩))
                      (_L7 [n]) h19 (_L7 [n])
                      (_L7 (sig n (3 * j)).dropLast)
                  · by_cases h53 : p2 = c
                    · subst h53
                      have h31 : [p1, c].Sublist (sig n (3 * j - 2)).dropLast :=
                       _d124 (_d120 hn) h6
                        ((h0 p1).mpr ⟨by omega, h43.1, h49⟩) h12
                      have h18 : [p1, c].Sublist (sig n (3 * j - 2)) :=
                       h31.trans (_L163 _)
                      simpa [_L0] using
                       sub7 (_L7 [b]) (_L7 [a, n]) h18
                        (_L7 [n])
                        (_L6.mpr ((h16 d).mpr ⟨h40, h25.symm⟩))
                        (_L7 [n]) (_L7 (sig n (3 * j)).dropLast)
                    · have h32 : [p2, d].Sublist (sig n (3 * j - 1)).dropLast :=
                       _d124 (_d120 hn) h7
                        ((h4 p2).mpr ⟨by omega, h52, h53⟩) h23
                      have h19 : [p2, d].Sublist (sig n (3 * j - 1)) :=
                       h32.trans (_L163 _)
                      simpa [_L0] using
                       sub7 (_L7 [b]) (_L7 [a, n])
                        (_L6.mpr ((h15 p1).mpr ⟨by omega, h43.1⟩))
                        (_L7 [n]) h19 (_L7 [n])
                        (_L7 (sig n (3 * j)).dropLast)
          · have h44 : p3 ≠ c ∧ p3 ≠ d := not_or.mp h42
            rcases _L40.mp (h5 p1 hp1) with ⟨u1, u2, h45, hu1, hu2⟩
            have h9 : [p2].Sublist ([n] ++ sig n (3 * j - 1)) := by
             by_cases h54 : p2 = n
             · subst h54; exact _L75 [n] _
             · exact _L126
                (_L6.mpr ((h16 p2).mpr ⟨by omega, h52⟩))
            rcases _L40.mp h9 with ⟨v1, v2, hv, hv1, hv2⟩
            simpa [← h45, ← hv, _L0] using
             sub7 (_L7 [b]) hu1 hu2 hv1 hv2 (_L7 [n])
              (_L6.mpr ((h17 p3).mpr ⟨by omega, h44.1, h44.2⟩))
 | _ :: _ :: _ :: _ :: _ =>
  simp at hlen
private theorem _d138 {A : Finset ℕ} {s : List ℕ}
 (h : ∀ a ∈ A, a ∈ s) : KComplete A 1 s := by
 intro σ _ hlen hmem
 cases σ with
 | nil => exact _L7 s
 | cons a t =>
  cases t with
  | nil => exact _L6.mpr (h a (hmem a _L12))
  | cons _ _ => simp at hlen
private theorem _d139 {k i : ℕ} (hk : 3 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k - 1)
 (ρ : List ℕ) (hρmem : ∀ z, z ∈ ρ ↔ z ∈ _d78 k (2 * i - 1)) :
 KComplete (Finset.range (3 * k)) 3 (_d127 k i ρ) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 let L := [miss n (3 * i - 1), miss n (3 * i - 2), n] ++ (sig n (3 * i - 2)).dropLast; let R := (sig n (3 * i)).tail ++ [n, miss n (3 * i), miss n (3 * i - 1)]
 have h0 : _d127 k i ρ = L ++ ρ ++ R := by simp [_d127, L, R, ← hn_eq, _L0]
 have hL : KComplete (Finset.range (3 * k)) 1 L := by
  apply _d138
  intro z hz; rw [_L38] at hz; have h1 : L = [miss n (3 * i - 1), miss n (3 * i - 2), n] ++ (sig n (3 * i - 2)).dropLast := rfl; rw [h1, _L8]
  by_cases hzn : z = n
  · left; subst hzn; simp
  · by_cases hm1 : z = miss n (3 * i - 1)
    · left; subst hm1; simp
    · by_cases hm2 : z = miss n (3 * i - 2)
      · left; subst hm2; simp
      · right
        rw [_d122 hn (by omega : 3 ≤ 3 * i - 2) (by omega : 3 * i - 2 ≤ n - 1),
         show 3 * i - 2 + 1 = 3 * i - 1 by omega]
        exact ⟨by omega, hm2, hm1⟩
 have hρ : KComplete (Finset.range (3 * k)) 1 ρ := by
  apply _d138
  intro z hz; rw [_L38] at hz; rw [hρmem, _d100 hk hi2 hik, ← hn_eq]
  by_cases hzn : z = n
  · subst hzn; simp
  · by_cases hm1 : z = miss n (3 * i - 1)
    · subst hm1; simp
    · simp only [_L8, _L3, _L14, or_false]
      left; right
      exact (_d70 hn (by omega) (by omega)).mpr ⟨by omega, hm1⟩
 have hR : KComplete (Finset.range (3 * k)) 1 R := by
  apply _d138
  intro z hz; rw [_L38] at hz; dsimp [R]; rw [_L8]
  by_cases hzn : z = n
  · right; subst hzn; simp
  · by_cases hm0 : z = miss n (3 * i)
    · right; subst hm0; simp
    · by_cases hm1 : z = miss n (3 * i - 1)
      · right; subst hm1; simp
      · left
        rw [_d123 hn (by omega : 3 ≤ 3 * i) (by omega : 3 * i ≤ n - 1)]
        exact ⟨by omega, hm0, hm1⟩
 rw [h0, show (3 : ℕ) = 1 + 1 + 1 from rfl]
 exact _d13 (_d13 hL hρ) hR
private theorem _d140 {A : Finset ℕ} (blocks : List (List ℕ))
 (h0 : ∀ b ∈ blocks, KComplete A 3 b) :
 KComplete A (3 * blocks.length) blocks.flatten := by
 induction blocks with
 | nil =>
  intro σ _ hlen _
  cases σ with
  | nil => exact _L7 _
  | cons _ _ => simp at hlen
 | cons b rest ih =>
  simp only [_L34, _L61, Nat.mul_succ, Nat.add_comm _ 3]
  have hb := h0 b _L12
  have hr := ih (fun u hu => h0 u (_L67 b hu))
  exact _d13 hb hr
private theorem _d141 {blocks : List (List ℕ)}
 (hbs : blocks ≠ []) (hne : ∀ s ∈ blocks, s ≠ []) :
 _d31 blocks ≠ [] := by
 induction blocks with
 | nil => contradiction
 | cons b rest ih =>
  cases rest with
  | nil => exact hne b _L12
  | cons b2 rest2 =>
   dsimp [_d31]
   exact List.append_ne_nil_of_right_ne_nil _
    (ih (by simp) (fun u hu => hne u (_L67 b hu)))
private theorem _d142? {blocks : List (List ℕ)}
 (hbs : blocks ≠ []) (h2 : ∀ s ∈ blocks, 2 ≤ s.length) :
 (_d31 blocks).head? = blocks.head?.bind List.head? := by
 induction blocks with
 | nil => contradiction
 | cons b rest _ =>
  cases rest with
  | nil => simp [_d31]
  | cons b2 rest2 =>
   dsimp [_d31]; have h1 : 2 ≤ b.length := h2 b _L12
   have h0 : b.dropLast ≠ [] := by
    rw [← _L70, _L124]
    omega
   rw [List.head?_append_of_ne_nil _ h0]
   cases b with
   | nil => simp at h1
   | cons x t =>
    cases t with
    | nil => simp at h1
    | cons y t2 => simp
private theorem _d143 {xs ys : List (List ℕ)}
 (hxs : xs ≠ []) (h5 : ∀ s ∈ xs, s ≠ []) (hys : ys ≠ []) :
 _d31 (xs ++ ys) = (_d31 xs).dropLast ++ _d31 ys := by
 induction xs with
 | nil => contradiction
 | cons x rest ih =>
  cases rest with
  | nil =>
   cases ys with
   | nil => contradiction
   | cons y ys' => simp [_d31]
  | cons x2 rest2 =>
   rw [_L31]
   have h4 : x2 :: rest2 ≠ [] := by simp
   have h3 : ∀ s ∈ x2 :: rest2, s ≠ [] := fun s hs => h5 s (_L67 x hs)
   have h0 : _d31 (x2 :: rest2) ≠ [] := _d141 h4 h3
   have h1 : _d31 (x :: (x2 :: rest2 ++ ys)) =
    x.dropLast ++ _d31 ((x2 :: rest2) ++ ys) := by
    cases h : x2 :: rest2 ++ ys with
    | nil =>
     have : (x2 :: rest2 ++ ys).length = 0 := by rw [h]; rfl
     simp at this
    | cons z zs => simp [_d31]
   rw [h1, ih h4 h3]
   have h2 : _d31 (x :: x2 :: rest2) = x.dropLast ++ _d31 (x2 :: rest2) := rfl; rw [h2, _L164 h0, _L0]
private theorem _d144 (f : ℕ → ℕ) (blocks : List (List ℕ))
 (h12 : ∀ s ∈ blocks, 2 ≤ s.length)
 (h9 : ∀ (i : ℕ) (hi : i + 1 < blocks.length),
  ∃ a, (blocks[i]'(by omega)).getLast? = some a ∧ (blocks[i + 1]'hi).head? = some a) :
 _d31 (blocks.reverse.map (fun s => s.reverse.map f)) =
  (_d31 blocks).reverse.map f := by
 induction blocks with
 | nil => simp [_d31]
 | cons b rest ih =>
  cases rest with
  | nil => simp [_d31]
  | cons b2 rest2 =>
   have h1 : ∀ s ∈ b2 :: rest2, 2 ≤ s.length :=
    fun s hs => h12 s (_L67 b hs)
   have h0 : ∀ (i : ℕ) (hi : i + 1 < (b2 :: rest2).length),
    ∃ a, ((b2 :: rest2)[i]'(by omega)).getLast? = some a ∧
     ((b2 :: rest2)[i + 1]'hi).head? = some a :=
    fun i hi => h9 (i + 1) (by simpa using _L156 hi 1)
   have h7 : ((b2 :: rest2).reverse.map (fun s => s.reverse.map f)) ≠ [] := by simp
   have h6 : ∀ s ∈ (b2 :: rest2).reverse.map (fun s => s.reverse.map f), s ≠ [] := by
    intro s hs; rw [_L50] at hs
    rcases hs with ⟨u, hu, rfl⟩
    have := h1 u (_L42.mp hu); rw [← _L70, _L41, _L71]; omega
   rw [_L62, _L47, _L58, _L69,
    _d143 h7 h6 (by simp),
    ih h1 h0, show _d31 [b.reverse.map f] = b.reverse.map f by rfl]
   rcases h9 0 (by simp) with ⟨a, h4, h2⟩
   simp only [_L84, _L66] at h4 h2
   have h11 : b ≠ [] := by
    have := h12 b _L12; rw [← _L70]; omega
   have h10 : b.dropLast ++ [a] = b := by
    have hl := _L68 h11
    have ha : b.getLast h11 = a :=
     Option.some.inj ((List.getLast?_eq_some_getLast h11).symm.trans h4)
    rwa [ha] at hl
   have h8 : (_d31 (b2 :: rest2)).head? = some a := by
    rw [_d142? (by simp) h1]
    simpa using h2
   have h3 : ∃ tl, _d31 (b2 :: rest2) = a :: tl := by
    cases hcb : _d31 (b2 :: rest2) with
    | nil => rw [hcb] at h8; simp at h8
    | cons x tl =>
     rw [hcb] at h8
     simp only [List.head?_cons, Option.some.injEq] at h8
     subst h8; exact ⟨tl, rfl⟩
   rcases h3 with ⟨tl, htl⟩
   have h5 : _d31 (b :: b2 :: rest2) = b.dropLast ++ _d31 (b2 :: rest2) := rfl; rw [h5, htl, _L62, _L47, List.map_singleton, List.dropLast_concat]
   conv_rhs => rw [← _L28, ← _L0, h10]
   rw [_L27, _L47]
private def _d145 (k i : ℕ) : List (List ℕ) :=
 [lam1 k] ++ (List.range' 2 (i - 2)).map (lam k)
private def _d146 (k i : ℕ) : List (List ℕ) :=
 (_d145 k (k + 1 - i)).reverse.map (fun b => b.reverse.map (_d57 (3 * k - 1)))
private def _d147 (k i : ℕ) (ρ : List ℕ) : List (List ℕ) :=
 _d145 k i ++ [_d127 k i ρ] ++ _d146 k i
private theorem _d148 (k i : ℕ) (hi2 : 2 ≤ i) :
 (_d145 k i).length = i - 1 := by
 simp only [_d145, _L5, _L15, _L41, _L74]
 omega
private theorem _d149 {k m : ℕ} (hk : 3 ≤ k) :
 ∀ s ∈ _d145 k m, 2 ≤ s.length := by
 intro s hs; simp only [_d145, _L8, _L11, _L50, _L101] at hs
 rcases hs with rfl | ⟨j, _, rfl⟩
 · exact _d128 hk
 · exact _d129 hk
private theorem _d150 {k m : ℕ} (hk : 3 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ k) :
 ∀ (t : ℕ) (ht : t + 1 < (_d145 k m).length),
  ∃ a, ((_d145 k m)[t]'(by omega)).getLast? = some a ∧
   ((_d145 k m)[t + 1]'ht).head? = some a := by
 intro t ht; rw [_d148 k m hm2] at ht
 cases t with
 | zero =>
  refine ⟨miss (3 * k - 1) 5, ?_, ?_⟩
  · simp only [_d145, _L28, _L84]
    exact _d131? hk
  · simp only [_d145, _L28, _L66, _L32,
     _L54, Nat.mul_zero, Nat.add_zero]
    exact _d132? k 2
 | succ s =>
  refine ⟨miss (3 * k - 1) (3 * (s + 2) + 2), ?_, ?_⟩
  · simp only [_d145, _L28, _L66, _L32,
     _L54, Nat.one_mul]
    rw [show 2 + s = s + 2 by omega]
    exact _d133? hk (by omega) (by omega)
  · simp only [_d145, _L28, _L66, _L32,
     _L54, Nat.one_mul]
    rw [show 2 + (s + 1) = s + 3 by omega, _d132?, show 3 * (s + 3) - 1 = 3 * (s + 2) + 2 by omega]
private theorem _d151?_getLast? {k m : ℕ} (hk : 3 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ k) :
 ((_d145 k m).getLast?).bind List.getLast? = some (miss (3 * k - 1) (3 * m - 1)) := by
 by_cases h1 : m = 2
 · subst h1
   simp only [_d145, Nat.sub_self, List.range'_zero, _L69, _L25,
    List.getLast?_singleton, Option.bind_some]
   exact _d131? hk
 · have h0 : (List.range' 2 (m - 2)).map (lam k) ≠ [] := by
    simp [_L139]; omega
   dsimp only [_d145]; rw [List.getLast?_append_of_ne_nil [lam1 k] h0, List.getLast?_eq_getElem?]; simp only [_L41, _L74]
   rw [List.getElem?_eq_getElem (by simp; omega), _L32, _L54]
   simp only [Nat.one_mul, Option.bind_some]
   rw [show 2 + (m - 2 - 1) = m - 1 by omega, _d133? hk (by omega) (by omega),
    show 3 * (m - 1) + 2 = 3 * m - 1 by omega]
private theorem _d152 {k m : ℕ} (hk : 3 ≤ k) (hm2 : 2 ≤ m) (hmk : m ≤ k) :
 _d31 (_d145 k m) =
  [3 * k - 1] ++
   (List.range' 1 (3 * m - 4)).flatMap (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) ++
   (sig (3 * k - 1) (3 * m - 3)).dropLast := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h9 : ∃ d, m = d + 2 := ⟨m - 2, by omega⟩
 rcases h9 with ⟨d, rfl⟩
 clear hm2
 induction d with
 | zero =>
  have h0 : _d145 k (0 + 2) = [lam1 k] := by simp [_d145]
  have h12 : (List.range' 1 (3 * (0 + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) =
   sig n 1 ++ [n] ++ sig n 2 ++ [n] := by
   rw [show 3 * (0 + 2) - 4 = 2 by rfl, _L59, _L79]
   simp [_L0]
  rw [h0, show _d31 [lam1 k] = lam1 k by rfl, h12, show 3 * (0 + 2) - 3 = 3 by rfl]
  simp [lam1, ← hn_eq, _L0]
 | succ d ih =>
  have ih' := ih (by omega)
  have h5 : _d145 k (d + 1 + 2) = _d145 k (d + 2) ++ [lam k (d + 2)] := by
   dsimp only [_d145]
   rw [show d + 1 + 2 - 2 = (d + 2 - 2) + 1 by omega, _d96 2 (d + 2 - 2) 1,
    _L47, _L0, show d + 2 - 2 = d by omega, Nat.add_comm 2 d]
   simp
  have h10 : _d145 k (d + 2) ≠ [] := by simp [_d145]
  have h8 : ∀ s ∈ _d145 k (d + 2), s ≠ [] := fun s hs => by
   have := _d149 hk s hs; rw [← _L70]; omega
  rw [h5, _d143 h10 h8 (by simp),
   show _d31 [lam k (d + 2)] = lam k (d + 2) by rfl, ih']
  have h6 :
   ([n] ++ (List.range' 1 (3 * (d + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * (d + 2) - 3)).dropLast).dropLast =
   [n] ++ (List.range' 1 (3 * (d + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    ((sig n (3 * (d + 2) - 3)).dropLast).dropLast := by
   rw [_L164 (_d120 hn)]
  rw [h6]
  dsimp only [lam]; rw [← hn_eq]
  have h3 : ((sig n (3 * (d + 2) - 3)).dropLast).dropLast ++ [miss n (3 * (d + 2) - 1)] =
   (sig n (3 * (d + 2) - 3)).dropLast := by
   have h7 := _d120 (n := n) (i := 3 * (d + 2) - 3) hn; have hl := _L68 h7
   have hgl := _d73? hn (by omega : 3 ≤ 3 * (d + 2) - 3) (by omega : 3 * (d + 2) - 3 ≤ n - 1)
   have heq : (sig n (3 * (d + 2) - 3)).dropLast.getLast h7 = miss n (3 * (d + 2) - 1) := by
    have h1 := Option.some.inj ((List.getLast?_eq_some_getLast h7).symm.trans hgl)
    simpa [show 3 * (d + 2) - 3 + 2 = 3 * (d + 2) - 1 by omega] using h1
   rwa [heq] at hl
  have h4 : (sig n (3 * (d + 2) - 3)).dropLast ++ [miss n (3 * (d + 2) - 2)] =
   sig n (3 * (d + 2) - 3) := by
   have := _d94 hn (by omega : 3 ≤ 3 * (d + 2) - 3) (by omega : 3 * (d + 2) - 3 ≤ n - 1)
   rwa [show 3 * (d + 2) - 3 + 1 = 3 * (d + 2) - 2 by omega] at this
  have h2 :
   (List.range' 1 (3 * (d + 1 + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) =
   (List.range' 1 (3 * (d + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * (d + 2) - 3) ++ [n] ++ sig n (3 * (d + 2) - 2) ++ [n] ++
     sig n (3 * (d + 2) - 1) ++ [n]) := by
   have h13 : 3 * (d + 1 + 2) - 4 = (3 * (d + 2) - 4) + 3 := by omega
   rw [h13, _d96 1 (3 * (d + 2) - 4) 3, _L49]
   congr 1
   rw [show 1 + (3 * (d + 2) - 4) = 3 * (d + 2) - 3 by omega,
    _L59, _L59, _L79,
    show 3 * (d + 2) - 3 + 1 = 3 * (d + 2) - 2 by omega,
    show 3 * (d + 2) - 2 + 1 = 3 * (d + 2) - 1 by omega]
   simp [_L0]
  rw [h2, show 3 * (d + 1 + 2) - 3 = 3 * (d + 2) by omega]
  have h11 :
   ([n] ++ (List.range' 1 (3 * (d + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    ((sig n (3 * (d + 2) - 3)).dropLast).dropLast) ++
    ([miss n (3 * (d + 2) - 1), miss n (3 * (d + 2) - 2), n] ++
     sig n (3 * (d + 2) - 2) ++ [n] ++ sig n (3 * (d + 2) - 1) ++ [n] ++
     (sig n (3 * (d + 2))).dropLast) =
   [n] ++ (List.range' 1 (3 * (d + 2) - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    ((((((sig n (3 * (d + 2) - 3)).dropLast).dropLast ++ [miss n (3 * (d + 2) - 1)]) ++
     [miss n (3 * (d + 2) - 2)]) ++ [n]) ++ sig n (3 * (d + 2) - 2) ++ [n] ++
     sig n (3 * (d + 2) - 1) ++ [n]) ++ (sig n (3 * (d + 2))).dropLast := by
   simp [_L0]
  rw [h11, h3, h4]
  simp [_L0]
private theorem _d153 {n a m : ℕ} (hn : 5 ≤ n) (ha : 1 ≤ a) (hm : a + m ≤ n + 2) :
 ([n] ++ (List.range' a m).flatMap (fun idx => sig n idx ++ [n])).reverse.map (_d57 n) =
  [n] ++ (List.range' (n + 3 - (a + m)) m).flatMap (fun idx => sig n idx ++ [n]) := by
 have hpi : _d57 n n = n := _d59 (le_refl n)
 induction m with
 | zero => simp [hpi]
 | succ m ih =>
  have ih' := ih (by omega)
  rw [_d96 a m 1, _L49, _L79, _L82,
   _L85, _L25, ← _L0, _L27,
   _L27, _L47, _L47, ih']
  simp only [_L62, _L77, _L23, _L58, _L69, hpi]
  rw [_d75 hn (by omega) (by omega)]
  rw [show n + 3 - (a + (m + 1)) = n + 2 - (a + m) by omega,
   show m + 1 = 1 + m by omega, _d96 (n + 2 - (a + m)) 1 m, _L49,
   _L79, _L82, _L85, _L25,
   show n + 2 - (a + m) + 1 = n + 3 - (a + m) by omega]
  simp [_L0]
private theorem _d154 {k i : ℕ} (hk : 3 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k - 1) :
 _d31 (_d146 k i) =
  (sig (3 * k - 1) (3 * i + 1)).tail ++ [3 * k - 1] ++
   (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap
    (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 let i' := k + 1 - i
 have h0 : 2 ≤ i' := by omega
 have h1 : i' ≤ k := by omega
 dsimp only [_d146]
 rw [← hn_eq, _d144 (_d57 n) (_d145 k i') (_d149 hk)
  (_d150 hk h0 h1), _d152 hk h0 h1, ← hn_eq]
 rw [_L27, _L47, _d126, List.map_tail,
  _d75 hn (by omega) (by omega),
  _d153 hn (le_refl 1) (by omega)]
 rw [show n + 2 - (3 * i' - 3) = 3 * i + 1 by omega,
  show 3 * i' - 4 = 3 * k - 3 * i - 1 by omega,
  show n + 3 - (1 + (3 * k - 3 * i - 1)) = 3 * i + 2 by omega,
  _L0]
private theorem _d155 {k i : ℕ} (hk : 3 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k - 1) :
 ((_d79 k).take (2 * i - 1)).flatten =
  [3 * k - 1] ++
   (List.range' 1 (3 * i - 3)).flatMap (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) ++
   (sig (3 * k - 1) (3 * i - 2)).dropLast := by
 set n := 3 * k - 1 with hn_eq
 have h7 : (_d79 k).take (2 * i - 1) =
  [_d78 k 0, _d78 k 1, _d78 k 2] ++ _d99 k 2 i := by
  have h2 : List.range' 2 (k - 3) = List.range' 2 (i - 2) ++ List.range' i (k - 1 - i) := by
   have h8 : k - 3 = (i - 2) + (k - 1 - i) := by omega
   rw [h8, _d96 2 (i - 2)]
   congr 2; omega
  let pref := _d78 k 0 :: _d78 k 1 :: _d78 k 2 ::
   (List.range' 2 (i - 2)).flatMap (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)])
  let suff :=
   (List.range' i (k - 1 - i)).flatMap (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)]) ++
    [_d78 k (2 * k - 3), _d78 k (2 * k - 2), _d78 k (2 * k - 1), _d78 k (2 * k)]
  have h0 : pref.length = 2 * i - 1 := by
   have hc : (List.range' 2 (i - 2)).map (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)].length) =
    List.replicate (i - 2) 2 := by
    apply _L81 <;> simp
   have hfm : ((List.range' 2 (i - 2)).flatMap
    (fun x => [_d78 k (2 * x - 1), _d78 k (2 * x)])).length = 2 * (i - 2) := by
    rw [_L140, hc, _L141, smul_eq_mul]
    omega
   simp only [pref, _L34, hfm]
   omega
  have h3 : _d79 k = pref ++ suff := by
   dsimp [_d79, pref, suff]; rw [_d98 k hk, h2]; simp [List.map_flatMap, _L0]
  rw [h3, _L88 h0.ge, List.take_of_length_le h0.le]
  dsimp only [pref, _d99]
  simp
 rw [h7]
 simp only [_L111, _L61, _L112, _L25]
 have h4 : _d78 k 0 = [n] ++ sig n 1 := by dsimp only [_d78]; rw [if_pos rfl]
 have h5 : _d78 k 1 = [n] ++ sig n 2 ++ [n] := by dsimp only [_d78]; rw [if_neg (by omega), if_pos rfl]
 have h6 : _d78 k 2 = sig n 3 ++ [n] ++ (sig n 4).dropLast := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
   if_pos (by omega), if_pos rfl, if_neg (by omega)]
 have hmt := _d102 hk (le_refl 2) hi2 (by omega : i ≤ k - 1)
 rw [← hn_eq] at hmt
 simp only [show 3 * 2 - 2 = 4 by rfl] at hmt
 have h1 :
  (List.range' 1 (3 * i - 3)).flatMap (fun idx => sig n idx ++ [n]) =
  (sig n 1 ++ [n] ++ sig n 2 ++ [n] ++ sig n 3 ++ [n]) ++
   (List.range' 4 (3 * (i - 2))).flatMap (fun idx => sig n idx ++ [n]) := by
  rw [show 3 * i - 3 = 3 + 3 * (i - 2) by omega, _d96 1 3 (3 * (i - 2)),
   show 1 + 3 = 4 from rfl, _L49]
  congr 1
  simp [_L59, _L0]
 rw [h1, h4, h5, h6]
 simp only [_L0]
 rw [hmt]
private theorem _d156 {k i : ℕ} (hk : 3 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k - 1) :
 ((_d79 k).drop (2 * i)).flatten =
  (sig (3 * k - 1) (3 * i)).tail ++ [3 * k - 1] ++
   (List.range' (3 * i + 1) (3 * k - 3 * i)).flatMap
    (fun idx => sig (3 * k - 1) idx ++ [3 * k - 1]) := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 by_cases h8 : i ≤ k - 2
 · have hlt : 2 * i < (_d79 k).length := by simp [_d79]; omega
   have h5 : (_d79 k).drop (2 * i) = (_d79 k)[2 * i]'hlt :: (_d79 k).drop (2 * i + 1) :=
    List.drop_eq_getElem_cons hlt
   have h7 : (_d79 k)[2 * i]'hlt = _d78 k (2 * i) := by simp [_d79]
   rw [h5, _L61, h7, _d101 hk hi2 h8,
    _d115 hk (by omega) h8, ← hn_eq]
   have hdl := _d94 hn (by omega : 3 ≤ 3 * i + 1) (by omega : 3 * i + 1 ≤ n - 1)
   rw [show 3 * i + 1 + 1 = 3 * i + 2 by omega] at hdl
   have h4 :
    (List.range' (3 * i + 1) (3 * k - 3 * i)).flatMap (fun idx => sig n idx ++ [n]) =
    (sig n (3 * i + 1) ++ [n]) ++
     (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap (fun idx => sig n idx ++ [n]) := by
    rw [show 3 * k - 3 * i = 1 + (3 * k - 3 * i - 1) by omega,
     _d96 (3 * i + 1) 1 (3 * k - 3 * i - 1), _L49, _L79,
     _L82, _L85, _L25, show 3 * i + 1 + 1 = 3 * i + 2 by omega]
    simp [_L0]
   rw [h4, ← hdl]
   simp [_L0]
 · have h1 : i = k - 1 := by omega
   subst h1
   have h3 : (_d79 k).length = 2 * k + 1 := by simp [_d79]
   have h5 : (_d79 k).drop (2 * (k - 1)) =
    [_d78 k (2 * k - 2), _d78 k (2 * k - 1), _d78 k (2 * k)] := by
    dsimp [_d79]; rw [_d98 k hk]
    have h0 : ([0, 1, 2] ++ (List.range' 2 (k - 3)).flatMap (fun j => [2 * j - 1, 2 * j]) ++
     [2 * k - 3]).length = 2 * (k - 1) := by
     have hc : (List.range' 2 (k - 3)).map (fun x => [2 * x - 1, 2 * x].length) =
      List.replicate (k - 3) 2 := by
      apply _L81 <;> simp
     have hfm : ((List.range' 2 (k - 3)).flatMap (fun x => [2 * x - 1, 2 * x])).length =
      2 * (k - 3) := by
      rw [_L140, hc, _L141, smul_eq_mul]
      omega
     simp only [_L5, _L34, _L78, hfm]
     omega
    have hm := congrArg (List.map (_d78 k))
     (show [0, 1, 2] ++ (List.range' 2 (k - 3)).flatMap (fun j => [2 * j - 1, 2 * j]) ++
      [2 * k - 3, 2 * k - 2, 2 * k - 1, 2 * k] =
      ([0, 1, 2] ++ (List.range' 2 (k - 3)).flatMap (fun j => [2 * j - 1, 2 * j]) ++ [2 * k - 3]) ++
       [2 * k - 2, 2 * k - 1, 2 * k] by simp [_L0])
    rw [hm, _L47, List.drop_append,
     List.drop_of_length_le (by rw [_L41, h0]),
     _L41, h0, Nat.sub_self, List.drop_zero, _L23]
    simp
   have hev : _d78 k (2 * k - 2) = (sig n (n - 2)).tail ++ [n] ++ sig n (n - 1) := by
    dsimp only [_d78]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
     if_pos (by omega), if_neg (by omega), if_pos rfl,
     show (2 * k - 2) / 2 = k - 1 by omega, show 3 * (k - 1) = n - 2 by omega]
   have h6 : _d78 k (2 * k - 1) = [n] ++ sig n n ++ [n] := by
    dsimp only [_d78]
    rw [if_neg (by omega), if_neg (by omega), if_pos rfl]
   have h2k : _d78 k (2 * k) = sig n (n + 1) ++ [n] := by
    dsimp only [_d78]
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl]
   rw [h5, _L61, _L61, List.flatten_singleton, hev, h6, h2k]
   rw [show 3 * k - 3 * (k - 1) = 3 by omega, show 3 * (k - 1) + 1 = n - 1 by omega,
    show 3 * (k - 1) = n - 2 by omega,
    _L59, _L59, _L79, show n - 1 + 1 = n by omega]
   simp [_L0]
private theorem _d157 {k i : ℕ} (hk : 3 ≤ k) (hi2 : 2 ≤ i) (hik : i ≤ k - 1)
 (ρ : List ℕ) (_hρnd : ρ.Nodup) (hρmem : ∀ z, z ∈ ρ ↔ z ∈ _d78 k (2 * i - 1)) :
 Complete (Finset.range (3 * k))
  (_d33 (3 * k) ((_d79 k).take (2 * i - 1)) ++ ρ ++
   _d33 (3 * k) ((_d79 k).drop (2 * i))) := by
 set n := 3 * k - 1 with h35
 have hn : 5 ≤ n := by omega
 let blocks := _d147 k i ρ
 have h20 : blocks.length = k := by
  simp only [blocks, _d147, _d146, _L5, _L15,
   _L41, _L71, _d148 k i hi2,
   _d148 k (k + 1 - i) (by omega)]
  omega
 have h4 : ∀ b ∈ blocks, KComplete (Finset.range (3 * k)) 3 b := by
  intro b hb; simp only [blocks, _d147, _L8, _L11] at hb
  rcases hb with (hb | rfl) | hb
  · simp only [_d145, _L8, _L11, _L50, _L101] at hb
    rcases hb with rfl | ⟨j, ⟨t, ht, rfl⟩, rfl⟩
    · exact _d136 hk
    · exact _d137 hk (by omega) (by omega)
  · exact _d139 hk hi2 hik ρ hρmem
  · simp only [_d146, _L50, _L42] at hb
    rcases hb with ⟨u, hu, rfl⟩
    have h43 : KComplete (Finset.range (3 * k)) 3 u := by
     simp only [_d145, _L8, _L11, _L50, _L101] at hu
     rcases hu with rfl | ⟨j, ⟨t, ht, rfl⟩, rfl⟩
     · exact _d136 hk
     · exact _d137 hk (by omega) (by omega)
    have h21 := _d9 (f := _d57 n) (_d5 h43)
    rwa [h35, _d107 hk, ← h35] at h21
 have h3 : Complete (Finset.range (3 * k)) blocks.flatten := by
  rw [_d3]
  have h28 : (Finset.range (3 * k)).card = 3 * blocks.length := by rw [Finset.card_range, h20]
  rw [h28]
  exact _d140 blocks h4
 have h0 : ∀ (t : ℕ) (ht : t + 1 < blocks.length),
  ∃ a, (blocks[t]'(by omega)).getLast? = some a ∧ (blocks[t + 1]'ht).head? = some a := by
  intro t ht; have h34 : (_d145 k i).length = i - 1 := _d148 k i hi2
  have h39 : (_d146 k i).length = k - i := by
   rw [_d146, _L41, _L71, _d148 k (k + 1 - i) (by omega)]
   omega
  by_cases ht1 : t + 1 < i - 1
  · have h1 : blocks[t]'(by omega) = (_d145 k i)[t]'(by omega) := by
     trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t]'(by simp [h34, h39]; omega)
     · rfl
     · rw [_L43 (by simp [h34]; omega), _L43 (by omega)]
    have h2 : blocks[t + 1]'ht = (_d145 k i)[t + 1]'(by omega) := by
     trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t + 1]'(by simp [h34, h39]; omega)
     · rfl
     · rw [_L43 (by simp [h34]; omega), _L43 (by omega)]
    rw [h1, h2]
    exact _d150 hk hi2 (by omega) t (by omega)
  · by_cases ht2 : t + 1 = i - 1
    · have h1 : blocks[t]'(by omega) = (_d145 k i)[t]'(by omega) := by
       trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t]'(by simp [h34, h39]; omega)
       · rfl
       · rw [_L43 (by simp [h34]; omega), _L43 (by omega)]
      have h2 : blocks[t + 1]'ht = _d127 k i ρ := by
       trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t + 1]'(by simp [h34, h39]; omega)
       · rfl
       · rw [_L43 (by simp [h34]; omega), _L73 (by omega)]
         simp [h34, ht2]
      have h31 : ((_d145 k i)[t]'(by omega)).getLast? = some (miss n (3 * i - 1)) := by
       have h41 : some ((_d145 k i)[t]'(by omega)) = (_d145 k i).getLast? := by
        rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
        congr 2; omega
       have := _d151?_getLast? hk hi2 (by omega)
       rw [← h41] at this
       simpa [← h35] using this
      rw [h1, h2]
      exact ⟨miss n (3 * i - 1), h31, by simpa [← h35] using _d134? k i ρ⟩
    · by_cases ht3 : t = i - 1
      · have h1 : blocks[t]'(by omega) = _d127 k i ρ := by
         trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t]'(by simp [h34, h39]; omega)
         · rfl
         · rw [_L43 (by simp [h34]; omega), _L73 (by omega)]
           simp [h34, ht3]
        have h2 : blocks[t + 1]'ht = (_d146 k i)[0]'(by omega) := by
         trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t + 1]'(by simp [h34, h39]; omega)
         · rfl
         · rw [_L73 (by simp [h34]; omega)]
           simp [h34, ht3]
        have h32 : ((_d146 k i)[0]'(by omega)).head? = some (miss n (3 * i - 1)) := by
         have h41 : some ((_d146 k i)[0]'(by omega)) = (_d146 k i).head? := by rw [List.head?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
         have h38 : (_d146 k i).head?.bind List.head? = some (miss n (3 * i - 1)) := by
          dsimp only [_d146]; rw [List.head?_map, ← h35]
          have h16 : ((_d145 k (k + 1 - i)).reverse).head? = (_d145 k (k + 1 - i)).getLast? :=
           List.head?_reverse
          rw [Option.bind_map, h16]
          have hll := _d151?_getLast? hk (by omega : 2 ≤ k + 1 - i) (by omega : k + 1 - i ≤ k)
          cases hopt : (_d145 k (k + 1 - i)).getLast? with
          | none => rw [hopt] at hll; simp at hll
          | some b =>
           rw [hopt] at hll
           simp only [Option.bind_some, Function.comp_apply] at hll ⊢
           have h27 : b ≠ [] := by
            have hmb := _d149 hk b (List.mem_of_getLast? hopt); rw [← _L70]; omega
           have h26 : b.dropLast ++ [miss (3 * k - 1) (3 * (k + 1 - i) - 1)] = b := by
            have hl := _L68 h27; have h33 := Option.some.inj ((List.getLast?_eq_some_getLast h27).symm.trans hll)
            rwa [h33] at hl
           conv_lhs => rw [← h26]
           rw [_L27, List.reverse_singleton, _L28,
            _L58, List.head?_cons, Option.some.injEq, ← h35, _d64 hn (by omega)]
           congr 1; omega
         rw [← h41] at h38
         exact h38
        rw [h1, h2]
        exact ⟨miss n (3 * i - 1), by simpa [← h35] using _d135? k i ρ, h32⟩
      · have h40 : (t - i) + 1 < (_d146 k i).length := by omega
        have h1 : blocks[t]'(by omega) = (_d146 k i)[t - i]'(by omega) := by
         trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t]'(by simp [h34, h39]; omega)
         · rfl
         · rw [_L73 (by simp [h34]; omega)]
           congr 1; simp [h34]; omega
        have h2 : blocks[t + 1]'ht = (_d146 k i)[(t - i) + 1]'h40 := by
         trans ((_d145 k i ++ [_d127 k i ρ]) ++ _d146 k i)[t + 1]'(by simp [h34, h39]; omega)
         · rfl
         · rw [_L73 (by simp [h34]; omega)]
           congr 1; simp [h34]; omega
        rw [h1, h2]
        let L := _d145 k (k + 1 - i)
        have h18 : L.length = k - i := by
         rw [_d148 k (k + 1 - i) (by omega)]
         omega
        let idx := L.length - 2 - (t - i)
        have h11 : idx + 1 < L.length := by omega
        rcases _d150 hk (by omega : 2 ≤ k + 1 - i) (by omega : k + 1 - i ≤ k) idx h11 with
         ⟨a, haL, haR⟩
        have h13 : ∀ (u j : ℕ) (_hu : u < k - i) (hj : j < L.length)
         (_huj : L.length - 1 - u = j),
         (_d146 k i)[u]'(by omega) = ((L[j]'hj).reverse.map (_d57 n)) := by
         intro u j hu hj huj; apply Option.some.inj
         rw [← List.getElem?_eq_getElem (by omega)]
         dsimp only [_d146, L]
         rw [List.getElem?_map,
          List.getElem?_reverse (by rw [_d148 k (k + 1 - i) (by omega)]; omega),
          List.getElem?_eq_getElem (by rw [_d148 k (k + 1 - i) (by omega)]; omega),
          Option.map_some, ← h35]
         rw [Option.some.injEq]
         apply congrArg (List.map (_d57 n))
         apply congrArg List.reverse
         congr 1
        refine ⟨_d57 n a, ?_, ?_⟩
        · rw [h13 (t - i) (idx + 1) (by omega) h11 (by rw [h18] at *; dsimp [idx]; omega)]
          cases hb : L[idx + 1] with
          | nil => rw [hb] at haR; simp at haR
          | cons x xs =>
           rw [hb, List.head?_cons, Option.some.injEq] at haR
           subst haR
           simp
        · rw [h13 (t - i + 1) idx (by omega) (Nat.lt_of_succ_lt h11)
           (by rw [h18] at *; dsimp [idx]; omega)]
          have h27 : L[idx] ≠ [] := by
           have := _d149 hk (L[idx]) (_L113 (Nat.lt_of_succ_lt h11)); rw [← _L70]; omega
          have h26 : (L[idx]).dropLast ++ [a] = L[idx] := by
           have hl := _L68 h27; have ha := Option.some.inj ((List.getLast?_eq_some_getLast h27).symm.trans haL)
           rwa [ha] at hl
          conv_lhs => rw [← h26]
          simp
 have h7 : Complete (Finset.range (3 * k)) (_d31 blocks) := by
  intro φ hnd hmem; exact _d32 hnd blocks h0 (h3 φ hnd hmem)
 have h19 : _d31 blocks =
  ((_d79 k).take (2 * i - 1)).flatten ++ ρ ++ ((_d79 k).drop (2 * i)).flatten := by
  have h36 : _d145 k i ≠ [] := by simp [_d145]
  have h25 : ∀ s ∈ _d145 k i, s ≠ [] := fun s hs => by
   have := _d149 hk s hs; rw [← _L70]; omega
  have h37 : _d146 k i ≠ [] := by simp [_d146, _d145]
  have h24 : (_d145 k i ++ [_d127 k i ρ]) ≠ [] := by simp
  have h17 : ∀ s ∈ (_d145 k i ++ [_d127 k i ρ]), s ≠ [] := by
   intro s hs; rw [_L8, _L11] at hs
   rcases hs with h | rfl
   · exact h25 s h
   · have := _d130 (k := k) (i := i) ρ
     rw [← _L70]; omega
  dsimp only [blocks, _d147]
  rw [_d143 h24 h17 h37,
   _d143 h36 h25 (by simp),
   show _d31 [_d127 k i ρ] = _d127 k i ρ by rfl]
  have h29 := _d152 hk hi2 (by omega : i ≤ k)
  have h30 := _d154 hk hi2 hik; rw [← h35] at h29 h30
  rw [h29, h30, _d155 hk hi2 hik, _d156 hk hi2 hik,
   ← h35]
  have h8 :
   ([n] ++ (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * i - 3)).dropLast).dropLast =
   [n] ++ (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    ((sig n (3 * i - 3)).dropLast).dropLast :=
   _L164 (_d120 hn)
  have h5 : ((sig n (3 * i - 3)).dropLast).dropLast ++ [miss n (3 * i - 1)] =
   (sig n (3 * i - 3)).dropLast := by
   have h23 := _d120 (n := n) (i := 3 * i - 3) hn; have hl := _L68 h23
   have hgl := _d73? hn (by omega : 3 ≤ 3 * i - 3) (by omega : 3 * i - 3 ≤ n - 1)
   have heq : (sig n (3 * i - 3)).dropLast.getLast h23 = miss n (3 * i - 1) := by
    have h1 := Option.some.inj ((List.getLast?_eq_some_getLast h23).symm.trans hgl)
    simpa [show 3 * i - 3 + 2 = 3 * i - 1 by omega] using h1
   rwa [heq] at hl
  have h9 : (sig n (3 * i - 3)).dropLast ++ [miss n (3 * i - 2)] = sig n (3 * i - 3) := by
   have := _d94 hn (by omega : 3 ≤ 3 * i - 3) (by omega : 3 * i - 3 ≤ n - 1)
   rwa [show 3 * i - 3 + 1 = 3 * i - 2 by omega] at this
  have h10 : miss n (3 * i) :: (sig n (3 * i + 1)).tail = sig n (3 * i + 1) := by
   have := _d95 hn (by omega : 3 ≤ 3 * i + 1) (by omega : 3 * i + 1 ≤ n)
   rwa [show 3 * i + 1 - 1 = 3 * i by omega] at this
  have h22 :
   (_d127 k i ρ).dropLast =
   [miss n (3 * i - 1), miss n (3 * i - 2), n] ++ (sig n (3 * i - 2)).dropLast ++
    ρ ++ (sig n (3 * i)).tail ++ [n, miss n (3 * i)] := by
   dsimp only [_d127]
   rw [← h35, show ([miss n (3 * i - 1), miss n (3 * i - 2), n] ++
    (sig n (3 * i - 2)).dropLast ++ ρ ++ (sig n (3 * i)).tail ++
    [n, miss n (3 * i), miss n (3 * i - 1)]) =
    ([miss n (3 * i - 1), miss n (3 * i - 2), n] ++ (sig n (3 * i - 2)).dropLast ++ ρ ++
     (sig n (3 * i)).tail ++ [n, miss n (3 * i)]) ++ [miss n (3 * i - 1)] by simp [_L0],
    List.dropLast_concat]
  have h14 :
   (List.range' 1 (3 * i - 3)).flatMap (fun idx => sig n idx ++ [n]) =
   (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * i - 3) ++ [n]) := by
   conv_lhs => rw [show 3 * i - 3 = (3 * i - 4) + 1 by omega]
   rw [_d96 1 (3 * i - 4) 1,
    _L49, _L79, _L82, _L85, _L25,
    show 1 + (3 * i - 4) = 3 * i - 3 by omega]
  have h15 :
   (List.range' (3 * i + 1) (3 * k - 3 * i)).flatMap (fun idx => sig n idx ++ [n]) =
   (sig n (3 * i + 1) ++ [n]) ++
    (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap (fun idx => sig n idx ++ [n]) := by
   conv_lhs => rw [show 3 * k - 3 * i = 1 + (3 * k - 3 * i - 1) by omega]
   rw [_d96 (3 * i + 1) 1 (3 * k - 3 * i - 1), _L49, _L79,
    _L82, _L85, _L25, show 3 * i + 1 + 1 = 3 * i + 2 by omega]
  have h6 :
   (([n] ++ (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * i - 3)).dropLast).dropLast ++ _d127 k i ρ).dropLast =
   (([n] ++ (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    (sig n (3 * i - 3)).dropLast).dropLast) ++ (_d127 k i ρ).dropLast := by
   apply _L164
   have := _d130 (k := k) (i := i) ρ; rw [← _L70]; omega
  rw [h6, h8, h22, h14, h15]
  have h12 :
   (([n] ++ (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    ((sig n (3 * i - 3)).dropLast).dropLast) ++
    ([miss n (3 * i - 1), miss n (3 * i - 2), n] ++ (sig n (3 * i - 2)).dropLast ++
     ρ ++ (sig n (3 * i)).tail ++ [n, miss n (3 * i)])) ++
    ((sig n (3 * i + 1)).tail ++ [n] ++
     (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap (fun idx => sig n idx ++ [n])) =
   [n] ++ (List.range' 1 (3 * i - 4)).flatMap (fun idx => sig n idx ++ [n]) ++
    ((((((sig n (3 * i - 3)).dropLast).dropLast ++ [miss n (3 * i - 1)]) ++
     [miss n (3 * i - 2)]) ++ [n]) ++ (sig n (3 * i - 2)).dropLast) ++
    ρ ++ (sig n (3 * i)).tail ++ [n] ++
    (([miss n (3 * i)] ++ (sig n (3 * i + 1)).tail) ++ [n]) ++
    (List.range' (3 * i + 2) (3 * k - 3 * i - 1)).flatMap (fun idx => sig n idx ++ [n]) := by
   simp [_L0]
  rw [h12, h5, h9, show [miss n (3 * i)] ++ (sig n (3 * i + 1)).tail =
   miss n (3 * i) :: (sig n (3 * i + 1)).tail from rfl, h10]
  simp [_L0]
 have h42 : (_d31 blocks).Sublist
  (_d33 (3 * k) ((_d79 k).take (2 * i - 1)) ++ ρ ++
   _d33 (3 * k) ((_d79 k).drop (2 * i))) := by
  rw [h19]
  exact ((_d43 (3 * k) _).append (List.Sublist.refl ρ)).append
   (_d43 (3 * k) _)
 exact _d1 h7 h42
theorem _d158 {k : ℕ} (hk : 3 ≤ k) :
 GoodA (Finset.range (3 * k + 1)) (_d80 k) := by
 refine ⟨?_, ?_⟩
 · intro z hz
   rw [_L38]
   exact _d83 hk hz
 · apply _d22 (_L38.mpr (Nat.lt_succ_self (3 * k)))
    (_d109 hk) (_d110 hk)
   intro pre mid suf heq hymid ρ hρnd hρmem
   rw [_L125, _L158 (by simp : 3 * k ∉ Finset.range (3 * k))]
   dsimp [_d80] at heq
   rcases _d42 (_d82 hk) heq hymid with
    ⟨g', h2, rfl, rfl, rfl⟩
   have h1 : (_d79 k).length = 2 * k + 1 := by simp [_d79]
   have h6 : g' + 1 < 2 * k := by omega
   have h0 : (_d79 k)[g' + 1]'(by omega) = _d78 k (g' + 1) := by simp [_d79]
   rw [h0] at hρmem
   set g := g' + 1
   have hg1 : 1 ≤ g := by omega
   have hg2 : g ≤ 2 * k - 1 := by omega
   change ∀ z, z ∈ ρ ↔ z ∈ _d78 k g at hρmem
   change Complete (Finset.range (3 * k))
    (_d33 (3 * k) ((_d79 k).take g) ++ ρ ++
     _d33 (3 * k) ((_d79 k).drop (g + 1)))
   clear_value g
   by_cases h7 : g % 2 = 0
   · let i := g / 2
     have h5 : g = 2 * i := by omega
     rw [h5] at hρmem ⊢
     by_cases hik : i ≤ k - 2
     · exact _d118 hk (by omega) hik ρ hρmem
     · refine _d113 hk (by omega : 1 ≤ 2 * i) (by omega : 2 * i ≤ 2 * k - 1) ?_ ρ hρnd hρmem
       intro ρ' _ hρ'mem
       rw [show 2 * k - 2 * i = 2 * (k - i) by omega] at hρ'mem ⊢
       exact _d118 hk (by omega) (by omega) ρ' hρ'mem
   · by_cases h3 : g = 1
     · subst h3
       exact _d114 hk ρ hρmem
     · by_cases h4 : g = 2 * k - 1
       · subst h4
         refine _d113 hk (by omega : 1 ≤ 2 * k - 1) (le_refl _) ?_ ρ hρnd hρmem
         intro ρ' _ hρ'mem
         rw [show 2 * k - (2 * k - 1) = 1 by omega] at hρ'mem ⊢
         exact _d114 hk ρ' hρ'mem
       · let i := (g + 1) / 2
         have h5 : g = 2 * i - 1 := by omega
         rw [h5] at hρmem ⊢
         rw [show 2 * i - 1 + 1 = 2 * i by omega]
         exact _d157 hk (by omega) (by omega) ρ hρnd hρmem
private theorem _d159 (m : ℕ) :
 (Finset.range m).image (· + 1) = Finset.Icc 1 m := by
 ext y
 simp only [_L134, _L38, _L117]
 constructor
 · rintro ⟨x, hx, rfl⟩; omega
 · rintro ⟨h1, hm⟩; exact ⟨y - 1, by omega, by omega⟩
private def _d160 (m z : ℕ) : ℕ :=
 if z < m - 2 then z + 1 else z
private theorem _d161 {m : ℕ} (_hm : 3 ≤ m) :
 Set.InjOn (_d160 m) ((Finset.range (m + 1)).erase (m - 2)) := by
 intro x hx y hy hxy; simp only [Finset.mem_coe, _L4, _L38] at hx hy; dsimp [_d160] at hxy
 split_ifs at hxy <;> omega
private theorem _d162 {m : ℕ} (hm : 3 ≤ m) :
 ((Finset.range (m + 1)).erase (m - 2)).image (_d160 m) = Finset.Icc 1 m := by
 ext y
 simp only [_L134, _L4, _L38, _L117]
 constructor
 · rintro ⟨z, ⟨h2, hzr⟩, rfl⟩
   dsimp [_d160]
   split_ifs <;> omega
 · rintro ⟨h1, h0⟩
   by_cases hy : y ≤ m - 2
   · refine ⟨y - 1, ⟨by omega, by omega⟩, ?_⟩
     dsimp [_d160]
     rw [if_pos (by omega)]
     omega
   · refine ⟨y, ⟨by omega, by omega⟩, ?_⟩
     dsimp [_d160]
     rw [if_neg (by omega)]
private def _d163 (m z : ℕ) : ℕ :=
 if z < m - 2 then z + 1 else z - 1
private theorem _d164 {m : ℕ} (_hm : 3 ≤ m) :
 Set.InjOn (_d163 m) (((Finset.range (m + 2)).erase (m - 1)).erase (m - 2)) := by
 intro x hx y hy hxy; simp only [Finset.mem_coe, _L4, _L38] at hx hy; dsimp [_d163] at hxy
 split_ifs at hxy <;> omega
private theorem _d165 {m : ℕ} (hm : 3 ≤ m) :
 (((Finset.range (m + 2)).erase (m - 1)).erase (m - 2)).image (_d163 m) = Finset.Icc 1 m := by
 ext y
 simp only [_L134, _L4, _L38, _L117]
 constructor
 · rintro ⟨z, ⟨hz2, hz1, hzr⟩, rfl⟩
   dsimp [_d163]
   split_ifs <;> omega
 · rintro ⟨h1, h0⟩
   by_cases hy : y ≤ m - 2
   · refine ⟨y - 1, ⟨by omega, by omega, by omega⟩, ?_⟩
     dsimp [_d163]
     rw [if_pos (by omega)]
     omega
   · refine ⟨y + 1, ⟨by omega, by omega, by omega⟩, ?_⟩
     dsimp [_d163]
     rw [if_neg (by omega)]
private theorem _d166 (l : List ℕ) (c : ℕ) :
 (l.filter (fun z => decide (z ≠ c))).length + l.count c = l.length := by
 have h := _d18 l ({c} : Finset ℕ); simp only [_L17, ← ne_eq, _L165] at h; omega
private theorem _d167 {l : List ℕ} {P : ℕ → Bool} {a : ℕ} (ha : P a = true) :
 (l.filter P).count a = l.count a := by
 induction l with
 | nil => simp
 | cons x t ih =>
  by_cases hx : P x = true
  · rw [_L120 hx]
    by_cases hxa : x = a
    · subst hxa; simp [ih]
    · simp [hxa, ih]
  · have hne : x ≠ a := fun h => hx (h ▸ ha)
    rw [_L121 (by simp [hx])]
    simp [hne, ih]
private theorem _d168 (n : ℕ) : cyc n 0 n = List.range n := by
 apply _L81
 · simp [cyc]
 · intro t _ ht2
   simp only [cyc, _L32, _L114]
   rw [_L46, _L19 (by simpa using ht2)]
private theorem _d169 (n : ℕ) : sig n 1 = List.range n := by
 dsimp [sig]; exact _d168 n
private theorem _d170 (n : ℕ) : sig n 2 = List.range n := by
 dsimp [sig]; exact _d168 n
private theorem _d171 (y c : ℕ) (hyc : y ≠ c) (segs : List (List ℕ)) :
 (_d33 y segs).count c = (segs.map (List.count c)).sum := by
 induction segs with
 | nil => simp [_d33]
 | cons s rest ih =>
  cases rest with
  | nil => simp [_d33]
  | cons s2 rest2 =>
   have hc0 : ([y] : List ℕ).count c = 0 := _L9.mpr (by simp [hyc.symm])
   simp only [_d33, _L2, hc0, Nat.add_zero, _L58,
    List.sum_cons, ih]
private theorem _d172 {k c : ℕ} (hk : 4 ≤ k)
 (hc : c = 3 * k - 2 ∨ c = 3 * k - 3) :
 3 * k - 1 ≤ (_d80 k).count c := by
 set n := 3 * k - 1 with hn_eq
 have hn : 5 ≤ n := by omega
 have h14 : c < n := by omega
 have h13 : n - 2 ≤ c := by omega
 have h19 : 3 * k ≠ c := by omega
 have h10 : (_d80 k).count c = ∑ r ∈ Finset.range (2 * k + 1), (_d78 k r).count c := by
  dsimp [_d80]
  rw [_d171 (3 * k) c h19 (_d79 k), _d79, _L110,
   _d90 (List.count c ∘ _d78 k) (2 * k + 1)]
  rfl
 rw [h10]
 have h4 : ∀ {i : ℕ}, 3 ≤ i → i < n → 5 ≤ i → c ∈ sig n i := by
  intro i h3 hi h5
  refine (_d70 hn h3 hi).mpr ⟨h14, ?_⟩
  rw [_d119 hn h3 (by omega)]
  omega
 have h7 : ∀ {i : ℕ}, 3 ≤ i → i ≤ n - 1 → 5 ≤ i → c ∈ (sig n i).dropLast := by
  intro i h3 hi h5
  refine (_d122 hn h3 hi).mpr ⟨h14, ?_, ?_⟩
  · rw [_d119 hn h3 (by omega)]; omega
  · rw [_d119 hn (by omega) (by omega)]; omega
 have h8 : ∀ {i : ℕ}, 3 ≤ i → i ≤ n - 1 → 6 ≤ i → c ∈ (sig n i).tail := by
  intro i h3 hi h6
  refine (_d123 hn h3 hi).mpr ⟨h14, ?_, ?_⟩
  · rw [_d119 hn h3 (by omega)]; omega
  · rw [_d119 hn (by omega) (by omega)]; omega
 have hr0 : 1 ≤ (_d78 k 0).count c := by
  dsimp only [_d78]; rw [if_pos rfl, ← hn_eq, _L2]
  have hm : c ∈ sig n 1 := _d69 hn (Or.inl (by omega)) h14
  have hp := _L13.mpr hm; omega
 have hr1 : 1 ≤ (_d78 k 1).count c := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_pos rfl, ← hn_eq, _L2, _L2]
  have hm : c ∈ sig n 2 := _d69 hn (Or.inl (by omega)) h14
  have hp := _L13.mpr hm; omega
 have hr2 : 1 ≤ (_d78 k 2).count c := by
  dsimp only [_d78]
  rw [if_neg (by omega : (2 : ℕ) ≠ 0), if_neg (by omega : (2 : ℕ) ≠ 1),
   if_neg (by omega : (2 : ℕ) ≠ 2 * k - 1), if_neg (by omega : (2 : ℕ) ≠ 2 * k),
   if_pos rfl, if_pos rfl, if_neg (by omega : (2 : ℕ) ≠ 2 * k - 2), ← hn_eq,
   show 3 * (2 / 2) + 1 = 4 by rfl, _L2, _L2]
  rcases (by omega : c = n - 1 ∨ c = n - 2) with hcn | hcn
  · rw [hcn]
    have hm4 : n - 1 ∈ (sig n 4).dropLast := by
     refine (_d122 hn (by omega) (by omega)).mpr ⟨by omega, ?_, ?_⟩
     · rw [_d119 hn (by omega) (by omega)]; omega
     · rw [_d119 hn (by omega) (by omega)]; omega
    have hp := _L13.mpr hm4; omega
  · rw [hcn]
    have hm3 : n - 2 ∈ sig n 3 := by
     refine (_d70 hn (le_refl 3) (by omega)).mpr ⟨by omega, ?_⟩
     rw [_d119 hn (le_refl 3) (by omega)]; omega
    have hp := _L13.mpr hm3; omega
 have h15 : 1 ≤ (_d78 k (2 * k - 1)).count c := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_pos rfl, ← hn_eq, _L2, _L2]
  have hm : c ∈ sig n n := _d69 hn (Or.inr (le_refl n)) h14; have hp := _L13.mpr hm; omega
 have h20 : 1 ≤ (_d78 k (2 * k)).count c := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos rfl, ← hn_eq, _L2]
  have hm : c ∈ sig n (n + 1) := by
   have h22 : (sig n (n + 1)).reverse.map (_d57 n) = sig n 1 := by
    simpa [show n + 2 - (n + 1) = 1 by omega] using
     _d75 hn (by omega : 1 ≤ n + 1) (by omega : n + 1 ≤ n + 1)
   have h11 : _d57 n c < n := by
    dsimp only [_d57]; rw [if_pos h14]
    exact _L80 _ (by omega)
   have h9 : _d57 n c ∈ (sig n (n + 1)).reverse.map (_d57 n) := by
    rw [h22]
    exact _d69 hn (Or.inl (by omega)) h11
   rcases _L50.mp h9 with ⟨x, hx, h24⟩
   have hx' : x ∈ sig n (n + 1) := _L42.mp hx; have h16 : x < n := _d65 hn hx'
   have hxc : x = c := by
    simp only [_d57, if_pos h16, if_pos h14] at h24
    rw [_L19 (by omega : n + 2 - c < n)] at h24
    by_cases hx3 : 3 ≤ x
    · rw [_L19 (by omega : n + 2 - x < n)] at h24
      omega
    · rw [_d48 (by omega : n ≤ n + 2 - x), _L19 (by omega : n + 2 - x - n < n)] at h24
      omega
   exact hxc ▸ hx'
  have hp := _L13.mpr hm; omega
 have h17 : 3 * (k - 2) ≤ ∑ r ∈ Finset.Ico 3 (2 * k - 1), (_d78 k r).count c := by
  have hlo : (3 : ℕ) = 2 * 0 + 3 := rfl
  have hhi : 2 * k - 1 = 2 * (k - 2) + 3 := by omega
  have h18 := _d89 2 1 0 (k - 2) (by omega)
  rw [Nat.sub_zero, ← hlo, ← hhi] at h18
  have hle : ∑ r ∈ Finset.Ico 3 (2 * k - 1), (if r % 2 = 0 then 2 else 1) ≤
   ∑ r ∈ Finset.Ico 3 (2 * k - 1), (_d78 k r).count c := by
   apply _L35
   intro r hr; rw [Finset.mem_Ico] at hr
   by_cases hev : r % 2 = 0
   · rw [if_pos hev]
     dsimp only [_d78]
     rw [if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1),
      if_neg (by omega : r ≠ 2 * k - 1), if_neg (by omega : r ≠ 2 * k),
      if_pos hev, if_neg (by omega : r ≠ 2), ← hn_eq,
      _L2, _L2]
     have hmL : c ∈ (sig n (3 * (r / 2))).tail := h8 (by omega) (by omega) (by omega)
     have hpL := _L13.mpr hmL
     have hmR : c ∈ (if r = 2 * k - 2 then sig n (n - 1) else (sig n (3 * (r / 2) + 1)).dropLast) := by
      by_cases h21 : r = 2 * k - 2
      · rw [if_pos h21]
        exact h4 (by omega) (by omega) (by omega)
      · rw [if_neg h21]
        exact h7 (by omega) (by omega) (by omega)
     have hpR := _L13.mpr hmR; omega
   · rw [if_neg hev]
     dsimp only [_d78]
     rw [if_neg (by omega : r ≠ 0), if_neg (by omega : r ≠ 1),
      if_neg (by omega : r ≠ 2 * k - 1), if_neg (by omega : r ≠ 2 * k),
      if_neg hev, ← hn_eq, _L2, _L2]
     have hmM : c ∈ sig n (3 * ((r + 1) / 2) - 1) := h4 (by omega) (by omega) (by omega)
     have hpM := _L13.mpr hmM; omega
  rw [h18] at hle
  omega
 have h12 : ∑ r ∈ Finset.range (2 * k + 1), (_d78 k r).count c =
  (_d78 k 0).count c + (_d78 k 1).count c + (_d78 k 2).count c +
  (∑ r ∈ Finset.Ico 3 (2 * k - 1), (_d78 k r).count c) +
  (_d78 k (2 * k - 1)).count c + (_d78 k (2 * k)).count c := by
  rw [_L159,
   ← _L160 _ (by omega : 0 ≤ 2 * k - 1) (by omega : 2 * k - 1 ≤ 2 * k + 1),
   ← _L160 _ (by omega : 0 ≤ 3) (by omega : 3 ≤ 2 * k - 1)]
  have h03 : ∑ r ∈ Finset.Ico 0 3, (_d78 k r).count c =
   (_d78 k 0).count c + (_d78 k 1).count c + (_d78 k 2).count c := by
   rw [← _L159]
   simp [Finset.sum_range_succ, _L106]
  have h23 : ∑ r ∈ Finset.Ico (2 * k - 1) (2 * k + 1), (_d78 k r).count c =
   (_d78 k (2 * k - 1)).count c + (_d78 k (2 * k)).count c := by
   have h1 : 2 * k + 1 = (2 * k) + 1 := rfl
   have h2 : 2 * k = (2 * k - 1) + 1 := by omega
   rw [h1, _L105 (by omega), h2, _L105 (by omega)]
   simp
  rw [h03, h23]
  omega
 rw [h12]
 omega
private theorem _d173 {k : ℕ} (hk : 4 ≤ k) :
 ∃ suf₁ : List ℕ,
  _d80 k = ([3 * k - 1] ++ List.range (3 * k - 2)) ++ [3 * k - 2] ++
   ([3 * k] ++ ([3 * k - 1] ++ List.range (3 * k - 3)) ++ [3 * k - 3] ++ suf₁) := by
 set n := 3 * k - 1 with hn_eq
 have hts : _d79 k = [_d78 k 0, _d78 k 1] ++ (List.range' 2 (2 * k - 1)).map (_d78 k) := by
  dsimp [_d79]
  have hr : List.range (2 * k + 1) = [0, 1] ++ List.range' 2 (2 * k - 1) := by
   apply _L81
   · simp; omega
   · intro t _ ht2
     cases t with
     | zero => simp
     | succ t' =>
      cases t' with
      | zero => simp
      | succ t'' => simp; omega
  rw [hr, _L47, _L58, _L58, _L69]
  rfl
 have h0 : (List.range' 2 (2 * k - 1)).map (_d78 k) ≠ [] := by simp [_L139]; omega
 obtain ⟨s2, rest2, hs2⟩ := List.exists_cons_of_ne_nil h0; let suf₁ := [3 * k - 2, n, 3 * k] ++ _d33 (3 * k) (s2 :: rest2)
 refine ⟨suf₁, ?_⟩
 have h1 : _d80 k = _d78 k 0 ++ [3 * k] ++ _d78 k 1 ++ [3 * k] ++ _d33 (3 * k) (s2 :: rest2) := by
  dsimp [_d80]; rw [hts, hs2]; simp [_d33, _L0]
 have hs0 : _d78 k 0 = ([n] ++ List.range (n - 1)) ++ [n - 1] := by
  dsimp only [_d78]; rw [if_pos rfl, ← hn_eq, _d169 n]
  have hrg : List.range n = List.range (n - 1) ++ [n - 1] := by conv_lhs => rw [show n = (n - 1) + 1 by omega, _L94]
  rw [hrg, _L0]
 have hs1 : _d78 k 1 = ([n] ++ List.range (n - 2)) ++ [n - 2, n - 1, n] := by
  dsimp only [_d78]
  rw [if_neg (by omega), if_pos rfl, ← hn_eq, _d170 n]
  have hrg : List.range n = List.range (n - 2) ++ [n - 2, n - 1] := by
   conv_lhs => rw [show n = (n - 2) + 1 + 1 by omega, _L94, _L94]
   simp [show n - 2 + 1 = n - 1 by omega, _L0]
  rw [hrg]
  simp [_L0]
 rw [h1, hs0, hs1, show n - 1 = 3 * k - 2 by omega, show n - 2 = 3 * k - 3 by omega]
 simp [suf₁, _L0]
private theorem _d174 {k len : ℕ} (hk : 4 ≤ k)
 (h : len + 2 * (3 * k - 1) ≤ 9 * k ^ 2 - k + 5) :
 len < (3 * k) ^ 2 + 4 - 2 * (3 * k) := by
 have h1 : k ≤ 9 * k ^ 2 := by nlinarith
 have h2 : 7 * k ≤ 9 * k ^ 2 := by nlinarith
 have h3 : 6 * k ≤ 9 * k ^ 2 := by nlinarith
 have hsq : (3 * k) ^ 2 = 9 * k ^ 2 := by ring
 omega
private theorem _d175 {k len : ℕ} (hk : 4 ≤ k)
 (h : len + 4 * (3 * k - 1) ≤ 9 * k ^ 2 - k + 6) :
 len < (3 * k - 1) ^ 2 + 4 - 2 * (3 * k - 1) := by
 have h1 : k ≤ 9 * k ^ 2 := by nlinarith
 have h2 : 13 * k ≤ 9 * k ^ 2 := by nlinarith
 have h3 : 12 * k ≤ 9 * k ^ 2 := by nlinarith
 have hsq : (3 * k - 1) ^ 2 = 9 * k ^ 2 + 1 - 6 * k := by
  zify [show 1 ≤ 3 * k by omega, show 6 * k ≤ 9 * k ^ 2 + 1 by nlinarith]
  ring
 omega
theorem radomirovic_upper :
 ∀ n : ℕ, 10 ≤ n → ∃ s : List ℕ, Good n s ∧ s.length < n ^ 2 + 4 - 2 * n := by
 intro m hm
 by_cases h37 : m % 3 = 1
 · let k := (m - 1) / 3
   have hk : 3 ≤ k := by omega
   have h35 : m = 3 * k + 1 := by omega
   refine ⟨(_d80 k).map (· + 1), ?_, ?_⟩
   · rw [← goodA_iff_good, ← _d159 m, h35]
     refine _d11 (fun x _ y _ h => by omega) (_d158 hk)
   · rw [_L41, _d91 hk, h35]
     have hsq : k ≤ 9 * k ^ 2 := by nlinarith
     have h41 : (3 * k + 1) ^ 2 = 9 * k ^ 2 + 6 * k + 1 := by ring
     omega
 · by_cases h36 : m % 3 = 0
   · let k := m / 3
     have hk : 4 ≤ k := by omega
     have h35 : m = 3 * k := by omega
     let n := 3 * k - 1; obtain ⟨suf₁, h34⟩ := _d173 hk; let pre₀ := [n] ++ List.range (n - 1); let suf₀ := [3 * k] ++ ([n] ++ List.range (n - 2)) ++ [n - 2] ++ suf₁
     have h27 : _d80 k = pre₀ ++ [n - 1] ++ suf₀ := by
      dsimp only [pre₀, suf₀, n]
      rw [show 3 * k - 1 - 1 = 3 * k - 2 by omega, show 3 * k - 1 - 2 = 3 * k - 3 by omega]
      simpa [_L0] using h34
     have h28 : GoodA (Finset.range (3 * k + 1)) (pre₀ ++ [n - 1] ++ suf₀) := by
      rw [← h27]
      exact _d158 (by omega : 3 ≤ k)
     have h38 : n - 1 ∉ pre₀ := by
      simp [pre₀, n]
      omega
     let s₀ := suf₀.filter (fun z => decide (z ≠ n - 1))
     have h10 : GoodA ((Finset.range (3 * k + 1)).erase (n - 1)) s₀ :=
      _d21 (_L38.mpr (by omega)) h38 h28
     have h17 : GoodA ((Finset.range (m + 1)).erase (m - 2)) s₀ := by
      rw [show m + 1 = 3 * k + 1 by omega, show m - 2 = n - 1 by omega]
      exact h10
     refine ⟨s₀.map (_d160 m), ?_, ?_⟩
     · rw [← goodA_iff_good, ← _d162 (by omega : 3 ≤ m)]
       exact _d11 (_d161 (by omega : 3 ≤ m)) h17
     · rw [_L41]
       have h29 := _d166 suf₀ (n - 1)
       have h14 : (_d80 k).count (n - 1) = suf₀.count (n - 1) + 1 := by
        rw [h27, _L2, _L2, _L9.mpr h38,
         _L51]
        simp [Nat.add_comm]
       have h15 : (_d80 k).length = pre₀.length + 1 + suf₀.length := by
        rw [h27]
        simp [_L5]
        omega
       have h7 : pre₀.length = n := by
        simp [pre₀, n]
        omega
       have h21 : n ≤ (_d80 k).count (n - 1) :=
        _d172 hk (Or.inl (by omega))
       have h19 := _d91 (by omega : 3 ≤ k)
       have h31 : s₀.length + n + (_d80 k).count (n - 1) = (_d80 k).length := by
        dsimp [s₀]; rw [h15, h7, h14, ← h29]; ring
       have h30 : s₀.length + 2 * (3 * k - 1) ≤ 9 * k ^ 2 - k + 5 := by
        have : n = 3 * k - 1 := rfl
        linarith
       rw [h35]
       exact _d174 hk h30
   · let k := (m + 1) / 3
     have hk : 4 ≤ k := by omega
     have h35 : m = 3 * k - 1 := by omega
     let n := 3 * k - 1; obtain ⟨suf₁, h34⟩ := _d173 hk; let pre₀ := [n] ++ List.range (n - 1); let pre₁ := [3 * k] ++ ([n] ++ List.range (n - 2)); let suf₀ := pre₁ ++ [n - 2] ++ suf₁
     have h27 : _d80 k = pre₀ ++ [n - 1] ++ suf₀ := by
      dsimp only [pre₀, pre₁, suf₀, n]
      rw [show 3 * k - 1 - 1 = 3 * k - 2 by omega, show 3 * k - 1 - 2 = 3 * k - 3 by omega]
      simpa [_L0] using h34
     have h28 : GoodA (Finset.range (3 * k + 1)) (pre₀ ++ [n - 1] ++ suf₀) := by
      rw [← h27]
      exact _d158 (by omega : 3 ≤ k)
     have h38 : n - 1 ∉ pre₀ := by
      simp [pre₀, n]
      omega
     let s₀ := suf₀.filter (fun z => decide (z ≠ n - 1))
     have h17 : GoodA ((Finset.range (3 * k + 1)).erase (n - 1)) s₀ :=
      _d21 (_L38.mpr (by omega)) h38 h28
     have h8 : pre₁.filter (fun z => decide (z ≠ n - 1)) = pre₁ := by
      rw [_L63]
      intro z hz; rw [decide_eq_true_iff]; simp [pre₁, n] at hz; omega
     let suf₁' := suf₁.filter (fun z => decide (z ≠ n - 1))
     have h0 : s₀ = pre₁ ++ [n - 2] ++ suf₁' := by
      dsimp [s₀, suf₀, suf₁']; rw [_L18, _L18, h8]
      have h26 : ([n - 2] : List ℕ).filter (fun z => decide (z ≠ n - 1)) = [n - 2] := by
       rw [_L63]
       intro z hz; rw [decide_eq_true_iff]; simp at hz; omega
      rw [h26, _L0]
     have hgood0' : GoodA ((Finset.range (3 * k + 1)).erase (n - 1)) (pre₁ ++ [n - 2] ++ suf₁') := by
      rw [← h0]
      exact h17
     have h39 : n - 2 ∉ pre₁ := by
      simp [pre₁, n]
      omega
     have h20 : n - 2 ∈ (Finset.range (3 * k + 1)).erase (n - 1) :=
      _L4.mpr ⟨by omega, _L38.mpr (by omega)⟩
     let s₁ := suf₁'.filter (fun z => decide (z ≠ n - 2))
     have h11 : GoodA (((Finset.range (3 * k + 1)).erase (n - 1)).erase (n - 2)) s₁ :=
      _d21 h20 h39 hgood0'
     have h18 : GoodA (((Finset.range (m + 2)).erase (m - 1)).erase (m - 2)) s₁ := by
      rw [show m + 2 = 3 * k + 1 by omega, show m - 1 = n - 1 by omega,
       show m - 2 = n - 2 by omega]
      exact h11
     refine ⟨s₁.map (_d163 m), ?_, ?_⟩
     · rw [← goodA_iff_good, ← _d165 (by omega : 3 ≤ m)]
       exact _d11 (_d164 (by omega : 3 ≤ m)) h18
     · rw [_L41]
       have h23 := _d166 suf₀ (n - 1)
       have h5 : (_d80 k).count (n - 1) = suf₀.count (n - 1) + 1 := by
        rw [h27, _L2, _L2, _L9.mpr h38,
         _L51]
        simp [Nat.add_comm]
       have h15 : (_d80 k).length = pre₀.length + 1 + suf₀.length := by
        rw [h27]
        simp [_L5]
        omega
       have h7 : pre₀.length = n := by
        simp [pre₀, n]
        omega
       have h12 : n ≤ (_d80 k).count (n - 1) :=
        _d172 hk (Or.inl (by omega))
       have h24 := _d166 suf₁' (n - 2)
       have h22 : s₀.count (n - 2) = suf₁'.count (n - 2) + 1 := by
        rw [h0, _L2, _L2, _L9.mpr h39,
         _L51]
        simp [Nat.add_comm]
       have h25 : s₀.length = pre₁.length + 1 + suf₁'.length := by
        rw [h0]
        simp [_L5]
        omega
       have h9 : pre₁.length = n := by
        simp [pre₁, n]
        omega
       have h4 : s₀.count (n - 2) = suf₀.count (n - 2) :=
        _d167 (decide_eq_true (by omega : n - 2 ≠ n - 1))
       have h3 : pre₀.count (n - 2) = 1 := by
        have hrg : List.range (n - 1) = List.range (n - 2) ++ [n - 2] := by conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega, _L94]
        have h40 : n - 2 ∉ [n] ++ List.range (n - 2) := by
         simp [n]
         omega
        have h16 : pre₀ = ([n] ++ List.range (n - 2)) ++ [n - 2] := by simp [pre₀, hrg]
        rw [h16, _L2, _L9.mpr h40, _L51]
        simp
       have h6 : (_d80 k).count (n - 2) = pre₀.count (n - 2) + 0 + suf₀.count (n - 2) := by
        rw [h27, _L2, _L2,
         _L9.mpr (by simp; omega : n - 2 ∉ [n - 1])]
       have h13 : n ≤ (_d80 k).count (n - 2) :=
        _d172 hk (Or.inr (by omega))
       have h19 := _d91 (by omega : 3 ≤ k)
       have h31 : s₀.length + n + (_d80 k).count (n - 1) = (_d80 k).length := by
        dsimp [s₀]; rw [h15, h7, h5, ← h23]; ring
       have h33 : s₁.length + n + s₀.count (n - 2) = s₀.length := by
        dsimp [s₁]; rw [h25, h9, h22, ← h24]; ring
       have h1 : n ≤ s₀.count (n - 2) + 1 := by
        rw [h4]
        have h2 : (_d80 k).count (n - 2) = suf₀.count (n - 2) + 1 := by
         rw [h6, h3]
         ring
        rw [← h2]
        exact h13
       have h32 : s₁.length + 4 * (3 * k - 1) ≤ 9 * k ^ 2 - k + 6 := by
        have : n = 3 * k - 1 := rfl
        linarith [h33, h31, h12, h1, h19]
       rw [h35]
       exact _d175 hk h32
end A351468Rad
namespace A351468Newey
open OMA.S_oeis_a351468 A351468Proof
def _d176 (l : List ℕ) : List ℕ :=
 match l.getLast? with
 | none => []
 | some x => x :: l.dropLast
theorem _d177 {l : List ℕ} (h : l ≠ []) :
 _d176 l = l.getLast h :: l.dropLast := by
 simp [_d176, List.getLast?_eq_some_getLast h]
theorem _d178 (l : List ℕ) : (_d176 l).Perm l := by
 by_cases h : l = []
 · subst h; simp [_d176]
 · rw [_d177 h, ← _L28]
   conv_rhs => rw [← _L68 h]
   exact List.perm_append_comm
theorem _d179 (l : List ℕ) : (_d176 l).length = l.length :=
 (_d178 l).length_eq
def _d180 (n : ℕ) : ℕ → List ℕ
 | 0 => List.range' 2 (n - 1)
 | t + 1 => _d176 (_d180 n t)
theorem _d181 (n t : ℕ) : (_d180 n t).Perm (List.range' 2 (n - 1)) := by
 induction t with
 | zero => exact List.Perm.refl _
 | succ t ih => exact (_d178 _).trans ih
theorem _d182 (n t : ℕ) : (_d180 n t).length = n - 1 := by rw [(_d181 n t).length_eq, _L74]
theorem _d183 (n t : ℕ) : (_d180 n t).Nodup :=
 (_d181 n t).nodup_iff.mpr List.nodup_range'
theorem _d184 {n : ℕ} (hn : 3 ≤ n) (t : ℕ) : _d180 n t ≠ [] := by
 rw [← _L70, _d182]
 omega
def _d185 (n k : ℕ) : List ℕ :=
 if k = 0 then _d180 n 0
 else if k ≤ n - 2 then (_d180 n (k - 1)).dropLast
 else (_d180 n (n - 2)).take 1
def _d186 (n k : ℕ) : List ℕ := [1] ++ _d185 n k
def _d187 (n : ℕ) : List ℕ := (List.range n).flatMap (_d186 n)
theorem _d188 {n k x : ℕ} (hx : x ∈ _d185 n k) : 2 ≤ x ∧ x ≤ n := by
 have hb : ∀ t y, y ∈ _d180 n t → 2 ≤ y ∧ y ≤ n := by
  intro t y hy; have hp := (_d181 n t).mem_iff.mp hy; rw [_L133] at hp; omega
 dsimp [_d185] at hx
 split_ifs at hx
 · exact hb 0 x hx
 · exact hb (k - 1) x (_L163 _ |>.mem hx)
 · exact hb (n - 2) x (_L118 _ _ |>.mem hx)
theorem _d189 {n x : ℕ} (hx : x ∈ _d187 n) : 1 ≤ x ∧ x ≤ n := by
 dsimp [_d187] at hx; rw [List.mem_flatMap] at hx
 rcases hx with ⟨k, hk, hxk⟩
 rw [List.mem_range] at hk
 dsimp [_d186] at hxk
 rcases _L3.mp hxk with rfl | hxu
 · omega
 · have := _d188 hxu
   omega
theorem _d190 {n k : ℕ} (hn : 3 ≤ n) :
 (_d185 n k).length = if k = 0 then n - 1 else if k ≤ n - 2 then n - 2 else 1 := by
 dsimp [_d185]
 split_ifs with h0 hle
 · exact _d182 n 0
 · rw [_L124, _d182]
   omega
 · rw [_L98, _d182]
   omega
theorem _d191 {n k : ℕ} (hn : 3 ≤ n) :
 (_d186 n k).length = if k = 0 then n else if k ≤ n - 2 then n - 1 else 2 := by
 unfold _d186
 rw [_L5, _L15, _d190 hn]
 split_ifs <;> omega
theorem _d192 {n : ℕ} (hn : 3 ≤ n) :
 (_d187 n).length = n ^ 2 + 4 - 2 * n := by
 dsimp [_d187]; rw [_L140]
 have h3 : List.range n = List.range (n - 1) ++ [n - 1] := by
  have : n = (n - 1) + 1 := by omega
  conv_lhs => rw [this, _L94]
 have h2 : List.range (n - 1) = 0 :: List.range' 1 (n - 2) := by
  have h1 : n - 1 = (n - 2) + 1 := by omega
  rw [h1, _L161, _L59]
 rw [h3, h2]
 simp only [_L47, _L58, _L69, List.sum_append, List.sum_cons,
  List.sum_nil]
 rw [_d191 hn, _d191 hn]
 simp only [↓reduceIte]
 have h7 : (List.map (fun x => (_d186 n x).length) (List.range' 1 (n - 2))).sum =
  (n - 2) * (n - 1) := by
  have h4 : List.map (fun x => (_d186 n x).length) (List.range' 1 (n - 2)) =
   List.replicate (n - 2) (n - 1) := by
   apply _L81
   · simp
   · intro i hi1 hi2
     simp only [_L41, _L74] at hi1
     simp only [_L32, _L54, List.getElem_replicate]
     rw [_d191 hn]
     split_ifs with h0 hle <;> omega
  rw [h4, _L141, smul_eq_mul]
 rw [h7]
 have h5 : ¬ (n - 1 = 0) := by omega
 have h6 : ¬ (n - 1 ≤ n - 2) := by omega
 simp only [h5, h6, ↓reduceIte]
 zify [show 2 * n ≤ n ^ 2 + 4 by nlinarith, show 1 ≤ n by omega, show 2 ≤ n by omega]
 ring
theorem _d193 {n t x : ℕ} (hx : 2 ≤ x ∧ x ≤ n) : x ∈ _d180 n t := by
 rw [(_d181 n t).mem_iff, _L133]
 omega
theorem _d194 {n k : ℕ} (hn : 3 ≤ n) (hk1 : 1 ≤ k) (hk2 : k ≤ n - 2) :
 ∃ pre : List ℕ, (List.range k).flatMap (_d186 n) =
  pre ++ [(_d180 n (k - 1)).getLast (_d184 hn _)] := by
 have hk0 : k = (k - 1) + 1 := by omega
 have h2 : List.range k = List.range (k - 1) ++ [k - 1] := by conv_lhs => rw [hk0, _L94]
 rw [h2, _L49, List.flatMap_singleton]
 dsimp [_d186]
 have h0 : ∃ u0 : List ℕ,
  _d185 n (k - 1) = u0 ++ [(_d180 n (k - 1)).getLast (_d184 hn _)] := by
  rcases eq_or_lt_of_le hk1 with rfl | hkgt
  · refine ⟨(_d180 n 0).dropLast, ?_⟩
    dsimp [_d185]; simpa using (_L68 (_d184 hn 0)).symm
  · have h3 : k - 1 ≤ n - 2 := by omega
    have h4 : k - 1 ≠ 0 := by omega
    have h1 : (_d180 n (k - 2)).dropLast ≠ [] := by
     rw [← _L70, _L124, _d182]
     omega
    have h6 : _d180 n (k - 1) =
     (_d180 n (k - 2)).getLast (_d184 hn _) :: (_d180 n (k - 2)).dropLast := by
     have : k - 1 = (k - 2) + 1 := by omega
     rw [this, _d180, _d177 (_d184 hn _)]
    have h5 : (_d180 n (k - 1)).getLast (_d184 hn _) =
     (_d180 n (k - 2)).dropLast.getLast h1 := by
     simp [h6, List.getLast_cons h1]
    refine ⟨(_d180 n (k - 2)).dropLast.dropLast, ?_⟩
    dsimp [_d185]; simp only [h4, h3, ↓reduceIte]; rw [h5]; exact (_L68 h1).symm
 rcases h0 with ⟨u0, hu0⟩
 refine ⟨(List.range (k - 1)).flatMap (_d186 n) ++ [1] ++ u0, ?_⟩
 rw [hu0]
 simp [_L0]
theorem _d195 {p pre : List ℕ} {m : ℕ}
 (h0 : p.Sublist (pre ++ [m])) (hm : m ∉ p) : p.Sublist pre := by
 rw [_L40] at h0
 rcases h0 with ⟨u, v, rfl, hu, hv⟩
 rw [_L142] at hv
 rcases hv with rfl | rfl
 · simpa using hu
 · exact absurd (_L76 _ _L12) hm
theorem sublist_of_sublist_cons_of_not_mem {p tail : List ℕ} {m : ℕ}
 (h0 : p.Sublist (m :: tail)) (hm : m ∉ p) : p.Sublist tail := by
 cases h0 with
 | cons _ h => exact h
 | cons_cons _ _ => exact absurd _L12 hm
theorem _d196 {n : ℕ} (hn : 3 ≤ n) :
 ∀ k ≤ n - 1, ∀ p : List ℕ, p.Nodup → (∀ x ∈ p, 2 ≤ x ∧ x ≤ n) → p.length ≤ k →
  p.Sublist ((List.range k).flatMap (_d186 n)) := by
 intro k hk
 induction k with
 | zero =>
  intro p _ _ hlen
  have hp : p = [] := _L122 (by omega)
  subst hp
  simp
 | succ k ih =>
  intro p hpnd hpmem hlen
  rcases List.eq_nil_or_concat p with rfl | ⟨p', y, rfl⟩
  · simp
  · simp only [List.concat_eq_append] at *
    rcases eq_or_lt_of_le (Nat.zero_le k) with h0 | hkpos
    · subst h0
      have hp' : p' = [] := _L122 (by simpa using hlen)
      subst hp'; simp only [_L23]
      exact _L6.mpr
       (by simp [_d186, _d185, _d193 (hpmem y _L12)])
    · have h7 : p'.Nodup := hpnd.sublist (_L75 _ _)
      have h5 : ∀ x ∈ p', 2 ≤ x ∧ x ≤ n := fun x hx =>
       hpmem x (_L65 _ hx)
      have h4 : p'.length ≤ k := by simpa using hlen
      have hih := ih (by omega) p' h7 h5 h4
      let m := (_d180 n (k - 1)).getLast (_d184 hn _); rw [_L94, _L49, List.flatMap_singleton]
      by_cases hy : y = m
      · subst hy
        rcases _d194 hn hkpos (by omega) with ⟨pre, h10⟩
        rw [h10] at hih
        have hym : m ∉ p' := fun hc =>
         (_L29.mp hpnd).2.2 m hc m _L12 rfl
        have h2 : p'.Sublist pre :=
         _d195 hih hym
        have h8 : (p' ++ [m]).Sublist (pre ++ [m]) := h2.append (List.Sublist.refl _); rw [← h10] at h8; exact h8.trans (_L75 _ _)
      · have hyB : y ∈ _d180 n (k - 1) :=
         _d193 (hpmem y (_L76 _ _L12))
        have h11 : y ∈ (_d180 n (k - 1)).dropLast := by
         have h1 := _L68 (_d184 hn (k - 1)); rw [← h1, _L8, _L11] at hyB; exact hyB.resolve_right hy
        have hk0 : k ≠ 0 := by omega
        have h9 : k ≤ n - 2 := by omega
        have h3 : y ∈ _d185 n k := by
         dsimp [_d185]; simp only [hk0, h9, ↓reduceIte]; exact h11
        have h6 : [y].Sublist (_d186 n k) :=
         (_L6.mpr h3).trans (_L93 _ _)
        exact hih.append h6
def _d197 (n j : ℕ) : List ℕ :=
 _d185 n j ++ (List.range' (j + 1) (n - 1 - j)).flatMap (_d186 n)
theorem _d198 {n j : ℕ} (hn : 3 ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n - 2) :
 ∃ tail : List ℕ, _d185 n (j + 1) =
  (_d180 n (j - 1)).getLast (_d184 hn _) :: tail := by
 obtain ⟨j', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
 have h1 : _d180 n (j' + 1) =
  (_d180 n j').getLast (_d184 hn j') :: (_d180 n j').dropLast :=
  _d177 (_d184 hn j')
 have h0 : (_d180 n j').dropLast ≠ [] := by
  rw [← _L70, _L124, _d182]
  omega
 dsimp [_d185]
 by_cases hj3 : j' + 1 + 1 ≤ n - 2
 · simp only [hj3, ↓reduceIte]
   rw [h1, List.dropLast_cons_of_ne_nil h0]
   exact ⟨_, rfl⟩
 · have heq : j' + 1 = n - 2 := by omega
   simp only [hj3, ↓reduceIte]
   rw [← heq, h1]
   exact ⟨_, rfl⟩
theorem _d199 {n : ℕ} (hn : 3 ≤ n) :
 ∀ r j : ℕ, j < n → r = n - 1 - j →
  ∀ q : List ℕ, q.Nodup → (∀ x ∈ q, 2 ≤ x ∧ x ≤ n) → q.length ≤ r →
   q.Sublist (_d197 n j) := by
 intro r
 induction r with
 | zero =>
  intro j _ _ q _ _ hlen
  have hq : q = [] := _L122 (by omega)
  subst hq
  simp
 | succ r ih =>
  intro j hj hr q hqnd hqmem hlen
  cases q with
  | nil => simp
  | cons y q' =>
   have h14 : j ≤ n - 2 := by omega
   have h3 : j + 1 < n := by omega
   have h2 : n - 1 - (j + 1) = r := by omega
   have h15 : q'.Nodup := hqnd.sublist (_L136 _ _)
   have h9 : ∀ x ∈ q', 2 ≤ x ∧ x ≤ n := fun x hx =>
    hqmem x (_L67 y hx)
   have h8 : q'.length ≤ r := by simpa using hlen
   have hih := ih (j + 1) h3 h2.symm q' h15 h9 h8
   have h4 : _d197 n j = _d185 n j ++ [1] ++ _d197 n (j + 1) := by
    dsimp [_d197]
    have hr1 : n - 1 - j = (n - 1 - (j + 1)) + 1 := by omega
    rw [hr1, _L59, _L82]
    simp [_d186, _L0]
   rw [h4]
   by_cases hy : y ∈ _d185 n j
   · have hys : [y].Sublist (_d185 n j ++ [1]) :=
      (_L6.mpr hy).trans (_L75 _ _)
     exact hys.append hih
   · have hj1 : 1 ≤ j := by
      by_contra! h0
      have hj0 : j = 0 := by omega
      subst hj0; apply hy; have h12 : _d185 n 0 = _d180 n 0 := if_pos rfl; rw [h12]; exact _d193 (hqmem y _L12)
     have hj0 : j ≠ 0 := by omega
     have h17 : y ∈ _d180 n (j - 1) := _d193 (hqmem y _L12)
     have h5 : y ∉ (_d180 n (j - 1)).dropLast := by
      dsimp [_d185] at hy; simp only [hj0, h14, ↓reduceIte] at hy; exact hy
     have h6 : y = (_d180 n (j - 1)).getLast (_d184 hn _) := by
      have h16 := _L68 (_d184 hn (j - 1)); rw [← h16, _L8, _L11] at h17; exact h17.resolve_left h5
     rcases _d198 hn hj1 h14 with ⟨utail, h11⟩
     have h1 : ∃ Rtail, _d197 n (j + 1) = y :: Rtail := by
      refine ⟨utail ++ (List.range' (j + 1 + 1) (n - 1 - (j + 1))).flatMap (_d186 n), ?_⟩
      dsimp [_d197]; rw [h11, ← h6, _L31]
     rcases h1 with ⟨Rtail, h7⟩
     rw [h7] at hih
     have hynq' : y ∉ q' := (_L16.mp hqnd).1; have h10 := sublist_of_sublist_cons_of_not_mem hih hynq'; have h13 : (y :: q').Sublist (y :: Rtail) := h10.cons_cons y; rw [← h7] at h13; exact h13.trans (_L93 _ _)
theorem newey_upper : ∀ n : ℕ, 3 ≤ n →
 ∃ s : List ℕ, Good n s ∧ s.length = n ^ 2 + 4 - 2 * n := by
 intro n hn
 refine ⟨_d187 n, ⟨fun x hx => _d189 hx, fun σ h9 => ?_⟩, _d192 hn⟩
 have h6 : 1 ∈ σ := h9.mem_iff.mpr (_L133.mpr (by omega))
 rcases _L143 h6 with ⟨p, q, rfl⟩
 have hnd : (p ++ 1 :: q).Nodup := h9.nodup_iff.mpr List.nodup_range'; have h14 : p.Nodup := hnd.sublist (_L75 _ _); have h15 : q.Nodup := hnd.sublist ((_L136 _ _).trans (_L93 _ _))
 have h12 : 1 ∉ p := fun hc =>
  (_L29.mp hnd).2.2 1 hc 1 _L12 rfl
 have h13 : 1 ∉ q := (_L16.mp ((_L29.mp hnd).2.1)).1
 have h4 : ∀ x ∈ p ++ 1 :: q, 1 ≤ x ∧ x ≤ n := fun x hx => by
  have := h9.mem_iff.mp hx; rw [_L133] at this; omega
 have h10 : ∀ x ∈ p, 2 ≤ x ∧ x ≤ n := fun x hx => by
  have := h4 x (_L65 _ hx)
  have hne : x ≠ 1 := fun h => h12 (h ▸ hx)
  omega
 have h11 : ∀ x ∈ q, 2 ≤ x ∧ x ≤ n := fun x hx => by
  have := h4 x (_L76 _ (_L67 1 hx))
  have hne : x ≠ 1 := fun h => h13 (h ▸ hx)
  omega
 have h3 : p.length + 1 + q.length = n := by
  have := h9.length_eq; simp only [_L5, _L34, _L74] at this; omega
 let j := p.length
 have h7 : j < n := by dsimp [j]; omega
 have h0 : List.range n = List.range j ++ [j] ++ List.range' (j + 1) (n - 1 - j) := by
  have h1 : n = j + (1 + (n - 1 - j)) := by omega
  conv_lhs => rw [h1, _L161, ← List.range'_append]
  rw [← List.range'_append, ← _L161]
  simp [_L0]
 have h2 : _d187 n =
  (List.range j).flatMap (_d186 n) ++ [1] ++ _d197 n j := by
  dsimp [_d187, _d197]; rw [h0]; simp [_L49, _d186, _L0]
 have h8 := _d196 hn j (by omega) p h14 h10 le_rfl
 have h5 := _d199 hn (n - 1 - j) j h7 rfl q h15 h11 (by dsimp [j]; omega)
 rw [h2]
 have h1 := h8.append (List.Sublist.refl [1]); simpa [_L0] using h1.append h5
theorem _d200 {A : Finset ℕ} {s : List ℕ} (hs : KComplete A 1 s) :
 A.card ≤ s.length := by
 have h0 : A ⊆ s.toFinset := by
  intro x hx; rw [_L24]
  exact _L6.mp (hs [x] (_L22 x) rfl (by simp [hx]))
 exact (_L36 h0).trans (_L144 s)
theorem _d201 (l : List ℕ) (S : Finset ℕ) :
 (l.filter (fun x => decide (x ∈ S))).length = ∑ z ∈ S, l.count z := by
 induction l with
 | nil => simp
 | cons a l ih =>
  by_cases ha : a ∈ S
  · have hfl : (a :: l).filter (fun x => decide (x ∈ S)) =
     a :: l.filter (fun x => decide (x ∈ S)) :=
     _L120 (by simp [ha])
    have hc : ∑ z ∈ S, (a :: l).count z = (∑ z ∈ S, l.count z) + 1 := by
     rw [← _L44 S (fun z => (a :: l).count z) ha]
     rw [← _L44 S (fun z => l.count z) ha]
     have h1 : (a :: l).count a = l.count a + 1 := by simp
     have h2 : ∑ z ∈ S.erase a, (a :: l).count z = ∑ z ∈ S.erase a, l.count z := by
      apply _L89 rfl
      intro z hz; have hne : z ≠ a := (_L4.mp hz).1; simp [hne.symm]
     rw [h1, h2]
     omega
    rw [hfl, _L34, ih, hc]
  · have hfl : (a :: l).filter (fun x => decide (x ∈ S)) =
     l.filter (fun x => decide (x ∈ S)) :=
     _L121 (by simp [ha])
    have hc : ∑ z ∈ S, (a :: l).count z = ∑ z ∈ S, l.count z := by
     apply _L89 rfl
     intro z hz
     have hne : z ≠ a := fun h => ha (h ▸ hz)
     simp [hne.symm]
    rw [hfl, ih, hc]
theorem _d202 {A : Finset ℕ} {pre mid p : List ℕ}
 (hs : GoodA A (pre ++ mid))
 (h5 : p.Nodup) (hpA : ∀ x ∈ p, x ∈ A) (hnp : ¬ p.Sublist pre) :
 GoodA (A \ p.toFinset) (mid.filter (fun x => decide (x ∉ p.toFinset))) := by
 let S := p.toFinset
 refine ⟨fun x hx => ?_, fun σ hnd h4 => ?_⟩
 · simp only [_L37, decide_eq_true_eq] at hx
   exact _L1.mpr ⟨hs.1 x (_L76 _ hx.1), hx.2⟩
 · have hS : ∀ x ∈ σ, x ∈ A ∧ x ∉ S := fun x hx =>
    _L1.mp ((h4 x).mp hx)
   have h1 : (p ++ σ).Nodup := by
    rw [_L29]
    refine ⟨h5, hnd, fun x hx1 y hx2 he =>
     (hS y hx2).2 (he ▸ _L24.mpr hx1)⟩
   have h0 : ∀ x, x ∈ p ++ σ ↔ x ∈ A := by
    intro x
    constructor
    · intro hx
      rcases _L8.mp hx with hx | hx
      · exact hpA x hx
      · exact (hS x hx).1
    · intro hx
      by_cases hp : x ∈ p
      · exact _L65 _ hp
      · have hxs : x ∉ S := by simpa [S] using hp
        exact _L76 _ ((h4 x).mpr (_L1.mpr ⟨hx, hxs⟩))
   have h3 : (p ++ σ).Sublist (pre ++ mid) := hs.2 (p ++ σ) h1 h0; have h2 : σ.Sublist mid := _d15 h3 hnp
   exact _d12 h2 (fun x hx => decide_eq_true (hS x hx).2)
theorem _d203 {A : Finset ℕ} {mid suf q : List ℕ}
 (hs : GoodA A (mid ++ suf))
 (h1 : q.Nodup) (hqA : ∀ x ∈ q, x ∈ A) (hnq : ¬ q.Sublist suf) :
 GoodA (A \ q.toFinset) (mid.filter (fun x => decide (x ∉ q.toFinset))) := by
 have h2 : GoodA A (suf.reverse ++ mid.reverse) := by simpa [_L27] using _d8 hs
 have hnq' : ¬ q.reverse.Sublist suf.reverse := fun h =>
  hnq (by simpa using _L57.mpr h)
 have hr := _d202 h2 (_L119.mpr h1)
  (fun x hx => hqA x (_L42.mp hx)) hnq'
 have h0 := _d8 hr; simpa [List.filter_reverse, List.toFinset_reverse] using h0
theorem _d204 {A : Finset ℕ} {s : List ℕ}
 (hA : 2 ≤ A.card) (hs : KComplete A 2 s) :
 2 * A.card ≤ s.length + 1 := by
 by_contra! hlt
 have hs1 : KComplete A 1 s := _d4 (by omega) hA hs
 have h0 : ∀ x y : ℕ, x ∈ A → y ∈ A → x ≠ y → s.count x ≤ 1 → s.count y ≤ 1 → False := by
  intro x y hx hy hne hcx hcy
  have hxy : [x, y].Sublist s :=
   hs [x, y] (by simp [hne]) rfl (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> assumption)
  have hyx : [y, x].Sublist s :=
   hs [y, x] (by simp [hne.symm]) rfl (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> assumption)
  have hx1 : s.count x = 1 :=
   _L39 hcx (_L13.mpr (hxy.mem _L12))
  have hy1 : s.count y = 1 :=
   _L39 hcy (_L13.mpr (hyx.mem _L12))
  have h13 : (s.filter (fun z => decide (z ∈ ({x, y} : Finset ℕ)))).length = 2 := by rw [_d201 s {x, y}, _L55 hne, hx1, hy1]
  let f := s.filter (fun z => decide (z ∈ ({x, y} : Finset ℕ)))
  have h5 : [x, y].Sublist f :=
   _d12 hxy (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> simp)
  have h6 : [y, x].Sublist f :=
   _d12 hyx (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> simp)
  have h9 : [x, y] = f := List.Sublist.eq_of_length h5 (by dsimp [f]; rw [h13])
  have h10 : [y, x] = f := List.Sublist.eq_of_length h6 (by dsimp [f]; rw [h13])
  have : x = y := by
   have := h9.trans h10.symm
   injection this
  exact hne this
 let S1 := A.filter (fun x => s.count x ≤ 1)
 have h3 : S1.card ≤ 1 := by
  by_contra! hgt
  obtain ⟨x, hx, y, hy, hxy⟩ := _L108.mp hgt; have hx' := _L20.mp hx; have hy' := _L20.mp hy; exact h0 x y hx'.1 hy'.1 hxy hx'.2 hy'.2
 have h8 : ∑ x ∈ A, s.count x ≤ s.length := by
  have := _d18 s A; omega
 have h7 : 2 * A.card - 1 ≤ ∑ x ∈ A, s.count x := by
  have h12 : S1 ⊆ A := _L90 _ A
  have h11 : ∑ x ∈ A, s.count x = (∑ x ∈ S1, s.count x) + ∑ x ∈ A \ S1, s.count x := by
   rw [← Finset.sum_sdiff h12]
   omega
  have h14 : ∀ x ∈ A, 1 ≤ s.count x := fun x hx =>
   _L13.mpr (_L6.mp (hs1 [x] (_L22 x) rfl (by simp [hx])))
  have h1 : S1.card ≤ ∑ x ∈ S1, s.count x := by
   calc S1.card = ∑ _x ∈ S1, 1 := by simp
     _ ≤ ∑ x ∈ S1, s.count x := _L35 fun x hx => h14 x (_L20.mp hx).1
  have h2 : 2 * (A \ S1).card ≤ ∑ x ∈ A \ S1, s.count x := by
   calc 2 * (A \ S1).card = ∑ _x ∈ A \ S1, 2 := by simp [mul_comm]
     _ ≤ ∑ x ∈ A \ S1, s.count x := _L35 fun x hx => by
       have := _L1.mp hx
       have h15 : ¬ (s.count x ≤ 1) := fun h => this.2 (_L20.mpr ⟨this.1, h⟩)
       omega
  have h4 : S1.card + (A \ S1).card = A.card := by
   rw [_L33 h12]
   have := _L36 h12; omega
  omega
 omega
theorem _d205 {A : Finset ℕ} {k : ℕ} {s : List ℕ}
 (hs : KComplete A k s) (hne : ¬ KComplete A k []) :
 ∃ pre suf : List ℕ, ∃ a : ℕ,
  s = pre ++ [a] ++ suf ∧ a ∈ s ∧ KComplete A k (pre ++ [a]) ∧ ¬ KComplete A k pre := by
 classical
 have hex : ∃ m, KComplete A k (s.take m) := ⟨s.length, by simpa using hs⟩
 let m := Nat.find hex; have hm : KComplete A k (s.take m) := Nat.find_spec hex
 have hm0 : 0 < m := by
  by_contra! h0
  have hz : m = 0 := by omega
  rw [hz, List.take_zero] at hm
  exact hne hm
 have h5 : m ≤ s.length := Nat.find_min' hex (by simpa using hs)
 have h6 : ¬ KComplete A k (s.take (m - 1)) := Nat.find_min hex (by omega)
 have h3 : m - 1 < s.length := by omega
 let a := s[m - 1]
 have h4 : s = s.take (m - 1) ++ [a] ++ s.drop m := by
  have h1 : s.take m = s.take (m - 1) ++ [a] := by
   have : m = (m - 1) + 1 := by omega
   conv_lhs => rw [this, _L123 h3]
  rw [← h1]
  exact (_L99 m s).symm
 have h2 : s.take m = s.take (m - 1) ++ [a] := by
  have : m = (m - 1) + 1 := by omega
  conv_lhs => rw [this, _L123 h3]
 rw [h2] at hm
 exact ⟨s.take (m - 1), s.drop m, a, h4, _L113 h3, hm, h6⟩
theorem _d206 {A : Finset ℕ} {k : ℕ} {s : List ℕ}
 (hs : KComplete A k s) (hne : ¬ KComplete A k []) :
 ∃ pre suf : List ℕ, ∃ c : ℕ,
  s = pre ++ [c] ++ suf ∧ c ∈ s ∧ KComplete A k ([c] ++ suf) ∧ ¬ KComplete A k suf := by
 obtain ⟨pre', suf', c, h2, hc, hkc, h1⟩ :=
  _d205 (_d5 hs) hne
 have h0 : s = suf'.reverse ++ [c] ++ pre'.reverse := by
  have := congrArg List.reverse h2; simpa [_L27, _L0] using this
 have hc' : c ∈ s := _L42.mp hc
 have hkc' : KComplete A k ([c] ++ pre'.reverse) := by
  have := _d5 hkc; simpa using this
 have hnot' : ¬ KComplete A k pre'.reverse := fun h =>
  h1 (by simpa using _d5 h)
 exact ⟨suf'.reverse, pre'.reverse, c, h0, hc', hkc', hnot'⟩
theorem _d207 {A : Finset ℕ} {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ A.card) :
 ¬ KComplete A k [] := by
 intro hc; let σ := A.toList.take k
 have h0 : σ.length = k := by
  dsimp [σ]; rw [_L98, Finset.length_toList]; omega
 have h1 := hc σ ((Finset.nodup_toList A).sublist (_L118 _ _)) h0
  (fun x hx => Finset.mem_toList.mp (_L153 hx))
 rw [List.sublist_nil] at h1
 rw [h1, _L78] at h0
 omega
theorem _d208 {A : Finset ℕ} {T suf : List ℕ} {a : ℕ}
 (hs : ∀ x ∈ T ++ [a] ++ suf, x ∈ A)
 (hk : KComplete A 1 (T ++ [a])) (h7 : ¬ KComplete A 1 T) :
 a ∈ A ∧ a ∉ T ∧ (∀ x ∈ A, x ≠ a → x ∈ T) ∧ A.card - 1 ≤ T.length := by
 have haA : a ∈ A := hs a (by simp)
 have h0 : ¬ [a].Sublist T := by
  simp only [KComplete, Classical.not_forall] at h7
  rcases h7 with ⟨σ, hnd, h5, h6, h8⟩
  obtain ⟨x, rfl⟩ := _L145.mp h5; have h2 : [x].Sublist (T ++ [a]) := hk [x] hnd rfl h6; rw [_L6] at h2 h8; rw [_L8, _L11] at h2
  rcases h2 with hxT | rfl
  · exact absurd hxT h8
  · simpa [_L6] using h8
 have haT : a ∉ T := by simpa [_L6] using h0
 have h4 : ∀ x ∈ A, x ≠ a → x ∈ T := by
  intro x hxA hne
  have h8 := _L6.mp (hk [x] (_L22 x) rfl (by simp [hxA]))
  rw [_L8, _L11] at h8
  exact h8.resolve_right hne
 have h1 : A.erase a ⊆ T.toFinset := by
  intro x hx
  rcases _L4.mp hx with ⟨hne, hxA⟩
  exact _L24.mpr (h4 x hxA hne)
 have h3 : A.card - 1 ≤ T.length := by
  have := (_L36 h1).trans (_L144 T); rw [_L10 haA] at this; exact this
 exact ⟨haA, haT, h4, h3⟩
theorem _d209 :
 ∀ n : ℕ, ∀ {A : Finset ℕ} {s : List ℕ}, A.card = n → GoodA A s → 1 ≤ n →
  ∃ x ∈ A, n ≤ s.count x := by
 intro n
 induction n with
 | zero => intro A s _ _ h1; omega
 | succ n ih =>
  intro A s h5 hgood _
  rcases eq_or_lt_of_le (Nat.zero_le n) with h0 | hnpos
  · subst h0
    obtain ⟨x, hxA⟩ := Finset.card_eq_one.mp h5; subst hxA
    refine ⟨x, Finset.mem_singleton_self x, ?_⟩
    have h10 := hgood.2 [x] (_L22 x) (by simp)
    exact _L13.mpr (_L6.mp h10)
  · have hk1 : KComplete A 1 s :=
     _d4 (by omega) (by omega) (_d3.mp hgood.2)
    obtain ⟨T, suf, a, h9, _, hkT, h6⟩ :=
     _d205 hk1 (_d207 (by omega) (by omega))
    subst h9; obtain ⟨haA, haT, _, _⟩ := _d208 hgood.1 hkT h6
    have h8 : GoodA (A \ {a}) (suf.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) := by
     simpa [_L0] using
      (_d202 (A := A) (pre := T) (mid := a :: suf) (p := [a])
       (by simpa [_L0] using hgood)
       (_L22 a) (by simp [haA])
       (by simpa [_L6] using haT))
    have hmid' : GoodA (A.erase a) (suf.filter (fun z => decide (z ≠ a))) := by simpa [_L60] using h8
    have hcard' : (A.erase a).card = n := by
     rw [_L10 haA, h5]
     omega
    obtain ⟨y, hyE, hyc⟩ := ih hcard' hmid' (by omega)
    have hyA := (_L4.mp hyE).2; have h11 : y ≠ a := (_L4.mp hyE).1
    have h3 : y ∈ T :=
     (_d208 hgood.1 hkT h6).2.2.1 y hyA h11
    have h4 : (suf.filter (fun z => decide (z ≠ a))).count y ≤ suf.count y := by simp [_L86, h11]
    have h7 : 1 ≤ T.count y := _L13.mpr h3
    have h2 : (T ++ [a] ++ suf).count y = T.count y + ([a] : List ℕ).count y + suf.count y := by
     simp [_L2, _L64]
     omega
    refine ⟨y, hyA, ?_⟩
    omega
theorem _d210 (l : List ℕ) (a : ℕ) :
 (l.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))).length + l.count a = l.length := by
 have h := _d18 l {a}; simpa using h.symm
theorem _d211 {x y b : ℕ} {pre : List ℕ}
 (h1 : [x, y].Sublist (pre ++ [b])) (hyb : y ≠ b) : [x, y].Sublist pre := by
 rw [_L40] at h1
 rcases h1 with ⟨u, v, huv, hu, hv⟩
 rw [_L142] at hv
 rcases hv with rfl | rfl
 · simp only [_L25] at huv
   rwa [huv]
 · have : y = b := by
    have h0 := congrArg List.getLast? huv
    rcases u with _ | ⟨u0, us⟩
    · simp at huv
    · simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil b [])] at h0
      simpa using h0
   exact absurd this hyb
theorem _d212 {l : List ℕ} {a : ℕ} (h : a ∉ l) :
 (l ++ [a]).filter (fun z => decide (z ∉ ({a} : Finset ℕ))) = l := by
 rw [_L18]
 have h1 : l.filter (fun z => decide (z ∉ ({a} : Finset ℕ))) = l :=
  _L63.mpr (fun z hz => by simp; rintro rfl; exact h hz)
 have h2 : ([a] : List ℕ).filter (fun z => decide (z ∉ ({a} : Finset ℕ))) = [] := by simp
 rw [h1, h2, _L25]
theorem _d213 {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 1) : 1 ≤ s.length := by
 have h1 := _d200 (_d4 (by omega) (by omega) (_d3.mp h.2))
 omega
theorem _d214 {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 2) : 3 ≤ s.length := by
 have hk2 : KComplete A 2 s := hc ▸ _d3.mp h.2
 have h2 := _d204 (by omega) hk2
 omega
theorem m3_lb {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 3) : 7 ≤ s.length := by
 have hk1 : KComplete A 1 s :=
  _d4 (by omega) (by omega) (_d3.mp h.2)
 obtain ⟨T, suf, a, rfl, _, hkT, h8⟩ :=
  _d205 hk1 (_d207 (by omega) (by omega))
 obtain ⟨haA, haT, _, h4⟩ := _d208 h.1 hkT h8
 have h2 : GoodA (A \ {a}) (suf.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) := by
  simpa [_L0] using
   (_d202 (A := A) (pre := T) (mid := a :: suf) (p := [a])
    (by simpa [_L0] using h)
    (_L22 a) (by simp [haA])
    (by simpa [_L6] using haT))
 have hcard' : (A \ {a}).card = 2 := by rw [_L60, _L10 haA, hc]
 have h3 : 3 ≤ (suf.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))).length :=
  _d214 h2 hcard'
 have h0 : (suf.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))).length + suf.count a = suf.length :=
  _d210 suf a
 by_cases hca : 1 ≤ suf.count a
 · simp only [_L5, _L15]
   omega
 · have h9 : suf.count a = 0 := by omega
   have h5 : a ∉ suf := _L9.mp h9
   have h7 : GoodA (A \ {a}) ((T ++ [a]).filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) :=
    _d203 (A := A) (mid := T ++ [a]) (suf := suf) (q := [a]) h
     (_L22 a) (by simp [haA]) (by simpa [_L6] using h5)
   have hTf : 3 ≤ ((T ++ [a]).filter (fun z => decide (z ∉ ({a} : Finset ℕ)))).length :=
    _d214 h7 hcard'
   have h1 : (T ++ [a]).filter (fun z => decide (z ∉ ({a} : Finset ℕ))) = T :=
    _d212 haT
   rw [h1] at hTf
   simp only [_L5, _L15]
   omega
theorem _d215 {A : Finset ℕ} {s : List ℕ}
 (hA : 3 ≤ A.card) (hs : KComplete A 3 s) :
 3 * A.card - 2 ≤ s.length := by
 by_contra! hlt
 have hs1 : KComplete A 1 s := _d4 (by omega) hA hs
 by_cases h1 : ∃ a ∈ A, s.count a ≤ 1
 · rcases h1 with ⟨a, haA, hca⟩
   have h10 : a ∈ s :=
    _L6.mp (hs1 [a] (_L22 a) rfl (by simp [haA]))
   have h20 : s.count a = 1 := _L39 hca (_L13.mpr h10)
   rcases _L143 h10 with ⟨T, suf, rfl⟩
   have haT : a ∉ T := by
    have : T.count a + (suf.count a + 1) = 1 := by simpa [_L2] using h20
    exact _L9.mp (by omega)
   have h14 : a ∉ suf := by
    have : T.count a + (suf.count a + 1) = 1 := by simpa [_L2] using h20
    exact _L9.mp (by omega)
   have hkT : KComplete (A.erase a) 2 T := by
    intro σ hnd hlen h23
    have haσ : a ∉ σ := fun hc => (_L4.mp (h23 a hc)).1 rfl
    have hnd' : (σ ++ [a]).Nodup := by
     rw [_L29]
     refine ⟨hnd, _L22 a, fun x hx y hy he => ?_⟩
     have hxa : x = a := he.trans (_L11.mp hy); exact haσ (hxa ▸ hx)
    have h25 := hs (σ ++ [a]) hnd' (by simpa using hlen) (fun x hx => by
     rcases _L8.mp hx with hx | hx
     · exact (_L4.mp (h23 x hx)).2
     · simp only [_L11] at hx; subst hx; exact haA)
    have hsub' : (σ ++ [a]).Sublist ((T ++ [a]) ++ suf) := by simpa [_L0] using h25
    have h1' := _d16 hsub'
     (by simp [_L6, h14])
    exact _d195 h1' haσ
   have h16 : KComplete (A.erase a) 2 suf := by
    intro σ hnd hlen h23
    have haσ : a ∉ σ := fun hc => (_L4.mp (h23 a hc)).1 rfl
    have hnd' : (a :: σ).Nodup := _L16.mpr ⟨haσ, hnd⟩
    have h25 := hs (a :: σ) hnd' (by simpa using hlen) (fun x hx => by
     rcases _L3.mp hx with rfl | hx
     · exact haA
     · exact (_L4.mp (h23 x hx)).2)
    have hsub' : ([a] ++ σ).Sublist (T ++ (a :: suf)) := by simpa using h25
    have h1' := _d15 hsub'
     (by simp [_L6, haT])
    exact sublist_of_sublist_cons_of_not_mem h1' haσ
   have h9 : (A.erase a).card = A.card - 1 := _L10 haA
   have h2T := _d204 (by omega) hkT
   have h13 := _d204 (by omega) h16
   simp only [_L5, _L34] at hlt
   omega
 · push Not at h1
   let S2 := A.filter (fun x => s.count x ≤ 2)
   have h6 : ∑ x ∈ A, s.count x ≤ s.length := by
    have := _d18 s A; omega
   have h5 : 2 * S2.card + 3 * (A \ S2).card ≤ ∑ x ∈ A, s.count x := by
    have h15 : S2 ⊆ A := _L90 _ A
    have h12 : ∑ x ∈ A, s.count x = (∑ x ∈ S2, s.count x) + ∑ x ∈ A \ S2, s.count x := by
     rw [← Finset.sum_sdiff h15]
     omega
    have h22 : 2 * S2.card ≤ ∑ x ∈ S2, s.count x := by
     calc 2 * S2.card = ∑ _x ∈ S2, 2 := by simp [mul_comm]
       _ ≤ ∑ x ∈ S2, s.count x := _L35 fun x hx =>
         h1 x (_L20.mp hx).1
    have h21 : 3 * (A \ S2).card ≤ ∑ x ∈ A \ S2, s.count x := by
     calc 3 * (A \ S2).card = ∑ _x ∈ A \ S2, 3 := by simp [mul_comm]
       _ ≤ ∑ x ∈ A \ S2, s.count x := _L35 fun x hx => by
         have := _L1.mp hx
         have h24 : ¬ (s.count x ≤ 2) := fun hc => this.2 (_L20.mpr ⟨this.1, hc⟩)
         omega
    omega
   have h0 : S2.card + (A \ S2).card = A.card := by
    have h15 : S2 ⊆ A := _L90 _ A; rw [_L33 h15]; have := _L36 h15; omega
   have h3 : 3 ≤ S2.card := by omega
   obtain ⟨B, h19, h8⟩ := Finset.exists_subset_card_eq h3
   let f := s.filter (fun z => decide (z ∈ B))
   have h11 : f.length ≤ 6 := by
    dsimp [f]; rw [_d201 s B]
    calc ∑ z ∈ B, s.count z ≤ ∑ _z ∈ B, 2 := _L35 fun z hz =>
          (_L20.mp (h19 hz)).2
      _ = 2 * B.card := by simp [mul_comm]
      _ = 6 := by omega
   have h4 : GoodA B f := by
    refine ⟨fun x hx => by
     simp only [f, _L37, decide_eq_true_eq] at hx
     exact hx.2, fun σ hnd h23 => ?_⟩
    have h17 : σ.length = 3 := by
     have heq : σ.toFinset = B := by ext x; rw [_L24, h23 x]
     rw [← heq, _L92 hnd] at h8
     exact h8
    have h18 : ∀ x ∈ σ, x ∈ A := fun x hx =>
     (_L20.mp (h19 ((h23 x).mp hx))).1
    exact _d12 (hs σ hnd h17 h18)
     (fun x hx => decide_eq_true ((h23 x).mp hx))
   have h7 := m3_lb h4 h8; omega
theorem m4_lb {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 4) : 12 ≤ s.length := by
 by_contra! hlt
 have hk1 : KComplete A 1 s :=
  _d4 (by omega) (by omega) (_d3.mp h.2)
 obtain ⟨T, suf, a, rfl, _, hkT, h9⟩ :=
  _d205 hk1 (_d207 (by omega) (by omega))
 obtain ⟨haA, haT, _, h5⟩ := _d208 h.1 hkT h9
 have h3 : GoodA (A \ {a}) (suf.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) := by
  simpa [_L0] using
   (_d202 (A := A) (pre := T) (mid := a :: suf) (p := [a])
    (by simpa [_L0] using h)
    (_L22 a) (by simp [haA])
    (by simpa [_L6] using haT))
 have hcard' : (A \ {a}).card = 3 := by rw [_L60, _L10 haA, hc]
 have h4 : 7 ≤ (suf.filter (fun z => decide (z ∉ ({a} : Finset ℕ)))).length :=
  m3_lb h3 hcard'
 have h0 := _d210 suf a; simp only [_L5, _L15] at hlt
 have h10 : suf.count a = 0 := by omega
 have h6 : a ∉ suf := _L9.mp h10
 have h8 : GoodA (A \ {a}) ((T ++ [a]).filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) :=
  _d203 (A := A) (mid := T ++ [a]) (suf := suf) (q := [a]) h
   (_L22 a) (by simp [haA]) (by simpa [_L6] using h6)
 have h2 : (T ++ [a]).filter (fun z => decide (z ∉ ({a} : Finset ℕ))) = T :=
  _d212 haT
 have h1 : GoodA (A \ {a}) T := by rwa [h2] at h8
 have hT7 := m3_lb h1 hcard'; omega
theorem _d216 {A : Finset ℕ} {s : List ℕ}
 (hA : 2 ≤ A.card) (hs : GoodA A s) :
 ∃ T U suf : List ℕ, ∃ a b : ℕ,
  s = T ++ [a] ++ U ++ [b] ++ suf ∧
  a ∈ A ∧ b ∈ A ∧ a ≠ b ∧
  a ∉ T ∧ b ∉ U ∧ ¬ [a, b].Sublist (T ++ [a] ++ U) ∧
  (∀ x ∈ A, x ≠ a → x ∈ T) ∧
  (∀ x ∈ A, x ≠ a → x ≠ b → x ∈ U) ∧
  A.card - 1 ≤ T.length ∧ A.card - 2 ≤ U.length := by
 classical
 have h29 : KComplete A A.card s := _d3.mp hs.2
 have hk1 : KComplete A 1 s := _d4 (by omega) (by omega) h29
 have hk2 : KComplete A 2 s := _d4 hA le_rfl h29
 have h32 : ∃ m, KComplete A 1 (s.take m) := ⟨s.length, by simpa using hk1⟩
 have h33 : ∃ m, KComplete A 2 (s.take m) := ⟨s.length, by simpa using hk2⟩
 let m₁ := Nat.find h32; let m₂ := Nat.find h33; have hm1 : KComplete A 1 (s.take m₁) := Nat.find_spec h32; have hm2 : KComplete A 2 (s.take m₂) := Nat.find_spec h33
 have h12 : 0 < m₁ := by
  by_contra! h0
  have hz : m₁ = 0 := by omega
  rw [hz, List.take_zero] at hm1
  exact _d207 (by omega) (by omega) hm1
 have h19 : m₁ ≤ s.length := Nat.find_min' h32 (by simpa using hk1)
 have h20 : m₂ ≤ s.length := Nat.find_min' h33 (by simpa using hk2)
 have h3 : m₁ - 1 < s.length := by omega
 have h11 : ¬ KComplete A 1 (s.take (m₁ - 1)) := Nat.find_min h32 (Nat.sub_lt h12 Nat.zero_lt_one)
 have h14 : 0 < m₂ := by
  by_contra! h0
  have hz : m₂ = 0 := by omega
  rw [hz, List.take_zero] at hm2
  exact _d207 (by omega) hA hm2
 have h4 : m₂ - 1 < s.length := by omega
 have h13 : ¬ KComplete A 2 (s.take (m₂ - 1)) := Nat.find_min h33 (Nat.sub_lt h14 Nat.zero_lt_one); let T := s.take (m₁ - 1); let a := s[m₁ - 1]'h3
 have h22 : s.take m₁ = T ++ [a] := by
  have : m₁ = (m₁ - 1) + 1 := Nat.succ_pred_eq_of_pos h12 |>.symm
  conv_lhs => rw [this, _L123 h3]
 have hs1 : s = T ++ [a] ++ s.drop m₁ := by
  rw [← h22]
  exact (_L99 m₁ s).symm
 have h10 := _d208 (hs1 ▸ hs.1) (h22 ▸ hm1) h11; have haA : a ∈ A := h10.1; have haT : a ∉ T := h10.2.1; have h27 : ∀ x ∈ A, x ≠ a → x ∈ T := h10.2.2.1; have h25 : A.card - 1 ≤ T.length := h10.2.2.2
 have h5 : m₁ < m₂ := by
  by_contra! hle
  have h36 : (s.take m₂).Sublist (s.take m₁) := by
   have : s.take m₂ = (s.take m₁).take m₂ := by rw [List.take_take, Nat.min_eq_left hle]
   rw [this]
   exact _L118 _ _
  have h18 : KComplete A 2 (T ++ [a]) := _d2 hm2 (h22 ▸ h36)
  have h24 : (A.erase a).Nonempty := by
   rw [← _L56, _L10 haA]
   omega
  obtain ⟨x, hxE⟩ := h24
  rcases _L4.mp hxE with ⟨h37, hxA⟩
  have hax := h18 [a, x] (by simp [h37.symm]) rfl
   (fun z hz => by rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> assumption)
  have hax' : [a, x].Sublist (T ++ [a]) := hax
  have h23 : [x].Sublist ([a]) := by
   have : ¬ [a].Sublist T := by simpa [_L6] using haT
   exact _d15 (by simpa using hax') this
  rw [_L6, _L11] at h23
  exact h37 h23
 let U := (s.drop m₁).take (m₂ - 1 - m₁); let b := s[m₂ - 1]'h4; let suf := s.drop m₂
 have h7 : s.take m₂ = T ++ [a] ++ U ++ [b] := by
  have h1 : s.take m₂ = s.take (m₂ - 1) ++ [b] := by
   have : m₂ = (m₂ - 1) + 1 := Nat.succ_pred_eq_of_pos h14 |>.symm
   conv_lhs => rw [this, _L123 h4]
  have h2 : s.take (m₂ - 1) = s.take m₁ ++ (s.drop m₁).take (m₂ - 1 - m₁) := by
   have : m₂ - 1 = m₁ + (m₂ - 1 - m₁) := by omega
   conv_lhs => rw [this, List.take_add]
  rw [h1, h2, h22]
 have hs2 : s = T ++ [a] ++ U ++ [b] ++ suf := by
  rw [← h7]
  exact (_L99 m₂ s).symm
 have hbA : b ∈ A := hs.1 b (_L113 h4)
 have h8 : ¬ KComplete A 2 (T ++ [a] ++ U) := by
  have h2 : s.take (m₂ - 1) = T ++ [a] ++ U := by
   have : m₂ - 1 = m₁ + (m₂ - 1 - m₁) := by omega
   rw [this, List.take_add, h22]
  rwa [← h2]
 have hm2' : KComplete A 2 (T ++ [a] ++ U ++ [b]) := by rwa [← h7]
 have h21 : a ≠ b := by
  intro hab; simp only [KComplete, Classical.not_forall] at h8
  rcases h8 with ⟨σ, hnd, h34, h35, h36⟩
  obtain ⟨x, y, rfl⟩ := _L127.mp h34; have hxy := hm2' [x, y] hnd rfl h35
  have h30 : y = a := by
   by_contra hya
   apply h36
   exact _d211 hxy (fun hyb => hya (hyb.trans hab.symm))
  subst h30
  have hxa : x ≠ a := fun h => (_L16.mp hnd).1 (by simp [h])
  have hxT := h27 x (h35 x _L12) hxa; apply h36
  exact ((_L6.mpr hxT).append (List.Sublist.refl [a])).trans
   (by simp [_L0])
 have hbU : b ∉ U := by
  intro hbU; apply h8; intro σ hnd h34 h35; obtain ⟨x, y, rfl⟩ := _L127.mp h34
  by_cases hyb : y = b
  · subst hyb
    have h16 : x ∈ T ++ [a] := by
     by_cases hxa : x = a
     · subst hxa; simp
     · exact _L65 _ (h27 x (h35 x _L12) hxa)
    exact ((_L6.mpr h16).append (_L6.mpr hbU))
  · have hxy := hm2' [x, y] hnd rfl h35
    exact _d211 hxy hyb
 have h15 : ¬ [a, b].Sublist (T ++ [a] ++ U) := by
  intro h36
  have hsub' : ([a] ++ [b]).Sublist (T ++ ([a] ++ U)) := by simpa [_L0] using h36
  have h17 : [b].Sublist ([a] ++ U) :=
   _d15 hsub' (by simpa [_L6] using haT)
  rw [_L6, _L8, _L11] at h17
  rcases h17 with hba | hb_mem
  · exact h21 hba.symm
  · exact hbU hb_mem
 have h28 : ∀ x ∈ A, x ≠ a → x ≠ b → x ∈ U := by
  intro x hxA hxa hxb
  have hax := hm2' [a, x] (by simp [hxa.symm]) rfl
   (fun z hz => by rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> assumption)
  have h31 : ([a] ++ [x]).Sublist (T ++ ([a] ++ U ++ [b])) := by simpa [_L0] using hax
  have h23 : [x].Sublist ([a] ++ U ++ [b]) :=
   _d15 h31 (by simpa [_L6] using haT)
  rw [_L6, _L8, _L8,
   _L11, _L11] at h23
  rcases h23 with (hxa' | hxU) | hxb'
  · exact absurd hxa' hxa
  · exact hxU
  · exact absurd hxb' hxb
 have h26 : A.card - 2 ≤ U.length := by
  have h9 : (A.erase a).erase b ⊆ U.toFinset := by
   intro x hx
   rcases _L4.mp hx with ⟨hxb, hxE⟩
   rcases _L4.mp hxE with ⟨hxa, hxA⟩
   exact _L24.mpr (h28 x hxA hxa hxb)
  have h6 : ((A.erase a).erase b).card = A.card - 2 := by
   have hbE : b ∈ A.erase a := _L4.mpr ⟨h21.symm, hbA⟩; rw [_L10 hbE, _L10 haA]; omega
  have := (_L36 h9).trans (_L144 U)
  rwa [h6] at this
 exact ⟨T, U, suf, a, b, hs2, haA, hbA, h21, haT, hbU, h15, h27, h28, h25, h26⟩
theorem m5_lb {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 5) : 19 ≤ s.length := by
 by_contra! hlt
 obtain ⟨T, U, suf, a, b, h35, haA, hbA, h21, haT, hbU, h15, h26, _, h24, h25⟩ :=
  _d216 (by omega) h
 subst h35
 have h22 : GoodA (A \ {a, b}) (suf.filter (fun z => decide (z ∉ ({a, b} : Finset ℕ)))) := by
  have h6 : GoodA A ((T ++ [a] ++ U ++ [b]) ++ suf) := by simpa [_L0] using h
  have hcp := _d202 (A := A) (pre := T ++ [a] ++ U) (mid := [b] ++ suf) (p := [a, b])
   (by simpa [_L0] using h)
   (by simp [h21]) (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> assumption)
   h15
  have h39 : ([b] ++ suf).filter (fun z => decide (z ∉ ({a, b} : Finset ℕ))) =
   suf.filter (fun z => decide (z ∉ ({a, b} : Finset ℕ))) := by
   simp
  have h23 : ([a, b] : List ℕ).toFinset = {a, b} := by ext z; simp
  rw [h23, h39] at hcp
  exact hcp
 have h16 : (A \ {a, b}).card = 3 := by
  have h42 : {a, b} ⊆ A := by intro z hz; simp only [_L26, _L17] at hz; rcases hz with rfl | rfl <;> assumption
  rw [_L33 h42, _L30 h21, hc]
 have h36 : 7 ≤ (suf.filter (fun z => decide (z ∉ ({a, b} : Finset ℕ)))).length :=
  m3_lb h22 h16
 have h8 := _d18 suf {a, b}
 have h10 : suf.length =
  (suf.filter (fun z => decide (z ∉ ({a, b} : Finset ℕ)))).length + suf.count a + suf.count b := by
  rw [h8, _L55 h21]
  omega
 have h11 : 1 ≤ suf.count a := by
  by_contra! hca0
  have ha0 : suf.count a = 0 := by omega
  have h27 : a ∉ suf := _L9.mp ha0
  have h40 : GoodA (A \ {a}) ((T ++ [a] ++ U ++ [b]).filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) :=
   _d203 (A := A) (mid := T ++ [a] ++ U ++ [b]) (suf := suf) (q := [a]) h
    (_L22 a) (by simp [haA]) (by simpa [_L6] using h27)
  have h17 : (A \ {a}).card = 4 := by rw [_L60, _L10 haA, hc]
  have hm4 := m4_lb h40 h17; have h20 := _d210 (T ++ [a] ++ U ++ [b]) a
  have h12 : 1 ≤ (T ++ [a] ++ U ++ [b]).count a := by
   simp [_L2]
   omega
  have h9 : 7 ≤ suf.length := by omega
  have h4 : (T ++ [a] ++ U ++ [b]).length = T.length + 1 + U.length + 1 := by simp only [_L5, _L15]
  rw [h4] at h20
  simp only [_L5, _L15] at hlt
  omega
 have h13 : 1 ≤ suf.count b := by
  by_contra! hcb0
  have hb0 : suf.count b = 0 := by omega
  have h28 : b ∉ suf := _L9.mp hb0
  have h40 : GoodA (A \ {b}) ((T ++ [a] ++ U ++ [b]).filter (fun z => decide (z ∉ ({b} : Finset ℕ)))) :=
   _d203 (A := A) (mid := T ++ [a] ++ U ++ [b]) (suf := suf) (q := [b]) h
    (_L22 b) (by simp [hbA]) (by simpa [_L6] using h28)
  have h17 : (A \ {b}).card = 4 := by rw [_L60, _L10 hbA, hc]
  have hm4 := m4_lb h40 h17; have h20 := _d210 (T ++ [a] ++ U ++ [b]) b; have hbT : b ∈ T := h26 b hbA h21.symm
  have h14 : 2 ≤ (T ++ [a] ++ U ++ [b]).count b := by
   have h1 := _L13.mpr hbT
   have hcb1' : ([b] : List ℕ).count b = 1 := by simp
   rw [_L2, _L2, _L2, hcb1']
   omega
  have h9 : 7 ≤ suf.length := by omega
  have h4 : (T ++ [a] ++ U ++ [b]).length = T.length + 1 + U.length + 1 := by simp only [_L5, _L15]
  rw [h4] at h20
  simp only [_L5, _L15] at hlt
  omega
 simp only [_L5, _L15] at hlt
 have h37 : suf.count a = 1 := by omega
 have h38 : suf.count b = 1 := by omega
 have h31 : (T ++ [a] ++ U ++ [b]).length = 9 := by
  simp only [_L5, _L15]
  omega
 have h0 : ¬ ([a, b].Sublist suf ∧ [b, a].Sublist suf) := by
  rintro ⟨h1, h2⟩
  let f := suf.filter (fun z => decide (z ∈ ({a, b} : Finset ℕ)))
  have h29 : f.length = 2 := by
   dsimp [f]; rw [_d201 suf {a, b}, _L55 h21, h37, h38]
  have hf1 : [a, b].Sublist f :=
   _d12 h1 (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> simp)
  have hf2 : [b, a].Sublist f :=
   _d12 h2 (fun z hz => by
    rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> simp)
  have he1 := List.Sublist.eq_of_length hf1 (by simpa using h29.symm)
  have he2 := List.Sublist.eq_of_length hf2 (by simpa using h29.symm)
  have := he1.trans he2.symm
  injection this with heq
  exact h21 heq
 have h5 : ∃ q : List ℕ, q.Nodup ∧ (∀ z ∈ q, z ∈ ({a, b} : Finset ℕ)) ∧
  q.toFinset = {a, b} ∧ ¬ q.Sublist suf := by
  by_cases h1 : [a, b].Sublist suf
  · refine ⟨[b, a], by simp [h21.symm], fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp,
     by ext z; simp [or_comm], fun h2 => h0 ⟨h1, h2⟩⟩
  · refine ⟨[a, b], by simp [h21], fun z hz => by simp at hz; rcases hz with rfl | rfl <;> simp,
     by ext z; simp, h1⟩
 rcases h5 with ⟨q, h41, h33, h32, h34⟩
 have h30 := _d203 (A := A) (mid := T ++ [a] ++ U ++ [b]) (suf := suf) (q := q) h
  h41 (fun z hz => by
   have := h33 z hz; simp only [_L26, _L17] at this
   rcases this with rfl | rfl <;> assumption) h34
 rw [h32] at h30
 have h7 := m3_lb h30 h16; have h3 := _d18 (T ++ [a] ++ U ++ [b]) {a, b}; have hbT : b ∈ T := h26 b hbA h21.symm
 have h19 : 2 ≤ (T ++ [a] ++ U ++ [b]).count b := by
  have h1 := _L13.mpr hbT
  have hcb1' : ([b] : List ℕ).count b = 1 := by simp
  rw [_L2, _L2, _L2, hcb1']
  omega
 have h18 : 1 ≤ (T ++ [a] ++ U ++ [b]).count a := by
  have hca1' : ([a] : List ℕ).count a = 1 := by simp
  rw [_L2, _L2, _L2, hca1']
  omega
 rw [h31, _L55 h21] at h3
 omega
theorem _d217 {B : Finset ℕ} {T U : List ℕ} {c : ℕ}
 (h9 : B.card = 4) (h12 : GoodA B (T ++ [c] ++ U ++ [c]))
 (hcT : c ∉ T) (hcU : c ∉ U) (h16 : (T ++ [c] ++ U ++ [c]).length = 12) :
 False := by
 have hcB : c ∈ B := h12.1 c (by simp)
 have h7 : GoodA (B \ {c}) ((U ++ [c]).filter (fun z => decide (z ∉ ({c} : Finset ℕ)))) := by
  simpa [_L0] using
   (_d202 (A := B) (pre := T) (mid := [c] ++ (U ++ [c])) (p := [c])
    (by simpa [_L0] using h12)
    (_L22 c) (by simp [hcB])
    (by simpa [_L6] using hcT))
 have h10 : (U ++ [c]).filter (fun z => decide (z ∉ ({c} : Finset ℕ))) = U :=
  _d212 hcU
 rw [h10] at h7
 have h6 : (B \ {c}).card = 3 := by rw [_L60, _L10 hcB, h9]
 have hU7 : 7 ≤ U.length := m3_lb h7 h6
 have hT3 : T.length ≤ 3 := by
  simp only [_L5, _L15] at h16
  omega
 have h14 : ¬ KComplete (B \ {c}) 2 T := by
  intro hk
  have h2 := _d204 (by omega) hk
  omega
 simp only [KComplete, Classical.not_forall] at h14
 rcases h14 with ⟨σ, hnd, h13, h17, h15⟩
 obtain ⟨y, w, rfl⟩ := _L127.mp h13; have hyB : y ∈ B \ {c} := h17 y _L12; have hwB : w ∈ B \ {c} := h17 w (_L67 y _L12)
 have hyw : y ≠ w := fun he => (_L16.mp hnd).1 (by simp [he])
 have hyc : y ≠ c := fun he => (_L1.mp hyB).2 (by simp [he])
 have hwc : w ≠ c := fun he => (_L1.mp hwB).2 (by simp [he])
 have h0 : ((B \ {c}) \ {y, w}).Nonempty := by
  rw [← _L56]
  have h18 : {y, w} ⊆ B \ {c} := by intro z hz; simp only [_L26, _L17] at hz; rcases hz with rfl | rfl <;> assumption
  rw [_L33 h18, _L30 hyw, h6]
  omega
 obtain ⟨x, hxR⟩ := h0
 rcases _L1.mp hxR with ⟨h19, h8⟩
 have hxc : x ≠ c := fun he => (_L1.mp h19).2 (by simp [he])
 have hxy : x ≠ y := fun hc => h8 (by simp [hc])
 have hxw : x ≠ w := fun hc => h8 (by simp [hc])
 have h3 : ([y, w, c, x] : List ℕ).Nodup := by simp [hyw, hyc, hxy.symm, hwc, hxw.symm, hxc.symm]
 have h1 : ∀ z, z ∈ ([y, w, c, x] : List ℕ) ↔ z ∈ B := by
  intro z
  constructor
  · intro hz
    rw [_L3, _L3, _L3, _L11] at hz
    rcases hz with rfl | rfl | rfl | rfl
    · exact (_L1.mp hyB).1
    · exact (_L1.mp hwB).1
    · exact hcB
    · exact (_L1.mp h19).1
  · intro hzB
    by_cases hzc : z = c
    · subst hzc; simp
    · have h20 : z ∈ B \ {c} := _L1.mpr ⟨hzB, by simp [hzc]⟩
      by_cases hzy : z = y
      · subst hzy; simp
      · by_cases hzw : z = w
        · subst hzw; simp
        · have h5 : ({y, w, x} : Finset ℕ) = B \ {c} := by
           apply _L87
           · intro u hu
             simp only [_L26, _L17] at hu
             rcases hu with rfl | rfl | rfl <;> assumption
           · rw [_L72 (by simp [hyw, hxy.symm]),
              _L72 (by simp [hxw.symm]), Finset.card_singleton]
             omega
          have hz3 : z ∈ ({y, w, x} : Finset ℕ) := h5 ▸ h20; simp only [_L26, _L17] at hz3
          rcases hz3 with rfl | rfl | rfl <;> simp
 have h11 := h12.2 [y, w, c, x] h3 h1
 have hfull' : ([y, w] ++ [c, x]).Sublist ((T ++ [c]) ++ (U ++ [c])) := by simpa [_L0] using h11
 have h4 : ¬ [y, w].Sublist (T ++ [c]) :=
  fun h18 => h15 (_d211 h18 hwc)
 have hcx : [c, x].Sublist (U ++ [c]) :=
  _d15 hfull' h4
 rw [_L40] at hcx
 rcases hcx with ⟨u, v, huv, huU, hv⟩
 have hcu : c ∉ u := fun hc => hcU (huU.mem hc)
 have hcv : c ∈ v := by
  have : c ∈ u ++ v := huv ▸ _L12; exact (_L8.mp this).resolve_left hcu
 rw [_L142] at hv
 rcases hv with rfl | rfl
 · simp at hcv
 · have : u.length + 1 = 2 := by
    have := congrArg List.length huv; simpa using this
   have hu1 : u.length = 1 := by omega
   obtain ⟨u0, rfl⟩ := _L145.mp hu1; simp only [_L31, _L23, List.cons.injEq] at huv; exact hcu (huv.1 ▸ _L12)
theorem _d218 {l : List ℕ} {x y : ℕ}
 (hne : x ≠ y) (hx : l.count x ≤ 1) (hy : l.count y ≤ 1) :
 ¬ ([x, y].Sublist l ∧ [y, x].Sublist l) := by
 rintro ⟨h1, h2⟩
 have hx1 : l.count x = 1 :=
  _L39 hx (_L13.mpr (h1.mem _L12))
 have hy1 : l.count y = 1 :=
  _L39 hy (_L13.mpr (h2.mem _L12))
 let f := l.filter (fun z => decide (z ∈ ({x, y} : Finset ℕ)))
 have h0 : f.length = 2 := by
  dsimp [f]; rw [_d201 l {x, y}, _L55 hne, hx1, hy1]
 have hf1 : [x, y].Sublist f :=
  _d12 h1 (fun z hz => by
   rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> simp)
 have hf2 : [y, x].Sublist f :=
  _d12 h2 (fun z hz => by
   rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> simp)
 have he1 := List.Sublist.eq_of_length hf1 (by dsimp [f]; rw [h0])
 have he2 := List.Sublist.eq_of_length hf2 (by dsimp [f]; rw [h0])
 have := he1.trans he2.symm
 injection this with heq
 exact hne heq
theorem _d219 {A : Finset ℕ} {s : List ℕ}
 (hs : KComplete A 2 s) :
 (A.filter (fun x => s.count x ≤ 1)).card ≤ 1 := by
 by_contra! hgt
 obtain ⟨x, hx, y, hy, hne⟩ := _L108.mp hgt; have hx' := _L20.mp hx; have hy' := _L20.mp hy
 have h1 : [x, y].Sublist s :=
  hs [x, y] (by simp [hne]) rfl (fun z hz => by
   rw [_L3, _L11] at hz; rcases hz with rfl | rfl; exact hx'.1; exact hy'.1)
 have h2 : [y, x].Sublist s :=
  hs [y, x] (by simp [hne.symm]) rfl (fun z hz => by
   rw [_L3, _L11] at hz; rcases hz with rfl | rfl; exact hy'.1; exact hx'.1)
 exact _d218 hne hx'.2 hy'.2 ⟨h1, h2⟩
theorem _d220 {A : Finset ℕ} {s : List ℕ}
 (hs : KComplete A 2 s) {B : Finset ℕ} (hBA : B ⊆ A) (h0 : 2 ≤ B.card) :
 ∃ x ∈ B, 2 ≤ s.count x := by
 by_contra! h1
 have h2 : B ⊆ A.filter (fun x => s.count x ≤ 1) := fun x hx =>
  _L20.mpr ⟨hBA hx, by have := h1 x hx; omega⟩
 have := (_L36 h2).trans (_d219 hs); omega
theorem _d221 {l : List ℕ} {B : Finset ℕ}
 (hB : 2 ≤ B.card) (hc : ∀ x ∈ B, l.count x ≤ 1) :
 ∃ p q : ℕ, p ∈ B ∧ q ∈ B ∧ p ≠ q ∧ ¬ [p, q].Sublist l := by
 obtain ⟨p, hp, q, hq, hne⟩ := _L108.mp hB
 by_cases h1 : [p, q].Sublist l
 · refine ⟨q, p, hq, hp, hne.symm, fun h2 =>
    _d218 hne (hc p hp) (hc q hq) ⟨h1, h2⟩⟩
 · exact ⟨p, q, hp, hq, hne, h1⟩
theorem _d222 {s : List ℕ} {a b : ℕ}
 (h6 : s.Nodup) (hex : ∃ z ∈ s, z ≠ a ∧ z ≠ b) :
 ∃ z : ℕ, ∃ P suf : List ℕ,
  s = P ++ [z] ++ suf ∧ z ≠ a ∧ z ≠ b ∧ (∀ u ∈ P, u = a ∨ u = b) ∧ z ∉ suf := by
 classical
 have h3 : ∃ i : ℕ, ∃ h : i < s.length, s[i] ≠ a ∧ s[i] ≠ b := by
  rcases hex with ⟨z, hz, hza, hzb⟩
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hz; exact ⟨i, hi, hza, hzb⟩
 let i := Nat.find h3; have hi : ∃ h : i < s.length, s[i] ≠ a ∧ s[i] ≠ b := Nat.find_spec h3
 rcases hi with ⟨h4, hia, hib⟩
 let z := s[i]; let P := s.take i; let suf := s.drop (i + 1)
 have h2 : s = P ++ [z] ++ suf := by
  have h1 : s.take (i + 1) = P ++ [z] := _L123 h4; rw [← h1]; exact (_L99 (i + 1) s).symm
 have hP : ∀ u ∈ P, u = a ∨ u = b := by
  intro u hu; obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hu
  have h0 : j < min i s.length := by simpa [P, _L98] using hj
  have hji : j < i := (lt_min_iff.mp h0).1; have h5 : j < s.length := (lt_min_iff.mp h0).2; have h9 := Nat.find_min h3 hji
  push Not at h9
  have h8 : P[j]'hj = s[j]'h5 := List.getElem_take; rw [h8]
  by_cases hja : s[j]'h5 = a
  · exact Or.inl hja
  · exact Or.inr (h9 h5 hja)
 have h7 : z ∉ suf := by
  have h10 := h6; rw [h2, _L0] at h10; have h1 := (_L29.mp h10).2.1; exact (_L16.mp h1).1
 exact ⟨z, P, suf, h2, hia, hib, hP, h7⟩
theorem _d223 {suf p : List ℕ} {P : List ℕ} {a b : ℕ}
 (hp : p.Sublist (P ++ suf)) (hP : ∀ u ∈ P, u = a ∨ u = b)
 (h1 : ∀ u ∈ p, u ≠ a ∧ u ≠ b) :
 p.Sublist suf := by
 rw [_L40] at hp
 rcases hp with ⟨u, v, huv, huP, hvs⟩
 have h0 : u = [] := by
  cases u with
  | nil => rfl
  | cons x _ =>
   have hxP := hP x (huP.mem _L12); have hxp := h1 x (huv ▸ _L12)
   rcases hxP with rfl | rfl <;> omega
 subst h0; simp only [_L23] at huv
 rwa [huv]
theorem _d224 {A : Finset ℕ} {T suf : List ℕ} {x : ℕ}
 (hA : 3 ≤ A.card) (hs : GoodA A (T ++ [x] ++ suf))
 (hk : KComplete A 2 (T ++ [x])) (h7 : ¬ KComplete A 2 T) :
 x ∈ A ∧ (∃ w ∈ A, w ≠ x ∧ ¬ [w, x].Sublist T) ∧
 (∀ u ∈ A, u ∈ T) ∧ 2 * A.card - 2 ≤ T.length := by
 have hxA : x ∈ A := hs.1 x (by simp)
 have h1 : ∃ w ∈ A, w ≠ x ∧ ¬ [w, x].Sublist T := by
  simp only [KComplete, Classical.not_forall] at h7
  rcases h7 with ⟨σ, hnd, h5, h6, h3⟩
  obtain ⟨w, z, rfl⟩ := _L127.mp h5; have h8 := hk [w, z] hnd rfl h6
  have hzx : z = x := by
   by_contra hzx
   exact h3 (_d211 h8 hzx)
  subst hzx
  have hwx : w ≠ z := fun h => (_L16.mp hnd).1 (by simp [h])
  exact ⟨w, h6 w _L12, hwx, h3⟩
 have h0 : ∀ u ∈ A, u ∈ T := by
  intro u huA
  by_cases hux : u = x
  · subst hux
    obtain ⟨z, hzE⟩ := _L56.mp (by rw [_L10 huA]; omega : 0 < (A.erase u).card)
    rcases _L4.mp hzE with ⟨hzu, hzA⟩
    have h8 := hk [u, z] (by simp [hzu.symm]) rfl
     (fun y hy => by rw [_L3, _L11] at hy; rcases hy with rfl | rfl <;> assumption)
    have h4 := _d211 h8 hzu; exact h4.mem _L12
  · obtain ⟨z, hzE⟩ := _L56.mp (by
     have h8 : {u, x} ⊆ A := by intro y hy; simp at hy; rcases hy with rfl | rfl <;> assumption
     rw [_L33 h8, _L30 hux]; omega : 0 < (A \ {u, x}).card)
    rcases _L1.mp hzE with ⟨hzA, hzn⟩
    have hzu : z ≠ u := fun h => hzn (by simp [h])
    have hzx : z ≠ x := fun h => hzn (by simp [h])
    have h8 := hk [u, z] (by simp [hzu.symm]) rfl
     (fun y hy => by rw [_L3, _L11] at hy; rcases hy with rfl | rfl <;> assumption)
    have h4 := _d211 h8 hzx; exact h4.mem _L12
 have h2 := _d204 (by omega) hk
 simp only [_L5, _L15] at h2
 exact ⟨hxA, h1, h0, by omega⟩
theorem _d225 {A : Finset ℕ} {pre V : List ℕ} {y : ℕ}
 (hs : ∀ z ∈ pre ++ [y] ++ V, z ∈ A)
 (hk : KComplete A 1 ([y] ++ V)) (h7 : ¬ KComplete A 1 V) :
 y ∈ A ∧ y ∉ V ∧ (∀ z ∈ A, z ≠ y → z ∈ V) ∧ A.card - 1 ≤ V.length := by
 have hyA : y ∈ A := hs y (by simp)
 have h0 : ¬ [y].Sublist V := by
  simp only [KComplete, Classical.not_forall] at h7
  rcases h7 with ⟨σ, hnd, h5, h6, h8⟩
  obtain ⟨z, rfl⟩ := _L145.mp h5; have h2 := _L6.mp (hk [z] hnd rfl h6); rw [_L8, _L11] at h2; rw [_L6] at h8
  rcases h2 with rfl | hzV
  · simpa [_L6] using h8
  · exact absurd hzV h8
 have hyV : y ∉ V := by simpa [_L6] using h0
 have h4 : ∀ z ∈ A, z ≠ y → z ∈ V := by
  intro z hzA hne
  have h8 := _L6.mp (hk [z] (_L22 z) rfl (by simp [hzA]))
  rw [_L8, _L11] at h8
  exact h8.resolve_left hne
 have h1 : A.erase y ⊆ V.toFinset := by
  intro z hz
  rcases _L4.mp hz with ⟨hne, hzA⟩
  exact _L24.mpr (h4 z hzA hne)
 have h3 : A.card - 1 ≤ V.length := by
  have := (_L36 h1).trans (_L144 V)
  rwa [_L10 hyA] at this
 exact ⟨hyA, hyV, h4, h3⟩
theorem _d226 {s A₁ B₁ A₂ B₂ : List ℕ}
 (h1 : s = A₁ ++ B₁) (h2 : s = A₂ ++ B₂) (h3 : B₂.length ≤ B₁.length) :
 ∃ M : List ℕ, A₂ = A₁ ++ M ∧ B₁ = M ++ B₂ ∧ s = A₁ ++ M ++ B₂ := by
 have h0 : A₁.length ≤ A₂.length := by
  have := congrArg List.length (h1.symm.trans h2); simp only [_L5] at this; omega
 let M := B₁.take (A₂.length - A₁.length)
 have hA2 : A₂ = A₁ ++ M := by
  have ht := congrArg (List.take A₂.length) (h2.symm.trans h1); rw [List.take_left, List.take_append, List.take_of_length_le h0] at ht; exact ht
 have hB2 : B₂ = B₁.drop (A₂.length - A₁.length) := by
  have hd := congrArg (List.drop A₂.length) (h2.symm.trans h1); rw [List.drop_left, List.drop_append, _L154 h0, _L23] at hd; exact hd
 have hB1 : B₁ = M ++ B₂ := by
  rw [hB2]
  exact (_L99 (A₂.length - A₁.length) B₁).symm
 refine ⟨M, hA2, hB1, ?_⟩
 rw [h1, hB1, _L0]
theorem _d227 {B : Finset ℕ} {l : List ℕ}
 (h3 : ∀ x ∈ B, 1 ≤ l.count x) (h1 : l.length ≤ B.card + 1) :
 (B.filter (fun x => 2 ≤ l.count x)).card ≤ 1 := by
 by_contra! hgt
 obtain ⟨x, hx, y, hy, hxy⟩ := _L108.mp hgt; have hx' := _L20.mp hx; have hy' := _L20.mp hy
 have h0 : ∑ z ∈ B, l.count z ≤ l.length := by
  have := _d18 l B; omega
 have h2 : B.card + 2 ≤ ∑ z ∈ B, l.count z := by
  have h4 : {x, y} ⊆ B := by
   intro z hz; simp only [_L26, _L17] at hz
   rcases hz with rfl | rfl <;> [exact hx'.1; exact hy'.1]
  rw [← Finset.sum_sdiff h4]
  have hs1 : (B \ {x, y}).card ≤ ∑ z ∈ B \ {x, y}, l.count z := by
   calc (B \ {x, y}).card = ∑ _z ∈ B \ {x, y}, 1 := by simp
     _ ≤ ∑ z ∈ B \ {x, y}, l.count z := _L35 fun z hz => h3 z (_L1.mp hz).1
  have hs2 : 4 ≤ ∑ z ∈ ({x, y} : Finset ℕ), l.count z := by
   rw [_L55 hxy]
   omega
  have hc : (B \ {x, y}).card + 2 = B.card := by
   rw [_L33 h4, _L30 hxy]
   have := _L36 h4; rw [_L30 hxy] at this; omega
  omega
 omega
theorem m6_lb {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 6) : 28 ≤ s.length := by
 by_contra! hlt
 have h96 : KComplete A 6 s := hc ▸ _d3.mp h.2
 have hk2 : KComplete A 2 s := _d4 (by omega) (by omega) h96
 have hk1 : KComplete A 1 s := _d4 (by omega) (by omega) h96
 obtain ⟨T, rest1, x, hs1, _, h127, h101⟩ :=
  _d205 hk2 (_d207 (by omega) (by omega))
 obtain ⟨hxA, ⟨w, hwA, hwx, h53⟩, hallT, hT10⟩ :=
  _d224 (by omega) (hs1 ▸ h) h127 h101
 obtain ⟨pre2, V, y, hs2, _, h128, h102⟩ :=
  _d206 hk1 (_d207 (by omega) (by omega))
 obtain ⟨hyA, hyV, h95, hV5⟩ := _d225 (hs2 ▸ h.1) h128 h102
 have h49 : GoodA (A \ {w, x}) (rest1.filter (fun z => decide (z ∉ ({w, x} : Finset ℕ)))) := by
  have hs' : GoodA A (T ++ ([x] ++ rest1)) := by rwa [← _L0, ← hs1]
  have hcp := _d202 (A := A) (pre := T) (mid := [x] ++ rest1) (p := [w, x]) hs'
   (by simp [hwx]) (fun z hz => by rw [_L3, _L11] at hz; rcases hz with rfl | rfl <;> assumption)
   h53
  have h87 : ([w, x] : List ℕ).toFinset = {w, x} := by ext z; simp
  have h126 : ([x] ++ rest1).filter (fun z => decide (z ∉ ({w, x} : Finset ℕ))) =
   rest1.filter (fun z => decide (z ∉ ({w, x} : Finset ℕ))) := by simp
  rwa [h87, h126] at hcp
 have h11 : (A \ {w, x}).card = 4 := by
  have h144 : {w, x} ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  rw [_L33 h144, _L30 hwx, hc]
 have h19 : 12 ≤ (rest1.filter (fun z => decide (z ∉ ({w, x} : Finset ℕ)))).length :=
  m4_lb h49 h11
 have h7 := _d18 rest1 {w, x}; rw [_L55 hwx] at h7
 have h4 : 12 ≤ rest1.length := by omega
 have h79 : GoodA (A \ {y}) (pre2.filter (fun z => decide (z ∉ ({y} : Finset ℕ)))) := by
  have hs' : GoodA A ((pre2 ++ [y]) ++ V) := hs2 ▸ h
  have h1 := _d203 (A := A) (mid := pre2 ++ [y]) (suf := V) (q := [y]) hs'
   (_L22 y) (by simp [hyA]) (by simpa [_L6] using hyV)
  have h126 : (pre2 ++ [y]).filter (fun z => decide (z ∉ ({y} : Finset ℕ))) =
   pre2.filter (fun z => decide (z ∉ ({y} : Finset ℕ))) := by simp [_L18]
  simpa [h126] using h1
 have h24 : (A \ {y}).card = 5 := by rw [_L60, _L10 hyA, hc]
 have h30 : 19 ≤ (pre2.filter (fun z => decide (z ∉ ({y} : Finset ℕ)))).length :=
  m5_lb h79 h24
 have h18 := _d210 pre2 y
 have h56 : s.length = T.length + 1 + rest1.length := by
  have := congrArg List.length hs1; simp only [_L5, _L15] at this; omega
 have h57 : s.length = pre2.length + 1 + V.length := by
  have := congrArg List.length hs2; simp only [_L5, _L15] at this; omega
 have h71 : V.length ≤ 7 := by omega
 have h41 : T.length ≤ 14 := by omega
 have hs1' : s = (T ++ [x]) ++ rest1 := by simpa [_L0] using hs1
 have hs2' : s = pre2 ++ ([y] ++ V) := by simpa [_L0] using hs2
 obtain ⟨U, h31, h20, h81⟩ :=
  _d226 hs1' hs2' (by simp only [_L5, _L15]; omega)
 have h60 : ∀ z ∈ A, 1 ≤ ([y] ++ V).count z := fun z hz => by
  by_cases hzy : z = y
  · subst hzy; rw [_L28, _L115]; omega
  · have := _L13.mpr (h95 z hz hzy)
    simp only [_L2, _L51]
    omega
 have h110 : 1 ≤ ([y] ++ V).count x := h60 x hxA; have h109 : 1 ≤ ([y] ++ V).count w := h60 w hwA
 have h21 : 12 + U.count w + ([y] ++ V).count w + U.count x + ([y] ++ V).count x ≤ rest1.length := by
  have hcw : rest1.count w = U.count w + ([y] ++ V).count w := by rw [h20, _L2]
  have hcx : rest1.count x = U.count x + ([y] ++ V).count x := by rw [h20, _L2]
  omega
 have h40 : T.length ≤ 12 := by omega
 have h59 : 1 ≤ (T ++ [x]).count y := by
  have h1 := _L13.mpr (hallT y hyA); rw [_L2]; omega
 have h5 : 20 + U.count y ≤ pre2.length := by
  have h55 : pre2.count y = (T ++ [x]).count y + U.count y := by rw [h31, _L2]
  omega
 have h70 : V.length ≤ 6 := by omega
 have h10 : 1 ≤ U.count w := by
  by_contra! hwU0
  have hwU : w ∉ U := _L9.mp (by omega)
  have h46 : (A.filter (fun z => (T ++ [x]).count z ≤ 1)).card ≤ 1 :=
   _d219 h127
  let G_Tx := (A \ {w, x}).filter (fun z => 2 ≤ (T ++ [x]).count z)
  have h9 : 3 ≤ G_Tx.card := by
   have h106 : (A \ {w, x}) \ G_Tx ⊆ A.filter (fun z => (T ++ [x]).count z ≤ 1) := by
    intro z hz
    rcases _L1.mp hz with ⟨hzA, hzn⟩
    refine _L20.mpr ⟨(_L1.mp hzA).1, ?_⟩
    by_contra! hge
    exact hzn (_L20.mpr ⟨hzA, hge⟩)
   have h3 := (_L36 h106).trans h46; have h107 : G_Tx ⊆ A \ {w, x} := _L90 _ _; have hc1 := _L33 h107; have := _L36 h107; omega
  have h45 : (A.filter (fun z => 2 ≤ ([y] ++ V).count z)).card ≤ 1 := by
   apply _d227 h60
   simp only [_L5, _L15, hc]
   omega
  let Good_B := G_Tx.filter (fun z => ([y] ++ V).count z ≤ 1)
  have h0 : 2 ≤ Good_B.card := by
   have h106 : G_Tx \ Good_B ⊆ A.filter (fun z => 2 ≤ ([y] ++ V).count z) := by
    intro z hz
    rcases _L1.mp hz with ⟨hzG, hzn⟩
    refine _L20.mpr ⟨(_L1.mp (_L20.mp hzG).1).1, ?_⟩
    by_contra! hle
    exact hzn (_L20.mpr ⟨hzG, by omega⟩)
   have h25 := (_L36 h106).trans h45; have h82 : Good_B ⊆ G_Tx := _L90 _ _; have := _L33 h82; have := _L36 h82; omega
  obtain ⟨p, q, hpB, hqB, hpq, h52⟩ :=
   _d221 h0 (fun z hz => (_L20.mp hz).2)
  have h136 := _L20.mp (_L20.mp hpB).1; have h142 := _L20.mp (_L20.mp hqB).1; have hpA : p ∈ A := (_L1.mp h136.1).1; have hqA : q ∈ A := (_L1.mp h142.1).1
  have hpw : p ≠ w := fun he => (_L1.mp h136.1).2 (by simp [he])
  have hpx : p ≠ x := fun he => (_L1.mp h136.1).2 (by simp [he])
  have hqw : q ≠ w := fun he => (_L1.mp h142.1).2 (by simp [he])
  have hqx : q ≠ x := fun he => (_L1.mp h142.1).2 (by simp [he])
  have hpT : 2 ≤ T.count p := by
   have h123 : ([x] : List ℕ).count p = 0 := _L9.mpr (by simp [hpx])
   have := h136.2; rw [_L2, h123] at this; omega
  have hqT : 2 ≤ T.count q := by
   have h123 : ([x] : List ℕ).count q = 0 := _L9.mpr (by simp [hqx])
   have := h142.2; rw [_L2, h123] at this; omega
  have hwT : 1 ≤ T.count w := _L13.mpr (hallT w hwA)
  have h29 : ¬ [w, p, q].Sublist ([x] ++ U ++ [y] ++ V) := by
   intro h144
   have h88 : w ∉ [x] ++ U := by simp [hwx, hwU]
   have hsub' : ([w] ++ [p, q]).Sublist (([x] ++ U) ++ ([y] ++ V)) := by simpa [_L0] using h144
   have h54 : [p, q].Sublist ([y] ++ V) :=
    _d15 hsub' (by simpa [_L6] using h88)
   exact h52 h54
  have h33 : GoodA A (T ++ ([x] ++ U ++ [y] ++ V)) := by
   have : s = T ++ ([x] ++ U ++ [y] ++ V) := by rw [h81]; simp [_L0]
   rwa [← this]
  have h100 := _d203 (A := A) (mid := T) (suf := [x] ++ U ++ [y] ++ V) (q := [w, p, q])
   h33 (by simp [hpw.symm, hqw.symm, hpq])
   (fun z hz => by rw [_L3, _L3, _L11] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
   h29
  have hto : ([w, p, q] : List ℕ).toFinset = {w, p, q} := by ext z; simp
  have h15 : (A \ ([w, p, q] : List ℕ).toFinset).card = 3 := by
   rw [hto]
   have h144 : {w, p, q} ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
   rw [_L33 h144, _L72 (by simp [hpw.symm, hqw.symm]),
    _L30 hpq, hc]
  have hT7 := m3_lb h100 h15; have h63 := _d18 T ([w, p, q] : List ℕ).toFinset; rw [hto] at h63 hT7
  have h108 : ∑ z ∈ ({w, p, q} : Finset ℕ), T.count z = T.count w + T.count p + T.count q := by
   rw [_L95 (by simp [hpw.symm, hqw.symm]), _L55 hpq]
   omega
  have h38 : T.length = 12 := by omega
  have h112 : T.count w = 1 := by omega
  have h34 : w ∈ T := _L13.mp (by omega)
  rcases _L143 h34 with ⟨L, M, h90⟩
  have hwL : w ∉ L := by
   have := h112; rw [h90, _L2, _L115] at this
   exact _L9.mp (by omega)
  have hwM : w ∉ M := by
   have := h112; rw [h90, _L2, _L115] at this
   exact _L9.mp (by omega)
  have hMx : KComplete (A.erase w) 1 (M ++ [x]) := by
   intro σ hnd h129 h130; obtain ⟨z, rfl⟩ := _L145.mp h129; have hzw : z ≠ w := (_L4.mp (h130 z _L12)).1; have hzA : z ∈ A := (_L4.mp (h130 z _L12)).2
   have h144 := h127 [w, z] (by simp [hzw.symm]) rfl
    (fun u hu => by rw [_L3, _L11] at hu; rcases hu with rfl | rfl <;> assumption)
   rw [h90] at h144
   have hsub' : ([w] ++ [z]).Sublist (L ++ ([w] ++ M ++ [x])) := by simpa [_L0] using h144
   have h89 : [z].Sublist ([w] ++ M ++ [x]) :=
    _d15 hsub' (by simpa [_L6] using hwL)
   rw [_L6, _L8, _L8, _L11, _L11] at h89
   rcases h89 with (rfl | hzM) | rfl
   · exact absurd rfl hzw
   · exact _L6.mpr (_L65 _ hzM)
   · exact _L6.mpr (_L76 _ _L12)
  have h36 : 5 ≤ (M ++ [x]).length := by
   have h1 := _d200 hMx; rw [_L10 hwA, hc] at h1; exact h1
  have h62 : L.length ≤ 7 := by
   have hTl : T.length = L.length + 1 + M.length := by rw [h90]; simp [_L5]; omega
   simp only [_L5, _L15] at h36
   omega
  have h35 : ¬ KComplete (A.erase w) 2 L := by
   intro hkL
   have h2 := _d204 (by rw [_L10 hwA, hc]; omega) hkL
   rw [_L10 hwA, hc] at h2
   omega
  simp only [KComplete, Classical.not_forall] at h35
  rcases h35 with ⟨σ', hnd', hlen', hmem', hnsub'⟩
  obtain ⟨p', q', rfl⟩ := _L127.mp hlen'; have h132 := hmem' p' _L12; have h139 := hmem' q' (_L67 p' _L12)
  have hp'q' : p' ≠ q' := fun h => (_L16.mp hnd').1 (by simp [h])
  have h135 : p' ≠ w := (_L4.mp h132).1; have h141 : q' ≠ w := (_L4.mp h139).1; have h131 : p' ∈ A := (_L4.mp h132).2; have h138 : q' ∈ A := (_L4.mp h139).2
  have h27 : ¬ [p', q', w].Sublist (L ++ [w] ++ M ++ [x] ++ U) := by
   intro h144
   have h88 : w ∉ M ++ [x] ++ U := by simp [hwM, hwx, hwU]
   have h106 : ([p', q'] ++ [w]).Sublist ((L ++ [w]) ++ (M ++ [x] ++ U)) := by simpa [_L0] using h144
   have h54 : [p', q'].Sublist (L ++ [w]) :=
    _d16 h106 (by simpa [_L6] using h88)
   exact hnsub' (_d211 h54 h141)
  have h104 : GoodA A ((L ++ [w] ++ M ++ [x] ++ U) ++ ([y] ++ V)) := by
   have : s = (L ++ [w] ++ M ++ [x] ++ U) ++ ([y] ++ V) := by rw [h81, h90]; simp [_L0]
   rwa [← this]
  have h78 := _d202 (A := A) (pre := L ++ [w] ++ M ++ [x] ++ U) (mid := [y] ++ V)
   (p := [p', q', w]) h104 (by simp [hp'q', h135, h141])
   (fun z hz => by rw [_L3, _L3, _L11] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
   h27
  have h145 : ([p', q', w] : List ℕ).toFinset = {p', q', w} := by ext z; simp
  have h13 : (A \ ([p', q', w] : List ℕ).toFinset).card = 3 := by
   rw [h145]
   have h144 : {p', q', w} ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
   rw [_L33 h144, _L72 (by simp [hp'q', h135]),
    _L30 h141, hc]
  have hV7 := m3_lb h78 h13; have h68 := _d18 ([y] ++ V) ([p', q', w] : List ℕ).toFinset
  rw [h145, _L95 (by simp [hp'q', h135]), _L55 h141] at h68
  have hc1 := h60 p' h131; have hc2 := h60 q' h138; have hc3 := h60 w hwA; rw [h145] at hV7; simp only [_L5, _L15] at h68; omega
 have h39 : T.length ≤ 11 := by omega
 have h66 : 8 ≤ U.length := by
  have hs3 : s.length = T.length + 1 + U.length + 1 + V.length := by rw [h81]; simp only [_L5, _L15]; omega
  omega
 have h64 : ∀ z ∈ A, 1 ≤ U.count z := by
  intro t htA
  by_contra! htU0
  have htU : t ∉ U := _L9.mp (by omega)
  have h22 : 2 ≤ (T ++ [x]).count t := by
   by_cases htx : t = x
   · subst htx
     by_contra! hcnt1
     have h146 : t ∉ T := by
      have : T.count t + 1 ≤ 1 := by simpa [_L2] using hcnt1
      exact _L9.mp (by omega)
     have h8 : GoodA A (T ++ ([t] ++ (U ++ [y] ++ V))) := by
      have : s = T ++ ([t] ++ (U ++ [y] ++ V)) := by rw [h81]; simp [_L0]
      rwa [← this]
     have h32 := _d202 (A := A) (pre := T) (mid := [t] ++ (U ++ [y] ++ V))
      (p := [t]) h8
      (_L22 t) (by simp [htA])
      (by simpa [_L6] using h146)
     have h126 : ([t] ++ (U ++ [y] ++ V)).filter (fun z => decide (z ∉ ({t} : Finset ℕ))) =
      (U ++ [y] ++ V).filter (fun z => decide (z ∉ ({t} : Finset ℕ))) := by simp
     have hto : ([t] : List ℕ).toFinset = {t} := by ext z; simp
     rw [hto] at h32
     have h77 : (A \ {t}).card = 5 := by rw [_L60, _L10 htA, hc]
     have hm5 := m5_lb (by rwa [h126] at h32) h77
     have h47 := _d210 (U ++ [y] ++ V) t
     have h58 : s.length = T.length + 1 + (U ++ [y] ++ V).length := by rw [h81]; simp only [_L5, _L15]; omega
     omega
   · by_contra! hcnt1
     have h111 : T.count t = 1 := by
      have h1 := _L13.mpr (hallT t htA)
      have hc0 : ([x] : List ℕ).count t = 0 := _L9.mpr (by simp [htx])
      rw [_L2, hc0] at hcnt1
      omega
     have h83 : t ∈ T := hallT t htA
     rcases _L143 h83 with ⟨L, M, h90⟩
     have htL : t ∉ L := by
      have := h111; rw [h90, _L2, _L115] at this
      exact _L9.mp (by omega)
     have htM : t ∉ M := by
      have := h111; rw [h90, _L2, _L115] at this
      exact _L9.mp (by omega)
     have hMx : KComplete (A.erase t) 1 (M ++ [x]) := by
      intro σ hnd h129 h130; obtain ⟨z, rfl⟩ := _L145.mp h129; have hzt : z ≠ t := (_L4.mp (h130 z _L12)).1; have hzA : z ∈ A := (_L4.mp (h130 z _L12)).2
      have h144 := h127 [t, z] (by simp [hzt.symm]) rfl
       (fun u hu => by rw [_L3, _L11] at hu; rcases hu with rfl | rfl <;> assumption)
      rw [h90] at h144
      have hsub' : ([t] ++ [z]).Sublist (L ++ ([t] ++ M ++ [x])) := by simpa [_L0] using h144
      have h89 : [z].Sublist ([t] ++ M ++ [x]) :=
       _d15 hsub' (by simpa [_L6] using htL)
      rw [_L6, _L8, _L8, _L11, _L11] at h89
      rcases h89 with (rfl | hzM) | rfl
      · exact absurd rfl hzt
      · exact _L6.mpr (_L65 _ hzM)
      · exact _L6.mpr (_L76 _ _L12)
     have h36 : 5 ≤ (M ++ [x]).length := by
      have h1 := _d200 hMx; rw [_L10 htA, hc] at h1; exact h1
     have h61 : L.length ≤ 6 := by
      have hTl : T.length = L.length + 1 + M.length := by rw [h90]; simp [_L5]; omega
      simp only [_L5, _L15] at h36
      omega
     have h35 : ¬ KComplete (A.erase t) 2 L := by
      intro hkL
      have h2 := _d204 (by rw [_L10 htA, hc]; omega) hkL
      rw [_L10 htA, hc] at h2
      omega
     simp only [KComplete, Classical.not_forall] at h35
     rcases h35 with ⟨σ', hnd', hlen', hmem', hnsub'⟩
     obtain ⟨p', q', rfl⟩ := _L127.mp hlen'; have h132 := hmem' p' _L12; have h139 := hmem' q' (_L67 p' _L12)
     have hp'q' : p' ≠ q' := fun h => (_L16.mp hnd').1 (by simp [h])
     have h134 : p' ≠ t := (_L4.mp h132).1; have h140 : q' ≠ t := (_L4.mp h139).1; have h131 : p' ∈ A := (_L4.mp h132).2; have h138 : q' ∈ A := (_L4.mp h139).2
     have h26 : ¬ [p', q', t].Sublist (L ++ [t] ++ M ++ [x] ++ U) := by
      intro h144
      have h84 : t ∉ M ++ [x] ++ U := by simp [htM, htx, htU]
      have h106 : ([p', q'] ++ [t]).Sublist ((L ++ [t]) ++ (M ++ [x] ++ U)) := by simpa [_L0] using h144
      have h54 : [p', q'].Sublist (L ++ [t]) :=
       _d16 h106 (by simpa [_L6] using h84)
      exact hnsub' (_d211 h54 h140)
     have h104 : GoodA A ((L ++ [t] ++ M ++ [x] ++ U) ++ ([y] ++ V)) := by
      have : s = (L ++ [t] ++ M ++ [x] ++ U) ++ ([y] ++ V) := by rw [h81, h90]; simp [_L0]
      rwa [← this]
     have h78 := _d202 (A := A) (pre := L ++ [t] ++ M ++ [x] ++ U) (mid := [y] ++ V)
      (p := [p', q', t]) h104 (by simp [hp'q', h134, h140])
      (fun z hz => by rw [_L3, _L3, _L11] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
      h26
     have h145 : ([p', q', t] : List ℕ).toFinset = {p', q', t} := by ext z; simp
     have h12 : (A \ ([p', q', t] : List ℕ).toFinset).card = 3 := by
      rw [h145]
      have h144 : {p', q', t} ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
      rw [_L33 h144, _L72 (by simp [hp'q', h134]),
       _L30 h140, hc]
     have hV7 := m3_lb h78 h12; have h68 := _d18 ([y] ++ V) ([p', q', t] : List ℕ).toFinset
     rw [h145, _L95 (by simp [hp'q', h134]), _L55 h140] at h68
     have hc1 := h60 p' h131; have hc2 := h60 q' h138; have hc3 := h60 t htA; rw [h145] at hV7; simp only [_L5, _L15] at h68; omega
  have h46 := _d219 h127
  let G_Tx := (A.erase t).filter (fun z => 2 ≤ (T ++ [x]).count z)
  have h9 : 4 ≤ G_Tx.card := by
   have h106 : (A.erase t) \ G_Tx ⊆ A.filter (fun z => (T ++ [x]).count z ≤ 1) := by
    intro z hz
    rcases _L1.mp hz with ⟨hzE, hzn⟩
    refine _L20.mpr ⟨(_L4.mp hzE).2, ?_⟩
    by_contra! hge
    exact hzn (_L20.mpr ⟨hzE, hge⟩)
   have h25 := (_L36 h106).trans h46; have h107 : G_Tx ⊆ A.erase t := _L90 _ _; have := _L33 h107; have := _L36 h107
   have hec : (A.erase t).card = 5 := by rw [_L10 htA, hc]
   omega
  have h45 : (A.filter (fun z => 2 ≤ ([y] ++ V).count z)).card ≤ 1 := by
   apply _d227 h60
   simp only [_L5, _L15, hc]
   omega
  let Good_B := G_Tx.filter (fun z => ([y] ++ V).count z ≤ 1)
  have h0 : 3 ≤ Good_B.card := by
   have h106 : G_Tx \ Good_B ⊆ A.filter (fun z => 2 ≤ ([y] ++ V).count z) := by
    intro z hz
    rcases _L1.mp hz with ⟨hzG, hzn⟩
    refine _L20.mpr ⟨(_L4.mp (_L20.mp hzG).1).2, ?_⟩
    by_contra! hle
    exact hzn (_L20.mpr ⟨hzG, by omega⟩)
   have h25 := (_L36 h106).trans h45; have h82 : Good_B ⊆ G_Tx := _L90 _ _; have := _L33 h82; have := _L36 h82; omega
  obtain ⟨p, q, hpB, hqB, hpq, h52⟩ :=
   _d221 (B := Good_B) (by omega) (fun z hz => (_L20.mp hz).2)
  have h136 := _L20.mp (_L20.mp hpB).1; have h142 := _L20.mp (_L20.mp hqB).1; have hpt : p ≠ t := (_L4.mp h136.1).1; have hqt : q ≠ t := (_L4.mp h142.1).1; have hpA : p ∈ A := (_L4.mp h136.1).2; have hqA : q ∈ A := (_L4.mp h142.1).2
  have h28 : ¬ [t, p, q].Sublist (U ++ [y] ++ V) := by
   intro h144
   have hsub' : ([t] ++ [p, q]).Sublist (U ++ ([y] ++ V)) := by simpa [_L0] using h144
   exact h52 (_d15 hsub' (by simpa [_L6] using htU))
  have h105 : s = (T ++ [x]) ++ (U ++ [y] ++ V) := by rw [h81]; simp [_L0]
  have h48 := _d203 (A := A) (mid := T ++ [x]) (suf := U ++ [y] ++ V) (q := [t, p, q])
   (h105 ▸ h) (by simp [hpt.symm, hqt.symm, hpq])
   (fun z hz => by rw [_L3, _L3, _L11] at hz; rcases hz with rfl | rfl | rfl <;> assumption)
   h28
  have hto : ([t, p, q] : List ℕ).toFinset = {t, p, q} := by ext z; simp
  have h14 : (A \ ([t, p, q] : List ℕ).toFinset).card = 3 := by
   rw [hto]
   have h144 : {t, p, q} ⊆ A := by intro z hz; simp at hz; rcases hz with rfl | rfl | rfl <;> assumption
   rw [_L33 h144, _L72 (by simp [hpt.symm, hqt.symm]),
    _L30 hpq, hc]
  have h114 := m3_lb h48 h14; have h42 := _d18 (T ++ [x]) ([t, p, q] : List ℕ).toFinset
  rw [hto, _L95 (by simp [hpt.symm, hqt.symm]), _L55 hpq] at h42
  rw [hto] at h114
  have hct : 1 ≤ (T ++ [x]).count t := by
   have h1 := _L13.mpr (hallT t htA); rw [_L2]; omega
  have hcp : 2 ≤ (T ++ [x]).count p := h136.2; have hcq : 2 ≤ (T ++ [x]).count q := h142.2; simp only [_L5, _L15] at h42; omega
 have hxU : 1 ≤ U.count x := h64 x hxA; have hyU : 1 ≤ U.count y := h64 y hyA
 have h37 : T.length = 10 := by omega
 have h69 : V.length = 5 := by omega
 have h43 : U.length = 10 := by
  have hs3 : s.length = T.length + 1 + U.length + 1 + V.length := by rw [h81]; simp only [_L5, _L15]; omega
  omega
 by_cases hxy : x = y
 · subst hxy
   have h6 : 22 ≤ pre2.length := by
    have h1 : 1 ≤ T.count x := _L13.mpr (hallT x hxA)
    have h2 : pre2.count x = T.count x + ([x] : List ℕ).count x + U.count x := by rw [h31, _L2, _L2]
    have hc1 : ([x] : List ℕ).count x = 1 := by simp
    omega
   omega
 · by_cases hwy : w = y
   · subst hwy
     have h91 : V.Nodup := by
      have h144 : A.erase w ⊆ V.toFinset := fun z hz =>
       _L24.mpr (h95 z (_L4.mp hz).2 (_L4.mp hz).1)
      have h77 : (A.erase w).card = 5 := by rw [_L10 hwA, hc]
      have h99 : V.toFinset.card = V.length := by
       have := _L36 h144; have := _L144 V; omega
      have h125 : V.dedup = V := (_L146 V).eq_of_length (by rw [← _L147]; exact h99)
      exact _L148.mp h125
     have h98 : ∃ z ∈ V, z ≠ x ∧ z ≠ w := by
      have h144 : {x} ⊆ A.erase w := by simp [_L4, hxy, hxA]
      have h137 : 0 < ((A.erase w) \ {x}).card := by
       rw [_L33 h144, _L10 hwA, Finset.card_singleton, hc]
       omega
      obtain ⟨z, hz⟩ := _L56.mp h137
      rcases _L1.mp hz with ⟨hzE, hzx⟩
      rcases _L4.mp hzE with ⟨hzw, hzA⟩
      exact ⟨z, h95 z hzA hzw, by simpa using hzx, hzw⟩
     obtain ⟨z, P, V', h23, hzx, hzw, hP, hzV'⟩ := _d222 h91 h98
     have hzA : z ∈ A := (hs2 ▸ h.1) z (by rw [h23]; simp)
     have h67 : GoodA (A \ {w, x, z}) (U.filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ)))) := by
      have h143 : GoodA A (T ++ ([x] ++ U ++ [w] ++ P ++ [z]) ++ V') := by
       have : s = T ++ ([x] ++ U ++ [w] ++ P ++ [z]) ++ V' := by rw [h81, h23]; simp [_L0]
       rwa [← this]
      have hcp := _d17 (A := A) (pre := T) (mid := [x] ++ U ++ [w] ++ P ++ [z])
       (suf := V') (p := [w, x]) (q := [z]) h143
       (by simp [hwx]) (_L22 z)
       (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> assumption)
       (by simp [hzA]) (fun u hu1 hu2 => by simp at hu1 hu2; rcases hu1 with rfl | rfl <;> omega)
       h53 (by simpa [_L6] using hzV')
      have hto : ([w, x] : List ℕ).toFinset ∪ ([z] : List ℕ).toFinset = {w, x, z} := by ext u; simp [or_left_comm]
      have h126 : ([x] ++ U ++ [w] ++ P ++ [z]).filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ))) =
       U.filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ))) := by
       rw [_L18, _L18, _L18, _L18]
       have hf1 : ([x] : List ℕ).filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ))) = [] := by simp
       have hf2 : ([w] : List ℕ).filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ))) = [] := by simp
       have hf3 : ([z] : List ℕ).filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ))) = [] := by simp
       have hfP : P.filter (fun u => decide (u ∉ ({w, x, z} : Finset ℕ))) = [] := by
        rw [List.filter_eq_nil_iff]
        intro u hu; simp only [decide_eq_true_eq, not_not]
        rcases hP u hu with rfl | rfl <;> simp
       rw [hf1, hf2, hf3, hfP]
       simp
      rwa [hto, h126] at hcp
     have h17 : (A \ {w, x, z}).card = 3 := by
      have h144 : {w, x, z} ⊆ A := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
      rw [_L33 h144, _L72 (by simp [hwx, hzw.symm]),
       _L30 hzx.symm, hc]
     have hU7 := m3_lb h67 h17; have h65 := _d18 U {w, x, z}
     rw [_L95 (by simp [hwx, hzw.symm]), _L55 hzx.symm] at h65
     have h119 := h64 w hwA; have h120 := h64 x hxA; have h122 := h64 z hzA
     have h116 : U.count x = 1 := by omega
     have h117 : U.count z = 1 := by omega
     have hnb := _d218 (l := U) hzx.symm (by omega) (by omega)
     have h97 : ∃ Z : List ℕ, Z.Nodup ∧ (∀ u ∈ Z, u = x ∨ u = z) ∧ Z.toFinset = {x, z} ∧ ¬ Z.Sublist U := by
      by_cases h1 : [x, z].Sublist U
      · refine ⟨[z, x], by simp [hzx], fun u hu => by simp only [_L3] at hu; tauto,
         by ext u; simp [or_comm], fun h2 => hnb ⟨h1, h2⟩⟩
      · refine ⟨[x, z], by simp [hzx.symm], fun u hu => by simp only [_L3] at hu; tauto,
         by ext u; simp, h1⟩
     rcases h97 with ⟨Z, h118, h93, h92, h94⟩
     have h50 : ¬ (Z ++ [w]).Sublist (U ++ [w] ++ V) := by
      intro h144; have hsub' : (Z ++ [w]).Sublist ((U ++ [w]) ++ V) := h144
      have hZw := _d16 hsub' (by simpa [_L6] using hyV)
      have hZmem' : ∀ u ∈ Z, u ≠ w := fun u hu => by
       rcases h93 u hu with rfl | rfl <;> [exact hxy; exact hzw]
      rw [_L40] at hZw
      rcases hZw with ⟨u, v, huv, huU, hv⟩
      rw [_L142] at hv
      rcases hv with rfl | rfl
      · simp only [_L25] at huv; exact h94 (huv ▸ huU)
      · have hwZ : w ∈ Z := by
         have := huv ▸ _L76 u _L12; simpa using this
        exact hZmem' w hwZ rfl
     have hs_Tx' : s = (T ++ [x]) ++ (U ++ [w] ++ V) := by rw [h81]; simp [_L0]
     have h113 := _d203 (A := A) (mid := T ++ [x]) (suf := U ++ [w] ++ V) (q := Z ++ [w])
      (hs_Tx' ▸ h) (by
       rw [_L29]
       exact ⟨h118, _L22 w, fun u hu v hv he => by
        subst he; simp at hv; subst hv
        rcases h93 u hu with rfl | rfl <;> [exact hxy rfl; exact hzw rfl]⟩)
      (fun u hu => by
       rw [_L8, _L11] at hu
       rcases hu with hu | rfl
       · rcases h93 u hu with rfl | rfl <;> assumption
       · exact hwA)
      h50
     have h85 : (Z ++ [w]).toFinset = {w, x, z} := by rw [List.toFinset_append, h92]; ext u; simp [or_comm, or_left_comm]
     rw [h85] at h113
     have h114 := m3_lb h113 h17; have h42 := _d18 (T ++ [x]) {w, x, z}
     rw [_L95 (by simp [hwx, hzw.symm]), _L55 hzx.symm] at h42
     have h73 : 2 ≤ (T ++ [x]).count x := by
      have h1 := _L13.mpr (hallT x hxA)
      have h124 : ([x] : List ℕ).count x = 1 := by simp
      rw [_L2, h124]
      omega
     have h44 : 3 ≤ (T ++ [x]).count w + (T ++ [x]).count z := by
      by_contra! hlt3
      have h72 : 1 ≤ (T ++ [x]).count w := by have := _L13.mpr (hallT w hwA); rw [_L2]; omega
      have h75 : 1 ≤ (T ++ [x]).count z := by have := _L13.mpr (hallT z hzA); rw [_L2]; omega
      have h1 : (T ++ [x]).count w ≤ 1 := by omega
      have h2 : (T ++ [x]).count z ≤ 1 := by omega
      have h76 := _d219 h127
      have h144 : ({w, z} : Finset ℕ) ⊆ A.filter (fun u => (T ++ [x]).count u ≤ 1) := by intro u hu; simp at hu; rcases hu with rfl | rfl <;> exact _L20.mpr ⟨by assumption, by assumption⟩
      have := (_L36 h144).trans h76; rw [_L30 hzw.symm] at this; omega
     simp only [_L5, _L15] at h42
     omega
   ·
    have h80 : GoodA A (T ++ ([x] ++ U ++ [y]) ++ V) := by
     have : s = T ++ ([x] ++ U ++ [y]) ++ V := by rw [h81]; simp [_L0]
     rwa [← this]
    have h67 := _d17 (A := A) (pre := T) (mid := [x] ++ U ++ [y]) (suf := V)
     (p := [w, x]) (q := [y]) h80
     (by simp [hwx]) (_L22 y)
     (fun u hu => by simp at hu; rcases hu with rfl | rfl <;> assumption)
     (by simp [hyA]) (fun u hu1 hu2 => by simp at hu1 hu2; rcases hu1 with rfl | rfl <;> omega)
     h53 (by simpa [_L6] using hyV)
    have hto : ([w, x] : List ℕ).toFinset ∪ ([y] : List ℕ).toFinset = {w, x, y} := by ext u; simp [or_left_comm]
    have h126 : ([x] ++ U ++ [y]).filter (fun u => decide (u ∉ ({w, x, y} : Finset ℕ))) =
     U.filter (fun u => decide (u ∉ ({w, x, y} : Finset ℕ))) := by
     rw [_L18, _L18]
     have hf1 : ([x] : List ℕ).filter (fun u => decide (u ∉ ({w, x, y} : Finset ℕ))) = [] := by simp
     have hf2 : ([y] : List ℕ).filter (fun u => decide (u ∉ ({w, x, y} : Finset ℕ))) = [] := by simp
     rw [hf1, hf2]
     simp
    rw [hto, h126] at h67
    have h16 : (A \ {w, x, y}).card = 3 := by
     have h144 : {w, x, y} ⊆ A := by intro u hu; simp at hu; rcases hu with rfl | rfl | rfl <;> assumption
     rw [_L33 h144, _L72 (by simp [hwx, hwy]),
      _L30 hxy, hc]
    have hU7 := m3_lb h67 h16; have h65 := _d18 U {w, x, y}
    rw [_L95 (by simp [hwx, hwy]), _L55 hxy] at h65
    have h119 := h64 w hwA; have h120 := h64 x hxA; have h121 := h64 y hyA
    have h115 : U.count w = 1 := by omega
    have h116 : U.count x = 1 := by omega
    have hnb := _d218 (l := U) hwx (by omega) (by omega)
    have h97 : ∃ Z : List ℕ, Z.Nodup ∧ (∀ u ∈ Z, u = w ∨ u = x) ∧ Z.toFinset = {w, x} ∧ ¬ Z.Sublist U := by
     by_cases h1 : [w, x].Sublist U
     · refine ⟨[x, w], by simp [hwx.symm], fun u hu => by simp only [_L3] at hu; tauto,
        by ext u; simp [or_comm], fun h2 => hnb ⟨h1, h2⟩⟩
     · refine ⟨[w, x], by simp [hwx], fun u hu => by simp only [_L3] at hu; tauto,
        by ext u; simp, h1⟩
    rcases h97 with ⟨Z, h118, h93, h92, h94⟩
    have h51 : ¬ (Z ++ [y]).Sublist (U ++ [y] ++ V) := by
     intro h144
     have hZy := _d16 h144 (by simpa [_L6] using hyV)
     have hZmem' : ∀ u ∈ Z, u ≠ y := fun u hu => by
      rcases h93 u hu with rfl | rfl <;> [exact hwy; exact hxy]
     rw [_L40] at hZy
     rcases hZy with ⟨u, v, huv, huU, hv⟩
     rw [_L142] at hv
     rcases hv with rfl | rfl
     · simp only [_L25] at huv; exact h94 (huv ▸ huU)
     · have hyZ : y ∈ Z := by
        have := huv ▸ _L76 u _L12; simpa using this
       exact hZmem' y hyZ rfl
    have hs_Tx' : s = (T ++ [x]) ++ (U ++ [y] ++ V) := by rw [h81]; simp [_L0]
    have h113 := _d203 (A := A) (mid := T ++ [x]) (suf := U ++ [y] ++ V) (q := Z ++ [y])
     (hs_Tx' ▸ h) (by
      rw [_L29]
      exact ⟨h118, _L22 y, fun u hu v hv he => by
       subst he; simp at hv; subst hv
       rcases h93 u hu with rfl | rfl <;> [exact hwy rfl; exact hxy rfl]⟩)
     (fun u hu => by
      rw [_L8, _L11] at hu
      rcases hu with hu | rfl
      · rcases h93 u hu with rfl | rfl <;> assumption
      · exact hyA)
     h51
    have h86 : (Z ++ [y]).toFinset = {w, x, y} := by rw [List.toFinset_append, h92]; ext u; simp [or_left_comm]
    rw [h86] at h113
    have h114 := m3_lb h113 h16; have h42 := _d18 (T ++ [x]) {w, x, y}
    rw [_L95 (by simp [hwx, hwy]), _L55 hxy] at h42
    have h73 : 2 ≤ (T ++ [x]).count x := by
     have h1 := _L13.mpr (hallT x hxA)
     have h124 : ([x] : List ℕ).count x = 1 := by simp
     rw [_L2, h124]
     omega
    have h44 : 3 ≤ (T ++ [x]).count w + (T ++ [x]).count y := by
     by_contra! hlt3
     have h72 : 1 ≤ (T ++ [x]).count w := by have := _L13.mpr (hallT w hwA); rw [_L2]; omega
     have h74 : 1 ≤ (T ++ [x]).count y := by have := _L13.mpr (hallT y hyA); rw [_L2]; omega
     have h1 : (T ++ [x]).count w ≤ 1 := by omega
     have h2 : (T ++ [x]).count y ≤ 1 := by omega
     have h76 := _d219 h127
     have h144 : ({w, y} : Finset ℕ) ⊆ A.filter (fun u => (T ++ [x]).count u ≤ 1) := by intro u hu; simp at hu; rcases hu with rfl | rfl <;> exact _L20.mpr ⟨by assumption, by assumption⟩
     have := (_L36 h144).trans h76; rw [_L30 hwy] at this; omega
    simp only [_L5, _L15] at h42
    omega
private lemma _d228 {B : Finset ℕ} {T U V : List ℕ} {d : ℕ}
 (hB : B.card = 4) (hdB : d ∈ B)
 (hg : GoodA B (T ++ [d] ++ U ++ [d] ++ V))
 (h88 : (T ++ [d] ++ U ++ [d] ++ V).length = 12)
 (hdT : d ∉ T) (hdU : d ∉ U) (hdV : d ∉ V) :
 T.length = 3 ∧ U.length = 4 ∧ V.length = 3 ∧
  ∀ q ∈ B, q ≠ d → T.count q = 1 ∧ V.count q = 1 := by
 have hlen' : T.length + U.length + V.length + 2 = 12 := by simp only [_L5, _L15] at h88; omega
 have h11 : GoodA (B \ ([d] : List ℕ).toFinset)
  (([d] ++ U ++ [d] ++ V).filter (fun z => decide (z ∉ ([d] : List ℕ).toFinset))) := by
  have hg1 : GoodA B (T ++ ([d] ++ U ++ [d] ++ V)) := by simpa [_L0] using hg
  exact _d202 (A := B) (pre := T) (mid := [d] ++ U ++ [d] ++ V) (p := [d])
   hg1 (_L22 d) (by simp [hdB])
   (by simpa [_L6] using hdT)
 have h72 : ([d] : List ℕ).toFinset = {d} := by ext z; simp
 rw [h72] at h11
 have h43 : (([d] ++ U ++ [d] ++ V).filter (fun z => decide (z ∉ ({d} : Finset ℕ)))) =
  U ++ V := by
  simp only [_L18, _L0]
  have hfd : ([d] : List ℕ).filter (fun z => decide (z ∉ ({d} : Finset ℕ))) = [] := by simp
  have hfU : U.filter (fun z => decide (z ∉ ({d} : Finset ℕ))) = U :=
   _L63.mpr (fun z hz => by simp; exact fun he => hdU (he ▸ hz))
  have hfV : V.filter (fun z => decide (z ∉ ({d} : Finset ℕ))) = V :=
   _L63.mpr (fun z hz => by simp; exact fun he => hdV (he ▸ hz))
  rw [hfd, hfU, hfV]; simp
 rw [h43] at h11
 have h15 : (B \ {d}).card = 3 := by rw [_L60, _L10 hdB, hB]
 have h80 := m3_lb h11 h15
 have h18 : GoodA (B \ ([d] : List ℕ).toFinset)
  ((T ++ [d] ++ U ++ [d]).filter (fun z => decide (z ∉ ([d] : List ℕ).toFinset))) := by
  have hg2 : GoodA B ((T ++ [d] ++ U ++ [d]) ++ V) := by simpa [_L0] using hg
  exact _d203 (A := B) (mid := T ++ [d] ++ U ++ [d]) (suf := V) (q := [d])
   hg2 (_L22 d) (by simp [hdB])
   (by simpa [_L6] using hdV)
 rw [h72] at h18
 have h42 : ((T ++ [d] ++ U ++ [d]).filter (fun z => decide (z ∉ ({d} : Finset ℕ)))) =
  T ++ U := by
  simp only [_L18, _L0]
  have hfd : ([d] : List ℕ).filter (fun z => decide (z ∉ ({d} : Finset ℕ))) = [] := by simp
  have hfT : T.filter (fun z => decide (z ∉ ({d} : Finset ℕ))) = T :=
   _L63.mpr (fun z hz => by simp; exact fun he => hdT (he ▸ hz))
  have hfU : U.filter (fun z => decide (z ∉ ({d} : Finset ℕ))) = U :=
   _L63.mpr (fun z hz => by simp; exact fun he => hdU (he ▸ hz))
  rw [hfd, hfT, hfU]; simp
 rw [h42] at h18
 have h76 := m3_lb h18 h15
 have h31 : T.length ≤ 3 := by simp only [_L5] at h80; omega
 have h37 : V.length ≤ 3 := by simp only [_L5] at h76; omega
 have h70 : ∀ q ∈ B, q ≠ d → q ∉ T → V.length = 3 ∧ q ∉ V := by
  intro q hqB hqd hqT
  have hG2 : GoodA (B \ {q, d}) (V.filter (fun z => decide (z ∉ ({q, d} : Finset ℕ)))) := by
   refine ⟨fun z hz => ?_, fun σ hnd h89 => ?_⟩
   · simp only [_L37, decide_eq_true_eq, _L1, _L26,
      _L17] at hz ⊢
     exact ⟨hg.1 z (by simp [hz.1]), hz.2⟩
   · have hσ_sub : ([q, d] ++ σ).Sublist ((T ++ [d] ++ U ++ [d]) ++ V) := by
      have := hg.2 ([q, d] ++ σ) ?_ ?_
      · simpa [_L0] using this
      · rw [_L29]
        refine ⟨by simp [hqd], hnd, fun a ha b hb he => ?_⟩
        have h64 := (h89 b).mp hb; subst he; simp only [_L1, _L26, _L17] at h64
        simp at ha; rcases ha with rfl | rfl <;> exact h64.2 (by simp)
      · intro z
        rw [_L8, h89]
        simp only [_L3, _L1, _L26,
         _L17, _L138, or_false]
        constructor
        · rintro ((rfl | rfl) | ⟨hz, _⟩) <;> assumption
        · intro hz
          by_cases h1 : z = q ∨ z = d <;> tauto
     rw [_L40] at hσ_sub
     rcases hσ_sub with ⟨p₁, p₂, h90, h91, h92⟩
     have h46 : p₁.length ≤ 2 := by
      by_contra! hp1_ge
      obtain ⟨a, b, r, rest, h45⟩ : ∃ a b r rest, p₁ = a :: b :: r :: rest := by rcases p₁ with _ | ⟨a, _ | ⟨b, _ | ⟨r, rest⟩⟩⟩ <;> simp_all
      have h84 : [a, b, r].Sublist ([q, d] ++ σ) := by
       rw [h90, h45]
       exact (List.Sublist.refl [a, b, r]).append (_L7 _)
      have h26 : [a, b, r] = [q, d, r] := by
       have h12 : a :: b :: r :: rest ++ p₂ = q :: d :: σ := by simpa [h45] using h90.symm
       injection h12 with ha h12'
       injection h12' with hb _
       subst ha; subst hb; rfl
      have h49 : [q, d, r].Sublist ((T ++ [d] ++ U) ++ [d]) := by
       have h1 : [a, b, r].Sublist p₁ := by
        rw [h45]
        exact (List.Sublist.refl [a, b, r]).append (_L7 rest)
       rw [h26] at h1
       exact h1.trans h91
      have hrd : r ≠ d := by
       have h51 : r ∈ [q, d] ++ σ := by rw [h90, h45]; simp
       rcases _L8.mp h51 with hr1 | hr2
       · have : q :: d :: r :: rest ++ p₂ = q :: d :: σ := by
          have hp1_eq' : p₁ = q :: d :: r :: rest := by
           have : [a, b] = [q, d] := by injection h26 with h1 h2; injection h2 with h2' _; subst h1; subst h2'; rfl
           injection this with h1 h2
           injection h2 with h2' _
           simpa [h1, h2'] using h45
          simpa [hp1_eq'] using h90.symm
         injection this with _ h2; injection h2 with _ h3
         have hr_σ : r ∈ σ := by rw [← h3]; simp
         have := (h89 r).mp hr_σ; simp at this; exact this.2.2
       · have := (h89 r).mp hr2
         simp at this; exact this.2.2
      have h9 : [q, d, r].Sublist ((T ++ [d]) ++ U) := by
       have h96 : [r, d, q].Sublist (d :: ((T ++ [d]) ++ U).reverse) := by simpa [_L27] using _L57.mpr h49
       cases h96 with
       | cons _ h => simpa using _L57.mpr h
       | cons_cons _ _ => exact absurd rfl hrd
      rw [_L40] at h9
      rcases h9 with ⟨x₁, x₂, h98, h99, h100⟩
      cases x₁ with
      | nil =>
       simp only [_L23] at h98
       have h65 : d ∈ U := h100.mem (by rw [← h98]; simp)
       exact hdU h65
      | cons u us =>
       have h74 : u = q := by
        have : u :: (us ++ x₂) = [q, d, r] := by simpa using h98.symm
        injection this
       rw [h74] at h99
       have h67 : q ∈ T ++ [d] := h99.mem _L12; simp [hqT, hqd] at h67
     have hσ_sub2 : σ.Sublist p₂ := by
      have h2p : p₁.length = 2 := by
       by_contra! hne
       have h23 : p₁.length ≤ 1 := by omega
       have h41 : p₁ = [] ∨ p₁ = [q] := by
        rcases p₁ with _ | ⟨a, _ | ⟨b, _⟩⟩ <;> simp at h23 ⊢
        · have := congrArg List.head? h90.symm; simp at this; subst this; rfl
       rcases h41 with rfl | rfl
       · simp only [_L23] at h90
         have h68 : [q, d].Sublist V := by
          have := (List.Sublist.refl [q, d]).append (_L7 σ); rw [h90] at this; exact this.trans h92
         exact hdV (h68.mem (by simp))
       · have h47 : p₂ = d :: σ := by
          have : q :: p₂ = q :: d :: σ := by simpa using h90.symm
          injection this
         have h86 : d ∈ V := h92.mem (by rw [h47]; simp)
         exact hdV h86
      have h47 : p₂ = σ := by
       rcases p₁ with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp at h2p
       exact (List.cons.inj (List.cons.inj (by simpa using h90.symm)).2).2
      rw [h47]
     have hσ_V : σ.Sublist V := hσ_sub2.trans h92
     exact _d12 hσ_V (fun z hz => by
      simp only [decide_eq_true_eq]
      exact (_L1.mp ((h89 z).mp hz)).2)
  have h39 : (B \ {q, d}).card = 2 := by
   have h97 : {q, d} ⊆ B := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
   rw [_L33 h97, _L30 hqd, hB]
  have hm2 := _d214 hG2 h39; have h87 := _d18 V ({q, d} : Finset ℕ); rw [_L55 hqd] at h87; have h81 : V.count d = 0 := _L9.mpr hdV
  have h83 : V.count q = 0 := by omega
  exact ⟨by omega, _L9.mp h83⟩
 have h71 : ∀ q ∈ B, q ≠ d → q ∉ V → T.length = 3 ∧ q ∉ T := by
  intro q hqB hqd hqV
  have hG2 : GoodA (B \ {q, d}) (T.filter (fun z => decide (z ∉ ({q, d} : Finset ℕ)))) := by
   refine ⟨fun z hz => ?_, fun σ hnd h89 => ?_⟩
   · simp only [_L37, decide_eq_true_eq, _L1, _L26,
      _L17] at hz ⊢
     exact ⟨hg.1 z (by simp [hz.1]), hz.2⟩
   · have hσ_sub : (σ ++ [d, q]).Sublist (T ++ ([d] ++ U ++ [d] ++ V)) := by
      have := hg.2 (σ ++ [d, q]) ?_ ?_
      · simpa [_L0] using this
      · rw [_L29]
        refine ⟨hnd, by simp [hqd.symm], fun a ha b hb he => ?_⟩
        have h63 := (h89 a).mp ha; subst he; simp only [_L1, _L26, _L17] at h63
        simp at hb; rcases hb with rfl | rfl <;> exact h63.2 (by simp)
      · intro z
        rw [_L8, h89]
        simp only [_L3, _L1, _L26,
         _L17, _L138, or_false]
        constructor
        · rintro (⟨hz, _⟩ | rfl | rfl) <;> assumption
        · intro hz
          by_cases h1 : z = d ∨ z = q <;> tauto
     rw [_L40] at hσ_sub
     rcases hσ_sub with ⟨p₁, p₂, h90, h91, h92⟩
     have h20 : [d, q].length ≤ p₂.length := by
      by_contra! hp2_lt
      have h17 : p₂ = [] ∨ p₂ = [q] := by
       rcases p₂ with _ | ⟨a, _ | ⟨b, _⟩⟩
       · left; rfl
       · right
         have h96 := congrArg List.reverse h90.symm
         simp only [_L27, _L62, _L77,
          _L23, _L31] at h96
         injection h96 with ha _
         subst ha; rfl
       · simp only [_L34, _L78] at hp2_lt
         omega
      rcases h17 with rfl | rfl
      · simp only [_L25] at h90
        have h1 : ([d, q]).Sublist T := by
         have := (_L7 σ).append (List.Sublist.refl [d, q]); rw [h90] at this; exact this.trans h91
        exact hdT (h1.mem (by simp))
      · have h45 : p₁ = σ ++ [d] := by
         have hr := congrArg List.reverse h90.symm
         simp only [_L27, _L62, _L77,
          _L23, _L31] at hr
         injection hr with _ hr'
         have hr2 := congrArg List.reverse hr'; simpa [_L27] using hr2
        have h85 : d ∈ T := h91.mem (by rw [h45]; simp)
        exact hdT h85
     have h24 : p₂.length ≤ 2 := by
      by_contra! hp2_gt
      obtain ⟨r, rest, h25⟩ : ∃ r rest, p₂.reverse = q :: d :: r :: rest := by
       have h96 : p₂.reverse.length ≥ 3 := by simp; omega
       have h29 : p₂.reverse ++ p₁.reverse = [q, d] ++ σ.reverse := by
        have := congrArg List.reverse h90.symm; simpa [_L27] using this
       rcases hp2_rev_eq : p₂.reverse with _ | ⟨a, _ | ⟨b, _ | ⟨c, rs⟩⟩⟩
       · simp [hp2_rev_eq] at h96
       · simp [hp2_rev_eq] at h96
       · simp [hp2_rev_eq] at h96
       · rw [hp2_rev_eq] at h29
         simp only [_L31] at h29
         injection h29 with ha h1
         injection h1 with hb _
         subst ha; subst hb; exact ⟨c, rs, rfl⟩
      have h95 : [r, d, q].Sublist ([d] ++ (U ++ [d] ++ V)) := by
       have h14 : [q, d, r].Sublist p₂.reverse := by
        rw [h25]
        exact (List.Sublist.refl [q, d, r]).append (_L7 _)
       have h30 : [r, d, q].Sublist p₂ := by
        have := _L57.mpr h14; simpa using this
       exact h30.trans (by simpa [_L0] using h92)
      have hrd : r ≠ d := by
       have h29 : (q :: d :: r :: rest) ++ p₁.reverse = [q, d] ++ σ.reverse := by
        have := congrArg List.reverse h90.symm; rw [← h25]; simpa [_L27] using this
       injection h29 with _ h1; injection h1 with _ h2
       have h2' : (r :: rest) ++ p₁.reverse = σ.reverse := by simpa using h2
       have h50 : r ∈ (r :: rest) ++ p₁.reverse := _L65 _ _L12; have hrσ : r ∈ σ := _L42.mp (h2' ▸ h50); have := (h89 r).mp hrσ; simp at this; tauto
      have h28 : [r, d, q].Sublist ((U ++ [d]) ++ V) := by
       cases h95 with
       | cons _ h => simpa [_L0] using h
       | cons_cons _ _ => exact absurd rfl hrd
      rw [_L40] at h28
      rcases h28 with ⟨y₁, y₂, h101, h102, h103⟩
      cases y₂ with
      | nil =>
       simp only [_L25] at h101
       have hy12' : ([r, d] ++ [q]).Sublist (U ++ [d]) := by simpa using (h101.symm ▸ h102)
       have h69 : [r, d].Sublist U :=
        _d16 hy12' (by simpa [_L6] using hqd)
       exact hdU (h69.mem (by simp))
      | cons v vs =>
       have h27 : q ∈ V := by
        rcases List.eq_nil_or_concat (v :: vs) with hnil | ⟨ws, last, h66⟩
        · simp at hnil
        · have h16 : (y₁ ++ ws) ++ [last] = [r, d] ++ [q] := by
           simpa [h66, _L0] using h101.symm
          have h96 := congrArg List.reverse h16
          simp only [_L27, _L62, _L77,
           _L23, _L31] at h96
          injection h96 with hlast_q _
          exact h103.mem (by rw [h66, hlast_q]; simp)
       exact hqV h27
     have h47 : p₂ = [d, q] := by
      simp only [_L34, _L78] at h20
      have : p₂.length = 2 := by omega
      have h96 := congrArg List.reverse h90.symm; simp only [_L27, _L62, _L77, _L23] at h96
      rcases p₂ with _ | ⟨a, _ | ⟨b, _ | c⟩⟩ <;> simp at this
      have hr2 : [b, a] ++ p₁.reverse = q :: d :: σ.reverse := by simpa using h96
      injection hr2 with hb h1; injection h1 with ha _; subst ha; subst hb; rfl
     have h45 : p₁ = σ := by
      have : p₁ ++ [d, q] = σ ++ [d, q] := h47 ▸ h90.symm; exact _L166 this
     have hσ_T : σ.Sublist T := h45 ▸ h91
     exact _d12 hσ_T (fun z hz => by
      simp only [decide_eq_true_eq]
      exact (_L1.mp ((h89 z).mp hz)).2)
  have h39 : (B \ {q, d}).card = 2 := by
   have h97 : {q, d} ⊆ B := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
   rw [_L33 h97, _L30 hqd, hB]
  have hm2 := _d214 hG2 h39; have h87 := _d18 T ({q, d} : Finset ℕ); rw [_L55 hqd] at h87; have h77 : T.count d = 0 := _L9.mpr hdT
  have h79 : T.count q = 0 := by omega
  exact ⟨by omega, _L9.mp h79⟩
 have hT3 : T.length = 3 := by
  by_contra! hTne
  have h78 : T.length < 3 := by omega
  have hex : ∃ q ∈ B.erase d, q ∉ T := by
   by_contra! hall
   have h97 : B.erase d ⊆ T.toFinset := fun q hq => _L24.mpr (hall q hq)
   have h6 : (B.erase d).card = 3 := by rw [_L10 hdB, hB]
   have h7 := _L36 h97; have h54 := T.toFinset_card_le; omega
  rcases hex with ⟨q, hq, hqT⟩
  rcases _L4.mp hq with ⟨hqd, hqB⟩
  have hqV := (h70 q hqB hqd hqT).2; have := (h71 q hqB hqd hqV).1; omega
 have hV3 : V.length = 3 := by
  by_contra! hVne
  have h82 : V.length < 3 := by omega
  have hex : ∃ q ∈ B.erase d, q ∉ V := by
   by_contra! hall
   have h97 : B.erase d ⊆ V.toFinset := fun q hq => _L24.mpr (hall q hq)
   have h6 : (B.erase d).card = 3 := by rw [_L10 hdB, hB]
   have h7 := _L36 h97; have h61 := V.toFinset_card_le; omega
  rcases hex with ⟨q, hq, hqV⟩
  rcases _L4.mp hq with ⟨hqd, hqB⟩
  have hqT := (h71 q hqB hqd hqV).2; have := (h70 q hqB hqd hqT).1; omega
 have hU4 : U.length = 4 := by omega
 have h8 : ∀ q ∈ B, q ≠ d → 1 ≤ T.count q ∧ 1 ≤ V.count q := by
  intro q hqB hqd
  by_contra! hbad
  have h75 : q ∉ T ∧ q ∉ V := by
   by_cases hT0 : T.count q = 0
   · have hqT := _L9.mp hT0
     exact ⟨hqT, (h70 q hqB hqd hqT).2⟩
   · have hT1 : 1 ≤ T.count q := by omega
     have hV0 : V.count q = 0 := by
      by_contra hVpos
      have := Nat.one_le_iff_ne_zero.mpr hVpos
      exact absurd this (by omega)
     have hqV := _L9.mp hV0; exact ⟨(h71 q hqB hqd hqV).2, hqV⟩
  rcases h75 with ⟨hqT, hqV⟩
  have h22 : GoodA (B \ {q, d}) (([d] ++ U ++ [d]).filter (fun z => decide (z ∉ ({q, d} : Finset ℕ)))) := by
   have hg' : GoodA B (T ++ ([d] ++ U ++ [d]) ++ V) := by simpa [_L0] using hg
   have hm := _d17 (A := B) (pre := T) (mid := [d] ++ U ++ [d]) (suf := V) (p := [q]) (q := [d])
    hg' (_L22 q) (_L22 d)
    (by simp [hqB]) (by simp [hdB]) (by simp [hqd])
    (by simpa [_L6] using hqT)
    (by simpa [_L6] using hdV)
   have h53 : ([q] : List ℕ).toFinset ∪ ([d] : List ℕ).toFinset = {q, d} := by ext z; simp
   rw [h53] at hm
   exact hm
  have h44 : (([d] ++ U ++ [d]).filter (fun z => decide (z ∉ ({q, d} : Finset ℕ)))) =
   U.filter (fun z => decide (z ∉ ({q, d} : Finset ℕ))) := by
   simp [_L18]
  rw [h44] at h22
  have h39 : (B \ {q, d}).card = 2 := by
   have h97 : {q, d} ⊆ B := by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
   rw [_L33 h97, _L30 hqd, hB]
  have hm2 := _d214 h22 h39; have h60 := _d18 U ({q, d} : Finset ℕ); rw [_L55 hqd] at h60; have h59 : U.count d = 0 := _L9.mpr hdU
  have h4 : U.count q ≤ 1 := by omega
  have hk1 : KComplete B 1 (T ++ [d] ++ U ++ [d] ++ V) :=
   _d4 (by omega) (by omega) (_d3.mp hg.2)
  have h5 : q ∈ T ++ [d] ++ U ++ [d] ++ V :=
   (hk1 [q] (_L22 q) rfl (by simp [hqB])).mem _L12
  have hqU : q ∈ U := by
   simp only [_L8, _L11] at h5
   rcases h5 with (((h | h) | h) | h) | h
   · exact absurd h hqT
   · exact absurd h hqd
   · exact h
   · exact absurd h hqd
   · exact absurd h hqV
  have h36 : U.count q = 1 := by
   have := _L13.mpr hqU; omega
  rcases _L143 hqU with ⟨U₁, U₂, h58⟩
  have h35 : U₁.count q + 1 + U₂.count q = 1 := by
   have := congrArg (List.count q) h58; simp only [_L2, _L115] at this; omega
  have h93 : q ∉ U₁ := _L9.mp (by omega)
  have h94 : q ∉ U₂ := _L9.mp (by omega)
  have h13 : GoodA (B \ {q})
   ((U₂ ++ [d] ++ V).filter (fun z => decide (z ∉ ({q} : Finset ℕ)))) := by
   have hg' : GoodA B ((T ++ [d] ++ U₁) ++ ([q] ++ (U₂ ++ [d] ++ V))) := by
    have : T ++ [d] ++ U ++ [d] ++ V = (T ++ [d] ++ U₁) ++ ([q] ++ (U₂ ++ [d] ++ V)) := by rw [h58]; simp [_L0]
    exact this ▸ hg
   have hr := _d202 (A := B) (pre := T ++ [d] ++ U₁) (mid := [q] ++ (U₂ ++ [d] ++ V))
    (p := [q]) hg' (_L22 q) (by simp [hqB])
    (by simpa [_L6, hqT, hqd] using h93)
   have h73 : ([q] : List ℕ).toFinset = {q} := by ext z; simp
   rw [h73] at hr
   have hfq : ([q] ++ (U₂ ++ [d] ++ V)).filter (fun z => decide (z ∉ ({q} : Finset ℕ))) =
    (U₂ ++ [d] ++ V).filter (fun z => decide (z ∉ ({q} : Finset ℕ))) := by
    simp [_L18]
   rw [hfq] at hr
   exact hr
  have h40 : (B \ {q}).card = 3 := by rw [_L60, _L10 hqB, hB]
  have h57 := m3_lb h13 h40
  have h34 : ((U₂ ++ [d] ++ V).filter (fun z => decide (z ∉ ({q} : Finset ℕ)))).length ≤
   U₂.length + 1 + V.length := by
   have h1 := _L96 (fun z => decide (z ∉ ({q} : Finset ℕ))) (U₂ ++ [d] ++ V)
   simp only [_L5, _L15] at h1
   exact h1
  have h19 : GoodA (B \ {q})
   ((T ++ [d] ++ U₁).filter (fun z => decide (z ∉ ({q} : Finset ℕ)))) := by
   have hg' : GoodA B ((T ++ [d] ++ U₁ ++ [q]) ++ (U₂ ++ [d] ++ V)) := by
    have : T ++ [d] ++ U ++ [d] ++ V = (T ++ [d] ++ U₁ ++ [q]) ++ (U₂ ++ [d] ++ V) := by rw [h58]; simp [_L0]
    exact this ▸ hg
   have hl := _d203 (A := B) (mid := T ++ [d] ++ U₁ ++ [q]) (suf := U₂ ++ [d] ++ V)
    (q := [q]) hg' (_L22 q) (by simp [hqB])
    (by simpa [_L6, hqd, hqV] using h94)
   have h73 : ([q] : List ℕ).toFinset = {q} := by ext z; simp
   rw [h73] at hl
   have hfq : (T ++ [d] ++ U₁ ++ [q]).filter (fun z => decide (z ∉ ({q} : Finset ℕ))) =
    (T ++ [d] ++ U₁).filter (fun z => decide (z ∉ ({q} : Finset ℕ))) := by
    rw [_L18]
    have hfx : ([q] : List ℕ).filter (fun z => decide (z ∉ ({q} : Finset ℕ))) = [] := by simp
    rw [hfx, _L25]
   rw [hfq] at hl
   exact hl
  have h56 := m3_lb h19 h40
  have h33 : ((T ++ [d] ++ U₁).filter (fun z => decide (z ∉ ({q} : Finset ℕ)))).length ≤
   T.length + 1 + U₁.length := by
   have h1 := _L96 (fun z => decide (z ∉ ({q} : Finset ℕ))) (T ++ [d] ++ U₁)
   simp only [_L5, _L15] at h1
   exact h1
  have h0 : U.length = U₁.length + 1 + U₂.length := by
   have := congrArg List.length h58; simp only [_L5, _L34] at this; omega
  omega
 refine ⟨hT3, hU4, hV3, fun q hqB hqd => ?_⟩
 have h48 := h8 q hqB hqd
 have h32 : T.count q = 1 := by
  by_contra! hne
  have hq2 : 2 ≤ T.count q := by omega
  have h55 := _d18 T (B.erase d); have h21 : q ∈ B.erase d := _L4.mpr ⟨hqd, hqB⟩
  have h52 := _L44 (B.erase d) (fun z => T.count z) h21
  have h10 : 2 ≤ ∑ z ∈ (B.erase d).erase q, T.count z := by
   have hc : ((B.erase d).erase q).card = 2 := by rw [_L10 h21, _L10 hdB, hB]
   calc 2 = ∑ _z ∈ (B.erase d).erase q, 1 := by simp [hc]
     _ ≤ ∑ z ∈ (B.erase d).erase q, T.count z := _L35 fun z hz =>
         (h8 z (_L21 (_L21 hz))
           (_L4.mp (_L21 hz)).1).1
  omega
 have h38 : V.count q = 1 := by
  by_contra! hne
  have hq2 : 2 ≤ V.count q := by omega
  have h62 := _d18 V (B.erase d); have h21 : q ∈ B.erase d := _L4.mpr ⟨hqd, hqB⟩
  have h52 := _L44 (B.erase d) (fun z => V.count z) h21
  have h10 : 2 ≤ ∑ z ∈ (B.erase d).erase q, V.count z := by
   have hc : ((B.erase d).erase q).card = 2 := by rw [_L10 h21, _L10 hdB, hB]
   calc 2 = ∑ _z ∈ (B.erase d).erase q, 1 := by simp [hc]
     _ ≤ ∑ z ∈ (B.erase d).erase q, V.count z := _L35 fun z hz =>
         (h8 z (_L21 (_L21 hz))
           (_L4.mp (_L21 hz)).1).2
  omega
 exact ⟨h32, h38⟩
private lemma _d229 {B : Finset ℕ} {P₁ P₂ P₃ : List ℕ}
 (hB : B.card = 4) (hg : GoodA B (P₁ ++ P₂ ++ P₃))
 (h13 : P₁.Nodup) (h8 : ∀ x, x ∈ P₁ ↔ x ∈ B)
 (h10 : P₂.length = 4) (h9 : ∀ x ∈ B, 1 ≤ P₂.count x)
 (h12 : P₃.length = 4) (h11 : ∀ x ∈ B, 1 ≤ P₃.count x) :
 False := by
 have h6 : P₁.length = 4 := by
  have heq : P₁.toFinset = B := by ext x; rw [_L24, h8]
  rw [← heq, _L92 h13] at hB
  exact hB
 rcases List.eq_nil_or_concat P₁ with rfl | ⟨L, a, hP1⟩
 · simp at h6
 · rw [hP1, List.concat_eq_append] at hg h13 h8
   have haB : a ∈ B := (h8 a).mp (by simp)
   have haL : a ∉ L := by
    intro h16; have hnd := h13; rw [_L29] at hnd; exact hnd.2.2 a h16 a _L12 rfl
   have h5 : GoodA (B \ {a})
    (([a] ++ (P₂ ++ P₃)).filter (fun z => decide (z ∉ ({a} : Finset ℕ)))) := by
    have hg' : GoodA B (L ++ ([a] ++ (P₂ ++ P₃))) := by simpa [_L0] using hg
    have hr := _d202 (A := B) (pre := L) (mid := [a] ++ (P₂ ++ P₃)) (p := [a])
     hg' (_L22 a) (by simp [haB]) (by simpa [_L6] using haL)
    simpa using hr
   have h15 : ([a] ++ (P₂ ++ P₃)).filter (fun z => decide (z ∉ ({a} : Finset ℕ))) =
    (P₂ ++ P₃).filter (fun z => decide (z ∉ ({a} : Finset ℕ))) := by
    simp [_L18]
   rw [h15] at h5
   have h0 : (B \ {a}).card = 3 := by rw [_L60, _L10 haB, hB]
   have h7 := m3_lb h5 h0; have h14 := _d18 (P₂ ++ P₃) ({a} : Finset ℕ); rw [_L165, _L2] at h14; have ha2 := h9 a haB; have ha3 := h11 a haB
   have h4 : (P₂ ++ P₃).length = 8 := by rw [_L5, h10, h12]
   omega
private lemma _d230 {α : Type*} [DecidableEq α]
 (S : Finset α) (f : α → ℕ) (k : ℕ) (hk : k ≤ S.card) :
 ∃ B ⊆ S, B.card = k ∧ S.card * ∑ x ∈ B, f x ≤ k * ∑ x ∈ S, f x := by
 suffices h : ∀ m : ℕ, ∀ S : Finset α, S.card - k = m → k ≤ S.card →
  ∃ B ⊆ S, B.card = k ∧ S.card * ∑ x ∈ B, f x ≤ k * ∑ x ∈ S, f x from
  h (S.card - k) S rfl hk
 intro m
 induction m with
 | zero =>
  intro S hm hle
  have h6 : S.card = k := by omega
  exact ⟨S, Finset.Subset.rfl, h6, Nat.le_of_eq (by rw [h6])⟩
 | succ m ih =>
  intro S hm hle
  have hlt : k < S.card := by omega
  have hne : S.Nonempty := _L56.mp (by omega)
  obtain ⟨a, haS, h5⟩ := _L128 S f hne
  have hk' : k ≤ (S.erase a).card := by rw [_L10 haS]; omega
  have hm' : (S.erase a).card - k = m := by rw [_L10 haS]; omega
  obtain ⟨B, hBS', h3, h4⟩ := ih (S.erase a) hm' hk'; have hBS : B ⊆ S := hBS'.trans (_L97 a S)
  have h1 : ∑ x ∈ S, f x = f a + ∑ x ∈ S.erase a, f x :=
   (_L44 S f haS).symm
  have h0 : ∑ x ∈ B, f x ≤ k * f a := by
   calc ∑ x ∈ B, f x ≤ ∑ _x ∈ B, f a := _L35 fun x hx => h5 x (hBS hx)
     _ = k * f a := by simp [h3]
  have h2 : (S.erase a).card + 1 = S.card := by rw [_L10 haS]; omega
  refine ⟨B, hBS, h3, ?_⟩
  calc S.card * ∑ x ∈ B, f x
      = (S.erase a).card * ∑ x ∈ B, f x + ∑ x ∈ B, f x := by rw [← h2, add_mul, one_mul]
    _ ≤ k * ∑ x ∈ S.erase a, f x + k * f a := Nat.add_le_add h4 h0
    _ = k * ∑ x ∈ S, f x := by rw [h1, mul_add]; ring
private lemma split_first_mem {x : ℕ} {s : List ℕ} (hx : x ∈ s) :
 ∃ pre suf : List ℕ, s = pre ++ [x] ++ suf ∧ x ∉ pre := by
 induction s with
 | nil => simp at hx
 | cons y ys ih =>
  by_cases hy : y = x
  · subst hy
    exact ⟨[], ys, by simp, by simp⟩
  · have hxs : x ∈ ys := (_L3.mp hx).resolve_left (Ne.symm hy)
    obtain ⟨pre, suf, hys, h0⟩ := ih hxs
    refine ⟨y :: pre, suf, by rw [hys]; simp [_L0], ?_⟩
    simp [Ne.symm hy, h0]
private lemma _d231 {A : Finset ℕ} {s : List ℕ} {y : ℕ}
 (hg : GoodA A s) (hyA : y ∈ A) :
 GoodA (A \ {y}) (s.filter (fun z => decide (z ∉ ({y} : Finset ℕ)))) := by
 refine ⟨fun z hz => ?_, fun σ hnd h0 => ?_⟩
 · simp only [_L37, decide_eq_true_eq, _L1, _L17] at hz ⊢
   exact ⟨hg.1 z hz.1, hz.2⟩
 · have hyσ : y ∉ σ := fun hc => (_L1.mp ((h0 y).mp hc)).2 (by simp)
   have h2 := hg.2 (y :: σ) (_L16.mpr ⟨hyσ, hnd⟩) (fun z => by
    rw [_L3, h0]
    simp only [_L1, _L17]
    constructor
    · rintro (rfl | ⟨hzA, _⟩) <;> assumption
    · intro hzA
      by_cases hzy : z = y
      · left; exact hzy
      · right; exact ⟨hzA, hzy⟩)
   exact _d12 (List.Sublist.trans (_L136 y σ) h2)
    (fun z hz => by
     have h1 := (_L1.mp ((h0 z).mp hz)).2; simp only [_L17] at h1; simp only [decide_eq_true_eq, _L17]
     exact h1)
private lemma _d232 {A : Finset ℕ} {s : List ℕ}
 (hA : A.card = 7) (hg : GoodA A s) (h79 : s.length ≤ 38) :
 ∀ x ∈ A, 3 ≤ s.count x := by
 intro x hxA
 by_contra! hlt
 have h1 : 1 ≤ s.count x := by
  have hk1 := _d4 (by omega : 1 ≤ A.card) le_rfl (_d3.mp hg.2)
  have h82 := (hk1 [x] (_L22 x) rfl (by simp [hxA])).mem _L12
  exact _L13.mpr h82
 rcases Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le hlt (le_refl 3)) with hle2
 have h54 : s.count x ≠ 1 := by
  intro hc1
  obtain ⟨S₁, S₂, h61, hx1⟩ := split_first_mem (_L13.mp (by omega : 0 < s.count x))
  have hx2 : x ∉ S₂ := by
   have hc := congrArg (List.count x) h61; simp only [_L2, _L115, hc1] at hc
   exact _L9.mp (by omega)
  have h43 : GoodA (A \ {x}) (S₂.filter (fun z => decide (z ∉ ({x} : Finset ℕ)))) := by
   have hg' : GoodA A (S₁ ++ ([x] ++ S₂)) := by simpa [h61, _L0] using hg
   have hr := _d202 (A := A) (pre := S₁) (mid := [x] ++ S₂) (p := [x])
    hg' (_L22 x) (by simp [hxA]) (by simpa [_L6] using hx1)
   simpa [_L18] using hr
  have h57 : GoodA (A \ {x}) (S₁.filter (fun z => decide (z ∉ ({x} : Finset ℕ)))) := by
   have hg' : GoodA A ((S₁ ++ [x]) ++ S₂) := by simpa [h61, _L0] using hg
   have hl := _d203 (A := A) (mid := S₁ ++ [x]) (suf := S₂) (q := [x])
    hg' (_L22 x) (by simp [hxA]) (by simpa [_L6] using hx2)
   simpa [_L18] using hl
  have h41 : (A \ {x}).card = 6 := by rw [_L60, _L10 hxA, hA]
  have h74 := m6_lb h43 h41; have h73 := m6_lb h57 h41
  have h59 : (S₂.filter (fun z => decide (z ∉ ({x} : Finset ℕ)))).length ≤ S₂.length :=
   _L96 _ _
  have h58 : (S₁.filter (fun z => decide (z ∉ ({x} : Finset ℕ)))).length ≤ S₁.length :=
   _L96 _ _
  have h42 : s.length = S₁.length + 1 + S₂.length := by rw [h61]; simp only [_L5, _L15]
  omega
 have hc2 : s.count x = 2 := by omega
 obtain ⟨S₁, rest₁, h44, hx1⟩ := split_first_mem (_L13.mp (by omega : 0 < s.count x))
 have h18 : rest₁.count x = 1 := by
  have := congrArg (List.count x) h44
  have h46 : ([x] : List ℕ).count x = 1 := by simp
  have h70 : S₁.count x = 0 := _L9.mpr hx1; rw [_L2, _L2, h46, h70] at this; omega
 obtain ⟨S₂, S₃, h12, hx2⟩ :=
  split_first_mem (_L13.mp (by omega : 0 < rest₁.count x))
 have hx3 : x ∉ S₃ := by
  have := congrArg (List.count x) h12
  have h46 : ([x] : List ℕ).count x = 1 := by simp
  have h71 : S₂.count x = 0 := _L9.mpr hx2; rw [_L2, _L2, h46, h71] at this
  exact _L9.mp (by omega)
 have h61 : s = S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ := by rw [h44, h12]; simp [_L0]
 have h41 : (A \ {x}).card = 6 := by rw [_L60, _L10 hxA, hA]
 have h43 : GoodA (A \ {x}) (S₂ ++ S₃) := by
  have hg' : GoodA A (S₁ ++ ([x] ++ S₂ ++ [x] ++ S₃)) := by simpa [h61, _L0] using hg
  have hr := _d202 (A := A) (pre := S₁) (mid := [x] ++ S₂ ++ [x] ++ S₃) (p := [x])
   hg' (_L22 x) (by simp [hxA]) (by simpa [_L6] using hx1)
  have h64 : ([x] : List ℕ).toFinset = {x} := by ext z; simp
  rw [h64] at hr
  have hf2 : S₂.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₂ :=
   _L63.mpr (fun z hz => by simp; exact fun he => hx2 (he ▸ hz))
  have hf3 : S₃.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₃ :=
   _L63.mpr (fun z hz => by simp; exact fun he => hx3 (he ▸ hz))
  have h78 : (([x] ++ S₂ ++ [x] ++ S₃).filter (fun z => decide (z ∉ ({x} : Finset ℕ)))) = S₂ ++ S₃ := by
   simp only [_L18, _L0, hf2, hf3]
   have hfx : ([x] : List ℕ).filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = [] := by simp
   rw [hfx]; simp
  rw [h78] at hr
  exact hr
 have h57 : GoodA (A \ {x}) (S₁ ++ S₂) := by
  have hg' : GoodA A ((S₁ ++ [x] ++ S₂ ++ [x]) ++ S₃) := by simpa [h61, _L0] using hg
  have hl := _d203 (A := A) (mid := S₁ ++ [x] ++ S₂ ++ [x]) (suf := S₃) (q := [x])
   hg' (_L22 x) (by simp [hxA]) (by simpa [_L6] using hx3)
  have h64 : ([x] : List ℕ).toFinset = {x} := by ext z; simp
  rw [h64] at hl
  have hf1 : S₁.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₁ :=
   _L63.mpr (fun z hz => by simp; exact fun he => hx1 (he ▸ hz))
  have hf2 : S₂.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₂ :=
   _L63.mpr (fun z hz => by simp; exact fun he => hx2 (he ▸ hz))
  have h78 : ((S₁ ++ [x] ++ S₂ ++ [x]).filter (fun z => decide (z ∉ ({x} : Finset ℕ)))) = S₁ ++ S₂ := by
   simp only [_L18, _L0, hf1, hf2]
   have hfx : ([x] : List ℕ).filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = [] := by simp
   rw [hfx]; simp
  rw [h78] at hl
  exact hl
 have h74 := m6_lb h43 h41; have h73 := m6_lb h57 h41
 have h42 : s.length = S₁.length + S₂.length + S₃.length + 2 := by rw [h61]; simp only [_L5, _L15]; omega
 simp only [_L5] at h74 h73
 have h29 : S₁.length ≤ 8 := by omega
 have h30 : S₃.length ≤ 8 := by omega
 have h0 : ∀ y ∈ A.erase x, S₁.count y + S₃.count y ≤ 10 := by
  intro y hy
  rcases _L4.mp hy with ⟨hyx, hyA⟩
  have hgy := _d231 hg hyA
  have h31 : (A \ {y}).card = 6 := by rw [_L60, _L10 hyA, hA]
  have h81 := m6_lb hgy h31; have h75 := _d18 s ({y} : Finset ℕ); rw [_L165] at h75
  have h21 : s.count y ≤ 10 := by omega
  have h83 : S₁.count y + S₃.count y ≤ s.count y := by rw [h61]; simp only [_L2]; omega
  omega
 let B := A.erase x; have h36 : B.card = 6 := _L10 hxA ▸ hA ▸ rfl
 have h32 : ∀ B₁ B₂ : Finset ℕ, B₁ ⊆ B → B₂ ⊆ B → Disjoint B₁ B₂ → B₁ ∪ B₂ = B →
  B₁.card = 3 → B₂.card = 3 →
  ∑ z ∈ B₁, S₁.count z ≤ 6 → ∑ z ∈ B₂, S₃.count z ≤ 6 → False := by
  intro B₁ B₂ hB1 hB2 h56 hun hB1c hB2c h62 h63
  have h76 : ∃ Z₁ : List ℕ, Z₁.Nodup ∧ (∀ z, z ∈ Z₁ ↔ z ∈ B₁) ∧ ¬ Z₁.Sublist S₁ := by
   by_contra! hall1
   have hg1 : GoodA B₁ (S₁.filter (fun z => decide (z ∈ B₁))) := by
    refine ⟨fun z hz => by simp at hz; exact hz.2, fun σ hnd h82 => ?_⟩
    exact _d12 (hall1 σ hnd h82) (fun z hz => decide_eq_true ((h82 z).mp hz))
   have hm3 := m3_lb hg1 hB1c; rw [_d201 S₁ B₁] at hm3; omega
  have h77 : ∃ Z₂ : List ℕ, Z₂.Nodup ∧ (∀ z, z ∈ Z₂ ↔ z ∈ B₂) ∧ ¬ Z₂.Sublist S₃ := by
   by_contra! hall2
   have hg2 : GoodA B₂ (S₃.filter (fun z => decide (z ∈ B₂))) := by
    refine ⟨fun z hz => by simp at hz; exact hz.2, fun σ hnd h82 => ?_⟩
    exact _d12 (hall2 σ hnd h82) (fun z hz => decide_eq_true ((h82 z).mp hz))
   have hm3 := m3_lb hg2 hB2c; rw [_d201 S₃ B₂] at hm3; omega
  rcases h76 with ⟨Z₁, h52, h37, h38⟩
  rcases h77 with ⟨Z₂, h53, h39, h40⟩
  have h90 : x ∉ Z₁ := fun hc => (_L4.mp (hB1 ((h37 x).mp hc))).1 rfl
  have h91 : x ∉ Z₂ := fun hc => (_L4.mp (hB2 ((h39 x).mp hc))).1 rfl
  have h17 : (Z₁ ++ [x] ++ Z₂).Nodup := by
   rw [_L29]
   refine ⟨?_, h53, fun a ha b hb he => ?_⟩
   · rw [_L29]
     exact ⟨h52, _L22 x, fun a ha b hb he => by
      simp at hb; subst hb; subst he; exact h90 ha⟩
   · subst he
     simp only [_L8, _L11] at ha
     rcases ha with ha | rfl
     · exact _L109.mp h56 ((h37 a).mp ha) ((h39 a).mp hb)
     · exact h91 hb
  have h11 : ∀ z, z ∈ Z₁ ++ [x] ++ Z₂ ↔ z ∈ A := by
   intro z; simp only [_L8, _L11, h37, h39]
   constructor
   · rintro ((hz | rfl) | hz)
     · exact _L21 (hB1 hz)
     · exact hxA
     · exact _L21 (hB2 hz)
   · intro hzA
     by_cases hzx : z = x
     · left; right; exact hzx
     · have hzB : z ∈ B := _L4.mpr ⟨hzx, hzA⟩
       rw [← hun, _L129] at hzB
       rcases hzB with hz1 | hz2
       · left; left; exact hz1
       · right; exact hz2
  have h85 := hg.2 (Z₁ ++ [x] ++ Z₂) h17 h11
  have hsub' : (Z₁ ++ ([x] ++ Z₂)).Sublist ((S₁ ++ [x]) ++ (S₂ ++ [x] ++ S₃)) := by simpa [h61, _L0] using h85
  have h16 : ¬ Z₁.Sublist (S₁ ++ [x]) :=
   fun h => h38 (_d195 h h90)
  have h1' : ([x] ++ Z₂).Sublist (S₂ ++ ([x] ++ S₃)) := by simpa [_L0] using _d15 hsub' h16
  have h2' : Z₂.Sublist ([x] ++ S₃) :=
   _d15 h1' (by simpa [_L6] using hx2)
  exact h40 (sublist_of_sublist_cons_of_not_mem h2' h91)
 have h4 : ∑ z ∈ B, S₁.count z ≤ 8 := by
  have := _d18 S₁ B; omega
 have h5 : ∑ z ∈ B, S₃.count z ≤ 8 := by
  have := _d18 S₃ B; omega
 obtain ⟨B₁, h34, h23, h24⟩ :=
  _d230 B (fun z => S₁.count z) 3 (by omega)
 have h19 : ∑ z ∈ B₁, S₁.count z ≤ 4 := by rw [h36] at h24; omega
 let B₂ := B \ B₁; have h35 : B₂ ⊆ B := _L52; have h33 : Disjoint B₁ B₂ := disjoint_sdiff_self_right; have h66 : B₁ ∪ B₂ = B := _L167 h34
 have h27 : B₂.card = 3 := by rw [_L33 h34, h36, h23]
 by_cases h49 : ∑ z ∈ B₂, S₃.count z ≤ 6
 · exact h32 B₁ B₂ h34 h35 h33 h66 h23 h27 (by omega) h49
 · have h9 : 7 ≤ ∑ z ∈ B₂, S₃.count z := by omega
   have h15 : ∑ z ∈ B, S₃.count z = ∑ z ∈ B₁, S₃.count z + ∑ z ∈ B₂, S₃.count z := by rw [← _L116 h33, h66]
   have h8 : ∑ z ∈ B₁, S₃.count z ≤ 1 := by omega
   by_cases h48 : ∑ z ∈ B₂, S₁.count z ≤ 6
   · exact h32 B₂ B₁ h35 h34 h33.symm (Finset.union_comm B₁ B₂ ▸ h66)
      h27 h23 h48 (by omega)
   · have h7 : 7 ≤ ∑ z ∈ B₂, S₁.count z := by omega
     have h14 : ∑ z ∈ B, S₁.count z = ∑ z ∈ B₁, S₁.count z + ∑ z ∈ B₂, S₁.count z := by rw [← _L116 h33, h66]
     have h6 : ∑ z ∈ B₁, S₁.count z ≤ 1 := by omega
     have h72 : ∃ z ∈ B₁, S₁.count z = 0 ∧ S₃.count z = 0 := by
      by_contra! hall
      have h20 : 3 ≤ ∑ z ∈ B₁, (S₁.count z + S₃.count z) := by
       calc 3 = ∑ _z ∈ B₁, 1 := by simp [h23]
         _ ≤ ∑ z ∈ B₁, (S₁.count z + S₃.count z) := _L35 fun z hz => by
             have := hall z hz
             by_cases hz1 : S₁.count z = 0 <;> [have := this hz1; skip] <;> omega
      rw [_L149] at h20
      omega
     rcases h72 with ⟨z, h92, hz1, hz3⟩
     have h65 : ∃ u ∈ B₂, S₁.count u ≤ 5 ∧ 2 ≤ S₃.count u := by
      by_contra! hall
      let H := B₂.filter (fun u => 6 ≤ S₁.count u)
      have h51 : H ⊆ B₂ := _L90 _ _
      have hH6 : 6 * H.card ≤ ∑ u ∈ B₂, S₁.count u := by
       calc 6 * H.card = ∑ _u ∈ H, 6 := by simp [mul_comm]
         _ ≤ ∑ u ∈ H, S₁.count u := _L35 fun u hu => (_L20.mp hu).2
         _ ≤ ∑ u ∈ B₂, S₁.count u := _L168 h51
      have h50 : H.card ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp h50 with hH0 | hH1
      · have h26 : ∑ u ∈ B₂, S₃.count u ≤ 3 := by
         calc ∑ u ∈ B₂, S₃.count u ≤ ∑ _u ∈ B₂, 1 := _L35 fun u hu => by
               have h60 : ¬ 6 ≤ S₁.count u := fun hc => by
                 have huH : u ∈ H := _L20.mpr ⟨hu, hc⟩; rw [_L157.mp hH0] at huH; exact Finset.notMem_empty u huH
               have h80 := hall u hu (by omega)
               omega
           _ = 3 := by simp [h27]
        omega
      · obtain ⟨u₀, h87⟩ := Finset.card_eq_one.mp hH1
        have hu₀H' : u₀ ∈ H := by rw [h87]; simp
        have h67 : u₀ ∈ B₂ := (_L20.mp hu₀H').1; have h69 : 6 ≤ S₁.count u₀ := (_L20.mp hu₀H').2
        have h13 : ∑ u ∈ B₂.erase u₀, S₃.count u ≤ 2 := by
         have h55 : (B₂.erase u₀).card = 2 := by rw [_L10 h67, h27]
         calc ∑ u ∈ B₂.erase u₀, S₃.count u ≤ ∑ _u ∈ B₂.erase u₀, 1 := by
               refine _L35 fun u hu => ?_
               rcases _L4.mp hu with ⟨hne, h86⟩
               have h60 : ¬ 6 ≤ S₁.count u := fun hc => by
                 have : u ∈ H := _L20.mpr ⟨h86, hc⟩; rw [h87, _L17] at this; exact hne this
               have h80 := hall u h86 (by omega)
               omega
           _ = 2 := by simp [h55]
        have h84 := _L44 B₂ (fun u => S₃.count u) h67
        have h68 : 5 ≤ S₃.count u₀ := by omega
        have h10 := h0 u₀ (h35 h67); omega
     rcases h65 with ⟨u, h86, hu1, hu3⟩
     let B₁' := insert u (B₁.erase z); let B₂' := insert z (B₂.erase u)
     have h45 : u ∉ B₁.erase z := fun hc =>
      _L150.mp h33 h86 (_L21 hc)
     have h47 : z ∉ B₂.erase u := fun hc =>
      _L109.mp h33 h92 (_L21 hc)
     have h22 : B₁' ⊆ B := by
      intro w hw; simp only [B₁', _L26] at hw
      rcases hw with rfl | hw
      · exact h35 h86
      · exact h34 (_L21 hw)
     have h25 : B₂' ⊆ B := by
      intro w hw; simp only [B₂', _L26] at hw
      rcases hw with rfl | hw
      · exact h34 h92
      · exact h35 (_L21 hw)
     have hdisj' : Disjoint B₁' B₂' := by
      rw [_L109]
      intro w hw1 hw2; simp only [B₁', _L26, _L4] at hw1; simp only [B₂', _L26, _L4] at hw2
      rcases hw1 with rfl | ⟨hwz, h88⟩ <;> rcases hw2 with rfl | ⟨hwu, h89⟩
      · exact _L109.mp h33 h92 h86
      · exact hwu rfl
      · exact hwz rfl
      · exact _L109.mp h33 h88 h89
     have hun' : B₁' ∪ B₂' = B := by
      apply _L87 (_L130 h22 h25)
      rw [_L131 hdisj']
      have hc1 : B₁'.card = 3 := by rw [_L72 h45, _L10 h92, h23]
      have hc2 : B₂'.card = 3 := by rw [_L72 h47, _L10 h86, h27]
      omega
     have hc1' : B₁'.card = 3 := by rw [_L72 h45, _L10 h92, h23]
     have hc2' : B₂'.card = 3 := by rw [_L72 h47, _L10 h86, h27]
     have hsum1' : ∑ w ∈ B₁', S₁.count w ≤ 6 := by
      rw [_L95 h45]
      have hsp := _L44 B₁ (fun w => S₁.count w) h92
      omega
     have hsum3' : ∑ w ∈ B₂', S₃.count w ≤ 6 := by
      rw [_L95 h47]
      have hsp := _L44 B₂ (fun w => S₃.count w) h86
      omega
     exact h32 B₁' B₂' h22 h25 hdisj' hun' hc1' hc2' hsum1' hsum3'
private lemma _d233
 {S₁ S₂ S₃ S₄ Z₁ Z₂ : List ℕ} {x : ℕ}
 (hx3 : x ∉ S₃) (hx4 : x ∉ S₄)
 (h19 : x ∉ Z₁) (_hxZ2 : x ∉ Z₂)
 (h12 : ¬ Z₁.Sublist (S₁ ++ S₂)) (h4 : ¬ Z₂.Sublist S₄) :
 ¬ (Z₁ ++ [x] ++ Z₂).Sublist (S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x] ++ S₄) := by
 intro h18
 have hsub' : ((Z₁ ++ [x]) ++ Z₂).Sublist (((S₁ ++ [x] ++ S₂ ++ [x]) ++ S₃) ++ ([x] ++ S₄)) := by simpa [_L0] using h18
 rw [_L40] at hsub'
 rcases hsub' with ⟨p₁, p₂, h15, h16, h17⟩
 by_cases hle : p₁.length ≤ Z₁.length
 · have h13 := congrArg (List.drop Z₁.length) h15
   have h9 : List.drop Z₁.length ((Z₁ ++ [x]) ++ Z₂) = [x] ++ Z₂ := by rw [_L155 (by simp), List.drop_left' (by simp)]
   rw [h9, List.drop_append, _L154 hle, _L23] at h13
   have h5 : ([x] ++ Z₂).Sublist p₂ := h13 ▸ List.drop_sublist (Z₁.length - p₁.length) p₂
   have h2 : (x :: Z₂).Sublist (x :: S₄) := by simpa using h5.trans h17
   cases h2 with
   | cons _ h => exact hx4 (h.mem _L12)
   | cons_cons _ h => exact h4 h
 · have hge : Z₁.length + 1 ≤ p₁.length := by omega
   have h14 := congrArg (List.take (Z₁.length + 1)) h15
   have h10 : List.take (Z₁.length + 1) ((Z₁ ++ [x]) ++ Z₂) = Z₁ ++ [x] :=
    List.take_left' (by simp)
   rw [h10, _L88 hge] at h14
   have h3 : (Z₁ ++ [x]).Sublist p₁ := h14 ▸ _L118 _ _; have h8 : (Z₁ ++ [x]).Sublist ((S₁ ++ [x] ++ S₂ ++ [x]) ++ S₃) := h3.trans h16
   have h7 : Z₁.Sublist ((S₁ ++ [x] ++ S₂) ++ [x]) :=
    _d16 h8 (by simpa [_L6] using hx3)
   have h11 : Z₁.Sublist (S₁ ++ [x] ++ S₂) :=
    _d195 h7 h19
   have h6 : Z₁.Sublist (S₁ ++ S₂) := by
    have hf := _d12 (P := fun z => decide (z ≠ x)) h11
     (fun z hz => decide_eq_true (fun he => h19 (he ▸ hz)))
    have h0 : ((S₁ ++ [x] ++ S₂).filter (fun z => decide (z ≠ x))).Sublist (S₁ ++ S₂) := by
     simp only [_L18]
     have hfx : ([x] : List ℕ).filter (fun z => decide (z ≠ x)) = [] := by simp
     rw [hfx, _L25]
     exact _L107.append _L107
    exact hf.trans h0
   exact h12 h6
private lemma _d234 {A : Finset ℕ} {S₁ S₂ S₃ S₄ : List ℕ} {x : ℕ}
 (hA : A.card = 7) (hxA : x ∈ A)
 (hg : GoodA A (S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x] ++ S₄))
 (h176 : (S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x] ++ S₄).length ≤ 38)
 (hx1 : x ∉ S₁) (hx2 : x ∉ S₂) (hx3 : x ∉ S₃) (hx4 : x ∉ S₄)
 (h12 : (S₁ ++ S₂).length ≤ 17) : False := by
 let B := A.erase x
 have h82 : B.card = 6 := by rw [_L10 hxA, hA]
 have h49 : S₄.length ≤ 7 := by
  have hg' : GoodA A ((S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x]) ++ S₄) := by simpa [_L0] using hg
  have hl := _d203 (A := A) (mid := S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x]) (suf := S₄)
   (q := [x]) hg' (_L22 x) (by simp [hxA])
   (by simpa [_L6] using hx4)
  have h156 : ([x] : List ℕ).toFinset = {x} := by ext z; simp
  rw [h156] at hl
  have h175 : ((S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x]).filter
   (fun z => decide (z ∉ ({x} : Finset ℕ)))) = S₁ ++ S₂ ++ S₃ := by
   have hf1 : S₁.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₁ :=
    _L63.mpr (fun z hz => by simp; exact fun he => hx1 (he ▸ hz))
   have hf2 : S₂.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₂ :=
    _L63.mpr (fun z hz => by simp; exact fun he => hx2 (he ▸ hz))
   have hf3 : S₃.filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = S₃ :=
    _L63.mpr (fun z hz => by simp; exact fun he => hx3 (he ▸ hz))
   have hfx : ([x] : List ℕ).filter (fun z => decide (z ∉ ({x} : Finset ℕ))) = [] := by simp
   simp only [_L18, _L0, hf1, hf2, hf3, hfx]
   simp
  rw [h175] at hl
  have hm6 := m6_lb hl (by rw [_L60]; exact h82)
  simp only [_L5, _L15] at h176 hm6
  omega
 have h10 : S₁.length + S₂.length + S₃.length + S₄.length + 3 ≤ 38 := by
  simp only [_L5, _L15] at h176
  omega
 let c₁₂ : ℕ → ℕ := fun z => (S₁ ++ S₂).count z
 let c₄ : ℕ → ℕ := fun z => S₄.count z
 have h37 : ∑ z ∈ B, c₁₂ z ≤ (S₁ ++ S₂).length := by
  have := _d18 (S₁ ++ S₂) B; dsimp only [c₁₂]; omega
 have h68 : ∑ z ∈ B, c₄ z ≤ S₄.length := by
  have := _d18 S₄ B; dsimp only [c₄]; omega
 have h60 : ∀ B₁ ⊆ B, B₁.card = 4 → ∑ z ∈ B₁, c₁₂ z ≤ 11 →
  ∃ Z₁ : List ℕ, Z₁.Nodup ∧ (∀ z, z ∈ Z₁ ↔ z ∈ B₁) ∧ ¬ Z₁.Sublist (S₁ ++ S₂) := by
  intro B₁ hB1 h164 hsum
  by_contra! hall
  have hg1 : GoodA B₁ ((S₁ ++ S₂).filter (fun z => decide (z ∈ B₁))) := by
   refine ⟨fun z hz => ?_, fun σ hnd h178 => ?_⟩
   · simp only [_L37, decide_eq_true_eq] at hz; exact hz.2
   · exact _d12 (hall σ hnd h178) (fun z hz => decide_eq_true ((h178 z).mp hz))
  have hm4 := m4_lb hg1 h164; rw [_d201 (S₁ ++ S₂) B₁] at hm4; dsimp only [c₁₂] at hsum; omega
 have h16 : ∀ B₁' ⊆ B, B₁'.card = 3 → ∑ z ∈ B₁', c₁₂ z ≤ 6 →
  ∃ Z₁' : List ℕ, Z₁'.Nodup ∧ (∀ z, z ∈ Z₁' ↔ z ∈ B₁') ∧ ¬ Z₁'.Sublist (S₁ ++ S₂) := by
  intro B₁' hB1' h138 hsum
  by_contra! hall
  have hg1 : GoodA B₁' ((S₁ ++ S₂).filter (fun z => decide (z ∈ B₁'))) := by
   refine ⟨fun z hz => ?_, fun σ hnd h178 => ?_⟩
   · simp only [_L37, decide_eq_true_eq] at hz; exact hz.2
   · exact _d12 (hall σ hnd h178) (fun z hz => decide_eq_true ((h178 z).mp hz))
  have hm3 := m3_lb hg1 h138; rw [_d201 (S₁ ++ S₂) B₁'] at hm3; dsimp only [c₁₂] at hsum; omega
 have h6 : ∀ u ∈ B, ∀ v ∈ B, u ≠ v → (c₄ u = 0 ∨ (c₄ u ≤ 1 ∧ c₄ v ≤ 1)) →
  ∃ Z₂ : List ℕ, Z₂.Nodup ∧ (∀ z, z ∈ Z₂ ↔ z ∈ ({u, v} : Finset ℕ)) ∧ ¬ Z₂.Sublist S₄ := by
  intro u _ v _ huv hor
  rcases hor with hu0 | ⟨hu1, hv1⟩
  · refine ⟨[u, v], by simp [huv], by intro z; simp, fun h => ?_⟩
    have : u ∈ S₄ := h.mem _L12; have := _L13.mpr this; dsimp only [c₄] at hu0; omega
  · by_cases h1 : [u, v].Sublist S₄
    · have h2 : ¬ [v, u].Sublist S₄ := fun hc =>
       _d218 huv hu1 hv1 ⟨h1, hc⟩
      exact ⟨[v, u], by simp [huv.symm], by intro z; simp [or_comm], h2⟩
    · exact ⟨[u, v], by simp [huv], by intro z; simp, h1⟩
 have h120 : ∀ B₁ ⊆ B, B₁.card = 4 →
  (∃ u ∈ B \ B₁, ∃ v ∈ B \ B₁, u ≠ v ∧ (c₄ u = 0 ∨ (c₄ u ≤ 1 ∧ c₄ v ≤ 1))) →
  12 ≤ ∑ z ∈ B₁, c₁₂ z := by
  intro B₁ hB1 h164 ⟨u, hu, v, hv, huv, hor⟩
  by_contra! hle11
  obtain ⟨Z₁, h140, h86, h87⟩ := h60 B₁ hB1 h164 (by omega)
  obtain ⟨Z₂, h141, h88, h89⟩ :=
   h6 u (_L52 hu) v (_L52 hv) huv hor
  have h143 : Disjoint B₁ ({u, v} : Finset ℕ) := by
   rw [_L150]
   intro w hw; simp at hw; rcases hw with rfl | rfl <;>
    exact (_L1.mp (by assumption)).2
  have hun : B₁ ∪ {u, v} = B := by
   apply _L87
   · refine _L130 hB1 ?_
     intro w hw; simp at hw
     rcases hw with rfl | rfl <;> exact _L52 (by assumption)
   · rw [_L131 h143, h164, _L30 huv, h82]
  have h198 : x ∉ Z₁ := fun hc => (_L4.mp (hB1 ((h86 x).mp hc))).1 rfl
  have h199 : x ∉ Z₂ := fun hc => by
   have := (h88 x).mp hc; simp at this
   rcases this with rfl | rfl
   · exact (_L4.mp (_L52 hu)).1 rfl
   · exact (_L4.mp (_L52 hv)).1 rfl
  have h36 : (Z₁ ++ [x] ++ Z₂).Nodup := by
   rw [_L29]
   refine ⟨by rw [_L29]; exact ⟨h140, _L22 x,
    fun a ha b hb he => by simp at hb; subst hb; subst he; exact h198 ha⟩, h141,
    fun a ha b hb he => by
     subst he; simp only [_L8, _L11] at ha
     rcases ha with ha | rfl
     · exact _L109.mp h143 ((h86 a).mp ha) ((h88 a).mp hb)
     · exact h199 hb⟩
  have h19 : ∀ z, z ∈ Z₁ ++ [x] ++ Z₂ ↔ z ∈ A := by
   intro z; simp only [_L8, _L11, h86, h88]
   constructor
   · rintro ((hz | rfl) | hz)
     · exact _L21 (hB1 hz)
     · exact hxA
     · simp at hz; rcases hz with rfl | rfl <;>
        exact _L21 (_L52 (by assumption))
   · intro hzA
     by_cases hzx : z = x
     · left; right; exact hzx
     · have hzB : z ∈ B := _L4.mpr ⟨hzx, hzA⟩
       rw [← hun, _L129] at hzB
       tauto
  have h191 := hg.2 (Z₁ ++ [x] ++ Z₂) h36 h19
  have h179 := _d233 (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄)
   hx3 hx4 h198 h199 h87 h89
  exact h179 h191
 have h121 : ∀ z ∈ B, ∀ B₁' ⊆ B.erase z, B₁'.card = 3 →
  (∃ u ∈ (B.erase z) \ B₁', ∃ v ∈ (B.erase z) \ B₁', u ≠ v ∧
   (c₄ u = 0 ∨ (c₄ u ≤ 1 ∧ c₄ v ≤ 1))) →
  7 ≤ ∑ w ∈ B₁', c₁₂ w := by
  intro z hzB B₁' hB1' h138 ⟨u, hu, v, hv, huv, hor⟩
  by_contra! hle6
  obtain ⟨Z₁', h140, h86, h87⟩ :=
   h16 B₁' (hB1'.trans (_L97 z B)) h138 (by omega)
  obtain ⟨Z₂, h141, h88, h89⟩ :=
   h6 u (_L21 (_L52 hu))
    v (_L21 (_L52 hv)) huv hor
  let Z₁ := Z₁' ++ [z]
  have hz_nZ1' : z ∉ B₁' := fun hc => (_L4.mp (hB1' hc)).1 rfl
  have hzZ1' : z ∉ Z₁' := fun hc => hz_nZ1' ((h86 z).mp hc)
  have hZ1nd' : Z₁.Nodup := by
   rw [_L29]
   exact ⟨h140, _L22 z, fun a ha b hb he => by
    simp at hb; subst hb; subst he; exact hzZ1' ha⟩
  have hZ1not' : ¬ Z₁.Sublist (S₁ ++ S₂) := fun h =>
   h87 ((_L75 Z₁' [z]).trans h)
  have h198 : x ∉ Z₁ := by
   intro hc; simp only [Z₁, _L8, _L11, h86] at hc
   rcases hc with hx' | rfl
   · exact (_L4.mp (_L21 (hB1' hx'))).1 rfl
   · exact (_L4.mp hzB).1 rfl
  have h199 : x ∉ Z₂ := fun hc => by
   have := (h88 x).mp hc; simp at this
   rcases this with rfl | rfl
   · exact (_L4.mp (_L21 (_L52 hu))).1 rfl
   · exact (_L4.mp (_L21 (_L52 hv))).1 rfl
  have h24 : Disjoint (insert z B₁') ({u, v} : Finset ℕ) := by
   rw [_L150]
   intro w hw; simp at hw; rcases hw with rfl | rfl
   · simp only [_L26, _L1, _L4] at hu ⊢
     rintro (rfl | hc)
     · exact hu.1.1 rfl
     · exact hu.2 hc
   · simp only [_L26, _L1, _L4] at hv ⊢
     rintro (rfl | hc)
     · exact hv.1.1 rfl
     · exact hv.2 hc
  have hun : insert z B₁' ∪ {u, v} = B := by
   apply _L87
   · refine _L130 (Finset.insert_subset_iff.mpr ⟨hzB, hB1'.trans (_L97 z B)⟩) ?_
     intro w hw; simp at hw; rcases hw with rfl | rfl <;>
      exact _L21 (_L52 (by assumption))
   · rw [_L131 h24, _L72 hz_nZ1',
      h138, _L30 huv, h82]
  have h36 : (Z₁ ++ [x] ++ Z₂).Nodup := by
   rw [_L29]
   refine ⟨by rw [_L29]; exact ⟨hZ1nd', _L22 x,
    fun a ha b hb he => by simp at hb; subst hb; subst he; exact h198 ha⟩, h141,
    fun a ha b hb he => by
     subst he; simp only [_L8, _L11] at ha
     rcases ha with ha | rfl
     · have h90 : a ∈ insert z B₁' := by
        simp only [Z₁, _L8, _L11, h86] at ha
        rcases ha with ha' | rfl
        · exact Finset.mem_insert_of_mem ha'
        · exact Finset.mem_insert_self _ _
       exact _L109.mp h24 h90 ((h88 a).mp hb)
     · exact h199 hb⟩
  have h19 : ∀ w, w ∈ Z₁ ++ [x] ++ Z₂ ↔ w ∈ A := by
   intro w; simp only [Z₁, _L8, _L11, h86, h88]
   constructor
   · rintro (((hw | rfl) | rfl) | hw)
     · exact _L21 (_L21 (hB1' hw))
     · exact _L21 hzB
     · exact hxA
     · simp at hw; rcases hw with rfl | rfl <;>
        exact _L21 (_L21 (_L52 (by assumption)))
   · intro hwA
     by_cases hwx : w = x
     · left; right; exact hwx
     · have hwB : w ∈ B := _L4.mpr ⟨hwx, hwA⟩
       rw [← hun, _L129, _L26] at hwB
       tauto
  have h191 := hg.2 (Z₁ ++ [x] ++ Z₂) h36 h19
  have h179 := _d233 (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄)
   hx3 hx4 h198 h199 hZ1not' h89
  exact h179 h191
 have h31 : 10 ≤ (S₁ ++ S₂).length → ∀ y ∈ B, 1 ≤ c₁₂ y := by
  intro h104 y hyB
  by_contra! hc0
  have h40 : y ∉ S₁ ++ S₂ := _L9.mp (by dsimp only [c₁₂] at hc0; omega)
  have h75 : y ∉ S₁ := fun hc => h40 (_L65 _ hc)
  have h76 : y ∉ S₂ := fun hc => h40 (_L76 _ hc)
  have hyx : y ≠ x := (_L4.mp hyB).1; have hyA : y ∈ A := _L21 hyB
  have hg' : GoodA A ((S₁ ++ [x] ++ S₂) ++ ([x] ++ S₃ ++ [x] ++ S₄)) := by simpa [_L0] using hg
  have hr := _d202 (A := A) (pre := S₁ ++ [x] ++ S₂) (mid := [x] ++ S₃ ++ [x] ++ S₄)
   (p := [y]) hg' (_L22 y) (by simp [hyA])
   (by simpa [_L6, hyx] using h40)
  have h157 : ([y] : List ℕ).toFinset = {y} := by ext z; simp
  rw [h157] at hr
  have hm6 := m6_lb hr (by rw [_L60, _L10 hyA, hA])
  have h105 : (([x] ++ S₃ ++ [x] ++ S₄).filter (fun z => decide (z ∉ ({y} : Finset ℕ)))).length ≤
   S₃.length + S₄.length + 2 := by
   have := _L96 (fun z => decide (z ∉ ({y} : Finset ℕ))) ([x] ++ S₃ ++ [x] ++ S₄)
   simp only [_L5, _L15] at this
   omega
  simp only [_L5] at h104
  omega
 have hrule3' : ∀ b ∈ B, ∀ c ∈ B, b ≠ c → 17 ≤ (S₁ ++ S₂).length →
  c₁₂ b ≤ 1 → c₁₂ c ≤ 1 → False := by
  intro b hbB c hcB hbc h17 hcb hcc
  have h27 : ∀ y ∈ B, c₁₂ y ≤ 1 → S₂.count y = 1 ∧ y ∉ S₁ := by
   intro y hyB hy1
   have h135 := h31 (by omega) y hyB
   by_cases hy2 : y ∈ S₂
   · have h74 := _L13.mpr hy2
     have h98 : S₁.count y + S₂.count y = 1 := by dsimp only [c₁₂] at hy1 h135; rw [_L2] at hy1 h135; omega
     exact ⟨by omega, _L9.mp (by omega)⟩
   · exfalso
     have hyx : y ≠ x := (_L4.mp hyB).1; have hyA : y ∈ A := _L21 hyB
     have h63 : ¬ [x, y].Sublist (S₁ ++ [x] ++ S₂) := by
      intro h191
      have h1 : ([x] ++ [y]).Sublist (S₁ ++ ([x] ++ S₂)) := by simpa [_L0] using h191
      have h2 : ([y] : List ℕ).Sublist ([x] ++ S₂) :=
       _d15 h1 (by simpa [_L6] using hx1)
      have h3 : ([y] : List ℕ).Sublist S₂ :=
       sublist_of_sublist_cons_of_not_mem h2 (by simp [hyx.symm])
      exact hy2 (h3.mem _L12)
     have hg' : GoodA A ((S₁ ++ [x] ++ S₂) ++ ([x] ++ S₃ ++ [x] ++ S₄)) := by simpa [_L0] using hg
     have hr := _d202 (A := A) (pre := S₁ ++ [x] ++ S₂) (mid := [x] ++ S₃ ++ [x] ++ S₄)
      (p := [x, y]) hg' (by simp [hyx.symm]) (fun z hz => by
       simp at hz; rcases hz with rfl | rfl <;> assumption) h63
     have h129 : ([x, y] : List ℕ).toFinset = {x, y} := by ext z; simp
     rw [h129] at hr
     have h97 : (A \ ({x, y} : Finset ℕ)).card = 5 := by
      rw [_L33 (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
       _L30 hyx.symm, hA]
     have hm5 := m5_lb hr h97
     have h59 : (([x] ++ S₃ ++ [x] ++ S₄).filter
      (fun z => decide (z ∉ ({x, y} : Finset ℕ)))).length ≤ S₃.length + S₄.length := by
      simp only [_L18, _L0]
      have hfx : ([x] : List ℕ).filter (fun z => decide (z ∉ ({x, y} : Finset ℕ))) = [] := by simp
      rw [hfx]
      have h1 := _L96 (fun z => decide (z ∉ ({x, y} : Finset ℕ))) S₃
      have h2 := _L96 (fun z => decide (z ∉ ({x, y} : Finset ℕ))) S₄
      simp only [_L78, _L5, zero_add]
      omega
     simp only [_L5] at h17
     omega
  rcases h27 b hbB hcb with ⟨h167, h166⟩
  rcases h27 c hcB hcc with ⟨h171, h170⟩
  have h18 : ¬ ([b, c].Sublist S₂ ∧ [c, b].Sublist S₂) :=
   _d218 hbc (by omega) (by omega)
  obtain ⟨Z₁, h140, h86, h15⟩ :
   ∃ Z₁ : List ℕ, Z₁.Nodup ∧ (∀ z, z ∈ Z₁ ↔ z ∈ ({b, c} : Finset ℕ)) ∧ ¬ Z₁.Sublist S₂ := by
   by_cases h1 : [b, c].Sublist S₂
   · exact ⟨[c, b], by simp [hbc.symm], fun z => by simp [or_comm], fun h2 => h18 ⟨h1, h2⟩⟩
   · exact ⟨[b, c], by simp [hbc], fun z => by simp, h1⟩
  have h87 : ¬ Z₁.Sublist (S₁ ++ S₂) := by
   intro h191
   have hf := _d12 (P := fun z => decide (z ∈ ({b, c} : Finset ℕ))) h191
    (fun z hz => decide_eq_true ((h86 z).mp hz))
   have hf1 : S₁.filter (fun z => decide (z ∈ ({b, c} : Finset ℕ))) = [] := by
    rw [List.filter_eq_nil_iff]
    intro z hz; simp only [decide_eq_true_eq, _L26, _L17]; rintro (rfl | rfl) <;> [exact h166 hz; exact h170 hz]
   rw [_L18, hf1, _L23] at hf
   exact h15 (hf.trans _L107)
  let B₄ := B \ {b, c}; have h81 : B₄ ⊆ B := _L52
  have h45 : B₄.card = 4 := by
   rw [_L33 (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption),
    _L30 hbc, h82]
  have h144 : ∃ Z₂ : List ℕ, Z₂.Nodup ∧ (∀ z, z ∈ Z₂ ↔ z ∈ B₄) ∧ ¬ Z₂.Sublist S₄ := by
   by_contra! hall
   have hg4 : GoodA B₄ (S₄.filter (fun z => decide (z ∈ B₄))) := by
    refine ⟨fun z hz => ?_, fun σ hnd h178 => ?_⟩
    · simp only [_L37, decide_eq_true_eq] at hz; exact hz.2
    · exact _d12 (hall σ hnd h178) (fun z hz => decide_eq_true ((h178 z).mp hz))
   have hm4 := m4_lb hg4 h45
   have hfl := _L96 (fun z => decide (z ∈ B₄)) S₄
   omega
  rcases h144 with ⟨Z₂', hZ2nd', hZ2mem', hZ2not'⟩
  have h198 : x ∉ Z₁ := fun hc => by
   have := (h86 x).mp hc; simp at this
   rcases this with rfl | rfl
   · exact (_L4.mp hbB).1 rfl
   · exact (_L4.mp hcB).1 rfl
  have h199 : x ∉ Z₂' := fun hc =>
   (_L4.mp (h81 ((hZ2mem' x).mp hc))).1 rfl
  have h143 : Disjoint ({b, c} : Finset ℕ) B₄ := disjoint_sdiff_self_right
  have hun : ({b, c} : Finset ℕ) ∪ B₄ = B := by
   rw [_L167]
   intro z hz; simp at hz; rcases hz with rfl | rfl <;> assumption
  have h36 : (Z₁ ++ [x] ++ Z₂').Nodup := by
   rw [_L29]
   refine ⟨by rw [_L29]; exact ⟨h140, _L22 x,
    fun a ha b' hb' he => by simp at hb'; subst hb'; subst he; exact h198 ha⟩, hZ2nd',
    fun a ha b' hb' he => by
     subst he; simp only [_L8, _L11] at ha
     rcases ha with ha | rfl
     · exact _L109.mp h143 ((h86 a).mp ha) ((hZ2mem' a).mp hb')
     · exact h199 hb'⟩
  have h19 : ∀ w, w ∈ Z₁ ++ [x] ++ Z₂' ↔ w ∈ A := by
   intro w; simp only [_L8, _L11, h86, hZ2mem']
   constructor
   · rintro ((hw | rfl) | hw)
     · simp at hw; rcases hw with rfl | rfl <;> exact _L21 (by assumption)
     · exact hxA
     · exact _L21 (h81 hw)
   · intro hwA
     by_cases hwx : w = x
     · left; right; exact hwx
     · have hwB : w ∈ B := _L4.mpr ⟨hwx, hwA⟩
       rw [← hun, _L129] at hwB
       tauto
  exact _d233 (S₁ := S₁) (S₂ := S₂) (S₃ := S₃) (S₄ := S₄)
   hx3 hx4 h198 h199 h87 hZ2not' (hg.2 (Z₁ ++ [x] ++ Z₂') h36 h19)
 let H₁ := B.filter (fun z => 2 ≤ c₄ z)
 let L := B \ H₁; have h47 : H₁ ⊆ B := _L90 _ _; have h85 : L ⊆ B := _L52
 have h25 : H₁.card + L.card = 6 := by
  rw [_L33 h47, h82]
  have := _L36 h47; omega
 have h46 : H₁.card ≤ 3 := by
  have h67 : 2 * H₁.card ≤ ∑ z ∈ B, c₄ z := by
   calc 2 * H₁.card = ∑ _z ∈ H₁, 2 := by simp [mul_comm]
     _ ≤ ∑ z ∈ H₁, c₄ z := _L35 fun z hz => (_L20.mp hz).2
     _ ≤ ∑ z ∈ B, c₄ z := _L168 h47
  omega
 have h139 : ∀ y ∈ L, c₄ y ≤ 1 := by
  intro y hy
  rcases _L1.mp hy with ⟨hyB, hyH⟩
  by_contra! hgt
  exact hyH (_L20.mpr ⟨hyB, hgt⟩)
 have h22 : 12 ≤ (S₁ ++ S₂).length := by
  by_contra! hlt
  have h137 : 1 < L.card := by omega
  obtain ⟨u, huL, v, hvL, huv⟩ := _L108.mp h137; let B₁ := B \ {u, v}; have h80 : B₁ ⊆ B := _L52
  have h43 : B₁.card = 4 := by
   rw [_L33 (by intro z hz; simp at hz; rcases hz with rfl | rfl <;> exact h85 (by assumption)),
    _L30 huv, h82]
  have h130 : u ∈ B \ B₁ := _L1.mpr ⟨h85 huL, fun hc => (_L1.mp hc).2 (by simp)⟩
  have h134 : v ∈ B \ B₁ := _L1.mpr ⟨h85 hvL, fun hc => (_L1.mp hc).2 (by simp)⟩
  have h12 := h120 B₁ h80 h43 ⟨u, h130, v, h134, huv, Or.inr ⟨h139 u huL, h139 v hvL⟩⟩; have h70 : ∑ z ∈ B₁, c₁₂ z ≤ ∑ z ∈ B, c₁₂ z := _L168 h80; omega
 have h29 : ∀ y ∈ B, 1 ≤ c₁₂ y := h31 (by omega)
 have h158 : ∀ S : Finset ℕ, 2 ≤ S.card →
  ∃ p ∈ S, ∃ q ∈ S.erase p, ∀ y ∈ (S.erase p).erase q, c₁₂ y ≤ c₁₂ q ∧ c₁₂ q ≤ c₁₂ p := by
  intro S hS
  obtain ⟨p, hpS, h148⟩ := _L128 S c₁₂ (_L56.mp (by omega))
  have hne' : (S.erase p).Nonempty := _L56.mp (by rw [_L10 hpS]; omega)
  obtain ⟨q, hqS, h149⟩ := _L128 (S.erase p) c₁₂ hne'
  exact ⟨p, hpS, q, hqS, fun y hy => ⟨h149 y (_L21 hy), h148 q (_L21 hqS)⟩⟩
 have h181 : ∀ T : Finset ℕ, T.card = 3 → 7 ≤ ∑ y ∈ T, c₁₂ y → ∃ y ∈ T, 3 ≤ c₁₂ y := by
  intro T hTc hTs
  by_contra! hlt
  have : ∑ y ∈ T, c₁₂ y ≤ 6 := by
   calc ∑ y ∈ T, c₁₂ y ≤ ∑ _y ∈ T, 2 := _L35 fun y hy => Nat.lt_succ_iff.mp (hlt y hy)
     _ = 6 := by simp [hTc]
  omega
 rcases (by omega : H₁.card = 0 ∨ H₁.card = 1 ∨ H₁.card = 2 ∨ H₁.card = 3) with hH0 | hH1 | hH2 | hH3
 · obtain ⟨B₁, h80, h43, h44⟩ :=
    _d230 B c₁₂ 4 (by omega)
   rw [h82] at h44
   have h5 : ∑ z ∈ B₁, c₁₂ z ≤ 11 := by omega
   have h20 : (B \ B₁).card = 2 := by rw [_L33 h80, h82, h43]
   obtain ⟨u, hu, v, hv, huv⟩ := _L108.mp (by omega : 1 < (B \ B₁).card)
   have huL : u ∈ L := _L1.mpr ⟨_L52 hu, fun hc => by
    rw [_L157.mp hH0] at hc; exact Finset.notMem_empty u hc⟩
   have hvL : v ∈ L := _L1.mpr ⟨_L52 hv, fun hc => by
    rw [_L157.mp hH0] at hc; exact Finset.notMem_empty v hc⟩
   have h12 := h120 B₁ h80 h43 ⟨u, hu, v, hv, huv, Or.inr ⟨h139 u huL, h139 v hvL⟩⟩; omega
 · obtain ⟨f, hfH⟩ := Finset.card_eq_one.mp hH1
   have hfH' : f ∈ H₁ := hfH ▸ Finset.mem_singleton_self f; have hfB : f ∈ B := h47 hfH'
   have hLf : L = B.erase f := by
    ext z; simp only [L, _L1, _L4, hfH, _L17]
    tauto
   have hL5 : L.card = 5 := by rw [hLf, _L10 hfB, h82]
   obtain ⟨p, hpL, q, hqL, h147⟩ := h158 L (by omega)
   have hqp : q ≠ p := (_L4.mp hqL).1; have hqL' : q ∈ L := _L21 hqL; let B₁' := (L.erase p).erase q
   have h138 : B₁'.card = 3 := by rw [_L10 hqL, _L10 hpL, hL5]
   have h8 : B₁' ⊆ B.erase f := by rw [← hLf]; exact (_L97 q _).trans (_L97 p L)
   have h114 : p ∈ (B.erase f) \ B₁' := _L1.mpr ⟨hLf ▸ hpL, fun hc =>
    (_L4.mp (_L21 hc)).1 rfl⟩
   have h118 : q ∈ (B.erase f) \ B₁' := _L1.mpr ⟨hLf ▸ hqL', fun hc =>
    (_L4.mp hc).1 rfl⟩
   have h7 := h121 f hfB B₁' h8 h138
    ⟨p, h114, q, h118, hqp.symm, Or.inr ⟨h139 p hpL, h139 q hqL'⟩⟩
   obtain ⟨y₀, hy₀, h77⟩ := h181 B₁' h138 h7
   have h115 : 3 ≤ c₁₂ q := by have := (h147 y₀ hy₀).1; omega
   have h112 : 3 ≤ c₁₂ p := by have := (h147 y₀ hy₀).2; omega
   let B₁ := insert f B₁'
   have hf_nB1' : f ∉ B₁' := fun hc => (_L4.mp (h8 hc)).1 rfl
   have h164 : B₁.card = 4 := by rw [_L72 hf_nB1', h138]
   have h80 : B₁ ⊆ B := Finset.insert_subset_iff.mpr ⟨hfB, h8.trans (_L97 f B)⟩
   have h113 : p ∈ B \ B₁ := _L1.mpr ⟨h85 hpL, by
    simp only [B₁, _L26, B₁', _L4]
    rintro (rfl | ⟨_, h, _⟩)
    · exact (_L4.mp (hLf ▸ hpL)).1 rfl
    · exact h rfl⟩
   have h117 : q ∈ B \ B₁ := _L1.mpr ⟨h85 hqL', by
    simp only [B₁, _L26, B₁', _L4]
    rintro (rfl | ⟨h, _⟩)
    · exact (_L4.mp (hLf ▸ hqL')).1 rfl
    · exact h rfl⟩
   have h12 := h120 B₁ h80 h164 ⟨p, h113, q, h117, hqp.symm, Or.inr ⟨h139 p hpL, h139 q hqL'⟩⟩
   have h127 : ∑ z ∈ B, c₁₂ z = c₁₂ p + c₁₂ q + ∑ z ∈ B₁, c₁₂ z := by
    have h143 : Disjoint B₁ {p, q} := by
     rw [_L150]; intro w hw; simp at hw
     rcases hw with rfl | rfl <;> exact (_L1.mp (by assumption)).2
    have hun : B₁ ∪ {p, q} = B := by
     apply _L87
     · refine _L130 h80 ?_
       intro w hw; simp at hw; rcases hw with rfl | rfl <;> exact h85 (by assumption)
     · rw [_L131 h143, h164, _L30 hqp.symm, h82]
    rw [← hun, _L116 h143, _L55 hqp.symm]; ring
   omega
 · have hL4 : L.card = 4 := by omega
   have h160 : ∃ u ∈ L, c₄ u = 0 := by
    by_contra! hall
    have h67 : 4 ≤ ∑ z ∈ H₁, c₄ z := by
     calc 4 = ∑ _z ∈ H₁, 2 := by simp [hH2]
       _ ≤ ∑ z ∈ H₁, c₄ z := _L35 fun z hz => (_L20.mp hz).2
    have h128 : 4 ≤ ∑ z ∈ L, c₄ z := by
     calc 4 = ∑ _z ∈ L, 1 := by simp [hL4]
       _ ≤ ∑ z ∈ L, c₄ z := _L35 fun z hz => Nat.one_le_iff_ne_zero.mpr (hall z hz)
    have h143 : Disjoint H₁ L := disjoint_sdiff_self_right; have hun : H₁ ∪ L = B := _L167 h47
    have h192 : ∑ z ∈ B, c₄ z = ∑ z ∈ H₁, c₄ z + ∑ z ∈ L, c₄ z := by rw [← hun, _L116 h143]
    omega
   rcases h160 with ⟨u, huL, hu0⟩
   have huB : u ∈ B := h85 huL; have h131 : u ∉ H₁ := (_L1.mp huL).2
   have h83 : (B.erase u).Nonempty := _L56.mp (by rw [_L10 huB, h82]; omega)
   obtain ⟨m, h146, h106⟩ := _L128 (B.erase u) c₁₂ h83
   rcases _L4.mp h146 with ⟨hmu, hmB⟩
   have h71 : 12 ≤ ∑ z ∈ (B.erase u).erase m, c₁₂ z := by
    let B₁ := B \ {u, m}
    have h79 : B₁ = (B.erase u).erase m := by
     ext z; simp only [B₁, _L1, _L26, _L17, _L4]
     tauto
    have h164 : B₁.card = 4 := by rw [h79, _L10 h146, _L10 huB, h82]
    have h130 : u ∈ B \ B₁ := _L1.mpr ⟨huB, fun hc => (_L1.mp hc).2 (by simp)⟩
    have h107 : m ∈ B \ B₁ := _L1.mpr ⟨hmB, fun hc => (_L1.mp hc).2 (by simp)⟩
    rw [← h79]
    exact h120 B₁ _L52 h164 ⟨u, h130, m, h107, hmu.symm, Or.inl hu0⟩
   have h155 := _L44 B c₁₂ huB; have h152 := _L44 (B.erase u) c₁₂ h146
   have h34 : c₁₂ u + c₁₂ m ≤ 5 := by omega
   have h57 := h29 u huB
   have h54 : c₁₂ m ≤ 4 := by omega
   have h9 : ∑ z ∈ H₁, c₁₂ z ≤ 2 * c₁₂ m := by
    calc ∑ z ∈ H₁, c₁₂ z ≤ ∑ _z ∈ H₁, c₁₂ m := by
          refine _L35 fun z hz => h106 z (_L4.mpr ⟨?_, h47 hz⟩)
          exact fun he => h131 (he ▸ hz)
      _ = 2 * c₁₂ m := by simp [hH2]
   obtain ⟨p, hpL, q, hqL, h147⟩ := h158 L (by omega)
   have hqp : q ≠ p := (_L4.mp hqL).1; have hqL' : q ∈ L := _L21 hqL; let Lrem := (L.erase p).erase q
   have h48 : Lrem.card = 2 := by rw [_L10 hqL, _L10 hpL, hL4]
   let B₁ := H₁ ∪ Lrem
   have h35 : Disjoint H₁ Lrem :=
    disjoint_sdiff_self_right.mono_right ((_L97 q _).trans (_L97 p L))
   have h164 : B₁.card = 4 := by rw [_L131 h35, hH2, h48]
   have h80 : B₁ ⊆ B := _L130 h47 (((_L97 q _).trans (_L97 p L)).trans h85)
   have h113 : p ∈ B \ B₁ := _L1.mpr ⟨h85 hpL, by
    simp only [B₁, _L129, Lrem, _L4]
    rintro (hc | hc)
    · exact (_L1.mp hpL).2 hc
    · exact hc.2.1 rfl⟩
   have h117 : q ∈ B \ B₁ := _L1.mpr ⟨h85 hqL', by
    simp only [B₁, _L129, Lrem, _L4]
    rintro (hc | hc)
    · exact (_L1.mp hqL').2 hc
    · exact hc.1 rfl⟩
   have h78 := h120 B₁ h80 h164 ⟨p, h113, q, h117, hqp.symm, Or.inr ⟨h139 p hpL, h139 q hqL'⟩⟩
   have h21 : ∑ z ∈ B, c₁₂ z = c₁₂ p + c₁₂ q + ∑ z ∈ B₁, c₁₂ z := by
    have h100 : Disjoint B₁ {p, q} := by
     rw [_L150]; intro w hw; simp at hw
     rcases hw with rfl | rfl <;> exact (_L1.mp (by assumption)).2
    have h194 : B₁ ∪ {p, q} = B := by
     apply _L87
     · refine _L130 h80 ?_
       intro w hw; simp at hw; rcases hw with rfl | rfl <;> exact h85 (by assumption)
     · rw [_L131 h100, h164, _L30 hqp.symm, h82]
    rw [← h194, _L116 h100, _L55 hqp.symm]; ring
   have h33 : c₁₂ p + c₁₂ q ≤ 5 := by omega
   have h11 : ∑ z ∈ B₁, c₁₂ z = ∑ z ∈ H₁, c₁₂ z + ∑ z ∈ Lrem, c₁₂ z :=
    _L116 h35
   have h26 : ∑ z ∈ Lrem, c₁₂ z ≤ 2 * c₁₂ q := by
    calc ∑ z ∈ Lrem, c₁₂ z ≤ ∑ _z ∈ Lrem, c₁₂ q := _L35 fun z hz => (h147 z hz).1
      _ = 2 * c₁₂ q := by simp [h48]
   have h56 : 2 ≤ c₁₂ q := by omega
   have h173 : c₁₂ q = 2 := by
    have h61 : Lrem.Nonempty := _L56.mp (by omega)
    obtain ⟨w, hw⟩ := h61; have hqp' := (h147 w hw).2; omega
   have h58 : c₁₂ u ≤ 2 := by
    by_cases hup : u = p ∨ u = q
    · rcases hup with rfl | rfl <;> omega
    · have h132 : u ∈ Lrem := by
       simp only [Lrem, _L4]
       exact ⟨by tauto, by tauto, huL⟩
      have := (h147 u h132).1; omega
   rcases (by omega : c₁₂ u = 1 ∨ c₁₂ u = 2) with h174 | hcu2
   · have h132 : u ∈ Lrem := by
      simp only [Lrem, _L4]
      refine ⟨fun he => by rw [he] at h174; omega, fun he => by rw [he] at h174; omega, huL⟩
     have h14 : ∑ z ∈ Lrem, c₁₂ z ≤ 3 := by
      have h66 := _L44 Lrem c₁₂ h132
      have h162 : (Lrem.erase u).card = 1 := by rw [_L10 h132, h48]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp h162; have hw' : w ∈ Lrem.erase u := hw ▸ Finset.mem_singleton_self w
      have h69 : ∑ z ∈ Lrem.erase u, c₁₂ z = c₁₂ w := by rw [hw, _L165]
      have h161 : c₁₂ w ≤ 2 := by have := (h147 w (_L21 hw')).1; omega
      omega
     omega
   · have h53 : c₁₂ m ≤ 3 := by omega
     omega
 · have hL3 : L.card = 3 := by omega
   have h67 : 6 ≤ ∑ z ∈ H₁, c₄ z := by
    calc 6 = ∑ _z ∈ H₁, 2 := by simp [hH3]
      _ ≤ ∑ z ∈ H₁, c₄ z := _L35 fun z hz => (_L20.mp hz).2
   have h13 : ∑ z ∈ L, c₄ z ≤ 1 := by
    have h143 : Disjoint H₁ L := disjoint_sdiff_self_right; have hun : H₁ ∪ L = B := _L167 h47
    have h192 : ∑ z ∈ B, c₄ z = ∑ z ∈ H₁, c₄ z + ∑ z ∈ L, c₄ z := by rw [← hun, _L116 h143]
    omega
   let Z0 := L.filter (fun z => c₄ z = 0)
   have h50 : 2 ≤ Z0.card := by
    by_contra! hlt
    have h84 : 2 ≤ ∑ z ∈ L, c₄ z := by
     have h62 : (L \ Z0).card ≥ 2 := by
      have hs : Z0 ⊆ L := _L90 _ _; rw [_L33 hs, hL3]; omega
     calc 2 ≤ (L \ Z0).card := h62
       _ = ∑ _z ∈ L \ Z0, 1 := by simp
       _ ≤ ∑ z ∈ L \ Z0, c₄ z := _L35 fun z hz => by
           rcases _L1.mp hz with ⟨hzL, hzZ⟩
           by_contra! hc0
           exact hzZ (_L20.mpr ⟨hzL, by omega⟩)
       _ ≤ ∑ z ∈ L, c₄ z := _L168 _L52
    omega
   obtain ⟨b, hbZ, c, hcZ, hbc⟩ := _L108.mp (by omega : 1 < Z0.card)
   have hbL : b ∈ L := (_L20.mp hbZ).1; have hcL : c ∈ L := (_L20.mp hcZ).1; have hb0 : c₄ b = 0 := (_L20.mp hbZ).2; have hc0 : c₄ c = 0 := (_L20.mp hcZ).2; have hbB : b ∈ B := h85 hbL; have hcB : c ∈ B := h85 hcL
   have h123 : ∀ x₀ ∈ B, c₄ x₀ = 0 →
    ∃ p ∈ B.erase x₀, ∃ q ∈ (B.erase x₀).erase p,
     (∀ y ∈ ((B.erase x₀).erase p).erase q, c₁₂ y ≤ c₁₂ q ∧ c₁₂ q ≤ c₁₂ p) ∧
     c₁₂ x₀ + c₁₂ p ≤ 5 ∧ 3 ≤ c₁₂ q ∧ 3 ≤ c₁₂ p ∧
     12 ≤ ∑ z ∈ (B.erase x₀).erase p, c₁₂ z := by
    intro x₀ h201 h200
    have hB5 : (B.erase x₀).card = 5 := by rw [_L10 h201, h82]
    obtain ⟨p, hp, q, hq, h177⟩ := h158 (B.erase x₀) (by omega)
    have hqp : q ≠ p := (_L4.mp hq).1; have h184 : p ≠ x₀ := (_L4.mp hp).1; have h188 : q ≠ x₀ := (_L4.mp (_L21 hq)).1; let B₁' := ((B.erase x₀).erase p).erase q
    have h138 : B₁'.card = 3 := by rw [_L10 hq, _L10 hp, hB5]
    have h42 : B₁' ⊆ B.erase p := by
     intro z hz; simp only [B₁', _L4] at hz ⊢; exact ⟨hz.2.1, hz.2.2.2⟩
    have h73 : x₀ ∈ (B.erase p) \ B₁' := _L1.mpr ⟨_L4.mpr ⟨h184.symm, h201⟩, by
     simp only [B₁', _L4]; rintro ⟨_, _, hc, _⟩; exact hc rfl⟩
    have h118 : q ∈ (B.erase p) \ B₁' := _L1.mpr ⟨_L4.mpr ⟨hqp, _L21 (_L21 hq)⟩, by
     simp only [B₁', _L4]; rintro ⟨hc, _⟩; exact hc rfl⟩
    have h7 := h121 p (_L21 hp) B₁' h42 h138
     ⟨x₀, h73, q, h118, h188.symm, Or.inl h200⟩
    obtain ⟨y₀, hy₀, h202⟩ := h181 B₁' h138 h7
    have hq3 : 3 ≤ c₁₂ q := by have := (h177 y₀ hy₀).1; omega
    have hp3 : 3 ≤ c₁₂ p := by have := (h177 y₀ hy₀).2; omega
    let B₁ := B \ {x₀, p}
    have h164 : B₁.card = 4 := by
     rw [_L33 (by intro z hz; simp at hz; rcases hz with rfl | rfl <;>
      [exact h201; exact _L21 hp]), _L30 h184.symm, h82]
    have h72 : x₀ ∈ B \ B₁ := _L1.mpr ⟨h201, fun hc => (_L1.mp hc).2 (by simp)⟩
    have h113 : p ∈ B \ B₁ := _L1.mpr ⟨_L21 hp, fun hc => (_L1.mp hc).2 (by simp)⟩
    have h12 := h120 B₁ _L52 h164 ⟨x₀, h72, p, h113, h184.symm, Or.inl h200⟩; have h189 := _L44 B c₁₂ h201; have h190 := _L44 (B.erase x₀) c₁₂ hp
    have h79 : B₁ = (B.erase x₀).erase p := by ext z; simp only [B₁, _L1, _L26, _L17, _L4]; tauto
    rw [h79] at h12
    have h39 : c₁₂ x₀ + c₁₂ p ≤ 5 := by omega
    exact ⟨p, hp, q, hq, h177, h39, hq3, hp3, h12⟩
   obtain ⟨p, hp, q, hq, h108, h168, hq3, hp3, h165⟩ := h123 b hbB hb0; obtain ⟨p', hp', q', hq', h109, h172, h185, h180, h169⟩ := h123 c hcB hc0; have h91 := h29 b hbB; have h94 := h29 c hcB
   have h102 : c₁₂ b ≤ 2 := by omega
   have h103 : c₁₂ c ≤ 2 := by omega
   have h0 : ¬ (2 ≤ c₁₂ b ∧ 2 ≤ c₁₂ c) := by
    rintro ⟨hb2, hc2⟩
    have h55 : c₁₂ p ≤ 3 := by omega
    have h32 : c₁₂ p' ≤ 3 := by omega
    have h51 : ∀ y ∈ B.erase b, c₁₂ y ≤ 3 := by
     have h61 : (((B.erase b).erase p).erase q).Nonempty := _L56.mp (by
      rw [_L10 hq, _L10 hp, _L10 hbB, h82]; omega)
     obtain ⟨w, hw⟩ := h61; have h119 := (h108 w hw).2; intro y hy
     by_cases hyp : y = p
     · rw [hyp]; exact h55
     · by_cases hyq : y = q
       · rw [hyq]; omega
       · have hy' : y ∈ ((B.erase b).erase p).erase q :=
          _L4.mpr ⟨hyq, _L4.mpr ⟨hyp, hy⟩⟩
         have := h108 y hy'; omega
    have h142 : c ∈ B.erase b := _L4.mpr ⟨hbc.symm, hcB⟩
    have hc_le2' : c₁₂ c ≤ 2 := by
     have := h51 c h142; omega
    have h92 : c₁₂ c = 2 := by omega
    have h96 : c ∈ ((B.erase b).erase p).erase q :=
     _L4.mpr ⟨fun he => by rw [he] at h92; omega,
      _L4.mpr ⟨fun he => by rw [he] at h92; omega, h142⟩⟩
    let B₁' := ((B.erase b).erase p).erase q; have h154 := _L44 ((B.erase b).erase p) c₁₂ hq; have h151 := _L44 B₁' c₁₂ h96
    have h41 : (B₁'.erase c).card = 2 := by
     rw [_L10 h96, _L10 hq, _L10 hp,
      _L10 hbB, h82]
    have h38 : ∑ z ∈ B₁'.erase c, c₁₂ z ≤ 6 := by
     calc ∑ z ∈ B₁'.erase c, c₁₂ z ≤ ∑ _z ∈ B₁'.erase c, 3 := _L35 fun z hz =>
           h51 z (_L21 (_L21 (_L21 hz)))
       _ = 6 := by simp [h41]
    have h116 : c₁₂ q ≤ 3 := h51 q (_L21 hq); dsimp only [B₁'] at h151 h38; omega
   have h4 : ∀ u v : ℕ, u ∈ B → v ∈ B → u ≠ v → c₄ u = 0 → c₄ v = 0 → c₁₂ u = 1 → c₁₂ v = 1 := by
    intro u v huB hvB huv hu0 hv0 h174
    by_contra! hvne
    have h133 := h29 v hvB; obtain ⟨pu, hpu, qu, hqu, h110, h195, h186, h182, h193⟩ := h123 u huB hu0; obtain ⟨pv, hpv, qv, hqv, h111, h197, h187, h183, h196⟩ := h123 v hvB hv0
    have hv2 : 2 ≤ c₁₂ v := by omega
    have h64 : c₁₂ pv ≤ 3 := by omega
    have h52 : ∀ y ∈ B.erase v, c₁₂ y ≤ 3 := by
     have h61 : (((B.erase v).erase pv).erase qv).Nonempty := _L56.mp (by
      rw [_L10 hqv, _L10 hpv, _L10 hvB, h82]; omega)
     obtain ⟨w, hw⟩ := h61; have h119 := (h111 w hw).2; intro y hy
     by_cases hyp : y = pv
     · rw [hyp]; exact h64
     · by_cases hyq : y = qv
       · rw [hyq]; omega
       · have hy' : y ∈ ((B.erase v).erase pv).erase qv :=
          _L4.mpr ⟨hyq, _L4.mpr ⟨hyp, hy⟩⟩
         have := h111 y hy'; omega
    have h159 : u ∈ B.erase v := _L4.mpr ⟨huv, huB⟩
    have h132 : u ∈ ((B.erase v).erase pv).erase qv :=
     _L4.mpr ⟨fun he => by rw [he] at h174; omega,
      _L4.mpr ⟨fun he => by rw [he] at h174; omega, h159⟩⟩
    let B₁'' := ((B.erase v).erase pv).erase qv; have h125 := _L44 ((B.erase v).erase pv) c₁₂ hqv; have h155 := _L44 B₁'' c₁₂ h132
    have h23 : (B₁''.erase u).card = 2 := by
     rw [_L10 h132, _L10 hqv, _L10 hpv,
      _L10 hvB, h82]
    have h38 : ∑ z ∈ B₁''.erase u, c₁₂ z ≤ 6 := by
     calc ∑ z ∈ B₁''.erase u, c₁₂ z ≤ ∑ _z ∈ B₁''.erase u, 3 := _L35 fun z hz =>
           h52 z (_L21 (_L21 (_L21 hz)))
       _ = 6 := by simp [h23]
    have h65 : c₁₂ qv ≤ 3 := h52 qv (_L21 hqv); dsimp only [B₁''] at h155 h38; omega
   have h30 : c₁₂ b = 1 ∧ c₁₂ c = 1 := by
    by_cases hb1 : c₁₂ b = 1
    · exact ⟨hb1, h4 b c hbB hcB hbc hb0 hc0 hb1⟩
    · have hc1 : c₁₂ c = 1 := by omega
      exact ⟨h4 c b hcB hbB hbc.symm hc0 hb0 hc1, hc1⟩
   by_cases h17 : 17 ≤ (S₁ ++ S₂).length
   · exact hrule3' b hbB c hcB hbc h17 (by omega) (by omega)
   · have h145 : ∑ z ∈ B, c₁₂ z ≤ 16 := by omega
     have h150 := _L44 B c₁₂ hbB; have h153 := _L44 (B.erase b) c₁₂ hp
     have h55 : c₁₂ p ≤ 3 := by omega
     have h51 : ∀ y ∈ B.erase b, c₁₂ y ≤ 3 := by
      have h61 : (((B.erase b).erase p).erase q).Nonempty := _L56.mp (by
       rw [_L10 hq, _L10 hp, _L10 hbB, h82]; omega)
      obtain ⟨w, hw⟩ := h61; have h119 := (h108 w hw).2; intro y hy
      by_cases hyp : y = p
      · rw [hyp]; exact h55
      · by_cases hyq : y = q
        · rw [hyq]; omega
        · have hy' : y ∈ ((B.erase b).erase p).erase q :=
           _L4.mpr ⟨hyq, _L4.mpr ⟨hyp, hy⟩⟩
          have := h108 y hy'; omega
     have h142 : c ∈ B.erase b := _L4.mpr ⟨hbc.symm, hcB⟩
     have h99 : c ≠ p := fun he => by rw [he] at h30; omega
     have h28 : ∑ z ∈ (B.erase b).erase p, c₁₂ z ≤ 10 := by
      have h93 : c ∈ (B.erase b).erase p := _L4.mpr ⟨h99, h142⟩; have h124 := _L44 ((B.erase b).erase p) c₁₂ h93
      have h163 : (((B.erase b).erase p).erase c).card = 3 := by rw [_L10 h93, _L10 hp, _L10 hbB, h82]
      have h126 : ∑ z ∈ ((B.erase b).erase p).erase c, c₁₂ z ≤ 9 := by
       calc ∑ z ∈ ((B.erase b).erase p).erase c, c₁₂ z ≤ ∑ _z ∈ ((B.erase b).erase p).erase c, 3 :=
             _L35 fun z hz => h51 z (_L21 (_L21 hz))
         _ = 9 := by simp [h163]
      omega
     omega
private lemma _d235 {A : Finset ℕ} {s : List ℕ}
 (hA : A.card = 7) (hg : GoodA A s) (h13 : s.length ≤ 38) :
 ∀ x ∈ A, 4 ≤ s.count x := by
 intro x hxA
 by_contra! hlt
 have h11 := _d232 hA hg h13 x hxA
 have hc3 : s.count x = 3 := by omega
 obtain ⟨S₁, r₁, hs1, hx1⟩ := split_first_mem (_L13.mp (by omega : 0 < s.count x))
 have h5 : r₁.count x = 2 := by
  have := congrArg (List.count x) hs1
  have h4 : ([x] : List ℕ).count x = 1 := by simp
  have h8 : S₁.count x = 0 := _L9.mpr hx1; rw [_L2, _L2, h4, h8] at this; omega
 obtain ⟨S₂, r₂, hr1, hx2⟩ := split_first_mem (_L13.mp (by omega : 0 < r₁.count x))
 have h6 : r₂.count x = 1 := by
  have := congrArg (List.count x) hr1
  have h4 : ([x] : List ℕ).count x = 1 := by simp
  have h9 : S₂.count x = 0 := _L9.mpr hx2; rw [_L2, _L2, h4, h9] at this; omega
 obtain ⟨S₃, S₄, hr2, hx3⟩ := split_first_mem (_L13.mp (by omega : 0 < r₂.count x))
 have hx4 : x ∉ S₄ := by
  have := congrArg (List.count x) hr2
  have h4 : ([x] : List ℕ).count x = 1 := by simp
  have h10 : S₃.count x = 0 := _L9.mpr hx3; rw [_L2, _L2, h4, h10] at this
  exact _L9.mp (by omega)
 have h7 : s = S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x] ++ S₄ := by rw [hs1, hr1, hr2]; simp [_L0]
 have hlen' : S₁.length + S₂.length + S₃.length + S₄.length + 3 ≤ 38 := by rw [h7] at h13; simp only [_L5, _L15] at h13; omega
 by_cases h12 : (S₁ ++ S₂).length ≤ 17
 · exact _d234 hA hxA (h7 ▸ hg) (h7 ▸ h13) hx1 hx2 hx3 hx4 h12
 · have h34 : (S₄.reverse ++ S₃.reverse).length ≤ 17 := by
    simp only [_L5, _L71] at h12 ⊢; omega
   have h2 : GoodA A (S₄.reverse ++ [x] ++ S₃.reverse ++ [x] ++ S₂.reverse ++ [x] ++ S₁.reverse) := by
    have hr := _d8 (h7 ▸ hg); simpa [_L27, _L0] using hr
   have h0 : (S₄.reverse ++ [x] ++ S₃.reverse ++ [x] ++ S₂.reverse ++ [x] ++ S₁.reverse).length ≤ 38 := by simp only [_L5, _L15, _L71]; omega
   exact _d234 hA hxA h2 h0
    (by simpa using hx4) (by simpa using hx3) (by simpa using hx2) (by simpa using hx1) h34
private lemma _d236 {S : Finset ℕ} {x : ℕ} (hx : x ∈ S) :
 (S \ {x}).card = S.card - 1 := by
 rw [_L60, _L10 hx]
private lemma _d237 {S T : Finset ℕ} (h : T ⊆ S) :
 (S \ T).card = S.card - T.card := by
 rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]
private lemma _d238 {L : List ℕ} (h : L.Nodup) (x : ℕ) : L.count x ≤ 1 :=
 _L152.mp h x
private lemma _d239 {A : Finset ℕ} {pre mid : List ℕ} {c : ℕ}
 (hs : GoodA A (pre ++ mid)) (hcA : c ∈ A) (h0 : c ∉ pre) :
 GoodA (A \ {c}) (mid.filter (fun z => decide (z ≠ c))) := by
 have hr := _d202 hs (_L22 c) (fun _ hx => by simp_all)
  (fun h => h0 (h.mem _L12))
 simpa [_L17] using hr
private lemma _d240 {A : Finset ℕ} {mid suf : List ℕ} {c : ℕ}
 (hs : GoodA A (mid ++ suf)) (hcA : c ∈ A) (h0 : c ∉ suf) :
 GoodA (A \ {c}) (mid.filter (fun z => decide (z ≠ c))) := by
 have hl := _d203 hs (_L22 c) (fun _ hx => by simp_all)
  (fun h => h0 (h.mem _L12))
 simpa [_L17] using hl
private lemma _d241 (L : List ℕ) (P : ℕ → Bool) :
 (L.filter P).length + (L.filter (fun z => !P z)).length = L.length := by
 induction L with
 | nil => simp
 | cons a t ih => cases hPa : P a <;> simp [hPa] <;> omega
private lemma _d242 {L : List ℕ} {c : ℕ} (hc : c ∉ L) :
 L.filter (fun z => decide (z ≠ c)) = L :=
 _L63.mpr (fun _ hz => decide_eq_true fun h => hc (h ▸ hz))
private lemma _d243 {p L : List ℕ} {c : ℕ}
 (h : p.Sublist L) (hc : c ∉ p) : p.Sublist (L.filter (fun z => decide (z ≠ c))) :=
 _d12 h (fun _ hx => decide_eq_true fun he => hc (he ▸ hx))
private lemma _d244 (L : List ℕ) (S : Finset ℕ) :
 (L.filter (fun z => decide (z ∈ S))).length = ∑ z ∈ S, L.count z := by
 have h1 := _d18 L S
 have h2 := _d241 L (fun z => decide (z ∈ S))
 have h3 : L.filter (fun z => !decide (z ∈ S)) = L.filter (fun z => decide (z ∉ S)) := by congr 1; funext z; cases h : decide (z ∈ S) <;> simp_all
 rw [h3] at h2; omega
private lemma _d245 {C : Finset ℕ} {L : List ℕ} (h1 : ∀ z ∈ L, z ∈ C) :
 ∑ z ∈ C, L.count z = L.length := by
 have h0 : L.filter (fun z => decide (z ∈ C)) = L :=
  _L63.mpr (fun z hz => decide_eq_true (h1 z hz))
 rw [← _d244, h0]
private lemma _d246 {p suf : List ℕ} {m : ℕ}
 (h : p.Sublist (m :: suf)) (hm : m ∉ p) : p.Sublist suf := by
 cases h with
 | cons _ h' => exact h'
 | cons_cons _ _ => exact absurd _L12 hm
private lemma _d247 {a b : ℕ} {p L : List ℕ}
 (h : (a :: p).Sublist (b :: L)) (hne : a ≠ b) : (a :: p).Sublist L := by
 cases h with
 | cons _ h' => exact h'
 | cons_cons _ _ => exact absurd rfl hne
private lemma _d248 {p A : List ℕ} {y : ℕ}
 (h : (p ++ [y]).Sublist (A ++ [y])) : p.Sublist A := by
 have hr : (y :: p.reverse).Sublist (y :: A.reverse) := by simpa using _L57.mpr h
 cases hr with
 | cons _ h' =>
  exact _L57.mp (List.Sublist.trans (_L136 _ _) h')
 | cons_cons _ h' =>
  exact _L57.mp h'
private lemma _d249 {c : ℕ} {B p₂ W : List ℕ}
 (hcB : c ∉ B) (h2 : ¬ p₂.Sublist W) : ¬ ([c] ++ p₂).Sublist (B ++ [c] ++ W) := by
 intro h0
 induction B with
 | nil =>
  simp only [_L23, _L28] at h0
  exact h2 (List.cons_sublist_cons.mp h0)
 | cons b B ih =>
  simp only [_L31] at h0
  cases h0 with
  | cons _ hsub' => exact ih (fun h => hcB (_L67 _ h)) hsub'
  | cons_cons _ _ => exact hcB _L12
private lemma _d250 {c : ℕ} {A B W p₁ p₂ : List ℕ}
 (hcB : c ∉ B) (hc1 : c ∉ p₁) (h1 : ¬ p₁.Sublist A) (h2 : ¬ p₂.Sublist W) :
 ¬ (p₁ ++ [c] ++ p₂).Sublist (A ++ [c] ++ B ++ [c] ++ W) := by
 intro h3
 have hsub' : (p₁ ++ ([c] ++ p₂)).Sublist ((A ++ [c]) ++ (B ++ [c] ++ W)) := by simpa [_L0] using h3
 have h0 := _d16 hsub' (_d249 hcB h2); exact h1 (_d195 h0 hc1)
private lemma _d251 {c : ℕ} {A B W p₁ p₂ : List ℕ}
 (hcB : c ∉ B) (hc2 : c ∉ p₂) (h1 : ¬ p₁.Sublist A) (h2 : ¬ p₂.Sublist W) :
 ¬ (p₁ ++ [c] ++ p₂).Sublist (A ++ [c] ++ B ++ [c] ++ W) := by
 intro h3
 have h0 : (p₂.reverse ++ [c] ++ p₁.reverse).Sublist
  (W.reverse ++ [c] ++ B.reverse ++ [c] ++ A.reverse) := by
  simpa [_L0] using _L57.mpr h3
 exact _d250 (by simpa using hcB) (by simpa using hc2)
  (fun h => h2 (_L57.mp h)) (fun h => h1 (_L57.mp h)) h0
private lemma _d252 {a : ℕ} {P M R₂ Z₁ Z₂ : List ℕ}
 (haM : a ∉ M) (h1 : ¬ Z₁.Sublist P) (h2 : ¬ Z₂.Sublist R₂) :
 ¬ (Z₁ ++ [a] ++ Z₂).Sublist (P ++ M ++ [a] ++ R₂) := by
 intro h0
 have hsub' : (Z₁ ++ ([a] ++ Z₂)).Sublist (P ++ (M ++ [a] ++ R₂)) := by simpa [_L0] using h0
 exact _d249 haM h2 (_d15 hsub' h1)
private lemma _d253 {S₁ S₂ S₃ S₄ Z₁ Z₂ : List ℕ} {x : ℕ}
 (hx1 : x ∉ S₁) (hx2 : x ∉ S₂) (h4 : x ∉ Z₁) (h5 : x ∉ Z₂)
 (h1 : ¬ Z₁.Sublist S₁) (h34 : ¬ Z₂.Sublist (S₃ ++ S₄)) :
 ¬ (Z₁ ++ [x] ++ Z₂).Sublist (S₁ ++ [x] ++ S₂ ++ [x] ++ S₃ ++ [x] ++ S₄) := by
 intro h2
 have h0 : (Z₂.reverse ++ [x] ++ Z₁.reverse).Sublist
  (S₄.reverse ++ [x] ++ S₃.reverse ++ [x] ++ S₂.reverse ++ [x] ++ S₁.reverse) := by
  simpa [_L0] using _L57.mpr h2
 exact _d233 (by simpa using hx2) (by simpa using hx1)
  (by simpa using h5) (by simpa using h4)
  (fun h => h34 (_L57.mp (by simpa [_L27] using h)))
  (fun h => h1 (_L57.mp h)) h0
private lemma split_last_mem {x : ℕ} {s : List ℕ} (hx : x ∈ s) :
 ∃ pre suf : List ℕ, s = pre ++ [x] ++ suf ∧ x ∉ suf := by
 rcases split_first_mem (_L42.mpr hx) with ⟨pre', suf', h1, h0⟩
 refine ⟨suf'.reverse, pre'.reverse, ?_, by simpa using h0⟩
 have h := congrArg List.reverse h1; simpa [_L0] using h
private lemma _d254 {C : Finset ℕ} {L : List ℕ}
 (h0 : ∀ z ∈ L, z ∈ C) (h1 : ¬ GoodA C L) :
 ∃ σ : List ℕ, σ.Nodup ∧ (∀ x, x ∈ σ ↔ x ∈ C) ∧ ¬ σ.Sublist L := by
 by_contra h
 push Not at h
 exact h1 ⟨h0, h⟩
private lemma _d255 {C : Finset ℕ} {L : List ℕ}
 (hC : C.card = 3) (h1 : ∀ z ∈ L, z ∈ C) (h0 : L.length ≤ 6) :
 ∃ σ : List ℕ, σ.Nodup ∧ (∀ x, x ∈ σ ↔ x ∈ C) ∧ ¬ σ.Sublist L :=
 _d254 h1 (fun hg => absurd (m3_lb hg hC) (by omega))
private lemma _d256 {C : Finset ℕ} {L : List ℕ}
 (hC : C.card = 5) (h7 : ∀ z ∈ L, z ∈ C) (t : ℕ) (ht : L.length ≤ 5 * t + 7) :
 ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∑ z ∈ C \ {x, y}, L.count z ≤ 3 * t + 3 := by
 obtain ⟨x, hxC, h4⟩ := _L128 C L.count (_L56.mp (by omega))
 have hCx : (C \ {x}).card = 4 := by rw [_d236 hxC, hC]
 obtain ⟨y, h8, h5⟩ := _L128 (C \ {x}) L.count (_L56.mp (by omega))
 have hyC : y ∈ C := (_L1.mp h8).1
 have hne : x ≠ y := fun h => (_L1.mp h8).2 (_L17.mpr h.symm)
 have hle : L.count y ≤ L.count x := h4 y hyC; have h3 : ∑ z ∈ C, L.count z = L.length := _d245 h7
 have h0 : L.count x + ∑ z ∈ C \ {x}, L.count z = L.length := by
  have h6 := _L44 C (fun z => L.count z) hxC
  rw [_L60]; omega
 have h1 : L.count y + ∑ z ∈ (C \ {x}) \ {y}, L.count z = ∑ z ∈ C \ {x}, L.count z := by
  have h6 := _L44 (C \ {x}) (fun z => L.count z) h8
  rw [_L60]; exact h6
 have h2 : ∑ z ∈ C \ {x}, L.count z ≤ 4 * L.count y := by
  calc ∑ z ∈ C \ {x}, L.count z ≤ ∑ _z ∈ C \ {x}, L.count y :=
        _L35 (fun z hz => h5 z hz)
    _ = 4 * L.count y := by simp [_L102, hCx, smul_eq_mul]
 have heq : (C \ {x}) \ {y} = C \ {x, y} := by ext z; simp only [_L1, _L26, _L17]; tauto
 rw [heq] at h1
 exact ⟨x, hxC, y, hyC, hne, by omega⟩
private lemma _d257 {C : Finset ℕ} {L₁ L₂ : List ℕ} {d : ℕ}
 (hC : C.card = 5) (hL1 : L₁.length ≤ 1) (h0 : ∀ z ∈ L₁, z ∈ C)
 (hdC : d ∈ C) (hd : ∀ z ≠ d, L₂.count z ≤ 1) :
 ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∑ z ∈ C \ {x, y}, (L₁ ++ L₂).count z ≤ 3 := by
 have hCd : (C \ {d}).card = 4 := by rw [_d236 hdC, hC]
 have ⟨y, hyC, hne, h1⟩ : ∃ y ∈ C, d ≠ y ∧ ∀ z ∈ C \ {d, y}, L₁.count z = 0 := by
  rcases L₁ with _ | ⟨g, _ | _⟩
  · obtain ⟨y, h3⟩ := _L56.mp (by omega : 0 < (C \ {d}).card)
    exact ⟨y, (_L1.mp h3).1,
     fun h => (_L1.mp h3).2 (_L17.mpr h.symm), by simp⟩
  · by_cases hgd : g = d
    · obtain ⟨y, h3⟩ := _L56.mp (by omega : 0 < (C \ {d}).card)
      refine ⟨y, (_L1.mp h3).1,
       fun h => (_L1.mp h3).2 (_L17.mpr h.symm), ?_⟩
      intro z hz
      have hzd : z ≠ d := fun h => (_L1.mp hz).2 (by simp [h])
      simp [hgd, Ne.symm hzd]
    · refine ⟨g, h0 g _L12, Ne.symm hgd, ?_⟩
      intro z hz
      have hzg : z ≠ g := fun h => (_L1.mp hz).2 (by simp [h])
      simp [Ne.symm hzg]
  · simp at hL1
 have h2 : {d, y} ⊆ C := by
  intro z hz; simp only [_L26, _L17] at hz
  rcases hz with rfl | rfl <;> assumption
 have hS3 : (C \ {d, y}).card = 3 := by rw [_d237 h2, hC, _L30 hne]
 refine ⟨d, hdC, y, hyC, hne, ?_⟩
 calc ∑ z ∈ C \ {d, y}, (L₁ ++ L₂).count z
     = ∑ z ∈ C \ {d, y}, (L₁.count z + L₂.count z) := by simp [_L2]
   _ = ∑ z ∈ C \ {d, y}, L₂.count z :=
       _L89 rfl (fun z hz => by rw [h1 z hz, _L46])
   _ ≤ ∑ _z ∈ C \ {d, y}, 1 :=
       _L35 (fun z hz => hd z (fun h => (_L1.mp hz).2 (by simp [h])))
   _ = 3 := by simp [_L102, hS3]
private lemma _d258 {D : Finset ℕ} {A W : List ℕ}
 (hD : D.card = 4) (h10 : ∀ z ∈ A, z ∈ D) (h9 : A.length ≤ 6)
 (h17 : W.Nodup) :
 ∃ u v x y : ℕ, u ∈ D ∧ v ∈ D ∧ x ∈ D ∧ y ∈ D ∧
  [u, v, x, y].Nodup ∧ (∀ z, z ∈ [u, v, x, y] ↔ z ∈ D) ∧
  ¬ [u, v].Sublist A ∧ ¬ [x, y].Sublist W := by
 have ⟨u, huD, v, hvD, huv, h11⟩ :
  ∃ u ∈ D, ∃ v ∈ D, u ≠ v ∧ ¬ [u, v].Sublist A := by
  by_cases h0 : ∃ u ∈ D, A.count u = 0
  · obtain ⟨u, huD, hu0⟩ := h0
    have hDu : (D \ {u}).card = 3 := by rw [_d236 huD, hD]
    obtain ⟨v, h22⟩ := _L56.mp (by omega : 0 < (D \ {u}).card)
    have hvD : v ∈ D := (_L1.mp h22).1
    have huv : u ≠ v := fun h => (_L1.mp h22).2 (_L17.mpr h.symm)
    refine ⟨u, huD, v, hvD, huv, fun h20 => ?_⟩
    have huA : u ∈ A := h20.mem _L12
    exact absurd (_L13.mpr huA) (by omega)
  · push Not at h0
    have h19 : ∀ z ∈ D, 1 ≤ A.count z := fun z hz => Nat.pos_of_ne_zero (h0 z hz)
    let L₁ := D.filter (fun z => A.count z ≤ 1)
    have h5 : L₁ ⊆ D := _L90 _ _; have h13 : ∑ z ∈ D, A.count z = A.length := _d245 h10
    have h7 := (Finset.sum_sdiff h5 (f := fun z => A.count z)).symm
    have hs1 : L₁.card ≤ ∑ z ∈ L₁, A.count z := by
     calc L₁.card = ∑ _z ∈ L₁, 1 := by simp [_L102]
       _ ≤ ∑ z ∈ L₁, A.count z :=
         _L35 (fun z hz => h19 z (h5 hz))
    have hs2 : 2 * (D \ L₁).card ≤ ∑ z ∈ D \ L₁, A.count z := by
     calc 2 * (D \ L₁).card = ∑ _z ∈ D \ L₁, 2 := by
           simp [_L102, smul_eq_mul, mul_comm]
       _ ≤ ∑ z ∈ D \ L₁, A.count z := by
         refine _L35 (fun z hz => ?_)
         have h12 : ¬ A.count z ≤ 1 := fun hle =>
           (_L1.mp hz).2
             (_L20.mpr ⟨(_L1.mp hz).1, hle⟩)
         omega
    have h3 := _d237 h5
    have h4 : 1 < L₁.card := by omega
    obtain ⟨u, h21, v, h23, huv⟩ := _L108.mp h4; have hu1 : A.count u ≤ 1 := (_L20.mp h21).2; have hv1 : A.count v ≤ 1 := (_L20.mp h23).2
    rcases not_and_or.mp (_d218 huv hu1 hv1) with h1 | h2
    · exact ⟨u, h5 h21, v, h5 h23, huv, h1⟩
    · exact ⟨v, h5 h23, u, h5 h21, huv.symm, h2⟩
 have h8 : {u, v} ⊆ D := by
  intro z hz; simp only [_L26, _L17] at hz
  rcases hz with rfl | rfl <;> assumption
 have h6 : (D \ {u, v}).card = 2 := by rw [_d237 h8, hD, _L30 huv]
 obtain ⟨x, y, hxy, h16⟩ := Finset.card_eq_two.mp h6
 have h14 : x ∈ D \ {u, v} := h16 ▸ (by simp)
 have h15 : y ∈ D \ {u, v} := h16 ▸ (by simp)
 have hxD : x ∈ D := (_L1.mp h14).1; have hyD : y ∈ D := (_L1.mp h15).1
 have hxu : x ≠ u := fun h => (_L1.mp h14).2 (by simp [h])
 have hxv : x ≠ v := fun h => (_L1.mp h14).2 (by simp [h])
 have hyu : y ≠ u := fun h => (_L1.mp h15).2 (by simp [h])
 have hyv : y ≠ v := fun h => (_L1.mp h15).2 (by simp [h])
 have h18 : ∀ z, z ∈ [u, v, x, y] ↔ z ∈ D := by
  intro z
  constructor
  · intro hz
    simp only [_L3, _L14, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> assumption
  · intro hzD
    by_cases hzu : z = u
    · simp [hzu]
    · by_cases hzv : z = v
      · simp [hzv]
      · have h24 : z ∈ D \ {u, v} := _L1.mpr ⟨hzD, by simp [hzu, hzv]⟩
        rw [h16] at h24
        simp only [_L26, _L17] at h24
        rcases h24 with rfl | rfl <;> simp
 rcases not_and_or.mp (_d218 hxy
  (_d238 h17 x) (_d238 h17 y)) with hW1 | hW2
 · refine ⟨u, v, x, y, huD, hvD, hxD, hyD, ?_, h18, h11, hW1⟩
   simp [_L16, huv, hxu.symm, hxv.symm, hyu.symm, hyv.symm, hxy]
 · refine ⟨u, v, y, x, huD, hvD, hyD, hxD, ?_,
    fun z => by simpa [or_left_comm, or_comm] using h18 z, h11, hW2⟩
   simp [_L16, huv, hxu.symm, hxv.symm, hyu.symm, hyv.symm, hxy.symm]
private lemma _d259 {C : Finset ℕ} {c : ℕ} {P₀ W : List ℕ}
 (hC : C.card = 5) (hcC : c ∈ C) (hg : GoodA C (P₀ ++ [c] ++ W))
 (h9 : W.Nodup) (h5 : W.length = 4) (_hWmem : ∀ x ∈ W, x ∈ C)
 (hcW : c ∉ W) (h13 : (P₀ ++ [c] ++ W).length ≤ 20) (h11 : P₀.count c ≤ 1) :
 False := by
 have hD : (C \ {c}).card = 4 := by rw [_d236 hcC, hC]
 by_cases hc0 : P₀.count c = 0
 · have hcP : c ∉ P₀ := _L9.mp hc0
   have hr := _d239 (by simpa [_L0] using hg) hcC hcP
   have h12 : (c :: W).filter (fun z => decide (z ≠ c)) = W := by
    have hcc : decide (c ≠ c) = false := by simp
    simp only [_L91, hcc, _L103, ↓reduceIte, _d242 hcW]
   rw [h12] at hr
   have := m4_lb hr hD; omega
 · have hc1 : P₀.count c = 1 := by omega
   have hcP : c ∈ P₀ := _L13.mp (by omega)
   obtain ⟨A, B, hP0, hcA⟩ := split_first_mem hcP; have h2 : (A ++ [c] ++ B).count c = 1 := hP0 ▸ hc1
   have h10 : B.count c = 0 := by
    simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte] at h2
    omega
   have hcB : c ∉ B := _L9.mp h10
   have h16 : P₀ ++ [c] ++ W = A ++ [c] ++ B ++ [c] ++ W := by rw [hP0]
   have hg' : GoodA C (A ++ ([c] ++ B ++ [c] ++ W)) := by simpa [h16, _L0] using hg
   have hr := _d239 hg' hcC hcA
   have h12 : ([c] ++ B ++ [c] ++ W).filter (fun z => decide (z ≠ c)) = B ++ W := by
    have hcc : decide (c ≠ c) = false := by simp
    simp only [_L0, _L28, _L91, _L18,
     hcc, _L103, ↓reduceIte, _d242 hcB, _d242 hcW]
   rw [h12] at hr
   have hm4 := m4_lb hr hD
   have h3 : A.length ≤ 6 := by
    have : (P₀ ++ [c] ++ W).length = A.length + 1 + B.length + 1 + W.length := by rw [hP0]; simp; omega
    simp at hm4; omega
   have h4 : ∀ z ∈ A, z ∈ C \ {c} := fun z hz => by
    have hzC : z ∈ C := hg.1 z (by rw [h16]; simp [hz])
    have hzc : z ≠ c := fun h => hcA (h ▸ hz)
    exact _L1.mpr ⟨hzC, by simp [hzc]⟩
   obtain ⟨u, v, x, y, huD, hvD, hxD, hyD, h14, h6, h7, h8⟩ :=
    _d258 hD h4 h3 h9
   have huc : u ≠ c := fun h => (_L1.mp huD).2 (by simp [h])
   have hvc : v ≠ c := fun h => (_L1.mp hvD).2 (by simp [h])
   have hxc : x ≠ c := fun h => (_L1.mp hxD).2 (by simp [h])
   have hyc : y ≠ c := fun h => (_L1.mp hyD).2 (by simp [h])
   have h1 : [u, v, c, x, y].Nodup := by
    simp only [_L16, List.nodup_nil, _L3, _L14, or_false, not_or] at h14 ⊢
    rcases h14 with ⟨⟨huv, hux, huy⟩, ⟨hvx, hvy⟩, hxy, _⟩
    exact ⟨⟨huv, huc, hux, huy⟩, ⟨hvc, hvx, hvy⟩, ⟨hxc.symm, hyc.symm⟩, by simp [hxy]⟩
   have h0 : ∀ z, z ∈ [u, v, c, x, y] ↔ z ∈ C := by
    intro z
    by_cases hzc : z = c
    · simp [hzc, hcC]
    · have : z ∈ [u, v, c, x, y] ↔ z ∈ [u, v, x, y] := by simp [hzc]
      rw [this, h6 z]; simp [hzc]
   have h17 := hg.2 [u, v, c, x, y] h1 h0
   have h15 := _d250 hcB (by simp [huc.symm, hvc.symm]) h7 h8
   rw [h16] at h17
   exact h15 (by simpa [_L0] using h17)
private lemma _d260 {C : Finset ℕ} {L : List ℕ}
 (hnd : L.Nodup) (h2 : ∀ x ∈ L, x ∈ C) (h1 : L.length = C.card) :
 ∀ x, x ∈ L ↔ x ∈ C := by
 have h3 : L.toFinset ⊆ C := fun x hx => h2 x (_L24.mp hx)
 have h0 : L.toFinset.card = C.card := by rw [_L92 hnd, h1]
 have heq : L.toFinset = C := _L87 h3 (by omega)
 intro x; rw [← _L24, heq]
private lemma _d261 {C : Finset ℕ} {P₁₄ : List ℕ} {w₀ : ℕ} {W_rest : List ℕ}
 (hC : C.card = 5) (h154 : P₁₄.length = 14)
 (h155 : (w₀ :: W_rest).Nodup) (h104 : W_rest.length = 4)
 (h105 : ∀ x ∈ w₀ :: W_rest, x ∈ C)
 (hg : GoodA C (P₁₄ ++ w₀ :: W_rest)) :
 P₁₄.count w₀ = 2 ∧
 ∃ T_w : List ℕ, ∃ dup dM v₀ v₁ x₁ x₂ : ℕ,
  [w₀, dup, dM, v₀, v₁].Nodup ∧
  (∀ z, z ∈ [w₀, dup, dM, v₀, v₁] ↔ z ∈ C) ∧
  T_w.Perm [w₀, dup, v₀, v₁] ∧
  ((x₁ = v₀ ∧ x₂ = v₁) ∨ (x₁ = v₁ ∧ x₂ = v₀)) ∧
  P₁₄ = T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] := by
 have h187 : w₀ ∈ C := h105 w₀ _L12; have h189 : w₀ ∉ W_rest := (_L16.mp h155).1; have h103 : W_rest.Nodup := (_L16.mp h155).2
 have h78 : ∀ x ∈ W_rest, x ∈ C := fun x hx => h105 x (_L67 _ hx)
 have hD : (C \ {w₀}).card = 4 := by rw [_d236 h187, hC]
 have h36 : ¬ P₁₄.count w₀ ≤ 1 := fun h =>
  _d259 hC h187 (by simpa [_L0] using hg)
   h103 h104 h78 h189 (by simp [h154, h104]) h
 have h66 : GoodA C ((P₁₄ ++ [w₀]) ++ W_rest) := by simpa [_L0] using hg
 have h85 := _d240 h66 h187 h189
 have h33 : (P₁₄ ++ [w₀]).filter (fun z => decide (z ≠ w₀)) =
  P₁₄.filter (fun z => decide (z ≠ w₀)) := by
  simp [_L18]
 rw [h33] at h85
 have h164 : P₁₄.count w₀ ≤ 2 := by
  have hm4 := m4_lb h85 hD; have hlf := _d210 P₁₄ w₀
  have h163 : P₁₄.filter (fun z => decide (z ∉ ({w₀} : Finset ℕ))) =
   P₁₄.filter (fun z => decide (z ≠ w₀)) := by simp [_L17]
  rw [h163] at hlf
  omega
 have h107 : P₁₄.count w₀ = 2 := by omega
 have h188 : w₀ ∈ P₁₄ := _L13.mp (by omega)
 obtain ⟨P_a, rest₁, h73, h145⟩ := split_first_mem h188
 have h57 : rest₁.count w₀ = 1 := by
  have h := congrArg (List.count w₀) h73
  simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
   _L9.mpr h145] at h
  omega
 obtain ⟨P_b, P_c, hr1, h146⟩ := split_first_mem (_L13.mp (by omega : 0 < rest₁.count w₀))
 have h147 : w₀ ∉ P_c := _L9.mp (by
  have h := congrArg (List.count w₀) hr1; simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte] at h
  omega)
 have h39 : P₁₄ = P_a ++ [w₀] ++ P_b ++ [w₀] ++ P_c := by rw [h73, hr1]; simp only [_L0]
 have h35 : P_a.length + P_b.length + P_c.length = 12 := by
  have h := congrArg List.length h39; simp only [_L5, _L15] at h; omega
 let W₁ := P_a ++ P_b ++ P_c
 have h53 : W₁.length = 12 := by simp [W₁]; omega
 have hww : decide (w₀ ≠ w₀) = false := by simp
 have h20 : P₁₄.filter (fun z => decide (z ≠ w₀)) = W₁ := by
  rw [h39]
  simp only [W₁, _L18, _L91, _L132, hww,
   _L103, ↓reduceIte, _L23,
   _d242 h145, _d242 h146, _d242 h147, _L0]
 have h120 : GoodA (C \ {w₀}) W₁ := h20 ▸ h85
 have h7 : GoodA C (P_a ++ ([w₀] ++ P_b ++ [w₀] ++ P_c ++ [w₀] ++ W_rest)) := by simpa [h39, _L0] using hg
 have h131 := _d239 h7 h187 h145
 have h34 : ([w₀] ++ P_b ++ [w₀] ++ P_c ++ [w₀] ++ W_rest).filter (fun z => decide (z ≠ w₀)) =
  P_b ++ P_c ++ W_rest := by
  simp only [_L0, _L28, _L91, _L18, hww,
   _L103, ↓reduceIte, _d242 h146, _d242 h147, _d242 h189]
 have h84 : GoodA (C \ {w₀}) (P_b ++ P_c ++ W_rest) := h34 ▸ h131
 have h41 : P_a.length ≤ 4 := by
  have hm4 := m4_lb h84 hD; simp only [_L5] at hm4; omega
 have h46 : P_c.length ≤ 5 := by
  by_contra hgt
  have h21 : (P_a ++ P_b).length ≤ 6 := by simp; omega
  have h22 : ∀ z ∈ P_a ++ P_b, z ∈ C \ {w₀} := fun z hz =>
   h120.1 z (by simp only [W₁, _L8] at hz ⊢; tauto)
  obtain ⟨u, v, x, y, huD, hvD, hxD, hyD, h166, h121, h87, h128⟩ :=
   _d258 hD h22 h21 h103
  have huw : u ≠ w₀ := fun h => (_L1.mp huD).2 (by simp [h])
  have hvw : v ≠ w₀ := fun h => (_L1.mp hvD).2 (by simp [h])
  have hxw : x ≠ w₀ := fun h => (_L1.mp hxD).2 (by simp [h])
  have hyw : y ≠ w₀ := fun h => (_L1.mp hyD).2 (by simp [h])
  have h37 : [u, v, w₀, x, y].Nodup := by
   simp only [_L16, List.nodup_nil, _L3, _L14, or_false, not_or] at h166 ⊢
   rcases h166 with ⟨⟨huv, hux, huy⟩, ⟨hvx, hvy⟩, hxy, _⟩
   exact ⟨⟨huv, huw, hux, huy⟩, ⟨hvw, hvx, hvy⟩, ⟨hxw.symm, hyw.symm⟩, by simp [hxy]⟩
  have h17 : ∀ z, z ∈ [u, v, w₀, x, y] ↔ z ∈ C := by
   intro z
   by_cases hzw : z = w₀
   · simp [hzw, h187]
   · have : z ∈ [u, v, w₀, x, y] ↔ z ∈ [u, v, x, y] := by simp [hzw]
     rw [this, h121 z]; simp [hzw]
  have h175 := hg.2 [u, v, w₀, x, y] h37 h17
  have h174 : P₁₄ ++ w₀ :: W_rest = P_a ++ [w₀] ++ P_b ++ [w₀] ++ P_c ++ [w₀] ++ W_rest := by rw [h39]; simp [_L0]
  rw [h174] at h175
  exact _d233 h147 h189 (by simp [huw.symm, hvw.symm])
   (by simp [hxw.symm, hyw.symm]) h87 h128 (by simpa [_L0] using h175)
 obtain ⟨T₄, U₀, V₀, dM, e, h77, h160, heD, h162, h110, _, _, _, _, h47, _⟩ :=
  _d216 (by omega : 2 ≤ (C \ {w₀}).card) h120
 let rest_d := U₀ ++ [e] ++ V₀
 have h15 : W₁ = T₄ ++ [dM] ++ rest_d := by simpa [rest_d, _L0] using h77
 have h101 : ((C \ {w₀}) \ {dM}).card = 3 := by rw [_d236 h160, hD]
 have hg_W1' : GoodA (C \ {w₀}) (T₄ ++ [dM] ++ rest_d) := h15 ▸ h120
 have h132 := _d239 (by simpa [_L0] using hg_W1') h160 h110
 have h65 : (dM :: rest_d).filter (fun z => decide (z ≠ dM)) =
  rest_d.filter (fun z => decide (z ≠ dM)) :=
  _L121 (by simp)
 rw [h65] at h132
 have h12 : T₄.length + 1 + rest_d.length = 12 := by have h := congrArg List.length h15; simp at h; omega
 have h6 : rest_d.count dM ≤ 1 := by
  have hm3 := m3_lb h132 h101; have hlf := _d210 rest_d dM
  have h163 : rest_d.filter (fun z => decide (z ∉ ({dM} : Finset ℕ))) =
   rest_d.filter (fun z => decide (z ≠ dM)) := by simp [_L17]
  rw [h163] at hlf
  omega
 have h5 : rest_d.count dM = 1 := by
  by_contra hne1
  have h171 : rest_d.count dM = 0 := by omega
  have h81 : dM ∉ rest_d := _L9.mp h171
  have h49 : T₄.length ≤ 4 := by
   have hm3 := m3_lb h132 h101
   have h64 : rest_d.filter (fun z => decide (z ≠ dM)) = rest_d :=
    _L63.mpr (fun z hz => decide_eq_true (fun h => h81 (h ▸ hz)))
   rw [h64] at hm3
   omega
  have h50 : ∀ z ∈ T₄, z ∈ (C \ {w₀}) \ {dM} := fun z hz => by
   have hzD : z ∈ C \ {w₀} := h120.1 z (by rw [h15]; simp [hz])
   exact _L1.mpr ⟨hzD, fun h => h110 (by simp only [_L17] at h; exact h ▸ hz)⟩
  obtain ⟨π₃, hπnd, hπiff, hπnot⟩ := _d255 h101 h50 (by omega)
  have h80 : dM ∉ π₃ := fun h => (_L1.mp ((hπiff dM).mp h)).2 (by simp)
  have h170 : (π₃ ++ [dM]).Nodup := _L29.mpr ⟨hπnd, _L22 dM,
   fun x hx y hy => by simp only [_L11] at hy; subst hy; exact fun h => h80 (h ▸ hx)⟩
  have h129 : ∀ z, z ∈ π₃ ++ [dM] ↔ z ∈ C \ {w₀} := fun z => by
   by_cases hzd : z = dM
   · simp [hzd, h160]
   · simp [hzd, hπiff]
  have h175 := h120.2 (π₃ ++ [dM]) h170 h129; rw [h15] at h175
  have h130 := _d16 h175
   (fun h => h81 (h.mem _L12))
  exact hπnot (_d195 h130 h80)
 obtain ⟨U₄, V₄, h88, h111⟩ := split_first_mem (_L13.mp (by omega : 0 < rest_d.count dM))
 have h112 : dM ∉ V₄ := _L9.mp (by
  have h := congrArg (List.count dM) h88; simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte] at h
  omega)
 have h9 : W₁ = T₄ ++ [dM] ++ U₄ ++ [dM] ++ V₄ := by rw [h15, h88]; simp [_L0]
 have ⟨h25, h28, h29, h52⟩ :=
  _d228 hD h160 (h9 ▸ h120) (by rw [← h9, h53]) h110 h111 h112
 have h40 : P_a.length ≤ 3 := by
  by_contra hgt3
  have h151 : P_a.length = 4 := by omega
  have h123 : (T₄ ++ [dM]).length = P_a.length := by simp [h25, h151]
  have h83 : P_a ++ (P_b ++ P_c) = (T₄ ++ [dM]) ++ (U₄ ++ [dM] ++ V₄) := by simpa [W₁, _L0] using h9
  obtain ⟨_, h42⟩ := _L83 h83 h123.symm
  have h115 : dM ∈ W_rest := by
   have h159 : dM ∈ C := (_L1.mp h160).1
   have h117 : dM ≠ w₀ := fun h => (_L1.mp h160).2 (by simp [h])
   have h158 := _d260 h155 h105 (by simp [h104, hC]) dM
   rcases _L3.mp (h158.mpr h159) with heq | hmemW
   · exact absurd heq h117
   · exact hmemW
  obtain ⟨W_a, W_b, h102, h113⟩ := split_first_mem h115
  have h114 : dM ∉ W_b := by
   have h168 := _L29.mp (h102 ▸ h103)
   intro h; exact h168.2.2 dM (by simp) dM h rfl
  have h56 : P_b ++ P_c ++ W_rest = U₄ ++ [dM] ++ (V₄ ++ W_a) ++ [dM] ++ W_b := by rw [h42, h102]; simp [_L0]
  have h79 : dM ∉ V₄ ++ W_a := by simp [h112, h113]
  have h31 : (U₄ ++ [dM] ++ (V₄ ++ W_a) ++ [dM] ++ W_b).length = 12 := by rw [← h56]; simp; omega
  have hst := _d228 hD h160 (h56 ▸ h84) h31 h111 h79 h114; omega
 obtain ⟨T_rem, h14, h8, _⟩ := _d226
  (show W₁ = P_a ++ (P_b ++ P_c) by simp [W₁, _L0])
  (show W₁ = T₄ ++ ([dM] ++ U₄ ++ [dM] ++ V₄) by simpa [_L0] using h9)
  (by simp [h28, h29]; omega)
 have h109 : dM ∉ P_a := fun h => h110 (by rw [h14]; exact _L65 _ h)
 have h44 : P_c.length = 5 := by
  by_contra hne5
  have h45 : P_c.length ≤ 4 := by omega
  have h23 : ((P_c ++ W_rest).filter (fun z => decide (z ≠ dM))).length ≤ 6 := by
   have h32 : dM ∈ W_rest := by
    have h159 : dM ∈ C := (_L1.mp h160).1
    have h117 : dM ≠ w₀ := fun h => (_L1.mp h160).2 (by simp [h])
    rcases _L3.mp
     ((_d260 h155 h105 (by simp [h104, hC]) dM).mpr h159) with heq | hmemW
    · exact absurd heq h117
    · exact hmemW
   have h10 : (W_rest.filter (fun z => decide (z ≠ dM))).length = 3 := by
    have h1 := _d210 W_rest dM
    have h64 : W_rest.filter (fun z => decide (z ∉ ({dM} : Finset ℕ))) =
     W_rest.filter (fun z => decide (z ≠ dM)) := by simp [_L17]
    rw [h64] at h1
    have h108 : W_rest.count dM = 1 :=
     _L39 (_d238 h103 dM) (_L13.mpr h32)
    omega
   have h0 : (P_c.filter (fun z => decide (z ≠ dM))).length ≤ 3 := by
    by_cases h152 : P_c.length = 4
    · have h61 : P_b.length = (T_rem ++ [dM] ++ U₄).length := by
       have h1 := congrArg List.length h8; simp only [_L5, _L15] at h1 ⊢; omega
      obtain ⟨_, h43⟩ := _L83 (by simpa [_L0] using h8) h61
      rw [h43]
      have hdd : decide (dM ≠ dM) = false := by simp
      simp only [_L91, hdd, _L103, ↓reduceIte,
       _d242 h112]
      omega
    · have : (P_c.filter (fun z => decide (z ≠ dM))).length ≤ P_c.length := _L96 _ _
      omega
   simp only [_L18, _L5]
   omega
  have h24 : ∀ z ∈ (P_c ++ W_rest).filter (fun z => decide (z ≠ dM)), z ∈ (C \ {w₀}) \ {dM} := by
   intro z hz; rw [_L37] at hz; have hzd : z ≠ dM := of_decide_eq_true hz.2
   have h197 : z ≠ w₀ := by
    rcases _L8.mp hz.1 with h | h
    · exact fun heq => h147 (heq ▸ h)
    · exact fun heq => h189 (heq ▸ h)
   have hzC : z ∈ C := by
    rcases _L8.mp hz.1 with h | h
    · exact (_L1.mp (h120.1 z (by simp only [W₁, _L8]; tauto))).1
    · exact h78 z h
   exact _L1.mpr ⟨_L1.mpr ⟨hzC, by simp [h197]⟩, by simp [hzd]⟩
  obtain ⟨π₃, hπnd, hπiff, hπnot⟩ := _d255 h101 h24 h23
  have h80 : dM ∉ π₃ := fun h => (_L1.mp ((hπiff dM).mp h)).2 (by simp)
  have h94 : w₀ ∉ π₃ := fun h => (_L1.mp (_L1.mp ((hπiff w₀).mp h)).1).2 (by simp)
  have h167 : ([dM, w₀] ++ π₃).Nodup := by
   rw [_L29]
   have h117 : dM ≠ w₀ := fun h => (_L1.mp h160).2 (by simp [h])
   refine ⟨by simp [h117], hπnd, fun x hx y hy => ?_⟩
   simp only [_L3, _L14, or_false] at hx
   rcases hx with rfl | rfl
   · exact fun h => h80 (h ▸ hy)
   · exact fun h => h94 (h ▸ hy)
  have h122 : ∀ z, z ∈ [dM, w₀] ++ π₃ ↔ z ∈ C := fun z => by
   by_cases hzd : z = dM
   · simp [hzd, (_L1.mp h160).1]
   · by_cases hzw : z = w₀
     · simp [hzw, h187]
     · simp [hzd, hzw, hπiff]
  have h175 := hg.2 ([dM, w₀] ++ π₃) h167 h122
  have h174 : P₁₄ ++ w₀ :: W_rest = (P_a ++ [w₀] ++ P_b) ++ ([w₀] ++ P_c ++ [w₀] ++ W_rest) := by rw [h39]; simp [_L0]
  rw [h174] at h175
  have h16 : ¬ [dM, w₀].Sublist (P_a ++ [w₀] ++ P_b) := by
   intro hs
   have h172 : ([w₀] ++ [dM]).Sublist (P_b.reverse ++ [w₀] ++ P_a.reverse) := by simpa [_L0] using _L57.mpr hs
   exact _d249 (by simpa using h146)
    (fun h => h109 (_L42.mp (h.mem _L12))) h172
  have h176 := _d15 h175 h16
  have h141 : π₃.Sublist (P_c ++ W_rest) := by
   have h1 := _d246 (by simpa [_L0] using h176) h94
   have h2 := _d243 h1 h94
   have h63 : (P_c ++ w₀ :: W_rest).filter (fun x => decide (x ≠ w₀)) = P_c ++ W_rest := by
    have h1 : P_c ++ w₀ :: W_rest = P_c ++ [w₀] ++ W_rest := by simp
    rw [h1]
    simp only [_L18, _L91, _L132, hww,
     _L103, ↓reduceIte, _L25,
     _d242 h147, _d242 h189]
   rwa [h63] at h2
  exact hπnot (_d243 h141 h80)
 rcases U₄ with _ | ⟨y₀, _ | ⟨y₁, _ | ⟨y₂, _ | ⟨u₃, _ | _⟩⟩⟩⟩ <;> simp at h28
 rcases V₄ with _ | ⟨v₀, _ | ⟨v₁, _ | ⟨v₂, _ | _⟩⟩⟩ <;> simp at h29
 have h11 : P_b.length = (T_rem ++ [dM, y₀, y₁, y₂]).length := by
  have h1 := congrArg List.length h8; simp only [_L5, _L34, _L78] at h1 ⊢; omega
 obtain ⟨h74, h75⟩ := _L83 (by simpa [_L0] using h8) h11
 have h93 : v₀ ∈ (C \ {w₀}) \ {dM} ∧ v₁ ∈ (C \ {w₀}) \ {dM} ∧ v₂ ∈ (C \ {w₀}) \ {dM} := by
  have hm : ∀ x ∈ [v₀, v₁, v₂], x ∈ (C \ {w₀}) \ {dM} := fun x hx => by
   have hxD : x ∈ C \ {w₀} := h120.1 x (by rw [h9]; simp [hx])
   exact _L1.mpr ⟨hxD, fun h => h112 (by simp only [_L17] at h; exact h ▸ hx)⟩
  exact ⟨hm v₀ (by simp), hm v₁ (by simp), hm v₂ (by simp)⟩
 have ⟨h181, h184, h186⟩ := h93
 have h144 : [v₀, v₁, v₂].Nodup := by
  have h178 : v₀ ≠ v₁ := fun h => by
   have := (h52 v₀ (_L1.mp h181).1 (fun he => (_L1.mp h181).2 (by simp [he]))).2
   simp [_L64, h] at this
  have h179 : v₀ ≠ v₂ := fun h => by
   have := (h52 v₀ (_L1.mp h181).1 (fun he => (_L1.mp h181).2 (by simp [he]))).2
   simp [_L64, h] at this
  have h182 : v₁ ≠ v₂ := fun h => by
   have := (h52 v₁ (_L1.mp h184).1 (fun he => (_L1.mp h184).2 (by simp [he]))).2
   simp [_L64, h] at this; omega
  simp [h178, h179, h182]
 have h92 : ∀ z, z ∈ [v₀, v₁, v₂] ↔ z ∈ (C \ {w₀}) \ {dM} :=
  _d260 h144 (fun x hx => by
   simp only [_L3, _L14, or_false] at hx
   rcases hx with rfl | rfl | rfl <;> [exact h93.1; exact h93.2.1; exact h93.2.2]) (by simp [h101])
 have h67 : u₃ ∈ (C \ {w₀}) \ {dM} := by
  have hxD : u₃ ∈ C \ {w₀} := h120.1 u₃ (by rw [h9]; simp)
  exact _L1.mpr ⟨hxD, fun h => h111 (by simp only [_L17] at h; exact h ▸ (by simp))⟩
 let W_rest' := W_rest.filter (fun z => decide (z ≠ dM))
 have h54 : W_rest'.Nodup := h103.filter _
 have h19 : ∀ π₃ : List ℕ, π₃.Nodup → (∀ z, z ∈ π₃ ↔ z ∈ (C \ {w₀}) \ {dM}) →
  π₃.Sublist ([u₃, v₀, v₁, v₂] ++ W_rest') := by
  intro π₃ hπnd hπiff
  have h80 : dM ∉ π₃ := fun h => (_L1.mp ((hπiff dM).mp h)).2 (by simp)
  have h94 : w₀ ∉ π₃ := fun h => (_L1.mp (_L1.mp ((hπiff w₀).mp h)).1).2 (by simp)
  have h167 : ([dM, w₀] ++ π₃).Nodup := by
   rw [_L29]
   have h117 : dM ≠ w₀ := fun h => (_L1.mp h160).2 (by simp [h])
   refine ⟨by simp [h117], hπnd, fun x hx y hy => ?_⟩
   simp only [_L3, _L14, or_false] at hx
   rcases hx with rfl | rfl <;> [exact fun h => h80 (h ▸ hy); exact fun h => h94 (h ▸ hy)]
  have h122 : ∀ z, z ∈ [dM, w₀] ++ π₃ ↔ z ∈ C := fun z => by
   by_cases hzd : z = dM
   · simp [hzd, (_L1.mp h160).1]
   · by_cases hzw : z = w₀
     · simp [hzw, h187]
     · simp [hzd, hzw, hπiff]
  have h175 := hg.2 ([dM, w₀] ++ π₃) h167 h122
  have h174 : P₁₄ ++ w₀ :: W_rest = (P_a ++ [w₀] ++ P_b) ++ ([w₀] ++ P_c ++ [w₀] ++ W_rest) := by rw [h39]; simp [_L0]
  rw [h174] at h175
  have h16 : ¬ [dM, w₀].Sublist (P_a ++ [w₀] ++ P_b) := by
   intro hs
   have h172 : ([w₀] ++ [dM]).Sublist (P_b.reverse ++ [w₀] ++ P_a.reverse) := by simpa [_L0] using _L57.mpr hs
   exact _d249 (by simpa using h146)
    (fun h => h109 (_L42.mp (h.mem _L12))) h172
  have h176 := _d15 h175 h16
  have h141 : π₃.Sublist (P_c ++ W_rest) := by
   have h1 := _d246 (by simpa [_L0] using h176) h94
   have h2 := _d243 h1 h94
   have h63 : (P_c ++ w₀ :: W_rest).filter (fun x => decide (x ≠ w₀)) = P_c ++ W_rest := by
    have h1w : P_c ++ w₀ :: W_rest = P_c ++ [w₀] ++ W_rest := by simp
    rw [h1w]
    simp only [_L18, _L91, _L132, hww,
     _L103, ↓reduceIte, _L25,
     _d242 h147, _d242 h189]
   rwa [h63] at h2
  have h137 := _d243 h141 h80
  have h153 : P_c.filter (fun x => decide (x ≠ dM)) = [u₃, v₀, v₁, v₂] := by
   rw [h75]
   have h177 : u₃ ≠ dM := fun h => h111 (by simp [h])
   have h180 : v₀ ≠ dM := fun h => h112 (by simp [h])
   have h183 : v₁ ≠ dM := fun h => h112 (by simp [h])
   have h185 : v₂ ≠ dM := fun h => h112 (by simp [h])
   simp [h177, h180, h183, h185]
  rw [_L18, h153] at h137
  exact h137
 have h178 : v₀ ≠ v₁ := fun h => by have := h144; simp [h] at this
 have h179 : v₀ ≠ v₂ := fun h => by have := h144; simp [h] at this
 have h182 : v₁ ≠ v₂ := fun h => by have := h144; simp [h] at this
 have h91 : u₃ = v₂ := by
  by_contra hne
  have h86 := (h92 u₃).mpr h67; simp only [_L3, _L14, or_false] at h86
  have h133 : ∃ r, u₃ ≠ r ∧ r ≠ v₂ ∧ ∀ z, z ∈ [u₃, r, v₂] ↔ z ∈ [v₀, v₁, v₂] := by
   rcases h86 with rfl | rfl | rfl
   · exact ⟨v₁, h178, h182, fun z => by simp⟩
   · exact ⟨v₀, h178.symm, h179, fun z => by simp; tauto⟩
   · exact absurd rfl hne
  obtain ⟨r, hur, h173, h134⟩ := h133
  have h126 : [v₂, u₃, r].Nodup := by
   simp only [_L16, List.nodup_nil, _L3, _L14, or_false,
    not_false_eq_true, and_true, not_or]
   exact ⟨⟨Ne.symm hne, Ne.symm h173⟩, hur⟩
  have h127 : [v₂, r, u₃].Nodup := by
   simp only [_L16, List.nodup_nil, _L3, _L14, or_false,
    not_false_eq_true, and_true, not_or]
   exact ⟨⟨Ne.symm h173, Ne.symm hne⟩, Ne.symm hur⟩
  have h89 := h19 [v₂, u₃, r] h126 (fun z => by
   rw [← h92 z, ← h134 z]; simp only [_L3, _L14, or_false]
   exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
  have h90 := h19 [v₂, r, u₃] h127 (fun z => by
   rw [← h92 z, ← h134 z]; simp only [_L3, _L14, or_false]
   exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
  have h68 : v₂ ∉ [u₃, v₀, v₁] := by rcases h86 with rfl | rfl | rfl <;> first | exact absurd rfl hne | simp [h179.symm, h182.symm]
  have hfa : [u₃, r].Sublist W_rest' := by
   have h1 : ([v₂] ++ [u₃, r]).Sublist ([u₃, v₀, v₁] ++ ([v₂] ++ W_rest')) := by simpa [_L0] using h89
   have h2 := _d15 h1 (fun h => h68 (h.mem _L12))
   exact _d247 (by simpa using h2) hne
  have hfb : [r, u₃].Sublist W_rest' := by
   have h1 : ([v₂] ++ [r, u₃]).Sublist ([u₃, v₀, v₁] ++ ([v₂] ++ W_rest')) := by simpa [_L0] using h90
   have h2 := _d15 h1 (fun h => h68 (h.mem _L12))
   exact _d247 (by simpa using h2) h173
  exact _d218 hur
   (_d238 h54 u₃) (_d238 h54 r) ⟨hfa, hfb⟩
 subst h91; let dup := u₃
 have h119 : ∀ π₃ : List ℕ, π₃.Nodup → (∀ z, z ∈ π₃ ↔ z ∈ (C \ {w₀}) \ {dM}) →
  π₃.Sublist [y₀, y₁, y₂, dup, v₀, v₁, dup] := by
  intro π₃ hπnd hπiff
  have h80 : dM ∉ π₃ := fun h => (_L1.mp ((hπiff dM).mp h)).2 (by simp)
  have h175 := h120.2 ([dM] ++ π₃) (by simp [hπnd, h80]) (fun z => by
   by_cases hzd : z = dM <;> simp [hzd, h160, hπiff])
  rw [h9] at h175
  have hsub' : ([dM] ++ π₃).Sublist (T₄ ++ ([dM] ++ [y₀, y₁, y₂, dup, dM, v₀, v₁, dup])) := by simpa [_L0] using h175
  have h176 := _d15 hsub' (fun h => h110 (h.mem _L12))
  have h1 := _d246 (by simpa using h176) h80
  have h2 := _d243 h1 h80
  have h180 : v₀ ≠ dM := fun h => h112 (by simp [h])
  have h183 : v₁ ≠ dM := fun h => h112 (by simp [h])
  have h118 : dup ≠ dM := fun h => h112 (by simp [dup, h])
  have h192 : y₀ ≠ dM := fun h => h111 (by simp [h])
  have h194 : y₁ ≠ dM := fun h => h111 (by simp [h])
  have h195 : y₂ ≠ dM := fun h => h111 (by simp [h])
  simpa [_L91, h192, h194, h195, h118, h180, h183] using h2
 have h180 : v₀ ≠ dup := h179; have h183 : v₁ ≠ dup := h182
 have h142 : v₀ ∈ [y₀, y₁, y₂] := by
  by_contra h169
  have hnd : [v₀, dup, v₁].Nodup := by simp [h180, h178, h183.symm]
  have h175 := h119 [v₀, dup, v₁] hnd (fun z => by
   rw [← h92 z]; simp only [dup, _L3, _L14, or_false]
   exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
  have h1 := _d15
   (show ([v₀] ++ [dup, v₁]).Sublist ([y₀, y₁, y₂, dup] ++ [v₀, v₁, dup]) by simpa using h175)
   (fun h => h169 (by have hm := h.mem _L12; simp [h180] at hm; simpa using hm))
  have h2 := _d247 h1 h180.symm; have h3 := _d247 h2 h183.symm; have h165 := h3.length_le; simp at h165
 have h143 : v₁ ∈ [y₀, y₁, y₂] := by
  by_contra h169
  have hnd : [v₁, v₀, dup].Nodup := by simp [h178.symm, h183, h180]
  have h175 := h119 [v₁, v₀, dup] hnd (fun z => by
   rw [← h92 z]; simp only [dup, _L3, _L14, or_false]
   exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
  have h1 := _d15
   (show ([v₁] ++ [v₀, dup]).Sublist ([y₀, y₁, y₂, dup, v₀] ++ [v₁, dup]) by simpa using h175)
   (fun h => h169 (by have hm := h.mem _L12; simp [h183, h178.symm] at hm; simpa using hm))
  have h2 := _d247 h1 h178; have h165 := h2.length_le; simp at h165
 have h82 : dup ∈ [y₀, y₁, y₂] := by
  by_contra h169
  have hnd : [dup, v₁, v₀].Nodup := by simp [h183.symm, h180.symm, h178.symm]
  have h175 := h119 [dup, v₁, v₀] hnd (fun z => by
   rw [← h92 z]; simp only [dup, _L3, _L14, or_false]
   exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩)
  have h1 := _d15
   (show ([dup] ++ [v₁, v₀]).Sublist ([y₀, y₁, y₂] ++ [dup, v₀, v₁, dup]) by simpa using h175)
   (fun h => h169 (h.mem _L12))
  have h2 := _d247 h1 h183; have h3 := _d247 h2 h178.symm; have h4 := List.cons_sublist_cons.mp h3; have : v₀ ∈ [dup] := h4.mem _L12; simp [h180] at this
 have h72 : [y₀, y₁, y₂].Perm [dup, v₀, v₁] := by
  have h38 : ({dup, v₀, v₁} : Finset ℕ) ⊆ [y₀, y₁, y₂].toFinset := by
   intro z hz; simp only [_L26, _L17, _L24] at hz ⊢
   rcases hz with rfl | rfl | rfl <;> assumption
  have h3 : ({dup, v₀, v₁} : Finset ℕ).card = 3 := by rw [_L72 (by simp [h180.symm, h183.symm]), _L30 h178]
  have hc3 : 3 ≤ [y₀, y₁, y₂].toFinset.card := h3 ▸ _L36 h38
  have h190 : y₀ ≠ y₁ := fun h => by
   have hc2 : [y₀, y₁, y₂].toFinset.card ≤ 2 := by
    rw [_L104, _L104, _L104, List.toFinset_nil, h,
     Finset.insert_idem]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
   omega
  have h191 : y₀ ≠ y₂ := fun h => by
   have hc2 : [y₀, y₁, y₂].toFinset.card ≤ 2 := by
    rw [_L104, _L104, _L104, List.toFinset_nil, h,
     Finset.insert_comm y₂ y₁, Finset.insert_idem]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
   omega
  have h193 : y₁ ≠ y₂ := fun h => by
   have hc2 : [y₀, y₁, y₂].toFinset.card ≤ 2 := by
    rw [_L104, _L104, _L104, List.toFinset_nil, h,
     Finset.insert_idem]
    exact le_trans (Finset.card_insert_le _ _) (by simp)
   omega
  have h149 : [y₀, y₁, y₂].Nodup := by simp [h190, h191, h193]
  have h60 : [dup, v₀, v₁].Nodup := by simp [h180.symm, h183.symm, h178]
  have heq : ({dup, v₀, v₁} : Finset ℕ) = [y₀, y₁, y₂].toFinset :=
   _L87 h38 (by rw [_L92 h149]; simp [h3])
  exact (List.perm_ext_iff_of_nodup h149 h60).mpr fun z => by
   have : z ∈ [y₀, y₁, y₂] ↔ z ∈ ({dup, v₀, v₁} : Finset ℕ) := by rw [heq, _L24]
   simpa using this
 have h96 : y₀ = dup := by
  by_contra h97
  have h70 : y₀ ∈ [dup, v₀, v₁] := h72.mem_iff.mp _L12; simp only [_L3, _L14, or_false] at h70
  have h150 : ∃ z, z ≠ y₀ ∧ z ≠ dup ∧ z ∈ (C \ {w₀}) \ {dM} ∧
   (∀ q, q ∈ [z, dup, y₀] ↔ q ∈ [v₀, v₁, dup]) := by
   rcases h70 with h | rfl | rfl
   · exact absurd h h97
   · exact ⟨v₁, h178.symm, h183, h184, fun q => by
      simp only [dup, _L3, _L14, or_false]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
       fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
   · exact ⟨v₀, h178, h180, h181, fun q => by
      simp only [dup, _L3, _L14, or_false]
      exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp,
       fun h => by rcases h with rfl | rfl | rfl <;> simp⟩⟩
  obtain ⟨z, h198, hzd, h99, h98⟩ := h150
  have h71 : y₀ ∉ [y₁, y₂, dup] := by
   have h149 : [y₀, y₁, y₂].Nodup := h72.nodup_iff.mpr (by simp [h180.symm, h183.symm, h178])
   have h95 := (_L16.mp h149).1; simp only [_L3, _L14, or_false, h97, or_false]
   rintro (rfl | rfl) <;> exact h95 (by simp)
  have h148 : y₀ ∈ (C \ {w₀}) \ {dM} := by
   rcases h70 with h | rfl | rfl
   · exact absurd h h97
   · exact h181
   · exact h184
  have h51 : ∀ a₁ a₂ : ℕ, [a₁, a₂].Perm [z, dup] → [a₁, a₂].Sublist T₄ := by
   intro a₁ a₂ hpa
   have h30 : (a₁ = z ∨ a₁ = dup) ∧ (a₂ = z ∨ a₂ = dup) := by
    have h1 := hpa.mem_iff.mp _L12
    have h2 := hpa.mem_iff.mp (show a₂ ∈ [a₁, a₂] by simp)
    simp only [_L3, _L14, or_false] at h1 h2
    exact ⟨h1, h2⟩
   have h55 : a₁ ≠ a₂ := by
    have := hpa.nodup_iff.mpr (by simp [hzd])
    simp at this; exact this
   have h106 : a₁ ≠ y₀ ∧ a₂ ≠ y₀ := ⟨by
    rcases h30.1 with rfl | rfl
    · exact h198
    · exact Ne.symm h97, by
    rcases h30.2 with rfl | rfl
    · exact h198
    · exact Ne.symm h97⟩
   have h116 : a₁ ≠ dM ∧ a₂ ≠ dM ∧ y₀ ≠ dM := by
    have h156 : a₁ ∈ (C \ {w₀}) \ {dM} := by rcases h30.1 with rfl | rfl <;> [exact h99; exact h186]
    have h157 : a₂ ∈ (C \ {w₀}) \ {dM} := by rcases h30.2 with rfl | rfl <;> [exact h99; exact h186]
    exact ⟨fun h => (_L1.mp h156).2 (by simp [h]),
     fun h => (_L1.mp h157).2 (by simp [h]),
     fun h => (_L1.mp h148).2 (by simp [h])⟩
   have h166 : [a₁, a₂, y₀, dM].Nodup := by simp [h55, h106.1, h106.2, h116.1, h116.2.1, h116.2.2]
   have h121 : ∀ q, q ∈ [a₁, a₂, y₀, dM] ↔ q ∈ C \ {w₀} := fun q => by
    by_cases hqd : q = dM
    · simp [hqd, h160]
    · have hq3 : q ∈ [a₁, a₂, y₀] ↔ q ∈ [v₀, v₁, dup] := by
       have h1 : q ∈ [a₁, a₂] ↔ q ∈ [z, dup] := hpa.mem_iff; have h2 := h98 q; simp only [_L3, _L14, or_false] at h1 h2 ⊢
       constructor
       · rintro (rfl | rfl | rfl)
         · exact h2.mp (by rw [← or_assoc]; left; exact h1.mp (Or.inl rfl))
         · exact h2.mp (by rw [← or_assoc]; left; exact h1.mp (Or.inr rfl))
         · exact h2.mp (by simp)
       · intro hq
         rcases h2.mpr hq with rfl | rfl | rfl
         · have := h1.mpr (Or.inl rfl); rcases this with h | h <;> simp [h]
         · have := h1.mpr (Or.inr rfl); rcases this with h | h <;> simp [h]
         · simp
      have : q ∈ [a₁, a₂, y₀, dM] ↔ q ∈ [a₁, a₂, y₀] := by simp [hqd]
      rw [this, hq3, show ∀ w, w ∈ [v₀, v₁, dup] ↔ w ∈ [v₀, v₁, u₃] from fun _ => by simp [dup], h92]
      simp [_L1, _L17, hqd]
   have h175 := h120.2 [a₁, a₂, y₀, dM] h166 h121; rw [h9] at h175
   have h135 : ([a₁, a₂, y₀] ++ [dM]).Sublist
    ((T₄ ++ [dM] ++ [y₀, y₁, y₂, dup]) ++ [dM] ++ [v₀, v₁, dup]) := by
    simpa [dup, _L0] using h175
   have h136 := _d16 h135 (fun h => by
    have hm := h.mem _L12
    exact h112 (by simpa [dup] using hm))
   have h137 := _d195 h136 (by
    simp [Ne.symm h116.1, Ne.symm h116.2.1, Ne.symm h116.2.2])
   have h138 := _d243 (c := dM) h137 (by
    simp [Ne.symm h116.1, Ne.symm h116.2.1, Ne.symm h116.2.2])
   have hdd : decide (dM ≠ dM) = false := by simp
   have h161 : dM ∉ [y₀, y₁, y₂, dup] := by simpa [dup] using h111
   have h62 : (T₄ ++ [dM] ++ [y₀, y₁, y₂, dup]).filter (fun q => decide (q ≠ dM)) =
    T₄ ++ [y₀, y₁, y₂, dup] := by
    simp only [_L18, _L91, _L132, hdd,
     _L103, ↓reduceIte, _L25,
     _d242 h110, _d242 h161]
   rw [h62] at h138
   have h139 : (([a₁, a₂] ++ [y₀]) : List ℕ).Sublist ((T₄ ++ [y₀]) ++ [y₁, y₂, dup]) := by simpa [_L0] using h138
   have h140 := _d16 h139 (fun h => h71 (h.mem _L12))
   exact _d195 h140 (by
    simp [Ne.symm h106.1, Ne.symm h106.2])
  exact _d218 hzd
   (Nat.le_of_eq (h52 z (_L1.mp h99).1
    (fun h => (_L1.mp h99).2 (by simp [h]))).1)
   (Nat.le_of_eq (h52 dup (_L1.mp h186).1
    (fun h => (_L1.mp h186).2 (by simp [dup, h]))).1)
   ⟨h51 z dup (List.Perm.refl _), h51 dup z (List.Perm.swap _ _ _)⟩
 subst h96; have h18 : [y₁, y₂].Perm [v₀, v₁] := (List.perm_cons dup).mp h72
 have h13 : (y₁ = v₀ ∧ y₂ = v₁) ∨ (y₁ = v₁ ∧ y₂ = v₀) := by
  have hm1 := h18.mem_iff.mp _L12
  have hm2 := h18.mem_iff.mp (show y₂ ∈ [y₁, y₂] by simp)
  have h125 : [y₁, y₂].Nodup := h18.nodup_iff.mpr (by simp [h178])
  have h196 : y₁ ≠ y₂ := by simp at h125; exact h125
  simp only [_L3, _L14, or_false] at hm1 hm2
  rcases hm1 with rfl | rfl <;> rcases hm2 with h2 | h2
  · exact absurd h2.symm h196
  · left; exact ⟨rfl, h2⟩
  · right; exact ⟨rfl, h2⟩
  · exact absurd h2.symm h196
 let T_w := P_a ++ [w₀] ++ T_rem
 have h27 : T_w.Perm [w₀, dup, v₀, v₁] := by
  have h1 : T_w.Perm (w₀ :: (P_a ++ T_rem)) := by simp [T_w, _L0]
  have h26 : T₄.Perm [dup, v₀, v₁] := by
   have h76 : T₄.Nodup := _L152.mpr fun q => by
    by_cases hqD : q ∈ C \ {w₀}
    · by_cases hqd : q = dM
      · simp [hqd, _L9.mpr h110]
      · exact Nat.le_of_eq (h52 q hqD hqd).1
    · have h169 : q ∉ T₄ := fun h => hqD (h120.1 q (by rw [h9]; simp [h]))
      rw [_L9.mpr h169]; exact Nat.zero_le 1
   have h48 : ∀ q, q ∈ T₄ ↔ q ∈ [dup, v₀, v₁] := fun q => by
    have hqp : q ∈ [dup, v₀, v₁] ↔ q ∈ [v₀, v₁, y₀] := by
     simp only [dup, _L3, _L14, or_false]
     exact ⟨by rintro (rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl) <;> simp⟩
    rw [hqp, h92 q, _L1, _L17]
    constructor
    · intro hqT
      have hqD : q ∈ C \ {w₀} := h120.1 q (by rw [h9]; simp [hqT])
      exact ⟨hqD, fun h => h110 (h ▸ hqT)⟩
    · rintro ⟨hqD, hqd⟩
      exact _L13.mp ((h52 q hqD hqd).1 ▸ Nat.one_pos)
   have h100 : [dup, v₀, v₁].Nodup := by simp [dup, Ne.symm h180, Ne.symm h183, h178]
   exact (List.perm_ext_iff_of_nodup h76 h100).mpr h48
  rw [← h14] at h1
  exact h1.trans (List.Perm.cons w₀ h26)
 refine ⟨h107, T_w, dup, dM, v₀, v₁, y₁, y₂, ?_, ?_, h27, h13, ?_⟩
 · have h69 : w₀ ∉ [dup, dM, v₀, v₁] := by
    intro h; simp only [_L3, _L14, or_false] at h
    rcases h with rfl | rfl | rfl | rfl
    · exact (_L1.mp (_L1.mp h186).1).2 (by simp)
    · exact (_L1.mp h160).2 (by simp)
    · exact (_L1.mp (_L1.mp h181).1).2 (by simp)
    · exact (_L1.mp (_L1.mp h184).1).2 (by simp)
   have h59 : dM ∉ [v₀, v₁] := fun h => by
    simp only [_L3, _L14, or_false] at h
    rcases h with rfl | rfl
    · exact (_L1.mp h181).2 (by simp)
    · exact (_L1.mp h184).2 (by simp)
   have h58 : dM ≠ dup := fun h => (_L1.mp h186).2 (by simp [dup, h])
   simp [h69, Ne.symm h58, h59, Ne.symm h180, Ne.symm h183, h178]
 · intro z
   by_cases hzw : z = w₀
   · simp [hzw, h187]
   · by_cases hzd : z = dM
     · simp [hzd, (_L1.mp h160).1]
     · have h124 : z ∈ [w₀, dup, dM, v₀, v₁] ↔ z ∈ [v₀, v₁, dup] := by
        simp only [_L3, _L14, or_false, hzw, hzd, false_or]
        exact ⟨fun h => by rcases h with rfl | rfl | rfl <;> simp [dup],
         fun h => by rcases h with rfl | rfl | rfl <;> simp [dup]⟩
       rw [h124, show ∀ q, q ∈ [v₀, v₁, dup] ↔ q ∈ [v₀, v₁, y₀] from fun _ => by simp [dup], h92]
       simp [hzw, hzd]
 · rw [h39, h74, h75]
   simp [T_w, dup, _L0]
private lemma _d262 {C : Finset ℕ} {b x y u v : ℕ} {π₃ : List ℕ}
 (hbC : b ∉ C) (hxC : x ∈ C) (hyC : y ∈ C)
 (h1 : (u = x ∧ v = y) ∨ (u = y ∧ v = x)) (hxy : x ≠ y)
 (hπnd : π₃.Nodup) (hπiff : ∀ z, z ∈ π₃ ↔ z ∈ C \ {x, y}) :
 (π₃ ++ [b, u, v]).Nodup ∧ (∀ z, z ∈ π₃ ++ [b, u, v] ↔ z ∈ insert b C) ∧
  u ≠ b ∧ v ≠ b ∧ u ∉ π₃ ∧ v ∉ π₃ := by
 have huC : u ∈ C := by rcases h1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
 have hvC : v ∈ C := by rcases h1 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
 have huv : u ≠ v := by rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]
 have h0 : u ∉ π₃ ∧ v ∉ π₃ := by
  have : ∀ w, w = x ∨ w = y → w ∉ π₃ := fun w hw hm =>
   (_L1.mp ((hπiff w).mp hm)).2 (by simp [hw])
  rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
   [exact ⟨this _ (Or.inl rfl), this _ (Or.inr rfl)⟩; exact ⟨this _ (Or.inr rfl), this _ (Or.inl rfl)⟩]
 have h2 : b ∉ π₃ := fun h => hbC (_L1.mp ((hπiff b).mp h)).1
 have hub : u ≠ b := fun h => hbC (h ▸ huC)
 have hvb : v ≠ b := fun h => hbC (h ▸ hvC)
 have hnd : (π₃ ++ [b, u, v]).Nodup := by
  rw [_L29]
  refine ⟨hπnd, by simp [hub.symm, hvb.symm, huv], fun z hz w hw => ?_⟩
  simp only [_L3, _L14, or_false] at hw
  rcases hw with rfl | rfl | rfl <;> [exact fun h => h2 (h ▸ hz);
   exact fun h => h0.1 (h ▸ hz); exact fun h => h0.2 (h ▸ hz)]
 have h3 : ∀ z, z ∈ π₃ ++ [b, u, v] ↔ z ∈ insert b C := fun z => by
  by_cases hzb : z = b
  · simp [hzb]
  · simp only [_L8, _L3, _L14, or_false, _L26, hzb, false_or]
    constructor
    · rintro (h | rfl | rfl)
      · exact (_L1.mp ((hπiff z).mp h)).1
      · exact huC
      · exact hvC
    · intro hzC
      by_cases hzx : z = x
      · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hzx]
      · by_cases hzy : z = y
        · rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hzy]
        · left; exact (hπiff z).mpr (_L1.mpr ⟨hzC, by simp [hzx, hzy]⟩)
 exact ⟨hnd, h3, hub, hvb, h0.1, h0.2⟩
private lemma _d263 {C : Finset ℕ} {b x y u v : ℕ} {σ₃ : List ℕ}
 (hbC : b ∉ C) (hxC : x ∈ C) (hyC : y ∈ C)
 (h0 : (u = x ∧ v = y) ∨ (u = y ∧ v = x)) (hxy : x ≠ y)
 (hσnd : σ₃.Nodup) (hσiff : ∀ z, z ∈ σ₃ ↔ z ∈ C \ {x, y}) :
 ([u, v] ++ [b] ++ σ₃).Nodup ∧ (∀ z, z ∈ [u, v] ++ [b] ++ σ₃ ↔ z ∈ insert b C) ∧
  u ≠ b ∧ v ≠ b ∧ b ∉ σ₃ := by
 have huC : u ∈ C := by rcases h0 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> assumption
 have hvC : v ∈ C := by rcases h0 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> assumption
 have huv : u ≠ v := by rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact hxy; exact hxy.symm]
 have hσ_not_uv : u ∉ σ₃ ∧ v ∉ σ₃ := by
  have : ∀ w, w = x ∨ w = y → w ∉ σ₃ := fun w hw hm =>
   (_L1.mp ((hσiff w).mp hm)).2 (by simp [hw])
  rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
   [exact ⟨this _ (Or.inl rfl), this _ (Or.inr rfl)⟩; exact ⟨this _ (Or.inr rfl), this _ (Or.inl rfl)⟩]
 have hσ_b : b ∉ σ₃ := fun h => hbC (_L1.mp ((hσiff b).mp h)).1
 have hub : u ≠ b := fun h => hbC (h ▸ huC)
 have hvb : v ≠ b := fun h => hbC (h ▸ hvC)
 have hnd : ([u, v] ++ [b] ++ σ₃).Nodup := by
  simp only [_L31, _L23, _L16, _L3]
  exact ⟨by simp [huv, hub, hσ_not_uv.1], by simp [hvb, hσ_not_uv.2], hσ_b, hσnd⟩
 have h1 : ∀ z, z ∈ [u, v] ++ [b] ++ σ₃ ↔ z ∈ insert b C := fun z => by
  by_cases hzb : z = b
  · simp [hzb]
  · simp only [_L31, _L23, _L3, _L26, hzb, false_or]
    constructor
    · rintro (rfl | rfl | h)
      · exact huC
      · exact hvC
      · exact (_L1.mp ((hσiff z).mp h)).1
    · intro hzC
      by_cases hzx : z = x
      · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hzx]
      · by_cases hzy : z = y
        · rcases h0 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [hzy]
        · right; right; exact (hσiff z).mpr (_L1.mpr ⟨hzC, by simp [hzx, hzy]⟩)
 exact ⟨hnd, h1, hub, hvb, hσ_b⟩
private lemma _d264 {C : Finset ℕ} {b : ℕ} {U' G₁ suf W' : List ℕ}
 (hC : C.card = 5) (hbC : b ∉ C) (h10 : b ∉ suf) (hbW : b ∉ W')
 (hU' : U'.Nodup ∧ (∀ x, x ∈ U' ↔ x ∈ C))
 (h8 : ∀ z ∈ G₁, z ∈ C) (h7 : G₁.length ≤ 7)
 (hW' : W'.Nodup ∧ (∀ x, x ∈ W' ↔ x ∈ C))
 (hg : GoodA (insert b C) (U' ++ [b] ++ G₁ ++ [b] ++ suf ++ [b] ++ W')) :
 False := by
 obtain ⟨x, hxC, y, hyC, hxy, h5⟩ := _d256 hC h8 0 h7; let S₃ := C \ {x, y}
 have h6 : {x, y} ⊆ C := by
  intro z hz; simp only [_L26, _L17] at hz
  rcases hz with rfl | rfl <;> assumption
 have hS3 : S₃.card = 3 := by rw [_d237 h6, hC, _L30 hxy]
 have h9 : ∑ z ∈ S₃, G₁.count z ≤ 3 := h5
 have h3 : ((U' ++ G₁).filter (fun z => decide (z ∈ S₃))).length ≤ 6 := by
  rw [_d244]
  have hU3 : ∑ z ∈ S₃, U'.count z = 3 := by
   calc ∑ z ∈ S₃, U'.count z = ∑ _z ∈ S₃, 1 := by
         refine _L89 rfl (fun z hz => ?_)
         have hzC := (_L1.mp hz).1; exact _L39 (_d238 hU'.1 z) (_L13.mpr ((hU'.2 z).mpr hzC))
     _ = 3 := by simp [_L102, hS3]
  calc ∑ z ∈ S₃, (U' ++ G₁).count z = ∑ z ∈ S₃, (U'.count z + G₁.count z) := by simp [_L2]
    _ = ∑ z ∈ S₃, U'.count z + ∑ z ∈ S₃, G₁.count z := _L149
    _ ≤ 6 := by omega
 obtain ⟨π₃, hπnd, hπiff, hπnot⟩ := _d255 hS3 (fun z hz => by
  rw [_L37] at hz; exact of_decide_eq_true hz.2) h3
 have h4 : ¬ π₃.Sublist (U' ++ G₁) := fun h =>
  hπnot (_d12 h (fun z hz => decide_eq_true ((hπiff z).mp hz)))
 obtain ⟨u, v, h0, h11⟩ :
  ∃ u v, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ ¬ [u, v].Sublist W' := by
  rcases not_and_or.mp (_d218 hxy
   (_d238 hW'.1 x) (_d238 hW'.1 y)) with h1 | h2
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h1⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h2⟩
 obtain ⟨hnd, h13, hub, hvb, _, _⟩ := _d262 hbC hxC hyC h0 hxy hπnd hπiff
 have h12 : b ∉ π₃ := fun h => hbC (_L1.mp ((hπiff b).mp h)).1
 have h14 := hg.2 (π₃ ++ [b, u, v]) hnd h13
 exact _d233 h10 hbW h12 (by simp [hub.symm, hvb.symm])
  h4 h11 (by simpa [_L0] using h14)
private lemma _d265 {C : Finset ℕ} {b : ℕ} {U' G₁ rest W' : List ℕ}
 (hC : C.card = 5) (hbC : b ∉ C) (hbU : b ∉ U') (h9 : b ∉ G₁)
 (hU' : U'.Nodup ∧ (∀ x, x ∈ U' ↔ x ∈ C))
 (hW' : W'.Nodup ∧ (∀ x, x ∈ W' ↔ x ∈ C))
 (h12 : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ∑ z ∈ C \ {x, y}, rest.count z ≤ 3)
 (hg : GoodA (insert b C) (U' ++ [b] ++ G₁ ++ [b] ++ rest ++ [b] ++ W')) :
 False := by
 obtain ⟨x, hxC, y, hyC, hxy, h5⟩ := h12; let S₃ := C \ {x, y}
 have h6 : {x, y} ⊆ C := by
  intro z hz; simp only [_L26, _L17] at hz
  rcases hz with rfl | rfl <;> assumption
 have hS3 : S₃.card = 3 := by rw [_d237 h6, hC, _L30 hxy]
 have h7 : ∑ z ∈ S₃, rest.count z ≤ 3 := h5
 have h4 : ((rest ++ W').filter (fun z => decide (z ∈ S₃))).length ≤ 6 := by
  rw [_d244]
  have hW3 : ∑ z ∈ S₃, W'.count z = 3 := by
   calc ∑ z ∈ S₃, W'.count z = ∑ _z ∈ S₃, 1 := by
         refine _L89 rfl (fun z hz => ?_)
         have hzC := (_L1.mp hz).1; exact _L39 (_d238 hW'.1 z) (_L13.mpr ((hW'.2 z).mpr hzC))
     _ = 3 := by simp [_L102, hS3]
  calc ∑ z ∈ S₃, (rest ++ W').count z = ∑ z ∈ S₃, (rest.count z + W'.count z) := by simp [_L2]
    _ = ∑ z ∈ S₃, rest.count z + ∑ z ∈ S₃, W'.count z := _L149
    _ ≤ 6 := by omega
 obtain ⟨σ₃, hσnd, hσiff, hσnot⟩ := _d255 hS3 (fun z hz => by
  rw [_L37] at hz; exact of_decide_eq_true hz.2) h4
 have h3 : ¬ σ₃.Sublist (rest ++ W') := fun h =>
  hσnot (_d12 h (fun z hz => decide_eq_true ((hσiff z).mp hz)))
 obtain ⟨u, v, h0, h8⟩ :
  ∃ u v, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ ¬ [u, v].Sublist U' := by
  rcases not_and_or.mp (_d218 hxy
   (_d238 hU'.1 x) (_d238 hU'.1 y)) with h1 | h2
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h1⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h2⟩
 obtain ⟨hnd, h10, hub, hvb, hσ_b⟩ := _d263 hbC hxC hyC h0 hxy hσnd hσiff; have h11 := hg.2 ([u, v] ++ [b] ++ σ₃) hnd h10
 exact _d253 hbU h9 (by simp [hub.symm, hvb.symm]) hσ_b h8 h3
  (by simpa [_L0] using h11)
private lemma _d266 {C : Finset ℕ} {b : ℕ} {U' P_pre P_suf W₁ W₂ : List ℕ}
 (hC : C.card = 5) (hbC : b ∉ C) (h10 : b ∉ P_pre)
 (hU' : U'.Nodup ∧ (∀ x, x ∈ U' ↔ x ∈ C))
 (h3 : ∀ z ∈ P_suf, z ∈ C) (h0 : P_suf.length ≤ 7)
 (hW' : (W₁ ++ W₂).Nodup ∧ (∀ x, x ∈ W₁ ++ W₂ ↔ x ∈ C))
 (hg : GoodA (insert b C) (U' ++ [b] ++ P_pre ++ [b] ++ P_suf ++ W₁ ++ [b] ++ W₂)) :
 False := by
 obtain ⟨x, hxC, y, hyC, hxy, h7⟩ := _d256 hC h3 0 h0; let S₃ := C \ {x, y}
 have h8 : {x, y} ⊆ C := by
  intro z hz; simp only [_L26, _L17] at hz
  rcases hz with rfl | rfl <;> assumption
 have hS3 : S₃.card = 3 := by rw [_d237 h8, hC, _L30 hxy]
 have h9 : ∑ z ∈ S₃, P_suf.count z ≤ 3 := h7
 have h6 : ((P_suf ++ (W₁ ++ W₂)).filter (fun z => decide (z ∈ S₃))).length ≤ 6 := by
  rw [_d244]
  have hW3 : ∑ z ∈ S₃, (W₁ ++ W₂).count z = 3 := by
   calc ∑ z ∈ S₃, (W₁ ++ W₂).count z = ∑ _z ∈ S₃, 1 := by
         refine _L89 rfl (fun z hz => ?_)
         have hzC := (_L1.mp hz).1; exact _L39 (_d238 hW'.1 z) (_L13.mpr ((hW'.2 z).mpr hzC))
     _ = 3 := by simp [_L102, hS3]
  calc ∑ z ∈ S₃, (P_suf ++ (W₁ ++ W₂)).count z =
        ∑ z ∈ S₃, (P_suf.count z + (W₁ ++ W₂).count z) := by simp [_L2]
    _ = ∑ z ∈ S₃, P_suf.count z + ∑ z ∈ S₃, (W₁ ++ W₂).count z := _L149
    _ ≤ 6 := by omega
 obtain ⟨σ₃, hσnd, hσiff, hσnot⟩ := _d255 hS3 (fun z hz => by
  rw [_L37] at hz; exact of_decide_eq_true hz.2) h6
 have hσ_b : b ∉ σ₃ := fun h => hbC (_L1.mp ((hσiff b).mp h)).1
 have h4 : ¬ σ₃.Sublist (P_suf ++ W₁ ++ [b] ++ W₂) := by
  intro h; have h1 := _d243 h hσ_b
  have h13 : b ∉ W₁ := fun hm => hbC ((hW'.2 b).mp (by simp [hm]))
  have h14 : b ∉ W₂ := fun hm => hbC ((hW'.2 b).mp (by simp [hm]))
  have h12 : b ∉ P_suf := fun hm => hbC (h3 b hm)
  have h15 : (P_suf ++ W₁ ++ [b] ++ W₂).filter (fun z => decide (z ≠ b)) = P_suf ++ (W₁ ++ W₂) := by
   have hbb : decide (b ≠ b) = false := by simp
   simp only [_L18, _L91, _L132, hbb,
    _L103, ↓reduceIte, _L23,
    _d242 h12, _d242 h13, _d242 h14, _L0]
  rw [h15] at h1
  exact hσnot (_d12 h1 (fun z hz => decide_eq_true ((hσiff z).mp hz)))
 obtain ⟨u, v, h5, h11⟩ :
  ∃ u v, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ ¬ [u, v].Sublist U' := by
  rcases not_and_or.mp (_d218 hxy
   (_d238 hU'.1 x) (_d238 hU'.1 y)) with h1 | h2
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h1⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h2⟩
 obtain ⟨hnd, h16, _, _, _⟩ := _d263 hbC hxC hyC h5 hxy hσnd hσiff; have h17 := hg.2 ([u, v] ++ [b] ++ σ₃) hnd h16
 exact _d251 h10 hσ_b h11 h4 (by simpa [_L0] using h17)
private lemma _d267 {pre₁ suf₁ pre₂ suf₂ : List ℕ} {w : ℕ}
 (h : pre₁ ++ [w] ++ suf₁ = pre₂ ++ [w] ++ suf₂) (h1 : w ∉ suf₁) (h2 : w ∉ suf₂) :
 pre₁ = pre₂ ∧ suf₁ = suf₂ := by
 have h' : pre₁ ++ ([w] ++ suf₁) = pre₂ ++ ([w] ++ suf₂) := by simpa [_L0] using h
 rcases le_total suf₂.length suf₁.length with hle | hle
 · obtain ⟨M, hp2, hs1, _⟩ := _d226 rfl h' (by simp [hle])
   cases M with
   | nil => simp at hp2 hs1; exact ⟨hp2.symm, hs1⟩
   | cons a M' =>
    simp at hs1
    have hw : w ∈ suf₁ := by rw [hs1.2]; simp
    exact absurd hw h1
 · obtain ⟨M, hp1, hs2, _⟩ := _d226 (A₁ := pre₂) (B₁ := [w] ++ suf₂) rfl h'.symm (by simp [hle])
   cases M with
   | nil => simp at hp1 hs2; exact ⟨hp1, hs2.symm⟩
   | cons a M' =>
    simp at hs2
    have hw : w ∈ suf₂ := by rw [hs2.2]; simp
    exact absurd hw h2
private lemma _d268 {L₁ L₂ : List ℕ} {x : ℕ}
 (hp : L₁.Perm L₂) (hnd : L₂.Nodup) (hx : x ∈ L₂) : L₁.count x = 1 :=
 (hp.count_eq x).trans (_L39 (_d238 hnd x) (_L13.mpr hx))
private lemma _d269 {L : List ℕ} {b : ℕ} :
 (b :: L).filter (fun z => decide (z ≠ b)) = L.filter (fun z => decide (z ≠ b)) := by
 rw [_L121 (by simp)]
private lemma _d270 {b : ℕ} :
 ([b] : List ℕ).filter (fun z => decide (z ≠ b)) = [] := by
 rw [_d269, _L132]
private lemma _d271 {L : List ℕ} {a b : ℕ} (h : a ≠ b) :
 (a :: L).filter (fun z => decide (z ≠ b)) = a :: L.filter (fun z => decide (z ≠ b)) := by
 rw [_L120 (by simp [h])]
private lemma _d272 {a b c d e : ℕ} (h : [a, b, c, d, e].Nodup) :
 [a, b, d, e].Nodup :=
 h.sublist (List.Sublist.cons_cons _ (List.Sublist.cons_cons _ (List.Sublist.cons _ (List.Sublist.refl _))))
private lemma _d273 {C : Finset ℕ} {b : ℕ} {U' G₁ suf W₁ W₂ : List ℕ}
 (hC : C.card = 5) (hbC : b ∉ C) (h12 : b ∉ suf)
 (hU' : U'.Nodup ∧ (∀ x, x ∈ U' ↔ x ∈ C))
 (h9 : ∀ z ∈ G₁, z ∈ C) (h8 : G₁.length ≤ 7)
 (hW' : (W₁ ++ W₂).Nodup ∧ (∀ x, x ∈ W₁ ++ W₂ ↔ x ∈ C))
 (hg : GoodA (insert b C) (U' ++ [b] ++ G₁ ++ [b] ++ suf ++ W₁ ++ [b] ++ W₂)) :
 False := by
 obtain ⟨x, hxC, y, hyC, hxy, h6⟩ := _d256 hC h9 0 h8; let S₃ := C \ {x, y}
 have h7 : {x, y} ⊆ C := by
  intro z hz; simp only [_L26, _L17] at hz
  rcases hz with rfl | rfl <;> assumption
 have hS3 : S₃.card = 3 := by rw [_d237 h7, hC, _L30 hxy]
 have h10 : ∑ z ∈ S₃, G₁.count z ≤ 3 := h6
 have h3 : ((U' ++ G₁).filter (fun z => decide (z ∈ S₃))).length ≤ 6 := by
  rw [_d244]
  have hU3 : ∑ z ∈ S₃, U'.count z = 3 := by
   calc ∑ z ∈ S₃, U'.count z = ∑ _z ∈ S₃, 1 := by
         refine _L89 rfl (fun z hz => ?_)
         have hzC := (_L1.mp hz).1; exact _L39 (_d238 hU'.1 z) (_L13.mpr ((hU'.2 z).mpr hzC))
     _ = 3 := by simp [_L102, hS3]
  calc ∑ z ∈ S₃, (U' ++ G₁).count z = ∑ z ∈ S₃, (U'.count z + G₁.count z) := by simp [_L2]
    _ = ∑ z ∈ S₃, U'.count z + ∑ z ∈ S₃, G₁.count z := _L149
    _ ≤ 6 := by omega
 obtain ⟨π₃, hπnd, hπiff, hπnot⟩ := _d255 hS3 (fun z hz => by
  rw [_L37] at hz; exact of_decide_eq_true hz.2) h3
 have h4 : ¬ π₃.Sublist (U' ++ G₁) := fun h =>
  hπnot (_d12 h (fun z hz => decide_eq_true ((hπiff z).mp hz)))
 have h11 : W₂.Nodup := hW'.1.sublist (_L93 _ _)
 obtain ⟨u, v, h0, h13⟩ :
  ∃ u v, ((u = x ∧ v = y) ∨ (u = y ∧ v = x)) ∧ ¬ [u, v].Sublist W₂ := by
  rcases not_and_or.mp (_d218 hxy
   (_d238 h11 x) (_d238 h11 y)) with h1 | h2
  · exact ⟨x, y, Or.inl ⟨rfl, rfl⟩, h1⟩
  · exact ⟨y, x, Or.inr ⟨rfl, rfl⟩, h2⟩
 obtain ⟨hnd, h17, hub, hvb, _, _⟩ := _d262 hbC hxC hyC h0 hxy hπnd hπiff
 have h14 : b ∉ π₃ := fun h => hbC (_L1.mp ((hπiff b).mp h)).1
 have h15 : b ∉ W₁ := fun h => hbC ((hW'.2 b).mp (_L65 _ h))
 have h16 : b ∉ W₂ := fun h => hbC ((hW'.2 b).mp (_L76 _ h))
 have h5 : b ∉ suf ++ W₁ := by simp [h12, h15]
 have h18 := hg.2 (π₃ ++ [b, u, v]) hnd h17
 exact _d233 h5 h16 h14 (by simp [hub.symm, hvb.symm])
  h4 h13 (by simpa [_L0] using h18)
private lemma _d274 {B : Finset ℕ} {S₆ M_end W_end : List ℕ}
 (hB : B.card = 6) (hg : GoodA B S₆) (h72 : S₆.length = 28)
 (h60 : ∀ z ∈ B, 3 ≤ S₆.count z)
 (h35 : S₆ = M_end ++ W_end)
 (h66 : W_end.Nodup) (h58 : ∀ z, z ∈ W_end ↔ z ∈ B) :
 ∃ b ∈ B, ∃ U₀ M_tail T_w : List ℕ, ∃ dup dM v₀ v₁ x₁ x₂ w₀ : ℕ, ∃ W_rest : List ℕ,
  S₆ = U₀ ++ [b] ++ M_tail ++ W_end ∧
  b ∉ U₀ ∧ (∀ z ∈ B \ {b}, z ∈ U₀) ∧
  (U₀.length = 5 ∨ U₀.length = 6) ∧
  [w₀, dup, dM, v₀, v₁].Nodup ∧
  (∀ z, z ∈ [w₀, dup, dM, v₀, v₁] ↔ z ∈ B \ {b}) ∧
  T_w.Perm [w₀, dup, v₀, v₁] ∧
  ((x₁ = v₀ ∧ x₂ = v₁) ∨ (x₁ = v₁ ∧ x₂ = v₀)) ∧
  M_tail.filter (fun z => decide (z ≠ b)) = T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] ∧
  W_end.filter (fun z => decide (z ≠ b)) = w₀ :: W_rest ∧
  (w₀ :: W_rest).Nodup ∧ W_rest.length = 4 ∧ (∀ z ∈ w₀ :: W_rest, z ∈ B \ {b}) ∧
  (∀ z ∈ B \ {b}, 4 ≤ S₆.count z) ∧
  (U₀.length = 5 → M_tail.count b = 2 ∧ S₆.count b = 4) ∧
  (U₀.length = 6 → M_tail.count b = 1 ∧ S₆.count b = 3) := by
 have hk1 : KComplete B 1 S₆ :=
  _d4 (by omega) (by omega) (_d3.mp hg.2)
 obtain ⟨U₀, R₀, b, h15, _, h71, h67⟩ :=
  _d205 hk1 (_d207 (by omega) (by omega))
 obtain ⟨hbB, hbU0', h50, h26⟩ :=
  _d208 (h15 ▸ hg.1) h71 h67
 let C := B \ {b}
 have hC : C.card = 5 := by rw [_d236 hbB, hB]
 have h36 : 5 ≤ U₀.length := by omega
 have h63 : GoodA C (R₀.filter (fun z => decide (z ≠ b))) := by
  have hg' : GoodA B (U₀ ++ ([b] ++ R₀)) := by rw [← _L0, ← h15]; exact hg
  have hr := _d239 hg' hbB hbU0'
  rwa [_L28, _d269] at hr
 have h22 : 19 ≤ (R₀.filter (fun z => decide (z ≠ b))).length := m5_lb h63 hC
 have h10 : U₀.length + 1 + R₀.length = 28 := by
  have h1 := congrArg List.length h15; simp only [_L5, _L15] at h1; omega
 have h34 := _d210 R₀ b
 have h70 : R₀.filter (fun z => decide (z ∉ ({b} : Finset ℕ))) =
  R₀.filter (fun z => decide (z ≠ b)) := by simp [_L17]
 rw [h70] at h34
 have h0 : 2 ≤ R₀.count b := by
  have h3 := h60 b hbB; have h4 := congrArg (List.count b) h15
  simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
   _L9.mpr hbU0'] at h4
  omega
 have h17 : W_end.length = 6 := by
  have heq : W_end.toFinset = B := by ext z; rw [_L24, h58]
  rw [← heq, _L92 h66] at hB
  exact hB
 have hbW : b ∈ W_end := (h58 b).mpr hbB
 have h23 : W_end.length ≤ R₀.length := by omega
 obtain ⟨M_tail, h7, h44, _⟩ := _d226
  (show S₆ = (U₀ ++ [b]) ++ R₀ by simpa [_L0] using h15)
  h35 h23
 obtain ⟨W₁, W₂, h30, h68⟩ := split_first_mem hbW
 have h69 : b ∉ W₂ := by
  have hnd := _L29.mp (h30 ▸ h66)
  intro h; exact hnd.2.2 b (by simp) b h rfl
 have h48 : W_end.filter (fun z => decide (z ≠ b)) = W₁ ++ W₂ := by
  rw [h30, _L0 W₁, _L18, _L28,
   _d269, _d242 h68, _d242 h69]
 have h39 : (W₁ ++ W₂).Nodup := by rw [← h48]; exact h66.sublist (_L107)
 have h28 : ∀ z, z ∈ W₁ ++ W₂ ↔ z ∈ C := fun z => by
  rw [← h48, _L37, decide_eq_true_eq, h58]
  simp [C, _L1, _L17]
 have h29 : W_end.count b = 1 :=
  _L39 (_d238 h66 b) (_L13.mpr hbW)
 have h42 : (R₀.filter (fun z => decide (z ≠ b))).length ≠ 20 := by
  intro h20
  have h27 : U₀.length = 5 := by omega
  have h21 : R₀.count b = 2 := by omega
  have h32 : M_tail.count b = 1 := by
   have h := congrArg (List.count b) h44; rw [_L2, h29] at h; omega
  obtain ⟨P_pre, P_suf, h18, h59⟩ := split_first_mem (_L13.mp (by omega : 0 < M_tail.count b))
  have h51 : b ∉ P_suf := _L9.mp (by
   have h := congrArg (List.count b) h18
   simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
    _L9.mpr h59] at h; omega)
  have h16 : ∀ z ∈ U₀, z ∈ C := fun z hz =>
   _L1.mpr ⟨hg.1 z (by rw [h15]; simp [hz]), fun h => hbU0' (by simp at h; exact h ▸ hz)⟩
  have h38 : U₀.toFinset = C := by
   apply _L87 (fun z hz => h16 z (_L24.mp hz))
   have : ∀ z ∈ C, z ∈ U₀.toFinset := fun z hz =>
    _L24.mpr (h50 z (_L1.mp hz).1 (fun h => (_L1.mp hz).2 (by simp [h])))
   exact _L36 this
  have h47 : U₀.Nodup := by
   have h62 : U₀.toFinset.card = U₀.length := by rw [h38, hC, h27]
   exact _L148.mp ((_L146 U₀).eq_of_length (by rw [← _L147]; exact h62))
  have h37 : ∀ z, z ∈ U₀ ↔ z ∈ C := fun z => by rw [← _L24, h38]
  have h31 : P_pre.length + P_suf.length = 15 := by
   have h1 := congrArg List.length h44; rw [h18] at h1; simp only [_L5, _L15, h17] at h1; omega
  have h24 : S₆ = U₀ ++ [b] ++ P_pre ++ [b] ++ P_suf ++ W₁ ++ [b] ++ W₂ := by rw [h15, h44, h18, h30]; simp only [_L0]
  have h54 : B = insert b C := by ext z; by_cases hz : z = b <;> simp [C, hz, hbB]
  have hbC : b ∉ C := fun h => (_L1.mp h).2 (by simp)
  have hg' : GoodA (insert b C) (U₀ ++ [b] ++ P_pre ++ [b] ++ P_suf ++ W₁ ++ [b] ++ W₂) := by rw [← h54, ← h24]; exact hg
  by_cases h43 : P_suf.length ≤ 7
  · have h14 : ∀ z ∈ P_suf, z ∈ C := fun z hz => by
     have hzB : z ∈ B := hg.1 z (by rw [h24]; simp [hz])
     exact _L1.mpr ⟨hzB, fun h => h51 (by simp at h; exact h ▸ hz)⟩
    exact _d266 hC hbC h59 ⟨h47, h37⟩ h14 h43 ⟨h39, h28⟩ hg'
  · have h12 : P_pre.length ≤ 7 := by omega
    have h13 : ∀ z ∈ P_pre, z ∈ C := fun z hz => by
     have hzB : z ∈ B := hg.1 z (by rw [h24]; simp [hz])
     exact _L1.mpr ⟨hzB, fun h => h59 (by simp at h; exact h ▸ hz)⟩
    exact _d273 hC hbC h51 ⟨h47, h37⟩ h13 h12 ⟨h39, h28⟩ hg'
 have h8 : (R₀.filter (fun z => decide (z ≠ b))).length = 19 := by omega
 have h46 : U₀.length = 5 ∨ U₀.length = 6 := by omega
 have h11 : (W₁ ++ W₂).length = 5 := by
  have heq : (W₁ ++ W₂).toFinset = C := by ext z; rw [_L24, h28]
  rw [← heq, _L92 h39] at hC; exact hC
 obtain ⟨w₀, W_rest, h40⟩ : ∃ w₀ W_rest, W₁ ++ W₂ = w₀ :: W_rest := by
  cases h : W₁ ++ W₂ with
  | nil => simp [h] at h11
  | cons w₀ W_rest => exact ⟨w₀, W_rest, rfl⟩
 have h41 : W_rest.length = 4 := by rw [h40] at h11; simp at h11; exact h11
 let P₁₄ := M_tail.filter (fun z => decide (z ≠ b))
 have h9 : R₀.filter (fun z => decide (z ≠ b)) = P₁₄ ++ w₀ :: W_rest := by rw [h44, _L18, h48, h40]
 have h19 : P₁₄.length = 14 := by
  have h1 := congrArg List.length h9; rw [h8, _L5, _L34, h41] at h1; omega
 have hW_nd' : (w₀ :: W_rest).Nodup := h40 ▸ h39
 have hW_mem' : ∀ z ∈ w₀ :: W_rest, z ∈ C := fun z hz => (h28 z).mp (h40 ▸ hz)
 have h52 : GoodA C (P₁₄ ++ w₀ :: W_rest) := h9 ▸ h63
 obtain ⟨_, T_w, dup, dM, v₀, v₁, x₁, x₂, h64, h53, h25, h73, h33⟩ :=
  _d261 hC h19 hW_nd' h41 hW_mem' h52
 have h61 : ∀ z ∈ C, 4 ≤ S₆.count z := by
  intro z hzC; have hzB : z ∈ B := (_L1.mp hzC).1
  have hzb : z ≠ b := fun h => (_L1.mp hzC).2 (by simp [h])
  have h74 : 1 ≤ U₀.count z := _L13.mpr (h50 z hzB hzb)
  have h56 : S₆.count z = U₀.count z + (R₀.filter (fun z => decide (z ≠ b))).count z := by
   have hc1 : ([b] : List ℕ).count z = 0 := _L9.mpr (by simp [hzb])
   have hc2 : (R₀.filter (fun z => decide (z ≠ b))).count z = R₀.count z := by rw [_L86]; simp [hzb]
   rw [h15, _L2, _L2, hc1, hc2]; omega
  have h65 : 1 ≤ (w₀ :: W_rest).count z :=
   _L13.mpr (by rw [← h40]; exact (h28 z).mpr hzC)
  have h45 : [w₀, dup, v₀, v₁].Nodup := _d272 h64
  have h55 : 3 ≤ (R₀.filter (fun z => decide (z ≠ b))).count z := by
   rw [h9, h33, _L2, _L2]
   have hz5 : z ∈ [w₀, dup, dM, v₀, v₁] := (h53 z).mpr hzC; simp only [_L3, _L14, or_false] at hz5
   rcases hz5 with h | h | h | h | h
   · have h1 : T_w.count z = 1 := _d268 h25 h45 (by simp [h])
     have h2 : 1 ≤ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup].count z :=
      _L13.mpr (by simp [h])
     omega
   · have h1 : T_w.count z = 1 := _d268 h25 h45 (by simp [h])
     have h2 : 3 ≤ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup].count z := by rw [h]; simp only [_L64, beq_self_eq_true, ↓reduceIte]; omega
     omega
   · have h2 : 2 ≤ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup].count z := by
      rw [h]; simp only [_L64, beq_self_eq_true, ↓reduceIte]; omega
     omega
   · have h1 : T_w.count z = 1 := _d268 h25 h45 (by simp [h])
     have h2 : 2 ≤ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup].count z := by
      rw [h]; rcases h73 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;>
       simp only [_L64, beq_self_eq_true, ↓reduceIte] <;> omega
     omega
   · have h1 : T_w.count z = 1 := _d268 h25 h45 (by simp [h])
     have h2 : 2 ≤ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup].count z := by
      rw [h]; rcases h73 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;>
       simp only [_L64, beq_self_eq_true, ↓reduceIte] <;> omega
     omega
  omega
 refine ⟨b, hbB, U₀, M_tail, T_w, dup, dM, v₀, v₁, x₁, x₂, w₀, W_rest,
  by rw [h15, h44]; simp [_L0],
  hbU0', fun z hz => h50 z (_L1.mp hz).1 (fun h => (_L1.mp hz).2 (by simp [h])),
  h46, h64, h53, h25, h73, h33, h48.trans h40, hW_nd', h41, hW_mem',
  h61, ?_, ?_⟩
 · intro h5
   have hR3 : R₀.count b = 3 := by omega
   have hM2 : M_tail.count b = 2 := by
    have h := congrArg (List.count b) h44; rw [_L2, h29] at h; omega
   have hS4 : S₆.count b = 4 := by
    have h := congrArg (List.count b) h15
    simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
     _L9.mpr hbU0'] at h; omega
   exact ⟨hM2, hS4⟩
 · intro h6
   have hR2 : R₀.count b = 2 := by omega
   have hM1 : M_tail.count b = 1 := by
    have h := congrArg (List.count b) h44; rw [_L2, h29] at h; omega
   have hS3 : S₆.count b = 3 := by
    have h := congrArg (List.count b) h15
    simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
     _L9.mpr hbU0'] at h; omega
   exact ⟨hM1, hS3⟩
private lemma _d275 {B : Finset ℕ} {S₆ M_mid W' : List ℕ} {c : ℕ}
 (hB : B.card = 6) (hcB : c ∈ B) (hg : GoodA B S₆) (h19 : S₆.length = 28)
 (h15 : ∀ z ∈ B, 3 ≤ S₆.count z) (hc3 : S₆.count c = 3)
 (h9 : S₆ = M_mid ++ ([c] ++ W'))
 (h17 : ([c] ++ W').Nodup) (h14 : ∀ z, z ∈ [c] ++ W' ↔ z ∈ B) :
 ∃ P₀ M_tail T_w : List ℕ, ∃ dup dM v₀ v₁ x₁ x₂ w₀ : ℕ,
  S₆ = P₀ ++ [c] ++ M_tail ++ [c] ++ W' ∧
  P₀.length = 6 ∧ c ∉ P₀ ∧ M_tail.count c = 1 ∧
  M_mid.filter (fun z => decide (z ≠ c)) =
   P₀ ++ T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] ∧
  [w₀, dup, dM, v₀, v₁].Nodup ∧
  (∀ z, z ∈ [w₀, dup, dM, v₀, v₁] ↔ z ∈ B \ {c}) ∧
  T_w.Perm [w₀, dup, v₀, v₁] ∧
  ((x₁ = v₀ ∧ x₂ = v₁) ∨ (x₁ = v₁ ∧ x₂ = v₀)) := by
 obtain ⟨b, _, P₀, M_tail, T_w, dup, dM, v₀, v₁, x₁, x₂, w₀, W_rest,
  h0, h18, _, h11, h16, h12, h4, h20, h10,
  _, _, _, _, h7, hU5, hU6⟩ :=
  _d274 hB hg h19 h15 h9 h17 h14
 have hbc : b = c := by
  by_contra hne
  have := h7 c (_L1.mpr ⟨hcB, by simp [Ne.symm hne]⟩)
  omega
 subst hbc
 have h3 : P₀.length = 6 := by
  rcases h11 with h5 | h6
  · have := (hU5 h5).2; omega
  · exact h6
 have h8 : M_tail.count b = 1 := (hU6 h3).1
 have h13 : M_mid = P₀ ++ [b] ++ M_tail := by
  have h1 : M_mid ++ ([b] ++ W') = (P₀ ++ [b] ++ M_tail) ++ ([b] ++ W') := by simpa [_L0] using h9.symm.trans h0
  exact _L166 h1
 have h2 : M_mid.filter (fun z => decide (z ≠ b)) =
  P₀ ++ T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] := by
  rw [h13, _L0 P₀, _L18, _L28,
   _d269, _d242 h18, h10, _L0]
 exact ⟨P₀, M_tail, T_w, dup, dM, v₀, v₁, x₁, x₂, w₀,
  by simpa [_L0] using h0, h3, h18, h8, h2,
  h16, h12, h4, h20⟩
private lemma _d276 {A : Finset ℕ} {s U rest_U pre_W W : List ℕ} {a c : ℕ}
 (hA : A.card = 7) (hg : GoodA A s) (h108 : s.length = 38)
 (h90 : ∀ z ∈ A, 4 ≤ s.count z)
 (h78 : s = U ++ [a] ++ rest_U) (haA : a ∈ A) (haU : a ∉ U)
 (h87 : U.Nodup) (h68 : ∀ z, z ∈ U ↔ z ∈ A \ {a}) (h69 : U.length = 6)
 (h54 : (rest_U.filter (fun z => decide (z ≠ a))).length = 28)
 (h79 : s = pre_W ++ [c] ++ W) (hcA : c ∈ A) (hcW : c ∉ W)
 (h89 : W.Nodup) (h71 : ∀ z, z ∈ W ↔ z ∈ A \ {c}) (h72 : W.length = 6)
 (h32 : (pre_W.filter (fun z => decide (z ≠ c))).length = 28)
 (hac : a ≠ c) : False := by
 have h22 : rest_U.length = 31 := by
  have h := congrArg List.length h78; simp only [_L5, _L15, h108, h69] at h; omega
 obtain ⟨M, h42, h21, _⟩ := _d226
  (show s = (U ++ [a]) ++ rest_U by simpa [_L0] using h78)
  (show s = pre_W ++ ([c] ++ W) by simpa [_L0] using h79)
  (by simp [h72, h22])
 let B := A \ {a}; let B' := A \ {c}
 have hB : B.card = 6 := by rw [_d236 haA, hA]
 have hB' : B'.card = 6 := by rw [_d236 hcA, hA]
 have hcB : c ∈ B := _L1.mpr ⟨hcA, by simp [Ne.symm hac]⟩
 have haB' : a ∈ B' := _L1.mpr ⟨haA, by simp [hac]⟩
 let C := B \ {c}
 have h84 : B' \ {a} = C := by ext z; simp only [C, B, B', _L1, _L17]; tauto
 have hC : C.card = 5 := by rw [_d236 hcB, hB]
 let S₆ := rest_U.filter (fun z => decide (z ≠ a))
 have h95 : GoodA B S₆ := by
  have hg' : GoodA A (U ++ ([a] ++ rest_U)) := by rw [← _L0, ← h78]; exact hg
  have hr := _d239 hg' haA haU
  rwa [_L28, _d269] at hr
 let W' := W.filter (fun z => decide (z ≠ a))
 let M_noa := M.filter (fun z => decide (z ≠ a))
 have h53 : S₆ = M_noa ++ ([c] ++ W') := by
  dsimp [S₆, M_noa, W']; rw [h21, _L18, _L28, _d271 (Ne.symm hac)]
 have h74 : ([c] ++ W').Nodup := by
  have h88 : W'.Nodup := h89.sublist (_L107)
  have hcW' : c ∉ W' := fun h => hcW (_L37.mp h).1
  exact _L16.mpr ⟨hcW', h88⟩
 have h59 : ∀ z, z ∈ [c] ++ W' ↔ z ∈ B := fun z => by
  by_cases hzc : z = c
  · simp [hzc, hcB]
  · simp only [_L28, _L3, hzc, false_or, W', _L37,
     decide_eq_true_eq, h71, B, _L1, _L17]
    tauto
 have h70 : W'.Nodup := (_L16.mp h74).2
 have h57 : ∀ z, z ∈ W' ↔ z ∈ C := fun z => by
  have hcW' : c ∉ W' := (_L16.mp h74).1; have h1 := h59 z
  by_cases hzc : z = c
  · simp [hzc, hcW', C]
  · simpa [hzc, C, _L1, _L17] using h1
 have h33 : ∀ z ∈ B, 3 ≤ S₆.count z := fun z hzB => by
  have hzA : z ∈ A := (_L1.mp hzB).1
  have hza : z ≠ a := fun h => (_L1.mp hzB).2 (by simp [h])
  have h4 := h90 z hzA
  have h122 : U.count z = 1 :=
   _L39 (_d238 h87 z) (_L13.mpr ((h68 z).mpr hzB))
  have h109 : s.count z = U.count z + S₆.count z := by
   have ha0 : ([a] : List ℕ).count z = 0 := _L9.mpr (by simp [hza])
   have hf : S₆.count z = rest_U.count z := by simp [S₆, _L86, hza]
   rw [h78, _L2, _L2, ha0, hf]; omega
  omega
 have h52 : S₆.count c = 3 := by
  have hc4 : s.count c = 4 := by
   have := h90 c hcA; have h1 := congrArg (List.count c) h79
   have h91 : pre_W.count c = 3 := by
    have h39 : pre_W.length = 31 := by
     have h := congrArg List.length h79; simp only [_L5, _L15, h108, h72] at h; omega
    have h106 := _d210 pre_W c
    have h107 : pre_W.filter (fun z => decide (z ∉ ({c} : Finset ℕ))) =
     pre_W.filter (fun z => decide (z ≠ c)) := by simp [_L17]
    rw [h107, h32] at h106; omega
   simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
    _L9.mpr hcW] at h1
   omega
  have h103 : U.count c = 1 :=
   _L39 (_d238 h87 c) (_L13.mpr ((h68 c).mpr hcB))
  have ha0 : ([a] : List ℕ).count c = 0 := _L9.mpr (by simp [Ne.symm hac])
  have hf : S₆.count c = rest_U.count c := by simp [S₆, _L86, Ne.symm hac]
  have h := congrArg (List.count c) h78; rw [_L2, _L2, ha0, h103, ← hf] at h; omega
 obtain ⟨P₀, M_tail, T_w, dup, dM, v₀, v₁, x₁, x₂, w₀,
  h13, h46, h100, h45, h11, h98, h83, h36, h120⟩ :=
  _d275 hB hcB h95 h54 h33 h52 h53 h74 h59
 let S₆' := pre_W.filter (fun z => decide (z ≠ c))
 have hg_S6' : GoodA B' S₆'.reverse := by
  have hg' : GoodA A ((pre_W ++ [c]) ++ W) := by rw [← h79]; exact hg
  have hl := _d240 hg' hcA hcW
  have hfl : (pre_W ++ [c]).filter (fun z => decide (z ≠ c)) = S₆' := by rw [_L18, _d270, _L25]
  rw [hfl] at hl
  exact _d8 hl
 let U' := U.filter (fun z => decide (z ≠ c))
 let M_noc := M.filter (fun z => decide (z ≠ c))
 have h31 : S₆'.reverse = M_noc.reverse ++ ([a] ++ U'.reverse) := by
  have h1 : S₆' = U' ++ [a] ++ M_noc := by
   dsimp [S₆', U', M_noc]
   rw [h42, _L0 U, _L18, _L28,
    _d271 hac]
   simp [_L0]
  have h2 := congrArg List.reverse h1; simpa [_L27, _L0] using h2
 have h58 : ([a] ++ U'.reverse).Nodup := by
  have h86 : U'.reverse.Nodup := _L119.mpr (h87.sublist (_L107))
  have haU' : a ∉ U'.reverse := fun h => haU (_L37.mp (_L42.mp h)).1
  exact _L16.mpr ⟨haU', h86⟩
 have h37 : ∀ z, z ∈ [a] ++ U'.reverse ↔ z ∈ B' := fun z => by
  by_cases hza : z = a
  · simp [hza, haB']
  · simp only [_L28, _L3, hza, false_or, _L42,
     U', _L37, decide_eq_true_eq, h68, B', _L1, _L17]
    tauto
 have h18 : ∀ z ∈ B', 3 ≤ S₆'.reverse.count z := fun z hzB' => by
  rw [_L151]
  have hzA : z ∈ A := (_L1.mp hzB').1
  have hzc : z ≠ c := fun h => (_L1.mp hzB').2 (by simp [h])
  have h4 := h90 z hzA
  have h123 : W.count z = 1 :=
   _L39 (_d238 h89 z) (_L13.mpr ((h71 z).mpr hzB'))
  have h109 : s.count z = S₆'.count z + W.count z := by
   have hc0 : ([c] : List ℕ).count z = 0 := _L9.mpr (by simp [hzc])
   have hf : S₆'.count z = pre_W.count z := by simp [S₆', _L86, hzc]
   rw [h79, _L2, _L2, hc0, hf]; omega
  omega
 have h30 : S₆'.reverse.count a = 3 := by
  rw [_L151]
  have ha4 : s.count a = 4 := by
   have := h90 a haA; have h1 := congrArg (List.count a) h78
   have h73 : rest_U.count a = 3 := by
    have h106 := _d210 rest_U a
    have h107 : rest_U.filter (fun z => decide (z ∉ ({a} : Finset ℕ))) =
     rest_U.filter (fun z => decide (z ≠ a)) := by simp [_L17]
    rw [h107, h54] at h106; omega
   simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
    _L9.mpr haU] at h1
   omega
  have h99 : W.count a = 1 :=
   _L39 (_d238 h89 a) (_L13.mpr ((h71 a).mpr haB'))
  have hc0 : ([c] : List ℕ).count a = 0 := _L9.mpr (by simp [hac])
  have hf : S₆'.count a = pre_W.count a := by simp [S₆', _L86, hac]
  have h := congrArg (List.count a) h79; rw [_L2, _L2, hc0, h99, ← hf] at h; omega
 have h0 : S₆'.reverse.length = 28 := by rw [_L71]; exact h32
 obtain ⟨Q₀', _, T_w', dup', dM', v₀', v₁', x₁', x₂', w₀',
  _, _, _, _, h12, h5nd', h5iff', hTw_perm', hx12'⟩ :=
  _d275 hB' haB' hg_S6' h0 h18 h30 h31 h58 h37
 rw [h84] at h5iff'
 let M_C := M.filter (fun z => decide (z ≠ a ∧ z ≠ c))
 have h24 : M_C = P₀ ++ T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] := by
  have h1 : M_noa.filter (fun z => decide (z ≠ c)) = M_C := by dsimp [M_noa, M_C]; rw [List.filter_filter]; congr 1; ext z; simp [Bool.and_comm]
  rw [← h1, h11]
 have h16 : M_C.reverse =
  Q₀' ++ T_w' ++ [dM', dup', x₁', x₂', w₀', dup', dM', v₀', v₁', dup'] := by
  have h1 : M_noc.reverse.filter (fun z => decide (z ≠ a)) = M_C.reverse := by dsimp [M_noc, M_C]; rw [← List.filter_reverse, List.filter_filter]; congr 1; ext z; simp [Bool.and_comm]
  rw [← h1, h12]
 have h44 : M_C =
  ([dup', v₁', v₀', dM', dup', w₀'] ++ [x₂', x₁', dup', dM']) ++ T_w'.reverse ++ Q₀'.reverse := by
  have h := congrArg List.reverse h16
  simp only [_L162, _L27, _L62, _L77,
   _L23, _L0] at h
  exact h
 have h66 : P₀ = [dup', v₁', v₀', dM', dup', w₀'] := by
  have h1 : P₀ ++ (T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]) =
   [dup', v₁', v₀', dM', dup', w₀'] ++ ([x₂', x₁', dup', dM'] ++ T_w'.reverse ++ Q₀'.reverse) := by
   simpa [_L0] using h24.symm.trans h44
  exact (_L83 h1 (by simp [h46])).1
 have h48 : T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] =
  [x₂', x₁', dup', dM'] ++ T_w'.reverse ++ Q₀'.reverse := by
  have h1 : P₀ ++ (T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]) =
   [dup', v₁', v₀', dM', dup', w₀'] ++ ([x₂', x₁', dup', dM'] ++ T_w'.reverse ++ Q₀'.reverse) := by
   simpa [_L0] using h24.symm.trans h44
  exact (_L83 h1 (by simp [h46])).2
 have h56 : T_w.length = 4 := by rw [h36.length_eq]; simp
 have h35 : T_w'.length = 4 := by rw [hTw_perm'.length_eq]; simp
 have h67 : T_w = [x₂', x₁', dup', dM'] := by
  have h1 : T_w ++ ([dM, dup, x₁, x₂] ++ [w₀, dup, dM, v₀, v₁, dup]) =
   [x₂', x₁', dup', dM'] ++ (T_w'.reverse ++ Q₀'.reverse) := by
   simpa [_L0] using h48
  exact (_L83 h1 (by simp [h56])).1
 have h55 : T_w'.reverse = [dM, dup, x₁, x₂] := by
  have h1 : T_w ++ ([dM, dup, x₁, x₂] ++ [w₀, dup, dM, v₀, v₁, dup]) =
   [x₂', x₁', dup', dM'] ++ (T_w'.reverse ++ Q₀'.reverse) := by
   simpa [_L0] using h48
  have h2 := (_L83 h1 (by simp [h56])).2
  exact (_L83 h2 (by simp [_L71, h35])).1.symm
 have h15 : w₀' = dM := by
  have h81 : w₀' ∈ C := (h5iff' w₀').mp (by simp)
  have h96 := (h83 w₀').mpr h81
  have h10 : w₀' ∉ T_w := by
   rw [h67]
   simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'
   rcases hx12' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [h5nd'.1.1, h5nd'.1.2.1, h5nd'.1.2.2.1, h5nd'.1.2.2.2]
  simp only [_L3, _L14, or_false] at h96
  rcases h96 with h | h | h | h | h
  · exact absurd (h36.mem_iff.mpr (by simp [h])) h10
  · exact absurd (h36.mem_iff.mpr (by simp [h])) h10
  · exact h
  · exact absurd (h36.mem_iff.mpr (by simp [h])) h10
  · exact absurd (h36.mem_iff.mpr (by simp [h])) h10
 have h14 : dM' = w₀ := by
  have h75 : dM' ∈ C := (h5iff' dM').mp (by simp)
  have h96 := (h83 dM').mpr h75
  have hdM'_not_Tw' : dM' ∉ T_w'.reverse := by
   intro h; have h' := hTw_perm'.mem_iff.mp (_L42.mp h); simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'; simp [Ne.symm h5nd'.1.2.1, Ne.symm h5nd'.2.1.1, h5nd'.2.2.1.1, h5nd'.2.2.1.2] at h'
  rw [h55] at hdM'_not_Tw'
  simp only [_L3, _L14, or_false] at h96
  rcases h96 with h | h | h | h | h
  · exact h
  · simp [h] at hdM'_not_Tw'
  · simp [h] at hdM'_not_Tw'
  · rcases h120 with ⟨rfl, _⟩ | ⟨_, rfl⟩ <;> simp [h] at hdM'_not_Tw'
  · rcases h120 with ⟨_, rfl⟩ | ⟨rfl, _⟩ <;> simp [h] at hdM'_not_Tw'
 obtain ⟨P₁, P₂, h25, h101⟩ := split_first_mem (_L13.mp (by omega : 0 < M_tail.count c))
 have h102 : c ∉ P₂ := _L9.mp (by
  have h := congrArg (List.count c) h25
  simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
   _L9.mpr h101] at h; omega)
 have h47 : P₁ ++ P₂ = T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] := by
  have h1 : M_tail.filter (fun z => decide (z ≠ c)) = P₁ ++ P₂ := by
   rw [h25, _L0 P₁, _L18, _L28,
    _d269, _d242 h101, _d242 h102]
  rw [← h1]
  have h2 : M_noa = P₀ ++ [c] ++ M_tail := by
   have h85 : M_noa ++ ([c] ++ W') = (P₀ ++ [c] ++ M_tail) ++ ([c] ++ W') := by simpa [_L0] using h53.symm.trans h13
   exact _L166 h85
  have h3 : M_C = P₀ ++ M_tail.filter (fun z => decide (z ≠ c)) := by
   have h1' : M_noa.filter (fun z => decide (z ≠ c)) = M_C := by dsimp [M_noa, M_C]; rw [List.filter_filter]; congr 1; ext z; simp [Bool.and_comm]
   rw [← h1', h2, _L0 P₀, _L18, _L28,
    _d269, _d242 h100]
  exact List.append_cancel_left (h3.symm.trans (by simpa [_L0] using h24))
 have h34 : S₆ = P₀ ++ [c] ++ P₁ ++ [c] ++ P₂ ++ [c] ++ W' := by rw [h13, h25]; simp [_L0]
 have h76 : dM ≠ w₀ := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  exact Ne.symm h98.1.2.1
 have h61 : dup ≠ dM := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  exact h98.2.1.1
 have h62 : dup ≠ x₁ := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact h98.2.1.2.1
  · exact h98.2.1.2.2
 have h65 : x₁ ≠ x₂ := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  rcases h120 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h98.2.2.2.1
  · exact Ne.symm h98.2.2.2.1
 have h77 : dM ≠ x₂ := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  rcases h120 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h98.2.2.1.2
  · exact h98.2.2.1.1
 have h82 : w₀ ≠ x₂ := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  rcases h120 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h98.1.2.2.2
  · exact h98.1.2.2.1
 have h63 : dup ≠ x₂ := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h98
  rcases h120 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact h98.2.1.2.2
  · exact h98.2.1.2.1
 by_cases h50 : P₁.length ≤ 7
 · have h27 : P₁ = (T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]).take P₁.length := by
    have h := congrArg (List.take P₁.length) h47; rw [List.take_left] at h; exact h
   have h26 : (P₀ ++ P₁).Sublist
    ([dup', v₁', v₀', w₀, dup', dM] ++ [x₂', x₁', dup', w₀, dM, dup, x₁]) := by
    rw [h66, h15, h14]
    refine List.Sublist.append (List.Sublist.refl _) ?_
    rw [h27, h67, h14]
    have h7 : ([x₂', x₁', dup', w₀] ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]).take 7 =
     [x₂', x₁', dup', w₀, dM, dup, x₁] := rfl
    rw [← h7]
    exact List.take_sublist_take_left h50
   have h20 : ¬ [dM, w₀, x₂].Sublist (P₀ ++ P₁) := by
    intro h110; have h1 := h110.trans h26
    have h38 : dM ∉ [dup', v₁', v₀', w₀, dup'] := by
     simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'
     rw [← h15, ← h14]
     simp [h5nd'.1.1, h5nd'.1.2.1, h5nd'.1.2.2.1, h5nd'.1.2.2.2]
    have h2 : ([w₀, x₂] : List ℕ).Sublist ([dM, x₂', x₁', dup', w₀, dM, dup, x₁]) := by
     have h1' : ([dM] ++ [w₀, x₂]).Sublist ([dup', v₁', v₀', w₀, dup'] ++ [dM, x₂', x₁', dup', w₀, dM, dup, x₁]) := by simpa [_L0] using h1
     exact _d15 h1' (by simpa [_L6] using h38)
    have h43 : w₀ ∉ [dM, x₂', x₁', dup'] := by
     simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'
     rw [← h14, ← h15]
     rcases hx12' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [Ne.symm h5nd'.1.2.1, Ne.symm h5nd'.2.1.1, h5nd'.2.2.1.1, h5nd'.2.2.1.2]
    have h3 : ([x₂] : List ℕ).Sublist ([w₀, dM, dup, x₁]) := by
     have h2' : ([w₀] ++ [x₂]).Sublist ([dM, x₂', x₁', dup'] ++ [w₀, dM, dup, x₁]) := by simpa [_L0] using h2
     exact _d15 h2' (by simpa [_L6] using h43)
    rw [_L6] at h3
    simp [Ne.symm h82, Ne.symm h77, Ne.symm h63, Ne.symm h65] at h3
   obtain ⟨u, v, h23, h97⟩ :
    ∃ u v, ((u = dup ∧ v = x₁) ∨ (u = x₁ ∧ v = dup)) ∧ ¬ [u, v].Sublist W' := by
    rcases not_and_or.mp (_d218 h62
     (_d238 h70 dup) (_d238 h70 x₁)) with h1 | h2
    · exact ⟨dup, x₁, Or.inl ⟨rfl, rfl⟩, h1⟩
    · exact ⟨x₁, dup, Or.inr ⟨rfl, rfl⟩, h2⟩
   have h80 : u ≠ v := by rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact h62; exact Ne.symm h62]
   have h113 : u ≠ x₂ := by rcases h23 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact h63; exact h65]
   have h118 : v ≠ x₂ := by rcases h23 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> [exact h65; exact h63]
   have h111 : u ≠ dM := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h98
    rcases h23 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact h61
    · rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Ne.symm h98.2.2.1.1; exact Ne.symm h98.2.2.1.2]
   have h116 : v ≠ dM := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h98
    rcases h23 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Ne.symm h98.2.2.1.1; exact Ne.symm h98.2.2.1.2]
    · exact h61
   have h112 : u ≠ w₀ := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h98
    rcases h23 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · exact Ne.symm h98.1.1
    · rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Ne.symm h98.1.2.2.1; exact Ne.symm h98.1.2.2.2]
   have h117 : v ≠ w₀ := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h98
    rcases h23 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> [exact Ne.symm h98.1.2.2.1; exact Ne.symm h98.1.2.2.2]
    · exact Ne.symm h98.1.1
   have huC : u ∈ C := (h83 u).mp (by
    rcases h23 with ⟨rfl, _⟩ | ⟨rfl, _⟩
    · simp
    · rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp)
   have hvC : v ∈ C := (h83 v).mp (by
    rcases h23 with ⟨_, rfl⟩ | ⟨_, rfl⟩
    · rcases h120 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
    · simp)
   have huc : u ≠ c := fun h => (_L1.mp huC).2 (by simp [h])
   have hvc : v ≠ c := fun h => (_L1.mp hvC).2 (by simp [h])
   have h105 : dM ≠ c := fun h => (_L1.mp ((h83 dM).mp (by simp))).2 (by simp [h])
   have h119 : w₀ ≠ c := fun h => (_L1.mp ((h83 w₀).mp (by simp))).2 (by simp [h])
   have h121 : x₂ ≠ c := fun h =>
    (_L1.mp ((h83 x₂).mp (by rcases h120 with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp))).2 (by simp [h])
   have h40 : ([dM, w₀, x₂, c, u, v]).Nodup := by
    simp [_L16, h76, h77, h105, Ne.symm h111, Ne.symm h116,
     h82, h119, Ne.symm h112, Ne.symm h117, h121, Ne.symm h113, Ne.symm h118,
     Ne.symm huc, Ne.symm hvc, h80]
   have h19 : ∀ z, z ∈ [dM, w₀, x₂, c, u, v] ↔ z ∈ B := fun z => by
    by_cases hzc : z = c
    · simp [hzc, hcB]
    · have h64 : z ∈ [dM, w₀, x₂, u, v] ↔ z ∈ [w₀, dup, dM, v₀, v₁] := by
       rcases h23 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h120 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        (simp only [_L3, _L14, or_false]; constructor <;>
         rintro (rfl | rfl | rfl | rfl | rfl) <;> simp)
      have h1 : z ∈ [dM, w₀, x₂, c, u, v] ↔ z ∈ [dM, w₀, x₂, u, v] := by simp [hzc]
      rw [h1, h64, h83 z]
      simp [C, _L1, _L17, hzc]
   have h110 := h95.2 [dM, w₀, x₂, c, u, v] h40 h19; rw [h34] at h110
   have h60 : c ∉ [dM, w₀, x₂] := by simp [Ne.symm h105, Ne.symm h119, Ne.symm h121]
   have hcW' : c ∉ W' := (_L16.mp h74).1
   exact _d233 h102 hcW' h60 (by simp [Ne.symm huc, Ne.symm hvc])
    h20 h97 (by simpa [_L0] using h110)
 · have h49 : 8 ≤ P₁.length := by omega
   have h51 : P₂.Sublist [w₀, dup, dM, v₀, v₁, dup] := by
    have h92 : P₂ = (T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]).drop P₁.length := by
     have h := congrArg (List.drop P₁.length) h47; rw [List.drop_left] at h; exact h
    rw [h92]
    have h_eq : T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup] =
     (T_w ++ [dM, dup, x₁, x₂]) ++ [w₀, dup, dM, v₀, v₁, dup] := by simp [_L0]
    have h8 : (T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]).drop 8 = [w₀, dup, dM, v₀, v₁, dup] := by
     rw [h_eq]
     have : (T_w ++ [dM, dup, x₁, x₂]).length = 8 := by simp [h56]
     rw [← this, List.drop_left]
    conv_rhs => rw [← h8]
    exact List.drop_sublist_drop_left (T_w ++ [dM, dup, x₁, x₂, w₀, dup, dM, v₀, v₁, dup]) h49
   let S₃ : Finset ℕ := {w₀, v₀, v₁}
   have h29 : S₃.card = 3 := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h98
    rw [_L72 (by simp [h98.1.2.2.1, h98.1.2.2.2]), _L30 h98.2.2.2.1]
   have h28 : ((P₂ ++ W').filter (fun z => decide (z ∈ S₃))).length ≤ 6 := by
    rw [_L18, _L5]
    have h1 : (P₂.filter (fun z => decide (z ∈ S₃))).length ≤ 3 := by
     have hs := (h51.filter (fun z => decide (z ∈ S₃))).length_le
     have hfl : ([w₀, dup, dM, v₀, v₁, dup].filter (fun z => decide (z ∈ S₃))).length = 3 := by
      simp only [_L16, _L3, _L14, or_false, not_or] at h98
      have h93 : dup ∉ S₃ := by simp [S₃, Ne.symm h98.1.1, h98.2.1.2.1, h98.2.1.2.2]
      have h104 : dM ∉ S₃ := by simp [S₃, Ne.symm h98.1.2.1, h98.2.2.1.1, h98.2.2.1.2]
      have hwS : w₀ ∈ S₃ := by simp [S₃]
      have h114 : v₀ ∈ S₃ := by simp [S₃]
      have h115 : v₁ ∈ S₃ := by simp [S₃]
      simp [_L91, hwS, h93, h104, h114, h115]
     omega
    have h2 : (W'.filter (fun z => decide (z ∈ S₃))).length = 3 := by
     rw [_d244]
     calc ∑ z ∈ S₃, W'.count z = ∑ _z ∈ S₃, 1 := by
           refine _L89 rfl (fun z hz => ?_)
           have hzC : z ∈ C := (h83 z).mp (by
             simp only [S₃, _L26, _L17] at hz
             rcases hz with rfl | rfl | rfl <;> simp)
           exact _L39 (_d238 h70 z) (_L13.mpr ((h57 z).mpr hzC))
       _ = 3 := by simp [_L102, h29]
    omega
   obtain ⟨σ₃, hσnd, hσiff, hσnot⟩ := _d255 h29
    (fun z hz => by rw [_L37] at hz; exact of_decide_eq_true hz.2) h28
   have h41 : ¬ σ₃.Sublist (P₂ ++ W') := fun h =>
    hσnot (_d12 h (fun z hz => decide_eq_true ((hσiff z).mp hz)))
   have h9 : ¬ [dM, dup].Sublist P₀ := by
    intro h110; rw [h66, h15] at h110
    have h38 : dM ∉ [dup', v₁', v₀', dM', dup'] := by
     simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'
     rw [← h15]
     simp [h5nd'.1.1, h5nd'.1.2.1, h5nd'.1.2.2.1, h5nd'.1.2.2.2]
    have h1 : ([dup] : List ℕ).Sublist [dM] :=
     _d15
      (show ([dM] ++ [dup]).Sublist ([dup', v₁', v₀', dM', dup'] ++ [dM]) from h110)
      (by rw [_L6]; exact h38)
    rw [_L6, _L11] at h1
    exact h61 h1
   have h17 : S₃ ⊆ C := fun z hz => (h83 z).mp (by
    simp only [S₃, _L26, _L17] at hz
    rcases hz with rfl | rfl | rfl <;> simp)
   have hσ_b : c ∉ σ₃ := fun h => (_L1.mp (h17 ((hσiff c).mp h))).2 (by simp)
   have hdM_not_σ : dM ∉ σ₃ := fun h => by
    have := (hσiff dM).mp h; simp only [_L16, _L3, _L14, or_false, not_or] at h98; simp [S₃, Ne.symm h98.1.2.1, h98.2.2.1.1, h98.2.2.1.2] at this
   have hdup_not_σ : dup ∉ σ₃ := fun h => by
    have := (hσiff dup).mp h; simp only [_L16, _L3, _L14, or_false, not_or] at h98; simp [S₃, Ne.symm h98.1.1, h98.2.1.2.1, h98.2.1.2.2] at this
   have h105 : dM ≠ c := fun h => (_L1.mp ((h83 dM).mp (by simp))).2 (by simp [h])
   have h94 : dup ≠ c := fun h => (_L1.mp ((h83 dup).mp (by simp))).2 (by simp [h])
   have h40 : ([dM, dup] ++ [c] ++ σ₃).Nodup := by
    simp only [_L31, _L23, _L16, _L3]
    exact ⟨by simp [Ne.symm h61, h105, hdM_not_σ], by simp [h94, hdup_not_σ], hσ_b, hσnd⟩
   have h19 : ∀ z, z ∈ [dM, dup] ++ [c] ++ σ₃ ↔ z ∈ B := fun z => by
    by_cases hzc : z = c
    · simp [hzc, hcB]
    · simp only [_L31, _L23, _L3, hzc, false_or]
      constructor
      · rintro (hz | hz | hzσ)
        · rw [hz]; exact (_L1.mp ((h83 dM).mp (by simp))).1
        · rw [hz]; exact (_L1.mp ((h83 dup).mp (by simp))).1
        · exact (_L1.mp (h17 ((hσiff z).mp hzσ))).1
      · intro hzB
        have hzC : z ∈ C := _L1.mpr ⟨hzB, by simp [hzc]⟩
        have hz5 := (h83 z).mpr hzC; simp only [_L3, _L14, or_false] at hz5
        rcases hz5 with rfl | rfl | rfl | rfl | rfl
        · right; right; exact (hσiff _).mpr (by simp [S₃])
        · right; left; rfl
        · left; rfl
        · right; right; exact (hσiff _).mpr (by simp [S₃])
        · right; right; exact (hσiff _).mpr (by simp [S₃])
   have h110 := h95.2 ([dM, dup] ++ [c] ++ σ₃) h40 h19; rw [h34] at h110
   exact _d253 h100 h101 (by simp [Ne.symm h105, Ne.symm h94]) hσ_b
    h9 h41 (by simpa [_L0] using h110)
private lemma _d277 {A : Finset ℕ} {s U rest_U pre_W W : List ℕ} {a : ℕ}
 (hA : A.card = 7) (hg : GoodA A s) (h148 : s.length = 38)
 (h125 : ∀ z ∈ A, 4 ≤ s.count z)
 (h115 : s = U ++ [a] ++ rest_U) (haA : a ∈ A) (haU : a ∉ U)
 (h121 : U.Nodup) (h106 : ∀ z, z ∈ U ↔ z ∈ A \ {a}) (h107 : U.length = 6)
 (h81 : (rest_U.filter (fun z => decide (z ≠ a))).length = 28)
 (h116 : s = pre_W ++ [a] ++ W) (haW : a ∉ W)
 (h122 : W.Nodup) (h108 : ∀ z, z ∈ W ↔ z ∈ A \ {a}) (h109 : W.length = 6) :
 False := by
 have h55 : rest_U.length = 31 := by
  have h := congrArg List.length h115; simp only [_L5, _L15, h148, h107] at h; omega
 obtain ⟨M, h75, h54, _⟩ := _d226
  (show s = (U ++ [a]) ++ rest_U by simpa [_L0] using h115)
  (show s = pre_W ++ ([a] ++ W) by simpa [_L0] using h116)
  (by simp [h109, h55])
 let B := A \ {a}
 have hB : B.card = 6 := by rw [_d236 haA, hA]
 let M_noa := M.filter (fun z => decide (z ≠ a))
 let S₆_r := rest_U.filter (fun z => decide (z ≠ a))
 let S₆_l := pre_W.filter (fun z => decide (z ≠ a))
 have h145 : GoodA B S₆_r := by
  have hg' : GoodA A (U ++ ([a] ++ rest_U)) := by rw [← _L0, ← h115]; exact hg
  have hr := _d239 hg' haA haU
  rwa [_L28, _d269] at hr
 have h144 : GoodA B S₆_l := by
  have hg' : GoodA A ((pre_W ++ [a]) ++ W) := by rw [← h116]; exact hg
  have hl := _d240 hg' haA haW
  have hfl : (pre_W ++ [a]).filter (fun z => decide (z ≠ a)) = S₆_l := by rw [_L18, _d270, _L25]
  rwa [hfl] at hl
 have h84 : S₆_r = M_noa ++ W := by
  dsimp [S₆_r, M_noa]; rw [h54, _L18, _L28, _d269, _d242 haW]
 have h82 : S₆_l = U ++ M_noa := by
  dsimp [S₆_l, M_noa]
  rw [h75, _L0 U, _L18, _L28,
   _d269, _d242 haU]
 have h61 : S₆_r.length = 28 := h81
 have h60 : S₆_l.length = 28 := by
  have h1 : S₆_l.length = U.length + M_noa.length := by rw [h82, _L5]
  have h2 : S₆_r.length = M_noa.length + W.length := by rw [h84, _L5]
  omega
 have h43 : ∀ z ∈ B, 3 ≤ S₆_r.count z := fun z hzB => by
  have hzA : z ∈ A := (_L1.mp hzB).1
  have hza : z ≠ a := fun h => (_L1.mp hzB).2 (by simp [h])
  have h4 := h125 z hzA
  have h155 : U.count z = 1 :=
   _L39 (_d238 h121 z) (_L13.mpr ((h106 z).mpr hzB))
  have h150 : s.count z = U.count z + S₆_r.count z := by
   have ha0 : ([a] : List ℕ).count z = 0 := _L9.mpr (by simp [hza])
   have hf : S₆_r.count z = rest_U.count z := by simp [S₆_r, _L86, hza]
   rw [h115, _L2, _L2, ha0, hf]; omega
  omega
 obtain ⟨b, hbB, U₀, M_tail, T_w, dup, dM, v₀, v₁, x₁, x₂, w₀, W_rest,
  h14, h141, h87, h104, h135, h118, h65, h154, h9,
  _, _, _, _, _, hU5, hU6⟩ :=
  _d274 hB h145 h61 h43 h84 h122 h108
 have h57 : M_noa = U₀ ++ [b] ++ M_tail := by
  have h1 : M_noa ++ W = (U₀ ++ [b] ++ M_tail) ++ W := by simpa [_L0] using h84.symm.trans h14
  exact _L166 h1
 let C := B \ {b}
 have hC : C.card = 5 := by rw [_d236 hbB, hB]
 have h152 : w₀ ∈ C := (h118 w₀).mp (by simp)
 have h151 : w₀ ∈ B := (_L1.mp h152).1
 have h153 : w₀ ≠ b := fun h => (_L1.mp h152).2 (by simp [h])
 have h56 : w₀ ∈ M_tail := by
  have hm : w₀ ∈ M_tail.filter (fun z => decide (z ≠ b)) := by rw [h9]; simp
  exact (_L37.mp hm).1
 obtain ⟨M_pre, M_suf, h37, h100⟩ := split_last_mem h56
 have h78 : w₀ ∉ [dup, dM, v₀, v₁, dup] := by
  simp only [_L16, _L3, _L14, or_false, not_or] at h135
  simp [h135.1.1, h135.1.2.1, h135.1.2.2.1, h135.1.2.2.2]
 have h35 : M_suf.filter (fun z => decide (z ≠ b)) = [dup, dM, v₀, v₁, dup] ∧
  M_pre.filter (fun z => decide (z ≠ b)) = T_w ++ [dM, dup, x₁, x₂] := by
  have h1 : (M_pre.filter (fun z => decide (z ≠ b))) ++ [w₀] ++ (M_suf.filter (fun z => decide (z ≠ b))) =
   (T_w ++ [dM, dup, x₁, x₂]) ++ [w₀] ++ [dup, dM, v₀, v₁, dup] := by
   have h99 : ([w₀] : List ℕ).filter (fun z => decide (z ≠ b)) = [w₀] := by simp [h153]
   have h2 := h9; rw [h37, _L18, _L18, h99] at h2; simpa [_L0] using h2
  have h74 : w₀ ∉ M_suf.filter (fun z => decide (z ≠ b)) := fun h =>
   h100 (_L37.mp h).1
  have h149 := _d267 h1 h74 h78; exact ⟨h149.2, h149.1⟩
 have h83 : S₆_l = (U ++ U₀ ++ [b] ++ M_pre) ++ [w₀] ++ M_suf := by rw [h82, h57, h37]; simp [_L0]
 have h136 : (B \ {w₀}).card = 5 := by rw [_d236 h151, hB]
 have h130 : GoodA (B \ {w₀}) ((U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀))) := by
  have hg' : GoodA B (((U ++ U₀ ++ [b] ++ M_pre) ++ [w₀]) ++ M_suf) := by rw [← h83]; exact h144
  have hl := _d240 hg' h151 h100
  have hfl : ((U ++ U₀ ++ [b] ++ M_pre) ++ [w₀]).filter (fun z => decide (z ≠ w₀)) =
   (U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀)) := by
   rw [_L18, _d270, _L25]
  rwa [hfl] at hl
 have h8 : 19 ≤ ((U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀))).length :=
  m5_lb h130 h136
 have h36 : 5 ≤ M_suf.length := by
  have h1 := _L96 (fun z => decide (z ≠ b)) M_suf
  rw [h35.1] at h1; simp at h1; exact h1
 have h134 : U.count w₀ = 1 :=
  _L39 (_d238 h121 w₀) (_L13.mpr ((h106 w₀).mpr h151))
 have h117 : 1 ≤ U₀.count w₀ := _L13.mpr (h87 w₀ h152)
 have h76 : M_pre.count w₀ = 1 := by
  have h1 : M_pre.count w₀ = (M_pre.filter (fun z => decide (z ≠ b))).count w₀ := by simp [_L86, h153]
  rw [h1, h35.2, _L2]
  have h132 : w₀ ∉ [dM, dup, x₁, x₂] := by
   simp only [_L16, _L3, _L14, or_false, not_or] at h135
   rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [h135.1.1, h135.1.2.1, h135.1.2.2.1, h135.1.2.2.2]
  have h103 : [w₀, dup, v₀, v₁].Nodup := _d272 h135
  have hc1 : T_w.count w₀ = 1 := _d268 h65 h103 (by simp)
  rw [hc1, _L9.mpr h132]
 have h93 := _d210 (U ++ U₀ ++ [b] ++ M_pre) w₀
 have h96 : (U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ∉ ({w₀} : Finset ℕ))) =
  (U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀)) := by simp [_L17]
 rw [h96] at h93
 have h13 : (U ++ U₀ ++ [b] ++ M_pre).length + 1 + M_suf.length = 28 := by
  have h := congrArg List.length h83; rw [h60] at h; simp only [_L5, _L15] at h ⊢; omega
 have h22 : (U ++ U₀ ++ [b] ++ M_pre).count w₀ = 1 + U₀.count w₀ + 1 := by
  have hb0 : ([b] : List ℕ).count w₀ = 0 := _L9.mpr (by simp [h153])
  simp only [_L2, h134, hb0, h76]
 have h23 : M_suf.length = 5 := by omega
 have h16 : U₀.count w₀ = 1 := by omega
 have h0 : ((U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀))).length = 19 := by omega
 have h20 : b ∉ M_suf := by
  have h113 := _d210 M_suf b
  have h114 : M_suf.filter (fun z => decide (z ∉ ({b} : Finset ℕ))) =
   M_suf.filter (fun z => decide (z ≠ b)) := by simp [_L17]
  rw [h114, h35.1] at h113
  simp only [_L34, _L78] at h113
  exact _L9.mp (by omega)
 let U_now0 := (U.filter (fun z => decide (z ≠ w₀))).reverse
 have h27 : U_now0.length = 5 := by
  have h142 := _d210 U w₀
  have h143 : U.filter (fun z => decide (z ∉ ({w₀} : Finset ℕ))) =
   U.filter (fun z => decide (z ≠ w₀)) := by simp [_L17]
  rw [h143] at h142
  have : U_now0.length = (U.filter (fun z => decide (z ≠ w₀))).length := _L71
  omega
 have h48 : U_now0.Nodup := _L119.mpr (h121.sublist _L107)
 have h28 : ∀ z ∈ U_now0, z ∈ B \ {w₀} := fun z hz => by
  rw [_L42, _L37, decide_eq_true_eq] at hz
  exact _L1.mpr ⟨(h106 z).mp hz.1, by simp [hz.2]⟩
 obtain ⟨w₀_u, W_u_rest, h19⟩ : ∃ w₀_u W_u_rest, U_now0 = w₀_u :: W_u_rest := by
  cases h : U_now0 with
  | nil => simp [h] at h27
  | cons w₀_u W_u_rest => exact ⟨w₀_u, W_u_rest, rfl⟩
 have h89 : W_u_rest.length = 4 := by rw [h19] at h27; simp at h27; exact h27
 let P₁₄'_raw := ((U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀))).reverse
 have h98 : ((U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀))).reverse =
  P₁₄'_raw ++ w₀_u :: W_u_rest := by
  have h1 : U ++ U₀ ++ [b] ++ M_pre = U ++ (U₀ ++ [b] ++ M_pre) := by simp [_L0]
  rw [h1, _L18, _L27]
  dsimp [P₁₄'_raw]
  rw [show (U.filter (fun z => decide (z ≠ w₀))).reverse = U_now0 from rfl, h19]
 have h40 : P₁₄'_raw.length = 14 := by
  have h1 := congrArg List.length h98; rw [_L71, h0, _L5, _L34, h89] at h1; omega
 have h53 : GoodA (B \ {w₀}) (P₁₄'_raw ++ w₀_u :: W_u_rest) := by rw [← h98]; exact _d8 h130
 obtain ⟨_, T_w', dup', dM', v₀', v₁', x₁', x₂', h5nd', h5iff', hTw_perm', hx12', h58⟩ :=
  _d261 h136 h40 (h19 ▸ h48) h89
   (fun z hz => h28 z (h19 ▸ hz)) h53
 have h32 : (U ++ U₀ ++ [b] ++ M_pre).count dup' = 5 := by
  have h52 : dup' ∈ B \ {w₀} := (h5iff' dup').mp (by simp)
  have h69 : dup' ≠ w₀ := fun h => (_L1.mp h52).2 (by simp [h])
  have h1 : (U ++ U₀ ++ [b] ++ M_pre).count dup' =
   ((U ++ U₀ ++ [b] ++ M_pre).filter (fun z => decide (z ≠ w₀))).count dup' := by
   simp [_L86, h69]
  rw [h1, ← _L151, h98, h58]
  have h68 : dup' ∈ w₀_u :: W_u_rest := by
   rw [← h19, _L42, _L37, decide_eq_true_eq]
   have hzB := (_L1.mp h52).1; exact ⟨(h106 dup').mpr hzB, h69⟩
  have h51 : (w₀_u :: W_u_rest).count dup' = 1 :=
   _L39 (_d238 (h19 ▸ h48) dup') (_L13.mpr h68)
  have h85 : [w₀_u, dup', v₀', v₁'].Nodup := _d272 h5nd'
  have h50 : T_w'.count dup' = 1 := _d268 hTw_perm' h85 (by simp)
  simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'
  have h110 : [dM', dup', x₁', x₂', w₀_u, dup', dM', v₀', v₁', dup'].count dup' = 3 := by
   rcases hx12' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [_L64, Ne.symm h5nd'.1.1, h5nd'.1.1, Ne.symm h5nd'.2.1.1, h5nd'.2.1.1,
     h5nd'.2.1.2.1, Ne.symm h5nd'.2.1.2.1, h5nd'.2.1.2.2, Ne.symm h5nd'.2.1.2.2]
  rw [_L2, _L2, h50, h110, h51]
 rcases h104 with hU0_5 | hU0_6
 · have hM2 := (hU5 hU0_5).1
   have h45 : U₀.toFinset = C := by
    apply _L87
    · intro z hz
      exact _L1.mpr ⟨h145.1 z (by rw [h14]; simp [_L24.mp hz]),
       fun h => h141 (by simp at h; exact h ▸ _L24.mp hz)⟩
    · exact _L36 (fun z hz => _L24.mpr (h87 z hz))
   have h105 : U₀.Nodup := by
    have h131 : U₀.toFinset.card = U₀.length := by rw [h45, hC, hU0_5]
    exact _L148.mp ((_L146 U₀).eq_of_length (by rw [← _L147]; exact h131))
   have h10 : M_pre.count b = 2 := by
    have h1 := congrArg (List.count b) h37
    rw [_L2, _L2, _L9.mpr (by simp [Ne.symm h153] : b ∉ [w₀]),
     _L9.mpr h20] at h1
    omega
   have h52 : dup' ∈ B \ {w₀} := (h5iff' dup').mp (by simp)
   have h94 : dup' ∈ B := (_L1.mp h52).1
   have h70 : dup' ≠ w₀ := fun h => (_L1.mp h52).2 (by simp [h])
   have h138 : U.count dup' = 1 :=
    _L39 (_d238 h121 dup') (_L13.mpr ((h106 dup').mpr h94))
   have h147 : (U ++ U₀ ++ [b] ++ M_pre).count dup' ≤ 4 := by
    rw [_L2, _L2, _L2, h138]
    by_cases hdb : dup' = b
    · subst hdb
      rw [_L9.mpr h141, _L51, beq_self_eq_true, if_pos rfl, h10]
    · have hb0 : ([b] : List ℕ).count dup' = 0 := _L9.mpr (by simp [hdb])
      have h120 : U₀.count dup' = 1 :=
       _L39 (_d238 h105 dup')
        (_L13.mpr (h87 dup' (_L1.mpr ⟨h94, by simp [hdb]⟩)))
      have h79 : M_pre.count dup' = (M_pre.filter (fun z => decide (z ≠ b))).count dup' := by simp [_L86, hdb]
      rw [hb0, h120, h79, h35.2, _L2]
      have h95 : dup' ∈ C := _L1.mpr ⟨h94, by simp [hdb]⟩
      have h5m := (h118 dup').mpr h95; simp only [_L3, _L14, or_false] at h5m; have h103 : [w₀, dup, v₀, v₁].Nodup := _d272 h135; simp only [_L16, _L3, _L14, or_false, not_or] at h135
      rcases h5m with h | h | h | h | h
      · exact absurd h h70
      · rw [h]
        have htc : T_w.count dup = 1 := _d268 h65 h103 (by simp)
        rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         simp [_L64, htc, h135.2.1.1, Ne.symm h135.2.1.1, h135.2.1.2.1,
          Ne.symm h135.2.1.2.1, h135.2.1.2.2, Ne.symm h135.2.1.2.2]
      · rw [h]
        have htc : T_w.count dM = 0 := _L9.mpr (fun hm => by
         have := h65.mem_iff.mp hm
         simp [Ne.symm h135.1.2.1, Ne.symm h135.2.1.1, h135.2.2.1.1, h135.2.2.1.2] at this)
        rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         simp [_L64, htc, h135.2.1.1, Ne.symm h135.2.1.1, h135.2.2.1.1,
          Ne.symm h135.2.2.1.1, h135.2.2.1.2, Ne.symm h135.2.2.1.2]
      · rw [h]
        have htc : T_w.count v₀ = 1 := _d268 h65 h103 (by simp)
        rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         simp [_L64, htc, h135.2.1.2.1, Ne.symm h135.2.1.2.1, h135.2.2.1.1,
          Ne.symm h135.2.2.1.1, h135.2.2.2.1, Ne.symm h135.2.2.2.1]
      · rw [h]
        have htc : T_w.count v₁ = 1 := _d268 h65 h103 (by simp)
        rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
         simp [_L64, htc, h135.2.1.2.2, Ne.symm h135.2.1.2.2, h135.2.2.1.2,
          Ne.symm h135.2.2.1.2, h135.2.2.2.1, Ne.symm h135.2.2.2.1]
   omega
 · have hM1 := (hU6 hU0_6).1
   have h10 : M_pre.count b = 1 := by
    have h1 := congrArg (List.count b) h37
    rw [_L2, _L2, _L9.mpr (by simp [Ne.symm h153] : b ∉ [w₀]),
     _L9.mpr h20] at h1
    omega
   obtain ⟨P₁, P₂, h11, h139⟩ := split_first_mem (_L13.mp (by omega : 0 < M_pre.count b))
   have h140 : b ∉ P₂ := _L9.mp (by
    have h := congrArg (List.count b) h11
    simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
     _L9.mpr h139] at h; omega)
   have h102 : S₆_l = (U ++ U₀ ++ [b] ++ P₁) ++ [b] ++ (P₂ ++ [w₀] ++ M_suf) := by rw [h83, h11]; simp [_L0]
   have h30 : b ∉ P₂ ++ [w₀] ++ M_suf := by simp [h140, Ne.symm h153, h20]
   have h146 : GoodA C ((U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b))) := by
    have hg' : GoodA B (((U ++ U₀ ++ [b] ++ P₁) ++ [b]) ++ (P₂ ++ [w₀] ++ M_suf)) := by rw [← h102]; exact h144
    have hl := _d240 hg' hbB h30
    have hfl : ((U ++ U₀ ++ [b] ++ P₁) ++ [b]).filter (fun z => decide (z ≠ b)) =
     (U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b)) := by
     rw [_L18, _d270, _L25]
    rwa [hfl] at hl
   have h90 : 19 ≤ ((U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b))).length :=
    m5_lb h146 hC
   have h113 := _d210 (U ++ U₀ ++ [b] ++ P₁) b
   have h114 : (U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ∉ ({b} : Finset ℕ))) =
    (U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b)) := by simp [_L17]
   rw [h114] at h113
   have h124 : U.count b = 1 :=
    _L39 (_d238 h121 b) (_L13.mpr ((h106 b).mpr hbB))
   have h29 : (U ++ U₀ ++ [b] ++ P₁).count b = 2 := by
    simp only [_L2, h124, _L9.mpr h141, _L51,
     beq_self_eq_true, ↓reduceIte, _L9.mpr h139]
   have h25 : (U ++ U₀ ++ [b] ++ P₁).length + 1 + (P₂ ++ [w₀] ++ M_suf).length = 28 := by
    have h := congrArg List.length h102; rw [h60] at h; simp only [_L5, _L15] at h ⊢; omega
   have h80 : P₂ = [] := by
    have h73 : (P₂ ++ [w₀] ++ M_suf).length ≤ 6 := by omega
    simp only [_L5, _L15, h23] at h73
    exact _L122 (by omega)
   subst h80; simp only [_L25] at h11
   have h101 : P₁ = T_w ++ [dM, dup, x₁, x₂] := by
    have h1 : M_pre.filter (fun z => decide (z ≠ b)) = P₁ := by
     rw [h11, _L18, _d270, _L25,
      _d242 h139]
    rw [← h1, h35.2]
   have h39 : P₁₄'_raw =
    [b] ++ (P₁.filter (fun z => decide (z ≠ w₀))).reverse ++ [b] ++
     (U₀.filter (fun z => decide (z ≠ w₀))).reverse := by
    dsimp [P₁₄'_raw]; rw [h11, _L0 U₀ [b] (P₁ ++ [b])]
    have h111 : ([b] : List ℕ).filter (fun z => decide (z ≠ w₀)) = [b] := by simp [Ne.symm h153]
    simp only [_L18, h111, _L27, _L62,
     _L77, _L23, _L0]
    rfl
   have h77 : w₀ ∉ [dM, dup, x₁, x₂] := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h135
    rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
     simp [h135.1.1, h135.1.2.1, h135.1.2.2.1, h135.1.2.2.2]
   have h59 : (P₁.filter (fun z => decide (z ≠ w₀))).reverse =
    [x₂, x₁, dup, dM] ++ (T_w.filter (fun z => decide (z ≠ w₀))).reverse := by
    rw [h101, _L18, _d242 h77, _L27]
    simp
   have h6 : (T_w.filter (fun z => decide (z ≠ w₀))).reverse.length = 3 := by
    have h142 := _d210 T_w w₀
    have h143 : T_w.filter (fun z => decide (z ∉ ({w₀} : Finset ℕ))) =
     T_w.filter (fun z => decide (z ≠ w₀)) := by simp [_L17]
    rw [h143] at h142
    have h103 : [w₀, dup, v₀, v₁].Nodup := _d272 h135
    have htc : T_w.count w₀ = 1 := _d268 h65 h103 (by simp)
    have htl : T_w.length = 4 := by rw [h65.length_eq]; simp
    rw [_L71]; omega
   have h7 : (U₀.filter (fun z => decide (z ≠ w₀))).reverse.length = 5 := by
    have h142 := _d210 U₀ w₀
    have h143 : U₀.filter (fun z => decide (z ∉ ({w₀} : Finset ℕ))) =
     U₀.filter (fun z => decide (z ≠ w₀)) := by simp [_L17]
    rw [h143] at h142
    rw [_L71]; omega
   have h64 : T_w'.length = 4 := by rw [hTw_perm'.length_eq]; simp
   have h91 : dM' = dM := by
    have h1 : (T_w' ++ [dM']) ++ [dup', x₁', x₂', w₀_u, dup', dM', v₀', v₁', dup'] =
     ([b, x₂, x₁, dup] ++ [dM]) ++
      ((T_w.filter (fun z => decide (z ≠ w₀))).reverse ++ [b] ++
       (U₀.filter (fun z => decide (z ≠ w₀))).reverse) := by
     have h := h58.symm.trans h39; rw [h59] at h; simpa [_L0] using h
    have h2 := (_L83 h1 (by simp [h64])).1
    have h3 := (_L83 h2 (by simp [h64])).2
    simpa using h3
   have h15 : (U₀.filter (fun z => decide (z ≠ w₀))).reverse = [dup', dM', v₀', v₁', dup'] := by
    have h1 : (T_w' ++ [dM', dup', x₁', x₂', w₀_u]) ++ [dup', dM', v₀', v₁', dup'] =
     ([b] ++ (P₁.filter (fun z => decide (z ≠ w₀))).reverse ++ [b]) ++
      (U₀.filter (fun z => decide (z ≠ w₀))).reverse := by
     calc (T_w' ++ [dM', dup', x₁', x₂', w₀_u]) ++ [dup', dM', v₀', v₁', dup']
         = P₁₄'_raw := by simp [h58, _L0]
       _ = ([b] ++ (P₁.filter (fun z => decide (z ≠ w₀))).reverse ++ [b]) ++
             (U₀.filter (fun z => decide (z ≠ w₀))).reverse := by
           simp [h39, _L0]
    have h12 : (P₁.filter (fun z => decide (z ≠ w₀))).reverse.length = 7 := by rw [h59, _L5, h6]; simp
    have h97 : (T_w' ++ [dM', dup', x₁', x₂', w₀_u]).length =
     ([b] ++ (P₁.filter (fun z => decide (z ≠ w₀))).reverse ++ [b]).length := by
     simp only [_L5, _L34, _L78, h64, h12]
    exact (_L83 h1 h97).2.symm
   let U_nob := (U.filter (fun z => decide (z ≠ b))).reverse
   have h46 : U_nob.length = 5 := by
    have h142 := _d210 U b
    have h143 : U.filter (fun z => decide (z ∉ ({b} : Finset ℕ))) =
     U.filter (fun z => decide (z ≠ b)) := by simp [_L17]
    rw [h143] at h142
    rw [_L71]; omega
   have h66 : U_nob.Nodup := _L119.mpr (h121.sublist _L107)
   have h47 : ∀ z ∈ U_nob, z ∈ C := fun z hz => by
    rw [_L42, _L37, decide_eq_true_eq] at hz
    exact _L1.mpr ⟨(h106 z).mp hz.1, by simp [hz.2]⟩
   obtain ⟨w₀_b, W_b_rest, h26⟩ : ∃ w₀_b W_b_rest, U_nob = w₀_b :: W_b_rest := by
    cases h : U_nob with
    | nil => simp [h] at h46
    | cons w₀_b W_b_rest => exact ⟨w₀_b, W_b_rest, rfl⟩
   have h88 : W_b_rest.length = 4 := by rw [h26] at h46; simp at h46; exact h46
   have h49 : ((U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b))).reverse =
    (P₁.reverse ++ U₀.reverse) ++ w₀_b :: W_b_rest := by
    have h1 : (U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b)) =
     U.filter (fun z => decide (z ≠ b)) ++ U₀ ++ P₁ := by
     simp only [_L18, _d242 h141, _d242 h139,
      _d270, _L25]
    rw [h1]
    simp only [_L27, _L0]
    rw [show (U.filter (fun z => decide (z ≠ b))).reverse = U_nob from rfl, h26]
   have h41 : (P₁.reverse ++ U₀.reverse).length = 14 := by
    have h137 : P₁.length = 8 := by rw [h101, _L5, h65.length_eq]; simp
    simp [_L5, _L71, h137, hU0_6]
   have h72 : GoodA C ((P₁.reverse ++ U₀.reverse) ++ w₀_b :: W_b_rest) := by rw [← h49]; exact _d8 h146
   obtain ⟨_, T_w'', dup'', dM'', v₀'', v₁'', x₁'', x₂'', h5nd'', h5iff'', hTw_perm'', hx12'', h38⟩ :=
    _d261 hC h41 (h26 ▸ h66) h88
     (fun z hz => h47 z (h26 ▸ hz)) h72
   have h44 : T_w''.length = 4 := by rw [hTw_perm''.length_eq]; simp
   have h86 : T_w.length = 4 := by rw [h65.length_eq]; simp
   have h42 : P₁.reverse = [x₂, x₁, dup, dM] ++ T_w.reverse := by rw [h101, _L27]; simp
   have h62 : T_w'' = [x₂, x₁, dup, dM] := by
    have h1 : T_w'' ++ [dM'', dup'', x₁'', x₂'', w₀_b, dup'', dM'', v₀'', v₁'', dup''] =
     [x₂, x₁, dup, dM] ++ (T_w.reverse ++ U₀.reverse) := by
     simpa [h42, _L0] using h38.symm
    exact (_L83 h1 (by simp [h44])).1
   have h21 : dM'' = w₀ := by
    have hw0_not_Tw'' : w₀ ∉ T_w'' := by
     rw [h62]
     simp only [_L16, _L3, _L14, or_false, not_or] at h135
     rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [h135.1.1, h135.1.2.1, h135.1.2.2.1, h135.1.2.2.2]
    have hw0_5'' := (h5iff'' w₀).mpr h152; simp only [_L3, _L14, or_false] at hw0_5''
    rcases hw0_5'' with h | h | h | h | h
    · exact absurd (hTw_perm''.mem_iff.mpr (by simp [h])) hw0_not_Tw''
    · exact absurd (hTw_perm''.mem_iff.mpr (by simp [h])) hw0_not_Tw''
    · exact h.symm
    · exact absurd (hTw_perm''.mem_iff.mpr (by simp [h])) hw0_not_Tw''
    · exact absurd (hTw_perm''.mem_iff.mpr (by simp [h])) hw0_not_Tw''
   have h128 : dM ∈ C := (h118 dM).mp (by simp)
   have h112 : dM ≠ w₀ := by
    simp only [_L16, _L3, _L14, or_false, not_or] at h135
    exact Ne.symm h135.1.2.1
   have h127 : dM ∈ B := (_L1.mp h128).1
   have h129 : dM ≠ b := fun h => (_L1.mp h128).2 (by simp [h])
   have h31 : U₀.count dM = 1 := by
    have h1 : U₀.count dM = (U₀.filter (fun z => decide (z ≠ w₀))).count dM := by simp [_L86, h112]
    rw [h1, ← _L151, h15, ← h91]
    simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'
    simp [_L64, h5nd'.2.1.1, Ne.symm h5nd'.2.1.1, h5nd'.2.2.1.1, Ne.symm h5nd'.2.2.1.1,
     h5nd'.2.2.1.2, Ne.symm h5nd'.2.2.1.2]
   have h67 : ((P₁.reverse ++ U₀.reverse) ++ w₀_b :: W_b_rest).count dM = 3 := by
    have h71 : ((U ++ U₀ ++ [b] ++ P₁).filter (fun z => decide (z ≠ b))).count dM =
     (U ++ U₀ ++ [b] ++ P₁).count dM := by
     simp only [_L86, decide_eq_true h129, ↓reduceIte]
    rw [← h49, _L151, h71]
    have h138 : U.count dM = 1 :=
     _L39 (_d238 h121 dM) (_L13.mpr ((h106 dM).mpr h127))
    have hb0 : ([b] : List ℕ).count dM = 0 := _L9.mpr (by simp [h129])
    have h119 : P₁.count dM = 1 := by
     rw [h101, _L2]
     have htc : T_w.count dM = 0 := _L9.mpr (fun h => by
      have := h65.mem_iff.mp h; simp only [_L16, _L3, _L14, or_false, not_or] at h135
      simp [Ne.symm h135.1.2.1, Ne.symm h135.2.1.1, h135.2.2.1.1, h135.2.2.1.2] at this)
     simp only [_L16, _L3, _L14, or_false, not_or] at h135
     rcases h154 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [htc, _L64, h135.2.1.1, Ne.symm h135.2.1.1, h135.2.2.1.1,
       Ne.symm h135.2.2.1.1, h135.2.2.1.2, Ne.symm h135.2.2.1.2]
    simp only [_L2, h138, h31, hb0, h119]
   have h34 : w₀_b = dM := by
    have hdM_5'' := (h5iff'' dM).mpr h128
    have h123 : (w₀_b :: W_b_rest).count dM = 1 :=
     _L39 (_d238 (h26 ▸ h66) dM)
      (_L13.mpr (by rw [← h26, _L42, _L37]; exact ⟨(h106 dM).mpr h127, decide_eq_true h129⟩))
    rw [h38, _L2, h123] at h67
    simp only [_L3, _L14, or_false] at hdM_5''
    have h63 : [w₀_b, dup'', v₀'', v₁''].Nodup := _d272 h5nd''; simp only [_L16, _L3, _L14, or_false, not_or] at h5nd''
    rcases hdM_5'' with h | h | h | h | h
    · exact h.symm
    · rw [h] at h67
      have htc : T_w''.count dup'' = 1 := _d268 hTw_perm'' h63 (by simp)
      rcases hx12'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       simp only [_L2, _L64, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, h5nd''.2.1.1, Ne.symm h5nd''.2.1.1, h5nd''.2.1.2.1, Ne.symm h5nd''.2.1.2.1,
        h5nd''.2.1.2.2, Ne.symm h5nd''.2.1.2.2, h5nd''.1.1, Ne.symm h5nd''.1.1] at htc h67 <;> omega
    · exact absurd (h.trans h21) h112
    · rw [h] at h67
      have htc : T_w''.count v₀'' = 1 := _d268 hTw_perm'' h63 (by simp)
      rcases hx12'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       simp only [_L2, _L64, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, h5nd''.2.1.2.1, Ne.symm h5nd''.2.1.2.1, h5nd''.2.2.1.1, Ne.symm h5nd''.2.2.1.1,
        h5nd''.2.2.2.1, Ne.symm h5nd''.2.2.2.1, h5nd''.1.2.2.1, Ne.symm h5nd''.1.2.2.1] at htc h67 <;> omega
    · rw [h] at h67
      have htc : T_w''.count v₁'' = 1 := _d268 hTw_perm'' h63 (by simp)
      rcases hx12'' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
       simp only [_L2, _L64, List.count_nil, beq_self_eq_true, ↓reduceIte,
        beq_iff_eq, h5nd''.2.1.2.2, Ne.symm h5nd''.2.1.2.2, h5nd''.2.2.1.2, Ne.symm h5nd''.2.2.1.2,
        h5nd''.2.2.2.1, Ne.symm h5nd''.2.2.2.1, h5nd''.1.2.2.2, Ne.symm h5nd''.1.2.2.2] at htc h67 <;> omega
   have h18 : U₀.reverse.take 1 = [dM] := by
    have h24 : P₁.reverse.length = 8 := by rw [h42, _L5, _L71, h86]; simp
    have h1 : (T_w'' ++ [dM'', dup'', x₁'', x₂'']) ++ ([w₀_b] ++ [dup'', dM'', v₀'', v₁'', dup'']) =
     P₁.reverse ++ U₀.reverse := by
     simpa [_L0] using h38.symm
    have h2 := (_L83 h1 (by simp [h44, h24])).2
    have h3 := congrArg (List.take 1) h2; simpa [h34] using h3.symm
   obtain ⟨U₀_tl, h17⟩ : ∃ U₀_tl, U₀.reverse = dM :: U₀_tl := by
    cases h : U₀.reverse with
    | nil => simp [h] at h18
    | cons x xs =>
     simp [h] at h18
     exact ⟨xs, h18 ▸ rfl⟩
   have h4 : (U₀.filter (fun z => decide (z ≠ w₀))).reverse =
    dM :: (U₀_tl.filter (fun z => decide (z ≠ w₀))) := by
    rw [← List.filter_reverse, h17, _d271 h112]
   rw [h15] at h4
   have hdM_dup' : dM = dup' := (List.cons.inj h4).1.symm; rw [← h91] at hdM_dup'; simp only [_L16, _L3, _L14, or_false, not_or] at h5nd'; exact h5nd'.2.1.1 hdM_dup'.symm
theorem m7_lb {A : Finset ℕ} {s : List ℕ} (h : GoodA A s) (hc : A.card = 7) : 39 ≤ s.length := by
 by_contra! hlt
 have h33 : s.length ≤ 38 := by omega
 have h31 := _d235 hc h h33
 have hk1 : KComplete A 1 s :=
  _d4 (by omega) (by omega) (_d3.mp h.2)
 obtain ⟨U, rest_U, a, h25, _, hkU, haU⟩ :=
  _d205 hk1 (_d207 (by omega) (by omega))
 obtain ⟨haA, haU', h29, h12⟩ :=
  _d208 (h25 ▸ h.1) hkU haU
 have h11 : (A \ {a}).card = 6 := by rw [_d236 haA, hc]
 have h34 : GoodA (A \ {a}) (rest_U.filter (fun z => decide (z ≠ a))) := by
  have h1 : GoodA A (U ++ ([a] ++ rest_U)) := by rw [← _L0, ← h25]; exact h
  have hr := _d239 h1 haA haU'
  rwa [_L28, _d269] at hr
 have h8 : 28 ≤ (rest_U.filter (fun z => decide (z ≠ a))).length := m6_lb h34 h11
 have h9 : 3 ≤ rest_U.count a := by
  have h4 := h31 a haA; have h1 := congrArg (List.count a) h25
  simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
   _L9.mpr haU'] at h1
  omega
 have h21 := _d210 rest_U a
 have h23 : rest_U.filter (fun z => decide (z ∉ ({a} : Finset ℕ))) =
  rest_U.filter (fun z => decide (z ≠ a)) := by simp [_L17]
 rw [h23] at h21
 have h2 : s.length = U.length + 1 + rest_U.length := by
  have h1 := congrArg List.length h25; simp only [_L5, _L15] at h1; omega
 have h10 : s.length = 38 := by omega
 have h13 : U.length = 6 := by omega
 have h6 : (rest_U.filter (fun z => decide (z ≠ a))).length = 28 := by omega
 have h18 : U.toFinset = A \ {a} := by
  apply _L87
  · intro z hz
    exact _L1.mpr ⟨h.1 z (by rw [h25]; simp [_L24.mp hz]),
     fun h => haU' (by simp at h; exact h ▸ _L24.mp hz)⟩
  · exact _L36 (fun z hz => _L24.mpr
     (h29 z (_L1.mp hz).1 (fun h => (_L1.mp hz).2 (by simp [h]))))
 have h27 : U.Nodup := by
  have h1 : U.toFinset.card = U.length := by rw [h18, h11, h13]
  exact _L148.mp ((_L146 U).eq_of_length (by rw [← _L147]; exact h1))
 have h17 : ∀ z, z ∈ U ↔ z ∈ A \ {a} := fun z => by rw [← _L24, h18]
 obtain ⟨pre_W, W, c, h26, _, hkW, hcW⟩ :=
  _d206 hk1 (_d207 (by omega) (by omega))
 obtain ⟨hcA, hcW', h30, h14⟩ :=
  _d225 (h26 ▸ h.1) hkW hcW
 have h7 : (A \ {c}).card = 6 := by rw [_d236 hcA, hc]
 have h32 : GoodA (A \ {c}) (pre_W.filter (fun z => decide (z ≠ c))) := by
  have h1 : GoodA A ((pre_W ++ [c]) ++ W) := by rw [← h26]; exact h
  have hl := _d240 h1 hcA hcW'
  have hfl : (pre_W ++ [c]).filter (fun z => decide (z ≠ c)) =
   pre_W.filter (fun z => decide (z ≠ c)) := by
   rw [_L18, _d270, _L25]
  rwa [hfl] at hl
 have h5 : 28 ≤ (pre_W.filter (fun z => decide (z ≠ c))).length := m6_lb h32 h7
 have h16 : 3 ≤ pre_W.count c := by
  have h4 := h31 c hcA; have h1 := congrArg (List.count c) h26
  simp only [_L2, _L51, beq_self_eq_true, ↓reduceIte,
   _L9.mpr hcW'] at h1
  omega
 have h22 := _d210 pre_W c
 have h24 : pre_W.filter (fun z => decide (z ∉ ({c} : Finset ℕ))) =
  pre_W.filter (fun z => decide (z ≠ c)) := by simp [_L17]
 rw [h24] at h22
 have h3 : s.length = pre_W.length + 1 + W.length := by
  have h1 := congrArg List.length h26; simp only [_L5, _L15] at h1; omega
 have h15 : W.length = 6 := by omega
 have h0 : (pre_W.filter (fun z => decide (z ≠ c))).length = 28 := by omega
 have h20 : W.toFinset = A \ {c} := by
  apply _L87
  · intro z hz
    exact _L1.mpr ⟨h.1 z (by rw [h26]; simp [_L24.mp hz]),
     fun h => hcW' (by simp at h; exact h ▸ _L24.mp hz)⟩
  · exact _L36 (fun z hz => _L24.mpr
     (h30 z (_L1.mp hz).1 (fun h => (_L1.mp hz).2 (by simp [h]))))
 have h28 : W.Nodup := by
  have h1 : W.toFinset.card = W.length := by rw [h20, h7, h15]
  exact _L148.mp ((_L146 W).eq_of_length (by rw [← _L147]; exact h1))
 have h19 : ∀ z, z ∈ W ↔ z ∈ A \ {c} := fun z => by rw [← _L24, h20]
 by_cases hac : a = c
 · subst hac
   exact _d277 hc h h10 h31 h25 haA haU' h27 h17 h13 h6
    h26 hcW' h28 h19 h15
 · exact _d276 hc h h10 h31 h25 haA haU' h27 h17 h13 h6
    h26 hcA hcW' h28 h19 h15 h0 hac
end A351468Newey
theorem OMA.solution : type_of% @OMA.S_oeis_a351468.main := by
 refine ⟨fun n hn3 hn7 => ⟨A351468Newey.newey_upper n hn3, fun s hs => ?_⟩,
  A351468Rad.radomirovic_upper⟩
 have hga := A351468Proof.goodA_iff_good.mpr hs
 rcases (by omega : n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with rfl | rfl | rfl | rfl | rfl
 · exact A351468Newey.m3_lb hga (by decide)
 · exact A351468Newey.m4_lb hga (by decide)
 · exact A351468Newey.m5_lb hga (by decide)
 · exact A351468Newey.m6_lb hga (by decide)
 · exact A351468Newey.m7_lb hga (by decide)
