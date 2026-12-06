import OMAStatements.S_mo_488962

namespace OMA.X_mo_488962
open OMA.S_mo_488962
open Finset

section generic
variable {α : Type*} [Fintype α] [DecidableEq α]

lemma flip (R : (α → Bool) → Prop) [DecidablePred R] (x : α) (b : Bool)
    (hR : ∀ g c, R (Function.update g x c) ↔ R g) :
    (univ.filter R).card = 2 * (univ.filter fun g => R g ∧ g x = b).card := by
  have h1 := card_filter_add_card_filter_not (s := univ.filter R) (fun g => g x = b)
  rw [filter_filter, filter_filter] at h1
  have h2 : (univ.filter fun g => R g ∧ ¬ g x = b).card
      = (univ.filter fun g => R g ∧ g x = b).card := by
    apply card_nbij' (fun g => Function.update g x b) (fun g => Function.update g x (!b))
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      exact ⟨(hR g b).2 hg.1, by simp⟩
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg ⊢
      exact ⟨(hR g _).2 hg.1, by simp⟩
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
      funext y
      by_cases hy : y = x
      · subst hy
        simp only [Function.update_self]
        cases b <;> cases h : g y <;> simp_all
      · simp [Function.update_of_ne hy]
    · intro g hg
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hg
      funext y
      by_cases hy : y = x
      · subst hy; simp [hg.2]
      · simp [Function.update_of_ne hy]
  omega

lemma fixA {β : Type*} [DecidableEq β] (ι : β → α) (hι : Function.Injective ι) (h : β → Bool)
    (S : Finset β) : ∀ (R : (α → Bool) → Prop) [DecidablePred R],
    (∀ g c b, c ∈ S → (R (Function.update g (ι c) b) ↔ R g)) →
    (univ.filter R).card = 2 ^ S.card * (univ.filter fun g => R g ∧ ∀ c ∈ S, g (ι c) = h c).card := by
  induction S using Finset.induction_on with
  | empty => intro R _ _; simp
  | @insert a S ha ih =>
    intro R _ hR
    rw [ih R (fun g c b hc => hR g c b (mem_insert_of_mem hc))]
    rw [flip (fun g => R g ∧ ∀ c ∈ S, g (ι c) = h c) (ι a) (h a) ?_]
    · rw [card_insert_of_notMem ha, pow_succ, mul_assoc]
      congr 2
      congr 1
      apply filter_congr
      intro g _
      simp only [forall_mem_insert]
      tauto
    · intro g c
      rw [hR g a c (mem_insert_self _ _)]
      constructor <;> rintro ⟨h1, h2⟩ <;> refine ⟨h1, fun d hd => ?_⟩
      · have := h2 d hd
        have hne : ι d ≠ ι a := fun e => ha (hι e ▸ hd)
        rwa [Function.update_of_ne hne] at this
      · have hne : ι d ≠ ι a := fun e => ha (hι e ▸ hd)
        rw [Function.update_of_ne hne]
        exact h2 d hd

lemma blocks {β : Type*} [DecidableEq β] (E : β → Finset α) (G : Finset β) :
    ∀ (R : (α → Bool) → Prop) [DecidablePred R],
    (∀ c ∈ G, ∀ d ∈ G, c ≠ d → Disjoint (E c) (E d)) →
    (∀ g x b, (∃ c ∈ G, x ∈ E c) → (R (Function.update g x b) ↔ R g)) →
    (univ.filter fun g => R g ∧ ∀ c ∈ G, ∃ e ∈ E c, g e = false).card * ∏ c ∈ G, 2 ^ (E c).card
      = (univ.filter R).card * ∏ c ∈ G, (2 ^ (E c).card - 1) := by
  induction G using Finset.induction_on with
  | empty => intro R _ _ _; simp
  | @insert a G ha ih =>
    intro R _ hdisj hR
    rw [prod_insert ha, prod_insert ha]
    have ihG := ih R (fun c hc d hd hcd => hdisj c (mem_insert_of_mem hc) d (mem_insert_of_mem hd) hcd)
      (fun g x b ⟨c, hc, hx⟩ => hR g x b ⟨c, mem_insert_of_mem hc, hx⟩)
    have hQ : ∀ g (c : α) b, c ∈ E a →
        ((R (Function.update g c b) ∧ ∀ d ∈ G, ∃ e ∈ E d, Function.update g c b e = false) ↔
          (R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false)) := by
      intro g x b hx
      rw [hR g x b ⟨a, mem_insert_self _ _, hx⟩]
      apply and_congr_right
      intro _
      apply forall₂_congr
      intro d hd
      have hdis := hdisj a (mem_insert_self _ _) d (mem_insert_of_mem hd) (fun e => ha (e ▸ hd))
      apply exists_congr
      intro e
      apply and_congr_right
      intro he
      have hne : e ≠ x := fun h => Finset.disjoint_left.mp hdis (h ▸ hx) he
      rw [Function.update_of_ne hne]
    have hA := fixA id (fun _ _ h => h) (fun _ => true) (E a)
      (fun g => R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false) (fun g c b hc => hQ g c b hc)
    have hsplit := card_filter_add_card_filter_not
      (s := univ.filter fun g => R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false)
      (fun g => ∀ c ∈ E a, g (id c) = true)
    rw [filter_filter, filter_filter] at hsplit
    have hcong : (univ.filter fun g => R g ∧ ∀ c ∈ insert a G, ∃ e ∈ E c, g e = false)
        = univ.filter fun g => (R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false) ∧
            ¬ ∀ c ∈ E a, g (id c) = true := by
      apply filter_congr
      intro g _
      simp only [forall_mem_insert, id, not_forall, Bool.not_eq_true, exists_prop]
      tauto
    rw [hcong]
    set X := (univ.filter fun g => (R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false) ∧
            ¬ ∀ c ∈ E a, g (id c) = true).card
    set Y := (univ.filter fun g => (R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false) ∧
            ∀ c ∈ E a, g (id c) = true).card
    set Z := (univ.filter fun g => R g ∧ ∀ d ∈ G, ∃ e ∈ E d, g e = false).card
    set P := ∏ x ∈ G, 2 ^ (E x).card
    set P' := ∏ x ∈ G, (2 ^ (E x).card - 1)
    set k := 2 ^ (E a).card
    have hk : 1 ≤ k := Nat.one_le_two_pow
    -- Z = k * Y, Y + X = Z, Z * P = card R * P'
    have hA' : Z = k * Y := by
      convert hA using 3
      ext g; simp
    have e1 : X * k = Z * (k - 1) := by
      have h3 : X = (k - 1) * Y := by
        rw [Nat.sub_one_mul]; omega
      rw [h3, hA']; ring
    calc X * (k * P) = (X * k) * P := by ring
      _ = Z * (k - 1) * P := by rw [e1]
      _ = (Z * P) * (k - 1) := by ring
      _ = _ := by rw [ihG]; ring

end generic

def ι (c : Fin 3 → Fin 2) : Voxel := fun i => ⟨(c i).val + 1, by omega⟩

def face (c : Fin 3 → Fin 2) (i : Fin 3) (b : Bool) : Voxel :=
  Function.update (ι c) i (if b then 3 else 0)

lemma ι_inj : Function.Injective ι := by
  intro c d h
  funext i
  have := congrFun h i
  simp only [ι, Fin.mk.injEq] at this
  exact Fin.ext (by omega)

lemma ι_update (c : Fin 3 → Fin 2) (i : Fin 3) (k : Fin 2) :
    ι (Function.update c i k) = Function.update (ι c) i ⟨k.val + 1, by omega⟩ := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [ι]
  · simp [ι, Function.update_of_ne hj]

lemma face_ne_ι (c d : Fin 3 → Fin 2) (i : Fin 3) (b : Bool) : face c i b ≠ ι d := by
  intro h
  have := congrFun h i
  simp only [face, Function.update_self, ι] at this
  have hv := congrArg Fin.val this
  have := (d i).isLt
  revert hv; cases b <;> simp <;> omega

lemma face_inj (c : Fin 3 → Fin 2) (i i' : Fin 3) (b b' : Bool)
    (h : face c i b = face c i' b') : i = i' ∧ b = b' := by
  by_cases hi : i = i'
  · subst hi
    refine ⟨rfl, ?_⟩
    have := congrFun h i
    simp only [face, Function.update_self] at this
    cases b <;> cases b' <;> simp_all
  · exfalso
    have := congrFun h i
    simp only [face, Function.update_self, Function.update_of_ne hi, ι] at this
    have hv := congrArg Fin.val this
    have := (c i).isLt
    revert hv; cases b <;> simp <;> omega

lemma face_eq (c d : Fin 3 → Fin 2) (i i' : Fin 3) (b b' : Bool)
    (h : face c i b = face d i' b') : i = i' ∧ b = b' ∧ ∀ j, j ≠ i → c j = d j := by
  have hi : i = i' := by
    by_contra hi
    have := congrFun h i
    simp only [face, Function.update_self, Function.update_of_ne hi, ι] at this
    have hv := congrArg Fin.val this
    have := (d i).isLt
    revert hv; cases b <;> simp <;> omega
  subst hi
  refine ⟨rfl, ?_, ?_⟩
  · have := congrFun h i
    simp only [face, Function.update_self] at this
    cases b <;> cases b' <;> simp_all
  · intro j hj
    have := congrFun h j
    simp only [face, Function.update_of_ne hj, ι, Fin.mk.injEq] at this
    exact Fin.ext (by omega)

lemma not_range (x : Voxel) (hx : ∀ c, x ≠ ι c) : ∃ i, x i = 0 ∨ x i = 3 := by
  by_contra hne
  push_neg at hne
  apply hx (fun i => ⟨(x i).val - 1, by have := (x i).isLt; have := hne i; omega⟩)
  funext i
  have h1 := hne i
  simp only [ι]
  apply Fin.ext
  simp only
  have : (x i).val ≠ 0 := fun h => h1.1 (Fin.ext h)
  have : (x i).val ≠ 3 := fun h => h1.2 (Fin.ext h)
  have := (x i).isLt
  omega

lemma clear_lo (g : Filling) (x : Voxel) (i : Fin 3) (h : x i = 0) : Clear g x i false := by
  intro a ha
  simp only [Bool.false_eq_true, if_false, h] at ha
  exact absurd ha (Fin.not_lt_zero a)

lemma clear_hi (g : Filling) (x : Voxel) (i : Fin 3) (h : x i = 3) : Clear g x i true := by
  intro a ha
  simp only [if_true, h] at ha
  exact absurd ha (by have := a.isLt; simp [Fin.lt_def]; omega)

def opn (s : Finset (Fin 3 → Fin 2)) (c : Fin 3 → Fin 2) (i : Fin 3) (b : Bool) : Bool :=
  if b then (decide (c i = 1) || decide (Function.update c i 1 ∉ s))
  else (decide (c i = 0) || decide (Function.update c i 0 ∉ s))

lemma fin4_cases (a : Fin 4) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 := by
  fin_cases a <;> simp

lemma clear_iff (s : Finset (Fin 3 → Fin 2)) (g : Filling) (hg : ∀ d, g (ι d) = decide (d ∈ s))
    (c : Fin 3 → Fin 2) (i : Fin 3) (b : Bool) :
    Clear g (ι c) i b ↔ opn s c i b = true ∧ g (face c i b) = false := by
  have hc : c i = 0 ∨ c i = 1 := by
    rcases Fin.exists_fin_two.mp ⟨c i, rfl⟩ with h | h <;> simp [h]
  have hu0 : g (Function.update (ι c) i 1) = decide (Function.update c i 0 ∈ s) := by
    rw [← hg, ι_update]; rfl
  have hu1 : g (Function.update (ι c) i 2) = decide (Function.update c i 1 ∈ s) := by
    rw [← hg, ι_update]; rfl
  unfold Clear
  cases b
  · simp only [opn, face, Bool.false_eq_true, if_false]
    rcases hc with h | h
    · have hv : ι c i = 1 := by simp [ι, h]
      rw [hv]
      simp only [h, decide_true, Bool.true_or, true_and]
      constructor
      · intro H; exact H 0 (by decide)
      · intro H a ha
        rcases fin4_cases a with rfl | rfl | rfl | rfl
        · exact H
        all_goals exact absurd ha (by decide)
    · have hv : ι c i = 2 := by simp [ι, h]
      rw [hv]
      simp only [h, Fin.one_eq_zero_iff, decide_false, Bool.false_or, decide_not,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro H
        refine ⟨?_, H 0 (by decide)⟩
        have := H 1 (by decide)
        rw [hu0] at this
        simpa using this
      · rintro ⟨H1, H0⟩ a ha
        rcases fin4_cases a with rfl | rfl | rfl | rfl
        · exact H0
        · rw [hu0]; simpa using H1
        · exact absurd ha (by decide)
        · exact absurd ha (by decide)
  · simp only [opn, face, if_true]
    rcases hc with h | h
    · have hv : ι c i = 1 := by simp [ι, h]
      rw [hv]
      simp only [h, Fin.zero_eq_one_iff, decide_false, Bool.false_or, decide_not,
        Bool.not_eq_true', decide_eq_false_iff_not]
      constructor
      · intro H
        refine ⟨?_, H 3 (by decide)⟩
        have := H 2 (by decide)
        rw [hu1] at this
        simpa using this
      · rintro ⟨H1, H3⟩ a ha
        rcases fin4_cases a with rfl | rfl | rfl | rfl
        · exact absurd ha (by decide)
        · exact absurd ha (by decide)
        · rw [hu1]; simpa using H1
        · exact H3
    · have hv : ι c i = 2 := by simp [ι, h]
      rw [hv]
      simp only [h, decide_true, Bool.true_or, true_and]
      constructor
      · intro H; exact H 3 (by decide)
      · intro H a ha
        rcases fin4_cases a with rfl | rfl | rfl | rfl
        · exact absurd ha (by decide)
        · exact absurd ha (by decide)
        · exact absurd ha (by decide)
        · exact H

def E (s : Finset (Fin 3 → Fin 2)) (c : Fin 3 → Fin 2) : Finset Voxel :=
  (univ.filter fun p : Fin 3 × Bool => opn s c p.1 p.2 = true).image (fun p => face c p.1 p.2)

def nn (s : Finset (Fin 3 → Fin 2)) (c : Fin 3 → Fin 2) : ℕ :=
  (univ.filter fun p : Fin 3 × Bool => opn s c p.1 p.2 = true).card

def vsum (s : Finset (Fin 3 → Fin 2)) : ℕ :=
  2 ^ 56 * (∏ c ∈ s, (2 ^ nn s c - 1)) / ∏ c ∈ s, 2 ^ nn s c

lemma vsum_eq (s : Finset (Fin 3 → Fin 2)) :
    vsum s = 2 ^ 56 * (∏ c ∈ s, (2 ^ nn s c - 1)) / ∏ c ∈ s, 2 ^ nn s c := rfl

theorem sum_val : ∑ s : Finset (Fin 3 → Fin 2), vsum s = 15023027536701423616 := by
  decide +kernel

lemma card_E (s : Finset (Fin 3 → Fin 2)) (c : Fin 3 → Fin 2) : (E s c).card = nn s c := by
  unfold E nn
  apply card_image_of_injective
  intro p q h
  have := face_inj c p.1 q.1 p.2 q.2 h
  exact Prod.ext this.1 this.2

lemma E_disj (s : Finset (Fin 3 → Fin 2)) (c d : Fin 3 → Fin 2) (hc : c ∈ s) (hd : d ∈ s)
    (hcd : c ≠ d) : Disjoint (E s c) (E s d) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨⟨i, b⟩, hp, rfl⟩ := mem_image.1 hx
  obtain ⟨⟨i', b'⟩, hp', he⟩ := mem_image.1 hx'
  simp only [mem_filter, mem_univ, true_and] at hp hp'
  obtain ⟨rfl, rfl, hj⟩ := face_eq c d i i' b b' he.symm
  have hne : c i ≠ d i := by
    intro h
    apply hcd
    funext j
    by_cases hj' : j = i
    · subst hj'; exact h
    · exact hj j hj'
  have hcd' : Function.update c i (d i) = d := by
    funext j
    by_cases hj' : j = i
    · subst hj'; simp
    · simp [Function.update_of_ne hj', hj j hj']
  have hdc' : Function.update d i (c i) = c := by
    funext j
    by_cases hj' : j = i
    · subst hj'; simp
    · simp [Function.update_of_ne hj', hj j hj']
  rcases Fin.exists_fin_two.mp ⟨c i, rfl⟩ with h1 | h1 <;>
    rcases Fin.exists_fin_two.mp ⟨d i, rfl⟩ with h2 | h2
  · exact hne (h1.trans h2.symm)
  · rw [h2] at hcd'; rw [h1] at hdc'
    cases b <;> simp [opn, h1, h2, hcd', hdc', hc, hd] at hp hp'
  · rw [h2] at hcd'; rw [h1] at hdc'
    cases b <;> simp [opn, h1, h2, hcd', hdc', hc, hd] at hp hp'
  · exact hne (h1.trans h2.symm)

def C (g : Filling) : Prop := ∀ x, g x = true → ∃ i b, Clear g x i b

lemma range_eq : Set.range surface = {g | C g} := by
  ext g
  constructor
  · rintro ⟨f, rfl⟩ x hx
    simp only [surface, decide_eq_true_eq] at hx
    obtain ⟨_, i, b, hcl⟩ := hx
    refine ⟨i, b, fun a ha => ?_⟩
    have := hcl a ha
    simp [surface, this]
  · intro hg
    refine ⟨g, funext fun x => ?_⟩
    simp only [surface]
    cases hx : g x
    · simp
    · simpa using hg x hx

lemma C_iff (s : Finset (Fin 3 → Fin 2)) (g : Filling) (hg : ∀ d, g (ι d) = decide (d ∈ s)) :
    C g ↔ ∀ c ∈ s, ∃ e ∈ E s c, g e = false := by
  constructor
  · intro H c hc
    obtain ⟨i, b, hcl⟩ := H (ι c) (by simp [hg, hc])
    rw [clear_iff s g hg] at hcl
    exact ⟨face c i b, mem_image.2 ⟨(i, b), by simp [hcl.1], rfl⟩, hcl.2⟩
  · intro H x hx
    by_cases hr : ∃ c, x = ι c
    · obtain ⟨c, rfl⟩ := hr
      have hc : c ∈ s := by simpa [hg] using hx
      obtain ⟨e, he, hge⟩ := H c hc
      obtain ⟨⟨i, b⟩, hp, rfl⟩ := mem_image.1 he
      simp only [mem_filter, mem_univ, true_and] at hp
      exact ⟨i, b, (clear_iff s g hg c i b).2 ⟨hp, hge⟩⟩
    · push_neg at hr
      obtain ⟨i, h0 | h3⟩ := not_range x hr
      · exact ⟨i, false, clear_lo g x i h0⟩
      · exact ⟨i, true, clear_hi g x i h3⟩

lemma fiber (s : Finset (Fin 3 → Fin 2)) :
    (univ.filter fun g : Filling => (∀ c ∈ (univ : Finset (Fin 3 → Fin 2)), g (ι c) = decide (c ∈ s)) ∧
      ∀ c ∈ s, ∃ e ∈ E s c, g e = false).card = vsum s := by
  have hb := blocks (E s) s (fun g : Filling => ∀ c ∈ (univ : Finset (Fin 3 → Fin 2)),
      g (ι c) = decide (c ∈ s))
    (fun c hc d hd hcd => E_disj s c d hc hd hcd) (by
      intro g x b ⟨c, _, hx⟩
      obtain ⟨p, _, rfl⟩ := mem_image.1 hx
      apply forall₂_congr
      intro d _
      rw [Function.update_of_ne (face_ne_ι c d p.1 p.2).symm])
  have hA := fixA ι ι_inj (fun c => decide (c ∈ s)) univ (fun _ : Filling => True)
    (fun _ _ _ _ => Iff.rfl)
  simp only [card_univ, Fintype.card_fun, Fintype.card_fin,
    true_and] at hA
  norm_num at hA
  have hR : (univ.filter fun g : Filling => ∀ c ∈ (univ : Finset (Fin 3 → Fin 2)),
      g (ι c) = decide (c ∈ s)).card = 2 ^ 56 := by
    have e : (univ.filter fun g : Filling => ∀ c ∈ (univ : Finset (Fin 3 → Fin 2)),
        g (ι c) = decide (c ∈ s)) = univ.filter fun g : Filling => ∀ c, g (ι c) = decide (c ∈ s) := by
      ext g; simp
    rw [e]
    have key : (18446744073709551616 : ℕ) =
        256 * (univ.filter fun g : Filling => ∀ c, g (ι c) = decide (c ∈ s)).card := by
      convert hA using 3
    omega
  rw [hR] at hb
  simp only [card_E] at hb
  rw [vsum_eq]
  have hfin := (Nat.div_eq_of_eq_mul_left (by positivity) hb.symm).symm
  convert hfin using 3

end OMA.X_mo_488962

theorem OMA.solution : type_of% @OMA.S_mo_488962.main := by
  classical
  rw [OMA.X_mo_488962.range_eq]
  rw [show {g | OMA.X_mo_488962.C g} =
      ((Finset.univ.filter OMA.X_mo_488962.C : Finset OMA.S_mo_488962.Filling) : Set _) by
    ext; simp, Nat.card_coe_set_eq, Set.ncard_coe_finset]
  rw [Finset.card_eq_sum_card_fiberwise (f := fun g : OMA.S_mo_488962.Filling =>
      Finset.univ.filter fun c => g (OMA.X_mo_488962.ι c) = true) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)]
  rw [← OMA.X_mo_488962.sum_val]
  apply Finset.sum_congr rfl
  intro s _
  rw [← OMA.X_mo_488962.fiber s]
  apply congrArg Finset.card
  ext g
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have key : (Finset.univ.filter fun c => g (OMA.X_mo_488962.ι c) = true) = s ↔
      ∀ c, g (OMA.X_mo_488962.ι c) = decide (c ∈ s) := by
    rw [Finset.ext_iff]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    apply forall_congr'
    intro c
    cases g (OMA.X_mo_488962.ι c) <;> simp
  rw [key]
  constructor
  · rintro ⟨hC, hg⟩
    exact ⟨fun c _ => hg c, (OMA.X_mo_488962.C_iff s g hg).1 hC⟩
  · rintro ⟨hg, hE⟩
    exact ⟨(OMA.X_mo_488962.C_iff s g (fun c => hg c trivial)).2 hE, fun c => hg c trivial⟩
