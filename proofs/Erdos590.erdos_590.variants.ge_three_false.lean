import FormalConjectures.ErdosProblems.«590»
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace E590
open Cardinal Ordinal
universe u

abbrev NT : ℕ → Type u
  | 0 => PUnit.{u + 1}
  | n + 1 => ULift.{u} ℕ ×ₗ NT n

instance instLO : ∀ n, LinearOrder (NT.{u} n)
  | 0 => inferInstanceAs (LinearOrder PUnit.{u + 1})
  | n + 1 => letI := instLO n; inferInstanceAs (LinearOrder (ULift.{u} ℕ ×ₗ NT.{u} n))

instance instWF : ∀ n, WellFoundedLT (NT.{u} n)
  | 0 => inferInstanceAs (WellFoundedLT PUnit.{u + 1})
  | n + 1 => letI := instWF n; inferInstanceAs (WellFoundedLT (ULift.{u} ℕ ×ₗ NT.{u} n))

private lemma ty_prod {α β : Type u} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β] :
    typeLT (α ×ₗ β) = (typeLT β) * (typeLT α) := by
  have e : ((· < ·) : (α ×ₗ β) → _ → Prop) ≃r Prod.Lex ((· < ·) : α → _ → Prop) ((· < ·) : β → _ → Prop) := ⟨ofLex, Iff.rfl⟩
  rw [e.ordinalType_congr, Ordinal.type_prod_lex]

private lemma ty_nat : typeLT (ULift.{u} ℕ) = (ω : Ordinal.{u}) := by
  change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : ℕ → ℕ → Prop)) = _; rw [Ordinal.type_ulift, Ordinal.type_nat_lt, Ordinal.lift_omega0]

private lemma ty_fin (m : ℕ) : typeLT (ULift.{u} (Fin m)) = (m : Ordinal.{u}) := by
  change Ordinal.type (ULift.down ⁻¹'o ((· < ·) : Fin m → Fin m → Prop)) = _; rw [Ordinal.type_ulift, Ordinal.type_fin, Ordinal.lift_natCast]

private lemma ty_NT : ∀ n, typeLT (NT.{u} n) = (ω : Ordinal.{u}) ^ n
  | 0 => by change typeLT PUnit.{u + 1} = 1; exact Ordinal.type_eq_one_of_unique _
  | n + 1 => by change typeLT (ULift.{u} ℕ ×ₗ NT.{u} n) = _; rw [ty_prod, ty_NT n, ty_nat, pow_succ]

private lemma ty_le {α β : Type u} [LinearOrder α] [WellFoundedLT α] [LinearOrder β] [WellFoundedLT β]
    (f : α → β) (hf : StrictMono f) : typeLT α ≤ typeLT β :=
  Ordinal.type_le_iff'.2 ⟨⟨⟨f, hf.injective⟩, hf.lt_iff_lt⟩⟩

private lemma lt_iff {k : ℕ} {x y : NT.{u} (k + 1)} :
    x < y ↔ (ofLex x).1.down < (ofLex y).1.down ∨ ((ofLex x).1.down = (ofLex y).1.down ∧ (ofLex x).2 < (ofLex y).2) := by
  change Prod.Lex (· < ·) (· < ·) (ofLex x) (ofLex y) ↔ _; rw [Prod.lex_def]
  exact ⟨fun | .inl h => .inl h | .inr ⟨e, h⟩ => .inr ⟨congrArg ULift.down e, h⟩,
         fun | .inl h => .inl h | .inr ⟨e, h⟩ => .inr ⟨ULift.ext _ _ e, h⟩⟩

private lemma fiber_large {k : ℕ} (A : Set (NT.{u} (k + 1))) (hA : (ω : Ordinal.{u}) ^ (k + 1) ≤ typeLT A) (M : ℕ) :
    ∃ a, M ≤ a ∧ (ω : Ordinal.{u}) ^ k ≤ typeLT ({u : NT.{u} k | toLex (ULift.up a, u) ∈ A} : Set _) := by
  by_contra h; push Not at h
  let Alo : Set (NT.{u} (k + 1)) := {x | x ∈ A ∧ (ofLex x).1.down < M}
  let Ahi : Set (NT.{u} (k + 1)) := {x | x ∈ A ∧ M ≤ (ofLex x).1.down}
  have hsp : typeLT A ≤ typeLT Alo + typeLT Ahi := by
    rw [← Ordinal.type_sum_lex]
    let f : A → Alo ⊕ Ahi := fun x => if h : (ofLex x.1).1.down < M then .inl ⟨x.1, x.2, h⟩ else .inr ⟨x.1, x.2, Nat.le_of_not_lt h⟩
    have hf : ∀ {x y : A}, x < y → Sum.Lex ((· < ·) : Alo → _ → Prop) ((· < ·) : Ahi → _ → Prop) (f x) (f y) := by
      intro x y hxy; dsimp only [f]; split_ifs with hx hy hy
      · exact .inl hxy
      · exact .sep _ _
      · rcases lt_iff.1 hxy with h1 | ⟨h1, _⟩ <;> omega
      · exact .inr hxy
    refine Ordinal.type_le_iff'.2 ⟨⟨⟨f, fun x y hxy => ?_⟩, fun {x y} => ⟨fun h' => ?_, hf⟩⟩⟩
    · dsimp only [f] at hxy; split_ifs at hxy <;> simp_all [Subtype.ext_iff]
    · rcases lt_trichotomy x y with h' | rfl | hgt
      · exact h'
      · exact (irrefl _ h').elim
      · exact (asymm h' (hf hgt)).elim
  have hlo : typeLT Alo ≤ (ω : Ordinal.{u}) ^ k * (M : Ordinal.{u}) := by
    rw [show (ω : Ordinal.{u}) ^ k * (M : Ordinal.{u}) = typeLT (ULift.{u} (Fin M) ×ₗ NT.{u} k) by rw [ty_prod, ty_NT, ty_fin]]
    refine ty_le (fun x => toLex (ULift.up ⟨(ofLex x.1).1.down, x.2.2⟩, (ofLex x.1).2)) fun x y hxy => ?_
    change Prod.Lex (· < ·) (· < ·) (ofLex _) (ofLex _); rw [Prod.lex_def]
    rcases lt_iff.1 hxy with h1 | ⟨h1, h2⟩
    · exact .inl h1
    · exact .inr ⟨ULift.ext _ _ (Fin.ext h1), h2⟩
  have hhi : typeLT Ahi ≤ (ω : Ordinal.{u}) ^ k := by
    cases k with
    | zero =>
      have : IsEmpty Ahi := ⟨fun x => by
        have hlt := h (ofLex x.1).1.down x.2.2; rw [pow_zero] at hlt
        exact Ordinal.type_ne_zero_iff_nonempty.2 ⟨⟨(ofLex x.1).2, x.2.1⟩⟩ (Order.lt_one_iff.1 hlt)⟩
      rw [Ordinal.type_eq_zero_of_empty]; exact zero_le
    | succ j =>
      have hex (a : ℕ) : ∃ c : ℕ, M ≤ a → Nonempty (((· < ·) : ({u : NT.{u} (j + 1) | toLex (ULift.up a, u) ∈ A} : Set _) → _ → Prop) ↪r
          ((· < ·) : (ULift.{u} (Fin c) ×ₗ NT.{u} j) → _ → Prop)) := by
        by_cases ha : M ≤ a
        · obtain ⟨c, hc⟩ := Ordinal.lt_omega0_opow_succ.1 (by simpa [← Ordinal.opow_natCast, Order.succ_eq_add_one] using h a ha)
          refine ⟨c, fun _ => Ordinal.type_le_iff'.1 ?_⟩
          rw [ty_prod, ty_NT, ty_fin]; rw [Ordinal.opow_natCast] at hc; exact hc.le
        · exact ⟨0, fun h' => (ha h').elim⟩
      classical
      let c a := (hex a).choose
      let emb a (ha : M ≤ a) := Classical.choice ((hex a).choose_spec ha)
      let S a := ∑ i ∈ Finset.Ico M a, c i
      rw [show (ω : Ordinal.{u}) ^ (j + 1) = typeLT (ULift.{u} ℕ ×ₗ NT.{u} j) by rw [ty_prod, ty_NT, ty_nat, pow_succ]]
      refine ty_le (fun x => let p := ofLex (emb _ x.2.2 ⟨(ofLex x.1).2, x.2.1⟩); toLex (ULift.up (S (ofLex x.1).1.down + p.1.down.val), p.2)) fun x y hxy => ?_
      apply lt_iff.2
      rcases lt_iff.1 hxy with h1 | ⟨h1, h2⟩
      · left; change S (ofLex x.1).1.down + _ < S (ofLex y.1).1.down + _
        have hp : (ofLex (emb _ x.2.2 ⟨(ofLex x.1).2, x.2.1⟩)).1.down.val < c (ofLex x.1).1.down :=
          (ofLex (emb _ x.2.2 ⟨(ofLex x.1).2, x.2.1⟩)).1.down.isLt
        have hs : S (ofLex x.1).1.down + c (ofLex x.1).1.down = S ((ofLex x.1).1.down + 1) := (Finset.sum_Ico_succ_top x.2.2 c).symm
        have hm : S ((ofLex x.1).1.down + 1) ≤ S (ofLex y.1).1.down := Finset.sum_le_sum_of_subset (Finset.Ico_subset_Ico_right (by omega))
        omega
      · rcases x with ⟨⟨⟨a⟩, u₁⟩, hx⟩; rcases y with ⟨⟨⟨b⟩, u₂⟩, hy⟩; dsimp only at h1 h2; subst h1
        have hemb : Prod.Lex (· < ·) (· < ·) (ofLex (emb a hx.2 ⟨u₁, hx.1⟩)) (ofLex (emb a hx.2 ⟨u₂, hy.1⟩)) := (emb a hx.2).map_rel_iff.2 h2
        rw [Prod.lex_def] at hemb
        rcases hemb with e1 | ⟨e1, e2⟩
        · exact .inl (Nat.add_lt_add_left e1 _)
        · exact .inr ⟨congrArg (fun z : ULift (Fin (c a)) => S a + z.down.val) e1, e2⟩
  have hlt : (ω : Ordinal.{u}) ^ k * (M : Ordinal.{u}) + (ω : Ordinal.{u}) ^ k < (ω : Ordinal.{u}) ^ (k + 1) := by
    rw [show (ω : Ordinal.{u}) ^ k * (M : Ordinal.{u}) + (ω : Ordinal.{u}) ^ k = (ω : Ordinal.{u}) ^ k * ((M + 1 : ℕ) : Ordinal.{u}) by simp [mul_add], pow_succ]
    exact mul_lt_mul_of_pos_left (Ordinal.natCast_lt_omega0 _) (pow_pos Ordinal.omega0_pos k)
  exact not_lt_of_ge hA (((hsp.trans (add_le_add hlo hhi)).trans_lt hlt))

private def p0 {m : ℕ} (x : NT.{u} (m + 3)) : ℕ := (ofLex x).1.down
private def p1 {m : ℕ} (x : NT.{u} (m + 3)) : ℕ := p0 x + 1 + (ofLex (ofLex x).2).1.down
private def p2 {m : ℕ} (x : NT.{u} (m + 3)) : ℕ := p1 x + 1 + (ofLex (ofLex (ofLex x).2).2).1.down
private def sRel {m : ℕ} (x y : NT.{u} (m + 3)) : Prop := p1 x < p0 y ∧ p0 y < p2 x ∧ p2 x < p1 y

private lemma sRel_lt {m : ℕ} {x y : NT.{u} (m + 3)} (h : sRel x y) : x < y :=
  lt_iff.2 (.inl (by have := h.1; dsimp [p0, p1] at this; omega))

private def blue (m : ℕ) : SimpleGraph (NT.{u} (m + 3)) where
  Adj x y := sRel x y ∨ sRel y x
  symm := ⟨fun _ _ => Or.symm⟩
  loopless := ⟨fun x h => by rcases h with h | h <;> exact lt_irrefl x (sRel_lt h)⟩

private lemma no_tri (m : ℕ) : ¬ ∃ s : Set (NT.{u} (m + 3)), (blue m).IsClique s ∧ #s = 3 := by
  rintro ⟨s, hcl, hc⟩
  obtain ⟨⟨u, hu⟩⟩ := Cardinal.mk_ne_zero_iff.1 (by rw [hc]; norm_num)
  obtain ⟨v, hv, hvu⟩ : (s \ {u}).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have := Cardinal.mk_le_mk_of_subset h; rw [hc, Cardinal.mk_singleton] at this; norm_num at this
  obtain ⟨w, hw, hwuv⟩ : (s \ {u, v}).Nonempty := by
    by_contra h; rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at h
    have := (Cardinal.mk_le_mk_of_subset h).trans Cardinal.mk_insert_le; rw [hc, Cardinal.mk_singleton] at this; norm_num at this
  have ht {x y z} (hx : x ∈ s) (hy : y ∈ s) (hz : z ∈ s) (hxy : x < y) (hyz : y < z) : False := by
    have get {a b} (ha : a ∈ s) (hb : b ∈ s) (hab : a < b) : sRel a b :=
      (hcl ha hb hab.ne).elim id fun h => (lt_asymm hab (sRel_lt h)).elim
    have := (get hx hy hxy).2.2; have := (get hy hz hyz).1; have := (get hx hz (hxy.trans hyz)).2.1; omega
  have hwu : w ≠ u := fun h => hwuv (.inl h)
  have hwv : w ≠ v := fun h => hwuv (.inr h)
  rcases lt_or_gt_of_ne hvu with h1 | h1
  · rcases lt_or_gt_of_ne hwv with h2 | h2
    · exact ht hw hv hu h2 h1
    · rcases lt_or_gt_of_ne hwu with h3 | h3
      · exact ht hv hw hu h2 h3
      · exact ht hv hu hw h1 h3
  · rcases lt_or_gt_of_ne hwu with h2 | h2
    · exact ht hw hu hv h2 h1
    · rcases lt_or_gt_of_ne hwv with h3 | h3
      · exact ht hu hw hv h2 h3
      · exact ht hu hv hw h1 h3

private lemma no_red (m : ℕ) : ¬ ∃ s : Set (NT.{u} (m + 3)), (blue m)ᶜ.IsClique s ∧ typeLT s = (ω : Ordinal.{u}) ^ (m + 3) := by
  rintro ⟨s, hcl, ht⟩
  have ne_of {k : ℕ} {T : Set (NT.{u} k)} (h : (ω : Ordinal.{u}) ^ k ≤ typeLT T) : T.Nonempty := by
    obtain ⟨⟨t, ht⟩⟩ := Ordinal.type_ne_zero_iff_nonempty.1 ((pow_pos Ordinal.omega0_pos k).trans_le h).ne'
    exact ⟨t, ht⟩
  obtain ⟨a0, _, ha0⟩ := fiber_large (k := m + 2) s ht.ge 0
  obtain ⟨a1, _, ha1⟩ := fiber_large (k := m + 1) _ ha0 0
  obtain ⟨b0, hb0, hb0'⟩ := fiber_large (k := m + 2) s ht.ge (a0 + 1 + a1 + 1)
  obtain ⟨a2, ha2, ha2'⟩ := fiber_large (k := m) _ ha1 (b0 + 1)
  obtain ⟨t1, ht1⟩ := ne_of ha2'
  let x : NT.{u} (m + 3) := toLex (ULift.up a0, toLex (ULift.up a1, toLex (ULift.up a2, t1)))
  obtain ⟨b1, hb1, hb1'⟩ := fiber_large (k := m + 1) _ hb0' (p2 x + 1)
  obtain ⟨t2, ht2⟩ := ne_of hb1'
  let y : NT.{u} (m + 3) := toLex (ULift.up b0, toLex (ULift.up b1, t2))
  have hr : sRel x y := ⟨by change a0 + 1 + a1 < b0; omega, by change b0 < a0 + 1 + a1 + 1 + a2; omega, by change p2 x < b0 + 1 + b1; omega⟩
  exact (hcl ht1 ht2 (sRel_lt hr).ne).2 (.inl hr)

end E590

open Cardinal Ordinal E590 in
theorem OMA.solution : type_of% @Erdos590.erdos_590.variants.ge_three_false := by
  intro n hn hram
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  obtain ⟨e⟩ := Ordinal.type_eq.1 (show typeLT (((ω : Ordinal.{_}) ^ (m + 3)).ToType) = typeLT (NT (m + 3)) by rw [Ordinal.type_toType, ty_NT])
  rcases hram ((blue m).comap e)ᶜ ((blue m).comap e) isCompl_compl.symm with ⟨s, hcl, hst⟩ | ⟨s, hcl, hsc⟩
  · refine no_red m ⟨e '' s, ?_, ?_⟩
    · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; exact ⟨hab, (hcl ha hb fun h => hab (congrArg e h)).2⟩
    · have es : ((· < ·) : s → _ → Prop) ≃r ((· < ·) : (e '' s : Set _) → _ → Prop) := ⟨Equiv.Set.image e s e.injective, e.map_rel_iff⟩
      rw [← es.ordinalType_congr, hst]
  · refine no_tri m ⟨e '' s, ?_, by rw [Cardinal.mk_image_eq e.injective, hsc]⟩
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ hab; exact hcl ha hb fun h => hab (congrArg e h)
