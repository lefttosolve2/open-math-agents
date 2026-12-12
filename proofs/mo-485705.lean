import OMAStatements.S_mo_485705

/-!
First construct the least nucleus sending the filter to the top.
Relative double negation gives a bound at each candidate fixed point.
The compact example has a convergent sequence and two extra points
below it in the specialization order.
-/

noncomputable section

open OMA.S_mo_485705

namespace OMA.Fitted

universe u
variable {L : Type u} [Order.Frame L]

theorem traceFilter (j : Nucleus L) : IsFilter (Trace j) := by
  refine ⟨top_unique j.le_apply, ?_, ?_⟩
  · intro x y hx h
    exact top_unique ((show ⊤ ≤ j x from (show j x = ⊤ from hx).ge).trans (j.monotone h))
  · intro x y hx hy
    change j (x ⊓ y) = ⊤
    rw [j.map_inf, show j x = ⊤ from hx, show j y = ⊤ from hy, inf_idem]

theorem push (j : Nucleus L) {c x a : L} (hc : j c = ⊤) (h : x ⊓ c ≤ a) : j x ≤ j a := by
  simpa only [j.map_inf, hc, inf_top_eq] using j.monotone h

theorem fixed (j : Nucleus L) {a : L} (h : j a = a) (c : L) (hc : c ∈ Trace j) :
    c ⇨ a = a :=
  le_antisymm (j.le_apply.trans ((push j hc himp_inf_le).trans h.le)) le_himp

theorem raw {F : Set L} (h : IsFilter F) (a : L) :
    sSup {b : L | ∃ c ∈ F, b ⊓ c ≤ a} = a ↔ ∀ c ∈ F, c ⇨ a = a := by
  constructor
  · intro he c hc
    exact le_antisymm ((le_sSup (s := {b : L | ∃ c ∈ F, b ⊓ c ≤ a})
      ⟨c, hc, himp_inf_le⟩).trans he.le) le_himp
  · intro he
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨⊤, h.1, inf_le_left⟩)
    rintro b ⟨c, hc, hbc⟩
    exact (le_himp_iff.mpr hbc).trans (he c hc).le

theorem trace_le {F : Set L} (h : IsFilter F) {j : Nucleus L} (hj : Generates F j) :
    F ⊆ Trace j := by
  intro c hc
  have he := (raw h (j c)).mp ((hj _).mp (j.idempotent c)) c hc
  exact he.symm.trans (himp_eq_top_iff.mpr j.le_apply)

theorem inhabited_fixed {F : Set L} (h : IsFilter F) (j : Nucleus L) :
    Generates F j ↔ ∀ a, j a = a ↔ ∀ c ∈ F, c ⇨ a = a :=
  forall_congr' fun a => iff_congr Iff.rfl (raw h a)

def relative (a : L) : Nucleus L where
  toFun x := (x ⇨ a) ⇨ a
  le_apply' _ := le_himp_himp
  idempotent' _ := himp_le_himp_right le_himp_himp
  map_inf' x y := by
    refine le_antisymm (le_inf (himp_le_himp_right (himp_le_himp_right inf_le_left))
      (himp_le_himp_right (himp_le_himp_right inf_le_right))) ?_
    rw [le_himp_iff, inf_assoc]
    refine (inf_le_inf_left _ ?_).trans himp_inf_le
    apply le_himp_iff.mpr
    rw [inf_assoc, ← himp_himp, himp_inf_self]
    exact (inf_le_inf_left _ inf_le_left).trans himp_inf_le

def gen (F : Set L) : Nucleus L := sInf {j : Nucleus L | F ⊆ Trace j}

theorem gen_trace (F : Set L) : F ⊆ Trace (gen F) := by
  intro c hc
  change gen F c = ⊤
  rw [gen, Nucleus.sInf_apply]
  exact top_unique (le_iInf₂ fun j hj => (show j c = ⊤ from hj hc).ge)

theorem gener {F : Set L} (h : IsFilter F) : Generates F (gen F) := by
  apply (inhabited_fixed h _).mpr
  intro a
  refine ⟨fun ha c hc => fixed _ ha c (gen_trace F hc), ?_⟩
  intro he
  have hle : gen F ≤ relative a := by
    refine sInf_le ?_
    intro c hc
    change (c ⇨ a) ⇨ a = ⊤
    rw [he c hc, himp_self]
  exact le_antisymm ((hle a).trans (by change ((a ⇨ a) ⇨ a) ≤ a; simp))
    (gen F).le_apply

theorem uniq_gen {F : Set L} (h : IsFilter F) : ∃! j : Nucleus L, Generates F j := by
  refine ⟨gen F, gener h, ?_⟩
  intro j hj
  apply Nucleus.ext
  intro a
  have hm : j (gen F a) = gen F a :=
    (hj _).mpr ((gener h _).mp ((gen F).idempotent _))
  have hn : gen F (j a) = j a :=
    (gener h _).mpr ((hj _).mp (j.idempotent _))
  exact le_antisymm ((j.monotone (gen F).le_apply).trans hm.le)
    (((gen F).monotone j.le_apply).trans hn.le)

theorem is_fitted {F : Set L} (h : IsFilter F) (j : Nucleus L) (hj : Generates F j) :
    Fitted j := by
  intro a
  exact ⟨fixed j, fun k => ((inhabited_fixed h j).mp hj a).mpr
    (fun c hc => k c (trace_le h hj hc))⟩

theorem witness_iff (j : Nucleus L) :
    Witness j ↔ ∀ x y, j (x ⇨ y) = j x ⇨ j y := by
  constructor
  · intro h x y
    apply le_antisymm
    · rw [le_himp_iff, ← j.map_inf]
      exact j.monotone himp_inf_le
    · obtain ⟨c, hc, he⟩ := h y
      refine j.le_apply.trans (push j hc ?_)
      rw [le_himp_iff, inf_right_comm]
      exact (inf_le_inf_right _ ((inf_le_inf_left _ j.le_apply).trans
        (show (j x ⇨ j y) ⊓ j x ≤ j y from himp_inf_le))).trans he
  · intro h a
    refine ⟨j a ⇨ a, ?_, inf_himp_le⟩
    change j (j a ⇨ a) = ⊤
    rw [h, j.idempotent, himp_self]

theorem witness_fit (j : Nucleus L) (h : Witness j) : Fitted j := by
  intro a
  refine ⟨fixed j, ?_⟩
  intro k
  obtain ⟨c, hc, he⟩ := h a
  exact le_antisymm ((le_himp_iff.mpr he).trans (k c hc).le) j.le_apply

inductive Pt
  | g
  | p
  | n (i : ℕ)
  | lim

open Pt TopologicalSpace

/-- Opens on the convergent sequence, with two extra points below it. -/
def Good (s : Set Pt) : Prop :=
  (∀ x ∈ s, g ∈ s) ∧ (∀ i, n i ∈ s → p ∈ s) ∧
  (lim ∈ s → ∃ k, ∀ i ≥ k, n i ∈ s)

instance : TopologicalSpace Pt where
  IsOpen := Good
  isOpen_univ := ⟨fun _ _ => trivial, fun _ _ => trivial,
    fun _ => ⟨0, fun _ _ => trivial⟩⟩
  isOpen_inter s t h k := by
    refine ⟨fun x hx => ⟨h.1 x hx.1, k.1 x hx.2⟩,
      fun i hi => ⟨h.2.1 i hi.1, k.2.1 i hi.2⟩, ?_⟩
    intro hl
    obtain ⟨i, hi⟩ := h.2.2 hl.1
    obtain ⟨j, hj⟩ := k.2.2 hl.2
    exact ⟨max i j, fun t ht =>
      ⟨hi t ((le_max_left _ _).trans ht), hj t ((le_max_right _ _).trans ht)⟩⟩
  isOpen_sUnion S h := by
    refine ⟨?_, ?_, ?_⟩
    · rintro x ⟨s, hs, hx⟩
      exact ⟨s, hs, (h s hs).1 x hx⟩
    · rintro i ⟨s, hs, hi⟩
      exact ⟨s, hs, (h s hs).2.1 i hi⟩
    · rintro ⟨s, hs, hl⟩
      obtain ⟨k, hk⟩ := (h s hs).2.2 hl
      exact ⟨k, fun i hi => ⟨s, hs, hk i hi⟩⟩

abbrev O := Opens Pt
theorem good (a : O) : Good a := a.2

theorem contains_p {a : O} (h : lim ∈ a) : p ∈ a := by
  obtain ⟨k, hk⟩ := (good a).2.2 h
  exact (good a).2.1 k (hk k le_rfl)

theorem compact : IsCompactElement (⊤ : O) := by
  classical
  rw [Opens.isCompactElement_iff, isCompact_iff_finite_subcover]
  intro ι U ho hc
  obtain ⟨z, hz⟩ := Set.mem_iUnion.mp (hc (show lim ∈ (⊤ : O) from trivial))
  have hs : Good (U z) := ho z
  obtain ⟨k, hk⟩ := hs.2.2 hz
  choose f hf using fun i => Set.mem_iUnion.mp (hc (show n i ∈ (⊤ : O) from trivial))
  refine ⟨insert z ((Finset.range k).image f), ?_⟩
  intro x _
  by_cases h : x ∈ U z
  · exact Set.mem_iUnion₂.mpr ⟨z, Finset.mem_insert_self _ _, h⟩
  cases x with
  | g => exact (h (hs.1 lim hz)).elim
  | p => exact (h (hs.2.1 k (hk k le_rfl))).elim
  | lim => exact (h hz).elim
  | n i =>
    have hi : i < k := lt_of_not_ge (fun hi => h (hk i hi))
    exact Set.mem_iUnion₂.mpr ⟨f i, Finset.mem_insert_of_mem
      (Finset.mem_image_of_mem f (Finset.mem_range.mpr hi)), hf i⟩

def neigh : Set O := {a | lim ∈ a}
def tails : Set O := {a | ∃ k, ∀ i ≥ k, n i ∈ a}

theorem neigh_filter : IsFilter neigh :=
  ⟨trivial, fun _ _ h k => k h, fun _ _ h k => ⟨h, k⟩⟩

theorem tails_filter : IsFilter tails := by
  refine ⟨⟨0, fun _ _ => trivial⟩, ?_, ?_⟩
  · rintro x y ⟨k, hk⟩ h
    exact ⟨k, fun i hi => h (hk i hi)⟩
  · rintro x y ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨max a b, fun i hi =>
      ⟨ha i ((le_max_left _ _).trans hi), hb i ((le_max_right _ _).trans hi)⟩⟩

theorem neigh_sub : neigh ⊆ tails := fun a h => (good a).2.2 h

theorem dense_gen {F : Set O} (hf : IsFilter F) (h : F ⊆ tails) : gen F ⊥ = ⊥ := by
  apply ((inhabited_fixed hf _).mp (gener hf) ⊥).mpr
  intro c hc
  obtain ⟨k, hk⟩ := h hc
  apply le_antisymm _ le_himp
  intro x hx
  have h1 : g ∈ (c ⇨ (⊥ : O)) := (good _).1 x hx
  have h2 := (good c).1 (n k) (hk k le_rfl)
  exact (show g ∈ (⊥ : O) from (show (c ⇨ (⊥ : O)) ⊓ c ≤ ⊥ from himp_inf_le)
    (show g ∈ (c ⇨ (⊥ : O)) ⊓ c from ⟨h1, h2⟩)).elim

def rest : O :=
  ⟨{x | x ≠ lim}, fun _ _ => by simp, fun _ _ => by simp,
    fun h => (h rfl).elim⟩

def small : O :=
  ⟨{x | x = g ∨ x = p}, fun _ _ => Or.inl rfl, fun _ _ => Or.inr rfl,
    fun h => by cases h <;> contradiction⟩

def dropOne (k : ℕ) : O :=
  ⟨{x | x ≠ n k}, fun _ _ => by simp, fun _ _ => by simp, fun _ =>
    ⟨k+1, fun i hi => by simp [show i ≠ k by omega]⟩⟩

def cell (k : ℕ) : O :=
  ⟨{x | x ∈ small ∨ x = n k}, fun _ _ => Or.inl (Or.inl rfl),
    fun _ _ => Or.inl (Or.inr rfl), fun h => by
      change (lim = g ∨ lim = p) ∨ lim = n k at h
      simp at h⟩

theorem contains_n {F : Set O} (hf : neigh ⊆ F) (k : ℕ) :
    n k ∈ gen F small := by
  have hc : dropOne k ∈ F := hf (show dropOne k ∈ neigh from by
    change lim ≠ n k
    simp)
  have hb : cell k ⊓ dropOne k ≤ small := by
    intro x hx
    change (x ∈ small ∨ x = n k) ∧ x ≠ n k at hx
    exact hx.1.resolve_right hx.2
  have hl : cell k ≤ gen F small := (gen F).le_apply.trans
    (push _ (gen_trace F hc) hb)
  exact hl (show n k ∈ cell k from Or.inr rfl)

theorem trace_neigh : Trace (gen neigh) ⊆ neigh := by
  have hr : gen neigh rest = rest := by
    apply (gener neigh_filter _).mpr
    refine le_antisymm (sSup_le ?_) (le_sSup ⟨⊤, neigh_filter.1, inf_le_left⟩)
    rintro b ⟨c, hc, he⟩ x hx h
    change x = lim at h
    subst x
    exact he (show lim ∈ b ⊓ c from ⟨hx, hc⟩) rfl
  intro a ha
  by_contra hn
  have sub : a ≤ rest := fun x hx h => hn (show lim ∈ a from
    (show x = lim from h) ▸ hx)
  have ht := (gen neigh).monotone sub
  rw [hr, show gen neigh a = ⊤ from ha] at ht
  exact ht (show lim ∈ (⊤ : O) from trivial) rfl

theorem no_witness : ¬ Witness (gen neigh) := by
  intro h
  obtain ⟨c, hc, hl⟩ := h small
  obtain ⟨k, hk⟩ := neigh_sub (trace_neigh hc)
  have hb : n k ∈ small := hl (show n k ∈ gen neigh small ⊓ c from
    ⟨contains_n (Set.Subset.refl _) _, hk k le_rfl⟩)
  change n k = g ∨ n k = p at hb
  simp at hb

theorem not_recovered : tails ⊂ Trace (gen tails) := by
  refine ⟨gen_trace _, ?_⟩
  intro h
  have hh : gen tails small ∈ tails := ⟨0, fun k _ => contains_n neigh_sub k⟩
  have ht : small ∈ Trace (gen tails) := by
    have he : gen tails (gen tails small) = ⊤ := gen_trace tails hh
    rwa [(gen tails).idempotent] at he
  obtain ⟨k, hk⟩ := h ht
  have hb : n k ∈ small := hk k le_rfl
  change n k = g ∨ n k = p at hb
  simp at hb

def pointOpen : O :=
  ⟨{g}, fun _ _ => rfl, fun _ h => by simp at h, fun h => by simp at h⟩

def adjoin (v : L) : Nucleus L where
  toFun x := v ⊔ x
  le_apply' _ := le_sup_right
  idempotent' _ := by simp
  map_inf' _ _ := sup_inf_left _ _ _

def openAt (v : L) : Nucleus L where
  toFun x := v ⇨ x
  le_apply' _ := le_himp
  idempotent' _ := himp_idem.le
  map_inf' := himp_inf_distrib v

def exotic : Nucleus O := adjoin small ⊓ openAt pointOpen

theorem dense_exotic : exotic ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  have hz : (pointOpen ⇨ (⊥ : O)) ≤ ⊥ := by
    intro x hx
    have hg := (good (pointOpen ⇨ (⊥ : O))).1 x hx
    exact (show g ∈ (⊥ : O) from (show (pointOpen ⇨ (⊥ : O)) ⊓ pointOpen ≤ ⊥
      from himp_inf_le) (show g ∈ (pointOpen ⇨ (⊥ : O)) ⊓ pointOpen from
        ⟨hg, rfl⟩)).elim
  exact inf_le_of_right_le hz

theorem bad_fit : ¬ Fitted exotic := by
  intro he
  have ht : ∀ a ∈ Trace exotic, a = ⊤ := by
    intro a ha
    have h : (⊤ : O) ≤ small ⊔ a :=
      (show exotic a = ⊤ from ha).ge.trans inf_le_left
    have hl : lim ∈ a := by
      have u := h (show lim ∈ (⊤ : O) from trivial)
      change (lim = g ∨ lim = p) ∨ lim ∈ a at u
      simpa using u
    apply top_unique
    intro x hx
    have u := h hx
    change (x = g ∨ x = p) ∨ x ∈ a at u
    rcases u with (rfl | rfl) | u
    · exact (good a).1 lim hl
    · exact contains_p hl
    · exact u
  have eq : exotic pointOpen = pointOpen := (he _).mpr (by
    intro a ha
    rw [ht a ha, top_himp])
  have hp : p ∈ exotic pointOpen := by
    change p ∈ (small ⊔ pointOpen) ⊓ (pointOpen ⇨ pointOpen)
    rw [himp_self, inf_top_eq]
    exact Or.inl (Or.inr rfl)
  rw [eq] at hp
  cases (show p = g from hp)

end OMA.Fitted
open OMA.Fitted

theorem OMA.solution : type_of% @OMA.S_mo_485705.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro L _ F h
    exact ⟨uniq_gen h, fun j hj => (inhabited_fixed h j).mp hj ⊥⟩
  · intro L _ j
    have hf : OMA.S_mo_485705.Fitted j ↔ Generates (Trace j) j :=
      (inhabited_fixed (traceFilter j) j).symm
    refine ⟨⟨?_, fun h => ⟨_, traceFilter j, hf.mp h⟩⟩, hf, witness_iff j, witness_fit j⟩
    rintro ⟨F, h, hj⟩
    exact is_fitted h j hj
  · exact ⟨O, inferInstance, compact,
      ⟨gen neigh, dense_gen neigh_filter neigh_sub,
        is_fitted neigh_filter _ (gener neigh_filter), no_witness⟩,
      ⟨tails, gen tails, tails_filter, gener tails_filter,
        dense_gen tails_filter (Set.Subset.refl _), not_recovered⟩,
      ⟨exotic, dense_exotic, bad_fit⟩⟩

end
