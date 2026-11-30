import OMAStatements.S_mo_160481

open Finset
open OMA.S_mo_160481

namespace OMA.P_mo_160481
open scoped Classical

/-! ## Part 1 -/

lemma average_eq_of_empty {n : ℕ} (s : Edges n → ℚ) (G : Edges n) (h : cycles G = ∅) (t : ℕ) :
    average s t G = s G := by
  cases t with
  | zero => rfl
  | succ t => simp [average, h]

lemma transition_nonneg {n : ℕ} (G H : Edges n) : 0 ≤ transition G H := by
  unfold transition
  simp only
  split_ifs <;> positivity

lemma avg_succ {n : ℕ} (s : Edges n → ℚ) (t : ℕ) (G : Edges n) :
    average s (t + 1) G = ∑ H : Edges n, transition G H * average s t H := by
  by_cases h : cycles G = ∅
  · simp only [average, transition, h, if_true]
    rw [Finset.sum_eq_single G]
    · simp [average_eq_of_empty s G h]
    · intro b _ hb; simp [hb]
    · simp
  · simp only [average, transition, h, if_false]
    simp_rw [div_mul_eq_mul_div, ← Finset.sum_div]
    congr 1
    simp_rw [card_filter, Nat.cast_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro C _
    rw [Finset.sum_eq_single (G \ C)]
    · simp
    · intro b _ hb; simp [hb]
    · simp

lemma pw_cons {n t : ℕ} (G H : Edges n) (q : Fin (t + 1) → Edges n) :
    pathWeight G (Fin.cons H q : Fin (t + 2) → Edges n) =
      if H = G then transition G (q 0) * pathWeight (q 0) q else 0 := by
  unfold pathWeight
  rw [Fin.cons_zero, if_pos (rfl : q 0 = q 0)]
  by_cases h : H = G
  · subst h
    rw [if_pos rfl, if_pos rfl, Fin.prod_univ_succ]
    congr 1
  · rw [if_neg h, if_neg h]

lemma part1_gen {n : ℕ} (s : Edges n → ℚ) : ∀ (t : ℕ) (G : Edges n),
    average s t G = ∑ p : Fin (t + 1) → Edges n, pathWeight G p * s (p (Fin.last t)) := by
  intro t
  induction t with
  | zero =>
    intro G
    rw [← (Equiv.funUnique (Fin 1) (Edges n)).symm.sum_comp]
    rw [Finset.sum_eq_single G]
    · simp [pathWeight, average]
    · intro b _ hb
      simp [pathWeight, hb]
    · simp
  | succ t ih =>
    intro G
    rw [avg_succ]
    simp_rw [ih]
    rw [← (Fin.consEquiv (fun _ : Fin (t + 2) => Edges n)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, pw_cons]
    have hl : ∀ (H : Edges n) (q : Fin (t + 1) → Edges n),
        (Fin.cons H q : Fin (t + 2) → Edges n) (Fin.last (t + 1)) = q (Fin.last t) := by
      intro H q; rw [← Fin.succ_last, Fin.cons_succ]
    simp only [hl]
    conv_rhs => rw [Finset.sum_eq_single G (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro q _
    rw [Finset.sum_eq_single (q 0) (fun b _ hb => by simp [pathWeight, Ne.symm hb]) (by simp)]
    ring

/-! ## Edges -/

lemma mem_complete {n : ℕ} {e : Fin n × Fin n} : e ∈ complete n ↔ e.1 < e.2 := by
  simp [complete]

lemma edge_comm {n : ℕ} (a b : Fin n) : edge a b = edge b a := by
  unfold edge; rw [min_comm, max_comm]

lemma edge_of_lt {n : ℕ} {a b : Fin n} (h : a < b) : edge a b = (a, b) := by
  unfold edge; rw [min_eq_left h.le, max_eq_right h.le]

lemma edge_lt {n : ℕ} {a b : Fin n} (h : a ≠ b) : (edge a b).1 < (edge a b).2 := by
  unfold edge; exact min_lt_max.mpr h

lemma edge_mem_iff {n : ℕ} {a b : Fin n} (v : Fin n) :
    ((edge a b).1 = v ∨ (edge a b).2 = v) ↔ (a = v ∨ b = v) := by
  unfold edge
  rcases le_total a b with h | h
  · simp [min_eq_left h, max_eq_right h]
  · simp [min_eq_right h, max_eq_left h, or_comm]

lemma edge_eq_iff {n : ℕ} {a b c d : Fin n} :
    edge a b = edge c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  constructor
  · intro h
    have h1 : min a b = min c d := congrArg Prod.fst h
    have h2 : max a b = max c d := congrArg Prod.snd h
    rcases le_total a b with hab | hab <;> rcases le_total c d with hcd | hcd
    · rw [min_eq_left hab, min_eq_left hcd] at h1; rw [max_eq_right hab, max_eq_right hcd] at h2
      exact Or.inl ⟨h1, h2⟩
    · rw [min_eq_left hab, min_eq_right hcd] at h1; rw [max_eq_right hab, max_eq_left hcd] at h2
      exact Or.inr ⟨h1, h2⟩
    · rw [min_eq_right hab, min_eq_left hcd] at h1; rw [max_eq_left hab, max_eq_right hcd] at h2
      exact Or.inr ⟨h2, h1⟩
    · rw [min_eq_right hab, min_eq_right hcd] at h1; rw [max_eq_left hab, max_eq_left hcd] at h2
      exact Or.inl ⟨h2, h1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact edge_comm _ _

/-! ## Cycle structure -/

lemma succ_val_eq {k : ℕ} (i : Fin k) :
    (successor i).val = if i.val + 1 = k then 0 else i.val + 1 := by
  simp only [successor]
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

lemma succ_ne {k : ℕ} (hk : 2 ≤ k) (i : Fin k) : successor i ≠ i := by
  intro h
  have := congrArg Fin.val h
  rw [succ_val_eq] at this
  split_ifs at this <;> omega

lemma succ_succ_ne {k : ℕ} (hk : 3 ≤ k) (i : Fin k) : successor (successor i) ≠ i := by
  intro h
  have := congrArg Fin.val h
  have h1 := succ_val_eq i
  have h2 := succ_val_eq (successor i)
  have hi := i.isLt
  split_ifs at h1 h2 <;> omega

lemma succ_inj {k : ℕ} : Function.Injective (successor : Fin k → Fin k) := by
  intro i j h
  have := congrArg Fin.val h
  have h1 := succ_val_eq i
  have h2 := succ_val_eq j
  have hi := i.isLt
  have hj := j.isLt
  apply Fin.ext
  split_ifs at h1 h2 <;> omega

lemma phi_inj {n k : ℕ} (hk : 3 ≤ k) (c : Fin k → Fin n) (hc : Function.Injective c) :
    Function.Injective (fun i => edge (c i) (c (successor i))) := by
  intro i j h
  simp only at h
  rcases edge_eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact hc h1
  · have e1 := hc h1
    have e2 := hc h2
    exfalso
    apply succ_succ_ne hk i
    rw [e2, ← e1]

lemma cycle_card {n k : ℕ} (hk : 3 ≤ k) (c : Fin k → Fin n) (hc : Function.Injective c) :
    3 ≤ (univ.image (fun i => edge (c i) (c (successor i)))).card := by
  rw [card_image_of_injective _ (phi_inj hk c hc), card_univ, Fintype.card_fin]
  exact hk

lemma cycle_degree_even {n k : ℕ} (hk : 3 ≤ k) (c : Fin k → Fin n) (hc : Function.Injective c)
    (v : Fin n) : Even (degree (univ.image (fun i => edge (c i) (c (successor i)))) v) := by
  unfold degree
  rw [filter_image, card_image_of_injective _ (phi_inj hk c hc)]
  simp only [Function.comp_def, edge_mem_iff]
  rw [filter_or, card_union_of_disjoint]
  · have : (univ.filter fun i => c (successor i) = v).card = (univ.filter fun i => c i = v).card := by
      rw [← card_image_of_injective _ succ_inj]
      congr 1
      ext j
      simp only [mem_image, mem_filter, mem_univ, true_and]
      constructor
      · rintro ⟨i, hi, rfl⟩; exact hi
      · intro hj
        obtain ⟨i, rfl⟩ := (Finite.injective_iff_surjective.mp succ_inj) j
        exact ⟨i, hj, rfl⟩
    rw [this]; exact ⟨_, rfl⟩
  · rw [disjoint_filter]
    intro i _ h1 h2
    exact succ_ne (by omega) i (hc (h2.trans h1.symm))

/-! ## Degrees -/

lemma degree_sdiff {n : ℕ} {G C : Edges n} (h : C ⊆ G) (v : Fin n) :
    degree (G \ C) v = degree G v - degree C v ∧ degree C v ≤ degree G v := by
  unfold degree
  have hsub : C.filter (fun e => e.1 = v ∨ e.2 = v) ⊆ G.filter (fun e => e.1 = v ∨ e.2 = v) :=
    filter_subset_filter _ h
  refine ⟨?_, card_le_card hsub⟩
  rw [← card_sdiff_of_subset hsub]
  congr 1
  ext e
  simp only [mem_filter, mem_sdiff]
  tauto

lemma degree_insert {n : ℕ} {H : Edges n} {e : Fin n × Fin n} (he : e ∉ H) (v : Fin n) :
    degree (insert e H) v = degree H v + if (e.1 = v ∨ e.2 = v) then 1 else 0 := by
  unfold degree
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (fun h' => he (mem_filter.mp h').1)]
  · rfl

lemma degree_complete {n : ℕ} (v : Fin n) : degree (complete n) v = n - 1 := by
  unfold degree
  have : (complete n).filter (fun e => e.1 = v ∨ e.2 = v) =
      (univ.erase v).image (fun w => edge v w) := by
    ext e
    simp only [mem_filter, mem_complete, mem_image, mem_erase, mem_univ, and_true]
    constructor
    · rintro ⟨hlt, h | h⟩
      · refine ⟨e.2, ?_, ?_⟩
        · intro h'; rw [h', ← h] at hlt; exact lt_irrefl _ hlt
        · rw [← h, edge_of_lt hlt]
      · refine ⟨e.1, ?_, ?_⟩
        · intro h'; rw [h', ← h] at hlt; exact lt_irrefl _ hlt
        · rw [← h, edge_comm, edge_of_lt hlt]
    · rintro ⟨w, hw, rfl⟩
      exact ⟨edge_lt (Ne.symm hw), (edge_mem_iff v).mpr (Or.inl rfl)⟩
  rw [this, card_image_of_injOn, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  intro w _ w' _ h
  rcases edge_eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, h2⟩
  · exact h2
  · exact h2.trans h1

lemma card_complete_le (n : ℕ) : (complete n).card ≤ n.choose 2 := by
  have : n.choose 2 = (powersetCard 2 (univ : Finset (Fin n))).card := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [this]
  apply card_le_card_of_injOn (fun e => ({e.1, e.2} : Finset (Fin n)))
  · intro e he
    rw [mem_coe, mem_complete] at he
    simp only [mem_coe, mem_powersetCard, subset_univ, true_and]
    exact card_pair (ne_of_lt he)
  · intro e he e' he' h
    rw [mem_coe, mem_complete] at he he'
    simp only at h
    have h1 : e.1 ∈ ({e'.1, e'.2} : Finset (Fin n)) := h ▸ mem_insert_self _ _
    have h2 : e.2 ∈ ({e'.1, e'.2} : Finset (Fin n)) := h ▸ mem_insert_of_mem (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at h1 h2
    apply Prod.ext
    · rcases h1 with h1 | h1
      · exact h1
      · rcases h2 with h2 | h2
        · exfalso; rw [h1, h2] at he; exact lt_asymm he he'
        · exfalso; rw [h1, h2] at he; exact lt_irrefl _ he
    · rcases h2 with h2 | h2
      · rcases h1 with h1 | h1
        · exfalso; rw [h1, h2] at he; exact lt_irrefl _ he
        · exfalso; rw [h1, h2] at he; exact lt_asymm he he'
      · exact h2

/-! ## Reachability -/

lemma reach_symm {n : ℕ} {H : Edges n} {a b : Fin n} (h : reachable H a b) : reachable H b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail s t _ hst ih =>
    exact Relation.ReflTransGen.head (show edge t s ∈ H by rw [edge_comm]; exact hst) ih

lemma reach_mono {n : ℕ} {H H' : Edges n} (hs : H ⊆ H') {a b : Fin n} (h : reachable H a b) :
    reachable H' a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hst ih => exact ih.tail (hs hst)

lemma reach_insert_iff {n : ℕ} (H : Edges n) (a b x y : Fin n) :
    reachable (insert (edge a b) H) x y ↔ reachable H x y ∨ (reachable H x a ∧ reachable H b y) ∨
      (reachable H x b ∧ reachable H a y) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail s t _ hst ih =>
      rw [mem_insert] at hst
      rcases hst with hst | hst
      · rw [edge_eq_iff] at hst
        rcases hst with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · subst h1; subst h2
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inr (Or.inl ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
        · subst h1; subst h2
          rcases ih with h1 | ⟨h1, _⟩ | ⟨h1, _⟩
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
          · exact Or.inl h1
          · exact Or.inr (Or.inr ⟨h1, Relation.ReflTransGen.refl⟩)
      · rcases ih with h1 | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (h1.tail hst)
        · exact Or.inr (Or.inl ⟨h1, h2.tail hst⟩)
        · exact Or.inr (Or.inr ⟨h1, h2.tail hst⟩)
  · have hab : reachable (insert (edge a b) H) a b :=
      Relation.ReflTransGen.single (mem_insert_self _ _)
    have hsub : H ⊆ insert (edge a b) H := subset_insert _ _
    rintro (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact reach_mono hsub h
    · exact ((reach_mono hsub h1).trans hab).trans (reach_mono hsub h2)
    · exact ((reach_mono hsub h1).trans (reach_symm hab)).trans (reach_mono hsub h2)

lemma comp_insert {n : ℕ} (H : Edges n) (a b : Fin n) (hnr : ¬ reachable H a b) :
    components (insert (edge a b) H) + 1 = components H := by
  set K : Fin n → Finset (Fin n) := fun x => univ.filter (reachable H x) with hK
  have hKne : ∀ x, (K x).Nonempty := fun x => ⟨x, by simp [K]; exact Relation.ReflTransGen.refl⟩
  set ra := (K a).min' (hKne a)
  set rb := (K b).min' (hKne b)
  have ra_reach : reachable H a ra := by
    have := min'_mem (K a) (hKne a); simp only [K, mem_filter] at this; exact this.2
  have rb_reach : reachable H b rb := by
    have := min'_mem (K b) (hKne b); simp only [K, mem_filter] at this; exact this.2
  have ra_min : ∀ w, reachable H a w → ra ≤ w := fun w hw => min'_le _ _ (by simp [K, hw])
  have rb_min : ∀ w, reachable H b w → rb ≤ w := fun w hw => min'_le _ _ (by simp [K, hw])
  have R_ra : ∀ w, reachable H ra w → ra ≤ w := fun w hw => ra_min w (ra_reach.trans hw)
  have R_rb : ∀ w, reachable H rb w → rb ≤ w := fun w hw => rb_min w (rb_reach.trans hw)
  have uniq_a : ∀ v, (∀ w, reachable H v w → v ≤ w) → reachable H a v → v = ra := fun v hv hav =>
    le_antisymm (hv ra ((reach_symm hav).trans ra_reach)) (ra_min v hav)
  have uniq_b : ∀ v, (∀ w, reachable H v w → v ≤ w) → reachable H b v → v = rb := fun v hv hbv =>
    le_antisymm (hv rb ((reach_symm hbv).trans rb_reach)) (rb_min v hbv)
  have hne : ra ≠ rb := by
    intro h
    apply hnr
    exact ra_reach.trans (h ▸ reach_symm rb_reach)
  have hr : reachable (insert (edge a b) H) ra rb :=
    (reach_insert_iff H a b ra rb).mpr (Or.inr (Or.inl ⟨reach_symm ra_reach, rb_reach⟩))
  have key : univ.filter (fun v => ∀ w, reachable (insert (edge a b) H) v w → v ≤ w) =
      (univ.filter (fun v => ∀ w, reachable H v w → v ≤ w)).erase (max ra rb) := by
    ext v
    simp only [mem_filter, mem_univ, true_and, mem_erase]
    constructor
    · intro hv
      have hv' : ∀ w, reachable H v w → v ≤ w := fun w hw => hv w (reach_mono (subset_insert _ _) hw)
      refine ⟨?_, hv'⟩
      intro hvm
      rcases le_total ra rb with h | h
      · rw [max_eq_right h] at hvm; subst hvm
        exact hne (le_antisymm h (hv _ (reach_symm hr)))
      · rw [max_eq_left h] at hvm; subst hvm
        exact hne (le_antisymm (hv _ hr) h)
    · rintro ⟨hvm, hv'⟩ w hw
      rcases (reach_insert_iff H a b v w).mp hw with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hv' w h
      · have hva := uniq_a v hv' (reach_symm h1)
        have hbw : rb ≤ w := rb_min w h2
        have hle : ra ≤ rb := by
          by_contra hlt
          push_neg at hlt
          exact hvm (by rw [hva, max_eq_left hlt.le])
        rw [hva]; exact hle.trans hbw
      · have hvb := uniq_b v hv' (reach_symm h1)
        have haw : ra ≤ w := ra_min w h2
        have hle : rb ≤ ra := by
          by_contra hlt
          push_neg at hlt
          exact hvm (by rw [hvb, max_eq_right hlt.le])
        rw [hvb]; exact hle.trans haw
  unfold components
  rw [key, card_erase_of_mem]
  · have : 0 < (univ.filter (fun v => ∀ w, reachable H v w → v ≤ w)).card :=
      card_pos.mpr ⟨ra, by simp only [mem_filter, mem_univ, true_and]; exact R_ra⟩
    omega
  · simp only [mem_filter, mem_univ, true_and]
    rcases le_total ra rb with h | h
    · rw [max_eq_right h]; exact R_rb
    · rw [max_eq_left h]; exact R_ra

/-! ## Graph bridge -/

def Gr {n : ℕ} (H : Edges n) : SimpleGraph (Fin n) where
  Adj u v := u ≠ v ∧ edge u v ∈ H
  symm := ⟨fun u v h => ⟨h.1.symm, by rw [edge_comm]; exact h.2⟩⟩
  loopless := ⟨fun u h => h.1 rfl⟩

lemma gr_adj {n : ℕ} {H : Edges n} {u v : Fin n} : (Gr H).Adj u v ↔ u ≠ v ∧ edge u v ∈ H :=
  Iff.rfl

lemma reach_iff_gr {n : ℕ} (H : Edges n) (hsub : H ⊆ complete n) (a b : Fin n) :
    reachable H a b ↔ (Gr H).Reachable a b := by
  rw [SimpleGraph.reachable_iff_reflTransGen]
  constructor
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail s t _ hst ih =>
      refine ih.tail (gr_adj.mpr ⟨?_, hst⟩)
      intro hst'
      subst hst'
      have := mem_complete.mp (hsub hst)
      unfold edge at this
      simp at this
  · intro h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hst ih => exact ih.tail (gr_adj.mp hst).2

lemma cycles_mono {n : ℕ} {H' H : Edges n} (h : H' ⊆ H) (hc : cycles H = ∅) : cycles H' = ∅ := by
  rw [eq_empty_iff_forall_notMem] at hc ⊢
  intro C hC
  apply hc C
  unfold cycles at hC ⊢
  rw [mem_filter, mem_powerset] at hC ⊢
  exact ⟨hC.1.trans h, hC.2⟩

lemma acyclic_of_no_cycles {n : ℕ} (H : Edges n) (hcyc : cycles H = ∅) :
    (Gr H).IsAcyclic := by
  intro v w hw
  have hk := hw.three_le_length
  let c : Fin w.length → Fin n := fun i => w.getVert i
  have hinj : Function.Injective c := by
    intro i j hij
    have hi := i.isLt
    have hj := j.isLt
    exact Fin.ext (hw.getVert_injOn' (by simp only [Set.mem_setOf_eq]; omega)
      (by simp only [Set.mem_setOf_eq]; omega) hij)
  have hCH : univ.image (fun i => edge (c i) (c (successor i))) ⊆ H := by
    intro e he
    obtain ⟨i, _, rfl⟩ := mem_image.mp he
    have hgv : w.getVert (successor i).val = w.getVert (i.val + 1) := by
      rw [succ_val_eq]
      split_ifs with h
      · rw [w.getVert_zero, h, w.getVert_length]
      · rfl
    have hadj : (Gr H).Adj (c i) (c (successor i)) := by
      show (Gr H).Adj (w.getVert i) (w.getVert (successor i).val)
      rw [hgv]; exact w.adj_getVert_succ i.isLt
    exact (gr_adj.mp hadj).2
  have hmem : univ.image (fun i => edge (c i) (c (successor i))) ∈ cycles H := by
    unfold cycles
    rw [mem_filter, mem_powerset]
    exact ⟨hCH, w.length, hk, c, hinj, rfl⟩
  rw [hcyc] at hmem
  simp at hmem

lemma not_reach {n : ℕ} (H : Edges n) (a b : Fin n) (hab : a < b) (he : (a, b) ∉ H)
    (hsub : insert (a, b) H ⊆ complete n) (hcyc : cycles (insert (a, b) H) = ∅) :
    ¬ reachable H a b := by
  intro hr
  have hsub' : H ⊆ complete n := (subset_insert _ _).trans hsub
  have hacyc := acyclic_of_no_cycles _ hcyc
  have hG : Gr (insert (a, b) H) = Gr H ⊔ SimpleGraph.edge a b := by
    ext u v
    simp only [Gr, SimpleGraph.sup_adj, SimpleGraph.edge_adj, mem_insert]
    rw [← edge_of_lt hab, edge_eq_iff]
    tauto
  rw [hG, SimpleGraph.isAcyclic_sup_fromEdgeSet_iff] at hacyc
  rcases hacyc.2 ((reach_iff_gr H hsub' a b).mp hr) with h | h
  · exact absurd h (ne_of_lt hab)
  · apply he
    have := (gr_adj.mp h).2
    rwa [edge_of_lt hab] at this

lemma forest_count {n : ℕ} : ∀ H : Edges n, H ⊆ complete n → cycles H = ∅ →
    components H = n - H.card := by
  intro H
  induction H using Finset.induction_on with
  | empty =>
    intro _ _
    unfold components
    rw [card_empty, Nat.sub_zero, filter_true_of_mem, card_univ, Fintype.card_fin]
    intro v _ w hw
    have : v = w := by
      induction hw with
      | refl => rfl
      | tail _ h _ => simp at h
    exact this ▸ le_refl _
  | insert e H he ih =>
    intro hsub hcyc
    have hsub' : H ⊆ complete n := (subset_insert _ _).trans hsub
    have hcyc' : cycles H = ∅ := cycles_mono (subset_insert _ _) hcyc
    have hlt : e.1 < e.2 := mem_complete.mp (hsub (mem_insert_self _ _))
    have hee : edge e.1 e.2 = e := edge_of_lt hlt
    have hnr := not_reach H e.1 e.2 hlt he hsub hcyc
    have hc := comp_insert H e.1 e.2 hnr
    rw [hee] at hc
    rw [card_insert_of_notMem he]
    have := ih hsub' hcyc'
    omega

/-! ## Handshake -/

lemma handshake_even {n : ℕ} (H : Edges n) (hsub : H ⊆ complete n) (K : Finset (Fin n))
    (hK : ∀ u v, edge u v ∈ H → (u ∈ K ↔ v ∈ K)) :
    Even (∑ u ∈ K, degree H u) := by
  unfold degree
  simp_rw [card_eq_sum_ones, sum_filter]
  rw [sum_comm]
  apply Finset.even_sum
  intro e he
  have hlt : e.1 < e.2 := mem_complete.mp (hsub he)
  have hK' : e.1 ∈ K ↔ e.2 ∈ K := by
    have := hK e.1 e.2; rw [edge_of_lt hlt] at this; exact this he
  rw [← sum_filter, ← card_eq_sum_ones]
  by_cases h1 : e.1 ∈ K
  · have : K.filter (fun u => e.1 = u ∨ e.2 = u) = {e.1, e.2} := by
      ext u
      simp only [mem_filter, mem_insert, mem_singleton]
      constructor
      · rintro ⟨_, h | h⟩
        · exact Or.inl h.symm
        · exact Or.inr h.symm
      · rintro (rfl | rfl)
        · exact ⟨h1, Or.inl rfl⟩
        · exact ⟨hK'.mp h1, Or.inr rfl⟩
    rw [this, card_pair (ne_of_lt hlt)]; exact ⟨1, rfl⟩
  · have : K.filter (fun u => e.1 = u ∨ e.2 = u) = ∅ := by
      rw [filter_eq_empty_iff]
      rintro u hu (rfl | rfl)
      · exact h1 hu
      · exact h1 (hK'.mpr hu)
    rw [this, card_empty]; exact ⟨0, rfl⟩

lemma class_closed {n : ℕ} (H : Edges n) (x : Fin n) :
    ∀ u v, edge u v ∈ H → (u ∈ univ.filter (reachable H x) ↔ v ∈ univ.filter (reachable H x)) := by
  intro u v huv
  simp only [mem_filter, mem_univ, true_and]
  have h1 : reachable H u v := Relation.ReflTransGen.single huv
  exact ⟨fun h => h.trans h1, fun h => h.trans (reach_symm h1)⟩

/-! ## Path invariants -/

lemma transition_pos {n : ℕ} {G H : Edges n} (h : 0 < transition G H) :
    (cycles G = ∅ ∧ H = G) ∨ (∃ C ∈ cycles G, H = G \ C) := by
  unfold transition at h
  simp only at h
  split_ifs at h with h1 h2
  · exact Or.inl ⟨h1, h2⟩
  · exact absurd h (lt_irrefl 0)
  · right
    have hne : ((cycles G).filter (fun C => H = G \ C)).card ≠ 0 := by
      intro h0; rw [h0] at h; simp at h
    obtain ⟨C, hC⟩ := card_pos.mp (Nat.pos_of_ne_zero hne)
    rw [mem_filter] at hC
    exact ⟨C, hC.1, hC.2⟩

lemma path_props {n t : ℕ} {G : Edges n} {p : Fin (t + 1) → Edges n} (h : 0 < pathWeight G p) :
    p 0 = G ∧ ∀ i : Fin t, 0 < transition (p i.castSucc) (p i.succ) := by
  unfold pathWeight at h
  split_ifs at h with h0
  · refine ⟨h0, fun i => ?_⟩
    have hne := (Finset.prod_ne_zero_iff.mp (ne_of_gt h)) i (mem_univ _)
    exact lt_of_le_of_ne (transition_nonneg _ _) (Ne.symm hne)
  · exact absurd h (lt_irrefl 0)

lemma invariant {n t : ℕ} (p : Fin (t + 1) → Edges n) (h0 : p 0 = complete n)
    (hstep : ∀ i : Fin t, 0 < transition (p i.castSucc) (p i.succ)) :
    ∀ i (hi : i < t + 1), p ⟨i, hi⟩ ⊆ complete n ∧
      (∀ v, degree (p ⟨i, hi⟩) v % 2 = (n - 1) % 2) ∧
      (cycles (p ⟨i, hi⟩) = ∅ ∨ (p ⟨i, hi⟩).card + 3 * i ≤ n.choose 2) := by
  intro i
  induction i with
  | zero =>
    intro hi
    have : (⟨0, hi⟩ : Fin (t + 1)) = 0 := rfl
    rw [this, h0]
    exact ⟨subset_refl _, fun v => by rw [degree_complete], Or.inr (by simpa using card_complete_le n)⟩
  | succ i ih =>
    intro hi
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    have hs := hstep ⟨i, by omega⟩
    have e1 : (⟨i, by omega⟩ : Fin t).castSucc = ⟨i, by omega⟩ := rfl
    have e2 : (⟨i, by omega⟩ : Fin t).succ = ⟨i + 1, hi⟩ := rfl
    rw [e1, e2] at hs
    rcases transition_pos hs with ⟨hc, hG⟩ | ⟨C, hC, hG⟩
    · rw [hG]; exact ⟨h1, h2, Or.inl hc⟩
    · rw [hG]
      have hCG : C ⊆ p ⟨i, by omega⟩ := mem_powerset.mp (mem_filter.mp hC).1
      obtain ⟨k, hk, c, hc, hCeq⟩ := (mem_filter.mp hC).2
      refine ⟨sdiff_subset.trans h1, fun v => ?_, Or.inr ?_⟩
      · obtain ⟨hd, hle⟩ := degree_sdiff hCG v
        have hev := cycle_degree_even hk c hc v
        rw [← hCeq] at hev
        obtain ⟨m, hm⟩ := hev
        rw [hd, ← h2 v]
        omega
      · have hcard := cycle_card hk c hc
        rw [← hCeq] at hcard
        rw [card_sdiff_of_subset hCG]
        rcases h3 with h3 | h3
        · exact absurd h3 (ne_empty_of_mem hC)
        · have := card_le_card hCG
          omega

end OMA.P_mo_160481

open OMA.P_mo_160481 in
theorem OMA.solution : type_of% @OMA.S_mo_160481.main := by
  classical
  refine ⟨fun n t s => part1_gen s t (complete n), ?_⟩
  intro n p t H hpos
  obtain ⟨h0, hstep⟩ := path_props hpos
  obtain ⟨hsub, hdeg, hcyc0⟩ := invariant p h0 hstep t (by omega)
  have hH : p ⟨t, by omega⟩ = H := rfl
  rw [hH] at hsub hdeg hcyc0
  have hcyc : cycles H = ∅ := by
    rcases hcyc0 with h | h
    · exact h
    · rw [eq_empty_iff_forall_notMem]
      intro C hC
      have hCH : C ⊆ H := mem_powerset.mp (mem_filter.mp hC).1
      obtain ⟨k, hk, c, hc, hCeq⟩ := (mem_filter.mp hC).2
      have h3 := cycle_card hk c hc
      rw [← hCeq] at h3
      have := card_le_card hCH
      have ht : n.choose 2 ≤ 3 * t + 2 := by
        show n.choose 2 ≤ 3 * (n.choose 2 / 3) + 2
        omega
      omega
  refine ⟨hcyc, hdeg, forest_count H hsub hcyc, ?_, ?_⟩
  · intro hodd
    by_contra hne
    obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hne
    set H' := H.erase e
    have hHe : insert e H' = H := insert_erase he
    have hlt : e.1 < e.2 := mem_complete.mp (hsub he)
    have heH' : e ∉ H' := notMem_erase e H
    have hnr := not_reach H' e.1 e.2 hlt heH' (by rw [hHe]; exact hsub) (by rw [hHe]; exact hcyc)
    have hsub' : H' ⊆ complete n := (erase_subset _ _).trans hsub
    set K := univ.filter (reachable H' e.1)
    have hev := handshake_even H' hsub' K (class_closed H' e.1)
    have hevH : Even (∑ u ∈ K, degree H u) := by
      apply Finset.even_sum
      intro u _
      rw [Nat.even_iff, hdeg u]
      obtain ⟨m, hm⟩ := hodd
      omega
    have hsum : ∑ u ∈ K, degree H u = ∑ u ∈ K, degree H' u + 1 := by
      rw [← hHe]
      simp_rw [degree_insert heH']
      rw [sum_add_distrib]
      congr 1
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      rw [card_eq_one]
      refine ⟨e.1, ?_⟩
      ext u
      simp only [K, mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · rintro ⟨hu, h | h⟩
        · exact h.symm
        · exfalso; rw [← h] at hu; exact hnr hu
      · rintro rfl; exact ⟨Relation.ReflTransGen.refl, Or.inl rfl⟩
    rw [hsum] at hevH
    obtain ⟨a, ha⟩ := hev
    obtain ⟨b, hb⟩ := hevH
    omega
  · intro heven v
    set K := univ.filter (reachable H v)
    have hev := handshake_even H hsub K (class_closed H v)
    have hodd : ∀ u ∈ K, degree H u % 2 = 1 := by
      intro u _
      rw [hdeg u]
      obtain ⟨m, hm⟩ := heven
      have : 0 < n := by
        rcases Nat.eq_zero_or_pos n with h | h
        · subst h; exact v.elim0
        · exact h
      omega
    have hmod : (∑ u ∈ K, degree H u) % 2 = K.card % 2 := by
      rw [Finset.sum_nat_mod, sum_congr rfl hodd, sum_const, smul_eq_mul, mul_one]
    unfold componentSize
    rw [Nat.even_iff]
    rw [Nat.even_iff] at hev
    show K.card % 2 = 0
    omega
