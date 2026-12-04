import OMAStatements.S_mo_93164
import Mathlib
namespace OMA.X_mo_93164
open OMA.S_mo_93164

theorem score_append (w : ℕ → ℤ) (l : List Box) (c : Box) :
    score w (l ++ [c]) = score w l + w (l.length + 1) * content c := by
  simp [score, List.mapIdx_append]

theorem st_length {S : Shape} {l : List Box} (h : StandardTableau S l) : l.length = S.card := by
  rw [← h.1, List.toFinset_card_of_nodup h.2.1]

theorem label_append_of_mem {l : List Box} {c b : Box} (hb : b ∈ l) :
    label (l ++ [c]) b = label l b := by
  simp [label, List.idxOf_append_of_mem hb]

theorem label_lt_last {l : List Box} {c b : Box} (hb : b ∈ l) (hc : c ∉ l) :
    label (l ++ [c]) b < label (l ++ [c]) c := by
  rw [label_append_of_mem hb]
  simp only [label]
  rw [List.idxOf_append_of_notMem hc]
  simp [List.idxOf_lt_length_of_mem hb]

theorem corner_exists {S : Shape} (h : S.Nonempty) : ∃ b, corner S b := by
  obtain ⟨b, hb, hmax⟩ := S.exists_max_image (fun c => c.1 + c.2) h
  refine ⟨b, hb, fun c hc h1 h2 => ?_⟩
  have := hmax c hc
  ext <;> omega

theorem mem_cornerList {S : Shape} {b : Box} : b ∈ cornerList S ↔ corner S b := by
  simp only [cornerList, List.mem_filter, List.mem_map, Finset.mem_sort, Finset.mem_image,
    decide_eq_true_eq]
  constructor
  · rintro ⟨_, h⟩; exact h
  · intro h
    refine ⟨⟨Nat.pair b.1 b.2, ⟨b, h.1, rfl⟩, by simp⟩, h⟩

theorem diagram_erase {S : Shape} (hS : Diagram S) {c : Box} (hc : corner S c) :
    Diagram (S.erase c) := by
  intro x hx b h1 h2
  rw [Finset.mem_erase] at hx ⊢
  refine ⟨fun hbc => ?_, hS x hx.2 b h1 h2⟩
  subst hbc
  exact hx.1 (hc.2 x hx.2 h1 h2)


theorem mem_iff_of_st {S : Shape} {l : List Box} (h : StandardTableau S l) {b : Box} :
    b ∈ l ↔ b ∈ S := by
  rw [← h.1, List.mem_toFinset]

theorem st_append {S : Shape} {c : Box} (hc : corner S c) {l : List Box}
    (h : StandardTableau (S.erase c) l) : StandardTableau S (l ++ [c]) := by
  have hm : ∀ b, b ∈ l ↔ b ∈ S.erase c := fun b => mem_iff_of_st h
  have hcl : c ∉ l := by rw [hm]; simp
  have key : ∀ b d : Box, b ∈ S → d ∈ S → b ≠ c → (d = c ∨ (d ≠ c ∧ label l b < label l d)) →
      label (l ++ [c]) b < label (l ++ [c]) d := by
    intro b d hb hd hbc hd'
    have hbl : b ∈ l := (hm b).2 (Finset.mem_erase.2 ⟨hbc, hb⟩)
    rcases hd' with rfl | ⟨hdc, hlt⟩
    · exact label_lt_last hbl hcl
    · have hdl : d ∈ l := (hm d).2 (Finset.mem_erase.2 ⟨hdc, hd⟩)
      rw [label_append_of_mem hbl, label_append_of_mem hdl]; exact hlt
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.toFinset_append, h.1]; ext b; simp only [Finset.mem_union, Finset.mem_erase,
      List.toFinset_cons, List.toFinset_nil, Finset.mem_insert, Finset.notMem_empty, or_false]
    constructor
    · rintro (⟨_, hb⟩ | rfl); exacts [hb, hc.1]
    · intro hb; by_cases hbc : b = c; exacts [Or.inr hbc, Or.inl ⟨hbc, hb⟩]
  · rw [← List.concat_eq_append]; exact h.2.1.concat hcl
  · intro i j k hj hk hjk
    have hjc : (i, j) ≠ c := by
      intro e; subst e; have := hc.2 (i, k) hk le_rfl hjk.le; simp at this; omega
    refine key _ _ hj hk hjc ?_
    by_cases hkc : (i, k) = c
    · exact Or.inl hkc
    · exact Or.inr ⟨hkc, h.2.2.1 i j k (Finset.mem_erase.2 ⟨hjc, hj⟩)
        (Finset.mem_erase.2 ⟨hkc, hk⟩) hjk⟩
  · intro i j k hj hk hjk
    have hjc : (i, j) ≠ c := by
      intro e; subst e; have := hc.2 (k, j) hk hjk.le le_rfl; simp at this; omega
    refine key _ _ hj hk hjc ?_
    by_cases hkc : (k, j) = c
    · exact Or.inl hkc
    · exact Or.inr ⟨hkc, h.2.2.2 i j k (Finset.mem_erase.2 ⟨hjc, hj⟩)
        (Finset.mem_erase.2 ⟨hkc, hk⟩) hjk⟩

theorem st_split {S : Shape} (hS : Diagram S) {l : List Box} (h : StandardTableau S l)
    (hne : l ≠ []) : ∃ l' c, l = l' ++ [c] ∧ corner S c ∧ StandardTableau (S.erase c) l' := by
  obtain ⟨l', c, rfl⟩ : ∃ l' c, l = l' ++ [c] :=
    ⟨l.dropLast, l.getLast hne, (List.dropLast_append_getLast hne).symm⟩
  have hnd := h.2.1
  have hcl : c ∉ l' := by
    rw [← List.concat_eq_append, List.nodup_concat] at hnd; exact hnd.1
  have hm : ∀ b, b ∈ l' ++ [c] ↔ b ∈ S := fun b => mem_iff_of_st h
  have hcS : c ∈ S := (hm c).1 (by simp)
  have hm' : ∀ b, b ∈ l' ↔ b ∈ S.erase c := by
    intro b; rw [Finset.mem_erase, ← hm]; simp only [List.mem_append, List.mem_singleton]
    constructor
    · intro hb; exact ⟨fun e => hcl (e ▸ hb), Or.inl hb⟩
    · rintro ⟨hbc, hb | hb⟩; exacts [hb, absurd hb hbc]
  have hlt : ∀ b ∈ l', label (l' ++ [c]) b < label (l' ++ [c]) c :=
    fun b hb => label_lt_last hb hcl
  refine ⟨l', c, rfl, ⟨hcS, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro d hd h1 h2
    by_contra hdc
    have hdl : d ∈ l' := (hm' d).2 (Finset.mem_erase.2 ⟨hdc, hd⟩)
    rcases Nat.lt_or_eq_of_le h2 with h2 | h2
    · have he : (c.1, d.2) ∈ S := hS d hd _ h1 le_rfl
      have hec : (c.1, d.2) ≠ c := by intro e; rw [← e] at h2; simp at h2
      have hel : (c.1, d.2) ∈ l' := (hm' _).2 (Finset.mem_erase.2 ⟨hec, he⟩)
      have := h.2.2.1 c.1 c.2 d.2 hcS he h2
      have := hlt _ hel
      simp only [Prod.mk.eta] at *
      omega
    · rcases Nat.lt_or_eq_of_le h1 with h1 | h1
      · have hd' : (d.1, c.2) ∈ S := by rw [h2]; exact hd
        have := h.2.2.2 c.1 c.2 d.1 hcS hd' h1
        have := hlt d hdl
        rw [show (d.1, c.2) = d by rw [h2]] at *
        simp only [Prod.mk.eta] at *
        omega
      · exact hdc (Prod.ext h1.symm h2.symm)
  · ext b; rw [List.mem_toFinset, hm']
  · exact (List.nodup_append.1 hnd).1
  · intro i j k hj hk hjk
    have hjl := (hm' _).2 hj
    have hkl := (hm' _).2 hk
    have := h.2.2.1 i j k (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
    rwa [label_append_of_mem hjl, label_append_of_mem hkl] at this
  · intro i j k hj hk hjk
    have hjl := (hm' _).2 hj
    have hkl := (hm' _).2 hk
    have := h.2.2.2 i j k (Finset.mem_of_mem_erase hj) (Finset.mem_of_mem_erase hk) hjk
    rwa [label_append_of_mem hjl, label_append_of_mem hkl] at this


theorem plan_spec (w : ℕ → ℤ) : ∀ (h : ℕ) (S : Shape), Diagram S → S.card = h →
    StandardTableau S (planAux w h S) ∧
      ∀ v, StandardTableau S v → score w v ≤ score w (planAux w h S) := by
  intro h
  induction h with
  | zero =>
    intro S _ hc
    rw [Finset.card_eq_zero] at hc
    subst hc
    refine ⟨⟨by simp [planAux], List.nodup_nil, fun i j k hj => by simp at hj,
      fun i j k hj => by simp at hj⟩, fun v hv => ?_⟩
    have : v = [] := by
      have := hv.1; rw [List.toFinset_eq_empty_iff] at this; exact this
    subst this; simp [planAux, score]
  | succ h ih =>
    intro S hS hc
    have hne : S.Nonempty := by rw [← Finset.card_pos, hc]; omega
    have hopt : ∀ c, corner S c → StandardTableau (S.erase c) (planAux w h (S.erase c)) ∧
        ∀ v, StandardTableau (S.erase c) v → score w v ≤ score w (planAux w h (S.erase c)) :=
      fun c hcor => ih _ (diagram_erase hS hcor) (by rw [Finset.card_erase_of_mem hcor.1, hc]; rfl)
    set options := (cornerList S).map fun c => planAux w h (S.erase c) ++ [c] with hopts
    have hplan : planAux w (h + 1) S =
        (@List.argmax (List Box) ℤ Int.instLinearOrder.toPreorder Int.decLt (score w)
          options).getD [] := rfl
    obtain ⟨c0, hc0⟩ := corner_exists hne
    have hmem0 : planAux w h (S.erase c0) ++ [c0] ∈ options :=
      List.mem_map.2 ⟨c0, mem_cornerList.2 hc0, rfl⟩
    obtain ⟨m, hm⟩ : ∃ m, List.argmax (score w) options = some m := by
      cases e : List.argmax (score w) options with
      | none => rw [List.argmax_eq_none] at e; rw [e] at hmem0; simp at hmem0
      | some m => exact ⟨m, rfl⟩
    have hplan' : planAux w (h + 1) S = m := by rw [hplan]; erw [hm]; rfl
    rw [hplan']
    have hmo : m ∈ options := List.argmax_mem hm
    obtain ⟨c, hcl, rfl⟩ := List.mem_map.1 hmo
    have hcor := mem_cornerList.1 hcl
    refine ⟨st_append hcor (hopt c hcor).1, fun v hv => ?_⟩
    have hvne : v ≠ [] := by
      intro e; subst e; have := hv.1; simp at this; rw [← this] at hne; simp at hne
    obtain ⟨v', c', rfl, hc', hv'⟩ := st_split hS hv hvne
    have hlen1 := st_length hv'
    have hlen2 := st_length (hopt c' hc').1
    have hmem' : planAux w h (S.erase c') ++ [c'] ∈ options :=
      List.mem_map.2 ⟨c', mem_cornerList.2 hc', rfl⟩
    have hle := List.le_of_mem_argmax hmem' hm
    simp only [score_append] at hle ⊢
    rw [hlen2] at hle
    rw [hlen1]
    have := (hopt c' hc').2 v' hv'
    linarith


theorem score_range (w : ℕ → ℤ) (l : List Box) :
    score w l = ∑ i ∈ Finset.range l.length, w (i + 1) * content ((l[i]?).getD (0, 0)) := by
  rw [score, List.mapIdx_eq_ofFn, List.sum_ofFn,
    ← Fin.sum_univ_eq_sum_range (fun i => w (i + 1) * content ((l[i]?).getD (0, 0)))]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  simp

theorem selectedWeight_val {N : ℕ} (A : Finset (Fin N)) (j : Fin N) :
    selectedWeight A (j.val + 1) = if j ∈ A then 1 else 0 := by
  unfold selectedWeight
  congr 1
  apply propext
  simp only [Finset.mem_image]
  constructor
  · rintro ⟨k, hk, e⟩
    have : k = j := Fin.ext (by omega)
    rwa [← this]
  · intro h; exact ⟨j, h, rfl⟩

theorem score_eq {N : ℕ} (A : Finset (Fin N)) (l : List Box) (hl : l.length = N) :
    score (selectedWeight A) l = ∑ j ∈ A, labelContent l j := by
  rw [score_range, hl, ← Fin.sum_univ_eq_sum_range
    (fun i => selectedWeight A (i + 1) * content ((l[i]?).getD (0, 0)))]
  simp only [selectedWeight_val, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, Finset.univ_inter]
  rfl

end OMA.X_mo_93164

open OMA.S_mo_93164 OMA.X_mo_93164 in
theorem OMA.solution : type_of% @OMA.S_mo_93164.main := by
  intro S hS A w l
  have hpl := plan_spec w S.card S hS rfl
  have hl : StandardTableau S l := hpl.1
  refine ⟨hl, hpl.2, ?_⟩
  intro ρ hρ
  classical
  have hact : ∀ v t, selectedAction ρ A v t =
      ((∑ j ∈ A, labelContent t.val j : ℤ) : ℂ) * v t := by
    intro v t
    simp only [selectedAction]
    rw [LinearMap.sum_apply, Finset.sum_apply]
    rw [Int.cast_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl (fun j _ => hρ j v t)
  have hD : ∀ t : {v : List Box // StandardTableau S v},
      ∑ j ∈ A, labelContent t.val j = score w t.val :=
    fun t => (score_eq A t.val (st_length t.2)).symm
  constructor
  · let t0 : {v : List Box // StandardTableau S v} := ⟨l, hl⟩
    apply Module.End.hasEigenvalue_of_hasEigenvector (x := Pi.single t0 1)
    rw [Module.End.hasEigenvector_iff]
    refine ⟨?_, ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      funext t
      rw [hact, Pi.smul_apply, smul_eq_mul, hD]
      by_cases ht : t = t0
      · subst ht; rfl
      · simp [ht]
    · intro e
      have := congrFun e t0
      simp at this
  · intro z hz
    obtain ⟨v, hv⟩ := hz.exists_hasEigenvector
    rw [Module.End.hasEigenvector_iff, Module.End.mem_eigenspace_iff] at hv
    obtain ⟨t, ht⟩ : ∃ t, v t ≠ 0 := by
      by_contra hcon; push_neg at hcon; exact hv.2 (funext hcon)
    have e := congrFun hv.1 t
    rw [hact, Pi.smul_apply, smul_eq_mul, hD] at e
    have hz' : z = ((score w t.val : ℤ) : ℂ) := (mul_right_cancel₀ ht e).symm
    subst hz'
    refine ⟨by simp, ?_⟩
    have := hpl.2 t.val t.2
    simp only [Complex.intCast_re]
    exact_mod_cast this
