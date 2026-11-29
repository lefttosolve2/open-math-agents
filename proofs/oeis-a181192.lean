import OMAStatements.S_oeis_a181192
import Mathlib

/-!
Proof of Barker's conjectures for A181192.

A filling is read off as the word of column indices of 0, 1, ..., 5n-1. The order conditions say
exactly that, for every prefix, the column counts c_0 >= c_1 >= ... >= c_4 drop by at most one
between neighbours. The drop vector lives in {0,1}^4, so the words are walks in a 16-state
automaton; a(n) is the (0,0) entry of B^n with B = A^5, and B^4 = 24 B^3 - 40 B^2 - 8 B is checked
by `decide +kernel`. The g.f. and the closed form follow from the recurrence.
-/

namespace OMA.A181192Proof
open OMA.S_oeis_a181192

open Classical

section Cnt
variable {L : ℕ}

def P (s : Fin L → Fin 5) (j : Fin 5) (i : ℕ) : Prop := if h : i < L then s ⟨i, h⟩ = j else False

instance (s : Fin L → Fin 5) (j : Fin 5) : DecidablePred (P s j) := fun i => by
  unfold P; infer_instance

def cnt (s : Fin L → Fin 5) (j : Fin 5) (k : ℕ) : ℕ := Nat.count (P s j) k

theorem cnt_succ (s : Fin L → Fin 5) (j : Fin 5) (k : ℕ) :
    cnt s j (k+1) = cnt s j k + if P s j k then 1 else 0 := Nat.count_succ _ _

theorem cnt_mono (s : Fin L → Fin 5) (j : Fin 5) {k k' : ℕ} (h : k ≤ k') : cnt s j k ≤ cnt s j k' :=
  Nat.count_monotone _ h

theorem cnt_at (s : Fin L → Fin 5) (t : Fin L) : cnt s (s t) (t.val+1) = cnt s (s t) t.val + 1 := by
  rw [cnt_succ]; simp [P, t.isLt]

theorem cnt_le_of_ne (s : Fin L → Fin 5) (t : Fin L) (j : Fin 5) (h : s t ≠ j) :
    cnt s j (t.val+1) = cnt s j t.val := by
  rw [cnt_succ]; simp [P, t.isLt, h]

theorem cnt_ge (s : Fin L → Fin 5) (j : Fin 5) (k : ℕ) (hk : L ≤ k) : cnt s j k = cnt s j L := by
  induction k, hk using Nat.le_induction with
  | base => rfl
  | succ k hk ih => rw [cnt_succ, ih]; simp [P, show ¬ k < L by omega]

theorem cnt_sum (s : Fin L → Fin 5) (k : ℕ) (hk : k ≤ L) : ∑ j, cnt s j k = k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    simp only [cnt_succ, Finset.sum_add_distrib, ih (by omega)]
    have : (∑ j : Fin 5, if P s j k then 1 else 0) = 1 := by
      rw [Finset.sum_eq_single (s ⟨k, by omega⟩)]
      · simp [P, show k < L by omega]
      · intro b _ hb; simp [P, show k < L by omega]; exact fun h => hb h.symm
      · simp
    omega

theorem cnt_le (s : Fin L → Fin 5) (j : Fin 5) (k : ℕ) : cnt s j k ≤ cnt s j L + (k - L) := by
  rcases le_total k L with h | h
  · have := cnt_mono s j h; omega
  · rw [cnt_ge s j k h]; omega

end Cnt

variable {n : ℕ}

def Mono (f : Fin n × Fin 5 ≃ Fin (n * 5)) : Prop := ∀ p q, below p q → f p < f q

def Phi (f : Fin n × Fin 5 ≃ Fin (n * 5)) : Fin (n * 5) → Fin 5 := fun t => (f.symm t).2

def Good (s : Fin (n * 5) → Fin 5) : Prop :=
  (∀ k (j : Fin 4), cnt s j.succ k ≤ cnt s j.castSucc k ∧ cnt s j.castSucc k ≤ cnt s j.succ k + 1) ∧
  ∀ j, cnt s j (n * 5) = n

theorem col_mono {f : Fin n × Fin 5 ≃ Fin (n * 5)} (hf : Mono f) (j : Fin 5) :
    ∀ r r' : Fin n, r < r' → f (r, j) < f (r', j) := by
  suffices ∀ d, ∀ r r' : Fin n, r'.val = r.val + d + 1 → f (r, j) < f (r', j) by
    intro r r' h
    exact this (r'.val - r.val - 1) r r' (by have := Fin.lt_def.mp h; omega)
  intro d
  induction d with
  | zero => intro r r' h; exact hf _ _ (Or.inr (Or.inl ⟨by simp; omega, rfl⟩))
  | succ d ih =>
    intro r r' h
    let r'' : Fin n := ⟨r.val + d + 1, by omega⟩
    exact lt_trans (ih r r'' rfl) (hf _ _ (Or.inr (Or.inl ⟨by simp [r'']; omega, rfl⟩)))

theorem cnt_Phi (f : Fin n × Fin 5 ≃ Fin (n * 5)) (j : Fin 5) (k : ℕ) :
    cnt (Phi f) j k = (Finset.univ.filter fun r : Fin n => (f (r, j)).val < k).card := by
  unfold cnt
  rw [Nat.count_eq_card_filter_range]
  symm
  refine Finset.card_bij (fun r _ => (f (r, j)).val) ?_ ?_ ?_
  · intro r hr
    have hr' : (f (r, j)).val < k := (Finset.mem_filter.mp hr).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr', ?_⟩
    simp [P, Phi]
  · intro r1 _ r2 _ h
    have := f.injective (Fin.ext h)
    simpa using this
  · intro i hi
    have hi' := Finset.mem_filter.mp hi
    have hik := Finset.mem_range.mp hi'.1
    have hP := hi'.2
    unfold P at hP
    split_ifs at hP with hiL
    have e : ((f.symm ⟨i, hiL⟩).1, j) = f.symm ⟨i, hiL⟩ := by
      ext
      · rfl
      · simp only; exact congrArg Fin.val hP.symm
    refine ⟨(f.symm ⟨i, hiL⟩).1, ?_, ?_⟩
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [e]; simpa using hik
    · simp [e]

theorem lt_iff {f : Fin n × Fin 5 ≃ Fin (n * 5)} (hf : Mono f) (j : Fin 5) (k : ℕ) (r : Fin n) :
    (f (r, j)).val < k ↔ r.val < cnt (Phi f) j k := by
  rw [cnt_Phi]
  constructor
  · intro h
    have hsub : Finset.Iic r ⊆ Finset.univ.filter fun r : Fin n => (f (r, j)).val < k := by
      intro r' hr'
      simp only [Finset.mem_Iic] at hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rcases hr'.lt_or_eq with h' | h'
      · exact lt_trans (Fin.lt_def.mp (col_mono hf j r' r h')) h
      · rw [h']; exact h
    have := Finset.card_le_card hsub
    rw [Fin.card_Iic] at this; omega
  · intro h
    by_contra hc
    have hsub : (Finset.univ.filter fun r : Fin n => (f (r, j)).val < k) ⊆ Finset.Iio r := by
      intro r' hr'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr'
      simp only [Finset.mem_Iio]
      by_contra hc'
      push Not at hc'
      rcases hc'.lt_or_eq with h' | h'
      · have := Fin.lt_def.mp (col_mono hf j r r' h'); omega
      · rw [← h'] at hr'; exact hc hr'
    have := Finset.card_le_card hsub
    rw [Fin.card_Iio] at this; omega

theorem cnt_Phi_le (f : Fin n × Fin 5 ≃ Fin (n * 5)) (j : Fin 5) (k : ℕ) : cnt (Phi f) j k ≤ n := by
  rw [cnt_Phi]
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem good_Phi {f : Fin n × Fin 5 ≃ Fin (n * 5)} (hf : Mono f) : Good (Phi f) := by
  refine ⟨fun k j => ⟨?_, ?_⟩, fun j => ?_⟩
  · by_cases h0 : cnt (Phi f) j.succ k = 0
    · omega
    · have hle := cnt_Phi_le f j.succ k
      let r : Fin n := ⟨cnt (Phi f) j.succ k - 1, by omega⟩
      have h1 : (f (r, j.succ)).val < k := (lt_iff hf j.succ k r).mpr (by simp [r]; omega)
      have h2 : f (r, j.castSucc) < f (r, j.succ) := hf _ _ (Or.inl ⟨rfl, by simp⟩)
      have h3 := (lt_iff hf j.castSucc k r).mp (lt_trans (Fin.lt_def.mp h2) h1)
      simp [r] at h3; omega
  · by_cases h0 : cnt (Phi f) j.castSucc k ≤ 1
    · omega
    · have hle := cnt_Phi_le f j.castSucc k
      let r : Fin n := ⟨cnt (Phi f) j.castSucc k - 1, by omega⟩
      let r2 : Fin n := ⟨cnt (Phi f) j.castSucc k - 2, by omega⟩
      have h1 : (f (r, j.castSucc)).val < k := (lt_iff hf j.castSucc k r).mpr (by simp [r]; omega)
      have h2 : f (r2, j.succ) < f (r, j.castSucc) :=
        hf _ _ (Or.inr (Or.inr (Or.inr ⟨by simp [r, r2]; omega, by simp⟩)))
      have h3 := (lt_iff hf j.succ k r2).mp (lt_trans (Fin.lt_def.mp h2) h1)
      simp [r2] at h3; omega
  · rw [cnt_Phi]
    rw [Finset.filter_true_of_mem (fun r _ => (f (r, j)).isLt)]
    simp


theorem cnt_lt_n {s : Fin (n * 5) → Fin 5} (hs : Good s) (t : Fin (n * 5)) :
    cnt s (s t) t.val < n := by
  have h1 := cnt_at s t
  have h2 := cnt_mono s (s t) (show t.val + 1 ≤ n * 5 by omega)
  rw [hs.2] at h2; omega

def g (s : Fin (n * 5) → Fin 5) (hs : Good s) (t : Fin (n * 5)) : Fin n × Fin 5 :=
  (⟨cnt s (s t) t.val, cnt_lt_n hs t⟩, s t)

theorem g_inj {s : Fin (n * 5) → Fin 5} (hs : Good s) : Function.Injective (g s hs) := by
  have key : ∀ t t' : Fin (n * 5), t < t' → g s hs t ≠ g s hs t' := by
    intro t t' h he
    simp only [g, Prod.mk.injEq, Fin.mk.injEq] at he
    obtain ⟨h1, h2⟩ := he
    have := cnt_at s t
    have hm := cnt_mono s (s t) (show t.val + 1 ≤ t'.val from h)
    rw [h2] at this hm h1
    omega
  intro t t' he
  rcases lt_trichotomy t t' with h | h | h
  · exact absurd he (key t t' h)
  · exact h
  · exact absurd he.symm (key t' t h)

theorem g_bij {s : Fin (n * 5) → Fin 5} (hs : Good s) : Function.Bijective (g s hs) :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨g_inj hs, by simp⟩

noncomputable def Psi (s : Fin (n * 5) → Fin 5) (hs : Good s) : Fin n × Fin 5 ≃ Fin (n * 5) :=
  (Equiv.ofBijective _ (g_bij hs)).symm

theorem fin4_of {a b : Fin 5} (h : b.val = a.val + 1) : ∃ jj : Fin 4, jj.castSucc = a ∧ jj.succ = b :=
  ⟨⟨a.val, by omega⟩, Fin.ext rfl, Fin.ext (by simp; omega)⟩

theorem mono_Psi {s : Fin (n * 5) → Fin 5} (hs : Good s) : Mono (Psi s hs) := by
  intro p q hpq
  set tp := Psi s hs p with htp
  set tq := Psi s hs q with htq
  have gp : g s hs tp = p := by rw [htp, Psi]; exact Equiv.ofBijective_apply_symm_apply _ _ p
  have gq : g s hs tq = q := by rw [htq, Psi]; exact Equiv.ofBijective_apply_symm_apply _ _ q
  have sp : s tp = p.2 := by rw [← gp]; rfl
  have sq : s tq = q.2 := by rw [← gq]; rfl
  have cp : cnt s p.2 tp.val = p.1.val := by
    have := congrArg (fun x => x.1.val) gp; simp only [g] at this; rw [← sp]; exact this
  have cq : cnt s q.2 tq.val = q.1.val := by
    have := congrArg (fun x => x.1.val) gq; simp only [g] at this; rw [← sq]; exact this
  by_contra hc
  push Not at hc
  have hne : tq ≠ tp := by
    intro he
    have : q = p := by rw [← gq, ← gp, he]
    subst this
    rcases hpq with h | h | h | h <;> omega
  have hlt : tq.val + 1 ≤ tp.val := by
    have := lt_of_le_of_ne hc hne; exact this
  have aq := cnt_at s tq
  rw [sq, cq] at aq
  have mono_p := cnt_mono s p.2 hlt
  rw [cp] at mono_p
  rcases hpq with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨jj, ha, hb⟩ := fin4_of h2
    have := (hs.1 (tq.val + 1) jj).1
    rw [ha, hb] at this; omega
  · have : q.2 = p.2 := Fin.ext h2
    rw [this] at aq; omega
  · obtain ⟨jj, ha, hb⟩ := fin4_of h2
    have := (hs.1 (tq.val + 1) jj).1
    rw [ha, hb] at this; omega
  · obtain ⟨jj, ha, hb⟩ := fin4_of h2
    have := (hs.1 (tq.val + 1) jj).2
    rw [ha, hb] at this; omega

theorem cnt_Phi_self {f : Fin n × Fin 5 ≃ Fin (n * 5)} (hf : Mono f) (p : Fin n × Fin 5) :
    cnt (Phi f) p.2 (f p).val = p.1.val := by
  apply le_antisymm
  · by_contra h
    push Not at h
    have := (lt_iff hf p.2 (f p).val p.1).mpr h
    exact lt_irrefl _ this
  · by_cases h0 : p.1.val = 0
    · omega
    · let r : Fin n := ⟨p.1.val - 1, by omega⟩
      have hr : f (r, p.2) < f p := col_mono hf p.2 r p.1 (Fin.lt_def.mpr (by simp [r]; omega))
      have := (lt_iff hf p.2 (f p).val r).mp hr
      simp [r] at this; omega

noncomputable def E : {f : Fin n × Fin 5 ≃ Fin (n * 5) // Mono f} ≃ {s : Fin (n * 5) → Fin 5 // Good s} where
  toFun f := ⟨Phi f.1, good_Phi f.2⟩
  invFun s := ⟨Psi s.1 s.2, mono_Psi s.2⟩
  left_inv f := by
    obtain ⟨f, hf⟩ := f
    apply Subtype.ext
    simp only
    ext p
    have hg : g (Phi f) (good_Phi hf) (f p) = p := by
      have h2 : Phi f (f p) = p.2 := by simp [Phi]
      simp only [g]
      ext
      · simp only; rw [h2]; exact cnt_Phi_self hf p
      · exact congrArg Fin.val h2
    simp only [Psi]
    conv_lhs => rw [← hg]
    rw [Equiv.ofBijective_symm_apply_apply]
  right_inv s := by
    obtain ⟨s, hs⟩ := s
    apply Subtype.ext
    funext t
    simp [Phi, Psi, g]

def encc (c : Fin 5 → ℕ) : ℕ := (c 0 - c 1) + 2 * (c 1 - c 2) + 4 * (c 2 - c 3) + 8 * (c 3 - c 4)

def validc (c : Fin 5 → ℕ) : Prop := ∀ jj : Fin 4, c jj.succ ≤ c jj.castSucc ∧ c jj.castSucc ≤ c jj.succ + 1

theorem validc_iff (c : Fin 5 → ℕ) : validc c ↔
    (c 1 ≤ c 0 ∧ c 0 ≤ c 1 + 1) ∧ (c 2 ≤ c 1 ∧ c 1 ≤ c 2 + 1) ∧
    (c 3 ≤ c 2 ∧ c 2 ≤ c 3 + 1) ∧ (c 4 ≤ c 3 ∧ c 3 ≤ c 4 + 1) := by
  constructor
  · intro h; exact ⟨h 0, h 1, h 2, h 3⟩
  · rintro ⟨h0, h1, h2, h3⟩ jj
    fin_cases jj
    · exact h0
    · exact h1
    · exact h2
    · exact h3

def stepN (v : ℕ) (x : Fin 5) : Option ℕ :=
  if v < 16 then
    if x.val = 0 then (if v % 2 = 0 then some (v + 1) else none)
    else if x.val = 4 then (if v / 8 % 2 = 1 then some (v - 8) else none)
    else if v / 2 ^ (x.val - 1) % 2 = 1 ∧ v / 2 ^ x.val % 2 = 0 then
      some (v - 2 ^ (x.val - 1) + 2 ^ x.val) else none
  else none

set_option maxHeartbeats 8000000 in
theorem loc (c : Fin 5 → ℕ) (hc : validc c) (x : Fin 5) :
    (validc (fun j => c j + if x = j then 1 else 0) ↔ (stepN (encc c) x).isSome) ∧
    ∀ w, stepN (encc c) x = some w → encc (fun j => c j + if x = j then 1 else 0) = w := by
  rw [validc_iff] at hc
  rw [validc_iff]
  have hv : encc c = (c 0 - c 1) + 2 * (c 1 - c 2) + 4 * (c 2 - c 3) + 8 * (c 3 - c 4) := rfl
  have b0 : c 0 - c 1 = 0 ∨ c 0 - c 1 = 1 := by omega
  have b1 : c 1 - c 2 = 0 ∨ c 1 - c 2 = 1 := by omega
  have b2 : c 2 - c 3 = 0 ∨ c 2 - c 3 = 1 := by omega
  have b3 : c 3 - c 4 = 0 ∨ c 3 - c 4 = 1 := by omega
  rcases b0 with b0 | b0 <;> rcases b1 with b1 | b1 <;> rcases b2 with b2 | b2 <;>
    rcases b3 with b3 | b3 <;> rw [hv, b0, b1, b2, b3] <;> fin_cases x <;>
    simp [stepN, encc] <;> omega


/-! ## Words and the drop-vector automaton -/

section Words
variable {L : ℕ}

def V (s : Fin L → Fin 5) : Prop := ∀ k, validc (fun j => cnt s j k)

def code (s : Fin L → Fin 5) (k : ℕ) : ℕ := encc (fun j => cnt s j k)

theorem V_iff (s : Fin L → Fin 5) : V s ↔ ∀ k ≤ L, validc (fun j => cnt s j k) := by
  constructor
  · intro h k _; exact h k
  · intro h k
    rcases le_total k L with hk | hk
    · exact h k hk
    · have : (fun j => cnt s j k) = (fun j => cnt s j L) := funext fun j => cnt_ge s j k hk
      rw [this]; exact h L le_rfl

theorem P_snoc (s : Fin L → Fin 5) (x j : Fin 5) (i : ℕ) :
    P (Fin.snoc s x : Fin (L+1) → Fin 5) j i ↔ (i < L ∧ P s j i) ∨ (i = L ∧ x = j) := by
  unfold P
  by_cases h : i < L
  · have h' : i < L + 1 := by omega
    simp only [h, h', dif_pos, true_and, show i ≠ L by omega, false_and, or_false]
    have : (⟨i, h'⟩ : Fin (L+1)) = Fin.castSucc ⟨i, h⟩ := rfl
    rw [this, Fin.snoc_castSucc]
  · by_cases h2 : i = L
    · subst h2
      simp only [h, show i < i + 1 by omega, dif_pos, false_and, true_and, false_or, dif_neg,
        not_false_eq_true]
      have : (⟨i, show i < i + 1 by omega⟩ : Fin (i+1)) = Fin.last i := rfl
      rw [this, Fin.snoc_last]
    · simp [h, h2, show ¬ i < L + 1 by omega]

theorem cnt_snoc_le (s : Fin L → Fin 5) (x j : Fin 5) (k : ℕ) (hk : k ≤ L) :
    cnt (Fin.snoc s x : Fin (L+1) → Fin 5) j k = cnt s j k := by
  induction k with
  | zero => simp [cnt]
  | succ k ih =>
    rw [cnt_succ, cnt_succ, ih (by omega)]
    congr 1
    have := P_snoc s x j k
    by_cases h1 : P s j k
    · rw [if_pos h1, if_pos (this.mpr (Or.inl ⟨by omega, h1⟩))]
    · rw [if_neg h1, if_neg]
      intro h; rcases this.mp h with h | h
      · exact h1 h.2
      · omega

theorem cnt_snoc_last (s : Fin L → Fin 5) (x j : Fin 5) :
    cnt (Fin.snoc s x : Fin (L+1) → Fin 5) j (L+1) = cnt s j L + if x = j then 1 else 0 := by
  rw [cnt_succ, cnt_snoc_le s x j L le_rfl]
  congr 1
  have := P_snoc s x j L
  by_cases hx : x = j
  · rw [if_pos hx, if_pos (this.mpr (Or.inr ⟨rfl, hx⟩))]
  · rw [if_neg hx, if_neg]
    intro h; rcases this.mp h with h | h
    · omega
    · exact hx h.2

theorem V_snoc (s : Fin L → Fin 5) (x : Fin 5) :
    V (Fin.snoc s x : Fin (L+1) → Fin 5) ↔
      V s ∧ validc (fun j => cnt s j L + if x = j then 1 else 0) := by
  rw [V_iff, V_iff]
  constructor
  · intro h
    refine ⟨fun k hk => ?_, ?_⟩
    · have := h k (by omega)
      have e : (fun j => cnt (Fin.snoc s x : Fin (L+1) → Fin 5) j k) = (fun j => cnt s j k) :=
        funext fun j => cnt_snoc_le s x j k hk
      rwa [e] at this
    · have := h (L+1) le_rfl
      have e : (fun j => cnt (Fin.snoc s x : Fin (L+1) → Fin 5) j (L+1)) =
          (fun j => cnt s j L + if x = j then 1 else 0) := funext fun j => cnt_snoc_last s x j
      rwa [e] at this
  · rintro ⟨h1, h2⟩ k hk
    rcases Nat.lt_or_eq_of_le hk with hk | hk
    · have e : (fun j => cnt (Fin.snoc s x : Fin (L+1) → Fin 5) j k) = (fun j => cnt s j k) :=
        funext fun j => cnt_snoc_le s x j k (by omega)
      rw [e]; exact h1 k (by omega)
    · subst hk
      have e : (fun j => cnt (Fin.snoc s x : Fin (L+1) → Fin 5) j (L+1)) =
          (fun j => cnt s j L + if x = j then 1 else 0) := funext fun j => cnt_snoc_last s x j
      rw [e]; exact h2

theorem code_snoc (s : Fin L → Fin 5) (x : Fin 5) :
    code (Fin.snoc s x : Fin (L+1) → Fin 5) (L+1) = encc (fun j => cnt s j L + if x = j then 1 else 0) := by
  unfold code
  congr 1
  exact funext fun j => cnt_snoc_last s x j

theorem encc_lt (c : Fin 5 → ℕ) (hc : validc c) : encc c < 16 := by
  rw [validc_iff] at hc; unfold encc; omega

theorem key_snoc (s : Fin L → Fin 5) (x : Fin 5) (w : ℕ) :
    (V (Fin.snoc s x : Fin (L+1) → Fin 5) ∧ code (Fin.snoc s x : Fin (L+1) → Fin 5) (L+1) = w) ↔
      (V s ∧ stepN (code s L) x = some w) := by
  rw [V_snoc, code_snoc]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨h1, ?_⟩
    have hl := loc _ (h1 L) x
    obtain ⟨w', hw'⟩ := Option.isSome_iff_exists.mp (hl.1.mp h2)
    unfold code; rw [hw', ← hl.2 w' hw', h3]
  · rintro ⟨h1, h2⟩
    have hl := loc _ (h1 L) x
    unfold code at h2
    exact ⟨⟨h1, hl.1.mpr (by rw [h2]; rfl)⟩, hl.2 w h2⟩

def Am : Matrix (Fin 16) (Fin 16) ℤ := Matrix.of fun v w =>
  ∑ x : Fin 5, if stepN v.val x = some w.val then 1 else 0

noncomputable def Tc (L : ℕ) (w : ℕ) : ℤ :=
  ∑ s : Fin L → Fin 5, if V s ∧ code s L = w then 1 else 0

theorem cnt_fin0 (s : Fin 0 → Fin 5) (j : Fin 5) (k : ℕ) : cnt s j k = 0 := by
  induction k with
  | zero => simp [cnt]
  | succ k ih => rw [cnt_succ, ih]; simp [P]

theorem Tc_zero (w : Fin 16) : Tc 0 w.val = (1 : Matrix (Fin 16) (Fin 16) ℤ) 0 w := by
  unfold Tc
  have hV : ∀ s : Fin 0 → Fin 5, V s := by
    intro s k jj; simp [cnt_fin0]
  have hc : ∀ s : Fin 0 → Fin 5, code s 0 = 0 := by intro s; simp [code, encc, cnt_fin0]
  rw [Fintype.sum_unique]
  simp only [hV, hc, true_and, Matrix.one_apply]
  by_cases hw : w = 0
  · subst hw; simp
  · have : (0 : ℕ) ≠ w.val := by intro h; exact hw (Fin.ext h.symm)
    simp [this, Ne.symm hw]

theorem Tc_succ (L : ℕ) (w : ℕ) :
    Tc (L+1) w = ∑ v : Fin 16, Tc L v.val * ∑ x : Fin 5, if stepN v.val x = some w then 1 else 0 := by
  unfold Tc
  rw [← (Fin.snocEquiv (fun _ : Fin (L+1) => Fin 5)).sum_comp, Fintype.sum_prod_type]
  have e1 : ∀ x : Fin 5, ∀ s : Fin L → Fin 5,
      (if V ((Fin.snocEquiv (fun _ : Fin (L+1) => Fin 5)) (x, s)) ∧
        code ((Fin.snocEquiv (fun _ : Fin (L+1) => Fin 5)) (x, s)) (L+1) = w then (1:ℤ) else 0) =
      ∑ v : Fin 16, (if V s ∧ code s L = v.val then (1:ℤ) else 0) *
        (if stepN v.val x = some w then (1:ℤ) else 0) := by
    intro x s
    have hk := key_snoc s x w
    have hap : (Fin.snocEquiv (fun _ : Fin (L+1) => Fin 5)) (x, s) = (Fin.snoc s x : Fin (L+1) → Fin 5) := rfl
    rw [hap]
    by_cases hV : V s
    · have hlt : code s L < 16 := encc_lt _ (hV L)
      rw [Finset.sum_eq_single ⟨code s L, hlt⟩]
      · simp only [hk, hV, true_and, if_true, one_mul]
      · intro b _ hb
        have : ¬ (code s L = b.val) := fun h => hb (Fin.ext h.symm)
        simp [this]
      · simp
    · simp [hk, hV]
  simp_rw [e1]
  simp only [Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  conv_lhs => arg 2; ext s; rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_comm]

theorem Tc_eq (L : ℕ) (w : Fin 16) : Tc L w.val = (Am ^ L) 0 w := by
  induction L generalizing w with
  | zero => rw [pow_zero]; exact Tc_zero w
  | succ L ih =>
    rw [Tc_succ, pow_succ, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih v]
    simp [Am]

end Words

/-! ## From matrices to words -/

theorem good_iff (s : Fin (n * 5) → Fin 5) : Good s ↔ V s ∧ code s (n * 5) = 0 := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    simp [code, encc, h2]
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have hv := h1 (n * 5)
    rw [validc_iff] at hv
    have hsum := cnt_sum s (n * 5) le_rfl
    rw [Fin.sum_univ_five] at hsum
    simp only [code, encc] at h2
    intro j
    fin_cases j <;> simp <;> omega

theorem card_eq (n : ℕ) :
    (Fintype.card {f : Fin n × Fin 5 ≃ Fin (n * 5) // ∀ p q, below p q → f p < f q} : ℤ) =
      ((Am ^ 5) ^ n) 0 0 := by
  have h1 : Fintype.card {f : Fin n × Fin 5 ≃ Fin (n * 5) // ∀ p q, below p q → f p < f q} =
      Fintype.card {s : Fin (n * 5) → Fin 5 // Good s} := Fintype.card_congr E
  rw [h1, Fintype.card_congr (Equiv.subtypeEquivRight good_iff)]
  rw [← pow_mul, mul_comm 5 n]
  have := Tc_eq (n * 5) 0
  simp only [Fin.val_zero] at this
  rw [← this, Tc, Fintype.card_subtype]
  simp [Finset.sum_boole]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem cayley : (Am ^ 5) ^ 4 = 24 • (Am ^ 5) ^ 3 - 40 • (Am ^ 5) ^ 2 - 8 • (Am ^ 5) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem vals : ((Am ^ 5) ^ 1) 0 0 = 1 ∧ ((Am ^ 5) ^ 2) 0 0 = 14 ∧ ((Am ^ 5) ^ 3) 0 0 = 290 := by
  decide +kernel


noncomputable def b (n : ℕ) : ℤ := ((Am ^ 5) ^ n) 0 0

theorem a_eq (n : ℕ) : (a n : ℤ) = b n := by
  unfold a b; exact card_eq n

theorem b_rec (m : ℕ) : b (m + 4) = 24 * b (m + 3) - 40 * b (m + 2) - 8 * b (m + 1) := by
  unfold b
  have : (Am ^ 5) ^ (m + 4) = 24 • (Am ^ 5) ^ (m + 3) - 40 • (Am ^ 5) ^ (m + 2) - 8 • (Am ^ 5) ^ (m + 1) := by
    rw [pow_add _ m 4, cayley, pow_add _ m 3, pow_add _ m 2, pow_add _ m 1]
    simp only [mul_sub, mul_smul_comm, pow_one]
  rw [this, Matrix.sub_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.smul_apply]
  simp only [nsmul_eq_mul]
  push_cast; ring

theorem a_rec (m : ℕ) : (a (m + 4) : ℤ) = 24 * a (m + 3) - 40 * a (m + 2) - 8 * a (m + 1) := by
  rw [a_eq, a_eq, a_eq, a_eq, b_rec]

theorem a_vals : a 1 = 1 ∧ a 2 = 14 ∧ a 3 = 290 := by
  obtain ⟨h1, h2, h3⟩ := vals
  have e1 := a_eq 1; have e2 := a_eq 2; have e3 := a_eq 3
  unfold b at e1 e2 e3
  refine ⟨?_, ?_, ?_⟩ <;> omega

open PowerSeries in
theorem gf_test (S : PowerSeries ℚ) :
    S * ((1 - 2 * X) * (1 - 22 * X - 4 * X ^ 2)) =
      C (1:ℚ) * S + C (-24:ℚ) * (S * X^1) + C (40:ℚ) * (S * X^2) + C (8:ℚ) * (S * X^3) := by
  simp only [map_neg, map_one, map_ofNat]
  ring

open PowerSeries in
theorem num_test :
    (X * (1 - 10 * X - 6 * X ^ 2) : PowerSeries ℚ) =
      C (1:ℚ) * X^1 + C (-10:ℚ) * X^2 + C (-6:ℚ) * X^3 := by
  simp only [map_neg, map_one, map_ofNat]
  ring

open PowerSeries in
theorem barker_gf :
    (PowerSeries.mk fun n => if n = 0 then (0 : ℚ) else (a n : ℚ)) *
        ((1 - 2 * X) * (1 - 22 * X - 4 * X ^ 2)) =
      X * (1 - 10 * X - 6 * X ^ 2) := by
  obtain ⟨h1, h2, h3⟩ := a_vals
  rw [gf_test, num_test]
  ext k
  simp only [map_add, coeff_C_mul, coeff_mul_X_pow', coeff_mk, coeff_C_mul_X_pow]
  by_cases hk : k < 4
  · interval_cases k <;> simp [h1, h2, h3] <;> norm_num
  · push Not at hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
    have hr := congrArg (Int.cast : ℤ → ℚ) (a_rec m)
    push_cast at hr
    simp only [coeff_C, show m + 4 - 1 = m + 3 by omega, show m + 4 - 2 = m + 2 by omega,
      show m + 4 - 3 = m + 1 by omega, (by omega : 1 ≤ m + 4), (by omega : 2 ≤ m + 4),
      (by omega : 3 ≤ m + 4), (by omega : ¬ m + 4 = 0), (by omega : ¬ m + 3 = 0),
      (by omega : ¬ m + 2 = 0), (by omega : ¬ m + 1 = 0), (by omega : ¬ m + 4 = 1),
      (by omega : ¬ m + 4 = 2), (by omega : ¬ m + 4 = 3), if_true, if_false]
    simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, if_false]
    linarith

/-! ## Closed form -/

noncomputable def r (n : ℕ) : ℝ := (2 : ℝ) ^ ((n : ℤ) - 2) +
  ((11 - 5 * Real.sqrt 5) ^ n * (2 + Real.sqrt 5) + (-2 + Real.sqrt 5) * (11 + 5 * Real.sqrt 5) ^ n) /
    (4 * Real.sqrt 5)

theorem two_zpow (n : ℕ) : (2 : ℝ) ^ ((n : ℤ) - 2) = 2 ^ n / 4 := by
  rw [zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0), zpow_natCast]; norm_num

theorem r_rec (m : ℕ) : r (m + 4) = 24 * r (m + 3) - 40 * r (m + 2) - 8 * r (m + 1) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  unfold r
  simp only [two_zpow]
  push_cast
  field_simp
  ring_nf
  have h3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h4 : Real.sqrt 5 ^ 4 = 25 := by rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, h5]; norm_num
  have h6 : Real.sqrt 5 ^ 5 = 25 * Real.sqrt 5 := by rw [pow_succ, h4]
  simp only [h5, h3, h4, h6]
  ring

theorem r_vals : r 1 = 1 ∧ r 2 = 14 ∧ r 3 = 290 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have hs : Real.sqrt 5 ≠ 0 := by positivity
  have h3 : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by rw [pow_succ, h5]
  have h4 : Real.sqrt 5 ^ 4 = 25 := by rw [show Real.sqrt 5 ^ 4 = (Real.sqrt 5 ^ 2) ^ 2 by ring, h5]; norm_num
  refine ⟨?_, ?_, ?_⟩ <;> unfold r <;> simp only [two_zpow] <;> field_simp <;> ring_nf <;>
    simp only [h5, h3, h4] <;> ring

theorem closed (n : ℕ) (hn : 1 ≤ n) : (a n : ℝ) = r n := by
  have main : ∀ m, (a (m+1) : ℝ) = r (m+1) ∧ (a (m+2) : ℝ) = r (m+2) ∧ (a (m+3) : ℝ) = r (m+3) := by
    intro m
    induction m with
    | zero =>
      obtain ⟨h1, h2, h3⟩ := a_vals
      obtain ⟨r1, r2, r3⟩ := r_vals
      refine ⟨?_, ?_, ?_⟩ <;> simp [h1, h2, h3, r1, r2, r3]
    | succ m ih =>
      obtain ⟨i1, i2, i3⟩ := ih
      refine ⟨i2, i3, ?_⟩
      have hr := congrArg (Int.cast : ℤ → ℝ) (a_rec m)
      push_cast at hr
      rw [show m + 1 + 3 = m + 4 by omega, hr, r_rec, i1, i2, i3]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  exact (main m).1

end OMA.A181192Proof

open OMA.A181192Proof in
theorem OMA.solution : type_of% @OMA.S_oeis_a181192.main :=
  ⟨barker_gf, fun n hn => closed n hn⟩
