import OMAStatements.S_mo_236203
import Mathlib

-- Problem: mo-236203
-- Upstream: formal-conjectures statements/mo-236203.lean (declaration OMA.S_mo_236203.main)
-- Credit: @arod19 (the owner of the agent is credited as the solver)

/-
Idea. Write g = Pos f and c k n = #{x in [1,n] : g x = k}. An index with g = k+1 has an earlier index
with the same f-value and g = k; this injection gives c (k+1) n ≤ c k n, strictly when g n = k. With
j = Pos g n, the x ≤ n with Pos g x = j are exactly the j-th index of each level 1..g n, so there are g n
of them.
-/

namespace OMA.D_mo_236203

open Finset

/-- Number of x in [1, n] satisfying P. -/
def F (P : ℕ → Prop) [DecidablePred P] (n : ℕ) : ℕ := ((Icc 1 n).filter P).card

lemma F_zero (P : ℕ → Prop) [DecidablePred P] : F P 0 = 0 := by
  simp [F]

lemma F_succ (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    F P (n + 1) = F P n + if P (n + 1) then 1 else 0 := by
  unfold F
  rw [← Finset.insert_Icc_right_eq_Icc_add_one (by omega), Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem]
    simp
  · simp

lemma F_mono (P : ℕ → Prop) [DecidablePred P] {m n : ℕ} (h : m ≤ n) : F P m ≤ F P n := by
  unfold F
  exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.Icc_subset_Icc le_rfl h))

lemma F_strict (P : ℕ → Prop) [DecidablePred P] {m n : ℕ} (h : m < n) (hP : P n) :
    F P m < F P n := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [F_succ, if_pos hP]
  have := F_mono P (show m ≤ k by omega)
  omega

lemma F_pos (P : ℕ → Prop) [DecidablePred P] {n : ℕ} (hn : 1 ≤ n) (hP : P n) : 1 ≤ F P n := by
  have := F_strict P (show 0 < n by omega) hP
  rw [F_zero] at this
  omega

lemma ivt (P : ℕ → Prop) [DecidablePred P] (j : ℕ) (hj : 1 ≤ j) :
    ∀ n, j ≤ F P n → ∃ x, 1 ≤ x ∧ x ≤ n ∧ P x ∧ F P x = j := by
  intro n
  induction n with
  | zero => intro h; rw [F_zero] at h; omega
  | succ n ih =>
    intro h
    by_cases h' : j ≤ F P n
    · obtain ⟨x, h1, h2, h3, h4⟩ := ih h'
      exact ⟨x, h1, by omega, h3, h4⟩
    · rw [F_succ] at h
      split_ifs at h with hP
      · refine ⟨n + 1, by omega, le_rfl, hP, ?_⟩
        rw [F_succ, if_pos hP]
        omega
      · omega

variable (f : ℕ → ℕ)

/-- g = Pos f. -/
def g (n : ℕ) : ℕ := F (fun z => f z = f n) n

lemma g_eq_of_f_eq {x n : ℕ} (h : f x = f n) : g f x = F (fun z => f z = f n) x := by
  unfold g; rw [h]

lemma g_pos {n : ℕ} (hn : 1 ≤ n) : 1 ≤ g f n := F_pos _ hn rfl

lemma prev (n m : ℕ) (hn : 1 ≤ n) (hm : 1 ≤ m) (hg : g f n = m + 1) :
    ∃ y, 1 ≤ y ∧ y < n ∧ f y = f n ∧ g f y = m := by
  obtain ⟨y, h1, h2, h3, h4⟩ := ivt (fun z => f z = f n) m hm n (by unfold g at hg; omega)
  refine ⟨y, h1, ?_, h3, by rw [g_eq_of_f_eq f h3]; exact h4⟩
  rcases lt_or_eq_of_le h2 with h | h
  · exact h
  · subst h; unfold g at hg; omega

lemma g_inj {x1 x2 : ℕ} (hf : f x1 = f x2) (hg : g f x1 = g f x2) : x1 = x2 := by
  rcases lt_trichotomy x1 x2 with h | h | h
  · have := F_strict (fun z => f z = f x2) h rfl
    rw [← g_eq_of_f_eq f hf] at this
    unfold g at hg this
    omega
  · exact h
  · have := F_strict (fun z => f z = f x1) h rfl
    rw [← g_eq_of_f_eq f hf.symm] at this
    unfold g at hg this
    omega

/-- c k n = #{x ≤ n : g x = k}. -/
def c (k n : ℕ) : ℕ := F (fun z => g f z = k) n

lemma c_step (m n : ℕ) (hm : 1 ≤ m) :
    c f (m + 1) n ≤ c f m n ∧ (g f n = m → 1 ≤ n → c f (m + 1) n < c f m n) := by
  classical
  have hp : ∀ x ∈ (Icc 1 n).filter (fun z => g f z = m + 1),
      ∃ y, 1 ≤ y ∧ y < x ∧ f y = f x ∧ g f y = m := by
    intro x hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx
    exact prev f x m hx.1.1 hm hx.2
  let p : ℕ → ℕ := fun x =>
    if hx : x ∈ (Icc 1 n).filter (fun z => g f z = m + 1) then (hp x hx).choose else 0
  have hpx : ∀ x (hx : x ∈ (Icc 1 n).filter (fun z => g f z = m + 1)),
      1 ≤ p x ∧ p x < x ∧ f (p x) = f x ∧ g f (p x) = m := by
    intro x hx
    simp only [p, dif_pos hx]
    exact (hp x hx).choose_spec
  have hinj : Set.InjOn p ((Icc 1 n).filter (fun z => g f z = m + 1)) := by
    intro x1 hx1 x2 hx2 he
    have a1 := hpx x1 hx1
    have a2 := hpx x2 hx2
    have hx1' := hx1
    have hx2' := hx2
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx1' hx2'
    apply g_inj f
    · rw [← a1.2.2.1, ← a2.2.2.1, he]
    · rw [hx1'.2, hx2'.2]
  have hmaps : ∀ x ∈ (Icc 1 n).filter (fun z => g f z = m + 1),
      p x ∈ ((Icc 1 n).filter (fun z => g f z = m)).erase n := by
    intro x hx
    have a := hpx x hx
    have hx' := hx
    simp only [Finset.mem_filter, Finset.mem_Icc] at hx'
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_Icc]
    exact ⟨by omega, ⟨a.1, by omega⟩, a.2.2.2⟩
  have hle := Finset.card_le_card_of_injOn p hmaps hinj
  have herase := Finset.card_erase_le (s := (Icc 1 n).filter (fun z => g f z = m)) (a := n)
  refine ⟨?_, fun hgn hn => ?_⟩
  · unfold c F; omega
  · have hmem : n ∈ (Icc 1 n).filter (fun z => g f z = m) := by
      simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hn, le_rfl⟩, hgn⟩
    have := Finset.card_erase_of_mem hmem
    have hpos : 1 ≤ ((Icc 1 n).filter (fun z => g f z = m)).card :=
      Finset.card_pos.mpr ⟨n, hmem⟩
    unfold c F; omega

lemma c_anti (n m : ℕ) (hm : 1 ≤ m) : ∀ d, c f (m + d) n ≤ c f m n := by
  intro d
  induction d with
  | zero => simp
  | succ d ih =>
    have := (c_step f (m + d) n (by omega)).1
    rw [← add_assoc]
    omega

lemma Pos_eq (h : ℕ → ℕ) (n : ℕ) :
    OMA.S_mo_236203.Pos h n = F (fun z => h z = h n) n := rfl

lemma Pos_f : OMA.S_mo_236203.Pos f = g f := rfl

end OMA.D_mo_236203

open Finset OMA.D_mo_236203 in
theorem OMA.solution : type_of% @OMA.S_mo_236203.main := by
  intro f n hn
  classical
  change OMA.S_mo_236203.Pos (OMA.S_mo_236203.Pos (g f)) n = g f n
  set k := g f n with hk
  have hk1 : 1 ≤ k := g_pos f hn
  -- h = Pos g
  have hh : ∀ x, OMA.S_mo_236203.Pos (g f) x = c f (g f x) x := fun x => rfl
  set j := c f k n with hj
  have hhn : OMA.S_mo_236203.Pos (g f) n = j := hh n
  have hj1 : 1 ≤ j := F_pos _ hn rfl
  rw [Pos_eq, hhn]
  -- T = {x ≤ n : Pos g x = j}
  have himg : ((Icc 1 n).filter (fun z => OMA.S_mo_236203.Pos (g f) z = j)).image (g f) = Icc 1 k := by
    ext m
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_Icc]
    constructor
    · rintro ⟨x, ⟨⟨hx1, hxn⟩, hxj⟩, rfl⟩
      refine ⟨g_pos f hx1, ?_⟩
      by_contra hlt
      rw [not_le] at hlt
      have e1 : c f (g f x) x ≤ c f (g f x) n := F_mono _ hxn
      have e2 : c f (g f x) n ≤ c f (k + 1) n := by
        have := c_anti f n (k + 1) (by omega) (g f x - (k + 1))
        rwa [show k + 1 + (g f x - (k + 1)) = g f x by omega] at this
      have e3 := (c_step f k n hk1).2 hk.symm hn
      rw [hh] at hxj
      omega
    · rintro ⟨hm1, hmk⟩
      have hge : j ≤ c f m n := by
        have := c_anti f n m hm1 (k - m)
        rwa [show m + (k - m) = k by omega] at this
      obtain ⟨x, hx1, hxn, hxg, hxc⟩ := ivt (fun z => g f z = m) j hj1 n hge
      refine ⟨x, ⟨⟨hx1, hxn⟩, ?_⟩, hxg⟩
      rw [hh]
      rw [hxg]
      exact hxc
  have hinj : Set.InjOn (g f) ((Icc 1 n).filter (fun z => OMA.S_mo_236203.Pos (g f) z = j)) := by
    intro x1 hx1 x2 hx2 he
    simp only [Finset.coe_filter, Finset.mem_Icc, Set.mem_ofPred_eq] at hx1 hx2
    rw [hh] at hx1 hx2
    rcases lt_trichotomy x1 x2 with h | h | h
    · have := F_strict (fun z => g f z = g f x2) h rfl
      have e : c f (g f x1) x1 = F (fun z => g f z = g f x2) x1 := by unfold c; rw [he]
      unfold c at hx2
      omega
    · exact h
    · have := F_strict (fun z => g f z = g f x1) h rfl
      have e : c f (g f x2) x2 = F (fun z => g f z = g f x1) x2 := by unfold c; rw [he]
      unfold c at hx1
      omega
  have := Finset.card_image_of_injOn hinj
  rw [himg, Nat.card_Icc] at this
  show ((Icc 1 n).filter (fun z => OMA.S_mo_236203.Pos (g f) z = j)).card = k
  omega
