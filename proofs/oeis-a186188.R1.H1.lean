import OMAReductions.R_oeis_a186188_R1

open OMA.S_oeis_a186188

namespace OMA.Sol186188

def st (n : ℕ) : List ℕ × ℕ := kolStep^[n] ([1, 2, 2], 2)

lemma kol_st (k : ℕ) : kol k = (st k).1.getD (k - 1) 0 := rfl

lemma st_succ (n : ℕ) : st (n + 1) = kolStep (st n) :=
  Function.iterate_succ_apply' kolStep n _

lemma st_inv (n : ℕ) : (∀ x ∈ (st n).1, x = 1 ∨ x = 2) ∧ n + 3 ≤ (st n).1.length := by
  induction n with
  | zero => simp [st]
  | succ n ih =>
    obtain ⟨h1, h2⟩ := ih
    have hget : 1 ≤ (st n).1.getD (st n).2 1 := by
      rw [List.getD_eq_getElem?_getD]
      cases h : (st n).1[(st n).2]? with
      | none => simp
      | some x =>
        have hx := h1 x (List.mem_of_getElem? h)
        simp; omega
    rw [st_succ]
    refine ⟨?_, ?_⟩
    · intro x hx
      simp only [kolStep, List.mem_append, List.mem_replicate] at hx
      rcases hx with hx | ⟨_, hx⟩
      · exact h1 x hx
      · rw [hx]; split_ifs <;> simp
    · simp only [kolStep, List.length_append, List.length_replicate]
      omega

lemma st_prefix (m n : ℕ) (h : m ≤ n) : (st m).1 <+: (st n).1 := by
  induction n, h using Nat.le_induction with
  | base => exact List.prefix_refl _
  | succ n _ ih =>
    refine ih.trans ?_
    rw [st_succ]
    exact List.prefix_append _ _

lemma getD_agree (m n i : ℕ) (h : m ≤ n) (hi : i < (st m).1.length) :
    (st m).1.getD i 0 = (st n).1.getD i 0 := by
  obtain ⟨t, ht⟩ := st_prefix m n h
  rw [← ht, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_append_left hi]

def K : List ℕ := [1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,2,2,1,2,2,1,1,2,1,1,2,1,2,2,1,1,2,1,1,2,2,1,2,1,1,2,1,1,2,2,1,2,2,1,1,2,1,2,2,1,2,1,1,2,2,1,2,2,1,2,1,1,2,1,1]

def cs (n : ℕ) : ℕ := Nat.rec 3 (fun i c => c + K.getD (i + 2) 1) n

lemma cs_zero : cs 0 = 3 := rfl

lemma cs_succ (n : ℕ) : cs (n + 1) = cs n + K.getD (n + 2) 1 := rfl

lemma K_len : K.length = 3000 := by decide +kernel

def lin : ℕ → List ℕ → List ℕ → ℕ → Bool
  | 0, _, R, _ => R.isEmpty
  | _ + 1, [], _, _ => false
  | f + 1, r :: P, R, n =>
    decide (0 < r) &&
    (R.take r == List.replicate r (if (n + 2) % 2 = 0 then 1 else 2)) &&
    lin f P (R.drop r) (n + 1)

lemma lin_spec (f : ℕ) : ∀ (P R : List ℕ) (n : ℕ), lin f P R n = true → P = K.drop (n + 2) →
    R = K.drop (cs n) →
    (∀ i < f, 0 < K.getD (n + i + 2) 1 ∧
      (K.drop (cs (n + i))).take (K.getD (n + i + 2) 1) =
        List.replicate (K.getD (n + i + 2) 1) (if (n + i + 2) % 2 = 0 then 1 else 2)) ∧
    K.drop (cs (n + f)) = [] := by
  induction f with
  | zero =>
    intro P R n h _ hR
    refine ⟨fun i hi => by omega, ?_⟩
    simp only [lin, List.isEmpty_iff] at h
    simpa [hR] using h
  | succ f ih =>
    intro P R n h hP hR
    cases P with
    | nil => simp [lin] at h
    | cons r P' =>
      simp only [lin, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
      obtain ⟨⟨h0, h1⟩, h2⟩ := h
      have hr : K.getD (n + 2) 1 = r := by
        have := congrArg (fun l => l[0]?) hP
        simp only [List.getElem?_cons_zero, List.getElem?_drop, Nat.add_zero] at this
        rw [List.getD_eq_getElem?_getD, ← this]; rfl
      have hP' : P' = K.drop (n + 1 + 2) := by
        have := congrArg (fun l => l.drop 1) hP
        simp only [List.drop_succ_cons, List.drop_zero, List.drop_drop] at this
        rw [this]
      have hR' : R.drop r = K.drop (cs (n + 1)) := by
        rw [hR, List.drop_drop, cs_succ, hr, Nat.add_comm]
      obtain ⟨ihA, ihB⟩ := ih P' (R.drop r) (n + 1) h2 hP' hR'
      refine ⟨?_, by simpa [Nat.add_assoc, Nat.add_comm 1 f] using ihB⟩
      intro i hi
      cases i with
      | zero =>
        simp only [Nat.add_zero]
        rw [hr]
        exact ⟨h0, by rw [← hR]; exact h1⟩
      | succ i =>
        have := ihA i (by omega)
        have e : n + 1 + i + 2 = n + (i + 1) + 2 := by omega
        have e2 : n + 1 + i = n + (i + 1) := by omega
        rw [e, e2] at this
        exact this

lemma st_K (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true)
    (n : ℕ) (hn : n ≤ N) : st n = (K.take (cs n), n + 2) ∧ n + 3 ≤ cs n := by
  induction n with
  | zero =>
    refine ⟨?_, by simp [cs_zero]⟩
    have : K.take 3 = [1, 2, 2] := by decide +kernel
    simp [st, cs_zero, this]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih (by omega)
    have hs := (lin_spec N (K.drop 2) (K.drop 3) 0 hgo rfl (by rw [cs_zero])).1 n (by omega)
    simp only [Nat.zero_add] at hs
    obtain ⟨h0, h1⟩ := hs
    refine ⟨?_, by rw [cs_succ]; omega⟩
    rw [st_succ, ih1]
    simp only [kolStep]
    have hg : (K.take (cs n)).getD (n + 2) 1 = K.getD (n + 2) 1 := by
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (by omega)]
    rw [hg, ← h1, ← List.take_add, cs_succ]

lemma cs_end (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true) :
    K.drop (cs N) = [] := by
  have h := (lin_spec N (K.drop 2) (K.drop 3) 0 hgo rfl (by rw [cs_zero])).2
  rw [Nat.zero_add] at h
  exact h

lemma L_eq (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true) : (st N).1 = K :=
  (congrArg Prod.fst (st_K N hgo N le_rfl).1).trans
    (List.take_of_length_le (List.drop_eq_nil_iff.mp (cs_end N hgo)))

lemma kol_eq (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true)
    (k : ℕ) (h1 : 1 ≤ k) (h2 : k ≤ 3000) : kol k = K.getD (k - 1) 0 := by
  have hk := (st_inv k).2
  rw [kol_st]
  rcases le_total k N with h | h
  · rw [← L_eq N hgo]
    exact getD_agree k N (k - 1) h (by omega)
  · have hlen : k - 1 < (st N).1.length := by
      rw [L_eq N hgo, K_len]; omega
    have := getD_agree N k (k - 1) h hlen
    rw [L_eq N hgo] at this
    exact this.symm

def cnt (n : ℕ) : ℕ := (K.take n).count 1

lemma A_eq (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true)
    (n : ℕ) (h : n ≤ 3000) : A156077 n = cnt n := by
  induction n with
  | zero => simp [A156077, cnt]
  | succ n ih =>
    have ih := ih (by omega)
    have hlen : n < K.length := by have := K_len; omega
    have hsplit : (Finset.Icc 1 (n + 1)) = insert (n + 1) (Finset.Icc 1 n) := by
      ext x; simp; omega
    have hnot : (n + 1) ∉ Finset.Icc 1 n := by simp
    have hc : cnt (n + 1) = cnt n + (if K.getD n 0 = 1 then 1 else 0) := by
      unfold cnt
      rw [List.take_add_one, List.getElem?_eq_getElem hlen, List.count_append]
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, List.count_singleton]
    rw [hc, ← ih]
    unfold A156077
    rw [hsplit, Finset.filter_insert, kol_eq N hgo (n + 1) (by omega) h]
    simp only [Nat.add_sub_cancel]
    split_ifs with hh
    · rw [Finset.card_insert_of_notMem (by simp [hnot])]
    · rfl

def BIG : ℕ := 0x5de5dd5dc5dc5db5da5da5d95d95d95d85d85d85d75d65d65d55d55d55d45d45d35d25d25d25d15d15d15d05cf5cf5ce5cd5cd5cc5cc5cc5cb5ca5ca5c95c85c85c85c75c75c65c55c55c45c35c35c35c25c25c25c15c15c05bf5bf5be5be5be5bd5bc5bc5bb5ba5ba5ba5b95b95b95b85b85b75b65b65b65b55b55b55b45b35b35b25b25b25b15b15b05af5af5ae5ad5ad5ad5ac5ac5ac5ab5ab5aa5a95a95a95a85a85a85a75a65a65a55a55a55a45a45a45a35a25a25a15a05a05a059f59f59e59d59d59c59c59c59b59b59b59a59959959859859859759759659559559559459459459359259259159059058f58f58f58e58e58e58d58c58c58b58b58b58a58a58958858858758658658658558558558458358358258258258158158057f57f57f57e57e57e57d57d57c57b57b57a57957957957857857857757657657557557557457457457357257257157057056f56f56f56e56d56d56c56b56b56b56a56a56a56956956856756756656656656556456456356256256256156156055f55f55e55d55d55d55c55c55c55b55a55a55955955955855855755655655555455455455355355255155155055055054f54e54e54d54c54c54c54b54b54b54a54a54954854854754654654654554554454354354254254254154054053f53e53e53d53d53d53c53c53b53a53a53a53953953953853753753653553553453453453353353353253153153053053052f52f52e52d52d52c52b52b52b52a52a52a52952852852752752752652652652552452452352252252152152152052051f51e51e51e51d51d51d51c51b51b51a51951951851851851751651651551451451451351351251151151050f50f50f50e50e50e50d50c50c50b50b50b50a50a5095085085085075075075065065055045045035025025025015015015004ff4ff4fe4fe4fe4fd4fd4fc4fb4fb4fa4f94f94f94f84f84f74f64f64f54f54f54f44f34f34f24f14f14f14f04f04f04ef4ef4ee4ed4ed4ec4eb4eb4eb4ea4ea4e94e84e84e74e74e74e64e64e64e54e44e44e34e24e24e24e14e14e04df4df4de4dd4dd4dd4dc4dc4dc4db4db4da4d94d94d94d84d84d84d74d64d64d54d54d54d44d44d34d24d24d14d04d04d04cf4cf4cf4ce4ce4cd4cc4cc4cc4cb4cb4cb4ca4c94c94c84c74c74c64c64c64c54c54c44c34c34c34c24c24c24c14c04c04bf4bf4bf4be4be4be4bd4bc4bc4bb4ba4ba4b94b94b94b84b74b74b64b54b54b54b44b44b44b34b34b24b14b14b04af4af4af4ae4ae4ad4ac4ac4ab4ab4ab4aa4a94a94a84a74a74a74a64a64a64a54a54a44a34a34a34a24a24a24a14a04a049f49f49f49e49e49e49d49c49c49b49a49a49a49949949849749749649649649549549549449349349249149149049049048f48e48e48d48c48c48c48b48b48b48a48a48948848848748748748648548548448348348248248248148148148047f47f47e47d47d47d47c47c47b47a47a47947947947847847847747647647547547547447447347247247247147147147047046f46e46e46d46d46d46c46b46b46a46946946946846846746646646546446446446346346346246246146046045f45f45f45e45d45d45c45b45b45a45a45a45945945945845745745645645645545545445345345345245245245145045044f44e44e44d44d44d44c44c44b44a44a44a44944944944844844744644644544444444444344344244144144044044043f43f43f43e43d43d43c43b43b43a43a43a43943843843743643643643543543443343343243243243143143143042f42f42e42d42d42d42c42c42b42a42a42942842842842742742742642642542442442342342342242142142041f41f41f41e41e41d41c41c41b41a41a41a41941941941841741741641641641541541441341341241141141141041040f40e40e40d40d40d40c40b40b40a4094094084084084074074074064054054044034034034024024014004003ff3ff3ff3fe3fe3fe3fd3fc3fc3fb3fb3fb3fa3fa3f93f83f83f83f73f73f73f63f53f53f43f33f33f23f23f23f13f13f13f03ef3ef3ee3ee3ee3ed3ed3ec3eb3eb3eb3ea3ea3ea3e93e93e83e73e73e63e63e63e53e43e43e33e23e23e23e13e13e13e03e03df3de3de3de3dd3dd3dd3dc3db3db3da3da3da3d93d93d83d73d73d63d53d53d53d43d43d43d33d33d23d13d13d13d03d03d03cf3ce3ce3cd3cc3cc3cb3cb3cb3ca3ca3c93c83c83c83c73c73c73c63c53c53c43c43c43c33c33c33c23c13c13c03bf3bf3be3be3be3bd3bc3bc3bb3ba3ba3ba3b93b93b93b83b83b73b63b63b53b53b53b43b33b33b23b13b13b03b03b03af3af3af3ae3ad3ad3ac3ab3ab3ab3aa3aa3a93a83a83a73a73a73a63a63a63a53a43a43a33a33a33a23a23a13a03a03a039f39f39f39e39e39d39c39c39b39a39a39a39939939939839739739639639639539539539439339339239139139039039038f38e38e38d38c38c38c38b38b38b38a38a38938838838738738738638538538438338338338238238138038037f37e37e37e37d37d37d37c37c37b37a37a37937937937837737737637537537437437437337337337237137137037037036f36f36e36d36d36c36b36b36b36a36a36a36936936836736736736636636636536436436336336336236236236136036035f35e35e35e35d35d35c35b35b35a35a35a35935935935835735735635535535435435435335235235135035035034f34f34f34e34e34d34c34c34b34b34b34a34934934834734734634634634534534534434334334234234234134134033f33f33f33e33e33e33d33c33c33b33a33a33933933933833833733633633633533533533433433333233233133033033032f32f32f32e32d32d32c32c32c32b32b32a32932932932832832832732732632532532432432432332232232132032032031f31f31f31e31e31d31c31c31c31b31b31b31a31931931831831831731731731631531531431331331231231231131131030f30f30f30e30e30e30d30d30c30b30b30a3093093093083083073063063053053053043043043033023023013003002ff2ff2ff2fe2fd2fd2fc2fb2fb2fb2fa2fa2f92f82f82f72f62f62f62f52f52f52f42f32f32f22f22f22f12f12f02ef2ef2ee2ed2ed2ed2ec2ec2eb2ea2ea2e92e92e92e82e72e72e62e52e52e52e42e42e42e32e32e22e12e12e02df2df2df2de2de2dd2dc2dc2db2db2db2da2d92d92d82d72d72d62d62d62d52d52d42d32d32d32d22d22d22d12d02d02cf2ce2ce2cd2cd2cd2cc2cc2cc2cb2ca2ca2c92c92c92c82c82c72c62c62c52c42c42c42c32c32c32c22c12c12c02c02c02bf2bf2bf2be2bd2bd2bc2bb2bb2ba2ba2ba2b92b82b82b72b62b62b62b52b52b42b32b32b22b22b22b12b12b12b02af2af2ae2ad2ad2ac2ac2ac2ab2aa2aa2a92a82a82a82a72a72a72a62a62a52a42a42a32a32a32a22a12a12a029f29f29f29e29e29d29c29c29b29a29a29a29929929929829829729629629629529529529429329329229129129029029028f28f28e28d28d28d28c28c28c28b28b28a28928928828728728728628628628528428428328328328228228128028028027f27f27f27e27e27d27c27c27b27a27a27a27927927827727727627627627527527527427327327227127127027027026f26e26e26d26c26c26c26b26b26a26926926826826826726726726626526526426426426326326226126126126026026025f25f25e25d25d25c25b25b25b25a25a25a25925825825725725725625625525425425325225225225125125024f24f24e24e24e24d24c24c24b24a24a24924924924824824724624624624524524524424324324224224224124124124023f23f23e23d23d23c23c23c23b23b23a23923923923823823823723723623523523423323323323223223123023022f22f22f22e22d22d22c22b22b22b22a22a22a22922922822722722622522522522422422322222222122122122022022021f21e21e21d21c21c21c21b21b21a21921921821721721721621621621521521421321321321221221221121021020f20f20f20e20e20d20c20c20b20a20a20a2092092082072072062062062052042042032022022012012012002001ff1fe1fe1fe1fd1fd1fd1fc1fb1fb1fa1fa1fa1f91f91f91f81f71f71f61f51f51f41f41f41f31f21f21f11f01f01f01ef1ef1ef1ee1ee1ed1ec1ec1eb1eb1eb1ea1e91e91e81e71e71e71e61e61e51e41e41e31e21e21e21e11e11e11e01e01df1de1de1dd1dd1dd1dc1db1db1da1d91d91d81d81d81d71d71d71d61d51d51d41d41d41d31d31d21d11d11d11d01d01d01cf1ce1ce1cd1cc1cc1cb1cb1cb1ca1ca1c91c81c81c81c71c71c71c61c61c51c41c41c31c21c21c21c11c11c11c01bf1bf1be1be1be1bd1bd1bc1bb1bb1bb1ba1ba1ba1b91b91b81b71b71b61b51b51b51b41b41b31b21b21b11b11b11b01b01b01af1ae1ae1ad1ac1ac1ac1ab1ab1aa1a91a91a81a81a81a71a61a61a51a41a41a31a31a31a21a21a11a01a01a019f19f19f19e19d19d19c19b19b19a19a19a19919819819719619619619519519419319319219219219119119119018f18f18e18d18d18c18c18c18b18a18a18918818818818718718618518518418318318318218218218118018017f17f17f17e17e17d17c17c17b17a17a17a17917917817717717617617617517417417317217217217117117117017016f16e16e16d16d16d16c16b16b16a16916916816816816716716716616516516416416416316316216116116116016016015f15e15e15d15c15c15b15b15b15a15915915815715715715615615515415415315215215215115115115014f14f14e14e14e14d14d14c14b14b14b14a14a14a14914914814714714614514514514414414414314214214114114114014013f13e13e13d13c13c13c13b13b13a13913913813813813713613613513413413413313313313213213113013012f12e12e12e12d12d12c12b12b12a12a12a12912912912812712712612512512512412412312212212112112112011f11f11e11d11d11c11c11c11b11b11b11a11911911811711711711611611511411411311211211211111111111011010f10e10e10e10d10d10d10c10b10b10a1091091081081081071071061051051051041041041031021021011011011001001000ff0fe0fe0fd0fc0fc0fb0fb0fb0fa0f90f90f80f70f70f70f60f60f60f50f50f40f30f30f20f10f10f10f00f00ef0ee0ee0ed0ed0ed0ec0eb0eb0ea0e90e90e90e80e80e80e70e70e60e50e50e50e40e40e40e30e20e20e10e10e10e00e00e00df0de0de0dd0dc0dc0dc0db0db0da0d90d90d80d80d80d70d70d70d60d50d50d40d30d30d20d20d20d10d00d00cf0ce0ce0ce0cd0cd0cd0cc0cc0cb0ca0ca0c90c90c90c80c70c70c60c50c50c40c40c40c30c30c30c20c10c10c00bf0bf0bf0be0be0bd0bc0bc0bb0bb0bb0ba0ba0ba0b90b80b80b70b70b70b60b60b50b40b40b40b30b30b30b20b20b10b00b00af0ae0ae0ae0ad0ad0ad0ac0ab0ab0aa0aa0aa0a90a90a80a70a70a70a60a60a60a50a50a40a30a30a20a20a20a10a00a009f09e09e09e09d09d09d09c09c09b09a09a09a09909909909809709709609609609509509509409309309209109109009009008f08f08e08d08d08d08c08c08c08b08b08a08908908808708708708608608508408408308308308208208208108008007f07e07e07d07d07d07c07b07b07a07907907907807807707607607507507507407407407307207207107007007006f06f06e06d06d06c06b06b06b06a06a06a06906906806706706706606606606506406406306306306206206106006005f05e05e05e05d05d05c05b05b05a05a05a05905805805705605605505505505405405305205205205105105105004f04f04e04d04d04c04c04c04b04b04b04a04904904804804804704704604504504504404404404304204204104004003f03f03f03e03d03d03c03b03b03b03a03a03903803803703603603603503503503403403303203203103103103002f02f02e02d02d02d02c02c02c02b02b02a02902902902802802802702602602502502502402402302202202102002002001f01f01f01e01e01d01c01c01c01b01b01b01a01901901801701701601601601501501401301301301201201201101101000f00f00e00d00d00d00c00c00b00a00a009009009008007007006005005005004004004003003002001001001000

def ent (x : ℕ) : ℕ := BIG / 4096 ^ x % 4096

def pchk : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, x => (ent (x + 1) == ent x + (if a = 1 then 1 else 0)) && pchk l (x + 1)

lemma pchk_spec (l : List ℕ) : ∀ (x : ℕ), pchk l x = true → ∀ i ≤ l.length,
    ent (x + i) = ent x + (l.take i).count 1 := by
  induction l with
  | nil => intro x _ i hi; simp at hi; subst hi; simp
  | cons a l ih =>
    intro x h i hi
    simp only [pchk, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, h2⟩ := h
    cases i with
    | zero => simp
    | succ i =>
      have := ih (x + 1) h2 i (by simpa using hi)
      rw [show x + (i + 1) = x + 1 + i by omega, this, h1]
      simp only [List.take_succ_cons, List.count_cons, beq_iff_eq]
      split_ifs <;> omega

lemma ent_zero : ent 0 = 0 := by decide +kernel

lemma pchk_K : pchk K 0 = true := by decide +kernel

lemma ent_cnt (n : ℕ) (h : n ≤ 3000) : ent n = cnt n := by
  have := pchk_spec K 0 pchk_K n (by rw [K_len]; exact h)
  rw [Nat.zero_add, ent_zero, Nat.zero_add] at this
  exact this

def FF (x : ℕ) : ℕ := ent x

lemma A_le (n : ℕ) : A156077 n ≤ n := by
  unfold A156077
  calc _ ≤ (Finset.Icc 1 n).card := Finset.card_filter_le _ _
    _ = n := by simp

lemma A_tab (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true)
    (n : ℕ) (h : n ≤ 3000) : A156077 n = FF n := by
  unfold FF
  rw [A_eq N hgo n h]
  exact (ent_cnt n h).symm

lemma iter_eq (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true)
    (j : ℕ) : ∀ n, n ≤ 3000 → A156077^[j] n = FF^[j] n := by
  induction j with
  | zero => intro n _; simp only [Function.iterate_zero, id_eq]
  | succ j ih =>
    intro n hn
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, A_tab N hgo n hn]
    rw [← A_tab N hgo n hn]
    exact ih _ (le_trans (A_le n) hn)

def wk : ℕ → ℕ → Bool
  | 0, _ => false
  | 1, m => FF m == 1
  | k + 2, m => (FF m != 1) && wk (k + 1) (FF m)

lemma wk_spec : ∀ (k m : ℕ), wk k m = true →
    0 < k ∧ FF^[k] m = 1 ∧ ∀ j, 0 < j → j < k → FF^[j] m ≠ 1 := by
  intro k
  induction k with
  | zero => intro m h; simp [wk] at h
  | succ k ih =>
    intro m h
    cases k with
    | zero =>
      simp only [wk, beq_iff_eq] at h
      refine ⟨by omega, by simpa using h, fun j hj hj' => by omega⟩
    | succ k =>
      simp only [wk, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      obtain ⟨h1, h2⟩ := h
      obtain ⟨_, h3, h4⟩ := ih (FF m) h2
      refine ⟨by omega, by rw [Function.iterate_succ_apply]; exact h3, ?_⟩
      intro j hj hj'
      cases j with
      | zero => omega
      | succ j =>
        rw [Function.iterate_succ_apply]
        cases j with
        | zero => simpa using h1
        | succ j => exact h4 (j + 1) (by omega) (by omega)

def chk (n : ℕ) : Bool :=
  wk (Nat.log 2 n) n || wk (Nat.log 2 n + 1) n

lemma wk_ok (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true)
    (n k : ℕ) (hn : n ≤ 3000) (h : wk k n = true) : A186188 n = k := by
  obtain ⟨hk, h1, h2⟩ := wk_spec k n h
  unfold A186188
  apply IsLeast.csInf_eq
  refine ⟨⟨hk, by rw [iter_eq N hgo k n hn]; exact h1⟩, ?_⟩
  intro j ⟨hj, hj1⟩
  by_contra hlt
  have hlt : j < k := by omega
  exact h2 j hj hlt (by rw [← iter_eq N hgo j n hn]; exact hj1)

lemma chk_blocks : ∀ k < 30, ∀ i < 100, chk (100 * k + i + 1) = true := by decide +kernel

lemma chk_all (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 3000) : chk n = true := by
  have := chk_blocks ((n - 1) / 100) (by omega) ((n - 1) % 100) (by omega)
  rwa [show 100 * ((n - 1) / 100) + (n - 1) % 100 + 1 = n by omega] at this

lemma chain (N : ℕ) (hgo : lin N (K.drop 2) (K.drop 3) 0 = true) :
    ∀ n : ℕ, 1 ≤ n → n ≤ 3000 → A186188 n = Nat.log 2 n ∨ A186188 n = Nat.log 2 n + 1 := by
  intro n h1 h2
  have := chk_all n h1 h2
  simp only [chk, Bool.or_eq_true] at this
  rcases this with h | h
  · exact Or.inl (wk_ok N hgo n _ h2 h)
  · exact Or.inr (wk_ok N hgo n _ h2 h)

lemma chk_go : lin 1999 (K.drop 2) (K.drop 3) 0 = true := by decide +kernel

end OMA.Sol186188

open OMA.Sol186188

theorem OMA.solution : OMA.R_oeis_a186188_R1.H1 :=
  chain 1999 chk_go
