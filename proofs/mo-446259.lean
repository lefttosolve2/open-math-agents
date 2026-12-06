import OMAStatements.S_mo_446259
import Mathlib

open OMA.S_mo_446259

private lemma before_trans {n : ℕ} {p : Finset (Equiv.Perm (Fin n))} {u v w : Fin n}
    (h1 : before p u v) (h2 : before p v w) : before p u w :=
  ⟨lt_trans h1.1 h2.1, fun q hq => lt_trans (h1.2 q hq) (h2.2 q hq)⟩

private def lenNat {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) : ℕ → ℕ
  | k =>
    if hk : k < n then
      1 + (Finset.univ.filter (fun u => before p u ⟨k, hk⟩)).attach.sup
        (fun u => lenNat p u.1.val)
    else 0
termination_by k => k
decreasing_by
  have hu : before p u.1 ⟨k, hk⟩ := (Finset.mem_filter.mp u.2).2
  exact hu.1

private def lenFun {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) : ℕ :=
  lenNat p v.val

private lemma lenFun_eq {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) (v : Fin n) :
    lenFun p v = 1 + (Finset.univ.filter (fun u => before p u v)).sup (lenFun p) := by
  have hv : v.val < n := v.isLt
  have hdef : lenFun p v = 1 + (Finset.univ.filter (fun u => before p u v)).attach.sup
      (fun u => lenFun p u.1) := by
    dsimp [lenFun]
    rw [lenNat]
    simp [hv]
  rw [hdef]
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro u _
    exact Finset.le_sup u.2
  · apply Finset.sup_le
    intro u hu
    exact Finset.le_sup (f := fun x : {x // x ∈ Finset.univ.filter (fun u => before p u v)} =>
      lenFun p x.1) (Finset.mem_attach _ ⟨u, hu⟩)

private lemma exists_chain_at {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ k : ℕ, ∀ v : Fin n, v.val = k →
      ∃ s : List (Fin n),
        s.Pairwise (fun x y => before p y x) ∧
        s.length = lenFun p v ∧
        ∀ w ∈ s, w = v ∨ before p w v := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro v hv
    let S := Finset.univ.filter (fun u => before p u v)
    by_cases hS : S.Nonempty
    · obtain ⟨u, huS, hu_max⟩ := Finset.exists_mem_eq_sup S hS (lenFun p)
      have hu_lt : before p u v := (Finset.mem_filter.mp huS).2
      have hu_val : u.val < k := by rw [← hv]; exact hu_lt.1
      obtain ⟨su, hsu_pair, hsu_len, hsu_mem⟩ := ih u.val hu_val u rfl
      refine ⟨v :: su, ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨?_, hsu_pair⟩
        intro w hw
        rcases hsu_mem w hw with rfl | hw_lt
        · exact hu_lt
        · exact before_trans hw_lt hu_lt
      · simp only [List.length_cons, hsu_len]
        rw [lenFun_eq p v]
        dsimp [S] at hu_max
        omega
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact Or.inl rfl
        · right
          rcases hsu_mem w hw' with rfl | hw_lt
          · exact hu_lt
          · exact before_trans hw_lt hu_lt
    · rw [Finset.not_nonempty_iff_eq_empty] at hS
      refine ⟨[v], by simp, ?_, by simp⟩
      rw [lenFun_eq p v]
      have hS' : Finset.univ.filter (fun u => before p u v) = ∅ := hS
      simp [hS']

private lemma length_le_lenFun {n : ℕ} (p : Finset (Equiv.Perm (Fin n))) :
    ∀ t : List (Fin n), t.Pairwise (fun x y => before p y x) →
      ∀ v : Fin n, t.head? = some v → t.length ≤ lenFun p v := by
  intro t ht
  induction t with
  | nil => intro v hv; simp at hv
  | cons a rest ih =>
    intro v hv
    simp only [List.head?_cons, Option.some.injEq] at hv
    subst hv
    cases rest with
    | nil =>
      simp only [List.length_singleton]
      rw [lenFun_eq]
      omega
    | cons b rest' =>
      rw [List.pairwise_cons] at ht
      have hba : before p b a := ht.1 b List.mem_cons_self
      have hle : (b :: rest').length ≤ lenFun p b := ih ht.2 b rfl
      have hmem : b ∈ Finset.univ.filter (fun u => before p u a) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ b, hba⟩
      have hsup : lenFun p b ≤ (Finset.univ.filter (fun u => before p u a)).sup (lenFun p) :=
        Finset.le_sup hmem
      simp only [List.length_cons] at hle ⊢
      rw [lenFun_eq p a]
      omega

theorem OMA.solution : type_of% @OMA.S_mo_446259.main := by
  intro n p
  refine ⟨lenFun p, lenFun_eq p, ?_⟩
  by_cases hn : (Finset.univ : Finset (Fin n)).Nonempty
  · obtain ⟨v₀, _, hv₀_max⟩ := Finset.exists_mem_eq_sup (Finset.univ : Finset (Fin n)) hn (lenFun p)
    obtain ⟨s, hs_pair, hs_len, _⟩ := exists_chain_at p v₀.val v₀ rfl
    refine ⟨s, hs_pair, hs_len.trans hv₀_max.symm, ?_⟩
    intro t ht
    cases t with
    | nil => simp
    | cons a rest =>
      have h1 : (a :: rest).length ≤ lenFun p a := length_le_lenFun p (a :: rest) ht a rfl
      have h2 : lenFun p a ≤ (Finset.univ : Finset (Fin n)).sup (lenFun p) :=
        Finset.le_sup (Finset.mem_univ a)
      omega
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    refine ⟨[], List.Pairwise.nil, by simp [hn], ?_⟩
    intro t _
    cases t with
    | nil => simp
    | cons a _ =>
      exfalso
      have ha : a ∈ (Finset.univ : Finset (Fin n)) := Finset.mem_univ a
      rw [hn] at ha
      exact Finset.notMem_empty a ha
