import OMAStatements.S_arxiv_1812_10586
import Mathlib

namespace OMA.PDuality

theorem le_of_forall_lt {N : ℕ} (u v : Fin (N + 1))
    (h : ∀ i : Fin N, i.val < u.val → i.val < v.val) : u ≤ v := by
  rw [Fin.le_iff_val_le_val]
  by_contra hc
  rw [not_le] at hc
  have hv : v.val < N := by have := u.isLt; omega
  have := h ⟨v.val, hv⟩ hc
  exact lt_irrefl _ this

theorem le_of_forall_lt' {n : ℕ} (x y : Fin n)
    (h : ∀ j : Fin (n + 1), y.val < j.val → x.val < j.val) : x ≤ y := by
  rw [Fin.le_iff_val_le_val]
  have : x.val < y.val + 1 := h ⟨y.val + 1, by omega⟩ (Nat.lt_succ_self _)
  omega

theorem exists_cut {N : ℕ} (Q : Fin N → Prop) (hQ : ∀ a b : Fin N, a ≤ b → Q b → Q a) :
    ∃ y : Fin (N + 1), ∀ i : Fin N, Q i ↔ i.val < y.val := by
  classical
  by_cases hall : ∀ i, Q i
  · refine ⟨Fin.last N, fun i => ?_⟩
    simp only [Fin.val_last]
    exact ⟨fun _ => i.isLt, fun _ => hall i⟩
  · have hex : ∃ k, ∃ h : k < N, ¬ Q ⟨k, h⟩ := by
      simp only [not_forall] at hall
      obtain ⟨i, hi⟩ := hall
      exact ⟨i.val, i.isLt, hi⟩
    obtain ⟨hk, hnk⟩ := Nat.find_spec hex
    refine ⟨⟨Nat.find hex, by omega⟩, fun i => ?_⟩
    show Q i ↔ i.val < Nat.find hex
    constructor
    · intro hi
      by_contra hc
      rw [not_lt] at hc
      exact hnk (hQ _ _ (by rw [Fin.le_iff_val_le_val]; exact hc) hi)
    · intro hi
      have := Nat.find_min hex hi
      by_contra hc
      exact this ⟨i.isLt, hc⟩

end OMA.PDuality

theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10586.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m n f
    have h : ∀ j : Fin (n + 1), ∃ y : Fin (m + 1),
        ∀ i : Fin m, (f i).val < j.val ↔ i.val < y.val :=
      fun j => OMA.PDuality.exists_cut (fun i => (f i).val < j.val)
        (fun a b hab hb => lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (f.monotone hab)) hb)
    choose G hG using h
    have hmono : Monotone G := by
      intro j j' hjj'
      apply OMA.PDuality.le_of_forall_lt
      intro i hi
      exact (hG j' i).mp (lt_of_lt_of_le ((hG j i).mpr hi) (Fin.le_iff_val_le_val.mp hjj'))
    have h0 : G 0 = 0 := by
      apply le_antisymm _ (Fin.zero_le _)
      apply OMA.PDuality.le_of_forall_lt
      intro i hi
      have := (hG 0 i).mpr hi
      simp at this
    have hl : G (Fin.last n) = Fin.last m := by
      apply le_antisymm (Fin.le_last _)
      apply OMA.PDuality.le_of_forall_lt
      intro i _
      exact (hG _ i).mp (by simp only [Fin.val_last]; exact (f i).isLt)
    refine ⟨⟨⟨G, hmono⟩, h0, hl⟩, fun i j => hG j i, ?_⟩
    intro g' hg'
    apply Subtype.ext
    apply OrderHom.ext
    funext j
    apply le_antisymm
    · apply OMA.PDuality.le_of_forall_lt
      intro i hi
      exact (hG j i).mp ((hg' i j).mpr hi)
    · apply OMA.PDuality.le_of_forall_lt
      intro i hi
      exact (hg' i j).mp ((hG j i).mpr hi)
  · intro m n g
    have h : ∀ i : Fin m, ∃ x : Fin n,
        ∀ j : Fin (n + 1), x.val < j.val ↔ i.val < (g.val j).val := by
      intro i
      obtain ⟨y, hy⟩ := OMA.PDuality.exists_cut (N := n + 1) (fun j => (g.val j).val ≤ i.val)
        (fun a b hab hb => le_trans (Fin.le_iff_val_le_val.mp (g.val.monotone hab)) hb)
      have hy0 : 0 < y.val := by
        have h0 := (hy 0).mp (by rw [g.property.1]; simp)
        simpa using h0
      have hyn : y.val ≤ n := by
        by_contra hc
        have h1 := (hy (Fin.last n)).mpr (by simp only [Fin.val_last]; omega)
        rw [g.property.2] at h1
        simp only [Fin.val_last] at h1
        omega
      refine ⟨⟨y.val - 1, by omega⟩, fun j => ?_⟩
      have hj := hy j
      show y.val - 1 < j.val ↔ i.val < (g.val j).val
      constructor
      · intro h2
        by_contra hc
        rw [not_lt] at hc
        have := hj.mp hc
        omega
      · intro h2
        by_contra hc
        rw [not_lt] at hc
        have := hj.mpr (by omega)
        omega
    choose F hF using h
    have hmono : Monotone F := by
      intro i i' hii'
      apply OMA.PDuality.le_of_forall_lt'
      intro j hj
      exact (hF i j).mpr (lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hii') ((hF i' j).mp hj))
    refine ⟨⟨F, hmono⟩, fun i j => hF i j, ?_⟩
    intro f' hf'
    apply OrderHom.ext
    funext i
    apply le_antisymm
    · apply OMA.PDuality.le_of_forall_lt'
      intro j hj
      exact (hf' i j).mpr ((hF i j).mp hj)
    · apply OMA.PDuality.le_of_forall_lt'
      intro j hj
      exact (hF i j).mpr ((hf' i j).mp hj)
  · intro m i j
    exact Iff.rfl
  · intro m n k f g f' g' hfg hf'g' i l
    exact (hf'g' (f i) l).trans (hfg i (g'.val l))
