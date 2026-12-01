import OMAStatements.S_arxiv_2106_07776
import Mathlib

open OMA.S_arxiv_2106_07776

namespace OMA.P_arxiv_2106_07776

theorem flipLast_apply {n : ℕ} (x : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    flipLast n x i = if i = Fin.last n then !x i else x i := rfl

theorem lt_of_ne_last {n : ℕ} (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : (i : ℕ) < n := by
  have h1 := i.isLt
  have h2 : (i : ℕ) ≠ n := fun h => hi (Fin.ext h)
  omega

theorem ne_last_of_lt {n : ℕ} (i : Fin (n + 1)) (hi : (i : ℕ) < n) : i ≠ Fin.last n := by
  intro h
  rw [h] at hi
  simp at hi

theorem flipLast_mem (n : ℕ) : flipLast n ∈ A (n + 1) := by
  intro k x y
  constructor
  · intro h i hi
    have := h i hi
    rw [flipLast_apply, flipLast_apply] at this
    split_ifs at this <;> simpa using this
  · intro h i hi
    rw [flipLast_apply, flipLast_apply, h i hi]

theorem comm_flipLast {n : ℕ} (g : Equiv.Perm (Fin (n + 1) → Bool)) (hg : g ∈ A (n + 1))
    (x : Fin (n + 1) → Bool) : g (flipLast n x) = flipLast n (g x) := by
  have hagree : ∀ i : Fin (n + 1), (i : ℕ) < n → g (flipLast n x) i = g x i := by
    apply (hg n (flipLast n x) x).2
    intro i hi
    rw [flipLast_apply, if_neg (ne_last_of_lt i hi)]
  have hne : g (flipLast n x) ≠ g x := by
    intro h
    have h2 := congrFun (g.injective h) (Fin.last n)
    rw [flipLast_apply, if_pos rfl] at h2
    cases hx : x (Fin.last n) <;> simp [hx] at h2
  have hlast : g (flipLast n x) (Fin.last n) ≠ g x (Fin.last n) := by
    intro h
    apply hne
    funext j
    by_cases hj : j = Fin.last n
    · subst hj
      exact h
    · exact hagree j (lt_of_ne_last j hj)
  funext i
  rw [flipLast_apply]
  by_cases hi : i = Fin.last n
  · subst hi
    rw [if_pos rfl]
    revert hlast
    cases g (flipLast n x) (Fin.last n) <;> cases g x (Fin.last n) <;> simp
  · rw [if_neg hi]
    exact hagree i (lt_of_ne_last i hi)

/-- Translation of the leaves by a fixed word (coordinatewise xor). -/
def tr {n : ℕ} (c : Fin (n + 1) → Bool) : Equiv.Perm (Fin (n + 1) → Bool) :=
  Function.Involutive.toPerm (fun x i => xor (x i) (c i)) (by
    intro x
    funext i
    simp)

theorem tr_apply {n : ℕ} (c x : Fin (n + 1) → Bool) (i : Fin (n + 1)) :
    tr c x i = xor (x i) (c i) := rfl

theorem tr_mem {n : ℕ} (c : Fin (n + 1) → Bool) : tr c ∈ A (n + 1) := by
  intro k x y
  constructor
  · intro h i hi
    have := h i hi
    rw [tr_apply, tr_apply] at this
    simpa using this
  · intro h i hi
    rw [tr_apply, tr_apply, h i hi]

/-- Swap the two children of every level-`n` vertex lying above a `false` at coordinate `k`. -/
def gk {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ Fin.last n) : Equiv.Perm (Fin (n + 1) → Bool) :=
  Function.Involutive.toPerm (fun x => if x k = false then flipLast n x else x) (by
    intro x
    have hfk : ∀ y, flipLast n y k = y k := fun y => by rw [flipLast_apply, if_neg hk]
    by_cases h : x k = false
    · simp only [h, if_true, hfk]
      funext i
      rw [flipLast_apply, flipLast_apply]
      split_ifs <;> simp
    · simp [h])

theorem gk_apply {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ Fin.last n) (x : Fin (n + 1) → Bool) :
    gk k hk x = if x k = false then flipLast n x else x := rfl

theorem gk_agree {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ Fin.last n) (x : Fin (n + 1) → Bool)
    (i : Fin (n + 1)) (hi : i ≠ Fin.last n) : gk k hk x i = x i := by
  rw [gk_apply]
  split_ifs
  · rw [flipLast_apply, if_neg hi]
  · rfl

theorem gk_mem {n : ℕ} (k : Fin (n + 1)) (hk : k ≠ Fin.last n) : gk k hk ∈ A (n + 1) := by
  intro m x y
  by_cases hm : m ≤ n
  · have hne : ∀ i : Fin (n + 1), (i : ℕ) < m → i ≠ Fin.last n :=
      fun i hi => ne_last_of_lt i (by omega)
    constructor
    · intro h i hi
      rw [← gk_agree k hk x i (hne i hi), ← gk_agree k hk y i (hne i hi)]
      exact h i hi
    · intro h i hi
      rw [gk_agree k hk x i (hne i hi), gk_agree k hk y i (hne i hi)]
      exact h i hi
  · have hall : ∀ i : Fin (n + 1), (i : ℕ) < m := fun i => by have := i.isLt; omega
    constructor
    · intro h i _
      have : gk k hk x = gk k hk y := funext fun j => h j (hall j)
      rw [(gk k hk).injective this]
    · intro h i _
      have : x = y := funext fun j => h j (hall j)
      rw [this]

theorem central_cases {n : ℕ} (z : Equiv.Perm (Fin (n + 1) → Bool))
    (hz : ∀ g ∈ A (n + 1), g * z = z * g) : z = 1 ∨ z = flipLast n := by
  set d : Fin (n + 1) → Bool := z (fun _ => false) with hd
  have hzc : ∀ c, z c = tr c d := by
    intro c
    have h := congrArg (fun p : Equiv.Perm _ => p (fun _ => false)) (hz (tr c) (tr_mem c))
    simp only [Equiv.Perm.mul_apply] at h
    have h0 : tr c (fun _ => false) = c := by
      funext i
      rw [tr_apply]
      simp
    rw [h0] at h
    exact h.symm
  have hdk : ∀ k : Fin (n + 1), k ≠ Fin.last n → d k = false := by
    intro k hk
    by_contra hdk
    have hdk' : d k = true := by simpa using hdk
    have h := congrArg (fun p : Equiv.Perm _ => p (fun _ => false)) (hz (gk k hk) (gk_mem k hk))
    simp only [Equiv.Perm.mul_apply] at h
    rw [← hd, gk_apply, gk_apply, if_neg (by simp [hdk']), if_pos rfl] at h
    have h2 := congrFun h (Fin.last n)
    rw [hzc, tr_apply, flipLast_apply, if_pos rfl] at h2
    cases hx : d (Fin.last n) <;> simp [hx] at h2
  cases hl : d (Fin.last n)
  · left
    ext x i
    rw [hzc, tr_apply]
    by_cases hi : i = Fin.last n
    · subst hi
      simp [hl]
    · simp [hdk i hi]
  · right
    ext x i
    rw [hzc, tr_apply, flipLast_apply]
    by_cases hi : i = Fin.last n
    · subst hi
      simp [hl]
    · simp [hdk i hi, hi]

end OMA.P_arxiv_2106_07776

theorem OMA.solution : type_of% @OMA.S_arxiv_2106_07776.main := by
  intro n
  ext σ
  simp only [Subgroup.coe_map, Set.mem_image, SetLike.mem_coe, Subgroup.coe_subtype,
    Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨g, hg, rfl⟩
    apply OMA.P_arxiv_2106_07776.central_cases
    intro h hh
    have := Subgroup.mem_center_iff.1 hg ⟨h, hh⟩
    exact congrArg Subtype.val this
  · rintro (rfl | rfl)
    · exact ⟨1, Subgroup.one_mem _, rfl⟩
    · refine ⟨⟨flipLast n, OMA.P_arxiv_2106_07776.flipLast_mem n⟩, ?_, rfl⟩
      rw [Subgroup.mem_center_iff]
      intro g
      apply Subtype.ext
      ext x i
      simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
      rw [OMA.P_arxiv_2106_07776.comm_flipLast g.1 g.2 x]
