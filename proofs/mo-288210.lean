import OMAStatements.S_mo_288210

namespace OMA.S_mo_288210

private theorem shorter_spec (v : Word) (d : ℕ) : v ∈ shorter d ↔ v.length < d := by
  induction d generalizing v with
  | zero => simp [shorter]
  | succ d ih =>
    cases v with
    | nil => simp [shorter]
    | cons b v => cases b <;> simp [shorter, ih]

private theorem code_bound (w : Word) :
    2 ^ w.length ≤ code w ∧ code w < 2 ^ (w.length + 1) := by
  induction w with
  | nil => decide
  | cons b w ih =>
    cases b <;> simp only [code, List.length_cons, pow_succ, Bool.toNat_false,
      Bool.toNat_true] at * <;> omega

private theorem index_bounds (o : Order) (w : Word) :
    2 ^ w.length ≤ index o w + 1 ∧ index o w + 1 < 2 ^ (w.length + 1) := by
  have hp : 0 < (2:ℕ)^w.length := by positivity
  cases o with
  | calkinWilf => have h := code_bound w; simp only [index]; omega
  | sternBrocot =>
    have h := code_bound w.reverse
    simp only [List.length_reverse] at h
    simp only [index]
    omega

private theorem col_cons (b : Bool) (p q w : Word)
    (h : collinear (point p) (point q) (point w)) :
    collinear (point (b :: p)) (point (b :: q)) (point (b :: w)) := by
  cases b <;> simp only [point, collinear] at * <;> linarith only [h]

private def oldCount (w : Word) := (pairs (shorter w.length) w).card

private theorem old_grows (b : Bool) (w : Word) : oldCount w ≤ oldCount (b :: w) := by
  apply Finset.card_le_card_of_injOn (fun ab => (b :: ab.1, b :: ab.2))
  · intro ab hab
    simp only [Finset.mem_coe, pairs, Finset.mem_filter, Finset.mem_product,
      shorter_spec] at hab ⊢
    obtain ⟨⟨hp, hq⟩, hc, hcol⟩ := hab
    exact ⟨⟨by simpa using hp, by simpa using hq⟩, by simp only [code]; omega,
      col_cons b _ _ _ hcol⟩
  · intro a _ c _ he
    exact Prod.ext (by simpa using congrArg Prod.fst he) (by simpa using congrArg Prod.snd he)

private theorem old_le (o : Order) (w : Word) : oldCount w ≤ earlierPairs o w := by
  apply Finset.card_le_card
  intro ab hab
  have early : ∀ v : Word, v.length < w.length → index o v < index o w := by
    intro v hv
    have hx := (index_bounds o v).2
    have hy := (index_bounds o w).1
    have hle : (2:ℕ)^(v.length+1) ≤ 2^w.length :=
      Nat.pow_le_pow_right (by decide) hv
    omega
  simp only [pairs, Finset.mem_filter, Finset.mem_product, shorter_spec] at hab ⊢
  exact ⟨⟨⟨by omega, early _ hab.1.1⟩, ⟨by omega, early _ hab.1.2⟩⟩, hab.2⟩

set_option maxRecDepth 8192 in
private theorem shell_four :
    ∀ w ∈ shorter 5, w.length = 4 → 2 ≤ oldCount w := by decide

private theorem two_old (w : Word) (h : 4 ≤ w.length) : 2 ≤ oldCount w := by
  induction w with
  | nil => simp at h
  | cons b w ih =>
    by_cases hw : 4 ≤ w.length
    · exact le_trans (ih hw) (old_grows b w)
    · have he : (b :: w).length = 4 := by simp_all; omega
      exact shell_four _ ((shorter_spec _ _).2 (by omega)) he

private def Classification (o : Order) (w : Word) : Prop :=
  (earlierPairs o w = 0 ↔ noPair (index o w)) ∧
  (earlierPairs o w = 1 ↔ onePair o (index o w))

private instance (o : Order) (w : Word) : Decidable (Classification o w) := by
  unfold Classification
  infer_instance

private theorem small_cw : ∀ w ∈ shorter 4, Classification .calkinWilf w := by decide
private theorem small_sb : ∀ w ∈ shorter 4, Classification .sternBrocot w := by decide

end OMA.S_mo_288210

open OMA.S_mo_288210

theorem OMA.solution : type_of% @OMA.S_mo_288210.main := by
  intro o w
  by_cases h : w.length < 4
  · have hw := (shorter_spec w 4).2 h
    cases o with
    | calkinWilf => exact small_cw w hw
    | sternBrocot => exact small_sb w hw
  · have hc := le_trans (two_old w (by omega)) (old_le o w)
    have hl := (index_bounds o w).1
    have ht : (2:ℕ)^4 ≤ 2^w.length := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at ht
    cases o <;> simp [noPair, onePair] <;> omega
