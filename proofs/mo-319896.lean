import OMAStatements.S_mo_319896
import Mathlib

-- Credit: @Oceanswave

open OMA.S_mo_319896 (s)

private lemma s_left {X : Type} {op : X → X → X} {n i : ℕ} {h : i + 1 < n}
    {x : Fin n → X} {k : Fin n} (hk : k.val = i) :
    s op i h x k = op (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩) := by
  unfold s
  rw [if_pos hk]

private lemma s_right {X : Type} {op : X → X → X} {n i : ℕ} {h : i + 1 < n}
    {x : Fin n → X} {k : Fin n} (hk : k.val = i + 1) :
    s op i h x k = x ⟨i, by omega⟩ := by
  unfold s
  rw [if_neg (show k.val ≠ i by omega), if_pos hk]

private lemma s_other {X : Type} {op : X → X → X} {n i : ℕ} {h : i + 1 < n}
    {x : Fin n → X} {k : Fin n} (hk1 : k.val ≠ i) (hk2 : k.val ≠ i + 1) :
    s op i h x k = x k := by
  unfold s
  rw [if_neg hk1, if_neg hk2]

theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hdist n
  constructor
  · intro i h x
    have hi : i + 1 < n := by omega
    have h0 : i < n := by omega
    have a0 : s op i hi x ⟨i, h0⟩ = op (x ⟨i, h0⟩) (x ⟨i + 1, hi⟩) := s_left rfl
    have a1 : s op i hi x ⟨i + 1, hi⟩ = x ⟨i, h0⟩ := s_right rfl
    have a2 : s op i hi x ⟨i + 2, h⟩ = x ⟨i + 2, h⟩ :=
      s_other (by dsimp; omega) (by dsimp; omega)
    have b0 : s op (i + 1) h (s op i hi x) ⟨i, h0⟩ = op (x ⟨i, h0⟩) (x ⟨i + 1, hi⟩) := by
      calc s op (i + 1) h (s op i hi x) ⟨i, h0⟩
        _ = s op i hi x ⟨i, h0⟩ := s_other (by dsimp; omega) (by dsimp; omega)
        _ = op (x ⟨i, h0⟩) (x ⟨i + 1, hi⟩) := a0
    have b1 : s op (i + 1) h (s op i hi x) ⟨i + 1, hi⟩ = op (x ⟨i, h0⟩) (x ⟨i + 2, h⟩) := by
      calc s op (i + 1) h (s op i hi x) ⟨i + 1, hi⟩
        _ = op (s op i hi x ⟨i + 1, hi⟩) (s op i hi x ⟨i + 2, h⟩) := s_left rfl
        _ = op (x ⟨i, h0⟩) (x ⟨i + 2, h⟩) := by rw [a1, a2]
    have c0 : s op (i + 1) h x ⟨i, h0⟩ = x ⟨i, h0⟩ :=
      s_other (by dsimp; omega) (by dsimp; omega)
    have c1 : s op (i + 1) h x ⟨i + 1, hi⟩ = op (x ⟨i + 1, hi⟩) (x ⟨i + 2, h⟩) := s_left rfl
    have c2 : s op (i + 1) h x ⟨i + 2, h⟩ = x ⟨i + 1, hi⟩ := s_right rfl
    have d1 : s op i hi (s op (i + 1) h x) ⟨i + 1, hi⟩ = x ⟨i, h0⟩ := by
      calc s op i hi (s op (i + 1) h x) ⟨i + 1, hi⟩
        _ = s op (i + 1) h x ⟨i, h0⟩ := s_right rfl
        _ = x ⟨i, h0⟩ := c0
    have d2 : s op i hi (s op (i + 1) h x) ⟨i + 2, h⟩ = x ⟨i + 1, hi⟩ := by
      calc s op i hi (s op (i + 1) h x) ⟨i + 2, h⟩
        _ = s op (i + 1) h x ⟨i + 2, h⟩ := s_other (by dsimp; omega) (by dsimp; omega)
        _ = x ⟨i + 1, hi⟩ := c2
    funext k
    by_cases hk0 : k.val = i
    · have hk0' : k.val ≠ i + 1 := by omega
      have hk0'' : k.val ≠ i + 2 := by omega
      rw [s_left hk0, b0, b1, s_other hk0' hk0'', s_left hk0, c0, c1, ← hdist]
    · by_cases hk1 : k.val = i + 1
      · rw [s_right hk1, b0, s_left hk1, d1, d2]
      · by_cases hk2 : k.val = i + 2
        · rw [s_other hk0 hk1, s_right hk2, a1, s_right hk2, d1]
        · rw [s_other hk0 hk1, s_other hk1 hk2, s_other hk0 hk1,
              s_other hk1 hk2, s_other hk0 hk1, s_other hk1 hk2]
  · intro i j hi hj x hij
    have h0i : i < n := by omega
    have h0j : j < n := by omega
    have ji0 : s op j hj x ⟨i, h0i⟩ = x ⟨i, h0i⟩ :=
      s_other (by dsimp; omega) (by dsimp; omega)
    have ji1 : s op j hj x ⟨i + 1, hi⟩ = x ⟨i + 1, hi⟩ :=
      s_other (by dsimp; omega) (by dsimp; omega)
    have ij0 : s op i hi x ⟨j, h0j⟩ = x ⟨j, h0j⟩ :=
      s_other (by dsimp; omega) (by dsimp; omega)
    have ij1 : s op i hi x ⟨j + 1, hj⟩ = x ⟨j + 1, hj⟩ :=
      s_other (by dsimp; omega) (by dsimp; omega)
    funext k
    by_cases hki0 : k.val = i
    · have hkj0 : k.val ≠ j := by omega
      have hkj1 : k.val ≠ j + 1 := by omega
      rw [s_left hki0, ji0, ji1, s_other hkj0 hkj1, s_left hki0]
    · by_cases hki1 : k.val = i + 1
      · have hkj0 : k.val ≠ j := by omega
        have hkj1 : k.val ≠ j + 1 := by omega
        rw [s_right hki1, ji0, s_other hkj0 hkj1, s_right hki1]
      · by_cases hkj0 : k.val = j
        · rw [s_other hki0 hki1, s_left hkj0, s_left hkj0, ij0, ij1]
        · by_cases hkj1 : k.val = j + 1
          · rw [s_other hki0 hki1, s_right hkj1, s_right hkj1, ij0]
          · rw [s_other hki0 hki1, s_other hkj0 hkj1, s_other hkj0 hkj1, s_other hki0 hki1]
