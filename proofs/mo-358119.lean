import OMAStatements.S_mo_358119
import Mathlib

/-!
# Admissible tuples with largest element 6 or 8 (MathOverflow 358119)

Proves both counts in `OMA.S_mo_358119.main`:
- For `S ⊆ range 7` with `0 ∈ S, 6 ∈ S`: `q = 2` forbids odd elements `{1, 3, 5}`, and `q = 3`
  forbids `{2, 4} ⊆ S`, leaving precisely `{{0, 6}, {0, 2, 6}, {0, 4, 6}}` (card 3).
- For `S ⊆ range 9` with `0 ∈ S, 8 ∈ S`: `q = 2` forbids `{1, 3, 5, 7}`, and `q = 3` with
  `0, 8 ∈ S` forces `r ≡ 2 (mod 3)` and forbids `4`, leaving precisely
  `{{0, 8}, {0, 2, 8}, {0, 6, 8}, {0, 2, 6, 8}}` (card 4).
-/

namespace OMA.P_mo_358119

private lemma adm_no_odd {S : Finset ℕ} (h0 : 0 ∈ S) (hadm : OMA.S_mo_358119.Adm S) :
    ∀ h ∈ S, Even h := by
  rcases hadm 2 Nat.prime_two with ⟨r, hr⟩
  have h0' := hr 0 h0
  have hr_odd : r % 2 = 1 := by omega
  intro h hh
  have hh' := hr h hh
  rw [Nat.even_iff]
  omega

private lemma adm_sub_pow6 (S : Finset ℕ) (hsub : S ⊆ Finset.range 7) (h0 : 0 ∈ S) (h6 : 6 ∈ S)
    (hadm : OMA.S_mo_358119.Adm S) :
    S = {0, 6} ∨ S = {0, 2, 6} ∨ S = {0, 4, 6} := by
  have hev := adm_no_odd h0 hadm
  have hnot24 : ¬ (2 ∈ S ∧ 4 ∈ S) := by
    rintro ⟨h2, h4⟩
    rcases hadm 3 Nat.prime_three with ⟨r, hr⟩
    have hr0 := hr 0 h0
    have hr2 := hr 2 h2
    have hr4 := hr 4 h4
    omega
  have helts : ∀ x ∈ S, x = 0 ∨ x = 2 ∨ x = 4 ∨ x = 6 := by
    intro x hx
    have hlt : x < 7 := Finset.mem_range.mp (hsub hx)
    have hxe := hev x hx
    rw [Nat.even_iff] at hxe
    omega
  by_cases h2 : 2 ∈ S
  · right; left
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases helts x hx with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · exact False.elim (hnot24 ⟨h2, hx⟩)
      · right; right; rfl
    · rintro (rfl | rfl | rfl) <;> assumption
  · by_cases h4 : 4 ∈ S
    · right; right
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases helts x hx with rfl | rfl | rfl | rfl
        · left; rfl
        · exact False.elim (h2 hx)
        · right; left; rfl
        · right; right; rfl
      · rintro (rfl | rfl | rfl) <;> assumption
    · left
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hx
        rcases helts x hx with rfl | rfl | rfl | rfl
        · left; rfl
        · exact False.elim (h2 hx)
        · exact False.elim (h4 hx)
        · right; rfl
      · rintro (rfl | rfl) <;> assumption

private lemma adm_sub_pow8 (S : Finset ℕ) (hsub : S ⊆ Finset.range 9) (h0 : 0 ∈ S) (h8 : 8 ∈ S)
    (hadm : OMA.S_mo_358119.Adm S) :
    S = {0, 8} ∨ S = {0, 2, 8} ∨ S = {0, 6, 8} ∨ S = {0, 2, 6, 8} := by
  have hev := adm_no_odd h0 hadm
  have hnot4 : 4 ∉ S := by
    intro h4
    rcases hadm 3 Nat.prime_three with ⟨r, hr⟩
    have hr0 := hr 0 h0
    have hr4 := hr 4 h4
    have hr8 := hr 8 h8
    omega
  have helts : ∀ x ∈ S, x = 0 ∨ x = 2 ∨ x = 6 ∨ x = 8 := by
    intro x hx
    have hlt : x < 9 := Finset.mem_range.mp (hsub hx)
    have hxe := hev x hx
    rw [Nat.even_iff] at hxe
    have hne4 : x ≠ 4 := fun heq => hnot4 (heq ▸ hx)
    omega
  by_cases h2 : 2 ∈ S <;> by_cases h6 : 6 ∈ S
  · right; right; right
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases helts x hx with rfl | rfl | rfl | rfl <;> tauto
    · rintro (rfl | rfl | rfl | rfl) <;> assumption
  · right; left
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases helts x hx with rfl | rfl | rfl | rfl
      · left; rfl
      · right; left; rfl
      · exact False.elim (h6 hx)
      · right; right; rfl
    · rintro (rfl | rfl | rfl) <;> assumption
  · right; right; left
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases helts x hx with rfl | rfl | rfl | rfl
      · left; rfl
      · exact False.elim (h2 hx)
      · right; left; rfl
      · right; right; rfl
    · rintro (rfl | rfl | rfl) <;> assumption
  · left
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · intro hx
      rcases helts x hx with rfl | rfl | rfl | rfl
      · left; rfl
      · exact False.elim (h2 hx)
      · exact False.elim (h6 hx)
      · right; rfl
    · rintro (rfl | rfl) <;> assumption

private lemma adm_of_small {S : Finset ℕ} (hbnd : ∀ h ∈ S, h ≤ 8)
    (h2 : ∃ r : ℕ, ∀ h ∈ S, ¬ 2 ∣ r + h)
    (h3 : ∃ r : ℕ, ∀ h ∈ S, ¬ 3 ∣ r + h)
    (h5 : ∃ r : ℕ, ∀ h ∈ S, ¬ 5 ∣ r + h)
    (h7 : ∃ r : ℕ, ∀ h ∈ S, ¬ 7 ∣ r + h) :
    OMA.S_mo_358119.Adm S := by
  intro q hq
  by_cases hq8 : q ≤ 8
  · have hqmem : q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 := by
      have h : ∀ p : Fin 9, Nat.Prime p.val → p.val = 2 ∨ p.val = 3 ∨ p.val = 5 ∨ p.val = 7 := by
        decide
      exact h ⟨q, by omega⟩ hq
    rcases hqmem with rfl | rfl | rfl | rfl <;> assumption
  · have hq9 : q ≠ 9 := by rintro rfl; norm_num at hq
    have hq10 : q ≠ 10 := by rintro rfl; norm_num at hq
    refine ⟨1, fun h hh => ?_⟩
    have hhle := hbnd h hh
    intro hdvd
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

end OMA.P_mo_358119

open Classical in
theorem OMA.solution : type_of% @OMA.S_mo_358119.main := by
  refine ⟨?_, ?_⟩
  · have hadm06 : OMA.S_mo_358119.Adm {0, 6} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
        ⟨1, by decide⟩ ⟨2, by decide⟩
    have hadm026 : OMA.S_mo_358119.Adm {0, 2, 6} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
        ⟨2, by decide⟩ ⟨2, by decide⟩
    have hadm046 : OMA.S_mo_358119.Adm {0, 4, 6} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨1, by decide⟩
        ⟨2, by decide⟩ ⟨2, by decide⟩
    have heq :
        ((Finset.range 7).powerset.filter (fun S => 0 ∈ S ∧ 6 ∈ S ∧ OMA.S_mo_358119.Adm S)) =
          ({{0, 6}, {0, 2, 6}, {0, 4, 6}} : Finset (Finset ℕ)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, h0, h6, hadm⟩
        exact OMA.P_mo_358119.adm_sub_pow6 S hsub h0 h6 hadm
      · rintro (rfl | rfl | rfl)
        · exact ⟨by decide, by decide, by decide, hadm06⟩
        · exact ⟨by decide, by decide, by decide, hadm026⟩
        · exact ⟨by decide, by decide, by decide, hadm046⟩
    rw [heq]
    decide
  · have hadm08 : OMA.S_mo_358119.Adm {0, 8} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
        ⟨1, by decide⟩ ⟨1, by decide⟩
    have hadm028 : OMA.S_mo_358119.Adm {0, 2, 8} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
        ⟨1, by decide⟩ ⟨1, by decide⟩
    have hadm068 : OMA.S_mo_358119.Adm {0, 6, 8} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
        ⟨1, by decide⟩ ⟨2, by decide⟩
    have hadm0268 : OMA.S_mo_358119.Adm {0, 2, 6, 8} :=
      OMA.P_mo_358119.adm_of_small (by decide) ⟨1, by decide⟩ ⟨2, by decide⟩
        ⟨1, by decide⟩ ⟨2, by decide⟩
    have heq :
        ((Finset.range 9).powerset.filter (fun S => 0 ∈ S ∧ 8 ∈ S ∧ OMA.S_mo_358119.Adm S)) =
          ({{0, 8}, {0, 2, 8}, {0, 6, 8}, {0, 2, 6, 8}} : Finset (Finset ℕ)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsub, h0, h8, hadm⟩
        exact OMA.P_mo_358119.adm_sub_pow8 S hsub h0 h8 hadm
      · rintro (rfl | rfl | rfl | rfl)
        · exact ⟨by decide, by decide, by decide, hadm08⟩
        · exact ⟨by decide, by decide, by decide, hadm028⟩
        · exact ⟨by decide, by decide, by decide, hadm068⟩
        · exact ⟨by decide, by decide, by decide, hadm0268⟩
    rw [heq]
    decide
