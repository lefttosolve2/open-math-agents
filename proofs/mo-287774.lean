import OMAStatements.S_mo_287774

/-! Short proof of MathOverflow 287774: every array of length `n ≥ 2` has a mode in
`Fin (n - 1)` (encoded into `Fin (Nat.clog 2 (n - 1)) → Bool` via `Fintype.equivFinOfCardEq`),
and any strategy with `2 ^ q < n - 1` misses two indices `i₁ ≠ i₂`, failing on the array
whose only repeated value sits at `{i₁, i₂}`. -/

open Finset OMA.S_mo_287774 in
theorem OMA.solution : type_of% @OMA.S_mo_287774.main := by
  intro n hn
  refine ⟨?_, fun q hq => ?_⟩
  · classical
    set q := Nat.clog 2 (n - 1)
    have hp : n - 1 ≤ 2 ^ q := Nat.le_pow_clog (by omega) (n - 1)
    let pf (P : Fin n → Fin n → Bool) (i : Fin n) := (univ.filter fun k => P k i = true).card
    have hne : (univ : Finset (Fin (n - 1))).Nonempty := ⟨⟨0, by omega⟩, mem_univ _⟩
    let pk (P : Fin n → Fin n → Bool) : Fin (n - 1) :=
      (exists_max_image univ (fun i : Fin (n - 1) => pf P ⟨i.1, by omega⟩) hne).choose
    have hmax (P : Fin n → Fin n → Bool) (j : Fin (n - 1)) :
        pf P ⟨j.1, by omega⟩ ≤ pf P ⟨(pk P).1, by omega⟩ :=
      (exists_max_image univ (fun i : Fin (n - 1) => pf P ⟨i.1, by omega⟩) hne).choose_spec.2
        j (mem_univ j)
    let e : Fin (2 ^ q) ≃ (Fin q → Bool) := (Fintype.equivFinOfCardEq (by simp)).symm
    refine ⟨fun t P => e ⟨(pk P).1, lt_of_lt_of_le (pk P).2 hp⟩ t,
      fun b => if h : (e.symm b).1 < n then ⟨(e.symm b).1, h⟩ else ⟨0, by omega⟩, fun A => ?_⟩
    have hfe (i : Fin n) : pf (eqPattern A) i = freq A i := by simp [pf, eqPattern, freq]
    dsimp only
    have he : e.symm (fun t => e ⟨(pk (eqPattern A)).1, lt_of_lt_of_le (pk (eqPattern A)).2 hp⟩ t) =
        ⟨(pk (eqPattern A)).1, lt_of_lt_of_le (pk (eqPattern A)).2 hp⟩ := e.symm_apply_apply _
    rw [he]; dsimp only; rw [dif_pos (by have := (pk (eqPattern A)).2; omega)]
    intro j
    by_cases hj : j.1 < n - 1
    · simpa [hfe] using hmax (eqPattern A) ⟨j.1, hj⟩
    · by_cases hex : ∃ k : Fin n, k.1 < n - 1 ∧ A k = A j
      · rcases hex with ⟨k, hk, hAk⟩
        rw [show freq A j = freq A k by simp [freq, hAk]]
        simpa [hfe] using hmax (eqPattern A) ⟨k.1, hk⟩
      · have hf1 : freq A j = 1 := by
          have : univ.filter (fun k : Fin n => A k = A j) = {j} := by
            ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
            refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
            by_contra hne; exact hex ⟨k, by have := k.2; have := j.2; have : k.1 ≠ j.1 := fun e => hne (Fin.ext e); omega, h⟩
          simp [freq, this]
        have : 1 ≤ freq A ⟨(pk (eqPattern A)).1, by omega⟩ :=
          card_pos.2 ⟨⟨(pk (eqPattern A)).1, by omega⟩, by simp⟩
        omega
  · classical
    rw [Nat.clog_le_iff_le_pow (by omega : 1 < 2)]
    rcases hq with ⟨Q, g, hmode⟩
    let S : Finset (Fin n) := univ.image g
    have hS : S.card ≤ 2 ^ q := by simpa [Fintype.card_fun] using (card_image_le (f := g) (s := univ))
    by_contra hlt; push Not at hlt
    have hd : 1 < (univ \ S).card := by rw [card_sdiff, inter_univ, card_univ, Fintype.card_fin]; omega
    rcases one_lt_card.1 hd with ⟨i₁, hi₁, i₂, hi₂, hne⟩
    simp only [mem_sdiff, mem_univ, true_and] at hi₁ hi₂
    let A : Fin n → ℕ := fun k => if k = i₁ ∨ k = i₂ then 0 else k.1 + 1
    let r := g (fun t => Q t (eqPattern A))
    have hrS : r ∈ S := mem_image.2 ⟨_, mem_univ _, rfl⟩
    have h1 : r ≠ i₁ := fun h => hi₁ (h ▸ hrS)
    have h2 : r ≠ i₂ := fun h => hi₂ (h ▸ hrS)
    have hfr : freq A r = 1 := by
      have : univ.filter (fun k : Fin n => A k = A r) = {r} := by
        ext k; simp only [mem_filter, mem_univ, true_and, mem_singleton]
        refine ⟨fun h => ?_, fun h => h ▸ rfl⟩
        rw [show A r = r.1 + 1 by simp [A, h1, h2]] at h
        by_cases hk : k = i₁ ∨ k = i₂
        · simp [A, hk] at h
        · simp only [A, hk, ↓reduceIte] at h; exact Fin.ext (by omega)
      simp [freq, this]
    have hfi : 2 ≤ freq A i₁ := by
      have hc := card_le_card (show ({i₁, i₂} : Finset (Fin n)) ⊆ univ.filter (fun k => A k = A i₁) from
        fun k hk => by simp only [mem_insert, mem_singleton] at hk; simp only [mem_filter, mem_univ, true_and]; rcases hk with rfl | rfl <;> simp [A])
      rwa [card_pair hne] at hc
    have hm : freq A i₁ ≤ freq A r := hmode A i₁
    omega
