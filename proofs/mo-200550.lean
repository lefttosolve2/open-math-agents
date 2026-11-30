import OMAStatements.S_mo_200550

open Finset OMA.S_mo_200550

private lemma paddedWord (w : List Bool) {b : ℕ} (h : w.length ≤ b) :
    ∃ p : Fin b → Option Bool, (List.ofFn p).reduceOption = w := by
  let l := w.map some ++ List.replicate (b - w.length) none
  have hl : l.length = b := by simp [l, Nat.add_sub_of_le h]
  let p (i : Fin b) := l.get (Fin.cast hl.symm i)
  have he : List.ofFn p = l := by
    apply List.ext_get
    · simp [hl]
    · intro n h₁ h₂
      simp [p]
  refine ⟨p, ?_⟩
  rw [he]
  simp [l, List.reduceOption]

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  classical
  intro data ⟨c, hc⟩
  constructor
  · intro b c h x hx
    have hsub := (mem_filter.mp h).2
    obtain ⟨w, _, hw⟩ := mem_image.mp (hsub hx)
    exact ⟨_, hw⟩
  · choose word hword using hc
    let b := (∑ i : Fin 7, ∑ j : Fin 3, (c i j).natAbs) +
      ∑ x : data, (word x x.property).length
    refine ⟨b, c, mem_filter.mpr ⟨?_, ?_⟩⟩
    · simp only [Fintype.mem_piFinset, mem_image, mem_range]
      intro i j
      have h₁ := single_le_sum (f := fun j : Fin 3 => (c i j).natAbs)
        (fun b _ => Nat.zero_le _) (mem_univ j)
      have h₂ := single_le_sum (f := fun i : Fin 7 => ∑ j : Fin 3, (c i j).natAbs)
        (fun b _ => Nat.zero_le _) (mem_univ i)
      have h₃ : (c i j).natAbs ≤ b := le_trans (le_trans h₁ h₂) (Nat.le_add_right _ _)
      refine ⟨Int.toNat (c i j + b), ?_, ?_⟩ <;> omega
    · intro x hx
      have hlen : (word x hx).length ≤ b := by
        have hle := single_le_sum (f := fun x : data => (word x x.property).length)
          (fun b _ => Nat.zero_le _) (mem_univ ⟨x, hx⟩)
        exact le_trans hle (Nat.le_add_left _ _)
      obtain ⟨p, hp⟩ := paddedWord (word x hx) hlen
      exact mem_image.mpr ⟨p, mem_univ _, by simpa [hp] using hword x hx⟩
