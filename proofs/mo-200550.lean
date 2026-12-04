import OMAStatements.S_mo_200550

open OMA.S_mo_200550 Finset

namespace OMA.X_mo_200550

theorem encode (w : List Bool) (b : ℕ) (h : w.length ≤ b) :
    ∃ f : Fin b → Option Bool, (List.ofFn f).reduceOption = w := by
  let l := w.map some ++ List.replicate (b-w.length) none
  have hl : l.length = b := by simp [l, Nat.add_sub_of_le h]
  let f : Fin b → Option Bool := fun i => l.get (i.cast hl.symm)
  have he : List.ofFn f = l := by
    apply List.ext_get
    · simpa [hl]
    · intro n hn hn'
      simp [f, List.get_ofFn]
  refine ⟨f, ?_⟩
  rw [he]
  have hw (w' : List Bool) : (w'.map some).reduceOption = w' := by
    induction w' with
    | nil => rfl
    | cons a w ih => simp [ih]
  simp [l, List.reduceOption_append, hw]

end OMA.X_mo_200550

open OMA.X_mo_200550

theorem OMA.solution : type_of% @OMA.S_mo_200550.main := by
  classical
  intro data
  rintro ⟨c,hc⟩
  constructor
  · intro b c' h y hy
    obtain ⟨w,_,hw⟩ := mem_image.mp ((mem_filter.mp h).2 hy)
    exact ⟨(List.ofFn w).reduceOption,hw⟩
  · choose word hw using hc
    let M := (univ : Finset (Fin 7 × Fin 3)).sup fun p => (c p.1 p.2).natAbs
    let L := data.attach.sup fun x => (word x.1 x.2).length
    let b := M+L
    refine ⟨b,c,?_⟩
    unfold search
    apply mem_filter.mpr
    constructor
    · apply Fintype.mem_piFinset.mpr
      intro i
      apply Fintype.mem_piFinset.mpr
      intro j
      have hm : (c i j).natAbs ≤ b := (le_sup (f := fun p : Fin 7 × Fin 3 => (c p.1 p.2).natAbs)
        (mem_univ (i,j))).trans (Nat.le_add_right _ _)
      have h₁ : 0 ≤ c i j + (b : ℤ) := by omega
      have h₂ : (c i j + (b : ℤ)).toNat < 2*b+1 := by omega
      exact mem_image.mpr ⟨(c i j + (b : ℤ)).toNat, mem_range.mpr h₂, by omega⟩
    · intro x hx
      have hL : (word x hx).length ≤ b := (le_sup (f := fun x : {x // x ∈ data} => (word x.1 x.2).length)
        (mem_attach data ⟨x,hx⟩)).trans (Nat.le_add_left _ _)
      obtain ⟨f,hf⟩ := encode (word x hx) b hL
      exact mem_image.mpr ⟨f, mem_univ _, by rw [hf, hw]⟩
