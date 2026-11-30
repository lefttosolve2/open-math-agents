import OMAStatements.S_mo_414738

/-!
# The statement is false: no uncountable set is closed and associative under `+'`

Let `S` be closed under `+'` with `+'` associative on `S`, and let `a ∈ S`. Then
`b = a +' a = a ≪ 1` lies in `S`, and associativity of the triple `(a, a, b)` read at the index
`k + 2` says `a k = a (k+1) && a k && b k`. Since `b 0 = 0` this gives `a 0 = 0`, and since
`b (j+1) = a j` it gives `a (j+1) = 1 → a j = 1`. Hence `a` is the zero sequence, so `S ⊆ {0}` is
countable.
-/

open OMA.S_mo_414738 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414738.main) := by
  rintro ⟨S, hunc, hcl, hassoc⟩
  apply hunc
  have hzero : ∀ a ∈ S, a = fun _ => false := by
    intro a ha
    have hb : padd a a ∈ S := hcl a ha a ha
    have key := hassoc a ha a ha (padd a a) hb
    have h0 : a 0 = false := by
      have h := congrFun key 2
      simp only [padd, shift] at h
      revert h
      cases a 0 <;> cases a 1 <;> cases a 2 <;> simp
    have hstep : ∀ j, a (j + 1) = true → a j = true := by
      intro j
      have h := congrFun key (j + 3)
      simp only [padd, shift] at h
      revert h
      cases a j <;> cases a (j + 1) <;> cases a (j + 2) <;> cases a (j + 3) <;> simp
    have hall : ∀ k, a k = true → a 0 = true := by
      intro k
      induction k with
      | zero => exact id
      | succ k ih => exact fun h => ih (hstep k h)
    funext k
    by_contra hk
    have h1 : a k = true := by simpa using hk
    have h2 := hall k h1
    rw [h0] at h2
    exact Bool.false_ne_true h2
  exact (Set.countable_singleton (fun _ => false)).mono (fun a ha => hzero a ha)
