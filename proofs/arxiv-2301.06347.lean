import OMAStatements.S_arxiv_2301_06347

open OMA.S_arxiv_2301_06347

private theorem Splits.snoc {m k : ℕ} {p q r : Multiset ℕ}
    (h : Splits m k p q) (s : Split m q r) : Splits m (k + 1) p r := by
  induction h with
  | refl p => exact .step s (.refl r)
  | step h _ ih => exact .step h (ih s)

private theorem bounded_mono {m : ℕ} {p q : Multiset ℕ}
    (h : p ≤ q) (hq : BoundedPartition m q) : BoundedPartition m p :=
  ⟨fun hz => hq.1 (Multiset.mem_of_le h hz),
    fun j => (Multiset.count_le_of_le j h).trans (hq.2 j)⟩

private theorem splitSorted (m k : ℕ) :
    ∀ (l : List ℕ), l.length = k → l ≠ [] → l.Pairwise (· ≥ ·) →
      ∀ (base : Multiset ℕ), BoundedPartition m (l.sum ::ₘ base) →
        BoundedPartition m ((l : Multiset ℕ) + base) →
        Splits m (l.length - 1) (l.sum ::ₘ base) ((l : Multiset ℕ) + base) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro l hk hl hs base hstart hfinish
    match l with
    | [] => exact (hl rfl).elim
    | [a] => simpa using Splits.refl (m := m) (a ::ₘ base)
    | a :: b :: tail =>
      let c := a + b
      let t : Multiset ℕ := tail
      simp only [← Multiset.cons_coe, Multiset.cons_add] at hfinish ⊢
      have hfinal : BoundedPartition m (a ::ₘ b ::ₘ (t + base)) := hfinish
      have hj : (a :: b :: tail).sum = c + tail.sum := by simp [c, Nat.add_assoc]
      have ha : 0 < a := by
        by_contra! h
        exact hfinal.1 (by simp [show a = 0 by omega])
      have hb : 0 < b := by
        by_contra! h
        exact hfinal.1 (by simp [show b = 0 by omega])
      have hct : c ∉ t := by
        intro h
        have := (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 c h
        dsimp [c] at this
        omega
      have hsort : (c :: tail).Pairwise (· ≥ ·) := by
        obtain ⟨_, htail⟩ := List.pairwise_cons.mp hs
        obtain ⟨hle, ht⟩ := List.pairwise_cons.mp htail
        exact List.pairwise_cons.mpr ⟨fun x hx => (hle x hx).trans (Nat.le_add_left _ _), ht⟩
      have hlen : (c :: tail).length - 1 + 1 = (a :: b :: tail).length - 1 := by simp
      by_cases hcb : c ∈ base
      · let rest := base.erase c
        have hbase : c ::ₘ rest = base := Multiset.cons_erase hcb
        let base' := a ::ₘ b ::ₘ rest
        have hjpos : 0 < (a :: b :: tail).sum := by rw [hj]; dsimp [c]; omega
        have hrest : rest ≤ base := Multiset.erase_le _ _
        have hfirst : BoundedPartition m ((a :: b :: tail).sum ::ₘ base') := by
          constructor
          · intro hz
            have hzrest : 0 ∉ rest := fun h => hstart.1
              (Multiset.mem_cons_of_mem (Multiset.mem_of_le hrest h))
            change 0 ∈ (a :: b :: tail).sum ::ₘ a ::ₘ b ::ₘ rest at hz
            rcases Multiset.mem_cons.mp hz with hz | hz
            · exact hjpos.ne' hz.symm
            · rcases Multiset.mem_cons.mp hz with hz | hz
              · exact ha.ne' hz.symm
              · rcases Multiset.mem_cons.mp hz with hz | hz
                · exact hb.ne' hz.symm
                · exact hzrest hz
          · intro x
            have hsumA : (a :: b :: tail).sum ≠ a := by rw [hj]; dsimp [c]; omega
            have hsumB : (a :: b :: tail).sum ≠ b := by rw [hj]; dsimp [c]; omega
            by_cases hx : x = (a :: b :: tail).sum
            · subst x
              simp only [base', Multiset.count_cons_self, Multiset.count_cons_of_ne hsumA,
                Multiset.count_cons_of_ne hsumB]
              exact Nat.add_le_add_right (Multiset.count_le_of_le _ hrest) 1 |>.trans
                (by simpa only [Multiset.count_cons_self] using hstart.2 (a :: b :: tail).sum)
            · rw [Multiset.count_cons_of_ne hx]
              exact (bounded_mono (show base' ≤ a ::ₘ b ::ₘ (t + base) from by
                exact Multiset.cons_le_cons _ (Multiset.cons_le_cons _ (hrest.trans (Multiset.le_add_left _ _)))) hfinal).2 x
        have hstart' : BoundedPartition m ((c :: tail).sum ::ₘ base') := by
          simpa only [List.sum_cons, hj] using hfirst
        have hend' : ((c :: tail : List ℕ) : Multiset ℕ) + base' = a ::ₘ b ::ₘ (t + base) := by
          simp only [← Multiset.cons_coe, Multiset.cons_add]
          change c ::ₘ (t + (a ::ₘ b ::ₘ rest)) = _
          rw [Multiset.add_cons, Multiset.add_cons, Multiset.cons_swap c a,
            Multiset.cons_swap c b, ← Multiset.add_cons, hbase]
        have hfinish' := hend'.symm ▸ hfinal
        rw [← hlen]
        have hstep : Split m ((a :: b :: tail).sum ::ₘ base) ((a :: b :: tail).sum ::ₘ base') :=
          ⟨a, b, (a :: b :: tail).sum ::ₘ rest, ha, hb,
            by rw [← hbase, Multiset.cons_swap], by dsimp [base']; rw [Multiset.cons_swap _ a, Multiset.cons_swap _ b], hstart, hfirst⟩
        refine .step hstep ?_
        simpa only [List.sum_cons, hj, hend'] using
          ih (c :: tail).length (by rw [← hk]; simp) (c :: tail) rfl (by simp) hsort base' hstart' hfinish'
      · have hc : c ∉ t + base := by simp [hct, hcb]
        have hmid : BoundedPartition m (c ::ₘ (t + base)) := by
          constructor
          · intro hz
            rcases Multiset.mem_cons.mp hz with h | h
            · dsimp [c] at h
              omega
            · exact hfinal.1 (Multiset.mem_cons_of_mem (Multiset.mem_cons_of_mem h))
          · intro j
            by_cases hjc : j = c
            · subst j
              rw [Multiset.count_cons_self, Multiset.count_eq_zero_of_notMem hc, zero_add]
              have h := hstart.2 (a :: b :: tail).sum
              rw [Multiset.count_cons_self] at h
              omega
            · rw [Multiset.count_cons_of_ne hjc]
              exact (Multiset.count_le_count_cons j b _).trans
                ((Multiset.count_le_count_cons j a _).trans (hfinal.2 j))
        rw [← hlen]
        have hp := ih (c :: tail).length (by rw [← hk]; simp) (c :: tail) rfl (by simp) hsort base
          (show BoundedPartition m ((c :: tail).sum ::ₘ base) by simpa only [List.sum_cons, hj] using hstart)
          (show BoundedPartition m (((c :: tail : List ℕ) : Multiset ℕ) + base) by simpa only [← Multiset.cons_coe, Multiset.cons_add] using hmid)
        have hlast : Split m (c ::ₘ (t + base)) (a ::ₘ b ::ₘ (t + base)) :=
          ⟨a, b, t + base, ha, hb, rfl, rfl, hmid, hfinal⟩
        simp only [← Multiset.cons_coe, Multiset.cons_add] at hp
        simpa only [List.sum_cons, hj] using Splits.snoc hp hlast

theorem OMA.solution : type_of% @OMA.S_arxiv_2301_06347.main := by
  intro m j base parts hc hj hstart hfinish
  subst j
  let l := parts.sort (· ≥ ·)
  have he : (l : Multiset ℕ) = parts := Multiset.sort_eq _ _
  have hl : l ≠ [] := by
    intro h
    rw [h] at he
    simp [← he] at hc
  have hs : l.Pairwise (· ≥ ·) := Multiset.pairwise_sort _ _
  have hsum : l.sum = parts.sum := by rw [← he]; rfl
  have hsize : l.length = parts.card := by rw [← he]; rfl
  simpa only [he, hsum, hsize] using
    splitSorted m l.length l rfl hl hs base (by simpa [hsum] using hstart) (by simpa [he] using hfinish)
