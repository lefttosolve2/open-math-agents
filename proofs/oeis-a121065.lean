import OMAStatements.S_oeis_a121065

open OMA.S_oeis_a121065

private def seed (i : ℕ) : ℕ :=
  ([3, 11, 17, 111, 117, 317, 1317, 3317] : List ℕ)[i]?.getD 0

private theorem count_small (suffix : ℕ → ℕ) {m : ℕ} (h : m < 1000^8) :
    letterCount suffix m = letterCount (fun _ => 0) m := by
  simp only [letterCount, if_pos h]

set_option maxRecDepth 2048 in
set_option maxHeartbeats 1000000 in
private theorem seed_minimal (i : Fin 8) :
    IsLeast {m | letterCount (fun _ => 0) m = i.val + 2} (seed i.val) := by
  have h : ∀ j : Fin 8, letterCount (fun _ => 0) (seed j.val) = j.val + 2 ∧
      (∀ a : Fin (seed j.val / 100 + 1), ∀ b : Fin 100,
        100 * a.val + b.val < seed j.val →
          letterCount (fun _ => 0) (100 * a.val + b.val) ≠ j.val + 2) := by
    decide
  refine ⟨(h i).1, ?_⟩
  intro m hm
  by_contra! hlt
  have hq : m / 100 < seed i.val / 100 + 1 := by omega
  have hr : m % 100 < 100 := Nat.mod_lt _ (by decide)
  have he : 100 * (m / 100) + m % 100 = m := by omega
  have hc := (h i).2 ⟨m / 100, hq⟩ ⟨m % 100, hr⟩
  change 100 * (m / 100) + m % 100 < seed i.val → _ at hc
  exact (by simpa only [he, hlt, true_implies] using hc :
    letterCount (fun _ => 0) m ≠ i.val + 2) hm

private theorem seed_value (suffix : ℕ → ℕ) (i : Fin 8) :
    leastWord suffix (i.val + 2) = seed i.val := by
  have h := seed_minimal i
  have hb : ∀ j : Fin 8, seed j.val < 1000^8 := by decide
  refine le_antisymm (csInf_le (OrderBot.bddBelow _) ?_) (le_csInf ?_ ?_)
  · change letterCount suffix (seed i.val) = i.val + 2
    rw [count_small suffix (hb i)]
    exact h.1
  · exact ⟨seed i.val, (count_small suffix (hb i)).trans h.1⟩
  · intro m hm
    by_contra! hlt
    apply (not_le_of_gt hlt)
    apply h.2
    change letterCount suffix m = i.val + 2 at hm
    exact (count_small suffix (hlt.trans (hb i))).symm.trans hm

private def window (a : ℕ → ℕ) (k : ℕ) : List ℤ :=
  [a (k+2), a (k+3), a (k+4), a (k+5), a (k+6), a (k+7), a (k+8), a (k+9)]

private def advance (xs : List ℤ) : List ℤ :=
  xs.drop 1 ++ [xs[7]?.getD 0 + 1000 * xs[1]?.getD 0 - 1000 * xs[0]?.getD 0]

set_option maxRecDepth 4096 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a121065.main) := by
  intro h
  let suffix : ℕ → ℕ := fun _ => 0
  let a := leastWord suffix
  have hRec := (h suffix).1
  have step : ∀ k : ℕ, window a (k+1) = advance (window a k) := by
    intro k
    have hk := hRec (k+10) (by omega)
    have h₁ : k + 10 - 1 = k + 9 := by omega
    have h₂ : k + 10 - 7 = k + 3 := by omega
    have h₃ : k + 10 - 8 = k + 2 := by omega
    rw [h₁, h₂, h₃] at hk
    change (a (k+10) : ℤ) = a (k+9) + 1000 * a (k+3) - 1000 * a (k+2) at hk
    simp only [window, advance, List.drop_succ_cons, List.drop_zero, List.cons_append,
      List.nil_append, List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
    simpa only [Nat.add_assoc] using congrArg
      (fun x : ℤ => [(a (k+3) : ℤ), a (k+4), a (k+5), a (k+6), a (k+7), a (k+8), a (k+9), x]) hk
  have hseed : window a 0 = [3, 11, 17, 111, 117, 317, 1317, 3317] := by
    have e (i : Fin 8) := seed_value suffix i
    change [(a 2 : ℤ), a 3, a 4, a 5, a 6, a 7, a 8, a 9] = _
    simp only [a, e ⟨0, by decide⟩, e ⟨1, by decide⟩, e ⟨2, by decide⟩,
      e ⟨3, by decide⟩, e ⟨4, by decide⟩, e ⟨5, by decide⟩, e ⟨6, by decide⟩,
      e ⟨7, by decide⟩]
    rfl
  have hw (k : ℕ) : window a k = (advance^[k]) [3, 11, 17, 111, 117, 317, 1317, 3317] := by
    induction k with
    | zero => exact hseed
    | succ k ih => rw [step k, ih, Function.iterate_succ_apply']
  have h50 := congrArg (fun xs : List ℤ => xs[7]?.getD 0) (hw 41)
  change (a 50 : ℤ) = ((advance^[41]) [3, 11, 17, 111, 117, 317, 1317, 3317])[7]?.getD 0 at h50
  have pred : ((advance^[41]) [3, 11, 17, 111, 117, 317, 1317, 3317])[7]?.getD 0 =
      1317317317317317317317 := by decide
  rw [pred] at h50
  have hit : letterCount suffix 1117317317317317317317 = 50 := by decide
  have hUpper : a 50 ≤ 1117317317317317317317 :=
    csInf_le (OrderBot.bddBelow _) hit
  omega
