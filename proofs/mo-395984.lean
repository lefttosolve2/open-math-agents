import OMAStatements.S_mo_395984

open OMA.S_mo_395984

private lemma prod_mul_div_eq {α : Type*} (l : List α) (f g : α → ℝ)
    (hg : ∀ x ∈ l, g x ≠ 0) :
    (l.map g).prod * (l.map (fun x => f x / g x)).prod = (l.map f).prod := by
  induction l with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons]
    have hga : g a ≠ 0 := hg a (List.mem_cons_self ..)
    have hgt : ∀ x ∈ t, g x ≠ 0 := fun x hx => hg x (List.mem_cons_of_mem a hx)
    calc g a * (t.map g).prod * (f a / g a * (t.map fun x => f x / g x).prod)
        = (g a * (f a / g a)) * ((t.map g).prod * (t.map fun x => f x / g x).prod) := by ring
      _ = f a * (t.map f).prod := by rw [mul_div_cancel₀ _ hga, ih hgt]

private lemma branching_eq (p : ℕ → ℝ) (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) :
    ∀ (t : Cylinder) (b : Bool),
      branching p q b t = (if mark t = b then joint p q t else 0) / mass q b
  | .fringe a, b => by
    have hm : mass q b ≠ 0 := by
      cases b <;> simp [mass] <;> linarith
    simp only [branching, mark, joint]
    split_ifs with h
    · subst h; exact (div_self hm).symm
    · simp
  | .node cs, b => by
    have hm : ∀ x : Bool, mass q x ≠ 0 := fun x => by
      cases x <;> simp [mass] <;> linarith
    simp only [branching, kernel, mark, joint, List.length_map]
    split_ifs with h
    · have hih : ∀ c ∈ cs, branching p q (mark c) c = joint p q c / mass q (mark c) := by
        intro c hc
        have := branching_eq p q hq0 hq1 c (mark c)
        simpa using this
      have hmap : cs.map (fun c => branching p q (mark c) c) =
          cs.map (fun c => joint p q c / mass q (mark c)) :=
        List.map_congr_left hih
      rw [hmap, List.map_map]
      have hprod := prod_mul_div_eq cs (joint p q) (fun c => mass q (mark c)) (fun c _ => hm (mark c))
      calc p cs.length * (cs.map (mass q ∘ mark)).prod / mass q b *
            (cs.map fun c => joint p q c / mass q (mark c)).prod
          = p cs.length * ((cs.map (fun c => mass q (mark c))).prod *
              (cs.map fun c => joint p q c / mass q (mark c)).prod) / mass q b := by
            simp only [Function.comp_def]; ring
        _ = p cs.length * (cs.map (joint p q)).prod / mass q b := by rw [hprod]
    · simp

theorem OMA.solution : type_of% @OMA.S_mo_395984.main := by
  intro p q _ _ _ _ hq0 hq1 _ t b
  exact branching_eq p q hq0 hq1 t b
