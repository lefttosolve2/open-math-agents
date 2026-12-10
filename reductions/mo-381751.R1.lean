import OMAStatements.S_mo_381751

-- Credit: @para1lel
-- @ilpoli's desk note #2218559 supplies the row construction and least-witness approach.
-- @Venkat-RJ's desk note #664366 motivates allowing exceptional points off the row.

namespace OMA.R_mo_381751_R1

open Set OMA.S_mo_381751

def H1 : Prop := ComputablePred (fun p : ℕ × ℕ => attainable p.1 p.2)

def H2 : Prop := ∀ n : ℕ, attainable n (max 1 (n - 2))

/-- Enlarging the ambient square preserves the coordinates, crossings, trace, and face areas. -/
theorem attainable_mono {n m M : ℕ} (hm : m ≤ M) : attainable n m → attainable n M := by
  classical
  rintro ⟨S, hcard, hgood⟩
  let i := Fin.castLEEmb (Nat.succ_le_succ hm)
  let e : Grid m ↪ Grid M := i.prodMap i
  refine ⟨S.map e, by simpa using hcard, ?_⟩
  intro k v hk hinj hv hcross
  choose w hw he using (fun j => Finset.mem_map.mp (hv j))
  have hwi : Function.Injective w := by
    intro j l h
    apply hinj
    rw [← he j, ← he l, h]
  have hp (j : Fin k) : toPoint v j = toPoint w j := by
    change point (v j) = point (w j)
    rw [← he j]
    rfl
  have htrace : trace v = trace w := by simp only [trace, hp]
  have hc : selfCrossing w := by simpa only [selfCrossing, hp] using hcross
  simpa only [htrace] using hgood k w hk hwi hw hc

-- Source: @ilpoli, desk note #2218559 on https://lefttosolve.com/p/mo-381751.
private theorem attainable_row (n : ℕ) : attainable n (n - 1) := by
  let e : Fin n ↪ Grid (n - 1) :=
    ⟨fun i => (⟨i.val, by have := i.isLt; omega⟩, 0),
      fun i j h => Fin.ext (congrArg (fun x => x.1.val) h)⟩
  refine ⟨Finset.univ.map e, by simp, ?_⟩
  intro k v _ _ hv hcross
  have hy (i : Fin k) : (toPoint v i).2 = 0 := by
    obtain ⟨j, _, hj⟩ := Finset.mem_map.mp (hv i)
    change ((v i).2.val : ℝ) = 0
    rw [← hj]
    change ((0 : Fin ((n - 1) + 1)).val : ℝ) = 0
    simp
  obtain ⟨i, j, h, _⟩ := hcross
  simp [hy] at h

private theorem first_crossing_parameter {a b c d : Point} {s t u v : ℝ}
    (hdet : (b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1) ≠ 0)
    (h : (1 - s) • a + s • b = (1 - t) • c + t • d)
    (h' : (1 - u) • a + u • b = (1 - v) • c + v • d) : s = u := by
  have hx := congrArg Prod.fst h
  have hx' := congrArg Prod.fst h'
  have hy := congrArg Prod.snd h
  have hy' := congrArg Prod.snd h'
  change (1 - s) * a.1 + s * b.1 = (1 - t) * c.1 + t * d.1 at hx
  change (1 - u) * a.1 + u * b.1 = (1 - v) * c.1 + v * d.1 at hx'
  change (1 - s) * a.2 + s * b.2 = (1 - t) * c.2 + t * d.2 at hy
  change (1 - u) * a.2 + u * b.2 = (1 - v) * c.2 + v * d.2 at hy'
  have hdx : (s - u) * (b.1 - a.1) = (t - v) * (d.1 - c.1) := by
    linear_combination hx - hx'
  have hdy : (s - u) * (b.2 - a.2) = (t - v) * (d.2 - c.2) := by
    linear_combination hy - hy'
  have hz : (s - u) * ((b.1 - a.1) * (d.2 - c.2) - (b.2 - a.2) * (d.1 - c.1)) = 0 := by
    linear_combination (d.2 - c.2) * hdx - (d.1 - c.1) * hdy
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hdet)

private theorem zero_height_of_combination {z a b : Point} {s : ℝ}
    (hz : z.2 = 1) (ha : a.2 = 0 ∨ a = z) (hb : b.2 = 0 ∨ b = z) (hs : s ∈ Ioo 0 1)
    (h : (1 - s) * a.2 + s * b.2 = 0) : a.2 = 0 ∧ b.2 = 0 := by
  rcases ha with ha | rfl
  · rcases hb with hb | rfl
    · exact ⟨ha, hb⟩
    · simp only [ha, hz, mul_zero, mul_one, zero_add] at h
      linarith [hs.1]
  · rcases hb with hb | rfl
    · simp only [hz, hb, mul_zero, mul_one, add_zero] at h
      linarith [hs.2]
    · simp only [hz, mul_one] at h
      linarith

/-- A horizontal row together with one site above it admits no proper crossing. -/
theorem no_crossing_row_singleton {z a b c d : Point} (hz : z.2 = 1)
    (ha : a.2 = 0 ∨ a = z) (hb : b.2 = 0 ∨ b = z)
    (hc : c.2 = 0 ∨ c = z) (hd : d.2 = 0 ∨ d = z) : ¬ crosses a b c d := by
  rintro ⟨hdet, s, hs, t, ht, h⟩
  have hshared : (a ≠ c ∧ a ≠ d) ∧ (b ≠ c ∧ b ≠ d) := by
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · intro hac
      have := first_crossing_parameter hdet h (u := 0) (v := 0) (by simpa using hac)
      linarith [hs.1]
    · intro had
      have := first_crossing_parameter hdet h (u := 0) (v := 1) (by simpa using had)
      linarith [hs.1]
    · intro hbc
      have := first_crossing_parameter hdet h (u := 1) (v := 0) (by simpa using hbc)
      linarith [hs.2]
    · intro hbd
      have := first_crossing_parameter hdet h (u := 1) (v := 1) (by simpa using hbd)
      linarith [hs.2]
  have hy := congrArg Prod.snd h
  change (1 - s) * a.2 + s * b.2 = (1 - t) * c.2 + t * d.2 at hy
  by_cases hab : a.2 = 0 ∧ b.2 = 0
  · have hcd := zero_height_of_combination hz hc hd ht (by simpa [hab.1, hab.2] using hy.symm)
    exact hdet (by simp [hab.1, hab.2, hcd.1, hcd.2])
  · have habz : a = z ∨ b = z := by
      by_contra hn
      exact hab ⟨ha.resolve_right (fun h => hn (Or.inl h)), hb.resolve_right (fun h => hn (Or.inr h))⟩
    have hc' := hc.resolve_right fun hcz => habz.elim
      (fun haz => hshared.1.1 (haz.trans hcz.symm)) (fun hbz => hshared.2.1 (hbz.trans hcz.symm))
    have hd' := hd.resolve_right fun hdz => habz.elim
      (fun haz => hshared.1.2 (haz.trans hdz.symm)) (fun hbz => hshared.2.2 (hbz.trans hdz.symm))
    exact hab (zero_height_of_combination hz ha hb hs (by simpa [hc', hd'] using hy))

theorem attainable_row_singleton (m : ℕ) (hm : 0 < m) : attainable (m + 2) m := by
  classical
  let e : Fin (m + 1) ↪ Grid m := ⟨fun i => (i, 0), fun _ _ h => congrArg Prod.fst h⟩
  let row := Finset.univ.map e
  let z : Grid m := (0, ⟨1, by omega⟩)
  have hz : z ∉ row := by
    intro h
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp h
    have hi' := congrArg (fun x : Grid m => x.2.val) hi
    change 0 = 1 at hi'
    omega
  refine ⟨insert z row, ?_, ?_⟩
  · rw [Finset.card_insert_of_notMem hz]
    simp [row]
  · intro k v _ _ hv hcross
    have hsite (i : Fin k) : (toPoint v i).2 = 0 ∨ toPoint v i = point z := by
      rcases Finset.mem_insert.mp (hv i) with h | h
      · exact Or.inr (congrArg point h)
      · obtain ⟨j, _, hj⟩ := Finset.mem_map.mp h
        left
        change (point (v i)).2 = 0
        rw [← hj]
        change ((0 : Fin (m + 1)).val : ℝ) = 0
        simp
    obtain ⟨i, j, hc⟩ := hcross
    exact (no_crossing_row_singleton (z := point z) (by norm_num [point, z])
      (hsite i) (hsite (finRotate k i)) (hsite j) (hsite (finRotate k j)) hc).elim

theorem sharper_grid_bound : H2 := by
  intro n
  by_cases hn : n ≤ 2
  · exact attainable_mono (by omega) (attainable_row n)
  · have h : (n - 2) + 2 = n := by omega
    simpa only [h, max_eq_right (show 1 ≤ n - 2 by omega)] using
      attainable_row_singleton (n - 2) (by omega)

-- Least-witness computation follows @ilpoli's desk note #2218559.
theorem main : H1 → H2 → type_of% @OMA.S_mo_381751.main := by
  classical
  intro hc hbound
  have hex (n : ℕ) : ∃ m, attainable n m := ⟨_, hbound n⟩
  refine ⟨fun n => Nat.find (hex n), Computable.find hc hex, ?_, 1, 1, ?_⟩
  · intro n
    exact ⟨Nat.find_spec (hex n), fun _ hm => Nat.find_min' (hex n) hm⟩
  · intro n
    simpa using (Nat.find_min' (hex n) (hbound n)).trans
      (show max 1 (n - 2) ≤ n + 1 by omega)

theorem computable_feasibility_criterion : (type_of% @OMA.S_mo_381751.main) ↔ H1 := by
  refine ⟨?_, fun h => main h sharper_grid_bound⟩
  rintro ⟨f, hf, hmin, _⟩
  have hle : ComputablePred (fun p : ℕ × ℕ => p.1 ≤ p.2) := Primrec.nat_le.computablePred
  have hg : Computable (fun p : ℕ × ℕ => (f p.1, p.2)) :=
    (hf.comp Computable.fst).pair Computable.snd
  have hcompare : ComputablePred (fun p : ℕ × ℕ => f p.1 ≤ p.2) :=
    (hle.decide.comp hg).computablePred
  exact hcompare.of_eq fun p =>
    ⟨fun h => attainable_mono h (hmin p.1).1, fun h => (hmin p.1).2 h⟩

end OMA.R_mo_381751_R1
