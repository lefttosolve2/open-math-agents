import OMAStatements.S_oeis_a163874

namespace OMA.A163874Proof

open OMA.S_oeis_a163874

/-- Hofstadter G sequence, bundled with the bound `G n ≤ n`. -/
def gAux (n : ℕ) : { m : ℕ // m ≤ n } :=
  if h : n = 0 then
    ⟨0, Nat.zero_le n⟩
  else
    have h1 : n - 1 < n := Nat.sub_lt (by omega) (by decide)
    let x := gAux (n - 1)
    have h2 : x.1 < n := lt_of_le_of_lt x.2 h1
    let y := gAux x.1
    ⟨n - y.1, Nat.sub_le n y.1⟩
termination_by n

def G (n : ℕ) : ℕ := (gAux n).1

theorem G_zero : G 0 = 0 := by
  show (gAux 0).1 = 0
  rw [gAux]
  simp

theorem G_succ (n : ℕ) : G (n + 1) = n + 1 - G (G n) := by
  show (gAux (n + 1)).1 = n + 1 - (gAux (gAux n).1).1
  conv_lhs => rw [gAux]
  simp

theorem G_le (n : ℕ) : G n ≤ n := (gAux n).2

theorem G_one : G 1 = 1 := by
  have h := G_succ 0
  simp [G_zero] at h
  exact h

theorem G_step : ∀ n, G n ≤ G (n + 1) ∧ G (n + 1) ≤ G n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [G_zero, G_one]
      omega
    · have e1 := G_succ (n + 1)
      have e0 := G_succ n
      have ihn := ih n (by omega)
      have hGn := G_le n
      have hGGn := G_le (G n)
      rcases (show G (n + 1) = G n ∨ G (n + 1) = G n + 1 by omega) with h | h
      · rw [h] at e1
        omega
      · have ihg := ih (G n) (by omega)
        rw [h] at e1
        have := G_le (G n + 1)
        omega

theorem G_mono : Monotone G := monotone_nat_of_le_succ (fun n => (G_step n).1)

theorem G_pos {n : ℕ} (h : 1 ≤ n) : 1 ≤ G n := by
  have := G_mono h
  rw [G_one] at this
  exact this

theorem G_H : ∀ n, G (n + G n) = n ∧ G (n + G n + 1) = n + 1 := by
  intro n
  induction n with
  | zero => simp [G_zero, G_one]
  | succ n ih =>
    obtain ⟨ih1, ih2⟩ := ih
    have hs := G_step n
    have first : G (n + 1 + G (n + 1)) = n + 1 := by
      rcases (show G (n + 1) = G n ∨ G (n + 1) = G n + 1 by omega) with h | h
      · rw [h, show n + 1 + G n = n + G n + 1 by omega, ih2]
      · rw [h, show n + 1 + (G n + 1) = (n + G n + 1) + 1 by omega, G_succ (n + G n + 1), ih2]
        omega
    refine ⟨first, ?_⟩
    rw [G_succ (n + 1 + G (n + 1)), first]
    omega

theorem a_small (r : ℕ) (hr : r < 3) : a r = 0 := by
  show (aAux r).1 = 0
  rw [aAux]
  simp [hr]

theorem a_rec (n : ℕ) : a (n + 3) = n + 3 - a (a n) := by
  show (aAux (n + 3)).1 = n + 3 - (aAux (aAux n).1).1
  conv_lhs => rw [aAux]
  simp
  rfl

theorem a_closed : ∀ m r, r < 3 →
    a (3 * (m + 1) + r) = if G (m + 1) = G m then 3 * G (m + 1) else 3 * G (m + 1) + r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro r hr
    rcases m with _ | m
    · rw [show 3 * (0 + 1) + r = r + 3 by ring, a_rec r, a_small r hr, a_small 0 (by norm_num)]
      simp [G_zero, G_one]
      omega
    · rw [show 3 * (m + 1 + 1) + r = (3 * (m + 1) + r) + 3 by ring, a_rec (3 * (m + 1) + r),
        ih m (by omega) r hr]
      have e2 := G_succ (m + 1)
      have e1 := G_succ m
      have hst := G_step m
      have hle := G_le (m + 1)
      have hpos : 1 ≤ G (m + 1) := G_pos (by omega)
      obtain ⟨j, hj⟩ : ∃ j, G (m + 1) = j + 1 := ⟨G (m + 1) - 1, by omega⟩
      have ihj := ih j (by omega)
      have hstj := G_step j
      have hlej := G_le (j + 1)
      have ihj0 := ihj 0 (by norm_num)
      rw [Nat.add_zero] at ihj0
      have ihjr := ihj r hr
      rw [hj] at e2
      by_cases h1 : G (m + 1) = G m
      · rw [if_pos h1]
        rw [← h1, hj] at e1
        rw [hj, ihj0]
        split_ifs <;> omega
      · rw [if_neg h1]
        have hm : G m = j := by omega
        rw [hm] at e1
        rw [hj, ihjr]
        split_ifs <;> omega

/-- Kinds of consecutive blocks starting at block `k + 1` match the steps of `G`. -/
def KOK : List BlockKind → ℕ → Prop
  | [], _ => True
  | b :: rest, k => (b = BlockKind.dcc ↔ G (k + 1) = G k + 1) ∧ KOK rest (k + 1)

theorem expand_ok : ∀ (bs : List BlockKind) (k u v : ℕ), u = 3 * (k + 1) →
    v = 3 * (k + 1 + G k) → KOK bs k →
    (∀ e ∈ (expandBlocks bs u v).2.1, a e.1 = e.2) ∧ KOK (expandBlocks bs u v).1 (k + G k) ∧
    (expandBlocks bs u v).1.length + G k = bs.length + G (k + bs.length) := by
  intro bs
  induction bs with
  | nil =>
    intro k u v _ _ _
    simp [expandBlocks, KOK]
  | cons b rest ih =>
    intro k u v hu hv hk
    rw [KOK] at hk
    obtain ⟨hb, hrest⟩ := hk
    have hH := G_H k
    have hH1 := G_H (k + 1)
    have hst := G_step k
    have hA : ∀ c, v ≤ c → c < v + 3 → a c = u + (c - v) := by
      intro c h1 h2
      obtain ⟨r, hr, rfl⟩ : ∃ r, r < 3 ∧ c = v + r := ⟨c - v, by omega, by omega⟩
      rw [hv, hu, show 3 * (k + 1 + G k) + r = 3 * ((k + G k) + 1) + r by ring,
        a_closed (k + G k) r hr, if_neg (by omega)]
      omega
    cases b with
    | xxx =>
      have hne : ¬ G (k + 1) = G k + 1 := fun h => nomatch hb.2 h
      have hG : G (k + 1) = G k := by omega
      have ihr := ih (k + 1) (u + 3) (v + 3) (by omega) (by rw [hG]; omega) hrest
      rcases hr : expandBlocks rest (u + 3) (v + 3) with ⟨bs', es', w⟩
      rw [hr] at ihr
      obtain ⟨ih1, ih2, ih3⟩ := ihr
      simp only at ih3
      simp only [expandBlocks, hr]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | he
        · show a v = u
          rw [hA v (by omega) (by omega)]
          omega
        · show a (v + 1) = u + 1
          rw [hA (v + 1) (by omega) (by omega)]
          omega
        · show a (v + 2) = u + 2
          rw [hA (v + 2) (by omega) (by omega)]
          omega
        · exact ih1 e he
      · rw [KOK]
        refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, ?_⟩
        rw [show k + G k + 1 = k + 1 + G (k + 1) by omega]
        exact ih2
      · simp only [List.length_cons]
        rw [show k + (rest.length + 1) = k + 1 + rest.length by omega]
        omega
    | dcc =>
      have hG : G (k + 1) = G k + 1 := hb.1 rfl
      have ihr := ih (k + 1) (u + 3) (v + 6) (by omega) (by rw [hG]; omega) hrest
      have hH1' : G (k + G k + 1 + 1) = k + 1 := by
        rw [show k + G k + 1 + 1 = k + 1 + G (k + 1) by omega]
        exact hH1.1
      have hB : ∀ c, v + 3 ≤ c → c < v + 6 → a c = u := by
        intro c h1 h2
        obtain ⟨r, hr, rfl⟩ : ∃ r, r < 3 ∧ c = v + 3 + r := ⟨c - (v + 3), by omega, by omega⟩
        rw [hv, hu, show 3 * (k + 1 + G k) + 3 + r = 3 * ((k + G k + 1) + 1) + r by ring,
          a_closed (k + G k + 1) r hr, if_pos (by omega)]
        omega
      rcases hr : expandBlocks rest (u + 3) (v + 6) with ⟨bs', es', w⟩
      rw [hr] at ihr
      obtain ⟨ih1, ih2, ih3⟩ := ihr
      simp only at ih3
      simp only [expandBlocks, hr]
      refine ⟨?_, ?_, ?_⟩
      · intro e he
        simp only [List.mem_cons] at he
        rcases he with rfl | rfl | rfl | rfl | rfl | rfl | he
        · show a v = u
          rw [hA v (by omega) (by omega)]
          omega
        · show a (v + 1) = u + 1
          rw [hA (v + 1) (by omega) (by omega)]
          omega
        · show a (v + 2) = u + 2
          rw [hA (v + 2) (by omega) (by omega)]
          omega
        · exact hB (v + 3) (by omega) (by omega)
        · exact hB (v + 4) (by omega) (by omega)
        · exact hB (v + 5) (by omega) (by omega)
        · exact ih1 e he
      · rw [KOK, KOK]
        refine ⟨⟨fun _ => by omega, fun _ => rfl⟩, ⟨fun h => (nomatch h), fun h => by omega⟩, ?_⟩
        rw [show k + G k + 1 + 1 = k + 1 + G (k + 1) by omega]
        exact ih2
      · simp only [List.length_cons]
        rw [show k + (rest.length + 1) = k + 1 + rest.length by omega]
        omega

theorem tl_succ (d : ℕ) :
    (treeLevel (d + 1)).blocks = (expandBlocks (treeLevel d).blocks (treeLevel d).start
        ((treeLevel d).start + 3 * (treeLevel d).blocks.length)).1 ∧
    (treeLevel (d + 1)).start = (treeLevel d).start + 3 * (treeLevel d).blocks.length ∧
    (treeLevel (d + 1)).edges = (expandBlocks (treeLevel d).blocks (treeLevel d).start
        ((treeLevel d).start + 3 * (treeLevel d).blocks.length)).2.1 := by
  rcases h : expandBlocks (treeLevel d).blocks (treeLevel d).start
      ((treeLevel d).start + 3 * (treeLevel d).blocks.length) with ⟨x, y, z⟩
  simp [treeLevel, h]

theorem level_inv : ∀ d, ∃ k, (treeLevel d).start = 3 * (k + 1) ∧
    (treeLevel d).blocks.length = G k ∧ KOK (treeLevel d).blocks k ∧
    ∀ e ∈ (treeLevel d).edges, a e.1 = e.2 := by
  intro d
  induction d with
  | zero =>
    have h2 : G 2 = 1 := by
      have := G_succ 1
      rw [G_one, G_one] at this
      simpa using this
    have h6 : ∀ r, r < 3 → a (3 * (1 + 1) + r) = 3 := by
      intro r hr
      rw [a_closed 1 r hr, if_pos (by rw [h2, G_one]), h2]
    refine ⟨1, rfl, ?_, ?_, ?_⟩
    · show 1 = G 1
      rw [G_one]
    · show KOK [BlockKind.xxx] 1
      rw [KOK, KOK]
      refine ⟨⟨fun h => (nomatch h), fun h => by rw [h2, G_one] at h; omega⟩, trivial⟩
    · intro e he
      have he' : e = (6, 3) ∨ e = (7, 3) ∨ e = (8, 3) := by simpa [treeLevel] using he
      rcases he' with rfl | rfl | rfl
      · exact h6 0 (by norm_num)
      · exact h6 1 (by norm_num)
      · exact h6 2 (by norm_num)
  | succ d ih =>
    obtain ⟨k, hs, hl, hk, he⟩ := ih
    obtain ⟨t1, t2, t3⟩ := tl_succ d
    have hv : (treeLevel d).start + 3 * (treeLevel d).blocks.length = 3 * (k + 1 + G k) := by
      rw [hs, hl]
      ring
    rw [hv] at t1 t3
    obtain ⟨k1, k2, k3⟩ := expand_ok (treeLevel d).blocks k (treeLevel d).start
      (3 * (k + 1 + G k)) hs rfl hk
    refine ⟨k + G k, ?_, ?_, ?_, ?_⟩
    · rw [t2, hs, hl]
      ring
    · rw [t1]
      rw [hl] at k3
      omega
    · rw [t1]
      exact k2
    · rw [t3]
      exact k1

end OMA.A163874Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a163874.main := by
  intro d e he
  obtain ⟨k, _, _, _, h⟩ := OMA.A163874Proof.level_inv d
  exact h e he
