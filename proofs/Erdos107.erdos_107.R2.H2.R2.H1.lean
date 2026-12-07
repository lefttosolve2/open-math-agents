-- Credit: @longvvy
import OMAReductions.R_Erdos107_erdos_107_R2_H2_R2

/-!
Proof of `OMA.R_Erdos107_erdos_107_R2_H2_R2.H1` (Erdős–Szekeres `ES(5) = 9` for x-ordered
integer configurations `Q : Fin 9 → ℤ × ℤ`).

We induce the rank-3 signotope `σ i j k := decide (0 < det (Q i) (Q j) (Q k))`, verify the
Felsner–Weil monotonicity laws via the three positive-coefficient four-point Plücker syzygies
over `ℤ`, prove every 9-element abstract rank-3 signotope has a 5-element 4-tuple convex subset
(using sign-flip and order-reversal symmetries and a 115-leaf kernel-verified refutation tree),
and translate 4-tuple convexity back to avoidance of opposite chords at every interior point.
-/

namespace OMA.Erdos107_R2_H2_R2_H1_Proof

private abbrev QuadSig (x0 x1 x2 x3 : Bool) : Prop :=
  (x0 = x2 → x1 = x0) ∧ (x1 = x3 → x2 = x1) ∧ (x0 = x3 → x1 = x0)

private abbrev QuadConv (x0 x1 x2 x3 : Bool) : Prop :=
  x0 = x1 ∧ x2 = x3

private def IsSig (σ : Fin 9 → Fin 9 → Fin 9 → Bool) : Prop :=
  ∀ a b c d : Fin 9, a < b → b < c → c < d →
    QuadSig (σ a b c) (σ a b d) (σ a c d) (σ b c d)

private def HasConv5 (σ : Fin 9 → Fin 9 → Fin 9 → Bool) : Prop :=
  ∃ S : Finset (Fin 9), S.card = 5 ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S, a < b → b < c → c < d →
      QuadConv (σ a b c) (σ a b d) (σ a c d) (σ b c d)

private lemma u_not {x b : Bool} (h : x = b → False) : x = !b := by
  cases x <;> cases b <;> simp_all

private lemma fin_lt_of_blt {a b : Fin 9} (h : Nat.blt a.val b.val = true) : a < b :=
  Nat.le_of_ble_eq_true h

private lemma quad_lt {a b c d : Fin 9}
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val && Nat.blt c.val d.val) = true) :
    a < b ∧ b < c ∧ c < d := by
  simp only [Bool.and_eq_true] at ho
  exact ⟨fin_lt_of_blt ho.1.1, fin_lt_of_blt ho.1.2, fin_lt_of_blt ho.2⟩

private lemma pent_lt {a b c d e : Fin 9}
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val &&
      Nat.blt c.val d.val && Nat.blt d.val e.val) = true) :
    a < b ∧ b < c ∧ c < d ∧ d < e := by
  simp only [Bool.and_eq_true] at ho
  exact ⟨fin_lt_of_blt ho.1.1.1, fin_lt_of_blt ho.1.1.2, fin_lt_of_blt ho.1.2, fin_lt_of_blt ho.2⟩

private lemma sq0_bool {x0 x1 x2 x3 s : Bool}
    (hq : QuadSig x0 x1 x2 x3) (h1 : x0 = s) (h2 : x1 = !s) (h3 : x2 = s) : False := by
  revert x0 x1 x2 x3 s; decide

private lemma sq1_bool {x0 x1 x2 x3 s : Bool}
    (hq : QuadSig x0 x1 x2 x3) (h1 : x1 = s) (h2 : x2 = !s) (h3 : x3 = s) : False := by
  revert x0 x1 x2 x3 s; decide

private lemma sq2_bool {x0 x1 x2 x3 s : Bool}
    (hq : QuadSig x0 x1 x2 x3) (h1 : x0 = s) (h2 : x1 = !s) (h3 : x3 = s) : False := by
  revert x0 x1 x2 x3 s; decide

private lemma sq3_bool {x0 x1 x2 x3 s : Bool}
    (hq : QuadSig x0 x1 x2 x3) (h1 : x0 = s) (h2 : x2 = !s) (h3 : x3 = s) : False := by
  revert x0 x1 x2 x3 s; decide

private lemma sq0 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ)
    (a b c d : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val && Nat.blt c.val d.val) = true)
    (h1 : σ a b c = s) (h2 : σ a b d = !s) (h3 : σ a c d = s) : False := by
  obtain ⟨hab, hbc, hcd⟩ := quad_lt ho
  exact sq0_bool (hσ a b c d hab hbc hcd) h1 h2 h3

private lemma sq1 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ)
    (a b c d : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val && Nat.blt c.val d.val) = true)
    (h1 : σ a b d = s) (h2 : σ a c d = !s) (h3 : σ b c d = s) : False := by
  obtain ⟨hab, hbc, hcd⟩ := quad_lt ho
  exact sq1_bool (hσ a b c d hab hbc hcd) h1 h2 h3

private lemma sq2 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ)
    (a b c d : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val && Nat.blt c.val d.val) = true)
    (h1 : σ a b c = s) (h2 : σ a b d = !s) (h3 : σ b c d = s) : False := by
  obtain ⟨hab, hbc, hcd⟩ := quad_lt ho
  exact sq2_bool (hσ a b c d hab hbc hcd) h1 h2 h3

private lemma sq3 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ)
    (a b c d : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val && Nat.blt c.val d.val) = true)
    (h1 : σ a b c = s) (h2 : σ a c d = !s) (h3 : σ b c d = s) : False := by
  obtain ⟨hab, hbc, hcd⟩ := quad_lt ho
  exact sq3_bool (hσ a b c d hab hbc hcd) h1 h2 h3

private lemma hasConv5_of_five {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    {p0 p1 p2 p3 p4 : Fin 9}
    (h01 : p0 < p1) (h12 : p1 < p2) (h23 : p2 < p3) (h34 : p3 < p4)
    (hc0 : QuadConv (σ p0 p1 p2) (σ p0 p1 p3) (σ p0 p2 p3) (σ p1 p2 p3))
    (hc1 : QuadConv (σ p0 p1 p2) (σ p0 p1 p4) (σ p0 p2 p4) (σ p1 p2 p4))
    (hc2 : QuadConv (σ p0 p1 p3) (σ p0 p1 p4) (σ p0 p3 p4) (σ p1 p3 p4))
    (hc3 : QuadConv (σ p0 p2 p3) (σ p0 p2 p4) (σ p0 p3 p4) (σ p2 p3 p4))
    (hc4 : QuadConv (σ p1 p2 p3) (σ p1 p2 p4) (σ p1 p3 p4) (σ p2 p3 p4)) :
    HasConv5 σ := by
  refine ⟨({p0, p1, p2, p3, p4} : Finset (Fin 9)), ?_, ?_⟩
  · have h02 : p0 < p2 := h01.trans h12
    have h03 : p0 < p3 := h02.trans h23
    have h04 : p0 < p4 := h03.trans h34
    have h13 : p1 < p3 := h12.trans h23
    have h14 : p1 < p4 := h13.trans h34
    have h24 : p2 < p4 := h23.trans h34
    simp [h01.ne, h02.ne, h03.ne, h04.ne, h12.ne, h13.ne, h14.ne, h23.ne, h24.ne, h34.ne]
  · intro a ha b hb c hc d hd hab hbc hcd
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc hd
    have h01' : p0.val < p1.val := h01
    have h12' : p1.val < p2.val := h12
    have h23' : p2.val < p3.val := h23
    have h34' : p3.val < p4.val := h34
    have hab' : a.val < b.val := hab
    have hbc' : b.val < c.val := hbc
    have hcd' : c.val < d.val := hcd
    rcases ha with rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl <;>
    rcases hc with rfl | rfl | rfl | rfl | rfl <;>
    rcases hd with rfl | rfl | rfl | rfl | rfl <;>
    first | exact hc0 | exact hc1 | exact hc2 | exact hc3 | exact hc4 | omega

private lemma cp0_bool {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 s : Bool}
    (hs0 : QuadSig b012 b013 b023 b123)
    (hs1 : QuadSig b012 b014 b024 b124)
    (hs2 : QuadSig b013 b014 b034 b134)
    (hs3 : QuadSig b023 b024 b034 b234)
    (hs4 : QuadSig b123 b124 b134 b234)
    (h1 : b012 = s) (h2 : b123 = s) (h3 : b234 = s) :
    QuadConv b012 b013 b023 b123 ∧ QuadConv b012 b014 b024 b124 ∧
    QuadConv b013 b014 b034 b134 ∧ QuadConv b023 b024 b034 b234 ∧
    QuadConv b123 b124 b134 b234 := by
  simp only [QuadSig, QuadConv] at *
  grind

private lemma cp1_bool {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 s : Bool}
    (hs0 : QuadSig b012 b013 b023 b123)
    (hs1 : QuadSig b012 b014 b024 b124)
    (hs2 : QuadSig b013 b014 b034 b134)
    (hs3 : QuadSig b023 b024 b034 b234)
    (_hs4 : QuadSig b123 b124 b134 b234)
    (h1 : b014 = !s) (h2 : b023 = s) (h3 : b234 = s) :
    QuadConv b012 b013 b023 b123 ∧ QuadConv b012 b014 b024 b124 ∧
    QuadConv b013 b014 b034 b134 ∧ QuadConv b023 b024 b034 b234 ∧
    QuadConv b123 b124 b134 b234 := by
  have hb024 : b024 = s := h2 ▸ hs3.2.2 (h2.trans h3.symm)
  have hb034 : b034 = s := hb024 ▸ hs3.2.1 (hb024.trans h3.symm)
  have hb012 : b012 = !s := u_not (fun h => sq0_bool hs1 h h1 hb024)
  have hb013 : b013 = !s := u_not (fun h => sq0_bool hs2 h h1 hb034)
  have hb124 : b124 = s := by
    simpa using u_not (fun h => sq1_bool hs1 h1 (by simpa using hb024) h)
  have hb134 : b134 = s := by
    simpa using u_not (fun h => sq1_bool hs2 h1 (by simpa using hb034) h)
  have hb123 : b123 = s := by
    simpa using u_not (fun h => sq1_bool hs0 hb013 (by simpa using h2) h)
  exact ⟨⟨hb012.trans hb013.symm, h2.trans hb123.symm⟩,
    ⟨hb012.trans h1.symm, hb024.trans hb124.symm⟩,
    ⟨hb013.trans h1.symm, hb034.trans hb134.symm⟩,
    ⟨h2.trans hb024.symm, hb034.trans h3.symm⟩,
    ⟨hb123.trans hb124.symm, hb134.trans h3.symm⟩⟩

private lemma cp2_bool {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 s : Bool}
    (hs0 : QuadSig b012 b013 b023 b123)
    (hs1 : QuadSig b012 b014 b024 b124)
    (hs2 : QuadSig b013 b014 b034 b134)
    (hs3 : QuadSig b023 b024 b034 b234)
    (_hs4 : QuadSig b123 b124 b134 b234)
    (h1 : b013 = s) (h2 : b024 = !s) (h3 : b134 = s) :
    QuadConv b012 b013 b023 b123 ∧ QuadConv b012 b014 b024 b124 ∧
    QuadConv b013 b014 b034 b134 ∧ QuadConv b023 b024 b034 b234 ∧
    QuadConv b123 b124 b134 b234 := by
  have hb014 : b014 = s := h1 ▸ hs2.2.2 (h1.trans h3.symm)
  have hb034 : b034 = s := hb014 ▸ hs2.2.1 (hb014.trans h3.symm)
  have hb012 : b012 = s := by
    simpa using u_not (fun h => sq0_bool hs1 h (by simpa using hb014) h2)
  have hb124 : b124 = !s := u_not (fun h => sq1_bool hs1 hb014 h2 h)
  have hb234 : b234 = s := by
    simpa using u_not (fun h => sq1_bool hs3 h2 (by simpa using hb034) h)
  have hb023 : b023 = !s := u_not (fun h => sq0_bool hs3 h h2 hb034)
  have hb123 : b123 = !s := u_not (fun h => sq1_bool hs0 h1 hb023 h)
  exact ⟨⟨hb012.trans h1.symm, hb023.trans hb123.symm⟩,
    ⟨hb012.trans hb014.symm, h2.trans hb124.symm⟩,
    ⟨h1.trans hb014.symm, hb034.trans h3.symm⟩,
    ⟨hb023.trans h2.symm, hb034.trans hb234.symm⟩,
    ⟨hb123.trans hb124.symm, h3.trans hb234.symm⟩⟩

private lemma cp3_bool {b012 b013 b014 b023 b024 b034 b123 b124 b134 b234 s : Bool}
    (_hs0 : QuadSig b012 b013 b023 b123)
    (hs1 : QuadSig b012 b014 b024 b124)
    (hs2 : QuadSig b013 b014 b034 b134)
    (hs3 : QuadSig b023 b024 b034 b234)
    (hs4 : QuadSig b123 b124 b134 b234)
    (h1 : b012 = !s) (h2 : b034 = s) (h3 : b124 = !s) :
    QuadConv b012 b013 b023 b123 ∧ QuadConv b012 b014 b024 b124 ∧
    QuadConv b013 b014 b034 b134 ∧ QuadConv b023 b024 b034 b234 ∧
    QuadConv b123 b124 b134 b234 := by
  have hb014 : b014 = !s := h1 ▸ hs1.2.2 (h1.trans h3.symm)
  have hb024 : b024 = !s := hb014 ▸ hs1.2.1 (hb014.trans h3.symm)
  have hb013 : b013 = !s := u_not (fun h => sq0_bool hs2 h hb014 h2)
  have hb134 : b134 = s := by
    simpa using u_not (fun h => sq1_bool hs2 hb014 (by simpa using h2) h)
  have hb234 : b234 = s := by
    simpa using u_not (fun h => sq1_bool hs3 hb024 (by simpa using h2) h)
  have hb023 : b023 = !s := u_not (fun h => sq0_bool hs3 h hb024 h2)
  have hb123 : b123 = !s := u_not (fun h => sq0_bool hs4 h h3 hb134)
  exact ⟨⟨h1.trans hb013.symm, hb023.trans hb123.symm⟩,
    ⟨h1.trans hb014.symm, hb024.trans h3.symm⟩,
    ⟨hb013.trans hb014.symm, h2.trans hb134.symm⟩,
    ⟨hb023.trans hb024.symm, h2.trans hb234.symm⟩,
    ⟨hb123.trans h3.symm, hb134.trans hb234.symm⟩⟩

private lemma cp0 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ) (hno : ¬ HasConv5 σ)
    (a b c d e : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val &&
      Nat.blt c.val d.val && Nat.blt d.val e.val) = true)
    (h1 : σ a b c = s) (h2 : σ b c d = s) (h3 : σ c d e = s) : False := by
  obtain ⟨hab, hbc, hcd, hde⟩ := pent_lt ho
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := cp0_bool
    (hσ a b c d hab hbc hcd) (hσ a b c e hab hbc (hcd.trans hde))
    (hσ a b d e hab (hbc.trans hcd) hde) (hσ a c d e (hab.trans hbc) hcd hde)
    (hσ b c d e hbc hcd hde) h1 h2 h3
  exact hno (hasConv5_of_five hab hbc hcd hde hc0 hc1 hc2 hc3 hc4)

private lemma cp1 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ) (hno : ¬ HasConv5 σ)
    (a b c d e : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val &&
      Nat.blt c.val d.val && Nat.blt d.val e.val) = true)
    (h1 : σ a b e = !s) (h2 : σ a c d = s) (h3 : σ c d e = s) : False := by
  obtain ⟨hab, hbc, hcd, hde⟩ := pent_lt ho
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := cp1_bool
    (hσ a b c d hab hbc hcd) (hσ a b c e hab hbc (hcd.trans hde))
    (hσ a b d e hab (hbc.trans hcd) hde) (hσ a c d e (hab.trans hbc) hcd hde)
    (hσ b c d e hbc hcd hde) h1 h2 h3
  exact hno (hasConv5_of_five hab hbc hcd hde hc0 hc1 hc2 hc3 hc4)

private lemma cp2 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ) (hno : ¬ HasConv5 σ)
    (a b c d e : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val &&
      Nat.blt c.val d.val && Nat.blt d.val e.val) = true)
    (h1 : σ a b d = s) (h2 : σ a c e = !s) (h3 : σ b d e = s) : False := by
  obtain ⟨hab, hbc, hcd, hde⟩ := pent_lt ho
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := cp2_bool
    (hσ a b c d hab hbc hcd) (hσ a b c e hab hbc (hcd.trans hde))
    (hσ a b d e hab (hbc.trans hcd) hde) (hσ a c d e (hab.trans hbc) hcd hde)
    (hσ b c d e hbc hcd hde) h1 h2 h3
  exact hno (hasConv5_of_five hab hbc hcd hde hc0 hc1 hc2 hc3 hc4)

private lemma cp3 {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ) (hno : ¬ HasConv5 σ)
    (a b c d e : Fin 9) (s : Bool)
    (ho : (Nat.blt a.val b.val && Nat.blt b.val c.val &&
      Nat.blt c.val d.val && Nat.blt d.val e.val) = true)
    (h1 : σ a b c = !s) (h2 : σ a d e = s) (h3 : σ b c e = !s) : False := by
  obtain ⟨hab, hbc, hcd, hde⟩ := pent_lt ho
  obtain ⟨hc0, hc1, hc2, hc3, hc4⟩ := cp3_bool
    (hσ a b c d hab hbc hcd) (hσ a b c e hab hbc (hcd.trans hde))
    (hσ a b d e hab (hbc.trans hcd) hde) (hσ a c d e (hab.trans hbc) hcd hde)
    (hσ b c d e hbc hcd hde) h1 h2 h3
  exact hno (hasConv5_of_five hab hbc hcd hde hc0 hc1 hc2 hc3 hc4)

private lemma refute_1
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h015 : σ 0 1 5 = true)
    (h025 : σ 0 2 5 = true)
    (h034 : σ 0 3 4 = true)
    (h035 : σ 0 3 5 = true)
    (h156 : σ 1 5 6 = false)
    (h345 : σ 3 4 5 = true)
    (h456 : σ 4 5 6 = false)
    (h457 : σ 4 5 7 = false)
    (h458 : σ 4 5 8 = false) : False :=
  match h256 : σ 2 5 6 with
  | true =>
    let h026 : σ 0 2 6 = true := u_not (fun h => sq2 hσ 0 2 5 6 true rfl h025 h h256)
    let h126 : σ 1 2 6 = false := u_not (fun h => sq1 hσ 1 2 5 6 true rfl h h156 h256)
    let h125 : σ 1 2 5 = false := u_not (fun h => sq2 hσ 1 2 5 6 true rfl h h126 h256)
    let h246 : σ 2 4 6 = true := u_not (fun h => sq1 hσ 2 4 5 6 false rfl h h256 h456)
    let h036 : σ 0 3 6 = true := u_not (fun h => cp2 hσ hno 0 2 3 5 6 true rfl h025 h h256)
    let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 2 5 6 7 true rfl h025 h256)
    let h568 : σ 5 6 8 = false := u_not (cp0 hσ hno 0 2 5 6 8 true rfl h025 h256)
    let h124 : σ 1 2 4 = false := u_not (fun h => sq2 hσ 1 2 4 6 true rfl h h126 h246)
    let h134 : σ 1 3 4 = false := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h125 h h345)
    let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 1 4 5 6 7 false rfl h h456 h567)
    let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 1 5 6 7 8 false rfl h156 h567)
    let h478 : σ 4 7 8 = false := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h456 h h568)
    let h247 : σ 2 4 7 = true := u_not (fun h => cp0 hσ hno 1 2 4 7 8 false rfl h124 h h478)
    let h347 : σ 3 4 7 = true := u_not (fun h => cp0 hσ hno 1 3 4 7 8 false rfl h134 h h478)
    let h267 : σ 2 6 7 = false := u_not (fun h => cp0 hσ hno 0 2 6 7 8 true rfl h026 h h678)
    let h367 : σ 3 6 7 = false := u_not (fun h => cp0 hσ hno 0 3 6 7 8 true rfl h036 h h678)
    let h236 : σ 2 3 6 = true := u_not (fun h => cp2 hσ hno 2 3 4 6 7 false rfl h h247 h367)
    let h234 : σ 2 3 4 = false := u_not (fun h => cp3 hσ hno 2 3 4 6 7 false rfl h h267 h347)
    let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h347 h h567)
    let h123 : σ 1 2 3 = false := u_not (fun h => sq2 hσ 1 2 3 6 true rfl h h126 h236)
    let h024 : σ 0 2 4 = true := u_not (fun h => sq1 hσ 0 2 3 4 false rfl h h034 h234)
    let h023 : σ 0 2 3 = true := u_not (fun h => sq2 hσ 0 2 3 4 false rfl h h024 h234)
    let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 0 2 3 5 6 true rfl h023 h h356)
    cp3 hσ hno 1 2 3 4 5 true rfl h123 h145 h235
  | false =>
    match h356 : σ 3 5 6 with
    | true =>
      let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 3 5 6 7 true rfl h035 h356)
      let h568 : σ 5 6 8 = false := u_not (cp0 hσ hno 0 3 5 6 8 true rfl h035 h356)
      let h127 : σ 1 2 7 = false := u_not (fun h => cp1 hσ hno 1 2 5 6 7 false rfl h h156 h567)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 2 4 5 6 7 false rfl h h456 h567)
      let h247 : σ 2 4 7 = false := u_not (fun h => cp1 hσ hno 2 4 5 6 7 false rfl h h256 h567)
      let h278 : σ 2 7 8 = false := u_not (fun h => cp3 hσ hno 2 5 6 7 8 true rfl h256 h h568)
      let h478 : σ 4 7 8 = false := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h456 h h568)
      let h012 : σ 0 1 2 = true := u_not (fun h => cp0 hσ hno 0 1 2 7 8 false rfl h h127 h278)
      let h124 : σ 1 2 4 = false := u_not (fun h => cp0 hσ hno 0 1 2 4 5 true rfl h012 h h245)
      cp0 hσ hno 1 2 4 7 8 false rfl h124 h247 h478
    | false =>
      match h567 : σ 5 6 7 with
      | true =>
        match h346 : σ 3 4 6 with
        | true =>
          let h056 : σ 0 5 6 = true := u_not (fun h => cp3 hσ hno 0 3 4 5 6 false rfl h034 h h346)
          let h467 : σ 4 6 7 = false := u_not (cp0 hσ hno 0 3 4 6 7 true rfl h034 h346)
          let h134 : σ 1 3 4 = false := u_not (fun h => cp3 hσ hno 1 3 4 5 6 false rfl h h156 h346)
          let h234 : σ 2 3 4 = false := u_not (fun h => cp3 hσ hno 2 3 4 5 6 false rfl h h256 h346)
          let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 0 5 6 7 8 true rfl h056 h567)
          let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h h467 h678)
          let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h h467 h678)
          let h014 : σ 0 1 4 = true := u_not (fun h => sq1 hσ 0 1 3 4 false rfl h h034 h134)
          let h024 : σ 0 2 4 = true := u_not (fun h => sq1 hσ 0 2 3 4 false rfl h h034 h234)
          let h023 : σ 0 2 3 = true := u_not (fun h => sq2 hσ 0 2 3 4 false rfl h h024 h234)
          let h124 : σ 1 2 4 = false := u_not (fun h => cp3 hσ hno 1 2 4 5 6 false rfl h h156 h246)
          let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
          let h012 : σ 0 1 2 = true := u_not (fun h => sq2 hσ 0 1 2 4 false rfl h h014 h124)
          let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 5 true rfl h012 h h235)
          let h236 : σ 2 3 6 = true := u_not (cp3 hσ hno 1 2 3 4 6 true rfl h123 h146)
          let h348 : σ 3 4 8 = true := u_not (cp0 hσ hno 1 2 3 4 8 false rfl h123 h234)
          let h367 : σ 3 6 7 = false := u_not (cp0 hσ hno 0 2 3 6 7 true rfl h023 h236)
          cp1 hσ hno 3 4 6 7 8 false rfl h348 h367 h678
        | false =>
          match h125 : σ 1 2 5 with
          | true =>
            match h235 : σ 2 3 5 with
            | true =>
              let h245 : σ 2 4 5 = true := u_not (fun h => sq1 hσ 2 3 4 5 true rfl h235 h h345)
              match h246 : σ 2 4 6 with
              | true =>
                let h124 : σ 1 2 4 = false := u_not (fun h => cp3 hσ hno 1 2 4 5 6 false rfl h h156 h246)
                let h012 : σ 0 1 2 = true := u_not (fun h => cp3 hσ hno 0 1 2 3 4 true rfl h h034 h124)
                let h257 : σ 2 5 7 = false := u_not (cp0 hσ hno 0 1 2 5 7 true rfl h012 h125)
                let h258 : σ 2 5 8 = false := u_not (cp0 hσ hno 0 1 2 5 8 true rfl h012 h125)
                let h467 : σ 4 6 7 = false := u_not (cp2 hσ hno 2 4 5 6 7 true rfl h246 h257)
                let h468 : σ 4 6 8 = false := u_not (cp2 hσ hno 2 4 5 6 8 true rfl h246 h258)
                let h134 : σ 1 3 4 = true := u_not (fun h => cp0 hσ hno 1 3 4 6 7 false rfl h h346 h467)
                let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 3 4 6 7 8 false rfl h346 h467)
                let h378 : σ 3 7 8 = false := u_not (fun h => cp3 hσ hno 3 4 6 7 8 true rfl h346 h h468)
                let h013 : σ 0 1 3 = false := u_not (fun h => cp0 hσ hno 0 1 3 4 5 true rfl h h134 h345)
                let h056 : σ 0 5 6 = false := u_not (fun h => cp0 hσ hno 0 5 6 7 8 true rfl h h567 h678)
                let h267 : σ 2 6 7 = false := u_not (fun h => cp1 hσ hno 2 5 6 7 8 true rfl h258 h h678)
                let h137 : σ 1 3 7 = true := u_not (fun h => cp0 hσ hno 0 1 3 7 8 false rfl h013 h h378)
                let h126 : σ 1 2 6 = false := u_not (cp3 hσ hno 0 1 2 5 6 false rfl h012 h056)
                cp2 hσ hno 1 2 3 6 7 false rfl h126 h137 h267
              | false =>
                match h012 : σ 0 1 2 with
                | true =>
                  let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 5 true rfl h012 h h235)
                  let h124 : σ 1 2 4 = false := u_not (fun h => cp0 hσ hno 0 1 2 4 5 true rfl h012 h h245)
                  let h257 : σ 2 5 7 = false := u_not (cp0 hσ hno 0 1 2 5 7 true rfl h012 h125)
                  let h258 : σ 2 5 8 = false := u_not (cp0 hσ hno 0 1 2 5 8 true rfl h012 h125)
                  let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 6 false rfl h123 h h346)
                  let h136 : σ 1 3 6 = false := u_not (fun h => cp2 hσ hno 1 2 3 4 6 false rfl h124 h h246)
                  let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 1 2 4 6 7 false rfl h124 h246)
                  let h347 : σ 3 4 7 = false := u_not (cp3 hσ hno 2 3 4 5 7 false rfl h234 h257)
                  let h023 : σ 0 2 3 = false := u_not (fun h => cp0 hσ hno 0 2 3 4 5 true rfl h h234 h345)
                  let h678 : σ 6 7 8 = false := u_not (cp1 hσ hno 4 5 6 7 8 true rfl h458 h467)
                  let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 1 3 6 7 8 false rfl h136 h h678)
                  let h236 : σ 2 3 6 = false := u_not (fun h => cp2 hσ hno 2 3 5 6 7 true rfl h h257 h367)
                  let h016 : σ 0 1 6 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 6 false rfl h h023 h236)
                  let h368 : σ 3 6 8 = true := u_not (cp0 hσ hno 0 2 3 6 8 false rfl h023 h236)
                  let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
                  let h478 : σ 4 7 8 = true := u_not (cp2 hσ hno 3 4 6 7 8 false rfl h347 h368)
                  let h247 : σ 2 4 7 = true := u_not (cp3 hσ hno 1 2 4 6 7 true rfl h124 h167)
                  cp2 hσ hno 2 4 5 7 8 true rfl h247 h258 h478
                | false =>
                  let h124 : σ 1 2 4 = true := u_not (cp3 hσ hno 0 1 2 3 4 true rfl h012 h034)
                  let h678 : σ 6 7 8 = false := u_not (hsym h012)
                  match h013 : σ 0 1 3 with
                  | true =>
                    let h023 : σ 0 2 3 = true := u_not (sq0 hσ 0 1 2 3 false rfl h012 h013)
                    let h134 : σ 1 3 4 = false := u_not (fun h => cp0 hσ hno 0 1 3 4 5 true rfl h013 h h345)
                    let h234 : σ 2 3 4 = false := u_not (fun h => cp0 hσ hno 0 2 3 4 5 true rfl h023 h h345)
                    let h126 : σ 1 2 6 = false := u_not (fun h => cp1 hσ hno 1 2 3 4 6 false rfl h h134 h346)
                    let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 1 3 4 6 8 false rfl h134 h346)
                    let h267 : σ 2 6 7 = true := u_not (cp0 hσ hno 0 1 2 6 7 false rfl h012 h126)
                    let h268 : σ 2 6 8 = true := u_not (cp0 hσ hno 0 1 2 6 8 false rfl h012 h126)
                    let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                    let h347 : σ 3 4 7 = true := u_not (cp3 hσ hno 2 3 4 6 7 true rfl h234 h267)
                    let h157 : σ 1 5 7 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h015 h h578)
                    let h478 : σ 4 7 8 = false := u_not (cp0 hσ hno 0 3 4 7 8 true rfl h034 h347)
                    let h247 : σ 2 4 7 = false := u_not (cp3 hσ hno 1 2 4 5 7 false rfl h124 h157)
                    cp2 hσ hno 2 4 6 7 8 false rfl h247 h268 h478
                  | false =>
                    let h134 : σ 1 3 4 = true := u_not (sq3 hσ 0 1 3 4 false rfl h013 h034)
                    match h023 : σ 0 2 3 with
                    | true =>
                      let h123 : σ 1 2 3 = true := u_not (sq1 hσ 0 1 2 3 false rfl h013 h023)
                      let h234 : σ 2 3 4 = false := u_not (fun h => cp0 hσ hno 0 2 3 4 5 true rfl h023 h h345)
                      let h236 : σ 2 3 6 = false := u_not (cp3 hσ hno 1 2 3 5 6 false rfl h123 h156)
                      let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 2 3 4 6 8 false rfl h234 h346)
                      let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 2 3 6 7 8 false rfl h236 h h678)
                      let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                      let h157 : σ 1 5 7 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h015 h h578)
                      let h347 : σ 3 4 7 = false := u_not (cp3 hσ hno 1 3 4 5 7 false rfl h134 h157)
                      let h136 : σ 1 3 6 = false := u_not (fun h => cp2 hσ hno 1 3 5 6 7 true rfl h h157 h367)
                      let h267 : σ 2 6 7 = false := u_not (fun h => cp3 hσ hno 2 3 4 6 7 true rfl h234 h h347)
                      let h026 : σ 0 2 6 = false := u_not (fun h => cp2 hσ hno 0 1 2 3 6 false rfl h013 h h136)
                      cp0 hσ hno 0 2 6 7 8 false rfl h026 h267 h678
                    | false =>
                      let h234 : σ 2 3 4 = true := u_not (sq3 hσ 0 2 3 4 false rfl h023 h034)
                      let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 1 2 3 4 5 true rfl h h234 h345)
                      let h236 : σ 2 3 6 = true := u_not (cp0 hσ hno 0 1 2 3 6 false rfl h012 h123)
                      let h238 : σ 2 3 8 = true := u_not (cp0 hσ hno 0 1 2 3 8 false rfl h012 h123)
                      let h468 : σ 4 6 8 = true := u_not (cp1 hσ hno 2 3 4 6 8 false rfl h238 h246)
                      let h267 : σ 2 6 7 = true := u_not (fun h => cp1 hσ hno 2 3 6 7 8 false rfl h238 h h678)
                      let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                      let h157 : σ 1 5 7 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h015 h h578)
                      let h257 : σ 2 5 7 = false := u_not (fun h => cp0 hσ hno 0 2 5 7 8 true rfl h025 h h578)
                      let h126 : σ 1 2 6 = false := u_not (fun h => cp2 hσ hno 1 2 5 6 7 true rfl h h157 h267)
                      let h367 : σ 3 6 7 = false := u_not (cp2 hσ hno 2 3 5 6 7 true rfl h236 h257)
                      let h036 : σ 0 3 6 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 6 true rfl h012 h h126)
                      cp0 hσ hno 0 3 6 7 8 false rfl h036 h367 h678
            | false =>
              let h234 : σ 2 3 4 = false := u_not (fun h => sq2 hσ 2 3 4 5 true rfl h h235 h345)
              let h236 : σ 2 3 6 = false := u_not (fun h => sq0 hσ 2 3 5 6 false rfl h235 h h256)
              let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 2 3 4 6 7 false rfl h234 h346)
              let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 2 3 4 6 8 false rfl h234 h346)
              let h678 : σ 6 7 8 = false := u_not (cp1 hσ hno 4 5 6 7 8 true rfl h458 h467)
              let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
              let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 2 3 6 7 8 false rfl h236 h h678)
              let h157 : σ 1 5 7 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h015 h h578)
              let h357 : σ 3 5 7 = false := u_not (fun h => cp0 hσ hno 0 3 5 7 8 true rfl h035 h h578)
              let h136 : σ 1 3 6 = false := u_not (fun h => cp2 hσ hno 1 3 5 6 7 true rfl h h157 h367)
              let h267 : σ 2 6 7 = false := u_not (fun h => cp3 hσ hno 2 3 5 6 7 true rfl h235 h h357)
              let h026 : σ 0 2 6 = true := u_not (fun h => cp0 hσ hno 0 2 6 7 8 false rfl h h267 h678)
              let h126 : σ 1 2 6 = true := u_not (fun h => cp0 hσ hno 1 2 6 7 8 false rfl h h267 h678)
              let h013 : σ 0 1 3 = true := u_not (fun h => cp2 hσ hno 0 1 2 3 6 false rfl h h026 h136)
              let h134 : σ 1 3 4 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 6 false rfl h126 h h346)
              cp0 hσ hno 0 1 3 4 5 true rfl h013 h134 h345
          | false =>
            let h126 : σ 1 2 6 = false := u_not (fun h => sq0 hσ 1 2 5 6 false rfl h125 h h156)
            let h134 : σ 1 3 4 = false := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h125 h h345)
            let h136 : σ 1 3 6 = false := u_not (fun h => cp2 hσ hno 1 2 3 5 6 false rfl h125 h h256)
            let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 1 3 4 6 7 false rfl h134 h346)
            let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 1 3 4 6 8 false rfl h134 h346)
            let h678 : σ 6 7 8 = false := u_not (cp1 hσ hno 4 5 6 7 8 true rfl h458 h467)
            let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
            let h267 : σ 2 6 7 = true := u_not (fun h => cp0 hσ hno 1 2 6 7 8 false rfl h126 h h678)
            let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 1 3 6 7 8 false rfl h136 h h678)
            let h257 : σ 2 5 7 = false := u_not (fun h => cp0 hσ hno 0 2 5 7 8 true rfl h025 h h578)
            let h357 : σ 3 5 7 = false := u_not (fun h => cp0 hσ hno 0 3 5 7 8 true rfl h035 h h578)
            let h235 : σ 2 3 5 = true := u_not (fun h => cp3 hσ hno 2 3 5 6 7 true rfl h h267 h357)
            let h236 : σ 2 3 6 = false := u_not (fun h => cp2 hσ hno 2 3 5 6 7 true rfl h h257 h367)
            let h167 : σ 1 6 7 = false := u_not (fun h => cp3 hσ hno 1 2 5 6 7 true rfl h125 h h257)
            let h123 : σ 1 2 3 = false := u_not (fun h => sq2 hσ 1 2 3 5 true rfl h h125 h235)
            let h016 : σ 0 1 6 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h h167 h678)
            let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 6 false rfl h123 h h346)
            let h023 : σ 0 2 3 = true := u_not (fun h => cp1 hσ hno 0 1 2 3 6 false rfl h016 h h236)
            cp0 hσ hno 0 2 3 4 5 true rfl h023 h234 h345
      | false =>
        let h467 : σ 4 6 7 = false := u_not (fun h => sq1 hσ 4 5 6 7 false rfl h457 h h567)
        let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 1 2 5 6 7 false rfl h h256 h567)
        let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 1 5 6 7 8 false rfl h156 h567)
        let h235 : σ 2 3 5 = true := u_not (fun h => cp0 hσ hno 2 3 5 6 7 false rfl h h356 h567)
        let h237 : σ 2 3 7 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 7 false rfl h h256 h567)
        let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 2 4 5 6 7 false rfl h h456 h567)
        let h347 : σ 3 4 7 = false := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h h356 h567)
        let h012 : σ 0 1 2 = true := u_not (fun h => hsym h h678)
        let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 5 true rfl h012 h h235)
        let h378 : σ 3 7 8 = true := u_not (cp0 hσ hno 1 2 3 7 8 false rfl h123 h237)
        let h124 : σ 1 2 4 = false := u_not (fun h => cp0 hσ hno 0 1 2 4 5 true rfl h012 h h245)
        let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 7 false rfl h123 h h347)
        let h258 : σ 2 5 8 = false := u_not (cp0 hσ hno 0 1 2 5 8 true rfl h012 h125)
        let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 7 false rfl h124 h h467)
        let h346 : σ 3 4 6 = false := u_not (cp3 hσ hno 2 3 4 5 6 false rfl h234 h256)
        let h468 : σ 4 6 8 = false := u_not (cp2 hσ hno 2 4 5 6 8 true rfl h246 h258)
        cp3 hσ hno 3 4 6 7 8 true rfl h346 h378 h468

private lemma refute_2
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h234 : σ 2 3 4 = true)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h347 : σ 3 4 7 = true)
    (h348 : σ 3 4 8 = true) : False :=
  let h235 : σ 2 3 5 = true := u_not (fun h => sq2 hσ 2 3 4 5 true rfl h234 h h345)
  let h236 : σ 2 3 6 = true := u_not (fun h => sq2 hσ 2 3 4 6 true rfl h234 h h346)
  let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 2 3 4 5 6 true rfl h234 h345)
  let h256 : σ 2 5 6 = true := u_not (fun h => cp3 hσ hno 2 3 4 5 6 false rfl h234 h h346)
  let h467 : σ 4 6 7 = false := u_not (cp0 hσ hno 2 3 4 6 7 true rfl h234 h346)
  let h267 : σ 2 6 7 = true := u_not (fun h => cp3 hσ hno 2 3 4 6 7 false rfl h234 h h347)
  let h478 : σ 4 7 8 = false := u_not (cp0 hσ hno 2 3 4 7 8 true rfl h234 h347)
  let h278 : σ 2 7 8 = true := u_not (fun h => cp3 hσ hno 2 3 4 7 8 false rfl h234 h h348)
  match h012 : σ 0 1 2 with
  | true =>
    let h126 : σ 1 2 6 = false := u_not (fun h => cp0 hσ hno 0 1 2 6 7 true rfl h012 h h267)
    let h127 : σ 1 2 7 = false := u_not (fun h => cp0 hσ hno 0 1 2 7 8 true rfl h012 h h278)
    match h025 : σ 0 2 5 with
    | true =>
      let h026 : σ 0 2 6 = true := u_not (fun h => sq2 hσ 0 2 5 6 true rfl h025 h h256)
      let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 2 5 6 7 true rfl h025 h256)
      let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 0 2 6 7 8 true rfl h026 h267)
      cp0 hσ hno 4 5 6 7 8 false rfl h456 h567 h678
    | false =>
      match h014 : σ 0 1 4 with
      | true =>
        let h145 : σ 1 4 5 = false := u_not (cp2 hσ hno 0 1 2 4 5 true rfl h014 h025)
        let h146 : σ 1 4 6 = false := u_not (fun h => sq2 hσ 1 4 5 6 false rfl h145 h h456)
        let h567 : σ 5 6 7 = true := u_not (cp0 hσ hno 1 4 5 6 7 false rfl h145 h456)
        let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 1 4 6 7 8 false rfl h146 h467)
        cp0 hσ hno 2 5 6 7 8 true rfl h256 h567 h678
      | false =>
        let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 7 false rfl h014 h h467)
        let h147 : σ 1 4 7 = true := u_not (fun h => cp0 hσ hno 0 1 4 7 8 false rfl h014 h h478)
        match h013 : σ 0 1 3 with
        | true =>
          let h135 : σ 1 3 5 = false := u_not (cp2 hσ hno 0 1 2 3 5 true rfl h013 h025)
          let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 1 3 4 5 6 false rfl h135 h146)
          let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 2 3 5 6 7 true rfl h235 h356)
          let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 4 5 6 7 8 false rfl h456 h567)
          let h026 : σ 0 2 6 = false := u_not (fun h => cp0 hσ hno 0 2 6 7 8 true rfl h h267 h678)
          let h367 : σ 3 6 7 = false := u_not (fun h => cp0 hσ hno 2 3 6 7 8 true rfl h236 h h678)
          let h136 : σ 1 3 6 = false := u_not (cp2 hσ hno 0 1 2 3 6 true rfl h013 h026)
          cp2 hσ hno 1 3 4 6 7 false rfl h136 h147 h367
        | false =>
          match h015 : σ 0 1 5 with
          | true =>
            let h135 : σ 1 3 5 = true := u_not (sq2 hσ 0 1 3 5 false rfl h013 h015)
            let h356 : σ 3 5 6 = false := u_not (cp1 hσ hno 1 2 3 5 6 true rfl h126 h135)
            let h357 : σ 3 5 7 = false := u_not (cp1 hσ hno 1 2 3 5 7 true rfl h127 h135)
            let h567 : σ 5 6 7 = true := u_not (cp1 hσ hno 3 4 5 6 7 false rfl h347 h356)
            let h578 : σ 5 7 8 = true := u_not (cp1 hσ hno 3 4 5 7 8 false rfl h348 h357)
            let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 2 5 6 7 8 true rfl h256 h567)
            let h157 : σ 1 5 7 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h015 h h578)
            let h046 : σ 0 4 6 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h h467 h678)
            let h367 : σ 3 6 7 = true := u_not (fun h => cp1 hσ hno 3 4 6 7 8 false rfl h348 h h678)
            let h136 : σ 1 3 6 = false := u_not (fun h => cp2 hσ hno 1 3 5 6 7 true rfl h h157 h367)
            cp3 hσ hno 0 1 3 4 6 true rfl h013 h046 h136
          | false =>
            match h016 : σ 0 1 6 with
            | true =>
              let h156 : σ 1 5 6 = true := u_not (sq2 hσ 0 1 5 6 false rfl h015 h016)
              let h045 : σ 0 4 5 = true := u_not (fun h => cp1 hσ hno 0 1 4 5 6 false rfl h016 h h456)
              let h567 : σ 5 6 7 = false := u_not (cp1 hσ hno 1 2 5 6 7 true rfl h127 h156)
              let h135 : σ 1 3 5 = true := u_not (cp3 hσ hno 0 1 3 4 5 true rfl h013 h045)
              let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h347 h h567)
              cp1 hσ hno 1 2 3 5 6 true rfl h126 h135 h356
            | false =>
              match h035 : σ 0 3 5 with
              | true =>
                let h356 : σ 3 5 6 = false := u_not (cp1 hσ hno 0 1 3 5 6 true rfl h016 h035)
                let h567 : σ 5 6 7 = true := u_not (cp1 hσ hno 3 4 5 6 7 false rfl h347 h356)
                let h156 : σ 1 5 6 = false := u_not (fun h => cp1 hσ hno 1 2 5 6 7 true rfl h127 h h567)
                let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 2 5 6 7 8 true rfl h256 h567)
                let h046 : σ 0 4 6 = false := u_not (fun h => cp2 hσ hno 0 1 4 5 6 false rfl h015 h h156)
                cp0 hσ hno 0 4 6 7 8 false rfl h046 h467 h678
              | false =>
                match h045 : σ 0 4 5 with
                | true =>
                  let h135 : σ 1 3 5 = true := u_not (cp3 hσ hno 0 1 3 4 5 true rfl h013 h045)
                  let h356 : σ 3 5 6 = false := u_not (cp1 hσ hno 1 2 3 5 6 true rfl h126 h135)
                  let h046 : σ 0 4 6 = false := u_not (fun h => cp2 hσ hno 0 3 4 5 6 false rfl h035 h h356)
                  let h567 : σ 5 6 7 = true := u_not (cp0 hσ hno 0 3 5 6 7 false rfl h035 h356)
                  let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 0 4 6 7 8 false rfl h046 h467)
                  cp0 hσ hno 2 5 6 7 8 true rfl h256 h567 h678
                | false =>
                  let h046 : σ 0 4 6 = false := u_not (fun h => sq2 hσ 0 4 5 6 false rfl h045 h h456)
                  let h567 : σ 5 6 7 = true := u_not (cp0 hσ hno 0 4 5 6 7 false rfl h045 h456)
                  let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 0 4 6 7 8 false rfl h046 h467)
                  cp0 hσ hno 2 5 6 7 8 true rfl h256 h567 h678
  | false =>
    let h678 : σ 6 7 8 = false := u_not (hsym h012)
    let h046 : σ 0 4 6 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h h467 h678)
    let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
    let h045 : σ 0 4 5 = true := u_not (fun h => sq2 hσ 0 4 5 6 false rfl h h046 h456)
    let h125 : σ 1 2 5 = false := u_not (fun h => cp0 hσ hno 1 2 5 6 7 true rfl h h256 h567)
    cp3 hσ hno 0 1 2 4 5 true rfl h012 h045 h125

private lemma refute_3
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (h234 : σ 2 3 4 = false)
    (h236 : σ 2 3 6 = true)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h348 : σ 3 4 8 = true)
    (h367 : σ 3 6 7 = true) : False :=
  let h246 : σ 2 4 6 = true := u_not (sq0 hσ 2 3 4 6 false rfl h234 h236)
  let h237 : σ 2 3 7 = true := u_not (fun h => sq2 hσ 2 3 6 7 true rfl h236 h h367)
  let h267 : σ 2 6 7 = true := u_not (fun h => sq3 hσ 2 3 6 7 true rfl h236 h h367)
  let h023 : σ 0 2 3 = false := u_not (fun h => cp0 hσ hno 0 2 3 6 7 true rfl h h236 h367)
  let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 1 2 3 6 7 true rfl h h236 h367)
  let h257 : σ 2 5 7 = true := u_not (fun h => cp2 hσ hno 2 3 5 6 7 true rfl h236 h h367)
  let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 2 3 6 7 8 true rfl h236 h367)
  let h014 : σ 0 1 4 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 4 false rfl h h023 h234)
  let h012 : σ 0 1 2 = true := u_not (fun h => cp0 hσ hno 0 1 2 3 4 false rfl h h123 h234)
  let h125 : σ 1 2 5 = false := u_not (fun h => cp0 hσ hno 0 1 2 5 7 true rfl h012 h h257)
  let h126 : σ 1 2 6 = false := u_not (fun h => cp0 hσ hno 0 1 2 6 7 true rfl h012 h h267)
  match h025 : σ 0 2 5 with
  | true =>
    let h145 : σ 1 4 5 = true := u_not (cp2 hσ hno 0 1 2 4 5 false rfl h014 h025)
    let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 0 2 5 7 8 true rfl h025 h257)
    let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 2 4 5 6 true rfl h126 h145)
    let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
    let h256 : σ 2 5 6 = false := u_not (fun h => cp0 hσ hno 0 2 5 6 7 true rfl h025 h h567)
    let h146 : σ 1 4 6 = false := u_not (fun h => cp2 hσ hno 1 2 4 5 6 false rfl h125 h h256)
    let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 1 4 6 8 false rfl h014 h146)
    let h278 : σ 2 7 8 = true := u_not (fun h => cp3 hσ hno 2 4 6 7 8 false rfl h246 h h468)
    let h457 : σ 4 5 7 = true := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h h468 h578)
    let h127 : σ 1 2 7 = false := u_not (fun h => cp0 hσ hno 0 1 2 7 8 true rfl h012 h h278)
    cp1 hσ hno 1 2 4 5 7 true rfl h127 h145 h457
  | false =>
    match h127 : σ 1 2 7 with
    | true =>
      let h278 : σ 2 7 8 = false := u_not (cp0 hσ hno 0 1 2 7 8 true rfl h012 h127)
      let h378 : σ 3 7 8 = false := u_not (sq3 hσ 2 3 7 8 true rfl h237 h278)
      let h468 : σ 4 6 8 = false := u_not (cp3 hσ hno 2 4 6 7 8 false rfl h246 h278)
      let h458 : σ 4 5 8 = false := u_not (cp3 hσ hno 3 4 5 7 8 false rfl h345 h378)
      let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 8 false rfl h014 h h468)
      let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 8 false rfl h014 h h458)
      let h256 : σ 2 5 6 = true := u_not (cp2 hσ hno 1 2 4 5 6 false rfl h125 h146)
      let h235 : σ 2 3 5 = true := u_not (cp3 hσ hno 1 2 3 4 5 true rfl h123 h145)
      let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 2 4 5 6 true rfl h126 h145)
      let h568 : σ 5 6 8 = false := u_not (cp3 hσ hno 2 5 6 7 8 false rfl h256 h278)
      let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
      let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 8 false rfl h348 h h568)
      cp0 hσ hno 2 3 5 6 7 true rfl h235 h356 h567
    | false =>
      let h136 : σ 1 3 6 = false := u_not (fun h => cp1 hσ hno 1 2 3 6 7 true rfl h127 h h367)
      match h013 : σ 0 1 3 with
      | true =>
        let h135 : σ 1 3 5 = false := u_not (cp2 hσ hno 0 1 2 3 5 true rfl h013 h025)
        match h015 : σ 0 1 5 with
        | true =>
          let h145 : σ 1 4 5 = true := u_not (sq2 hσ 0 1 4 5 false rfl h014 h015)
          let h235 : σ 2 3 5 = true := u_not (cp1 hσ hno 0 1 2 3 5 false rfl h015 h023)
          let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 2 4 5 6 true rfl h126 h145)
          let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 1 2 4 5 7 true rfl h127 h145)
          let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
          let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 2 3 5 6 7 true rfl h235 h h567)
          let h146 : σ 1 4 6 = false := u_not (fun h => cp2 hσ hno 1 3 4 5 6 false rfl h135 h h356)
          let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 1 4 6 7 false rfl h014 h146)
          let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 1 4 6 8 false rfl h014 h146)
          let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
          let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
          cp0 hσ hno 2 3 5 7 8 true rfl h235 h357 h578
        | false =>
          match h016 : σ 0 1 6 with
          | true =>
            let h146 : σ 1 4 6 = true := u_not (sq2 hσ 0 1 4 6 false rfl h014 h016)
            let h156 : σ 1 5 6 = true := u_not (sq2 hσ 0 1 5 6 false rfl h015 h016)
            let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 1 2 4 6 7 true rfl h127 h146)
            let h567 : σ 5 6 7 = false := u_not (cp1 hσ hno 1 2 5 6 7 true rfl h127 h156)
            let h458 : σ 4 5 8 = false := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h h467 h678)
            let h456 : σ 4 5 6 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h h567 h678)
            let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 8 false rfl h014 h h458)
            cp1 hσ hno 1 2 4 5 6 true rfl h126 h145 h456
          | false =>
            let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
            let h357 : σ 3 5 7 = true := u_not (cp3 hσ hno 1 3 5 6 7 true rfl h135 h167)
            match h045 : σ 0 4 5 with
            | true =>
              let h145 : σ 1 4 5 = true := u_not (sq1 hσ 0 1 4 5 false rfl h015 h045)
              let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 0 1 4 5 6 true rfl h016 h045)
              let h235 : σ 2 3 5 = true := u_not (cp3 hσ hno 0 2 3 4 5 true rfl h023 h045)
              let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 1 2 4 5 7 true rfl h127 h145)
              let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
              let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 2 3 5 6 7 true rfl h235 h h567)
              let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 2 3 5 7 8 true rfl h235 h357)
              let h468 : σ 4 6 8 = false := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h457 h h578)
              let h146 : σ 1 4 6 = false := u_not (fun h => cp2 hσ hno 1 3 4 5 6 false rfl h135 h h356)
              cp0 hσ hno 0 1 4 6 8 false rfl h014 h146 h468
            | false =>
              match h017 : σ 0 1 7 with
              | true =>
                let h057 : σ 0 5 7 = true := u_not (sq0 hσ 0 1 5 7 false rfl h015 h017)
                let h457 : σ 4 5 7 = true := u_not (cp1 hσ hno 0 1 4 5 7 false rfl h017 h045)
                let h145 : σ 1 4 5 = false := u_not (fun h => cp1 hσ hno 1 2 4 5 7 true rfl h127 h h457)
                let h456 : σ 4 5 6 = true := u_not (cp0 hσ hno 0 1 4 5 6 false rfl h014 h145)
                let h458 : σ 4 5 8 = true := u_not (cp0 hσ hno 0 1 4 5 8 false rfl h014 h145)
                let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 3 4 5 6 7 true rfl h345 h456)
                let h467 : σ 4 6 7 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h458 h h678)
                let h056 : σ 0 5 6 = true := u_not (fun h => sq2 hσ 0 5 6 7 false rfl h h057 h567)
                let h146 : σ 1 4 6 = false := u_not (fun h => cp1 hσ hno 1 2 4 6 7 true rfl h127 h h467)
                cp3 hσ hno 0 1 4 5 6 true rfl h014 h056 h146
              | false =>
                match h046 : σ 0 4 6 with
                | true =>
                  let h456 : σ 4 5 6 = true := u_not (sq2 hσ 0 4 5 6 false rfl h045 h046)
                  let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 0 1 4 6 7 true rfl h017 h046)
                  let h145 : σ 1 4 5 = false := u_not (fun h => cp1 hσ hno 1 2 4 5 6 true rfl h126 h h456)
                  let h458 : σ 4 5 8 = false := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h h467 h678)
                  cp0 hσ hno 0 1 4 5 8 false rfl h014 h145 h458
                | false =>
                  let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h046 h h678)
                  let h146 : σ 1 4 6 = false := u_not (fun h => cp1 hσ hno 1 2 4 6 7 true rfl h127 h h467)
                  let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 1 4 5 6 true rfl h014 h h146)
                  let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 0 5 6 7 8 false rfl h056 h h678)
                  let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
                  let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 6 false rfl h014 h h456)
                  let h235 : σ 2 3 5 = true := u_not (cp3 hσ hno 1 2 3 4 5 true rfl h123 h145)
                  let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 1 2 4 5 7 true rfl h127 h145)
                  let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 2 3 5 7 8 true rfl h235 h357)
                  cp0 hσ hno 0 4 5 7 8 false rfl h045 h457 h578
      | false =>
        let h046 : σ 0 4 6 = false := u_not (fun h => cp3 hσ hno 0 1 3 4 6 true rfl h013 h h136)
        let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 1 3 5 6 true rfl h013 h h136)
        let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h046 h h678)
        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 0 5 6 7 8 false rfl h056 h h678)
        let h146 : σ 1 4 6 = false := u_not (fun h => cp1 hσ hno 1 2 4 6 7 true rfl h127 h h467)
        let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
        let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
        let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 1 4 6 8 false rfl h014 h146)
        let h135 : σ 1 3 5 = false := u_not (fun h => cp1 hσ hno 1 2 3 5 7 true rfl h127 h h357)
        let h568 : σ 5 6 8 = true := u_not (sq3 hσ 4 5 6 8 false rfl h456 h468)
        let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 6 false rfl h014 h h456)
        let h356 : σ 3 5 6 = true := u_not (cp0 hσ hno 0 1 3 5 6 false rfl h013 h135)
        let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 2 3 5 6 8 true rfl h h356 h568)
        cp3 hσ hno 1 2 3 4 5 true rfl h123 h145 h235

private lemma refute_4
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (h134 : σ 1 3 4 = false)
    (h136 : σ 1 3 6 = true)
    (h236 : σ 2 3 6 = false)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h348 : σ 3 4 8 = true)
    (h367 : σ 3 6 7 = true) : False :=
  let h126 : σ 1 2 6 = true := u_not (fun h => sq1 hσ 1 2 3 6 false rfl h h136 h236)
  let h123 : σ 1 2 3 = true := u_not (fun h => sq3 hσ 1 2 3 6 false rfl h h136 h236)
  let h013 : σ 0 1 3 = false := u_not (fun h => cp0 hσ hno 0 1 3 6 7 true rfl h h136 h367)
  let h157 : σ 1 5 7 = true := u_not (fun h => cp2 hσ hno 1 3 5 6 7 true rfl h136 h h367)
  let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 1 3 6 7 8 true rfl h136 h367)
  let h012 : σ 0 1 2 = false := u_not (fun h => sq2 hσ 0 1 2 3 true rfl h h013 h123)
  let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 1 2 3 4 false rfl h013 h h134)
  match h015 : σ 0 1 5 with
  | true =>
    let h035 : σ 0 3 5 = true := u_not (sq0 hσ 0 1 3 5 false rfl h013 h015)
    let h245 : σ 2 4 5 = true := u_not (cp1 hσ hno 0 1 2 4 5 false rfl h015 h024)
    let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 0 1 5 7 8 true rfl h015 h157)
    let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
    let h357 : σ 3 5 7 = true := u_not (fun h => cp1 hσ hno 3 4 5 7 8 false rfl h348 h h578)
    let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
    let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 1 2 3 5 7 true rfl h123 h h357)
    let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h035 h h567)
    let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
    let h124 : σ 1 2 4 = true := u_not (fun h => sq2 hσ 1 2 4 6 false rfl h h126 h246)
    let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
    let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 2 4 5 7 true rfl h124 h245)
    cp2 hσ hno 4 5 6 7 8 false rfl h457 h468 h578
  | false =>
    match h023 : σ 0 2 3 with
    | true =>
      let h235 : σ 2 3 5 = false := u_not (cp1 hσ hno 0 1 2 3 5 true rfl h015 h023)
      match h025 : σ 0 2 5 with
      | true =>
        let h245 : σ 2 4 5 = true := u_not (sq2 hσ 0 2 4 5 false rfl h024 h025)
        let h135 : σ 1 3 5 = true := u_not (cp2 hσ hno 0 1 2 3 5 false rfl h013 h025)
        let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
        let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 1 3 5 6 7 true rfl h135 h h567)
        let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
        let h124 : σ 1 2 4 = true := u_not (fun h => sq2 hσ 1 2 4 6 false rfl h h126 h246)
        let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 2 4 6 7 false rfl h024 h246)
        let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
        let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 2 4 5 7 true rfl h124 h245)
        let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
        let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
        cp0 hσ hno 1 3 5 7 8 true rfl h135 h357 h578
      | false =>
        match h045 : σ 0 4 5 with
        | true =>
          let h245 : σ 2 4 5 = true := u_not (sq1 hσ 0 2 4 5 false rfl h025 h045)
          let h125 : σ 1 2 5 = true := u_not (cp3 hσ hno 0 1 2 4 5 true rfl h012 h045)
          let h135 : σ 1 3 5 = true := u_not (cp3 hσ hno 0 1 3 4 5 true rfl h013 h045)
          let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
          let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
          let h256 : σ 2 5 6 = false := u_not (fun h => cp0 hσ hno 1 2 5 6 7 true rfl h125 h h567)
          let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 1 3 5 6 7 true rfl h135 h h567)
          let h026 : σ 0 2 6 = false := u_not (fun h => sq2 hσ 0 2 5 6 false rfl h025 h h256)
          let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
          let h267 : σ 2 6 7 = true := u_not (fun h => cp0 hσ hno 0 2 6 7 8 false rfl h026 h h678)
          let h124 : σ 1 2 4 = true := u_not (fun h => sq2 hσ 1 2 4 6 false rfl h h126 h246)
          let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
          let h357 : σ 3 5 7 = true := u_not (cp3 hσ hno 2 3 5 6 7 true rfl h235 h267)
          let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 2 4 5 7 true rfl h124 h245)
          let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
          cp0 hσ hno 1 3 5 7 8 true rfl h135 h357 h578
        | false =>
          match h018 : σ 0 1 8 with
          | true =>
            let h038 : σ 0 3 8 = true := u_not (sq0 hσ 0 1 3 8 false rfl h013 h018)
            let h458 : σ 4 5 8 = true := u_not (cp1 hσ hno 0 1 4 5 8 false rfl h018 h045)
            let h067 : σ 0 6 7 = true := u_not (fun h => cp1 hσ hno 0 1 6 7 8 false rfl h018 h h678)
            let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 4 5 7 8 false rfl h345 h h458)
            let h467 : σ 4 6 7 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h458 h h678)
            let h457 : σ 4 5 7 = true := u_not (cp3 hσ hno 0 4 5 6 7 true rfl h045 h067)
            let h078 : σ 0 7 8 = true := u_not (fun h => sq1 hσ 0 3 7 8 true rfl h038 h h378)
            let h237 : σ 2 3 7 = false := u_not (fun h => cp0 hσ hno 0 2 3 7 8 true rfl h023 h h378)
            let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
            let h245 : σ 2 4 5 = false := u_not (fun h => cp1 hσ hno 2 3 4 5 7 true rfl h237 h h457)
            let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 3 4 5 7 8 true rfl h345 h457)
            let h057 : σ 0 5 7 = true := u_not (fun h => sq3 hσ 0 5 7 8 false rfl h h078 h578)
            let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 2 4 5 6 true rfl h024 h h246)
            let h456 : σ 4 5 6 = true := u_not (cp0 hσ hno 0 2 4 5 6 false rfl h024 h245)
            let h567 : σ 5 6 7 = true := u_not (sq2 hσ 0 5 6 7 false rfl h056 h057)
            cp0 hσ hno 3 4 5 6 7 true rfl h345 h456 h567
          | false =>
            match h017 : σ 0 1 7 with
            | true =>
              let h037 : σ 0 3 7 = true := u_not (sq0 hσ 0 1 3 7 false rfl h013 h017)
              let h078 : σ 0 7 8 = false := u_not (sq0 hσ 0 1 7 8 true rfl h017 h018)
              let h178 : σ 1 7 8 = false := u_not (sq2 hσ 0 1 7 8 true rfl h017 h018)
              let h457 : σ 4 5 7 = true := u_not (cp1 hσ hno 0 1 4 5 7 false rfl h017 h045)
              let h378 : σ 3 7 8 = false := u_not (sq3 hσ 0 3 7 8 true rfl h037 h078)
              let h368 : σ 3 6 8 = false := u_not (cp3 hσ hno 1 3 6 7 8 false rfl h136 h178)
              let h458 : σ 4 5 8 = false := u_not (cp3 hσ hno 3 4 5 7 8 false rfl h345 h378)
              let h248 : σ 2 4 8 = false := u_not (fun h => cp2 hσ hno 2 3 4 6 8 false rfl h236 h h368)
              let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 0 2 4 5 8 false rfl h024 h h458)
              let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 0 1 2 4 8 false rfl h012 h h248)
              cp0 hσ hno 1 2 4 5 7 true rfl h124 h245 h457
            | false =>
              let h237 : σ 2 3 7 = false := u_not (cp1 hσ hno 0 1 2 3 7 true rfl h017 h023)
              match h026 : σ 0 2 6 with
              | true =>
                let h046 : σ 0 4 6 = true := u_not (sq0 hσ 0 2 4 6 false rfl h024 h026)
                let h456 : σ 4 5 6 = true := u_not (cp1 hσ hno 0 2 4 5 6 false rfl h026 h045)
                let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 0 1 4 6 7 true rfl h017 h046)
                let h245 : σ 2 4 5 = false := u_not (fun h => cp1 hσ hno 2 3 4 5 6 true rfl h236 h h456)
                let h458 : σ 4 5 8 = false := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h h467 h678)
                cp0 hσ hno 0 2 4 5 8 false rfl h024 h245 h458
              | false =>
                let h267 : σ 2 6 7 = true := u_not (fun h => cp0 hσ hno 0 2 6 7 8 false rfl h026 h h678)
                let h357 : σ 3 5 7 = true := u_not (cp3 hσ hno 2 3 5 6 7 true rfl h235 h267)
                match h046 : σ 0 4 6 with
                | true =>
                  let h456 : σ 4 5 6 = true := u_not (sq2 hσ 0 4 5 6 false rfl h045 h046)
                  let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 0 1 4 6 7 true rfl h017 h046)
                  let h245 : σ 2 4 5 = false := u_not (fun h => cp1 hσ hno 2 3 4 5 6 true rfl h236 h h456)
                  let h458 : σ 4 5 8 = false := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h h467 h678)
                  cp0 hσ hno 0 2 4 5 8 false rfl h024 h245 h458
                | false =>
                  let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h046 h h678)
                  let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
                  let h124 : σ 1 2 4 = true := u_not (fun h => sq2 hσ 1 2 4 6 false rfl h h126 h246)
                  let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 2 4 5 6 true rfl h024 h h246)
                  let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 0 5 6 7 8 false rfl h056 h h678)
                  let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
                  let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 0 2 4 5 6 false rfl h024 h h456)
                  let h135 : σ 1 3 5 = true := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h124 h h245)
                  let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 2 4 5 7 true rfl h124 h245)
                  let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 1 3 5 7 8 true rfl h135 h357)
                  cp0 hσ hno 0 4 5 7 8 false rfl h045 h457 h578
    | false =>
      let h046 : σ 0 4 6 = false := u_not (fun h => cp3 hσ hno 0 2 3 4 6 true rfl h023 h h236)
      let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 2 3 5 6 true rfl h023 h h236)
      let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h046 h h678)
      let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 0 5 6 7 8 false rfl h056 h h678)
      let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
      let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
      let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 1 2 3 5 7 true rfl h123 h h357)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 0 2 4 5 6 false rfl h024 h h456)
      let h045 : σ 0 4 5 = false := u_not (fun h => cp3 hσ hno 0 2 3 4 5 true rfl h023 h h235)
      let h356 : σ 3 5 6 = true := u_not (cp0 hσ hno 0 2 3 5 6 false rfl h023 h235)
      let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 0 4 5 6 8 false rfl h045 h456)
      let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 1 3 5 6 7 true rfl h h356 h567)
      let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h356 h h568)
      let h124 : σ 1 2 4 = false := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h h135 h245)
      let h237 : σ 2 3 7 = false := u_not (fun h => cp0 hσ hno 1 2 3 7 8 true rfl h123 h h378)
      let h246 : σ 2 4 6 = true := u_not (sq2 hσ 1 2 4 6 false rfl h124 h126)
      cp1 hσ hno 2 3 4 6 7 true rfl h237 h246 h467

private lemma refute_5
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (h034 : σ 0 3 4 = false)
    (h036 : σ 0 3 6 = true)
    (h134 : σ 1 3 4 = false)
    (h136 : σ 1 3 6 = false)
    (h236 : σ 2 3 6 = false)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h348 : σ 3 4 8 = true)
    (h367 : σ 3 6 7 = true)
    (h368 : σ 3 6 8 = true) : False :=
  let h016 : σ 0 1 6 = true := u_not (fun h => sq1 hσ 0 1 3 6 false rfl h h036 h136)
  let h013 : σ 0 1 3 = true := u_not (fun h => sq3 hσ 0 1 3 6 false rfl h h036 h136)
  let h026 : σ 0 2 6 = true := u_not (fun h => sq1 hσ 0 2 3 6 false rfl h h036 h236)
  let h023 : σ 0 2 3 = true := u_not (fun h => sq3 hσ 0 2 3 6 false rfl h h036 h236)
  let h046 : σ 0 4 6 = true := u_not (sq0 hσ 0 3 4 6 false rfl h034 h036)
  let h018 : σ 0 1 8 = true := u_not (fun h => cp1 hσ hno 0 1 3 6 8 true rfl h h036 h368)
  let h028 : σ 0 2 8 = true := u_not (fun h => cp1 hσ hno 0 2 3 6 8 true rfl h h036 h368)
  let h048 : σ 0 4 8 = true := u_not (fun h => cp2 hσ hno 0 3 4 6 8 true rfl h036 h h368)
  let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 0 3 6 7 8 true rfl h036 h367)
  match h045 : σ 0 4 5 with
  | true =>
    match h015 : σ 0 1 5 with
    | true =>
      match h025 : σ 0 2 5 with
      | true =>
        match h123 : σ 1 2 3 with
        | true =>
          match h124 : σ 1 2 4 with
          | true =>
            let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 4 false rfl h h034 h124)
            let h246 : σ 2 4 6 = false := u_not (cp2 hσ hno 1 2 3 4 6 true rfl h124 h136)
            let h125 : σ 1 2 5 = true := u_not (sq2 hσ 0 1 2 5 false rfl h012 h015)
            let h126 : σ 1 2 6 = true := u_not (sq2 hσ 0 1 2 6 false rfl h012 h016)
            let h128 : σ 1 2 8 = true := u_not (sq2 hσ 0 1 2 8 false rfl h012 h018)
            let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h246 h h678)
            let h256 : σ 2 5 6 = false := u_not (cp2 hσ hno 1 2 3 5 6 true rfl h125 h136)
            let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
            let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 2 5 6 7 8 false rfl h256 h h678)
            let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 7 true rfl h013 h h357)
            let h156 : σ 1 5 6 = false := u_not (fun h => cp0 hσ hno 0 1 5 6 7 true rfl h015 h h567)
            let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 0 4 5 6 7 true rfl h045 h h567)
            let h356 : σ 3 5 6 = true := u_not (cp1 hσ hno 1 2 3 5 6 false rfl h126 h135)
            let h568 : σ 5 6 8 = true := u_not (cp1 hσ hno 1 2 5 6 8 false rfl h128 h156)
            let h145 : σ 1 4 5 = true := u_not (fun h => cp1 hσ hno 1 2 4 5 6 false rfl h126 h h456)
            let h056 : σ 0 5 6 = true := u_not (fun h => sq1 hσ 0 3 5 6 true rfl h036 h h356)
            let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h h356 h567)
            let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h356 h h568)
            let h014 : σ 0 1 4 = false := u_not (fun h => cp2 hσ hno 0 1 3 4 5 true rfl h h035 h145)
            let h146 : σ 1 4 6 = true := u_not (cp3 hσ hno 0 1 4 5 6 true rfl h014 h056)
            let h137 : σ 1 3 7 = false := u_not (fun h => cp0 hσ hno 0 1 3 7 8 true rfl h013 h h378)
            cp1 hσ hno 1 3 4 6 7 true rfl h137 h146 h467
          | false =>
            match h012 : σ 0 1 2 with
            | true =>
              let h235 : σ 2 3 5 = false := u_not (cp0 hσ hno 0 1 2 3 5 true rfl h012 h123)
              let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
              match h014 : σ 0 1 4 with
              | true =>
                match h024 : σ 0 2 4 with
                | true =>
                  match h035 : σ 0 3 5 with
                  | true =>
                    match h125 : σ 1 2 5 with
                    | true =>
                      let h145 : σ 1 4 5 = true := u_not (sq0 hσ 1 2 4 5 false rfl h124 h125)
                      let h256 : σ 2 5 6 = false := u_not (cp0 hσ hno 0 1 2 5 6 true rfl h012 h125)
                      let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 0 1 4 5 7 true rfl h014 h145)
                      let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 2 5 6 7 8 false rfl h256 h h678)
                      let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h035 h h567)
                      let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
                      let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 1 2 4 6 7 false rfl h124 h246)
                      let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 1 2 4 6 8 false rfl h124 h246)
                      let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
                      let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                      cp0 hσ hno 0 3 5 7 8 true rfl h035 h357 h578
                    | false =>
                      match h126 : σ 1 2 6 with
                      | true =>
                        let h146 : σ 1 4 6 = true := u_not (sq0 hσ 1 2 4 6 false rfl h124 h126)
                        let h156 : σ 1 5 6 = true := u_not (sq0 hσ 1 2 5 6 false rfl h125 h126)
                        let h467 : σ 4 6 7 = false := u_not (cp0 hσ hno 0 1 4 6 7 true rfl h014 h146)
                        let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 1 5 6 7 true rfl h015 h156)
                        let h458 : σ 4 5 8 = false := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h h467 h678)
                        let h456 : σ 4 5 6 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h h567 h678)
                        let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 8 false rfl h124 h h458)
                        cp0 hσ hno 0 2 4 5 6 true rfl h024 h245 h456
                      | false =>
                        let h267 : σ 2 6 7 = true := u_not (fun h => cp0 hσ hno 1 2 6 7 8 false rfl h126 h h678)
                        let h357 : σ 3 5 7 = true := u_not (cp3 hσ hno 2 3 5 6 7 true rfl h235 h267)
                        let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 0 3 5 7 8 true rfl h035 h357)
                        match h145 : σ 1 4 5 with
                        | true =>
                          let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 0 1 4 5 6 true rfl h014 h145)
                          let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 0 1 4 5 7 true rfl h014 h145)
                          let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
                          let h468 : σ 4 6 8 = false := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h457 h h578)
                          let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h035 h h567)
                          let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 8 false rfl h124 h h468)
                          cp2 hσ hno 2 3 4 5 6 false rfl h235 h246 h356
                        | false =>
                          let h457 : σ 4 5 7 = true := u_not (fun h => cp0 hσ hno 1 4 5 7 8 false rfl h145 h h578)
                          let h245 : σ 2 4 5 = false := u_not (fun h => cp0 hσ hno 0 2 4 5 7 true rfl h024 h h457)
                          let h456 : σ 4 5 6 = true := u_not (cp0 hσ hno 1 2 4 5 6 false rfl h124 h245)
                          let h458 : σ 4 5 8 = true := u_not (cp0 hσ hno 1 2 4 5 8 false rfl h124 h245)
                          let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 4 5 6 7 true rfl h045 h456)
                          let h467 : σ 4 6 7 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h458 h h678)
                          let h156 : σ 1 5 6 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h h567 h678)
                          let h246 : σ 2 4 6 = false := u_not (fun h => cp0 hσ hno 0 2 4 6 7 true rfl h024 h h467)
                          cp3 hσ hno 1 2 4 5 6 true rfl h124 h156 h246
                  | false =>
                    let h245 : σ 2 4 5 = false := u_not (cp2 hσ hno 0 2 3 4 5 true rfl h024 h035)
                    let h456 : σ 4 5 6 = true := u_not (cp0 hσ hno 1 2 4 5 6 false rfl h124 h245)
                    let h458 : σ 4 5 8 = true := u_not (cp0 hσ hno 1 2 4 5 8 false rfl h124 h245)
                    let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 4 5 6 7 true rfl h045 h456)
                    let h467 : σ 4 6 7 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h458 h h678)
                    let h156 : σ 1 5 6 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h h567 h678)
                    let h246 : σ 2 4 6 = false := u_not (fun h => cp0 hσ hno 0 2 4 6 7 true rfl h024 h h467)
                    cp3 hσ hno 1 2 4 5 6 true rfl h124 h156 h246
                | false =>
                  let h245 : σ 2 4 5 = true := u_not (sq2 hσ 0 2 4 5 false rfl h024 h025)
                  let h246 : σ 2 4 6 = true := u_not (sq2 hσ 0 2 4 6 false rfl h024 h026)
                  let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
                  let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 2 3 4 5 6 false rfl h235 h246)
                  let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 2 3 4 6 7 true rfl h237 h246)
                  let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
                  let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h h356 h567)
                  let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h h467 h678)
                  let h156 : σ 1 5 6 = false := u_not (fun h => cp0 hσ hno 0 1 5 6 7 true rfl h015 h h567)
                  let h145 : σ 1 4 5 = false := u_not (cp2 hσ hno 0 1 3 4 5 true rfl h014 h035)
                  sq0 hσ 1 4 5 6 false rfl h145 h146 h156
              | false =>
                let h024 : σ 0 2 4 = false := u_not (sq0 hσ 0 1 2 4 true rfl h012 h014)
                let h145 : σ 1 4 5 = true := u_not (sq2 hσ 0 1 4 5 false rfl h014 h015)
                let h146 : σ 1 4 6 = true := u_not (sq2 hσ 0 1 4 6 false rfl h014 h016)
                let h246 : σ 2 4 6 = true := u_not (sq2 hσ 0 2 4 6 false rfl h024 h026)
                let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 3 4 5 6 true rfl h136 h145)
                let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 2 3 4 5 6 false rfl h235 h246)
                let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
                let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h h356 h567)
                let h256 : σ 2 5 6 = false := u_not (fun h => cp0 hσ hno 0 2 5 6 7 true rfl h025 h h567)
                let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
                cp2 hσ hno 1 2 4 5 6 false rfl h125 h146 h256
            | false =>
              let h125 : σ 1 2 5 = true := u_not (sq2 hσ 0 1 2 5 false rfl h012 h015)
              let h126 : σ 1 2 6 = true := u_not (sq2 hσ 0 1 2 6 false rfl h012 h016)
              let h248 : σ 2 4 8 = true := u_not (cp0 hσ hno 0 1 2 4 8 false rfl h012 h124)
              let h256 : σ 2 5 6 = false := u_not (cp2 hσ hno 1 2 3 5 6 true rfl h125 h136)
              let h568 : σ 5 6 8 = true := u_not (cp1 hσ hno 2 4 5 6 8 false rfl h248 h256)
              let h267 : σ 2 6 7 = true := u_not (fun h => cp1 hσ hno 2 4 6 7 8 false rfl h248 h h678)
              let h137 : σ 1 3 7 = true := u_not (fun h => cp2 hσ hno 1 2 3 6 7 true rfl h126 h h267)
              let h157 : σ 1 5 7 = true := u_not (fun h => cp2 hσ hno 1 2 5 6 7 true rfl h126 h h267)
              let h378 : σ 3 7 8 = false := u_not (cp0 hσ hno 0 1 3 7 8 true rfl h013 h137)
              let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 0 1 5 7 8 true rfl h015 h157)
              let h356 : σ 3 5 6 = false := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h h378 h568)
              let h357 : σ 3 5 7 = true := u_not (fun h => cp1 hσ hno 3 4 5 7 8 false rfl h348 h h578)
              let h135 : σ 1 3 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 5 6 false rfl h126 h h356)
              cp0 hσ hno 0 1 3 5 7 true rfl h013 h135 h357
        | false =>
          let h124 : σ 1 2 4 = false := u_not (fun h => sq0 hσ 1 2 3 4 false rfl h123 h h134)
          let h146 : σ 1 4 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h123 h h236)
          let h156 : σ 1 5 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 5 6 true rfl h123 h h236)
          let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h146 h h678)
          let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h156 h h678)
          let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
          let h256 : σ 2 5 6 = false := u_not (fun h => cp0 hσ hno 0 2 5 6 7 true rfl h025 h h567)
          let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 0 4 5 6 7 true rfl h045 h h567)
          let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 7 true rfl h013 h h357)
          let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 0 2 3 5 7 true rfl h023 h h357)
          let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 6 false rfl h124 h h456)
          let h125 : σ 1 2 5 = false := u_not (fun h => sq0 hσ 1 2 3 5 false rfl h123 h h135)
          let h356 : σ 3 5 6 = true := u_not (cp0 hσ hno 1 2 3 5 6 false rfl h123 h235)
          let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 1 2 5 6 8 false rfl h125 h256)
          let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h h356 h567)
          let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h356 h h568)
          let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 2 3 4 5 true rfl h h035 h245)
          let h237 : σ 2 3 7 = false := u_not (fun h => cp0 hσ hno 0 2 3 7 8 true rfl h023 h h378)
          let h246 : σ 2 4 6 = true := u_not (sq2 hσ 0 2 4 6 false rfl h024 h026)
          cp1 hσ hno 2 3 4 6 7 true rfl h237 h246 h467
      | false =>
        let h012 : σ 0 1 2 = true := u_not (fun h => sq0 hσ 0 1 2 5 false rfl h h015 h025)
        let h035 : σ 0 3 5 = false := u_not (sq0 hσ 0 2 3 5 true rfl h023 h025)
        let h235 : σ 2 3 5 = false := u_not (sq2 hσ 0 2 3 5 true rfl h023 h025)
        let h245 : σ 2 4 5 = true := u_not (sq1 hσ 0 2 4 5 false rfl h025 h045)
        let h256 : σ 2 5 6 = true := u_not (sq2 hσ 0 2 5 6 false rfl h025 h026)
        let h356 : σ 3 5 6 = true := u_not (sq2 hσ 0 3 5 6 false rfl h035 h036)
        let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
        let h237 : σ 2 3 7 = true := u_not (fun h => cp1 hσ hno 2 3 5 6 7 true rfl h h256 h567)
        let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 7 true rfl h012 h h237)
        let h378 : σ 3 7 8 = false := u_not (cp0 hσ hno 0 2 3 7 8 true rfl h023 h237)
        let h145 : σ 1 4 5 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h123 h h235)
        let h568 : σ 5 6 8 = false := u_not (cp3 hσ hno 3 5 6 7 8 false rfl h356 h378)
        cp0 hσ hno 1 4 5 6 8 false rfl h145 h456 h568
    | false =>
      let h035 : σ 0 3 5 = false := u_not (sq0 hσ 0 1 3 5 true rfl h013 h015)
      let h145 : σ 1 4 5 = true := u_not (sq1 hσ 0 1 4 5 false rfl h015 h045)
      let h156 : σ 1 5 6 = true := u_not (sq2 hσ 0 1 5 6 false rfl h015 h016)
      let h235 : σ 2 3 5 = false := u_not (cp1 hσ hno 0 1 2 3 5 true rfl h015 h023)
      let h356 : σ 3 5 6 = true := u_not (sq2 hσ 0 3 5 6 false rfl h035 h036)
      let h123 : σ 1 2 3 = true := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h h145 h235)
      let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 3 4 5 6 true rfl h136 h145)
      let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
      let h137 : σ 1 3 7 = true := u_not (fun h => cp1 hσ hno 1 3 5 6 7 true rfl h h156 h567)
      let h378 : σ 3 7 8 = false := u_not (cp0 hσ hno 0 1 3 7 8 true rfl h013 h137)
      let h568 : σ 5 6 8 = false := u_not (cp3 hσ hno 3 5 6 7 8 false rfl h356 h378)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 2 4 5 6 8 false rfl h h456 h568)
      let h024 : σ 0 2 4 = false := u_not (fun h => cp1 hσ hno 0 1 2 4 5 true rfl h015 h h245)
      let h248 : σ 2 4 8 = true := u_not (sq2 hσ 0 2 4 8 false rfl h024 h028)
      let h237 : σ 2 3 7 = true := u_not (fun h => cp2 hσ hno 2 3 4 7 8 false rfl h h248 h378)
      let h256 : σ 2 5 6 = true := u_not (fun h => cp1 hσ hno 2 4 5 6 8 false rfl h248 h h568)
      let h012 : σ 0 1 2 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 7 true rfl h h123 h237)
      let h125 : σ 1 2 5 = false := u_not (fun h => cp2 hσ hno 1 2 3 5 6 true rfl h h136 h256)
      cp3 hσ hno 0 1 2 4 5 true rfl h012 h045 h125
  | false =>
    let h456 : σ 4 5 6 = true := u_not (sq2 hσ 0 4 5 6 false rfl h045 h046)
    let h458 : σ 4 5 8 = true := u_not (sq2 hσ 0 4 5 8 false rfl h045 h048)
    let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 3 4 5 6 7 true rfl h345 h456)
    let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 4 5 7 8 false rfl h345 h h458)
    let h467 : σ 4 6 7 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h458 h h678)
    let h156 : σ 1 5 6 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h h567 h678)
    let h256 : σ 2 5 6 = true := u_not (fun h => cp0 hσ hno 2 5 6 7 8 false rfl h h567 h678)
    let h137 : σ 1 3 7 = false := u_not (fun h => cp0 hσ hno 0 1 3 7 8 true rfl h013 h h378)
    let h237 : σ 2 3 7 = false := u_not (fun h => cp0 hσ hno 0 2 3 7 8 true rfl h023 h h378)
    let h146 : σ 1 4 6 = false := u_not (fun h => cp1 hσ hno 1 3 4 6 7 true rfl h137 h h467)
    let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
    let h124 : σ 1 2 4 = true := u_not (fun h => cp3 hσ hno 1 2 4 5 6 true rfl h h156 h246)
    let h125 : σ 1 2 5 = false := u_not (fun h => cp2 hσ hno 1 2 3 5 6 true rfl h h136 h256)
    let h247 : σ 2 4 7 = false := u_not (cp2 hσ hno 1 2 3 4 7 true rfl h124 h137)
    let h014 : σ 0 1 4 = true := u_not (fun h => sq2 hσ 0 1 4 6 false rfl h h016 h146)
    let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 4 false rfl h h034 h124)
    let h258 : σ 2 5 8 = true := u_not (cp0 hσ hno 0 1 2 5 8 false rfl h012 h125)
    let h478 : σ 4 7 8 = true := u_not (cp2 hσ hno 2 4 5 7 8 false rfl h247 h258)
    let h147 : σ 1 4 7 = false := u_not (fun h => cp0 hσ hno 0 1 4 7 8 true rfl h014 h h478)
    let h126 : σ 1 2 6 = true := u_not (sq2 hσ 0 1 2 6 false rfl h012 h016)
    let h267 : σ 2 6 7 = true := u_not (fun h => cp1 hσ hno 2 5 6 7 8 false rfl h258 h h678)
    cp2 hσ hno 1 2 4 6 7 true rfl h126 h147 h267

private lemma refute_6
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h034 : σ 0 3 4 = false)
    (h036 : σ 0 3 6 = false)
    (h134 : σ 1 3 4 = false)
    (h136 : σ 1 3 6 = false)
    (h234 : σ 2 3 4 = false)
    (h236 : σ 2 3 6 = false)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h356 : σ 3 5 6 = true) : False :=
  let h035 : σ 0 3 5 = false := u_not (fun h => sq2 hσ 0 3 5 6 true rfl h h036 h356)
  let h135 : σ 1 3 5 = false := u_not (fun h => sq2 hσ 1 3 5 6 true rfl h h136 h356)
  let h235 : σ 2 3 5 = false := u_not (fun h => sq2 hσ 2 3 5 6 true rfl h h236 h356)
  match h678 : σ 6 7 8 with
  | true =>
    let h467 : σ 4 6 7 = false := u_not (fun h => cp0 hσ hno 3 4 6 7 8 true rfl h346 h h678)
    let h567 : σ 5 6 7 = false := u_not (fun h => cp0 hσ hno 3 5 6 7 8 true rfl h356 h h678)
    let h012 : σ 0 1 2 = true := u_not (fun h => hsym h h678)
    let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
    let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
    let h126 : σ 1 2 6 = false := u_not (cp3 hσ hno 0 1 2 3 6 false rfl h012 h036)
    let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 7 false rfl h124 h h467)
    let h256 : σ 2 5 6 = true := u_not (fun h => cp0 hσ hno 1 2 5 6 7 false rfl h125 h h567)
    let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 2 3 4 6 true rfl h h036 h246)
    let h025 : σ 0 2 5 = false := u_not (fun h => cp2 hσ hno 0 2 3 5 6 true rfl h h036 h256)
    match h014 : σ 0 1 4 with
    | true =>
      let h145 : σ 1 4 5 = false := u_not (cp2 hσ hno 0 1 2 4 5 true rfl h014 h025)
      let h146 : σ 1 4 6 = false := u_not (cp2 hσ hno 0 1 3 4 6 true rfl h014 h036)
      let h456 : σ 4 5 6 = true := u_not (fun h => cp0 hσ hno 1 4 5 6 7 false rfl h145 h h567)
      let h157 : σ 1 5 7 = false := u_not (fun h => cp2 hσ hno 1 4 5 6 7 false rfl h146 h h467)
      let h245 : σ 2 4 5 = false := u_not (fun h => cp1 hσ hno 2 3 4 5 6 true rfl h236 h h456)
      let h015 : σ 0 1 5 = false := u_not (fun h => cp1 hσ hno 0 1 2 4 5 false rfl h h024 h245)
      let h457 : σ 4 5 7 = true := u_not (cp0 hσ hno 0 2 4 5 7 false rfl h024 h245)
      let h578 : σ 5 7 8 = true := u_not (cp0 hσ hno 0 1 5 7 8 false rfl h015 h157)
      cp0 hσ hno 3 4 5 7 8 true rfl h345 h457 h578
    | false =>
      let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 7 false rfl h014 h h467)
      let h123 : σ 1 2 3 = true := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h h146 h236)
      let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
      let h568 : σ 5 6 8 = false := u_not (cp1 hσ hno 2 3 5 6 8 true rfl h238 h256)
      let h267 : σ 2 6 7 = false := u_not (fun h => cp1 hσ hno 2 3 6 7 8 true rfl h238 h h678)
      let h147 : σ 1 4 7 = false := u_not (fun h => cp2 hσ hno 1 2 4 6 7 false rfl h126 h h267)
      let h157 : σ 1 5 7 = false := u_not (fun h => cp2 hσ hno 1 2 5 6 7 false rfl h126 h h267)
      let h478 : σ 4 7 8 = true := u_not (cp0 hσ hno 0 1 4 7 8 false rfl h014 h147)
      let h456 : σ 4 5 6 = true := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h h478 h568)
      let h156 : σ 1 5 6 = true := u_not (fun h => sq1 hσ 1 4 5 6 true rfl h146 h h456)
      let h145 : σ 1 4 5 = false := u_not (fun h => cp1 hσ hno 1 2 4 5 6 true rfl h126 h h456)
      let h015 : σ 0 1 5 = false := u_not (fun h => cp2 hσ hno 0 1 3 5 6 true rfl h h036 h156)
      let h457 : σ 4 5 7 = true := u_not (cp0 hσ hno 0 1 4 5 7 false rfl h014 h145)
      let h578 : σ 5 7 8 = true := u_not (cp0 hσ hno 0 1 5 7 8 false rfl h015 h157)
      cp0 hσ hno 3 4 5 7 8 true rfl h345 h457 h578
  | false =>
    match h013 : σ 0 1 3 with
    | true =>
      match h023 : σ 0 2 3 with
      | true =>
        match h123 : σ 1 2 3 with
        | true =>
          match h267 : σ 2 6 7 with
          | true =>
            match h137 : σ 1 3 7 with
            | true =>
              let h378 : σ 3 7 8 = false := u_not (cp0 hσ hno 0 1 3 7 8 true rfl h013 h137)
              let h458 : σ 4 5 8 = false := u_not (cp3 hσ hno 3 4 5 7 8 false rfl h345 h378)
              let h568 : σ 5 6 8 = false := u_not (cp3 hσ hno 3 5 6 7 8 false rfl h356 h378)
              match h012 : σ 0 1 2 with
              | true =>
                let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
                let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
                let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
                let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 8 false rfl h124 h h458)
                let h256 : σ 2 5 6 = true := u_not (fun h => cp0 hσ hno 1 2 5 6 8 false rfl h125 h h568)
                let h567 : σ 5 6 7 = false := u_not (cp1 hσ hno 2 3 5 6 7 true rfl h237 h256)
                let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
                cp0 hσ hno 4 5 6 7 8 false rfl h456 h567 h678
              | false =>
                match h014 : σ 0 1 4 with
                | true =>
                  let h024 : σ 0 2 4 = true := u_not (sq0 hσ 0 1 2 4 false rfl h012 h014)
                  let h145 : σ 1 4 5 = false := u_not (cp2 hσ hno 0 1 3 4 5 true rfl h014 h035)
                  let h245 : σ 2 4 5 = false := u_not (cp2 hσ hno 0 2 3 4 5 true rfl h024 h035)
                  let h456 : σ 4 5 6 = true := u_not (fun h => cp0 hσ hno 1 4 5 6 8 false rfl h145 h h568)
                  let h258 : σ 2 5 8 = false := u_not (fun h => sq3 hσ 2 4 5 8 false rfl h245 h h458)
                  let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 3 4 5 6 7 true rfl h345 h456)
                  let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 8 false rfl h012 h h258)
                  let h257 : σ 2 5 7 = true := u_not (fun h => sq1 hσ 2 5 6 7 false rfl h h267 h567)
                  let h256 : σ 2 5 6 = true := u_not (fun h => sq2 hσ 2 5 6 7 false rfl h h257 h567)
                  cp2 hσ hno 1 2 3 5 6 true rfl h125 h136 h256
                | false =>
                  let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 8 false rfl h014 h h458)
                  let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 3 4 5 6 true rfl h136 h145)
                  let h045 : σ 0 4 5 = true := u_not (fun h => cp0 hσ hno 0 4 5 6 8 false rfl h h456 h568)
                  let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 2 4 5 6 8 false rfl h h456 h568)
                  let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
                  let h125 : σ 1 2 5 = true := u_not (cp3 hσ hno 0 1 2 4 5 true rfl h012 h045)
                  let h124 : σ 1 2 4 = false := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h h135 h245)
                  let h256 : σ 2 5 6 = false := u_not (fun h => cp0 hσ hno 1 2 5 6 7 true rfl h125 h h567)
                  let h248 : σ 2 4 8 = true := u_not (cp0 hσ hno 0 1 2 4 8 false rfl h012 h124)
                  cp1 hσ hno 2 4 5 6 8 false rfl h248 h256 h568
            | false =>
              let h237 : σ 2 3 7 = false := u_not (sq3 hσ 1 2 3 7 true rfl h123 h137)
              let h126 : σ 1 2 6 = false := u_not (fun h => cp2 hσ hno 1 2 3 6 7 true rfl h h137 h267)
              match h012 : σ 0 1 2 with
              | true =>
                let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
                let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
                let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
                match h014 : σ 0 1 4 with
                | true =>
                  let h145 : σ 1 4 5 = false := u_not (cp2 hσ hno 0 1 3 4 5 true rfl h014 h035)
                  let h146 : σ 1 4 6 = false := u_not (cp2 hσ hno 0 1 3 4 6 true rfl h014 h036)
                  let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h146 h h678)
                  let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
                  let h156 : σ 1 5 6 = false := u_not (fun h => cp3 hσ hno 1 2 4 5 6 true rfl h124 h h246)
                  let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h156 h h678)
                  let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
                  let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 6 false rfl h124 h h456)
                  let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 2 3 4 5 true rfl h h035 h245)
                  let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 2 3 4 5 7 true rfl h237 h245)
                  let h016 : σ 0 1 6 = false := u_not (fun h => cp1 hσ hno 0 1 2 4 6 false rfl h h024 h246)
                  let h167 : σ 1 6 7 = false := u_not (fun h => cp3 hσ hno 1 4 5 6 7 true rfl h145 h h457)
                  cp0 hσ hno 0 1 6 7 8 false rfl h016 h167 h678
                | false =>
                  match h015 : σ 0 1 5 with
                  | true =>
                    let h145 : σ 1 4 5 = true := u_not (sq2 hσ 0 1 4 5 false rfl h014 h015)
                    let h156 : σ 1 5 6 = false := u_not (cp2 hσ hno 0 1 3 5 6 true rfl h015 h036)
                    let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 1 3 4 5 7 true rfl h137 h145)
                    let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h156 h h678)
                    let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 7 true rfl h237 h h567)
                    let h146 : σ 1 4 6 = false := u_not (fun h => cp2 hσ hno 1 2 4 5 6 false rfl h125 h h256)
                    let h016 : σ 0 1 6 = false := u_not (fun h => sq2 hσ 0 1 4 6 false rfl h014 h h146)
                    let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 1 4 6 8 false rfl h014 h146)
                    let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
                    let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                    let h257 : σ 2 5 7 = true := u_not (cp3 hσ hno 1 2 5 6 7 true rfl h125 h167)
                    cp1 hσ hno 2 3 5 7 8 true rfl h238 h257 h578
                  | false =>
                    match h016 : σ 0 1 6 with
                    | true =>
                      let h146 : σ 1 4 6 = true := u_not (sq2 hσ 0 1 4 6 false rfl h014 h016)
                      let h156 : σ 1 5 6 = true := u_not (sq2 hσ 0 1 5 6 false rfl h015 h016)
                      let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 1 3 4 6 7 true rfl h137 h146)
                      let h567 : σ 5 6 7 = false := u_not (cp1 hσ hno 1 3 5 6 7 true rfl h137 h156)
                      let h458 : σ 4 5 8 = false := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h h467 h678)
                      let h456 : σ 4 5 6 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h h567 h678)
                      let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 8 false rfl h014 h h458)
                      cp1 hσ hno 1 2 4 5 6 true rfl h126 h145 h456
                    | false =>
                      let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
                      let h257 : σ 2 5 7 = true := u_not (cp3 hσ hno 1 2 5 6 7 true rfl h125 h167)
                      let h578 : σ 5 7 8 = false := u_not (cp1 hσ hno 2 3 5 7 8 true rfl h238 h257)
                      let h157 : σ 1 5 7 = true := u_not (fun h => cp0 hσ hno 0 1 5 7 8 false rfl h015 h h578)
                      match h045 : σ 0 4 5 with
                      | true =>
                        let h145 : σ 1 4 5 = true := u_not (sq1 hσ 0 1 4 5 false rfl h015 h045)
                        let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 0 1 4 5 6 true rfl h016 h045)
                        let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 1 3 4 5 7 true rfl h137 h145)
                        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
                        let h468 : σ 4 6 8 = false := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h457 h h578)
                        let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 7 true rfl h237 h h567)
                        let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 8 false rfl h014 h h468)
                        cp2 hσ hno 1 2 4 5 6 false rfl h125 h146 h256
                      | false =>
                        let h457 : σ 4 5 7 = true := u_not (fun h => cp0 hσ hno 0 4 5 7 8 false rfl h045 h h578)
                        let h145 : σ 1 4 5 = false := u_not (fun h => cp1 hσ hno 1 3 4 5 7 true rfl h137 h h457)
                        let h456 : σ 4 5 6 = true := u_not (cp0 hσ hno 0 1 4 5 6 false rfl h014 h145)
                        let h458 : σ 4 5 8 = true := u_not (cp0 hσ hno 0 1 4 5 8 false rfl h014 h145)
                        let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 3 4 5 6 7 true rfl h345 h456)
                        let h467 : σ 4 6 7 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 false rfl h458 h h678)
                        let h156 : σ 1 5 6 = true := u_not (fun h => sq2 hσ 1 5 6 7 false rfl h h157 h567)
                        let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
                        cp3 hσ hno 1 2 4 5 6 true rfl h124 h156 h246
              | false =>
                let h046 : σ 0 4 6 = false := u_not (fun h => cp3 hσ hno 0 1 2 4 6 true rfl h012 h h126)
                let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 1 2 5 6 true rfl h012 h h126)
                let h268 : σ 2 6 8 = true := u_not (cp0 hσ hno 0 1 2 6 8 false rfl h012 h126)
                let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h046 h h678)
                let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 0 5 6 7 8 false rfl h056 h h678)
                let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
                let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 7 true rfl h237 h h567)
                let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 0 1 2 4 6 false rfl h012 h h246)
                let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 6 false rfl h012 h h256)
                let h245 : σ 2 4 5 = false := u_not (cp2 hσ hno 1 2 3 4 5 true rfl h124 h135)
                let h257 : σ 2 5 7 = false := u_not (cp2 hσ hno 1 2 3 5 7 true rfl h125 h137)
                let h457 : σ 4 5 7 = true := u_not (cp3 hσ hno 2 4 5 6 7 true rfl h245 h267)
                let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 2 5 6 7 8 false rfl h257 h268)
                cp0 hσ hno 3 4 5 7 8 true rfl h345 h457 h578
          | false =>
            let h026 : σ 0 2 6 = true := u_not (fun h => cp0 hσ hno 0 2 6 7 8 false rfl h h267 h678)
            let h126 : σ 1 2 6 = true := u_not (fun h => cp0 hσ hno 1 2 6 7 8 false rfl h h267 h678)
            let h248 : σ 2 4 8 = false := u_not (fun h => cp1 hσ hno 2 4 6 7 8 false rfl h h267 h678)
            let h258 : σ 2 5 8 = false := u_not (fun h => cp1 hσ hno 2 5 6 7 8 false rfl h h267 h678)
            let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 6 false rfl h h036 h126)
            let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 0 1 2 4 8 false rfl h012 h h248)
            let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 8 false rfl h012 h h258)
            let h245 : σ 2 4 5 = false := u_not (cp2 hσ hno 1 2 3 4 5 true rfl h124 h135)
            let h246 : σ 2 4 6 = false := u_not (cp2 hσ hno 1 2 3 4 6 true rfl h124 h136)
            let h256 : σ 2 5 6 = false := u_not (cp2 hσ hno 1 2 3 5 6 true rfl h125 h136)
            let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h246 h h678)
            let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 2 5 6 7 8 false rfl h256 h h678)
            let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
            let h145 : σ 1 4 5 = true := u_not (fun h => cp1 hσ hno 1 2 4 5 6 false rfl h126 h h456)
            let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 2 4 5 6 8 false rfl h245 h456)
            let h014 : σ 0 1 4 = false := u_not (fun h => cp2 hσ hno 0 1 3 4 5 true rfl h h035 h145)
            let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h356 h h568)
            let h146 : σ 1 4 6 = true := u_not (cp2 hσ hno 0 1 2 4 6 false rfl h014 h026)
            let h137 : σ 1 3 7 = false := u_not (fun h => cp0 hσ hno 0 1 3 7 8 true rfl h013 h h378)
            cp1 hσ hno 1 3 4 6 7 true rfl h137 h146 h467
        | false =>
          let h124 : σ 1 2 4 = false := u_not (fun h => sq0 hσ 1 2 3 4 false rfl h123 h h134)
          let h145 : σ 1 4 5 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h123 h h235)
          let h146 : σ 1 4 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h123 h h236)
          let h156 : σ 1 5 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 5 6 true rfl h123 h h236)
          let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h146 h h678)
          let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 1 5 6 7 8 false rfl h156 h h678)
          let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
          let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 6 false rfl h124 h h456)
          let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 1 4 5 6 8 false rfl h145 h456)
          let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 2 3 4 5 true rfl h h035 h245)
          let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h356 h h568)
          let h237 : σ 2 3 7 = false := u_not (fun h => cp0 hσ hno 0 2 3 7 8 true rfl h023 h h378)
          let h167 : σ 1 6 7 = false := u_not (fun h => cp3 hσ hno 1 2 3 6 7 true rfl h123 h h237)
          let h246 : σ 2 4 6 = false := u_not (fun h => cp1 hσ hno 2 3 4 6 7 true rfl h237 h h467)
          let h016 : σ 0 1 6 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h h167 h678)
          cp1 hσ hno 0 1 2 4 6 false rfl h016 h024 h246
      | false =>
        let h123 : σ 1 2 3 = false := u_not (sq1 hσ 0 1 2 3 true rfl h013 h023)
        let h014 : σ 0 1 4 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 4 false rfl h h023 h234)
        let h015 : σ 0 1 5 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 5 false rfl h h023 h235)
        let h145 : σ 1 4 5 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h123 h h235)
        let h156 : σ 1 5 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 5 6 true rfl h123 h h236)
        let h456 : σ 4 5 6 = true := u_not (cp0 hσ hno 0 1 4 5 6 false rfl h014 h145)
        let h567 : σ 5 6 7 = true := u_not (cp0 hσ hno 0 1 5 6 7 false rfl h015 h156)
        cp0 hσ hno 3 4 5 6 7 true rfl h345 h456 h567
    | false =>
      let h014 : σ 0 1 4 = false := u_not (fun h => sq0 hσ 0 1 3 4 false rfl h013 h h034)
      let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 1 2 3 4 false rfl h013 h h134)
      let h045 : σ 0 4 5 = false := u_not (fun h => cp3 hσ hno 0 1 3 4 5 true rfl h013 h h135)
      let h046 : σ 0 4 6 = false := u_not (fun h => cp3 hσ hno 0 1 3 4 6 true rfl h013 h h136)
      let h056 : σ 0 5 6 = false := u_not (fun h => cp3 hσ hno 0 1 3 5 6 true rfl h013 h h136)
      let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h046 h h678)
      let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 0 5 6 7 8 false rfl h056 h h678)
      let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
      let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 6 false rfl h014 h h456)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 0 2 4 5 6 false rfl h024 h h456)
      let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 0 4 5 6 8 false rfl h045 h456)
      let h123 : σ 1 2 3 = true := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h h145 h235)
      let h124 : σ 1 2 4 = false := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h h135 h245)
      let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 5 6 7 8 false rfl h356 h h568)
      let h012 : σ 0 1 2 = false := u_not (fun h => sq2 hσ 0 1 2 3 true rfl h h013 h123)
      let h237 : σ 2 3 7 = false := u_not (fun h => cp0 hσ hno 1 2 3 7 8 true rfl h123 h h378)
      let h246 : σ 2 4 6 = true := u_not (cp0 hσ hno 0 1 2 4 6 false rfl h012 h124)
      cp1 hσ hno 2 3 4 6 7 true rfl h237 h246 h467

private lemma refute_7
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h034 : σ 0 3 4 = false)
    (h036 : σ 0 3 6 = false)
    (h134 : σ 1 3 4 = false)
    (h136 : σ 1 3 6 = false)
    (h234 : σ 2 3 4 = false)
    (h236 : σ 2 3 6 = false)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h348 : σ 3 4 8 = true)
    (h356 : σ 3 5 6 = false)
    (h367 : σ 3 6 7 = true) : False :=
  let h056 : σ 0 5 6 = false := u_not (fun h => sq1 hσ 0 3 5 6 false rfl h036 h h356)
  let h156 : σ 1 5 6 = false := u_not (fun h => sq1 hσ 1 3 5 6 false rfl h136 h h356)
  let h256 : σ 2 5 6 = false := u_not (fun h => sq1 hσ 2 3 5 6 false rfl h236 h h356)
  let h456 : σ 4 5 6 = false := u_not (sq1 hσ 3 4 5 6 true rfl h346 h356)
  match h245 : σ 2 4 5 with
  | true =>
    match h124 : σ 1 2 4 with
    | true =>
      let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 4 false rfl h h034 h124)
      let h135 : σ 1 3 5 = true := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h124 h h245)
      let h246 : σ 2 4 6 = false := u_not (cp2 hσ hno 1 2 3 4 6 true rfl h124 h136)
      let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 2 4 5 7 true rfl h124 h245)
      let h678 : σ 6 7 8 = false := u_not (hsym h012)
      let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h246 h h678)
      let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
      let h013 : σ 0 1 3 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 7 true rfl h h135 h357)
      let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 1 3 5 7 8 true rfl h135 h357)
      let h024 : σ 0 2 4 = false := u_not (fun h => cp2 hσ hno 0 1 2 3 4 false rfl h013 h h134)
      let h468 : σ 4 6 8 = false := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h457 h h578)
      cp0 hσ hno 0 2 4 6 8 false rfl h024 h246 h468
    | false =>
      match h012 : σ 0 1 2 with
      | true =>
        match h013 : σ 0 1 3 with
        | true =>
          match h023 : σ 0 2 3 with
          | true =>
            match h015 : σ 0 1 5 with
            | true =>
              match h024 : σ 0 2 4 with
              | true =>
                let h035 : σ 0 3 5 = true := u_not (fun h => cp2 hσ hno 0 2 3 4 5 true rfl h024 h h245)
                let h246 : σ 2 4 6 = false := u_not (cp2 hσ hno 0 2 3 4 6 true rfl h024 h036)
                let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 0 2 4 5 7 true rfl h024 h245)
                let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 1 2 4 6 7 false rfl h124 h246)
                let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 1 2 4 6 8 false rfl h124 h246)
                let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
                cp0 hσ hno 0 3 5 7 8 true rfl h035 h357 h578
              | false =>
                match h016 : σ 0 1 6 with
                | true =>
                  let h246 : σ 2 4 6 = true := u_not (cp1 hσ hno 0 1 2 4 6 false rfl h016 h024)
                  let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
                  let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 5 true rfl h012 h h235)
                  let h357 : σ 3 5 7 = false := u_not (cp0 hσ hno 0 2 3 5 7 true rfl h023 h235)
                  let h358 : σ 3 5 8 = false := u_not (cp0 hσ hno 0 2 3 5 8 true rfl h023 h235)
                  let h146 : σ 1 4 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h123 h h236)
                  let h467 : σ 4 6 7 = false := u_not (cp2 hσ hno 3 4 5 6 7 true rfl h346 h357)
                  let h678 : σ 6 7 8 = false := u_not (cp1 hσ hno 3 5 6 7 8 true rfl h358 h367)
                  cp0 hσ hno 1 4 6 7 8 false rfl h146 h467 h678
                | false =>
                  let h026 : σ 0 2 6 = false := u_not (sq0 hσ 0 1 2 6 true rfl h012 h016)
                  match h025 : σ 0 2 5 with
                  | true =>
                    match h035 : σ 0 3 5 with
                    | true =>
                      match h017 : σ 0 1 7 with
                      | true =>
                        let h067 : σ 0 6 7 = true := u_not (sq0 hσ 0 1 6 7 false rfl h016 h017)
                        match h014 : σ 0 1 4 with
                        | true =>
                          let h046 : σ 0 4 6 = false := u_not (sq0 hσ 0 1 4 6 true rfl h014 h016)
                          let h467 : σ 4 6 7 = true := u_not (sq3 hσ 0 4 6 7 false rfl h046 h067)
                          let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
                          let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 0 2 3 5 7 true rfl h023 h h357)
                          let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 0 3 5 7 8 true rfl h035 h357)
                          let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 5 6 false rfl h h235 h356)
                          let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
                          let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
                          let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
                          let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 2 3 4 5 7 true rfl h237 h245)
                          cp2 hσ hno 4 5 6 7 8 false rfl h457 h468 h578
                        | false =>
                          let h145 : σ 1 4 5 = true := u_not (sq2 hσ 0 1 4 5 false rfl h014 h015)
                          let h047 : σ 0 4 7 = true := u_not (sq0 hσ 0 1 4 7 false rfl h014 h017)
                          match h018 : σ 0 1 8 with
                          | true =>
                            let h048 : σ 0 4 8 = true := u_not (sq0 hσ 0 1 4 8 false rfl h014 h018)
                            match h046 : σ 0 4 6 with
                            | true =>
                              let h146 : σ 1 4 6 = true := u_not (sq1 hσ 0 1 4 6 false rfl h016 h046)
                              let h246 : σ 2 4 6 = true := u_not (sq1 hσ 0 2 4 6 false rfl h026 h046)
                              let h123 : σ 1 2 3 = true := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h h146 h236)
                              let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
                              cp0 hσ hno 0 1 2 3 5 true rfl h012 h123 h235
                            | false =>
                              let h467 : σ 4 6 7 = true := u_not (sq2 hσ 0 4 6 7 false rfl h046 h047)
                              let h468 : σ 4 6 8 = true := u_not (sq2 hσ 0 4 6 8 false rfl h046 h048)
                              let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
                              let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 4 6 7 8 false rfl h346 h h468)
                              let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 0 3 5 7 8 true rfl h035 h357)
                              let h137 : σ 1 3 7 = false := u_not (fun h => cp0 hσ hno 0 1 3 7 8 true rfl h013 h h378)
                              let h457 : σ 4 5 7 = true := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h h468 h578)
                              cp1 hσ hno 1 3 4 5 7 true rfl h137 h145 h457
                          | false =>
                            let h358 : σ 3 5 8 = false := u_not (cp1 hσ hno 0 1 3 5 8 true rfl h018 h035)
                            let h468 : σ 4 6 8 = false := u_not (cp2 hσ hno 3 4 5 6 8 true rfl h346 h358)
                            let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 8 false rfl h014 h h468)
                            let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 0 2 4 6 8 false rfl h024 h h468)
                            let h123 : σ 1 2 3 = true := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h h146 h236)
                            let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
                            cp0 hσ hno 0 1 2 3 5 true rfl h012 h123 h235
                      | false =>
                        let h357 : σ 3 5 7 = false := u_not (cp1 hσ hno 0 1 3 5 7 true rfl h017 h035)
                        let h467 : σ 4 6 7 = false := u_not (cp2 hσ hno 3 4 5 6 7 true rfl h346 h357)
                        let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 0 2 4 6 7 false rfl h024 h h467)
                        let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
                        let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 5 true rfl h012 h h235)
                        let h358 : σ 3 5 8 = false := u_not (cp0 hσ hno 0 2 3 5 8 true rfl h023 h235)
                        let h146 : σ 1 4 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h123 h h236)
                        let h678 : σ 6 7 8 = false := u_not (cp1 hσ hno 3 5 6 7 8 true rfl h358 h367)
                        cp0 hσ hno 1 4 6 7 8 false rfl h146 h467 h678
                    | false =>
                      let h235 : σ 2 3 5 = false := u_not (sq1 hσ 0 2 3 5 true rfl h025 h035)
                      let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
                      let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 5 6 false rfl h h235 h356)
                      let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
                      let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
                      let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 2 4 6 7 false rfl h024 h246)
                      let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
                      let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 2 3 4 5 7 true rfl h237 h245)
                      let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 3 4 6 7 8 true rfl h346 h467)
                      let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                      let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
                      let h257 : σ 2 5 7 = false := u_not (fun h => cp0 hσ hno 0 2 5 7 8 true rfl h025 h h578)
                      cp3 hσ hno 1 2 5 6 7 true rfl h125 h167 h257
                  | false =>
                    let h125 : σ 1 2 5 = false := u_not (sq1 hσ 0 1 2 5 true rfl h015 h025)
                    let h235 : σ 2 3 5 = false := u_not (sq2 hσ 0 2 3 5 true rfl h023 h025)
                    let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 5 6 false rfl h h235 h356)
                    let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
                    let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
                    let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
                    let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 2 4 6 7 false rfl h024 h246)
                    let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
                    let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 2 3 4 5 7 true rfl h237 h245)
                    let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 3 4 6 7 8 true rfl h346 h467)
                    let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                    let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
                    let h257 : σ 2 5 7 = false := u_not (fun h => cp1 hσ hno 2 3 5 7 8 true rfl h238 h h578)
                    cp3 hσ hno 1 2 5 6 7 true rfl h125 h167 h257
            | false =>
              let h125 : σ 1 2 5 = false := u_not (sq2 hσ 0 1 2 5 true rfl h012 h015)
              let h016 : σ 0 1 6 = false := u_not (fun h => sq0 hσ 0 1 5 6 false rfl h015 h h056)
              let h235 : σ 2 3 5 = false := u_not (cp1 hσ hno 0 1 2 3 5 true rfl h015 h023)
              let h024 : σ 0 2 4 = false := u_not (fun h => cp1 hσ hno 0 1 2 4 5 true rfl h015 h h245)
              let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 5 6 false rfl h h235 h356)
              let h246 : σ 2 4 6 = false := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h235 h h356)
              let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 2 4 6 7 false rfl h024 h246)
              let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 2 4 6 8 false rfl h024 h246)
              let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
              let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
              let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 3 4 6 7 8 true rfl h346 h467)
              let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 2 3 4 5 7 true rfl h237 h245)
              let h167 : σ 1 6 7 = true := u_not (fun h => cp0 hσ hno 0 1 6 7 8 false rfl h016 h h678)
              let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
              let h257 : σ 2 5 7 = true := u_not (cp3 hσ hno 1 2 5 6 7 true rfl h125 h167)
              cp1 hσ hno 2 3 5 7 8 true rfl h238 h257 h578
          | false =>
            let h123 : σ 1 2 3 = false := u_not (sq1 hσ 0 1 2 3 true rfl h013 h023)
            let h014 : σ 0 1 4 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 4 false rfl h h023 h234)
            let h235 : σ 2 3 5 = true := u_not (fun h => cp0 hσ hno 0 2 3 5 6 false rfl h023 h h356)
            let h146 : σ 1 4 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h123 h h236)
            let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 6 false rfl h014 h h456)
            let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 1 4 6 7 false rfl h014 h146)
            let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 1 4 6 8 false rfl h014 h146)
            let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
            let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 4 6 7 8 false rfl h346 h h468)
            let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 2 3 5 7 8 true rfl h235 h357)
            let h137 : σ 1 3 7 = false := u_not (fun h => cp0 hσ hno 0 1 3 7 8 true rfl h013 h h378)
            let h457 : σ 4 5 7 = true := u_not (fun h => cp2 hσ hno 4 5 6 7 8 false rfl h h468 h578)
            cp1 hσ hno 1 3 4 5 7 true rfl h137 h145 h457
        | false =>
          let h023 : σ 0 2 3 = false := u_not (sq0 hσ 0 1 2 3 true rfl h012 h013)
          let h123 : σ 1 2 3 = false := u_not (sq2 hσ 0 1 2 3 true rfl h012 h013)
          let h014 : σ 0 1 4 = false := u_not (fun h => sq0 hσ 0 1 3 4 false rfl h013 h h034)
          let h135 : σ 1 3 5 = true := u_not (fun h => cp0 hσ hno 0 1 3 5 6 false rfl h013 h h356)
          let h235 : σ 2 3 5 = true := u_not (fun h => cp0 hσ hno 0 2 3 5 6 false rfl h023 h h356)
          let h146 : σ 1 4 6 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 6 true rfl h123 h h236)
          let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 1 4 6 7 false rfl h014 h146)
          let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 1 4 6 8 false rfl h014 h146)
          let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
          let h358 : σ 3 5 8 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 8 true rfl h346 h h468)
          let h127 : σ 1 2 7 = true := u_not (fun h => cp1 hσ hno 1 2 3 5 7 true rfl h h135 h357)
          let h278 : σ 2 7 8 = true := u_not (fun h => cp3 hσ hno 2 3 5 7 8 false rfl h235 h h358)
          cp0 hσ hno 0 1 2 7 8 true rfl h012 h127 h278
      | false =>
        let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 0 1 2 3 4 false rfl h012 h h234)
        let h246 : σ 2 4 6 = true := u_not (cp0 hσ hno 0 1 2 4 6 false rfl h012 h124)
        let h248 : σ 2 4 8 = true := u_not (cp0 hσ hno 0 1 2 4 8 false rfl h012 h124)
        let h678 : σ 6 7 8 = false := u_not (hsym h012)
        let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
        let h267 : σ 2 6 7 = true := u_not (fun h => cp1 hσ hno 2 4 6 7 8 false rfl h248 h h678)
        let h357 : σ 3 5 7 = false := u_not (cp0 hσ hno 1 2 3 5 7 true rfl h123 h235)
        let h467 : σ 4 6 7 = false := u_not (cp2 hσ hno 3 4 5 6 7 true rfl h346 h357)
        let h578 : σ 5 7 8 = true := u_not (cp1 hσ hno 3 4 5 7 8 false rfl h348 h357)
        let h046 : σ 0 4 6 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h h467 h678)
        let h126 : σ 1 2 6 = true := u_not (cp3 hσ hno 0 1 2 4 6 true rfl h012 h046)
        let h015 : σ 0 1 5 = true := u_not (fun h => cp2 hσ hno 0 1 4 5 6 false rfl h h046 h156)
        let h157 : σ 1 5 7 = true := u_not (fun h => cp2 hσ hno 1 2 5 6 7 true rfl h126 h h267)
        cp0 hσ hno 0 1 5 7 8 true rfl h015 h157 h578
  | false =>
    let h246 : σ 2 4 6 = false := u_not (fun h => sq0 hσ 2 4 5 6 false rfl h245 h h256)
    let h024 : σ 0 2 4 = true := u_not (fun h => cp0 hσ hno 0 2 4 5 6 false rfl h h245 h456)
    let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 6 false rfl h h245 h456)
    let h013 : σ 0 1 3 = true := u_not (fun h => cp2 hσ hno 0 1 2 3 4 false rfl h h024 h134)
    let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 4 false rfl h h034 h124)
    let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 6 false rfl h012 h h256)
    let h678 : σ 6 7 8 = false := u_not (hsym h012)
    let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h246 h h678)
    let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
    let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 7 true rfl h013 h h357)
    let h126 : σ 1 2 6 = false := u_not (fun h => cp1 hσ hno 1 2 3 5 6 false rfl h h135 h356)
    let h267 : σ 2 6 7 = true := u_not (cp0 hσ hno 0 1 2 6 7 false rfl h012 h126)
    let h268 : σ 2 6 8 = true := u_not (cp0 hσ hno 0 1 2 6 8 false rfl h012 h126)
    let h457 : σ 4 5 7 = true := u_not (cp3 hσ hno 2 4 5 6 7 true rfl h245 h267)
    let h468 : σ 4 6 8 = true := u_not (sq3 hσ 2 4 6 8 false rfl h246 h268)
    let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 3 4 5 7 8 true rfl h345 h457)
    let h378 : σ 3 7 8 = true := u_not (fun h => cp3 hσ hno 3 4 6 7 8 false rfl h346 h h468)
    let h257 : σ 2 5 7 = true := u_not (fun h => cp2 hσ hno 2 5 6 7 8 false rfl h h268 h578)
    let h137 : σ 1 3 7 = false := u_not (fun h => cp0 hσ hno 0 1 3 7 8 true rfl h013 h h378)
    cp2 hσ hno 1 2 3 5 7 true rfl h125 h137 h257

private lemma refute_8
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h034 : σ 0 3 4 = false)
    (h234 : σ 2 3 4 = false)
    (h345 : σ 3 4 5 = true)
    (h347 : σ 3 4 7 = true)
    (h348 : σ 3 4 8 = true)
    (h367 : σ 3 6 7 = false) : False :=
  let h467 : σ 4 6 7 = false := u_not (sq1 hσ 3 4 6 7 true rfl h347 h367)
  let h457 : σ 4 5 7 = false := u_not (cp3 hσ hno 3 4 5 6 7 false rfl h345 h367)
  let h678 : σ 6 7 8 = true := u_not (cp1 hσ hno 3 4 6 7 8 false rfl h348 h367)
  let h012 : σ 0 1 2 = true := u_not (fun h => hsym h h678)
  let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
  let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 7 false rfl h124 h h457)
  let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 7 false rfl h124 h h467)
  match h024 : σ 0 2 4 with
  | true =>
    let h023 : σ 0 2 3 = true := u_not (fun h => sq0 hσ 0 2 3 4 false rfl h h024 h034)
    let h035 : σ 0 3 5 = true := u_not (fun h => cp2 hσ hno 0 2 3 4 5 true rfl h024 h h245)
    let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 0 2 4 5 6 true rfl h024 h245)
    let h056 : σ 0 5 6 = true := u_not (fun h => cp3 hσ hno 0 2 4 5 6 false rfl h024 h h246)
    let h567 : σ 5 6 7 = false := u_not (fun h => cp0 hσ hno 0 5 6 7 8 true rfl h056 h h678)
    let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 1 4 5 6 7 false rfl h h456 h567)
    let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h347 h h567)
    let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 0 2 3 5 6 true rfl h023 h h356)
    let h568 : σ 5 6 8 = false := u_not (cp0 hσ hno 0 3 5 6 8 true rfl h035 h356)
    let h123 : σ 1 2 3 = true := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h h145 h235)
    let h478 : σ 4 7 8 = false := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h456 h h568)
    let h236 : σ 2 3 6 = false := u_not (cp0 hσ hno 0 1 2 3 6 true rfl h012 h123)
    let h247 : σ 2 4 7 = true := u_not (fun h => cp0 hσ hno 1 2 4 7 8 false rfl h124 h h478)
    cp2 hσ hno 2 3 4 6 7 false rfl h236 h247 h367
  | false =>
    match h123 : σ 1 2 3 with
    | true =>
      let h235 : σ 2 3 5 = false := u_not (cp0 hσ hno 0 1 2 3 5 true rfl h012 h123)
      let h236 : σ 2 3 6 = false := u_not (cp0 hσ hno 0 1 2 3 6 true rfl h012 h123)
      let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
      let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 2 3 4 5 6 false rfl h235 h246)
      let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
      let h247 : σ 2 4 7 = false := u_not (fun h => cp2 hσ hno 2 3 4 6 7 false rfl h236 h h367)
      let h567 : σ 5 6 7 = false := u_not (sq3 hσ 3 5 6 7 true rfl h356 h367)
      let h478 : σ 4 7 8 = true := u_not (cp0 hσ hno 0 2 4 7 8 false rfl h024 h247)
      let h568 : σ 5 6 8 = true := u_not (cp3 hσ hno 4 5 6 7 8 true rfl h456 h478)
      let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 8 true rfl h h356 h568)
      let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 8 true rfl h238 h h568)
      let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
      cp0 hσ hno 1 2 5 6 7 false rfl h125 h256 h567
    | false =>
      let h236 : σ 2 3 6 = true := u_not (fun h => cp0 hσ hno 1 2 3 6 7 false rfl h123 h h367)
      match h014 : σ 0 1 4 with
      | true =>
        let h023 : σ 0 2 3 = true := u_not (fun h => cp1 hσ hno 0 1 2 3 4 false rfl h014 h h234)
        let h056 : σ 0 5 6 = true := u_not (fun h => cp3 hσ hno 0 2 3 5 6 false rfl h023 h h236)
        let h368 : σ 3 6 8 = false := u_not (cp0 hσ hno 0 2 3 6 8 true rfl h023 h236)
        let h567 : σ 5 6 7 = false := u_not (fun h => cp0 hσ hno 0 5 6 7 8 true rfl h056 h h678)
        let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 3 4 6 7 8 true rfl h347 h368)
        let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h347 h h567)
        let h247 : σ 2 4 7 = true := u_not (fun h => cp0 hσ hno 0 2 4 7 8 false rfl h024 h h478)
        let h235 : σ 2 3 5 = false := u_not (fun h => cp0 hσ hno 0 2 3 5 6 true rfl h023 h h356)
        let h357 : σ 3 5 7 = true := u_not (cp2 hσ hno 2 3 4 5 7 false rfl h235 h247)
        let h145 : σ 1 4 5 = false := u_not (fun h => cp3 hσ hno 1 2 3 4 5 true rfl h123 h h235)
        let h578 : σ 5 7 8 = false := u_not (cp2 hσ hno 3 5 6 7 8 true rfl h357 h368)
        cp0 hσ hno 1 4 5 7 8 false rfl h145 h457 h578
      | false =>
        let h145 : σ 1 4 5 = true := u_not (fun h => cp0 hσ hno 0 1 4 5 7 false rfl h014 h h457)
        let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 7 false rfl h014 h h467)
        let h235 : σ 2 3 5 = true := u_not (cp3 hσ hno 1 2 3 4 5 true rfl h123 h145)
        match h023 : σ 0 2 3 with
        | true =>
          let h356 : σ 3 5 6 = false := u_not (cp0 hσ hno 0 2 3 5 6 true rfl h023 h235)
          let h056 : σ 0 5 6 = true := u_not (fun h => cp3 hσ hno 0 2 3 5 6 false rfl h023 h h236)
          let h567 : σ 5 6 7 = true := u_not (cp1 hσ hno 3 4 5 6 7 false rfl h347 h356)
          cp0 hσ hno 0 5 6 7 8 true rfl h056 h567 h678
        | false =>
          match h045 : σ 0 4 5 with
          | true =>
            match h125 : σ 1 2 5 with
            | true =>
              let h256 : σ 2 5 6 = false := u_not (cp0 hσ hno 0 1 2 5 6 true rfl h012 h125)
              let h258 : σ 2 5 8 = false := u_not (cp0 hσ hno 0 1 2 5 8 true rfl h012 h125)
              let h356 : σ 3 5 6 = false := u_not (sq1 hσ 2 3 5 6 true rfl h236 h256)
              let h358 : σ 3 5 8 = false := u_not (sq3 hσ 2 3 5 8 true rfl h235 h258)
              let h267 : σ 2 6 7 = false := u_not (fun h => cp1 hσ hno 2 5 6 7 8 true rfl h258 h h678)
              let h567 : σ 5 6 7 = true := u_not (cp1 hσ hno 3 4 5 6 7 false rfl h347 h356)
              let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 3 4 5 7 8 true rfl h347 h358)
              let h056 : σ 0 5 6 = false := u_not (fun h => cp0 hσ hno 0 5 6 7 8 true rfl h h567 h678)
              let h147 : σ 1 4 7 = true := u_not (fun h => cp0 hσ hno 0 1 4 7 8 false rfl h014 h h478)
              let h126 : σ 1 2 6 = false := u_not (cp3 hσ hno 0 1 2 5 6 false rfl h012 h056)
              cp2 hσ hno 1 2 4 6 7 false rfl h126 h147 h267
            | false =>
              let h256 : σ 2 5 6 = true := u_not (cp2 hσ hno 1 2 4 5 6 false rfl h125 h146)
              let h567 : σ 5 6 7 = false := u_not (fun h => cp0 hσ hno 2 5 6 7 8 true rfl h256 h h678)
              let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h347 h h567)
              let h568 : σ 5 6 8 = false := u_not (cp0 hσ hno 2 3 5 6 8 true rfl h235 h356)
              match h013 : σ 0 1 3 with
              | true =>
                let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 6 true rfl h013 h h356)
                match h017 : σ 0 1 7 with
                | true =>
                  let h147 : σ 1 4 7 = true := u_not (sq2 hσ 0 1 4 7 false rfl h014 h017)
                  let h357 : σ 3 5 7 = true := u_not (cp2 hσ hno 1 3 4 5 7 false rfl h135 h147)
                  let h136 : σ 1 3 6 = true := u_not (fun h => cp2 hσ hno 1 3 4 6 7 false rfl h h147 h367)
                  let h267 : σ 2 6 7 = true := u_not (fun h => cp3 hσ hno 2 3 5 6 7 false rfl h235 h h357)
                  let h026 : σ 0 2 6 = true := u_not (fun h => cp2 hσ hno 0 1 2 3 6 true rfl h013 h h136)
                  cp0 hσ hno 0 2 6 7 8 true rfl h026 h267 h678
                | false =>
                  let h027 : σ 0 2 7 = false := u_not (sq0 hσ 0 1 2 7 true rfl h012 h017)
                  match h018 : σ 0 1 8 with
                  | true =>
                    let h148 : σ 1 4 8 = true := u_not (sq2 hσ 0 1 4 8 false rfl h014 h018)
                    let h358 : σ 3 5 8 = true := u_not (cp2 hσ hno 1 3 4 5 8 false rfl h135 h148)
                    let h268 : σ 2 6 8 = true := u_not (fun h => cp3 hσ hno 2 3 5 6 8 false rfl h235 h h358)
                    let h126 : σ 1 2 6 = false := u_not (fun h => cp0 hσ hno 0 1 2 6 8 true rfl h012 h h268)
                    let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 1 2 4 5 6 true rfl h126 h145)
                    let h478 : σ 4 7 8 = false := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h456 h h568)
                    let h147 : σ 1 4 7 = true := u_not (fun h => sq2 hσ 1 4 7 8 false rfl h h148 h478)
                    let h267 : σ 2 6 7 = true := u_not (cp2 hσ hno 1 2 4 6 7 false rfl h126 h147)
                    let h136 : σ 1 3 6 = true := u_not (fun h => cp2 hσ hno 1 3 4 6 7 false rfl h h147 h367)
                    let h026 : σ 0 2 6 = false := u_not (fun h => sq2 hσ 0 2 6 7 true rfl h h027 h267)
                    cp2 hσ hno 0 1 2 3 6 true rfl h013 h026 h136
                  | false =>
                    let h038 : σ 0 3 8 = false := u_not (sq0 hσ 0 1 3 8 true rfl h013 h018)
                    match h026 : σ 0 2 6 with
                    | true =>
                      let h036 : σ 0 3 6 = true := u_not (sq0 hσ 0 2 3 6 false rfl h023 h026)
                      let h267 : σ 2 6 7 = false := u_not (sq2 hσ 0 2 6 7 true rfl h026 h027)
                      let h368 : σ 3 6 8 = false := u_not (sq2 hσ 0 3 6 8 true rfl h036 h038)
                      let h357 : σ 3 5 7 = false := u_not (cp3 hσ hno 2 3 5 6 7 false rfl h235 h267)
                      let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 3 4 6 7 8 true rfl h347 h368)
                      let h147 : σ 1 4 7 = false := u_not (fun h => cp2 hσ hno 1 3 4 5 7 false rfl h135 h h357)
                      cp0 hσ hno 0 1 4 7 8 false rfl h014 h147 h478
                    | false =>
                      let h136 : σ 1 3 6 = false := u_not (cp2 hσ hno 0 1 2 3 6 true rfl h013 h026)
                      let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 0 2 4 5 6 true rfl h026 h045)
                      let h147 : σ 1 4 7 = false := u_not (fun h => cp2 hσ hno 1 3 4 6 7 false rfl h136 h h367)
                      let h478 : σ 4 7 8 = false := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h456 h h568)
                      cp0 hσ hno 0 1 4 7 8 false rfl h014 h147 h478
              | false =>
                let h135 : σ 1 3 5 = true := u_not (cp3 hσ hno 0 1 3 4 5 true rfl h013 h045)
                let h126 : σ 1 2 6 = true := u_not (fun h => cp1 hσ hno 1 2 3 5 6 true rfl h h135 h356)
                let h267 : σ 2 6 7 = false := u_not (cp0 hσ hno 0 1 2 6 7 true rfl h012 h126)
                let h268 : σ 2 6 8 = false := u_not (cp0 hσ hno 0 1 2 6 8 true rfl h012 h126)
                let h357 : σ 3 5 7 = false := u_not (cp3 hσ hno 2 3 5 6 7 false rfl h235 h267)
                let h368 : σ 3 6 8 = false := u_not (sq3 hσ 2 3 6 8 true rfl h236 h268)
                let h578 : σ 5 7 8 = true := u_not (cp1 hσ hno 3 4 5 7 8 false rfl h348 h357)
                let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 3 4 6 7 8 true rfl h347 h368)
                let h257 : σ 2 5 7 = false := u_not (fun h => cp2 hσ hno 2 5 6 7 8 true rfl h h268 h578)
                let h147 : σ 1 4 7 = true := u_not (fun h => cp0 hσ hno 0 1 4 7 8 false rfl h014 h h478)
                cp2 hσ hno 1 2 4 5 7 false rfl h125 h147 h257
          | false =>
            let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 4 5 false rfl h012 h045)
            let h578 : σ 5 7 8 = true := u_not (cp0 hσ hno 0 4 5 7 8 false rfl h045 h457)
            let h256 : σ 2 5 6 = true := u_not (cp2 hσ hno 1 2 4 5 6 false rfl h125 h146)
            let h567 : σ 5 6 7 = false := u_not (fun h => cp0 hσ hno 2 5 6 7 8 true rfl h256 h h678)
            let h456 : σ 4 5 6 = true := u_not (fun h => cp0 hσ hno 0 4 5 6 7 false rfl h045 h h567)
            let h126 : σ 1 2 6 = true := u_not (fun h => cp1 hσ hno 1 2 4 5 6 true rfl h h145 h456)
            let h268 : σ 2 6 8 = false := u_not (cp0 hσ hno 0 1 2 6 8 true rfl h012 h126)
            let h368 : σ 3 6 8 = false := u_not (sq3 hσ 2 3 6 8 true rfl h236 h268)
            let h257 : σ 2 5 7 = false := u_not (fun h => cp2 hσ hno 2 5 6 7 8 true rfl h h268 h578)
            let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 3 4 6 7 8 true rfl h347 h368)
            let h147 : σ 1 4 7 = false := u_not (fun h => cp2 hσ hno 1 2 4 5 7 false rfl h125 h h257)
            cp0 hσ hno 0 1 4 7 8 false rfl h014 h147 h478

private lemma refute_9
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h034 : σ 0 3 4 = false)
    (h134 : σ 1 3 4 = false)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = true)
    (h347 : σ 3 4 7 = true)
    (h348 : σ 3 4 8 = false) : False :=
  let h358 : σ 3 5 8 = false := u_not (sq0 hσ 3 4 5 8 true rfl h345 h348)
  let h458 : σ 4 5 8 = false := u_not (sq2 hσ 3 4 5 8 true rfl h345 h348)
  let h368 : σ 3 6 8 = false := u_not (sq0 hσ 3 4 6 8 true rfl h346 h348)
  let h468 : σ 4 6 8 = false := u_not (sq2 hσ 3 4 6 8 true rfl h346 h348)
  let h478 : σ 4 7 8 = false := u_not (sq2 hσ 3 4 7 8 true rfl h347 h348)
  let h013 : σ 0 1 3 = true := u_not (fun h => cp0 hσ hno 0 1 3 4 8 false rfl h h134 h348)
  let h158 : σ 1 5 8 = false := u_not (fun h => cp3 hσ hno 1 3 4 5 8 true rfl h134 h h348)
  match h246 : σ 2 4 6 with
  | true =>
    match h012 : σ 0 1 2 with
    | true =>
      let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 8 false rfl h124 h h458)
      let h247 : σ 2 4 7 = true := u_not (fun h => cp0 hσ hno 1 2 4 7 8 false rfl h124 h h478)
      match h023 : σ 0 2 3 with
      | true =>
        let h234 : σ 2 3 4 = false := u_not (sq3 hσ 0 2 3 4 true rfl h023 h034)
        let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 8 false rfl h h234 h348)
        let h235 : σ 2 3 5 = false := u_not (cp0 hσ hno 0 1 2 3 5 true rfl h012 h123)
        let h236 : σ 2 3 6 = false := u_not (cp0 hσ hno 0 1 2 3 6 true rfl h012 h123)
        let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
        let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 2 3 4 5 6 false rfl h235 h246)
        let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
        let h367 : σ 3 6 7 = true := u_not (cp2 hσ hno 2 3 4 6 7 false rfl h236 h247)
        let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 2 3 4 6 7 true rfl h237 h246)
        let h678 : σ 6 7 8 = false := u_not (sq2 hσ 3 6 7 8 true rfl h367 h368)
        let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h h467 h678)
        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
        let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h h356 h567)
        let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 7 true rfl h237 h h567)
        let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
        cp2 hσ hno 1 2 4 5 6 false rfl h125 h146 h256
      | false =>
        let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 0 2 3 4 8 false rfl h023 h h348)
        let h235 : σ 2 3 5 = true := u_not (fun h => cp0 hσ hno 0 2 3 5 8 false rfl h023 h h358)
        let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 2 3 4 5 6 true rfl h234 h345)
        let h256 : σ 2 5 6 = true := u_not (fun h => cp3 hσ hno 2 3 4 5 6 false rfl h234 h h346)
        let h467 : σ 4 6 7 = false := u_not (cp0 hσ hno 2 3 4 6 7 true rfl h234 h346)
        let h267 : σ 2 6 7 = true := u_not (fun h => cp3 hσ hno 2 3 4 6 7 false rfl h234 h h347)
        match h025 : σ 0 2 5 with
        | true =>
          let h026 : σ 0 2 6 = true := u_not (fun h => sq2 hσ 0 2 5 6 true rfl h025 h h256)
          let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 2 5 6 7 true rfl h025 h256)
          let h678 : σ 6 7 8 = false := u_not (cp0 hσ hno 0 2 6 7 8 true rfl h026 h267)
          cp0 hσ hno 4 5 6 7 8 false rfl h456 h567 h678
        | false =>
          let h135 : σ 1 3 5 = false := u_not (cp2 hσ hno 0 1 2 3 5 true rfl h013 h025)
          match h014 : σ 0 1 4 with
          | true =>
            let h145 : σ 1 4 5 = false := u_not (cp2 hσ hno 0 1 2 4 5 true rfl h014 h025)
            let h146 : σ 1 4 6 = false := u_not (fun h => sq2 hσ 1 4 5 6 false rfl h145 h h456)
            let h567 : σ 5 6 7 = true := u_not (cp0 hσ hno 1 4 5 6 7 false rfl h145 h456)
            let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 1 4 6 7 8 false rfl h146 h467)
            cp0 hσ hno 2 5 6 7 8 true rfl h256 h567 h678
          | false =>
            let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 0 1 4 6 7 false rfl h014 h h467)
            let h147 : σ 1 4 7 = true := u_not (fun h => cp0 hσ hno 0 1 4 7 8 false rfl h014 h h478)
            let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 1 3 4 5 6 false rfl h135 h146)
            let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 2 3 5 6 7 true rfl h235 h356)
            let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 4 5 6 7 8 false rfl h456 h567)
            let h367 : σ 3 6 7 = false := u_not (fun h => sq2 hσ 3 6 7 8 true rfl h h368 h678)
            let h026 : σ 0 2 6 = false := u_not (fun h => cp0 hσ hno 0 2 6 7 8 true rfl h h267 h678)
            let h136 : σ 1 3 6 = true := u_not (fun h => cp2 hσ hno 1 3 4 6 7 false rfl h h147 h367)
            cp2 hσ hno 0 1 2 3 6 true rfl h013 h026 h136
    | false =>
      let h023 : σ 0 2 3 = true := u_not (sq0 hσ 0 1 2 3 false rfl h012 h013)
      let h678 : σ 6 7 8 = false := u_not (hsym h012)
      let h234 : σ 2 3 4 = false := u_not (sq3 hσ 0 2 3 4 true rfl h023 h034)
      let h248 : σ 2 4 8 = false := u_not (fun h => sq3 hσ 2 3 4 8 false rfl h234 h h348)
      let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 0 1 2 4 8 false rfl h012 h h248)
      let h136 : σ 1 3 6 = true := u_not (fun h => cp2 hσ hno 1 2 3 4 6 true rfl h124 h h246)
      let h156 : σ 1 5 6 = true := u_not (fun h => cp3 hσ hno 1 2 4 5 6 false rfl h124 h h246)
      let h367 : σ 3 6 7 = false := u_not (cp0 hσ hno 0 1 3 6 7 true rfl h013 h136)
      let h568 : σ 5 6 8 = false := u_not (sq2 hσ 1 5 6 8 true rfl h156 h158)
      let h457 : σ 4 5 7 = false := u_not (cp3 hσ hno 3 4 5 6 7 false rfl h345 h367)
      let h578 : σ 5 7 8 = false := u_not (fun h => sq1 hσ 5 6 7 8 false rfl h568 h h678)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 2 4 5 7 8 false rfl h h457 h578)
      let h135 : σ 1 3 5 = true := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h124 h h245)
      let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 1 2 4 5 6 true rfl h124 h245)
      let h015 : σ 0 1 5 = true := u_not (fun h => sq2 hσ 0 1 3 5 true rfl h013 h h135)
      let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
      cp0 hσ hno 0 1 5 6 7 true rfl h015 h156 h567
  | false =>
    let h236 : σ 2 3 6 = false := u_not (fun h => sq1 hσ 2 3 4 6 true rfl h h246 h346)
    let h268 : σ 2 6 8 = false := u_not (fun h => sq3 hσ 2 4 6 8 false rfl h246 h h468)
    let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 8 false rfl h h246 h468)
    let h258 : σ 2 5 8 = false := u_not (fun h => cp2 hσ hno 2 4 5 6 8 false rfl h246 h h468)
    let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 4 false rfl h h034 h124)
    let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 8 false rfl h012 h h258)
    let h126 : σ 1 2 6 = true := u_not (fun h => cp0 hσ hno 0 1 2 6 8 false rfl h012 h h268)
    let h678 : σ 6 7 8 = false := u_not (hsym h012)
    let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 2 3 6 7 8 false rfl h236 h h678)
    let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h246 h h678)
    let h136 : σ 1 3 6 = false := u_not (fun h => cp0 hσ hno 0 1 3 6 7 true rfl h013 h h367)
    let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
    let h256 : σ 2 5 6 = false := u_not (cp2 hσ hno 1 2 3 5 6 true rfl h125 h136)
    let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 7 true rfl h013 h h357)
    let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 2 5 6 7 8 false rfl h256 h h678)
    let h245 : σ 2 4 5 = false := u_not (cp2 hσ hno 1 2 3 4 5 true rfl h124 h135)
    let h356 : σ 3 5 6 = true := u_not (cp1 hσ hno 1 2 3 5 6 false rfl h126 h135)
    let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
    let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 2 4 5 6 8 false rfl h245 h456)
    sq2 hσ 3 5 6 8 true rfl h356 h358 h568

private lemma refute_10
    {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ)
    (hno : ¬ HasConv5 σ)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False)
    (h034 : σ 0 3 4 = false)
    (h345 : σ 3 4 5 = true)
    (h346 : σ 3 4 6 = false) : False :=
  let h036 : σ 0 3 6 = false := u_not (fun h => sq2 hσ 0 3 4 6 false rfl h034 h h346)
  let h356 : σ 3 5 6 = false := u_not (sq0 hσ 3 4 5 6 true rfl h345 h346)
  let h456 : σ 4 5 6 = false := u_not (sq2 hσ 3 4 5 6 true rfl h345 h346)
  let h016 : σ 0 1 6 = false := u_not (fun h => cp1 hσ hno 0 1 3 4 6 false rfl h h034 h346)
  let h026 : σ 0 2 6 = false := u_not (fun h => cp1 hσ hno 0 2 3 4 6 false rfl h h034 h346)
  let h467 : σ 4 6 7 = true := u_not (cp0 hσ hno 0 3 4 6 7 false rfl h034 h346)
  let h468 : σ 4 6 8 = true := u_not (cp0 hσ hno 0 3 4 6 8 false rfl h034 h346)
  let h568 : σ 5 6 8 = true := u_not (sq3 hσ 4 5 6 8 false rfl h456 h468)
  match h126 : σ 1 2 6 with
  | true =>
    let h012 : σ 0 1 2 = false := u_not (fun h => sq2 hσ 0 1 2 6 true rfl h h016 h126)
    let h134 : σ 1 3 4 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 6 false rfl h126 h h346)
    let h135 : σ 1 3 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 5 6 false rfl h126 h h356)
    let h678 : σ 6 7 8 = false := u_not (hsym h012)
    let h125 : σ 1 2 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h h134 h345)
    let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 3 4 5 7 true rfl h134 h345)
    let h267 : σ 2 6 7 = true := u_not (fun h => cp0 hσ hno 0 2 6 7 8 false rfl h026 h h678)
    let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 0 3 6 7 8 false rfl h036 h h678)
    let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
    let h157 : σ 1 5 7 = true := u_not (fun h => cp2 hσ hno 1 2 5 6 7 true rfl h126 h h267)
    let h015 : σ 0 1 5 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h h157 h578)
    let h257 : σ 2 5 7 = false := u_not (fun h => cp0 hσ hno 1 2 5 7 8 true rfl h125 h h578)
    let h357 : σ 3 5 7 = false := u_not (fun h => cp0 hσ hno 1 3 5 7 8 true rfl h135 h h578)
    let h236 : σ 2 3 6 = false := u_not (fun h => cp2 hσ hno 2 3 5 6 7 true rfl h h257 h367)
    let h235 : σ 2 3 5 = true := u_not (fun h => cp3 hσ hno 2 3 5 6 7 true rfl h h267 h357)
    let h123 : σ 1 2 3 = true := u_not (fun h => sq2 hσ 1 2 3 6 false rfl h h126 h236)
    let h023 : σ 0 2 3 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 5 true rfl h015 h h235)
    let h234 : σ 2 3 4 = false := u_not (fun h => cp0 hσ hno 1 2 3 4 5 true rfl h123 h h345)
    cp0 hσ hno 0 2 3 4 6 false rfl h023 h234 h346
  | false =>
    match h136 : σ 1 3 6 with
    | true =>
      let h236 : σ 2 3 6 = true := u_not (sq1 hσ 1 2 3 6 false rfl h126 h136)
      let h134 : σ 1 3 4 = true := u_not (fun h => sq2 hσ 1 3 4 6 false rfl h h136 h346)
      let h125 : σ 1 2 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h h134 h345)
      let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 3 4 5 7 true rfl h134 h345)
      let h458 : σ 4 5 8 = false := u_not (cp0 hσ hno 1 3 4 5 8 true rfl h134 h345)
      let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
      let h678 : σ 6 7 8 = false := u_not (cp1 hσ hno 4 5 6 7 8 true rfl h458 h467)
      let h257 : σ 2 5 7 = false := u_not (fun h => cp0 hσ hno 1 2 5 7 8 true rfl h125 h h578)
      let h367 : σ 3 6 7 = true := u_not (fun h => cp0 hσ hno 0 3 6 7 8 false rfl h036 h h678)
      cp2 hσ hno 2 3 5 6 7 true rfl h236 h257 h367
    | false =>
      match h167 : σ 1 6 7 with
      | true =>
        let h267 : σ 2 6 7 = true := u_not (sq3 hσ 1 2 6 7 false rfl h126 h167)
        let h367 : σ 3 6 7 = true := u_not (sq3 hσ 1 3 6 7 false rfl h136 h167)
        match h236 : σ 2 3 6 with
        | true =>
          let h234 : σ 2 3 4 = true := u_not (fun h => sq2 hσ 2 3 4 6 false rfl h h236 h346)
          let h235 : σ 2 3 5 = true := u_not (fun h => sq2 hσ 2 3 5 6 false rfl h h236 h356)
          let h257 : σ 2 5 7 = true := u_not (fun h => cp2 hσ hno 2 3 5 6 7 true rfl h236 h h367)
          let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 2 3 4 5 7 true rfl h234 h345)
          let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
          let h025 : σ 0 2 5 = false := u_not (fun h => cp0 hσ hno 0 2 5 7 8 true rfl h h257 h578)
          let h125 : σ 1 2 5 = false := u_not (fun h => cp0 hσ hno 1 2 5 7 8 true rfl h h257 h578)
          let h357 : σ 3 5 7 = false := u_not (fun h => cp0 hσ hno 2 3 5 7 8 true rfl h235 h h578)
          let h134 : σ 1 3 4 = false := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h125 h h345)
          let h135 : σ 1 3 5 = true := u_not (fun h => cp3 hσ hno 1 3 5 6 7 true rfl h h167 h357)
          let h013 : σ 0 1 3 = true := u_not (fun h => cp0 hσ hno 0 1 3 4 6 false rfl h h134 h346)
          cp2 hσ hno 0 1 2 3 5 true rfl h013 h025 h135
        | false =>
          let h246 : σ 2 4 6 = false := u_not (fun h => sq1 hσ 2 3 4 6 false rfl h236 h h346)
          let h256 : σ 2 5 6 = false := u_not (fun h => sq1 hσ 2 3 5 6 false rfl h236 h h356)
          match h245 : σ 2 4 5 with
          | true =>
            match h012 : σ 0 1 2 with
            | true =>
              let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
              let h247 : σ 2 4 7 = true := u_not (cp3 hσ hno 1 2 4 6 7 true rfl h124 h167)
              match h013 : σ 0 1 3 with
              | true =>
                let h134 : σ 1 3 4 = false := u_not (sq3 hσ 0 1 3 4 true rfl h013 h034)
                let h347 : σ 3 4 7 = true := u_not (cp3 hσ hno 1 3 4 6 7 true rfl h134 h167)
                match h023 : σ 0 2 3 with
                | true =>
                  let h234 : σ 2 3 4 = false := u_not (sq3 hσ 0 2 3 4 true rfl h023 h034)
                  let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 6 false rfl h h234 h346)
                  let h235 : σ 2 3 5 = false := u_not (cp0 hσ hno 0 1 2 3 5 true rfl h012 h123)
                  let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
                  let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
                  let h357 : σ 3 5 7 = true := u_not (cp2 hσ hno 2 3 4 5 7 false rfl h235 h247)
                  let h457 : σ 4 5 7 = false := u_not (cp1 hσ hno 2 3 4 5 7 true rfl h237 h245)
                  let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                  let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 7 8 true rfl h h357 h578)
                  let h257 : σ 2 5 7 = false := u_not (fun h => cp1 hσ hno 2 3 5 7 8 true rfl h238 h h578)
                  let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
                  cp3 hσ hno 1 2 5 6 7 true rfl h125 h167 h257
                | false =>
                  let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 0 2 3 4 6 false rfl h023 h h346)
                  let h235 : σ 2 3 5 = true := u_not (fun h => cp0 hσ hno 0 2 3 5 6 false rfl h023 h h356)
                  let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 2 3 4 5 7 true rfl h234 h345)
                  let h257 : σ 2 5 7 = true := u_not (fun h => cp3 hσ hno 2 3 4 5 7 false rfl h234 h h347)
                  let h478 : σ 4 7 8 = false := u_not (cp0 hσ hno 2 3 4 7 8 true rfl h234 h347)
                  let h145 : σ 1 4 5 = true := u_not (fun h => cp3 hσ hno 1 4 5 6 7 true rfl h h167 h457)
                  let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
                  let h025 : σ 0 2 5 = false := u_not (fun h => cp0 hσ hno 0 2 5 7 8 true rfl h h257 h578)
                  let h014 : σ 0 1 4 = false := u_not (fun h => cp2 hσ hno 0 1 2 4 5 true rfl h h025 h145)
                  let h357 : σ 3 5 7 = false := u_not (fun h => cp0 hσ hno 2 3 5 7 8 true rfl h235 h h578)
                  let h135 : σ 1 3 5 = false := u_not (cp2 hσ hno 0 1 2 3 5 true rfl h013 h025)
                  let h147 : σ 1 4 7 = true := u_not (fun h => cp0 hσ hno 0 1 4 7 8 false rfl h014 h h478)
                  cp2 hσ hno 1 3 4 5 7 false rfl h135 h147 h357
              | false =>
                let h023 : σ 0 2 3 = false := u_not (sq0 hσ 0 1 2 3 true rfl h012 h013)
                let h134 : σ 1 3 4 = true := u_not (fun h => cp0 hσ hno 0 1 3 4 6 false rfl h013 h h346)
                let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 0 2 3 4 6 false rfl h023 h h346)
                let h125 : σ 1 2 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h h134 h345)
                let h257 : σ 2 5 7 = false := u_not (cp0 hσ hno 0 1 2 5 7 true rfl h012 h125)
                let h258 : σ 2 5 8 = false := u_not (cp0 hσ hno 0 1 2 5 8 true rfl h012 h125)
                let h347 : σ 3 4 7 = false := u_not (cp3 hσ hno 2 3 4 5 7 false rfl h234 h257)
                let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 2 4 5 7 8 true rfl h247 h258)
                cp0 hσ hno 0 3 4 7 8 false rfl h034 h347 h478
            | false =>
              let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 0 1 2 3 6 false rfl h012 h h236)
              let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 0 1 2 4 6 false rfl h012 h h246)
              let h268 : σ 2 6 8 = true := u_not (cp0 hσ hno 0 1 2 6 8 false rfl h012 h126)
              let h234 : σ 2 3 4 = false := u_not (fun h => cp0 hσ hno 1 2 3 4 5 true rfl h123 h h345)
              let h135 : σ 1 3 5 = true := u_not (fun h => cp2 hσ hno 1 2 3 4 5 true rfl h124 h h245)
              let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 1 2 4 5 7 true rfl h124 h245)
              let h023 : σ 0 2 3 = true := u_not (fun h => cp0 hσ hno 0 2 3 4 6 false rfl h h234 h346)
              let h347 : σ 3 4 7 = true := u_not (cp3 hσ hno 2 3 4 6 7 true rfl h234 h267)
              let h578 : σ 5 7 8 = true := u_not (cp2 hσ hno 4 5 6 7 8 false rfl h457 h468)
              let h357 : σ 3 5 7 = false := u_not (fun h => cp0 hσ hno 1 3 5 7 8 true rfl h135 h h578)
              let h235 : σ 2 3 5 = true := u_not (fun h => cp3 hσ hno 2 3 5 6 7 true rfl h h267 h357)
              let h015 : σ 0 1 5 = true := u_not (fun h => cp1 hσ hno 0 1 2 3 5 true rfl h h023 h235)
              let h358 : σ 3 5 8 = false := u_not (cp0 hσ hno 0 2 3 5 8 true rfl h023 h235)
              let h157 : σ 1 5 7 = false := u_not (fun h => cp0 hσ hno 0 1 5 7 8 true rfl h015 h h578)
              let h478 : σ 4 7 8 = false := u_not (cp2 hσ hno 3 4 5 7 8 true rfl h347 h358)
              let h247 : σ 2 4 7 = false := u_not (cp3 hσ hno 1 2 4 5 7 false rfl h124 h157)
              cp2 hσ hno 2 4 6 7 8 false rfl h247 h268 h478
          | false =>
            let h024 : σ 0 2 4 = true := u_not (fun h => cp0 hσ hno 0 2 4 5 6 false rfl h h245 h456)
            let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 6 false rfl h h245 h456)
            let h457 : σ 4 5 7 = true := u_not (cp3 hσ hno 2 4 5 6 7 true rfl h245 h267)
            let h012 : σ 0 1 2 = false := u_not (fun h => cp3 hσ hno 0 1 2 3 4 false rfl h h034 h124)
            let h134 : σ 1 3 4 = false := u_not (fun h => cp0 hσ hno 1 3 4 5 7 true rfl h h345 h457)
            let h578 : σ 5 7 8 = false := u_not (cp0 hσ hno 3 4 5 7 8 true rfl h345 h457)
            let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 6 false rfl h012 h h256)
            let h268 : σ 2 6 8 = true := u_not (cp0 hσ hno 0 1 2 6 8 false rfl h012 h126)
            let h013 : σ 0 1 3 = true := u_not (fun h => cp2 hσ hno 0 1 2 3 4 false rfl h h024 h134)
            let h257 : σ 2 5 7 = true := u_not (fun h => cp2 hσ hno 2 5 6 7 8 false rfl h h268 h578)
            let h137 : σ 1 3 7 = true := u_not (fun h => cp2 hσ hno 1 2 3 5 7 true rfl h125 h h257)
            let h458 : σ 4 5 8 = true := u_not (cp3 hσ hno 2 4 5 6 8 true rfl h245 h268)
            let h378 : σ 3 7 8 = false := u_not (cp0 hσ hno 0 1 3 7 8 true rfl h013 h137)
            cp3 hσ hno 3 4 5 7 8 false rfl h345 h378 h458
      | false =>
        let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 0 1 6 7 8 false rfl h016 h167)
        let h578 : σ 5 7 8 = true := u_not (fun h => sq1 hσ 5 6 7 8 true rfl h568 h h678)
        let h458 : σ 4 5 8 = true := u_not (fun h => cp1 hσ hno 4 5 6 7 8 true rfl h h467 h678)
        let h012 : σ 0 1 2 = true := u_not (fun h => hsym h h678)
        let h457 : σ 4 5 7 = false := u_not (fun h => cp0 hσ hno 3 4 5 7 8 true rfl h345 h h578)
        let h234 : σ 2 3 4 = false := u_not (fun h => cp0 hσ hno 2 3 4 5 8 true rfl h h345 h458)
        let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
        let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 7 false rfl h124 h h457)
        let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 6 false rfl h h234 h346)
        let h238 : σ 2 3 8 = true := u_not (fun h => cp1 hσ hno 2 3 4 5 8 true rfl h h245 h458)
        cp0 hσ hno 0 1 2 3 8 true rfl h012 h123 h238

private lemma refute_normalized {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ) (hno : ¬ HasConv5 σ)
    (h345 : σ 3 4 5 = true)
    (hsym : σ 0 1 2 = false → σ 6 7 8 = true → False) : False :=
  match h034 : σ 0 3 4 with
  | true =>
    let h035 : σ 0 3 5 = true := u_not (fun h => sq2 hσ 0 3 4 5 true rfl h034 h h345)
    let h015 : σ 0 1 5 = true := u_not (fun h => cp1 hσ hno 0 1 3 4 5 true rfl h h034 h345)
    let h025 : σ 0 2 5 = true := u_not (fun h => cp1 hσ hno 0 2 3 4 5 true rfl h h034 h345)
    let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 0 3 4 5 6 true rfl h034 h345)
    let h457 : σ 4 5 7 = false := u_not (cp0 hσ hno 0 3 4 5 7 true rfl h034 h345)
    let h458 : σ 4 5 8 = false := u_not (cp0 hσ hno 0 3 4 5 8 true rfl h034 h345)
    match h156 : σ 1 5 6 with
    | true =>
      let h145 : σ 1 4 5 = true := u_not (fun h => sq3 hσ 1 4 5 6 false rfl h h156 h456)
      let h026 : σ 0 2 6 = true := u_not (fun h => cp2 hσ hno 0 1 2 5 6 true rfl h015 h h156)
      let h036 : σ 0 3 6 = true := u_not (fun h => cp2 hσ hno 0 1 3 5 6 true rfl h015 h h156)
      let h567 : σ 5 6 7 = false := u_not (cp0 hσ hno 0 1 5 6 7 true rfl h015 h156)
      let h568 : σ 5 6 8 = false := u_not (cp0 hσ hno 0 1 5 6 8 true rfl h015 h156)
      let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 2 4 5 6 7 false rfl h h456 h567)
      let h678 : σ 6 7 8 = true := u_not (cp0 hσ hno 4 5 6 7 8 false rfl h456 h567)
      let h478 : σ 4 7 8 = false := u_not (fun h => cp3 hσ hno 4 5 6 7 8 true rfl h456 h h568)
      let h267 : σ 2 6 7 = false := u_not (fun h => cp0 hσ hno 0 2 6 7 8 true rfl h026 h h678)
      let h367 : σ 3 6 7 = false := u_not (fun h => cp0 hσ hno 0 3 6 7 8 true rfl h036 h h678)
      let h012 : σ 0 1 2 = true := u_not (fun h => hsym h h678)
      let h124 : σ 1 2 4 = false := u_not (fun h => cp0 hσ hno 0 1 2 4 5 true rfl h012 h h245)
      let h247 : σ 2 4 7 = true := u_not (fun h => cp0 hσ hno 1 2 4 7 8 false rfl h124 h h478)
      let h236 : σ 2 3 6 = true := u_not (fun h => cp2 hσ hno 2 3 4 6 7 false rfl h h247 h367)
      let h256 : σ 2 5 6 = true := u_not (fun h => cp1 hσ hno 2 4 5 6 7 false rfl h247 h h567)
      let h123 : σ 1 2 3 = false := u_not (fun h => cp0 hσ hno 0 1 2 3 6 true rfl h012 h h236)
      let h125 : σ 1 2 5 = false := u_not (fun h => cp0 hσ hno 0 1 2 5 6 true rfl h012 h h256)
      let h235 : σ 2 3 5 = true := u_not (cp3 hσ hno 1 2 3 4 5 true rfl h123 h145)
      let h134 : σ 1 3 4 = false := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h125 h h345)
      let h347 : σ 3 4 7 = true := u_not (fun h => cp0 hσ hno 1 3 4 7 8 false rfl h134 h h478)
      let h234 : σ 2 3 4 = false := u_not (fun h => cp3 hσ hno 2 3 4 6 7 false rfl h h267 h347)
      let h356 : σ 3 5 6 = true := u_not (fun h => cp1 hσ hno 3 4 5 6 7 false rfl h347 h h567)
      let h024 : σ 0 2 4 = true := u_not (fun h => sq1 hσ 0 2 3 4 false rfl h h034 h234)
      let h023 : σ 0 2 3 = true := u_not (fun h => sq2 hσ 0 2 3 4 false rfl h h024 h234)
      cp0 hσ hno 0 2 3 5 6 true rfl h023 h235 h356
    | false =>
      refute_1 hσ hno hsym h015 h025 h034 h035 h156 h345 h456 h457 h458
  | false =>
    match h346 : σ 3 4 6 with
    | true =>
      match h347 : σ 3 4 7 with
      | true =>
        match h134 : σ 1 3 4 with
        | true =>
          let h014 : σ 0 1 4 = false := u_not (fun h => sq1 hσ 0 1 3 4 true rfl h h034 h134)
          let h013 : σ 0 1 3 = false := u_not (fun h => sq2 hσ 0 1 3 4 true rfl h h014 h134)
          let h135 : σ 1 3 5 = true := u_not (fun h => sq2 hσ 1 3 4 5 true rfl h134 h h345)
          let h125 : σ 1 2 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h h134 h345)
          let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 1 3 4 5 6 true rfl h134 h345)
          let h156 : σ 1 5 6 = true := u_not (fun h => cp3 hσ hno 1 3 4 5 6 false rfl h134 h h346)
          let h467 : σ 4 6 7 = false := u_not (cp0 hσ hno 1 3 4 6 7 true rfl h134 h346)
          match h012 : σ 0 1 2 with
          | true =>
            let h123 : σ 1 2 3 = false := u_not (sq2 hσ 0 1 2 3 true rfl h012 h013)
            let h256 : σ 2 5 6 = false := u_not (cp0 hσ hno 0 1 2 5 6 true rfl h012 h125)
            let h234 : σ 2 3 4 = true := u_not (sq3 hσ 1 2 3 4 false rfl h123 h134)
            cp3 hσ hno 2 3 4 5 6 false rfl h234 h256 h346
          | false =>
            let h678 : σ 6 7 8 = false := u_not (hsym h012)
            let h046 : σ 0 4 6 = true := u_not (fun h => cp0 hσ hno 0 4 6 7 8 false rfl h h467 h678)
            let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h h467 h678)
            let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
            let h015 : σ 0 1 5 = false := u_not (fun h => cp0 hσ hno 0 1 5 6 7 true rfl h h156 h567)
            let h256 : σ 2 5 6 = false := u_not (fun h => cp0 hσ hno 1 2 5 6 7 true rfl h125 h h567)
            let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 1 3 5 6 7 true rfl h135 h h567)
            let h234 : σ 2 3 4 = false := u_not (fun h => cp3 hσ hno 2 3 4 5 6 false rfl h h256 h346)
            let h235 : σ 2 3 5 = true := u_not (fun h => cp2 hσ hno 2 3 4 5 6 false rfl h h246 h356)
            let h124 : σ 1 2 4 = true := u_not (fun h => sq1 hσ 1 2 3 4 false rfl h h134 h234)
            let h123 : σ 1 2 3 = true := u_not (fun h => sq2 hσ 1 2 3 4 false rfl h h124 h234)
            let h023 : σ 0 2 3 = false := u_not (fun h => cp1 hσ hno 0 1 2 3 5 true rfl h015 h h235)
            let h236 : σ 2 3 6 = true := u_not (cp3 hσ hno 0 2 3 4 6 true rfl h023 h046)
            let h348 : σ 3 4 8 = true := u_not (cp0 hσ hno 0 2 3 4 8 false rfl h023 h234)
            let h367 : σ 3 6 7 = false := u_not (cp0 hσ hno 1 2 3 6 7 true rfl h123 h236)
            cp1 hσ hno 3 4 6 7 8 false rfl h348 h367 h678
        | false =>
          match h348 : σ 3 4 8 with
          | true =>
            match h234 : σ 2 3 4 with
            | true =>
              refute_2 hσ hno hsym h234 h345 h346 h347 h348
            | false =>
              match h367 : σ 3 6 7 with
              | true =>
                match h236 : σ 2 3 6 with
                | true =>
                  refute_3 hσ hno h234 h236 h345 h346 h348 h367
                | false =>
                  match h136 : σ 1 3 6 with
                  | true =>
                    refute_4 hσ hno h134 h136 h236 h345 h346 h348 h367
                  | false =>
                    match h368 : σ 3 6 8 with
                    | true =>
                      match h036 : σ 0 3 6 with
                      | true =>
                        refute_5 hσ hno h034 h036 h134 h136 h236 h345 h346 h348 h367 h368
                      | false =>
                        match h356 : σ 3 5 6 with
                        | true =>
                          refute_6 hσ hno hsym h034 h036 h134 h136 h234 h236 h345 h346 h356
                        | false =>
                          refute_7 hσ hno hsym h034 h036 h134 h136 h234 h236 h345 h346 h348 h356 h367
                    | false =>
                      let h268 : σ 2 6 8 = false := u_not (fun h => sq3 hσ 2 3 6 8 false rfl h236 h h368)
                      let h468 : σ 4 6 8 = false := u_not (sq1 hσ 3 4 6 8 true rfl h348 h368)
                      let h678 : σ 6 7 8 = false := u_not (sq2 hσ 3 6 7 8 true rfl h367 h368)
                      let h013 : σ 0 1 3 = true := u_not (fun h => cp0 hσ hno 0 1 3 6 8 false rfl h h136 h368)
                      let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 6 8 false rfl h h236 h368)
                      let h248 : σ 2 4 8 = false := u_not (fun h => cp2 hσ hno 2 3 4 6 8 false rfl h236 h h368)
                      let h258 : σ 2 5 8 = false := u_not (fun h => cp2 hσ hno 2 3 5 6 8 false rfl h236 h h368)
                      let h458 : σ 4 5 8 = false := u_not (cp3 hσ hno 3 4 5 6 8 false rfl h345 h368)
                      match h012 : σ 0 1 2 with
                      | true =>
                        let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
                        let h235 : σ 2 3 5 = false := u_not (cp0 hσ hno 0 1 2 3 5 true rfl h012 h123)
                        let h237 : σ 2 3 7 = false := u_not (cp0 hσ hno 0 1 2 3 7 true rfl h012 h123)
                        let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 8 false rfl h124 h h458)
                        let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 8 false rfl h124 h h468)
                        let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 2 3 4 5 6 false rfl h235 h246)
                        let h467 : σ 4 6 7 = false := u_not (cp1 hσ hno 2 3 4 6 7 true rfl h237 h246)
                        let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
                        let h146 : σ 1 4 6 = true := u_not (fun h => cp0 hσ hno 1 4 6 7 8 false rfl h h467 h678)
                        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 4 5 6 7 8 false rfl h456 h h678)
                        let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 7 true rfl h h356 h567)
                        let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 7 true rfl h237 h h567)
                        let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
                        cp2 hσ hno 1 2 4 5 6 false rfl h125 h146 h256
                      | false =>
                        let h124 : σ 1 2 4 = true := u_not (fun h => cp0 hσ hno 0 1 2 4 8 false rfl h012 h h248)
                        let h125 : σ 1 2 5 = true := u_not (fun h => cp0 hσ hno 0 1 2 5 8 false rfl h012 h h258)
                        let h126 : σ 1 2 6 = true := u_not (fun h => cp0 hσ hno 0 1 2 6 8 false rfl h012 h h268)
                        let h246 : σ 2 4 6 = false := u_not (cp2 hσ hno 1 2 3 4 6 true rfl h124 h136)
                        let h256 : σ 2 5 6 = false := u_not (cp2 hσ hno 1 2 3 5 6 true rfl h125 h136)
                        let h467 : σ 4 6 7 = true := u_not (fun h => cp0 hσ hno 2 4 6 7 8 false rfl h246 h h678)
                        let h567 : σ 5 6 7 = true := u_not (fun h => cp0 hσ hno 2 5 6 7 8 false rfl h256 h h678)
                        let h357 : σ 3 5 7 = true := u_not (fun h => cp2 hσ hno 3 4 5 6 7 true rfl h346 h h467)
                        let h456 : σ 4 5 6 = false := u_not (fun h => cp0 hσ hno 3 4 5 6 7 true rfl h345 h h567)
                        let h135 : σ 1 3 5 = false := u_not (fun h => cp0 hσ hno 0 1 3 5 7 true rfl h013 h h357)
                        let h245 : σ 2 4 5 = false := u_not (cp2 hσ hno 1 2 3 4 5 true rfl h124 h135)
                        let h356 : σ 3 5 6 = true := u_not (cp1 hσ hno 1 2 3 5 6 false rfl h126 h135)
                        let h568 : σ 5 6 8 = true := u_not (cp0 hσ hno 2 4 5 6 8 false rfl h245 h456)
                        sq3 hσ 3 5 6 8 true rfl h356 h368 h568
              | false =>
                refute_8 hσ hno hsym h034 h234 h345 h347 h348 h367
          | false =>
            refute_9 hσ hno hsym h034 h134 h345 h346 h347 h348
      | false =>
        let h357 : σ 3 5 7 = false := u_not (sq0 hσ 3 4 5 7 true rfl h345 h347)
        let h457 : σ 4 5 7 = false := u_not (sq2 hσ 3 4 5 7 true rfl h345 h347)
        let h467 : σ 4 6 7 = false := u_not (sq2 hσ 3 4 6 7 true rfl h346 h347)
        let h478 : σ 4 7 8 = true := u_not (cp0 hσ hno 0 3 4 7 8 false rfl h034 h347)
        let h678 : σ 6 7 8 = true := u_not (sq3 hσ 4 6 7 8 false rfl h467 h478)
        let h012 : σ 0 1 2 = true := u_not (fun h => hsym h h678)
        let h124 : σ 1 2 4 = false := u_not (cp3 hσ hno 0 1 2 3 4 false rfl h012 h034)
        let h245 : σ 2 4 5 = true := u_not (fun h => cp0 hσ hno 1 2 4 5 7 false rfl h124 h h457)
        let h246 : σ 2 4 6 = true := u_not (fun h => cp0 hσ hno 1 2 4 6 7 false rfl h124 h h467)
        match h013 : σ 0 1 3 with
        | true =>
          match h023 : σ 0 2 3 with
          | true =>
            let h234 : σ 2 3 4 = false := u_not (sq3 hσ 0 2 3 4 true rfl h023 h034)
            let h123 : σ 1 2 3 = true := u_not (fun h => cp0 hσ hno 1 2 3 4 7 false rfl h h234 h347)
            let h235 : σ 2 3 5 = false := u_not (cp0 hσ hno 0 1 2 3 5 true rfl h012 h123)
            let h236 : σ 2 3 6 = false := u_not (cp0 hσ hno 0 1 2 3 6 true rfl h012 h123)
            let h238 : σ 2 3 8 = false := u_not (cp0 hσ hno 0 1 2 3 8 true rfl h012 h123)
            let h356 : σ 3 5 6 = true := u_not (cp2 hσ hno 2 3 4 5 6 false rfl h235 h246)
            let h456 : σ 4 5 6 = false := u_not (cp1 hσ hno 2 3 4 5 6 true rfl h236 h245)
            let h567 : σ 5 6 7 = false := u_not (sq2 hσ 3 5 6 7 true rfl h356 h357)
            let h568 : σ 5 6 8 = true := u_not (cp3 hσ hno 4 5 6 7 8 true rfl h456 h478)
            let h035 : σ 0 3 5 = false := u_not (fun h => cp0 hσ hno 0 3 5 6 8 true rfl h h356 h568)
            let h256 : σ 2 5 6 = false := u_not (fun h => cp1 hσ hno 2 3 5 6 8 true rfl h238 h h568)
            let h125 : σ 1 2 5 = false := u_not (cp3 hσ hno 0 1 2 3 5 false rfl h012 h035)
            cp0 hσ hno 1 2 5 6 7 false rfl h125 h256 h567
          | false =>
            let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 0 2 3 4 7 false rfl h023 h h347)
            let h235 : σ 2 3 5 = true := u_not (fun h => cp0 hσ hno 0 2 3 5 7 false rfl h023 h h357)
            let h456 : σ 4 5 6 = false := u_not (cp0 hσ hno 2 3 4 5 6 true rfl h234 h345)
            let h256 : σ 2 5 6 = true := u_not (fun h => cp3 hσ hno 2 3 4 5 6 false rfl h234 h h346)
            let h568 : σ 5 6 8 = true := u_not (cp3 hσ hno 4 5 6 7 8 true rfl h456 h478)
            let h025 : σ 0 2 5 = false := u_not (fun h => cp0 hσ hno 0 2 5 6 8 true rfl h h256 h568)
            let h567 : σ 5 6 7 = false := u_not (fun h => cp0 hσ hno 2 5 6 7 8 true rfl h256 h h678)
            let h356 : σ 3 5 6 = false := u_not (fun h => cp0 hσ hno 2 3 5 6 8 true rfl h235 h h568)
            let h135 : σ 1 3 5 = false := u_not (cp2 hσ hno 0 1 2 3 5 true rfl h013 h025)
            cp0 hσ hno 1 3 5 6 7 false rfl h135 h356 h567
        | false =>
          let h023 : σ 0 2 3 = false := u_not (sq0 hσ 0 1 2 3 true rfl h012 h013)
          let h134 : σ 1 3 4 = true := u_not (fun h => cp0 hσ hno 0 1 3 4 7 false rfl h013 h h347)
          let h234 : σ 2 3 4 = true := u_not (fun h => cp0 hσ hno 0 2 3 4 7 false rfl h023 h h347)
          let h125 : σ 1 2 5 = true := u_not (fun h => cp1 hσ hno 1 2 3 4 5 true rfl h h134 h345)
          let h256 : σ 2 5 6 = true := u_not (fun h => cp3 hσ hno 2 3 4 5 6 false rfl h234 h h346)
          cp0 hσ hno 0 1 2 5 6 true rfl h012 h125 h256
    | false =>
      refute_10 hσ hno hsym h034 h345 h346

private def rev9 (i : Fin 9) : Fin 9 := ⟨8 - i.val, by omega⟩

private lemma rev9_rev9 (i : Fin 9) : rev9 (rev9 i) = i := by
  ext; dsimp [rev9]; omega

private lemma rev9_inj : Function.Injective rev9 := fun i j h => by
  have := congrArg rev9 h
  rwa [rev9_rev9, rev9_rev9] at this

private lemma rev9_lt_iff {a b : Fin 9} : rev9 b < rev9 a ↔ a < b := by
  simp only [Fin.lt_def, rev9]; omega

private lemma quadSig_rev {x0 x1 x2 x3 : Bool} (h : QuadSig x0 x1 x2 x3) :
    QuadSig x3 x2 x1 x0 := by
  revert x0 x1 x2 x3; decide

private lemma quadSig_not {x0 x1 x2 x3 : Bool} (h : QuadSig x0 x1 x2 x3) :
    QuadSig (!x0) (!x1) (!x2) (!x3) := by
  revert x0 x1 x2 x3; decide

private lemma isSig_rev {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ) :
    IsSig (fun a b c => σ (rev9 c) (rev9 b) (rev9 a)) := by
  intro a b c d hab hbc hcd
  exact quadSig_rev (hσ (rev9 d) (rev9 c) (rev9 b) (rev9 a)
    (rev9_lt_iff.mpr hcd) (rev9_lt_iff.mpr hbc) (rev9_lt_iff.mpr hab))

private lemma hasConv5_of_rev {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (h : HasConv5 (fun a b c => σ (rev9 c) (rev9 b) (rev9 a))) : HasConv5 σ := by
  obtain ⟨S, hcard, hconv⟩ := h
  refine ⟨S.image rev9, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ rev9_inj, hcard]
  · intro a ha b hb c hc d hd hab hbc hcd
    obtain ⟨d', hd', rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨c', hc', rfl⟩ := Finset.mem_image.mp hb
    obtain ⟨b', hb', rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨a', ha', rfl⟩ := Finset.mem_image.mp hd
    have h1 := hconv a' ha' b' hb' c' hc' d' hd'
      (rev9_lt_iff.mp hcd) (rev9_lt_iff.mp hbc) (rev9_lt_iff.mp hab)
    exact ⟨h1.2.symm, h1.1.symm⟩

private lemma isSig_not {σ : Fin 9 → Fin 9 → Fin 9 → Bool} (hσ : IsSig σ) :
    IsSig (fun a b c => !(σ a b c)) := by
  intro a b c d hab hbc hcd
  exact quadSig_not (hσ a b c d hab hbc hcd)

private lemma hasConv5_of_not {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (h : HasConv5 (fun a b c => !(σ a b c))) : HasConv5 σ := by
  obtain ⟨S, hcard, hconv⟩ := h
  refine ⟨S, hcard, ?_⟩
  intro a ha b hb c hc d hd hab hbc hcd
  obtain ⟨h1, h2⟩ := hconv a ha b hb c hc d hd hab hbc hcd
  exact ⟨Bool.not_inj h1, Bool.not_inj h2⟩

private lemma hasConv5_of_345_true {σ : Fin 9 → Fin 9 → Fin 9 → Bool}
    (hσ : IsSig σ) (h345 : σ 3 4 5 = true) : HasConv5 σ := by
  by_contra hno
  by_cases h0 : σ 0 1 2 = false ∧ σ 6 7 8 = true
  · let σr : Fin 9 → Fin 9 → Fin 9 → Bool := fun a b c => σ (rev9 c) (rev9 b) (rev9 a)
    have hσr : IsSig σr := isSig_rev hσ
    have hnor : ¬ HasConv5 σr := fun h => hno (hasConv5_of_rev h)
    have h345r : σr 3 4 5 = true := by simpa [σr, rev9] using h345
    have h012r : σr 0 1 2 = true := by simpa [σr, rev9] using h0.2
    have hsymr : σr 0 1 2 = false → σr 6 7 8 = true → False := by
      intro hf _; rw [h012r] at hf; exact Bool.noConfusion hf
    exact refute_normalized hσr hnor h345r hsymr
  · have hsym : σ 0 1 2 = false → σ 6 7 8 = true → False := fun h1 h2 => h0 ⟨h1, h2⟩
    exact refute_normalized hσ hno h345 hsym

private lemma signotope_nine_has_five :
    ∀ σ : Fin 9 → Fin 9 → Fin 9 → Bool, IsSig σ → HasConv5 σ := by
  intro σ hσ
  cases h345 : σ 3 4 5 with
  | true => exact hasConv5_of_345_true hσ h345
  | false =>
    apply hasConv5_of_not
    exact hasConv5_of_345_true (isSig_not hσ) (by simp [h345])

private def detZ (Q : Fin 9 → ℤ × ℤ) (i j k : Fin 9) : ℤ :=
  ((Q j).1 - (Q i).1) * ((Q k).2 - (Q j).2) -
    ((Q j).2 - (Q i).2) * ((Q k).1 - (Q j).1)

private lemma syzygy_abd_of_abc_acd_int (p₀ p₁ p₂ p₃ : ℤ × ℤ) :
    (p₂.1 - p₀.1) * ((p₁.1 - p₀.1) * (p₃.2 - p₁.2) - (p₁.2 - p₀.2) * (p₃.1 - p₁.1)) =
      (p₃.1 - p₀.1) * ((p₁.1 - p₀.1) * (p₂.2 - p₁.2) - (p₁.2 - p₀.2) * (p₂.1 - p₁.1)) +
      (p₁.1 - p₀.1) * ((p₂.1 - p₀.1) * (p₃.2 - p₂.2) - (p₂.2 - p₀.2) * (p₃.1 - p₂.1)) := by
  ring

private lemma syzygy_acd_of_abd_bcd_int (p₀ p₁ p₂ p₃ : ℤ × ℤ) :
    (p₃.1 - p₁.1) * ((p₂.1 - p₀.1) * (p₃.2 - p₂.2) - (p₂.2 - p₀.2) * (p₃.1 - p₂.1)) =
      (p₃.1 - p₂.1) * ((p₁.1 - p₀.1) * (p₃.2 - p₁.2) - (p₁.2 - p₀.2) * (p₃.1 - p₁.1)) +
      (p₃.1 - p₀.1) * ((p₂.1 - p₁.1) * (p₃.2 - p₂.2) - (p₂.2 - p₁.2) * (p₃.1 - p₂.1)) := by
  ring

private lemma syzygy_abd_of_abc_bcd_int (p₀ p₁ p₂ p₃ : ℤ × ℤ) :
    (p₂.1 - p₁.1) * ((p₁.1 - p₀.1) * (p₃.2 - p₁.2) - (p₁.2 - p₀.2) * (p₃.1 - p₁.1)) =
      (p₃.1 - p₁.1) * ((p₁.1 - p₀.1) * (p₂.2 - p₁.2) - (p₁.2 - p₀.2) * (p₂.1 - p₁.1)) +
      (p₁.1 - p₀.1) * ((p₂.1 - p₁.1) * (p₃.2 - p₂.2) - (p₂.2 - p₁.2) * (p₃.1 - p₂.1)) := by
  ring

private lemma sign_between_int {α β γ u v w : ℤ}
    (hα : 0 < α) (hβ : 0 < β) (hγ : 0 < γ)
    (hlin : γ * v = α * u + β * w) (heq : decide (0 < u) = decide (0 < w)) :
    decide (0 < v) = decide (0 < u) := by
  by_cases hu : 0 < u
  · have hw : 0 < w := of_decide_eq_true (heq.symm.trans (decide_eq_true hu))
    have hpos : 0 < γ * v := by
      rw [hlin]
      exact add_pos (mul_pos hα hu) (mul_pos hβ hw)
    have hv : 0 < v := pos_of_mul_pos_right hpos hγ.le
    rw [decide_eq_true hv, decide_eq_true hu]
  · have hw : ¬ 0 < w := of_decide_eq_false (heq.symm.trans (decide_eq_false hu))
    have hnonpos : γ * v ≤ 0 := by
      rw [hlin]
      exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos hα.le (le_of_not_gt hu))
        (mul_nonpos_of_nonneg_of_nonpos hβ.le (le_of_not_gt hw))
    have hv : ¬ 0 < v := fun hpos => (mul_pos hγ hpos).not_ge hnonpos
    rw [decide_eq_false hv, decide_eq_false hu]

private lemma isSig_of_ordered_int (Q : Fin 9 → ℤ × ℤ)
    (hmono : StrictMono (fun i => (Q i).1)) :
    IsSig (fun i j k => decide (0 < detZ Q i j k)) := by
  intro a b c d hab hbc hcd
  have hxab : (Q a).1 < (Q b).1 := hmono hab
  have hxbc : (Q b).1 < (Q c).1 := hmono hbc
  have hxcd : (Q c).1 < (Q d).1 := hmono hcd
  have hxac : (Q a).1 < (Q c).1 := hxab.trans hxbc
  have hxbd : (Q b).1 < (Q d).1 := hxbc.trans hxcd
  have hxad : (Q a).1 < (Q d).1 := hxab.trans hxbd
  refine ⟨?_, ?_, ?_⟩
  · exact sign_between_int (sub_pos.mpr hxad) (sub_pos.mpr hxab) (sub_pos.mpr hxac)
      (syzygy_abd_of_abc_acd_int (Q a) (Q b) (Q c) (Q d))
  · exact sign_between_int (sub_pos.mpr hxcd) (sub_pos.mpr hxad) (sub_pos.mpr hxbd)
      (syzygy_acd_of_abd_bcd_int (Q a) (Q b) (Q c) (Q d))
  · exact sign_between_int (sub_pos.mpr hxbd) (sub_pos.mpr hxab) (sub_pos.mpr hxbc)
      (syzygy_abd_of_abc_bcd_int (Q a) (Q b) (Q c) (Q d))

private lemma main_proof : OMA.R_Erdos107_erdos_107_R2_H2_R2.H1 := by
  intro Q hmono _hnz
  let σ : Fin 9 → Fin 9 → Fin 9 → Bool := fun i j k => decide (0 < detZ Q i j k)
  obtain ⟨S, hcard, hfour⟩ := signotope_nine_has_five σ (isSig_of_ordered_int Q hmono)
  refine ⟨S, hcard, ?_⟩
  intro b hb
  rintro ⟨⟨p, hp, q, hq, hpb, hbq, hneg⟩, ⟨u, hu, v, hv, hub, hbv, hpos⟩⟩
  have hpbq : σ p b q = false := decide_eq_false (not_lt_of_gt hneg)
  have hubv : σ u b v = true := decide_eq_true hpos
  have hubq : σ u b q = false := by
    rcases lt_trichotomy p u with hpu | rfl | hup
    · exact (hfour p hp u hu b hb q hq hpu hub hbq).2.symm.trans hpbq
    · exact hpbq
    · exact (hfour u hu p hp b hb q hq hup hpb hbq).2.trans hpbq
  have hcontr : σ u b v = false := by
    rcases lt_trichotomy q v with hqv | rfl | hvq
    · exact (hfour u hu b hb q hq v hv hub hbq hqv).1.symm.trans hubq
    · exact hubq
    · exact (hfour u hu b hb v hv q hq hub hbv hvq).1.trans hubq
  exact Bool.noConfusion (hubv.symm.trans hcontr)

end OMA.Erdos107_R2_H2_R2_H1_Proof

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R2_H2_R2.H1 :=
  OMA.Erdos107_R2_H2_R2_H1_Proof.main_proof
