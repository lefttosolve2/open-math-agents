import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (5137 original clauses, 1332
learned clauses, 41570 unit-propagation hints, max 95 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `joined 4 4 ∨ joined 5 3`.
Uses pure zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`,
zero `sorry`, standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1

private abbrev C := Fin 16 → Fin 16 → Fin 16 → Bool

private def Packet (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a b d ∧ fn a b d = fn a c d) ∨
    (fn a b c = fn a b d ∧ fn a c d = fn b c d) ∨
    (fn a b d = fn a c d ∧ fn a c d = fn b c d)

private def Mono (fn : C) : Prop :=
  ∀ a b c d : Fin 16, a < b → b < c → c < d →
    (fn a b c = fn a c d → fn a b d = fn a b c) ∧
    (fn a b d = fn b c d → fn a c d = fn a b d) ∧
    (fn a b c = fn b c d → fn a b d = fn a b c)

private def MonoSet (fn : C) (t : Bool) (n : Nat) : Prop :=
  ∃ S : Finset (Fin 16), S.card = n ∧
    ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c → fn a b c = t

private def ChainSet (fn : C) (S : Finset (Fin 16)) (t : Bool) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, a < b → b < c →
    (∀ x ∈ S, a < x → x < c → x = b) → fn a b c = t

private def JoinedSet (fn : C) (n m : Nat) : Prop :=
  ∃ lo hi : Fin 16, ∃ A B : Finset (Fin 16),
    lo < hi ∧ lo ∈ A ∧ lo ∈ B ∧ hi ∈ A ∧ hi ∈ B ∧
    (∀ x ∈ A ∪ B, lo ≤ x ∧ x ≤ hi) ∧
    ChainSet fn A false ∧ ChainSet fn B true ∧ A.card = n ∧ B.card = m

private def CupCap6 (fn : C) : Prop :=
  (∃ a b c d e, a < b ∧ b < c ∧ c < d ∧ d < e ∧
    fn a b c = true ∧ fn b c d = true ∧ fn c d e = true) ∨
  (∃ a b c d e f, a < b ∧ b < c ∧ c < d ∧ d < e ∧ e < f ∧
    fn a b c = false ∧ fn b c d = false ∧ fn c d e = false ∧ fn d e f = false) ∨
  (∃ a b x y u v, a < x ∧ x < y ∧ y < b ∧ a < u ∧ u < v ∧ v < b ∧
    fn a x y = true ∧ fn x y b = true ∧ fn a u v = false ∧ fn u v b = false) ∨
  (∃ a b x u v w, a < x ∧ x < b ∧ a < u ∧ u < v ∧ v < w ∧ w < b ∧
    fn a x b = true ∧ fn a u v = false ∧ fn u v w = false ∧ fn v w b = false)

private lemma mono_of_packet {fn : C} (hp : Packet fn) : Mono fn := by
  intro a b c d hab hbc hcd
  rcases hp a b c d hab hbc hcd with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨fun _ => h1.symm, fun _ => by rw [h2], fun _ => h1.symm⟩
  · exact ⟨fun _ => h1.symm, fun e => h2.trans e.symm, fun _ => h1.symm⟩
  · exact ⟨fun e => h1.trans e.symm, fun _ => h1.symm, fun e => (h1.trans h2).trans e.symm⟩

private lemma mono5_of_chain {fn : C} (hm : Mono fn) {t : Bool} {a b c d e : Fin 16}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e)
    (h1 : fn a b c = t) (h2 : fn b c d = t) (h3 : fn c d e = t) : MonoSet fn t 5 := by
  have h_abd : fn a b d = t := by have := (hm a b c d hab hbc hcd).2.2 (h1.trans h2.symm); rw [h1] at this; exact this
  have h_acd : fn a c d = t := by have := (hm a b c d hab hbc hcd).2.1 (h_abd.trans h2.symm); rw [h_abd] at this; exact this
  have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
  have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
  have h_abe : fn a b e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.2 (h_abd.trans h_bde.symm); rw [h_abd] at this; exact this
  have h_ade : fn a d e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.1 (h_abe.trans h_bde.symm); rw [h_abe] at this; exact this
  have h_ace : fn a c e = t := by have := (hm a c d e (lt_trans hab hbc) hcd hde).2.2 (h_acd.trans h3.symm); rw [h_acd] at this; exact this
  refine ⟨{a, b, c, d, e}, ?_, ?_⟩
  · have hne : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e :=
      ⟨ne_of_lt hab, ne_of_lt (lt_trans hab hbc), ne_of_lt (lt_trans (lt_trans hab hbc) hcd),
       ne_of_lt (lt_trans (lt_trans (lt_trans hab hbc) hcd) hde),
       ne_of_lt hbc, ne_of_lt (lt_trans hbc hcd), ne_of_lt (lt_trans (lt_trans hbc hcd) hde),
       ne_of_lt hcd, ne_of_lt (lt_trans hcd hde), ne_of_lt hde⟩
    simp [Finset.card_insert_of_notMem, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1,
      hne.2.2.2.2.1, hne.2.2.2.2.2.1, hne.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.1,
      hne.2.2.2.2.2.2.2.2.1, hne.2.2.2.2.2.2.2.2.2]
  · intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;>
    rcases hy with rfl | rfl | rfl | rfl | rfl <;>
    rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h_abd | exact h_acd | exact h_bce | exact h_bde | exact h_abe | exact h_ade | exact h_ace | omega

private lemma mono6_of_chain {fn : C} (hm : Mono fn) {t : Bool} {a b c d e f : Fin 16}
    (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (h1 : fn a b c = t) (h2 : fn b c d = t) (h3 : fn c d e = t) (h4 : fn d e f = t) : MonoSet fn t 6 := by
  have h5a := mono5_of_chain hm hab hbc hcd hde h1 h2 h3
  have h5b := mono5_of_chain hm hbc hcd hde hef h2 h3 h4
  have get5a : ∀ x ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ y ∈ ({a, b, c, d, e} : Finset (Fin 16)), ∀ z ∈ ({a, b, c, d, e} : Finset (Fin 16)), x < y → y < z → fn x y z = t := by
    have h_abd : fn a b d = t := by have := (hm a b c d hab hbc hcd).2.2 (h1.trans h2.symm); rw [h1] at this; exact this
    have h_acd : fn a c d = t := by have := (hm a b c d hab hbc hcd).2.1 (h_abd.trans h2.symm); rw [h_abd] at this; exact this
    have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
    have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
    have h_abe : fn a b e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.2 (h_abd.trans h_bde.symm); rw [h_abd] at this; exact this
    have h_ade : fn a d e = t := by have := (hm a b d e hab (lt_trans hbc hcd) hde).2.1 (h_abe.trans h_bde.symm); rw [h_abe] at this; exact this
    have h_ace : fn a c e = t := by have := (hm a c d e (lt_trans hab hbc) hcd hde).2.2 (h_acd.trans h3.symm); rw [h_acd] at this; exact this
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h1 | exact h2 | exact h3 | exact h_abd | exact h_acd | exact h_bce | exact h_bde | exact h_abe | exact h_ade | exact h_ace | omega
  have get5b : ∀ x ∈ ({b, c, d, e, f} : Finset (Fin 16)), ∀ y ∈ ({b, c, d, e, f} : Finset (Fin 16)), ∀ z ∈ ({b, c, d, e, f} : Finset (Fin 16)), x < y → y < z → fn x y z = t := by
    have h_bce : fn b c e = t := by have := (hm b c d e hbc hcd hde).2.2 (h2.trans h3.symm); rw [h2] at this; exact this
    have h_bde : fn b d e = t := by have := (hm b c d e hbc hcd hde).2.1 (h_bce.trans h3.symm); rw [h_bce] at this; exact this
    have h_cdf : fn c d f = t := by have := (hm c d e f hcd hde hef).2.2 (h3.trans h4.symm); rw [h3] at this; exact this
    have h_cef : fn c e f = t := by have := (hm c d e f hcd hde hef).2.1 (h_cdf.trans h4.symm); rw [h_cdf] at this; exact this
    have h_bcf : fn b c f = t := by have := (hm b c e f hbc (lt_trans hcd hde) hef).2.2 (h_bce.trans h_cef.symm); rw [h_bce] at this; exact this
    have h_bef : fn b e f = t := by have := (hm b c e f hbc (lt_trans hcd hde) hef).2.1 (h_bcf.trans h_cef.symm); rw [h_bcf] at this; exact this
    have h_bdf : fn b d f = t := by have := (hm b d e f (lt_trans hbc hcd) hde hef).2.2 (h_bde.trans h4.symm); rw [h_bde] at this; exact this
    intro x hx y hy z hz hxy hyz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl <;>
    first | exact h2 | exact h3 | exact h4 | exact h_bce | exact h_bde | exact h_cdf | exact h_cef | exact h_bcf | exact h_bef | exact h_bdf | omega
  have h_bcf : fn b c f = t := get5b b (by simp) c (by simp) f (by simp) hbc (lt_trans (lt_trans hcd hde) hef)
  have h_abf : fn a b f = t := by have := (hm a b c f hab hbc (lt_trans (lt_trans hcd hde) hef)).2.2 (h1.trans h_bcf.symm); rw [h1] at this; exact this
  have h_acf : fn a c f = t := by have := (hm a b c f hab hbc (lt_trans (lt_trans hcd hde) hef)).2.1 (h_abf.trans h_bcf.symm); rw [h_abf] at this; exact this
  have h_cdf : fn c d f = t := get5b c (by simp) d (by simp) f (by simp) hcd (lt_trans hde hef)
  have h_adf : fn a d f = t := by have := (hm a c d f (lt_trans hab hbc) hcd (lt_trans hde hef)).2.1 (h_acf.trans h_cdf.symm); rw [h_acf] at this; exact this
  have h_aef : fn a e f = t := by have := (hm a d e f (lt_trans (lt_trans hab hbc) hcd) hde hef).2.1 (h_adf.trans h4.symm); rw [h_adf] at this; exact this
  refine ⟨{a, b, c, d, e, f}, ?_, ?_⟩
  · have hca : a ∉ ({b, c, d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcb : b ∉ ({c, d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcc : c ∉ ({d, e, f} : Finset (Fin 16)) := by simp; omega
    have hcd' : d ∉ ({e, f} : Finset (Fin 16)) := by simp; omega
    have hce : e ≠ f := ne_of_lt hef
    simp [Finset.card_insert_of_notMem, hca, hcb, hcc, hcd', hce]
  · intro x hx y hy z hz hxy hyz
    have hle_f : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≤ f := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hge_a : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), a ≤ u := by
      intro u hu; simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
    have hmem5a : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≠ f → u ∈ ({a, b, c, d, e} : Finset (Fin 16)) := by
      intro u hu huf; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
      · exact absurd rfl huf
    have hmem5b : ∀ u ∈ ({a, b, c, d, e, f} : Finset (Fin 16)), u ≠ a → u ∈ ({b, c, d, e, f} : Finset (Fin 16)) := by
      intro u hu hua; simp only [Finset.mem_insert, Finset.mem_singleton] at hu ⊢
      rcases hu with rfl | h
      · exact absurd rfl hua
      · exact h
    by_cases hzf : z = f
    · by_cases hxa : x = a
      · rw [hxa, hzf]
        simp only [Finset.mem_insert, Finset.mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl | rfl | rfl
        · omega
        · exact h_abf
        · exact h_acf
        · exact h_adf
        · exact h_aef
        · omega
      · have hya : y ≠ a := by have := hge_a x hx; omega
        have hza : z ≠ a := by have := hge_a x hx; omega
        exact get5b x (hmem5b x hx hxa) y (hmem5b y hy hya) z (hmem5b z hz hza) hxy hyz
    · have hxf : x ≠ f := by have := hle_f z hz; omega
      have hyf : y ≠ f := by have := hle_f z hz; omega
      exact get5a x (hmem5a x hx hxf) y (hmem5a y hy hyf) z (hmem5a z hz hzf) hxy hyz

private lemma chain4_of_triples {fn : C} {t : Bool} {a u v b : Fin 16}
    (hau : a < u) (huv : u < v) (hvb : v < b)
    (h1 : fn a u v = t) (h2 : fn u v b = t) : ChainSet fn {a, u, v, b} t := by
  intro x hx y hy z hz hxy hyz hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | omega
    | (have := hcon u (by simp) hau (lt_trans huv hvb); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) hvb; omega)

private lemma chain5_of_triples {fn : C} {t : Bool} {a u v w b : Fin 16}
    (hau : a < u) (huv : u < v) (hvw : v < w) (hwb : w < b)
    (h1 : fn a u v = t) (h2 : fn u v w = t) (h3 : fn v w b = t) : ChainSet fn {a, u, v, w, b} t := by
  intro x hx y hy z hz hxy hyz hcon
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy hz
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl | rfl <;> rcases hz with rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact h1
    | exact h2
    | exact h3
    | omega
    | (have := hcon u (by simp) hau (lt_trans huv (lt_trans hvw hwb)); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) (lt_trans hvw hwb); omega)
    | (have := hcon u (by simp) hau (lt_trans huv hvw); omega)
    | (have := hcon v (by simp) (lt_trans hau huv) hvw; omega)
    | (have := hcon v (by simp) huv (lt_trans hvw hwb); omega)
    | (have := hcon w (by simp) (lt_trans huv hvw) hwb; omega)

private lemma chain3_of_triple {fn : C} {t : Bool} {a x b : Fin 16}
    (hax : a < x) (hxb : x < b) (h1 : fn a x b = t) : ChainSet fn {a, x, b} t := by
  intro p hp q hq r hr hpq hqr _
  simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq hr
  rcases hp with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
  first | exact h1 | omega

private lemma not_cupCap6_of_hyps {fn : C} (hm : Mono fn)
    (hm5 : ¬ MonoSet fn true 5) (hm6 : ¬ MonoSet fn false 6)
    (hj : ¬ (JoinedSet fn 4 4 ∨ JoinedSet fn 5 3)) : ¬ CupCap6 fn := by
  intro hc
  rcases hc with ⟨a, b, c, d, e, hab, hbc, hcd, hde, h1, h2, h3⟩
    | ⟨a, b, c, d, e, f, hab, hbc, hcd, hde, hef, h1, h2, h3, h4⟩
    | ⟨a, b, x, y, u, v, hax, hxy, hyb, hau, huv, hvb, h1, h2, h3, h4⟩
    | ⟨a, b, x, u, v, w, hax, hxb, hau, huv, hvw, hwb, h1, h2, h3, h4⟩
  · exact hm5 (mono5_of_chain hm hab hbc hcd hde h1 h2 h3)
  · exact hm6 (mono6_of_chain hm hab hbc hcd hde hef h1 h2 h3 h4)
  · apply hj; left
    refine ⟨a, b, {a, u, v, b}, {a, x, y, b}, lt_trans hax (lt_trans hxy hyb), by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
    · exact chain4_of_triples hau huv hvb h3 h4
    · exact chain4_of_triples hax hxy hyb h1 h2
    · have h1' : a ∉ ({u, v, b} : Finset (Fin 16)) := by simp; omega
      have h2' : u ∉ ({v, b} : Finset (Fin 16)) := by simp; omega
      have h3' : v ≠ b := ne_of_lt hvb
      simp [Finset.card_insert_of_notMem, h1', h2', h3']
    · have h1' : a ∉ ({x, y, b} : Finset (Fin 16)) := by simp; omega
      have h2' : x ∉ ({y, b} : Finset (Fin 16)) := by simp; omega
      have h3' : y ≠ b := ne_of_lt hyb
      simp [Finset.card_insert_of_notMem, h1', h2', h3']
  · apply hj; right
    refine ⟨a, b, {a, u, v, w, b}, {a, x, b}, lt_trans hax hxb, by simp, by simp, by simp, by simp, ?_, ?_, ?_, ?_, ?_⟩
    · intro z hz; simp at hz; rcases hz with rfl | rfl | rfl | rfl | rfl | rfl <;> constructor <;> omega
    · exact chain5_of_triples hau huv hvw hwb h2 h3 h4
    · exact chain3_of_triple hax hxb h1
    · have h1' : a ∉ ({u, v, w, b} : Finset (Fin 16)) := by simp; omega
      have h2' : u ∉ ({v, w, b} : Finset (Fin 16)) := by simp; omega
      have h3' : v ∉ ({w, b} : Finset (Fin 16)) := by simp; omega
      have h4' : w ≠ b := ne_of_lt hwb
      simp [Finset.card_insert_of_notMem, h1', h2', h3', h4']
    · have h1' : a ∉ ({x, b} : Finset (Fin 16)) := by simp; omega
      have h2' : x ≠ b := ne_of_lt hxb
      simp [Finset.card_insert_of_notMem, h1', h2']

private inductive H
  | A | B | D | E | F | G | I | J | K | L | M | O | Q | R | S | T

private def H.toFin : H → Fin 16
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private def H.toNat : H → Nat
  | .A => 0 | .B => 1 | .D => 2 | .E => 3 | .F => 4 | .G => 5 | .I => 6 | .J => 7
  | .K => 8 | .L => 9 | .M => 10 | .O => 11 | .Q => 12 | .R => 13 | .S => 14 | .T => 15

private lemma H.toFin_val (x : H) : x.toFin.val = x.toNat := by cases x <;> rfl

private def H.ltb (x y : H) : Bool := decide (x.toNat < y.toNat)

private lemma H.lt_of_ltb {x y : H} (h : x.ltb y = true) : x.toFin < y.toFin := by
  change x.toFin.val < y.toFin.val
  rw [H.toFin_val, H.toFin_val]
  exact of_decide_eq_true h

private def H.succ : H → H × Bool
  | .A => (.B, false) | .B => (.D, false) | .D => (.E, false) | .E => (.F, false)
  | .F => (.G, false) | .G => (.I, false) | .I => (.J, false) | .J => (.K, false)
  | .K => (.L, false) | .L => (.M, false) | .M => (.O, false) | .O => (.Q, false)
  | .Q => (.R, false) | .R => (.S, false) | .S => (.T, false) | .T => (.A, true)

private inductive Cid
  | k (x y z : H)

private def cidSucc : Cid → Cid
  | .k x y z =>
      match z.succ with
      | (z', false) => .k x y z'
      | (z', true) =>
          match y.succ with
          | (y', false) => .k x y' z'
          | (y', true) => .k x.succ.1 y' z'

private inductive Lit
  | P (x y z : H)
  | N (x y z : H)

private def evalLit (fn : C) : Lit → Prop
  | .P x y z => fn x.toFin y.toFin z.toFin = true
  | .N x y z => fn x.toFin y.toFin z.toFin = false

private def negLit : Lit → Lit
  | .P x y z => .N x y z
  | .N x y z => .P x y z

private lemma evalLit_negLit (fn : C) (l : Lit) : evalLit fn (negLit l) ↔ ¬ evalLit fn l := by
  cases l <;> simp [evalLit, negLit]

private def EvalCl (fn : C) (cl : List Lit) : Prop :=
  ∃ l ∈ cl, evalLit fn l

private structure V16 (α : Type) where
  xa : α
  xb : α
  xc : α
  xd : α
  xe : α
  xf : α
  xg : α
  xh : α
  xi : α
  xj : α
  xk : α
  xl : α
  xm : α
  xn : α
  xo : α
  xp : α

private def v16Const (v : α) : V16 α := ⟨v,v,v,v,v,v,v,v,v,v,v,v,v,v,v,v⟩

private def v16Get (t : V16 α) : H → α
  | .A => t.xa | .B => t.xb | .D => t.xc | .E => t.xd
  | .F => t.xe | .G => t.xf | .I => t.xg | .J => t.xh
  | .K => t.xi | .L => t.xj | .M => t.xk | .O => t.xl
  | .Q => t.xm | .R => t.xn | .S => t.xo | .T => t.xp

private def v16Set (t : V16 α) (k : H) (v : α) : V16 α :=
  match k with
  | .A => { t with xa := v } | .B => { t with xb := v } | .D => { t with xc := v } | .E => { t with xd := v }
  | .F => { t with xe := v } | .G => { t with xf := v } | .I => { t with xg := v } | .J => { t with xh := v }
  | .K => { t with xi := v } | .L => { t with xj := v } | .M => { t with xk := v } | .O => { t with xl := v }
  | .Q => { t with xm := v } | .R => { t with xn := v } | .S => { t with xo := v } | .T => { t with xp := v }

private lemma v16Get_const (v : α) (k : H) : v16Get (v16Const v) k = v := by cases k <;> rfl

private lemma v16All_set {α : Type} {P : H → α → Prop} {t : V16 α} {k : H} {v : α}
    (ht : ∀ j, P j (v16Get t j)) (hv : P k v) : ∀ j, P j (v16Get (v16Set t k v) j) := by
  intro j
  cases k <;> cases j <;> first | exact hv | exact ht _

private inductive T1 (β : Type) | e | n (v : V16 β)
private inductive T2 (β : Type) | e | n (v : V16 (T1 β))
private inductive T3 (β : Type) | e | n (v : V16 (T2 β))

private def t1Get (d : β) : T1 β → H → β
  | .e, _ => d
  | .n v, k => v16Get v k

private def t2Get (d : β) : T2 β → H → H → β
  | .e, _, _ => d
  | .n v, j, k => t1Get d (v16Get v j) k

private def t3Get (d : β) : T3 β → H → H → H → β
  | .e, _, _, _ => d
  | .n v, i, j, k => t2Get d (v16Get v i) j k

private def t1Set (d : β) (t : T1 β) (k : H) (f : β → β) : T1 β :=
  match t with
  | .e => .n (v16Set (v16Const d) k (f d))
  | .n v => .n (v16Set v k (f (v16Get v k)))

private def t2Set (d : β) (t : T2 β) (j k : H) (f : β → β) : T2 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) j (t1Set d .e k f))
  | .n v => .n (v16Set v j (t1Set d (v16Get v j) k f))

private def t3Set (d : β) (t : T3 β) (i j k : H) (f : β → β) : T3 β :=
  match t with
  | .e => .n (v16Set (v16Const .e) i (t2Set d .e j k f))
  | .n v => .n (v16Set v i (t2Set d (v16Get v i) j k f))

private lemma t1Set_pres {β : Type} {d : β} {P : H → β → Prop}
    (hd : ∀ k, P k d) {t : T1 β} (ht : ∀ k, P k (t1Get d t k))
    {k : H} {f : β → β} (hf : P k (f (t1Get d t k))) :
    ∀ k', P k' (t1Get d (t1Set d t k f) k') := by
  cases t with
  | e => exact v16All_set (fun j => by rw [v16Get_const]; exact hd j) hf
  | n v => exact v16All_set ht hf

private lemma t2Set_pres {β : Type} {d : β} {P : H → H → β → Prop}
    (hd : ∀ j k, P j k d) {t : T2 β} (ht : ∀ j k, P j k (t2Get d t j k))
    {j k : H} {f : β → β} (hf : P j k (f (t2Get d t j k))) :
    ∀ j' k', P j' k' (t2Get d (t2Set d t j k f) j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      (fun j' k' => by rw [v16Get_const]; exact hd j' k')
      (t1Set_pres (t := .e) (hd j) (fun k' => hd j k') hf)
  | n v =>
    exact v16All_set (P := fun j' t1 => ∀ k', P j' k' (t1Get d t1 k'))
      ht (t1Set_pres (hd j) (ht j) hf)

private lemma t3Set_pres {β : Type} {d : β} {P : H → H → H → β → Prop}
    (hd : ∀ i j k, P i j k d) {t : T3 β} (ht : ∀ i j k, P i j k (t3Get d t i j k))
    {i j k : H} {f : β → β} (hf : P i j k (f (t3Get d t i j k))) :
    ∀ i' j' k', P i' j' k' (t3Get d (t3Set d t i j k f) i' j' k') := by
  cases t with
  | e =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      (fun i' j' k' => by rw [v16Get_const]; exact hd i' j' k')
      (t2Set_pres (t := .e) (hd i) (fun j' k' => hd i j' k') hf)
  | n v =>
    exact v16All_set (P := fun i' t2 => ∀ j' k', P i' j' k' (t2Get d t2 j' k'))
      ht (t2Set_pres (hd i) (ht i) hf)

private inductive Val | u | t | f | b

private def valOk (v : Bool) : Val → Prop
  | .u => True
  | .t => v = true
  | .f => v = false
  | .b => False

private def valSetT : Val → Val
  | .u => .t | .t => .t | _ => .b

private def valSetF : Val → Val
  | .u => .f | .f => .f | _ => .b

private def isFalseT : Val → Bool
  | .f => true | .b => true | _ => false

private def isFalseF : Val → Bool
  | .t => true | .b => true | _ => false

private abbrev BT := T3 Val

private def BTValid (fn : C) (bt : BT) : Prop :=
  ∀ i j k, valOk (fn i.toFin j.toFin k.toFin) (t3Get .u bt i j k)

private lemma btValid_e (fn : C) : BTValid fn .e := fun _ _ _ => trivial

private def hasFalse (bt : BT) : Lit → Bool
  | .P i j k => isFalseT (t3Get .u bt i j k)
  | .N i j k => isFalseF (t3Get .u bt i j k)

private def setLit (bt : BT) : Lit → BT
  | .P i j k => t3Set .u bt i j k valSetT
  | .N i j k => t3Set .u bt i j k valSetF

private lemma hasFalse_sound {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hf : hasFalse bt l = true) : ¬ evalLit fn l := by
  cases l with
  | P i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseT] at hf
    | t => simp [hg, isFalseT] at hf
    | f => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok
  | N i j k =>
    have hok := hv i j k
    unfold hasFalse at hf
    cases hg : t3Get .u bt i j k with
    | u => simp [hg, isFalseF] at hf
    | f => simp [hg, isFalseF] at hf
    | t => simp [hg, valOk] at hok; simp [evalLit, hok]
    | b => simp [hg, valOk] at hok

private lemma btValid_setLit {fn : C} {bt : BT} {l : Lit}
    (hv : BTValid fn bt) (hl : evalLit fn l) : BTValid fn (setLit bt l) := by
  cases l with
  | P i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetT] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)
  | N i j k =>
    apply t3Set_pres (fun _ _ _ => trivial) hv
    have hok := hv i j k
    cases hg : t3Get .u bt i j k <;> simp [hg, valOk, valSetF] at hok ⊢ <;> first | exact hl | (rw [hl] at hok; exact Bool.noConfusion hok)

private abbrev CT := T3 (Option (List Lit))

private def CTValid (fn : C) (ct : CT) : Prop :=
  ∀ i j k, match t3Get none ct i j k with | none => True | some cl => EvalCl fn cl

private lemma ctValid_e (fn : C) : CTValid fn .e := fun _ _ _ => trivial

private def ctGet (ct : CT) : Cid → Option (List Lit)
  | .k x y z => t3Get none ct x y z

private def ctSet (ct : CT) : Cid → List Lit → CT
  | .k x y z, cl => t3Set none ct x y z (fun _ => some cl)

private lemma ctValid_set {fn : C} {ct : CT} {c : Cid} {cl : List Lit}
    (hct : CTValid fn ct) (hev : EvalCl fn cl) : CTValid fn (ctSet ct c cl) := by
  cases c with
  | k x y z =>
    exact t3Set_pres (d := (none : Option (List Lit)))
      (P := fun _ _ _ o => match o with | none => True | some c' => EvalCl fn c')
      (fun _ _ _ => trivial) hct hev

private inductive ScanRes | conf | unit (u : Lit) | open2

private def scanAux (bt : BT) : List Lit → Option Lit → ScanRes
  | [], none => .conf
  | [], some u => .unit u
  | l :: ls, cur =>
      match hasFalse bt l with
      | true => scanAux bt ls cur
      | false =>
          match cur with
          | none => scanAux bt ls (some l)
          | some _ => .open2

private lemma scanAux_some_ne_conf (bt : BT) : ∀ ls u, scanAux bt ls (some u) ≠ .conf
  | [], _ => by simp [scanAux]
  | l :: ls, u => by
    unfold scanAux
    cases hasFalse bt l
    · simp
    · exact scanAux_some_ne_conf bt ls u

private lemma scanAux_conf {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls, scanAux bt ls none = .conf → ∀ l ∈ ls, ¬ evalLit fn l
  | [], _, _, hl => absurd hl List.not_mem_nil
  | l :: ls, hsc, x, hx => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp only [hf] at hsc; exact absurd hsc (scanAux_some_ne_conf bt ls l)
    | true =>
      simp only [hf] at hsc
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact scanAux_conf hv ls hsc x hxs

private lemma scanAux_unit_some {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u0 u, scanAux bt ls (some u0) = .unit u → u = u0 ∧ ∀ l ∈ ls, ¬ evalLit fn l
  | [], u0, u, hsc => by simp [scanAux] at hsc; exact ⟨hsc.symm, fun _ hl => absurd hl List.not_mem_nil⟩
  | l :: ls, u0, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | false => simp [hf] at hsc
    | true =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls u0 u hsc
      refine ⟨heq, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs

private lemma scanAux_unit_none {fn : C} {bt : BT} (hv : BTValid fn bt) :
    ∀ ls u, scanAux bt ls none = .unit u → u ∈ ls ∧ ∀ l ∈ ls, l ≠ u → ¬ evalLit fn l
  | [], u, hsc => by simp [scanAux] at hsc
  | l :: ls, u, hsc => by
    unfold scanAux at hsc
    cases hf : hasFalse bt l with
    | true =>
      simp only [hf] at hsc
      obtain ⟨hu, hrest⟩ := scanAux_unit_none hv ls u hsc
      refine ⟨List.Mem.tail _ hu, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact hasFalse_sound hv hf
      · exact hrest x hxs hne
    | false =>
      simp only [hf] at hsc
      obtain ⟨heq, hrest⟩ := scanAux_unit_some hv ls l u hsc
      subst heq
      refine ⟨List.Mem.head _, fun x hx hne => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hxs
      · exact absurd rfl hne
      · exact hrest x hxs

private def checkHints (ct : CT) : BT → List Cid → Bool
  | _, [] => false
  | bt, hid :: rest =>
      match ctGet ct hid with
      | none => false
      | some cl =>
          match scanAux bt cl none with
          | .conf => true
          | .unit u => checkHints ct (setLit bt u) rest
          | .open2 => false

private lemma checkHints_sound {fn : C} {ct : CT} (hct : CTValid fn ct) :
    ∀ hints bt, BTValid fn bt → checkHints ct bt hints = true → False
  | [], _, _, hc => by simp [checkHints] at hc
  | hid :: rest, bt, hv, hc => by
    unfold checkHints at hc
    cases hget : ctGet ct hid with
    | none => simp [hget] at hc
    | some cl =>
      simp only [hget] at hc
      have hev : EvalCl fn cl := by cases hid with | k x y z => have := hct x y z; dsimp [ctGet] at hget; rwa [hget] at this
      obtain ⟨w, hwmem, hwev⟩ := hev
      cases hsc : scanAux bt cl none with
      | conf => exact scanAux_conf hv cl hsc w hwmem hwev
      | unit u =>
        simp only [hsc] at hc
        obtain ⟨_, hrest⟩ := scanAux_unit_none hv cl u hsc
        have huev : evalLit fn u := by
          by_cases hwu : w = u
          · rwa [← hwu]
          · exact absurd hwev (hrest w hwmem hwu)
        exact checkHints_sound hct rest (setLit bt u) (btValid_setLit hv huev) hc
      | open2 => simp [hsc] at hc

private def assumeNeg : BT → List Lit → BT
  | bt, [] => bt
  | bt, l :: ls => assumeNeg (setLit bt (negLit l)) ls

private lemma assumeNeg_sound {fn : C} :
    ∀ ls bt, BTValid fn bt → (∀ l ∈ ls, ¬ evalLit fn l) → BTValid fn (assumeNeg bt ls)
  | [], _, hv, _ => hv
  | l :: ls, bt, hv, hne =>
    assumeNeg_sound ls (setLit bt (negLit l))
      (btValid_setLit hv ((evalLit_negLit fn l).mpr (hne l (List.Mem.head _))))
      (fun x hx => hne x (List.Mem.tail _ hx))

private def checkStep (ct : CT) (cl : List Lit) (hints : List Cid) : Bool :=
  checkHints ct (assumeNeg .e cl) hints

private lemma checkStep_sound {fn : C} {ct : CT} (hct : CTValid fn ct)
    {cl : List Lit} {hints : List Cid} (hc : checkStep ct cl hints = true) : EvalCl fn cl := by
  by_contra hne
  have hneg : ∀ l ∈ cl, ¬ evalLit fn l := fun l hl he => hne ⟨l, hl, he⟩
  exact checkHints_sound hct hints (assumeNeg .e cl) (assumeNeg_sound cl .e (btValid_e fn) hneg) hc

private inductive OrigSpec
  | m1F (a b c d : H) | m1T (a b c d : H)
  | m2F (a b c d : H) | m2T (a b c d : H)
  | m3F (a b c d : H) | m3T (a b c d : H)
  | k5 (a b c d e : H) | k6 (a b c d e f : H)
  | j44 (a b x y u v : H) | j35 (a b x u v w : H)

private def specClause : OrigSpec → Option (List Lit)
  | .m1F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P a c d, .N a b d] else none
  | .m1T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N a c d, .P a b d] else none
  | .m2F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b d, .P b c d, .N a c d] else none
  | .m2T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b d, .N b c d, .P a c d] else none
  | .m3F a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.P a b c, .P b c d, .N a b d] else none
  | .m3T a b c d => if a.ltb b && b.ltb c && c.ltb d then some [.N a b c, .N b c d, .P a b d] else none
  | .k5 a b c d e => if a.ltb b && b.ltb c && c.ltb d && d.ltb e then some [.N a b c, .N b c d, .N c d e] else none
  | .k6 a b c d e f => if a.ltb b && b.ltb c && c.ltb d && d.ltb e && e.ltb f then some [.P a b c, .P b c d, .P c d e, .P d e f] else none
  | .j44 a b x y u v => if a.ltb x && x.ltb y && y.ltb b && a.ltb u && u.ltb v && v.ltb b then some [.N a x y, .N x y b, .P a u v, .P u v b] else none
  | .j35 a b x u v w => if a.ltb x && x.ltb b && a.ltb u && u.ltb v && v.ltb w && w.ltb b then some [.N a x b, .P a u v, .P u v w, .P v w b] else none

private lemma specClause_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) {sp : OrigSpec} {cl : List Lit}
    (hs : specClause sp = some cl) : EvalCl fn cl := by
  cases sp with
  | m1F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m1T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).1 (h0.trans h2.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m2F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h2 : fn a.toFin c.toFin d.toFin = true := by cases hv : fn a.toFin c.toFin d.toFin; exact absurd ⟨.N a c d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m2T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin c.toFin d.toFin = false := by cases hv : fn a.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P a c d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.1 (h1.trans h3.symm)
      rw [h1, h2] at this; exact Bool.noConfusion this
    · cases hs
  | m3F a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h3 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h1 : fn a.toFin b.toFin d.toFin = true := by cases hv : fn a.toFin b.toFin d.toFin; exact absurd ⟨.N a b d, by simp, hv⟩ hne; rfl
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | m3T a b c d =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨hab, hbc⟩, hcd⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h0 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h3 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h1 : fn a.toFin b.toFin d.toFin = false := by cases hv : fn a.toFin b.toFin d.toFin; rfl; exact absurd ⟨.P a b d, by simp, hv⟩ hne
      have := (hm a.toFin b.toFin c.toFin d.toFin (H.lt_of_ltb hab) (H.lt_of_ltb hbc) (H.lt_of_ltb hcd)).2.2 (h0.trans h3.symm)
      rw [h0, h1] at this; exact Bool.noConfusion this
    · cases hs
  | k5 a b c d e =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = true := by cases hv : fn a.toFin b.toFin c.toFin; exact absurd ⟨.N a b c, by simp, hv⟩ hne; rfl
      have h2 : fn b.toFin c.toFin d.toFin = true := by cases hv : fn b.toFin c.toFin d.toFin; exact absurd ⟨.N b c d, by simp, hv⟩ hne; rfl
      have h3 : fn c.toFin d.toFin e.toFin = true := by cases hv : fn c.toFin d.toFin e.toFin; exact absurd ⟨.N c d e, by simp, hv⟩ hne; rfl
      exact hnc (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, h1, h2, h3⟩)
    · cases hs
  | k6 a b c d e f =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨hab, hbc⟩, hcd⟩, hde⟩, hef⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin b.toFin c.toFin = false := by cases hv : fn a.toFin b.toFin c.toFin; rfl; exact absurd ⟨.P a b c, by simp, hv⟩ hne
      have h2 : fn b.toFin c.toFin d.toFin = false := by cases hv : fn b.toFin c.toFin d.toFin; rfl; exact absurd ⟨.P b c d, by simp, hv⟩ hne
      have h3 : fn c.toFin d.toFin e.toFin = false := by cases hv : fn c.toFin d.toFin e.toFin; rfl; exact absurd ⟨.P c d e, by simp, hv⟩ hne
      have h4 : fn d.toFin e.toFin f.toFin = false := by cases hv : fn d.toFin e.toFin f.toFin; rfl; exact absurd ⟨.P d e f, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inl ⟨a.toFin, b.toFin, c.toFin, d.toFin, e.toFin, f.toFin, H.lt_of_ltb hab, H.lt_of_ltb hbc, H.lt_of_ltb hcd, H.lt_of_ltb hde, H.lt_of_ltb hef, h1, h2, h3, h4⟩))
    · cases hs
  | j44 a b x y u v =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxy⟩, hyb⟩, hau⟩, huv⟩, hvb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin y.toFin = true := by cases hv : fn a.toFin x.toFin y.toFin; exact absurd ⟨.N a x y, by simp, hv⟩ hne; rfl
      have h2 : fn x.toFin y.toFin b.toFin = true := by cases hv : fn x.toFin y.toFin b.toFin; exact absurd ⟨.N x y b, by simp, hv⟩ hne; rfl
      have h3 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h4 : fn u.toFin v.toFin b.toFin = false := by cases hv : fn u.toFin v.toFin b.toFin; rfl; exact absurd ⟨.P u v b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inl ⟨a.toFin, b.toFin, x.toFin, y.toFin, u.toFin, v.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxy, H.lt_of_ltb hyb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvb, h1, h2, h3, h4⟩)))
    · cases hs
  | j35 a b x u v w =>
    simp only [specClause, Bool.and_eq_true] at hs
    split at hs
    · rename_i hlt; obtain ⟨⟨⟨⟨⟨hax, hxb⟩, hau⟩, huv⟩, hvw⟩, hwb⟩ := hlt
      injection hs with hcl; subst hcl
      by_contra hne
      have h1 : fn a.toFin x.toFin b.toFin = true := by cases hv : fn a.toFin x.toFin b.toFin; exact absurd ⟨.N a x b, by simp, hv⟩ hne; rfl
      have h2 : fn a.toFin u.toFin v.toFin = false := by cases hv : fn a.toFin u.toFin v.toFin; rfl; exact absurd ⟨.P a u v, by simp, hv⟩ hne
      have h3 : fn u.toFin v.toFin w.toFin = false := by cases hv : fn u.toFin v.toFin w.toFin; rfl; exact absurd ⟨.P u v w, by simp, hv⟩ hne
      have h4 : fn v.toFin w.toFin b.toFin = false := by cases hv : fn v.toFin w.toFin b.toFin; rfl; exact absurd ⟨.P v w b, by simp, hv⟩ hne
      exact hnc (Or.inr (Or.inr (Or.inr ⟨a.toFin, b.toFin, x.toFin, u.toFin, v.toFin, w.toFin, H.lt_of_ltb hax, H.lt_of_ltb hxb, H.lt_of_ltb hau, H.lt_of_ltb huv, H.lt_of_ltb hvw, H.lt_of_ltb hwb, h1, h2, h3, h4⟩)))
    · cases hs

private def loadInit : CT → Cid → List (List Lit) → CT × Cid
  | ct, idx, [] => (ct, idx)
  | ct, idx, cl :: rest => loadInit (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadInit_sound {fn : C} :
    ∀ cls ct idx, CTValid fn ct → (∀ cl ∈ cls, EvalCl fn cl) → CTValid fn (loadInit ct idx cls).1
  | [], _, _, hct, _ => hct
  | cl :: rest, ct, idx, hct, hev =>
    loadInit_sound rest (ctSet ct idx cl) (cidSucc idx)
      (ctValid_set hct (hev cl (List.Mem.head _)))
      (fun c hc => hev c (List.Mem.tail _ hc))

private def loadSpecs : CT → Cid → List OrigSpec → Option (CT × Cid)
  | ct, idx, [] => some (ct, idx)
  | ct, idx, sp :: rest =>
      match specClause sp with
      | none => none
      | some cl => loadSpecs (ctSet ct idx cl) (cidSucc idx) rest

private lemma loadSpecs_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ sps ct idx ct' idx', CTValid fn ct → loadSpecs ct idx sps = some (ct', idx') → CTValid fn ct'
  | [], ct, idx, ct', idx', hct, hl => by simp [loadSpecs] at hl; obtain ⟨rfl, _⟩ := hl; exact hct
  | sp :: rest, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecs at hl
    cases hsp : specClause sp with
    | none => simp [hsp] at hl
    | some cl =>
      simp only [hsp] at hl
      exact loadSpecs_sound hm hnc rest _ _ ct' idx' (ctValid_set hct (specClause_sound hm hnc hsp)) hl

private inductive SpecTree
  | leaf (xs : List OrigSpec)
  | node (l r : SpecTree)

private def loadSpecTree (ct : CT) (idx : Cid) : SpecTree → Option (CT × Cid)
  | .leaf xs => loadSpecs ct idx xs
  | .node l r =>
      match loadSpecTree ct idx l with
      | none => none
      | some (ct', idx') => loadSpecTree ct' idx' r

private lemma loadSpecTree_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn) :
    ∀ tr ct idx ct' idx', CTValid fn ct → loadSpecTree ct idx tr = some (ct', idx') → CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', hct, hl => loadSpecs_sound hm hnc xs ct idx ct' idx' hct hl
  | .node l r, ct, idx, ct', idx', hct, hl => by
    unfold loadSpecTree at hl
    cases h1 : loadSpecTree ct idx l with
    | none => simp [h1] at hl
    | some p =>
      simp only [h1] at hl
      exact loadSpecTree_sound hm hnc r p.1 p.2 ct' idx' (loadSpecTree_sound hm hnc l ct idx p.1 p.2 hct h1) hl

private def runSteps : CT → Cid → List (List Lit × List Cid) → Option (CT × Cid × Bool)
  | ct, idx, [] => some (ct, idx, false)
  | ct, idx, (cl, hints) :: rest =>
      match checkStep ct cl hints with
      | false => none
      | true =>
          match cl with
          | [] => some (ct, idx, true)
          | _ :: _ => runSteps (ctSet ct idx cl) (cidSucc idx) rest

private lemma runSteps_sound {fn : C} :
    ∀ st ct idx ct' idx' done, CTValid fn ct →
      runSteps ct idx st = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | [], ct, idx, ct', idx', done, hct, hr => by
    simp [runSteps] at hr; obtain ⟨rfl, rfl, rfl⟩ := hr; exact hct
  | (cl, hints) :: rest, ct, idx, ct', idx', done, hct, hr => by
    unfold runSteps at hr
    cases hcs : checkStep ct cl hints with
    | false => simp [hcs] at hr
    | true =>
      simp only [hcs] at hr
      have hev := checkStep_sound hct hcs
      cases cl with
      | nil => obtain ⟨_, hm, _⟩ := hev; exact absurd hm List.not_mem_nil
      | cons l ls => exact runSteps_sound rest _ _ ct' idx' done (ctValid_set hct hev) hr

private inductive StepTree
  | leaf (xs : List (List Lit × List Cid))
  | node (l r : StepTree)

private def runStepTree (ct : CT) (idx : Cid) : StepTree → Option (CT × Cid × Bool)
  | .leaf xs => runSteps ct idx xs
  | .node l r =>
      match runStepTree ct idx l with
      | none => none
      | some (ct', idx', true) => some (ct', idx', true)
      | some (ct', idx', false) => runStepTree ct' idx' r

private lemma runStepTree_sound {fn : C} :
    ∀ tr ct idx ct' idx' done, CTValid fn ct →
      runStepTree ct idx tr = some (ct', idx', done) →
      if done then False else CTValid fn ct'
  | .leaf xs, ct, idx, ct', idx', done, hct, hr => runSteps_sound xs ct idx ct' idx' done hct hr
  | .node l r, ct, idx, ct', idx', done, hct, hr => by
    unfold runStepTree at hr
    cases h1 : runStepTree ct idx l with
    | none => simp [h1] at hr
    | some p =>
      rcases p with ⟨c1, i1, b1⟩
      simp only [h1] at hr
      have h1s := runStepTree_sound l ct idx c1 i1 b1 hct h1
      cases b1 with
      | true => exact False.elim h1s
      | false => exact runStepTree_sound r c1 i1 ct' idx' done h1s hr

private def checkProof (inits : List (List Lit)) (specs : SpecTree) (st : StepTree) : Bool :=
  let (ct1, i1) := loadInit .e (.k .A .A .A) inits
  match loadSpecTree ct1 i1 specs with
  | none => false
  | some (ct2, i2) =>
      match runStepTree ct2 i2 st with
      | some (_, _, true) => true
      | _ => false

private lemma checkProof_sound {fn : C} (hm : Mono fn) (hnc : ¬ CupCap6 fn)
    {inits : List (List Lit)} {specs : SpecTree} {st : StepTree}
    (hinit : ∀ cl ∈ inits, EvalCl fn cl) (hchk : checkProof inits specs st = true) : False := by
  unfold checkProof at hchk
  have hct1 := loadInit_sound inits .e (.k .A .A .A) (ctValid_e fn) hinit
  cases hs : loadSpecTree (loadInit .e (.k .A .A .A) inits).1 (loadInit .e (.k .A .A .A) inits).2 specs with
  | none => simp [hs] at hchk
  | some p2 =>
    simp only [hs] at hchk
    have hct2 := loadSpecTree_sound hm hnc specs _ _ p2.1 p2.2 hct1 hs
    cases hr : runStepTree p2.1 p2.2 st with
    | none => simp [hr] at hchk
    | some p3 =>
      rcases p3 with ⟨c3, i3, b3⟩
      simp only [hr] at hchk
      cases b3 with
      | false => simp at hchk
      | true => exact runStepTree_sound st p2.1 p2.2 c3 i3 true hct2 hr

open H Lit Cid

private abbrev a (y z : H) : Cid := .k .A y z
private abbrev b (y z : H) : Cid := .k .B y z
private abbrev c (y z : H) : Cid := .k .D y z
private abbrev d (y z : H) : Cid := .k .E y z
private abbrev e (y z : H) : Cid := .k .F y z
private abbrev f (y z : H) : Cid := .k .G y z
private abbrev g (y z : H) : Cid := .k .I y z
private abbrev h (y z : H) : Cid := .k .J y z
private abbrev i (y z : H) : Cid := .k .K y z
private abbrev j (y z : H) : Cid := .k .L y z
private abbrev l (y z : H) : Cid := .k .M y z
private abbrev m (y z : H) : Cid := .k .O y z
private abbrev n (y z : H) : Cid := .k .Q y z
private abbrev o (y z : H) : Cid := .k .R y z
private abbrev q (y z : H) : Cid := .k .S y z
private abbrev w (y z : H) : Cid := .k .T y z
private abbrev a0 : Cid := a A B
private abbrev a1 : Cid := a A A
private abbrev a2 : Cid := a A J
private abbrev a3 : Cid := a A I
private abbrev a4 : Cid := a A K
private abbrev a5 : Cid := a A G
private abbrev a6 : Cid := a A F
private abbrev a7 : Cid := e G T
private abbrev a8 : Cid := d B B
private abbrev a9 : Cid := d T T
private abbrev b0 : Cid := d I L
private abbrev b1 : Cid := e G M
private abbrev b2 : Cid := b T G
private abbrev b3 : Cid := e B K
private abbrev b4 : Cid := d I G
private abbrev b5 : Cid := d I K
private abbrev b6 : Cid := d B O
private abbrev b7 : Cid := b E A
private abbrev b8 : Cid := o B D
private abbrev b9 : Cid := b I O
private abbrev c0 : Cid := a A D
private abbrev c1 : Cid := b M O
private abbrev c2 : Cid := e M L
private abbrev c3 : Cid := d Q M
private abbrev c4 : Cid := e Q A
private abbrev c5 : Cid := b I M
private abbrev c6 : Cid := j T K
private abbrev c7 : Cid := b M Q
private abbrev c8 : Cid := c Q K
private abbrev c9 : Cid := d J R
private abbrev d0 : Cid := e G Q
private abbrev d1 : Cid := o D Q
private abbrev d2 : Cid := c M A
private abbrev d3 : Cid := b T F
private abbrev d4 : Cid := c L K
private abbrev d5 : Cid := c T A
private abbrev d6 : Cid := i F D
private abbrev d7 : Cid := e I I
private abbrev d8 : Cid := g R I
private abbrev d9 : Cid := l D I
private abbrev e0 : Cid := e L D
private abbrev e1 : Cid := c L O
private abbrev e2 : Cid := g R L
private abbrev e3 : Cid := d O F
private abbrev e4 : Cid := o Q Q
private abbrev e5 : Cid := e G O
private abbrev e6 : Cid := c I Q
private abbrev e7 : Cid := e O Q
private abbrev e8 : Cid := d D B
private abbrev e9 : Cid := e I L
private abbrev f0 : Cid := e I F
private abbrev f1 : Cid := c B D
private abbrev f2 : Cid := c O J
private abbrev f3 : Cid := b F R
private abbrev f4 : Cid := d O J
private abbrev f5 : Cid := g R K
private abbrev f6 : Cid := l J G
private abbrev f7 : Cid := a M Q
private abbrev f8 : Cid := c K A
private abbrev f9 : Cid := b T R
private abbrev g0 : Cid := l I D
private abbrev g1 : Cid := c O I
private abbrev g2 : Cid := g R J
private abbrev g3 : Cid := e O M
private abbrev g4 : Cid := d Q S
private abbrev g5 : Cid := d K E
private abbrev g6 : Cid := c K K
private abbrev g7 : Cid := d I R
private abbrev g8 : Cid := l J F
private abbrev g9 : Cid := d M B
private abbrev h0 : Cid := d I I
private abbrev h1 : Cid := m A O
private abbrev h2 : Cid := d S S
private abbrev h3 : Cid := m K S
private abbrev h4 : Cid := h D J
private abbrev h5 : Cid := b D T
private abbrev h6 : Cid := d I J
private abbrev h7 : Cid := d K S
private abbrev h8 : Cid := i M A
private abbrev h9 : Cid := l A M
private abbrev i0 : Cid := a Q M
private abbrev i1 : Cid := c L A
private abbrev i2 : Cid := g R Q
private abbrev i3 : Cid := c J Q
private abbrev i4 : Cid := b T O
private abbrev i5 : Cid := e K L
private abbrev i6 : Cid := f R J
private abbrev i7 : Cid := q A D
private abbrev i8 : Cid := a M O
private abbrev i9 : Cid := b O D
private abbrev j0 : Cid := b M T
private abbrev j1 : Cid := d M M
private abbrev j2 : Cid := a A E
private abbrev j3 : Cid := e L E
private abbrev j4 : Cid := g L D
private abbrev j5 : Cid := h Q O
private abbrev j6 : Cid := e J A
private abbrev j7 : Cid := h K I
private abbrev j8 : Cid := c M D
private abbrev j9 : Cid := c L F
private abbrev l0 : Cid := e J M
private abbrev l1 : Cid := h B T
private abbrev l2 : Cid := c M T
private abbrev l3 : Cid := i J L
private abbrev l4 : Cid := c F T
private abbrev l5 : Cid := a G T
private abbrev l6 : Cid := f K O
private abbrev l7 : Cid := j I M
private abbrev l8 : Cid := h K D
private abbrev l9 : Cid := m B J
private abbrev m0 : Cid := g S F
private abbrev m1 : Cid := c E M
private abbrev m2 : Cid := f R A
private abbrev m3 : Cid := j Q E
private abbrev m4 : Cid := b B D
private abbrev m5 : Cid := d A A
private abbrev m6 : Cid := h K J
private abbrev m7 : Cid := q E B
private abbrev m8 : Cid := d L S
private abbrev m9 : Cid := d J O
private abbrev n0 : Cid := f R I
private abbrev n1 : Cid := f Q R
private abbrev n2 : Cid := a T F
private abbrev n3 : Cid := f J K
private abbrev n4 : Cid := n Q O
private abbrev n5 : Cid := d I S
private abbrev n6 : Cid := f K L
private abbrev n7 : Cid := e L L
private abbrev n8 : Cid := d Q O
private abbrev n9 : Cid := e Q I
private abbrev o0 : Cid := c T O
private abbrev o1 : Cid := a S T
private abbrev o2 : Cid := l T A
private abbrev o3 : Cid := d J D
private abbrev o4 : Cid := f E R
private abbrev o5 : Cid := c Q F
private abbrev o6 : Cid := b A Q
private abbrev o7 : Cid := a S B
private abbrev o8 : Cid := c R A
private abbrev o9 : Cid := b A F
private abbrev q0 : Cid := a O B
private abbrev q1 : Cid := f J T
private abbrev q2 : Cid := j I E
private abbrev q3 : Cid := d A K
private abbrev q4 : Cid := d Q L
private abbrev q5 : Cid := d S I
private abbrev q6 : Cid := m B B
private abbrev q7 : Cid := m B E
private abbrev q8 : Cid := g R A
private abbrev q9 : Cid := b F A
private abbrev t0 : Cid := c K D
private abbrev t1 : Cid := d G B
private abbrev t2 : Cid := b T M
private abbrev t3 : Cid := b D B
private abbrev t4 : Cid := e I G
private abbrev t5 : Cid := c E R
private abbrev t6 : Cid := b T T
private abbrev t7 : Cid := d I M
private abbrev t8 : Cid := g R D
private abbrev t9 : Cid := e Q K
private abbrev u0 : Cid := m E L
private abbrev u1 : Cid := d G E
private abbrev u2 : Cid := a I A
private abbrev u3 : Cid := f T J
private abbrev u4 : Cid := c G E
private abbrev u5 : Cid := c B T
private abbrev u6 : Cid := e I Q
private abbrev u7 : Cid := c K S
private abbrev u8 : Cid := c K M
private abbrev u9 : Cid := g O T
private abbrev v0 : Cid := d G S
private abbrev v1 : Cid := e Q E
private abbrev v2 : Cid := e O L
private abbrev v3 : Cid := d M G
private abbrev v4 : Cid := i G Q
private abbrev v5 : Cid := l A I
private abbrev v6 : Cid := h K K
private abbrev v7 : Cid := m D L
private abbrev v8 : Cid := d K O
private abbrev v9 : Cid := g L G
private abbrev w0 : Cid := e I J
private abbrev w1 : Cid := c K Q
private abbrev w2 : Cid := a B I
private abbrev w3 : Cid := c L L
private abbrev w4 : Cid := c L D
private abbrev w5 : Cid := e L G
private abbrev w6 : Cid := b O B
private abbrev w7 : Cid := e L Q
private abbrev w8 : Cid := g G G
private abbrev w9 : Cid := g D Q
private abbrev x0 : Cid := f I K
private abbrev x1 : Cid := e T K
private abbrev x2 : Cid := h K L
private abbrev x3 : Cid := l G O
private abbrev x4 : Cid := d B R
private abbrev x5 : Cid := c K F
private abbrev x6 : Cid := d D E
private abbrev x7 : Cid := h D K
private abbrev x8 : Cid := f R D
private abbrev x9 : Cid := h B Q
private abbrev y0 : Cid := b T J
private abbrev y1 : Cid := d O R
private abbrev y2 : Cid := g L E
private abbrev y3 : Cid := f M I
private abbrev y4 : Cid := e L R
private abbrev y5 : Cid := h A K
private abbrev y6 : Cid := l Q J
private abbrev y7 : Cid := d R F
private abbrev y8 : Cid := d J F
private abbrev y9 : Cid := f T G
private abbrev z0 : Cid := j B S
private abbrev z1 : Cid := a J J
private abbrev z2 : Cid := e S R
private abbrev z3 : Cid := m E Q
private abbrev z4 : Cid := f G L
private abbrev z5 : Cid := b G B
private abbrev z6 : Cid := e I D
private abbrev z7 : Cid := e J G
private abbrev z8 : Cid := f R B
private abbrev z9 : Cid := j E G

private def initClausesT : List (List Lit) := [[P I J K], [P J K L], [N G I J], [N K L M], [P D E F], [P O Q R], [P F G J], [P K M O], [P E G M]]
private def initClausesF : List (List Lit) := [[P I J K], [P J K L], [N G I J], [N K L M], [P D E F], [P O Q R], [P F G J], [P K M O], [N E G M]]

private def spT0 : List (OrigSpec) := [
  .m1F A B D E, .m2F A B D E, .m3F A B D E, .m3T A B D F, .m3F A B D G, .m3T A B D M, .m1T A B E F, .m2T A B E F,
  .m1F A B E G, .m3F A B E G, .m3F A B G Q, .m3F A B J M, .m3F A B J Q, .m3F A B M O, .m3F A B M Q, .m2T A D E F,
  .m3T A D E F, .m1F A D E G, .m3F A D E G, .m3T A D E J, .m3F A D F I, .m3T A D F I, .m1T A D G J, .m3T A D G J,
  .m3F A E F G, .m1T A E G J, .m3T A E G J, .m3F A E G Q, .m3T A F I L, .m3F A G J K, .m3F A G J M, .m3F A G J O
]
private def spT1 : List (OrigSpec) := [
  .m3F A G J Q, .m3F A G M O, .m3F A G M Q, .m3F A G O Q, .m1F B D E F, .m2T B D E F, .m3T B D E F, .m1F B D E G,
  .m2F B D E G, .m3F B D E G, .m1F B D E I, .m1F B D E J, .m3F B D E J, .m1F B D F G, .m1F B D F I, .m1T B D F I,
  .m2T B D F I, .m3T B D F I, .m1F B D F J, .m3T B D F J, .m2F B D F K, .m3F B D F K, .m1T B D G J, .m2F B D G J,
  .m3T B D G J, .m1F B D I J, .m3T B D I K, .m2F B D J M, .m2T B E F I, .m3T B E F I, .m1F B E F J, .m3T B E F J
]
private def spT2 : List (OrigSpec) := [
  .m3F B E F M, .m3T B E G J, .m3F B E G R, .m1F B E I J, .m2T B F G J, .m3T B F G J, .m3T B F I L, .m3T B F I O,
  .m3F B G J K, .m3F B G J M, .m3F B G J Q, .m3F B G K M, .m2F B G M O, .m3F B G M O, .m1F B G M Q, .m3F B G M Q,
  .m1F B J M Q, .m2F B J M Q, .m3F B J M Q, .m3T B K M O, .m1T D E F G, .m1T D E F I, .m2T D E F I, .m3T D E F I,
  .m1T D E F J, .m3T D E F J, .m1T D E F K, .m3T D E F K, .m2T D E F L, .m3T D E F L, .m2T D E F O, .m3T D E F O
]
private def spT3 : List (OrigSpec) := [
  .m1T D E F Q, .m2T D E G I, .m1F D E G J, .m1T D E G J, .m2F D E G J, .m3T D E G J, .m1T D E G K, .m3T D E G M,
  .m1F D E G Q, .m1T D E G Q, .m2F D E G Q, .m3F D E G Q, .m1F D E I J, .m2F D E I K, .m3T D E I L, .m3T D E J L,
  .m1F D E J M, .m2F D E J M, .m3F D E J M, .m1T D E K L, .m1F D E K M, .m3F D E K M, .m1T D F G J, .m3T D F G J,
  .m2F D F G Q, .m1T D F I K, .m2T D F I K, .m3T D F I K, .m2T D F I L, .m3T D F I L, .m2T D F I O, .m3T D F I O
]
private def spT4 : List (OrigSpec) := [
  .m1T D F J K, .m2F D F J K, .m2F D F J M, .m3F D F J M, .m3F D F J Q, .m3T D F K L, .m2F D F L M, .m1F D G I J,
  .m2F D G I K, .m2F D G J K, .m3F D G J K, .m1F D G J M, .m3F D G J M, .m3F D G M O, .m3F D G M Q, .m3F D G M R,
  .m3F D G O Q, .m3F D G Q R, .m3F D G Q S, .m3F D G R S, .m1F D I J K, .m2T D I J K, .m3T D I J K, .m3F D I J M,
  .m1T D I K L, .m2T D I K L, .m3T D I K L, .m2T D J K L, .m3T D J K L, .m1F D J K M, .m3F D J K O, .m2F D K L O
]
private def spT5 : List (OrigSpec) := [
  .m3T D L M O, .m3F D M O Q, .m2F E F G M, .m3F E F G M, .m2F E F G Q, .m3F E F G Q, .m2F E F G S, .m3F E F G S,
  .m1F E F I J, .m3F E F I J, .m1F E F I K, .m3F E F I L, .m3T E F I L, .m1F E F I M, .m2F E F J K, .m2T E F J K,
  .m2F E F J M, .m2F E F J Q, .m2F E F K L, .m1F E F K M, .m3F E F K M, .m1F E F M Q, .m2F E F Q R, .m1F E G I J,
  .m1T E G J K, .m2F E G J K, .m1F E G J M, .m2T E G J M, .m3F E G J M, .m1T E G J Q, .m3F E G J Q, .m3T E G J Q
]
private def spT6 : List (OrigSpec) := [
  .m1F E G K M, .m3F E G K M, .m1T E G K Q, .m3F E G K Q, .m3F E G L M, .m3T E G M O, .m1T E G M Q, .m3T E G M Q,
  .m3F E G O Q, .m1F E G Q R, .m3F E G Q R, .m2T E I J K, .m2F E I J M, .m2T E I J M, .m3F E I J M, .m2F E I J Q,
  .m1F E I K M, .m2F E I K M, .m2F E I L M, .m2F E I L Q, .m2T E J K L, .m3T E J K L, .m1F E J K M, .m2F E J K M,
  .m3F E J K M, .m1F E J K O, .m3F E J K O, .m3F E J K Q, .m2T E J M O, .m2F E J M Q, .m3F E J M Q, .m3T E K M O
]
private def spT7 : List (OrigSpec) := [
  .m2T E K M Q, .m3T E K M Q, .m1F E K O R, .m3T E L M Q, .m3F F G I J, .m1T F G J K, .m2T F G J L, .m1T F G J O,
  .m1T F G J Q, .m3T F G J Q, .m2T F G K L, .m3F F G K M, .m1T F G M O, .m2T F G M O, .m2F F G M Q, .m2T F G M Q,
  .m2T F G Q R, .m3F F G Q R, .m2T F G R S, .m2T F I J K, .m1F F I J L, .m2T F I J L, .m2F F I J M, .m3F F I J M,
  .m1T F I K L, .m2T F I K L, .m3T F I K L, .m2F F I K M, .m3T F I K O, .m3F F I L M, .m1F F I L O, .m1T F I L O
]
private def spT8 : List (OrigSpec) := [
  .m2T F I L O, .m3T F I L O, .m2T F I L R, .m3T F I L R, .m1T F J K L, .m2T F J K L, .m3T F J K L, .m2F F J K M,
  .m3F F J K M, .m3F F J K O, .m3T F J K O, .m1F F J L M, .m3F F J L M, .m2T F J M O, .m2F F J M Q, .m3F F J M Q,
  .m2F F J O Q, .m3F F J O Q, .m2T F J Q R, .m2F F K L O, .m1T F K L R, .m2T F K M O, .m3T F K M O, .m3T F L M O,
  .m1T F L O Q, .m1T F L O R, .m3T F L O R, .m3F F M O R, .m3T F O Q R, .m1F G I J K, .m1F G I J M, .m3F G I J M
]
private def spT9 : List (OrigSpec) := [
  .m1F G I J O, .m1F G I J Q, .m3F G I K M, .m2F G I L M, .m1F G I O Q, .m1F G J K M, .m2F G J K M, .m3F G J K M,
  .m1F G J K O, .m3F G J K O, .m1F G J K Q, .m2F G J K Q, .m3F G J K Q, .m3F G J K T, .m2F G J L M, .m1F G J M O,
  .m2F G J M O, .m2T G J M O, .m1F G J M Q, .m2F G J M Q, .m2F G J M S, .m3F G J M S, .m1F G J O Q, .m2F G J O Q,
  .m2F G J Q R, .m2F G J Q S, .m3F G J Q S, .m2F G J Q T, .m1F G K L O, .m3F G K L O, .m1F G K M O, .m2T G K M O
]
private def spT10 : List (OrigSpec) := [
  .m3T G K M O, .m1F G K M Q, .m2T G K M Q, .m1F G K M R, .m1F G K O Q, .m3F G K O Q, .m1F G M O Q, .m2F G M O Q,
  .m3F G M O Q, .m1F G M O R, .m2F G M O R, .m3F G M O R, .m3F G M O S, .m3F G M O T, .m1F G M Q R, .m2F G M Q R,
  .m3F G M Q R, .m2F G M Q S, .m3F G M Q S, .m2F G M Q T, .m3F G M Q T, .m3F G M R T, .m2F G M S T, .m2T G O Q S,
  .m3T G O Q S, .m2F G Q R S, .m2T G Q R S, .m3F G Q R S, .m3T G Q R S, .m3F G Q R T, .m3T G Q R T, .m2F G Q S T
]
private def spT11 : List (OrigSpec) := [
  .m3F G Q S T, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O, .m3T I J K O, .m3T I J K Q,
  .m2T I J L O, .m1T I J M O, .m2T I J M O, .m3T I J M O, .m2T I J M Q, .m3T I J M Q, .m2F I K L M, .m1T I K L O,
  .m2F I K L O, .m1F I K M O, .m1T I K M O, .m2T I K M O, .m3T I K M O, .m3T I K M Q, .m3T I K M R, .m2T I K O R,
  .m1T I K Q R, .m1T I L M O, .m3T I L M O, .m3T I L M Q, .m3T I L M R, .m3T I L O Q, .m1T I L O R, .m2T I L O R
]
private def spT12 : List (OrigSpec) := [
  .m3T I L O R, .m2T I L O S, .m3T I L O S, .m1T I O Q R, .m3T I O Q R, .m1T J K L M, .m1T J K L O, .m1F J K M O,
  .m2T J K M O, .m3T J K M O, .m1F J K M Q, .m2F J K M Q, .m2T J K M Q, .m3F J K M Q, .m1F J K M R, .m2F J K M R,
  .m3F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T, .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m2T J K O Q,
  .m1F J K O R, .m1F J K Q R, .m3F J K Q R, .m2T J L O R, .m3T J L R S, .m1F J M O Q, .m2F J M O Q, .m3F J M O Q
]
private def spT13 : List (OrigSpec) := [
  .m2T J M O R, .m1F J M Q R, .m3F J M Q R, .m1T J O Q R, .m3T J O Q R, .m2T J Q R S, .m2F K L M O, .m2F K L M Q,
  .m2F K L M R, .m2F K L O Q, .m2F K L O R, .m2F K L O S, .m2F K L Q R, .m2F K L Q S, .m2F K L R S, .m1T K M O Q,
  .m3T K M O Q, .m2T K M O R, .m3T K M O R, .m2T K M O S, .m1F K M Q R, .m2T K M Q R, .m3T K M Q R, .m1F K M Q S,
  .m2T K M Q S, .m3T K M Q S, .m2T K M S T, .m3F K M S T, .m3T K M S T, .m2T K O Q R, .m3T K O Q R, .m1T K O Q S
]
private def spT14 : List (OrigSpec) := [
  .m2F K O Q S, .m2T K O R S, .m2T K O S T, .m2F K Q R S, .m2F L M O Q, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R,
  .m2F L O Q S, .m3F L O Q S, .m3T L O Q S, .m2F L O R S, .m2T L O R S, .m3T L O R S, .m2T L O S T, .m3T L O S T,
  .m2F L Q R S, .m1F M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O Q S, .m2F M O Q T, .m3F M O Q T, .m2F M O R S,
  .m3F M O R S, .m2F M O S T, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m2T M Q R T, .m3F M Q R T, .m2F M Q S T
]
private def spT15 : List (OrigSpec) := [
  .m2T M Q S T, .m2T M R S T, .m3T M R S T, .m2F O Q R S, .m2T O Q R S, .m3T O Q R S, .m2T O Q R T, .m3T O Q R T,
  .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m2F O R S T, .m3F O R S T, .m1F Q R S T, .m2F Q R S T, .m2T Q R S T,
  .m3F Q R S T, .m3T Q R S T, .k5 A B D E F, .k5 A B D E L, .k5 A B D F I, .k5 A B D F K, .k5 A B D F L, .k5 A B D F O,
  .k5 A B D G I, .k5 A B D G J, .k5 A B D G K, .k5 A B D I K, .k5 A B D I L, .k5 A B D I O, .k5 A B D J K, .k5 A B D K L
]
private def spT16 : List (OrigSpec) := [
  .k5 A B E F I, .k5 A B E F J, .k5 A B E F L, .k5 A B E I L, .k5 A B E J L, .k5 A B F I L, .k5 A B F I O, .k5 A B F K L,
  .k5 A B M Q R, .k5 A D E F I, .k5 A D E F J, .k5 A D E F L, .k5 A D E F O, .k5 A D E G M, .k5 A D E I L, .k5 A D E I O,
  .k5 A D E J L, .k5 A D F I L, .k5 A D F I O, .k5 A D F K L, .k5 A D F L R, .k5 A D G J L, .k5 A D I K L, .k5 A D I L O,
  .k5 A D I L R, .k5 A D I O S, .k5 A D J K L, .k5 A E F I L, .k5 A E F J L, .k5 A E F J Q, .k5 A E F K L, .k5 A E G M O
]
private def spT17 : List (OrigSpec) := [
  .k5 A E G M Q, .k5 A E G Q S, .k5 A E I L R, .k5 A E J K L, .k5 A F I K L, .k5 A F I L O, .k5 A F I L R, .k5 A F I O R,
  .k5 A F I O S, .k5 A F J K L, .k5 A F L Q R, .k5 A G J K L, .k5 A G J M O, .k5 A G J O R, .k5 A I J K L, .k5 A I L R S,
  .k5 A J L O R, .k5 B D E F I, .k5 B D E F J, .k5 B D E F K, .k5 B D E F L, .k5 B D E F M, .k5 B D E F O, .k5 B D E G M,
  .k5 B D E I L, .k5 B D E J K, .k5 B D E J O, .k5 B D E K L, .k5 B D E K O, .k5 B D E M O, .k5 B D F G J, .k5 B D F I K
]
private def spT18 : List (OrigSpec) := [
  .k5 B D F I L, .k5 B D F I O, .k5 B D F J L, .k5 B D F K L, .k5 B D F L O, .k5 B D F M O, .k5 B D I K L, .k5 B D I L O,
  .k5 B D I L R, .k5 B D I O R, .k5 B D J K L, .k5 B D J L O, .k5 B D J O R, .k5 B D J Q S, .k5 B D L O R, .k5 B D L Q S,
  .k5 B E F I L, .k5 B E F I O, .k5 B E F J L, .k5 B E F J O, .k5 B E F J R, .k5 B E F K L, .k5 B E F L O, .k5 B E F M O,
  .k5 B E G K L, .k5 B E G M O, .k5 B E G M Q, .k5 B E G Q S, .k5 B E I K L, .k5 B E I L O, .k5 B E I L S, .k5 B E I M O
]
private def spT19 : List (OrigSpec) := [
  .k5 B E I O S, .k5 B E J K L, .k5 B E J K O, .k5 B F I K L, .k5 B F I K O, .k5 B F I L O, .k5 B F I O R, .k5 B F J K L,
  .k5 B F L O R, .k5 B F L Q R, .k5 B F O Q R, .k5 B G J K L, .k5 B G J M O, .k5 B I J K L, .k5 B I J M O, .k5 B I L R S,
  .k5 B J K O R, .k5 B K O Q R, .k5 B L O S T, .k5 D E F G J, .k5 D E F G M, .k5 D E F G Q, .k5 D E F I K, .k5 D E F I L,
  .k5 D E F I M, .k5 D E F I O, .k5 D E F J K, .k5 D E F J L, .k5 D E F J M, .k5 D E F J O, .k5 D E F J R, .k5 D E F K L
]
private def spT20 : List (OrigSpec) := [
  .k5 D E F K O, .k5 D E F L O, .k5 D E F L R, .k5 D E F M O, .k5 D E F M Q, .k5 D E F Q R, .k5 D E F R S, .k5 D E G K L,
  .k5 D E G M O, .k5 D E G M Q, .k5 D E G M R, .k5 D E G M S, .k5 D E G O R, .k5 D E G Q R, .k5 D E G Q S, .k5 D E I K L,
  .k5 D E I L O, .k5 D E I L R, .k5 D E I M O, .k5 D E I M R, .k5 D E I O R, .k5 D E I O S, .k5 D E I Q R, .k5 D E J K L,
  .k5 D E J K O, .k5 D E J L O, .k5 D E J L R, .k5 D E J M O, .k5 D E J M R, .k5 D E K M O, .k5 D E K Q R, .k5 D E L O R
]
private def spT21 : List (OrigSpec) := [
  .k5 D E L O S, .k5 D E M O R, .k5 D E M Q R, .k5 D E O R S, .k5 D F G K L, .k5 D F I J K, .k5 D F I K L, .k5 D F I L O,
  .k5 D F I M O, .k5 D F I O R, .k5 D F I O S, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K L, .k5 D F K M O, .k5 D F K O R,
  .k5 D F K O S, .k5 D F K Q R, .k5 D F K Q S, .k5 D F K R S, .k5 D F L M O, .k5 D F L O R, .k5 D F L O S, .k5 D F L Q R,
  .k5 D F L Q S, .k5 D F L R S, .k5 D F M Q R, .k5 D G I L O, .k5 D G J K L, .k5 D G K M O, .k5 D G Q R S, .k5 D I J K L
]
private def spT22 : List (OrigSpec) := [
  .k5 D I J K O, .k5 D I J M O, .k5 D I J M Q, .k5 D I K M O, .k5 D I K R S, .k5 D I L M O, .k5 D I L O R, .k5 D I L O S,
  .k5 D I L O T, .k5 D I L R S, .k5 D I L R T, .k5 D I O Q R, .k5 D J K L O, .k5 D J K O R, .k5 D J K R S, .k5 D J M O R,
  .k5 D K M O R, .k5 D K M Q R, .k5 D K O Q R, .k5 D L O R T, .k5 D L O S T, .k5 E F J K L, .k5 E G J R S, .k5 E G K M O,
  .k5 E G K O Q, .k5 E G K O S, .k5 E G K Q R, .k5 E G L O R, .k5 E G L O S, .k5 E G M O R, .k5 E G M O S, .k5 E G M O T
]
private def spT23 : List (OrigSpec) := [
  .k5 E G M Q R, .k5 E G M R S, .k5 E G M S T, .k5 E G O Q R, .k5 E G Q R S, .k5 E G Q R T, .k5 E G Q S T, .k5 E I J K L,
  .k5 E I J K O, .k5 E I J K R, .k5 E I J M O, .k5 E I J M Q, .k5 E I K M O, .k5 E I L O R, .k5 E I L R S, .k5 E I O Q R,
  .k5 E J K L O, .k5 E J K L Q, .k5 E J K L R, .k5 E J K L S, .k5 E J K M O, .k5 E J K M Q, .k5 E J K M S, .k5 E J K O R,
  .k5 E J K O S, .k5 E J K Q R, .k5 E J K R S, .k5 E J L O R, .k5 E J M O R, .k5 E J M Q R, .k5 E J O Q R, .k5 E J O R S
]
private def spT24 : List (OrigSpec) := [
  .k5 E J Q R S, .k5 E K M O R, .k5 E K O Q R, .k5 E L M R S, .k5 E L O S T, .k5 E O Q R S, .k5 F G I L O, .k5 F G I O R,
  .k5 F G J K L, .k5 F G J M O, .k5 F G J M Q, .k5 F G J M R, .k5 F G J Q R, .k5 F G K M O, .k5 F G O Q R, .k5 F G O R S,
  .k5 F G Q R S, .k5 F G Q R T, .k5 F I J K L, .k5 F I J K O, .k5 F I J K Q, .k5 F I J K R, .k5 F I J M R, .k5 F I K M O,
  .k5 F I K M Q, .k5 F I K M S, .k5 F I K O R, .k5 F I K O S, .k5 F I K Q R, .k5 F I K Q S, .k5 F I K R S, .k5 F I L M O
]
private def spT25 : List (OrigSpec) := [
  .k5 F I L O R, .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L R S, .k5 F I M O R, .k5 F I O Q R,
  .k5 F I O R S, .k5 F I O R T, .k5 F I R S T, .k5 F J K L O, .k5 F J K L Q, .k5 F J K M O, .k5 F J K M Q, .k5 F J K O R,
  .k5 F J K O S, .k5 F J K Q R, .k5 F J K R S, .k5 F J L O R, .k5 F J L O S, .k5 F J L Q R, .k5 F J L Q S, .k5 F J M O R,
  .k5 F J M O S, .k5 F J M Q R, .k5 F J M R S, .k5 F J Q R S, .k5 F K L O R, .k5 F K M O R, .k5 F K M O S, .k5 F K M Q R
]
private def spT26 : List (OrigSpec) := [
  .k5 F K M Q S, .k5 F K M R S, .k5 F K M S T, .k5 F K O Q R, .k5 F K O R S, .k5 F K O S T, .k5 F K Q R S, .k5 F K Q R T,
  .k5 F K R S T, .k5 F L M O R, .k5 F L O Q R, .k5 F L O Q S, .k5 F L O Q T, .k5 F L O R S, .k5 F L O R T, .k5 F L O S T,
  .k5 F L Q R S, .k5 F L Q R T, .k5 F L Q S T, .k5 F L R S T, .k5 F M Q R S, .k5 F O Q R S, .k5 F O Q R T, .k5 F O Q S T,
  .k5 F O R S T, .k5 G K M O R, .k5 G K M Q R, .k5 G K M Q T, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S
]
private def spT27 : List (OrigSpec) := [
  .k5 I J K M O, .k5 I J K M Q, .k5 I J K M R, .k5 I J K M S, .k5 I J K M T, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R,
  .k5 I J K Q S, .k5 I J K R S, .k5 I J K S T, .k5 I J L O R, .k5 I J L O S, .k5 I J L O T, .k5 I J L Q R, .k5 I J L R S,
  .k5 I J L R T, .k5 I J L S T, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M Q T, .k5 I J M R S,
  .k5 I J M R T, .k5 I J M S T, .k5 I J O Q R, .k5 I J O R S, .k5 I J O R T, .k5 I J Q R S, .k5 I J Q R T, .k5 I J Q S T
]
private def spT28 : List (OrigSpec) := [
  .k5 I J R S T, .k5 I K M O Q, .k5 I K M O R, .k5 I K M O S, .k5 I K M O T, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M Q T,
  .k5 I K M R S, .k5 I K M S T, .k5 I K O Q R, .k5 I K O Q S, .k5 I K O R S, .k5 I K Q R S, .k5 I K Q R T, .k5 I K Q S T,
  .k5 I K R S T, .k5 I L M O S, .k5 I L M Q R, .k5 I L M Q S, .k5 I L M S T, .k5 I L O Q R, .k5 I L O Q T, .k5 I L O R S,
  .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L R S T, .k5 I M Q R S, .k5 I M Q R T, .k5 I M Q S T
]
private def spT29 : List (OrigSpec) := [
  .k5 I O Q R S, .k5 I O Q R T, .k5 I O Q S T, .k5 I O R S T, .k5 J K M Q R, .k5 J M O Q R, .k5 J M O Q T, .k5 J M O R S,
  .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T, .k5 J M R S T, .k5 J O Q R S, .k5 J O Q R T, .k5 K M O Q R, .k5 K M O R S,
  .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T, .k5 K O Q R S, .k5 K O Q R T,
  .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M Q R S, .k5 L M Q R T, .k5 L M Q S T, .k5 L M R S T, .k5 L O Q R S
]
private def spT30 : List (OrigSpec) := [
  .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M Q R S T, .k5 O Q R S T, .k6 A B D E G K, .k6 A B D E G O,
  .k6 A B D E G Q, .k6 A B D E G R, .k6 A B D E G S, .k6 A B D E G T, .k6 A B D E I J, .k6 A B D E I K, .k6 A B D E I M, .k6 A B D E J M,
  .k6 A B D E J O, .k6 A B D E J Q, .k6 A B D E K M, .k6 A B D E L M, .k6 A B D E M Q, .k6 A B D E O Q, .k6 A B D F G M, .k6 A B D F G Q,
  .k6 A B D F G T, .k6 A B D F I J, .k6 A B D F J Q, .k6 A B D G J K, .k6 A B D G M Q, .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O Q
]
private def spT31 : List (OrigSpec) := [
  .k6 A B D G Q R, .k6 A B D G Q S, .k6 A B D G Q T, .k6 A B D G R S, .k6 A B D G R T, .k6 A B D G S T, .k6 A B D I J M, .k6 A B D I J Q,
  .k6 A B D J K M, .k6 A B D J O Q, .k6 A B D Q R S, .k6 A B D R S T, .k6 A B E F G Q, .k6 A B E F G S, .k6 A B E F G T, .k6 A B E F K M,
  .k6 A B E G O Q, .k6 A B E G Q R, .k6 A B E G Q S, .k6 A B E G Q T, .k6 A B E G R S, .k6 A B E G R T, .k6 A B E G S T, .k6 A B E J K M,
  .k6 A B E J M Q, .k6 A B E R S T, .k6 A B F G Q S, .k6 A B G J K M, .k6 A B G K M Q, .k6 A B G K M S, .k6 A B G K M T, .k6 A B G M O Q
]
private def spT32 : List (OrigSpec) := [
  .k6 A B G M Q R, .k6 A B G M Q S, .k6 A B G M Q T, .k6 A B G M S T, .k6 A B G Q R S, .k6 A B G Q R T, .k6 A B G Q S T, .k6 A B G R S T,
  .k6 A B M Q R S, .k6 A B M R S T, .k6 A B O R S T, .k6 A B Q R S T, .k6 A D E G O Q, .k6 A D E G Q R, .k6 A D E G Q S, .k6 A D E G Q T,
  .k6 A D E G R S, .k6 A D E G R T, .k6 A D E G S T, .k6 A D E J L M, .k6 A D E J M Q, .k6 A D E J M S, .k6 A D E K M R, .k6 A D E K M S,
  .k6 A D E Q S T, .k6 A D F J M R, .k6 A D G J K M, .k6 A D G K M Q, .k6 A D G K M T, .k6 A D G M O Q, .k6 A D G M R S, .k6 A D G Q R S
]
private def spT33 : List (OrigSpec) := [
  .k6 A D G Q R T, .k6 A D G Q S T, .k6 A D G R S T, .k6 A D I K M Q, .k6 A D I K M S, .k6 A D J M O Q, .k6 A D Q R S T, .k6 A E F G Q R,
  .k6 A E F G Q S, .k6 A E F G Q T, .k6 A E F G S T, .k6 A E F I J Q, .k6 A E F K M Q, .k6 A E F K M R, .k6 A E F K M T, .k6 A E G Q R S,
  .k6 A E G Q R T, .k6 A E G Q S T, .k6 A E G R S T, .k6 A E I K M Q, .k6 A E Q R S T, .k6 A F G Q R T, .k6 A F I J M T, .k6 A F J Q R T,
  .k6 A G J K M Q, .k6 A G J K M R, .k6 A G J K M S, .k6 A G J K M T, .k6 A G J K O Q, .k6 A G J K Q R, .k6 A G J K R S, .k6 A G J M O Q
]
private def spT34 : List (OrigSpec) := [
  .k6 A G J M Q R, .k6 A G J M Q S, .k6 A G J M Q T, .k6 A G J M R S, .k6 A G J M S T, .k6 A G J Q R T, .k6 A G K L O Q, .k6 A G K O R S,
  .k6 A G K O S T, .k6 A G K Q R S, .k6 A G M O Q S, .k6 A G M O Q T, .k6 A G M O R S, .k6 A G M O S T, .k6 A G M Q R S, .k6 A G M Q R T,
  .k6 A G M Q S T, .k6 A G M R S T, .k6 A G O R S T, .k6 A G Q R S T, .k6 A M Q R S T, .k6 B D E G J K, .k6 B D E G O Q, .k6 B D E G Q R,
  .k6 B D E G Q S, .k6 B D E G Q T, .k6 B D E G R S, .k6 B D E G R T, .k6 B D E G S T, .k6 B D E I J M, .k6 B D E I J O, .k6 B D E I J Q
]
private def spT35 : List (OrigSpec) := [
  .k6 B D E I K M, .k6 B D E J K M, .k6 B D E J K R, .k6 B D E J M Q, .k6 B D E J M S, .k6 B D E J M T, .k6 B D E J O Q, .k6 B D E J Q S,
  .k6 B D E K M Q, .k6 B D E K M R, .k6 B D E L M Q, .k6 B D E L O Q, .k6 B D E M Q T, .k6 B D E Q R S, .k6 B D E Q R T, .k6 B D F G L Q,
  .k6 B D F G M Q, .k6 B D F G M R, .k6 B D F G O Q, .k6 B D F G Q R, .k6 B D F G Q S, .k6 B D F G Q T, .k6 B D F G R S, .k6 B D F G S T,
  .k6 B D F I J Q, .k6 B D F I J T, .k6 B D F I L M, .k6 B D F J K M, .k6 B D F J L M, .k6 B D F J M O, .k6 B D F J M Q, .k6 B D F J M S
]
private def spT36 : List (OrigSpec) := [
  .k6 B D F J M T, .k6 B D F J O Q, .k6 B D F K M Q, .k6 B D F K M R, .k6 B D F K M S, .k6 B D F K M T, .k6 B D F K Q R, .k6 B D F K Q S,
  .k6 B D F M O Q, .k6 B D F M Q S, .k6 B D F Q R S, .k6 B D G I K M, .k6 B D G J K M, .k6 B D G J K S, .k6 B D G K M Q, .k6 B D G K M T,
  .k6 B D G M O Q, .k6 B D G M Q R, .k6 B D G M Q T, .k6 B D G O R S, .k6 B D G Q R S, .k6 B D G Q R T, .k6 B D G Q S T, .k6 B D G R S T,
  .k6 B D I J M Q, .k6 B D I K M Q, .k6 B D J K M Q, .k6 B D J K M T, .k6 B D J K O Q, .k6 B D J K Q R, .k6 B D J L O Q, .k6 B D J M O Q
]
private def spT37 : List (OrigSpec) := [
  .k6 B D J M Q S, .k6 B D K O S T, .k6 B E F G M Q, .k6 B E F G Q R, .k6 B E F G Q S, .k6 B E F G Q T, .k6 B E F G S T, .k6 B E F J K M,
  .k6 B E F K M Q, .k6 B E F K M R, .k6 B E F K M T, .k6 B E F K Q R, .k6 B E F M O Q, .k6 B E G Q R S, .k6 B E G Q R T, .k6 B E G Q S T,
  .k6 B E G R S T, .k6 B E J K M Q, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O Q, .k6 B E J K Q R, .k6 B E J K Q S, .k6 B E J M O Q,
  .k6 B E J M Q S, .k6 B E J M Q T, .k6 B F I L O S, .k6 B F J O Q S, .k6 B F M O Q S, .k6 B G J K M Q, .k6 B G J K M R, .k6 B G J K M S
]
private def spT38 : List (OrigSpec) := [
  .k6 B G J K M T, .k6 B G J K O Q, .k6 B G J K Q R, .k6 B G J K Q S, .k6 B G J K R S, .k6 B G J M O Q, .k6 B G J M Q R, .k6 B G J M Q S,
  .k6 B G J M Q T, .k6 B G J M S T, .k6 B G J O Q S, .k6 B G J Q R S, .k6 B G J Q R T, .k6 B G K L O Q, .k6 B G K O S T, .k6 B G M O Q S,
  .k6 B G M O Q T, .k6 B G M O R S, .k6 B G M O S T, .k6 B G M Q R S, .k6 B G M Q R T, .k6 B G M Q S T, .k6 B G M R S T, .k6 B G Q R S T,
  .k6 B M Q R S T, .k6 D E G J K M, .k6 D E G Q R S, .k6 D E G Q R T, .k6 D E G Q S T, .k6 D E G R S T, .k6 D E J K M Q, .k6 D E J K M R
]
private def spT39 : List (OrigSpec) := [
  .k6 D E J K M S, .k6 D E J K M T, .k6 D E J M O Q, .k6 D E J M Q R, .k6 D E J M Q S, .k6 D E J M Q T, .k6 D F G Q R T, .k6 D F I J M T,
  .k6 D F I J O Q, .k6 D F I J Q R, .k6 D F I K M Q, .k6 D F I K Q R, .k6 D F I L O Q, .k6 D F J L O Q, .k6 D F K L O Q, .k6 D G J K M Q,
  .k6 D G J K M S, .k6 D G J K M T, .k6 D G J K O Q, .k6 D G J K Q R, .k6 D G J M O Q, .k6 D G J M Q R, .k6 D G J M Q S, .k6 D G J M Q T,
  .k6 D G K L O Q, .k6 D G M O Q T, .k6 D G M O R S, .k6 D G M O S T, .k6 D G M Q R S, .k6 D G M Q R T, .k6 D G M Q S T, .k6 D G M R S T
]
private def spT40 : List (OrigSpec) := [
  .k6 D G Q R S T, .k6 D I K Q R S, .k6 D J K M Q S, .k6 D J K Q R T, .k6 D M Q R S T, .k6 E F G K M Q, .k6 E F G Q R S, .k6 E F G Q R T,
  .k6 E F G Q S T, .k6 E F G R S T, .k6 E F I J M Q, .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K M T, .k6 E F I K O Q, .k6 E F I K Q R,
  .k6 E F I L O Q, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T, .k6 E F J M O Q, .k6 E F J M Q S, .k6 E F J Q R S,
  .k6 E F K O Q S, .k6 E F K Q R S, .k6 E F K Q R T, .k6 E F M O Q T, .k6 E F M Q R S, .k6 E F M Q S T, .k6 E F M R S T, .k6 E F Q R S T
]
private def spT41 : List (OrigSpec) := [
  .k6 E G J K M Q, .k6 E G Q R S T, .k6 E I K M S T, .k6 E J K M Q R, .k6 E J K M Q S, .k6 E J K M Q T, .k6 E J K Q R S, .k6 E J K Q R T,
  .k6 E J M Q R S, .k6 E J M Q R T, .k6 E J M Q S T, .k6 E K Q R S T, .k6 E M Q R S T, .k6 F G Q R S T, .k6 F J L Q R T, .k6 F K L O Q S,
  .k6 F K L Q R T, .k6 F K L R S T, .k6 F M O Q S T, .k6 F M O R S T, .k6 F M Q R S T, .k6 G I L Q R T, .k6 G I M O Q S, .k6 G I M O R S,
  .k6 G I M O S T, .k6 G I O R S T, .k6 G I Q R S T, .k6 G J K M Q R, .k6 G J K M Q S, .k6 G J K M Q T, .k6 G J K M R S, .k6 G J K M R T
]
private def spT42 : List (OrigSpec) := [
  .k6 G J K M S T, .k6 G J K O Q S, .k6 G J K O Q T, .k6 G J K O R S, .k6 G J K O S T, .k6 G J K Q R S, .k6 G J K Q R T, .k6 G J K Q S T,
  .k6 G J K R S T, .k6 G J L O Q T, .k6 G J M O Q S, .k6 G J M O Q T, .k6 G J M O R S, .k6 G J M O S T, .k6 G J M Q R S, .k6 G J M Q R T,
  .k6 G J M Q S T, .k6 G J M R S T, .k6 G J O Q S T, .k6 G J O R S T, .k6 G J Q R S T, .k6 G K L O Q S, .k6 G K L O R S, .k6 G K L O S T,
  .k6 G K L Q R S, .k6 G K L Q R T, .k6 G K L Q S T, .k6 G K O R S T, .k6 G K Q R S T, .k6 G M O Q S T, .k6 G M O R S T, .k6 G M Q R S T
]
private def spT43 : List (OrigSpec) := [
  .k6 I L O R S T, .k6 J M O R S T, .k6 J M Q R S T, .k6 K L M O R S, .k6 K L O Q S T, .k6 K L O R S T, .k6 K L Q R S T, .k6 K M Q R S T,
  .j35 A G B B D E, .j44 A I B G D E, .j44 A J B D F I, .j44 A J B E D F, .j44 A J B E D I, .j44 A J B E F I, .j44 A J B F D I, .j44 A J B G D E,
  .j44 A J B G D F, .j44 A J B G F I, .j44 A J D E B F, .j44 A J D E F I, .j44 A J D G B F, .j44 A J D G F I, .j44 A J E F B D, .j44 A J E F D I,
  .j44 A J E G B D, .j44 A J E G D F, .j44 A J E G D I, .j44 A J E G F I, .j44 A J F G B D, .j35 A J B D E I, .j35 A J E B D F, .j35 A J E B D I
]
private def spT44 : List (OrigSpec) := [
  .j35 A J G B D E, .j35 A J G B D F, .j35 A J G B D I, .j35 A J G B E I, .j35 A J G B F I, .j35 A J G D E I, .j35 A J G D F I, .j35 A J G E F I,
  .j44 A L B G D E, .j44 A L B J D E, .j44 A L E J B D, .j44 A L E J D F, .j44 A L E J F I, .j44 A L G J D E, .j44 A L G K D E, .j44 A L J K D E,
  .j44 A M B D F I, .j44 A M B G D E, .j44 A M D G E J, .j44 A M E G D J, .j44 A M E G I J, .j44 A M E G J L, .j35 A M B D E J, .j35 A M B D E L,
  .j35 A M B G J K, .j35 A M G B D E, .j35 A M G B D F, .j35 A M G B D J, .j35 A M G B D L, .j35 A M G B E F, .j35 A M G B E K, .j35 A M G B J K
]
private def spT45 : List (OrigSpec) := [
  .j35 A M G D E J, .j35 A M G D E K, .j35 A M G D F J, .j35 A M G D I J, .j35 A M G E F K, .j35 A M G E J K, .j35 A M G G J K, .j44 A O E J I L,
  .j35 A O G B D E, .j35 A O G D E J, .j35 A Q B D E G, .j35 A Q B D E J, .j35 A Q B E F G, .j35 A Q B E J M, .j35 A Q D B E G, .j35 A Q D E J M,
  .j35 A Q G B D E, .j35 A Q G B D F, .j35 A Q G B D J, .j35 A Q G B E F, .j35 A Q G B E K, .j35 A Q G B E M, .j35 A Q G B F M, .j35 A Q G D E J,
  .j35 A Q G D F J, .j35 A Q G D J M, .j35 A Q G E F M, .j35 A Q G E J M, .j35 A Q G F J M, .j35 A Q G G J K, .j35 A Q G I J O, .j35 A Q G J K M
]
private def spT46 : List (OrigSpec) := [
  .j35 A Q M B D G, .j35 A Q M B G K, .j35 A Q M D G K, .j35 A Q M G J K, .j44 B J D E F I, .j44 B J D G D E, .j44 B J D G E I, .j44 B J D G F I,
  .j44 B J E F D I, .j44 B J E G D F, .j44 B J E G D I, .j44 B J E G F I, .j35 B J E D F I, .j35 B J G D E I, .j35 B J G D F I, .j35 B J G D G I,
  .j35 B J G E F I, .j44 B K D G F I, .j44 B K E G G J, .j35 B K G D F I, .j44 B L E J D F, .j44 B L E K D I, .j44 B L G J D E, .j44 B L G J D F,
  .j44 B L G K D E, .j44 B L G K D F, .j44 B L J K D E, .j44 B L J K D F, .j44 B L J K D I, .j44 B M D G E J, .j44 B M D J F K, .j44 B M E G D K
]
private def spT47 : List (OrigSpec) := [
  .j44 B M E G F J, .j44 B M E G F K, .j44 B M E G G J, .j44 B M E G I J, .j44 B M E G J K, .j35 B M E D F J, .j35 B M F G J K, .j35 B M G D E J,
  .j35 B M G D E K, .j35 B M G D E L, .j35 B M G D F J, .j35 B M G D F K, .j35 B M G D I J, .j35 B M G D I K, .j35 B M G D J K, .j35 B M G E F K,
  .j35 B M G E I K, .j35 B M G E J K, .j35 B M G F I J, .j35 B M G F I K, .j35 B M G F J K, .j35 B M G G J K, .j35 B M J G J K, .j44 B O E J I L,
  .j44 B O E K D I, .j44 B O E K I L, .j44 B O F M D K, .j44 B Q D E L O, .j44 B Q E G G M, .j35 B Q D E J K, .j35 B Q G D E G, .j35 B Q G D E J
]
private def spT48 : List (OrigSpec) := [
  .j35 B Q G D E L, .j35 B Q G D E O, .j35 B Q G D F J, .j35 B Q G D F K, .j35 B Q G D F M, .j35 B Q G D F O, .j35 B Q G D J M, .j35 B Q G D J O,
  .j35 B Q G D K M, .j35 B Q G D M O, .j35 B Q G E J K, .j35 B Q G E J M, .j35 B Q G E M O, .j35 B Q G J K M, .j35 B Q G J L O, .j35 B Q M G I L,
  .j35 B Q M G I O, .j35 B Q M G J K, .j35 B Q M G L O, .j35 B Q M G M O, .j35 B R D E G Q, .j35 B R G D F K, .j35 B R G D K M, .j35 B R G J K M,
  .j35 B R M G I L, .j35 B R O G J K, .j35 B R Q D E G, .j35 B R Q D F M, .j35 B R Q D J M, .j35 B R Q E F M, .j35 B R Q E J K, .j35 B R Q E J M
]
private def spT49 : List (OrigSpec) := [
  .j35 B R Q G J K, .j35 B R Q G M O, .j44 D J E F F I, .j44 D J E G F I, .j44 D K E F F J, .j44 D L E J F I, .j44 D L E K F I, .j44 D L G K F I,
  .j44 D L J K F I, .j44 D M E F F L, .j44 D M E F I J, .j44 D M E F I K, .j44 D M E G F J, .j44 D M E G F K, .j44 D M E G I J, .j44 D M E G I K,
  .j44 D M E G I L, .j44 D M E G J K, .j44 D M E G K L, .j44 D M E I F L, .j44 D M E J F K, .j44 D M E J I K, .j44 D M F G I K, .j44 D M F G I L,
  .j44 D M F I I J, .j44 D M G J F K, .j35 D M E G J K, .j35 D M G E J K, .j35 D M G E J L, .j35 D M G F I J, .j35 D M G F I K, .j35 D M G F I L
]
private def spT50 : List (OrigSpec) := [
  .j35 D M G F J K, .j35 D M G F J L, .j35 D M G G J K, .j44 D O E F I K, .j44 D O E F I L, .j44 D O E G I K, .j44 D O E I F L, .j44 D O E J F L,
  .j44 D O E K F I, .j44 D O E K F L, .j44 D O E K I L, .j44 D O E M F K, .j44 D O E M I J, .j44 D O E M I K, .j44 D O E M I L, .j44 D O F K I L,
  .j44 D O F M I K, .j44 D O F M I L, .j44 D O G I F L, .j44 D O G J F L, .j44 D O G K E L, .j44 D O G K F L, .j44 D O G M F L, .j44 D O G M I K,
  .j44 D O G M I L, .j44 D O J K F L, .j44 D O J K I L, .j44 D O J K K L, .j44 D O J M F K, .j44 D O J M F L, .j44 D O J M I K, .j44 D O K M F L
]
private def spT51 : List (OrigSpec) := [
  .j44 D O K M I L, .j35 D O G E J M, .j35 D O G F I K, .j35 D O M F I J, .j44 D Q E G F K, .j44 D Q E G F O, .j44 D Q E G I L, .j44 D Q E G I O,
  .j44 D Q E G J O, .j44 D Q E G L O, .j44 D Q E J F L, .j44 D Q E J F O, .j44 D Q E J I L, .j44 D Q E K F L, .j44 D Q E K I O, .j44 D Q E M F K,
  .j44 D Q E M I K, .j44 D Q E M I L, .j44 D Q E M I O, .j44 D Q E M J L, .j44 D Q E M J O, .j44 D Q E M L O, .j44 D Q F J I K, .j44 D Q F K I J,
  .j44 D Q F K I L, .j44 D Q F K I O, .j44 D Q G J F L, .j44 D Q G J F O, .j44 D Q G M I L, .j44 D Q J K F O, .j44 D Q J K I O, .j44 D Q J M I L
]
private def spT52 : List (OrigSpec) := [
  .j44 D Q J M I O, .j44 D Q K M F O, .j44 D Q K M I L, .j44 D Q K M I O, .j35 D Q E I L O, .j35 D Q G E J K, .j35 D Q G E J L, .j35 D Q G E J M,
  .j35 D Q G E J O, .j35 D Q G E K M, .j35 D Q G E M O, .j35 D Q G F I J, .j35 D Q G F I L, .j35 D Q G F J M, .j35 D Q G F L O, .j35 D Q G I K M,
  .j35 D Q G I K O, .j35 D Q G I L M, .j35 D Q G I L O, .j35 D Q G I M O, .j35 D Q G J K M, .j35 D Q G J K O, .j35 D Q G J M O, .j35 D Q G K L O,
  .j35 D Q M G J K, .j44 D R E I F L, .j44 D R E M I L, .j44 D R E M J L, .j44 D R E M L Q, .j44 D R E O J K, .j44 D R E Q I K, .j44 D R E Q J K
]
private def spT53 : List (OrigSpec) := [
  .j44 D R F K I O, .j44 D R F M I L, .j44 D R F M J Q, .j44 D R F O I L, .j44 D R G M I L, .j44 D R G O I K, .j44 D R G Q I L, .j44 D R J K F L,
  .j44 D R J K F O, .j44 D R J M F L, .j44 D R J O F L, .j44 D R J O I K, .j44 D R J Q I K, .j44 D R J Q I L, .j44 D R K M F O, .j44 D R M O F L,
  .j35 D R G E K M, .j35 D R G I K Q, .j35 D R G I L M, .j35 D R G I L Q, .j35 D R G J K M, .j35 D R G J K Q, .j35 D R Q E J K, .j35 D R Q G J K,
  .j35 D S G E J K, .j35 D S G E J M, .j35 D S G E K M, .j35 D S G I J M, .j35 D S G I K M, .j35 D S G I K Q, .j35 D S G I L M, .j35 D S G I L Q
]
private def spT54 : List (OrigSpec) := [
  .j35 D S G J K M, .j35 D S G J K R, .j35 D S G J O Q, .j35 D S G J O R, .j35 D S G M Q R, .j35 D S R E G Q, .j44 E L G J F I, .j44 E L G K F I,
  .j44 E L G K F J, .j44 E L J K F I, .j44 E L J K F J, .j35 E M G F G K, .j35 E M G F G L, .j35 E M G F I J, .j35 E M G F I K, .j35 E M G F I L,
  .j35 E M G F J K, .j35 E M G F J L, .j35 E M G F K L, .j35 E M G G J K, .j35 E M G I K L, .j44 E O G J F I, .j44 E O G K F I, .j44 E O G K F L,
  .j44 E O G M F G, .j44 E O G M F I, .j44 E O G M F K, .j44 E O G M F L, .j44 E O G M I J, .j44 E O G M I K, .j44 E O G M I L, .j44 E O G M J K
]
private def spT55 : List (OrigSpec) := [
  .j44 E O G M J L, .j44 E O I K F L, .j44 E O J K F L, .j44 E O J M F I, .j44 E O J M F K, .j44 E O J M F L, .j44 E O J M I K, .j44 E O J M I L,
  .j44 E O K M F I, .j44 E O K M F L, .j44 E O K M I K, .j35 E O G F I J, .j35 E O G F I K, .j35 E O G F I L, .j35 E O M F J K, .j44 E Q G J F L,
  .j44 E Q G K I O, .j44 E Q G M F I, .j44 E Q G M F L, .j44 E Q G M F O, .j44 E Q G M I J, .j44 E Q G M I K, .j44 E Q G M I L, .j44 E Q G M I O,
  .j44 E Q G M J K, .j44 E Q G M J L, .j44 E Q G M J O, .j44 E Q G M L O, .j44 E Q J K F L, .j44 E Q J K F M, .j44 E Q J K F O, .j44 E Q J M F I
]
private def spT56 : List (OrigSpec) := [
  .j44 E Q J M F L, .j44 E Q J M F O, .j44 E Q J M I K, .j44 E Q J M I L, .j44 E Q J M I O, .j44 E Q J M L O, .j44 E Q K M F O, .j44 E Q K M I L,
  .j35 E Q G F G M, .j35 E Q G F I J, .j35 E Q G F I K, .j35 E Q G F I L, .j35 E Q G F I M, .j35 E Q G F I O, .j35 E Q G F J M, .j35 E Q G F J O,
  .j35 E Q G F K M, .j35 E Q G F K O, .j35 E Q G F L M, .j35 E Q G F L O, .j35 E Q G F M O, .j35 E Q G G J O, .j35 E Q G G K O, .j35 E Q G I J M,
  .j35 E Q G I J O, .j35 E Q G I K M, .j35 E Q G I K O, .j35 E Q G I L M, .j35 E Q G I L O, .j35 E Q G I M O, .j35 E Q G J K M, .j35 E Q G J K O
]
private def spT57 : List (OrigSpec) := [
  .j35 E Q G J L O, .j35 E Q G J M O, .j35 E Q G K L O, .j35 E Q J I L M, .j44 E R G M F I, .j44 E R G M F K, .j44 E R G M F L, .j44 E R G M F O,
  .j44 E R G M I L, .j44 E R G M I O, .j44 E R G M J K, .j44 E R G M J L, .j44 E R G M J Q, .j44 E R G M M Q, .j44 E R G O F K, .j44 E R G O J K,
  .j44 E R G Q F G, .j44 E R G Q F I, .j44 E R G Q F L, .j44 E R G Q F O, .j44 E R G Q I J, .j44 E R G Q I K, .j44 E R G Q I L, .j44 E R G Q I O,
  .j44 E R G Q J K, .j44 E R G Q J M, .j44 E R G Q J O, .j44 E R G Q L O, .j44 E R G Q M O, .j44 E R J K F L, .j44 E R J K F O, .j44 E R J M F K
]
private def spT58 : List (OrigSpec) := [
  .j44 E R J M F L, .j44 E R J M I K, .j44 E R J M I L, .j44 E R J O F K, .j44 E R J O F L, .j44 E R J O I K, .j44 E R J O I L, .j44 E R J Q F I,
  .j44 E R J Q F J, .j44 E R J Q F K, .j44 E R J Q F L, .j44 E R J Q I K, .j44 E R J Q I L, .j44 E R J Q I O, .j44 E R J Q L O, .j44 E R K M F L,
  .j44 E R K M F O, .j44 E R M O F L, .j44 E R M O J K, .j44 E R M Q J K, .j44 E R O Q J K, .j35 E R G F G Q, .j35 E R G F I K, .j35 E R G F K M,
  .j35 E R G F K Q, .j35 E R G F L Q, .j35 E R G F M O, .j35 E R G I K M, .j35 E R G I K Q, .j35 E R G I L Q, .j35 E R G J K M, .j35 E R G J K Q
]
private def spT59 : List (OrigSpec) := [
  .j35 E R G J L Q, .j35 E R G J M Q, .j35 E R Q F G M, .j35 E R Q F I K, .j35 E R Q F K O, .j35 E R Q F M O, .j44 E S G M M Q, .j44 E S G Q I R,
  .j44 E S Q R F G, .j44 E S Q R M Q, .j35 E S G F I J, .j35 E S G F I M, .j35 E S G F K M, .j35 E S G F K Q, .j35 E S G F K R, .j35 E S G F L M,
  .j35 E S G F L Q, .j35 E S G F M Q, .j35 E S G F M R, .j35 E S G F O Q, .j35 E S G F O R, .j35 E S G I K M, .j35 E S G I K Q, .j35 E S G I L M,
  .j35 E S G J K M, .j35 E S G J K Q, .j35 E S G J K R, .j35 E S G J M Q, .j35 E S G J M R, .j35 E S G J O Q, .j35 E S G J O R, .j35 E S G J Q R
]
private def spT60 : List (OrigSpec) := [
  .j35 E S G K O R, .j35 E S G K Q R, .j35 E S G M O Q, .j35 E S G M O R, .j35 E S G M Q R, .j35 E S Q F K R, .j35 E S Q F M R, .j35 E S R F K Q,
  .j35 E T G F G Q, .j35 E T G F I J, .j35 E T G F M Q, .j35 E T G J K M, .j35 E T G J M Q, .j35 E T G J M S, .j35 E T G J Q R, .j35 E T G K Q S,
  .j35 E T G K R S, .j35 E T G M O Q, .j35 E T G M O S, .j35 E T G M Q R, .j35 E T G M Q S, .j35 E T G M R S, .j35 E T G O R S, .j35 E T G Q R S,
  .j44 F M G I I L, .j44 F M G J I L, .j35 F M G I K L, .j44 F O G J I L, .j44 F O G K I L, .j44 F O G K J L, .j44 F O G M I K, .j44 F O G M I L
]
private def spT61 : List (OrigSpec) := [
  .j44 F O G M J L, .j44 F O G M K L, .j44 F O J K I L, .j44 F O J M I K, .j44 F O J M I L, .j44 F O K M I L, .j44 F Q G J I O, .j44 F Q G J L O,
  .j44 F Q G K I O, .j44 F Q G M I L, .j44 F Q G M I O, .j44 F Q G M J L, .j44 F Q G M J O, .j44 F Q G M L O, .j44 F Q J K I L, .j44 F Q J K I O,
  .j44 F Q J M I L, .j44 F Q J M I O, .j44 F Q J M L O, .j44 F Q K M I L, .j44 F Q K M I O, .j44 F Q K M L O, .j44 F Q L M I O, .j35 F Q G I J O,
  .j35 F Q G I K M, .j35 F Q G I K O, .j35 F Q G I L M, .j35 F Q G I L O, .j35 F Q G I M O, .j35 F Q G J K M, .j35 F Q G J K O, .j35 F Q G J L O
]
private def spT62 : List (OrigSpec) := [
  .j35 F Q G J M O, .j35 F Q G K L M, .j35 F Q G K L O, .j35 F Q J I L O, .j44 F R G K J L, .j44 F R G M I L, .j44 F R G M I O, .j44 F R G M L O,
  .j44 F R G O I L, .j44 F R G O J L, .j44 F R G Q I K, .j44 F R G Q I L, .j44 F R G Q I O, .j44 F R G Q J K, .j44 F R G Q J L, .j44 F R G Q L O,
  .j44 F R J K L O, .j44 F R J M I L, .j44 F R J M I O, .j44 F R J M L O, .j44 F R J O I L, .j44 F R J Q I K, .j44 F R J Q L O, .j44 F R K M I O,
  .j44 F R K Q I O, .j44 F R K Q L O, .j44 F R M O I L, .j44 F R M O J L, .j44 F R M O K L, .j44 F R M Q I L, .j44 F R M Q J K, .j44 F R M Q J L
]
private def spT63 : List (OrigSpec) := [
  .j44 F R M Q K L, .j44 F R O Q I K, .j44 F R O Q I L, .j44 F R O Q J L, .j44 F R O Q K L, .j35 F R G J K Q, .j35 F R G J L O, .j35 F R Q J L O,
  .j35 F R Q K L O, .j44 F S G K J L, .j44 F S G Q I L, .j44 F S G Q J R, .j44 F S G Q K L, .j44 F S G Q L R, .j44 F S J M L R, .j44 F S K M L O,
  .j44 F S K M L R, .j44 F S K M O R, .j44 F S K M Q R, .j44 F S K Q L O, .j44 F S K Q L R, .j44 F S K R L M, .j44 F S L O O R, .j44 F S M O J L,
  .j44 F S M R J L, .j44 F S O R J L, .j44 F S Q R J L, .j44 F S Q R K L, .j35 F S G I O R, .j35 F S G J M Q, .j35 F S G J O R, .j35 F S G K O R
]
private def spT64 : List (OrigSpec) := [
  .j35 F S G M O R, .j44 F T K M Q R, .j35 F T G J K M, .j35 F T G J M Q, .j35 F T G J Q S, .j35 F T G M O S, .j35 F T G Q R S, .j44 G Q K M M O,
  .j35 G Q I J K M, .j35 G Q J J K M, .j35 G Q L J K M, .j35 G Q M I K O, .j35 G Q M J K O, .j35 G Q M J L O, .j35 G Q M K L O, .j35 G Q O J K M,
  .j35 G Q O J M O, .j44 G R O Q M O, .j44 G R O Q M Q, .j35 G R M I L Q, .j35 G R M J K Q, .j35 G R M K L O, .j35 G R Q I K M, .j35 G R Q I M O,
  .j35 G R Q J K M, .j35 G R Q J K O, .j35 G R Q J K Q, .j35 G R Q J L O, .j35 G R Q J M O, .j35 G R Q J M Q, .j35 G R Q K L O, .j44 G S O Q Q R
]
private def spT65 : List (OrigSpec) := [
  .j44 G S Q R J K, .j44 G S Q R J L, .j44 G S Q R J M, .j44 G S Q R J Q, .j44 G S Q R K L, .j44 G S Q R K M, .j44 G S Q R K O, .j44 G S Q R K Q,
  .j44 G S Q R M O, .j44 G S Q R M Q, .j35 G S M J K M, .j35 G S M J K R, .j35 G S M J O Q, .j35 G S M K O R, .j35 G S Q I M R, .j35 G S Q J K M,
  .j35 G S Q J K O, .j35 G S Q J K R, .j35 G S Q J L R, .j35 G S Q J M O, .j35 G S Q J M Q, .j35 G S Q J M R, .j35 G S Q J O R, .j35 G S Q K L O,
  .j35 G S Q K L R, .j35 G S Q K O R, .j35 G S Q M O R, .j35 G S Q M Q R, .j35 G S R J K M, .j35 G S R J K O, .j35 G S R J K Q, .j35 G S R J M Q
]
private def spT66 : List (OrigSpec) := [
  .j35 G S R K L O, .j44 G T Q R K O, .j44 G T Q R K S, .j44 G T Q R M Q, .j44 G T Q R M S, .j44 G T Q R Q S, .j44 G T Q R R S, .j44 G T Q S M R,
  .j44 G T Q S O R, .j44 G T R S M R, .j35 G T M J K M, .j35 G T M Q R S, .j35 G T Q I K M, .j35 G T Q J K M, .j35 G T Q J M O, .j35 G T Q J M Q,
  .j35 G T Q J M R, .j35 G T Q J M S, .j35 G T Q J Q R, .j35 G T Q K L R, .j35 G T Q K O S, .j35 G T Q K Q R, .j35 G T Q K R S, .j35 G T Q M O Q,
  .j35 G T Q M O R, .j35 G T Q M O S, .j35 G T Q M Q R, .j35 G T Q M R S, .j35 G T Q O R S, .j35 G T R J K M, .j35 G T R J M Q, .j35 G T R J Q S
]
private def spT67 : List (OrigSpec) := [
  .j35 G T R M Q S, .j35 G T R M R S, .j35 G T S I K M, .j35 G T S I Q R, .j35 G T S J K M, .j35 G T S J M O, .j35 G T S J M Q, .j35 G T S J M S,
  .j35 G T S J Q R, .j35 G T S K L O, .j35 G T S K Q R, .j35 G T S M O Q, .j35 G T S M O R, .j35 G T S M Q R, .j44 I Q J K L O, .j44 I Q J M K O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j35 I Q J K L O, .j44 I R J K L O, .j44 I R J M L O, .j44 I R J Q K O, .j44 I R J Q L O, .j44 I R J Q M O,
  .j44 I R K M L O, .j44 I R K Q L M, .j44 I R K Q L O, .j44 I S J K L Q, .j44 I S J K O R, .j44 I S J M L Q, .j44 I S J M L R, .j44 I S J M O Q
]
private def spT68 : List (OrigSpec) := [
  .j44 I S J M O R, .j44 I S J Q L O, .j44 I S K M L R, .j44 I S K M O Q, .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q L O, .j44 I S K Q L R,
  .j44 I S K R L O, .j44 I S M Q O R, .j35 I S J M O R, .j44 I T J K O S, .j44 I T J Q O S, .j44 I T K M O S, .j44 I T K M Q R, .j44 I T K M R S,
  .j44 I T M Q O S, .j44 I T M Q R S, .j44 I T M S Q R, .j35 I T J O Q S, .j44 J R M Q K M, .j44 J R M Q L O, .j44 J S Q R L O, .j44 K R M Q L O,
  .j44 K R O Q L O, .j44 K S M O L R, .j44 K S M Q L O, .j44 K S M Q L R, .j44 K S M Q O R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S Q R L O
]
private def spT69 : List (OrigSpec) := [
  .j35 K S M L O Q, .j35 K S M L O R, .j35 K S M L Q R, .j35 K S Q L O R, .j44 K T M O O S, .j44 K T M O R S, .j44 K T M Q O R, .j44 K T M Q O S,
  .j44 K T M Q R S, .j44 K T M R L O, .j44 K T M R L S, .j44 K T M R O S, .j44 K T M S L O, .j44 K T M S O R, .j44 K T M S Q R, .j44 K T O Q L R,
  .j44 K T O Q R S, .j44 K T O R L S, .j44 K T O S L R, .j44 K T Q R L O, .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R,
  .j44 K T R S L O, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S, .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S
]
private def spT70 : List (OrigSpec) := [
  .j44 L S M Q O R, .j44 L T M Q O S, .j44 L T M Q R S, .j44 L T M S Q R, .j44 L T O Q R S, .j44 L T Q R O S, .j44 M S Q R O R, .j44 M T Q R O S,
  .j44 M T Q R R S, .j44 M T Q S O R, .j44 M T R S Q R, .j35 M T Q O R S, .j35 M T S O R S, .j35 M T S Q R S, .j44 O T Q R R S
]

private def origSpecsT : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spT0) (.leaf spT1)) (.node (.leaf spT2) (.leaf spT3))) (.node (.node (.leaf spT4) (.leaf spT5)) (.node (.leaf spT6) (.leaf spT7)))) (.node (.node (.node (.leaf spT8) (.leaf spT9)) (.node (.leaf spT10) (.leaf spT11))) (.node (.node (.leaf spT12) (.leaf spT13)) (.node (.leaf spT14) (.node (.leaf spT15) (.leaf spT16)))))) (.node (.node (.node (.node (.leaf spT17) (.leaf spT18)) (.node (.leaf spT19) (.leaf spT20))) (.node (.node (.leaf spT21) (.leaf spT22)) (.node (.leaf spT23) (.node (.leaf spT24) (.leaf spT25))))) (.node (.node (.node (.leaf spT26) (.leaf spT27)) (.node (.leaf spT28) (.leaf spT29))) (.node (.node (.leaf spT30) (.leaf spT31)) (.node (.leaf spT32) (.node (.leaf spT33) (.leaf spT34))))))) (.node (.node (.node (.node (.node (.leaf spT35) (.leaf spT36)) (.node (.leaf spT37) (.leaf spT38))) (.node (.node (.leaf spT39) (.leaf spT40)) (.node (.leaf spT41) (.node (.leaf spT42) (.leaf spT43))))) (.node (.node (.node (.leaf spT44) (.leaf spT45)) (.node (.leaf spT46) (.leaf spT47))) (.node (.node (.leaf spT48) (.leaf spT49)) (.node (.leaf spT50) (.node (.leaf spT51) (.leaf spT52)))))) (.node (.node (.node (.node (.leaf spT53) (.leaf spT54)) (.node (.leaf spT55) (.leaf spT56))) (.node (.node (.leaf spT57) (.leaf spT58)) (.node (.leaf spT59) (.node (.leaf spT60) (.leaf spT61))))) (.node (.node (.node (.leaf spT62) (.leaf spT63)) (.node (.leaf spT64) (.leaf spT65))) (.node (.node (.leaf spT66) (.leaf spT67)) (.node (.leaf spT68) (.node (.leaf spT69) (.leaf spT70)))))))

private def rsT0 : List (List Lit × List Cid) := [
  ([P O Q S,N K M S,P Q S T],[a1,a0,a6,a5,a3,a2,a4,d I Q,b9,d5,b6,b4,a8,f4,c5,f I R,b7,i2,f E O,f I I,u1,m8,h5,w1,c L B,g S G,m0,i0,i8,g5,a I I,t5,h M K,f G O,a I G,f8,b E B,g R S,c S B,d E A,i Q I,i K Q,i L Q,f B I,h L D,l2,y7,e K D,t6]), ([P E F I,P D F L,P B D G,P Q S T,P O R S,P R S T,P O Q T,P E F K],[a1,a0,a5,a3,a2,a4,d5,b6,b4,a8,b0,f4,q0,d8,f I S,b7,b K S,b R T,e2,h5,f G F,b E J,b R S,i0,m9,a Q R,f F I,f I J,c S F,g S E,d F Q,f F O,d E K,f I F,i M G,i Q J,b F G,z4,e L K,q8,g G S,d D L,u1,l3]),
  ([N A B D,N B D F,P O R S,P R S T,P O Q T,P Q S T],[a1,a0,a6,a3,a2,a4,a A Q,f9,t6,b6,a D S,i4,a8,b0,g D O,a B A,b K S,i2,g R M,w9,b A S,a E D,c D J,i R L,l5,u2]), ([N D E G,N J M O,P O R S,P R S T],[a1,a0,a4,c8,c L B,g E J,f I J,m9]),
  ([P G M O,P O Q T,P O R S,P R S T,P Q S T,N O Q S],[a1,a0,a6,a5,a3,a2,a4,f I J,b9,c8,b6,h6,a8,b F K,b0,f4,f I F,b7,e G F,e R L,f A D,n5,f G F,f F O,d F A,m9,i R O,i M J,g E E,g F I,d8,d J K,f D F,m1,h S F,x5,e2,g1,f T E,f9,y7,f M D,h L M,c M M]), ([P B D E,P A B D,P K M T,P D E G],[a1,a0,a3,a2,y7,a8,b0,e F F,h L F,n6,d2]),
  ([N B D E,N J M Q,N L O R,N G K O],[a1,a0,a6,a5,a3,a2,a4,b6,b4,m1,t5,d B E,b F K,b0,b F I,d8,m0,h5,u1,i0,l3,q8,d D L]), ([P L O Q,P B D E,N L O R,N B G J,N G M Q,P O Q T],[a1,a0,a4,b9,h A F,y8,c M K,f G D,f R T]),
  ([P O Q T,P O R S,P Q R S,P R S T,P Q S T,P O S T],[a1,a0,a6,a5,a3,a2,a4,b9,b6,b4,i3,a8,b0,f4,c5,f I S,b7,b R T,y8,h5,f G F,b R S,b S D,i0,g R F,i R O,f F I,f F L,i R K,i R Q,c S I,f E Q,w1,i8,h M L,h M M,x5,g6,e2,g S E,g1,d F Q,f F O,d E K,f I F,i M G,i Q J,z4,b L R,e Q L,i R S,b L Q,i R R,i R M,i5,i6,d F D,l2,x0,i R T,m8,h M G,f8,f B I,g R T,i K R,c O D]), ([P K M T,P B D F,P O R S,P E F I,N F I O,N K M S],[a1,a0,a3,d I Q,b9,b6,a8,c5,e Q L,i6,l2,c O D,f B I,i K R]),
  ([P B D F,N F I O,P O R S,P R S T,P K O Q,P E F I,N K M S],[a1,a0,c0,a3,i S B,b6,a8,i Q J,n5,b E D,e Q M,b D L,i6,f F D,c O D]), ([N G M O,P I L O,P O R S,P R S T,P B D E,P F L O],[a1,a0,a6,a5,a3,a2,a4,f I L,b9,b4,a8,b0,c L B,c S I,m0,y8,f E Q,i R G,a I I,w1,f F L,a I G,i8,h M K,h M L,h M M,f8,x5,g6,g S D,e2,g S E,d F Q,i S D,t6,i R R,i Q J,d E K,e F G,g S K,n6,d2]),
  ([P A B D,P D F K,P F K M,P J M O,P B D E,P D E G],[a1,a0,a5,a3,a2,d R B,a8,b0,f4,b7,h D M,e F K,g E R,n6]), ([N D E J,N E G O,P R S T,P O R S,P J M O,P D E G,P A D J,P D F K,P F K M],[a0,a5,a2,f I M,a I O,a B Q,g E R,d2,f4,c R L,g F D,e D S,h D M,a M I,b3,i G J,i I G,i M S,h E K,c R J]),
  ([P E F I,N B D F,N O Q T,P R S T,P O R S,P G M O,P B D E,N M Q R,P I L M],[a1,a0,a5,a3,a2,a4,b2,f I J,b9,d5,b6,h6,a8,b F K,b0,f4,c S L,f5,d3,d F I,v8,c5,d8,b E B,f I F,b7,i2,b G A,c F L,g2,b A D,m9,c9,f G Q,w9,c D R,e6,x6,c F Q,e Q S,f G I,b M J,a7,f R F,i S F,f J M,n0,i M D,f J E,e A K,d4,d D S,u3,f T L,c D E,i S G,e I T,h F S,h F T,d D J,c A Q,i M S,i O L,i G J,h D E,d T Q]), ([N B D F,P G M O,P B D E,P O R S,P R S T,N O Q T,P I L O,N M Q R],[a1,a0,j2,a6,a5,a2,a4,a D R,f I J,b9,h6,b F K,b0,f4,d F I,v8,c5,f I F,b J J,n5,i S I,a F I,u2,f1,a F G,l5,a E K,f9,l4,g E F,g E K,a B O,d R A,d R B,y7,i R R,e D I,h B R,h L T,i Q G,h S G,d J K,c F Q,h S F,i S F,c F O,c R K,d A G,g F L,d R K,d2,x7,i O L,d E O,h E K,h G R,e5,d R S,a D M,g M I,f M F,u4])
]
private def rsT1 : List (List Lit × List Cid) := [
  ([N E G Q,P F J M,P B D F,P G M O,P O R S,P R S T,N E G O,P E J K,N O Q T,P J L R,P E F M],[a1,a0,a6,a5,a2,a4,f I J,b F K,b0,f4,b R O,f I F,h4,h B R,n5,d O O,h S F,x7,x5,i O L,e2,o3,g1,h F B,h G O,f S S,e S A,g B G]), ([N J M O,P E J K,P B D F,P G M O,N O Q T,P R S T,P J L R,P O R S,P B D E],[a1,a0,a6,a2,a4,d M T,f I J,i R O,c8,b6,b0,z5,b O O,b R M,d F A,m9,a G R,b G A,b O S,g E E,d8,a7,e J O,d J A,f1,i S K,b3,i I G,h E K,h R D,o3,x5,i M S,e2,b G I,g1,b G Q,e K J,i O B,b L F]),
  ([P D E G,P E J K,P R S T,P J M O,P O R S,P E G Q,P A D E,P B D E,P G O Q],[a1,a0,a3,a2,b3,e B G,a8,b0,i I G,b7,h E K,i G J,o3,i M S]), ([P E J K,P B D F,P R S T,P B D E,P O R S,P G M O,N O Q T,P J L R],[a1,a0,j2,a6,a5,a3,a2,a4,f I J,i S L,a R F,c8,b6,a8,b0,f4,v8,g R R,o7,b7,i2,c4,h D M,i B L,f R G,l2,g2,f1,i S M,g E K,u5,l4,f J G,f R E,d T L,d T Q,c L G,i I G]),
  ([P J M O,N F K R,P G M O,P F K M,P B D F,P I K M,P D E J,P R S T,N G Q T],[a1,a0,a6,a5,a3,a2,a4,b9,b6,a8,b0,f4,c5,b7,e Q S,i G J,i6,i M S,l2,c O Q,g2,f T F,f1,e A K,n3]), ([P E G Q,P D E J,P R S T,P Q R S,P G M O,P B D E,P B D F,P O R S],[a1,a0,a6,a5,a3,a2,a4,f I J,b6,a I B,a8,b0,f4,a Q T,a R A,b O O,b R O,d F I,v8,b K S,e I M,i2,b G A,b O S,e K G,a I S,d A D,b A S,a7,z6,g6,i I G,h E J,i S Q,c R K,d A G,m9,a J L,u6,f T A,d8,z7,b L F,e A K,f1,i O B,n3,f O E,d A E,e B F,g D L]),
  ([N J M O,P D E J,P R S T,P O R S,N O Q T,P G M O,P B D E],[a1,a0,a6,a3,a2,a4,d M T,f I J,b6,a8,b F K,b0,d A G,m9,f I F,e I M,f T A,d8,n5,a G I,e A K,f1,a G G,n3,f L T,e Q M,w2,i O L,e B E,d A E,g D D]), ([N L O Q,P B D E,P R S T,N O Q T,P O R S,P Q R S],[a1,a0,a6,a5,a3,a2,a4,d G G,d L T,i Q R,b9,b6,a8,b0,f4,i S E,c5,d J K,b7,b K S,b F K,z5,f I J,b E K,f I F,x0,d F I,v8,f G Q,i S J,i S O,d2,a I B,i S R,i S S,e K G,b M K,e Q S,b A S,b M J,i6,g6,e I T,l2,h F Q,g2,f1,n3,e A K,f T F,c O K,c O Q,h B M,i O L]),
  ([P E F I,N B G J,N O Q T,P R S T,P O R S,P G M O,P B D E,N M Q R,P I L M,P I K M],[a1,a0,a4,i S I,b9,b6,g2,c5,i6,l2]), ([P B D F,P J M O,P Q R S,P B D E,P O R S,P R S T,N O Q T,P J L R],[a1,a0,j2,a6,a5,a3,a2,a4,f I M,i S T,h0,a8,b L B,b0,f4,b R O,c S I,d F I,v8,i9,f F Q,b K S,i S O,b J J,e Q M,d2,i T A,a I B,i S R,f1,e K G,n3,b A S,e A K,g6,f T F,h B M,c O K]),
  ([P J M O,P B D E,P O R S,P R S T,N O Q T,P Q R S,P O S T],[a1,a0,j2,a5,a3,a2,a4,f I M,i S T,b9,d5,h0,h6,a8,b L B,b0,b R O,c S I,v8,c5,i9,b7,b J J,e F G,e Q M,f G I,n0,i T A,i M D,l5,d J K,i T B,a E M,f9,l4,n6,g E K,d2,d R B,x7]), ([P G M O,P E J K,P B D E,P O R S,P R S T,N O Q T,P K O Q,N J M O],[a1,a0,c0,a6,a3,a2,a4,f I J,i R O,i S S,b9,c8,b6,h6,a8,b F K,m9,v8,a J G,b D I,f I F,d8,n5,l5,f1,x7,d R B,b3,f9,i G G,i S L,i Q G,d J K]),
  ([P E J K,P B D E,P R S T,P Q R S,P Q S T,P O R S,N O Q T,N J M O],[a1,a0,a6,a3,a2,a4,i S T,i R O,b9,b6,b4,h0,i3,d B D,b0,f I S,i9,o7,h5,e I M,y8,i T E,g R F,c S I,g S K,g S L,i R F,n5,a J K,f D S,f I F,i Q J,c M K,i M G,h M I,b L R,i R R,h A F,f E E,x5,b L Q,x0,f B R,d F D,c9,g1,e T A,i5,f9]), ([P K O R,P B D E,P L O Q,P Q R S,P R S T,P D E J,P Q S T,P O R S,N K M Q],[a1,a0,a3,i Q J,i M G,t7,b9,b4,a8,b L R,f I S,b7,e Q L,b L Q,y8,z4,e I S,d A I,h A S,x0,c M K,i B I,f R T]),
  ([P B D E,P O R S,P R S T,P Q S T,P Q R S,P O S T],[a1,a0,a6,a3,a2,a4,i S A,b9,d5,b4,h0,a8,b0,i S T,i T D,c5,f I S,i9,i R O,i T F,y8,a E D,d2,a I B,i S S,e T I,c S I,b A S,i R F,g6,f F I,g S E,i T G,c O K,m5,e F G,e Q M,i B G,n6,n0,e L O,x0,d4,d F K,h7,g S I,x6,g F J,g2,f9,f1,f T F,n3,e A O]), ([N F I L,P K O Q,P A B D,P O R S,P E F I,P M Q T,P Q S T,P L O Q,P B F L,N L O R],[a1,a0,a3,a2,a4,a F T,d D L,b9,c8,b6,a8,b0,c5,d8,b7,f F I,l3,i J M,e F O,f A A,z4,i G K,g2,l6,m2,i M G,l4,d S O,x6,g L L])
]
private def rsT2 : List (List Lit × List Cid) := [
  ([N G M O,P E F I,P R S T,P Q R S,P A B D,P O R S,P Q S T,P E F L,P E F K],[a1,a0,a5,a3,a2,a4,b9,b4,h0,a8,b0,c S I,g S E,m0,f I S,i2,i R F,d F Q,u1,c J B,y8,f F I,i T J,b O A,g Q T,f5,i B I,d L O,x0]), ([N G Q T,N F I K,P R S T,P D I K,N D G O,P J M O,P O R S],[a1,a0,a3,a2,i I G,a8,b0,g M S,b7,d D J,i G J,i M S]),
  ([P O R S,P O S T,P Q R S,P Q S T,P R S T],[a1,a0,j2,a6,a5,a3,a2,a4,i S A,i T I,b9,c8,b6,a8,b0,f4,i4,m1,c E Q,t5,c5,b7,d8,g R O,i T K,b E K,b F K,z5,f I J,f G Q,f I F,b G A,x0,d F I,m9,v8,c9,e F K,e T R,g2,b M J,l6,e6,x6,l4,f K R,m2,c B A,d S K,i T L,d S O,g L L,g L T,i O L,f S J,d D J,d T D,g O F]), ([P J M O,P I K R,P F K M,P A B D,N J Q R,N F K L,P Q R S,P R S T,P B F I,P M O R],[a1,a0,a5,a3,a2,b9,c8,b6,b R Q,a8,b0,c5,b7,e F K,i D G,l6,f K R,d0,f A L,l4,c B A,g L T,g O G,f S J,f O O]),
  ([P E F I,P A B D,P I K O,P O S T,P Q R S,P R S T,P G Q T,P F K O,P G M O,P F K M,P M O R,N K R S,P I L M,P I K M],[a1,a0,a6,a5,a3,a2,a4,b Q Q,b9,b6,b R Q,a8,b0,g2,f5,d J B,c5,d8,z5,i2,d D J,b E G,b A D,e6,l2,x0,f G R,g6,d S D,w9,c9,i T O,c F Q,d J Q,g S R,g I G,f A F,a S J,a L F,a S I,m2,d S O,g L A,n1,y7,d R R,h L O,g G F]), ([P D I K,N D E M,P A B D,P B D E,P G M Q,P Q R S,P R S T,P M O R,P A D E,P G Q T,P I K O,P J K R,N J M O,P I K M],[a0,a4,g G I,g I J,g E K,d R B,y7,h F G,h M A,d0,a D O,f O L,f M F,g M K,u4]),
  ([N J M O,P A B D,P O S T,P G M O,P B D E,P Q R S,P R S T,P M O R,P A D E,P G Q T,P I K O,P J K R,P I K M,P E I K],[a1,a0,j2,a5,a2,a4,g S T,c8,b R Q,b0,g R R,d R K,z5,d2,x0,h G Q,d R R,i T R,l4,d S T,f K K,d J Q,f M S,e G I]), ([P A B D,P I K M,P Q R S,P R S T,P M O R,P O S T,P G M O,P G Q T,P I K O,P F K O,P F K M,N K R S,P I L M],[a1,a0,a6,a5,a3,a2,i T Q,o3,b9,b R Q,a8,b0,u2,f1,m1,c5,b7,d4,g T E,i T S,e F K,i D G,n6,f D M,d2,h D M,a R T]),
  ([P J M O,N A B D,P I K O,P F K M,N K R S,P M O R,P B K M,P R S T,P F L M,P E K M,P D L M,P G M Q,P Q R S],[a1,a0,a6,a5,a3,a2,b Q Q,b9,d5,i4,b R Q,i3,a8,b J R,b L B,b0,d J B,c5,b E D,b7,b E G,b E L,e Q S,e T R,i D G,f G R,n0,c A D,e S A,f A T,f D M,d4,n7,a G K,h Q L,h D M,b B F,a R T,b A S,d2,g6,g A K,h G D,h G F,c O Q,d D J,f T F,g F J,f9]), ([P D E J,N D G M,P R S T,P M O R,P G M O,P B D E,P F K O,N J M O,P Q R S],[a1,a0,a6,a5,a2,a4,b6,a I B,b R Q,b0,z5,b K S,x0,g F M,b A S,g6,g S R,u6,f T A,c9,g B Q,g D M,d8,e B F,f1,a B J,f L T]),
  ([N E F I,N B G Q,N M Q R,P J K R,P D F M,N B G M,N A B D,P I K O,N J M O,N D E I],[a0,a6,l5,c J T,f9,h M Q,g A R,f T E,h S J,g1]), ([P D I K,N A B D,P I K M,P J K R,P I K O,N J M O,P Q R S,P R S T,P M O R,P G M O,P F K O,P G Q T],[a1,a0,a6,a5,a4,g I J,a L T,b9,b6,i4,g E F,b R Q,g E K,c5,z5,a E D,z6,x0,n7,h B R,j A B,g G L,a J G,d2,h F B,e S A,a G K,j A D,d8,g2,c9,c D R,g A T,f J E]),
  ([P E F I,P A D J,P F K O,N J M O,P Q R S,P R S T,P I K R,P E I K,P G Q T,P B D E,P G M O,P O S T,P I L M,P I K M],[a1,a0,j2,a5,a3,a4,a O E,b6,d M S,d B D,g2,g R R,g R O,d8,z5,a Q G,l2,d J Q,x0,w9,e G I,c9,z6,a D J,h E S,f K T,d0,c B Q,f Q D,g I G]), ([P G Q R,P D K O,P O S T,P B D K,P B D I,P E M Q,P R S T,N J M O,P A D I,N O R S,P E J K,P A D F,P F O Q,P F J Q,P G M Q,P Q R S],[a1,a0,a6,a3,a2,a4,e M M,d0,e S A,f E G,c8,i3,b0,b Q M,a D O,f Q B,a G K,o3,f M Q,g1,f T M,d J Q,f T R,e2,h S J,f J G,f J J,z8,f O T,d T J,g A E,i A S]),
  ([N K O Q,P G Q T,P O S T,P R S T,N O R S,P Q R S,P G M O,N K Q S],[a1,a0,c0,a6,a5,a3,a2,a4,b Q K,d J B,b9,c8,b4,c J M,c R O,d A O,d F Q,d L E,i3,a8,b0,f4,d O K,b Q M,c5,j0,a G Q,a M K,a S K,b B Q,b B T,b J L,b J R,b D I,b E G,i2,z5,o3,a M L,b D A,b K E,f G R,x0,i T T,i4,j A A,j A E,a L B,a L R,a M E,c A F,u5,c Q R,c A E,c D E,a M D,f R E,n7,c A K,j A B,a J G,d2,d4,h G Q,j A F,l5,c J T,a B S,h R S,h S M,j A G,h E S,h R E,d T Q,e M S,c A L]), ([P I K O,P I K M,N E F I,P G Q T,P K O Q],[a1,a0,a6,a3,a2,a4,b9,c8,u2,f1,c J T,i3,a8,b0,c5,h Q D,i2,d4,e M S,h D E,c A L,b3,d T Q,g E K,f R E,l4])
]
private def rsT3 : List (List Lit × List Cid) := [
  ([P E G Q,N B E J,P G Q T,P I K M,P B D E],[a1,a0,a3,a2,a4,z6,b9,c8,a8,b0,g E K,c5,i2,u5,l4,f J G,f R E,d T Q]), ([P I K M,P B D F,N O R S,P G Q T,N G Q R,N M Q R,P E J K,P G M O,P O S T,N E F I,P K O Q],[a1,a0,a6,a3,a2,j A J,a R F,b4,a D T,f8,a8,b0,b I S,d L G,d K F,i D D,d I T,i M R,b S D,f D O,b O Q,e G I,e R O,f M S,f T M,j A K,c L I,h D D,h F E,a G R,h8,e J S,b R I,d M A,h R F,b R G,f O A,c E K]),
  ([N A B D,P E J K,N O R S,N G Q R,P G Q T,N M Q R,P G M O,P O S T,N E F I,P K O Q],[a1,a0,a6,a3,a2,a4,c8,b4,u2,f1,f8,i3,a8,b F K,b0,l5,b F L,f9,i0,j A L,b J R,h7,d L G,h4,i D D,b3,i1,g E M,i D J,d M A,g I E,h M O,c A G,f B M,h Q I,z8,e M S]), ([P E G Q,P A B D,P G Q T,P F I L,N G Q R,N O R S,N M Q R,N B E J,P B D E],[a1,a0,a6,a3,a2,a4,a A O,d R B,j A K,c I M,b4,i3,a8,b0,d T Q,b J R,h7,o7,g E M,d L G,a S A,u4,i D D,a Q L,c I B,i D J,d M A,h M O,f B M,h Q I,q1,e E D]),
  ([P E J K,N G Q R,P R S T,P G Q T,N O R S,N M Q R,P J O Q,P G M O,P O S T,N E F I,P K O Q],[a1,a0,a6,a3,a2,j A M,d5,b4,h6,f1,m1,f8,i3,b0,a A L,e A A,j A O,c L I,h D B,h4,y7,i R R,d K F,h8,h L B,i Q G,h F E,d M A,h R F,g A A,c J K]), ([N G Q R,N E F I,N M Q R,N O R S,P K O Q,P G Q T,P R S T,P J O Q,P G M O,P O S T],[a1,a0,a6,a3,a2,a4,j A Q,b9,b4,u2,f1,m1,f8,i3,a8,b F K,b0,d2,c5,j0,l5,i2,a I D,d4,a I S,e2,b3,h D E,h E L,d L G,a T L,i D D,u7,d A B,h M O,a M R,e G B,e R J,d M A,a D I,h F F,h R K,i D J,h8,n6,u8,f L J,f F I,f9,c M L,f S D,i Q M,c O R,h B O]),
  ([P K M Q,P B D F,N J Q R,N O R S,P F I L,N J M O,N B G Q,P O S T,N A G Q,P A D E,N F G Q,N E G Q,P J K Q],[a1,a0,a6,a3,a2,b L F,b4,a8,b0,j0,f F I,f Q K,g B I,h4,h Q I,f L K,f S F,d2,c E D,g1,c O R,f Q A,f Q G,g A O,h M R,d M A,h G J,h R T,c M L,u8,i Q M,h B O]), ([N B D I,P I L O,N E G Q,N D F M,P I K M,N A B D],[a6,a5,a2,c A F,c A G,f4,g E F,g G M,h B R]),
  ([N A B D,N B G M,N M Q R,N E G Q,P O S T,P K O Q,N F G Q,P F I L,N J M O,N O R S,N J Q R,N B G Q,N A G Q,P A D E,P J K Q,N D F I],[a1,a0,a6,a2,a4,b L T,f9,c M S,b9,c8,b4,c J S,b0,j A S,h Q A,c5,h7,h8,d K F,d M A,b M F,h M R,f T E,a I B,g1,d2,e2,h Q J,f T M,x5,d I T,h S K,i O A,g A R,j A T,z8,y9,f T I,c9,u5,i A Q,f J G,d T J]), ([N E F I,N J M O,N O R S,P K O Q,P O S T,P Q R S,P R S T,P G Q T,P G M O],[a1,a0,a6,a5,a3,a2,a4,d O A,b E M,b9,c E J,c8,b4,u2,f1,m1,f8,d M S,i3,b F K,b0,i B M,c5,l5,z5,b F S,b E T,x0,f I G,f G R,d J A,b L T,j A R,d0,e S A,f A T,f D M,a D L,a D O,f Q J,a G K,d K F,j B A,a A L,n6,l6,f M D,d2,l4,c M O,h4,x7,f O S,h7,h8,d I T,g E F,g E K,b M F,d M A,i O A,a F L,y7,h M O,h L E,e2,h S K,c G O]),
  ([P E J K,P B F I,P A B D,P D E G,P J M Q,P M Q T,N D G M],[a1,a0,a2,b6,b0,o7,g F F,h L G,n1,y7]), ([P I K M,P F L O,P A B D,N A G J,P D E G,P J M Q,N D G M,P O S T,P G Q T,N I K O,P E F I],[a1,a0,a6,a2,a4,b9,c E F,c8,b6,b0,g2,c5,l6,g F O,c I R,d D F,l4,m2,f F R,d S O,g L K,i O A,j B D,d2,g S O,n6,t5]),
  ([P I L O,P K O R,N D G M,P Q R S,N J M O,N A G J,P A B D,N E G Q,N M Q R,P O S T,P G Q T,P E F I,N O R S,N J Q R],[a1,a0,a6,a2,a4,c E G,c E F,d5,b6,b4,b0,a Q G,q0,d8,h B D,j0,e2,c9,i J S,i J T,b K E,g1,d G I,n8,f5,f K M,c F L,w9,j B E,h7,h4,c D Q,d2,n6,t5,g S O,g S S,i D D,f Q F,d0]), ([N E G Q,P A B D,P G Q T,P O S T,P E F I,N M Q R,N O R S,N D G M,P Q R S,N J M O,N A G J,N J Q R,P K O Q],[a1,a0,a2,a4,c E G,c E F,c8,d5,b6,b4,b0,a L G,l6,q0,f L A,j0,b K S,g R M,b A S,c D J,h B M,d F R,j B F,c G A,d M A,h8,f F I,h4,t8,c I S,d D K,d D M,m2,i Q M,d S O,g L M]),
  ([N E J K,P A B D,P G Q T,N D G J,N A E F,P E G Q,P E F I],[a1,a0,c I M,d2,b6,t8,a I Q,a I R,a J F,a F M,a J E,d T Q,d S O,a A T,m2,c A S]), ([N F I L,N D E J,P B F J,P E G Q,P G Q T,N B D F],[a1,a0,a3,a2,a4,c F L,b6,a8,b0,i2,w9,b3,z6,f J O,n1,c A S])
]
private def rsT4 : List (List Lit × List Cid) := [
  ([P A B D,N I M O,N O R S,P E F I,P G Q T,N D G M,P Q R S,P R S T,P O S T,N M Q R,N J M O,N A G J,N J Q R,P K O Q],[a1,a0,a2,a4,c E G,j B G,d5,b6,b4,b0,a L G,f D M,q0,f L A,h5,e2,j B I,i0,c J A,g1,g F F,f K M,j B J,q8,f5,i D J,b K D,d M A]), ([P F I L,P E J K,P R S T,P Q R S,N O R S,N M Q R,N I M O,P E F I],[a1,a0,j2,a2,a4,b4,b0,f5,o7,b J J,b K D,a S A,h7,d M A,a Q L,h4,q8,f D M,i D J]),
  ([P E G Q,N B E J,P D F J,P G Q T,N F I L,P B F J,N D E J,P B D E],[a1,a0,a3,a2,a4,j B J,b6,a8,b0,f R G,i2,c B M,x8,f J F,d T Q]), ([P E J K,N A B D,N B G M,P E F I,N O R S,N M Q R,P K O Q,P G Q T,P R S T,P Q R S,N I M O,N D G M],[a1,a0,j2,a6,a2,a4,j B L,a R F,d5,b6,b4,i4,b0,g R R,q0,e I M,f T M,e2,c J A,g1,j B M,h4,x7,h7,h8,g2,d G I,c D R,l2,f J E,f R G,u3,t6,g I D]),
  ([P L O R,N E G Q,P O S T,N F I L,N D E I,N J Q R,N I J Q,N M Q R],[a1,a0,a3,a2,i J T,b4,a8,b0,w3,d D M,j0,h8,d D K,f F I,h D F,i Q M]), ([N J M O,P G Q T,N O R S,P O S T,P K O Q,P R S T,P Q R S,P G M O],[a1,a0,a6,a5,a3,a2,a4,d O A,b E M,j B B,b9,d5,b6,b4,d M S,a8,d B D,b0,i B M,c5,d8,j0,z5,b E T,b J F,d J Q,x0,f G R,b J E,e G I,e R O,f A F,c9,a D J,a G D,a L G,j B K,i4,j B O,n0,d2,t8,e1,a I Q,u6,d D K,z6,g S Q,a R O,h B D,f T D,j B Q,d G I,g S S,a I G,t6,i6,l2,c O B,c O E,g2,h B G,h7,i L L,f F I]),
  ([P E F I,P K O R,N J Q R,N K O S,N E G Q,P I K M],[a1,a0,a4,b6,g2,h B D,d D F,i J S]), ([P G Q T,P G M O,P Q R S,P R S T,P O S T,N O R S,N K Q S],[a1,a0,a6,a5,a3,a2,j A I,d J B,i3,a8,b0,f4,d O K,j B R,b E G,b7,z5,b L A,f G R,e F K,f G I,i D G,f F R,d F J,d K Q,e S A,f A T,f D M,a G K,h Q J,x7,b A T,d2,b A S,g6,h B M,c O L,d F R,f T F,z0,u2,m1,l5,n6,f9]),
  ([P G M O,P O S T,P R S T,P Q R S,P Q R T,P Q S T],[a1,a0,a6,a5,a3,a2,a4,i T M,b9,c E J,c8,b6,b5,a8,b F K,b0,f4,d O K,b F L,b7,z5,b G F,b F M,b F Q,f I G,d J A,f G A,j B T,b I I,i G R,i G T,i I B,i I D,i D G,d I T,o3,d F B,d J Q,i D D,f L R,g E E,g E J,d8,d F R,i O M,u2,f1,m1,d J M,l5,a B M,e D I,j A B,d2,h F B,a D F,d R B,f O E,e E R,f9,e B F,h I S,g D M,i A A,f T E,x5,g1,e2]), ([N E F I,N G Q R,N G M O,P J K Q,P O S T,N M Q R,N O R S,P E G Q],[a1,a0,a6,a3,a2,a4,b9,b4,u2,f1,m1,f8,a8,b0,a R A,c L B,c5,l5,b7,i D B,a G R,d R B,b3,d4,f9,i G I,g S I,e J L,i Q D,d L G,h M K,d J G,i D D,d M A,h M L,d I T,i D F,i L S,h8,x5,i O F,n9,f B M,i G L,f S A,g1,c O T,e K J,h R Q]),
  ([N G Q T,P E F I,P O S T,P E G Q,N G M O,N O R S,P R S T,P K O S,P J M Q,P M R T],[a1,a0,a6,a3,a2,a4,i G R,b9,d5,b6,b4,a8,b0,c L B,g S D,c5,f B E,b F I,b7,i G I,d E B,h5,i G K,i G L,i Q D,i0,i O A,d K A,q8,e F B,n9,i I F,d D M,f R L,h E D,i J R,d G I,g S A,a I I,c A O,t5,a I G,f K Q,d R B,c I L,t6,i L I,i6,f B F,l2]), ([P E G Q,N O R S,N G M O,P O S T,P R S T,P Q R S],[a1,a0,a6,a3,a2,a4,f D M,d5,b6,b4,i3,a8,b0,a Q T,c I D,c L B,g S B,i D B,f E G,a J F,a T I,b O S,a J E,w1,d J A,i8,j D B,h M M,q0,d8,g S D,g6,e2,c9,g S E,d F R,i D D,d E L,i O F,j D D,d T Q,b3,z6,a B L,c B F,i4,a B K,m0,d S O,a A T,d G I,c A T,h8,m2,x1]),
  ([P K M Q,P L O R,N J M O,P O S T,N E G Q,P G Q T,N O R S,P Q R S,P E F I,P K O Q,P A B D,P R S T],[a1,a0,a3,a2,a4,f J A,b6,a8,b0,c S L,h B D,e F B,x1,h4,i B D,t8,f G R,i J T,j B G,c I S,d S G,m2]), ([N B D E,P A B D,P O S T,P E F I,P Q R S,P R S T,P G Q T,N O R S,N G M O],[a1,a0,a6,a5,a3,a2,a4,j D E,c8,b6,b4,h0,c E Q,t5,c E T,a8,b0,c S J,g S D,d8,f I T,g S E,m0,b7,d F Q,u1,d G I,h5,f G I,i0,j D F,h8,f G J,x0,l3,g T Q,i B J,c J E,q8,a G A,d D M,d D Q,i Q D,e F F,e T M,i G E,l6,m2,c G A,d S J,g K G]),
  ([P M Q R,P A B D,P B D E,P J K Q,P Q R S,P R S T],[a0,a3,a4,e G R,x0,a8,h A B,f Q Q,d2,n6]), ([P A B D,P G Q T,P Q R S,P O S T,P E F I,N O R S,P R S T,N G M O],[a1,a0,a5,a3,a2,a4,j D E,j D G,b9,d5,b6,a8,b0,c I D,c L B,c S J,c5,q0,d R G,d8,b7,a E A,d Q T,i R R,e2,d4,f G I,d S O,i Q K,g S I,c S E,d E M,d L E,b E E,j D I,f G R,c S L,c9,a L J,j B G,e F B,e F G,e F O,d E L,i O A])
]
private def rsT5 : List (List Lit × List Cid) := [
  ([P A G J,P J M Q,P O S T,P K O Q],[a1,a0,a3,a2,a8,b0,e F G,b7,e F B,d I T,e F O,i O A]), ([N K M Q,N J Q R,N G M O,P O S T,N O R S,P E F I,N E G Q,N A B D,N M Q R],[a1,a0,a6,a3,a4,d I E,h7,b9,b6,b4,i3,a8,c S L,g2,c5,d8,h8,b D S,h B B,l2,c9,d G I,h M M,m0,g6,a I I,g S E,a I G,d F R,t6,z0,i6,i O A,e R B]),
  ([N M Q R,N A B D,P E F I,P O S T,N O R S,N G M O,P Q R S,P R S T],[a1,a0,c0,a6,a3,a2,a4,j D E,d5,b6,i4,a8,b0,c S J,c S L,g S D,h B D,b7,b D J,b E O,f F B,f G R,j D L,n9,f F I,h4,n0,t8,j B Q,d D L,d G I,g S J,m0,z1,a I G,t6,i6,c O B,c O E,h B G,i L L]), ([P B G J,N B M Q,P Q R S,P R S T,N F J K],[a0,a3,a2,a8,d E I,g B M,e Q L,d E M,i Q K]),
  ([N D F I,N F I Q,P Q R S,P E F I,N K M S],[a1,a0,a4,c O F,b9,i K S,c5,g2,l2]), ([N A B D,P E F I,P Q R S,P R S T,P O S T,N O R S,N G M O],[a1,a0,a6,a5,a3,a2,a4,j D M,d5,b6,b4,h0,i4,a8,b0,g S D,e S B,x0,f I O,i R I,q0,d8,f I T,b7,d E A,g T M,f F L,e2,h5,h A A,j D Q,j D O,i0,n0,i6,t6,g F T,u1,i B J,l3,q8,w3,d D Q,g T T]),
  ([P E F I,P O S T,N G M O,N O R S,P Q R T,P Q R S,P R S T],[a1,a0,a6,a3,a2,a4,j D E,j D R,d5,b6,b4,a8,b0,g S D,j D J,q0,d8,h B D,b7,b K S,d E B,b I I,i G I,e2,h5,b E J,g R M,h F A,i D B,i Q D,i0,a Q R,b A S,c S G,g6,g S E,d F R,i D D,d E L,i G R,i O F,b F G,i G L,q8,d D M,i J R,d G I,g S A,t5,d R G,c L S,i L F,i L G,b E I,b F F]), ([P A B D,P B D E,N E G Q,P O S T,P K O Q,P L O R,P Q R S,P R S T,P D E G],[a1,a0,a2,i R R,b9,b4,b0,i Q K,i Q D,d J A,d J G,j D I,i L S,h8,j D K,h4,n6,d2]),
  ([N G Q R,N B G K,P B D E,N L O S,P L O R,N E G Q],[a1,a0,h F F,b4,c M L,i D J,f S B]), ([P K M Q,P J K Q,N O R S,P B D F,N J M O,P O S T,P A D E,N E G Q,P F I L,P Q R S,P R S T,P B D E,N L O S,P L O R,N K M S,P E F K],[a1,a0,a6,a3,h B L,d I Q,a8,d B D,h T O,h4,b E G,n9,h5,u7,d2,f G R,a M R,n3,e A G,j E A,e A R,d0,j A S]),
  ([N K M T,P B D E,P Q R S,P R S T,N O R S,P B D F,P O S T,P A D E,P F I L,N G M O],[a1,a0,a6,a5,a3,a4,i Q K,j D E,g7,b9,b4,i3,a8,c S J,c S K,d J A,i Q D,g S B,b7,b S D,d J G,a T I,f G I,b Q F,w1,i8,h M K,h M M,m8,d M A,g6,j E B,h8,e G R,x0,f Q Q,h A F,i B I,c M L,f L I]), ([N G M Q,N L O S,N B G J,P B D E,P L O Q],[a1,a0,a4,b9,h A F,d J G,c M L,i B I,f R T]),
  ([N L O S,N O R S,P B D F,N J M O,P O S T,P A D E,N E G Q,P F I L,P Q R S,P R S T,P B D E,P L O R,N K M S,P E F K,N B G J,P L O Q],[a1,a0,j E E,d I Q,b4,x0,h8,b L I,j E B]), ([P K M Q,P B D F,N E G Q,P A D E,N B G J,N K M S,P L O S,P O S T,P E F K],[a1,a0,a6,a2,h B L,d I Q,c J F,b4,h T K,h4,b7,f F I,j0,f I A,u8,d2,h5,i Q M,n3,h B O,e A G,c O R,f S D]),
  ([P O S T,P Q R S,P R S T,P Q R T,P Q S T],[a1,a0,a6,a5,a3,a2,a4,i T M,j D A,b9,b4,h0,i3,a8,b0,c L B,c S J,c S K,j D E,j D S,c5,f I T,g S B,b7,b S D,u2,f1,m1,f8,d J J,a T I,h5,f G I,f F L,l5,d4,w1,g S I,i8,d L E,h M K,h M M,m8,d M A,g6,j D T,f9,j E D,e Q L,j E F,f I A,z9,h8,x0,h A D,h O I,u8,g T O,c Q A,f R R,f S D,e7,e A J,d2,n3]), ([P B D F,N A M Q,P R S T,P Q R S,N B G J,P L O Q,N G M Q,P D F L],[a1,a0,a6,a2,a4,f S A,b9,c J F,b6,b4,h0,b0,i B I,i6,i B J,f I T,b7,a K I,f S D,d J J,h5,h A D,i0,j8,q8,f1,n3,e A J,f Q M,i Q K,c S E])
]
private def rsT6 : List (List Lit × List Cid) := [
  ([N K M T,P A D E,P Q R S,P R S T,N B D F,N G K L,P M Q R,P L O R],[a1,a0,a6,a3,a4,i Q K,e G R,x0,g7,d5,h0,a8,d J A,c D L,g T R,f I T,i2,b E G,f Q Q,h A B,a B M,b E F,f G R,f K S,a Q B,d2,f Q O,i J T,w3,g T T,d D Q,g E A,q8,f9,m1,n6]), ([P F I L,P K M T,P D E G,N B D F,N D G K,N G K L],[a6,a2,a4,g E A,c Q I,f9,i0,i R R,q8,m1]),
  ([P A D E,P M Q R,P Q R S,P R S T,P L O Q,P L O R],[a1,a0,a6,a3,a2,a4,e G R,e S B,o4,x0,f I O,b9,d5,b6,b4,h0,a8,b0,c K R,c D L,w4,d B E,i B J,f I T,i8,a B M,h5,d J J,h O I,h O F,u8,x5,g T O,e2,c E E,c Q A,j D O,j E J,j E K,b L R,e D G,e F F,b L Q,j E L,f K S,a D G,d D Q,e E T,g T T,l3,w3]), ([P K M T,N G M Q,P I L Q,N I L O,P A B D,P B F I],[a1,a0,a3,a2,c8,b6,a8,b0,e F F,e T M,i G E,l6,m2,c G A,d S J,g K G]),
  ([P M Q R,P L O Q,P R S T,P Q R S,P L O R],[a1,a0,a6,a5,a3,a2,a4,e G R,e S B,f A R,x0,f I O,j E M,c8,d5,b6,b4,h0,h6,a8,b0,f4,d B E,f1,c B E,c B G,i B J,f I T,z5,h5,d8,e2,g T Q,g S D,i0,l3,j D O,c J E,d E A,q8,a G A,h A A,d D Q,c B K,g T T,n0,c I I,i4,j E O,i Q G,i Q K,c T J,d E M,f Q Q,g M B,l6,f Q T,c G A,f Q L,g K G,g M T,d S J,i G F]), ([N G Q R,P G M R,P R S T,P A B D,P B D G,P L O S,P I L R,P D I L],[a1,a0,a3,a2,g M T,b4,a8,b0,d S O,i D B,i I F,i M I]),
  ([N I L O,P A B D,P K M Q,P Q R S,P R S T,P L O S,P I L R,P G M Q,N F I L],[a1,a0,a3,a2,c I S,c8,b6,a8,b0,e F B,x1,i B D,l6,m2,f G R,c G A,d S G,g O I,g M R,j E R,d S L,d0,g L R,f O O,u4]), ([P I L O,P E F I,P R S T,P L O S,P Q R S,P L O R,N J Q R],[a1,a0,a3,a2,a4,i J T,b6,b4,a8,b0,d8,h B D,b7,i J R,f D M,f G M,i D B,i M I]),
  ([N G Q R,P D E G,P R S T,P B D E,P L O S,P I L R,P E I L],[a1,a0,a3,a2,a4,h E T,b4,a8,b0,h E B,z6,i D B,i I F,i M I]), ([N F I L,N L R S,P Q R S,P R S T,P L O S,P G M Q,P L O R,P K M Q],[a1,a0,a6,a3,a2,d D S,d5,b6,f8,a8,b0,n9,f D L,i B D,f G R,j E T,c D S,c O A,j E S,f J M,f K F,w9,i4,n0,w3,h G G,j F A,e A R,e E K,g A K,h4,d2]),
  ([P G Q R,N K M T,P L O R,P F I L,P L O Q,P Q R S,P R S T],[a1,a0,a6,a3,b T L,d0,e S A,f A L,f D M,f E I,i Q K,j E Q,g7,b4,h6,a8,d J A,j5,h8,i Q G,b E G,f Q I,g6,g B I,g L R,h4,f G R,h B L,g E B,d2,t8,i A M,f1,m1,u7,f Q A,n6,a O M,f9,h R T,f S F,u8,c Q D,h G E]), ([N E G Q,P B D F,N G K L,N L R S,N J M R,P K M Q,P A D E,P B D E,P L O R,N K M R],[a1,a0,a6,a3,b O R,d I O,a8,d B F,d J A,h4,n9,h5,b L F,d2,a I B,e B R,n3,e K J,e A G,h R Q,f S D,u8,c Q D,h F L]),
  ([P B D F,P A D E,P L O R,N G Q R,P K M Q,N L R S,P M R S,P R S T,P B D E,P G M Q],[a1,a0,a6,a3,a2,a4,b9,b4,i3,a8,b0,d J K,i D J,b7,n9,f F J,h5,f G M,i0,f A S,j F E,i1,c M R,b3,e J L,i I F,h E F,h R A,u8,h D T,c Q D,f R R,f S D,g3,e A G,d2,n3]), ([N K M T,P L O R,P R S T,P L O S,P L O Q,P Q R S],[a1,a0,a6,a3,a4,j E Q,g7,b4,h6,a8,c S L,h8,i Q G,b7,e F B,j F B,h5,j F D,i0,i D B,i D J,i M I,i1,q8,u2,f1,m1,l5,j F F,f9,d R B,n6,h4,d2]),
  ([N L R S,P B D E,N E G Q,P K M Q,N G K L,P L O R,N K M R,P K M T,P Q R S,P R S T,P L O S,P G M Q],[a1,a0,a6,a3,j F B,d I O,d5,b4,a8,h4,i M I,b7,e F B,n9,d2,t8,f G M,n0,n6,f1,l5,j F E,f9]), ([P B D E,N E G Q,P K M T,N G K L,P R S T,P K M Q,P L O R,N K M R,P Q R S,P L O S,P G M Q],[a1,a0,a6,a3,a2,j F I,d I O,d5,b4,h6,b5,a8,h4,j0,f E M,b O J,b7,n9,x1,f F I,a Q D,d2,g6,f G B,h5,n0,i Q O,i1,f Q S,a O J,i J Q,e L J,h R L,w3,u8,h D F,h B O,d D K,c O R,q8,j E L,f1,f S D,n3,e A G])
]
private def rsT7 : List (List Lit × List Cid) := [
  ([N E G Q,N G K L,P Q R S,P L O S,P G M Q,P L O R,P K M Q,P R S T,P K M T,N K M R],[a1,a0,a6,a3,a2,a4,j F J,d I O,c8,b6,b4,a8,i4,m1,h4,j0,i M I,b7,e F B,x1,f F I,i G I,d8,t8,f G M,l6,d D K,j F B,i J R,i Q O,c G A,c I S,g L M,m2,d S O]), ([N G Q R,P L O S,P R S T,P Q R S,P L O R,P G M Q,P K M Q,P K M T],[a1,a0,a6,a3,a2,a4,b6,b4,a8,b0,i D J,b7,x1,i B D,i D B,i G I,h5,f G R,j F K,i0,i1,a J F,b3,z6,a J E,f1,i4,q8,j E T,d S O,c I S,m2]),
  ([N B D E,N D G Q,P R S T,P Q R S,P L O S,P G M Q,P L O R,P K M Q,N E J K],[a1,a0,a6,a3,a2,c8,c T L,i4,m1,a8,c T R,j0,t8,e F B,f F I,i B D,d D K,j F B,l6,f G R,i Q O,j E T,g L M,c G A]), ([N F I L,N E J Q,P R S T,P E I L,P Q R S,P L O S,P G M Q,P L O R,P K M Q],[a1,a0,a3,a2,j F B,b4,a8,b0,j0,f F I,d D K,i Q O,h D Q]),
  ([P L O S,P Q R S,P R S T,N O R S,N O Q S],[a1,a0,a6,a3,a2,a4,b R I,b R E,d5,b4,i3,a8,b0,j E Q,j F G,j0,b7,c S L,h8,e F F,e Q L,b E O,f F I,i B B,j F L,f G R,f F E,e S A,f A L,f A T,f D M,g B I,g L R,h Q I,h4,c K E,d2,j F M,n6,n0,g A K,c L T,h G B,a R K,b B O,i J T,u7,w3,a O M,j F O,h R T,g E B,u8,f9,h G E,f S F,c O R,c Q D,h B O,i Q O]), ([P B D E,P A B D,P K M Q,P D E G],[a1,a0,a3,a2,d R B,a8,b0,e F B,h4,n6,d2]),
  ([N E G Q,N B D E,P Q R S,P R S T,P K M Q,N O R S,P F L O,P E F K],[a1,a0,a6,a3,a2,h B L,t5,a8,b0,b B T,g T D,h4,d F R,a R S,g S O,a R R,i D D,c F F,f A L,j4]), ([N E J K,P E J M,P Q R S,P R S T,P G M R,P J M Q,N D G J,P E G Q,N A E F,P A B D,P E F I],[a1,a0,j B I,c D Q,c I M,b6,i I F,f O I,f B E,e B F,d K A,g D K]),
  ([P A B D,P K M Q,N F I L,P R S T,P Q R S,P F L O,P M O R,N O R S],[a1,a0,a6,a3,a2,a4,f J A,b9,d5,b6,f8,a8,b0,a T S,c5,q0,d8,b7,e F B,x1,f D L,b A S,f B M,c9,f L A,g6,c J A,g1,f K M,c F L,w9,j F R,t5,j F S,m0,e S E,b G F,i D B,i D G,g S S,j F T,e S J,n1,j B J,e6,i I F,e T E,d L B]), ([N M R S,P B G Q,N J M O,P Q R S,P R S T,N A B D,P F L O,N B G J,P E F I,N K M R],[a1,a0,a4,d L B,b9,b6,g2,c5,d8,c D R,l2,d K A,f J E,f J M,i6,a B E,t6,e B F,g I I,g D G]),
  ([N M R S,P E G Q,P E F I,N J M O,P Q R S,P R S T,N A B D,P F L O,N B G J],[a1,a0,a6,a2,a4,f D M,c J G,b9,c J F,b6,i4,b0,a Q G,c5,i D B,d L B,j G B,g2,g A J,l2,w9]), ([P D F I,P G O R,P E F I,N O R S,P F L O,P M R S,P R S T,N A B D,P E G Q,N B G J],[a1,a0,a6,a2,a4,c J F,d5,b6,i4,b0,i6,n0,i2,t6,w9,g F T,z6,i I F,b G D,h E D,g S D,d E B]),
  ([N G Q T,N D F I,P E F I,P R S T,P M R S],[a1,a0,a3,a2,a4,i I F,b9,a8,b0,h D R,c5,i G I,c O G,l2,i L K,g2]), ([P E G Q,P K M Q,P R S T,N F I L,N O R S,P F L O,P M O R,P Q R S],[a1,a0,c0,a6,a3,a2,a4,f D M,j G A,d5,f8,a8,b0,i4,q0,b7,n9,x1,f D L,f B M,b D J,i D G,n0,g1,i D A,j G D,e1,a O I,i8,f D J,b D F,a T G,d B K,j G E,f9,c B M,j G F,x8,z6,d T Q,a I Q,f J F,d2,g3]),
  ([P F I R,P B D E,P D E J,P Q R S,P R S T,P E F I,N J Q R,N E G Q],[h G A,h E M,g A K,e S A]), ([N D F I,N M Q T,P R S T,N E G Q,P E F I,N F I R,N I M O],[c O G,c O B,i L M,h B G])
]
private def rsT8 : List (List Lit × List Cid) := [
  ([P K M Q,N F I L,P R S T,P F L O,N O R S,P M O R,P Q R S],[a1,a0,a6,a3,a2,j G A,j G G,b9,b6,f8,a8,b O K,b0,i4,a T S,h B D,n9,f F I,h4,i B D,b A S,c I M,d2,f G R,g6,a E F,i K A,j G I,h B M,e M E,j G J,d F R,a M G,i6,a M F,t6,c A K,g I D,g I K,i D D,g B B,e S A]), ([N B G Q,P J O R,N K M Q,P R S T,P Q R S,P E F I,P F L O,P D F L,P E I K,N J Q R,P B D E,P E L Q,P D E J],[a1,a0,a5,a3,a2,a4,c7,g A L,a E G,g A K,t7,a8,d B G,f4,a I G,h G F,e I M,a G E,q9,m0,t8,g S O,a E T,b F T,a K I,b M B,n7,x0,f G B,h7,d D J,g F J]),
  ([N B G J,P D E J,P B D E,P E F I,N O R S,N E G Q,P I L R,P M O R,P Q R S,P R S T,N K M Q,P F L O,P I L Q,N A B D,P D F I],[a1,a0,c0,a6,a5,a2,a4,a E G,t7,b9,c J F,d5,b6,b4,b R Q,a E T,a F A,c5,b7,n0,i6,d8,j0,f R K,d4,t6,b D A,g F T,g G O,g G Q,g E D,g E Q,i8,h B R,h D I,a T G,b J D,d B J,d K F,b D R,b E T,f F E,f G R,c L T,a R Q,j G L,e S A,h E T,h F A,i D G,c B J,d E B,n3,g S D,g S Q,e A K,f T A]), ([P D E J,N A B D,P R S T,N E G Q,P F L O,N K M Q,P E F I,P B D E,N F J K,N O R S,P I L R,P M O R,P I L Q,P Q R S,P D F I],[a1,a0,a6,a5,a3,a4,d E J,j G M,b9,d5,b6,b R Q,a8,e I M,j D O,c5,d8,b7,f T S,f T T,e S B,e Q S,a G J,a G L,c9,h7,e S A,u6,e R B,g2,g S S,i O B,c B F,d A E,d D J,g D L,h E S,e B F,d4,a B G,f K I]),
  ([N G Q R,N A B D,P R S T,N I J M,N F J K,P D F I,N K M Q,P Q R S,P F L O,N D E J,N E G Q,P J O R],[a1,a0,d E J,h F E,d2,b6,g G A,o7,h F B,t6,d E O,f R G,i6,i O B,j D O,e Q D,e S B,c9]), ([P B M Q,N B G Q,P F L O,N J M O,N A B D,P D F I,P E F I,N K M Q,P Q R S,P R S T],[a1,a0,a3,a4,a G J,e S B,t7,b9,b6,a8,h7,c5,d8,f T S,g2,c9,i6,c D R,t6,f J E,g I I,g A T]),
  ([N A B D,P B D E,N O R S,P R S T,P Q R S,P F L O,N F K L,P D F I,N K M Q,P E L O,P E F I,P Q R T,N E G Q,P E F J,P I L R,P M O R,P I L Q],[a1,a0,a5,a4,t7,b6,b R Q,e2,d8,j G O,d2,o7,h D M,b J F,g5,d K F,j G Q,e S A,j G R,j D O,i6,t6,g G A,g I I,h A E,x0,c B B,c9,a A S,a G M,a F F,a G O]), ([N A G Q,N F I K,P R S T,N K M Q,P A B D,P J M Q,P D E G,N D G M,N E Q R,P B D E,P J K Q],[a1,a0,a3,f O L,b9,c8,a8,c5,f Q I,e6,n6,l6,d2,l4,j B D,g M J,i O B,d D J]),
  ([P B D E,P D F I,P R S T,N E G Q,P Q R S,P E F I,N O R S,P F L O,N F K L,N K M Q,P E L O,P Q R T,P E F J,P I L R,P M O R,P I L Q],[a1,a0,a3,a4,j G S,t7,b9,d5,b6,a8,e2,c5,d R G,d S D,d8,b7,i2,d4,c F Q,w9,a E D,y7,i R R,h M A,i Q K,d E M,j D I,c S L,d F K,c9,h7,d S G,i S F,g2,j G T,d0,h E S,d D J,i O B,e F O,h L G,n6,c M F]), ([N E J K,P A B D,P R S T,N I J M,N E G Q,P Q R S,P D E J,P F L O,P E F L,N F K L,P F K M,P M O R,N F I K,P J O R],[a1,a0,a6,a5,a3,a4,g S O,b9,c D Q,c I M,b6,a I D,b M R,b R Q,a8,m0,b M B,c5,b L S,z5,b G F,f G B,e6,b E G,x0,d D J,f G R,c9,i T O,h B J,g S S,f O I,f O K,g L A,e B F,e D T,g D K,g Q A,d F E,m2,i I F,d S O]),
  ([N B D E,N E G Q,P R S T,P Q R S,P F L O,N F K L,P M O R,N O R S,P E F I,N K M Q],[a1,a0,a6,a5,a2,a4,t7,b9,b6,i4,c E O,t5,b R Q,c5,d8,e2,m0,g T D,z5,b G F,i B M,b F O,x0,a R B,f I G,d F K,c9,h7,g T F,d E M,h B J,g2,d K F,e6,n1,j I B,a R T,g F F,g K S,f A K,f A L,d F E,h F D]), ([N D F I,P E F I,P Q R S,P R S T,N K M Q],[a1,a0,a3,a4,t7,b9,a8,c5,l2,g2,h7,x0,i R I,g T M,f F L,j D Q]),
  ([N E G Q,P E F I,P Q R S,P R S T,N O R S,P F L O,N F K L,N K M Q,P E L O,P Q R T,P E F J,P I L R,P M O R,P I L Q],[q2,j I D,j I A]), ([P E J K,P J K R,P R S T,N J M O,P B G Q,P F L O,P E F I,P D E G,P E G Q,P A F I,P Q R S,P B D E],[a1,a0,a3,a2,a4,e S A,d R B,z6,e I O,b6,a8,b0,h E E,f J Q,i D B,i I F,f O E,j G B,e B F,g D L]),
  ([P B D E,P E G Q,P R S T,P Q R S,P F L O,N J M O,P E F I,N K M Q],[a1,a0,a6,a3,a4,q2,t7,b9,d5,b6,a8,d B D,a Q T,c5,q0,d8,i2,f E G,e2,w9,c9,h7,d R B,z6,g A J,g2,i G K,c D R,i O B,d E O,j I G,d2,u6,g S S,a I I,c B F,a I G,f O E,t6,e B F,i6,g D L]), ([N E J K,P J K R,P R S T,P Q R S,P E J M,P E G Q,P G M R,N A E F,P A B D,P E F I],[a1,a0,a3,a4,f D M,c D Q,b6,a8,b G K,d8,c9,f O K,j F T,e D T,g Q A])
]
private def rsT9 : List (List Lit × List Cid) := [
  ([N F I L,P Q R S,P R S T,P M O R,P F L O,N O R S,P E L O,P Q R T,N L R S],[a1,a0,a6,a3,a2,a4,j G K,b R L,d D S,b9,d5,b6,f8,a8,b0,d D R,a T S,c5,q0,d8,q2,b7,i2,b A S,e2,h5,w9,j I F,i0,a Q T,e S E,a Q O,f E G,i D G,f E F,c9,h7,j I I,d E M,g2,i4,t5,c D R,e6,m0,g S S,n1,f R F,b G F,e B R,e S S,a B L,i O B,a B K,d E O,j I J,u9,d T E,e D T,g A I,f O J,f J I]), ([P A B D,P E G Q,P F I L,P R S T,N O R S,N M Q R,N G Q R,N L R S,P F J M,P I L M],[a1,a0,a6,a3,a2,a4,b9,c8,i3,a8,h M D,b0,f5,c5,a Q G,i D B,f1,m1,a Q I,a A L,d R B,d R M,c L E,g E G,g E L,d2,g1,c R D,e A A,e2,h R F,j A O,d T G,i I F,z8,d L B,l4,g E K]),
  ([N D E G,P F G Q,P E J K,P Q R S,P R S T,P J K R,N E F J,N A B D,P I K M,P I L M],[a1,a0,j2,a6,a3,a4,a R F,c8,i3,g E K,g R R,c A F,u5,z8,f K A,d T G,f O G,f J G,e B F,g D J]), ([N A B E,P F M R,P I K M,N B Q R,N B E J,N E F J],[a1,a0,a6,c A M,b9,c8,g D I,c5,f J G,g E F,u5]),
  ([P F J K,P J K R,P I L O,N A B D,P B D F,P M O R,P E J K,P Q R S,P R S T,P A D E,P E G Q,N M R S,P J L S],[a1,a0,a6,a3,a2,a4,f D M,c8,b4,a D T,i3,a8,b0,h R I,j0,e2,i D B,b K E,x5,d L B,i A B,l7,f O E,e B F,g D E,g D F,g D J,j I O,d T G,z8,c A F,c A G,g E F,g G M,h I E]), ([N F J K,P E J K,P R S T,P M O R,P E G Q,P Q R S,P B D F,P I L O,P F I L],[a0,a6,a3,a2,a4,f D M,h M O,g1,d E F,a8,d E I,g S K,j0,b7,b K E,i D G,f5,h M R,f1,f T E,g E G,g D M,f O E,e B F]),
  ([P D I L,P E J K,N A B D,P B D F,P M O R,P I L O,P Q R S,P R S T,P A D E,P E G Q,P F J K,P J L S,P G K R,P F O R],[a1,a0,a6,a2,a4,b4,g F R,j0,h E A,b K E,g E L,b3,i G T,i I F,o3,j I Q]), ([P E J K,N A B D,P I L O,P M O R,P Q R S,P R S T,P E G Q,P J L S,P J L R,N O R S,P F I L],[a1,a0,a6,a3,a2,a4,f D M,b S Q,c8,b4,i4,i3,a8,b0,a R A,j F Q,j0,b7,e I M,b R G,b K E,h5,a J G,f5,g R F,l5,f1,f9,j I R,e2,x5,h Q R,h R J,i A D,j I S,c A G,c R D,z8,e M O,e M S,h Q S,i G T,i I F,o3,j I Q]),
  ([P E G Q,P I L O,P F I L,P M O R,P Q R S,P R S T,P J L S,N O R S,N L R S],[a1,a0,a6,a3,a2,a4,f D M,b M G,d5,b4,a8,b0,a Q T,a R A,j0,b7,i2,f E G,b K E,i D G,a Q A,a Q I,f5,h M R,u2,f1,j I L,l5,a I M,j I T,f9,c A B,d2,w5,a I B,f O F,a J T,f T E,e B F,e J L,g D M,h M K]), ([N G Q R,N D G M,P R S T,P M O R,P B D E,N O R S,P D E J,P G M O,P Q R S,P J K O],[a0,a3,a2,a8,b L D,i D D,b7,d F R,i D G,j A B]),
  ([N E J K,N O R S,P R S T,P Q R S,P M O R,P I L O,P F I L,N E G Q],[a0,a6,a5,a3,a2,a4,c D Q,d2,t8,b R Q,a8,c T R,h M S,a I D,u2,f1,m1,b7,i2,g R E,e2,l5,a D E,b A S,h M O,a B M,g6,a O R,i8,h M K,z5,e D I,i B M,b E O,j J B,f G R,d0,e S A,a D L,a D Q,f Q A,a G K,n6,f O D,h G D,f9,q3,f T F,b M B,c O Q,f G B]), ([P G Q R,N A B D,P R S T,N E G Q,P Q R S,P I L O,P B D F,P J L R,P F J M,P E J K,P G K O,N O Q S],[a1,a0,j2,a6,a3,a2,a4,d0,e S A,i D K,a R F,c8,i3,b0,f3,g R R,h4,f I G,d J A,g B E,h A B,a G K,x0,f T E,h7,g1,e2,x5,h S K,g A R,j A T,z8,f T I,u5,f J G,d T J,f O Q,i A T,u7]),
  ([N G Q R,P I L O,P F I L,N E G Q,P E J K,P J L R,N O Q T,P R S T],[a1,a6,a3,a2,a4,h F B,i3,b0,o3,h E L,i O L,a T L,x7,u7,h M O,a M R,e2,h R J,x5]), ([N A B D,N E G Q,P R S T,P Q R S,P I L O,P G Q R,P J L R,P F J M,P E J K,P G K O,N O Q S,N D F I],[j J E,f9]),
  ([P B D F,N F Q R,N K M Q,P R S T,P A B D,N E G T,N A G Q,N M Q R,N A G M,N A G J],[a1,a0,a6,a4,f O M,h7,d M R,d O O,f M E,f K M,b9,c8,a I L,h M A,c Q E,g1,c5,l6,e2,l4,g E F,f Q E,h L E,q1,i O B,u4,o3,g M K]), ([P Q R S,P Q R T,P R S T,P Q S T],[a1,a0,a6,a5,a3,a2,a4,j E I,b9,c8,b4,i3,a8,b0,f4,b T B,d3,c5,j0,b7,b T E,b2,d O L,h5,j F Q,g R F,b R G,b R K,d A R,d G K,d M D,d J K,b R J,j I K,b K E,d J M,h M F,h M G,f5,j J A,u2,f1,m1,j J D,l5,o7,h4,j J F,a S A,h D M,d0,i D K,h M R,a D Q,f3,j J G,a D K,f I G,a A L,d R O,f O B,f O L,l6,d J A,c M J,c M Q,l4,h A B,j D I,f O R,a D O,h7,f M D,g E F,g E K,c M O,h B R,y7,a O S,h M A,f D K,j J I,c F S,a K O,f M F,u4,g M K,o3,h L L,i O B,a S O,h L E,g A D,h S I,c J K])
]
private def rsT10 : List (List Lit × List Cid) := [
  ([P F J K,P M Q R,P A B D,P Q R T,N Q R S,N F G Q,N F G M,N B E F,P D F K],[a1,a0,a6,a5,a2,a4,a K M,b9,h0,d O G,d Q K,b0,d T B,g E M,e2,c E O,c G O,c G Q,y7,i R R,h Q K,h O G,h L Q,i Q E,c G F,e G K,d J J,f M D,g J Q]), ([N J K Q,P F I L,P Q R T,N Q R S,N F J K],[a0,a6,a5,a3,a2,a4,h O J,d E G,d M L,a S S,d M E,h O K,d B I,f I D,t0,i0,q8]),
  ([P F I L,P D F K,P Q R T,P A B D,N E G Q,N Q R S,P E J K,N F J K],[j2,a6,a2,a4,a O K,j J L,d E I,g R O,f E A,h A B,h4,b A B,d F T,d L I,d O O,g I R,h B E,e G K,m1,y7,f M D,h L Q,g J K]), ([P G M Q,P D F L,N Q R S,P Q R T,P M Q R,P D E G,P A B D,P B F I,P E J K],[a1,a0,a5,a2,b G L,b S J,e G K,e R R,f A I,c8,b6,b4,h0,d Q K,b0,b G K,j B D,f T O,o7,f M S,g F F,e S F,b J I,l3,a S A,f K K,n1,h D O,d K I,a E L,c G A,y7,d R O,i R R,h L J,g D T,i Q E,g J G,d D Q]),
  ([N E G Q,P E J K,P A B D,N Q R S,P Q R T,N B D F],[a1,a0,a6,a5,a3,a2,a4,c S R,b6,b4,h0,a D S,v0,d M L,d Q K,c F J,a8,b0,e S T,o7,i2,h4,j5,a S A,d O O,c F Q,c G S,f E D,a O Q,i8,j J K,j J M,c F L,c G L,w9,d8,h B I,l3,b A L,c I S,c F R,c G T,j J O,g T O,g T Q,d G L,c E T,i Q E,i R R]), ([P G Q R,P E G Q,P A B D,P Q R T],[a1,a0,a3,a2,a4,e E L,e S F,a8,b0,g E M,i2,u4,f K B]),
  ([P E J K,N B D F,P A B D,P Q R T,N Q R S],[a1,a0,j2,a6,a3,a2,a4,j J Q,a R F,b6,b5,a8,b0,a R A,j J R,g R R,o7,i D B,i D R,i E D,a S A,b S F,a Q L,c S M,d L B,i1,b G K,d R B,d O O,m1,e S J,f B F,n1,e6]), ([P E G Q,N E J K,P A B D,P E F K,N Q R S,P Q R T],[a1,a0,a6,a5,a3,a2,a4,a O J,j J R,b9,c8,c T L,c T Q,b6,b S S,a8,c T R,a R A,c E D,d B L,c5,i D R,b S R,a Q D,b7,i D B,i E D,a T B,d O K,i1,b S F,e F A,i D G,d R B,c S M,d L B,i M I,d K I,m1,t5,b G K,d T A,e E F,d8,g2,d O O,l4,d J Q,d K A,e6,x1,i E B,m2,j B I,m0,d S G,i G L,d G K,g I A,i O F,d D F]),
  ([N M Q R,N E G Q,P Q R T,N Q R S,P A B D,P E F M,N E J K],[a1,a0,a6,a3,a2,c S R,d G R,d O O,b9,d2,c8,b6,a8,c T R,h A I,c5,e F B,x1,f F T,n6,l6,d L I,m1,l4,h B E,c D R,d D A,f J S,g L K,e D L]), ([N B D E,N J M Q,P Q R T,N Q R S,N E J K],[a1,a0,a6,a5,a3,a4,c T L,b6,m1,c E T,v0,d Q K,a8,t8,d8,h A J,l3,f F T,d D M,i M K]),
  ([N B D F,P A B D,P Q R T,N Q R S],[a1,a0,a6,a5,a3,a2,a4,j J S,h0,a D S,d O T,d Q K,a8,b0,c I M,d2,b7,i2,a F K,a F M,a I S,g R E,b A S,c G S,j J T,h B M,b B S,c I A,j K A,f G K,j K B,a E A,d R K,d R M,n6,i R R,d S F,a O L,d A L,i Q E,h O O,e F S,d G L,c F R,g K E]), ([P D E J,P A B D,P Q R T,N Q R S],[a1,a0,a6,a5,a3,a2,a4,j K D,h0,a I B,d Q K,a8,b0,d S E,f K M,i2,d F F,e F F,e F S,i Q E,h O A,d G L,u8,g T K]),
  ([P E F I,N J M Q,P L O Q,N D F I,P I L M],[a1,a4,c M S,f5,d8,c O A,l3]), ([P D E G,P I L Q,P A B D,P Q R T,N Q R S],[a1,a0,a6,a5,a3,a2,j K D,j K E,c8,b6,h0,a G R,d Q K,a8,b0,a D T,d2,d S D,d R T,d S A,b7,y7,j F R,o7,b O A,d O O,b K F,f E D,h L Q,j K F,f8,h O D,h Q F,e G K,a D J,f M D,l6,g J M,c G A]),
  ([N K M T,P A B D,P Q R T,N Q R S],[a1,a0,a5,a3,a4,j K E,g7,b9,c8,b4,h0,b5,d Q K,a8,d2,c5,i Q E,b7,d M E,h5,j K G,i0,i1,e F T,i D R,a D I,j J R,l6,g I T,h4,l4,c G A,g E K,i J M]), ([P A B D,P Q R T,N Q R S],[a1,a0,a6,a5,a3,a2,a4,j K D,j K I,b4,b5,d Q K,i3,a8,b0,a D T,b7,e F F,a A O,i R R,h5,f K M,g E M,i0,g1,a K L,u4,i1,f B R,i A O,f2,f K G,i D R,q1,d T J,e E S,e E J,j5,c G S])
]
private def rsT11 : List (List Lit × List Cid) := [
  ([P I L O,P G Q R,P Q R T,P F I K,N Q R S,N D E Q],[a1,a0,a6,a5,a3,a2,a4,j K J,c8,d Q K,i3,a8,b0,g K R,i J J,f B A,i2,c A G,f F T,h Q F,f R E,d L I,f8,e O J,h B E]), ([P E G Q,P I L Q,N I L O,P B D K,P B D F,P G Q R,P Q R T],[a1,a0,a6,a3,a2,a4,e E L,e O J,c8,i3,a8,b0,f S K,f B A,i2,f K E,x8,c D A,g1,g K O,h Q I]),
  ([N D E G,P Q R T,N Q R S],[a1,a0,j2,a6,a5,a3,a2,a4,j K J,b9,c8,b6,b4,h0,b5,d Q K,i3,a8,b0,a J A,w4,g E O,c5,b7,g E M,i2,g F E,c A K,h5,c D E,a I S,w9,i0,a D A,d2,f9,l2,i1,f I D,i D R,d M E,e D L,f B A,a J D,j5,j K K,g6,c O A,j K L,g I T,h4,c D A,o8,d O O,h O Q,i M K,e G K,f E A,f M R,h O J,f K A,e2]), ([P F J K,P J L Q,N Q R S,P B D F,N F G M,P Q R T,N F G Q],[a1,a0,a6,a5,a2,a4,b9,c8,d5,b4,d Q K,b0,j5,b B B,e2,h Q I,g6,b B A,q0,x5,d O O,f8,f E J,h O F,h Q K,h Q F,d M E,e G K,e R R,d J G,f M R,f T F,i M K,f K A,f D E,c D A,g K B]),
  ([N B D I,P M Q R,P D F J,P B D F,P Q R T,P I L Q,N I L O,P B D E],[a1,a0,a3,a2,a4,a E J,a E E,a8,b0,c I S,c I I,b7,g T T,f G K,e R R,h O L,f T E]), ([N G M Q,P F L Q,P L O Q,N F G M],[a6,a4,h O I,g T O,u8]),
  ([N F I L,P G J Q,P Q R T,N Q R S,P B D F,N E G Q,N I L O],[a1,a0,c O A,b6,e K B,i6,d K I,e R G]), ([P K M Q,P F K Q,P Q R T,P B D F,P G Q R,P A D E,N E G Q,P E F K],[a1,a0,a3,a2,h B L,a8,b0,f2,n9,h4,g A Q,d2,e A S,n3]),
  ([P I L Q,P B D F,P Q R T,N I L O,N Q R S,P G Q R],[a1,a0,c0,a6,a5,a3,a2,a4,b K I,j K M,b9,b4,a D T,d O T,a S R,i3,a8,b0,e S F,a E D,d A T,f B A,b7,e L S,f E S,j5,g M A,d G L,d J J,g6,h B M,b B S,w1,i8,j K O,j K R,g1,b E O,j K S,h B F,h O J,f1,f F T,d F T,d L I,i M K,j K T,o8,b J S,d O O,a M B,e R R,j K Q,f T I]), ([P B D F,N I L O,N Q R S,P Q R T,P G Q R],[a1,a0,a6,a5,a3,a2,a4,j K J,j L A,c8,b6,h0,h6,d M L,a8,b0,d M E,b7,b O G,f E L,f I D,i Q E,h5,f F T,g6,e Q L,i0,b L I,f D E,i6,c O A,q8,j J L,t0,f B R,h O R,e K S,e O E,g K D,z8,c A I]),
  ([P F I L,P D F I,N Q R S,N D G Q,P Q R T],[a1,a0,a6,a2,a4,v9,b6,h6,g E B,b0,d M E,g D O,b O G,e2,f A Q,j J L]), ([N I L O,P G Q R,P Q R T,N Q R S],[a1,a0,a6,a5,a3,a2,a4,j K J,j K M,j L B,b6,b4,d A S,v0,a8,b0,i4,f9,c A A,a E D,w5,e L S,g K F,g L F,j L D,d K I,c D S,d D M,e R G,f J E,i M K,f J M,f F T,e A S,g K I,g A M,u3,a I J,a G K,g T Q]),
  ([P G Q R,N Q R S,P Q R T],[a1,a0,a6,a5,a3,a2,a4,j K J,j K M,j L E,b9,d5,b6,d Q K,i3,a8,b0,i4,e S F,c5,i J J,f B A,b7,b E G,f F T,h Q F,d L I,f8,d8,h B D,h B E,l3,d K I,d D A,f G K,e R G,d O O,n0,h D D,d4]), ([P E F I,N L O S,N D E L,N A B D,P I J Q,N G Q T,N Q R S,N G Q R],[a1,a0,a5,a3,a2,a4,b T Q,c S R,b9,d5,b6,b S S,a8,b0,a R A,c5,e I K,d8,b S R,b7,i D B,i E D,d4,b J I,d O K,b S F,a O E,i D I,i D G,d K A,d L B,d O O,d J Q,i G L,g2,i E B,c D R,l2,g S E,g S I,f J E,e K B,d F R,d D F,e M E,t6,i D D,i O F,g I D,d G K]),
  ([P I L O,N Q R S,N F Q R,N G Q R,N G Q T,P J M Q,P B D F,P F I L,N F G M],[a1,a0,a6,a5,a3,a2,h M K,b9,b5,b S S,a8,b0,h M S,b F K,i E B,i A F,b S R,b7,i D T,g6,d O K,i D I,d I T,i D G,i I B,d O O,i D D,d F B,e E G,i O M,e K J,d J M,g1,i A E,f B M,c D G]), ([P Q R T,P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,j J J,b9,d5,b4,h6,b5,i3,a8,b0,b S S,j K J,j K M,j L F,c5,b7,b K S,i2,b S R,i4,b I G,c Q J,c S R,i D B,i D R,h5,b E J,b I E,a J B,a Q K,a R A,z6,w6,g R G,e J J,b F M,i E D,i G O,i I E,a T E,h J B,i E A,i G S,b S F,d K I,d O B,d O O,d Q F,g6,a T O,d J B,i M K,c S M,d A Q,d F M,e I K,c K T,h I O,e J E,e E G,a O T,j L G,l5,c D F,f9,e K O,j L I,b J K,d M D,d L G,j D B,h I R,b F J,c O L,i D T])
]
private def rsT12 : List (List Lit × List Cid) := [
  ([N I L O,N G Q R,N Q R T,N K Q R,N O R S,N L O S],[a1,a0,a3,d M A,d M D,h6,a8,i O R,b O E,d I T,i D D]), ([P B D F,N L O S,P I J Q,N G Q T,N Q R S,N G Q R,N J M O,P I L O,P E L M,P L M Q,P J M Q,P D F J],[a6,a3,d B L,e K J,a D T,a K A,h M R,e J E,d S A,f8,j L G]),
  ([N E F I,N B D F,P E G Q,P D E G],[a6,u2,m1,l5,d R B,f9]), ([N G Q R,N Q R T,N O R S,P Q S T],[a1,a0,a6,a3,a2,a4,b I J,c S S,d B M,b T I,i F S,b9,b6,b4,h6,b5,i3,a8,b0,d O K,a R A,a T D,i D R,i D L,b7,i2,i D B,i E K,i G I,i E D,i F Q,i D Q,d J E,h5,i D G,w6,b Q B,b S F,b S I,b M S,b Q E,i F O,i0,g R F,d J B,c S M,d A Q,i M I,i O E,c R T,i F R,i1,i D E,b G K,d J M,b F B,j L K,d O B,d O O,d Q F,h T D,i D M,d K I,x1,x5,c B S,f B M,e D F,g1,j L L,j L M,f B E,d J Q,b G G,i R A,b Q O,d A R,d G K,i F M,m0,g G R,t5,j L G,d R B]),
  ([P B D E,P A B D,P D F K,P D E G,P J M Q,N M Q S,N Q R S],[a1,a0,a3,a2,d R D,j F R,a8,b0,d F L,d O O,b7,i S F,h I M,e F L,c M F,n6]), ([N K M Q,N J M O,N Q R T,P A B D,P G Q R,N B D E,N K Q S,P E F I,N M Q S,P I L O,N Q R S],[a1,a0,a6,a5,a3,a4,d O Q,d K T,b9,c8,b6,b4,t5,d O T,d B D,g2,c5,d8,i M E,d D I,e6,d J S,n1,e F L,e T S,e S Q,l6,m2,g S S,l4,d S L,d G K,g L L,d D F,i O A,i O R,i I J,g O M,d S R]),
  ([N L O S,P K M Q,P J M Q,P B F J,N A E F,N F I L,P A B D,P G Q R,P D E G,P L O Q,N B D E,N J M O,N O S T],[a1,a0,a6,a3,a2,c J O,d G K,b6,t5,a8,b0,g A F,g S S,x9,x1,a J E,e B I,d S L,m2,c A S,a A T,f J O,e A B,e S J,c I M]), ([N J M O,P A B D,P Q S T,P I L O,P E F I,P D F I,P G Q R,N B D E,N Q R T],[a1,a0,a6,a5,a3,a2,a4,b T I,b9,c8,b6,b4,c E O,c E T,d G T,d O I,q4,a8,d B D,b0,c F A,c5,d8,g T Q,e T B,e T G,i J J,e2,d J Q,l3,b E O,b J B,f G A,c J A,z4,j L R,e F B,x1,f F F,l6,f L A,i R A,l4,j L S,i K T,i L T,i M K,e T D,e T F,g O M,i K M,e6,i I K,m2,d S R]),
  ([P L O S,P D I K,P E F I,P R S T,P J M O,P I L O,N K Q S,N Q R S],[a1,a0,a5,a3,a2,i K T,b9,b6,b4,b5,d O T,a8,b L B,c5,i M K,b O F,e T O,f B K,g O M,i F I,c D R,e D O,f J S]), ([N O S T,P E F L,P Q S T,P L O Q,P D E G,P J M O,N L O S],[a1,a0,a3,a2,d G K,a8,b0,d O M,x9,b7,e S G,i E Q]),
  ([P A B D,P I L O,P Q S T,P R S T,P E F I,P D F I,P D F K],[a1,a0,a6,a5,a3,a2,a4,j L J,b9,c8,b6,a8,b0,f4,b T I,d Q A,q4,i R J,c5,d8,b7,i2,i J J,j L O,l3,w9,f G A,z4,j L Q,t5,j L T,b L A,e F K,e T R,l6,l4,j M A,j M B,f F R,f G I,d K Q,g2,e6,d D F,m2,g L L,d S L]), ([P O S T,N I K O,P E F I,P J M O],[a1,a0,a3,a2,a4,a8,b L B,b0,f F R,b7,d D F,f G I,g2,d K Q]),
  ([P J M O,P D E G,P R S T,P I L O,N K Q S,N Q R S,P E F I,P L O Q,P D F L,P K O Q,N E G Q,P B D E],[a1,a0,a6,a3,a2,f B L,h D G,b9,d5,b4,a8,b L B,a T S,c5,e Q M,b A S,n0,g6,z1,c B J,d4,h B M,a I G,h D E,x9,j M E,d F S,d G K,i F I,i K T,i M K,e B L,h I G]), ([P L O S,N E G Q,P B D E,P B F I,P J K Q,N M Q S,P I L O,N K Q S,N Q R S],[a1,a0,a6,a3,a2,v1,i K T,b9,d5,b4,a8,b0,f8,c5,i M E,h B E,n9,d D A,n0,h D D,d4]),
  ([N O S T,P D F L,P L O Q,P B D E,N E G Q,N L O S],[d A R,d G K,e J F,x9,a I G]), ([P I L O,N B D F,P R S T,P E F I,P Q S T],[a1,a0,a6,a5,a3,a2,a4,j L J,b9,d5,b6,a8,b0,b T I,d Q A,q4,i R J,c5,q0,d8,b7,i2,f B L,i J J,j L O,l3,b A D,c F L,b E G,f G A,z4,c F Q,w9,b E Q,j M D,a A Q,i4,t6,c A S,a E D,e I A,h B J,h D G,j M F,j M G,d F B,j M I,i R A,e L M,e Q T,f F F,n0,d K T,c B J,d4,g F J,h D E,d D I,d D F,i O A,i O R,i I J,h I G,e B M])
]
private def rsT13 : List (List Lit × List Cid) := [
  ([N E G Q,N D E K,P F I L,N B D F,P I O Q,P E F I,P L O Q],[a1,a0,h B I,b4,c F M,h D O,g D T]), ([N D E G,N K M Q,P I O Q,N B D F,P D F K],[a1,a0,a3,a4,t7,b6,a8,g E I,i2,h O R,w9,c F M]),
  ([N L O S,P D E G,P I O Q,P E F I,P L O Q,N B D F,P Q S T,N L M Q,N I L O],[a1,a0,a3,a2,a4,b K O,d D M,b9,a8,b0,b K M,t8,f5,d J G,e S D,d L Q,g Q T,i B I,b G O,e G L,b G M,f M S,e S G,h B I,h D L,c E B,f L G]), ([P B D E,N F I L,P F O Q,P Q S T,P K M T,P L Q R,N B D F,N I L O,P D E G],[a1,a0,a3,a2,c D S,i R R,d5,b6,b5,a8,b0,c A A,f J E,e Q L,i I I,e M F,n0,f0,g K I,w3,f G A,h I I,b O I,d D R]),
  ([P O S T,N B D F,P Q S T,N I L O,P E F I,N Q R T],[a1,a0,a6,a5,a3,a2,a4,c8,d5,b6,b4,h0,b5,d G T,m8,j1,a8,b0,q0,d8,b J L,b7,b K S,j M E,h5,g R M,d J Q,i0,b A S,i R A,c F Q,f F F,b O A,j M L,j M M,f I A,i Q D,i Q S,q8,e F F,e T M,i I I,c I S,j M O,m2,i4,c E T,n1,d S R,l6,e S M,c G A,h A J,g O Q,f G A,d D R,b O I]), ([N K Q S,P G M Q,P A B D,P Q S T,P L O S,N Q R S,P G Q R,N I L O,N F I L],[a1,a0,a3,a2,c I S,d J B,c8,b6,b4,b5,a8,b0,j0,i M K,b O I,b7,d D K,e F I,e T Q,d D R,l6,m2,c G A,d S L,g L M,d Q F,f F F,i M E,e G L,z4,i I L,g K K,d S R,f M F,g O S,u4]),
  ([N B D E,P A B D,P F O Q,P Q S T,N I J M,P L O S,N Q R S,P G Q R,N I L O,N F I L],[a1,a0,a6,a3,a2,a4,c I S,b6,c E T,a8,b0,n1,g T Q,j M R,f G A,b L E,h A J,d J S,g F F,f A J]), ([P A B D,P D F L,P Q S T,N Q R S,N F I L,P L O S,N I L O,P D E G,P F O Q,N I J M,P G Q R],[a1,a0,a4,j M S,d5,h0,d R D,y7,i R R,j F R,d R G,i Q F,w3,d D R,g T T,h B A,h I I,j M R,d R O,d G L,h L K,g J I]),
  ([N E F O,P D F O],[a6,a I J,a I K]), ([P M Q S,P D F O,P F O Q,P K Q R,P B D E,P B D J,P D E G,P Q S T],[a1,a0,a3,a2,a4,j O A,a8,b0,g T Q,b7,e R S,i I L,z4,u3,f0,h A M,g K I,f T A,h I K,d2]),
  ([N F I L,P D E G,N Q R S,P L O S,P F O Q,N I L O,P Q S T,P G Q R,N B D F,N I J M],[a1,a0,a6,a3,a2,b A M,c D S,d5,b6,b4,a8,b0,b A L,j0,i M K,c F R,d D K,j M T,i4,c A A,f J E,e I A,j O B,i M E,n9,f F F,n0,d Q F,w3,h D F]), ([P D E G,N B D F,P Q S T,P E F I,P R S T],[a1,a0,a5,a3,a2,a4,j L J,j M J,b9,d5,b6,b4,h0,a8,b0,b T I,d G T,j1,q4,i R J,j M Q,c5,q0,d8,b7,b K S,j L O,d M D,h5,g R M,j O D,i0,b A E,t8,q8,g2,f I E,i B J,i F A,i F L,d E T,e S G,e S I,h B F,h B I,h4,d M E,c F M,d K T,h I L,f A J,g D S,g F F]),
  ([N B D F,P E F I,P Q S T,P R S T],[a1,a0,a5,a3,a2,a4,j L J,j M J,j O E,b6,b4,a8,b0,j1,q4,j M Q,b7,g E M,i2,d M D,h5,a L D,u4,w9,i0,a I T,f9,c F L,i1,f K B,j M K,i F A,e E M]), ([P K M Q,P E F I,P G Q R,P Q S T,N Q R T,P B D F],[a1,a0,a6,a5,a3,a2,a4,b T I,b9,d5,b6,b4,a D T,d Q A,q4,a8,b0,c5,q0,b7,n9,x1,f D L,f F F,f B M,h5,i6,d M I,g1,i0,l2,x8,f B F,f B J,d K Q,b J Q,i R A,c O B,h B G,d T M,e I A,e O K,a I Q,i1,d2,i F A,g3,d M D,f J F,f B L,c B M]),
  ([N D E G,P B D F,P L O Q,P Q S T,P I O Q,N K M Q,P E F I],[a1,a0,a5,a3,a2,a4,t7,b9,d5,b6,b4,a8,f4,c L B,w4,j9,g E M,c5,q0,j0,i2,i B A,a L D,e2,a I S,w9,i0,a I T,g1,d2,l2,i1,c M I,x8,g E G,o7,g2,e F T,d K T,a D I,b G M,e G L,e R S,f E E,f K M,e O K,f T M,h O M,j K F,g J A,h D O,c B O,c Q S,c A I,f J F,f R S,f M J]), ([N D F I,P L O S,P R S T,P Q S T,P E J K,P E F I,N I L O],[a1,a0,j2,a6,a5,a2,a4,j L J,j O F,c O A,c M S,b4,h0,m8,b0,b T I,j1,i R J,a D T,a O F,f5,a O D,o7,b K S,j L O,b J J,a S A,g R M,j O G,a Q L,b O A,d K T,j O I,q8,b K F,e I A,f I E,i B J,i F L,d M E,h B I,d E T,e G L,e I E,c B O,f M S,h I D,h I L,c Q B,f L F])
]
private def rsT14 : List (List Lit × List Cid) := [
  ([P L O S,P E I L,P E F I,P Q S T,P R S T,P E J K,N I L O],[a1,a0,a5,a3,a2,a4,j O F,j O J,b6,b4,h0,m8,a8,b0,f R G,i6,o7,g3,e7,f T M,a G B,a S A,i M E,i Q F,e R I,a Q L,e R S,q8,g T T,d D R]), ([N D E J,N I L O,P E F I,P Q S T,P R S T],[a1,a0,a6,a5,a2,a4,j L J,j O F,d2,c8,d5,m8,b0,j1,i R J,a D T,a J G,q0,b K S,j L O,w3,g R M,j O G,j O K,j O I,b K O,d D M,d E R,e I A,b K M,h B I,h D L,c O E,g D S]),
  ([N I L O,P E F I,P Q S T,P R S T],[a1,a0,c0,a6,a3,a2,j L J,j O F,j O L,b6,b4,h0,a S R,a8,b0,b T I,a D T,d A T,b7,e I M,t8,b A M,c O A,d D M,b A L,i6,i M K,u8,a G D,e Q J,e Q L,e Q O,i M I,i Q F,h A G,e R T,d D R,d G L,i B Q]), ([P E F I,P Q S T,P R S T],[a1,a0,a5,a3,a2,a4,j L J,j O F,j O M,b9,b6,a8,b0,b T I,q4,i R J,c5,d8,b7,j L O,l3,j O G,d O O,i J M,e Q T,g2,i6,l2]),
  ([P I L O,P G Q R,N E F I,P L O Q],[a1,a0,a6,a3,a2,a4,c8,b4,f1,f8,i3,a8,b0,j0,h Q F,h Q Q,b7,i2,b K E,a M S,e E A,e M Q,h5,a M R,c A L,i0,e B I,d T M,g E L,g E M,f R E,f R O,u4,c A G,a E T,q1,d S L,e2,a K B,g1,a K R]), ([N L O S,P E G Q,P Q S T,N Q R T,N D E G,N I L O],[a1,a0,j2,a5,a3,a2,a4,b K O,o8,d M D,c8,b4,j1,a8,b0,j9,b K M,g E L,j0,b7,g E M,i2,b J J,d L M,c D E,a I S,f G I,i R A,c M F,f F F,d K T,b G M,f E E,e E M,f K E,f L Q,c D D,g K L]),
  ([P E G Q,P B D F,P R S T,P Q S T],[a1,a0,a6,a5,a3,a2,a4,j L J,j O O,c8,b4,i3,a8,b0,b T I,j1,q4,i R J,f1,b7,i2,j L O,h5,e B I,j O Q,i0,g E M,j O R,i1,u4,i M K,i F A,i F L,e E M,e O K,f B D,f K B,x8,f R E,g1,c A I,h S S,g K J]), ([N D E G,P L O S,P I O Q,P Q S T,P F I O,P L O Q,N E G Q],[a1,a0,a6,a3,a2,a4,c L J,g J A,c8,b4,i3,h M T,b0,w4,f B B,a Q J,g E M,j5,a I S,u4,g6,d2,o7,h4,h O R,i M E,g E I,e G L,e R S,f E E,c B Q,f M R,f T K,h O M,f M O,g1,e2,q1,z8,c A I]),
  ([N K M Q,P B D J,N B D I,P I O Q,P K Q R,P E F K,P B D F,P D E G,P B D E,P F I O,P G M Q,P Q S T,P L O S],[a1,a0,a3,a4,h O R,t7,b4,a8,i M E,b7,e G L,e R S,i I L,z4,f M R,f T F,f0,h O M,h I B,f T E,g K D,g1,c A I,e2,q1]), ([P K M Q,P L O S,P Q S T,P B D F,N E G Q,P G K Q,P A D E,N Q R S,P E F K],[a1,a0,a6,a3,a2,a Q Q,h B L,b4,a8,b0,c S A,f2,j0,i M K,b L I,n9,f F F,h4,e K T,f G A,d Q F,d2,h T Q,n3,u8,e A G,h B O,c O R,f S D,f S F,i F A,g B I,e A T]),
  ([P L O S,P B D F,P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,j L J,j O O,j O S,c8,b4,a D T,i3,a8,b0,b T I,j1,d Q A,q4,f1,t0,c S S,b7,i M K,j O T,h5,a G R,g R F,e J Q,h O B,j5,g6,h B M,j Q B,b B S,h O R,i M E,w1,z4,i8,h O M,h O E,e G L,e R S,i I L,f M R,f T E,f T F,f T K,e B M,g1,h I A,h I B,e2,i M I,g K A,g K D,c D I,z8,f D J,d K I,c A I,j Q A,d S B,f M E,i A R,g M O,c G I]), ([P F G Q,N E G Q],[a6,a3,a M R,i3,a M S]),
  ([P D J K,P O S T,N Q R T,P J K Q,P B D J],[a1,a5,e M I,d Q A,i O R,e M G,d I T]), ([N K M Q,P D F K,P B D F,P G M Q,P A B G,P I O Q,P F I O,N Q R S],[h O R,d O O,f T F,e A L]),
  ([P K M Q,P O S T,N Q R T,N E G Q],[a1,a0,a6,a5,a3,a2,m3,b4,q4,a8,b0,j5,f F F,g6,i R A,h B L,d F J]), ([N K O S,P B D F,P A D E,P G M Q,N K M Q,P I O Q,P F I O,N Q R S,P K O Q,N E G Q,N F K O],[a1,a0,a3,c O L,d I T,a8,j Q G,x7,e Q M,d2,n3])
]
private def rsT15 : List (List Lit × List Cid) := [
  ([P D F K,P J K Q,P K Q R,N E J L,P A D E,P A D G,P B D F,P G M Q,N K M Q,P I O Q,P F I O,N Q R S],[a0,a3,a4,a E S,h O R,j Q G,a8,a E R,e Q O,f S M,n3,a B D,d2,c A R,e O S]), ([P B D F,P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,j L J,j O O,j O S,j Q D,b9,b4,a8,b0,b T I,j1,d Q A,q4,u2,f1,t0,c S S,m3,d J G,b7,i2,j O Q,j5,h D L,h Q K,b K O,d M D,g6,x5,b K M,j Q I,h B M,e2,c L S,d O O,c J A,g1,h O K,h A A,a E O,a F S,x8,f G A,j Q J,j Q F,a E I,i O A,i O R,c D E,w5,e Q O,a D A,j Q K,c B Q,c O O,f J L,e O F,h I B,e A L,c A L,f T E,d T S,h O M,i I J]),
  ([P F K L,P Q S T,N Q R T,N I L O,P G Q R,P B D E],[a1,a0,j2,a6,a5,a3,a2,a4,b T K,b A S,b4,m8,i3,b0,g R O,j Q L,b A T,e T J,j5,g D R,b T S,h G S,a E Q,d R D,u4,g E M]), ([P E G Q,P A B D,P Q S T,N Q R T,N I L O,P G Q R,P B D E],[a1,a0,a3,a2,a4,a A O,d R B,b4,a8,b0,d T M,j O R,b7,g E M,i2,h5,u4,i0,f K B,c I B,e E M,i F A]),
  ([P L O S,P Q S T,P R S T],[a1,a0,a6,a5,a2,a4,j L J,j O O,j Q D,b4,h0,b T I,j1,d Q A,q4,i R J,u2,m1,t0,a D S,j L O,l5,j O Q,a E M,f9,j Q M,c G A,j Q O,c G S,j O T,h B M,d R D,y7,i R R,j F R,b B S,i Q F,b O A,h O R,i M E,c F S,c I A,h O T,h I A,h L R,i8,a K T,i M I,h O E,h L S,e G L,f M D,f M G,g J M,c G K,d M E,g M G]), ([P J K O,P A B D,P B D E,P K O Q,N E G Q],[a0,a3,x7,a8,d2,e F G,n6]),
  ([P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,j L J,j O O,j Q L,j Q Q,b9,a8,b0,j1,d Q A,q4,i R J,u2,m1,t0,a D S,d J G,j L O,l5,j O Q,f9,d M D,j Q M,j Q O,c F Q,m3,j Q I,j Q R,h Q K,j M L,d I T,c G O,d R D,i O R,e2,h O K,e F I,h I K,n6,d2]), ([P A B D,P D E J,P M Q R,P R S T,P B D E,P D E G,N E G Q],[a1,a0,a6,a5,a3,a2,a4,j Q S,d R K,d R L,n6,d Q T,i R R,d5,b4,h6,a I D,a8,b0,f4,y0,d A J,d R G,i Q G,a D I,b7,e F D,f M T,b T A,j1,q4,h B K,h D B,e F K,e F L,b T D,e F T,b B I,b J E,h A S,w1,e1,d A R,a O L,a R G,i M I,h O M,l3,b1,t0,w3,q8,h E B,d D S]),
  ([P A G J,P D F I,N I L O,N A B D,P I L R,P R S T,N E J K,P L O S],[a1,a0,c0,a6,a5,a3,a2,a4,j Q S,d5,c T L,i4,a S R,a8,c T R,y0,d A T,e F D,f M B,f M T,b T L,d G T,i M I,i M K,e B D,b1,e F I,g D B,h E B,h A J,w3,c B G,n0,f J D,e A F]), ([P D E I,N A G J,N E J K,P K Q R,P F O Q,P B D E],[a1,a0,a6,c E F,d5,f K S,n0,c B G,e Q O,h A J]),
  ([P B G J,P G M R,P L O S,P R S T],[a1,a0,a3,a2,b4,a8,b0,e Q J,f T S,i M I,e R T]), ([N I L O,P I L R,P R S T,N A B D,P L O S,N J K O,P B D E,N E J K,N K M Q,N F I L],[a1,a0,a5,a3,a4,b K L,j Q S,c I O,c M B,c T S,c D S,c O A,d D O,d B Q,c T L,a8,y0,a E F,j R A,h8,i O S,b7,d G T,i O Q,j R B,w3,h E B,j R D,f J M,i6,c A A,g K M,j O A,g T Q,h A J,e A L,e M I,i F J,f T A,g I F,e B A,h F O,c A K,f G M,g B T,i M I]),
  ([P I L O,N I J M,P R S T,P L O S,P B D E,N K M Q,P D E G],[a1,a0,a5,a3,j Q S,t7,b9,d5,b4,a8,y0,y1,c5,b7,b T L,d O Q,q4,i M K,i J J,l3,i J M,e Q O,c1,i F K,n0,f G M,e I E,d4,i M I,h I F]), ([P E F I,P L O S,P R S T,N J K O,P B D E,N E J K,N K M Q,P D E G,N E G Q],[a1,a0,a5,a3,a4,j O O,c I O,c M B,c T S,d B Q,o0,c T Q,t8,a8,y0,a E F,d8,h B D,d G T,d O Q,j R F,d K J,j Q T,c O A,j R E,d D S,b O J,i Q G,f G B,e M F,e Q L,b M D,i6,g K I,c A A]),
  ([P L O S,N J K O,P R S T,P B D E,N K M Q,P D E G,N E J K,N E G Q],[a0,a6,a5,a3,a4,j Q Q,a E D,c M B,c T S,m3,j R G,c T L,a G R,a8,y0,y1,a E B,a I B,a I D,u2,f1,t0,b7,b T L,j1,d O Q,q4,e2,l5,i M K,h O R,j Q T,j5,h O K,f9,g6,b M E,e Q O,i B R,f G B,n3,l0,h O E,e A L,j Q G,f T A,f T E,f T K,c O Q,h O M,c A L,h F K,i F K,f G M,d T R,i M I,h I A]), ([N L O S,N A B D,P L O Q,P M Q S,N K M Q,P G Q R,N O S T,N E G Q,P B D E],[a1,a0,a3,a4,d M D,j M I,t7,b9,b6,a8,i J M,j O Q,t6,c5,b7,d8,g2,l3,l2,e R A,i6])
]
private def rsT16 : List (List Lit × List Cid) := [
  ([P I L O,P L O S,P R S T,P B D E,N K M Q,P D E G,P G Q R],[a1,a0,a5,a4,j Q Q,j R F,b6,y0,d8,q4,j O Q]), ([N F I L,P L O S,P R S T,P B D K,P B D E,P D E J,N K M Q,P G R S,P G M Q,N A B D,N B G J,N I L O,N L R S],[a1,a0,a5,j Q Q,c D S,c O A,d D S,t7,c J F,d5,b6,b4,y0,y1,b7,n0,f J M,i6,d G T,w3,e A M,e B A,c A A,f T A,g K M,h F O,g B T,f G M,i M I]),
  ([N E J K,P D E G,P B D E,N K M Q,P R S T,N E G Q],[a0,a6,a5,a3,c T S,j Q S,m3,a R S,c D Q,c I M,d2,c T L,c T Q,a8,y0,y1,a E F,b7,e G S,b T A,b T L,c S S,j1,d O I,d O Q,d Q A,q4,i R J,a D E,b T D,e I T,j Q T,j5,q3,j R J,g6,b O F,i M K,j R I,j R K,b K T,b L S,b M B,e F G,e M G,e Q M,i B G,i F I,e M J,f G B,c D E,e E O,a M F,b O J,a B T,c A K,j R L,g E B,t8,f9,f1,t0,n3,h O R,j Q K,e A L,h I A,c O Q,f T A,i M I,h F K,f G M]), ([P M R S,N A B D,P F I O,P E J K,P K Q R,P E F K,P F K M,P B D F,P D E G,P B D E,P G M R,P R S T],[a1,a0,a5,a2,a4,e R T,i I M,j Q L,c8,b0,f T F,f T K,f0,y0,h I B,h I K,j1,g K D,h O K,c A I,e2,z8]),
  ([N A B D,N E F I,P M Q S,P R S T,N F G Q,P D E G,P B D E,P F K M,P E J K,P L O S,P G M R],[a1,a0,a6,a5,a3,a2,j Q S,a E D,b9,c8,b4,u2,f1,t0,a8,b0,y0,a E B,l5,b7,b T L,j1,q4,f9,i M K,j5,g6,j R O,i M I,b L L,e E I,e K Q,e O D,h I A,b L K,c B Q,c A L,a F O,e B L,e A D,i F K,h O M,e D D,g1,f B O,c D G,z8,h Q K,c A I,d J I,g K D,i O S,h L A]), ([N E F I,P L O S,P B D E,P R S T,N F G Q,P E J K,P D E G,P G Q R,N K M Q,N F G M],[a1,a0,a6,a5,a4,j Q Q,j R K,t7,b9,b4,h6,f1,t0,y0,y1,m8,b T L,j1,j5,i M K,h O E,h O R,g6,b G J,j R Q,a A L,d R D,y7,i R R,d T K,h I A,h I K,i Q G,i M I,h O K,d J K,b1,h L S,e2,f M D,f M R,c G O,g M F,q1,h Q K,c G F]),
  ([P B D F,N B G J,P L O Q,N I L O,P E F I,P A B D],[a1,a0,a2,a4,c J F,d5,b6,b4,b0,q0,d S D,b7,e2,c O A,h5,g1,i0,f K M,q8,a D I,e F T]), ([P A B D,N I L O,P B D E,P R S T,N E G Q,P E F I,P L O S,P E J K,P D E G],[a1,a0,a5,a3,a2,a4,j Q S,d R D,y7,f J B,i R R,a R F,c8,b4,h6,m8,a8,b0,y0,d R I,i Q G,o7,b7,e A F,h I J,j1,w3,a S A,j R S,i M I,d R O,h L S,j M K,d D S,h E B,b1,a D J,f M D,l6,g M E,c G A]),
  ([N F I L,P D F O,P R S T,P E J K,P K Q R,P D E G,P M Q S,N A B D,N B G J,N I L O],[a1,a0,a6,a5,a2,a4,j O A,j Q S,c D S,d D O,c J F,b6,b4,i4,b0,y0,f J E,f J M,i O S,a E D,f D R,d G T,a E B,d O Q,g T Q,e A L,u3,f T M,g K I,f J I,h I K,i F J,d T R]), ([N B D F,P E F I,P B D E,P R S T,N E G Q,P E J K,P D E G,P M Q S,N I L O,P L O S],[a1,a0,a5,a2,a4,j O F,m3,a E D,j R T,b6,b4,m8,b0,y0,f9,c A A,h B D,h D O,j5,o7,e I M,f D R,b T L,d G T,j O A,d K J,a S A,d O Q,i M K,g J F,g T Q,h E G,e L M,j R D,j S A,b A B,g D T,g F J,e J D,f T B,d L B,e R T]),
  ([P F I L,N A B D,P E J K,P R S T,N E K L,P M Q S,P L O S,N F I O,P D E G,P B D F,P E F I],[a1,a0,j2,a6,a5,a3,a2,a4,j Q S,b A J,a O F,d5,b4,a D T,a8,b0,f5,y0,u1,a O O,q0,j0,o7,f D R,b J J,i R J,b A B,e2,c Q S,a S A,d O Q,b R I,g1,a Q L,q8,e R I,i B J,i B S,i F L,a G B,f R Q,e I E,a K K,c B O,h I J,a K J,f J L,d L B,c A I,e A L,b1,f R S,f T M,f M J,f J F]), ([P L O S,P D E G,P R S T,P B D E,N E G Q,N K M Q],[a1,a0,a6,a5,a4,j Q Q,m3,j R M,t7,c8,b6,b4,h6,y0,y1,o7,e I M,c S S,j1,q4,a S A,a J G,j R K,h D O,j5,w3,g6,a O Q,i8,j R R,h B I,j R T,j S B,j S D,c O A,f R G,i6,e7,j R D,i Q G,h E B,d D S]),
  ([P D E G,P B D E,N K M Q,N E G Q,P R S T],[a1,a0,a5,a4,j Q S,j R M,j S E,t7,b6,y0,y1,o7,b T A,c S S,d O Q,q4,b T D,d M D,j R J,j O Q,d R D,d8,h I M,l3]), ([P E F I,P E K M,P G M R,P R S T,P L O S,P E J K,P G M Q,N D I O,P G R S,N B G J,N D F I,N K M Q,N E G Q],[a1,a0,j2,a5,a2,a4,a R T,q2,a R F,c M S,t7,b4,c R F,a Q E,d O O,d Q K,g R R,a O D,j0,h B I,h D O,l2,e2,c B O,c F M,g2,g1,i J M,f J L,f K D,c O A,j R S,e A L,e E O,f5,c A I,f T M,h I J,c Q S,f J F,d L B,f R S,b1,f M J]),
  ([P B D I,P F K M,P E F K,P G M R,P R S T,P L O S,P F I O,P E J K,P G R S],[a1,a0,a5,a3,a2,a4,j Q S,c8,b4,a8,b0,y0,i2,b T L,j1,f R E,i M K,v2,h I A,h I K,i M I,h O K,e R T,e2,f T K,z8]), ([N D E G,N K M Q,P R S T,N E G Q],[a1,a0,a6,a5,a3,a2,a4,j Q S,m3,t7,b9,b6,b4,a8,f4,c L B,w4,c L E,y0,g E M,c5,i2,i B A,b T A,j1,q4,a L D,u4,a I S,w9,i0,b T D,g J A,g J D,j5,a I T,d2,i1,c R R,g6,c M I,e F T,i F L,j R D,a D I,j S G,t0,h O R,g E I,j S I,c F Q,c A I,l4,f K B,f K M,g E K,e E O,g1,h I A,e2,d L B,q1,b1,f M R])
]
private def rsT17 : List (List Lit × List Cid) := [
  ([P M R S,P E J K,N B D E,N F I O,P D E K,P E K M,P G M R,P R S T],[a1,a0,a6,a2,a4,b1,f A K,b6,c E O,b0,f M M,g F F,e2,n1,c J A,c A T,f J O]), ([P E J K,N F I O,N B D E,P D E K,P E K M,P L O S,P G M R,P R S T],[a1,a0,a6,a2,a4,j S K,b6,b4,c E O,b0,i M I,e2,e B T,e S K,c J A,n1,f J O,c A T]),
  ([N G R S,N F I L,N Q S T,P L O Q,N I J M,P J K Q,P M Q S],[a1,a0,a3,a2,b4,a8,b0,i F J,b7,i O S,i F K,d D O,l3]), ([P D G R,N F I O,N D G J,P B F J,P G R S,P R S T],[a1,a0,e D O,e M A,b6,f J R,m2,c A T]),
  ([N K M Q,N E G Q,P R S T],[a1,a0,a6,a5,a3,a4,j Q S,j S J,t7,b6,b4,a8,y0,y1,j S F,b7,b T A,b T L,c S S,d G T,j1,q4,i4,m1,c E O,t5,c E T,b T D,h D O,d8,h B D,h B I,e2,x9,g T Q,h A T,c F F,d K I,c J A,d G K,b G J,a J S,i M K,j S L,t8,h A J,e T Q,j S M,j S O,g O L,g O S,i M I,u4,b1,f G M,f M F,b M M,a J M,h A M]), ([N D E I,P L O S,N E G R,P E F I,N K R S,N E G Q,P K M Q,N E I L],[a1,a0,a2,w3,b9,i L B,c5,h G T,d4,d D A,h D D]),
  ([P L O S,P E F I,N E G R,N K R S,P K M Q,N D I L,P B D J,P J Q S,N E G Q,N E I L],[a1,a0,a6,a3,a2,j S R,b9,c8,d5,a8,b0,c5,e F B,n9,i B D,a E T,n0,b F E,i4,b F D,l6,d S M,l4,c G A,g L K,i L B,d D A,h G T]), ([N F I O,N E G Q,P R S T],[a1,a0,a6,a5,a3,a2,m3,j Q S,j S Q,b9,d5,b6,b4,t0,a8,b0,y0,b O K,c5,j0,h B D,b L I,e F B,n9,x1,f F F,f F I,h4,h Q I,c S S,q4,j Q I,d K J,d K K,f L A,f R L,d M J,d Q G,i R B,b S L,c D Q,d2,t8,c J A,j5,b M D,h B G,a D D,d D K,c D J,f G B,h D F,h B L,d F M,d F O,i F G,e E O,j S O,a L M,g O R,g L M,u4,j S S,d G K,g L J,x9,c A O,t5,f K Q,n6,c I G,t6,h D E,i6,b J Q,c O B]),
  ([N E G Q,P R S T],[a1,a0,a6,a5,a3,a2,m3,j Q S,j S Q,j S T,d5,b4,a8,b0,y0,j0,b L I,e F B,n9,f F F,f F I,h4,j1,q4,b L F,d Q G,i R B,b S L,d2,h B I,j5,h D A,u2,f1,m1,c J T,f8,g6,d K A,l5,n3,n6,h Q B,h Q E,h B L,b L J,f9,d L B,d L D,d L R,f2,f G B,i F G,e B A,g B S,g D A,h T S,f S F,c O R]), ([P G R S,P B D F,P R S T,P K M Q],[a1,a0,a6,a3,a2,j Q L,j T A,i3,a8,b0,y0,f B D,f D L,i F T,a R E,a T M,v2,h Q I,x8,g1]),
  ([N K M S,N M S T,P L O Q,P E G Q,N Q R S,N E F I],[a1,a0,j2,a6,a3,a4,b Q G,d L D,b4,f1,a8,b Q E,b J J,i O G,d J E,i D L,e B I,j O Q,g E L,c R B]), ([P K M Q,N E F I,P R S T],[a1,a0,a6,a5,a3,a2,a4,j Q S,j T A,u2,f1,a8,b0,y0,l5,b7,f D L,f F I,b T L,q4,h5,b S L,j T D,i D S,i F G,a R E,e B I,j T B,e E O,g E M,f9,u4,f K B]),
  ([N E F I,P R S T],[a1,a0,j2,a6,a5,a3,a2,a4,j Q S,j T A,j T E,c8,b4,f1,a8,b0,y0,a Q T,a R A,y1,b7,i2,b T A,b T L,j1,q4,h5,b T D,h J D,i E D,i0,a R D,e B I,j O Q,i1,g E M,g E O,d M D,u4,i F L,e E O,v2,f K B,f R E,c A K,c A I,f S K,g K Q]), ([P G R S,N K M Q,P R S T],[a1,a0,a5,a3,a4,j Q S,j S Q,j T F,t7,d5,a8,y0,b K S,q0,i2,j1,i F T,e2,g R M,a R E,g1,b A S,e E O,v2,e S I,f K D,x8,c B Q,j M L]),
  ([N K M Q,P R S T],[a1,a0,a6,a5,a3,a4,j Q S,j S Q,j T F,j T G,t7,b6,b4,a8,y0,y1,a Q T,a R A,d8,b7,b T A,b T L,q4,h I T,h5,i F K,b T D,i E D,b G M,i0,l3,d M D,i F L,c I B,i1,g B R,e I A,g Q S,i4,d T F]), ([N F I K,P G Q R,P E G Q,N D G J],[a1,a0,a6,a2,a4,b9,c Q G,b6,b0,c5,i2,e6,l2,m2,w9,a J F,e I A,a J E,i4,d S L])
]
private def rsT18 : List (List Lit × List Cid) := [
  ([P R S T],[a1,a0,a3,a2,a4,j Q S,j T A,j T F,j T I,b6,a8,b0,y0,d8,b7,x1,f D L,f F I,b T L,b S L,d K D,i D O,a R E,j T J,f B F,d L D,i F G,e E O,e S I,j T B,w9,g E M,f9,u4,f K B]), ([P G Q R,P G K L,N D K L,N D F I,P B D J,P E G Q],[a1,a0,a6,a5,a3,a2,a4,c6,c8,b4,i3,a8,b0,g4,b K S,i2,e E K,e O I,f A T,a D B,f K B,f L S,f R E,f9,c A K,c A G,c A I,x8,f S K,g1,g I L,e2,h Q I,m8,c D G,g K Q,h Q K,b K R,c E L,d M Q,f G T]),
  ([P D F J,P F G Q,P G K L,P G J O,P O R S,P B D F,P F I L,P J O Q],[a1,a0,a3,c6,e K M,h6,a K A,e J R,i E T,i F B,h R R,v3]), ([P F G Q,P A D I,P E J M,P O R S,P G M O,N I J M,P B D I,P G K L,P G J O,P B D F,P F I L,P J O Q],[a1,a0,a6,a5,a3,a2,a4,j T M,c8,i3,b0,f4,g1,e2,f K A,z8,e E B,d T G,i F E,f J G,m9,c4]),
  ([N K M Q,P B D F,P E G Q,N D E G],[a1,a0,j2,a6,a5,a3,a2,a4,c6,t7,b9,c8,b6,b4,h0,h6,a D T,a8,f4,a Q T,c L B,c L E,g E O,g E M,c5,g E J,b O A,b7,i2,a S L,i B A,u4,b E K,a I S,w9,a S M,i0,d2,l2,i1,a R T,j T L,b G K,i D J,c9,h7,d L O,n8,b M J,g E K,g2,g E L,u5,l4,f8,j T O,h R F,c R D,c R E,i M F,v4,e Q B,j A K]), ([N F G Q,N B E J,N D F I,N L O R,P E G Q,P G M O,P B D F,P K M Q],[a1,a0,a3,a2,c6,b9,c I M,a8,b0,n8,c5,f D L,f D R,h Q I,l2,c J A,g1,h Q B,a F J,x8,v8,d K Q,i F E,b R R,d T O,e O K,c A L,f J F,c3,i R D,c B M,g9,f B L]),
  ([P G Q S,N E F J,N M Q S,N K M R,N D E G,N A B D,N L O R,P F G Q],[a1,a0,j2,a6,a3,a2,a4,m3,b9,c8,d5,i3,g E O,c5,q0,e E B,e M R,f B B,c A K,f K A,c A L,z8,u5,d T O,c A G,g E K,f S K,v8,g I L,i R D,g9]), ([P F I L,P F G Q,P J O Q,N D E G,N M Q S,N K M R,N A B D,N L O R],[a1,a0,j2,a3,a2,a4,c6,m3,d I O,b9,c8,a8,c L B,g E O,n8,g E M,c5,g E J,b7,i2,c A K,g E B,h5,b E K,a I S,f9,i0,d2,j T Q,i1,o7,j T M,g1,f B M,j T S,i F E,v8,g E K,a F E,u5,j T O]),
  ([N A B D,N D E G,P E G Q],[a1,a0,j2,a6,a3,a2,a4,c6,b9,c8,b6,b4,a8,b0,c L B,g E O,c5,b7,g E M,i2,h5,c A J,a I S,w9,i0,d2,f9,l2,i1,j T Q,j T L,b L I,b O K,g3,f D R,i D B,i D J,b L T,n8,j T R,j T T,a K I,a T R,c B M,f8,a K G,x5,f B F,c A G,f B M,v8,f R E,g1,i F E,f J F,d T O]), ([P G Q S,P F G Q,P B D J,P A B D,P B D G],[a1,a0,a6,a3,a2,a4,d S M,a T B,i3,b0,a K B,e E B,a K R,q1,g1,e2]),
  ([N M O R,P A B D,N D E G],[a1,a0,a5,a3,a2,a4,b9,c8,a8,d I D,v8,f4,c5,g E J,b D S,g E K,m9,l4,e F K,l6]), ([N D E G,P E G Q],[a1,a0,a5,a3,a2,a4,c6,l A A,b9,c8,b6,b4,a8,b0,a J A,c B I,c L B,c L E,g4,l A D,c5,g E J,b7,g E M,i2,g F E,a A L,h5,u4,a I S,w9,i0,a F B,f K B,d2,i1,e E K,e A A,b G K,i D G,i D J,d J Q,n8,e G G,i F E,a D J,e E M,l A B,l6,l4,g E K,h7,f D R,j T R,b R R,i R D,c F L,c3,g9,h Q F]),
  ([P F I L,N Q S T,N I K M,P E F I,N G Q R,N B D G,N F G Q],[a1,a0,a5,a2,a4,h R F,b4,t8,d D A,b0,v8,f5,j0,o7,b K E,a S A,m8,a Q L,q8,f A B,i D J,f R M,b K K,g9,c I T,i R D,g S D,f D R,b G F,h7,b G K]), ([P M Q R,N G Q R,P E M Q],[a4,b G K,h E I]),
  ([N L O R,P G M O,N I K M,N F I L,P E G Q,P A B D,P B F J],[a1,a0,a6,a5,a3,a2,c6,l A E,b I Q,b6,f8,a8,b0,v8,n8,g4,a J F,d R B,b7,b G F,e G G,f A E,i F E,e S E,a J E,t5,f G G,a D J,a L G,e B J,b G K,d S M,f L A,c9,h7,m2,a F T,c A S,c J B,a A T,f J O,g S S,e S J,e A B,c I M]), ([P G M O,P A B D,N F I L,N I K M,P E G Q,P B F J],[a1,a0,a6,a5,a3,a2,c6,l A E,v5,b6,h6,a8,b F K,b0,v8,g4,a J F,d R B,b O E,b G F,e S E,a J E,c E T,b G K,i D B,h7,b J T,i K B,x1,d L L,c I S,n1,m2,e S J,d S M,i E M,d6,h F J,d I B])
]
private def rsT19 : List (List Lit × List Cid) := [
  ([P L O R,P A B D,P G M Q,P D G Q,N B D E,N D G J,N F I L,N K M R,N I K M],[a1,a0,a6,c6,b J T,i K B,d I O,c Q G,b6,b4,c E T,d L L,c I S,n1,m2,d S G,d S M,g F F,i E K,i E M,i M M,h F J,d I B]), ([P A B D,N F I L,P E G Q,N I K M,P B F J],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,l A J,c8,b6,a8,b0,v8,a Q T,a R A,g4,a J F,d R B,c D K,e S E,a J E,t5,i D B,l A G,m0,h7,e F B,x1,f F G,l6,l A K,b D E,c J B,d D L,d G J,d G Q,a F T,i R D,m2,e E M,d S G,i E K,g I B,i K O,c G B]),
  ([N L O R,N J K R,N A B D,P K M Q,N J M S,N I K M,N G Q S,N F I L],[a1,a0,a6,a3,a2,a4,c6,d D L,b I Q,c T D,d B S,i4,f8,a8,b0,v8,n8,n9,i F E,i K L,n0,g S D,g S J,c E A,c O D,c L M,f J E,i6,i K J,e M E,t6,d G Q,g O A]), ([N F I L,N I K M,P E G Q,P B F J],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,l A L,b6,b4,f8,a8,d D A,b0,a Q T,g4,a J F,i4,b7,e S E,e I B,z6,e J I,l A G,i E K,h I Q,h7,d L D,d L L,n9,i G M,i E M,h9,i J Q,i M M,c D S,c O A,d I B,f J E,i6,e M E,c A A,g O B]),
  ([N G Q S,P K M Q,P M O R,N F G Q,P E G Q,P F I L],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,b4,h6,b5,a8,b0,g4,h T G,b7,n9,h Q I,i E K,b I F,h5,b A R,h R F,i0,v3,h T I,i F B,c K O,q8,f1,t0,j L M,h R G,d M Q,i F E,i M M,m0,d E Q,c O S,g S L,f S A,f S D,i E O,e A G,c M E,n3]), ([N I K M,N F G Q,P E G Q],[a1,a0,a6,a5,a2,a4,c6,l A E,b0,v8,a Q T,g4,a J F,e S E,a J E,l A G,h7,h Q I,c J A,l A O,l A Q,e B J,e I B,e S G,f1,i4,l A F,d S M]),
  ([P F I L,N F G Q,P E G Q],[a1,a0,j2,a6,a5,a4,c6,l A E,l A R,b9,h6,a R A,g4,b J J,c5,e S E,f5,b A E,h R F,f1,h Q B,v3,e B J,i M F,b G M,b G O]), ([N G M O,P B D E,P J K O,P I K O,P E F K],[a1,a0,a5,a3,a4,b9,d5,a8,g S E,g S I,c5,d F Q,d4,e Q M,n0]),
  ([N A B D,P F L R,N J M R,P D F I,N I J M,P O R S,N G Q S,P J K O,P I K O,P E F K,P A F I],[a6,a5,a3,a2,d B T,i4,d B F,f4,f J E,l A T,i F E,m9,e M K,e Q S,g O D,i6,t6]), ([N K M Q,N G Q S,N I J M,P E G Q,P E F K,N F I K],[a1,a0,c0,a6,a5,a3,a2,a4,c6,l A E,e8,a T Q,t7,b9,b6,b4,h6,a8,f4,a R A,g4,c5,b D I,b7,b I F,i F F,c D R,e6,l2,i B T,c9,h8,d O S,i E R,n8,i E S,i M F,i M G,d G Q,x6,d E K,b D E,l B A,d R B,t5,n1,m0,h F L,i F E,e S O,m9]),
  ([P J M O,P E F L,N J M R,P D E J,N D G O,N G Q S],[a1,a0,a3,a2,c6,g I M,h6,d B F,h F L,i E Q,d G Q,i M D]), ([N F L R,N G Q T,N F I K,N A D I,N D G M,P D I K,P E F L,N F I L,P M O R,N G Q S,P E F O,N E J K],[a1,a0,a3,a2,a4,c6,a K E,a O G,c T L,c T Q,b6,a8,c T R,d G Q,a K F,d8,b7,i E K,b O J,a B R,i E M,c B R,h F J,d I B,i F E,i M M,g G T,g I A,d D L,d G J,x6,g I B,i O I,c D B,i G M,i K J]),
  ([N B D E,N G Q S,N J M R,N F I L,P I K M,P K M Q,P G M Q,P D G Q],[a1,a0,a6,a3,a2,a4,c6,b9,c8,b6,b4,i4,m1,t5,c E T,a8,b O L,b0,c5,f B F,d8,b G A,e F B,x1,e6,l6,n1,m2,l4,e S J,d S G,d S K,d S O,e D Q,l B D,m9,l B E,h F I,i E M,i Q B,d D O,i J R,b D E,n8,m0,i F E]), ([P F L R,P E F L,N G Q S,N J M R,N F I L,P B D J,P D F L,N D J K],[a1,a0,a5,a3,a2,a4,c6,a O G,g O D,g O A,c D E,c R G,b6,a8,f4,h D T,e3,d8,a L D,i E M,e D S,a L E,i Q B,m9,a D A,d D O,e D J,i J R,b D E,n8,g G T,i F E]),
  ([N G Q S,N F I L,P I K M,P E G Q,P E F K],[a1,a0,c0,j2,a6,a5,a3,a2,a4,c6,l A E,b9,d5,b6,b4,h6,f8,a8,b0,a R A,g R O,g4,a J F,c5,d8,g2,b D I,b7,i E K,b I F,a J E,c D R,l2,l B B,b D O,i B T,n9,d O S,i6,i E J,i E S,l B F,d R B,z6,n0,t6,c A A,f J E,d4,c L Q,e M E,e E Q,a R M,a M G,e J B,a M F,a J Q,a I G,l B G,b B R,d G Q,t1,i M D,i E M,i E Q,g O B,m9,d I B,i F E,i M M,m0,g S I,d D L,d G J,x6,g S J,i O I,c D O,i G M,i K J]), ([N F G Q,P E G Q],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,l A R,l A S,b9,b6,a8,b0,a Q T,g4,a J F,f8,a T S,c5,b7,e S D,e S E,a J E,d8,g2,b A S,l A G,c D R,e6,g6,c9,f K F,l B I,e E M,e I B,i4,d S M,m2,x1,e T T,y1])
]
private def rsT20 : List (List Lit × List Cid) := [
  ([P D G J,N Q S T,P J M Q],[a1,a0,a3,a2,a8,b0,b7,x1,e T T,y1]), ([P G Q S,P E G Q],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,l B J,b9,b6,b4,a8,b0,a Q T,g4,a J F,e B J,e I B,e S G,c5,j0,b7,e S E,a J E,f1,c B E,i4,h5,l A G,d8,e2,d S M,i0,c9,c J A,l B K,a F S,a F B,m2,e A E,u4,e6,c A S,g2,q8,f5,v8,h7,i D J,b K E,f A O,g9,i R D]),
  ([P E F I,P F I L,N L M R,N G Q S],[a1,a0,a2,a4,c6,h6,t8,b0,f5,o7,b K G,a S A,v3,a Q L,i F B,q8]), ([P D F L,N E J L,P A D E,P K M Q,N G Q S,P L R S,P B D F],[a1,a0,a3,a2,f R R,h6,a8,b0,i F B,b7,g3,n9,f S D,h5,d2,e A G,n3]),
  ([N L O R,P M O R,P B D F,N G Q T,P A D E,N G Q S,P J M Q,P F I L,N F G M,P K M Q],[a1,a0,a6,a3,a2,a4,c6,b9,b4,a8,b0,n8,y8,b7,i E K,i F E,g S L,h M K,h M L,h M M,b K L,g9,x5,g6,v3,f B M,g S E,l B O,g1,c O S,e K J,m0,c K O,h T J,h T L,i G M,e K O,i O I,c O K]), ([P L O R,P M R T,P D E Q,P A D E,P K M Q,P B D F,N G Q S,N A B D,P J M Q,N K M R,P F I O,N F G M],[a1,a0,a6,a5,a3,c6,d I O,b9,c8,b4,a I L,a8,b S O,g4,b7,i E K,b I F,j3,h5,i E S,i M M,i D J,h T B,n2,d M Q,g6,c M R,h Q T,h R O,h S A,i G A,i G D,e K J,e E G,e K O,e O B,e D B,e J T,g1,f B M,c D G,z8,h S T,c A I,d J I,g M L,i Q B,h K S]),
  ([P E F K,P I L R,N A B D,N D F M,N E F J,P M R S,N E Q S,P F K M,P K M Q,P E K M],[a1,a0,a O R,e O B,c8,h K T,z8,g M M,c A G]), ([N B D I,N E Q S,P M R S,P I L R,N D F M,P I K M,N A B D],[a6,c A F,c A G,g E F,g M M,h K T]),
  ([N I J M,P F I L,P F G Q,P B D F,P J O Q,P K M Q,N A B D,N E G O,P D E Q,N G Q S,N G Q T,P J M Q,N F G M,N K M R],[a1,a0,a6,a3,a2,a4,c6,m3,d I O,b9,h6,a8,b O L,d O S,l A A,c5,w6,b7,e F B,i B E,a G R,l B M,i E S,e J K,f1,t0,d K B,l B R,n8,l B Q,b M L,c S I,d A M,d F I,m9,v8,c E I,i I A,i E Q,d O M,i M D,b T D,v3,e D B,h R M,h S E,e K I,f B S,e L B,a I B,l B S,l B T,c M G,g6,e M D,a T E,u5,j T O]), ([P L O R,P F J L,N K M R,P D E Q,P A D E,P K M Q,P B D F,N G Q S,N A B D,P J M Q,P F I O,N F G M],[a1,a0,a6,a5,c6,l B R,b9,b4,a I L,g4,i O D,j3,d J I,h T A]),
  ([P I L R,N B D I,P M R S,P I K M,N A B D,P D E Q,P A D E,P B D F,N G Q S,P F I L,N M O R,N F G O],[a5,a2,h S E,h R B,f4,d O L,e L B,i G B,l B T,e D B]), ([P F I L,P K M Q,P E G Q],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,l A S,l B L,b9,c8,h6,i3,a8,b O K,b0,a R A,g4,a G R,a J F,b7,b K S,b L I,i B K,b I F,b E J,b L F,b L T,i D B,g R G,w6,d O S,l B M,f1,m1,c K B,t0,j L M,e B G,b3,d R B,e J L,e J O,l D A,a T T,b I Q,e M B,e K J,g1,f B M,x5,o1,l D B,y8,l B Q,h M L,b O M,l D D,n5,v3,i E L,i E O,i M D,d J L,i I D,i O O]),
  ([N F I L,P E G Q],[a1,a0,a6,a2,a4,l B L,b9,d5,f8,b0,a T S,q0,b A S,e2,g6,c J A,l B I,l A O]), ([P M Q S,N G Q S,P E M Q],[a4,b G M,h I T]),
  ([P E G Q],[a1,a0,a6,a5,a3,a2,a4,c6,l A E,l B J,l B L,l D F,b9,c8,b4,h6,i3,a8,b0,f4,a Q T,a R A,g4,a G R,a J F,l D E,c5,b7,l D G,b G A,b I F,i F F,b A E,d K T,i M F,i D B,h8,g2,v3,d O S,n8,f1,m1,j L M,b K L,i E S,d R B,e J L,e J O,h R M,h M K,i F E,h S E,l D D,e L B,a K Q,a I B,g1,c M G,e2,z8,d T G,e O G,g E E,g E F,m9,u5,c4,f J G]), ([P I K M,P F I L,P B D F,N G Q S],[a1,a0,c0,j2,a6,a5,a3,a2,a4,c6,d9,b9,b4,h6,b J J,a S R,a8,b0,f4,g4,m3,c5,b A I,e K E,f5,h M B,i E K,b I F,b A E,h Q G,a G S,f1,t0,b D Q,h R F,h Q B,e1,h R G,a Q R,v3,a R O,d M Q,h T I,i M D,i M F,i M M,c K O,b G M,c S F,y8,b G G,b G O,m0,c S L,c O S,u1,h A F,i B I,c M K,f S A,f M A,e A F,e B B,f L B,g B O])
]
private def rsT21 : List (List Lit × List Cid) := [
  ([P F I L,P B D F,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l D J,d5,b4,h6,a8,b0,g4,m3,v8,b7,b K S,i E K,b I F,h5,b E J,h E R,h R F,i D B,i0,a Q R,d K L,v3,w6,h T F,h T I,i F B,l B M,c K J,c K O,f1,t0,g R B,h R G,d M Q,i F E,i M M,m0,c S F,d E Q,c O S,u1,g S L,f S D,l B O,a G F,h7,e R Q,h A F,i B I,c M K,f S A,f L I,e A F,f M B,f L B,e B B,g B O]), ([N I O R,P M Q R,P Q R T,P I O Q,N A B G,P A D E,N E I O],[a1,a0,c0,a3,a2,c6,c L R,d5,a S R,a8,b0,t2,f J D,f K S,d B A,f M B,g B L,e B B]),
  ([P M Q R,P A D E,N I K M,P B D F,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l D K,b I Q,c8,d5,b6,h0,a8,c T G,b0,d K M,g4,c D M,c S T,f8,b7,i E K,b I F,b S G,i F F,a B M,b T I,d L D,i K S,i M O,h E S,b G M,z5,g T M,e D E,d D Q,d L L,g S D,c O F,a L A,g T T,i E F,d E A,i6,h A A,e A F,e R D,f T T,l D L,i K L,n8,i J Q,w3,o5,f J D,f K I,g B K,a B F,e B B]), ([N M Q R,N I K M,N K M S,N J M O,N J M R,N F I L,P B D F],[a1,a0,a6,a3,c6,d9,h7,b I Q,d I Q,b6,a D T,f8,a8,c9,h4,n9,d2,i6,u6,c O A,g S Q,i J R,c O D,n8,i K R]),
  ([N I K M,P B D F,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,l D K,b I Q,b4,h0,a8,b0,v8,d K Q,g4,b7,i E K,b I F,i E Q,i M O,i D B,d D Q,d L B,i E S,l D O,b G K,c1,i F F,l D M,b G F,g T T,c B F,c B G,m0,h E A,u1,d I B,l3,i M M,c T I]), ([N L O R,N I K O,P I K M,P B D E,P Q R T,P M Q R,N A B G,P I O Q,N E I O,N J M Q,N J M S,N F I L],[a1,a0,a6,a5,a4,c6,d D L,b6,f8,n8,d8,l3,i K L,u1,c L R,l D L,e9,c B F,g S M]),
  ([P M Q R,P I K M,P B D E,N F I L,P B G J,N G Q S],[a1,a0,c0,a6,a5,a3,a2,a4,c6,d9,d5,b4,h0,b5,f8,a8,b0,f4,g4,c I F,c S T,m3,b D I,b7,e A F,t9,f T T,b I F,b S G,i F F,a E A,b T I,h T G,e Q T,i M O,b G K,b G M,z5,e L F,g6,d D Q,c S O,g S D,g S E,h D S,g T T,e R D,d E A,d F Q,t1,h A A,i B F,e Q R,l D R,i J Q,i M M,w3,o5,d I B,h E A,c B G,f J D,f K I,g B K,a B F,e B B]), ([P B D F,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l D K,l D Q,b9,d5,b6,b4,b5,a D T,a8,b0,f4,c S T,m3,f8,c5,b7,h T G,q0,d8,g2,g6,e2,l2,i6,a G D,n9,e Q S,l D S,m9,c S L,h8,e R S,n8,e R M,i M G,x6,d E K,l A T]),
  ([N K M Q,N I J M,P O R S,N G Q S,P D F I,N F I K,N M Q R],[a1,a0,a6,a3,c6,d9,l D T,b O T,d F K,d I E,c9,d O O,a T Q,b9,h6,b5,a8,c L J,c S T,m3,a D S,d O S,b I F,c K E,c5,b D S,h T G,h B J,c D R,z4,i E S,c F Q,c G S,i M F,i M G,d G Q,x6,d E K,h E O,l B A,t5,i S F,l A T,d F A,i F E]), ([N F I L,P O R S,N G Q S,P I K M,N M Q R],[a1,a0,c0,a6,a3,a2,a4,c6,d9,l D T,b9,c8,d5,b6,f8,a8,b0,c S L,d Q R,c F L,c5,d8,g2,b D I,b7,b I F,l E A,i B T,e F B,n9,h D D,d O S,d4,i E S,n0,i4,l B F,l6,g L K,l4]),
  ([P M Q S,P G M Q,N G Q S],[b G O,b G M]), ([P F I L,N M Q S,P I K M,N G Q R],[a1,a0,c6,d9,b9,h6,m3,c5,h R F,b A E,v3,h Q B,i M F]),
  ([N M Q R,P I K M,N G Q S],[a1,a0,a6,a4,c6,d9,l D T,b4,c S L,d Q R,c L J,l E D,b I F,l E E,l E B,d I B,n8,h E Q,h8,c E T,j O A,j F R,c A A]), ([N O R S,N F I L,P I K M,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l E F,d5,b6,h0,f8,a8,b0,d I B,n8,g4,d8,b7,i E K,b R A,b I F,i F F,f G J,i M O,h E Q,l3,d D Q,c E T,g T T,l D S,w3,n0]),
  ([P J M S,N G M S],[a1,a0,a3,a2,b E R,a8,b0,b E S,b7]), ([N F I L,P I K M,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,l E F,l E G,d5,b6,b4,f8,a8,b0,g4,b R O,d8,b7,i E K,b S G,i F F,i F E,f G J,i M M,b G M,g S D,d D L,l E I,d E A,l3,i K L,h A A,u1,c L R,m0,t5,n0,l D S])
]
private def rsT22 : List (List Lit × List Cid) := [
  ([P I K M,N G Q S],[a1,a0,j2,a6,a5,a3,a2,a4,c6,d9,l D T,l E F,l E J,b4,b J J,a8,b0,f4,g4,m3,a D S,b A I,f5,i E K,b I F,i F F,h T E,h Q G,a F I,u2,m1,c G M,z5,c I J,c I K,l5,h R G,g S J,a R O,f9,d M Q,m8,d R Q,i M M,h A F,c M K]), ([P F I L,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l D K,l E K,d5,b4,h6,a8,b0,g4,c D M,c L J,m3,a D S,b J R,b7,i E K,b I F,d L E,h5,h E R,h R F,i D B,i0,d K L,v3,w6,h T F,i F B,l B M,c G R,u2,c A L,m1,c G M,g R B,e2,l5,a B B,h R G,f9,e A F,d M Q,j F R,j Q R,i M M,h7,h M O,d E Q,i F F,m8,h A F,i B I,c M K,f R T]),
  ([P O R S,P M Q R,P Q R T,N E I O,N G M O,N J M Q,N F I L,P K O R,N G M S,N K M S,N I K M],[a1,a0,a6,a5,a3,a4,i E I,i K R,b I Q,d I Q,d5,b4,c T K,a8,d B E,c L R,i M M,h5,d D L,i R S,i0,l3,n0,u1,e A F,g S A,l D L,c B F]), ([P M Q R,N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l D T,l E K,l E L,d5,h0,a8,b0,f4,g4,c S T,b J R,c T G,f8,b7,i E K,b I F,b S G,i F F,b T I,d L E,f G J,i M O,b G K,h E S,b G M,z5,i B G,d D Q,d L L,g S D,n5,g T T,i E F,d E A,h A A,l E M,d I B,n8,h E A,i J Q,c E T,j O A,w3,c A A,d R G]),
  ([N E F O,P D E G,P K M Q,N B D F],[a6,j O A,c E T,c A A,j F R]), ([P B D E,N E I R,N K M S,N I K M,N B D F,N E I L,P D E G,P K M Q],[a1,a0,a3,c6,j F R,d I Q,d5,a8,t6,n9,n0,c L M,g M D,i K O,d G Q]),
  ([N G Q S],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l D T,l E K,l E L,l E O,c8,b6,b4,a8,b0,g4,c L J,v8,f8,c S L,h7,i E K,b I F,e F B,x1,l E Q,h E M,h E Q,d E E,d I B,h J A,i F E,i K R,i M M,g S D,d D L,c I T,g S J,m2,l E R,i4,t5,d S G,l6,h E O,g I B,d G Q,c G B,i K O]), ([N I L R,P I L O,P A B D,P J M Q,P Q S T,P K M Q,N J M O,N F I L],[a1,a0,a6,a5,a3,a2,d9,l E S,o6,c D T,c8,b6,a8,b0,b A O,e F B,n9,x1,h4,c K O,l6,f J M,f J S,c I M,c G B,e A T,e D M,g B F,g L O,g S S,u1]),
  ([P O R S,P K M Q,P D E K,P E F L,N K M S,N I K M,P A B D,P J M Q,N F I L],[a1,a0,a6,a5,a3,a2,a4,c6,d9,b Q A,d D D,d L D,a O G,d I Q,b4,a I F,a8,v8,g4,b S M,h B E,h4,i M M,h B L,b7,f F K,d L K,c D Q,d D L,h T M,f G G,l E T,i K O,d G Q,b D D,h E O,h G K,m0,g S S,j4,f A E,e D K,f L O]), ([N M Q R,N F I L,N I K M,N B D E,N K M S],[a1,a0,a6,a3,a4,c6,d9,h7,d L D,b I Q,d I Q,i4,t5,c E T,a8,c S L,b S M,c9,h4,x1,f F K,a R S,a R R,c F F,l F A,d I B,n8,h G L,l A K,j4]),
  ([N O R S,P M Q R,N B D E,P M S T,P K R S,N F I L,N I K M,N L Q R],[a1,a0,a6,a5,a3,a2,a4,c6,d9,b6,b4,i4,c E T,a8,b0,b S M,d I B,n8,d Q Q,b7,f F K,b D G,h E A,b Q S,f G J,h G L,i K B,g T Q,b G S,h D O,h A M,c I S,e G J,f A G,b G T,c F F,n1,a L G,a J S,g F F,m2,a J M,h F J,h2,f M F,g Q M,u4]), ([P E J K,P O R S,N B D E,P G S T,N A G M,P E K M,N F I L,P K O Q,N D G M],[a1,a0,a6,a2,a4,d9,b6,c E O,b0,c F A,x7,g F F,e2,n5,n1,c J A,c A S,f J O,e B O,f M M,x2,c F G]),
  ([N F I L,N K M S,N I K M,N B D E],[a1,a0,a6,a5,a3,a2,a4,c6,d9,d D D,d L D,l F B,b I Q,d I Q,b4,h0,i4,m1,t5,c E S,a8,b J R,d K M,v8,g4,h B E,i8,b7,d L E,h B R,i K S,i M O,f G J,a T G,b K B,b M K,d B J,d L L,l F D,i M M,d D L,l3,u1,q4,m0,g S S,g T D,b F T,b G F,e G G,f A E,i J I,b G K,l F E,c D Q,c F D,g S O,f L O,a J O,e D K,a J M,g L S,f M F,u4]), ([N K M S,N I K M,N B D E],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l F F,d I Q,b6,b4,m1,c E O,a8,g4,b K S,j0,t8,f5,e2,b7,i K S,g R M,o7,h4,b K E,c J A,h5,a S A,h7,m8,i0,h D O,q8,c F F,i B J,e G J,f A G,f M M,g F F,c B L,f J O,n1,h D L,c A T,d E Q,h B I,f G T,b K Q,d M Q]),
  ([P F I L,N I K M,N B D E],[a1,a0,a6,a5,a3,a2,a4,d9,l F G,b6,b4,m1,c E O,a8,b0,j0,t8,f5,b7,f B Q,f F L,o7,e S L,h4,b K E,h5,c J A,a S A,n1,d L A,m8,i0,b S K,h D O,q8,c F F,f G S,e D A,d M O,f J O,h B I,c A T]), ([P E J K,N I K M,N B D E],[a1,a0,a6,a5,a2,a4,d9,l F G,l F I,c8,b6,c E O,b J R,b0,c F A,b I S,e S L,f B Q,h4,h K B,g5,a J G,c F E,n1,c J A,h7,c F B,h A E,c A S,c I S,f J O,h D G,e B O,q4,i J I])
]
private def rsT23 : List (List Lit × List Cid) := [
  ([N K M Q,P I L O,N E J K,N M S T,N I K M,P E F L],[a0,a5,a3,a2,d L A,i J M,a8,b J R,b S K,u1,d L E,c3,g S O,f F M]), ([N L O Q,P O R S,P A B D,P J M S,P D E J,P B E J,P M O R,P E F L,N O Q S],[a1,a0,a3,a2,a4,l E S,d G F,c3,a8,b0,m0,b I L,b7,f A E,b I K,f G G,g S S,f S I,g Q D,h2]),
  ([P I L O,N I K Q,P E F L,P A B D,P J M S,N E J K,N M S T,N I K M],[a0,a5,a3,a2,c6,d9,l F K,c I M,d2,a8,c T R,v8,d K Q,d K R,g4,b L I,f F G,b S D,f F S,b R R,i K E,n8,l F L,x9,d G J,d G K,i R D,i K T,f G A]), ([P K M Q,N K M R,P E F O,P L O R,N L M Q,N D G Q,P D E K],[a1,a0,a3,c6,j4,d I O,a8,h G L,f F G,d I B,i Q L]),
  ([P F O Q,P M Q R,N I K Q,P A B D,P B D G,P K M S,P D E K,P E F O,N E J K,N K M Q],[a0,a5,a3,a4,c6,h A J,h A T,a8,g T Q,g4,g Q E,f F S,h2,d L J,i J I]), ([N G S T,N F I L,N D G M,P D I L,P Q R T,P M Q R],[a1,a0,a3,a2,i J I,h0,a8,b0,g K G,i I R,d D Q,i Q E]),
  ([N I K M,N B D E],[a1,a0,a6,a5,a3,a2,c6,d9,l E S,l F G,l F I,l F J,c8,b6,b4,i4,m1,t5,c E T,a8,d D A,b0,a R S,j0,h B E,b L O,e F E,e T L,f F L,i E E,i F G,a R R,d D K,b L M,l6,c F F,l F M,b A M,c G A,c I S,d D L,b A L,m2,q5,d S M,d S Q,g L M,g O O,d Q J,f F J,l F O,h7,d L A,l F Q,b S K,t3,d G T,d G O,l F R,h2,g Q J,g Q K,i Q Q,d D Q]), ([P K M S,P G S T,P A B D,P I K M,P B F I],[a1,a0,a3,a2,b9,c8,b6,a8,b0,c5,e F E,e T L,l6,m2,l4,h2,g Q G]),
  ([N J K Q,N Q S T,N K M S,P E F L,N E J K,P E F O,P J O Q],[a0,a5,h A J,b L S,c T L,d I A,g S O,i M L,u1]), ([P O Q S,N E J K,P D E M,P M O R,P E F L,P A B D,N J M O,N D G S,P J O Q,N K M S],[a0,a5,a4,g Q O,c T L,b R Q,i M L,u1,m0,g S O,g S S,e G E,a M J,a J M,u4,f M F]),
  ([N L O Q,N O Q S,N E J O,N D G S,P E F L,N I J M,N J M Q,N F I K,P A B D,P D E M,P M O R,N E J K,N J M O],[a0,a5,a3,a4,c6,d G F,o0,b R A,a8,m0,g S O,g S S,n8,a J M,e G G,f F Q,f M F,x6,u4,i J K,a M J,i M J,g Q Q,d G Q,h F R]), ([N E J K,P D E M,P A B D,P M Q R,N D G S,P E F O,N K M S,N F I L,N I J M,N E J O,P E F L,N F I K,P J O Q],[a0,a5,a3,a4,c6,c T T,c T L,b R O,a8,g4,b7,f G J,b M I,l G B,l G D,l3,d D L,d D O,i M M,i Q B,d I B,b D G,h F J,g T Q,h A M,g Q M,e G J,a J M,u4,f M F]),
  ([P M Q R,P B D G,N K M S,N D G S,N B D E],[a1,a0,j2,a6,a5,a3,a2,a4,c6,d9,l E S,l F G,d I Q,b9,b6,b4,h0,a D T,i4,m1,t5,c E S,c E T,a8,f4,g4,a L O,b J J,c5,d8,g2,i8,b7,h B R,b I D,g Q R,i M O,f5,c F K,e6,f G J,a T G,a L Q,a M M,d D Q,n1,b M K,d J T,d B J,g I Q,a L L,g5,g L B,a S G,c F I,l G E,a S D,g F F,g Q B,d A O,a L I,a L J,a L K,i K F,m0,g T O,h E A,u1,c J D,d G O,d I B,i M M,i T J]), ([P K M Q,N D G Q,P I K M,P A B D],[a1,a0,a3,a2,g L K,b9,c8,a8,b0,c5,e F B,l4,l6]),
  ([P L O Q,N D G S,N F I K,P A B D,N I J Q,P F K M,P J M Q,N K M Q,N F K L,N L O R,P E F L],[a1,a0,a5,a3,c6,d9,l E S,b L G,d F G,t7,c8,h0,h6,a8,g4,x9,a L O,i J O,i9,b7,f F S,b D E,d G J,d D G,d G Q,i M F,e F M,z4,l6,l4,g L L,g Q I,x6,i Q A]), ([P B D G,P G S T,N B D E],[a1,a0,j2,a6,a5,a3,a2,a4,c6,d9,l E S,l F S,b9,b6,b4,h0,h6,i4,m1,c E O,c E Q,t5,a8,b0,f4,g4,c5,d S M,h2,d8,g2,h B D,g R O,b7,b K S,l G G,e6,g R M,n1,l F T,i M O,l G F,d E S,c R M,d F K,c9,h8,g K T,g L A,n8,l G I,a R R,u1,c F F,g S S,a J R,f G E,f G G,y2,c3,h G M,z4,d G Q,i M F])
]
private def rsT24 : List (List Lit × List Cid) := [
  ([P L O R,P D G M,P E F O,N K M Q,N K M S],[a1,a0,a5,a4,c6,b4,g4,h8,i M M,f A G,d I B,g T Q,b D G]), ([P G S T,N B D E],[a1,a0,j2,a6,a5,a3,a2,a4,c6,l F S,l G J,b9,b6,h6,i4,m1,t5,c E T,a8,b0,f4,b J J,c5,d8,g2,b7,f5,e6,m2,l F T,a L G,x1,e T R,l G K,m9,d D L,n8,f A E,m0,b D E,u1,d G Q,l3,i M F,e T T]),
  ([P L O Q,N M Q T,N F I K,N K M Q,P A B D,N L O R,P E F L],[a1,a0,a6,a3,a4,c6,d9,l E S,d I F,b9,c8,b6,h0,h6,c J T,a8,x9,c5,i9,d8,b D S,b D E,d G J,e6,d J T,d G Q,i M T,i M F,x6,e F M,e T T,l6,m2,l4,d S M,g L L]), ([P Q S T,N G S T],[l E S,b I K,b I L]),
  ([N L O Q,P M Q S,P D E J,N I J M,N G S T,P E F L],[a1,a0,a5,a3,a2,a4,x3,u1,q4,a8,b0,f4,c3,m0,b7,z5,f G E,i J I,g S S,c9,z2]), ([N K M Q,N L O R,N F I K,P A B D,N G S T,P E F L,P I L O,N I J M,P D E J],[a1,a0,a3,x3,t7,a8,y1,b7,l G Q,l3,l G M,i I T]),
  ([P K M Q,P A B D,P B F I,P I K M],[a1,a0,a3,a2,l E S,l G G,b6,a8,b0,d S M,x1,m2]), ([N L O R,N F I K,P A B D,N G S T,P E F L,N K M Q,N I J M,P D E J,N F I L],[l G R,d D L]),
  ([N K M S,P B D G,N B D E],[a1,a0,j2,a6,a5,a3,a4,c6,l E S,l F G,l G J,d I Q,b9,b6,b4,i4,m1,t5,c E T,a8,g4,b J J,x3,c5,d S M,d8,g2,b7,f5,l G G,e6,y1,n1,l G Q,l G T,i M L,h8,d I A,f G J,g T Q,d J T,l3,b G R,d D O,b G T,i O G]), ([P B D G,N B D E],[a1,a0,j2,a6,a5,a3,a2,a4,c6,l E S,l F S,l G J,l I A,b9,c8,b6,b4,i4,m1,t5,c E T,a8,b0,g4,b J J,c5,d S M,f B G,d8,b7,b K S,e F E,i E E,f5,l G G,e6,l6,q5,b Q D,n1,l4,e S L,g F G,l G Q,l G T,e D R,a R R,h8,c F F,f G J,l3,c D A,d D O,l F R,d G T,i O Q,l F Q,f A M]),
  ([N B D E],[a1,a0,j2,a6,a3,a2,a4,l F S,l G L,l I B,b9,b6,i4,m1,t5,c E T,a8,b0,b J J,c5,d8,g2,b7,f5,e6,n1,m2,l G S,a L G,e T L,l G T,l G K]), ([N B D G],[a1,a0,a3,a2,a4,g0,a8,b0,a E A,a E D,b7,g E M,f S O,u4,a E T]),
  ([N F I L,P G M Q,N G S T,N K M S,P L O Q,N J M Q],[a1,a0,a6,a4,b6,b4,f8,d8,d J T,l3,b G R,d D O,b G T,i O G]), ([P G M Q,N K M S,P A B D,P L O Q,N F M Q,N G S T,P M Q R,N L M Q],[a1,a0,a5,a3,a4,c6,g0,a T J,i J I,d I Q,c8,h0,a8,g4,b7,e G J,i M O,f G J,a D J,f M D,d M F,l I F,l6,b K F,h Q F,c G A,g E L,g J M,d R E,h K R]),
  ([N D E G,P L O Q,N G S T,P M Q R],[a1,a0,a5,a3,a2,a4,c6,d9,c8,b4,h0,a8,b0,c L B,w4,g4,g E J,i9,b7,b F K,i J I,f G J,l1,l3,i1,f I B,i J D,d M F,c R B,g I T]), ([P K M S,N E G S,P A B D],[a1,a0,a3,a2,g0,a8,b0,e F E,h K B,n6,d2])
]
private def rsT25 : List (List Lit × List Cid) := [
  ([P L O R,N K M Q,N G S T,P A B D],[a1,a0,a6,a5,a3,a2,a4,c6,d9,g0,x3,t7,d5,b6,b4,h0,b R A,a8,g4,m3,d R G,h8,i M B,b O A,b7,j5,l I I,f G J,g6,d Q T,d R E,h B M,l I J,b B S,i M L,i M O,w1,d M O,i8,f D G,l I G,h O E,i B J,t0,q8,d8,d D Q,l3,g T T,w3]), ([N G M Q,P L O Q,N L O R,N B G J],[a1,a0,a4,g0,b9,h A F,y8,c M K,i B I,f R T]),
  ([P O R T,P G M Q,N G S T,P K O R,N K M S,N K M Q],[i O I,i M T,b G T,b G R]), ([P L O Q,N K M S,N G S T,P A B D,N K M Q],[a1,a0,a6,a3,a4,d9,g0,l I E,x3,l I K,t7,b9,h0,a8,m3,a A R,y1,y8,i9,b7,e A F,h Q K,j Q R,l I L,x5,b L A,n5,e2,l I M,c R Q,g9,g J D,h M O,d R E,l I F,e F M,h K F,n6,c M F]),
  ([P J M Q,P I K M,P M Q S,P A B D,N J M O],[a1,a0,a3,a4,g0,b9,c8,d B D,c5,e F M,n6,l6,c M F,l4,h K F,g E K,d R E]), ([P G M Q,P I L O,P A B D,P O Q S,N K M Q,N G S T,P Q R T],[a1,a0,a6,a5,a3,a2,a4,d9,g0,x3,i J I,t7,c8,b6,i3,a8,f4,y1,h7,h B B,b7,f G E,l I Q,c9,d S T,g E E,g E J,d8,d R E,f8,h J M,h K O,h M K,h S I,e G E,c G B,f M D,g G J]),
  ([N K M S,N K M Q,P A B D,N G S T],[a1,a0,a6,a5,a3,a2,a4,d9,g0,x3,l I O,t7,b9,d5,b6,a8,f4,m3,m8,q4,c3,c5,d R G,b7,l I R,d4,a T K,z5,g T S,c K R,i8,h M K,f8,d8,g S D,d E A,i K K,i K Q,i J A,g2,i O J,d D G]), ([N K M Q,P A B D,N G S T],[a1,a0,a5,a3,a4,d9,g0,l I K,l I S,t7,b9,c8,a8,l I J,c5,e F E,d R E,l6,c L B,w4,l A D,l4,i J G,g E K,c R Q,h7,g J D,i J I,q4]),
  ([P A B D,N G S T],[a1,a0,a3,a2,d9,g0,l I E,l I T,a8,b0,j F R,d S F,h4,a I Q,d2]), ([N Q R T,P D F K,P D E J,N B G J,N A B D,P F I K,N K Q R],[a1,a0,a6,c6,d9,g0,d G A,d L J,d5,d Q E,c S S,h B E,n0,f1,l5,n3,f9,e A R,g A Q]),
  ([P F K Q,P L O R,P F I O,P B D F,P K M Q,P Q R T,P A D E,P E F K],[a1,a0,a2,c6,d9,b4,h B L,j K T,m3,f2,h R G,e L A,d M Q,i M Q]), ([N E F I,P L M Q,P K M Q,N O R T,N A B D],[a1,a0,j2,a6,a5,a3,a2,c6,d9,b4,u2,f1,c J T,f8,t0,a8,b O L,b0,g4,m3,j0,l5,b Q R,b7,b L I,n9,h4,h Q M,f9,h Q F,h5,f F S,d2,g6,g9,n3,h B L,e A G,f2,l J B,l J D,h S B,h S D,d M Q,u8,f G T,h B O,f S D,c O R]),
  ([P K M Q,N G S T],[a1,a0,j2,a6,a5,a3,a2,c6,d9,g0,x3,l J A,b9,d5,b6,b4,a8,b O K,b0,g4,m3,c5,j0,b7,b L I,n9,f F G,h4,i B D,b L F,f F S,n0,d M K,d Q I,d2,d4,h Q M,u6,h D D,h D E,g6,d D A,v8,d K R,b J Q,h B L,i R D,i I S,f2,l J E,l J B,t8,g S Q,h B D,h B G,i J B,d D K,d E D,d K K,c O B,h D F,j6,i6,w3,h G I,t6,i J T,g F T,d G J]), ([P I O R,N D E I,N I J M,P I L O,N L O R,P D F L,N G S T,N E J Q,N J Q R],[a1,a0,a5,a3,a2,g8,h G I,b9,a8,b0,g F T,c5,b7,u1,d G J,d4,l3,h G F,i I T,b K A,i M T]),
  ([N B G J,N J Q R,N G S T,P E F I,P D F L,P Q R T,N F I O,N L O R,P D E J,N I Q R],[a1,a0,a5,a2,a4,d9,g0,x3,g8,b9,c J F,d5,b6,h0,b Q T,d E A,b0,y1,c5,n0,d8,h B D,b O A,b7,e I M,d4,c L T,d K K,t8,j6,d D L,d D Q,f6,a R Q,c E A,c I T,c L R,d E D,a S Q,f J M,h A A,e A M,i J I,f T D,c9,h7,a I G,i I T,f T Q,l G Q,i M T,i9,x6,h D E]), ([P B G J,P I L O,N G S T,N I J M,N B E F,P D E J],[a1,a0,a3,a2,a4,x3,g8,a8,b0,y1,b7,e A F,e R A,f S O,l3,a B D,l G Q,c A O])
]
private def rsT26 : List (List Lit × List Cid) := [
  ([N E F L,P D F L],[a6,a I G,a I I]), ([N L O Q,P D F I,P E F L,P D E J,N G S T],[a1,a0,a5,a2,a4,l I E,x3,g8,b6,u1,f4,y1,m0,l G Q,n7,g F I]),
  ([P I J M,P D F I],[a1,a0,a4,g0,d5,b6,d7,d8,l5]), ([P I L O,P E F I,N G S T,P D F L,P Q R T,P D E J,P L O Q,N I J M,N B E F],[a1,a0,c0,a3,d9,l J K,f B L,l J J,i J J,b6,a8,x9,h B D,b E G,b A K,b D M,i J B,i I Q,i J T,l J I]),
  ([N D E I,P D F L,P Q R T,N G S T,P D E J,N B E F,P D F I],[a1,a0,a3,a2,a4,g0,l J K,g8,l5,l J M,b4,h0,a8,b0,l J L,e I M,i I R,l J O,t8,i Q E,w3,d D L,d D Q,h8,g T T,i J I]), ([N B D F,P D E J,P Q R T,N G S T],[a1,a0,a6,a5,a3,a2,g0,x3,l J A,g8,d5,b4,a D S,a8,b0,f9,t6,c A A,y1,e I M,l J M,l J K,l J Q,j O A,l G Q,u2,w0,n0,t8,l J O,g5,t9,d D O,l G A,i O S,e Q Q]),
  ([N I L O,N F I L,N G S T,P L O Q,N F G M,P Q R T,P B D F,N I J M],[a1,a0,a6,a3,a2,a4,b A M,c O A,d D L,d D O,x3,g8,b6,b4,h0,a8,b0,b A L,i6,h8,b7,i I R,u8,t9,i J I,i Q E,i O G,g T O,d D Q,e R D,d G O,i K I]), ([P E F I,P L O Q,P B D F,N I J M,N G S T,N F G M,P Q R T,N E J K],[a1,a0,a3,a2,a4,x3,g8,b9,b6,t8,a8,c T R,y1,c5,l J S,b7,l3,i J M,e R A,g2,i6,l2]),
  ([N L O R,P A B G,N G S T,P B D F,N I J M,N F K O,P Q R T,N I L O,P L O Q,N B G J],[a1,a0,a2,x3,g8,g9,l I L,c J F,b0,y1,i J I,b7,e A M,d F K,c9,f T F,i I T,c O K,i M T]), ([N B G J,P L O Q,N G S T,P Q R T,N I J M,P D E J],[a1,a0,a6,a2,a4,d9,g0,x3,g8,l J R,c J F,b4,h0,b0,m3,i9,b7,e I M,i I R,j5,h5,i Q E,g6,h B M,b B S,w1,i8,l J T,f1,f8,t0,n3,h Q F,l K A,h8,i J I,h O E,i B J,j K R,d M O,c Q A,i M L,f S D,e A I]),
  ([P L O Q,N I J M,P Q R T,N G S T,P D E J],[a1,a0,a6,a5,a3,a2,a4,c6,g0,x3,g8,l J R,l K B,b4,h0,a I B,a8,b0,f4,t2,y1,i9,b7,e I M,e K F,t9,f T S,e Q M,e Q S,e R A,i M L,b B E,c9,d M O,b B I,e R Q,w1,i8,h O E,l J T,t0]), ([P B G J,P O Q S,P Q R T,N I J M,P I L O],[a1,a0,a6,a5,a3,a2,a4,b4,a F R,a8,b0,f4,b7,e A F,t9,f S T,f T S,i2,h5,e Q S,f S O,i M L,e Q G,e R K,i0,b J F,a B D,u1,w1,g5,m0,i8,e Q F,e R E,c A O,h M K,c K I,b E B,f8,e O A,c S D,g R S,b Q L,d E A,e Q Q,i K K,d E M,e R D,i O J]),
  ([P E F I,N D F I,N G S T,P Q R T],[a1,a0,a3,a2,a4,g8,b9,a8,b0,c5,i I R,l2,g2,h7,i L J,i J I,c O F,g T M]), ([N I J M,P D E J,P Q R T,N G S T],[a1,a0,a6,a5,a3,a2,x3,g8,l J R,l K D,b6,a I B,a8,b0,f4,y1,m8,c3,b7,l G Q,l K E,f G E,c B F,i6,b J F,n3,l K F,g5,f8,h M F,h M R,i E G,e K K,f T E,d K D,e A Q]),
  ([P K M S,N J M S],[a1,a2,b L M,b0,b L O]), ([P A B G,N K M S,N Q S T,P F I L,N F G M,P F I O,P B G M,P M Q S],[a1,a0,a5,a2,e A M,b4,f4,h O E,z5,d M O,h M K,i M L,m8])
]
private def rsT27 : List (List Lit × List Cid) := [
  ([N I L O,N K M S,N G S T,P Q R T,P F I O,N F G M,P B G J],[a1,a0,a5,a3,c6,x3,g8,d I Q,b4,h0,m8,a8,t2,i9,i M L,f T S,e Q M,d M O,n5,h O E,e R Q,l I M,h8,g9]), ([P D E J,P Q R T,N G S T],[a1,a0,a6,a5,a2,a4,d9,g0,x3,g8,l K G,c8,d5,b6,f4,m3,y1,g E E,a R J,d8,i8,a R G,f1,f8,t0,e I R,f T A,f M L,l K I,l K J,n3,l K K,h M K,h Q F,e G E,c3]),
  ([P I J M,P O Q S,N G S T,P Q R T,P I L O],[a1,a0,a6,a5,a2,a4,d9,l J M,x3,l J A,g8,b I Q,b I R,b9,c8,h6,f4,l K F,f9,y1,g E E,g F B,f8,i8,a T T,o9,h M K,z5,e R K,i J F,i J I,f T E,f T F,y9,g1,c A G,j A T,e2,g G K,e0,x5,h S L,h S K,g6,d J L,f D B,i O K]), ([P F I L,N F G M,N G S T,P Q R T,P O Q S,P I L O],[a1,a0,a6,a5,a3,a2,d9,l I E,x3,l J A,g8,l K L,h M K,l K M,b9,c8,b4,c J R,a8,b0,f4,y1,d2,c5,j0,b7,z5,n7,e R K,b K E,f G E,i J I,f T M,g F K,h M R,c9,h7,f9,b B K,f B T,i A I,b B J,e0,j A T,z8,f T I,d T I,u5,f J G]),
  ([P E F I,N I J M,N G S T,P Q R T,P F L O,N B G J],[a1,a0,a5,a2,a4,d9,l I E,x3,l J A,g8,l K F,l K G,b9,b6,b0,f4,y1,d2,c5,i6,o7,t6,h D M,l J K,g I I,m0,z5,n7,i J I,c9,h7,c2,g F J,f J E,c D R]), ([P F G M],[a6,a3,a4,i3,i8,f7]),
  ([P I L O,N G S T,P F I L,P Q R T],[d9,l K R,x3,m3,l K O,h Q F,c3]), ([N M Q R,P K O R,N I L O,N G S T,N I J M],[a1,a0,a3,a2,g8,c9,b4,a8,b0,h8,b7,g9,i I T,i M T]),
  ([N G S T,P F I O,P Q R T,N I J M,P F I L,N D F I],[a1,a0,a5,a3,a2,a4,d9,l K R,x3,l J A,l K L,l K S,b9,b4,h0,a8,b0,f9,d2,m8,i I R,i9,i Q E,x7,d J J,n5,l K T,i J I,h A D,h O E,j K R,d M O,c Q A,i M L,f R R,e O O]), ([P O Q S,P L O Q,N J M Q,P A D E,N K M Q,P Q R T,N D F I,P G S T],[a1,a0,a6,a3,a2,a4,b R D,t7,b4,a8,d B E,b R B,j0,f E K,f G S,i M L,h5,g6,t9,f F L,i0,i1,e B O,h J G,h K B,l I J,h O S,d2,f9,u8,n3,h J L,e A I,f S D,c O R,c Q A,h J K,i Q Q]),
  ([P I O Q,P D F J,P B D F,P M Q R,P F I O],[a1,a0,a5,a3,a2,c6,l K R,a8,b0,g4,h O E,b7,e R Q,f G J,f T E,h O M]), ([P G M Q,N L O R,P L O Q,P A D E,P D E J,P M Q R],[a1,a0,a5,a3,a2,c6,g0,b G L,b9,a8,b0,g4,b G K,y8,b7,e G J,e R Q,f G J,f M L,a G D,h A S,n3,c M K,e A R,f S E,g B J,f M K,f L D]),
  ([P D E J,P B D F,P A D E,P M Q R,P M Q T,N O Q S,P L O Q,P F I O],[a1,a0,a6,a5,a3,a2,a4,c6,b4,a I B,a8,b0,g4,l L D,b7,b K S,b K R,d M O,b E J,e B Q,d M Q,b S K,a Q R,f F L,i M M,c S F,d A F,l L E,h A F,i B I,l I L,c M K,e A F,f L I,f L B,f M B,g B O,e B B]), ([P B G J,N D E J,P F I O,P L O Q,P M Q R],[a1,a0,a5,a3,a2,a4,c6,l K R,b9,b4,h0,a8,b0,g4,t9,f T S,i M O,e R Q,d J J,h A F,h O E,h A D,b K R,a J K,d M Q,c M K,i M M]),
  ([N G M Q,P E J K,P G S T,P L O Q,N B G J,P F I O],[a1,a0,a5,a2,a4,c6,g0,l K R,l I L,b4,b0,w4,h O E,t4,b K R,h K B,d M Q,i M M]), ([P I O R,N A B D,P G S T,P L O Q,N B G M,P B D F,P M Q R,P F I O,N K M R],[a1,a0,a6,a5,a4,c6,d9,h S A,d I O,b9,c8,b4,b K R,m3,f T F,h B I,l L D,j5,f1,g1,g6,e2,f T K,x5,z8,h Q K,c A I,d J I,g J A,g M L,i Q B,e B O,h J J])
]
private def rsT28 : List (List Lit × List Cid) := [
  ([P L O R,P E J K,P G S T,P O R S],[a1,a0,a2,a4,g0,b4,b0,f G T,i M M,o7,h K B,a S A,t4,a Q L,i1]), ([N A B D,P L O Q,P G S T,P M Q R,P F I O,N K M R,P A D E,P M Q T,N O Q S,N D F I],[a1,a0,a6,a5,a3,a4,c6,d9,f9,d I O,b9,a8,g4,m3,l L F,b7,d2,l L G,f G J,l L I,e R Q,f T M,l L J,d M Q,l L K,y8,h D L,h Q K,f R R,x5,c O S,e2,h O O,g1,f T E]),
  ([N L O R,P A B D,P M Q R,P Q R T,P L O Q,P A D E],[a1,a0,a3,a2,d9,g0,l I E,j K J,b9,a8,b0,a A R,y8,e A F,h D L,l I L,e G J,l L E,f M D,d2,f M S,f L E,c G J,g J D,g J S,d R E,h K R]), ([N F J K,N D E M,P M Q R,P F I O,P I O R,N F K L,P G S T,P A B D,N A G J],[a0,a5,a2,c6,g0,c E F,g1,b K R,d E I,g4,f K M,h O K,f F F,c F Q,f F S,j M L,h S B,d R E,g J K,h K R]),
  ([N A G M,P L O Q,P G S T,P M Q R,P A B D,P F I O,N K M R,P L O R],[a1,a0,a6,a5,a3,a4,c6,d9,g0,l I E,d I O,b9,b4,h0,a8,g4,m3,f M D,h2,f M T,j5,n6,g6,d2,l L K,d M Q,h S A,l L O,f M R,e2,c D G,q1,h Q K,u4,c G F,g E M,g Q L,d R E,i M O,h K R,d J J,g J Q]), ([P L O Q,P M Q R,P F I O,P G S T,P Q R T,P A D E,N D F I],[a1,a0,a5,a3,a2,a4,c6,l K R,b S J,b4,a8,b0,t2,i R E,b7,f F F,f F J,f G J,l L B,l L L,a A L,l L M,l L Q,e G J,c I E,h O E,a9,b K R,l I J,d M Q,i M M]),
  ([N F G S,N E F J,P A B D,P F K M,N A G M,N D J O,P O R S,P K O R],[a6,i A K,c K I,c K L,i A J,f M R,c G G,q1]), ([N E G S,P A B D,P O R S,P I L O,P F I L,P J O Q,P M Q R],[a1,a0,a6,a5,a3,a2,a4,c6,d9,g0,l K R,b9,c8,b R O,i3,a8,b0,h M S,g4,h M K,c5,h K Q,b7,h K R,e G G,a D J,f M D,n6,l6,g J R,d2,l4,g G I,d L E,x7,n5,h M O,e2,l L S,a M T,a O A]),
  ([P A B D,P O R S,P M Q R,P J O Q,P I L O,P F I L],[a1,a0,a6,a5,a3,a2,a4,d9,g0,l I E,l K R,l J A,l L T,b9,c8,b R O,i3,a8,h M F,b0,h M S,a A O,h M K,d R E,c5,d S F,h B S,b7,a9,e G G,i B M,g E M,g J B,a I Q,f G G,f R E,f S R,a R B,u4,d2,h M R,l4,f S L,g F S,c J A,d L E,e2,x7,q1,c J L,e E E,l L S]), ([P E G S,P F J K,N E G O,P O R S,N B E J,P F K M,N B G M,P G S T,N A B D,P I L M],[a1,a0,j2,a6,a5,a3,a2,a4,d9,g0,l K R,a T Q,c I M,c8,i3,a8,b0,t4,h M E,e2,i2,g E L,g E M,c A G,z8,f R E,e M T,f T K,a9,c K L,f J G,i A K,u5,c R I,g F S,x7,d L E]),
  ([N D I K,P E F M,N A G M,N E F J,N B E J],[a1,a0,b9,c8,c5,u5,l4,f J G,z8,y3]), ([P D I K,P I L R,P F O Q,P G Q R,P B D F,P A D E,N B G M,P O R S,N E G S,N A B D,N E M O,P I K O,P I K M],[a6,a5,c6,g G I,f T I,g F Q,g4,f L M,c A G,h J R,e A R,g M Q,g A S]),
  ([P J K O,P M O R,N A G M,P G Q R,P B D F,P A D E,N B G M,P O R S,N E G S,N A B D,N I J O,N I M O,P E J K,P F J K],[a1,a0,a6,a5,a3,a2,a4,c6,d9,h K Q,a S E,m4,c8,h6,g5,i3,b L D,g S K,x7,g T J,m6,b B M,j7,f T M,d L E,d K G,b B L,i M J,b J O,i J G,v3,l M E,c A F,l M D,z8,w1,e M T,i A L]), ([P M Q R,P G S T,P A D E,N I J O,N I M O,N D F I,P F I L,P F I O,P Q R T],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l K R,l L R,c8,b R O,g5,i3,a8,b0,b R A,m8,b7,n8,b K D,h M K,h M S,f G G,l M A,b G F,e G G,e R M,i B M,h M R,f9,b G K,a R B,f T E,f T F,a I B,g1,a I E,d2,e2,f T M,l M B,l M F,n5,x2,g G E,c A G,z8,e M T,f T K,i A K,c K L]),
  ([N E F J,P O R S,P B D I,N I J M,N M Q R,P G S T],[a1,a0,a6,a5,a3,a2,d9,l K R,b9,c8,c R S,a I D,x5,c K G,i3,b0,f4,m3,z8,d2,h Q I,h Q L,e M T,l L K,h7,m9,y8,i A L,h M L,w1,e G G,e R M,f T I,f T M,l M D]), ([N D I K,P O R S,P F I L,P J M Q,N F J M,P E F K,N M Q R,P F I M,P E I K],[a1,a0,j2,a5,a3,a2,a4,d9,a J I,a L S,b4,h6,a8,c Q Q,b0,f4,g R R,c M I,g E B,h D D,b B B,b7,a M E,a O Q,a K D,h8,h B R,c Q T,h M O,h M R,f F Q,f G E,f G G,c O K,h S E,h B M,c R D,i M J])
]
private def rsT29 : List (List Lit × List Cid) := [
  ([N M O R,P D I K,P A D E,P B D I,N F J M],[a0,a5,a3,a2,a4,d9,d F A,a8,d I D,v8,f4,c S I,b D S,f T I,h D M,e Q S,e A K,g E S,n3]), ([P I K M,N I L O,P J M Q,P A D E,P G S T,P L R S,N M Q R,P B D I,P D I K,P E I K],[a1,a0,a3,a2,a4,e M D,f T I,h6,a8,b0,c S L,g E K,i M F,b7,e B O,e A M,e R A,h K F,n3,g E S]),
  ([N Q S T,P K M Q,N E F I,N A B D,P M O R],[a1,a0,a3,a2,a8,b0,f F G,d Q I,i R D,l J E]), ([P O R S,P B D I,N E F I,N A B D,N M Q R,P G S T,N I J M],[a1,a0,a6,a3,a2,a4,c6,d9,l E S,l I E,c9,l M I,b9,b4,u2,f1,f8,c K B,t0,a8,b0,h B J,c5,l5,b7,b K S,b L E,w5,e2,d4,a E M,b B G,g1,b A S,a J T,g6,e K A,l M J,i A G,l M K,f G G,h M R,b K J,v3,l M L,h7,n9,h4,l M M,d2,f G A,n3,i M Q,e A T,c Q T,g B I,f S G]),
  ([N O R S,P B D F,P F I O,P Q R T,P A D E,N M Q R,N K Q R],[a1,a0,a6,a5,c6,d9,b4,d M Q,n8,m3,h S B,b R A,h8,j5,l J D,g6]), ([P K M Q,P M O R,P J M Q,N E F I,N A B D,P O R S],[a1,a0,a6,a3,a2,c6,d9,l E S,l M M,b4,u2,f1,f8,a8,b0,m3,l5,b7,b L E,n9,h4,h Q I,f9,f G G,f G A,d2,b A T,c K E,i M Q,e B R,n3,b A S,h B J,e A T,g6,h M R,g B I,h B L,b K L,f S F,f2,v3,c O S,g A Q,g S S,h T R,c K O]),
  ([P Q S T,P M O R,P O R S,P A D E,P B D F,P D I L,N E M O,P F I L,N F M R,N M Q R,N K M Q,P J M Q],[a1,a0,j2,a6,a3,a4,c6,l E S,l I E,l K R,x3,i Q T,d I E,h7,h6,a8,c S L,e L T,b J J,b D S,a L J,g F A,f5,z4,e K A,t0,i M F,l E E,i A G,v3,b K J,g M M,h S I,g G J,g I B,g A R,e R M,e A R,f L M]), ([P M O R,P D I K,P J M Q,P O R S,P D I L,N M Q R,P G S T,N E F I,N A B D],[a1,a0,a6,a3,a2,a4,l K R,b S B,i Q T,l M R,b4,h6,u2,f1,f8,a8,b0,c S L,b S A,b L G,d F K,h7,h8,l5,b7,f F S,g E F,g E K,g E T,f9,f G G,e B O,e K A,h J O,h K Q,l M S,y1,e R A,h J M,h K F,i A I,h S L,c M F,h M R,g6,n3,g9,g S R,e A M,f T F,c O K,c O M,i Q A,h J I]),
  ([N A B D,N E F I,N I J M,P Q R T],[a1,a0,a6,a5,a3,a2,a4,c6,d9,b4,h6,u2,f1,f8,c K B,t0,a8,b0,f4,t2,m3,j0,l5,b7,h Q G,f9,l L A,b J D,l M G,c9,b L E,f F S,l M Q,l M O,c A F,c A G,l M T,b O O,c S I,d F I,d G D,m9,v8,b O M,e Q S,f G E,h D M,h Q L,g E F,g E S,b B F,h B R,n3,b A S,h S E,e A K,g6,v3,f T F,i M J,c O K,h B M]), ([N M O R,P A B D,N I J M],[a0,a5,a3,a2,d9,g0,m9,a8,d A M,d I D,f4,b D S,h D M,e F K,a R T,n6,d2]),
  ([P E J K,P G S T,N I J M,N M Q R,P F I L,P A B D],[a1,a0,j2,a5,a2,a4,c6,d9,g0,c9,l O B,a R F,b4,h6,b0,f4,g R R,o7,h4,a S J,h D M,h7,h8,a S I,l I Q,n8,d R R,i M F,i M G,v3,n5,b K L,x7,h M R,d L E,h B J,l M I,l4,g E K,g G I,d R E,h K Q]), ([N E F I,P Q R T,N I J M],[a1,a0,a6,a5,a3,a2,c6,d9,l E S,g0,l I E,l O A,b4,h6,u2,f1,f8,c K B,t0,a8,b0,f4,m3,d S M,l J A,l5,d S F,b7,h Q G,b J D,l M G,c9,l O D,d2,a I B,a I Q,n6,g L I,j F R,e F K,e F M,h8,h M R,i M F,b K L,v3]),
  ([P E J K,P J M Q,P A B D,N J M O,P M O R,P E F I,N M Q R],[a1,a0,j2,a5,a3,a2,a4,c6,d9,g0,l J A,a R F,b6,b4,d B D,b0,a A O,a O E,g R R,a Q G,o7,h4,g R O,a S J,h7,h8,a S I,g2,l I Q,n8,d R R,e6,l2,i M G,f R F,d S D,x6,a9,c F Q,h D E,h K Q,d F Q,g G F]), ([N M Q R,N J M O,P A B D,P M O R,P E F I,N I J M],[a1,a0,a5,a3,a2,c6,g0,l I E,c T E,c9,b9,b4,a8,d B D,b0,a A O,d R G,l O F,c5,d S F,c I M,d2,d4,a E F,e A B,a I Q,n6,d T B,g S T,j F R,e F M,d L E,h8,e F G,n8,c R I,i M G]),
  ([N E J K,P M Q R,N I J M,P Q R T,N J M O,P A B D],[a1,a0,a5,a3,a2,a4,c6,g0,l O E,c T E,j K J,b9,d2,c T M,a8,d B D,c T R,i R E,t8,d R G,c5,d R K,n6,f G J,d4,g S Q,a D J,e F E,e F Q,h A O,d E A,e G J,i M O,h F M,h A R,d D Q,d L L,c L R,g T T,e F J,w3,i J Q,n8,i K L,i K R,e F R,g2,i O J,d D G]), ([N G M Q,N F I K,P E J M,P O R S,N I J M,N K M S,P Q R T,N D E I,N E G T,P I O Q],[a1,a0,a4,b9,h A A,c5,c L R,d4,i K L,g T S,h L I,d D G,i O J])
]
private def rsT30 : List (List Lit × List Cid) := [
  ([N F I K,N K M S,P Q R T,N E G T,P E J M,P O R S,N I J M,N E M Q,P A B D,P M Q R,N I K O],[a1,a0,a5,a4,g0,a R I,j K J,b A G,b9,c8,a Q F,d R J,d E A,c5,l O J,e G J,a D J,f M D,l6,g J O,l4,c G D,g J L,i K L,d D G,h L I,i O J]), ([N A G J,N E K Q,N D E K,N E K O,N F I L,N I O R,P A B D,P D F J],[a1,a0,a5,f K M,c8,c F L,l6,g G B,c G D,d E A,g J J]),
  ([P K Q R,N I O R,P O R S,P K O R,N D E K,N F I L,P E F I,P A B D,N E G S],[a1,a0,a5,a3,a2,a4,c6,g0,x2,d5,a8,c M I,b0,g4,q0,d R G,a Q L,h K M,e2,c L R,g1,l O L,a D I,e G A,e G D,g R T,g T L,d E A]), ([P D E G,N J K O,N F I L,P A B D,P M Q R,P E J K,P O R S,P Q R T,N I J M,N I K O],[a1,a0,a5,a3,a2,a4,g0,j K J,l O E,c Q L,c T B,n5,b L B,b0,d R E,y7,q0,d B D,o7,h K B,x2,h K R,e2,a S A,l O K,g1,d R O,g2,i K R,l O M,d E M,h A B,e G J,a D J,f M D,f K M,l6,c F L,c G D,g G B,g J O,d E A]),
  ([P K O Q,N F I L,P A B D,P O R S,P M Q R,P E J K,P Q R T,N I J M],[a1,a0,a3,a2,a4,d9,l O B,l O E,a R F,d5,b6,a8,b0,x7,h D E,q0,i2,l O O,e2,c L B,w9,g1,e G G,c F L,f M S,f K J]), ([N L O R,N E G O,P A B D,P M O R,P M Q R,P E J K,P Q R T,N I J M],[a1,a0,j2,a5,a3,a2,a4,c6,g0,l J A,j K J,l O E,a R F,b6,a8,b0,n8,a A O,a O E,g R R,g T F,i2,a A M,g R O,g5,l L M,m8,g T I,l O Q,b M A,d F Q,d L E,h A B,g T G,e G J,e6,l2,f M D,f R F,d S D,a9,c F Q,h K Q,g G F]),
  ([N J M O,P A B D,P Q R T,N I J M,P M O R],[a1,a0,a5,a3,a2,a4,c6,d9,g0,l I E,l J A,j K J,b J F,c J J,c Q M,c T E,l O E,h0,a8,d B D,b0,a A O,a A R,g5,q0,l O G,b K S,e A F,h B K,f F F,f G J,l O I,g R M,a T A,o7,e A A,b A S,d B J,a S A,a F Q,a R B,d R O,l O R,b R A,l L K,l3,d M Q,c I I,j R S,b K R,c F Q,j M K,j M L,d R E,i R R,h K R,i Q E,d D Q,g T T,e G J,a D J,f M D,l6,g J M,c G A]), ([P A B D,P M O R,P Q R T,N I J M],[a1,a0,a5,a3,a2,d9,g0,l O S,b R Q,a8,b0,h D M,b7,o7,e F K,d2,n6]),
  ([N M Q R,P B D K,P F O R,P D F O,N F I L,P L O R,P E F I,N I J M],[a1,a0,a3,a2,c6,d9,g0,j O A,c9,b9,d5,b6,b4,a8,b0,d Q R,h E Q,c5,j0,h8,b L E,d D K,n9,f F S,n0,d4,h D D,d D A,h B E,i K D,i K E,d Q J,c D S,f F J,f J M,g O J,e A R,g B B]), ([N B D F,N F I L,N A B D,P F O R,N I J M,P Q R T,P L O R],[a1,a0,a5,a3,a2,a4,c6,d9,g0,l I E,c A A,l O A,b6,b4,b D G,b R A,a8,b0,t2,j O A,g I S,b7,g T Q,h E Q,y4,g M A,c A K,l Q A,e R Q,f G J,i J I,h A M,l3,t4,f T A,c D S,d D O,d2,f J E,i Q B,u3,h K E,g O B]),
  ([P M Q R,N F I L,P F O Q,P B D F,P E F I,P L O Q,N I J M],[a1,a0,a6,a5,a3,a2,a4,c6,l I E,c8,d5,b6,b4,h0,a8,b0,g4,j0,b7,w5,d D K,f G J,a L A,l3,j K F,o5,i6,a G D,e A F,t9,f T T,e R Q,i M O,g T Q,d D Q,c B G,g T T,w3,f J D,f K I,g B K,a B F,e B B]), ([N F I L,P L O R,N I J M,N A B D,P F O R,P Q R T],[a1,a0,a5,a3,a2,c6,d9,l O A,l Q B,b9,b6,b4,b D G,b R A,a8,b0,t2,c5,l Q D,c9,h8,b L E,n9,f F S,i6,l2,c O A,h B E,i K E]),
  ([N O R S,N A B D,N I J M,P Q R T],[a1,a0,a5,a3,a2,a4,c6,d9,g0,l O A,b9,d5,b4,a8,b0,t2,d I B,d M Q,n8,c5,q0,j0,b7,b K R,b R A,l Q E,e2,h5,h B I,h D O,b A E,t8,f5,g1,i0,g2,o7,h4,c Q S,q8,a S A,h7,i B J,e G J,e R Q,f T B,f T M,g D T,a K K,c B O,a K J,f J F,c A I,f M J,f R S]), ([P F I L,N A B D,N K M R,P Q R T,P O R S,P E F I,N E G O],[a1,a0,j2,a5,a4,c6,d9,g0,a O F,g T I,d I O,d5,b4,t8,f5,t2,m8,b K S,q0,o7,e I M,h4,b J J,x9,g R M,a S A,h7,a Q L,q8,f G T,i B J,c O S,d E Q,e R Q,h D L,f T M,g D S,f R R,f9]),
  ([P E J K,P K M S,P G S T,P D F J,P A D F,P B E G,N B G M],[a1,a2,b0,e O O,h K B,f J F,a9]), ([P I O R,N B G M,N D F I,P F I M,N J M Q,P A D F,P B E G,P Q R T,P O R S,N I J M],[a1,a0,a6,a3,a2,a4,l I E,c T F,i K L,l O E,i K G,b9,a B L,a8,b0,q0,l K F,c5,e L I,e2,l2,g1,g2,i K R,f F L,l Q I,d2,a I Q,e B S,e B O,y5,h J F,c O F,i L O])
]
private def rsT31 : List (List Lit × List Cid) := [
  ([P G M Q,P B D I,P O R S,P B E G,P A D F,N J M O,N D F I,P F I M,P Q R T,N I J M,P M Q R],[a1,a0,a6,a5,a3,a2,a4,d9,c J J,c T E,l O E,e G K,e R R,i J I,b9,a B L,i B O,d B D,b0,a F D,q0,c5,a R B,f G K,u3,e2,l2,y6,g1,g T G,c O D,d L E,g S Q,g T B,h B I,f M L,c R F,d2,f T M,x7,f J F,c R I,a9,f M J,x2,g A B]), ([N D F I,P M Q R,N J M O,N I J M,P Q R T,N A B D,N F I L,N I M O],[a1,a0,a6,a3,a2,a4,c6,c Q M,l O E,l Q F,a K I,c B M,c O B,a8,d B D,b0,t2,l K F,a K G,a B L,a Q G,c A G,f R E,l Q K,w4,g T M,e B O,c O F,j D Q,h J F,f F L,i L O]),
  ([P K M S,N E J K,N F I L,N E G S,N J M Q,P Q R T,N K M Q,N A B D,P D F I],[a1,a0,a3,a2,g0,l K I,c T S,b9,d2,d5,c T L,b6,a8,c5,e I R,j0,t9,f F L,d D K,n0,i6,d4,t6,h J S,l J K,l F K,w3,h A Q,h K A,d D Q,i Q Q]), ([P E F L,P D E J,P O R S,P M O R,P F L O],[a1,a0,a3,a2,a4,g0,a8,b0,m0,b7,e R M,f G G,f T A,g S S]),
  ([N E J K,N E G S,P M Q R,N I J M,P M O R,P Q R T],[a1,a0,a6,a5,a3,a2,a4,c6,b S J,l O E,l O T,d2,c T L,b6,a8,c T R,t2,t8,l Q F,h J E,b7,f F F,i L E,f G G,f G J,l Q L,l Q M,i M M,d D L,l3,u1,l Q O,c B F,l J K,t6,i6,a G D,e A F,l K E,e R M,e R Q,c3,g S D,b S K,d E A,e R D,h A A,i K L,l D L]), ([N E F L,P I L O,P M Q R,N I J M,P M O R,P Q R T],[a1,a0,c0,a6,a5,a3,a2,a4,c6,l J K,b S J,l O E,l O T,b6,c B F,a8,b0,t2,a O F,t6,l Q F,b7,b D J,f G G,f G J,f F A,l3,l Q L,i6,a G D,e A F,l K E,e R M,e R Q,c3,g S D,b S K,d E A,e R D,h A A,i K L,l D L]),
  ([P G S T,P M Q R,P M O R,N I J M,P Q R T],[a1,a0,c0,a5,a3,a2,a4,c6,d9,g0,l I E,l O E,l O T,b9,d5,b6,h6,a8,b0,t2,i R E,l Q F,c5,q0,b7,i2,f F J,e2,b D J,f G G,f G J,f F A,b J F,g5,h B K,a T A,d B J,a R B,l Q G,l Q L,w9,t4,l Q Q,o7,e I M,l L K,a S A,d D L,l3,l Q R,u1,m0,b G F,e R M,b G E,b G K,a G D,f T B,w7,i6,t6,g G A,g G D,j7,m6,x2,d E K,x7,d L E,i M J,g I O,d G Q,c D R,g O E,f J E,f J M,g B A,e A R]), ([P M Q R,P M O R,N I J M,P Q R T],[a1,a0,a5,a3,a2,a4,c6,l O E,l O T,l Q S,c8,d5,h0,b R Q,a8,b0,i R E,l Q F,i J I,l K G,q0,b7,i I R,f F J,z5,a J G,d2,e2,h5,i Q E,a Q S,h A B,i0,c S Q,l Q G,d E M,d D Q,i J E,g T T,f3,w3,i J J,l Q R,u1,g S A]),
  ([N G M O,P D E G,P J M Q,P E J M,P O R S,N L O R,P E F L,P E J K],[a1,a0,a2,a4,d9,g0,b9,b0,a Q F,m0,g S K,u6,y8,h4,d G J,n5,g S L,i M G,i M T,c B L,h K F,i I T,e B O]), ([N E G S,P B D J,P J M Q,P D F L,P A B G,N K M Q,P E J M,P M R S],[a1,a0,c6,l E S,h K F,h K G,h6,y1,i M F,e A T,d G Q,g A T,g O D]),
  ([N D E J,P E F L,P Q R T,P M O R,N I J M],[a1,a0,a3,a2,a4,d9,l O E,l O T,l Q T,b9,d2,b6,b4,a8,b0,l Q F,c9,c5,o7,b7,i2,h4,b S B,h7,h8,b S A,g2,c D R,e6,l2,f J E,f R F,w9,l R A,e R M,a G D,f T M,f J M,i6,f J I,t6,l R B,a9,i J G,l K Q,d G J]), ([N K M Q,P L R S,P E I K,N I K O,N K Q R,P J M Q,N F L O,P E F I,N E G S,N M Q R],[a1,a0,a3,a4,d I E,h7,b4,h6,a8,g2,h8,i M F,b D S,x6,d D G,d G J,z4,h J T,i Q A]),
  ([N L O R,P L R S,N I K Q,P J K Q,N D E I,N M Q S,P M O R,N E J M,N J M O,N F L O,N F I L],[a0,a3,d G J,d D L,a8,i R D,g T A,f G A,c L M,i L A]), ([P L R S,N D E I,P O R S,P M O R,N E J M,N F L O,N F I L,P E F I,P J M Q,N E G S,N M Q R],[a1,a0,j2,a5,a3,a2,d9,b S B,i Q T,b9,h0,f I Q,u1,a8,b0,b S A,c5,d D K,i9,b7,b L E,f F J,d4,f G G,f F S,h D E,l R E,f F G,h D D,d D A,h B E,l R F,i K B,i Q L,w3,h D F]),
  ([N L R S,N F L O,P O R S],[c6,b R F,d G Q,h T T,b D D]), ([P E F L,P M O R,N I J M,P Q R T],[a1,a0,a3,a2,g0,l I E,l O E,l O T,l Q T,l R D,d5,h6,a8,b0,l Q F,c9,l K G,b7,e I M,w5,l Q O,u6,t8,a I Q,l R I,t4,l R G,n0,n9,e R A,i M F])
]
private def rsT32 : List (List Lit × List Cid) := [
  ([P K M Q,P O R S,P E F I,N J M O,P J M Q,N I M O,N E F L,P B D F],[a1,a0,a6,a3,a2,d9,b6,c B F,a8,b0,n9,f F G,h4,i6,d2,c O B,e B R,h B G,g S Q,i L D,c O D]), ([P M O R,P Q R T,N I J M],[a1,a0,c0,a6,a3,a2,a4,g0,l O E,l O T,l Q T,l R J,b9,d5,b6,a8,b0,l Q F,c9,a O F,l J K,c5,q0,b7,t6,b A D,e2,b D J,f G G,g6,f F A,l R K,h7,g2,l2,i6,a G D,e R A,e R M,i M G,x6,d E K,l A T]),
  ([P Q R T,N I J M],[a1,a0,a5,a3,a2,a4,c6,d9,l E S,g0,l O E,l R L,b9,d5,b6,h6,a8,b0,f4,b O O,d A M,m9,v8,l O B,c5,b7,b O M,g2,e Q S,f G E,c D R,l2,x6,n0,f J M,i6,d4,t6,a R L,h D E,h D I,d Q B,i M J,d D T,e A T,d G Q,f L L,g O K,g B D]), ([P J M Q,P E F I,N Q R T,P E I K],[a1,a0,a5,a3,a2,c6,d9,a8,b0,g4,b7,b L E,f G J,f F S,d O Q,d L J,h D D,h B E,d D A]),
  ([P A B D,P D F L,N J M Q,P E F L,N Q R T,P J Q R,P D E G],[a1,a0,a5,c6,g0,h0,g4,d R E,v6,l I J,i M O,d G M,g J E,h A L,d R K]), ([N B D F,N J K Q,P E F I,N I L O,N J M Q,P E F L,N Q R T],[a1,a0,a5,a3,a2,a4,c6,d9,g0,d O D,b J A,x4,b4,d G T,m8,j1,d B E,b0,g4,d K J,x9,h D O,h B I,a Q G,b L I,c F R,c F M,w9,l R Q,c A A,g K I,j O A,g T Q,h A T,e R Q,f T B,u3,g D T,f J E,c D S]),
  ([P F I L,P E F I,N Q R T],[a1,a0,a5,a2,a4,c6,d9,h0,t8,b0,g4,h B F,o7,d M F,a S A,f I B,a Q L,q8]), ([P E F I,N D E I,N I J M],[a1,a0,a6,a5,a3,c6,d9,l R M,b9,b4,a8,g4,d G T,j1,q4,l R S,c5,h B I,d4,l R O,c9,l3,l Q D,b A L,d D O,u8,i O Q,l R R,f F S]),
  ([P J K Q,P M Q R,P F I O,N D F I,P J Q R,N I M Q,N I L O,N Q R T,P E J K],[a1,a0,a6,a5,a2,a4,c6,d9,g0,l I E,a S F,b9,b4,h6,m8,j1,b0,h A B,g4,c S S,m3,o7,f D Q,e G J,e R Q,f D T,v6,y4,j5,f E B,h O R,b O G,d L J,i O Q,g M A,g6,h O M,d M F,c R B,d J I,f M R,a M B,g I T,h Q K,d R E,c D G,f9,f D A,f T E,g J T]), ([P A B D,P M Q R,P F I O,N A G M,P L O Q,N K M R,P L O R],[l J A,l L Q]),
  ([N J M Q,N D F I,P F I O,N I L O,N I J M],[a1,a0,a6,a5,a3,a2,a4,c6,d9,l K R,b A M,b J I,c Q O,c9,d J S,l R M,b4,m8,a8,b0,g4,m3,b J G,b T A,d K J,j1,l R S,f F F,b S E,j5,b S T,h O E,h O M,f1,h O R,f F J,g6,g9,e G J,e R Q,a O R,l S B,f T K,a O L,f9,f M L,f T E,f T F,d2,g1,l S A,e2,d J A,z8,f D D,c A I,g K D]), ([N D E I,N I J M],[a1,a0,a6,a5,a3,a2,c6,d9,g0,l R M,l R T,a8,b0,g4,b T A,b T K,c S S,q4,l5,t0,b7,b S T,j O Q,d O L,l S D,f G J,d O Q,e F B,h4,l M M,d2,n6]),
  ([N I J M],[a1,a0,a5,a3,a2,c6,g0,l K R,l R M,l S E,d5,h0,a8,b0,g4,q4,e I K,n0,b7,d K J,t9,e R F,i M O,b E O,d G M,j K R]), ([N Q R T],[a1,a0,a6,a5,a2,a4,c6,d9,l E S,g0,l K R,l S F,b9,c8,d5,b6,b4,b T A,j1,q4,b0,g4,c S S,m3,b I Q,l J M,c5,g E J,d7,h D A,b A A,d8,b S T,b I D,j5,d4,d O D,a T T,o9,t0,j O Q,e I E,g6,h O E,g9,h I F,e G J,e R Q,f M R,l S B,y9,f9,c A I,f T E,f T F,g1,g K D,e2,f D D,c D G,i O Q,h Q K,d J I]),
  ([P M Q R,P L O Q],[a1,a0,c0,a6,a3,a2,a4,d9,l K R,l S F,l S G,b6,b4,h0,a8,b0,m3,b I Q,l J M,b A A,d8,b D I,f F F,j5,o9,f1,t0,l L R,i I O,i J I,x3,l I T,i Q E,h O E,j K R,f9,d M O,c Q A,i M L,a K S,e K R]), ([P E J K,N Q S T,P O R T,P J K Q,P B E J,P K O Q],[a1,e O T,e O R,i Q A,n5])
]
private def rsT33 : List (List Lit × List Cid) := [
  ([P B G M,P O R T,P J K Q,P K O Q,N E J L,P G M Q,P M Q S],[a1,a0,a6,a3,a4,d9,l S F,e A M,e R S,b6,a8,g A G,d8,a B D,f1,c A R,l S J,d2,n3,e Q M,e Q Q,m5,i Q A]), ([P L O Q],[a1,a0,a6,a2,a4,c6,d9,g0,l S F,l S I,b9,c8,d5,b6,b4,h0,h6,b0,m3,b I Q,l J M,c S L,c5,g E J,a R J,h D A,d8,i9,l2,a R G,d F D,i L R,f8,h Q B,b O S,h Q F,h8,d J A,b K L,y8,g9,v3,h D L,h Q K,i M F,x5,l S K,e2,f T A,g1,d2,f T E,x7,f9,d E K,d R E,y7,l8,i Q A,e G L,h L R,f M D,c M O]),
  ([P K O R,P A B D,N M Q R,P Q S T],[a1,a0,a5,a4,c6,l E S,g0,l I E,l S F,l S L,c8,c S L,d S M,b I Q,b R A,g E J,l G G,n8,y7,i M G,e G L,h L R,f M D,c M O]), ([P A B D,N M Q R,P Q S T],[a1,a0,a6,a5,a2,a4,c6,d9,g0,l I E,l K R,l S F,l S L,l J A,l S M,b9,c J I,c8,b6,h6,f4,a A O,m8,h2,n5,d Q D,c5,f S Q,d S T,g E E,d8,g Q F,j Q R,a9,l4,h B R,f8,l K I,d L E,h M K,i R K,i M J,v3,h S E,e G G,h K Q,f M D,g G I]),
  ([N K O Q,N A B D,N O Q S],[a1,a0,a6,a5,a2,a4,c6,d9,g0,l K R,l S F,d L F,d Q B,b9,c8,b6,h6,b Q J,f4,m3,b I Q,l J M,x3,c5,g E E,g E J,d8,i M J,d Q D,f9,l2,h B R,t4,f1,f8,v3,h M J,h R F,h S E,h S O,e G G,e R M,h K Q,f M Q,l M E,u5]), ([N A B D,P E J K,N O Q S],[a1,a0,a6,a5,a2,a4,c6,d9,l E S,g0,l K R,l S F,l S G,l S L,l S Q,a R F,c8,d5,b6,b0,b I A,b I Q,l J M,b R A,m8,c3,x7,h D E,g E E,g E J,a R J,d8,h4,b I B,n8,x3,b I T,n5,b J M,a R M,f1,f8,t0,t4,i M G,h M K,l M G,x2,f D I,b F T,h S I,e G L,f M M,f M Q,g G E,c D B]),
  ([P A B D,P Q S T],[a1,a0,a6,a5,a2,a4,c6,l E S,g0,l I E,l K R,l S F,l S G,l S L,l J A,l S O,c J I,c8,b6,f4,a A O,d S M,l J M,b R A,m8,b R O,f S Q,a M A,d8,a A M,n8,a9,g L Q,f8,t0,h K Q,h M K,l M G,e G G,w8,f M D]), ([P Q S T],[a1,a0,a6,a5,a3,a2,a4,g0,l K R,l S F,l S L,x3,l S S,b9,c8,d5,b6,a8,b0,f4,b I Q,l J M,m8,c5,g E J,a R J,d7,d8,f9,t4,a R G,d4,f1,f8,h J S,h M K,i R K,l S Q,l S R,d2,a I B,f T A,e K F,e A K,h M O,n3,e Q M]),
  ([N A B D],[a1,a0,a6,a5,a2,a4,c6,g0,l K R,l S F,l S G,l S L,l S T,b9,c8,d5,b6,h6,b0,f4,b I Q,l J M,b R A,m8,c3,g E J,a R J,b A A,d8,f9,n8,l K M,a R M,a T T,o9,f1,f8,t4,h M K,e G E,e R K,f M M,f T E,f T F,y9,g1,c A G,e2,g F R,g G E,x5,h J Q,x2,h S Q,h S R,b Q I,d J L,g6,c O M,i O T,h J I]), ([],[a1,a0,c0,a6,a5,a2,a4,d9,g0,l K R,l S F,l S G,l S L,l S T,o2,c J I,c8,d5,b6,f4,b D K,l J M,m8,c3,a A O,l J A,f S Q,g E E,h D A,d8,f E T,a A M,a9,d O E,f8,t0,h K O,h J M,h M K,e G E,f M D,f M Q,w8,g G J,l M G,c D B,h S I])
]

private def rupStepsT : StepTree := .node (.node (.node (.node (.node (.leaf rsT0) (.leaf rsT1)) (.node (.leaf rsT2) (.leaf rsT3))) (.node (.node (.leaf rsT4) (.leaf rsT5)) (.node (.leaf rsT6) (.leaf rsT7)))) (.node (.node (.node (.leaf rsT8) (.leaf rsT9)) (.node (.leaf rsT10) (.leaf rsT11))) (.node (.node (.leaf rsT12) (.leaf rsT13)) (.node (.leaf rsT14) (.node (.leaf rsT15) (.leaf rsT16)))))) (.node (.node (.node (.node (.leaf rsT17) (.leaf rsT18)) (.node (.leaf rsT19) (.leaf rsT20))) (.node (.node (.leaf rsT21) (.leaf rsT22)) (.node (.leaf rsT23) (.leaf rsT24)))) (.node (.node (.node (.leaf rsT25) (.leaf rsT26)) (.node (.leaf rsT27) (.leaf rsT28))) (.node (.node (.leaf rsT29) (.leaf rsT30)) (.node (.leaf rsT31) (.node (.leaf rsT32) (.leaf rsT33))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_T : checkProof initClausesT origSpecsT rupStepsT = true := rfl

private def spF0 : List (OrigSpec) := [
  .m1F A B D E, .m1T A B D E, .m2F A B D E, .m3F A B D E, .m3T A B D E, .m1F A B D F, .m1T A B D F, .m2F A B D F,
  .m2T A B D F, .m3F A B D F, .m3T A B D F, .m3F A B D G, .m2F A B D M, .m1T A B E F, .m3T A B E F, .m1F A B E G,
  .m1T A B E G, .m3F A B E G, .m3T A B E G, .m3F A B E M, .m1F A B F G, .m3F A B F G, .m1T A B F I, .m1F A B F J,
  .m3F A B F M, .m3F A B G M, .m3F A B G Q, .m2T A D E F, .m3T A D E F, .m1T A D E G, .m3F A D E G, .m3T A D E J
]
private def spF1 : List (OrigSpec) := [
  .m3F A D F G, .m3T A D F J, .m1F A D G M, .m3F A D G M, .m3F A E F G, .m3F A E F J, .m3F A E F Q, .m1T A E G J,
  .m3T A E G J, .m3F A E G K, .m2F A E G M, .m3F A E G M, .m2F A E G Q, .m3F A E G Q, .m3F A E J K, .m3F A E J M,
  .m3F A E J Q, .m3F A E M O, .m2F A E M Q, .m3F A E M Q, .m3T A F G J, .m1F A F I J, .m3T A F I L, .m2F A G M Q,
  .m3F A G M Q, .m3F A G O Q, .m3F A M O Q, .m1T B D E F, .m2T B D E F, .m3T B D E F, .m1F B D E G, .m1T B D E G
]
private def spF2 : List (OrigSpec) := [
  .m2F B D E G, .m2T B D E G, .m3F B D E G, .m3T B D E G, .m1F B D E I, .m2T B D E J, .m3T B D E J, .m1F B D E M,
  .m1T B D E M, .m2F B D E M, .m3F B D E M, .m1F B D F G, .m1T B D F G, .m2F B D F G, .m3F B D F G, .m3T B D F G,
  .m1F B D F I, .m2T B D F I, .m3T B D F I, .m1F B D F J, .m1T B D F J, .m1T B D G I, .m1T B D G J, .m3T B D G J,
  .m3F B D G M, .m1F B D I J, .m3T B D J L, .m1F B D J M, .m1T B E F G, .m3F B E F G, .m2F B E F I, .m2T B E F I
]
private def spF3 : List (OrigSpec) := [
  .m3F B E F I, .m2T B E F J, .m3F B E F J, .m1T B E F M, .m2F B E F M, .m2T B E G I, .m1T B E G J, .m2F B E G J,
  .m2T B E G J, .m3F B E G J, .m3T B E G J, .m3F B E G K, .m1F B E G M, .m2F B E G M, .m3F B E G M, .m3F B E G Q,
  .m1F B E I J, .m1F B E J K, .m3F B E J K, .m1F B E J M, .m3F B E J Q, .m3F B E K M, .m3F B E M O, .m3F B E M Q,
  .m3F B E O Q, .m2T B F G I, .m1T B F G J, .m2T B F G J, .m3T B F G J, .m1F B F I J, .m2F B F I K, .m3T B F I L
]
private def spF4 : List (OrigSpec) := [
  .m3T B F I O, .m2T B F J L, .m1F B G I J, .m2F B G J K, .m3F B G J K, .m2F B G J M, .m3F B G M Q, .m3T B I J K,
  .m1F B M O Q, .m3F B M O Q, .m1F B M O R, .m3F B M Q R, .m1T D E F G, .m2T D E F G, .m3T D E F G, .m2T D E F I,
  .m3T D E F I, .m1T D E F J, .m2T D E F J, .m3T D E F J, .m2T D E F L, .m3T D E F L, .m1T D E F M, .m2T D E F O,
  .m3T D E F O, .m2T D E G I, .m3T D E G I, .m1F D E G J, .m1T D E G J, .m2T D E G J, .m3T D E G J, .m2F D E G K
]
private def spF5 : List (OrigSpec) := [
  .m3F D E G K, .m1F D E G M, .m2F D E G M, .m3F D E G M, .m1T D E G O, .m2F D E G O, .m3F D E G O, .m1F D E I J,
  .m3T D E I L, .m2F D E J K, .m3F D E J K, .m2T D E J L, .m1F D E J M, .m3F D E M O, .m1F D E M Q, .m2F D E M Q,
  .m3F D E M Q, .m3F D E Q R, .m1F D F G I, .m2T D F G I, .m1T D F G J, .m2T D F G J, .m3T D F G J, .m1T D F G K,
  .m3T D F G K, .m2F D F G M, .m3F D F G M, .m2F D F G Q, .m3F D F G Q, .m1F D F I J, .m2T D F I L, .m3T D F I L
]
private def spF6 : List (OrigSpec) := [
  .m2F D F I O, .m2T D F I O, .m3T D F I O, .m2F D F J K, .m3F D F J K, .m2T D F J L, .m2F D F J M, .m2T D F K L,
  .m3F D F K M, .m2F D F M Q, .m1F D G I J, .m3F D G I J, .m2F D G J K, .m3F D G J K, .m2T D G J L, .m3T D G J L,
  .m3F D G K M, .m3F D G M Q, .m3T D G M Q, .m2T D I J K, .m1F D I J L, .m1F D I J O, .m3T D I K L, .m2T D I L O,
  .m3F D J K M, .m2F D J L M, .m3F D M O Q, .m2F D M Q R, .m3F D M Q R, .m1F E F G I, .m2T E F G I, .m1F E F G J
]
private def spF7 : List (OrigSpec) := [
  .m1T E F G J, .m2T E F G J, .m3T E F G J, .m1F E F G K, .m2F E F G K, .m3F E F G K, .m1F E F G M, .m2F E F G O,
  .m1F E F G Q, .m2F E F G Q, .m3F E F G Q, .m1F E F I J, .m3F E F I J, .m2F E F I K, .m3F E F I K, .m1F E F I L,
  .m2F E F I L, .m3T E F I L, .m1F E F I Q, .m2F E F I Q, .m1F E F J K, .m2F E F J K, .m3T E F J K, .m1F E F J Q,
  .m1F E F M Q, .m2F E F M Q, .m1F E G I J, .m3F E G I J, .m1F E G I K, .m2F E G I K, .m2T E G I L, .m3T E G I L
]
private def spF8 : List (OrigSpec) := [
  .m1F E G J K, .m1T E G J K, .m2F E G J K, .m3F E G J K, .m3T E G J K, .m2T E G J L, .m3T E G J L, .m1T E G J M,
  .m2F E G J M, .m3T E G J M, .m3F E G J O, .m2F E G J Q, .m3F E G J Q, .m3T E G J Q, .m2F E G K M, .m3T E G K O,
  .m3F E G K Q, .m3T E G K Q, .m3F E G K T, .m1F E G M O, .m2F E G M O, .m3F E G M O, .m1F E G M Q, .m2F E G M Q,
  .m3F E G M Q, .m1F E G M R, .m2F E G M R, .m3F E G M R, .m2F E G M S, .m3F E G M S, .m1F E G M T, .m2F E G M T
]
private def spF9 : List (OrigSpec) := [
  .m3F E G M T, .m1F E G O Q, .m2F E G O Q, .m3F E G O Q, .m2F E G Q R, .m2F E G Q S, .m2F E G S T, .m2T E I J K,
  .m1F E I J L, .m2T E I J L, .m3T E I K L, .m2F E I L Q, .m2F E J K M, .m3F E J K M, .m3F E J K Q, .m1F E J M Q,
  .m2F E J M Q, .m2F E J O Q, .m2T E K M O, .m1F E K M Q, .m2T E K M Q, .m3F E K O Q, .m2F E K Q R, .m3F E M O Q,
  .m2F E M O R, .m3F E M O R, .m3F E M O T, .m1F E M Q R, .m2F E M Q R, .m3F E M Q R, .m3T E M Q R, .m2F E M Q S
]
private def spF10 : List (OrigSpec) := [
  .m2T E M Q S, .m3F E M Q S, .m3F E M R S, .m3F E Q R S, .m3F F G I J, .m1T F G I L, .m2T F G I L, .m3T F G I L,
  .m2T F G I O, .m1T F G J K, .m2T F G J K, .m3T F G J K, .m1T F G J L, .m2T F G J L, .m3T F G J L, .m1T F G J M,
  .m3T F G J M, .m1T F G J O, .m1T F G J Q, .m1T F G K L, .m2T F G K L, .m3T F G K L, .m1F F G K M, .m3F F G K M,
  .m3T F G K M, .m1F F G K Q, .m1T F G K Q, .m3F F G L M, .m3T F G M O, .m1T F G M Q, .m2F F G M Q, .m3F F G M Q
]
private def spF11 : List (OrigSpec) := [
  .m3T F G M Q, .m3T F G M R, .m2F F G M S, .m3F F G M S, .m2F F G M T, .m3F F G M T, .m2T F G O R, .m1F F G Q R,
  .m2T F G Q R, .m3F F G Q R, .m2T F I J K, .m3T F I J K, .m1F F I J L, .m2T F I J L, .m2F F I J M, .m3F F I J M,
  .m1F F I J O, .m1T F I K L, .m3T F I K L, .m2F F I K M, .m3T F I K O, .m1F F I L O, .m2T F I L O, .m3T F I L O,
  .m2T F J K L, .m3T F J K L, .m2F F J K M, .m3F F J K M, .m3F F J K O, .m3T F J K O, .m2F F J K Q, .m2T F J K Q
]
private def spF12 : List (OrigSpec) := [
  .m3F F J K Q, .m3T F J K Q, .m3F F J K R, .m2F F J L M, .m1T F J L O, .m1F F J L Q, .m1T F J M O, .m2F F J Q R,
  .m2T F K M Q, .m3T F L O Q, .m2T F L O R, .m3T F L O R, .m3F F M O Q, .m3F F M O R, .m2T F M Q R, .m3F F M Q R,
  .m3T F O Q R, .m1F G I J K, .m1F G I J L, .m3F G I J M, .m2T G I J O, .m1F G I J Q, .m2F G I K M, .m1F G I K O,
  .m1F G I K Q, .m1F G I K R, .m2F G I L O, .m3F G I L O, .m1F G I L Q, .m2F G I M O, .m1F G J K L, .m2T G J K L
]
private def spF13 : List (OrigSpec) := [
  .m3T G J K L, .m1F G J K M, .m2F G J K M, .m3F G J K M, .m1F G J K O, .m2F G J K O, .m3F G J K O, .m1F G J K Q,
  .m2F G J K Q, .m3F G J K Q, .m2F G J K R, .m3F G J K R, .m3F G J K T, .m2F G J L M, .m1F G J L O, .m3F G J L O,
  .m1F G J L Q, .m2F G J L Q, .m3F G J L Q, .m2F G J L R, .m3F G J L R, .m2F G J M O, .m1T G J M Q, .m2F G J M Q,
  .m2F G J M T, .m2F G J O Q, .m3F G J O Q, .m2F G J O S, .m2F G J Q R, .m2F G J R S, .m3F G J R S, .m2F G K L M
]
private def spF14 : List (OrigSpec) := [
  .m1F G K L O, .m3F G K L O, .m2F G K L Q, .m3F G K L Q, .m1F G K L R, .m3F G K L R, .m1F G K M O, .m2T G K M O,
  .m1F G K M Q, .m2F G K M Q, .m2T G K M Q, .m3F G K M Q, .m1F G K M R, .m2F G K M R, .m1F G K M S, .m2F G K O Q,
  .m3F G K O Q, .m3F G K O R, .m2F G K O S, .m3F G K O S, .m1F G K Q R, .m2F G K Q R, .m3F G K Q R, .m3T G L M O,
  .m3T G L O R, .m1F G M O Q, .m1T G M O Q, .m3F G M O Q, .m3F G M O R, .m2F G M Q R, .m3F G M Q R, .m3T G M Q R
]
private def spF15 : List (OrigSpec) := [
  .m2F G M Q S, .m3F G M Q S, .m2F G M Q T, .m3F G M Q T, .m3F G M R S, .m3F G M R T, .m3T G O Q R, .m2F G O Q S,
  .m3F G O R S, .m2T G Q R S, .m3T G Q R T, .m2T I J K L, .m3T I J K L, .m1T I J K M, .m3T I J K M, .m1T I J K O,
  .m2T I J K O, .m3T I J K O, .m1T I J K Q, .m3T I J K Q, .m1T I J K R, .m3T I J K R, .m2T I J K S, .m1T I J L O,
  .m2T I J L O, .m2T I J L Q, .m2T I J L R, .m2T I J L S, .m2T I J M O, .m3T I J M O, .m1T I J M Q, .m2T I J M Q
]
private def spF16 : List (OrigSpec) := [
  .m2T I J O Q, .m3T I J Q R, .m3T I J R S, .m2F I K L M, .m2F I K L O, .m2F I K L Q, .m1T I K M O, .m3T I K M O,
  .m3T I K M R, .m1T I K O R, .m3F I K O S, .m2T I K Q R, .m3T I K Q R, .m1T I L M O, .m3T I L M O, .m1T I L M Q,
  .m3T I L M R, .m1T I L O R, .m3T I L O R, .m2T I L Q R, .m3T I L Q R, .m1T I O Q R, .m3T I O Q R, .m1T J K L M,
  .m1T J K L O, .m3T J K L O, .m1T J K L Q, .m3T J K L Q, .m1T J K L R, .m2T J K M O, .m3T J K M O, .m1F J K M Q
]
private def spF17 : List (OrigSpec) := [
  .m2F J K M Q, .m2T J K M Q, .m3F J K M Q, .m1F J K M R, .m3F J K M R, .m2F J K M S, .m3F J K M S, .m2F J K M T,
  .m3F J K M T, .m1F J K O Q, .m2F J K O Q, .m3F J K O Q, .m3T J K O Q, .m1T J K O R, .m2T J K O R, .m2F J K O T,
  .m1T J K Q R, .m1T J K R S, .m2F J L O Q, .m1F J L O R, .m2T J L O R, .m1F J L Q R, .m2T J M Q R, .m3F J M Q R,
  .m2T J O R S, .m3T J O R S, .m2F K L M O, .m2F K L M Q, .m2F K L O Q, .m2F K L O R, .m2F K L Q R, .m2F K L R S
]
private def spF18 : List (OrigSpec) := [
  .m3T K M O Q, .m2T K M O R, .m3T K M O R, .m2T K M O S, .m2F K M Q R, .m2T K M Q R, .m3T K M Q R, .m1T K M Q S,
  .m2T K M Q S, .m3T K M Q S, .m1F K M R S, .m2T K M R S, .m3F K M R S, .m2T K M S T, .m2T K O Q R, .m3T K O Q R,
  .m2F K O Q S, .m3T K O Q S, .m2T K O Q T, .m3T K O Q T, .m2F K O R S, .m2T K O R S, .m3F K O R S, .m3T K O R S,
  .m2F K Q R S, .m2T K Q R S, .m3F K Q R S, .m2F K Q S T, .m2T K Q S T, .m3F K Q S T, .m2T K R S T, .m1T L M O R
]
private def spF19 : List (OrigSpec) := [
  .m1F L O Q R, .m1T L O Q R, .m2T L O Q R, .m3T L O Q R, .m2F L O R S, .m2T L O R S, .m2T L O R T, .m3T L O R T,
  .m2T L O S T, .m3T L O S T, .m1F M O Q R, .m1T M O Q R, .m2T M O Q R, .m3T M O Q R, .m2F M O Q S, .m2F M O Q T,
  .m2F M O R S, .m2F M O S T, .m2F M Q R S, .m2T M Q R S, .m3F M Q R S, .m3T M Q R S, .m2F M Q R T, .m2T M Q R T,
  .m3F M Q R T, .m3T M Q R T, .m2F M Q S T, .m2T M Q S T, .m3F M Q S T, .m2F O Q R S, .m2T O Q R S, .m3T O Q R S
]
private def spF20 : List (OrigSpec) := [
  .m1T O Q R T, .m3T O Q R T, .m2F O Q S T, .m2T O Q S T, .m3F O Q S T, .m2F O R S T, .m2T O R S T, .m3F O R S T,
  .m3T O R S T, .m1F Q R S T, .m1T Q R S T, .m2F Q R S T, .m2T Q R S T, .m3F Q R S T, .m3T Q R S T, .k5 A B D E F,
  .k5 A B D E G, .k5 A B D F G, .k5 A B D F I, .k5 A B D F J, .k5 A B D F L, .k5 A B D F O, .k5 A B D G I, .k5 A B D G J,
  .k5 A B D I K, .k5 A B D I L, .k5 A B D I O, .k5 A B D J L, .k5 A B D K L, .k5 A B E F I, .k5 A B E F J, .k5 A B E F L
]
private def spF21 : List (OrigSpec) := [
  .k5 A B E F O, .k5 A B E G I, .k5 A B E G J, .k5 A B E G L, .k5 A B E I L, .k5 A B E I O, .k5 A B E J K, .k5 A B E J L,
  .k5 A B E J O, .k5 A B E M O, .k5 A B E M Q, .k5 A B F G I, .k5 A B F G J, .k5 A B F I J, .k5 A B F I L, .k5 A B F I O,
  .k5 A B F J L, .k5 A B F J Q, .k5 A B F K L, .k5 A B F L O, .k5 A B G I L, .k5 A B G J L, .k5 A B G M O, .k5 A B I K L,
  .k5 A B I L O, .k5 A B I L R, .k5 A B M Q R, .k5 A D E F I, .k5 A D E F J, .k5 A D E F L, .k5 A D E F O, .k5 A D E G I
]
private def spF22 : List (OrigSpec) := [
  .k5 A D E G J, .k5 A D E G K, .k5 A D E J L, .k5 A D E K L, .k5 A D F G I, .k5 A D F G J, .k5 A D F G K, .k5 A D F I L,
  .k5 A D F I O, .k5 A D F J L, .k5 A D F J O, .k5 A D F K L, .k5 A D F L O, .k5 A D G I L, .k5 A D G J L, .k5 A D G K O,
  .k5 A D I K L, .k5 A D I L R, .k5 A D J K L, .k5 A D J O R, .k5 A E F G J, .k5 A E F I L, .k5 A E F J L, .k5 A E F J O,
  .k5 A E F L O, .k5 A E G J L, .k5 A E G J M, .k5 A E G J Q, .k5 A E G K L, .k5 A E G K O, .k5 A E J K L, .k5 A E J L O
]
private def spF23 : List (OrigSpec) := [
  .k5 A F G J L, .k5 A F G J S, .k5 A F G K L, .k5 A F G K O, .k5 A F I K L, .k5 A F I L O, .k5 A F I L Q, .k5 A F I L R,
  .k5 A F I O R, .k5 A F J K L, .k5 A F J K Q, .k5 A F J O R, .k5 A F J O S, .k5 A F L O R, .k5 A F L Q R, .k5 A G O S T,
  .k5 A I J K L, .k5 A J K O R, .k5 B D E F I, .k5 B D E F J, .k5 B D E F L, .k5 B D E F O, .k5 B D E G I, .k5 B D E G J,
  .k5 B D E G L, .k5 B D E J L, .k5 B D E K L, .k5 B D E M O, .k5 B D F G I, .k5 B D F G J, .k5 B D F G K, .k5 B D F I L
]
private def spF24 : List (OrigSpec) := [
  .k5 B D F I O, .k5 B D F I T, .k5 B D F J L, .k5 B D F J O, .k5 B D F J Q, .k5 B D F K L, .k5 B D F K Q, .k5 B D F L O,
  .k5 B D F M O, .k5 B D G I L, .k5 B D G J K, .k5 B D G J L, .k5 B D G J M, .k5 B D G J O, .k5 B D G K L, .k5 B D G K O,
  .k5 B D G K Q, .k5 B D G M O, .k5 B D G M Q, .k5 B D I J K, .k5 B D I K L, .k5 B D I L O, .k5 B D I L R, .k5 B D I O R,
  .k5 B D J K L, .k5 B D J K Q, .k5 B D J L O, .k5 B D J L R, .k5 B D J O R, .k5 B D L O R, .k5 B E F G J, .k5 B E F I L
]
private def spF25 : List (OrigSpec) := [
  .k5 B E F J O, .k5 B E G I L, .k5 B E G I O, .k5 B E G J K, .k5 B E G J L, .k5 B E G J M, .k5 B E G J O, .k5 B E G J R,
  .k5 B E G K L, .k5 B E G K O, .k5 B E G K Q, .k5 B E G K R, .k5 B E G Q R, .k5 B E G R S, .k5 B E I Q R, .k5 B E J K L,
  .k5 B E J L O, .k5 B E J O R, .k5 B E K R S, .k5 B F G I L, .k5 B F G J L, .k5 B F G J O, .k5 B F G K L, .k5 B F G K O,
  .k5 B F G K Q, .k5 B F G K R, .k5 B F G M O, .k5 B F G M R, .k5 B F G M S, .k5 B F I J K, .k5 B F I K L, .k5 B F I L M
]
private def spF26 : List (OrigSpec) := [
  .k5 B F I L O, .k5 B F I L Q, .k5 B F I L R, .k5 B F I L S, .k5 B F I M O, .k5 B F I O R, .k5 B F I Q R, .k5 B F I R S,
  .k5 B F J K L, .k5 B F J K Q, .k5 B F J L O, .k5 B F J O R, .k5 B F L O Q, .k5 B F L O R, .k5 B F L O S, .k5 B F O Q R,
  .k5 B G I L O, .k5 B G I O R, .k5 B G J K L, .k5 B G J K O, .k5 B G M Q R, .k5 B I J K L, .k5 B I J K O, .k5 B I J K Q,
  .k5 B I J K R, .k5 B I L O R, .k5 B I L R S, .k5 B J K O R, .k5 B J L O R, .k5 B J L R S, .k5 B J L S T, .k5 D E F G J
]
private def spF27 : List (OrigSpec) := [
  .k5 D E F G K, .k5 D E F G O, .k5 D E F G Q, .k5 D E F I K, .k5 D E F I L, .k5 D E F I O, .k5 D E F I Q, .k5 D E F I R,
  .k5 D E F J K, .k5 D E F J L, .k5 D E F J O, .k5 D E F K L, .k5 D E F K Q, .k5 D E F L O, .k5 D E F L R, .k5 D E F O R,
  .k5 D E F Q R, .k5 D E G I K, .k5 D E G I L, .k5 D E G J K, .k5 D E G J L, .k5 D E G J M, .k5 D E G J O, .k5 D E G J Q,
  .k5 D E G J R, .k5 D E G J S, .k5 D E G K L, .k5 D E G K O, .k5 D E G K Q, .k5 D E G K R, .k5 D E G O R, .k5 D E G Q R
]
private def spF28 : List (OrigSpec) := [
  .k5 D E I K L, .k5 D E I L O, .k5 D E I O R, .k5 D E I Q R, .k5 D E J K L, .k5 D E J L O, .k5 D E J O R, .k5 D E J O S,
  .k5 D E J Q R, .k5 D E L O R, .k5 D E L O S, .k5 D E M O R, .k5 D E M O T, .k5 D E M Q R, .k5 D E M R S, .k5 D E O Q R,
  .k5 D E Q R S, .k5 D F G I L, .k5 D F G I O, .k5 D F G J K, .k5 D F G J L, .k5 D F G J M, .k5 D F G J O, .k5 D F G J Q,
  .k5 D F G K L, .k5 D F G K O, .k5 D F G K Q, .k5 D F G K S, .k5 D F G M O, .k5 D F G M R, .k5 D F G M T, .k5 D F G Q R
]
private def spF29 : List (OrigSpec) := [
  .k5 D F I J K, .k5 D F I K L, .k5 D F I K O, .k5 D F I L M, .k5 D F I L O, .k5 D F I L R, .k5 D F I L S, .k5 D F I O R,
  .k5 D F I O S, .k5 D F I Q R, .k5 D F I R S, .k5 D F J K L, .k5 D F J K O, .k5 D F J L O, .k5 D F J L R, .k5 D F J M O,
  .k5 D F J O R, .k5 D F J O S, .k5 D F K R S, .k5 D F L O R, .k5 D F L R S, .k5 D G I K O, .k5 D G I L O, .k5 D G I L R,
  .k5 D G I O R, .k5 D G J K L, .k5 D G J L O, .k5 D G J O R, .k5 D G K M O, .k5 D G L R S, .k5 D G M Q R, .k5 D G M S T
]
private def spF30 : List (OrigSpec) := [
  .k5 D G Q R S, .k5 D I J K L, .k5 D I J K O, .k5 D I J K Q, .k5 D I J K R, .k5 D I K Q R, .k5 D I K R S, .k5 D I L O R,
  .k5 D I L O S, .k5 D I L Q R, .k5 D I L Q S, .k5 D I L R S, .k5 D I L R T, .k5 D I O Q R, .k5 D I O R S, .k5 D I O S T,
  .k5 D J K O R, .k5 D J K O S, .k5 D J L O R, .k5 D J L R S, .k5 D J M O R, .k5 D J O Q R, .k5 D J O R S, .k5 D J O S T,
  .k5 D L O R S, .k5 D L O S T, .k5 E G I L O, .k5 E G I L R, .k5 E G I O R, .k5 E G J K L, .k5 E G J K Q, .k5 E G J L R
]
private def spF31 : List (OrigSpec) := [
  .k5 E G J Q R, .k5 E G K O R, .k5 E G K Q R, .k5 E G L O R, .k5 E G L O S, .k5 E I J K L, .k5 E I J K O, .k5 E I J K Q,
  .k5 E I L O S, .k5 E J K L R, .k5 E J K M O, .k5 E J K O R, .k5 E J O Q R, .k5 E K O Q R, .k5 E L O Q R, .k5 E M O Q R,
  .k5 E M O Q T, .k5 E M Q R T, .k5 E M Q S T, .k5 F G I L O, .k5 F G I L Q, .k5 F G I O R, .k5 F G J K L, .k5 F G J L O,
  .k5 F G J L Q, .k5 F G J L R, .k5 F G J M O, .k5 F G J M Q, .k5 F G J O R, .k5 F G J Q S, .k5 F G K L O, .k5 F G K L R
]
private def spF32 : List (OrigSpec) := [
  .k5 F G K M O, .k5 F G K O R, .k5 F G K Q R, .k5 F G K R S, .k5 F G L O R, .k5 F G L O S, .k5 F G L Q R, .k5 F G L Q S,
  .k5 F G M O R, .k5 F G M O S, .k5 F G M Q R, .k5 F G M S T, .k5 F G O Q R, .k5 F G O R S, .k5 F G Q R S, .k5 F I J K L,
  .k5 F I J K O, .k5 F I J K Q, .k5 F I J K R, .k5 F I K M S, .k5 F I K Q R, .k5 F I K R S, .k5 F I L O Q, .k5 F I L O R,
  .k5 F I L O S, .k5 F I L O T, .k5 F I L Q R, .k5 F I L Q S, .k5 F I L R S, .k5 F I L R T, .k5 F I O Q R, .k5 F J K L O
]
private def spF33 : List (OrigSpec) := [
  .k5 F J K L Q, .k5 F J K L R, .k5 F J K L S, .k5 F J K M O, .k5 F J K M S, .k5 F J K O R, .k5 F J K O S, .k5 F J K Q R,
  .k5 F J K Q S, .k5 F J K Q T, .k5 F J K R S, .k5 F J L O R, .k5 F J L O S, .k5 F J L O T, .k5 F J L Q R, .k5 F J L Q S,
  .k5 F J L R S, .k5 F J L S T, .k5 F J M O R, .k5 F J M O S, .k5 F J M Q R, .k5 F J O Q R, .k5 F J O Q S, .k5 F J O R S,
  .k5 F J Q R S, .k5 F K M O R, .k5 F K M Q R, .k5 F K M Q S, .k5 F K O Q R, .k5 F K O Q T, .k5 F K O R S, .k5 F K Q R S
]
private def spF34 : List (OrigSpec) := [
  .k5 F L O Q R, .k5 F L O R S, .k5 F L O R T, .k5 F L O S T, .k5 F L Q R S, .k5 F L R S T, .k5 F O Q R S, .k5 F O Q R T,
  .k5 F O R S T, .k5 G K M O R, .k5 G K O Q R, .k5 G K Q R S, .k5 G L O Q R, .k5 G M O Q R, .k5 G M Q R S, .k5 G M Q R T,
  .k5 G M R S T, .k5 I J K L O, .k5 I J K L Q, .k5 I J K L R, .k5 I J K L S, .k5 I J K L T, .k5 I J K M O, .k5 I J K M Q,
  .k5 I J K M R, .k5 I J K M S, .k5 I J K O Q, .k5 I J K O R, .k5 I J K O S, .k5 I J K Q R, .k5 I J K Q S, .k5 I J K Q T
]
private def spF35 : List (OrigSpec) := [
  .k5 I J K R S, .k5 I J K S T, .k5 I J L O R, .k5 I J L O S, .k5 I J L O T, .k5 I J L Q R, .k5 I J L Q S, .k5 I J L R S,
  .k5 I J L R T, .k5 I J L S T, .k5 I J M O R, .k5 I J M O S, .k5 I J M Q R, .k5 I J M Q S, .k5 I J M Q T, .k5 I J M R S,
  .k5 I J M S T, .k5 I J O Q R, .k5 I J O Q S, .k5 I J O R S, .k5 I J O R T, .k5 I J O S T, .k5 I J Q R S, .k5 I J Q R T,
  .k5 I J Q S T, .k5 I J R S T, .k5 I K M O R, .k5 I K M O S, .k5 I K M Q R, .k5 I K M Q S, .k5 I K M R S, .k5 I K M S T
]
private def spF36 : List (OrigSpec) := [
  .k5 I K O Q R, .k5 I K O Q T, .k5 I K O R S, .k5 I K O S T, .k5 I K Q R S, .k5 I K Q S T, .k5 I K R S T, .k5 I L M Q R,
  .k5 I L M Q S, .k5 I L O Q R, .k5 I L O R S, .k5 I L O R T, .k5 I L O S T, .k5 I L Q R S, .k5 I L Q R T, .k5 I L Q S T,
  .k5 I L R S T, .k5 I M O R T, .k5 I O Q R S, .k5 I O Q R T, .k5 I O R S T, .k5 J K O R S, .k5 J K Q R S, .k5 J L O Q R,
  .k5 J L R S T, .k5 J M O Q R, .k5 J M Q R S, .k5 J M Q R T, .k5 J M Q S T, .k5 J O Q R S, .k5 J O Q R T, .k5 J O R S T
]
private def spF37 : List (OrigSpec) := [
  .k5 K M O Q R, .k5 K M O R S, .k5 K M O R T, .k5 K M O S T, .k5 K M Q R S, .k5 K M Q R T, .k5 K M Q S T, .k5 K M R S T,
  .k5 K O Q R S, .k5 K O Q R T, .k5 K O Q S T, .k5 K O R S T, .k5 K Q R S T, .k5 L M Q R S, .k5 L M Q S T, .k5 L M R S T,
  .k5 L O Q R S, .k5 L O Q R T, .k5 L O Q S T, .k5 L O R S T, .k5 L Q R S T, .k5 M O Q R S, .k5 M O Q R T, .k5 O Q R S T,
  .k6 A B D E G J, .k6 A B D E G K, .k6 A B D E G M, .k6 A B D E K M, .k6 A B D E M Q, .k6 A B D E M R, .k6 A B D E M S, .k6 A B D E M T
]
private def spF38 : List (OrigSpec) := [
  .k6 A B D E O Q, .k6 A B D E Q R, .k6 A B D E Q S, .k6 A B D E Q T, .k6 A B D E R S, .k6 A B D E R T, .k6 A B D E S T, .k6 A B D F G M,
  .k6 A B D F G Q, .k6 A B D F K M, .k6 A B D F M Q, .k6 A B D F M S, .k6 A B D F M T, .k6 A B D G J K, .k6 A B D G K M, .k6 A B D G M Q,
  .k6 A B D G M R, .k6 A B D G M S, .k6 A B D G M T, .k6 A B D G O Q, .k6 A B D G Q R, .k6 A B D I K M, .k6 A B D J K M, .k6 A B D J M Q,
  .k6 A B D M O Q, .k6 A B D M Q R, .k6 A B D M Q S, .k6 A B D M Q T, .k6 A B D M R S, .k6 A B D M R T, .k6 A B D M S T, .k6 A B D Q R S
]
private def spF39 : List (OrigSpec) := [
  .k6 A B D Q S T, .k6 A B E F G M, .k6 A B E G J K, .k6 A B E G K M, .k6 A B E G M Q, .k6 A B E G M R, .k6 A B E G M S, .k6 A B E G M T,
  .k6 A B E G O Q, .k6 A B E J K M, .k6 A B E J M Q, .k6 A B E J O Q, .k6 A B E K M Q, .k6 A B E M O Q, .k6 A B E M Q R, .k6 A B E M Q S,
  .k6 A B E M Q T, .k6 A B E M R S, .k6 A B E M R T, .k6 A B E M S T, .k6 A B E O R S, .k6 A B E Q R S, .k6 A B E Q R T, .k6 A B E Q S T,
  .k6 A B E R S T, .k6 A B F G K M, .k6 A B F G K Q, .k6 A B F G M Q, .k6 A B F G M T, .k6 A B F G Q R, .k6 A B F I J M, .k6 A B F J K M
]
private def spF40 : List (OrigSpec) := [
  .k6 A B F M Q R, .k6 A B G I K M, .k6 A B G J K M, .k6 A B G M S T, .k6 A B M O Q S, .k6 A B M O Q T, .k6 A B M O R S, .k6 A B M Q R S,
  .k6 A B M Q R T, .k6 A B M Q S T, .k6 A B M R S T, .k6 A B Q R S T, .k6 A D E G K M, .k6 A D E G M Q, .k6 A D E G M R, .k6 A D E G M S,
  .k6 A D E G M T, .k6 A D E G O Q, .k6 A D E J K M, .k6 A D E J M S, .k6 A D E K M Q, .k6 A D E K M T, .k6 A D E M O Q, .k6 A D E M Q R,
  .k6 A D E M Q S, .k6 A D E M Q T, .k6 A D E M R S, .k6 A D E M R T, .k6 A D E M S T, .k6 A D E Q R S, .k6 A D E Q R T, .k6 A D E Q S T
]
private def spF41 : List (OrigSpec) := [
  .k6 A D E R S T, .k6 A D F G K M, .k6 A D F G M Q, .k6 A D F G M T, .k6 A D F G Q T, .k6 A D F J K M, .k6 A D G J K M, .k6 A D G M S T,
  .k6 A D M Q R S, .k6 A D M Q R T, .k6 A D M Q S T, .k6 A D M R S T, .k6 A D Q R S T, .k6 A E F G K M, .k6 A E F G M Q, .k6 A E F G M S,
  .k6 A E F G M T, .k6 A E F G Q R, .k6 A E F I J M, .k6 A E F J K M, .k6 A E G J K M, .k6 A E G J K Q, .k6 A E G J K R, .k6 A E G J L R,
  .k6 A E G J Q R, .k6 A E G K M Q, .k6 A E G K M R, .k6 A E G K M S, .k6 A E G K M T, .k6 A E G K Q R, .k6 A E G K R S, .k6 A E G M O Q
]
private def spF42 : List (OrigSpec) := [
  .k6 A E G M O R, .k6 A E G M Q R, .k6 A E G M Q S, .k6 A E G M Q T, .k6 A E G M R T, .k6 A E G M S T, .k6 A E G Q R S, .k6 A E G Q R T,
  .k6 A E G Q S T, .k6 A E G R S T, .k6 A E J K M Q, .k6 A E J M S T, .k6 A E K Q S T, .k6 A E K R S T, .k6 A E M O Q S, .k6 A E M O Q T,
  .k6 A E M O R S, .k6 A E M O S T, .k6 A E M Q R S, .k6 A E M Q R T, .k6 A E M Q S T, .k6 A E M R S T, .k6 A E O R S T, .k6 A E Q R S T,
  .k6 A F I L O Q, .k6 A F J Q R T, .k6 A G J K M Q, .k6 A G J K M S, .k6 A G J O Q S, .k6 A G J Q R T, .k6 A G K O R S, .k6 A M O Q S T
]
private def spF43 : List (OrigSpec) := [
  .k6 A M O R S T, .k6 A M Q R S T, .k6 B D E G K M, .k6 B D E G L M, .k6 B D E G M Q, .k6 B D E G M R, .k6 B D E G M S, .k6 B D E G M T,
  .k6 B D E G O Q, .k6 B D E G Q R, .k6 B D E I J M, .k6 B D E I K Q, .k6 B D E J K M, .k6 B D E M O Q, .k6 B D E M Q R, .k6 B D E M Q S,
  .k6 B D E M Q T, .k6 B D E M R S, .k6 B D E M R T, .k6 B D E M S T, .k6 B D F G K M, .k6 B D F G L M, .k6 B D F G M Q, .k6 B D F G M R,
  .k6 B D F G M S, .k6 B D F G M T, .k6 B D F G O Q, .k6 B D F G Q R, .k6 B D F G Q S, .k6 B D F I J M, .k6 B D F I O Q, .k6 B D F J K M
]
private def spF44 : List (OrigSpec) := [
  .k6 B D F J L M, .k6 B D F J M T, .k6 B D F J O Q, .k6 B D F L O Q, .k6 B D F M O Q, .k6 B D F M Q S, .k6 B D G I J M, .k6 B D G J K M,
  .k6 B D G K M Q, .k6 B D G K Q R, .k6 B D G M R S, .k6 B D G M S T, .k6 B D J K O Q, .k6 B D M O R S, .k6 B D M Q R S, .k6 B D M Q R T,
  .k6 B D M Q S T, .k6 B D M R S T, .k6 B D Q R S T, .k6 B E F G K M, .k6 B E F G M Q, .k6 B E F G M S, .k6 B E F G M T, .k6 B E F G O Q,
  .k6 B E F G Q R, .k6 B E F G Q S, .k6 B E F I J M, .k6 B E F K M Q, .k6 B E F M Q R, .k6 B E G J K M, .k6 B E G J K Q, .k6 B E G J O R
]
private def spF45 : List (OrigSpec) := [
  .k6 B E G K M Q, .k6 B E G K M R, .k6 B E G K M S, .k6 B E G K M T, .k6 B E G K Q R, .k6 B E G K R S, .k6 B E G M O Q, .k6 B E G M Q R,
  .k6 B E G M Q S, .k6 B E G M Q T, .k6 B E G M R S, .k6 B E G M R T, .k6 B E G M S T, .k6 B E G O Q T, .k6 B E G O R S, .k6 B E G Q R S,
  .k6 B E G Q R T, .k6 B E G Q S T, .k6 B E G R S T, .k6 B E J K M Q, .k6 B E J K M R, .k6 B E J K M S, .k6 B E J K M T, .k6 B E J K O Q,
  .k6 B E J K Q S, .k6 B E J M O Q, .k6 B E J M Q S, .k6 B E J M S T, .k6 B E J O R S, .k6 B E J Q R S, .k6 B E K O R S, .k6 B E K Q R S
]
private def spF46 : List (OrigSpec) := [
  .k6 B E M O Q S, .k6 B E M O Q T, .k6 B E M O R S, .k6 B E M O S T, .k6 B E M Q R S, .k6 B E M Q R T, .k6 B E M Q S T, .k6 B E M R S T,
  .k6 B E O R S T, .k6 B E Q R S T, .k6 B F G K M Q, .k6 B F G K M R, .k6 B F G K M T, .k6 B F G L O Q, .k6 B F G M O Q, .k6 B F G M Q S,
  .k6 B F G M Q T, .k6 B F G M R T, .k6 B F G M S T, .k6 B F G Q R S, .k6 B F G Q R T, .k6 B F I J O Q, .k6 B F I K M S, .k6 B F J K M Q,
  .k6 B F J K M T, .k6 B F J M Q T, .k6 B F M Q R S, .k6 B F M Q R T, .k6 B F Q R S T, .k6 B G J K M Q, .k6 B G J K M S, .k6 B G J K M T
]
private def spF47 : List (OrigSpec) := [
  .k6 B G J K O S, .k6 B G J L Q R, .k6 B G J M Q S, .k6 B G J M S T, .k6 B G K O R S, .k6 B G K O S T, .k6 B G K Q S T, .k6 B G M R S T,
  .k6 B G Q R S T, .k6 B I K Q R T, .k6 B M O Q S T, .k6 B M O R S T, .k6 B M Q R S T, .k6 D E G I K M, .k6 D E G J K M, .k6 D E G J K O,
  .k6 D E G J K Q, .k6 D E G K M Q, .k6 D E G K M R, .k6 D E G K M S, .k6 D E G K M T, .k6 D E G K Q R, .k6 D E G K Q S, .k6 D E G K R S,
  .k6 D E G K S T, .k6 D E G M O Q, .k6 D E G M Q R, .k6 D E G M Q S, .k6 D E G M Q T, .k6 D E G M R S, .k6 D E G M R T, .k6 D E G M S T
]
private def spF48 : List (OrigSpec) := [
  .k6 D E G O Q T, .k6 D E G O S T, .k6 D E G Q R S, .k6 D E G Q R T, .k6 D E G Q S T, .k6 D E G R S T, .k6 D E J K M Q, .k6 D E J K M S,
  .k6 D E J K O Q, .k6 D E J M O Q, .k6 D E J M Q S, .k6 D E K O R S, .k6 D E K Q R S, .k6 D E M O Q S, .k6 D E M O Q T, .k6 D E M O R S,
  .k6 D E M O S T, .k6 D E M Q R S, .k6 D E M Q R T, .k6 D E M Q S T, .k6 D E M R S T, .k6 D E O R S T, .k6 D E Q R S T, .k6 D F G K L M,
  .k6 D F G K M Q, .k6 D F G K M R, .k6 D F G K M S, .k6 D F G K M T, .k6 D F G K Q R, .k6 D F G M O Q, .k6 D F G M Q T, .k6 D F G M S T
]
private def spF49 : List (OrigSpec) := [
  .k6 D F G Q S T, .k6 D F I J O T, .k6 D F I L O Q, .k6 D F J K M Q, .k6 D F J K M S, .k6 D F J M Q S, .k6 D F M Q R S, .k6 D G J K M Q,
  .k6 D G J K M R, .k6 D G J K M S, .k6 D G J K M T, .k6 D G J K O Q, .k6 D G J K Q R, .k6 D G J M O Q, .k6 D G J M S T, .k6 D G J O Q S,
  .k6 D G J O Q T, .k6 D G J O R S, .k6 D G J Q R S, .k6 D G J Q R T, .k6 D G K O Q S, .k6 D G K O R S, .k6 D G K O S T, .k6 D G K Q R S,
  .k6 D G K Q S T, .k6 D G M O Q S, .k6 D G M O Q T, .k6 D G M O R S, .k6 D G M Q S T, .k6 D G M R S T, .k6 D G Q R S T, .k6 D J K M R S
]
private def spF50 : List (OrigSpec) := [
  .k6 D M O Q S T, .k6 D M O R S T, .k6 D M Q R S T, .k6 E F G K M Q, .k6 E F G K M R, .k6 E F G K M S, .k6 E F G K M T, .k6 E F G K O Q,
  .k6 E F G K Q R, .k6 E F G K Q S, .k6 E F G K R S, .k6 E F G L O Q, .k6 E F G M O Q, .k6 E F G M Q R, .k6 E F G M Q S, .k6 E F G M Q T,
  .k6 E F G M R S, .k6 E F G M R T, .k6 E F G M S T, .k6 E F G O Q S, .k6 E F G O Q T, .k6 E F G O R S, .k6 E F G O S T, .k6 E F G Q R S,
  .k6 E F G Q R T, .k6 E F G Q S T, .k6 E F G R S T, .k6 E F I J M Q, .k6 E F I J M R, .k6 E F I J M S, .k6 E F I J M T, .k6 E F I J O T
]
private def spF51 : List (OrigSpec) := [
  .k6 E F I K M Q, .k6 E F I K M S, .k6 E F I K O Q, .k6 E F I K O S, .k6 E F I K R S, .k6 E F I L M Q, .k6 E F I L O Q, .k6 E F I L O R,
  .k6 E F I M Q S, .k6 E F I O R S, .k6 E F J K M Q, .k6 E F J K M R, .k6 E F J K M S, .k6 E F J K M T, .k6 E F J K O Q, .k6 E F J K O R,
  .k6 E F J K Q R, .k6 E F J K Q S, .k6 E F J L O Q, .k6 E F J L Q R, .k6 E F J M O Q, .k6 E F J M Q T, .k6 E F J Q R T, .k6 E F K L O Q,
  .k6 E F K O R S, .k6 E F K Q R S, .k6 E F K Q S T, .k6 E F M O Q S, .k6 E F M O Q T, .k6 E F M O R S, .k6 E F M O R T, .k6 E F M O S T
]
private def spF52 : List (OrigSpec) := [
  .k6 E F M Q R S, .k6 E F M Q R T, .k6 E F M Q S T, .k6 E F M R S T, .k6 E F O Q S T, .k6 E F Q R S T, .k6 E G I K M T, .k6 E G I L O Q,
  .k6 E G I L O R, .k6 E G J K M Q, .k6 E G J K M R, .k6 E G J K M S, .k6 E G J K M T, .k6 E G J K O Q, .k6 E G J K O R, .k6 E G J K Q R,
  .k6 E G J K Q S, .k6 E G J K R S, .k6 E G J K R T, .k6 E G J L O Q, .k6 E G J L O R, .k6 E G J L Q R, .k6 E G J L R S, .k6 E G J M O Q,
  .k6 E G J M Q R, .k6 E G J M Q S, .k6 E G J M Q T, .k6 E G J M R S, .k6 E G J M R T, .k6 E G J M S T, .k6 E G J O Q S, .k6 E G J O Q T
]
private def spF53 : List (OrigSpec) := [
  .k6 E G J O R S, .k6 E G J O S T, .k6 E G J Q R S, .k6 E G J Q R T, .k6 E G J Q S T, .k6 E G J R S T, .k6 E G K L O Q, .k6 E G K L R S,
  .k6 E G K M Q R, .k6 E G K M Q T, .k6 E G K M R S, .k6 E G K O R S, .k6 E G K O S T, .k6 E G K Q R S, .k6 E G K Q R T, .k6 E G K Q S T,
  .k6 E G K R S T, .k6 E G M O Q S, .k6 E G M O Q T, .k6 E G M O R S, .k6 E G M O R T, .k6 E G M O S T, .k6 E G M Q R S, .k6 E G M Q R T,
  .k6 E G M Q S T, .k6 E G M R S T, .k6 E G O R S T, .k6 E G Q R S T, .k6 E I K Q R T, .k6 E I L O R S, .k6 E I M Q R T, .k6 E J K M Q R
]
private def spF54 : List (OrigSpec) := [
  .k6 E J K M R S, .k6 E J K M S T, .k6 E J K O Q T, .k6 E J K O R S, .k6 E J K O S T, .k6 E J K Q R S, .k6 E J K Q S T, .k6 E J K R S T,
  .k6 E J M Q S T, .k6 E K L O R S, .k6 E K M R S T, .k6 E K O R S T, .k6 E K Q R S T, .k6 E M O Q S T, .k6 E M O R S T, .k6 E M Q R S T,
  .k6 F G Q R S T, .k6 F I K O S T, .k6 F I Q R S T, .k6 F J K Q S T, .k6 G I K O R S, .k6 G I K O S T, .k6 G I L O R S, .k6 G I L Q R S,
  .k6 G I L R S T, .k6 G I Q R S T, .k6 G J K M Q R, .k6 G J K M Q S, .k6 G J K M Q T, .k6 G J K M R S, .k6 G J K M S T, .k6 G J K O Q T
]
private def spF55 : List (OrigSpec) := [
  .k6 G J K O R S, .k6 G J K O S T, .k6 G J K Q R S, .k6 G J K Q R T, .k6 G J K Q S T, .k6 G J K R S T, .k6 G J L O Q T, .k6 G J L O S T,
  .k6 G J L Q R S, .k6 G J L R S T, .k6 G J M O Q T, .k6 G J O Q S T, .k6 G J O R S T, .k6 G J Q R S T, .k6 G K L R S T, .k6 G K O R S T,
  .k6 G K Q R S T, .k6 G M O R S T, .k6 G M Q R S T, .k6 J K O R S T, .k6 J K Q R S T, .k6 J L Q R S T, .k6 J M Q R S T, .k6 K L O Q S T,
  .k6 K L O R S T, .k6 K L Q R S T, .j44 A F D E B D, .j44 A G B E B F, .j44 A G B E D F, .j44 A G D E B F, .j35 A G E B D E, .j35 A G E B D F
]
private def spF56 : List (OrigSpec) := [
  .j44 A I B F B D, .j44 A I B G D E, .j44 A I E G B D, .j44 A I E G B F, .j44 A I E G D F, .j44 A J B D F I, .j44 A J B E D F, .j44 A J B E D I,
  .j44 A J B E F I, .j44 A J B F D I, .j44 A J B G D E, .j44 A J B G D F, .j44 A J B G F I, .j44 A J D E B F, .j44 A J D E B I, .j44 A J D E F I,
  .j44 A J D F B I, .j44 A J D G B F, .j44 A J D G F I, .j44 A J E F B D, .j44 A J E F B I, .j44 A J E F D I, .j44 A J E G B D, .j44 A J E G B F,
  .j44 A J E G B I, .j44 A J E G D F, .j44 A J E G D I, .j44 A J E G F I, .j44 A J F G B D, .j35 A J E B D I, .j35 A J E B F I, .j35 A J G B D I
]
private def spF57 : List (OrigSpec) := [
  .j35 A J G B F I, .j35 A J G E F I, .j35 A K G E F I, .j44 A L B G D E, .j44 A L E G B D, .j44 A L G J B D, .j44 A M B D E G, .j44 A M B D I J,
  .j44 A M B E D F, .j44 A M B E F G, .j44 A M B E I J, .j44 A M B E J K, .j44 A M B F I J, .j44 A M D E I J, .j44 A M D F I J, .j44 A M D G I J,
  .j44 A M F G I J, .j35 A M B B D G, .j35 A M B B E G, .j35 A M B D E G, .j35 A M B D F G, .j35 A M B D F J, .j35 A M B E F G, .j35 A M B E G K,
  .j35 A M B F I J, .j35 A M D B E G, .j35 A M D B E J, .j35 A M D B J K, .j35 A M D E G K, .j35 A M E B D F, .j35 A M E B D G, .j35 A M E B D J
]
private def spF58 : List (OrigSpec) := [
  .j35 A M E B D L, .j35 A M E B F G, .j35 A M E B F J, .j35 A M E B G K, .j35 A M E B J K, .j35 A M E D F G, .j35 A M E D F J, .j35 A M E D F K,
  .j35 A M E D G K, .j35 A M E D I J, .j35 A M E D J K, .j35 A M E F G K, .j35 A M E G J K, .j35 A M G B F K, .j44 A O E M I J, .j44 A O F I D F,
  .j35 A O M B D E, .j35 A O M B D J, .j35 A O M D E J, .j35 A O M G J K, .j35 A Q B E G K, .j35 A Q B E G M, .j35 A Q D E G M, .j35 A Q E B D F,
  .j35 A Q E B D G, .j35 A Q E B E M, .j35 A Q E B F G, .j35 A Q E D F G, .j35 A Q E D F M, .j35 A Q E D G O, .j35 A Q E F G M, .j35 A Q E F G O
]
private def spF59 : List (OrigSpec) := [
  .j35 A Q E F J K, .j35 A Q E G J K, .j35 A Q G B F G, .j35 A Q M B D E, .j35 A Q M B D G, .j35 A Q M B E G, .j35 A Q M B F G, .j35 A Q M B F J,
  .j35 A Q M B G K, .j35 A Q M B G O, .j35 A Q M D E G, .j35 A Q M D E O, .j35 A Q M E F G, .j35 A Q M E G K, .j35 A Q M E G M, .j35 A Q M E G O,
  .j35 A Q M E J K, .j35 A Q M G J K, .j35 A Q M G J L, .j44 B G D E D F, .j44 B I E G D E, .j44 B I E G D F, .j44 B J D E F I, .j44 B J D E G I,
  .j44 B J D G D I, .j44 B J D G F I, .j44 B J D G G I, .j44 B J E F D I, .j44 B J E F F I, .j44 B J E G D F, .j44 B J E G D I, .j44 B J E G F I
]
private def spF60 : List (OrigSpec) := [
  .j44 B J F G D I, .j44 B J F G F I, .j35 B J E D F I, .j35 B J E D G I, .j35 B J E E F I, .j35 B J G D E I, .j35 B J G D F I, .j35 B J G E F I,
  .j44 B K D G F I, .j35 B K E D F I, .j35 B K G E F I, .j44 B L D J F I, .j44 B L E G D F, .j44 B L E G F I, .j44 B L E J D I, .j44 B L E J F I,
  .j44 B L E K D I, .j44 B L F I D G, .j44 B L F J D I, .j44 B L G J D E, .j44 B L G J D F, .j44 B L G J D I, .j44 B L G J F I, .j44 B L G K D F,
  .j44 B L G K D I, .j35 B L K D E I, .j44 B M D E E G, .j44 B M D E F G, .j44 B M D E F J, .j44 B M D E F K, .j44 B M D E I K, .j44 B M D E I L
]
private def spF61 : List (OrigSpec) := [
  .j44 B M D E J L, .j44 B M D F F G, .j44 B M D F I J, .j44 B M D F I K, .j44 B M D G F J, .j44 B M D G I J, .j44 B M D G I K, .j44 B M F G I J,
  .j44 B M F G I K, .j44 B M G J F G, .j35 B M D D E G, .j35 B M D E G K, .j35 B M D E I J, .j35 B M D E J K, .j35 B M D F I J, .j35 B M D F I K,
  .j35 B M D F J K, .j35 B M D G I K, .j35 B M D G J K, .j35 B M E D E G, .j35 B M E D F G, .j35 B M E D F J, .j35 B M E D F K, .j35 B M E D F L,
  .j35 B M E D G K, .j35 B M E D I J, .j35 B M E D I K, .j35 B M E D J K, .j35 B M E D J L, .j35 B M E F G K, .j35 B M E F I J, .j35 B M E F I K
]
private def spF62 : List (OrigSpec) := [
  .j35 B M E F I L, .j35 B M E F J K, .j35 B M E G J K, .j35 B M F D E G, .j35 B M F E J K, .j35 B M G E J K, .j44 B O D G F J, .j44 B O D G I J,
  .j44 B O D G I K, .j44 B O D J F I, .j44 B O D J G I, .j44 B O E J F I, .j44 B O E M D I, .j44 B O E M F I, .j44 B O F G I L, .j44 B O F K I L,
  .j44 B O G J D I, .j44 B O G K D I, .j44 B O G K F I, .j44 B O G M F K, .j44 B O J M F K, .j35 B O E D I K, .j35 B O E F I J, .j35 B O E F I K,
  .j35 B O G D F K, .j35 B O M D E G, .j35 B O M D E K, .j35 B O M D E L, .j35 B O M D F G, .j35 B O M D F J, .j35 B O M D F K, .j35 B O M D I K
]
private def spF63 : List (OrigSpec) := [
  .j35 B O M D I L, .j35 B O M E F I, .j35 B O M E J K, .j35 B O M F I K, .j35 B O M F I L, .j35 B O M G J K, .j35 B O M G J L, .j44 B Q E G F L,
  .j44 B Q E J F L, .j44 B Q F G I L, .j44 B Q G J F L, .j44 B Q G K F L, .j44 B Q G M F I, .j44 B Q J M F L, .j35 B Q D E G K, .j35 B Q D E G M,
  .j35 B Q D E J O, .j35 B Q D F G M, .j35 B Q D F M O, .j35 B Q E D F G, .j35 B Q E D F L, .j35 B Q E D F M, .j35 B Q E D G M, .j35 B Q E D G O,
  .j35 B Q E D J M, .j35 B Q E D J O, .j35 B Q E D M O, .j35 B Q E E G M, .j35 B Q E F G K, .j35 B Q E F G M, .j35 B Q E F I J, .j35 B Q E F J K
]
private def spF64 : List (OrigSpec) := [
  .j35 B Q E F J O, .j35 B Q E I K M, .j35 B Q F E G M, .j35 B Q F F G M, .j35 B Q G E G M, .j35 B Q M D E G, .j35 B Q M D E L, .j35 B Q M D F G,
  .j35 B Q M D F J, .j35 B Q M D F K, .j35 B Q M D F O, .j35 B Q M D G L, .j35 B Q M D G O, .j35 B Q M D J K, .j35 B Q M D J O, .j35 B Q M E F G,
  .j35 B Q M E F K, .j35 B Q M E G K, .j35 B Q M E G O, .j35 B Q M E I K, .j35 B Q M E I L, .j35 B Q M E I O, .j35 B Q M E J K, .j35 B Q M E J L,
  .j35 B Q M E J O, .j35 B Q M F G K, .j35 B Q M F G O, .j35 B Q M F I J, .j35 B Q M F I K, .j35 B Q M F I L, .j35 B Q M F J K, .j35 B Q M F J L
]
private def spF65 : List (OrigSpec) := [
  .j35 B Q M G I L, .j35 B Q M G I O, .j35 B Q M G J K, .j35 B Q M G L O, .j35 B Q M K L O, .j44 B R O Q F I, .j35 B R E D F G, .j35 B R E D K M,
  .j35 B R M D F K, .j35 B R M D J K, .j35 B R M E F K, .j35 B R M E I L, .j35 B R M E J L, .j35 B R M E J O, .j35 B R M G I L, .j35 B R M G J Q,
  .j35 B R Q E G K, .j35 B R Q E G M, .j35 B R Q E G O, .j35 B R Q E J K, .j35 B R Q F I L, .j35 B R Q F J L, .j35 B R Q G J L, .j44 B T O R E G,
  .j44 D J E F F I, .j44 D J E G F I, .j44 D J E G G I, .j44 D J F G G I, .j44 D K E F F G, .j44 D K E G F I, .j44 D K E G G J, .j44 D L E G F I
]
private def spF66 : List (OrigSpec) := [
  .j44 D L E J F I, .j44 D L E K F I, .j44 D L E K F J, .j44 D L G J F I, .j44 D L G K F I, .j44 D L J K F I, .j44 D M F G I J, .j44 D M F G I K,
  .j44 D M F G I L, .j44 D M F G J K, .j44 D M F J I K, .j44 D M G J E G, .j35 D M E F G K, .j35 D M E F G L, .j35 D M E F I J, .j35 D M E F I K,
  .j35 D M E F I L, .j35 D M E F J K, .j35 D M E F J L, .j35 D M E G J K, .j44 D O E F I J, .j44 D O E F I L, .j44 D O E G F J, .j44 D O E G I J,
  .j44 D O E G I K, .j44 D O E G I L, .j44 D O E G J K, .j44 D O E J F I, .j44 D O E J F L, .j44 D O E K F I, .j44 D O E K I L, .j44 D O E K J L
]
private def spF67 : List (OrigSpec) := [
  .j44 D O E M F I, .j44 D O E M F J, .j44 D O E M F K, .j44 D O E M I J, .j44 D O E M I K, .j44 D O E M I L, .j44 D O E M J K, .j44 D O E M J L,
  .j44 D O F G I J, .j44 D O F G I K, .j44 D O F G I L, .j44 D O F J I L, .j44 D O F K I L, .j44 D O F M I J, .j44 D O F M I K, .j44 D O F M I L,
  .j44 D O F M J K, .j44 D O G J F I, .j44 D O G J F L, .j44 D O G K F I, .j44 D O G K F L, .j44 D O G K I L, .j44 D O G M F I, .j44 D O G M F K,
  .j44 D O G M F L, .j44 D O G M I J, .j44 D O G M I K, .j44 D O G M I L, .j44 D O J K F I, .j44 D O J K F L, .j44 D O J M F K, .j44 D O J M F L
]
private def spF68 : List (OrigSpec) := [
  .j35 D O E F J K, .j35 D O E G J K, .j35 D O G E J L, .j35 D O G F I K, .j35 D O M E J K, .j35 D O M E J L, .j35 D O M F I J, .j35 D O M F I K,
  .j35 D O M F I L, .j35 D O M G J K, .j44 D Q E G J K, .j44 D Q E K F I, .j44 D Q E K I L, .j44 D Q E K I O, .j44 D Q E K J L, .j44 D Q E K J O,
  .j44 D Q E K L O, .j44 D Q E M F I, .j44 D Q E M F L, .j44 D Q E M F O, .j44 D Q E M G K, .j44 D Q E M I L, .j44 D Q E M I O, .j44 D Q E M J K,
  .j44 D Q E M J L, .j44 D Q E M L O, .j44 D Q F G I L, .j44 D Q F G I O, .j44 D Q F J I O, .j44 D Q F K I L, .j44 D Q F K I O, .j44 D Q F K J L
]
private def spF69 : List (OrigSpec) := [
  .j44 D Q F K J O, .j44 D Q F M I L, .j44 D Q F M J K, .j44 D Q F M J L, .j44 D Q F M J O, .j44 D Q G J E G, .j44 D Q G J F L, .j44 D Q G J F O,
  .j44 D Q G J I O, .j44 D Q G K F L, .j44 D Q G K I O, .j44 D Q G K L O, .j44 D Q G M F I, .j44 D Q G M F J, .j44 D Q G M F L, .j44 D Q G M F O,
  .j44 D Q G M I J, .j44 D Q G M I K, .j44 D Q G M I L, .j44 D Q G M I O, .j44 D Q G M J K, .j44 D Q G M J O, .j44 D Q G M L O, .j44 D Q J K F O,
  .j44 D Q J K I O, .j44 D Q K M I O, .j35 D Q E E G M, .j35 D Q E F G M, .j35 D Q E F G O, .j35 D Q E F J K, .j35 D Q E F J M, .j35 D Q E F K O
]
private def spF70 : List (OrigSpec) := [
  .j35 D Q E F M O, .j35 D Q E G J K, .j35 D Q E G M O, .j35 D Q E I K M, .j35 D Q E I L O, .j35 D Q E J K M, .j35 D Q E J K O, .j35 D Q G E G M,
  .j35 D Q G E J K, .j35 D Q M E G K, .j35 D Q M E J K, .j35 D Q M E J L, .j35 D Q M E J O, .j35 D Q M F G K, .j35 D Q M F J K, .j35 D Q M G I K,
  .j35 D Q M G I L, .j35 D Q M G J K, .j35 D Q M G J L, .j35 D Q M G J O, .j35 D Q M J L O, .j44 D R E K I L, .j44 D R E K J L, .j44 D R E M I L,
  .j44 D R E M J K, .j44 D R E M J L, .j44 D R E O J K, .j44 D R E Q J K, .j44 D R F G I L, .j44 D R F G I O, .j44 D R F K I O, .j44 D R F L I O
]
private def spF71 : List (OrigSpec) := [
  .j44 D R F M J K, .j44 D R F M J L, .j44 D R F O I L, .j44 D R F Q J K, .j44 D R G J F L, .j44 D R G J F O, .j44 D R G J I L, .j44 D R G K I O,
  .j44 D R G M I L, .j44 D R G M J K, .j44 D R G O I K, .j44 D R G O I L, .j44 D R G O J K, .j44 D R G Q I K, .j44 D R G Q I L, .j44 D R G Q J K,
  .j44 D R J K F O, .j44 D R J K I O, .j44 D R J O F L, .j44 D R M O I L, .j35 D R E F G M, .j35 D R E F G Q, .j35 D R E F K M, .j35 D R E G K Q,
  .j35 D R E J K M, .j35 D R E J K Q, .j35 D R M E J K, .j35 D R M E J L, .j35 D R M F J L, .j35 D R M G I L, .j35 D R M G J Q, .j35 D R M G K Q
]
private def spF72 : List (OrigSpec) := [
  .j35 D R Q E G K, .j35 D R Q E J K, .j35 D R Q E M O, .j35 D R Q F I J, .j35 D R Q G J K, .j44 D S F G G M, .j35 D S E F G M, .j35 D S E G K R,
  .j35 D S E G O Q, .j35 D S E G O R, .j35 D S E J K M, .j35 D S E J K Q, .j35 D S M E J K, .j35 D S M G J R, .j35 D S M J O R, .j35 D S Q E M R,
  .j35 D S Q G J R, .j35 D S Q G K O, .j44 E K G J F I, .j44 E L G J F I, .j44 E L G K F G, .j44 E L G K F I, .j44 E L J K F I, .j44 E L J K G J,
  .j35 E M I G J K, .j35 E M J G J K, .j35 E M K F J K, .j35 E M K G J K, .j44 E O G J F L, .j44 E O G J I L, .j44 E O G K F I, .j44 E O G K F L
]
private def spF73 : List (OrigSpec) := [
  .j44 E O G K I L, .j44 E O G K J L, .j44 E O J K F L, .j44 E O J K I L, .j44 E O K M F I, .j35 E O G F I K, .j35 E O G F I L, .j35 E O G F J K,
  .j35 E O K F I L, .j35 E O K G I L, .j35 E O M F G K, .j35 E O M F G L, .j35 E O M F I J, .j35 E O M F I K, .j35 E O M F I L, .j35 E O M F J K,
  .j35 E O M G I L, .j35 E O M G J K, .j35 E O M G J L, .j35 E O M G K L, .j44 E Q G J F L, .j44 E Q G J F O, .j44 E Q G J I L, .j44 E Q G J I O,
  .j44 E Q G J J K, .j44 E Q G K F I, .j44 E Q G K F L, .j44 E Q G K F O, .j44 E Q G K I L, .j44 E Q G K I O, .j44 E Q G K L O, .j44 E Q J K F O
]
private def spF74 : List (OrigSpec) := [
  .j44 E Q K M F I, .j35 E Q F F G M, .j35 E Q F G M O, .j35 E Q G F I K, .j35 E Q G F I L, .j35 E Q G F J K, .j35 E Q G F L O, .j35 E Q G G J L,
  .j35 E Q G G M O, .j35 E Q G J K M, .j35 E Q G J K O, .j35 E Q K F I L, .j35 E Q K F J L, .j35 E Q K G I L, .j35 E Q K G I O, .j35 E Q K G J L,
  .j35 E Q K G J O, .j35 E Q K J L O, .j35 E Q M F G K, .j35 E Q M F G L, .j35 E Q M F G M, .j35 E Q M F G O, .j35 E Q M F I J, .j35 E Q M F I K,
  .j35 E Q M F I L, .j35 E Q M F I O, .j35 E Q M F J K, .j35 E Q M F J L, .j35 E Q M F J O, .j35 E Q M F L O, .j35 E Q M G I K, .j35 E Q M G I L
]
private def spF75 : List (OrigSpec) := [
  .j35 E Q M G I O, .j35 E Q M G J K, .j35 E Q M G J L, .j35 E Q M G J O, .j35 E Q M G K L, .j35 E Q M G K M, .j35 E Q M G L O, .j35 E Q M G M O,
  .j35 E Q M I L O, .j35 E Q M J K O, .j35 E Q M J L O, .j35 E Q M J M O, .j35 E Q M K L O, .j35 E Q O G J K, .j35 E Q O G M O, .j44 E R G J F L,
  .j44 E R G J F O, .j44 E R G K F I, .j44 E R G K I L, .j44 E R G O F G, .j44 E R G O F K, .j44 E R G O I K, .j44 E R G O J K, .j44 E R G O K L,
  .j44 E R G Q F G, .j44 E R G Q F I, .j44 E R G Q F K, .j44 E R G Q F L, .j44 E R G Q I K, .j44 E R G Q I L, .j44 E R G Q J K, .j44 E R G Q J L
]
private def spF76 : List (OrigSpec) := [
  .j44 E R G Q L O, .j44 E R J K F O, .j44 E R J K I O, .j44 E R J L F O, .j44 E R J O F L, .j44 E R M O I L, .j44 E R M Q F L, .j44 E R M Q F O,
  .j44 E R M Q G O, .j44 E R M Q J K, .j44 E R O Q J K, .j35 E R K F J L, .j35 E R M F G K, .j35 E R M F G M, .j35 E R M F G Q, .j35 E R M F I J,
  .j35 E R M F I K, .j35 E R M F I L, .j35 E R M F J K, .j35 E R M F J L, .j35 E R M F J Q, .j35 E R M F K Q, .j35 E R M G I L, .j35 E R M G J K,
  .j35 E R M G J L, .j35 E R M G J Q, .j35 E R M G K Q, .j35 E R M G L Q, .j35 E R M I L O, .j35 E R M I L Q, .j35 E R M J L O, .j35 E R M K L O
]
private def spF77 : List (OrigSpec) := [
  .j35 E R O G J K, .j35 E R O G J L, .j35 E R Q F G K, .j35 E R Q F G M, .j35 E R Q F G O, .j35 E R Q F G Q, .j35 E R Q F I L, .j35 E R Q F J K,
  .j35 E R Q G J K, .j35 E R Q G J L, .j35 E R Q G K L, .j35 E R Q G M O, .j35 E R Q G M Q, .j35 E R Q J K M, .j44 E S M R G M, .j35 E S M F G M,
  .j35 E S M F G R, .j35 E S M F I J, .j35 E S M F I K, .j35 E S M F J K, .j35 E S M F K R, .j35 E S M F O Q, .j35 E S M F O R, .j35 E S M G J K,
  .j35 E S M G J L, .j35 E S M G J R, .j35 E S M G K M, .j35 E S M G K R, .j35 E S M G O R, .j35 E S M J K Q, .j35 E S M J O R, .j35 E S M K O R
]
private def spF78 : List (OrigSpec) := [
  .j35 E S M K Q R, .j35 E S Q F G M, .j35 E S Q F G O, .j35 E S Q F G Q, .j35 E S Q F G R, .j35 E S Q F M Q, .j35 E S Q F M R, .j35 E S Q G K R,
  .j35 E S Q G M O, .j35 E S Q G M Q, .j35 E S Q G M R, .j35 E S Q G O R, .j35 E S Q J K M, .j35 E S Q J K Q, .j35 E S Q K O R, .j35 E S Q M O R,
  .j35 E S R F G Q, .j35 E S R F M Q, .j35 E S R G K Q, .j35 E S R G M Q, .j44 E T M Q G M, .j44 E T M R G M, .j44 E T M R M Q, .j44 E T Q R F I,
  .j35 E T M F G M, .j35 E T M F O Q, .j35 E T M G K M, .j35 E T M G M S, .j35 E T M G O Q, .j35 E T M G Q R, .j35 E T M J Q S, .j35 E T M K Q S
]
private def spF79 : List (OrigSpec) := [
  .j35 E T M K R S, .j35 E T M M O Q, .j35 E T M O Q S, .j35 E T M O R S, .j35 E T M Q R S, .j35 E T Q F G M, .j35 E T Q G K M, .j35 E T Q G M O,
  .j35 E T Q G Q S, .j35 E T Q J K M, .j35 E T Q K O S, .j35 E T Q M O R, .j35 E T Q M O S, .j35 E T Q M R S, .j35 E T Q O R S, .j35 E T R G M Q,
  .j35 E T R M Q S, .j35 E T R M R S, .j35 E T S F G M, .j35 E T S G K M, .j35 E T S G M Q, .j35 E T S K Q R, .j35 E T S M O Q, .j35 E T S M Q R,
  .j35 E T S M Q S, .j44 F M G I J K, .j35 F M G I K L, .j44 F O G I I L, .j44 F O G J I L, .j44 F O G K I L, .j44 F O G K J L, .j44 F O G M I J
]
private def spF80 : List (OrigSpec) := [
  .j44 F O G M I K, .j44 F O G M I L, .j44 F O G M J K, .j44 F O G M J L, .j44 F O G M K L, .j44 F O J K I L, .j44 F O J M I K, .j44 F O J M I L,
  .j44 F O K M I L, .j44 F Q G J I L, .j44 F Q G J I O, .j44 F Q G J J K, .j44 F Q G J L O, .j44 F Q G K I L, .j44 F Q G K I O, .j44 F Q G K J L,
  .j44 F Q G K J O, .j44 F Q G K L O, .j44 F Q G M I K, .j44 F Q G M I L, .j44 F Q G M I O, .j44 F Q G M J K, .j44 F Q G M J L, .j44 F Q G M J O,
  .j44 F Q G M L O, .j44 F Q J K I L, .j44 F Q J K I O, .j44 F Q K M I L, .j44 F Q K M I O, .j44 F Q K M J L, .j44 F Q K M J O, .j35 F Q G I K M
]
private def spF81 : List (OrigSpec) := [
  .j35 F Q G I L M, .j35 F Q G I L O, .j35 F Q G J K M, .j35 F Q G J L O, .j35 F Q G J M O, .j35 F Q G K L O, .j35 F Q M I K O, .j35 F Q M I L O,
  .j35 F Q M J K O, .j35 F Q M J L O, .j35 F Q M K L O, .j44 F R G J I O, .j44 F R G K I L, .j44 F R G K I O, .j44 F R G K J O, .j44 F R G K J Q,
  .j44 F R G M I L, .j44 F R G M I O, .j44 F R G M J K, .j44 F R G M J L, .j44 F R G M J O, .j44 F R G M J Q, .j44 F R G M K Q, .j44 F R G M L O,
  .j44 F R G O I K, .j44 F R G O I L, .j44 F R G O J K, .j44 F R G O J L, .j44 F R G O K L, .j44 F R G Q I J, .j44 F R G Q I K, .j44 F R G Q I L
]
private def spF82 : List (OrigSpec) := [
  .j44 F R G Q J K, .j44 F R G Q J L, .j44 F R G Q J O, .j44 F R G Q K L, .j44 F R G Q K O, .j44 F R G Q L O, .j44 F R J K I O, .j44 F R J L I O,
  .j44 F R J O I L, .j44 F R J Q I L, .j44 F R J Q I O, .j44 F R K Q I O, .j44 F R M O I L, .j44 F R M O J L, .j44 F R M Q I L, .j44 F R M Q I O,
  .j44 F R M Q J K, .j44 F R O Q I L, .j44 F R O Q J L, .j35 F R Q I L O, .j35 F R Q J K M, .j35 F R Q J K O, .j35 F R Q J M O, .j44 F S J M L R,
  .j44 F S J Q L R, .j44 F S K R I O, .j44 F S K R J O, .j44 F S Q R M Q, .j44 G O K M I L, .j44 G O K M J L, .j44 G Q J K J L, .j44 G Q K M I L
]
private def spF83 : List (OrigSpec) := [
  .j44 G Q K M J K, .j44 G Q K M J L, .j44 G Q K M J O, .j44 G Q K M L O, .j35 G Q K I L O, .j35 G Q K J L O, .j35 G Q M I J O, .j35 G Q M I K O,
  .j35 G Q M I L O, .j35 G Q M J K M, .j35 G Q M J K O, .j35 G Q M J L O, .j35 G Q M K L O, .j35 G Q O J K M, .j35 G Q O J K O, .j44 G R K O I L,
  .j44 G R K Q I L, .j44 G R K Q I O, .j44 G R K Q J K, .j44 G R K Q J O, .j44 G R M O I L, .j44 G R M O J K, .j44 G R M O J L, .j44 G R M O K L,
  .j44 G R M Q I J, .j44 G R M Q I L, .j44 G R M Q I O, .j44 G R M Q J K, .j44 G R M Q J L, .j44 G R M Q J O, .j44 G R M Q K L, .j44 G R M Q K O
]
private def spF84 : List (OrigSpec) := [
  .j44 G R M Q L O, .j44 G R O Q I L, .j44 G R O Q J K, .j44 G R O Q J L, .j44 G R O Q J O, .j44 G R O Q K L, .j35 G R J I L O, .j35 G R K J L O,
  .j35 G R M I L O, .j35 G R M I L Q, .j35 G R M J K M, .j35 G R M J K Q, .j35 G R M J L O, .j35 G R M J L Q, .j35 G R M K L O, .j35 G R Q I L O,
  .j35 G R Q J K M, .j35 G R Q J K O, .j35 G R Q J L M, .j35 G R Q J L O, .j35 G R Q J M O, .j35 G R Q K L O, .j44 G S K Q J O, .j44 G S K R J L,
  .j44 G S K R J Q, .j44 G S M O I L, .j44 G S M O J L, .j44 G S M O K L, .j44 G S M Q J R, .j44 G S M Q K O, .j44 G S M R J K, .j44 G S M R J L
]
private def spF85 : List (OrigSpec) := [
  .j44 G S M R J O, .j44 G S M R J Q, .j44 G S M R K L, .j44 G S O Q I L, .j44 G S O R J L, .j44 G S O R K L, .j44 G S Q R I L, .j44 G S Q R J K,
  .j44 G S Q R J L, .j44 G S Q R J M, .j44 G S Q R J O, .j44 G S Q R K L, .j44 G S Q R K O, .j44 G S Q R M Q, .j35 G S M I K O, .j35 G S M I L R,
  .j35 G S M I O R, .j35 G S M J K M, .j35 G S M J K O, .j35 G S M J K Q, .j35 G S M J K R, .j35 G S M J L O, .j35 G S M J L Q, .j35 G S M J L R,
  .j35 G S M J M Q, .j35 G S M J O Q, .j35 G S M J O R, .j35 G S M J Q R, .j35 G S M K L O, .j35 G S M K L R, .j35 G S M K O R, .j35 G S M K Q R
]
private def spF86 : List (OrigSpec) := [
  .j35 G S Q I L R, .j35 G S Q I M O, .j35 G S Q J K M, .j35 G S Q J K Q, .j35 G S Q J L R, .j35 G S Q J O R, .j35 G S Q K L O, .j35 G S Q K L R,
  .j35 G S R J K M, .j35 G S R J M Q, .j35 G S R K L O, .j44 G T M S K Q, .j44 G T M S Q R, .j44 G T O R K L, .j44 G T O S K L, .j44 G T Q R K Q,
  .j44 G T Q S K L, .j44 G T Q S O Q, .j44 G T Q S O R, .j44 G T R S K L, .j35 G T K J Q R, .j35 G T M I R S, .j35 G T M J K M, .j35 G T M J K Q,
  .j35 G T M J K S, .j35 G T M J O Q, .j35 G T M J O S, .j35 G T M J Q R, .j35 G T M J Q S, .j35 G T M K O S, .j35 G T M K Q R, .j35 G T M K Q S
]
private def spF87 : List (OrigSpec) := [
  .j35 G T M K R S, .j35 G T M O Q S, .j35 G T M O R S, .j35 G T M Q R S, .j35 G T Q J K Q, .j35 G T S K L R, .j44 I Q J K J O, .j44 I Q J K L O,
  .j44 I Q J M L O, .j44 I Q K M L O, .j44 I R J K L O, .j44 I R J M L Q, .j44 I R J Q L O, .j44 I R K Q L O, .j44 I S J K O R, .j44 I S J K Q R,
  .j44 I S J M O R, .j44 I S J Q L R, .j44 I S J Q O R, .j44 I S J R K O, .j44 I S K M O R, .j44 I S K M Q R, .j44 I S K Q L R, .j44 I S K Q O R,
  .j44 I T K Q O S, .j44 I T K Q R S, .j44 I T K S Q R, .j44 J S O R K O, .j35 J S K L O R, .j35 J S M L O R, .j44 J T M Q Q R, .j35 J T K O Q S
]
private def spF88 : List (OrigSpec) := [
  .j35 J T M O Q S, .j44 K R M O L O, .j44 K R M Q L O, .j44 K S M O L R, .j44 K S M O O R, .j44 K S M O Q R, .j44 K S M Q L O, .j44 K S M Q L R,
  .j44 K S M Q O R, .j44 K S M Q Q R, .j44 K S M R L O, .j44 K S O Q L R, .j44 K S O Q Q R, .j44 K S Q R L O, .j35 K S M L O R, .j35 K S M L Q R,
  .j35 K S Q L O R, .j44 K T M O L R, .j44 K T M O O Q, .j44 K T M O O S, .j44 K T M O R S, .j44 K T M Q L O, .j44 K T M Q L S, .j44 K T M Q O R,
  .j44 K T M Q O S, .j44 K T M Q Q S, .j44 K T M Q R S, .j44 K T M R L S, .j44 K T M R O S, .j44 K T M R Q S, .j44 K T M S L O, .j44 K T M S O R
]
private def spF89 : List (OrigSpec) := [
  .j44 K T M S Q R, .j44 K T O Q L R, .j44 K T O Q L S, .j44 K T O Q R S, .j44 K T O R L S, .j44 K T O R R S, .j44 K T O S L R, .j44 K T Q R L O,
  .j44 K T Q R O S, .j44 K T Q S L O, .j44 K T Q S L R, .j44 K T Q S O R, .j44 K T R S L O, .j35 K T M L O S, .j35 K T M L Q R, .j35 K T M L Q S,
  .j35 K T M L R S, .j35 K T M O Q S, .j35 K T M O R S, .j35 K T M Q R S, .j35 K T O L R S, .j44 L R O Q M O, .j44 L T O Q R S, .j44 L T O R R S,
  .j44 M T Q R O S, .j44 M T Q R R S, .j44 M T Q S O R, .j44 M T Q S R S, .j35 M T Q O R S, .j35 M T Q Q R S, .j35 M T R Q R S, .j35 M T S Q R S
]
private def spF90 : List (OrigSpec) := [
  .j44 O T Q R R S, .j44 O T Q S R S
]

private def origSpecsF : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spF0) (.leaf spF1)) (.node (.leaf spF2) (.node (.leaf spF3) (.leaf spF4)))) (.node (.node (.leaf spF5) (.node (.leaf spF6) (.leaf spF7))) (.node (.leaf spF8) (.node (.leaf spF9) (.leaf spF10))))) (.node (.node (.node (.leaf spF11) (.leaf spF12)) (.node (.leaf spF13) (.node (.leaf spF14) (.leaf spF15)))) (.node (.node (.leaf spF16) (.node (.leaf spF17) (.leaf spF18))) (.node (.leaf spF19) (.node (.leaf spF20) (.leaf spF21)))))) (.node (.node (.node (.node (.leaf spF22) (.leaf spF23)) (.node (.leaf spF24) (.node (.leaf spF25) (.leaf spF26)))) (.node (.node (.leaf spF27) (.node (.leaf spF28) (.leaf spF29))) (.node (.leaf spF30) (.node (.leaf spF31) (.leaf spF32))))) (.node (.node (.node (.leaf spF33) (.node (.leaf spF34) (.leaf spF35))) (.node (.leaf spF36) (.node (.leaf spF37) (.leaf spF38)))) (.node (.node (.leaf spF39) (.node (.leaf spF40) (.leaf spF41))) (.node (.leaf spF42) (.node (.leaf spF43) (.leaf spF44))))))) (.node (.node (.node (.node (.node (.leaf spF45) (.leaf spF46)) (.node (.leaf spF47) (.node (.leaf spF48) (.leaf spF49)))) (.node (.node (.leaf spF50) (.node (.leaf spF51) (.leaf spF52))) (.node (.leaf spF53) (.node (.leaf spF54) (.leaf spF55))))) (.node (.node (.node (.leaf spF56) (.node (.leaf spF57) (.leaf spF58))) (.node (.leaf spF59) (.node (.leaf spF60) (.leaf spF61)))) (.node (.node (.leaf spF62) (.node (.leaf spF63) (.leaf spF64))) (.node (.leaf spF65) (.node (.leaf spF66) (.leaf spF67)))))) (.node (.node (.node (.node (.leaf spF68) (.leaf spF69)) (.node (.leaf spF70) (.node (.leaf spF71) (.leaf spF72)))) (.node (.node (.leaf spF73) (.node (.leaf spF74) (.leaf spF75))) (.node (.leaf spF76) (.node (.leaf spF77) (.leaf spF78))))) (.node (.node (.node (.leaf spF79) (.node (.leaf spF80) (.leaf spF81))) (.node (.leaf spF82) (.node (.leaf spF83) (.leaf spF84)))) (.node (.node (.leaf spF85) (.node (.leaf spF86) (.leaf spF87))) (.node (.leaf spF88) (.node (.leaf spF89) (.leaf spF90)))))))

private def rsF0 : List (List Lit × List Cid) := [
  ([P I J O,P E M T,P D F G,P G M T,N E M O,N G M O,P J O T],[a1,a0,a6,c3,b3,i I Q,g D M,g I K,l A K,o0,f K D,t9,e1]), ([P L R S,P O Q S,P Q S T,N G M O,P R S T],[a1,a0,a6,a5,a3,a2,a4,b1,d0,e G I,b5,a9,a7,h A A,g T J,u0,m E R,d8,c7,e F L,c E B,v9,l R T,c1,c E K,b D L,g F T,b D K,g9,m F O,l0,g T F,d J T,j D G,f B L,c Q I]),
  ([P J O Q,P O Q S,P Q S T],[a1,a0,a6,a5,a3,a2,a4,g T F,m A K,m A L,b3,b1,a9,a7,h A A,b M R,b O G,e F L,e G G,e0,e G E,b Q B,b O J,l A G,m E M,g7,f S K,v9,h L A,d D R,j D G,e T A,c M K]), ([P O Q S,N G M O,P Q S T,P R S T],[a1,a0,a6,a5,m F R,m F Q,b2,c3,b3,e G I,e E S,l0,j6,x0,f T E,g F L,d8,t2,i G R,i K T,i I Q,z9,g K R,o0,x3,o3,j E K,e3,h S I,e1,t9,h G L,j S O,d L K]),
  ([N D E G,N E M T,P O Q T,P J L R,P D F J,P F J O,N E G J],[a5,i G T,c9,j S G,l K Q]), ([N E M T,P F J O,P O Q T,P J L R,P I J O],[a1,a0,a6,a5,a3,a2,a4,t2,c3,b3,a9,c2,i G R,j S M,j S D,z9,j E M,x3,a L L,o5,o0,o3,a L K,j E K,e3,m F T,v1,h E Q,e1,f A S,h S I]),
  ([P D E G,P J L R,P F J O,P O Q T,P O R S,P R S T,P I J O],[a1,a0,a6,a5,a2,a4,t2,b3,a L G,c2,f7,g B J,z9,a L L,o5,o0,a L K,f B L,h E Q,v1,l S O,f A S,e1,h S D,h S G,h S I,l F F,e3,o3,j E A]), ([N E M O,P F J K,N G O R,P J L R,N D E G,P O Q T,P J K O],[a6,a5,a3,j E K,b5,a S M,o3,c9,l F F,l K Q,g G R]),
  ([P F J K,P F G M,P J L R,P O R S,P R S T,P O Q T,N G O R,N D E G,P J K O],[a6,a5,a3,a2,a4,m G D,b5,c D J,c2,g2,o1,f G K,f Q M,w8,g K G,h Q M,l J T,l G I,d E R,c O L,h F M]), ([P E M O,P D G M,P J L R,P I J M,P D F J,P F J M,P O R S,P R S T,P O Q T],[a1,a0,a5,a3,a2,g2,y0,b3,a9,c2,f G K,f Q M,g B J,g F E,h O S,i G J,v4,l J T,e1,d B F,h F J]),
  ([N J O Q,P O Q T,P R S T,P O R S,N O Q S],[a1,a0,a6,a5,a3,a2,a4,e E T,e J O,b2,c3,b3,d0,b5,a9,a7,c2,t2,o1,c7,g O O,g S K,g K G,g T E,i K D,l A K,m B F,b K T,c A I,j6,m G A,m G B,i I A,g Q E,m G E,e3,m G F,i I M,z9,j E M,o0,c9,d6,t9,l K Q,e1,f O I,j7]), ([P I K O,N D F I,P G M T,P B D E,N F G O,N E M O,N E G J,N G M O],[a1,a0,a6,a4,b2,c3,t7,b D L,d3,b D K,j1,j E I,l A L,f L T,c M I,e T A,m6,x4,i I R,i J D,t9,f K D,e1]),
  ([P G J L,N D E G,P O R S,P R S T,P O Q T,N E M O,P J O Q,P J L R,P J L Q],[a1,a0,a6,a5,a3,a2,a4,b O R,g T D,b M L,b2,c3,b3,b1,d T K,l K Q,b5,a7,b O Q,c I R,h A B,g O O,g G R,c7,u6,b S B,b B B,c1,b O K,g S T,j E O,b E G,l S D,e0,a M J,c Q L,m5,d6,d K R,m G I,i5,g Q O,f0,g R F,g T K,m E O,b Q L,d K F,f B S,g F T,f F G,f M Q,i I J,g9,v5,m6,q3,j8,y5]), ([P E G J,N E M O,P R S T,P O R S],[a1,a0,a3,a2,a9,a7,j E M,v9,f0,m E O]),
  ([P F I L,P G M T,N E G J,P J L O,P O Q T,N G K O,N F G K],[a6,a5,a4,v5,e0,g S T,c9,j B Q,f B L,o5]), ([P D E G,P F L O,N G K O,P K M T],[a1,a0,a6,a3,a2,a4,a9,a7,c7,l R T,c1,f B L,f T R,c Q I,j D K])
]
private def rsF1 : List (List Lit × List Cid) := [
  ([N J K O,N E M O,P R S T,P O Q T,P O R S,P J L Q,P Q S T],[a1,a0,a6,a5,a3,a2,a4,m G K,t2,e B L,e I E,f0,t4,b2,b1,b5,a9,a7,b B A,m4,l0,m B O,g T K,m E O,c G R,h A B,c1,c J K,c E B,l R T,g S S,e I O,g F T,g S G,c E A,b T S,m G L,q6,g7,e D A,g R B,g I J,l T B,e F L,m G M,c9,d6,m G J,d M S,c A E]), ([N D E G,N E M O,P R S T,P O Q T,P O R S,P J O Q,P J L R,P J L Q],[m G K,m G J,c9]),
  ([N E M O,P O Q T,P R S T,P O R S,P J L Q,P Q S T],[a1,a0,a6,a5,a3,a4,m G O,b2,b3,d0,d T K,a9,g T Q,d3,g O O,j0,g S K,c G J,m F S,i5,d7,m B F,m G G,i9,j6,g E L,l S D,b Q D,m G Q,f7,f B L,f J A,g A L,i8,o5,d4,j D S,e R O,d F J,l8]), ([P O Q T,P O R S,P R S T,P J L Q,P Q S T],[a1,a0,a5,a3,a2,a4,m G R,b2,d0,a9,c2,b E O,g2,f G K,g O O,d8,g R F,a E F,m G G,f0,j0,g S K,g M K,m B F,c S D,j6,l J T]),
  ([N J L R,N M O R,P E M O,P O S T,P J L O,P R S T,N O Q T],[a1,a0,c0,a6,a3,a2,a4,b2,b3,d0,b5,a9,e A D,e G D,a7,e K E,j6,b L M,g T J,m A Q,u0,m E T,g B L,g O S,j T G,g F T,g K T,v9,g8,f7,e B B,g9,c T T,d6,q1,i Q F,e1,e Q Q]), ([N E Q T,N D E O,P D J K,P R S T,P O R S,P G M O],[a1,a2,a4,j T J,j T A,i S E,m B R,e9]),
  ([P A B D,P B D E,P G O Q,N O Q T,P R S T,P I K M,P J K O,P G M O,N G O R,P O R S,P E O Q,N E G J],[a1,a0,a5,a2,a4,e Q L,b2,v0,c2,d3,f F K,l1,h D B,e8,c Q A,m I A,e Q Q,i Q O,i Q T,h M T,m D Q,e R Q,e9,i T G]), ([N E G J,P G M O,P R S T,P J K O,N G O R,P J L R,P G O Q,P I K M,N O Q T,P O R S,P E O Q,N D E G],[a1,a0,a6,a5,a3,a2,a4,m5,b2,c3,b3,b5,c2,m I B,d3,d6,f F K,f M T,w8,e1,a D R,h D E,j7,c R L,e3,i G A,f K E,l F E,l F F,e9,c R T,m D Q,g J J]),
  ([P G J L,N D E G,P E M O,N O Q T,P R S T,P Q R S,P O R S,P J L R,P G O Q],[a1,a0,a6,a5,a3,a2,a4,g2,b M L,c T L,b3,b5,b E O,a7,c2,b B Q,e K E,l J T,g R F,c7,g Q E,w8,j J J,f0,m I D,g L I,g M A,j M M,j O D,m D Q,d R R,e E O,e J E,f G T,z8,g B S,f I A,g B T,e9,h E L,a E M,a J T,a O I,i Q O,h I K,i G J,h E K,l F E,h I I,e3,i T G,h O S,e8,e1,h F K]), ([N D E G,P G O Q,P E M O,P Q R S,P R S T,P O R S,N O Q T,P J L R],[a1,a0,a5,a3,a2,a4,g2,m I E,b3,a9,b E O,a7,c2,b B Q,c S L,c9,g R F,c7,g Q E,f0,g M A,g L I,d R R,e E O,e J E,m D Q,e9,j M L,j O B,f G T,z8,g B S,f I A,a E M,a J T,a O I,i K M,h I K,i G J,c R J,l F E,h I I,e3,i T G,h O S,e8,e1,h F K]),
  ([P E M O,P J O Q,P R S T,P Q R S,P O R S,P O S T,N O Q T],[a1,a0,a6,a5,a3,a2,a4,g2,b2,b1,a9,b E O,c2,b B Q,c F O,c J G,h A B,g R F,c F S,e I O,f0,d7,m G T,i9,b Q D,m I F,a M T,f J B,g A D,a M S,d4,l J S,l J T,e R Q,e9,d B F,m D Q,g E F]), ([P K O Q,P A B D,P O R S,P R S T,P J L R,P D E G,P J K O],[a0,a5,a3,a2,a4,a9,c2,f7,g E F,l J E,g A D,i8,g A G,e R K,m F G,d B F,l J T]),
  ([P A B D,P G O Q,P R S T,P O R S,P J K O,N E M O,N O Q T,P J L R,P D E G],[a1,a0,a6,a5,a3,a4,d T L,m I I,b2,c3,b3,a9,f7,v1,g A D,i5,m D Q,d3,i8,o0,e9,j E I,l J S,d F J,e B S,f I L,g F M,h G Q,i L D,x7,l8,x4,e R O,e R Q,l S O,i T E]), ([P J K O,P D E G,P R S T,P O R S,N O Q T,P Q R S,N E M O,P J L R,P J O Q],[a1,a0,a6,a5,a3,a4,d T L,c E D,b2,h2,d0,a L J,a9,g A D,d3,i9,b Q D,m I J,d4,a F O,f I R,f J A,f J B,l J E,l S O,d T I,e F G,i5,m D Q,j J Q,j K A,e9,b I T,j J T,l J S,l K F,d J K,d K R,f T F,f I M,y9,a T A,h S E,h S S,i B G,l F G,c Q Q,h K S,y8,h B E,d K L,j J R,h J D,j J S,d O O,e B S,h S B,i K Q,e1]),
  ([P D E G,P J L R,P R S T,N O Q T,P Q R S,N E M O,P O R S,P J O Q],[a1,a0,a6,a3,a2,a4,m G K,m I K,b3,b1,a9,a7,f7,m4,f0,h A B,i8,c1,g T K,m E O,b Q M,f T R,g E E,l R T,m G M,f B L,f J A,d G I,o5,d4,z0,e R O,a K K,l8]), ([N J K O,N D E G,P Q S T,P O R S,P R S T,N E G J],[a1,a0,a6,a5,a3,a2,a4,c9,d J S,d J T,e B L,f0,b2,b1,b5,a7,g T G,g T K,m E O,h A B,c1,c E I,d K F,e I O,g F T,c D R,f F G,f M Q,l A J,c F M,v6,o3,m F G,g J I,g O D,t1,q6,h D A,g Q B,f2,g8,v5,e0])
]
private def rsF2 : List (List Lit × List Cid) := [
  ([P K O Q,N G M O,N E G J,N E M O,P J K O,N D F I,P A D E,P M Q T,P E J K],[a0,a6,a3,a4,j J D,q5,b5,f D D,l J E,i I T,f F Q,f O D,g G K,e8,l A O,l1,e3,e1,j7]), ([P M O R,P G O Q,P R S T,N E M O,P O R S,N D E G,P E O Q,P Q R S,N O Q T,P J K O],[a1,a0,a6,a5,a3,g T M,m F G,m G K,b2,b3,b5,a9,a M J,c Q L,m5,d3,d6,d K R,j1,m I O,i5,m D Q,l A L,e9,g G K,l K F,f I M,y9,f5,h J F,j G S,m G I,l S O,d K J,l F B,l F E,h J K,i B O,d Q T,e3,i I R,j7,e1,t9,l1,j S Q,e8,i S E]),
  ([P G M O,N E M O],[a4,b B R,b B S]), ([N K O Q,P J K O,P R S T,N E M O,P O R S,P Q R S,N O Q T,P J O Q,N O Q S],[a1,a0,a5,a3,m I R,m G K,m D Q,c E D,a9,e9,i9,c D G,l J S,l K O,g T I,m I K,a M J,m I Q,d L B,b E M]),
  ([N D E G,P G M Q,N E M O,P R S T,P O R S,P G O Q,P Q R S,N O Q T,P J K O],[a1,a0,a6,a3,a4,m I R,m G K,b3,d0,b5,t3,m5,d J T,d6,b D A,b D O,b M S,m I Q,j E E,d L F,e B B,l K A,e Q G,g9,e1,q1]), ([P J K O,N E M O,P O R S,N O Q T,P Q R S,P R S T,P J O Q,N O Q S],[a1,a0,a6,a3,a4,m I R,c E D,m F M,m I S,b2,b3,d0,a9,j0,l J E,l J J,b O S,g Q B,m I T,f B I,g A G,m I K,o5,m F G,j6,e J E,m B A,g I F,c D L]),
  ([P J O Q,P O R S,P R S T,P Q R S,P Q S T,P O S T],[a1,a0,a5,a3,a2,a4,m F R,b2,b1,e5,a9,a7,h A B,h A D,c7,e I O,e I S,b B B,c1,m G S,b E G,m I G,m G K,m J A,f0,m I M,g T K,m A R,m E O,m I L,b Q M,c J L,f T R,m G M,d S K,g R E,c S G,e F L,c F M,g8,m F G,f F Q]), ([P D E G,P J K R,P O R S,P R S T,P E J O,P I J O],[a1,a0,a6,a5,a3,a2,a4,b3,a9,c2,f7,l K O,g A D,l J S,f I L,g B K,z9,o5,f B L,f B M,h G O,l S O,d K R,j J T]),
  ([P O R S,P O S T,P Q R S,P Q S T,P R S T],[a1,a0,c0,a5,a3,m J B,b2,c3,e5,a9,d T G,l0,h A D,b L M,b T K,t2,e I S,g R R,c E O,m G S,c G J,m E T,d7,j6,c E E,m D Q,e9,l K O,m J D,i I A,m I F,b D Q,b B R,b D O,l J S,m I Q]), ([P B D F,N B M Q,P J K R,N G Q R,P D F G,P F J O],[a0,a5,a2,i B A,c2,l F L,a L D,e3,h S I]),
  ([P M Q R,P D E M,P Q R S,P R S T,P B D E,P J K R,P D J O,N D F I,N G Q R,P F J O,P I J O],[a1,a0,a6,a5,a3,a2,g B M,f I M,y9,c3,b5,a9,c2,l K O,a F E,j G S,i J B,m J F,e1,t9,h G M,h I Q,j S R,e8,i S F]), ([N J O Q,P F G M,P G O R,N D F I,P Q R S,P R S T,P B D E,P J K R,P E J K,N E M O,N D E G],[a1,a0,a6,a5,a3,c T L,c3,d R S,e E S,l0,j L E,b5,a9,h G J,i I A,i I Q,b D M,g Q F,m J G,j L B,l K F,a E Q,e Q G,f I A,e1,j M R,q1,i J B]),
  ([N M Q R,P B D F,P R S T,P G O R,P I K O,N E M O,N E G J,N E F I,P F G M,P Q R S,P J K R,P E J K],[a1,a0,a6,a3,a4,j L D,b2,c3,q5,o5,b5,d3,l K F,q1,f L R,c M I,z2,m6,x4,i I R,i J D,a O L,j M R,f D I]), ([N D F G,N A M Q,P J K O,N E M O,N F G O,P I K O,N G Q R,N D G J],[a1,a0,a6,i J D,d M K,a O R,b2,c3,t7,e3,d3,h J G,j E K,c R L,h B S]),
  ([P B D F,P I K O,N D E G,N K R S,P J K O,N E M O,P Q R S,P R S T,P O S T,P F K O,P J K Q,P G O R],[a1,a0,a6,a5,a3,m I R,e9,b2,b3,d0,a F I,b S T,d T K,b5,a9,d3,j0,j E M,a M J,d6,a M I,d K R,j1,j E I,l A L,m J J,f I M,y9,f5,a L D,i B T,j G S,h S J,m G I,l S E,l S Q,d K K,m J K,i B A,m J F,l F Q,d O M,c R F,j7,h A T,h I S]), ([N K O Q,N O Q T,P Q R S,P R S T,P O S T,N D E G,N E M O,P J K O,N O R S],[a1,a0,a5,a3,c G Q,e F I,e K M,m D Q,b2,b3,e G R,a9,c G O,e9,d3,m D O,j E M,e I K,l K O,e J D,m5,c9,d6,l M R,m J L,a G O,e1,x4,i I B,i I R,e Q G,t9,j L B,j S R,f I M,h I Q,h J K,i S F,l1,e8])
]
private def rsF3 : List (List Lit × List Cid) := [
  ([P K O Q,P J K R,P R S T,N E M O,P Q R S,N O R S,P E J K,N D F I,P B D E,P J K O],[a1,a0,a6,a3,a4,m I R,j G E,j J D,b2,c3,e G R,b5,a9,g Q F,f5,d3,j0,g L I,l J E,l L M,j1,b M S,e K O,g G A,g I O,l A L,f L R,c M I,z2,m6,x4,i I R,e Q G,e1,q1,m J J,g9,l M S]), ([P J K O,N E M O,P R S T,P Q R S,N D E G,N O R S,P O S T],[a1,a0,a6,a5,a3,m I R,b2,b3,b5,a9,d3,j0,g S M,j E M,c G S,a M J,m5,d6,e9,d K R,j1,l K O,m J O,i5,m J M,l A L,g G R,e B I,m G I,m J I,l S D]),
  ([N D F G,N A E F,P J K R,P F M Q,N B E F,P O S T,P R S T,N O R S,P K M Q,P K O S,N G M R,N D G J],[a1,a0,a3,a2,d M I,a O R,c3,b1,c R R,d A I,m8,a7,e3,a F F,c1,g J E,g F Q,h K F,g9,d M D,d M F,l L J,l S I,b R O,j3,j S S,g G T,i J E,j8,e Q Q,x9,i Q S,e8]), ([P G M Q,P G J L,N O R S,P O S T,P K O S,P E J K,P F G M,P B D E,N D F I,P J K R,P R S T,N D G J,P Q R S],[a1,a0,a6,a3,a2,b I K,b M L,b2,b1,b G L,b5,a7,b I J,e2,f E J,f L R,g G K,c1,l L L,m D B,m D G,g F Q,g G M,m J R,f D O,q1,i Q F,o8,e1,e Q Q,j S S,j T D,l S I,m E I,v5,u6,j3,l L G]),
  ([N G M T,P F I L,N O R S,P G J L,N F G K,P O S T,P Q R S,P R S T,P K O S],[a1,a0,a2,l S Q,l S I,b M L,b2,b1,a7,v5,l R T,j3,m E I,l L Q,u6]), ([N B D F,P D G M,P J K Q,N B G J,P B D E,N E M Q,P F G M,N O R S,P G J L,N F G K,P O S T,P Q R S,P R S T,P K O S,N D F I],[a0,a6,e1,q3,b0,m J T,e R O,j S B,l5,t9,e8,h8]),
  ([P D F G,N E G J,N B M Q,P G K Q,N D E G,P O S T,N O R S,P Q R S,P R S T,P K O S,P F G M,P J K Q,N E M Q],[a1,a0,a L I,m5,d J Q,c9,d J T,a Q E,b3,j G O,j G R,g S M,i D O,a Q D,d6,t2,m K A,e J Q,f K D,i B A,l K I,l S E,l S I,l S Q,m J T,f I M,d K F,l F O,o8,h J I,d O M,h D D]), ([N E G J,P F G M,P J K R,N O R S,P K O S,P O S T,N D E G,P Q R S,P R S T,P G O Q,P E J K],[a1,a0,a6,a5,a3,a M J,m5,d J Q,c9,d K A,c3,b3,b1,b5,a M I,g T I,d6,c E L,m J S,w6,l K F,y9,f5,j G O,j G S,m K B,a O R,g9,d M D,e3,f6,l S I,q2,e0,f E L,f L T,j S B,i J E,h K F,j8,t9,x9,h8,e8]),
  ([P F G M,P E J K,P Q R S,P R S T,P K O S,P O S T,N O R S,N D E G,P G O Q,P J K R],[a1,a0,a6,a3,a2,q8,m K D,b5,a9,a7,c I B,j4,w0,m D B,l7,g G K,f5,l K F]), ([P E G J,P B D F,N E M O,N O R S,P Q R S,P R S T,P K O S,P O S T,P D F G,P E M Q,P J K R],[a1,a0,a3,a2,a4,f5,a9,a7,b B T,j O B,c7,j4,g Q F,x8,m D B,a K A,h T Q,g M E,l F L,e E R,e3,h O S]),
  ([N F I L,N A B D,P K O S,P O S T,N F G M,P J K R,P G M Q,P M R T,N E G J,P E J K,N D F I],[a1,a0,a2,a4,a Q K,o8,c3,a7,a Q J,j8,m6,z2,f O D,f O F,m D B,l E O,f O Q,e3,h A T]), ([P L O R,P B D F,P J K R,N F G M,N E G J,P R S T,N D E G,N G Q R,N M Q R],[a1,a0,a2,a4,d J Q,c9,d J S,b2,b1,a7,l L Q,l L S,h1,c1,l L L,u6,g5,q7,f M L,g Q D,j7,l E O,e3]),
  ([P B D F,P E M Q,P J K R,P O S T,N F G M,P E J K,N O R S,P R S T,N D E G,N E M O,P Q R S,P G M T],[a1,a0,a3,a2,a4,m I R,f5,m J Q,b3,a9,a7,b B T,v3,e B E,t4,g Q F,m K F,l L L,c Q L,d6,m K I,m D G,j3,h9,m K G,a A L,e R B,z2,l F L,j7,e3]), ([N E G J,N G Q R,P O S T,N D E G,P E J K,N M Q R,N O R S,N G M O,N F G M,N B D F],[a1,a0,a2,a4,c Q L,m5,c9,d J S,e B E,b2,b3,b1,a7,d6,c1,e1,q3,a A L,h9,z2,j3,l L Q,l L S,h1,u6,d E B,m E I,f F D,j S T,l1,e Q Q,e8,i Q S]),
  ([P E M Q,P G M T,N O R S,P Q R S,P R S T,P O S T,P J K R,N D E G,P E J K,N E M O,N F G M],[a1,a0,a3,a2,a4,f5,m I R,m J Q,m K J,b3,b1,a9,a7,b B T,t4,c7,g Q F,c1,m K K,b I A,b A L,j4,j O B,g O G,h1,m D B,g B T,j3,g M E,a O L,v5,z7,q3,i G J]), ([N F I L,P G M T,P D F J,N E G J,N B E J,N D F I],[a4,o8,q3,h A T,j7,e T A])
]
private def rsF4 : List (List Lit × List Cid) := [
  ([P G M T,N F G M,N D E G,P E J K,P Q R S,P R S T,P J K R,N O R S,P O S T,N E M O],[a1,a0,a5,a3,a4,q8,m I R,m K L,b3,b1,a9,b D L,c I B,j L D,b D K,c I E,w0,f I M,y9,u9,l J O,l7,i B T,l B S,m5,d6,e3,m K M,h9,e0,f6,g5,h J I,i B M,j7,e1,t9,l1,h8,e8]), ([N E G J,P D F J,P R S T,P G K R,P G K Q,P Q R S,N O R S,N G M T,N F G K,P O S T,P K O S,N D E G],[a1,a0,l S I,c9,b3,d K F,m J T,d6,o8,q3,h D D,j7,h G R,i E L,f B F]),
  ([P E J K,P J K R,P Q R S,P R S T,P O S T,N O R S,N D E G,N E M O,P G O Q],[a1,a0,a3,a2,q8,m J Q,a9,a7,c I B,t4,b O F,c7,c I E,w0,m K E,b O E,c1,l J O,m K O,b I A,l S Q,l L L,m D G,b S S,l E O,e3,m K Q,j4,l7,m D B,f5,b S Q,e B E]), ([N E J K,N D E G],[a0,a3,d K R,a9,a M G,b A O,i F J]),
  ([P D F J,P G K Q,P Q R S,P R S T,P A D F,N D E G,N G M T,P O S T,N O R S,P E F I,P I L S,P B D F,N E G J],[a1,a0,c0,a5,a2,a4,c L I,h3,l S Q,c K I,a M J,d J Q,c9,d J S,d J T,h D D,j7,b3,a7,c2,j9,d K K,b L O,l S E,a E F,c1,f D S,f F K,f G B,l M Q,d L A,l M D,l Q O,f G M,z9,m J Q,m K R,e J Q,e D T,e E E,l S I,c G F,d K F,e S Q,h F A,h A T,f B E,i E I]), ([N G M T,P I L S,P O S T,N E G J,P A D F,P Q R S,P R S T,N O R S,P E F J,N D E G,P E F I,P B D F,P I L R],[a1,a0,c0,a5,a2,a4,l S Q,a S L,d J Q,c9,b2,c3,a7,c2,d K K,o1,b L O,d3,l R T,z3,d7,l J L,m K T,e3,g J E,q2,f5,l K D,b S Q,m D B,m D E,t4,e9,g J J,j O A,l F L,l G L,i5,f I A,a E I,h I F,h I G,h D E,d M J,c R L,w8,i J J,l M D,g K K]),
  ([P J K R,P F J K,P B D F,N E G J,N D I L,P Q R S,P R S T,P E F J,N F Q R],[a1,a0,b K O,j O A,c3,b L A,f I A,x8,c E L,j F S,a E I,a J K,m6,j8,l1,h I A,e8,i S Q]), ([P F J K,N D I L,P B D F,N E G J,P R S T,P Q R S,P E F J,N F Q R,P G J L,P J L R],[a1,a0,c0,a2,a4,a S L,m L B,g T D,c3,b L O,a7,e9,y7,g J E,g J G,g J I,m D E,c G F,z3,g Q D,d7,q2,f5,l K D,f F Q,f O D,g G K,m6,d M I,j8,y5]),
  ([N F I L,N E G J,P R S T,P O S T,N D E G,N O R S,P Q R S],[a1,a0,c0,a6,a5,a2,a4,a M J,c9,d K A,h3,b2,h2,b3,g7,a7,c2,a M I,b L O,g T I,b J I,d6,n2,d L B,a Q K,o8,q3,d M S,d M T,b A A,a Q J,a Q S,g S B,m L A,g K S,d R Q,m L D,e3,a O R,h D D,m K M,f D Q,a E F,f F K,f O Q,f O T,e B D,z3,f G M,e E A,m J Q,i B T,e D T,y9,m D B,e B E,f F Q]), ([N F G M,P A E G,P O S T,N D E G,P G J L,P B E G,P Q R S,P R S T,N O R S,P F I L],[a1,a0,a5,a2,a4,h3,b M L,b2,b1,a7,c2,a E F,c7,f F K,c1,b I G,e B D,h9,e B G,f G M,j3,m J Q,m K R,t4,c D R,m D G,f F R,l L G,l L J,u6,g5,m E I,f F G]),
  ([P A E G,P B D F,P R S T,P G J L,N D E G,N O R S,P O S T,P F I L,N F G K,P Q R S,P D F G,P B E G],[a1,a0,a5,a2,a4,m L F,b M L,b2,d0,a7,c2,a E F,q1,f K D,l R T,m J T,u0,t4,j6,m J Q,l K G,q9,f G O]), ([N K O S,P B D F,P D F G,P G J L,N G M O,P Q R S,P R S T,P B E M,P O S T,N D E G,N O R S],[a1,a0,a5,c G S,t4,b M L,e G I,e9,m J Q,q9,f Q Q,n1,e B D,l K F,q1]),
  ([P B D F,N F J K,N D E G,P Q R S,P R S T,N O R S,P O S T,N E G J],[a0,a5,a3,a2,a4,h3,c9,m L E,b K D,e3,e D K,b G D,e D Q,c2,a O T,j7,e A L,z1,f M T,m L G,m L I,g Q R,m J T,l A S,f K D,j3,e B D,f Q Q,m K O,c D R,m D G,f O F,l L G,l L J,e E G,c S G,m E I,f M Q]), ([N E M O,N F J K,P R S T,N E G J,P O S T,N D E G,N O R S,P Q R S],[a1,a0,a5,a3,a2,a4,c Q L,m5,c9,h3,m J Q,m L E,m L J,b K D,b3,e D K,e D L,b G D,e D Q,b K I,e D T,l A S,d6,h A D,e A L,b G M,m B Q,m J T,j3,e1,e E J,e B G,c J M,b D L,a A L,m K R,g Q M,b D K,e T A,e E E,t9,c G F,g Q D,l L G,l L J,e E G,d E B,m E I,f F G,j S T,l1,e Q Q,e8,x6,i Q S,i M B,h1,f5]),
  ([N J K O,N B D F,N D E G,N E G J,N O R S,P O S T,N G Q R,N M Q R,P D F G,P E K O],[a1,a2,a4,h3,m5,d J T,t2,e B L,t4,a7,e J Q,d6,j T E,m B Q,l K I,e1,c J M,e Q Q,g Q M,i Q F,c F Q,m K K,g O S]), ([P G M O,P A B D,N G Q R,P J K R,P Q R S,P R S T,N E G J,P M O R,P O S T],[a1,a0,a5,a4,v0,c J I,m4,f F L,g O S,j O F,l L R,l1,f I A,g B T,e J F,e8,i Q O,i T K,h M S,h I B])
]
private def rsF5 : List (List Lit × List Cid) := [
  ([N F J K,N E G J,P Q R S,P O S T,N D E G,P R S T,N O R S],[a1,a0,a5,a3,a2,a4,m5,d J Q,c9,h3,m L E,m L J,m L K,b K D,b3,e D O,c2,e M M,d A I,b E O,b K B,d6,q9,b J M,e1,b B T,f5,g Q F,m L L,g Q R,l L M,c G S,e K O,e E E,l K F,m L M,l A L,i Q F,e Q Q,j T F,j T G,m D R,l M E,e E M]), ([N B D F,P F G M,P G J L,P R S T,P M O R,P E M O,N K O R,P B D E,P Q R S,P G M Q,N D F I],[a1,a0,a6,a3,b F D,e1,b2,e G R,d A I,b5,i Q F,e Q M,e Q Q,j M Q,j T F,j T I,m D R,l M K,e J D]),
  ([P F M O,N G M O,P G J L,N K O R,P O S T,P M O R],[a1,a0,a6,a3,a4,b2,e G R,b5,o1,g K J,g K K,m D R,l M E,e J D]), ([P A B D,N F M O,N E G J,P I K O,P G O Q,P E G O,P B D F,P F M Q,P A D E],[a1,a0,e R E,a A L,b2,c3,i J J,e T B,d3,m6,x4]),
  ([P D I K,N D F G,N O R S,P G K R,P Q R S,P R S T,P G M Q,P B D G,P I K O,N G M O],[a1,a0,a6,a3,i J D,i K E,e G R,b5,h T T,x8,j M O,j M R,g9,l M S]), ([P F G M,P J L R,N E G J,P R S T,P Q R S,P G J L,P F J K,N O R S,P G K R,P G M Q,N D G J,P G O Q,P F M Q,P A D E,N K O R,P O S T,P E M O,P B D E,N D F I],[a1,a0,c0,a6,a5,a3,a2,a4,b I K,c I A,e K O,b2,c3,a R F,b5,c2,e M M,b B Q,c G S,d3,a T E,f L R,w8,m L Q,e9,g K S,m L R,q1,m L S,c L T,m L T,a R T,c M B,m L B,h K F]),
  ([P J K O,N E G J,P R S T,P Q R S,P O S T,N O R S,N D E G],[a1,a0,a6,a5,a3,a2,a4,a M J,c Q L,m5,d J Q,c9,d K B,m J Q,m L O,b2,c D B,c3,b3,b5,c D J,c2,e M M,a M I,g S M,b J E,g T A,d6,o1,b K F,q9,c G S,c I S,b A B,b B T,f5,e9,j6,g K S,g Q F,b O E,l G L,l K F,l K O,l G S,l G T,l F L,e K O,m M A,l A L,g O S,j O F,m L M,e J F,x8,e1,i F T,h T Q]), ([P G M Q,P D F G,P J O R,P R S T,P B D F,P L O R,N F G M,N D E G,N E G J,P E F K,P F J K,P Q R S],[a1,a0,a6,a2,a4,d J S,g T O,b1,a7,t3,h1,c1,g Q F,g J E,b I A,l L S,m K I,d J E,g5,e9,l E J,g O L]),
  ([P D F G,P B D F,P R S T,N D E G,N E G J,P Q R S,N O R S,P O S T],[a1,a0,a6,a5,a2,a4,h3,c9,d J S,m L E,m L J,m M B,b2,b1,e5,a7,t2,t4,h A D,c1,f K K,e J Q,m B Q,e I S,f J R,c J M,m J T,g Q M,f K D,c F Q,g O S,h9,l A R,e0,j3,y8,m M D,l B T,g8,d O I]), ([N F G K,N F G O,N D F G,N A B D,P F J K,N E M Q,N O R S,N G M R,P Q R S,P R S T,P G J L,P F I L,P O S T,P K O S],[a1,a0,a6,g9,d M E,d M I,m J T,c3,b1,b0,g T L,l L J,f L T,d7,j3,q2,i J E,h K F,j8]),
  ([N E M Q,N D F G,P J O R,P Q R S,P R S T,P G J O,N A B D,P F J K,N O R S,N G M R,P G J L,P F I L,P O S T,P K O S,P G O Q],[a1,a6,a3,a2,b5,m8,a7,j G S,c1,m M F,g F T,j G O,z3,l J Q]), ([N A B D,N E G J,P O S T,P Q R S,P R S T,N D E G,N O R S],[a1,a0,a6,a5,a3,a2,a4,c9,d J S,d J T,d K A,h3,m L E,m L O,m M B,c3,b3,b1,b5,a7,t2,t4,d6,c1,l0,e J Q,m B Q,e1,b Q D,c J M,m M E,g Q M,c F Q,g O S,v3,m K D,c D R,m D G,g G M,m M G,f5,l K I,f L R,g G K,m D B,g F Q,g J E,g9,d M F,h K F,l L J,b R O,j8,j3,g G T,i J E]),
  ([P G M Q,N A E F,P A B D,N D E Q,P F J K,N E G J,P R S T,P Q R S,P B D F,N D I L,P G J L,P J L R,P K O S,P O S T,N F M R,P F G M],[a1,a0,a3,a2,g T O,c R R,a7,b L J,g G K,m L D,m D B,x9,i Q S,e8]), ([N F G K,N F M R,P F J K,P Q R S,P R S T,P J O R,P G J O,N E G J,P G J L,P K O S,P O S T,P A B D,N D F G,N O R S,P B D E,N G M R,P F I L],[a1,a0,c0,a6,c Q T,d A J,g9,d M E,d M F,d M I,m J T,b1,d0,b L O,b0,a A S,g T L,b R O,b I S,l L J,g T J,f E L,j S S,f A G,d7,g G T,b I R,t5,j3,e Q Q,e R G,h R J,i J E,d I E,m M J,l K D,b L K,f5,i M O,q2,e8,x9]),
  ([N D F G,N E G J,P R S T,P O S T,P Q R S,N O R S,N D E G],[a1,a6,a5,a3,a2,a4,m5,c9,d J S,d J T,d K A,h3,m L E,m L O,m M B,m M I,b5,a7,t2,t4,o1,c1,l0,e J Q,m B Q,b Q D,c J M,g Q M,c F Q,g O S,v3,m K D,c D R,e9,m D G,c G F,g G M,g K Q,m M K,g F Q,g F T,m D B,z3,g G K,l J Q,l K I,j G O,f5]), ([P F G K,N D M Q,P J O R,P Q R S,P R S T,P D F G,P G J O],[a1,a3,a2,i R I,b G F,a7,l J Q,c7,z3,c1,g D F])
]
private def rsF6 : List (List Lit × List Cid) := [
  ([P M Q R,P F G M,P F J K,P Q R S,P R S T,P B D E,P A B D,N B D F,N B G J,N O R S,P G J L,P O S T,P K O S,N D F I,P F I L,P J O R,P D F G,P G J O],[a1,a0,a6,a3,a2,g F O,f5,a Q E,b2,e5,b5,a7,m M M,a Q D,h A D,m J T,m K A,e I S,f D Q,j S B,d7,t9,g T L,i G M,l B K,c R D]), ([P F G M,P G J L,N O R S,P F I L,P O S T,P Q R S,P R S T,P K O S,P D F G,P B D E,P A B D,P J O R,P G J O,P F J K,N B D F,N B G J,N D F I],[a1,a6,a3,a2,m M O,b G L,b5,a7,l K I,c1,g D J,i Q F,m D B,e Q Q,g D B,j S S,m J T]),
  ([N E G J,N D E G,P R S T,P O S T,P Q R S,N O R S],[a1,a0,a2,a4,c Q L,m5,c9,d J T,h3,m L E,m L O,m M B,m M I,m M L,b2,b3,e5,a7,t2,t4,a A L,m M E,d6,h A D,b K F,e J Q,m B Q,e T D,e I S,b K E,c J M,a J B,g Q M,m M Q,c F Q,b G T,g O S,m J T,b D L,b D K,t9,i G M,d A O,l B T,t3,u9,g Q F,m K K]), ([P F G Q,N D E Q,P I K M,P I L O,N F G M,N A E Q,N D F J,P D F G,N B E Q],[a1,a0,a5,a2,a Q G,h I F,h T Q,b2,v0,b3,c2,a Q F,c R D,c L Q,d3,h B L,b J G,h I B,c Q A,h9,h M T,i Q O]),
  ([P G J L,P F J K,N O R S,P D F G,P E G J,P R S T,P Q R S,P O S T],[a1,a0,a5,a3,a2,b2,b3,b1,e5,d0,a S M,a7,h A D,g J E,g J I,e I S,m E I,u0,z3,j G A,j I O,u6,j6,d7,g Q F,f5,b O K,g L Q,b O R,j O D,e K G,l K G,g M M,e0,g M S,f I A,x8,g B T,h I L,i Q F,i Q I,c T G,m M S,l F I,l F L,l F O,c A O,m1,e9,e J Q,t6,c G S,b T K,c B E]), ([P I J O,N F G M,N G Q R,P I K M,P I L O,P F J K,P D F G,P J K Q,P Q R S,P R S T,N O R S,P O S T],[a1,a2,a4,b J E,b T K,e M M,g R M,l A L,c G S,j O F,e9,f I A,x8,g B T,l F L,i Q I,m M S]),
  ([N D F J,P I J M,P E M Q,P M Q T,N B E G,P D F G,N A E G,N F J O,P I L O],[a1,a0,c R E,d A Q,i J F,c3,h A G,y5,e T L,j8,h Q D]), ([N F G Q,P J O R,N F J L,N D E G,P B F G,P J K Q,P D F G,P I L O,N M Q R,P E G J,P R S T,N G Q R,P F J K],[a1,a0,a6,a3,a2,h3,l F O,b K L,l F L,b3,o3,a9,a7,b A L,b K J,c E J,e9,q2,f E S,f M J,b K F,g J E,b I D,g O L,m D E,b R M,g J S,v5,z7,m O B,i G M,i R J,f D D,f J L,h A I,d4,f2,e S F,h O J]),
  ([P D F J,P D M Q,P F J K,N F J L,P B F G,P F G Q,P G M Q,P R S T,P E G J,P Q R S],[a1,a0,a6,a3,a2,a4,o3,a9,a7,t3,u3,w9,i G M,b D A,a O J,g B T,j O A,e9,m D E,f D D,f J L,h A I,d4,c O L,e S F,h O L]), ([N F G M,P F J K,P Q R S,P D F G,P R S T,N D E G,N O R S,P O S T],[a1,a0,a3,a2,a L I,m M R,b1,a9,a7,a S K,m M T,j4,v9,b G J,d E R,z3,b G I,d7,j F S,q2,l B S,g Q F,f5,e K G,h1,j3,m O A,e J Q,m O D,a Q G,b I I,a R D,m O E,c R D,f D R,h I F,f I A,j O A,e9,m D E,b S O,b S Q]),
  ([N D F J,P F G M,P R S T,P E M Q,N M Q R,N B E G,P D F G,N K M Q,N F J L],[a1,a0,a3,c R D,d A O,a9,f D O,h A G,h O R,l K F,e T L,e9,m D E]), ([P F J K,P D F G,P R S T,P Q R S,N D E G,N O R S,P O S T],[a1,a0,a6,a3,a2,a L I,m M R,m O F,a9,a7,a S K,m M T,y3,j4,v9,b G J,d E R,z3,b G I,d7,q2,f5,m O G,i G M,i Q I,i R J,g B T,j O A,e9,m D E,f D D,f J L,h A I,d4,c O L,e S F,h O L]),
  ([P A B D,P I J M,N F I L,P M Q T,N D E G,P B F G,P E M Q,N A E G,P D F G],[a1,a0,y5,b3,q3,i G J,a O L,f D D,a O K,h A I,e S F,f2,h O J]), ([P K R S,P D F G,P E M Q,N D E G,N M Q R,N F J K,P E G J,P O S T,P R S T,N O R S],[a1,a0,a6,a3,a2,h3,c G S,t1,e3,b3,e D K,b G D,a9,e D Q,b A L,a K G,c7,o4,y3,j4,g O G,h1,m D B,j3,g M E,v5,e E R,z7,m O J,d4,f J L,i G J,e1,o8,h O S,h A G,e T L]),
  ([N J M Q,N A B D,N D E M,P D F J,N B E M,N M Q R],[a1,a0,e E R,z7,b3,h O S,i G J,e1]), ([N A B D,N B E J,P F L O,P E G J,P O S T,P D F J,N D E Q,N D E M,N B E M,N M Q R,P G M Q,N B E Q,N D G J],[a1,a0,a5,a2,a4,m O L,a O R,d2,b2,d Q D,b3,a7,c2,i Q J,i Q F,h T T,d3,c7,j4,i G M,g M A,g M E,e E Q,m D B,g O S,e D T,i K B,g L I,c L R,i5,h K O,l A L,j1])
]
private def rsF7 : List (List Lit × List Cid) := [
  ([N K O Q,P B F J,N D E Q,N J M O,N F G M,N D G J,N A E Q,P A B D,N G Q R,P J K R,N A E M,P D F K],[a1,a0,a5,b2,b3,e F G,i5,e M D,d3,i K J,h F K,e8,i T K,h I B,l8,d F J,l A L,l A T,i Q O,h M R]), ([P D F G,N D E G,P O S T,P Q R S,P R S T,N O R S],[a1,a0,a5,a3,a2,h3,m M R,m O I,b1,a9,a7,c2,b A L,b G D,b K D,c T D,t1,e3,c7,o4,j4,v9,b K B,a E R,a K G,g M A,z3,e A O,e E A,b B L,b E J,l7,g Q F,f5,h1,m O K,e F M,j3,e E E,j O B,l K F,f I A,x8,g B T,a E Q,h I J,a J R,a K A,a O L,i Q M,m O M,y5,d A S,m O O,g L I,e D T,l A S,m D B,g M E,m O J,z7]),
  ([P A B D,N F Q R,N K M Q,P R S T,N A E Q,P G M Q,N D F G,P I K M,N A E J],[a1,a0,a6,a3,b2,c3,d A I,b5,d3,h D I,h I A,x4,i G A,g G K,h I J,m D E,h D G,e9,e8,i S Q]), ([P G M O,N D F G,N J M O,P O S T],[a1,a0,a6,a5,a3,a4,c3,e M D,b5,g O S,w8,e J F,i F T]),
  ([N D E G,P O S T,P R S T,P Q R S,N O R S],[a1,a0,c0,a6,a5,a3,a2,m M R,m O Q,b2,c3,b1,e5,d0,b5,a9,a7,c2,d L R,m8,d M A,i F F,h A D,j4,v9,g M A,b B G,e I S,m E I,u0,m O S,a T B,b B F,j I O,u6,j6,v3,g K S,f5,g L Q,j O D,e K G,l K G,e0,f I A,x8,a E L,i A I,m O R,x2,c L T,j8,h T T,i K F]), ([N K O S,P B D F,P Q R S,P R S T,N O R S,N G M Q,N G Q R,N F K R],[a1,a0,a5,a3,a2,c G S,t4,a9,c2,d O O,e9,l J E,l K F,e F G,y9,h S J,a L D]),
  ([P B G J,N F J K,N E G K,N G M T,P O S T,N O R S,N G M Q,P Q R S,P R S T,P B E G],[a1,a0,a6,a3,a2,b K D,b3,e D K,a9,e D Q,b G G,a K R,f A O,f S K,a B M,m E I,z3,e A S,d S O,e E A,b O A,i D O,b Q A,y9,z7,l K F,l K L,e E E,e F M,j3,c G S,f S L,f S S,l A S,j D K,g7,c M K,f M E]), ([P E F I,N E M Q,P O S T,N D F I,N K Q T,N E G K,N G K O],[a1,a0,j D J,b2,d O B,d3,m A B,j1,j I A]),
  ([P K O S,N B G J,P R S T,P B D E,P Q R S,N O R S,N F G K,P O S T,N D F I],[a1,a0,j2,a6,a2,a4,m O T,d G O,b1,e A L,a7,f7,f I R,f J A,b Q K,f I O,l J D,l R T,l S I,l S Q,f I Q,m D B,m E I,z3,f J L,d S R,d7,l S A,m Q D,o5,g7,h E Q,v5,m J T,j3,h L Q,l K L,d L E,f B A,j K L,i A S]), ([N F J K,P B D F,P R S T,P B D E,N O R S,P Q R S,P O S T],[a1,a0,a6,a3,a2,a4,m O T,b K D,b3,b G D,a9,a F O,f I R,f J A,b K B,e A L,a F L,l S Q,y8,f I O,m Q B,h K T,m Q E,c G S,m Q A,e E E,j K E,l K F,i A S,y9]),
  ([N K O S,P B D F,P R S T,P D F G,P Q R S,N G Q R,N G M Q,P F J K,N O R S],[a1,a0,a3,c G S,t4,a9,e9,b K G,l K F,m J F,y9]), ([P B D F,P B D E,P O S T,P R S T,P Q R S,N O R S],[a1,a0,a6,a3,a2,a4,m O T,m Q F,b2,b1,a9,a7,a L G,f7,f I R,f J A,c7,l J D,l R T,l S Q,c1,m E I,z3,m Q G,f J R,u6,d7,l S I,m D B,l A J,f J L,o3,q2]),
  ([P K O S,P D F L,N O R S,P D F I,P B D E,P O S T,P Q R S,P R S T],[a1,a0,a6,a3,a2,a4,m O T,h2,b3,b1,a9,a7,a F O,f7,f I R,f J A,i F B,c7,a F L,l J D,l R T,l S I,c1,m D B,m E I,z3,b Q M,f I O,f J L,d7,i9,q2,g T I,m Q B,h K S,a L K,z0,j G T,e D B,j D L,l T G,q0,e F M,a L R,j D K]), ([N A B D,N O R S,P R S T,P Q R S,P O S T],[a1,a0,a6,a5,a3,a2,a4,m O T,b2,h2,b3,d4,a9,a7,c2,f7,d3,a F O,f I R,f J A,h O E,m Q I,c7,f J I,a F L,l S Q,e1,c L R,c1,i F B,m Q J,f I O,c G S,t4,e9,j E K,l J E,l K F,m Q B,i5,f L J,y9,h K S,a S E,i A S,d K L,i L A,j K G,e B S]),
  ([N G M Q,N K R S,P R S T,P A B D,P Q R S,P E F I,P D E M,P J K Q,P J K O],[a1,a0,a5,a3,a2,a4,e9,b2,c3,b3,a9,c2,i8,d3,l J E,l K F,i5,f I M,g B M,g F O,h J M,q9,i R M,x7,j E I,x4,d F J,e B S,l8,e R O,h I R,l S Q,i T I]), ([N F I K,P J K R,P R S T,P Q R S,P G M Q,N B D G,N E G J],[a1,a0,a4,b2,q5,b3,d3,c S R,d F J,h D F,l8,h G T,j A R,f E G])
]
private def rsF8 : List (List Lit × List Cid) := [
  ([N K O S,N O R S,P R S T,P Q R S,P A B D,P D E G],[a1,a0,a6,a5,a3,a2,a4,c G S,t4,a9,c2,e M M,f7,v1,c I B,e9,f T K,g A D,i8,o0,c T Q,w0,m Q L,a R M,e R K,i Q E,g F J,m Q M,g B T,l L M,j O A,e K O,t1,j E I,l A L,a K G,j A O,h T M,e S K]), ([N G K O,N B F I,N B E F,P G M Q,N E G K,P E F I],[a4,d E D,j D J,z2,c O K,a B J]),
  ([P G M Q,N O R S,P O S T,P Q R S,P R S T],[a1,a0,a6,a3,a2,a4,m O T,m Q K,b3,b1,a9,a7,t3,f7,f B I,g A G,m Q O,c7,g A O,i8,o5,c Q G,c Q I,h A E,g S M,m D B,c1,l L L,e R K,a F G,g E A,g J E,f T M,m D G,l8,t1,g A J,m Q Q,b R Q,g E T,b R O,d B J,g A M,l L J,e F M,j3,j D O,j D T,g A T,f2,h B I]), ([P G K O,N O R S,P O S T,N G M R,P Q R S,P R S T],[a1,a0,a6,a5,a3,a4,c K I,c L I,m O T,m Q K,m Q R,b3,b1,a9,j9,f7,v1,m Q O,i8,o0,c T Q,c T R,b R Q,c G M,c I A,g E T,g S M,l M I,l S I,b R O,b R L,l K K,a R I,g B Q,e R O,f B L,g A M,g T L,g F O,d B J,l8,d7,f6,q2,e F L,e0,t1,j D O,j D T,i R E,f2,h B I]),
  ([N E G K,N B F I,P E F I,N K M Q,P O S T,P E F L,N G K O],[a1,a0,a3,a4,a I J,d E D,j D J,j D K,e I A,b1,a9,a I L,c O K,b Q M,a B J,z0,e T A,a K K,l R T,d G J,m E I]), ([P E G K,N G M Q,P J O R,P M Q T,P A B D,P Q R S,P R S T,P D E G],[a1,a0,a3,a2,b2,d0,a9,a7,c7,u3,c1,f T R,u0,z3,j6,d7,i9,w6,i R D,e S F,g F O,h O F,l K G,d D R]),
  ([P J K Q,P O S T,N F I L,P D G M,P A B D,P L O R,N I J Q,P B F I,P Q R S,P R S T,N D M Q],[a1,a0,a3,a2,b3,b1,a9,a7,i9,i R M,g T I,l8,l T G,e R O,e D B,l R T,m E I]), ([P O S T,P Q R S,P R S T,P Q R T,P Q S T],[a1,a0,c0,a6,a3,a2,a4,m J E,b3,b1,a9,a7,m O T,m Q K,m Q R,b L M,f7,v1,m Q O,l J D,i8,o0,c T R,g R S,m D B,b T K,c J T,e J Q,g A J,m R A,m Q S,b Q M,c S I,j D K,m Q T,z0,a E F,e F M,h1,f G O,g F O,j G T,m R B,d7,z3,g E E,l R T,l8,e R O]),
  ([P K Q R,P A B D,P B F I,N E G K,P Q R S,P R S T],[a1,a0,a3,a2,a4,g T L,z3,b3,a9,a7,d K G,g E E,l R T,f7,l8,i8,e R O]), ([N G K O,N G Q R,P A B D,P B F I,P B D G,P Q R S,P R S T,N K M Q,N L R S,N O R S,N E G K,P E F I,P E F L],[a1,a0,a3,a4,c S I,m R E,j D K,c3,b3,b1,a9,a E F,d S O,d7,e F M,b Q M,b O A,h1,z0,g T I,f G O,f I M,e D G,j G T,h I R,h J M,l T G,i T J,x7,d B S]),
  ([P B D G,N J K O,P A B D,P E F I,P E F L,N O R S,P B F I,P D E J,P Q R S,P R S T,N G M Q,P K O S,N E G K,P D G M],[a1,a0,a3,a2,e L S,m R E,a I B,e R O,h E M,n8,e B L,d0,a9,a7,d S O,d7,l S Q,l J D,l R T,b O A,u0,g T I,m R F,l K K,e S D,f B A,f I M,i R E,i D F,h I R,h J M,j B T,j D O,x7,e D G,e F M,i T J,l T G,d B S]), ([N G M Q,P E F L,N E G K,N O R S,P Q R S,P R S T,P B F I,P A B D,P E F I,P D E J,P K O S,P D G M,P K O Q],[a1,a0,a3,a2,m R E,b3,b1,a9,a7,d7,o6,l J E,l J D,t2,m R G,e J Q,l8,i R M,g F O,l K I,h1,j D G,e F M]),
  ([P D E G,P A B D,P Q R S,P B F I,P R S T,N E G K,N O R S,N O Q S],[a1,a0,a6,a3,a2,a4,m Q O,b3,a9,a7,f7,v1,c G M,o6,i8,o0,c T R,h J T,v6,m R I,e R K,f O D,h T K,l8,e S K,g E A,j A R,m D E,e9]), ([P A B D,N E G K,P R S T,P B F I,P Q R S,N O R S,N O Q S],[a1,a0,a3,a4,m R E,m R J,b2,c3,b3,d0,a9,d7,c Q M,g5,h3,o6,a A L,b M J,g T J,v6,d6,j6,z2,a G M,l K G,h D I,f I M,h J L]),
  ([N D E G,N A M Q,P B E G,P Q R S,P R S T,N J K O,N F J K,N G M Q,N B M Q,P J K Q,N E G K],[a1,a0,a5,h3,d O G,g5,e B L,e D K,b A L,i B T,f6,d6,e0,l A S,o8,m K M,h A T,l S Q,h I S,d K K]), ([P G K L,N B G J,N J K O,N A B D,N E G Q,N G Q R,N F I R,N B M O,N G M T,P R S T,P G L R,N G M Q],[a1,a0,c0,a6,a5,d G Q,b Q R,e B L,b1,d4,b L M,l S L,f6,b M D,e9,d T J,e F L,l R S,j K J,h S F,d O E,j D O,h K T,a L R,c L R])
]
private def rsF9 : List (List Lit × List Cid) := [
  ([P M Q R,P E F I,P R S T,N A B D,N J K O,P J K Q,N O R S,N E G K,N G M Q,P Q R S,P B F I],[a1,a0,c0,a6,a5,a3,a2,a4,f I M,y9,g F O,g T R,d G T,d S T,e B L,b2,c D E,c D F,d0,d4,a9,a7,c2,d S O,a K I,i D F,d3,g T S,o6,b L M,i9,i D O,i R M,a L D,b Q O,i D J,i D K,v6,b M B,g T I,h K S,d2,m R L,g S D,i B F,f J A,i A S,d K Q,l R T,l S A,l S Q,u0,j K D,d Q I,e E L,m R M,j K K,z0,e D E,e D G,b E F,j K I,i A T,d K M,a O F,l T G,c M F,e F M,i B I,i K I,c L R,h K T,j1,d O E,i D G,m A D]), ([P E F I,P J O R,N A B D,N E G K,P J K Q,N O R S,N G M Q,P R S T,N J K O,P Q R S,P B F I],[a1,a0,a6,a3,a2,a4,e L S,m R O,e B L,b2,b1,d4,a9,a7,d Q J,l K I,l K K,d3,i9,l K F,l J D,d E D,d K F,b Q A,e9,h1,a F J,a M M,f J A,z7,m D E,e F M,f L A,l S A,l S L,f J L,i J O,j J M,c L R,f K I,j1,d O E,j I A,m A D]),
  ([N M Q R,P F I L,N O R S,P J O R,N G M Q],[a1,a0,a3,a2,l K I,b1,a9,a7,l A G,l J D,j3,h1]), ([P K O Q,P J K Q,N G M Q,P B F I,P Q R S,P R S T,N O R S,N A B D,N E G K],[a1,a0,c0,a6,a5,a3,c E E,g T R,c D E,v0,b1,d4,a9,l I T,d S O,g T S,l J E,e J Q,m R Q,a I K,o5,g7,d J A,a F R,a J L,m R R,i D S,f I M,y9,a L B,i B T,i D I,i D O,h S R,d K R,d R D,e0,h B E,f6,h J B,h M B]),
  ([P J K Q,N G M Q,P R S T,P B F I,P Q R S,N O Q T,N O R S,N A B D,N E G K],[a1,a0,a6,a5,a3,a2,a4,m R S,b2,h2,b3,d4,a9,c2,i5,m D Q,d3,o6,e9,l K F,y9,a L D,i D O,h S Q,h K S,j1,e B S,d K L,d6,f J A,i A S,l S Q,j K G]), ([P K Q R,P B D E,N E G K,P Q R S,P R S T],[a1,a0,a3,a2,a4,g T L,z3,a9,a7,d K G,l R T,f J A]),
  ([N B M O,P G M T,P Q R S,P R S T,P G M Q,N E G J,N D F I,P E J K,P G J L,P B D F,P J L R,P I L O,P B F I,P J L O],[a1,a0,a6,a3,a2,a4,a G L,h S R,h S T,d M L,h2,b5,a7,t3,h S L,o8,g7,v6,a T B,n2,z2,f O D,i A R,g K S,m L D,e3,h A T,h B F,f O Q,a D E,m D E,f B F,e E E,i E Q]), ([N F I L,N A E G,N F Q R,P R S T,P Q R S,P G J L,P B D F,P J L R,N E G J,N D F I],[a1,a0,a6,a Q K,o8,h2,g7,a Q J,h D D,n2,e3,m L D]),
  ([N A B Q,P G M T,P R S T,P Q R S,P G J L,P B D F,P J L R,P I L O,N F G O,P B F I,P G M Q,N E G J,N D F I,P J K Q],[a1,a0,a6,a5,a2,a4,d M L,c3,t7,c2,t3,h G S,v6,a T B,h D E,a J K,z2,f M T,g K S,x8,m S D,h9,q1,f L R,i J E,c M I,c R M,j M T]), ([P G M T,N E G J,P B F I,P R S T,P Q R S,P B D F,N D E G,P I L O,P G K L,P G M Q,P J K Q,P J L O,N O R T],[a1,a0,c0,a6,a3,a4,a G L,c9,h3,i1,b2,v0,c3,b3,d0,e G R,b5,t3,b D L,b L O,m M R,a K I,m6,d6,g T J,l M S,a T B,g Q F,z1,a J K,i F A,j6,g K S,l L K,a J I,x8,m S B,c J A,j M R,a L E,c J B,m S E,e J D,f B F,i E M,i E O,i E S,i E T,l M K,i I D,o3,f B E,y7,m L D,a D D,i E R,e3,o8,h B F]),
  ([N F I L,N A B E,P E J K,P J K R,P Q R S,P R S T,N E G J,N F Q R,P G J L,P B D F,P J L R,P G M Q,N D F I],[a1,a0,a6,a4,a Q K,o8,m S D,h2,g7,a Q J,h G S,n2,f B F,m L B,i E Q,e3,h A T]), ([N E G K,P B F I,P Q R S,P R S T,N O S T,P Q S T],[a1,a0,a6,a5,a3,a2,a4,u7,c K O,b2,b3,b1,d0,e G R,b5,a9,c2,i1,c K R,o6,m R K,v6,d4,z1,f M T,m S A,a J I,d7,m R T,a K T,z2,f I R,i A F,i A O,f T B,c9,g5,d K I,d6,h3,x8,f S G,g T J,l L S,l M S,e1,j6,e I O,j3,j M R,m S F,l S L,e9,m S G,h9,q1,f L R,i J E,c M I,y7,j M T]),
  ([P B E G,N F G M,N M Q R,P F I L,N O R S,P E G K],[a1,a0,a5,a3,a2,a4,b1,a9,a7,c2,c7,f M T,c1,h9,f M L,j3,h1]), ([N D F I,P G M Q,P Q R S,P R S T,P F I L,N O R S,P B F I,P E G K,P D F G,P M O R],[a1,a0,a3,a2,a4,g T O,a G M,b2,c3,b1,a9,a7,t3,a G O,d3,b D A,q1,b J O,m S J,m6,j4,e K G,h1,h Q K,j3,a K A,h9,x8,j O F]),
  ([P E G J,P D F I,P F I L,N F J K,N O R S,P B F I,N M Q R],[a0,a6,a5,a3,a2,b K D,e D K,a9,e D Q,c2,b K B,j4,b J M,e K G,h1,h O K,i G K,j3,i L B,l A S,e S B,j E M,d4,f J I]), ([P G M Q,N F J K,P R S T,P Q R S,P B F I,P F I L,P E G K,N O R S,P M O R],[a1,a0,a3,a2,a4,g T O,e3,b3,b G D,a O T,e A L,m S K,b R B,m S L,v6,d6,f M L,f O D,h T J,m D E,f L O,e A Q,j A L])
]
private def rsF10 : List (List Lit × List Cid) := [
  ([N E G J,P D F I,P R S T,N G M Q,P F I L,P B F I,P E G K,P Q R S],[a1,a0,a6,a2,a4,b A M,b2,b3,d0,a7,m4,v6,d6,c1,f B G,f I O,f M Q,h O F,o5,d4,h J T,u0,z3,j B Q,j6,d7,l K G,i R E,e S D]), ([P D F I,N F J K,P R S T,P F I L,P Q R S,N O R S,P B F I,N G M Q,P E G K],[a0,a3,a2,m S O,a9,e D Q,m S L,v9,f5,z3,l7,e E A]),
  ([N M Q R,N F J K,N O S T,N O R T,N O R S,N G M Q,P F I L],[a0,a3,m R R,a9,e F A,l K F,b K I,e E E,m A F,c G S]), ([P E G J,N E M Q,P R S T,P Q R S],[a1,a0,a3,a2,a9,a7,l7,v9,d7,z3]),
  ([N F J K,P F I L,P R S T,P E G K,P B F I,N O S T,P Q R S],[a0,a3,a2,u7,e3,b G D,i1,e M O,e A L,m S M,m S Q,m S R,a G M,y9,f5,a G O,m S S,j7,f M Q,i B M,z3,e A O]), ([N G M Q,N M Q R,N O S T,N O R S,N O R T,P F I L],[a1,a0,c0,a3,m R R,l K B,a9,c F D,e J Q,l K F,c F B,b T K,e9,l T Q,c G S]),
  ([P F I L,P B F I,P R S T,N O S T,P Q R S,P E G K],[a1,a0,a6,a3,a2,a4,u7,m S T,v0,b3,b1,b5,a7,i1,e M O,a K I,h K M,f S A,f S B,z3,d7,i A K,i D J,x8,y9,j O F,h1,m T A,j3,h9,f L R,f R L,h K G,m D E,j O A,e9]), ([N E G J,N M Q S,P R S T,P Q R S,P B F I,P E G K,N F I L,P G M Q],[a1,a0,a6,a3,a2,a4,b A M,b A R,b2,b3,d0,b5,a7,m4,t3,b J I,v6,c1,a T B,z2,f O D,h T K,f M L,g K S,f L O,m B A,m D E,e E L,e9,b O F,j A M,b O E,h J T,j A L,a A Q,c9,d6,e1,m S G]),
  ([P B D I,N B D F,N J M O,P F L O,P J M Q,N B E Q,N A G J],[a1,a0,v0,c3,a I D,x7,i A B,c L R,i K K]), ([P J K R,P F L O,N J M O,N G Q R,N M Q R,P B F I,P J K Q,P E M Q,P E J Q,P Q R S,P R S T,P E G J],[a1,a0,a3,a2,b2,b3,a9,a7,d3,g L M,j O B,j4,f I A,x8,g B T,e K G,h I M,a J R,a K A,i Q M,h Q J,h Q K,l8,z7,c S R,j1,e B S,h K O,m T E,x4,i T I,h I B,c L R,h A S,i K K,i A B]),
  ([P G M Q,N F I L,P B F I,P R S T,P Q R S,N O R S,P E G K,P M O R,P Q S T],[a1,a0,a6,a3,a2,a4,g T O,b3,b1,a9,a7,t3,g Q B,h K M,b A O,c7,b D A,g Q F,m T D,b E I,l L L,l L R,o4,y3,u3,j4,g L F,b E K,c F S,h1,d7,e F M,m T F,e9,c G F,m D E,g Q D,f R L,g M E,d M I,z7,h Q J,m O J,e T L,d4,h A G,f J L,o8,i G J]), ([P E G J,P I J M,N F I L,P M Q T,P D F G,P B E M,P B F G,P J K Q],[a1,a0,a6,a3,y0,b3,a9,o4,y3,u3,l7,e T L,m O J,h A G,d4,o8,f J L,i G J]),
  ([N M Q R,P E G K,N F I L,N G M Q,P B F I,N O R T,P R S T],[a1,a0,c0,a6,a5,a3,a2,b S K,e B E,i1,b2,v0,b3,b1,g7,c K L,f3,a9,a7,b G K,b G L,b J I,a K I,h K M,b L M,l K F,l J D,l L E,c1,e9,h1,c F S,m D E,m D Q,e F M,m F A,d7,f S D,l J A,e D G,e E L,z7,b T K,l K D,l K G,f M E,h Q J,e J Q,d L M,l K I,m T I,d D R,j D G,e S Q,c M K]), ([P B F I,P Q R S,P R S T,P Q S T,N O S T],[a1,a0,a3,a2,u7,m S I,b3,a9,a7,i1,e M O,m T B,c7,m T G,c1,m T J,y9,f5,m S S,v6,f M Q,i B M,z3,d7,w6,i9]),
  ([P B E G,N I K Q,N B F I,P R S T,P E F I,P J K Q,P Q R S,P A B E,N A M Q],[a0,a3,a4,h I S,a9,e T A,l S A,l S Q,m A D,j K D,d G A]), ([P M Q R,P J K Q,P R S T,P Q R S,N E G J,N F I L,N B F I],[a1,a0,a6,a4,f I M,y9,g F O,f5,f2,d F I,b2,q5,h2,g7,d3,h J M,i D O,n2,d F J,h D M,q2,j I A,w2,t1,e3,m T L,a I T,j7,d E K,q3,i R E,d6,h B I,f B L,h J E,l S Q,d E G])
]
private def rsF11 : List (List Lit × List Cid) := [
  ([P J K R,N A D E,P R S T,P E J K,P G M Q,P A B F,P Q R S,N E G J,P E F J,N E Q R],[a0,a4,j O A,t1,h B I,h D A,j A M,h G T,f E G]), ([P D E G,P E J K,P A B F,P E F J,P R S T,P G M Q,P Q R S,N E G J],[a1,a0,a2,a4,a7,f B I,g A G,i Q E,g B T,m T O,e9,m D E,g A T,g J E,h B I,t1]),
  ([N B E G,N F Q R,N E G J,P R S T,P Q R S,N F I L,P A B F,P I L R,N M Q R],[a1,a0,c0,a6,a J E,d D R,b2,h2,b3,g7,d E K,b L O,b J I,n2,g S B,l K D,e E L,m T Q,d6,a Q K,q3,a Q J,j7,m L D,e3]), ([P J K Q,N F I L,N B F I,N E G J,P Q R S,P R S T],[a1,a0,c0,a6,a2,a4,f2,d F O,m T M,b2,q5,g7,a7,m4,d3,i9,a I J,c1,d F J,b L S,w6,a I L,g S D,a B J,d E J,a T O,g K S,m T R,z1,e S Q,z2,e T A,b R D,l K F,l S A,e9,l S L,m D E,j J M,e T L,d G A,j I A,m A D]),
  ([N F I L,N E G J,N O Q S,P Q R S,P R S T,N B F I],[a1,a0,a6,a2,a4,a K K,f2,d F L,m T S,h2,e5,g7,a7,m4,d7,o2,n2,c1,g T L,m B G,z3,d G G,b Q Q,b R L,g J I,m G M,t1,g5,h D A,f F G]), ([P K Q R,P A E G,P B D E,P Q R S,P R S T],[a1,a0,a3,a2,z3,m S A,a9,a7,f F G,c7,c1]),
  ([P E G K,P B F G,P A B F,P F I L,N O S T,P Q R S,P R S T,P A E G,P G K Q],[a1,a0,a5,a2,a4,u7,f A E,h J I,b1,c2,i1,e A L,f I M,f F K,f F D,m T A,h1,f A F,j3,h9]), ([P G M Q,P G K L,N O R S,P F I L,N G M O,P Q R S,P R S T,P A B F,P B F G],[a1,a0,a4,f A F,b1,t3,h9,g Q F,j3,l L S]),
  ([N F J K,P A B F,P F I L,N D E G,P Q R S,P R S T,N O S T,N E G J],[a0,a5,a3,a2,a4,u7,m5,d K A,t1,e D K,e D M,b G D,c2,i1,g T I,a K G,h D A,f F K,n A A,e A O,n A B,g5,g T J,l K S,n A D,f6,l K J,e0,f I M,h J A,h J K,l G D,i I D,y7]), ([P B F G,P F J L,P R S T,P Q R S,P J L R,P A B F,P F G M,N A M Q],[f A G,h I T,l S Q,l F M]),
  ([P G Q R,P A B D,N E F J,P F G M,N D E G,P J K Q,P Q R S,P R S T],[a0,a6,a3,g Q F,l S Q,b5,i L E,f E L,e8,x9]), ([P A E G,P G K R,P R S T,P F G M,P B D E,N E M Q,P J K Q,N E F J,P Q R S,N A M Q,P J L R,N D E G,N B D I,P I L O,P G O Q],[a1,a0,a6,a3,h J K,b3,o3,b5,i I D,b J G,j8,d B T,h I Q,n A G,d K K,l F K,a E I,h J G,f I A,x9,e8,h8,i S F,t9,e9,j S B,l S L]),
  ([P A B D,P J K R,P R S T,P B D E,P Q R S,N E M Q,P J K Q,N A E G,N E G J,N A M Q],[a0,l1,h I Q,e8,h8,i S F,t9,j S R]), ([P A B D,P F G M,P B D E,P G K R,P R S T,N E M Q,P J K Q,P Q R S,N A E G,N E G J,N A M Q],[a1,a0,a6,a3,l1,n A J,b5,e8,e9,h8,l S L,t9,j S B]),
  ([N E G K,N E M Q,P R S T,P Q R S,N E G J,N A M Q,N D E G,P A B F,P F J K,N G M Q],[a1,a0,c0,a6,a5,a3,m5,g5,d K I,b2,c3,b1,d0,i F E,b5,m S A,f6,g T J,l K S,d7,e0,j6,j G S,q2,l B S,o3,n A F,x2,n A I,n A K,c L T,j8,a G I,i J E]), ([P J K Q,N A M Q,P Q R S,P A B F,P R S T,N G K L,N E M Q,P F J K,N G M Q,P G J Q],[a1,a0,a6,a3,a2,q2,l B S,w6,b2,d0,b5,a9,a7,o3,j G O,d E T,f A G,n A F,l R T,j6,u0])
]
private def rsF12 : List (List Lit × List Cid) := [
  ([P K Q R,P F J K,P Q R S,P R S T],[a1,a0,a6,a3,a2,g T L,z3,b2,e5,b5,a9,a7,h A D,c7,g J I,e I S,c1,o3,g F T,l B K]), ([N E M Q,P F G M,P A B F,P R S T,N A M Q,P F J K,N E G J,N D E G,P Q R S],[a1,a0,a6,a5,a3,a2,d K A,n A O,b1,b5,c2,d7,j G R,q9,n A L,n A M,j E Q]),
  ([P I L O,P A B E,P Q S T,P B D G,P G M Q,P G O S,N G M O,P D I L,N D F G],[a6,a3,i K F,i J E,b5,h T T,j Q O,f A A]), ([P F G M,N A B D,N O S T,P Q S T,P A B F,N A M Q,P Q R S,P R S T,N E G J,N D E G],[a1,a0,c0,a6,a5,a3,a2,a4,c K O,a A T,u7,m T K,d J S,c3,b1,i F E,b5,a7,c2,c K R,i1,c L T,o1,c1,w8,m T T,n A E,n A Q,a E O,b A B,b B T,f5,a E Q,a D T,g Q F,m T A,h F M,h F S,w2,a F A,b S E,h I J,x2,a F D,j8,c T K,n A R,j3,l L S,h1,c S O,g F Q]),
  ([N G M Q,N A M Q,P R S T,P A B F,N E G J,N D E G,P Q R S,N O S T,P F I L],[a1,u7,n A E,i1,n A O,m T A,d7,f5,l B S,n A Q]), ([P F G M,N A M Q,N E G J,P R S T,N O S T,P Q S T,P A B F,P Q R S,N D E G],[a1,a0,a6,a3,a2,a4,c K O,m T K,m5,c9,n A S,b2,e5,b5,a7,c K R,h I Q,h A D,m T T,e I S,n A E,n A T,h J O,n A Q,g G I,h J J,i Q F,j F M,a E O,a E A,l1,g K S,e8,i Q S,e K G,m O R]),
  ([N D F G,N K M R,P R S T,N F G M,P D I K],[a4,d M I,i G A,g Q D,e K J]), ([N I K M,N F G M,P A B F,N A M Q,P R S T,P F J K,N K M R,N M Q R],[a1,a4,e K J,e B E,e K G,e I B,g Q D,a F A,l D O,d F F,h I O]),
  ([N A M Q,P A B F,P R S T,N E G J,N O S T,P Q S T,P Q R S,N D E G],[a1,a0,a2,a4,u7,c K O,m T K,d J Q,n B A,b2,v0,b1,a7,i1,c K R,d3,m T T,d F J,n A E,n A T,b K F,a F A,t3,u9,h J J,b K E,a F B,a E G,g Q F,h D B,h G I,l L L,c Q A,n B D,h O B,h I E,l D K,l F K,l F L,h1,c Q D,e9,j3,m D S,h R K,l F R]), ([N K M Q,N F G M,N G Q R,P A B F,P I K M,P F J K,P Q R S,P R S T,N E G J,P M O R,P F I L,N O R S,N M Q R,N K Q S],[a1,a0,j2,a4,c J F,c G A,b J E,v0,b1,l A E,h1,j3,h9,b S G,f F K,j O F,g Q D,h D B,f I A,c G F,c Q A,e9,h O B,l F L,h I E]),
  ([P G M O,P K M Q,P I K M,P Q R S,P R S T,N E G J,P M O R],[a1,a0,a4,b2,v0,f F L,j O F,d3,h D B,x8,c Q A,i A M]), ([N F G M,P I K M,N O R S,P R S T,P Q R S,N E G J,P M O R,P F J K,N G Q R,P A B F,P F I L,N M Q R,N K Q S],[a1,a0,a6,a2,a4,e B E,n B F,q5,b3,b1,a7,m Q R,n B G,g J E,l L L,l A K,h9,d J E,e J Q,w5,l E R,q7,g Q D]),
  ([N A D F,P G K R,P R S T,P M R S,P F G M,P B D E,P D E Q,P E M Q,P A B F,N D F J],[a1,a0,a6,a3,a A T,a D M,b5,e Q G,e Q Q,c R O,j S S,j T I,l S L,i S B,e9]), ([P K M Q,P F G M,P R S T,P B D E,P G M Q,P A B F,N O R S,P Q R S,P I K M,P F J K],[a1,a0,a6,a3,a2,b I K,f A F,b J E,b2,c3,b1,e G R,b G L,b5,a7,e2,g I L,d3,x2,f E J,j G R,c1,w9,g J E,o5,x4,g F Q,i Q Q,d E T,d F D,f D I,l L S,l M S,j M Q,j3,j M R,l M O,n B J,f D O,i J E,j8,e Q G,e Q Q,x9,j S S,j T I,e8,l S L,i S B,e9]),
  ([P D J K,P A B D,P G M Q,P B D E,P F G M,P M R S,P R S T,P J K R],[c0,a6,a3,a4,b I K,f3,b5,b I J,o1,j G R,g K Q,e Q G,i S L,i S B,e R E,j T I,d A G,e Q Q,i Q F]), ([P A B D,P M R S,P F J K,N E G J,P J K R,P Q R S,P R S T,P G M Q,N B F J,P B D E,P F G M,P I L O],[a0,a6,a5,a3,a2,b I K,n B L,a K F,b5,c2,e8,a T E,f E J,w8,a G R,l5,g K S,x9,e R K,m L B,i K F])
]
private def rsF13 : List (List Lit × List Cid) := [
  ([N A B D,P I L O,P G J S,P Q S T,P G M Q,N O S T,P Q R S,P R S T,P G K R,P F G M,N D G J,P A B F],[a1,a0,a6,a5,a3,a2,u7,d2,a A T,f A F,c3,b5,c2,i1,f D O,x2,f E J,w8,c M B,j8,w2,m L T,n A R,b T K,b Q F,e J S]), ([P I K M,P F J K,P E J Q,P Q R S,P G J L,P R S T,N E G J,P B D E,P G J S,P Q S T,N O S T,N D G J,P A B F,P G J R,N M Q R],[a1,a0,a6,a3,a2,a4,n A O,u7,m T K,b2,b1,e G R,b5,a7,d7,i1,e M O,f A K,i2,m T S,m T A,t3,a T B,g Q F,g K S,n B I,g G K,n B K,h1,m B T,m D E,j3,e J D,e9,l M A,n B O,n B M,l M K,j M Q,e Q M,f I A,i Q F,a E L,m O R]),
  ([P A B F,N D E G,N E G J,P Q R S,P Q S T,N O S T,P R S T],[a1,a0,a6,a3,a2,a4,a M J,m5,d J Q,c9,d J S,d K A,d K B,d K D,c K O,u7,m T K,n B E,b1,b5,a7,a M I,g T I,c K R,i1,f I M,c1,d L B,m T T,m T A,n A E,t3,f A K,n B Q,g Q F,c B A,e K G,l L L,b T K,g F Q,g J E,e K J,e J Q,d J E,g Q D,l E J,l E R,f A F,f E J,d E T,l L J,j3,n B O,x9,n B M,e8,e9,i Q S,l S L,e Q Q,j S S]), ([P M R S,N F G K,P F I L,P G J L,N G Q R,P R S T,N O R T,N B D J,P J L R,P G M Q,P B D E,P F G M,P A B D,N E Q T],[a1,a0,a6,i1,j T I,e8,b0,n B L,j G R,j S S,e9,e Q G,l S L,m D S,i S D,b R M,x6,v5,l L A,j3]),
  ([P G M Q,P A B D,P G J L,P F I L,P R S T,P B D E,P F G M,N O S T,P E J K,P D F G,N B G J,P Q R S,P D G M,P B F G],[a1,a0,a6,a3,a2,b I K,u7,i Q F,e R K,h O D,b M L,b2,b1,d0,b5,a7,f R Q,e Q M,e Q Q,l5,j G R,c1,l L L,j M Q,j T D,e Q G,u0,i G G,j6,n B S,l M K,q7,e J D,c J D,c J B]), ([P J K R,N E M Q,P F I L,P R S T,P F G M,P Q R S,N A M Q,N D E G,N B D I,N G M Q,N O R S,N G M R,P A B D,N E G J],[a1,a0,a5,h3,m5,d J Q,d K A,d K B,b2,c D G,b1,l K O,g T I,b O E,d3,c E L,x4,w6,n A J,h J I,h J K,g5,i I B,f6,i5,e0,j J D,n A I,l A S,q2]),
  ([P I L O,N E M Q,P F G M,P R S T,P Q R S,N A M Q,N D E G,N B D I,P A B D,N E G J,P J O R,P F I L,N J K O,N F G K,N I J O],[a1,a5,m5,d J T,l A S,v5,c A B,f0,l K R,n A O,c E Q,b R M,d7,q2,n A K,n A I]), ([P F J K,N E M Q,P E F J,P Q R S,P R S T],[a1,q2,n A O,d7]),
  ([N K Q R,P A B D,P Q R S,P E J K,P B D E,P R S T,N E M Q,N J L O,N E G J,N A M Q,P E G K,P G J O,P J O R],[a1,a0,a2,a4,l J Q,d7,b2,d0,a7,b B A,m4,h J I,b E G,c1,l1,n A J,e Q F,e8,x6,e9,h8,t9,j S E,j S L,u0,i R T,j6]), ([P A B D,P F G M,P Q R S,P R S T,N D E G,N E G J,P F I L,N O S T,N A B F,N B F I],[a1,a0,c0,a5,a3,a2,a4,h3,c Q L,m5,d J Q,c9,d J T,u7,a A S,a B D,h A L,b2,b1,e5,c O G,a7,b B A,a A L,b L M,i1,c Q S,h A D,h M M,b E G,e T D,e I S,a Q D,e Q F,a J B,n B T,m T A,f I M,g F O,f5,m F J,m F K,f R M,f R O,n D A,e9,c G S,l O J,l O O,b T K,e J Q,m M M,n D B,e0,g8,f6,g5,n D E,g R G,n A A,i L J,l1,x6]),
  ([P K Q R,P F G M,P B D F,P B D E,P Q R S,P R S T,N O Q S],[a1,a0,a3,a2,z3,n A O,b G K,a7,e3,c E B,f K M,c E A]), ([N E M Q,N F G K,P R S T,N E G J,P B D F,P G K Q,P E G K,P F G M,P Q R S,P J K Q,N O S T,P F I L],[a1,a0,a6,a2,b A R,b B L,b I B,c L I,u7,b2,c D F,d0,a F I,a7,b D A,g Q F,j9,i1,j I R,f I O,m T A,g9,n B R,y9,f K D,i B A,i B M,l R T,j7,u0,e3,j6,i D J,l F M,c O L]),
  ([N F G K,P E G K,P Q R S,P R S T,P B D F,P F G M,P B F G,N O S T,P F I L,N E G J,P G K Q,P J K Q],[a1,a0,u7,n D I,d0,i1,f5,m T A,q1,i A I,g9,x8,j O E]), ([P F G K,P F G M,P G J R,P R S T,N O S T,P F I L,P Q R S,P B F G,P G K Q],[a1,a6,a3,a2,u7,i A G,i D D,b G L,b5,a7,i1,x8,y9,c1,j M O,m T A,f R E,b O E,f R L,e9,m D E]),
  ([P G M Q,P B D F,P R S T,P Q R S,P G J L,N E G J,N A B D,N O R S,P G K L,P F G M,P B F G],[a1,a0,a6,a3,b I K,q1,i A I,i A Q,b2,c3,b1,d0,e G R,b5,f R Q,a O T,x8,f S G,g T J,l M S,f L R,l L S,e3,j6,j M R,j3,i J E,j8,m L D,h K F]), ([N D I L,N E F J,P R S T,P F I L,P F G M,N B M Q,P Q R S,N A B D,N L R S],[a1,a0,a6,a3,j8,y7,c3,b5,h K F,f L T,i B K,l S Q,l F K])
]
private def rsF14 : List (List Lit × List Cid) := [
  ([N E F J,P B D F,P R S T,P Q R S,N B M Q,P F G M,N F G O,P I L O,P F I L,N A B D,N L R S],[a1,a0,a6,n D M,b2,o3,i J E,j6,f K D,i B A,l S Q,l F M]), ([P F G M,N D E G,N E G J,P Q R S,P R S T,N O S T,N O Q S,N A B F,N B F I],[a1,a0,a5,a3,a2,h3,a M J,m5,c9,d K A,d K B,u7,g1,f2,b1,d0,c O G,c2,a M I,i1,d6,n D F,e1,n D G,d7,w6,n D K,n D J,g5,g T J,l K S,n D L,f6,l K J,e0,f I M,y9,f5,i B T,i D E,q9,n D O,j E J,a I O,q2,c M I,e3,a O R,j7,f K D,h I S,l S Q,d K K]),
  ([P B E G,P J O R,P R S T,P G J O,P Q R S,P E G K,N B M Q],[a1,a2,a4,f M K,i B M,a7,m4,l J Q,c1,z3,f M Q]), ([N G M Q,P E F J,P Q R S,P R S T,N D E G,N E G J,N F G M,P F I L,N O S T],[a1,a0,a5,a2,a4,h3,m5,c9,d J T,e B E,u7,b2,b3,b1,e5,a7,c2,b B A,f I M,y9,f5,i1,d6,h A D,b S F,b E G,n D D,e I S,l A K,h9,e3,e J Q,e0,g8,f6,g5,n D R,j7,e1,e Q F,n D E,g R G,n A A,i L J,l1,x6]),
  ([P I L O,P A B D,N D G J,N F G M,N G Q R,P D F K,P E M Q,N O R T,P R S T,P Q R S,N E G J,P F I L,N F J K],[a0,a2,a4,i1,h9,l A S,t1,d Q D,e M O,m4,l L M,j O F,l L R,e F J,m D S,f I A,g B T,e E E,a E Q,i Q K,m O O]), ([N B D F,N F J K,N E G J,N D E G,N G Q R,N M Q R,N O S T,N F G M,P E M Q,P Q R S,P F I L,P R S T],[a1,a0,a3,a2,a4,a M J,c Q L,m5,d J Q,c9,e B E,u7,n A E,b K D,b3,e D K,e D M,b G D,e D Q,a M I,i1,a B B,b K B,d6,e A L,l L L,c R F,e1,a A L,e Q G,n D T,z2,j3,w5,l L Q,l L S,h1,q7,d E B,f F D,l1,e8,x6,i Q S,e Q Q,j S T,j T I,u0,i S D,e E L]),
  ([P B E G,N G Q R,N O R S,N D E G,P F I L,N F G M,N M Q R],[a1,a0,a5,a2,a4,m S J,b1,c2,g5,f M T,l L S,h9,j3]), ([N F J K,N G Q R,N D E G,N E G J,N M Q R,N O S T,N F G M,P E M Q,P Q R S,P F I L,P R S T],[a0,u7,n E A,e3,i1,j7,n E B]),
  ([P E F J,N A B F,N F G M,P Q R S,P R S T,P F I L,N D E G,N E G J,N O S T],[a1,a0,c0,a2,a4,c Q L,d J Q,d J S,u7,n D S,b2,c3,b1,o9,a7,i1,e M O,t3,u9,d3,c1,b D A,g Q F,b R B,l L L,n E B,n E D,g T L,c M M,m6,g J E,g J G,d7,x4,e K G,h1,n B B,j3,h9,b S G,j O F,g Q D,e T S,f D I,f I A,c G F,i Q I,e9,m M S,l F L]), ([P I L O,P F J L,N F G M,N D F J,P D F G,P Q R S,P R S T,N O R T,P F I L],[a1,a0,a5,a2,a4,h9,b K D,b2,a7,c2,e M O,j F O,j G B,b S G,j O F,g K S,g Q F,g Q D,f I A,x8,g B T,l G Q,l G R,m F A,e K J,j6,m M S,l F M]),
  ([N D E G,N E G J,N O S T,P Q R S,P R S T,P Q S T],[a1,a0,a6,a2,a4,a M J,d J Q,u7,c K O,m T K,n B R,b2,c3,b1,e5,a7,i1,c K R,f2,d3,h A D,n D Q,e I S,n E E,a L O,o3,d J E,l B T,t3,u9,g Q F,l L L,n E B,m6,x4,n B B,n E F,c A A,w5,e J Q,q7,l E R,g Q D]), ([N B E G,N G Q R,P R S T,P D E G,P J O R,P L O R,P Q R S,N E G J],[a1,a0,a2,a4,a F L,c M O,d D Q,d D R,d D S,b2,b1,a7,a F O,l L Q,l L S,c1,l L L,a A R,u6,e I R,d E B,q7,f T M,g A I,h1,m B S,b S J,m R A]),
  ([N B D E,N G M Q,N G K L,P D E G,P F I L,P M Q T,P Q R S,P R S T,P J O R],[a6,d4,o0,m R A,z0]), ([P M Q R,N G Q R,P L O R,P R S T,P F I L,P Q R S,P E F L,P D E G,P E I Q,P J O R,P Q R T],[a1,a0,a6,a5,a3,a2,a4,b S I,f I M,y9,g T O,g T T,m F I,a T L,b2,b1,d0,e6,a9,a7,e A F,l L J,i D R,c1,n E J,v1,f I O,f J A,h M D,i A S,z0,m S A,l R T,j K F,a L K,o5,d S O,d7,u0,e1,i D O,y1,j6,h L R,h M A,j K K,g8,h J B,h7,h B E]),
  ([N G Q R,N F G M,P D E G,P F I L,N O S T,P R S T,P Q R S,P Q R T,N E G J,P F I Q],[a1,a0,a6,a5,a2,a4,u7,q5,b3,b1,a7,c2,i1,l L L,g A D,l A K,h9,e J Q,j3,w5,l L S,n E I,q7,f O E,c5,l F A,b J B,d J I,d J L,a T Q,n E K,e B E,m S J,f B I,z0,o5]), ([N F G M,P D E G,P F I L,P Q R S,P R S T,N O S T,P Q R T,N E G J,N B F I],[a1,a0,c0,a5,a3,a2,a4,u7,d F I,b1,e5,f3,a7,c2,m4,i1,h A D,a K D,c D A,g A D,b O I,l A K,h9,b I F,e J Q,d G L,e0,e A T,b M G,g S D,d F T,n E L,g A O,l S Q,b B T,t3,f J A,j R R,f6,n E J])
]
private def rsF15 : List (List Lit × List Cid) := [
  ([P G M T,N G M Q,P D E G,P F I L,P M Q T,P Q R S,P R S T,N O R S,N E M O],[a1,a0,a6,a5,a4,b3,b1,f B L,f J A,o5,z9,j E J,e J Q,e0,n E J,f6]), ([N G K L,P J O R,P R S T,P F I L,P Q R S,P D E G,P M Q R,P Q R T,N O R S,N G M Q],[a1,a0,a6,a3,a2,a4,y9,g T T,m F I,m F K,b2,d0,a L J,a9,a7,e A F,n E J,g A K,c1,v1,f J A,i A S,f I O,l R T,l S Q,j B R,z0,m S A,u0,j K B,b G R,a L L,d I T,d7,j6,b J B,y8,a L K,g R O,d J L,j K E,e1,d K Q,a T D,m Q A,l F M,l O O,o3,j F S,l A S,j3,l F S,n E K,d J I]),
  ([P G K L,N G M Q,P R S T,N O R S,P Q R S,N G M S,P F I L,N B M Q,P D E G,N A M Q,N D M O,N E M O,N G M T],[a1,a0,a6,a5,a3,a4,l S Q,b1,d0,a L G,a9,f6,b Q S,e0,l S L,i L B,j E J,e9,o5,o0,h J E,v1,e1,i B A,l F L,l F Q,l A S,y8,l O O,j K E,m Q A]), ([N G M Q,P F I L,P Q R S,P R S T,N O S T,P D E G,P Q R T],[a1,a0,a6,a5,a2,a4,u7,b2,b3,c2,f7,c K L,i1,d3,a L T,m T A,b J O,c K B,f I M,y9,g B M,g D T,g F O,m F K,q9,a S E,g A K,n E O,l S Q,n E R,n E Q,d R T,e F A,e J Q,b T K,i K T,z9,l D T,o0,m D Q,m J G,e9]),
  ([N E G J,P Q R S,P R S T,P Q R T,P Q S T],[a1,a0,c0,a6,a3,a2,a4,m R D,b1,f3,b5,a7,m4,c K O,u7,m T K,n E G,c1,c K R,i1,e M O,f7,m T T,n E M,n E S,f B I,f I R,g A E,i Q E,o5,c Q G,d4,g B T,j B T,j M Q,m T Q,c O F,h T M,e S K,j A O,j E J,j3,l L J,h1,z0,f T M]), ([N D E Q,P D G M,P F I L,P I L O,P G M Q,P D F G],[a5,a2,i Q F,c2,h9,i Q O]),
  ([N E Q R,P G M Q,P R S T,P I L O,P F I L,P E G J,P M O R],[a1,a0,a6,a3,a2,a4,b5,a9,a7,j O F,j O B,j4,h9,e9,g G K,m D E]), ([P F G M,P G M Q,P Q S T,P I L O,N O S T,P Q R S,P R S T,N D G J,P J L S,N A E Q,N F Q R,P I K M,N K M Q,N A E J,N B E Q,N D E Q],[a6,a3,h I J,i A I,i Q F,b5,c S L,c S M,c O G,m O R,g G K,n B O,m D E,l M A]),
  ([N D F J,N A E Q,P I K M,N F G M,N B E Q,P I L O,N D E Q,P J K Q,N G Q R,P J K R],[a1,a0,a3,b2,e3,c3,d3,i A K,l F L,m M S,i G A,c R L,x4,h B D,x2,h I E]), ([P F I L,P E G J,P R S T,P Q S T,N O S T,P Q R S],[a1,a0,a6,a5,a3,a2,a4,u7,m S S,b2,b1,b5,a9,a7,c2,i1,e M O,b B T,f5,d3,o6,c7,c D A,j4,y2,j D D,a T B,g Q F,m T A,b J O,c1,g M A,e K G,h1,c F S,b E K,g K S,c J A,j3,d7,c J B,l B A,n F B,e J D,f I A,x8,g B T,a E L,a E Q,a K A,a O L,i Q M,i G K,n F D,h9,b S G,b R G,g O L,e9,n F E,h F T,h O S,i G M,i G O,e1,t1,l A S,b K B,g L I,c R F,m O O]),
  ([P J K R,P B D I,P F I K,P A B F,P B F G,P Q R S,P R S T,P E G J],[a1,a0,a3,a2,a4,a B S,m S S,a9,a7,b B T,f5,f E T,g L M,j O B,j4,g Q F,a B L,f I A,e K G,h I D,h I E,h Q E,l F J,d Q T]), ([P D F G,N D I L,P R S T,P F I K,P A B F,P Q R S,P E G J,P B D F],[a1,a0,a3,a2,m S S,a G J,c3,a9,a7,f5,a G I,c7,o4,y3,j4,y5,h A F,j8,n F G,e9,m D E,e T L,g M E,h Q D,z7]),
  ([N D F G,N F G M,P A B F,P Q R S,P R S T,P E G J,P F I K],[a1,a0,j2,a3,a2,a4,d M I,c3,l A E,d L Q,a7,g Q D,i F T,y2,e J K,n B B,c D Q,x4,x2,n F G]), ([P K R S,P D F G,N G Q R,P E M Q,N F I L,N M Q R,N O R S,P A B F,N F G K,P G M Q,P E G J,P F I K,P R S T],[a1,a0,a6,a3,a2,c G S,b1,b0,g7,a9,e A L,a7,g I Q,o6,b M M,o4,y3,u3,j4,b T K,g O L,a D R,h1,m D E,e J Q,d F D,w2,e D A,g M E,l E J,h A I,e T L,z7,f D D,m O B,m O J,m O L]),
  ([N F G M,P G M Q,P F I K,P A B F,P Q R S,P E G J,N F I L,N O R S,P R S T],[a1,a0,a3,a2,a4,g T O,m S S,n F J,a9,a7,t3,c7,j4,g Q F,c1,e K G,b I A,n F K,e9,j O B,g B T,a O L,i G K,a Q K,q3,a Q J,n F I]), ([P G M Q,N O S T,P Q S T,P Q R S,P R S T,P E G J],[a1,a0,a6,a3,a2,a4,u7,g T O,m T K,m S S,n F F,b2,b1,d0,b5,a9,a7,t3,g Q B,i1,a K K,f2,d F L,b J I,d3,o4,j4,j D D,a T B,a K M,d F J,a D R,e K G,h1,m B A,m B D,b E K,g K S,n F L,w2,c J A,h0,d7,f A F,c J B,d E R,h6,j O D,e T S,f I A,g B T,a E L,i Q M,n F D])
]
private def rsF16 : List (List Lit × List Cid) := [
  ([P Q R S,P Q R T,P Q S T,P R S T],[a1,a0,c0,a6,a3,a2,m R D,n E T,b3,f3,b5,a9,a7,m T K,m S S,n F F,n F M,o4,y3,u3,j4,v9,f5,b J G,f2,d F O,a D R,z3,e B E,l K F,l K D,w2,d7,e9,d E Q,d L M,i9,m D E,h A I,m O G,b Q A,e T L,f D D,z7,m O L,m O J]), ([N F I L,N A B D,N B E M,P L O Q,N J M Q,N D F L,N B F I],[a1,a0,a Q J,d F L,c3,j8,l T B,h Q D]),
  ([N A B D,N A E M,P Q R T,P E G J,N Q R S,P A B F,N B E M,P E Q R],[a1,a0,c0,a6,a5,a3,a2,a4,a B E,b2,b3,b1,e5,v2,b5,a9,a7,a E F,o6,b L M,c7,j4,v9,h G G,a D R,b A I,e M R,m E J,h D L,w2,g M B,g Q A,e F R,e L I,e T T,h T R,n F Q,l B D,l B Q,g M Q,h F M,e J T,d E R,i4,g L Q,g Q G,u6,m B I]), ([P F I L,N A E M,P A B D,N D E M,P I L Q,N F M Q,N G K L,P A B F,P L O Q,N G M Q],[a1,a0,c0,a3,a2,l E A,l B Q,c3,f3,a7,b G L,h F M,c1,d E T,x2,i G G,d B S,d A G,i M M,h F I]),
  ([P E M Q,P A B F,P Q R T,P E G J,N Q R S],[a1,a0,c0,a6,a5,a3,a2,a4,b3,b1,e5,v2,f3,b5,a9,a7,o1,o6,c7,o4,u3,j4,v9,j D D,g M T,e M R,m E J,b F I,c K B,f G Q,f Q S,g B O,g K M,g M B,g Q A,e L I,b F G,a E K,n F R,h4,n F S,d F L,l J B,l T B,d E Q,d L M,m O J]), ([P A B F,P E G J,P Q R T,N Q R S],[a1,a0,c0,a5,a3,a2,n F T,e5,e M I,v2,f3,a9,a7,j I Q,o6,l7,c7,o4,v9,d E S,d7,o2,c1,m E J,g O J,d T Q,f A D,e L I,j I K,l B I,h A Q,d F L]),
  ([N I L O,P A B D,N D E G,P Q R T,P I L Q,N Q R S,P Q S T,P E F J,P F L Q,N B E G,P E G K,N A B F,N K M Q,N F I L],[a1,a0,c0,a3,a A S,e M R,b K A,f2,c S S,e D B,e I A,c T L,b3,b1,f3,a9,b J T,a E S,v6,m B I,d T Q,c O Q,c R G,g L K,g O J,l I K,h T A,b T Q,i O D,e J T,e R J,f I D,l8,b G O,v4,e B J,g B O,j S I,j I K,t9,c T T]), ([P A B D,N F I L,P E G J,P Q R T,N Q R S,P Q S T],[a1,a0,c0,a5,a3,a2,n G A,e5,v2,a S M,f3,a9,a7,a A S,c O G,o6,c7,o4,y3,u3,j4,v9,c Q R,e M R,m E J,c K B,g M B,e D E,e F R,n G B,o2,l T B,l7,m O J]),
  ([P I L O,N F I L,P E G J,P M Q T,P B F G,P B F I,P L O Q,N J M Q,N G M Q],[a1,a0,c0,a3,l T B,l J B,o2,b3,f3,h Q J,d L M,m T I]), ([N F I L,P E G J,P R S T,P Q R T,P Q S T],[a1,a0,c0,a5,a3,a2,a4,n F O,b3,b1,e5,f3,a9,a7,v2,n G A,n G D,c7,o4,j4,v9,c O F,f2,e M R,m E J,c K B,g M B,g Q A,e D E,e F R,n G E,b K A,c S S,d M R,d T Q,e D B,b J T,h A S,m B I,c O Q,g L K,h T I,b T Q,a I F,e J T,f L K,g M Q,i R L,h T E,c L T,j5,f L A,f Q S,i M T,j I K,c R G,h A R]),
  ([P E G J,P Q R T,P R S T,P Q S T],[a1,a0,c0,a6,a5,a3,a2,a4,n F O,n G F,b2,c3,b3,b1,e5,f3,b5,a9,a7,v2,n G A,d3,o6,c7,j4,v9,j D B,c O F,b J O,a S Q,g M T,c1,e M R,m E J,g K A,g Q A,g Q J,e L I,c O O,l B D,l B Q,a K J,g M Q,e J T,i4,b T Q,c A J,i O L,f T D,l7,m B I,f G Q,f Q S,g B O,u6,h Q I,i G J,v4,g L Q,g9,d B F,h O R,h F J,e1]), ([N B E M,N A B D,N E G J,P Q R T,N Q R S,P L O R,P J L O],[a1,a0,a6,a5,a3,a2,a4,b3,d4,e6,b5,a7,z1,h O Q,d D R,d6,g8,l L Q,e1,g Q A,g I B,j7,e M R,e3,l D O]),
  ([P G M Q,P B E M,N E G J,P L O R,P J L O,P Q R T,P B D E],[c0,a4,o9,t3,f I R,b D A,c9,a K A,l L G,l L Q,b D F,f O L,b D R,c M M,e T T]), ([N A B D,P J K Q,P Q R T,N Q R S,P F I L,N E G J,P L O R,P E I K],[a1,a0,c0,a6,a5,a3,a2,a4,b2,q5,b1,o9,d4,e6,b5,a7,i9,g S Q,o1,e K R,m B I,f J F,u6,a M D,n G I,c L T,a I R,n G J,f L A,e G J,g8,f Q S,f S F,c9,i F Q,j B Q,l E D,f J A,e1,o5,o3,l S F,h E Q,q2,e F B,f B B,e3,i B B]),
  ([N G J L,P A B D,N E G J,P F I L],[a6,a4,c9,j B Q,v1,o0]), ([P J K Q,N I L O,P Q R T,N Q R S,P R S T,P F I L,N E G J],[a1,a0,c0,a5,a2,a4,b2,q5,b1,o9,g6,e0,a7,d3,g S Q,c K J,m B I,j3,d T B,u6,b E E,n G K,n G L,g8,l L G,l L Q,t3,g Q A,b D F,f G A,g A Q,e M R,b D R,l1,c8,e8,f D J,i Q S])
]
private def rsF17 : List (List Lit × List Cid) := [
  ([N D E G,P A B D,P I O Q,N G M Q,P K Q R,P Q R T,P J Q R,N B D F,N G K L,N E G J],[a1,a0,a3,a2,g5,m5,d J S,d K A,b3,d A I,a7,g O J,l R R,l S F,d6,c1,b B O,d A L,b D K,l B J,t9,i G G]), ([P A B D,P M Q S,N Q R S,P F I L,P Q R T,P Q S T,N G M Q,P K Q R,P J Q R,N E G J,N A B F],[a1,a0,a6,a5,a2,a4,c J S,a B D,b1,e5,e L O,v2,a7,m4,f6,c1,n G O,f7,v1,g B O,o0,z0,j I B,f T R,e L I,m E J]),
  ([P D E G,P K Q S,P I O Q,P Q S T,P F I L,N G K L,P E F K,P B D E],[a1,a0,a6,a3,a2,a4,a9,a7,f J A,c7,l S K,c1,f I O,a S R,z0,l B J,n5]), ([N E F I,P E G K,N E G J,N A B D,P I O Q,N F G Q,P G M T,P B D F,N G M Q],[a1,a0,a6,a2,a4,c3,d I O,n5,a7,m4,l B R,c1,f K D,f L T,i M F,c M I,c M E,e S Q,m6]),
  ([P F I O,P M Q R,P Q R T,P B F J,P I O Q,P E F I,N J K Q],[a1,a2,j I D,l D E,a7,f Q S,h Q M]), ([N J K Q,P F I L,N Q R S,P Q R T,N E G J,N A B F,P Q S T],[a1,a0,a6,a5,a3,a2,a4,e L T,d S J,b T Q,d T A,e B M,w0,b1,e5,e L O,v2,c O G,b5,a7,m4,e J T,o1,c D K,c1,e M E,m A J,g K M,g Q A,c K E,l E E,f6,g S J,y8,c G B,n G Q,d4,n G R,d K A,d K B,g5,d6,l S F,b Q G,e1,f R R,n G S,n2,g J T,c O M,n G T,c O K,v6,f M Q,f O L,m E J,j F R,e L I]),
  ([P F I L,N A B F,P Q R T,P Q S T,P R S T],[a1,a0,c0,a6,a5,a3,a2,a4,n F O,n G G,b2,e G R,f3,c O G,b5,a9,a7,g6,v2,m4,n I A,d3,o1,c K J,c1,n G M,e M M,f I B,g D O,g I T,l A F,l B B,l D M,l E A,a B T,o5,o0,b M E,a T E,f R R,g K M,g K O,c Q A,n0,b A D,l L L,l O F,e G J,e M R,i3,b G R,f B I,f R E,e K J,y8,c9,g9,v5,i A M,f M F,l O B,l O G,c M I,e J D,t4,e T T,l L M,d L L,j O F,e F J,m D R,h9,f D O,q1,c R F,e1,e Q G,e Q Q,i I O,j T F]), ([N D E G,P B E G,P Q R T,N Q R S,N F I L,N E G J],[a1,a0,c0,a5,a4,c9,b3,v2,b L O,d6,d M R,d M T,l J B,l M T,t3,f O L]),
  ([P G M Q,P E F I,P Q R T,P B F I,N Q R S,P B E G,P D E G,P Q S T],[a1,a0,a6,a3,a2,a4,b3,a9,a7,f7,f I R,f O A,i8,d4,e M R,e R K,g E A,l8]), ([P A B D,P B F I,P J Q R,P Q R T,P F O Q,N E G J,P D E G],[a1,a0,a6,a4,b3,f7,v1,i8,c T S,j E S,g E Q,l S F,l8,e R O]),
  ([N A B F,P Q R T,P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,n F O,n G G,n I B,b3,e5,a9,a7,e F T,v2,f2,g7,v6,z1,n I D,n I E,e G J,f Q S,j G T,e J T,n I F,d4,f J A,l R T,l S F,m E J,l B G,e F R,d J I,j E R]), ([P E F I,N D F I,N Q R S,P Q R T,N E M Q,N E G K,N G K L],[a1,a0,a6,a5,a3,a4,g5,z0,d M L,v2,a9,o8,d M R,j G T,a D G,o2,e J T,f B L,i9,l S F]),
  ([N A B D,P D E G,P R S T,P Q S T,P Q R T],[a1,a0,a6,a5,a3,a2,a4,n F O,n G G,n I G,b3,b1,a L G,d4,a9,a7,f7,e L O,v2,m4,a A T,a B E,a F O,f I R,h Q Q,c1,a D G,a G I,e G J,f6,a D B,f I O,a B S,f A L,f D A,f B B,f A O,l E E,i B A,h K T,y8,n I I,g7,l D M,n G R,n G M,w0]), ([P F I L,P D E G,P Q R T,N Q R S,P E F I,P R S T,N E G J],[a1,a0,a6,a5,a2,a4,c L E,b1,e5,e F T,v2,a7,f7,m4,n I B,n I J,g I T,c1,v1,n G M,a F I,c T S,b T Q,c D K,a F G,j E S,e J T,e M E,a B J,l S F,g A E,g B O,e T A,f6,j I B,d E B,e L I,f T R,m E J]),
  ([N J K Q,P A B D,P Q R T,N E G J,P D E G,N F I L,N Q R S],[a1,a5,b T Q,e F T,v2,e J T,o2,n I F,d F L]), ([N G M Q,P E F I,P A B F,P I K Q,P I L O,P D E M,P Q R T,P G J Q,N Q R S],[a1,a0,a5,b Q A,e G J,b2,b3,v2,g B O,d3,l T B,j I A,f A J,d F J])
]
private def rsF18 : List (List Lit × List Cid) := [
  ([P D E G,P Q R T,P R S T,P Q S T],[a1,a0,c0,a6,a5,a3,a4,n F O,n G G,n I G,n I J,b3,b1,a9,f7,e F T,o9,v1,a F I,o0,c T S,a F G,n I K,j E S,a B J,n I L,g S Q,e K R,m B I,e D B,n I M,t3,z2,g A Q,d D M,v6,l M T,d F Q]), ([P E F I,P E G Q,P Q R T,N E G J,P A B F,N M R S,P K M Q,P F I K],[a1,a0,a2,g I L,j B O,b J F,a7,e K J,a T G,l L L,g J E,f G A,t1,h D A]),
  ([P J K Q,P Q R T,P R S T,P Q S T],[a1,a0,a6,a5,a3,a2,a4,n F O,n G G,n I G,n I O,b2,b3,b1,e G R,b5,a9,a7,g6,v2,m4,c9,d3,d6,g S Q,c K J,c1,j1,m B I,e M M,u6,g8,t3,g Q A,g Q B,e M R,i3,g F Q,n I Q,g7,n G M,v5,l D M,g I B,l O B,l O F,l O G,e J D,d E T,t4,f A F,l L M,h9,m D R,g O R]), ([P F I O,P Q R T,N F G Q,N Q R S,N J L O,P A B F,N J K Q,N G K Q],[a1,a0,a6,a5,a2,a4,n G A,b T Q,d I A,e5,d I O,e L O,e M A,a7,m4,e J T,l B J,l D E,o2,c1,f A K,f A D,f E I,g F T,u1,m E J,e F R,e L I,b K S,h T D,g J T,c Q B,h B R]),
  ([P Q R T,P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,n F O,n G G,n I G,n I O,n I R,b3,b1,e5,b5,a7,v2,m4,c9,d K A,d K B,b T Q,d7,d6,c D K,c1,e J T,e M E,b Q G,f I I,g Q A,g I B,g8,f6,g5,g O J,n I S,b J L,d A L,n5,d J E,h D M,g J T,w2,e S Q,j7,e3,d O I,g J I,b K S,m E J,e F R]), ([P F J K,P B D F,N I L O,N F G Q,N E G J,N G K Q,P G J L,P E G K,P R S T,P A B F,P Q S T,N J L O,P E F J],[a1,a0,a2,a4,a B A,n I T,b2,c3,e5,a7,m4,w4,f A K,f E Q,g J I,c1,u1,w2,m E K,e S Q,e I T,m6,g J Q,l B K,d B S,e L I,f D M,i M E]),
  ([N D E G,N F G Q,P A B F,N E G J,N I L O,P E F I,P R S T,P Q S T,P K Q S,N F I O,N G M Q],[a1,a0,a5,a3,a2,d J Q,c9,d J S,h2,b3,b1,e0,a7,n2,d6,g8,f6,c1,d A L,g5,g O K,n J A,b G D,e3,c S O,j7,a B R,e S Q,f A O,a B J,h L A]), ([P B D F,N B G J,P I O Q,P Q S T,N G K L,P D E G,P E F K,P K Q S,N I L O],[a1,a0,a6,b3,a F I,h K T,n G R,d M R]),
  ([P B E G,P E F O,P Q S T,P F O Q,P K Q S,P A B E],[a1,a0,a3,a2,a4,a9,a7,e T A,c7,l S K,c1,j F F,e S Q]), ([N F J K,P D E G,P A B F,P Q S T,P L O Q,N E G J,P F O Q,N J K Q,P I O Q,N I L O,P E F I],[a1,a0,a6,a3,a2,a4,b K M,c T E,d G D,d S J,e E B,e B M,b K D,e D K,e D L,b G D,e D Q,b K K,a E R,h D A,e A L,c D O,d J G,a B R,m D D,f A O,c K E,f F Q,h L A,g S J,f6,a B J,c G B,n J D,a B E,v1,c T S,j F K,n J E,e T D,d D R,d E B,g8,f B G,f F G,h F G,d E L,h B I,m E K,f E E,e E K,i R F]),
  ([P D E G,N E G J,P E F I,N Q R S,P A B F,N I L O,P I O Q,P Q S T,P L O Q,P F O Q,N J K Q],[a1,a0,a2,a4,n J F,d I A,d T A,w0,b2,e5,a7,f7,n2,f A K,g J F,g J G,g J I,a K I,m D I,c G B,m E K,d F L,g A J,g B Q,e I T,j B Q,j I B,l L I,e L I]), ([N B D F,N G K Q,P Q S T,P I O Q,P M Q S,P E F I,N D F I],[a1,a0,a3,a2,d A L,d A I,a9,a7,j I D,l B J,c7,g B Q,c1,i G G]),
  ([P F J K,P B D F,N I L O,N F K Q,P G J L,P R S T,P G Q R,P A B F,P Q S T,N G K Q,N E G J,P E G K,N J L O,P E F J],[a1,a0,a3,a2,n I T,a S L,n J A,b2,c3,b1,e5,a7,w4,f A I,f E M,j L J,u6,b K F,f A K,g J F,g J I,x2,w2,b K E,u1,q7,m E K,d B S,e T M,e I T,h O T,g J Q,i M I,e L I]), ([N E G J,P A B F,N I L O,P E F I,P R S T,P Q S T,N J K Q],[a1,a0,a5,a3,a2,a4,n I T,b T Q,d T A,e B M,w0,b1,e0,a7,w4,e G A,w7,e K A,n2,c D O,n J G,m D D,c9,d K B,d6,h3,c K E,b Q G,a T R,g Q M,g K E,c G B,g Q B,g8,f6,g5,g O K,n J I,n J J,b G D,l D E,b I E,n J B]),
  ([P G J L,P B D F,N F K Q,P A B F,N I L O,N K M Q,N Q R S,P M Q S,P Q S T,P M R T,P E G J,P J L R],[a1,a0,a6,a5,a3,a4,a B A,b L B,e F K,f F A,j M B,e I A,b M L,b2,c3,b3,b1,e5,j D A,a F I,e0,c4,b5,g Q B,o6,c7,y2,v9,g L K,f J O,g L Q,a D R,f6,c1,m E K,w0,u6,w2,e I T,g O K,q7,e T D,g L S,f G S,h K O,e L I,d M R,l B I,l D F,n F S,f A D,h G A,x2,i M I,j8]), ([P B D F,N G K Q,P I O Q,P A B F,N F K Q,N I L O,N K M Q,N Q R S,P M Q S,P Q S T,P M R T,P E G J,P J L R],[a1,a0,a3,n J L,e I A,b3,e5,a9,c S L,d E R,d L R,c7,o4,v9,a B R,c1,y5,m E K,f A O,f A D,h K T,l B J,d M R,a Q O,l B I,i0,d R E,c M E,h L S])
]
private def rsF19 : List (List Lit × List Cid) := [
  ([N I L Q,P A D E,P M R T,P D F I,N G J L,N D E G,N Q R S,N L Q S],[a1,a0,a3,a2,e L I,e D F,b G J,a9,a7,i F K,i F Q,e B A,v4,j M F,f D F]), ([N G J L,P A B F,P Q S T,P M Q S,N A E G,N I L O,N G K Q,P M R T,P D F I,N D E G,N Q R S,N L Q S],[a1,a0,c0,a3,a2,c S D,h3,e G F,b3,f3,d E R,a9,a7,d T Q,h A I,g L K,c7,n J O,w0,c1,f A D,l B I,d F L,h A Q,h4,j G I,a E J,f G G]),
  ([P A B F,N J K Q,P Q S T,P E F I,P R S T,N I L O],[a1,a0,a6,a5,a3,a2,a4,n I T,n J K,e B M,w0,b2,b1,e5,d0,e0,b5,a9,a7,w4,w7,o1,o6,c D O,o4,u3,y2,g L F,v9,a S Q,b A O,g M T,g O K,m D I,c G B,m E K,u0,g K E,b R E,g K O,e I T,j6,n J M,a B E,n J I,n J Q,g L S,j G K,j I O,e L I,f G G,f G R,g B Q,a E J,n F S,h4,d F L]), ([P E M R,P B G K,P A F I,P M R S,P R S T],[a1,a0,a3,a2,f G S,m2,b3,a9,a7,c7,j5,c1,h B G,h F Q]),
  ([N G K Q,P M R S,P G J L,P J L Q,P M Q S,P Q S T,P D F I,P A F I,P J L R,P B F I,P R S T,P B F L,P E F L,P D F L],[a1,a0,a6,a2,a4,n I T,b M L,b3,a7,g Q D,w4,c7,l L I,c1,e F R,h T F,i O D,j F E,n J S,j M B,h D F,d6,h F G,f I O,f E E,d4,i R O,e R J,l8]), ([P M R S,P A F I,P Q S T,P G J L,P J L Q,P M Q S,P D F I,P K Q S,P J L R,P B F I,P R S T,P B F L,P E F L,P D F L],[a1,a0,a6,a5,a4,n I T,n J T,b1,g Q B,g Q D,w4,g3,g F B,g O K,l S K,l L I,f6,e F R,d B J,g5,i O J,f J A,e R O,d4]),
  ([N F I L,P D F I,P Q S T,P G J L,P J L Q,N J K Q,P R S T,N A B F,N B D F,N I L O],[a1,a0,a6,a5,a2,a4,l I J,n I T,f2,a B B,b K A,c S S,e D B,b T Q,e B M,w0,b1,a F G,a7,e G A,a D F,b J T,e K A,c D O,c O Q,c R G,c S B,c E S,m A T,n K A,q7,y2,l L E,v6,e S S,c M L,h B B,j F K,f O R]), ([P D F I,P I L Q,P Q S T,P E F I,P G J L,N J K Q,P R S T,N B D F,N I L O],[a1,a2,n J R,b T Q,d Q Q,w0,a7,c A D,a Q I,n K B,j I B,l D D,g D R,i G M,c G B,g B Q]),
  ([N D F I,N B D F,P Q S T,P E F I,N G K L,P I O Q,P M Q S,P K Q S,N I L O],[q3,n J I,z0,g O K]), ([P G K Q,N G K L,P K Q S,P Q S T],[a6,a4,g F B,g O K,l S K,d B J,g5,f7,f J A,i8,d4,e R O]),
  ([N E G K,N B D F,P F O Q,N G K Q,N G K L],[a6,a4,d K G,j F F,a M B,c T S,a M A,v1,c L S]), ([P D E G,P L Q R,P G J L,P Q S T,P K Q S,P E G K],[a1,a0,a5,a2,c I I,f T T,b M L,b2,b1,e5,c I O,a7,c I F,e6,c7,g A B,l I S,c1,u6,b R J,f T O,f T R,q7,m E K,b S R,e I T,l L I]),
  ([N B D F,P G J L,P Q S T,P D F I,P E F I,N J K Q,P R S T,N I L O],[a1,a0,a5,a2,a4,n I T,n K D,e B M,w0,b M L,b2,b1,e5,e0,a7,e G A,e L J,c D O,m D D,c K E,g S J,c G B,g Q B,f6,n K F,n K G,n K I,d6,v9,g L S,m E K,e I T]), ([P G J L,P D F I,P Q S T,P E F I,N J K Q,P R S T,N I L O],[a1,a0,a6,a5,a2,n I T,n K J,d Q Q,e B M,w0,b M L,e5,a7,w4,w7,a F I,a Q I,f K I,h K T,c7,c D A,c D K,f K J,a K R,f S K,j5,c1,n6,e J I,b J T,f S T,m E K,f Q T,d J I,e E K,f S M,j I O,e F R,d6,j F E,f I O]),
  ([P D E G,P E G K,P F O Q,N I L O,P J Q R,P K Q S,P Q S T,N G J L,P E F I],[a1,a0,a6,a3,a2,a M L,a9,a7,a M K,c7,u3,c1,d D R,f B G,f I O,f T O,h O F,c Q J,d4,m D I,j E S,e R J,e S I,d B F,j A J]), ([N B D E,N K M R,P R S T,P G L Q,P G I L,P M Q S,P Q S T,N G J L,N D E G],[a1,a0,a5,a3,n I T,a F Q,c T T,d A B,e I B,b1,b G J,a9,w4,g3,d B F,v4,g B Q,j I K,j I T,e L I,e A S,j M F,q7,g B R])
]
private def rsF20 : List (List Lit × List Cid) := [
  ([P D E M,P L Q R,P D F I,N D E J,N L Q S,P E I L,P L O Q,P J L O,P B D E,P M R T,P M Q S,P Q S T],[c I L,f J O,j M I,j M J,e D F,i F L]), ([P L Q R,N L Q S,N J M R,P D F I,N G J L,N D E J,P E I L,P L O Q,P B D E,P M R T,P M Q S,P Q S T],[a1,a0,a3,a2,b3,a9,e A A,a7,n K O,i G J,v4,l T F,i F Q,e D F]),
  ([N D E M,N B E G,P D F I,P F L Q,P M Q R,P R S T,N G K Q,N A B F,N L R S,N I L O,P L O Q,N J M R,P I L M],[a1,a0,c0,a3,a2,a4,i G L,b3,f3,a9,a7,f7,b K A,c S S,e D G,i G J,d T Q,d6,b J T,e J K,o4,c O Q,h T F,n J S,b F I,j L T,i L O,h A R,c R G]), ([P E G K,P D F I,P Q S T,P J Q R,P M Q S,P M Q R,P R S T,N A B F,N I L O,N I M Q,N G J L,P E F I,P K Q S],[a1,a0,c0,a5,a3,a2,n I T,g O K,c3,e5,d0,e0,f3,b G J,a9,a7,w4,e G A,d T Q,b A O,c7,n K L,c9,o4,y3,y2,v9,m D I,m E K,u0,g M G,e B A,n K M,f J G,a O A,d K M,a T K,n K Q,e F R,e L I,c B K,n K R,a G E,f J J,f J O,f L L,j I I,j I K,j M D,i R L,c O Q,c M M,h A R,e A I,e T D,c R G,h T B,i M T,j S J,f L A,t9,c L T]),
  ([P D F I,N J K Q,P E F I,P R S T,N I L O,P Q S T],[a1,a0,c0,a6,a5,a3,a2,a4,n I T,n J R,n K K,b T Q,e B M,w0,e5,e0,f3,a9,a7,w4,e G A,b G J,b M K,e K A,d T Q,c D K,c D O,b G R,n K F,c A K,e M E,m D D,y8,c K E,g S J,c G B,n K S,a S R,g5,z0,j F F,n K G,l B M,c Q J,h K T,d J I,f B J,f S K,j F E,m E K,e F R,e D F,l L D]), ([N G J L,P L Q R,P F I L,N D F I,N A B F,P Q S T,P K Q S,P I O Q,N G K Q,P B D F,P E F I],[a1,a0,a3,a2,j B Q,e5,b G J,d L R,a9,a7,c7,y3,y2,v9,c1,m D I,m E K,f J R,e B A,l B J,c O K,c R B,h L I,h L T,h A G,j M F,j5,e T O]),
  ([P J L Q,N J L O,P B D F,P R S T,P E G K,P L Q R,P G J L,P E F J],[a1,a0,a2,a4,g L S,l L I,g J Q,b1,a7,m4,g Q D,d O I,e E G,c1,j7,q7,f M M]), ([P K M T,P B D F,P E G K,P E F J],[a1,a0,a3,a2,a9,a7,c7,g J I,v9,c1,e3,f M Q,j7]),
  ([P L Q R,N G M Q,P B D F,P R S T,P F I L,N D F I,N A B F,P Q S T,P K Q S,P E F I],[a1,a0,a5,n I B,d M L,b2,b1,e5,w7,g3,a T G,f6,z0,n K F,n L D,n L A,m E K,l I S,e I T,n L B]), ([N J K Q,P E F I,P Q S T,P R S T,N I L O],[a1,a0,a5,a3,a2,a4,n I T,n J R,n K T,w0,b1,e0,a9,a7,w4,w7,c O G,d M R,c7,c D O,j B T,c1,m D D,c K E,g Q M,c G B,g Q B,f6,n K E,n K F,n L E,e L I,j I B,l B I,f Q T,h Q I]),
  ([P M Q S,N G K L,P B D F,P B F G,P I L Q,P F I L,P E M Q,P Q S T],[a1,a0,a3,a2,a4,f Q T,a9,a7,g Q B,c7,l B Q,c1,h O R,h Q I,g9]), ([P K M Q,N E G J,P B D F,P E F J,P E G K],[a1,a0,a2,a4,a7,m4,g J E,c1,e3,f M L,j7]),
  ([P K M Q,P A B E,P B D F,P E F J],[a1,a0,a3,a2,a4,a9,a7,g J E,j4,l J D,e3,z2,j7]), ([P F J K,P E F J,N Q R T,N Q R S,N I L O,P J K Q,P K O R],[a1,a0,g J L,g J K,b1,t4,m B I,m E B,w5]),
  ([N L O S,N E G J,P E F I,P L O Q,N G M Q,N I L O],[a1,a0,e D B,b2,j B Q,u6,g8]), ([N E G J,P M Q R,N Q R S,P E F I,P L O Q,N I L O,P J K Q,P D F J,P B D F],[a1,a0,a6,a4,j7,q5,b1,a F I,f O A,i9,f6,n L L,w6,m B I,f M R,l L F,g5,f I S])
]
private def rsF21 : List (List Lit × List Cid) := [
  ([P E G J,P J K Q,N Q R T,N Q R S,N I L O],[a1,a0,a5,a3,b1,e O B,a9,g L I,g L K,t4,m B I,m E B,w5]), ([P B D F,P O S T,N Q R T,P G M Q,N Q R S,P E F I,N I L O,P J K Q,P D F J],[a5,a3,a4,n L O,e0,e O S,a O T,j7,n L M,q1,f M T,m F B,e B D]),
  ([N M Q R,P F I K,P E F I,N Q R T,P O S T,N Q R S],[a2,e M S,m F B,g I L,e K F]), ([N L O S,P J K Q,N Q R T,P E F I,N Q R S,N I L O,P D F J,P L O R],[a1,a0,c0,a5,a2,a4,e D B,w5,n L O,b2,h2,b3,d0,e6,e O B,a7,j B T,o9,d3,n2,c F I,n L L,b J O,n L K,n L Q,n L R,f F M,g A E,g Q K,j O G,c T T,d6,e1,e Q M,l1,e8,i Q T,e D T,m D B,m E B,c6,j A D,e Q S]),
  ([P E G K,P E R T,P D F K,P K M R,P I O Q,N K M Q,N B D F,N E G J,P B F J,P G K Q,P K Q R],[a1,a0,f F I,f M R,f T S,b3,h D A,m5,v6,d6,c O K,e1,l D G,e Q S,i T T]), ([N B D E,N G K L,N I L O,P G M R,P E F I,N D G J,P K M R,N E G I],[a1,a0,a6,a2,a4,c T T,b3,d4,a7,f7,i G F,i8,c1,e R L,f T O,l8,z0,d F L]),
  ([P M Q R,P E F I,P I O Q,P Q S T,P K M R,N E G J,P B F J,N I L O,P L O Q,N F K L,P L O S,N Q R S,P J K Q,P D F J],[a1,a0,c0,a2,a4,c F R,n L M,q5,b3,b1,o9,a7,d A S,i9,g E G,l L F,g S E,w6,m A T,g Q B,f6,n M A,f I S,g5,d6,n L T,d A L,j T L,j I D]), ([P E G K,P B D E,P K M Q,P E Q R,N E G J,N D F I,P K M R,P E F J],[a1,a0,a2,a4,n L I,a7,m4,e1,c1,e Q M,f F D,i Q S,l1,e8]),
  ([P B D E,N E G J,P K M Q,P Q S T,P D F J,P E G Q,P L O S,P E F I,P E Q R,P K M R,N I L O,P G M R],[a1,a0,c0,a2,a4,h2,b3,b1,o9,a7,f I S,n2,c8,d6,n M D,g5,l Q G,l Q T,b D I,f G B,f O M,b D S,j7,f D K,e1,i Q S,l1,e8]), ([P E F I,N I L O,P Q S T,P R S T],[a1,a0,a5,a3,a4,n I T,n L F,h2,b1,e0,a9,w4,w7,m F L,n2,c A R,g S R,n L O,j3,e K O,c I D,b A E,n L K,b G D,b K D,t1,e3,e A Q,b K B,n L S,m B I,b R S,g E G,l L F,b D F,g Q D,b D E,b D R,q7,n M B,b F J,l4,b B T,n M E,c T T,n M A,g A R,l Q T]),
  ([N B D F,P K M Q,P Q S T,N I L O,N E G J,N Q R T,P G K L,P B D E,P E Q R,N D F I],[a1,a0,a5,a2,a4,a G O,e1,b2,q5,b1,e0,a7,d B S,e Q M,d3,f6,g S E,i Q S,a R T,t3,e8,i Q Q,l1,e K F,f G B,m F B,l Q T,w5]), ([P G Q S,P B D F,N E G J,P K M Q,P E G Q,P Q S T],[a1,a0,a6,a3,a2,f O M,b5,a7,j7,g I D,e3,l D O]),
  ([P K M Q,P G K L,P F I K,N Q R T,N I L O,N E G J,P Q S T,P B D E,P E Q R,N D F I],[a1,a0,a6,a5,a3,a2,a4,w4,n M G,b2,q5,b1,e G R,e0,e O T,b5,a7,d3,l O F,f6,g S E,t3,n M I,l Q T,d R B,w5,a R T,m F B,e K F,l M F,l D K,w8,f K F,i G A]), ([P B D F,P J K Q,N Q R S,N I L O,N Q R T,P K O R,P J L O,P D F G,P G Q R,N B E G,N E G J],[a0,a6,a5,f K F,j7,e0,e3,l D Q,n L K,o3]),
  ([P G K L,N E G J,N Q R T,P B D E,N D F I,N I L O,P K O R,P F I K,P Q S T,P L O R],[a1,a0,a6,a5,a3,a4,w4,b2,b1,e5,c G K,e6,b5,l L J,l L S,f6,b D F,g Q B,b D R,n M J,c F F,c G D,e M R,m A T,e L B,c G B,f F M,f O A,g G I,d R B,u6,w5,w0,i G B,n M K,e1,e Q M,l1,e8,i Q T,t4,m D B,m E B,c6,j A D,e Q S]), ([N L O S,N K M Q,P A B D,P B D E,N Q R T,N E G J,N G K L,P Q S T,P G J L,N I L O],[a1,a0,a5,a4,e M S,w5,b2,e0,e O D,v1,u6,g5,l I S,g8,g O K,f F M,j O G,w0,l1,e Q M,e8,i Q T,t4,m D B,m E B,c6,j A D,e Q S])
]
private def rsF22 : List (List Lit × List Cid) := [
  ([P J K Q,P M Q S,P Q S T,N G K L,P B D E,P A B D,P D G M,P F G M,P D F G,P K Q R,P G J Q],[a0,a6,a3,w6,b5,a9,l L F,e R L,i T R,j L I,d B J,e Q S,n9,j T L,i L R]), ([N K M Q,P A B D,P B D E,P Q S T,P D F G,P F I O,P D F K,N G K L,P G J L,N Q R T,N E G J,N I L O],[a1,a0,a5,a3,a4,w4,n M M,e I A,b2,b1,e5,e0,w7,b B A,m4,v1,m A T,m B I,l B E,l D G,b E G,c1,g5,g Q B,a R B,e Q F,l B R,g8,a Q D,n M O,w0,l D E,g O K,a Q Q,l B J,e R T,g D F,i G G,x6,m E K,t9,e I T,j S K,i L J]),
  ([N B D F,N E G J,P B D E,P L O R,P Q S T,P F I O,N G K L,N Q R T,N I L O,P F I L,N D F I],[a1,a0,a6,a5,a3,a2,a4,w4,c L G,e1,b2,b1,e6,d A I,b5,a7,b B A,m4,a A Q,v1,n G L,b E G,c1,g5,a S Q,g K A,d A S,n M Q,b R F,e T G,f F D,g O B,j I S,g O K,l1,m F D,e Q G,c I D,e8,d L J,d E O,i Q S,b D D,e Q M,b D R,b E T,l L Q,m B I,u6]), ([P K M Q,P B D F,P L O R,P R S T,N E G J,N G K L,P A D E,P Q S T],[a1,a0,a6,a3,a2,a4,n I T,q5,b5,a7,m4,w4,c D O,g S E,l J D,c1,g S R,f B I,g F Q,c I D,g5,g9,e9,a S Q,n L I,q1,a T T,m K I,l D O,f K F]),
  ([P L O S,P D F G,P F I O,P B D F,P I O Q,P Q S T,P J K Q,N K M Q,N Q R S],[a1,a0,a3,a4,b1,a9,m A T,m B I,g Q B,l L F,l B R,f K A]), ([N G M Q,P J K Q,N Q R T,P O S T,P B D F,P D F G,P F I O],[a1,a0,a5,a3,w7,e O D,a9,l B R,l J E,f K A,t4,l L F,m E B]),
  ([P D F G,P B D F,N Q R T,P K O R,N I L O,N E G J,P F I O,P Q S T,N K M Q,N G K L],[a1,a0,a5,a4,w4,e M S,e I A,b2,w7,m4,c1,f J R,l B J,n K F,w0,n M T,u6,w5,n O A,b S J,f O A,b S I,n M K]), ([N E G J,N I L O,P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,a4,n I T,n M F,b2,c3,b1,e5,e0,b5,a7,m4,w4,w7,m F L,a L L,o5,o0,d I Q,g7,n5,c A A,c A R,c1,j3,a L K,e K O,n M L,n M R,n M S,e M R,l D G,n O B,a L G,d L R,d L T,g9,g5,a S S,b G T,f L Q,g F R,g F T,g G I,c M I,m E K,g8,e S Q,e I T,u6,m6,q7,m B I,m E I,d B S,g G L,g G B,e J S,l L I,l L T,l O E,e L I,g K E,i M E,i M I,j L J,h O T,e T M]),
  ([N I L O,P Q S T,P R S T],[a1,a0,c0,a6,a5,a3,a2,n I T,n M F,n O D,b2,d0,f3,b5,a9,a7,w4,w7,o5,n5,a S J,o6,c7,y3,j4,y2,g L F,v9,n L O,l B E,a S Q,c1,c M M,u0,b T Q,w0,j6,e J T,c G B,g K E,g O K,m D I,j M D,l B J,e T O,f D F,h Q I,i G G,c O F,d A G,n J M]), ([N K M Q,N D F G,P L O Q,N M Q S,P I L O,N Q R S],[a1,a0,c0,a6,a3,a4,e K I,e M R,b2,c3,b1,f3,b5,d L R,d3,m A T,d L M,u6,l J B,g L Q,f F M,g G I,h D E,i G A,c R L]),
  ([N F G M,N E G J,N B D I,N D F G,P I L M],[a1,a0,a5,a2,a4,v3,i G B,a7,c2,j8,i G D,f F K,e8,l1]), ([N A B D,P G M Q,P I L O,P Q S T,P G O S,N G M O,P A B E,N D F G,N B D I],[c0,a3,j8,i F F,n A R,c L T]),
  ([N D F G,P I L O,P Q S T,N Q R T],[a1,a0,c0,a6,a5,a3,a2,a4,w4,c3,h2,b1,e G R,e G S,a L G,g3,e O T,a O T,f3,d A I,b5,d L Q,m8,a7,c F E,h3,e3,d L M,a F I,c1,c B J,l J B,g Q B,n O F,g F Q,g J E,j4,g Q K,l D O,g9,n2,l O F,f E M,f M B,j M S,c M I,h K F,n O G,w8,l M F,m F B,l R J,n O I,e Q M,x9,i Q S,e8]), ([P B D F,P A B D,P K M Q,P D F G],[a1,a6,a2,e R B,a F I,a7,a A Q,l D O,n L J,d J B]),
  ([N F G Q,P A B D,P J M Q,P K M Q,N E G J,N B D F,P I L M,N Q R S],[a1,a0,a6,a2,a4,e B J,q5,b3,a F G,a7,b B A,f I E,g E A,g S E,l D O,l J D,e O I,t1,l D L,q3,d D K,d6,h D M,f B I,i R A,e R R,l8,f2,w2,h B I,e T E,g A T,d E K]), ([P G Q R,N B F I,P K M Q,P L O Q,P I L O,P A B D,P F G Q,P B F G,P D G Q,P E G R],[a1,a0,a6,a3,a2,f A I,e R R,b D R,a9,a7,f2,f S I,g I T,l5,o0,e8,e Q M,i Q S])
]
private def rsF23 : List (List Lit × List Cid) := [
  ([N B E G,P B F G,N Q R S,P K M Q,P L O Q,P I L O,P A B D,P F G Q,N M R T,P D G Q,N G R S,N E G J],[a1,a0,a2,d E I,d D Q,d D R,b2,b3,e G R,a7,v6,n O M,l L L,l O B,m D F,e J D]), ([P B E G,P A B D,P G M Q,N D G J,P L O Q,P I L O,N B E F],[a1,a0,a4,b3,z2,a A Q,a B J,c M I,h M E,g I T,i8,f2,e R K,l8]),
  ([P A B D,P K M Q,N Q R S,P L O Q,P I L O,N M R T,N E G J,P D F G,P Q S T],[a1,a0,a6,a2,a4,n O K,o2,q5,b1,e G R,a7,m4,a F G,c D L,c F E,f S I,g E A,l J D,c1,c B J,n O Q,g D B,n O L,a Q G,g D L,a Q F,b T D,d E I,n O O,a G G,a K E,d E T,l5,t1,l O F,e8,g J E,b D R,i Q S,c T Q,e Q M]), ([N G Q R,N M R T,N Q R S,P G J L],[a1,a0,a2,l O B,b M L,b2,e G R,a7,e J D,l L L,m D F]),
  ([P K M Q,N E G J,P I L O,P Q S T,N Q R T],[a1,a0,a6,a5,a2,a4,w4,n O J,q5,b3,b1,g3,a7,c F E,g S E,g S G,l J D,c B J,e O I,f8,n O R,d4,f I R,c9,d6,h3,n O S,e1,f O Q,f K F,l D L,l D O,o8,d J B,e3,n L J,h A T]), ([P G M Q,N F I L,N A B D,N E G J,P M Q R],[a1,a0,a4,c3,b3,f O A,g A E,m6,d6,j8,a Q K,a Q J]),
  ([N F I L,P G Q R,N Q R T,N Q R S,P M Q R,N A B D,P I L O,N E G J],[a1,a0,c0,a6,a5,a4,n Q A,b2,q5,h2,b3,b1,o9,d4,g7,e O B,v2,d3,l J E,l J B,o2,t4,b A K,m9,i9,b A J,f I S,f J D,b Q A,l L F,l T B,e K R,m B I,m E B,f J E,j F Q,e F Q,q0,j1,j F T,f K I,a L R,c L R]), ([P G Q R,N A B D,P D F G,P I L O,N Q R T,N Q R S,P M Q R,N E G J],[a5,n Q B,v2,g D O,l D M,e1,f K F]),
  ([N A B D,P M Q R,P I L O,N Q R S,P G J R,P D F G,N Q R T,N E G J],[a1,a0,c0,a6,a5,a3,n Q D,b3,o9,d4,v2,f3,b Q G,b S I,q4,e J T,b S J,a R O,l J B,b G A,m9,b F T,a M M,g7,f J J,j G T]), ([N G Q R,P E F L,N E G J,N Q R S,N I J O,N Q R T,P K O S,P I L O,P G K R],[a1,a0,b R S,b1,m E B,m B I,e J S,e F Q,l O E,j D G]),
  ([P D G J,P B E M,P M Q R,N E I L,P E F L,P I J M,P A B D,N Q R T,P K O S,N Q R S,P J K Q],[a1,a0,a5,a3,h2,b1,v2,a9,g E G,i R M,m B I,m E B,e S D,e F Q,h O G,j I I,c M R,e T J]), ([N G M Q,P A B D,N Q R S,N Q R T,P M Q R,N E G J,P I L O,P G K R],[a1,a0,c0,a6,a5,a4,q5,b1,o9,e M I,e O B,v2,l I T,l J E,l J B,o2,t4,b A K,b L O,d D M,m9,i9,b A J,b A S,z1,f7,v1,b Q A,i8,c T R,d A D,l T B,n Q F,n Q G,d B F,e R L,e R R,l L F,i R B,m B I,m E B,j D O,e F Q]),
  ([N E G J,P I L O,N Q R T,P Q S T],[a1,a0,c0,a5,a4,w4,n O J,n O T,b2,v0,q5,b3,o9,g3,e M R,d3,o2,l T D,g S R,c I D,e9,b O F,b O E,n Q E,n Q I,b S J,f F M,g A E,j O G,b S I,y5,h D B,c T T,d6,c Q A,e Q M,q3,l D M,n F A,a Q G,h M T,a Q F,e R R]), ([P F I L,P D F J,P E M Q,P M Q R,P I L O,N J K O,P L O Q],[a1,a6,a2,l A S,g I T,a7,o5,i G M,f D A]),
  ([P A B D,P I J M,P M Q R,P E M Q,N D E G,P B F G,P I L O,N J K O,P L O Q,N F J L,P D F G,N A E G],[a1,y5,e B L,d A O,n Q K,q3,i G J,a O L,f D A,a O K,h A I,e S D,f2,h O J]), ([N F I L,P I J M,P M Q R,P E M Q,N A B D,N B E G,P D F G,N D F L],[a1,a0,a Q J,c L R,c3,b3,j8,f K I,h Q D,o8,e T J,h A G])
]
private def rsF24 : List (List Lit × List Cid) := [
  ([P Q S T,P R S T],[a1,a0,a6,a5,a3,a2,n I T,n O E,b3,b1,b5,a9,a7,w4,e O D,g3,n O J,n Q J,c7,o2,a S K,o4,y3,u3,j4,g L I,g L K,l7,e M R,t2,t4,m B I,g M B,c A B,m E B,l T B,g J O,g L Q,e F Q,e J S,d E R,n Q L,d4,f J J,i G J,e1,f K Q,n Q M,l A G,l D M,l O E,f K F]), ([P I L O,P F I L,P R S T,P M Q R,N A B D],[a1,a0,c0,a6,a5,a3,a2,a4,n4,c3,f3,b5,a9,a7,j9,l A F,o1,c7,g S E,c L I,g3,b M E,e M T,g D O,g I T,l D M,l E A,g G F,e1,f M G,j R M,l I F,b F T,c M I,b J A,l J B,f A B,g I E,g G I,i D T,l R D,i F T,l T B]),
  ([N G M Q,P B D I,P R S T,P B E M,P L O S,N D F G],[a1,a0,a6,a5,a3,a2,n4,b2,c3,b1,d0,a O T,b5,d L R,m8,a7,j9,x2,c1,g3,g8,f6,d O I,g9,f L Q,f R F,f R G,h K F,q7,u0,m2,j6,j L Q]), ([P B D I,P B E M,P R S T,P M Q R,P L O S,N D F G],[a1,a0,a3,a2,a4,n Q R,c3,b1,d L Q,a7,a J I,b S J,f O A,f T A,m6,q7,y2]),
  ([P B E M,N D F G,P L O S,P R S T,P G Q R,N A B D,P M Q R],[a1,a0,a6,a5,a3,a2,n4,n Q S,b1,b5,m8,a7,j9,c M E,c1,w7,i M F,b J D,j L J,g I E,m2,l R E,q7,g9,g F R]), ([P D I O,N D F G,P L O S,P R S T,P G Q R,N D G K],[a1,a0,a6,a5,a3,n4,b1,b5,j9,c L I,w7,m B I,i M F,i O E,b J D,g G B,g I E,g9,l R E]),
  ([N D F G,P L O S,N A B D,P R S T,P M Q R,P J O S],[a1,a0,c0,a6,a5,a3,a2,a4,n4,c3,b1,a L G,m8,d L T,i F F,a7,j9,h3,c L T,c1,c L I,g3,l O E,n Q T,z1,h Q B,n R A,c M E,m6,x2,b A L,h Q I,g M T,g9]), ([N B E M,P B D I,P R S T,P F I L,P I O R,P M Q R,N A B D,P B D J],[a1,a0,a5,a3,a2,a4,n4,n Q Q,c3,b1,d0,a9,a7,z1,j9,e0,x2,c7,c D A,h Q F,j5,m6,u8,m F L,c1,h Q G,i F S,o6,y2,v9,j D F,w1,j3,h Q I,a G O,g M T,u0,a J S,w5,g9,d R Q,q7,h O R,g Q D,l E L,l E M,l E Q,y7,c R B,h L L,h L O,h M B,j M K,h Q M,f G S,e3,h F Q,h B F]),
  ([P E G J,N F G K,P B D I,P F I L,P L O R,P D F G,P B E M,P R S T,P B D E,P L O S],[a1,a0,a5,a3,a2,n4,b2,b1,d0,e6,a9,a7,j9,o6,y3,j4,y2,v9,c L I,w7,b A O,e M S,q7,u0,m B I,f J G,m2,j6,b F I,j M A,j M E,j M B,e9,l B J,e A A,g O L,j J E,l E G,i F L,y7,c R B,h L J,h A G,e T D]), ([N G J L,N E M R,P R S T,N J K Q,P I O R,N F G K,P B D E,P F I L,N E G J,N F G L],[a1,a6,a5,a4,c9,j B Q,b G I,u5,f J A,n5,o3,l D E,l E I,j L O,l S L,e9]),
  ([P F I O,P M R S,P R S T,N G K L,N J L O,P D F G,N E M R,P K Q R,N A B D,N F G K,N D I O,N G M Q],[a1,a0,a6,a5,a3,a4,n4,b G S,a Q L,c M E,c3,d R I,a9,g Q D,j9,b G R,c L S,l B J,l B R,l L F,u8,e G K,y8,b R T,j M E,f K D,l D E,w1,b F I,g5,l S L,d R K,j I D,e9,g0,o5,j L O,h E Q,h K F,f B E,i E E]), ([P M R S,N E G J,P R S T,P F I L,N G K L,P D F G,P K Q R,N A B D,N F G K,N D I O,N G M Q,P L O R,P B E M],[a1,a0,a6,a5,a2,a4,b G S,e A J,e A K,c M E,m2,b2,c3,q5,b3,d4,e6,e A L,a7,g Q D,h A B,m6,l L F,d R J,n R F,g8,n R G,b J L,n5,d J E,z0,j B T,e S Q,f I O,f M Q,f J G,d6,u0,h7,c R B,j6,j L Q,d O I,h A T,h D D,i E G,h F A,f B E]),
  ([N F G K,N G K L,P R S T,P F I L,N A B D,N D I O,P M Q R],[a1,a0,a6,a5,a3,a2,a4,g9,e A J,n4,c M E,n Q Q,v0,c3,d4,a9,e A L,a7,j9,a S A,a I D,u8,c L I,m F L,w1,d R J,d S B,d S D,n R D,m B I,n R E,m6,f O A,n R I,q7,f M M,l L E,g5,f I S]), ([P F G K,P B E M,P F I L,P L O R,P R S T,N A B D,P L O S,P D F G],[a1,a0,a6,a5,a3,a2,n4,b2,b3,b1,d0,d4,i F G,e6,b G D,b G F,a7,j9,a S R,a T S,c7,c L I,f J G,c1,f I O,f J R,g D B,g D D,g D F,i G G,e1,e M R,q7,u0,d6,i F L,f J J,f J M,j6,j J E,j M B,e A A]),
  ([N D I O,P F I L,P R S T,P M Q R,N A B D],[a1,a0,a6,a5,a4,n4,c M E,n Q Q,v0,c3,b1,d4,j9,a S A,e0,a I D,a R S,u8,m F L,w1,d R J,d S B,d S A,d S D,n R D,n R B,n R K,n R E,n R J,m6,f6,f O A]), ([P G M Q,P B E M,P M Q R,N E G J,P M Q S],[c0,a4,o9,t3,f O A,b D A,c M M,e T J])
]
private def rsF25 : List (List Lit × List Cid) := [
  ([N M R S,P B D F,P J O Q,P D F G,N G M Q,P F J K,P J O S,P G J O,P L O S],[a1,a0,a6,a2,l M L,b1,a7,f K A,q7,l D A,g J F,d J E]), ([N B E G,P B E M,N F G K,P M Q R,P R S T,P D I O,P J O S,P L O S,N E G J,N A B D],[a1,a0,c0,a6,a5,n4,c M O,d D T,n R B,b3,b1,o9,d4,j9,a B Q,e T J,h J R,c L I,e G A,w7,e M J,g3,d T O,a M D,m B I,n R M,c L T,f6,a F L,d E B,d6,e1,j7,e3,n R O,e T M,f B E,j M E,a L F,l B J,i B E,i0]),
  ([P B D F,P F J K,P R S T,N G K L,N E M R,P K Q R,N F G K,P D F G,N G M S,N E M S,P D I O,P M R S],[a1,a6,a5,a2,a4,n4,n A O,b G E,b G S,a G J,b S R,a F I,a7,j9,m F F,e L O,e M I,v2,b G R,l L F,b K F,f K K,f L A,u8,m F D,b F M,y8,b T Q,l S T,o2,b K E,i M G,i O B,w1,i L T,j L S,e J T,e J S,w5,a G E,i M J,j L R,j M D,l E K,l E S,a G D,e R D,c Q G,d J E,f K D,n R Q,l B L,l S L,f M R,l I E,g5,i E B,h E Q,f B E]), ([N F I O,N G K L,P B D E,P F I L,N E G J,P D I O],[a1,a0,a6,a2,a4,i0,b3,n5,a7,m4,a Q O,z0,c1,d6,f I O]),
  ([P B E M,N F G K,N A B D,P R S T,P F I L,N E G J,P M Q R],[a1,a0,a6,a5,a2,a4,n4,n Q Q,n R L,b2,q5,b1,d4,a7,j9,e0,c A A,g S E,u8,c L I,w7,e M T,w1,n R M,e J S,w5,i O Q,f6,m B I,n R B,n R Q,n R S,a F J,l B J,b R T,f L D,f M R,i F R,g5,z0,e1,a M M,f I S,f I T,o5,b R I,l L F,q7,e I K,l D E,f D E,l R F,n R R,f D G]), ([N B E M,N E G J,P M Q S,P D K M,P D F G,P J O S,P L O S,N A B D,P D I O,P R S T],[a1,a0,c0,a6,a5,a2,a4,n4,b3,b1,o9,d4,a7,z1,j9,h O Q,c D A,c M M,d D T,c L I,w7,e M J,g3,d6,l O E,m B I,e1,f K F,j7,h O R,l D S,e3,b K F,b K E,b K Q,h O T,h Q A,i M J,a R A,l E T,c M G,g Q D,q7,n R O,i E A,j R Q,f A B]),
  ([N E G J,P F I L,P R S T,N A B D,P M Q R],[a1,a0,a5,a2,n4,n Q Q,n R L,b2,q5,a7,j9,c A A,g S E,u8,w7,m F L,e M T,w1,i Q D,j3,e J S,w5,n R B,n S A,n R K,n R T]), ([P B E M,P F I L,P L O R,P D I O,P E G J,P R S T,N A B D,P L O S,P D F G],[a1,a0,a6,a5,a3,a2,n4,n R K,b2,b1,d0,d4,e6,a9,a7,j9,o6,j4,y2,v9,c L I,w7,b A O,e M S,q7,u0,m B I,f J G,m2,j6,b F I,j M E,j M B,l B J,e A A,i0,j J E,a Q O,i F L]),
  ([N F I O,P J L R,P R S T,P F I L,P L O S,N B E M,N G K L,N A B D,N A F I,P D I O],[a1,a0,a6,a3,a2,i0,b1,d4,a9,a7,a Q O,h G K,n R S,c7,j5,i F R,a A T,y2,c1,c O K,q7,h Q B,h L T,d2,j M B,v4,f J M]), ([P F I L,N A B D,P R S T,P M Q R],[a1,a0,a6,a5,a3,a2,a4,n4,n Q Q,n R L,n S B,b2,b3,b1,d0,d4,a9,a7,j9,e0,c A A,o6,y2,v9,u8,c L I,w7,m F L,g M T,u0,w1,n L O,j3,j6,e J S,w5,b T Q,i Q B,q7,n R B,e J T,g Q D,n S D,b S J,h Q F,h A S,n S E,l B E,l B R,l D E,j M D,h O R,f J M,c L Q,i G M]),
  ([N E G J,P D F G,N A B D,N Q R S,P I L O,N B E G,N Q R T,P M Q R],[d E A,n Q E]), ([P D F G,N D E M,N F I L,P M Q R,N A B D,N B E G,P E M Q,P I L O,N Q R S,N Q R T],[a1,a0,a5,a3,a2,n S G,b3,v2,a9,a7,c7,g M B,l T B,i G J,n Q M,a Q K]),
  ([N D F G,N A B D,N F I L,P M Q R,P L O Q],[a1,a0,a3,b2,a O T,d L R,b J I,d O I,g L Q,g8,n Q A]), ([P I L O,N E G J,P R S T,N A B D,P M Q R],[a1,a0,a5,n4,n Q Q,q5,j9,c L I,g3,n Q B,o2,b T E,l O A,l S R,e I M,c I G]),
  ([N G J Q,N I L O,P I L R,P A E G,P M R S,P R S T,P D F I,N E G K,N G K L,N E G J],[a1,a0,c0,a6,a5,a2,a4,c B M,n O E,g5,q5,b3,o9,a7,u5,j9,b O A,d S E,j F A,e G A,j E S,n K G,c Q J,h K T,h E Q,f A O,f B E,a B K,i E J,c M S,h A M,i E F,d K M]), ([N A D E,N J K Q,P F O Q,P B D E,P A F I],[a1,a6,a2,e B M,c Q J,a7,h B K,j F K,f J G])
]
private def rsF26 : List (List Lit × List Cid) := [
  ([N E G J,N A B D,P R S T,P M Q R],[a1,a0,a6,a5,a2,a4,n4,n S B,n S K,q5,h2,b3,b1,d0,d4,a7,m4,j9,g7,n Q A,c S S,d M R,e B T,e D B,e D D,c1,c L I,e G A,h A S,h D F,d6,f6,m E A,f7,f I O,f I S,f J A,f J J,l L E,l L F,l R T,j G T,q7,n S M,u0,e J T,h E Q,e D G,f B E,n S L,i E K,h K S,h K T,d K M,c L S,j J O,i Q A,l S L,i E D,e9]), ([N B E M,N J K Q,P F O Q,N A B D,P D F I,P B D J],[a1,a0,a3,a2,e B M,a9,a7,h Q F,j5,i Q A,h K T,c L S]),
  ([N I L O,N A B D,P E G J,P R S T,N F I L],[a1,a0,c0,a6,a5,a3,a2,n O E,c S S,d M R,e D B,e D D,b3,b1,d0,d4,f3,a9,a7,j9,h A S,m E D,d T Q,y3,y2,v9,c L I,e G A,g L L,q7,u0,b T Q,n S Q,e D G,e J T,a G A,m2,f L M,j L T,j M D,j A I,h J S,c L T,c L S,f L A,i O A]), ([N A B D,P M Q R,P R S T],[a1,a0,a6,a5,a3,a2,n4,n S F,n S O,d4,a9,a7,j9,n S R,y3,c L I,g3,o2,n S J,l7,f J J,n S I]),
  ([P E G J,P J K Q,P A B D,N Q R T,N Q R S,P M Q R],[a1,a0,a5,a3,a2,n L O,e O B,v2,a S M,a9,a7,f E S,f T L,g L I,l7,c7,t2,g M B,c A B,l T B,g J O,g L Q,d E R,d L R,n Q L]), ([P B D E,P D F G,P I L O,P R S T,P A B D,P M Q S,N E G J],[a1,a0,c0,a5,a2,a4,n4,q5,b3,o9,a7,v1,j9,m0,m9,d6,c L I,g3,e M S,l J B,f F M,j R Q,l O I,y5,e Q R,q3,i T S,l D M]),
  ([N G K R,P G K Q,N Q R S,N Q R T,N Q S T],[a1,a0,a3,b R R,a9,l R K,l O A,c I G,e I M]), ([P I L O,N E G J,P R S T,P M Q R,P G K R],[a1,a0,c0,a6,a3,a2,a4,n4,n S K,q5,b1,o9,b5,a7,j9,c F E,g S E,c L I,c B J,e M T,n Q I,f F M,g A E,g G I,h A O,c T T,n O G,n T A]),
  ([P G M Q,P J K Q,P K Q R,P R S T,P A B D,N E G J,P M Q S],[a0,c0,a4,o9,f F O,g A F,j R Q,l1,c8,e8,f D L,j A D]), ([P B D E,P K M R,P R S T,P J K Q,P A B D,N E G J,P K Q R,N G M Q],[a1,a0,a5,a2,a4,n4,g T R,b2,q5,b1,a7,m4,v1,v2,i9,c1,c9,f6,w6,g8,g5,e I R,f F E,m E D,l1,j R O,e8,e Q R,j A B]),
  ([P J K Q,P M Q R,P R S T],[a1,a0,a6,a5,a3,a2,a4,n4,n S S,h2,b1,a9,a7,j9,i9,g S E,u8,c L I,g3,w6,e M T,w1,n S T,n T B,b A E,n T D,w5,m B I,g E G,l L F,n T E,g Q D,f6,q7,n T F,o0,n M A]), ([N A E G,N B D E,P R S T,N E G J,P M Q R,N G M Q],[a1,a0,c0,a6,a5,a2,a4,n4,a E B,c S D,c S E,m5,n S O,b2,b3,b1,d0,o0,c T Q,a7,j9,b L O,f7,c1,u8,w7,g3,w1,l J B,g8,f6,w5,c S K,c S G,f T O,f T R,q7,u0,g B R,j6,b F I,j L Q,j I D,u1,h D A,c O K,h J T,v6,j A F,h O F,e S G]),
  ([P E G K,N J L O,P E J K,N B E F,N F I O,P J Q R,P G J Q,P D F J,P A B D,P M R S,P R S T,P D E K,P A E G,P D E G],[a1,a0,a6,a2,a4,a M K,f F B,b2,b3,d0,a7,m4,c1,e R J,f B G,f F G,h F G,a D G,u0,f E F,a D F,j6,j A J,j A G,l8,u1,c O K,w2,h B I,e T D,j A F,d E L]), ([N D M R,P D E J,P A B D,P D G M,N G K L,P R S T,P E J K,P G K Q,P K Q R],[a1,j A E,b R T,j A K,e9,d B J,l S L,e R O]),
  ([N E G K,P M R S,P E J K,P R S T,P A B D,P D G M,N G K L,P K Q R,N B D E,N I L O],[a1,a0,a6,a5,a2,a4,n4,d E B,b3,o0,c T S,a7,j9,z0,e G A,c S S,d F L,j F F,h J T,n T K,e S G,f E F,h O I,h F D,h B B]), ([P M R S,P G J Q,N G M Q,P R S T,P A E G,P D E G,N B D E,P M Q R],[a1,a0,a6,a5,a2,a4,b O T,n4,n S S,n T G,b1,a F I,o0,c T Q,c T S,a7,a E F,f7,j9,b T Q,d7,a F G,c1,f G S,i8,e G A,w7,g3,e K A,b F I,j F K,f6,o2,j L R,j I D,j J G,n T L,d A R,d A E,f F I,h F G,a M K,n T J,f E F,e R J,l I S,j A J,d B F])
]
private def rsF27 : List (List Lit × List Cid) := [
  ([N B D E,N G M Q,P R S T,P M Q R,N E G J],[a1,a0,c0,a6,a5,a2,n4,n T G,m5,n T I,q5,b1,o9,o0,c T S,a7,j9,b T Q,u8,e G A,g3,e K B,w1,j E S,f6,o2,n T M,w5,l M M,q7,g E B,n M A]), ([P K M R,P B D E,P K Q S,P R S T,P A B D,N E G J,N G K L],[a1,a0,a6,a5,a3,a2,a4,n4,b3,b5,a7,m4,v1,j9,c1,g5,d6,w7,g F R,f F E,g9,l1,y5,e8,d A L,j A B,l B J,e Q R,j R O]),
  ([P G K Q,P D J K,N G K L,P A B D,P K Q R,P B D E,P R S T,P M R S,P K Q S],[a1,a4,b R T,v1,g Q D,g5,g O L,j M E,j R O,e9,f G S,e Q R,i T D,j A A,h F J,d B J]), ([N F G K,N A E G,P A B D,N D F I,P I O Q,N G K Q,N G K L],[d M E,l B J,y5,d A L]),
  ([P D E M,P E K R,P G J Q,P J Q S,P R S T,P F G K,P A B D,P B D E],[a6,a3,n9,t9,b5,j S L,j L G,l M B]), ([N A E G,P M R S,P A B D,P R S T,P J Q S,P B D E,N G K L,P K Q R,P K Q S,N J L O,N E G J],[a1,a0,c0,a6,a5,a3,a2,a4,n4,h A J,c S E,c S F,l1,b2,b3,d0,f3,b5,a7,b B A,j9,e8,x6,d6,o1,c1,b E G,w7,n T R,g K Q,e Q F,n T S,g F T,u0,j6,i R T,i S M,n T T,i G G,i S D,d A G,f G S,h F I]),
  ([P F G K,N J L O,P J L R,N E M R,P A B D,N D E K,P A E K,P R S T,P J Q S,P G J Q],[a1,a6,a3,a2,b G D,b G F,b5,a7,j L G,c7,l M B,c1,f G I,f E I,i R T,x6,e R T,x9,a Q Q,j L F,a Q R,d O I]), ([N G M Q,N E G J,P R S T,P M Q R],[a1,a0,a6,a5,a3,a2,a4,n4,n S O,n T G,n T O,b2,b3,b1,d0,b5,a7,b B A,m4,j9,b T Q,d7,w0,a A Q,v1,b E G,c1,u8,w7,e M J,g3,e K B,c9,d K A,d6,e Q F,w1,f6,o2,g8,g5,n T Q,w5,e S Q,q7,a I I,o A A,a E D,a E F,f F G,f F I,f G S,u0,j6,o A B,l B J,l B L,d A L,d D L,j7,j L Q,d O I]),
  ([N E G J,P M Q R,P R S T],[a1,a0,c0,a5,a2,a4,n4,n S O,n T G,o A D,b1,o9,a7,j9,b S J,f F M,g A E,c D K,u8,g3,g Q D,l1,c T T,e M G,w1,o2,e8,j R Q,w5,e Q R,q7,j A B]), ([N B D G,P B F J,N D G J,N F I O,N A E M,N G K Q],[a1,a0,a2,d B G,d B L,b3,a7,l8,c1,c O K,h G B,h B M]),
  ([N G K Q,P D I L,N G K L,N L R S,N G M R,P A B D,N A E M,N D E M,P I O Q,N F G K,N A E G],[a1,a0,a3,a2,l B J,n T S,c3,a9,e A L,a7,a Q I,v4,i G M,t1,o A F,e R J,h F J,i F R,i T B,e D G]), ([P E M R,P D F K,N J K Q,P A B D,N L R S,N G K L,P B D E,P R S T,P M R S,N F G K,N A E G],[a1,a0,a5,a3,a2,a4,n9,n4,f G S,j T M,a Q B,d Q Q,d7,w0,a9,a7,g Q D,j9,e Q S,y5,h G G,w7,g3,x7,o2,d B S,o A G,j A A,n T R,d B J,a Q Q,h F J,l D E,i T B,d A L,e D G,i F R]),
  ([N F G K,P B D E,P A B D,P R S T,P E G J,N J K Q],[a1,a0,c0,a5,a3,a2,a4,n4,e Q B,d7,b1,d0,a S M,f3,a9,e A L,a7,j9,h3,o6,b B J,o4,y2,v9,u8,w7,g3,m F L,a T R,e Q F,u0,w1,g M T,o2,g K A,g9,d T Q,j3,w5,y5,q7,d A S,o A I,j M A,j M E,j M K,e9,n T S,i F M,e D G,j L T,h A O,d B S,i R S,i S A,j S L,t9]), ([P D F I,P B D E,N I L O,P E G J,P A B D,P R S T,P F G K],[a1,a0,a5,a3,a2,v0,c3,b1,d0,e0,a S M,b G D,a7,a Q I,g J I,j D E,a Q R,i G M,u0,e Q F,a Q Q,e Q G,n9,t9,e R T,j J G,j L O,a I D,i F M,e9,d B S,e D G,j S L,i R S]),
  ([N E M R,N D F I,P A B D,P I O Q,P J Q R,P E G J,P J L R],[a1,a0,a3,a2,j M D,a9,a7,d M A,l B E,o4,d A L,y5]), ([P B D E,P E G J,P A B D,P R S T,N J K Q],[a1,a0,c0,a6,a5,a3,a2,a4,n4,o A J,b T Q,b2,b1,d0,f3,b5,a9,a7,j9,o1,c7,y2,v9,u8,e K A,w7,g3,c1,u0,w1,o2,j6,w5,o A K,q7,o A L,g K Q,n9,f G S,i G G,h G F,d A G,d L R,h D G,h F I,g L Q,i S M,x6])
]
private def rsF28 : List (List Lit × List Cid) := [
  ([N D F I,N B D E,N G M Q,P M R S,P R S T,P A B D,P J Q R,P E G J],[a1,a0,a6,a5,a3,a2,n4,b1,a F I,o0,a9,a7,j9,d A I,d A L,d A M,o6,c7,w7,g3,j S A,c1,j I D,l B R,g M T,b F F,g B R,h M F,i G G,d E T]), ([P E M R,N J K Q,N B D E,P D G K,P D F J,P M R S,P R S T],[a1,a0,a5,a3,a2,a4,f G S,m2,g B R,n4,e B M,a9,a7,z1,j9,c7,i G M,v4,a F K,w7,c1,t1,l8,l D E,h G B,c O K,h B M]),
  ([P M Q R,P R S T],[a1,a0,c0,a6,a5,a3,a2,n4,n S S,n T G,o A E,b2,c3,b1,d0,f3,a9,a7,j9,b T Q,o A M,o6,c7,y3,u3,y2,v9,u8,w7,g3,e K A,o0,b A O,c1,a F K,c T T,u0,w1,g M T,o2,j6,d B J,d T Q,w5,a R G,a R L,q7,e R T,g F I,b S J,o A O,a Q I,o A Q,b F I,j L T,j M B,j I D,e D G,d E R,e A A,j J E,d A D,f B O,h A I,c O K,h L F,h L K,i R R,h O I,e S D]), ([N E M R,N Q R S,N Q S T,N M R S,P E M Q,N M R T],[a1,a0,a6,a3,a2,a4,j R T,b5,a9,a7,j O J,j R S,x5,l R T,e B F,c G I,j L I,e I M,l M J]),
  ([N B D E,P R S T],[a1,a0,a6,a3,a2,a4,n4,o A R,b2,b3,d4,o0,a9,a7,j9,d3,c7,t0,c L I,d T M,e G K,e M F,e M S,m F D,f8,x5,g I F,g E A,j4,o A S,e J L,m5,b D D,l O D,i R A,g A S,e R R,l R B,l8,e K K,d F J,g I L]), ([P A B D,P R S T],[a1,a0,a3,a2,a4,n4,o A R,o A T,b2,c3,a9,a7,j9,a A Q,d3,t0,c L I,d T M,e G K,e M S,m F D,f8,x5,z2,f I E,j4,o A S,x7,d D R,b D D,x4,n O S,b D R,e Q M,i Q Q,i Q S,e K K,e8,l R B,l1,f G D]),
  ([N A B E,P R S T],[a1,a0,a6,a3,a2,a4,n4,o A R,o A T,b2,b3,b5,a9,a7,j9,d3,t0,c L I,d T M,e G K,e M S,m F D,f8,x5,f I R,j4,o A S,c M O,c9,d6,b D D,n O S,j1,f O O,l R B,e K K,g I L,l D K,c M I,f M B]), ([P R S T],[a1,a0,a6,a5,a3,a2,a4,n4,o A R,o B A,o B B,c3,b3,e G S,b5,a9,a7,j9,a A M,c7,t0,u8,c L I,d T M,e G K,e M S,g3,m F D,c1,f8,w1,z2,f B I,g E A,j4,g F Q,o A S,d2,d D R,m6,d6,b D D,f L B,n O S,j8,c M E,e1,b D R,j7,e3,l D O,f K F,g9,n R A,l R L,w5,j R L,i Q R,f D L,a O M]),
  ([N D E Q,N Q S T,N L O R,P D I L,P K M Q,P D I K],[a1,a0,a3,a2,i Q Q,a9,a7,e K E,e K F,m0,c J J,m F E,e O O,e L F,i Q R]), ([N O R T,N D F G,P D I L,N L O R,P G K L],[a1,a0,a6,a3,b8,e L F,e G S,b5,e7,i J E,l R I,g G S]),
  ([N Q S T,P G K L,P D I K,N M Q S,P D I L,P B D F,P F G Q],[a1,a0,a6,a5,a3,a2,b8,b1,d0,e G S,b5,c2,c4,l R L,g I A,f K G,l L S,o B F,m F E,e K E,l K A,i G A,w8]), ([N D F G,P I L O,P B D G,P D I L,P G M Q,P Q S T,P A B E,P G R S,P I L M,P I L R],[a6,a5,a3,a2,i G B,i S G,b5,c2,j Q R,w8,f A A,i K F,h T T]),
  ([P G K L,N B E M,P F J L,P F G Q,P B D F,P A B E,P B D G,P D I L,P G M Q,P G I O,P D I K,N M Q S],[a1,a0,a6,a5,a3,a2,a4,b8,o B G,b M K,b2,b1,d0,e G S,b5,a9,a7,c4,b J I,l R Q,g I D,c D A,g I A,l R A,l L L,l L O,l L S,n7,e O A,c B L,c B O,o B I,q1,h T Q,l E L,f A A,j R E]), ([N E Q S,N F G M,P F J L,N K Q S,P F I O,P M R S],[a1,a0,a2,a4,b8,b2,b1,d0,j R E,l E M,l E Q,y4,j6,m B L,m A Q,e I O,j R B,l A Q]),
  ([N B E M,P F J L,P G J L,P A B E,P F I O,P J K Q,P F G Q,P B D F,P G O Q,N F G K,P B D G,P D I L,P G M Q,P G I O,P D I K,N M Q S],[a1,a0,c0,a6,a5,a3,a2,a4,b8,o B J,b K D,b M L,b2,b1,d0,b0,f3,a7,c4,g9,l A D,g I A,q1,f K E,f K G,h T Q,l L L,l Q Q,e T S,e O A,o B K,f A A,l R M,m E D,m E E,w1,e I R,e J B,e M Q,l A Q,l F F,l Q M,j O F,l R O,e L M]), ([P E Q S,P F J L,P B D F,P F G Q,P G M Q,N F G K,P D I K,N M Q S,P D I L,P B E M,P A B E,P B E Q],[a1,a0,a5,a3,a2,b F L,f A A,b2,b1,a9,a7,c2,e T Q,o B G,e T I,g9,m I R,q1,f K G,l A Q,l Q O,e I R,m D J])
]
private def rsF29 : List (List Lit × List Cid) := [
  ([N A B D,N D F I,P K M Q,P A B E],[a1,a0,c0,a6,a5,a3,a2,a4,b8,e1,c3,h2,d0,e G S,f3,b5,a9,a7,c4,n L J,a O Q,c7,c D O,j4,m0,l J D,l J I,a L Q,n2,d J B,o3,c L T,c1,b A E,t3,z2,d K R,n5,l D O,g F Q,b D A,d D O,d D R,m6,g I A,c M B,j8,l L L,o B L,e O A,a K A,o B M,j R I,o B K,q1,j Q M,g9,l Q I,l R Q,n7,j Q R,i S G]), ([P G K L,P D I L,N D E M,N E Q S,N G M O,N G Q S,N G Q R],[a1,a0,b8,b1,d0,l L S,l K A,l R A,e7,n7,j R K,c B O,i I S]),
  ([N L R S,P D I L,N D E M,N E Q S,P G J L,N G Q R,P E G K,N F G K,P F I L,N G M O],[a1,a0,c0,a2,a4,b8,b M L,b2,b1,b L O,a7,n7,l L L,l E G,l J R,e O A,j R A,j R E,m E G,e I R,l L G,c B O,e7,i I S,j R K]), ([P D I L,N E Q S,N D E K,N D E M,N K Q S,N F G K,P G J L,N B E G,P J M Q,P A B D,P B D E,N D F I,P F G M,P G M Q],[a1,a0,a6,a5,a3,a2,b8,b I K,b M L,b2,b1,d0,e G R,b0,b G K,a7,c2,c4,j Q M,j Q Q,w8,g I A,l O M,o B Q,d E B,d E T,g9,h T M,a Q E,e R A,i Q F,a Q D,a Q T,q3,d A L,e Q Q,e R K,e S A,o B R,d B J,c F K,l Q A,m A Q,j R A,d D F,e J B,l E I,m E E,y4,e S L,l9,e I O,i I K,i J A,j R J,j T G,e A M,m D T,j B M]),
  ([N G K L,P I L R,N F G K,N D F I,N E Q S,P K R S,P A B D,P F G M,N B E G],[g9,d E B,e R A,j R A,q3,l E G]), ([N E Q S,P F G M,P A B E,P K M Q,P B D E],[a1,a0,a6,a5,a3,a2,a4,b8,a A O,b2,c3,h2,b3,b G K,b G L,b5,a9,c F L,a7,c4,d3,b B B,o1,j Q M,w8,c1,c D O,j4,l J D,b F Q,b E G,g F Q,c D L,l O Q,b A E,z2,f B I,f E J,j G R,j M Q,f B R,d D M,d D O,d D R,m6,d6,e G L,x4,o B O,j Q T,e Q G,o B S,d B S,d B T,b M E,l L B,l J R,e7,b L I,j R K,l O L,i I R,f1,e K T,o B T,b Q L,y6,f0,i I T,e8,e S A,x9,a Q T,n L J,a8]),
  ([P F G M,P B D E,P A B E,P K M Q],[a1,a0,c0,a6,a3,a2,a4,a A O,o D A,b3,f3,b5,a9,a7,j4,l J D,f B I,f E J,d6,o B O,e Q O,i Q F,i Q S,d A G,e8,n L J,x9]), ([N D F G,P A B D,N E G J,N F G M],[a1,a0,a5,a2,a4,v3,a7,c2,i G D,f F K,e8,l1]),
  ([N D E Q,N D E G,N B D I,P K M Q,N F G M,P A B D],[a1,a0,a5,a3,a2,a4,b8,h3,b2,b3,b1,d0,a9,c F L,a7,c4,d3,c7,j4,i Q S,j G D,l J D,x4,c1,c Q L,d6,o D D,e8,a A L,n O K,l1,z2,q3,f F D,f F K,f F T,d E B,h9,l L S,d B S,c B O,o B E,n7,f G B,l R A]), ([P B D E,P A B E,P K M Q],[a1,a0,a3,a2,a4,b8,a A O,o D B,c3,b3,b1,d0,a9,a7,c7,c D O,j4,m0,l J D,c1,t3,z2,f B I,b D A,d D R,m6,d6,h3,o B O,e Q G,o D D,o D E,n O K,e Q M,e Q O,e Q Q,q3,d A L,j O I,j R G,j R I,e O A,j R E,o B K,l E L,l E M,n7,y4,m A Q,l9,j R B,e E F,e B B,h9,j R K,e L F,i J A,m F E,j T B,l Q R,l R A,d D F,d E B,l1,f F D]),
  ([P A B E,P K M Q],[a1,a0,a6,a5,a3,a2,a4,b8,o D F,b3,b1,d0,a9,c F L,a7,c4,o0,c T Q,c7,c D O,j4,m0,l J D,g J E,b B B,c1,c D L,m5,t3,z2,t1,e T E,f7,f B I,f T M,g A D,g A O,v6,d E K,d E B,g A T,l K A,l L S,h B I,e7,f2,c O K,g B K,g J D,j E J,c B M,e L F,n7,m F E,l R A,g A R]), ([N I L R,P G K L,P B E G,P G M Q,N M Q S],[a1,a0,c0,a6,a5,a3,a2,a4,b8,b1,d0,e G S,a9,c2,t3,n7,c4,b Q M,b L M,f M T,l R A,f O K,b M A,l K A,f O M,l L S,b M I,e O J,m F E,e7,c J A,e L F,l R I,c I T,c B I,f O J,d R G,e D I,i I D,g I S,f B I,o5]),
  ([P F I L,P G Q S,N A B E,N E M O,P I L O,P L M Q,P I L M],[a6,a3,j E J,l D L,b5,c M I,f M D]), ([P G Q S,P I L O,P K M Q,N E M O,P I L M,N O Q S],[a1,a0,a6,a3,a2,a4,o D G,b3,a9,a7,f S I,g E A,j4,m0,l J D,c M O,t3,f O M,e O J,e O O,o D J,b J G,g7,o3,h L A,g J E,n O Q,e3,d4,f I R,d6,h3,o8,f O Q,h A T]),
  ([P E J K,N F I L,P K M Q],[a1,a0,a6,a3,a2,a4,o D G,h2,b3,g7,a9,a7,n2,f G E,f O Q,g A T,j4,l J D,g J E,a D S,e3,w2,h A T,f2,o8,h J T,d6,f I R]), ([N F I L,N J O R,P K M Q,P F L R],[a1,a0,a6,a3,a2,a4,o D G,o D L,b3,g7,a9,a7,h3,f I E,g E A,l J D,f7,h D M,f I R,i8,w2,d4,f2,e R K,l8])
]
private def rsF30 : List (List Lit × List Cid) := [
  ([P G K L,P K M Q],[a1,a0,c0,a6,a5,a3,a2,a4,b8,o D G,b M K,b1,d0,e G R,b5,a9,c F L,a7,c4,b L O,b Q M,c D A,j4,m0,l J D,b M R,c M O,t3,z1,f M T,o D I,f O K,l K A,l M F,l L O,l L S,c J J,c B L,c B O,e7,f Q O,o D K,l Q L,l Q S,e F S,o D M,j E J,h9,c M I,f L R]), ([P K M Q],[a1,a0,a6,a3,a2,a4,o D G,o D O,b3,a9,a7,c7,g E A,j4,l J D,c1,c M O,f M L,g5,f7,f B I,f I R,i8,a D G,o5,d4,a D F,z0,e R K,w2,l8,f2]),
  ([P D E G,P G M Q,N A B E,N F I L],[a1,a0,a6,a5,a3,a2,a4,b8,d1,b3,d0,a9,a7,f7,f B I,f I R,g A F,c4,u3,i8,a D G,c Q I,d4,e M T,m B A,c M O,a D F,o8,e R K,e F S,h T K,w2,j J K,e S K,e S L,f2,j A Q,l8,e K D,j B L]), ([P J K O,P B F I,P A B D,P O R S,P D E M,P E J K,P D E J,P E G J],[a1,a0,a5,a3,a2,i K R,b3,a9,c D J,c2,j E M,b E I,e S B,g B K,g B D,h O J,e J E]),
  ([N B D E,P J L O,P O R S,P J K Q,P F K M,N F I L,N A B E,P I K M,N D E G],[a1,a0,c0,a6,a3,d1,a F Q,w3,c T T,m5,h3,b2,b3,b1,a F I,a9,a F M,b J I,a F G,b L M,g L L,a B O,b K B,a B J,m B L,f2,c O O,e D A,h J T,h M I,a O E,i R E,o D S,f0,g B F,q6,j E D,e S E,c O R,h O M]), ([P D E M,P E G J,P O R S,P E M Q,P B D E],[a1,a0,a5,a3,a2,d1,n3,a9,c2,q6,f J I,f0,j E M]),
  ([P K O R,P E G J,N A B E,N F I L,P G M Q],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,o D R,b2,b3,b1,f3,b5,a9,a7,t3,c4,b R E,b J I,o6,c7,o4,y3,y2,b D A,u9,g O I,a D R,c F M,e F E,e K G,h1,d7,w2,e E F,e7,c O F,g O Q,q6,o D T,f R K,g M D,n3,v3,z7,h A G,i G J,o8]), ([P M Q S,P B F I,P E M O,N L O Q,P E G J,P G M Q],[a1,a0,a5,a3,a2,a4,b3,v2,a9,a7,c2,g Q B,u9,c7,e O O,g M D,f Q L,z7,h Q J]),
  ([P I J M,P I L R,N A B E,N B E G,N F I L,P E M O,P O R S,N D E M,P B F I],[a1,a0,c0,a5,a3,a2,c T L,c3,b3,f3,c2,h E E,h K M,i G J,f Q O,o8,h A G,d L M,i F T,l J R,i6]), ([P E G J,P G M Q,N F I L,N A B E],[a1,a0,a6,a5,a3,a2,a4,b8,d1,o D R,o E B,b2,b3,e5,d0,b5,a9,a7,c2,c4,c G J,f0,e O F,b J I,d3,c7,o4,y3,u9,d7,c D B,g L I,j E M,b K B,g M A,a D R,e F E,e K G,c F G,e F G,w2,o D T,f2,c O O,f J I,o E D,h R R,m B A,e D G,o E E,e J E,f Q O,a J Q,h Q K,h B B,c S R]),
  ([P G M Q,N A B E,N F I L],[a1,a0,c0,a6,a5,a2,a4,b8,d1,o D R,o E F,b2,h2,b3,b1,g7,c2,c4,h3,o9,c M O,d3,d6,n2,u9,m9,z1,f M T,f O B,o8,j1,d M S,h1,l J R,e7,f Q O,q6,j E I,f0,i5,j E K,f Q A,e3,h A T]), ([N M Q S,N A B E,N F I L],[a1,a0,c0,a6,a5,a3,a2,b8,d1,o E G,b2,b3,b1,d0,g7,a9,a7,c2,c4,e F F,e K I,b J I,m A T,m B A,c J R,m B D,e E G,e D G,e F S,l K B,h1,d7,e K D,e7,i9,l M G,q6,b Q A,f0,z7,f E O,f M E,w2,c M K,f2,j J K,y3,u3,j E M,o D T,o E E,f J I]),
  ([N B E M,P I K M,N A B E,P B F I],[a1,a0,a3,a2,a4,h Q K,b2,b3,a9,a7,z1,d3,j5,a B O,c S R,h B G]), ([N K O Q,P E M O,P M Q S,N A B E,P B F I],[a5,a2,i5,c2,c B A,q9,o E J,f Q L,f Q T,e O E]),
  ([P E M O,P B D G,N A B E,N F I L,P O R S,P E G J],[a1,a0,c0,a6,a3,a2,o E I,b3,b1,f3,b5,a9,b E O,a7,b F S,o6,c7,o4,y3,y2,g L F,b A O,c1,a D R,l9,w2,e A R,c O F,f2,o E K,g L I,f0,c F M,f Q J,g O F,f Q O,a J O,b Q L,h Q B,h Q I,o E J,h B B,g9,l T R,h A G,c T B,o8,i J Q]), ([N D E M,P O R S,P E G J,N F I L,N A B E],[a1,a0,c0,a6,a5,a3,a2,b8,o E I,b2,c3,b3,b1,f3,b5,a9,a7,c4,b J I,c7,o4,y3,g L F,v4,g M D,a B L,a D R,c M M,l9,a R E,w2,e D A,e E F,f2,l8,o E L,c O D,j E L,j E O,d L M,c O S,h A G,o8,c R D,i G J,i I L,i G M,z7,l T B,e D J,n1,g3,j I L,l7,d Q B,e E A,l T L,v7,f S Q])
]
private def rsF31 : List (List Lit × List Cid) := [
  ([N I J M,P B E J,P O R S,P B D M,P D F I,N J K O,P E G I,P B F I,P E G J,P J O Q,P D E M,P I L O,N J M Q],[a1,a0,c0,a6,a5,a3,a2,a4,b8,a J A,a G D,z7,l T B,f3,a9,e A F,a7,c4,g3,a K R,o6,b B B,f S J,n1,a K Q,b A O,l7,j I Q,a J M,d7,e A G,f Q K,v7,f Q G,f Q F,l T L,d T S,j G J,e D J,i I F,i K G,f J G,d4,e R T,e S J,h R D,j B J]), ([N B D E,P Q R T,P O R S,N K M S,P B G I,P J O Q,P E J K,P B F I,P B G J,N D E G,P F K M,N F I L,N A B E,P I K M],[a1,a0,c0,a3,a F Q,w3,o E I,z6,b2,b1,h K A,f3,a9,h K E,b J I,l9,a O E,h O O,e E F,a O D,e S E,o D T,e R T,i R Q,d7,e A G,v7,e S J,j B G,j B J,l T J,h R E,d T S]),
  ([N L O Q,P B E J,P O R S,P E G J,P J O Q,N B D F,N A B E,P B G I,P B G J,P F K M,N F I L,P I K M],[a1,a0,c0,a5,a3,a2,o E I,o E M,e F L,g3,f3,a9,a7,a K D,o6,f S J,u3,b A O,o E Q,a A Q,f J G,n3,c L R,j I Q,i I G,e A G,f Q G]), ([P B E J,P I K M,N F I L,N A B E,P O R S,P E G J,P J O Q,P B G I,P B G J,P D F I,N J K O],[a1,a0,c0,a3,a2,o E I,o E M,e B L,b1,f3,a9,c D I,a7,b J G,a K D,b F S,e A E,y3,f S J,u3,h O O,f S O,c M M,c M Q,l9,e A R,e D A,e E F,o E O,b J K,f K I,b J Q,o E R,j I T,o2,n3,o D T]),
  ([N B E J,P J O Q,P O R S,P E G J,P D E M,P I L O,P B F I,N D M O,N A B E],[a1,a0,a5,a3,a2,c O A,c O B,b2,b3,a9,a7,b E D,f R S,g L F,c A B,i K S,h J T,o E A,l7,j I Q,j J B,d7,e A G,g3,j Q J,v7,f J Q]), ([N E M O,P O R S,N A B E,N F I L,P E G J],[a1,a0,c0,a6,a5,a3,a2,o E I,o E M,b2,b3,b1,g7,f3,b5,a9,a7,b J I,z9,j E M,c7,o4,y3,y2,g L F,l0,f0,g M D,a B L,a D R,c M M,l9,c F M,w2,e D A,e E F,f2,j E L,j E O,c O R,d L M,c O S,h A G,h O O,o8,f L I,o E T,o E O,o E S,b T I]),
  ([P O R S,P E G J,N A B E,N F I L],[a1,a0,a5,a3,a2,o E M,o F A,b2,b1,a9,a7,c2,g B K,b J I,u3,y2,f J I,c J E,e F D,e K E,m A M,c F S,e E F,d7,o D T]), ([N E M Q,P L O Q,P I L Q,P E G I,P E G J],[a1,a0,c0,a3,j I K,f3,a9,d T Q,l7,o2]),
  ([P E G J,N A B E,N F I L],[a1,a0,a5,a3,a2,b8,d1,o E F,o E I,o F B,c T L,b3,b1,e5,a9,a7,c2,c4,e7,c7,o4,y3,g L F,b S F,e6,h1,g M D,a B L,c M M,m B K,c O T,e D E,a K S,o F D,n1,a J Q,h E E,h B B,l T B,c S S]), ([P D E G,P B D M,P M Q S,P E M Q],[a6,a4,f7,a O L,n3,a O K,d4,e S E]),
  ([P E M Q,N A B E,N F I L],[a1,a0,c0,a6,a5,a4,b8,o E G,o E I,o F E,b3,g7,b B T,c4,o9,c M O,b B I,z1,b Q A,n1,z7,f E O,w2,f2,h O J,o F F,m9,d6,l K D,d M S]), ([P J K Q,P B E J,P F J M,P M Q R,N E M Q,P E F J,P A D F,P E J K],[a0,a5,b8,q2,i B T,c4,e3,f B A,h E S]),
  ([P B E J,P A D F,P M Q S,P F J M,P J O Q,N L O Q,N D E J,P G J O,P O R S,P B E G,N K M S,P M Q R,N E M Q,P E F J,P E J K],[a1,a5,a4,j I G,o F I,v2,g3,d7,v7,f O G,l Q E,d K T,d O L,i D B,h E S,f B A]), ([N D E M,P O R S,N A B E,N F I L,P I J M],[a1,a0,c0,a6,a5,a2,a4,o E G,o E I,o E M,o F G,b T I,b2,c3,h2,b3,g7,c2,f7,o9,c M O,d L I,d3,b J K,i G J,n2,q9,a M J,d J T,h3,m9,b J J,o8,j1,d M R,i I Q,g I M,l J B,l0,g3,j I G,o F J,h A T,e3,d O L,q2,l Q E,d7,f O G,v7]),
  ([P K Q R,N B E J,N A B E,N F I L,P B D E,P E F L,P O R S,N K M S],[a1,a0,a5,a4,l2,c O A,o F E,o F G,a T M,z6,b2,h2,b3,b1,c G J,m4,c M O,b E D,n2,h B B,l9,g Q Q,c1,a E T,c S S,t2,c T I,j D I,j J B,l0,g3,j I G,v7,f O G,l Q E,y6,d O L,j D K,h A T,f I O,o8,d6]), ([N B E J,P O R S,N F I L,N A B E,P E F L,P B F I,P B D M,P I K M],[a1,a0,a5,a2,a4,l2,c O A,o F B,o F G,a T M,b2,h2,b3,a7,c2,m4,b E D,d3,n2,h B B,q9,c1,a E T,c S R,c S S,d5,z9,f R T,j E I,g Q I,j K S,c A B,i5,c T I,f L I,j J D,i K S,f0,h J T,o F L,d7,q2,e3,h A T,o8,d6,f I O,f I T,j D K,y6])
]
private def rsF32 : List (List Lit × List Cid) := [
  ([P E J K,N G M S,N G M Q,P O R S,P E F I,N E M O,P J L O,P I J M,P D E G,P M Q R,N D M Q,P J K Q,P B E J],[a1,a0,c0,a5,a4,b8,i R E,i B T,b T I,b2,h2,b3,b L Q,f7,c4,a F S,d3,n2,b L T,f B A,g B M,a F T,h E Q,h F B,q2,f I O,a D K,c Q O,c S R,c R O,j D M,j E I,y6,i5,e D S,f L G]), ([P F I K,N K Q S,N G M Q,P I L O,N L O R,N E J K,P E F L,P E F I,N E M Q],[a0,a5,a3,a2,b8,a T J,j I A,a9,c2,a T I,b A O,q9,b A G,j E I,i5,l J E,j D O,b L F,e F L,e F S,l J B,l T T,d S F]),
  ([N J K O,N K Q S,P B D G,P G J Q,P I J M,N I J Q,P D G M,N G M Q,P I L O,P I K Q,N B M Q,N L O R,N A B E,N E J K,P E F L],[a1,a0,c0,a6,a5,b8,d T F,j D Q,j D O,d S T,b2,f K T,c M R,b L F,e F L,e F O,d3,i B Q,e F S,l J B,m E F,d K L,d Q A,f J E,l T M,d4,l S G,e R O]), ([N G M S,P B D G,N G M Q,P O R S,P I J M,P D G M,P I L O,N L O R,N A B E,P M Q R,N K Q R,P E F I,N E M Q,N D M Q,P D E G,P B E J],[a1,a0,a5,a3,b8,c O E,d7,b2,b3,d0,c J G,a9,e O G,d3,e I O,f M E,j G T,f Q O,i9,l O Q,c M K,z9,o F O,l0,d K R,o F Q,i R G,c S R,e B R,h F B,f B A,o F R,j0,l J E,l Q D,l Q E,m B F,j K R,e F S]),
  ([N K Q R,P M Q R,P D E G,N G M Q,P O R S,P I J M,P I L O,N L O R,N A B E,P D G M,P E F I,N E M Q,P B E J,P B F I],[a1,a0,a6,a3,a4,b8,d7,b3,a9,e O G,h O J,f L J,i R M,l8,o F S,e R M,f I T,d4]), ([P M Q R,N K M S,P O R S,P B F I,P D E G,N E G J,P I L O,N G M Q,P I J M,N A B E,P D G M,P E F I,N E M Q,P B E J],[a1,a0,c0,a6,a5,a4,b8,c M O,c O E,b T I,q5,b3,b1,b L Q,c J G,c4,f M E,h O J,l9,b L T,f Q O,c M K,f L J,o F T,z9,c G J,g S O,l0,o2,e F L,g3,j D G,v7,i R Q,f O G,l8,y6,j D K,a M L,f I O,a M K,d4,e R J]),
  ([P J K O,N G M S,P J O Q,P L R S,N G M Q],[a1,a0,a3,d0,a9,j0,l J E,l Q D,m B F]), ([P G J O,P B M Q,P I J M,P D E G,P M Q S,P E F I,P B D M,P K O R,N K Q S,N I J O,N G M Q,N M Q R],[a1,a0,a5,b L R,l K I,l K K,w0,b3,l0,l K E,e J R,b Q E,m E F,w6,f B D,f L L,h F B,i R D,c T B,j D J]),
  ([P B M Q,P K O R,P M Q S,N F I L,P I J M,N K Q S,N L O R,N E G J,P E F L,P D E G,P B D M,N I J O,N G M Q,N M Q R],[a1,a0,a T M,b3,o G D,j D G,c T I,e F O,a E T,m E F,h F B,f B D]), ([N G M S,N L O R,P D G M,P I J M,N A B E,P B E J,N F I L,P D E G,N M Q R],[a1,a0,c0,a6,a5,a3,a2,b8,d1,e D A,o E G,o E I,o F E,o F G,h2,b3,g7,a9,c2,l4,a J E,n2,f E O,f M E,g I G,j G T,b L M,q9,c F S,w2,c M K,c E T,z9,d7,f2,j K T,d S L,l0,q2,l O Q,h O J,e F S,w6,o G B,e D S,l K K,o G E,c Q E,i B M,i B T,a B G,j D K,o F Q,e F L,e F O,e B R,l J B,m E F,o F R,f E E,d B D,i R K]),
  ([N K M S,P D E G,P I J M,N A B E,N F I L,P O R S],[a1,a0,a6,a5,a3,a4,b8,o D R,o E I,o F E,o F G,o F K,b T I,b3,b1,g7,a9,c4,i8,l9,f E O,f M E,c J O,e D A,w2,c M K,c G G,f2,h O J,o F M,o G A,c F S,o G F,d7,f I T,d4,e R M,e S E,l8,i R M]), ([P K M S,N J M S],[a1,a2,c D S,a7,c D T]),
  ([N B D G,P G J R,P B D M,N K M S,N I J Q,P G J Q,N D M Q,P B F I,P D E G],[a1,a0,a6,a5,a3,b8,a F O,b3,a9,c4,d4,l8,g E O,i R M,c A M,e K A,d7,e K D,v7,j B I,e S J]), ([P E G K,P B D G,P D E G],[a1,a0,a6,a3,a2,a M L,a9,a7,a M K,c7,c1,e R J,f I O,d4]),
  ([N B D E,P F O R,P E F O,N F I L,N D M Q,P L O R,N I J Q,P G J Q,P G K Q,P D G M,P B D G,P B F I],[a1,a0,a6,a5,a3,b8,b3,b1,d4,a9,c4,h J T,e R M,l Q F,l Q K,l T G,d7,e D D,i R E,m E G,j K M,l O R]), ([P D E G,P I J M,N A B E,N F I L],[a1,a0,a6,a5,a3,a4,b8,o F E,o F G,b3,b1,g7,a9,f7,c4,f E O,f M E,g I I,j G T,i8,w2,c M L,o G I,f2,o G G,h O J,e G B,e7,b L L,j J L,j L A,j E S,f L J,o G J,o G K,j F F,o G L,a A Q,f I T,l Q F,l Q K,l T G,d7,c S S,d M R,e D D,h A S,h F B,f K I,m E G,f B A,c L S,l O R,i B I,i T L])
]
private def rsF33 : List (List Lit × List Cid) := [
  ([P I J M,N A B E,N F I L],[a1,a0,c0,a6,a5,a2,a4,b8,o E G,o E I,o F E,o F G,o G M,b T I,h2,b3,g7,c2,c4,o9,c M O,c O E,a M J,m5,d J T,h3,b J K,d6,n2,f E O,f M E,g I I,q9,c J O,m9,a G A,b J J,o8,d M R,d M S,w2,c M K,o G I,z9,f O E,l J B,l K D,f2,l0,l L B,e7,o F J,o F M]), ([P G K O,P B F I,N F I L,N A B E,P O R S,P E J K,P B D M,P M Q T,N K M S,P Q R T,P F I K],[a1,a6,a5,a2,a4,o F E,o F G,g7,c2,c M O,j I A,q9,j E I,i5,j J D,f0,f S R,y6,h L E,f O G,c M K,c K E,e K K,v7,e K S,o F M,d7,f Q B]),
  ([P B E J,P E G K,P G J O,P O R S,P A D F,N D E J,P B E G,N K M S,P G J L,P J O Q,P M Q R,N E G J,N J M O,P M Q S,N L O Q,N E M Q,P E F J,P E J K],[a1,a5,a3,d1,o F J,z6,c J G,e M A,v2,g3,l I O,b G K,d O K,h Q S,b I A,h D D,h F A,f A T,f B A,h S T,i B M,i D B,h B F,e A O,d K T,v7,l Q E,f A Q]), ([N B E J,P B D E,N F I L,N A B E,P O R S,N K M S,P A D F],[a1,a0,a6,c O A,o F G,h A T,b2,h2,g7,e3,b E D,n2,a T K,q2,o F L,d7]),
  ([N D E G,N K M S,N F I L,N A B E],[a1,a0,c0,a6,a5,a2,a4,b8,h3,o E G,o E I,o F E,o F G,o G O,b2,h2,b3,g7,c2,c4,a M J,o9,b B A,c M O,m5,c9,d J T,d K A,c O E,d3,d6,n2,q9,c J O,m9,j J F,b Q A,a G A,o8,j1,d M R,z9,f O E,z7,e J J,j E I,l J B,l0,l L B,i5,g3,e7,j J D,o G S,f0,o G R,d K F,f I J,o G Q,h D O,f2,w2]), ([P J K Q,P E J K,N A B E,P O R S,N F I L,N K M S,P B E J],[a1,a0,a6,a5,a4,b8,b E J,o F B,o F G,o G O,o G T,i B T,z6,b2,b3,b1,g7,c4,j F B,b E L,h O I,h Q R,d3,l9,j G T,f Q I,w6,z7,e J J,e D A,e K A,f B A,f L J,l T B,a D B,h E Q,i R D,i R E,e F L,f2,c Q I,h B K,j D K,c S R,o G Q]),
  ([N E G K,N I O R,N G K Q,P E J K,P E F I,N G K O,P F L O],[a1,a0,a6,a5,a2,j D J,j D K,c3,a7,e D J,c Q I,j F I,f B O,v8,a O A]), ([P E J K,P O R S,N A B E,N F I L,P B E J,N K M S],[a1,a0,a6,a5,a2,a4,b8,d1,o F B,o F G,o G O,o G T,o I A,z6,b3,b1,g7,c2,c4,a J E,b B A,m4,c D M,d7,h O I,l9,q9,c1,z7,c G J,e D A,z9,f L J,o2,l0,e F L,g3,v7,f O G,f Q F,y6,l Q K,l T L,o I B,f B G,o G K,a D G,c Q I,a D F,j D G,w2,i R Q,f2,l8]),
  ([N G M S,N E J O,P E F L,P J O Q,P J K O,N G M Q,P G J O,P O R S],[b8,o G B,l Q E,e F S,j K R]), ([N D M Q,P E F L,P D E G,P J O Q,P J K O,N G M Q,P G J O,P O R S,P B F I,P D E J],[a1,a0,a6,a4,i R Q,i R G,b3,f7,o I E,l8,i8,f I T,e R M,d4]),
  ([P E F L,P O R S,P B E J,P M Q R,P B G M,P D E G,N G M Q,P E F I,N E M O,P F L O,N E J K,N E G J],[a1,a0,a5,a4,b8,j D O,j D G,b2,c S J,d K R,q5,d T D,b3,b B A,c4,d3,a E B,l J E,z9,a E K,i5,l0,a E E,j E I,c S R,d F J,o I F,a S G,f E B,f L J,a S F,a D O,h D T,h B O,e S K,g E K,g E M,h T L,m B F,j K R,e F S]), ([P O R S,P B E J,N A B E,N F I L,N K M S],[a1,a0,c0,a6,a5,a3,a2,a4,b8,o E G,o E I,o F B,o F G,o G O,o G T,o I D,z6,b3,b1,g7,a9,c2,c4,o9,b B A,c O E,d K R,l9,q9,f Q D,f Q E,a J I,e D A,e J E,z7,l T B,e F L,o I G,a T K,c M K,c Q I,c M R,h L A,f B Q,h E Q,f A O,l T L,f A T,f B A,d S G,h S M,e D J,i B S,i D M,v8,h A M]),
  ([N E J K,N I L O,P I L Q,P M Q R,P E F I,P F O R,N A B E,P I O R,N J K R],[a1,a0,c0,a6,a5,a3,a2,a4,b8,h3,j K M,j K O,e B O,f3,a9,d T E,c4,c M L,c Q J,c M S,d T Q,h L A,h E Q,f A O,f B A,i B R,i D L,d K M,h A M]), ([P D E J,P B D M,N K M S,N I J Q,N D M Q,P B F I,P D E G,N E G J,P F O R,N G M S,P E J K],[a1,a6,a5,b8,i R E,z6,b L L,c4,d7,f B O,l Q K,c Q J,j E S,j F F,j J L,o G K,o G J]),
  ([P B E J,N K M S,N A B E,N F I L],[a1,a0,a6,a5,a3,a4,b8,d1,o E I,o F E,o F G,o G O,o G T,o I I,z6,c3,b3,b1,e5,g7,a9,c4,b B A,m4,e G B,y4,e7,j G T,m B K,f Q E,c1,e6,h1,e D E,l T B,c S S,d F L,e D D,h D F,m D J,m E G,f F S,l O R,o I J,h O I,f L J,o I K,a O A,h B K,d K M,f B G,h E Q,j F G,f B A,l Q K,i B T,d7]), ([P B D E,N K M S,N A B E,N F I L],[a1,a0,a6,a5,a4,b8,o E I,o F E,o F G,o G O,o G T,o I L,b2,h2,b3,g7,c4,m4,a F O,f7,f I T,h O E,l2,c O A,d3,h B B,h K R,c J O,o G K,l Q B,b E B,c S R,c S S,a B J,f J M,e J J,j D L,j J B,f2,j M G,g3,e7,o G Q])
]
private def rsF34 : List (List Lit × List Cid) := [
  ([N K M S,N A B E,N F I L],[a1,a0,a6,a5,a2,a4,b8,o F E,o F G,o I L,o I M,z6,b2,h2,b3,e5,g7,c2,c4,m4,c M O,l2,c O A,d4,c T R,d3,h B B,h K R,q9,m B K,c1,b E B,a E T,c S R,c S S,c S T,a B J,z9,c T J,j E I,j J B,j E T,f2,c A B,l0,i5,b L D,c I M,h J T,b Q D,j J D,e7,i K O,i K S,f0,e R Q,e S B,h L B,h O F,g E S,j D K]), ([P D E G,P G M S,P B D G],[a6,a4,f7,f I T,i8,d4,e R M]),
  ([N A B E,N F I L],[a1,a0,a6,a3,a2,o F E,o I O,h2,b3,g7,a9,a7,n2,f I F,g E D,l O M,g J G,h D M,e3,w2,f2,l8,o I Q,d6,h3,o8,f O S,h A T]), ([P K M S,P B F I,P A B E],[a1,a0,a3,a2,a4,b3,a9,a7,g L F,l O M,v6,e S T]),
  ([P B E M,P E M Q,P O R S,P A B E,P E G J],[a1,a0,a5,a3,a2,d1,x1,a9,c2,q6,e T I,f0,j E M]), ([N M Q R,P O R S,P A B E,P B D G,P E G J,N F K L,N B E J,P B F I],[a1,a0,a5,a3,a2,a4,d1,b2,v0,b3,a9,a7,c2,l4,e K G,d3,a K I,c7,c F S,g M A,d7,i9,l7,o I T,h Q J,h Q K,h Q M,e J E,z7,j1,g O Q,b Q A,g M D,h K O,e M T,q6,d A S,e D S,g L I,j E M,e F G,j R K,i K A,f A A,h T T]),
  ([P J K O,N B E M,N B E J,N G M O,P G M S,P B D G,N F K L,P B F I,P M Q T,P E G J],[a1,a0,a5,a3,a2,b8,b2,d E K,b3,a9,c D J,d3,h Q J,j0,g L I,g L J,j E M,b E I,j5,b O S,e F G,i5,e O F,c A I,e J E,c B A,l0,z4,h Q K,g M J,a E K,c S R,e O E,h4,h B G,c K E,c O O,f A Q,h R Q]), ([N B D I,N F I K,P Q R T,P E G J,N K M S,N I J M,P O R S,N G M Q,N D G M,N D I O],[a1,a0,a3,d D A,z6,b2,a9,l T L,d3,c7,x4,g M I,i O M,v7,e B R]),
  ([N F I K,N I J M,P E G J,P O R S,N K M S,P Q R T,P M Q R,P G M S,P B D G,N D F L,N B E J,N I K O],[a1,a0,c0,a5,a3,a4,b8,e B Q,b J R,d M O,z6,d E K,c3,b3,h K Q,a9,g Q A,c L J,e D J,b E I,h K O,d O S,o4,c L R,a B F,e R M,f A M,i O Q,o J D,e R S,h A O,h D I,a E K,f G O,j I J,j I L,g4,d G M,v7,l T L,f G F]), ([N D F I,P M S T,P G M S,P B F I,N G M Q,N B G J,P D F J,N I Q R,N F I L],[d O D,o8,h T G,h B F,f A Q]),
  ([N B E M,P O R S,P G M S,P B F I,N F I L,P B D G,N B E J],[a1,a0,a5,a3,a2,a4,b8,o I R,b2,d E K,v0,c3,b3,b1,a9,a7,c2,z1,c4,o I S,b J I,a K I,h Q J,b E I,c7,j5,v6,l9,b K B,h Q M,c1,a K O,b A L,o4,g M A,e D A,o J A,e3,h Q B,c A I,e J E,g M B,u9,g O Q,e J J,l T B,o J B,e F L,g3,b T L,e D S,g O F,c R K,i J R,o J E,h Q K,e K K,l T R,l T S,f E A,d G M,o J F,h K O,i J Q,c L R,e D J,i O Q,d D A,h A O,h D I,j I L,a E K,f G O]), ([P O R S,P G M S,P B F I,N F I L,P B D G,N B E J],[a1,a0,a5,a3,a4,o I R,o J G,b3,b1,a9,b D I,e S T,o I S,b D G,v6,l9,e T Q,o I T,e D A,l7,d7,o2,v7,g3]),
  ([P I L O,P E G J,P A B E,P B F I,P L O R],[a1,a0,a5,a3,b8,l T E,b3,e6,a9,c4,o2,j O B,i9,e T S,g M O,i A J,l T G]), ([P G M S,P B F I,N B E J,N F I L,P B D G],[a1,a0,c0,a5,a3,a2,a4,b8,d1,o I R,o J I,d E K,c3,b3,b1,e5,h K Q,a9,a7,c4,e S T,o I S,e G B,e7,b E I,f L A,v6,m B K,b L L,h1,o4,o J J,e D E,u9,c S S,d M R,d O T,e D D,h B O,h K O,m D J,f E A,i O K,i O O,c L S,d B S,h A O,h D I,j I K,a E K,f G O]),
  ([P B D I,P F O R,N J K R,N B D F,N B E M,N A G J],[a1,a2,d I B,d Q R,a7,a I D,x7,h Q F,c L S,i T L]), ([N I L O,P E G J,P B D G,P E M Q,N B E J,N K M S,N F I L],[a1,a0,a5,a3,a4,b8,d1,c S S,d M R,e D A,e D D,o F E,z6,b3,b1,e5,a9,c4,h K O,h1,l9,m E G,m B K,e T J,f G O,u9,e G B,g L M,e D E,h G G,o J L,d B S,i O O,h F J,c L S,h A S,i T L,h Q F])
]
private def rsF35 : List (List Lit × List Cid) := [
  ([N A B D,N B D F,N B E Q,N B E O,P B F I,N G M S,N G M Q,P E G J,P O R S,P F L O,N D G K,N D G J,P J O Q],[a1,a0,a5,b8,c L R,b2,d Q D,b3,i J O,i J R,d3,g M L,y6,f0,g L I,o G B,i5,e F S,h S A,i T O,c S R,i A D,h A S]), ([N B D I,P O R S,N I J M,N G M Q,P E G J,N G M S,N G M O,P B D G,N A E M,N B E Q,N B E O,P B F I,P F L O,N D G K],[a1,a0,a5,a3,a2,a G L,a G M,b3,a9,d Q G,h R T,a R I,b M M,l0,o J O,h F J,d Q K,i J T,g M I,e D J,l T L,i O Q,d D A]),
  ([P E G J,P E M Q,N F I L,N B E J,P B D G,P B F I],[a1,a0,a5,a3,a2,b8,o F E,o J K,b2,d E K,v0,c3,b3,a9,a7,c2,c4,o I S,b J I,d3,b A L,a K I,b E I,c7,f L A,y2,o J M,b K B,c1,g M A,e O A,o J J,b S R,g M F,e7,o I T,o J A,h Q B,h Q J,h Q M,j5,b F I,b S J,c F A,c J E,f G O,c A I,e3,b F G,b S F,l T B,b F B,a E K,l0,e T S,e F L,e T R,o J Q,a I D,h D I,h Q F,o J O,h K O,o8,j1,h B F,h Q K,h S A,h F Q,l T R,i5,d O A,g L I,h R O,d R L,g O F]), ([P E M Q,P B F I,N D E G,N F I L,P B D G],[a1,a0,a2,a4,h3,o F G,h2,b3,a7,e T D,o J R,b A E,v6,d6,m9,z1,z2,d M S,e T J,l K D]),
  ([N E G J,N G M S,N E M O,N G M O,P A D E,N I J Q,N D E G,N F I L,P G O Q,P B F I],[a1,a0,c0,a6,a5,a2,a4,b8,a M J,c9,d J S,h3,o I R,b2,b3,g7,a7,a M I,b L O,d3,v6,d6,c1,l8,e S S,e T B,j1,d M R,e S Q,o J S,j D S,l L B,d K F,i5,e7,j J D,y6,f0]), ([N E M S,N D F I,P O R S,N B E J,P B F I,P E G J,P J O R],[a1,a0,a3,j Q J,a9,h R F,j Q A,d O A,l T J]),
  ([N D F I,N E M Q,P B F I,N B E J,P E G J,N F I L],[a1,a0,a6,a5,a3,a2,b8,a G M,q3,d M R,o F E,d M L,c3,g7,a9,a7,c2,o I S,o J J,h K M,l7,c7,q9,e7,a G F,d7,o2,z9,f L A,g3,l0,v7,j I Q,g M I,d Q F,o K A,e T Q,h Q D,h R I,l T L,d O A]), ([N I O R,P A B D,N A E G,N E M Q,P I O Q,N D I O],[c0,a3,d D A,f3,h A O,d T S,j I L]),
  ([P O R S,P B F I,P E G J,N E M Q,P I O Q,N G K Q,P B D G,N B D F,N F I L],[a1,a0,a6,a5,a3,a2,q3,o F B,b3,b1,g7,a9,a7,o I S,j G T,e S O,l7,c7,o4,f L A,l9,c A L,a F K,d7,c1,e D A,j I Q,o2,e F L,g3,i J O,v7,c L R,g M I,e R J,i O E,o K D,l T J,l T L,j Q A,i G J,e Q J]), ([N E M S,P I L Q,N E G I,P B D E,P G I L,N G M S,N B D F,P F O R,N D G J,P D F L,P K Q R,P E G J,P J R S],[a1,a0,a5,a2,b8,j Q D,d Q D,a7,c4,i S R,i S S,o4,j D F,j Q L,b L E,c L S,l K T,e Q F,h A O,i L G,d B S]),
  ([P B F I,P B D G,N F I L,N D E G],[a1,a0,c0,a6,a5,a3,a2,a4,b8,o I R,a F Q,h3,o J S,h2,b3,b1,e5,g7,a9,a7,c2,c4,o I S,a A O,n2,j G T,e T D,f L A,q9,j J A,m B K,h K Q,o J K,z9,e D E,l0,j I G,b G M,e B G,o J T,b A L,o4,l7,j I Q,o K B,d7,w0,h K O,i J M,g O I,c I B,e D J,g L M,o K E,b T S,e G B,e7,e K D,b L L,c I M,l T E,o F D,b J T,d O T,e D D,d B A,m D J,o K F,f D G,i L Q,i L S,c L S,d B S,h A O]), ([P D F I,P A B D,P B D G,N D E M,N B F I,N K M S],[a1,a0,a5,a4,b8,d1,b2,c4,d3,d F J,i G K,e K G,l T S,u9,d F T,i L M,i O G,f G O,h F J]),
  ([P F G M,P J K Q,P A B D,P O R S,N L O Q,P E G J,P G J O,P D I K,P A B F,P B D G,P E M O,P I L R,P G I L],[a1,a0,a6,a5,a3,a2,d1,e0,a S M,b G K,b5,a9,c2,l I G,o6,w8,l J R,z4,h F J,h F M,h F O,i K E,t1,i5,g J J,f0,g O F,q6,d F A,g G J,h G F,i O R,h D G,e8]), ([N F G M,P O R S,N J M O,N D F G],[a1,a0,a4,v3,c3,g O Q,i F T,e J E]),
  ([P A B D,N E G I,P B D G,N F I L,N B F I,P B D E,P E M S,P E G J],[a1,a0,a6,a5,a3,a2,a4,b8,f2,d F L,d F O,e Q J,e Q B,d F I,b2,c3,a S M,b5,a9,a7,c2,c4,m9,h3,b J G,d3,o1,o6,e R I,c7,o4,g L F,l I G,a T R,g M A,h A O,o K I,e R J,x4,q3,y5,a O R,a Q A,d L R,d L T,d O I,g L Q,g L R,j E O,e7,g M L,o K K,w8,o K J,l J R,d7,z4,g K I,g K D,g O I,h F I,d M E,i J I,h G F,l0,h D G,i M L,d D G]), ([N J K Q,P O R S,P A B F,P B D I,N D F I,P A B E,P E M S,P E G J,P I L O],[a1,a0,a5,a3,a2,b8,a G O,d Q Q,d7,o2,a9,a7,c4,x2,c G J,g3,o6,c7,u3,y2,g L F,a B S,a G F,g O F,g O I,c1,c F M,v7,f A D,e T Q,g M I,v5,h Q D,o K G,l T L,d F S,l B J,d R I,h R G,h R M,z4,h F Q])
]
private def rsF36 : List (List Lit × List Cid) := [
  ([N A E M,N L O Q,P O R S,P E G J,P G J Q,N I J M,N B F I,P B D I,N K Q S,P A B F],[a1,a0,a6,a5,a3,a2,a4,d1,w0,b2,v0,c3,e0,b5,a9,a7,c2,a E F,d3,a I D,x2,o6,f M J,l7,l I L,c7,a D R,d F J,a B S,h F M,h A F,g M A,h F Q,o I T,c A I,e J E,h Q F,c A G,g O Q,d F R,l A L,h9,i5,c R S,g L I,d R L,d R M,g O F,q6,c G L,h R M,g J B,e O O,d R I,c A J,g M R,g Q B,l T O,l B R,d F S]), ([P A E M,P O R S,P E G J,N I J M,P E M Q],[a1,a0,a5,a3,a2,b8,d1,a9,a7,c2,c4,c7,f G O,g M A,z7,e J E,g M D,z4,q6,j E M,f0]),
  ([P O R S,N A B D,N F I L,N B F I,P E G J,N D F I,P E M S],[a1,a0,a3,a2,d1,o I R,f2,d F L,a Q K,c3,e5,a9,a7,a Q J,c7,a R R,j8,c M F,o K M,i9,g L L,l7,o I T,h Q D,h Q F,o K Q,o K O,c F G,l T B,g L I,g M D,d R L,q6]), ([N E G I,P E M S,N B F I,P E G J,N F I L,N B E J,P B D G,P B D E],[a1,a0,a5,a4,b8,d1,f2,d F L,d F M,a J D,o K L,b1,c4,d D M,a B E,g S A,h J S,o K R,e7,c I M,h1,l J B,u9]),
  ([N O R S,P E G I,P I L O,N F J L,P A B E,N D G L,N D E G,P I L Q,P E G J],[a1,a0,c0,a5,a3,a4,b8,d1,b2,b1,f3,a9,e7,c4,d3,a S J,e6,g L B,h1,o J J,g J A,o2,o F D,d E Q,u9,d F J,f2,g L K,f G O,l T I,h F M,l B O]), ([P L O Q,P O R S,N B F I,P E G J,N F I L,P E M S,P B D E,P E G I],[a1,a0,c0,a3,a2,d1,d F L,d F M,b2,f3,a9,a7,g L A,l T D,o F D,d3,o4,d L M,o E A,d F J,i G K,q3,o K R,y5]),
  ([P A B D,N D G K,N L O Q,P E G J,P B D G,P E G I,P O R S,N F I L,N D E M,N B F I],[a1,a0,c0,a6,a5,a3,a2,a4,e B T,f2,d F O,b2,c3,v2,f3,b5,a9,d Q G,a7,c2,d3,o1,o6,b M M,o4,g L F,j D D,a S Q,g M A,o K I,q3,y5,a Q A,d L M,d L T,o K K,j E L,g M L,w8,l J R,z4,g K I,a E K,h F I,h F M,h D I,i J I,x4,l0,o K J,d7,g K D,g O I,i M L,d F B,d D G,h G F,h D G]), ([N A B D,P O R S,N F I L,N B F I,P E G J,N B E J,P E M S],[a1,f2,o K R,d F I,a B E,h K O]),
  ([P E M S,P E G J,P B D G,N F I L,N D E G],[a1,a0,a3,a2,o F E,a F Q,h3,o K G,b2,a9,a7,d F L,d F M,h L M,b J I,c7,e T D,c1,o K S,o K T,o L A,o L D,e Q J,e R J,o L B]), ([P A B D,P E G J,P O R S,P B D E,P F I Q,P B D G,N B F I,N F I L,P D F G],[a1,a0,a6,a5,a3,a2,b8,d1,e Q B,g7,a9,a7,c4,o L E,j F L,o4,g L F,e Q F,y5,q3,i L F,o K I,j Q L,e Q G,d7,l7]),
  ([N E M Q,P E G J,N B G J,P B D I,P E F I,P F I O],[a1,a0,a5,a2,j I D,b3,c2,d R I,q9,h R L,z9,j I Q,l0]), ([P E G J,P B D G,N F I L,N D E G],[a1,a0,a6,a5,a3,a2,b8,d1,o F E,a F Q,o K G,o L E,c3,b3,g7,a9,a7,c2,c4,f2,d F L,d F O,d F Q,j O M,j Q A,c7,f L A,y2,c A F,e I M,l T K,g M A,e O A,j Q B,c I J,d F T,b F O,c S L,d L R,g L O,j L K,a B R,l T E,e K D,f A O,e7,j Q D,l T J,o L F,i S T,d F S,j8,o L G,b F M,o I T,q6,h Q D,f0,e J E,j E M,b F D]),
  ([P B E G,P E M Q,P G I L,P I L R,P A B E],[a4,z1,z2,e T J,l K D]), ([P A E G,P M Q S,P J L R,P E M Q,P G J L],[a5,a4,b8,a E F,f F O,c4,l K G,f G O]),
  ([N E M O,P O R S,P G J O,P B D G,P A B D,P E M Q,P I L O,P G I L,P G J L,P J L R,N E G J,P I L M,N B D I,P B D F,P E F J,P F J K,P E F I],[a1,a0,a5,a2,a4,b8,d1,m I R,a G L,a S L,j E K,j E J,a7,c4,o1,t2,f0,d F O,g J G,l0,q6,o L K,y5,l1,v3,e8,g G J,l J B,l K D,g3,f G O,g K L,h F I,h G E,i M O,i M R,d7,c R Q,v7,l Q E,g G O]), ([N A E G,P O R S,P G J O,N K M S,P I L O,P G I L,P B D G,P A B D,P E M O,P I L R,N E G J,P I L M,N B D I,P B D F],[a1,a0,a6,a5,a3,a2,a4,d1,g R T,l1,y5,d B Q,z6,b5,c2,e8,n O G,c D A,o1,o7,w8,a S D,l J R,z4,g K I,h F I,h F J,h F L,h G E,i J I,l3,d D I,l0,f0,q6,g G J,i O R,i O S,i O T,d7,c R Q,g3,l Q E,v7,g G O])
]
private def rsF37 : List (List Lit × List Cid) := [
  ([P O R S,P A B D,P G I L,P G J O,P I L O,P B D G,P I L R,N E G J,P I L M,N B D I,P B D F,P E M Q,P G J L,P J L R,P E F J,P F J K,P E F I],[a1,a5,a2,a4,o L L,a7,c2,g J G,o L M,a E F,f F K,z4,l J R]), ([P L O R,P I L O,P G I L,N L Q R],[a1,a0,a4,b8,d1,c I M,b1,e O R,l J B,h1,u9]),
  ([P E M Q,P G I L,P G J O,P I L O,P B D G,P I L R,N E G J,P I L M,P O R S,P B D F,P G J L,P E F I,N F J L,N D I L,P A B E],[a1,a0,a6,o L J,c3,o3,j7,m6,e3,f4,j8,o L O]), ([P F J K,P A E G,P Q R T,P G J O,P O R S,N F J O,N E M Q,P E F J,P A D F],[a1,a2,a4,q2,a7,d7,f D S,g J G,d O L,v7,l Q E,f F S]),
  ([P D F J,P A B D,P K O R,P O R S,P A B E,N E G J,P B D F,N D E G],[a1,a2,a4,j7,d J S,a7,e S T,c1,y6,e S Q,d K F]), ([P A B D,N E G J,P I L M,P B D F,P O R S,N F J O,N E M Q,P E F J,P A D F,P I L O,P K O R,P A B E,N D E G],[a1,a0,a5,a2,a4,a S L,d J T,o L T,a7,c2,e3,d O L,j J A,g J G,q2,l Q E,d7,o2,g3,v7,o L S,g G O,y5,v3]),
  ([P B D G,N D E G,N F I L],[a1,a0,c0,a6,a5,a2,a4,b8,h3,o I R,o K G,o L I,b2,c3,h2,b3,g7,a7,c2,c4,d F K,d F L,d F M,d F O,o9,m4,c9,d J T,b J I,d3,d6,n2,m9,c1,d F J,a Q K,o8,q3,g S A,a Q J,o L Q,e7,o L R,q9,z9,j E I,l0,i5,j I G,j J D,f0,o M A,j8,m6,e S Q,e S T,d K F,y6]), ([N E G J,N E M Q,P O R S,N D E G,N F I L],[a1,a0,c0,a6,a5,a2,a M J,o I R,o M B,h2,b3,i F E,g7,c2,a M I,d6,c L T,n2,q9,u2,o8,q3,d M Q,d M R,z9,a G Q,l0,t1,j I G,j E K,o M A,f0]),
  ([P G I L,N G M S,P K O R,P O R S,P K Q R,P A B D,P D E M,N B D I,N D E G,P D F I,P I L Q,N E M Q,P I L O],[a5,a2,a4,b8,j I K,b M F,l I G,c4,c T T,l O L,b B J,e Q J,d D A,e Q F,j Q K,j Q L,i I I,i L I,e D J]), ([N E M S,P D G I,N D E G,N F I L,P E G I,N E M Q,P O R S],[a1,a0,c0,a6,a5,a3,a2,b8,h3,o I R,o M D,b3,b1,a R F,g7,f3,a9,a7,c2,c4,a O Q,l7,j Q A,e T D,g E D,q9,d7,l T J,l9,z9,j Q L,d T S,e D A,l0,j G J,j E L,j G L,e D J,d E Q,e A G,j Q J,h R F,i I F,f2,f B O,h A I]),
  ([N G I L,N E M Q,P O R S,N F I L,N D E G],[a1,a0,c0,a5,a3,a2,o I R,m9,o M B,o M D,v0,b3,b L O,f3,a9,a7,c2,d B D,d B F,d E R,d T R,l7,c7,g L F,q9,o M F,v4,o F D,d7,g3,v7,e T Q,f D G,g E J,a G D,j5,h A I,a K O,f2,h O J,h R I,l T L,e D J,d G M,j I L]), ([N E M Q,P O R S,N D E G,N F I L],[a1,a0,a5,a3,a2,a4,b8,h3,o I R,o M B,o M D,o M G,b2,v0,b1,e5,a9,a7,c2,c4,b A L,b J I,l7,e T D,g L F,q9,d7,a J L,l9,m B K,c G J,g O I,e D A,e E F,e D E,j E L,l I R,j E O,a I S,a M E,c T T,g3,d B F,d E R,a G S,a M D,v7,v4,a G F,c L T,q3,t9,o M E,j S F]),
  ([P E G J,N D G J,P A B F,P G M S,P K O R,N B D G,P O R S,P J L O],[a1,a6,a5,a3,a2,d1,d B E,d B F,d B I,b5,a7,q6,o6,g L J,g L Q,j E O,l I I,g M L,y2,g L F,g O F,t2,c F M,b Q T,d B K,l0,e J R,z4,d B M,g M J,m D K,h G B,e O O,g G O,h B M,g F G,d G F,l D A]), ([N E G I,P K O R,N F I L,N D E G,P G M S,P O R S],[a1,a0,a6,a5,a3,a2,a4,b8,d1,o I R,a M E,c8,d J M,m9,h3,o M B,c G T,o M I,b2,h2,b3,g7,b5,a9,a7,m A R,c4,q6,a M D,g R R,c G R,d3,n2,o1,c J L,x1,f D B,c L T,b T K,g Q L,j5,v4,c F M,l5,d B F,l8,g O Q,e8,f2,d F J,d F L,d F O,d B M,g I R,c A B,f9,o M J,c A E,d6,o L K,q3,h D A,a G F,a G J,t1,d F E,j A S,g J G,g G J,g G O,b9,l J B,l K D,e R F,g3,g K L,v7,i M O,d7]),
  ([N G J O,N J M Q,N F I L,N D E G,P E M Q,P M Q S],[a1,a0,a5,a3,a2,b8,o I R,o M B,b3,d E S,a9,a7,c4,x1,d B I,v4,a G D,f D B,g B M,h A I,z7,f2,h O J]), ([P B F I,N J M Q,P E M Q,N B E M,N B D G],[a1,a0,a5,a3,a2,b8,b3,a9,a7,c4,l8,h Q J,v4,z7,g B M])
]
private def rsF38 : List (List Lit × List Cid) := [
  ([P K O R,P G M S,P O R S,N D E G,N F I L],[a1,a0,c0,a6,a3,a2,d1,h3,o I R,o M B,o M I,o M K,b2,b1,b5,a9,a7,q6,b7,g Q Q,o9,b J I,c7,x1,b A G,t2,g L F,c1,g M D,g O F,l9,o M L,o M M,b Q T,e E F,g M L,f2,e J R,o M J,m D K,v4,g G O,f D B,d F E,h A I]), ([P D G J,P J K O,N F I L,P O R S,N D E G],[a1,a0,c0,a5,a3,a2,o I R,o M B,o M I,v0,b3,d0,a O S,f3,a9,c D J,c2,a O T,g E F,c7,v4,a G J,g E I,q3,d6,j E M,o E A,o I T,f B T,g B I,g B K,a G B,m B F,e J E,e D G,h O J,f2,h A I,d E Q,h O A,l J R,g D I]),
  ([P D E M,P A B F,N D E G,P G J L,P O R S,P G I L,P I L R,P I L O,P E M Q,P A B D],[a1,a0,c0,a6,a5,a3,a2,e Q G,b M L,v0,f3,a7,c2,a F I,c T T,m5,c7,d A G,j E L,g M A,f B T,g B K,h A I,e J E,l J R,h O A,g D I]), ([P E G J,P J K O,P D J K,P A B D,P O R S,P G M S,P G I L,P I L R,N B D G,N F I L,N D E M,P F I K],[a1,a0,a6,a5,a3,a2,a4,a R Q,b5,a9,c2,o1,g L I,i5,c B A,i G K,q3,a G J,i G A,b I Q,w8,b9,l J R,e R F,g K I,i J J]),
  ([P G M S,P O R S,N F I L,N D E G],[a1,a0,a6,a5,a3,a2,a4,o M B,o M I,o M O,b2,c3,h2,b3,d0,g7,b5,a7,c2,f0,d3,c F I,n2,o1,o M Q,e D A,u2,a R E,d2,d B F,h K B,l8,e8,d B D,x4,f2,d F J,d F O,o M R,o M S,d6,q3,a G J,a G Q,i G D,t1,b I Q,w8,g J J,b9,l J R,i5,e R F,g K I,i J J]), ([P J K O,P B D F,P A B D,P M O R,P O R S,P D J K,N D E M],[a6,a3,a4,i I T,b5,z4,o1,h F I,g K I,l3]),
  ([P B D F,P A B D,P D J O,P E M Q,P G J L,P J L R,P F G M,P O R S,P M O R,P D J K,N D E M],[a1,a6,a5,a3,a4,b8,d1,o O A,b5,c4,t2,f0,o1,l0,q6,g G J,l K G,f G O,g K L,h F I,i M R]), ([N D E M,P F G M,N D E G,N F I L,P O R S],[a1,a0,a6,a5,a3,a2,o M B,o M I,o M T,b2,c3,b3,b G K,b5,a9,a7,c2,b J I,v4,w8,u2,a R E,d2,d B F,d B I,l8,e8,d B D,l Q E,a K K,f2,d F O,d D G,a K M,l J R,l O K,h0,o O B,q3,d A O,d6,i G J,i G M,o K Q,t1,h F O]),
  ([N E M O,P E G J,N D E G,P F G M,P O R S,N F I L],[a1,a0,c0,a6,a3,a2,d1,o F A,o L I,o M I,o O D,b2,b1,f3,b G K,a9,a7,o I T,o E A,b J I,j E M,g L F,a F I,c T T,f0,l9,d A O,q6,e D A,f D B,g D S,j E L,o M M,d E Q,f2,h A I]), ([P E G J,P F G M,P O R S,N D E G,N F I L],[a1,a0,a6,a5,a3,a2,o F B,o M I,o O D,o O E,c3,b3,a S M,b G K,b5,a9,a7,c2,o I T,g B K,o4,y2,f B T,w8,g J R,a G D,c F M,a D I,e J E,f0,h O J,o M Q,d F O,a R E,l J R,c R I]),
  ([P F G M,P O R S,N D E G,N F I L],[c0,o M B,o M I,o O D,o O F,m5,i F E,e Q G,c L T]), ([P D E M,P O R S,N F I L,N D E G],[a1,a0,a5,a3,a2,b8,d1,o M B,o M I,o M T,o O G,b3,a9,c2,c4,d F G,g B M,a G F,e B E,q3,b S M,d6,q6,f0,j E M,o M Q,f B T,l8,h A I,f2]),
  ([P O R S,N D E G,N F I L],[a1,a0,a5,a3,a2,o M B,o M I,o M T,o O G,o O I,b2,b3,a9,a7,d F G,b J I,d3,c7,v4,a G F,c1,l8,q3,d A O,f2,d F J,d6,i G J,i G M,i F I,i G K,o K Q,c T D,t1,c B A,a D A,h B M,i5,h F R,h G B,g L I,d B K,d I F,g O F]), ([N D G J,P L O Q,N G M Q,N F I L,N B D G],[a1,a0,c0,d B F,b3,b L O,l8,l J B,d F L]),
  ([N D E G,N F I L],[a1,a0,a5,a3,a2,a4,b8,d1,h3,o I R,o M B,o O J,v0,b3,b1,e5,a9,a7,c4,e7,b E I,e T D,e6,h1,b E G,a J L,u9,o O K,a O S,f D T,g E D,v4,a O T,m B K,g B M,a D L,e D E,o8,d6,l7,o F D,d7,o2,a I S,a M E,c8,c T T,e D D,a G S,a M D,m D J,d B S,c L T,f D G,e Q F,j Q L,i L G]), ([N O R S,N B D G,N F I L],[a1,a0,a6,a5,a3,a2,a4,b8,d1,o I R,o O L,v0,b3,b1,g7,a9,a7,e G B,e7,c4,a F O,f7,c7,u3,b L L,e6,h1,a A R,c T S,c1,g A E,g B M,j E S,j J L,f6,o O K,j G T,d B J,g E D,g E O,c A M,l T G,e K D,d F L,e D D,j B I,a K I,v6,m D J,e S Q,h F D,e S J,j F F,f E B,h O L,g F A,i R M,e E A])
]
private def rsF39 : List (List Lit × List Cid) := [
  ([N D M Q,P I L O,N E G J,P E F L,P D G J,P J O Q],[a1,a0,a5,i R Q,q5,j D G,i R M,e F L,o2]), ([P A D M,P Q S T,N E M Q,P D M Q,P E F L],[a1,a0,b8,d1,f E E,d0,c L G,m B A,f E D,e F S,j K T]),
  ([N L O Q,P D G J,N E M Q,N F I L,P E F L,P O R S],[a1,a0,a5,a3,a2,a4,o I R,o O L,a T M,b2,h2,b3,e F L,a9,a7,c2,a M F,d3,n2,a R I,c7,u3,q9,b B B,c1,j D G,z9,g E M,l0,g E K,i R Q,j I G,e O O,c T F,d G F,o O Q,h F D,h F E,v6,d E K,f2,d F J,a D A,h D A,j E I,h F F,h F G,i5,d E D,g B B,g E S,d I F]), ([P D G J,N E M Q,P E F L,P O R S,N F I L],[a1,a0,a5,a3,a2,a4,d1,o I R,o M I,o O R,b2,b3,b1,e5,a9,a7,a M F,j I I,b J I,c F G,c7,f D T,u3,g E D,b K R,g E F,b B B,a D J,l9,e E S,f0,a A M,d G I,e D A,q6,a K K,o O O,g B E,e S E,l T B,h O J]),
  ([P G M Q,N E M Q],[a4,b D A,t3]), ([N B F J,P Q R T,P D E G,P O R S,P G J O,N E M Q,P E F J,N F J O],[a1,a0,a2,a4,d G F,t1,a7,l Q E,q2,g J G,g A K,d7,v7]),
  ([N G M S,P B F J,P A B F,P D E G,P J O Q,N D M Q,P F L O,P E F L,N B E J,P O R S,P K O R,P G J O],[d1,y6,l Q E,l I O,j D K,d E M,f B G,i R G,h B I]), ([N E M Q,N B D G,N F I L],[a1,a0,a6,a5,a3,a2,a4,b8,o O T,o I R,o O L,o O M,b2,c3,h2,b3,g7,a9,a7,c2,c4,b6,a F O,d3,n2,q9,c T R,z9,o O S,l0,a R E,d B I,l8,o O K,j I G,d B D,f2,d F J,d F O,e F L,g3,j E I,l K D,o Q A,i5,f A K,h B M,l J E,a D Q,e D S,j D O,f E B,e T D,o Q B,f B K,f E A,h B I,g B A,i R E,v7,e E A]),
  ([N B E G,N G M Q,N M Q R,N F I L],[a1,a0,c0,a3,a2,d1,o O L,b3,a9,a7,e K G,b L M,u3,f T I,v6,d D M,d F O,l K D]), ([N G M Q,P E F L,P E M Q,N F I L],[a1,a0,c0,a5,a3,a2,a4,b8,d1,o F G,o O L,d0,a9,a7,c4,f7,u3,g B M,d G R,l K B,o Q E,e K D,a J G,x1,l M G,m B A,j J K,e F S]),
  ([N B D G,N F I L],[a1,a0,a6,a5,a3,a2,a4,d1,o I R,o O L,o O M,o Q D,b2,h2,b3,g7,a9,a7,c2,a F O,f7,d3,n2,u3,g A D,c T R,b A E,o Q F,z2,f B I,g A F,a J E,d D M,v6,q6,d E K,f2,d F J,d F O,f0,l J R,g B K,j E I,j E K,i5,t1,g B B,h B I]), ([P E M Q,N F I L],[a1,a0,a6,a5,a3,a2,a4,b8,d1,o F G,o O L,o Q G,b2,b3,b1,g7,a9,a7,c2,b B T,c4,f7,a F L,d3,f L A,g B M,z1,z2,i M S,h1,e T I,x1,o Q F,b Q A,e7,z9,a L S,c T R,z7,q6,l0,a L R,v1,f0,b Q D,c L R,l J E,e T B,f K I,i5,j1,j D S]),
  ([N E F L,P E F I,P A B E,P B E M,N E G K,N G M S,N G M T,N G M Q,N E M Q,N E M R,N B G J,P D E G],[a1,a0,a6,a5,a2,a4,b8,a T K,b2,d G O,h2,b3,a L S,c T R,a7,c2,c4,d3,a L R,v1,h K S,l O M,q9,c L R,d K M,h K T,j1,j E I,j I A,j L L,i5,e K T,l J E,l O R,f0,l T E,e7,y6,j D J,d O A,l T J,m A A,l S B,l O Q,d7,o2,l Q K,g3,j F D,v7,d O D,e T Q,m A E,j O O]), ([P K O R,P I L O,N I J Q,N G M S,N G M Q,N G M T,N E G K,P E F L,P O R S],[a1,a0,a5,a3,a2,b8,y6,h2,b1,a9,a7,j D K,o6,l O M,e F L,b A E,l9,l J B,o2,b L F,e F O,d S F,i9,l O Q,e F S,m E F,l T M,l S G]),
  ([P O R S,N F I L],[a1,a0,a6,a5,a3,a2,a4,b8,o I R,o O J,o Q G,o Q I,b2,h2,b3,b1,g7,a9,a7,c2,c4,a F L,o G K,o I Q,o O T,d3,n2,j G T,q9,a B M,z1,e S S,e T A,h E O,h F D,l O M,z9,f A O,e G L,l9,l0,e T M,e D A,j I G,o Q J,b G M,o Q K,e B G,d S M,f0,e T B,b M R,l J E,o G B,l Q D,l Q E,o I E,i5,e F S,e O E,e T F,j D S,j K T,o O Q,c S R,d F J,j1,f B A,i R G,h K O,h J T,v1,c L R,h A S,i T O,i B J]), ([N A B D,P J K Q,N B M Q,P F O R,N J K R,P A F I,N B D F],[a1,c L S,e B O,i T L,h A S,i B I])
]
private def rsF40 : List (List Lit × List Cid) := [
  ([P J K Q,N F I L],[a1,a0,a6,a5,a3,a2,a4,b8,d1,o I R,o O L,o Q G,o Q I,o Q L,b3,b1,g7,a9,a7,c4,f7,a F L,o I Q,e G B,e7,j G T,i9,i8,a B M,h E O,h F D,h1,w6,l Q F,f A O,f B A,f E B,l T G,c S S,d F L,d M R,e D D,h K T,m E G,l O R,o Q M,v1,c T S,o G L]), ([N F I L],[a1,a0,a5,a3,a2,a4,b8,o I R,o O L,o Q G,o Q L,o Q O,b3,b1,a9,a7,c4,a F L,o G K,o I Q,e G B,e7,d7,a B M,e S S,b L L,e6,l Q K,f A O,l L J,o2,n K G,d M R,h K T]),
  ([P D E G,P L O R,P K Q R,P B D F],[a1,a0,a6,a5,a3,a2,a4,b8,e4,b1,a F I,a L G,e6,a9,a7,c4,a F O,f I R,f I T,c7,o G K,f6,l O M,l Q K,c1,z0,l9,f J R,n5,y4,l B J,u5]), ([N E M Q,N A B D,P A D E,P G R S,P I O R,N D F G,P M S T,N B E F,P J L Q,P F J L],[a1,a0,a5,a3,j I F,c3,u5,d D J,h K F,c M E,i L T,i S I,f D G,j O L]),
  ([N A B D,P F G K,N G K Q,P M Q R,P A D E,P G R S,P I O R,N D F G,P M S T,P J L Q,P F J L,N D G J],[a1,a0,c0,a6,a5,a3,b8,d1,c3,u5,f3,c Q S,b5,d L R,c4,d9,d L O,a S S,l I M,l J M,f L Q,g K D,o Q S,f G O,n1,h G A,h Q I,i M J,x2,c M E]), ([N E F I,P I O R,P B D F,N G K Q,N F K Q,P K Q R,N G M S,P L O S,N I J Q,P J R S,N J K R],[a1,a0,a6,a5,a3,a2,b8,d1,b2,e5,o5,n5,u5,b5,a9,a7,c4,b L B,l E F,l F T,l B E,l B J,l D G,c7,l O M,l G K,b Q J,f K K,l Q F,c1,m B K,b Q I,a O S,e K A,f E I,f J R,e I S,v7,d L R,l O S,d O I,o Q T,e R D,i M K,x6,x9,h D G,j I F,h G F,f G O]),
  ([P A B D,N A E M,P L O S,N F M Q,N G M S,P B D F,N G K Q,P I O Q,N D F I,N G K L],[a1,a0,a5,a3,a2,a4,b8,h F I,b2,e5,a9,a7,a E F,c4,c7,l O M,y5,n T S,c1,m B K,d L R,h G F,e I S,l O S,h D G,i M Q,x6]), ([P E M Q,N G M S,N G K L,N G K Q,P I O Q,P L O S,P B D F,P K Q R],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,e4,b2,c3,b1,e5,f3,b5,a9,a7,b B T,c4,b E R,d3,m A T,c7,l O M,b B M,f Q K,b J O,c J O,c1,m B K,a S Q,h L D,c G G,e I S,g K D,a O Q,c F S,b L B,f G O,n1,o R B,j5,c L T,h Q B,i O E,c M E,x2,h Q I,l B I,l B J,l B K,d R D,c R B,h L O,h M B,h Q M,h F Q,e3,h B F]),
  ([P G J L,P A D F,P M Q R,P E G K,P B D I,N F J L,N D E J,N E M Q,N G M S,P L O S],[a1,a0,a5,a2,b8,l O S,b M L,c3,e5,a7,c4,h7,d O I,c7,l O M,c1,m B K,e E J,j I O,h D D,m6,h F A,e S Q,f B A,h A T,i D A]), ([N D F I,N A B D,P D F G,P L O Q,N E M Q,P E F I,P M Q R,P E G K,N D E J,N G M S,P L O S,P E J K,N F I O],[a1,a0,a5,a3,a2,b8,e4,e1,a Q O,c R B,d M L,b2,e5,a9,a7,c4,j I B,a G J,i0,a T G,l O M,f L A,o G K,c M E,m B K,d R D,e I S,j I F,o R E,c9,d Q E,y3,j J E,h A G,h L J,e T D]),
  ([P D F I,N D G J,P J L Q,N E M Q,N D E G],[a1,a0,e4,b3,i F Q,d6,j I O]), ([P D F G,N G M S,P B D F,N D E G,P L O Q,N E M Q,P E F I,P M Q R,P L O S,N F I O],[a1,a0,a5,a3,a2,b8,a G J,h J Q,h3,o O T,b2,h2,b1,e5,a9,a7,c4,n2,f6,c7,f J G,f L A,l O M,g5,c1,m B K,e I S,j I F,o R G,o R F,a A Q,y5,e S Q,o4,d D R,j7,g8,d O I]),
  ([N G M S,N I L O,P K Q R,N I J Q,P B D F,P L O R,P K R S],[a1,a0,a6,a5,a3,a2,b8,d1,o Q R,b2,h2,b1,e5,e6,b5,a9,a7,c4,h1,l O R,l O M,l Q K,b T S,l9,m B K,b Q Q,d K G,e K D,c L B,y4,e I S,a S Q,c K T,u5,g K D,w5,o R A,o R D,n2,j I D,j I F,o R I,a O T,d L R,d O I,l I S]), ([P B E G,P L O T,P G M S,P E G K],[a1,a0,a3,a2,a4,b1,a9,a7,f O G,c7,m D J,c1,f M O]),
  ([P J L Q,N E M Q,N G M Q,N G K Q,N J L O,P B D F,N B E G,P G J L,P G M S],[a1,a0,a6,a3,d1,j I O,b2,b1,b5,l I M,j7,e I R,d O I,l B K,l B T,g F S,g G O,m D J]), ([P K M S,N B E G,P J O Q,P B D F,N G K Q],[a1,a0,a6,a3,a2,d E E,b5,a9,a7,c7,g L F,c1,j7,f F F,g F S,e3,a D R,l B L,g J G,c S A])
]
private def rsF41 : List (List Lit × List Cid) := [
  ([P G J L,P G M S,P K Q R,P B D F,P L O R,P J O Q],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,o Q R,b M L,b2,b1,e5,e6,b5,a7,c2,c4,h3,d3,h1,c7,b E I,b J O,u9,c1,b E G,b S F,g8,f6,e I R,g5,g O I,o R K,o R M,l9,m B K,m D J,y4,e I S,f F S,g G O,u5,o R L,d F E,v3,l B Q,l B T,l B R,b E Q,f G O,n1,a G F,y5,d R D,d O I,f Q K,j5,f L F,h L D,i O Q,c R B,c M E,h B F,h M B,h F Q]), ([P L O R,P B D F,N J K Q],[a1,a0,a5,a3,a2,a4,b8,d1,e4,b T Q,d7,w0,b2,b1,e5,e6,a9,a7,c4,o Q R,h1,o2,c7,c I B,u9,c A A,c1,o R J,f6,l0,b D I,g5,o R O,b D G,g O I,d E R,c9,d L R,a G F,o4,y3,g L F,f J R,f L A,y5,l9,m B K,l B I,c R J,i F Q,y4,d R D,e L J,u5,v7,l B J,f E A,c R B,i O Q,h A G,c M E,e T Q,h L S,j5]),
  ([N G J L,P G M S,N B E G,N L O R,P K Q R,P B D F],[a1,a0,a5,a3,a2,b8,e4,d D R,b M K,c G J,b G J,d L R,a9,a7,e7,c4,d E B,e A R,f K B,c7,y2,g O F,g O I,c1,c F S,b R A,b I A,h9,e0,l B M,d O Q,h L G,h L R,j I T,j5,n1]), ([P G M S,N B E G,P K Q R,P B D F,N J K O,N L O R],[a1,a0,a6,a5,a3,a2,a4,b8,e4,o R R,t2,n8,f0,b2,a F I,c I O,b5,a7,e7,c4,l0,e I O,f I T,e I S,a I I,m A R,h3,b O O,c J L,b Q D,g Q L,c F M,c F S,g O Q,u9,g8,e0,g3,h9,l A S,c K B,f E K,f K B,g G O,c K E,v7,e O O,g J G,o R M,g G Q,h K F,l S J,i J E,j T O,j8,e Q T,x9,j B E,e8]),
  ([P A B D,N E G J,P G J L,P J O Q,P F J O,N I J R,P M Q S,N A E F,N B D I,N J O R,N F K O,P I L O,N F K Q,P B D F],[d1,l D J,e R D,i J G,i M L,d B T,d D G,c A E,x9,l1,j I G,o L K]), ([N E G J,P G O Q,P M Q R,N G K O,P I L O,N D G J,P G J L,P J O Q,P F J O,N I J R,P M Q S,N J O R,N F K O,N F K Q,P B D F,N B E G],[a1,a0,a6,a3,d1,e4,d Q F,c M O,c3,b5,l D J,v5,l I O,m6,f E I,f J R,o R T,j8,i J E,i J G,j G S,h O T,e T J]),
  ([P G J L,N F K O,N F K Q,P B D F,P M O R,P O R S,P J L O,P M Q R,N G K O,N I J R,P M Q S,N B E G,N J K O,N G M S,P J L Q],[a1,c0,a5,a3,a2,e4,b O K,b S M,b O O,t2,n8,f3,a7,l I I,l Q E,g8,l0,e0,b Q D,v5,l A S,l B B,f J R,f K K,c Q R,a O S,d O L,o S A,j E O,z4,f Q O,h G A,h G F,h Q I,i J G,i M L,x2,d D G,j8,h D G]), ([N B E G,P B D F,N L O R,N J K O,P K Q R,P K R S],[a1,a0,a6,a5,a3,a2,b8,d1,e4,o R S,f0,b2,c I O,b5,a9,c D I,a7,e7,c4,e I O,e I S,l O R,e A E,y6,q6,l Q K,b T S,c D R,c1,d E D,c F M,c F S,a S Q,g K B,g K D,o S B,b G J,d L R,e A R,f J R,v5,e0,l B M,d O Q,h L G,h L R,j I T,j5,n1]),
  ([N G J L,P B D F,N L O R,P K Q R,N E G J],[a1,a0,a6,a5,a3,a2,a4,b8,e4,b A T,d D R,c9,q5,a F I,c G J,d L R,a7,m4,e7,c4,j B Q,d S Q,a F J,f I S,f I T,c1,o5,o G K,l L E,y6,l Q K,f J R,h E Q,c F S,v5,f B A,e0,i D Q,j F J,d L D,h D Q,h L Q,f A O]), ([P F G K,P B E G,N E F I],[a1,a6,a3,a2,b G F,b5,a7,a S S,c7,a S R,c1,e S Q,f L Q,c M I]),
  ([P B D F,N J K Q],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,o R Q,d7,w0,b2,b5,a9,a7,c2,c4,e7,c G J,e I O,c I B,m A S,m B D,g S L,c J L,o S D,g S I,z1,y3,f M T,f O B,c F M,o S E,f Q O,g8,e0,j E J,h9,o S F,v5,y6,e S T,f L S,c M I]), ([P I L O,N F G K,P K O R,N B E F,P B E G,N G M R,P G I L,N E M O],[a4,b8,e4,l L B,j E J,v5,e7,c M I,y6,e S T]),
  ([P G M S,N G K L,N B E F,P B E G,P L O T],[a4,e4,o R K,e S T,z0,c M I]), ([N F G K,P G J L,N B D F,P B E G,P K Q R],[a1,a0,c0,a6,a5,a2,a4,b8,d1,b M L,b2,b3,b1,e5,b L O,a F G,c G J,e A L,a7,c2,z1,c4,y3,a I Q,g S O,m B D,b T Q,c J O,f O B,f O E,g S I,c F S,n1,f S E,q9,o S I,e0,l E E,g8,f6,b G Q,e I O,e I R,o S J,l O M,l Q K,l9,m B K,e G B,y4,e A T,b L L,u5,b O L,n K G,l B J,e S Q,h O F,d A L,a B J,c M L,f L J,d6,c O K,j J L,o G K,o G J]),
  ([P G J L,P B E G,N B D F,P K Q R,P K Q T],[a1,a0,j2,a6,a5,a3,a2,a4,b8,d1,e4,o S K,b M L,b2,h2,b3,b1,e5,a F G,c G J,d A I,a7,c4,b G D,o S F,a I G,c G K,g D A,g D G,c7,y3,m B D,n2,z0,c1,g J F,g J G,a J F,e S Q,f A D,h O F,c F S,m B K,f Q K,c M L,f L J,e I S,b E S,j G F,j G G,j E B,c B R,e L J,e0,c B Q,n7,v7,l I S,f O G,e E F,l O T,l Q A,l9,e L K,e G B,y4,j K Q,c B S,l G A,i R F,n J I,c O K,d6,h J T,f I O]), ([P B E G,N B D F,P K Q R,P K Q T],[a1,a0,a6,a3,a2,e4,o S L,a9,a7,y3,j B Q,n G L,a L L,e1,a L K])
]
private def rsF42 : List (List Lit × List Cid) := [
  ([P F G K,P J L Q,P F I O,P K Q R,P E G J,P J R S,P J O Q,P A B D,P B D E,P D F K,P D F G],[a1,a5,a3,a2,b8,e4,a S M,b G D,b G F,a7,c4,a Q Q,c7,j D E,e R T,c1,e Q F,i G G,e Q G,e Q J,j I O,j I Q,j O Q,j Q D,j Q L,e A A,l A G,l E F,i L J,e0,y4,a I E,i L L,m A G,d D I]), ([N E M Q,P L O Q,P A B D,P B D E,P K Q R,N L O R,N A E G,P G L O],[a5,a4,b8,d1,j I T,c4,l I Q,h D R,b B J,d D I,e Q F,i M D,i L L,e Q J,j Q L]),
  ([N G J L,N G K Q,P A B D,P B D E,P K Q R,P F I O,P J O Q,P D F K,P D F G,P K R S],[a1,a0,a5,a3,a2,b8,e4,b1,c G J,b G J,a9,e A B,a7,c4,n G L,c G K,c7,o4,y2,g L F,g L M,b R L,c1,c F S,b T S,e K D,o S O,v5,l B J,e0,u5,y4,l9,e A R,o S Q,e Q G,f G O,v4,h G G,c R J,h D S,h G B,d D I,i O F]), ([N L O R,P D F K,P A B D,P B D E,P D F G,P K Q R,N G K O,N J K O,P G J L],[a1,a0,a5,a2,a4,b8,e4,t2,b2,b R A,a7,v1,e7,c4,l0,e I O,d K F,b O K,l I I,g O I,b B J,l I S,e Q F,e0,g3,v5,h9,l A S,g D E,i G G,a Q Q,v7,e Q J,e R T,g D K,j Q L,l Q E,i L K,d D G]),
  ([P F G K,N J L O,P K Q R,P A B D,P B D E,P D F K,P D F G],[a1,a0,a6,a5,a3,a2,b8,b2,e5,i F G,b G D,b G F,a7,c4,a Q Q,a T S,c7,e R T,b E I,c1,x6,b E G,g D E,i G G,e Q F,m B K,e Q J,e I S,j Q L,i L J]), ([P E G K,P B D E,P K Q R,P A B D,P F I O,N J K O,P K R S,N B D F],[a1,a0,a6,a5,a3,a2,b8,e Q D,t2,e I E,b1,e5,d A I,b5,a9,c D I,a7,c4,h3,l0,a S Q,e A E,g O I,b E I,g K D,c1,b R L,b E G,d A T,e Q F,o S R,o S S,e6,l I S,o S T,l B J,l B L,u5,w7,d A Q,y4,t8,l9,i F O,f F F,g L F,l1,e8,x6,j B E,e Q T,j T Q,j T S,m E J,i L J,e E J]),
  ([N E F I,P K Q R,N B E G,N J K O,P K R S,N B D F],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,b1,d0,a L L,o0,n5,d A I,b5,a9,a7,c4,a L K,m B D,e1,c J O,o T A,g S I,d E B,d E E,c F S,l K S,l Q K,u9,b S D,f6,e0,g3,h9,l S J,j A T,j T O,e Q T]), ([N L O Q,P B D E,P A B D,P K Q R,N J K O,P K R S,N B D F,P E F I],[a1,a5,a3,a2,a4,b8,e4,d S T,f0,e6,e F L,e0,g3,d A I,a7,n2,e7,b J S,j D T,l A S,o T A,g J F,g J G,b B K,c F M,v7,y6,g O Q,g D K,h9]),
  ([P B D E,P A B D,N B D F,P K Q R,N J K O,P K R S,N B E G],[a1,a0,a5,a3,a2,a4,b8,d1,e4,o T B,e B L,b1,a9,c D I,a7,c4,j B T,o T D,e A E,m B D,b E I,c1,c J O,b E G,g Q L,e Q F,c F S,u9,f6,d E B,g O I,o T A,b J L,d A L,d A Q,i F M,i F R,j J G,e R J,e Q G,f G O,i G M,v4,t1,o A F]), ([P E M Q,P B F J,N F I O,N B D G,N G K Q,P M Q R],[a1,a0,a5,a3,a2,b8,a9,a7,c4,f G O,g B M,o A F,v4]),
  ([P D E G,N I Q R,P L O Q,N F J K,N F I O,N J K Q,P J L Q,P M S T],[a1,a0,a6,a5,a3,a2,a4,e4,e E A,e E D,o S G,e B M,o2,n5,e D J,a9,e D Q,g A K,l D D,o S M,u3,d D R,v6,l O T,a K L,c O K,e L K,d G K,n J F]), ([N K M S,P B F G,N B D J,N F I O,P L O Q,N E M Q,N B D E,N F J K,N J K Q],[a0,a6,a5,a3,b8,e4,e D R,e E A,e E B,b K D,e D K,e D L,d4,o0,c4,l D D,j J G,j B T,c I B,m B K,d A E,u4,c B R,e E J,e L J,g B G,c F S,c B Q,v7,o T G,m5,j G K,e A A,j G M,d A D,f B O,h A I,c O K,h L F,h L K,i R R,h O I,e S D]),
  ([P K M S,P D F I,P E G K],[a1,a0,a3,a2,b3,a9,a7,c7,g L F,c1,d6,f T Q]), ([N F J K,N F I O,N B D J,P L O Q,N K M S,N B D E,N J K Q,N G K Q],[a5,a3,b8,d G D,e E A,e E B,e E D,o S G,c4,a K G,o S M,c I B,o T I,a F K,u4,o T F,c F S]),
  ([N D E G,P F J K,P M Q R,N B D J,P L O Q,N F I O,N F J L,N B D E,P D F I,N E M Q,P J L Q],[a1,a3,a2,e4,h3,w3,m5,a7,j I O,d E R,e A A,j J E,d A D,f B O,h A I,c O K,c O L,h L F,h O L,i R R,e S D]), ([N F I O,P L O Q,N B D J,N B D E,N J K Q,P E G K],[a1,a0,a6,a5,a3,a2,b8,o S G,d Q Q,e B M,d7,w0,e I K,b2,e5,c T Q,a9,a7,c4,d A L,o S M,c I B,g O I,a Q I,o T J,u4,m B K,o T K,c F S,e I S,i G M,g B M,j I F,o T L,u3,d D R,v6,l I S,c O K,u1,f A K])
]
private def rsF43 : List (List Lit × List Cid) := [
  ([P D E G,P L O Q,P F I O,P E F I,N B E G,P M Q R,P E G K],[a1,a0,a5,a3,a2,a4,b8,b2,b1,a9,a7,f7,g A E,c4,c7,u3,g B M,c1,d D R,j I D,f T Q,g8,u5,e I O,y4,l9]), ([N E M Q,P L O Q,P E G L,P E G J,P F I O,P E F I],[a1,a0,a5,a3,a2,b8,j I T,j I D,b2,b1,e5,a S M,a9,a7,c4,u5,g L F,y4,m B K,l9,e I S,e A R,j I F,b G G]),
  ([P L O Q,P E G K,N B D E,N B D J,N J K Q],[a1,a0,a6,a5,a3,a2,b8,d1,d D D,o S G,o T M,d7,e I K,b1,o0,a9,a7,c4,d A I,o S M,g M T,j D R,c7,c D A,g O I,m B D,a F K,c1,c J O,d B J,g F K,c F S,o T O,m5,d A B,o T Q,b E Q,f G O,g B M,g B G,h G B,h M L,i G G,v4,d A E,l B J,c R J,u5,g L Q,y4,b4,t8]), ([P E G K,P A B D,N J K Q],[a1,a0,a5,a3,a2,b8,d1,e4,o S G,d7,w0,e I K,e5,a9,a7,c4,d A I,c G J,o S M,c7,c I B,g O I,m B D,c G K,c1,b Q Q,c J O,b R L,c E F,g O E,o T B,o T E,c F M,a F K,d B J,a R G,e R T,o T R,e6,e0,e7,j E J,v5,g B K,i G G]),
  ([P A B D,N J K Q],[a1,a0,a5,a3,a2,a4,b8,d1,e4,o S G,o T S,d T A,d7,w0,e I K,b1,d0,a9,a7,c4,c G J,o S M,o6,c I B,m B D,c G K,d E B,d E F,b A E,c J O,c E F,l K S,b R S,g S I,o T B,o T E,c F S,c T T,u9,g A O,f6,b D Q,e0,j D T]), ([N L O Q,P M O R,P D F I,P E F I],[a5,b8,e4,e6,e0,m E S,e7,j E J,c B J,g B K,i G L]),
  ([P J L O,P M Q R,P D F I,P L O Q,P E J L],[a1,a0,a5,a3,a2,a4,b8,e4,j J E,a9,a7,c4,g B M,u9,v4,g8,i F Q]), ([N J K Q],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,o S G,o T T,e B M,d7,w0,e I K,b2,b1,e5,a9,a7,c4,d4,e1,c G J,o S M,c7,c I B,m B D,i F S,c G K,c1,c J O,c E F,g F K,o T B,c F M,c F S,j B T,q A A,u9,f J G,f6,i F L,d E B,i F R,q A B,f I O,o T J,e A A,d6,m B K,e I S,j I O,f J J,n1,v4,h Q B,d2]),
  ([P D F I,P G J L,P L O Q,P E M Q,N D E M],[a1,a0,j2,a5,a2,a4,b8,d1,e4,i7,b M L,c3,b3,b1,e5,a7,f7,c4,i G L,l I L,a Q I,c F F,c D A,v4,d6,c A Q,i G M,e L A,i G O,o6,y2,g L F,g L Q,t1,f G O,n1,g M T,c B B,e E F,i F R,e K T,l9,h G B,h Q B,g L M,y4,h B M,l8,l F T,c O K]), ([N B D G,P I O R,N D E M,P K R S,N G K L,N G M Q,P E S T,N D F I,N A E M,N F M Q],[a0,c0,a5,a3,d1,i7,d B J,u5,f3,a9,a O Q,a R G,l I L,c L T,i M O,h F I,d A G,d A L,i G G,l B R,d E T,l E I,h M F,j B A,e Q T]),
  ([P A B D,P F G M,N G K L,N A E M,N J L O,N G M Q,P B D G],[a0,a3,d1,i7,h F J,a9,a Q D,i O R,l I L,a Q E,e8,g9,h D G,h G F]), ([P F I O,P I O R,N B E M,N G K L,N A E M,N J L O,N G M Q,P B D G,N D E M,P M S T],[a1,a0,a6,a5,a3,b8,d1,e4,i7,b2,c3,b1,u5,b5,a9,e I R,l B R,l I L,m E G,q A G,h Q B,i F R,e1,h O R,g9,g G E,h Q I,i T A,x2,c M E]),
  ([P B D I,P A D F,N A E M,N G K L,N J L O,N G M Q,P M Q S,P E M Q,P B D F,N B E M],[a1,a0,a5,a3,a2,a4,b8,d1,e4,i7,b2,c3,b1,a9,e A A,a7,z1,c4,c D E,e I R,x2,l I L,j5,m6,g T B,h Q I,g L L,g9,m E D,h F S,n L G,l B S,d R D,e3,h M B,h B F,h F Q]), ([N K M S,N G M Q,N G K L,N A E M,N J L O,P M Q S,P E M Q,N B E M,N D F I,N D E M,P E S T,N F M Q],[a1,a0,a5,a2,a4,b8,b2,b1,c2,a E F,e I O,e I R,b S F,l9,m D J,m E G,y4,q A F,q A I,a Q O,c R B,d A L,i0,q A J,c M E,y5,q A G,v3]),
  ([P M Q R,P G J L,P E M Q,N D E M,P E F J,P L O Q],[a1,a0,a5,a3,a2,a4,b8,i7,q A E,b M L,b2,b1,a S O,a7,f7,c4,o1,c J R,f G O,n1,u9,g S O,g K L,a E F,z1,g8,f6,e I R,m E A,l A A,q A K,g J G,g L F,e3,m5,j7,e1,e Q T,l1,j B E,e8]), ([P A B D,P B D E,P G M Q,N Q S T,P O R T,P K O Q,P E Q S,N A E G,N E G J],[a1,a0,a4,d1,i7,e Q O,l1,e8,i Q T,f0,m D A,m E F,j T R,j B F,e Q T])
]
private def rsF44 : List (List Lit × List Cid) := [
  ([P G J L,P E M Q,P L O Q,N D E M,N I L O,P E F J],[a1,a0,j2,a4,b8,d1,i7,q A E,q A L,b2,b1,e5,d0,e K G,h1,c F G,c A Q,c B O,d I D,e I O,e L F,n7,h M K,g L Q,g8,m B A,f F O,f O B,g Q B,j R D,q A M,e1,j7,e3,g J J,g J M,f0,m E F]), ([P G M Q,N K Q S,P K O R,N I L O],[a1,a0,a5,a4,b8,d1,b1,c4,u9,h1,j3,e L F,q6,m E F,g Q B]),
  ([P Q S T,P M Q S,N A B D,P L O Q,N G M Q,N G J L,P B D F,P B D J,P E M Q,P E G J],[a1,a0,a3,a2,b8,e4,i7,c K G,f Q T,b M K,d0,d E R,d L R,a9,e A A,a7,c K E,n L G,h O R,g L K,c7,j5,l B S,l D B,c F J,g M I,h L R,e3,c B R,d R D,d O Q,h O S,n7,h L S,m A I,l I A,c M E,y4,i S K]), ([N Q S T,P B D F,P E M Q,P D F G,N I L O,N K Q S,P K O R],[a1,a0,a5,b8,d1,e4,e K S,m E F,q A Q,b1,e5,c4,e L F,c A S,h1,l B Q,n1,h O R]),
  ([N M Q S,N G M Q,P G I L],[a1,a0,a5,b8,d1,d0,c4,m B A,c J R,n7,l K D]), ([N M Q R,N D F I,P B D G,P D F G,P E M Q,N K Q S,P K O R,N I L O],[a1,a0,d1,a O O,q A Q,b1,d O T,d Q J,e B E,h1,q A T,e L F,m E F,f G R,f Q T,h F J,h O R,e1]),
  ([N B D F,N K Q S,N J Q R,P L O Q,N G M Q,N G J L,P B D G,N A E M,N D F I],[a1,a0,a3,a2,b8,d1,e1,d A L,b1,b G J,a9,a7,c G A,h F J,b G I,h G G,i O T,d A O,h D S,i O I,d D I,l G E,l9,y4]), ([P E M Q,N D E M,N I L O,P L O Q,P E F J],[a1,a0,c0,a5,a3,a2,a4,b8,e4,i7,q A O,e5,f3,a9,a7,f7,c4,d L R,c F G,d T Q,i9,v4,c9,a R K,d B F,i F Q,o4,g L I,g L L,g M O,a R J,f0,q A Q,q B A,q A T,f G O,q B B,y5,q A S,c M F,q A R]),
  ([P B D F,N E M Q,P E F I,N D E G,P L O Q,P M Q R],[a1,a0,a5,a3,b8,d1,e4,i7,o O T,h3,h2,b1,e5,a9,c4,g I T,j I B,c D E,n2,f6,l7,l I L,g Q S,c A S,q2,j I F,g5,c9,n L L,c B G,b G D,e3,g8,e K T,g9,j7,e E F,e E I,f M O,f M S,o R K,l9,o R I,y4,l E I]), ([N D E M,P E F I,P L O Q],[a1,a0,a5,a3,a2,a4,b8,d1,e4,i7,b2,h2,b1,a9,a7,f7,c4,g I T,c D E,d3,n2,l I L,v4,g S O,b J O,q B D,d L I,h8,i M B,j I A,l7,o O T,o R G,q B E,e8,c B G,c9,f6,e1,d A L,c B F,g8,g5,l1,j I D,d R O,f F F,c B S,l9,y4]),
  ([N D F I,P L O R,P E G K,P D E M,N E M Q,P E F I,N B D F],[a1,a0,a5,a3,b8,d1,i7,e1,d A L,h2,b1,a9,j I D,l7,l I L,u5,b A E,y4,l9,f T Q,m3,c T T,e Q J]), ([P M Q R,N B D F,P E F I,N G M Q,P L O Q],[a1,a0,a6,a5,a3,b8,d1,e4,i7,q B F,b2,h2,b3,b1,b5,a9,c4,c D E,d3,n2,f6,i9,l I L,g B M,g S O,b J O,z0,w6,q2,j I F,l7,j I A,j G O,t1,j B Q,c B G,g8,e K T,e E F,q B G,d6,o T J,g A A,i R D,l9,f E B,f L J,y4,h F G,h O F,l E I,h D A,v6,c O K]),
  ([N L O R,N G M Q,P E F I,P L O Q],[a1,a0,c0,a3,e4,i7,q B F,b2,e5,f3,a9,g I T,e I O,c F G,d T Q,e L F,g8,l J E,q A T,j B Q,f0,g L L,l7,m E F,g B Q]), ([N G M Q,P E F I,P L O Q],[a1,a0,a6,a5,a3,b8,d1,e4,i7,q B F,q B J,b1,a9,c4,f6,h1,l I L,z0,g B M,q B I,a F I,q B E,f I O]),
  ([P E F I,P L O Q],[a1,a0,a5,a3,a4,b8,d1,e4,i7,q B F,q B K,b1,e5,d0,a9,c4,g I T,o O T,c F G,u9,h1,c B O,e L F,n7,m B A,f D B,g A F,g B Q,c Q L,g L I,g L L,f0,m E F]), ([P D E M,P G M Q,N E F I,P K O Q],[a1,a0,c0,a6,a3,a4,b8,d1,e4,o O T,c3,b1,e5,d0,e G S,a L L,o5,o0,f3,b5,i8,c F F,a L K,f B I,f D A,f D B,e Q G,a S J,a O Q,l4,e L A,h1,e M T,m B A,e1,m9,c L T,e O A,e7,n7,f L E,q6,o E A,c B O,l E L,l J K,q1,f L R,g G A,c M I,g9,z2,l R Q,m6,o B I,j8])
]
private def rsF45 : List (List Lit × List Cid) := [
  ([P B D I,P I L O,P G M Q,N E G J,N E F J],[a1,a0,a6,a5,a3,a2,a4,e4,c3,b5,c2,h K F,m6,f L R,f M T,h9]), ([P B E G,N E F J,P G M Q,P I L O],[a6,a5,a3,a2,a4,e4,b5,c2,z2,f M T,c M J,h9,f L R]),
  ([N A B D,N D F G,P A B E,P G M Q,P G R S,P Q S T,P I L R,N B D I,N D G I],[a1,a0,a4,b8,d1,j8,c L T,b1,e5,g Q B,c L G,c F F,g Q A,e L B,h1,o B I,c B O]), ([P F G M,N E F J,P B D F,P J K O,N D E M,P A B E,P G M Q,P Q S T,P I L R,N B D I,N D G I,N F G K,P G J L,P J L R],[a1,a0,c0,a6,a5,a2,b8,d1,q1,c D D,e G S,b L O,b0,c2,g9,f E J,g G I,w8,l R Q,h1,l J R,q B R,e7,x9,o O A,e8]),
  ([N M Q S,P B D F,P G M Q,N E G J,P L O Q],[a1,a0,c0,a6,a5,a3,a4,b8,d1,e4,i7,q B L,b2,b1,e5,d0,o9,a F I,b5,c4,c G D,e K I,e M T,c D E,a L L,n5,d3,c F G,m B A,f I R,c J R,c G B,c E O,a M D,q B M,j6,n7,m9,c9,d J T,l4,h1,e O A,c B O,e7,l D M,q6,g I D,f0,l J K,l Q S,g G A,l G B,l6,e3,g J J,o3,q B O,q B Q,x4,c M M,q B S,i G A,o B K,h T Q,f A A]), ([N F G Q,P E M Q,P L O Q,N D E M,P J L O],[a6,e4,l D Q,l D M,o3,q B D]),
  ([N I L O,P G M Q,P L O Q],[a1,a0,a6,a5,a3,a4,b8,d1,o O T,q B L,b2,b1,e5,d0,b5,c4,a L L,o0,d3,c F G,o1,u9,a L K,q B M,e K G,h1,q B D,c B O,d R A,e I O,e L F,a S K,o3,n7,a R T,q D A,l E D,m B A,b S M,f F O,g G J,g K O,j Q S,b S L,i G A,q A M,f K G,e1]), ([N Q S T,N E G J,P G M Q,P K O Q,P B D E,N D F I,P F G Q,P D I K,P F J L],[a1,a0,a6,a5,a3,a2,a4,b8,d1,b2,b1,b5,c4,e M T,u9,b S M,f F O,g G J,j R D,e K G,h1,b S L,i G A,e I O,e7,f K G,l A Q,e1,g O Q,q A M,e M O]),
  ([N E F J,P G M Q,P L O Q],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,e4,i7,q B L,q D B,b2,h2,b1,e5,d0,a L Q,c T Q,o3,a S M,f3,b5,c2,c4,n5,g D O,l D M,l E A,q B Q,d3,c F G,d K R,b A E,q B O,o1,u9,a J E,q B M,d D M,x4,l4,h1,a I M,q D D,e O A,e7,g K O,g Q T,m B A,q6,q B T,n7,f0,a G R,e1,d A G,e8,i I T,i Q T,e Q O,j R K,o B K,l J R,g D I]), ([P F G M,P E F J,P J O Q,P K O Q,P G J O,P F G Q,N E F I,P G M Q],[a1,a0,a5,a3,a2,a4,b8,d1,e4,q B M,b1,d0,a S O,c2,f7,a S I,f L R,g G I,g G J,w8,m9,c M I,h1,e M T,m B A,e7,g I D,n7,q6,l Q S,l J R,f0,l G B,g J J,t1,e3,i A L,i I M,f A A,j R K]),
  ([P G M Q,P L O Q],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,i7,q B L,q D B,q D E,b1,e5,d0,b5,a9,c2,c4,c D E,o0,g D O,l A G,l D M,l E A,c F G,o1,u9,c E O,l4,h1,q D F,e O A,e7,h9,f F K,f M T,g O Q,c F M,f0,g J J,g L I,e3,j7,e1,l1,e8,i Q T,e Q O,j Q S,j R E,m B A,l E L,n7]), ([N D E M,P D F J,P O R S,P L O Q,N I L O,P E F J],[a1,a0,a6,a3,a4,d1,i7,q B F,q D G,q B D,b1,a9,f7,c D E,a L L,h8,f6,l7,l I L,i M B,a L K,e8,g5,c9,g8,d R O,l9,f F F,f M O,l1,j7,e1]),
  ([P A B D,P O R S,P L O Q,N E G J,P D E M],[a1,a0,a6,a4,d1,e4,i7,q B L,q D G,b2,q5,b1,n G L,o0,l I L,f6,g8,v1,e Q J,e I O,g5,l9,m3]), ([P K M S,P B E G,P B D E,N G K L],[a1,a0,a3,a2,a4,d1,i7,a9,a7,l I L,l O M,f M O,f I T,g5]),
  ([N F G M,P L O Q],[a1,a0,a6,a5,a3,a4,b8,e4,i7,q B L,q D G,b1,a9,c4,c D E,a L L,o5,o0,n5,b I L,e B E,l B S,l D B,f6,l B T,a L K,l B R,l D M,d J B,e3,u5,y4,q D I,f D A,l7,q D J,e1,j7,q D K,l9,d O Q,e E F,g8,c9,h L R,h E Q,i D O,f B A]), ([P O R S,P D E M,P L O Q],[a1,a0,a6,a3,a2,a4,b8,d1,e4,i7,q B L,q D G,q D L,b2,b1,e5,b5,a9,a7,c D E,a L L,o5,n5,f6,c F G,i9,l I L,c E O,a L K,l J E,w6,b O M,b Q D,f0,q6,f D B,j G O,j G Q,j G S,l7,g9,b F T,z5,q D J,l J B,e1,f K B,f K D,l O L,l O M,l O Q,y6,c B M,l9,n7,e I O,e L F,l A J,g8,m E F,o3,c9,l S G,q2,f B G,h E Q,e3,f B D,i B B,i D O,l I B,h L R,d J J,d O Q,j D K])
]
private def rsF46 : List (List Lit × List Cid) := [
  ([N G J L,P F J Q,P B D F,P M Q R,N E M Q,P A D E],[a0,a6,a5,a3,a4,b8,i7,b G J,a9,c4,b G I,l7,o3,c9,q2,h E Q,e3,f B A,i B B]), ([N A B D,P D E M,P L O Q],[a1,a0,a6,a5,a3,a2,a4,b8,e4,i7,q B L,q D G,q D L,q D M,b2,c3,b1,a L T,b5,a9,a7,c4,a L L,o5,n5,y4,e M K,f6,i9,g S O,a L K,m R R,w6,l G F,e1,f D A,g D T,j G O,l E E,g9,l E I,y8,f K B,l O M,l Q F,l G E,q D O,g8,e I R,m D J,m E G,f D G,l O R,j O R,j Q F,l F T,g5,q2,h E Q,f B A,i B D,i B L,i S J,h K F,c M E]),
  ([P D E M,P L O Q],[a1,a0,a6,a3,a4,b8,i7,q B L,q D G,q D M,q D Q,b2,b1,b5,a9,o0,n5,y4,f6,i9,v1,e Q G,e Q J,w6,g5,l7,j G O,c9,l E I,g8,j Q F,e I R,m E G]), ([P A B D,N F G K,P L O Q,P K R S,P B D J,N E G J],[a1,a0,a6,a2,a4,b8,e4,q B L,q D G,q D R,l1,b2,b1,e A L,n G L,n5,f7,f6,g8,g5,e I O,f F F,f F J,l9,l E I,y4]),
  ([N E M Q,N J L O,P L O Q],[a1,a0,a6,a3,a2,a4,b8,i7,o O T,q B L,q D L,q D R,b2,c3,b1,b5,a9,a7,a L L,n5,f7,h8,e I O,e I R,f6,i9,l7,a L K,e8,m E G,g5,w6,j G O,g9,q D S,e1,f K B,l O M,l O R,l9,y4,i T M,l E I,c M E,f M S,m6]), ([N J L O,P L O Q],[a1,a0,a6,a5,a3,a2,a4,b8,d1,i7,q B L,q D G,q D L,q D R,q D T,b2,b1,b5,a9,e A A,a7,c4,o0,e I O,u6,e I R,f6,o1,l I L,q A E,g S O,h1,m A T,m E A,f G O,n1,g K L,l A A,q A K,g F S,l O M,g9,f K B,j A T,e1,e Q T]),
  ([P L O Q],[a0,c0,a6,a3,a4,i7,q B L,q D G,q D R,q E A,f3,b5,a9,f7,g8,a S J,c9,m9,a S K,l7,l J B,q B D]), ([P A E M,P M Q S,P E M Q,P E M O],[a5,a2,m7,f G R,c2,e O O,f G J]),
  ([N J L R,P E M O,N K Q S,N K O Q],[a1,a0,a5,a2,b8,b2,d0,c2,e M B,e J B,m B F,m E E,d8]), ([P B D E,N A D F,P F J O,P I K O,N B D G,P I L R,P M Q R,P D F G,P G O Q,P A B D,P E S T,P E Q S],[a1,a0,c0,a5,a3,a4,b8,e4,i7,m7,a F O,e Q T,e Q O,b2,v0,a9,c4,e6,i Q G,d3,b L M,u9,e7,l F D,l J A,j B D,c E G,a M R,h Q T,h R B,t1,c Q A,i K L,h B L]),
  ([P D F G,N G M Q,P A B D,P E M Q,N D E M,P E G J],[a1,a0,c0,a5,a3,a2,b8,d1,e4,i7,m7,b2,v0,b1,f3,a9,a7,c2,e6,e G G,e0,g3,d3,c F E,o6,g L L,l I L,c7,v4,b S F,e7,l A F,l A G,b S A,i G G,g M A,h9,b M I,g M L,i G I,v5,l B A,a Q E,b F T,g O F,a Q D,q A T,f0,b F M,g L I,j E M,b F K,i5,q E D,q E E,c A T,h F J,h F S,d B F,g L T,l K G,l K Q,n7,l A A,l G B,q E F,h M G,h M J,t1,c Q A,i G M,h B L]), ([P I L R,N D F M,N D G J,P E G J,P A B D,P A B F,P E M O,P D I K,P G I L,N G M Q],[a1,a0,a6,a5,a3,a2,a4,b8,e4,i7,m7,l K D,d Q D,l K M,b5,a7,c4,e6,e0,l7,b S D,o1,e7,l A G,n1,h9,g K L,j5,o K J,i M O,l5,e8]),
  ([N G M Q,P A B D,P E G J,P E M Q,N D E M],[a1,a0,c0,a6,a5,a3,a2,a4,m7,q E G,b2,c3,f3,b5,a9,a7,c2,e0,e M A,c Q S,d A I,d L R,d3,d L M,o1,v4,j D D,a A S,j E O,q A T,q E D,a E K,h F I,h D I,x4,q E I,d B T,i J K,b L G,g K F,g K O,e O O]), ([P M Q S,P G M Q],[a6,a5,a3,a2,a4,e4,m7,b5,c2,g Q B,e0,g G J,e O O,h9,g O M]),
  ([N F G M,P A B D,N D E M,P Q S T,P I L R,N J M O,N A E G],[a1,a0,a5,a2,a4,b8,e4,m7,c T L,v0,b1,e M D,l E L,e6,e0,c F E,e7,h9,c I K,o K K,g O Q,e O K,y5,e J E,l G G,j R E,h E I,h M O,f D K,i Q L]), ([P D F G,P A B D,N D E M,P E M O,P G M Q,P F G M],[a1,a0,a5,a3,a2,b8,d1,m7,q E K,a Q E,i Q F,b2,v0,d0,b G K,a9,a7,c2,e6,e K I,e M T,a Q D,d3,m B A,a Q T,v4,g D I,e7,e R K,j6,a O G,d B F,l J T,j R K,e Q O,f D K,h M J,h B J,c Q A])
]
private def rsF47 : List (List Lit × List Cid) := [
  ([P A B D,P E G J,N D E M,P E M Q],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,e4,i7,m7,q E J,b2,c3,d0,f3,b5,a9,a7,c2,c4,e6,q E K,d3,o1,f E S,c7,u9,e7,e M T,m B A,g M A,q6,n7,f0,l G J,q E L,g L I,j E M,w8,i5,q E M,c Q R,d A G,d L M,a A S,e R E,l J R,f A F,g K I,x2,i J J,x4]), ([N D I K,N B F I,P E G J,N A E M,N B F J],[a1,a0,a5,a3,b8,i7,m7,b2,t1,c3,a S M,e6,d3,l B F,g J M,e7,c R L,x4,h B D,h G D,o K O]),
  ([N M Q S,P A D F,P B D G,N G M O,P E G J,P F J K,P G J L,P G I L],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,m7,q A T,b J E,b2,d0,a S M,b5,a7,c4,e K I,e6,e0,e M A,m B A,o1,c J R,e7,h9,j E O,j6,n7,q6,f D O,j O D,l J T,l G J,f0,a G K,z4,f Q O,g K I,g J J,h Q K,h Q M,i5,q E Q,i J J,h E B,h T S,e T S]), ([P I K O,P I L R,N D G O,N A B D,P D I K,N D F G,N B E O],[a6,a5,a3,b8,m7,i J D,h R S,b5,e6,j8,e7,i T F,g G S]),
  ([P I L R,N B E Q,P B D F,P E M Q,P Q S T,P E G J,N D F G,P B D G,N A B D],[a1,a0,c0,a6,a5,a3,a2,b8,e4,i7,m7,a K A,c3,b1,a L G,a O T,a S M,f3,c Q S,b5,d L Q,d L R,m8,a7,c2,c D E,e6,e G G,e0,e M A,c F E,h3,e3,d L M,o6,j J I,g M A,g L S,e7,l B B,j E O,c B J,a T R,h Q M,l K M,a K B,c B R,o K K,h O T,h Q L,i A A,w8,l J R,q E R,z4,q E Q,q E S,i5,g J J,f0,g K B,g O F,i J G,b Q L,j8,n L G,x2]), ([P L R S,N D G K,N A B D,N B E M,N D F G,N O Q S,P E G K],[a1,a0,a6,a5,a3,a2,m7,c3,d0,b5,d Q G,e0,g O A,m B F,g9,g G A,h Q I,i J S,x2,j8]),
  ([P Q S T,N D F G,P B D F,P E M Q,P E G J,P B D G,N A B D],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,e4,i7,m7,b2,b1,a O T,a S M,f3,c Q S,b5,d L Q,d L R,m8,a7,c2,c4,e6,e0,e M A,c F E,e3,d L M,o1,o6,l I L,g M A,e7,j E O,c B J,f E Q,o K K,d8,w8,q E R,f G R,f Q T,g K O,h Q B,h Q L,h Q M,b L G,q F A,q E Q,j6,n7,j O D,q E T,e T S,w2,h E B,h E D,h E F,c O F,i J J,h Q I,i5,c S Q,g J J,g O F,c T M]), ([N D F G,P E G J,P B D F,P E M Q,P B D G,N A B D],[a1,a0,a6,a5,a3,i7,m7,q F B,b2,c3,d0,b5,d L Q,d L R,d L T,e O O,g L L,g M J,m E E,l0,e J B,i J B,l K Q,g G Q]),
  ([N Q S T,P D F G,P B D F,P E M O,N K Q S],[a1,a0,a5,a2,d1,e4,m7,e K S,e5,c2,e M T,e O O,c A S,q E K,f Q L,l B Q,h O R]), ([P M Q S,P D F G,P B D F,P I L Q,P E M Q,P Q S T],[e4,q E K,f Q T,l B Q,h O R]),
  ([P E G J,P E M Q,N D E M],[a1,a0,a5,a3,a2,a4,b8,d1,e4,i7,m7,q E O,b2,c T L,c3,b1,d0,a9,a7,c2,e6,e G G,e0,d3,c F E,o6,f M J,g L L,l I L,c7,v4,c I O,e7,l A G,b J O,b S A,c B J,g M A,d2,b B E,i G L,e1,q F D,f J R,f J S,v5,b F T,g O F,f0,g L I,j E M,i5,q F E,d8,m B F,n7,c B R,l K M,q F F,f K E,q A T,l F D,q1,j R F,l A L,g O Q,e J E,l G G,h E A,f K R,h E J,h A G,e T I,f A A,h Q D,i A E,j8,i T Q]), ([P B D F,P D F G,P Q S T,N E G J,P G M Q],[a1,a0,c0,a5,a2,a4,b8,d1,e4,m7,q1,q E K,b2,c T L,c3,b1,d0,o9,c2,e6,e0,e K I,d3,c F E,m B A,e7,h9,c I K,n7,f F K,f M T,g O Q,e O K,l E L,y5,h D E,c M M,j7,m6,j R E,c R L,j8,f A A,i G E,i T Q,h T Q,i A E,l D R,h E A,e J E]),
  ([N F G M,P A B D,P Q S T,N D E M,P I L R,P I K M,N E G J],[a1,a0,c0,a5,a2,a4,b8,e4,m7,o D D,b2,v0,b1,o9,c2,f7,l E L,e6,e0,d3,c F E,c T T,e7,h9,c I K,b S F,f F K,g O Q,e O K,q F I,h D B,l G G,j R E,c Q A,e Q O,h M Q,i Q L]), ([P D F G,P G M Q,N D E M,P Q S T,N E G J],[a1,a0,c0,a5,a2,a4,b8,d1,m7,q E K,q F I,b3,d0,o9,a7,f7,e6,e K I,m B A,c8,d6,h3,e7,n7,e1,q6,a A L,q F J,f0,e T D,a Q E,q E M,a J B,a Q D,i I T,e R K,e8,l5]),
  ([P A B D,P G M Q,N D E M,P E M Q,N D F G],[a1,a0,a6,a5,a3,a2,a4,b8,d1,m7,q E K,q E O,b2,c3,d0,a O T,c Q S,d A I,b5,d L R,c2,e6,o D D,d3,m B A,e3,a A S,o1,e7,b I K,f E J,w8,j6,f A F,q6,b I J,l J T,x2,f0,e R E,g K I,x4,o O A,i J J,e8,i5,x9,g J J]), ([N E M O,N B E F,N A B D,P F J K,P J K O,N D E M],[a1,a0,a5,m7,j E K,c3,e0,h K F,i I S,j8])
]
private def rsF48 : List (List Lit × List Cid) := [
  ([P F G M,P G M Q,N A B D,P Q S T,N E G J,N D E M],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,m7,b I K,q E K,q F K,b2,c3,d0,o9,b5,c2,e6,e0,b I J,a O T,c L M,d L R,m B A,o1,f L R,w8,e7,e3,j6,q6,l J T,f0,g K I,q F M,f Q O,j R K,z1,c M M,m6,f A A,j8,h T S,i J K]), ([P G M Q,P Q S T,N D E M],[a1,a0,j2,a5,a2,a4,d1,o O T,q E K,c3,c2,q F G,e K I,q F K,c A Q,q F L,q F O,v3,n O G,f M T,m6]),
  ([N A B D,N B E Q,P G J L,N G M S,P Q S T,N D E M,N B E M,N B D I],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,e4,i7,m7,q F Q,j8,b M L,b1,d0,b L O,b5,a7,c2,z1,e6,e0,g S R,l I L,c F E,q A T,o1,v4,b S F,e7,i I S,c B J,g K O,d2,h9,q9,d8,i G L,h Q B,q F G,e1,i J S,j7,h O R,y6,e3,i J E,f0,g G S,l E B,m B F,q E E,n7,l K Q,i T F,i A A]), ([P Q S T,P E M Q,N D E M],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,e4,i7,m7,q F G,q F Q,c3,d0,f3,b5,a9,c2,f7,e6,e0,o9,o1,g S R,l I L,b S F,c Q L,m5,c9,d J T,e7,m9,h9,q A T,b F M,c K G,f G R,f Q T,g K O,l A B,b F K,c K E,a E F,z1,f D K,g G O,c M M,m6,l Q E,f A A,q F R,l1,e8,i M O,i O R,h F I,h F J,d A G,h F S,i G G,v5,y6,f0,i I T,i Q T,d8,i5,q E E,m B F,l K G,l K Q,n7,l G B,q E F]),
  ([P J L R,P D F G,N B D G,N Q S T,P B I K,P D J K,P A B D,P B D E,P E M Q,P G J L],[a1,a5,a2,a4,d1,e4,m7,a L A,l K Q,c2,e M T,e G G,e0,g3,e O O,q E K,b O J,g O M,l K G,h9,l A A,e Q T,j A T,j B B,l Q D,h R A,l0]), ([P D F G,P E M O,P E M Q,P A B D,N D E M],[a1,a0,a5,a3,a2,a4,d1,e4,i7,m7,q E O,q F S,b2,v0,d0,a9,c2,f7,e0,n G L,e M T,e O O,d3,l I L,m5,q E D,g O M,i G G,a E F,h9,v5,l1,h D B,a Q E,e8,c Q A,a Q D,h F J,q F T,e J B,m B M,m E E,b F E,j B F,b D J,e Q T,h5,j T T,l S S,m D M,d B J,g E R]),
  ([P E M O,P A B D,P E M Q,N D E M],[a1,a0,c0,a6,a5,a3,a2,a4,b8,d1,i7,m7,q E O,q F S,q G A,c3,f3,b5,c2,c4,e0,e M T,e O O,d A I,q F L,d L M,o1,q E D,g K F,a E F,h F I,l1,h D E,i J K,e8,c R M,i M O,l K D,g K L]), ([P A B D,P E M Q,N D E M],[a1,a0,c0,a6,a5,a3,a4,b8,d1,e4,i7,m7,q E O,q F S,q G B,b2,c3,b5,f7,c4,e0,g3,o9,e M T,e O O,d A F,d L G,m I R,d3,i I Q,d J T,i I S,m9,q E K,h9,l0,f I G,l Q D,x7,g G O,x4,d B T,c J M,i I R,l K D,e K Q,f G O,l A A,c G L,a E F,e Q T,l1,j B F,e8]),
  ([N E M O,P E G Q,N E G J,P O Q S,N A B D,N D E M],[a1,a0,a6,a5,a3,a4,e4,m7,m I R,c3,b5,f7,e0,i I Q,d J T,i I S,j E J,h9,l0,j8,l Q D,m6,f L S,e S T,c M I]), ([P E M Q,N D E M],[a1,a0,a6,a5,a3,a2,a4,e4,i7,m7,q F G,q F S,q G D,c3,b3,d0,b5,a9,c2,f7,b B T,e0,e O O,i9,c9,d6,g O M,q G E,w6,e1,h9,f Q L,z1,h O R,m6,j8,i J E,g G Q,b R K,l K Q,l K S,q E E,g9,g G D]),
  ([P G M S,P B E G,N E F I,P F G M],[a6,a3,a4,b5,e S T,f L S,c M I]), ([P B D I,N D E M],[a1,a0,a6,a5,a3,a2,a4,b8,e4,i7,m7,q G F,b2,c3,b5,a9,c2,f7,e6,e0,d L I,h8,o O T,d3,i9,l7,q9,j J A,h3,e7,l A G,c J E,w6,m6,i I Q,i I S,j E J,h9,j G O,l0,q G G,v5,l Q E,y6,d R L,j J D,o G B,i5,y7,i I R,l G B,c R L,j I G,h B S,h K F,h E T,e S M,f A T,h B A,h S O]),
  ([N D E M],[a1,a0,a6,a5,a3,a2,a4,b8,e4,i7,m7,q G F,q G I,b2,b5,a9,c2,f7,e6,e0,h8,d3,i9,q9,j J A,h3,e7,e8,x4,w6,i I S,h9,i I R,j G O,j8,i5,v5,j J D,d R L,l A S,y6,q2,f E K,x9]), ([P I L R,N G O R,N E M Q,P G I L],[a6,a5,a3,e4,l K M,b5,l F D,j G S]),
  ([P A B D,N E M Q,P B D E,P G I L,P D I K,P F G M],[a1,a0,a6,a5,a3,a2,a4,b8,e4,i7,m7,q G J,b2,d0,b5,a9,c2,v1,e6,e0,e Q J,t9,i9,l7,h3,e7,j O K,w6,c9,j Q I,j G O,v5,y6,f0,j J D,i5,i I B,j Q G,q G K,n7,l Q A,m B F,e J B,m E E,x0,j S O,h G L,d L K]), ([P Q S T,P D F G,P B D F,P O Q S,N G M T],[a5,a2,l S M,c2,e B G,f T E,h S G])
]
private def rsF49 : List (List Lit × List Cid) := [
  ([N G M S,P L R S,N E M O,N E G J,P B D F,P F G M,N G M Q,N F G K],[a1,a0,a6,a5,a4,b8,e4,i7,m7,b2,q5,d0,b0,d T K,e6,e G G,e0,l O Q,l Q I,e7,j E F,j E J,v5,g9,o5,y6,f K D,f0,l J E,o G B,m B F,e E S,q G M,m E E,e J B,l Q A,b G I,c9,o3,h E Q,j E K,f A R,e3,h S I]), ([N D F G,N E M Q,P D I L],[a1,a0,a6,a5,a3,i7,m7,d0,b5,d M A,e0,w6,i J E,j G O,j G S,g9,l K S]),
  ([P O Q S,P I L R,N G M S,P B D F,P D F G,P B D E,P G O S,P E F O],[a5,e4,m7,q G J,b T A,l G M,g3,f K G,j O S,l F K,f J Q,l R G]), ([N E M Q,N B D I,P F G M,N E M O],[a1,a0,a6,a5,a3,a4,b8,e4,i7,m7,q G J,o O T,b2,b5,a9,c4,e6,e G G,e0,g3,a L T,d3,i9,l7,e7,j E F,j E J,x4,w6,b F T,a L L,o5,o0,j G O,q A T,a L K,q G L,v5,e1,j8,f K S,i G S,q G Q,f K B,y6,q G O,f0,n7,l J E,l G J,l G M,q G K,i5,c K B,b T B,q G R,e O E,c K E,f D G,j O T,j Q G,i S O,i I B,i B E,h E Q,f B A]),
  ([N B D I,N E M O,P F G M],[a1,a0,a6,a5,a3,a2,b8,d1,e4,m7,q G J,q G S,b1,d0,e G S,b5,e6,e G G,e0,c F E,e7,j E F,j E J,c B J,b F T,a L L,a S I,o5,o0,a L K,a M D,f D B,e Q G,e M T,m B A,q6,q A T,e1,c L T,j8,n7,f L R,q1,l J K,c M I,j E E,o B I,g9,l R Q]), ([N D F G,N E M O,P F G M],[a1,a0,a6,a5,a3,b8,e4,m7,m I R,q G T,b2,c3,d0,a L G,a O T,b5,d L Q,d L R,e6,e0,e M A,d3,h3,e3,e7,j E J,j E O,m6,o S F,q G G,g9,d M D,l K A,l K S,y6,f0,j E K,h K F,q B O,e S M,f M A,l J E,i5,i J D,c R L,h B A,h B S,h S O,h E T,f A T]),
  ([N D E G,P F J O,P M O R,P F G M,P D F G,P B D I,N D F I,N E M Q,N E G O],[a1,a0,a5,a3,b8,d1,e4,i7,m7,h3,a L I,a G O,i G T,b2,c3,a9,e6,e0,f K B,e3,d3,l I L,e7,q2,f J R,h K F,v5,e S M,y6,f0,i I E,j J D,c R O,i5,a D M,i I B,h E R,c R L,f A T,h B A,h S O]), ([N E M O,P F G M],[a1,a0,a6,a5,a3,a4,b8,d1,e4,i7,m7,q G J,q G T,q I A,b2,c3,d T K,b5,a9,e6,e G G,e0,a L T,d3,l I L,e7,j E F,j E J,l A G,b F T,a L L,o5,a L K,a G O,f J R,q1,f K B,f K R,v5,q A T,l Q E,y6,f D B,f0,l7,l J E,m6,q G O,i5,n7,l G B,l G G,q G K,f O J,q I B,h E Q,f A T,h S I,h S K,a L M,e3,c R L,d K R,j E A,h S O,h K F,h B A,e S M]),
  ([P F G M],[a1,a0,a6,a5,a3,a2,b8,d1,e4,m7,q G J,q I D,b2,d0,b5,c2,e6,q9,g B I,w8,e7,e O O,g B K,g B Q,m B A,j6,n7,l J T,l J R,b G J,b F T]), ([],[a1,a0,a6,a5,a3,a2,a4,b8,d1,e4,m7,q G J,q I E,c T L,v0,b1,d0,a9,a7,c2,e6,e0,i8,c F E,c7,e7,h9,c I K,b S F,g A D,g F D,g F F,m I R,e O K,q E K,e O O,f B T,f J I,m B A,o5,c Q L,d4,n7,g M A,j L M,l G G,e J E,j B K,h O A,e S L,h A I,h T O,h E G])
]

private def rupStepsF : StepTree := .node (.node (.node (.node (.node (.leaf rsF0) (.node (.leaf rsF1) (.leaf rsF2))) (.node (.leaf rsF3) (.node (.leaf rsF4) (.leaf rsF5)))) (.node (.node (.leaf rsF6) (.node (.leaf rsF7) (.leaf rsF8))) (.node (.leaf rsF9) (.node (.leaf rsF10) (.leaf rsF11))))) (.node (.node (.node (.leaf rsF12) (.node (.leaf rsF13) (.leaf rsF14))) (.node (.leaf rsF15) (.node (.leaf rsF16) (.leaf rsF17)))) (.node (.node (.leaf rsF18) (.node (.leaf rsF19) (.leaf rsF20))) (.node (.node (.leaf rsF21) (.leaf rsF22)) (.node (.leaf rsF23) (.leaf rsF24)))))) (.node (.node (.node (.node (.leaf rsF25) (.node (.leaf rsF26) (.leaf rsF27))) (.node (.leaf rsF28) (.node (.leaf rsF29) (.leaf rsF30)))) (.node (.node (.leaf rsF31) (.node (.leaf rsF32) (.leaf rsF33))) (.node (.leaf rsF34) (.node (.leaf rsF35) (.leaf rsF36))))) (.node (.node (.node (.leaf rsF37) (.node (.leaf rsF38) (.leaf rsF39))) (.node (.leaf rsF40) (.node (.leaf rsF41) (.leaf rsF42)))) (.node (.node (.leaf rsF43) (.node (.leaf rsF44) (.leaf rsF45))) (.node (.node (.leaf rsF46) (.leaf rsF47)) (.node (.leaf rsF48) (.leaf rsF49))))))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_F : checkProof initClausesF origSpecsF rupStepsF = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1
  intro fn
  dsimp only
  intro hp hm5 _ hm6 p0 p1 p2
  by_contra hj
  have hnc : ¬ CupCap6 fn := not_cupCap6_of_hyps (mono_of_packet hp) hm5 hm6 hj
  have he0 : EvalCl fn [P I J K] := ⟨P I J K, List.Mem.head _, p0.1⟩
  have he1 : EvalCl fn [P J K L] := ⟨P J K L, List.Mem.head _, p0.2⟩
  have he2 : EvalCl fn [N G I J] := ⟨N G I J, List.Mem.head _, p1.1⟩
  have he3 : EvalCl fn [N K L M] := ⟨N K L M, List.Mem.head _, p1.2.1⟩
  have he4 : EvalCl fn [P D E F] := ⟨P D E F, List.Mem.head _, p1.2.2.1⟩
  have he5 : EvalCl fn [P O Q R] := ⟨P O Q R, List.Mem.head _, p1.2.2.2⟩
  have he6 : EvalCl fn [P F G J] := ⟨P F G J, List.Mem.head _, p2.1⟩
  have he7 : EvalCl fn [P K M O] := ⟨P K M O, List.Mem.head _, p2.2⟩
  cases hsp : fn 3 5 10 with
  | true =>
    have hspE : EvalCl fn [P E G M] := ⟨P E G M, List.Mem.head _, hsp⟩
    have hinitT : ∀ cl ∈ initClausesT, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesT, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
      · exact he4
      · exact he5
      · exact he6
      · exact he7
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitT cert_ok_T
  | false =>
    have hspE : EvalCl fn [N E G M] := ⟨N E G M, List.Mem.head _, hsp⟩
    have hinitF : ∀ cl ∈ initClausesF, EvalCl fn cl := by
      intro cl hcl; simp only [initClausesF, List.mem_cons, List.not_mem_nil, or_false] at hcl
      rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact he0
      · exact he1
      · exact he2
      · exact he3
      · exact he4
      · exact he5
      · exact he6
      · exact he7
      · exact hspE
    exact checkProof_sound (mono_of_packet hp) hnc hinitF cert_ok_F

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H1 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1.main
