import OMAReductions.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1

-- Credit: @skhakim

/-!
# Proof of `Erdos107.erdos_107.R1.H1.R1.H2.R1.H2.R2.H2.R1.H4.R1.H2.R1.H1`

Verified kernel-checked V16 Trie-LRAT refutation (2347 original clauses, 561
learned clauses, 17975 unit-propagation hints, max 81 hints/step) showing that no
16-element rank-3 signotope satisfying the case hypotheses can avoid `joined 4 4 ∨ joined 5 3`.
Uses pure zero-arithmetic 16-way depth-3 trie kernel reduction (`rfl`, zero `native_decide`,
zero `sorry`, standard axioms only).
-/

namespace Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H3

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
private abbrev a0 : Cid := a A A
private abbrev a1 : Cid := a A B
private abbrev a2 : Cid := a A M
private abbrev a3 : Cid := a A G
private abbrev a4 : Cid := a A F
private abbrev a5 : Cid := a A K
private abbrev a6 : Cid := a A L
private abbrev a7 : Cid := a A J
private abbrev a8 : Cid := a A D
private abbrev a9 : Cid := a A E
private abbrev b0 : Cid := a A I
private abbrev b1 : Cid := c A I
private abbrev b2 : Cid := c T T
private abbrev b3 : Cid := o S K
private abbrev b4 : Cid := b K O
private abbrev b5 : Cid := e T K
private abbrev b6 : Cid := d O B
private abbrev b7 : Cid := b K M
private abbrev b8 : Cid := n A L
private abbrev b9 : Cid := o T G
private abbrev c0 : Cid := d K E
private abbrev c1 : Cid := e K J
private abbrev c2 : Cid := d B M
private abbrev c3 : Cid := e L F
private abbrev c4 : Cid := i T R
private abbrev c5 : Cid := n K D
private abbrev c6 : Cid := c L I
private abbrev c7 : Cid := c T O
private abbrev c8 : Cid := c F J
private abbrev c9 : Cid := b B T
private abbrev d0 : Cid := d I S
private abbrev d1 : Cid := f R I
private abbrev d2 : Cid := i A F
private abbrev d3 : Cid := g F O
private abbrev d4 : Cid := h D O
private abbrev d5 : Cid := q K L
private abbrev d6 : Cid := e L M
private abbrev d7 : Cid := a S L
private abbrev d8 : Cid := c Q B
private abbrev d9 : Cid := q R S
private abbrev e0 : Cid := c O R
private abbrev e1 : Cid := c L Q
private abbrev e2 : Cid := e G K
private abbrev e3 : Cid := e O R
private abbrev e4 : Cid := e I L
private abbrev e5 : Cid := b D A
private abbrev e6 : Cid := a M T
private abbrev e7 : Cid := f L L
private abbrev e8 : Cid := i A J
private abbrev e9 : Cid := c F K
private abbrev f0 : Cid := m T I
private abbrev f1 : Cid := d E A
private abbrev f2 : Cid := e K R
private abbrev f3 : Cid := e K F
private abbrev f4 : Cid := c R I
private abbrev f5 : Cid := c A K
private abbrev f6 : Cid := c Q I
private abbrev f7 : Cid := c O O
private abbrev f8 : Cid := g I J
private abbrev f9 : Cid := a I S
private abbrev g0 : Cid := e Q M
private abbrev g1 : Cid := e K K
private abbrev g2 : Cid := d I L
private abbrev g3 : Cid := f L M
private abbrev g4 : Cid := d L K
private abbrev g5 : Cid := d L D
private abbrev g6 : Cid := e F B
private abbrev g7 : Cid := o J Q
private abbrev g8 : Cid := q D K
private abbrev g9 : Cid := d T D
private abbrev h0 : Cid := a M J
private abbrev h1 : Cid := b K E
private abbrev h2 : Cid := c M S
private abbrev h3 : Cid := e A J
private abbrev h4 : Cid := d B B
private abbrev h5 : Cid := e T F
private abbrev h6 : Cid := d S G
private abbrev h7 : Cid := e Q D
private abbrev h8 : Cid := b B R
private abbrev h9 : Cid := d E R
private abbrev i0 : Cid := e M O
private abbrev i1 : Cid := e B Q
private abbrev i2 : Cid := n R O
private abbrev i3 : Cid := c A G
private abbrev i4 : Cid := g Q T
private abbrev i5 : Cid := d T K
private abbrev i6 : Cid := h M F
private abbrev i7 : Cid := b R L
private abbrev i8 : Cid := f E R
private abbrev i9 : Cid := j Q F
private abbrev j0 : Cid := g Q F
private abbrev j1 : Cid := e F G
private abbrev j2 : Cid := d E M
private abbrev j3 : Cid := e T O
private abbrev j4 : Cid := d J A
private abbrev j5 : Cid := e I O
private abbrev j6 : Cid := d S E
private abbrev j7 : Cid := a I R
private abbrev j8 : Cid := m A R
private abbrev j9 : Cid := l B O
private abbrev l0 : Cid := b E O
private abbrev l1 : Cid := e I F
private abbrev l2 : Cid := f D D
private abbrev l3 : Cid := c S S
private abbrev l4 : Cid := c Q E
private abbrev l5 : Cid := c F A
private abbrev l6 : Cid := b E D
private abbrev l7 : Cid := a L Q
private abbrev l8 : Cid := e L B
private abbrev l9 : Cid := f R L
private abbrev m0 : Cid := d T Q
private abbrev m1 : Cid := d S I
private abbrev m2 : Cid := m E G
private abbrev m3 : Cid := e G A
private abbrev m4 : Cid := d D A
private abbrev m5 : Cid := a R A
private abbrev m6 : Cid := b E I
private abbrev m7 : Cid := c O G
private abbrev m8 : Cid := d L L
private abbrev m9 : Cid := d D I
private abbrev n0 : Cid := g R A
private abbrev n1 : Cid := b L J
private abbrev n2 : Cid := e Q G
private abbrev n3 : Cid := b S B
private abbrev n4 : Cid := d O O
private abbrev n5 : Cid := d L E
private abbrev n6 : Cid := d L S
private abbrev n7 : Cid := d E K
private abbrev n8 : Cid := c A Q
private abbrev n9 : Cid := c A J
private abbrev o0 : Cid := c F Q
private abbrev o1 : Cid := d O R
private abbrev o2 : Cid := c Q G
private abbrev o3 : Cid := e J B
private abbrev o4 : Cid := c I E
private abbrev o5 : Cid := n Q O
private abbrev o6 : Cid := o A G
private abbrev o7 : Cid := f L K
private abbrev o8 : Cid := e S G
private abbrev o9 : Cid := d S M
private abbrev q0 : Cid := m T G
private abbrev q1 : Cid := g S K
private abbrev q2 : Cid := e M G
private abbrev q3 : Cid := e E S
private abbrev q4 : Cid := c M D
private abbrev q5 : Cid := e S R
private abbrev q6 : Cid := d D J
private abbrev q7 : Cid := o B S
private abbrev q8 : Cid := w D G
private abbrev q9 : Cid := b A G
private abbrev t0 : Cid := e L J
private abbrev t1 : Cid := a J S
private abbrev t2 : Cid := b I K
private abbrev t3 : Cid := e T E
private abbrev t4 : Cid := j B Q
private abbrev t5 : Cid := n S M
private abbrev t6 : Cid := e D T
private abbrev t7 : Cid := c B O
private abbrev t8 : Cid := f O O
private abbrev t9 : Cid := e A B
private abbrev u0 : Cid := e F A
private abbrev u1 : Cid := b B E
private abbrev u2 : Cid := e S T
private abbrev u3 : Cid := d E D
private abbrev u4 : Cid := i G K
private abbrev u5 : Cid := b S S
private abbrev u6 : Cid := e E B
private abbrev u7 : Cid := b I M
private abbrev u8 : Cid := g L F
private abbrev u9 : Cid := d E L
private abbrev v0 : Cid := c M M
private abbrev v1 : Cid := l I R
private abbrev v2 : Cid := b G S
private abbrev v3 : Cid := c G F
private abbrev v4 : Cid := b I G
private abbrev v5 : Cid := b S L
private abbrev v6 : Cid := c O Q
private abbrev v7 : Cid := c O L
private abbrev v8 : Cid := e Q A
private abbrev v9 : Cid := a M E
private abbrev w0 : Cid := l J S
private abbrev w1 : Cid := n E B
private abbrev w2 : Cid := c K E
private abbrev w3 : Cid := c F F
private abbrev w4 : Cid := c J I
private abbrev w5 : Cid := c Q L
private abbrev w6 : Cid := b R Q
private abbrev w7 : Cid := e K Q
private abbrev w8 : Cid := e B I
private abbrev w9 : Cid := c A M
private abbrev x0 : Cid := g Q L
private abbrev x1 : Cid := i G E
private abbrev x2 : Cid := e G F
private abbrev x3 : Cid := b E G
private abbrev x4 : Cid := c Q Q
private abbrev x5 : Cid := c T M
private abbrev x6 : Cid := f B R
private abbrev x7 : Cid := c J K
private abbrev x8 : Cid := a G S
private abbrev x9 : Cid := e G L
private abbrev y0 : Cid := h M Q
private abbrev y1 : Cid := e R G
private abbrev y2 : Cid := a K A
private abbrev y3 : Cid := e G T
private abbrev y4 : Cid := c J R
private abbrev y5 : Cid := f G I
private abbrev y6 : Cid := e K G
private abbrev y7 : Cid := f R K
private abbrev y8 : Cid := e L O
private abbrev y9 : Cid := e K L
private abbrev z0 : Cid := i F E
private abbrev z1 : Cid := n E F
private abbrev z2 : Cid := e J D
private abbrev z3 : Cid := g B E
private abbrev z4 : Cid := c R O
private abbrev z5 : Cid := d J O
private abbrev z6 : Cid := a S I
private abbrev z7 : Cid := j Q G
private abbrev z8 : Cid := e A E
private abbrev z9 : Cid := f Q K
private abbrev A0 : Lit := P R S T
private abbrev A1 : Lit := P A B D
private abbrev A2 : Lit := P B D E
private abbrev A3 : Lit := P Q R S
private abbrev A4 : Lit := P B D F
private abbrev A5 : Lit := P Q S T
private abbrev A6 : Lit := P O R S
private abbrev A7 : Lit := P E J K
private abbrev A8 : Lit := P M O Q
private abbrev A9 : Lit := P G L M
private abbrev B0 : Lit := N O R S
private abbrev B1 : Lit := N I L M
private abbrev B2 : Lit := P E F J
private abbrev B3 : Lit := P I L M
private abbrev B4 : Lit := P D G I
private abbrev B5 : Lit := N A B D
private abbrev B6 : Lit := N L M O
private abbrev B7 : Lit := P E F G
private abbrev B8 : Lit := P L M O
private abbrev B9 : Lit := P K Q R
private abbrev D0 : Lit := N G I L
private abbrev D1 : Lit := P D E J
private abbrev D2 : Lit := N B D F
private abbrev D3 : Lit := P F G L
private abbrev D4 : Lit := P J K O
private abbrev D5 : Lit := P M O R
private abbrev D6 : Lit := P F J L
private abbrev D7 : Lit := P B D G
private abbrev D8 : Lit := N E F G
private abbrev D9 : Lit := N I M O
private abbrev E0 : Lit := P J K Q
private abbrev E1 : Lit := P M R S
private abbrev E2 : Lit := P A B E
private abbrev E3 : Lit := N D G I
private abbrev E4 : Lit := N E F J
private abbrev E5 : Lit := P G I L
private abbrev E6 : Lit := P D F I
private abbrev E7 : Lit := N F G L
private abbrev E8 : Lit := N E J K
private abbrev E9 : Lit := P A D E
private abbrev F0 : Lit := P L M R
private abbrev F1 : Lit := P K M Q
private abbrev F2 : Lit := P O S T
private abbrev F3 : Lit := N E J O
private abbrev F4 : Lit := P B E F
private abbrev F5 : Lit := P K Q S
private abbrev F6 : Lit := N G L M
private abbrev F7 : Lit := N D F J
private abbrev F8 : Lit := N J K Q
private abbrev F9 : Lit := N Q R S
private abbrev G0 : Lit := P F G O
private abbrev G1 : Lit := P G O R
private abbrev G2 : Lit := P K O Q
private abbrev G3 : Lit := N K Q R
private abbrev G4 : Lit := N D F G
private abbrev G5 : Lit := P L O R
private abbrev G6 : Lit := N M O R
private abbrev G7 : Lit := N E J Q
private abbrev G8 : Lit := P D F J
private abbrev G9 : Lit := P F G M
private abbrev I0 : Lit := N B D E
private abbrev I1 : Lit := N K Q S
private abbrev I2 : Lit := N I K Q
private abbrev I3 : Lit := P L M Q
private abbrev I4 : Lit := P E F K
private abbrev I5 : Lit := N E K Q
private abbrev I6 : Lit := P G I M
private abbrev I7 : Lit := P L O Q
private abbrev I8 : Lit := N B D G
private abbrev I9 : Lit := N M Q R
private abbrev J0 : Lit := P F L M
private abbrev J1 : Lit := N L M R
private abbrev J2 : Lit := N D E J
private abbrev J3 : Lit := N J Q R
private abbrev J4 : Lit := N G I M
private abbrev J5 : Lit := N O Q S
private abbrev J6 : Lit := N F K Q
private abbrev J7 : Lit := P J L M
private abbrev J8 : Lit := P B D I
private abbrev J9 : Lit := N F J K
private abbrev K0 : Lit := N I L O
private abbrev K1 : Lit := P D G J
private abbrev K2 : Lit := N A E F
private abbrev K3 : Lit := P K O R
private abbrev K4 : Lit := N J K S
private abbrev K5 : Lit := P K R S
private abbrev K6 : Lit := P K M R
private abbrev K7 : Lit := N G I O
private abbrev K8 : Lit := N G L O
private abbrev K9 : Lit := P F I M
private abbrev L0 : Lit := P E J O
private abbrev L1 : Lit := P A D G
private abbrev L2 : Lit := N L M Q
private abbrev L3 : Lit := N A B E
private abbrev L4 : Lit := P I L O
private abbrev L5 : Lit := N E K M
private abbrev L6 : Lit := N D E K
private abbrev L7 : Lit := P J O Q
private abbrev L8 : Lit := N F I M
private abbrev L9 : Lit := N J K O
private abbrev M0 : Lit := N D F I
private abbrev M1 : Lit := N J L M
private abbrev M2 : Lit := P I O R
private abbrev M3 : Lit := P D G L
private abbrev M4 : Lit := N D E G
private abbrev M5 : Lit := P I K Q
private abbrev M6 : Lit := N F J L
private abbrev M7 : Lit := P D I L
private abbrev M8 : Lit := N I J M
private abbrev M9 : Lit := P G J K
private abbrev O0 : Lit := P F O Q
private abbrev O1 : Lit := P I M Q
private abbrev O2 : Lit := P M O S
private abbrev O3 : Lit := P M Q R
private abbrev O4 : Lit := N B K L
private abbrev O5 : Lit := P I M R
private abbrev O6 : Lit := P B E J
private abbrev O7 : Lit := N J K M
private abbrev O8 : Lit := N I J Q
private abbrev O9 : Lit := N J K R
private abbrev Q0 : Lit := P Q R T
private abbrev Q1 : Lit := P O Q S
private abbrev Q2 : Lit := N K O R
private abbrev Q3 : Lit := P E J Q
private abbrev Q4 : Lit := N G M O
private abbrev Q5 : Lit := P F I K
private abbrev Q6 : Lit := P J Q R
private abbrev Q7 : Lit := P J K M
private abbrev Q8 : Lit := P F K Q
private abbrev Q9 : Lit := P A E F
private abbrev R0 : Lit := P F J K
private abbrev R1 : Lit := P E F L
private abbrev R2 : Lit := N O S T
private abbrev R3 : Lit := N Q S T
private abbrev R4 : Lit := P F J M
private abbrev R5 : Lit := P K S T
private abbrev R6 : Lit := P B D J
private abbrev R7 : Lit := P I L Q
private abbrev R8 : Lit := P M Q S
private abbrev R9 : Lit := N M O Q
private abbrev S0 : Lit := P I M O
private abbrev S1 : Lit := N E K L
private abbrev S2 : Lit := P E K R
private abbrev S3 : Lit := N K O Q
private abbrev S4 : Lit := N D E Q
private abbrev S5 : Lit := P L O S
private abbrev S6 : Lit := P G O Q
private abbrev S7 : Lit := N F K O
private abbrev S8 : Lit := N E F I
private abbrev S9 : Lit := P I O Q
private abbrev Y0 : Lit := N J K T
private abbrev Y1 : Lit := N M R S
private abbrev Y2 : Lit := P D F G
private abbrev Y3 : Lit := P G L O
private abbrev Y4 : Lit := P F J O
private abbrev Y5 : Lit := P D G O
private abbrev Y6 : Lit := N I O R
private abbrev Y7 : Lit := P E I L
private abbrev Y8 : Lit := N A K L
private abbrev Y9 : Lit := P J K R
private abbrev U0 : Lit := N E K R
private abbrev U1 : Lit := P E O Q
private abbrev U2 : Lit := P J L O
private abbrev U3 : Lit := N F Q R
private abbrev U4 : Lit := P F I O
private abbrev U5 : Lit := P E J L
private abbrev U6 : Lit := P G M O
private abbrev U7 : Lit := P J O R
private abbrev U8 : Lit := P D J K
private abbrev U9 : Lit := N F J O
private abbrev V0 : Lit := P L R S
private abbrev V1 : Lit := N D G J
private abbrev V2 : Lit := N F L M
private abbrev V3 : Lit := N G J K
private abbrev V4 : Lit := N D E I
private abbrev V5 : Lit := N I Q R
private abbrev V6 : Lit := N B E F
private abbrev V7 : Lit := N B D I
private abbrev V8 : Lit := N E F K
private abbrev V9 : Lit := P D I M
private abbrev W0 : Lit := P I L R
private abbrev W1 : Lit := P D G M
private abbrev W2 : Lit := N M Q S
private abbrev W3 : Lit := P E F O
private abbrev W4 : Lit := N D G L
private abbrev W5 : Lit := P I K O
private abbrev W6 : Lit := N E Q R
private abbrev W7 : Lit := N F J Q
private abbrev W8 : Lit := P O R T
private abbrev W9 : Lit := P E G J
private abbrev X0 : Lit := P G I O
private abbrev X1 : Lit := N D I L
private abbrev X2 : Lit := P L Q R
private abbrev X3 : Lit := P K Q T
private abbrev X4 : Lit := P E K Q
private abbrev X5 : Lit := N G J L
private abbrev X6 : Lit := N G I K
private abbrev X7 : Lit := P A D F
private abbrev X8 : Lit := N A E K
private abbrev X9 : Lit := N M O S

private abbrev aA : Cid := a D F
private abbrev aB : Cid := b G M
private abbrev aD : Cid := c Q T
private abbrev aE : Cid := e M K
private abbrev aF : Cid := d G B
private abbrev aG : Cid := a S K
private abbrev aI : Cid := e S S
private abbrev aJ : Cid := c T R
private abbrev aK : Cid := a E I
private abbrev aL : Cid := c T Q
private abbrev aM : Cid := h L Q
private abbrev aO : Cid := g R T
private abbrev aQ : Cid := m B L
private abbrev aR : Cid := l D B
private abbrev aS : Cid := b E Q
private abbrev aT : Cid := c S J
private abbrev bA : Cid := a I E
private abbrev bB : Cid := d M O
private abbrev bD : Cid := b S O
private abbrev bE : Cid := c R T
private abbrev bF : Cid := g D F
private abbrev bG : Cid := a R Q
private abbrev bI : Cid := f M M
private abbrev bJ : Cid := d O M
private abbrev bK : Cid := b D L
private abbrev bL : Cid := l J A
private abbrev bM : Cid := g Q G
private abbrev bO : Cid := n G K
private abbrev bQ : Cid := e Q R
private abbrev bR : Cid := b L I
private abbrev bS : Cid := e I T
private abbrev bT : Cid := e Q F
private abbrev cA : Cid := c D Q
private abbrev cB : Cid := e F K
private abbrev cD : Cid := c M A
private abbrev cE : Cid := d A D
private abbrev cF : Cid := e O M
private abbrev cG : Cid := a G G
private abbrev cI : Cid := d K S
private abbrev cJ : Cid := i G M
private abbrev cK : Cid := q F F
private abbrev cL : Cid := a J T
private abbrev cM : Cid := d F Q
private abbrev cO : Cid := d M J
private abbrev cQ : Cid := e G B
private abbrev cR : Cid := c O F
private abbrev cS : Cid := e I A
private abbrev cT : Cid := a D L
private abbrev dA : Cid := g R B
private abbrev dB : Cid := j A B
private abbrev dD : Cid := n B J
private abbrev dE : Cid := f E T
private abbrev dF : Cid := e J L
private abbrev dG : Cid := c A E
private abbrev dI : Cid := e I E
private abbrev dJ : Cid := c L E
private abbrev dK : Cid := a A O
private abbrev dL : Cid := e D F
private abbrev dM : Cid := c K I
private abbrev dO : Cid := d L F
private abbrev dQ : Cid := c F B
private abbrev dR : Cid := g E Q
private abbrev dS : Cid := e F Q
private abbrev dT : Cid := a S Q
private abbrev eA : Cid := c K D
private abbrev eB : Cid := f A K
private abbrev eD : Cid := g L B
private abbrev eE : Cid := f D S
private abbrev eF : Cid := g R L
private abbrev eG : Cid := j Q T
private abbrev eI : Cid := i G A
private abbrev eJ : Cid := i T S
private abbrev eK : Cid := j A L
private abbrev eL : Cid := w F J
private abbrev eM : Cid := b D F
private abbrev eO : Cid := e L G
private abbrev eQ : Cid := d B E
private abbrev eR : Cid := d Q A
private abbrev eS : Cid := e B L
private abbrev eT : Cid := c M G
private abbrev fA : Cid := a L M
private abbrev fB : Cid := a J L
private abbrev fD : Cid := g K E
private abbrev fE : Cid := j Q I
private abbrev fF : Cid := g Q M
private abbrev fG : Cid := g Q O
private abbrev fI : Cid := h L G
private abbrev fJ : Cid := n F A
private abbrev fK : Cid := b G R
private abbrev fL : Cid := c D I
private abbrev fM : Cid := d Q F
private abbrev fO : Cid := d D T
private abbrev fQ : Cid := e S B
private abbrev fR : Cid := b M F
private abbrev fS : Cid := d L A
private abbrev fT : Cid := d S B
private abbrev gA : Cid := e M S
private abbrev gB : Cid := g D S
private abbrev gD : Cid := c M B
private abbrev gE : Cid := a O G
private abbrev gF : Cid := c I Q
private abbrev gG : Cid := b O L
private abbrev gI : Cid := e M A
private abbrev gJ : Cid := c O M
private abbrev gK : Cid := e B J
private abbrev gL : Cid := d E E
private abbrev gM : Cid := b M G
private abbrev gO : Cid := i A Q
private abbrev gQ : Cid := c K B
private abbrev gR : Cid := d A R
private abbrev gS : Cid := a S B
private abbrev gT : Cid := b D K
private abbrev hA : Cid := e A F
private abbrev hB : Cid := b J A
private abbrev hD : Cid := d T G
private abbrev hE : Cid := d O F
private abbrev hF : Cid := a G L
private abbrev hG : Cid := b Q F
private abbrev hI : Cid := a Q T
private abbrev hJ : Cid := c A F
private abbrev hK : Cid := f R G
private abbrev hL : Cid := c Q R
private abbrev hM : Cid := a M K
private abbrev hO : Cid := e M D
private abbrev hQ : Cid := e K M
private abbrev hR : Cid := g K O
private abbrev hS : Cid := c O I
private abbrev hT : Cid := a S A
private abbrev iA : Cid := h D L
private abbrev iB : Cid := m B M
private abbrev iD : Cid := j A O
private abbrev iE : Cid := q G M
private abbrev iF : Cid := f L G
private abbrev iG : Cid := e T I
private abbrev iI : Cid := b B A
private abbrev iJ : Cid := b J G
private abbrev iK : Cid := e A S
private abbrev iL : Cid := c F T
private abbrev iM : Cid := b M M
private abbrev iO : Cid := f K M
private abbrev iQ : Cid := c K T
private abbrev iR : Cid := c O J
private abbrev iS : Cid := f M I
private abbrev iT : Cid := d L O
private abbrev jA : Cid := d E G
private abbrev jB : Cid := e T R
private abbrev jD : Cid := j R E
private abbrev jE : Cid := i J S
private abbrev jF : Cid := m D E
private abbrev jG : Cid := h M K
private abbrev jI : Cid := d F R
private abbrev jJ : Cid := c L S
private abbrev jK : Cid := d T R
private abbrev jL : Cid := f F D
private abbrev jM : Cid := f M Q
private abbrev jO : Cid := b R I
private abbrev jQ : Cid := e O S
private abbrev jR : Cid := g B D
private abbrev jS : Cid := b R K
private abbrev jT : Cid := a L O
private abbrev lA : Cid := d S J
private abbrev lB : Cid := a G K
private abbrev lD : Cid := c Q M
private abbrev lE : Cid := f A J
private abbrev lF : Cid := f M O
private abbrev lG : Cid := e R F
private abbrev lI : Cid := d F I
private abbrev lJ : Cid := g I M
private abbrev lK : Cid := g J G
private abbrev lL : Cid := d Q R
private abbrev lM : Cid := g K L
private abbrev lO : Cid := c F L
private abbrev lQ : Cid := e F S
private abbrev lR : Cid := l J F
private abbrev lS : Cid := g Q R
private abbrev lT : Cid := g Q Q
private abbrev mA : Cid := g T I
private abbrev mB : Cid := g S M
private abbrev mD : Cid := m T E
private abbrev mE : Cid := n A O
private abbrev mF : Cid := n F E
private abbrev mG : Cid := c Q O
private abbrev mI : Cid := e B S
private abbrev mJ : Cid := b J F
private abbrev mK : Cid := f F M
private abbrev mL : Cid := c B A
private abbrev mM : Cid := d O Q
private abbrev mO : Cid := g A A
private abbrev mQ : Cid := e I J
private abbrev mR : Cid := d T F
private abbrev mS : Cid := g B A
private abbrev mT : Cid := d E J
private abbrev nA : Cid := c I L
private abbrev nB : Cid := c M R
private abbrev nD : Cid := e L Q
private abbrev nE : Cid := b S R
private abbrev nF : Cid := d M L
private abbrev nG : Cid := e D A
private abbrev nI : Cid := c Q J
private abbrev nJ : Cid := a K J
private abbrev nK : Cid := f D Q
private abbrev nL : Cid := m A F
private abbrev nM : Cid := i J B
private abbrev nO : Cid := l L K
private abbrev nQ : Cid := j R A
private abbrev nR : Cid := g Q S
private abbrev nS : Cid := l D D
private abbrev nT : Cid := j A G
private abbrev oA : Cid := b L G
private abbrev oB : Cid := b K K
private abbrev oD : Cid := f R O
private abbrev oE : Cid := a K G
private abbrev oF : Cid := b S F
private abbrev oG : Cid := c F I
private abbrev oI : Cid := b L B
private abbrev oJ : Cid := d D B
private abbrev oK : Cid := d F A
private abbrev oL : Cid := d R E
private abbrev oM : Cid := d G F
private abbrev oO : Cid := c F E
private abbrev oQ : Cid := f L S
private abbrev oR : Cid := a B R
private abbrev oS : Cid := f D K
private abbrev oT : Cid := g E I
private abbrev qA : Cid := b K A
private abbrev qB : Cid := g J J
private abbrev qD : Cid := l F D
private abbrev qE : Cid := g S J
private abbrev qF : Cid := d L T
private abbrev qG : Cid := e J E
private abbrev qI : Cid := a Q S
private abbrev qJ : Cid := a Q R
private abbrev qK : Cid := b A D
private abbrev qL : Cid := f R J
private abbrev qM : Cid := e B T
private abbrev qO : Cid := d O G
private abbrev qQ : Cid := a S G
private abbrev qR : Cid := a R F
private abbrev qS : Cid := c I G
private abbrev qT : Cid := e D S
private abbrev wA : Cid := f M A
private abbrev wB : Cid := c I M
private abbrev wD : Cid := d A O
private abbrev wE : Cid := d J F
private abbrev wF : Cid := d R D
private abbrev wG : Cid := e D I
private abbrev wI : Cid := e R A
private abbrev wJ : Cid := e F T
private abbrev wK : Cid := a K I
private abbrev wL : Cid := c G M
private abbrev wM : Cid := d L M
private abbrev wO : Cid := c T K
private abbrev wQ : Cid := b A R
private abbrev wR : Cid := i I F
private abbrev wS : Cid := i G G
private abbrev wT : Cid := i B A
private abbrev rA : Cid := l F L
private abbrev rB : Cid := c J G
private abbrev rD : Cid := c A D
private abbrev rE : Cid := d I T
private abbrev rF : Cid := d Q D
private abbrev rG : Cid := f S R
private abbrev rI : Cid := e A A
private abbrev rJ : Cid := e L I
private abbrev rK : Cid := b O T
private abbrev rL : Cid := c K K
private abbrev rM : Cid := a S D
private abbrev rO : Cid := d F M
private abbrev rQ : Cid := g B G
private abbrev rR : Cid := e S M
private abbrev rS : Cid := d S A
private abbrev rT : Cid := a G I
private abbrev sA : Cid := e M T
private abbrev sB : Cid := a A S
private abbrev sD : Cid := e M L
private abbrev sE : Cid := e F O
private abbrev sF : Cid := c E T
private abbrev sG : Cid := d A L
private abbrev sI : Cid := f R D
private abbrev sJ : Cid := d F L
private abbrev sK : Cid := d J D
private abbrev sL : Cid := e A D
private abbrev sM : Cid := d J G
private abbrev sO : Cid := a G A
private abbrev sQ : Cid := h I M
private abbrev sR : Cid := i D D
private abbrev sS : Cid := i E R
private abbrev sT : Cid := h J S
private abbrev tA : Cid := l E K
private abbrev tB : Cid := j L B
private abbrev tD : Cid := c Q K
private abbrev tE : Cid := d A Q
private abbrev tF : Cid := a F M
private abbrev tG : Cid := c F S
private abbrev tI : Cid := f A T
private abbrev tJ : Cid := e O Q
private abbrev tK : Cid := b T F
private abbrev tL : Cid := b S Q
private abbrev tM : Cid := f S M
private abbrev tO : Cid := c D T
private abbrev tQ : Cid := e B R
private abbrev tR : Cid := f Q O
private abbrev tS : Cid := c F M
private abbrev tT : Cid := e L D
private abbrev uA : Cid := c T I
private abbrev uB : Cid := b Q E
private abbrev uD : Cid := f A A
private abbrev uE : Cid := c L K
private abbrev uF : Cid := a S F
private abbrev uG : Cid := b J I
private abbrev uI : Cid := d G D
private abbrev uJ : Cid := f M R
private abbrev uK : Cid := c B Q
private abbrev uL : Cid := e F R
private abbrev uM : Cid := e S L
private abbrev uO : Cid := e Q L
private abbrev uQ : Cid := g J T
private abbrev uR : Cid := a M A
private abbrev uS : Cid := d M A
private abbrev uT : Cid := j B M
private abbrev vA : Cid := j D R
private abbrev vB : Cid := h L L
private abbrev vD : Cid := i G D
private abbrev vE : Cid := l G R
private abbrev vF : Cid := l L G
private abbrev vG : Cid := j R B
private abbrev vI : Cid := h D I
private abbrev vJ : Cid := h D F
private abbrev vK : Cid := m T F
private abbrev vL : Cid := n F D
private abbrev vM : Cid := n Q F
private abbrev vO : Cid := c I A
private abbrev vQ : Cid := c T A
private abbrev vR : Cid := e T T
private abbrev vS : Cid := d S R
private abbrev vT : Cid := c M K
private abbrev xA : Cid := c B M
private abbrev xB : Cid := f B K
private abbrev xD : Cid := b G G
private abbrev xE : Cid := e J K
private abbrev xF : Cid := f D B
private abbrev xG : Cid := e D D
private abbrev xI : Cid := b F E
private abbrev xJ : Cid := c S G
private abbrev xK : Cid := e M M
private abbrev xL : Cid := g E F
private abbrev xM : Cid := c F R
private abbrev xO : Cid := d A F
private abbrev xQ : Cid := c Q S
private abbrev xR : Cid := e A R
private abbrev xS : Cid := e T B
private abbrev xT : Cid := d O I
private abbrev yA : Cid := d B F
private abbrev yB : Cid := a T A
private abbrev yD : Cid := e G M
private abbrev yE : Cid := d J R
private abbrev yF : Cid := b I S
private abbrev yG : Cid := c O T
private abbrev yI : Cid := d K J
private abbrev yJ : Cid := b K D
private abbrev yK : Cid := d E Q
private abbrev yL : Cid := i B G
private abbrev yM : Cid := m F D
private abbrev yO : Cid := h I B
private abbrev yQ : Cid := l I E
private abbrev yR : Cid := h K R
private abbrev yS : Cid := n B S
private abbrev yT : Cid := n D K
private abbrev zA : Cid := n M M
private abbrev zB : Cid := l M I
private abbrev zD : Cid := g S F
private abbrev zE : Cid := h Q E
private abbrev zF : Cid := h Q S
private abbrev zG : Cid := n E R
private abbrev zI : Cid := d B G
private abbrev zJ : Cid := e R J
private abbrev zK : Cid := d R Q
private abbrev zL : Cid := b O J
private abbrev zM : Cid := d M R
private abbrev zO : Cid := e O K
private abbrev zQ : Cid := d Q O
private abbrev zR : Cid := b S M
private abbrev zS : Cid := c M Q
private abbrev zT : Cid := d S Q
private def initClausesA : List (List Lit) := [[P I J K],[P J K L],[N G I J],[N K L M],[P D E F],[P O Q R],[N F G J],[N K M O],[N F G I],[P F I L],[E0]]
private def spA0 : List OrigSpec := [
.m1F A B D E,.m2F A B D E,.m3F A B D J,.m1T A B E F,.m3T A B E F,.m2F A B E J,.m3F A B F K,.m1F A B J K,.m3F A B J K,.m1T A D E F,.m3T A D E F,.m1T A D F G,.m3T A D F G,.m1F A D J K,.m3F A D J K,.m1F A E F I,.m1F A E I J,.m2F A E J K,.m3F A E J K,.m3T A E J M,.m1F A F I J,.m3F A K M Q,.m3F A K O Q,.m1T B D E F,.m2T B D E F,.m3T B D E F,.m3T B D E G,.m3F B D E I,.m3T B D E I,.m1F B D E J,.m2T B D E J,.m3F B D E J
]
private def spA1 : List OrigSpec := [
.m3T B D E J,.m3T B D E K,.m2T B D F G,.m3T B D F G,.m1F B D J K,.m3F B D J K,.m3F B E F K,.m1F B E I J,.m1F B E J K,.m2F B E J K,.m3F B E J K,.m3F B E J Q,.m2F B E K Q,.m3F B E K R,.m3T B F G L,.m3T B F G M,.m3F B F G O,.m3T B F G O,.m1F B F I J,.m1F B F I M,.m1T B F J M,.m3T B F J M,.m2T B F K Q,.m3T B F K Q,.m3T B G I L,.m3T B G J M,.m1T B G K M,.m3T B G L O,.m1T B I K O,.m2F B I K O,.m1F B K L M,.m3F B K M O
]
private def spA2 : List OrigSpec := [
.m3F B K M Q,.m3F B K O Q,.m1T D E F G,.m2T D E F G,.m3T D E F G,.m1T D E F I,.m3T D E F I,.m1T D E F J,.m2T D E F L,.m2T D E F M,.m3T D E F M,.m2T D E F O,.m3T D E F O,.m3T D E G O,.m1F D E I J,.m3F D E I K,.m1F D E I L,.m2F D E I L,.m2T D E I L,.m3F D E I L,.m3T D E I L,.m3F D E I M,.m1F D E J K,.m2F D E J K,.m3F D E J K,.m2F D E J L,.m2F D E J M,.m3F D E J M,.m3T D E J M,.m2F D E K M,.m1T D F G I,.m2F D F G I
]
private def spA3 : List OrigSpec := [
.m3F D F G I,.m2T D F G L,.m3T D F G L,.m1F D F I J,.m3F D F I K,.m2T D F I L,.m3T D F I L,.m1F D F I M,.m2F D F I M,.m3F D F I M,.m2F D F J K,.m3T D F J L,.m1T D F J M,.m3T D F J M,.m3T D G J M,.m3T D G L O,.m2T D I J K,.m3T D I M O,.m3F D K M O,.m3F D K M Q,.m3F D K O Q,.m2F E F G I,.m3F E F G I,.m3F E F G J,.m3F E F G L,.m3T E F G M,.m1F E F I J,.m1F E F I K,.m3F E F I K,.m1F E F I M,.m2F E F I M,.m3F E F I M
]
private def spA4 : List OrigSpec := [
.m1F E F J K,.m2F E F J K,.m2F E F M O,.m1F E G I L,.m1F E G I M,.m1F E G J K,.m3T E G M R,.m2F E G O R,.m2T E I J K,.m1F E I J O,.m3F E I L M,.m3T E I L O,.m2T E I M O,.m1F E I M Q,.m3T E J K L,.m1T E J K M,.m3T E J K Q,.m2F E J K R,.m2T E J K R,.m3F E J K R,.m2F E J K S,.m3F E J K S,.m3F E J M O,.m2F E J O Q,.m3F E J O Q,.m2F E J R S,.m3F E J R S,.m3F E K M O,.m3F E K M Q,.m3F E K M R,.m3F E K M T,.m1F E K O Q
]
private def spA5 : List OrigSpec := [
.m3F E K O Q,.m1F E K Q R,.m2F E K Q R,.m3F E K Q R,.m3F E K Q S,.m2F E K R S,.m3F E K R S,.m2F E K S T,.m3T E L M O,.m1F E M Q R,.m3F E M Q S,.m2F E M R S,.m2F F G I L,.m3F F G I L,.m1F F G I M,.m2F F G I M,.m3F F G I M,.m3F F G I O,.m2F F G J K,.m1F F G L M,.m2F F G L M,.m3F F G L M,.m3T F G L O,.m2F F G L Q,.m3F F G L Q,.m1F F G M O,.m1T F G M O,.m3T F G M O,.m1F F G O Q,.m2T F I J K,.m1F F I J L,.m2T F I J L
]
private def spA6 : List OrigSpec := [
.m1T F I K M,.m1T F I L M,.m2T F I L M,.m3T F I L M,.m2T F I L O,.m3T F I L O,.m1T F I L Q,.m3T F I L Q,.m2T F I M O,.m3T F I M O,.m2T F I O R,.m2T F J K L,.m2F F K L M,.m3F F K M O,.m1T F L M O,.m3T F L M Q,.m3T F L O Q,.m3T F O Q R,.m1F G I J O,.m1T G I K M,.m1T G I L M,.m2F G I L M,.m2T G I L M,.m3T G I L M,.m2F G I L O,.m2T G I L O,.m2T G I M O,.m3T G I M O,.m1T G I M Q,.m1T G I M R,.m2T G I M R,.m1F G I O Q
]
private def spA7 : List OrigSpec := [
.m1T G I O R,.m2T G I O R,.m3T G I O R,.m1T G I Q R,.m2T G I Q R,.m3T G I Q R,.m2T G I Q S,.m2T G I R S,.m3T G I R S,.m2T G J K L,.m3F G J M O,.m2F G K M O,.m3F G K M O,.m1T G L M O,.m2T G L M O,.m3T G L M O,.m1T G L M Q,.m3T G L M Q,.m1T G L Q R,.m1T G O Q R,.m2T G O Q R,.m3T G O Q R,.m2T I J K L,.m3T I J K L,.m1T I J K M,.m3T I J K M,.m1T I J K O,.m3T I J K O,.m2T I J K Q,.m3T I J K Q,.m1T I J K R,.m3T I J K R
]
private def spA8 : List OrigSpec := [
.m3T I J K S,.m2T I J L M,.m1T I J M O,.m2T I J O Q,.m2F I K M O,.m3F I K M O,.m3F I K M R,.m1F I K O Q,.m2F I K O R,.m2F I L M O,.m1F I L M Q,.m2F I L O Q,.m3F I L O Q,.m3T I L O R,.m1F I L Q R,.m2F I M O Q,.m2T I M O Q,.m3T I M O Q,.m1F I M O R,.m1T I M O R,.m2T I M O R,.m3T I M O R,.m2T I O Q R,.m3T I O Q R,.m3T I O Q S,.m2T I O R S,.m3F J K M O,.m1F J K O Q,.m2T J K O Q,.m3F J K O Q,.m3F J K O R,.m1F J K R S
]
private def spA9 : List OrigSpec := [
.m3F J K R S,.m1F J K R T,.m3F J L M R,.m1F J M Q R,.m2T J O Q R,.m3T J O Q R,.m3F J R S T,.m2F K L O Q,.m1F K M O Q,.m2F K M O Q,.m3F K M O Q,.m1F K M O R,.m3F K M O R,.m1F K M Q R,.m1F K M Q T,.m2F K M S T,.m1F K O Q R,.m2T K O Q R,.m3T K O Q R,.m2F K Q R S,.m2F K Q S T,.m2F K R S T,.m2T K R S T,.m3T K R S T,.m1F L M O Q,.m2F L M O Q,.m2T L M O Q,.m3F L M O Q,.m2T L M O R,.m3T L M O R,.m2T L M O S,.m1T L M Q R
]
private def spA10 : List OrigSpec := [
.m2T L O Q R,.m3T L O Q R,.m3T L O Q S,.m2T L O R S,.m3T L Q R T,.m2T L Q S T,.m2T M O Q R,.m3T M O Q R,.m1F M O Q S,.m3F M O R S,.m2F M Q R S,.m1T O Q R S,.m2F O Q R S,.m3T O Q R T,.m2T O Q S T,.m2F Q R S T,.m3F Q R S T,.m3T Q R S T,.k5 A B D E F,.k5 A B D F G,.k5 A B D F L,.k5 A B D F M,.k5 A B D F O,.k5 A B D G L,.k5 A B D I L,.k5 A B D K M,.k5 A B E F G,.k5 A B E F L,.k5 A B E F O,.k5 A B F G L,.k5 A B F G M,.k5 A B F G O
]
private def spA11 : List OrigSpec := [
.k5 A B F I L,.k5 A B F L M,.k5 A B F L O,.k5 A B G I L,.k5 A B G I R,.k5 A D E F G,.k5 A D E F L,.k5 A D E F O,.k5 A D E I L,.k5 A D F G L,.k5 A D F G M,.k5 A D F G O,.k5 A D F G Q,.k5 A D F I L,.k5 A D F I O,.k5 A D F K L,.k5 A D F L M,.k5 A D F L O,.k5 A D G I L,.k5 A D G L O,.k5 A D G L R,.k5 A D G O R,.k5 A D I L M,.k5 A D I O R,.k5 A E F G L,.k5 A E F G M,.k5 A E F G O,.k5 A E F M O,.k5 A E I M O,.k5 A E J K L,.k5 A E J L M,.k5 A E J Q R
]
private def spA12 : List OrigSpec := [
.k5 A E M O R,.k5 A F G L M,.k5 A F G L O,.k5 A F G M O,.k5 A F G R S,.k5 A F I L M,.k5 A F I L O,.k5 A F I M O,.k5 A F I O R,.k5 A G L R S,.k5 A I J K L,.k5 A K O Q R,.k5 B D E F G,.k5 B D E F I,.k5 B D E F K,.k5 B D E F L,.k5 B D E F M,.k5 B D E F O,.k5 B D E I L,.k5 B D E J O,.k5 B D E K L,.k5 B D E L M,.k5 B D E M O,.k5 B D F G L,.k5 B D F G M,.k5 B D F G O,.k5 B D F G Q,.k5 B D F I L,.k5 B D F K L,.k5 B D F K M,.k5 B D F L M,.k5 B D F L O
]
private def spA13 : List OrigSpec := [
.k5 B D F M O,.k5 B D G I L,.k5 B D G L M,.k5 B D G L O,.k5 B D G M O,.k5 B D G O R,.k5 B D I L M,.k5 B D I L O,.k5 B D I M O,.k5 B D I O R,.k5 B E F K L,.k5 B E G L O,.k5 B E G M O,.k5 B E I L M,.k5 B E I L O,.k5 B E I M O,.k5 B E I O R,.k5 B E J K L,.k5 B F G K L,.k5 B F G L M,.k5 B F G L O,.k5 B F G M O,.k5 B F G O R,.k5 B F G R S,.k5 B F I L M,.k5 B F I L O,.k5 B F I L Q,.k5 B F I L R,.k5 B F I M O,.k5 B F I O R,.k5 B F L Q R,.k5 B F M O R
]
private def spA14 : List OrigSpec := [
.k5 B F M R S,.k5 B F O R S,.k5 B G I M O,.k5 B G L R S,.k5 B G M O R,.k5 B G O Q R,.k5 B I J K L,.k5 B I J K R,.k5 B I M O R,.k5 B I O Q R,.k5 B K O Q R,.k5 D E F G L,.k5 D E F G M,.k5 D E F G O,.k5 D E F I L,.k5 D E F I M,.k5 D E F I O,.k5 D E F K L,.k5 D E F K M,.k5 D E F K Q,.k5 D E F L M,.k5 D E F L O,.k5 D E F M O,.k5 D E F O R,.k5 D E G L M,.k5 D E G L O,.k5 D E G M O,.k5 D E G O R,.k5 D E G R S,.k5 D E I K L,.k5 D E I L M,.k5 D E I L O
]
private def spA15 : List OrigSpec := [
.k5 D E I L Q,.k5 D E I M O,.k5 D E I O R,.k5 D E J K L,.k5 D E J K R,.k5 D E J K S,.k5 D E J L M,.k5 D E J L O,.k5 D E J L Q,.k5 D E J M O,.k5 D E J M Q,.k5 D E J M R,.k5 D E J Q R,.k5 D E M Q R,.k5 D F G L M,.k5 D F G L O,.k5 D F G M O,.k5 D F G M R,.k5 D F G O R,.k5 D F G Q R,.k5 D F G Q S,.k5 D F G R S,.k5 D F I K L,.k5 D F I L M,.k5 D F I L O,.k5 D F I L Q,.k5 D F I L R,.k5 D F I M O,.k5 D F I O R,.k5 D F I R S,.k5 D F J K L,.k5 D F J M O
]
private def spA16 : List OrigSpec := [
.k5 D F J O R,.k5 D F L M O,.k5 D F L R S,.k5 D F M O R,.k5 D F M Q R,.k5 D F M R S,.k5 D F O Q R,.k5 D G I K L,.k5 D G I L M,.k5 D G I L O,.k5 D G I M O,.k5 D G I O R,.k5 D G L R S,.k5 D G M O R,.k5 D G M R S,.k5 D G O R S,.k5 D I J K L,.k5 D I J K R,.k5 D I J K S,.k5 D I L O R,.k5 D I M O R,.k5 D I M Q R,.k5 D I O Q R,.k5 D J L Q R,.k5 D J O Q R,.k5 E F G M O,.k5 E F I M O,.k5 E I J K L,.k5 E I J K R,.k5 E I J K T,.k5 E I L M O,.k5 E I M O R
]
private def spA17 : List OrigSpec := [
.k5 E I M O T,.k5 E I O Q R,.k5 E J L Q R,.k5 E J O Q R,.k5 E L O R S,.k5 E L Q R S,.k5 E M O R S,.k5 E M O S T,.k5 F G L M O,.k5 F G L M Q,.k5 F G L M R,.k5 F G L Q R,.k5 F G L Q S,.k5 F G L R S,.k5 F G M O Q,.k5 F G M O R,.k5 F G M Q R,.k5 F G M Q S,.k5 F G M R S,.k5 F G O Q R,.k5 F G O R S,.k5 F I J K L,.k5 F I J K R,.k5 F I J K S,.k5 F I J K T,.k5 F I L M O,.k5 F I L M Q,.k5 F I L M R,.k5 F I L O R,.k5 F I L O S,.k5 F I L O T,.k5 F I L Q R
]
private def spA18 : List OrigSpec := [
.k5 F I L Q S,.k5 F I L R S,.k5 F I L S T,.k5 F I M O R,.k5 F I M O S,.k5 F I M O T,.k5 F I M Q R,.k5 F I M Q S,.k5 F I M R S,.k5 F I O Q R,.k5 F I O R S,.k5 F J K L O,.k5 F J K L Q,.k5 F J K M Q,.k5 F J K M T,.k5 F J K Q R,.k5 F J K Q T,.k5 F J L M O,.k5 F J L M Q,.k5 F J L Q R,.k5 F L M Q R,.k5 F L O Q R,.k5 F L O R S,.k5 F L Q R S,.k5 F L R S T,.k5 F M O Q R,.k5 F M O R S,.k5 F M O S T,.k5 F M Q R S,.k5 F M R S T,.k5 F O Q R S,.k5 F O Q R T
]
private def spA19 : List OrigSpec := [
.k5 F O Q S T,.k5 F O R S T,.k5 G I M O Q,.k5 G I M O R,.k5 G I M O T,.k5 G I M Q R,.k5 G I M Q S,.k5 G I M R S,.k5 G I M R T,.k5 G I M S T,.k5 G I O Q R,.k5 G I O R S,.k5 G I Q R S,.k5 G I Q R T,.k5 G I R S T,.k5 G J K M T,.k5 G J O Q R,.k5 G L M O Q,.k5 G L M Q R,.k5 G L M Q S,.k5 G L M R S,.k5 G L M S T,.k5 G L O Q R,.k5 G L O Q S,.k5 G L O R S,.k5 G L Q R S,.k5 G L Q R T,.k5 G L Q S T,.k5 G L R S T,.k5 G M O Q R,.k5 G M O R S,.k5 G M O R T
]
private def spA20 : List OrigSpec := [
.k5 G M O S T,.k5 G M Q R S,.k5 G M R S T,.k5 G O Q R S,.k5 G O Q R T,.k5 G O Q S T,.k5 G O R S T,.k5 I J K L O,.k5 I J K L Q,.k5 I J K M Q,.k5 I J K M R,.k5 I J K Q R,.k5 I J K Q S,.k5 I J K Q T,.k5 I J K R S,.k5 I J K R T,.k5 I J K S T,.k5 I J L M O,.k5 I J L M Q,.k5 I J M O R,.k5 I J M Q R,.k5 I J M Q S,.k5 I J M R S,.k5 I J O Q R,.k5 I J O R S,.k5 I J Q R S,.k5 I J Q R T,.k5 I J Q S T,.k5 I J R S T,.k5 I M O Q R,.k5 I M O R S,.k5 I M Q R T
]
private def spA21 : List OrigSpec := [
.k5 I M R S T,.k5 I O Q R S,.k5 I O Q R T,.k5 K O Q R S,.k5 L M O Q R,.k5 L M Q R S,.k5 L M Q R T,.k5 L M Q S T,.k5 L M R S T,.k5 L O Q R S,.k5 L O Q R T,.k5 L O Q S T,.k5 L O R S T,.k5 M O Q R S,.k5 M O Q R T,.k5 M O R S T,.k5 O Q R S T,.k6 A B D E I J,.k6 A B D E J K,.k6 A B D E J T,.k6 A B D E K Q,.k6 A B D E K R,.k6 A B D E K S,.k6 A B D E K T,.k6 A B D E Q S,.k6 A B D E R S,.k6 A B D E S T,.k6 A B D F I J,.k6 A B D F J K,.k6 A B D G I J,.k6 A B D J K R,.k6 A B D J K S
]
private def spA22 : List OrigSpec := [
.k6 A B D J K T,.k6 A B D J Q S,.k6 A B D K M O,.k6 A B D K Q R,.k6 A B D K R S,.k6 A B D K S T,.k6 A B E G I J,.k6 A B E J K R,.k6 A B E J K S,.k6 A B E J K T,.k6 A B E K Q R,.k6 A B E K S T,.k6 A B E Q R S,.k6 A B E R S T,.k6 A B F I M R,.k6 A B F J K R,.k6 A B F J K T,.k6 A B J K R S,.k6 A B J K S T,.k6 A B K L O Q,.k6 A B K M O Q,.k6 A B K O R S,.k6 A B K Q R S,.k6 A B K R S T,.k6 A D E G I J,.k6 A D E I J T,.k6 A D E J K R,.k6 A D E J K S,.k6 A D E J K T,.k6 A D E K O R,.k6 A D E K Q R,.k6 A D E K S T
]
private def spA23 : List OrigSpec := [
.k6 A D E Q R S,.k6 A D E R S T,.k6 A D F G I J,.k6 A D F J K R,.k6 A D F J K S,.k6 A D F J K T,.k6 A D J K R S,.k6 A D J K S T,.k6 A D K M O Q,.k6 A D K Q R S,.k6 A D K R S T,.k6 A E F G I J,.k6 A E F J K S,.k6 A E J K S T,.k6 A E J R S T,.k6 A E K M O Q,.k6 A E K M O S,.k6 A E K O R S,.k6 A E K Q R S,.k6 A E K R S T,.k6 A F I K R S,.k6 A F I M Q R,.k6 A F J K R S,.k6 A F J K S T,.k6 A J K M O Q,.k6 A J K R S T,.k6 A K L M O Q,.k6 A K L O R S,.k6 A K L Q S T,.k6 A K M O R S,.k6 A K M Q R S,.k6 A K M Q S T
]
private def spA24 : List OrigSpec := [
.k6 A K M R S T,.k6 A K O R S T,.k6 A K Q R S T,.k6 B D E G I J,.k6 B D E I L M,.k6 B D E I L Q,.k6 B D E I M O,.k6 B D E I M Q,.k6 B D E J K R,.k6 B D E J K S,.k6 B D E J K T,.k6 B D E J M Q,.k6 B D E J O Q,.k6 B D E J R S,.k6 B D E K L M,.k6 B D E K M O,.k6 B D E K O Q,.k6 B D E K Q R,.k6 B D E K S T,.k6 B D E Q R S,.k6 B D E R S T,.k6 B D F G I J,.k6 B D F I J M,.k6 B D F I J O,.k6 B D F I J T,.k6 B D F I M O,.k6 B D F I M R,.k6 B D F I M S,.k6 B D F I R S,.k6 B D F J K R,.k6 B D F J K S,.k6 B D F J K T
]
private def spA25 : List OrigSpec := [
.k6 B D F J M Q,.k6 B D F J M R,.k6 B D K M O Q,.k6 B D K Q R S,.k6 B E F G I J,.k6 B E F I O Q,.k6 B E F J K S,.k6 B E I L M R,.k6 B E I L Q S,.k6 B E I M Q S,.k6 B E J K M O,.k6 B E J K R S,.k6 B E J K R T,.k6 B E J K S T,.k6 B E J M O Q,.k6 B E J M Q R,.k6 B E J M R S,.k6 B E J O R S,.k6 B E K M O Q,.k6 B E K O R S,.k6 B E K Q R S,.k6 B E K R S T,.k6 B F G I J Q,.k6 B F G I O Q,.k6 B F G J K R,.k6 B F G L Q T,.k6 B K L M O Q,.k6 B K L O R S,.k6 B K L Q S T,.k6 B K M O R S,.k6 B K M Q R S,.k6 B K M Q S T
]
private def spA26 : List OrigSpec := [
.k6 B K M R S T,.k6 B K O R S T,.k6 B K Q R S T,.k6 D E I L M S,.k6 D E I L Q S,.k6 D E I M Q S,.k6 D E J K M O,.k6 D E J K R S,.k6 D E J K R T,.k6 D E J K S T,.k6 D E J R S T,.k6 D E K M O Q,.k6 D E K M O R,.k6 D E K O R S,.k6 D E K Q R S,.k6 D E K Q S T,.k6 D E K R S T,.k6 D F G I J O,.k6 D F G I J Q,.k6 D F G I J R,.k6 D F G I J T,.k6 D F G I M O,.k6 D F G J K S,.k6 D F G J K T,.k6 D F G M R S,.k6 D F I M Q S,.k6 D F J K M O,.k6 D F J K R S,.k6 D F J K S T,.k6 D F J M O Q,.k6 D J K M O Q,.k6 D J K M O S
]
private def spA27 : List OrigSpec := [
.k6 D K L M O Q,.k6 D K M O R S,.k6 D K M Q R S,.k6 D K M Q S T,.k6 D K O R S T,.k6 D K Q R S T,.k6 E F G I J M,.k6 E F G I J O,.k6 E F G I J Q,.k6 E F G I J R,.k6 E F G I J S,.k6 E F G I J T,.k6 E F G I L M,.k6 E F G I O Q,.k6 E F G I O R,.k6 E F G J K R,.k6 E F G J K S,.k6 E F G J M Q,.k6 E F G J O Q,.k6 E F G L M Q,.k6 E F G L M R,.k6 E F G M O Q,.k6 E F G M Q R,.k6 E F G Q R S,.k6 E F I K M O,.k6 E F I M Q S,.k6 E F J K M O,.k6 E F J K R S,.k6 E F J K S T,.k6 E F J M O Q,.k6 E F J M Q S,.k6 E F K M O Q
]
private def spA28 : List OrigSpec := [
.k6 E F K O R S,.k6 E F K Q R S,.k6 E G K Q R S,.k6 E I L Q R S,.k6 E I M Q R S,.k6 E I M Q S T,.k6 E I O R S T,.k6 E I Q R S T,.k6 E J K M O Q,.k6 E J K M O R,.k6 E J K O R S,.k6 E J K R S T,.k6 E J M O Q S,.k6 E J O R S T,.k6 E K L M O Q,.k6 E K M O Q S,.k6 E K M O R S,.k6 E K M Q R S,.k6 E K M Q S T,.k6 E K M R S T,.k6 E K Q R S T,.k6 F G I M O Q,.k6 F G J K S T,.k6 F J K M O Q,.k6 F J K M O R,.k6 F K M O R S,.k6 F K Q R S T,.k6 J K M O R S,.k6 J K O R S T,.k6 J M Q R S T,.k6 K L M O Q S,.k6 K L M O R S
]
private def spA29 : List OrigSpec := [
.k6 K L M Q R S,.k6 K L M Q S T,.k6 K L M R S T,.k6 K L O R S T,.k6 K L Q R S T,.k6 K M O R S T,.k6 K M Q R S T,.j44 A G E F B D,.j44 A I B D F G,.j44 A I B E D F,.j44 A I D E B F,.j44 A I D E F G,.j44 A J B D F I,.j44 A J B E D G,.j44 A J B E F I,.j44 A J D E B G,.j44 A J D E F I,.j35 A J B D E I,.j35 A J B D F I,.j35 A J B F G I,.j35 A J D B F I,.j35 A J D F G I,.j35 A J E B D F,.j35 A J E B D I,.j35 A J E B F I,.j35 A J E D F I,.j35 A J E D G I,.j35 A J E E F I,.j44 A K D E B G,.j35 A K B D E J,.j35 A K E B D F,.j35 A K E B D I
]
private def spA30 : List OrigSpec := [
.j35 A K E B D J,.j35 A K E B F I,.j35 A K E B F J,.j35 A K E D F J,.j35 A K E E F I,.j35 A K J B D E,.j44 A L D K E J,.j35 A L K B D I,.j35 A L K B D J,.j35 A L K B E I,.j35 A L K B E J,.j35 A L K D E J,.j44 A M B F D G,.j44 A M B K E J,.j44 A M D K F I,.j44 A M E J D F,.j44 A M E J F I,.j44 A M E J G L,.j44 A M J K F I,.j35 A M J F G L,.j35 A M K B D E,.j35 A M K B D I,.j35 A M K B D J,.j35 A M K B E I,.j35 A M K B E J,.j35 A M K B F I,.j35 A M K B J L,.j35 A M K D E J,.j35 A M K D F I,.j35 A M K D F J,.j35 A M K D G L,.j35 A M K D I L
]
private def spA31 : List OrigSpec := [
.j35 A M K E F I,.j35 A M K E J L,.j35 A O K B D E,.j35 A O K E F I,.j35 A O K E J M,.j35 A Q K B D E,.j35 A Q K B D J,.j35 A Q K B E J,.j35 A Q K B J L,.j35 A Q K B J O,.j35 A Q K D E J,.j35 A Q K D E O,.j35 A Q K D F I,.j35 A Q K D F J,.j35 A Q K D I O,.j35 A Q K E I M,.j35 A Q K E J L,.j35 A Q K E J M,.j35 A Q K E J O,.j35 A Q K F I O,.j35 A Q K J M O,.j44 B I D E F G,.j44 B J D E F I,.j44 B J D E G I,.j35 B J D F G I,.j35 B J E D F I,.j35 B J E D G I,.j35 B J E F G I,.j44 B K D E F I,.j35 B K D D E J,.j35 B K E D F I,.j35 B K E F G I
]
private def spA32 : List OrigSpec := [
.j35 B K J D E J,.j44 B L J K D F,.j35 B L K D E I,.j35 B L K D E J,.j44 B M D J F I,.j44 B M D J F L,.j44 B M D K F I,.j44 B M E J D I,.j44 B M E K D I,.j44 B M E K F G,.j44 B M E K F I,.j44 B M E K G L,.j44 B M F J D G,.j44 B M F J D I,.j44 B M J K F I,.j44 B M J L D F,.j35 B M K D E I,.j35 B M K D E J,.j35 B M K D E L,.j35 B M K D F I,.j35 B M K D F L,.j35 B M K D G I,.j35 B M K D I L,.j35 B M K D J L,.j35 B M K E F I,.j35 B M K E I L,.j35 B M K E J L,.j35 B M K F G L,.j44 B O D J F L,.j44 B O E J D I,.j44 B O F G E F,.j44 B O F G K L
]
private def spA33 : List OrigSpec := [
.j44 B O F G K M,.j44 B O J L D F,.j35 B O J D F L,.j35 B O K D E M,.j35 B O K D F I,.j35 B O K D F L,.j35 B O K E F I,.j35 B O K I K M,.j44 B Q J K F O,.j35 B Q E F J M,.j35 B Q E F J O,.j35 B Q E F M O,.j35 B Q E J M O,.j35 B Q K D E J,.j35 B Q K D F I,.j35 B Q K D I L,.j35 B Q K D I M,.j35 B Q K D I O,.j35 B Q K D J L,.j35 B Q K D J O,.j35 B Q K E I L,.j35 B Q K E I M,.j35 B Q K E I O,.j35 B Q K E J L,.j35 B Q K E J M,.j35 B Q K E J O,.j35 B Q K K M O,.j44 B R G I K M,.j44 B R L M F G,.j35 B R E F J K,.j35 B R E F J M,.j35 B R K D E O
]
private def spA34 : List OrigSpec := [
.j35 B R K D I L,.j35 B R K D I M,.j35 B R K E I M,.j44 D J E F F I,.j44 D J E F G I,.j35 D J E F G I,.j44 D M E J F I,.j44 D M E J F L,.j44 D M E J G I,.j44 D M E J G L,.j44 D M E K F I,.j44 D M E K F L,.j44 D M E K G I,.j44 D M E K G L,.j44 D M E K I L,.j44 D M F J G I,.j44 D M F K G I,.j44 D M J K F I,.j44 D M J K G L,.j44 D M J L F G,.j35 D M J F G I,.j35 D M K E I L,.j35 D M K E J L,.j35 D M K F G I,.j35 D M K F G L,.j35 D M K F I J,.j44 D O E G F L,.j44 D O E I F M,.j44 D O E I G M,.j44 D O E J F I,.j44 D O E J G L,.j44 D O E J G M
]
private def spA35 : List OrigSpec := [
.j44 D O E K F I,.j44 D O E K F L,.j44 D O E M F I,.j44 D O E M G L,.j44 D O F I G L,.j44 D O F J G I,.j44 D O F J G L,.j44 D O I M F L,.j44 D O J K G L,.j44 D O J K I L,.j35 D O J F G L,.j35 D O K F G I,.j44 D Q E K G L,.j44 D Q E K I L,.j44 D Q E K I O,.j44 D Q E M F L,.j44 D Q E M G L,.j44 D Q E M I O,.j44 D Q F K I O,.j44 D Q I L F O,.j44 D Q I M F L,.j44 D Q I M F O,.j44 D Q J K F O,.j44 D Q J K G M,.j44 D Q J L E I,.j44 D Q J L F M,.j44 D Q J L F O,.j44 D Q J M E I,.j44 D Q J M E L,.j44 D Q J M G O,.j35 D Q E F I M,.j35 D Q E F J O
]
private def spA36 : List OrigSpec := [
.j35 D Q E F M O,.j35 D Q E J M O,.j35 D Q J F G I,.j35 D Q J F G L,.j35 D Q K E I L,.j35 D Q K E I M,.j35 D Q K E I O,.j35 D Q K E J L,.j35 D Q K E J M,.j35 D Q K E J O,.j35 D Q K F G I,.j35 D Q K F I M,.j35 D Q K F I O,.j35 D Q K F J M,.j35 D Q K F J O,.j35 D Q K J M O,.j44 D R E J F L,.j44 D R E K G M,.j44 D R E O I L,.j44 D R E Q I L,.j44 D R E Q I M,.j44 D R I L F O,.j44 D R I M F O,.j44 D R I O F M,.j44 D R J L I M,.j44 D R J M G L,.j44 D R J Q G L,.j44 D R J Q G M,.j35 D R E F I K,.j35 D R E F J K,.j35 D R E F J M,.j35 D R E F M Q
]
private def spA37 : List OrigSpec := [
.j35 D R E I M Q,.j35 D R E J M Q,.j35 D R E K M O,.j35 D R K E I L,.j35 D R K E I M,.j35 D S E F J K,.j35 D S E J M R,.j35 D S E J O Q,.j35 D S E J O R,.j35 D S K J M R,.j35 E J G F G I,.j35 E K J F G I,.j35 E K J F G J,.j44 E L J K F G,.j44 E L J K G I,.j35 E L K F G I,.j44 E M I L F G,.j44 E M J K F G,.j44 E M J K F I,.j44 E M J K F L,.j44 E M J K G L,.j44 E M J K I L,.j44 E M J L F G,.j35 E M J F G I,.j35 E M J F G L,.j35 E M K F G I,.j35 E M K F G L,.j35 E M K F I J,.j44 E O I L F G,.j44 E O I L F M,.j44 E O I M F G,.j44 E O I M F L
]
private def spA38 : List OrigSpec := [
.j44 E O J K F G,.j44 E O J K F I,.j44 E O J K F L,.j44 E O J K F M,.j44 E O J L F G,.j44 E O J L F M,.j44 E O J M F G,.j44 E O J M F I,.j44 E O J M F L,.j44 E O J M I L,.j35 E O J F G I,.j35 E O J F G L,.j35 E O K F G I,.j35 E O K F G L,.j35 E O K F G M,.j35 E O K F I J,.j44 E Q I K F O,.j44 E Q I L F O,.j44 E Q I M F O,.j44 E Q I M G O,.j44 E Q J K F G,.j44 E Q J K F I,.j44 E Q J K F M,.j44 E Q J K F O,.j44 E Q J K G L,.j44 E Q J K G M,.j44 E Q J K G O,.j44 E Q J K I L,.j44 E Q J K I M,.j44 E Q J K I O,.j44 E Q J K M O,.j44 E Q J L F G
]
private def spA39 : List OrigSpec := [
.j44 E Q J L F M,.j44 E Q J L F O,.j44 E Q J L I M,.j44 E Q J M F G,.j44 E Q J M F L,.j44 E Q J M F O,.j44 E Q J M I O,.j44 E Q K M F O,.j44 E Q L M G O,.j35 E Q J F I O,.j35 E Q J G I O,.j35 E Q K F G I,.j35 E Q K F G L,.j35 E Q K F G M,.j35 E Q K F G O,.j35 E Q K F I M,.j35 E Q K F I O,.j35 E Q K F J M,.j35 E Q K F J O,.j35 E Q K F L O,.j35 E Q K F M O,.j35 E Q K G I L,.j35 E Q K G I O,.j35 E Q K G M O,.j35 E Q K I L O,.j35 E Q K J M O,.j35 E Q K K M O,.j44 E R I L F O,.j44 E R I M F O,.j44 E R I O F M,.j44 E R I Q F O,.j44 E R J K F O
]
private def spA40 : List OrigSpec := [
.j44 E R J K G M,.j44 E R J L G M,.j44 E R J M F G,.j44 E R J M F O,.j44 E R J O F I,.j44 E R J O F L,.j44 E R J Q F G,.j44 E R J Q F I,.j44 E R J Q F L,.j44 E R J Q F M,.j44 E R J Q G L,.j44 E R J Q G M,.j44 E R J Q I L,.j44 E R J Q I M,.j44 E R J Q I O,.j44 E R K M F G,.j35 E R J F G I,.j35 E R J G L O,.j35 E R J I L Q,.j35 E R K F G I,.j35 E R K F J M,.j35 E R K I L M,.j35 E R K I L Q,.j35 E R K I M Q,.j35 E R K J M Q,.j35 E R K K M O,.j35 E R K L M O,.j35 E R Q K M O,.j44 E S J K K Q,.j44 E S Q R I L,.j35 E S K F G I,.j35 E S K F J K
]
private def spA41 : List OrigSpec := [
.j35 E S K I M Q,.j35 E S K J M Q,.j35 E S K J M R,.j35 E S K J O Q,.j35 E S K J O R,.j35 E S K K O R,.j35 E S K M O R,.j35 E S K M Q R,.j35 E S Q F J K,.j35 E S Q K O R,.j35 E S Q K Q R,.j35 E S R F J K,.j35 E S R I L Q,.j35 E S R J M Q,.j35 E S R K M O,.j35 E T J I K S,.j35 E T J K R S,.j35 E T K I O Q,.j35 E T K J K S,.j35 E T K J M Q,.j35 E T K J O Q,.j35 E T K M Q S,.j35 E T K M R S,.j35 E T K O R S,.j35 E T K Q R S,.j35 E T S K M O,.j35 E T S K Q R,.j44 F L J K G J,.j44 F M I K G L,.j44 F M I L G I,.j44 F M J K G I,.j44 F M J K G L
]
private def spA42 : List OrigSpec := [
.j35 F M K G I J,.j44 F O G M G I,.j44 F O I K G M,.j44 F O I L G I,.j44 F O I L G L,.j44 F O I L G M,.j44 F O I L K M,.j44 F O I L L M,.j44 F O I M G I,.j44 F O I M G L,.j44 F O J K G L,.j44 F O J K G M,.j44 F O J M G I,.j44 F O J M G L,.j35 F O G J K M,.j35 F O K G I J,.j35 F O K G I M,.j44 F Q I K G O,.j44 F Q I L G I,.j44 F Q I L G M,.j44 F Q I L G O,.j44 F Q I L M O,.j44 F Q I M G L,.j44 F Q I M G O,.j44 F Q J K G L,.j44 F Q J K G O,.j44 F Q J K M O,.j44 F Q J M G L,.j44 F Q L M G L,.j44 F Q L M G O,.j35 F Q I G I O,.j35 F Q K G I J
]
private def spA43 : List OrigSpec := [
.j35 F Q K G I M,.j35 F Q K G I O,.j35 F Q K L M O,.j35 F Q M G L O,.j44 F R I K G M,.j44 F R I L G M,.j44 F R I L G O,.j44 F R I M G O,.j44 F R I O G I,.j44 F R I O G L,.j44 F R I O G M,.j44 F R I Q G M,.j44 F R I Q G O,.j44 F R I Q L O,.j44 F R I Q M O,.j44 F R J M G L,.j44 F R J M G O,.j44 F R J O G L,.j44 F R J O G M,.j44 F R J Q G L,.j44 F R L Q G O,.j44 F R M O G I,.j44 F R M O G L,.j44 F S I Q G I,.j44 G O J K L M,.j44 G Q I K L M,.j44 G Q I K L O,.j44 G Q I K M O,.j44 G Q I L M O,.j44 G Q J K L M,.j44 G Q J K L O,.j44 G Q J K M O
]
private def spA44 : List OrigSpec := [
.j35 G Q K L M O,.j44 G R I Q L M,.j44 G R I Q L O,.j44 G R I Q M O,.j44 G S I K O R,.j44 G S I Q O R,.j44 G S J K O R,.j44 G S J K Q R,.j44 G T J K R S,.j44 G T M Q R S,.j44 I O J K L M,.j44 I Q J K K M,.j44 I Q J K K O,.j44 I Q J K L M,.j44 I Q J K L O,.j44 I Q J K M O,.j35 I Q J K M O,.j35 I Q J L M O,.j35 I Q M K M O,.j44 I R J K L M,.j44 I R J K L O,.j44 I R J K L Q,.j44 I R J K M O,.j44 I R J K M Q,.j44 I S J K K R,.j44 I S J K L M,.j44 I S J K L Q,.j44 I S J K L R,.j44 I S J K M O,.j44 I S J K M Q,.j44 I S J K M R,.j44 I S J K O Q
]
private def spA45 : List OrigSpec := [
.j44 I S J K O R,.j44 I S J K Q R,.j44 I S J R L Q,.j44 I S K R L Q,.j35 I S J K O R,.j35 I S J L O R,.j44 I T J K M Q,.j44 I T J K O Q,.j44 I T J K Q R,.j44 I T J K Q S,.j44 I T J K R S,.j35 I T J K R S,.j35 I T J L Q S,.j35 I T J L R S,.j35 I T J M R S,.j35 I T J Q R S,.j35 J Q K K M O,.j35 J Q K L M O,.j35 J S K K O R,.j35 J S K L O R,.j35 J S K L Q R,.j35 J S K M O R,.j35 J S K M Q R,.j35 J T K L Q S,.j35 J T K L R S,.j35 J T K M Q S,.j35 J T K M R S,.j35 J T K O Q S,.j35 J T K O R S,.j35 J T K Q R S,.j44 K R O Q L M,.j44 K R O Q M O
]
private def spA46 : List OrigSpec := [
.j44 K S O Q Q R,.j35 K S R L M O,.j35 K S R L M Q,.j44 K T R S L O,.j35 K T R L Q S,.j35 K T R M Q S,.j35 K T R M R S,.j35 K T S L M O,.j35 K T S L O R,.j35 K T S L Q R,.j35 K T S L Q S,.j35 K T S M Q R,.j35 K T S Q R S,.j44 L S M Q O R,.j44 L S O Q M R,.j44 L S Q R M O,.j44 L T M Q R S,.j44 L T O Q R S,.j44 L T Q S M R,.j44 L T R S M O,.j44 O T Q R R S
]
private def origSpecsA : SpecTree := .node (.node (.node (.node (.node (.leaf spA0) (.leaf spA1)) (.node (.leaf spA2) (.node (.leaf spA3) (.leaf spA4)))) (.node (.node (.leaf spA5) (.node (.leaf spA6) (.leaf spA7))) (.node (.leaf spA8) (.node (.leaf spA9) (.leaf spA10))))) (.node (.node (.node (.leaf spA11) (.node (.leaf spA12) (.leaf spA13))) (.node (.leaf spA14) (.node (.leaf spA15) (.leaf spA16)))) (.node (.node (.leaf spA17) (.node (.leaf spA18) (.leaf spA19))) (.node (.leaf spA20) (.node (.leaf spA21) (.leaf spA22)))))) (.node (.node (.node (.node (.leaf spA23) (.node (.leaf spA24) (.leaf spA25))) (.node (.leaf spA26) (.node (.leaf spA27) (.leaf spA28)))) (.node (.node (.leaf spA29) (.node (.leaf spA30) (.leaf spA31))) (.node (.leaf spA32) (.node (.leaf spA33) (.leaf spA34))))) (.node (.node (.node (.leaf spA35) (.node (.leaf spA36) (.leaf spA37))) (.node (.leaf spA38) (.node (.leaf spA39) (.leaf spA40)))) (.node (.node (.leaf spA41) (.node (.leaf spA42) (.leaf spA43))) (.node (.leaf spA44) (.node (.leaf spA45) (.leaf spA46))))))
private def rsA0 : List (List Lit × List Cid) := [
([U4,A7,N D K O,N B K O,E6,F3,I5],[a4,a3,a5,a6,t6,e I K,i7,j3,rB,e J I,y1,v2,n1,e0]),([A1,F6,A0,A3,N L O Q,F3,V2,B4,E6],[a0,a8,a4,a3,a5,a2,tD,b R T,c D S,vO,gQ,c6,b M R,b D I,b D J,gR,jI,j4,qF,e4,qG,bQ,a F Q,cL,e0,f S A,n1,v3,e R I,b O S,z8,mG,d T B,f O D,z9,f R Q,q2,c E K]),
([D2,P E G L,A0,N L O Q,S9,A3,N D J O,F3,B5,V2],[a0,a8,a4,a3,a5,a2,v2,fK,b R T,c D E,vO,gQ,c6,m3,b D I,e J G,jI,bQ,e E K,zI,f O D,z9,f R Q,f B G,c E K]),([B1,F3,A0,A6,A3],[a0,a1,a8,a4,a3,a5,a6,a2,t7,l5,c L D,c D S,qI,b L A,i7,rD,f F K,c6,d M S,b D I,qJ,y2,a I M,f9,gS,aS,jI,qF,c8,b R T,cM,rE,e7,vO,gQ,f S B,bQ,fK,d O J,f S A,d A S,q3,v3,b S E,f S D,m4,e E A,b T L,b J O,f G G,vQ,f O D,f Q J,f R Q,f B A,c A R]),
([S9,G4,N B K M,K9,N E J M,I6,Y6,I5,J6],[a4,a7,a5,a6,a2,h7,f I O,f I Q,i7,n1,b B O,c B I,j3,t8,e G E,n9,e3,mI,e0,v2]),([P A E J,A6,A0,J6,A3],[a0,a8,a4,a3,a7,a5,a6,a2,b R S,d O A,i7,c6,aS,gR,j4,qF,tE,cM,rE,d K O,cO,tF,a R K,f G M,b D G,f F O,q4,jJ,jK,d S T,f S E,iF,c M T,d6,g3,e5,c D M,tG,c I S,c9,a K K,e3,y3,f F L,vR,f S F,c A S,v3,a J J,f S A,b J K,vQ,f O G,f Q J,f5,tI]),
([M0,G6,I5,N A E J],[a0,a1,a4,a3,a7,a6,a2,qK,oA,b J K,i7,rD,c6,b A B,a B O,aS,c A B,b E R,c0,gT,b A E,iF,jJ,c M T,f A F,g3,d R M,b K J,c A S,a K K,vR]),([N I O Q,A6,A0,I5,N A E J,N D K Q,N B K O],[a0,a1,a4,a3,a7,a5,a6,a2,oB,t7,l5,b R F,b R G,v3,rB,d O A,i7,c6,a F J,a F K,cL,a M O,gT,m5,f S I,d Q I,l0,e E D,q9,e J I,zJ,a S E,e7,f9,t6,j5,f S A,tE,b A E,q4,h1,n1,v2,g4,jJ,e L L,c Q D,rF,vS,f J Q,dE,jL,f R Q,b L F,o0,e L R,b O B,iF,a T M,c M T,zK,f A F]),
([L0,A6,A0,I5,N A K O,N A E J,K7,N D K Q,N B K Q],[a0,a1,a8,a4,a3,a7,a5,a6,a2,g4,t7,fL,l5,c L D,a R R,bR,rB,d O A,i7,b A K,c6,b D T,a L F,d M S,c J O,cL,gT,f S I,j3,b7,c M F,d L B,c8,e F F,c3,a J R,fM,a M D,gR,b L E,b Q K,e7,hA,m3,l1,n4,t9,gQ,v2,mJ,jJ,d T I,rF,f J F,b O F,d T L,dF,c Q D,f E Q,jL,f R Q,b L F,o0,e L R,b K B,iF,a T M,c M T,zK,f A F]),([A6,A3,A0,J6],[a0,a1,a4,a3,a7,a5,a6,a2,f S G,l5,d O A,i7,c6,oB,y2,aS,jI,j4,qF,tE,cM,rE,d L G,f S I,f S J,a J R,t0,f A B,l1,f S K,jJ,f S E,a M B,iF,a B S,c M T,b4,g3,a L J,tG,d L B,d R O,b L E]),
([J2,N A D G,D9,D3,N E J M,A9,E6],[x2,cQ,b J S,f G F]),([D3,D1,A0,B0,D9,E6,A3,G4,L2,N E J M],[a0,a4,a3,a7,a2,a G D,vT,c6,x3,t8,gR,jI,d M G,qL,b6,a F O,b R S,c G T,y4,e Q E,mK,hB,n1,a K Q,d I J,hD,e0,aT,jM,v2,z9,mI,qM,e E L,c G B,f G F,f O B,w2,oD,f J K,c A R,b S A,f B E]),
([D1,N E J M,A0,A3,G9,G4,B0,D9,E6,L2],[a0,a4,a3,a7,a5,a2,f S O,vT,c6,mJ,jO,x3,t8,gR,qF,a B G,h7,b6,tJ,b5,hD,c J A,aT,f O B,z9,f L F,f B B,c A A]),([E7,J2,A3,A0,E6,N B E I,G4],[a0,a1,a2,mJ,b M D,u5,l5,c6,hE,hA,gR,c R F,g9,z9,b T J]),
([N E J M,E6,B0,D9,A3,A0,G4,R5,G9,L2],[a0,a1,a3,a2,f S Q,t7,vT,c6,a I J,tK,b T G,cQ,hF,gR,jI,d M K,b L D,tL,d T T,b T K,c G B,y4,a L K,d T M,u0,x2,g5,a B M,rG,d R S,e Q E,f G F,tM,b K G,a J M,a B I,xA,d T J,f J J]),([E6,G4,A0,A3,L2,F3,B0,D9,R5,G9],[a0,a1,a8,a3,a7,a6,a2,a I L,f S S,t7,l5,vT,c6,a M B,f9,x3,t8,gR,jI,j4,qF,b6,b A F,h0,y4,c L T,m0,e F E,e L E,e L K,fM,d Q G,hA,b L S,mJ,v2,f G K,rF,d T A,b J S,gQ,e2,e7,c Q D,b O D,f E S,f F E,oD,e L S,o0])
]
private def rsA1 : List (List Lit × List Cid) := [
([J2,E2,A0,A3,A7,V9,N E J M,X1,K2,I6],[a0,a5,a6,a2,e G E,h7,c6,h1,gR,a O J,b M Q,d O D,b I E,e B D,c R F,g9,z9,b T J]),([M0,N F I O,A0,A8,B0,A3],[a0,a1,a4,a3,a7,a5,a6,a2,b J L,b G J,fL,b R O,x3,a J B,dG,c6,g3,t8,a B G,oE,b6,a J A,e7,gR,jI,qF,b1,b A F,b F R,gQ,a D A,a F O,h0,e3,e T M,c L T,b F S,bS,d S O,e D E,c D A,c J A,e T Q,c B J,bT,v4,h1,f G K,f A F,f T A,a G D,aT,i5,z9,f J S]),
([D3,D1,B0,D9,E6,A3,A0,L2],[a0,a3,a7,a2,vT,b A T,c6,x3,q9,j4,qL,b6,q4,t1,c G T,y4,c3,a O S,dI,f S T]),([G4,F3,A3,L2,E6,B0,D9,R5,A0,Q4],[f S T,b T O]),
([B5,X1,O1,P F L O,D9,N B K Q,D2],[b I E,b G T,e E O,z2]),([I0,P F L O,D1,P B F I,J3,W0,E7,N D K Q,O1,D9,N A K Q],[a4,a5,b L M,g0,e L A,b L R,rI,f B J,t2,hD,qO]),
([N L O R,J3,D9,N B K Q,D2,O1,W0,D1,A7,P B F I,E7,N D K Q,N A K Q,B0],[a7,b B Q,b B K,tO,c I B,j1,b B F,f T G,a O E,e0,e E K,tQ,f T F,f B J,a G R]),([A1,P G L R,J3,K8,N A K Q,R6,B4],[a8,d T B,tD,q2,b M S]),
([Y0,A7,B4,E7,D9,D2,D1,B0,L2,A0,A3],[a0,a8,a4,a3,a7,a5,a6,a2,bA,c M L,b G O,z9,jO,vT,b M I,i7,c6,d G J,f O E,x3,y2,gR,jI,d G L,j4,bT,b6,iG,c J A,rJ,f O B,b Q J,oD,c E K,o0,f T I,f K R,rK,z8,f T J,fK,d A S,e E K,oF,f B G]),([A7,E7,B0,D9,D1,B4,D2,L2,A0,A3],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,c M L,bA,b M D,f T K,dJ,jO,vT,b M I,c6,a I D,d G J,aT,zI,d I D,d M T,x3,j4,bT,b J B,fK,b6,mG,c J A,z8,rJ,a E L,t2,rK,b Q J,b Q L,f K L,qO,a R O,e L A,g0]),
([D1,E6,B0,A0,A3,B3,R5,Q4],[a0,a8,a4,a3,a7,a5,a6,a2,c K L,rL,a I M,i7,c6,o7,f Q M,x3,g3,t8,y2,j4,gT,b6,f T D,b A I,c G T,jO,q4,fO,c3,f T E,m4,f T L,tJ,jQ,c E O,b I I,e S F,c R B,zL]),([S9,B3,A3,R5,A0,J6],[a0,a1,a8,a4,a3,a7,a5,a6,a2,f S L,t7,fL,l5,f I M,f I Q,i7,c6,o7,b G I,b A J,b A S,oE,gR,jI,qF,tR,b B D,b D I,j3,a M O,b E E,iI,iF,a M I,b6,b A E,c M T,y4,c L T,g3,f T B,e T Q,qQ,a I M,f T M,m3,b T O,f T E,f S S,a L F,jK,e F F,f A F,g6,d Q G,hA,rG,v2,n2,f G K,rF,n1,b J S,gQ,d T A,e2,e7,c Q D,b O D,f E S,f F E,oD,e L S,o0]),
([B3,A3,A0,R5,J6],[a0,a1,a4,a3,a7,a5,a6,a2,f S L,f T O,fL,i7,c6,o7,b G I,b D D,v3,rB,oE,aS,gR,jI,j4,qF,b D E,tR,u1,m6,eM,a D B,a F Q,cL,a M O,gT,b E E,b B B,d S S,u6,e J I,zJ,e Q Q,iF,b6,b A E,v4,hB,b K F,c M T,c L T,b B M,g3,e T Q,c D A,c J A,f G J,f A F,f S S,a J B,f5,a J A,f T A,aT,hD,z9,f B D]),([Y0,N E J L,B5,M1,N D J L,D9,Y1,P E F M,G7,O5,P E G M,A3,A0],[a0,a1,a4,a2,z9,c D K,dJ,c6,f B F,f B I,xB,d M T,gR,mL,c E R,tL,c D D,e G S,e Q B,v2,hB,e B M,mM,d T E]),
([E8,M1,N A K Q,B5,N D J L,I9,B1,N L Q R,P E G M,P E F M],[a0,a1,a4,a6,a2,c D D,fL,tS,fQ,e S F,e S I,c A T,c E O,v5,e G S,e O O,v2,hB,e B M,mM,d T E]),([N E J L,M1,B5,N D J L,D9,Y1,P E F M,O5,P E G M,A3,A0,A7],[a0,a4,a2,b T B,fK,c6,zI,jI,f T R,e E K])
]
private def rsA2 : List (List Lit × List Cid) := [
([U5,B5,E6,N D K Q,P J L Q,N B K Q],[a0,a1,a8,a5,tT,e F D,l5,m3,hA,v2]),([J2,B5,A0,A3,B1],[a0,a1,a8,a9,a3,a5,a6,a2,qK,u5,t7,l5,dJ,m3,rD,w3,oG,c6,a Q M,hF,d M T,v2,zM,gR,jI,j4,v5,tS,c G S,d D D,d D E,hA,e E L,e E T,mO,q4,f O M,b T B,e F F,f O Q,rL,e I M,c B L,f J I,iJ,hE,c R F,g9,z9,b T J]),
([J7,N F L R,A4,N B K O,G9,Y0,A0,F0,B8],[a0,a3,a6,a2,b D R,f O Q,f Q E,rL,c A R,f G A,e E A,e7,vO]),([U6,N F L R,A4,N A K Q,Y0,A0,E9,U7,G9,N E I O,W1],[a0,a3,a6,a2,mQ,c D K,b E A,cA,f G A,mM,f O D,e7,mR,vO,f R Q,e D R,c A R]),
([A7,A4,A3,A0,B5,A5],[a0,a1,a8,a9,a4,a3,a5,a6,a2,qK,l5,dJ,aA,m4,i7,c6,a Q M,d M T,a F R,aS,gR,jI,j4,qF,d M G,qL,c G S,b E R,f S L,f T Q,a F Q,a M O,qI,b L A,rD,w3,oG,g A B,e R M,qJ,d O J,d D E,t6,e E L,mO,zM,zI,e E K,c M E,b R T,e E R,f O M,c G G,c G E,f O F,f O G,z9,f K D,f B E,f B L,a T D,b S J,c A A,f B B,hB,b R J,f J I,g A D,a L B,c B L,g A E,rL,c K L,g3,f J L,f T R,n3]),([A4,B5,A3,A0,A5],[a0,a1,a8,a4,a3,a7,a5,a6,a2,g A F,dJ,aA,m4,i7,c6,a L L,b O Q,d M T,a F R,y2,aS,gR,jI,d M G,qL,a D K,c D R,e O L,b E R,b R S,f T Q,e E R,gT,b E E,a K Q,rM,w3,b6,gS,b T L,zO,b R J,y5,b S G,rL,f I G,f O Q,n3,f T S]),
([Q4,B5,B1,A3,A0,B7],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g A B,qK,dJ,fK,rL,a K B,uA,qI,w3,c F G,oG,c6,a Q M,d M T,a D M,g3,y2,d F G,f O Q,bB,zM,gR,jI,c G S,qR,d A S,iK,c G E,e E R,a R E,b S G,b K I,f T S,f T T]),([B5,A3,A0,A5],[a0,a1,a8,a4,a3,a5,a6,a2,g A G,dJ,fK,i7,c6,v2,b I A,d M T,y2,aS,jI,j4,d M G,qL,d G Q,d G T,m3,tS,d A S,b E R,eO,f S L,f T Q,q4,f O M,a D M,e E K,a F S,a F Q,cL,gT,qI,oG,d B J,q3,g A I,e J I,qJ,f K Q,f K S,rB,w4,b S E,c E B,qS,f S D,qT,e7,a G F,e Q K,e Q S,d B A,zI,e I I,z9,f B L]),
([N L O Q,A3,A0,A1,B1,B0],[a0,a1,a9,a3,a5,a6,a2,b G J,t7,l5,vO,qI,uB,rD,oG,f F K,c6,b F R,qJ,a I M,f6,f Q L,gS,gR,j4,qF,b F S,b M L,gT,f S B,a M O,o0,b A I,e I Q,q4,jK,c3,rF,t9,b O B,c Q D,d T A,f F E,e L S]),([P E F M,D1,A0,M2,A3,P B F I,N F G M,A1,P F M O,K0],[a0,a1,a8,a5,a6,a2,a K F,e Q K,dJ,m5,c6,d J I,d M T,a R E,gR,j4,tS,h8,e K T,e S I,f O L,e0,rI,a E M,b I L,b Q O,qO,aT,hD,z9,f B F]),
([U6,B1,A1,A0,M2,A3,K0],[a0,a1,a8,a4,a3,a5,a6,a2,fL,l5,dJ,uB,rD,f F S,f G A,d M T,f6,qQ,tS,b M E,g3,m3,c I F,g A L,b L O,v6,e0,v5,e S I]),([A2,D1,B1,A1,R7],[a0,a1,a2,e0,fL,e S I,v6,v5]),
([N F G M,W1,A3,A0,A1,Q4,Y1],[a0,a8,a5,a2,b Q A,xD,c E R,c6,z8,c E Q,gR,e K D,d T B,mG,e M I,z9]),([D1,M1,G9,B1,A1,R7,N D K Q,P J L Q],[a4,g A O,tT,n1,e Q B]),
([A3,A5,A0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g A J,qK,t7,l5,dJ,i7,c6,a Q M,d M T,y2,gR,j4,qF,d M G,qL,tS,c G S,f S L,f T Q,uD,qI,b L A,uB,w3,oG,g A K,c B E,zM,b B I,e7,tD,c G E,d T S,c G G,g A M,b M T,rL,g A Q,g3,f O Q,g A R,b T B,t9,d T O,d T A,rF,b O B,b O E,xE,e L T,c Q D,f F E]),([B1,R7,A0,A7,F9],[a0,a9,a3,a6,a2,c O K,qI,w3,g3,iL,f Q Q,f R M,d L I,wA])
]
private def rsA3 : List (List Lit × List Cid) := [
([X2,O2,J0,P D F L,E2,A0,A2,A1,P B F J,R0,R7,Y7],[a0,a7,xF,wA,c Q A,cB,e G I,c R K,f E L]),([P E K M,J0,O3,A2,A0,Q5,A1,U8,O2,A5],[a0,a3,a7,a6,a2,g A S,a J O,c7,d I M,f E L,cR,c O K,d Q M,zQ,b A F,c L F,c Q F,e7,g3,d L R,hG,b O E,cD,i0,e M Q,c G D,e A T]),
([A1,J2,A0,A5],[a0,a1,a8,a3,a7,a5,a6,a2,g A S,qK,oA,b R B,u5,t7,l5,m3,b A K,uE,c K S,h2,cR,c O K,a Q M,hF,b A J,b E T,b E E,e7,n5,a R I,m5,oI,hG,zR,dG,e9,b A F,hI,a B T,n4,a E R,t9,f6,dK,fR,b M J,iM,f G Q,f G T,f I F,g A T,a J G,cE,o7,f M F,c O A,f I K,b F L,e G D,mS,g B B,c I D,e G I,c Q A,c Q D,f D E,cD,d A M,f F A,d R T,e J M]),([K9,O3,A5,E6,J2,A4],[a0,a1,a3,a7,cQ,d D F,mI,l5,vT,oJ,hA,x3,j2,rO,cD]),
([R8,R7,F9,L8,D3,A7,O6,P E I M,A5],[a0,a3,a7,fS,h2,f I B,b E E,c K F,f R A,wA,mT]),([R7,J2,A5,A0],[a0,a1,a8,a3,a7,a5,a6,a2,g A S,jR,u5,t7,l5,m3,cR,c O K,g A T,hF,v2,e7,n5,g3,o7,dG,f F S,tL,c O A,f9,hA,uF,z3,b T M,g B F,c G D,c J S,f M D,mK,d D K]),
([J2,A5,A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,g A S,jR,rQ,qK,u5,t7,l5,dJ,m3,c K S,zS,h2,c O K,a R D,hJ,c F O,a Q M,hF,v2,f G T,b E E,g3,f I L,f Q T,bD,hA,uG,jS,tL,qQ,a E G,mT,o1,fM,b T O,a E F,h9,c L L,f G S,a B E,bT,oK,c K Q,bE,l2,c J B,d A M,d M Q,c F G,c G R,dL,zT,hE,b T E,c R F,f Q D]),([A4,A7,B7,A5,P L Q S,D1,N E J L],[a0,a1,a8,a4,a5,bA,dJ,aA,m4,hK,zI,d B R,f O F,f Q D,f D L,rR,a T B,b T T]),
([A2,D2,P L Q S,A5,J7,N B K M,O0,D1,A7],[a D M,e0,zI,xG,b I B,f Q D,y6]),([A7,N D K M,N F G O,D1,A5,P B F I,B3,O0,N I L Q,J7,N B K M],[a4,a5,a6,e I B,jS,c F O,g B J,g B K,b L Q,e R Q,e S Q,cS,f Q D,rI,aT,u7,qO]),
([R8,N F G O,O0,D1,A5,N I L Q,I7],[a0,a1,a8,a9,a4,a7,a5,a6,a2,b B J,qK,dJ,d M Q,jS,a O Q,b Q G,i7,l6,xI,b F G,c F G,c L R,fO,uF,y2,b E E,t8,rO,d0,g B L,zO,e S D,c E E,b I J,e O T,c R B,b O I]),([E8,N I K R,F9,W2,B7],[a8,a3,b0,a7,a5,a2,nA,c O K,e O J,a K B,fO,e S D,t8,iO,y2,b I J,tJ,c R B,c E Q,zL,e S F]),
([A2,P L Q S,A5,P F M Q,P E F M,D1,A7],[a0,a1,zI,dJ,f Q D,d F J,e S O,iK]),([N I L Q,L8,A0,A5],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g A S,g B I,dJ,c F O,f G R,c L J,nA,c K S,cR,c O K,d A J,a S M,f G T,f I A,g3,jS,g B M,n3,qQ,iL,fO,d J I,c G D,b B G,w3,f Q Q,f O I,g B O,bA,uI,a I D,d G M,f M D,c I J,c K Q,g B Q,b5,a D D,fK,b Q A,b M O,z8,mG,oL,f Q D,f3]),
([W2,A1,K8,U8,B7,L5,O3,L2,L8],[a0,a8,a5,c J S,c G D,n2,f M D,rK,w5,z8]),([I0,A7,F9,R7,D1,A5,L2,L8],[a0,a8,a4,a3,a7,a5,a2,bA,c O A,aA,fK,n1,b L M,zS,h2,cR,c O K,c L J,uE,a I D,d J K,b E E,e7,d G I,d G M,b E T,uF,e T S,oM,g B S,iM,d A M,f M K,f R A,d G E,wA,c E A,c I D,c K F,e J T,e T J,rS,rK,b O D,rI,z8,a G O,mG,fT,f Q F,c1])
]
private def rsA4 : List (List Lit × List Cid) := [
([A7,L8,A5,A0],[a0,a4,a3,a7,a6,a2,g A S,g B I,g B R,h2,cR,g A T,b E E,e7,o7,m5,c O A,g B T,hI,eQ,zI,b S A,wA,f M D,c I D,c G D,rO,f Q F,i1,u2]),([L8,A5,A0],[a0,a1,a8,a4,a3,a5,a6,a2,g A S,g B R,g D A,qK,fL,b R M,nA,c K S,zS,cR,jT,e S I,a Q M,y2,e S D,e7,a R I,e T G,b J D,zR,w6,uF,c S E,c S F,a K Q,oF,f O J,f I F,e S E,jS,c E J,zO]),
([R8,A2,O0,P E I M,S9,D1,K9,E6,A5],[a4,a7,a6,a2,d I F,i7,b B O,x3,t8,rO,e3,i1,mI,e0,zI,b I B,f Q F,e T A,rT,a G J]),([A2,A8,D1,K9,E6,N I M Q,O0,P E I M,S9,A5],[a0,a4,a7,a5,a6,a2,a D M,g D D,f L R,i7,t8,c J B,b A E,e G Q,e3,cD,a E A,e0,d B I,d D R,h7,e I D,hB,v2,d Q K,mI,bE]),
([A5,A0],[a0,a8,a4,a3,a7,a5,a6,a2,g A S,g B I,g D B,i7,c L J,nA,c K S,zS,h2,cR,c O K,qI,a K M,b E E,e7,t8,o7,a K L,oI,hG,dG,e3,c O A,a J F,e G Q,bA,d A A,a J E,d G I,d G M,g D E,fK,n1,bT,e T L,c J B,d A M,f R A,g B M,rS,d S F,d G E,b O D,u7,wA,rI,z8,c E A,a G O,mG,fT,f Q F,c1]),([P B F G,P B D K,A0,N L R S,P E I M,P A B K,Y0,R7,B3,N D K M,I0],[a0,a8,a4,a3,a7,a5,a6,a2,bF,a D Q,aA,fK,n1,b L Q,d F B,rI,z8,c6,aB,b M I,c M I,a I A,aS,b G O,wB,nB,m7,a I M,x4,a I K,m6,e S D,d F D,e7,tD,bT,a I D,uF,a D R,w5,b M S,c L L,wA,aD,c K F,sA,e K S,c J D,c E K,wD,f Q G,fT,e M F]),
([N G L Q,Y0,A0,R7,N I J R],[a0,bF,aB,dM,c K G,uJ,wA,b E B,b D Q]),([Y0,N L R S,A0,P E I M,R7,B3,I0,P A J K],[a0,a8,a4,a3,a7,a5,a6,a2,bF,oO,aA,fK,n1,b L Q,o7,aB,b M I,wE,wB,nB,m7,v7,a I M,g D I,e S D,d J K,e7,d A E,tD,a T Q,uF,hG,b M S,t9,e G R,bA,d G I,n2,b K R,rK,d O S,eR,z8,a B D,a B K,a E A,c T E,g D G]),
([R7,P E I M,A0,B3,I0,P A J K,P I Q R],[a0,a1,a8,a4,a3,a7,a5,a6,a2,bF,b B L,l5,fK,n1,b L Q,b D B,o7,aB,wE,d J I,d J L,b G O,wB,m7,v7,f O K,e S D,e7,g D J,uF,hG,t9,bA,a I D,d G I,mG,z8,rK,n2,a T Q,c K F,dM,wA,uJ,a L S,d G G]),([P A B F,K9,J4,A0],[a0,a3,a7,a6,a2,bF,c6,aB,aS,m7,m6,e7,hG,c R L,d S F,c J D,wD]),
([K9,I0,A0],[a0,a8,a4,a3,a7,a5,a6,a2,bF,fK,n1,b L L,b L O,b L Q,a O L,qI,aB,a K L,o7,b G O,wB,iQ,m7,v7,c O B,e7,d K M,t8,d K B,oI,hG,a Q O,d R R,eS,h3,d G I,bT,a S J,g D L,c J J,g D K,e R Q,f G T,u7,rI,z8,cS,a D T,hL]),([P B F G,B3,A8,Y7,U8,I0],[a8,a4,a7,a5,fK,rI,z8,cS,a E A,hL]),
([B3,Y7,A0,N F G O,I0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,bF,l5,aA,n1,b L Q,a O Q,c6,aB,fR,aS,wB,m7,v7,f R T,m3,m6,e S D,e7,bA,uF,hG,a I D,d G I,g D O,a E Q,u7,rK,b Q Q,d O T,n2,a B L,c T E,cS,qO,xJ,aT,oQ,c J T,wD,f Q G,m1,f A S]),([N B F G,O5,K5,A0,Y7,Y8,N D K L,D1,B7,M1,N F G O],[a0,a1,a8,a3,a5,a6,a2,bF,u7,l5,a O Q,uA,d J B,aB,sB,b A Q,v7,d R F,uB,g3,d Q E,qQ,b O M,b Q A,e Q B,d R B,d R I,c T G,qO,sA]),
([N I L Q,I0,A0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,bF,g D M,l5,fK,n1,b L Q,b Q G,aB,t9,b G K,wB,iQ,v7,f R T,b G L,e R Q,e S D,f G T,f I A,g3,bA,g D Q,qS,c I I,a I D,w3,oG,d A G,d I O,f O Q,f Q Q,zM,d G O,c G E,f D G,g D R,b M A,rI,z8,a G Q,a E A,mG,oL,wF,aD,b O E,gA,e M E,o0,f Q E]),([P B F G,I0,A0],[a0,a8,a4,a3,a5,a6,a2,bF,gB,aA,fK,b L Q,d F B,rI,z8,e A I,aB,b M I,b A J,c M I,a A R,b G O,wB,a I M,x4,a B A,e R O,e S D,tD,a G M,oR,g A T,a D R,a I D,a B Q,o7,f2,w5,c O A,c J J,f M D,g D K,e R R])
]
private def rsA5 : List (List Lit × List Cid) := [
([I0,A0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,bF,gB,g D T,l5,n1,b L Q,aB,wE,b G O,wB,nB,m7,v7,e S D,d J K,e7,g3,g A T,uF,hG,qQ,o7,rK,t9,b Q A,c O A,bA,d K B,d G I,n2,a T O,c K F,dM,wA,uJ,a L S,d G G]),([D1,B7,R7,A0,D3,A7],[a0,a8,a5,a2,g E A,bA,wE,c6,zI,d B Q,g D I,e T J]),
([P G L Q,G4,N B F G,A0,B7,L2],[a0,a1,a8,a3,a7,a5,a6,a2,bF,g E A,a T Q,t7,d J B,d J E,c6,aB,c O D,aS,nB,c O B,m7,v7,m6,d J K,e7,b G E,f L O,t8,m5,uF,hG,dG,hI,rK,f9,n2,f F J,mK,f I J,x5,h9,n6,f E L,a I T,d Q Q,e A L,gD,d B T,a J G,b I R,v2,sD,zQ,f I I,e B A,e M Q]),([B7,A7,R7,N B F G,L2,A0],[a0,a1,a8,a3,a5,a6,a2,bF,t7,l5,wE,aB,b G O,iQ,nB,m7,d J K,e7,uF,oI,hG,dG,rK,f9,g E B,hF,n4,m3,zR,g E D,c K F,dM,x6,wA,f E J,uJ,c S Q,c T L,aE,d Q E,f I F,u7]),
([N G L Q,R0,A0,R7],[a0,a1,a4,a3,a6,a2,bF,g E A,a Q K,fL,i7,aB,dM,oE,c K G,m7,f M G,wA,e7,f E I,d K I,dG,d B T,f M S,e M J]),([Y9,G0,R8,G4,A0,E9,A7],[a0,a1,a9,a3,a7,a6,a2,bF,g E A,a L S,d L I,t7,aB,l7,f Q R,iQ,m7,v7,f I F,f I K,e7,b G E,m5,dG,hI,f9,l3,d D K,aE,b J Q,v2,c S Q,c Q A,f E L,e G I]),
([N E R S,P E J M,G4,R8,K9,A0,D3,P G L Q,K5,P F L Q],[a0,a1,a4,a3,a7,a6,a2,f E K,bF,g D M,a O A,fL,i7,c6,c L J,f I E,f I I,aB,a O B,oE,aS,e6,nB,m7,d K G,f B T,m6,j3,e7,b A F,hI,dG,gD,a O I,wD,d F O,gE,lA,mI,b J Q,v2,e J M,d R T]),([U0,M3,P G L Q,P E Q R,A1,A0,D3,K9,O3,P E J M],[a0,a1,a4,a3,a7,a6,a M Q,g E A,f D E,fL,l5,b G B,i7,e J J,f I I,b E J,f D F,oE,c Q D,e Q I,f B T,gD,wD,f F B,d R T,a O F,e J O]),
([D2,P E Q R,P G L Q,O3,A0,J0,K9,K5,D3,P E J M,P E R S,D8],[a0,a1,a4,a3,a7,a6,a2,bF,g E A,b R B,a D E,a F T,b G B,b M I,f I E,aB,d B T,v4,a F S,b E J,a J F,d M E,m7,c R K,a D S,v2,xK,b A F,e G Q,e7,f I S,hG,b M S,a E R,g E J,a E K,c T S,e B G,zQ,n6,e A T,gD,e M Q,e F L,f I I]),([J2,P G L Q,D3,K5,A0,O3,K9,J0,D8,R8,P I L S],[a0,a1,a8,a3,a7,a5,a6,a2,a Q E,g B I,u5,t7,l5,b G B,m3,a Q D,aB,hF,b E J,dO,b G O,m7,b A F,e7,zR,dG,oS,f9,cQ,oT,g E K,hA,mI,j2,d F O,f I I,gD,d D Q]),
([A7,R7,A0,L2,N B F G],[a0,a4,a3,a7,a6,a2,bF,g E A,g E E,aB,c O D,a F T,hB,jO,jS,iQ,c O B,m7,v7,a F S,f I F,f I K,e7,g E G,xL,dG,c L L,wA,f M D,b F T,f I B,b G A,xM,g E L,e0,d Q K,v2,bE,mI]),([E8,D3,S6],[a0,a1,a4,a6,a2,qK,zO,a Q M,jS,a R I,f I F,w6,a K Q]),
([G0,N G L Q,A0],[a3,a6,a2,bF,aB,iQ,f G T,f I F,xL]),([D1,O9,F6,Y0,A0,P F G R,B7,G9,N B K M,O4],[a0,a3,a6,a2,bF,g E A,aB,iK,i1,v7,e Q B,f A R,f O Q,f Q G,w3,c J T,oQ]),
([B8,O6,B7,E2,G9,A8],[a9,a2,d A G,f O Q,d R G,e Q B]),([R0,N F G O,A0,N B F G],[a0,a1,a8,a4,a3,a7,a5,a6,a2,bF,u7,a Q K,b R B,t7,l5,c L D,jS,e D O,f G L,a O Q,aB,e D M,uA,c L G,m7,v7,sB,e7,g3,uF,hG,dG,qQ,rK,a E R,d Q Q,b Q A,c R M,z4,x5,c L L,f O G,n2,c T S,f B S,a T E,a T D,b Q D,g E R,hF,m3,zR,fR,hA,g E S,w3,f D A,c J T,wD,f Q G,j6,b T I])
]
private def rsA6 : List (List Lit × List Cid) := [
([J2,O9,A0,F6,E2,G9,A7,N F G O],[a0,a8,a4,a3,a7,a5,a6,a2,g B I,a Q F,uK,dQ,c L L,jS,m3,c6,aB,c I F,hF,uG,fR,aS,m7,m6,e7,zR,dG,fM,hA,oR,c R F,g E S,c T S,w3,f D A,c J T,wD,f Q G,j6,b T I]),([O9,N F G O,A0,N B F G],[a0,a1,a8,a4,a3,b0,a7,a5,a2,bF,g E A,u7,g E T,c L D,jS,e D O,a O Q,aB,f F I,e D M,uA,m7,v7,a T F,sB,e7,g3,t8,b O R,a A Q,uF,qQ,a O R,rK,b Q A,zO,mK,g F A,aT,f L E,g E R,b Q D]),
([N F G O,N B F G,A0],[a0,a1,a8,a4,a3,b0,a5,a6,a2,u7,bF,g E A,g F B,l5,jS,aB,uA,d J M,m7,sB,f K L,e7,a A Q,rK,dG,zO,c R D,xJ,hA,m3,fR]),([N B F G,A0],[a0,a1,a4,a3,a6,a2,bF,g F D,qK,aB,a Q M,b G O,iQ,a R I,f G T,f I F,w6,a K Q,g A T,g E M,o7]),
([G0,A0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,bF,dR,g F E,qK,aB,a E O,z8,e A I,a Q M,b G O,wB,iQ,nB,m7,v7,a R I,a Q J,e E E,f G T,f I F,d F D,e7,w6,a Q D,a D T,a E E,uF,a K Q,d D R,h9,a Q B,g A T,d F F,o7,b G A,a R M,a T Q,c O A,c O D,xM,wG,dI,n2,bE,hB,d Q K,g E G,c L L,f M D,g E L,f I B]),([J2,O9,A0,A7],[a0,a8,a9,a4,a3,a7,a5,a6,a2,g B I,g F E,g F F,uK,dQ,c L L,m3,aB,e A I,a O Q,jS,hF,uG,fR,m7,v7,a E G,e7,g3,a E F,h9,uF,zR,dG,qQ,tL,b T M,o1,b T O,n2,a B E,g F A,bE,c S D,hE,mI,dL,uL,oG,c G E,zM]),
([B1,K5,A0,D1,A7],[a8,a9,a4,a3,a5,a6,a2,bF,g E A,g F F,bA,i7,w3,oG,aB,e0,zI,jS,d B L,y2,zM,b G O,wB,v7,cF,d A S,g A T,d F G,f O Q,f K J,iK,b S G,b K L,e Q B,oR,b K S,b T O,c E R,a B Q,d O E,d O S,m4,f A Q,a B D,b I B,f Q E,c S D,e J S,o0,sE]),([N A F G,Y0,O9,A0,D1,J1,L5,N G R S],[a0,a4,a3,a5,a2,bF,g F E,g F F,b K T,aB,a O Q,jS,e F J,m7,v7,f B M,e7,g3,uF,qQ,b K R,b K S,n2,c J T,d F O,a F L,g E R]),
([N J M R,B5,N D E O,N G R S,O0,N E J M,B7,Q6],[a8,a5,f A R,b D S,c A A,e T A,m4,rT,b I B]),([O9,A7,A0],[a0,a8,a4,a3,a7,a5,a6,a2,bF,g E A,g F E,g F F,g F G,c L L,c L M,i7,b A K,aB,a O Q,jS,bA,e0,zI,e A O,g F I,b F A,y2,b G O,wB,eT,m7,v7,f R T,c2,f O G,o7,oQ,d B R,d A S,e7,sF,bT,c O A,f D L,uF,f M D,a T D,b S J,g F J,a L D,d O E,d O S,a B E,bE,c S D,i1,e F M,g F K,f Q G,c J D,c J T,dS,wG,e K A,b T M,b I B,m4]),
([A7,A0],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a6,a2,bF,g E A,g F E,g F F,g F L,t7,c6,aB,e A I,jS,eQ,d F E,d L I,aS,b G K,m7,v7,a E G,c R D,mT,hF,m3,m6,b G L,f K L,e7,iO,h9,uG,f R B,b T M,zR,dG,c K O,n2,hE,f Q Q,c J T,w3,u3]),([A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,bF,g E A,g F F,g F M,qK,i7,b A K,aB,jS,c E S,u5,b A B,y2,b A J,b G K,wB,m7,v7,e O I,zO,o8,d A S,b G L,e S D,uM,t8,c B D,f K G,f K I,lB,c E D,tJ,oF,b T M,b S G,rT,e O T,m4,c E E,c E G,b I B,f Q Q,zM,c O S,tD,c E R,f E O,b M T,f A O,nD,xO,d R A]),
([B1,N D J K,D9,D2,E8,N F M Q],[a0,a1,a9,a4,a3,a6,a2,d3,fL,qI,w3,c F G,f7,tG,bB,d M M,c G B,gF,e S J,bG,tL,e K B,e S D,b I B,b L Q,v6]),([A2,X6,D2,D1,N D J K,N F G M,E8,V3,N E G O,Q4,N E G L],[a0,a1,a8,a4,a3,a7,a5,a6,a2,d3,c E L,qK,fL,i7,b A K,x3,b A B,y2,b A J,d A S,oF,b S G,b S I,f K G,e S F,b F Q,vO,m7,c E O,iR,e I G,d1,f K T,b G T,v6,c O S,b S K,f E M]),
([Y9,A8,D2,D1,B4,B7],[a0,a1,a8,a4,a3,b0,a7,a5,a2,d3,a G D,d J M,x3,uA,d J E,c L J,g3,t8,f7,iO,b E F,b A J,b E S,gT,uI,d I I,e O I,zO,tJ,e Q O,f I G,b K S,c E S,b K I,eR,o8,fQ,c T B,g F Q,iF,c E E,e G R,e O T,g F R,fK,b L M,tD,bQ,b M S,vO,f K G]),([E8,I8,A1,D9,W3,R1,O9,B7],[a1,a8,a9,a3,b0,a7,a5,a2,d3,f A M,zO,vT,e O J,d J E,e O I,f7,gF,uM,t8,iO,b A J,a K R,tJ,jQ,a Q G,b Q A,c E M,a R L,c E S,z8,d A K,d M M,vO,fT,c E E,f K G,f K F,b M S,c G T,d S L,e G R,lD,f L B,f Q B,qA,g1])
]
private def rsA7 : List (List Lit × List Cid) := [
([O1,N I M R,W3,L2,G5,P D E I,N D K Q,K4],[a0,d3,e L A,f M K,lE,y7,gF]),([N F G M,G5,L2,E1,Y2,U8,P J R S,I0,Q4],[a0,a8,a4,a3,a7,a5,a6,a2,d3,a Q I,b K S,b Q A,c D F,c E L,fK,b L Q,b F Q,a I O,a O L,m3,f F Q,c F G,c6,f7,c E S,eR,rI,z8,x3,g3,e7,a I M,a I B,rB,g D O,a B L,lD,mG,tD,d G L,a L I,c T F,f M L,bI,jM,iG,a L J,g G A,b M B,c G B,sG,f Q B,fT,a I G,e K I,g1,e T A,f A L,b O A,c I O,gF,f O F,f L A]),
([K4,O3,N A K M,I8,N F G O,N G I R,A1,A6],[a0,a8,a3,a5,d3,lF,c E S,f7,dT,f Q B,b O A,b Q B,g1,z8,fT]),([P J K S,N F G O,K2,U8,A1,A7,O6],[a8,a5,lD,c R E,z8,sB,u7]),
([N E I L,N A K M,J4,I8,N G I R,A1,A6,R8,U8,A7,K0,B7],[a0,a1,a8,a5,gG,e Q J,b R B,uA,a E D,g G E,f M K,g G D,c J A]),([K4,N E J L,B7,N A K M,I8,O3,N G I R,A1,A6,G5],[g G D,f O S,e Q T]),
([A6,N G I R,D1,A7,I8,B7,K8,B3,A8,I0],[a0,a8,a4,a3,a7,a5,a6,a2,d3,bA,fK,gQ,x3,d J B,c6,o7,g3,f7,a I D,d G I,e7,b A Q,d G L,bT,hG,c8,c I S,y7,d A K,d I Q,g G F,e I B,cS,g D O,rK,n2,y4,g G G,c S I,oM,qO,d1,u7,iQ,e T L]),([P J K S,N F G O,B7,L5,B3,K8,A1,A7,D1],[a0,a1,a8,a3,b0,a7,a5,a6,a2,bA,c S I,oM,b R B,gQ,z5,aF,uA,a I D,e7,c J M,lD,g G E,hG,b E M,z8,a E D,u7,rK,gG,qO,n2,d F S,c K A]),
([N B F G,O0,D1,W3,B3,P E I M,K4,B7,L5,N F G O,K8],[a0,a3,a6,a2,d3,e T D,u7,e D L,rK,gQ,o7,f7,a A T,n2,e7,y4,hG,sG,d I R,f Q B,d S D,e T A,gG,m1,cS,qO]),([K8,B3,I0,A8,D1,B7,Y2],[a0,a8,a4,a3,a7,a5,a6,a2,d3,aA,fK,b L M,b L Q,gQ,x3,a I O,d G R,d G S,c6,o7,g3,f7,e7,a I M,f L Q,c M J,c8,tD,g F S,a T L,oQ,g F T,c O E,bA,a I D,d G I,d G L,g G B,bT,d I E,aG,g G I,gF,c L B,bG,b A A,e T L,g G J,f M L,jM,lE,f A L,g G K,rI,z8,a E A,xQ,e L A,c J A,sG,f Q B,fT,e K I]),
([K4,P E I M,U8,S9,K2,E7,A1,D1,N F I O,R1,P F L O,A6,D5],[a0,a8,a3,a7,a5,a2,d3,f Q A,c F D,lF,d A K,c6,f7,e R E,b Q K,a I I,m1,a I G,fT,z8,t2,sB,qO,d O T,d S D,a B L,b O O,c T F,l8]),([B3,I0,B7,D1,A8,Y2],[a0,a8,a4,a3,a7,a5,a2,d3,g G L,aA,fK,b L K,b L M,b L Q,x3,a I O,uA,d G R,c6,uE,o7,g3,f7,a I M,f L Q,tD,g F S,a T M,g F T,bA,a I D,d G I,d G L,bT,n2,z6,c I S,uF,rB,e7,f L T,j3,vO,m7,iR,g0,g G M,lD,c S I,oM,z8,b E T,d1,t2,c O D,c J A,d G A,d I F,qO,b Q J]),
([N B F G,O1,D9,P B F I,Y8,Y7,N D K L,D1,M1,B7,N F G O,Q4],[a0,a1,a8,a3,a5,a2,d3,u7,b Q A,l5,uA,c6,f7,e Q B,d Q E,sB,d R I,d R B,d R F,qO,c T F,b O M,e L A]),([I0,A8,B7,D1,Y2],[a0,a8,a9,a4,a3,a5,a6,a2,d3,g G O,aA,fK,b L M,b L Q,a I O,c6,g3,f7,qI,uB,w3,c F G,a I M,tG,c G A,f G E,d A G,d I O,m8,f O Q,bB,tD,g F S,d M M,sI,f R S,qQ,b L T,c G B,g F T,gF,c L B,d G L,a I D,oM,b A A,iS,jM,e T L,f A I,f A L,g G Q,rI,z8,a E A,oL,xQ,e K E,e K T,f O T,tS]),
([Y7,P D E I,A2,A8],[a9,a6,d A T,xR,w3,d F G]),([B1,P D F O,M4,N E I L,K4,B7,D5,P M O T,D9],[a0,a9,a4,d3,c D L,d M M,f R S,gF,iS,f A I,rT,a G J])
]
private def rsA8 : List (List Lit × List Cid) := [
([N E F O,P D F O],[a4,rT,a G J]),([P E I M,P D E I,A2,J4],[a3,a7,d3,h4,d B D,e B O,f7,c I R,c J A,x3,sJ]),
([P D E I,K4,A2,N G I R,B7,J4,O9,A8,D2],[a0,a8,a4,a3,a7,a5,a2,d3,a D I,g I B,g G S,c D J,a G B,c6,g3,f7,v6,y2,c D M,c D O,uO,b G T,b I B,d A S,c E S,g I A,g G T,o7,oQ,c O E,f M L,lE,gF,d F K,d I Q,lF,e D B,b I F,dT,d D S,b S I,e R S,t3,g G A,tQ,c B S,a G E,e7,g0,vO]),([N E I L,V4,D1,D2,S9,A2,K4,D5,O9],[a0,a3,a7,a2,d3,a G T,b J E,zR,e7,f L T,vO,iR,d A K,lF,f Q A,m1,nE,e R E,e S K,a G E,e0,b G T]),
([A6,K4,J4,Q0,A2,D1,S9,Y7,V4,D5],[a0,a9,a7,a6,a2,d3,b G F,f Q A,c L O,lF,d M M,d F K,b G Q,f M J,nE,w3,i1,tL,e S K,o7,lG,xS,bA,c8,f Q B,d B R,y7,c J A,f D O]),([O3,W3,O0,A2,D1,K4],[a3,a7,d3,b G B,f7,b G D,f Q B,x3,e T A,sJ,i1]),
([B3,K8,B7,A2,D1,K4,P F O R,D2,Y7,O9],[a0,a3,a7,a5,a2,d3,d A T,b A M,oQ,bG,gQ,c6,o7,f7,c M J,c O E,aS,b F G,d B K,f M L,m6,t8,a L R,v8,hM,e0,e A K,bT,v2,b I B,d D R,e M B,g I A,g I G,c J A,y4,dI,b K R,d O E,xT,e E O,d Q K,c S B]),([K4,A2,D2,D1,B7,A8,O9],[a0,a8,a9,a3,a7,a5,a6,a2,d3,b A M,x3,a K B,sK,c6,g3,f7,c M J,y2,q4,b E K,jM,d B K,d B J,a L R,f B O,y1,hM,a M S,qQ,rB,bT,iG,c I S,c I T,g I D,x7,tL,g I E,a K S,g I F,gF,iR,f B Q,g I I,qI,w3,c F G,d F G,f O Q,f R S,bB,iK,iS,c G B,e Q B,e S J,q5,b K S,e0,f O T,xT,b I B,d O E,tS,d Q K,gI,c S B,e E M]),
([A8,Y2,B7,D1],[a0,a1,a8,a9,a3,b0,a7,a5,a2,d3,g G R,x3,a I O,a K B,m4,d G Q,d G R,g3,t8,f7,b E F,a I M,y2,q4,b A J,gT,g F S,d A S,d B J,f8,y1,yA,d I B,qQ,e O I,zO,tJ,e Q O,b S G,b K S,c E S,e S F,eR,o8,c E O,bB,c E F,e O T,oF,g F R,f K G,c T D,m7,d1]),([A2,P J K S,A6,D2,Q0,P F M O,B7,F6,D1],[a0,a1,a8,a4,a3,a5,a2,yA,qK,fL,dJ,a K B,sK,e O I,zO,b A B,y2,q4,d A S,b D I,b S E,e Q O,e Q S,e S E,c E S,cG,c E I,o8,a G F,f R F,b S I,b I A,f K T,v6,c O S,b S K,f E M]),
([P J K S,B1,B7,F6,U6,Q0,A6,D1,P F M O,D2],[a0,a1,a8,a4,a3,a5,a6,a2,d3,g I L,b R B,dJ,uA,sK,uB,c6,uE,b G Q,fK,b L O,q4,aS,b D I,e Q S,bA,c S I,oM,a I D,d G K,d G L,b E T,f R F,lD,e R L,tS,z8,b I L,b O S,sB,qO,e T J,c R E,dM,a E D,d F T,b O K]),([N L O Q,P D E I,A1,U8,Y6,P E F M,F6,B7,N E K O,F0,J5],[a0,a8,a3,a5,a2,d3,eA,l9,zJ,c6,e R K,c I K,rB,b O S,eB,z8,l8,a E A,xQ]),
([P D E I,U8,P B F I,N F G M,A1,P F M O,P E F M,A6,K4,F6,B7,N E K O,F0],[a0,a1,a8,a3,a5,a6,a2,d3,c F D,lF,c L D,uA,zJ,c6,f7,rB,bI,g I O,e7,c8,e Q K,d A I,f O S,x8,wI,a I F,oL,z8,b I L,sB,d O T,d R F,a B L,b O O,c T F,l8]),([I0,P F M O,D1,A6,K4,B7,P B F I,F6,F0,U6],[a0,a1,a9,a4,a3,a5,a6,a2,d3,lF,c L D,fK,b L O,f Q L,c6,f7,gT,l0,e Q S,bA,a I D,d G K,d G L,zJ,e R L,a S R,g I Q,dT,b L R,rI,b I L,b O S,b Q B,qO,e R K,gQ,f A E,c8,d A I,f O S,d R I,e Q T]),
([G5,P E F M,P F M O,A2,D1,A6,K4],[a0,a1,f O S,c L D,wI,lI,iK]),([N L O Q,P B J K,S9,B5,P D F M,Y6,F6,B7,N E K O,F0,J5],[a0,a8,a3,a5,a2,d3,eA,l9,cR,c6,e R K,c I K,b K Q,hO,d O E,d O S,e E Q,a B E,c S B])
]
private def rsA9 : List (List Lit × List Cid) := [
([A7,P F M O,A2,D1,A6,K4,F6,B7,F0,D2],[a0,a9,a4,a3,a5,a6,a2,bA,e0,e A O,lF,f Q L,b I A,d B O,zJ,rB,bI,g I T,e7,c8,g I S,a G F,cG]),([Y2,D1,B7],[a0,a8,a3,a5,a6,a2,d3,g I K,a K B,m4,d G Q,d G S,b G D,c I F,rL,vT,c M T,v7,y2,q4,c M J,gJ,d I A,b D I,iF,gS,uB,oG,lJ,lF,g I R,d A S,d B K,g J A,f B O,e Q O,dT,c E S,b S I,o8]),
([A6,K4,D1,B7,A7,K8,J4],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g J B,bA,lF,c L D,gQ,uA,c6,a F R,e7,aS,m5,c8,d G K,f J E,d A I,lI,f O S,dT,b T R,e Q T,d R I,iK,a B F,a D G,iJ,e R L,rL,g3,g G I,c I S,w3,d M M]),([K4,F6,B7,D1],[a0,a1,a8,a3,a7,a5,a6,a2,d3,g J B,c L D,uA,fO,sK,c6,f7,b T L,q4,jM,a O J,zO,b D J,a R T,bA,d G L,a M O,iG,e R K,yB,gQ,g J D,a S T,c L B,gJ,b T S,a T S,b G D,f K S,e T L,b T O,uG,fR,a B F,a D D,d Q K,c R S,bE,iK,i1,e Q B,aI,f O Q,f Q B,w3,y4,o7]),
([F6,D1,B7],[a0,a1,a8,a9,a4,a3,a5,a6,a2,d3,g J B,g J E,uA,sK,c6,uE,f7,a F R,b T L,q4,zO,b D J,bA,c S I,yA,oM,d G L,a B F,a D G,b E T,a M O,iG,iJ,uG,b J J,e R K,e R L,e T L,d K D,rL,b A A,c L A,a S S,c L B,nF,g G I,w3]),([P J K S,D1,B7],[a8,a3,b0,a7,a5,a2,g J B,g J F,z5,uA,sK,q4,b D I,b D G,f K E,c M T,iO,b T O,tJ,bA,c S I,d G I,a B F,n2,mJ]),
([A7,D1,B7],[a0,a8,a3,a7,a5,a2,d3,bA,g J B,g J F,lK,aF,uA,fO,sK,c6,f7,c L F,q4,d G L,jM,b D I,h0,iG,bT,n2,yB,gS,mJ,b M D,b T M,iF,a B F,a D D,f K R,c M T,d Q K,iR,g3,bE,lF,c I S,i1,dT,f Q A,b T R,e R B]),([D1,B7],[a3,b0,a2,d3,g J B,lK,g J I,f7,e O J,e R T,f L D,b T S]),
([E6,N B E I,N A K M,X7,P E J M,A4],[a0,a1,hE,l5,j6,hA]),([N B K Q,S9,Y6,A4,W4,L5,B4,N J M O,N A K M,X7,P E J M,P E I O],[a0,a1,a8,a4,a3,a6,a2,d3,fA,g6,t7,wJ,i7,c6,f7,g J K,a K O,n9,d K Q,h5,j3,a E J,aJ,aK,oR,e A G,b I D,rF,d Q L,b O F,e J R]),
([J4,E7,X7,G9,O9,J2,A6,K4,D9],[a0,a8,a4,a3,a7,a5,a6,a2,d3,b S T,z6,c B G,c I S,uK,dQ,lF,c S R,i7,c6,f7,a L E,rB,d A K,d F K,iT,f Q A,hF,j7,b M D,wK,tK,nE,a I Q,d K Q,g J L,a F B,c S B,a F D,d R K,a B B,fM,t2,n9,e B F,j3,d E T]),([E7,X7,A8,D0,A6,B7,G9,K4],[a0,a8,b0,a7,a5,a2,d3,qB,d K A,a K D,d J B,wE,g3,t8,a T I,c M J,a T J,b D M,g J M,a R S,bT,f F L,x5,h9,iT,d Q S,e A M,c B K,jJ,t2,d K K,lL,yD,gK,b M Q]),
([X7,A2,A8,A6,A9,B7,G9,K4],[a0,a1,a8,a3,b0,a7,a5,a6,a2,d3,qB,a O T,d K A,a K D,x3,d J B,sK,c6,g3,t8,f7,u5,q4,b E K,a K O,yE,d K Q,f I R,w3,d J J,g J O,n2,mK,hM,x5,h9,iT,a M R,d Q S,a E G,c B K,c I S,jJ,a T G,d K K,fB,a J K,yD,c A S,b J R,b M Q,d O K,gK,c R J,lL,e E I,d R J]),([A2,A8,K4,A6,A9,B7,G9],[a0,a1,a8,a3,a7,a5,a6,a2,d3,qB,g J Q,c B R,c F D,x3,d J B,c6,g3,t8,f7,m3,b J K,a Q L,f L I,b E K,mJ,f9,a R I,n2,f F J,mK,b J M,hM,x5,h9,iT,a J G,a M R,e A L,c B T,tG,jJ,d B S,v2,a J D,d I K,w7,zQ,e K O,e A T,b Q M,b I O,a F A,lL]),
([A8,N G I R,K4,B7,A9,A6],[a0,a1,a8,a3,a7,a5,a6,a2,d3,qB,c B R,c F D,lF,x3,fO,e O G,c6,g3,f7,u5,m3,hF,b E K,b B S,a L A,d7,d K R,b T Q,f K O,d K A,g J R,w3,a D D,a D J,t9,sL,d J J,b M D,b M I,b O E,b Q I,b I T,e F I,a F E,n2,a J D,iS,hM,d G I,iT,b Q S,a M R,b Q T,f K B,a F G,e K O,d Q J,c S O]),([R9,A9],[a0,a1,a4,a3,a5,a6,a2,d3,qK,b G D,vT,c M T,c6,a Q M,gJ,aS,a R I,b E R,w6,gT,d K O,iF,f G O,gS])
]
private def rsA10 : List (List Lit × List Cid) := [
([M0,E7,D0,A8,B7,K4],[a0,a3,a5,a6,a2,d3,b J K,dG,g3,e7,b1,b F Q,a O L,iR,g J O]),([E7,A9,B7,K4],[a0,a1,a8,a3,a5,a2,d3,uQ,qB,c F D,a O K,c6,f7,u5,m3,g K A,jM,mJ,b T M,fM,oR,aJ,iG,yB,f K R,g J S,iR]),
([B0,A9,P E S T,D3,B7,O9],[a0,a1,a8,a3,a7,a5,a6,a2,d3,uQ,a Q A,d J T,n2,qB,b R D,dQ,zO,d J B,d J E,c L B,iR,gJ,f7,x3,t8,a O T,c O E,x5,h9,m3,f L O,f L T,f D I,d L Q,mK,oR,a E G,f F J,m5,oI,hG,dG,c L T,e A I,hI,d O L,a E R,d Q E,t9,a I T,hA,c R J,u7,b I R,a J G,v2,e E F,o2,zQ,f J O,e B A,e O B]),([A9,K4,B7],[a0,a8,a3,b0,a7,a5,a6,a2,d3,uQ,qB,g K B,c L O,fO,d J B,wE,c6,uE,f7,x3,g3,a O J,a Q A,n2,c M J,b E K,b E L,d K A,d L Q,b D M,hM,a M L,c L T,a M R,a O D,d J Q,g K D,iT,g J R,g J S,b Q T,c B T,a D D,sL,f K A,a F F,b M I,yF,a J D,bJ,e K O,c S O]),
([A6,A2,S9,F6,J2,K0,K4,D5],[a0,a1,a8,a9,a3,a7,a5,a6,a2,d3,c B R,c F D,lF,qK,d M M,d A K,d F K,iT,m3,dG,c8,f7,w3,e1,f O S,o7,b T D,y4,zT,e D G,hA,v2,rF,d R T,b O D,b O F,x9,e J Q,d8,f E D]),([D2,L5,P M O T,G1,K4,A2,B7,N F L O],[a0,a8,a3,a5,a6,a2,d3,qB,iM,b A A,f7,m3,jM,v2,fR,e T L,f J B,f J J,yG,iS,a R B,e G I,f R S,a R M,w3,o7]),
([B3,O6,J2,K4,X7,E6,F6,Y7,N B K M],[a0,a3,a7,a2,d3,b T A,dL,o7,f7,jA,hE,y4,c L F,f Q B,sG,b T G,j6]),([O6,A8,B7,K4],[a0,a1,a8,a9,a3,a7,a5,a6,a2,d3,qB,fD,c B R,c F D,x3,a K B,c6,g3,f7,cT,u5,m3,hF,b E F,y2,jM,a D O,a E G,b T L,tL,a E F,h9,d E T,a K E,a K T,bT,a M O,iG,e T J,f A D,z6,c I S,c I T,e R K,yB,b T O,rB,gQ,a S T,e T S,e7,a T R,zR,dG,g K F,c K J,c L B,iS,g K G,f J B,uG,o1,a B E,bE,c S B,mI,g K I,w3,c F G,g E S,bB,hE,c G B,u0]),
([A8,K4,B7],[a0,a8,a3,a7,a5,a6,a2,d3,qB,fD,g K J,c F D,x3,g3,f7,m3,b T L,a O J,a R T,z6,b Q R,c I S,c I T,qQ,rB,sL,a T K,gQ,e7,m5,dG,g K F,hI,hA,c L B,fR,g K G,f J B,d L Q,iS,y4,f R S,o7,w3]),([D2,F0,A6,G8,V2,P B F I,Q0,B7,U6],[a0,a1,a8,a9,a3,a5,a6,a2,d3,qB,l5,a R J,f Q L,sK,c6,m3,t9,b M K,gT,f L J,q4,l0,v2,b M E,e R L,f F R,f G A,y5,a M O,aL,f E F,e7,a J G,f F G,d Q Q,l4,vO,zQ,o2,b I Q,hQ,e D J,e O D,e O E,l9,f J R,c K R]),
([K4,B7],[a0,a1,a8,a3,a5,a6,a2,d3,qB,fD,g K K,c B R,c F D,c L D,sK,c6,f7,u5,m3,b G D,c J Q,rL,v7,hF,q4,aS,b T L,gJ,b D I,lF,iF,nE,qI,uB,v5,rD,oG,qJ,f9,lM,hA,a E G,a E F,d E S,d E T,zJ,e R K,e R L,rB,gQ,iJ,f A E,o1,c8,a B E,d A I,f O S,c S B,b T D,g6,d R G,hE]),([B8,A6,Y7,L3,E6,N K S T,G4,J9,N O R T,L8,P L Q S],[a0,a1,a9,a3,a6,a2,c G J,d M M,wL,tG,c K M,aS,g3,b E R,v7,gT,f R F,y5,tS,iJ,gL,hE]),
([B3,F6,G4,N K S T,N I J S,L3,E6,L8,Y7],[a0,a3,a7,a2,d3,a L G,c6,o7,f7,aS,y4,b E R,d K T,b E E,sJ,d1,dL,iQ,hE,f I D,uG]),([F6,O9,L8,L3,E6,N K S T,G4,J9,N I J S,V4],[a0,a1,a9,a3,a6,a2,d3,b T L,c G I,wL,c G O,f I E,aS,b E T,bK,dM,f G G,gQ,e7,zR,c8,g K Q,f R E,w3,sI,hR,c G A,gJ,f M B]),
([A4,E6,B7],[a0,a1,a8,a3,b0,a7,a5,a2,d3,qB,g K M,t7,l5,m4,sM,c6,c L J,uE,f7,u5,z5,hF,f9,hA,b E S,d D L,a E G,c R E,jA,n7,d E I,d E T,c G K,c G L,f F L,b E T,h0,b E M,c J F,m9,g K R,n2,f K K,uQ,mJ,b T M,c O D,g3,hE,f K L,tL,m7,d E F,d1,c G B]),([A9,A1,G8,D3,B7],[a0,a1,a3,a7,a6,a2,d3,uQ,d J S,n2,qB,fD,l5,c6,uE,f7,x3,t8,wM,f A G,d L Q,mK,c O B,d I J,e O A,f F G,b E T,o2,hS,t9,e7,hG])
]
private def rsA11 : List (List Lit × List Cid) := [
([N K S T,L6,G0,P D F L,F6,P M O T],[a0,a9,a3,a7,a6,a2,d3,sI,f7,w3,c J Q,o7,x3,y4,d L Q,d1,e G I,iQ,f I K]),([A8,N G Q R,P J K S,F6,D2,E6,J2,V3],[a0,a1,a8,a9,a3,a7,a5,a6,a2,d3,oA,u5,t7,m3,iO,g3,uR,v2,b M D,fR,a T K,a L T,a O J,gQ,a R T,e7,b Q R,c I S,c I T,m5,oI,sL,hI,a B T,d8,iM,g L A,wO,cE,rF,f I F,b O D,a T S,c L B,iT,d M M,x9,w3]),
([E6,B7],[a0,a1,a8,a3,b0,a5,a6,a2,d3,qB,g K M,g K S,t7,sK,f7,m3,z5,f9,q4,v2,b M D,gM,b D I,g K T,d K D,eD,b G D,c J Q,rL,v7,gJ,iF,qI,uB,oG,qJ,lM]),([N K S T,B7],[a0,a8,a3,a7,a5,a6,a2,g L D,a K B,sK,uE,rD,dG,q4,b E T,o7,e7,b D I,b D J,c O D,m7,hS,iF,b E E,c M T,d1,wM,g3,bT,b1,c J A,d K F]),
([B7],[a0,a1,a8,a3,b0,a7,a5,a6,a2,qB,g K M,g L D,g L E,a K D,sK,u5,a J B,b M I,rD,dG,yI,q4,wO,n7,e7,c A L,b D I,gQ,d Q B,b D G,iF,f G G,f F L,c M T,a I Q,g3,b I D,c B G,e A G]),([J4,B5,A9,J2,U4,K4,A6,D9],[a0,a8,a4,a3,a7,a6,a2,u8,z6,c B G,c I S,i7,c6,hB,rB,d A K,iT,f Q A,f1,j3,tK,v4,c S L,j6,e2,e A G,b I D]),
([B4,F7,Y3,B5,I6,L5,N B K M],[a0,a1,a8,a4,a3,a6,a2,u8,e G J,nG,l5,fK,wJ,i7,c6,hB,b I D,aS,d B Q,o3,c S K,jB,e R M,q4]),([D5,L5,A6,R5,J8,P G L R,D9,Y3,B5,I6,A4,J2],[a0,a1,a4,a3,a7,a5,a6,a2,d3,u8,fL,b A T,d A K,d F K,d M F,d M I,a O O,i7,c6,f7,jO,q9,b R R,f F L,a O M,oE,q4,d K Q,mI,e D E,yI,b J K,v4,lF,f Q A,tK,f G K,j6,d S K,g L I,c B I,f I Q,c D B,a J Q,e D K,e B E,c R G,f4,jB,f D T,c A O]),
([L5,J8,A8,P G L R,A6,R5,Y3,B5,I6,A4,J2],[a0,a4,a3,a5,a6,a2,d3,u8,a O O,uS,i7,c6,f7,jO,a O M,g L J,a K M,c B T,f K B,e B E,vR,d E T]),([B5,J2,P G L R,N L O Q,R5,A4,A8,U4,X1],[a0,a1,a4,a3,a7,a6,a2,d3,u8,b F F,b I E,u5,fL,b F Q,gQ,cR,x3,i7,c6,g3,t8,jO,b F I,a L E,iR,oE,b E K,b A F,a T M,wK,mK,yI,g L G,g L K,hM,x5,h9,iT,a M R,a E B,b R E,c B T,jJ,f K B,v4,d K K,c R J,e B K,e E I,lL,a E S,b I O]),
([X8,I6,A1,A4],[a0,a1,a4,a7,a5,a6,u8,d Q L,qK,l5,i7,f F K,jO,a Q M,b A B,f6,hT,a O J,a R I,c A B,uQ,w6,d Q T,d K M,d O D,e G O,b M Q]),([I5,A1,K9,F7,A6,P G L R,U4,A8],[a0,a1,a4,a3,a7,a6,a2,u8,fL,l5,f A G,i7,g3,jO,oE,a K M,e Q I,j3,a O J,vR,wQ,rB,f K B,q4,d A K,jB,d S O,e J A,d O D,b M Q]),
([A1,A4,Y6,K9,A6,P G L R,U4,A8,R0],[a0,a1,a4,a3,a7,a6,a2,d3,nI,a Q K,t7,d M D,i7,c6,g3,f7,g L O,nJ,e3,aJ,d K Q,oR,d Q L,g L M,rF,z6,b O F,rB,e J R]),([M0,N L O Q,A8,R5],[a0,a1,a4,a3,a7,a6,a2,d3,u8,b F F,fL,sO,b F Q,gQ,a J B,b M I,i7,i3,c6,g3,t8,hB,n1,jO,b F I,iR,a J A,oE,tL,b1,a T M,a K K,e3,mK,yI,iS,lF,c K J,n9,g L Q,g L L,bA,d Q K,c S L,bE,vR,i1,f K B,e R D,f Q A]),
([A4,A6,A8,E6,K9],[a0,a1,a4,a7,a6,a2,u8,mI,l5,i7,t8,hB,bE,d F K,oJ,hA,e3,jJ,d Q K,u9,cQ]),([G6,K4,K9,A8,P D F M,A1,U8,P E J M],[a0,a4,a3,a7,a5,a6,a2,d3,u8,g2,c6,g3,f7,hB,n1,b A F,c I S,dK,jJ,f F L,f A F,a M S,aJ,f E G,a M R,zQ,l4,c R J,e K O,w7,e E J,b Q M,e A T,a E T,b I O,lL])
]
private def rsA12 : List (List Lit × List Cid) := [
([N L O Q,R5,A8],[a0,a1,a4,a3,a7,a6,a2,d3,u8,b F F,g L R,t7,b F Q,gQ,i7,g3,t8,a F T,n1,jO,b F I,f9,iR,a F S,f G F,a T M,a J F,e G Q,e3,g L S,mK,v2,d I J,e0,lF,cQ,g L T,d A K,iT,d R T,lA,e G G,a B J,d8,f E B,e I R,e I S,f J F,b J T]),([A6,D5,K0,A1,V9,K9,R5],[a0,a8,a4,a3,a7,a5,a6,a2,d3,u8,d A K,iT,d M F,d M I,qI,m5,i7,dG,c8,f7,n1,rS,f F O,o7,v3,e3,e G G,d R T,b O D,y7,e0,d8,c Q D,o9,cQ,i8,nK,lF,c L T,yJ,f E D,e J Q]),
([O3,P F L Q,P D F L,R5,K9,E6,A1],[a4,a3,a7,d3,u8,b G B,f7,n1,b G D,x3,sG,d L Q,d R T,e G G,e J M,d8,f E D]),([D5,K9,M3,A1,R5,K0,V9],[a0,a1,a8,a4,a3,a7,a5,a6,a2,d3,u8,g M B,oA,t7,fL,l5,c L D,b G D,qI,m5,oI,hG,i7,dG,lO,f G B,c6,f7,n1,jO,jS,c L B,t8,o7,hI,a B T,f9,f6,f Q S,a Q O,f F O,v6,b A A,f J B,e G Q,e3,iM,b2,zR,f G T,f I F,e0,b A L,cI,cE,cQ,c M J,b F M,f J T,iS,c O E,g M D,o4,c K J,c L T,y8,a M G,a M F,c Q F,e M R,d R L,e B B,c T F,c R A,e L K,f J M,e O F,f D R,e A T,d8,zQ,e G G,x5]),
([K9,M3,D9,A1,R5,K0],[a6,a Q Q,dG,c8,f G D,a J F,a J E,g M E,b F J,b F K]),([I9,R8,R5,J4,L2],[a0,a1,a4,a7,a6,a2,u8,c J A,y4,fL,i7,jO,f M K,uQ,oE,t8,yI,mK]),
([P J K S,N G Q R,A8,D2,J2,R5],[a0,a1,a4,b0,a7,a6,a2,u8,t7,d M B,b M I,t8,jO,f9,eD,d I J,mK]),([A6,A1,R5,A8],[a0,a1,a8,a9,a4,a3,a7,a6,a2,d3,u8,g M A,qK,t7,fL,l5,g3,t8,f7,hB,n1,jO,b R J,jS,e7,a Q M,dK,v6,a O J,m5,dG,c8,f F T,zR,tL,c B F,v3,f6,tD,b M S,g M F,a O M,tG,d A K,iT,d M M,d R T,w3,c G Q,v8,o7,e0,y7,g M G,d K T,f I D,b A A,b R A,a T T,a F I,g M I,lF,f O S,g K F,b T D,w8,zT,f4,rF,f E D,b O F,e J Q]),
([A1,R5,A8],[a0,a1,a8,a4,a3,a6,a2,d3,u8,g M A,g M J,oA,g3,b F B,jO,jS,e7,c L B,b F D,a O J,oI,f F T,b A A,f J B,c B F,a B T,f I F,tD,d A B,cE,b M S,iS,g M F,c G A,f J D,f R S,f M L,w3,c O E,oQ]),([G1,P M O T,O9,K4,L8],[a0,a4,a6,d3,u8,jS,f J B,f J D,iS,f M L,f R S,c O E,w3,oQ]),
([L8,K4,A4,R5,G5,O6,N F I O,O9,D9],[a0,a9,a4,a3,a7,a5,a6,a2,d3,u8,b1,tG,c G A,c D J,dQ,aA,v3,f G E,f7,hB,b R J,g M L,a Q L,a O M,a S O,c L B,c J L,d A K,d F K,d M M,lF,f O S,q6,w3,c G Q,a R G,o7,e D G,b S D,y7,b T D,g M G,m1,f Q B,g I G,xS,c B B,nE,e D Q,mM,h6]),([K9,E6,A8,A4],[a0,a1,a4,a3,a7,a6,a2,d3,u8,d D G,mI,g L S,t7,l5,x3,i7,t8,f7,hB,jS,c M O,bE,c L B,f9,oJ,hA,e3,sJ,d Q K,c L T,cQ,d D O,d E O,f J O]),
([A7,A4,R5,G5,O6,N F I O,L8,D9],[d3,n7,b F B,g M M,mT]),([R5,A8],[a0,a1,a9,a4,a3,a7,a6,a2,d3,u8,g M A,g M K,fL,l5,g3,t8,b F B,a F T,hB,jO,e7,b F D,a F S,m5,dG,c8,v2,hI,hA,g M O,b S A,tG,g M Q,jQ,g E O,b A A,c L B,d M M,n8,w3,e A Q,v8,zR,mM,c R Q,c R R,g M M]),
([J9,L2,N K S T],[a4,a3,a7,a2,u8,wL,jO,jS,aS,f I F,b E R,iQ,gT,b E E,b D G,d1,mK,y4]),([L8,N K S T,D9],[a0,a1,a9,a4,a3,a7,a6,a2,u8,qR,b1,c D G,c G A,c L O,t7,fL,a F T,n1,jO,jS,sI,f9,oE,a F S,f G F,w3,gQ,o7,e7,g M S,hI,c S T,d D L,e O A,f D M,a B J,b J Q,v2,b J S,d8,o2,g L A,f F F,e2])
]
private def rsA13 : List (List Lit × List Cid) := [
([D2,K9,P J K S,R0],[a0,a1,a4,a3,a7,a6,a2,d3,u8,t7,l5,b M I,c6,f7,a F T,n1,f9,lQ,a F S,d I G,e O A,f D M,f E E,v2,c L F,d8,l4,o2,e G G,y9,h0,d L Q,f F G,v0]),([A8],[a0,a1,a4,a3,a7,a6,a2,u8,g M R,qK,fL,x3,i7,uE,g3,t8,jO,c L O,a Q M,oE,b E T,g M T,b A F,a O J,qI,e3,o7,c O D,g M S,d K F,c T J,d E B,g O A,v4,d D L,g M O,c R E,a J I,dG,a J A,e7,m7,hS,d1,c D A,c J A,c L T,d K L,w9,yD,d L J,b M Q,e B D,d O D,b I E]),
([P J K S],[a0,a1,a4,a3,a6,a2,u8,g O B,t7,fL,i7,c6,a F T,n1,b R J,b G D,rL,v7,uQ,oE,aS,a F S,b G B,f G A,b E R,y4,e7,gT,o7,vO,y5,qI,rD,f D M,qJ,f9,c S T,d D L,e O A,b J O,v2,d8,o2,e I Q,f F G,a M O]),([P E K O,A1,U1],[a0,a1,a4,a3,a6,a2,d3,u8,g O B,g O D,a M M,b R B,t7,l5,c6,c L J,f7,hB,n1,b R J,b G D,rL,v7,uQ,a M S,aS,f D J,aJ,dK,b G B,gJ,f G A,f F G,a M R,oR,y4,d L G,e7,o2,c R J,rF,o7,b A I,vO,qI,b O B,uB,oG,q4,qJ,e J F,a E R,d Q E,zQ,e E G,b I Q,e D J,e O D,e O E,l9,f J R,c K R]),
([D2],[a0,a1,a4,a3,a6,a2,d3,u8,g O B,g O D,qK,l5,a D E,b M I,c6,a F T,n1,b R J,b G D,rL,uQ,b A O,a Q M,lQ,aS,a F S,b G B,gJ,f G A,a R I,a D S,v2,y4,f M T,f O R,e7,b O G,b M R,o7,q9,y5,vO,gQ,qI,oG,q4,a K Q,qJ,e0,b M L,e4,v9,a M D,g O E,e I Q,yG,d8,jB,eE,f D T,l9,f J R,c K R]),([P G M R,N E K S],[a0,a1,a4,a3,a6,a2,d3,u8,g O B,g O D,g O F,fL,l5,i7,c6,c L J,f7,hB,jO,b R J,b G D,uQ,oE,aS,e6,jM,f J A,b G B,gJ,f J I,iS,y4,f E A,lF,e S A,c K J,o7,e R M,f J G,rD,q4,hA,t6,jB,c S A,f J Q,d Q K,yK,e I K]),
([E1],[a0,a1,a4,a3,a6,a2,d3,u8,g O B,g O D,g O F,t7,c6,jO,b R J,b G D,rL,uQ,b A O,f M L,aS,a O J,b G B,gJ,f G A,a R T,y4,f M T,f O R,e7,f O A,c J E,o7,q9,y5,b F O,rD,oG,q4,tS,f9,l9,f M G,d D M,f R R,f Q I]),([],[a0,a4,a3,a6,a2,d3,u8,g O B,g O D,g O F,g O I,c6,c L J,f7,hB,b R J,b G D,c L O,c K R,c O E,aS,b E S,gJ,g O G,b D O,f M E,lF,c S M,oQ,f I T,f J G,rD,e A L,j5,d E S])
]
private def rupStepsA : StepTree := .node (.node (.node (.leaf rsA0) (.node (.leaf rsA1) (.leaf rsA2))) (.node (.node (.leaf rsA3) (.leaf rsA4)) (.node (.leaf rsA5) (.leaf rsA6)))) (.node (.node (.leaf rsA7) (.node (.leaf rsA8) (.leaf rsA9))) (.node (.node (.leaf rsA10) (.leaf rsA11)) (.node (.leaf rsA12) (.leaf rsA13))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_A : checkProof initClausesA origSpecsA rupStepsA = true := rfl
private def initClausesB : List (List Lit) := [[P I J K],[P J K L],[N G I J],[N K L M],[P D E F],[P O Q R],[N F G J],[N K M O],[N F G I],[P F I L],[F8]]
private def spB0 : List OrigSpec := [
.m1F A B D E,.m2F A B D E,.m3F A B D E,.m3F A B D F,.m1T A B E F,.m1F A B E J,.m1F A B F J,.m3F A B J Q,.m1T A D E F,.m3T A D E F,.m1F A D E J,.m3F A D E J,.m2F A D F J,.m3F A D J O,.m3F A D J Q,.m1T A E F G,.m1F A E F J,.m3F A E J K,.m3F A E J O,.m3F A E J Q,.m3F A E K Q,.m2F A F G I,.m3T A F G L,.m1F A F I J,.m3F A G I K,.m3T A G I L,.m3T A G I M,.m3F A J K Q,.m1T B D E F,.m2T B D E F,.m3T B D E F,.m1F B D E G
]
private def spB1 : List OrigSpec := [
.m3F B D E G,.m1F B D E I,.m3F B D E I,.m1F B D E J,.m3F B D E J,.m3T B D E J,.m3F B D E K,.m1T B D F G,.m3T B D F G,.m1F B D F I,.m1F B D F J,.m2F B D F J,.m3T B D F L,.m1F B D G J,.m1F B D I J,.m2F B D I K,.m1T B D I L,.m3T B D I L,.m2T B D I M,.m3T B D I M,.m1F B D J Q,.m3F B D J Q,.m3T B D L M,.m2T B E F G,.m3T B E F G,.m1F B E F I,.m3F B E F I,.m1F B E I J,.m1T B E I M,.m2F B E J K,.m3F B E J K,.m3F B E J O
]
private def spB2 : List OrigSpec := [
.m3F B E J Q,.m3F B E O Q,.m2F B F G I,.m3T B F G L,.m1F B F I J,.m3T B G I L,.m3F B J K O,.m3F B J K Q,.m3F B J O Q,.m1T D E F G,.m2T D E F G,.m3T D E F G,.m1T D E F I,.m2T D E F I,.m1T D E F J,.m3T D E F J,.m2T D E F L,.m3T D E F L,.m2T D E F M,.m2T D E F O,.m3T D E F O,.m1T D E F Q,.m1F D E G I,.m3F D E G I,.m2T D E G L,.m1F D E G O,.m1F D E I J,.m3F D E I J,.m1F D E I K,.m2F D E I K,.m2T D E I L,.m3T D E I L
]
private def spB3 : List OrigSpec := [
.m1T D E I M,.m1F D E J K,.m2F D E J K,.m3F D E J K,.m2F D E J O,.m3F D E J O,.m2F D E J Q,.m3F D E J Q,.m3F D E J R,.m2T D E K L,.m3T D E L M,.m3F D E O Q,.m1F D F G I,.m1T D F G I,.m2F D F G I,.m3F D F G I,.m2F D F G J,.m3F D F G K,.m1T D F G L,.m2T D F G L,.m3T D F G L,.m1F D F I J,.m3F D F I J,.m1F D F I K,.m2F D F I K,.m3F D F I K,.m3T D F I K,.m2T D F I L,.m3T D F I L,.m3T D F I M,.m3F D F I O,.m2F D F J K
]
private def spB4 : List OrigSpec := [
.m3T D F J L,.m1T D F J M,.m3T D F J M,.m2F D F J O,.m3F D F J O,.m3T D F K L,.m3T D F K O,.m3T D F L M,.m3F D F Q R,.m3T D G I K,.m2T D G I L,.m3T D G I L,.m3T D G I M,.m3F D G K O,.m2T D G L M,.m3T D G L M,.m2T D G L O,.m3F D G L O,.m3T D G L O,.m3T D I K L,.m1T D I K M,.m2F D I K Q,.m3F D I K Q,.m2T D J K L,.m3T D J K L,.m3F D J K Q,.m3F D J Q R,.m1T E F G I,.m2F E F G I,.m3F E F G I,.m3F E F G J,.m1F E F G K
]
private def spB5 : List OrigSpec := [
.m2F E F G K,.m3T E F G L,.m1F E F G M,.m3F E F G O,.m1F E F I J,.m1F E F I K,.m2F E F I K,.m3F E F I K,.m1F E F I M,.m1F E F I O,.m3F E F I O,.m1F E F I Q,.m2F E F I Q,.m3F E F I S,.m1F E F J K,.m2F E F J K,.m3F E F J K,.m1F E F J O,.m2F E F J O,.m1F E F J Q,.m2F E F J Q,.m3F E F J Q,.m1F E F K Q,.m3F E F K Q,.m1F E F L O,.m2F E F O Q,.m2F E F Q R,.m2F E F Q S,.m1F E G I K,.m2F E G I M,.m1F E G I O,.m2F E G J O
]
private def spB6 : List OrigSpec := [
.m3F E G K O,.m2F E G K Q,.m3F E G K Q,.m3F E G L O,.m3T E G M O,.m2T E I J K,.m3T E I J K,.m1F E I J O,.m1F E I J Q,.m1T E I K L,.m1F E I K O,.m2F E I K O,.m3F E I K O,.m2F E I K Q,.m3F E I K Q,.m2F E I K R,.m1F E I L M,.m3F E I L O,.m2F E I L Q,.m3T E I M O,.m2F E I O Q,.m2T E J K L,.m3T E J K L,.m1T E J K M,.m3F E J K M,.m3T E J K M,.m1F E J K O,.m3F E J K O,.m3T E J K O,.m2F E J K Q,.m3F E J K Q,.m3F E J K R
]
private def spB7 : List OrigSpec := [
.m3F E J K S,.m3F E J L O,.m3F E J M O,.m3F E J M Q,.m2F E J O Q,.m3F E J O Q,.m3T E J O Q,.m3F E J O R,.m3F E J Q R,.m2F E J Q S,.m2F E J S T,.m3F E J S T,.m3F E K M O,.m3F E K M Q,.m2F E K O Q,.m3F E K O Q,.m3F E K O R,.m2F E K Q R,.m2T E K Q R,.m3F E K Q R,.m3T E K Q R,.m3T E O Q R,.m3F E Q R T,.m2F E Q S T,.m2F F G I K,.m3F F G I K,.m2F F G I L,.m3F F G I L,.m1F F G I M,.m2F F G I M,.m3F F G I M,.m1F F G I O
]
private def spB8 : List OrigSpec := [
.m3F F G I O,.m1F F G J L,.m3F F G J L,.m1T F G K L,.m3F F G K L,.m2F F G K O,.m1T F G L M,.m2F F G L M,.m2T F G L M,.m3F F G L M,.m3T F G L M,.m1F F G L O,.m2T F G L O,.m3F F G L O,.m3T F G L O,.m3T F G M O,.m1F F I J K,.m2T F I J K,.m3T F I J K,.m1F F I J L,.m2T F I J L,.m1F F I J M,.m1F F I J O,.m1F F I K L,.m2T F I K L,.m3F F I K L,.m1F F I K M,.m1T F I K M,.m1T F I K O,.m3T F I K O,.m3F F I K R,.m1T F I L M
]
private def spB9 : List OrigSpec := [
.m2T F I L M,.m3T F I L M,.m2T F I L O,.m2T F I L R,.m3T F I L R,.m2T F I M R,.m3T F I M R,.m2T F J K L,.m3T F J K L,.m3T F J K O,.m2F F J K Q,.m3F F J K Q,.m2F F J O Q,.m3F F J O Q,.m2T F J Q R,.m3F F J Q R,.m2F F K L M,.m3F F K M O,.m3F F K O R,.m3T F K O R,.m2T F K Q R,.m1T F L M O,.m3T F L M O,.m1T F L M R,.m3T F L M R,.m2F F M O R,.m3T F M O R,.m2T F O Q R,.m3T F O Q R,.m2T G I J K,.m1F G I J L,.m1F G I J O
]
private def spB10 : List OrigSpec := [
.m2F G I J Q,.m3F G I J Q,.m2T G I K L,.m1T G I K M,.m3T G I K M,.m2T G I K Q,.m1T G I K R,.m1T G I K S,.m1T G I L M,.m2F G I L M,.m2T G I L M,.m3F G I L M,.m3T G I L M,.m1T G I L O,.m2T G I L O,.m1T G I L R,.m2T G I L R,.m2T G I M O,.m3T G I M O,.m2T G I M R,.m3T G I M R,.m2T G I O R,.m3T G I O R,.m2T G I O S,.m3T G I O S,.m2T G I R S,.m2T G J K L,.m3T G J K L,.m2T G J K O,.m2F G K L M,.m3F G K L M,.m1T G K L O
]
private def spB11 : List OrigSpec := [
.m2F G K L O,.m3F G K L O,.m2F G K L R,.m2F G K M O,.m1T G K M Q,.m2F G K M Q,.m3T G K M Q,.m3T G K M R,.m3T G K O Q,.m2T G K O R,.m3T G K O R,.m3T G K O S,.m2T G K Q R,.m2T G K Q S,.m3T G K Q S,.m2T G K R S,.m1F G L M O,.m1T G L M O,.m2F G L M O,.m2T G L M O,.m3F G L M O,.m3T G L M O,.m2T G L M R,.m3T G L M R,.m1T G L O R,.m2T G L O R,.m3T G L O R,.m1T G L Q R,.m3F G M O R,.m3T G M O R,.m3T G O Q R,.m2T I J K L
]
private def spB12 : List OrigSpec := [
.m3T I J K L,.m1T I J K M,.m2T I J K M,.m3T I J K M,.m1T I J K O,.m2T I J K O,.m3T I J K O,.m1T I J K Q,.m2T I J K R,.m1T I J K S,.m3T I J K T,.m2T I J L M,.m2T I J L R,.m1F I J M O,.m2T I J M R,.m1T I J M T,.m3F I J O Q,.m2T I J O R,.m2T I J O S,.m2T I J Q R,.m3F I K L M,.m2F I K L O,.m1T I K L R,.m2F I K M O,.m3F I K M O,.m1T I K M Q,.m2F I K M Q,.m3F I K M Q,.m2T I K M R,.m3T I K M R,.m1F I K O Q,.m1T I K O Q
]
private def spB13 : List OrigSpec := [
.m2F I K O Q,.m2T I K O Q,.m3F I K O Q,.m3T I K O Q,.m1F I K O R,.m2T I K O R,.m3F I K O R,.m2T I K O S,.m3T I K O S,.m1F I K Q R,.m1T I K Q R,.m2F I K Q R,.m2T I K Q R,.m3F I K Q R,.m3T I K Q R,.m2F I K Q S,.m2T I K Q S,.m3F I K Q S,.m3T I K Q S,.m2F I K Q T,.m3F I K Q T,.m2F I K R S,.m2T I K R S,.m1F I L M O,.m2F I L M O,.m3F I L M O,.m2F I L M Q,.m1F I L M R,.m2F I L M R,.m3F I L M R,.m1F I L O Q,.m2F I L O Q
]
private def spB14 : List OrigSpec := [
.m1F I L O R,.m1F I L Q R,.m2F I M O Q,.m2T I M O R,.m2T I M O S,.m3T I M O S,.m1F I M Q R,.m2F I M Q R,.m3T I M Q R,.m3T I M Q T,.m2T I M R S,.m2T I O Q R,.m2F I O R S,.m3F I Q R S,.m1T J K L O,.m1T J K L Q,.m2F J K M O,.m3F J K M O,.m1T J K M Q,.m2F J K M Q,.m3T J K M Q,.m2F J K M R,.m2F J K O Q,.m3T J K O Q,.m1F J K O R,.m2F J K O R,.m3F J K O R,.m2F J K O T,.m3F J K O T,.m1F J K Q R,.m2F J K Q R,.m2T J K Q R
]
private def spB15 : List OrigSpec := [
.m3F J K Q R,.m1F J K Q S,.m2F J K Q S,.m3F J K Q S,.m2F J K Q T,.m3F J K Q T,.m2F J K R S,.m2F J K R T,.m2F J K S T,.m2F J L O Q,.m2F J M O Q,.m1F J M O R,.m2T J O Q R,.m3T J O Q R,.m2F J O Q S,.m3F J O Q S,.m2F J Q R T,.m2F J Q S T,.m3F J Q S T,.m2F K L M Q,.m2F K L O Q,.m2F K L O R,.m2F K L O S,.m2F K L Q R,.m2F K L Q S,.m2F K L R S,.m1F K M O Q,.m2F K M O Q,.m3F K M O Q,.m1F K M O R,.m2F K M O R,.m3F K M O R
]
private def spB16 : List OrigSpec := [
.m3F K M O S,.m2F K M Q R,.m2F K M Q S,.m2F K M R S,.m3F K M R S,.m1T K O Q R,.m2T K O Q R,.m3T K O Q R,.m2F K O Q S,.m3F K O Q S,.m3T K O Q S,.m2F K O R S,.m2T K O R S,.m3F K O R S,.m3T K O R S,.m2F K Q R S,.m2T K Q R S,.m3F K Q R S,.m3T K Q R S,.m2F K Q S T,.m2F L M O Q,.m1F L M O R,.m2T L M O R,.m3F L M O R,.m3T L M O R,.m2T L M O S,.m3T L M O S,.m1T L M Q R,.m3T L M Q R,.m3T L O Q R,.m2T L O R S,.m3T L O R S
]
private def spB17 : List OrigSpec := [
.m1T M O Q R,.m2T M O Q R,.m3T M O Q R,.m2F M O R S,.m2T M O R S,.m3T M O R T,.m2T M O S T,.m2F M Q R S,.m3F M Q R S,.m2T M Q S T,.m3T M Q S T,.m2T M R S T,.m3T M R S T,.m2F O Q R S,.m2T O Q R S,.m3T O Q R S,.m1T O Q R T,.m3T O Q R T,.m2T O Q S T,.m1T O R S T,.m2F O R S T,.m2T O R S T,.m3F O R S T,.m3T O R S T,.m2F Q R S T,.m2T Q R S T,.m3F Q R S T,.m3T Q R S T,.k5 A B D E F,.k5 A B D F G,.k5 A B D F L,.k5 A B D F M
]
private def spB18 : List OrigSpec := [
.k5 A B D F O,.k5 A B D G L,.k5 A B D G M,.k5 A B D G O,.k5 A B D I L,.k5 A B D J K,.k5 A B D K L,.k5 A B D L M,.k5 A B D L O,.k5 A B E F G,.k5 A B E F L,.k5 A B E F O,.k5 A B E G L,.k5 A B E G M,.k5 A B E I L,.k5 A B F G L,.k5 A B F G M,.k5 A B F G O,.k5 A B F I L,.k5 A B F J L,.k5 A B F L M,.k5 A B F L O,.k5 A B G I L,.k5 A B J K L,.k5 A D E F G,.k5 A D E F M,.k5 A D E G L,.k5 A D E G M,.k5 A D E K L,.k5 A D E L M,.k5 A D F G L,.k5 A D F G M
]
private def spB19 : List OrigSpec := [
.k5 A D F G O,.k5 A D F I L,.k5 A D F I M,.k5 A D F J L,.k5 A D F K L,.k5 A D F L M,.k5 A D F L O,.k5 A D F L R,.k5 A D G I L,.k5 A D G L O,.k5 A D G M O,.k5 A D G M R,.k5 A D G O R,.k5 A D I L O,.k5 A D I L R,.k5 A D J K L,.k5 A E F G L,.k5 A E F G O,.k5 A E F I L,.k5 A E F K L,.k5 A E G L M,.k5 A E G L R,.k5 A E G M O,.k5 A E I K L,.k5 A E J K L,.k5 A E J K M,.k5 A F G K L,.k5 A F G L M,.k5 A F G L O,.k5 A F G M O,.k5 A F G M R,.k5 A F G O R
]
private def spB20 : List OrigSpec := [
.k5 A F I K L,.k5 A F I L M,.k5 A F I M O,.k5 A F J K L,.k5 A F J O S,.k5 A F L M O,.k5 A F L M R,.k5 A F L O S,.k5 A G I K L,.k5 A G I M O,.k5 A G I M R,.k5 A G L M O,.k5 A G L M R,.k5 A G L R S,.k5 A G M O S,.k5 A I J K L,.k5 A L M R S,.k5 B D E F G,.k5 B D E F I,.k5 B D E F J,.k5 B D E F K,.k5 B D E F L,.k5 B D E F M,.k5 B D E F O,.k5 B D E G L,.k5 B D E I L,.k5 B D E I M,.k5 B D E J O,.k5 B D E J Q,.k5 B D E K L,.k5 B D E K M,.k5 B D F G L
]
private def spB21 : List OrigSpec := [
.k5 B D F G M,.k5 B D F G O,.k5 B D F G Q,.k5 B D F I L,.k5 B D F I M,.k5 B D F J L,.k5 B D F K L,.k5 B D F L M,.k5 B D F O R,.k5 B D G I L,.k5 B D G K L,.k5 B D G L M,.k5 B D G L O,.k5 B D G L R,.k5 B D G L T,.k5 B D G M O,.k5 B D G M R,.k5 B D G O R,.k5 B D I K L,.k5 B D I L M,.k5 B D I L O,.k5 B D I L R,.k5 B D I M O,.k5 B D I M R,.k5 B D J K L,.k5 B D J O S,.k5 B D L M O,.k5 B D L M R,.k5 B D L M S,.k5 B D L O R,.k5 B D M O R,.k5 B E F G L
]
private def spB22 : List OrigSpec := [
.k5 B E F G M,.k5 B E F G O,.k5 B E F I L,.k5 B E F I M,.k5 B E F K L,.k5 B E F L O,.k5 B E G L O,.k5 B E G L R,.k5 B E G M R,.k5 B E I K L,.k5 B E I L M,.k5 B E I L O,.k5 B E I L R,.k5 B E I M O,.k5 B E I M R,.k5 B E I Q R,.k5 B E J K L,.k5 B E J K M,.k5 B E M O R,.k5 B F G K L,.k5 B F G L M,.k5 B F G L O,.k5 B F G M O,.k5 B F G R S,.k5 B F I K L,.k5 B F I L M,.k5 B F I L O,.k5 B F I L R,.k5 B F I M O,.k5 B F I M R,.k5 B F I O S,.k5 B F J K L
]
private def spB23 : List OrigSpec := [
.k5 B F J Q R,.k5 B F L M O,.k5 B F L M R,.k5 B F M O R,.k5 B G I K L,.k5 B G I L M,.k5 B G J K L,.k5 B G L M O,.k5 B G L M R,.k5 B G L M S,.k5 B G L M T,.k5 B G L R S,.k5 B I J K L,.k5 B I J Q R,.k5 B L M R S,.k5 D E F G K,.k5 D E F G L,.k5 D E F G M,.k5 D E F G O,.k5 D E F I K,.k5 D E F I L,.k5 D E F I M,.k5 D E F J O,.k5 D E F K L,.k5 D E F K M,.k5 D E F L M,.k5 D E F L O,.k5 D E F L R,.k5 D E F Q R,.k5 D E G I Q,.k5 D E G K L,.k5 D E G K M
]
private def spB24 : List OrigSpec := [
.k5 D E G L M,.k5 D E G L O,.k5 D E G L R,.k5 D E G M O,.k5 D E G M R,.k5 D E I J K,.k5 D E I K L,.k5 D E I K M,.k5 D E I L M,.k5 D E I L O,.k5 D E I L R,.k5 D E I M O,.k5 D E I M R,.k5 D E I O R,.k5 D E I Q R,.k5 D E J K L,.k5 D E J K M,.k5 D E K M R,.k5 D E K O R,.k5 D E K Q R,.k5 D E K Q T,.k5 D E L M O,.k5 D E L O R,.k5 D E M O R,.k5 D E O Q R,.k5 D E Q R S,.k5 D F G K L,.k5 D F G L M,.k5 D F G L O,.k5 D F G M O,.k5 D F G M R,.k5 D F G O R
]
private def spB25 : List OrigSpec := [
.k5 D F G O S,.k5 D F G Q R,.k5 D F G Q S,.k5 D F G R S,.k5 D F I J K,.k5 D F I K L,.k5 D F I K R,.k5 D F I L M,.k5 D F I L O,.k5 D F I L Q,.k5 D F I L R,.k5 D F I M O,.k5 D F I M R,.k5 D F I M S,.k5 D F I O R,.k5 D F I O S,.k5 D F I Q R,.k5 D F I R S,.k5 D F J K L,.k5 D F J M O,.k5 D F J M R,.k5 D F J O R,.k5 D F J Q R,.k5 D F K M R,.k5 D F K O R,.k5 D F K O S,.k5 D F K Q R,.k5 D F L M O,.k5 D F L M R,.k5 D F L M S,.k5 D F L O R,.k5 D F L O S
]
private def spB26 : List OrigSpec := [
.k5 D F L Q R,.k5 D F L Q S,.k5 D F L R S,.k5 D F M O R,.k5 D F M O S,.k5 D F O Q R,.k5 D G I K L,.k5 D G I K O,.k5 D G I L M,.k5 D G I M O,.k5 D G I M Q,.k5 D G I M R,.k5 D G I O R,.k5 D G I O S,.k5 D G I Q R,.k5 D G I Q S,.k5 D G I R S,.k5 D G J K L,.k5 D G K O R,.k5 D G L M O,.k5 D G L M R,.k5 D G L M T,.k5 D G L O R,.k5 D G L O S,.k5 D G L R S,.k5 D G M O R,.k5 D G M O S,.k5 D G M Q R,.k5 D G M Q S,.k5 D G M R S,.k5 D I J K L,.k5 D I J K M
]
private def spB27 : List OrigSpec := [
.k5 D I J K O,.k5 D I K O R,.k5 D I K Q R,.k5 D I K Q S,.k5 D I K R S,.k5 D I L M R,.k5 D I M O R,.k5 D I M O S,.k5 D I M Q R,.k5 D I M R S,.k5 D J L O R,.k5 D J Q R S,.k5 D L M O S,.k5 D L M Q R,.k5 D L M R S,.k5 D L O Q R,.k5 D L O S T,.k5 E F G L M,.k5 E F J K L,.k5 E F J K O,.k5 E G I K L,.k5 E G I K M,.k5 E G I Q R,.k5 E G M Q R,.k5 E I J K L,.k5 E I J K M,.k5 E I J K O,.k5 E I J Q R,.k5 E I K Q R,.k5 E I K Q S,.k5 E I O Q R,.k5 E J K L O
]
private def spB28 : List OrigSpec := [
.k5 E J K L Q,.k5 E J K L R,.k5 E J K O Q,.k5 E J K O R,.k5 E J M R S,.k5 E J O Q R,.k5 E J O Q S,.k5 E J O R T,.k5 E J Q R S,.k5 E J R S T,.k5 E K Q R S,.k5 E L M O R,.k5 E L O S T,.k5 E O R S T,.k5 F G K M R,.k5 F G K O R,.k5 F G K O S,.k5 F G K Q R,.k5 F G K R S,.k5 F G L M O,.k5 F G L M Q,.k5 F G L M R,.k5 F G L M S,.k5 F G L M T,.k5 F G L O R,.k5 F G L O S,.k5 F G L Q R,.k5 F G L Q S,.k5 F G L R S,.k5 F G M O R,.k5 F G M O S,.k5 F G M O T
]
private def spB29 : List OrigSpec := [
.k5 F G M Q R,.k5 F G M Q S,.k5 F G M R S,.k5 F G O Q R,.k5 F G O R S,.k5 F G O R T,.k5 F I J K L,.k5 F I J K M,.k5 F I J K O,.k5 F I K M R,.k5 F I K M S,.k5 F I K O R,.k5 F I K O S,.k5 F I K Q R,.k5 F I K Q S,.k5 F I K R S,.k5 F I L M O,.k5 F I L M Q,.k5 F I L M R,.k5 F I L M S,.k5 F I L M T,.k5 F I L O R,.k5 F I L O S,.k5 F I L Q R,.k5 F I L Q S,.k5 F I L R S,.k5 F I M O R,.k5 F I M O S,.k5 F I M Q R,.k5 F I M Q S,.k5 F I M R S,.k5 F I O Q R
]
private def spB30 : List OrigSpec := [
.k5 F I O R S,.k5 F J K L O,.k5 F J K L Q,.k5 F J K L R,.k5 F J K L S,.k5 F J K M R,.k5 F J K M S,.k5 F J K O Q,.k5 F J K O R,.k5 F J K R S,.k5 F J L M O,.k5 F J M Q R,.k5 F J O Q R,.k5 F J O Q T,.k5 F J O R S,.k5 F J O R T,.k5 F K M Q R,.k5 F K M R S,.k5 F K O Q R,.k5 F K O R S,.k5 F L M O Q,.k5 F L M O R,.k5 F L M O S,.k5 F L M O T,.k5 F L M Q R,.k5 F L M Q S,.k5 F L M R S,.k5 F L M R T,.k5 F L O Q R,.k5 F L O R S,.k5 F L O R T,.k5 F L O S T
]
private def spB31 : List OrigSpec := [
.k5 F L Q R S,.k5 F L R S T,.k5 F M O Q R,.k5 F M O R S,.k5 F M O R T,.k5 F M O S T,.k5 F M R S T,.k5 F O Q R S,.k5 F O R S T,.k5 G I K M Q,.k5 G I K M R,.k5 G I K O R,.k5 G I K O S,.k5 G I K Q R,.k5 G I K Q S,.k5 G I K Q T,.k5 G I K R S,.k5 G I M O R,.k5 G I M O S,.k5 G I M O T,.k5 G I M Q R,.k5 G I M Q S,.k5 G I M R S,.k5 G I O Q R,.k5 G I O R S,.k5 G I O R T,.k5 G I Q R S,.k5 G I R S T,.k5 G J K O R,.k5 G J K O S,.k5 G J K R S,.k5 G J M O R
]
private def spB32 : List OrigSpec := [
.k5 G J O Q R,.k5 G K M Q R,.k5 G K M S T,.k5 G K O Q R,.k5 G K O Q S,.k5 G K O R S,.k5 G K O S T,.k5 G K Q R S,.k5 G K Q S T,.k5 G K R S T,.k5 G L M O Q,.k5 G L M O R,.k5 G L M O S,.k5 G L M O T,.k5 G L M Q R,.k5 G L M Q S,.k5 G L M Q T,.k5 G L M R S,.k5 G L M R T,.k5 G L M S T,.k5 G L O Q R,.k5 G L O R S,.k5 G L O R T,.k5 G L O S T,.k5 G L Q S T,.k5 G L R S T,.k5 G M O Q R,.k5 G M O R S,.k5 G M O R T,.k5 G M O S T,.k5 G M Q R S,.k5 G M R S T
]
private def spB33 : List OrigSpec := [
.k5 G O Q R S,.k5 G O Q R T,.k5 G O Q S T,.k5 G O R S T,.k5 I J K L O,.k5 I J K L Q,.k5 I J K L R,.k5 I J K L S,.k5 I J K M Q,.k5 I J K M R,.k5 I J K M S,.k5 I J K O Q,.k5 I J K O R,.k5 I J K O S,.k5 I J K R S,.k5 I J M O R,.k5 I J M O S,.k5 I J M Q R,.k5 I J M R S,.k5 I J O Q R,.k5 I J O R S,.k5 I J Q R S,.k5 I J Q S T,.k5 I J R S T,.k5 I K M Q R,.k5 I K M R S,.k5 I K O Q R,.k5 I K O Q S,.k5 I K O R S,.k5 I K Q R S,.k5 I K Q S T,.k5 I K R S T
]
private def spB34 : List OrigSpec := [
.k5 I M O Q R,.k5 I M O R S,.k5 I M Q S T,.k5 I M R S T,.k5 I O Q R S,.k5 J L M R S,.k5 J M O Q R,.k5 J O Q R S,.k5 J Q R S T,.k5 K O Q R S,.k5 K O Q S T,.k5 K O R S T,.k5 K Q R S T,.k5 L M O Q R,.k5 L M O R S,.k5 L M O R T,.k5 L M O S T,.k5 L M Q R S,.k5 L M Q R T,.k5 L M Q S T,.k5 L M R S T,.k5 L O Q R S,.k5 L O Q R T,.k5 L O Q S T,.k5 L O R S T,.k5 M O Q R S,.k5 M O Q R T,.k5 M O Q S T,.k5 M O R S T,.k5 M Q R S T,.k5 O Q R S T,.k6 A B D E G J
]
private def spB35 : List OrigSpec := [
.k6 A B D E I J,.k6 A B D E I K,.k6 A B D E J K,.k6 A B D E J O,.k6 A B D E J Q,.k6 A B D E J R,.k6 A B D E J S,.k6 A B D E J T,.k6 A B D E K Q,.k6 A B D E L Q,.k6 A B D E O Q,.k6 A B D E O S,.k6 A B D E O T,.k6 A B D E Q R,.k6 A B D E Q S,.k6 A B D E Q T,.k6 A B D E R S,.k6 A B D E R T,.k6 A B D E S T,.k6 A B D F I J,.k6 A B D F I K,.k6 A B D F J O,.k6 A B D F K Q,.k6 A B D F O Q,.k6 A B D F R S,.k6 A B D G I J,.k6 A B D I J Q,.k6 A B D I J S,.k6 A B D I J T,.k6 A B D I K Q,.k6 A B D I O Q,.k6 A B D J K Q
]
private def spB36 : List OrigSpec := [
.k6 A B D J L Q,.k6 A B D J O Q,.k6 A B D J Q R,.k6 A B D J Q S,.k6 A B D J Q T,.k6 A B D J R S,.k6 A B D J R T,.k6 A B D J S T,.k6 A B D Q R S,.k6 A B D R S T,.k6 A B E F I J,.k6 A B E G I J,.k6 A B E I J S,.k6 A B E I K Q,.k6 A B E I O Q,.k6 A B E J K O,.k6 A B E J K Q,.k6 A B E J O Q,.k6 A B E J Q R,.k6 A B E J Q S,.k6 A B E J R S,.k6 A B E J R T,.k6 A B E J S T,.k6 A B E K Q T,.k6 A B E O Q S,.k6 A B E O Q T,.k6 A B E O R S,.k6 A B E O S T,.k6 A B E Q R S,.k6 A B E Q R T,.k6 A B E Q S T,.k6 A B E R S T
]
private def spB37 : List OrigSpec := [
.k6 A B F G I J,.k6 A B F J K Q,.k6 A B F J O Q,.k6 A B J K O Q,.k6 A B J K Q R,.k6 A B J K Q S,.k6 A B J K Q T,.k6 A B J K R S,.k6 A B J O Q S,.k6 A B J O Q T,.k6 A B J Q R S,.k6 A B J Q R T,.k6 A B J Q S T,.k6 A B J R S T,.k6 A B O Q S T,.k6 A B Q R S T,.k6 A D E I J O,.k6 A D E I J Q,.k6 A D E I J S,.k6 A D E I J T,.k6 A D E I K O,.k6 A D E I K Q,.k6 A D E I O Q,.k6 A D E I Q S,.k6 A D E I Q T,.k6 A D E J K Q,.k6 A D E J O Q,.k6 A D E J O R,.k6 A D E J O T,.k6 A D E J Q R,.k6 A D E J Q S,.k6 A D E J Q T
]
private def spB38 : List OrigSpec := [
.k6 A D E J R S,.k6 A D E J R T,.k6 A D E J S T,.k6 A D E K O Q,.k6 A D E O Q S,.k6 A D E O Q T,.k6 A D E O R S,.k6 A D E Q R S,.k6 A D E Q S T,.k6 A D E R S T,.k6 A D F G I J,.k6 A D F I J Q,.k6 A D F I J S,.k6 A D F I J T,.k6 A D F I O Q,.k6 A D F J K O,.k6 A D F J K Q,.k6 A D F J O Q,.k6 A D F J O T,.k6 A D F J R T,.k6 A D F K O Q,.k6 A D I K O Q,.k6 A D I K Q S,.k6 A D J K Q R,.k6 A D J K Q S,.k6 A D J K Q T,.k6 A D J O Q T,.k6 A D J O R S,.k6 A D J Q R S,.k6 A D J Q S T,.k6 A D J R S T,.k6 A D K O R S
]
private def spB39 : List OrigSpec := [
.k6 A D O R S T,.k6 A D Q R S T,.k6 A E F G I J,.k6 A E F I J O,.k6 A E F I J Q,.k6 A E F I K O,.k6 A E F I K Q,.k6 A E F J K Q,.k6 A E F J O Q,.k6 A E F Q S T,.k6 A E G I J Q,.k6 A E I K Q R,.k6 A E J K M O,.k6 A E J K O Q,.k6 A E J K Q R,.k6 A E J K Q S,.k6 A E J K Q T,.k6 A E J K R S,.k6 A E J M O Q,.k6 A E J O Q S,.k6 A E J O Q T,.k6 A E J O R S,.k6 A E J Q R S,.k6 A E J Q R T,.k6 A E J Q S T,.k6 A E J R S T,.k6 A E K M O Q,.k6 A E O Q S T,.k6 A E O R S T,.k6 A E Q R S T,.k6 A F G I J Q,.k6 A F G I J S
]
private def spB40 : List OrigSpec := [
.k6 A F G I K O,.k6 A F G I K Q,.k6 A F G I R S,.k6 A F I K S T,.k6 A F J Q S T,.k6 A F J R S T,.k6 A G I J Q S,.k6 A G I J Q T,.k6 A G I K O S,.k6 A G I K R S,.k6 A G I L M O,.k6 A G K L M O,.k6 A I J Q R S,.k6 A J K M O Q,.k6 A J K M O R,.k6 A J K O Q S,.k6 A J K O Q T,.k6 A J K Q R S,.k6 A J K Q R T,.k6 A J K Q S T,.k6 A J K R S T,.k6 A J O Q S T,.k6 A J Q R S T,.k6 B D E G I J,.k6 B D E I K O,.k6 B D E I K Q,.k6 B D E I O Q,.k6 B D E I Q T,.k6 B D E J K O,.k6 B D E J K Q,.k6 B D E J L Q,.k6 B D E J M O
]
private def spB41 : List OrigSpec := [
.k6 B D E J M R,.k6 B D E J O Q,.k6 B D E J Q R,.k6 B D E J Q S,.k6 B D E J Q T,.k6 B D E J R S,.k6 B D E J R T,.k6 B D E J S T,.k6 B D E K O Q,.k6 B D E K Q S,.k6 B D E K Q T,.k6 B D E K R S,.k6 B D E L O Q,.k6 B D E O Q S,.k6 B D E O Q T,.k6 B D E Q R S,.k6 B D E Q S T,.k6 B D E R S T,.k6 B D F G I J,.k6 B D F I J O,.k6 B D F I J Q,.k6 B D F I J R,.k6 B D F I J S,.k6 B D F I J T,.k6 B D F I K O,.k6 B D F I K Q,.k6 B D F I K T,.k6 B D F I M R,.k6 B D F I O Q,.k6 B D F I Q S,.k6 B D F I Q T,.k6 B D F J K Q
]
private def spB42 : List OrigSpec := [
.k6 B D F J O Q,.k6 B D F J Q R,.k6 B D F J Q S,.k6 B D F J R S,.k6 B D F K O Q,.k6 B D F K Q S,.k6 B D F L M O,.k6 B D G I J O,.k6 B D G I J Q,.k6 B D G I J R,.k6 B D G I K O,.k6 B D I J O Q,.k6 B D I J O S,.k6 B D I J O T,.k6 B D I J Q R,.k6 B D I J S T,.k6 B D I K O Q,.k6 B D I K O S,.k6 B D I K Q S,.k6 B D I K Q T,.k6 B D I K R S,.k6 B D J K O Q,.k6 B D J K Q R,.k6 B D J K Q S,.k6 B D J K Q T,.k6 B D J K R S,.k6 B D J M O Q,.k6 B D J R S T,.k6 B D Q R S T,.k6 B E F G I J,.k6 B E F I J O,.k6 B E F I J Q
]
private def spB43 : List OrigSpec := [
.k6 B E F I J S,.k6 B E F I K O,.k6 B E F I K Q,.k6 B E F I Q S,.k6 B E F J K Q,.k6 B E I K Q R,.k6 B E I K Q S,.k6 B E I K Q T,.k6 B E I L M Q,.k6 B E I L O Q,.k6 B E I L Q S,.k6 B E I M O Q,.k6 B E I M Q S,.k6 B E J K M O,.k6 B E J K O Q,.k6 B E J K Q R,.k6 B E J K Q S,.k6 B E J K Q T,.k6 B E J K R S,.k6 B E J M O Q,.k6 B E J O Q S,.k6 B E J O Q T,.k6 B E J Q R S,.k6 B E J Q R T,.k6 B E J Q S T,.k6 B E J R S T,.k6 B E K M O Q,.k6 B E O R S T,.k6 B E Q R S T,.k6 B G I J Q T,.k6 B I L M O Q,.k6 B J K M O Q
]
private def spB44 : List OrigSpec := [
.k6 B J K M O R,.k6 B J K O Q S,.k6 B J K O Q T,.k6 B J K O R S,.k6 B J K Q R S,.k6 B J K Q R T,.k6 B J K Q S T,.k6 B J K R S T,.k6 B J O Q S T,.k6 B J O R S T,.k6 B J Q R S T,.k6 D E I K O Q,.k6 D E I K Q R,.k6 D E I K Q S,.k6 D E I K R S,.k6 D E I L M Q,.k6 D E I L O Q,.k6 D E I M O Q,.k6 D E J K M O,.k6 D E J K O Q,.k6 D E J K Q R,.k6 D E J K Q S,.k6 D E J K Q T,.k6 D E J K R S,.k6 D E J L M Q,.k6 D E J O Q S,.k6 D E J O Q T,.k6 D E J O S T,.k6 D E J Q R S,.k6 D E J Q R T,.k6 D E J Q S T,.k6 D E K M O Q
]
private def spB45 : List OrigSpec := [
.k6 D E K O R S,.k6 D E K O S T,.k6 D E K R S T,.k6 D E O Q S T,.k6 D E O R S T,.k6 D E Q R S T,.k6 D F G I J M,.k6 D F G I J O,.k6 D F G I J Q,.k6 D F G I J R,.k6 D F G I J S,.k6 D F G I J T,.k6 D F G I K O,.k6 D F G J Q R,.k6 D F G J Q T,.k6 D F G K O Q,.k6 D F G K R S,.k6 D F G L M O,.k6 D F G O R S,.k6 D F I J M O,.k6 D F I J O Q,.k6 D F I J Q T,.k6 D F I K M O,.k6 D F I M O Q,.k6 D F J K M O,.k6 D F J K O Q,.k6 D F J K Q T,.k6 D F J Q S T,.k6 D G I J O Q,.k6 D G I J Q S,.k6 D G I K M O,.k6 D G K L M O
]
private def spB46 : List OrigSpec := [
.k6 D I L M O Q,.k6 D J K M O Q,.k6 D J K M O R,.k6 D J K O R S,.k6 D J K Q R S,.k6 D J K Q R T,.k6 D J K R S T,.k6 D J O Q S T,.k6 D J Q R S T,.k6 E F G I J M,.k6 E F G I J O,.k6 E F G I J Q,.k6 E F G I J R,.k6 E F G I J S,.k6 E F G I J T,.k6 E F G I K O,.k6 E F G I K Q,.k6 E F G I K R,.k6 E F G I K S,.k6 E F G I L M,.k6 E F G I L O,.k6 E F G I M O,.k6 E F G I M Q,.k6 E F G I M R,.k6 E F G I O Q,.k6 E F G I Q R,.k6 E F G I Q S,.k6 E F G I R S,.k6 E F G J K O,.k6 E F G J K Q,.k6 E F G J L Q,.k6 E F G J M Q
]
private def spB47 : List OrigSpec := [
.k6 E F G J Q R,.k6 E F G J Q T,.k6 E F G K M O,.k6 E F G K O Q,.k6 E F G K O T,.k6 E F G K Q R,.k6 E F G K Q S,.k6 E F G K R S,.k6 E F G L M O,.k6 E F G L M Q,.k6 E F G L M R,.k6 E F G O R S,.k6 E F I J M O,.k6 E F I J M Q,.k6 E F I J O Q,.k6 E F I J O T,.k6 E F I J Q R,.k6 E F I J Q S,.k6 E F I J Q T,.k6 E F I J S T,.k6 E F I K M O,.k6 E F I K O Q,.k6 E F I K O T,.k6 E F I K Q R,.k6 E F I K Q S,.k6 E F I K Q T,.k6 E F I K R S,.k6 E F I M O Q,.k6 E F I M O R,.k6 E F I M Q R,.k6 E F I M Q S,.k6 E F I M R S
]
private def spB48 : List OrigSpec := [
.k6 E F I O Q S,.k6 E F I O Q T,.k6 E F I O R S,.k6 E F I Q R S,.k6 E F J K M O,.k6 E F J K O Q,.k6 E F J K Q R,.k6 E F J K Q S,.k6 E F J K Q T,.k6 E F J K R S,.k6 E F J M O Q,.k6 E F J O Q S,.k6 E F J O Q T,.k6 E F J O R S,.k6 E F J Q R S,.k6 E F J Q R T,.k6 E F J Q S T,.k6 E F K M O Q,.k6 E F K O R S,.k6 E F K O S T,.k6 E F K Q R S,.k6 E F K Q S T,.k6 E F O Q S T,.k6 E F O R S T,.k6 E F Q R S T,.k6 E G I L O Q,.k6 E G K M O Q,.k6 E I K L M Q,.k6 E I K L M R,.k6 E I K M O Q,.k6 E I K O R S,.k6 E I K Q R S
]
private def spB49 : List OrigSpec := [
.k6 E I L M O Q,.k6 E I L R S T,.k6 E I O R S T,.k6 E J K M O Q,.k6 E J K M O R,.k6 E J K M O S,.k6 E J K M R S,.k6 E J K O Q S,.k6 E J K O Q T,.k6 E J K O R S,.k6 E J K O S T,.k6 E J K Q R S,.k6 E J K Q R T,.k6 E J K Q S T,.k6 E J K R S T,.k6 E J O Q S T,.k6 E J O R S T,.k6 E J Q R S T,.k6 E K M O R S,.k6 E K M O S T,.k6 E K O R S T,.k6 F G I J O Q,.k6 F G I J O T,.k6 F G I J Q R,.k6 F G I J Q S,.k6 F G I J Q T,.k6 F G I K O Q,.k6 F G I K Q S,.k6 F G I K Q T,.k6 F G I L M O,.k6 F G I L M Q,.k6 F G I L M R
]
private def spB50 : List OrigSpec := [
.k6 F G J K Q R,.k6 F G J K R S,.k6 F G J L M O,.k6 F G J Q R S,.k6 F G L M O Q,.k6 F I K M O Q,.k6 F I K M O R,.k6 F I O R S T,.k6 F J K M O Q,.k6 F J K M O R,.k6 F J K Q R S,.k6 F J K R S T,.k6 F J O Q S T,.k6 F J Q R S T,.k6 F K L M O Q,.k6 F L M O S T,.k6 G L M O S T,.k6 I J Q R S T,.k6 I K Q R S T,.k6 J K M O Q S,.k6 J K M O Q T,.k6 J K M O R S,.k6 J K M O S T,.k6 J K M Q R S,.k6 J K M Q S T,.k6 J K M R S T,.k6 J K O Q S T,.k6 J K O R S T,.k6 J K Q R S T,.k6 J L O R S T,.k6 K L M O Q S,.k6 K L M O R S
]
private def spB51 : List OrigSpec := [
.k6 K L M O S T,.k6 K L M Q R S,.k6 K L M Q S T,.k6 K L M R S T,.k6 K L O Q S T,.k6 K L O R S T,.k6 K L Q R S T,.k6 K M O Q S T,.k6 K M O R S T,.k6 K M Q R S T,.j44 A G E F B D,.j44 A I B D F G,.j44 A I B E D F,.j44 A I D E B F,.j44 A I D E F G,.j44 A J B D G I,.j44 A J B E D F,.j44 A J B E D G,.j44 A J B E F I,.j44 A J B E G I,.j44 A J D E B G,.j44 A J D E F I,.j44 A J D E G I,.j35 A J B B D E,.j35 A J B D E I,.j35 A J B D F I,.j35 A J B F G I,.j35 A J D B F I,.j35 A J D F G I,.j35 A J E B D E,.j35 A J E B D F,.j35 A J E B D G
]
private def spB52 : List OrigSpec := [
.j35 A J E B D I,.j35 A J E B F I,.j35 A J E D F I,.j35 A J E F G I,.j35 A K D B F I,.j35 A K E B D I,.j35 A K J B D E,.j35 A K J B D F,.j35 A K J B D I,.j35 A K J B E I,.j35 A K J B F I,.j35 A K J D E I,.j35 A K J D G I,.j35 A K J E F I,.j44 A L E F B D,.j44 A L J K B D,.j44 A L J K D F,.j44 A L J K D G,.j44 A L J K E F,.j44 A L J K E G,.j44 A L J K F G,.j35 A L K B D E,.j44 A M B E D F,.j44 A M D E B F,.j44 A M E F B D,.j44 A M E F D G,.j44 A M E I F L,.j44 A M F J D G,.j44 A M J K G L,.j44 A O E F I J,.j44 A O E F K L,.j35 A O B D E J
]
private def spB53 : List OrigSpec := [
.j35 A O B G I J,.j35 A O E B G J,.j35 A O E G I J,.j35 A O E G I K,.j35 A O J B D E,.j35 A O J B E I,.j35 A O J E F I,.j35 A Q B D E J,.j35 A Q B E J K,.j35 A Q B E J O,.j35 A Q D E J O,.j35 A Q D F J K,.j35 A Q D G I J,.j35 A Q E B D F,.j35 A Q E B D J,.j35 A Q E B F K,.j35 A Q E D F J,.j35 A Q E D F K,.j35 A Q E D F O,.j35 A Q E D G J,.j35 A Q E F J K,.j35 A Q E F J O,.j35 A Q E G I J,.j35 A Q J B D E,.j35 A Q J B D I,.j35 A Q J B E I,.j35 A Q J B E K,.j35 A Q J D E I,.j35 A Q J D E K,.j35 A Q J D F I,.j35 A Q J E I O,.j35 A Q J E K O
]
private def spB54 : List OrigSpec := [
.j44 B I D E F G,.j44 B J D E F I,.j44 B J D E G I,.j35 B J D E G I,.j35 B J D F G I,.j35 B J E D F I,.j35 B J E D G I,.j35 B J E E F I,.j35 B J E F G I,.j44 B K D E F I,.j44 B K D E G I,.j35 B K J D E G,.j35 B K J D E I,.j35 B K J D E J,.j35 B K J D F I,.j35 B K J D G I,.j35 B K J E F I,.j35 B K J F G I,.j44 B L E I D F,.j44 B L J K D E,.j44 B L J K D F,.j44 B L J K D G,.j44 B L J K D I,.j44 B L J K E F,.j44 B L J K E G,.j44 B L J K F G,.j44 B M D I F G,.j44 B M D I F L,.j44 B M E F D G,.j44 B M E I D F,.j44 B M E I D G,.j44 B M E I D L
]
private def spB55 : List OrigSpec := [
.j44 B M E J D G,.j44 B M E J D I,.j44 B M E K D G,.j44 B M E K D I,.j44 B M F J D G,.j44 B M F J D I,.j44 B M F K D I,.j44 B M J K I L,.j44 B O D E L M,.j44 B O D I F L,.j44 B O E I D L,.j35 B O E D F J,.j35 B O E D I J,.j35 B O E D I K,.j35 B O E G I J,.j35 B O E G I K,.j35 B O J D E J,.j35 B O J D F I,.j35 B O J D F K,.j35 B O J E F I,.j35 B O J E G K,.j35 B O J F G K,.j44 B Q E I D K,.j35 B Q D E J O,.j35 B Q E D F J,.j35 B Q E D I J,.j35 B Q E D I K,.j35 B Q E E J O,.j35 B Q E F J K,.j35 B Q J D E I,.j35 B Q J D E K,.j35 B Q J D E O
]
private def spB56 : List OrigSpec := [
.j35 B Q J D F I,.j35 B Q J D F K,.j35 B Q J D G K,.j35 B Q J D I K,.j35 B Q J D I M,.j35 B Q J D I O,.j35 B Q J D K O,.j35 B Q J E I K,.j35 B Q J E J K,.j35 B Q J E M O,.j35 B Q O D E J,.j35 B Q O D J K,.j44 B R E I I K,.j35 B R D E J Q,.j35 B R E D I K,.j35 B R J D E I,.j35 B R J D F K,.j35 B R J D G K,.j35 B R J D I K,.j35 B R J D I M,.j35 B R J D J Q,.j35 B R J D K Q,.j35 B R Q D E J,.j35 B R Q D I K,.j35 B R Q E I L,.j35 B R Q E I M,.j35 B R Q E J K,.j35 B R Q E J O,.j35 B R Q J K O,.j44 D I E F F G,.j44 D J E F F I,.j44 D J E F G I
]
private def spB57 : List OrigSpec := [
.j35 D J E F G I,.j44 D K E J F I,.j35 D K E F G I,.j35 D K J F G I,.j44 D L J K E I,.j44 D L J K F G,.j44 D M E F G L,.j44 D M E G F L,.j44 D M E I F G,.j44 D M E I F L,.j44 D M E I G L,.j44 D M E J F I,.j44 D M E J G L,.j44 D M E K F G,.j44 D M E K F I,.j44 D M E K F L,.j44 D M E K G I,.j44 D M E K G L,.j44 D M E K I L,.j44 D M F I G L,.j44 D M F I I L,.j44 D M F J G I,.j44 D M F J G L,.j44 D M F J I L,.j44 D M F K G I,.j44 D M F K G L,.j44 D M I K F L,.j44 D M I K G L,.j44 D M J K E G,.j44 D M J K F L,.j44 D M J K G I,.j44 D M J K G L
]
private def spB58 : List OrigSpec := [
.j44 D O E F I J,.j44 D O E F L M,.j44 D O E G F L,.j44 D O E I F K,.j44 D O E I F M,.j44 D O E I G L,.j44 D O E I G M,.j44 D O E I L M,.j44 D O E J G L,.j44 D O E J I K,.j44 D O E J I L,.j44 D O E J L M,.j44 D O E K F G,.j44 D O E K F I,.j44 D O E K F L,.j44 D O E K G L,.j44 D O E K I L,.j44 D O E K I M,.j44 D O E L G M,.j44 D O F I G L,.j44 D O F I G M,.j44 D O F K G L,.j44 D O F K L M,.j44 D O I K F L,.j44 D O I K F M,.j44 D O I K G M,.j44 D O I L F M,.j44 D O I M F L,.j44 D O J K E J,.j44 D O J K G L,.j35 D O E F G K,.j35 D O E F I J
]
private def spB59 : List OrigSpec := [
.j35 D O E F I K,.j35 D O E F J K,.j35 D O E F K M,.j35 D O E F L M,.j35 D O E G I J,.j35 D O E G I K,.j35 D O E G L M,.j35 D O E I K M,.j35 D O E I L M,.j35 D O E J K M,.j35 D O F G I K,.j35 D O F G L M,.j35 D O J F G I,.j35 D O J F G K,.j35 D O J F L M,.j35 D O J G K M,.j35 D O J G L M,.j35 D O K E I L,.j44 D Q E F G J,.j44 D Q E F I J,.j44 D Q E I F K,.j44 D Q E I L M,.j44 D Q E J F I,.j44 D Q E J F K,.j44 D Q E J F O,.j44 D Q E J L M,.j44 D Q E K F L,.j44 D Q E K G L,.j44 D Q E K G M,.j44 D Q E K G O,.j44 D Q E K L M,.j44 D Q E K L O
]
private def spB60 : List OrigSpec := [
.j44 D Q E K M O,.j44 D Q F I G M,.j44 D Q F I G O,.j44 D Q F I L O,.j44 D Q F J G K,.j44 D Q F K G O,.j44 D Q F K L O,.j44 D Q G K F O,.j44 D Q I K F O,.j44 D Q I K G O,.j44 D Q I K L O,.j44 D Q I L F O,.j44 D Q I M F O,.j35 D Q E E J K,.j35 D Q E F I J,.j35 D Q E F I K,.j35 D Q E F I M,.j35 D Q E F J K,.j35 D Q E F K O,.j35 D Q E G I J,.j35 D Q E G I K,.j35 D Q E G L O,.j35 D Q E I K O,.j35 D Q E I L M,.j35 D Q E I L O,.j35 D Q E J K O,.j35 D Q E L M O,.j35 D Q F G I J,.j35 D Q J E G K,.j35 D Q J E I K,.j35 D Q J E I M,.j35 D Q J E I O
]
private def spB61 : List OrigSpec := [
.j35 D Q J E J K,.j35 D Q J E J O,.j35 D Q J E K O,.j35 D Q J E M O,.j35 D Q J F G I,.j35 D Q J F G O,.j35 D Q J F K O,.j35 D Q J F L M,.j35 D Q J G K O,.j35 D Q J G L M,.j35 D Q J G L O,.j35 D Q J I K O,.j35 D Q J I M O,.j35 D Q K F L O,.j44 D R E F F Q,.j44 D R E K G M,.j44 D R E K I L,.j44 D R E K J O,.j44 D R E K L M,.j44 D R E O G K,.j44 D R E O I L,.j44 D R E Q G K,.j44 D R E Q G L,.j44 D R E Q G M,.j44 D R E Q I K,.j44 D R E Q I L,.j44 D R E Q L M,.j44 D R F I G O,.j44 D R F K G O,.j44 D R F O I K,.j44 D R F Q I K,.j44 D R F Q I M
]
private def spB62 : List OrigSpec := [
.j44 D R G K F O,.j44 D R G L F O,.j44 D R I K F M,.j44 D R I K G O,.j44 D R I K L M,.j44 D R I L F O,.j44 D R I M F O,.j44 D R I O F M,.j44 D R I O G L,.j44 D R I Q G L,.j44 D R J O G L,.j44 D R J O I L,.j44 D R J Q G L,.j44 D R J Q I L,.j44 D R K O F M,.j35 D R E F I K,.j35 D R E I K Q,.j35 D R E I L M,.j35 D R E I L Q,.j35 D R E L M Q,.j35 D R J E G K,.j35 D R J E I M,.j35 D R J F G I,.j35 D R J G K Q,.j35 D R J G L M,.j35 D R J G L Q,.j35 D R J I K Q,.j35 D R J I L Q,.j35 D R J I M Q,.j35 D R O E J K,.j35 D R Q E I K,.j35 D R Q E I L
]
private def spB63 : List OrigSpec := [
.j35 D R Q E I M,.j35 D R Q E J O,.j35 D R Q I L M,.j35 D R Q I L O,.j35 D R Q K M O,.j35 D S E F I J,.j35 D S E F I Q,.j35 D S E F K Q,.j35 D S E G O R,.j35 D S E I K Q,.j35 D S E I K R,.j35 D S E I L Q,.j35 D S J E K Q,.j35 D S J G K Q,.j35 D S J G K R,.j35 D S J G L Q,.j35 D S J G M Q,.j35 D S J G O R,.j35 D S J I K Q,.j35 D S J I L R,.j35 D S J I M R,.j35 D S J I O Q,.j35 D S J I O R,.j35 D S R E J Q,.j35 E J G F G I,.j35 E K J F G I,.j35 E K J F G J,.j44 E L I K F G,.j44 E L J K F G,.j44 E L J K G I,.j35 E L J F G J,.j44 E M G K F L
]
private def spB64 : List OrigSpec := [
.j44 E M I K F G,.j44 E M I K F L,.j44 E M I K G L,.j44 E M J K F G,.j44 E M J K F I,.j44 E M J K F L,.j44 E M J K G I,.j44 E M J K G L,.j44 E M J K I L,.j35 E M J F G I,.j35 E M K F G I,.j35 E M K F G L,.j44 E O I K F L,.j44 E O I K F M,.j44 E O I L F M,.j44 E O J K F G,.j44 E O J K F L,.j44 E O J K F M,.j44 E O J K G L,.j44 E O J K G M,.j44 E O J K I L,.j35 E O I F L M,.j35 E O I I K M,.j35 E O J F G I,.j35 E O J F G J,.j35 E O J F G K,.j35 E O J F G L,.j35 E O J F G M,.j35 E O J F I K,.j35 E O J F I M,.j35 E O J F J K,.j35 E O J F K M
]
private def spB65 : List OrigSpec := [
.j35 E O J F L M,.j35 E O J G K M,.j35 E O J G L M,.j35 E O J I K M,.j35 E O J I L M,.j35 E O J J K M,.j35 E O K F G I,.j35 E O K F G L,.j35 E O K F G M,.j44 E Q G K F O,.j44 E Q I K F O,.j44 E Q I K G L,.j44 E Q I K G M,.j44 E Q I L F O,.j44 E Q I M F O,.j35 E Q F F J K,.j35 E Q F G K O,.j35 E Q I F L O,.j35 E Q J F G I,.j35 E Q J F G J,.j35 E Q J F G K,.j35 E Q J F G M,.j35 E Q J F G O,.j35 E Q J F I J,.j35 E Q J F I K,.j35 E Q J F I M,.j35 E Q J F I O,.j35 E Q J F J K,.j35 E Q J F J O,.j35 E Q J F K M,.j35 E Q J F K O,.j35 E Q J F L M
]
private def spB66 : List OrigSpec := [
.j35 E Q J F L O,.j35 E Q J F M O,.j35 E Q J G I K,.j35 E Q J G I M,.j35 E Q J G I O,.j35 E Q J G K O,.j35 E Q J G L M,.j35 E Q J G L O,.j35 E Q J G M O,.j35 E Q J I K M,.j35 E Q J I K O,.j35 E Q J I L M,.j35 E Q J I L O,.j35 E Q J I M O,.j35 E Q J K L O,.j35 E Q J K M O,.j35 E Q J L M O,.j35 E Q K F J K,.j35 E Q O F I J,.j35 E Q O F I K,.j35 E Q O F I M,.j35 E Q O F J K,.j35 E Q O F J O,.j35 E Q O I K M,.j35 E Q O I L M,.j35 E Q O J K M,.j35 E Q O J K O,.j44 E R G K F O,.j44 E R G L F O,.j44 E R I K F M,.j44 E R I K G L,.j44 E R I L F O
]
private def spB67 : List OrigSpec := [
.j44 E R I M F O,.j44 E R I O F G,.j44 E R I O F L,.j44 E R I O F M,.j44 E R I O G L,.j44 E R I Q F G,.j44 E R I Q F L,.j44 E R I Q G L,.j44 E R I Q G O,.j44 E R J K G L,.j44 E R J O F G,.j44 E R J O F I,.j44 E R J O G L,.j44 E R J O I J,.j44 E R J O I L,.j44 E R J O I M,.j44 E R J Q F J,.j44 E R J Q F O,.j44 E R J Q G K,.j44 E R J Q G L,.j44 E R J Q I K,.j44 E R J Q I L,.j44 E R J Q I M,.j44 E R J Q I O,.j44 E R J Q L O,.j44 E R K O F I,.j44 E R K O F L,.j44 E R K O F M,.j44 E R K O I L,.j44 E R K Q F I,.j44 E R K Q F O,.j44 E R K Q I L
]
private def spB68 : List OrigSpec := [
.j44 E R K Q J O,.j44 E R O Q F I,.j44 E R O Q I K,.j44 E R O Q I L,.j44 E R O Q J K,.j35 E R I F G K,.j35 E R I G K Q,.j35 E R J F G I,.j35 E R J F G K,.j35 E R J F G Q,.j35 E R J F I J,.j35 E R J F I K,.j35 E R J F I M,.j35 E R J F I O,.j35 E R J F I Q,.j35 E R J F J Q,.j35 E R J F K Q,.j35 E R J F L M,.j35 E R J F L Q,.j35 E R J G I K,.j35 E R J G K Q,.j35 E R J G L Q,.j35 E R J G M Q,.j35 E R J I K Q,.j35 E R J I L M,.j35 E R J I L Q,.j35 E R J I M Q,.j35 E R J J K Q,.j35 E R J K M O,.j35 E R J L M Q,.j35 E R K F I M,.j35 E R O F I K
]
private def spB69 : List OrigSpec := [
.j35 E R O F J K,.j35 E R Q F G L,.j35 E R Q F I K,.j35 E R Q F I M,.j35 E R Q F I O,.j35 E R Q F J K,.j35 E R Q F J M,.j35 E R Q F J O,.j35 E R Q F K O,.j35 E R Q F M O,.j35 E R Q G I L,.j35 E R Q J K M,.j35 E R Q J K O,.j35 E R Q J K Q,.j35 E R Q J M O,.j35 E R Q K M O,.j44 E S O Q Q R,.j44 E S Q R I K,.j35 E S J F G K,.j35 E S J F G Q,.j35 E S J F I J,.j35 E S J F I M,.j35 E S J F I Q,.j35 E S J F I R,.j35 E S J F J Q,.j35 E S J F J R,.j35 E S J F K Q,.j35 E S J F K R,.j35 E S J F L Q,.j35 E S J F O Q,.j35 E S J G K Q,.j35 E S J G K R
]
private def spB70 : List OrigSpec := [
.j35 E S J G L Q,.j35 E S J G O R,.j35 E S J I K O,.j35 E S J I K Q,.j35 E S J I K R,.j35 E S J I L Q,.j35 E S J I L R,.j35 E S J I M Q,.j35 E S J I M R,.j35 E S J I O Q,.j35 E S J I O R,.j35 E S J I Q R,.j35 E S J K M R,.j35 E S J K O Q,.j35 E S J K O R,.j35 E S J K Q R,.j35 E S J L O Q,.j35 E S O F I Q,.j35 E S O J K Q,.j35 E S O J M Q,.j35 E S Q F I K,.j35 E S Q F I O,.j35 E S Q F I R,.j35 E S Q F J K,.j35 E S Q F K O,.j35 E S Q I K O,.j35 E S Q I K Q,.j35 E S Q I K R,.j35 E S Q I L R,.j35 E S Q J K O,.j35 E S Q J K Q,.j35 E S Q J K R
]
private def spB71 : List OrigSpec := [
.j35 E S Q J M R,.j35 E S Q J O R,.j35 E S Q K M R,.j35 E S Q K O R,.j35 E S R F I Q,.j35 E S R J K Q,.j35 E T J F I J,.j35 E T J F J S,.j35 E T J F K O,.j35 E T J F K Q,.j35 E T J I K Q,.j35 E T J I K S,.j35 E T J I O Q,.j35 E T J I Q R,.j35 E T J I Q S,.j35 E T J K O Q,.j35 E T J K Q R,.j35 E T J K Q S,.j35 E T J K R S,.j35 E T J L O S,.j35 E T J O Q S,.j35 E T J O R S,.j35 E T J Q R S,.j35 E T O F I J,.j35 E T O F K O,.j35 E T O J M Q,.j35 E T O J Q S,.j35 E T Q F K Q,.j35 E T Q J K O,.j35 E T Q J K Q,.j35 E T Q J O R,.j35 E T Q J O S
]
private def spB72 : List OrigSpec := [
.j35 E T Q J R S,.j35 E T Q K R S,.j35 E T Q O R S,.j35 E T R J K Q,.j35 E T R J Q S,.j35 E T S F Q S,.j35 E T S I K Q,.j35 E T S J K Q,.j35 E T S J O Q,.j35 E T S J Q R,.j44 F L J K G I,.j44 F L J K G J,.j44 F M I K G L,.j44 F M I L G I,.j44 F M I L G L,.j44 F M J K G I,.j44 F M J K G J,.j44 F M J K G L,.j44 F M J L G L,.j35 F M I G I L,.j35 F M L G I L,.j44 F O I K G L,.j44 F O I K G M,.j44 F O I K L M,.j44 F O I L G M,.j44 F O I L L M,.j44 F O I M G L,.j44 F O J K G I,.j44 F O J K G L,.j44 F O J K G M,.j44 F O J K L M,.j35 F O I G L M
]
private def spB73 : List OrigSpec := [
.j35 F O J G I K,.j35 F O J G I M,.j35 F O J G L M,.j35 F O K G I J,.j35 F O K G L M,.j44 F Q I K G O,.j44 F Q I K L M,.j44 F Q I K M O,.j44 F Q I L G O,.j44 F Q I L L M,.j44 F Q I M G O,.j44 F Q I M L O,.j44 F Q L M G O,.j35 F Q I L M O,.j35 F Q J G I J,.j35 F Q J G K O,.j35 F Q J G L M,.j35 F Q J G L O,.j35 F Q J G M O,.j35 F Q J I K O,.j35 F Q J L M O,.j35 F Q K G I J,.j35 F Q K G L O,.j35 F Q O G I J,.j35 F Q O G I L,.j35 F Q O G L M,.j44 F R I K G L,.j44 F R I K G M,.j44 F R I K G O,.j44 F R I K L M,.j44 F R I L G M,.j44 F R I L G O
]
private def spB74 : List OrigSpec := [
.j44 F R I L L M,.j44 F R I M G L,.j44 F R I M G O,.j44 F R I M L O,.j44 F R I O G M,.j44 F R I O L M,.j44 F R I Q G L,.j44 F R I Q G M,.j44 F R I Q G O,.j44 F R I Q L M,.j44 F R I Q L O,.j44 F R J K G I,.j44 F R J K G L,.j44 F R J K G M,.j44 F R J K G O,.j44 F R J O G I,.j44 F R J O G L,.j44 F R J O I K,.j44 F R J Q G I,.j44 F R J Q G M,.j44 F R J Q G O,.j44 F R J Q I M,.j44 F R J Q L M,.j44 F R J Q L O,.j44 F R K M G L,.j44 F R K O G I,.j44 F R K O G L,.j44 F R K O G M,.j44 F R K Q G L,.j44 F R K Q G M,.j44 F R K Q G O,.j44 F R K Q L M
]
private def spB75 : List OrigSpec := [
.j44 F R L M G O,.j44 F R L O G M,.j44 F R M O G L,.j44 F R O Q G L,.j44 F R O Q J K,.j35 F R J G L M,.j35 F R J G L O,.j35 F R J G M Q,.j35 F R O G I K,.j35 F R O G I L,.j35 F R O G J K,.j35 F R Q G I J,.j35 F R Q G I K,.j35 F R Q G I L,.j35 F R Q G I M,.j35 F R Q G J K,.j35 F R Q G K O,.j35 F R Q G L M,.j35 F R Q G L O,.j35 F R Q G M O,.j44 F S J Q L R,.j44 F S K O L M,.j44 F S K O L R,.j44 F S K Q L O,.j44 F S K Q L R,.j44 F S K R L O,.j35 F S I G O R,.j35 F S J G Q R,.j35 F S Q G O R,.j44 F T R S G L,.j44 G M I K K L,.j44 G M J K I L
]
private def spB76 : List OrigSpec := [
.j44 G M J K K L,.j44 G O I K L M,.j44 G O J K L M,.j44 G O J L L M,.j35 G O J K L M,.j44 G Q I K L M,.j44 G Q I K L O,.j44 G Q I K M O,.j44 G Q I L M O,.j44 G Q I M L O,.j35 G Q I L M O,.j35 G Q J K L M,.j35 G Q J K M O,.j35 G Q J L M O,.j44 G R I K L M,.j44 G R I K L O,.j44 G R I K L Q,.j44 G R I K M O,.j44 G R I L L M,.j44 G R I M L O,.j44 G R I O L M,.j44 G R I Q L M,.j44 G R I Q L O,.j44 G R I Q M O,.j44 G R J K L M,.j44 G R J K L O,.j44 G R J M M O,.j44 G R J Q L M,.j44 G R J Q L O,.j44 G R K O L M,.j44 G R K Q L M,.j44 G R K Q L O
]
private def spB77 : List OrigSpec := [
.j35 G R I L M Q,.j44 G S I K O Q,.j44 G S I K O R,.j44 G S I O O R,.j44 G S I Q L O,.j44 G S I Q L R,.j44 G S I Q M R,.j44 G S K O O R,.j44 G S K Q L O,.j44 G S K Q L R,.j44 G S K Q M O,.j44 G S K Q M R,.j44 G S K R L O,.j44 G S K R M O,.j44 G S L R M O,.j44 G S M O L M,.j44 G S O Q M R,.j44 G S O R M O,.j44 G T K O R S,.j44 G T L M M Q,.j44 G T O Q R S,.j44 G T Q R O S,.j44 G T Q S O R,.j44 I M J K K L,.j44 I O J K K M,.j44 I O J K L M,.j35 I Q J K M O,.j35 I Q J L M O,.j35 I Q K K M O,.j35 I Q K L M O,.j44 I R J K K Q,.j44 I R J K L M
]
private def spB78 : List OrigSpec := [
.j44 I R J K L O,.j44 I R J K M O,.j44 I R J O L M,.j44 I R J Q K O,.j44 I R J Q L M,.j44 I R J Q L O,.j44 I R J Q M O,.j44 I R K O L M,.j44 I R K Q L M,.j44 I R K Q L O,.j44 I R K Q M O,.j44 I R K Q M Q,.j44 I R M Q L M,.j44 I R M Q L O,.j44 I R O Q K Q,.j44 I R O Q L M,.j35 I R J K M O,.j35 I R J L M Q,.j35 I R Q K M O,.j35 I R Q L M O,.j44 I S J K L R,.j44 I S J K M R,.j44 I S J O L M,.j44 I S J O L R,.j44 I S J Q K O,.j44 I S J Q K Q,.j44 I S J Q K R,.j44 I S J Q L O,.j44 I S J Q L R,.j44 I S J Q M R,.j44 I S J Q O R,.j44 I S J R L M
]
private def spB79 : List OrigSpec := [
.j44 I S J R L O,.j44 I S J R M O,.j44 I S J R M Q,.j44 I S K M L R,.j44 I S K O L M,.j44 I S K O L R,.j44 I S K O M R,.j44 I S K Q L M,.j44 I S K Q L O,.j44 I S K Q L R,.j44 I S K Q M O,.j44 I S K Q M R,.j44 I S K Q O R,.j44 I S K R L M,.j44 I S K R L O,.j44 I S K R M O,.j44 I S K R M Q,.j44 I S M O L R,.j44 I S M Q L O,.j44 I S M Q L R,.j44 I S M R L O,.j44 I S O Q L R,.j44 I S O Q M R,.j44 I S Q R L M,.j44 I S Q R L O,.j44 I S Q R M O,.j35 I S J K M O,.j35 I S J K O Q,.j35 I S J K O R,.j35 I S J K Q R,.j35 I S J L M O,.j35 I S J L M Q
]
private def spB80 : List OrigSpec := [
.j35 I S J L M R,.j35 I S J L O R,.j35 I S J L Q R,.j35 I S J M O Q,.j35 I S J M O R,.j35 I S J M Q R,.j35 I S K L M Q,.j44 I T J Q K O,.j44 I T J Q K Q,.j44 I T J Q O Q,.j44 I T J Q O S,.j44 I T J Q R S,.j44 I T J R K Q,.j44 I T J R M Q,.j44 I T J R O S,.j44 I T J R Q S,.j44 I T J S K Q,.j44 I T J S M O,.j44 I T J S M R,.j44 I T J S O Q,.j44 I T J S O R,.j44 I T J S O S,.j44 I T J S Q R,.j44 I T J S Q S,.j44 I T K O M R,.j44 I T K O M S,.j44 I T K Q O S,.j44 I T K Q R S,.j44 I T M O R S,.j44 I T M Q R S,.j44 I T O Q M R,.j44 I T O Q R S
]
private def spB81 : List OrigSpec := [
.j44 I T O R M S,.j44 I T O S M R,.j44 I T Q R M O,.j44 I T Q R M Q,.j44 I T Q R M R,.j44 I T Q R O S,.j44 I T Q S M O,.j44 I T Q S M R,.j44 I T Q S O R,.j44 I T R S M O,.j35 I T J K O Q,.j35 I T J K O S,.j35 I T J K Q R,.j35 I T J K Q S,.j35 I T J K R S,.j35 I T J L O S,.j35 I T J L Q S,.j35 I T J L R S,.j35 I T J M O S,.j35 I T J M Q S,.j35 I T J M R S,.j35 I T J O Q S,.j35 I T J O R S,.j35 I T J Q R S,.j35 I T K L O S,.j35 J Q O K M O,.j44 J R O Q K M,.j44 J R O Q K O,.j44 J R O Q K Q,.j44 J R O Q L M,.j35 J R Q K M O,.j44 J S O Q K R
]
private def spB82 : List OrigSpec := [
.j44 J S O R K O,.j44 J S O R M O,.j44 J S Q R K O,.j44 J S Q R K Q,.j44 J S Q R L M,.j35 J S O K M Q,.j35 J S Q K M O,.j35 J S Q K M R,.j35 J S Q K O R,.j35 J S Q K Q R,.j35 J S R K M O,.j35 J S R K Q R,.j44 J T Q R K O,.j44 J T Q S K O,.j35 J T O K M Q,.j35 J T O K Q S,.j35 J T Q K M O,.j35 J T Q K O R,.j35 J T Q K O S,.j35 J T Q K R S,.j35 J T Q L R S,.j35 J T Q M R S,.j35 J T Q O Q S,.j35 J T Q O R S,.j35 J T R K Q S,.j35 J T R K R S,.j35 J T R Q R S,.j35 J T S K M O,.j35 J T S K O Q,.j35 J T S K Q R,.j35 J T S K Q S,.j35 J T S L O R
]
private def spB83 : List OrigSpec := [
.j35 J T S Q R S,.j35 K Q O L M O,.j44 K R O Q L M,.j44 K R O Q L O,.j44 K R O Q M O,.j35 K R Q L M O,.j44 K S M Q L R,.j44 K S O Q L R,.j44 K S O Q M O,.j44 K S O Q M R,.j44 K S O R L M,.j44 K S O R M O,.j44 K S Q R L M,.j44 K S Q R M O,.j35 K S O L M R,.j35 K S Q L M O,.j35 K S Q L M R,.j35 K S Q L O R,.j35 K S Q L Q R,.j35 K S Q M O R,.j35 K S Q M Q R,.j35 K S R L M O,.j35 K S R L O R,.j44 K T M Q R S,.j44 K T O Q M R,.j44 K T O Q R S,.j44 K T O R M S,.j44 K T O S L M,.j44 K T O S M R,.j44 K T Q R L M,.j44 K T Q R M O,.j44 K T Q R O S
]
private def spB84 : List OrigSpec := [
.j44 K T Q S L M,.j44 K T Q S M O,.j44 K T Q S M R,.j44 K T Q S O R,.j44 K T R S L M,.j44 K T R S M O,.j44 K T R S M R,.j35 K T O L R S,.j35 K T O M R S,.j35 K T Q L O R,.j35 K T Q L O S,.j35 K T Q L R S,.j35 K T Q M O R,.j35 K T Q M O S,.j35 K T Q M R S,.j35 K T Q O R S,.j35 K T Q Q R S,.j35 K T R L O S,.j35 K T S L M O,.j35 K T S L Q R,.j35 K T S M O R,.j35 K T S M Q R,.j44 L S O Q M R,.j44 L S Q R M O,.j44 L T O Q R S,.j44 L T O R R S,.j44 L T Q R O S,.j44 L T Q S O R,.j44 L T R S M O,.j44 M T O Q R S,.j44 M T O R R S,.j44 M T Q R O S
]
private def spB85 : List OrigSpec := [
.j44 M T Q S O R,.j44 O T Q R R S
]
private def origSpecsB : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spB0) (.leaf spB1)) (.node (.leaf spB2) (.node (.leaf spB3) (.leaf spB4)))) (.node (.node (.leaf spB5) (.leaf spB6)) (.node (.leaf spB7) (.node (.leaf spB8) (.leaf spB9))))) (.node (.node (.node (.leaf spB10) (.leaf spB11)) (.node (.leaf spB12) (.node (.leaf spB13) (.leaf spB14)))) (.node (.node (.leaf spB15) (.node (.leaf spB16) (.leaf spB17))) (.node (.leaf spB18) (.node (.leaf spB19) (.leaf spB20)))))) (.node (.node (.node (.node (.leaf spB21) (.leaf spB22)) (.node (.leaf spB23) (.node (.leaf spB24) (.leaf spB25)))) (.node (.node (.leaf spB26) (.node (.leaf spB27) (.leaf spB28))) (.node (.leaf spB29) (.node (.leaf spB30) (.leaf spB31))))) (.node (.node (.node (.leaf spB32) (.leaf spB33)) (.node (.leaf spB34) (.node (.leaf spB35) (.leaf spB36)))) (.node (.node (.leaf spB37) (.node (.leaf spB38) (.leaf spB39))) (.node (.leaf spB40) (.node (.leaf spB41) (.leaf spB42))))))) (.node (.node (.node (.node (.node (.leaf spB43) (.leaf spB44)) (.node (.leaf spB45) (.node (.leaf spB46) (.leaf spB47)))) (.node (.node (.leaf spB48) (.leaf spB49)) (.node (.leaf spB50) (.node (.leaf spB51) (.leaf spB52))))) (.node (.node (.node (.leaf spB53) (.leaf spB54)) (.node (.leaf spB55) (.node (.leaf spB56) (.leaf spB57)))) (.node (.node (.leaf spB58) (.node (.leaf spB59) (.leaf spB60))) (.node (.leaf spB61) (.node (.leaf spB62) (.leaf spB63)))))) (.node (.node (.node (.node (.leaf spB64) (.leaf spB65)) (.node (.leaf spB66) (.node (.leaf spB67) (.leaf spB68)))) (.node (.node (.leaf spB69) (.node (.leaf spB70) (.leaf spB71))) (.node (.leaf spB72) (.node (.leaf spB73) (.leaf spB74))))) (.node (.node (.node (.leaf spB75) (.leaf spB76)) (.node (.leaf spB77) (.node (.leaf spB78) (.leaf spB79)))) (.node (.node (.leaf spB80) (.node (.leaf spB81) (.leaf spB82))) (.node (.leaf spB83) (.node (.leaf spB84) (.leaf spB85)))))))
private def rsB0 : List (List Lit × List Cid) := [
([L7,P I J T,Q1,A5],[a0,a1,a8,a4,a3,a5,a6,a2,b T M,g E M,g G J,b4,b6,t6,f O I,l9,b2,b T L,d A B,b7,g I T,e1,c7,i T B,g B O,qM,m6,j D J,z6,g I G,c2,j1,z2,i D J,e9,f1,jL]),([L8,I1,I2,J1,M0,M3],[mT,h E S,j T I,i1]),
([P I J T,Q1,I9,A5,A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,l M R,oA,b4,g2,b6,u6,g J D,f O I,l9,b2,n3,q3,b7,cQ,e1,c7,j A D,v1,f T M,h F O,f T J,q9,b S I,l G M,g D B,b L M,l L D,j I S,uE,d I E,aA,a L I,g M O,g M R,h I T,e O L,f A I,e J J,e9,g J M,f E S,h B I,f1,f T T,i G S,e F E,l M S,i G T,b R F,d T T,l G L,h F L]),([M0,K9,I9,A0,Q1,A5,P I J O,D0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,l M T,b4,g2,c0,hK,g F B,b2,jA,b7,h F O,c7,e6,l E Q,f1,g D B,f T T,j I S,e F E,uE,aA,g M R,f A I,i G T,i I A,i K Q,d T T,yK,uT,l D K,l G L]),
([K9,L0,I9,A0,Q1,P I J O,A5,D0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,l O A,oI,b6,f O D,hK,b2,b R O,f E S,iA,sQ,e1,f O S,e9,f M S,e E Q,e I S,e J J,i G T,i I A,c2,h E I,d T T,i K T,j A F,uT,d R F,wR,l K D]),([O7,N K O T,J1,A0,D3,J9],[d R A,t4,l L E,i1]),
([E6,J1,A0,P J M Q,P F K O,L0,Q1,P I J O],[a0,a1,a8,a4,a3,a5,a6,a2,b4,b6,f O D,hK,b2,c9,f E S,iA,sQ,o4,e1,c7,aI,l6,e9,e Q T,c J S,e I S,e J J,i I A,c2,j A E,i K T,l O D,d R F,a S E,wR,j A F,l K D]),([N J O Q,Q1,A0,I9,A5,D0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,l M T,g2,b6,fS,q3,n3,hK,h F O,j D S,l O B,v1,c7,g D B,e5,j I S,d R I,l O E,jA,mT,l E Q,l E T,d I E,i1,h E S]),
([Q1,I9,A5,A0,R7],[a0,a1,a9,a4,a3,a7,a5,a6,a2,l M T,b4,c0,g J D,b2,l F A,c9,b7,e2,e6,d K L,d Q M,sL,l6,a O F,cE,g D B,j F E,l O F,b E J,f D A,f L E,sI,g B I,g E M,m6,g O B,g T S,h J J,sR,j D I,v3,c J O,e1,z6,g I G,g O A,vA,c2,d R R,j1,v1,c R F,i D J,i1,i D S,f1,hE,g T Q,l L E,e9,i T E,z2]),([S3,N I K M,F3,J5,E1],[a4,a6,e F I,lR,b2,hE,i D J]),
([A1,Q2,A2,D4,F3,J5,E1,A0,S0,F1,N I M R],[a0,a1,a7,z6,b4,c0,c2,b7,j5,bS,z2,h4,d B J,i D S,u4,l O I,l M K,f B O,i T M,eD,d B R]),([G2,Q2,E6,A4,N I J T,P O Q T,D4],[l E G,f K R,xT,eF]),
([F6,N I J T,J5,E6,F3,A0,D3,A6,J1],[a0,a1,a9,a4,a3,a7,a6,d L B,i1,b4,c0,b6,t2,g J E,q9,o1,l E T,c9,b7,cA,w8,b G E,l6,e A Q,i9,m0,cE,z6,g I I,i D M,e8,rT,o4,e1,cG,l O J,e9,dE,fE,l M K,l O K,d R R,lR,l O I,d F D,i D S,g T R,h4,e O F,fD]),([S3,A9,D3,F3,F1],[a4,a3,a6,b1,b2,e2,j D M,vA,gE,a O R]),
([P I K M,A9,D3,E6,G4,A2,E9,F3,F1],[a0,a1,a3,a7,b M I,l O M,b4,c0,i D S,b M O,b7,h4,j5,tJ,e9,z7,f F J,e2,j D M]),([A4,Q7,D3,A9,E6,Q5,L7],[a3,a7,a K F,f F E,eF,j1,iO,f F T,e2,j D T])
]
private def rsB1 : List (List Lit × List Cid) := [
([A9,F3,E6,D3,A6,A0,J9],[a1,a4,a3,a7,t4,b E E,yE,fS,g J E,w6,i E A,l6,cA,g I I,c2,e8,cE,rT,o4,e1,i D M,cG,d R O,l O M,l O O,j B J,l O Q,a E E,e9,bS,i F J,i F L,vA,j I G,e2,c O K,xB,cJ,eD,h E Q]),([F3,J9,J5,A0,D3,A6,J1,E6],[a0,a1,a8,a4,a7,a5,a6,l O R,b6,g J E,b2,o1,l O L,w8,jL,f O I,l9,i T B,i9,e9,e1,z6,z2,c2]),
([A2,A1,J9,A0,D3,J1,B4,B8,E1,G2,L0],[a0,a1,a7,a6,e I S,h9,b6,o1,c2,i9,b5,g E E,lM,l M K,h2,gB,fE,l O D,vB,j A J,e J M]),([I0,D4,G2,D3,P B G I],[a1,a8,a4,lS,e1,oQ,e8]),
([F6,G2,J9,A0,D3,J1,B4,D2,L0,G6],[a0,a1,a8,a5,a6,a2,c T E,i1,w8,j B G,o1,n3,sO,i9,l Q A,nK,l O T,d4,e9]),([A2,L7,P D F O,Q7,D3,A9,D2,L0],[a1,a8,a3,a7,a5,yB,nK,a S T,c2,d4,gB,e9,e2,e J G,vA,h J F,a K S,l4,w7]),
([G2,P D F O,D3,D2,L0,J9,A0,J1,B4,G6],[a1,a4,a3,a7,a2,l Q B,n3,t4,l Q D,e1,f T E,e8,e2,gB]),([I0,W5,A0,D3,J1,J9,P G K O],[a0,a1,a8,a4,a7,a5,b E E,b4,e1,l6,b7,f R M,e8,b A S,c S T,f S T,lS,l O D,f L R]),
([P D E O,A7,J9,P J M Q,A0,Q7,A2,A1],[a3,a S E,e J G,e J J,wR,i K T,j A F,d R F,l K D]),([A7,Q7,S3,J1,D3,E6,J9,P J M Q,A0,J5,D2],[a0,a1,a8,a7,a5,e A T,e F I,b4,g2,e T J,f L R,l Q F,b7,d4,e9,hR,l Q G,e0,h I O,h J D,hE,j B J,g E B,i1]),
([E8,D2,L0,A2,D3],[a1,a4,c2,e8,e I S,rT,e9,cG]),([D2,J9,J5,D3,J1,E6,A0,L0,G6,N F O R],[a0,a1,a3,a7,a5,a2,c O E,b6,cA,fB,l Q E,b S D,iK,j1,b R O,l Q F,f O S,l Q J,e E Q,l Q I,d R A,t4,lR,i1]),
([J9,J1,A0,D3,E6,J5,A6],[a0,a1,a4,a3,a7,a2,l O S,yE,b6,g J E,a O Q,g D D,l Q K,cT,f E S,n0,q3,nK,c2,f J K,f J Q,d R A,t4,l L L,i1]),([J1,D3,A0,A3,A6,E6,J5],[a0,a1,a4,a3,a7,a2,l Q L,g2,b6,g J E,b B Q,y2,iA,cA,f Q B,f Q E,f Q G,aM,i I A,e F E,e E F,l L M,f O A,l L L,e E J,i O A,i1,f Q F,h I Q,e E L,b1,l K F,e2,wI,f T E,o4]),
([I0,D3,A0,A6,F0,A3],[a0,a1,a8,a9,a4,a3,b0,a5,a6,a2,b6,e1,v1,q9,d1,f S K,e8,d7,dR,eG,c S F,vQ,lT,l Q A,f M B,h3,l L M]),([L9,A7,E6,A2,A6,A0,B8],[a0,a1,a8,a5,a6,a2,d I O,d O E,e E J,i9,t6,d7,oS,g E T,l L M,g J A,aG,d4,j3,f J Q,eR,f E G,n0,h G O,e9,c O S,hR])
]
private def rsB2 : List (List Lit × List Cid) := [
([S4,M7,N J O R,A1,N O Q T,A0,D4,G2,L4],[a1,a6,a2,i6,h M E,n3,l4,l M E,w7,fM,h R I]),([A7,A2,A6,A0,F0,E6],[a0,a1,a8,a9,a3,a7,a5,a6,a2,g2,b6,t6,u6,v1,g J E,d7,oS,g J A,n3,c D E,d4,eR,a S T,f O T,l Q Q,z6,b5,f J L,g E E,g E O,n0,j Q R,e9,e J G,hR,c O S,l Q R,e J M,j A J,j A R,l L D,h O T,fM]),
([W0,M7,A1,Y7,N E O R,A2],[a3,h O T,i K S,e J G]),([P O Q T,A1,A2,Q2,G2,D4,N E J T],[f B O,i T M,eD,d B R]),
([A1,D4,A0,A2,A3,F0,A6,D1],[a0,a1,a9,a3,a6,g I I,bS,z2,b4,i7,c0,v1,j A A,b7,g I K,j5,l R A,eR,h4,wS,d I Q,j R D,eQ,i G J,l M E,fM,i K A,i K J,l Q T,xF,c O S,fF,g L A]),([Y7,G7,A4,G2,P E K O,Q2,A3,A0,E6,W0,S1],[a2,i K A,qR,iF,wS,a G D,xT,eF]),
([P D E I,L6,Y6,E9,N L R S,G2,A4,G3,D4,R1],[a0,a1,a I J,c0,d I R,fD,b M O,gA,e Q B,aO,i I R,jI]),([P E K O,B1,D1,A6,A0,A4,G2,A3,E6,W0,S1,A2,E9,D4,R1],[a0,a1,a2,g E T,f E E,b6,n3,f8,jL,n2,l E Q,l F B,l R E,eQ,i J L,l R D,l I D,g0]),
([B1,W0,G2,A4,E9,D4,D1,A6,A0,A3,E6,S1,A2,L8],[a0,a1,a4,g I I,b D O,c0,b6,xO,jL,l R F,l E Q,i K G,i K J,jI,eQ,aO,fD,gA]),([W0,A4,F0,A3,A0,E6,E9,D4,A6,A2],[a0,a1,a9,a4,a3,b Q J,g I I,l Q S,b4,b6,v1,f F I,gS,c2,b7,f E S,dE,jL,hT,l E Q,l F B,l R G,j Q R,eG,j R D,j R M,f L F,e Q K,xF,f F J,a G B,wS,j G A,aO,eA,xO,jI,x0,i I R]),
([D4,E9,A0,F0,A3,E6,A6,A2,G4],[a0,a1,a9,a4,a3,a6,g I I,l Q S,i7,c0,b6,u6,v1,c2,g I K,l R B,eR,e9,jL,l R I,l O K,b Q K,fM,j F O,l L D,l L I,l M E,xO,b S J,b S T,g0,i F O,i G J,sJ,eQ,aO,fD,gA]),([D3,E6,A0,A3,A6,J5],[a0,a1,a8,a4,a7,a5,a6,a2,l Q M,b4,c0,t6,g J E,b2,l Q O,c9,g J A,c D E,h0,l Q S,l6,eR,l2,e8,cE,cG,o4,a O M,l R J,cI,i B T,j D L,i9,l L M,xO,eQ,i B O,j5,fD,sJ,e9,e O B,aO]),
([A4,L9,B7,X3,N G O R,E6],[a0,a8,a5,a2,d O E,i8,n0,d D M,f J Q,i B M]),([A2,X3,M5,D1,D2,O7,N D J K,G6,L9,V3,N E G L],[a0,a8,a9,a5,oI,d K F,j Q D,g F J,b L A,d J T,l2,wD,j K Q,rS,h F K,lO,j5,z2,h4,i T G]),
([L9,E7,G3,E6,A6,A0],[a0,a1,a8,a4,b0,a7,a5,a2,oI,e E J,t6,c7,w6,g J E,fB,b L A,g E T,l L M,g J A,l9,f S K,i E B,d M E,l F B,b I B,b I A,l R L,v0,d4,f M B,d2,i B M,i B R,i5,c K M,g K J,e S F,h I K,l R M,c8,cD,f3,wT,hS,rS,j K Q]),([A9,N O Q T,A0,V2,N G J Q,B8,K7,Y6],[j L K,j L T,l M K,h6])
]
private def rsB3 : List (List Lit × List Cid) := [
([G2,V2,E7,A1,A0,Y3,W5,P J Q T,I8,Y6,B8,M5],[a0,a1,a8,a4,b0,a5,b M O,b4,c7,b7,l9,f S E,f S Q,l E G,l R Q,hS,bE,i4,e K T,h O G,h O I,l M E,e0,cO,y9,h R E]),([V2,O6,E7,J5,A0,A1,Y3,W5,P J Q T,I8,Y6,M5,G6],[a1,a8,a9,a4,a3,b0,a7,a5,rS,c7,wQ,l R R,hK,v4,iK,l I Q,v1,q3,m7,c L B,h6,a D B,lR,l M K,g K J,f K A,o8,i D F,h J M,m8]),
([L0,P J Q T,A1,E7,D1,O6],[a8,a4,a3,a5,a J A,c7,a I T,q5,hK,q3,w7,nD,i4,a A T,wL]),([X3,I8,D1,J5,A0,Y3,E7,Y6,G6,I0,G3,Q2],[a1,a8,a4,a3,a7,a5,a2,c8,e1,c L T,cD,cA,b T A,f M B,d1,b S T,gS,z4,d2,hT,l R T,d T I,i5,vT,i D M,l R S,d R O,wT,i D O,e2,b1,f Q Q,z7,l4,gO,e K T,a I K,h O I]),
([F3,J0,I0,E7,Q2,I9,D4,U2],[a0,a1,a8,a4,a3,a7,a5,z6,dT,b4,e1,c L R,c L T,cD,hT,b7,d1,d2,i D M,i D O,vT,d T I,d R O,e2,i D J,b1,z7,c S E,gO,a R J,f L I,a R I,fG,e Q S,wL,g J K]),([L0,A1,A0,D1,D4,E7,A6],[a0,a1,a8,a4,a3,b0,a5,a6,a J A,e I S,b4,b6,c7,b2,a I T,f M T,cT,b7,q5,hK,f S J,v0,q3,w7,f M G,i4,wL,a A T,nD,z4,oQ,j1,l K F,f O J,e A L,d T O,h S K,i M M,e S O,c S E,a B K,g K I]),
([I0,D1,F2,A6,E7,J5,G3,D4,A0,B4],[a0,a1,a8,a4,a3,a7,a5,g I I,i7,u6,c8,e1,b R O,g J E,g I K,f3,l S D,d1,l9,cA,d M E,z6,a S R,fS,sR,l F B,l S B,z4,d2,i B F,sL,l S A,rS,d T I,i5,l L I,l R S,cO,l B F,l B G,l B I,l I D,b I E,i J G,b I F,c S D,i4,w7,h R G,hS,xD,j L T,fE,h6,l M K]),([N J Q T,V2,A0,J4,M4,F3,E7,W5,A6],[a0,a1,a8,a4,a3,a7,a5,l I D,c0,u6,c7,g J E,i J K,d1,sR,rS,b L Q,l B D,sL,l L D,l B F,cO,i J J,wD,xD,j L T,fE,h6,l M K]),
([J1,V2,Y2,J5,R6,W5,A0,N G K M,N G J Q,B8,K7,Y6,E7],[a8,a3,a5,c L B,c S R,h6,uS,b F M,f O I,a D B,a F S,l R Q,e A O,g K G,l E G,e O F,iK,lR,h A A,m8]),([V2,A2,A0,E7,W5,Y2,J5,A6],[a0,a1,a8,a9,a4,a3,b0,a7,a5,b B B,b4,t6,c7,wQ,g J E,f O D,f O I,h D K,d4,b A L,b7,g J A,v4,rS,q3,l F B,h0,a D T,d M E,nK,l2,sR,sG,l S F,sL,i D Q,f D T,f O L,l S G,j L T,v1,wD,wS,l E G,vD,h4,l M E,f D G,cO,i I T]),
([A1,Y2,A2,A0,S9,W5,V5,Y6,A6,N G K L,L7,B4],[a0,a1,a8,a3,a5,b4,c0,f3,d4,b7,j5,m7,a D T,bS,z2,h4,d B K,d B L,w7,j A A,wS,i T J,a R T,iK,l K F,e J G,h J K,h O S,d L R]),([B8,P D F L,A2,F3,J0],[a4,i D O,a G O,a G Q]),
([D2,D4,A0,A6,V5,B4,E7,J5,F2,G3],[a0,a1,a8,a4,a3,b0,a7,a5,a6,g I I,v0,b4,c7,b A Q,wQ,b R O,g J E,b2,f O D,f O E,f O I,d4,b7,q5,l6,v4,cA,q3,l F B,l S E,c J S,a D T,f D J,f D M,nK,d2,i B F,sR,i D M,d T I,m0,sL,d R O,i D J,l S I,i D K,l S J,lO,l S K,e2,b1,z7,f I A,hE,h F G,h F K,f G O,g I F,a D Q,a D R,d Q L,c R F,h E F,wS,i J M,f D T,l I D]),([N J Q T,N G K O,G4,A0,B7,F3,W5,A6],[a8,a5,l I D,d1,i J G,l B D,d D S,j O R]),
([F3,W5,A0,B7,E6,A4,D4,N K O S,A6,J0,P F G K],[a0,a1,a8,a4,a3,a5,z6,i D F,b4,cT,q5,i8,l9,sR,c2,e8,iK,j O D,b7,l S M,l F B,sL,nA,l E G,d D M,f D T,a B E,i F B,wS,j O T,h4,d D S,e Q B,i I Q]),([L0,O6,A0,D4,A3,P A E J,L7,A2],[a0,a1,vR,g O F,nK,cF,c2,b5,h D G,l K F,e E L])
]
private def rsB4 : List (List Lit × List Cid) := [
([E6,A6,A0,F2,A3,J5],[a0,a1,a8,a4,a3,b0,a5,a2,l R K,b6,fB,f8,wQ,c7,l R O,v4,q5,f I K,hK,l9,g I I,q3,qD,l S L,a D J,i8,n0,cL,nA,d D G,a B E,g K R,l R J,l S Q,d F J,z6,d2,d T I,l E I,l S O]),([B8,P E G L,N O Q T,A0,F3,J1,B3,O8],[i D R,fE,i1,l M K]),
([P J Q T,N O Q T,G6,A0,F3,A3,Q2,M0,D3,J5,D1],[a0,a1,a8,a4,a3,a7,a5,a6,c F G,fO,b4,a J M,g F F,gF,b2,u3,jA,b T O,b B S,b7,a G F,a B F,l6,f1,g0,e Q Q,cE,i D J,i L I,j1,j R D,b O A,i F L,u9,j I G,i F G,gR,l A A,l D M,l S S,d I E,yK,w8,e2,i K F,cJ,e Q S,h E Q]),([B6,P I R S,A0,N J Q T,M0,M3,D3,J9,G6],[a4,a3,a7,a6,w8,e2,b2,h E S,t4,g A I,l G O,l D J]),
([N J Q T,D4,F3,A0,A6,M0,F2],[a0,a1,a8,a4,a3,a7,a5,a6,z6,l I D,vE,fO,b4,c0,fS,g J E,gF,b2,u3,gL,jA,c2,b7,i J K,g F A,h0,e6,i J I,hF,f1,n1,j Q R,i D L,yK,e R Q,i D J,l G T,l B I,u2,e T G,d1,c J O,j G O,c K A,d I E,l T A,uB,i D R,i D K,i1,mT,j T B]),([B8,N I O Q,J5,M0,J1,F3,P E G L,L4],[a4,a6,i D R,uB,b2,i1,i D K,l A B,mT]),
([D4,F3,J5,A0,A3,A6,F2],[a0,a1,a4,a3,a7,a5,a6,z6,c F G,g I I,l S R,b4,g J E,b2,c2,a J M,gF,u3,gL,d E F,jA,l T B,c9,b7,a G F,a B F,b T O,l6,f1,g0,e Q Q,cE,i D J,i L I,d T I,j1,j R D,b O A,d2,i F L,u9,c7,i F G,j I G,l S T,b Q M,l A A,gR,f B O,qM,uE,l T D,qA,e2,g M J,g G T]),([L9,A4,A6,A0,N D F L,G3,Q5,B3],[a0,a1,a8,a4,a7,a5,a6,a2,d K G,e E J,i9,w6,g J E,b2,l L M,w8,e6,g A F,z3,i5,h9,t4,j D I,t1,c7,l9,d2,l F B,j3,f J Q,d G J,lM,dA,o0]),
([B6,Y6,N D F L,A4,D4,L0,F1,G6],[a0,a1,a8,a4,a3,a7,a5,a6,a2,w8,c0,cT,cA,e2,b2,b R S,b1,e6,b T G,mS,nK,c K S,c S M,h9,c2,a E G,b5,f J L,gB,f I A,a B O,lM,uT,t4,h F M,d T T,c J O,o0,b Q R,dA,f S E,d G J]),([G2,B4,A4,G8,W4,D4,A7],[a8,b5,f J L,lM,dA,o0]),
([S9,N I K R,A0,A4,G8,W4,D4,A7,Y6,B7,U4],[a5,hM,f S E,g A Q,d G J,l T I,b M Q,l K F,oD,d T O]),([S3,G8,A4,W4,L0,A0,N I K R,B7],[a0,a1,a8,a3,a5,b4,j1,hK,b7,f R M,q3,aF,d T O,l K F,vR,f K A,lM,dA,o0]),
([G8,W4,A4,A0,D4,L0,B7,Y6,U4,N J O R,Q5],[a1,a8,a4,a3,a5,cT,hK,q3,nK,f F O,c2,j G M,j G Q,l T J,l T K,g E E,l T I,l D M,d G O]),([E7,X7,L0,D4,A3,A0,A6,A4,U4,Q5,N D F L],[a0,a1,a8,a4,a3,b0,a5,a6,g E O,g G D,t1,g2,c7,b A M,eM,b T J,a M L,hK,f S J,l T L,a M S,q3,h9,oK,d F B,g D D,mS,g B J,b E J,j1,l K F,f R M,e A L,aF,d T O,i M O,i O A,lE,f K I,eB,oR,tF,g O R,dA,h Q K,o0,e0,hR]),
([F7,S3,A6,A0,L0,Y4,B4,A4,O0,W4,E2,D4],[a0,a1,a8,a4,a3,a6,a2,b4,h9,g2,cT,hF,h D M,j1,b2,b7,b B Q,c2,a O Q,i I A,d6,g D D,dA,o0,e J G,e K D,h I T,h J A,q3,g B J,l K F,d T O,h Q K,i M M,e0,lE,hR,oR]),([G2,M0,S0,A0,B8,D3,D4,F2,Q2,L0],[a0,a1,a4,a6,a2,b4,c0,gF,b2,u3,n3,b7,a B F,e6,f1,n2,mS,mO,c2,h9,j R D,g E E,g E G,e R Q,vA,i1,j T B,l M K,mT,g A I])
]
private def rsB5 : List (List Lit × List Cid) := [
([U9,J5,S3,N I K M,B8,D3],[a9,a3,a5,e F I,vA,v1,j D O,i1,hD,lR]),([G8,M0,A0,R9,V6,F1,J5,D3,J1,N K O T,Y4,D4],[a0,a1,a8,a3,a7,a5,a6,b4,gF,h2,hL,b7,e R M,e R Q,e R R,mA,f1,l O D,q3,f T T,l F G,l G L,hK,b M K,e F F,v3,b M J,l M K,mT,e M F,i G T,i K Q,l D K,yK]),
([P O Q T,P I J O,D8,D0,X1,K2,A2,U1,E2],[a0,a1,a8,f E L,e M F,g2,h I T,g T J,cR,iL,lK]),([N J O Q,D0,A6,A0,R0,U3,S3,D8,X1,K2,A2,E2],[a0,a1,a8,a3,b0,a6,a2,c L M,c0,e A O,q3,y4,g M K,e6,g D D,i I A,l T T,l K F,e E L,i M O,j J G,q2,lE,c T B,g T L,g M Q,c I B]),
([A6,F2,A3,A0,A5],[a0,a1,a9,a4,a3,a7,a5,a6,a2,b4,c0,t6,e E A,g J E,b2,f8,b7,g J A,g J B,cA,e6,eR,rF,l O G,l S R,nJ,gF,h2,f1,u3,jA,wK,a B F,cT,f T T,l T F,e F E,g I I,l T E,a O Q,a R D,g E O,g D D,g D R,b T J,b F I,j J F,u9,l T G,l T M,uB,l T Q,b1,j1,v1,l T R,e T A,f I Q,g A B,l T S,h9,d F B,g A T,e E F,lR,i1,f T E,v3,m A A,b E J,g B J,l K F,e E L,i M O,q2,e R B,h J B,l T O,cR,aF,lK,j J E,iL,rE,g T K]),([E3,W5,N K R S,A3,A0,W3,R9,J5,J1,D4,I9,N L R S,D0],[a0,a1,a4,a3,a7,a5,a6,a2,a L I,cR,e E L,b4,c0,fB,b2,f8,a L G,d I E,c9,b7,e6,l6,f1,aF,cE,e T A,f I Q,f T T,g A B,f R M,j D O,e F E,v3,c J O,lK,j I J,j I S,l T S,iL,a Q D,h9,a Q F,g D E,i O A,j J J,e M J,rE,a F Q,g T K]),
([F7,B4,W5,B8,A9,A3,A0,Y9],[a0,a1,a8,a4,a3,a6,a2,b4,h9,g2,h D M,c9,b7,g G I,j I T,i E M,i F I,i O A,c I S,c O A,g D E,eB,f K J,a B S,g O R,a F O,h J G,h J I,dA,d T O,o0,hR,g O K,e0,h Q L]),([R0,G8,A0,A3,Y9],[a0,a1,a4,a6,a2,c0,b2,aM,e6,f O A,i O A]),
([P E Q R,I8,B8,A9,P B F J,B0,G8,A0,B4,P B L M,P A L M,A3],[a1,a8,a3,a5,a2,c E K,eB,f K J,f O A,dB,f8,i O O,h A J,a T R,a J I,c K S,a T T,g T E,h I T,h J B,a B T,q3,o0,g Q A,z2,vA,c2,d4,a B Q,v0,lM]),([N D E O,A1,A3,A0,W6,P D G K,P I K R,N K R S,P G K O,Y2,P B L M,B8],[a8,a9,a5,a L K,h I L,g T E,f Q M,d4,a I F,d L R,bS,sG,h Q A,i J R,g Q D,xF]),
([A2,A1,P I K R,P D E O],[a0,a1,a3,e J G,b4,c0,i K R,b7,j5,h4]),([A1,E7,U7,A3,A0,J0,Q2,I9,D4,U2,P I K R,W6,P D G K,N K R S,P G K O,P B L M,B8],[a0,a1,a8,a4,a3,a5,a6,b4,b6,b T K,b2,b7,i M R,c S E,f1,e J S,v0,d4,m A I,m A J,l S B,a I T,y0,h S Q,w7,e S Q,i4,a B L,wL,g K I]),
([E7,I8,J0,B8,A3,A0,Q2,I9,D4,U2,W6,P D G K,N K R S,P G K O,P B L M,B0,W5],[a8,a4,a3,a5,c7,hK,f R M,q3,e E T,d T O,m A K,c8,o0,t1,cL,l S K,d4,nK]),([I8,N K R S,Y1,B4,B0,B8,A0,J1,W5,P G K O,A3,Q2,I9,D4,U2],[a0,a1,a8,a4,a3,b0,a7,a6,c L O,c T L,h6,i1,m3,e E L,b4,b6,h D M,b2,g F R,m A E,b7,v4,nL,m7,c S M,m A G,m A L,f O Q,t4,vA,l Q F,i O D,e E T,f Q J,h I T,l F G,e F F,f Q L,f T T,d T O,f1,m A J,f E S,e9]),
([F3,B7,N G K L,B8,J0,P G K O,B5],[a8,a4,a5,i D F,c8,d D G,l S K,i8,lO]),([W6,L7,A0,D4,A3,O6,N G K L,B8,J0,P G K O,B5,A9,P I K R,U7],[a0,a1,a8,a4,a5,a6,b4,c0,b6,c8,b2,b7,e6,i M R,i O D,f1,vA,c7,m A O,nK,l S Q,d4,g K R,nA])
]
private def rsB6 : List (List Lit × List Cid) := [
([S3,B0,A0,A3],[a0,a1,a8,a9,a4,a3,a7,a5,a6,c E K,e E I,b4,u6,c B D,iK,j1,v1,l I T,c B G,l J E,i7,b7,l J D,o1,cA,x9,c B J,tO,g F K,l I Q,e E L,d J L,h6,i1,b F R,h F Q,m A D,m A E,m A M,nL,f3,f G D,f G G,dA,c K S,q3,e E T,d T O,m A Q,eB,f K J,g Q A,h A I,vA,m A O,c7]),([P G K O,Y1,B0,D3,B8,P F G K,F3,A3,A0,A4,P E G K,G0],[a0,a1,a9,a4,a3,a6,j8,a Q O,iI,b4,c0,b6,fS,b2,i E O,eI,a Q M,f F T,c9,b7,e6,g D E,dR,b I J,l6,j J O,mS,c I T,e F J,l J G,h9,mO,d O S,e R Q,f1,vA,e R I,i1,eG]),
([N F I K,S7,Q8,A3,A0,A4,K3,F2,J0,B8],[a0,a1,j D D,b4,b6,b7,f1,dE,jL,j Q S,l E I,iF,d F F,h A Q]),([W6,J0,F6,F2,K3,A5,D8,L8,A2,D1,O6,A4,A3,A0,B8],[a0,a1,a4,a6,a2,b D O,m A B,g G M,b4,o4,d A A,f8,i9,tO,c9,i1,l6,j I M,jD,cE,i O E,m A T,f F F,f I R,z0,n7,v3,a F O,g0,g O D,sD,l G Q,vE,cF,i R T,j K A,h D B,b O D,mI,j2,l D O,i L K]),
([J0,F6,A0,A4,F2,B8,A3,A5,D8,A2,F3],[a0,a1,a9,a4,a6,a2,g G M,m A B,d J Q,b4,t2,rT,o4,x5,aJ,b2,j D F,f8,tO,j8,c9,d A M,uB,i1,l6,m A S,i D K,j I M,cE,e B A,b D O,i9,jD,z6,z4,c2,m B A,e R D,a J D,z0,i F L,m A T]),([N F I K,R1,D8,A4,B0,A3,A0,F2,K3,U6],[a0,a1,a4,a2,j8,b4,b6,o4,aL,b7,j D B,f1,b O B,dE,jL,n0,b M B,j Q S,qD,l E Q,xF,f K B,iF,wS,a G D,h4,aO,g Q I,jI,nM]),
([E6,F0,A3,A0,K3,F3,B0,G9,U6,F2,E9,A4,Q5],[a0,a1,a6,a2,j8,f F F,f F G,eF,h8,c0,j D E,f8,a G D,a K B,l F E,jD,iF,mK,c D L,j D K,fM,z6,gA,h D J,c2,fD,cF,eQ,g O D,i K A]),([F6,B8,F2,F3,A2,A3,A0,A4,D8,A5],[a0,a1,a9,a4,a6,a2,d J Q,m A B,m B B,t2,g I O,rT,o4,x5,aL,aJ,b2,f8,j8,xO,tO,d A M,bL,h6,m A S,wG,e B A,m B D,mO,m B E,nJ,u3,d F K,i9,jD,j S T,z6,z0,vE,c2,g0]),
([B8,A4,F2,A2,A3,A0,F3,D8,A5],[a4,a6,m B F,c7,b2,j D M,vA,gE,a O R]),([Q3,A9,B5,F3,M8,D8,F2,X7,D5,A3,A0],[a0,a1,a4,a7,a6,a2,dR,c0,c7,aL,b2,rA,a R E,e6,t4,a O I,a O O,e R O,f I T,z3,g D E,a O M,hF,v3,nO,j J S,y8,e E O,d I G,a S R,g S O,h E J,o0]),
([A9,M0,D8,Q5,A3,A0,A8,D5,F2,B5,F3,M8],[a0,a1,a4,a7,a6,a2,c0,c7,w9,nJ,gF,b2,f8,wK,m B I,e6,iL,z0,cJ,i F I,j R G,t4,iO,g I B,g I F,rA,g R O,b R A,sK,xF,v3,b R G,g S S,yK,bM,i K K]),([M0,Q5,B0,F2,B6,D8,A3,A0,B5,F3],[a0,a4,a3,a7,a6,a2,x9,e2,b2,gL,f8,g G B,b K Q,m B J,qA,gK,nG,nO,j R F,g A F]),
([Q5,B6,A0,B0,F2,D8,A3,B5,F3],[a0,a1,a4,a3,a7,a5,a6,a2,x9,m B K,h8,c0,rT,o4,c7,e2,n4,f8,a K B,cG,e9,dE,f F F,mK,n0,eF,j R G,a G D,iO,iF,uT,t4,jK,qA,nO,nG,e O B,f J Q,nQ,fD,i B E,yA]),([D8,B5,A3,A0,F2,F3,A5],[a0,a1,a4,a3,a7,a6,a2,m A B,b4,c0,b6,rT,c8,o4,c7,f8,b7,cG,e9,m B G,n4,e2,aQ,f1,d O K,dE,jL,n0,z7,qD,j B J,qA,gK,nG,g I B,nO,rK,f J Q,b O S,i B E,f F L,j G G,d A G,wT,lI,g R R,aO,f J D,e O B,h4,fD]),
([B6,F6,E6,F2,B7,B5],[a0,a1,a8,a4,a7,a5,a2,n6,gK,b6,c8,e8,nO,oS,f J Q,d4,n0,e9]),([D3,N F G M,E6,F2,A3,A0,B0,A2,F3,B7],[a0,a1,a8,a5,a6,a2,i D G,b6,t6,e8,d1,nG,d7,oS,dR,d4,nQ,wB,d Q B,g K R,vF,j3])
]
private def rsB7 : List (List Lit × List Cid) := [
([X3,P E G L,E7,A2,B0,A3,A0,N I J T,F2,K3,O8,P F M O,P D F M,D1,M5,J8],[a0,a1,j8,qD,rK,l B E,f G S,b4,t6,b O S,f D T,h I E,b7,b M A,wS,l E M,h4,c D L,f D I,cO,i J D]),([G7,P F M O,G2,P D F M,A2,P E I Q,M5,J8,A3,A0,P G L R,P E G L],[a0,a1,jE,b4,iF,b7,h A K,h A S,h4,h I E,wS]),
([F6,N F I K,F2,A3,A0,B0,B5,F3,B7],[a0,a1,a8,a9,a4,a5,a2,j8,b4,t6,u6,c8,c T S,d1,l9,f8,b7,h0,qD,d O K,f1,l2,m B O,wD,bL,d S S,wG,i D I,m B Q,dM,m9,d M B,g J I,g K S,i8,d4,l J G,tS,oS,m B R,vF,l L I,d M F,cO,i B R,i J D,m B S,f A B,f D T,j Q S,vE,d O J]),([Q3,D4,A3,A9,N G K L,A0,B8,O6,B5,P I K R,Y1,B0,O8,B3,W5,D1],[a2,dR,a F O,j8,j Q S,eG,f K J,n3,e B A,h6,b L O,m A Q,e E T]),
([B8,A9,B5,F3,A3,A0,B7,B0,B3,F2,X6],[a0,a1,a8,a9,a4,b0,a5,i D R,f T E,j8,g G O,j K Q,i9,b4,c8,i D E,hM,q5,d1,l9,sR,b A Q,tO,z6,b7,j K T,h0,l E I,qD,z8,l6,z4,c2,l2,c B J,b M T,c J S,qS,sG,m D A,sS,i F L,eI,wS,j M A,d R S,uG,h4,h6,j Q S,b J M,l S K,xF,lO,g Q I,i8,i J A,d D S]),([N E I K,N B J Q,B5,N G I Q,V5,F2,O1,B0,Q4,A9,N I K M,B7],[a8,a4,a5,d K B,d B D,i A R,i A O,c8,b B M,d D K,l2,h A K,d M T,i8,tE,i J E,lO,j M B,h F R,d S K]),
([O2,N D I M,B5,B0,N G I Q,V5,Q4,B7,E8,A9,F2],[a8,a4,a7,a5,d K B,c8,g I B,l9,l2,i A S,i B D,l E R,d D K,tE,i8,j M B,lO,d S K,h I I]),([N B J Q,G7,A8,Q4,B5,B0,V5,B7,A9,F2,O1,M5],[a4,a7,a5,a2,wG,c8,cJ,f S B,sS,d7,j R R,xD,m D D,a R L,h B D,a R K,h A L,h E Q,h E R,o0,iL,h A T,jF,d I G,sK,g S L,u4]),
([G7,M5,B5,B0,B7,A9,F2,L8,D5,A3,A0,A8],[a1,a8,a4,a7,a5,a2,c8,n9,d1,l9,sS,d7,gM,qD,z4,j M D,a D S,m D F,a E T,iF,f I J,vG,rA,h S T,d Q I,i A S,nO,jF,rL,a L T,g J I,f G S]),([N F I K,B5,F2,A3,A0,B0,B7,F3],[a0,a1,a8,a4,a3,a7,a5,a2,j8,m B T,b B Q,b4,c8,q5,d1,f8,i3,b E E,b7,d O K,l6,f1,gM,oD,c J S,fB,f S B,i D M,xD,b D I,m D B,e2,x9,m D G,aG,dR,vG,d Q I,g E S,nO,f E G,l B E,h E Q,f D T,o0,c2,dA,f J Q]),
([O2,A9,B5,B7,G3,Q5,F2],[a8,a7,a5,a2,g E S,g I B,nO,hM,l9,yL,g A F,l E R,i5,c L F,oM,d2,g J M,f J Q,f I E,dA,h F M,o0]),([A7,S0,B0,O8,B3,A3,A0,F3],[a0,a2,z6,d7,i9,dR,x9,vG]),
([A9,B7,A0,B0,A3,F3,B5,F2],[a1,a8,a5,a2,j8,m D I,hM,f R F,d1,f8,mO,m D J,e E O,a S R,i B F,xD,jK,m D K,w2,d2,i5,j K Q,z0,x9,f A B,vG]),([E8,P E G L,F2,A2,Q5,N I K O,G3,B7],[a1,a5,c2,d K M,e8,hM,d2,d T J,i5,g A F,z0,vF,f D T,d M F,vE,i B R]),
([B5,F3,F2,A3,A0,A5],[a0,a1,a8,a4,a5,a6,a2,m A B,iB,b6,t6,c8,b2,f8,j8,d1,m D I,m D L,h0,mO,l2,wD,m D M,d7,oS,dR,d4,e9,m9,i D G,nG,nQ,gL,d Q B,n0,vF,f J Q]),([D1,F6,B7,B0,F3,J3,A1,F2,A7],[a0,a1,a8,a5,a6,a2,f9,t6,d1,f M B,j7,vF,hQ,d Q B,i4,nQ,bE,nG,i D G])
]
private def rsB8 : List (List Lit × List Cid) := [
([F6,B7,A1,B0,F3,A7,F2,A3,A0],[a0,a1,a8,a9,a7,a5,a6,a2,qQ,g2,t6,d1,d7,oT,a T J,aG,dR,m D Q,c M I,d4,qG,m9,i D G,nG,nQ,gL,d Q B,m B Q,vF,i D I,j3,wG,hR,bL,yG,n4,h E R]),([B7,A7,A1,F2,B0,A3,A0,F3],[a1,a8,b0,a7,a5,a6,a2,qQ,z6,m D R,a M L,d1,f S K,a T J,j K R,yL,i B I,n4,m D K,jK,nO,j3,f M B,z3,d4,h9,v0,lM]),
([A9,A7,A0,B0,A3,F3,A1,F2],[a0,a1,a8,a4,a7,a6,a2,qQ,z6,m D S,c0,i E A,b2,d7,a T J,e1,c7,e6,aG,dR,q9,j B L,t4,qG,i9,e T D,z3,x9,lK,nO,cR,h E O,jK,j Q Q,vG,i O A,h L S,xE]),([P I J Q,F6,F3,F2,A7,A1,D8],[a0,a1,a8,a4,a7,a5,a6,a2,z6,d J Q,m5,g2,b6,t6,o4,e1,j F A,b2,q9,y6,bT,a O A,u2,lK,cR,h L S,e J M,j A I,vF,nO,d Q B,gK,h G G,i9,c O S]),
([N K Q T,J2,F3,F2,A3,A0,D8,A5,L9,J3,O8,F6],[a0,a1,a8,a7,a5,a6,c M I,m A B,t6,nO,d4,vF,gK,d Q B,m B F,nQ,a E E,nG,hS,h G E]),([A7,F3,F2,A3,A0,A5],[a0,a1,a9,a4,a7,a6,a2,qQ,z6,m A B,m D O,g2,c0,b2,d7,oT,a T J,m D S,m D T,e6,aG,dR,o4,e1,c7,aL,m E A,bT,qG,m E B,j3,z3,hR,j D J,j D K,nG,wG,nQ,bL,yG,n4,h E R]),
([B3,N G L R,F6,B0,N I J T,A0,G3,I2,V4,G7,I3],[jD,i G I,i1,yA,zI,tO,j R F,l E Q,nG,j O L,b J Q]),([X3,F6,A2,A3,A0,G7,B0,F2,G9,A1,D3,N E J T],[a0,a1,a8,a9,a4,a7,a6,a2,j8,a A R,dB,b4,c0,b6,q9,b2,d7,f8,i3,c9,b7,j5,eO,i T B,w2,g J F,l6,h4,a B A,eS,aD,i T G,e O B,i T F,d I R,g R S,j I J,j I K,m E E,eQ,d G E,n4,f3,bL,f7,wG,h G R,eJ,c D L,fM,i K A,xF,a D I,g Q D,g L E,h Q F,c O S]),
([F6,D8,A0,F2,F3,A3,A5],[a0,a1,a9,a4,a7,a6,a2,d J Q,m A B,iB,m E D,b4,c0,u6,e1,aL,b2,f8,j8,c2,c9,b7,j5,bS,z2,l6,h4,dB,m E F,wS,l L I,nO,fM,tO,gK,i1,bL,m B F,wG,c O B,j D B,a K E,z0,jD,eQ,i K A,xF,a D I,g Q D,g L E,h Q F,c O S]),([D8,F3,A0,F2,A3,A5],[a0,a1,a4,a3,a7,a6,a2,m A B,iB,m E D,m2,b4,c0,e1,c7,fS,b2,f8,c2,b7,j5,q9,e6,bS,h4,i F I,i F J,i D S,t4,vA,j B J,g I B,e2,x9,z0,xB,cJ,j R G,eD,g L K,jK,lK,h E O,cR]),
([A2,D5,A1,F2,E7,V5,M5,A8,B7,D1],[a0,a1,a7,a5,bS,z2,b4,c0,b6,hM,sS,cJ,b7,j5,z0,j M D,h4,d B L,f1,i T G,a R K,e J S,nO,qG,v0,nF,h E K]),([X9,G7,I0,A3,A0,M5,A8,D5,B7,J4],[a8,a9,a4,a7,a5,g G R,jK,cD,d1,bL,u4,z7,vG,fT,eT,f R E,gO,jG]),
([G7,B6,A1,B0,A9,E8,B7,F2,A3,A0],[a0,a1,a8,a4,a3,a7,a5,a2,x9,b4,c2,e8,e2,l9,d2,sS,f8,b7,cJ,qD,i5,aF,yL,j M D,m E J,f3,cD,gD,m E K,i F Q,g I B,nO,i A S,wT,rL,b F A,g K J,d S K,e S F,j M B,h F M,iR]),([B6,A9,F2,K7,E8,B7,A3,A0,B0,A1],[a1,a8,a3,a7,a5,a2,x9,m E L,c2,e2,d1,d2,f8,dR,a J D,z7,i5,vG,rA,a J B,b F T,b G Q,i A S,jK,c S B,nO,i4,l B E,e K T]),
([J3,B8,B4,B0,I8,A0,Y1,W5,N K R S,A3,D4,U2,O8,B3],[c E D,j Q S,eG,c E E,e B A,m A M]),([A9,F3,A1,A3,A0,B0,F2,E8,B7],[a0,a1,a8,a4,b0,a7,a5,a2,j8,gS,b4,w2,c0,i A G,d1,l9,d2,sR,f8,i3,i A L,b7,qD,z8,m E M,i5,aF,g G O,j K Q,j K R,j K S,gM,f3,tO,b M T,f S B,l E L,xD,m E O,f A B,sS,wS,j M A,h4,h6,j5,i D O,cD])
]
private def rsB9 : List (List Lit × List Cid) := [
([I0,N A J Q,V5,A1,M3,E7,B0,K3,N D J R,N I J T,F2,P F M O,N D J Q,M5,P B F G],[a0,a1,a4,a3,a5,a2,b4,gD,c B D,fG,a M F,b7,jG,h D T,i B K,i B L,h O I,l E M,e0,c D L,g Q E,cO,h R F]),([Q6,E7,A0,M3,M5,A3,A1,D1,B0,K3,N I J T,F2,P F M O,P B F G],[a0,a1,a8,a5,xF,f R E,l I G,qD,b4,c0,u6,i4,b7,l8,m E R,j5,z2,g Q D,h4,dB,i T G,h Q B,l L I,cO]),
([A2,E7,A0,M5,J3,F6,A1,D1],[a0,a1,a8,a5,a6,dM,uS,bS,z2,b4,c0,u6,f A L,b7,j5,eG,h4,eQ,i T G,i K A,l L I,fM]),([F3,F2,A0,A3,A5],[a0,a1,a8,a9,a4,a5,a2,m A B,m D O,m E D,m E I,b4,f8,c2,d1,l9,d2,e8,m E Q,b7,i5,bE,n6,d M B,aF,i4,bL,l J G,f3,d S S,hS,m E S,j Q S,m E T,d T J,gD,fG,i B K,i B Q,jG,vE,e K T]),
([M5,I0,F2,L0,A3,A0,B0],[a0,a1,a8,a4,a5,a6,a2,j8,b4,b6,t6,c8,e1,c L R,jJ,b M O,n3,b7,hK,d1,y7,oD,f S E,yB,e E T,c S T,z8,dR,lS,a J A,a J D,iS,y0,h S Q,a I T,f O A,b L R,e L E,e S Q,w7,i M T,i O D,h A D,a B L,i4,c S L,iQ,z4,g K I,g O I,oQ,f M B,wL,vF,j D J,d Q B,nG,nQ]),([D1,D3,J3,B7,B0,F2,A7,G2],[a0,a1,a8,a5,a6,a2,f9,oQ,t6,d1,f M B,e E K,vF,jM,d Q B,i E D,nQ,nG]),
([D3,I0,A0,J3,A3,B0,F2,A7],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,j8,b4,g2,b6,cT,e1,q9,c9,d1,f S K,yM,c O A,c T B,a E A,a I G,lT,lS,l4,c M F,c S F,c S I,sO,c I B,eG,g D Q,uQ,c T E,uA,f T E,i M Q,e2,e R D,f Q Q,aM,t4]),([I0,B0,F2,L0,A3,A0],[a0,a1,a8,a4,b0,a5,a2,j8,m F B,b6,cT,c8,e1,c L R,f8,n3,hK,f S K,i5,yB,e E T,d2,dR,m F E,v0,d4,h D R,h D S,a J D,oQ,f M B,h M O,h S Q,hQ,f O A,e A K,l D G,e S Q,i4,jM,a B L,wL,i E B,g K I,z8,c S L,i M T]),
([N B D J,A1,O8,B0,F2,A4,J3,A9,V3,G2,D0],[a1,a4,a7,a6,a2,a E G,d K I,c T B,b2,c S M,c S O,a E K,e6,x3,cR,a O O,mS,z3,e K B,e A K,j K R,nO,g B S,x9,aS,vG,h F E,jK]),([X9,O7,P A B F,N D J K,D0,A8,Q4,D9,M8],[a0,a4,a5,a6,a2,d I G,jK,e E O,d K F,b2,h F L,uT,e6,cR,e M Q,rQ,g S T]),
([X3,A1,A4,A7],[a0,a1,a4,a6,a2,c0,b2,j3,e6,lM,z3,h9]),([J9,X9,O8,J3,B0,A9,V3,A7,K3,A4,A1],[a1,a3,a7,a5,h9,c B D,lM,e T J,b5,uT,j K R,jK,x9,vG]),
([A1,D0,U3,J3,O8,B0,A9,V3,G2,A7,K3,A4,F2],[a0,a4,a3,a7,a5,a6,a2,wO,d K I,j Q S,sB,m F J,m F G,b2,b M E,nO,hQ,e6,b K Q,m F K,e M Q,g A T,mS,a F T,j K R,e2,x9,vG,aT,m F I,b A J,j J S]),([R0,J8,A0,A3,V4,J3,B0,A9,B7,B5,F2,X7],[a0,a1,a8,a3,b0,a5,a2,j8,m D L,b B Q,d B A,c T J,a M L,hM,f R F,d1,e R O,f S K,g G G,a R D,a E L,mS,m D J,j K R,e E O,e2,x9,f I G,rQ,vG,a K Q,a R S,sK,d F T,a O E,g T A,i O F,h A J,f K J]),
([L9,D7,A7,F2,J3,O8,B0,J9,A9,V3],[a8,a7,a5,a2,j K R,w6,x9,uT,vG,oM,jK,dA,nO,f J Q]),([E7,J3,A3,A0,A7,F2,B0,V4,U3,G4],[a1,a8,a4,b0,a5,a6,a2,j8,cL,nA,v0,m9,c7,wQ,b A I,t1,wK,hK,d1,f S K,v4,e E T,d D G,f S S,e B A,j Q S,m F L,o0,iL,m F M,h9,m F O,b S E,g E G,i O J,l T I,g E L,b O E,eB,b Q B,g O O,d G O,j G R])
]
private def rsB10 : List (List Lit × List Cid) := [
([A9,U9,B0,D3,J9,A7],[a3,a7,vA,t4,e2,gB]),([A4,D4,D3,A7,J3,A3,A0,B0,N K O S],[a0,a1,a4,a7,a6,a2,j8,c B J,b4,c0,b6,b2,n3,f J L,b7,e6,n0,mS,nJ,gF,f1,u3,h9,mO,e R Q,g J O,e F J,j S T,m F R,f5,i O J,d F K,e M J,h A E,j I B,i1,c A S,c A T]),
([B1,D4,A1,A3,A0,A7,J3,B0],[a0,a1,a9,a6,j8,g2,b6,e E D,c S F,d O S,b5,oQ,l J G,hR,lT,b S G,i O J,c O S,g E L,xE,eB,hJ,i6,fM,l4,h R K,g O L]),([O8,F6,G3,G2,A0,L0,D3,J9,D2,B0,J3,B3,L4],[eG,nQ,yJ,i1,nG,b K F,tO,b J Q,j O Q]),
([F6,D4,L0,B0,A2,A3,A0,D3,D2,L4],[a0,a1,a8,a9,a7,a5,a6,a2,j8,l Q J,b4,g2,b6,b R O,h2,f8,n3,d7,b5,f D J,i I G,c9,y2,f O T,dR,g K R,d4,l6,f Q F,e E T,e9,c I T,b T I,e J G,m F T,h I R,m G A,f Q A,vB,l I A,xE,e J M,zK,i O J,eK,i O I,l J G,d R B,mI,l K G]),([D4,L0,B0,A3,A0,F2],[a0,a1,a8,a4,a5,a6,a2,j8,m F F,g2,c0,e E D,b2,n3,e6,yB,nK,mS,a O S,dR,a I G,c2,d4,h9,g D E,g E G,m F Q,c A B,m F S,d Q B,m G B,t4,m F R,l Q D,a K T]),
([D2,R0,L0,F2,A0,A2,U7,A3,G4],[a0,a1,a6,a2,e9,b B Q,g2,h2,g G G,y2,a K F,i K O,aM,nL,a K M,qG,e J M,e E L,hQ,j A M,j A Q,c Q F,h O Q]),([J4,R0,A0,A3,J3,D5,P A G M,X9],[a0,a1,a8,a4,a6,a D G,jK,c0,b2,j Q Q,vG,e6,g Q B,i O A,eB]),
([A9,L0,A0,A3,F2,B0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,j8,m F F,m G D,g2,c0,b2,n3,a S J,oI,w6,e E K,a R D,h0,e6,yB,nK,e E T,b K S,a Q L,a O L,a O S,dR,a I G,d4,g B S,g D E,m F Q,q9,b B F,t4,j D T,z3,m G E,e2,x9,nO,mK,j J S,e E O,hI,c L L,d I G,rQ,m G F,a K R,a Q K,h F A,d F T,a O E,c J E,i O F,g M I,eB,g O T]),([R0,L9,F6,F2,L0,A0,A2,U7,A3,G4],[a0,a4,a7,a6,a2,m G E,d I O,d K G,b2,mK,e6,y2,z3,u3,nO,i9,gK]),
([B8,A4,A0,L0,G4,A3,L9,J9,B0],[a0,a9,a6,a2,a S J,b E F,d O E,i9,f8,d R L,u3,bL,n0,wG,h B E,vI,j D K,cF,wB,a B D,g K F]),([A4,F2,A0,L0,A3,B0],[a0,a1,a8,a7,a5,a6,a2,j8,m F F,m G D,m G G,b6,i8,n3,a S J,oI,m9,yB,e E T,q9,dR,m G I,j D J,m G J,nG,c6,gK,aA,nO,b T A,f J Q,b S T,n0,f B D,gL,nQ]),
([F2,A3,A0,A5],[a0,a1,a8,a9,a7,a5,a6,a2,m A B,m F A,g2,f8,j8,m F F,m G D,m G G,m G K,n3,a S J,oI,yB,nK,e E T,aG,dR,d4,e9,v0,c M O,m G E,qG,q9,j D J,j D K,nG,wG,bL,c6,n4,gK,aA,g E S,nO,h E R,b T A,j3,b S T,hR,f B D,yG,nQ]),([X3,G5,J3,B3,I3,A1,P B G I,A7],[a0,a1,a8,a2,g2,b T A,j3,f M B,j A K,b S T,hR,lS,f K K,e J M,nQ,h M D,yG]),
([G4,B6,P E J R,A0,A3,J3,A7,N I J R,R2,J9,L9,D2],[a0,a1,a8,a4,a7,a5,a6,sF,wF,oL,e9,v0,d I O,d O E,w6,j B G,h2,n4,dQ,i3,f5,j D J,t4,g J F,nG,xG,c6,c T D,eS,aA,sO,m G M,l L L,i1,eG,y6,d1,g O J,vB,e1,e S Q,e J M,h S R,iD,yG,j S O]),([B6,L9,L0,A0,A3,J9,R2,D2],[a0,a8,a4,a3,a7,a5,a6,a2,a S J,b E F,d J S,oL,sF,d O E,e2,w6,b2,n4,d7,f5,d R M,yD,uT,a O S,dR,a T D,g D E,j J I,m G O,f O E,d4,eG,vG,f9,a J D,bT,oS,f M B,h I J,h M O,h S Q,bI,f O A,o4,c8,l L L,e S Q,hQ,t9,i1,a B L,i4,i M S,i B I,aT,wL,g K I])
]
private def rsB11 : List (List Lit × List Cid) := [
([L9,L0,A0,A3,D2,J9,R2],[a0,a8,a9,a4,a5,a6,a2,a S J,b E F,sF,m G Q,d O E,f8,dQ,d R M,i9,bL,c S F,wG,j D K,c M O,d4,oS,h I J,h M O,h S Q,c8,e S Q,hQ,a B L,i4,g K I,c G O]),([I0,B1,A3,A0,D4,L0,B0,P B G I],[a8,a4,a5,a6,a2,j8,lS,c8,j B K,n3,l Q A,a J A,xD,a I T,bE,w7,i4]),
([B1,D4,D2,A3,A0,B0,L0,D0],[a1,a8,a5,a2,j8,vQ,n3,m G S,yB,nK,dR,c2,d4,m F T,e9]),([B8,A2,D2,A0,J9,B0,D4,A3,L0],[a1,a8,a5,a6,a2,j8,j B G,h2,n3,m G T,nK,hG,d4,v0,m G B,t4,j D M,l Q D,a K L]),
([A2,L0,A0,A3,D2,J9,R2],[a0,a1,a8,a7,a5,a6,a2,sF,m G R,b6,j B G,h2,dQ,b R O,j8,m G T,m I A,n3,x9,e G O,yB,nK,c A O,l F Q,l J I,dR,c2,d4,b S E,rA,i O J,v0,g E L,f E M,t4,c A S,vB,i1,eG]),([F6,D4,G2,D0,I0,J1],[c T E,uS,sO,l Q A]),
([N B G I,A9,B0,D2,J9,D4,R2,B7,G2],[a0,a1,a8,a5,a6,a2,b4,c S M,a F R,n3,b7,c G R,c S T,e M R,d2,oQ,m F R,d4,v0]),([L0,D2,A0,A3,J9,R2],[a1,a8,a4,a5,a2,sF,m G R,m I B,j B G,dQ,e1,j8,m G T,hK,d1,n3,e E T,yB,dR,eG,m I D,m I E,lS,oQ,h S Q,w2,e S Q,g O G]),
([B6,P F L O,R1,J3,E8,B0],[a7,b F B,x9,wT,rA]),([B8,J1,N O R T,A0,F3,R1,G3],[c D D,i D O,l M L,h6]),
([J3,J1,A1,I8,P J M R,A0,K7,A9,I9,E8,R1,B7,B0,B6],[a8,a7,a5,a2,x9,m I G,d1,w9,rA,d S K,vG,i A S,wT,nQ,b G Q,h6,b G L,rL,l L L,iR,g K J,h F M,e S F]),([K8,N I K M,I9,N D J Q,M5,A9,I0,I8,E7],[a4,a5,iR,c S A,cD,h O F,fG,j6,jG,gO]),
([J1,P D E K,I0,A9,Y2,E6,A3,A0,P J M R,E8,N O R T,F3],[a0,a1,a8,a4,a3,a7,a5,a2,dQ,b4,w2,c8,e1,c L R,cD,gD,fB,f O E,f O I,f8,j8,b7,d2,e8,sR,f3,qD,m I I,i3,i5,e2,g J F,z7,m I J,f A B,xF,f R E,sS,z0,i F Q,m I K,c S E,j M B,d S K,b F A,gO,a R L,jG,a R K,fG,g Q J,wL,g J K]),([I0,P J M R,A0,A9,A3,E8,N O R T,F3,D2,N E J M,S1],[a1,a8,a4,a5,a6,vT,w2,e1,h2,d1,l9,e8,i B F,qD,v0,xD,m I L,j M A,eG,sS,f A B]),
([F0,P E G K,A3,A0,D2,A9,D0],[a0,a1,a8,a4,a5,a6,a2,j L R,b4,a D K,f8,b Q J,c9,j M L,l6,qJ,aD,a Q Q,a Q B,g D E,j J L,j J Q,xD,v0,lD,f O E,f O I,d4,eG,qD,f M J,j M A,sS]),([R1,J0,A0,Q4,A2,N A J Q,D2,L5,A3,Y2,N B J Q,M5,K6,N I K M,E8],[a1,a8,a5,gO,wT,c2,a J M,a R L,g I F,fB,a R K,h A L,h E K,h E M,zM,lO,z2,f3,g Q D,dB,gJ,h Q D])
]
private def rsB12 : List (List Lit × List Cid) := [
([A1,L5,A0,Y2,K6,M5,A3,Q4,A2,N A J Q,D1,B4],[a0,a1,a8,a2,g Q D,z2,b4,c0,f3,a D I,dB,b7,j5,gJ,eD,h4,h Q D,h E K,i T G,zM,l L L]),([B6,G7,B0,N I J T,A0,J4,A9,J1,A2,N A J Q,D2,A3,Y2,N B J Q,M5,K6,E8,N G I Q,O8],[a1,a8,a3,a7,a2,x9,qD,g G R,c2,e2,a G D,d G L,d K B,j M D,j R R,n8,cJ,g R S,l2,m I R,cG,d A S,lO,a M R,a G O,i F Q,m I Q,b F A,j6,d S K,i G B,j M B,tE]),
([Q6,X6,D2,A0,F3,J1,A2,A9,N I J T,J4,A3,Y2,E8,O8,R2],[a0,a1,a8,a7,a5,a6,a2,xF,iF,f R E,dR,sF,b4,c0,y1,f8,a G D,h M T,dQ,c9,b7,i5,g R S,j8,l6,c I T,h O B,d R S,f5,m I S,j K Q,m I I,wS,a G O,h4,lO,j5]),([N D F L,Y2,A0,A2,X6,B0,M5,J3,V5,M2,G2,J1,D1,D2],[a0,a1,a8,a4,a7,a5,a E J,lO,b4,c0,a J M,h D K,f6,bS,z2,b7,j5,fB,z0,i K D,h4,d B L,f3,h G D,a R G,i D B,i J T,i T G,a R K,x9,a T J,hE,bJ,qG,j L Q,l L L,c4,h E K,gJ,zM,h O M]),
([R1,K7,M4,E8,A9,J3,O8,N O R T,A0,F3,J1,G3],[a7,dQ,m I I,x9,m I G,rA,d S K,i B D,nQ,tE,b G L]),([E7,E8,A9,A0,F3,J1,A2,D2,A3,R2,N E J M],[a1,a8,a4,a5,a6,a2,v0,sF,c2,c7,b2,f8,f O E,f O I,dQ,d2,i B F,sR,h0,qD,j8,i5,m I T,z8,l2,m J A,m J B,a G O,a G Q]),
([D4,A9,D2,J9,A0,A3,R2],[a1,a8,a4,a3,b0,a7,a5,a6,a2,sF,m I F,i7,yE,j B I,b R O,j B G,h2,b2,f8,dQ,z6,fS,g5,dT,v4,a S R,fB,h0,j8,z4,c2,b T I,hT,i3,m I M,a D S,l2,f I A,sG,m I O,m J D,h E A,e8,t4,e9,o4,bS,l O O,i F J,j B J,vA,z0,e2,x9,i5,xB,cJ,j R G,eD,g L J,h E L,h E Q,j D G,c J F]),([E8,J1,E7,J4,A0,N G J M,L9,A3,F3,D2,A9,R2],[a0,a1,a8,a4,a7,a5,a6,a2,d K R,cI,v0,xD,sF,gS,c7,w6,j Q E,h2,f8,i3,f5,f O E,f O F,i9,dQ,hT,d2,uF,i A S,fB,g J F,yD,i5,m J D,c8,cD,m I M,f3,i B O,b L L,d K T,j M G,d S K,l L L,c S B,j L S,l B E,i4,m I K,e K T]),
([A7,E7,A0,R2,A3,J4,K7,K6,F3,B3,D1],[a0,a1,a8,a4,a5,a6,a2,sF,f9,c T J,b6,c7,b2,bT,oS,f M B,h L K,h M O,dQ,j7,q5,d1,c8,l L L,f O A,m D K,hQ,t9,i4,i M S,wL,aT,a A T,g J K,g K I,y8,a B L,a F I,e S Q,c R K,h S O]),([A9,D2,A0,A3,R2,J9],[a1,a8,a4,b0,a7,a5,m I F,m J E,a D K,w6,j D I,d R A,uT,j B O,t4,xD,v0,lD,f O E,f O I,d4,qD,m J G,w2,m J F,j M A,eG,sS,f A B]),
([A1,A2,A0,E7,M5,A3,F6,D1,B4],[a0,a1,a8,z2,m E T,b4,c0,u6,f3,dB,xF,b7,j5,hS,g Q D,h4,h Q B,i T G,cO,l L I]),([Q6,P E G L,E7,A2,N I J T,A0,M2,P K O S,P F M O,P D F M,D1,J8,M5,A3],[a0,a1,a2,l F B,f D R,iF,qD,b4,j8,a G D,h A S,b7,g S B,h I E,h I G,wS,b Q O,h4,l E Q,h A K,cO,i J D]),
([A2,X6,A0,E8,A3,E7,P F M O,K3,O8,N I J T,M2,P K O S,D2,F6],[a1,a8,a4,a5,a6,a2,dM,c2,d K Q,h2,b2,f8,g K G,fB,h0,i5,l2,m J J,wD,tS,g J I,m J K,j Q S,h I E,f G S,h A S,l L I,a B D,cO,cF,i J F,jE,h D D,f D T,d T O,l G S]),([J3,P D E I,X6,A3,A0,Y9,R6,A1,P F M O,P E F M,M3,P G L R,K3,O8],[h R J,j Q S,a F A,e K T,i B K,e L E,l G S,h S L,d T O]),
([B7,E8,A0,F6,A3,D2,R2,F3],[a0,a1,a8,a9,a4,a5,a6,a2,sF,b4,e8,d1,l9,d2,sR,h2,f8,dQ,g5,b7,bE,n6,d M B,d M D,qD,hA,fB,i5,j8,i4,bL,l J G,l K I,d S S,m J L,c8,gD,fG,f3,hQ,i B Q,hS,h D T,b S E,i B L,b Q O,l E Q,cO,h R F,m J M,f2,xF,jG,g Q E,i B K,e0,h O I]),([N A J Q,W6,B0,A1,G3,F0,P D F K,G7,G9,N I K O,N E J T,A5,A2],[a0,a1,a9,a3,a6,a2,g Q D,b K T,a D I,d D F,h Q G,q3,g L D,g L M,yB,h2,o2,bL,wG,mQ,j D B,j D E,m F A,a K E,h L M,c E S,g L E,jD,j R F,c O S,l M F,h Q F,fM])
]
private def rsB13 : List (List Lit × List Cid) := [
([E8,F0,A0,A3,A5,D2,F6,F3],[a0,a1,a9,a4,a3,a5,a6,a2,m G L,b4,c2,c0,d K O,b6,g I S,a D K,v1,b2,f8,sF,m J O,c9,b7,g J B,h0,dQ,a F E,rT,e1,mG,l6,rF,i A K,a F D,cG,c O B,b G E,a E D,e9,t9,j5,bS,z2,h4,i F D,i T B,dB,wS,qD,m J Q,d B L,xF,a O I,a R R,i K B,eG,a O T,e J F,d B I,eQ,j G S,vG,i K A,f7,wG,fM,h G R,l M F,i K E]),([G4,A7,F0,A0,A3,R2,J9,D2],[a0,a1,a8,a9,a5,a6,a2,sF,c M O,m I F,yE,d7,oT,dQ,z6,a O S,dR,j D K,g D E,wG,j J I,bL,n4,m G O,j Q M,a S M]),
([F0,D2,A0,J9,A3,A5],[a0,a1,a8,a9,a4,a5,a6,a2,m G L,b6,d Q S,f8,sF,m I F,m J I,dQ,m J R,d7,m J S,dR,f O E,d4,eG,f9,bT,oS,f M B,h M O,c S F,n4,j7,o4,c I F,c8,l L I,bL,hQ,fM,d S S,wG,i4,i D I,bE,c G O,i D G,g J K,g K I,nG,a B L,nQ,e S Q,i B L,h S M]),([A1,J3,O7,A0,F6,A3,D2,R2,F3,P B G I,X3,G5,B3],[a0,a8,a4,a2,d K F,e E E,b T A,g J F,b S T,eS,f K K,m G M,nQ,i B E,m J O,yA,e1,j5]),
([J3,X3,D3,D2,O7,A0,F6,A3,R2,F3,P B G I,G5,B3],[a1,a8,a4,a5,a2,m K A,c8,e9,d4,h E A,a D T,f I E]),([D2,J9,A3,A0,A5],[a0,a1,a4,a7,a5,a6,a2,m G L,m J T,b4,c0,j B G,f8,sF,m I F,m J I,o1,b7,dQ,yJ,c T E,uS,i1,j8,b K B,sO,tO,l M L,i3,c A O,b K J,w9,g J F,c A S,b J Q,g I F,l L L,eS,nG,m K B,b S K,dR,f R B,g E L,i G I,h E A,c2,e8,e9,e1,j5,z2,h4,yA,i T G,j R F]),
([A1,G7,I9,N F K M,G3,D0,B0,S7,A0,N A J Q,A4],[a0,a1,a4,a5,a6,a2,sB,b4,b6,b2,a D I,d7,b7,e J S,g L D,g L M,f1,u3,g L G,g L K,z0,i5,jD,d2,f6,lK,yO,cR,x9,h F E,j R G,d T T,aT,i F F]),([I2,Y1,I9,J8,G3,N A J Q,B0,U9,D8,G7,N B J K,A4,N K Q T,A0,B3],[a4,a3,a7,a6,d O K,l D I,jD,c7,b2,eF,i1,g R O,yK,vA,v3,i K K,e2,x9,bM,cJ,j R G,g S S,d E I,d J E,i F F]),
([B6,Y1,D3,N F I K,N F I Q,V5,O8,N D F L],[a3,a7,lI,e2,j G F,z7,i1,j B J]),([N K Q T,B3,N E J S,P K O S,B0,N O Q T,A0,O8,N A J Q,A3,A4,N B J Q,J8,G7,U9,D8],[a0,a1,a4,a3,a7,a6,a2,c B L,l L O,j8,d R K,b4,b6,u6,rT,o4,c7,aL,b2,a G D,f5,yB,b7,l L I,aO,n8,l L L,jI,m K F,h A S,z0,f1,jL,h A O,qD,j G B,j G D,m K G,gR,d I K,fE,l S S,e D G,j G F,h I F,xO,wS,nM,h4,g Q I]),
([B8,B3,N A J Q,A0,A3,N E J S,P K O S,A4,N B J Q,G9,G7,E9,N O R T,D3],[a0,a1,a9,a4,a3,a7,a5,a6,a2,hG,dQ,i9,b4,c0,b6,c E O,g F K,b2,a G D,d7,f8,uB,c B L,j8,l F O,c9,b7,e6,i F D,aO,c2,e8,bL,l F I,l6,wK,e Q I,cA,wG,l M L,i F J,cE,i D K,vA,i D M,i F L,d Q L,i1,m K E,b Q I,jD,iL,z0,m K I,f1,j D B,rK,jL,h A O,wS,b O S,l E Q,qD,h4,jI,j G F,e Q E,xO,nM]),([F0,J0,A3,A0,A4,N B J Q,G7,B3],[a0,a1,a4,a6,a2,b4,b6,b2,f8,c9,b7,i F D,j I M,jD,l6,eG,h A Q,z0,xF,c I T,f1,e R K,g Q K,qD,j G F]),
([M5,J0,A0,B0,G7,Q4,J1,I9,A4,D3,N I K M,F1],[a0,a1,a9,a4,a6,fR,b6,b L T,b2,z0,i F F,f1,j B J,jL,b J Q,eS,i1,nG,i F M,l E T,d A G,j F S]),([B3,D8,J8,A0,N E J S,G7,N A J Q,A4,A3,N B J Q,W7,O8,P K O S,N O R T],[a1,a4,a3,a7,a6,a2,dQ,o4,c7,aL,c E O,b2,a G D,d7,f8,c B L,j8,m K J,aO,f5,n3,i3,e2,x9,lI,n8,b E K,cJ,j E R,z7,m K K,m K I,m K L,d O K,j R G,eF,g R O,d E I,v3,i A T,i F F,i Q A,g I F,d J E,b R G,g S S,yK,hO,i K K]),
([D8,N A J Q,A0,N E J S,P K O S,N B J Q,A3,A4,J8,G7,W7,O8,N O R T],[a0,a1,a9,a4,a6,a2,dQ,m K M,b4,b6,aL,a G D,f8,j8,b D Q,u3,n4,b7,aO,n3,b D O,jL,eF,bL,a G E,xO,qD,wG,g T Q,g S D,j D B,j D E,zQ,v3,wS,b Q O,c R F,l E Q,j0,jI,nM]),([B8,B7,G4,V5,N G K S,N A J Q,A0,K3,N E J S,P K O S,N O R T,F3,J1,G3,X6,A9],[a0,a1,a8,a5,m I I,j K Q,b4,f I K,l9,b O B,i Q R,b7,c G G,l E L,c R F,b J M,j0,d D S,i J A])
]
private def rsB14 : List (List Lit × List Cid) := [
([Q6,A4,A3,A0,D0,R2],[a0,a1,a8,a4,a3,a7,a5,a6,a2,xF,iF,dR,g G K,g G Q,l I O,sF,b4,b F L,cT,b T J,i8,b2,f8,a G D,d7,dQ,c9,b7,v4,b T K,aO,c2,j8,l6,d D G,yB,wK,f E D,i3,cE,j E M,g J F,i D M,i F L,e B A,e B B,m K E,iL,m K O,l9,d2,e8,sS,i O R,qD,i5,t1,nA,m9,h A S,z0,o0,j M A,f1,m K Q,e2,x9,cJ,z7,j M D,d D K,i A O,i F A,a I K,h B D,d I I,d B S,qB,g S R,bM]),([G7,D5,J1,J3,A0,B0,I9,J9,G3,A4,S9],[a0,a1,a8,a4,a7,a5,a6,a2,c D D,yE,c0,b6,w9,rA,i8,b2,o1,d7,i J O,h0,i F D,i A T,i B E,b E L,i F T,vG,d A J,b G Q,a O T,d D K,i A S,o4,c7,t4,j D G,i1,nG,l L L,j I D,nQ,d A G,yA,wT,fD,lI,e O B,aO]),
([F6,Q3,J3,A4,B0,A0,B6,J1],[a0,a1,a8,a4,a7,a6,a2,qA,c6,n6,w8,i1,b6,cT,nG,q9,w9,aA,l L L,b T A,b S T,f B D,f D T,nQ,c2,gL,f J Q,n0]),([E6,P E I M,J4,A3,A0,X7,K6,A7,A4],[a0,a1,a2,b6,g K R,n0,j3,g O E,y8,l L L,cF,qB,t9,vJ]),
([O5,K9,A4,A3,A0,J3,G8],[a4,a6,j I A,b2,h A E,i M S,f K J]),([B6,J1,A0,A3,J3,J9,B0,A4],[a0,a1,a8,a4,a3,a7,a5,a2,x9,h9,g2,e2,i8,f8,w9,rA,n8,uT,d T T,b Q R,m K S,m K T,t4,cL,nA,c7,t1,a B F,d1,f S E,vG,b G Q,oM,d D K,i A S,bT,a I G,d B I,m L A,d E I,m L B,t9,l L L,f J Q,m F J,dA,o0]),
([J1,J3,A3,A0,A4,N O R T,J9],[a0,a1,a8,a4,b0,a5,a6,a2,dQ,h9,j B I,i8,o1,j8,m L D,v4,n3,c D D,i9,d D G,f F O,l M L,d R L,h6,i1,b S E,f G B,vA,t1,nA,c7,d1,f S S,e B A,j Q S,j K Q,f R R,d2,g E L,i O J,l T I,b Q B,eB,d G O,g O O,j G R]),([A9,U3,F0,O1,J3],[a8,a4,a5,j J Q,c7,d1,f S B,eG,xD]),
([B1,A7,A0,A3,J9,B0,A4],[a0,a1,a8,a9,a4,a5,a6,a2,j8,g2,b6,d Q S,cT,i8,u3,n4,oT,oS,n0,bL,a I G,y8,f J L,f J Q,h B E,wG,eQ,l L I,j D K,fM,wB,qB,g K F,h D E,a B D,cF]),([A7,A4,A3,A0,B0,J3,F0,J9],[a0,a1,a8,a9,a4,a5,a6,c F G,j8,m L G,m5,h9,b6,b2,oO,j Q M,eG,g D J,m G L,g E L,u2,dE,f I M,d1,j E L,f1,gL,v3,c J O,h A E,mO,e M J,e F J,i M R,i O J,j T L,j D J,xG]),
([B3,P L M S,A0,A3,G8,A4,Y9,J3,F0],[a0,a1,a8,a4,a5,a6,eG,b4,b6,b2,g F F,j E L,b7,dE,l G S,h A E,f1,j T K,f K J,i M R]),([B8,F6,A0,A4,A3,R2,J9],[a0,a1,a8,a9,a4,a5,a6,a2,sF,h9,c0,b6,i8,j B G,f8,dQ,m9,m K R,bL,j8,m L E,c E A,wG,n3,m L I,c E B,f F O,c2,e8,mI,d R L,o4,aL,l J G,j D E,j D K,b S E,m L J,u3,dE,j Q S,nQ,j D B,l M F,eF,fM,gA,h D J,fD,cF,eQ,g O D,i K A]),
([F6,A4,A0,A3,R2,J9],[a0,a1,a8,a4,a5,a6,sF,m L K,b4,b6,j B G,b2,dQ,qA,c6,n4,b7,m K R,xG,aA,m L D,j Q M,eG,f B D,dE,g Q B,l G S,f1,gL,eB,j T L,i M R]),([J9,A3,A0,A5],[a1,a4,b0,a5,a6,m G L,m K D,h9,lL,j B G,sF,m L L,a J O,g J B,m K R,rF,m L E,fL,j M I,b Q G,h J R,m L F,g D E]),
([F0,B6,A0,A3,R0,B3,I9],[a0,a1,a8,a4,a5,a6,a2,j R J,j Q M,c0,g F M,b2,m6,e6,g G K,a Q A,i O A,eG,g D E,eB,m L F,g Q B,c6,aA]),([Y9,P I J Q,A3,A0,R0],[a0,a1,a8,a4,b0,a5,a6,g2,c0,b F Q,d1,b2,sT,b F O,o4,c7,e6,g D E,q9,i O A,j J M,e R D,eB,d G Q,h L S,g O S,c J E])
]
private def rsB15 : List (List Lit × List Cid) := [
([P E Q R,P I J Q,D0,X1,K2,A3,A0],[a0,a1,a8,a5,f K J,f O A,g2,d1,h L S,h A F,cR,iL,lK]),([P I J Q,F7,D5,P J M R,A3,A0,R0],[a0,a1,a8,a4,a5,a6,a2,m L Q,b4,g2,c0,b6,hF,d1,g F F,b2,j Q Q,c9,y2,c2,c7,l I A,e6,u2,f I M,a K O,d E I,q9,v3,wK,y8,m L R,i M S,i O B,wE,t9,d E S,h F A,i O L,cR,g S Q,lK,iL]),
([W6,F7,K2,V6,D0,A7,D5,Y1,K9,P J M R],[a0,a1,a7,a5,a6,a2,b4,c0,i O M,y4,c9,e6,i M S,a K O,i O B,wE,t9,wK,d E S,h F A,yL,i O L,cR,v3,lK,y8,iL,g S Q]),([E3,N A E J,K2,X1,N B F K,N F K M,Y1,U3,D9,D0],[a1,b0,a5,a2,oM,cR,j J L,wE,g T B,iL,lK,g K M,f S K,d G Q]),
([A4,R0,A3,A0,B0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,j8,b B Q,b4,g2,c0,b2,m6,mK,i3,c9,e6,a O D,f T T,x3,g G K,y2,g J F,a K O,c I S,a Q A,e T D,f I T,g A T,mS,z3,i F I,a O M,b K Q,u3,jA,wK,g D E,e E F,i9,j J K,l L L,e2,x9,m L O,e E R,g B Q,i1,m L S,vG,d E I,m L T,eB,f K J,a B S,g O Q,a F O,h A J,h F F,c G S,g O M,m M A,dA,h F E,o0,t9,hR,g O K,d8,h Q M]),([L8,D9,N B F G,R0,Y3],[a0,a1,a2,aT,j D G,c T J,wL,a F T,e M Q]),
([X1,A1,Y1,W6,E6,N B F G,R0,O9,B0,L9,V7],[a0,a4,a7,a5,a6,a2,c O S,yG,d O E,b2,i9,j Q O,iA,x9,nG,i G Q,i O M,j Q Q,m M D,h E L,i M S,qG,t9,e1,yL]),([D9,A1,R0,A0,A3,B0],[a0,a1,a8,a9,a4,a7,a5,a6,a2,dS,j8,m M B,b B Q,c T J,g2,c0,b2,g G G,w9,h2,e6,bL,n8,y2,a K F,mS,z3,i G Q,n4,aM,nL,a K M,l L L,m L O,f O A,e E L,hQ,i1,i O M,a E L,i4,m M E,h E R,qG,uJ,e1,yL,i B I,t9,c S A,i M L,m M D]),
([B7,A1,P D E Q,K5,A0,P B G I,K3,U7,N D Q R,D3,Y3,U6,G9],[a8,i D G,i E D,h S Q,a T O,lS,j A Q,e J M]),([A1,B0,A0,A3,R0],[a0,a1,a8,a4,a7,a5,a6,a2,j8,m M B,m M F,b B Q,c L M,c T J,g2,c0,b6,u6,b2,n3,h2,h0,e6,mO,f T L,y2,a K F,g A T,mS,z3,i G Q,e F J,e E T,aM,nL,a K M,e E F,l L I,f O A,e E L,j Q Q,hQ,l L L,fM,i O D,wG,x9,a E L,i4,i O G,j D Q,i9,m M E,xD,c K Q,c S F,vQ,bE,a D D,a F T,g O I,e M Q,e S Q,c G O,j D E,h S S,nG,m M G,e1,qG,e J M,h O O,j A Q]),
([A3,A5,A0],[a0,a8,a4,a5,a6,a2,m G L,m L M,b2,sF,b B Q,dQ,a O D,m M B,m M I,a O M,c8,e9,oS,d4]),([R0,B5,F9],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b B Q,g2,c0,c8,x2,l1,b2,m6,g G A,e6,a O D,b K Q,f I T,mS,g B B,jR,a O M,e E K,l J J,l J K,t7,oS,d O S,e E O,e E L,d4,i9,rQ,i O A,e9,e G O,mK,l K M,h F D,g B M,iL,u0,d1,h A F,v3,aE]),
([A7,B6,F9,A4,J9,D3,A5],[a0,a1,a4,a3,a7,a5,a6,a2,b4,h9,b6,c E M,e G D,e2,b2,g E K,b7,c E L,f F O,gB,m F R,d R B,uT,qA,gK,c A R,l J K,rI,f J M,g E J,n0,f1,gL,g A D,j T E,j T G,xG,d E I,l M M,g A K]),([K9,J4,F1,A5,G7,E8],[a4,a6,b2,i A T,i F F,g I E,rI]),
([P F L O,I1,A0,B9,N I J R,S5,O6,N F I O],[a0,a1,a4,a6,j K D,b D R,b4,j S O,c9,f K F,l6,i L O,cE]),([I1,S5,B9,N E I L,E9,A4,B6,E8,O7,A0,N I J R,N F I O],[a0,a1,a9,a4,a2,c R Q,d K F,j Q D,m M O,d A G,wT,lI,g R R,aO,sA,fD,h4,yA,f J A,j T E])
]
private def rsB16 : List (List Lit × List Cid) := [
([F5,E6,S6,A4,G0,A5],[a0,a1,a2,b6,f L B,jL,eF,tA,j E A]),([P B J K,N E I L,B9,K8,E9,A4,B6,E8,I1,A0,N I J R,N F I O,O2,I9,A8],[a7,a2,iO,f L A,m M Q,l M M,xG]),
([E6,F6,G9,B6,A4,E9,E8,G0,A5,B3,A0,O1],[a0,a1,a4,a3,a7,qA,e B G,gK,m M J,z4,c2,b6,b Q R,e D O,l J K,dE,f F A,jL,f F J,m M R,u0,l E S,e Q K,e B M,i G I,j R Q,m M S,eF,aO,d O L,lI,l E J,i F M,l M M,d A G,xG,m M O]),([F6,B6,A5,G9,B5,A4,E9,E8,G0,B3,A0],[a0,a1,a4,a3,a7,a6,a2,d G S,e B G,gK,b G F,m M J,b4,c2,b2,n9,e D O,l J K,b7,bD,v5,e Q K,m M M,j E G,m M T,f1,d E I,g A D,l A F,j T G,f L B,yQ,g S A,e Q Q,tG,i L L,yR]),
([N L O S,N E J S,P I O S,A9,M0,Q7,K8],[a4,a7,a6,d I D,xG,b2,h E S,g I B,i Q A,b Q T]),([F5,N B E I,B5,A9,M0,O3,G7,W2,P I O S,Q7,K8,G9,D1,G8,A4,A5],[a4,a6,a2,cT,gF,b2,gL,yQ,l I L,e R S,f E B,f E D,j J D,m O B,d I J,j T R,g A K,i M G,h E S,g S L,o0]),
([B6,B3,A5,D8,B5,A0],[a0,a1,a4,a3,a7,a6,m M J,b6,rT,o4,c7,aL,aJ,e2,b2,c E M,wJ,cS,m M K,cG,n9,c E L,h9,e9,x9,m M L,z4,c2,m O A,t4,xB,iO,g I E,rA,e Q K,f F Q,f T O,i F G,j E O,j E Q,z7,e G Q,tE,j B J,i A R,eF,g R O,z0,gL,j2,v3,u8,m O D,b O R,j T E,b L F,xG,m O B,l D A,e M B]),([B3,J8,D8,P E Q R,A5,B5,A0],[a0,a1,a4,a3,a6,m M J,m O E,b4,g2,b6,rT,c7,b2,e G D,x2,l1,hG,i9,b7,cG,y5,g F T,fE,uB,e9,f G L,f I M,h A F,b L K,g A I,dE,v3,bR,f1,n7,aE,l F T,mO,l G J,mI,l D F]),
([N L O S,B9,E9,B1,A4,I7],[a0,a1,a4,a6,a2,c0,b6,b D Q,u3,d Q B,bD,b D O,n0,v5,xO,f J M,c2,e Q K,i F O,i G J,rO,eQ,aO,fD,sA]),([P B J K,N E J R,R7,K0,F2,S5,E9,B9],[a0,a1,a2,c0,sA,f L A,fD,l M G,yA,i M F]),
([B1,G0,A4,E9,A2,G9,G8,A5,F9],[a0,a1,a9,a4,a3,a6,a2,b6,t6,e D O,cS,l1,b D Q,u3,n4,d O S,j E E,b D O,dE,jL,n0,m M R,l J J,xO,u0,l E O,l J M,f J M,m O G,f F Q,c2,j E R,e D K,l E M,vF,l L Q,b T A,b T D,e Q Q,m O I,eF,aO,d O L,cM,l E J,i L R,l M G]),([D8,B5,A5,A0],[a0,a1,a4,a3,a7,a6,a2,m M J,b4,c0,b6,rT,c8,o4,c7,aL,aJ,b2,c E M,x2,l1,m M K,b7,cG,c E L,i3,h9,e9,b R S,m O J,f T K,m O E,bR,hG,tR,g F T,i9,fE,uB,iL,tJ,dE,f T O,f T R,g A I,m O F,h4,f1,l F R,l F T,n7,i O Q,mO,mI,b O D,e F J,j2,l G Q,i M T,l D O]),
([D3,B6,A4,J9,F9,A5,B7],[a1,m M L,e8]),([A7,N B J K,B6,F9,D7,J9,B7,A5],[a0,a1,a8,a3,a7,a5,a2,a F K,b4,wJ,e2,g E K,a F L,b7,f S E,gB,dA,uT,aF,d G K,oM,oD,f R R,cB,j T G,b O O,g E J,e G O,d G M,l E A,f S F]),
([E8,Q5,Y3,I7,Q6,E9,B7],[a1,a5,c2,hM,d2,e Q K,tB,z0]),([M5,Q3,B6,D7,F9,Q5,B7],[a8,a3,a7,a5,a6,x2,hM,d1,oD,eM,mO,g A D,u0,aF,d T J,l J K,dA,e G O,f K D,l K M])
]
private def rsB17 : List (List Lit × List Cid) := [
([M0,A4,B7,A5,B5,F9],[a0,a1,a8,a3,a5,a6,a2,m M K,b4,cS,l1,a J M,q5,d1,nJ,gF,u3,c K S,b7,u0,a B E,fE,f1,m O L,t1,q6,o0,m O O,d7,m O M,m O Q,cB,sA,f J M,a B B,g R E,wL]),([P B J K,B6,F9,Q6,P A B J],[a0,a3,a7,a2,x2,a G D,sA,gA,e O I,l J K,e E K,e G O,l K M]),
([O2,M5,A0,O6,B9,B7,E8,N I K M,G4,N G K Q,I1],[a1,a8,a7,a5,j O G,c2,e8,q5,d D K,nA,i A O,i A S,a B E,i M D,l G G,e Q O]),([B6,A4,A5,B5,A0],[a0,a1,a8,a3,a7,a5,a6,m M J,m O K,b4,b6,e2,i8,n4,e D O,cS,m M K,q5,d1,qL,l9,m O R,b7,f R S,m O L,u0,z7,a J K,n0,b F R,cL,nA,q6,d D G,t1,a B E,g K F,o0,m O S,g R M,m O M,tB,c2,tA,e Q K,i E T,i F B,b J L,e B D,d D O,b G D,b J K,l E J,m O T,b I D,d D R,e G O,j Q A,l B L,i L F,e Q Q]),
([A4,B5,A5,A0],[a0,a1,a8,a9,a3,b0,a5,a6,a2,m M J,m O K,m Q A,b6,i8,l1,d1,m O R,u0,fE,n0,f S O,d O S,j L K,l J J,m9,f J M,e8]),([M5,P E G L,O6,P G L Q,N I J R,N B E G,S5,A8,G7,N F M O,N F G M,B8,B9,N I J T,A5],[a0,a1,a9,l E J,tA,t6,l J M,nF,d T A,x1,vF,l M G,c G K,l B J,i M A,gI]),
([B8,B9,D1,A5,X6,N I J R,G7,F9,N I J T,E7,P D F M,P D F O,B5,N G J Q],[a1,a8,a4,a3,a5,a6,a2,c8,g9,cS,l1,b2,d7,i G O,j L K,h0,z4,b B G,dM,l2,g J I,g K G,wD,sA,vD,g R S,g S B,g S E,d M F,a J G,c I K,h L I,a G R,l E O,i F Q,d M I,m Q D,d T L,j L D,yQ,nF,e Q Q,l M D,i M A]),([I2,A9,L8,A2,A5,Y2,N I K M,F9,X6],[a8,a3,a5,a2,d K A,mR,d T L,j L A,cS,l1,d4,l2,f L B,g E K,yQ,e G Q,tB,j L D,f E B,tE,d A S,i A R,i B D,i M B,g R J,g I E,d M Q,d Q K,h E E,i M G]),
([N E J R,N F L O,N K R S,B6,W2,M4,B7,R1,N I K M,A9,I1,M5,B9,P E G K],[a8,a5,i M D,i L T,l9,i L D,gO,i A R,l E J,fT,d S F,tE,j M O,j O E,l M M,o9]),([O2,N I Q S,N G I Q,M4,N F L O,A9,E8,N K Q T,N J R S],[a7,l G G,nO,i B D,o9,tE,j M T]),
([N B J K,B6,P D F L,A2,A5,M5,A0,D1,B7,B9,P E G K],[a0,a1,a8,a3,a7,a5,a6,m M J,g R K,b O K,a M M,g R I,j Q L,g R S,e2,hM,d1,qL,l9,n4,cS,w2,e8,b O I,v5,a G O,n9,g B Q,g A D,z7,tA,l E L,n6,f S F,f D R,gM,b D I,i F O,l E S,m Q G,f A F,f E B,j S M,l B J,l B M,m Q I,c D F,d Q I,fT,c L D,u4,gO,g M G,iG]),([B9,B5,A0,A5],[a1,a8,a4,a3,b0,a7,a5,a6,a2,m M J,m O K,m Q B,c8,c B B,b2,b R M,bD,x2,l1,d1,qL,l9,e9,lO,tS,c F O,f5,h0,f S L,v5,i3,z7,d4,b S A,l2,v4,f O K,a D T,oS,f D R,f D O,sG,f I B,d2,e8,i B F,m Q E,m M M,n6,m Q F,m Q J,sA,iO,g K G,h F K,a D B,c L A]),
([B5,A5,A0],[a8,a9,a4,a3,a7,a5,a6,m M J,m O K,m Q B,m Q K,c8,b2,x2,l1,d1,e9,lO,e B D,l J J,l J K,h0,i3,u0,d4,d O S,l2,hB,f D R,fE,i F A,fT,nF,h E D,x1]),([G7,B7,F2,K3,A1,F9,G3,I3,J0,P D L M],[a0,a1,a8,a9,a4,b0,a5,mL,e B D,i F M,h K F,c0,i E S,i A E,sS,i E T,cD,j L I,e A G,e I M,j5,z2,sG,h K A,eI,i T K,iT,l K M]),
([D1,Q6,J0,G2,A1,A8,Q3,G3,F2],[a0,a1,a4,a7,a J D,bS,f M K,a J B,cD,l K M,f2,e E K,l4,oQ,f Q Q,wT]),([B7,F2,G3,A1,J0,K3,F9,I3,P D L M,A9],[a0,a1,a8,a3,b0,a5,mL,e B D,cB,m Q M,f T F,b4,b6,l1,a M L,hM,d1,oD,wQ,b7,u0,v4,aF,m Q O,f3,d4,m7,v0,e J S,f1,mO,d T J,l K M,f A D,g B M,lM,h K T])
]
private def rsB18 : List (List Lit × List Cid) := [
([B6,G3,F9,A1,X9],[a0,a1,a8,a4,a3,a7,a5,a6,c B R,d L G,cB,c D G,d J J,fT,gK,e G O,b4,c0,c E M,x2,e2,cS,b2,t7,c D F,c9,b7,c E L,h0,e6,e E L,d Q B,l6,x9,bF,cE,w9,a Q B,c A L,n8,e G Q,m Q Q,e1,c7,j5,j E O,h4,a O T,g D K,bS,j B J,c2,xS,gB,lK,t4,cR,mS,i O A,e E K,xE,l K M,h L S,g B M,u0]),([G3,X9,F9,A1],[a0,a1,a8,a9,a4,a3,a7,a5,a6,m Q R,g2,c0,b6,l J J,c E M,e G D,x2,l1,b2,d O S,c E L,g F A,e6,f K L,i9,fE,e E T,mS,y6,u2,d1,i F D,a E O,c J O,e1,nI,g F T,bS,h M G,mI,c2,h G I,xE,e J M,gB,i O J,eK,d R B,l K G]),
([J2,P E Q R,X9,I7,A1,A8,B9,A5],[a0,a1,a8,a4,a7,a5,a6,a2,c2,g2,c0,b6,t6,e E D,d4,b2,bD,e T L,gB,g E J,g E K,e6,v5,hR,dG,g B B,f T O,d Q E,h9,lM,v0,c M O,t4,gK,fE,c O S,c S F,lT,xE,h M E,d Q B,j D E,e D K,vF,l M G,j A S,h R R,e J Q]),([Q3,B9,A1,X9,I7,A8,A5],[a1,a8,a4,a5,a2,aG,bD,a T S,v5,a T Q,m Q T,a J D,bS,f L T,a J B,e1,z4,f2,q5,e8,e L R,i4,a A T,wL]),
([F6,N I J R,A1,F2,E7,B9,N I J T,A5,I7,X6,A8,X9,I8],[a0,a1,a8,a5,a2,b B G,bE,hS,t6,b A I,bD,nF,i4,v5,j L D,j L E,f2,l E J,l E O,h O G,d M I,d M F,vF,l M G,l B J,h S F,l8]),([I0,B9,I7,X9,A8,A1,A5,N E J M],[a1,a8,a4,a7,a5,a6,a2,m R A,cT,e1,cD,gD,d7,h2,d1,qL,l9,i B F,sS,i F Q,d2,e8,fB,z7,jK,d T A,f3,u4,m R B,eT,xD,j L G,b Q D,fT,l E M,gO,d M F,f L J,tB]),
([E7,L5,A1,A2,X9,A5,I2,I7,A8,E8],[a0,a1,a4,a5,rM,c2,c0,c7,bS,j5,d2,i B F,tB,j L D,jK,q6,nF,u4,h E E]),([A9,L5,K8,A1,A2,X9,A8,Q4,D3,J9],[a7,j O M,t4,c D F,xB,d I D,eD,h E Q]),
([X9,A1,F9,A5],[a0,a1,a4,a3,a7,a6,a2,m Q S,b4,c0,b6,e D O,x2,cS,l1,b2,bD,b7,i3,m R A,e6,v5,b R S,d7,i F D,cJ,g B B,a S S,c2,h9,m R D,a A R,j5,e J A,z2,a A Q,eO,h4,i L M,i M D,m R E,e8,j E Q,mG,x4,j E R,j E E,e D K,m R F,gK,j E T,fE,eQ,m O J,i G J,i M F,c O D,d Q B,d S O,l M G,x6,i T O,eD,h K G]),([B6,S5,A2,N E J T,A5,I2,A1,Q4,F9,N B J K,G7,I3,N I J R,F6],[a0,a1,a6,a2,d G S,c0,n4,g S A,j5,i G I,j R Q,gJ,yA,e D L,j T E,f B S,i T Q,eD,h K J]),
([B8,N E J R,R7,V4,F9,O2],[a0,a1,a9,a4,a3,a6,a2,l M D,b6,l J M,l1,b2,i M F,l F S,eQ,f T O,fE]),([E8,K8,A2,F9,A1,A5,F6,D3],[a0,a1,a4,a3,a7,a6,a2,a A R,m R G,b4,w2,c2,c0,b6,e8,e D O,x2,l1,q9,b2,l J K,b7,a B A,a G M,bS,e J A,z2,j5,aL,aJ,i3,b G E,sA,n5,i L G,i T B,h4,j E E,m M M,g R S,i L M,i M D,m R J,j E G,j E R,m4,d G S,l E S,g S A,e B M,gJ,i M K,m R I,e D L,xG,l M M,x6,i T O,eD,h K J]),
([F2,I3,A2,A1,P D L M,A7,Y9,O2,N Q R T],[a7,a2,l M M,nO,h R S,j A S,e J Q]),([K8,F6,A2,A5,A1,F9,D3],[a0,a1,a9,a4,a7,a6,a2,m R G,m R K,b4,g2,b6,b2,c A O,l J K,d7,g E K,b7,bD,e T L,g E J,i O K,c A R,l J M,v5,hR,xE,e B M,n4,f T O,e0,h M D,a E Q,yG,o2,m R L,xG,j S I,j T E,j A T,h R O,e J Q]),
([F6,A2,D3,A5,A1,F9],[a0,a1,a9,a4,a3,a6,a A R,m R G,m R M,b6,cS,l1,b2,qA,j F B,eO,g G L,l J M,aD,g D A]),([A2,D3,A1,A5,F9],[a0,a1,a4,a3,a7,a6,a2,m R G,m R O,b4,c0,cS,l1,b2,l J K,b7,j5,e6,h4,g B B,g D K,c K S,t4,j B J,xB,gB,l G B,eD,g L K,w2,e8,tI,f A E,lK,j E Q,cJ,iR,h E Q])
]
private def rsB19 : List (List Lit × List Cid) := [
([D3,A5,A1,F9],[a1,a8,a9,a4,a3,a7,a6,a2,m R G,m R Q,l1,q9,l J K,e1,jJ,e8,g B B,f L T,gB,g E K,lS,t4,l J M,sO,c T D]),([F6,I0,A0,A5],[a1,a8,a9,a4,a3,a7,a5,a2,m M J,m Q L,e1,q4,g9,m R G,m R R,l9,l J K,dM,bE,n6,g K G,g K J,fG,l K A,l M D,sA,e S D,l E L,g R Q,h D T,j L O,i E K,d M I,l E O]),
([K8,J4,A0,A5,A9,I8],[a8,a3,a7,a5,a2,m M J,m Q L,iR,x2,l1,m R G,m R R,i3,l J K,b B L,c K J,c S A,bD,b B J,f A L,g K J,i0,i4,v5,z7,e S D,vO,f2,h F I,h F M,h O F,xB,g I E,l G G,e G Q,g L E,d S F,rI,e L A,g S I,h S J]),([Q7,Y3,R1,P D G K,D1,A5,A0],[a1,a8,a3,a7,a5,m M J,m Q L,f L R,cS,l1,m R G,m R R,w2,f Q Q,g I B,l G B,l G G,l J K,a M Q,c J M,f A E,l9,d2,uM,i F O,tB,h S D,o9,tA,j O E]),
([I0,A5,A0],[a1,a8,a4,a3,b0,a7,a5,a6,a2,m M J,m Q L,m R S,cT,e1,cD,b R M,wJ,cS,l1,m R G,m R R,h2,d1,qL,l9,f S L,f S E,l J K,v0,fB,u0,v4,d4,f3,f O K,f L T,m7,j L J,j L K,d2,n4,b F S,m R T,b G L,tB,j L F,m S A,l E J,tA,l E S,wT,b F B,c S Q,d S F,a F S,j R Q,i4,l M M,o9,j O E,j S O,h S D,e L A]),([N A E J,E7,A1,G8,A2],[a8,a5,lM,g K K,v0,d4]),
([A5,A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,m M J,m Q L,m S B,b4,c0,b2,cS,l1,m R G,m R R,b7,j5,h0,e6,l J K,c7,h4,g B B,a Q J,h9,g D G,m S D,e T L,c2,d2,e J A,z2,b F S,aF,i M D,f3,d T L,tB,j L D,f B S,i T Q,m R T,gJ,eD,b B G,qF,h K J,g I R,d M Q]),([F6,W1,A1,A2,N E J T,A0,Y9,O2,E7],[a9,b B G,n6,uS,l K A,g I S,f B T,c4,zM,eD,h O M]),
([A2,X6,A0,E7,A1,B9,D1,O6],[a0,a1,a8,a3,a7,a2,m S E,a D T,bS,e J A,z2,b4,c0,bD,f8,oO,hQ,b7,j5,cS,l1,c E Q,aF,h4,cJ,c E R,f3,i M D,tB,j L D,iR,gJ,e D K,m S F,h E Q,h F M,eD,xB]),([K8,A9,A0,A1,J4,O2,B9,I0,I8,E7],[a8,a4,a3,a7,a5,a2,b J O,iR,b B L,c K J,c S A,q4,c B B,bD,f8,e D G,b B J,f A L,g K J,i0,fG,i4,f5,v5,g9,z7,e S D,vO,f2,h F I,h F M,h O F,xB,g I F,l G G,e G Q,g L E,t9,e L A,h S A,h S E,i E L,h6,h S J,g S I]),
([N E I K,Y3,B9,A0,P D G K,M5,E7,I0,A9],[a8,a4,a3,a7,a5,m S E,b O K,g G R,e1,cD,q4,j R L,oO,b O I,g9,l1,d1,qL,l9,f S E,c E Q,f S F,z7,l E L,b G L,c E R,j L G,gO,i A R,b F B,c L A,c M E,o9,a D B,j O J,j S O,g K J,uM,h R T,h S D,i E F]),([A9,O2,E8,A0,B9,E7,A1],[a0,a1,a8,a4,a3,b0,a7,a5,a2,b4,w2,z4,c2,c7,wQ,f8,b7,y7,d2,v4,cS,l A G,aF,m S G,b F T,f3,xD,m7,m S I,tB,m S J,f L J,i M D,c M F,f A F,i B E,l G G]),
([O2,E8,A0,E7,A1,B9],[a1,a8,a9,a4,a3,a5,a2,m S K,gS,z4,c2,c7,bD,f8,dM,bE,n6,hT,y7,l9,d2,g9,g K J,i4,l K A,l M D,l A L,m S G,e S D,f B T,l E L,l I F,q4,vT,fG,b O K,l8,h D T,i E G,i E K,a I K,h S I,g L E,c O S]),([E8,E7,A0,A1,B9],[a1,a8,a4,a3,a5,a2,m S E,m S L,z4,c2,c7,bD,f8,oO,d1,d2,v5,l1,c E Q,g6,m S G,c E R,gD,d T A,i F Q,h B K,i A D,c3]),
([E7,A1,B9,A0],[a1,a8,a4,b0,a5,a2,m S M,c7,e T L,f L T,a M L,d4,g B B,v0,h9,lM]),([I0,D3,A8,B9],[a0,a1,a8,a4,a7,a6,a2,g2,b6,e1,jJ,q9,e8,g B B,f L T,gB,a I G,lT,lS,t4,c M F,c S F,sO,g D O,c T D])
]
private def rsB20 : List (List Lit × List Cid) := [
([X9,V7,S4,I7,A8,O8,G9,R2],[a6,e D K,e G O,j D E,fE,h M E,c O S]),([A7,A1,A0,B9],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a6,a2,m S E,m S O,b4,g2,c0,b6,b2,bD,e T L,f L T,oT,g E J,d3,i O K,b7,e6,v5,g E L,hR,d4,e D O,cS,l1,c E Q,d G Q,g B B,f T O,e0,gB,m S Q,c E R,g K M,h9,d R B,t4,xE,lM,c A S,hS,c M O,zS,h2,i1,h M A,m S R,xG,l K A,n4,e B K,l K Q,i T A,e J O,h R O,h R Q,j E A,yG,h R M,j T L]),
([O7,V7,A1,A2,A0,Y9,B6,N I K R,S5,F6,G0,N B J K,E8],[a0,a4,a3,a6,a D Q,m S E,d B O,d O D,b2,n4,oO,z2,i A T,g T D,i B E,c F G,e D Q,i T B,a E O,f4,j E G,o2,j T L,l A E,f B T,c4,b R B,eD,l E T,h O R,i1]),([V7,F6,N I K R,S5,B6,A1,A2,A0,K6,Y9,G0,N B J K,E8],[a1,a7,a6,e B G,a D Q,m S T,c2,n4,xB,g I F,e J A,z2,eD,g L M,i1,o2,i M E,h O R,f4,c4,j T L]),
([Q7,J8,B6,A1,N I K R,F6,K6,A0],[a1,a7,e B G,g I F,xB,i1,g L E,g L M,h Q T,o2]),([F6,N I K R,B6,A1,A0,Y9,S5,G0,E8,K6,A2,N B J K],[a0,a1,a4,a3,a6,m S E,m T A,c2,g2,c0,b2,n4,oO,m T B,z2,c1,j5,c F G,e D Q,i A T,i B E,j E G,yA,j T L,l A E,f B T,c4,b R B,eD,g L M,l E T,o2,i1,h O R]),
([A1,B9,A0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,m S E,m S O,m S S,b4,c0,c B B,b2,bD,f8,oO,c2,e8,b7,f5,h0,e6,v5,e D O,cS,l1,c E Q,o4,e1,aL,aJ,c E R,dK,e Q K,j5,e J A,g K D,j E E,rJ,cJ,h4,i L M,sA,i M D,j E Q,j E R,j E A,c R B,xG,e D K,i L I,m R J,m T D,i B D,xB,eD,g L K,h E Q,lK,iR]),([G0,S5,B5,S6,I7,N E J R,Y1,F9,N A J K,A9,W7,N F J R,Q7,L7,N B J K,I2,G7,N D J Q],[a4,a3,a6,j E A,i F B,h O A,l1,b2,c7,e9,a O D,g R O,j J A,eF,a O B,v3,d J L,gL,u8,j T T,l A E,i L J,i L L,d E I,h K S,u4,c G E,mB]),
([S5,N I K R,L5,N B J R,B5,N B J K,A9,N I K M,Y1,F9,O0,I2,N E J M,E8,S6,I7,N E J R,N A J K,W7,N F J R,Q7,L7,G7,N D J Q,B0],[a1,a8,a4,a5,a6,vK,c8,b2,aJ,h0,d2,e8,i B F,l2,j L A,tB,j L L,t9,e G Q,b B J,c K J,tE,q6,h6,g J I,i A R,y1,i8,h B S,g R J,c J B,c F O,h E F,h L J,i M G]),([N I K R,E8,I7,R2,L5,N B J R,B5,N B J K,A9,N I K M,Y1,F9,O0,N E J M,S6,N E J R,N A J K,N F J R,Q7,L7,N D J Q,B0,B9],[a4,a5,d J I,b O K,a T E,b E M,q0,xG,j E Q,tB,c7,d2]),
([N L O S,N K R S,O2,B7,N I K M,N E J R,B5,B9,I7,N D K Q,X6,R2],[a8,a9,a5,o9,xG,j K L,h O K,tB,lO,i M D,i8,i A O,d D G,d D K,i L E,j O K]),([M5,N B J R,O0,B5,B7,N E J R,S5,N K R S,A9,N I K M,B9,N D J R],[a8,a9,a4,a5,i M D,h S G,c8,hM,oD,d B D,i A R,h F I,h0,j K L,h B M,o0,l2,sG,tE,i L B,j O J,h B Q,i L A,h L D,d D G,c F O,i8]),
([Q7,A9,B9,O2,A0,D5],[a1,a8,a4,a3,a7,a5,a6,a2,mD,c D R,w6,w9,f B L,f K O,f Q R,g D T,g G F,g I A,g I B,rA,l G G,b2,f8,l F J,b R O,g I F,c I D,v9,c G A,w2,c K S,g F D,h0,g9,e D O,cS,zO,a M D,f I I,jB,f A F,f B A,z7,h B T,c G B,i M J,h D A,f0,i L I,i L S,j B J,c7,l9,l E L,m T J,m T K,tB,c K J,q6,g J I,i8,h B R,c F O,h L E]),([N E J R,S5,A0,A9,B9,O7],[a0,a1,a8,a9,a4,a3,a5,a6,a2,m S E,mD,b K S,d K F,d O D,j Q D,b2,bD,f8,i M I,oO,c8,b K R,h0,i L G,v5,g9,wJ,cS,m M K,w2,i B D,l M Q,l2,a T E,t4,c D M,qS,tE,i F T,c7,a B G,b G L,l9,d2,j S O,tB,j L M,uM,i M D,l E L,h4,m T K,fD,zO]),
([O6,S5,A9,O7,A0,B9],[a1,a8,a4,a3,a5,a6,a2,mD,m T M,b2,bD,f J M,f8,c8,f K F,h0,v5,c2,i B D,wJ,m M K,l2,f D R,t4,tE,i F T,c7,b G L,qL,j S O]),([S5,A9,A0,B9,O7],[a0,a1,a8,a9,a4,a3,a5,a6,a2,mD,m T O,d O D,j Q D,b2,bD,f8,z4,g R E,g R D,cS,m M K,e T L,g E L,t4,wL,lD,c S A,g K Q,c S E,xJ,g A D,j T L,tB,f R Q])
]
private def rsB21 : List (List Lit × List Cid) := [
([A7,J4,O2,Y3,B9,E7,A0],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,m S E,m S O,b4,b6,c7,wQ,g E A,b2,bD,e T L,f J M,f L T,oT,g E J,b7,q5,v4,g E L,g K S,g R E,d4,cS,c E Q,c K G,dM,wL,cL,c E R,f T A,m T Q,a A T,g K Q,t1,wK,e B E,z5,c S E,o0,iL,i T A,g A D,dA,xK,fI,oM,h B L,j T M]),([A9,B6,B9,A0],[a1,a8,a4,a3,b0,a5,a2,m S E,mD,d3,f8,oO,c8,b I I,wJ,cS,m M K,c E Q,l M Q,v4,c E R,x9,e G O,m T L,uT,t4,m T Q,c7,d L J,d M F,o9,f I K,qL,l9,f S E,f E J,m T R,b F B,z4,d2,i A S,wT,tB,a G O,c G G,b O K,lO,l E L,i8,d D G,d D K,b G Q,j O K,j S Q,i L E,e L T]),
([P I J R,N E R S,R3,P M O T,S6,L8,B5,A4,B4],[a0,a1,a8,a4,b6,f G F,d A A,f F A,tG,d E I,yR,l E B,i S T]),([P E J R,O1,F6,B3,P M O T,L8,B5,A4,B4,E9,A0,D1,P A E J],[a3,m Q B,a J E,e Q O,e Q Q,oO,lG,e D Q,m T T,j S M,l B K,mI,c E F]),
([N J R S,N I J R,F6,B3,R3,O1],[j S M,j S R,mI,c E G,c E F]),([P M Q T,Q5,A4,B5,M3,Y9,A0,O1,N E J R],[a1,a4,a3,a6,m Q B,b2,c E G,oO,i L I,e D Q,l D S,j T O,i L L,f L D,eF,g S A,yR,tG]),
([Q5,N E J R,A4,M3,Y9,A0,B5,B3,F6,O1],[a0,a1,a4,a6,m S E,n A D,h8,b2,oO,c E F,e B O,i L G,i L I,c F G,mI,j R Q,j T K,l A D,e D L,f L D,i L L,eF,g S A,h K Q,xM]),([O7,E8,B6,A0,B9],[a0,a1,a8,a9,a4,a3,b0,a5,a6,a2,c K F,d B O,m S E,mD,m T S,b K S,d K F,d O D,j Q D,b2,n4,bD,d3,f8,oO,c8,qA,d G S,n6,e B K,b K R,b D E,h0,i A T,j K M,e D O,c E Q,e8,cE,l2,a L I,c E R,o4,aJ,cG,xG,j E G,e9,n A A,i L G,i L O,n A E,n A B,f1,j E A,jL,b O K,i M D,l E L,h4,fD,sA,zO,aO,g S A,lI,tG,gO,h L A,d A G,h B O,j K F]),
([E8,B6,B9,A0],[a0,a1,a4,a3,a7,a6,a2,mD,m T S,n A F,b4,w2,b6,c B B,e2,b2,n4,bD,f8,qA,d G S,n6,gK,c9,f5,iO,f Q Q,b G F,e D O,e8,g I B,l G G,l6,g I F,c I D,g S A,h E A,aJ,xG,f A F,cE,t9,i1,zO,tG,e9,i L O,i L J,aO,h L A,j E G,lI,h B O,n A E,i L Q,oE,j F K,d A G,jL,j K F,l E L]),([B6,B9,A0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,m S E,mD,m T S,n A G,b4,b6,b2,n4,bD,f8,oO,c8,qA,c6,d G S,n6,gK,e B K,f J M,f L T,b7,g E L,e D O,c E Q,q9,c A O,l K Q,d4,c E R,aA,a L I,c A S,i T A,e9,xG,g J S,dA,i1,f E Q,n0,xK,tG,h R Q,f1,gL,iL,g A D,j T L,h L F,h B L]),
([A4,B9,A0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,m S E,mD,n A I,b6,i8,b2,bD,f8,oO,v5,e D O,l1,m M K,c E Q,f T O,h9,j B G,c E R,fE,f F Q,b G J,u3,xD,jL,n0,m9,f J M,e8,aL,aJ,j E R,e D K,l K A,f L D,l E L,eF,b O K,j E A]),([B9,A0],[a1,a8,a9,a4,a3,b0,a5,a6,a2,m S E,mD,n A I,n A J,b2,bD,f8,oO,c8,e9,tS,c F O,h0,v5,g9,l1,c E Q,f O E,f O I,d4,l2,f O K,c E R,g6,oS,f D R,cG,j L K,tL,i G O,e8,sS,wD,dM,e A G,g J I,g K G,sA,g R S,g S B,a J G,c I K,h L I,a G R,b Q Q,i F Q,l E Q,d T A,cO,l K A,b T B,f B T,l E L,e Q O,i I L,m R J,g L I]),
([A0],[a8,a9,a4,a3,a7,a5,a6,m S E,n A K,oO,c E Q,c F G,e I G,l K K,l K L,c E R,l J J,l J K,d O T,c E B,e G O,mI,fE,g F T,d1,c7]),([A8,B3,B8,A9],[a8,a4,a5,fE,g F T,d1,c7]),
([N K R S,P F G K,B7,A6],[a9,a3,a7,b8,c B I,rG,e B F,c B K,b J D,iJ,l L B,f S S,c E I,v1,xR,y3,c A S]),([P I K R,P F G K,G3,B7,A9,E9,A4,B8],[a0,a1,a8,a9,a3,a5,b8,b J T,f T E,b4,b6,bL,hM,i8,hK,d1,qL,y7,f R Q,b J R,b7,mQ,nA,q3,b L E,j K Q,mE,l A J,f T D,g A G,j S G,mJ,f1,d D M,g K R,e T Q,c2,n2,uO,i D F,i D I,i F B,iK,j M K,d D L,l A I,y3,j O O])
]
private def rsB22 : List (List Lit × List Cid) := [
([N F I K,N G O Q,E1,G4,B7,P F G K,U6,A2,Y9,X7,B8,J0,N I K R],[a0,a1,a8,a4,a3,a5,j D D,d E B,bJ,b6,a B F,hK,y7,g K R,q3,e T Q,c2,n2,i D F,i D I,iK,d D L,l A I,j O O]),([S3,G8,E7,W4,A2,Y9,N I K R,U9,P F G K],[a0,a1,a8,a4,a3,a5,b8,b4,c7,d R J,iK,j1,e F M,b7,i D F,f R M,nK,aF,c2,e T Q,f J R,m S D,dA,o0]),
([A7,N G K O,R9,J4,B7,A9,G2,D4,A4,W4,G8,A6],[a5,a2,b8,g E D,l T I,xL,e I I,d G I,d G R,j M K,g E K,a L F,y3,oD,j T I]),([Y9,P F G K,B8,N I K R,A9,R9,J4,D4,A4,A6,E7],[a1,a8,a4,a3,b0,a5,a6,b8,cT,c7,e D G,i8,b2,e F M,a M L,q5,f I K,hK,d1,cL,nA,f T D,g B F,q3,t1,a B E,h9,e R Q,n A S,f S S,n A T,z4,c2,d2,n2,b G B,j K Q,j L L,i D I,b M T,mO,d F J,y3,d D L,b I A,i D O,n A R,v2,d D M,c G G,j S K,i F B,e L S]),
([G2,E9,B7,E1,B8,A9,R9,J4,D4,A4,W4,A6,O9,P F G K],[a0,a1,a8,a3,b0,a5,a2,xD,b S G,f S S,e D G,a M L,i8,f I K,d1,y7,n3,j Q M,iJ,mS,a J R,mJ,h9,j G I,d F J,d D M,n A T,z4,c2,d2,n2,d T I,i D I,i D O,l A I,d D L,c G G,v2,j O O,j S K,i F B,e L S]),([N K M R,A4,A7,X6],[a0,a1,a4,a7,a6,hD,e E F,b4,b6,b2,f J K,b7,f T T,n0,f1]),
([A4,E7,B8,A9,B3,G3],[a0,a1,a8,a9,a4,a3,b0,a5,b8,hG,n A M,i9,b4,bL,c7,wQ,i8,uB,b7,mQ,a M L,q5,hK,f S J,v4,cL,nA,f S A,q3,d D G,t1,a B E,n A Q,n B A,b S E,j M E,y3,n B B,iK,j1,i D F,f R M,n2,aF,c2,n B D,lR,e T S,f J T,g B I,dA,oK,o0,lM]),([A7,D1,L7,D4],[a0,a9,a3,a7,b8,z6,oQ,f L R,f M F,v1,e E F,y3,lR]),
([I0,P G K Q,K6,S3,N G K L,B4,Q2,E7,F3,I9,D4,U2],[a8,a9,a4,a3,a5,b J E,l S B,c8,e1,v1,f3,y7,l9,sR,i D F,h6,m1,m7,sL,c R S,lR,l K E,i4,l F A,l B S,l K R,tT,h T K]),([A1,S9,Q1,P F K O,P D F K,D1,A2],[a0,a1,o3,c0,i R F,j5,h F S]),
([K6,S3,D1,B8,N G K L,P D F K,B4,Q2,E7,D4,U2,G3],[a1,a8,a9,a4,a3,a5,a6,b8,n8,c7,d R R,iK,v1,b2,hK,y7,l9,uS,y3,h0,q3,lR,n B F,f M F,z4,sR,i D F,i D R,sL,c K G,d L Q,l F A,g K G,n B G,e O E,l2,n B I,sG,m A O,g T T,m1,c G J,l K E,l K R,l B S,i Q L,e M B]),([A2,N K M R,B7,P G K O,N G K L,D1],[a8,a3,a7,a5,hM,hK,h0,q3,l2,nK,sG,i D F,i D Q,m8]),
([N F G K,A1,L7,P D G K,N K M R,N G K L],[a8,a7,a5,m8,c R S,h J M,i4,w7]),([S3,E7,Y2,N G K L,B4,B8,P D F K,Q2,D4,U2,G3],[a1,a8,a4,a3,a5,c7,iK,f O D,d4,q5,q3,dD,n B F,n B K,z4,c8,f3,m7,n B L,h J K,i D F,w7,nD,i4,a A T,wL]),
([L0,A1,E7,O6,D1],[a8,a4,a3,a5,a J A,c7,a I T,q5,hK,q3,w7,nD,i4,a A T,wL]),([I0,P F G K,Y2,I1,N G I R,B8,A9,E7,J1,Q2,I9,D4,U2,B4],[a1,a8,a4,a3,a5,b8,a J Q,b A T,c8,c L T,cD,c B B,f O D,f O E,d4,f3,a M O,n B M,q3,oQ,z4,n B O,i D O,i D R,xI,c S R,c M E,zT,a F S,i4,w7,h J O,c O K,b G O,j O F,j S J,h M J,e K S])
]
private def rsB23 : List (List Lit × List Cid) := [
([A1,A2,W5,G2,D1],[a0,a1,bS,b4,c0,wS,b7,j5,h4]),([P F G K,A5,I1,B8,D2,G2,A9,D4,E7,I9,U2,A6],[a8,a4,a5,a6,a2,b8,v0,c7,h2,b2,n3,f O E,f O G,f O M,d4,mE,fB,h0,oQ,t8,d2,b G B,j K Q,l A J,j M K,n B Q,l2,nK,n B R,i D R,lO,qS,gR,l S K,b G O,xI,zT,j O F,j S J,i E T,uO]),
([B5,D1,B3,G2,P G K O,B7,B8,A9,D2],[a1,a8,a4,b0,a5,a2,b8,f T E,lO,c8,hM,d1,qL,n3,wQ,h0,e F D,nK,v4,l2,f E A,i D R,l S K,sG,i L D,qS,gR,eI,b G O,a T E,uO,eG,j S J,xI,zT]),([E7,B3,B8,A9,G3],[a0,a1,a8,a9,a4,a3,b0,a5,a6,b8,n A M,n B E,i9,bL,c7,b A Q,wQ,v0,h2,i7,cA,mQ,hK,d1,qL,y7,l9,l6,v4,d4,fB,q3,e F D,c O B,n B F,z4,d2,i5,j K Q,l A J,n B M,l A I,e I I,tA,yS,c R S,wM,i4,n B T,f3,w7,e L A,n B O,n B R,m7,h J O,h S B,l S B,h O E,c O K,a M G,e K S,b G O,eG,j S J,xI,zT]),
([G2,L7,D3,A9,A2,Y4,A1,D4],[a0,a1,a4,a6,c0,b6,b2,b D B,e6,gE,mS,a O R,h9,t4,a K T,e K A,l Q D]),([L7,A1,A9,D3,B8,N J O R,B3],[a0,a1,a8,a4,a3,a7,a5,a6,b8,f T E,vA,i9,b4,c0,u6,g F A,g F K,b2,e1,c9,j Q R,e6,n D B,l6,y3,t3,g B I,i F J,i I B,j1,lK,l J D,lR,bS,e J G,cR,dL,c2,h J A,j I E,n B D,h I R,c O B]),
([A1,P J M Q,A9,D3,B8,N J O R,B3,V5],[a0,a1,a8,a4,a3,a5,a6,a2,b8,f T E,n D D,c0,b6,u6,g F K,b2,e1,fS,q3,e6,j5,e I S,aI,d B L,c2,lK,a O I,cR,h I T,e J G,e J I,a Q F,i I A,j I S,t4,dL,a S E,wR,i R S,l J B]),([J5,E1,D3,N J O Q,K5],[a0,a1,a4,a7,a6,a2,b8,l F M,c0,u6,b2,n3,e6,l J D,lR,dL,e E F,j G J,g A T]),
([N J O Q,D3,A9,I9,A6,V5,D8,J8,A4,J7],[a0,a1,a4,a3,a7,a6,a2,b8,b4,g2,c0,b6,o4,q3,l F K,b2,b7,e O O,f E S,f G J,f G K,g T J,y3,e6,f I L,d B L,f1,jA,v3,a O I,f T T,q2,e F E,i M M,e F M,n D F,e M E,a Q F,i G S,i I A,j F F,j I S,t4,dL,l G A,j T F,e G S,l G M]),([B3,B8,A9,G3],[a0,a1,a9,a4,a3,a7,a6,b8,n A M,n D A,i9,b4,g2,c0,b6,bL,b2,cQ,b B F,f O Q,f T E,j D M,vA,c9,cA,mQ,e6,f T J,b B D,j B R,g A R,g B K,e E Q,jO,n D E,e9,f G B,wK,iL,n D G,f F O,y5,g B I,h9,j Q R,g A T,mS,y3,e E F,lR]),
([B1,A9],[a5,a6,xD,j B K]),([N E Q S,E3,A8,G6,E1,N B E J,J8,R0,P J M R],[a0,a1,a4,a5,a6,i S O,c0,fB,b2,g S Q,e6,d J B,i S D,g A I,j S A,mT]),
([E1,B5,E2,R0,F7,A9,K3,M8,P K M S],[a0,a1,a8,a4,a3,a7,a6,a2,b8,m M K,n D J,c A S,b4,g2,c0,hF,b2,m6,g G G,c9,y2,c2,e6,n D I,a K O,gL,y8,jR,g B F,e2,wK,j Q O,iL,dI,w0,e E M,yD,rQ,l K S,d E T,h F B,g B O,o0,dA,yT,sD,h A F,h A J,j S K,g T A,mT,d J B,g A I]),([B5,E2,R0,F7,A9,K3,M8,P K M S],[a0,a1,a4,a6,a2,b8,m M K,n D J,n D L,b4,g2,c0,b2,m6,y3,c9,e6,j Q M,a K O,g B L,i O A,wK,eG,e M J,iL,h A F]),
([O8,J4,P F J Q,K3,I1,M0,B6,B3],[a0,a1,a4,a3,a7,a6,b8,c0,e2,b2,gL,e4,e6,g B L,eG,nQ,y3,dI,w0,m0,yD,g A I,l K S,mT,g B O,j S K]),([D8,A4,D3,A9,R0,K3,I9,M8,P K M S],[a0,a1,a8,a4,a3,a7,a6,a2,b8,n D J,b B Q,g2,c0,cT,q9,b2,m6,mK,e I K,e6,a O D,x3,y2,g G G,e T D,f I T,jR,i G Q,n D I,v3,e2,n D M,g B Q,qG,e K B,lK,h F F,cR,iR,v7,h F E,j K K,n D O,e K E,y6,h L S,h M I,dF,a L E,i S D,j J Q,j J R,y3,dI,j S A,i S S,w0,c Q D,m0,h G Q])
]
private def rsB24 : List (List Lit × List Cid) := [
([A4,R0,A9,K3,M8,P K M S,D3,I9],[a0,a1,a8,a3,b0,a7,a5,a6,a2,b8,n D J,e E Q,n D Q,g2,q9,m6,mK,e I K,a M L,d1,f S K,tM,f T E,f T G,e8,i B I,y2,jR,g B L,d G Q,e2,y3,gL,n D O,f A G,f K G,nQ,a B Q,a F L,dI,g E R,e A M,rQ,h F A,c J E,cR,g J Q,g K M,n D L]),([B5,A7,D2],[a8,a4,a5,a2,e9,c8,d4,oS]),
([A2,E1,K6,I6,B4,P D E Q,A1,X4],[dF,qG,i S R,h E O]),([E1,I6,A7,W2,K6,A8,A9,D3,P D E Q,B4,A1,X4],[a0,a1,a4,b0,a7,a5,a6,a2,g E B,n D T,m5,q9,h F L,e1,g D K,f S B,f S K,yL,b F T,uL,c T B,bI,i S R,a I Q,g R G,e R E,c I B,uQ]),
([I6,P D E Q,A7,W2,K6,A8,A9,D3,B4,A1,X4],[a4,a5,a6,b8,b B F,n E A,b2,b A K,lQ,f S D,i M S,e1,xE]),([F0,P D E Q,R0,A9,D3],[a4,a3,b8,f T G,j J Q,a I A,e4,o4,h O L,e R D,a Q G]),
([A2,E6,D3,A9,K6,R0,P D E Q,A1],[a0,a1,a8,a4,a5,a2,b8,n E D,dF,b6,fB,y3,iA,f3,i S R,i G Q,i S D,qG,j S A,h E L,h E Q,j F Q,c O K]),([O7,D3,A9],[a0,a8,a9,a4,a3,a7,a5,a6,a2,b8,t4,n D J,b K S,d K F,d O D,e E E,e E F,e E G,j Q D,b2,e4,b B Q,m6,b B S,b D E,e6,g G G,a O D,jR,i G Q,n8,n D I,a O M,c A R,e2,b1,mS,e E J,n D R,h2,c O A,c O B,n D S,fB,aM,a K M,w1,n E D,n E E,y3,e1,d1,f T F,i B I,e G S,bI,i S R,f Q I,a I Q,e R E,j S K,g K B,c L G]),
([B7,D3,A9],[a1,a3,a7,f T E,z1,e8,e2,gB]),([A8,A1,D3,A9],[a0,a1,a4,a3,a7,a6,b8,z1,n E G,c0,n9,q9,b2,e4,xB,gB,g G S,e1,b1,e6,g I D,c2,eD,bS,e J A,o3,z2,n B R,cJ,dO,b M E,d B Q,h E Q,i Q F,j B J,j J A,g L K,z0,y3,lK,l G D,cR,iR,c O K,i Q E,h E O,j J B,j E Q,d T T,dI,e I D,i F F,g I A,j F Q,j I R,j T I,i F Q,i T Q,g M E,h K O,w5]),
([R9,D3,A9],[a0,a1,a4,a3,a6,a2,b8,n D J,c0,c D R,e2,b2,mQ,vA,n D I,e6,bD,c B B,g B K,oF]),([A6,D7,G7,Q7,D3,A8,I5,J6,V6,W0,N B E I,W4,Q4,N I J S,L4],[a7,a6,a2,l A Q,n9,g G S,g I A,hL,x3,d I B,d I F,j E Q,qE,g S L,e I D,i F Q,u4,g I E,j I R,d Q G,d I E,i F F,j T S]),
([G5,N B E I,P D L M,N E J S,E1,M0,A9,G7,N F J R,D3],[a4,a3,a7,a6,b8,j J B,z1,n E J,b2,gL,e4,n9,n E I,g I D,j R K,i F F,d E I,h E S,u4,a L R,mB,jT,c G E]),([W4,G7,Q7,D3,A8,I5,J6,V6,W0,N B E I,A6,Q4,N I J S,L4,B5],[n E K,o0]),
([B9,E1,D3,A9],[a0,a1,a4,a3,a7,a6,a2,b8,b B F,z1,n E G,n E J,b4,c L M,c0,b6,b2,bD,e4,rT,o4,n9,xB,iO,gB,g G E,g G S,n E I,c9,e6,v5,l G I,cG,g I D,w2,c2,h9,l6,f B J,g B L,e9,f A B,cE,z7,j E O,j E R,f F S,g B T,j B J,d J K,e G R,a O B,eF,g R O,l I K,g L I,gL,jA,v3,bQ,f T S,u8,i R M,n E L,dI,g I A,n E M,h E B,h E G,i F Q,i R E,j I R,b Q S,dL,u9,l A A,i F G]),([G7,G6,G3,A9,M3,D3],[a0,a1,a4,a7,a6,b8,n D J,z1,n E G,n E J,b6,h E B,b2,n D I,rT,iO,g G S,n E I,i F Q,i F D,c D E,cG,d F S,j I R,z7,y3,e9,dL,j B J,eF,a K K,jA,g A M,l A A,b Q S,i F G,u9])
]
private def rsB25 : List (List Lit × List Cid) := [
([W0,N J Q S,G2,A4,V0,N K O S],[a0,a1,a4,a6,j S J,j T A,b4,b6,b2,b7,dE,mO,f1]),([E6,D3,A9],[a1,a4,a7,z1,n E G,n E J,rT,o4,e1,n9,iO,gB,l F F,n E I,cG,c2,e9,n2,eF,l O O,j B J]),
([Q3,S7,D3,W0,D9,Q7,D1,A2],[a7,b8,f D R,eE,w6,rA,l G B,dS,j T Q,l G E,dL,j I G]),([M3,D3,A9],[a0,a1,a4,a3,a7,a6,b8,z1,n E G,n E J,n E S,b4,b2,e4,e1,n9,gB,gF,gL,jA,h E S,c9,b1,g I D,c2,g A I,l6,cE,g B Q,h F F,e R T,n E T,i F F,b R E,j R K,lQ,dI,n E O,g I A,n E Q]),
([G6,G7,D3,A9],[a0,a1,a4,a7,a6,b8,b B F,z1,n E G,n E J,n E S,fJ,b4,q9,b2,n9,xB,iO,g F T,g G S,n E I,a G J,jA,b7,a M I,c D E,o0,h4,f1,c D B,y3,g L K,g R O,z0,d I B,n E O,v3,gG,i5,u8,zL,g R M,c R M,c J E,a O I,a O T,j E Q,j E R,e I D,d I F,g I E,a L J,g M F,i F S,i F Q,j T S,j I R,d I E]),([G7,D3,A9],[a0,a1,a4,a3,a7,a6,b8,z1,n E J,n E S,n F B,b4,c0,b2,e4,n9,gL,g I A,rA,b7,e6,g I D,dI,f1,g B L,z0,j E O,j R F,c D J,n E O,y3]),
([D3,A9],[a0,a1,a4,a3,a7,a6,b8,z1,n E G,n E J,n E S,fJ,vL,b4,b2,e4,w6,o4,n9,gB,g F T,jA,c9,b7,b1,w2,c2,l6,f1,f A B,uO,g0,cE,mO,rA,l G B,g B Q,c D E,e G O,y3,vE,l G D,j T A,j I E,d I E]),([A8,E1,Q7,Q3,B7],[a1,a8,a4,a7,a5,f Q Q,gB,d1,l4,c2,d2,z7,a J D,hD,a J B,l G D,e K S,eE,c8]),
([B8,A6,A9],[a8,a4,a3,a5,a2,b8,n D J,mF,e4,n D I,c7,c B B,oT,y7,d2,l A J,j K Q]),([G6,Q7,Q3,A9],[a4,a3,b8,mF,mQ,c7,n F G,c D E,e2,y3,n F F]),
([Q7,Q3,A9],[a1,a3,a7,b8,n F I,e4,g D T,rA,w2,f A B]),([F0,Q3,B3,E7],[a0,a1,a8,a4,a3,b0,a5,a2,b8,b4,c7,e4,b7,a M L,d1,eG,f A B,f K B,f M J,g B L,w2,d4,m6,oT,cL,v0,h9,jD,t1,lM,oD,o0,aF,dA]),
([Q6,D5,G3,E7,O7,Q3],[a0,a1,a8,a9,a4,b0,a5,a2,b8,j Q D,c7,e G J,a M L,f A B,f K B,f M J,g B L,d4,m6,cL,v0,h9,uT,t1,lM,o0,dA,aF,oM,oD,j R G]),([N A E J,W4,A4,B7,A7,D5,J3,X7],[a0,a1,a8,b0,a7,a5,a6,a2,b8,b6,a M L,d1,g K R,vG,gL,nQ,dI,g E R,w0,yL,f J O,jR,oM,h9,dA,lM,o0]),
([G4,D5,A7,K5,J3,E7],[a4,b0,a7,a2,b8,cL,nA,v0,q6,c7,t1,f S K,n F M,e T M,e T Q,w0,j M F,dI]),([D5,A7,E7,K5,O7,Q3],[a8,a4,a3,b0,a7,a5,a2,b8,c7,e4,f S K,oT,n F L,n F O,i8,d4,n D S,f9,wA,f M D,j7,w0,hQ,dI,i4,j M F,c S A])
]
private def rsB26 : List (List Lit × List Cid) := [
([D1,A1,A7,E7,E1,Q3,G6,A8,W8],[a0,a1,a8,a4,b0,a7,a5,a6,a2,f9,e I R,c T J,c7,n9,bT,wA,j7,bI,cT,q5,d1,f S K,b1,hQ,yL,h2,oQ,i4,m0,h3,wL,f Q D,l K S,a A T,f M L,y8,j S K,a F I,c S K,c R L,g J K,f L Q]),([P A E J,I1,E1,A8,Q3,G6,W8,M0,B7,A7,G2],[a0,a8,a7,a5,a B Q,b5,hM,d1,f A G,e E J,yL,l K S,m0,f A E,g A I,j S K,mT]),
([I1,A1,B3,G2,J3,E7,B6,Q3,G6,A7],[a0,a1,a8,a4,a3,b0,a5,a2,b8,n F K,yD,b6,c7,e2,b A I,y3,a M L,f R F,d1,f S K,n F R,e E M,d G Q,d4,rQ,v0,e J S,n F S,lM,g K M,h9,d F B,cR,mS,h F A,h3,n D O]),([A1,J3,A7,B3,G2,E7,B6,Q3,G6],[a1,a8,a4,b0,a5,a2,n F T,c7,e T M,wA,a M L,d4,jR,v0,h9,lM]),
([F5,V5,B7,A8,W8,X7,D7,O7,A7],[a8,b0,a5,a2,a M L,f J O,g E K,jR,dA,uT,d G L,d G G,f S G,b Q R,l E E,f S E,d G J]),([M0,L8,W8,I1,D7,B7,E1,G2,Q3],[a0,a1,a8,a4,a5,mT,b4,d A A,d1,j T I,b7,j S K,oD,f1,aF,mO,dA,d T I,f K E,l K S]),
([G8,V4,E1,Q3,A8,W8,I1,X7,A7,A4,W4,D7,B7,G6,O7],[a0,a8,a5,a2,d O D,e E E,hM,y1,d1,e R O,b1,uT,m0,g A I,n G D,a J K,g K F,n0,l T I,y8,h B E,oL,qB,l K S,f J I,e O J,d B J,j S K]),([J3,A7,Q3,A9],[a0,a1,a8,a4,a3,b0,a5,a6,a2,b8,n D J,mF,n F J,g2,c0,b2,e G E,b A I,c7,n F K,b K S,b R R,b R T,e E G,e6,oT,qL,f S K,y3,tM,n D A,b L S,d G Q,c A S,e2,n F Q,b1,e A M,yD,n G A,rQ,c8,n D S,oS,i8,a I G,cL,nA,t1,o0,n G B,n G E,y2,h9,n G D,mS,g A I,h3,m0,n D L,h F A,i B F,c J E,f J S,g J Q]),
([A7,Q3,A9],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b8,n D J,mF,n F J,n G F,g2,c0,b6,b2,e4,c7,n F K,e E G,j Q D,e6,f A B,f K B,f M J,oT,y3,g B L,g R E,a I G,d4,n D A,n F L,c A S,m6,wL,cL,nA,v0,e2,yD,h9,g K Q,t1,lM,c S E,o0,g A G,n G E,zL,n G B]),([P J Q S,N E G L,Q3,O6,D1],[a8,a4,a5,a6,e L S,a J D,eE,b2,c G J,a J B,c8,h0,e K S,nR]),
([N E F L,D2,Q3,D1],[a4,a G Q,cD,a G O,bS,lO]),([Q3,A9],[a1,a8,a4,a3,a7,a5,a6,a2,b8,n D J,mF,n F J,n G G,b2,e4,c7,n F K,uF,z4,c2,i B D,i B E,h0,i A T,f I K,d1,d2,i A S,y3,i B F,n G I,j S K,l G F,b E B,b G T,i5,n D A,b E A,v2,j S F,d D L,i8,n G J,wT,b F D,rS,zT,w0,j S J,d T E,b G O,i I M,c R D,c G I,rJ]),
([J3,P D F O,M4,G7,P F O R,G1],[a4,i J Q,x8,a G T]),([O7,P D F O,P F O R,K5,Q6,G3,G5,J1,B5,P D F L,A9],[a8,a9,a4,a3,b0,a5,a6,a2,b8,zR,c D A,z1,bO,c8,b F J,b2,e G J,g F Q,cL,d7,h K E,h0,j K O,f O G,i B D,a D T,l2,i B B,f I F,qS,sG,tE,h F K,h F M,j L S,j M M,c L A,m1,o0,a D B,l B R,g K G,bQ,e O G,i Q M,h A R,h Q O]),
([B5,G5,I1,P F O R,A9,U1,E1,G1,D2],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a6,b8,mF,bO,e9,lO,c F O,t6,l J O,c8,c D K,b2,e4,wQ,d4,l J Q,c D A,i G L,h0,uK,v4,tO,e2,l2,c A O,cJ,sG,n G L,c A S,n G M,iO,c I D,e O G,h A M,x8,i K L,h A L,c I J,h E M,h E Q,xI,d S D,o0,h Q Q,zT,l I I,j O F,bQ,h A R,i Q M,h Q O]),([A2,N A J K,K5,A9,L5,A1,G5],[a0,a1,a8,a4,a5,a2,mF,bO,eD,b4,c0,c7,d7,h E Q,b7,j5,c2,d2,h4,o3,aF,i Q T,f3,j L M,iR])
]
private def rsB27 : List (List Lit × List Cid) := [
([Q7,Q6,P F O R,G3,G5,A9,I9,M5,A1,E1],[a0,a1,a8,a4,a3,b0,a7,a5,b8,n D J,mF,n F J,b4,u6,c D K,g F D,e G J,n D I,wQ,c7,b7,c A A,g F S,e2,v4,oD,f5,xB,f Q Q,cJ,j L J,z7,aF,c A T,c J M,l4,f3,c A S,e S J,m7,n G Q,cD,q4,m I K,vD,j M M,c M E,h M J,i A M,i I I,d S D,h T L,l I I,tT]),([I0,Q6,K5,A1,P F O R,I1,N G I Q,E7,K6,J1,N E G L,O7,E8],[a1,a8,a4,b0,a5,a6,b8,t7,c M E,cT,e1,cD,q4,wQ,h2,y7,wT,i I J,v4,fB,xI,c L B,c S R,m1,f3,zT,a D B,a F S,l K R,m7,j O A,j O F,g K J,i4,nS,e S J,tT,h M J,h T L,i I I]),
([Q6,G5,A1,P F O R,I1,A9,E1],[a0,a1,a8,a9,a4,a3,a7,a5,a2,b8,mF,bO,b4,c0,t6,u6,l J O,e4,c7,d7,b7,l I S,l J Q,c A A,uK,sS,c2,d2,i3,tO,f5,aF,i5,l J T,c A O,f3,n G R,c A S,i B D,n G S,a D M,j5,o3,c R B,h4,j L M,i Q T]),([D5,E1,I1,A9,D2],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,b8,mF,bO,t6,w0,h2,c7,d7,g4,d T E,qT,dI,fB,q5,i E S,b A A,n G O,f3,n G T,i J Q,j M J,rA,q4,g M L,iR,i B D,g M A,bA]),
([O7,A1,I1,E1,V5,W8,G7,A8,G6,J0,B7],[a0,a1,a8,a4,a5,a2,d K F,e E E,hM,f I K,sS,d7,b1,h0,c2,d2,i A S,wT,d T L,d M K,c G G,cD,z0,x1,rJ,j5,z2,n B R,c R E,d B L,xT,j O B,l K S,i T L]),([A2,M4,E1,N G I Q,G7,A8,W8,I1,G6,X6,Y2,N E I M,V5,A1],[a0,a1,a8,a4,a7,a5,d A K,d T L,a A R,c0,n9,h D K,d4,rJ,j5,b1,z0,z2,d B L,h E E,n B R,d M K,xT,x1,l K S,c R E,i T L,j O B]),
([I0,N D J Q,M5,J0,N I K M,N E I L],[a4,c M F,cD,jG,gO]),([A1,V5,G7,A8,W8,I1,G6,Y2,E1,J0,N E I L,B7],[a1,a8,a7,a5,a2,n I B,cJ,a J M,f O E,sS,d7,f Q Q,yL,fB,z7,d2,l4,m0,f3,hD,d T L,u4,l G D,e K S,n I E,a D O,n I D]),
([B5,G6,B7,G7,A8,M5,J0,D2],[a8,a4,a7,a5,lO,c8,cJ,hM,d1,yL,h0,z7,m0,l2,u4,h E D,h E F,x1,f D F,d M K,i A O]),([A2,P I K R,K5,A1,D1],[a0,a1,o3,b4,c0,i Q T,b7,j5,h4]),
([E1,I1,D2,A9],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b8,mF,bO,n I A,b6,b2,e4,v0,c7,d7,cA,mQ,i F D,uK,f O B,d4,d2,n F G,e E Q,i5,d L I,rS,e2,yD,a S S,z0,z7,n I G,i B F,qO,m0,c A S,u4,a R O,n I F,b O F,n I I,cD,c M F,gO,e7]),([I0,R6,N I J S,P I Q S,P F O R,I1,N G K L,N D J Q,P G K Q,B6,B4,N E G L,M5,N I K M,N E I L],[a8,a4,a7,b8,c M E,n I E,c8,q4,h M J,d S D,f3,i I I,l K Q,l L A,m7,nS,h T L,tT]),
([P M O T,P F O R,P G K Q,N B J Q,P E G K,W4,D2,D1,A2,P I K R,N I J S,P I Q S,I1],[a7,b8,l K Q,l L A,nS,n I I,f E D,c F O,o0,i Q M,h A R,h Q O]),([I1,D2,A9],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,b8,n D J,mF,bO,n I J,c0,b6,e E A,h2,b2,e4,b A Q,wQ,v0,c7,d7,d T B,y3,fB,h0,i F D,uK,l J R,l6,v4,f O F,f O G,d4,sS,d2,eG,j M L,jD,n D A,fL,c O B,j M A,j L L,i E T,c D E,i G B,i G I,jS,c K G,c R S,b F F,j R O,g K G,g K J,i4,e O G,e S J,h O F,n I K,l2,sG,n I L,d S D,h O D,j I M,lO,j5,o3,h J T,i R I]),
([A1,A2,Y2,A9,F5],[a0,a1,a8,a4,a3,a7,a5,a2,b8,mF,bO,b4,c0,a J M,d4,e4,c7,d7,b7,j5,fB,e I S,o3,z2,xA,d2,h4,f3,sR,n I I,i D S,i Q S,sL,j L L,mR,hD,i5,b M L,b M Q,y3,f B Q,i R M,j K Q,i R J,eD,g L M,a T M,e2,n G Q,h E K,h G J,j L D,tD,dI,d M S,gJ,h K M,h K K,h K J,e I B,v6,bB,j M R,l M A,i T I]),([J0,V4,E7,N I K R,P D F O,E1,A2,B9,L2,G7,A8,P D F L,B5],[a1,a8,a4,a3,a7,a5,a2,b8,cL,h E F,c7,n9,cJ,d7,bD,e4,d4,u4,yL,d2,v5,f K T,f Q T,m0,d T S,c I D,h F K,e O G,g I A,g I D,l I I,d T E,dI,d T T,f E D,j L M,i R E,c K J,h R B,g J I,h A T])
]
private def rsB28 : List (List Lit × List Cid) := [
([V2,L2,A9,B6,M4],[a8,a4,a3,a7,a5,a2,b8,j6,b B D,bO,b F B,d R T,e4,b A L,aL,d7,lA,n9,y7,g I D,l B A,i B D,j L F,tE]),([I2,B6,N I K R,P D F O,P D F L,B5,A9,A2],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b8,mF,bO,b L D,e2,b2,e4,c7,d7,z7,h0,d2,l2,i5,j L A,j L L,f K T,n I R,y3,g R S,n I Q,a G O,g R J,gO]),
([J0,M5,A2,P B D K,F5,P D F L,N I K M,L5],[h F G,h E M,a M B,f G R,f E F,uR,a D Q,a R K,h A B]),([B6,N I K R,A9,A2,F5,P D F L,P D F O,B5],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b8,n D J,mF,bO,n I S,b6,e2,b2,e4,cL,g F I,n9,cJ,h0,i F D,f O G,f O I,d4,gM,l2,z7,tA,a D T,l B A,f I D,v9,a M D,c G B,n I T,b F B,rS,j6,i G B,l A M,tE,l M O,j L M,d S L]),
([B8,A9],[a3,b8,n D J,n F G,n A M,mQ,c D R]),([V2,M4,A9],[a1,a8,a4,a3,b0,a7,a5,a2,b8,b B D,n D J,mF,bO,n J B,e4,aL,wQ,d7,b F B,lI,rS,d S D,n I R,y7,l9,sS,v4,c2,d2,cL,i G B,l A M,sG,j L A,i8,qS,tE,l A K,n I M,l K L,tA,l M O,d S L,j M B,j M M,aR,i Q L,bQ]),
([P D F L,D5,A9,A2],[a0,a1,a8,a4,a3,a7,a5,a6,b8,mF,bO,n J B,b6,c D R,b2,e4,cL,cJ,h0,i F D,i8,l2,z7,n I M,n J D,xA,n I O,h E M,h F G,c F O,a E B,f E I,n J A,a E M,a R M,f G T,h B J,a D Q]),([G5,Y3,X6,N I J S,N G K Q],[a3,b8,j M M,c D K,e4,tB,l A K]),
([G4,F5,E8,D5,K7,E7],[a1,a8,a4,b0,a7,a5,b8,q6,c7,wQ,y7,d2,v4,d D G,f T B,n J F,dI,g I A,l A T,i A S,b G Q,d D K]),([F5,D5,A9,A2],[a8,a4,a3,a7,a5,a2,mF,bO,n J E,l I T,c7,d7,n3,yB,sR,n J G,i8,n I O,lO]),
([D5,A2,A9],[a1,a8,a4,a3,b0,a7,a5,b8,mF,bO,n J I,e4,wQ,c7,w0,n I M,uK,v4,dI,i8,d D G,q6,i E T,j M M]),([I1,G6,A9],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,b8,mF,bO,n I M,n J B,b4,b6,b2,e4,wQ,c7,d7,i8,c D E,e2,b7,i F D,uK,v4,d2,a G F,cL,nA,y3,cJ,z7,d D G,i5,t1,yL,hD,i E T,z0,m0,e B E,j O I,f1,u4,d A T,d D L,e J S,g K F,x1,i A O,i A S,o0,d I F,l G D,g S L,e O J,h B D]),
([M5,G4,B7,W8,A2,G7,J5,N G K R,F5],[a1,a8,a3,a5,a2,b8,q5,y7,l9,oD,d7,e4,tA,b G B,c2,e8,l A K,e D R,nA,b J J,i F B,a B E,d D Q,d D M,b I A,j Q B,l B T,i O S,bQ]),([G4,G6,A8,G7,W8,A2,F5,E7],[a1,a8,a4,a3,b0,a7,a5,a2,b8,nA,v0,q6,a G F,c7,wQ,cJ,d7,u5,e4,a B F,d1,y7,v4,yL,w2,d2,nE,xA,z7,d D G,m0,a B G,f T D,u4,l A S,n J L,i5,tB,j L D,bD,f B Q,f K T,e I D,d A S,d D K,v5,c I D,e S K,a M R,i A O,e O G,h O J,i F Q,g L I,d F S,a I O,q1,d D D,u8,h B F,g M B]),
([A2,A9],[a0,a1,a8,a4,a3,a7,a5,a6,b8,mF,bO,n J B,n J J,b6,b2,e4,c7,e2,rS,yD,n J K,i F D,cJ,xA,n J M,z7,yL,i8,n I O,m0,lO,c F O,u4,h F G,n J A,h E F,f G T,a D R]),([G6,E7,F5,I0,G7,B6],[a1,a8,a4,a3,a7,a5,a2,d L I,rS,c8,e1,cD,gD,e2,d7,u5,q5,d1,i F Q,cJ,d2,wT,nE,z7,l3,c M L,yL,xB,f Q Q,gO,m0,l4,a I K,u4,e K S,g L E,a R O,eT,h O J,n I E,g L I,a E S,j L D,a E R,d M K,g S G,wL,a A T,g M D,u8,h M S,a F J,c R R])
]
private def rsB29 : List (List Lit × List Cid) := [
([W8,A9],[a0,a1,a8,a4,a3,a7,a5,a2,b8,mF,bO,n J B,n J O,b4,c F D,e4,c7,d7,e2,cT,c8,cD,gD,c M J,b7,y7,l9,z4,d2,cJ,n I M,i F Q,n B O,aF,yL,n J Q,sR,f3,g I A,l A T,l L J,l L T,i A S,wT,b G Q,b T A,b F A,n J D,rL,gJ,c S B,b T E,lA,g K J,i4,e S E,tT,h F J,h F M,iR,tB,j L F,tA,l B A,l M O,d K D,h T O]),([V2,Q0,A9,M5,Q4],[a0,a1,a8,a4,a3,a7,a5,a6,b8,b B D,mF,bO,n J B,n J O,n J R,b4,b6,t6,e D G,yF,b2,oG,rL,c S B,aL,b F B,cT,c8,b7,n9,b I Q,i F D,f A M,f A Q,i4,sS,d S L,n I M,gM,z7,l A K,aF,j S F,l B A,f3,e K S,m7,m I K,j M B,j M M,aR,h T K,tT]),
([D9,M5,A9],[a1,a8,a4,a3,a7,a5,a2,b8,mF,bO,n J O,sE,b M D,e4,c7,d7,cT,c8,cD,cJ,b M E,iM,y7,n I M,c M L,yL,f S E,l A K,d T S,b G Q,l K L,n J S,gO,wT,a I K,f Q Q,l I I,h T R,l4,tT]),([M5,A9],[a0,a1,a8,a4,a3,a7,a5,a6,b8,mF,bO,n J B,n J O,n J R,n J T,b6,b2,e4,c7,e2,cT,c8,cD,q4,yD,i F D,y7,u4,cJ,n I M,z7,l A K,l A T,eT,c M L,d T E,o7,i K L,gO,h T J,c S Q,d S D,a F S,l B Q,i4,tT]),
([V2,A9],[a0,a1,a8,a4,a3,a7,a5,a2,b8,b B D,bO,n J B,n J O,n K A,b4,e4,aL,d7,b F B,d R T,c8,b7,d2,lA,n9,aF,i5,j L A,tB,f3,f Q T,j6,iR,g I D,h F M]),([A9],[a1,a8,a4,a3,a7,a5,a2,b8,mF,bO,n J B,n J O,n J R,n K A,n K B,e4,c7,d7,e2,c8,cD,q4,yD,y7,sS,d2,n9,cJ,j Q J,wT,i F M,b G A,i5,c M L,yL,gO,xB,f Q Q,g I A,g I D,rA,a I K,c J M,l4,d T E,dI,c D J,d T T,e G R,g L E,e S J,c D K,n J F,y3,l I K,i F O,c S A,tT,i0,fG,vO,h M L,g S I,i I O,h T T]),
([B9,A1,B6,J0],[a0,a1,a4,a3,a7,a6,a2,b8,c5,b6,e2,b2,e4,qA,n6,n9,f B Q,oT,qM,m S Q,g L M,c2,a A R,eD,o2,o3,eO,i O T,i R M,h K L,eS,g I D,l B A,i A T,wT,j E I,c R A]),([A5,A2,G3,F5,A1],[a1,a2,f B S,g E K,eD,c2,d B S,z2,i T Q]),
([E8,R3,D5,K8,I2,G3,O1,A2,A1,O7,B3],[yI,j R G,d B O,i B E,e I Q,o3,yA,d B I,j R F,i R D,e D B,l M O]),([A2,O7,P A G I,D5,K8,I2,G3,A1,F5,O1,B3],[a0,a1,a4,a7,a6,a2,c5,d O K,j R G,n K F,j R I,d I M,d K F,b2,n K G,eS,e6,e T M,i S L,jR,hR,dF,h9,h M D,lM,yG,h2,j R F,h L O,e D B,c K R,l L T,l M O,f A S,l B B]),
([O7,G3,G9,P B G I,P A G I,D5,K8,I2,F5,A1,B3],[a0,a8,a4,a5,a2,c5,i5,e E F,b G F,n8,d T T,n K I,e1,lS,d2,wA]),([A1,B6,I2,F5,J0],[a1,a4,a3,a7,a5,a6,b8,c5,n K E,e2,b2,n4,u1,qA,c6,c T D,n6,w8,yI,d O K,i5,q9,l I T,a O A,aA,sO,n K J,w6,xB,gB,g I A,l Q A,g L K,c2,d2,qT,o3,c J Q,i Q G,j I L]),
([G7,G3,D5,I2,K8,B3,F5,A4,J0],[a0,a1,a4,a3,a7,a6,a2,c5,d O K,j R G,b6,w9,b2,b G F,n8,fK,d T T,eS,sL,i F F,i F M,i F G,d E I,d A G,f F B,eF,b D R,l A M,f L B,j R F,l M O,e D B]),([G3,D5,K8,I2,A4,F5,A2,B3,J0],[a0,a1,a4,a7,a6,a2,c5,j R G,n K L,b6,w9,b2,u5,b G F,n8,nE,d T T,eE,c2,f J O,g E K,n0,gL,d E I,j R F,g A L,e D B,l M O]),
([N Q R T,M0,Y5,P M O T,S0],[a4,a3,a6,b8,l D R,e D Q,b2,e4,yR,g A S]),([M0,L8,D5,A2,B9,P M O T,Y5],[a0,a1,a4,a3,a2,b8,c I R,d E I,fO,d A A,e4,a B F,l E F,n K O,oT,l I K,c2,f T S,bQ,l A T,i Q D,qT,h Q I])
]
private def rsB30 : List (List Lit × List Cid) := [
([O1,A4,J0,I2,D5,A2,B9,P M O T,Y5],[a0,a1,a4,a3,a6,a2,b8,c5,b6,b2,bD,e4,v5,f K T,oT,w2,f A B,i F F,n K Q,f F B,eF,l B A,j E B,eS]),([B6,F5,I2,J0],[a1,a8,a4,a3,a7,a6,a2,b8,c5,n K K,e2,b2,n4,e4,qA,c6,d G S,n6,w8,e B K,c8,n9,b G F,qM,q9,aA,g J M,f I D,h E A,e9,n K M,f K T,oT,g S A,tG,n K R,d T T,g I D,i A T,wT,j E I,d A G]),
([D2,I5,N E K O,N L O R,N A J K,A2,N D F L,G4],[a3,c5,a E J,lO,a E E,tD,eD,hS,h K M,h G M,qM]),([K8,N L O R,J6,N E F L,K2,A4,N A J K,U6,M0,G7,N B J K,R7],[a1,a3,a6,d I B,qM,y4,g S A,b Q M,i F G,h G T,xM,g L D,g L L,h L B,tD]),
([A1,Y3,S7,D8,K2,A4,N A J K],[c5,lK,g L D,hS,h I A]),([W4,N E J S,A6,P D L O,N B E I,G9,B5,G7,B3,N I J S],[a4,a3,a6,c5,b2,fA,d G T,a L L,j R M,l A O,c G D,i F G,d I K,g T G,j F T,i R G]),
([B9,U6,B8,A6,D4,L8,Q5,J0,I3,Q0],[a0,a1,a4,a3,a6,a2,b8,c5,b D G,b D O,h8,d A A,c B B,j D F,j E F,bD,x6,f L A,f R A,g E J,l I K,oG,u1,d A E,c B D,oF,v5,g L K,g R O,c J M,w2,z4,f T S,b B G,a O B,g B R,g B T,e S I,uD,f A B,l A Q,g L T,h E A,e8,h J L,i D O,a B M,v3,o4,e1,c J T,e M B,u8,g L I,i R L,i R M,n K T,eF,mT,n L A,vD,n L B,d J M,n L D,h G A,h G S,i R G,i F G,jO,j R M,d E O,tQ,l T D,i Q B,g I G,l E D]),([A5,Q1,D1,E9,F5,D4,Q5],[a4,a3,a6,a2,g I G,b2,l G M,j1,e Q J,i D J]),
([M0,D8,P D I K,J8,Q5,D4,P M R T,E9,F5,E1,G7,M3,Y3,V5,L8],[a1,a4,a3,a6,a2,b8,c5,f G R,h G S,d E O,mT,c7,d A A,nJ,u3,d7,b J Q,qA,b O G,b R D,l D T,q9,i F G,c2,j R S,b M J,eS,j R M,l A B,l D L,mQ,c L J,d F J,n L F,aA,n L E,l E D,i5,f I S,i Q B,i R Q,v3,bQ,l I J,j1,f B E,g T K,l K J,e M I]),([E6,N L O Q,D4,F5,Q5,A4],[a3,a2,f F E,eF,j1,f L B,f K Q,e I D]),
([G2,P E J S,A2,D4,Q1,P O Q T],[a1,g E D,l I J,c2,f E D]),([R3,K6,P M R T,P D I K,J8,P G I K,Q5,A2,D4,O5,P F I Q,U4,N L O Q],[a4,a3,a5,a6,l E D,e I D,b2,f I S,g A O,i Q B,i R Q,l D L,n L J,j1,f G Q,f R M,g T K,l K J,v3,e M I]),
([Y3,J8,P D I K,Q5,D4,P M R T,F5,E1,M3,V5,L8,D3,P G I K,A2,A4],[a0,a1,a4,a5,a6,a2,f G R,c0,d A A,u5,b O G,e6,nE,jR,h9,f F R,j E Q,n L I,gF,mT,d E O,h G S,a B F,b M J,n L K,g E K,w2,d2,f A E,n L G]),([A5,K8,I3,N L O R,J0,A4,U6,Q5,F5],[a1,a4,a6,a2,b D D,b2,j E F,u5,f B S,f L B,g E K,cE,nE,g L K,eF,w2,g D A,f A E,i F M,n L A]),
([B5,N G M R,R9,N L O R,J0,Q5,F5,P D I K,P M R T,E1,M3,L8,P G I K,B8,P A G I],[a0,a8,a9,a4,a3,a5,a6,a2,b8,c5,b D O,a D E,g J M,c8,d A A,c D R,e D G,l1,e I G,dI,u1,f B G,i9,f B I,f I D,cA,xA,b B G,a L I,h D S,eS,f B F,e9,n L E,f G B,zL,wK,iL,n L L,b G K,u7,n L M,sL,iK,e I I,f B M,f K Q,g A O,g L J,eF,w4,h G T]),([M0,R3,F5,P M R T,A1,V5,L8],[a0,a1,a4,a2,d E O,c M T,mT,c0,d A A,cT,l E D,e6,i Q B,jR,o3,h9,c2,lM,e T M])
]
private def rsB31 : List (List Lit × List Cid) := [
([E8,A2,A1,E6,Q1,D4,P E I O,Q5,D3],[a4,a3,a6,e J T,h D Q,b2,l Q J,o3,i D J,i R F,j1,d Q M,f B M,i R K,eD,h G K]),([A2,Q1,B4,A1,D4,P G I K,F5,E6,Q5,D3,U6,W1],[a0,a1,a3,a2,c0,j5,h G B,n L R,g E D,i R R,j1,e J I,h I O]),
([I0,P G I K,D3,D4,P B G I],[a4,a3,a5,l Q A,e1,j1,f R M]),([L8,F5,J0,I2],[a0,a8,a4,a3,a5,b8,c5,b D O,n K S,d A A,e4,u1,j B S,hG,i9,j Q K,xA,b B G,c D R,e D G,e I G,cA,mQ,eS,j E B,g A G,n L E,zL,d I R,i5,jD,j R F,yJ,c L J,c T E,d G T,i1,tQ,b K B,aA,sO,a L I,n L O,n L T,f3,n K F,f7,e I I,n L Q,n L S]),
([I0,B3,I2,F5,D3],[a1,a8,a4,a3,a6,a2,b8,c5,e1,q9,e4,e8,wA,oT,lS,jD,sO,c T E]),([F5,J0,I2],[a0,a1,a4,a3,a5,a6,a2,b8,c5,n K S,n M A,b L D,b2,u5,e4,u1,j D F,b D Q,nE,b B G,uB,b G F,g F K,i9,fE,n M B,g A J,cA,d T T,i F F,i G T,eE,c2,oT,g E K,i5,jD,e I I,d G T,f E K,g E D,a L I,j1,h J A]),
([S3,V4,I2,I1,D0],[a0,a1,a9,a3,a7,a6,b8,c5,d T L,e F L,u6,j1,v1,l I T,yJ,c L J,o1,cA,dL,aA,eS,j T F,l J D,g M S,zI,f A I,i I E]),([Q1,G2,I1],[c B F,c B E]),
([N F G O,E6,A7,N B E I,G4],[a0,a1,a2,c I O,zS,b6,qB,n0,y8]),([B3,A7,J0,A2,I2],[a0,a1,a8,a3,a7,a5,a6,a2,b8,c5,n M D,g2,b6,d7,oS,e4,b G F,aG,a I G,d4,uK,b G I,jD,n M E,yJ,a T L,i3,dL,l J T,j T F,eS,b D T,zI,jA,b D S,f J E,n M G,j F M,qT,w0,w8,i9,b5,f J L,g K R,n0,c J D,e9,h I S,e J G]),
([B1,J0],[a6,b D O,b D Q]),([A7,I3,J0,I2],[a0,a8,a4,a3,a7,a5,a6,a2,b8,c5,n M J,n M D,e4,u1,g F L,n M I,d T L,j T D,uK,b B G,c8,q4,c T F,jD,sO,yJ,lS,g R G,n L T,dL,bT,j7,i9,j T F,hQ,w8,c S I,i4,w0,d T E,qT,i I M,j F M,g3,c G Q,g J K]),
([G2,J0,I2],[a1,a4,a3,a7,a5,a6,a2,b8,c5,n M J,n M D,i3,n3,e4,d T L,uK,l J T,jD,eS,yJ,n M K,dL,c2,d2,j T F,o4,aJ,b D T,n2,j F M,b D S,qT,d A I,w0,i D O,w8]),([J0,I2],[a4,a3,a5,c5,n M J,n M D,n M L,b G F,d K K,d T L,j1,b G I,f R M,n M E,o4,e O T]),
([S3,D0,I2,I1,A2],[a3,d K K,n M E,j1,f D E]),([P D E I,D3,D4,G2,P E I K,A2],[a0,a1,a4,g R J,a R B,gA,a I I,fD,f D J,o4,e8])
]
private def rsB32 : List (List Lit × List Cid) := [
([E8,Y7,B3,A2,L7,Q3],[a1,a7,c5,i B E,c2,nK,f D R,i D T,rA,w8]),([B3,D4,A2,I1,I2],[a0,a1,a8,a3,a7,a5,a6,a2,b8,c5,d K K,j T D,zA,g2,b6,e4,d M B,d F K,j B T,uK,nJ,n M O,jD,n3,i3,n M Q,xI,l J T,zT,j6,j T F,zI,i G I,i I E,n M R,b5,f D J,f J L,g K R,d4,n0,c I O,e9,j F M,e J G,hR,qT,c Q A,w0,h J E,rS]),
([A7,G2,A5,P D F K,K5,P G M R,P A G I,E6,D4,A6,A2],[a0,a1,a8,a5,b5,f J L,oQ,xL,g2,b6,d4,y2,g K R,n0,f Q F,wB,e9,j G K,j I I,i S M,h L R,dF]),([A1,P G M R,G9,A6,U4,E6,G2,D1,A2,X4],[a4,a6,bS,o3,n B R,qG,b2,gT,h G K,a O D,i R L,i F L,j I I]),
([D4,A2,I2,I1],[a1,a8,a9,a4,a3,a5,a6,b8,zA,d0,d K K,d O L,d T L,e F L,n M S,b2,e4,xO,c K Q,u3,n4,o1,d O T,h0,uK,a D A,a K D,v1,l J O,l K T,l2,bL,e D M,mQ,j T J,n M T,c2,d2,cG,a M Q,aL,n M Q,j F L,j F T,eQ,j T F,i K M,dL,n O A,e9,f F T,eF,j I G,f K S]),([G6,Q4,L9,I1],[a0,a9,a6,b8,c5,oB,w8,e D M,i9,l J O,o1]),
([E8,L9,I1,I2],[a9,a4,a3,a7,a5,a6,b8,d K K,d T L,zA,b2,e4,d2,a O A,uK,aL,aJ,a O M,j D K,n O D,bL,w0,n4,qT,jD,j I O]),([B3,G4,V4,I2,I1,L9],[a0,a3,a7,a6,b8,zA,j T D,n O E,e E I,i9,e4,d F K,i3,b F B,rS,uK,nJ,l J T,w0,jD,j6,d S K,qT,j R F,j I O,yA,n M G,f J E]),
([R0,K3,A6,A2,P G M R,N L O R,A5,V2,A7,G8],[a8,a5,a2,d7,e R O,oS,mK,aM,aG,c J A,d4,n D S,f E O,wB,qG,i S S,j I Q,h G L]),([A2,I1,I2],[a0,a1,a8,a9,a3,a5,a6,a2,b8,c5,e F L,zA,n O B,g2,b6,t6,e4,e E J,n O E,uK,oS,a I G,d4,m9,n O F,eQ,u3,n4,o1,y2,bL,l J O,mQ,n O D,e D M,l J Q,eR,n O G,j D J,j D K,qM,wB,c M O,f J F,n0,qB,y8]),
([L9,Y6,A6,A7,Q5,I0,I1],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b8,c5,h8,e E J,t6,c8,e1,gD,w0,l J Q,q5,w8,n O D,eR,i9,c S F,o1,lT,g R F,l J O,bT,j7,lF,d T B,hQ,i E B,i E E,i I S,i4,sL,c G O,a A T,g J K,g K T,e L L,rR,c R G,h J Q]),([D4,I0,I2,G3,A7,G2,D0],[a8,c5,oQ,m I D,lS,jD,vQ]),
([A6,I1,I2],[a0,a1,a4,a3,a5,a6,b8,d O L,d T L,j T J,n O I,t6,e4,e1,l J Q,uK,f R M,d2,eR,j1,n O J,f R T,n O K]),([I1,I2],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b8,d O L,d T L,e F L,zA,n O I,n O L,b L D,b6,e4,c8,e1,q4,d T E,qT,e G I,dI,mQ,uK,d2,f5,j R F,bL,d7,n8,xJ,n4,j6,lT,g R F,jD,bT,f M L,j7,xI,j I O,hQ,zT,i4,j S J,c G Q,i I M,g J K,g3]),
([I0,J2,I2,D3],[a8,a6,n O M,lS,q9,n M B,vQ]),([L9,A1,A2,A7,M7,R3,S4,G6,J9,G9,D3],[a1,a3,a6,a2,b8,j D K,j D J,d Q Q,d Q S,e4,e D J,qM,oT,h M E,rD,eR,rF,l L F,zB,j B D,h T I,e J R])
]
private def rsB33 : List (List Lit × List Cid) := [
([B1,R3,A7,A2,J9,P E Q S,N A E J,N B E J],[a0,a1,a8,a9,a3,a5,a6,a2,b8,c5,g2,b6,d Q S,g K S,g R E,c S F,u3,n4,o1,e4,dM,g K Q,n0,v1,oT,c G O,n D S,bL,dF,hR,mQ,c O S,n O Q,g E D,xL,e I D,c A A,h M E,eR]),([J5,A7,I2],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b8,c5,zA,n O M,b L D,c0,b6,b2,e4,b D M,e T M,f J O,wA,g E K,i S L,e6,oT,g K S,d4,e I I,jR,dM,gB,j B G,n O O,d R A,n O R,n8,fE,d Q J,qA,c6,lI,rS,aA,nJ,n K I,n0,e9]),
([A7,I2],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b8,c5,zA,n O M,n O S,c0,b6,b2,e4,e T M,f J O,wA,g E K,i R R,i S L,e6,oT,g K S,d4,jR,d O K,dM,j B G,n O O,n O R,jD,yJ,c L J,c T E,d F J,b K B,aA,sO,nJ,c K L,n0,e9,e J I,h I O,j1,g E D,w6,j D J,i9,n K J,rS]),([G3,Q1,A2,D4,A1,Y3,R3,I2,B3],[a6,c5,yI,d O K,zA,n O T,jD,e I Q,d F J,d G T,uS,nJ,h G A,n L R]),
([R3,A6,A2,A1,D4,I2,B3,P E L O,R9],[a1,a9,a4,a3,a2,e F L,zA,n O T,e I I,l1,l0,xO,c2,xA,d A E,a Q E,o3,i Q I,i Q K,i R O,d G A,lA,qM,n Q A,c B B,f B Q,b E R,i R L,eD,a L B,h G L,g L D,c O D]),([G6,B3,A2,I2,A1],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b8,c5,zA,n O I,n O T,a A R,b L D,b6,b2,mQ,e4,w8,l0,xO,w2,c2,xA,hG,i9,fE,d A E,a B A,o3,z2,e O A,i O T,i Q I,g R S,l A Q,oJ,n Q B,f B S,i T Q,n K F,eD,g L M,g L R,c B B,tD,b E R,i R L,h K M,lA,qM,h G L,c J A,c O D,y1,n L B,m9,e8]),
([B9,B3,E8,F1,V2,B6,A2,A1],[a0,a1,a4,a3,a6,a2,b8,c5,b F B,a A R,b4,c2,c0,b6,b2,e4,n6,lA,b7,o3,j5,eO,f B Q,e8,i O T,i R M,h4,eD,g L M,x4,u8,h K M,o2,tD,h K L,j6,j E J,g I D,b K L,i B E,qT,f4,l A Q]),([B3,A1,I2,A2],[a0,a1,a9,a4,a3,a7,a5,a2,b8,c5,zA,n O M,n O T,a A R,n Q D,b L D,l0,j B T,w2,z4,c2,c D R,d A E,a B A,a D S,o3,n9,fE,e O A,hQ,i Q G,qA,c6,c T D,lI,n6,n Q E,b J S,aA,sO,aO,zD,h E A,c S B,zS,n K J,j I L,g I A,qT]),
([K0,G6,R3,N L Q S,G9],[a6,eR,j D E,zB,e D J]),([G3,A1,A2,I2],[a0,a1,a9,a4,a5,a6,yI,d O K,i5,zA,n O I,n O T,vM,u6,e I Q,xO,n K F,c2,d2,u3,n4,rD,eQ,bS,o3,a M Q,aL,bL,rF,i R A,n Q G,bG,i B T,i G J,n L R,e I D]),
([R9,X2,N E K O,E8,N E J T,P E I K,D2,L6,K0,R3],[a1,a3,a5,a6,e I I,d K O,e D G,e I G,j D E,l L S,c M O,i T I,h D R,h G J,j M Q,d M S]),([R3,L6,L5,I9,N A D F,I5,I8,D0,B8,N E K O,E8,N E J T,P E I K,D2,K0,N E J S,Y7],[a1,a9,a6,a2,b8,c5,d B S,e I K,hS,f B Q,h K I,g L Q,e D E,i R A,rF,n Q J,g I L,j L E,e D R,rB,j E E,h K J,c I O,bB,h E K]),
([G9,N E J S,Y7,B8,N B D M,N G L Q,I5,L6,N F J S,D2,K0,L5],[a9,a3,a6,b8,h E K,j D E,e4,zS,nB,e D G,j K I,h K O,b K I,w5,dL,lJ,i R B,qT,j F M]),([A1,A2,I2],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b8,c5,zA,n O I,n O T,vM,n Q I,b4,c0,b6,e E A,b2,e4,c2,u3,n4,mM,o1,b7,j5,h0,e6,xA,f B Q,bS,o3,z2,fB,e J S,b T S,g I Q,v1,h4,eQ,i A K,n I I,eD,g L M,i R M,f3,c O D,a T K,a T M,d B T,h K L,hS,g L O,h G L,b T A,a F B,g L Q,h K I,lA,b S T,i G J,n Q K,b T Q,c B S,i T D,i T I,n Q L,wB,bB,h D R,h G J,h K J,d M S,rB,h K K,j L Q,c J J,mQ,j M R]),
([K0,N F G M,I2,A2],[a1,a8,a9,a4,a3,a5,a6,a2,b8,c5,n O M,n O T,n Q M,aL,b2,e4,u5,c2,d2,e8,h0,nE,i5,d T M,dM,m9,n6,qF,l2,eE,f B Q,f K T,b T A,g J I,i8,hG,g I Q,wD,g R S,g S B,tS,c F O,bB,g L S,h I G,vS,i G O,j L D,c I K,gQ,d M K,d M M,i E J,lJ,l L R,l M J,g L I,d T E,b T E,eQ,h R A,bQ,i R B]),([A8,L4,G7,V4,I3,O8,B8],[c B T,fE,i G J,eQ])
]
private def rsB34 : List (List Lit × List Cid) := [
([N F G M,A2,I2],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b8,c5,n O I,n O T,n Q M,o5,b L D,aL,b2,e4,u5,c2,hK,y7,d2,e8,h0,nE,q3,i5,dM,m9,n6,qF,uS,l2,eE,nK,bD,f K T,g J I,g K G,i8,g I Q,wD,sR,v5,tS,sL,e O G,b Q L,h B A,l A R,d M G,i E I,g R J,g J L,n Q Q,c D O,vS,e I G,mQ,h F T,l I K,l A Q,bQ,d M E,i R F,i R G,vD,h R D,l M B,d T B]),([Y7,D4,I2,A4,D3,G7,L4,I3],[a9,a3,a6,n O M,i G J,i G I,qM,u3,o1,n L I,v1,j D A,b M R]),
([B1,N L O Q,I2,A4,D4,D3],[a9,a3,a6,n O M,qM,u3,o1,n L I,v1,j D A,b M R]),([N F I K,Y3,A4,I2,D3,A6],[a3,d O K,j D A,c B B,b M R,c B D]),
([N L O Q,A6,A2,Q0,I2,D4],[a0,a1,a8,a9,a4,a3,a5,a6,a2,zA,n O I,n O T,n Q M,n Q R,g2,d J M,qM,cS,b2,b D M,l0,u5,c2,b B B,h0,d A E,nE,e8,l2,eE,o4,cG,e9,n Q T,n R A,a O B,n L I,nJ,h E T,d F J,iL,jD,j R M,f B Q,f K T,l I K,i F G,g R O,bQ,f G M,h G S,v3,n L D,u8]),([N D F L,J8,Q0,A6,L4,I2,B3,N F L O],[a0,a1,a2,sJ,g2,j R F,l A Q,l I K,f G M]),
([R9,L4,I2,A2],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b8,zA,n O M,n O T,n Q M,n Q R,c0,e E A,c D R,e D G,e I G,b2,l0,xO,u5,c2,b B B,cA,mQ,h0,e6,d A E,nE,e8,j6,l2,jR,eE,cG,j D K,e9,n R B,n Q S,b T T,i F O,b M R,j D B,a O B,n M Q,a I M,eQ,a I L,iL,n R D,aO,f K Q,f L B,e I I]),([B6,A6,E9,K8,L4,F5,A4,N E I L,V2],[a0,a1,a3,a7,a6,a2,b8,b F B,lI,rS,c0,b6,b D M,e4,nJ,g R R,aO,w9,f F B,e O A,f K T,f L B,l A Q,l A T,fD,n8,d S L,d B I,d Q J,l M O,f J J]),
([A6,N F L O,A4,F5,L4,E9,Q4,N E I L,O8,A8,V2],[a0,a1,a2,c5,c0,b J Q,n R F,fE,eQ,e3,fD,l A Q,e O A,sJ,aO]),([L4,A2,I2],[a0,a1,a8,a4,a3,a5,a6,a2,b8,c5,zA,n O I,n O T,n Q M,n Q R,n R E,b L D,b2,e4,xO,u5,c2,b B B,h0,nE,hF,e8,l2,eE,o4,aJ,cG,e9,f F R,j E R,b J Q,qM,i F O,i G J,n R G,d S K,qT,j R F,b K L,f K T,j E A,aO,eF,lI,u3,fE]),
([G1,G0,A4,E6,I2],[a3,a2,b8,n O M,b K L,e4,j E A,a K F,eF,f G A,f K T,j I L]),([P B J K,A6,K0,G9,G7,D8,V2,P A E J,F5],[a0,a1,a9,a4,a3,a7,a6,a2,b8,c0,u6,o4,xJ,j D E,d7,e O A,f L B,e4,e D G,a B A,fD,f K T,iO,v3,yA,rD,a F F,i B E,rF,n4,f J G,lJ,n Q G]),
([A2,I2],[a1,a8,a9,a4,a3,a5,a6,a2,b8,zA,n O I,n O T,n Q M,n Q R,n R I,b2,u5,w2,c2,b B B,gL,j D E,h0,nE,e8,e D G,l2,eE,aJ,cG,e9,n R J,qT,n R K,eF,aO,j E D,a L D,lI,d F S,lJ]),([A6,I2],[a1,a8,a9,a4,a3,a5,a6,a2,b8,c5,zA,n O L,n O T,n R L,e4,u5,gS,z4,c2,cT,c8,e1,gD,nE,hT,h2,y7,d2,e8,vT,fB,i5,b B B,bE,n6,uS,n B O,f3,c B B,f B Q,f Q T,i0,fG,i4,lJ,sR,hS,l A J,c G T,h D T,e K S,d M K,sL,j L D,h M M,vS,e I G,i B K,i B L,l I K,a I K,l A Q,tT,g L E,d M E,h O G,lA,g T F,i A A,i A B,l M B,i I S,d T B]),
([I2],[a0,a1,a8,a9,a4,a3,a5,a2,b8,c5,zA,n O T,n R L,n R M,b L D,e4,gS,c8,e1,q4,d T E,mQ,hT,d2,e8,b F J,c D R,vT,i5,d T M,b B B,bE,n6,i E G,j L D,f B Q,f Q T,b T A,fG,i4,fE,a I K,d M M,h D T,g L E,l L R,l M J,i I M,c O S,b T E,h T S,tT]),([B9],[a0,a1,a8,a4,a3,a5,a6,b8,i2,b4,c0,b6,b2,e4,b7,g D M,l A K,c R F,f I O,y7,t0,v3])
]
private def rsB35 : List (List Lit × List Cid) := [
([N E I K,F5,G1,Q0,D3],[a0,a1,a4,a6,i2,n R Q,m5,b4,c0,b O Q,c2,e8,c9,b7,b O M,o4,aJ,l6,h4,j I L,cE,e3,h7,a Q D,i Q G,a O J,bQ,j G E,aR]),([N J S T,N I J S,E6,A2,P I K R,K5,G4,P I Q S,B3,O8,G1,G0,Q0,O5],[a4,a6,c5,aR,l B R,b2,j G E,tQ,f F K,h T B,i Q B,eG,e9,o3,e J R,h K B,j B F]),
([P J S T,Q8,F5,A2,E2,P E J S,E9],[a0,a1,a8,a4,a5,a6,a2,i2,a T I,e M B,f E D,b4,b6,b2,a T G,z4,d4,c9,b7,g A E,e T M,l6,f1,g K R,n0,c I T,e9,h T D,e J R]),([D8,P E Q S,Q0,I3,B3,G5,K5,B4,G1,F5,P E J S,L8,V6,M4],[a0,a1,a8,a4,a6,a2,i2,n R Q,v3,x4,xQ,cG,b4,g2,b6,o4,e1,u5,b O Q,j F R,j I L,g A E,c9,b7,nE,b O M,n R T,j F J,l6,f1,z9,n R S,zJ,f F B,h T A,c I T,e9,o3,dF,e J R,e K I,h K D,h M D,j B F,yG,nQ]),
([F5,K5,B3,G1,Q0,P B G I,P A G I,D3,I3,G5,B4,N F K M],[a0,a1,a8,a9,a4,a5,a6,a2,i2,n R Q,n R R,b6,b2,u5,b O Q,f J B,o7,g D I,i Q S,i S G,g A E,nE,b O M,a F G,a I B,b D I,c K O,c S E,f1,f B B,n S A,y7,e8,e T M,f J O,wA,g K Q,g J R,g R E,g K A,lT,d4,c G Q,j F J,j F R,j I L,n R S,n R T]),([P E Q R,A1,K5,A7,A2,G1,G0,A5,E6,Q0],[a0,a1,i2,xE,b A B,b4,g2,b6,h L M,qK,b7,b B O,j F J,e J R,j G L,h T G,e T Q,e0,hR]),
([N F I K,W6,A1,A2,A5,A7,K5,P E I K,G1,G0],[a0,a1,j F J,b B Q,b4,g2,i S I,j G L,b7,dF,e T Q,zE,hR,e0]),([A1,E6,A7,E9,A5,G5,A2,P E I K,G1,D5,G4],[a0,a1,a9,a7,a6,a2,b8,c5,i2,n R Q,dK,b4,b6,d7,w3,bL,e L K,c9,e J S,aG,n4,e B K,n M G,l6,qG,l L A,c O B,n S D,i O M,n S E,h E R,a K E,h L M,g1,dF,yG,i S M,j Q O]),
([E6,G4,I3,A7,V4,G1,G5,E9,A2,D5],[a0,a1,a9,a3,a7,a6,a2,b8,c5,n R Q,a J K,lB,m5,g2,b6,c D R,m9,bL,a O A,y2,q9,c6,c T D,n4,e B K,g B Q,aA,sO,l K L,l L A,n S B,l K Q,n S F,e9,mK,n0,f J R,j G L,j Q O,n M G,yA,f J E]),([J2,G1,G5,I3,D5],[a0,a1,a8,a9,a4,a3,a7,a5,a6,b8,c5,i2,n R Q,b4,c2,g2,c0,c D R,d4,b2,bL,b7,m5,a I G,m9,e6,c6,c T D,d G S,n4,e B K,a O A,q9,l K L,l L A,g B Q,aA,sO,a L I,g K B,lS,n S B,n S G,l K Q,nJ,h2,f1,gL,wK,g A G,j Q O,e T Q,f J R,g B F,i S M,g J S,dA,h9,sD,lM,tG,iL,zF,h A G]),
([M0,B5,P M O T,G1,B4,E8,E9,A5,S5,O2,D1],[a0,a1,a8,a4,a7,a6,b8,c5,i2,a J J,b4,z4,b2,gL,m9,b7,e8,f1,f I R,z0,v3,a F O,uO,sD,j S I,l G B,f G E,i A T,tG,d E I,h Q I,l E F,i S B]),([B5,E9,M3,G1,D1,A5,G0,P B F J,P M O T,B4,E8,S5,O2,G4],[a0,a1,a4,a3,a7,a6,a2,b8,i2,n R Q,a B I,n S J,e9,b4,c0,b6,hF,e4,l L A,j I L,f F F,c9,b7,dE,a B J,mK,j F J,l6,j G L,j S G,cE,b T R,tI,b T Q,j G T,bQ,i Q I,i Q T,h4,fD,e O D,e O G,g S A,h A Q,tG,h Q J]),
([A2,G1,D1,M3,A5,P M O T,B4,S5,O2,D3],[a1,a8,a4,a7,a5,a6,a2,b8,i2,a D T,hF,b2,oS,l L A,aK,h0,e8,l2,o4,aJ,cG,n S K,bS,n I I,z0,j F J]),([B0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b8,c5,n R Q,b4,c F D,d T E,qT,e G I,dI,mQ,c9,l5,f5,c D R,bL,l6,n8,qA,c6,c T D,d G S,n6,n4,d R G,gK,e B K,cE,eS,xG,q9,l K L,l L A,g B Q,n S I,aA,sO,a L I,f M E,n S B,hT,l K Q,n S L,c8,e1,q4,vT,d1,e8,j7,d7,bT,f M D,hQ,f M L,j Q M,j Q O,i4,yJ,xJ,dL,j S J,i I M,j F M,g3,c G Q,g J K]),
([N A D E,A7,G1,A1],[a0,a1,a8,a4,a5,a2,c5,i2,t5,b4,t6,o4,b7,oD,f T I,dJ,g K B,f9,wA,j7,l J Q,hQ,b K F,i4,b K G,bE,b B K]),([A5,A7,A1,G1],[a0,a1,a8,a4,a5,a6,a2,c5,i2,t5,n S O,m5,t6,b2,g E K,bT,a R L,l J Q,d4,a O I,b K F,m9,b K G,b B K,f T I,j K J,e1,h5,j B A,lK,e J R,hS,h T E,l7])
]
private def rsB36 : List (List Lit × List Cid) := [
([I1,Y3,S4,R3,G2],[a9,c5,n M F,l K O,e I D,d I A,h M A]),([N L O R,S4,A1,A7,G1],[a0,a1,a8,a9,a4,a3,a5,a6,a2,c5,i2,b K F,n S Q,b4,g2,b2,h L K,yJ,b K G,b7,d4,v1,m9,n S R,e T M,g A E,hR,j D A,e0,h M B]),
([G0,A7,G1,A1],[a0,a1,a4,a7,a6,a2,c5,i2,n R Q,t5,n S O,n S Q,m5,b4,c0,t6,u6,b2,f O R,f T I,j K G,j K J,dK,v8,b7,e6,e1,a O K,y8,a Q I,dF,n S S,c A A,l J Q,f5,xL,e T M,g A E,jR,n8,f1,n O R,eS,i9,n S G,w8]),([A7,G1,A1],[a0,a8,a4,a5,a6,a2,c5,i2,t5,n S O,n S T,m5,dK,bT,aJ,e L K,d4,y7,m9,n M G,b B I,nJ,gL,sJ,l A Q]),
([A2,F5,A1,D1],[a0,a1,i2,o3,b4,c0,i Q S,b7,j5,h4]),([G5,G1,A1],[a0,a1,a8,a9,a4,a5,c5,i2,n R Q,t5,n T A,b4,t6,u6,c2,b7,l J Q,l K B,c A A,rD,b O Q,g F I,n T B,b Q A,aF,e1,gD,f3,y7,l9,f S I,e8,hS,l A J,tA,b I A,bE,n6,d M G,fG,i4,lJ,o7,i B K,d S T,l B T,zB,tT,h T M]),
([F5,G2,Y3,A1,E8],[a0,a1,a8,a4,a3,a5,a2,c5,i2,b4,c2,u5,g F I,b7,n T B,nE,aF,e1,cD,f3,y7,l9,e8,hS,tA,bE,fG,i4,o7,e K S,h O G,lA,e I D,i B J,l A I]),([I0,G1,A1],[a1,a8,a9,a4,a3,a5,a6,c5,t5,n T A,n T D,cT,e1,b K F,h2,d1,f T I,e8,yJ,b K G,fB,b A O,dM,bE,d M D,v1,f3,j M S,i4,n T E,hS,b R J,l K O,l7,f A R,h T Q,b I A,tT,j S L,b T Q,b T R]),
([G1,A1],[a0,a1,a4,a5,a6,c5,t5,n T A,n T D,n T F,c0,b2,c2,b K F,j5,h0,o3,b K G,a I D,i Q Q,wD,qI]),([Y3,E8,A1,A2],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,c5,i2,n R Q,t5,b4,z4,c2,c0,d K M,b6,b2,b R M,t2,qA,c9,b7,a D S,a G M,e I S,bS,o3,z2,n T B,j5,h0,b I L,l6,e K O,fS,z0,l J Q,h4,a I D,i F R,i F J,f1,sM,a R L,i D S,wD,aF,e J S,a R K,hE,i B R,f3,c O B,qG,hS,h G M,i R L,xT,wS,v1,dD,tQ,l T R,l K R,f D A,i T T,g M T,d D E]),
([E8,A2,A1],[a0,a1,a4,a3,a7,a6,a2,c5,i2,t5,n T I,b4,z4,c2,c0,d K M,d K O,b6,b2,qM,b7,a D S,bS,n T B,j5,b T T,hQ,i F D,z0,l J Q,w0,n B R,f1,d M E,eR,cA,w8,e J S,h E A,eS,c M O,n Q Q,j D B,e D G]),([N I L R,Q5,A1,I1,N D E O,G9],[a9,a7,a6,b8,c5,i2,t5,jA,j F L,w0,a K F,e D M,w8,a K E,l J O,g1,o1,c Q A,h J E]),
([N E Q S,P K O S,V4,A7,B8,W0,V0],[a0,i S K,i S J,i9,eQ]),([Q5,G9,B4,A1,A2,V0,I1,N D E O,N I K O],[a0,a1,a7,a6,c5,i2,t5,n T J,n T K,c0,w0,j T A,j5,w8,n T L,dF,h L M,h L T,u3,d T I,i9,xL]),
([G9,N I K O,I1,B4,A1,A2,V0,N D E O],[a7,t5,n T J,n T M,w0,xT,j D B,xL,n O D]),([N I K O,I1,A1,B4,A2,V0,N D E O],[a0,a1,a8,a4,a7,a5,a6,c5,i2,t5,n T J,n T O,b6,w0,e I R,aL,w8,d4,oD,c M O,d T I,e J S,xL,u3,i9])
]
private def rsB37 : List (List Lit × List Cid) := [
([I1,K8,A1,A2],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b8,t5,n T G,a A R,n T J,b4,g2,b6,t6,e E A,u6,qM,b2,b R M,h1,m5,d7,y8,b7,b I O,l J Q,b T T,tK,b I R,dL,aG,g R E,d I B,d M E,a S T,f T L,e B F,qG,q9,e J G,a L I,n T Q,b L A,mO,z6,b5,c S E,hR,g K Q,e0,c G O,e S A,h J D,h M B,hE,dF,e J M,i S F,i S I,e B B,j F I,j A M,e D M,j S D,i S R,l J L,c J L,o1,h E R]),([K8,A2,A1],[a0,a1,a4,a3,a7,a6,a2,c5,i2,n R Q,t5,a A R,n T J,n T R,b4,g2,c0,b6,e E A,qM,b2,m5,d7,y8,u5,e T M,g E K,i R R,i S L,b7,b T T,e6,g A E,nE,hR,e J I,dF,jR,f T Q,e0,n O R,fQ,h J D,h M B,h T F,hE,xT,e J R,n8,xL,j B B,eS,i9,h M D,w8,e B K,x7,l L J,l K L,e D B,j B F,nQ]),
([F5,A2,A1],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,c5,i2,n T B,n T J,n T S,b4,g2,b2,g F I,d4,e T M,i R R,i S L,b7,g A E,m9,hR,e J I,dF,aF,j D A,e0,h I T,h G F,h J D,h M B,h T F,q3,hE,v1,e J R,tQ,j B E,l K E]),([S3,X6,N D E O,I1,A1,L0],[a0,a1,a8,a9,a3,a7,b8,c5,b4,g2,u6,v1,b7,yJ,tQ,aF,dL,h I T,l J D,q3,e T S,g E M,hR,l K R,e0,hD,h J D]),
([V0,N I J O,L0,N E Q T,V7,N K O S,K6,L6,N E Q S,I1,J9,G9,A7],[a1,a9,a6,b8,c5,d Q T,hJ,i S M,j G K,e D M,i S R,l J L,o1,tQ,h E R,l K J,c Q A,j A M,j S D]),([X6,N D E O,A2,A1,W5],[a0,a1,a8,a9,a4,a7,a5,a6,a2,b8,c5,t5,n T J,n T T,b F K,b4,g2,c0,b2,m5,d7,e I R,b7,e6,a R J,g D L,aG,d4,aF,a R I,h3,qG,m9,h I T,qQ,o A A,b5,mO,mS,hR,c S E,e0,a E F,h J D,h M B,c M O,hE,dF,e J M,i S F,i S Q,o A B,dL,yJ,j F G,j Q R,i S I,d O T,l K T]),
([N D E O,W5,A1,A2],[a9,a3,a5,a6,c5,o A D,f A O,g F G,h J A,dM,v1,q9,d G T,a L I]),([P D E O,A2,A1],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b8,c5,i2,t5,a A R,e J G,e J J,m A J,n T J,n T T,b6,b2,t2,m5,d7,e I R,w0,i G R,i G S,e L K,aG,d4,cA,a T L,m9,e A Q,eS,v1,j F G,i I D,o1,tQ,dL,hE,i I E,l K R,c R J,nT,j S J]),
([E3,K2,A1,D0],[a0,a1,a5,i2,cR,b4,lK,b7,oD,aF]),([P G I K,A2,A1],[a0,a1,a4,a5,a6,a2,b8,c5,i2,t5,n T J,n T S,n T T,o A F,c0,b A F,b2,f A Q,oD,d7,o A E,b A E,e6,dM,aL,aG,b M S,xS,q9,qG,lK,o6,hS,h L T,n T M,h G M,xE,dF,dL,i M R,i S S,e F M,e E J,i S M,mS,j G J]),
([A2,A1],[a0,a8,a5,a6,a2,c5,i2,t5,n T J,n T S,o A F,o A I,d7,e I R,qA,o A E,aG,d4,uI,d T I,qG,m9,f3,xL,j D A,hS,i9,h G M,u3,i S S,h L M,dF]),([A7,A1],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,c5,i2,t5,o A J,m5,b4,t6,e1,b7,q5,hK,oD,f S K,q3,c S T,lS,f9,bT,wA,n B F,j7,l J Q,w0,h3,hQ,eR,w8,n O D,lF,i4,i9,i E E,bE,c S F,c G O,i E D,a A T,g J K,qM,e L K,f L O,c R G]),
([L9,A1],[a0,a1,a8,a9,a4,a5,a6,a2,b8,c5,i2,n R Q,t5,n T G,o A J,o A K,t6,u6,cT,e1,gD,rD,h2,y7,l9,e8,i B M,i B Q,fB,bE,n6,uS,d M G,d O A,f3,i4,lJ,hS,hQ,b F G,h I K,d T B,d M E,l J O,l L F,tA,j9,zB,tT,h T M]),([F5,A1],[a0,a1,a8,a9,a4,a3,a5,c5,i2,n R Q,n T G,n T T,o A K,o A L,b4,u6,g F I,e1,i7,b7,rD,l9,e8,aF,tA,bE,uS,d M G,f3,i4,v1,hS,n T E,b B L,d M E,d O A,l I M,zB,tT,h T M]),
([K3,A1],[a1,a8,a9,a4,a7,a5,b8,c5,i2,t5,o A J,o A K,o A L,o A M,e1,gD,f Q S,l G E,w0,y7,e8,l4,l A J,bE,uS,e K S,fG,l J O,jG,d T B,i B K,b F G]),([A1],[a1,a8,a9,a4,a3,a5,b8,c5,i2,o A J,o A K,o A M,o A O,e1,gD,gS,d1,oD,e8,hT,d T I,bE,uS,d M D,vT,fG,i4,v1,l J O,l K T,f L I,d T B,i I K,i K I,j S G,h M R,e K S])
]
private def rsB38 : List (List Lit × List Cid) := [
([I1,P A B J,O8,P B D K,N D I K,P D F M,Q2,F0,P L M T],[a9,a3,b8,l J O,l K O,v1,l K T,d T B,h Q R,h R L,j S G,h B B,e O J]),([E7,Q2,D1],[a0,a1,a8,a9,a4,a3,a5,a6,a2,c5,i2,o A Q,e E J,u6,c7,b2,b R M,dM,m9,uS,d M D,c8,c A A,d1,y7,l9,oD,h0,g J I,g K G,i8,v1,f D L,d M E,d T I,l2,tS,gA,hT,f G O,l A I,wD,g R S,a J F,c G B,o A R,j S F,tA,eE,e I D,vD]),
([G2,F5,A4,E9,L4,W7,G9,W5,G7],[a0,a1,a8,a4,a7,a5,a2,c5,i2,t5,j E S,wS,b4,c0,b M D,j E L,n3,b O Q,b7,b L O,b O M,h4,f1,b L A,e3,jQ,h7,fD,f F K,l A I,l A Q,l A T,tA,gA,w8,e I D,e I I,aO,j E K,sJ,xO,i E Q]),([N B J O,F5,E9,D1,S3,A4],[a0,a1,a9,a4,a3,a7,a6,c5,i2,n R Q,b4,b6,cT,d R R,v1,b2,c9,b7,g T O,g T R,tQ,g A E,l6,d F G,f1,cE,f F B,g T Q,i D M,i Q G,d Q M,d F D,bQ,l K E,l B S]),
([F5,E9,P A E J,D1,A4,G9,G8,Q2],[a0,a1,a9,a4,a3,a7,a5,a6,a2,c5,i2,t5,b4,c0,b6,u6,b2,u5,g F I,b7,c A A,g A E,nE,d T I,eR,f1,uO,f F R,b M D,f E S,f F B,jL,o A T,q3,l A T,tA,v1,o B A,yB,w8,e G G,o1,e O E,i D T,a B A,fD,c G L,h4,f J B]),([G7,N K M R,Q1,A4,P F K O,F1,E9],[a0,a1,a4,a3,a6,i2,b4,c0,b6,b2,c9,b7,z0,l6,f1,hE,cE,f E S,i G F,i F K,q3,h4,d F D,fD,g T R,e O E]),
([R3,Q1,A4,B4,V0,D1,P F K O,E9,I1,P M R T],[a0,a1,a8,a9,a4,a6,c5,e B E,l K R,b6,l K O,b2,t2,d O T,b I T,b J B,j O S,o B D,c E F,uO,mI,b T L,g6,j S B,i G R,h I T,e Q T]),([Q3,Q1,E9,D1,A5],[a4,o A Q,g0,c8,l I B,h B G,a T B,e O L,g M M]),
([S3,A4,E9,D1,I1,D0],[a0,a1,a9,a4,a3,a6,b8,c5,i2,b4,b6,u6,d R R,v1,b2,b7,yJ,d G T,tQ,dL,a L I,l J D,o B E,o B F,z0,f1,f E S,jL,q3,l F A,f L E,d Q M,g T Q]),([G7,A4,I1,G2,E9,Q2,G9,D3],[a0,a1,a9,a4,a7,a6,b8,c5,i2,n R Q,t5,n M F,e E J,b4,c0,b6,b2,b M O,w0,c9,b7,i F D,z0,w8,l6,c S E,xT,cE,a E F,wS,i F L,f G O,h4,b E S,d F E,j I G,j I I,a L S,e Q B,fD,b E T,dL,e D M,gA,d A J,l J O,aO,a O T,j4,d F J,fE,i D A,e I I,d A I,j J T,j K E,e O J,h A Q]),
([N F I K,J1,A4,G2,B8,F3,E9,S7,V0,N J Q S,Q2],[a0,a1,a4,a6,d F E,xT,e E J,c0,b6,o1,oE,i D T,dE,j S E,j S J,j K B,zI,d A I,fD,i D O,gA,d F J,aO]),([S7,N E Q S,N J Q T,A4,G2,N J Q S,L8,Q2,F3,E9,I1,G9,D3],[a0,a9,a4,a7,a5,a6,b8,c5,i2,t5,j I I,j I G,e E J,d A A,j I F,w0,e D M,dL,e A I,w8,l J O,i S B,tQ,o B J,bK,f F F,mO,b O A,jA,mT,u9,j T A,i S A,vE,l D Q]),
([J1,N E Q S,A4,G2,N K O S,N J Q S,B8,F3,D0,N D F L],[a4,a6,b8,c5,d F J,b2,yJ,i D O,aB,dL,d A I,e A I,zG,i S B,b D S]),([Q5,F0,Q2,N D F K,G2],[a4,a6,a K F,b2,u3,mO,j R D]),
([N E Q S,D3,N J Q S,A4,Q2,G2,G9,F3,D0,N J Q T,E9,I1],[a0,a1,a9,a4,a7,a6,b8,c5,i2,t5,b4,b6,b2,b G E,b M O,w0,c9,b7,m0,w8,l6,i D K,cE,o B K,f F T,i S E,a L A,c I T,o B L,l J L,o B M,e D M,f1,e R I,e R L,j S L,j F T]),([Q2,E8],[a0,a1,a8,a9,a4,a7,a5,a6,a2,c5,t5,o A Q,cI,b4,w2,c2,b6,b2,c8,b7,hF,o A S,h0,q9,e8,l2,b G E,o4,aL,cG,e9,o B B,w0,o B G,m0,n3,o B I,n2,a J D,uO,g0,i D K,o B O,e R E,g6,l G K,l K O,dE,d O T,f1,mT,mO,j R D,l D E,tQ])
]
private def rsB39 : List (List Lit × List Cid) := [
([Q5,B3,K3,D1],[a0,a4,a7,a6,c5,i2,t5,o A Q,b2,c8,g A E,z0,w0,eE,w8,l G E,i9]),([J1,E8],[a0,a1,a8,a4,a3,a7,a5,a6,a2,c5,i2,n R Q,t5,o A Q,o B Q,b4,c2,c0,b6,b2,o1,uS,c8,f5,c9,b7,h0,o B R,e8,n8,l6,l2,f1,o4,aL,eS,cE,cG,g B R,e9,b D J,dE,f F B,jL,l A J,l A M,j D A,j D B,e D G,fE,w8,g I A,w0,i B E,tA,l M O,e D B,l A Q,b D R,yA,d A G,fD,wT,e O A,lI,aO]),
([B6,N I J S,F0],[a6,c5,t5,n4,gK,l A O,c D S]),([P B J K,Q4,A4,F5,N F L O,O8,V2,E8,G7],[a1,a8,a4,a3,a5,c5,t5,o B Q,w2,e D G,i8,f K S,m9,d D K,e8,o4,n R K,i B T,n R G]),
([A4,F5,O8,E8,G7,N F I K],[a0,a1,a8,a9,a4,a3,a5,c5,i2,n R Q,t5,o B Q,q7,b4,z4,d K M,d K Q,b6,i8,b7,rD,m9,f1,e8,f F B,jL,aL,l A J,o B T,tA,j D A,j D B,lJ,j D D,qM,e D J,xO,i F O,o D A,aO,g S D,sJ,d F O,v3,l L F,zB,j9,i Q J,e M B]),([F5,G7,O8,E8,N F I K],[a1,a8,a9,a4,a3,a5,a2,c5,i2,n R Q,t5,o A Q,o B Q,q7,o D B,z4,d K M,d K Q,c T S,c8,e9,lO,tS,rD,h0,a D S,f O G,f O I,l2,f I D,l A J,o B T,tA,wD,h E A,lJ,b B G,dM,d M G,d M K,g J I,g K G,f G R,e O A,h I D,h I E,g S E,lA,vS,d S T,vD,x1,d M E,c G K,l L F,zB,j9,i Q O,e M B]),
([D2,P J Q S,I1,E8],[a1,a8,a9,a4,a7,a5,a6,b8,c5,i2,t5,o A Q,o B Q,q7,b2,w0,c8,e9,tS,l J O,h0,f O G,d T B,l2,l A J,b F G,cG,h I E,e8,dM,d M D,g J I,g K G,l K O,h A S,e O J]),([P J Q S,N F I K,E8],[a0,a1,a8,a9,a4,a7,a5,b8,c5,t5,o A Q,o B Q,q7,b4,c2,b6,g F E,c8,b7,eE,f1,o D D,l J O,w0,o D E,e D M,i8,f F B,oB,m9,l A J,e8,j D B,aL]),
([I1,L9,E8],[a0,a1,a8,a4,a7,a5,a6,c5,i2,t5,o A Q,q7,d O E,b4,d K M,b2,w0,c8,b B S,b7,l J Q,h0,c D E,n O D,l6,eR,l2,i9,i B S,cE,i B T,wD,c I I,a O M,eQ,i B R,j D K,v8,d M E,aL,i A I]),([N J Q S,E8],[a2,t5,o B Q,l G E,o D G,nE,u5]),
([E8],[a1,a4,a6,i2,o A Q,o D I,c2,b2,c8,o D F,eE,z0]),([F5],[a0,a1,a4,a6,a2,i2,o A Q,o D J,b4,b6,b2,f J O,n D S,b7,g A E,n0,f1]),
([R3,J3,O8,K6],[a9,a6,c5,o D K,l K O,l K R,d O T,tQ,eG]),([F0,E6,Y6,J9],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,b8,c5,i2,t5,o A Q,o D J,o D K,b6,d Q Q,v1,c8,m5,n D S,l J O,w0,l J Q,b M O,f D F,i8,n0,e D M,c D E,eR,f F J,m9,y8,f J L,j F T,j D J,i9,wB,qM,eQ,qB,f J F]),
([N F I K],[a0,a1,a8,a9,a3,a7,a5,a6,a2,b8,c5,t5,o A Q,o D J,o D K,b B Q,b4,b6,u6,e4,t2,d7,n D S,w0,b7,b I L,i8,w8,f1,d D G,f E S,dE,n0,b A E,q3,a F L,f K B,n B D,a F K,o D L,f K E,j S L,o D M,yJ,o1,dL,i9,a G B,f J L,f L E,l J D]),([O6,P J Q S,P M R T],[a0,a7,a2,o D J,o D K,d7,f J K,f K E,e E F,l K R])
]
private def rsB40 : List (List Lit × List Cid) := [
([R3,E2,R9,P K M S,P M R T],[a9,a4,a6,c5,i2,o A Q,o D J,o D K,o D O,e I I,b2,n D S,l K O,l K R,n M F,i G S,c T G,d M D,n B D,b M S,e M E,q9,g T M,sO]),([O8,V0,B4,P M R T,P A G I],[a0,a1,a8,a9,a4,a3,a7,a6,b8,c5,i2,t5,o A Q,o D J,o D K,o D O,g2,u6,b2,c E J,n D S,w0,f T T,i G S,l J O,f F F,w8,o1,nJ,jA,i9,fE,wK,j R T,j S J,j S S,z6,xL,iL,a S O,o D Q,a T F,g J S,o D R,sD,a F Q,h A G,g T J,d I Q,q3,mO,g E M,l J D]),
([A5,V0,N J Q S,O0,P D E Q],[a0,a1,a4,a7,a6,c5,i2,t5,o A Q,o D J,o D K,o D O,c0,u6,b2,c8,m5,n D S,w0,e6,f E O,f D F,f F F,w8,u3,jA,i9,n T L,z6,zG,a O Q,l J D,g D B]),([J1],[a0,a8,a4,a7,a5,a6,b8,c5,i2,o A Q,o D J,o D K,o D O,b2,yJ,c L J,d G T,uS,tQ,n D S,f I R,f T T,dL,q9,f F F,aA,a L I,jA,o D S,j S S,f B B,d1,h L S,j F D,v3,o D T,l K R,o D R,e E F,gB]),
([],[a0,a9,a4,a3,a7,a6,i2,t5,o A Q,o D J,o D K,o D O,o E A,b2,n D S,w0,v1,f F F,c D E,mO,u3,i9,j R D,xL])
]
private def rupStepsB : StepTree := .node (.node (.node (.node (.node (.leaf rsB0) (.leaf rsB1)) (.node (.leaf rsB2) (.node (.leaf rsB3) (.leaf rsB4)))) (.node (.node (.leaf rsB5) (.leaf rsB6)) (.node (.leaf rsB7) (.node (.leaf rsB8) (.leaf rsB9))))) (.node (.node (.node (.leaf rsB10) (.leaf rsB11)) (.node (.leaf rsB12) (.node (.leaf rsB13) (.leaf rsB14)))) (.node (.node (.leaf rsB15) (.leaf rsB16)) (.node (.leaf rsB17) (.node (.leaf rsB18) (.leaf rsB19)))))) (.node (.node (.node (.node (.leaf rsB20) (.leaf rsB21)) (.node (.leaf rsB22) (.node (.leaf rsB23) (.leaf rsB24)))) (.node (.node (.leaf rsB25) (.leaf rsB26)) (.node (.leaf rsB27) (.node (.leaf rsB28) (.leaf rsB29))))) (.node (.node (.node (.leaf rsB30) (.leaf rsB31)) (.node (.leaf rsB32) (.node (.leaf rsB33) (.leaf rsB34)))) (.node (.node (.leaf rsB35) (.node (.leaf rsB36) (.leaf rsB37))) (.node (.leaf rsB38) (.node (.leaf rsB39) (.leaf rsB40))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_B : checkProof initClausesB origSpecsB rupStepsB = true := rfl
private def initClausesC : List (List Lit) := [[P I J K],[P J K L],[N G I J],[N K L M],[P D E F],[P O Q R],[N F G J],[N K M O],[N F G I],[N F I L],[R0]]
private def spC0 : List OrigSpec := [
.m1F A B D E,.m3F A B D E,.m3F A B D F,.m3F A B D I,.m1T A D F G,.m3F A F G I,.m3F A F J O,.m3F A J K Q,.m1F B D E F,.m1T B D E F,.m2T B D E F,.m3T B D E F,.m3F B D E G,.m1F B D E J,.m2F B D E J,.m3F B D E J,.m1T B D F G,.m3F B D F G,.m3T B D F G,.m1T B D F I,.m3F B D F I,.m3T B D F I,.m3F B D F K,.m2T B E F G,.m2T B E F I,.m3T B E F I,.m1F B E F J,.m3F B E J Q,.m1T D E F G,.m2T D E F G,.m3T D E F G,.m1T D E F I
]
private def spC1 : List OrigSpec := [
.m2T D E F I,.m3T D E F I,.m1T D E F J,.m3T D E F J,.m1T D E F M,.m2T D E F O,.m2T D E I L,.m1F D E I M,.m2F D E J K,.m3F D E J O,.m3F D E O Q,.m2T D F G M,.m3T D F G M,.m2F D F G Q,.m2F D F I K,.m2F D F I L,.m3F D F I L,.m3T D F I M,.m2T D F J K,.m3T D F J K,.m2F D F J O,.m3F D F J O,.m2F D F J Q,.m3F D F J Q,.m3T D G I L,.m3T D G K M,.m2T D J K L,.m3T D J K L,.m3F E F G I,.m2F E F G J,.m2F E F I L,.m3F E F I L
]
private def spC2 : List OrigSpec := [
.m2T E F J K,.m1F E F J M,.m1F E F J O,.m2F E F J O,.m2F E F J Q,.m3F E F J Q,.m1F E F K O,.m2F E F K Q,.m3F E F K Q,.m2F E F O Q,.m3F E J K M,.m3F E J K O,.m2F E J K Q,.m3F E J K Q,.m2F E J M Q,.m3F E J O Q,.m2F E J Q R,.m3F E J Q R,.m2F E K O Q,.m1F F G I L,.m1F F G I M,.m3F F G I M,.m1F F G I Q,.m1F F G J Q,.m2F F G J Q,.m1T F G K L,.m3T F I K L,.m2F F I K O,.m1F F I L M,.m3F F I L M,.m2F F I L Q,.m3F F I L Q
]
private def spC3 : List OrigSpec := [
.m3F F I L R,.m2F F I M Q,.m2T F J K L,.m3T F J K L,.m3T F J K M,.m1T F J K O,.m3T F J K O,.m1T F J K Q,.m3T F J K Q,.m1F F J O Q,.m2T F J O Q,.m3T F K M Q,.m3F F K M R,.m2F F K O Q,.m3F F K O Q,.m3F F K O R,.m3F F K Q R,.m2T F O Q R,.m1F G I J M,.m1T G I L M,.m3T G I L M,.m1T G I L O,.m2T G I L R,.m3T G I L R,.m1T G J Q R,.m3F G L O R,.m2T I J K L,.m3T I J K L,.m1T I J K Q,.m2F I K M O,.m1F I L M O,.m1T I L M R
]
private def spC4 : List OrigSpec := [
.m3T I L M R,.m3F I L O R,.m3T I L O R,.m3T I L Q R,.m3T I M O R,.m2F J K M O,.m3F J K M O,.m3F J K M R,.m3F J K M T,.m1F J K O Q,.m2F J K O Q,.m3F J K O Q,.m2F J K O S,.m2F J K O T,.m3F J K O T,.m1F J K Q R,.m2F J K Q R,.m3F J K Q R,.m1F J K Q S,.m2F J K Q S,.m3F J K Q S,.m2F J K Q T,.m3F J K Q T,.m2F J K R S,.m3F J K R T,.m2F J K S T,.m1F J L M Q,.m2T J O R S,.m2F J Q R S,.m3F J Q R S,.m2F J Q S T,.m3F J Q S T
]
private def spC5 : List OrigSpec := [
.m2F J R S T,.m3F J R S T,.m2F K L M R,.m2F K L O R,.m2F K L O T,.m2F K L Q R,.m2F K L Q S,.m2F K L R S,.m1F K M O Q,.m2F K M O Q,.m3F K M O Q,.m1F K M O R,.m3F K M O R,.m2F K M Q R,.m2T K O Q R,.m3T K O Q R,.m2F K O Q S,.m1F K O R S,.m2F K Q R S,.m2T K Q R S,.m2F K Q R T,.m3F K Q R T,.m1F L M O Q,.m1F L M O R,.m2T L M O R,.m3T L M O R,.m2T L M O S,.m1F L M Q R,.m3T L M Q S,.m2T L O Q R,.m3T L O Q R,.m2T L O R S
]
private def spC6 : List OrigSpec := [
.m3T L O R S,.m2T M O Q R,.m3T M O Q R,.m2T M O R S,.m2F O Q R S,.m2T O Q R S,.m3T O Q R S,.m3T O Q R T,.m1F O Q S T,.m2T O Q S T,.m2F O R S T,.m2T O R S T,.m3F O R S T,.m2F Q R S T,.m3F Q R S T,.m3T Q R S T,.k5 A B D E F,.k5 A B D F G,.k5 A B D F I,.k5 A B D F K,.k5 A B D F O,.k5 A B D G L,.k5 A B D G M,.k5 A B D G O,.k5 A B D I L,.k5 A B D I O,.k5 A B D K L,.k5 A B E F G,.k5 A B E F I,.k5 A B F G M,.k5 A B F G O,.k5 A B J K L
]
private def spC7 : List OrigSpec := [
.k5 A D E F G,.k5 A D E F I,.k5 A D F G M,.k5 A D F G O,.k5 A D F K L,.k5 A D F L M,.k5 A D G I L,.k5 A D G L M,.k5 A D G L O,.k5 A D I O R,.k5 A E F I M,.k5 A E J K L,.k5 A F I M O,.k5 A F J K L,.k5 A G I L M,.k5 A G I L O,.k5 A G I L R,.k5 B D E F G,.k5 B D E F I,.k5 B D E K L,.k5 B D F G M,.k5 B D F I M,.k5 B D F I O,.k5 B D F I R,.k5 B D F K L,.k5 B D F L M,.k5 B D F L O,.k5 B D G I L,.k5 B D G L M,.k5 B D G L O,.k5 B D G M O,.k5 B D G M R
]
private def spC8 : List OrigSpec := [
.k5 B D I L M,.k5 B D I L O,.k5 B D I L R,.k5 B D I M O,.k5 B D I M R,.k5 B D I O R,.k5 B D J K L,.k5 B E F I M,.k5 B E F I O,.k5 B E F K L,.k5 B E F L O,.k5 B E F L R,.k5 B E I M O,.k5 B F I M O,.k5 B F I O R,.k5 B F J K L,.k5 B G I L M,.k5 B G I L O,.k5 B G I L Q,.k5 B G I L R,.k5 B I L O R,.k5 D E F G K,.k5 D E F G M,.k5 D E F G O,.k5 D E F I K,.k5 D E F I M,.k5 D E F I O,.k5 D E F I Q,.k5 D E F I R,.k5 D E F J K,.k5 D E F K L,.k5 D E F K M
]
private def spC9 : List OrigSpec := [
.k5 D E F K O,.k5 D E F L M,.k5 D E F L O,.k5 D E F Q R,.k5 D E G I L,.k5 D E I K L,.k5 D E I L M,.k5 D E I L O,.k5 D E I L R,.k5 D E I M O,.k5 D E I O R,.k5 D E J K L,.k5 D E M O R,.k5 D E O Q R,.k5 D F I M O,.k5 D F I O R,.k5 D F J K L,.k5 D F K M R,.k5 D F K O R,.k5 D F K Q R,.k5 D F K Q T,.k5 D F K R S,.k5 D F M O R,.k5 D F M O T,.k5 D G I L M,.k5 D G I L O,.k5 D G I L R,.k5 D G I M O,.k5 D G M O R,.k5 D G M O S,.k5 D I J K L,.k5 D I L M O
]
private def spC10 : List OrigSpec := [
.k5 D I M Q R,.k5 E I J K L,.k5 E J K L R,.k5 E J K R S,.k5 E J M Q R,.k5 E J O Q R,.k5 E J Q R S,.k5 E J R S T,.k5 E K O Q R,.k5 E M Q R S,.k5 E O Q R S,.k5 F G M O R,.k5 F I J K L,.k5 F I M O R,.k5 F I M O T,.k5 F I M Q S,.k5 F J K M Q,.k5 F J K Q S,.k5 F J K Q T,.k5 F J M Q R,.k5 F J O Q R,.k5 F J Q R T,.k5 F J Q S T,.k5 F K M Q R,.k5 F K M R S,.k5 F K O Q R,.k5 F M O S T,.k5 F O Q R S,.k5 G I K O R,.k5 G I L M O,.k5 G I L M Q,.k5 G I L M R
]
private def spC11 : List OrigSpec := [
.k5 G I L M S,.k5 G I L M T,.k5 G I L O Q,.k5 G I L O R,.k5 G I L O S,.k5 G I L O T,.k5 G I L Q R,.k5 G I L Q S,.k5 G I L R S,.k5 G I L R T,.k5 G I L S T,.k5 G I M O R,.k5 G I M O S,.k5 G I M O T,.k5 G I M Q R,.k5 G I M Q S,.k5 G I M R S,.k5 G I M R T,.k5 G I M S T,.k5 G I O Q R,.k5 G I O R S,.k5 G I O S T,.k5 G I R S T,.k5 G J M Q R,.k5 G J R S T,.k5 G K M Q R,.k5 G L M O R,.k5 G L M Q R,.k5 G L M Q S,.k5 G L M R S,.k5 G L O Q R,.k5 G L O S T
]
private def spC12 : List OrigSpec := [
.k5 G L R S T,.k5 G M O Q R,.k5 G M O R S,.k5 G M O R T,.k5 G M O S T,.k5 G M Q R S,.k5 G M R S T,.k5 G O Q R S,.k5 G O Q R T,.k5 G O R S T,.k5 I J K L O,.k5 I J K L Q,.k5 I J K L R,.k5 I J K L S,.k5 I J K L T,.k5 I J K O R,.k5 I J K Q R,.k5 I J K Q S,.k5 I J M Q R,.k5 I J O Q R,.k5 I J Q R S,.k5 I J R S T,.k5 I K M Q R,.k5 I K O Q R,.k5 I M O Q R,.k5 I O Q R S,.k5 I O Q R T,.k5 J M O Q R,.k5 K M R S T,.k5 K O Q R S,.k5 K O R S T,.k5 L M O Q R
]
private def spC13 : List OrigSpec := [
.k5 L M O R S,.k5 L M O S T,.k5 L M Q R S,.k5 L M Q S T,.k5 L M R S T,.k5 L O Q R S,.k5 L O Q R T,.k5 L O Q S T,.k5 L O R S T,.k5 M O Q R S,.k5 M O Q R T,.k5 M O Q S T,.k5 M O R S T,.k5 M Q R S T,.k5 O Q R S T,.k6 A B D E G J,.k6 A B D E I J,.k6 A B D E J K,.k6 A B D E J O,.k6 A B D E J Q,.k6 A B D E J R,.k6 A B D E J S,.k6 A B D E J T,.k6 A B D E K Q,.k6 A B D E K R,.k6 A B D E K S,.k6 A B D E M Q,.k6 A B D E O Q,.k6 A B D E O S,.k6 A B D E Q R,.k6 A B D E Q S,.k6 A B D E Q T
]
private def spC14 : List OrigSpec := [
.k6 A B D F I L,.k6 A B D F J O,.k6 A B D F J Q,.k6 A B D F J R,.k6 A B D F J S,.k6 A B D G I J,.k6 A B D I K O,.k6 A B D J K Q,.k6 A B D J K T,.k6 A B D J O Q,.k6 A B D J Q R,.k6 A B D R S T,.k6 A B E G I J,.k6 A B E K Q T,.k6 A B E O Q S,.k6 A B E O S T,.k6 A B E Q R S,.k6 A B E Q S T,.k6 A B F J Q T,.k6 A B J K O Q,.k6 A B J M O Q,.k6 A B J Q R S,.k6 A B J Q S T,.k6 A B J R S T,.k6 A B K Q S T,.k6 A B O Q S T,.k6 A B Q R S T,.k6 A D E J O Q,.k6 A D E J Q R,.k6 A D E J Q S,.k6 A D E J Q T,.k6 A D E J R S
]
private def spC15 : List OrigSpec := [
.k6 A D E J R T,.k6 A D E J S T,.k6 A D E O S T,.k6 A D F J O Q,.k6 A D F J Q S,.k6 A D F K S T,.k6 A D F M O Q,.k6 A D F O Q S,.k6 A D Q R S T,.k6 A E F K Q T,.k6 A E J K M O,.k6 A E J K O Q,.k6 A E J K Q R,.k6 A E J K Q S,.k6 A E J K Q T,.k6 A E J K R S,.k6 A E J K S T,.k6 A E J R S T,.k6 A E Q R S T,.k6 A F G I J O,.k6 A F I L M O,.k6 A F J O Q S,.k6 A F J Q R S,.k6 A F J R S T,.k6 A F O R S T,.k6 A J K M O Q,.k6 A J K M O R,.k6 A J K O R S,.k6 A J K Q R S,.k6 A J K Q S T,.k6 A J K R S T,.k6 A J Q R S T
]
private def spC16 : List OrigSpec := [
.k6 A K L M O Q,.k6 A K L O R S,.k6 A K L Q R S,.k6 B D E J K M,.k6 B D E J K O,.k6 B D E J K Q,.k6 B D E J K R,.k6 B D E J K S,.k6 B D E J K T,.k6 B D E J M O,.k6 B D E J Q S,.k6 B D E J Q T,.k6 B D E R S T,.k6 B D F J M O,.k6 B D F J M T,.k6 B D F J O Q,.k6 B D F J O S,.k6 B D F J O T,.k6 B D F J Q R,.k6 B D F J Q S,.k6 B D F J Q T,.k6 B D F J R S,.k6 B D F K M O,.k6 B D F K O Q,.k6 B D F K Q S,.k6 B D F K Q T,.k6 B D F K S T,.k6 B D F M O Q,.k6 B D F O Q S,.k6 B D F O Q T,.k6 B D F O R S,.k6 B D F Q R S
]
private def spC17 : List OrigSpec := [
.k6 B D G I J O,.k6 B D J K O Q,.k6 B D J K Q R,.k6 B D J K Q T,.k6 B D J K R S,.k6 B D J K S T,.k6 B D K M O Q,.k6 B E F K O Q,.k6 B E F K Q S,.k6 B E F K Q T,.k6 B E J K M O,.k6 B E J K O Q,.k6 B E J K Q R,.k6 B E J K Q S,.k6 B E J K Q T,.k6 B E J K R S,.k6 B E J K S T,.k6 B E O Q S T,.k6 B E O R S T,.k6 B E Q R S T,.k6 B F I L O Q,.k6 B J K M O Q,.k6 B J K O Q S,.k6 B J K O R S,.k6 B J K Q R S,.k6 B J K Q S T,.k6 B J K R S T,.k6 B J Q R S T,.k6 B K L M O Q,.k6 B K L O R S,.k6 B K L Q R S,.k6 D E J K O Q
]
private def spC18 : List OrigSpec := [
.k6 D E J K Q R,.k6 D E J K Q S,.k6 D E J K Q T,.k6 D E J K R S,.k6 D E J K R T,.k6 D E J K S T,.k6 D E Q R S T,.k6 D F I L O Q,.k6 D J K M O Q,.k6 D J K Q R S,.k6 D J Q R S T,.k6 E F I K M O,.k6 E F I K Q R,.k6 E F I L M O,.k6 E F I L O Q,.k6 E F I L Q R,.k6 E F I L Q S,.k6 E F I M O Q,.k6 E F K M O Q,.k6 E F K O Q S,.k6 E F K O Q T,.k6 E F K O R S,.k6 E F K Q R S,.k6 E F K Q S T,.k6 E F K R S T,.k6 E F O Q S T,.k6 E J K M O Q,.k6 E J K M O R,.k6 E J K O Q S,.k6 E J K O Q T,.k6 E J K O R S,.k6 E J K Q R S
]
private def spC19 : List OrigSpec := [
.k6 E J K Q R T,.k6 E J K Q S T,.k6 E J K R S T,.k6 E J M Q S T,.k6 E J O Q S T,.k6 E J O R S T,.k6 E J Q R S T,.k6 E K L M O Q,.k6 E K L O R S,.k6 E K L Q R S,.k6 F G I J M O,.k6 F G I J O T,.k6 F G K M O Q,.k6 F G L M O Q,.k6 F I L M O Q,.k6 F I L M O S,.k6 F K L R S T,.k6 F K Q R S T,.k6 J K M O Q S,.k6 J K M O Q T,.k6 J K M O R S,.k6 J K M O R T,.k6 J K M O S T,.k6 J K M Q R S,.k6 J K M Q S T,.k6 J K M R S T,.k6 J K O Q S T,.k6 J K O R S T,.k6 J K Q R S T,.k6 J M Q R S T,.k6 K L M O R S,.k6 K L M Q R S
]
private def spC20 : List OrigSpec := [
.k6 K L M Q S T,.k6 K L M R S T,.k6 K L O R S T,.k6 K L Q R S T,.k6 K M O Q S T,.k6 K M O R S T,.k6 K M Q R S T,.j44 A G E F B D,.j44 A I B E D G,.j44 A I B F B D,.j44 A I E F B D,.j44 A I E F D G,.j44 A J B D G I,.j44 A J B E D F,.j44 A J B E G I,.j35 A J B B D E,.j35 A J B B D F,.j35 A J E B D F,.j35 A J E B D I,.j35 A K J B D E,.j35 A K J B D F,.j35 A K J B D G,.j35 A K J B E F,.j44 A L B K F I,.j44 A L J K B I,.j44 A L J K D E,.j44 A L J K D I,.j44 A L J K E F,.j44 A L J K F G,.j35 A L K B D E,.j35 A L K B D I,.j35 A L K B D J
]
private def spC21 : List OrigSpec := [
.j35 A L K B E I,.j35 A L K B F I,.j35 A L K D F I,.j44 A M B E D G,.j35 A O B D E J,.j35 A Q B D E J,.j35 A Q B D E O,.j35 A Q B D F J,.j35 A Q D F J O,.j35 A Q E B D G,.j35 A Q E B D J,.j35 A Q E B F J,.j35 A Q E D F J,.j35 A Q E F J O,.j35 A Q J B D E,.j35 A Q J B E K,.j35 A Q J E F K,.j44 B I D E F G,.j44 B I E F D G,.j44 B I E F F G,.j44 B J D E G I,.j35 B J D F G I,.j35 B J E D F I,.j35 B J E D G I,.j35 B J E F G I,.j35 B K J D G I,.j44 B L J K D E,.j44 B L J K D F,.j44 B L J K D G,.j44 B L J K D I,.j44 B L J K E F,.j44 B L J K E I
]
private def spC22 : List OrigSpec := [
.j35 B L K D E I,.j35 B L K D E J,.j35 B L K D F I,.j35 B L K E F I,.j44 B M E F D G,.j44 B M E K D I,.j35 B M J D G I,.j35 B O E D F J,.j35 B O E D F K,.j35 B Q E D F J,.j35 B Q E D F K,.j35 B Q E D K O,.j35 B Q J D F K,.j35 B Q J D F M,.j35 B Q J D F O,.j35 B Q J E F K,.j35 B Q J E I M,.j35 B Q J E M O,.j35 B Q K D E O,.j35 B Q O D E J,.j35 B Q O D F K,.j35 B R D F J Q,.j35 B R J D F M,.j35 B R Q D F J,.j35 B R Q D F K,.j35 B R Q E F K,.j44 D I E F F G,.j44 D J E F G I,.j35 D J E F G I,.j44 D L E F F G,.j44 D L E K F I,.j44 D L J K F G
]
private def spC23 : List OrigSpec := [
.j44 D L J K F I,.j44 D M E F G I,.j44 D M E F G L,.j44 D M E K G I,.j44 D M E K G L,.j44 D M E K I L,.j44 D M F K G L,.j44 D M F K I L,.j44 D M J K K L,.j35 D M E F I L,.j44 D O E F G M,.j44 D O E I G M,.j44 D O E K G I,.j44 D O E K G L,.j44 D O E K I L,.j44 D O E L G M,.j44 D O E L I M,.j44 D O F I G M,.j44 D O F K G M,.j44 D O F L G M,.j35 D O E F I L,.j35 D O E F K M,.j35 D O E G I J,.j35 D O E I L M,.j35 D O E J K M,.j44 D Q E K G M,.j44 D Q E K I M,.j44 D Q E K I O,.j44 D Q E L I M,.j44 D Q F K I M,.j44 D Q F L G O,.j44 D Q F M G O
]
private def spC24 : List OrigSpec := [
.j44 D Q J L E M,.j44 D Q J L I M,.j44 D Q J L I O,.j35 D Q E F I L,.j35 D Q E F J O,.j35 D Q E F K O,.j35 D Q E I L O,.j35 D Q E J K O,.j44 D R E J G M,.j44 D R E K I M,.j44 D R E O F J,.j44 D R E O F K,.j44 D R E O J K,.j44 D R E Q I L,.j44 D R E Q I M,.j44 D R F K G M,.j44 D R F K I O,.j44 D R F L G O,.j44 D R F M G O,.j44 D R F O G M,.j44 D R J K G M,.j44 D R J L I M,.j44 D R K M G I,.j44 D R K O G M,.j35 D R E F J Q,.j35 D R Q F I L,.j35 D S R F J Q,.j44 E L J K F G,.j44 E L J K F I,.j44 E M J K I L,.j44 E M J L F G,.j44 E O J K G I
]
private def spC25 : List OrigSpec := [
.j35 E O J F I L,.j35 E O J F K M,.j35 E O J G I M,.j35 E O J I K M,.j44 E Q J L F O,.j44 E Q J L I M,.j44 E Q J L I O,.j35 E Q J F I L,.j35 E Q J F J O,.j35 E Q J F K M,.j35 E Q J F K O,.j35 E Q J F M O,.j35 E Q J G I M,.j35 E Q J I L M,.j35 E Q J I L O,.j35 E Q J K M O,.j35 E Q O F K M,.j35 E Q O J K M,.j35 E Q O J K O,.j44 E R J L I M,.j44 E R J Q I L,.j44 E R O Q F I,.j44 E R O Q G I,.j44 E R O Q J K,.j35 E R J F J Q,.j35 E R J F L Q,.j35 E R J F M Q,.j35 E R J I L M,.j35 E R J I M Q,.j35 E R J K M O,.j35 E R K J K Q,.j35 E R Q F I L
]
private def spC26 : List OrigSpec := [
.j35 E R Q F K O,.j35 E R Q J K M,.j35 E R Q J K O,.j35 E R Q J K Q,.j35 E S J F J Q,.j35 E S J F J R,.j35 E S J F K Q,.j35 E S J F K R,.j35 E S J F L R,.j35 E S J F M Q,.j35 E S J F M R,.j35 E S J F O Q,.j35 E S J F O R,.j35 E S J I L Q,.j35 E S J K O R,.j35 E S J K Q R,.j35 E S J L O R,.j35 E S J L Q R,.j35 E S K L Q R,.j35 E S O F K Q,.j35 E S O F M Q,.j35 E S O J M Q,.j35 E S Q F K R,.j35 E S Q J K Q,.j35 E S Q J K R,.j35 E S R F K Q,.j35 E T J F J S,.j35 E T J F K Q,.j35 E T J K Q S,.j35 E T J K R S,.j35 E T J Q R S,.j35 E T Q F J Q
]
private def spC27 : List OrigSpec := [
.j35 E T Q F K O,.j35 E T Q J K Q,.j35 E T Q O R S,.j44 F L J K G I,.j44 F M J K G I,.j44 F M J K I L,.j44 F M J K K L,.j44 F O J K G I,.j44 F O J K G M,.j44 F O J K I L,.j44 F O J K I M,.j44 F O J K L M,.j35 F O J G I M,.j35 F O J G K M,.j35 F O J G L M,.j35 F O J I K M,.j35 F O J I L M,.j44 F Q J K G O,.j44 F Q J K I L,.j44 F Q J K I M,.j44 F Q J K I O,.j44 F Q J K K O,.j44 F Q J K L O,.j44 F Q J K M O,.j44 F Q J M I L,.j35 F Q J G I O,.j35 F Q J G L O,.j35 F Q J G M O,.j35 F Q J I L M,.j35 F Q J I L O,.j35 F Q J I M O,.j35 F Q J K M O
]
private def spC28 : List OrigSpec := [
.j35 F Q J L M O,.j35 F Q K I L O,.j35 F Q K I M O,.j35 F Q K L M O,.j35 F Q O I L M,.j44 F R J K G L,.j44 F R J K G M,.j44 F R J K G O,.j44 F R J K I L,.j44 F R J K I M,.j44 F R J K I O,.j44 F R J M I L,.j44 F R J O G M,.j44 F R J O I L,.j44 F R J Q G M,.j44 F R J Q I L,.j44 F R K M I L,.j44 F R K O G M,.j44 F R K O I L,.j44 F R K O I M,.j44 F R K O L M,.j44 F R K Q I L,.j44 F R K Q I M,.j44 F R K Q I O,.j44 F R M O G I,.j44 F R M O I L,.j44 F R M Q G O,.j44 F R M Q I L,.j44 F R O Q G I,.j44 F R O Q G L,.j44 F R O Q I L,.j44 F R O Q I M
]
private def spC29 : List OrigSpec := [
.j35 F R J G L O,.j35 F R J I L M,.j35 F R J I L O,.j35 F R J I M O,.j35 F R O I L M,.j35 F R Q G I J,.j44 F S J K I R,.j44 F S J Q I R,.j44 F S J R I L,.j44 F S K O I R,.j44 F S K Q I R,.j44 F S K R I L,.j44 F S K R I M,.j44 F S M Q I O,.j44 F S M Q I R,.j44 F S M R I O,.j35 F S J I O R,.j35 F S J L O R,.j35 F S K I L Q,.j35 F S K L O R,.j44 G S M O Q R,.j44 I Q J K M O,.j44 I R J K M O,.j44 I R J K M Q,.j44 I S J K O R,.j44 J R O Q K M,.j44 J R O Q K O,.j44 J R O Q K Q,.j35 J R Q K M O,.j44 J S O Q K R,.j44 J S O Q M R,.j44 J S Q R K Q
]
private def spC30 : List OrigSpec := [
.j35 J S K L Q R,.j35 J S O K M Q,.j35 J S Q K M O,.j35 J S Q K M R,.j35 J S Q K O R,.j35 J S Q K Q R,.j35 J S R K M O,.j35 J S R K M Q,.j44 J T O Q R S,.j44 J T O S M Q,.j44 J T Q S O R,.j35 J T K L Q S,.j35 J T K L R S,.j35 J T M Q R S,.j35 J T O K Q S,.j35 J T O M Q S,.j35 J T Q K O S,.j35 J T Q K R S,.j35 J T Q O R S,.j35 J T R K Q S,.j35 J T S K M O,.j35 J T S K Q R,.j44 K R O Q L M,.j44 K R O Q L Q,.j35 K R Q L M O,.j44 K S M Q L R,.j44 K S O Q L R,.j44 K S O R L M,.j44 K S O R L R,.j44 K S Q R L M,.j44 K S Q R L O,.j35 K S Q L M O
]
private def spC31 : List OrigSpec := [
.j35 K S Q L M R,.j35 K S Q L O R,.j35 K S R L M O,.j44 K T M Q L R,.j44 K T O Q L S,.j44 K T O R L M,.j44 K T O S L R,.j44 K T Q S L M,.j44 K T Q S L R,.j44 K T R S L M,.j44 K T R S L O,.j35 K T M L R S,.j35 K T O L R S,.j35 K T Q L M O,.j35 K T Q L M S,.j35 K T Q L R S,.j35 K T Q M R S,.j35 K T R L Q S,.j35 K T S L M O,.j35 K T S L M R,.j35 K T S L Q R,.j44 L S O Q M R,.j44 L S Q R M O,.j44 L T O Q R S,.j44 L T Q R O S,.j44 L T Q S M R,.j44 L T Q S O R,.j44 L T R S M O,.j44 O T Q R R S
]
private def origSpecsC : SpecTree := .node (.node (.node (.node (.node (.leaf spC0) (.leaf spC1)) (.node (.leaf spC2) (.leaf spC3))) (.node (.node (.leaf spC4) (.leaf spC5)) (.node (.leaf spC6) (.leaf spC7)))) (.node (.node (.node (.leaf spC8) (.leaf spC9)) (.node (.leaf spC10) (.leaf spC11))) (.node (.node (.leaf spC12) (.leaf spC13)) (.node (.leaf spC14) (.leaf spC15))))) (.node (.node (.node (.node (.leaf spC16) (.leaf spC17)) (.node (.leaf spC18) (.leaf spC19))) (.node (.node (.leaf spC20) (.leaf spC21)) (.node (.leaf spC22) (.leaf spC23)))) (.node (.node (.node (.leaf spC24) (.leaf spC25)) (.node (.leaf spC26) (.leaf spC27))) (.node (.node (.leaf spC28) (.leaf spC29)) (.node (.leaf spC30) (.leaf spC31)))))
private def rsC0 : List (List Lit × List Cid) := [
([Q1,D4,A5,A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,c K G,n1,iQ,f9,a T K,d0,b G E,fT,iM,j7,u7,bK,j4,z5,a G B,c A A,c I F,b L S,nF,w4,b J E,d T I,d T J,a L E,a L K]),([N F O Q,P F K O,J5,A0,P F L Q],[a0,a1,a3,a5,a6,a2,n1,nF,d0,b J E,h6,a J K,fB]),
([V0,P D E Q,D2,P F K O,L4,A0,N O Q T],[a0,a1,a4,a6,sL,n1,a B G,c G D,c G L,c J O,d T J,a R R,a T R,b B F,b Q M,d I O]),([G2,U1,A0,A6,A3,Y4],[a0,a1,a4,a5,a6,a2,oA,f9,a J A,a T K,l0,d0,c K R,j7,d K A,a F A,yF,bK,a L G,a E T,c G T,xA,c O E,c O K,d A T,b T E,b T R,e A M,b J E,d D F,rO,n5,a R R,a T R,b R F,b Q I,b Q M,b B B,d I R,d B J]),
([A1,N E O R,P F K R,U1,A2,Y4],[a1,a2,b Q I,f9,l0,d B I,j7,b Q Q,b A E]),([N E O R,S8,A0,A6,P I L S,W0,N O Q T,Q7,Y4,P F K R,U1],[a1,a4,a5,a6,a2,a R J,dT,a T R,xJ,l0,a R G,e A Q,a R E,bG,m5,xA,oL,d O E,c S D,zI,b S G,c O B]),
([P E F I,S0,B3],[a3,a6,a I K,c G K,c G Q,iM]),([A1,Q7,W0,U1,A2,Y4],[a1,a3,a7,a6,a2,b Q I,f9,l0,d A E,j7,a F A,b Q Q,b B B,a E T,b A E,b R F,d A A,fM,iT]),
([Y4,A6,A0,J5,A3],[a0,a1,a9,a4,a3,a7,a5,a6,a2,bR,n1,b L K,a J A,a T K,l0,d0,c K S,a B B,a F A,b J B,dG,a I M,a J Q,a I L,b D S,e A L,a G F,e A O,b M D,fT,h6,a K K,u7,b J E,j4,iK,n5,a T R,xJ,e A T,bG,xA,c D K,c R D,d Q K,d S T,c E R,iJ,xT,xR]),([S3,U9,F1],[a1,a9,a3,a5,a6,a2,a O F,fT,d0,iM,u7,z5]),
([W0,S8,A6,A0,U9],[a0,a1,a4,a3,a7,a6,a2,oA,dT,b D E,c L A,g4,f9,c K R,d J M,a Q Q,c J A,d R R,j7,a K R,b M B,bK,wE,e B B,rT,dM,m6,d L R,v5,jA]),([B3,P O Q T,U9],[a3,a7,a6,a2,z5,j4,iM,c J S]),
([S8,B5,U9,A6,A0],[a0,a1,a9,a4,a3,a7,a5,a6,a2,e B D,oA,n1,b D E,eM,c L A,xJ,f9,l0,d0,c K R,d J M,a Q Q,bG,j7,b J E,yF,b M B,bK,d T J,d T M,wE,e B B,a L L,dM,uR,c B T,d K K,sL,c G T,e B E,n6,cL,u7,b J O,c K Q]),([P E F I,U9,A0,A6],[a0,a1,a3,a7,a5,a6,a2,wK,oA,c L A,q6,d0,oE,c K R,a Q Q,a I G,yF,c G I,c G L,d D O,wE,b M B,c J A,e B B,g4,c I K,b J E,sL]),
([I7,L4,N I L R,A2,A1,M0,P J Q T],[a1,a4,a6,a2,sF,d K K,b B M,gT,b R R,d I M,c L F,b Q M,wQ,h4]),([A6,A3,A0,A5],[a0,a1,a9,a4,a3,a7,a5,a6,a2,oA,n1,c L A,x8,f9,d0,c K R,a Q Q,j7,yF,a I F,bK,wE,dM,e A K,e B A,d J K,e B G,b K F,a D Q,a T R,eM,e B D,e B F,e B B,a D O,b J E,d T J,d T M,a L L,uR,w8,sL,c G T,e B E,n6,cL,u7,b J O,c K Q])
]
private def rsC1 : List (List Lit × List Cid) := [
([S8,A1,X3,K5,A0,M2,G3],[a1,a4,a2,a T R,b D G,f9,d L G,d M D,j7,c I R,bK,m6,d I I,b Q B]),([A1,M2,R7,P B G I,K5,A0,X3,G3],[a0,a1,a8,a6,a2,e B K,b L O,l0,q6,b T L,xM,c I R,d I Q,e1,yG,d L G,b Q M,b A B,d A S]),
([A7,M0,B0,G3,B5,M2,K6,B4,K5,A0,E0,X3],[a1,a8,a9,a5,a6,a2,c I R,c E L,d0,a L D,d L G,c Q D,j4,gS,t2,aL,j6,b K R]),([N I L R,B0,A0,A3],[a0,a1,a8,a9,a4,a7,a5,a6,a2,hI,bR,n1,b L K,x8,f9,d0,c K S,j7,a K D,a T O,b B S,b F G,b J E,b J B,bK,a K B,a O D,a Q M,h6,lA,d T M,yE,o4,a Q O,a O E,a O I,a M B,c K J,a J M,a K F,a K Q,c L B,a J J,uR,y2,b J T,eS,a R O,c L J,c D S,c S M,c S O,bG,a D M,e B M,l6,m6,q6,c B I,b D G,d L G,d M D,c F G,tK,c D F,c E F,c6,d B O,e0,a T E,uF,gS,c T B,tD,aJ,b K I,b K R,n7,j6,b F M]),
([B1,S7,N D F K,B5,B0,V6,S8,G3],[a1,a9,a5,a2,d0,xI,t2,e0,j6,gS,b K R,aJ]),([X3,S8,B5,B0,A3,A0],[a0,a1,a4,a3,a7,a5,a6,a2,a R L,e B O,bR,eM,a F J,xJ,f9,l0,d0,a O T,n5,nF,c K S,cT,bG,j7,v9,a K S,b D T,bK,uR,yE,c B T,c K J,a J F,a J G,wM,uS,c J B,d R K,a G E,c D F,c E F,a G M,c B L,a G D,z6,d D Q,c0,jS,a J I,rL,e B B,jA,i1,c T D,z5,yI,a S E,iM,b K I,j2,d K L,c T B,c R A,hT,b F O,e0,mT,b F I]),
([B6,B3,B5,S8,A3,A0,B0],[a1,a4,a3,a7,a5,a6,a2,a R L,b M O,e B O,tQ,eM,iM,a F J,xJ,f9,a T K,d0,j4,a O J,a Q A,cT,bG,j7,d Q J,a O K,uS,b D T,bK,c A B,w9,oG,c J B,a G E,c G R,yI,d K L,c R J,c R M,j2,a G D,b K I,c T D,z6,c T B,a S E,gJ,hT,c R A,e0,b F O,b F I,mT]),([B3,S8,A0,B0,B5,A3],[a0,a1,a4,a3,a7,a5,a6,a2,e B O,tQ,mI,b L K,xJ,f9,l0,d0,j4,nF,fK,c J M,z5,bG,j7,qI,a F A,a J F,xA,t7,c D K,a L G,fM,a M I,d S T,b I E,iJ,c D B,d O E,a S T,c S D,c O D,b S G]),
([P F K O,X7,W0,A3,A0,K3,G2],[a1,a4,a6,a2,f9,l0,j7,bK,jA,d F O,c J B,b T R,wM,iR]),([N D F K,S8,A0,B5,B0,A3],[a1,a9,a4,a3,a5,a6,a2,a R L,e B O,tQ,qM,a D Q,dT,eM,f9,b B M,d0,n5,a Q A,b E T,a K M,a K O,b E B,j7,t2,b I O,fT,a S T,bK,j6,m1,a K T,nG,sM,i1,a D G,c R M,c E I,oG,m6,d E T,v5,c O A,zK,b S G,b F A,c S F]),
([S8,B5,A0,A3,B0],[a1,a9,a4,a5,a6,a2,a R L,e B O,tQ,qM,e D B,a D Q,dT,eM,xJ,l0,d0,n5,a Q A,a K M,b E B,bG,cL,t2,b I O,uS,j6,m1,d T L,c R G,c R J,a K T,b J R,c E S,oG,sM,d E T,wM,jI,c B T,m6,zK,c O A,d O J,b S G,c S E]),([B5,A3,A0,B0],[a0,a1,a8,a4,a5,a6,a2,e B O,xG,bR,a R O,l0,n5,q6,rO,c K S,c B B,c E S,a K S,aT,u3,bG,c J B,c R F,wM]),
([P E F I,P F J Q,B0,A3,A0],[a1,a8,a9,a3,b0,a7,a5,a6,a2,e B O,e D E,a I D,q6,f9,a J D,a J E,a T K,b B M,l0,d0,a I O,rO,j7,c J Q,lB,a F D,b Q R,oK,b T R,c E S,c G B,a E K,a F B,b A E,hS,a D I,a E G,cR,m7,l4,d A A,b A I,b B B,aG,a J I,d A B,d A E,b L S,j4,c O K,t2,e B B,j6,d B D,b K R,d J E]),([B1,G2,P D J Q,A3,A0,A7,G9,B0],[a1,a9,a4,a5,a6,a2,c G G,e B O,e D E,d0,a K M,n5,wM,t2,b I O,jT,dL,m1,j6,a T R,eM,a K T,sM,jI,b Q K,b T R,d B D,m7,b B B]),
([B3,A7,W0,U1,A1,A2],[a3,a7,a6,a2,j4,qS,e A T,iM,z5]),([P F J Q,A3,A0,B0],[a1,a9,a4,a3,a5,a6,a2,e B O,e D E,dL,gT,l0,nF,a F J,a T R,sO,a F D,b D B,a F T,a G F,a F B,b O S,m6,wG,a K O,e D G,fT])
]
private def rsC2 : List (List Lit × List Cid) := [
([A3,A5,A0],[a0,a1,a4,a3,a7,a5,a6,a2,gK,bR,f9,d0,e B O,e D E,e D J,c K S,j7,nF,wM,a K S,bK,a J F,a J G,w9,c J B,yE,a G M,u3,a B D,lB,c K J,d D Q,a F J,a T R,eM,m6,uS,iT,jJ,v7,b Q B,f7,d I I,g2,c L D,c L G,d T O,d B K,b A I,b A O,z5,iM,j2,d K L,l3,b A S,b J O,d B L]),([B3,A1,A8,I7,B0,F1,A5],[a1,a8,a4,a7,a5,a6,a2,x8,c J L,gT,d0,j4,b M O,hJ,qS,w2,d Q J,m6,m9,a S O,a T Q,b S J,rK,jJ,j2,d F E,d K G,yI,d K K,b K J,b F F,c S T,b R A,b A K]),
([E8,A1,A5,F9],[a1,a8,a9,a4,a3,a7,a5,a6,a2,m6,a R B,fR,b M K,b O A,b O F,x8,q6,gT,d0,m5,a O E,m9,a D Q,dT,a T R,eM,b D G,e D L,b D B,dK,b O S,rK,b Q B,d J T,cL,b E B,xI,t2,b I L,b G B,b R A,c A O,c K O,d F E,c M O,b J M,d K I,d K L,b A L,b B J,b J J,d F J,o9,b L A,f5,d I J,jJ,xO]),([K9,W7,J4,A7,A5,A8,B8,O1],[a9,a2,d K L,d J S,b J J,gF,o9]),
([E0,A2,S1,A1,L8,A7,B9],[a1,a6,a2,b T J,sJ,l0,uB,e1,c S L,b A A]),([A2,L8,Y8,S6,A8,S1,A1,A7,B9,I8],[a0,a8,a5,a6,a2,b O Q,e D Q,aT,d J Q,eR,a S S,b E L,nB]),
([L8,A1,A5,F9],[a0,a1,a8,a9,a4,a3,a5,a6,a2,e D M,bR,eM,b L D,b O F,a I J,a I K,d0,b B O,xI,t2,b I L,b I O,b R A,c A O,c8,c J D,c K O,d S K,xQ,aB,e D R,a B F,a T S,yG,b A F,a E E,c F O,a E M,d J Q,yE,eR,c M L,b J D,b B K,b A S,m0,zS,iL,d7,rF,v6,c Q A,b G F,a E D,b R E,v0,d R I,wD]),([A1,A5,A0],[a1,a8,a9,a3,a7,a5,a2,e D K,l0,d0,a R B,b M K,b O A,b O F,e D M,qT,m5,a O E,qS,e D L,rE,b B O,t2,b I L,u7,b I O,c K O,c K Q,d S K,b J M,b J O,d J S,e D O,dO,c F O,gF,d F S,a F D,jT,yG,o9,a F B,b Q K,b J J,b R G,sM,b B B,d B D]),
([K9,B9,B5,A7,A5,A8,O5],[a1,a8,a9,a4,a7,a5,a6,a2,a R O,qS,l0,d0,dO,rE,j4,jT,c B B,t2,b I L,aT,c K O,bG,b J M,c B R,e D O]),([P F J Q,A7,B5,B9,Q6],[a1,a8,a4,a5,a2,a R O,a J E,l0,mL,c B R,aT,bG]),
([E0,W7,A8,S5,L8,B5,B9,A7,A5],[a0,a1,a8,a9,a4,a5,a6,a2,c E J,c F O,c I O,gF,b G J,b L K,eM,a I K,d0,aT,a O B,xI,t2,bG,b J D,c Q D,o9,d8,wL,gS,a E Q,z8,aK,b K T,d K I]),([A7,A5,A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,e D K,t6,wK,d0,xD,b I I,b L D,b O A,b O F,a R O,oE,qS,a I G,rE,j4,t2,u7,b I O,c A O,c8,c K Q,d S K,b J O,e E A,eM,c G J,c G L,nJ,b I T,b L T,u6,e E D,b G Q,d J Q,yE,eR,b J D,a T J,b E L,q4,nB,hL,b S E,a S S,a R T,c R R,aT,a E A,c B E,x4,d R I,fO]),
([B8,W7,A5,A0],[a1,a9,a4,a3,a5,a6,a2,e D K,t6,e E E,x8,d0,b L D,fR,b O A,b O F,m6,q6,d K K,x7,d K O,dT,eM,b D G,xJ,b F F,t1,b D Q,d K L,d J T,bG,b J J,o9,t9,w3,d R S,f6,w5,bD,e0,d F F,rM,sG]),([W7,A5,A0],[a1,a4,a3,a7,a5,a6,a2,e D K,e E E,e E F,d0,fR,b M K,b O A,m6,q6,t2,d K F,a O E,d K K,a D Q,dT,b D G,j4,yI,a K L,b F F,b I T,w2,b M R,b E F,a Q J,a Q G,gQ,d R B,qA,zR,d O K,d F J,d F G,b J M,c S Q]),
([A5,A0],[a1,a9,a4,a3,a7,a5,a6,a2,e D K,e E E,e E G,f9,gT,d0,a R B,b O F,m6,q6,a J D,j7,sO,m5,dT,bK,a F T,c I D,b S J,a O S,b F S,jT,d S K,b I O,c J L,j4,b M O,d Q J]),([B6,P F J Q,A0],[a1,a4,a3,a7,a5,a6,a2,e E I,iM,x8,gT,d0,a R K,sO,t2,h3,a F T,j4,b M O,qS,d Q J,m6,m9,b S J,a S O])
]
private def rsC3 : List (List Lit × List Cid) := [
([P F J Q,A0],[a1,a9,a4,a3,a5,a6,a2,e E I,e E J,f9,a J D,a J E,b B M,l0,d0,a R K,j7,a R L,b O G,bK,c J L,b I Q,g9,a L T,d I F,d Q M,a L S,c S A,d D E,d D G,c B J,jO,a R O]),([X9,E0,B4,B9,B5,A8,A4,W7,R2],[a1,a8,a4,a5,a6,v4,b K T,x8,fL,d K I,aK,b D B,gS,m9,c Q D,c E J]),
([E0,B5,A0,B8],[a0,a1,a8,a9,a4,a3,a5,a6,a2,e E I,e E K,oA,x8,d0,a R K,b I B,a R D,a R L,b I A,b L E,b O B,b O G,a L R,qR,fA,d K G,d K K,d K O,b7,a T M,b F F,b D Q,d S L,c L J,c D R,c S M,bG,e E L,vS,t9,a M D,c F G,c I R,f6,w5,a T I,q6,b T Q,e0,d F F,rM,sG]),([B5,B8,A0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,e E I,e E M,a R O,x8,d0,a R K,yE,a R D,b L E,b O B,b O G,b J B,qR,d J Q,a Q B,d K B,c A O,c8,x7,d K D,eR,b D D,a Q I,b D R,t1,v4,m9,c K Q,a F L,vS,b J O,mG,c I R,b E F,n5,dO,b J E,b E L,nB,a S S,aT,c B E,x4,d R J,d E S]),
([F8,B8,A0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,e E I,e E O,x8,d0,yE,a R K,b J B,a R D,b L E,b O G,a Q K,qR,d J Q,c A O,x7,d K D,eR,a Q D,b D D,t1,v4,c K Q,m9,vS,b J O,c I R,n5,dO,b J E,b B K,b E L,zS,a E O,c S O,d7,a E M,c Q A,c M L,b R E,v0,b A S,d R J,m4]),([K5,O5,A0,A1,R1,Y9],[a1,a4,a3,a6,e E I,e E K,c A L,c I R,a R K,c M I,m6,q6,b O G,a T G,a T R,c L G,d K L,b Q B,jJ,b A S,d I K,yA]),
([B8,A0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,e E I,e E K,e E O,e E Q,oA,x8,d0,a R K,a R D,a R L,b I A,b O B,b O G,qR,fA,d K G,d K K,c J D,x7,c J L,d K O,b7,b B Q,t1,u7,b D Q,d S L,c K Q,b J O,e E R,vS,b J J,d K L,eM,q6,c F O,e D Q,yG]),([A1,L5,A9,K8,A2,N A J K,B4],[a8,jJ,b R A,c S T,b A K]),
([I8,R8,N E J S,N D F M,S6,A9,B5,K8],[a4,hT,rM,c S R,d A M,oM]),([A0],[a1,a4,a3,a7,a5,a6,a2,e E I,e E K,q3,x8,f9,a T K,d0,a R K,iM,j7,t2,a R D,b L E,gM,b O B,h3,gE,bK,j4,yI,qR,d K F,d K G,d K K,b M O,hJ,l5,c G E,qS,b M S,qA,b F F,a O J,a S M,c S M,c S O,a T I,m6,m9,q6,wF,c K F,a D M,a S O,a T Q,b D G,a M Q,b S D,b T Q,rD,l6,bJ,a M O,d F K,d M Q,lD,tL,oB,e E T,bG,c S B,u0,e0,nI,gD,a T E,dJ]),
([B4,N F J R,W4,P A B J,Q7,I9,D9,N A J K,D7,N B J M,S8],[a1,a4,a7,a5,a6,a2,g6,c R B,e0,a D Q,x8,f9,b O K,uG,b J L,b E F,j7,c J T,d Q J,bK,b O E,b S A,gD,bB,z4,a T E,dJ]),([O2,Q7,D7,Q4,A2,D1,A4,A8,W7,S8],[a1,a4,a3,a7,a5,a6,a2,g6,a D R,dT,eM,a L B,gE,hJ,l5,d K M,lL,d R B,d0,gG,d K L,a L A,a S M,nI,b D M,b S K,c D A,eA,b R T,e F D,a T B,b F F,b F G,zM,wM,d M I,b O E,b S A,c J T,c R K,b F J,d M F,a D T,d E I,b E J,aD,c R Q,gD,h2]),
([B3,W7,A8,D1,D7,Q4,A4,S8,B5],[a1,a4,a3,a7,a5,a6,a2,g6,a B I,dT,eM,b D I,d K M,x8,d0,j4,gG,d K L,a I B,b D M,a L B,hJ,l5,e F E,bA,a L A,c M J,a S M,b F K,b J J,b K T,d O T,b R T,a R I,a K E,c R B,c K A,h1,a T B,b F G,zR,a A T,wM,d M F,a G Q,b S A,b T B,d E I,a D T,aD,b E J,gD,c R Q,h2]),([W7,E0,D7,S8,A8,D1,A4,B5,G9],[a1,a9,a4,a3,a5,a2,g6,d K I,eM,d0,gG,e F F,d K L,cL,xI,t2,uG,e0,d K O,j6,b D Q,oO,w5]),
([D5,J3,G3],[a1,a9,a7,a5,a6,a2,j6,d Q J,d0,j4,t2]),([B4,N J Q S,D7,A8,A6,Q8,S8],[a0,a1,a8,a9,a4,a7,a5,a6,a2,g6,e0,oA,c Q D,a D Q,eM,b D G,gE,f9,d0,a G T,a O F,j7,bK,c E D,c E E,a I I,zT,yF,wE,c E I,d Q T,b I J,d L Q,d L R,c Q F,oI,b E E,l5,d S O,d D K,u7])
]
private def rsC4 : List (List Lit × List Cid) := [
([P F J Q,S8,A8,D7,A4],[a1,a8,a4,a3,a7,a5,a6,a2,g6,f9,a J D,a J E,l0,d0,gG,j7,a F D,c B R,c B S,bK,c D M,d R A,c G R,d O A,e F I,b M A,zL,c D A,e F J,xI,b F G,j4,d M Q,iT,b M T,d Q S]),([E8,A8,D7,B5],[a1,a4,a3,a7,a5,a6,a2,m6,gE,x8,q6,d0,a O F,m9,b D G,xJ,cT,b D B,oR,b D T,cB,j1,a L I,d J T,d D M,b J S]),
([K9,B8,J4,A7,O6,L9,O1],[a9,a2,sM,d J S,uG,c E J,j6]),([D5,O4,A2,O1,A7,O6,Y8,B8,O9,L8,J4,V4],[a0,a1,a8,a9,a3,a5,a6,a2,g6,a B K,d Q B,c K L,j6,d0,gG,b E F,b E L,b G L,b L F,l7,nB,c S O,jK,g5,yE,c E A,a S S,b J B,aT,zQ,x4,f1]),
([A8,D7,B5],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,g6,e F L,oA,a R O,gE,d0,gG,qS,a O F,rE,j4,xI,t2,b I L,b I Q,c Q D,c A O,c8,c K M,mR,c E I,b J L,c E M,wE,d J I,e F M,yF,b D Q,a F L,mG,sE,b G K,zL,eR,zT,c E K]),([L8,A6,A2,Q0,U6,D7],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g6,oA,bR,eM,a I K,d0,a R M,tF,q6,xI,u7,a F L,c Q D,fT,c E I,sK,d J E,wE,b J S,yF,n8,e9,zT,mG,c E K,yE,d J T,b J B,d T T,c E O,d Q E,zQ,x3,b E M,d E B,nB,x4,a S R,aT]),
([F8,D4],[a0,a3,a L F,b L O,d Q G,a O L]),([B1,A7,D4,D7],[a1,a8,a9,a3,a5,a2,d0,xI,u7,c Q D,fT,c E I]),
([A7,D7,B5],[a1,a8,a4,a3,a7,a5,a6,a2,g6,dS,a R O,l0,d0,qJ,b K Q,b M E,b M I,iM,b O G,zL,uL,sM,c A T,wJ,aT,b T T,j4,z5,oR,a B A,c E G,a F A,c B K,xA,c Q D,fM,a T B,b F G,b M J,a A T,d L I,nF,d Q L,b T D]),([Y4,G4,A4,D7,A6],[a1,a8,a9,a3,a7,a5,a6,a2,g6,a J B,l0,d0,a L A,lQ,a F A,xA,c B K,a L G,b L S,fT,b T S,c D O,b M T,a T B,b F G,a A T,d L I,nF,d Q L,b T D]),
([K3,B4,F6,F4,Y7,D7,D4,A6],[a1,a4,a2,b1,c F D,f9,nI,lD,j7,a T D,bK,dJ,gD]),([D7,B5],[a1,a9,a4,a3,a7,a5,a6,a2,g6,dS,m3,x8,f9,d0,qJ,b M E,iM,q6,m9,j7,a Q Q,zL,a D Q,eM,b D G,xJ,e5,b D B,bK,sM,oR,lQ,cQ,d J K,d J L,z5,b K F,b E B,xI,u7,e B B,e0,c E D,e G D,a I I,d L Q,b I J,oI,c Q F,d S O,dQ,w3,b O I]),
([E1,J5,L4,E0,F0,A4],[a1,a9,a6,a2,rI,d S O,l0,d K K,a L T,c B S,a L S]),([P G M R,W8,A2,K5,D1,W1,G2,A4,Q2,G9,U9],[a0,a1,a4,a5,a6,a2,a B M,d L Q,d L J,b L M,x8,f9,a B L,c D D,c A T,j7,c2,m9,bK,a S O,c E D,jA,d I B,z6,a D I,b S K,w6,d R G]),
([Q2,F0,J4,A4,K9,D4,A2,D1,W1,G9,P L M T],[a0,a1,a9,a4,a3,a5,a6,a2,g6,lQ,n1,d T A,a D R,a O L,fT,f9,d0,mR,a M S,a O A,a L G,j7,yF,b J B,xA,bK,e G G,oI,x2,dQ,c G S,c K G,f6,b E R,n6,qF,b J Q,yB,d T S,hA,b T A,o1]),([P M R T,R3,A6,A4,P D F K,P F L O,F0],[a1,a9,a3,a5,a6,a2,hA,d T S,d0,c D G,o1,d O S,b J B,a Q K])
]
private def rsC5 : List (List Lit × List Cid) := [
([Q1,Q0,D1,A2,W3,K9,J4,A6,A4,P D F K,P F L O,F0,P K O S,D4],[a1,a9,a4,a3,a6,a O O,c A T,lQ,fT,c D E,q6,c K G,dT,e G J,b J Q,d M B,d M M,rS,d G I,tL]),([B1,A4,W1,G9,A6,A2,D1,K9,D4],[a1,a9,a4,a3,a5,a6,a2,g6,c A T,lQ,a D R,f9,d0,q6,j7,cL,t2,u7,b I Q,dT,bK,c K L,mR,e G I,uG,a O Q,b1,c F D,vO,d Q T,c M F,a S M,f6,c B S,d K L,b K Q,b O G,c T G,x5,aJ,c T S,e2,b O I,a M M,n3,a M L,tL,d G J,d G O,yF,x2,b J O,oI,d M M,d B S,c R L]),
([F0,A4,B3,G6],[a1,a6,a2,g6,a Q F,d M T,l0,zL,z5,c D L,a F A]),([P J Q S,A8,W2,A4,G6,P F I R,P E F M,A5,P A B J,A2,D1],[a5,g6,n3,c B G,d E I,b F B,d M E,c R K,b K B,d O L]),
([B6,P D F K,D4,P F I R,Q7,E1,G6,A5,A2,D1,A4,M3],[a1,a4,a3,a7,a5,a2,g6,b K G,a D B,a D R,iM,d0,c S R,gE,c E B,l5,a F E,a O F,w2,a S M,c D D,e G O,lL,d Q S,b M Q,oJ,b K B,d O D,hE,c B T,d R O]),([N J O Q,J5,N F J M,E1,E0],[a0,a1,a5,a6,a2,d Q L,a L G,n1,d0,d L I,h6,b J E]),
([J5,A4,D4,P F I R,G6,A2,D1,M3,B3],[a1,a4,a7,a5,a6,a2,g6,lQ,c A T,yD,a D R,a L A,f9,d0,j4,q6,a Q E,b M T,c B K,j7,dT,yF,e G R,bK,b S I,xA,d D Q,z5,e B E,b K G,c T B,e G Q,qR,b O D,b M Q,d K K,lL,c B S]),([R3,A4,G3,I9,N E O S,N J O S,Q7,P L R T,L2],[a0,a1,a4,a7,a2,b M S,n1,f9,d Q Q,d T E,j7,b I D,bK,c D B,d G S,b E S]),
([E8,A6,D4,B5],[a1,a4,a3,a7,a5,a6,a2,g6,lQ,e G E,m6,b F R,a R O,a L A,x8,q6,f9,a T K,l0,d0,hT,gS,c B F,m9,dT,eM,b D J,xJ,j7,b D B,bG,bK,x9,j4,c J T,a Q Q,e G S,b F T,y4,b K Q,iM,c T G,z5,a F A,a F S,c A A,t7,uK,c D J,a E F,c M T,fM,d Q I,d K T,cO,d M K,nF,b K B,b4,mJ,b6,a L J,d T B,nE,y3,oF,d R L,d R M,c R S,qO,d S F,bE,d E F,aS]),([Q1,W2,A5,N D F K,A4,Q7,L0],[a0,a1,a4,a3,a5,a6,a2,g6,c I T,n1,x8,f9,gT,l0,b G T,fM,j7,a F R,c R D,aS,bK,c I F,c E Q,d M K,d E O,b4,d S F]),
([N J O Q,J5,N F J M,E0,Q7],[a3,g6,e G R,fM,b M J]),([Q7,P B D K,Q2,W1,A7,I9,A4,N F J M,E0,A5,N D F K,L0],[a0,a1,a9,a3,a7,a5,a6,a2,g6,cG,v2,gF,n1,c E G,qS,x8,f9,l0,d0,b O K,c I S,iM,j7,e I B,a I F,a S T,e I D,uE,u5,d J K,z5,b K F,u7,e B B,a M R,d S O,cM,oI,b R O,d D D,f4]),
([N D F K,A5,A7,Q2,D4,I9,B5],[a1,a9,a3,a7,a5,a6,a2,g6,rT,lQ,a R S,m3,a L A,a E R,a F O,f9,l0,d0,gF,gS,a F I,j7,c B K,a F G,a S T,qQ,dI,j4,u7,b I Q,fT,d S O,mR,c E I,oI,uE,c2,d D D,d I B,f4,w6]),([N F G M,G4,W1],[a E J,aK]),
([O7,A7,Q2,D4,B5],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g6,lQ,m3,n1,a R O,l0,d0,j4,d J B,gG,gS,a M S,c A T,a T L,u7,b I Q,yF,aT,c L J,fT,d T A,mR,bG,e I G,a L G,cA,c E I,c I J,xA,c T E,c L L,x2,qQ,oI,eQ,d B T,d D D,d L J,d L Q,d I E,f4,c D D,b R O,w6,a S T,a G O,d R G,m8,b S T]),([R3,A4,Q7,A7,D4],[a0,a1,a8,a9,a3,a7,a5,a6,a2,cG,n1,a L A,c E G,qS,c I I,b B M,l0,d0,rB,iM,b O I,a Q Q,a D G,c I J,b L R,fT,u7,c G K,z5,a S J,a F A,t7,c R D,c D J,i7,d K T,nF,yK,b M S,mJ,d I A,d S S,b R M,d R F])
]
private def rsC6 : List (List Lit × List Cid) := [
([Q1,A4,P D F K,A5,U1,D4,A7],[a3,c E Q,c K G,c R E,b I F]),([A6,D4,B5],[a1,a8,a9,a4,a3,a7,a5,a6,a2,g6,lQ,e G E,cS,a R O,a L A,l0,d0,gS,nA,c A T,e I I,aT,qS,c I I,bG,e I G,iM,a Q Q,c B K,mQ,gF,l1,c D B,b I D,yK,e I K,e I D,xA,z5,e B B,u7,c D D,d S O,d L Q,oI]),
([A7,D5,E0],[a1,a9,a3,a7,a5,a6,a2,g6,c I I,d0,gG,j4,wB,t2,j6]),([O7,D4,G1,Y5,A4,I7,D5],[a0,a1,a9,a4,a3,a5,a6,a2,g6,lQ,b L L,qJ,x8,d0,rE,j4,d J B,gG,e I M,t2,bK,m6,m9,q6,j6,a S O,eM,oO,c I B,f6,d K Q,d K R,cI,d B Q,hB,b J K,b D Q,e6,jK,e A I,a L L,d G E,a M F,tL]),
([B1,D1,A2,P F L R,Q7,D9,A8,W7],[a1,a4,a7,a5,a6,a2,g6,c A S,d0,q6,cL,t2,dT,b J K,d K O,d R T,e A I,b D Q,tL,d G E]),([D4,B5],[a1,a4,a3,a7,a5,a6,a2,g6,lQ,e G E,e4,a R O,x8,a T K,gG,hT,rM,b L F,b M L,b O E,zL,a B J,a O M,a Q L,qJ,e I M,a O E,m6,m9,q6,a D K,a S O,b D D,a D Q,eM,bG,j5,l5,eA,d Q J,a S M,f6,d M G,hM,b S J,c A B,b S A,d B Q,h0,d K K,d K L,c R K,zR,l6,e I Q,d B R,n7,lI,b K I,b M T,c S R,d E I,d G G,b F D,tL,d R T]),
([D1,E0,A2,A4,Y5,L9],[a1,a9,a4,a3,a7,a5,a6,a2,g6,mL,a L B,d0,gG,q6,rE,j4,dT,eM,t2,sM,d J I,uG,b J K,b D Q,c K L,j6,i5,jK,e A I,b L F,oO,a M B,f6,a M F,d B Q,tL,d G E]),([E0,Q4,L9,A2,A4,Y5],[a0,a1,a4,a3,a7,a5,a6,a2,g6,e I S,oA,n1,a L B,d0,wE,gG,m6,rE,yF,wB,e I M,a O A,uG,b K R,b K S,b J B,sM,zT,eM,gF,c G O,e A G]),
([A4,L9,A2,Y5,W1,I8],[a0,a1,a9,a3,a7,a5,a6,a2,g6,a B Q,a L B,d0,gG,e I G,rE,j4,d J E,t2,b I L,b K Q,bS,c K M,c8,eR,b J L,hL,d J S,b E L]),([B5],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,g6,e G E,e I R,oA,bR,a R O,x8,d0,gG,gS,rM,a L B,sK,wE,a B J,e J A,a I T,rE,j4,b J S,a T M,hB,bG,t2,b I L,c L J,hD,a D K,aT,c S K,c S M,c K M,m9,a B L,a F L,tO,v2,b J L,mL,c B D,e F M,yE,b J B,c A R,lO,zQ,mG,x4,a M G,sE,d E B,d D L,uA,b G I]),
([A2,V7,E6,O1,S9,X2,K5,P E F I],[a0,a1,a8,a3,a5,a6,a2,g6,o3,a B T,bR,n1,c S O,q6,gG,d S D,a O A,b O Q,c A R,c J F,v3,aT,vT,c S L,a L I,a T T,hG,d J E,d G R,b K Q,d A J,eR,b A S]),([G6,V7,D1,F8],[a0,a1,a8,a4,a3,a7,a5,a6,a2,g6,o3,lQ,bR,d0,yE,zL,gG,a L B,sK,b J B,rE,b J S,c A R,uG,d J T,eR,b D G,b K Q,b O G,q6,d J E,d T T,c G A,d Q E,zQ,iI,b B L,gR,zS,v0,aG,c Q A]),
([F8,D2],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,g6,o3,lQ,b L Q,bR,a B G,d0,yE,gG,a L B,sK,wE,h8,b J B,a O R,rE,j4,b J S,b I R,c A R,t2,b I L,d J T,d K B,c K M,b A B,u1,q9,b J L,q6,a E M,d J S,c M L,z2,yG,tG,qG,c K L,d Q B,b L F,b A S,b B K,b G L,g5,zS,jK,d7,c G A,c Q A,zQ,v0,tE]),([O7,V9,E0,D5],[a1,a9,a4,a3,a5,a6,a2,g6,o3,e I M,d0,rE,j4,gG,m6,q6,t2,b I L,a T R,j6,c K M,b Q A,n9,b J L,d G M,jJ,d A G]),
([D5,D2],[a1,a9,a4,a3,a7,a5,a6,a2,g6,o3,e J F,a B G,qJ,x8,gT,d0,gG,e I M,gE,m6,m9,q6,a T Q,aA,b B D,c O S,b O S,rK,b Q A,a D E,a B O,j2,b G D,a B S,b A I,d G A,d M S,b A S,e J G,hJ,c J T,eA,jJ,b O E,l3,zM,b J L,b A Q,d A G,vQ,d G M,t2,j6]),([O5,M7,U4,V7,N E J T,E0,N E J S,K9,S0,B4,A6,A2,S7],[a0,a1,a8,a4,a3,a5,a2,g6,o3,n6,oA,b D O,c S I,d0,sM,gG,d G L,b1,d Q T,jJ,eT,d F T,c T J,c T L,d K L,b J S,yF,b O G,zT,aF,d M B,d G M,rS,d A I,d I G,a T F,n4])
]
private def rsC7 : List (List Lit × List Cid) := [
([B1,G2,A6,N E J S,G7,N E J T,E0,S0,N D E L,O1,V7,J4,U4,K9,B4,A2],[a1,a4,a3,a5,a2,g6,b A O,f9,d0,sM,gG,a E B,j7,u7,bK,jA,e J J,b A T,b J O,b J Q,c7,d A J,d G O,d G Q,yF,b J B,u9,d G K,rI,hA,c K G]),([D1,J4,A2,D2],[a0,a1,a4,a3,a7,a5,a6,a2,g6,o3,a B M,a B E,e J F,e J I,wK,b F Q,a D S,x8,d0,b O Q,b O R,b O S,b Q A,b Q B,c L M,b R D,a Q Q,uG,zL,oE,b O O,q6,b G A,c S M,c S O,b J L,b E A,b B D,u1,gL,oR,a D A,d D S,sM,b A I,b M B,e B B,b R S,o2,xE,z5,iM,d K L,a F T,sO]),
([B3,V7,A7,U1,A2],[a3,a7,a6,a2,o3,j4,b Q I,wG,qS,wQ,iM,cE]),([A5,K5,A7,A2,P D F K,G2,G9,Q2,F0,E0],[a9,a2,g6,o3,gF,d S O,oI,d L B,d L Q,d I E,d B A,b Q L]),
([G2,Q2,E0,A7,P D F K,G9,A2,D4],[a0,a1,a9,a5,a2,g6,o3,b T I,c I J,h9,b F L,n1,d0,c L R,a M S,e J M,yF,b A O,u7,b I Q,mR,e J O,b O D,g9,h4,d I D,b Q L]),([S3,P F M Q,A2,A7,P J M Q,P D I K],[a0,a1,a9,a4,a3,a5,a6,a2,g6,o3,n1,b M D,fT,x8,gT,d0,b R B,u7,j4,e J M,cG,b E K,yK,d F D,a F Q,b Q J,fS,d G T,b4,d S F]),
([B3,A7,D2,U1,A2,N D E M],[a6,e J M,c T F,a D A]),([E6,L6,A6,N D E O],[a0,a1,a5,a6,a2,oA,c S L,b2,d0,c J E,yF]),
([J4,A2,D2],[a0,a1,a8,a3,a5,a6,a2,g6,o3,e J F,e J I,dF,wK,n1,a J R,f9,d0,gG,a Q Q,uG,zL,m6,aT,oE,j7,b J L,yJ,lB,wB,a T T,a I G,b A E,a G J,a O A,a E L,b Q D,b J B,a I M,a I Q,e J R,a G R,b Q I,e J T,b A A,sM,nA,e J Q]),([A7,P J M Q,A2,I6,E0,P D F K,A6],[a0,a1,a8,a4,a3,a7,a5,a6,a2,g6,o3,lB,mL,wK,a I A,a E S,d0,rE,hF,aT,oE,cL,cG,a L B,b T G,b Q G,a D J,a I G,nA,e1,c T F,b D T,a E L,e J Q,e J S,qK,e J R,b E K,d F B,b Q J,b K B,d I A,d O L]),
([A2,D2],[a1,a8,a4,a3,b0,a7,a5,a6,a2,g6,o3,e J F,e J I,e K A,x8,f9,gT,d0,a A Q,a Q Q,zL,rE,j7,a F K,a L B,b A E,b O M,a L A,b D T,rB,b R J,b L R,e K B,m6,m9,b O R,b O S,a D D,d D R,a B O,b M E,b A I,hJ,j2,jJ,l3]),([D9,A7,G6],[a3,a7,a5,a2,uG,b M E,rE,qS]),
([D2],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g6,e J F,e J I,e K D,oA,x8,d0,zL,a T Q,a T R,m9,e K E,iK,b B O,u7,yG,fT,o0,tS,zT,wE,yF]),([S0,A7],[a0,a1,a9,a3,a7,a5,a6,a2,g6,o3,f3,oA,bR,l0,d0,a A R,b Q O,b Q Q,e1,b T G,b G O,j4,e B B,b I Q,b T I,mR,sK,wE,sM,b T M,b J S,yF,a E Q,d Q B,b F B,zL,n8,zT,zS,b T K,yE,d J T,d K D,b J B,b B L,b O G,d Q E,d T T,b T O]),
([A7],[a1,a9,a3,a7,a5,a6,a2,g6,o3,f3,y6,d0,gG,b Q O,b M E,e K E,b E L,qS,e I M,rE,j4,d J S,b I L,b J L,c K M]),([F8],[a1,a4,a3,a5,a6,a2,e K I,lQ,q6,sK,b D G,b J S,d J T])
]
private def rsC8 : List (List Lit × List Cid) := [
([O7,D5,D9],[a1,a9,a4,a3,a5,a6,a2,g6,o3,f3,e K I,c1,qJ,l0,d0,j4,gG,q6,e J G,b Q R,t2,b A S,d K O,j6,c L G,b D Q,n9,c M I]),([D5,D9],[a0,a1,a9,a4,a3,a7,a5,a6,a2,g6,o3,f3,e K I,g1,b F Q,oA,qJ,x8,f9,l0,d0,gG,a B I,m6,q6,i3,c J T,gE,j7,b Q R,b Q S,a A Q,b O O,b O S,b Q A,jJ,c L T,b O E,eA,bK,j2,bB,zM,gD,l6,b F F,hB,l3,e E T,hD,b J L,b K I,uI,n7,t2,e I Q,j6,b B I,a J O,c M I,d A K,c L G,b A S]),
([D9],[a1,a4,a3,a7,a5,a6,a2,o3,f3,e K I,y9,b M E,x8,l0,d0,a B I,m6,b G K,uG,m9,b Q R,b O S,a G T,rE,e5,j2,d K I,hJ,c J J,b F J,jJ,a F F,l3,cD,b A I]),([],[a0,a1,a8,a4,a3,a7,a5,a6,a2,g6,o3,f3,e K I,c1,hQ,b F Q,x8,f9,l0,d0,a B I,m6,q6,m9,j7,b Q Q,b Q R,b Q S,b Q T,c L O,a A Q,b O O,b O R,b O S,b Q A,b Q B,eM,b D G,b D B,bK,d J J,sM,d K L,d M S,d D Q,iM,a Q Q,zL,d J L,z5,b I D,b J L,b E B,xI,x9,e B B,b R A,b R S,jA,b A J,b A M,o2,d L Q,xE,b1,d G L,sB,c L G,jJ,gD,c M E,c M I,wO,b B G,b K L,mM,u9,c9])
]
private def rupStepsC : StepTree := .node (.node (.node (.leaf rsC0) (.leaf rsC1)) (.node (.leaf rsC2) (.leaf rsC3))) (.node (.node (.leaf rsC4) (.leaf rsC5)) (.node (.leaf rsC6) (.node (.leaf rsC7) (.leaf rsC8))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_C : checkProof initClausesC origSpecsC rupStepsC = true := rfl
private def initClausesD : List (List Lit) := [[P I J K],[P J K L],[N G I J],[N K L M],[P D E F],[P O Q R],[N F G J],[N K M O],[N F G I],[N F I L],[J9]]
private def spD0 : List OrigSpec := [
.m1F A B D E,.m1T A B D E,.m2F A B D E,.m3F A B D E,.m3F A B D F,.m3T A B D F,.m2F A B D G,.m3F A B D G,.m3T A B D G,.m3T A B D I,.m1F A B D J,.m1T A B D K,.m1F A B E F,.m3F A B E F,.m1T A B E G,.m3F A B E J,.m1F A B E K,.m2F A B E K,.m3F A B E K,.m1T A B F G,.m3F A B F K,.m2T A B G I,.m3F A B I K,.m3F A B J K,.m2T A D E F,.m3T A D E F,.m3T A D E I,.m1F A D E J,.m2F A D E K,.m3F A D E K,.m3F A D E Q,.m1T A D F G
]
private def spD1 : List OrigSpec := [
.m3T A D F G,.m3T A D G I,.m2T A D G M,.m3T A D G M,.m1T A E F G,.m2F A E F J,.m2T A E F J,.m3F A E F J,.m3F A E F K,.m3F A E F Q,.m3F A E G Q,.m3F A E J K,.m2F A E J Q,.m3F A E J Q,.m3F A E K Q,.m1T A F G M,.m3T A F I M,.m3F A F J K,.m3F A F J L,.m3T A F J M,.m1F A G I J,.m3T A G J L,.m2F A J L Q,.m3F A K L M,.m3F A K L O,.m1F A K L Q,.m3F A K L Q,.m3F A K O Q,.m1F B D E F,.m1T B D E F,.m2T B D E F,.m3T B D E F
]
private def spD2 : List OrigSpec := [
.m1F B D E G,.m3F B D E G,.m1F B D E I,.m2F B D E J,.m2F B D E K,.m3F B D E K,.m3F B D E L,.m1F B D E O,.m2F B D E Q,.m3F B D E Q,.m1T B D F G,.m2T B D F G,.m3F B D F G,.m3T B D F G,.m1T B D F I,.m3T B D F I,.m1F B D F J,.m2F B D F J,.m3F B D F J,.m3T B D F J,.m1T B D F L,.m3T B D F O,.m1F B D G I,.m3F B D G I,.m3T B D G I,.m3F B D G J,.m3T B D G J,.m3F B D G K,.m1T B D G L,.m1F B D I J,.m2F B D I K,.m2F B D J K
]
private def spD3 : List OrigSpec := [
.m3F B D J K,.m2T B D J L,.m3T B D J L,.m3T B D L M,.m3T B E F G,.m1T B E F I,.m2T B E F I,.m3T B E F I,.m3F B E F J,.m3T B E F J,.m1F B E F K,.m2F B E F K,.m3F B E F K,.m1T B E F O,.m3T B E F O,.m2T B E G I,.m3F B E G J,.m1F B E J K,.m2F B E J K,.m3F B E J K,.m3F B E J Q,.m1T B E K L,.m1F B E K O,.m3T B E K Q,.m3F B E K R,.m1F B E O Q,.m3F B E O Q,.m1F B F J K,.m3F B F J K,.m1T B F J L,.m2T B F J L,.m3F B F J L
]
private def spD4 : List OrigSpec := [
.m3T B F J L,.m2F B F K L,.m1T B F K M,.m3F B F O Q,.m3T B G I L,.m1T B G J L,.m3T B G J L,.m3T B G J M,.m2T B J K L,.m2T B J K M,.m3F B K L M,.m3F B K L O,.m3F B K L Q,.m3F B K M O,.m3F B K O Q,.m1T D E F G,.m2T D E F G,.m3T D E F G,.m1T D E F I,.m2T D E F I,.m3T D E F I,.m1T D E F J,.m2F D E F J,.m2T D E F J,.m3T D E F J,.m1T D E F K,.m3T D E F K,.m1T D E F L,.m3T D E F L,.m1T D E F M,.m1T D E F O,.m2T D E F O
]
private def spD5 : List OrigSpec := [
.m1T D E F Q,.m3T D E F Q,.m2T D E G I,.m2T D E G J,.m1F D E I J,.m3F D E I K,.m1F D E I M,.m1T D E I Q,.m1F D E J K,.m2F D E J K,.m3F D E J K,.m1T D E J L,.m2F D E J L,.m2T D E J L,.m3F D E J L,.m3T D E J L,.m1T D E J Q,.m3T D E J Q,.m1T D E K L,.m1T D E K Q,.m2T D E K Q,.m3F D E K Q,.m3T D E K Q,.m1F D E O Q,.m3F D E O Q,.m3F D E Q R,.m2F D F G I,.m3F D F G I,.m1T D F G J,.m2F D F G J,.m3F D F G J,.m2F D F G K
]
private def spD6 : List OrigSpec := [
.m2T D F G M,.m1F D F I J,.m2F D F I L,.m3F D F I L,.m2F D F J K,.m3F D F J K,.m1T D F J L,.m2F D F J L,.m2T D F J L,.m3T D F J L,.m1T D F J M,.m3T D F J M,.m2T D F J O,.m3T D F J O,.m2F D F J Q,.m3T D F J Q,.m2T D F M O,.m3F D G I J,.m2F D G I K,.m3T D G I K,.m2F D G I L,.m2T D G I L,.m3F D G I L,.m3T D G I L,.m1T D G I M,.m2F D G I M,.m2T D G I M,.m3F D G I M,.m3T D G I M,.m2T D G I O,.m3T D G I O,.m2F D G J K
]
private def spD7 : List OrigSpec := [
.m3F D G J K,.m1T D G J L,.m2T D G J L,.m3T D G J L,.m1T D G J M,.m3F D G J M,.m3T D G J M,.m3T D G J O,.m3T D G K L,.m3T D G K M,.m1T D G L M,.m2T D G L M,.m3T D G L M,.m3T D I K L,.m1T D I L M,.m3T D I L M,.m1T D I L O,.m2T D I L O,.m3T D I L O,.m3T D I L Q,.m1T D I M O,.m3T D I M O,.m3T D I M Q,.m3T D I M R,.m2T D J L M,.m2T D J L O,.m3F D J L O,.m2F D J M O,.m3F D J M O,.m3F D K L M,.m3F D K L O,.m3F D K L Q
]
private def spD8 : List OrigSpec := [
.m3F D K M O,.m3F D K O Q,.m3T D O Q R,.m1F E F G I,.m2F E F G I,.m3F E F G I,.m1T E F G J,.m2F E F G J,.m3F E F G J,.m1T E F G K,.m3F E F G K,.m2F E F G L,.m3F E F G L,.m1F E F G M,.m1F E F I J,.m2F E F I K,.m2F E F I L,.m3F E F I L,.m1F E F J K,.m1T E F J K,.m2F E F J K,.m3F E F J K,.m1F E F J L,.m2F E F J L,.m3F E F J L,.m2F E F J M,.m3F E F J M,.m1T E F J O,.m2F E F J O,.m3F E F J O,.m1F E F J Q,.m2F E F J Q
]
private def spD9 : List OrigSpec := [
.m3F E F J Q,.m1T E F K L,.m1F E F K O,.m3F E F K O,.m1F E F K Q,.m2F E F K Q,.m3F E F K Q,.m1T E F K R,.m3F E F K S,.m3F E F L O,.m1F E F L Q,.m2F E F L Q,.m3F E F L Q,.m3F E F M Q,.m1F E F O Q,.m2F E F O Q,.m3F E F O Q,.m3F E F O S,.m3F E F O T,.m2F E F Q R,.m3F E F Q R,.m2F E F Q S,.m2F E F S T,.m3F E G I J,.m3F E G I L,.m1F E G I M,.m1F E G J K,.m2F E G J K,.m3F E G J K,.m2T E G J M,.m3T E G J M,.m2T E I J K
]
private def spD10 : List OrigSpec := [
.m2F E I M Q,.m3F E I M Q,.m3F E I M R,.m3T E I M R,.m2F E I Q R,.m1T E J K L,.m2T E J K L,.m3T E J K L,.m1F E J K M,.m2T E J K M,.m3F E J K M,.m2F E J K Q,.m3F E J K Q,.m2F E J K R,.m3F E J K R,.m3F E J L M,.m3T E J L M,.m1F E J L Q,.m3F E J L Q,.m2F E J M Q,.m3F E J M Q,.m3T E J M Q,.m2F E J O Q,.m1F E K L M,.m2F E K L M,.m3F E K L M,.m3F E K L O,.m1F E K L Q,.m3F E K L Q,.m2F E K L T,.m3F E K L T,.m3F E K M O
]
private def spD11 : List OrigSpec := [
.m3F E K M Q,.m2F E K M R,.m3F E K M R,.m3F E K M S,.m2F E K O Q,.m3F E K O Q,.m2F E K O R,.m3F E K O R,.m1F E K Q R,.m2F E K Q R,.m3F E K Q R,.m2F E K Q S,.m3F E K Q S,.m3F E K Q T,.m2F E K R S,.m3F E K R S,.m2F E K S T,.m3F E K S T,.m3T E L M O,.m2F E M Q R,.m2T E M R S,.m3T E M R S,.m2F E Q R S,.m3F E Q R S,.m1F F G I L,.m3F F G I L,.m1F F G I M,.m3F F G I M,.m1F F G I O,.m1F F G J K,.m1F F G J L,.m2F F G J L
]
private def spD12 : List OrigSpec := [
.m1F F G J M,.m2F F G J M,.m1F F G J Q,.m3F F G L M,.m2T F I J K,.m1F F I J M,.m1F F I J O,.m1F F I J Q,.m1F F I J R,.m1F F I L M,.m2F F I L M,.m3F F I L M,.m1F F I L O,.m2F F I L O,.m3F F I L O,.m2T F I M O,.m2F F I O R,.m2F F I Q R,.m1F F J K L,.m2T F J K L,.m2F F J K M,.m3F F J K M,.m2F F J K O,.m3F F J K O,.m1F F J K Q,.m2F F J K Q,.m3F F J K Q,.m2F F J K R,.m1F F J L M,.m2F F J L M,.m2T F J L M,.m3F F J L M
]
private def spD13 : List OrigSpec := [
.m3T F J L M,.m1T F J L O,.m2T F J L O,.m2F F J L Q,.m3F F J L Q,.m1F F J M O,.m2F F J M O,.m2T F J M O,.m3F F J M O,.m3T F J M Q,.m2F F J O Q,.m2F F J O R,.m1F F J Q R,.m2F F J Q R,.m2T F J Q R,.m2F F J R S,.m2F F K L O,.m1F F K M O,.m2F F K M O,.m3F F K M O,.m2F F K M Q,.m1F F K O Q,.m3F F K O Q,.m1F F K O R,.m2F F K O R,.m2T F K O R,.m3F F K O R,.m3T F K O R,.m1F F K Q R,.m2F F K Q R,.m3F F K Q R,.m2F F K Q S
]
private def spD14 : List OrigSpec := [
.m3F F K R S,.m3F F L M O,.m2F F L O R,.m2T F L O R,.m3T F L O R,.m2T F L Q R,.m3T F L Q R,.m1F F M O Q,.m2T F M O R,.m3T F M O R,.m2F F M Q R,.m2T F O Q R,.m3T F O Q R,.m2F F R S T,.m3F F R S T,.m1F G I J K,.m2T G I J K,.m1F G I J L,.m1F G I J O,.m1T G I K L,.m3T G I K L,.m1F G I L M,.m1T G I L M,.m2T G I L M,.m3F G I L M,.m3T G I L M,.m1F G I L O,.m1T G I L O,.m2T G I L O,.m3F G I L O,.m3T G I L O,.m1T G I L Q
]
private def spD15 : List OrigSpec := [
.m3T G I L Q,.m2T G I L S,.m1T G I M O,.m2T G I M O,.m3T G I M O,.m3T G I O R,.m3T G I R S,.m1T G J K L,.m2T G J K L,.m3T G J K L,.m2T G J K M,.m3T G J K M,.m3F G J K O,.m2F G J K Q,.m3F G J K Q,.m3F G J L M,.m3F G K L M,.m1F G L M O,.m1T G L M O,.m3F G L M O,.m1T G L M Q,.m3T G L M Q,.m3F G L O S,.m1T G M O Q,.m3T G M O R,.m3T G O Q R,.m2T I J K L,.m3T I J K L,.m1T I J K M,.m3T I J K M,.m1T I J K O,.m3T I J K O
]
private def spD16 : List OrigSpec := [
.m1T I J K Q,.m3T I J K Q,.m1T I J K R,.m2T I J K R,.m3T I J K R,.m1T I J L M,.m2F I J L M,.m2T I J L M,.m3T I J L M,.m1T I J L O,.m2T I J L O,.m3T I J L O,.m1T I J L Q,.m1T I J M O,.m2T I J M O,.m2T I J M Q,.m2F I K L M,.m1T I K L O,.m1T I K L Q,.m2F I K L Q,.m1T I K L R,.m1T I K M O,.m2F I K M O,.m3F I K M O,.m2F I K M Q,.m3F I K O Q,.m1T I K O R,.m3F I K O R,.m1F I L M O,.m1T I L M O,.m2F I L M O,.m2T I L M O
]
private def spD17 : List OrigSpec := [
.m3F I L M O,.m3T I L M O,.m1T I L M Q,.m2T I L M Q,.m3T I L M Q,.m1T I L M R,.m2F I L M R,.m2T I L M R,.m3F I L M R,.m3T I L M R,.m2T I L M S,.m3T I L M S,.m2T I L O Q,.m1T I L O R,.m2T I L O R,.m3T I L O R,.m1T I L Q R,.m3T I L Q R,.m1T I L R S,.m2T I L R S,.m3T I L R S,.m1F I M O Q,.m1T I M O Q,.m3T I M O Q,.m1T I M O R,.m2F I M O R,.m2T I M O R,.m3T I M O R,.m2T I M Q R,.m3T I M Q R,.m2T I M R S,.m3T I M R S
]
private def spD18 : List OrigSpec := [
.m1T I O Q R,.m2T I O Q R,.m3T I O Q R,.m1T J K L M,.m1T J K L O,.m1T J K L Q,.m2F J K M O,.m3F J K M O,.m1T J K M Q,.m2F J K M Q,.m2F J K O Q,.m3F J K O Q,.m3F J K Q R,.m3F J K Q S,.m3F J K R S,.m3F J K R T,.m1F J L M O,.m3F J L M O,.m2T J L M Q,.m3F J L M Q,.m3T J L M Q,.m1F J L O Q,.m2F J L O Q,.m3F J L O Q,.m2F J L O R,.m3F J L O R,.m1F J L Q R,.m1F J L Q S,.m2F J M O Q,.m1F J M O R,.m1F J M Q R,.m2F J M Q R
]
private def spD19 : List OrigSpec := [
.m3F J M Q R,.m1F J M Q S,.m2F J M Q S,.m3F J M Q S,.m2F J M R S,.m2F J O Q S,.m3F J O Q S,.m2F K L M R,.m2F K L O Q,.m2F K L Q R,.m2F K L R S,.m1F K M O Q,.m2F K M O Q,.m3F K M O Q,.m1F K M O R,.m3F K M O R,.m3F K M O S,.m1F K M Q R,.m2F K M Q R,.m3F K M Q R,.m2F K M R S,.m3F K M R S,.m2F K M R T,.m2T K O Q R,.m3T K O Q R,.m2F K O Q S,.m3T K O Q S,.m2F K O R S,.m2T K O R S,.m3T K O R S,.m2F K Q R S,.m2T K Q R S
]
private def spD20 : List OrigSpec := [
.m3F K Q R S,.m2F K Q R T,.m2T K Q R T,.m3T K Q R T,.m2F K Q S T,.m2T K Q S T,.m2T K R S T,.m3T K R S T,.m1F L M O Q,.m1T L M O Q,.m2F L M O Q,.m2T L M O Q,.m3T L M O Q,.m1F L M O R,.m1T L M O R,.m2T L M O R,.m3T L M O R,.m2T L M O S,.m3T L M O S,.m1T L M Q R,.m2F L M Q R,.m2T L M Q R,.m3T L M Q R,.m1F L O Q R,.m1T L O Q R,.m2T L O Q R,.m3T L O Q R,.m1F L O Q S,.m2F L O Q S,.m2F L O R S,.m2T L O R S,.m3T L Q R T
]
private def spD21 : List OrigSpec := [
.m1F M O Q R,.m1T M O Q R,.m2T M O Q R,.m3T M O Q R,.m1F M O Q S,.m3T M O Q S,.m1F M O R S,.m2T M O R S,.m3T M O R S,.m2F M Q R S,.m2T M Q R S,.m3F M Q R S,.m2T M Q S T,.m1T O Q R S,.m2F O Q R S,.m2T O Q R S,.m3T O Q R S,.m3T O Q R T,.m2T O Q S T,.m2T O R S T,.m3T O R S T,.m1F Q R S T,.m2F Q R S T,.m2T Q R S T,.m3F Q R S T,.m3T Q R S T,.k5 A B D E F,.k5 A B D F G,.k5 A B D F I,.k5 A B D F O,.k5 A B D G I,.k5 A B D G L
]
private def spD22 : List OrigSpec := [
.k5 A B D G M,.k5 A B D G O,.k5 A B D I L,.k5 A B D I M,.k5 A B D I O,.k5 A B D J L,.k5 A B D J O,.k5 A B D K L,.k5 A B D K Q,.k5 A B D L M,.k5 A B D L O,.k5 A B E F G,.k5 A B E F I,.k5 A B E F J,.k5 A B E F M,.k5 A B E G I,.k5 A B E G J,.k5 A B E G L,.k5 A B E G M,.k5 A B E J L,.k5 A B E J M,.k5 A B E K L,.k5 A B E K M,.k5 A B F G M,.k5 A B F G O,.k5 A B F I M,.k5 A B G I L,.k5 A B G I M,.k5 A B G I O,.k5 A B G J L,.k5 A B G L M,.k5 A B G L O
]
private def spD23 : List OrigSpec := [
.k5 A B G M O,.k5 A B I L M,.k5 A B I L O,.k5 A D E F G,.k5 A D E F I,.k5 A D E F J,.k5 A D E F M,.k5 A D E F Q,.k5 A D E K M,.k5 A D E K Q,.k5 A D F G M,.k5 A D F G O,.k5 A D F J L,.k5 A D G I L,.k5 A D G I M,.k5 A D G I O,.k5 A D G I R,.k5 A D G L M,.k5 A D G L O,.k5 A D G M R,.k5 A D I L M,.k5 A D I L O,.k5 A D I M O,.k5 A D I M R,.k5 A D I O R,.k5 A D J K L,.k5 A D J L O,.k5 A D J O R,.k5 A E F G L,.k5 A E F G M,.k5 A E F I M,.k5 A E F K L
]
private def spD24 : List OrigSpec := [
.k5 A E F K M,.k5 A E F K O,.k5 A E G I L,.k5 A E G L O,.k5 A E K L Q,.k5 A F G M O,.k5 A F I O R,.k5 A F J L M,.k5 A F J L O,.k5 A F M O R,.k5 A G I K L,.k5 A G I L M,.k5 A G I L O,.k5 A G I M O,.k5 A G I O R,.k5 A G I R S,.k5 A G J L M,.k5 A G J M O,.k5 A G L M O,.k5 A I J K L,.k5 A I J K Q,.k5 B D E F G,.k5 B D E F I,.k5 B D E F J,.k5 B D E F K,.k5 B D E F L,.k5 B D E F M,.k5 B D E K L,.k5 B D E K M,.k5 B D E K O,.k5 B D E K Q,.k5 B D E L M
]
private def spD25 : List OrigSpec := [
.k5 B D F G M,.k5 B D F G O,.k5 B D F I M,.k5 B D F I O,.k5 B D F J L,.k5 B D F J M,.k5 B D F J O,.k5 B D F K L,.k5 B D F K M,.k5 B D F L M,.k5 B D F M O,.k5 B D F Q R,.k5 B D G I K,.k5 B D G I L,.k5 B D G I M,.k5 B D G I O,.k5 B D G I Q,.k5 B D G I R,.k5 B D G I S,.k5 B D G I T,.k5 B D G J K,.k5 B D G J L,.k5 B D G J M,.k5 B D G J O,.k5 B D G J Q,.k5 B D G K L,.k5 B D G L M,.k5 B D G L O,.k5 B D G M O,.k5 B D I K L,.k5 B D I L M,.k5 B D I L O
]
private def spD26 : List OrigSpec := [
.k5 B D I L R,.k5 B D I M O,.k5 B D I M Q,.k5 B D I M R,.k5 B D I O R,.k5 B D I Q S,.k5 B D I R S,.k5 B D J K L,.k5 B D J K M,.k5 B D J L M,.k5 B D J L O,.k5 B D J L R,.k5 B D J M O,.k5 B D J M R,.k5 B D J O R,.k5 B D L M O,.k5 B D L M R,.k5 B D L O R,.k5 B D M O R,.k5 B E F G M,.k5 B E F G O,.k5 B E F I M,.k5 B E F I O,.k5 B E F I R,.k5 B E F J L,.k5 B E F K L,.k5 B E F K M,.k5 B E F K Q,.k5 B E F L M,.k5 B E F M O,.k5 B E G I L,.k5 B E G I O
]
private def spD27 : List OrigSpec := [
.k5 B E G J L,.k5 B E G J M,.k5 B E G L O,.k5 B E I L M,.k5 B E I L O,.k5 B E I M O,.k5 B E J L M,.k5 B E J Q R,.k5 B E O Q R,.k5 B F G M O,.k5 B F I M O,.k5 B F I O R,.k5 B F J L M,.k5 B F J L O,.k5 B F L M O,.k5 B F L O R,.k5 B G I L M,.k5 B G I L O,.k5 B G I L R,.k5 B G I M O,.k5 B G I M S,.k5 B G I R S,.k5 B G J K L,.k5 B G J L M,.k5 B G J M O,.k5 B G L M O,.k5 B G L O R,.k5 B G M O R,.k5 B I J K L,.k5 B I J K M,.k5 B I J K Q,.k5 B J L M O
]
private def spD28 : List OrigSpec := [
.k5 B K O Q R,.k5 D E F G L,.k5 D E F G M,.k5 D E F G O,.k5 D E F I M,.k5 D E F I O,.k5 D E F I R,.k5 D E F J L,.k5 D E F J M,.k5 D E F J O,.k5 D E F J Q,.k5 D E F J R,.k5 D E F J S,.k5 D E F K L,.k5 D E F K M,.k5 D E F K O,.k5 D E F K Q,.k5 D E F K R,.k5 D E F K S,.k5 D E F L M,.k5 D E F L O,.k5 D E F L Q,.k5 D E F L R,.k5 D E F M O,.k5 D E F M Q,.k5 D E F M R,.k5 D E F O R,.k5 D E F Q R,.k5 D E G I L,.k5 D E G I M,.k5 D E G I O,.k5 D E G I R
]
private def spD29 : List OrigSpec := [
.k5 D E G J L,.k5 D E G J M,.k5 D E G J O,.k5 D E G K L,.k5 D E G K M,.k5 D E G L M,.k5 D E G L O,.k5 D E G M O,.k5 D E G Q R,.k5 D E I L M,.k5 D E I L O,.k5 D E I M O,.k5 D E I M R,.k5 D E I O R,.k5 D E I R S,.k5 D E J K L,.k5 D E J K Q,.k5 D E J L M,.k5 D E J L O,.k5 D E J L R,.k5 D E J M O,.k5 D E J M Q,.k5 D E J M R,.k5 D E J O R,.k5 D E J Q R,.k5 D E K Q R,.k5 D E K Q S,.k5 D E K R S,.k5 D E L M O,.k5 D E L O R,.k5 D E L Q R,.k5 D E M O R
]
private def spD30 : List OrigSpec := [
.k5 D E O Q R,.k5 D F G M O,.k5 D F I M O,.k5 D F I M R,.k5 D F I O R,.k5 D F I Q S,.k5 D F I R S,.k5 D F J L M,.k5 D F J L O,.k5 D F J L Q,.k5 D F J L R,.k5 D F J M O,.k5 D F J M Q,.k5 D F J M R,.k5 D F J O R,.k5 D F J Q R,.k5 D F J Q S,.k5 D F L M O,.k5 D F L O R,.k5 D F L Q S,.k5 D F M O R,.k5 D F M Q S,.k5 D F O Q R,.k5 D F O R S,.k5 D G I K L,.k5 D G I K M,.k5 D G I L M,.k5 D G I L O,.k5 D G I L R,.k5 D G I L S,.k5 D G I L T,.k5 D G I M O
]
private def spD31 : List OrigSpec := [
.k5 D G I M R,.k5 D G I O Q,.k5 D G I O R,.k5 D G I O S,.k5 D G I Q R,.k5 D G I Q S,.k5 D G I R S,.k5 D G J K L,.k5 D G J K Q,.k5 D G J L M,.k5 D G J L O,.k5 D G J L Q,.k5 D G J L R,.k5 D G J M O,.k5 D G J M R,.k5 D G J O R,.k5 D G J Q R,.k5 D G L M O,.k5 D G L M R,.k5 D G L O R,.k5 D G L Q R,.k5 D G L Q S,.k5 D G M O R,.k5 D G M O S,.k5 D G M Q S,.k5 D G M R S,.k5 D G O Q R,.k5 D G O R S,.k5 D I J K L,.k5 D I J K M,.k5 D I J K O,.k5 D I J K Q
]
private def spD32 : List OrigSpec := [
.k5 D I J K S,.k5 D I K R S,.k5 D I L M O,.k5 D I L M Q,.k5 D I L M R,.k5 D I L O R,.k5 D I L O S,.k5 D I L O T,.k5 D I L Q R,.k5 D I L R S,.k5 D I M O R,.k5 D I M Q R,.k5 D I M Q S,.k5 D I M R S,.k5 D I O Q R,.k5 D I Q R S,.k5 D J L M O,.k5 D J L M R,.k5 D J L O R,.k5 D J L R S,.k5 D K M Q R,.k5 D L M O R,.k5 D L M O S,.k5 D L M Q R,.k5 D L M R S,.k5 D L O Q R,.k5 D L O S T,.k5 D M O Q R,.k5 D O R S T,.k5 E G I M O,.k5 E I J K L,.k5 E I J K Q
]
private def spD33 : List OrigSpec := [
.k5 E I L O R,.k5 E Q R S T,.k5 F G O S T,.k5 F I J K L,.k5 F I J K Q,.k5 F I M Q R,.k5 F J L M O,.k5 F J L M R,.k5 F J L M T,.k5 F J L O R,.k5 F J O Q R,.k5 F K O Q R,.k5 F K Q R S,.k5 F L M O R,.k5 F L O Q R,.k5 F M O Q R,.k5 F M Q R S,.k5 F O Q R T,.k5 F O R S T,.k5 F Q R S T,.k5 G I K R S,.k5 G I L M O,.k5 G I L M Q,.k5 G I L M R,.k5 G I L M S,.k5 G I L M T,.k5 G I L O R,.k5 G I L O S,.k5 G I L O T,.k5 G I L Q R,.k5 G I L Q S,.k5 G I L Q T
]
private def spD34 : List OrigSpec := [
.k5 G I L R S,.k5 G I M O R,.k5 G I M O S,.k5 G I M O T,.k5 G I M Q R,.k5 G I M Q S,.k5 G I M R S,.k5 G I M R T,.k5 G I M S T,.k5 G I O Q R,.k5 G I O R S,.k5 G I O R T,.k5 G I O S T,.k5 G I Q R S,.k5 G I Q S T,.k5 G I R S T,.k5 G J K L O,.k5 G J K L Q,.k5 G J K L R,.k5 G J K M Q,.k5 G J K M R,.k5 G J K O S,.k5 G J K Q R,.k5 G J K Q T,.k5 G J K R S,.k5 G J L M O,.k5 G J L M Q,.k5 G J L M R,.k5 G J L M S,.k5 G J L O R,.k5 G J L O S,.k5 G J L Q R
]
private def spD35 : List OrigSpec := [
.k5 G J L Q S,.k5 G J L R S,.k5 G J M O R,.k5 G J M O S,.k5 G J M Q S,.k5 G J M R S,.k5 G J O Q R,.k5 G J O Q S,.k5 G J O S T,.k5 G K M R S,.k5 G L M O R,.k5 G L M O T,.k5 G L M Q R,.k5 G L M Q S,.k5 G L M R S,.k5 G L M S T,.k5 G L O Q R,.k5 G L O R S,.k5 G L O S T,.k5 G L Q R S,.k5 G M O Q R,.k5 G M O R S,.k5 G M O S T,.k5 G M Q R S,.k5 G M R S T,.k5 G O Q R S,.k5 G O Q R T,.k5 G O R S T,.k5 I J K L O,.k5 I J K L Q,.k5 I J K L R,.k5 I J K L S
]
private def spD36 : List OrigSpec := [
.k5 I J K L T,.k5 I J K M Q,.k5 I J K M R,.k5 I J K M S,.k5 I J K M T,.k5 I J K O Q,.k5 I J K O R,.k5 I J K O S,.k5 I J K O T,.k5 I J K Q R,.k5 I J K Q S,.k5 I J K Q T,.k5 I J K R S,.k5 I J K R T,.k5 I J K S T,.k5 I J L M O,.k5 I J L M Q,.k5 I J L M R,.k5 I J L M S,.k5 I J L M T,.k5 I J L O Q,.k5 I J L O R,.k5 I J L O S,.k5 I J L Q R,.k5 I J L Q S,.k5 I J L R S,.k5 I J M O R,.k5 I J M O S,.k5 I J M O T,.k5 I J M Q R,.k5 I J M Q S,.k5 I J M R S
]
private def spD37 : List OrigSpec := [
.k5 I J O Q R,.k5 I J O Q S,.k5 I J O R S,.k5 I J Q R S,.k5 I J Q R T,.k5 I J Q S T,.k5 I J R S T,.k5 I K M Q R,.k5 I K O Q R,.k5 I K O R S,.k5 I K Q R S,.k5 I K Q R T,.k5 I K Q S T,.k5 I K R S T,.k5 I L M O Q,.k5 I L M O R,.k5 I L M O S,.k5 I L M O T,.k5 I L M Q R,.k5 I L M Q S,.k5 I L M Q T,.k5 I L M R S,.k5 I L M R T,.k5 I L O Q R,.k5 I L O R S,.k5 I L O R T,.k5 I L O S T,.k5 I L Q R S,.k5 I L Q R T,.k5 I L Q S T,.k5 I L R S T,.k5 I M O Q R
]
private def spD38 : List OrigSpec := [
.k5 I M O Q S,.k5 I M O Q T,.k5 I M O R S,.k5 I M O R T,.k5 I M O S T,.k5 I M Q R S,.k5 I M Q R T,.k5 I M Q S T,.k5 I M R S T,.k5 I O Q R S,.k5 I O Q R T,.k5 I O Q S T,.k5 I O R S T,.k5 I Q R S T,.k5 J K O R S,.k5 J K Q R S,.k5 J L M Q S,.k5 J M R S T,.k5 J O Q R S,.k5 J O Q R T,.k5 J O R S T,.k5 J Q R S T,.k5 K O Q R S,.k5 K O Q R T,.k5 K O R S T,.k5 K Q R S T,.k5 L M O Q R,.k5 L M O Q S,.k5 L M O R S,.k5 L M O R T,.k5 L M O S T,.k5 L M Q R S
]
private def spD39 : List OrigSpec := [
.k5 L M Q R T,.k5 L M Q S T,.k5 L M R S T,.k5 L O Q R S,.k5 L O Q R T,.k5 L O Q S T,.k5 L O R S T,.k5 L Q R S T,.k5 M O Q R S,.k5 M O Q R T,.k5 M O Q S T,.k5 M O R S T,.k5 M Q R S T,.k5 O Q R S T,.k6 A B D E G Q,.k6 A B D E I J,.k6 A B D E J K,.k6 A B D E J Q,.k6 A B D E K Q,.k6 A B D E K R,.k6 A B D E K S,.k6 A B D E K T,.k6 A B D E L Q,.k6 A B D E L T,.k6 A B D E M Q,.k6 A B D E M R,.k6 A B D E M S,.k6 A B D E O Q,.k6 A B D E Q R,.k6 A B D E Q S,.k6 A B D E Q T,.k6 A B D E R S
]
private def spD40 : List OrigSpec := [
.k6 A B D E R T,.k6 A B D E S T,.k6 A B D F G I,.k6 A B D F I J,.k6 A B D F J K,.k6 A B D F K Q,.k6 A B D F O Q,.k6 A B D F R S,.k6 A B D G I J,.k6 A B D G J K,.k6 A B D G J L,.k6 A B D I L O,.k6 A B D J K Q,.k6 A B D J K S,.k6 A B D J K T,.k6 A B D J L Q,.k6 A B D J O Q,.k6 A B E F G J,.k6 A B E F J K,.k6 A B E F J M,.k6 A B E F K O,.k6 A B E F K Q,.k6 A B E F K R,.k6 A B E F K S,.k6 A B E F K T,.k6 A B E F M Q,.k6 A B E F M T,.k6 A B E F O Q,.k6 A B E F Q R,.k6 A B E F Q S,.k6 A B E F Q T,.k6 A B E F R S
]
private def spD41 : List OrigSpec := [
.k6 A B E F R T,.k6 A B E F S T,.k6 A B E J K M,.k6 A B E J K Q,.k6 A B E J K R,.k6 A B E J K S,.k6 A B E J K T,.k6 A B E J O Q,.k6 A B E J Q S,.k6 A B E K M O,.k6 A B E K Q R,.k6 A B E K Q S,.k6 A B E K R S,.k6 A B E K R T,.k6 A B E K S T,.k6 A B E O Q S,.k6 A B E O Q T,.k6 A B E O R S,.k6 A B E Q R S,.k6 A B E Q R T,.k6 A B E Q S T,.k6 A B E R S T,.k6 A B F G I J,.k6 A B F J K Q,.k6 A B F J K S,.k6 A B F J K T,.k6 A B F M O Q,.k6 A B F O R S,.k6 A B F Q R S,.k6 A B F Q R T,.k6 A B F Q S T,.k6 A B F R S T
]
private def spD42 : List OrigSpec := [
.k6 A B J M O Q,.k6 A B J M Q R,.k6 A B J O R S,.k6 A B K L M O,.k6 A B K L M Q,.k6 A B K L M R,.k6 A B K L O Q,.k6 A B K L O R,.k6 A B K M O Q,.k6 A B K M O R,.k6 A B K O R S,.k6 A B K Q R S,.k6 A B K Q S T,.k6 A B K R S T,.k6 A B O R S T,.k6 A B Q R S T,.k6 A D E G J K,.k6 A D E J K S,.k6 A D E J K T,.k6 A D E J O Q,.k6 A D E J Q R,.k6 A D E K M O,.k6 A D E K Q R,.k6 A D E K Q S,.k6 A D E K Q T,.k6 A D E K R S,.k6 A D E K R T,.k6 A D E K S T,.k6 A D E O Q S,.k6 A D E O Q T,.k6 A D E O R S,.k6 A D E Q R S
]
private def spD43 : List OrigSpec := [
.k6 A D E Q R T,.k6 A D E Q S T,.k6 A D E R S T,.k6 A D F J K Q,.k6 A D F J K R,.k6 A D F J K S,.k6 A D F K Q R,.k6 A D F L O Q,.k6 A D F M O Q,.k6 A D G J K O,.k6 A D G J K Q,.k6 A D G J K S,.k6 A D G J M Q,.k6 A D G L M O,.k6 A D K M O Q,.k6 A D Q R S T,.k6 A E F G I J,.k6 A E F I L O,.k6 A E F J K M,.k6 A E F J K O,.k6 A E F J K Q,.k6 A E F J K R,.k6 A E F J K S,.k6 A E F J K T,.k6 A E F J L O,.k6 A E F J M R,.k6 A E F J O Q,.k6 A E F J Q R,.k6 A E F K M O,.k6 A E F K M Q,.k6 A E F K O Q,.k6 A E F K Q R
]
private def spD44 : List OrigSpec := [
.k6 A E F K Q S,.k6 A E F K Q T,.k6 A E F K R S,.k6 A E F K S T,.k6 A E F L M Q,.k6 A E F L M R,.k6 A E F L O Q,.k6 A E F M O Q,.k6 A E F M R S,.k6 A E F O Q S,.k6 A E F O Q T,.k6 A E F O R S,.k6 A E F Q R S,.k6 A E F Q R T,.k6 A E F Q S T,.k6 A E F R S T,.k6 A E J K O Q,.k6 A E J K Q T,.k6 A E J L M Q,.k6 A E J L M R,.k6 A E J M O Q,.k6 A E J O Q S,.k6 A E J O R S,.k6 A E K L M O,.k6 A E K L M Q,.k6 A E K L M R,.k6 A E K L O Q,.k6 A E K M O Q,.k6 A E K M O S,.k6 A E K M Q S,.k6 A E K O R S,.k6 A E K Q R S
]
private def spD45 : List OrigSpec := [
.k6 A E K Q S T,.k6 A E K R S T,.k6 A E Q R S T,.k6 A F G I M Q,.k6 A F J K M O,.k6 A F J K Q R,.k6 A F J K Q S,.k6 A F J K S T,.k6 A F J L M O,.k6 A F J L M Q,.k6 A F J L O Q,.k6 A F J M O Q,.k6 A F J O R S,.k6 A F K L M O,.k6 A F K L M Q,.k6 A F K L M R,.k6 A F K L O Q,.k6 A F K L O R,.k6 A F K M O Q,.k6 A F K Q R S,.k6 A F K Q S T,.k6 A F K R S T,.k6 A F L M O Q,.k6 A F L M R S,.k6 A F L O R S,.k6 A F Q R S T,.k6 A G J K M O,.k6 A G J K R S,.k6 A G J K R T,.k6 A K L M O Q,.k6 A K L M O R,.k6 A K L M R S
]
private def spD46 : List OrigSpec := [
.k6 A K L O R S,.k6 A K L Q S T,.k6 A K M O R S,.k6 A K M Q R S,.k6 A K M Q S T,.k6 A K M R S T,.k6 A K O R S T,.k6 A K Q R S T,.k6 A M Q R S T,.k6 B D E G I J,.k6 B D E G J K,.k6 B D E J K Q,.k6 B D E J K S,.k6 B D E J K T,.k6 B D E J M O,.k6 B D E J O Q,.k6 B D E K L M,.k6 B D E K M O,.k6 B D E K O Q,.k6 B D E K Q R,.k6 B D E K Q S,.k6 B D E K R S,.k6 B D E K R T,.k6 B D E K S T,.k6 B D E Q R S,.k6 B D E R S T,.k6 B D F G I J,.k6 B D F G O R,.k6 B D F I L M,.k6 B D F J K M,.k6 B D F J K O,.k6 B D F J K Q
]
private def spD47 : List OrigSpec := [
.k6 B D F J K R,.k6 B D F J K S,.k6 B D F J K T,.k6 B D F J L M,.k6 B D F J L Q,.k6 B D F J M R,.k6 B D F J O Q,.k6 B D F J Q R,.k6 B D F K O Q,.k6 B D F K Q R,.k6 B D F K Q T,.k6 B D F K R S,.k6 B D F K S T,.k6 B D F L O Q,.k6 B D F M O Q,.k6 B D F Q R S,.k6 B D G I J O,.k6 B D G J K M,.k6 B D G J K Q,.k6 B D G J K R,.k6 B D G J K T,.k6 B D G J O Q,.k6 B D J K Q S,.k6 B D J K S T,.k6 B D J L O Q,.k6 B D J M O Q,.k6 B D J M Q R,.k6 B D J Q R S,.k6 B D K L M Q,.k6 B D K L Q R,.k6 B D K M O Q,.k6 B D K O R S
]
private def spD48 : List OrigSpec := [
.k6 B D K Q R S,.k6 B D K Q S T,.k6 B D L O R S,.k6 B E F G I J,.k6 B E F I L M,.k6 B E F I L O,.k6 B E F J K M,.k6 B E F J K O,.k6 B E F J K Q,.k6 B E F J K R,.k6 B E F J K S,.k6 B E F J K T,.k6 B E F J L M,.k6 B E F J M Q,.k6 B E F J O Q,.k6 B E F J Q R,.k6 B E F J Q S,.k6 B E F J R S,.k6 B E F K M O,.k6 B E F K M Q,.k6 B E F K O Q,.k6 B E F K O R,.k6 B E F K Q R,.k6 B E F K Q S,.k6 B E F K Q T,.k6 B E F K R S,.k6 B E F K S T,.k6 B E F L M Q,.k6 B E F L O Q,.k6 B E F L R S,.k6 B E F M O Q,.k6 B E F M Q R
]
private def spD49 : List OrigSpec := [
.k6 B E F M R S,.k6 B E F O Q S,.k6 B E F O Q T,.k6 B E F O R S,.k6 B E F Q R S,.k6 B E F Q R T,.k6 B E F Q S T,.k6 B E F R S T,.k6 B E J K M O,.k6 B E J K O Q,.k6 B E J K Q R,.k6 B E J K Q S,.k6 B E J K R S,.k6 B E J K S T,.k6 B E J L M O,.k6 B E J L M Q,.k6 B E J L M R,.k6 B E J L O Q,.k6 B E J L Q R,.k6 B E J L Q S,.k6 B E J L R S,.k6 B E J M O Q,.k6 B E J M Q R,.k6 B E J M Q S,.k6 B E J M R S,.k6 B E J O Q S,.k6 B E J O Q T,.k6 B E J O R S,.k6 B E J Q S T,.k6 B E K L M O,.k6 B E K L M Q,.k6 B E K L M R
]
private def spD50 : List OrigSpec := [
.k6 B E K L O Q,.k6 B E K L Q R,.k6 B E K M O Q,.k6 B E K M O R,.k6 B E K O R S,.k6 B E K Q R S,.k6 B E K Q S T,.k6 B E K R S T,.k6 B E O R S T,.k6 B E Q R S T,.k6 B F G I J O,.k6 B F J K Q S,.k6 B F J K S T,.k6 B F J L M O,.k6 B F J L M Q,.k6 B F J L O Q,.k6 B F J M O Q,.k6 B F K L M O,.k6 B F K L M R,.k6 B F K L O Q,.k6 B F K L O R,.k6 B F K M O Q,.k6 B F K M R S,.k6 B F K O R S,.k6 B F K Q R S,.k6 B F K Q S T,.k6 B F K R S T,.k6 B F O R S T,.k6 B F Q R S T,.k6 B G J M Q S,.k6 B J L M R S,.k6 B K L M O Q
]
private def spD51 : List OrigSpec := [
.k6 B K L M O R,.k6 B K L O R S,.k6 B K L Q R S,.k6 B K M O R S,.k6 B K M Q R S,.k6 B K M Q S T,.k6 B K M R S T,.k6 B K Q R S T,.k6 D E J K O Q,.k6 D E J K Q S,.k6 D E J K S T,.k6 D E J L M R,.k6 D E K L M O,.k6 D E K L O Q,.k6 D E K L O R,.k6 D E K M O Q,.k6 D E K M O R,.k6 D E K O R S,.k6 D E K Q R S,.k6 D E K Q S T,.k6 D E K R S T,.k6 D E O R S T,.k6 D E Q R S T,.k6 D F G I J O,.k6 D F G J K R,.k6 D F G J K T,.k6 D F I L O Q,.k6 D F J K M O,.k6 D F J K O Q,.k6 D F J K Q R,.k6 D F J K Q S,.k6 D F J K Q T
]
private def spD52 : List OrigSpec := [
.k6 D F J K S T,.k6 D F J L M Q,.k6 D F J L Q R,.k6 D F K M O R,.k6 D F K Q R S,.k6 D F K Q S T,.k6 D G I L O R,.k6 D G J K M O,.k6 D G J K R T,.k6 D G J K S T,.k6 D G J L M Q,.k6 D I L O R S,.k6 D J K M O Q,.k6 D J K M O R,.k6 D J K O Q S,.k6 D J K O R S,.k6 D J K Q R S,.k6 D J K Q S T,.k6 D K L M O R,.k6 D K L O R S,.k6 D K M O R S,.k6 D K M Q S T,.k6 D K O R S T,.k6 D K Q R S T,.k6 E F G I J M,.k6 E F G I J O,.k6 E F G I L M,.k6 E F G I L O,.k6 E F G I L Q,.k6 E F G I L R,.k6 E F G I M O,.k6 E F G I M Q
]
private def spD53 : List OrigSpec := [
.k6 E F G I M R,.k6 E F G I O Q,.k6 E F G I O R,.k6 E F G J K Q,.k6 E F G J K R,.k6 E F G J K S,.k6 E F G J K T,.k6 E F G J L M,.k6 E F G J L Q,.k6 E F G L M O,.k6 E F G L M Q,.k6 E F G L M R,.k6 E F G L O Q,.k6 E F G L Q R,.k6 E F G M O Q,.k6 E F I K M O,.k6 E F I K O Q,.k6 E F I L M O,.k6 E F I L M Q,.k6 E F I L M R,.k6 E F I L O Q,.k6 E F I L Q R,.k6 E F I L Q S,.k6 E F I M O Q,.k6 E F I M Q R,.k6 E F J K M O,.k6 E F J K O Q,.k6 E F J K O R,.k6 E F J K O S,.k6 E F J K O T,.k6 E F J K Q R,.k6 E F J K Q S
]
private def spD54 : List OrigSpec := [
.k6 E F J K Q T,.k6 E F J K R S,.k6 E F J K R T,.k6 E F J K S T,.k6 E F J L M O,.k6 E F J L M Q,.k6 E F J L M R,.k6 E F J L O Q,.k6 E F J L Q R,.k6 E F J L Q S,.k6 E F J L R S,.k6 E F J M O Q,.k6 E F J M Q R,.k6 E F J M Q S,.k6 E F J M R S,.k6 E F J O Q S,.k6 E F J O Q T,.k6 E F J O R S,.k6 E F J Q R S,.k6 E F J Q R T,.k6 E F J Q S T,.k6 E F J R S T,.k6 E F K L M O,.k6 E F K L M Q,.k6 E F K L O Q,.k6 E F K M O Q,.k6 E F K M O R,.k6 E F K M R S,.k6 E F K O R S,.k6 E F K Q R S,.k6 E F K Q S T,.k6 E F K R S T
]
private def spD55 : List OrigSpec := [
.k6 E F L M O Q,.k6 E F L M O R,.k6 E F L M Q R,.k6 E F L M Q S,.k6 E F L O R S,.k6 E F L Q S T,.k6 E F L R S T,.k6 E F M O Q S,.k6 E F M Q S T,.k6 E F O Q S T,.k6 E F O R S T,.k6 E F Q R S T,.k6 E G I K M O,.k6 E G I L M O,.k6 E G I L O Q,.k6 E G I M O Q,.k6 E G J K M O,.k6 E G J K O Q,.k6 E G J K Q S,.k6 E G J K Q T,.k6 E G J K R S,.k6 E G J L M Q,.k6 E G J M O Q,.k6 E G K L O Q,.k6 E G K M O Q,.k6 E G L M O R,.k6 E G L M Q R,.k6 E I M Q R S,.k6 E J K M O Q,.k6 E J K M O R,.k6 E J K O Q T,.k6 E J K O R S
]
private def spD56 : List OrigSpec := [
.k6 E J K Q R S,.k6 E J K Q R T,.k6 E J K Q S T,.k6 E J L M O Q,.k6 E J L M O R,.k6 E J L M Q R,.k6 E J L M Q S,.k6 E J L M Q T,.k6 E J L O Q S,.k6 E J L O R S,.k6 E J L Q R S,.k6 E J L Q R T,.k6 E J L Q S T,.k6 E J M O Q S,.k6 E J M O R S,.k6 E J O Q S T,.k6 E J O R S T,.k6 E J Q R S T,.k6 E K L M O Q,.k6 E K L M O R,.k6 E K L M Q R,.k6 E K L O Q S,.k6 E K L O R S,.k6 E K L Q R S,.k6 E K L R S T,.k6 E K M O R S,.k6 E K M Q R S,.k6 E K M Q S T,.k6 E K M R S T,.k6 E K O R S T,.k6 E K Q R S T,.k6 E L M Q S T
]
private def spD57 : List OrigSpec := [
.k6 E M Q R S T,.k6 F G I J M O,.k6 F G I J M Q,.k6 F G I J O Q,.k6 F G I K M O,.k6 F G I K O Q,.k6 F G I K O R,.k6 F G I K Q R,.k6 F G I K R S,.k6 F G I L M O,.k6 F G I L M Q,.k6 F G I L M R,.k6 F G I L O Q,.k6 F G I L O R,.k6 F G I L R S,.k6 F G I M O Q,.k6 F G I M O S,.k6 F G I M Q R,.k6 F G I M Q S,.k6 F G I M R S,.k6 F G I O R S,.k6 F G I Q R S,.k6 F G I R S T,.k6 F G J K M O,.k6 F G J K O Q,.k6 F G J K Q R,.k6 F G J K Q S,.k6 F G J K Q T,.k6 F G J K R S,.k6 F G J K R T,.k6 F G J L M O,.k6 F G J L M Q
]
private def spD58 : List OrigSpec := [
.k6 F G J L M R,.k6 F G J L O Q,.k6 F G J M O Q,.k6 F G J M Q R,.k6 F G J M R S,.k6 F G J O Q S,.k6 F G J O Q T,.k6 F G J Q R S,.k6 F G K L M O,.k6 F G K L M Q,.k6 F G K L M R,.k6 F G K L O Q,.k6 F G K M O Q,.k6 F G K O R S,.k6 F G K Q S T,.k6 F G L M O Q,.k6 F G L M Q R,.k6 F G L O R S,.k6 F G M O R S,.k6 F G Q R S T,.k6 F I K M O Q,.k6 F I K O Q S,.k6 F I L M O Q,.k6 F I L M O R,.k6 F I L M O S,.k6 F I L M R S,.k6 F I L O Q S,.k6 F I L O R S,.k6 F I M O R S,.k6 F I M Q R S,.k6 F I O Q S T,.k6 F J K M O Q
]
private def spD59 : List OrigSpec := [
.k6 F J K M O R,.k6 F J K Q R S,.k6 F J K Q S T,.k6 F J K R S T,.k6 F J L M O Q,.k6 F J L M O R,.k6 F J L M Q R,.k6 F J L M Q S,.k6 F J L M R S,.k6 F J L O Q T,.k6 F J L O R S,.k6 F J L Q R S,.k6 F J M O Q T,.k6 F J M O R S,.k6 F J M Q R S,.k6 F J M Q S T,.k6 F J O Q S T,.k6 F J O R S T,.k6 F J Q R S T,.k6 F K L M O Q,.k6 F K L M O R,.k6 F K L M Q R,.k6 F K L M R S,.k6 F K L O Q S,.k6 F K L O R S,.k6 F K L Q R S,.k6 F K L Q S T,.k6 F K L R S T,.k6 F K M O Q S,.k6 F K M O R S,.k6 F K M Q R S,.k6 F K M Q S T
]
private def spD60 : List OrigSpec := [
.k6 F K M R S T,.k6 F K O R S T,.k6 F K Q R S T,.k6 F M O R S T,.k6 F M Q R S T,.k6 G J K Q S T,.k6 G K L M O Q,.k6 J K Q R S T,.k6 J L M Q S T,.k6 J M O R S T,.k6 K L M O R S,.k6 K L M O S T,.k6 K L M Q R S,.k6 K L M Q S T,.k6 K L M R S T,.k6 K L O Q S T,.k6 K L O R S T,.k6 K L Q R S T,.k6 K M O Q S T,.k6 K M O R S T,.k6 K M Q R S T,.k6 L M O R S T,.k6 L M Q R S T,.j44 A F D E B D,.j44 A G B F B D,.j44 A G E F B D,.j44 A I B D F G,.j44 A I B E D G,.j44 A I D E F G,.j44 A I E F B D,.j44 A I E F B G,.j44 A I E F D G
]
private def spD61 : List OrigSpec := [
.j44 A J B D G I,.j44 A J B E D G,.j44 A J B E D I,.j44 A J B E G I,.j44 A J B F D G,.j44 A J B F D I,.j44 A J B F G I,.j44 A J D E B G,.j44 A J D E G I,.j44 A J D F B G,.j44 A J D F G I,.j44 A J E F B D,.j44 A J E F B I,.j44 A J E F D G,.j44 A J E F D I,.j44 A J E F G I,.j44 A J E G B D,.j35 A J B D G I,.j35 A J B F G I,.j35 A J E B D G,.j35 A J E B D I,.j35 A J E B G I,.j35 A J E D G I,.j35 A J E F G I,.j35 A J F B D G,.j35 A J F B D I,.j35 A J F E G I,.j44 A K B D G J,.j44 A K B E F J,.j44 A K B F E G,.j44 A K B F E J,.j44 A K D E F J
]
private def spD62 : List OrigSpec := [
.j44 A K D E G I,.j44 A K E F B D,.j35 A K B B E J,.j35 A K B D E J,.j35 A K B D F J,.j35 A K B D G I,.j35 A K B D G J,.j35 A K B E F J,.j35 A K B F G I,.j35 A K E B D E,.j35 A K E B D F,.j35 A K E B D G,.j35 A K E B D I,.j35 A K E B D J,.j35 A K E B E J,.j35 A K E B F J,.j35 A K E B G I,.j35 A K E D F J,.j35 A K E D G J,.j35 A K E E F J,.j35 A K E F G I,.j35 A K F B D E,.j35 A K F B D G,.j35 A K F B E G,.j35 A K F B E I,.j35 A K F B E J,.j35 A K F D G J,.j35 A K F E G J,.j44 A L B E D G,.j44 A L B F D G,.j44 A L B K D G,.j44 A L B K E F
]
private def spD63 : List OrigSpec := [
.j44 A L B K F I,.j44 A L B K G I,.j44 A L D F B G,.j44 A L E F B D,.j44 A L E F D G,.j44 A L E G B D,.j44 A L E G D I,.j44 A L E J B D,.j44 A L E J D G,.j44 A L E K B D,.j44 A L E K B F,.j44 A L E K D I,.j44 A L E K F I,.j44 A L E K F J,.j44 A L E K G J,.j44 A L F J B D,.j44 A L F J D G,.j44 A L F J G I,.j35 A L K B D E,.j35 A L K B D F,.j35 A L K B D G,.j35 A L K B D I,.j35 A L K B D J,.j35 A L K B E F,.j35 A L K B E G,.j35 A L K B E J,.j35 A L K B F I,.j35 A L K D E I,.j35 A L K D E J,.j35 A L K D F I,.j35 A L K D F J,.j35 A L K D G J
]
private def spD64 : List OrigSpec := [
.j35 A L K E F I,.j35 A L K E F J,.j35 A L K F G I,.j44 A M B E D G,.j44 A M B F D G,.j44 A M D F B G,.j44 A M E F B D,.j44 A M E F D G,.j44 A M E G B D,.j44 A M E G D I,.j44 A M E K B D,.j44 A M E K D F,.j44 A M E K D I,.j44 A M E K G I,.j44 A M F J B D,.j44 A M F J D G,.j44 A M J L G I,.j35 A M K B D E,.j35 A M K B D I,.j35 A M K B E F,.j35 A M K B E J,.j35 A M K D F J,.j35 A M K D J L,.j35 A M K E F J,.j35 A M K E F L,.j35 A M K E J L,.j35 A M K F J L,.j44 A O B E G I,.j35 A O B D G J,.j35 A O K B D E,.j35 A O K D G I,.j35 A O K G I L
]
private def spD65 : List OrigSpec := [
.j35 A O K G I M,.j44 A Q B D D E,.j35 A Q B E F K,.j35 A Q B E F O,.j35 A Q D B E O,.j35 A Q E B D E,.j35 A Q E B D F,.j35 A Q E B E O,.j35 A Q E B F K,.j35 A Q E B G J,.j35 A Q E D F K,.j35 A Q E D F O,.j35 A Q E D J K,.j35 A Q E F J K,.j35 A Q E G J K,.j35 A Q E K L M,.j35 A Q F B E K,.j35 A Q F B J L,.j35 A Q F E G K,.j35 A Q F E J K,.j35 A Q K B D E,.j35 A Q K B D F,.j35 A Q K B D J,.j35 A Q K B E F,.j35 A Q K B E J,.j35 A Q K B E O,.j35 A Q K D E J,.j35 A Q K D J M,.j35 A Q K E F J,.j35 A Q K E F L,.j35 A Q K E J O,.j35 A Q K F J L
]
private def spD66 : List OrigSpec := [
.j35 A Q K J L O,.j35 A Q M B E O,.j35 A Q M E J K,.j44 B I D E F G,.j44 B I D F F G,.j44 B I E F D G,.j44 B J D E G I,.j44 B J D F G I,.j44 B J E F D G,.j44 B J E F D I,.j44 B J E F G I,.j44 B J E G D I,.j35 B J D F G I,.j35 B J E D G I,.j35 B J E F G I,.j35 B J F D G I,.j35 B J F E G I,.j44 B K D E F J,.j44 B K D E G I,.j44 B K D F F J,.j44 B K E F D G,.j44 B K E F D J,.j35 B K D D E J,.j35 B K D D F J,.j35 B K D D G J,.j35 B K E D F J,.j35 B K E D G J,.j35 B K E E F J,.j35 B K E F G I,.j35 B K F D G J,.j35 B K F E G J,.j35 B K J E F J
]
private def spD67 : List OrigSpec := [
.j44 B L D F G I,.j44 B L D J G I,.j44 B L E F D G,.j44 B L E F D I,.j44 B L E G D I,.j44 B L E J D G,.j44 B L E J D I,.j44 B L E J G I,.j44 B L E K D G,.j44 B L E K D I,.j44 B L E K D J,.j44 B L E K F I,.j44 B L E K F J,.j44 B L F J D G,.j44 B L F J D I,.j44 B L F K D I,.j35 B L J D F I,.j35 B L K D E I,.j35 B L K D E J,.j35 B L K D F I,.j35 B L K D F J,.j35 B L K D G I,.j35 B L K E F I,.j35 B L K E F J,.j44 B M D J G I,.j44 B M D J G L,.j44 B M D K I L,.j44 B M E F D G,.j44 B M E F D I,.j44 B M E G D I,.j44 B M E J D I,.j44 B M E J D L
]
private def spD68 : List OrigSpec := [
.j44 B M E J G L,.j44 B M E K D I,.j44 B M E K D J,.j44 B M E K G L,.j44 B M E K I L,.j44 B M E K K L,.j44 B M F J D G,.j44 B M F J D I,.j44 B M F K D I,.j35 B M F E J L,.j35 B M J E I L,.j35 B M K D E J,.j35 B M K D F J,.j35 B M K D F L,.j35 B M K D G I,.j35 B M K D G L,.j35 B M K E F J,.j35 B M K E F L,.j35 B M K E I L,.j35 B M K E J L,.j35 B M K F I L,.j35 B M K F J L,.j44 B O D J G L,.j44 B O D K I L,.j44 B O E F D I,.j44 B O E J D I,.j44 B O E J D L,.j44 B O E K D I,.j35 B O E D G J,.j35 B O E D I J,.j35 B O E D I K,.j35 B O E F J K
]
private def spD69 : List OrigSpec := [
.j35 B O E K L M,.j35 B O F D I L,.j35 B O F E J L,.j35 B O J E I L,.j35 B O K D F M,.j35 B O K D G I,.j35 B O K D G L,.j35 B O K E F L,.j35 B O K E I L,.j44 B Q E J D F,.j44 B Q E K K M,.j44 B Q F L G M,.j35 B Q E D F J,.j35 B Q E D F K,.j35 B Q E D G O,.j35 B Q E D I J,.j35 B Q E D J K,.j35 B Q E D J M,.j35 B Q E D J O,.j35 B Q E F J K,.j35 B Q E F L M,.j35 B Q E F L O,.j35 B Q E F M O,.j35 B Q E K L O,.j35 B Q E K M O,.j35 B Q F D G J,.j35 B Q F D J L,.j35 B Q F E G K,.j35 B Q F E J K,.j35 B Q F E J L,.j35 B Q F E L O,.j35 B Q F E M O
]
private def spD70 : List OrigSpec := [
.j35 B Q F G L M,.j35 B Q F K L O,.j35 B Q F K M O,.j35 B Q K D E J,.j35 B Q K D E L,.j35 B Q K D F J,.j35 B Q K D F L,.j35 B Q K D F M,.j35 B Q K D F O,.j35 B Q K D I O,.j35 B Q K D J L,.j35 B Q K E F J,.j35 B Q K E F L,.j35 B Q K E F M,.j35 B Q K E F O,.j35 B Q K E J L,.j35 B Q K E J M,.j35 B Q K E J O,.j35 B Q K E L M,.j35 B Q K E L O,.j35 B Q K E M O,.j35 B Q K F I L,.j35 B Q K F L M,.j35 B Q K F L O,.j35 B Q K F M O,.j35 B Q K J L O,.j44 B R F K E F,.j44 B R O Q F O,.j35 B R E D I M,.j35 B R E D J K,.j35 B R E D J M,.j35 B R E F K Q
]
private def spD71 : List OrigSpec := [
.j35 B R E F L M,.j35 B R E G L M,.j35 B R F E L M,.j35 B R K D F L,.j35 B R K D F M,.j35 B R K D I Q,.j35 B R K E F L,.j35 B R K E F Q,.j35 B R K E J M,.j35 B R K E L M,.j35 B R O E J K,.j35 B R Q E F O,.j35 B R Q E J K,.j35 B R Q E J L,.j35 B R Q E J M,.j44 D I E F F G,.j44 D J E F E I,.j44 D J E F F G,.j44 D J E F G I,.j35 D J E F G I,.j35 D J G F G I,.j44 D K E F F J,.j44 D K E F G J,.j35 D K E F G I,.j44 D L E F F I,.j44 D L E F G I,.j44 D L E J G I,.j44 D L E K E J,.j44 D L E K F I,.j44 D L E K F J,.j44 D L E K G I,.j44 D L E K G J
]
private def spD72 : List OrigSpec := [
.j44 D L F J G I,.j44 D L F K G I,.j44 D L G I F G,.j44 D L J K F I,.j44 D L J K G I,.j35 D L K F G I,.j44 D M E F G I,.j44 D M E F G L,.j44 D M E F I L,.j44 D M E F J L,.j44 D M E J G I,.j44 D M E J G L,.j44 D M E J I L,.j44 D M E K F J,.j44 D M E K G I,.j44 D M E K G L,.j44 D M E K I L,.j44 D M E K J L,.j44 D M E L G I,.j44 D M F J G I,.j44 D M F J G L,.j44 D M F J I L,.j44 D M F K G I,.j44 D M F K G L,.j44 D M F K I L,.j44 D M F K J L,.j44 D M G J I L,.j44 D M G K I L,.j44 D M G K J L,.j44 D M J K G I,.j44 D M J K G L,.j44 D M J K I L
]
private def spD73 : List OrigSpec := [
.j44 D M J L G I,.j35 D M E F I L,.j35 D M E F J L,.j35 D M E G I L,.j35 D M J G I L,.j35 D M K F G I,.j35 D M K F I L,.j35 D M K F J L,.j35 D M K G I J,.j35 D M K G I L,.j44 D O E F G M,.j44 D O E F I J,.j44 D O E F I L,.j44 D O E F I M,.j44 D O E F J L,.j44 D O E F K L,.j44 D O E F K M,.j44 D O E F L M,.j44 D O E J G I,.j44 D O E J G L,.j44 D O E J I L,.j44 D O E K G I,.j44 D O E K I L,.j44 D O E K I M,.j44 D O E K J L,.j44 D O E K L M,.j44 D O E L G I,.j44 D O E M G I,.j44 D O F J G I,.j44 D O F J G L,.j44 D O F J G M,.j44 D O F J I L
]
private def spD74 : List OrigSpec := [
.j44 D O F J I M,.j44 D O F K G I,.j44 D O F K G L,.j44 D O F K G M,.j44 D O F K I L,.j44 D O F K I M,.j44 D O F L G I,.j44 D O G J I M,.j44 D O G K I M,.j44 D O I K G L,.j44 D O J K G M,.j44 D O J K I L,.j44 D O J K I M,.j44 D O J L G M,.j44 D O J M G I,.j35 D O E F I L,.j35 D O E F J K,.j35 D O E F J L,.j35 D O E G I J,.j35 D O E G I K,.j35 D O E G I M,.j35 D O E G K M,.j35 D O E G L M,.j35 D O E I L M,.j35 D O E J K M,.j35 D O E J L M,.j35 D O K F I L,.j35 D O K F I M,.j44 D Q E F G J,.j44 D Q E F G K,.j44 D Q E F G O,.j44 D Q E F I J
]
private def spD75 : List OrigSpec := [
.j44 D Q E F I L,.j44 D Q E F I M,.j44 D Q E F I O,.j44 D Q E F J K,.j44 D Q E F J L,.j44 D Q E F J M,.j44 D Q E F J O,.j44 D Q E F L M,.j44 D Q E F L O,.j44 D Q E F M O,.j44 D Q E I F O,.j44 D Q E J G L,.j44 D Q E K F L,.j44 D Q E K G L,.j44 D Q E K G M,.j44 D Q E K G O,.j44 D Q E K I L,.j44 D Q E K I M,.j44 D Q E K I O,.j44 D Q E K J L,.j44 D Q E K L M,.j44 D Q E K L O,.j44 D Q E K M O,.j44 D Q E L G M,.j44 D Q E L I M,.j44 D Q E L I O,.j44 D Q E L M O,.j44 D Q E M G I,.j44 D Q E M I L,.j44 D Q E M I O,.j44 D Q E M J O,.j44 D Q E M L O
]
private def spD76 : List OrigSpec := [
.j44 D Q F I G O,.j44 D Q F J G I,.j44 D Q F J G L,.j44 D Q F J G M,.j44 D Q F J G O,.j44 D Q F K I L,.j44 D Q F K I M,.j44 D Q F K I O,.j44 D Q F K J O,.j44 D Q F K L M,.j44 D Q F K L O,.j44 D Q F K M O,.j44 D Q F L G M,.j44 D Q F L G O,.j44 D Q F M G O,.j44 D Q G K I M,.j44 D Q I L G O,.j44 D Q I M G O,.j44 D Q J K I L,.j44 D Q J K I M,.j44 D Q J K I O,.j44 D Q J L F M,.j44 D Q J L G M,.j44 D Q J L G O,.j44 D Q J L I M,.j44 D Q J L I O,.j44 D Q J M G O,.j35 D Q E F I L,.j35 D Q E F J K,.j35 D Q E F J L,.j35 D Q E F J M,.j35 D Q E F J O
]
private def spD77 : List OrigSpec := [
.j35 D Q E F K O,.j35 D Q E F L M,.j35 D Q E F L O,.j35 D Q E F M O,.j35 D Q E G I J,.j35 D Q E G I L,.j35 D Q E G I M,.j35 D Q E G I O,.j35 D Q E G J K,.j35 D Q E G J L,.j35 D Q E G J M,.j35 D Q E G K O,.j35 D Q E G L M,.j35 D Q E I L M,.j35 D Q E I L O,.j35 D Q E I M O,.j35 D Q E J K O,.j35 D Q E J L M,.j35 D Q E J L O,.j35 D Q E J M O,.j35 D Q E K L O,.j35 D Q E K M O,.j35 D Q E L M O,.j35 D Q K F I L,.j35 D Q K G I L,.j35 D Q K L M O,.j44 D R E F G O,.j44 D R E F I L,.j44 D R E F I O,.j44 D R E F J L,.j44 D R E F L M,.j44 D R E K F O
]
private def spD78 : List OrigSpec := [
.j44 D R E K G O,.j44 D R E K I L,.j44 D R E K I M,.j44 D R E K I O,.j44 D R E K L M,.j44 D R E L F O,.j44 D R E L I M,.j44 D R E M F O,.j44 D R E M I L,.j44 D R E M I Q,.j44 D R E O J L,.j44 D R E Q F J,.j44 D R E Q F O,.j44 D R E Q G I,.j44 D R E Q G O,.j44 D R E Q I L,.j44 D R E Q I M,.j44 D R E Q I O,.j44 D R E Q J M,.j44 D R E Q L M,.j44 D R F J G M,.j44 D R F J G O,.j44 D R F J I O,.j44 D R F K I L,.j44 D R F K I M,.j44 D R F K L M,.j44 D R F L G O,.j44 D R F L I M,.j44 D R F M G O,.j44 D R F O G M,.j44 D R F O I K,.j44 D R F Q G O
]
private def spD79 : List OrigSpec := [
.j44 D R F Q I K,.j44 D R F Q I L,.j44 D R F Q I M,.j44 D R F Q J M,.j44 D R F Q L M,.j44 D R I K G O,.j44 D R J K G M,.j44 D R J K G O,.j44 D R J K I O,.j44 D R J L E M,.j44 D R J L G O,.j44 D R J L I M,.j44 D R J M G O,.j44 D R J O G M,.j35 D R E F I L,.j35 D R E F J K,.j35 D R E F J M,.j35 D R E F J Q,.j35 D R E F K Q,.j35 D R E F L M,.j35 D R E G I J,.j35 D R E G J K,.j35 D R E G L M,.j35 D R E I L M,.j35 D R E I M Q,.j35 D R E J K Q,.j35 D R E J L M,.j35 D R E J L Q,.j35 D R E J M Q,.j35 D R F J L M,.j35 D R Q F J K,.j35 D R Q F K O
]
private def spD80 : List OrigSpec := [
.j35 D R Q J L M,.j44 D S I Q G O,.j35 D S E F J K,.j35 D S E I L Q,.j35 D S E J K Q,.j35 D S E J K R,.j35 D S E J L R,.j35 D S E J M R,.j35 D S E J O Q,.j35 D S E J O R,.j35 D S E K O R,.j35 D S E K Q R,.j35 D S E L M Q,.j44 E L J K F G,.j44 E L J K F I,.j35 E L J F G I,.j35 E L K F G I,.j44 E M J L G I,.j35 E M F G I L,.j35 E M J F G L,.j35 E M K F G I,.j35 E M K F G L,.j35 E M K F I L,.j35 E M K F J L,.j35 E M K G I L,.j35 E M K G J L,.j44 E O J L F M,.j44 E O J M F I,.j35 E O F F J K,.j35 E O F G I K,.j35 E O F G I L,.j35 E O F G I M
]
private def spD81 : List OrigSpec := [
.j35 E O F G J K,.j35 E O F G J L,.j35 E O F G L M,.j35 E O F J K M,.j35 E O F J L M,.j35 E O J F I L,.j35 E O K F G I,.j35 E O K F G L,.j35 E O K F G M,.j35 E O K F I L,.j35 E O K F I M,.j35 E O K F J L,.j35 E O K F J M,.j35 E O K G I M,.j35 E O K J K M,.j35 E O K K L M,.j44 E Q J K K O,.j44 E Q J L F M,.j44 E Q J L F O,.j44 E Q J L G M,.j44 E Q J L I M,.j44 E Q J L I O,.j35 E Q F F J K,.j35 E Q F F J L,.j35 E Q F G I K,.j35 E Q F G I M,.j35 E Q F G I O,.j35 E Q F G J K,.j35 E Q F G J M,.j35 E Q F G J O,.j35 E Q F G L M,.j35 E Q F G L O
]
private def spD82 : List OrigSpec := [
.j35 E Q F G M O,.j35 E Q F J K M,.j35 E Q F J K O,.j35 E Q F J L M,.j35 E Q F J L O,.j35 E Q F J M O,.j35 E Q F K L M,.j35 E Q F K M O,.j35 E Q G K M O,.j35 E Q J F I L,.j35 E Q J F I M,.j35 E Q J F J K,.j35 E Q J I L M,.j35 E Q J I M O,.j35 E Q K F G I,.j35 E Q K F G L,.j35 E Q K F G M,.j35 E Q K F G O,.j35 E Q K F I L,.j35 E Q K F I M,.j35 E Q K F I O,.j35 E Q K F J K,.j35 E Q K F J L,.j35 E Q K F J M,.j35 E Q K F J O,.j35 E Q K F K O,.j35 E Q K F L M,.j35 E Q K F L O,.j35 E Q K F M O,.j35 E Q K G I J,.j35 E Q K G I L,.j35 E Q K G I M
]
private def spD83 : List OrigSpec := [
.j35 E Q K G I O,.j35 E Q K G J L,.j35 E Q K G J M,.j35 E Q K G L M,.j35 E Q K G L O,.j35 E Q K G M O,.j35 E Q K I L M,.j35 E Q K I L O,.j35 E Q K J L M,.j35 E Q K J L O,.j35 E Q K J M O,.j35 E Q K K M O,.j35 E Q K L M O,.j35 E Q M F J K,.j35 E Q O F J K,.j44 E R J L I M,.j44 E R J L I Q,.j44 E R J M G I,.j44 E R J O F I,.j44 E R J Q F I,.j44 E R J Q F O,.j44 E R K Q F O,.j44 E R L Q F O,.j44 E R M Q F O,.j44 E R O Q F O,.j44 E R O Q I K,.j35 E R F G J M,.j35 E R F G L M,.j35 E R F G M Q,.j35 E R F J K Q,.j35 E R F J L M,.j35 E R F K M O
]
private def spD84 : List OrigSpec := [
.j35 E R K F I L,.j35 E R K F I M,.j35 E R K F I O,.j35 E R K F I Q,.j35 E R K F J K,.j35 E R K F J L,.j35 E R K F J M,.j35 E R K F J Q,.j35 E R K F K Q,.j35 E R K F L M,.j35 E R K F L Q,.j35 E R K F M Q,.j35 E R K G I L,.j35 E R K G J M,.j35 E R K G M Q,.j35 E R K I L M,.j35 E R K I L Q,.j35 E R K I M Q,.j35 E R K J L Q,.j35 E R K J M O,.j35 E R K J M Q,.j35 E R K K M O,.j35 E R K L M O,.j35 E R O F J K,.j35 E R Q F G I,.j35 E R Q F G O,.j35 E R Q F I L,.j35 E R Q F J K,.j35 E R Q F J L,.j35 E R Q F J M,.j35 E R Q F J O,.j35 E R Q F K O
]
private def spD85 : List OrigSpec := [
.j35 E R Q F K Q,.j35 E R Q F L M,.j35 E R Q F M O,.j35 E R Q G I L,.j35 E R Q G I M,.j35 E R Q G J K,.j35 E R Q G J L,.j35 E R Q J K M,.j35 E R Q J K Q,.j35 E R Q J L M,.j35 E R Q J L O,.j35 E R Q J M O,.j35 E R Q K L M,.j35 E R Q K L O,.j35 E R Q K M O,.j35 E R Q L M O,.j44 E S Q R J L,.j35 E S F J K Q,.j35 E S F J M O,.j35 E S F J O R,.j35 E S K F J K,.j35 E S K F J R,.j35 E S K F L Q,.j35 E S K F L R,.j35 E S K F M R,.j35 E S K F O Q,.j35 E S K F O R,.j35 E S K F Q R,.j35 E S K I L Q,.j35 E S K J L R,.j35 E S K J M R,.j35 E S K J O Q
]
private def spD86 : List OrigSpec := [
.j35 E S K J O R,.j35 E S K J Q R,.j35 E S K L O R,.j35 E S K L Q R,.j35 E S K M O R,.j35 E S K M Q R,.j35 E S M K M O,.j35 E S Q F J K,.j35 E S Q F J R,.j35 E S Q F K O,.j35 E S Q F K Q,.j35 E S Q F K R,.j35 E S Q F Q R,.j35 E S Q J L O,.j35 E S Q J L R,.j35 E S Q J M R,.j35 E S Q K L R,.j35 E S Q K M O,.j35 E S Q K M R,.j35 E S Q K O R,.j35 E S Q K Q R,.j35 E S R F I O,.j35 E S R F J K,.j35 E S R F J Q,.j35 E S R F K Q,.j35 E S R F L M,.j35 E S R J L M,.j35 E S R K L M,.j35 E S R K L O,.j35 E S R K M O,.j35 E S R K M Q,.j44 E T Q R R S
]
private def spD87 : List OrigSpec := [
.j44 E T R S K O,.j35 E T K F J K,.j35 E T K F K S,.j35 E T K J M Q,.j35 E T K J Q R,.j35 E T K J Q S,.j35 E T K K Q R,.j35 E T K L Q S,.j35 E T K L R S,.j35 E T K M Q S,.j35 E T K M R S,.j35 E T K Q R S,.j35 E T Q F K O,.j35 E T Q K R S,.j35 E T Q L R S,.j35 E T Q M R S,.j35 E T Q O R S,.j35 E T R F K Q,.j35 E T R F R S,.j35 E T R K R S,.j35 E T S F K Q,.j35 E T S F O Q,.j35 E T S F Q R,.j35 E T S J K R,.j35 E T S K Q R,.j44 F M J L G I,.j35 F M J G I L,.j35 F M K G I J,.j35 F M K G I L,.j35 F M K G J L,.j35 F M L G I J,.j44 F O I M I L
]
private def spD88 : List OrigSpec := [
.j44 F O J L G I,.j44 F O J L G M,.j44 F O J L I M,.j44 F O J L L M,.j44 F O J M G I,.j44 F O J M G L,.j44 F O J M I L,.j44 F O L M G I,.j35 F O J G I L,.j35 F O J G I M,.j35 F O J G L M,.j35 F O J I L M,.j35 F O J J K M,.j35 F O K G I J,.j35 F O K G I L,.j35 F O K G I M,.j35 F O K G J L,.j35 F O K G J M,.j35 F O K G L M,.j35 F O K I L M,.j35 F O K J L M,.j35 F O K K L M,.j35 F O L G I M,.j44 F Q J L G M,.j44 F Q J L G O,.j44 F Q J L I M,.j44 F Q J L I O,.j44 F Q J M G I,.j44 F Q J M G O,.j44 F Q J M I L,.j44 F Q J M I O,.j44 F Q L M G O
]
private def spD89 : List OrigSpec := [
.j44 F Q L M I O,.j35 F Q J G I M,.j35 F Q J G I O,.j35 F Q J G L M,.j35 F Q J I L M,.j35 F Q J I L O,.j35 F Q J I M O,.j35 F Q J L M O,.j35 F Q K G I L,.j35 F Q K G I M,.j35 F Q K G I O,.j35 F Q K G J K,.j35 F Q K G J L,.j35 F Q K G J M,.j35 F Q K G J O,.j35 F Q K G L M,.j35 F Q K G L O,.j35 F Q K G M O,.j35 F Q K I L M,.j35 F Q K I L O,.j35 F Q K I M O,.j35 F Q K J L M,.j35 F Q K J L O,.j35 F Q K J M O,.j35 F Q K K M O,.j35 F Q K L M O,.j35 F Q M G J K,.j35 F Q M K M O,.j35 F Q O G I L,.j35 F Q O G J K,.j35 F Q O G J L,.j35 F Q O J L M
]
private def spD90 : List OrigSpec := [
.j44 F R J L G O,.j44 F R J L I M,.j44 F R J L I O,.j44 F R J M G I,.j44 F R J M G O,.j44 F R J M I L,.j44 F R J M I O,.j44 F R J O G M,.j44 F R J O I L,.j44 F R J O I M,.j44 F R J Q G I,.j44 F R J Q G M,.j44 F R J Q G O,.j44 F R J Q I L,.j44 F R J Q I M,.j44 F R J Q I O,.j44 F R K M I L,.j44 F R K O I L,.j44 F R K Q I L,.j44 F R K Q J K,.j44 F R K Q J L,.j44 F R K Q J O,.j44 F R L M G I,.j44 F R L M G O,.j44 F R L O G I,.j44 F R L O G M,.j44 F R L Q G I,.j44 F R L Q G O,.j44 F R M O G I,.j44 F R M O I L,.j44 F R M Q G O,.j44 F R O Q G I
]
private def spD91 : List OrigSpec := [
.j44 F R O Q I L,.j44 F R O Q I M,.j44 F R O Q I O,.j44 F R O Q I Q,.j44 F R O Q J L,.j44 F R O Q J M,.j44 F R O Q K L,.j44 F R O Q L M,.j35 F R J G I L,.j35 F R J G I O,.j35 F R J I L M,.j35 F R J L M Q,.j35 F R K G I M,.j35 F R K G I O,.j35 F R K G I Q,.j35 F R K G J M,.j35 F R K G L M,.j35 F R K G L Q,.j35 F R K G M Q,.j35 F R K I L O,.j35 F R K I L Q,.j35 F R K I M O,.j35 F R K I M Q,.j35 F R K J L M,.j35 F R K J L O,.j35 F R K J L Q,.j35 F R K J M O,.j35 F R K L M O,.j35 F R M K L O,.j35 F R O G I K,.j35 F R O G I L,.j35 F R O G J K
]
private def spD92 : List OrigSpec := [
.j35 F R O G J L,.j35 F R O G L M,.j35 F R O I K M,.j35 F R O J K M,.j35 F R O J L M,.j35 F R O K L M,.j35 F R Q G I J,.j35 F R Q G I K,.j35 F R Q G I L,.j35 F R Q G I M,.j35 F R Q G I O,.j35 F R Q G J K,.j35 F R Q G J L,.j35 F R Q G J M,.j35 F R Q G J O,.j35 F R Q G K L,.j35 F R Q G L M,.j35 F R Q G L O,.j35 F R Q I L M,.j35 F R Q I L O,.j35 F R Q I M O,.j35 F R Q J K O,.j35 F R Q J L M,.j35 F R Q J L O,.j35 F R Q J M O,.j35 F R Q K L M,.j35 F R Q K L O,.j35 F R Q K M O,.j35 F R Q L M O,.j44 F S J Q I O,.j44 F S K O O R,.j44 F S K Q I L
]
private def spD93 : List OrigSpec := [
.j44 F S L Q I O,.j44 F S L Q I R,.j44 F S L R I M,.j44 F S L R I O,.j44 F S L R I Q,.j44 F S M Q I O,.j44 F S M Q I R,.j44 F S M R I O,.j44 F S O Q I R,.j44 F S O Q Q R,.j44 F S O R G I,.j44 F S O R I L,.j44 F S O R K L,.j44 F S Q R G I,.j44 F S Q R I O,.j44 F S Q R J O,.j44 F S Q R K L,.j35 F S K J K Q,.j35 F S K J L R,.j35 F S K J O Q,.j35 F S K J O R,.j35 F S K L O R,.j35 F S K M O R,.j35 F S K M Q R,.j35 F S O K L R,.j35 F S Q I M R,.j35 F S Q J L R,.j35 F S Q J M R,.j35 F S Q K L O,.j35 F S Q K L R,.j35 F S Q K M O,.j35 F S Q K M R
]
private def spD94 : List OrigSpec := [
.j35 F S Q L M R,.j35 F S R J K Q,.j35 F S R J L O,.j35 F S R K L O,.j35 F S R K M O,.j35 F S R K M Q,.j44 F T K Q I L,.j44 F T Q R G I,.j44 F T R S K L,.j35 F T K I Q S,.j35 F T K J O Q,.j35 F T K L Q S,.j35 F T K M R S,.j35 F T K Q R S,.j35 F T M K Q S,.j35 F T O K M R,.j35 F T Q O R S,.j35 F T R I O S,.j35 F T S K L O,.j35 F T S K M R,.j35 F T S K O R,.j35 F T S K Q R,.j44 G M J K I L,.j44 G O I L I J,.j44 G O J K I L,.j44 G O J K I M,.j44 G O J K L M,.j44 G Q J K I L,.j44 G Q J K I M,.j44 G Q J K I O,.j44 G Q J K L O,.j44 G Q J K M O
]
private def spD95 : List OrigSpec := [
.j44 G R J K I M,.j44 G R J K I O,.j44 G R J K L Q,.j44 G R J Q I L,.j44 G R J Q I M,.j44 G R J Q L M,.j44 G R K O I M,.j44 G R L M I O,.j44 I O J K L M,.j44 I Q J K L M,.j44 I Q J K L O,.j44 I Q J K M O,.j35 I Q M K M O,.j35 I Q M L M O,.j44 I R J K L M,.j44 I R J K L O,.j44 I R J K L Q,.j44 I R J K M O,.j44 I R J K M Q,.j44 I R J M L O,.j44 I R J O L M,.j44 I R J Q L M,.j44 I R J Q L O,.j44 I R J Q M O,.j44 I R K Q L M,.j44 I R K Q L O,.j44 I R L Q M O,.j44 I S J K L M,.j44 I S J K L Q,.j44 I S J K M Q,.j44 I S J K M R,.j44 I S J K O Q
]
private def spD96 : List OrigSpec := [
.j44 I S J K O R,.j44 I S J K Q R,.j44 I S J Q M R,.j44 I S J R M Q,.j44 I S K Q L O,.j44 I S K Q M R,.j44 I S L O O R,.j44 I S L Q O R,.j44 I S O Q M R,.j44 I T J K L Q,.j44 I T J K Q S,.j44 I T J K R S,.j35 J Q K L M O,.j44 J R O Q L M,.j35 J R K L M O,.j35 J R K L M Q,.j35 J R Q L M O,.j35 J S K L M Q,.j35 J S K L O Q,.j35 J S K L O R,.j35 J S K L Q R,.j35 J S K M O Q,.j35 J S K M O R,.j35 J S K M Q R,.j35 J S Q L M R,.j35 J S R L M Q,.j35 J T K L M Q,.j35 J T K L O Q,.j35 J T K L Q R,.j35 J T K L Q S,.j35 J T K L R S,.j35 J T K M O Q
]
private def spD97 : List OrigSpec := [
.j35 J T K M Q R,.j35 J T K M Q S,.j35 J T K M R S,.j35 J T K O Q S,.j35 J T K O R S,.j35 J T K Q R S,.j44 K R O Q L M,.j44 K R O Q L O,.j44 K R O Q M O,.j35 K R Q L M O,.j44 K S O Q L R,.j44 K S O Q M O,.j44 K S O Q M R,.j44 K S O Q Q R,.j44 K S O R L M,.j44 K S O R M O,.j44 K S Q R L M,.j44 K S Q R L O,.j44 K S Q R M O,.j35 K S Q L M O,.j35 K S Q L M R,.j35 K S Q L O R,.j35 K S Q M O R,.j35 K S R L M O,.j35 K S R L M Q,.j35 K S R L O R,.j44 K T O Q M R,.j44 K T O Q R S,.j44 K T Q R L M,.j44 K T Q R M O,.j44 K T Q R M Q,.j44 K T Q R O S
]
private def spD98 : List OrigSpec := [
.j44 K T Q R R S,.j44 K T Q S L M,.j44 K T Q S M O,.j44 K T Q S M Q,.j44 K T Q S M R,.j44 K T Q S O R,.j44 K T R S L O,.j44 K T R S M O,.j35 K T O L R S,.j35 K T O M R S,.j35 K T Q L O R,.j35 K T Q L O S,.j35 K T Q L R S,.j35 K T Q M R S,.j35 K T Q O R S,.j35 K T R L M O,.j35 K T R L Q S,.j35 K T R M O S,.j35 K T R M Q S,.j35 K T R Q R S,.j35 K T S L M O,.j35 K T S L Q R,.j35 K T S M Q R,.j35 K T S O R S,.j35 K T S Q R S,.j44 L R O Q M O,.j44 L S M Q O R,.j44 L S O Q M R,.j44 L S Q R M O,.j44 L T M Q O R,.j44 L T M Q R S,.j44 L T O Q R S
]
private def spD99 : List OrigSpec := [
.j44 L T Q R O S,.j44 L T Q S M R,.j44 L T Q S O R,.j44 L T R S M O,.j44 M T O Q R S,.j44 M T Q R O S,.j44 M T Q R R S,.j44 M T Q S O R,.j44 O T Q R R S
]
private def origSpecsD : SpecTree := .node (.node (.node (.node (.node (.node (.leaf spD0) (.node (.leaf spD1) (.leaf spD2))) (.node (.leaf spD3) (.node (.leaf spD4) (.leaf spD5)))) (.node (.node (.leaf spD6) (.node (.leaf spD7) (.leaf spD8))) (.node (.leaf spD9) (.node (.leaf spD10) (.leaf spD11))))) (.node (.node (.node (.leaf spD12) (.node (.leaf spD13) (.leaf spD14))) (.node (.leaf spD15) (.node (.leaf spD16) (.leaf spD17)))) (.node (.node (.leaf spD18) (.node (.leaf spD19) (.leaf spD20))) (.node (.node (.leaf spD21) (.leaf spD22)) (.node (.leaf spD23) (.leaf spD24)))))) (.node (.node (.node (.node (.leaf spD25) (.node (.leaf spD26) (.leaf spD27))) (.node (.leaf spD28) (.node (.leaf spD29) (.leaf spD30)))) (.node (.node (.leaf spD31) (.node (.leaf spD32) (.leaf spD33))) (.node (.leaf spD34) (.node (.leaf spD35) (.leaf spD36))))) (.node (.node (.node (.leaf spD37) (.node (.leaf spD38) (.leaf spD39))) (.node (.leaf spD40) (.node (.leaf spD41) (.leaf spD42)))) (.node (.node (.leaf spD43) (.node (.leaf spD44) (.leaf spD45))) (.node (.node (.leaf spD46) (.leaf spD47)) (.node (.leaf spD48) (.leaf spD49))))))) (.node (.node (.node (.node (.node (.leaf spD50) (.node (.leaf spD51) (.leaf spD52))) (.node (.leaf spD53) (.node (.leaf spD54) (.leaf spD55)))) (.node (.node (.leaf spD56) (.node (.leaf spD57) (.leaf spD58))) (.node (.leaf spD59) (.node (.leaf spD60) (.leaf spD61))))) (.node (.node (.node (.leaf spD62) (.node (.leaf spD63) (.leaf spD64))) (.node (.leaf spD65) (.node (.leaf spD66) (.leaf spD67)))) (.node (.node (.leaf spD68) (.node (.leaf spD69) (.leaf spD70))) (.node (.node (.leaf spD71) (.leaf spD72)) (.node (.leaf spD73) (.leaf spD74)))))) (.node (.node (.node (.node (.leaf spD75) (.node (.leaf spD76) (.leaf spD77))) (.node (.leaf spD78) (.node (.leaf spD79) (.leaf spD80)))) (.node (.node (.leaf spD81) (.node (.leaf spD82) (.leaf spD83))) (.node (.leaf spD84) (.node (.leaf spD85) (.leaf spD86))))) (.node (.node (.node (.leaf spD87) (.node (.leaf spD88) (.leaf spD89))) (.node (.leaf spD90) (.node (.leaf spD91) (.leaf spD92)))) (.node (.node (.leaf spD93) (.node (.leaf spD94) (.leaf spD95))) (.node (.node (.leaf spD96) (.leaf spD97)) (.node (.leaf spD98) (.leaf spD99)))))))
private def rsD0 : List (List Lit × List Cid) := [
([W7,Q1,A5,A6,A0],[a0,a1,a4,a3,a7,a5,a6,a2,c1,d L G,h L R,h1,gM,h L M,e5,o8,c3,e E L,e J O,h7,c9,eA,n1,g Q I,qE,h D K,h I L,w9,mD,aQ,l E D,x2,i0,h6,l3,h B M,n D S,j E R,f G R]),([L7,P F J Q,A5,Q1],[a4,c J B,h J O,c J A,dO,aO]),
([B2,P E G I,B8,J1,N I L R,A0,D4],[a0,a1,a7,a2,y9,j0,g Q K,f2,n G E,n G F,sE,v8,g T K]),([Q1,A6,A5,A0],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,n J F,b1,h3,h L R,h L S,b K T,n J G,o8,nB,i0,c A L,w9,g K D,j E I,h I A,fA,g T F,w1,m I M,m I O,nD,d M M,n J I,g5,c4,m F M,lA,e3,g T K]),
([P O Q T,X1,E4,D7,W3,O0],[a0,a1,b0,iF,g D R,h3,u1,i G F,i6,hL]),([D0,W3,O0,A6,A0,E4,P G J O,S3],[a0,a1,a8,a4,b0,g T G,v9,c4,bJ,rM,wO,n7,hT,n J K,n F I,t0,m K M,g9,i D J,x1,f G L,f D I,i T G,y0]),
([N J O Q,E4,J5,A0,A6],[a0,a1,a8,a9,a4,a3,b0,a7,a5,z2,e M Q,b1,h3,y9,vQ,g5,c4,u1,h L S,c A L,w9,i3,j E I,l7,nB,c G B,j6,g T G,h D Q,h E A,jO,aE,w1,n E G,d M I,c I J,e M F,o8,m I T,m K O,b E M,n J L,bB,h E F,v8,n E J,n I T,f2,f I K,iF,g D R,g T O,j I E,g9,uI,x1,h O I,w5]),([E5,N D E O,E4,P O Q T,J5,A6,A0],[a0,a1,a8,a9,a4,a3,b0,a7,a5,n J M,b1,c1,v9,g5,n5,dO,d L G,c4,h L S,h G B,i3,h L O,bJ,h J Q,b O G,b R T,gI,d T M,h D T,h J F,n9,h7,q2,aQ,h J J,h K Q,o8,l8,h E F,b T J,h A L,w1,e A T,v8,j E J,n E J,iF,g D R,y3,x1,j I E,w5,uI,h O I]),
([P O Q T,E4,J5,A6,A0,U1],[a0,a1,a8,a4,a3,b0,a7,a5,n J M,b1,v9,vQ,n5,dO,d L G,c4,u1,h L S,h D S,h G B,i3,bJ,f I K,h J Q,m R G,b O G,l7,j6,n J O,rF,d T M,h D T,rM,wO,n7,cO,h6,g F G,n9,hT,x1,m T T,y0,q2,n J K,jK,f D E,h J J,l D K,dB,o8,e O E,m S G,h A L]),([B8,J1,N O Q T,A0,N E F O,D6,J7],[a4,h I T,j E Q,n I T,e D E]),
([D4,L1,P F Q T,D7,E4,G2,N E F O,W9,N B F O],[a1,a4,g T Q,v9,g9,bJ,x1,xL,l F R,y0,f D L]),([D0,N E F O,A6,A0,E4,A3,N O Q T,N I J O],[a0,a1,a8,a4,a3,b0,a7,b1,w6,v9,g5,n5,dO,d M G,c4,u1,h L S,i3,bJ,h J Q,g I I,m R O,rM,wO,n7,h6,l7,j6,l D S,a S R,m T T,cO,bB,f5,i1,l D K,q2,n J R,e O E,o8,n J S,yM,l8,yR,h K Q,n G L,c3,wM,g T S,f K Q,g9,h O K]),
([B6,E5,A0,P F M O,F1,A6,O7],[a0,a3,b0,a5,h K S,o8,cF,c J J,m A J,m S B,b O Q,h F E,h K Q,l8]),([K3,N D J L,E4,B8,E5,A6,A0],[a0,a1,a8,a4,a3,b0,a5,h K Q,n G L,c1,g5,c4,wM,aQ,h L O,m B T,h7,tQ,oM,h F Q,m F B,mR,f K Q,g D E,h O I,x1,w5]),
([N E F O,E4,A0,A3,A6,N O Q T,N I J O],[a0,a1,a9,a4,a3,a7,n J T,b1,c1,v9,d M G,h L S,j E O,h L O,bJ,b R E,nB,gI,l D S,b R F,qM,j E L,f2,n K A,j E Q,n K B,hG,l8,b Q I,b D S,g4,m8,h K O,e D E,m M F,w1,mA,l F R]),([F0,N D E O,A0,A6,A1,D4,G2,E4,N F O R],[a0,a1,a9,a4,b0,y9,m L A,d D D,g5,dO,h F E,g4,m K T,b M B,tK,f K L,h O I,uI,oM,j O O,f A L,l T J,l T O,n G E,j R G,e I Q])
]
private def rsD1 : List (List Lit × List Cid) := [
([J1,B1,A0,D6,B8,N O Q T],[a0,a1,v8,b1,n I T,nD,h I T]),([D4,F0,A6,A0,E4,N F O R,U1],[a1,a8,a9,a4,a3,b0,m L A,d D D,dO,c4,w1,g4,b M B,h F E,g B T,g9,x1,w5,f A I,n K E]),
([E5,B8,E4,A6,A0,N F O R,U1,N O Q T],[a0,a1,a9,a4,a3,a5,b1,c1,v9,vQ,g5,h E F,h L O,n K F,gI,m K T,m L A,n K G,mM,g4,l8,qE,h D K,n G L,n K B,aQ,j F E,h7,f I E,lR]),([G2,D7,O0,W3,E4,L1,D4],[a1,a4,b0,v9,h F E,bJ,g9,xL,x1,y0,f D I]),
([B8,W3,A0,A3,O0,E4,A6,N O Q T,U1],[a0,a1,a8,a4,b D I,g T G,v9,c4,h B O,n K I,bJ,wO,n7,h6,mD,n K J,n F I,n J L,t0,d T M,h O K,x1,i D S,f D I,f G M,y0,i T J]),([E4,A6,A0,A3,J5],[a0,a1,a8,a4,a3,b0,a7,a5,n J M,b1,v9,n5,dO,d L G,c4,u1,h L S,h D S,i3,bJ,b O G,h J R,l7,nB,j6,d Q E,h D T,b I B,n9,e O D,n J Q,q2,c5,b O B,g T G,n K K,o8,c J J,h A J,h F R,yM,n K A,d M Q,yR,wO,n7,c3,n K J,l8,uB,n G L,d L Q,g T S,f K Q,g9,h O K]),
([D7,W1,N B K Q,A8,A6,A0,U9,D0,N F J M,N B K M,I6],[a7,a6,a2,i L B,i L L,h L S,wO,lA,m G E,m I K,n D T,i S E,f F F,i A T]),([A8,D0,N L O Q,A0,P J M O,I5,A7,E9,N B K Q,A6,U9,N F J M,N B K M,J6,K9,G9],[a4,a6,l J G,h L F,m E T,m E Q,dS,t9,n K M,n7,j B B,j B G,l I J,f G R,m I K,n D M,sE,n I M]),
([D0,L9,A6,A0,B2,I5,N B K Q,J6],[a0,a1,a9,a4,a3,a7,a5,a6,a2,w9,e L A,l8,c1,iT,c G D,h L S,h1,i0,a L L,hB,g M B,h L O,c9,f5,yQ,a L K,j1,q2,j I G,l E F,m E S,b O E,a Q I,iI,c S T,d K T,e J O,fA,d K R,cO,n K O,g0,o8,tA,m B G,m B I,h6,e F D,vB,cQ,m G F,h B O,n D T,f G R,f K D,j E S,h M M,aL]),([R9,N I M R,P E G I,N E K O,N O Q T,A0],[e Q Q,n I T,tA,cQ]),
([B4,M6,F8,B8,N E K O,A0,N B K Q,G4,I7,A6,A7,L7,I5,E5,V4],[a0,a1,a9,a4,a5,a6,h M A,a M R,c3,c1,l E M,g5,j A F,l I L,h L O,j9,yQ,l I I,q4,e E F,l3,m4,m I E,e Q I,i S F,lR,sI,nT,i F O,j3,f G R,f G S,i F G,f6,n B I,n D I,n D T,i J O,c2,d O L,d R B,l J R,d K T,m G F,b F S,n K R,l G K,dD,dS,i B O]),([A8,M6,X0,F8,B8,J6,G9],[a5,dD,m E Q,nL,nE]),
([L9,B2,A6,A0,A3],[a0,a1,a4,a3,a7,a5,a6,a2,w9,l8,tT,b1,c1,c G D,h L S,h1,e5,i0,f R B,g M B,h D K,n G L,n I D,dM,h L O,f5,c9,a F E,b A L,v4,fG,nR,mB,gI,q2,c3,mE,l E I,l E J,b Q L,g J D,iA,yQ,n K Q,j B A,j9,m A G,m B E,l3,d K R,cF,e D O,h7,i A I,m E O,n K S,d T S,vS,n K T,g0,m B F,a S J,c T L,u9,d S O,i J K,b8,hA,m G D,m I F,n D T,i S D,f F F,h S K]),([N B E O,N I K R,Y4,S3,A0,B2,J8],[a0,a1,a3,h3,e O E,i M K,i M L,i0,e A Q,g R O,n F I]),
([P B E O,B2,S3,A0,E2,A6,U1],[a0,a2,f E Q,f E O,l M D,n F I,t0]),([E3,X1,Y4,S3,A0,B2,N B E O,K2,D8,N F O R,D0],[a0,a1,a5,n7,b1,i6,i3,hL,j6,n L B,m K K])
]
private def rsD2 : List (List Lit × List Cid) := [
([N K R S,B2,A0,O0,B3,A9,A3,A6],[a0,a1,a3,b0,a7,a5,a6,a2,n L A,t0,b1,h1,j0,b M D,f J S,jR,bM,l D J,l M D,zB,i3,f5,w7,e O E,g T G,g G E,g K A,uJ,c B D,c J J,m K M,j G O,o8,m S B,g O F,g O Q,i4,j I B,j I D,c T J,n L E,i E I,eI,j G S,lD,e E T,jG,j S L,d F K]),([A6,A3,A0,A5],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,n J J,y9,h1,n K L,j0,n L A,w7,f2,b M D,f J S,jR,bM,l D J,c J J,w1,n E G,n E J,n E K,g T G,o8,dF,v8,c3,g O F,h E F,l J L,f4,l3,sE,n L D,m I O,n L F,n F I,f I K,g R O,j I D,i0,n L E,j G R]),
([S3,N B E O,A3,A0,B4,B0],[a0,a1,a8,a9,a4,a3,a7,a6,a2,v7,e L A,b1,c4,d J E,e O E,w1,n E E,c K G,n E I,n E K,i M M,i3,f J S,l D J,nD,e S J,c K J,c O D,c3,cJ,b E L,i4,t0,dF,v8,mA,zB,g O Q,uJ,g K B,a Q E,j M J,j G S,j I B,fO,e E T,lD,jG,i E B,d F K,j S O]),([B5,P A G I,N B E R,L9,U6,Y9,I8],[a8,mG,h M O,j G G,i S K]),
([D0,U3,B1,N A E Q,N A E J,N B E R,L9,U6,Y9,I8,F7,N L R S],[a0,a8,d B I,z5,sE,e A L,n L J,vD,h O T,i E B,sJ,j S Q]),([N K R S,D8,L9,A0,U1,A3,B0,B4,B8],[a0,a1,a8,a9,a4,a2,c K L,t0,mD,hQ,bG,l3,c4,c K O,eO,rB,e5,g B F,zB,m G S,z1,l F B,l G I,c9,g S B,f4,yJ,f I M,uJ,g G F,e K A,bQ,mA,eE,b K B,a Q E,j M J,j O E,a E K,u4,f F A,j G T,d K B,n L K,j A Q,i E G,i O K,h O F,vD,c S I]),
([F7,N A E Q,S7,B0,A1,B8,A3,A0,X5,B4,E5,J3],[a0,a1,a8,a9,a4,a5,iD,d R M,g1,m D A,c4,m B T,aM,j A Q,d K D,e I M,l I B,a E L,iA,h R G,c3,z1,vD,fR,bQ,i E G,iB,h O F,c S I]),([N A E Q,A1,A0,A2,A3,G9,B4,E5,I3,S7,B0,B8],[a0,a1,a8,a9,a4,a3,a5,a2,i E A,gS,b1,g1,bG,i E M,wM,aQ,a R T,aM,h T R,c9,h7,e Q E,i A A,hO,d Q L,j3,uE,j O F,nT,vB,b G Q,h B Q,n L M,j M J,j M K,c3,iA,b I I,l J E,lR,eK,nL,m A Q,uD,cQ,e J T,l T I,f0,j R O,cM]),
([A1,E5,A3,A0,G9,B4,A2,I3,S7,B0,B8],[a0,a1,a8,a9,a4,a3,a5,a2,gS,n L O,b1,c1,g1,wM,c4,aQ,a R T,uJ,aM,c9,e Q E,hO,j3,uE,l O K,nT,vB,eK,fK,l O F,l O G,jB,a E J,b G I,l I B,a F B,c3,nL,m A Q,sI,cQ,e J T,a F F,i E T,f0,i A A,j R O,cM]),([L8,I5,I7,B4,E5,N D J L,W1,N A K Q,E9,B0,P F I R,J3,O9,M0],[a0,a4,lL,d K T,m T Q,w0,e K A,i F G,j G K,nT,lR]),
([F8,U9,B8,Y1,I7,B4,E5,W1,E9,B0,O9,M0,A0,A3,A4],[a0,a1,a4,a3,a5,a2,v7,c3,b1,g1,dO,sI,g J D,iA,n E K,aM,a F I,hO,l I B,iD,a G R,rG,i R A,i R G,n B I,n E A,d R B,m G G,n L R,c2,m G L,cQ,i D O,j D O,g0,dD]),([U9,W1,B0,B8,A4,O9,Y1,I7,B4,E5,E9,M0,A0,A3],[a9,a2,n L S,c G J,tM,z1,j F L,e K A]),
([E5,O9,A3,A0,L7,B0,B8,U7,B4,E9,O4,G4,G9,A2,I3,S7],[a8,a9,a4,a3,a5,a6,i K A,n L Q,m D A,c4,aQ,f6,mG,j A Q,h7,e Q E,jE,uE,vB,n L T,yQ,l M L,iA,g G F,m I A,i O K]),([W1,A4,A3,U7,B2,Q8,E2,U6,F7,S7],[j F L,j F S,l M L,i O K,i8]),
([A4,W0,A0,K5,K2,B1,I8,A3,U7,B2,E2,U6,S7,E0],[a0,a1,a6,a2,tE,h L D,h3,tM,c9,mB,m G R,n M B,mG,f B A,j S D,sJ,jG,h O T,l K O,aK,jM]),([G3,K5,B1,A0,K2,A3,U7,S7,B4,D0,D8,B0,B8],[a0,a1,a8,a9,a4,a2,tE,z5,c3,yI,y9,m D A,z1,l7,m4,c4,c9,e K A,jT,z3,fG,l I A,f4,n G J,eE,sE,u4,n M D,f6,u3,vD,jB,hI,j M J,f B J,f A L,a I K,l T K,sJ,j Q Q])
]
private def rsD3 : List (List Lit × List Cid) := [
([D2,D0,A0,A3,B2,A2,I5,B1,N A K Q,N B F I,G4],[a0,a1,a8,a9,a6,a2,oF,z5,e F D,hF,f6,g1,w6,vD,vB,sJ,i E T,aM,cQ,cB,e I M,j J O,j M I,j M K,uD,d D R,l S Q,l T I,m F Q,j R M,n D L,sE]),([A1,D0,A0,B2,A2,A3,I5,B1,N A K Q,A4,K2],[a0,a1,a8,a4,a6,a2,i F A,g1,w6,tI,aM,cB,e I M,vE,l I B,jG,d R G,sJ,j I O,j J O,mA,uD,j S Q,l S Q,sE,n D L]),
([F7,V9,B8,F8,U9,M6],[a3,j F O,wF,g0,dD]),([G8,O5,A0,A3,K9,A4,N B K Q],[a2,i R A,rG,m G L,n E A]),
([D8,B8,A0,B4,A3,K2,B0,O4,L9,U1],[a0,a1,a8,a9,a4,a3,a7,a6,a2,d A J,d A K,e R L,n L L,w9,e L A,mD,b1,g1,l7,l3,m4,c4,h I S,i0,e M R,w4,aM,jT,e5,h L T,hO,mB,e3,b Q G,m B R,n M A,n3,e F D,cB,n M E,vB,c G J,sI,g J D,iA,cQ,i S A,vE,l I B,yQ,n M F,sG,n M G,n M J,wF,dD,e J T,j F L,mG,eI,g B I,i R I,n E A,d R M]),([D0,Q3,K2,A4,A3,U3,L9,F7,B4,A0,P E F I,B0,B8],[a0,a1,a8,a9,a4,a3,a6,a2,h B Q,w9,mD,g1,y9,bG,uR,c4,d R M,i0,e M R,d B I,aM,e5,b O G,h O E,h O G,cB,vE,iA,c3,z1,fG,e K A,n G J,sE,l M G,yJ,f I M,uJ,g G F,b K B,j O E,a E K,i E I,cL,d S D,h M S,u4,f F A,n L K,dI,mB,n M D,b Q D]),
([Q3,A4,A3,A0,B0,B4,F7,B7,K2,L9,B8],[a0,a1,a8,a9,a4,b0,a5,a2,b1,c1,g1,y9,c4,iI,aM,e5,bK,hO,g S B,mA,g O E,n M L,g M I,iD,j A Q,j9,e Q E,l I B,h D E,l O K,iA,e I Q,g G F,m G T,i O K]),([G7,B7,N L Q R],[a0,a1,a5,a6,b1,iI,hO,l G F,fK,cB,l B M]),
([F7,B8,B0,G2,A3,A0,B4,B7,K2],[a0,a1,a8,a9,a4,b0,a5,a6,a2,b1,g1,c4,a Q L,iI,g M F,aM,e5,bM,g O Q,e M R,hO,n M O,g S B,g O E,h B Q,zA,f6,d E B,u3,vD,l M L,z5,uJ,g K B,n L M,j M O]),([E5,G8,A3,A0,B0,B7],[a0,a1,a5,a2,c1,g1,g M I,j9,e Q E,b I J,l O K,iA,g K B,c3,j M J]),
([B8,K2,A0,B0,B4,A3,N B E O],[a0,a1,a8,a9,a4,a3,a5,a6,a2,n L I,g1,y9,i M O,c4,d J E,aM,bM,n M K,iI,n M Q,n M R,cB,vE,iA,c3,g K M,j M J,n G J,g K B,sE,l M G]),([P E F I,G8,A3,A0,D5,R7,B3],[a0,a7,a6,a2,aR,vE,l O L,iA,g K B,c3,j M J]),
([D2,I5,I9,B4,D9,A2,P E K T,M0,G4],[a3,a7,a G M,nI,g0,cM,uD,l J I,j J Q,j B L,wJ]),([P E Q R,U4,A0,B4,D0,B0,U7,A3,G8,A2,M0,G4,A8],[a0,a7,a5,a6,a2,g G F,g K B,l T I,x7,j M J,h L T,c3,f0,iA,n O A,rG,i O J,n B I,n E A,m G G,m G K,m G M,b T B,c E R,sE,e G G,tL,c M L,b S I,c A B]),
([A4,U4,A0,B4,D0,B0,U7,G8,A3],[a0,a5,a6,a2,tM,rG,c3,n B I,n E A,g J D,i R A,m G G,m G K,m G M,b T B,c E R,sE,e G G,tL,c M L,b S I,c A B]),([V0,N E K T,P J M Q,J2,Y0,A0,L2,N L M S],[n D L,c G R,n I L,d O S,c G T,l S S,aB])
]
private def rsD4 : List (List Lit × List Cid) := [
([B9,W6,A0,D0,D2,A3,G8,B4,B3,D9,A2,M0,G4],[a0,a8,a4,a3,a7,a6,a2,sI,iA,yR,n I E,a G M,nI,c4,g0,g K I,j A A,m E R,hR,cM,i E T,x7,f5,c9,n A I,j R I,j R K,j R O,h L T,j3,aE,n O A,j M L,l S Q,n B I,n E A,n O E,d K A,gG,sE,d E I,m G A,m G K,j R R,n D R,a R L,cQ,i F B,i K E]),([G8,D0,B4,A0,A3,B3,B0,U7,D5,A8],[a0,a1,a8,a4,a7,a5,a2,g1,c4,c J M,aM,cB,n M T,a L T,oJ,fS,i T M,a L S,n O D,n O B,a G M,f6,zB,l O L,t0,m T Q,cM,n O F,c3,g K M,j M J,l I A,bO,f A L,jB,l T K,j B L,j Q R,cQ]),
([D2,Q8,F7,N G J M,A3,A0,B2,A8,P J L R,D0],[a8,a7,a2,fO,f1,vD,e5,l M J,g R I,xJ,zD,uJ,c0,gL,h O F,i E G]),([P E Q R,D9,A4,B4,N F K M,A9,E0,A3,A0],[a0,a1,a8,a4,a7,a2,uJ,g G F,g K B,h3,bG,c4,gM,i E K,i O S,j O E,j0,fG,l F B,fR,a E A,cJ,y3,mA,i O K,bO,j D B,j D D,cQ,lD,h O T,i E B,cM,j S R]),
([E0,F7,A0,K2,B4,A3,A8,D0,B3,D5],[a0,a1,a8,a4,b0,a7,a6,a2,y9,w6,c4,c J M,bR,gM,sQ,e5,z3,fG,l F B,fR,f5,zD,n G J,bO,mA,sE,e I Q,xK,m L R,m L T,m L K,dF,n O I,n O J,l M G,zB,l M K,eI,t0,j B S,j B T,mB,cQ,lD,f B A,jG,j S E,cM]),([F4,F7,A3,A0,B2,N B K Q],[a2,i R I,g B I,d R M,n E A]),
([D0,K2,A3,A0,B4,B0,U7,B6],[a0,a1,a8,a4,a3,a7,a6,a2,u0,e S J,g1,w6,c4,o8,h I O,aM,x7,n O G,f5,cB,e I M,h L T,n O K,aE,c3,vK,f0,sI,g J D,iA,e J J,n O L,vE,l I B,l I D,oJ,eI,fO,d R K,j B S,j B T,wJ,lD,jG,i F A,cM,j I Q,j J Q,mA,uD,j S R,l S Q,cQ,n D R]),([A4,E5,B4,B0,B6,A3,A0,N B E O],[a0,a1,a8,a4,a3,a7,a5,a6,a2,n L I,b1,c1,c4,j A F,o8,w4,d6,e5,h L T,zD,m A J,e3,n0,iD,tM,rG,wR,n M R,c3,n B I,n E A,a K B,l3,sI,g G A,g J D,a L I,l I G,l J E,i R A,jE,m B D,nT,d R B,e G G,i F G,m G M,w0,fS]),
([K2,N B E O,A0,B4,B0,A3],[a0,a1,a8,a4,a3,a7,a5,a2,n L I,n M S,b1,c1,c4,w4,o8,d6,e5,bM,h L T,c9,zD,w9,e M R,n O M,m A J,n O O,cA,e3,e Q E,n0,fO,n M R,l7,m4,jT,f6,j3,nT,l J E,jB,iA,eK,c3,l O K,j M J,lE]),([N B E O,B4,A0,B0,A3],[a0,a1,a8,a4,a3,a7,a5,a6,a2,n L I,n O Q,g1,c4,w4,a D E,f J O,a E D,e5,f J R,f J S,f J T,f K A,f K D,h L T,aA,m4,d K R,c9,f5,w9,c3,n B I,n E A,a D I,aE,i0,e M R,sI,f K G,a F G,a F I,i F I,i F J,i F L,i A K,i A O,d R M,m G G,m G I,fS,c2,m G M,e G G,i D I,i D L,j E R,j G L,a B J,c T S,j3,c I K,a B A,n D R,n O D,i D M,n O O,h7,n L S]),
([F8,E5,B4,B0,A0,A3,A4],[a0,a1,a8,a4,a3,a7,a5,a6,a2,v7,c3,b1,g1,tF,c4,j A F,f S G,eA,sI,g J D,g M D,iA,yR,n E K,n G S,aM,g Q I,a L J,b I J,b A Q,b Q B,w4,lS,hO,w9,jE,j9,b A O,h L T,l I B,i0,e M R,l3,d K R,j E F,iD,e3,rG,i R A,l I G,n M A,n B I,n E A,u6,m B D,d R B,l J E,e G G,nT,m G M,i F G,fS,w0]),([E5,A4,A0,B4,A3,B0],[a0,a1,a8,a4,a2,n O R,n O S,b1,y9,c4,tM,fG,l J L,iD,n G J,oE,e M F,g G F,l M J]),
([E0,D0,A0,A3,B4,B0],[a0,a1,a8,a4,a5,a6,a2,l4,h L D,n O R,y9,c4,d8,e5,f J T,z3,fG,l J L,n G J,oE,sE,g G F,l M G,zB,iI,c R J,t0,dE,c K J,g Q J,l R F,w9,e M R,l M L,n O M,m B I,n M E]),([A4,B4,A0,A3,B0],[a0,a1,a8,a4,a3,a5,a6,a2,n O R,n O T,g1,c4,f S G,n Q A,aM,fA,c3,cB,cO,eA,sI,g J D,iA,g Q I,vE,w9,b A S,fS,i0,e M R,yQ,n O D,a R K,n O L,a M L,f4,zQ,i F F]),
([D0,B4,A0,A3,B0],[a0,a1,a4,a3,a6,v7,n O R,n Q A,n Q B,g1,c3,a F L,aM,sI,g M D,iA,n E K,cB,a F I,j Q D,vE,nI,c R J,oJ,i F F,i D K,zQ]),([B9,P B E O,D2,E5,J5,A3,A0],[a0,a1,a4,a3,a5,n E K,sI,g M D,iA,g1,a F L,a F I,b A M,b I J,j B A,j9,f6,f4,m4,i F F,i D K,zQ])
]
private def rsD5 : List (List Lit × List Cid) := [
([B4,A3,A0,B0],[a0,a1,a8,a9,a4,a7,a5,a2,v7,n O R,n Q B,n Q D,b1,y9,c4,n Q E,j0,c3,f5,f2,fG,l I A,l J L,n G J,bO,oE,e M F,xK,g G F,l M J,l M K,fO,m A G,n M R,v8,l7,m4,l O J,jT,eK,f6,jB]),([P B E O,G3,B0,E5,A0,A3,D2],[a0,a1,a9,a4,a3,b0,a7,a5,a2,vM,c3,b1,g1,y9,a F L,oB,a Q G,gM,aM,a J K,fB,a Q I,nI,h J R,lB,u9,yK,h9,m I M,m O G,a K S,i S I,l J T,l K A,l K B,l K E,f8,a K F,m L M,g G F,d F F,l M E,f4,m4,i D T,i F Q,a G D,e T Q,jB,f A B,f A I,f J M,f R E,a I A,bJ,j I A,l K D,j Q M,nQ,j R J,f A E,f A L,j R D,l T K,l T L,l T M,t0,e M F,e J F,l A L,m L I,m L J,l O D,fO,m S B,v8,m M B,m M F,l1,mQ,u3,z1,n E L,bQ,l A M,iB]),
([S0,W6,K3,K1,L9,I6],[a4,a5,m S F,iB,dB,l M M]),([W6,B1,L6,D6,U3,B0,G3,N B D J,K3,K1,I6],[a0,a1,a9,a7,a2,b1,m M A,n Q I,c D K,bQ,e Q E,l O L,z1,m M D,d6,d G G,t4]),
([B1,K1,G3,B0,E5,I6,D6,A3,A0,L6,N B D J,K3,I9],[a0,a1,a9,a4,a2,e3,c3,uI,c G A,j I S,mA,m M A,n Q J,uJ,g K B,i E J,j O E,j O F,m S E,m S F,e Q E,bQ,m M D,z1,d A G,l1,j O Q]),([N I K O,O7,E5,G3,B0,D6,A3,A0,L6,N B D J,I8],[a0,a4,b0,a7,a5,e O F,vM,d G E,c A L,w7,c3,u9,e M R,h L T,j I S,mA,m L L,d F D,n Q K,h E F,m A J,e S J,m M I]),
([E4,N D E O,B0,E5,G3,A3,A0,L6,D2],[a0,a1,a9,a4,a3,b0,a7,a5,v7,vM,b1,v9,g5,i T Q,i3,a M D,lB,b R T,x8,u9,h D T,uI,j I E,f2,n Q L,c D A,h E A,h E M,w1,n E J,o8,v8,h E F]),([B3,I4,E5],[a3,a7,a5,h E F,m A J,o8,zD]),
([A2,X4,G3,B0,A3,D2,E5,A0],[a0,a1,a9,a3,b0,a7,a5,a2,vM,n Q G,c3,b1,y9,a Q G,d J E,gM,a Q I,nI,lB,sB,jB,f A I,u9,a A R,n Q M,e5,b D O,j0,fG,l J K,o5,mA,f2,n G J,d4,bO,e M F,e3,v8,m L J,g S D,w1,oK,u3,bM,hI,l8,f B J,n Q K,fO,nL,j M J,cT,lE,f A L,f J M,zB,n Q I,l A O,t0,bQ,j7,l T K,n B L,eG,d G M]),([I0,G3,E5,B0,A3,A0,D2],[a0,a1,a4,a3,a7,a5,a2,vM,b1,c1,m4,d D D,a Q G,i3,g M I,j9,n M R,j0,a Q I,uK,h7,x8,fO,lB,g J K,n Q L]),
([G3,D2,A3,B0,E5,A0],[a0,a4,a2,n Q R,c3,a F L,n Q Q,gM,b G I,l I A,h J R,a J F,sK]),([D6,S4,A3,A0,M8,A2,A1,I5,J6,A8,D2,I3,I7,N D K Q],[a0,a1,a9,b0,h M B,m F A,b1,g1,aE,d6,nD,aM,m E K,m F F,vB,hO,d E F,e J A,j M K,a R D,x8,f1,j J S,yM,uD,d G J,l T I,j R R]),
([D2,E5,A3,A0,B0],[a0,a1,a4,a3,a7,a5,a2,v7,vM,n Q S,b1,g1,a F L,b K F,a Q G,sI,g J D,g M D,iA,h I Q,yR,n E K,a Q I,nI,b I J,d I I,b Q B,w4,lB,d D O,j9,o5,aQ,h L T,u9,j2,yK,m4,mL,h7,e3,iB,i E T,aE,m E M,g0,n Q T,fO,d I E,n K T,j M L,m B D,m F S,i S B,a G T,d G M,j J T,uD,l S Q,l T I,n D R,j R S,dF]),([G8,N B K Q,A0,A3,A4,E3],[a0,a5,a2,i R A,rG,n B I,n E A,d T B,m G G]),
([Q9,F7,A3,A0,B2,N A K Q],[a2,i F J,f K D,d R M,n E A]),([B6,F0,U3,K2,A4,N A K Q,E3,I5,I3,N E J L,N B E J,N D F L,F6],[zK,m0,l I G,i J A,w5,h S S,i F A,d G M,j S T])
]
private def rsD6 : List (List Lit × List Cid) := [
([Y0,D8,E3,J6,F8,U9,F7,M6,A4,N A K Q,I5,N E J L,M7,A3,A0,E2,B1],[a0,a4,a3,a7,a5,a2,qR,wF,j F M,n E A,l7,uR,d K Q,g5,m B J,c B B,h7,d R M,d Q E,n R D,w7,m E O,b D O,z0,h L T,b6,mA,nM,aE,e3,l I D,l I S,d R K,n D R,dF,n R E,dD,n M I,g0,xQ,m B F,i6,u9]),([N D I M,K2,E3,D8,J6,V7,I9],[a5,xQ,jI,i6,m E F,u9]),
([B9,M6,E3,A4,A3,A0,B1,E5,J5],[a0,a1,a8,a4,a3,a7,a5,a2,sI,g J D,iA,yR,h L D,n E K,g1,tF,g5,b K F,n R B,iT,m E E,b Q B,w4,b I J,aM,qR,oL,n O L,n R D,c9,m B K,aQ,h L T,j9,e B E,i0,h7,e3,f4,yQ,lR,m E M,n R F,f E B,l S Q,nM,n R G,n M I,zK,m0,l I G,i J A,w5,uD,h S S,j J T,d G M]),([P B D L,A1,A0,E0,F0,J0,M6,A3],[a4,a2,h T M,g5,i E K,f J T,uJ,h S S,l M Q]),
([A1,B6,A0,A4,F0,A3,E0,M6],[a0,a1,a4,a2,b L S,g5,gM,tI,g4,l F B,fR,qR,mA,f B A,zK,n R J,d G M,j S F,j S T,mB,i E B,t0,uJ,zB]),([B6,F0,A0,A3,E0,M6,E3,A4],[a4,a5,a6,a2,n R K,g5,h1,tM,w5,z3,l F B,qR,mA,zK,m L O,m0,i I R,i J K,l M Q,i O S,g G F]),
([N B E Q,B5,L9,S0,M7,M6,R6,E0],[a2,i O O,i O S,j G J,i J L,xQ]),([B5,M7,E0,S0,F7,F0,U7,P G I R,A3,A0,M6],[a1,a9,a4,a3,a5,a2,qR,wF,uR,g5,w1,a R E,bJ,z3,bM,c R A,n R M,g G F,l M E,l M L,l O F,f4,j F O,eE,xQ,nM]),
([W6,S0,E3,K2,A1,K3,I4,P G I R],[a5,l M M,l M E,iB,i6,u9]),([I8,E0,S4,L9,S0,X5,E3],[oK,u9,j O E,m S F]),
([M6,B1,A0,B0,E5,A3],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,v7,vM,n R A,b L S,y9,g5,b K F,tF,n R I,g4,j0,b7,c3,f2,gM,f J T,tM,fG,l F B,l G I,g R R,wF,n G J,bO,mA,v8,m L E,n B K,w1,n R L,sF,e B F,h D S,bM,n B O,c E S,e M R,l8,bQ,d T B,i2,n R Q,lE,uJ,n R R,a E K,i6,h O S,g M S,g9]),([E0,N A E G,A1,M9,N A E Q,D7],[a1,a4,b0,g M S,i6,a E F,j I S,l F I,uI,h O O]),
([N A E Q,D7,A3,A0,A1,D6,B1,Q3,P E G Q],[a0,a1,b0,a7,a B D,a E K,h B Q,a E G,b1,g1,h O S,aM,g9,d T O,hO,h F D,n R T,i E F,w7,c3,h L T,yR,e3,m E J,m F A,d K D]),([B9,D7,E5,D6,A1,J5,A3,A0],[a0,a1,a3,b0,a5,n E K,sI,yR,b1,g1,b Q B,aM,aQ,hO,h7,i F M,m E J,m F B,zE,hD]),
([V1,W9,B1,A3,A0,E0,D6,X5],[a0,a1,a7,mR,g9,g T O,g T S,l F I,f2,mA,bO,m M B,v8]),([K1,D7,E2,D6,W6,B1,A3,A0,A7,E0,A1],[a0,a1,a9,a4,a2,a I F,h O S,zE,c G A,y9,gM,f L Q,i F R,a E Q,f B M,fR,n G J,f R E,mI,e3,l M J,f O L,x1,g4,f D A])
]
private def rsD7 : List (List Lit × List Cid) := [
([X5,E0,A3,A0,B1,D6,V1,M4],[n S D,bB]),([D7,A1,A3,A0,B1,D6,M4,E2,A7,E5,J5,Q3],[a0,a1,a9,a4,b0,a2,n S B,h B Q,b1,y9,oB,c3,gM,b K R,h G S,d O E,n S A,uJ,n S E,g9,d T O,n S F,h F I,m F G,b T K,n G J,h K T,e M F,e3,l O B,m L J,h F M,h G F,b E S,f Q F,d M S,j Q K,sS,oM,h O O]),
([P G J L,E0,A0,I8,B1,A3],[a0,a1,a9,a4,b0,a2,tK,b1,y9,oB,b T L,h F I,m F G,b T K,n G J,h K T,e M F,e3,m L J,h G F,mA,d F F,j I K]),([P F Q R,E0,B1,P D I R,A3,I6,J3,A7,A1,K1,U1,X4,A0],[a1,a9,a4,a3,a7,b G J,f Q F,mA,c G A,i E S,bK,b D T,b E L,j I J,j I S,n5,g4,l D S,m S T,xO,c G E,qK,a B G,h J L,j E K,i E Q,e3,g0,j J D,sT,d G M,d K M,h T D,l F S]),
([F0,V3,I6,B0,U3,G3,P G I K,D6],[a1,a9,a2,m M B,tK,l1,mQ,z1,n E L,bQ,m M A,m S F]),([J1,I9,A1,A0,B0,E5,G3,A3,L6,B1,K1,Q8,U3],[a0,a1,a4,a7,vM,c E F,e3,v8,n R S,b1,c E D,c O D,nD,d S O,c O E,n E M,n0,c J M,m M I,n Q K,bO,m8,h O I,f K Q]),
([F0,E0,A1,E5,D6,B0,I8,A3,A0,P D G K,U3],[a0,a1,a9,a3,b0,a5,h L D,vM,m M B,b1,w1,h E I,a R S,u9,d6,e L R,n S I,n S K,z1,n E L,d B O,oK,h F E,bQ,i E L,n Q I,uJ]),([E0,A1,A0,B0,E5,A3,B1],[a1,a4,a3,a7,a5,a2,v7,h L D,vM,n R A,n R S,gM,tF,f A R,tI,fR,h J R,sB,fA,uR,f B A,bJ,d Q E,a M F,b G I,n S G,bA,u9,yK,n S I,h F B,m I M,b T E,oK,aF,f B B,d F F,a M L,zQ,n S J,t5,v8,n S L,c O D,y4,n E M,c J L]),
([A1,B1,A0,A3,B0,E5],[a0,a1,a9,a4,a3,b0,a7,a5,v7,vM,n R A,n R S,n S O,b1,g1,tF,c3,mL,aM,sI,iA,yR,n E K,n S B,hO,a F G,i E T,i F A,b Q B,w4,u9,yK,l I B,m E J,h T R,h L T,iB,m I G,n5,oK,d Q L,aE,e3,g0,j O G,m F A,yM,l1,e I I,m F F,vB,n6,e J A,x3,i F K,mA,h O I,j S S,d G J]),([B9,K3,L9,E3,A3,A0,P E F Q,D7,M1,W9,D6,U5],[a0,a1,a4,a3,sI,g J D,iA,yR,w9,b1,g1,i0,d6,aM,hO,b M T,i R M,l I B,l I Q,b M S,b O G,a J O,mR,x1,i F D,i R J,i R L,c R M,y0,n6,c T L,m F F,l D M,g0]),
([I6,Y1,D7,G3,B0,F0,U3,P G I K,D6],[a0,a1,b0,a5,m M B,n S K,c3,b1,y9,m L F,f T R,h F I,e R E,mR,n G J,m L J,e M F]),([V1,E0,U3,A0,A3,B1,D6,M4],[a0,a1,b0,n S F,b1,g9,y9,m L J,h F I,e M F,n G J]),
([E4,P J L R,U5,L1,K1,A3,A0,Q8,I4,J8],[a0,a1,h O K,h3,i D R,i G F,f G M,f D A,i T K,y0]),([N L R S,L1,K1,E0,A3,A0,D6,U5,J8,N F K L,N I L R],[a0,a1,a4,a2,e B F,b1,g4,gM,i J M,e M F,fR,n T A,l M J,uJ,g G F,i E E,i O S,h M T]),
([F0,N I L R,A3,D6,A0,U3,B1,B5,B0,J2],[a0,a1,a8,a9,a4,b0,a5,a2,m M B,vM,b1,g1,y9,t7,vB,m M F,d M I,eJ,mM,w5,mL,e L R,aM,d S F,g4,fA,xK,n E L,hO,m L K,m M A,b M T,d M Q,n S R,c3,n S S,fR,n S T,a S J,c T L,qQ,xQ,n T B,n G J,f K Q,fG,h O K]),([U3,B1,B0,A0,A3,E5],[a0,a1,a4,b0,a7,a5,v7,vM,n R A,n R S,n S Q,b1,g1,m L E,w5,aM,hO,f S T,uR,n T D,c E D,nD,v8,d S O,c O D,c O A,c O E,h E O,x7,c J M,m M I,c D K,h L T,h D J,bO,m8,m A K,e Q E,e3,nS,m M D,m F A,hD,g D E,x1])
]
private def rsD8 : List (List Lit × List Cid) := [
([B6,N B E J,D7,N E F Q,I3,F6],[a0,a1,m0,b1,i J A,d6,l F S]),([Q8,K1,N A F Q,B5,N E F O,B0,N E F Q,A7,J3,B1,N I L R,A0,N B F Q,Q3,A3],[a0,a1,a9,a4,a3,a7,b E B,yR,vM,y9,j I J,l D S,a M G,g4,m8,dB,c3,w5,w7,f2,fM,h K I,i Q J,h K L,h K O,e B F,e3,v8,l G B,m T A,w1,n T F,l F R,sT,g0,j E K,m S F,xQ,c T L,i J F,y0,i E O]),
([K1,B1,B0,E5,A0,A3],[a0,a1,a4,a3,a7,a5,v7,vM,n R A,n R S,n S Q,n T E,b1,g1,w5,f Q F,f8,mA,m O F,m R K,aM,a I F,i Q F,l0,b R A,hO,b R B,b M T,f S T,i Q G,qD,b E J,h J R,uR,x1,n6,m S S,bJ,d Q E,l D S,n T G,w7,b Q A,iT,h L T,f D E,e3,m F A,mM,e B O,i Q K,m F F,y0,g0,c T L,iB]),([J6,V1,D6,I3,P J L Q],[b0,m F A,m E J,mR]),
([B1,E5,A0,B0,A3],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,v7,n R A,n R S,n S Q,n T E,n T I,b1,h3,g1,oB,f S G,f8,mA,m O F,g9,aM,fA,l0,h F D,hO,w7,b M T,j I T,h L T,h J R,e3,d T O,h G F,n T J,d M S,b E B,yR,g4,c3,b T K,l F I,n S F,i Q I,h F M,i G I,e B O,xQ,sT,j E K,g0]),([E5,A3,A0,B0],[a0,a1,a8,a4,a3,b0,a7,a5,a2,n R A,n T K,h3,oB,f S G,h E F,m A J,o5,fA,o8,e S J,iT,h G J,sQ,m F I,m M I,yR,d M T,m S B,f Q F,f8,mA,c3,b E K,b T L,j I S,l F I,j B E,b T K,uI,sS,i Q I,h O O,i G I,hL]),
([B6,I9,J3,E0,A3,A0,P F K M,B0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,h L D,e S J,vM,n T L,h3,o8,h1,g K S,m M I,rM,w6,wO,n7,j A R,a M F,m5,f Q F,f8,mA,hT,fA,fM,uR,j I M,l G D,cO,bB,bJ,n A D,l F I,i E S,i Q J,o9,g9,l F F,y0,h O S,w8,i E O,hL,i K Q]),([N E F Q,D4,P E G I,A7,P G I K,O0],[a3,l F R,l0,e O E,l D K]),
([V8,J3,A0,B0,A3,E0],[a0,a1,a4,a3,b0,a7,a5,a6,a2,vM,n T L,b1,y9,hQ,g4,m8,wM,h1,e5,wO,n7,h6,i3,m J B,m O J,b O R,j A R,v9,j6,b R D,fA,bJ,h K T,cO,n T M,h I E,mD,c O D,n T O,mA,m L R,m M A,e D E,rL,j E Q,c K J,t0,m L I,g9,h O K,x1,i D S,i T I,f G M]),([E4,W3,A0,A3,O0,P F O R,K1,L1,D7],[h O K,x1,i D S,i T I,f G M]),
([B8,U1,A3,A0,E0,U3,I4,B0],[a0,a1,a3,b0,a5,a6,a2,vM,n T L,b1,rM,wO,n7,h6,lA,d S K,i3,hT,g O Q,m B S,mD,m I O,m O I,j6,iI,b D S,m M A,b Q D,m L D,e O F,mB,e A Q,t0,m L I,g9,n T R,f J S,jR,zB,i6,f4,uJ,hL,i E D,i M L]),([P E Q R,P B F K,L1,Q8,K1,A3,A0],[a0,a2,g I E,uJ,g G F,c3,i E E,i O S,h M T]),
([J8,V9,D5,F7,B2,P J M R,P G I R,L1,Q8,K1,A3,A0,N F K M],[a0,a1,a5,a2,a M B,yR,i L E,bJ,c3,n T T,z3,l M E,l M K,f4,d R I,eE,l O I,i K L]),([B2,K1,A0,D7,A3,X1,D5,L1,Q8,N F K M,E3,N I M R],[a0,a4,a3,a7,a5,a2,yR,d S O,m8,h2,c J M,a Q G,j0,c3,c9,a Q I,c G E,f J T,fG,a D O,f J J,bO,f I S,tS,e B K,e J A,lO,d T B,o A A,hL,i6,h O S,l B T,aK,iS]),
([K1,I4,A0,L1,A3,Q8,D5,D7,X1,N F K M,E3,N I M R],[a0,a4,a7,a2,b E B,q1,o A B,c J M,h I O,mA,c3,v9,n5,h O K,x1,c G E,m M E,f K Q,i D R,f D A,f J J,d O T,bO,f G M,y0,e J A,i T L]),([Q8,A3,A0,B0],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,yR,vM,n T L,b1,h1,b M E,c3,rM,w6,wO,n7,h6,lA,i3,j A R,h J R,hT,bR,m I O,j6,fA,n T Q,h D T,bB,c9,b E B,n9,b E M,mA,n T S,o8,e S J,zD,c J M,m L T,o9,m L F,o A D,g9,g M S,g T S,m L I,bO,t0,e B K,xK,mB,m L K,i5,m K G,n5,f J T,z3,i6,f4,hL,eE,i L D,i K L,i O S,l O I,i8])
]
private def rsD9 : List (List Lit × List Cid) := [
([P J M O,A3,A0,A7,N A K Q,V9,X1,D7,D8,F7,N B K Q,N F K R,D5,A8,I5],[a4,m K G,l J G,uR,n5,n O L,n R D,f4,i6,hL,i K L,f E B,z0,n E A,d Q E]),([A3,A5,A0],[a0,a1,a8,a4,a3,a7,a5,a6,a2,n L G,b1,g1,h1,c O K,vM,n T L,o A E,i3,aM,rM,w6,wO,n7,h6,lA,d S K,j A R,iT,j6,hT,d T T,bR,m E R,m G R,m I O,m M M,lB,fA,c9,h D T,c A A,sI,g J D,iA,n E K,b Q A,c K L,cO,bB,n9,n R B,l G M,w4,m B R,mB,uR,h L T,o8,e S J,aE,m E T,v1,o9,l I M,w8,o A F,d O T,d R I,i5,i R O,l I D,y0,x1,f D E,i F D,m R K,d M I]),
([J6,E2,X1,E3,P F I Q,A5,F9,F4],[a4,a3,a5,a6,iT,aI,xF,f D E,m E S,m R F,m1,d T A,m E E,m J L,a T S,e B M]),([E2,X1,F4,A7,A5,E3,P E G K,U4,F9,K1,P F I Q],[a0,a1,a9,a4,a3,a7,o A I,b1,c1,hQ,lG,aI,t3,f D A,i3,h A J,g4,dB,j6,t8,sT,m O O,h S D,xR,f D J,m S B,j J E,g2,m1,l F E,l F G,q0,e O G,d S S,h A R,l K K,n A T,f D O,e D G,m R Q]),
([V8,O6,F9,A7,E3,K1,L1,X1],[a0,a1,a9,a4,a3,a7,t1,c1,hQ,g4,dB,fQ,aI,t3,g E E,a J R,m O O,xL,g G S,sT,cS,wK,xR,h M T,m S B,m1,q0,g E G,i Q J,zG,f F K,uM,n F M]),([E0,O6,K1,L1,D6,F9,R4,A7],[a0,a1,a9,a3,a7,f J G,g E G,i Q J,c1,f7,fQ,aI,t3,g E E,tK,n E O,zG,n E Q,gJ,xL,b T I,mQ,e4,cS,e I S,h I T,g G M,e S J,uM,h M T,m M E,n F M,f F K]),
([X1,Q9,E3,A5,K1,L1,D6,F9,R4,A7,F4,P E G K,U4,P F I Q],[a0,a9,a3,a7,a5,o A J,aI,t3,y0,o A K,o A L,f K J,c3,q0,f0,iO,m1,o9,m A J,m E F,a T M,iK,gK,h L K]),([J6,O6,A5,F9,J2,I6,R4,D6],[a0,a1,a9,a3,a7,a5,b1,bJ,fQ,aI,t3,m E F,g E E,w4,m F B,yM,wI,f5,o1,d O T,g F B,sD,g J A,h L K,i L S,y8]),
([O6,F8,F9,D6,I6,M7,A5,K1,Q9,J2,R4],[a0,a1,a9,a4,a3,a7,e R M,n4,o A O,c1,fQ,aI,t3,t1,iO,w4,d3,g F R,a M G,g4,m8,dB,j A M,j B O,sT,h K M,m S J,l1,jQ,wI,h J B]),([Q8,F8,F9,D6,I6,A5,M7,K1,F4,E2,Q9],[a0,a1,a9,a4,a3,a7,f D A,eO,b1,fQ,t3,g4,m8,dB,m R L,w4,sT,m S J,f D G,h K M,d6,wI,j B E,h J B,jQ]),
([F8,M7,A5,D6,F9,F4,K1,Q9,L1,J2,R4,P F J R,E3],[a0,a1,a4,a3,n8,b1,g1,t3,gA,f0,b O K,o9,o A Q,y0,f D J,o A R,j I O,iT,e Q I,xF,f D E,m K F,e M E,f Q Q,m R I,i A D,uS]),([L1,F4,A0,K1,A5,E4],[a0,a1,a8,a9,a4,a3,a7,o6,h O K,qT,v9,g5,n5,dO,d L G,d L I,c4,fQ,t3,a M S,bJ,oI,b L D,w4,b F G,o A M,o A S,fR,o A L,rK,y0,f D A,f D F,g4,m8,j B E,sT,e O O,m Q T,zG,f D M,l K K]),
([V8,B1,A5,V9,F9,F4,I3],[a9,a4,a3,a7,g4,m8,t3,h K A,sT,wI,e O O,j I Q,m Q L,g E B]),([E0,D5,F9,F4,Q8,A5,V9,E5,D7,K1],[a9,a4,a7,a2,f T R,z3,h I O,n5,c G E,m S B,h J M,jQ,o B A,g D B,z1,zG,e O O]),
([K1,D7,A5,A0,E4],[a0,a8,a4,a3,a5,o6,x1,c4,f7,lG,t3,o A T,gJ,a D Q,wO,c T L,x5,h E M,m2,d A B,bQ,o B B,eO,m S K,g I F,i I K]),([B1,A9,M4,D9,M9,N E F Q,A5,V8,F9,F4],[a0,a1,a9,a4,a3,b0,a7,b1,g4,m8,g0,x7,f O R,sT,h K M,xR,d6,jQ,h F M,rA,o B A,bB,d A B,h S I,h T B])
]
private def rsD10 : List (List Lit × List Cid) := [
([F4,V8,M4,F8,A5,A0,V1],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,o6,d T E,e A M,eO,b1,c1,g1,bG,g4,m8,wM,iT,d L R,e5,fQ,aI,t3,h F D,h K G,b O R,f O T,b Q M,w4,q0,sT,f0,f5,e M E,g D L,g E B,h K M,m1,o9,j I T,sD,dT,j J A,m0,a S T,o B E,z8,h E G,j B E,rR,d A A,e B B,h E Q,h F S,h O L,m Q S,gK,d M Q,g3,h S I,l K J,i B F]),([V8,F8,D7,E4,A5,A0],[a0,a1,a9,a4,a3,b0,a7,a5,a6,a2,o6,o B D,e A M,eO,c1,g4,m8,u1,h1,oB,fQ,aI,t3,l7,h G L,w4,h G I,q0,h G J,sT,f0,o B F,h K M,i G F,i G T,rO,cM,a T E,j D I,j L M,m0,jQ,wI,h G O]),
([F8,D7,A5,E4,A0],[a0,a1,a8,a9,a4,a3,b0,a7,a5,o6,o B D,o B G,eO,b1,g5,n5,aI,t3,g S L,zD,m F B,yM,m A I,hD,i5,m A K,m E K,y8,sD,h L K]),([D7,E4,A5,A0],[a0,a1,a9,a4,a3,b0,a7,a2,o6,o B D,o B I,b1,h3,g5,u1,b K T,fQ,t3,g9,h I R,h G T,sQ,h F E,h F F,c K M,n9,f2,tT,n E O,zG,t0,y4,e L R,e M I,m L I,rR,h I T,h F R,e D B,e O O,uM,j J D,j D G,n F M,o7,g E A,i6,i G F,hL]),
([V1,E0,F9,I8],[a0,a1,a3,b0,d E T,oK,b1,c1,aI,h F F,h F Q,n E Q,e M B]),([M9,Y9,A1,A2,W9,E0,K1],[l O A,j O E,lE]),
([G3,B1,D5,F9],[a9,a7,z1,zG,e O O]),([X9,E0,A1,I7,Q8,B9,E4,D5,B1,D9],[a0,a1,a9,a4,b0,e O O,e Q T,c1,v9,d D D,g5,h F F,h J T,bJ,h J A,tK,g4,l O E,iO,lE,h O I,uI,oM,l A F,j O R,f A O,e4,l T Q,n G I]),
([N B D J,P E F R,A0,A2,A1,D6,S5,E0,B9,N D J L],[a1,d G G,uI,m Q R,l A F,l T R,f A O]),([E0,E4,A5,A0],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,o6,o B J,c1,v9,vQ,d D D,g5,n5,d L G,c4,oB,h I R,f7,fQ,aI,t3,o B K,bJ,fR,bA,w5,n7,u9,h9,c K M,gJ,w4,h G I,sQ,a M S,dK,h E J,h E M,m O K,t0,v3,cM,bQ,b G L,o B L,h J M,b G K,b T D,m S B,jQ,o B M,mJ,h A Q,l K K,o B O,lE,n E S,l1,h J B,j O Q,wI,n J A,j I Q,n2,f D J,o B Q,h O I,iO,e7,d I F,m Q J]),
([E4,A5,A0],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,o6,o B J,o B R,b1,c4,b K T,lG,fQ,t3,eO,j2,w4,h G T,m2,m S K,n9,g S L,g4,m8,dB,sT,h K M,oK,d F B,d6,sD,h F M,h F S,rR]),([V1,B6,A0,M9,A5,J6,K0,D9],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,o6,q7,b1,bG,iT,h7,g0,i T T,h1,lG,d6,m1,o9,c9,x7,zD,fA,m E O,m2,m E E,o5,m E F,m A K,b6,d7,j2,e Q I,xR,wI,a S S,d T I,aG,m0,h A G,jQ,vI,n G R,l B T,lS,t0,mB,m J Q,rI,h B J,yT,f K D,g B I,i6,f4,aD,f E B,nM]),
([L2,D7,M3,X2,U0,B2,N L Q S,S6,G0,A4,Y0,A5,F1,B1],[m D M,jQ,g J A,n D Q,i L K,m D J,d R S,i L O,vF,i I R]),([D7,E5,D9,J7,X2,A5,B1,Q6,A0,K1,M9],[a0,a1,a9,a4,a3,b0,a7,a5,a2,o6,o B J,f B F,f T Q,f T R,f T S,f T T,i I E,i I G,i I K,g1,dB,g0,b K F,f3,lG,b B D,o2,w7,eO,t0,g A K,g F Q,c9,g F R,hK,g G B,g I F,g G D,g I G,j B A,j9,nS,m2,m J Q,lB,l3,cI,nF,jF,l L R,yT,rI,o D A,n B M,wI,l I M,o9,i K A,nT,f F T,zF]),
([B5,O1,D9,Q6,N L Q S,P I O S,B4,E5,I3,J7,K5,A0,F5,A5,P A G J,M9],[a9,a4,a5,a6,a2,o6,q7,h Q I,j A F,e5,n0,g A J,g A Q,c9,iD,j B A,j Q E,f6,e Q I,wR,g F L,g G B,g G D,j9,l J E,vF,l3,nT,m M O,f G T,zF,fS,f F T,l G G,jE,lL]),([U0,A1,A7,B4,E5,P J L Q,X2],[a4,a5,l L R,nT,l B M,j3,m4])
]
private def rsD11 : List (List Lit × List Cid) := [
([O9,N Q R T,I3,A5,E5,M9,P A G J,F5,U8,A0,B4,D9,Q6,N L Q S,J7,O2],[a0,a3,a5,a2,c Q A,q7,c G S,n B M,t0,y1,e5,n0,wI,n J A,c9,g S L,m E E,m E F,m2,e Q I,d B K,d J S,e G J,h T Q,o D D,o D E,b J M,jM,uQ,uG,h R K,h Q M,i I Q,f I Q,j O Q]),([Y9,G8,E5,K0,A0,O2,M9,B4,A7],[a0,a1,a4,b0,a7,a2,b G L,c1,fD,g M T,h F K,f S O,j T M,b G K,l3,m4,n G Q,f6,f I R,n2,e T S,l S J,eK]),
([P E K L,I3,A5,E5,M9,P A G J,F5,U8,A0,B4,D9,Q6,O9,J7,O2],[a1,a5,a2,o6,q7,c G S,b G B,e5,h B J,g S L,o D F,m E E,h B I,e Q I]),([I3,E5,A5,M9,F5,A0,B4,D9,Q6,O2,K0,B6],[a0,a1,a8,a4,a5,a2,o6,q7,b1,j A T,bG,b K F,e5,d6,c9,g S L,c G S,g L G,n0,m E E,m E M,iD,e Q I,d B R,o D G,a F A,o D I,eK,j9,g J S,l3,l J E,nT,f G R,n D J,yT,o D F]),
([B1,B6,A5,F5,A0,D9,Q6,K0,M9],[a0,a1,a9,a4,a3,a7,a5,a2,u0,e O L,e O O,o6,q7,b1,x7,f3,lG,e5,d6,c9,g S L,m E E,m2,o B T,e Q I,o D B,j2,j A F,o D J,jQ,g J A,g M A,vI,n G R,b A K,b I F,nS,g L E,j B A,eK,j9,t0,cI,uQ,jF,m D M,vF,o D E,f6,x4,i L K,j L K]),([B5,P J K T,W7,S6,G4,I8],[a2,f6,x4,rG,j K T]),
([P J K T,L5,B3,K0,W7,S6,K1,M9,B2],[a4,b0,a6,a2,f T T,g K F,g O B,aR,f K D,l S Q,o D L,m4,jG,uD,rO,j B O]),([A1,N L Q R,S5,K7,W7,U4,Q6,A5,A2,P G L Q,I5,K8,A7,K1,M9],[j3,f B F,lI,j J I,j J K,uD,l S T,l T A,n I O,m M K,e G J]),
([R8,G8,A4,R7,Y0,A5,F1],[a6,n D Q,g J A,m D K,i L J]),([M3,N L Q R,S5,K7,O3,Y0,U4,M8,A4,R7,A5,F1,U0,A9,W7,P G L Q],[a4,j K R,j B D,o D Q,l L I,sD,m O A,n D O,e G J,n I O]),
([U0,B3,O2,K1,M9,K8,K7,O3,A5,Q6,K0,A0,J7,B9],[a0,a4,a3,a7,a5,a6,a2,c D J,o6,q7,iJ,b R O,dB,nB,x2,g L D,bR,g0,f3,l K T,l L D,c9,o5,l M A,f5,w7,b K G,t0,m1,e F I,aR,nS,o D M,mB,a L T,oJ,fS,i T M,m J R,qO,m D G,yT,e F L,l L O,e J S,b T T,o D O,f6,o D R,lD,aJ,eI,h R A,x6,f G E,h M I,i L R]),([D7,S2,A0,K1,M9],[a0,f T S,i I G,t0,g G D]),
([N B E K,A9,B2,O3,F1,A5,M3,M8,P B G L,A4],[a2,i K S,wR,vI,j B T,sD,g R J]),([A9,A4,M3,A5,O3,S2,B3,A0,P B G L],[a0,a4,a3,a7,a2,o6,q7,tF,fQ,t3,j0,w4,f5,o E A,g F R,g G D,uT,t0,f S B,f S O,n G R,j B T,sD,g R J]),
([B5,B3,S2,M9,A5,L2,A0,K8,I8,P A G J],[a0,a4,a3,a7,a6,o6,a B E,lD,x4,h Q I,o2,f Q G,f3,rR,t3,c S M,w7,g A L,j E B,nI,o E B,c A A,xE,e J S,vI,n G R,f Q J,f S B,m T O,j B O,j L O]),([R8,A1,K0,P D I K,B3,S2,A0,M9,A5],[a0,a4,b0,a7,a6,a2,q7,h F D,w7,vI,n G R,aR,lS,c S T,t0,f I G,jM,j B O,h R J,rO])
]
private def rsD12 : List (List Lit × List Cid) := [
([L5,S2,A1,M3,A9,B3],[a4,a6,uT,aR,e T S,oJ]),([B6,M9,A5,A0,F8],[a0,a1,a3,b0,a7,a5,a6,a2,o6,q7,b R O,n8,d B T,c3,eO,rJ,b1,o8,h F D,h1,lG,aI,e5,gA,iQ,d6,f0,f5,q0,zD,g S L,nR,o D K,m2,m E O,o B T,m A J,m E R,n A I,a S O,d B J,d J Q,e F I,rR,a R R,a S M,a E T,e1,o D S,o D T,lI,o E D,o E E,xE,sD,o E F,iS,g J M,l S K,h R K,h R O,h Q O,c S M,f I R,i K F,l A J]),
([I8,X8,L6,R1,A5,U5,A0,B8,D9,K0,K7],[a0,a1,a8,a9,a3,a5,a2,o6,q7,c D O,b S J,u5,j2,b G D,b1,h7,g0,b T S,d F J,aK,dJ,h A S,h B R,h Q D,h L K,e L R,eK,d B A,n E O,n3,d B I,z5,x0,uL,m3,h Q A,eO,vL,n I J,c S O,lT,m T O,m T R,e F L,e K D,g T A,h B J,j J L,i O I,m D D,g G B,h T G,i J J,h O B]),([P E K M,M1,D9,M9,A5,A0,B8,K0,F5],[a0,a1,a8,a9,a3,b0,a7,a5,a2,o6,q7,c D O,h L A,b R O,b1,tG,b I E,g0,u7,f3,lG,fQ,e5,mL,y8,b G F,e K S,iS,g F R,g J M,h B R,l E O,g S L,h D M,b G O,yF,a E E,i I J,c S A,t1,m2,sD,b D B,uG,m E K,o E I,dE,cG,u4,i I G,i O L,wR,h6,o9,i5,aG,wF,j9,m E F,g R I,i J J,i6,gK,aD,i L D]),
([S2,B5,L5,W2,B8,A0,J6,K7,D9,N G J M,N G J O,D7,M9],[a8,a9,a5,u5,o D T,bG,a T B,a T D,o9,sL,aG,m E F,vL,aD,gK,g G D,i K Q]),([V1,U0,F9,P E G M,J6,W2,D9],[a0,a1,a8,a4,a3,b0,a7,a5,e E J,g9,bG,e R R,i T T,iJ,h F D,o9,m E L,fA,f5,m E F,zM,sD,wI,v1,l L L,a T B,z8]),
([E3,U0,W2,J8,N D G O,B2,O4,F9,Y0,M1,L5,J6,D9],[a0,a1,a9,a3,a5,o9,b1,g0,l B T,nL,m E F,c B E,d6,b D E,i K D,gK,wI,sD,z9,b D D,f4,l L T,d2,i K L]),([B5,D7,F9,B8,W2,D9,L5,L6,B2,M1,J6,M9,B9,A0],[a0,a1,a8,a9,a4,a3,b0,a5,a6,a2,c T E,b1,b I F,iT,f7,f3,g0,lG,e R R,b B D,c B E,j A J,c9,gJ,z9,lJ,m2,m E L,f G O,sD,lL,gE,u5,e G G,m E K,mM,d O D,o E K,iJ,j Q S,o E L,j J M,aD,f T T,o E M,u4,j B L,d2,uL,m3,n I J,l G S,g E R,c R J,m D F,i K D]),
([D7,L6,M1,M9,F9,B8,W2,D9,L5,B2,J6,B9,A0],[a8,a9,a3,a5,a6,e R O,o E O,b I F,g0,m E R,f B E,z9,h6,o9,j9,nL,i6,gO]),([L6,B8,A0,D9,F5,A5,K0,M1,M9,B9],[a0,a1,a9,a4,a3,a5,a2,o6,q7,o E J,b1,g0,b K T,lG,e5,y8,b B M,c9,g S L,h L K,a O A,gE,m2,m F F,o E Q,xT,mM,u5,n6,j2,d F J,o E I,j B L,lF,uL,m3,j J L,vL,e K D,jM,l L Q]),
([D6,A1,W1,P G M Q,P D E K,A5,Y8,I5,Q4,P D F L,X2,G8],[a0,a1,a8,a4,a5,a R D,g K R,b1,i A B,e M E,i G J,wE,l G O,m4,uD,h T R,l T D,j K D]),([D8,A1,X2,U0,A7,M1,P G M Q,M6],[a4,m4,d K R,j3,m D D,mM,l L R]),
([A1,P G M Q,W1,Y8,A5,N I L Q,Q4,S1,I5,M9,X2,U0,A7,M1,P D E K,P D F L,G8],[a8,b0,a5,o E S,o E T,g O B,j9,l G O,e F L,wE,yT,i G J,j M B,i A B]),([B7,K5,A0,B5,Y5,Q4,R2,A5,I5,P G M Q,M9],[a0,b0,a5,o6,rD,l G O,b R O,g O B,l G L,l G Q,d B A,n B G,e2,e D R,h M G,h R E,l A Q,f G K,i T A]),
([O1,I8,I5,D9,A5,A0,M9,M1,P D E K,Q6,B8,J6],[a0,a1,a9,a4,a3,a5,a6,a2,dQ,c F D,o6,q7,d B S,qB,a M G,m E F,m2,z9,lJ,m F F,f3,c9,d B K,uL,u5,n6,a E T,h L I,vL,n I J,d F J,e G J,f Q I,uQ,m T O,m T R,l L D,vF,e K D,j K S,j L J,o F A,o2,x4,a F Q,o F B,jT,d K R,f6,o D L,jE,i J T,lL,m D D,l G S,yT,fS,m M O]),([I6,B4,O4,N E L M,Y8,M1,N F J M,L5],[a4,a5,j B R,j B S,l B T,nL,l7,m4,i J T,jT,h T R,f6])
]
private def rsD13 : List (List Lit × List Cid) := [
([B4,M9,D9,A5,P D E K,A0,I5,M1,Q6,B8,J6,L5],[a0,a1,a8,a9,a4,a3,b0,a5,o6,q7,b1,bG,g0,m E I,lG,c B E,y8,z9,lJ,l J J,rJ,m2,h L K,iQ,u5,sD,u8,l I D,o F E,e D K,uL,m3,vL,n I J,o F D,c G L,f B E,f T T,u4,i K A,m T O,m T R,o2,e F L,e K D,f R F,yT,d O D,l E S,d2,i J R,eJ,d Q Q,l G O,m D D,f4,i K D]),([M9,F8,A0,A5],[a0,a9,a4,a3,b0,a7,a5,a6,a2,o6,q7,o E G,n8,c3,eO,h F D,lG,aI,t3,e5,gA,f5,dJ,q0,z9,lJ,h B R,yO,f0,dD,g S L,h L K,o E J,o E R,m2,m F F,sD,g J S,n6,l I D,o F F,a Q G,d7,x5,j2,h6,o9,a Q I,aG,j9,nL,m E F,a D O,b D D,gO,i K D,gK,i A L,i6,f4,d R I,aD,d2,l J G,i K L]),
([M1,D6,B5,K7,A5,I6,B2,D8,O3,N I M Q,A8],[a0,a1,a9,a4,a3,a7,a2,c M O,b1,g1,l7,c J M,c B E,d6,y8,nD,jT,y4,c B D,lJ,h B R,h L J,h L K,c L T,f6,x0,i K D,b5,gK,sD,g R E,i J T,f4,o F G,a T M,g R J,e M E,a R I,j B S,n G O,rS,d7,lS,aG,dI,aD,i J F,i K J,f E J,l L I]),([D6,O3,A5,B2,F1,B5,K7,I6,D8,N I M Q,A8],[a0,a7,o F I,m T J,iM,nS,n9,g R J,vI,sD]),
([N B E K,W2,B5,O3,B6,K7,K0,I6,N F J M,M6,A4,B2],[a5,a2,h E Q,wR,i I I,gK,qR,j B S,zK,d7,m1,aG,m A G,aD,a T M,jQ,i I S,g S R]),([E3,W2,B2,O3,J7,B5,D8,B6,K7,K0],[a2,d7,m1,e5,aG,c9,o5,aD,xR,jQ,h B A,n B M,nM,g B F,f D T,f4]),
([W2,O3,K0,V3,K7,A0,A5,I6,B5,D8,B6,M6],[a4,a3,a7,a6,a2,hS,q7,u6,l7,cI,nB,o8,f3,e5,j0,o F L,jT,c J M,jF,zD,b T I,j B B,f6,y4,j D B,bS,x0,g R J,e I D,j B S,o F K,iQ,a G R,f S O,rG,g F R,f T J,g A G,dI,n B M,yT,n D O,b Q O,g G D,jQ,l L I,j D T,aR,e F I,e F L,fS,m J T,m O A,n I O,e G J]),([D0,P J L Q,A5,R8,F1,G4,S6,B5,B2,Q6,E9,I6,K0],[a4,a5,g J A,vI,n G R,f6,m1,l B T,i L L,j B L,cI,x4,f I G,l L D,j K T,o D L,i L J,n D Q,m D J]),
([G8,R8,A5,S6,G0,A4,N B K M],[a2,i L J,rG,m D J,n D Q]),([Y0,L2,X2,D7,B2,U0,S6,G0,A4,A5,F1,B1,N G L Q,P J L Q],[yT,rI,o D A]),
([I6,B5,A5,A0,D8,F8],[a0,a9,a4,a3,a7,a5,a2,o6,q7,o F G,n8,eO,l7,l3,cI,f3,lG,fQ,aI,t3,e5,m S J,gA,jT,m S K,w4,q0,c9,g S L,wI,f6,nF,o F J,nL,jF,dD,o F M,g J A,vI,h L E,n G R,o F O,o F Q,b I F,lS,l D E,m E E,oL,iD,dI,xR,e Q I,d7,w5,m S R,aG,aD,i J F,g G B,g G D,lR,o F R,nM,g B I,f E B,f4]),([R8,B1,S2,E9,B4,F1,A5],[a9,vI,n G R,h L K,b I F,f I G,g6,eK]),
([E5,F0,A0,R6,O2,Y5,B2,S2,F9,B4,F7,J6],[a0,a1,a9,a4,a3,x8,iD,b1,t3,tF,dA,d6,h B R,vL,eK,f S A]),([B8,I8,A5,A0,S2,N B E J,O2,F8],[a0,a9,a3,o6,q7,o F G,vL,lG,aI,t3,jM,uQ,m S K,q0,f0,dD,d J B,b D B,o E I]),
([B1,Y5,R6,O2,A0,S2,B4,F7,J6,B6,E9,A5],[a7,u0,e O L,o6,q7,x7,o G A,o F T,v8,m7]),([P J K T,B5,A0,F8,A5,D8],[a0,a8,a4,a3,a7,a6,a2,o6,q7,o F G,o F S,n8,eO,l7,l3,f3,fQ,aI,t3,e5,g B I,gA,jT,w4,m S L,f0,c9,g S L,f4,f6,d B K,o9,uL,f E B,rG,h M O,u4,a B E,lD,x4,o D L,c S M,aO,l L D,o G B,o G D,m E R,rR,o E B,xE,c I R,vI,n G R,c I S,f E K,j M G,i K R])
]
private def rsD14 : List (List Lit × List Cid) := [
([R8,S2,A4,B4,A5,B5,A0,G0,Y0,E9],[a0,a1,a9,a3,a7,a6,a2,o6,q7,n D Q,b1,h L K,f3,fQ,aI,j0,y8,m D J,w4,dJ,c G E,b D G,g J A,vI,n G R,o F T,o E G,g T E,i L J,i L O,nS,wL,aR,c T J,dI,eI,jM,x4,i B I,j L L]),([B3,O1,B4,B2,A4,K8,W2,F9,F8],[a0,a6,a2,n8,vK,bR,xA,xE,rR,g Q E,g R J,m T R,f K A,f S O,h M M,j B T,aJ]),
([B8,I8,A0,A5,S2,O2,F8],[a9,a2,q7,o G B,vL,e5,g G D,c9,t1]),([G8,S2,A0,A4],[a0,a2,f S O,wR,t0,g G D]),
([B6,F7,B4,B2,I3,B1],[a0,a1,u0,b1,iD,d6,n0]),([S2,A4,A5,F8,A0,J4,B5,G0,Y0,E9],[a0,a8,a9,a3,a2,o6,q7,o F G,o G J,aI,t3,e5,m S L,f0,c9,o9,uL,o G F,m3,o G G,jQ,o G K,vL,o G I,g G D,u4,t1]),
([B8,F7,B2,F4,F8,A8],[a9,dD,lJ,wF,i K D]),([F7,J4,A5,U0,F9,F8,Y0,G0,B2,B5],[a0,a1,a8,a3,a7,a2,a M B,n8,e A M,n B G,f3,fQ,aI,t3,b5,gA,e6,a Q Q,w4,q0,f0,o F G,l L D,d R A,qO,xT,o9,tK,m S L,d R O,j K T,j K Q,x4,e2,u4,l K S,g F J,eI,x6,o G M,l1,g B J,d R F,iD,yT,u0,e F L,l G J,l L O,rR,e J S,l L Q,j J I,m3,aJ,g J A,h M I,i L R]),
([B3,N L Q S,N F K R,A4,G8,Y0,A5,F9,J4,F8,V3],[a0,a3,a7,a6,b S E,vK,fQ,bR,e F L,rR,w4,m K B,o D Q,m3]),([B6,J4,A4,A5,G0,G8,A0,A2,E9,Y0,U0,F8],[a0,a1,a4,a3,a7,a6,a2,o6,o E G,n8,eO,b1,c1,o8,m5,f S O,i I D,j A A,f3,lG,aI,gA,d6,f0,dI,g A Q,c9,m S K,f S S,o9,uL,f T I,jF,yT,o G Q,u0,j A F,j Q E,e Q I,vF,l L R,n D J,d R S,nT,f G T,zF,f G B,f G E,jE,i L K,o F Q,lL,m D M,m3,n B M,l G G,n J A,fS,e G J,m M O]),
([B5,D8,A0,F8,A5],[a0,a9,a4,a3,a6,o6,q7,o F G,o F S,o G E,n8,c3,l7,o2,l3,cI,f3,lG,aI,t3,gA,jT,m S K,f0,f6,uL,o G L,iJ,l L D,o G O,o G R,dJ,lJ,h L I,m E D,n I J,h L K,jE,i J T,e G J,n6,m3,lL,jF,vF,l G S,yT,fS,m M O]),([U0,V9,A1,A2,A5,F9,B8,Y1,D9,B4,M1,B2],[a0,a1,a9,a3,a2,b1,f7,g0,b5,e5,l K T,y8,e L R,gJ,z9,h L B,c9,h L K,n E O,bQ,h T R,j3,iJ,c G J,l M B,mM,o F G,j B R,b T D,uL,m3,n I J,j J Q,j K E,l L R,uD,j5,l T D]),
([B8,G8,A0,A5,I8,F8,A1,A2],[a0,a9,a4,a3,a5,a6,a2,o6,q7,o F G,sB,eO,m5,tI,j A A,lG,aI,t3,g L A,c9,m S K,dJ,z9,h B R,f0,dD,m F F,j3,j2,h L K,d E F,mM,m7,qJ,d2,i A A,cM,o G T,e T S,o G B,j A K,uL,nL]),([X9,B6,O7,V3,K0],[c L R,e O O,e1,m S B,e F I]),
([P E K M,I6,K0,V3,J7,O3,G8,A2,A0,A1,O2,A5],[a3,b0,a7,a2,o6,f M J,l R B,l S K,m5,oB,g K I,lG,zG,f A G,f A M,hI,a Q M,b T I,e G S,g K K,j T M,h R K,h R I,vI,m S K,n B M,bS,j2,jQ,l A J,j D S,i K E,d J Q]),([I6,M3,A0,A1,A2,A5,G0,F5,J7,B4,K0,V3,G8,O2],[a0,a4,a3,a7,a2,o6,q7,z6,g K I,lM,j A A,f3,uF,b T I,e G S,m S J,c9,wI,j3,o I D,j B G,j B L,e T S,uD,l L T,l S Q,bS,m D J,n B G,f Q T,l T F,l L B,i B Q,i B R,e J A,j K I,d G A,l T G,e2,j R F])
]
private def rsD15 : List (List Lit × List Cid) := [
([B3,N D E M,P J L Q,A5,R8,B2,A1,A2,L5,K0,D2,O7,V3],[a6,a2,m S B,j D Q,a G M,rO,j B O,uD,l S Q,l T F,yT,j K J,e F L]),([R8,B4,A1,F9,E9,A5,B6,B2,A2,K0,V3,G0,G8,K4],[a0,a1,a3,a7,a2,n A K,tK,f3,fQ,e5,tI,g K I,l1,w4,c9,f Q T,g M A,vI,i B Q,j E D,jF,o I F,c D R,u0,o F T,e Q I,o D E]),
([U0,B4,J2,B6,F9,P E I M,O1,B9,B2,Q6],[a0,a1,a6,l L Q,iJ,l L D,b1,rR,d6,m D T,l J E,u0,nT]),([B1,U8,A1,P B G I,F9,S4,B4,L6,J6,W2,B6],[a0,a1,a9,jQ,u0,b1,eK,d6,f M E,j O Q,h R K,i I Q]),
([G8,E9,A0,A1,F8,A2,A5,G0,G4],[a0,a1,a4,a3,a7,a6,a2,o6,q7,o F G,n8,e D M,c3,eO,rJ,m5,tI,g K I,j A A,lG,aI,t3,tK,gA,e T M,iQ,hI,g L A,lB,c9,m S K,m S L,q0,f0,hR,o I A,j3,j2,lI,xT,l1,o I B,o I G,o I E,d J S,m3,b F Q,o I I,b F O,mJ,e T S,f A E,lE,o I J,j D Q,m E R,a G M,xE,rR,cM,uT,l A E,l S K,f A M]),([W2,M3,F7,B2,O3,L2,M8],[xE,sD,j B T,g R J]),
([S2,L5,K0,A7,A1,B3,K5,A0,A2],[a0,a1,jM,uQ,h3,aK,j B O,h O T,rO]),([B3,A1,A5,F7,A0,A2,G0,F8],[a0,a1,a8,a4,a3,a7,a6,a2,o6,q7,o F G,n8,e D M,vK,b1,uR,fQ,aI,e5,j0,gA,e T M,rR,y8,bJ,w4,m S L,q0,o5,f5,qO,m1,f B E,lI,o I L,vI,n G R,aR,nS,lS,d R F,dI,o I M,l L D,j K R,e J S,l L O,e F L,yT,f K D,l S Q,jG,uD,rO,j B O]),
([R8,A1,B2,A5,D8,V3,K7,F9,F7,B1],[a1,a9,a3,a7,a2,tK,h L K,fQ,tO,g6,e I G,w4,e Q I,f Q T,vI,n G R,a F D,nS,lS,d R F,iD,m S R,j2,i6,h T T,f K D,rI,yT]),([J7,F0,A1,D8,K7,F7,F6,B2,B1,I3,F8,A8],[a4,a2,dA,dD,l3,qR,m0,o G K,dK,zK,j2,x6,i6,i I R,f K T]),
([E5,A1,A2,A5,F9,Y1,D9,B4,M1,B2,M3],[a0,a1,a9,a3,a R T,b1,g0,d6,z9,h B R,i A A,eK,cM,e T S,o G T]),([D8,F8,A5,A0],[a0,a1,a9,a4,a3,a2,o6,q7,o F G,o G S,n8,e D M,eO,l7,l3,m4,d K Q,cI,lG,t3,e5,tK,gA,jT,dK,e T M,m S K,m S M,f0,c9,g S L,o I K,xT,j3,o I O,o I Q,m7,jQ,v8,m E M,o I R,mM,wF,l1,z9,d2,gO,i6,j2,d F G,d F J,o I S,n3,uL,m3,o G B,l L D,l L Q,j K S,e K D]),
([M1,A1,A5,A0,F8],[a0,a1,a8,a9,a3,a5,a6,a2,o6,q7,o I T,t6,c3,rJ,b1,h1,f7,f3,lG,t3,iI,g M E,iQ,d6,y8,nD,gJ,g M Q,f0,c B D,nR,z9,g O F,h B R,h L K,vB,e G G,j9,n3,h6,uL,m3,cQ,f B E,vL,n I J,o G I,c G L,g Q A,iJ,l K Q,l K R,m T R,e F L,l G Q,sM,lL,b L M,e E O,i A G,f A S,j A S,c S E,jA,i G J,f B L,i A B,yT,j M A]),([B1,B4,A1,F8,A5,A0],[a0,a1,a8,a9,a3,a7,a5,a2,o6,q7,o I T,o J A,eO,c1,fQ,aI,t3,e5,w4,f0,dD,g S L,u0,e O O,j A T,l B M,j9,b I F,g J K,vI,l R Q,a O E,jQ,h B A,wI,g M M,d B K,d J S,h O E,o I J,f I Q]),
([B4,A1,A0,A5,F8],[a0,a1,a8,a3,a7,a5,a6,a2,o6,q7,o F G,o I T,o J A,o J B,f B E,h1,fQ,aI,t3,j0,iI,g M E,bR,g M G,vK,l B K,w4,g O J,q0,yO,aR,rR,lI,d J Q,o I B,g J M,vI,g Q E,gE,o I L,m3,i G B,o I D]),([A1,F8,A5,A0],[a0,a1,a3,a5,a6,o6,o F G,o I T,o J D,c1,h1,lG,aI,g9,l B K,g M Q,q0,j2,m1,h O S,j9,aK,f M G])
]
private def rsD16 : List (List Lit × List Cid) := [
([E3,B7,F9,A5,I4,J6,K0,D9],[a9,a3,a7,a5,m1,o9,g0,g M G,j9,g M M,l B T,x7,wI,vI,h B T,jQ]),([I6,B1,B7,A5,F9,J6],[a9,a3,a7,a5,oF,fQ,g M M,l B T,j9,w4,wI,vI,h B T,jQ]),
([L2,B1,A5,B7,F1],[a9,a5,g6,jQ,j9,vI,b I F]),([E5,I3,B5,B2,B4,B1,A8,I7,B7],[a0,a1,a9,a4,a5,a2,b1,o2,j9,i3,oD,g F L,h B R,b R T,o G K,j A D,wR,f6]),
([N F G M,P L Q S,A5,P E F M,P F M Q,A7,Y8,V4,Q4],[a8,a5,d B A,d Q Q,h M J,eJ,f G R,e8,yT,l E Q]),([B1,F8,A0,A5],[a0,a1,a8,a9,a4,a3,a7,a5,a6,a2,o6,q7,o F G,o I T,o J E,eO,rJ,h1,fQ,aI,t3,e5,iI,o2,iQ,b B J,l B K,w4,q0,m S M,f0,g S L,b A T,nR,b B O,o J I,o J F,o J G,f R F,h L K,o J J,uL,d O D,m7,m3,u0,b B K,cQ,z9,lJ,vL,n I J,i J Q,c G L,g O K,g Q A,xT,m T R,zR,e F L,b F R,e E O,e K D,e2,o J K,b F T,l G O,b J E,g G B,o G I,t1,u4]),
([F8,A5,A0],[a0,a1,a8,a4,a3,a7,a5,a6,o6,q7,o I T,o J E,o J L,h1,fQ,aI,t3,iI,g M E,o2,g M G,vK,l B K,w4,g O J,q0,aR,rR,d J Q,m1,iS,f R Q,g F R,vI,aK,gE,xE,h Q A,h Q B,eJ,c S M,aJ,f6,o E A]),([B3,K2,F9,B2,P F J Q,P E Q R,G3,V6],[a0,a1,a8,a4,a3,a7,a5,a6,a2,h3,c1,fQ,aI,t3,zG,e5,j0,n E Q,bM,yO,o5,f2,tT,uM,e F I,y4,n F M,g O T,rR,g R S,iI,c R J,c S T,gA,f E S,f I O,i O M,j M T,j O K,n7,hL,i6]),
([A5,A0],[a0,a1,a9,a3,a7,a5,a2,o6,q7,o J M,b1,y9,f7,t3,e5,gM,f J T,z3,x0,fF,gJ,c9,c J F,n E O,zG,c K M,e Q I,e L R,t0,zB,o J O,c E I,e F E,e O O,o B M,c E G,g M J,h A S,bQ,f4,h E M,eE,d J T,i J D]),([A1,U0,B2,A0,G0,O5,B4,E5,X2,A2,Y8,P D E K],[a0,a1,a4,a3,a2,g7,gS,h T R,jB,uD,b1,a M G,d8,a R T,l I A,c9,y6,h5,i A A,o D E,f0,jF,cM,l L A,vG,e M F,l T E]),
([B8,J4,G4,B2,G0,E5,A2,E9,A0],[a0,a1,a9,a4,a3,a6,a2,g7,c1,fA,d8,d M K,v6,l4,y6,u2,h5,n J E,e0,g T L,z9,lJ,h B R,e Q E,n2,uE,n E Q,vB,x0,cQ,n8,f0,gA,b S T,d B K,o9,uL,e G J,h S Q,i K A,j A F,eK,vL,n I J,f G K,f I F,l L D,vF,o J R,f6,x4,o D L,jE,j K T,j L K,lL,i J T,i S S,l K Q,m F Q,fS,n D L,m M S]),([A4,J4,A0,E9,A7,D9,B6,E5,I3,G8],[a0,a1,a9,a4,a6,a2,g7,o9,o G J,b1,tM,f S O,rG,d8,j A F,d6,n8,c3,t0,c G S,n D G,sA,iJ,iR,qS,l I G,l J E,e G E,n D L,zK,nT,zF,f F T,f G K,jE,i S S,lL,m M R]),
([J4,I3,A0,B1,E5,E9,A2,G4,B2,G0],[a0,a1,a9,a7,a2,g7,b S D,o J S,b1,e5,d8,cA,e J I,d6,c9,g S D,l4,c D M,n F K,c G S,n0,d J S,o9,x0,iD,j A Q,j A T,n8,o J T,e O A,f6,c I I,j3,nT,h B B,h B D,l J E,l O O,iR,jB,lE,e J M,o I J,l S G,j T R,f A M]),([A1,B4,I6,A2,R3,F9,P J L S,I3,J7,E5,A7],[j3,nT,h B A,l O O,wI,lE,j O B]),
([B4,P J L S,I3,I6,X3,G4,A2,R3,F9,E5,B2,B1,B6,N F K M],[a0,a1,a4,a5,a2,o G K,b1,m8,fG,d6,c9,n8,o K B,gA,f6,f S O,f T D,n B M,m D Q,wI]),([A4,G8,I3,J7,I6,F9,X3],[a5,a2,m5,f S O,f T G,n B M,m E F,wI])
]
private def rsD17 : List (List Lit × List Cid) := [
([G8,E3,A0,B9,I4,F5,A2,G4,I3,J7,I6,X3],[a0,a4,a3,a5,a2,g7,g K Q,g K K,d8,g5,n8,l4,y1,sA,e O A,o K E,lB,f6,j2,m D R,j T Q,l S D,f A M]),([Q8,N D J L,D8,X5,F8,I6,M7,B9,I3,A0,I4,F5],[a0,a9,a4,a3,a5,b Q L,yR,o I T,iO,g D B,l S E,g S D,l3,mB,t3,f4,f I R,t0,mF,h E M,f F A,e R D,i S M,m S J,i J M,l A A,cM,oK,j L S,i6,i S K,c R A]),
([B6,I3,A0,B2,D8,E5,B1],[a0,a1,a4,a7,a5,a2,c L J,g7,b B B,xR,tJ,b1,l7,l3,m4,cI,e5,d8,n F R,d6,jT,zD,l4,n F K,fF,c G S,n0,h A A,o K A,n8,rJ,e O A,c I I,o K D,o K F,qR,a R E,zK,o K G,m E F,wI,e R D,m J I,n D F,g S A]),([J8,F7,B2,P J M R,D5,K5,A0,V9,N B E J,M7,S1],[i K L,i J F,g G D,l L B,l L S,d R I]),
([E3,V7,K2,D8,K7],[d7,j2,aG,i6,aD]),([F7,P J M R,B2,E5,S1,I6,K2,D8,K5,A0,V9,N B E J,M7],[a4,a3,a5,a2,g7,l3,e5,d8,mB,y1,h5,n F O,n J E,h E M,b Q L,bQ,m2,o K J,o K K,eK,j B S,f I F,l L B]),
([I3,E5,B2,D8,A0,B1],[a0,a1,a9,a4,a3,a5,a2,g7,o K I,b1,c1,l7,l3,m4,cI,e5,d8,mL,jT,v6,l4,y1,u2,h5,n J E,o J S,e0,h E J,z9,lJ,h B R,h E M,e Q E,n2,i A R,bQ,e Q T,uE,n E Q,vL,vB,x0,mB,xK,dD,b Q L,m J J,m K I,nL,m2,e B K,n6,gO,i K D,a T M,b D D,f4,d2,o K L,i A L,i J T,j A K,a D M,f6,f I B,x5,h T R,l J J,j B R]),([P D E K,A1,G0,B4,X2,E5,S6,B2,J7,P K R T,E9],[a4,a7,a2,f I G,a M G,f I A,c9,nS,o D E,jF]),
([A1,K7,L2,E5,B1,A2,A0,G8,I6,B4,G0,B2,P K R T,E9],[a0,a1,a3,a7,a2,b S G,tO,g7,gS,b1,c1,tI,g K I,e J O,d8,e Q K,y8,f2,dJ,y6,e Q J,c M I,m D M,o K O,eK,j B L,f M G,l S J,h D J,h R Q,f A M,v8,j T S,l A B,i I O,d K F,aT,h S R]),([A4,G8,Q6,G0,A0,B1,J0,R1],[a0,a3,a2,o G J,g7,f S K,rG,l L F,d8,f2,v8,y6,g J B,n D R,i L J,nA,m D J]),
([U0,A1,G0,B2,J7,B4,X2,E5,S6,K6],[a2,b I R,e5,nS,c9,jF,o D E]),([G8,B4,E5,B1,A2,A0,L2,G0,B2,E9,G4],[a0,a1,a4,a3,a7,a2,g7,tO,b1,c1,g1,j A T,j A F,g K I,d8,c D S,e Q K,c B J,y8,c B S,f2,y6,e Q J,y1,u2,sA,e O I,m D M,l5,c M I,o K R,f6,o K S,b I Q,mJ,e T S,f A F,lE,eK,vA,j O D,f M G,l S J,jF,h R K,f A M,j T M,l A I,e L K,i I Q,o K Q,d J S]),
([D6,J7,B1,B2,A0],[a0,a7,a2,dA,nS,j0,v8,f2,h D J]),([B4,E5,B1,A2,A0,L2,G0,B2,E9,G4],[a0,a1,o K T,b1,iD,y8,o L A]),
([I8,N D E R,A0,I4,B9,F8,X5,E3],[a0,a3,a5,g7,oK,j2,d E S,d8,y1,m R D,m2,m S K,b Q J,l A A,mB,t0]),([Q8,N B E R,F8,R6,B5,M7,I4,A0,B9],[a0,a1,a3,b Q L,q1,i S M,c1,mB,lG,aI,t0,g S E,i S K,i J M,j L T,aD])
]
private def rsD18 : List (List Lit × List Cid) := [
([P E K M,N D J L,A0,M6,M7,E3,D8,B9,B6,X5,J0,B2,B1,R8],[a1,a4,a3,a7,a5,a2,g7,cA,h6,e O L,cF,e O O,b T E,l3,d K Q,e5,x0,d8,h7,iS,g F R,c J M,l S K,b R S,y1,a E E,a J J,h D J,f I R,h R T,f4,v8,o L D,f F A,i6,i S O,c R A,o L E,m2,m E O,x5,o K K,i J L,h R M,a B S,h S K,c S M,m0,i S Q]),([F0,K5,A0,P E L M,B2,L1,L2,J8,M7,J0,U0],[a3,a5,a6,a2,gD,l L F,h1,e5,nB,i I S,mB,l M B,x6,m J O,m0,h S J,h S T,i T F,h R D,f G K]),
([Q9,E1,M2,A0,B2],[a0,a8,a4,a3,a5,a2,g7,f J O,f J R,f K D,d8,cI,f2,n D R,y6,n J B,f R A,c I O,sR,m D J]),([E2,E1,A0,J2,A7,O6],[a0,f D R,f E B,f2,n D R,f R A,d Q B,i B T]),
([K5,J8,A0,B2,D8,J2,B1,P E L M,L1,L2,M2,P B E K],[a0,a1,a8,a4,a3,a7,a5,a2,g7,tO,iK,g6,g G D,b1,bJ,l3,m4,cI,eJ,e5,j0,d8,y8,o L B,mB,f2,y6,e Q J,n J E,o L A,m J K,m D M,jF,d7,o L G,l L R,e A I,v8,nM,g J B,o L J,f4,g B I,i L O,n D R,m F T]),([J8,L1,D8,B2,J2,B1,P E L M,A0,L2,M2,S1],[a0,a1,a8,a3,a5,a2,g7,tO,iK,b1,bJ,g1,xM,eJ,d8,i J F,y8,c B S,c E J,a D O,o L K,o L A,e O I,t0,f I T,g B F,oL,f4,f D T,f E G,nM,lR]),
([K7,J2,A0,B2,B1,E3,D8,L2,P E L M,S1],[a0,a4,a3,a2,d7,x5,j2,zT,vS,tO,l3,d K Q,cI,e5,aG,e A G,o L L,c E J,m D M,aD,o K K,dJ,dK,f K A,o L I,x6,t0,v8,f K R,f L A,m J O,i I R,m0]),([F7,B9,A0,D8,E3,F5,B2,B1,L2],[a0,a1,a4,a3,b0,a7,a5,a2,g7,a M B,tO,iK,e3,jQ,b1,l3,cI,e5,x0,d8,nB,c B J,y8,y6,y1,u2,g S G,sA,e O A,o L A,m D M,dJ,m A K,qR,a M I,a R E,d Q J,o L F,b I D,o L M,m D R,m2,f K I,g B M,l S D,f4,f I R,f F A,o L D,i6,c R A,o L E]),
([I8,F5,I4,E9,A0,B9,F8,X5,E3],[a3,a5,g7,j2,o L D,d8,f I R,y1,l S E,m2]),([E5,B2,A0,B1,D8],[a0,a1,a4,a3,a7,a5,a2,g7,o K M,b1,c1,l7,l3,m4,d K Q,cI,e5,j0,d8,tO,iK,e O T,y8,jT,w7,l4,y6,y1,u2,h5,c B J,o L A,o L B,n F L,n F S,m D M,dJ,gA,b7,x0,o L O,o L Q,lB,tI,f S O,rG,f T D,wR,o G J,o K R,t0,n B I,m D R,d3,h0,d T B,d7,x5,nF,d Q J,aG,a D O,o L M,aD,h Q T,o L G,f G E,v8,i L I,n D R,l J Q]),
([D7,K5,A0,R1,E9,P I O S,M1,P L Q T,O5,G0,B2,O4,B4,D9,G4],[a8,a4,a3,a6,a2,g7,lB,u4,e5,d8,jE,c9,v0,y6,lL,t1,g G D,l K Q,fS,eI,g B I,i K D,jF,m F Q,g E R,n D L,mM,m M S,zF,i T B,f G K]),([F4,P L Q T,E9,A0,P I O S,I8,G0,B2,B8,F8],[a0,a8,a9,a4,a3,a5,a6,a2,g7,a J E,a F L,g A S,e5,x6,jR,g B F,g B I,d8,c9,dK,mD,t0,n B F,n B I,v0,l4,y6,h5,x4,o L R,lJ,dD,j I L,bD,jE,i K D,e2,d R B,jF,b L Q,g E R,i T D,mM,f G K,zF]),
([D1,P I Q S,A0,O4,R1,X2,P E I M,O5,I8,G4,K5,P K R T,E9,A7,Y8,A2],[a3,a6,g7,gE,f G R,zF,e8,j3,d8,f I F,f G K,l J M,f6,x4,y6,vF,n D L,jE,j L K,j K O,i S S,m M T]),([U0,Y5,A4,S6,G0,O4,U5,X2,B2,Q6],[l L R,l L D,jF,j K T,i J T]),
([B5,A4,X2,S1,M1,P K R T,E2,A0,B2,G0,O4,U5,Q6,I8,P A G I],[a0,a8,a3,a2,g7,x4,h M O,lS,d8,t0,y6,o M B,f E J,o G J,i J G,wF,j M D,g R E]),([X8,A1,O5,N F K R,D9,A4,A7],[a0,a1,h R G,aK,h3,j S E,h O T,cM])
]
private def rsD19 : List (List Lit × List Cid) := [
([A4,O5,R1,A0,D9,B2,K5,Y8,M1,X2,S1,P K R T,E2,G0,O4,U5,Q6,I8,P A G I],[a0,a1,a8,a4,a5,a6,a2,b D Q,b G A,a G J,o M D,b1,tF,jE,mB,tI,h M D,h T S,d6,lL,m J J,o M E,wF,o J S,jM,gO,w6,l K Q,l L A,jG,e I Q,cM,g T B,j S I]),([U0,P E L R,A0,B2,A2,A1,G0,O5,V9,U5,X2],[a0,a1,a3,g7,j Q R,l L R,b1,d8,uD,y6,l T E,jF,e M F,l L A]),
([B2,D8,A0,B1],[a0,a8,a9,a4,a3,a6,a2,g7,o L R,l7,l3,m4,cI,e5,d8,oF,d B I,z5,h6,u0,e F D,e F F,jT,c9,v6,l4,y6,u2,h5,g S B,vB,n F J,e0,z9,lJ,h B R,cQ,x0,n8,q0,f0,dD,gA,v5,oG,uL,lQ,e G J,vL,n I J,n G M,lT,mB,m T O,m K I,bD,e F M,n6,x9,b B O,o L S,i A I,o L T,xT,f4,o M A,mM,o M F,f6,u3,d E F,vD,h T R,hI,qJ,i A A,cM,vG,o M G,e T S,jM,l T S,j A K,h R K,f A O,jF,oM,l A I]),([V8,P G J L,B1,A0],[a0,a1,a9,a4,a3,b0,a7,g7,tK,b1,g4,m8,d8,h F D,h5,f2,sT,h K O,d6,v8,h F O]),
([I4,Q8,B9,A2,A0,D2,F5],[a0,a1,a3,q1,l S E,c1,aI,f S F,g S E,j T R,u3]),([D2,U5,A1,A0,A2,B1,E3,F7,G4],[a0,a1,a9,a4,a3,a7,a5,g7,a F J,h6,x8,lB,c1,d8,uI,mT,j2,v6,l4,y1,u2,h5,e0,m2,h E J,g L J,n2,f2,n E Q,h E D,e O J,o M K,d I F,d I G,o M J,sT,m Q S,h K O,oK,l1,v8,dB,l K L,m S K,l T R,l A F,f A O]),
([V8,U5,A1,D8,A0,B1],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,g7,o M I,o M J,b G D,h3,c1,m4,g4,m8,j A A,d8,g5,i T Q,c4,v6,l4,y1,u2,h5,h6,o M L,e0,t8,h A J,sT,h E J,a E Q,f2,l1,cF,e O O,n2,h Q F,h K O,o B M,m Q T,v8,f B D,l K L,l A K,g3,i6,h O I,o K K,oK,o B Q,dB,m S K]),([D7,X5,E4,I4,S2,A0,B9,A1,D8],[a0,a4,a3,o B J,i6,l3,g5,d L I,d8,a E E,iO,dK,u2,jM,m F B,t0,hD,b M I,x1,xF]),
([X5,A4,E4,A1,B9,A0,I4,S2,D8],[a1,a8,a4,a3,a5,q7,o M O,tF,l3,c4,d8,mT,j2,y1,h E D,m2,e O J,iO,l S E,o L Q,h O I,f A M,uI,l A F]),([U5,S2,A1,A0,D8,B1],[a0,a1,a8,a9,a4,a3,b0,a7,a5,g7,o M I,o M M,b1,c1,m4,d8,v9,n5,i T Q,c4,b B F,mL,v6,l4,u2,h5,n J E,a M D,h6,e0,h A D,zD,o M L,h E J,n2,n E Q,o M Q,b T D,m A K,h F F,d6,nD,f0,h B R,vB,bQ,e Q T,xK,vL,jM,mB,h T L,m J M,m K G,d B Q]),
([I4,Q8,A0,B9,E4,A1,X5,S2,D8],[a8,a4,a5,g7,o M O,o M Q,m4,c4,o M K,mT,e O J,h E D]),([E0,N D J L,A1,A0,A2,E4,S5,P F R S],[a0,a1,a4,g7,c1,v9,g5,d8,bJ,l4,n E Q,l K K,g3,o B Q,h O I]),
([V3,N A F J,E3,A1,S9,F8],[d T E,m S K,zE,j2]),([S2,A1,A0,D8,B1],[a0,a1,a8,a4,a3,b0,a7,a5,a2,g7,o M I,o M R,c1,l7,m4,d8,v9,g5,c4,v6,l4,y1,u2,h5,a O M,mM,o1,h6,e0,sQ,a O K,h I T,f O G,h F Q,m F B,h E J,f2,cF,bB,n2,o B M,m Q R,o M S,o M T,g4,m8,o O A,t8,h K O,dB,h S I,v8,dT,oK,m0,i6,g3,j Q L,l K I,d G M,h T A]),
([V8,A1,B1,A0,D8],[a8,a9,a4,a3,a7,a2,g7,o M J,o M I,o M M,o O B,l7,a M G,g4,m8,d L Q,d8,v9,g5,c4,l6,bB,d Q I,y1,e S D,u2,h5,a O M,o1,f Q A,h I S,n F O,w4,sT,a O K,f O G,c G J,c J Q,o O A,h K O,h S I,dB,v8,dT,j Q L,m0,d G M,l K I,h T A]),([B8,F4,E2,P A F L,A8],[a9,a4,f Q B,z9,n6,i A D])
]
private def rsD20 : List (List Lit × List Cid) := [
([K1,U5,B1,A0,U0,E2,E4,D7,A1],[a4,a3,a7,a2,g7,x1,f B F,f B G,h O S,zE,g5,d8,f M T,a E R,h5,y3,o O E,l1,oQ,i D F,v8,f R A]),([A1,D8,B1,A0],[a0,a1,a8,a9,a4,a3,b0,a7,a5,g7,o M I,o O B,o O D,b1,c1,l7,l3,d8,v9,g5,n5,c4,b B S,mL,dK,v6,l4,y1,e R S,u2,h5,h6,e0,h A J,h E J,f2,n2,b I R,n E Q,l L E,m2,m E L,m F B,yM,j2,zM,o1,o O F,hD,i5,l D F,nO,nD,xK,vB]),
([V1,P J M R,R4,A0,B8,B9],[a0,a1,a9,a4,a3,b0,g7,g9,d8,h F F,v6,h5,n J E,e0,sT,f0,g4,bQ,e Q T,vL,mB,m J M,m K G,i5]),([B8,E4,A0,B9,D7,G5],[a0,a1,a8,a9,a4,a3,b0,a7,a5,q7,uE,v9,n5,c4,d8,vB,bJ,b4,v6,y1,h5,e0,z9,lJ,h A J,sT,f5,g4,xK,o O I,x1,g D B,m2,m E Q,yM,m F F,x5,e K B,d O T,n6,h O K,vL,i A D,h S M,y0,f G K,i T E]),
([F0,L1,K1,F4,I4,J7,U5,D6],[g E O,m K D,y0,xF]),([I4,F4,A0,K1,J7,B1,D6,J2,E3],[a0,a1,a4,a3,a7,a5,g7,iM,h6,c1,g B R,d8,b L T,v6,l4,y1,u2,f2,e0,h E J,n2,n E Q,g D B,m2,m F B,x5,o1,o O K,v8,f R A,g J B,i L S,y0,f D E,i B S,m R J,d M F]),
([K1,M4,A0,B5,A4,B1,E4],[a0,a1,a8,a4,a3,a7,a5,a2,g7,b1,c1,v9,g5,dO,c4,d8,bJ,w5,h6,v6,l4,y1,e R S,u2,h5,n J E,x1,e0,mO,h E J,h A J,qG,e Q E,n2,f2,m O M,n E Q,o O J,xR,d6,o O L,g4,m8,wM,dB,t8,g G S,m Q S,h K O,b O O,nJ,g E D,v8,f T K,b E T,l K K,l K L,a M I,j I R,m S K,m S L,d Q J,aD,x5,b6,nM,h M T,l K I,h S F,mK,m0,i S R,h S J]),([L3,N B E G,F0,P F R S,A0,A9,E4],[c R Q,c R K,l K I,g E D]),
([F4,N B E J,B5,M7,J7,F0,E2,P F Q R,P F R S,A0],[a4,a3,f D J,f D M,g7,l K L,d8,nM,y1,aD,j I R]),([V8,R6,B5,F8,E4,M7,J7,F0,P F R S,A0,A9,M9,W9],[a0,a9,a4,a3,q7,b F J,e A M,g5,g4,d8,b F I,m M B,f O M,g G R,y1,i I L,o O O,h S F,o O Q,i G F,i I A,aD,j L T]),
([F0,D8,A0,B5,M7,E4,B6,S5,V1],[a0,a1,a8,a4,a3,b0,a5,g7,c L L,b1,g9,c1,l7,g5,d8,eT,d6,b R M,l4,h F O,n E Q,a S S,bB,hD,h E D,h F F,a S R,m0,m F B,m Q R,e O J,c R A,o O R,g D B,l S E,o L E,f4,f F A]),([D8,B1,A0],[a0,a1,a8,a4,a3,b0,a7,a5,a2,g7,o M I,o O G,b1,c1,l7,d8,g5,i T Q,c4,v6,l4,u2,h5,n J E,f6,w5,h6,e0,sQ,o O M,h E J,f2,e K S,e Q E,n2,n E Q,o O J,xR,d6,o O S,v8,c J T,h K O,m8,m A K,mB,hD,m K E]),
([J1,B1,A0],[a0,a9,b0,a7,a5,a2,e F D,v8,o O T,u1,j9,j0,b I F,f2,h D J]),([F7,M3,F0,X8,P E R S,A0,M6,N B E K,B6,K7,E5],[a2,qR,iD,zK,x5,j2,h T O,i J K,h Q J,h R M,f F A,h S K,i S O]),
([N D F L,N A D F,K7,P B G L,E5,D2],[h S R,i I O,aT]),([N B G I,G0,P D F L,F0,P E K L,A0,P B G J,J2,B7],[a0,a1,a8,a9,a3,b0,a5,a6,a2,g7,b1,bJ,c1,f M F,u1,h1,d8,aK,v6,y1,u2,h5,h Q D,e0,g M Q,g O J,h B R,aT,e J R,d6,a B S,h O D,l S J,dA,h R M,f I R,a K O,j T S,d J L])
]
private def rsD21 : List (List Lit × List Cid) := [
([J7,B1,A0],[a0,a1,a8,a9,a3,b0,a5,a6,a2,g7,o O T,o Q A,c1,h1,d8,u1,g O D,g O I,v6,l4,y1,u2,h5,dA,e0,g M Q,g O J,e J R,n E Q,x0,dD,d K F,m0,u0,a L B,l B M,j9,g J I,f M F,g F M,l S J,eJ,o Q B,m5,h R Q,wR,hI,uA,f6,o Q D,h R K,o Q E,i G B,i I Q,f A M,l A G]),([J2,A1,A0,M1,M6,B7,P E R S,D2,P A G I],[a0,a8,a3,a5,a2,g7,d J J,wF,u6,h O E,eJ,d8,i G S,f I R,d D O,d D Q,v6,l4,y6,h5,l S M,hI,j T M,e0,l G Q,jF,g O L,t0,b J E,e K B,jM,n I J,h R K,l A I,oM]),
([A1,M6,A0,B7,M1,O5,P E R S,D2,P A G I],[a0,a1,a8,a9,a3,a5,a6,a2,g7,b M O,d B D,d J J,u6,e E D,e E E,o Q G,iI,g M O,d8,b M L,i G S,vB,n F Q,l B L,y6,h5,l S M,d E F,hI,b J T,f O B,gE,j3,z9,h B R,qJ,qA,f0,j9,i A A,uL,cM,vL,uQ,b J E,l K O,l K Q,l G Q,sE,sM,i A G,c S E,i F S,i G J,a O B,f B L,i A B,n D L,j T F]),([B5,P E R S,P I Q R,D0,A7,O4,Y7,A0,D2],[a8,a4,a3,a5,a6,g7,f6,nI,tD,o2,d8,eJ,f S F,i J Q,e E Q,y7,i J R,j T L,j J G,sE,l J O,n D L]),
([P E R S,G8,O5,A0,B7,M1,D2,P A G I],[a0,a1,a8,a9,a3,a5,a6,a2,g7,b1,iI,g M O,h1,d8,d6,e L S,b B Q,l B L,l4,y6,h5,l S M,n F J,b B O,z9,lJ,g S O,h B R,g K K,d E F,j9,f0,uL,vL,n I J,g O K,zR,e2,o Q J,o Q I,a R D,j A K,i A B,uQ,i G J,b J E,l K Q,l G Q,sM,c S E,i A G]),([A1,V0,O5,A0,D9,Y8,R6,U8,M7],[i A B,f B L,i A A,n D L,cM,j T I]),
([D2,O5,A0,B7,M1,P A G I,P B G I],[a0,a1,a8,a9,a4,a3,a5,a6,a2,g7,b1,vD,iI,g M O,d8,d6,e L R,e L S,m5,o Q K,b B Q,l B L,v6,y6,y1,h5,n F J,n F Q,hI,l S I,b B O,l S F,e0,g M Q,z9,lJ,g K K,j9,d E F,e G J,f0,qJ,l S A,uL,d D S,vL,i A K,j A J,b J L,uQ,b J J,l K O,l K Q,l G Q,sE,sM,uA,i A G,eJ,c S E,i G J,o Q L,o2,y7,i J Q,i J R,n D L,xT,l J M]),([B1,A0],[a0,a1,a8,a9,a3,b0,a5,a6,a2,g7,o O T,o Q A,o Q F,b1,h1,oB,d8,iI,u1,vB,d6,e L S,g O I,l B K,b B G,v6,l4,y6,h5,n F J,e0,lJ,h B R,x0,j9,f0,n3,d B I,z5,h6,e Q T,cQ,vL,n I J,o Q M,mB,jE,lL,l K Q,jM,g G D,o G J,o M E,t1,wF,h M O,u4,g R E,i J G,x4,j M D]),
([B7,D0,A0,A4,B5],[a0,a1,a8,a3,b0,a7,a5,a6,a2,g7,o Q O,u1,iI,g M E,h1,d8,j0,g O R,g O S,l B L,aR,y6,u2,h5,w7,f2,e S O,e S Q,g O J,g O T,iS,g F R,h D J,l S L,d B J,m1,aK,t1,wR,dF,xK,h M O,h Q B,h M S,u4,aJ,f F A,x4,j B T,i S L,g R J,j M G]),([P E F I,P E R S,B5,R6,F7,A0,D0,D8],[a0,a1,a8,a3,a7,a6,a2,g7,o Q O,e D L,l B L,b K T,d8,g A T,g O R,g O S,aR,b B L,g O M,y6,u2,h5,f4,e S O,j0,n9,g O T,iS,f F A,f2,v5,m1,aK,h R L,h D J,b S J,h Q B,u4,dF,xK,aJ,x4,i S L,j B T,j M G,g R J]),
([Y1,Y5,O3,S6,B2,M3,F7,R6,N B E R,J1,M8],[dF,xK,j B T,i S L,g R J,j M G]),([E2,B2,A0,F7,R6,J1,B5,K8,S8,B4,S2,P E R S],[a0,a1,a8,a4,a3,a7,a2,g7,o Q O,a A Q,f F A,c1,fS,e5,x6,j0,d8,f I R,a K E,o5,eI,f5,f2,v6,l4,y6,l S M,b S I,lD,x4,e0,a Q F,j K T,e G J,e J R,j M T,m O L,n E Q,e O A,zL,x0,g S A,vK,rR,o Q S,c I T,h D J,gF,i K R,j M G]),
([B2,J1,A0,D8,F7,R6,S2,B5,P E R S,D0],[a0,a3,a7,a6,a2,g7,o Q A,o Q R,e5,d8,v6,l4,u2,h5,e0,yO,uM,zG,x0,q0,v5,m1,b S J,o Q T,f4,a J J,g B F,g G D,t0]),([E4,P A G I,A7,D0,A0],[a0,a8,a4,a3,a7,a6,q7,o Q O,h O M,c4,d8,m1,v6,l4,u2,h5,e0,m E S,q0,yO,uM,zG,iO,l K K,m8,g3,m Q T]),
([N E R S,B2,A0,S2,B4,B5,F7],[a0,a8,a3,a7,a6,a2,g7,o Q O,bG,e5,l S B,d8,e L L,v6,y6,h5,c L A,e0,yO,fG,uM,n8,l S K,e O A,aR,l S D,j K T,x4,eI,o D T,a J J,g B F,g G D,dI]),([P A G I,S2,A0,D8,F7,B5,D0],[a0,a1,a8,a4,a3,a7,a6,a2,g7,o Q O,h M O,uR,l3,d8,bJ,v6,l4,y6,u2,h5,o R B,e0,yO,uM,zG,x0,vK,q0,e S Q,m1,o R D,f I R,o Q R,o R A,j T T,c E E,l A D,m J G,m T L,c E B,hL,g S A,g B F,n A S,f4,eI,f F A,x4,i S J,j L Q])
]
private def rsD22 : List (List Lit × List Cid) := [
([N A G I,A7,A0,B5,D0],[a0,a1,a8,a4,a3,b0,a7,a5,a6,a2,g7,o Q O,d B J,b1,d8,i3,v6,l4,u2,h5,zI,e0,q0,yO,uM,zG,x0,h E D,h F F,l K K,c4,e O J,g9,wO,m Q Q,h O K,g3]),([Y1,Y7,B3,B4,L3,N I M Q,K8,F7,B2,U0,M8],[a8,a3,l L M,xK,dF,l L B,b T Q,d R I,j B T,e J T,aJ,h M I,h O Q,i L G,f F O]),
([F7,D0,A0,B5,V4,D8],[a0,a1,a8,a4,a3,a7,a6,a2,g7,o Q O,l7,uR,d K Q,d8,cO,bJ,v6,l4,y6,u2,h5,n J E,o R F,e0,h A J,yO,o R B,o R E,f5,f2,e S J,uM,h8,l K T,b I R,zG,m T Q,aR,iJ,c G J,l L E,xT,l I K,vK,q0,m E O,gA,rR,qO,m1,l L D,l L Q,j K T,x4,eI,x6,g B I,o R G,g J B,n D R,i L O,d R K]),([E1,W0,A4,G8,A0],[a0,a6,a2,f S K,rG,f2,n D R,g J B,m G A,i L J]),
([P B K M,K8,A9,N E J M,B4,E9,A7,O3,P J M Q,A8],[a8,a7,xD,f G E,a L F,zF,f F Q,j B I,h O Q,aJ]),([W4,B2,S8,B4,N B E I,B5,K8],[a2,lD,aJ,eI,h M I,x6]),
([D0,A4,A0,B5],[a0,a8,a4,a3,a7,a5,a6,a2,g7,o Q O,o Q Q,w6,h1,b K T,d8,f S J,l3,cI,v6,l4,y6,e R S,u2,h5,a L R,e0,h G T,yO,o R I,n9,l1,uM,m5,tM,f S O,rG,f T B,wR,j A A,o G J,f S S,zG,n8,vK,q0,t0,m T L,dO,g F R,c9,jF,f T F,gA,rR,v5,qO,m1,aR,m E O,qS,e G J,fS,n D L,sE,o R J,dF,xK,m O D,f T A,m D J,l L T,o R K,i L R,o R L,i L M,j B D,j B I,x4,l L I,zF,j L L,f G K,i S T]),([M7,V8,D7,O3,P F M Q,B3,N G K M],[a4,j D I,j B E,i G T,g D M]),
([N B E G,P B D L,P D L M,O2,V1,N A F K,A7,F4,P F S T,P J M R,N E F R,N E G I,J8],[a0,a1,c R M,h3,nK,h S F,i G I,i K M,l K G,l O R,i5]),([A4,B5,A0],[a0,a1,a8,a4,a3,b0,a7,a5,a2,g7,o Q O,o R M,b1,h3,c1,f S G,oB,b K T,d8,h E F,h E G,h E I,m A J,o5,fA,e S D,u2,h5,d6,e S O,e S Q,b O S,e5,w4,h E J,h G I,f O R,g I A,h G J,h G T,sQ,m F I,c M T,b O R,v9,c4,c J S,m R A,d M S,nJ,n9,m S B,bJ,w5,h K O,i7,dB,o R O,e D E,xK,jS,a T R,hL,d A A,a T Q,i G F,h O A,c R G,g D L,g E D,f F G,l B R,o R Q,h S D,i I L,h M R,bB,i L F,h F Q,o1]),
([B5,A0],[a1,a8,a4,a3,a7,a5,a6,g7,o Q O,o R R,o2,d8,f6,nI,h5,i T M,eJ,j E B,l B L,g A L,i I B]),([D7,I4,A0],[a8,a3,a7,a5,a6,g7,o Q O,o R S,d8,o5,f B E,v6,l4,u2,h5,m1,e0,yO,g O T,m E S,uM,iI,zG,i6,iO]),
([M7,A4,A1,F1,R8,B3,N F K M,L6],[j D E,j B O,h R G,f M K]),([J8,S2,A0,B2,A7,S8],[a0,a2,o R S,h8,jG,a E E,f K A,jM,t0]),
([S2,S8,P B G I,A0,A7,N F K M,B2,K8],[a0,a1,a8,a4,a3,a7,a5,a6,a2,g7,o Q O,o R S,h8,o S B,c1,oJ,fS,e J O,m A I,j0,d8,e T S,b K J,w7,f2,v6,l4,y6,h5,e0,yO,e J R,uM,n E Q,x0,vK,q0,rR,e S Q,rO,j B O,j D M,o S A,iS,h D J,l S K,vD,a E E,h R K,xK,f A M,h M L,j T O,l A D,c S M,m D J,dF,l A J,i K F]),([M7,A2,A0,D0,P J L R,B2,U0,G0,J2],[a0,a3,a7,a6,a2,g7,o Q O,o R S,e5,j0,l K T,d8,j B J,f5,f2,t0,l4,y6,b I R,mB,n F O,j B O,b Q L,uD,m E R,l S Q,rR,n D L,l L T,sE,m D J,l L B,xK,f R A,l T G,i B Q,jD])
]
private def rsD23 : List (List Lit × List Cid) := [
([S8,M3,B2,A0,D0,A7,N F K M],[a0,a8,a4,a3,a7,a5,a6,a2,g7,o Q O,o R S,c S T,oJ,fS,m A I,j0,d8,dK,j3,b K J,c B D,f2,v6,l4,u2,h5,n J E,x6,e0,yO,a J D,uM,a J B,zG,x0,q0,v5,rE,d J Q,b S J,e G G,o S D,b I R,l L M,nS,m F R,o S E,rO,hF,jG,tI,o L I,dF,xK,j B T,f K F]),([I4,A7,A0],[a0,a8,a4,a3,a7,a5,a6,a2,g7,o Q O,o R S,o R T,d8,o5,v6,l4,y6,u2,h5,n7,e0,zD,h A J,yO,c4,m A I,f2,uM,zG,x0,vK,q0,rR,v5,d B J,d J Q,b S J,lI,o S F,g O S,aR,iS,g J M,h D J,l S K,aK,gE,dF,xK,h Q A,h O E,eJ,j D D,j D L,c S M,f I R,h R G,h R K,d D Q,vD,i K F,j T O,l A J,m D J]),
([D0,F5,A1,N A F J,I7,E3],[a0,a1,b0,n7,m1,zE,q0,g9,h F G]),([V8,B3,A8,A1,F9,I7,R3,B9],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b1,yI,h3,c1,d D E,g4,wM,f7,yO,e5,i3,t8,b O R,gJ,c4,a E Q,e S J,j6,h Q F,h E D,e O J,o S I,h E J,rO,j B E,f L D,l M R,h O J,h Q Q,lE,c S R,j Q A,i K G]),
([A0],[a3,a7,a6,a2,g7,o Q O,o R S,d8,v6,l4,u2,h5,e0,yO,uM,zG,o S J,c9,o S G]),([M7,N D E M,D0,P J L Q,O3,B2,A2,A1,B3,L5],[a3,a2,b3,j B O,b5,vR,l O T,l R A,n B T,j K J,cB]),
([O3,A2,K0,D0,A1,B3,F1],[a0,a1,a8,a4,a3,a6,a2,b3,v5,m1,sB,c D O,b1,b5,x2,c4,d6,f Q S,g I T,h D G,x6,i B Q,i L T,aR,nS,d I B,m D G,o S L,rO,hF,jG,tI,f K B,sR,n D D,d R J]),([R4,P J M Q,P B G I,A1,A2,P D F K,B9,B2],[a8,a3,b3,l I D,b5,bI,l R T,h R G,eB,vD,j M L]),
([X8,N F J M,E1,A1,A2,A9,B9,Q0,D5,K8,R7,M7,B3,P B G I,U8,A7],[a8,a7,a5,a2,b3,h R F,j D A,h R K,aK,j3,j B O,j J O,h R Q,h Q A,eJ,vJ,m A E,c S M,uA,e K I,f A Q,i K F,m F T,l B D]),([A2,B9,A1,B3,K0,D0,F1],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b3,c D J,v5,d J Q,m1,j1,e F J,o S M,c1,b5,c D B,g0,b S J,f B E,c4,n G B,h I Q,c D D,sQ,lI,e5,lT,vK,n9,c9,zD,m T L,e J J,e S O,aE,j3,c L M,cD,q5,j D D,j D L,eJ,j B I,cB,o S O,b G T,j B T,v2,tI,f A E,j D Q,a G M,d D S,rO,o S Q,iS,bI,uT,n O A,vR,l S S,l Q L,n I K,m G B,e G I]),
([I0,A8,A7,B3,P B G I],[a8,a4,a7,a6,i G B,oJ,gE,aR,g J M]),([J8,O2,B3,A7,A1,K2],[a0,a1,a7,a6,jG,h3,aR,h O T,f M J,aK]),
([K0,F1,B3,D0,A1],[a0,a1,a8,a4,a3,a7,a2,b3,c D J,d J Q,m1,j1,e F J,c1,g0,c4,n G B,e5,lT,c9,zD,m T L,o S S,c L M,q5,o S R,c O B,c3,gM,f J T,l I A,fR,o S T,jB,rO,j B O,j D E,l O L,f B A,lE,vD,j M J]),([D4,A7,A1,G2,D0,W9],[a1,a8,a4,a2,f L O,g T Q,bM,g9,c4,h O S,n7]),
([E4,P E F Q,K3,K6,B6,B3,X8,A1,D0,I7,N A E J],[a8,a4,a3,b0,a7,a5,a6,b3,a E B,c4,u1,h1,b5,rM,n7,o S I,m0,i6,a E E,f L J,m8,m L O,m M I,q5,e S K,m Q M,n G A,e7]),([E1,B2,V7,P F J Q,K3,B6,B4,Q8,A1,M6,L4,E0,A2,P K M S,P E K M,K6],[a0,a8,a3,a7,a2,b3,c J T,l R R,o8,e5,fF,lT,eB,zD,m T M,j M J,j M T,xS,fO,qE,vJ,f B A,e S K,j D B,n G A,dS,aO,j G A,n A R,d F S])
]
private def rsD24 : List (List Lit × List Cid) := [
([A7,P E K M,B3,V7,A1,D0,I7],[a0,a1,a8,a4,a3,a7,a5,a6,b3,g1,w6,u7,b5,c J E,w4,o T A,g K G,g O T,m E A,m E S,q0,a Q I,iI,oJ,c G G,fA,h D S,bB,c B G,o T B,c G D,l8,e L E,mD,f2,e K S,l S O,o8,f A M,iS,l G D,aK,o T D,a E D,g R D,g R R,i6,n7,o T E,q5,c L O,n A A,l O L,j M T,a Q F]),([E8],[a1,a4,a2,bJ,c9,v9,e5]),
([B3,F0,A1,D8,E3,D6,I3],[a0,a1,a4,a3,a5,a6,b3,b9,vK,b1,l7,h E G,m L R,b5,i3,n7,cO,h A O,j6,i6,n A E,f L J,l F E]),([U3,Q9,E4,G3,E5,Q8,E2,O5,F0],[a0,a1,a8,a9,a4,a3,b0,a5,b3,b1,qT,c1,m M F,g5,n5,c4,w1,m L F,g4,m M B,b L A,u9,o9,f D A,f K L,f K O,m L T,x1,iG,mR,fJ,m B O,gI]),
([N E F Q,E0,A1,E3,M4,N L Q R,V7,M7,O1,Q8,G2,O0],[a0,a1,a9,a4,a3,b0,a2,b3,b9,b E B,l0,c G A,c1,a M Q,c T D,j I O,j I Q,oB,l F R,g4,j E J,j I T,dK,c D S,cM,h7,f O L,h G F,n A G,a E Q,d M S,iG,h S D,h K E,tQ,h F Q,d I O,n R R,l F I,zE,g9]),([Q9,P E F Q,E4,G3,E5,Q8,E2,O5,F0],[b3,o T J,e S F,f L J]),
([G6,N B D K,P B I L,K3,A1,A2,P E F Q,E3,E0,I8,L9,P F K L,O5,B1],[a0,a1,a9,a4,a3,b0,a5,b3,u9,oG,cF,b1,c1,iG,m L F,h E M,m S F,g S B,h K E,h5,dB,gI,m A B,oK,f A Q,h F Q,l B G,h7,i M D]),([B6,U8,O5,I6,A1,A2,E0,P E F Q,I8,F0,B1],[a0,a1,a3,b0,a7,a5,b3,tJ,b1,m L F,b5,n G D,d6,g L O,l R J,h F O,n F K,eB,oK,m A B,j O E,f A Q,m S O,l B A]),
([E0,V7,O5,B1,F0,E4,A1,O1,O0],[a0,a1,a8,a9,a4,a3,b0,a5,a2,b3,b9,sJ,c G A,yI,vQ,d D D,g5,d L G,c4,w1,u1,oB,b5,dK,fR,h6,l7,h G G,h A O,h J I,o T K,o T L,i6,h O I,h O J,u9,d F F,uI,c S Q,m L F,o T O,l R J,z1,eB,oG,iG,j O I,j O O,iB,m T B,qE,d A M,h Q Q,o T M]),([I8,P E F Q,A1,I3,B1,E4,O1,F8,O5,N G K L],[a0,a1,a8,a9,a4,a3,b0,a5,b3,n8,d K L,c3,b1,c1,d D D,c4,b5,eA,u9,m E F,m L F,m S J,q1,f L J,g4,dB,h O J,h Q Q,oK,d F E,c S Q,h F M,h G D,d6,sA,h J T,m A B,iG,f A Q,h K E,l B G,gI,i M D,h F Q,h7]),
([P G J L,I4,Q9,Q0,A6,Y4,N G J O,I5,W9,L1,Y8],[a0,a1,l I Q,i A M,b1,g1,d T M,hO,m O T,n I A,f K S]),([P E F Q,F8,A1,O5,P J M R,F0,I3,O1,E4],[a0,a1,a8,a9,a4,a3,b0,a5,a2,b3,n8,t6,c3,vK,b1,c1,vQ,g5,n5,dO,d L I,c4,w1,u1,oB,b5,eA,dK,b L A,h6,c G I,l7,h G F,w9,o T R,i0,a B D,i6,a B B,f L J,b O K,b Q K,m L F,m L K,m M B,sA,b Q G,b Q L,d L Q,o9,d M Q,aQ,m E L,a E E,m K A,h7,bI,iG,m F B,gI,tR,o T S,mR,zE,x1,a E R,i A D,f Q E,qF]),
([J6,X5,E4,A1,A6,I7,O1,I3],[a0,a1,a8,a4,a5,c1,vQ,g5,c4,m E F,dK,m F A,m F B,u9,mR,e I K,zE,x1,tR,a E R,i A D,f Q E,qF]),([D7,P B D L,A1,I7,I5,W9,N A F K,N L O R,N E J L,N B E J],[a1,a2,i J A,a E Q,d T S,zE,l I T,g9,h T A,h S I]),
([X5,F8,O1,N G K L,A1,I7,N E F Q,A6,E4,I3],[a0,a1,a8,a9,a4,a3,b0,a7,b3,b9,q A A,c3,q0,b1,c1,l G B,vQ,c4,j I Q,j J E,u1,b5,b E B,eA,c B F,dK,l7,f O S,g4,m8,h A M,i0,bB,h S F,h K E,h K K,j J B,d G Q,e I K,e B G,h T F,q9,l F T,bI,j7,q A B,a I G,u9,dB,m S F]),([V7,I9,A1,E4,O0,O5,P J M R,F0],[a0,a1,a8,a9,a4,a3,b0,a5,a6,a2,b3,e9,gD,b1,c1,vQ,g5,dO,c4,w1,u1,h1,oB,i3,dK,l7,o T I,h G F,j6,sJ,o T Q,h E A,o T T,c A L,l0,j I Q,i0,j E J,cM,h7,c B L,f0,zS,h5,iG,q A D,h F Q,gI,tR,h G Q,h K E,b6,g4,i A E,b D S,b D T,b E B,iB,m B Q,m E L,n R G,c T L,d I Q,o T S])
]
private def rsD25 : List (List Lit × List Cid) := [
([Y1,E4,A1],[a0,a1,a8,a9,a4,a3,b0,a5,a2,b3,b1,h3,vQ,g5,n5,dO,c4,u1,e R E,e R Q,q5,b5,i3,dK,m J A,w1,cR,j6,hS,h E A,e9,gD,q A E,c A L,o T I,bA,h Q F,i G F,i0,h6,a E Q,a E R,f O F,f D I,f O L,d6,g4,o O E,b D S,f D A,zS,aQ,m E L,iG,h7,f O J,q A A,d T M,f B G]),([A6,L7,M8,P G J L,L1,Q9,Y4,M4,R4,G5],[a0,a1,a9,a4,a3,b0,a7,b3,tK,b1,c1,b5,tR,h K E,fJ,g4,h F G,a E E,f K J,f K O,c3,m A K,m E L,bI,d6,zM,fI,o T S,q2,h5,yM]),
([J6,A8,V1,P G J L,M4,Q9,R4,M8,G1,G0,L7],[a0,a1,a9,a3,b0,a7,b3,yM,b1,m F E,b5,i5,m A K,m E K,y8,aE,h L J]),([I4,O2,P G J L,Q8,Q9],[a0,a1,a9,b0,a7,f K O,b1,f K J,n E S,m A K,d6]),
([I7,Q9,A1,P G J L,A4,V1,M4,R4,M8,G0,E1,L1,Y4],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,b3,tK,b1,h3,c1,w6,h F Q,b5,h F D,h E J,c B I,gI,w7,i0,q A G,c O D,c O K,e K I,c O A,q A I,q A J,g4,m8,t8,sT,m K J,h K L,a E Q,d6,f L E,h Q F,h F M,rO,e3,j B E]),([V8,A6,M8,P G J L,E1],[a0,a1,a9,a4,a3,b0,a7,b1,g4,m8,h K B,h K K,nD,q2,b T M,h F L,h F R,o8]),
([D7,P G J L,M8,E1,A1,R4,Y4,D8,G4],[a0,a1,a4,a3,b0,a7,b3,a B D,f B G,i6,lB,tK,b1,fA,cI,a B B,h F D,q A K,f2,eT,e L T,c M F,xS,m B O,hO,q A L,m F L,b D S,f K L,f L F,n E J]),([I4,V5,R4,I6,X0,M8,E1,P G J L],[a0,a1,a9,a3,b0,a7,a5,b3,tK,b1,e R K,h F D,f2,g S I,m A K,d6,y8,nD,h L J,w1,n E T,aE,h F G,c3,q1,b Q B,m2,m E K,iB,c F O,g0,zJ,yM,fI,e I R]),
([P G J L,E4,A1],[a0,a1,a8,a9,a4,a3,b0,a7,a5,b3,q A F,tK,b1,yI,w6,d D D,n5,dO,c4,u1,i T Q,b5,h F D,f5,w7,q A M,u9,j2,d E O,h F A,q A O,g4,m8,dB,q A L,h K B,h K L,a I G,d F B,c O D,c O K,zJ,xS,nD,aE,h F T,c O A,m L G,h E K,h F M,d G K,e3,j J A,f L J,l R J,h O J,h Q Q,eB,c S R,j Q A,i K G]),([K2,P F Q R,A1,K6,K5,M2,N A F J,O7,V8,E4],[a0,a1,a8,a9,a4,b0,b9,d A M,h O I,q A F,q A Q,d K K,e K T,d D D,c4,u1,uI,h K B,a I K,i6,o K K,n7,oK,dB,m S B,m S Q,e Q B,l B A,gQ,f A Q,m A D]),
([X0,N A F K,W9,A1,J1,N E F Q,I9,N E F M,G5,N B E G,M2,N L Q R],[a0,a1,a4,a3,a7,a5,a2,b3,b9,uE,c L M,m T D,c M E,h3,c T B,d M I,xM,a E Q,q5,e T D,c J M,h A K,dK,l F G,m D R,m2,h Q F,c K A,g2,b D O,b E B,c J T,h E J,q A R,rO,a B J,j B E,f F J,e3,i Q O,j J D,rA,d G M,a I J,h T A,zE,h S I,g9]),([V8,G5,A1,M2,A8,K6,K5,O7,E4,F1],[a0,a1,a8,a9,a4,a3,b0,a7,a2,b3,b9,q A F,q A Q,e A K,c1,g1,vQ,g4,m8,wM,c4,u1,b5,dK,f O Q,sT,h K B,m M G,b O R,l7,h K F,h K L,a E Q,h S F,l1,bB,h Q F,q A R,a J O,f L D,f L J,j B F,q A S,j2,d I M,zE,h Q G,dT,g9,m0,g T T,m T M,b S J,rO,d A S,j B E,rA,e3]),
([D7,B1,F1,A8,E4,A1,G5,I4,K5],[a4,a3,b0,b3,q A Q,v9,vQ,g5,u1,b5,dK,i6,f K R,m K E,o1,hD,h O S,zE,x1,a E R,o O E,l1,f L R,i D F,e3,f Q S]),([B1,K5,A1,M2,D5,E4,I4,F1,G5],[a0,a1,a8,a9,a4,a3,a7,a5,b3,q A Q,d D D,c4,xM,h2,b5,q B A,j2,oK,m2,m J K,m L G,b E B,q1,f K R,l R I,c3,z1,h O I,eB,tJ,uI,j O E,n F K,m S Q,m A B,l B A,f A Q]),
([B0,E4,A1],[a8,a4,a3,b0,a7,a5,a6,b3,b9,q A F,c4,u1,zJ,e S E,xS,iG,c O D,c J L,w2,h2,h A K,c J O,w4,c J T,q A T,zD,q B B,m A J,n7,m1,i6,m J S,f K R]),([D5,N K S T,F1,I4,Q9,A1,N A F J,D0,E3,A6,R4],[a8,a3,b0,a7,a5,f K K,n7,h J K,n F B,m A I,zE,f K O,o S I,i5,u2,m E K,n I B,aE])
]
private def rsD26 : List (List Lit × List Cid) := [
([G6,K3,R4,E1,Q9,A1,D7,I4,A8,B6,M8],[b0,e S K,q2,f O I,h F R,yM,zE,b E B,f K O,d T L,n G A,m Q I,e7]),([A8,I4,Y4,A6,Q9,A1,E3,R4,D6,E1,W9,B3],[a0,a1,a8,a3,b0,a7,a5,a6,o5,b1,x7,f K J,yO,n7,lA,c J J,m A I,d6,f K L,m B K,m G Q,i0,q B F,f Q R,n F B,i D G,f K O,zE,q B E,m E L,f K S,d T M,m O T]),
([I4,B3,A1,W9,E1,Y4,A6,E3,R4,D6,D8],[a4,a3,a7,a6,o5,d K Q,h I F,rM,n7,lA,jK,i6,m I O,f K J,q B G,m G O,o8,m B R,b D S,f K L,f L F,n E J]),([B8,Q9,E1,O0,A1,D7,D0,W9,J7,D6,B3],[a0,a1,a7,b9,f O E,mD,zE,o T B,g9,g T O,l D O,f2,f L F,n E J]),
([I1,Q9,P F Q S,W9,M9,K3,W8],[a0,n G A,eO,e7,l F I]),([D0,G6,A1,E3,W9,V4,P F K M,E1,R4,O0,D6,B3,D8],[a0,a1,a8,a4,a3,a7,a6,a2,b9,n7,b1,w6,l7,l3,nB,h I F,b F G,b F M,i6,i3,cO,dK,e I I,j6,q B J,g T J,o8,e S K,e O D,f O R,h A E,h A J,h K J,c J J,a E Q,h S B,h S E,f2,o T B,zE,a T F,m Q M,l8,g9,t9,q B K,g T R,o S I,f0,e T A,j4,e7,b F F,l F O]),
([B3,D8,A1,X5,R4,E3,V4,E1,D6,A6,Y4],[a0,a1,a4,a3,a7,a5,b3,b9,b1,h3,y9,l7,b5,i3,bB,j6,q B I,h D T,g4,m8,n9,m J B,h K K,q2,q B L,h E F,o8,f O I,f O R,h A B,h A J,h Q F,m S B,h S I,dB,a T B,oK,j D G,t9,i6,d F O,m L E,f L J,j J F,l F O,d G R,i B E]),([B6,D7,E4,A1,Q9],[a0,a1,a8,a4,a3,b0,a7,q A F,q A Q,q B D,e D L,f B E,g5,n5,dO,u1,l1,i T O,q B M,cA,cF,h7,f Q R,h K K,n F B,i D G,m8,zE,f K O,hD,m F B]),
([A8,D7,A1,X5,R4,P J M O,B8,D6],[f O I,h I T,zE,mR]),([N A F J,R9,Q9,D6,B1,I3,E1,X5,A1,D7],[a0,a1,a8,a4,a3,a5,b3,zE,h3,g0,mR,d T J,i T T,h Q F,h J E,m F M,lB,c E F,f B B,c E D,uO,a M L,d F S,m Q G,zQ,j E K,b E L,f L F,e7,e T G]),
([D7,Q9,A1,E4],[a0,a1,a8,a9,a4,a3,b0,q A F,q A Q,q B D,q B O,b1,e D L,f B E,vQ,g5,n5,dO,u1,fI,i T O,dK,nB,q B M,mL,e3,q2,q B Q,q B R,a E R,f O E,mR,e I I,x1,f Q D,f Q M,n6,i A D]),([R9,V0,Q9,O0,V9,I6],[a0,a1,a4,a3,a5,y9,g0,j E K,iB,l0,f L F,e T G,n E G,e7,f K L,m Q K,g4]),
([V8,A8,A6,B1],[a9,a4,a7,g4,m8,sT,h K K,cF]),([B6,I4,Q9,F1,A6,B1,X0,D6,I7],[a0,a1,a4,a3,b0,a7,a5,f K K,cF,b1,m B D,f Q R,n F B,d6,i D E,f K O,m A K,qF,m2,m F A,m F B,y1,e3,e I K,n I B,m Q A,f K S]),
([Q9,E4,A1],[a0,a1,a8,a9,a4,a3,b0,a7,a5,b3,q A F,q A Q,q B D,q B S,b1,e D L,g5,n5,dO,c4,u1,i T O,bA,u9,j2,yK,q B M,h E S,m I M,mL,c E A,d F S,uO,q B T,x7,h E M,q D A,c D K,h7,q D B,h I T,fI,e I I,q2,n E T,yM,f K O]),([B8,I4,A1,A2,I7,E1,R4,A8,N B D J,D9,M8,D6,A6],[a0,a1,a9,a3,b3,h I T,b1,uI,c1,fI,b5,oM,nD,q2,e Q S,n E T,g R I,yM,q A Q,q1,l R G,c3,eB,l A T,j O R,f A Q,e I K,l T T,n G G])
]
private def rsD27 : List (List Lit × List Cid) := [
([Q8,K0,A6,D6,D5,N B D J,J7,B1,A1,A2,K6,I4],[a3,a7,b3,b E B,vJ,n F B,b5,b E A,g S L,q1,jB,y4,t4,e3,d G G,h J D,h J G,n J D,bT]),([A8,N B D J,A6,Y4,A1,A2,B1,X0,D6,E1,R4,M8,I6],[a0,a3,a7,a5,a2,b3,q D A,x7,h E M,h E T,sQ,b5,c B K,c D K,o0,f2,i0,h7,q A O,q D E,l1,cF,f Q R,vJ,q D F,i B Q,m2,m F A,m F B,y1,e3,d G G,n I B,i D B,t4,vR,uD,l R A,l S R,j K L,m O T,d A I]),
([J7,E0,A1,A2,O0,W3,E1,D4,I4,D6,V0,N B D J,B1,B8],[a0,a1,a7,l0,h J E,uI,y9,b E M,e Q B,f A I,j I E,j I F,f2,d G I,m O R,m Q G,b E E,b F A,eB,j O O,n E G,n F G,g T F,m A A,n F T,f A Q,l A T]),([I4,R9,P F K O,E1,A1,A2,O0,W3,D6,V0,N B D J,B1,A6],[a0,a1,a9,a3,e O L,qE,b1,uI,eA,l8,c3,q D I,nD,w1,n E T,g L L,g L Q,e T G]),
([E4,A1],[a0,a1,a8,a9,a4,a3,b0,a7,a5,b3,q A F,q A Q,q B D,q D D,b1,h3,e D L,y9,d D D,g5,n5,dO,c4,u1,h O I,h O L,i T O,i6,uI,q B M,u9,j2,yK,oK,mL,h E S,m I M,q D G,c E A,cE,g0,uO,j E K,iB,l0,q D J,b E M,d A M,wD,dB,f A I,h K B,m Q E,m Q K,m S F,j I E,e Q B,aS,g L M,y3,b F A,eA,m R M,m R S,eB,e I B,b E R,j O O,b F B,n E G,f A Q,g T F,l A T,n F T]),([J8,Y6,D6,A1,R6,A5,A6,N I J O,K3],[a0,a1,a3,a6,b9,g8,b1,h3,c1,i0,h O T,f B O,aK,f M L,l E I,b A F,gI,tR,fJ,i A A,gO,lF,qJ,a T O,jG,qI,eS,d Q T,l G T]),
([Q9,A6,B2,D6],[a0,a1,f K E,gO,b1,c1,gI,tR]),([P D I O,S9,R6,D6,A1,F8,N D J L],[a0,a3,b3,g8,j L T,j M F,c3,b5,h R K,l I B,bI]),
([S0,I8,A1,R6,A6,V7,D6,N J L O,M7],[a0,a1,a3,a5,a2,g8,b1,c1,g1,b D E,gI,tR,g S T,fJ,i A B,m D B,fF,a R D,u9,f0,j G B,h5,x2,q D O,d F T,mE,xB,nR,j A T,j L R,n I A,cB]),([P A E K,N D M O,A8,A1,P G I R,A6,D6,B9],[a0,a1,a9,a3,a7,a5,b3,g8,b1,iS,b5,q D M,nS,bI,d6,fI,d G R,m I J,i B B,l I J]),
([M1,N D M O,N B D L,A6,N D J M],[a9,b A E,f9,d G M,d G R,fI]),([J7,G5,A6,B2,D6],[a7,dA,nS,c L M,vJ]),
([D7,S1,B1,A1,K2],[a8,a5,i6,f B E,j9,h6]),([P E K M,A8,J6,G6,A1,D6,S1,E9],[a8,a7,a5,g8,f I A,iS,m F E,j A K,h T K,m A I,q2,g R I,f1,i B L,h R G,d G R,j L I]),
([X8,P D F K,D6,S1,A1,N F J M,A2],[h R G,h R F,f1,j A K]),([P D M O,A2,A1,A8,D6,B9,S1,N F J M,N D E L],[a0,a1,a3,b3,b9,g8,j K G,b1,b5,h8,q1,j L I,q E D,bI,j K B,l I B,vR,hO,l Q S])
]
private def rsD28 : List (List Lit × List Cid) := [
([E3,G6,A1,A6,D6,B9,S1,Y8,N F L O,B1],[a0,a1,a4,a3,a5,b3,b9,g8,h6,b1,c1,b5,h8,gO,j9,mL,b O O,q1,q E A,l3,m4,q2,u9,yK,h T R,iB,g0,g R I,q E B,q E E,d G R,q D R,yL]),([N D M O,N B D L,M1,A6,P J M O],[q D S,b A I,b A J]),
([I0,P F M O,B2,N A F I,A6,D6,K0,B9,S1],[a0,a1,a8,a4,a3,a5,a6,b3,b9,m9,g1,m4,oJ,d D G,b5,j9,g J R,v5,d J Q,vE,l I J,x2,i G B,cB,h5,l G T,n I A,h4,lK,mE]),([N F J M,M7,B4,S7,A6,S1,D6,A1,X8,P D M O,B9,Y8,K0,G6],[a0,a4,a3,a6,a2,b3,g8,d A T,h T F,h T I,h T K,wM,h T J,b5,a E S,q1,yA,q E I,a G B,h R F,q E D,q E E,eK,j F Q,j L A,h5,x2,cB,j L D,n I A,d A E,nR,mE]),
([X8,B9,A1,K0,B1,N I J R,S1,B4,A6,K3,D6,Y8,M1],[a0,a1,a8,a9,a3,a6,b3,b9,g8,h T F,h T K,b1,h3,f B E,h7,h T J,b5,h8,mL,c B F,d6,y8,h Q F,g R D,qE,q1,i0,fI,h L J,sJ,q2,aE,q E G,q E J,b O E,g R I,l E J,b O B,g R Q,g0,g J Q,q E I,q D Q,eK,d G L,z5,j L E,o S O]),([J8,A5,A1,Y6,D6,A6,N I J O,K3],[a0,a1,q D L,yI,a I K]),
([S9,A2,A1,I5,N D E L,D6,A6,N I J O,K3,R9],[a0,a1,a3,a2,g8,b1,g1,t3,h5,l I B,hO,n I A,nR,n A M,mE,e T G,q E L,d F T,j J R,j K F,vR,l Q S]),([A2,P D M O,A6,G5,B4,N E K O,I5,D6,N I J O,K3,A1],[a0,a1,a9,a3,a7,a2,b9,g8,b1,c1,i0,l E L,l I A,q D T,v4,tR,yQ,f5,c3,d6,h T R,fI,q2,b O E,q E E,q E M,x2,j F A,j F G,vR,l Q R]),
([I0,Y8,A6,N E K O,I5,F8,A1,G6,D6,V2],[a0,a1,a8,a9,a4,a3,a7,a5,a6,b9,d D K,g8,e E K,b1,g1,tF,m4,oJ,u7,l I B,qB,d E F,l E B,g O Q,l B T,hO,j9,a R D,x2,dS,z5,i A B,l G T,f0,i G B,i G J,e J T,h5,l E E,n I A,c S D,lK,i A G,mE,d J I]),([N J L O,A6,D6,A1,B1],[a0,a1,a9,a3,a2,b3,b9,g8,b1,iL,c1,b5,b D E,mL,c B I,gI,l8,c B G,tR,g S T,h D B,fJ,n F F,q D T,fF,lT,d6,c3,c A T,b Q Q,fI,q2,q E F,q E K,f M L,bI,q E Q,j3,q E O,wG,l J G,f0,j B G,dS]),
([A6,B1,D6,A1],[a0,a1,a8,a9,a3,a5,a2,b9,g8,q E R,b1,h3,h8,g R D,l E I,h7,cA,i4,nD,w1,bM,l8,b J D,f M L,g J Q,qE,b J B,aK,gE,aQ,h O T,d B I,z5,sJ,h O E,j F T,f I L,h R G,j G Q,vD]),([J7,B1,B2,D6],[a0,a3,a7,a2,b3,n0,nS,j0,b5,e3,w7,h D G]),
([P D E K,A2,A1,Y8,I9,B4,A8,B8,D6,D9,B9],[a0,a1,a6,b3,jB,vR,g8,h T R,b1,e T J,l J J,gO,l I B,j B R,hO,wJ,l Q S,j K E,cM,jG,i A A,l G S,qJ,lL,qI]),([I5,O1,A1,K2,D9,L6,K9],[j J Q,l G S,cM,jG]),
([L6,B1,A1,D6],[a0,a1,a8,a9,a3,b0,a5,a6,a2,b3,b9,g8,q E S,b1,h3,b K L,b5,h8,b D E,q E T,zJ,iG,b B I,d6,y8,xM,h2,f Q L,h A F,h B S,z1,h L J,gO,j A J,j A K,x0,q1,q E A,f0,m2,lL,j2,eK,n3,z5,wJ,vD,q F B,bI,aK,h R G,h O T,tB,cM]),([B1,D6,A1],[a0,a1,a8,a9,a4,a3,a7,a5,a6,b3,b9,g8,q E S,q F D,b1,c1,b5,b D E,q E T,e K I,zJ,xS,iG,a M F,a O F,mL,b D D,d6,y8,hJ,xM,g J L,h2,g J O,f Q L,g I O,z1,h L J,gO,g J R,g K T,g L O,aE,q E A,l J J,m2,f0,l I D,j2,o F E,q F A,wJ,m4,oJ,d D M,l G Q,l G S,a O J,sM,i A B,i A G,i G J,c S E])
]
private def rsD29 : List (List Lit × List Cid) := [
([D6,A1],[a0,a3,a7,a6,a2,b3,b9,g8,q F E,h8,j0,bR,o5,f5,w7,oA,c B D,o T A,b M J,i4,dA,nS,o8,q5,g R I,eF,q2,m T S,vJ,xS]),([O1,P E S T,A1,L4,B9,J2,X8,D9],[a0,a1,a8,a3,a7,a5,a6,a2,b3,b9,g8,cK,h3,h1,m A M,b5,aK,h8,j0,x0,h I K,h O T,q1,f5,q0,cM,m E F,aE,eT,e J O,tB,d J S,dS,xS,h R G,i G B,fO,f A Q,o S O,l A R,m B A,n D B]),
([D5,P J M O,N I M Q,D0,Q0,A1,K2,A9,A6,L6],[a3,a7,a5,a6,a2,b9,g8,h B L,n D B,h2,h1,gE,nR,x7,l B S,n I B,i6,wJ,n7,j B G]),([A2,N A D F,A8,P B G M,G6,D0,N B D J,B9,P J M O,A1,P E S T,P E Q S],[a0,a6,a2,g8,eB,x0,j O S,f0,dS,i K E,xJ,yE,wT,m I K,j M S]),
([N F J M,P E Q S,A8,B3,B9,A1,P E S T,X8,L6,K2],[a0,a8,a3,a7,a5,a6,a2,b3,b9,g8,eA,x7,m A G,bR,b M A,b5,aK,gE,h8,x0,c J L,o T A,b K G,q1,f0,m B B,q0,b K Q,m E Q,q F G,eT,e J O,u2,xS,b T R,q F I,d K I,t9,dS,a L D,a T B,h O S,n7,j B L,j B S,j D K,b I R,h R Q,h R K,mJ,q F J,i G B,xJ,yE,h O D,wT,m I K,f I M,j M S]),([B9,K2,A1,L6,A8,B3,X4],[a0,a1,a3,a7,a5,a6,a2,b3,b9,g8,cK,h3,eA,x7,h1,bR,sQ,b5,gE,h8,x0,w2,b K G,f5,c K O,bI,l R T,q1,o5,f0,c K L,aK,b Q B,m E Q,o T A,lT,h O T,m E S,m T M,cM,e J O,u2,xS,b T R,m A E,q F G,q F K,g R I,q2,vJ,i B J,j B K,l D A,fO,i6,h R G,n7,j B L,j F Q,wJ,x2,n I B,j L D,nR,d A E,mE]),
([B4,A2,A8,B6,E1,L4,E0,A1,I6,L6],[a0,a1,a7,a2,b9,g8,cK,j B L,h3,x7,gM,sQ,iS,c J J,fR,f2,e K S,aK,bM,h O T,l8,o T E]),([A2,G6,E0,A8,G9,A1,K2,D0,B6,E1,L4,I6,L6],[a0,a8,a7,a5,a2,b9,sB,g8,q F M,sQ,eE,n7,f5,i G L,i6,q2,h M E,g O L,g R I,jL,t9,i L B]),
([N I M Q,E0,L6,B3,A8,A1,K2,I9],[a0,a1,a8,a4,b0,a7,a5,a2,b3,b9,m T K,g8,cK,e9,e E A,wJ,wI,x7,gM,sQ,gE,h8,z3,fF,e R E,b K G,c D E,g R R,f2,o5,c A O,e O J,o T A,n A B,xS,n F B,q F O,a F K,m4,q6,i G B,fO,g M S,l R R,xJ,j M J,d K B,f I Q,h O D]),([I6,E0,A8,B6,L4,A1,L6,D0,K2,O1],[a4,a5,b3,f M S,g M M,a D T,m4,i6,gR,n7,j O B,q F M,lE,e R E,l M T]),
([P E K M,A2,K2,E0,A8,A1,J4,B3],[a0,a1,a7,a6,a2,b3,b9,g8,cK,b S E,h3,y9,x7,iS,l G E,bR,yO,gM,sQ,x0,c J J,o T A,aK,e T L,fR,f2,e K S,c J F,bM,h O T,cO,l8,o T F,c L F,c M E,jJ,xS,q5,vJ,o T E,dS,n7,g Q D,i6,b A S]),([S4,E1,V7,N J Q S,A8,S0,B4],[a8,j O M,j M T,d F S,n A R]),
([G6,V7,L6,A1,A2,A8,B4,P F J Q,I1,B6,J4],[a0,a7,a2,b3,g8,c L O,e S J,e S K,dS,x7,q5,c J J,bM,l8,n G A,aO,q F T,eB,l R D,l R S,b8,j F D,d F S]),([A2,J4,L6,A8,A1,K2,B3,E0],[a8,a3,a7,a5,a6,a2,b3,g8,b S E,q F S,x7,yO,gM,b5,fF,l F B,aR,o T A,g R R,iI,jG,i6,n7,q G A,n F B,xS,m L S,n A B,l R J,j M T,eB]),
([K2,X4,B3,L6,A1,A8],[a0,a8,a4,a7,a6,a2,b9,g8,q F L,x7,bR,yO,sQ,gE,h8,c3,f2,o5,y4,o T A,q F Q,q F R,q G B,oJ,i G B,g Q D,d J S]),([X4,L6,B3,A1,A8],[a0,a3,a2,b3,g8,q G D,b5,f J T,h R S,c3,bI])
]
private def rsD30 : List (List Lit × List Cid) := [
([D5,Q9,B2,L4,A6],[a7,a6,a2,f Q R,f K B,sR,n D B,m B B]),([G6,I5,A8,V6,D0,L6,L5,Q4,D9],[a6,t9,dS,j B L,n7,lA,i K I,m I K,l I J]),
([L6,A8,A1,B3],[a0,a3,a7,a5,a6,a2,b3,b9,g8,q G E,x7,bR,b5,h8,c T F,d D L,fM,d Q G,l I A,l J I,c J J,b K G,o5,dK,q1,c K L,f0,aR,hB,o S R,x6,m E Q,lT,iI,m E S,q G G,m T M,u2,xS,q G F,i6,jG,q F B,n7,j B L,j F A,wJ,x2,n I B,j J R,nR,d F T,mE]),([D5,P D I O,N E K T,I5,L4,B4,A1,A2,A6,N E K S],[a8,a3,a7,a6,a2,b3,g8,l Q T,f Q R,g L T,b5,l O T,i B Q,j E E,n D B,j F I,m B B,x2,l I D,j K K,aE,l R A]),
([K2,A8,I5,N E K T,L4,A1,A6,N E K S,D0,S8],[a0,a4,a7,a5,a2,b9,g8,jG,oJ,iI,sQ,l I A,l O T,j3,i6,f5,f0,mE,n7,d F T,q G J,dS,q2,j B G,l J G]),([A8,B3,A1],[a0,a4,a3,a7,a5,a6,a2,b3,b9,g8,q G I,x7,bR,sQ,b5,h8,g J M,b K G,f5,o5,aR,o T A,c S T,oJ,dK,j3,jB,e T S,vR,uD,h S A,x6,l I A,l K T,c3,f0,m T M,f O S,xS,m E Q,q G K,a E D,q G F,t9,dS,q2,f L T,j B G,n7,lA,i K I,m I K,f L D]),
([B3,A1],[a0,a8,a9,a4,a3,a7,a5,a6,a2,b3,b9,g8,q G L,h8,j0,h2,o8,o5,f2,iG,g O Q,m B I,m B S,mD,iI,oJ,qE,f J S,bM,eA,i6,w1,c3,n7,q5,l J L,n E J,f A I,g R M,j G R,i0]),([X4,L4,G9,A6,A1,A2,Q0,P B G L,M7,F0],[a0,a9,a3,a5,a6,a2,b9,g8,cK,iE,jB,w1,h8,c D K,j F B,b I T,bM,f A I,w9,l8,j G I,j G M,i0,f M L,qE,l R S,h R K,j F T,iB,eB,h R G,j O L,d D R,fO,e J O,j M J,j M M,i M B,c3,m A E,f A Q,l B E,l B F,n I I,m G F,cQ]),
([L4,G9,A6,A2,A1,M7,Q0,P B G L,D0],[a0,a9,a3,a2,b3,b9,g8,iE,f B I,g L I,j3,e F D,a F R,c M F,j E T,w1,q G O,d0,cB,bM,l J D,j J O,w9,vR,i0,l Q O,yQ,l Q M,m G D,n I I,e K E]),([S8,A2,A1,Q0,D0,A6,S0,K2],[a0,a1,a5,a2,g8,cK,iE,sG,jG,c1,g1,oF,z5,b K G,j8,sJ,b S D,h M L,c S L,q G Q,j1,e F I,yS,fJ,nR,l O T,fF,n I A,vR,c3,rJ,f0,cB,iQ,j J O,e T G,m A E,c M J,f A Q,l A S]),
([N J L O,G4,A1,U6],[a2,cK,oL,m A Q,tI,d D O]),([K0,P E F I,R9,D0,B2,A6,U2],[a0,a1,a3,a6,a2,j1,e F I,c1,g1,h5,yS,fJ,nR,fF,n I A,rJ,cB,iQ,g Q B,e T G,c M J]),
([A2,R9,A1,D0,A6,S0,K2],[a0,a8,a9,a3,a5,a6,a2,b9,g8,iE,e J T,h5,b K T,j3,h8,oF,z5,h6,e F D,q G R,eJ,b S D,f B E,w1,q G S,d F G,g O O,bM,q G T,l8,g O T,l E F,qE,e J O,hB,f M L,j F R,j G F,aK,h R G,h R J,h Q A,d D O,sJ,c S L,q G O]),([R9,K2,A1,D0,S0,A6],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b9,g8,cK,iE,q I A,c1,e E M,e J T,t3,z5,e F D,m4,oJ,d D G,i G B,w1,gE,g J E,l8,g J Q,l E B,l E E,l E F,x2,j1,q G T,tR,fJ,d J K,l D G,g J F,a O L,c3,a O J,g J R,i A B,l G T,i G J,c S D,f F E,i A G,mE,d J I]),
([K2,A6,D0,A1,S0],[a0,a1,a9,a4,a6,a2,g8,iE,q I B,c1,g6,e F F,f0,c L G,x0,fF,n F J,fJ,j1,g O T,oJ,q G R]),([G6,D0,A1],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b3,b9,g8,cK,iE,e D L,iG,b5,h8,oF,h6,e F D,b S D,dS,f B E,w1,q I D,d F G,bM,a D E,a E D,a E E,f J O,f J T,f K B,w9,aA,m4,d K R,c3,f0,i0,dK,e T M,j3,bI,e J T,f K G,x6,hE,m A Q,yS,j1,f J Q,l J D,d I A,e J O,j E S,wA,f M B,n I I,m G F,cQ])
]
private def rsD31 : List (List Lit × List Cid) := [
([A2,U2,A1,I7,M1,B9,S5],[a3,a2,b3,b9,cK,b5,j3,wF,mM,m5,lR,l R K,hI,bI,eB,h R K,j O R,oM]),([U2,D0,A1],[a0,a9,a4,a3,a6,a2,b3,g8,cK,iE,q I E,b5,oF,u0,h2,h B S,z1,n I F,x0,c I D,q0,f0,dD,e F I,lQ,d B D,q I F,n G T,oJ,m9,f O D,g J R,n B T,vE,cB]),
([I0,D0,A1],[a0,a8,a9,a4,a3,a5,a6,a2,b3,cK,iE,q I E,q I G,tF,m4,oJ,d D F,b5,oF,u0,g6,h2,eQ,d J K,f Q L,g S Q,fI,z1,h L J,i G Q,d E F,e K I,f O A,wJ,g J R,qJ,hJ,f0,vE,l G S,i A A,l G Q,lQ,cB,sM,cM,n G T,i A G,f O D,c S E,n B T,i G J,j M E,i A B]),([D0,A1],[a0,a8,a9,a3,a5,a2,b3,b9,cK,iE,q I E,q I G,q I I,b5,oF,u0,h2,eQ,oL,j3,c G Q,fI,m A S,z1,m5,tI,o1,eJ,e K I,f O A,hI,d E F,d D Q,hJ,f0,m F O,jF,lQ,h B G,n G T,n I S,m I I,l Q K,b J Q,vR,b J O,j J J,f A Q,bI,l B B,h R K,oM]),
([N J L O,N D E S,V0,L6,A1,X8,G4],[a0,a1,a5,a2,b3,b9,cK,q I J,c1,aK,oL,e E F,m A O,a Q J,m5,tI,h O S,hI,d D Q,j2,h R K,eK,d G G,h D B,l B B,e K I,m F O]),([D2,P A B G,B6,J0,N D K Q,J6,B1,F1,I6,L6,X8,K7,M6,G4],[a3,a2,b3,cA,a O S,fO,lB,b5,b S J,h R Q,j2,lI,j B L,h D G,e3,j M Q,j O J,h S R,d K F]),
([N B D J,K7,J6,A1,X8,B6,N D K Q,L6,G4,N B F G,D9,N D J L],[a0,a1,a8,a3,a7,a5,a2,b3,b9,g8,cK,iE,q I J,j7,yI,g0,b5,aK,h R S,i I Q,a I Q,d G M,a I K,x7,h Q D,aT,d J S,a B S,h R M,a K K,d J L,q I L,a G R,h R G,iD,j L F,o K K,e3,l B T,h D G]),([B0,K4,N D K L,X8,A1,N D K Q,L6,N B F G,A2,B9,U2],[a0,a1,a3,a7,a5,a6,a2,b3,b9,q B D,iE,q I J,a O S,e A O,h1,yG,zJ,xS,iG,b5,aK,h8,j0,x0,h R S,j B A,c O S,xM,eT,h E K,h2,h O T,q1,w7,j O R,n2,f0,m2,q I F,dD,q I M,h R K,j A T,j2,o9,o K K,h O S,l B T,dT,h D G,m0,e3,g O G]),
([J4,N L O R,I7,S4,P B G L,K4,N D J L,G4,A1,X8,I8],[a1,a8,a5,a2,b9,cK,q I J,u9,aK,iD,j A T,h Q D,h R Q,h R K,j7,i I Q,a I Q,c S I,a B S,h S R,h R M,j M R,a K K,d J M]),([K4,X8,A1,L6,S4,N B F G,A2,B9,P E K T],[a0,a1,a8,a3,a7,a5,a6,a2,b3,b9,g8,cK,iE,q I J,e L L,g1,e K O,eA,h1,b5,aK,gE,h8,x0,b J O,t2,w2,n A Q,eJ,q1,f A Q,f A D,b Q B,m E E,l B I,aQ,c E O,b A M,h7,uO,m E O,q I K,j O R,q I O,mE,yS,d K G,d Q K,d T S,dT,h O S,q I Q,nL,iB,g0,dD,b J R,cF,vJ,n D B,b I D,i B K,h T F,d B L,d G Q,m A T,j L G,j B K,h R G,fO]),
([D2,E3,X4,A1,A2,B9],[a0,a3,a5,a2,b3,b9,g8,cK,jB,iJ,a Q G,b5,h8,x0,fO,mJ,a Q I,i F T,bI,q1,rJ,lE,lB,b J K,j2,q I R,m2,l A R,y1,f A Q,m A E]),([N I O Q,U2,R8,A1,A2,B6,B9,X4],[a8,a9,a3,a7,a5,a2,b3,b9,g8,iE,sB,iJ,jB,xM,lG,y1,o8,cF,f E G,mJ,zJ,bI,l T B,m A E,x7,t1,lE,vJ,f A Q,i G L,b I F,q I R,h T F,nR,d G M,n I B,l B J,e3]),
([E3,R8,A1,A2,B6,B9,X4],[a0,a1,a8,a3,b0,a5,a2,b3,b9,g8,cK,iE,iJ,jB,q I S,b1,b5,h8,x0,xR,mJ,a A T,tI,i3,bI,q1,rJ,lE,f F B,oL,a T K,a E E,aK,b J K,q I T,h R J,q I R,m2,j2,o K K,h O S,g O A,g9]),([I6,X4,A2,B9,A1],[a0,a8,a3,a7,a5,a2,b3,b9,iJ,f R S,sB,g8,cK,iE,q I J,eA,b5,j3,mJ,f E G,h8,j0,x0,nL,w2,bI,lE,t1,q1,w7,rJ,i G L,b Q B,m E F,b J K,iB,q I R,g0,nR,dD,iQ,e R D,q J A,nT,j B L,h B B,h D G,e3]),
([B4,X4,B9,A1,A2],[a0,a1,a8,a3,a5,a2,b3,b9,iJ,cK,q I J,jB,g1,e K O,f B E,b5,j3,mJ,iD,eK,bI,eJ,lE,b I L,h D D,rT,j O A,q I R,e Q J,l A R,m A E,f A Q]),([X4,B9,A1,A2],[a0,a1,a9,a3,b0,a5,a2,b3,b9,iJ,g8,iE,sB,jB,q J B,q J D,b5,mJ,h8,x0,t7,f E G,u9,bI,lE,rJ,d S F,a E E,aK,b J K,i I J,i6,h O S,q I R,g9,g O A])
]
private def rsD32 : List (List Lit × List Cid) := [
([P J K S,E3,I5,F8,J6,S7,A1,A2],[a0,a1,a8,a3,a7,a5,a6,a2,g8,cK,iE,q I J,rJ,g1,e E I,m B K,h1,f K B,nR,l O T,aQ,b I J,hB,w4,i0,iQ,vR,h7,q E A,u7,yQ,m E O,u9,j2,lI,nL,m B F,m E F,m2,uT,g0,e R D,y1,dD,n I B,m B D,e J J,g S S,j J T,h S S,d G M]),([I8,E3,A1,I5,F8,J6,S7,A2],[a0,a1,a3,a7,a5,b3,n7,u9,j2,yK,g8,cK,iE,q J F,b1,b5,aQ,iB,m2,nL,m A O,mL,h7,g0,xM,dD,zJ,cF,yS,f Q R,n D B,m I E,i B Q,m A T,l I I,sR,l I D,h S S,aE,d G Q,j K A,j K M,vR,l R A]),
([I3,B6,V6,D7,Q9,J0,J6],[a5,a6,f K T,h1,i I R,m E M,m0]),([O3,F7,B2,Q9,K4],[a0,a3,a2,b3,f J R,b5,w7,n D D,f Q S,d R J,sR]),
([B6,D7,V6,Q9,I3,J6,N D F L],[q J I,zK]),([E3,I5,O9,J6,A1,F8,S7,A2],[a0,a1,a3,a5,a6,a2,b3,g8,cK,iE,q I J,sB,q J F,q J G,g1,a Q G,h1,aQ,x6,b I J,a Q I,h7,q E A,lB,m E O,tI,qR,wF,oL,q J J,e3,q J K,n B L,iG,yS,d R R,d T S,f L B,i I R]),
([M1,D9,A6,M6],[a9,a5,u6,nL,fI,dS]),([B9,A2,A1],[a0,a1,a3,a7,a5,a2,b3,b9,sB,g8,cK,iE,q I J,q J E,b1,e D L,c1,g1,eA,b5,j3,h8,x6,x0,mL,e T M,b I J,w2,c K O,q1,j9,l I F,c K L,d G S,d G T,aQ,lT,h7,q J L,a M R,gS,nT,eK,a R T,lR,e T S,vR,e E F,m A O,m A Q,l L J,l O T,x2,e J T,uO,f0,l Q K,m F O,e K I,tR,mE,q J M,i A A,c G O,l J E,d F T,q2,e3,f Q R,l R A,i B Q,j K K]),
([B4,A6,A1,A2],[a0,a1,a2,b3,g8,cK,q I J,q J O,e D L,y9,iD,c3,e T M,j M J,l I A,a M R,lE,eB,jB,l M S,eK,uO,l R O]),([I8,W3,A5,B2,A6,S0,E3],[a0,a9,a3,a7,a5,a2,w5,u9,yK,e5,j0,iE,iB,m I M,f2,qE,g T F,l8,bM,w1,n E J,v8]),
([P E K L,J7,A1,A5,A6,E3,I3,E0],[a0,a1,a9,a3,b0,a7,a2,b9,g8,iE,b G B,c1,b I F,h8,f J T,f L R,v4,vJ,b D R,cF,h A S,g0,q J R,i6,h O S,g M S,g9]),([S0,I8,A5,A6,B2,E3],[a5,u9,q J R,m B F,gT]),
([I8,A6,A2,A1,A5],[a0,a9,a3,a7,a5,a2,b3,g8,cK,iE,q J O,q J Q,t7,c3,u9,j2,yK,q J T,gM,f J T,fF,l I A,nL,h E T,c D A,g0,aO,n F B,jB,oO,e O E,cF,e R E,bM,n D E,l8,m I B,g S O,h S S,d G O,j F F,j Q B,l R S,eB]),([A6,A5,A1,A2],[a0,a8,a7,a5,a2,b9,g8,cK,iE,q J O,q J Q,q K A,j3,j0,c3,eJ,f2,f J T,lB,y4,q E A,tI,e3,wF,q J S]),
([D7,B6,E0,I3,A1,N B F G],[a5,a6,a2,g8,cK,h M E,h1,f J T,jL,i6,i J K,g O G,m0]),([X0,K1,A2,A1,K5,O9,M2],[a0,a5,b9,g8,q J O,m S Q,m J K,h8,c3,l R I,j O E,eB])
]
private def rsD33 : List (List Lit × List Cid) := [
([R5,A2,A1],[a0,a1,a8,a9,a7,a5,a6,a2,b3,b9,sB,g8,cK,iE,q I J,q J O,c1,h1,c L B,j0,c3,b7,c L D,lS,f2,eE,fG,l I A,y4,i G L,c L A,jB,e3,q K B,zJ,xS,iG,z1,q K D,oK,q K E,j2,eK,iD,l O K,j M J,lE]),([B0,X0,B2,G3,B1,V3],[a9,a7,a2,b3,zJ,iG,m S Q,z1,lT,tJ,n G D]),
([I8,A2,A1],[a0,a9,a3,a7,a5,a6,a2,b3,g8,cK,iE,q I J,q J O,q K F,h1,j0,c3,e L L,b7,f2,fF,l R D,oK,eB,j M J,j O E,iD,u9,j2,q K G,h E T,q K A,n F T,e Q B,w1,n E T,bM,e R E,m S F,oO]),([A2,A1],[a0,a1,a8,b0,a7,a5,a2,b9,g8,cK,iE,q I J,q J O,q K I,j3,j0,c3,eJ,f2,f J T,lB,y4,i6,tI,e3,g M S,l B M,wF,g9,f L R,h O S]),
([A6,I7,P E Q S,N A D F,N B G I,P E K L,X5,B1,K8,N B F L,I4,K3],[a0,a1,a9,a3,a7,a5,b9,qE,c1,b I F,g J K,h D A,h D B,vJ,gE,d J M,d K G,cF,a L B,h B R,g0,e T G,iB,c S I,h O D,h S R,f I Q,j M R]),([A1],[a0,a1,a9,a4,a3,a7,a5,a6,a2,b3,b9,g8,cK,iE,q I J,q K J,b1,c1,y9,h1,b5,h8,j0,b L R,tF,m4,i3,b7,w7,fO,u3,g M I,g M K,l B M,j9,b R T,hI,uK,h7,uO,b I F,e O E,f M G,g J K,g O J,l R O,h D G,g K J,h R Q,a O E,i G Q,i G R,e3,l8,a K O,d J J,d J K,g O G,a K L,q K K,e J Q,zJ,iG,l O G,g M R,h A T,aT,d J L,d K F,a L A,h S R,h O D,j M Q,f I M]),
([B4,P L Q S,G1,G0,P D E K,A4,E5,M6],[a0,a4,a3,a2,b3,iD,tF,j A F,hJ,b5,f S Q,jF,e L L,n B T,f S D,m I I,l Q B]),([G8,R8,G0,A4,B1,A8,S6,J7,X7],[a3,a7,a2,b3,f J A,h Q T,b5,n B Q,f G E,e3,i L J,n D D,m D J]),
([R3,B2,M7,D8,I7,P D E Q,M6,B1,A8,J7,K7,D9,G1,E5,I4,P M O T],[a0,a4,a3,a7,a5,a2,b3,d5,l7,a M O,l3,cI,hJ,n F R,b5,jT,nF,fF,f I M,f6,n8,c3,e O A,mJ,q1,iJ,m E E,a Q B,e Q K,q K M,d7,x5,o9,aG,a D O,l I M,aD,e R D,q K O,uR,a R M,oL,a O Q,g B O,lR,f4,nM,f E E]),([O3,O6,B2,D8,P F J Q,J2,K4,F1],[a3,b3,b D O,b5,b D M,f Q S,g I T,n D D,b I A,b O F,i B T,i L O,f4]),
([F4,L1,B6,I3,B2,I4,J0,P F J Q],[a0,a3,a5,a6,a2,b3,g D I,i R I,h1,z3,b5,c3,y5,g D B,h R D,m E M,h S T,m0]),([F7,B2,B6,P D E Q,I4,B1,K4,F1,N E J L,S1,M2,N F J R,M6],[a0,a4,a7,a5,b3,b9,d5,a M B,xR,u0,tJ,j S B,qR,a M O,m J F,nT,l B M,n G D,aD,zK,a R M,x5,nM,i J F,q K R,e3,q K S,f4,i I S,eE,f E J,l I G,c3,iJ]),
([V6,I5,B6,K7,B1,P F L Q,G8,S6,A5,A8,D8],[a0,a4,a3,a7,a2,b3,d5,cA,u0,a I T,f4,d G T,l7,b5,b S J,jT,d I R,f6,tM,wR,c3,oR,f G E,y5,o F Q,i R B,jQ,zK,l I S,l I G,m0,j A F,i I R,w5]),([P A B K,L3,B6,K7,J6,B1,P F L Q,F4,P E L Q,S6,A4,A5,G0,G8,A8],[a0,a4,a3,a7,a5,a6,a2,b3,u0,tF,f G E,h1,tM,b5,o F Q,c3,jQ,y5,m E M,i Q T,i R J,m0,d Q J,j A F,i R R,x5,h S J]),
([B2,B1,B6,A8,I4,P D E Q,F1,S1,M2,G1,I7,L5],[a0,a1,a4,a3,a7,a5,a2,b3,b9,d5,cA,xR,u0,tJ,b1,a M O,a M Q,hJ,b5,c D M,j9,n G D,d6,l7,l3,cI,lT,nS,jT,c A T,jF,m F O,f6,e O B,f T M,m L E,m L G,uO,q K Q,f I Q,l R D,l R E,l R I,l R L,n B T,q K T,m I I,tM,wR,m6,c3,b Q L,g G A,q L A,x6,q L B,zF,h Q T,nT,a D O,x5]),([O3,F4,L1,K1,J7,U5,U3,F1],[a4,b3,b R G,q3,d M F,f Q S,g I T,i B S,i L S,y0])
]
private def rsD34 : List (List Lit × List Cid) := [
([B1,B6,G5,F1,P D E Q,M2,G1,D5],[a0,a1,a8,a4,a3,b0,a7,a5,b3,d5,u0,e O L,b1,c1,a M O,eT,b5,o2,d6,f S E,l O K,l O L,j9,l7,jT,f6,f T M,m L G,m M G,m M I,g4,m A K,q L D,v9,g5,c4,m M D,w5,x5,o1,hD,x1,q L E,e3,g E M,m F A,y0,f D A]),([L1,P B J K,B3,Y7,A8,B4,L3],[a8,a7,h M I,h O Q,i L R,a D D,f G E]),
([P B K M,O6,E1,G1,G0,M3,B2,I5,L2,M8,E9,F1,A8],[a3,a7,b3,b9,i O G,hJ,f G E,b5,l G Q,oR,zF,g I T,f4,e J J,aE,j B I,g B K,g F E,m F T]),([F4,E9,G5,E1,G1,G0,M8,F1,A8,K8,B3,Y7,B4,I4],[a0,a8,a4,a3,a2,b3,b9,a J J,c4,hJ,b5,a J R,a J E,x6,z3,rQ,q L G,c3,vK,aJ,g G A,q L I,i L O,m D J,m F T,n D D,g F E,e J J,m I L,j B D,j B I,i R K,zF,y5]),
([O6,P E F M,Y5,A4,P F M Q,E1,G1,P A B K,E2,P B E K],[a0,a3,b3,b9,b5,eE,f E A,c3,e L L,y5,f E L,i R D,l Q E,j S J]),([B9,A9,M3,A4,P F J Q,B2,P J M Q,P A B K,P B E K],[a3,b3,a B Q,b5,y5,bI,i R A,l I D,j B T]),
([A9,P J M Q,P D E Q,G1,Y5,A4,M3,B2,P A B K,G0,R6,D5,P B G L,P F M Q,E1,E2],[a0,a8,a4,a3,a7,a5,a2,b3,c O B,tF,a M O,j B D,h D R,j0,b5,c J O,a G F,j D L,f S E,f T M,c J T,a G E,l O L,m L B,i K S,e O B,f E J,q L K,a F S,i K O,a O O,l L S,g A I,e M J,m G J,q L L,c3,tM,g A B,j S A,n F R,l R E,dE]),([I9,P A B K,P D E Q,G1,Y5,B3,B6,M3,B2,R6,D5,P B G L,E2],[a0,a8,a4,a7,a5,a6,a2,b3,d5,zS,z7,f G F,e5,x6,j0,e T J,a A Q,a B I,i L T,o5,f5,f I M,i D Q,f J L,a J A,a K T,aE,b E S,zB,l O L,a G E,j E B,a J M,m L B,m L R,j T D,aR,nI,e O B,q5,b A S,d G T,m I L,q L M,e J I,e J J,vK,tM,g A B,j S A,n F R,l R E,dE]),
([G8,O3,G0,S6,A4,N B K M],[a3,a2,b3,i L J,f S Q,b5,m D J,n D D]),([O3,N B K M,B2,G1,Y5,P D F Q,G0,A4,F1,M8,W6,K9,K6],[a0,a4,a3,a2,b3,b J S,l M F,y4,hJ,zB,e D Q,b I Q,l3,x0,q L Q,c A T,j Q O,n8,a R M,j S A,e O B,g R R,l Q A,sA,f I I,n I B]),
([N A B K,B3,L5,K0,E2,P B I K],[oR,a D B,i K T,c S R]),([B6,P D E Q,F1,K6,G1,D5,G5,M2],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b3,d5,q L F,c1,a M O,h2,h1,h I O,b5,o2,bR,f5,e K S,f S E,l O L,aR,a L T,iI,c S T,i T M,cI,f6,f T M,m L B,m L Q,m L R,m L S,m M G,m M I,q5,qO,g4,m A J,c J T,d B J,m1,h M O,c4,q L J,lT,a J D,f4,eI,c A S,o R L,a B E,x4,c S M,j T A,j T D,a I O,a I L,q L S,f G E,q L O,q L R]),
([Y5,B2,G0,A4,N B K Q,O4,R1,G1,P J R S,E2,P B E K,U8,R6,B8,D9,N E L M,Y8,M1,N F J M,L5,K7],[a9,a3,b3,d7,hJ,b5,o F E,lQ,n G T,n I S,f E L,g A D,l Q A,l Q D,j S A,j S G,i J T,i R B,jF,m I I,n B T]),([J4,D7,K9,V6,I5,I9,D9],[wJ,o9,l G S,eI]),
([B2,E2,W6,D5,P D I Q,A4,I9,K7,G0,G1,P B E K,U8,B8,N D F O,U7],[a0,a9,a4,a7,a5,a6,a2,b3,d5,zS,f S I,oR,l O M,l M L,f Q L,g I O,z1,f E F,g L K,e5,x6,zB,e D Q,fA,a R J,jE,f E G,f5,l M O,c A T,m T Q,n B L,y5,nF,c R B,aE,m F F,e O B,lL,l I D,d I J,q M A,aG,x4,aD,q M B,l B Q,l I M,nL,d2,b A B,i J T,i K L,d R I,l J G]),([E2,G0,U3,D5,W6,P D I Q,A4,I9,K7,G1,P B E K,U8,B8,U7,O0],[a0,a1,a8,a9,a4,b3,d5,oR,m M J,h3,f Q L,z1,e D Q,n6,y5,i A D,i R E,q M D,i G F,c4,aD,d7,aG])
]
private def rsD35 : List (List Lit × List Cid) := [
([E4,L3,P J M Q,R1,O4,B9,N G J M,K7,U3,D5],[a8,a4,b3,b Q K,v9,n5,c4,q3,m K G,x5,d O T,i5,y0,h O K,i R O,h S M,y5]),([G0,U3,G1,P D E K,K7,B8,D5,W6,P D I Q,A4,I9,P B E K,U8,U7,O0],[a0,a8,a9,a4,a3,b0,a5,a2,b3,b9,m M J,l M F,zS,q M E,g I O,z1,a M F,hJ,e D Q,n6,m A L,l3,f4,l O E,f T F,aE,f0,dD,m E K,q M F,a J E,rQ,i K D,nL,jF,m F O,lQ,n B T,n I S,m I I,g E T,i R J,mM,y5,zF]),
([A4,I9,G1,P D E K,K7,B8,D5,W6,P D I Q,P B E K,U7,O0,P D F Q],[a0,a9,a4,a7,a5,a6,b3,b9,zS,g I O,z1,tF,g F S,e D Q,a O F,jE,l O E,f R S,f T M,f0,q M G,lL,b K J,cI,fS,l B T,l G S,wJ]),([P D E Q,G1,D5,U7,O0,F1,K6,G5,M2],[a0,a8,a9,a4,a3,a7,a5,a6,b3,b9,d5,q L T,a M O,xM,eT,h2,b5,o2,g I O,g L R,h J T,z1,dJ,a G F,f S E,c R D,g4,h A O,h L J,a G E,mJ,g A L,g A O,q1,f0,iJ,a O S,m2,m F F,a K D,n6,b B O,i J Q,a O D,xT,q M I,f6,nI,eJ,j B A,j E A,j Q D,qL,i J R,wJ,cB,l E T,n B T]),
([D2,O0,D5,N D E O,S4,N D K L],[a0,a1,a8,a4,a3,a5,a6,b3,b9,d5,g1,b5,o2,f6,nI,tD,eJ,j B A,j M I,a M M,qL,cB,g I R,n B T,i J R,l E R]),([D1,I5,J4,G1,I9,D9,A4,R1,V0,B9,R5,O4],[a4,a6,b3,b9,d5,wJ,o9,e D K,tF,uR,jE,e T J,gE,lK,i J T,lL,f S D,l G S,m D F,l Q D,b A S,c S T,n B T,cI,zF,m I I,y5,i R B,i R J,j S G,eI,x4]),
([Y5,G0,O4,A4,G1,U5,V0,B2,P J R S,R5,I5],[a4,a3,tF,hJ,j J M,f S D,l Q A,l Q K,j S A,m F O,i J T]),([I5,V0,G1,O4,J4,I9,D9,A4,R5,M1,R1,B9],[a0,a8,a4,a6,a2,b3,d5,wJ,o9,e D K,q M L,jE,c L B,c4,mM,lL,lS,l G S,c A T,b A S,e O B,cI,q M M,x4,eI,u4,i K D,g E T,m F O]),
([J4,M1,G1,S1,A4,B9,O4,I9,D9,R1,B8],[a8,a9,a4,a2,b3,b9,d5,d B K,o9,lQ,e T J,h M O,c4,n G T,n I S,q M O,g G A,t1,wR,i J G,u4,wF,x4,g R G,j T G]),([X4,K7,S1,M7,I4,E5,B9],[a3,a5,b3,j9,b5,bI,g G A,g J R,a E E,i J F,eK,o K K]),
([B2,J8,V9,D5,P K R T,P B E K,U5,Y8,F7,D8,P J M Q,I5,D6,O4],[a3,l I D,i K D,h2,d R I,f4,l J G,d2,i K L]),([L6,R1,O4,B9,P J M Q,Y8,J6,V9,D5,P K R T,U5,F7,I5,D6,S1,M7,S9,E5],[a0,a1,a4,a3,b0,a5,b3,d5,j A I,j J R,eK,h3,h2,m E K,j9,m2,b5,aD,x5,i J F,q M S,n5,i G F,yM,i A D,d O T,i5,y0,h O K,i R O,h S M,y5]),
([E4,P J M Q,B9,R1,O4,Y8,J2,K7,A8,J6],[a8,a4,a3,b0,b3,d5,n5,c4,m E K,b5,yM,w5,x5,d O T,i5,h O K,x1,h S M,i A D,y5,y0,i R O]),([B8,D5,P B D K,S9,A4,G1,I7],[a0,a1,a8,a9,a4,a3,a5,a6,b3,b9,dJ,b1,f Q L,g I O,h B S,h J T,z1,tF,h2,f S G,h1,h I D,b5,g4,fA,h G M,mL,g A O,h A O,h L J,q1,i9,rJ,f0,dD,aE,m2,m F F,nF,n6,q M Q,n3,l B Q,nL,m E F,j9,i J R,i J T,w8,e R B,q O A,a T L,c K Q,gO,q M R,l I D,q M T,j B S,a F T,o K K,q M S]),
([U5,G0,S6,A4,F1,M6,B1,I7,I5,J7],[a3,b3,lR,l J E,b5,oL,e3,g I T,q L Q]),([G8,B1,K7,B6,A4,A8,B2,I5,D8,G1,N I M Q,B9,P J L Q,X7],[a4,a3,a2,b3,f S T,cI,hJ,m5,f J A,h Q T,b5,u6,f J B,y5,n B T,q K O,m I I,e R D,i R B,q L A,a M I,x6,d Q L,q L B])
]
private def rsD36 : List (List Lit × List Cid) := [
([I3,L3,F5,L1,P E L M,O4,N I M Q,B6,K4,J6],[a0,a3,a5,a6,b3,c G K,h1,b5,c3,m E M,m0,h S J,h S L,i R R,y5]),([F4,B1,F1,B2,F5,L1,P E L M,O4,N I M Q,B6,J6,E3],[a0,a3,a5,a2,b3,x6,rQ,b5,q O F,n A Q,e3,d S T,g I T,n D D,i L O,m D I]),
([E3,I5,G1,F1,B2,O4,B6,K7,A4,A8,B9,I7],[a0,a1,a8,a9,a4,a3,a5,a2,b3,b9,d5,b I O,d7,x5,b1,hJ,f S G,e5,x0,b5,b I F,aG,d6,a D O,fA,eO,q0,f0,q1,aD,nS,nF,m1,o9,j9,l D E,l I M,cI,xR,jF,q O D,q O E,nM,uR,qR,a O M,zK,d Q J,q O G,f4,i I S,f E A,l I G,e3,f Q S,n D D,i B T,eR]),([B1,I5,K7,B6,A8,F5,G1,B4,A4,M6,F1,I7,J6],[a0,a9,a4,a3,a5,a2,b3,b9,u0,u6,b I O,g5,hJ,b5,j A F,iD,m E E,b I F,fF,f S Q,eK,j9,c3,l3,cI,jF,q K M,q O D,n B T,e Q K,nT,m I I,zF,q L A,y5,i R J]),
([N E K S,E1,A4,Y5,G1,P A B K,E2,P B E K,M3,G0,L2,N B K M,N B E Q,B2,P J R S],[a4,a3,b3,l Q A,hJ,b5,j S A,j I L,i O J,q L Q,l Q I,m G J,e J J,m I L,j S M,l Q Q,j B D,i O F,q L K]),([I5,B9,A4,B2,M8,F1,G1,A8,S4,G5,K7,B6,O4],[a0,a1,a8,a4,a3,a7,a5,a6,a2,b3,d5,b I O,a O T,b1,hJ,eT,f S G,jE,e5,x0,b5,c R E,d6,q O I,fA,a L R,n8,eO,q0,q1,nS,nF,c K L,b S J,qO,q O J,lT,aR,l J B,c A T,m T L,b A S,c S T,e O B,q5,cI,q L J,a J D,f4,eI,o R L,x4,j J M,j R L,a F T,i8,oR,i Q E,q O K,f E L,e L L,f S Q,j K T,g R R,sA,n I B,e J J,aE,q L L]),
([O3,Y5,G1,N B E K,R6,J3,F1],[b3,wB,e S A,j T J,h D G,i K R]),([B3,F7,G1,B2,M8,N B E K,F1,P E Q R,K8,N A E J,K0,O9,F8],[a0,a8,a3,a2,b3,b9,d5,vK,m T L,hJ,e5,b5,t1,q5,o5,d B J,m1,h M O,h M S,h Q B,u4,i8,aJ,x4,j K T,g R R,q O M,e J J,aE,j B T,i O Q,eF,j T J]),
([B9,B2,F1,B6,G1,M8,O4,A4,A8,S4,G5,S9],[a0,a1,a3,a5,a6,a2,b3,b9,d5,b1,c1,eT,h1,e5,x0,b5,d6,j O T,eO,q0,q1,c K L,m2,m E O,lT,q O L,a Q A,iJ,bI,g G A,a O R,mJ,aK,y2,wR,d Q J,q O O,xR,u0,q E T,q M R,qR,iD,b I D,zK,d7,x5,h D G,aG,e3,aD,m E M,i J L,m0,h R M,h S J,h S K,i8,i O T]),([N B E Q,O9,M2,M6,M7,E0,R6],[a2,d5,i O O,i O S,j T E,i J L,aD]),
([E2,M7,M2,S4,S5,U2,P B E Q,A5,E0],[b3,b9,d5,dE,c Q D,eE,l R K,f E S,nM,j R Q,aD]),([B1,D7,O4,M2,S4,E0,B2,R2,B6,I9],[a0,a1,a3,b0,a7,a5,a2,b3,d5,cA,xR,u0,tJ,e3,b1,xM,z3,fF,j M J,n2,i K A,n G D,d6,n F R,lT,n0,j O Q,oL,c R A,q O R,q O S,f4,g M Q,g M S,l B M,x5,g9,g E M,y0]),
([P E F I,D7,D5,D0,B3,I7],[a8,a3,a7,a6,b9,h2,g O T,aR,m1,g F R,u4,t1]),([D7,B2,S4,G5,D5,O4,M2,E0,R2,B6,I9],[a0,a1,a3,a2,b3,d5,q O T,h3,eT,e5,gM,z3,e T J,o5,g R R,q Q A,c R J,eI,rM,m1,hT,m T M,n A B,hL,zB,i O M,i8]),
([N B E Q,Y5,G1,B2,E0,D9,J7,N F K M,B4,A4],[a7,a2,b3,d5,gM,fR,i O K,j D B,j D F,lQ,c R A,n G D,i O O,lT,j T D]),([D0,L3,D5,P E F I,K0,B6],[a8,a3,a7,a6,b9,d B J,u0,h2,h M S,aR,t1,g F R])
]
private def rsD37 : List (List Lit × List Cid) := [
([B2,O4,G1,A4,G5,S4,D5,M2,R2,K6,F1],[a0,a1,a8,a3,a7,a5,a2,b3,d5,b1,c1,xM,eT,h2,e5,j0,b5,j O T,zD,f5,c R D,q O B,d6,q O Q,y4,c3,gM,tM,z3,q Q B,g R R,w5,x4,j M T,j R L,n A B,n A D,q Q D,i8,f4,c R J,q Q E,g M G,e3,o G K]),([X0,O9,E0,F4,M2,W9],[a3,a5,b3,m S Q,m L G,b5,l F I,g D T]),
([P F Q R,L1,N B F J,E0,W9,D7,B6,I3,P E G L,F4],[a1,a3,b3,b9,b5,g D T,l F I,rA,g9,n T F,h M T,i Q J,f F J]),([K7,I3,L3,J2,D6,G5,E0,B6,F4,M4,E3,E5],[a0,a1,a8,nF,x5,j2,b1,b F D,xI,d6,g G L,h A A,q Q I,m M D,o1,hD,g E M,y0]),
([E0,L3,F4,M2,J2,D6,G5,B6,M4,E3,B1,K6],[a0,a1,a3,b0,a7,a5,b3,b9,h6,tJ,b1,b5,n G D,d6,h A O,y4,e3,h F M,q Q J,bB,m L G,q Q G,g D T,g E J,l F S,c R S]),([X0,L3,J7,B1,M4,F1,F4,K5,F8,M2],[a0,a4,a3,b0,a5,b3,c3,xM,m J K,m L G,b5,m2,m S K,bF,g D T,g I E,m8,l F G,h K L,c R M,e3,i I L,h F M,bB]),
([I3,I5,O4,L1,L3,B6,J2,P E G L,B9,S4],[a0,a1,a3,b3,l I S,b1,b5,m0,d6,h S J,h S L,j O Q,y5,a O I,i R R,d Q J]),([L5,L3,L1,J2,D6,G5,F4,F1,B1,O4,B6,P E G L,B9,S4,W9],[a0,a1,a4,a3,b3,c S B,b1,eT,b5,d6,g G A,l D F,q Q M,e3,g I T,h K L,m8,g D B,m F B,o1,hD,i L S,y0]),
([L3,B1,D5,J2,D6,F1,G5,O4,B6,S4,M4,E3,M2,K6,D8],[a0,a1,a8,a3,a7,b3,u0,e O L,tJ,f4,b1,b5,n G D,q Q K,d6,c3,q Q L,b R R,b S G,x5,zM,b6,q Q O,g F R,l G D,l K M,a J G,g D T,i S G,b Q K]),([O3,F4,E2,F1],[a4,a3,b3,b5,f Q S,h K L,i B S,m8,d M E,l2,m Q D]),
([F4,E2,B6,D7,M4,D6,B1,F1,M2,P F R S],[a0,a1,a9,a4,b9,d5,xR,q Q R,f D M,b1,c1,e3,fE,j Q J,d6,c E L,aD,m F A,f D A,g4,f O L,m M G,h S F,b E T,nM,l F S]),([R6,Q8,N B E Q,U8,V6],[a0,a3,b3,i O O,i I A,b5,c3,q1]),
([B1,E4,M2,S6,S4,A4,B6,F1,D5,G5,O4,K6],[a0,a1,a8,a9,a4,a3,b0,a7,a5,a2,b3,d5,e O L,tJ,b1,h3,t7,v9,g5,d L J,c4,xM,u1,oB,b5,n G D,d6,w5,d S F,l7,h G J,h E E,q Q Q,c A R,e O B,b O M,q Q S,x1,i G F,g9,aD,h F J,j R Q,j T E,i8,i O L,aG,m2,i O K,q Q T,c R A,j D F,j D J,zD,i G T]),([V6,B3,I7,S4,N G K M,E4],[a0,a1,a8,a4,d5,h3,wS,c4,i G F,w5,a B F,hL,a D A,j D I,j O L,i G T,d B J,o5]),
([I4,F4,G5,E3,B3],[a3,a6,b3,o5,eT,b5,m1,m E S,m L S,b E B,g D T]),([D0,N E F Q,G5,E3,M4],[a0,a1,a3,b3,b9,m1,cO,b1,eT,b5,i3,q0,j6,h A O,l F E,n A F])
]
private def rsD38 : List (List Lit × List Cid) := [
([L3,J2,G5,M4,J7,N B K M,M9,N B F K,P A D I,N E G I],[a0,a1,a3,b0,a K R,c R M,h3,eT,i I L,h M R,bB,i L F,h F Q,o1]),([O4,M2,G5,D5,F1,S4,A4,K6,G1,R2],[a0,a1,a8,a4,a3,b0,a7,a5,a2,b3,b9,d5,q Q F,b1,h3,c1,e K O,hJ,xM,eT,h2,f S G,oB,h I O,b5,v9,g5,c4,j O T,fA,h G I,h G J,f5,w5,c R D,d M S,q O B,d6,uM,q R A,q R B,q R D,g4,m8,wM,a K Q,t8,g G S,m M G,m R E,h K L,b O R,a K M,g D T,aE,g D L,j I R,j J E,q R E,j B E,aD,c R G,h E G,h E J,l B R,m S B,xG,d A A,e B D,i I K,h O A,m R R,f F J,i Q R,q R F,f D M,h S D,i G I,o R Q,l F J,d T L]),
([V8,F4,E5,M4,F1,B6,M2,J2,G5,K6,I9,D5,P B F Q],[a0,a1,a8,a4,a3,b0,a7,a5,a2,b3,b9,zS,b1,h3,c1,g4,wM,eT,h E K,e5,oB,e T J,d6,b L R,g G T,m M G,b O R,c4,h G I,nJ,f F J,g D T,g D L,d M S,a B K,h O A,h Q L,h Q K,d A A,j B E,tJ,e3,q Q K,n G D,l F S,q Q L,b S G,x5,d A S,h T E,rA,m0]),([B2,L1,B6,I3,N A B K,F4,I4,J0],[a5,a6,a2,g D I,q K S,h1,h R D,m D S,h S T,m0]),
([E3,F4,I4,I3,M2,B1,G5,B6,M4,K6,G1,P B K L,D9],[a0,a1,a8,a9,a4,b0,a7,a5,b3,a J J,tJ,o9,a L E,b1,f F T,g A S,a J I,n G D,d6,cI,a B T,bF,h F M,m J J,m J K,e R E,x5,g I L,m I D,q R J,g5,g G L,m K E,h M T,hD]),([F4,E5,M2,G5,B6,M4,K6,G1,P B K L,F1,D5],[a0,a1,a8,a9,a4,a3,a5,b3,b9,b1,c1,a L G,eT,g A S,h E K,b5,d6,f G D,i Q Q,l3,c D M,g I T,zF,q R I,o5,e3,q R K,c4,nT,a J E,g E M]),
([E2,D5,P B K L,P B E Q,N A B K],[a9,a3,a7,b3,oR,b5,i L A,i8,l O L]),([B1,B6,G5,M2,M4,K6,G1,P B K L,F1,D5],[a0,a1,a9,a3,a7,a5,a6,b3,d5,u0,e O L,q L F,b1,c1,a L G,xM,eT,h1,b5,q R L,d6,f G D,i Q E,g I T,q R M,e3,f4,c R K,j O Q,g M Q,g O G,l B M,o J J,m0,g E M,x5,dT,y0]),
([P E F I,D0,L3,D5,B6,I7],[a6,q Q E,g O T]),([B2,G5,B3,G1,F1,S9,S4,L3,D5,B6],[a0,a4,a3,a7,a5,a6,a2,b3,eT,h2,e5,j0,j Q A,o5,f5,j E B,q R Q,a L R,iI,c R J,c S T,cI,z3,g B F,q R D,q0,m T L,j O D,qO,q5,b S J,q L J]),
([B0],[a0,a1,a8,a4,a3,a7,a5,a6,b3,d5,c1,yG,e D J,e E R,e K I,zJ,e R T,e S E,xS,iG,b5,c O S,wQ,b R J,xM,c J L,w2,eT,w4,q M J,a Q D,j O T,c R D,q M K,f S G,q O B,q R G,fA,f G B,i Q D,q R O,q R M,q R R,c R K,c4,q R L,m1,q R E,m L S,g D T]),([N K S T,L1,L3,N J M O,P E J M,P B G J,M8,L2,F1,Q0,X3],[n I B,iQ,aE,e S Q,g F D,g I K,y0,i5]),
([E4,L7,L3,D5,F4,M8,L2,F1,P E G I,D0,J7],[a8,a4,a3,b0,a7,a6,b3,d9,w6,v9,g5,n5,dO,c4,b5,f Q R,g I S,vJ,h K K,n F B,h J K,wO,m1,lA,d S L,i D G,i M A,c S B,m8,d O T,h Q G,a J I,g D D,a B L,m E L,m E S,m G R,m R B,c S K,u2,q R T,g D G,m O T,rF,d T M,y0,h M T,i R Q,a B T,y5]),([D5,L3,D0,M8,F1,J7,B3],[a4,a3,a7,a5,a6,a2,d9,bR,g I S,g L T,vJ,h K K,n F B,oA,h I J,j E B,aR,m8,c B K,a Q I,c R J,i0,fA,g D D,i L Q,cO,m E R,qF,q S A,rQ,g B L,i L O,n D B,b M R,m B B,yS,j1]),
([B4,P F I R,J5,F4,B9,G6,A8,E1,N E J M,I6],[a8,a4,a3,a5,b3,b9,j B G,j B B,g A S,b5,g D L,g D O,l3,m I J,b R E,zF,yD,d M G,y5,m O E,i R L]),([F4,B2,A8,G6,L3,D0,E1,B3],[a0,a8,a4,a3,a5,a6,a2,b3,a J E,a F L,g A S,g A T,e5,g B B,z3,rQ,b5,f S G,d K R,d L B,f5,c3,f0,q2,g D B,dS,g F A,n D A,m E Q,q S D,t9,wO,lA,a D O,i A S,m I K,f J E,g D L,hM,i B D,d Q M,h R D,i R T,y5])
]
private def rsD39 : List (List Lit × List Cid) := [
([B2,L3,D0,G6,A8,A9,E1,B3],[a0,a8,a4,a7,a5,a6,a2,d5,q S E,h1,bR,j0,o2,f4,c R J,b K S,f5,l B S,l D A,g Q D,g O L,q2,g F R,dS,t9,l9,g R I,h Q J,eJ,i B M,f6,wO,wR,j B S]),([P E J M,L4,W8,F4,R4,E1,L3,L1,A8,P J M O],[a0,a1,b0,a7,g F A,h B K,l G A,h F R,x7,y0,b F K,c J J,g9,d T L,b F L,h F E,m Q I,l8,g E B,e T A,n G A,q0,g T R]),
([B9,P E M O,A8,L1,L3,G6,P E G M,Q8,P B E K],[a0,a4,a3,a7,a2,b3,b9,c M O,b Q L,sQ,b5,a J R,b Q K,f5,g G A,g I E,aE,b E A,bL,wK,j J A,t9,a S T,i A S,h M T,i Q M,f F J]),([L3,B6,D0],[a0,a1,a8,a4,a3,b0,a7,b3,b9,d5,u0,b1,w6,o8,o2,d6,x7,h A J,c J J,f5,q S B,c L O,e J G,q2,e S K,c L M,q5,j1,q S F,v9,u1,c R K,n5,dO,c4,l7,a F J,g G O,yM,b O B,wO,cO,bB,f T L,q S G,i G O,hM,b G E,bE,d Q B,c R R,d Q M,c S B,xL,m Q I,q S I,l8,c3,oT,i Q J,n G A,f F L,g E B,h M T,l F I,g9]),
([F4,E1,A8,E2,G6,W8,D0],[a0,a1,a8,a4,b0,a7,a2,b9,d5,b1,f B Q,x7,x6,sQ,i3,l7,c J J,n5,c4,f5,f2,cO,rM,j6,q2,hT,yM,hL,f D A,m8,wM,f O R,m Q M,h S F,oS,l F E,l F R,l G A,l8,i K L,m R T,e B G,nK,g T M,f0,d S O,l O Q,n B A]),([S0,J8,E1,E2,B2,W8,E3,A8,K9],[a0,a1,a7,a5,a2,m E B,f0,h3,x7,h E M,fF,c J J,d S O,bM,b8,l8,l R D,n G A,dE,aO,i O M,n A R]),
([E0,P J M R,E1,E2,J8,V9,K3,W8,P B F J,B2],[a2,b9,g G I,i O S,eE,n G A,i K L,dE,l R M]),([E3,G6,A8,E2,L4,E1,W8,K9,D0],[a0,a1,a3,a7,a5,a6,a2,b3,b9,d5,rM,wO,lA,q S K,h3,x7,b K G,sQ,b5,hT,m I K,c J J,f5,hL,q2,i G F,h8,bM,g R I,q S L,zD,l8,m G A,e B G,i K J,i L D,i L E,g T D,l I J,q S M,c3,q0,bI,g I E,l R T,e T A,h R M,m E Q,dE,t9,i Q B,i A T]),
([A4,A5,P E F M,A8,B9,B3,E2,F5,E1,G8,R7,G6],[a4,a3,a7,a5,a6,a2,b3,x7,rG,wR,b5,o D Q,oR,f E F,f E G,y5,aR,l I J,d L B,d R T,m I J,i R D,yD,m O B]),([Y2,L7,L4],[a8,a4,a5,a6,d5,i T M,eJ,o2,l E A,f R M]),
([F5,A5,A8,A4,B3,E2,E1,R7,G6,B4],[a0,a8,a4,a7,a2,c4,sQ,h I R,f5,c3,f0,q2,dS,g R I,j B B,j B S,q S Q]),([E0,B4,A9,N F J M,E2,A4],[a8,a2,b9,d5,tM,eE,j B T,u4,lD]),
([G6,B6,D0],[a0,a8,a4,a3,a7,a6,a2,b3,b9,d5,c L O,e E K,e J G,cF,e S K,q S J,nB,o8,c L M,q5,b L F,cD,h A J,j1,cB,f5,q S O,q2,aE,c4,c I J,g R I,q S R,f6,q S T,eO,q0,f0,q S S,dS,e T A,j B S,n D A,f S Q]),([K4,N F J M,U4,M6,R3,D0,D5],[a0,a3,a5,a6,b3,d9,b5,mE,n D B,m A T,m B B,x2,e G I,j1,m D G,n I R,n B T,n A J,cB]),
([N F J M,Y5,F1,L2,D5,B3,M3,E2,B2,M6,R3,D0],[a3,a7,a6,a2,b3,b9,d5,d9,bR,x6,b5,g I S,g L T,vJ,h I J,i L T,j E B,aR,a J A,nI,d I B,j4,q T B,f E A,f S Q,nR,d R I,j B T,j D A,h B L,e J J,hL,h A I,n I B,i K L,y6,j L Q]),([N Q R T,B2,F7,Y5,O8],[a3,b3,sA,y6,b5,j K T,g R R])
]
private def rsD40 : List (List Lit × List Cid) := [
([B4,F8,R3,D0,F1,M8,D5,B3,E2,J7],[a0,a8,a4,a3,a7,a6,a2,b3,b9,d5,d9,n8,c3,vK,c4,h2,b5,g I S,g L T,vJ,e S Q,h8,x6,f0,j E B,aR,nS,q1,c B K,nI,eI,i0,lD,x4,q T D,g R K,i L J,aE,oL,q T E,n I B,nR,yS,j1,m E S,e J O,e T A,j F K,g R M]),([B2,R4,L5,E2,J8,N B E J,Q1,F1,Q0,M8,F7,R8,L7],[a0,a3,a2,f B S,g R K,g R M,aE,a R K,b O A,n I B,fT,a R O,nR,n A M,eS,a T T,i M E,i K Q,l Q F,f E L]),
([E4,Q1,I4,L7,E2,J8],[a0,a1,a4,h3,dO,i G F,m O S,l2]),([R4,F7,J8,Q1,F1,Q0,M8,E2,R8,L7,D5],[a4,a7,d9,uR,f Q R,vJ,h J K,h K K,d O T,m8,i B T,q T I,q T G]),
([F7,N I M Q,J8,F1,Q0,D5,E2,U4,M6,R3,D0,Q1,M8,R8,L7],[a4,a3,a2,b9,q T J,g5,h2,d R I,q T B,h B K,f E A,nR,i K L,n I B,w8]),([F8,R3,D0,D5,F1,E2,M8,J7,B3],[a0,a4,a3,a7,a5,a6,a2,d5,d9,q T F,vK,h2,h1,f Q R,vJ,h K K,rM,wO,m1,e S Q,f0,j A R,m8,hT,b L L,q0,c B K,o9,a D O,hL,u2,e T A,i0,h E R,q T I,nS,q T K,f J A,i D A,q T B]),
([E0,I4,D0,F5,E2],[a1,a8,a4,b0,a2,d5,h F G,fF,m O Q,g9,c4,l2,w5,x1]),([F4,D5,E2,R5],[a4,a7,d9,f Q R,h K K,i B S,m8,d M D,l2,m Q B]),
([E4,V6,D0],[a0,a1,a8,a4,d5,h3,c4,i G F,rM,hL,hT]),([N F J M,A5,U4,L2,D0,A4,N J M O],[a3,a5,a6,a2,d9,d R I,m A T,m B B,rG,x2,j1,m D L,n I G,n D Q]),
([M7,B2,L7,B9,F7,L4,B3,L5],[a3,b3,j F M,j B O,b5,yQ,g J R]),([X4,J6,Y6,S8,V6,D9,L5,J8,A9,E2,F5],[a4,a3,a5,d5,f E I,c S T,i K Q,f I D,b A A,uT,eS,lD,m2,eI,vS]),
([B6,D0],[a0,a1,a4,a3,a7,a5,a6,a2,b3,b9,d5,d9,u0,q S J,q T A,b1,o8,b5,bR,f Q R,g I S,g L T,h A K,vJ,h K K,n E E,n F B,d6,x7,b K G,h I J,j E B,f5,aR,m8,h G R,a Q I,nI,c B K,fS,q T M,fA,i0,c3,rJ,vK,q T L,cO,q1,iQ,q T O,q T Q,nR,nS,mE,n D B,q T R,b D G,i L J,eM,oL,i B T,yS,j1,m E S,q T S,e J O,hL,b T R,q T T,hB,yQ,d R L,j F K,lD,eI,vS,l I O,eS,i M F,i M I,l Q O,f E L]),([Q1,B4,B2,Y4,E9,U1],[a8,a3,g R M,f I J,i0,j G R]),
([S3,J5,K6],[a9,a3,b3,n E J,w1,q5]),([E1,F0,B2,L4,J5],[a0,a9,a2,n I I,n E T,q0,fF])
]
private def rsD41 : List (List Lit × List Cid) := [
([I7,P G M R,R6,B2,E2,O9,F7,P L M T,B4,L4],[a0,a9,a6,a2,b3,d5,c A T,q0,g O T,x6,e O B,fF,eI,n F Q,mG,j R T,j T B,l R E,i O O,dE]),([D7,L7,E2,L4,B4,V6],[a8,a6,eI,u4,l E A,f E D]),
([J5,R6,F7,E2,L4,B2,D0],[a0,a9,a3,a7,a2,b3,d5,d9,w A A,x6,j0,fI,f2,w A D,bM,w9,tT,mD,i0,dM,h6,e F D,e F F,lT,w A G,w A E,c A T,mG,e K E,e O B,dG,j R T,w A F,j F L,l R E,e T A,g R Q,dE,j T K,i O R]),([I8,Q1,B2,E9,F7,Y3],[a0,a3,a2,b9,d5,b F M,w5,lD,j F K,g R M,w A B,i0,l J L,l K F,c A L,c3,fL,eA]),
([B4,D7,L4,E2,V6],[a8,a3,w A G,f T O,i0]),([J8,L4,B2,D0,E2,F7],[a0,a1,a4,a3,b0,a6,a2,b9,d5,w A A,b1,yI,h3,a Q L,x6,a A Q,i3,a I K,fA,w A I,cO,h I G,e J O,w A J,w A K,j6,h6,lA,m B I,mD,m I O,g R M,n T O,i0,b E M,i M K,f E M]),
([N J O Q,I8,E9,F7,B2,P J L Q],[a0,a3,a7,a2,c I B,i0,j0,e J O,w9,f2,w A J,bM,w A D]),([L4,E2,B2,F7,D0],[a0,a8,a3,a7,a6,a2,d5,d9,w A A,w A L,w6,j0,a A Q,h I I,hL,f2,c M F,hT,j F M,e I M,rM,a I D,w A M,g R M,w A D,w A I,bM,h M O,mD,d B I]),
([W1,U6,R6,G5,E2,B2,L7,F7],[a0,a1,d9,j F L,c1,g R Q,yQ,h D B,fJ,o4,f E I,c I F,i J G,j G K]),([E2,F7,B2,D0],[a0,a1,a8,a9,a3,a2,d5,d9,a M B,w A A,w A O,c1,x6,fI,c D O,d B J,m1,j1,m S D,oF,h M O,tR,fJ,i0,dS,fF,f0,e J T,w A Q,mG,eI,u4,q G T,d2,o1]),
([V6,P B E K,M0,D0,B2,L3],[a0,a1,a8,a9,a3,a5,a6,b3,b9,d9,w A A,f4,c R J,c1,g1,b5,fI,g O Q,oF,d B I,e F D,dS,h M S,w1,xL,l8,g F T,l E B,l E F,x2,j1,fJ,oT,c3,f0,g G A,h5,vE,l G T,cB,d Q T,n I A,mE,g E K]),([G5,F4,B2,F7,W8],[a0,a1,a2,d9,c1,rQ,g I Q,yS,i K D,oL]),
([B4,L7,D0,B2,F7,D7],[a0,a1,a8,a3,a5,a6,a2,b3,b9,d9,w A A,a M B,w A R,h3,u4,h1,b5,e6,a Q Q,t1,w A S,jR,z3,rQ,g B L,mD,c3,mE,d R L,j F J,m B G,hE,g G A,g F I,e G I,w A T,j1,l J D,e J O,j E S,aL,h M I,h O Q,i M S,f F R]),([B3,L3,B2,B8],[a0,a6,a2,mD,g O Q,jR,c R J]),
([F7,B2,D0],[a0,a1,a8,a9,a3,a2,b9,d5,d9,w A A,w A R,h3,fI,w B B,a Q Q,oF,d B I,h6,e F D,dS,h M S,w1,t1,xL,w A S,w9,z3,i0,f0,g B L,w B A,e J T,mG,j F L]),([P A B K,P F L O,F4,W3,F0,B9,K3],[a4,a3,b3,d9,b5,f G G,y5,i O D,i R L,n6,m J D])
]
private def rsD42 : List (List Lit × List Cid) := [
([L4,W1,B2,F0,U6,U9,F4],[a0,a8,a4,a3,a5,a6,a2,b9,d9,a J E,j E G,e E G,g A S,m B E,h1,b L L,mS,b M D,z3,g B F,gB,l3,b L K,d K T,l8,c3,q0,m T L,m K Q,w B E,e J O,oF,a T J,zF,j E S,g F F,g F I,n I I,m G F,cQ]),([K0,F4,B2,D0],[a0,a1,a9,a4,a6,a2,d9,j1,w A A,w B D,c1,a F L,rQ,c D O,fI,g I Q,yS,oF,i J T,i K B,dS,d K T,j8]),
([N A B K,O6,U9,G9,Y3,N D G M,F6,B4,E9,P B J K],[a8,b9,d9,a D D,zF,h O Q,aL,c T S,j E S,m G D,g F I]),([F4,B2,D0],[a0,a8,a4,a3,a5,a6,a2,d5,d9,a J E,w A A,w B D,w B G,a F L,g A S,x6,jR,z3,i I M,c D L,mS,l3,d K R,w B B,w9,l8,q0,f0,a L T,oF,h6,e F D,i0,e J O,e J T,hE,b S D,f T B,w B F,mG,w B I,f G G,i O B,i O E,aL,h M I]),
([U9,P A B K,D0,D7,B2],[a0,a1,a8,a9,a4,a3,b0,a5,a6,a2,b3,b9,d5,d9,w A A,w B D,w B J,c1,g1,b M D,b5,o2,f F S,fI,m B I,a Q K,m5,l8,oF,z5,h6,a I F,hI,f G G,dS,a I B,eI,u4,i O A,b B Q,t1,x2,b B O,a B Q,g F T,i J Q,l E F,j1,tR,fJ,g A B,c3,f0,y5,bI,h5,i R F,vE,l G T,cB,n I A,g A D,mE,n B T,d A E,d O K,d Q T,a D G,l F A,jE,e8,lB,eJ]),([L7,L0,G8,Y4],[a8,a4,a5,d5,f T B,o2,f6,f R M,eJ]),
([P I J O,D7,G8],[a0,a8,a5,a2,w9,g G G,f S L,cG]),([Y4,L7,G8,B2],[w B L,gT,b D J]),
([N D G M,B2,D0],[a0,a1,a8,a9,a4,a3,b0,a5,a6,a2,b9,d5,d9,w A A,w B D,w B J,c1,oB,o2,mG,fI,m5,w B M,t9,a Q M,hI,i0,a I I,w B O,a I M,b M D,m B I,w B K,l8,h6,a D D,h Q T,eI,u4,h O Q,h O R,a B M,a J Q,a D S,f4,c R L,g F T,a D R,l E E,l E F,a E M,c T G,j1,yA,eJ,g I Q,qL,i J R,yS,l D G]),([D7,N A B K,D0,B2,K3,B4],[a0,a1,a8,a9,a4,a3,a5,a6,b9,d5,d9,w A A,w B J,c1,u4,o2,eI,t1,h Q R,g F K,g F T,f4,w A S,l E F,l E B,j A J,j1,x2,g I Q,fJ,h S O,jE,f R T,lB,l G T,eJ,h4,qL,mE]),
([E6,N B E G,B2,D0,S0,N A B K,N A B F,N D K O],[a0,a1,a8,a9,a4,a5,a6,d5,d9,w A A,w B J,j I I,c1,j A S,j I G,o2,fI,c S F,d I A,d B J,j1,h M O,g I Q,h D B,fJ,h S O,jE,i J I,g A B,a E O,f6,oR,f0,yA,eJ,c R L,q G T,i J R,l D G]),([N A B K,S0,B2,D0,N D K O,K3,B4,P B F K],[a4,a2,d5,w B D,w B J,w B R,a B T,o2,a F O,w B S,nI,wR,oR,w A S]),
([E1,N L Q S,F0,J4,L7,Y0,K4,N L O Q],[a0,n I I,b8,n D S,e G D,n I Q]),([M0,F0,J4,L7,D0,N B K O,P A B K,B2],[a0,a9,a4,a3,a6,a2,b3,d5,d9,w A A,w B D,w B J,w B Q,f G A,a L R,d K O,b5,nI,fI,w B O,g K J,tM,f S Q,rG,wR,i J T,dS,m B I,l8,c3,e L L,w A S,f0,hE,g F T,y5,g G A,f E L,e E M,e J T,i M T,j E G,a Q O,l Q G,m A Q,vO,yS,n B T,j1,cB,l E F,l J D,l Q J,d I A,w D A,cQ,e K E,m I Q,j S K,i R E]),
([U9,B2,D0],[a0,a1,a8,a9,a4,a3,a5,a6,a2,b3,b9,d5,d9,w A A,w B D,w B J,c1,e E G,b M D,b5,o2,fI,m B I,m5,l8,oF,d B I,h6,e F D,hI,dS,h M O,a G Q,a I O,nJ,g A M,w B T,f F S,f G G,w D B,jE,j A E,j I G,j I I,f6,b B O,v5,j1,d I A,eJ,i J Q,x2,fJ,a O E,qL,i J R,f R T,mE,vE,d O K,cB,l F A,n B T]),([B2,D0],[a0,a8,a3,a5,a2,d5,w B D,w D D,w B O,i0,w9,g K D,f S L,f6])
]
private def rsD43 : List (List Lit × List Cid) := [
([L3,L1,F4,O0,D4,E4,B8,A9,N B E G],[a0,a1,a7,b9,d5,f J K,z4,c R Q,lD,l D R,g D Q,n K J,w A D,f2,g E E,g T O,y0,g9]),([D0],[a0,a1,a8,a4,a3,b0,a7,a5,a6,b3,b9,w A A,w D E,b1,qT,b5,u1,g5,n5,c4,q T Q,i3,l7,b L A,rM,wO,h6,m1,lA,j6,cO,mD,c D L,m I O,h D T,n T O,n9,g D T,c B D,m L R,g G K,jK,q5,i G O,w D F,f D I,oS,l D M,m Q F,d S O]),
([N K M R,E4],[a0,a1,a8,a4,a3,b0,a7,a5,b3,b9,d5,q8,f2,b1,y9,g5,n5,c4,c J M,tG,h A J,h F D,l D S,i3,c J D,b L T,w5,nB,o8,g9,b R T,h E F,x1,h D T,c E F,e3,g B R,e O D,uO,m F M,g4,l F Q,g D Q,m Q K,e T G,g E B]),([J7,B8,F4,P E F Q,J5,G2,V0,D6],[a0,a1,a4,h I T,m B T,y9,e T G,g B T,g E B,g4,m Q K]),
([K1,A5,P B K Q,W3,U5,I7,E4,L1,L3],[a0,a1,a4,d9,h O K,y0,b1,c1,f L I,dR,gI,b Q R,g I Q,fJ,d M B,f G J,h S M]),([V1,I4,F4,L7,I7,N J O R,M1],[a0,a1,b0,d9,d T M,mR,b1,c1,m E L,h F Q,g D D,gI,fJ]),
([J6,S7,P B K Q,W3,U5,E4,K1,L3,J5,P J M O,X0],[a8,a4,a3,a5,q8,n5,c4,m2,aQ,yM,e R I,h7,g0,w D K,iB,c T L]),([B8,P B K Q,W3,E4,L3,F4,J5,P E F Q],[a0,a1,a8,a9,a4,a3,a5,b3,d9,q8,w D I,b1,qT,v9,g5,d L I,c4,gB,fI,h E F,w A D,i3,b L E,b O I,m K L,mL,b R T,b L O,c B T,uO,q2,h E A,vS,zO,w D J,c A L,mM,nD,e L S,i0,m L A,g4,g B T,bF,aQ,h7,w D L,w D M,g D D,n E T,n F Q,e R E,w D K,m J J,c T L]),
([N F Q S,I7,D6,F4,J0,P K M T,B6,K6,E1],[a0,a1,a4,b0,a7,a5,d9,q8,m Q M,b1,m8,m A J,d6,cF,m A K,g I S,n F B,i L Q,b Q M,g D D,qF,m F B,m Q A,e I K]),([I4,Q8,F4,B6],[a7,d9,q8,g D D,o5,n F B,cF]),
([I4,P E F Q,F4,D6,P K M T,B6,K6,E1,J5,X0],[a3,a5,q8,w D R,m B D,o5,m2,cA,e R I,h7,g E B,w D Q]),([W3,O0,E4,F4],[a0,a1,a8,a4,a3,b0,a2,b3,d9,q8,l0,w D I,f D I,g D Q,i R L,b1,qT,g5,d L I,c4,u1,b K T,gB,w A D,w D O,b L E,l7,m K R,m K S,d6,o8,b L O,n9,e K T,m K T,vS,q5,w D S,d L Q,q A L,q D A,uB,bB,m S B,l8,g T Q]),
([B3,O7,M4,K6,F4],[a0,a4,a3,b0,a7,a5,b3,d5,d9,q8,f5,b S E,h E F,h E I,m A J,m S B,o5,o8,q5,b O S,h K K,dB,g I A,h E M,m Q M,q A L,b O R,q2,e B G,bB,g D L,h F R,i I L,j B E,l B R,a T B,hL,c R M,t9,i K K,oS,l F O]),([E1,M9,N E F O,W4,B1,M4,V8],[a0,a1,a9,a4,a3,b0,a7,d5,d9,b1,g4,m8,h F D,q D A,mL,h K B,f2,e O L,g0,q A L,jK,e A T,g I B,j E K,bB,l D R,xQ,i I L,i I T]),
([E2,U7,N L O R,P B D L,J8,N E J L,F4,P F S T,N A F K],[a3,a5,b9,d9,q8,nK,h S F,l O S,nM,i M G,e B A,dL,h E J]),([X5,N E F Q,N E F O,N L O R,J8,F4,N A F K,Q8,Q0,V1,B8,N B F K,M4],[a0,a1,a4,a3,d5,q8,a S S,mR,bB,g9,h3,j E Q,d T S,l D T,i I L,l F I,j E I,c R F,c3,i0,m S A,l F K,d T M,w E D,c R M,c R Q,l D L,l F M,h7])
]
private def rsD44 : List (List Lit × List Cid) := [
([V1,V8,N E F O,J2,F4,M4,B1],[a0,a1,a9,a4,a3,b0,a2,b3,d5,d9,b1,g9,h3,c1,g4,iT,d M G,oB,b5,q D A,h K E,e O L,g0,h5,gI,f O K,g G Q,h G E,j E Q,j E K,j E L,nJ,d M S,xQ,dT,w E B,e D E,m M F,g D T,w E E,h F L,h F Q,l D Q,mM,h7,i G I,j E J,h S D,b2,h M R,h O A,i M R,f F I]),([L4,L3,B1,W9,N E F O,V3],[a0,a1,a9,a4,a3,b9,q8,h3,j E J,m S E,b2,e A T,h M R,w1,xL]),
([L3,P E L O,K1,E3,M4,V3,F4,P F K L,R9,D6,B1,W9,N E F O],[a1,a9,a4,a3,a2,b3,b9,d9,e O L,w E G,e G O,e G Q,e G R,g0,t3,g G Q,h7,h K E,nJ,c J E,h K D,c E M,e T G,uO,m Q K,g E B,d M I,l F R,m S F,m S G,c T L,d O A,h M T,l F M,f F J,d T S,i Q L,h S J]),([K0,P F K L,F4,R9,J8,N B E J,D6],[a0,a1,a3,b3,d9,b1,c1,y9,h7,h K E,h K D,c E M,e B A,gI,e T G,uO,nM,m Q K,l F T,g E B]),
([V8,B1,F4,N E F O,D6,E3,M4,J2],[a0,a1,a9,a4,a3,b3,b9,d5,d9,q8,w E F,c1,e K O,a M G,g4,d M G,q D A,a M S,dB,j E M,h K E,m R E,e O L,g0,a O R,f O K,j E K,d Q K,xQ,w E I,a B K,f D M,h S F,f F I,w E J,i M Q,m S E,e A T,m M F,w1,b E T,l F R]),([E2,I7,D6,F4,I4],[a0,a1,a4,d9,f D A,l2,b1,c1,m F B,gI,tR,m Q A,i A D,qF]),
([N F K S,Q9,B9,O6,L7,J2,G5,Y4],[a0,a1,a4,a3,b3,d9,c1,b5,m O T,m Q A,g I Q,rF,qF,i R Q,h S M,y5]),([K1,Q0,F4,I4,L7,G5,L1,L3,E4],[a0,a1,a4,a5,b9,d9,q8,y0,h O K,c1,g1,v9,g5,dO,tR,fJ,h J G,i A M,f K O,oT,o1,m E E,c3,rJ,w E M,f K S,iQ,n I A,e Q K,e I M,g E S]),
([R9,G5,I4,L7,F4,E4,S7],[a0,a1,a8,a4,a3,b0,a5,d9,b1,c1,g1,g5,dO,c4,eT,g0,h5,fJ,c6,w E L,iB,g D D,c T L,m E L,w E O,d T M,n T J,m O T,hO,g D G,n I A]),([G5,F1,F4,I4,B1,L7,E4,S7],[a0,a1,a8,a9,a4,a3,b0,a7,a5,b3,d9,a J J,g B S,w E Q,b1,c1,v9,g5,n5,d L G,c4,eT,u1,b5,m A I,g F R,fJ,h J G,w E L,l7,g D D,o1,fR,m E L,yM,c3,zM,q2,g G A,g I S,fI,d6,b M K,i L S,l D F,l J E,i L Q,a J O,hD,e3,qF,c R M,y0,m Q A,x5,g D G,l I O,n I B,y1]),
([N E F O,F4,E4],[a0,a1,a8,a4,a3,b0,a7,a5,b3,b9,d9,q8,w D I,b1,h3,v9,g5,dO,d M G,c4,u1,l D S,j E I,l7,w7,i0,w E A,w E K,b D S,b M B,aQ,m M L,w E R,l8,h7,dM,b Q S,gI,bT,w E L,bF,b Q T,h F Q,j E L,m F B,b E F,b E B,g D D,w D R,n6,n G A,m B T,g E B,mM,mR,i1,dR,m Q O,y0,e R E,c T L,m J J]),([F4,E4],[a0,a1,a8,a9,a4,a3,b0,a5,a2,b3,d9,q8,w D I,w E S,b1,qT,y9,v9,g5,n5,dO,d L G,c4,u1,b K T,gB,w D T,i3,b L A,oI,b L D,l7,m K R,m K S,b O G,m F J,m I M,m I T,m J A,m J B,m I Q,m I R,m I S,n9,w E A,i0,c B R,c7,d O S,e R Q,g4,d S O,vS,c A L,c B F,m B K,q A O,c D F,cA,f B T,d T J,w1,y0,e I I,g E L]),
([P I J O,B1,M9,K6],[a0,a1,a9,a4,a3,b0,a5,b R O,c A L,h3,h E A,h E B,j E I,w1,w A D,eA,e Q B,c3,h F G,m F K,n F T,g T F]),([J4,V9,E3],[qQ,a S J]),
([B8,S7,I4,I6,R4,V1,E3,D6],[a0,a1,a9,a3,a5,b3,d9,m B T,b1,iB,fI,mR,c B E,oG,nB,c F G,e R E,c8,vS,q A O]),([S7,I4,D6,V1,B1,I6,R4,E3],[a0,a1,a3,b0,a7,a5,b3,d9,q8,w F D,b1,g9,b O S,b5,aQ,cF,d6,h7,n F B,m A K,h F G,hD,c3,m F B,q1])
]
private def rsD45 : List (List Lit × List Cid) := [
([D4,L7,K6,M9],[b0,b T J,h F E,h G A,w A D]),([I4,K3,D6,V1,B1,I6,R4,E3],[d9,w F E,qE]),
([B1,V9,V6,D6,V1,R4,E3,K6],[a0,a1,a3,b0,a2,d5,d9,w F B,g9,oB,w5,w F A,i0,w F F,l8,h G K,w F G,i G T,q D A,j G E,g0]),([E4],[a0,a1,a8,a4,a3,b0,a7,a5,d5,d9,q8,w D I,w E T,b1,h3,g5,n5,c4,i3,i G F,w5,b R T,hL,xQ,x1,h D T,w F I,n9,h E F,j D G,m A J,o8,h K K,h F R,q2]),
([V1,D6,E3],[a0,a1,a9,a3,b0,a7,a5,a2,b3,b9,d5,d9,q8,eL,b1,g9,c1,g1,b K L,b5,h8,b D E,j0,q D M,o5,b D D,f5,f2,q E T,w F A,mR,d6,i0,fI,w F F,q2,l8,qE,m B O,m B Q,m B R,gI,a T B,tR,g I Q,h D B,fJ,a T I,t9,i K D,j9,fF,c R F,f4,d A K,c3,g A R,d2,q1,m E J,m E L,m E Q,hO,d T M,g0,h5,j G D,n I A,xQ,nR,mE,vS,m2,eS,a T O,i M F,i J F,l Q O,f E L]),([M9,J8,E3,D6,L1],[a0,a1,a3,a5,b3,d9,eL,bA,w F K,b1,c1,a Q G,b5,b D E,f J F,f J G,f J I,h R B,h R R,h S G,i I G,a G M,b D D,w9,l8,c3,e L L,mE,i0,f G G,f M L,bI,f O S,vS,a L I,l E I,yQ,l E B,m2,i J T,i K D,gI,eS,d R L,f4,tR,f E L,d2,l Q O,i M F]),
([P D I O,Q0,F7,D6,J8],[a0,a1,a9,a3,a5,a2,b9,d9,q8,eL,b1,c1,g1,h8,b D E,o5,b D D,q E T,nD,w1,bM,w9,l8,i0,qE,aQ,a T R,h7,g R D,gI,tR,g I Q,h D B,fJ,i K D,i J F,j9,f4,f E I,d2,l I B,yQ,i M F,hO,d R L,n I A,l Q O,f E L]),([N D I M,D6,E3],[a0,a1,a9,a3,a7,a5,a2,b3,b9,d5,d9,q8,eL,a S E,w F K,b1,c1,g1,a Q G,b5,xQ,h8,j0,yB,a Q I,o5,b T G,q E T,b T O,d6,nD,fI,w1,t9,e B G,bM,l8,qE,aQ,iB,h7,c T L,g R D,a D O,w F L,gI,b T D,tR,fJ,i A L,fF,e I B,m S I,m S M,q1,h5,w F M,eS,m2,vS,mE,n B D,nR,g R F,n I A,e I M]),
([D6,E3],[a0,a1,a9,a3,a7,a5,a2,b3,b9,d5,d9,q8,eL,w F K,w F O,b1,a Q G,b5,w5,h8,j0,w F B,nI,a I F,o5,f5,b K I,q E T,d6,nD,fI,w1,q2,bM,l8,qE,iB,oG,g0,e R E,g A F,lJ,h B R,n E T,b A E,i J T,i K D,j9,fF,a R G,f4,c3,d R T,q1,m E Q,t9,a T G,i K I,i J E,l I J,f E G]),([B8,N B E J,E1,D7,A8,J7],[a9,a5,a6,a2,eL,h A S,dD,h1,i J A,fF,h G M,n E T,jK]),
([W4,K8,U2,Q0,B6],[a0,a1,a3,a7,a5,a6,a2,b3,b9,d9,q8,eL,d T S,m0,c1,o8,h1,c Q F,h8,yS,fJ,x7,o5,nR,fF,n I B,c3,e3,q1,m E M]),([N B E J,E2,I7,U2,D7,Q0,E1,A8,J7],[a0,a9,a7,a5,a6,a2,b3,b9,d9,q8,eL,w F R,h1,c Q F,h8,o5,cF,vJ,n F B,b I F,fF,c3,q1,m E O,w F S,i J A,i J E,lR,f E G]),
([E2,Q0,U2,D7,A4,I7,X0,A8,J7,E1],[a0,a7,a5,a2,b9,d9,q8,eL,c I D,w F T,h8,x6,c I B,t1,eE,f E A,o5,c3,dD,f E G,cF,yQ,f Q R,n D B,i B T,b O D,m A T,d I K,eM]),([D5,L3,X0,I6],[a7,a5,a2,d9,eL,g I S,vJ,l B T,f4,rQ,i L O,n D B,m A T]),
([L3,A8,J7,X0,I6],[a5,a2,b9,q8,eL,w G B,h8,o5,cF,h A S,dD,l B M,z3,f4]),([A8,J7,U2,D7,A4,X0,I6],[a0,a3,a7,a5,a2,b3,b9,d9,q8,eL,w G D,h E M,b5,h E T,h8,c D B,oO,o5,c D G,e R E,c D K,zO,h7,lT,w G A,e L K,y1,c K R,m2,c K S,q1])
]
private def rsD46 : List (List Lit × List Cid) := [
([I6,X0,K1,A4,D7,M6],[a0,a3,a7,a5,a2,b9,d9,eL,nL,m A O,h8,j0,w G E,f2,g0,g M L,m B F,iB,qE,eA,l8,c3,jR,bM,l J L,f4,w A D,f E M,g R M,i M J,o3]),([Q1,I1,K1,D7,E2,U1],[a0,a3,a2,eL,c K F,f E M,tT,i M J,b M D,o3,g R M]),
([E0,J7,E2,S0,M6,J8,O5,Y6,K1,D7],[a0,a1,a3,a7,a2,b3,b9,d5,d9,q8,eL,a I F,f T R,c1,b5,eE,j0,fF,l J L,y3,fJ,w G G,w A D,bM,m S E,c E K,e B A,c E D,nM,n R M,l O F,i8]),([P B E Q,P G M R,N L O R,R1,B9,F0,E2,A5],[a0,a1,a3,a5,a2,b3,b9,d9,q8,eL,dE,c1,eA,b5,h8,x6,l R S,l R T,qE,v4,aQ,j9,h7,d G S,l I I,m I F]),
([P F L O,M3,L1,P B F J,B9,N B E Q,R1],[a3,a5,a2,b3,d9,q8,eA,nJ,b5,g I D,aQ,h7,i Q A,l I I,h S K,bI,h R M]),([J5,P B F J,M6,L1,A4,B9,R1,P G I Q,F0,E2,U2,X3,O5,N I O Q,R9],[a8,a9,a3,a5,a6,a2,b3,d9,q8,eL,a G O,e R I,n B E,e S I,eA,lG,f S G,h1,nJ,x6,iQ,e K E,a D O,g I D,g I E,g G J,aQ,yS,h7,w G J,g A E,m E O,d T S,w G K,d R R,m I F,a R B,d G S,h R Q,j9,f M D]),
([F8,R9,J8,M6,L1,A4,P G I Q,O5,E2,X0],[a0,a3,a5,a2,b9,d9,q8,eL,c3,rJ,t3,m A O,h8,x6,eA,h F A,q1,qE,m E E,m2,aQ,c E O,eS,h7,c E D,a T R,i I S,i J L,w G L,h B E,n B R,nM,f E A]),([E0,E2,M6,S0,J8,O5,Y6,K1,D7,A4],[a2,w G I,tM,wF]),
([E2,J8,M6,L1,A4,P G I Q,O5,X0,K1,D7],[a0,a5,d9,w G F,h E T,b S T,w G O,f0,w G M]),([X0,K1,E3],[a0,a9,a4,a3,a5,a2,b3,b9,d5,d9,q8,eL,w F Q,a Q G,b5,w5,h E T,h8,m A O,a Q I,nI,o0,fA,w G F,d S T,a S J,b S A,c T L,d S O,w F B,a T I,d O A,a D O,w3,xQ,nG,w G Q,y0,t1,g F K,j9,f4,d K R,jR,z3,rQ,e L A,c3,b8,yS,g B T,g G A,hA,aQ,m I F,h7,f J D,g D J,l I T,a M I,d T S,d Q K,h S J,h S T,i R S,h R D,y5]),
([K1,E3],[a0,a1,a3,a5,a2,b9,d5,d9,q8,eL,w F Q,w G R,c1,g1,a Q G,h8,d7,b S K,x5,vS,nI,o5,aG,mE,n B B,aD,f J I,f S Q,rQ,nR,vT,wF,oL,h E L,c E L,h B F,fJ,l B M,fF,f4,m S I,f E A,nM,xR,e B E,dD,n I A,h5]),([X1,F8,J7,N K S T],[a0,a1,a3,a5,b3,b9,q8,eL,c3,g1,b5,h8,q1,o5,m E E,xR,e B E,dD,n I A,h5]),
([F8,E2,E3],[a0,a1,a3,b0,a7,a5,a6,a2,b3,b9,d5,d9,q8,eL,w F Q,w G S,c3,a Q G,h1,b5,w5,h8,j0,a Q K,g9,eA,nI,b7,q1,o5,f2,wF,oL,qE,a S S,w F A,aQ,i0,h7,m E L,m E O,d T M,d T S,g R Q,h B F,yS,l B M,f E A,f K B,nR,w G T,nM,xQ,o K K,j F O,w F B,g0,w G E]),([E2,E3],[a0,a1,a9,a3,b0,a7,a5,a6,a2,b3,b9,d5,d9,q8,eL,w F Q,w G S,w I A,c1,h1,b5,h8,j0,a Q K,g9,eE,fF,b7,o5,f5,f2,qR,wF,fJ,n F B,a S S,w F A,a R E,q2,cF,d T S,i0,c R A,b S G,w F F,h E T,l8,qE,aQ,m B Q,m B R,e B A,a T B,jK,n E T,e R E,oO,iB,n R M,qQ,i8,xQ,l O F,nM]),
([E0,L3,M9],[b0,a2,eL,g M S,z3,f4]),([E3],[a0,a1,a3,b0,a5,a6,a2,b3,b9,d9,q8,eL,w F Q,w G S,w I B,h1,b5,h8,a Q K,g9,b7,oL,w I D,a S S,c3,eA,q1,qE,aQ,h7,m E O,d T S,h B F,yS,l B M,rQ,f4])
]
private def rsD47 : List (List Lit × List Cid) := [
([G5,F4,B9,G9],[a0,a1,a4,a3,a7,a5,a6,a2,b3,d9,q8,eL,w I E,c1,a F L,eT,b5,rQ,j A F,g I Q,mE,yS,g D J,jE,i K B,i K D,d Q T,d K T,d L B,b M Q,m A O,m A Q,j8,b T A,d B L,x2,e J T,q J M,yD,h S Q,c G O,f G E,y5,b O D,i L Q,d M D,m D O,i R K,n B Q,m O B]),([D8,L3,P J R S,B9],[a0,a1,a4,a3,a5,a6,a2,b3,b9,q8,eL,w I E,f4,b1,c1,l3,d K R,eA,b5,h8,j A F,a J E,rQ,g B Q,w I F,g D A,m J E,gI,aQ,uO,h7,g D K,g D J,dR,n B R,b Q S,m I E,nT,d M G,yD,zF,f G B,y5,i K B,i R L,d L B,m O E]),
([P E K L,J6,I7],[a0,a1,a5,a2,d5,d9,q8,eL,w I E,b1,c1,i3,d3,g J K,h D B,b R T,gI,j A D,g R D,f6,iD,wR]),([R9,N F L Q,P I R S,P J L Q,Y0,N E K O,K9,J5],[a4,e Q O,e T G,l E G,yT,d L B,m M Q]),
([N L O R,F8],[a0,a1,a4,a3,a7,a5,a6,a2,b3,b9,d5,d9,q8,eL,w I E,c3,eO,b1,c1,c M F,b5,o2,h8,j A F,eA,gI,hO,c K L,q1,b B O,w2,qE,lT,m E E,aQ,c A T,c E Q,h7,bT,e O B,c E L,g R D,w I I,eK,j9,sO,f R R,f R S,l7,l3,d K R,w I G,a F T,l I I,lR,jT,x6,oR,d R R,m I E,m I F,nT,f6,f G B,f G G,y5,yD,e K E,f G Q,f G R,i J Q,jE,a L K,i Q S,i R B,b8,n B R,d Q T,i L I,i L K,d O J,d Q S,w I J,l G K,q J M,dD,e E K,m B D,n D B,x2,l D I,m D O,d I D,n B Q,m M Q,n J D,yT]),([U2,G5,J6,I7],[a4,b9,d5,d9,q8,w I E,o2,h B F,yS,nT,qL]),
([M6,F8],[a0,a1,a4,a3,a7,a5,a6,a2,b3,b9,d5,d9,q8,eL,w I E,w I K,c3,c1,b5,o2,h8,j0,j A F,iD,eT,g I Q,g L S,h D B,q1,o5,f5,j B A,eK,j9,w I L,f6,f R S,l3,d K R,m A O,f S Q,rG,jE,a D K,m A Q,w I F,x2,mE,a D J,e J T,f4,b T A,d Q T,e G I,f0,a B O,yD,l G T,m D G,q J M,f G E,y5,d I D,c G O,c G Q,i L J,q2,m D L,n D D,e3,l I G,n B Q,zK,n J D,i R B,yT,m M Q]),([F8],[a0,a1,a9,a4,a3,a7,a5,a2,d5,d9,q8,eL,w I E,w I K,w I M,c3,b1,c1,o2,j0,eD,q D T,g I Q,g L S,h D B,n E D,f5,c B F,d6,i K A,j B A,eK,i0,fI,mG,f6,f R R,f R S,q2,i J T,yQ,l E J,j F L,j B S,e J T,dS,f0]),
([],[a0,a1,a8,a9,a4,a3,a7,a5,a2,b9,d5,d9,q8,eL,w I E,w I O,b1,c1,o2,h8,fF,d1,o5,fJ,n F B,eJ,gI,cF,f6,g S B,tM,j A Q,iD,i4,g R D,nD,h7,w1,aQ,f T E])
]
private def rupStepsD : StepTree := .node (.node (.node (.node (.node (.leaf rsD0) (.node (.leaf rsD1) (.leaf rsD2))) (.node (.leaf rsD3) (.node (.leaf rsD4) (.leaf rsD5)))) (.node (.node (.leaf rsD6) (.node (.leaf rsD7) (.leaf rsD8))) (.node (.leaf rsD9) (.node (.leaf rsD10) (.leaf rsD11))))) (.node (.node (.node (.leaf rsD12) (.node (.leaf rsD13) (.leaf rsD14))) (.node (.leaf rsD15) (.node (.leaf rsD16) (.leaf rsD17)))) (.node (.node (.leaf rsD18) (.node (.leaf rsD19) (.leaf rsD20))) (.node (.leaf rsD21) (.node (.leaf rsD22) (.leaf rsD23)))))) (.node (.node (.node (.node (.leaf rsD24) (.node (.leaf rsD25) (.leaf rsD26))) (.node (.leaf rsD27) (.node (.leaf rsD28) (.leaf rsD29)))) (.node (.node (.leaf rsD30) (.node (.leaf rsD31) (.leaf rsD32))) (.node (.leaf rsD33) (.node (.leaf rsD34) (.leaf rsD35))))) (.node (.node (.node (.leaf rsD36) (.node (.leaf rsD37) (.leaf rsD38))) (.node (.leaf rsD39) (.node (.leaf rsD40) (.leaf rsD41)))) (.node (.node (.leaf rsD42) (.node (.leaf rsD43) (.leaf rsD44))) (.node (.leaf rsD45) (.node (.leaf rsD46) (.leaf rsD47))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 2000000 in
private lemma cert_ok_D : checkProof initClausesD origSpecsD rupStepsD = true := rfl

theorem main : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H3 := by
  unfold OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H3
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
  have he6 : EvalCl fn [N F G J] := ⟨N F G J, List.Mem.head _, p2.1⟩
  have he7 : EvalCl fn [N K M O] := ⟨N K M O, List.Mem.head _, p2.2.1⟩
  have he8 : EvalCl fn [N F G I] := ⟨N F G I, List.Mem.head _, p2.2.2⟩
  cases hsp1 : fn 4 6 9 with
  | true =>
    have hsp1E : EvalCl fn [P F I L] := ⟨P F I L, List.Mem.head _, hsp1⟩
    cases hsp2 : fn 7 8 12 with
    | true =>
      have hsp2E : EvalCl fn [P J K Q] := ⟨P J K Q, List.Mem.head _, hsp2⟩
      have hinitA : ∀ cl ∈ initClausesA, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesA, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact he0
        · exact he1
        · exact he2
        · exact he3
        · exact he4
        · exact he5
        · exact he6
        · exact he7
        · exact he8
        · exact hsp1E
        · exact hsp2E
      exact checkProof_sound (mono_of_packet hp) hnc hinitA cert_ok_A
    | false =>
      have hsp2E : EvalCl fn [N J K Q] := ⟨N J K Q, List.Mem.head _, hsp2⟩
      have hinitB : ∀ cl ∈ initClausesB, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesB, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact he0
        · exact he1
        · exact he2
        · exact he3
        · exact he4
        · exact he5
        · exact he6
        · exact he7
        · exact he8
        · exact hsp1E
        · exact hsp2E
      exact checkProof_sound (mono_of_packet hp) hnc hinitB cert_ok_B
  | false =>
    have hsp1E : EvalCl fn [N F I L] := ⟨N F I L, List.Mem.head _, hsp1⟩
    cases hsp3 : fn 4 7 8 with
    | true =>
      have hsp3E : EvalCl fn [P F J K] := ⟨P F J K, List.Mem.head _, hsp3⟩
      have hinitC : ∀ cl ∈ initClausesC, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesC, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact he0
        · exact he1
        · exact he2
        · exact he3
        · exact he4
        · exact he5
        · exact he6
        · exact he7
        · exact he8
        · exact hsp1E
        · exact hsp3E
      exact checkProof_sound (mono_of_packet hp) hnc hinitC cert_ok_C
    | false =>
      have hsp3E : EvalCl fn [N F J K] := ⟨N F J K, List.Mem.head _, hsp3⟩
      have hinitD : ∀ cl ∈ initClausesD, EvalCl fn cl := by
        intro cl hcl; simp only [initClausesD, List.mem_cons, List.not_mem_nil, or_false] at hcl
        rcases hcl with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact he0
        · exact he1
        · exact he2
        · exact he3
        · exact he4
        · exact he5
        · exact he6
        · exact he7
        · exact he8
        · exact hsp1E
        · exact hsp3E
      exact checkProof_sound (mono_of_packet hp) hnc hinitD cert_ok_D

end Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1.H3 :=
  Proof_Erdos107_erdos_107_R1_H1_R1_H2_R1_H2_R2_H2_R1_H2_R1_H3_R1_H3.main
