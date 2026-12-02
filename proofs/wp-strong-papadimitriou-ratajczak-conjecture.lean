import OMAStatements.S_wp_strong_papadimitriou_ratajczak_conjecture
import Mathlib

namespace OMA.PRDisproof
open OMA.S_wp_strong_papadimitriou_ratajczak_conjecture

def crs (A B C : ℂ) : ℝ := (B - A).re * (C - A).im - (B - A).im * (C - A).re

def cor (p : Fin 4 → ℂ) (v a b : Fin 4) : ℝ := ((p a - p v) * (p b - p v)).im

lemma cor_comm (p : Fin 4 → ℂ) (v a b : Fin 4) : cor p v a b = cor p v b a := by
  unfold cor; rw [mul_comm]

lemma mem_seg (z a b : ℂ) (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ 1)
    (hre : z.re = (1 - t) * a.re + t * b.re) (him : z.im = (1 - t) * a.im + t * b.im) :
    z ∈ seg a b :=
  ⟨t, ⟨h0, h1⟩, Complex.ext (by simp [hre]) (by simp [him])⟩

lemma left_mem (a b : ℂ) : a ∈ seg a b :=
  mem_seg a a b 0 le_rfl zero_le_one (by ring) (by ring)

lemma between (A B C : ℂ) (hAB : A ≠ B) (h : crs A B C = 0) :
    C ∈ seg A B ∨ A ∈ seg B C ∨ B ∈ seg A C := by
  unfold crs at h
  simp only [Complex.sub_re, Complex.sub_im] at h
  have hne : (B.re - A.re) ^ 2 + (B.im - A.im) ^ 2 ≠ 0 := by
    intro h0
    apply hAB
    have h1 : B.re - A.re = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    have h2 : B.im - A.im = 0 := by nlinarith [sq_nonneg (B.re - A.re), sq_nonneg (B.im - A.im)]
    exact Complex.ext (by linarith) (by linarith)
  set t := ((C.re - A.re) * (B.re - A.re) + (C.im - A.im) * (B.im - A.im)) /
    ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) with ht
  have htn : t * ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) =
      (C.re - A.re) * (B.re - A.re) + (C.im - A.im) * (B.im - A.im) := by
    rw [ht]; field_simp
  have hre : C.re = A.re + t * (B.re - A.re) := by
    have : (C.re - A.re - t * (B.re - A.re)) * ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) = 0 := by
      linear_combination (-(B.re - A.re)) * htn + (-(B.im - A.im)) * h
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hne
  have him : C.im = A.im + t * (B.im - A.im) := by
    have : (C.im - A.im - t * (B.im - A.im)) * ((B.re - A.re) ^ 2 + (B.im - A.im) ^ 2) = 0 := by
      linear_combination (-(B.im - A.im)) * htn + (B.re - A.re) * h
    rcases mul_eq_zero.mp this with h' | h'
    · linarith
    · exact absurd h' hne
  rcases lt_or_ge t 0 with h0 | h0
  · right; left
    have hpos : 0 < 1 - t := by linarith
    refine mem_seg A B C (1 / (1 - t)) (by positivity) ?_ ?_ ?_
    · rw [div_le_one hpos]; linarith
    · rw [hre]; field_simp; ring
    · rw [him]; field_simp; ring
  rcases le_or_gt t 1 with h1 | h1
  · left
    exact mem_seg C A B t h0 h1 (by rw [hre]; ring) (by rw [him]; ring)
  · right; right
    have hpos : 0 < t := by linarith
    refine mem_seg B A C (1 / t) (by positivity) ?_ ?_ ?_
    · rw [div_le_one hpos]; linarith
    · rw [hre]; field_simp; ring
    · rw [him]; field_simp; ring

lemma noncol (p : Fin 4 → ℂ) (hp : planarDrawing (⊤ : SimpleGraph (Fin 4)) p)
    (a b c d : Fin 4) (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c)
    (hbd : b ≠ d) (hcd : c ≠ d) : crs (p a) (p b) (p c) ≠ 0 := by
  intro h
  obtain ⟨hinj, hdis, -⟩ := hp
  rcases between (p a) (p b) (p c) (hinj.ne hab) h with h1 | h1 | h1
  · exact Set.disjoint_left.mp (hdis a b c d (by simpa using hab) (by simpa using hcd)
      hac had hbc hbd) h1 (left_mem _ _)
  · exact Set.disjoint_left.mp (hdis b c a d (by simpa using hbc) (by simpa using had)
      hab.symm hbd hac.symm hcd) h1 (left_mem _ _)
  · exact Set.disjoint_left.mp (hdis a c b d (by simpa using hac) (by simpa using hbd)
      hab had hbc.symm hcd) h1 (left_mem _ _)

lemma zv1 {n : ℕ} (h : 3 ≤ n) : ((0 : ZMod n) + 1).val = 1 := by
  rw [zero_add]
  have := ZMod.val_natCast (n := n) 1
  rw [Nat.cast_one] at this
  rw [this]; exact Nat.mod_eq_of_lt (by omega)

lemma zv2 {n : ℕ} (h : 3 ≤ n) : ((0 : ZMod n) + 2).val = 2 := by
  rw [zero_add]
  have := ZMod.val_natCast (n := n) 2
  rw [Nat.cast_ofNat] at this
  rw [this]; exact Nat.mod_eq_of_lt (by omega)

lemma dartSucc_fst {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → ℂ)
    (d : Dart G) : (dartSucc G p d).1 = (d.1.2, nextNbhd G p d.1.1 d.1.2) := rfl

lemma turn0 {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → ℂ)
    (d : Dart G) (h : faceConvex G p d) :
    0 ≤ turn (p d.1.1) (p d.1.2) (p (nextNbhd G p d.1.1 d.1.2)) := by
  obtain ⟨h3, -, ht⟩ := h
  have := ht 0
  unfold faceVertex at this
  rw [ZMod.val_zero, zv1 h3, zv2 h3] at this
  simpa [dartSucc_fst] using this

lemma next_spec {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : V → ℂ)
    (u v : V) (h : (nbhd G v \ {u}).Nonempty) :
    nextNbhd G p u v ∈ nbhd G v \ {u} ∧
      ∀ w ∈ nbhd G v \ {u}, cwDist p v u (nextNbhd G p u v) ≤ cwDist p v u w := by
  unfold nextNbhd
  rw [dif_pos h]
  exact Classical.choose_spec (Finset.exists_min_image _ _ h)

lemma cw_no2 {V : Type} (p : V → ℂ) (v a b c : V)
    (hab : angAt p v a ≠ angAt p v b) (hac : angAt p v a ≠ angAt p v c)
    (hbc : angAt p v b ≠ angAt p v c)
    (h1 : cwDist p v a b ≤ cwDist p v a c) (h2 : cwDist p v b a ≤ cwDist p v b c) : False := by
  unfold angAt at hab hac hbc
  simp only [cwDist, angAt] at h1 h2
  have := Complex.neg_pi_lt_arg (p a - p v)
  have := Complex.neg_pi_lt_arg (p b - p v)
  have := Complex.neg_pi_lt_arg (p c - p v)
  have := Complex.arg_le_pi (p a - p v)
  have := Complex.arg_le_pi (p b - p v)
  have := Complex.arg_le_pi (p c - p v)
  have hpi := Real.pi_pos
  rcases lt_or_gt_of_ne hab with x | x <;> rcases lt_or_gt_of_ne hac with y | y <;>
    rcases lt_or_gt_of_ne hbc with z | z <;>
    simp only [x, y, z, not_lt.mpr x.le, not_lt.mpr y.le, not_lt.mpr z.le, if_true, if_false]
      at h1 h2 <;> linarith

lemma arg_ne (p : Fin 4 → ℂ) (hp : planarDrawing (⊤ : SimpleGraph (Fin 4)) p)
    (v a b : Fin 4) (hav : a ≠ v) (hbv : b ≠ v) (hab : a ≠ b) : angAt p v a ≠ angAt p v b := by
  intro h
  have F : ∀ v a b : Fin 4, ∃ d : Fin 4, d ≠ v ∧ d ≠ a ∧ d ≠ b := by decide
  obtain ⟨d, hd1, hd2, hd3⟩ := F v a b
  apply noncol p hp v a b d hav.symm hbv.symm hd1.symm hab hd2.symm hd3.symm
  unfold angAt at h
  unfold crs
  rw [← Complex.norm_mul_cos_arg (p a - p v), ← Complex.norm_mul_cos_arg (p b - p v),
    ← Complex.norm_mul_sin_arg (p a - p v), ← Complex.norm_mul_sin_arg (p b - p v), h]
  ring

lemma polyK4 : polyhedral (⊤ : SimpleGraph (Fin 4)) := by
  refine ⟨⟨by simp, fun s hs => ?_⟩, ?_⟩
  · obtain ⟨x0, hx0⟩ : ∃ x : Fin 4, x ∉ s := by
      by_contra h
      push_neg at h
      have : (Finset.univ : Finset (Fin 4)) ⊆ s := fun x _ => h x
      have := Finset.card_le_card this
      simp at this; omega
    haveI : Nonempty ↥(Set.univ \ (s : Set (Fin 4))) := ⟨⟨x0, by simp [hx0]⟩⟩
    refine { preconnected := fun x y => ?_ }
    by_cases h : x = y
    · rw [h]
    · exact SimpleGraph.Adj.reachable (by simpa [Subtype.ext_iff] using h)
  · refine ⟨![⟨0, 0⟩, ⟨4, 0⟩, ⟨0, 4⟩, ⟨1, 1⟩], ?_, ?_, ?_⟩
    · intro a b h
      fin_cases a <;> fin_cases b <;> simp_all [Complex.ext_iff]
    · intro a b c d hab hcd h1 h2 h3 h4
      rw [Set.disjoint_left]
      rintro z ⟨t, ⟨ht0, ht1⟩, rfl⟩ ⟨s, ⟨hs0, hs1⟩, hz⟩
      rw [Complex.ext_iff] at hz
      simp at hz
      obtain ⟨hz1, hz2⟩ := hz
      fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
        simp at h1 h2 h3 h4 hz1 hz2 hab hcd <;> linarith
    · intro a b c _ hca _ hac _
      simp at hac
      exact (hca hac.symm).elim

end OMA.PRDisproof

open OMA.S_wp_strong_papadimitriou_ratajczak_conjecture OMA.PRDisproof in
theorem OMA.disproof : ¬ (type_of% @OMA.S_wp_strong_papadimitriou_ratajczak_conjecture.main) := by
  intro hmain
  obtain ⟨p, hp, -, hc⟩ := hmain (Fin 4) (⊤ : SimpleGraph (Fin 4)) polyK4
  have F3 : ∀ v a b : Fin 4, ∃ c, c ≠ v ∧ c ≠ a ∧ c ≠ b := by decide
  have hN : ∀ u v : Fin 4, u ≠ v →
      (nextNbhd ⊤ p u v ≠ u ∧ nextNbhd ⊤ p u v ≠ v) ∧
      (∀ w, w ≠ u → w ≠ v → cwDist p v u (nextNbhd ⊤ p u v) ≤ cwDist p v u w) ∧
      cor p v u (nextNbhd ⊤ p u v) ≤ 0 := by
    intro u v huv
    obtain ⟨w, hw1, hw2, -⟩ := F3 u v v
    have hne : (nbhd (⊤ : SimpleGraph (Fin 4)) v \ {u}).Nonempty :=
      ⟨w, by simp [nbhd]; exact ⟨fun e => hw2 e.symm, hw1⟩⟩
    obtain ⟨hm, hmin⟩ := next_spec ⊤ p u v hne
    simp [nbhd] at hm
    have ht := turn0 ⊤ p ⟨(u, v), by simpa using huv⟩ (hc _)
    refine ⟨⟨hm.2, fun e => hm.1 e.symm⟩, fun w h1 h2 => hmin w (by
      simp [nbhd]; exact ⟨fun e => h2 e.symm, h1⟩), ?_⟩
    have : cor p v u (nextNbhd ⊤ p u v) = - turn (p u) (p v) (p (nextNbhd ⊤ p u v)) := by
      simp only [cor, turn, Complex.mul_im, Complex.sub_re, Complex.sub_im]; ring
    simp only at ht
    linarith
  have hno : ∀ v a b : Fin 4, a ≠ v → b ≠ v → a ≠ b →
      nextNbhd ⊤ p a v = b → nextNbhd ⊤ p b v = a → False := by
    intro v a b hav hbv hab e1 e2
    obtain ⟨c, hc1, hc2, hc3⟩ := F3 v a b
    have m1 := (hN a v hav).2.1 c hc2 hc1
    have m2 := (hN b v hbv).2.1 c hc3 hc1
    rw [e1] at m1; rw [e2] at m2
    exact cw_no2 p v a b c (arg_ne p hp v a b hav hbv hab) (arg_ne p hp v a c hav hc1 hc2.symm)
      (arg_ne p hp v b c hbv hc1 hc3.symm) m1 m2
  have F1 : ∀ v x y n m : Fin 4, x ≠ v → y ≠ v → x ≠ y → n ≠ x → n ≠ v → n ≠ y →
      m ≠ y → m ≠ v → m ≠ x → n = m := by decide
  have F2 : ∀ v x y c k : Fin 4, x ≠ v → y ≠ v → x ≠ y → c ≠ v → c ≠ x → c ≠ y →
      k ≠ c → k ≠ v → k = x ∨ k = y := by decide
  have hall : ∀ v x y : Fin 4, x ≠ v → y ≠ v → x ≠ y → cor p v x y ≤ 0 := by
    intro v x y hxv hyv hxy
    obtain ⟨⟨hn1, hn2⟩, -, hcx⟩ := hN x v hxv
    by_cases e1 : nextNbhd ⊤ p x v = y
    · rw [e1] at hcx; exact hcx
    obtain ⟨⟨hm1, hm2⟩, -, hcy⟩ := hN y v hyv
    by_cases e2 : nextNbhd ⊤ p y v = x
    · rw [e2] at hcy; rw [cor_comm]; exact hcy
    have e3 := F1 v x y _ _ hxv hyv hxy hn1 hn2 e1 hm1 hm2 e2
    obtain ⟨⟨hk1, hk2⟩, -, -⟩ := hN (nextNbhd ⊤ p x v) v hn2
    rcases F2 v x y _ _ hxv hyv hxy hn2 hn1 e1 hk1 hk2 with e4 | e4
    · exact (hno v x _ hxv hn2 (Ne.symm hn1) rfl e4).elim
    · rw [e3] at e4 hk1 hk2
      exact (hno v y _ hyv hm2 (Ne.symm hm1) rfl e4).elim
  have c1 := hall 0 1 2 (by decide) (by decide) (by decide)
  have c2 := hall 1 0 2 (by decide) (by decide) (by decide)
  have c3 := hall 0 1 3 (by decide) (by decide) (by decide)
  have c4 := hall 2 0 1 (by decide) (by decide) (by decide)
  have c5 := hall 3 0 1 (by decide) (by decide) (by decide)
  have c6 := hall 0 2 3 (by decide) (by decide) (by decide)
  have c7 := hall 1 0 3 (by decide) (by decide) (by decide)
  have c8 := hall 2 1 3 (by decide) (by decide) (by decide)
  have s0 := noncol p hp 0 1 2 3 (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide)
  simp only [cor, crs, Complex.mul_im, Complex.sub_re, Complex.sub_im] at c1 c2 c3 c4 c5 c6 c7 c8 s0
  nlinarith [mul_nonneg (neg_nonneg.mpr c1) (neg_nonneg.mpr c2),
    mul_nonneg (neg_nonneg.mpr c3) (neg_nonneg.mpr c4),
    mul_nonneg (neg_nonneg.mpr c3) (neg_nonneg.mpr c5),
    mul_nonneg (neg_nonneg.mpr c6) (neg_nonneg.mpr c7),
    mul_nonneg (neg_nonneg.mpr c7) (neg_nonneg.mpr c8),
    mul_nonneg (neg_nonneg.mpr c7) (neg_nonneg.mpr c5),
    mul_self_pos.mpr s0,
    mul_self_nonneg (((p 1).re - (p 0).re) * ((p 3).im - (p 0).im) -
      ((p 1).im - (p 0).im) * ((p 3).re - (p 0).re))]
