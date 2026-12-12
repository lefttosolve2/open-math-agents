import OMAStatements.S_mo_336383
import Mathlib

namespace P336383
open OMA.S_mo_336383

def pairs (k : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).filter (fun p => p.1 < p.2)

theorem good_of (n : ℕ) (A : List ℕ)
    (h : ∀ m ∈ Finset.Icc 1 n, ∃ p ∈ pairs A.length, ((A.drop p.1).take (p.2 - p.1)).sum = m) :
    Good n A := by
  intro m h1 h2
  obtain ⟨p, hp, hs⟩ := h m (Finset.mem_Icc.2 ⟨h1, h2⟩)
  simp only [pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
  exact ⟨p.1, p.2, hp.2, by omega, hs⟩

theorem upper (k n : ℕ) (h : Achievable k n) : n ≤ (pairs k).card := by
  obtain ⟨A, hlen, -, hg⟩ := h
  choose! fi fj hf using hg
  have := Finset.card_le_card_of_injOn (s := Finset.Icc 1 n) (t := pairs k)
    (fun m => (fi m, fj m)) ?_ ?_
  · simpa using this
  · intro m hm
    rw [Finset.mem_coe, Finset.mem_Icc] at hm
    obtain ⟨h1, h2, -⟩ := hf m hm.1 hm.2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (show fi m < _ by omega),
      Finset.mem_range.2 (show fj m < _ by omega)⟩, h1⟩
  · intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_Icc] at ha hb
    simp only [Prod.mk.injEq] at hab
    have ea := (hf a ha.1 ha.2).2.2
    have eb := (hf b hb.1 hb.2).2.2
    rw [hab.1, hab.2] at ea
    exact ea.symm.trans eb

theorem good_mono {n n' : ℕ} {A : List ℕ} (h : Good n A) (hn : n' ≤ n) : Good n' A :=
  fun m h1 h2 => h m h1 (le_trans h2 hn)

theorem drop_take_le (A : List ℕ) (i j : ℕ) : ((A.drop i).take (j - i)).sum ≤ A.sum := by
  calc ((A.drop i).take (j - i)).sum ≤ (A.drop i).sum := by
        have := List.take_append_drop (j - i) (A.drop i)
        conv_rhs => rw [← this]
        rw [List.sum_append]
        omega
    _ ≤ A.sum := by
        have := List.take_append_drop i A
        conv_rhs => rw [← this]
        rw [List.sum_append]
        omega

theorem key4 : ∀ a ∈ Finset.range 11, ∀ b ∈ Finset.range 11, ∀ c ∈ Finset.range 11,
    ∀ d ∈ Finset.range 11, a + b + c + d = 10 →
      ∃ m ∈ Finset.Icc 1 10, ∀ p ∈ pairs 4,
        (([a, b, c, d].drop p.1).take (p.2 - p.1)).sum ≠ m := by
  decide +kernel

theorem no4 (A : List ℕ) (hlen : A.length = 4) (hpos : ∀ a ∈ A, 0 < a) (hg : Good 10 A) :
    False := by
  rcases A with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, l⟩⟩⟩⟩⟩ <;> simp at hlen
  choose! fi fj hf using hg
  simp only [List.length_cons, List.length_nil] at hf
  have hinj : Set.InjOn (fun m => (fi m, fj m)) (Finset.Icc 1 10 : Finset ℕ) := by
    intro x hx y hy hxy
    rw [Finset.mem_coe, Finset.mem_Icc] at hx hy
    simp only [Prod.mk.injEq] at hxy
    have ex := (hf x hx.1 hx.2).2.2
    have ey := (hf y hy.1 hy.2).2.2
    rw [hxy.1, hxy.2] at ex
    exact ex.symm.trans ey
  have hmaps : ∀ m ∈ Finset.Icc 1 10, (fun m => (fi m, fj m)) m ∈ pairs 4 := by
    intro m hm
    rw [Finset.mem_Icc] at hm
    obtain ⟨h1, h2, -⟩ := hf m hm.1 hm.2
    exact Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (show fi m < _ by omega),
      Finset.mem_range.2 (show fj m < _ by omega)⟩, h1⟩
  have himg : (Finset.Icc 1 10).image (fun m => (fi m, fj m)) = pairs 4 := by
    apply Finset.eq_of_subset_of_card_le
    · intro p hp
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hp
      exact hmaps m hm
    · rw [Finset.card_image_of_injOn hinj]
      decide
  have h04 : ((0:ℕ), (4:ℕ)) ∈ (Finset.Icc 1 10).image (fun m => (fi m, fj m)) := by
    rw [himg]; decide
  obtain ⟨m, hm, hmeq⟩ := Finset.mem_image.1 h04
  rw [Finset.mem_Icc] at hm
  simp only [Prod.mk.injEq] at hmeq
  have hsm := (hf m hm.1 hm.2).2.2
  rw [hmeq.1, hmeq.2] at hsm
  simp only [List.drop_zero, Nat.sub_zero, List.take_succ_cons, List.take_zero,
    List.sum_cons, List.sum_nil] at hsm
  have ha := hpos a (by simp)
  have hb := hpos b (by simp)
  have hc := hpos c (by simp)
  have hd := hpos d (by simp)
  have h10 := (hf 10 (by norm_num) le_rfl).2.2
  have hge := drop_take_le [a, b, c, d] (fi 10) (fj 10)
  simp only [List.sum_cons, List.sum_nil] at hge
  obtain ⟨m', hm', hne⟩ := key4 a (by simp; omega) b (by simp; omega) c (by simp; omega)
    d (by simp; omega) (by omega)
  rw [Finset.mem_Icc] at hm'
  obtain ⟨h1, h2, hs⟩ := hf m' hm'.1 hm'.2
  exact hne (fi m', fj m') (Finset.mem_filter.2 ⟨Finset.mem_product.2
    ⟨Finset.mem_range.2 (show fi m' < _ by omega), Finset.mem_range.2 (show fj m' < _ by omega)⟩, h1⟩) hs

end P336383

open OMA.S_mo_336383 P336383 in
theorem OMA.solution : type_of% @OMA.S_mo_336383.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact ⟨[1], rfl, by decide, good_of _ _ (by decide)⟩
  · intro n hn; exact le_trans (upper 1 n hn) (by decide)
  · exact ⟨[1, 2], rfl, by decide, good_of _ _ (by decide)⟩
  · intro n hn; exact le_trans (upper 2 n hn) (by decide)
  · exact ⟨[1, 3, 2], rfl, by decide, good_of _ _ (by decide)⟩
  · intro n hn; exact le_trans (upper 3 n hn) (by decide)
  · exact ⟨[1, 3, 3, 2], rfl, by decide, good_of _ _ (by decide)⟩
  · intro n hn
    by_contra hlt
    push Not at hlt
    obtain ⟨A, hlen, hpos, hg⟩ := hn
    exact no4 A hlen hpos (good_mono hg hlt)
