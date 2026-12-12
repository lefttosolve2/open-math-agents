import OMAStatements.S_oeis_a400792

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Tactic.ByContra

open OMA.S_oeis_a400792

namespace A400792Proof

private lemma seen_mono : Monotone seen :=
  monotone_nat_of_le_succ fun _ => Finset.subset_insert _ _

private lemma one_mem (t : ℕ) : 1 ∈ seen t :=
  seen_mono t.zero_le (by simp [seen])

private lemma pick_ok (t : ℕ) : eligible (seen t) (pick (seen t)) := by
  refine Nat.sInf_mem (s := {k | eligible (seen t) k}) ?_
  set s := seen t
  let m := s.sup id + 2
  let k := m.factorial
  have lt {x} (hx : x ∈ s) : x < k := by
    have : x ≤ s.sup id := Finset.le_sup (f := id) hx
    have := Nat.self_le_factorial m
    omega
  have hg : (s.filter fun x => x < k ∧ x.Coprime k) = {1} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨hx, _, hc⟩ => ?_, fun h => h ▸ ⟨one_mem t, lt (one_mem t), Nat.coprime_one_left _⟩⟩
    by_cases hz : x = 0
    · subst x; have := lt (one_mem t); simp at hc; omega
    · have hxm : x ≤ m := by have : x ≤ s.sup id := Finset.le_sup (f := id) hx; omega
      have hd : x ∣ k := Nat.dvd_factorial (Nat.pos_of_ne_zero hz) hxm
      simpa [Nat.coprime_iff_gcd_eq_one, Nat.gcd_eq_left hd] using hc
  have hb : (s.filter fun x => k < x ∧ ¬ x.Coprime k) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun x hx h => (lt hx).asymm h.1
  exact ⟨k, m.factorial_pos, fun h => (lt h).false, by simp [good, bad, hg, hb]⟩

private lemma pick_min {t k} (h : eligible (seen t) k) : pick (seen t) ≤ k :=
  Nat.sInf_le (s := {j | eligible (seen t) j}) h

private lemma seen_card (t : ℕ) : (seen t).card = t + 1 := by
  induction t with
  | zero => rfl
  | succ t ih => simp [seen, (pick_ok t).2.1, ih]

private lemma pick0 : pick (seen 0) = 2 := by
  have ⟨h1, h2, _⟩ := pick_ok 0
  have hne : pick (seen 0) ≠ 1 := Finset.notMem_singleton.mp h2
  have := pick_min (t := 0) (k := 2) (by unfold eligible good bad; decide)
  omega

private lemma a_mem : ∀ t, a t ∈ seen t
  | 0 => by simp [a, seen]
  | _ + 1 => by simp [a, seen]

private lemma seen_range {t x} (hx : x ∈ seen t) : x ∈ Set.range a := by
  induction t with
  | zero => exact ⟨0, (Finset.mem_singleton.mp hx).symm⟩
  | succ t ih => exact (Finset.mem_insert.mp hx).elim (fun h => ⟨t + 1, h.symm⟩) ih

private lemma bdd_bad {k} (hk : 0 < k) (hm : ∀ t, k ∉ seen t) :
    ∃ M, ∀ t x, x ∈ seen t → k < x → ¬ x.Coprime k → x ≤ M := by
  have hpos (t : ℕ) : bad (seen t) k < good (seen t) k := by
    induction t with
    | zero =>
      have hlt : 1 < k := by have := hm 0; simp [seen] at this; omega
      simp [seen, good, bad, Finset.filter_singleton, hlt, Nat.not_lt_of_ge hlt.le]
    | succ t ih =>
      have hg : good (seen t) k ≤ good (seen (t + 1)) k :=
        Finset.card_le_card (Finset.filter_subset_filter _ (seen_mono t.le_succ))
      by_cases hbad : k < pick (seen t) ∧ ¬ (pick (seen t)).Coprime k
      · have hne : good (seen t) k ≠ bad (seen t) k + 1 := fun he =>
          (Nat.not_le_of_lt hbad.1) (pick_min ⟨hk, hm t, he⟩)
        have hb : bad (seen (t + 1)) k = bad (seen t) k + 1 := by
          simp only [bad, seen, Finset.filter_insert, if_pos hbad]
          exact Finset.card_insert_of_notMem fun h => (pick_ok t).2.1 (Finset.mem_filter.mp h).1
        omega
      · have hb : bad (seen (t + 1)) k = bad (seen t) k := by
          simp only [bad, seen, Finset.filter_insert, if_neg hbad]
        omega
  by_contra! h
  have hgrow : ∀ n, ∃ t, n ≤ bad (seen t) k := fun n => by
    induction n with
    | zero => exact ⟨0, Nat.zero_le _⟩
    | succ n ih =>
      obtain ⟨t, ht⟩ := ih
      obtain ⟨t', x, hx, hkx, hnc, hM⟩ := h (max k ((seen t).sup id))
      refine ⟨max t t', ?_⟩
      have hnx : x ∉ (seen t).filter fun y => k < y ∧ ¬ y.Coprime k := fun h => by
        have : x ≤ (seen t).sup id := Finset.le_sup (f := id) (Finset.mem_filter.mp h).1; omega
      have hsub : insert x ((seen t).filter fun y => k < y ∧ ¬ y.Coprime k) ⊆
          (seen (max t t')).filter fun y => k < y ∧ ¬ y.Coprime k :=
        Finset.insert_subset_iff.mpr
          ⟨Finset.mem_filter.mpr ⟨seen_mono (le_max_right _ _) hx, hkx, hnc⟩,
           Finset.filter_subset_filter _ (seen_mono (le_max_left _ _))⟩
      have := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnx] at this
      exact le_trans (Nat.succ_le_succ ht) this
  obtain ⟨t, ht⟩ := hgrow k
  have hgk : good (seen t) k ≤ k := by
    simpa [good] using Finset.card_le_card
      (fun x hx => Finset.mem_range.mpr (Finset.mem_filter.mp hx).2.1 :
        (seen t).filter (fun x => x < k ∧ x.Coprime k) ⊆ Finset.range k)
  have := hpos t; omega

private lemma even_unbounded (B : ℕ) : ∃ t x, x ∈ seen t ∧ B < x ∧ 2 ∣ x := by
  by_contra! h
  let L := max B 2
  have hb (t : ℕ) : ∀ x ∈ seen t, x ≤ L := by
    induction t with
    | zero => intro x hx; simp [seen] at hx; omega
    | succ t ih =>
      intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
      · by_contra! hbig
        set k := pick (seen t)
        have hodd : Odd k := Nat.not_even_iff_odd.mp fun he =>
          h (t + 1) k (Finset.mem_insert_self _ _) (by omega) he.two_dvd
        have ht : 1 ≤ t := by
          by_contra! ht; have : t = 0 := by omega
          subst this; have := pick0; omega
        have h2 : 2 ∈ seen t := seen_mono ht (by rw [seen, pick0]; exact Finset.mem_insert_self _ _)
        have hlo : 2 ≤ good (seen t) k := by
          have : ({1, 2} : Finset ℕ) ⊆ (seen t).filter fun x => x < k ∧ x.Coprime k := by
            intro y hy; simp only [Finset.mem_insert, Finset.mem_singleton] at hy
            rcases hy with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨one_mem t, by omega, Nat.coprime_one_left _⟩
            · exact Finset.mem_filter.mpr ⟨h2, by omega, hodd.coprime_two_left⟩
          simpa [good] using Finset.card_le_card this
        have hhi : bad (seen t) k = 0 := Finset.card_eq_zero.mpr <|
          Finset.filter_eq_empty_iff.mpr fun y hy h => by have := ih y hy; omega
        have hscore : good (seen t) k = bad (seen t) k + 1 := (pick_ok t).2.2
        omega
      · exact ih x hx
  have := Finset.card_le_card (s := seen (L + 1)) (t := Finset.range (L + 1))
    fun x hx => Finset.mem_range.mpr (Nat.lt_succ_of_le (hb _ x hx))
  rw [seen_card, Finset.card_range] at this; omega

private lemma not_coprime {d x k : ℕ} (hd : 1 < d) (hx : d ∣ x) (hk : d ∣ k) : ¬ x.Coprime k :=
  fun hc => by have := Nat.le_of_dvd Nat.zero_lt_one (hc.gcd_eq_one ▸ Nat.dvd_gcd hx hk); omega

private lemma even_obs {k} (hk : 0 < k) (h2 : 2 ∣ k) : ∃ t, k ∈ seen t := by
  by_contra! hm
  obtain ⟨M, hM⟩ := bdd_bad hk hm
  obtain ⟨t, x, hx, hlt, hx2⟩ := even_unbounded (max k M)
  have := hM t x hx (by omega) (not_coprime (by decide) hx2 h2); omega

end A400792Proof

open A400792Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a400792.main := by
  refine ⟨fun i j he => ?_, Set.Subset.antisymm ?_ fun k hk => ?_⟩
  · have hlt (u v : ℕ) (h : u < v) (heq : a u = a v) : False := by
      obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : v ≠ 0)
      change a u = pick (seen t) at heq
      exact (pick_ok t).2.1 (heq ▸ seen_mono (by omega) (a_mem u))
    by_contra h
    exact (lt_or_gt_of_ne h).elim (fun h' => hlt _ _ h' he) (fun h' => hlt _ _ h' he.symm)
  · rintro _ ⟨_ | t, rfl⟩
    · decide
    · exact (pick_ok t).1
  · change 0 < k at hk
    by_cases h1 : k = 1
    · exact seen_range (h1 ▸ one_mem 0)
    · suffices ∃ t, k ∈ seen t from let ⟨_, hx⟩ := this; seen_range hx
      by_contra! hm
      obtain ⟨M, hM⟩ := bdd_bad hk hm
      let x := 2 * k * (M + k + 1)
      have hl : M + k + 1 ≤ x := by simpa [x] using Nat.mul_le_mul_right (M + k + 1) (show 1 ≤ 2 * k by omega)
      obtain ⟨t, hx⟩ := even_obs (k := x) (by omega) (dvd_mul_of_dvd_left (dvd_mul_right 2 k) _)
      have := hM t x hx (by omega) (not_coprime (by omega) (dvd_mul_of_dvd_left (dvd_mul_left k 2) _) dvd_rfl)
      omega
