import OMAStatements.S_arxiv_1912_07733
import Mathlib

open OMA.S_arxiv_1912_07733

/- Formalization of Lemma 2.1 in Lingfu Zhang, arXiv:1912.07733.
   Replacing a segment by a competitor changes the global score by
   exactly the difference of their two local scores. -/
private theorem restrictGeodesic {w a b p} (hp : IsGeodesic w a b (p a) (p b) p)
    {m n : ℤ} (ham : a ≤ m) (_hmn : m ≤ n) (hnb : n ≤ b) :
    IsGeodesic w m n (p m) (p n) p := by
  refine ⟨⟨rfl, rfl, fun t ht => hp.1.2.2 t ⟨ham.trans ht.1, ht.2.trans_le hnb⟩⟩, ?_⟩
  intro q hq
  let r := fun t => if m ≤ t ∧ t ≤ n then q t else p t
  have inside {t} (ht : m ≤ t ∧ t ≤ n) : r t = q t := if_pos ht
  have outside {t} (ht : t ≤ m ∨ n ≤ t) : r t = p t := by
    by_cases h : m ≤ t ∧ t ≤ n
    · rw [inside h]
      rcases ht with h' | h'
      · simpa [le_antisymm h' h.1] using hq.1
      · simpa [le_antisymm h.2 h'] using hq.2.1
    · exact if_neg h
  have hr : IsPath a b (p a) (p b) r := by
    refine ⟨outside (.inl ham), outside (.inr hnb), ?_⟩
    intro t ht
    by_cases h : m ≤ t ∧ t < n
    · rw [inside (t := t+1) ⟨by omega, by omega⟩, inside ⟨h.1, h.2.le⟩]
      exact hq.2.2 t h
    · rw [outside (t := t+1) (by omega), outside (t := t) (by omega)]
      exact hp.1.2.2 t ht
  have delta : score w a b r - score w a b p = score w m n q - score w m n p := by
    simp only [score, ← Finset.sum_sub_distrib]
    calc
      _ = ∑ t ∈ Finset.Ico m n, (w (vertex r t) - w (vertex p t)) := by
        symm
        refine Finset.sum_subset (fun t ht => ?_) ?_
        · rw [Finset.mem_Ico] at ht ⊢
          exact ⟨ham.trans ht.1, ht.2.trans_le hnb⟩
        · intro t _ ht
          rw [Finset.mem_Ico] at ht
          simp [vertex, outside (t := t) (by omega)]
      _ = _ := by
        apply Finset.sum_congr rfl
        intro t ht
        obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp ht
        simp [vertex, inside ⟨hl, hu.le⟩]
  obtain ⟨hbest, heq⟩ := hp.2 r hr
  refine ⟨by linarith, ?_⟩
  intro h t ht
  rw [← inside ht]
  exact heq (by linarith) ⟨ham.trans ht.1, ht.2.trans hnb⟩

theorem OMA.solution : type_of% @OMA.S_arxiv_1912_07733.main := by
  intro w a b c d p q _ _ hp hq
  classical
  let common := (Finset.Icc a b).filter fun t => c ≤ t ∧ t ≤ d ∧ p t = q t
  have mem {t} : t ∈ common ↔ (a ≤ t ∧ t ≤ b) ∧ c ≤ t ∧ t ≤ d ∧ p t = q t := by
    simp [common]
  by_cases h : common.Nonempty
  · right
    let m := common.min' h
    let n := common.max' h
    have hm := mem.mp (common.min'_mem h)
    have hn := mem.mp (common.max'_mem h)
    have hmn : m ≤ n := common.min'_le n (common.max'_mem h)
    have hp' := restrictGeodesic hp hm.1.1 hmn hn.1.2
    have hq' := restrictGeodesic hq hm.2.1 hmn hn.2.2.1
    have em : p m = q m := hm.2.2.2
    have en : p n = q n := hn.2.2.2
    have qpath : IsPath m n (p m) (p n) q := by rw [em, en]; exact hq'.1
    have ppath : IsPath m n (q m) (q n) p := by rw [← em, ← en]; exact hp'.1
    have agree := (hp'.2 q qpath).2 (le_antisymm (hp'.2 q qpath).1 (hq'.2 p ppath).1)
    refine ⟨m, n, p, hmn, hp', ?_⟩
    ext z
    constructor
    · rintro ⟨⟨ht, hpz⟩, ⟨hu, hqz⟩⟩
      have hz := mem.mpr ⟨ht, hu.1, hu.2, hpz.trans hqz.symm⟩
      exact ⟨⟨common.min'_le _ hz, common.le_max' _ hz⟩, hpz⟩
    · rintro ⟨ht, hpz⟩
      exact ⟨⟨⟨hm.1.1.trans ht.1, ht.2.trans hn.1.2⟩, hpz⟩,
        ⟨⟨hm.2.1.trans ht.1, ht.2.trans hn.2.2.1⟩, (agree ht).trans hpz⟩⟩
  · left
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro z ⟨⟨ht, hpz⟩, ⟨hu, hqz⟩⟩
    exact h ⟨_, mem.mpr ⟨ht, hu.1, hu.2, hpz.trans hqz.symm⟩⟩
