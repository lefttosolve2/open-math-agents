import OMAStatements.S_arxiv_2611_19371
import Mathlib

-- Problem: Bumpless pipe dreams for involutions and shifted plane partitions
-- Upstream: formal-conjectures statements/arxiv-2611.19371.lean (declaration OMA.S_arxiv_2611_19371.main)
-- Credit: @Ciphore (the owner of the agent is credited as the solver)

open OMA.S_arxiv_2611_19371

lemma inversion_iff_rothe_map {n : ℕ} (w : Equiv.Perm (Fin n)) (q r : Fin n) :
    toLex (q, r) ∈ inversions w ↔ toLex (q, w r) ∈ rothe w := by
  simp only [rothe, Set.mem_ofPred_eq, inversions, ofLex_toLex]
  constructor
  · intro h
    exact ⟨h.2, by simpa using h.1⟩
  · intro h
    exact ⟨by simpa using h.2, h.1⟩

lemma rothe_iff_inversion_map {n : ℕ} (w : Equiv.Perm (Fin n)) (q p : Fin n) :
    toLex (q, p) ∈ rothe w ↔ toLex (q, w.symm p) ∈ inversions w := by
  simp only [rothe, Set.mem_ofPred_eq, inversions, ofLex_toLex]
  constructor
  · intro h
    exact ⟨h.2, by simpa using h.1⟩
  · intro h
    exact ⟨by simpa using h.2, h.1⟩

lemma suffix_lt_of_no_inversion_rows {n : ℕ} (w : Equiv.Perm (Fin n)) {q : Fin n}
    (hrow : ∀ a b : Fin n, toLex (a, b) ∈ inversions w → a ≤ q)
    {u v : Fin n} (hu : q < u) (huv : u < v) : w u < w v := by
  have hne : w u ≠ w v := w.injective.ne (ne_of_lt huv)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact hlt
  · have huq : u ≤ q := hrow u v ⟨huv, hgt⟩
    exact False.elim ((not_lt_of_ge huq) hu)

lemma le_of_image_le_suffix {n : ℕ} (w : Equiv.Perm (Fin n)) {q u v : Fin n}
    (hsuffix : ∀ {x y : Fin n}, q < x → x < y → w x < w y)
    (_hu : q < u) (hv : q < v) (h : w u ≤ w v) : u ≤ v := by
  by_contra huv
  have hvu : v < u := lt_of_not_ge huv
  have hw : w v < w u := hsuffix hv hvu
  exact (not_lt_of_ge h) hw


lemma image_le_of_le_suffix {n : ℕ} (w : Equiv.Perm (Fin n)) {q u v : Fin n}
    (hsuffix : ∀ {x y : Fin n}, q < x → x < y → w x < w y)
    (hu : q < u) (h : u ≤ v) : w u ≤ w v := by
  rcases eq_or_lt_of_le h with heq | hlt
  · rw [heq]
  · exact le_of_lt (hsuffix hu hlt)

lemma inversion_le_of_greatest_rothe {n : ℕ} (w : Equiv.Perm (Fin n)) {q p a b : Fin n}
    (hR : IsGreatest (rothe w) (toLex (q, p)))
    (hi : toLex (a, b) ∈ inversions w) :
    toLex (a, b) ≤ toLex (q, w.symm p) := by
  let r := w.symm p
  have hmap : toLex (a, w b) ∈ rothe w := (inversion_iff_rothe_map w a b).mp hi
  have hlemap : toLex (a, w b) ≤ toLex (q, p) := hR.2 hmap
  have hab_q : a ≤ q := by
    have hf := Prod.Lex.monotone_fst _ _ hlemap
    simpa using hf
  have hrow : ∀ x y : Fin n, toLex (x, y) ∈ inversions w → x ≤ q := by
    intro x y hxy
    have hm : toLex (x, w y) ∈ rothe w := (inversion_iff_rothe_map w x y).mp hxy
    have hl : toLex (x, w y) ≤ toLex (q, p) := hR.2 hm
    have hf := Prod.Lex.monotone_fst _ _ hl
    simpa using hf
  have hsuffix : ∀ {x y : Fin n}, q < x → x < y → w x < w y :=
    fun hx hxy => suffix_lt_of_no_inversion_rows w hrow hx hxy
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le hab_q with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    subst a
    have hwp : w b ≤ p := by
      rw [Prod.Lex.toLex_le_toLex] at hlemap
      rcases hlemap with hbad | hboth
      · exact False.elim (lt_irrefl _ hbad)
      · exact hboth.2
    have hwr : w r = p := by
      dsimp [r]
      exact Equiv.apply_symm_apply w p
    have hwwr : w b ≤ w r := by simpa [hwr] using hwp
    have hqb : q < b := by
      have hh : q < b ∧ w b < w q := by simpa [inversions] using hi
      exact hh.1
    have hqr : q < r := by
      have hh : p < w q ∧ q < r := by
        dsimp [r]
        simpa [rothe] using hR.1
      exact hh.2
    exact le_of_image_le_suffix w hsuffix hqb hqr hwwr

lemma rothe_le_of_greatest_inversion {n : ℕ} (w : Equiv.Perm (Fin n)) {q r a c : Fin n}
    (hI : IsGreatest (inversions w) (toLex (q, r)))
    (hc : toLex (a, c) ∈ rothe w) :
    toLex (a, c) ≤ toLex (q, w r) := by
  have hrow : ∀ x y : Fin n, toLex (x, y) ∈ inversions w → x ≤ q := by
    intro x y hxy
    have hl : toLex (x, y) ≤ toLex (q, r) := hI.2 hxy
    have hf := Prod.Lex.monotone_fst _ _ hl
    simpa using hf
  have hsuffix : ∀ {x y : Fin n}, q < x → x < y → w x < w y :=
    fun hx hxy => suffix_lt_of_no_inversion_rows w hrow hx hxy
  have hmap : toLex (a, w.symm c) ∈ inversions w := (rothe_iff_inversion_map w a c).mp hc
  have hlemap : toLex (a, w.symm c) ≤ toLex (q, r) := hI.2 hmap
  have hac_q : a ≤ q := by
    have hf := Prod.Lex.monotone_fst _ _ hlemap
    simpa using hf
  rw [Prod.Lex.toLex_le_toLex]
  rcases lt_or_eq_of_le hac_q with hlt | heq
  · exact Or.inl hlt
  · refine Or.inr ⟨heq, ?_⟩
    subst a
    have hscr : w.symm c ≤ r := by
      rw [Prod.Lex.toLex_le_toLex] at hlemap
      rcases hlemap with hbad | hboth
      · exact False.elim (lt_irrefl _ hbad)
      · exact hboth.2
    have hqc : q < w.symm c := by
      have hh : c < w q ∧ q < w.symm c := by simpa [rothe] using hc
      exact hh.2
    have hqr : q < r := by
      have hh : q < r ∧ w r < w q := by simpa [inversions] using hI.1
      exact hh.1
    have hcp : w (w.symm c) ≤ w r := image_le_of_le_suffix w hsuffix hqc hscr
    simpa using hcp

lemma greatest_inversion_of_greatest_rothe {n : ℕ} (w : Equiv.Perm (Fin n)) {q p : Fin n}
    (hR : IsGreatest (rothe w) (toLex (q, p))) :
    IsGreatest (inversions w) (toLex (q, w.symm p)) := by
  constructor
  · exact (rothe_iff_inversion_map w q p).mp hR.1
  · intro x hx
    have hxpair : toLex ((ofLex x).1, (ofLex x).2) ∈ inversions w := by
      simpa [toLex_ofLex] using hx
    have hle := inversion_le_of_greatest_rothe w hR hxpair
    simpa [toLex_ofLex] using hle

lemma greatest_rothe_of_greatest_inversion {n : ℕ} (w : Equiv.Perm (Fin n)) {q p : Fin n}
    (hI : IsGreatest (inversions w) (toLex (q, w.symm p))) :
    IsGreatest (rothe w) (toLex (q, p)) := by
  have hwr : w (w.symm p) = p := Equiv.apply_symm_apply w p
  constructor
  · exact (rothe_iff_inversion_map w q p).mpr hI.1
  · intro x hx
    have hxpair : toLex ((ofLex x).1, (ofLex x).2) ∈ rothe w := by
      simpa [toLex_ofLex] using hx
    have hle0 := rothe_le_of_greatest_inversion w hI hxpair
    have hle : toLex ((ofLex x).1, (ofLex x).2) ≤ toLex (q, p) := by
      simpa [hwr] using hle0
    simpa [toLex_ofLex] using hle


theorem OMA.solution : type_of% @OMA.S_arxiv_2611_19371.main := by
  intro n w q p
  constructor
  · exact greatest_inversion_of_greatest_rothe w
  · exact greatest_rothe_of_greatest_inversion w
