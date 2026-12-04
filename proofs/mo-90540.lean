import OMAStatements.S_mo_90540
import Mathlib

namespace OMA.MO90540
open OMA.S_mo_90540

/-- `w` has a strictly decreasing subsequence of length `k`. -/
def Dk (w : List ℕ) (k : ℕ) : Prop := ∃ s : List ℕ, s.Sublist w ∧ s.Pairwise (· > ·) ∧ s.length = k

/-- A congruence coarser than Knuth equivalence. -/
def KEq (w u : List ℕ) : Prop := ∀ p q : List ℕ, ∀ k, Dk (p ++ w ++ q) k ↔ Dk (p ++ u ++ q) k

theorem KEq.refl (w : List ℕ) : KEq w w := fun _ _ _ => Iff.rfl

theorem KEq.trans {a b c : List ℕ} (h1 : KEq a b) (h2 : KEq b c) : KEq a c :=
  fun p q k => (h1 p q k).trans (h2 p q k)

theorem KEq.cong {w u : List ℕ} (h : KEq w u) (p0 q0 : List ℕ) :
    KEq (p0 ++ w ++ q0) (p0 ++ u ++ q0) := by
  intro p q k
  have := h (p ++ p0) (q0 ++ q) k
  simpa [List.append_assoc] using this

def Repl (l l' : List ℕ) : Prop := ∀ sl : List ℕ, sl.Sublist l → sl.Pairwise (· > ·) →
  ∃ sl' : List ℕ, sl'.Sublist l' ∧ sl'.Pairwise (· > ·) ∧ sl'.length = sl.length ∧
    ∀ c ∈ sl', ∃ c1 ∈ sl, ∃ c2 ∈ sl, c2 ≤ c ∧ c ≤ c1

theorem transport {l l' : List ℕ} (H : Repl l l') (p q : List ℕ) (k : ℕ) :
    Dk (p ++ l ++ q) k → Dk (p ++ l' ++ q) k := by
  rintro ⟨s, hs, hp, hk⟩
  obtain ⟨s12, s3, rfl, h12, h3⟩ := List.sublist_append_iff.1 hs
  obtain ⟨s1, s2, rfl, h1, h2⟩ := List.sublist_append_iff.1 h12
  rw [List.pairwise_append, List.pairwise_append] at hp
  obtain ⟨⟨hp1, hp2, hp12⟩, hp3, hp123⟩ := hp
  obtain ⟨sl', hsl', hpl', hlen, hc⟩ := H s2 h2 hp2
  refine ⟨s1 ++ sl' ++ s3, (h1.append hsl').append h3, ?_, ?_⟩
  · rw [List.pairwise_append, List.pairwise_append]
    refine ⟨⟨hp1, hpl', ?_⟩, hp3, ?_⟩
    · intro a ha c hc'
      obtain ⟨c1, hc1, c2, hc2, h21, h1c⟩ := hc c hc'
      exact lt_of_le_of_lt h1c (hp12 a ha c1 hc1)
    · intro a ha b hb
      rcases List.mem_append.1 ha with ha | ha
      · exact hp123 a (List.mem_append_left _ ha) b hb
      · obtain ⟨c1, hc1, c2, hc2, h21, h1c⟩ := hc a ha
        exact lt_of_lt_of_le (hp123 c2 (List.mem_append_right _ hc2) b hb) h21
  · simp only [List.length_append] at hk ⊢
    omega

theorem keq_of {l l' : List ℕ} (H : Repl l l') (H' : Repl l' l) : KEq l l' :=
  fun p q k => ⟨transport H p q k, transport H' p q k⟩

theorem repl_self_of {l l' : List ℕ}
    (H : ∀ sl : List ℕ, sl.Sublist l → sl.Pairwise (· > ·) → sl.Sublist l') : Repl l l' :=
  fun sl h hp => ⟨sl, H sl h hp, hp, rfl, fun c hc => ⟨c, hc, c, hc, le_rfl, le_rfl⟩⟩

/-- Knuth relation `y z x ≡ y x z` for `x < y ≤ z`. -/
theorem knuth1 {x y z : ℕ} (h1 : x < y) (h2 : y ≤ z) : KEq [y, z, x] [y, x, z] := by
  apply keq_of
  · intro sl hsl hp
    simp [List.sublist_cons_iff] at hsl
    rcases hsl with ((rfl | rfl) | ⟨r, rfl, rfl | rfl⟩) | ⟨r, rfl, (rfl | rfl) | ⟨r1, rfl, rfl | rfl⟩⟩
    all_goals first
      | (simp at hp <;> omega)
      | (refine ⟨_, ?_, hp, rfl, fun c hc => ⟨c, hc, c, hc, le_rfl, le_rfl⟩⟩
         simp [List.sublist_cons_iff]
         done)
      | skip
    refine ⟨[y, x], by simp, by simp; omega, rfl, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨z, by simp, x, by simp, by omega, by omega⟩
    · exact ⟨c, by simp, c, by simp, le_rfl, le_rfl⟩
  · apply repl_self_of
    intro sl hsl hp
    simp [List.sublist_cons_iff] at hsl
    rcases hsl with ((rfl | rfl) | ⟨r, rfl, rfl | rfl⟩) | ⟨r, rfl, (rfl | rfl) | ⟨r1, rfl, rfl | rfl⟩⟩
    all_goals first
      | (simp at hp <;> omega)
      | simp
      | simp [List.sublist_cons_iff]

/-- Knuth relation `x z y ≡ z x y` for `x ≤ y < z`. -/
theorem knuth2 {x y z : ℕ} (h1 : x ≤ y) (h2 : y < z) : KEq [x, z, y] [z, x, y] := by
  apply keq_of
  · apply repl_self_of
    intro sl hsl hp
    simp [List.sublist_cons_iff] at hsl
    rcases hsl with ((rfl | rfl) | ⟨r, rfl, rfl | rfl⟩) | ⟨r, rfl, (rfl | rfl) | ⟨r1, rfl, rfl | rfl⟩⟩
    all_goals first
      | (simp at hp <;> omega)
      | simp
      | simp [List.sublist_cons_iff]
  · intro sl hsl hp
    simp [List.sublist_cons_iff] at hsl
    rcases hsl with ((rfl | rfl) | ⟨r, rfl, rfl | rfl⟩) | ⟨r, rfl, (rfl | rfl) | ⟨r1, rfl, rfl | rfl⟩⟩
    all_goals first
      | (simp at hp <;> omega)
      | (refine ⟨_, ?_, hp, rfl, fun c hc => ⟨c, hc, c, hc, le_rfl, le_rfl⟩⟩
         simp [List.sublist_cons_iff]
         done)
      | skip
    refine ⟨[z, y], by simp [List.sublist_cons_iff], by simp; omega, rfl, ?_⟩
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact ⟨c, by simp, x, by simp, by omega, le_rfl⟩
    · exact ⟨z, by simp, x, by simp, by omega, by omega⟩

theorem rowIns_spec (r : List ℕ) (x : ℕ) :
    ((rowIns r x).2 = none ∧ (rowIns r x).1 = r ++ [x] ∧ ∀ a ∈ r, a ≤ x) ∨
    (∃ u y v, (rowIns r x).2 = some y ∧ r = u ++ y :: v ∧ (rowIns r x).1 = u ++ x :: v ∧
      (∀ a ∈ u, a ≤ x) ∧ x < y) := by
  induction r with
  | nil => left; simp [rowIns]
  | cons a r ih =>
    by_cases h : x < a
    · right
      exact ⟨[], a, r, by simp [rowIns, h], rfl, by simp [rowIns, h], by simp, h⟩
    · have ha : a ≤ x := by omega
      rcases ih with ⟨h1, h2, h3⟩ | ⟨u, y, v, h1, h2, h3, h4, h5⟩
      · left
        refine ⟨by simp [rowIns, h, h1], by simp [rowIns, h, h2], ?_⟩
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact h3 b hb
      · right
        refine ⟨a :: u, y, v, by simp [rowIns, h, h1], by simp [h2], by simp [rowIns, h, h3], ?_, h5⟩
        intro b hb
        simp only [List.mem_cons] at hb
        rcases hb with rfl | hb
        · exact ha
        · exact h4 b hb

theorem push_x (x : ℕ) : ∀ (v : List ℕ) (a : ℕ), x < a → (a :: v).Pairwise (· ≤ ·) →
    KEq (a :: (v ++ [x])) (a :: x :: v)
  | [], a, _, _ => KEq.refl _
  | b :: v, a, hxa, hs => by
    have hab : a ≤ b := List.rel_of_pairwise_cons hs (by simp)
    have hs' : (b :: v).Pairwise (· ≤ ·) := hs.of_cons
    have ih := push_x x v b (by omega) hs'
    have h1 : KEq (a :: b :: (v ++ [x])) (a :: b :: x :: v) := by
      have := ih.cong [a] []
      simpa using this
    have h2 : KEq (a :: b :: x :: v) (a :: x :: b :: v) := by
      have := (knuth1 (x := x) (y := a) (z := b) hxa hab).cong [] v
      simpa using this
    simpa using h1.trans h2

theorem push_y : ∀ (u : List ℕ) (c y : ℕ), u.Pairwise (· ≤ ·) → (∀ a ∈ u, a ≤ c) → c < y →
    KEq (u ++ [y, c]) (y :: (u ++ [c]))
  | [], c, y, _, _, _ => by simpa using KEq.refl [y, c]
  | a :: u, c, y, hs, hc, hy => by
    have ih := push_y u c y hs.of_cons (fun b hb => hc b (by simp [hb])) hy
    have h1 : KEq (a :: (u ++ [y, c])) (a :: y :: (u ++ [c])) := by
      simpa using ih.cong [a] []
    obtain ⟨d, rest, hd, hda⟩ : ∃ d rest, u ++ [c] = d :: rest ∧ a ≤ d := by
      cases u with
      | nil => exact ⟨c, [], rfl, hc a (by simp)⟩
      | cons e u' => exact ⟨e, u' ++ [c], rfl, List.rel_of_pairwise_cons hs (by simp)⟩
    have hdy : d < y := by
      have hdm : d ∈ u ++ [c] := by rw [hd]; simp
      rcases List.mem_append.1 hdm with hdm | hdm
      · have := hc d (by simp [hdm]); omega
      · simp at hdm; omega
    have h2 : KEq (a :: y :: d :: rest) (y :: a :: d :: rest) := by
      simpa using (knuth2 (x := a) (y := d) (z := y) hda hdy).cong [] rest
    rw [hd] at h1
    have e : y :: (a :: u ++ [c]) = y :: a :: d :: rest := by simp [hd]
    rw [e]
    simpa using h1.trans h2

theorem row_knuth (r : List ℕ) (x y : ℕ) (hs : r.Pairwise (· ≤ ·))
    (h : (rowIns r x).2 = some y) : KEq (r ++ [x]) (y :: (rowIns r x).1) := by
  rcases rowIns_spec r x with ⟨h1, _, _⟩ | ⟨u, y', v, h1, h2, h3, h4, h5⟩
  · rw [h] at h1; exact absurd h1 (by simp)
  · rw [h] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    rw [h3]
    subst h2
    rw [List.pairwise_append] at hs
    obtain ⟨hsu, hsyv, _⟩ := hs
    have s1 : KEq (u ++ (y :: (v ++ [x]))) (u ++ (y :: x :: v)) := by
      simpa using (push_x x v y h5 hsyv).cong u []
    have s2 : KEq (u ++ (y :: x :: v)) (y :: (u ++ x :: v)) := by
      simpa using (push_y u x y hsu h4 h5).cong [] v
    simpa using s1.trans s2

/-- Reading word: rows from bottom to top. -/
def rd : List (List ℕ) → List ℕ
  | [] => []
  | r :: T => rd T ++ r

def Good : List (List ℕ) → Prop
  | [] => True
  | r :: T => r ≠ [] ∧ r.Pairwise (· ≤ ·) ∧ Good T ∧ ∀ s ∈ T.head?, r.headD 0 < s.headD 0

theorem rd_tabIns : ∀ (T : List (List ℕ)) (x : ℕ), Good T → KEq (rd T ++ [x]) (rd (tabIns T x))
  | [], x, _ => by simpa [rd, tabIns] using KEq.refl [x]
  | r :: T, x, hG => by
    obtain ⟨_, hs, hG', _⟩ := hG
    rcases rowIns_spec r x with ⟨h1, h2, _⟩ | ⟨u, y, v, h1, _, _, _, _⟩
    · have e : tabIns (r :: T) x = (r ++ [x]) :: T := by simp [tabIns, h1, h2]
      rw [e]
      simpa [rd] using KEq.refl (rd T ++ r ++ [x])
    · have e : tabIns (r :: T) x = (rowIns r x).1 :: tabIns T y := by simp [tabIns, h1]
      rw [e]
      have hrow := row_knuth r x y hs h1
      have ih := rd_tabIns T y hG'
      have a1 : KEq (rd T ++ (r ++ [x])) (rd T ++ (y :: (rowIns r x).1)) := by
        simpa using hrow.cong (rd T) []
      have a2 : KEq (rd T ++ (y :: (rowIns r x).1)) (rd (tabIns T y) ++ (rowIns r x).1) := by
        simpa using ih.cong [] (rowIns r x).1
      simpa [rd] using a1.trans a2

theorem tabIns_good : ∀ (T : List (List ℕ)) (x : ℕ), Good T →
    Good (tabIns T x) ∧
      ∀ s ∈ (tabIns T x).head?, s.headD 0 = x ∨ ∃ t ∈ T.head?, s.headD 0 = t.headD 0
  | [], x, _ => by simp [tabIns, Good]
  | r :: T, x, hG => by
    obtain ⟨hne, hs, hG', hch⟩ := hG
    rcases rowIns_spec r x with ⟨h1, h2, h3⟩ | ⟨u, y, v, h1, h2, h3, h4, h5⟩
    · have e : tabIns (r :: T) x = (r ++ [x]) :: T := by simp [tabIns, h1, h2]
      rw [e]
      have hhd : (r ++ [x]).headD 0 = r.headD 0 := by
        cases r with
        | nil => exact absurd rfl hne
        | cons a r => rfl
      refine ⟨⟨by simp, ?_, hG', ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hs, by simp, ?_⟩
        intro a ha b hb
        simp at hb
        subst hb
        exact h3 a ha
      · intro s hsT
        rw [hhd]
        exact hch s hsT
      · intro s hs'
        simp at hs'
        subst hs'
        right
        exact ⟨r, by simp, hhd⟩
    · have e : tabIns (r :: T) x = (u ++ x :: v) :: tabIns T y := by simp [tabIns, h1, h3]
      rw [e]
      obtain ⟨ihG, ihH⟩ := tabIns_good T y hG'
      subst h2
      rw [List.pairwise_append] at hs
      obtain ⟨hsu, hsyv, hcross⟩ := hs
      have hyv : ∀ b ∈ v, y ≤ b := fun b hb => List.rel_of_pairwise_cons hsyv hb
      have hv : v.Pairwise (· ≤ ·) := hsyv.of_cons
      have hhd1 : (u ++ x :: v).headD 0 ≤ x := by
        cases u with
        | nil => simp
        | cons a u => simp; exact h4 a (by simp)
      have hhd2 : (u ++ x :: v).headD 0 ≤ (u ++ y :: v).headD 0 := by
        cases u with
        | nil => simp; omega
        | cons a u => simp
      refine ⟨⟨by simp, ?_, ihG, ?_⟩, ?_⟩
      · rw [List.pairwise_append]
        refine ⟨hsu, ?_, ?_⟩
        · refine List.Pairwise.cons ?_ hv
          intro b hb
          have := hyv b hb
          omega
        · intro a ha b hb
          simp only [List.mem_cons] at hb
          rcases hb with rfl | hb
          · exact h4 a ha
          · exact hcross a ha b (by simp [hb])
      · intro s hsT
        rcases ihH s hsT with h | ⟨t, ht, h⟩
        · rw [h]; omega
        · rw [h]; exact lt_of_le_of_lt hhd2 (hch t ht)
      · intro s hs'
        simp at hs'
        subst hs'
        cases u with
        | nil => left; simp
        | cons a u => right; exact ⟨a :: u ++ y :: v, by simp, by simp⟩

theorem rsk_inv (w : List ℕ) : Good (rsk w) ∧ KEq w (rd (rsk w)) := by
  induction w using List.reverseRecOn with
  | nil => exact ⟨by simp [rsk, Good], by simpa [rsk, rd] using KEq.refl []⟩
  | append_singleton w x ih =>
    have e : rsk (w ++ [x]) = tabIns (rsk w) x := by simp [rsk, List.foldl_append]
    rw [e]
    refine ⟨(tabIns_good _ x ih.1).1, ?_⟩
    have a1 : KEq (w ++ [x]) (rd (rsk w) ++ [x]) := by simpa using ih.2.cong [] [x]
    exact a1.trans (rd_tabIns _ x ih.1)

theorem rd_lower : ∀ T : List (List ℕ), Good T →
    ∃ s : List ℕ, s.Sublist (rd T) ∧ s.Pairwise (· > ·) ∧ s.length = T.length ∧
      ∀ a ∈ s, ∃ t ∈ T.head?, t.headD 0 ≤ a
  | [], _ => ⟨[], by simp [rd], by simp, by simp, by simp⟩
  | r :: T, hG => by
    obtain ⟨hne, _, hG', hch⟩ := hG
    obtain ⟨s, h1, h2, h3, h4⟩ := rd_lower T hG'
    have hmem : [r.headD 0].Sublist r := by
      cases r with
      | nil => exact absurd rfl hne
      | cons a r => simp
    refine ⟨s ++ [r.headD 0], ?_, ?_, ?_, ?_⟩
    · simp only [rd]
      exact h1.append hmem
    · rw [List.pairwise_append]
      refine ⟨h2, by simp, ?_⟩
      intro a ha b hb
      simp only [List.mem_singleton] at hb
      subst hb
      obtain ⟨t, ht, hta⟩ := h4 a ha
      exact lt_of_lt_of_le (hch t ht) hta
    · simp [h3]
    · intro a ha
      refine ⟨r, by simp, ?_⟩
      simp only [List.mem_append, List.mem_singleton] at ha
      rcases ha with ha | rfl
      · obtain ⟨t, ht, hta⟩ := h4 a ha
        exact le_of_lt (lt_of_lt_of_le (hch t ht) hta)
      · exact le_rfl

theorem rd_upper : ∀ T : List (List ℕ), Good T →
    ∀ s : List ℕ, s.Sublist (rd T) → s.Pairwise (· > ·) → s.length ≤ T.length
  | [], _, s, hs, _ => by
    simp [rd] at hs
    simp [hs]
  | r :: T, hG, s, hs, hp => by
    obtain ⟨_, hsr, hG', _⟩ := hG
    simp only [rd] at hs
    obtain ⟨s1, s2, rfl, h1, h2⟩ := List.sublist_append_iff.1 hs
    rw [List.pairwise_append] at hp
    have ih := rd_upper T hG' s1 h1 hp.1
    have hs2 : s2.length ≤ 1 := by
      have hle : s2.Pairwise (· ≤ ·) := List.Pairwise.sublist h2 hsr
      have hgt := hp.2.1
      match s2, hle, hgt with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: b :: _, hle, hgt =>
        have e1 : a ≤ b := List.rel_of_pairwise_cons hle (by simp)
        have e2 : a > b := List.rel_of_pairwise_cons hgt (by simp)
        omega
    simp only [List.length_append, List.length_cons]
    omega

end OMA.MO90540

open OMA.MO90540 OMA.S_mo_90540 in
theorem OMA.solution : type_of% @OMA.S_mo_90540.main := by
  intro w
  obtain ⟨hG, hK⟩ := rsk_inv w
  have hD : ∀ k, Dk w k ↔ Dk (rd (rsk w)) k := fun k => by simpa using hK [] [] k
  refine ⟨?_, ?_⟩
  · obtain ⟨s, h1, h2, h3, _⟩ := rd_lower _ hG
    exact (hD _).2 ⟨s, h1, h2, h3⟩
  · intro s hs hp
    obtain ⟨s', h1, h2, h3⟩ := (hD s.length).1 ⟨s, hs, hp, rfl⟩
    rw [← h3]
    exact rd_upper _ hG s' h1 h2
