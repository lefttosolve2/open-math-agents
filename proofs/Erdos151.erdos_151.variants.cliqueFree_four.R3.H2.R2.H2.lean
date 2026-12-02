import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2
import Mathlib

namespace E151H2

def ord : List ℕ := [5, 3, 10, 7, 12, 18, 11, 17, 8, 0, 2, 24, 22, 16, 14, 19, 13, 6, 15, 1, 21, 9, 25, 20, 4, 23]

def A (i j : ℕ) : Bool := decide (((ord.getD j 0 + 26 - ord.getD i 0) % 26) ∈ [4, 5, 7, 13, 19, 21, 22])

def p (r : ℕ) : ℕ := [0, 1, 2, 2, 2, 2, 3, 3, 4, 4, 4, 5, 5, 5, 6, 6, 6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7].getD r 7

def noInd : ℕ → List ℕ → ℕ → Bool
  | _, _, 0 => false
  | _, [], _ + 1 => true
  | 0, _ :: _, _ + 1 => false
  | f + 1, v :: rest, k + 1 => noInd f rest (k + 1) && noInd f (rest.filter (fun w => !A v w)) k

theorem symmA : ∀ i < 26, ∀ j < 26, A i j = A j i := by decide +kernel

theorem triA' : ∀ i < 26, ∀ j < 26, ∀ k < 26, (A i j && A j k && A i k) = false := by
  decide +kernel

theorem triA : ∀ i < 26, ∀ j < 26, ∀ k < 26, A i j = true → A j k = true → A i k = true → False := by
  intro i hi j hj k hk h1 h2 h3
  have := triA' i hi j hj k hk
  simp [h1, h2, h3] at this

theorem alphaA : ∀ r < 27, noInd 30 (List.range r) (p r + 1) = true := by decide +kernel

theorem table : ∀ r < 26, 3 * p r < r + 5 ∧ (7 ≤ p r → 3 * p r < r) := by decide +kernel

theorem noInd_sound : ∀ (f : ℕ) (L : List ℕ) (k : ℕ), noInd f L k = true → ∀ T : Finset ℕ, (∀ x ∈ T, x ∈ L) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → A x y = false) → T.card < k := by
  intro f
  induction f with
  | zero =>
    intro L k hk T hT _
    match L, k, hk with
    | _, 0, hk => simp [noInd] at hk
    | [], k + 1, _ =>
      have : T = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hT x hx)
      simp [this]
    | _ :: _, _ + 1, hk => simp [noInd] at hk
  | succ f ih =>
    intro L k hk T hT hind
    match L, k, hk with
    | _, 0, hk => simp [noInd] at hk
    | [], k + 1, _ =>
      have : T = ∅ := Finset.eq_empty_of_forall_notMem (fun x hx => by simpa using hT x hx)
      simp [this]
    | v :: rest, k + 1, hk =>
      simp only [noInd, Bool.and_eq_true] at hk
      obtain ⟨h1, h2⟩ := hk
      by_cases hv : v ∈ T
      · have hc := ih _ k h2 (T.erase v) (by
          intro x hx
          rw [Finset.mem_erase] at hx
          have hx2 := hT x hx.2
          rw [List.mem_cons] at hx2
          rcases hx2 with h | h
          · exact absurd h hx.1
          · rw [List.mem_filter]
            refine ⟨h, ?_⟩
            have := hind v hv x hx.2 (Ne.symm hx.1)
            simp [this]) (by
          intro x hx y hy hxy
          exact hind x (Finset.mem_of_mem_erase hx) y (Finset.mem_of_mem_erase hy) hxy)
        have := Finset.card_erase_add_one hv
        omega
      · exact ih rest (k + 1) h1 T (by
          intro x hx
          have hx2 := hT x hx
          rw [List.mem_cons] at hx2
          rcases hx2 with h | h
          · exact absurd (h ▸ hx) hv
          · exact h) hind

def Adj (v w : ℕ) : Prop := v / 26 = w / 26 ∧ v ≠ w ∧ A (v % 26) (w % 26) = true

def G (n : ℕ) : SimpleGraph (Fin n) where
  Adj a b := Adj a.val b.val
  symm := ⟨fun a b h => by
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨h1.symm, Ne.symm h2, ?_⟩
    rw [symmA _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num))]
    exact h3⟩
  loopless := ⟨fun a h => h.2.1 rfl⟩

theorem bound (r : ℕ) (hr : r ≤ 26) : ∀ q : ℕ, ∀ T : Finset ℕ, (∀ x ∈ T, x < 26 * q + r) →
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → ¬ Adj x y) → T.card ≤ 7 * q + p r := by
  intro q
  induction q with
  | zero =>
    intro T hT hind
    have := noInd_sound 30 (List.range r) (p r + 1) (alphaA r (by omega)) T (by
      intro x hx; have := hT x hx; rw [List.mem_range]; omega) (by
      intro x hx y hy hxy
      have hx' := hT x hx
      have hy' := hT y hy
      have h := hind x hx y hy hxy
      by_contra hc
      apply h
      refine ⟨by omega, hxy, ?_⟩
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      simpa using hc)
    omega
  | succ q ih =>
    intro T hT hind
    have hsplit := Finset.card_filter_add_card_filter_not (s := T) (fun x => x < 26)
    have h1 : (T.filter (fun x => x < 26)).card ≤ 7 := by
      have := noInd_sound 30 (List.range 26) (p 26 + 1) (alphaA 26 (by omega)) (T.filter (fun x => x < 26)) (by
        intro x hx; rw [Finset.mem_filter] at hx; rw [List.mem_range]; exact hx.2) (by
        intro x hx y hy hxy
        rw [Finset.mem_filter] at hx hy
        have h := hind x hx.1 y hy.1 hxy
        by_contra hc
        apply h
        refine ⟨by omega, hxy, ?_⟩
        rw [Nat.mod_eq_of_lt hx.2, Nat.mod_eq_of_lt hy.2]
        simpa using hc)
      have hp : p 26 = 7 := by decide
      omega
    have h2 : (T.filter (fun x => ¬ x < 26)).card ≤ 7 * q + p r := by
      have hinj : Set.InjOn (fun x => x - 26) ↑(T.filter (fun x => ¬ x < 26)) := by
        intro x hx y hy hxy
        simp only [Finset.coe_filter, Set.mem_setOf_eq] at hx hy
        simp only at hxy
        omega
      rw [← Finset.card_image_of_injOn hinj]
      apply ih
      · intro x hx
        rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        rw [Finset.mem_filter] at hy
        have := hT y hy.1
        rw [Nat.mul_succ] at this
        omega
      · intro x hx y hy hxy
        rw [Finset.mem_image] at hx hy
        obtain ⟨x', hx', rfl⟩ := hx
        obtain ⟨y', hy', rfl⟩ := hy
        rw [Finset.mem_filter] at hx' hy'
        have hne : x' ≠ y' := by intro h; exact hxy (by rw [h])
        have h := hind x' hx'.1 y' hy'.1 hne
        intro hadj
        apply h
        obtain ⟨a1, a2, a3⟩ := hadj
        have e1 : (x' - 26) % 26 = x' % 26 := by omega
        have e2 : (y' - 26) % 26 = y' % 26 := by omega
        rw [e1, e2] at a3
        exact ⟨by omega, hne, a3⟩
    rw [Nat.mul_succ]
    omega

theorem cliqueFree (n : ℕ) : (G n).CliqueFree 3 := by
  intro t ht
  rw [SimpleGraph.is3Clique_iff] at ht
  obtain ⟨a, b, c, hab, hac, hbc, -⟩ := ht
  obtain ⟨e1, -, f1⟩ := hab
  obtain ⟨e2, -, f2⟩ := hac
  obtain ⟨e3, -, f3⟩ := hbc
  exact triA _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) _ (Nat.mod_lt _ (by norm_num)) f1 f3 f2

theorem H_le (n : ℕ) : Erdos151.H n ≤ 7 * (n / 26) + p (n % 26) := by
  unfold Erdos151.H
  apply csSup_le
  · refine ⟨0, fun G _ => ⟨∅, by simp [SimpleGraph.isNIndepSet_iff]⟩⟩
  · intro k hk
    obtain ⟨s, hs⟩ := hk (G n) (cliqueFree n)
    rw [SimpleGraph.isNIndepSet_iff] at hs
    obtain ⟨hind, hcard⟩ := hs
    rw [← hcard, ← Finset.card_map Fin.valEmbedding]
    apply bound (n % 26) (by omega) (n / 26)
    · intro x hx
      rw [Finset.mem_map] at hx
      obtain ⟨a, -, rfl⟩ := hx
      have := a.isLt
      simp only [Fin.valEmbedding_apply]
      omega
    · intro x hx y hy hxy
      rw [Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      have hab : a ≠ b := by intro h; exact hxy (by rw [h])
      exact hind ha hb hab

theorem main_H2 : ∀ n : ℕ, 7 ≤ Erdos151.H n → 3 * Erdos151.H n < n := by
  intro n hn
  have h := H_le n
  have ht := table (n % 26) (Nat.mod_lt _ (by norm_num))
  have hdm := Nat.div_add_mod n 26
  rcases Nat.eq_zero_or_pos (n / 26) with h0 | h0
  · rw [h0] at h hdm
    have := ht.2 (by omega)
    omega
  · omega

end E151H2

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R3_H2_R2.H2 := E151H2.main_H2
