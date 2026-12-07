import OMAStatements.S_oeis_a122536
import Mathlib

/-!
OEIS A122536 (https://oeis.org/A122536).

Deleting the last bit preserves absence of square prefixes. Conversely, a one-bit
extension can first acquire a square prefix only when the whole word is a square.
This bounds the losses at each even length and gives a uniform positive density.
-/

open OMA.S_oeis_a122536 Filter Topology

namespace A122536

abbrev Word := List Bool

def HasSq (s : Word) := ∃ w : Word, w ≠ [] ∧ w ++ w <+: s

def Good (n : ℕ) : Set Word := {s | s.length = n ∧ ¬ HasSq s}

def Sq (n : ℕ) : Set Word := {t | ∃ w : Word, t = w ++ w ∧ w.length + w.length = n}

theorem finite_good (n : ℕ) : (Good n).Finite :=
  (List.finite_length_eq Bool n).subset (fun _ h => h.1)

theorem counts (n : ℕ) :
    a (n + 1) ≤ 2 * a n ∧ 2 * a n ≤ a (n + 1) + (Sq (n + 1)).ncard := by
  let extend (p : Word × Bool) := p.1 ++ [p.2]
  let pairs := Good n ×ˢ (Set.univ : Set Bool)
  have fin := (finite_good n).prod (Set.finite_univ (α := Bool))
  have inj : Set.InjOn extend pairs := by
    intro p _ q _ h
    obtain ⟨h₁, h₂⟩ := List.append_inj' h rfl
    exact Prod.ext h₁ (by simpa using h₂)
  have card : (extend '' pairs).ncard = 2 * a n := by
    rw [inj.ncard_image, Set.ncard_prod, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_bool, mul_comm]
    rfl
  rw [← card]
  constructor
  · apply Set.ncard_le_ncard (t := extend '' pairs) _ (fin.image _)
    intro s ⟨hl, hs⟩
    have hn : s ≠ [] := by rintro rfl; simp at hl
    refine ⟨(s.dropLast, s.getLast hn), ⟨⟨by simp [hl], ?_⟩, trivial⟩,
      List.dropLast_append_getLast hn⟩
    rintro ⟨w, hw, hp⟩
    exact hs ⟨w, hw, hp.trans (List.dropLast_prefix s)⟩
  · apply le_trans _ (Set.ncard_union_le (Good (n + 1)) (Sq (n + 1)))
    have fs : (Sq (n + 1)).Finite := (List.finite_length_eq Bool _).subset (by
      rintro t ⟨w, rfl, hw⟩; simpa using hw)
    apply Set.ncard_le_ncard _ ((finite_good _).union fs)
    rintro _ ⟨⟨s, b⟩, ⟨⟨hl, hs⟩, -⟩, rfl⟩
    have len : (s ++ [b]).length = n + 1 := by simp [hl]
    by_cases h : HasSq (s ++ [b])
    · right
      obtain ⟨w, hw, hp⟩ := h
      have he := hp.length_le
      have next : (s ++ [b]).length = s.length + 1 := by simp
      by_cases hle : (w ++ w).length ≤ s.length
      · exact (hs ⟨w, hw, List.prefix_of_prefix_length_le hp (List.prefix_append s [b]) hle⟩).elim
      · have eq := hp.eq_of_length (by omega)
        exact ⟨w, eq.symm, by simpa [← eq] using len⟩
    · exact Or.inl ⟨len, h⟩

theorem sq_even (m : ℕ) : (Sq (m + m)).ncard ≤ 2 ^ m := by
  let square (v : List.Vector Bool m) := v.toList ++ v.toList
  have sub : Sq (m + m) ⊆ Set.range square := by
    rintro _ ⟨w, rfl, hw⟩
    exact ⟨⟨w, by omega⟩, rfl⟩
  calc _ ≤ _ := Set.ncard_le_ncard sub (Set.finite_range square)
       _ ≤ (Set.univ : Set (List.Vector Bool m)).ncard := by
         rw [← Set.image_univ]; exact Set.ncard_image_le Set.finite_univ
       _ = _ := by rw [Set.ncard_univ, Nat.card_eq_fintype_card, card_vector, Fintype.card_bool]

theorem sq_odd (m : ℕ) : (Sq (m + m + 1)).ncard = 0 := by
  have : Sq (m + m + 1) = ∅ := Set.eq_empty_iff_forall_notMem.mpr (by
    rintro t ⟨w, _, hw⟩; omega)
  simp [this]

theorem hasSq_iff (s : List Bool) :
    HasSq s ↔ ∃ k ∈ Finset.range (s.length + 1), 0 < k ∧ s.take k ++ s.take k <+: s := by
  constructor
  · rintro ⟨w, hw, hp⟩
    have hw' : w <+: s := (List.prefix_append w w).trans hp
    have hlen := hp.length_le
    simp only [List.length_append] at hlen
    refine ⟨w.length, Finset.mem_range.2 (by omega), List.length_pos_iff.2 hw, ?_⟩
    rw [← List.prefix_iff_eq_take.mp hw']
    exact hp
  · rintro ⟨k, hk, hk0, hp⟩
    rw [Finset.mem_range] at hk
    refine ⟨s.take k, ?_, hp⟩
    intro he
    have := congrArg List.length he
    simp only [List.length_take, List.length_nil] at this
    omega

theorem a_four : 6 ≤ a 4 := by
  change 6 ≤ (Good 4).ncard
  have hsub : ((({[false, true, false, false], [false, true, true, false],
      [false, true, true, true], [true, false, true, true], [true, false, false, true],
      [true, false, false, false]} : Finset (List Bool)) : Set (List Bool))) ⊆ Good 4 := by
    intro s hs
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact ⟨rfl, by rw [hasSq_iff]; decide⟩
  have := Set.ncard_le_ncard hsub (finite_good 4)
  rw [Set.ncard_coe_finset] at this
  exact le_trans (by decide) this

theorem bound (n : ℕ) (hn : 4 ≤ n) : 2 ^ n + 8 * 2 ^ (n - n / 2) ≤ 8 * a n := by
  induction n, hn using Nat.le_induction with
  | base => have := a_four; norm_num; omega
  | succ n hn ih =>
    have hl := (counts n).2
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · have := sq_odd m
      rw [show m + m - (m + m) / 2 = m by omega] at ih
      rw [show m + m + 1 - (m + m + 1) / 2 = m + 1 by omega, pow_succ, pow_succ]
      omega
    · have h := sq_even (m + 1)
      rw [← show 2 * m + 1 + 1 = (m + 1) + (m + 1) by omega] at h
      rw [show 2 * m + 1 - (2 * m + 1) / 2 = m + 1 by omega] at ih
      rw [show 2 * m + 1 + 1 - (2 * m + 1 + 1) / 2 = m + 1 by omega, pow_succ (2 : ℕ) (2 * m + 1)]
      generalize (2 : ℕ) ^ (2 * m + 1) = x at ih ⊢
      generalize (2 : ℕ) ^ (m + 1) = y at ih h ⊢
      omega

end A122536

open A122536 in
theorem OMA.solution : type_of% @OMA.S_oeis_a122536.main := by
  let c (n : ℕ) : ℝ := a n / 2 ^ n
  have anti : Antitone c := by
    apply antitone_nat_of_succ_le
    intro n
    change _ / _ ≤ _ / _
    rw [pow_succ, ← div_div, div_right_comm, div_le_div_iff_of_pos_right (by positivity),
      div_le_iff₀ (by norm_num)]
    exact_mod_cast (mul_comm (2 : ℕ) _ ▸ (counts n).1)
  have ge (n : ℕ) (hn : 4 ≤ n) : (1 : ℝ) / 8 ≤ c n := by
    have nat := (Nat.le_add_right _ _).trans (bound n hn)
    have hr : (2 : ℝ) ^ n ≤ 8 * a n := by exact_mod_cast nat
    apply (le_div_iff₀ (by positivity)).2
    linarith
  have low (n : ℕ) : (1 : ℝ) / 8 ≤ c n :=
    (ge (max 4 n) (le_max_left ..)).trans (anti (le_max_right ..))
  exact ⟨⨅ n, c n, lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 8) (le_ciInf low),
    tendsto_atTop_ciInf anti ⟨_, Set.forall_mem_range.mpr low⟩⟩
