import OMAReductions.R_oeis_a087665_R2_H2_R1
import Mathlib

-- Credit: @rongou

/-!
One-sided Morse–Hedlund for any finite alphabet. If adjoining the next
letter never increases the number of distinct factors, each factor has a
unique extension. Its successors then form a walk in a finite set and a
repeated factor gives an eventually periodic word.
-/

namespace QuarterWord

variable {α : Type*}

abbrev block (u : ℕ → α) (k i : ℕ) := fun t : Fin k => u (i + t)
abbrev Factors (u : ℕ → α) (k : ℕ) := ↥(Set.range (block u k))
def atPos (u : ℕ → α) (k i : ℕ) : Factors u k := ⟨_, ⟨i, rfl⟩⟩

def truncateBlock {u : ℕ → α} (k : ℕ) (w : Factors u (k+1)) : Factors u k :=
  ⟨fun t => w.val t.castSucc, by obtain ⟨i, hi⟩ := w.property; exact ⟨i, by rw [← hi]; rfl⟩⟩

theorem prefix_surj (u : ℕ → α) (k : ℕ) : Function.Surjective (truncateBlock (u := u) k) := by
  rintro ⟨_, ⟨i, rfl⟩⟩
  exact ⟨atPos u (k+1) i, rfl⟩

theorem periodic_of_prefix [Finite α] {u : ℕ → α} {k : ℕ} (hi : Function.Injective (truncateBlock (u := u) k)) :
    ∃ i p : ℕ, 0 < p ∧ ∀ t, u (i+t) = u (i+p+t) := by
  have extend {i j : ℕ} (h : atPos u k i = atPos u k j) :
      atPos u (k+1) i = atPos u (k+1) j := hi h
  have shift {i j : ℕ} (h : atPos u k i = atPos u k j) :
      atPos u k (i+1) = atPos u k (j+1) := by
    apply Subtype.ext
    funext t
    have ht := congrFun (congrArg Subtype.val (extend h)) t.succ
    change u (i + (t.val + 1)) = u (j + (t.val + 1)) at ht
    change u (i + 1 + t.val) = u (j + 1 + t.val)
    simpa only [Nat.add_right_comm, Nat.add_assoc, Nat.add_comm 1] using ht
  obtain ⟨x, y, hxy, h⟩ := Finite.exists_ne_map_eq_of_infinite (atPos u k)
  obtain ⟨i, j, hij, hstart⟩ : ∃ i j, i < j ∧ atPos u k i = atPos u k j := by
    rcases lt_or_gt_of_ne hxy with hlt | hlt
    · exact ⟨x, y, hlt, h⟩
    · exact ⟨y, x, hlt, h.symm⟩
  have tail : ∀ t, atPos u k (i+t) = atPos u k (j+t) := by
    intro t
    induction t with
    | zero => simpa using hstart
    | succ t ih => simpa only [Nat.add_succ] using shift ih
  refine ⟨i, j-i, by omega, fun t => ?_⟩
  rw [show i + (j-i) = j by omega]
  have first := congrFun (congrArg Subtype.val (extend (tail t))) (0 : Fin (k+1))
  simpa only [atPos, block, Fin.val_zero, Nat.add_zero] using first

theorem periodic_of_low_complexity [Fintype α] (u : ℕ → α) (k : ℕ)
    (low : (Set.range (block u k)).ncard ≤ k) :
    ∃ i p : ℕ, 0 < p ∧ ∀ t, u (i+t) = u (i+p+t) := by
  classical
  let cnt := fun m => Fintype.card (Factors u m)
  have hlow : cnt k ≤ k := by
    change Fintype.card (Factors u k) ≤ k
    rwa [← Nat.card_eq_fintype_card]
  have mono : ∀ m, cnt m ≤ cnt (m+1) := fun m =>
    Fintype.card_le_of_surjective _ (prefix_surj u m)
  obtain ⟨m, h⟩ : ∃ m, cnt (m+1) = cnt m := by
    by_contra! h
    have grows : ∀ m, m < cnt m := by
      intro m
      induction m with
      | zero =>
        have : Nonempty (Factors u 0) := ⟨atPos u 0 0⟩
        exact Fintype.card_pos
      | succ m ih => have := mono m; have := h m; omega
    exact (grows k).not_ge hlow
  apply periodic_of_prefix (k := m)
  exact ((Fintype.bijective_iff_surjective_and_card _).mpr ⟨prefix_surj u m, h⟩).1

end QuarterWord

theorem OMA.solution : OMA.R_oeis_a087665_R2_H2_R1.H3 := QuarterWord.periodic_of_low_complexity
