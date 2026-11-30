import OMAStatements.S_mo_361215
import Mathlib

namespace OMA_mo_361215

noncomputable def bound (A : Finset ℕ) (S : Finset (Finset ℕ)) : ℕ :=
  (A ∪ S.biUnion id).sup id + 1

noncomputable def newBlock (b : ℕ) (A : Finset ℕ) (S : Finset (Finset ℕ)) : Finset ℕ :=
  A ∪ Finset.Ico (bound A S) (bound A S + (b - A.card))

theorem lt_bound {A : Finset ℕ} {S : Finset (Finset ℕ)} {x : ℕ}
    (hx : x ∈ A ∨ ∃ Y ∈ S, x ∈ Y) : x < bound A S := by
  unfold bound
  have hm : x ∈ A ∪ S.biUnion id := by
    rcases hx with h | ⟨Y, hY, h⟩
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Y, hY, h⟩)
  have := Finset.le_sup (f := id) hm
  simp only [id] at this
  omega

theorem sub_new (b : ℕ) (A : Finset ℕ) (S : Finset (Finset ℕ)) : A ⊆ newBlock b A S :=
  Finset.subset_union_left

theorem card_new {b : ℕ} {A : Finset ℕ} (S : Finset (Finset ℕ)) (h : A.card ≤ b) :
    (newBlock b A S).card = b := by
  unfold newBlock
  rw [Finset.card_union_of_disjoint, Nat.card_Ico]
  · omega
  · rw [Finset.disjoint_left]
    intro x hx hx2
    rw [Finset.mem_Ico] at hx2
    have := lt_bound (S := S) (Or.inl hx)
    omega

theorem inter_new {b : ℕ} {A Y : Finset ℕ} {S : Finset (Finset ℕ)} (hY : Y ∈ S) :
    Y ∩ newBlock b A S ⊆ A := by
  intro x hx
  rw [Finset.mem_inter] at hx
  unfold newBlock at hx
  rcases Finset.mem_union.mp hx.2 with h | h
  · exact h
  · rw [Finset.mem_Ico] at h
    have := lt_bound (A := A) (Or.inr ⟨Y, hY, hx.1⟩)
    omega

open Classical in
noncomputable def stepF (a b : ℕ) (o : Option (Finset ℕ)) (S : Finset (Finset ℕ)) :
    Finset (Finset ℕ) :=
  match o with
  | some A => if A.card = a ∧ ¬ ∃ Y ∈ S, A ⊆ Y then insert (newBlock b A S) S else S
  | none => S

noncomputable def blocks (a b : ℕ) : ℕ → Finset (Finset ℕ)
  | 0 => ∅
  | n + 1 => stepF a b (Encodable.decode n) (blocks a b n)

def Inv (a b : ℕ) (S : Finset (Finset ℕ)) : Prop :=
  (∀ Y ∈ S, Y.card = b) ∧ ∀ Y ∈ S, ∀ Z ∈ S, Y ≠ Z → (Y ∩ Z).card < a

theorem step_sub (a b : ℕ) (o : Option (Finset ℕ)) (S : Finset (Finset ℕ)) :
    S ⊆ stepF a b o S := by
  unfold stepF
  rcases o with _ | A
  · exact subset_rfl
  · dsimp only
    split_ifs
    · exact Finset.subset_insert _ _
    · exact subset_rfl

theorem step_inv {a b : ℕ} (hab : a ≤ b) (o : Option (Finset ℕ)) (S : Finset (Finset ℕ))
    (h : Inv a b S) : Inv a b (stepF a b o S) := by
  unfold stepF
  rcases o with _ | A
  · exact h
  dsimp only
  split_ifs with hc
  swap
  · exact h
  obtain ⟨hA, hnc⟩ := hc
  have small : ∀ Y ∈ S, (Y ∩ newBlock b A S).card < a := by
    intro Y hY
    rw [← hA]
    apply Finset.card_lt_card
    refine ⟨inter_new hY, fun hsub => hnc ⟨Y, hY, fun x hx => (Finset.mem_inter.mp (hsub hx)).1⟩⟩
  refine ⟨?_, ?_⟩
  · intro Y hY
    rcases Finset.mem_insert.mp hY with rfl | hY
    · exact card_new S (by omega)
    · exact h.1 Y hY
  · intro Y hY Z hZ hYZ
    rcases Finset.mem_insert.mp hY with rfl | hY <;> rcases Finset.mem_insert.mp hZ with rfl | hZ
    · exact absurd rfl hYZ
    · rw [Finset.inter_comm]; exact small Z hZ
    · exact small Y hY
    · exact h.2 Y hY Z hZ hYZ

theorem step_cover (a b : ℕ) (A : Finset ℕ) (S : Finset (Finset ℕ)) (hA : A.card = a) :
    ∃ Y ∈ stepF a b (some A) S, A ⊆ Y := by
  unfold stepF
  dsimp only
  split_ifs with hc
  · exact ⟨_, Finset.mem_insert_self _ _, sub_new b A S⟩
  · obtain ⟨Y, hY, hAY⟩ := not_not.mp (not_and.mp hc hA)
    exact ⟨Y, hY, hAY⟩

theorem blocks_inv {a b : ℕ} (hab : a ≤ b) : ∀ n, Inv a b (blocks a b n) := by
  intro n
  induction n with
  | zero => simp [Inv, blocks]
  | succ n ih => exact step_inv hab _ _ ih

theorem blocks_mono (a b : ℕ) : Monotone (blocks a b) :=
  monotone_nat_of_le_succ (fun n => step_sub a b _ _)

end OMA_mo_361215

open OMA_mo_361215 in
theorem OMA.solution : type_of% @OMA.S_mo_361215.main := by
  intro a b _ hab
  refine ⟨{Y | ∃ n, Y ∈ blocks a b n}, ?_, ?_⟩
  · rintro Y ⟨n, hn⟩
    exact (blocks_inv hab.le n).1 Y hn
  · intro A hA
    have e : blocks a b (Encodable.encode A + 1) =
        stepF a b (some A) (blocks a b (Encodable.encode A)) := by
      simp only [blocks, Encodable.encodek]
    obtain ⟨Y, hY, hAY⟩ := step_cover a b A (blocks a b (Encodable.encode A)) hA
    rw [← e] at hY
    refine ⟨Y, ⟨⟨_, hY⟩, hAY⟩, ?_⟩
    rintro Z ⟨⟨m, hm⟩, hAZ⟩
    by_contra hne
    have hZk := blocks_mono a b (le_max_left m (Encodable.encode A + 1)) hm
    have hYk := blocks_mono a b (le_max_right m (Encodable.encode A + 1)) hY
    have h1 := (blocks_inv hab.le _).2 Z hZk Y hYk hne
    have h2 := Finset.card_le_card (Finset.subset_inter hAZ hAY)
    omega
