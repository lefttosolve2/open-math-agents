import OMAStatements.S_mo_442690
import Mathlib

namespace OMA.P442690

open OMA.S_mo_442690

instance (p q : ℤ × ℤ) : Decidable (Adj p q) := by unfold Adj; infer_instance

def fo (t : List ((ℤ × ℤ) × (ℤ × ℤ))) (p : ℤ × ℤ) : ℤ × ℤ := (t.lookup p).getD p

def nxt (t : List ((ℤ × ℤ) × (ℤ × ℤ))) (S : Finset (ℤ × ℤ)) : Finset (ℤ × ℤ) := S ∪ S.image (fo t)

def t1 : List ((ℤ × ℤ) × (ℤ × ℤ)) := [((0, 0), (1, 0))]
def t2 : List ((ℤ × ℤ) × (ℤ × ℤ)) := [((0, 0), (0, 1)), ((1, 0), (1, 1))]
def t3 : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((0, 0), (-1, 0)), ((1, 0), (2, 0)), ((0, 1), (0, 2)), ((1, 1), (1, 2))]
def t4 : List ((ℤ × ℤ) × (ℤ × ℤ)) :=
  [((0, 0), (0, -1)), ((1, 0), (1, -1)), ((0, 1), (-1, 1)), ((1, 1), (2, 1)),
   ((-1, 0), (-2, 0)), ((2, 0), (3, 0)), ((0, 2), (0, 3)), ((1, 2), (1, 3))]

def S0 : Finset (ℤ × ℤ) := {(0, 0)}
def S1 := nxt t1 S0
def S2 := nxt t2 S1
def S3 := nxt t3 S2
def S4 := nxt t4 S3

lemma r1 : Reach 1 S1 := Reach.step (fo t1) Reach.zero (by decide)
lemma r2 : Reach 2 S2 := Reach.step (fo t2) r1 (by decide)
lemma r3 : Reach 3 S3 := Reach.step (fo t3) r2 (by decide)
lemma r4 : Reach 4 S4 := Reach.step (fo t4) r3 (by decide)

lemma upper {i : ℕ} {S : Finset (ℤ × ℤ)} (h : Reach i S) : S.card ≤ 2 ^ i := by
  induction h with
  | zero => simp
  | @step i S f _ _ ih =>
    have h1 := Finset.card_union_le S (S.image f)
    have h2 : (S.image f).card ≤ S.card := Finset.card_image_le
    rw [pow_succ]; omega

end OMA.P442690

open OMA.S_mo_442690 OMA.P442690 in
theorem OMA.solution : type_of% @OMA.S_mo_442690.main := by
  intro i hi
  refine ⟨?_, fun S h => upper h⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl
  · exact ⟨S1, r1, by decide⟩
  · exact ⟨S2, r2, by decide⟩
  · exact ⟨S3, r3, by decide⟩
  · exact ⟨S4, r4, by decide⟩
