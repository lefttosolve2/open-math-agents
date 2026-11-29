import OMAStatements.S_oeis_a073923
import Mathlib.Tactic

namespace OMA.A073923Proof

lemma next_one : OMA.S_oeis_a073923.next [1] = 2 := by
  unfold OMA.S_oeis_a073923.next
  split_ifs with hx
  · have hfind : Nat.find hx = 1 := by
      rw [Nat.find_eq_iff]
      constructor
      · norm_num
      · intro n hn
        interval_cases n
        norm_num
    rw [hfind]
    norm_num
  · exact (hx ⟨1, by norm_num⟩).elim

lemma flip_two : OMA.S_oeis_a073923.flipStep 2 = 3 := by
  unfold OMA.S_oeis_a073923.flipStep
  split_ifs with hx
  · have hfind : Nat.find hx = 0 := by
      rw [Nat.find_eq_iff]
      constructor
      · norm_num
      · intro n hn
        omega
    rw [hfind]
    norm_num
  · exact (hx ⟨0, by norm_num⟩).elim

end OMA.A073923Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a073923.main) := by
  intro h
  have h2 := h 2 (by norm_num)
  have ha : OMA.S_oeis_a073923.a 2 = 2 := by
    simp [OMA.S_oeis_a073923.a, OMA.S_oeis_a073923.terms,
      OMA.A073923Proof.next_one]
  have hb : OMA.S_oeis_a073923.b 2 = 3 := by
    simp [OMA.S_oeis_a073923.b, OMA.A073923Proof.flip_two]
  have hb1 : OMA.S_oeis_a073923.b 1 = 2 := rfl
  rw [ha, hb, hb1] at h2
  norm_num at h2
