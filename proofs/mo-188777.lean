import OMAStatements.S_mo_188777
import Mathlib

-- Problem: mo-188777
-- Upstream: https://mathoverflow.net/questions/188777
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)


namespace OMA.Aux_mo_188777
open OMA.S_mo_188777

theorem pow_sub {A : Type} (R : RingData A) (I : A → Prop) (hI : IsIdeal R I) :
    ∀ n a, InIdealPow R I n a → n ≠ 0 → I a := by
  intro n a h
  induction h with
  | zero_deg a => intro h; exact absurd rfl h
  | zero_elem d => intro _; exact hI.1
  | add_elem _ _ ih1 ih2 => intro h; exact hI.2.1 _ _ (ih1 h) (ih2 h)
  | mul_step ha _ _ => intro _; exact hI.2.2 _ _ ha

theorem pow_inv {G A : Type} (Gr : GroupData G) (R : RingData A) (act : G → A → A) (I : A → Prop)
    (hact : IsRingAction Gr R act) (hinv : ∀ g : G, ∀ a : A, I a → I (act g a)) (g : G) :
    ∀ n a, InIdealPow R I n a → InIdealPow R I n (act g a) := by
  obtain ⟨_, _, h0, _, hadd, hmul⟩ := hact
  intro n a h
  induction h with
  | zero_deg a => exact InIdealPow.zero_deg _
  | zero_elem d => rw [h0]; exact InIdealPow.zero_elem d
  | add_elem _ _ ih1 ih2 => rw [hadd]; exact InIdealPow.add_elem ih1 ih2
  | mul_step ha _ ih => rw [hmul]; exact InIdealPow.mul_step (hinv g _ ha) ih

theorem pow_uniq {G A : Type} (Gr : GroupData G) (R : RingData A) (act : G → A → A) (I : A → Prop)
    (hact : IsRingAction Gr R act) (act' : Nat → G → A → A)
    (h0 : ∀ g a, act' 0 g a = act g a)
    (hz : ∀ d g, act' d g R.zero = R.zero)
    (ha : ∀ d g x y, act' d g (R.add x y) = R.add (act' d g x) (act' d g y))
    (hm : ∀ d g a b, I a → InIdealPow R I d b →
            act' (d + 1) g (R.mul a b) = R.mul (act g a) (act' d g b)) (g : G) :
    ∀ n a, InIdealPow R I n a → act' n g a = act g a := by
  obtain ⟨_, _, hz0, _, hadd, hmul⟩ := hact
  intro n a h
  induction h with
  | zero_deg a => exact h0 g a
  | zero_elem d => rw [hz, hz0]
  | add_elem _ _ ih1 ih2 => rw [ha, hadd, ih1, ih2]
  | mul_step hia hb ih => rw [hm _ _ _ _ hia hb, hmul, ih]

end OMA.Aux_mo_188777

theorem OMA.solution : type_of% @OMA.S_mo_188777.main := by
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro G A Gr R act I hact hI hinv
    refine ⟨fun d a h => OMA.Aux_mo_188777.pow_sub R I hI _ a h (Nat.succ_ne_zero d),
      fun d g a h => OMA.Aux_mo_188777.pow_inv Gr R act I hact hinv g d a h, ?_⟩
    intro act' h0 hz ha hm d g a h
    exact OMA.Aux_mo_188777.pow_uniq Gr R act I hact act' h0 hz ha hm g d a h
  · intro G X X' Y actX actX' actY pi U f hpi hU hf
    refine ⟨fun g x' h => ?_, fun g x' h => ?_⟩
    · rw [hpi]; exact hU g _ h
    · rw [hpi]; exact hf g _ h
  · rintro ⟨a, b, c, d⟩ hM ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨hne, hinc⟩
    simp only [OMA.S_mo_188777.IsGL2, OMA.S_mo_188777.matDet] at hM
    simp only at hinc
    refine ⟨?_, ?_⟩
    · simp only [OMA.S_mo_188777.actBl0, OMA.S_mo_188777.actVec, ne_eq, Prod.mk.injEq]
      rintro ⟨h1, h2⟩
      apply hne
      have e1 : (a * d - b * c) * u = 0 := by linear_combination d * h1 - b * h2
      have e2 : (a * d - b * c) * v = 0 := by linear_combination a * h2 - c * h1
      have hd : a * d - b * c ≠ 0 := by rcases hM with h | h <;> rw [h] <;> norm_num
      have hu : u = 0 := by simpa [hd] using e1
      have hv : v = 0 := by simpa [hd] using e2
      rw [hu, hv]
    · simp only [OMA.S_mo_188777.actBl0, OMA.S_mo_188777.actVec]
      linear_combination (a * d - b * c) * hinc
  · rintro ⟨a, b, c, d⟩ ⟨p1, p2⟩ ⟨q1, q2⟩ h
    simp only [OMA.S_mo_188777.projEquiv, OMA.S_mo_188777.actVec] at h ⊢
    linear_combination (a * d - b * c) * h
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩
    simp [OMA.S_mo_188777.actBl0, OMA.S_mo_188777.actVec, OMA.S_mo_188777.matId]
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ ⟨⟨x, y⟩, ⟨u, v⟩⟩
    simp only [OMA.S_mo_188777.actBl0, OMA.S_mo_188777.actVec, OMA.S_mo_188777.matMul,
      Prod.mk.injEq]
    refine ⟨⟨by ring, by ring⟩, ⟨by ring, by ring⟩⟩
  · intro M pt; rfl
  · rintro ⟨⟨x, y⟩, ⟨u, v⟩⟩ ⟨_, hinc⟩ _
    simp only [OMA.S_mo_188777.projEquiv, OMA.S_mo_188777.projBl0, OMA.S_mo_188777.piBl0] at hinc ⊢
    linear_combination -hinc
  · intro M pt; rfl
  · refine ⟨?_, ?_, rfl, ?_, ?_, ?_⟩
    · left; simp [OMA.S_mo_188777.matDet, OMA.S_mo_188777.rotMat]
    · simp [OMA.S_mo_188777.InBl0]
    · simp [OMA.S_mo_188777.actBl0, OMA.S_mo_188777.actVec, OMA.S_mo_188777.rotMat]
    · simp [OMA.S_mo_188777.projEquiv]
    · simp [OMA.S_mo_188777.actVec, OMA.S_mo_188777.rotMat]
