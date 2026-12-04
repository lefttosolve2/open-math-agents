import OMAStatements.S_mo_309500

namespace OMA.X_mo_309500

open OMA.S_mo_309500

lemma twiceSemiperimeter (a b c e f : ℕ) (h₁ : Adm a b c) (h₂ : Adm a e f) :
    2 * ((b + c + e + f) / 2) = b + c + e + f := by
  obtain ⟨h₁, _, _, _⟩ := h₁
  obtain ⟨h₂, _, _, _⟩ := h₂
  omega

lemma boundedBySemiperimeter (a b c e f : ℕ) (h₁ : Adm a b c) (h₂ : Adm a e f) :
    let s := (b + c + e + f) / 2
    b ≤ s ∧ c ≤ s ∧ e ≤ s ∧ f ≤ s := by
  have hs := twiceSemiperimeter a b c e f h₁ h₂
  obtain ⟨_, ha₁, hb₁, hc₁⟩ := h₁
  obtain ⟨_, ha₂, he₂, hf₂⟩ := h₂
  dsimp
  exact ⟨by omega, by omega, by omega, by omega⟩

lemma pairedTriangles (a b c e f : ℕ) (h₁ : Adm a b c) (h₂ : Adm a e f) :
    let s := (b + c + e + f) / 2
    Adm a (s - b) (s - c) ∧ Adm a (s - e) (s - f) ∧
      triSq a (s - b) (s - c) * triSq a (s - e) (s - f) = triSq a b c * triSq a e f := by
  let s := (b + c + e + f) / 2
  have hs : 2 * s = b + c + e + f := twiceSemiperimeter a b c e f h₁ h₂
  obtain ⟨hb, hc, he, hf⟩ := boundedBySemiperimeter a b c e f h₁ h₂
  change b ≤ s at hb
  change c ≤ s at hc
  change e ≤ s at he
  change f ≤ s at hf
  obtain ⟨hp₁, ha₁, hb₁, hc₁⟩ := h₁
  obtain ⟨hp₂, ha₂, he₂, hf₂⟩ := h₂
  change Adm a (s - b) (s - c) ∧ Adm a (s - e) (s - f) ∧
    triSq a (s - b) (s - c) * triSq a (s - e) (s - f) = triSq a b c * triSq a e f
  have ht₁ : a + (s - b) + (s - c) = a + e + f := by omega
  have ht₂ : a + (s - e) + (s - f) = a + b + c := by omega
  refine ⟨⟨by rw [ht₁]; exact hp₂, by omega, by omega, by omega⟩,
    ⟨by rw [ht₂]; exact hp₁, by omega, by omega, by omega⟩, ?_⟩
  have hdiff₁ : a + (s - b) - (s - c) = a + c - b := by omega
  have hdiff₂ : a + (s - c) - (s - b) = a + b - c := by omega
  have hdiff₃ : a + (s - e) - (s - f) = a + f - e := by omega
  have hdiff₄ : a + (s - f) - (s - e) = a + e - f := by omega
  have hsum₁ : s - b + (s - c) - a = e + f - a := by omega
  have hsum₂ : s - e + (s - f) - a = b + c - a := by omega
  simp only [triSq, ht₁, ht₂, hdiff₁, hdiff₂, hdiff₃, hdiff₄, hsum₁, hsum₂, Nat.cast_mul, div_eq_mul_inv]
  ring

set_option maxHeartbeats 3000000 in
lemma racahReflection (a b c d e f : ℕ) (h₁ : Adm a b c) (h₂ : Adm a e f) :
    let s := (b + c + e + f) / 2
    racahSum a (s - b) (s - c) d (s - e) (s - f) = racahSum a b c d e f := by
  let s := (b + c + e + f) / 2
  have hs : 2 * s = b + c + e + f := twiceSemiperimeter a b c e f h₁ h₂
  obtain ⟨hb, hc, he, hf⟩ := boundedBySemiperimeter a b c e f h₁ h₂
  change b ≤ s at hb
  change c ≤ s at hc
  change e ≤ s at he
  change f ≤ s at hf
  change racahSum a (s - b) (s - c) d (s - e) (s - f) = racahSum a b c d e f
  have hl₁ : a + (s - b) + (s - c) = a + e + f := by omega
  have hl₂ : a + (s - e) + (s - f) = a + b + c := by omega
  have hl₃ : d + (s - b) + (s - f) = d + e + c := by omega
  have hl₄ : d + (s - e) + (s - c) = d + b + f := by omega
  have hu₁ : a + (s - b) + d + (s - e) = a + c + d + f := by omega
  have hu₂ : s - b + (s - c) + (s - e) + (s - f) = b + c + e + f := by omega
  have hu₃ : a + (s - c) + d + (s - f) = a + b + d + e := by omega
  have hmax (u v w x : ℕ) : max (max v u) (max x w) = max (max u v) (max w x) :=
    congrArg₂ max (max_comm v u) (max_comm x w)
  have hmin (u v w : ℕ) : min (min w v) u = min (min u v) w := by
    calc
      _ = min u (min w v) := min_comm _ _
      _ = min u (min v w) := congrArg (min u) (min_comm _ _)
      _ = _ := (min_assoc _ _ _).symm
  simp only [racahSum, hl₁, hl₂, hl₃, hl₄, hu₁, hu₂, hu₃]
  rw [hmax ((a + b + c) / 2) ((a + e + f) / 2) ((d + b + f) / 2) ((d + e + c) / 2),
    hmin ((a + b + d + e) / 2) ((b + c + e + f) / 2) ((a + c + d + f) / 2)]
  apply Finset.sum_congr rfl
  intro t _
  simp only [mul_comm, mul_left_comm, mul_assoc]

end OMA.X_mo_309500

open OMA.S_mo_309500 OMA.X_mo_309500 in
set_option maxHeartbeats 2000000 in
theorem OMA.solution : type_of% @OMA.S_mo_309500.main := by
  intro a b c d e f _ _ _ _ _ _ h₁ h₂ h₃ h₄
  let s := (b + c + e + f) / 2
  obtain ⟨ha₁, ha₂, ha⟩ := pairedTriangles a b c e f h₁ h₂
  have hd' := pairedTriangles d b f e c h₃ h₄
  dsimp only at hd'
  rw [show (b + f + e + c) / 2 = s by dsimp [s]; omega] at hd'
  obtain ⟨hd₁, hd₂, hd⟩ := hd'
  change sixj a b c d e f = sixj a (s - b) (s - c) d (s - e) (s - f)
  unfold sixj
  rw [if_pos ⟨h₁, h₂, h₃, h₄⟩, if_pos ⟨ha₁, ha₂, hd₁, hd₂⟩]
  have hp : triSq a (s - b) (s - c) * triSq a (s - e) (s - f) *
      triSq d (s - b) (s - f) * triSq d (s - e) (s - c) =
      triSq a b c * triSq a e f * triSq d b f * triSq d e c := by
    calc
      _ = (triSq a (s - b) (s - c) * triSq a (s - e) (s - f)) *
          (triSq d (s - b) (s - f) * triSq d (s - e) (s - c)) := by ring
      _ = (triSq a b c * triSq a e f) * (triSq d b f * triSq d e c) := by rw [ha, hd]
      _ = _ := by ring
  rw [hp, racahReflection a b c d e f h₁ h₂]
