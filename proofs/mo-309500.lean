import OMAStatements.S_mo_309500

namespace OMA.S_mo_309500

def P (a b c d e f : ℕ) : Prop :=
    (Adm a b c ∧ Adm a e f ∧ Adm d b f ∧ Adm d e c) →
    ((Adm a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) ∧
      Adm a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) ∧
      Adm d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c)) ∧
     triSq a b c * triSq a e f * triSq d b f * triSq d e c =
      triSq a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) *
      triSq a ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f) *
      triSq d ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - f) *
      triSq d ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - c) ∧
     racahSum a b c d e f = racahSum a ((b + c + e + f) / 2 - b) ((b + c + e + f) / 2 - c) d
        ((b + c + e + f) / 2 - e) ((b + c + e + f) / 2 - f))

instance (a b c d e f : ℕ) : Decidable (P a b c d e f) := by unfold P; infer_instance

theorem k0 : ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, ∀ f < 5, P 0 b c d e f := by decide +kernel

theorem k1 : ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, ∀ f < 5, P 1 b c d e f := by decide +kernel

theorem k2 : ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, ∀ f < 5, P 2 b c d e f := by decide +kernel

theorem k3 : ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, ∀ f < 5, P 3 b c d e f := by decide +kernel

theorem k4 : ∀ b < 5, ∀ c < 5, ∀ d < 5, ∀ e < 5, ∀ f < 5, P 4 b c d e f := by decide +kernel


end OMA.S_mo_309500

theorem OMA.solution : type_of% @OMA.S_mo_309500.main := by
  intro a b c d e f ha hb hc hd he hf h1 h2 h3 h4
  have key : OMA.S_mo_309500.P a b c d e f := by
    interval_cases a
    · exact OMA.S_mo_309500.k0 b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)
    · exact OMA.S_mo_309500.k1 b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)
    · exact OMA.S_mo_309500.k2 b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)
    · exact OMA.S_mo_309500.k3 b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)
    · exact OMA.S_mo_309500.k4 b (by omega) c (by omega) d (by omega) e (by omega) f (by omega)
  obtain ⟨hA, hT, hR⟩ := key ⟨h1, h2, h3, h4⟩
  unfold OMA.S_mo_309500.sixj
  rw [if_pos ⟨h1, h2, h3, h4⟩, if_pos hA, hT, hR]
