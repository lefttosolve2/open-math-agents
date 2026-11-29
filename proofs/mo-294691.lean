import OMAStatements.S_mo_294691

namespace Mo294691Aux

lemma no_sqrt_int (p : ℕ) [hp : Fact p.Prime] :
    ∃ n : ℕ, p.Coprime n ∧ ∀ z : ℤ_[p], z ^ 2 ≠ (n : ℤ_[p]) := by
  rcases hp.out.eq_two_or_odd' with h2 | hodd
  · subst h2
    refine ⟨3, by norm_num, ?_⟩
    intro z hz
    have := congrArg (PadicInt.toZModPow (p := 2) 2) hz
    rw [map_pow, map_natCast] at this
    have key : ∀ w : ZMod (2 ^ 2), w ^ 2 ≠ ((3 : ℕ) : ZMod (2 ^ 2)) := by decide
    exact key _ this
  · have hchar : ringChar (ZMod p) ≠ 2 := by
      rw [ZMod.ringChar_zmod_n]
      intro h; rw [h] at hodd; exact absurd hodd (by decide)
    obtain ⟨a, ha⟩ := FiniteField.exists_nonsquare hchar
    have ha0 : a ≠ 0 := by rintro rfl; exact ha ⟨0, by simp⟩
    refine ⟨a.val, ?_, ?_⟩
    · exact Nat.coprime_of_lt_prime (by rwa [Ne, ZMod.val_eq_zero]) (ZMod.val_lt a) hp.out
    · intro z hz
      have := congrArg (PadicInt.toZMod (p := p)) hz
      rw [map_pow, map_natCast, ZMod.natCast_zmod_val] at this
      exact ha ⟨PadicInt.toZMod z, by rw [← this, sq]⟩

lemma no_sqrt (p : ℕ) [hp : Fact p.Prime] : ∃ n : ℕ, ∀ x : ℚ_[p], x ^ 2 ≠ (n : ℚ_[p]) := by
  obtain ⟨n, hcop, hn⟩ := no_sqrt_int p
  refine ⟨n, fun x hx => ?_⟩
  have h1 : ‖(n : ℚ_[p])‖ = 1 := Padic.norm_natCast_eq_one_iff.mpr hcop
  have h2 : ‖x‖ = 1 := by
    have : ‖x‖ ^ 2 = 1 := by rw [← norm_pow, hx, h1]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg x) (by norm_num)).mp this
  let z : ℤ_[p] := ⟨x, le_of_eq h2⟩
  apply hn z
  apply Subtype.ext
  simp only [PadicInt.coe_pow, PadicInt.coe_natCast]
  exact hx

end Mo294691Aux

open Mo294691Aux in
theorem OMA.solution : type_of% @OMA.S_mo_294691.main := by
  intro H
  obtain ⟨p, hp, f, _⟩ := H (Subfield.closure (Set.range fun n : ℕ => ((Real.sqrt n : ℝ) : ℂ)))
    ⟨_, Set.countable_range _, rfl⟩
  obtain ⟨n, hn⟩ := no_sqrt p
  let y : Subfield.closure (Set.range fun n : ℕ => ((Real.sqrt n : ℝ) : ℂ)) :=
    ⟨_, Subfield.subset_closure ⟨n, rfl⟩⟩
  have hy : y ^ 2 = (n : Subfield.closure (Set.range fun n : ℕ => ((Real.sqrt n : ℝ) : ℂ))) := by
    apply Subtype.ext
    push_cast [y]
    rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg n), Complex.ofReal_natCast]
  apply hn (f y)
  rw [← map_pow, hy, map_natCast]

